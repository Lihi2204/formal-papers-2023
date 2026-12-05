module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roshan Maharana, Kabir Ramola, "Stress
   correlations in near-crystalline packings", arXiv:2312.09555 (v1),
   https://arxiv.org/abs/2312.09555. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09555.Defs
public import Papers.arxiv_2312_09555.LatticeLinearResponse

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Two-Dimensional Small-`k` Asymptotics, Voigt Continuum, and VCTG Decomposition

Small-wavevector expansions of the 2D triangular stress Green's functions for particle-size
disorder and external point forces, the marginally jammed VCTG limit, the Voigt continuum
tensor representation, and the repaired Appendix B angular decomposition for Maharana and Ramola,
*"Stress correlations in near-crystalline packings"* (`arXiv:2312.09555v1`).

## Main declarations

- `triangularRefForce`, `triangularC`, `stressGreenForce_triangular_eq`,
  `stressGreenSize_triangular_eq`: Reference crystalline bond forces, continuum prefactor
  `𝒞(R₀, K)`, and exact closed-form 2D triangular stress Green's functions (`2 * K` convention).
- `triangularSizeLimitXX`, `triangularSizeLimitYY`, `triangularSizeLimitXY`,
  `stressGreenSize_triangular_tendsto`, `triangularSizeLimitXX_polar`,
  `triangularSizeLimitYY_polar`, `triangularSizeLimitXY_polar`: Small-`k` limits of `S_{αβ}(k)`.
- `triangularPressureGreenSize`, `triangularPressureF1`,
  `pressureGreenSize_triangular_O4_at_2a0`, `errata_pressureGreenSize_eq569_power`: Quartic
  `O(|k|^4)` sixfold expansion of local pressure at `R₀ = 2 * a₀` and Eq. (569) erratum.
- `stressGreenSize_limit_at_two_a0`, `stressCorr2D_limit_at_two_a0`, `voigtPhiMatrix`,
  `voigtPhiMatrix_mulVec_eq`, `voigtPhiMatrix_at_two_a0`: Marginally jammed VCTG limit and
  `3 × 3` Voigt continuum tensor identity (Eqs. 637, 646, 701, 709–765).
- `triangularForceLimitSame`, `triangularForceLimitOpp`, `triangularForceLimitCross`,
  `stressGreenForce_triangular_tendsto`: Small-`k` `1/|k|` asymptotics of `𝒮^μ_{αβ}(k)`.
- `stressCorr2D`, `vctgCorr2D`, `vctgShiftRepaired`, `stressCorr2D_eq_vctg_add_shift`,
  `errata_appB_Cyyxx_mismatch`, `errata_appB_dyyxy_sign`, `shift_tendsto_zero_at_two_a0`,
  `vctgShiftParam_crystallineSpacing_asympt`: Appendix B correlations, errata, and VCTG collapse.

## Source correspondence

Corresponds to Sections 6.3–6.4 (Eqs. 566–586, 637, 646, 656–661, 701, 709–765), Appendix A.2
(`stress_correlation.tex`, lines 1071–1073, 1112–1116), and Appendix B (Eqs. 1205–1235) of
`stress_correlation.tex` (`arXiv:2312.09555v1`).
-/

public section

namespace Papers.arxiv_2312_09555

open Complex Filter Matrix Real Topology
open scoped Topology

private lemma forall_fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i | 0 => h0 | 1 => h1
private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i, P i | 0 => h0 | 1 => h1 | 2 => h2
private lemma forall_fin6 {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) : ∀ i, P i | 0 => h0 | 1 => h1 | 2 => h2 | 3 => h3 | 4 => h4 | 5 => h5

/-! ### 1. Exact 2D Triangular Reference Force and Green's Function Decomposition -/

/-- Reference crystalline harmonic bond force `f₀` on the 6 triangular neighbors (`2 * K`). -/
noncomputable def triangularRefForce (K a₀ R₀ : ℝ) : Fin 6 → Fin 2 → ℝ :=
  fun j β ↦ (K / a₀) * (1 - R₀ / (2 * a₀)) * (R₀⁻¹ * triangularNeighbors R₀ j β)

theorem triangularRefForce_def (K a₀ R₀ : ℝ) : triangularRefForce K a₀ R₀ =
    fun j β ↦ (K / a₀) * (1 - R₀ / (2 * a₀)) * (R₀⁻¹ * triangularNeighbors R₀ j β) := by rfl

@[simp] theorem triangularRefForce_apply (K a₀ R₀ : ℝ) (j : Fin 6) (β : Fin 2) :
    triangularRefForce K a₀ R₀ j β =
      (K / a₀) * (1 - R₀ / (2 * a₀)) * (R₀⁻¹ * triangularNeighbors R₀ j β) := by rfl

private lemma triangularNeighbors_norm_eq {R₀ : ℝ} (hR₀ : 0 < R₀) (j : Fin 6) :
    ‖triangularNeighbors R₀ j‖ = R₀ := by
  have hsq : ‖triangularNeighbors R₀ j‖ ^ 2 = R₀ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h32 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    revert j; refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      · simp only [triangularNeighbors_zero, triangularNeighbors_one, triangularNeighbors_two,
          triangularNeighbors_three, triangularNeighbors_four, triangularNeighbors_five,
          Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq,
          div_pow, mul_pow]
        first | ring1 | (rw [h32]; ring)
  nlinarith [norm_nonneg (triangularNeighbors R₀ j), sq_nonneg (‖triangularNeighbors R₀ j‖ - R₀)]

/-- `triangularRefForce` agrees with `harmonicForceVec (2 * K) (2 * a₀)` for `0 < R₀ ≤ 2 * a₀`. -/
theorem triangularRefForce_eq_harmonicForceVec {K a₀ R₀ : ℝ} (ha₀ : 0 < a₀) (hR₀ : 0 < R₀)
    (hle : R₀ ≤ 2 * a₀) (j : Fin 6) (β : Fin 2) : triangularRefForce K a₀ R₀ j β =
    harmonicForceVec (2 * K) (2 * a₀) (triangularNeighbors R₀ j) β := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · rw [harmonicForceVec_twoMul_eq ha₀ hR₀ (triangularNeighbors_norm_eq hR₀ j) hlt,
      PiLp.smul_apply, smul_eq_mul, PiLp.smul_apply, smul_eq_mul, triangularRefForce_apply]
  · rw [harmonicForceVec_of_le (by rw [triangularNeighbors_norm_eq hR₀ j])]
    simp [triangularRefForce_apply, ha₀.ne']

/-- Continuum prefactor `𝒞(R₀, K) = 6 K R₀ (R₀ - a₀) / ((2 R₀ - a₀) a₀²)`. -/
noncomputable def triangularC (R₀ K a₀ : ℝ) : ℝ :=
  6 * K * R₀ * (R₀ - a₀) / ((2 * R₀ - a₀) * a₀ ^ 2)
theorem triangularC_def (R₀ K a₀ : ℝ) :
    triangularC R₀ K a₀ = 6 * K * R₀ * (R₀ - a₀) / ((2 * R₀ - a₀) * a₀ ^ 2) := by rfl

/-- Marginally jammed value `𝒞(2 a₀, K) = 4 K / a₀`. -/
theorem triangularC_at_two_a0 {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (K : ℝ) :
    triangularC (2 * a₀) K a₀ = 4 * K / a₀ := by rw [triangularC_def]; field_simp [ha₀]; ring

/-- Normalized direct contact stress matrix on the 2D triangular lattice. -/
noncomputable def triangularDirectStress (u v : ℝ) (α β : Fin 2) : ℝ := match α, β with
  | 0, 0 => 4 * Real.cos u ^ 2 + Real.cos u * Real.cos v + 1
  | 1, 1 => 3 * Real.cos u * Real.cos v + 3
  | 0, 1 | 1, 0 => -Real.sqrt 3 * Real.sin u * Real.sin v
theorem triangularDirectStress_def (u v : ℝ) (α β : Fin 2) :
    triangularDirectStress u v α β = match α, β with
      | 0, 0 => 4 * Real.cos u ^ 2 + Real.cos u * Real.cos v + 1
      | 1, 1 => 3 * Real.cos u * Real.cos v + 3
      | 0, 1 | 1, 0 => -Real.sqrt 3 * Real.sin u * Real.sin v := by rfl

/-- Normalized vertex tensor coupling displacements to local stress on the triangular lattice. -/
noncomputable def triangularStressVertex (a₀ R₀ u v : ℝ) (α β ν : Fin 2) : ℝ := match α, β, ν with
  | 0, 0, 0 => ((8 * a₀ - 8 * R₀) * Real.cos u + (7 * a₀ - 4 * R₀) * Real.cos v) * Real.sin u
  | 0, 0, 1 => -Real.sqrt 3 * a₀ * Real.sin v * Real.cos u
  | 0, 1, 0 | 1, 0, 0 => Real.sqrt 3 * (3 * a₀ - 2 * R₀) * Real.sin v * Real.cos u
  | 0, 1, 1 | 1, 0, 1 =>
    ((8 * a₀ - 4 * R₀) * Real.cos u + (a₀ - 2 * R₀) * Real.cos v) * Real.sin u
  | 1, 1, 0 => -3 * a₀ * Real.sin u * Real.cos v
  | 1, 1, 1 => Real.sqrt 3 * (5 * a₀ - 4 * R₀) * Real.sin v * Real.cos u
theorem triangularStressVertex_def (a₀ R₀ u v : ℝ) (α β ν : Fin 2) :
    triangularStressVertex a₀ R₀ u v α β ν = match α, β, ν with
      | 0, 0, 0 => ((8 * a₀ - 8 * R₀) * Real.cos u + (7 * a₀ - 4 * R₀) * Real.cos v) * Real.sin u
      | 0, 0, 1 => -Real.sqrt 3 * a₀ * Real.sin v * Real.cos u
      | 0, 1, 0 | 1, 0, 0 => Real.sqrt 3 * (3 * a₀ - 2 * R₀) * Real.sin v * Real.cos u
      | 0, 1, 1 | 1, 0, 1 =>
        ((8 * a₀ - 4 * R₀) * Real.cos u + (a₀ - 2 * R₀) * Real.cos v) * Real.sin u
      | 1, 1, 0 => -3 * a₀ * Real.sin u * Real.cos v
      | 1, 1, 1 => Real.sqrt 3 * (5 * a₀ - 4 * R₀) * Real.sin v * Real.cos u := by rfl

/-- Unscaled `2 × 2` adjugate cofactor matrix of the 2D triangular dynamical matrix. -/
noncomputable def triangularDynCofactor (a₀ R₀ u v : ℝ) (μ ν : Fin 2) : ℝ := match μ, ν with
  | 0, 0 => triangularM1 a₀ R₀ u v | 0, 1 => triangularM3 a₀ u v
  | 1, 0 => triangularM3 a₀ u v | 1, 1 => triangularM2 a₀ R₀ u v
theorem triangularDynCofactor_def (a₀ R₀ u v : ℝ) (μ ν : Fin 2) :
    triangularDynCofactor a₀ R₀ u v μ ν = match μ, ν with
      | 0, 0 => triangularM1 a₀ R₀ u v | 0, 1 => triangularM3 a₀ u v
      | 1, 0 => triangularM3 a₀ u v | 1, 1 => triangularM2 a₀ R₀ u v := by rfl

/-- Normalized determinant polynomial `m₁ m₂ - m₃²` of the 2D triangular dynamical matrix. -/
noncomputable def triangularDynDet (a₀ R₀ u v : ℝ) : ℝ :=
  triangularM1 a₀ R₀ u v * triangularM2 a₀ R₀ u v - triangularM3 a₀ u v ^ 2
theorem triangularDynDet_def (a₀ R₀ u v : ℝ) : triangularDynDet a₀ R₀ u v =
    triangularM1 a₀ R₀ u v * triangularM2 a₀ R₀ u v - triangularM3 a₀ u v ^ 2 := by rfl

/-- Normalized `x`-component of the 2D triangular size-disorder source vector. -/
noncomputable def triangularSizeSourceX (u v : ℝ) : ℝ :=
  (2 * Real.cos u + Real.cos v) * Real.sin u
/-- Normalized `y`-component of the 2D triangular size-disorder source vector. -/
noncomputable def triangularSizeSourceY (u v : ℝ) : ℝ := Real.sqrt 3 * Real.cos u * Real.sin v
theorem triangularSizeSourceX_def (u v : ℝ) :
    triangularSizeSourceX u v = (2 * Real.cos u + Real.cos v) * Real.sin u := by rfl
theorem triangularSizeSourceY_def (u v : ℝ) :
    triangularSizeSourceY u v = Real.sqrt 3 * Real.cos u * Real.sin v := by rfl

private lemma tri_inners (R₀ : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ k (triangularNeighbors R₀ 0) = 2 * (k 0 * R₀ / 2) ∧
      inner ℝ k (triangularNeighbors R₀ 1) = k 0 * R₀ / 2 + k 1 * Real.sqrt 3 * R₀ / 2 ∧
      inner ℝ k (triangularNeighbors R₀ 2) = k 1 * Real.sqrt 3 * R₀ / 2 - k 0 * R₀ / 2 ∧
      inner ℝ k (triangularNeighbors R₀ 3) = -(2 * (k 0 * R₀ / 2)) ∧
      inner ℝ k (triangularNeighbors R₀ 4) = -(k 0 * R₀ / 2 + k 1 * Real.sqrt 3 * R₀ / 2) ∧
      inner ℝ k (triangularNeighbors R₀ 5) = -(k 1 * Real.sqrt 3 * R₀ / 2 - k 0 * R₀ / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring)
private lemma tri_opp (R₀ : ℝ) : triangularNeighbors R₀ 3 = -triangularNeighbors R₀ 0 ∧
    triangularNeighbors R₀ 4 = -triangularNeighbors R₀ 1 ∧
    triangularNeighbors R₀ 5 = -triangularNeighbors R₀ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp)
private lemma tri_inv_facts {R₀ : ℝ} (hR₀ : R₀ ≠ 0) : R₀⁻¹ * R₀ = 1 ∧ R₀⁻¹ * (R₀ / 2) = 1 / 2 ∧
    R₀⁻¹ * -(R₀ / 2) = -(1 / 2) ∧ R₀⁻¹ * (R₀ * Real.sqrt 3 / 2) = Real.sqrt 3 / 2 :=
  ⟨inv_mul_cancel₀ hR₀, by field_simp [hR₀], by field_simp [hR₀], by field_simp [hR₀]⟩
private lemma tri_exp_neg_I (θ : ℝ) : Complex.exp (-Complex.I * (θ : ℂ)) =
    (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  rw [show -Complex.I * (θ : ℂ) = (-(θ : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
private lemma tri_pair_add_cos (θ : ℝ) (c : ℂ) : (1 + Complex.exp (-Complex.I * (θ : ℂ))) * c +
    (1 + Complex.exp (-Complex.I * ((-θ : ℝ) : ℂ))) * c = ((2 + 2 * Real.cos θ : ℝ) : ℂ) * c := by
  rw [tri_exp_neg_I θ, tri_exp_neg_I (-θ), Real.cos_neg, Real.sin_neg]; push_cast; ring
private lemma tri_pair_sub_sin (θ : ℝ) (c : ℂ) : (Complex.exp (-Complex.I * (θ : ℂ)) - 1) * c +
    (Complex.exp (-Complex.I * ((-θ : ℝ) : ℂ)) - 1) * (-c) = (-2 * Complex.I *
    (Real.sin θ : ℂ)) * c := by
  rw [tri_exp_neg_I θ, tri_exp_neg_I (-θ), Real.cos_neg, Real.sin_neg]; push_cast; ring
private lemma tri_bsm_eq {K a₀ R₀ : ℝ} (ha₀ : a₀ ≠ 0) (hR₀ : R₀ ≠ 0) (u : EuclideanSpace ℝ
    (Fin 2)) (μ ν : Fin 2) : bondStiffnessMatrix (2 * K) a₀ R₀ u μ ν = (K / (R₀ * a₀ ^ 2)) *
    ((if μ = ν then a₀ - R₀ / 2 else 0) - a₀ * (u μ * u ν)) := by
  rw [bondStiffnessMatrix_apply]; split_ifs <;> (field_simp [ha₀, hR₀]; first | done | ring)
private lemma tri_bss_eq {K a₀ R₀ : ℝ} (ha₀ : a₀ ≠ 0) (u : EuclideanSpace ℝ (Fin 2)) (μ : Fin 2) :
    bondSizeSensitivity (2 * K) a₀ R₀ u μ = (K * (R₀ - a₀) / a₀ ^ 3) * (u μ / 2) := by
  rw [bondSizeSensitivity_apply]; field_simp [ha₀]; ring
private lemma sum_univ_six_pairs (f : Fin 6 → ℂ) :
    (∑ j : Fin 6, f j) = (f 0 + f 3) + (f 1 + f 4) + (f 2 + f 5) := by rw [Fin.sum_univ_six]; ring

private lemma tri_sum_force_coeff {K a₀ R₀ : ℝ} (ha₀ : a₀ ≠ 0) (hR₀ : R₀ ≠ 0)
    (k : EuclideanSpace ℝ (Fin 2)) (α β ν : Fin 2) :
    (∑ j : Fin 6, (latticeShiftPhase k (triangularNeighbors R₀ j) - 1) *
      ((triangularNeighbors R₀ j α : ℂ) *
        (bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j) β ν : ℂ) +
        (triangularRefForce K a₀ R₀ j β : ℂ) * (if α = ν then 1 else 0))) =
      (-2 * Complex.I * ((K / (4 * a₀ ^ 2) : ℝ) : ℂ)) * ((triangularStressVertex a₀ R₀
        (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) α β ν : ℝ) : ℂ) := by
  set u := k 0 * R₀ / 2; set v := k 1 * Real.sqrt 3 * R₀ / 2
  rcases tri_inners R₀ k with ⟨hi0, hi1, hi2, hi3, hi4, hi5⟩
  rcases tri_opp R₀ with ⟨ho3, ho4, ho5⟩; rcases tri_inv_facts hR₀ with ⟨h1, h2, h3, h4⟩
  have hneg : ∀ j j' : Fin 6, triangularNeighbors R₀ j' = -triangularNeighbors R₀ j →
      (triangularNeighbors R₀ j' α : ℂ) * (bondStiffnessMatrix (2 * K) a₀ R₀
        (R₀⁻¹ • triangularNeighbors R₀ j') β ν : ℂ) + (triangularRefForce K a₀ R₀ j' β : ℂ) *
        (if α = ν then 1 else 0) = -((triangularNeighbors R₀ j α : ℂ) * (bondStiffnessMatrix
        (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j) β ν : ℂ) +
        (triangularRefForce K a₀ R₀ j β : ℂ) * (if α = ν then 1 else 0)) := fun j j' hj ↦ by
    simp only [bondStiffnessMatrix_apply, triangularRefForce_apply, hj, smul_neg,
      PiLp.neg_apply, neg_mul, mul_neg, neg_neg, Complex.ofReal_neg]; ring
  rw [sum_univ_six_pairs]; simp only [latticeShiftPhase_def]
  rw [hi0, hi1, hi2, hi3, hi4, hi5, hneg 0 3 ho3, hneg 1 4 ho4, hneg 2 5 ho5,
    tri_pair_sub_sin (2 * u), tri_pair_sub_sin (u + v), tri_pair_sub_sin (v - u),
    show (if α = ν then (1 : ℂ) else 0) = ((if α = ν then (1 : ℝ) else 0 : ℝ) : ℂ) by
      split_ifs <;> simp]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add]
  have hterm (c1 c2 c3 : ℝ) : (-2 * Complex.I * (Real.sin (2 * u) : ℂ)) * c1 + (-2 * Complex.I *
      (Real.sin (u + v) : ℂ)) * c2 + (-2 * Complex.I * (Real.sin (v - u) : ℂ)) * c3 =
      (-2 * Complex.I) * ((Real.sin (2 * u) * c1 + Real.sin (u + v) * c2 +
      Real.sin (v - u) * c3 : ℝ) : ℂ) := by push_cast; ring
  rw [hterm, mul_assoc (-2 * Complex.I), ← Complex.ofReal_mul]
  refine congrArg (-2 * Complex.I * Complex.ofReal ·) ?_
  have h3s : (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) = 3 / 4 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  clear hneg hi0 hi1 hi2 hi3 hi4 hi5 ho3 ho4 ho5 hterm; revert α β ν
  refine forall_fin2 (forall_fin2 (forall_fin2 ?_ ?_) (forall_fin2 ?_ ?_))
    (forall_fin2 (forall_fin2 ?_ ?_) (forall_fin2 ?_ ?_)) <;>
    · simp only [triangularStressVertex_def, tri_bsm_eq ha₀ hR₀, triangularRefForce_apply,
        triangularNeighbors_zero, triangularNeighbors_one, triangularNeighbors_two,
        PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq,
        ↓reduceIte, h1, h2, h3, h4, h3s, Real.sin_two_mul, Real.sin_add, Real.sin_sub]
      field_simp [ha₀, hR₀]; first | ring1 | (ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring)

private lemma tri_sum_direct {K a₀ R₀ : ℝ} (ha₀ : a₀ ≠ 0) (hR₀ : R₀ ≠ 0)
    (k : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) :
    (∑ j : Fin 6, (1 + latticeShiftPhase k (triangularNeighbors R₀ j)) *
      (bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j) β : ℂ) *
      (triangularNeighbors R₀ j α : ℂ)) = (((K * R₀ * (R₀ - a₀) / (2 * a₀ ^ 3)) *
        triangularDirectStress (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) α β : ℝ) : ℂ) := by
  set u := k 0 * R₀ / 2; set v := k 1 * Real.sqrt 3 * R₀ / 2
  rcases tri_inners R₀ k with ⟨hi0, hi1, hi2, hi3, hi4, hi5⟩
  rcases tri_opp R₀ with ⟨ho3, ho4, ho5⟩; rcases tri_inv_facts hR₀ with ⟨h1, h2, h3, h4⟩
  have hpos : ∀ j j' : Fin 6, triangularNeighbors R₀ j' = -triangularNeighbors R₀ j →
      (bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j') β : ℂ) *
        (triangularNeighbors R₀ j' α : ℂ) = (bondSizeSensitivity (2 * K) a₀ R₀
        (R₀⁻¹ • triangularNeighbors R₀ j) β : ℂ) * (triangularNeighbors R₀ j α : ℂ) := fun j j' hj
    ↦ by simp only [bondSizeSensitivity_apply, hj, smul_neg, PiLp.neg_apply, mul_neg,
      Complex.ofReal_neg, neg_mul, neg_neg]
  rw [sum_univ_six_pairs]; simp only [mul_assoc, latticeShiftPhase_def]
  rw [hi0, hi1, hi2, hi3, hi4, hi5, hpos 0 3 ho3, hpos 1 4 ho4, hpos 2 5 ho5,
    tri_pair_add_cos (2 * u), tri_pair_add_cos (u + v), tri_pair_add_cos (v - u)]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add]; refine congrArg Complex.ofReal ?_
  clear hpos hi0 hi1 hi2 hi3 hi4 hi5 ho3 ho4 ho5; revert α β
  refine forall_fin2 (forall_fin2 ?_ ?_) (forall_fin2 ?_ ?_) <;>
    · simp only [triangularDirectStress_def, tri_bss_eq ha₀, triangularNeighbors_zero,
        triangularNeighbors_one, triangularNeighbors_two, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, h1, h2, h3, h4, Real.cos_two_mul, Real.cos_add,
        Real.cos_sub]
      field_simp [ha₀, hR₀]; first | ring1 | (ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring)

/-- Exact closed-form 2D triangular point-force stress Green's function `𝒮^μ_{αβ}(k)` away from
zeros of `m₁ m₂ - m₃²`. -/
theorem stressGreenForce_triangular_eq {K a₀ R₀ : ℝ} (hK : K ≠ 0) (ha₀ : a₀ ≠ 0)
    (hR₀ : R₀ ≠ 0) (k : EuclideanSpace ℝ (Fin 2))
    (hdet : triangularM1 a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) *
        triangularM2 a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) -
        triangularM3 a₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) ^ 2 ≠ 0) (μ α β : Fin 2) :
    stressGreenForce (triangularNeighbors R₀) (triangularRefForce K a₀ R₀)
        (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j)) k μ α β =
      -Complex.I * (((R₀ / 2) / triangularDynDet a₀ R₀ (k 0 * R₀ / 2)
        (k 1 * Real.sqrt 3 * R₀ / 2) : ℝ) : ℂ) *
        ((triangularStressVertex a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) α β 0 *
            triangularDynCofactor a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) 0 μ +
          triangularStressVertex a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) α β 1 *
            triangularDynCofactor a₀ R₀ (k 0 * R₀ / 2)
              (k 1 * Real.sqrt 3 * R₀ / 2) 1 μ : ℝ) : ℂ) := by
  have hdet' : triangularDynDet a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) ≠ 0 := hdet
  have hdisp := dispGreenForce_triangular_eq hK ha₀ hR₀ k hdet
  have hpull : ∀ (p : Fin 6 → ℂ) (a : Fin 6 → Fin 2 → ℂ) (b : Fin 6 → ℂ) (g : Fin 2 → ℂ),
      (∑ j : Fin 6, p j * ((∑ ν : Fin 2, a j ν * g ν) + b j * g α)) =
        ∑ ν : Fin 2, (∑ j : Fin 6, p j * (a j ν + b j * (if α = ν then 1 else 0))) * g ν := by
    intro p a b g; simp_rw [Fin.sum_univ_two, Finset.sum_mul]; revert α
    refine forall_fin2 ?_ ?_ <;> · simp only [Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      add_zero, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [stressGreenForce_apply, hpull _ _ _ (fun ν ↦ dispGreenForce (triangularNeighbors R₀)
      (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j)) k ν μ),
    Fin.sum_univ_two, tri_sum_force_coeff ha₀ hR₀ k α β 0, tri_sum_force_coeff ha₀ hR₀ k α β 1,
    hdisp]
  revert μ; refine forall_fin2 ?_ ?_ <;>
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, triangularDynCofactor_def, triangularDynDet_def]
      push_cast; field_simp [hK, ha₀, hdet']; ring

/-- Exact closed-form 2D triangular particle-size stress Green's function `S_{αβ}(k)` away from
zeros of `m₁ m₂ - m₃²`. -/
theorem stressGreenSize_triangular_eq {K a₀ R₀ : ℝ} (hK : K ≠ 0) (ha₀ : a₀ ≠ 0)
    (hR₀ : R₀ ≠ 0) (k : EuclideanSpace ℝ (Fin 2))
    (hdet : triangularM1 a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) *
        triangularM2 a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) -
        triangularM3 a₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) ^ 2 ≠ 0) (α β : Fin 2) :
    stressGreenSize (triangularNeighbors R₀) (triangularRefForce K a₀ R₀)
        (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j))
        (fun j ↦ bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j)) k α β =
      (((K * R₀ * (R₀ - a₀) / (2 * a₀ ^ 3)) *
        (triangularDirectStress (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) α β -
          (triangularStressVertex a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) α β 0 *
              (triangularM1 a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) *
                  triangularSizeSourceX (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) +
                triangularM3 a₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) *
                  triangularSizeSourceY (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2)) +
            triangularStressVertex a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) α β 1 *
              (triangularM3 a₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) *
                  triangularSizeSourceX (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) +
                triangularM2 a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) *
                  triangularSizeSourceY (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2))) /
            triangularDynDet a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2)) : ℝ) : ℂ) := by
  have hdet' : triangularDynDet a₀ R₀ (k 0 * R₀ / 2) (k 1 * Real.sqrt 3 * R₀ / 2) ≠ 0 := hdet
  rw [stressGreenSize_eq_sum_stressGreenForce, tri_sum_direct ha₀ hR₀ k α β, Fin.sum_univ_two,
    stressGreenForce_triangular_eq hK ha₀ hR₀ k hdet 0 α β,
    stressGreenForce_triangular_eq hK ha₀ hR₀ k hdet 1 α β, sizeSourceVec_triangular_eq hR₀ k]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    triangularDynCofactor_def, triangularDynDet_def, triangularSizeSourceX_def,
    triangularSizeSourceY_def]
  push_cast; field_simp [ha₀, hdet']; ring_nf; rw [Complex.I_sq]; ring

/-! ### 2. Trigonometric Taylor Asymptotics and Ratio Limit Infrastructure -/

private lemma exp_imag_taylor_isBigO (n : ℕ) (hn : 0 < n) (a : ℝ) :
    (fun r : ℝ ↦ Complex.exp (↑(a * r) * Complex.I) -
      ∑ m ∈ Finset.range n, (↑(a * r) * Complex.I) ^ m / m.factorial) =O[𝓝 (0 : ℝ)]
      (fun r ↦ (r : ℂ) ^ n) := by
  refine Asymptotics.IsBigO.of_bound
    ((((n + 1 : ℕ) : ℝ) * ((n.factorial : ℝ) * (n : ℝ))⁻¹) * |a| ^ n) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < (|a| + 1)⁻¹)] with r hr
  have har : ‖(↑(a * r) : ℂ) * Complex.I‖ ≤ 1 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hr.le (abs_nonneg a)).trans
      ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq
        (mul_inv_cancel₀ (by positivity)))
  have hb := Complex.exp_bound har hn
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, norm_pow] at hb ⊢; exact hb.trans_eq (by ring)
private lemma ofReal_isBigO_iff {f : ℝ → ℝ} {n : ℕ} : (fun r ↦ ((f r : ℝ) : ℂ)) =O[𝓝 (0 : ℝ)]
    (fun r ↦ (r : ℂ) ^ n) → f =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ n) := fun h ↦ by
  obtain ⟨C, hC⟩ := h.bound; refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC] with r hr; simpa only [Complex.norm_real, norm_pow] using hr
private lemma tri_I_pows : Complex.I ^ 4 = 1 ∧ Complex.I ^ 6 = -1 := ⟨by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num, by
  rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Complex.I_sq]; norm_num⟩
private lemma cos_mul_taylor6_isBigO (a : ℝ) :
    (fun r : ℝ ↦ Real.cos (a * r) - (1 + (-(a ^ 2 / 2)) * r ^ 2 + (a ^ 4 / 24) * r ^ 4 +
      (-(a ^ 6 / 720)) * r ^ 6)) =O[𝓝 0] (fun r ↦ r ^ 8) := by
  refine ofReal_isBigO_iff ?_; rcases tri_I_pows with ⟨hI4, hI6⟩
  refine ((((exp_imag_taylor_isBigO 8 (by norm_num) a).add (exp_imag_taylor_isBigO 8 (by norm_num)
    (-a))).const_mul_left (1 / 2 : ℂ))).congr_left fun r ↦ ?_
  rw [Complex.ofReal_sub, Complex.ofReal_cos, Complex.cos]; simp only [Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.factorial]; push_cast; ring_nf
  rw [Complex.I_sq, hI4, hI6]; ring
private lemma sin_mul_taylor5_isBigO (a : ℝ) : (fun r : ℝ ↦ Real.sin (a * r) - (a * r ^ 1 +
    (-(a ^ 3 / 6)) * r ^ 3 + (a ^ 5 / 120) * r ^ 5)) =O[𝓝 0] (fun r ↦ r ^ 7) := by
  refine ofReal_isBigO_iff ?_; rcases tri_I_pows with ⟨hI4, hI6⟩
  refine ((((exp_imag_taylor_isBigO 7 (by norm_num) (-a)).sub
    (exp_imag_taylor_isBigO 7 (by norm_num) a)).const_mul_left (Complex.I / 2))).congr_left
    fun r ↦ ?_
  rw [Complex.ofReal_sub, Complex.ofReal_sin, Complex.sin]; simp only [Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.factorial]; push_cast; ring_nf
  rw [Complex.I_sq, hI4, hI6]; ring
private lemma isBigO_pow_le {m n : ℕ} (hmn : m ≤ n) :
    (fun r : ℝ ↦ r ^ n) =O[𝓝 0] (fun r ↦ r ^ m) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with r hr
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg r) hr.le hmn
private lemma isBigO_const_mul_pow (c : ℝ) (n : ℕ) : (fun r : ℝ ↦ c * r ^ n) =O[𝓝 0]
    (fun r ↦ r ^ n) := Asymptotics.isBigO_const_mul_self c (fun r ↦ r ^ n) (𝓝 0)
private lemma isBigO_const_mul_pow_le (c : ℝ) {m : ℕ} (n : ℕ) (hmn : m ≤ n) :
    (fun r : ℝ ↦ c * r ^ n) =O[𝓝 0] (fun r ↦ r ^ m) :=
  (isBigO_const_mul_pow c n).trans (isBigO_pow_le hmn)
private lemma isBigO_const0 (c : ℝ) : (fun _ : ℝ ↦ c) =O[𝓝 0] (fun r ↦ r ^ 0) :=
  (isBigO_const_mul_pow c 0).congr_left fun _ ↦ by simp
private lemma isBigO_const_mul_id (c : ℝ) : (fun r : ℝ ↦ c * r) =O[𝓝 0] (fun r ↦ r ^ 1) :=
  (isBigO_const_mul_pow c 1).congr_left fun _ ↦ by simp
private lemma cos_mul_taylor4_isBigO (a : ℝ) : (fun r : ℝ ↦ Real.cos (a * r) -
    (1 * r ^ 0 + (-(a ^ 2 / 2)) * r ^ 2 + (a ^ 4 / 24) * r ^ 4)) =O[𝓝 0] (fun r ↦ r ^ 6) :=
  (((cos_mul_taylor6_isBigO a).trans (isBigO_pow_le (by norm_num : 6 ≤ 8))).add
    (isBigO_const_mul_pow (-(a ^ 6 / 720)) 6)).congr_left fun r ↦ by
    simp only [pow_zero, mul_one]; ring
private lemma cos_mul_taylor2_isBigO (a : ℝ) :
    (fun r : ℝ ↦ Real.cos (a * r) - (1 - a ^ 2 / 2 * r ^ 2)) =O[𝓝 0] (fun r ↦ r ^ 4) :=
  (((cos_mul_taylor6_isBigO a).trans (isBigO_pow_le (by norm_num : 4 ≤ 8))).add
    (isBigO_const_mul_pow (a ^ 4 / 24) 4) |>.add
    (isBigO_const_mul_pow_le (-(a ^ 6 / 720)) 6 (by norm_num))).congr_left fun r ↦ by ring
private lemma sin_mul_taylor3_isBigO (a : ℝ) :
    (fun r : ℝ ↦ Real.sin (a * r) - (a * r - a ^ 3 / 6 * r ^ 3)) =O[𝓝 0] (fun r ↦ r ^ 5) :=
  (((sin_mul_taylor5_isBigO a).trans (isBigO_pow_le (by norm_num : 5 ≤ 7))).add
    (isBigO_const_mul_pow (a ^ 5 / 120) 5)).congr_left fun r ↦ by ring
private lemma isBigO_pow_succ_tendsto_zero {f : ℝ → ℝ} {k : ℕ}
    (hf : f =O[𝓝 0] (fun r ↦ r ^ (k + 1))) :
    Tendsto (fun r : ℝ ↦ f r / r ^ k) (𝓝[≠] 0) (𝓝 0) := by
  refine Asymptotics.IsBigO.trans_tendsto ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
  obtain ⟨C, hC⟩ := (hf.mono nhdsWithin_le_nhds).bound; refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC, self_mem_nhdsWithin] with r hr hr0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, pow_succ] at hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow,
    div_le_iff₀ (pow_pos (abs_pos.mpr hr0) k)]; simpa [mul_comm, mul_assoc] using hr
private lemma tendsto_ratio_of_isBigO {num den : ℝ → ℝ} {c d : ℝ} {k : ℕ} (hd : d ≠ 0)
    (hnum : (fun r ↦ num r - c * r ^ k) =O[𝓝 0] (fun r ↦ r ^ (k + 1)))
    (hden : (fun r ↦ den r - d * r ^ k) =O[𝓝 0] (fun r ↦ r ^ (k + 1))) :
    (∀ᶠ r : ℝ in 𝓝[≠] 0, den r ≠ 0) ∧
      Tendsto (fun r : ℝ ↦ num r / den r) (𝓝[≠] 0) (𝓝 (c / d)) := by
  have hdiv : ∀ (g : ℝ → ℝ) (a : ℝ), (fun r ↦ g r - a * r ^ k) =O[𝓝 0] (fun r ↦ r ^ (k + 1)) →
      Tendsto (fun r : ℝ ↦ g r / r ^ k) (𝓝[≠] 0) (𝓝 a) := fun g a hg ↦ by
    refine (by simpa using (isBigO_pow_succ_tendsto_zero hg).add_const a :
      Tendsto (fun r : ℝ ↦ (g r - a * r ^ k) / r ^ k + a) (𝓝[≠] 0) (𝓝 a)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr; field_simp [pow_ne_zero k hr]; ring
  have hnum_div := hdiv num c hnum; have hden_div := hdiv den d hden
  refine ⟨?_, (hnum_div.div hden_div hd).congr' ?_⟩
  · filter_upwards [hden_div.eventually_ne hd, self_mem_nhdsWithin] with r hr _ h0
    exact hr (by simp [h0])
  · filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [Pi.div_apply]; field_simp [pow_ne_zero k hr]
private lemma isBigO_mul_poly {f₁ f₂ P₁ P₂ : ℝ → ℝ} {a₁ a₂ n₁ n₂ m : ℕ}
    (h1 : (fun r ↦ f₁ r - P₁ r) =O[𝓝 0] (fun r ↦ r ^ n₁))
    (h2 : (fun r ↦ f₂ r - P₂ r) =O[𝓝 0] (fun r ↦ r ^ n₂)) (hp1 : P₁ =O[𝓝 0] (fun r ↦ r ^ a₁))
    (hp2 : P₂ =O[𝓝 0] (fun r ↦ r ^ a₂)) (hm1 : m ≤ n₁ + a₂) (hm2 : m ≤ a₁ + n₂)
    (hm3 : m ≤ n₁ + n₂) : (fun r ↦ f₁ r * f₂ r - P₁ r * P₂ r) =O[𝓝 0] (fun r ↦ r ^ m) :=
  (((((h1.mul hp2).congr_right fun r ↦ by ring).trans (isBigO_pow_le hm1)).add (((hp1.mul
    h2).congr_right fun r ↦ by ring).trans (isBigO_pow_le hm2))).add (((h1.mul h2).congr_right
    fun r ↦ by ring).trans (isBigO_pow_le hm3))).congr_left fun r ↦ by ring
private lemma isBigO_poly3 (d : ℕ) (c₀ c₂ c₄ : ℝ) : (fun r : ℝ ↦ c₀ * r ^ d + c₂ * r ^ (d + 2) +
    c₄ * r ^ (d + 4)) =O[𝓝 0] (fun r ↦ r ^ d) := ((isBigO_const_mul_pow c₀ d).add
  (isBigO_const_mul_pow_le c₂ (d + 2) (by omega))).add
  (isBigO_const_mul_pow_le c₄ (d + 4) (by omega))
private lemma isBigO_poly3_mul {f g : ℝ → ℝ} {d₁ d₂ : ℕ} {p₀ p₂ p₄ q₀ q₂ q₄ : ℝ}
    (hf : (fun r ↦ f r - (p₀ * r ^ d₁ + p₂ * r ^ (d₁ + 2) + p₄ * r ^ (d₁ + 4))) =O[𝓝 0]
      (fun r ↦ r ^ (d₁ + 6)))
    (hg : (fun r ↦ g r - (q₀ * r ^ d₂ + q₂ * r ^ (d₂ + 2) + q₄ * r ^ (d₂ + 4))) =O[𝓝 0]
      (fun r ↦ r ^ (d₂ + 6))) : (fun r ↦ f r * g r - ((p₀ * q₀) * r ^ (d₁ + d₂) + (p₀ * q₂ +
      p₂ * q₀) * r ^ (d₁ + d₂ + 2) + (p₀ * q₄ + p₂ * q₂ + p₄ * q₀) * r ^ (d₁ + d₂ + 4)))
      =O[𝓝 0] (fun r ↦ r ^ (d₁ + d₂ + 6)) := (((isBigO_mul_poly hf hg (isBigO_poly3 d₁ p₀ p₂ p₄)
  (isBigO_poly3 d₂ q₀ q₂ q₄) (m := d₁ + d₂ + 6) (by omega) (by omega) (by omega)).add
  (isBigO_const_mul_pow (p₂ * q₄ + p₄ * q₂) (d₁ + d₂ + 6))).add (isBigO_const_mul_pow_le (p₄ * q₄)
  (d₁ + d₂ + 8) (by omega))).congr_left fun r ↦ by simp only [pow_add]; ring
private lemma isBigO_poly0246_mul {f g : ℝ → ℝ} {p₀ p₂ p₄ p₆ q₀ q₂ q₄ q₆ : ℝ}
    (hf : (fun r ↦ f r - (p₀ + p₂ * r ^ 2 + p₄ * r ^ 4 + p₆ * r ^ 6)) =O[𝓝 0] (fun r ↦ r ^ 8))
    (hg : (fun r ↦ g r - (q₀ + q₂ * r ^ 2 + q₄ * r ^ 4 + q₆ * r ^ 6)) =O[𝓝 0] (fun r ↦ r ^ 8)) :
    (fun r ↦ f r * g r - ((p₀ * q₀) + (p₀ * q₂ + p₂ * q₀) * r ^ 2 +
      (p₀ * q₄ + p₂ * q₂ + p₄ * q₀) * r ^ 4 +
      (p₀ * q₆ + p₂ * q₄ + p₄ * q₂ + p₆ * q₀) * r ^ 6)) =O[𝓝 0] (fun r ↦ r ^ 8) := by
  have hp (a₀ a₂ a₄ a₆ : ℝ) : (fun r : ℝ ↦ a₀ + a₂ * r ^ 2 + a₄ * r ^ 4 + a₆ * r ^ 6) =O[𝓝 0]
      (fun r ↦ r ^ 0) := (((isBigO_const0 a₀).add (isBigO_const_mul_pow_le a₂ 2
    (by norm_num))).add (isBigO_const_mul_pow_le a₄ 4 (by norm_num))).add
    (isBigO_const_mul_pow_le a₆ 6 (by norm_num))
  exact ((((isBigO_mul_poly hf hg (hp p₀ p₂ p₄ p₆) (hp q₀ q₂ q₄ q₆) (m := 8) (by norm_num)
    (by norm_num) (by norm_num)).add (isBigO_const_mul_pow (p₂ * q₆ + p₄ * q₄ + p₆ * q₂) 8)).add
    (isBigO_const_mul_pow_le (p₄ * q₆ + p₆ * q₄) 10 (by norm_num))).add
    (isBigO_const_mul_pow_le (p₆ * q₆) 12 (by norm_num))).congr_left fun r ↦ by ring
private lemma isBigO_cos_two_sub_one (a : ℝ) : (fun r : ℝ ↦ Real.cos (a * r) - 1) =O[𝓝 0]
    (fun r ↦ r ^ 2) := (((cos_mul_taylor2_isBigO a).trans (isBigO_pow_le
  (by norm_num : 2 ≤ 4))).add (isBigO_const_mul_pow (-(a ^ 2 / 2)) 2)).congr_left fun r ↦ by ring
private lemma isBigO_sin_sub_lin (a : ℝ) : (fun r : ℝ ↦ Real.sin (a * r) - a * r) =O[𝓝 0]
    (fun r ↦ r ^ 3) := (((sin_mul_taylor3_isBigO a).trans (isBigO_pow_le
  (by norm_num : 3 ≤ 5))).add (isBigO_const_mul_pow (-(a ^ 3 / 6)) 3)).congr_left fun r ↦ by ring
private lemma isBigO_cos_prod2 (a b : ℝ) : (fun r : ℝ ↦ Real.cos (a * r) * Real.cos (b * r) -
    (1 - (a ^ 2 + b ^ 2) / 2 * r ^ 2)) =O[𝓝 0] (fun r ↦ r ^ 4) := by
  have hp (c : ℝ) : (fun r : ℝ ↦ 1 - c ^ 2 / 2 * r ^ 2) =O[𝓝 0] (fun r ↦ r ^ 0) :=
    ((isBigO_const0 1).add (isBigO_const_mul_pow_le (-(c ^ 2 / 2)) 2 (by norm_num))).congr_left
      fun r ↦ by ring
  exact ((isBigO_mul_poly (cos_mul_taylor2_isBigO a) (cos_mul_taylor2_isBigO b) (hp a) (hp b)
    (m := 4) (by norm_num) (by norm_num) (by norm_num)).add
    (isBigO_const_mul_pow (a ^ 2 * b ^ 2 / 4) 4)).congr_left fun r ↦ by ring
private lemma isBigO_sin_prod2 (a b : ℝ) : (fun r : ℝ ↦ Real.sin (a * r) * Real.sin (b * r) -
    a * b * r ^ 2) =O[𝓝 0] (fun r ↦ r ^ 4) := (isBigO_mul_poly (isBigO_sin_sub_lin a)
  (isBigO_sin_sub_lin b) (isBigO_const_mul_id a) (isBigO_const_mul_id b) (m := 4)
  (by norm_num) (by norm_num) (by norm_num)).congr_left fun r ↦ by ring
private lemma isBigO_cos_mul_sin (a b : ℝ) : (fun r : ℝ ↦ Real.cos (a * r) * Real.sin (b * r) -
    b * r) =O[𝓝 0] (fun r ↦ r ^ 3) := (isBigO_mul_poly (isBigO_cos_two_sub_one a)
  (isBigO_sin_sub_lin b) (isBigO_const0 1) (isBigO_const_mul_id b) (m := 3) (by norm_num)
  (by norm_num) (by norm_num)).congr_left fun r ↦ by ring

/-! ### 3. Small-`k` 2D Triangular Size-Disorder and Pressure Green's Functions -/

/-- Normalized angular factor `S_{αβ}^{\mathrm{ang}}(θ)` of the 2D small-`k` size-disorder
stress Green's function. -/
noncomputable def triangularSizeAng (R₀ a₀ θ : ℝ) (α β : Fin 2) : ℝ := match α, β with
  | 0, 0 => (R₀ / a₀ - 1) * Real.sin θ ^ 2 + (2 - R₀ / a₀) * Real.cos θ ^ 2
  | 1, 1 => (R₀ / a₀ - 1) * Real.cos θ ^ 2 + (2 - R₀ / a₀) * Real.sin θ ^ 2
  | 0, 1 | 1, 0 => (3 - 2 * R₀ / a₀) * Real.cos θ * Real.sin θ

theorem triangularSizeAng_def (R₀ a₀ θ : ℝ) (α β : Fin 2) :
    triangularSizeAng R₀ a₀ θ α β = match α, β with
      | 0, 0 => (R₀ / a₀ - 1) * Real.sin θ ^ 2 + (2 - R₀ / a₀) * Real.cos θ ^ 2
      | 1, 1 => (R₀ / a₀ - 1) * Real.cos θ ^ 2 + (2 - R₀ / a₀) * Real.sin θ ^ 2
      | 0, 1 | 1, 0 => (3 - 2 * R₀ / a₀) * Real.cos θ * Real.sin θ := by rfl

@[simp] theorem triangularSizeAng_zero_zero (R₀ a₀ θ : ℝ) : triangularSizeAng R₀ a₀ θ 0 0 =
    (R₀ / a₀ - 1) * Real.sin θ ^ 2 + (2 - R₀ / a₀) * Real.cos θ ^ 2 := by rfl
@[simp] theorem triangularSizeAng_one_one (R₀ a₀ θ : ℝ) : triangularSizeAng R₀ a₀ θ 1 1 =
    (R₀ / a₀ - 1) * Real.cos θ ^ 2 + (2 - R₀ / a₀) * Real.sin θ ^ 2 := by rfl
@[simp] theorem triangularSizeAng_zero_one (R₀ a₀ θ : ℝ) :
    triangularSizeAng R₀ a₀ θ 0 1 = (3 - 2 * R₀ / a₀) * Real.cos θ * Real.sin θ := by rfl
@[simp] theorem triangularSizeAng_one_zero (R₀ a₀ θ : ℝ) :
    triangularSizeAng R₀ a₀ θ 1 0 = (3 - 2 * R₀ / a₀) * Real.cos θ * Real.sin θ := by rfl

/-- Small-`k` radial limit of `S_{xx}(k)` along angle `θ`. -/
noncomputable def triangularSizeLimitXX (K a₀ R₀ θ : ℝ) : ℝ :=
  triangularC R₀ K a₀ * triangularSizeAng R₀ a₀ θ 0 0
/-- Small-`k` radial limit of `S_{yy}(k)` along angle `θ`. -/
noncomputable def triangularSizeLimitYY (K a₀ R₀ θ : ℝ) : ℝ :=
  triangularC R₀ K a₀ * triangularSizeAng R₀ a₀ θ 1 1
/-- Small-`k` radial limit of `S_{xy}(k)` along angle `θ`. -/
noncomputable def triangularSizeLimitXY (K a₀ R₀ θ : ℝ) : ℝ :=
  triangularC R₀ K a₀ * triangularSizeAng R₀ a₀ θ 0 1

theorem triangularSizeLimitXX_def (K a₀ R₀ θ : ℝ) : triangularSizeLimitXX K a₀ R₀ θ =
    triangularC R₀ K a₀ * triangularSizeAng R₀ a₀ θ 0 0 := by rfl
theorem triangularSizeLimitYY_def (K a₀ R₀ θ : ℝ) : triangularSizeLimitYY K a₀ R₀ θ =
    triangularC R₀ K a₀ * triangularSizeAng R₀ a₀ θ 1 1 := by rfl
theorem triangularSizeLimitXY_def (K a₀ R₀ θ : ℝ) : triangularSizeLimitXY K a₀ R₀ θ =
    triangularC R₀ K a₀ * triangularSizeAng R₀ a₀ θ 0 1 := by rfl

/-- Polar double-angle identity for `triangularSizeLimitXX`. -/
theorem triangularSizeLimitXX_polar (K a₀ R₀ θ : ℝ) : triangularSizeLimitXX K a₀ R₀ θ =
    (triangularC R₀ K a₀ / 2) * (1 - (2 * R₀ / a₀ - 3) * Real.cos (2 * θ)) := by
  rw [triangularSizeLimitXX_def, triangularSizeAng_zero_zero, Real.cos_two_mul,
    eq_sub_of_add_eq (Real.cos_sq_add_sin_sq θ)]; ring

/-- Polar double-angle identity for `triangularSizeLimitYY`. -/
theorem triangularSizeLimitYY_polar (K a₀ R₀ θ : ℝ) : triangularSizeLimitYY K a₀ R₀ θ =
    (triangularC R₀ K a₀ / 2) * (1 + (2 * R₀ / a₀ - 3) * Real.cos (2 * θ)) := by
  rw [triangularSizeLimitYY_def, triangularSizeAng_one_one, Real.cos_two_mul,
    eq_sub_of_add_eq (Real.cos_sq_add_sin_sq θ)]; ring

/-- Polar double-angle identity for `triangularSizeLimitXY`. -/
theorem triangularSizeLimitXY_polar (K a₀ R₀ θ : ℝ) : triangularSizeLimitXY K a₀ R₀ θ =
    -(triangularC R₀ K a₀ / 2) * (2 * R₀ / a₀ - 3) * Real.sin (2 * θ) := by
  rw [triangularSizeLimitXY_def, triangularSizeAng_zero_one, Real.sin_two_mul]; ring

private lemma ray_norm_sq (r θ : ℝ) : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

/-- Cartesian wavevector representation of the 2D size-disorder limits on `k = r • ![c, s]`
with `r ≠ 0`. -/
theorem triangularSizeLimit_cartesian_eq {K a₀ R₀ r θ : ℝ} (hr : r ≠ 0) :
    let kx := r * Real.cos θ; let ky := r * Real.sin θ
    triangularSizeLimitXX K a₀ R₀ θ =
        (triangularC R₀ K a₀ / (kx ^ 2 + ky ^ 2)) *
          ((R₀ / a₀ - 1) * ky ^ 2 + (2 - R₀ / a₀) * kx ^ 2) ∧
      triangularSizeLimitYY K a₀ R₀ θ =
        (triangularC R₀ K a₀ / (kx ^ 2 + ky ^ 2)) *
          ((R₀ / a₀ - 1) * kx ^ 2 + (2 - R₀ / a₀) * ky ^ 2) ∧
      triangularSizeLimitXY K a₀ R₀ θ =
        (triangularC R₀ K a₀ / (kx ^ 2 + ky ^ 2)) * ((3 - 2 * R₀ / a₀) * kx * ky) := by
  dsimp only; rw [ray_norm_sq]; refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [triangularSizeLimitXX_def, triangularSizeLimitYY_def, triangularSizeLimitXY_def,
        triangularSizeAng_zero_zero, triangularSizeAng_one_one, triangularSizeAng_zero_one]
      field_simp [hr]

private lemma isBigO_mul_pow {f₁ f₂ : ℝ → ℝ} {c₁ c₂ : ℝ} {d₁ d₂ : ℕ}
    (h1 : (fun r ↦ f₁ r - c₁ * r ^ d₁) =O[𝓝 0] (fun r ↦ r ^ (d₁ + 2)))
    (h2 : (fun r ↦ f₂ r - c₂ * r ^ d₂) =O[𝓝 0] (fun r ↦ r ^ (d₂ + 2))) :
    (fun r ↦ f₁ r * f₂ r - (c₁ * c₂) * r ^ (d₁ + d₂)) =O[𝓝 0] (fun r ↦ r ^ (d₁ + d₂ + 2)) :=
  (isBigO_mul_poly h1 h2 (isBigO_const_mul_pow _ d₁) (isBigO_const_mul_pow _ d₂)
    (m := d₁ + d₂ + 2) (by omega) (by omega) (by omega)).congr_left fun r ↦ by
    simp only [pow_add]; ring

private noncomputable def triAu (R₀ θ : ℝ) : ℝ := R₀ / 2 * Real.cos θ
private noncomputable def triAv (R₀ θ : ℝ) : ℝ := Real.sqrt 3 * R₀ / 2 * Real.sin θ
private lemma tri_ray_u (R₀ r θ : ℝ) :
    (r • !₂[Real.cos θ, Real.sin θ]) 0 * R₀ / 2 = triAu R₀ θ * r := by simp [triAu]; ring
private lemma tri_ray_v (R₀ r θ : ℝ) :
    (r • !₂[Real.cos θ, Real.sin θ]) 1 * Real.sqrt 3 * R₀ / 2 = triAv R₀ θ * r := by
  simp [triAv]; ring
private noncomputable def triM1c (a₀ R₀ c s : ℝ) : ℝ :=
  -(3 * R₀ ^ 2 / 8) * ((2 * R₀ - 3 * a₀) * c ^ 2 + (2 * R₀ - a₀) * s ^ 2)
private noncomputable def triM2c (a₀ R₀ c s : ℝ) : ℝ :=
  -(3 * R₀ ^ 2 / 8) * ((2 * R₀ - a₀) * c ^ 2 + (2 * R₀ - 3 * a₀) * s ^ 2)
private noncomputable def triM3c (a₀ R₀ c s : ℝ) : ℝ := 3 * R₀ ^ 2 * a₀ * c * s / 4
private noncomputable def triD4 (a₀ R₀ : ℝ) : ℝ :=
  9 * R₀ ^ 4 * (2 * R₀ - a₀) * (2 * R₀ - 3 * a₀) / 64
private noncomputable def triV0c (a₀ R₀ c s : ℝ) (α β : Fin 2) : ℝ := match α, β with
  | 0, 0 => (15 * a₀ - 12 * R₀) * R₀ / 2 * c | 1, 1 => -(3 * a₀ * R₀ / 2) * c
  | 0, 1 | 1, 0 => 3 * (3 * a₀ - 2 * R₀) * R₀ / 2 * s
private noncomputable def triV1c (a₀ R₀ c s : ℝ) (α β : Fin 2) : ℝ := match α, β with
  | 0, 0 => -(3 * a₀ * R₀ / 2) * s | 1, 1 => 3 * (5 * a₀ - 4 * R₀) * R₀ / 2 * s
  | 0, 1 | 1, 0 => (9 * a₀ - 6 * R₀) * R₀ / 2 * c

private lemma tri_m1_isBigO (a₀ R₀ θ : ℝ) : (fun r : ℝ ↦ triangularM1 a₀ R₀ (triAu R₀ θ * r)
    (triAv R₀ θ * r) - triM1c a₀ R₀ (Real.cos θ) (Real.sin θ) * r ^ 2) =O[𝓝 0] (fun r ↦ r ^ 4) :=
  (((cos_mul_taylor2_isBigO (2 * triAu R₀ θ)).const_mul_left (R₀ - 2 * a₀)).add
    ((isBigO_cos_prod2 (triAu R₀ θ) (triAv R₀ θ)).const_mul_left (2 * R₀ - a₀))).congr_left
    fun r ↦ by
      rw [triangularM1_def, show 2 * (triAu R₀ θ * r) = 2 * triAu R₀ θ * r by ring]
      dsimp only [triAu, triAv, triM1c]; ring_nf
      rw [Real.sq_sqrt (by norm_num), eq_sub_of_add_eq (Real.cos_sq_add_sin_sq θ)]; ring
private lemma tri_m2_isBigO (a₀ R₀ θ : ℝ) : (fun r : ℝ ↦ triangularM2 a₀ R₀ (triAu R₀ θ * r)
    (triAv R₀ θ * r) - triM2c a₀ R₀ (Real.cos θ) (Real.sin θ) * r ^ 2) =O[𝓝 0] (fun r ↦ r ^ 4) :=
  (((cos_mul_taylor2_isBigO (2 * triAu R₀ θ)).const_mul_left R₀).add
    ((isBigO_cos_prod2 (triAu R₀ θ) (triAv R₀ θ)).const_mul_left (2 * R₀ - 3 * a₀))).congr_left
    fun r ↦ by
      rw [triangularM2_def, show 2 * (triAu R₀ θ * r) = 2 * triAu R₀ θ * r by ring]
      dsimp only [triAu, triAv, triM2c]; ring_nf
      rw [Real.sq_sqrt (by norm_num), eq_sub_of_add_eq (Real.cos_sq_add_sin_sq θ)]; ring
private lemma tri_m3_isBigO (a₀ R₀ θ : ℝ) : (fun r : ℝ ↦ triangularM3 a₀ (triAu R₀ θ * r)
    (triAv R₀ θ * r) - triM3c a₀ R₀ (Real.cos θ) (Real.sin θ) * r ^ 2) =O[𝓝 0] (fun r ↦ r ^ 4) :=
  ((isBigO_sin_prod2 (triAu R₀ θ) (triAv R₀ θ)).const_mul_left (Real.sqrt 3 * a₀)).congr_left
    fun r ↦ by
      rw [triangularM3_def]; dsimp only [triAu, triAv, triM3c]
      ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
private lemma tri_det_isBigO (a₀ R₀ θ : ℝ) : (fun r : ℝ ↦ triangularDynDet a₀ R₀
    (triAu R₀ θ * r) (triAv R₀ θ * r) - triD4 a₀ R₀ * r ^ 4) =O[𝓝 0] (fun r ↦ r ^ 6) :=
  ((isBigO_mul_pow (tri_m1_isBigO a₀ R₀ θ) (tri_m2_isBigO a₀ R₀ θ)).sub
    (isBigO_mul_pow (tri_m3_isBigO a₀ R₀ θ) (tri_m3_isBigO a₀ R₀ θ))).congr_left fun r ↦ by
    have hc2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := eq_sub_of_add_eq (Real.cos_sq_add_sin_sq θ)
    have hd4 : triM1c a₀ R₀ (Real.cos θ) (Real.sin θ) * triM2c a₀ R₀ (Real.cos θ) (Real.sin θ) -
        triM3c a₀ R₀ (Real.cos θ) (Real.sin θ) ^ 2 = triD4 a₀ R₀ := by
      dsimp only [triM1c, triM2c, triM3c, triD4]; rw [hc2]
      linear_combination -(9 * R₀ ^ 4 * a₀ ^ 2 / 16) * (by rw [mul_pow, hc2] :
        (Real.cos θ * Real.sin θ) ^ 2 = (1 - Real.sin θ ^ 2) * Real.sin θ ^ 2)
    rw [triangularDynDet_def, ← hd4]; ring
private lemma tri_det_eventually_ne {a₀ R₀ : ℝ} (hR₀ : 0 < R₀) (h2R1 : 0 < 2 * R₀ - a₀)
    (h2R3 : 0 < 2 * R₀ - 3 * a₀) (θ : ℝ) : ∀ᶠ r : ℝ in 𝓝[≠] 0,
    triangularDynDet a₀ R₀ (triAu R₀ θ * r) (triAv R₀ θ * r) ≠ 0 := (tendsto_ratio_of_isBigO
  (by dsimp only [triD4]; positivity) ((tri_det_isBigO a₀ R₀ θ).trans (isBigO_pow_le
  (by norm_num))) ((tri_det_isBigO a₀ R₀ θ).trans (isBigO_pow_le (by norm_num)))).1
private lemma tri_det_ray_ne {a₀ R₀ θ r : ℝ}
    (h : triangularDynDet a₀ R₀ (triAu R₀ θ * r) (triAv R₀ θ * r) ≠ 0) :
    triangularM1 a₀ R₀ ((r • !₂[Real.cos θ, Real.sin θ]) 0 * R₀ / 2)
        ((r • !₂[Real.cos θ, Real.sin θ]) 1 * Real.sqrt 3 * R₀ / 2) *
      triangularM2 a₀ R₀ ((r • !₂[Real.cos θ, Real.sin θ]) 0 * R₀ / 2)
        ((r • !₂[Real.cos θ, Real.sin θ]) 1 * Real.sqrt 3 * R₀ / 2) -
      triangularM3 a₀ ((r • !₂[Real.cos θ, Real.sin θ]) 0 * R₀ / 2)
        ((r • !₂[Real.cos θ, Real.sin θ]) 1 * Real.sqrt 3 * R₀ / 2) ^ 2 ≠ 0 := by
  rw [tri_ray_u, tri_ray_v, ← triangularDynDet_def]; exact h
private lemma tri_V0_isBigO (a₀ R₀ θ : ℝ) (α β : Fin 2) :
    (fun r : ℝ ↦ triangularStressVertex a₀ R₀ (triAu R₀ θ * r) (triAv R₀ θ * r) α β 0 -
      triV0c a₀ R₀ (Real.cos θ) (Real.sin θ) α β * r ^ 1) =O[𝓝 0] (fun r ↦ r ^ 3) := by
  have h2 := isBigO_cos_mul_sin (triAv R₀ θ) (triAu R₀ θ)
  have h01 : (fun r ↦ Real.sqrt 3 * (3 * a₀ - 2 * R₀) * Real.sin (triAv R₀ θ * r) *
      Real.cos (triAu R₀ θ * r) - 3 * (3 * a₀ - 2 * R₀) * R₀ / 2 * Real.sin θ * r ^ 1) =O[𝓝 0]
      (fun r ↦ r ^ 3) := ((isBigO_cos_mul_sin (triAu R₀ θ) (triAv R₀ θ)).const_mul_left
    (Real.sqrt 3 * (3 * a₀ - 2 * R₀))).congr_left fun r ↦ by
    dsimp only [triAu, triAv]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  revert α β; refine forall_fin2 (forall_fin2 ?_ ?_) (forall_fin2 ?_ ?_) <;>
    simp only [triangularStressVertex_def, triV0c]
  · exact (((isBigO_cos_mul_sin (triAu R₀ θ) (triAu R₀ θ)).const_mul_left (8 * a₀ - 8 * R₀)).add
      (h2.const_mul_left (7 * a₀ - 4 * R₀))).congr_left fun r ↦ by dsimp only [triAu, triAv]; ring
  · exact h01
  · exact h01
  · exact (h2.const_mul_left (-3 * a₀)).congr_left fun r ↦ by dsimp only [triAu, triAv]; ring
private lemma tri_V1_isBigO (a₀ R₀ θ : ℝ) (α β : Fin 2) :
    (fun r : ℝ ↦ triangularStressVertex a₀ R₀ (triAu R₀ θ * r) (triAv R₀ θ * r) α β 1 -
      triV1c a₀ R₀ (Real.cos θ) (Real.sin θ) α β * r ^ 1) =O[𝓝 0] (fun r ↦ r ^ 3) := by
  have h3 := isBigO_cos_mul_sin (triAu R₀ θ) (triAv R₀ θ)
  have h01 : (fun r ↦ ((8 * a₀ - 4 * R₀) * Real.cos (triAu R₀ θ * r) + (a₀ - 2 * R₀) *
      Real.cos (triAv R₀ θ * r)) * Real.sin (triAu R₀ θ * r) -
      (9 * a₀ - 6 * R₀) * R₀ / 2 * Real.cos θ * r ^ 1) =O[𝓝 0] (fun r ↦ r ^ 3) :=
    (((isBigO_cos_mul_sin (triAu R₀ θ) (triAu R₀ θ)).const_mul_left (8 * a₀ - 4 * R₀)).add
      ((isBigO_cos_mul_sin (triAv R₀ θ) (triAu R₀ θ)).const_mul_left (a₀ - 2 * R₀))).congr_left
      fun r ↦ by dsimp only [triAu, triAv]; ring
  revert α β; refine forall_fin2 (forall_fin2 ?_ ?_) (forall_fin2 ?_ ?_) <;>
    simp only [triangularStressVertex_def, triV1c]
  · exact (h3.const_mul_left (-Real.sqrt 3 * a₀)).congr_left fun r ↦ by
      dsimp only [triAu, triAv]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  · exact h01
  · exact h01
  · exact (h3.const_mul_left (Real.sqrt 3 * (5 * a₀ - 4 * R₀))).congr_left fun r ↦ by
      dsimp only [triAu, triAv]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
private lemma tri_Dx_isBigO (R₀ θ : ℝ) : (fun r : ℝ ↦ triangularSizeSourceX (triAu R₀ θ * r)
    (triAv R₀ θ * r) - (3 * R₀ / 2 * Real.cos θ) * r ^ 1) =O[𝓝 0] (fun r ↦ r ^ 3) :=
  (((isBigO_cos_mul_sin (triAu R₀ θ) (triAu R₀ θ)).const_mul_left 2).add
    (isBigO_cos_mul_sin (triAv R₀ θ) (triAu R₀ θ))).congr_left fun r ↦ by
    rw [triangularSizeSourceX_def]; dsimp only [triAu, triAv]; ring
private lemma tri_Dy_isBigO (R₀ θ : ℝ) : (fun r : ℝ ↦ triangularSizeSourceY (triAu R₀ θ * r)
    (triAv R₀ θ * r) - (3 * R₀ / 2 * Real.sin θ) * r ^ 1) =O[𝓝 0] (fun r ↦ r ^ 3) :=
  ((isBigO_cos_mul_sin (triAu R₀ θ) (triAv R₀ θ)).const_mul_left (Real.sqrt 3)).congr_left
    fun r ↦ by
      rw [triangularSizeSourceY_def]; dsimp only [triAu, triAv]
      ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
private lemma tri_Direct_isBigO (R₀ θ : ℝ) (α β : Fin 2) :
    (fun r : ℝ ↦ triangularDirectStress (triAu R₀ θ * r) (triAv R₀ θ * r) α β -
      (if α = β then 6 else 0)) =O[𝓝 0] (fun r ↦ r ^ 2) := by
  have hca := isBigO_cos_two_sub_one (triAu R₀ θ)
  have hcc : (fun r ↦ Real.cos (triAu R₀ θ * r) ^ 2 - 1) =O[𝓝 0] (fun r ↦ r ^ 2) :=
    (isBigO_mul_poly hca hca (isBigO_const0 1) (isBigO_const0 1) (m := 2) (by omega) (by omega)
      (by omega)).congr_left fun r ↦ by ring
  have hcv : (fun r ↦ Real.cos (triAu R₀ θ * r) * Real.cos (triAv R₀ θ * r) - 1) =O[𝓝 0]
      (fun r ↦ r ^ 2) := (((isBigO_cos_prod2 (triAu R₀ θ) (triAv R₀ θ)).trans (isBigO_pow_le
    (by norm_num))).add (isBigO_const_mul_pow (-((triAu R₀ θ ^ 2 + triAv R₀ θ ^ 2) / 2))
    2)).congr_left fun r ↦ by ring
  have hsv : (fun r ↦ -Real.sqrt 3 * Real.sin (triAu R₀ θ * r) * Real.sin (triAv R₀ θ * r) - 0)
      =O[𝓝 0] (fun r ↦ r ^ 2) := ((((isBigO_sin_prod2 (triAu R₀ θ) (triAv R₀ θ)).trans
    (isBigO_pow_le (by norm_num))).add (isBigO_const_mul_pow (triAu R₀ θ * triAv R₀ θ)
    2)).const_mul_left (-Real.sqrt 3)).congr_left fun r ↦ by ring
  revert α β; refine forall_fin2 (forall_fin2 ?_ ?_) (forall_fin2 ?_ ?_) <;>
    simp only [triangularDirectStress_def, Fin.reduceEq, ↓reduceIte]
  · exact ((hcc.const_mul_left 4).add hcv).congr_left fun r ↦ by ring
  · exact hsv
  · exact hsv
  · exact (hcv.const_mul_left 3).congr_left fun r ↦ by ring
private lemma tri_eigvec_cancel (a₀ R₀ c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    (triM1c a₀ R₀ c s * (3 * R₀ / 2 * c) + triM3c a₀ R₀ c s * (3 * R₀ / 2 * s) =
        -(9 * R₀ ^ 3 / 16) * (2 * R₀ - 3 * a₀) * c) ∧
      (triM3c a₀ R₀ c s * (3 * R₀ / 2 * c) + triM2c a₀ R₀ c s * (3 * R₀ / 2 * s) =
        -(9 * R₀ ^ 3 / 16) * (2 * R₀ - 3 * a₀) * s) :=
  ⟨by dsimp only [triM1c, triM3c]
      linear_combination -(9 * R₀ ^ 3 / 16) * (2 * R₀ - 3 * a₀) * c * hcs,
   by dsimp only [triM2c, triM3c]
      linear_combination -(9 * R₀ ^ 3 / 16) * (2 * R₀ - 3 * a₀) * s * hcs⟩

private lemma stressGreenSize_ray_tendsto {K a₀ R₀ : ℝ} (hK : 0 < K) (ha₀ : 0 < a₀)
    (hR₀ : 3 * a₀ / 2 < R₀) (θ : ℝ) (α β : Fin 2) (lim : ℝ)
    (hid : (K * R₀ * (R₀ - a₀) / (2 * a₀ ^ 3)) * ((if α = β then (6 : ℝ) else 0) * triD4 a₀ R₀ -
        (triV0c a₀ R₀ (Real.cos θ) (Real.sin θ) α β *
            (-(9 * R₀ ^ 3 / 16) * (2 * R₀ - 3 * a₀) * Real.cos θ) +
          triV1c a₀ R₀ (Real.cos θ) (Real.sin θ) α β *
            (-(9 * R₀ ^ 3 / 16) * (2 * R₀ - 3 * a₀) * Real.sin θ))) = lim * triD4 a₀ R₀) :
    Tendsto (fun r : ℝ ↦
      stressGreenSize (triangularNeighbors R₀) (triangularRefForce K a₀ R₀)
        (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j))
        (fun j ↦ bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j))
        (r • !₂[Real.cos θ, Real.sin θ]) α β) (𝓝[≠] 0) (𝓝 (lim : ℂ)) := by
  have ⟨hR₀_pos, h2R1, h2R3⟩ : 0 < R₀ ∧ 0 < 2 * R₀ - a₀ ∧ 0 < 2 * R₀ - 3 * a₀ :=
    ⟨by linarith, by linarith, by linarith⟩
  have hd4_ne : triD4 a₀ R₀ ≠ 0 := by dsimp only [triD4]; positivity
  let M1 r := triangularM1 a₀ R₀ (triAu R₀ θ * r) (triAv R₀ θ * r)
  let M2 r := triangularM2 a₀ R₀ (triAu R₀ θ * r) (triAv R₀ θ * r)
  let M3 r := triangularM3 a₀ (triAu R₀ θ * r) (triAv R₀ θ * r)
  let SX r := triangularSizeSourceX (triAu R₀ θ * r) (triAv R₀ θ * r)
  let SY r := triangularSizeSourceY (triAu R₀ θ * r) (triAv R₀ θ * r)
  let DET r := triangularDynDet a₀ R₀ (triAu R₀ θ * r) (triAv R₀ θ * r)
  let gx r := M1 r * SX r + M3 r * SY r; let gy r := M3 r * SX r + M2 r * SY r
  let m1c := triM1c a₀ R₀ (Real.cos θ) (Real.sin θ)
  let m2c := triM2c a₀ R₀ (Real.cos θ) (Real.sin θ)
  let m3c := triM3c a₀ R₀ (Real.cos θ) (Real.sin θ)
  let dxc := 3 * R₀ / 2 * Real.cos θ; let dyc := 3 * R₀ / 2 * Real.sin θ
  have hgx : (fun r ↦ gx r - (m1c * dxc + m3c * dyc) * r ^ 3) =O[𝓝 0] (fun r ↦ r ^ 5) :=
    ((isBigO_mul_pow (tri_m1_isBigO a₀ R₀ θ) (tri_Dx_isBigO R₀ θ)).add
      (isBigO_mul_pow (tri_m3_isBigO a₀ R₀ θ) (tri_Dy_isBigO R₀ θ))).congr_left fun r ↦ by ring
  have hgy : (fun r ↦ gy r - (m3c * dxc + m2c * dyc) * r ^ 3) =O[𝓝 0] (fun r ↦ r ^ 5) :=
    ((isBigO_mul_pow (tri_m3_isBigO a₀ R₀ θ) (tri_Dx_isBigO R₀ θ)).add
      (isBigO_mul_pow (tri_m2_isBigO a₀ R₀ θ) (tri_Dy_isBigO R₀ θ))).congr_left fun r ↦ by ring
  let V0 r := triangularStressVertex a₀ R₀ (triAu R₀ θ * r) (triAv R₀ θ * r) α β 0
  let V1 r := triangularStressVertex a₀ R₀ (triAu R₀ θ * r) (triAv R₀ θ * r) α β 1
  let D0 r := triangularDirectStress (triAu R₀ θ * r) (triAv R₀ θ * r) α β
  let num r := (K * R₀ * (R₀ - a₀) / (2 * a₀ ^ 3)) * (D0 r * DET r - (V0 r * gx r + V1 r * gy r))
  have hnum_real : (fun r ↦ num r - (lim * triD4 a₀ R₀) * r ^ 4) =O[𝓝 0] (fun r ↦ r ^ 5) := by
    refine ((((isBigO_mul_poly (tri_Direct_isBigO R₀ θ α β) (tri_det_isBigO a₀ R₀ θ)
      (isBigO_const0 _) (isBigO_const_mul_pow _ 4) (m := 6) (by omega) (by omega)
      (by omega)).sub ((isBigO_mul_pow (tri_V0_isBigO a₀ R₀ θ α β) hgx).add (isBigO_mul_pow
      (tri_V1_isBigO a₀ R₀ θ α β) hgy))).const_mul_left (K * R₀ * (R₀ - a₀) / (2 * a₀ ^ 3))).trans
      (isBigO_pow_le (by norm_num : 5 ≤ 6))).congr_left fun r ↦ ?_
    rcases tri_eigvec_cancel a₀ R₀ (Real.cos θ) (Real.sin θ) (Real.cos_sq_add_sin_sq θ) with
      ⟨hegx, hegy⟩
    dsimp only [num, D0, DET, V0, V1, gx, gy, M1, M2, M3, SX, SY, m1c, m2c, m3c, dxc, dyc]
    rw [← hid, ← hegx, ← hegy]; ring
  rw [show lim = (lim * triD4 a₀ R₀) / triD4 a₀ R₀ by field_simp [hd4_ne]]
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_ratio_of_isBigO hd4_ne
    hnum_real ((tri_det_isBigO a₀ R₀ θ).trans (isBigO_pow_le (by norm_num : 5 ≤ 6)))).2).congr'
    ?_
  filter_upwards [tri_det_eventually_ne hR₀_pos h2R1 h2R3 θ] with r hr_det
  rw [stressGreenSize_triangular_eq hK.ne' ha₀.ne' hR₀_pos.ne' _ (tri_det_ray_ne hr_det) α β,
    tri_ray_u, tri_ray_v]; refine congrArg Complex.ofReal ?_
  dsimp only [Function.comp_apply, num]
  rw [mul_div_assoc, sub_div, mul_div_cancel_right₀ (D0 r)
    (by simpa [DET, triangularDynDet_def] using hr_det)]

/-- Small-`k` convergence of all four components of the 2D triangular size-disorder stress
Green's function `S_{αβ}(r (cos θ, sin θ))` along `r → 0` (`r ≠ 0`). -/
theorem stressGreenSize_triangular_tendsto {K a₀ R₀ : ℝ} (hK : 0 < K) (ha₀ : 0 < a₀)
    (hR₀ : 3 * a₀ / 2 < R₀) (θ : ℝ) :
    let S := fun r : ℝ ↦
      stressGreenSize (triangularNeighbors R₀) (triangularRefForce K a₀ R₀)
        (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j))
        (fun j ↦ bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j))
        (r • !₂[Real.cos θ, Real.sin θ])
    Tendsto (fun r ↦ S r 0 0) (𝓝[≠] 0) (𝓝 (triangularSizeLimitXX K a₀ R₀ θ : ℂ)) ∧
      Tendsto (fun r ↦ S r 1 1) (𝓝[≠] 0) (𝓝 (triangularSizeLimitYY K a₀ R₀ θ : ℂ)) ∧
      Tendsto (fun r ↦ S r 0 1) (𝓝[≠] 0) (𝓝 (triangularSizeLimitXY K a₀ R₀ θ : ℂ)) ∧
      Tendsto (fun r ↦ S r 1 0) (𝓝[≠] 0) (𝓝 (triangularSizeLimitXY K a₀ R₀ θ : ℂ)) := by
  have h2R1 : 2 * R₀ - a₀ ≠ 0 := by linarith
  have hCD : triangularC R₀ K a₀ * triD4 a₀ R₀ =
      27 * K * R₀ ^ 5 * (R₀ - a₀) * (2 * R₀ - 3 * a₀) / (32 * a₀ ^ 2) := by
    rw [triangularC_def, triD4, div_mul_div_comm,
      show ((2 * R₀ - a₀) * a₀ ^ 2) * 64 = (64 * a₀ ^ 2) * (2 * R₀ - a₀) by ring,
      show (6 * K * R₀ * (R₀ - a₀)) * (9 * R₀ ^ 4 * (2 * R₀ - a₀) * (2 * R₀ - 3 * a₀)) =
        (54 * K * R₀ ^ 5 * (R₀ - a₀) * (2 * R₀ - 3 * a₀)) * (2 * R₀ - a₀) by ring,
      mul_div_mul_right _ _ h2R1]; ring
  have hc2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := eq_sub_of_add_eq (Real.cos_sq_add_sin_sq θ)
  refine ⟨stressGreenSize_ray_tendsto hK ha₀ hR₀ θ 0 0 _ ?_,
    stressGreenSize_ray_tendsto hK ha₀ hR₀ θ 1 1 _ ?_,
    stressGreenSize_ray_tendsto hK ha₀ hR₀ θ 0 1 _ ?_,
    stressGreenSize_ray_tendsto hK ha₀ hR₀ θ 1 0 _ ?_⟩ <;>
    · simp only [triangularSizeLimitXX_def, triangularSizeLimitYY_def, triangularSizeLimitXY_def]
      rw [mul_right_comm (triangularC R₀ K a₀), hCD]
      simp only [triangularSizeAng_zero_zero, triangularSizeAng_one_one,
        triangularSizeAng_zero_one, Fin.reduceEq, ↓reduceIte]
      dsimp only [triD4, triV0c, triV1c]; field_simp [ha₀.ne']; (try simp only [hc2]); ring

/-- Local pressure Green's function `P(k) = (S_{xx}(k) + S_{yy}(k)) / 2` for particle-size
disorder in the 2D triangular lattice. -/
noncomputable def triangularPressureGreenSize (K a₀ R₀ : ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  let S := stressGreenSize (triangularNeighbors R₀) (triangularRefForce K a₀ R₀)
    (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j))
    (fun j ↦ bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j)) k
  (S 0 0 + S 1 1) / 2

theorem triangularPressureGreenSize_def (K a₀ R₀ : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    triangularPressureGreenSize K a₀ R₀ k =
      (stressGreenSize (triangularNeighbors R₀) (triangularRefForce K a₀ R₀)
          (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j))
          (fun j ↦ bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j)) k 0 0 +
        stressGreenSize (triangularNeighbors R₀) (triangularRefForce K a₀ R₀)
          (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j))
          (fun j ↦ bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j))
          k 1 1) / 2 := by rfl

/-- Sixfold quadratic pressure correction coefficient `f₁(θ) = -(a₀ / 3)² cos²(3θ)` at
`R₀ = 2 * a₀`. -/
noncomputable def triangularPressureF1 (a₀ θ : ℝ) : ℝ := -((a₀ / 3) ^ 2) * Real.cos (3 * θ) ^ 2
theorem triangularPressureF1_def (a₀ θ : ℝ) :
    triangularPressureF1 a₀ θ = -((a₀ / 3) ^ 2) * Real.cos (3 * θ) ^ 2 := by rfl

private lemma cos_three_mul_sq (θ : ℝ) :
    Real.cos (3 * θ) ^ 2 = (1 - Real.sin θ ^ 2) * (1 - 4 * Real.sin θ ^ 2) ^ 2 := by
  have hc2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := eq_sub_of_add_eq (Real.cos_sq_add_sin_sq θ)
  rw [show 3 * θ = 2 * θ + θ by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
  rw [show ((2 * Real.cos θ ^ 2 - 1) * Real.cos θ - 2 * Real.sin θ * Real.cos θ * Real.sin θ) ^ 2
    = Real.cos θ ^ 2 * (2 * Real.cos θ ^ 2 - 1 - 2 * Real.sin θ ^ 2) ^ 2 by ring, hc2]; ring

/-- At `R₀ = 2 * a₀`, the normalized pressure Green's function `P(r (cos θ, sin θ)) / (2 K / a₀)`
matches `1 + f₁(θ) r² + f₁(θ)² r⁴` up to `o(r⁴)` as `r → 0` (`r ≠ 0`). -/
theorem pressureGreenSize_triangular_O4_at_2a0 {K a₀ : ℝ} (hK : 0 < K) (ha₀ : 0 < a₀) (θ : ℝ) :
    let P := fun r : ℝ ↦
      triangularPressureGreenSize K a₀ (2 * a₀) (r • !₂[Real.cos θ, Real.sin θ])
    let f1 := triangularPressureF1 a₀ θ
    Tendsto (fun r : ℝ ↦ (P r / (((2 * K / a₀ : ℝ) : ℂ)) -
        ((1 + f1 * r ^ 2 + f1 ^ 2 * r ^ 4 : ℝ) : ℂ)) / (r ^ 4 : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
  set c := Real.cos θ; set s := Real.sin θ; set u0 := a₀ * c; set v0 := Real.sqrt 3 * a₀ * s
  have hc2 : c ^ 2 = 1 - s ^ 2 := eq_sub_of_add_eq (Real.cos_sq_add_sin_sq θ)
  have ⟨hc3, hc4, hc6, hc8⟩ : c ^ 3 = c * (1 - s ^ 2) ∧ c ^ 4 = (1 - s ^ 2) ^ 2 ∧
      c ^ 6 = (1 - s ^ 2) ^ 3 ∧ c ^ 8 = (1 - s ^ 2) ^ 4 :=
    ⟨by rw [pow_succ, hc2]; ring, by rw [← hc2]; ring, by rw [← hc2]; ring, by rw [← hc2]; ring⟩
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ⟨hsq34, hsq36⟩ : Real.sqrt 3 ^ 4 = 9 ∧ Real.sqrt 3 ^ 6 = 27 :=
    ⟨by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq3]; norm_num,
     by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, hsq3]; norm_num⟩
  have hcu := cos_mul_taylor6_isBigO u0; have hcv := cos_mul_taylor6_isBigO v0
  have hc2u := cos_mul_taylor6_isBigO (2 * u0)
  have hsu := sin_mul_taylor5_isBigO u0; have hsv := sin_mul_taylor5_isBigO v0
  have hcu_cv := isBigO_poly0246_mul hcu hcv; have hcu_sq := isBigO_poly0246_mul hcu hcu
  have hsu_sv := isBigO_poly3_mul (d₁ := 1) (d₂ := 1) hsu hsv
  let M1 r := triangularM1 a₀ (2 * a₀) (u0 * r) (v0 * r)
  let M2 r := triangularM2 a₀ (2 * a₀) (u0 * r) (v0 * r)
  let M3 r := triangularM3 a₀ (u0 * r) (v0 * r)
  let SX r := triangularSizeSourceX (u0 * r) (v0 * r)
  let SY r := triangularSizeSourceY (u0 * r) (v0 * r)
  let DET r := triangularDynDet a₀ (2 * a₀) (u0 * r) (v0 * r)
  set m1_2 := a₀ * (-(3 / 2) * (c ^ 2 + 3 * s ^ 2) * a₀ ^ 2)
  set m1_4 := a₀ * ((c ^ 4 / 8 + 9 * c ^ 2 * s ^ 2 / 4 + 9 * s ^ 4 / 8) * a₀ ^ 4)
  set m1_6 := a₀ * (-(c ^ 6 / 240 + 3 * c ^ 4 * s ^ 2 / 16 +
    9 * c ^ 2 * s ^ 4 / 16 + 9 * s ^ 6 / 80) * a₀ ^ 6)
  have hm1_big : (fun r ↦ M1 r - (m1_2 * r ^ 2 + m1_4 * r ^ 4 + m1_6 * r ^ 6)) =O[𝓝 0]
      (fun r ↦ r ^ 8) := (hcu_cv.const_mul_left (3 * a₀)).congr_left fun r ↦ by
    dsimp only [M1]; rw [triangularM1_def]; dsimp only [u0, v0, m1_2, m1_4, m1_6]
    ring_nf; simp only [hsq3, hsq34, hsq36]; ring
  set m2_2 := a₀ * (-(3 / 2) * (3 * c ^ 2 + s ^ 2) * a₀ ^ 2)
  set m2_4 := a₀ * ((11 * c ^ 4 / 8 + 3 * c ^ 2 * s ^ 2 / 4 + 3 * s ^ 4 / 8) * a₀ ^ 4)
  set m2_6 := a₀ * (-(43 * c ^ 6 / 240 + c ^ 4 * s ^ 2 / 16 +
    3 * c ^ 2 * s ^ 4 / 16 + 3 * s ^ 6 / 80) * a₀ ^ 6)
  have hm2_big : (fun r ↦ M2 r - (m2_2 * r ^ 2 + m2_4 * r ^ 4 + m2_6 * r ^ 6)) =O[𝓝 0]
      (fun r ↦ r ^ 8) := (((hc2u.const_mul_left 2).add hcu_cv).const_mul_left a₀).congr_left
    fun r ↦ by
      dsimp only [M2]; rw [triangularM2_def, show 2 * (u0 * r) = 2 * u0 * r by ring]
      dsimp only [u0, v0, m2_2, m2_4, m2_6]; ring_nf; simp only [hsq3, hsq34, hsq36]; ring
  set m3_2 := a₀ * ((3 * c * s) * a₀ ^ 2)
  set m3_4 := a₀ * ((c * s * (-c ^ 2 - 3 * s ^ 2) / 2) * a₀ ^ 4)
  set m3_6 := a₀ * ((c * s * (c ^ 4 + 10 * c ^ 2 * s ^ 2 + 9 * s ^ 4) / 40) * a₀ ^ 6)
  have hm3_big : (fun r ↦ M3 r - (m3_2 * r ^ 2 + m3_4 * r ^ 4 + m3_6 * r ^ 6)) =O[𝓝 0]
      (fun r ↦ r ^ 8) := (hsu_sv.const_mul_left (Real.sqrt 3 * a₀)).congr_left fun r ↦ by
    dsimp only [M3]; rw [triangularM3_def]; dsimp only [u0, v0, m3_2, m3_4, m3_6]
    ring_nf; simp only [hsq3, hsq34, hsq36]; ring
  set d4 := (27 / 4 : ℝ) * a₀ ^ 6
  set d6 := -(3 * (32 * s ^ 6 - 48 * s ^ 4 + 18 * s ^ 2 + 7) / 8) * a₀ ^ 8
  set d8 := (3 * (8 * s ^ 2 + 1) * (64 * s ^ 4 - 104 * s ^ 2 + 49) / 320) * a₀ ^ 10
  have hdet_big : (fun r ↦ DET r - (d4 * r ^ 4 + d6 * r ^ 6 + d8 * r ^ 8)) =O[𝓝 0]
      (fun r ↦ r ^ 10) := ((isBigO_poly3_mul (d₁ := 2) (d₂ := 2) hm1_big hm2_big).sub
    (isBigO_poly3_mul (d₁ := 2) (d₂ := 2) hm3_big hm3_big)).congr_left fun r ↦ by
    dsimp only [DET, M1, M2, M3]; rw [triangularDynDet_def]
    dsimp only [m1_2, m1_4, m1_6, m2_2, m2_4, m2_6, m3_2, m3_4, m3_6, d4, d6, d8]
    ring_nf; simp only [hc2, hc4, hc6, hc8]; ring
  set dx1 := 3 * c * a₀; set dx3 := -(3 / 2) * c * a₀ ^ 3
  set dx5 := (11 * c ^ 5 + 10 * c ^ 3 * s ^ 2 + 15 * c * s ^ 4) / 40 * a₀ ^ 5
  have hdx_poly : (fun r ↦ SX r - (dx1 * r ^ 1 + dx3 * r ^ 3 + dx5 * r ^ 5)) =O[𝓝 0]
      (fun r ↦ r ^ 7) :=
    (isBigO_poly3_mul (d₁ := 0) (d₂ := 1) (f := fun r ↦ 2 * Real.cos (u0 * r) + Real.cos (v0 * r))
      (p₀ := 3) (p₂ := -(u0 ^ 2 + v0 ^ 2 / 2)) (p₄ := u0 ^ 4 / 12 + v0 ^ 4 / 24)
      ((((cos_mul_taylor4_isBigO u0).const_mul_left 2).add (cos_mul_taylor4_isBigO v0)).congr_left
        fun r ↦ by simp only [pow_zero, mul_one]; ring) hsu).congr_left fun r ↦ by
      dsimp only [SX]; rw [triangularSizeSourceX_def]; dsimp only [u0, v0, dx1, dx3, dx5]
      simp only [pow_one]; ring_nf; simp only [hsq3, hsq34, hc3]; ring
  set dy1 := 3 * s * a₀; set dy3 := -(3 / 2) * s * a₀ ^ 3
  set dy5 := (5 * c ^ 4 * s + 30 * c ^ 2 * s ^ 3 + 9 * s ^ 5) / 40 * a₀ ^ 5
  have hdy_poly : (fun r ↦ SY r - (dy1 * r ^ 1 + dy3 * r ^ 3 + dy5 * r ^ 5)) =O[𝓝 0]
      (fun r ↦ r ^ 7) :=
    ((isBigO_poly3_mul (d₁ := 0) (d₂ := 1) (cos_mul_taylor4_isBigO u0) hsv).const_mul_left
      (Real.sqrt 3)).congr_left fun r ↦ by
      dsimp only [SY]; rw [triangularSizeSourceY_def]; dsimp only [u0, v0, dy1, dy3, dy5]
      simp only [pow_one]; ring_nf; simp only [hsq3, hsq34, hsq36, hc2]; ring
  set q4 := -(27 / 2 : ℝ) * a₀ ^ 6
  set q6 := 9 * (32 * s ^ 6 - 48 * s ^ 4 + 18 * s ^ 2 + 13) / 8 * a₀ ^ 8
  set q8 := -(3 * (896 * s ^ 6 - 1344 * s ^ 4 + 504 * s ^ 2 + 187) / 80) * a₀ ^ 10
  let QUAD r := a₀ * (M1 r * SX r ^ 2 + 2 * M3 r * (SX r * SY r) + M2 r * SY r ^ 2)
  have hquad_big : (fun r ↦ QUAD r - (q4 * r ^ 4 + q6 * r ^ 6 + q8 * r ^ 8)) =O[𝓝 0]
      (fun r ↦ r ^ 10) := ((((isBigO_poly3_mul (d₁ := 2) (d₂ := 2) hm1_big (isBigO_poly3_mul
    (d₁ := 1) (d₂ := 1) hdx_poly hdx_poly)).add ((isBigO_poly3_mul (d₁ := 2) (d₂ := 2) hm3_big
    (isBigO_poly3_mul (d₁ := 1) (d₂ := 1) hdx_poly hdy_poly)).const_mul_left 2)).add
    (isBigO_poly3_mul (d₁ := 2) (d₂ := 2) hm2_big (isBigO_poly3_mul (d₁ := 1) (d₂ := 1)
    hdy_poly hdy_poly))).const_mul_left a₀).congr_left fun r ↦ by
    dsimp only [QUAD, m1_2, m1_4, m1_6, m2_2, m2_4, m2_6, m3_2, m3_4, m3_6, dx1, dx3, dx5,
      dy1, dy3, dy5, q4, q6, q8]; ring_nf; simp only [hc2, hc4, hc6, hc8]; ring
  let LEAD r := Real.cos (u0 * r) ^ 2 + Real.cos (u0 * r) * Real.cos (v0 * r) + 1
  have hlead_big : (fun r ↦ LEAD r - (3 * r ^ 0 + -(3 / 2) * a₀ ^ 2 * r ^ 2 +
      3 / 8 * a₀ ^ 4 * r ^ 4)) =O[𝓝 0] (fun r ↦ r ^ 6) := (((hcu_sq.add hcu_cv).trans
    (isBigO_pow_le (by norm_num : 6 ≤ 8))).add (isBigO_const_mul_pow (-(u0 ^ 6 / 720) * 2 -
    (u0 ^ 2 / 2) * (u0 ^ 4 / 24) * 2 + (-(u0 ^ 6 / 720) - (u0 ^ 2 / 2) * (v0 ^ 4 / 24) -
    (u0 ^ 4 / 24) * (v0 ^ 2 / 2) - v0 ^ 6 / 720)) 6)).congr_left fun r ↦ by
    dsimp only [LEAD, u0, v0]; simp only [pow_zero, mul_one]; ring_nf
    simp only [hsq3, hsq34, hc2, hc4]; ring
  set f1 := triangularPressureF1 a₀ θ
  have hf1_eq : f1 = -(a₀ ^ 2 / 9) * ((1 - s ^ 2) * (1 - 4 * s ^ 2) ^ 2) := by
    dsimp only [f1]; rw [triangularPressureF1_def, cos_three_mul_sq]; ring
  have hrhs_big : (fun r ↦ DET r * (1 + f1 * r ^ 2 + f1 ^ 2 * r ^ 4) - (d4 * r ^ 4 +
      (d6 + d4 * f1) * r ^ 6 + (d8 + d6 * f1 + d4 * f1 ^ 2) * r ^ 8)) =O[𝓝 0] (fun r ↦ r ^ 10) :=
    (isBigO_poly3_mul (d₁ := 0) (d₂ := 4) (f := fun r ↦ 1 + f1 * r ^ 2 + f1 ^ 2 * r ^ 4)
      (p₀ := 1) (p₂ := f1) (p₄ := f1 ^ 2) ((Asymptotics.isBigO_zero _ _).congr_left fun r ↦ by
      simp) hdet_big).congr_left fun r ↦ by ring
  let NUM r := LEAD r * DET r + QUAD r - DET r * (1 + f1 * r ^ 2 + f1 ^ 2 * r ^ 4)
  have hdiff_O9 : NUM =O[𝓝 0] (fun r ↦ r ^ 9) := (((isBigO_poly3_mul (d₁ := 0) (d₂ := 4)
    hlead_big hdet_big |>.add hquad_big).sub hrhs_big).trans
    (isBigO_pow_le (by norm_num : 9 ≤ 10))).congr_left fun r ↦ by
    have hc4' : 3 * d4 + q4 = d4 := by dsimp only [d4, q4]; ring
    have hc6' : (3 * d6 + -(3 / 2) * a₀ ^ 2 * d4) + q6 = d6 + d4 * f1 := by
      dsimp only [d4, d6, q6]; rw [hf1_eq]; ring
    have hc8' : (3 * d8 + -(3 / 2) * a₀ ^ 2 * d6 + 3 / 8 * a₀ ^ 4 * d4) + q8 =
        d8 + d6 * f1 + d4 * f1 ^ 2 := by dsimp only [d4, d6, d8, q8]; rw [hf1_eq]; ring
    dsimp only [NUM]; linear_combination -(hc4' * r ^ 4 + hc6' * r ^ 6 + hc8' * r ^ 8)
  have hden_big : (fun r ↦ DET r * r ^ 4 - d4 * r ^ 8) =O[𝓝 0] (fun r ↦ r ^ 9) :=
    ((((hdet_big.trans (isBigO_pow_le (by norm_num : 5 ≤ 10))).add
      (isBigO_const_mul_pow_le d6 6 (by norm_num))).add (isBigO_const_mul_pow_le d8 8
      (by norm_num))).mul (isBigO_const_mul_pow 1 4)).congr_left (fun r ↦ by ring) |>.congr_right
      fun r ↦ by ring
  have hratio := tendsto_ratio_of_isBigO (num := NUM) (c := 0) (k := 8) (by positivity)
    (hdiff_O9.congr_left fun r ↦ by ring) hden_big
  refine (by simpa only [Function.comp_def, zero_div, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hratio.2 :
    Tendsto (fun r : ℝ ↦ ((NUM r / (DET r * r ^ 4) : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 0)).congr' ?_
  filter_upwards [hratio.1, self_mem_nhdsWithin] with r hr hr0
  have hr_det : DET r ≠ 0 := fun h0 ↦ hr (by simp [h0])
  let k : EuclideanSpace ℝ (Fin 2) := r • !₂[c, s]
  have hru : k 0 * (2 * a₀) / 2 = u0 * r := by simp [k, u0]; ring
  have hrv : k 1 * Real.sqrt 3 * (2 * a₀) / 2 = v0 * r := by simp [k, v0]; ring
  have hdet_k : triangularM1 a₀ (2 * a₀) (k 0 * (2 * a₀) / 2) (k 1 * Real.sqrt 3 * (2 * a₀) / 2) *
      triangularM2 a₀ (2 * a₀) (k 0 * (2 * a₀) / 2) (k 1 * Real.sqrt 3 * (2 * a₀) / 2) -
      triangularM3 a₀ (k 0 * (2 * a₀) / 2) (k 1 * Real.sqrt 3 * (2 * a₀) / 2) ^ 2 ≠ 0 := by
    rw [hru, hrv, ← triangularDynDet_def]; exact hr_det
  rw [triangularPressureGreenSize_def,
    stressGreenSize_triangular_eq hK.ne' ha₀.ne' (by positivity) k hdet_k 0 0,
    stressGreenSize_triangular_eq hK.ne' ha₀.ne' (by positivity) k hdet_k 1 1, hru, hrv]
  simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_add, ← Complex.ofReal_div,
    ← Complex.ofReal_sub, ← Complex.ofReal_pow]; congr 1
  dsimp only [NUM, QUAD, DET, M1, M2, M3, SX, SY] at hr_det ⊢
  set d0 := triangularDirectStress (u0 * r) (v0 * r) 0 0
  set d1 := triangularDirectStress (u0 * r) (v0 * r) 1 1
  set v00 := triangularStressVertex a₀ (2 * a₀) (u0 * r) (v0 * r) 0 0 0
  set v01 := triangularStressVertex a₀ (2 * a₀) (u0 * r) (v0 * r) 0 0 1
  set v10 := triangularStressVertex a₀ (2 * a₀) (u0 * r) (v0 * r) 1 1 0
  set v11 := triangularStressVertex a₀ (2 * a₀) (u0 * r) (v0 * r) 1 1 1
  set detv := triangularDynDet a₀ (2 * a₀) (u0 * r) (v0 * r)
  set m1v := triangularM1 a₀ (2 * a₀) (u0 * r) (v0 * r)
  set m2v := triangularM2 a₀ (2 * a₀) (u0 * r) (v0 * r)
  set m3v := triangularM3 a₀ (u0 * r) (v0 * r)
  set sxv := triangularSizeSourceX (u0 * r) (v0 * r)
  set syv := triangularSizeSourceY (u0 * r) (v0 * r)
  have hdir : d0 + d1 = 4 * LEAD r := by
    simp only [d0, d1, LEAD, triangularDirectStress_def]; ring
  have hv0 : v00 + v10 = -4 * a₀ * sxv := by
    simp only [v00, v10, sxv, triangularStressVertex_def, triangularSizeSourceX_def]; ring
  have hv1 : v01 + v11 = -4 * a₀ * syv := by
    simp only [v01, v11, syv, triangularStressVertex_def, triangularSizeSourceY_def]; ring
  have hrhs : (d0 - (v00 * (m1v * sxv + m3v * syv) + v01 * (m3v * sxv + m2v * syv)) / detv) +
      (d1 - (v10 * (m1v * sxv + m3v * syv) + v11 * (m3v * sxv + m2v * syv)) / detv) =
      4 * LEAD r + 4 * a₀ * (m1v * sxv ^ 2 + 2 * m3v * (sxv * syv) + m2v * syv ^ 2) / detv := by
    linear_combination hdir - ((m1v * sxv + m3v * syv) / detv) * hv0 -
      ((m3v * sxv + m2v * syv) / detv) * hv1
  rw [← mul_add, hrhs]; field_simp [hK.ne', ha₀.ne', hr_det, hr0]; ring

/-- Errata verification for Eq. (569): substituting `|k|²` instead of `|k|⁴` on the `f₂` term
produces a nonvanishing `O(|k|²)` residual `-f₁(θ)² ≠ 0` at `θ = 0` when `a₀ > 0`. -/
theorem errata_pressureGreenSize_eq569_power {K a₀ : ℝ} (hK : 0 < K) (ha₀ : 0 < a₀) (θ : ℝ) :
    let P := fun r : ℝ ↦
      triangularPressureGreenSize K a₀ (2 * a₀) (r • !₂[Real.cos θ, Real.sin θ])
    let f1 := triangularPressureF1 a₀ θ
    Tendsto (fun r : ℝ ↦ (P r / (((2 * K / a₀ : ℝ) : ℂ)) -
        ((1 + f1 * r ^ 2 + f1 ^ 2 * r ^ 2 : ℝ) : ℂ)) / (r ^ 2 : ℂ)) (𝓝[≠] 0)
      (𝓝 (-(f1 ^ 2 : ℂ))) ∧ (θ = 0 → -(triangularPressureF1 a₀ θ ^ 2) ≠ 0) := by
  refine ⟨?_, fun h ↦ by subst h; rw [triangularPressureF1_def]; simp [ha₀.ne']⟩
  have hr2 : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).pow 2
  have hsub := (((pressureGreenSize_triangular_O4_at_2a0 hK ha₀ θ).mul hr2).sub_const
    ((triangularPressureF1 a₀ θ : ℂ) ^ 2)).add
    (hr2.const_mul ((triangularPressureF1 a₀ θ : ℂ) ^ 2))
  simp only [mul_zero, zero_sub, add_zero] at hsub; refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr; push_cast; field_simp [hrC]; ring
/-! ### 4. Marginally Jammed VCTG Limit and Voigt Continuum Tensor -/

private lemma triSizeAng_continuous (a₀ θ : ℝ) (p q : Fin 2) :
    Continuous fun R₀ ↦ triangularSizeAng R₀ a₀ θ p q := by
  fin_cases p <;> fin_cases q <;> simp only [triangularSizeAng_def] <;> fun_prop

/-- Marginally jammed limit `R₀ → 2 a₀` of the 2D triangular size-disorder stress Green's
functions, reproducing the isotropic VCTG angular dependence (Eq. 637). -/
theorem stressGreenSize_limit_at_two_a0 {a₀ : ℝ} (ha₀ : 0 < a₀) (K θ : ℝ) :
    Tendsto (fun R₀ ↦ triangularSizeLimitXX K a₀ R₀ θ) (𝓝 (2 * a₀))
        (𝓝 ((4 * K / a₀) * Real.sin θ ^ 2)) ∧
      Tendsto (fun R₀ ↦ triangularSizeLimitYY K a₀ R₀ θ) (𝓝 (2 * a₀))
        (𝓝 ((4 * K / a₀) * Real.cos θ ^ 2)) ∧
      Tendsto (fun R₀ ↦ triangularSizeLimitXY K a₀ R₀ θ) (𝓝 (2 * a₀))
        (𝓝 (-(4 * K / a₀) * Real.cos θ * Real.sin θ)) := by
  have hden : (2 * (2 * a₀) - a₀) * a₀ ^ 2 ≠ 0 := by ring_nf; positivity
  have hC : Tendsto (fun R₀ ↦ triangularC R₀ K a₀) (𝓝 (2 * a₀)) (𝓝 (4 * K / a₀)) := by
    simpa [triangularC_at_two_a0 ha₀.ne' K] using (show ContinuousAt
      (fun R₀ ↦ triangularC R₀ K a₀) (2 * a₀) by
      simp only [triangularC_def]; fun_prop (disch := exact hden)).tendsto
  have h2 : (2 * a₀) / a₀ = 2 := by field_simp [ha₀.ne']
  have hL (p q : Fin 2) := hC.mul ((triSizeAng_continuous a₀ θ p q).tendsto (2 * a₀))
  refine ⟨?_, ?_, ?_⟩
  · rw [show (4 * K / a₀) * Real.sin θ ^ 2 = (4 * K / a₀) * triangularSizeAng (2 * a₀) a₀ θ 0 0
      by simp only [triangularSizeAng_zero_zero, h2]; ring]; exact hL 0 0
  · rw [show (4 * K / a₀) * Real.cos θ ^ 2 = (4 * K / a₀) * triangularSizeAng (2 * a₀) a₀ θ 1 1
      by simp only [triangularSizeAng_one_one, h2]; ring]; exact hL 1 1
  · rw [show -(4 * K / a₀) * Real.cos θ * Real.sin θ = (4 * K / a₀) *
      triangularSizeAng (2 * a₀) a₀ θ 0 1 by
      simp only [triangularSizeAng_zero_one, mul_div_assoc, h2]; ring]; exact hL 0 1

/-- Globally valid VCTG square-root form of `S_{αβ}(R₀ = 2 a₀)` (Eq. 637 repaired with the
quadrant sign on `S_{xy}`, since `√(k² - k_x²) √(k² - k_y²) = |k_x k_y|`). -/
theorem stressGreenSize_vctg_sqrt_eq {a₀ r θ : ℝ} (ha₀ : 0 < a₀) (K : ℝ) (hr : 0 < r) :
    let kx := r * Real.cos θ; let ky := r * Real.sin θ; let k2 := kx ^ 2 + ky ^ 2
    triangularSizeLimitXX K a₀ (2 * a₀) θ =
        (triangularC (2 * a₀) K a₀ / k2) * (Real.sqrt (k2 - kx ^ 2) * Real.sqrt (k2 - kx ^ 2)) ∧
      triangularSizeLimitYY K a₀ (2 * a₀) θ =
        (triangularC (2 * a₀) K a₀ / k2) * (Real.sqrt (k2 - ky ^ 2) * Real.sqrt (k2 - ky ^ 2)) ∧
      triangularSizeLimitXY K a₀ (2 * a₀) θ =
        -(triangularC (2 * a₀) K a₀ / k2) *
          (if 0 ≤ Real.cos θ * Real.sin θ then 1 else -1) *
          (Real.sqrt (k2 - kx ^ 2) * Real.sqrt (k2 - ky ^ 2)) := by
  dsimp only
  have hsub1 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 - (r * Real.cos θ) ^ 2 =
      (r * Real.sin θ) ^ 2 := by ring
  have hsub2 : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 - (r * Real.sin θ) ^ 2 =
      (r * Real.cos θ) ^ 2 := by ring
  rw [hsub1, hsub2, ray_norm_sq, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
    triangularC_at_two_a0 ha₀.ne']
  have habs_sq (x : ℝ) : |x| * |x| = x ^ 2 := by rw [← abs_mul, abs_mul_self, sq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [triangularSizeLimitXX_def, triangularSizeAng_zero_zero, triangularC_at_two_a0
      ha₀.ne', habs_sq]
    field_simp [ha₀.ne', hr.ne']; ring
  · simp only [triangularSizeLimitYY_def, triangularSizeAng_one_one, triangularC_at_two_a0
      ha₀.ne', habs_sq]
    field_simp [ha₀.ne', hr.ne']; ring
  · simp only [triangularSizeLimitXY_def, triangularSizeAng_zero_one, triangularC_at_two_a0
      ha₀.ne']
    rw [abs_mul, abs_mul, abs_of_pos hr,
      show r * |Real.sin θ| * (r * |Real.cos θ|) = r ^ 2 * |Real.cos θ * Real.sin θ| by
        rw [abs_mul]; ring]
    split_ifs with hcs
    · rw [abs_of_nonneg hcs]; field_simp [ha₀.ne', hr.ne']; ring
    · rw [abs_of_neg (not_le.mp hcs)]; field_simp [ha₀.ne', hr.ne']; ring

/-- Continuum `3 × 3` Voigt response matrix `Φ̂` relating coarse-grained stress components
`(δσ_{xx}, δσ_{yy}, δσ_{xy})` to `(∂_y², ∂_x², -∂_x ∂_y) Ψ` (Eqs. 709–735). -/
noncomputable def voigtPhiMatrix (R₀ a₀ K : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let c := triangularC R₀ K a₀
  !![c * (R₀ / a₀ - 1), c * (2 - R₀ / a₀), 0; c * (2 - R₀ / a₀), c * (R₀ / a₀ - 1), 0;
     0, 0, c * (2 * R₀ / a₀ - 3)]

theorem voigtPhiMatrix_def (R₀ a₀ K : ℝ) : voigtPhiMatrix R₀ a₀ K =
    let c := triangularC R₀ K a₀
    !![c * (R₀ / a₀ - 1), c * (2 - R₀ / a₀), 0; c * (2 - R₀ / a₀), c * (R₀ / a₀ - 1), 0;
       0, 0, c * (2 * R₀ / a₀ - 3)] := by rfl

/-- Applying `(da / |k|²) Φ̂` to `![k_y², k_x², -k_x k_y]` reproduces
`da • ![S_{xx}, S_{yy}, S_{xy}]` identically (Eqs. 701, 714–724). -/
theorem voigtPhiMatrix_mulVec_eq {K a₀ R₀ r θ da : ℝ} (hr : r ≠ 0) :
    let k : EuclideanSpace ℝ (Fin 2) := r • !₂[Real.cos θ, Real.sin θ]
    (da / (k 0 ^ 2 + k 1 ^ 2)) • (voigtPhiMatrix R₀ a₀ K *ᵥ ![k 1 ^ 2, k 0 ^ 2, -(k 0 * k 1)]) =
      da • ![triangularSizeLimitXX K a₀ R₀ θ, triangularSizeLimitYY K a₀ R₀ θ,
        triangularSizeLimitXY K a₀ R₀ θ] := by
  ext i; simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    voigtPhiMatrix_def, Matrix.of_apply, PiLp.smul_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, triangularSizeLimitXX_def, triangularSizeLimitYY_def,
    triangularSizeLimitXY_def, triangularSizeAng_zero_zero, triangularSizeAng_one_one,
    triangularSizeAng_zero_one]
  rw [ray_norm_sq]; revert i; refine forall_fin3 ?_ ?_ ?_ <;>
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]; field_simp [hr]; ring

/-- At `R₀ = 2 * a₀`, `voigtPhiMatrix` collapses to `(4 * K / a₀) • 1` (Eq. 765). -/
theorem voigtPhiMatrix_at_two_a0 {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (K : ℝ) :
    voigtPhiMatrix (2 * a₀) a₀ K = (4 * K / a₀) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; rw [voigtPhiMatrix_def, triangularC_at_two_a0 ha₀]
  have h2 : (2 * a₀) / a₀ = 2 := by field_simp [ha₀]
  have h4 : 2 * (2 * a₀) / a₀ = 4 := by field_simp [ha₀]; ring
  fin_cases i <;> fin_cases j <;> simp [h2, h4] <;> ring

/-! ### 5. Small-`k` 2D Point-Force Stress Green's Functions (Appendix A.2) -/

/-- Small-`k` radial limit of `r * 𝒮^α_{αα}(r (cos θ, sin θ))` along force direction `(c, s)`. -/
noncomputable def triangularForceLimitSame (a₀ R₀ c s : ℝ) : ℂ := -2 * Complex.I *
    (((c * (s ^ 2 * (4 * R₀ - a₀) + c ^ 2 * (4 * R₀ - 5 * a₀)) / (2 * R₀ - a₀) : ℝ) : ℂ))
/-- Small-`k` radial limit of `r * 𝒮^α_{ββ}(r (cos θ, sin θ))` (`α ≠ β`). -/
noncomputable def triangularForceLimitOpp (a₀ R₀ c s : ℝ) : ℂ :=
  -2 * Complex.I * (((c * (c ^ 2 - 3 * s ^ 2) * a₀ / (2 * R₀ - a₀) : ℝ) : ℂ))
/-- Small-`k` radial limit of `r * 𝒮^α_{αβ}(r (cos θ, sin θ))` (`α ≠ β`). -/
noncomputable def triangularForceLimitCross (a₀ R₀ c s : ℝ) : ℂ := -2 * Complex.I *
    (((s * (c ^ 2 * (2 * R₀ - 5 * a₀) + s ^ 2 * (2 * R₀ - a₀)) / (2 * R₀ - a₀) : ℝ) : ℂ))

theorem triangularForceLimitSame_def (a₀ R₀ c s : ℝ) : triangularForceLimitSame a₀ R₀ c s =
    -2 * Complex.I * (((c * (s ^ 2 * (4 * R₀ - a₀) + c ^ 2 * (4 * R₀ - 5 * a₀)) /
      (2 * R₀ - a₀) : ℝ) : ℂ)) := by rfl
theorem triangularForceLimitOpp_def (a₀ R₀ c s : ℝ) : triangularForceLimitOpp a₀ R₀ c s =
    -2 * Complex.I * (((c * (c ^ 2 - 3 * s ^ 2) * a₀ / (2 * R₀ - a₀) : ℝ) : ℂ)) := by rfl
theorem triangularForceLimitCross_def (a₀ R₀ c s : ℝ) : triangularForceLimitCross a₀ R₀ c s =
    -2 * Complex.I * (((s * (c ^ 2 * (2 * R₀ - 5 * a₀) + s ^ 2 * (2 * R₀ - a₀)) /
      (2 * R₀ - a₀) : ℝ) : ℂ)) := by rfl

private lemma stressGreenForce_ray_tendsto {K a₀ R₀ : ℝ} (hK : 0 < K) (ha₀ : 0 < a₀)
    (hR₀ : 3 * a₀ / 2 < R₀) (θ : ℝ) (μ α β : Fin 2) (lim : ℝ)
    (hid : (R₀ / 2) * (triV0c a₀ R₀ (Real.cos θ) (Real.sin θ) α β *
        (if μ = 0 then triM1c a₀ R₀ (Real.cos θ) (Real.sin θ)
          else triM3c a₀ R₀ (Real.cos θ) (Real.sin θ)) +
        triV1c a₀ R₀ (Real.cos θ) (Real.sin θ) α β *
          (if μ = 0 then triM3c a₀ R₀ (Real.cos θ) (Real.sin θ)
            else triM2c a₀ R₀ (Real.cos θ) (Real.sin θ))) = lim * triD4 a₀ R₀) :
    Tendsto (fun r : ℝ ↦ (r : ℂ) *
      stressGreenForce (triangularNeighbors R₀) (triangularRefForce K a₀ R₀)
        (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j))
        (r • !₂[Real.cos θ, Real.sin θ]) μ α β) (𝓝[≠] 0) (𝓝 (-Complex.I * (lim : ℂ))) := by
  have ⟨hR₀_pos, h2R1, h2R3⟩ : 0 < R₀ ∧ 0 < 2 * R₀ - a₀ ∧ 0 < 2 * R₀ - 3 * a₀ :=
    ⟨by linarith, by linarith, by linarith⟩
  have hd4_ne : triD4 a₀ R₀ ≠ 0 := by dsimp only [triD4]; positivity
  let V0 r := triangularStressVertex a₀ R₀ (triAu R₀ θ * r) (triAv R₀ θ * r) α β 0
  let V1 r := triangularStressVertex a₀ R₀ (triAu R₀ θ * r) (triAv R₀ θ * r) α β 1
  let G0 r := triangularDynCofactor a₀ R₀ (triAu R₀ θ * r) (triAv R₀ θ * r) 0 μ
  let G1 r := triangularDynCofactor a₀ R₀ (triAu R₀ θ * r) (triAv R₀ θ * r) 1 μ
  let DET r := triangularDynDet a₀ R₀ (triAu R₀ θ * r) (triAv R₀ θ * r)
  have hg0 : (fun r ↦ G0 r - (if μ = 0 then triM1c a₀ R₀ (Real.cos θ) (Real.sin θ) else
      triM3c a₀ R₀ (Real.cos θ) (Real.sin θ)) * r ^ 2) =O[𝓝 0] (fun r ↦ r ^ 4) := by
    fin_cases μ <;> simp only [G0, triangularDynCofactor_def] <;>
      first | exact tri_m1_isBigO a₀ R₀ θ | exact tri_m3_isBigO a₀ R₀ θ
  have hg1 : (fun r ↦ G1 r - (if μ = 0 then triM3c a₀ R₀ (Real.cos θ) (Real.sin θ) else
      triM2c a₀ R₀ (Real.cos θ) (Real.sin θ)) * r ^ 2) =O[𝓝 0] (fun r ↦ r ^ 4) := by
    fin_cases μ <;> simp only [G1, triangularDynCofactor_def] <;>
      first | exact tri_m3_isBigO a₀ R₀ θ | exact tri_m2_isBigO a₀ R₀ θ
  let num r := r * ((R₀ / 2) * (V0 r * G0 r + V1 r * G1 r))
  have hnum_real : (fun r ↦ num r - (lim * triD4 a₀ R₀) * r ^ 4) =O[𝓝 0] (fun r ↦ r ^ 5) :=
    ((((((isBigO_mul_pow (tri_V0_isBigO a₀ R₀ θ α β) hg0).add (isBigO_mul_pow
      (tri_V1_isBigO a₀ R₀ θ α β) hg1)).const_mul_left (R₀ / 2)).mul
      (isBigO_const_mul_id 1)).congr_right fun r ↦ by ring).trans
      (isBigO_pow_le (m := 5) (by norm_num : 5 ≤ 6))).congr_left fun r ↦ by
      dsimp only [num]; rw [← hid]; ring
  rw [show lim = (lim * triD4 a₀ R₀) / triD4 a₀ R₀ by field_simp [hd4_ne]]
  refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_ratio_of_isBigO hd4_ne
    hnum_real ((tri_det_isBigO a₀ R₀ θ).trans (isBigO_pow_le (by norm_num : 5 ≤ 6)))).2).const_mul
    (-Complex.I)).congr' ?_
  filter_upwards [tri_det_eventually_ne hR₀_pos h2R1 h2R3 θ] with r hr_det
  rw [stressGreenForce_triangular_eq hK.ne' ha₀.ne' hR₀_pos.ne' _ (tri_det_ray_ne hr_det) μ α β,
    tri_ray_u, tri_ray_v]; dsimp only [Function.comp_apply, num, DET, V0, V1, G0, G1]
  push_cast; ring

/-- Small-`k` convergence of all 8 components of `r * 𝒮^μ_{αβ}(r (cos θ, sin θ))` along `r → 0`
(`r ≠ 0`), matching Appendix A.2 (lines 1071–1073). -/
theorem stressGreenForce_triangular_tendsto {K a₀ R₀ : ℝ} (hK : 0 < K) (ha₀ : 0 < a₀)
    (hR₀ : 3 * a₀ / 2 < R₀) (θ : ℝ) :
    let SF := fun r : ℝ ↦
      stressGreenForce (triangularNeighbors R₀) (triangularRefForce K a₀ R₀)
        (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • triangularNeighbors R₀ j))
        (r • !₂[Real.cos θ, Real.sin θ])
    let c := Real.cos θ; let s := Real.sin θ
    Tendsto (fun r : ℝ ↦ (r : ℂ) * SF r 0 0 0) (𝓝[≠] 0) (𝓝 (triangularForceLimitSame a₀ R₀ c s)) ∧
      Tendsto (fun r : ℝ ↦ (r : ℂ) * SF r 0 1 1) (𝓝[≠] 0)
        (𝓝 (triangularForceLimitOpp a₀ R₀ c s)) ∧
      Tendsto (fun r : ℝ ↦ (r : ℂ) * SF r 0 0 1) (𝓝[≠] 0)
        (𝓝 (triangularForceLimitCross a₀ R₀ c s)) ∧
      Tendsto (fun r : ℝ ↦ (r : ℂ) * SF r 0 1 0) (𝓝[≠] 0)
        (𝓝 (triangularForceLimitCross a₀ R₀ c s)) ∧
      Tendsto (fun r : ℝ ↦ (r : ℂ) * SF r 1 1 1) (𝓝[≠] 0)
        (𝓝 (triangularForceLimitSame a₀ R₀ s c)) ∧
      Tendsto (fun r : ℝ ↦ (r : ℂ) * SF r 1 0 0) (𝓝[≠] 0)
        (𝓝 (triangularForceLimitOpp a₀ R₀ s c)) ∧
      Tendsto (fun r : ℝ ↦ (r : ℂ) * SF r 1 0 1) (𝓝[≠] 0)
        (𝓝 (triangularForceLimitCross a₀ R₀ s c)) ∧
      Tendsto (fun r : ℝ ↦ (r : ℂ) * SF r 1 1 0) (𝓝[≠] 0)
        (𝓝 (triangularForceLimitCross a₀ R₀ s c)) := by
  have hscale (x : ℝ) : (2 * (x / (2 * R₀ - a₀))) * triD4 a₀ R₀ =
      9 * R₀ ^ 4 * (2 * R₀ - 3 * a₀) * x / 32 := by
    rw [triD4]; field_simp [show 2 * R₀ - a₀ ≠ 0 by linarith]; ring
  have hSame (x y : ℝ) : triangularForceLimitSame a₀ R₀ x y = -Complex.I * ((2 * (x *
      (y ^ 2 * (4 * R₀ - a₀) + x ^ 2 * (4 * R₀ - 5 * a₀)) / (2 * R₀ - a₀)) : ℝ) : ℂ) := by
    rw [triangularForceLimitSame_def]; push_cast; ring
  have hOpp (x y : ℝ) : triangularForceLimitOpp a₀ R₀ x y = -Complex.I *
      ((2 * (x * (x ^ 2 - 3 * y ^ 2) * a₀ / (2 * R₀ - a₀)) : ℝ) : ℂ) := by
    rw [triangularForceLimitOpp_def]; push_cast; ring
  have hCross (x y : ℝ) : triangularForceLimitCross a₀ R₀ x y = -Complex.I * ((2 * (y *
      (x ^ 2 * (2 * R₀ - 5 * a₀) + y ^ 2 * (2 * R₀ - a₀)) / (2 * R₀ - a₀)) : ℝ) : ℂ) := by
    rw [triangularForceLimitCross_def]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (first | rw [hSame] | rw [hOpp] | rw [hCross]) <;>
    refine stressGreenForce_ray_tendsto hK ha₀ hR₀ θ _ _ _ _ ?_ <;>
    · rw [hscale]; dsimp only [triV0c, triV1c, triM1c, triM2c, triM3c]
      simp only [Fin.reduceEq, ↓reduceIte]; ring

/-! ### 6. Appendix B Angular Decomposition and VCTG Shift Repair -/

/-- Small-`k` 2D stress correlation `C_{αβμν}(θ) = 4 P₀ S_{αβ}^{ang}(θ) S_{μν}^{ang}(θ)`. -/
noncomputable def stressCorr2D (P0 R₀ a₀ θ : ℝ) (α β μ ν : Fin 2) : ℝ :=
  4 * P0 * triangularSizeAng R₀ a₀ θ α β * triangularSizeAng R₀ a₀ θ μ ν

theorem stressCorr2D_def (P0 R₀ a₀ θ : ℝ) (α β μ ν : Fin 2) : stressCorr2D P0 R₀ a₀ θ α β μ ν =
    4 * P0 * triangularSizeAng R₀ a₀ θ α β * triangularSizeAng R₀ a₀ θ μ ν := by rfl

/-- Bridge expressing `stressCorr2D` in terms of `S_{αβ}` when `P₀ = N ⟨δa²⟩ 𝒞(R₀, K)² / 4`. -/
theorem stressCorr2D_eq_sizeLimit_mul (K a₀ R₀ varDa θ : ℝ) :
    let P0 := varDa * triangularC R₀ K a₀ ^ 2 / 4
    stressCorr2D P0 R₀ a₀ θ 0 0 0 0 = varDa * triangularSizeLimitXX K a₀ R₀ θ ^ 2 ∧
      stressCorr2D P0 R₀ a₀ θ 1 1 1 1 = varDa * triangularSizeLimitYY K a₀ R₀ θ ^ 2 ∧
      stressCorr2D P0 R₀ a₀ θ 0 1 0 1 = varDa * triangularSizeLimitXY K a₀ R₀ θ ^ 2 ∧
      stressCorr2D P0 R₀ a₀ θ 1 1 0 0 =
        varDa * triangularSizeLimitYY K a₀ R₀ θ * triangularSizeLimitXX K a₀ R₀ θ ∧
      stressCorr2D P0 R₀ a₀ θ 0 0 0 1 =
        varDa * triangularSizeLimitXX K a₀ R₀ θ * triangularSizeLimitXY K a₀ R₀ θ ∧
      stressCorr2D P0 R₀ a₀ θ 1 1 1 0 =
        varDa * triangularSizeLimitYY K a₀ R₀ θ * triangularSizeLimitXY K a₀ R₀ θ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [stressCorr2D_def, triangularSizeLimitXX_def,
    triangularSizeLimitYY_def, triangularSizeLimitXY_def, triangularSizeAng_one_zero,
    triangularSizeAng_zero_one] <;> ring

/-- Exact component formula for `C_{xxxx}` (Eq. 1205). -/
theorem stressCorr2D_xxxx (P0 R₀ a₀ θ : ℝ) : stressCorr2D P0 R₀ a₀ θ 0 0 0 0 =
    4 * P0 * ((R₀ / a₀ - 1) * Real.sin θ ^ 2 + (2 - R₀ / a₀) * Real.cos θ ^ 2) ^ 2 := by
  simp only [stressCorr2D_def, triangularSizeAng_zero_zero]; ring
/-- Exact component formula for `C_{yyyy}` (Eq. 1206). -/
theorem stressCorr2D_yyyy (P0 R₀ a₀ θ : ℝ) : stressCorr2D P0 R₀ a₀ θ 1 1 1 1 =
    4 * P0 * ((R₀ / a₀ - 1) * Real.cos θ ^ 2 + (2 - R₀ / a₀) * Real.sin θ ^ 2) ^ 2 := by
  simp only [stressCorr2D_def, triangularSizeAng_one_one]; ring
/-- Exact component formula for `C_{xyxy}` (Eq. 1207). -/
theorem stressCorr2D_xyxy (P0 R₀ a₀ θ : ℝ) : stressCorr2D P0 R₀ a₀ θ 0 1 0 1 =
    4 * P0 * ((3 - 2 * R₀ / a₀) * Real.sin θ * Real.cos θ) ^ 2 := by
  simp only [stressCorr2D_def, triangularSizeAng_zero_one]; ring
/-- Exact component formula for `C_{xxxy}` (Eq. 1210). -/
theorem stressCorr2D_xxxy (P0 R₀ a₀ θ : ℝ) : stressCorr2D P0 R₀ a₀ θ 0 0 0 1 =
    4 * P0 * (3 - 2 * R₀ / a₀) * ((R₀ / a₀ - 1) * Real.sin θ ^ 3 * Real.cos θ +
      (2 - R₀ / a₀) * Real.sin θ * Real.cos θ ^ 3) := by
  simp only [stressCorr2D_def, triangularSizeAng_zero_zero, triangularSizeAng_zero_one]; ring
/-- Exact component formula for `C_{yyyx}` (Eq. 1211). -/
theorem stressCorr2D_yyyx (P0 R₀ a₀ θ : ℝ) : stressCorr2D P0 R₀ a₀ θ 1 1 1 0 =
    4 * P0 * (3 - 2 * R₀ / a₀) * ((R₀ / a₀ - 1) * Real.sin θ * Real.cos θ ^ 3 +
      (2 - R₀ / a₀) * Real.sin θ ^ 3 * Real.cos θ) := by
  simp only [stressCorr2D_def, triangularSizeAng_one_one, triangularSizeAng_one_zero]; ring
/-- Repaired exact formula for `C_{yyxx}` restoring `((R₀/a₀ - 1)² + (2 - R₀/a₀)²)` on
`sin²θ cos²θ` relative to Eq. (1208). -/
theorem stressCorr2D_yyxx_repaired (P0 R₀ a₀ θ : ℝ) : stressCorr2D P0 R₀ a₀ θ 1 1 0 0 = 4 * P0 *
    (((R₀ / a₀ - 1) ^ 2 + (2 - R₀ / a₀) ^ 2) * Real.sin θ ^ 2 * Real.cos θ ^ 2 +
      (R₀ / a₀ - 1) * (2 - R₀ / a₀) * (Real.sin θ ^ 4 + Real.cos θ ^ 4)) := by
  simp only [stressCorr2D_def, triangularSizeAng_one_one, triangularSizeAng_zero_zero]; ring

/-- Marginally jammed `R₀ → 2 a₀` limit of all six distinct 2D stress correlation components
(Eq. 646, Eqs. 1205–1211). -/
theorem stressCorr2D_limit_at_two_a0 {a₀ : ℝ} (ha₀ : 0 < a₀) (P0 θ : ℝ) :
    Tendsto (fun R₀ ↦ stressCorr2D P0 R₀ a₀ θ 0 0 0 0) (𝓝 (2 * a₀))
        (𝓝 (4 * P0 * Real.sin θ ^ 4)) ∧
      Tendsto (fun R₀ ↦ stressCorr2D P0 R₀ a₀ θ 1 1 1 1) (𝓝 (2 * a₀))
        (𝓝 (4 * P0 * Real.cos θ ^ 4)) ∧
      Tendsto (fun R₀ ↦ stressCorr2D P0 R₀ a₀ θ 0 1 0 1) (𝓝 (2 * a₀))
        (𝓝 (4 * P0 * Real.sin θ ^ 2 * Real.cos θ ^ 2)) ∧
      Tendsto (fun R₀ ↦ stressCorr2D P0 R₀ a₀ θ 1 1 0 0) (𝓝 (2 * a₀))
        (𝓝 (4 * P0 * Real.sin θ ^ 2 * Real.cos θ ^ 2)) ∧
      Tendsto (fun R₀ ↦ stressCorr2D P0 R₀ a₀ θ 0 0 0 1) (𝓝 (2 * a₀))
        (𝓝 (-4 * P0 * Real.sin θ ^ 3 * Real.cos θ)) ∧
      Tendsto (fun R₀ ↦ stressCorr2D P0 R₀ a₀ θ 1 1 1 0) (𝓝 (2 * a₀))
        (𝓝 (-4 * P0 * Real.sin θ * Real.cos θ ^ 3)) := by
  have hcont (α β μ ν : Fin 2) : Continuous fun R₀ ↦ stressCorr2D P0 R₀ a₀ θ α β μ ν :=
    (continuous_const.mul (triSizeAng_continuous a₀ θ α β)).mul (triSizeAng_continuous a₀ θ μ ν)
  have h2 : (2 * a₀) / a₀ = 2 := by field_simp [ha₀.ne']
  have h22 : 2 * (2 * a₀) / a₀ = 4 := by field_simp [ha₀.ne']; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert (hcont 0 0 0 0).tendsto (2 * a₀) using 2; simp [stressCorr2D_def, h2]; ring
  · convert (hcont 1 1 1 1).tendsto (2 * a₀) using 2; simp [stressCorr2D_def, h2]; ring
  · convert (hcont 0 1 0 1).tendsto (2 * a₀) using 2; simp [stressCorr2D_def, h22]; ring
  · convert (hcont 1 1 0 0).tendsto (2 * a₀) using 2; simp [stressCorr2D_def, h2]; ring
  · convert (hcont 0 0 0 1).tendsto (2 * a₀) using 2; simp [stressCorr2D_def, h2, h22]; ring
  · convert (hcont 1 1 1 0).tendsto (2 * a₀) using 2; simp [stressCorr2D_def, h2, h22]; ring

/-- Effective VCTG coupling constant `K₂D = P₀ (2 R₀ / a₀ - 3)²` (Eq. 1231). -/
noncomputable def vctgK2D (P0 R₀ a₀ : ℝ) : ℝ := P0 * (2 * R₀ / a₀ - 3) ^ 2
/-- Dimensionless pre-stress shift parameter `t₀ = (2 a₀ - R₀) / (2 R₀ - 3 a₀)` (Eq. 1232). -/
noncomputable def vctgShiftParam (R₀ a₀ : ℝ) : ℝ := (2 * a₀ - R₀) / (2 * R₀ - 3 * a₀)
/-- Normalized VCTG basis tensor `(sin²θ, cos²θ; -sin θ cos θ, -sin θ cos θ)`. -/
noncomputable def vctgBasis (θ : ℝ) (α β : Fin 2) : ℝ := match α, β with
  | 0, 0 => Real.sin θ ^ 2 | 1, 1 => Real.cos θ ^ 2 | 0, 1 | 1, 0 => -(Real.sin θ * Real.cos θ)
/-- Isotropic VCTG correlation tensor `C^t_{αβμν} = 4 K₂D B_{αβ}(θ) B_{μν}(θ)`. -/
noncomputable def vctgCorr2D (K2D θ : ℝ) (α β μ ν : Fin 2) : ℝ :=
  4 * K2D * vctgBasis θ α β * vctgBasis θ μ ν
/-- Repaired crystalline-anisotropy shift `d_{αβμν}(θ)` in `C = C^t + d` (correcting the sign
of Eq. 1222 on `d_{yyxy}`). -/
noncomputable def vctgShiftRepaired (K2D t0 θ : ℝ) (α β μ ν : Fin 2) : ℝ := 4 * K2D * t0 *
  ((if α = β then vctgBasis θ μ ν else 0) + (if μ = ν then vctgBasis θ α β else 0) +
    (if α = β ∧ μ = ν then t0 else 0))

theorem vctgK2D_def (P0 R₀ a₀ : ℝ) : vctgK2D P0 R₀ a₀ = P0 * (2 * R₀ / a₀ - 3) ^ 2 := by rfl
theorem vctgShiftParam_def (R₀ a₀ : ℝ) :
    vctgShiftParam R₀ a₀ = (2 * a₀ - R₀) / (2 * R₀ - 3 * a₀) := by rfl
theorem vctgBasis_def (θ : ℝ) (α β : Fin 2) : vctgBasis θ α β = match α, β with
    | 0, 0 => Real.sin θ ^ 2 | 1, 1 => Real.cos θ ^ 2
    | 0, 1 | 1, 0 => -(Real.sin θ * Real.cos θ) := by rfl
theorem vctgCorr2D_def (K2D θ : ℝ) (α β μ ν : Fin 2) :
    vctgCorr2D K2D θ α β μ ν = 4 * K2D * vctgBasis θ α β * vctgBasis θ μ ν := by rfl
theorem vctgShiftRepaired_def (K2D t0 θ : ℝ) (α β μ ν : Fin 2) :
    vctgShiftRepaired K2D t0 θ α β μ ν = 4 * K2D * t0 *
      ((if α = β then vctgBasis θ μ ν else 0) + (if μ = ν then vctgBasis θ α β else 0) +
        (if α = β ∧ μ = ν then t0 else 0)) := by rfl

/-- Exact repaired decomposition `C_{αβμν} = C^t_{αβμν} + d_{αβμν}` for all `(α, β, μ, ν)`
away from `a₀ = 0` and `2 R₀ = 3 a₀`. -/
theorem stressCorr2D_eq_vctg_add_shift {R₀ a₀ : ℝ} (ha₀ : a₀ ≠ 0) (hreg : 2 * R₀ - 3 * a₀ ≠ 0)
    (P0 θ : ℝ) (α β μ ν : Fin 2) : stressCorr2D P0 R₀ a₀ θ α β μ ν =
    vctgCorr2D (vctgK2D P0 R₀ a₀) θ α β μ ν +
      vctgShiftRepaired (vctgK2D P0 R₀ a₀) (vctgShiftParam R₀ a₀) θ α β μ ν := by
  have hc2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := eq_sub_of_add_eq (Real.cos_sq_add_sin_sq θ)
  have hcancel : (2 * R₀ / a₀ - 3) * ((2 * a₀ - R₀) / (2 * R₀ - 3 * a₀)) =
      (2 * a₀ - R₀) / a₀ := by
    rw [show 2 * R₀ / a₀ - 3 = (2 * R₀ - 3 * a₀) / a₀ by field_simp [ha₀],
      div_mul_div_comm, mul_comm a₀ _, mul_div_mul_left _ _ hreg]
  have hang : ∀ p q : Fin 2, triangularSizeAng R₀ a₀ θ p q =
      (2 * R₀ / a₀ - 3) * (vctgBasis θ p q + if p = q then vctgShiftParam R₀ a₀ else 0) := by
    intro p q; rw [vctgShiftParam_def]
    revert p q; refine forall_fin2 (forall_fin2 ?_ ?_) (forall_fin2 ?_ ?_) <;>
      simp only [triangularSizeAng_def, vctgBasis_def, Fin.reduceEq, ↓reduceIte, add_zero] <;>
      first | (rw [mul_add, hcancel]; field_simp [ha₀]; rw [hc2]; ring) | (field_simp [ha₀]; ring)
  rw [stressCorr2D_def, vctgCorr2D_def, vctgShiftRepaired_def, vctgK2D_def, hang α β, hang μ ν]
  by_cases hab : α = β <;> by_cases hmn : μ = ν <;> simp [hab, hmn] <;> ring

/-- Explicit component identities for the repaired VCTG shift `d_{αβμν}` matching Eqs. (1219)–
(1224) with the corrected minus sign on `d_{yyxy}`. -/
theorem vctgShiftRepaired_components (K2D t0 θ : ℝ) :
    vctgShiftRepaired K2D t0 θ 0 0 0 0 = 4 * K2D * t0 * (t0 + 2 * Real.sin θ ^ 2) ∧
      vctgShiftRepaired K2D t0 θ 1 1 1 1 = 4 * K2D * t0 * (t0 + 2 * Real.cos θ ^ 2) ∧
      vctgShiftRepaired K2D t0 θ 0 0 0 1 = -4 * K2D * t0 * Real.sin θ * Real.cos θ ∧
      vctgShiftRepaired K2D t0 θ 1 1 0 1 = -4 * K2D * t0 * Real.sin θ * Real.cos θ ∧
      vctgShiftRepaired K2D t0 θ 0 1 0 1 = 0 ∧
      vctgShiftRepaired K2D t0 θ 1 1 0 0 = 4 * K2D * t0 * (1 + t0) := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [vctgShiftRepaired_def, vctgBasis_def, Fin.reduceEq, ↓reduceIte,
        true_and, and_false, mul_zero, add_zero]
      first | done | ring1 | linear_combination 4 * K2D * t0 * hcs

/-- Exact discrepancy and concrete counterexample refuting the Eq. (1208) formula for `C_{yyxx}`
which omits `((R₀/a₀ - 1)² + (2 - R₀/a₀)²)` on `sin²θ cos²θ`. -/
theorem errata_appB_Cyyxx_mismatch :
    (∀ P0 R₀ a₀ θ : ℝ, stressCorr2D P0 R₀ a₀ θ 1 1 0 0 -
        4 * P0 * (Real.sin θ ^ 2 * Real.cos θ ^ 2 +
          (R₀ / a₀ - 1) * (2 - R₀ / a₀) * (Real.sin θ ^ 4 + Real.cos θ ^ 4)) =
        8 * P0 * Real.sin θ ^ 2 * Real.cos θ ^ 2 * (R₀ / a₀ - 1) * (R₀ / a₀ - 2)) ∧
      stressCorr2D 1 (9 / 5) 1 (Real.pi / 4) 1 1 0 0 ≠
        4 * 1 * (Real.sin (Real.pi / 4) ^ 2 * Real.cos (Real.pi / 4) ^ 2 +
          ((9 / 5 : ℝ) / 1 - 1) * (2 - (9 / 5 : ℝ) / 1) *
            (Real.sin (Real.pi / 4) ^ 4 + Real.cos (Real.pi / 4) ^ 4)) := by
  refine ⟨fun P0 R₀ a₀ θ ↦ by rw [stressCorr2D_yyxx_repaired]; ring, ?_⟩
  have hsc : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 ∧ Real.cos (Real.pi / 4) ^ 2 = 1 / 2 :=
    ⟨by rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
     by rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num⟩
  rw [stressCorr2D_yyxx_repaired,
    show Real.sin (Real.pi / 4) ^ 4 = (Real.sin (Real.pi / 4) ^ 2) ^ 2 by ring,
    show Real.cos (Real.pi / 4) ^ 4 = (Real.cos (Real.pi / 4) ^ 2) ^ 2 by ring, hsc.1, hsc.2]
  norm_num

/-- Exact sign refutation and concrete counterexample showing Eq. (1222)'s `+4 K₂D t₀ sin θ cos θ`
for `d_{yyxy}` differs from `-4 K₂D t₀ sin θ cos θ` at `R₀ = 1.8, a₀ = 1, θ = π/4`. -/
theorem errata_appB_dyyxy_sign :
    (∀ P0 R₀ a₀ θ : ℝ, a₀ ≠ 0 → 2 * R₀ - 3 * a₀ ≠ 0 →
      stressCorr2D P0 R₀ a₀ θ 1 1 0 1 -
        (vctgCorr2D (vctgK2D P0 R₀ a₀) θ 1 1 0 1 +
          4 * vctgK2D P0 R₀ a₀ * vctgShiftParam R₀ a₀ * Real.sin θ * Real.cos θ) =
        -8 * vctgK2D P0 R₀ a₀ * vctgShiftParam R₀ a₀ * Real.sin θ * Real.cos θ) ∧
      stressCorr2D 1 (9 / 5) 1 (Real.pi / 4) 1 1 0 1 ≠
        vctgCorr2D (vctgK2D 1 (9 / 5) 1) (Real.pi / 4) 1 1 0 1 +
          4 * vctgK2D 1 (9 / 5) 1 * vctgShiftParam (9 / 5) 1 *
            Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) := by
  refine ⟨fun P0 R₀ a₀ θ ha₀ hreg ↦ by rw [stressCorr2D_eq_vctg_add_shift ha₀ hreg,
    (vctgShiftRepaired_components _ _ _).2.2.2.1]; ring, ?_⟩
  have hsc : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four, ← sq, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [stressCorr2D_eq_vctg_add_shift one_ne_zero (by norm_num),
    (vctgShiftRepaired_components _ _ _).2.2.2.1]
  simp only [vctgK2D_def, vctgShiftParam_def, div_one]; intro h
  have hz : (8 : ℝ) * (2 * (9 / 5) - 3) ^ 2 * ((2 - 9 / 5) / (2 * (9 / 5) - 3)) *
      (Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)) = 0 := by linarith
  rw [hsc] at hz; norm_num at hz

/-- As `R₀ → 2 a₀`, both `t₀` and every component of `d_{αβμν}` vanish (Eq. 1235). -/
theorem shift_tendsto_zero_at_two_a0 {a₀ : ℝ} (ha₀ : 0 < a₀) (P0 θ : ℝ) (α β μ ν : Fin 2) :
    Tendsto (fun R₀ ↦ vctgShiftParam R₀ a₀) (𝓝 (2 * a₀)) (𝓝 0) ∧
      Tendsto (fun R₀ ↦ vctgShiftRepaired (vctgK2D P0 R₀ a₀) (vctgShiftParam R₀ a₀) θ α β μ ν)
        (𝓝 (2 * a₀)) (𝓝 0) := by
  have ht0 : Tendsto (fun R₀ ↦ vctgShiftParam R₀ a₀) (𝓝 (2 * a₀)) (𝓝 0) := by
    simpa [vctgShiftParam_def] using (show ContinuousAt (fun R₀ ↦ vctgShiftParam R₀ a₀) (2 * a₀)
      by simp only [vctgShiftParam_def]; fun_prop (disch := linarith)).tendsto
  have hK : Tendsto (fun R₀ ↦ vctgK2D P0 R₀ a₀) (𝓝 (2 * a₀)) (𝓝 P0) := by
    simpa [vctgK2D_def, show 2 * (2 * a₀) / a₀ - 3 = 1 by field_simp [ha₀.ne']; ring] using
      (show Continuous fun R₀ ↦ vctgK2D P0 R₀ a₀ by simp only [vctgK2D_def]; fun_prop).tendsto
        (2 * a₀)
  refine ⟨ht0, ?_⟩
  set c := (if α = β then vctgBasis θ μ ν else 0) + (if μ = ν then vctgBasis θ α β else 0)
  have h2 := (tendsto_const_nhds (x := c)).add (show Tendsto (fun R₀ ↦ if α = β ∧ μ = ν then
    vctgShiftParam R₀ a₀ else 0) (𝓝 (2 * a₀)) (𝓝 0) by split_ifs <;> simp [ht0])
  simpa [vctgShiftRepaired_def, c] using (((tendsto_const_nhds (x := (4 : ℝ))).mul hK).mul
    ht0).mul h2

/-- Asymptotic equivalence `t₀(R₀(φ)) ~ 2 (1 - (φ₀ / φ)^{1/2})` near close packing `φ → φ₀`. -/
theorem vctgShiftParam_crystallineSpacing_asympt {a₀ φ₀ : ℝ} (ha₀ : 0 < a₀) (hφ₀ : 0 < φ₀) :
    Tendsto (fun φ : ℝ ↦ vctgShiftParam (crystallineSpacing 2 a₀ φ₀ φ) a₀ /
      (2 * (1 - (φ₀ / φ) ^ (1 / (2 : ℝ))))) (𝓝[≠] φ₀) (𝓝 1) := by
  have hsqrt : Tendsto (fun φ : ℝ ↦ (φ₀ / φ) ^ (1 / (2 : ℝ))) (𝓝[≠] φ₀) (𝓝 1) := by
    have hc : ContinuousAt (fun φ : ℝ ↦ (φ₀ / φ) ^ (1 / (2 : ℝ))) φ₀ :=
      (continuousAt_const.div continuousAt_id hφ₀.ne').rpow continuousAt_const
        (Or.inl (div_ne_zero hφ₀.ne' hφ₀.ne'))
    simpa [div_self hφ₀.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun φ : ℝ ↦ (4 * (φ₀ / φ) ^ (1 / (2 : ℝ)) - 3)⁻¹) (𝓝[≠] φ₀) (𝓝 1) := by
    simpa using (show Tendsto (fun φ : ℝ ↦ 4 * (φ₀ / φ) ^ (1 / (2 : ℝ)) - 3) (𝓝[≠] φ₀) (𝓝 1)
      from by convert (hsqrt.const_mul 4).sub_const 3 using 2; norm_num).inv₀ one_ne_zero
  have hne : ∀ᶠ φ : ℝ in 𝓝[≠] φ₀, (φ₀ / φ) ^ (1 / (2 : ℝ)) ≠ 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds φ₀ hφ₀)]
      with φ hne hball hpow
    rw [Metric.mem_ball, Real.dist_eq] at hball
    have hφ : 0 < φ := by linarith [(abs_lt.mp hball).1]
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hpow
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hφ₀ hφ).le] at hsq; norm_num at hsq
    rw [div_eq_one_iff_eq hφ.ne'] at hsq; exact hne hsq.symm
  refine hinv.congr' ?_; filter_upwards [hne] with φ h1
  rw [vctgShiftParam_def, crystallineSpacing_def]
  have hx1 : 1 - (φ₀ / φ) ^ (1 / (2 : ℝ)) ≠ 0 := sub_ne_zero.mpr h1.symm
  generalize (φ₀ / φ) ^ (1 / (2 : ℝ)) = x at hx1 ⊢; field_simp [ha₀.ne', hx1]; ring

end Papers.arxiv_2312_09555

end
