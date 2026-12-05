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
# Three-Dimensional FCC Green's Functions, Continuum Matrix, and Ray Setup (`arXiv:2312.09555v1`)

Exact closed-form 3D face-centered cubic (FCC) reference bond forces, direct stress, stress
vertex, exact force-pinning and particle-size stress Green's functions (`stressGreenForce_fcc_eq`,
`stressGreenSize_fcc_eq`), the continuum `3 × 3` dynamical matrix `fccAsymptMatrix`, its determinant
`fccAsymptDet`, sharp positivity threshold `7 * a₀ / 4 < R₀` and Eqs. (1082)/(1134) errata, and
the small-`k` ray Taylor asymptotic infrastructure (including `dynMatrix_fcc_ray_tendsto`) for
Maharana and Ramola, *"Stress correlations in near-crystalline packings"* (`arXiv:2312.09555v1`).

## Main declarations

- `fccRefForce`, `fccDirectStress`, `fccStressVertex`, `stressGreenForce_fcc_eq`,
  `stressGreenSize_fcc_eq`: Reference FCC bond forces (`2 * K` convention) and exact closed-form
  3D FCC stress Green's functions away from zeros of `fccDet`.
- `fccAsymptMatrix`, `fccAsymptDet`, `fccAsymptMatrix_det_eq`, `fccAsymptDet_pos`,
  `dynMatrix_fcc_ray_tendsto`, `errata_fcc_det_below_seven_fourths`,
  `errata_fcc_denom_eq1082_1134`: Continuum `3 × 3` dynamical matrix `A₂(k)`, its determinant
  `d_repaired(k)`, sharp positivity threshold `7 * a₀ / 4 < R₀`, and Eqs. (1082)/(1134) errata.
- `fccRaySymMat`, `fccRayDet`, `fccVertexLin`, `fccSymMat_ray_adj_isBigO`, `fccDet_ray_isBigO`,
  `fccDet_eventually_ne`, `fccStressVertex_ray_isBigO`, `fccDirectStress_ray_isBigO`,
  `fccSizeSource_ray_isBigO`: Small-`k` ray Taylor asymptotics used for 3D stress limits.

## Source correspondence

Corresponds to Sections 6.5 and 7 (lines 784–802, 863) and Appendix A (lines 1077–1135) of
`stress_correlation.tex` (`arXiv:2312.09555v1`).
-/

public section

namespace Papers.arxiv_2312_09555

open Complex Filter Matrix Real Topology
open scoped Topology

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | 0 => h0 | 1 => h1 | 2 => h2

/-! ### 1. Exact 3D FCC Reference Force and Stress Green's Functions -/

/-- Reference crystalline harmonic bond force `f₀` on the 12 FCC neighbors (`2 * K`
convention matching Eq. 210). -/
noncomputable def fccRefForce (K a₀ R₀ : ℝ) : Fin 12 → Fin 3 → ℝ :=
  fun j β ↦ (K / a₀) * (1 - R₀ / (2 * a₀)) * (R₀⁻¹ * fccNeighbors R₀ j β)

/-- Definitional expansion of `fccRefForce`. -/
theorem fccRefForce_def (K a₀ R₀ : ℝ) :
    fccRefForce K a₀ R₀ =
      fun j β ↦ (K / a₀) * (1 - R₀ / (2 * a₀)) * (R₀⁻¹ * fccNeighbors R₀ j β) := by rfl

/-- Pointwise evaluation of `fccRefForce`. -/
@[simp]
theorem fccRefForce_apply (K a₀ R₀ : ℝ) (j : Fin 12) (β : Fin 3) :
    fccRefForce K a₀ R₀ j β =
      (K / a₀) * (1 - R₀ / (2 * a₀)) * (R₀⁻¹ * fccNeighbors R₀ j β) := by
  rw [fccRefForce_def]

private def fccDir : Fin 12 → Fin 3 → ℝ
  | 0 => ![1, 1, 0] | 1 => ![1, -1, 0] | 2 => ![-1, 1, 0] | 3 => ![-1, -1, 0]
  | 4 => ![1, 0, 1] | 5 => ![1, 0, -1] | 6 => ![-1, 0, 1] | 7 => ![-1, 0, -1]
  | 8 => ![0, 1, 1] | 9 => ![0, 1, -1] | 10 => ![0, -1, 1] | 11 => ![0, -1, -1]

private lemma fccNeighbors_eq_dir (R₀ : ℝ) (j : Fin 12) (i : Fin 3) :
    fccNeighbors R₀ j i = (R₀ / Real.sqrt 2) * fccDir j i := by
  fin_cases j <;> fin_cases i <;>
    simp [fccNeighbors_def, fccDir]

private lemma fccDir_sq_sum (j : Fin 12) :
    fccDir j 0 ^ 2 + fccDir j 1 ^ 2 + fccDir j 2 ^ 2 = 2 := by
  fin_cases j <;> simp [fccDir] <;> norm_num

private lemma fccNeighbors_norm_eq {R₀ : ℝ} (hR₀ : 0 < R₀) (j : Fin 12) :
    ‖fccNeighbors R₀ j‖ = R₀ := by
  have hsq : ‖fccNeighbors R₀ j‖ ^ 2 = R₀ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [fccNeighbors_eq_dir, Real.norm_eq_abs, sq_abs]
    have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc ((R₀ / Real.sqrt 2) * fccDir j 0) ^ 2 + ((R₀ / Real.sqrt 2) * fccDir j 1) ^ 2 +
          ((R₀ / Real.sqrt 2) * fccDir j 2) ^ 2
        = (R₀ ^ 2 / Real.sqrt 2 ^ 2) * (fccDir j 0 ^ 2 + fccDir j 1 ^ 2 + fccDir j 2 ^ 2) := by
          ring
      _ = R₀ ^ 2 := by rw [h22, fccDir_sq_sum j]; ring
  nlinarith [norm_nonneg (fccNeighbors R₀ j), sq_nonneg (‖fccNeighbors R₀ j‖ - R₀)]

/-- `fccRefForce` agrees with `harmonicForceVec (2 * K) (2 * a₀)` for `0 < R₀ ≤ 2 * a₀`. -/
theorem fccRefForce_eq_harmonicForceVec {K a₀ R₀ : ℝ} (ha₀ : 0 < a₀) (hR₀ : 0 < R₀)
    (hle : R₀ ≤ 2 * a₀) (j : Fin 12) (β : Fin 3) :
    fccRefForce K a₀ R₀ j β =
      harmonicForceVec (2 * K) (2 * a₀) (fccNeighbors R₀ j) β := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · rw [harmonicForceVec_twoMul_eq ha₀ hR₀ (fccNeighbors_norm_eq hR₀ j) hlt,
      PiLp.smul_apply, smul_eq_mul, PiLp.smul_apply, smul_eq_mul, fccRefForce_apply]
  · rw [harmonicForceVec_of_le (by rw [fccNeighbors_norm_eq hR₀ j])]
    simp [fccRefForce_apply, ha₀.ne']

/-- Normalized direct contact stress matrix on the 3D FCC lattice in dimensionless wavevectors
`k_α = k_phys,α * R₀ / √2`. -/
noncomputable def fccDirectStress (kx ky kz : ℝ) (α β : Fin 3) : ℝ :=
  let ks : Fin 3 → ℝ := ![kx, ky, kz]
  let csum := Real.cos kx + Real.cos ky + Real.cos kz
  if α = β then 2 + Real.cos (ks α) * (csum - Real.cos (ks α))
  else -Real.sin (ks α) * Real.sin (ks β)

/-- Definitional expansion of `fccDirectStress`. -/
theorem fccDirectStress_def (kx ky kz : ℝ) (α β : Fin 3) :
    fccDirectStress kx ky kz α β =
      let ks : Fin 3 → ℝ := ![kx, ky, kz]
      let csum := Real.cos kx + Real.cos ky + Real.cos kz
      if α = β then 2 + Real.cos (ks α) * (csum - Real.cos (ks α))
      else -Real.sin (ks α) * Real.sin (ks β) := by rfl

/-- Normalized vertex tensor coupling displacements to local stress on the 3D FCC lattice. -/
noncomputable def fccStressVertex (a₀ R₀ kx ky kz : ℝ) (α β ν : Fin 3) : ℝ :=
  let ks : Fin 3 → ℝ := ![kx, ky, kz]
  let csum := Real.cos kx + Real.cos ky + Real.cos kz
  if α = β then
    if ν = α then (3 * a₀ - 2 * R₀) * (csum - Real.cos (ks α)) * Real.sin (ks α)
    else -a₀ * Real.cos (ks α) * Real.sin (ks ν)
  else if ν = α then
    -((R₀ - 2 * a₀) * (csum - Real.cos (ks α) - Real.cos (ks β)) +
      (R₀ - a₀) * Real.cos (ks α)) * Real.sin (ks β)
  else if ν = β then
    -((R₀ - 2 * a₀) * (csum - Real.cos (ks α) - Real.cos (ks β)) +
      (R₀ - a₀) * Real.cos (ks β)) * Real.sin (ks α)
  else 0

/-- Definitional expansion of `fccStressVertex`. -/
theorem fccStressVertex_def (a₀ R₀ kx ky kz : ℝ) (α β ν : Fin 3) :
    fccStressVertex a₀ R₀ kx ky kz α β ν =
      let ks : Fin 3 → ℝ := ![kx, ky, kz]
      let csum := Real.cos kx + Real.cos ky + Real.cos kz
      if α = β then
        if ν = α then (3 * a₀ - 2 * R₀) * (csum - Real.cos (ks α)) * Real.sin (ks α)
        else -a₀ * Real.cos (ks α) * Real.sin (ks ν)
      else if ν = α then
        -((R₀ - 2 * a₀) * (csum - Real.cos (ks α) - Real.cos (ks β)) +
          (R₀ - a₀) * Real.cos (ks α)) * Real.sin (ks β)
      else if ν = β then
        -((R₀ - 2 * a₀) * (csum - Real.cos (ks α) - Real.cos (ks β)) +
          (R₀ - a₀) * Real.cos (ks β)) * Real.sin (ks α)
      else 0 := by rfl

private lemma fcc_inners (R₀ : ℝ) (k : EuclideanSpace ℝ (Fin 3)) :
    let kx := k 0 * R₀ / Real.sqrt 2
    let ky := k 1 * R₀ / Real.sqrt 2
    let kz := k 2 * R₀ / Real.sqrt 2
    (inner ℝ k (fccNeighbors R₀ 0) = kx + ky ∧ inner ℝ k (fccNeighbors R₀ 1) = kx - ky ∧
      inner ℝ k (fccNeighbors R₀ 2) = -(kx - ky) ∧ inner ℝ k (fccNeighbors R₀ 3) = -(kx + ky) ∧
      inner ℝ k (fccNeighbors R₀ 4) = kx + kz ∧ inner ℝ k (fccNeighbors R₀ 5) = kx - kz) ∧
      (inner ℝ k (fccNeighbors R₀ 6) = -(kx - kz) ∧
      inner ℝ k (fccNeighbors R₀ 7) = -(kx + kz) ∧
      inner ℝ k (fccNeighbors R₀ 8) = ky + kz ∧ inner ℝ k (fccNeighbors R₀ 9) = ky - kz ∧
      inner ℝ k (fccNeighbors R₀ 10) = -(ky - kz) ∧
      inner ℝ k (fccNeighbors R₀ 11) = -(ky + kz)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    · rw [PiLp.inner_apply, Fin.sum_univ_three, fccNeighbors_def]; simp; ring

private lemma fcc_opp (R₀ : ℝ) :
    (fccNeighbors R₀ 3 = -fccNeighbors R₀ 0 ∧ fccNeighbors R₀ 2 = -fccNeighbors R₀ 1 ∧
      fccNeighbors R₀ 7 = -fccNeighbors R₀ 4) ∧
      (fccNeighbors R₀ 6 = -fccNeighbors R₀ 5 ∧ fccNeighbors R₀ 11 = -fccNeighbors R₀ 8 ∧
      fccNeighbors R₀ 10 = -fccNeighbors R₀ 9) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    (ext i; revert i; refine forall_fin3 ?_ ?_ ?_ <;> simp [fccNeighbors_def])

private lemma fin12_pair_sum (f : Fin 12 → ℂ) :
    (∑ j : Fin 12, f j) =
      (f 0 + f 3) + (f 1 + f 2) + (f 4 + f 7) + (f 5 + f 6) + (f 8 + f 11) + (f 9 + f 10) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceSucc, Fin.isValue, add_zero]; ring

private lemma fcc_exp_neg_I (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  rw [show -Complex.I * (θ : ℂ) = (-(θ : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

private lemma fcc_pair_add_cos (θ : ℝ) (c : ℂ) :
    (1 + Complex.exp (-Complex.I * (θ : ℂ))) * c +
      (1 + Complex.exp (-Complex.I * ((-θ : ℝ) : ℂ))) * c =
      ((2 + 2 * Real.cos θ : ℝ) : ℂ) * c := by
  rw [fcc_exp_neg_I θ, fcc_exp_neg_I (-θ), Real.cos_neg, Real.sin_neg]
  simp only [Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_neg]; ring

private lemma fcc_pair_sub_sin (θ : ℝ) (c : ℂ) :
    (Complex.exp (-Complex.I * (θ : ℂ)) - 1) * c +
      (Complex.exp (-Complex.I * ((-θ : ℝ) : ℂ)) - 1) * (-c) =
      (-2 * Complex.I * (Real.sin θ : ℂ)) * c := by
  rw [fcc_exp_neg_I θ, fcc_exp_neg_I (-θ), Real.cos_neg, Real.sin_neg]
  simp only [Complex.ofReal_neg]; ring

private lemma fcc_bond_coeff_dir {K a₀ R₀ : ℝ} (ha₀ : a₀ ≠ 0) (hR₀ : R₀ ≠ 0)
    (j : Fin 12) (α β ν : Fin 3) :
    fccNeighbors R₀ j α *
        bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j) β ν +
      fccRefForce K a₀ R₀ j β * (if α = ν then 1 else 0) =
      (K / (Real.sqrt 2 * a₀ ^ 2)) *
        (fccDir j α *
            ((if β = ν then (2 * a₀ - R₀) / 2 else 0) -
              (a₀ / 2) * fccDir j β * fccDir j ν) +
          fccDir j β * (if α = ν then (2 * a₀ - R₀) / 2 else 0)) := by
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [bondStiffnessMatrix_apply, fccRefForce_apply, PiLp.smul_apply, smul_eq_mul,
    fccNeighbors_eq_dir]
  split_ifs <;>
    · field_simp [ha₀, hR₀, hsqrt2_ne]; rw [hsq2]; ring

private lemma fcc_direct_coeff_dir {K a₀ R₀ : ℝ} (ha₀ : a₀ ≠ 0) (hR₀ : R₀ ≠ 0)
    (j : Fin 12) (α β : Fin 3) :
    bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j) β * fccNeighbors R₀ j α =
      (K * R₀ * (R₀ - a₀) / (4 * a₀ ^ 3)) * (fccDir j β * fccDir j α) := by
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [bondSizeSensitivity_apply, PiLp.smul_apply, smul_eq_mul, fccNeighbors_eq_dir]
  field_simp [ha₀, hR₀, hsqrt2_ne]; rw [hsq2]; ring

private lemma fcc_sum_force_coeff {K a₀ R₀ : ℝ} (ha₀ : a₀ ≠ 0) (hR₀ : R₀ ≠ 0)
    (k : EuclideanSpace ℝ (Fin 3)) (α β ν : Fin 3) :
    (∑ j : Fin 12,
      (latticeShiftPhase k (fccNeighbors R₀ j) - 1) *
        ((fccNeighbors R₀ j α : ℂ) *
          (bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j) β ν : ℂ) +
          (fccRefForce K a₀ R₀ j β : ℂ) * (if α = ν then 1 else 0))) =
      (-2 * Complex.I * ((K / (Real.sqrt 2 * a₀ ^ 2) : ℝ) : ℂ)) *
        ((fccStressVertex a₀ R₀ (k 0 * R₀ / Real.sqrt 2) (k 1 * R₀ / Real.sqrt 2)
          (k 2 * R₀ / Real.sqrt 2) α β ν : ℝ) : ℂ) := by
  set kx := k 0 * R₀ / Real.sqrt 2
  set ky := k 1 * R₀ / Real.sqrt 2
  set kz := k 2 * R₀ / Real.sqrt 2
  rcases fcc_inners R₀ k with ⟨⟨hi0, hi1, hi2, hi3, hi4, hi5⟩, ⟨hi6, hi7, hi8, hi9, hi10, hi11⟩⟩
  rcases fcc_opp R₀ with ⟨⟨ho3, ho2, ho7⟩, ⟨ho6, ho11, ho10⟩⟩
  have hneg : ∀ j j' : Fin 12, fccNeighbors R₀ j' = -fccNeighbors R₀ j →
      ((fccNeighbors R₀ j' α : ℂ) *
        (bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j') β ν : ℂ) +
        (fccRefForce K a₀ R₀ j' β : ℂ) * (if α = ν then 1 else 0)) =
      -((fccNeighbors R₀ j α : ℂ) *
        (bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j) β ν : ℂ) +
        (fccRefForce K a₀ R₀ j β : ℂ) * (if α = ν then 1 else 0)) := fun j j' hj ↦ by
    simp only [bondStiffnessMatrix_apply, fccRefForce_apply, hj, smul_neg,
      PiLp.neg_apply, neg_mul, mul_neg, neg_neg, Complex.ofReal_neg]; ring
  rw [fin12_pair_sum]
  simp only [latticeShiftPhase_def]
  rw [hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11,
    hneg 0 3 ho3, hneg 1 2 ho2, hneg 4 7 ho7, hneg 5 6 ho6, hneg 8 11 ho11, hneg 9 10 ho10,
    fcc_pair_sub_sin (kx + ky), fcc_pair_sub_sin (kx - ky), fcc_pair_sub_sin (kx + kz),
    fcc_pair_sub_sin (kx - kz), fcc_pair_sub_sin (ky + kz), fcc_pair_sub_sin (ky - kz)]
  have hcoef : ∀ j : Fin 12,
      ((fccNeighbors R₀ j α : ℂ) *
        (bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j) β ν : ℂ) +
        (fccRefForce K a₀ R₀ j β : ℂ) * (if α = ν then 1 else 0)) =
      (((K / (Real.sqrt 2 * a₀ ^ 2)) *
        (fccDir j α *
            ((if β = ν then (2 * a₀ - R₀) / 2 else 0) -
              (a₀ / 2) * fccDir j β * fccDir j ν) +
          fccDir j β * (if α = ν then (2 * a₀ - R₀) / 2 else 0)) : ℝ) : ℂ) := fun j ↦ by
    have h1 := congrArg Complex.ofReal (fcc_bond_coeff_dir (K := K) ha₀ hR₀ j α β ν)
    split_ifs at h1 ⊢ <;>
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one,
        Complex.ofReal_zero] using h1
  rw [hcoef 0, hcoef 1, hcoef 4, hcoef 5, hcoef 8, hcoef 9]
  rw [show (-2 * Complex.I * (Real.sin (kx + ky) : ℂ)) * _ +
      (-2 * Complex.I * (Real.sin (kx - ky) : ℂ)) * _ +
      (-2 * Complex.I * (Real.sin (kx + kz) : ℂ)) * _ +
      (-2 * Complex.I * (Real.sin (kx - kz) : ℂ)) * _ +
      (-2 * Complex.I * (Real.sin (ky + kz) : ℂ)) * _ +
      (-2 * Complex.I * (Real.sin (ky - kz) : ℂ)) * _ =
    (-2 * Complex.I * ((K / (Real.sqrt 2 * a₀ ^ 2) : ℝ) : ℂ)) *
      ((Real.sin (kx + ky) * (fccDir 0 α * ((if β = ν then (2 * a₀ - R₀) / 2 else 0) -
          (a₀ / 2) * fccDir 0 β * fccDir 0 ν) +
          fccDir 0 β * (if α = ν then (2 * a₀ - R₀) / 2 else 0)) +
        Real.sin (kx - ky) * (fccDir 1 α * ((if β = ν then (2 * a₀ - R₀) / 2 else 0) -
          (a₀ / 2) * fccDir 1 β * fccDir 1 ν) +
          fccDir 1 β * (if α = ν then (2 * a₀ - R₀) / 2 else 0)) +
        Real.sin (kx + kz) * (fccDir 4 α * ((if β = ν then (2 * a₀ - R₀) / 2 else 0) -
          (a₀ / 2) * fccDir 4 β * fccDir 4 ν) +
          fccDir 4 β * (if α = ν then (2 * a₀ - R₀) / 2 else 0)) +
        Real.sin (kx - kz) * (fccDir 5 α * ((if β = ν then (2 * a₀ - R₀) / 2 else 0) -
          (a₀ / 2) * fccDir 5 β * fccDir 5 ν) +
          fccDir 5 β * (if α = ν then (2 * a₀ - R₀) / 2 else 0)) +
        Real.sin (ky + kz) * (fccDir 8 α * ((if β = ν then (2 * a₀ - R₀) / 2 else 0) -
          (a₀ / 2) * fccDir 8 β * fccDir 8 ν) +
          fccDir 8 β * (if α = ν then (2 * a₀ - R₀) / 2 else 0)) +
        Real.sin (ky - kz) * (fccDir 9 α * ((if β = ν then (2 * a₀ - R₀) / 2 else 0) -
          (a₀ / 2) * fccDir 9 β * fccDir 9 ν) +
          fccDir 9 β * (if α = ν then (2 * a₀ - R₀) / 2 else 0)) : ℝ) : ℂ) by
    push_cast; ring]
  congr 2
  clear hneg hi0 hi1 hi2 hi3 hi4 hi5 hi6 hi7 hi8 hi9 hi10 hi11 ho3 ho2 ho7 ho6 ho11 ho10 hcoef
  revert α β ν
  refine forall_fin3
    (forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_))
    (forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_))
    (forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_)) <;>
    · simp only [fccStressVertex_def, fccDir, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.reduceEq, ↓reduceIte,
        Real.sin_add, Real.sin_sub]
      ring

private lemma fcc_sum_direct {K a₀ R₀ : ℝ} (ha₀ : a₀ ≠ 0) (hR₀ : R₀ ≠ 0)
    (k : EuclideanSpace ℝ (Fin 3)) (α β : Fin 3) :
    (∑ j : Fin 12,
      (1 + latticeShiftPhase k (fccNeighbors R₀ j)) *
        (bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j) β : ℂ) *
        (fccNeighbors R₀ j α : ℂ)) =
      (((K * R₀ * (R₀ - a₀) / a₀ ^ 3) *
        fccDirectStress (k 0 * R₀ / Real.sqrt 2) (k 1 * R₀ / Real.sqrt 2)
          (k 2 * R₀ / Real.sqrt 2) α β : ℝ) : ℂ) := by
  set kx := k 0 * R₀ / Real.sqrt 2
  set ky := k 1 * R₀ / Real.sqrt 2
  set kz := k 2 * R₀ / Real.sqrt 2
  rcases fcc_inners R₀ k with ⟨⟨hi0, hi1, hi2, hi3, hi4, hi5⟩, ⟨hi6, hi7, hi8, hi9, hi10, hi11⟩⟩
  rcases fcc_opp R₀ with ⟨⟨ho3, ho2, ho7⟩, ⟨ho6, ho11, ho10⟩⟩
  have hpos : ∀ j j' : Fin 12, fccNeighbors R₀ j' = -fccNeighbors R₀ j →
      (bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j') β : ℂ) *
        (fccNeighbors R₀ j' α : ℂ) =
      (bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j) β : ℂ) *
        (fccNeighbors R₀ j α : ℂ) := fun j j' hj ↦ by
    simp only [bondSizeSensitivity_apply, hj, smul_neg, PiLp.neg_apply, mul_neg,
      Complex.ofReal_neg, neg_mul, neg_neg]
  rw [fin12_pair_sum]
  simp only [mul_assoc, latticeShiftPhase_def]
  rw [hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10, hi11,
    hpos 0 3 ho3, hpos 1 2 ho2, hpos 4 7 ho7, hpos 5 6 ho6, hpos 8 11 ho11, hpos 9 10 ho10,
    fcc_pair_add_cos (kx + ky), fcc_pair_add_cos (kx - ky), fcc_pair_add_cos (kx + kz),
    fcc_pair_add_cos (kx - kz), fcc_pair_add_cos (ky + kz), fcc_pair_add_cos (ky - kz)]
  have hcoef : ∀ j : Fin 12,
      (bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j) β : ℂ) *
        (fccNeighbors R₀ j α : ℂ) =
      (((K * R₀ * (R₀ - a₀) / (4 * a₀ ^ 3)) * (fccDir j β * fccDir j α) : ℝ) : ℂ) :=
    fun j ↦ by
      have h1 := congrArg Complex.ofReal (fcc_direct_coeff_dir (K := K) ha₀ hR₀ j α β)
      simpa only [Complex.ofReal_mul] using h1
  rw [hcoef 0, hcoef 1, hcoef 4, hcoef 5, hcoef 8, hcoef 9]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add]
  refine congrArg Complex.ofReal ?_
  clear hpos hi0 hi1 hi2 hi3 hi4 hi5 hi6 hi7 hi8 hi9 hi10 hi11 ho3 ho2 ho7 ho6 ho11 ho10 hcoef
  revert α β
  refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) <;>
    · simp only [fccDirectStress_def, fccDir, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.reduceEq, ↓reduceIte,
        Real.cos_add, Real.cos_sub]
      ring

/-- Exact closed-form 3D FCC point-force stress Green's function `𝒮^μ_{αβ}(k)` away from zeros
of `fccDet`. -/
theorem stressGreenForce_fcc_eq {K a₀ R₀ : ℝ} (hK : K ≠ 0) (ha₀ : a₀ ≠ 0) (hR₀ : R₀ ≠ 0)
    (k : EuclideanSpace ℝ (Fin 3))
    (hdet :
      fccDet
        (fccP a₀ R₀ (k 0 * R₀ / Real.sqrt 2) (k 1 * R₀ / Real.sqrt 2) (k 2 * R₀ / Real.sqrt 2))
        (fccP a₀ R₀ (k 1 * R₀ / Real.sqrt 2) (k 2 * R₀ / Real.sqrt 2) (k 0 * R₀ / Real.sqrt 2))
        (fccP a₀ R₀ (k 2 * R₀ / Real.sqrt 2) (k 0 * R₀ / Real.sqrt 2) (k 1 * R₀ / Real.sqrt 2))
        (fccQ a₀ (k 1 * R₀ / Real.sqrt 2) (k 2 * R₀ / Real.sqrt 2))
        (fccQ a₀ (k 2 * R₀ / Real.sqrt 2) (k 0 * R₀ / Real.sqrt 2))
        (fccQ a₀ (k 0 * R₀ / Real.sqrt 2) (k 1 * R₀ / Real.sqrt 2)) ≠ 0)
    (μ α β : Fin 3) :
    let kx := k 0 * R₀ / Real.sqrt 2
    let ky := k 1 * R₀ / Real.sqrt 2
    let kz := k 2 * R₀ / Real.sqrt 2
    let M := fccSymMat (fccP a₀ R₀ kx ky kz) (fccP a₀ R₀ ky kz kx) (fccP a₀ R₀ kz kx ky)
      (fccQ a₀ ky kz) (fccQ a₀ kz kx) (fccQ a₀ kx ky)
    stressGreenForce (fccNeighbors R₀) (fccRefForce K a₀ R₀)
        (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j)) k μ α β =
      -Complex.I * (((R₀ / Real.sqrt 2) / M.det : ℝ) : ℂ) *
        ((∑ ν : Fin 3, fccStressVertex a₀ R₀ kx ky kz α β ν * M.adjugate ν μ : ℝ) : ℂ) := by
  have hdisp := dispGreenForce_fcc_eq hK ha₀ hR₀ k hdet
  set kx := k 0 * R₀ / Real.sqrt 2
  set ky := k 1 * R₀ / Real.sqrt 2
  set kz := k 2 * R₀ / Real.sqrt 2
  have hre :
      (∑ j : Fin 12, (latticeShiftPhase k (fccNeighbors R₀ j) - 1) *
        ((∑ ν : Fin 3, (fccNeighbors R₀ j α : ℂ) *
          (bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j) β ν : ℂ) *
          dispGreenForce (fccNeighbors R₀)
            (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀
              (R₀⁻¹ • fccNeighbors R₀ j)) k ν μ) +
          (fccRefForce K a₀ R₀ j β : ℂ) *
          dispGreenForce (fccNeighbors R₀)
            (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀
              (R₀⁻¹ • fccNeighbors R₀ j)) k α μ)) =
      ∑ ν : Fin 3,
        (∑ j : Fin 12, (latticeShiftPhase k (fccNeighbors R₀ j) - 1) *
          ((fccNeighbors R₀ j α : ℂ) *
            (bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j) β ν : ℂ) +
            (fccRefForce K a₀ R₀ j β : ℂ) * (if α = ν then 1 else 0))) *
          dispGreenForce (fccNeighbors R₀)
            (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀
              (R₀⁻¹ • fccNeighbors R₀ j)) k ν μ := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.sum_univ_three]
    revert α
    refine forall_fin3 ?_ ?_ ?_ <;>
      · simp only [Fin.reduceEq, ↓reduceIte]; ring
  have hsplit : ∀ ν : Fin 3,
      (∑ j : Fin 12, (latticeShiftPhase k (fccNeighbors R₀ j) - 1) *
        ((fccNeighbors R₀ j α : ℂ) *
          (bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j) β ν : ℂ) +
          (fccRefForce K a₀ R₀ j β : ℂ) * (if α = ν then 1 else 0))) *
        dispGreenForce (fccNeighbors R₀)
          (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j)) k ν μ =
      (-2 * Complex.I * ((K / (Real.sqrt 2 * a₀ ^ 2) : ℝ) : ℂ)) *
        ((fccStressVertex a₀ R₀ kx ky kz α β ν : ℝ) : ℂ) *
        (((R₀ * a₀ ^ 2 / (2 * K)) /
          (fccSymMat (fccP a₀ R₀ kx ky kz) (fccP a₀ R₀ ky kz kx) (fccP a₀ R₀ kz kx ky)
            (fccQ a₀ ky kz) (fccQ a₀ kz kx) (fccQ a₀ kx ky)).det : ℝ) : ℂ) *
        (((fccSymMat (fccP a₀ R₀ kx ky kz) (fccP a₀ R₀ ky kz kx) (fccP a₀ R₀ kz kx ky)
          (fccQ a₀ ky kz) (fccQ a₀ kz kx) (fccQ a₀ kx ky)).adjugate ν μ : ℝ) : ℂ) := by
    intro ν
    rw [fcc_sum_force_coeff ha₀ hR₀ k α β ν, hdisp, fccSymMat_det]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Complex.ofRealHom_eq_coe]
    ring
  rw [stressGreenForce_apply, hre, Fin.sum_univ_three, hsplit 0, hsplit 1, hsplit 2]
  have hdet' : (fccSymMat (fccP a₀ R₀ kx ky kz) (fccP a₀ R₀ ky kz kx) (fccP a₀ R₀ kz kx ky)
      (fccQ a₀ ky kz) (fccQ a₀ kz kx) (fccQ a₀ kx ky)).det ≠ 0 := by
    rw [fccSymMat_det]; exact hdet
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  dsimp only
  simp only [Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_mul]
  push_cast; field_simp [hK, ha₀, hdet', hsqrt2_ne]; ring

private lemma stressGreenSize_complex_alg (K R₀ a₀ rt2 : ℝ) {d : ℝ} (ha₀ : a₀ ≠ 0) (hd : d ≠ 0)
    (hrt2 : rt2 ≠ 0) (hrt2_sq : rt2 ^ 2 = 2)
    (D V0 V1 V2 a00 a01 a02 a10 a11 a12 a20 a21 a22 s0 s1 s2 : ℝ) :
    ((K * R₀ * (R₀ - a₀) / a₀ ^ 3 * D : ℝ) : ℂ) +
      ((-Complex.I * ((R₀ / rt2 / d : ℝ) : ℂ) *
        ((V0 * a00 + V1 * a10 + V2 * a20 : ℝ) : ℂ)) *
        (-Complex.I * ((2 * K * (R₀ - a₀) / (rt2 * a₀ ^ 3) : ℝ) : ℂ) * (s0 : ℂ)) +
      (-Complex.I * ((R₀ / rt2 / d : ℝ) : ℂ) *
        ((V0 * a01 + V1 * a11 + V2 * a21 : ℝ) : ℂ)) *
        (-Complex.I * ((2 * K * (R₀ - a₀) / (rt2 * a₀ ^ 3) : ℝ) : ℂ) * (s1 : ℂ)) +
      (-Complex.I * ((R₀ / rt2 / d : ℝ) : ℂ) *
        ((V0 * a02 + V1 * a12 + V2 * a22 : ℝ) : ℂ)) *
        (-Complex.I * ((2 * K * (R₀ - a₀) / (rt2 * a₀ ^ 3) : ℝ) : ℂ) * (s2 : ℂ))) =
      ((K * R₀ * (R₀ - a₀) / a₀ ^ 3 *
        (D - (V0 * a00 * s0 + V1 * a10 * s0 + V2 * a20 * s0 +
          (V0 * a01 * s1 + V1 * a11 * s1 + V2 * a21 * s1) +
          (V0 * a02 * s2 + V1 * a12 * s2 + V2 * a22 * s2)) / d) : ℝ) : ℂ) := by
  push_cast
  field_simp [ha₀, hd, hrt2]
  rw [Complex.I_sq, show (rt2 : ℂ) ^ 2 = 2 by exact_mod_cast hrt2_sq]
  ring

/-- Exact closed-form 3D FCC particle-size stress Green's function `S_{αβ}(k)` away from zeros
of `fccDet`. -/
theorem stressGreenSize_fcc_eq {K a₀ R₀ : ℝ} (hK : K ≠ 0) (ha₀ : a₀ ≠ 0) (hR₀ : R₀ ≠ 0)
    (k : EuclideanSpace ℝ (Fin 3))
    (hdet :
      fccDet
        (fccP a₀ R₀ (k 0 * R₀ / Real.sqrt 2) (k 1 * R₀ / Real.sqrt 2) (k 2 * R₀ / Real.sqrt 2))
        (fccP a₀ R₀ (k 1 * R₀ / Real.sqrt 2) (k 2 * R₀ / Real.sqrt 2) (k 0 * R₀ / Real.sqrt 2))
        (fccP a₀ R₀ (k 2 * R₀ / Real.sqrt 2) (k 0 * R₀ / Real.sqrt 2) (k 1 * R₀ / Real.sqrt 2))
        (fccQ a₀ (k 1 * R₀ / Real.sqrt 2) (k 2 * R₀ / Real.sqrt 2))
        (fccQ a₀ (k 2 * R₀ / Real.sqrt 2) (k 0 * R₀ / Real.sqrt 2))
        (fccQ a₀ (k 0 * R₀ / Real.sqrt 2) (k 1 * R₀ / Real.sqrt 2)) ≠ 0)
    (α β : Fin 3) :
    let kx := k 0 * R₀ / Real.sqrt 2
    let ky := k 1 * R₀ / Real.sqrt 2
    let kz := k 2 * R₀ / Real.sqrt 2
    let M := fccSymMat (fccP a₀ R₀ kx ky kz) (fccP a₀ R₀ ky kz kx) (fccP a₀ R₀ kz kx ky)
      (fccQ a₀ ky kz) (fccQ a₀ kz kx) (fccQ a₀ kx ky)
    let src : Fin 3 → ℝ :=
      ![(Real.cos ky + Real.cos kz) * Real.sin kx,
        (Real.cos kz + Real.cos kx) * Real.sin ky,
        (Real.cos kx + Real.cos ky) * Real.sin kz]
    stressGreenSize (fccNeighbors R₀) (fccRefForce K a₀ R₀)
        (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j))
        (fun j ↦ bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j)) k α β =
      (((K * R₀ * (R₀ - a₀) / a₀ ^ 3) *
        (fccDirectStress kx ky kz α β -
          (∑ ν : Fin 3, ∑ μ : Fin 3,
            fccStressVertex a₀ R₀ kx ky kz α β μ * M.adjugate μ ν * src ν) / M.det) : ℝ) : ℂ) := by
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [stressGreenSize_eq_sum_stressGreenForce, fcc_sum_direct ha₀ hR₀ k α β, Fin.sum_univ_three,
    stressGreenForce_fcc_eq hK ha₀ hR₀ k hdet 0 α β,
    stressGreenForce_fcc_eq hK ha₀ hR₀ k hdet 1 α β,
    stressGreenForce_fcc_eq hK ha₀ hR₀ k hdet 2 α β, sizeSourceVec_fcc_eq hR₀ k]
  dsimp only
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Fin.sum_univ_three]
  set M := fccSymMat
    (fccP a₀ R₀ (k 0 * R₀ / Real.sqrt 2) (k 1 * R₀ / Real.sqrt 2) (k 2 * R₀ / Real.sqrt 2))
    (fccP a₀ R₀ (k 1 * R₀ / Real.sqrt 2) (k 2 * R₀ / Real.sqrt 2) (k 0 * R₀ / Real.sqrt 2))
    (fccP a₀ R₀ (k 2 * R₀ / Real.sqrt 2) (k 0 * R₀ / Real.sqrt 2) (k 1 * R₀ / Real.sqrt 2))
    (fccQ a₀ (k 1 * R₀ / Real.sqrt 2) (k 2 * R₀ / Real.sqrt 2))
    (fccQ a₀ (k 2 * R₀ / Real.sqrt 2) (k 0 * R₀ / Real.sqrt 2))
    (fccQ a₀ (k 0 * R₀ / Real.sqrt 2) (k 1 * R₀ / Real.sqrt 2))
  have hdet' : M.det ≠ 0 := by dsimp only [M]; rw [fccSymMat_det]; exact hdet
  set V := fccStressVertex a₀ R₀
    (k 0 * R₀ / Real.sqrt 2) (k 1 * R₀ / Real.sqrt 2) (k 2 * R₀ / Real.sqrt 2) α β
  set D := fccDirectStress
    (k 0 * R₀ / Real.sqrt 2) (k 1 * R₀ / Real.sqrt 2) (k 2 * R₀ / Real.sqrt 2) α β
  set s0 := (Real.cos (k 1 * R₀ / Real.sqrt 2) + Real.cos (k 2 * R₀ / Real.sqrt 2)) *
    Real.sin (k 0 * R₀ / Real.sqrt 2)
  set s1 := (Real.cos (k 2 * R₀ / Real.sqrt 2) + Real.cos (k 0 * R₀ / Real.sqrt 2)) *
    Real.sin (k 1 * R₀ / Real.sqrt 2)
  set s2 := (Real.cos (k 0 * R₀ / Real.sqrt 2) + Real.cos (k 1 * R₀ / Real.sqrt 2)) *
    Real.sin (k 2 * R₀ / Real.sqrt 2)
  exact stressGreenSize_complex_alg K R₀ a₀ (Real.sqrt 2) ha₀ hdet' hsqrt2_ne hsq2
    D (V 0) (V 1) (V 2)
    (M.adjugate 0 0) (M.adjugate 0 1) (M.adjugate 0 2)
    (M.adjugate 1 0) (M.adjugate 1 1) (M.adjugate 1 2)
    (M.adjugate 2 0) (M.adjugate 2 1) (M.adjugate 2 2) s0 s1 s2

/-! ### 2. 3D FCC Continuum Dynamical Matrix, Determinant, and Sharp Stability -/

/-- Continuum `3 × 3` FCC small-`k` dynamical matrix
`M(k) = c₀ |k|² I₃ + a₀ (kᵢ kⱼ (2 - δᵢⱼ))` where `c₀ = 2 R₀ - 3 a₀`. -/
noncomputable def fccAsymptMatrix (R₀ a₀ : ℝ) (k : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let c₀ := 2 * R₀ - 3 * a₀
  let k2 := k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2
  !![c₀ * k2 + a₀ * k 0 ^ 2, 2 * a₀ * k 0 * k 1, 2 * a₀ * k 0 * k 2;
     2 * a₀ * k 0 * k 1, c₀ * k2 + a₀ * k 1 ^ 2, 2 * a₀ * k 1 * k 2;
     2 * a₀ * k 0 * k 2, 2 * a₀ * k 1 * k 2, c₀ * k2 + a₀ * k 2 ^ 2]

/-- Definitional expansion of `fccAsymptMatrix`. -/
theorem fccAsymptMatrix_def (R₀ a₀ : ℝ) (k : EuclideanSpace ℝ (Fin 3)) :
    fccAsymptMatrix R₀ a₀ k =
      let c₀ := 2 * R₀ - 3 * a₀
      let k2 := k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2
      !![c₀ * k2 + a₀ * k 0 ^ 2, 2 * a₀ * k 0 * k 1, 2 * a₀ * k 0 * k 2;
         2 * a₀ * k 0 * k 1, c₀ * k2 + a₀ * k 1 ^ 2, 2 * a₀ * k 1 * k 2;
         2 * a₀ * k 0 * k 2, 2 * a₀ * k 1 * k 2, c₀ * k2 + a₀ * k 2 ^ 2] := by rfl

/-- Entrywise formula for `fccAsymptMatrix`. -/
@[simp]
theorem fccAsymptMatrix_apply (R₀ a₀ : ℝ) (k : EuclideanSpace ℝ (Fin 3)) (μ ν : Fin 3) :
    fccAsymptMatrix R₀ a₀ k μ ν =
      (if μ = ν then (2 * R₀ - 3 * a₀) * (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) else 0) +
        (if μ = ν then 1 else 2) * a₀ * k μ * k ν := by
  rw [fccAsymptMatrix_def]
  fin_cases μ <;> fin_cases ν <;> simp <;> ring

/-- Repaired 3D FCC continuum determinant polynomial `d_repaired(k)` correcting `c₀ - a₀` to
`c₀ + a₀` and `(3/2) ∑_{α≠β}` in Eqs. (1082)/(1134). -/
noncomputable def fccAsymptDet (R₀ a₀ : ℝ) (k : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let c₀ := 2 * R₀ - 3 * a₀
  let k2 := k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2
  c₀ ^ 2 * (c₀ + a₀) * k2 ^ 3 -
    3 * a₀ ^ 2 * c₀ * k2 * (k 0 ^ 2 * k 1 ^ 2 + k 1 ^ 2 * k 2 ^ 2 + k 2 ^ 2 * k 0 ^ 2) +
    5 * a₀ ^ 3 * (k 0 * k 1 * k 2) ^ 2

/-- Definitional expansion of `fccAsymptDet`. -/
theorem fccAsymptDet_def (R₀ a₀ : ℝ) (k : EuclideanSpace ℝ (Fin 3)) :
    fccAsymptDet R₀ a₀ k =
      let c₀ := 2 * R₀ - 3 * a₀
      let k2 := k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2
      c₀ ^ 2 * (c₀ + a₀) * k2 ^ 3 -
        3 * a₀ ^ 2 * c₀ * k2 * (k 0 ^ 2 * k 1 ^ 2 + k 1 ^ 2 * k 2 ^ 2 + k 2 ^ 2 * k 0 ^ 2) +
        5 * a₀ ^ 3 * (k 0 * k 1 * k 2) ^ 2 := by rfl

/-- Exact determinant identity `(fccAsymptMatrix R₀ a₀ k).det = fccAsymptDet R₀ a₀ k`. -/
theorem fccAsymptMatrix_det_eq (R₀ a₀ : ℝ) (k : EuclideanSpace ℝ (Fin 3)) :
    (fccAsymptMatrix R₀ a₀ k).det = fccAsymptDet R₀ a₀ k := by
  rw [fccAsymptMatrix_def, fccAsymptDet_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  ring

/-- `fccAsymptDet` is homogeneous of degree `6` in the wavevector `k`. -/
theorem fccAsymptDet_homog_six (R₀ a₀ t : ℝ) (k : EuclideanSpace ℝ (Fin 3)) :
    fccAsymptDet R₀ a₀ (t • k) = t ^ 6 * fccAsymptDet R₀ a₀ k := by
  simp only [fccAsymptDet_def, PiLp.smul_apply, smul_eq_mul]; ring

private lemma schur_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ x ^ 3 + y ^ 3 + z ^ 3 - x ^ 2 * y - x * y ^ 2 - y ^ 2 * z - y * z ^ 2 -
      z ^ 2 * x - z * x ^ 2 + 3 * x * y * z := by
  have h1 : ∀ a b c : ℝ, 0 ≤ a → a ≤ b → b ≤ c →
      0 ≤ a ^ 3 + b ^ 3 + c ^ 3 - a ^ 2 * b - a * b ^ 2 - b ^ 2 * c - b * c ^ 2 -
        c ^ 2 * a - c * a ^ 2 + 3 * a * b * c := fun a b c ha hab hbc ↦ by
    have hsum :
        a ^ 3 + b ^ 3 + c ^ 3 - a ^ 2 * b - a * b ^ 2 - b ^ 2 * c - b * c ^ 2 -
          c ^ 2 * a - c * a ^ 2 + 3 * a * b * c =
          (c - b) ^ 2 * (c + b - a) + a * (b - a) * (c - a) := by ring
    rw [hsum]
    have h1 : 0 ≤ (c - b) ^ 2 * (c + b - a) := mul_nonneg (sq_nonneg _) (by linarith)
    have h2 : 0 ≤ a * (b - a) * (c - a) :=
      mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hab)) (sub_nonneg.mpr (hab.trans hbc))
    linarith
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact h1 x y z hx hxy hyz
    · rcases le_total x z with hxz | hzx
      · have := h1 x z y hx hxz hzy; linarith
      · have := h1 z x y hz hzx hxy; linarith
  · rcases le_total x z with hxz | hzx
    · have := h1 y x z hy hyx hxz; linarith
    · rcases le_total y z with hyz | hzy
      · have := h1 y z x hy hyz hzx; linarith
      · have := h1 z y x hz hzy hyx; linarith

/-- Sharp positivity of `fccAsymptDet R₀ a₀ v` for `7 * a₀ / 4 < R₀` and `v ≠ 0`
(the exact threshold above the `[1, 1, 0]` shear instability at `7 * a₀ / 4`). -/
theorem fccAsymptDet_pos {R₀ a₀ : ℝ} (ha₀ : 0 < a₀) (hR₀ : 7 * a₀ / 4 < R₀)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    0 < fccAsymptDet R₀ a₀ v := by
  set x := v 0 ^ 2; set y := v 1 ^ 2; set z := v 2 ^ 2
  have hx : 0 ≤ x := sq_nonneg _; have hy : 0 ≤ y := sq_nonneg _; have hz : 0 ≤ z := sq_nonneg _
  have hv_sq : 0 < x + y + z := by
    have hnorm := norm_pos_iff.mpr hv
    have hnsq : ‖v‖ ^ 2 = x + y + z := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs, x, y, z]
    rw [← hnsq]; positivity
  set t := 2 * R₀ - 7 * a₀ / 2
  have ht : 0 < t := by dsimp only [t]; linarith
  have hschur := schur_nonneg hx hy hz
  have hd0 : 0 ≤ (a₀ ^ 3 / 8) *
      (3 * (x ^ 3 + y ^ 3 + z ^ 3 - x ^ 2 * y - x * y ^ 2 - y ^ 2 * z - y * z ^ 2 -
        z ^ 2 * x - z * x ^ 2 + 3 * x * y * z) + 13 * x * y * z) := by
    have hxyz : 0 ≤ x * y * z := mul_nonneg (mul_nonneg hx hy) hz
    positivity
  have hq : 0 < (a₀ ^ 2 / 4) * (x + y + z) *
      (7 * x ^ 2 + 2 * x * y + 2 * x * z + 7 * y ^ 2 + 2 * y * z + 7 * z ^ 2) := by
    have h1 : 0 < 7 * x ^ 2 + 2 * x * y + 2 * x * z + 7 * y ^ 2 + 2 * y * z + 7 * z ^ 2 := by
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, mul_nonneg hx hy, mul_nonneg hy hz,
        mul_nonneg hz hx]
    positivity
  have h2 : 0 < (5 * a₀ / 2) * (x + y + z) ^ 3 := by positivity
  have h3 : 0 < (x + y + z) ^ 3 := by positivity
  have hid : fccAsymptDet R₀ a₀ v =
      (a₀ ^ 3 / 8) * (3 * (x ^ 3 + y ^ 3 + z ^ 3 - x ^ 2 * y - x * y ^ 2 - y ^ 2 * z -
        y * z ^ 2 - z ^ 2 * x - z * x ^ 2 + 3 * x * y * z) + 13 * x * y * z) +
        t * ((a₀ ^ 2 / 4) * (x + y + z) *
          (7 * x ^ 2 + 2 * x * y + 2 * x * z + 7 * y ^ 2 + 2 * y * z + 7 * z ^ 2)) +
        t ^ 2 * ((5 * a₀ / 2) * (x + y + z) ^ 3) + t ^ 3 * (x + y + z) ^ 3 := by
    rw [fccAsymptDet_def]
    dsimp only [x, y, z, t]
    ring
  rw [hid]
  have ht1 := mul_pos ht hq
  have ht2 := mul_pos (sq_pos_of_pos ht) h2
  have ht3 := mul_pos (pow_pos ht 3) h3
  linarith

/-- Invertibility of `fccAsymptMatrix R₀ a₀ v` for `7 * a₀ / 4 < R₀` and `v ≠ 0`. -/
theorem fccAsymptMatrix_isUnit_det {R₀ a₀ : ℝ} (ha₀ : 0 < a₀) (hR₀ : 7 * a₀ / 4 < R₀)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    IsUnit (fccAsymptMatrix R₀ a₀ v).det := by
  rw [fccAsymptMatrix_det_eq]
  exact (fccAsymptDet_pos ha₀ hR₀ hv).ne'.isUnit

/-- Refutation showing `fccAsymptDet` fails positivity on `(3 * a₀ / 2, 7 * a₀ / 4]` along
`[1, 1, 0]` and `[1, 1, 1]`, proving `7 * a₀ / 4 < R₀` is sharp. -/
theorem errata_fcc_det_below_seven_fourths {a₀ : ℝ} :
    fccAsymptDet (7 * a₀ / 4) a₀ !₂[1, 1, 0] = 0 ∧
      fccAsymptDet (5 * a₀ / 3) a₀ !₂[1, 1, 1] = 0 ∧
      ∀ R₀ : ℝ, 3 * a₀ / 2 < R₀ → R₀ < 7 * a₀ / 4 →
        fccAsymptDet R₀ a₀ !₂[1, 1, 0] < 0 := by
  refine ⟨?_, ?_, fun R₀ hlo hhi ↦ ?_⟩
  · rw [fccAsymptDet_def]; simp; ring
  · rw [fccAsymptDet_def]; simp; ring
  · have hfac : fccAsymptDet R₀ a₀ !₂[1, 1, 0] =
        2 * (2 * R₀ - 3 * a₀) * (4 * R₀ - 7 * a₀) * (4 * R₀ - 3 * a₀) := by
      rw [fccAsymptDet_def]; simp; ring
    rw [hfac]
    have h1 : 0 < 2 * R₀ - 3 * a₀ := by linarith
    have h2 : 4 * R₀ - 7 * a₀ < 0 := by linarith
    have h3 : 0 < 4 * R₀ - 3 * a₀ := by linarith
    nlinarith [mul_pos h1 h3]

/-- Errata refuting the Eqs. (1082)/(1134) formula for `d(k)` (`c₀ - a₀` instead of `c₀ + a₀`
and ambiguous `(3/2) ∑ k_α² k_β²`) at `R₀ = 1, a₀ = 1/2` along `(1, 1, 0)` and `(1, 0, 0)`. -/
theorem errata_fcc_denom_eq1082_1134 :
    let dTexAll := fun (R₀ a₀ : ℝ) (k : EuclideanSpace ℝ (Fin 3)) ↦
      let c₀ := 2 * R₀ - 3 * a₀
      let k2 := k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2
      c₀ ^ 2 * (c₀ - a₀) * k2 ^ 3 - (3 * a₀ ^ 2 / 2) * c₀ * k2 ^ 3 +
        5 * a₀ ^ 3 * (k 0 * k 1 * k 2) ^ 2
    let dTexOff := fun (R₀ a₀ : ℝ) (k : EuclideanSpace ℝ (Fin 3)) ↦
      let c₀ := 2 * R₀ - 3 * a₀
      let k2 := k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2
      c₀ ^ 2 * (c₀ - a₀) * k2 ^ 3 -
        3 * a₀ ^ 2 * c₀ * k2 * (k 0 ^ 2 * k 1 ^ 2 + k 1 ^ 2 * k 2 ^ 2 + k 2 ^ 2 * k 0 ^ 2) +
        5 * a₀ ^ 3 * (k 0 * k 1 * k 2) ^ 2
    dTexAll 1 (1 / 2) !₂[1, 1, 0] < 0 ∧ dTexOff 1 (1 / 2) !₂[1, 1, 0] < 0 ∧
      dTexAll 1 (1 / 2) !₂[1, 0, 0] < 0 ∧ dTexOff 1 (1 / 2) !₂[1, 0, 0] = 0 ∧
      0 < fccAsymptDet 1 (1 / 2) !₂[1, 1, 0] ∧ 0 < fccAsymptDet 1 (1 / 2) !₂[1, 0, 0] := by
  dsimp only
  simp only [fccAsymptDet_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  norm_num

/-! ### 3. Small-`k` Taylor Infrastructure and Continuum `dynMatrix` Limit -/

private lemma exp_imag_taylor_isBigO (n : ℕ) (hn : 0 < n) (a : ℝ) :
    (fun r : ℝ ↦ Complex.exp (↑(a * r) * Complex.I) -
      ∑ m ∈ Finset.range n, (↑(a * r) * Complex.I) ^ m / m.factorial) =O[𝓝 (0 : ℝ)]
      (fun r ↦ (r : ℂ) ^ n) := by
  refine Asymptotics.IsBigO.of_bound
    ((((n + 1 : ℕ) : ℝ) * ((n.factorial : ℝ) * (n : ℝ))⁻¹) * |a| ^ n) ?_
  have hball : ∀ᶠ r : ℝ in 𝓝 0, |r| ≤ (|a| + 1)⁻¹ := by
    filter_upwards [Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < (|a| + 1)⁻¹)] with r hr
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr; exact hr.le
  filter_upwards [hball] with r hr
  have har : ‖(↑(a * r) : ℂ) * Complex.I‖ ≤ 1 := by
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    calc |a| * |r| ≤ |a| * (|a| + 1)⁻¹ := by gcongr
      _ ≤ (|a| + 1) * (|a| + 1)⁻¹ := by gcongr; linarith
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hb := Complex.exp_bound har hn
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, norm_pow] at hb ⊢
  calc _ ≤ (|a| ^ n * |r| ^ n) * (((n + 1 : ℕ) : ℝ) * ((n.factorial : ℝ) * (n : ℝ))⁻¹) := hb
    _ = _ := by ring

private lemma ofReal_isBigO_iff {f : ℝ → ℝ} {n : ℕ} :
    (fun r ↦ ((f r : ℝ) : ℂ)) =O[𝓝 (0 : ℝ)] (fun r ↦ (r : ℂ) ^ n) →
      f =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ n) := by
  intro h; obtain ⟨C, hC⟩ := h.bound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC] with r hr
  simpa only [Complex.norm_real, norm_pow] using hr

/-- Monotonicity of monomial `O(r^n)` bounds near `0` for `m ≤ n`. -/
theorem isBigO_pow_le {m n : ℕ} (hmn : m ≤ n) :
    (fun r : ℝ ↦ r ^ n) =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ m) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with r hr
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hr
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg r) hr.le hmn

private lemma isBigO_const_mul_pow (c : ℝ) (n : ℕ) :
    (fun r : ℝ ↦ c * r ^ n) =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ n) :=
  Asymptotics.isBigO_const_mul_self c (fun r ↦ r ^ n) (𝓝 0)

/-- Constant function is `O(r^0)` near `0`. -/
theorem isBigO_const0 (c : ℝ) : (fun _ : ℝ ↦ c) =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ 0) :=
  (isBigO_const_mul_pow c 0).congr_left fun _ ↦ by simp

/-- Linear function `c * r` is `O(r^1)` near `0`. -/
theorem isBigO_const_mul_id (c : ℝ) :
    (fun r : ℝ ↦ c * r) =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ 1) :=
  (isBigO_const_mul_pow c 1).congr_left fun _ ↦ by simp

private lemma cos_mul_taylor2_isBigO (a : ℝ) :
    (fun r : ℝ ↦ Real.cos (a * r) - (1 - a ^ 2 / 2 * r ^ 2)) =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ 4) := by
  refine ofReal_isBigO_iff ?_
  have h1 := exp_imag_taylor_isBigO 4 (by norm_num) a
  have h2 := exp_imag_taylor_isBigO 4 (by norm_num) (-a)
  refine (((h1.add h2).const_mul_left (1 / 2 : ℂ))).congr_left fun r ↦ ?_
  rw [Complex.ofReal_sub, Complex.ofReal_cos, Complex.cos]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma sin_mul_sub_isBigO (a : ℝ) :
    (fun r : ℝ ↦ Real.sin (a * r) - a * r) =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ 3) := by
  refine ofReal_isBigO_iff ?_
  have h1 := exp_imag_taylor_isBigO 3 (by norm_num) a
  have h2 := exp_imag_taylor_isBigO 3 (by norm_num) (-a)
  refine (((h2.sub h1).const_mul_left (Complex.I / 2))).congr_left fun r ↦ ?_
  rw [Complex.ofReal_sub, Complex.ofReal_sin, Complex.sin]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma cos_sub_one_isBigO (a : ℝ) :
    (fun r : ℝ ↦ Real.cos (a * r) - 1) =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ 2) :=
  (((cos_mul_taylor2_isBigO a).trans (isBigO_pow_le (by norm_num : 2 ≤ 4))).add
    (isBigO_const_mul_pow (-(a ^ 2 / 2)) 2)).congr_left fun r ↦ by ring

/-- Product Taylor remainder bound for two functions approximated by `P₁` and `P₂` near `0`. -/
theorem isBigO_mul_poly {f₁ f₂ P₁ P₂ : ℝ → ℝ} {a₁ a₂ n₁ n₂ m : ℕ}
    (h1 : (fun r ↦ f₁ r - P₁ r) =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ n₁))
    (h2 : (fun r ↦ f₂ r - P₂ r) =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ n₂))
    (hp1 : P₁ =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ a₁)) (hp2 : P₂ =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ a₂))
    (hm1 : m ≤ n₁ + a₂) (hm2 : m ≤ a₁ + n₂) (hm3 : m ≤ n₁ + n₂) :
    (fun r ↦ f₁ r * f₂ r - P₁ r * P₂ r) =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ m) := by
  rw [show (fun r ↦ f₁ r * f₂ r - P₁ r * P₂ r) = fun r ↦
      (f₁ r - P₁ r) * P₂ r + P₁ r * (f₂ r - P₂ r) + (f₁ r - P₁ r) * (f₂ r - P₂ r) from
    funext fun r ↦ by ring]
  exact ((((h1.mul hp2).congr_right fun r ↦ by ring).trans (isBigO_pow_le hm1)).add
    (((hp1.mul h2).congr_right fun r ↦ by ring).trans (isBigO_pow_le hm2))).add
    (((h1.mul h2).congr_right fun r ↦ by ring).trans (isBigO_pow_le hm3))

/-- Leading-order product asymptotic `f₁(r) f₂(r) = c₁ c₂ r^(d₁+d₂) + O(r^(d₁+d₂+2))`
near `0`. -/
theorem isBigO_mul_pow_lead {f₁ f₂ : ℝ → ℝ} {c₁ c₂ : ℝ} {d₁ d₂ : ℕ}
    (h1 : (fun r ↦ f₁ r - c₁ * r ^ d₁) =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ (d₁ + 2)))
    (h2 : (fun r ↦ f₂ r - c₂ * r ^ d₂) =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ (d₂ + 2))) :
    (fun r ↦ f₁ r * f₂ r - (c₁ * c₂) * r ^ (d₁ + d₂)) =O[𝓝 (0 : ℝ)]
      (fun r ↦ r ^ (d₁ + d₂ + 2)) :=
  (isBigO_mul_poly h1 h2 (isBigO_const_mul_pow c₁ d₁) (isBigO_const_mul_pow c₂ d₂)
    (m := d₁ + d₂ + 2) (by omega) (by omega) (by omega)).congr_left fun r ↦ by
    rw [pow_add]; ring

private lemma isBigO_triple_pow_lead {f₁ f₂ f₃ : ℝ → ℝ} {c₁ c₂ c₃ : ℝ} {d₁ d₂ d₃ : ℕ}
    (h1 : (fun r ↦ f₁ r - c₁ * r ^ d₁) =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ (d₁ + 2)))
    (h2 : (fun r ↦ f₂ r - c₂ * r ^ d₂) =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ (d₂ + 2)))
    (h3 : (fun r ↦ f₃ r - c₃ * r ^ d₃) =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ (d₃ + 2))) :
    (fun r ↦ f₁ r * f₂ r * f₃ r - (c₁ * c₂ * c₃) * r ^ (d₁ + d₂ + d₃)) =O[𝓝 (0 : ℝ)]
      (fun r ↦ r ^ (d₁ + d₂ + d₃ + 2)) :=
  isBigO_mul_pow_lead (isBigO_mul_pow_lead h1 h2) h3

private lemma tendsto_div_pow_of_isBigO {f : ℝ → ℝ} {a : ℝ} {k : ℕ}
    (hf : (fun r ↦ f r - a * r ^ k) =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ (k + 1))) :
    Tendsto (fun r : ℝ ↦ f r / r ^ k) (𝓝[≠] 0) (𝓝 a) := by
  have h0 : (fun r : ℝ ↦ (f r - a * r ^ k) / r ^ k) =O[𝓝[≠] 0] (fun r ↦ r) := by
    obtain ⟨C, hC⟩ := (hf.mono nhdsWithin_le_nhds).bound
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hC, self_mem_nhdsWithin] with r hr hr0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, pow_succ] at hr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow,
      div_le_iff₀ (pow_pos (abs_pos.mpr hr0) k)]
    simpa [mul_comm, mul_assoc] using hr
  have ht0 : Tendsto (fun r : ℝ ↦ (f r - a * r ^ k) / r ^ k) (𝓝[≠] 0) (𝓝 0) :=
    h0.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
  have heq : (fun r : ℝ ↦ (f r - a * r ^ k) / r ^ k + a) =ᶠ[𝓝[≠] 0] fun r ↦ f r / r ^ k := by
    filter_upwards [self_mem_nhdsWithin] with r hr; field_simp [pow_ne_zero k hr]; ring
  exact (by simpa using ht0.add_const a :
    Tendsto (fun r : ℝ ↦ (f r - a * r ^ k) / r ^ k + a) (𝓝[≠] 0) (𝓝 a)).congr' heq

/-- Punctured-neighborhood nonvanishing and ratio limit `num(r) / den(r) → c / d` from
leading-order `O(r^(k+1))` expansions when `d ≠ 0`. -/
theorem tendsto_ratio_of_isBigO {num den : ℝ → ℝ} {c d : ℝ} {k : ℕ} (hd : d ≠ 0)
    (hnum : (fun r ↦ num r - c * r ^ k) =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ (k + 1)))
    (hden : (fun r ↦ den r - d * r ^ k) =O[𝓝 (0 : ℝ)] (fun r ↦ r ^ (k + 1))) :
    (∀ᶠ r : ℝ in 𝓝[≠] 0, den r ≠ 0) ∧
      Tendsto (fun r : ℝ ↦ num r / den r) (𝓝[≠] 0) (𝓝 (c / d)) := by
  have hnum_div := tendsto_div_pow_of_isBigO hnum
  have hden_div := tendsto_div_pow_of_isBigO hden
  have hden_ne : ∀ᶠ r : ℝ in 𝓝[≠] 0, den r ≠ 0 := by
    filter_upwards [hden_div.eventually_ne hd, self_mem_nhdsWithin] with r hr _ hzero
    exact hr (by simp [hzero])
  have hcongr : (fun r : ℝ ↦ (num r / r ^ k) / (den r / r ^ k)) =ᶠ[𝓝[≠] 0]
      fun r ↦ num r / den r := by
    filter_upwards [self_mem_nhdsWithin] with r hr; field_simp [pow_ne_zero k hr]
  exact ⟨hden_ne, (hnum_div.div hden_div hd).congr' hcongr⟩

private lemma fccP_ray_isBigO (a₀ R₀ ax ay az : ℝ) :
    (fun r : ℝ ↦ fccP a₀ R₀ (ax * r) (ay * r) (az * r) -
      (-(((2 * R₀ - 3 * a₀) * (ax ^ 2 + ay ^ 2 + az ^ 2) + a₀ * ax ^ 2) / 2)) * r ^ 2) =O[𝓝 0]
      (fun r ↦ r ^ 4) := by
  have hp : ∀ c : ℝ, (fun r : ℝ ↦ 1 - c ^ 2 / 2 * r ^ 2) =O[𝓝 0] (fun r ↦ r ^ 0) := fun c ↦
    ((isBigO_const0 1).add ((isBigO_const_mul_pow (-(c ^ 2 / 2)) 2).trans
      (isBigO_pow_le (by norm_num)))).congr_left fun r ↦ by ring
  have hmul : ∀ b c : ℝ,
      (fun r : ℝ ↦ Real.cos (b * r) * Real.cos (c * r) -
        (1 - (b ^ 2 + c ^ 2) / 2 * r ^ 2)) =O[𝓝 0] (fun r ↦ r ^ 4) := fun b c ↦
    ((isBigO_mul_poly (cos_mul_taylor2_isBigO b) (cos_mul_taylor2_isBigO c) (hp b) (hp c)
      (m := 4) (by norm_num) (by norm_num) (by norm_num)).add
      (isBigO_const_mul_pow (b ^ 2 * c ^ 2 / 4) 4)).congr_left fun r ↦ by ring
  exact (((hmul ay az).const_mul_left (R₀ - 2 * a₀)).add
    (((hmul ax ay).add (hmul ax az)).const_mul_left (R₀ - a₀))).congr_left fun r ↦ by
    rw [fccP_def]; ring

private lemma fccQ_ray_isBigO (a₀ ab ac : ℝ) :
    (fun r : ℝ ↦ fccQ a₀ (ab * r) (ac * r) - (a₀ * ab * ac) * r ^ 2) =O[𝓝 0] (fun r ↦ r ^ 4) :=
  ((isBigO_mul_poly (sin_mul_sub_isBigO ab) (sin_mul_sub_isBigO ac)
    (isBigO_const_mul_id ab) (isBigO_const_mul_id ac) (m := 4) (by norm_num) (by norm_num)
    (by norm_num)).const_mul_left a₀).congr_left fun r ↦ by rw [fccQ_def]; ring

private noncomputable def fccRayP0 (R₀ a₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : ℝ :=
  -(R₀ ^ 2 / 4) * ((2 * R₀ - 3 * a₀) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + a₀ * v i ^ 2)

private noncomputable def fccRayQ0 (R₀ a₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) : ℝ :=
  (R₀ ^ 2 / 2) * a₀ * v i * v j

/-- Normalized `3 × 3` FCC lattice matrix evaluated along the wavevector ray `r • v`. -/
noncomputable def fccRaySymMat (a₀ R₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fccSymMat
    (fccP a₀ R₀ ((r • v) 0 * R₀ / Real.sqrt 2) ((r • v) 1 * R₀ / Real.sqrt 2)
      ((r • v) 2 * R₀ / Real.sqrt 2))
    (fccP a₀ R₀ ((r • v) 1 * R₀ / Real.sqrt 2) ((r • v) 2 * R₀ / Real.sqrt 2)
      ((r • v) 0 * R₀ / Real.sqrt 2))
    (fccP a₀ R₀ ((r • v) 2 * R₀ / Real.sqrt 2) ((r • v) 0 * R₀ / Real.sqrt 2)
      ((r • v) 1 * R₀ / Real.sqrt 2))
    (fccQ a₀ ((r • v) 1 * R₀ / Real.sqrt 2) ((r • v) 2 * R₀ / Real.sqrt 2))
    (fccQ a₀ ((r • v) 2 * R₀ / Real.sqrt 2) ((r • v) 0 * R₀ / Real.sqrt 2))
    (fccQ a₀ ((r • v) 0 * R₀ / Real.sqrt 2) ((r • v) 1 * R₀ / Real.sqrt 2))

/-- Definitional expansion of `fccRaySymMat`. -/
theorem fccRaySymMat_def (a₀ R₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    fccRaySymMat a₀ R₀ v r =
      fccSymMat
        (fccP a₀ R₀ ((r • v) 0 * R₀ / Real.sqrt 2) ((r • v) 1 * R₀ / Real.sqrt 2)
          ((r • v) 2 * R₀ / Real.sqrt 2))
        (fccP a₀ R₀ ((r • v) 1 * R₀ / Real.sqrt 2) ((r • v) 2 * R₀ / Real.sqrt 2)
          ((r • v) 0 * R₀ / Real.sqrt 2))
        (fccP a₀ R₀ ((r • v) 2 * R₀ / Real.sqrt 2) ((r • v) 0 * R₀ / Real.sqrt 2)
          ((r • v) 1 * R₀ / Real.sqrt 2))
        (fccQ a₀ ((r • v) 1 * R₀ / Real.sqrt 2) ((r • v) 2 * R₀ / Real.sqrt 2))
        (fccQ a₀ ((r • v) 2 * R₀ / Real.sqrt 2) ((r • v) 0 * R₀ / Real.sqrt 2))
        (fccQ a₀ ((r • v) 0 * R₀ / Real.sqrt 2) ((r • v) 1 * R₀ / Real.sqrt 2)) := by rfl

/-- Exact determinant polynomial `fccDet` evaluated along the wavevector ray `r • v`. -/
noncomputable def fccRayDet (a₀ R₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : ℝ :=
  fccDet
    (fccP a₀ R₀ ((r • v) 0 * R₀ / Real.sqrt 2) ((r • v) 1 * R₀ / Real.sqrt 2)
      ((r • v) 2 * R₀ / Real.sqrt 2))
    (fccP a₀ R₀ ((r • v) 1 * R₀ / Real.sqrt 2) ((r • v) 2 * R₀ / Real.sqrt 2)
      ((r • v) 0 * R₀ / Real.sqrt 2))
    (fccP a₀ R₀ ((r • v) 2 * R₀ / Real.sqrt 2) ((r • v) 0 * R₀ / Real.sqrt 2)
      ((r • v) 1 * R₀ / Real.sqrt 2))
    (fccQ a₀ ((r • v) 1 * R₀ / Real.sqrt 2) ((r • v) 2 * R₀ / Real.sqrt 2))
    (fccQ a₀ ((r • v) 2 * R₀ / Real.sqrt 2) ((r • v) 0 * R₀ / Real.sqrt 2))
    (fccQ a₀ ((r • v) 0 * R₀ / Real.sqrt 2) ((r • v) 1 * R₀ / Real.sqrt 2))

/-- Definitional expansion of `fccRayDet`. -/
theorem fccRayDet_def (a₀ R₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    fccRayDet a₀ R₀ v r =
      fccDet
        (fccP a₀ R₀ ((r • v) 0 * R₀ / Real.sqrt 2) ((r • v) 1 * R₀ / Real.sqrt 2)
          ((r • v) 2 * R₀ / Real.sqrt 2))
        (fccP a₀ R₀ ((r • v) 1 * R₀ / Real.sqrt 2) ((r • v) 2 * R₀ / Real.sqrt 2)
          ((r • v) 0 * R₀ / Real.sqrt 2))
        (fccP a₀ R₀ ((r • v) 2 * R₀ / Real.sqrt 2) ((r • v) 0 * R₀ / Real.sqrt 2)
          ((r • v) 1 * R₀ / Real.sqrt 2))
        (fccQ a₀ ((r • v) 1 * R₀ / Real.sqrt 2) ((r • v) 2 * R₀ / Real.sqrt 2))
        (fccQ a₀ ((r • v) 2 * R₀ / Real.sqrt 2) ((r • v) 0 * R₀ / Real.sqrt 2))
        (fccQ a₀ ((r • v) 0 * R₀ / Real.sqrt 2) ((r • v) 1 * R₀ / Real.sqrt 2)) := by rfl

private lemma fccP_ray_coord (a₀ R₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (i j l : Fin 3)
    (hsum : v i ^ 2 + v j ^ 2 + v l ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) :
    (fun r : ℝ ↦ fccP a₀ R₀ ((r • v) i * R₀ / Real.sqrt 2)
      ((r • v) j * R₀ / Real.sqrt 2) ((r • v) l * R₀ / Real.sqrt 2) -
      fccRayP0 R₀ a₀ v i * r ^ 2) =O[𝓝 0] (fun r ↦ r ^ 4) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine (fccP_ray_isBigO a₀ R₀ (v i * R₀ / Real.sqrt 2) (v j * R₀ / Real.sqrt 2)
    (v l * R₀ / Real.sqrt 2)).congr_left fun r ↦ ?_
  have hc : -(((2 * R₀ - 3 * a₀) * ((v i * R₀ / Real.sqrt 2) ^ 2 + (v j * R₀ / Real.sqrt 2) ^ 2 +
      (v l * R₀ / Real.sqrt 2) ^ 2) + a₀ * (v i * R₀ / Real.sqrt 2) ^ 2) / 2) =
      fccRayP0 R₀ a₀ v i := by
    rw [fccRayP0, ← hsum]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; rw [hsq2]; ring
  rw [hc]; simp only [PiLp.smul_apply, smul_eq_mul]; ring_nf

private lemma fccQ_ray_coord (a₀ R₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    (fun r : ℝ ↦ fccQ a₀ ((r • v) i * R₀ / Real.sqrt 2) ((r • v) j * R₀ / Real.sqrt 2) -
      fccRayQ0 R₀ a₀ v i j * r ^ 2) =O[𝓝 0] (fun r ↦ r ^ 4) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine (fccQ_ray_isBigO a₀ (v i * R₀ / Real.sqrt 2) (v j * R₀ / Real.sqrt 2)).congr_left
    fun r ↦ ?_
  have hc : a₀ * (v i * R₀ / Real.sqrt 2) * (v j * R₀ / Real.sqrt 2) = fccRayQ0 R₀ a₀ v i j := by
    rw [fccRayQ0]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; rw [hsq2]; ring
  rw [hc]; simp only [PiLp.smul_apply, smul_eq_mul]; ring_nf

private lemma fccRay_pq_coords (a₀ R₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ((fun r : ℝ ↦ fccP a₀ R₀ ((r • v) 0 * R₀ / Real.sqrt 2) ((r • v) 1 * R₀ / Real.sqrt 2)
        ((r • v) 2 * R₀ / Real.sqrt 2) - fccRayP0 R₀ a₀ v 0 * r ^ 2) =O[𝓝 0] (fun r ↦ r ^ 4)) ∧
    ((fun r : ℝ ↦ fccP a₀ R₀ ((r • v) 1 * R₀ / Real.sqrt 2) ((r • v) 2 * R₀ / Real.sqrt 2)
        ((r • v) 0 * R₀ / Real.sqrt 2) - fccRayP0 R₀ a₀ v 1 * r ^ 2) =O[𝓝 0] (fun r ↦ r ^ 4)) ∧
    ((fun r : ℝ ↦ fccP a₀ R₀ ((r • v) 2 * R₀ / Real.sqrt 2) ((r • v) 0 * R₀ / Real.sqrt 2)
        ((r • v) 1 * R₀ / Real.sqrt 2) - fccRayP0 R₀ a₀ v 2 * r ^ 2) =O[𝓝 0] (fun r ↦ r ^ 4)) ∧
    ((fun r : ℝ ↦ fccQ a₀ ((r • v) 1 * R₀ / Real.sqrt 2) ((r • v) 2 * R₀ / Real.sqrt 2) -
        fccRayQ0 R₀ a₀ v 1 2 * r ^ 2) =O[𝓝 0] (fun r ↦ r ^ 4)) ∧
    ((fun r : ℝ ↦ fccQ a₀ ((r • v) 2 * R₀ / Real.sqrt 2) ((r • v) 0 * R₀ / Real.sqrt 2) -
        fccRayQ0 R₀ a₀ v 2 0 * r ^ 2) =O[𝓝 0] (fun r ↦ r ^ 4)) ∧
    ((fun r : ℝ ↦ fccQ a₀ ((r • v) 0 * R₀ / Real.sqrt 2) ((r • v) 1 * R₀ / Real.sqrt 2) -
        fccRayQ0 R₀ a₀ v 0 1 * r ^ 2) =O[𝓝 0] (fun r ↦ r ^ 4)) :=
  ⟨fccP_ray_coord a₀ R₀ v 0 1 2 rfl,
   fccP_ray_coord a₀ R₀ v 1 2 0 (by ring),
   fccP_ray_coord a₀ R₀ v 2 0 1 (by ring),
   fccQ_ray_coord a₀ R₀ v 1 2,
   fccQ_ray_coord a₀ R₀ v 2 0,
   fccQ_ray_coord a₀ R₀ v 0 1⟩

/-- Small-`k` ray Taylor expansion of the adjugate matrix `(fccRaySymMat a₀ R₀ v r).adjugate`. -/
theorem fccSymMat_ray_adj_isBigO (a₀ R₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) :
    (fun r : ℝ ↦ (fccRaySymMat a₀ R₀ v r).adjugate i j -
      (R₀ ^ 4 / 16 * (fccAsymptMatrix R₀ a₀ v).adjugate i j) * r ^ 4) =O[𝓝 0]
      (fun r ↦ r ^ 6) := by
  obtain ⟨hp0, hp1, hp2, hq0, hq1, hq2⟩ := fccRay_pq_coords a₀ R₀ v
  have hM : fccSymMat (fccRayP0 R₀ a₀ v 0) (fccRayP0 R₀ a₀ v 1) (fccRayP0 R₀ a₀ v 2)
      (fccRayQ0 R₀ a₀ v 1 2) (fccRayQ0 R₀ a₀ v 2 0) (fccRayQ0 R₀ a₀ v 0 1) =
      -(R₀ ^ 2 / 4) • fccAsymptMatrix R₀ a₀ v := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [fccSymMat_def, fccAsymptMatrix_def, fccRayP0, fccRayQ0] <;> ring
  have hM_adj : (fccSymMat (fccRayP0 R₀ a₀ v 0) (fccRayP0 R₀ a₀ v 1) (fccRayP0 R₀ a₀ v 2)
      (fccRayQ0 R₀ a₀ v 1 2) (fccRayQ0 R₀ a₀ v 2 0) (fccRayQ0 R₀ a₀ v 0 1)).adjugate =
      (R₀ ^ 4 / 16) • (fccAsymptMatrix R₀ a₀ v).adjugate := by
    rw [hM, Matrix.adjugate_smul]
    simp only [Fintype.card_fin, show (3 : ℕ) - 1 = 2 from rfl]
    ring_nf
  have hEntry : ∀ i j : Fin 3,
      (fccSymMat (fccRayP0 R₀ a₀ v 0) (fccRayP0 R₀ a₀ v 1) (fccRayP0 R₀ a₀ v 2)
        (fccRayQ0 R₀ a₀ v 1 2) (fccRayQ0 R₀ a₀ v 2 0) (fccRayQ0 R₀ a₀ v 0 1)).adjugate i j =
        R₀ ^ 4 / 16 * (fccAsymptMatrix R₀ a₀ v).adjugate i j := fun i j ↦ by
    rw [hM_adj]; simp
  rw [← hEntry i j]
  revert i j
  refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) <;>
    · simp only [fccRaySymMat_def, fccSymMat_adjugate, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      first
      | exact ((isBigO_mul_pow_lead hp1 hp2).sub (isBigO_mul_pow_lead hq0 hq0)).congr_left
          fun r ↦ by ring1
      | exact ((isBigO_mul_pow_lead hp0 hp2).sub (isBigO_mul_pow_lead hq1 hq1)).congr_left
          fun r ↦ by ring1
      | exact ((isBigO_mul_pow_lead hp0 hp1).sub (isBigO_mul_pow_lead hq2 hq2)).congr_left
          fun r ↦ by ring1
      | exact ((isBigO_mul_pow_lead hp2 hq2).add (isBigO_mul_pow_lead hq0 hq1)).congr_left
          fun r ↦ by ring1
      | exact ((isBigO_mul_pow_lead hp1 hq1).add (isBigO_mul_pow_lead hq0 hq2)).congr_left
          fun r ↦ by ring1
      | exact ((isBigO_mul_pow_lead hp0 hq0).add (isBigO_mul_pow_lead hq1 hq2)).congr_left
          fun r ↦ by ring1

/-- Small-`k` ray Taylor expansion of `fccRayDet a₀ R₀ v r` with leading `r^6` term. -/
theorem fccDet_ray_isBigO (a₀ R₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    (fun r : ℝ ↦ fccRayDet a₀ R₀ v r -
      (-(R₀ ^ 6 / 64) * fccAsymptDet R₀ a₀ v) * r ^ 6) =O[𝓝 0] (fun r ↦ r ^ 8) := by
  obtain ⟨hp0, hp1, hp2, hq0, hq1, hq2⟩ := fccRay_pq_coords a₀ R₀ v
  have hdet_lead :
      fccDet (fccRayP0 R₀ a₀ v 0) (fccRayP0 R₀ a₀ v 1) (fccRayP0 R₀ a₀ v 2)
        (fccRayQ0 R₀ a₀ v 1 2) (fccRayQ0 R₀ a₀ v 2 0) (fccRayQ0 R₀ a₀ v 0 1) =
        -(R₀ ^ 6 / 64) * fccAsymptDet R₀ a₀ v := by
    simp only [fccDet_def, fccAsymptDet_def, fccRayP0, fccRayQ0]; ring
  rw [← hdet_lead]
  have t1 := isBigO_triple_pow_lead hp0 hp1 hp2
  have t2 := (isBigO_triple_pow_lead hq0 hq1 hq2).const_mul_left 2
  have t3 := isBigO_triple_pow_lead hp0 hq0 hq0
  have t4 := isBigO_triple_pow_lead hp1 hq1 hq1
  have t5 := isBigO_triple_pow_lead hp2 hq2 hq2
  exact ((((t1.sub t2).sub t3).sub t4).sub t5).congr_left fun r ↦ by
    simp only [fccRayDet_def, fccDet_def]; ring

/-- Punctured-neighborhood nonvanishing of `fccRayDet a₀ R₀ v r` whenever `R₀ ≠ 0` and
`fccAsymptDet R₀ a₀ v ≠ 0`. -/
theorem fccDet_eventually_ne {a₀ R₀ : ℝ} (hR₀ : R₀ ≠ 0)
    {v : EuclideanSpace ℝ (Fin 3)} (hdet : fccAsymptDet R₀ a₀ v ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝[≠] 0, fccRayDet a₀ R₀ v r ≠ 0 := by
  have hd_ne : -(R₀ ^ 6 / 64) * fccAsymptDet R₀ a₀ v ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 6 hR₀) (by norm_num))) hdet
  have h7 := (fccDet_ray_isBigO a₀ R₀ v).trans (isBigO_pow_le (by norm_num : 7 ≤ 8))
  exact (tendsto_ratio_of_isBigO hd_ne h7 h7).1

private lemma fccRaySymMat_entry_isBigO (a₀ R₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (μ ν : Fin 3) :
    (fun r : ℝ ↦ fccRaySymMat a₀ R₀ v r μ ν -
      (-(R₀ ^ 2 / 4) * fccAsymptMatrix R₀ a₀ v μ ν) * r ^ 2) =O[𝓝 0] (fun r ↦ r ^ 4) := by
  obtain ⟨hp0, hp1, hp2, hq0, hq1, hq2⟩ := fccRay_pq_coords a₀ R₀ v
  revert μ ν
  refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) <;>
    simp only [fccRaySymMat_def, fccSymMat_def, fccAsymptMatrix_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
  · exact hp0.congr_left fun r ↦ by simp only [fccRayP0]
  · exact (hq2.const_mul_left (-1)).congr_left fun r ↦ by simp only [fccRayQ0]; ring
  · exact (hq1.const_mul_left (-1)).congr_left fun r ↦ by simp only [fccRayQ0]; ring
  · exact (hq2.const_mul_left (-1)).congr_left fun r ↦ by simp only [fccRayQ0]; ring
  · exact hp1.congr_left fun r ↦ by simp only [fccRayP0]
  · exact (hq0.const_mul_left (-1)).congr_left fun r ↦ by simp only [fccRayQ0]; ring
  · exact (hq1.const_mul_left (-1)).congr_left fun r ↦ by simp only [fccRayQ0]; ring
  · exact (hq0.const_mul_left (-1)).congr_left fun r ↦ by simp only [fccRayQ0]; ring
  · exact hp2.congr_left fun r ↦ by simp only [fccRayP0]

/-- Small-`k` convergence of `-(2 a₀² / (K R₀ r²)) • A(r v)` to `fccAsymptMatrix R₀ a₀ v`
under the `2 * K` force-constant convention (`-(4 a₀² / ((2 K) R₀ r²))`). -/
theorem dynMatrix_fcc_ray_tendsto {K a₀ R₀ : ℝ} (hK : K ≠ 0) (ha₀ : a₀ ≠ 0) (hR₀ : R₀ ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun r : ℝ ↦
      ((-(2 * a₀ ^ 2 / (K * R₀)) / r ^ 2 : ℝ) : ℂ) •
        dynMatrix (fccNeighbors R₀)
          (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j)) (r • v))
      (𝓝[≠] 0) (𝓝 ((fccAsymptMatrix R₀ a₀ v).map Complex.ofRealHom)) := by
  have hentry_tendsto : ∀ μ ν : Fin 3,
      Tendsto (fun r : ℝ ↦
        (((-(2 * a₀ ^ 2 / (K * R₀)) / r ^ 2 : ℝ) : ℂ) •
          dynMatrix (fccNeighbors R₀)
            (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j)) (r • v))
          μ ν)
        (𝓝[≠] 0) (𝓝 ((fccAsymptMatrix R₀ a₀ v).map Complex.ofRealHom μ ν)) := by
    intro μ ν
    have hdiv : Tendsto (fun r : ℝ ↦ fccRaySymMat a₀ R₀ v r μ ν / r ^ 2) (𝓝[≠] 0)
        (𝓝 (-(R₀ ^ 2 / 4) * fccAsymptMatrix R₀ a₀ v μ ν)) :=
      tendsto_div_pow_of_isBigO
        ((fccRaySymMat_entry_isBigO a₀ R₀ v μ ν).trans (isBigO_pow_le (by norm_num : 3 ≤ 4)))
    have hsc : Tendsto (fun r : ℝ ↦
        ((-(4 / R₀ ^ 2) * (fccRaySymMat a₀ R₀ v r μ ν / r ^ 2) : ℝ) : ℂ)) (𝓝[≠] 0)
        (𝓝 ((fccAsymptMatrix R₀ a₀ v μ ν : ℝ) : ℂ)) := by
      have hlim : (-(4 / R₀ ^ 2) * (-(R₀ ^ 2 / 4) * fccAsymptMatrix R₀ a₀ v μ ν)) =
          fccAsymptMatrix R₀ a₀ v μ ν := by field_simp [hR₀]
      rw [← hlim]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp (hdiv.const_mul (-(4 / R₀ ^ 2)))
    refine hsc.congr fun r ↦ ?_
    rw [dynMatrix_fcc_eq hR₀ (r • v)]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      fccRaySymMat_def, ← Complex.ofReal_mul]
    congr 1; field_simp [hK, ha₀, hR₀]; ring
  exact tendsto_pi_nhds.mpr fun μ ↦ tendsto_pi_nhds.mpr fun ν ↦ hentry_tendsto μ ν

/-- Leading linear coefficient of `fccStressVertex` along the wavevector ray `r • v`. -/
noncomputable def fccVertexLin (R₀ a₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (α β ν : Fin 3) : ℝ :=
  if α = β then
    if ν = α then 2 * (3 * a₀ - 2 * R₀) * v α else -a₀ * v ν
  else if ν = α then -(2 * R₀ - 3 * a₀) * v β
  else if ν = β then -(2 * R₀ - 3 * a₀) * v α
  else 0

/-- Definitional expansion of `fccVertexLin`. -/
theorem fccVertexLin_def (R₀ a₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (α β ν : Fin 3) :
    fccVertexLin R₀ a₀ v α β ν =
      if α = β then
        if ν = α then 2 * (3 * a₀ - 2 * R₀) * v α else -a₀ * v ν
      else if ν = α then -(2 * R₀ - 3 * a₀) * v β
      else if ν = β then -(2 * R₀ - 3 * a₀) * v α
      else 0 := by rfl

/-- Small-`k` ray Taylor expansion of `fccStressVertex` with leading `r^1` term. -/
theorem fccStressVertex_ray_isBigO (a₀ R₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (α β ν : Fin 3) :
    (fun r : ℝ ↦
      fccStressVertex a₀ R₀ ((r • v) 0 * R₀ / Real.sqrt 2) ((r • v) 1 * R₀ / Real.sqrt 2)
        ((r • v) 2 * R₀ / Real.sqrt 2) α β ν -
      (R₀ / Real.sqrt 2 * fccVertexLin R₀ a₀ v α β ν) * r ^ 1) =O[𝓝 0] (fun r ↦ r ^ 3) := by
  set ax := v 0 * R₀ / Real.sqrt 2
  set ay := v 1 * R₀ / Real.sqrt 2
  set az := v 2 * R₀ / Real.sqrt 2
  let as_ : Fin 3 → ℝ := ![ax, ay, az]
  have has_eq : ∀ i : Fin 3, as_ i = v i * R₀ / Real.sqrt 2 := fun i ↦ by fin_cases i <;> rfl
  have hcsum : (fun r : ℝ ↦ Real.cos (ax * r) + Real.cos (ay * r) + Real.cos (az * r) - 3) =O[𝓝 0]
      (fun r ↦ r ^ 2) :=
    ((cos_sub_one_isBigO ax).add (cos_sub_one_isBigO ay) |>.add
      (cos_sub_one_isBigO az)).congr_left fun r ↦ by ring
  have hlin : ∀ i j : Fin 3,
      (fun r : ℝ ↦ (Real.cos (ax * r) + Real.cos (ay * r) + Real.cos (az * r) -
        Real.cos (as_ i * r)) * Real.sin (as_ j * r) - (2 * as_ j) * r ^ 1) =O[𝓝 0]
        (fun r ↦ r ^ 3) := fun i j ↦ by
    have hdiff : (fun r : ℝ ↦ (Real.cos (ax * r) + Real.cos (ay * r) + Real.cos (az * r) -
        Real.cos (as_ i * r)) - 2) =O[𝓝 0] (fun r ↦ r ^ 2) :=
      (hcsum.sub (cos_sub_one_isBigO (as_ i))).congr_left fun r ↦ by ring
    have h1 := isBigO_mul_poly hdiff (sin_mul_sub_isBigO (as_ j))
      (isBigO_const0 2) (isBigO_const_mul_id (as_ j)) (m := 3) (by norm_num) (by norm_num)
      (by norm_num)
    exact h1.congr_left fun r ↦ by ring
  have hmix : ∀ i j k : Fin 3,
      (fun r : ℝ ↦ -((R₀ - 2 * a₀) * (Real.cos (ax * r) + Real.cos (ay * r) +
          Real.cos (az * r) - Real.cos (as_ i * r) - Real.cos (as_ j * r)) +
        (R₀ - a₀) * Real.cos (as_ i * r)) * Real.sin (as_ k * r) -
        (-(2 * R₀ - 3 * a₀) * as_ k) * r ^ 1) =O[𝓝 0] (fun r ↦ r ^ 3) := fun i j k ↦ by
    have hbracket :
        (fun r : ℝ ↦ -((R₀ - 2 * a₀) * (Real.cos (ax * r) + Real.cos (ay * r) +
            Real.cos (az * r) - Real.cos (as_ i * r) - Real.cos (as_ j * r)) +
          (R₀ - a₀) * Real.cos (as_ i * r)) - (-(2 * R₀ - 3 * a₀))) =O[𝓝 0]
          (fun r ↦ r ^ 2) := by
      have hp1 := ((hcsum.sub (cos_sub_one_isBigO (as_ i))).sub
        (cos_sub_one_isBigO (as_ j))).const_mul_left (-(R₀ - 2 * a₀))
      have hp2 := (cos_sub_one_isBigO (as_ i)).const_mul_left (-(R₀ - a₀))
      exact (hp1.add hp2).congr_left fun r ↦ by ring
    exact (isBigO_mul_poly hbracket (sin_mul_sub_isBigO (as_ k))
      (isBigO_const0 (-(2 * R₀ - 3 * a₀))) (isBigO_const_mul_id (as_ k))
      (m := 3) (by norm_num) (by norm_num) (by norm_num)).congr_left fun r ↦ by ring
  have hcos_sin : ∀ i j : Fin 3,
      (fun r : ℝ ↦ Real.cos (as_ i * r) * Real.sin (as_ j * r) - as_ j * r ^ 1) =O[𝓝 0]
        (fun r ↦ r ^ 3) := fun i j ↦
    (isBigO_mul_poly (cos_sub_one_isBigO (as_ i)) (sin_mul_sub_isBigO (as_ j))
      (isBigO_const0 1) (isBigO_const_mul_id (as_ j)) (m := 3) (by norm_num) (by norm_num)
      (by norm_num)).congr_left fun r ↦ by ring
  have hmap : ∀ (r : ℝ) (x : Fin 3),
      (![(r • v) 0 * R₀ / Real.sqrt 2, (r • v) 1 * R₀ / Real.sqrt 2,
          (r • v) 2 * R₀ / Real.sqrt 2] : Fin 3 → ℝ) x = as_ x * r := fun r x ↦ by
    fin_cases x <;> simp [as_, ax, ay, az, PiLp.smul_apply, smul_eq_mul] <;> ring
  have h0 : ∀ r : ℝ, (r • v) 0 * R₀ / Real.sqrt 2 = ax * r := fun r ↦ by
    simp [ax, PiLp.smul_apply, smul_eq_mul]; ring
  have h1 : ∀ r : ℝ, (r • v) 1 * R₀ / Real.sqrt 2 = ay * r := fun r ↦ by
    simp [ay, PiLp.smul_apply, smul_eq_mul]; ring
  have h2 : ∀ r : ℝ, (r • v) 2 * R₀ / Real.sqrt 2 = az * r := fun r ↦ by
    simp [az, PiLp.smul_apply, smul_eq_mul]; ring
  simp only [fccStressVertex_def, fccVertexLin_def]
  split_ifs with hab hna hnb
  · exact ((hlin α α).const_mul_left (3 * a₀ - 2 * R₀)).congr_left fun r ↦ by
      simp_rw [hmap, h0, h1, h2, has_eq]; ring
  · exact ((hcos_sin α ν).const_mul_left (-a₀)).congr_left fun r ↦ by
      simp_rw [hmap, has_eq]; ring
  · exact (hmix α β β).congr_left fun r ↦ by
      simp_rw [hmap, h0, h1, h2, has_eq]; ring
  · exact (hmix β α α).congr_left fun r ↦ by
      simp_rw [hmap, h0, h1, h2, has_eq]; ring
  · simpa using (Asymptotics.isBigO_zero (fun r : ℝ ↦ r ^ 3) (𝓝 0))

/-- Small-`k` ray Taylor expansion of `fccDirectStress` around `if α = β then 4 else 0`. -/
theorem fccDirectStress_ray_isBigO (R₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (α β : Fin 3) :
    (fun r : ℝ ↦
      fccDirectStress ((r • v) 0 * R₀ / Real.sqrt 2) ((r • v) 1 * R₀ / Real.sqrt 2)
        ((r • v) 2 * R₀ / Real.sqrt 2) α β - (if α = β then 4 else 0)) =O[𝓝 0]
      (fun r ↦ r ^ 2) := by
  set ax := v 0 * R₀ / Real.sqrt 2
  set ay := v 1 * R₀ / Real.sqrt 2
  set az := v 2 * R₀ / Real.sqrt 2
  let as_ : Fin 3 → ℝ := ![ax, ay, az]
  have hcsum : (fun r : ℝ ↦ Real.cos (ax * r) + Real.cos (ay * r) + Real.cos (az * r) - 3) =O[𝓝 0]
      (fun r ↦ r ^ 2) :=
    ((cos_sub_one_isBigO ax).add (cos_sub_one_isBigO ay) |>.add
      (cos_sub_one_isBigO az)).congr_left fun r ↦ by ring
  have hmap : ∀ (r : ℝ) (x : Fin 3),
      (![(r • v) 0 * R₀ / Real.sqrt 2, (r • v) 1 * R₀ / Real.sqrt 2,
          (r • v) 2 * R₀ / Real.sqrt 2] : Fin 3 → ℝ) x = as_ x * r := fun r x ↦ by
    fin_cases x <;> simp [as_, ax, ay, az, PiLp.smul_apply, smul_eq_mul] <;> ring
  have h0 : ∀ r : ℝ, (r • v) 0 * R₀ / Real.sqrt 2 = ax * r := fun r ↦ by
    simp [ax, PiLp.smul_apply, smul_eq_mul]; ring
  have h1 : ∀ r : ℝ, (r • v) 1 * R₀ / Real.sqrt 2 = ay * r := fun r ↦ by
    simp [ay, PiLp.smul_apply, smul_eq_mul]; ring
  have h2 : ∀ r : ℝ, (r • v) 2 * R₀ / Real.sqrt 2 = az * r := fun r ↦ by
    simp [az, PiLp.smul_apply, smul_eq_mul]; ring
  simp only [fccDirectStress_def]
  split_ifs
  · have hdiff : (fun r : ℝ ↦ (Real.cos (ax * r) + Real.cos (ay * r) + Real.cos (az * r) -
        Real.cos (as_ α * r)) - 2) =O[𝓝 0] (fun r ↦ r ^ 2) :=
      (hcsum.sub (cos_sub_one_isBigO (as_ α))).congr_left fun r ↦ by ring
    have hm := isBigO_mul_poly (cos_sub_one_isBigO (as_ α)) hdiff
      (isBigO_const0 1) (isBigO_const0 2) (m := 2) (by norm_num) (by norm_num) (by norm_num)
    exact hm.congr_left fun r ↦ by
      simp_rw [hmap, h0, h1, h2]; ring
  · have hsin := isBigO_mul_poly
      ((sin_mul_sub_isBigO (as_ α)).trans (isBigO_pow_le (by norm_num : 2 ≤ 3)))
      ((sin_mul_sub_isBigO (as_ β)).trans (isBigO_pow_le (by norm_num : 2 ≤ 3)))
      (isBigO_const_mul_id (as_ α)) (isBigO_const_mul_id (as_ β)) (m := 2)
      (by norm_num) (by norm_num) (by norm_num)
    exact ((hsin.const_mul_left (-1)).add
      (isBigO_const_mul_pow (-(as_ α * as_ β)) 2)).congr_left fun r ↦ by
      simp_rw [hmap]; ring

/-- Small-`k` ray Taylor expansion of the 3D FCC particle-size source vector `src(r • v)`. -/
theorem fccSizeSource_ray_isBigO (R₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (ν : Fin 3) :
    let src : ℝ → Fin 3 → ℝ := fun r ↦
      ![(Real.cos ((r • v) 1 * R₀ / Real.sqrt 2) + Real.cos ((r • v) 2 * R₀ / Real.sqrt 2)) *
          Real.sin ((r • v) 0 * R₀ / Real.sqrt 2),
        (Real.cos ((r • v) 2 * R₀ / Real.sqrt 2) + Real.cos ((r • v) 0 * R₀ / Real.sqrt 2)) *
          Real.sin ((r • v) 1 * R₀ / Real.sqrt 2),
        (Real.cos ((r • v) 0 * R₀ / Real.sqrt 2) + Real.cos ((r • v) 1 * R₀ / Real.sqrt 2)) *
          Real.sin ((r • v) 2 * R₀ / Real.sqrt 2)]
    (fun r : ℝ ↦ src r ν - (2 * (v ν * R₀ / Real.sqrt 2)) * r ^ 1) =O[𝓝 0] (fun r ↦ r ^ 3) := by
  have hpair : ∀ a b c : ℝ,
      (fun r : ℝ ↦ (Real.cos (b * r) + Real.cos (c * r)) * Real.sin (a * r) -
        (2 * a) * r ^ 1) =O[𝓝 0] (fun r ↦ r ^ 3) := fun a b c ↦ by
    have hbc : (fun r : ℝ ↦ (Real.cos (b * r) + Real.cos (c * r)) - 2) =O[𝓝 0]
        (fun r ↦ r ^ 2) :=
      ((cos_sub_one_isBigO b).add (cos_sub_one_isBigO c)).congr_left fun r ↦ by ring
    exact (isBigO_mul_poly hbc (sin_mul_sub_isBigO a) (isBigO_const0 2) (isBigO_const_mul_id a)
      (m := 3) (by norm_num) (by norm_num) (by norm_num)).congr_left fun r ↦ by ring
  have hrw : ∀ (r : ℝ) (x : Fin 3), (r • v) x * R₀ / Real.sqrt 2 = (v x * R₀ / Real.sqrt 2) * r :=
    fun r x ↦ by simp [PiLp.smul_apply, smul_eq_mul]; ring
  revert ν
  refine forall_fin3 ?_ ?_ ?_
  · exact (hpair (v 0 * R₀ / Real.sqrt 2) (v 1 * R₀ / Real.sqrt 2)
      (v 2 * R₀ / Real.sqrt 2)).congr_left fun r ↦ by
      simp only [Matrix.cons_val_zero, hrw]
  · exact (hpair (v 1 * R₀ / Real.sqrt 2) (v 2 * R₀ / Real.sqrt 2)
      (v 0 * R₀ / Real.sqrt 2)).congr_left fun r ↦ by
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hrw]
  · exact (hpair (v 2 * R₀ / Real.sqrt 2) (v 0 * R₀ / Real.sqrt 2)
      (v 1 * R₀ / Real.sqrt 2)).congr_left fun r ↦ by
      simp only [Matrix.cons_val_two, hrw]; rfl

end Papers.arxiv_2312_09555

end
