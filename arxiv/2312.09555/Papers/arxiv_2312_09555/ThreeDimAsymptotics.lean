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
public import Papers.arxiv_2312_09555.ThreeDimSetup

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Three-Dimensional FCC Stress Green's Functions and Homogeneity (`arXiv:2312.09555v1`)

Small-wavevector limits of the 3D face-centered cubic (FCC) particle-size and force-pinning
stress Green's functions, exact `R₀ = 2 a₀` (`a₀ = 1/2`) specialization, spherical coordinate
representations, homogeneity of degree `-1` resolving the Section 7 `1/r` artifact, and repaired
Appendix A polynomials for Maharana and Ramola,
*"Stress correlations in near-crystalline packings"* (`arXiv:2312.09555v1`).

## Main declarations

- `fccSizeNumDiag`, `fccSizeNumOff`, `fccSizeNum`, `fccSizeLimit`,
  `stressGreenSize_fcc_tendsto`, `fccSizeLimit_at_two_a0_half`, `sphereDir`, `fccSphericalG`,
  `fccSphericalH`, `fccSizeLimit_spherical_eq`, `stressCorr3D`,
  `errata_fcc_sizeNumDiag_eq1136`, `errata_fcc_sizeNumOff_eq1141_sign`,
  `errata_fcc_spherical_eq1183_to_1186`: 3D particle-size limits, Eqs. (1162)–(1163) and
  (1180)–(1182) identifications, 3D Fourier stress correlations, and spherical/polynomial errata.
- `fccForceNumSame`, `fccForceNumOpp`, `fccForceNumCross`, `fccForceNumMixed`, `fccForceNum`,
  `fccForceLimit`, `stressGreenForce_fcc_tendsto`, `fccForceNum_homog_five`,
  `fccForceLimit_homog_neg_one`, `errata_fcc_forceNum_eq1085_to_1100`: 3D force-pinning limits,
  universal degree `-1` homogeneity explaining `1/r²` real-space scaling, and Appendix A
  numerator errata.

## Source correspondence

Corresponds to Sections 6.5 and 7 (lines 784–802, 863) and Appendix A (lines 1085–1189) of
`stress_correlation.tex` (`arXiv:2312.09555v1`).
-/

public section

namespace Papers.arxiv_2312_09555

open Complex Filter Matrix Real Topology
open scoped Topology

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | 0 => h0 | 1 => h1 | 2 => h2

private lemma fin3_arith :
    ((0 + 1 : Fin 3) = 1 ∧ (0 + 2 : Fin 3) = 2 ∧
     (1 + 1 : Fin 3) = 2 ∧ (1 + 2 : Fin 3) = 0 ∧
     (2 + 1 : Fin 3) = 0 ∧ (2 + 2 : Fin 3) = 1) ∧
    ((-0 - 1 : Fin 3) = 2 ∧ (-1 - 0 : Fin 3) = 2 ∧
     (-0 - 2 : Fin 3) = 1 ∧ (-2 - 0 : Fin 3) = 1 ∧
     (-1 - 2 : Fin 3) = 0 ∧ (-2 - 1 : Fin 3) = 0) := by decide

/-! ### 4. 3D FCC Particle-Size Stress Green's Functions, `R₀ = 2 a₀`, and Spherical Forms -/

/-- Repaired diagonal numerator polynomial `m_{αα}` for 3D particle-size disorder
(fixing Eq. 1136's `a₀²` inhomogeneity and `+ c₀ (8 c₁² + a₀ c₀)` sign). -/
def fccSizeNumDiag (R₀ a₀ ka kb kc : ℝ) : ℝ :=
  let c₀ := 2 * R₀ - 3 * a₀
  let c₁ := R₀ - 2 * a₀
  let k2 := ka ^ 2 + kb ^ 2 + kc ^ 2
  c₀ ^ 3 * k2 ^ 3 - a₀ ^ 2 * (4 * c₁ - a₀) * ka ^ 2 * kb ^ 2 * kc ^ 2 -
    c₀ * a₀ * k2 * (4 * c₁ * ka ^ 4 + a₀ * kb ^ 2 * kc ^ 2) -
    c₀ * (8 * c₁ ^ 2 + a₀ * c₀) * k2 ^ 2 * ka ^ 2

/-- Definitional expansion of `fccSizeNumDiag`. -/
theorem fccSizeNumDiag_def (R₀ a₀ ka kb kc : ℝ) :
    fccSizeNumDiag R₀ a₀ ka kb kc =
      let c₀ := 2 * R₀ - 3 * a₀
      let c₁ := R₀ - 2 * a₀
      let k2 := ka ^ 2 + kb ^ 2 + kc ^ 2
      c₀ ^ 3 * k2 ^ 3 - a₀ ^ 2 * (4 * c₁ - a₀) * ka ^ 2 * kb ^ 2 * kc ^ 2 -
        c₀ * a₀ * k2 * (4 * c₁ * ka ^ 4 + a₀ * kb ^ 2 * kc ^ 2) -
        c₀ * (8 * c₁ ^ 2 + a₀ * c₀) * k2 ^ 2 * ka ^ 2 := by rfl

/-- Repaired off-diagonal numerator polynomial `m_{αβ}` (`α ≠ β`) matching Eq. (1141) up to the
overall minus sign required by Eq. (1163). -/
def fccSizeNumOff (R₀ a₀ ka kb kc : ℝ) : ℝ :=
  let c₀ := 2 * R₀ - 3 * a₀
  let c₁ := R₀ - 2 * a₀
  let k2 := ka ^ 2 + kb ^ 2 + kc ^ 2;
  -(c₀ * ka * kb * (2 * c₀ * k2 - a₀ * (ka ^ 2 + kb ^ 2)) *
    (2 * c₁ * k2 + a₀ * (ka ^ 2 + kb ^ 2)))

/-- Definitional expansion of `fccSizeNumOff`. -/
theorem fccSizeNumOff_def (R₀ a₀ ka kb kc : ℝ) :
    fccSizeNumOff R₀ a₀ ka kb kc =
      let c₀ := 2 * R₀ - 3 * a₀
      let c₁ := R₀ - 2 * a₀
      let k2 := ka ^ 2 + kb ^ 2 + kc ^ 2;
      -(c₀ * ka * kb * (2 * c₀ * k2 - a₀ * (ka ^ 2 + kb ^ 2)) *
        (2 * c₁ * k2 + a₀ * (ka ^ 2 + kb ^ 2))) := by rfl

/-- Repaired numerator matrix `m_{αβ}(k)` for 3D FCC particle-size disorder. -/
noncomputable def fccSizeNum (R₀ a₀ : ℝ) (k : EuclideanSpace ℝ (Fin 3)) (α β : Fin 3) : ℝ :=
  match α, β with
  | 0, 0 => fccSizeNumDiag R₀ a₀ (k 0) (k 1) (k 2)
  | 1, 1 => fccSizeNumDiag R₀ a₀ (k 1) (k 2) (k 0)
  | 2, 2 => fccSizeNumDiag R₀ a₀ (k 2) (k 0) (k 1)
  | 0, 1 => fccSizeNumOff R₀ a₀ (k 0) (k 1) (k 2)
  | 1, 0 => fccSizeNumOff R₀ a₀ (k 1) (k 0) (k 2)
  | 1, 2 => fccSizeNumOff R₀ a₀ (k 1) (k 2) (k 0)
  | 2, 1 => fccSizeNumOff R₀ a₀ (k 2) (k 1) (k 0)
  | 2, 0 => fccSizeNumOff R₀ a₀ (k 2) (k 0) (k 1)
  | 0, 2 => fccSizeNumOff R₀ a₀ (k 0) (k 2) (k 1)

/-- Definitional expansion of `fccSizeNum`. -/
theorem fccSizeNum_def (R₀ a₀ : ℝ) (k : EuclideanSpace ℝ (Fin 3)) (α β : Fin 3) :
    fccSizeNum R₀ a₀ k α β =
      match α, β with
      | 0, 0 => fccSizeNumDiag R₀ a₀ (k 0) (k 1) (k 2)
      | 1, 1 => fccSizeNumDiag R₀ a₀ (k 1) (k 2) (k 0)
      | 2, 2 => fccSizeNumDiag R₀ a₀ (k 2) (k 0) (k 1)
      | 0, 1 => fccSizeNumOff R₀ a₀ (k 0) (k 1) (k 2)
      | 1, 0 => fccSizeNumOff R₀ a₀ (k 1) (k 0) (k 2)
      | 1, 2 => fccSizeNumOff R₀ a₀ (k 1) (k 2) (k 0)
      | 2, 1 => fccSizeNumOff R₀ a₀ (k 2) (k 1) (k 0)
      | 2, 0 => fccSizeNumOff R₀ a₀ (k 2) (k 0) (k 1)
      | 0, 2 => fccSizeNumOff R₀ a₀ (k 0) (k 2) (k 1) := by rfl

/-- Exact small-`k` limit `S_{αβ}(k)` for 3D FCC particle-size disorder under the `2 * K`
convention (reduces to `(2 c₃ R₀ / a₀³) (m_{αβ} / d)` at `K = 1/2`, Eq. 1129). -/
noncomputable def fccSizeLimit (K R₀ a₀ : ℝ) (k : EuclideanSpace ℝ (Fin 3))
    (α β : Fin 3) : ℝ :=
  (4 * K * (R₀ - a₀) * R₀ / a₀ ^ 3) * (fccSizeNum R₀ a₀ k α β / fccAsymptDet R₀ a₀ k)

/-- Definitional expansion of `fccSizeLimit`. -/
theorem fccSizeLimit_def (K R₀ a₀ : ℝ) (k : EuclideanSpace ℝ (Fin 3)) (α β : Fin 3) :
    fccSizeLimit K R₀ a₀ k α β =
      (4 * K * (R₀ - a₀) * R₀ / a₀ ^ 3) *
        (fccSizeNum R₀ a₀ k α β / fccAsymptDet R₀ a₀ k) := by rfl

/-- `fccSizeLimit` is homogeneous of degree `0` in wavevector `k`. -/
theorem fccSizeLimit_homog_zero (K R₀ a₀ : ℝ) {t : ℝ} (ht : t ≠ 0)
    (k : EuclideanSpace ℝ (Fin 3)) (α β : Fin 3) :
    fccSizeLimit K R₀ a₀ (t • k) α β = fccSizeLimit K R₀ a₀ k α β := by
  have hnum : fccSizeNum R₀ a₀ (t • k) α β = t ^ 6 * fccSizeNum R₀ a₀ k α β := by
    revert α β
    refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) <;>
      · simp only [fccSizeNum_def, fccSizeNumDiag_def, fccSizeNumOff_def, PiLp.smul_apply,
          smul_eq_mul]
        ring
  rw [fccSizeLimit_def, hnum, fccAsymptDet_homog_six, fccSizeLimit_def]
  have ht6 : t ^ 6 ≠ 0 := pow_ne_zero 6 ht
  by_cases hdet : fccAsymptDet R₀ a₀ k = 0
  · simp [hdet]
  · field_simp [ht6, hdet]

private lemma fccSize_lin_identity (R₀ a₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (α β : Fin 3) :
    (if α = β then (1 : ℝ) else 0) * fccAsymptDet R₀ a₀ v +
      ∑ ν : Fin 3, ∑ μ : Fin 3,
        fccVertexLin R₀ a₀ v α β μ * (fccAsymptMatrix R₀ a₀ v).adjugate μ ν * v ν =
      fccSizeNum R₀ a₀ v α β := by
  revert α β
  refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) <;>
    · simp only [Fin.sum_univ_three, fccAsymptDet_def, fccVertexLin_def, fccAsymptMatrix_def,
        Matrix.adjugate_fin_three_of, fccSizeNum_def, fccSizeNumDiag_def, fccSizeNumOff_def,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Fin.reduceEq, ↓reduceIte]
      ring

private lemma fccSize_term_isBigO (a₀ R₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (α β ν μ : Fin 3) :
    let V : ℝ → Fin 3 → ℝ := fun r μ ↦ fccStressVertex a₀ R₀
      ((r • v) 0 * R₀ / Real.sqrt 2) ((r • v) 1 * R₀ / Real.sqrt 2)
      ((r • v) 2 * R₀ / Real.sqrt 2) α β μ
    let src : ℝ → Fin 3 → ℝ := fun r ↦
      ![(Real.cos ((r • v) 1 * R₀ / Real.sqrt 2) + Real.cos ((r • v) 2 * R₀ / Real.sqrt 2)) *
          Real.sin ((r • v) 0 * R₀ / Real.sqrt 2),
        (Real.cos ((r • v) 2 * R₀ / Real.sqrt 2) + Real.cos ((r • v) 0 * R₀ / Real.sqrt 2)) *
          Real.sin ((r • v) 1 * R₀ / Real.sqrt 2),
        (Real.cos ((r • v) 0 * R₀ / Real.sqrt 2) + Real.cos ((r • v) 1 * R₀ / Real.sqrt 2)) *
          Real.sin ((r • v) 2 * R₀ / Real.sqrt 2)]
    (fun r : ℝ ↦ V r μ * (fccRaySymMat a₀ R₀ v r).adjugate μ ν * src r ν -
      ((R₀ ^ 6 / 16) * (fccVertexLin R₀ a₀ v α β μ *
        (fccAsymptMatrix R₀ a₀ v).adjugate μ ν * v ν)) * r ^ 6) =O[𝓝 0] (fun r ↦ r ^ 8) := by
  have hV := fccStressVertex_ray_isBigO a₀ R₀ v α β μ
  have hadj := fccSymMat_ray_adj_isBigO a₀ R₀ v μ ν
  have hS := fccSizeSource_ray_isBigO R₀ v ν
  have hVa := isBigO_mul_pow_lead hV hadj
  have hVas := isBigO_mul_pow_lead hVa hS
  refine hVas.congr_left fun r ↦ ?_
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : (R₀ / Real.sqrt 2 * fccVertexLin R₀ a₀ v α β μ) *
      (R₀ ^ 4 / 16 * (fccAsymptMatrix R₀ a₀ v).adjugate μ ν) *
      (2 * (v ν * R₀ / Real.sqrt 2)) =
      R₀ ^ 6 / 16 * (fccVertexLin R₀ a₀ v α β μ *
        (fccAsymptMatrix R₀ a₀ v).adjugate μ ν * v ν) := by
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [hsq2]; ring
  rw [hc]

/-- Small-`k` ray convergence of all 9 components of `stressGreenSize` on the 3D FCC lattice
away from zeros of `fccAsymptDet`. -/
theorem stressGreenSize_fcc_tendsto {K a₀ R₀ : ℝ} (hK : K ≠ 0) (ha₀ : a₀ ≠ 0) (hR₀ : R₀ ≠ 0)
    {v : EuclideanSpace ℝ (Fin 3)} (hdet : fccAsymptDet R₀ a₀ v ≠ 0) (α β : Fin 3) :
    Tendsto (fun r : ℝ ↦
      stressGreenSize (fccNeighbors R₀) (fccRefForce K a₀ R₀)
        (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j))
        (fun j ↦ bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j))
        (r • v) α β) (𝓝[≠] 0) (𝓝 (fccSizeLimit K R₀ a₀ v α β : ℂ)) := by
  have hd_ne : -(R₀ ^ 6 / 64) * fccAsymptDet R₀ a₀ v ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 6 hR₀) (by norm_num))) hdet
  let src : ℝ → Fin 3 → ℝ := fun r ↦
    ![(Real.cos ((r • v) 1 * R₀ / Real.sqrt 2) + Real.cos ((r • v) 2 * R₀ / Real.sqrt 2)) *
        Real.sin ((r • v) 0 * R₀ / Real.sqrt 2),
      (Real.cos ((r • v) 2 * R₀ / Real.sqrt 2) + Real.cos ((r • v) 0 * R₀ / Real.sqrt 2)) *
        Real.sin ((r • v) 1 * R₀ / Real.sqrt 2),
      (Real.cos ((r • v) 0 * R₀ / Real.sqrt 2) + Real.cos ((r • v) 1 * R₀ / Real.sqrt 2)) *
        Real.sin ((r • v) 2 * R₀ / Real.sqrt 2)]
  let V : ℝ → Fin 3 → ℝ := fun r μ ↦ fccStressVertex a₀ R₀
    ((r • v) 0 * R₀ / Real.sqrt 2) ((r • v) 1 * R₀ / Real.sqrt 2)
    ((r • v) 2 * R₀ / Real.sqrt 2) α β μ
  let D0 : ℝ → ℝ := fun r ↦ fccDirectStress
    ((r • v) 0 * R₀ / Real.sqrt 2) ((r • v) 1 * R₀ / Real.sqrt 2)
    ((r • v) 2 * R₀ / Real.sqrt 2) α β
  have hterm := fccSize_term_isBigO a₀ R₀ v α β
  have hDdet : (fun r : ℝ ↦ D0 r * fccRayDet a₀ R₀ v r -
      (-(R₀ ^ 6 / 16) * ((if α = β then 1 else 0) * fccAsymptDet R₀ a₀ v)) * r ^ 6) =O[𝓝 0]
      (fun r ↦ r ^ 8) := by
    have hm := isBigO_mul_poly (fccDirectStress_ray_isBigO R₀ v α β) (fccDet_ray_isBigO a₀ R₀ v)
      (isBigO_const0 _) (Asymptotics.isBigO_const_mul_self _ _ (𝓝 0)) (m := 8)
      (by norm_num) (by norm_num) (by norm_num)
    refine hm.congr_left fun r ↦ ?_
    split_ifs <;> ring
  have hsum :
      (fun r : ℝ ↦
        (∑ ν : Fin 3, ∑ μ : Fin 3, V r μ * (fccRaySymMat a₀ R₀ v r).adjugate μ ν * src r ν) -
        ((R₀ ^ 6 / 16) * ∑ ν : Fin 3, ∑ μ : Fin 3,
          fccVertexLin R₀ a₀ v α β μ * (fccAsymptMatrix R₀ a₀ v).adjugate μ ν * v ν) * r ^ 6) =O[
        𝓝 0] (fun r ↦ r ^ 8) := by
    simp only [Fin.sum_univ_three]
    have s0 := ((hterm 0 0).add (hterm 0 1)).add (hterm 0 2)
    have s1 := ((hterm 1 0).add (hterm 1 1)).add (hterm 1 2)
    have s2 := ((hterm 2 0).add (hterm 2 1)).add (hterm 2 2)
    exact ((s0.add s1).add s2).congr_left fun r ↦ by ring
  let num : ℝ → ℝ := fun r ↦
    (K * R₀ * (R₀ - a₀) / a₀ ^ 3) * (D0 r * fccRayDet a₀ R₀ v r -
      ∑ ν : Fin 3, ∑ μ : Fin 3, V r μ * (fccRaySymMat a₀ R₀ v r).adjugate μ ν * src r ν)
  have hnum_O : (fun r : ℝ ↦ num r -
      (-(K * R₀ * (R₀ - a₀) / a₀ ^ 3) * (R₀ ^ 6 / 16) * fccSizeNum R₀ a₀ v α β) * r ^ 6) =O[
      𝓝 0] (fun r ↦ r ^ 8) := by
    refine ((hDdet.sub hsum).const_mul_left (K * R₀ * (R₀ - a₀) / a₀ ^ 3)).congr_left
      fun r ↦ ?_
    rw [← fccSize_lin_identity R₀ a₀ v α β]
    dsimp only [num]; ring
  have hr_real := (tendsto_ratio_of_isBigO hd_ne
    (hnum_O.trans (isBigO_pow_le (by norm_num : 7 ≤ 8)))
    ((fccDet_ray_isBigO a₀ R₀ v).trans (isBigO_pow_le (by norm_num : 7 ≤ 8)))).2
  have hlim_eq :
      (-(K * R₀ * (R₀ - a₀) / a₀ ^ 3) * (R₀ ^ 6 / 16) * fccSizeNum R₀ a₀ v α β) /
        (-(R₀ ^ 6 / 64) * fccAsymptDet R₀ a₀ v) = fccSizeLimit K R₀ a₀ v α β := by
    rw [fccSizeLimit_def]; field_simp [ha₀, hR₀, hdet]; ring
  rw [hlim_eq] at hr_real
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_real).congr' ?_
  filter_upwards [fccDet_eventually_ne hR₀ hdet] with r hr_det
  rw [fccRayDet_def] at hr_det
  rw [stressGreenSize_fcc_eq hK ha₀ hR₀ (r • v) hr_det α β, fccSymMat_det]
  refine congrArg Complex.ofReal ?_
  dsimp only [num, D0, V, src]
  rw [fccRaySymMat_def, fccRayDet_def]
  exact (fun c A B d (hd : d ≠ 0) ↦ by field_simp [hd] :
    ∀ c A B d : ℝ, d ≠ 0 → c * (A * d - B) / d = c * (A - B / d)) _ _ _ _ hr_det

/-- Unconditional 3D FCC particle-size stress Green's function ray limit for `7 * a₀ / 4 < R₀`
and any `v ≠ 0`. -/
theorem stressGreenSize_fcc_tendsto_of_gt {K a₀ R₀ : ℝ} (hK : 0 < K) (ha₀ : 0 < a₀)
    (hR₀ : 7 * a₀ / 4 < R₀) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) (α β : Fin 3) :
    Tendsto (fun r : ℝ ↦
      stressGreenSize (fccNeighbors R₀) (fccRefForce K a₀ R₀)
        (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j))
        (fun j ↦ bondSizeSensitivity (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j))
        (r • v) α β) (𝓝[≠] 0) (𝓝 (fccSizeLimit K R₀ a₀ v α β : ℂ)) :=
  stressGreenSize_fcc_tendsto hK.ne' ha₀.ne' (by linarith)
    (fccAsymptDet_pos ha₀ hR₀ hv).ne' α β

/-- Exact specialization of `fccSizeLimit` at `R₀ = 2 * a₀ = 1`, `a₀ = 1/2`, `K = 1/2` matching
Eqs. (1162)–(1163). -/
theorem fccSizeLimit_at_two_a0_half (k : EuclideanSpace ℝ (Fin 3)) (α β : Fin 3) :
    let k2 := k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2
    let denom := k2 ^ 3 + (k 0 ^ 6 + k 1 ^ 6 + k 2 ^ 6 + 2 * k 0 ^ 2 * k 1 ^ 2 * k 2 ^ 2)
    fccSizeLimit (1 / 2) 1 (1 / 2) k α β =
      if α = β then
        let kb := k (α + 1); let kc := k (α + 2)
        8 * (kb ^ 2 + kc ^ 2) * (k2 ^ 2 - kb ^ 2 * kc ^ 2) / denom
      else
        let kc := k (-α - β);
        (-8) * k α * k β * (k2 ^ 2 - kc ^ 4) / denom := by
  have hdet : fccAsymptDet 1 (1 / 2) k =
      (1 / 8 : ℝ) * ((k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) ^ 3 +
        (k 0 ^ 6 + k 1 ^ 6 + k 2 ^ 6 + 2 * k 0 ^ 2 * k 1 ^ 2 * k 2 ^ 2)) := by
    rw [fccAsymptDet_def]; ring
  rw [fccSizeLimit_def, hdet]
  dsimp only
  set D := (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) ^ 3 +
    (k 0 ^ 6 + k 1 ^ 6 + k 2 ^ 6 + 2 * k 0 ^ 2 * k 1 ^ 2 * k 2 ^ 2)
  clear_value D
  revert α β
  refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) <;>
    · simp only [fccSizeNum_def, fccSizeNumDiag_def, fccSizeNumOff_def,
        Fin.reduceEq, fin3_arith, ↓reduceIte, Fin.isValue, div_eq_mul_inv, mul_inv]
      ring

/-- Unit wavevector on the sphere `k(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ)`. -/
noncomputable def sphereDir (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Definitional expansion of `sphereDir`. -/
theorem sphereDir_def (θ φ : ℝ) :
    sphereDir θ φ = !₂[Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := by rfl

/-- `sphereDir θ φ` has unit Euclidean norm and is therefore nonzero for all `(θ, φ)`. -/
theorem sphereDir_ne_zero (θ φ : ℝ) : sphereDir θ φ ≠ 0 := by
  have hsq : ‖sphereDir θ φ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, sphereDir_def]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    calc (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + Real.cos θ ^ 2
        = Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.cos θ ^ 2 := by ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.sin_sq_add_cos_sq]
  intro h
  rw [h, norm_zero] at hsq
  norm_num at hsq

/-- Repaired spherical numerator `g_{αβ}(θ, φ)` at `R₀ = 2 a₀, a₀ = 1/2`: diagonal entries match
Eqs. (1180)–(1182); off-diagonal entries repair Eqs. (1183)–(1185). -/
noncomputable def fccSphericalG (θ φ : ℝ) (α β : Fin 3) : ℝ :=
  match α, β with
  | 0, 0 =>
    8 * (Real.sin θ ^ 2 * Real.sin φ ^ 2 + Real.cos θ ^ 2) *
      (1 - Real.sin θ ^ 2 * Real.sin φ ^ 2 * Real.cos θ ^ 2)
  | 1, 1 =>
    8 * (Real.sin θ ^ 2 * Real.cos φ ^ 2 + Real.cos θ ^ 2) *
      (1 - Real.sin θ ^ 2 * Real.cos φ ^ 2 * Real.cos θ ^ 2)
  | 2, 2 => 8 * Real.sin θ ^ 2 * (1 - Real.sin θ ^ 4 * Real.sin φ ^ 2 * Real.cos φ ^ 2)
  | 0, 1 => -4 * Real.sin θ ^ 2 * Real.sin (2 * φ) * (1 - Real.cos θ ^ 4)
  | 1, 0 => -4 * Real.sin θ ^ 2 * Real.sin (2 * φ) * (1 - Real.cos θ ^ 4)
  | 1, 2 => -4 * Real.sin (2 * θ) * Real.sin φ * (1 - Real.sin θ ^ 4 * Real.cos φ ^ 4)
  | 2, 1 => -4 * Real.sin (2 * θ) * Real.sin φ * (1 - Real.sin θ ^ 4 * Real.cos φ ^ 4)
  | 2, 0 => -4 * Real.sin (2 * θ) * Real.cos φ * (1 - Real.sin θ ^ 4 * Real.sin φ ^ 4)
  | 0, 2 => -4 * Real.sin (2 * θ) * Real.cos φ * (1 - Real.sin θ ^ 4 * Real.sin φ ^ 4)

/-- Definitional expansion of `fccSphericalG`. -/
theorem fccSphericalG_def (θ φ : ℝ) (α β : Fin 3) :
    fccSphericalG θ φ α β =
      match α, β with
      | 0, 0 =>
        8 * (Real.sin θ ^ 2 * Real.sin φ ^ 2 + Real.cos θ ^ 2) *
          (1 - Real.sin θ ^ 2 * Real.sin φ ^ 2 * Real.cos θ ^ 2)
      | 1, 1 =>
        8 * (Real.sin θ ^ 2 * Real.cos φ ^ 2 + Real.cos θ ^ 2) *
          (1 - Real.sin θ ^ 2 * Real.cos φ ^ 2 * Real.cos θ ^ 2)
      | 2, 2 => 8 * Real.sin θ ^ 2 * (1 - Real.sin θ ^ 4 * Real.sin φ ^ 2 * Real.cos φ ^ 2)
      | 0, 1 => -4 * Real.sin θ ^ 2 * Real.sin (2 * φ) * (1 - Real.cos θ ^ 4)
      | 1, 0 => -4 * Real.sin θ ^ 2 * Real.sin (2 * φ) * (1 - Real.cos θ ^ 4)
      | 1, 2 => -4 * Real.sin (2 * θ) * Real.sin φ * (1 - Real.sin θ ^ 4 * Real.cos φ ^ 4)
      | 2, 1 => -4 * Real.sin (2 * θ) * Real.sin φ * (1 - Real.sin θ ^ 4 * Real.cos φ ^ 4)
      | 2, 0 => -4 * Real.sin (2 * θ) * Real.cos φ * (1 - Real.sin θ ^ 4 * Real.sin φ ^ 4)
      | 0, 2 => -4 * Real.sin (2 * θ) * Real.cos φ * (1 - Real.sin θ ^ 4 * Real.sin φ ^ 4) := by
  rfl

/-- Repaired spherical denominator `h(θ, φ)` restoring the missing `cos² θ` factor in
Eq. (1186). -/
noncomputable def fccSphericalH (θ φ : ℝ) : ℝ :=
  1 + Real.sin θ ^ 6 * (Real.sin φ ^ 6 + Real.cos φ ^ 6) + Real.cos θ ^ 6 +
    2 * Real.sin θ ^ 4 * Real.cos θ ^ 2 * Real.sin φ ^ 2 * Real.cos φ ^ 2

/-- Definitional expansion of `fccSphericalH`. -/
theorem fccSphericalH_def (θ φ : ℝ) :
    fccSphericalH θ φ =
      1 + Real.sin θ ^ 6 * (Real.sin φ ^ 6 + Real.cos φ ^ 6) + Real.cos θ ^ 6 +
        2 * Real.sin θ ^ 4 * Real.cos θ ^ 2 * Real.sin φ ^ 2 * Real.cos φ ^ 2 := by rfl

/-- Positivity of `fccSphericalH θ φ` for all `(θ, φ)`. -/
theorem fccSphericalH_pos (θ φ : ℝ) : 0 < fccSphericalH θ φ := by
  rw [fccSphericalH_def]
  have h1 : 0 ≤ Real.sin θ ^ 6 * (Real.sin φ ^ 6 + Real.cos φ ^ 6) := by positivity
  have h2 : 0 ≤ Real.cos θ ^ 6 := by positivity
  have h3 : 0 ≤ 2 * Real.sin θ ^ 4 * Real.cos θ ^ 2 * Real.sin φ ^ 2 * Real.cos φ ^ 2 := by
    positivity
  linarith

/-- Exact spherical-coordinate representation of `fccSizeLimit` at `R₀ = 2 a₀, a₀ = 1/2, K = 1/2`
(Eqs. 1171, 1180–1182, repaired Eqs. 1183–1186). -/
theorem fccSizeLimit_spherical_eq (θ φ : ℝ) (α β : Fin 3) :
    fccSizeLimit (1 / 2) 1 (1 / 2) (sphereDir θ φ) α β =
      fccSphericalG θ φ α β / fccSphericalH θ φ := by
  have hk2 : (sphereDir θ φ 0) ^ 2 + (sphereDir θ φ 1) ^ 2 + (sphereDir θ φ 2) ^ 2 = 1 := by
    rw [sphereDir_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    calc (Real.sin θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + Real.cos θ ^ 2
        = Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.cos θ ^ 2 := by ring
      _ = 1 := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.sin_sq_add_cos_sq]
  have hden :
      ((sphereDir θ φ 0) ^ 2 + (sphereDir θ φ 1) ^ 2 + (sphereDir θ φ 2) ^ 2) ^ 3 +
        ((sphereDir θ φ 0) ^ 6 + (sphereDir θ φ 1) ^ 6 + (sphereDir θ φ 2) ^ 6 +
          2 * (sphereDir θ φ 0) ^ 2 * (sphereDir θ φ 1) ^ 2 * (sphereDir θ φ 2) ^ 2) =
        fccSphericalH θ φ := by
    rw [hk2, sphereDir_def, fccSphericalH_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    ring
  rw [fccSizeLimit_at_two_a0_half, hk2] at *
  have hcs_ph : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 :=
    eq_sub_of_add_eq (Real.cos_sq_add_sin_sq φ)
  have hcs_ph4 : Real.cos φ ^ 4 = (1 - Real.sin φ ^ 2) ^ 2 := by
    calc Real.cos φ ^ 4 = (Real.cos φ ^ 2) ^ 2 := by ring
      _ = (1 - Real.sin φ ^ 2) ^ 2 := by rw [hcs_ph]
  revert α β
  refine forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_)
  all_goals
    simp only [Fin.reduceEq, ↓reduceIte, Fin.isValue, fin3_arith, fccSphericalG_def]
    rw [hden]
    congr 1
    rw [sphereDir_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Real.sin_two_mul]
    ring_nf
  rw [hcs_ph4, hcs_ph]; ring

/-- Spherical ray convergence of `stressGreenSize` at `R₀ = 2 a₀ = 1, a₀ = 1/2, K = 1/2`
(Eq. 1171). -/
theorem stressGreenSize_fcc_spherical_tendsto (θ φ : ℝ) (α β : Fin 3) :
    Tendsto (fun r : ℝ ↦
      stressGreenSize (fccNeighbors 1) (fccRefForce (1 / 2) (1 / 2) 1)
        (fun j ↦ bondStiffnessMatrix (2 * (1 / 2)) (1 / 2) 1 ((1 : ℝ)⁻¹ • fccNeighbors 1 j))
        (fun j ↦ bondSizeSensitivity (2 * (1 / 2)) (1 / 2) 1 ((1 : ℝ)⁻¹ • fccNeighbors 1 j))
        (r • sphereDir θ φ) α β) (𝓝[≠] 0)
      (𝓝 ((fccSphericalG θ φ α β / fccSphericalH θ φ : ℝ) : ℂ)) := by
  rw [← fccSizeLimit_spherical_eq θ φ α β]
  exact stressGreenSize_fcc_tendsto_of_gt (by norm_num) (by norm_num) (by norm_num)
    (sphereDir_ne_zero θ φ) α β

/-- Small-`k` Fourier-space 3D FCC stress correlation tensor
`C_{αβμν}(θ, φ) = ⟨δa²⟩ lim_{|k|→0} S_{αβ}(k) S_{μν}(-k)` (Eq. 796). -/
noncomputable def stressCorr3D (varDa K R₀ a₀ θ φ : ℝ) (α β μ ν : Fin 3) : ℝ :=
  varDa * fccSizeLimit K R₀ a₀ (sphereDir θ φ) α β *
    fccSizeLimit K R₀ a₀ (-sphereDir θ φ) μ ν

/-- Definitional expansion of `stressCorr3D`. -/
theorem stressCorr3D_def (varDa K R₀ a₀ θ φ : ℝ) (α β μ ν : Fin 3) :
    stressCorr3D varDa K R₀ a₀ θ φ α β μ ν =
      varDa * fccSizeLimit K R₀ a₀ (sphereDir θ φ) α β *
        fccSizeLimit K R₀ a₀ (-sphereDir θ φ) μ ν := by
  rfl

/-- Inversion symmetry `fccSizeLimit K R₀ a₀ (-k) α β = fccSizeLimit K R₀ a₀ k α β`. -/
theorem fccSizeLimit_neg (K R₀ a₀ : ℝ) (k : EuclideanSpace ℝ (Fin 3)) (α β : Fin 3) :
    fccSizeLimit K R₀ a₀ (-k) α β = fccSizeLimit K R₀ a₀ k α β := by
  simpa using fccSizeLimit_homog_zero K R₀ a₀ (t := -1) (by norm_num) k α β

/-- Reduction of `stressCorr3D` to `⟨δa²⟩ S_{αβ}(θ, φ) S_{μν}(θ, φ)` by inversion symmetry. -/
theorem stressCorr3D_eq_sizeLimit_mul (varDa K R₀ a₀ θ φ : ℝ) (α β μ ν : Fin 3) :
    stressCorr3D varDa K R₀ a₀ θ φ α β μ ν =
      varDa * fccSizeLimit K R₀ a₀ (sphereDir θ φ) α β *
        fccSizeLimit K R₀ a₀ (sphereDir θ φ) μ ν := by
  rw [stressCorr3D_def, fccSizeLimit_neg]

/-- Exact spherical formula `C_{αβμν}(θ, φ) = (N η² / 48) g_{αβ}(θ, φ) g_{μν}(θ, φ) / h(θ, φ)²`
at `R₀ = 2 a₀, a₀ = 1/2, K = 1/2` (Eq. 796 and Fig. 7 caption). -/
theorem stressCorr3D_at_two_a0_half (N : ℕ) (η θ φ : ℝ) (α β μ ν : Fin 3) :
    stressCorr3D ((N : ℝ) * η ^ 2 / 48) (1 / 2) 1 (1 / 2) θ φ α β μ ν =
      ((N : ℝ) * η ^ 2 / 48) *
        (fccSphericalG θ φ α β * fccSphericalG θ φ μ ν / fccSphericalH θ φ ^ 2) := by
  rw [stressCorr3D_eq_sizeLimit_mul, fccSizeLimit_spherical_eq, fccSizeLimit_spherical_eq]
  ring

/-- Errata refuting Eq. (1136) for `m_{αα}`: exhibits the exact discrepancy caused by the
inhomogeneous `a₀²` factor and the `+ c₀ (8 c₁² + a₀ c₀)` sign flip, with counterexamples at
`(1, 0, 0)` and `(0, 1, 1)`. -/
theorem errata_fcc_sizeNumDiag_eq1136 :
    let mTexDiag := fun (R₀ a₀ ka kb kc : ℝ) ↦
      let c₀ := 2 * R₀ - 3 * a₀
      let c₁ := R₀ - 2 * a₀
      let k2 := ka ^ 2 + kb ^ 2 + kc ^ 2
      c₀ ^ 3 * k2 ^ 3 - a₀ ^ 2 * (4 * c₁ - a₀) * ka ^ 2 * kb ^ 2 * kc ^ 2 -
        c₀ * a₀ * k2 * (4 * c₁ * ka ^ 4 + a₀ ^ 2 * kb ^ 2 * kc ^ 2) +
        c₀ * (8 * c₁ ^ 2 + a₀ * c₀) * k2 ^ 2 * ka ^ 2
    (∀ R₀ a₀ ka kb kc : ℝ,
      fccSizeNumDiag R₀ a₀ ka kb kc - mTexDiag R₀ a₀ ka kb kc =
        (2 * R₀ - 3 * a₀) * a₀ ^ 2 * (a₀ - 1) * (ka ^ 2 + kb ^ 2 + kc ^ 2) * kb ^ 2 * kc ^ 2 -
          2 * (2 * R₀ - 3 * a₀) * (8 * (R₀ - 2 * a₀) ^ 2 + a₀ * (2 * R₀ - 3 * a₀)) *
            (ka ^ 2 + kb ^ 2 + kc ^ 2) ^ 2 * ka ^ 2) ∧
      (fccSizeNumDiag 1 (1 / 2) 1 0 0 ≠ mTexDiag 1 (1 / 2) 1 0 0 ∧
        fccSizeNumDiag 1 (1 / 2) 0 1 1 ≠ mTexDiag 1 (1 / 2) 0 1 1) := by
  dsimp only
  refine ⟨fun R₀ a₀ ka kb kc ↦ ?_, ?_, ?_⟩
  · simp only [fccSizeNumDiag_def]; ring
  · simp only [fccSizeNumDiag_def]; norm_num
  · simp only [fccSizeNumDiag_def]; norm_num

/-- Erratum showing Eq. (1141) for `m_{αβ}` (`α ≠ β`) has the opposite sign to both
`stressGreenSize_fcc_tendsto` and Eq. (1163). -/
theorem errata_fcc_sizeNumOff_eq1141_sign :
    let mTexOff := fun (R₀ a₀ ka kb kc : ℝ) ↦
      let c₀ := 2 * R₀ - 3 * a₀
      let c₁ := R₀ - 2 * a₀
      let k2 := ka ^ 2 + kb ^ 2 + kc ^ 2
      c₀ * ka * kb * (2 * c₀ * k2 - a₀ * (ka ^ 2 + kb ^ 2)) *
        (2 * c₁ * k2 + a₀ * (ka ^ 2 + kb ^ 2))
    (∀ R₀ a₀ ka kb kc : ℝ, mTexOff R₀ a₀ ka kb kc = -fccSizeNumOff R₀ a₀ ka kb kc) ∧
      mTexOff 1 (1 / 2) 1 1 0 ≠ fccSizeNumOff 1 (1 / 2) 1 1 0 := by
  dsimp only
  refine ⟨fun R₀ a₀ ka kb kc ↦ ?_, ?_⟩
  · simp only [fccSizeNumOff_def]; ring
  · simp only [fccSizeNumOff_def]; norm_num

/-- Errata refuting Eqs. (1183)–(1186) at `(θ, φ) = (π/4, π/4)` (squared trig factors and sign
errors in `g_{xy}, g_{yz}, g_{zx}`, plus the missing `cos² θ` in `h`). -/
theorem errata_fcc_spherical_eq1183_to_1186 :
    let th := Real.pi / 4; let ph := Real.pi / 4
    let gxyTex := 2 * Real.sin th ^ 4 * Real.sin (2 * ph) ^ 2 * (1 - Real.cos th ^ 2)
    let gyzTex :=
      2 * Real.sin (2 * th) ^ 2 * Real.sin ph ^ 2 * (1 - Real.sin th ^ 2 * Real.cos ph ^ 2)
    let gzxTex :=
      2 * Real.sin (2 * th) ^ 2 * Real.cos ph ^ 2 * (1 - Real.sin th ^ 2 * Real.sin ph ^ 2)
    let hTex := 1 + Real.sin th ^ 6 * (Real.sin ph ^ 6 + Real.cos ph ^ 6) + Real.cos th ^ 6 +
      2 * Real.sin th ^ 4 * Real.sin ph ^ 2 * Real.cos ph ^ 2
    gxyTex ≠ fccSphericalG th ph 0 1 ∧ gyzTex ≠ fccSphericalG th ph 1 2 ∧
      gzxTex ≠ fccSphericalG th ph 2 0 ∧ hTex ≠ fccSphericalH th ph := by
  have hs : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hc : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hs2 : Real.sin (2 * (Real.pi / 4)) = 1 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, hsq2]; norm_num
  have h2 : (Real.sqrt 2 / 2) ^ 4 = 1 / 4 := by
    calc (Real.sqrt 2 / 2) ^ 4 = ((Real.sqrt 2 / 2) ^ 2) ^ 2 := by ring
      _ = 1 / 4 := by rw [h1]; norm_num
  have h3 : (Real.sqrt 2 / 2) ^ 6 = 1 / 8 := by
    calc (Real.sqrt 2 / 2) ^ 6 = ((Real.sqrt 2 / 2) ^ 2) ^ 3 := by ring
      _ = 1 / 8 := by rw [h1]; norm_num
  dsimp only
  simp only [fccSphericalG_def, fccSphericalH_def, hs2, hs, hc, h1, h2, h3]
  have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-! ### 5. 3D FCC Force-Pinning Stress Green's Functions and Homogeneity Degree `-1` -/

/-- Repaired force-pinning numerator polynomial `n^α_{αα}` (restoring the missing `2 k_α`
degree-5 factor and replacing `3 a₀² c₂` with `a₀² (6 R₀ - 11 a₀)` in Eq. 1085). -/
def fccForceNumSame (R₀ a₀ ka kb kc : ℝ) : ℝ :=
  let c₀ := 2 * R₀ - 3 * a₀
  let c₁ := R₀ - 2 * a₀
  let k2 := ka ^ 2 + kb ^ 2 + kc ^ 2
  2 * ka * (c₀ * k2 * (c₀ ^ 2 * k2 + 2 * a₀ * c₁ * (kb ^ 2 + kc ^ 2)) -
    a₀ ^ 2 * (6 * R₀ - 11 * a₀) * kb ^ 2 * kc ^ 2)

/-- Definitional expansion of `fccForceNumSame`. -/
theorem fccForceNumSame_def (R₀ a₀ ka kb kc : ℝ) :
    fccForceNumSame R₀ a₀ ka kb kc =
      let c₀ := 2 * R₀ - 3 * a₀
      let c₁ := R₀ - 2 * a₀
      let k2 := ka ^ 2 + kb ^ 2 + kc ^ 2
      2 * ka * (c₀ * k2 * (c₀ ^ 2 * k2 + 2 * a₀ * c₁ * (kb ^ 2 + kc ^ 2)) -
        a₀ ^ 2 * (6 * R₀ - 11 * a₀) * kb ^ 2 * kc ^ 2) := by rfl

/-- Repaired force-pinning numerator polynomial `n^α_{ββ}` (`α ≠ β`, fixing Eq. 1088's
`k_β² k_γ²` coefficient). -/
def fccForceNumOpp (R₀ a₀ ka kb kc : ℝ) : ℝ :=
  let c₀ := 2 * R₀ - 3 * a₀
  let k2 := ka ^ 2 + kb ^ 2 + kc ^ 2
  a₀ * ka * (c₀ * k2 - a₀ * kc ^ 2) * (c₀ * k2 - (8 * R₀ - 13 * a₀) * kb ^ 2)

/-- Definitional expansion of `fccForceNumOpp`. -/
theorem fccForceNumOpp_def (R₀ a₀ ka kb kc : ℝ) :
    fccForceNumOpp R₀ a₀ ka kb kc =
      let c₀ := 2 * R₀ - 3 * a₀
      let k2 := ka ^ 2 + kb ^ 2 + kc ^ 2
      a₀ * ka * (c₀ * k2 - a₀ * kc ^ 2) * (c₀ * k2 - (8 * R₀ - 13 * a₀) * kb ^ 2) := by rfl

/-- Repaired force-pinning numerator polynomial `n^α_{αβ}` (`α ≠ β`, fixing Eq. 1094). -/
def fccForceNumCross (R₀ a₀ ka kb kc : ℝ) : ℝ :=
  let c₀ := 2 * R₀ - 3 * a₀
  let c₃ := R₀ - a₀
  let k2 := ka ^ 2 + kb ^ 2 + kc ^ 2
  c₀ * kb * (2 * c₀ * c₃ * k2 ^ 2 - 3 * a₀ * c₀ * k2 * ka ^ 2 +
    a₀ ^ 2 * (2 * ka ^ 2 - 3 * kb ^ 2) * kc ^ 2)

/-- Definitional expansion of `fccForceNumCross`. -/
theorem fccForceNumCross_def (R₀ a₀ ka kb kc : ℝ) :
    fccForceNumCross R₀ a₀ ka kb kc =
      let c₀ := 2 * R₀ - 3 * a₀
      let c₃ := R₀ - a₀
      let k2 := ka ^ 2 + kb ^ 2 + kc ^ 2
      c₀ * kb * (2 * c₀ * c₃ * k2 ^ 2 - 3 * a₀ * c₀ * k2 * ka ^ 2 +
        a₀ ^ 2 * (2 * ka ^ 2 - 3 * kb ^ 2) * kc ^ 2) := by rfl

/-- Repaired force-pinning numerator polynomial `n^α_{βγ}` (`α, β, γ` distinct, fixing sign
and `(2 c₀ - a₀)` vs `(2 R₀ + c₀)` in Eq. 1100). -/
def fccForceNumMixed (R₀ a₀ ka kb kc : ℝ) : ℝ :=
  let c₀ := 2 * R₀ - 3 * a₀
  (-2) * a₀ * c₀ * ka * kb * kc * (2 * c₀ * ka ^ 2 + (4 * R₀ - 7 * a₀) * (kb ^ 2 + kc ^ 2))

/-- Definitional expansion of `fccForceNumMixed`. -/
theorem fccForceNumMixed_def (R₀ a₀ ka kb kc : ℝ) :
    fccForceNumMixed R₀ a₀ ka kb kc =
      let c₀ := 2 * R₀ - 3 * a₀
      (-2) * a₀ * c₀ * ka * kb * kc *
        (2 * c₀ * ka ^ 2 + (4 * R₀ - 7 * a₀) * (kb ^ 2 + kc ^ 2)) := by rfl

/-- Complete 27-component repaired numerator `n^μ_{αβ}(k)` for 3D FCC point-force response. -/
noncomputable def fccForceNum (R₀ a₀ : ℝ) (k : EuclideanSpace ℝ (Fin 3))
    (μ α β : Fin 3) : ℝ :=
  match μ, α, β with
  | 0, 0, 0 => fccForceNumSame R₀ a₀ (k 0) (k 1) (k 2)
  | 1, 1, 1 => fccForceNumSame R₀ a₀ (k 1) (k 2) (k 0)
  | 2, 2, 2 => fccForceNumSame R₀ a₀ (k 2) (k 0) (k 1)
  | 0, 1, 1 => fccForceNumOpp R₀ a₀ (k 0) (k 1) (k 2)
  | 0, 2, 2 => fccForceNumOpp R₀ a₀ (k 0) (k 2) (k 1)
  | 1, 0, 0 => fccForceNumOpp R₀ a₀ (k 1) (k 0) (k 2)
  | 1, 2, 2 => fccForceNumOpp R₀ a₀ (k 1) (k 2) (k 0)
  | 2, 0, 0 => fccForceNumOpp R₀ a₀ (k 2) (k 0) (k 1)
  | 2, 1, 1 => fccForceNumOpp R₀ a₀ (k 2) (k 1) (k 0)
  | 0, 0, 1 => fccForceNumCross R₀ a₀ (k 0) (k 1) (k 2)
  | 0, 0, 2 => fccForceNumCross R₀ a₀ (k 0) (k 2) (k 1)
  | 1, 1, 0 => fccForceNumCross R₀ a₀ (k 1) (k 0) (k 2)
  | 1, 1, 2 => fccForceNumCross R₀ a₀ (k 1) (k 2) (k 0)
  | 2, 2, 0 => fccForceNumCross R₀ a₀ (k 2) (k 0) (k 1)
  | 2, 2, 1 => fccForceNumCross R₀ a₀ (k 2) (k 1) (k 0)
  | 0, 1, 0 => fccForceNumCross R₀ a₀ (k 0) (k 1) (k 2)
  | 0, 2, 0 => fccForceNumCross R₀ a₀ (k 0) (k 2) (k 1)
  | 1, 0, 1 => fccForceNumCross R₀ a₀ (k 1) (k 0) (k 2)
  | 1, 2, 1 => fccForceNumCross R₀ a₀ (k 1) (k 2) (k 0)
  | 2, 0, 2 => fccForceNumCross R₀ a₀ (k 2) (k 0) (k 1)
  | 2, 1, 2 => fccForceNumCross R₀ a₀ (k 2) (k 1) (k 0)
  | 0, 1, 2 => fccForceNumMixed R₀ a₀ (k 0) (k 1) (k 2)
  | 0, 2, 1 => fccForceNumMixed R₀ a₀ (k 0) (k 2) (k 1)
  | 1, 0, 2 => fccForceNumMixed R₀ a₀ (k 1) (k 0) (k 2)
  | 1, 2, 0 => fccForceNumMixed R₀ a₀ (k 1) (k 2) (k 0)
  | 2, 0, 1 => fccForceNumMixed R₀ a₀ (k 2) (k 0) (k 1)
  | 2, 1, 0 => fccForceNumMixed R₀ a₀ (k 2) (k 1) (k 0)

/-- Definitional expansion of `fccForceNum`. -/
theorem fccForceNum_def (R₀ a₀ : ℝ) (k : EuclideanSpace ℝ (Fin 3)) (μ α β : Fin 3) :
    fccForceNum R₀ a₀ k μ α β =
      match μ, α, β with
      | 0, 0, 0 => fccForceNumSame R₀ a₀ (k 0) (k 1) (k 2)
      | 1, 1, 1 => fccForceNumSame R₀ a₀ (k 1) (k 2) (k 0)
      | 2, 2, 2 => fccForceNumSame R₀ a₀ (k 2) (k 0) (k 1)
      | 0, 1, 1 => fccForceNumOpp R₀ a₀ (k 0) (k 1) (k 2)
      | 0, 2, 2 => fccForceNumOpp R₀ a₀ (k 0) (k 2) (k 1)
      | 1, 0, 0 => fccForceNumOpp R₀ a₀ (k 1) (k 0) (k 2)
      | 1, 2, 2 => fccForceNumOpp R₀ a₀ (k 1) (k 2) (k 0)
      | 2, 0, 0 => fccForceNumOpp R₀ a₀ (k 2) (k 0) (k 1)
      | 2, 1, 1 => fccForceNumOpp R₀ a₀ (k 2) (k 1) (k 0)
      | 0, 0, 1 => fccForceNumCross R₀ a₀ (k 0) (k 1) (k 2)
      | 0, 0, 2 => fccForceNumCross R₀ a₀ (k 0) (k 2) (k 1)
      | 1, 1, 0 => fccForceNumCross R₀ a₀ (k 1) (k 0) (k 2)
      | 1, 1, 2 => fccForceNumCross R₀ a₀ (k 1) (k 2) (k 0)
      | 2, 2, 0 => fccForceNumCross R₀ a₀ (k 2) (k 0) (k 1)
      | 2, 2, 1 => fccForceNumCross R₀ a₀ (k 2) (k 1) (k 0)
      | 0, 1, 0 => fccForceNumCross R₀ a₀ (k 0) (k 1) (k 2)
      | 0, 2, 0 => fccForceNumCross R₀ a₀ (k 0) (k 2) (k 1)
      | 1, 0, 1 => fccForceNumCross R₀ a₀ (k 1) (k 0) (k 2)
      | 1, 2, 1 => fccForceNumCross R₀ a₀ (k 1) (k 2) (k 0)
      | 2, 0, 2 => fccForceNumCross R₀ a₀ (k 2) (k 0) (k 1)
      | 2, 1, 2 => fccForceNumCross R₀ a₀ (k 2) (k 1) (k 0)
      | 0, 1, 2 => fccForceNumMixed R₀ a₀ (k 0) (k 1) (k 2)
      | 0, 2, 1 => fccForceNumMixed R₀ a₀ (k 0) (k 2) (k 1)
      | 1, 0, 2 => fccForceNumMixed R₀ a₀ (k 1) (k 0) (k 2)
      | 1, 2, 0 => fccForceNumMixed R₀ a₀ (k 1) (k 2) (k 0)
      | 2, 0, 1 => fccForceNumMixed R₀ a₀ (k 2) (k 0) (k 1)
      | 2, 1, 0 => fccForceNumMixed R₀ a₀ (k 2) (k 1) (k 0) := by rfl

/-- Exact small-`k` asymptotic limit `r * 𝒮^μ_{αβ}(r v) → -2 i n^μ_{αβ}(v) / d(v)` for 3D
FCC point-force stress response (`(i √2 R₀) (n(k_dim) / d(k_dim))` scaled to physical `k`). -/
noncomputable def fccForceLimit (R₀ a₀ : ℝ) (k : EuclideanSpace ℝ (Fin 3))
    (μ α β : Fin 3) : ℂ :=
  -2 * Complex.I * ((fccForceNum R₀ a₀ k μ α β / fccAsymptDet R₀ a₀ k : ℝ) : ℂ)

/-- Definitional expansion of `fccForceLimit`. -/
theorem fccForceLimit_def (R₀ a₀ : ℝ) (k : EuclideanSpace ℝ (Fin 3)) (μ α β : Fin 3) :
    fccForceLimit R₀ a₀ k μ α β =
      -2 * Complex.I * ((fccForceNum R₀ a₀ k μ α β / fccAsymptDet R₀ a₀ k : ℝ) : ℂ) := by
  rfl

private lemma fccForce_lin_identity (R₀ a₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3))
    (μ α β : Fin 3) :
    ∑ ν : Fin 3, fccVertexLin R₀ a₀ v α β ν * (fccAsymptMatrix R₀ a₀ v).adjugate ν μ =
      -fccForceNum R₀ a₀ v μ α β := by
  revert μ α β
  refine forall_fin3
    (forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_))
    (forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_))
    (forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_)) <;>
    · simp only [Fin.sum_univ_three, fccVertexLin_def, fccAsymptMatrix_def,
        Matrix.adjugate_fin_three_of, fccForceNum_def, fccForceNumSame_def, fccForceNumOpp_def,
        fccForceNumCross_def, fccForceNumMixed_def, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Fin.reduceEq, ↓reduceIte]
      ring

/-- Small-`k` ray convergence of `r * 𝒮^μ_{αβ}(r v)` across all 27 components on the 3D FCC
lattice away from zeros of `fccAsymptDet`. -/
theorem stressGreenForce_fcc_tendsto {K a₀ R₀ : ℝ} (hK : K ≠ 0) (ha₀ : a₀ ≠ 0) (hR₀ : R₀ ≠ 0)
    {v : EuclideanSpace ℝ (Fin 3)} (hdet : fccAsymptDet R₀ a₀ v ≠ 0) (μ α β : Fin 3) :
    Tendsto (fun r : ℝ ↦
      (r : ℂ) * stressGreenForce (fccNeighbors R₀) (fccRefForce K a₀ R₀)
        (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j))
        (r • v) μ α β) (𝓝[≠] 0) (𝓝 (fccForceLimit R₀ a₀ v μ α β)) := by
  have hd_ne : -(R₀ ^ 6 / 64) * fccAsymptDet R₀ a₀ v ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 6 hR₀) (by norm_num))) hdet
  let V : ℝ → Fin 3 → ℝ := fun r ν ↦ fccStressVertex a₀ R₀
    ((r • v) 0 * R₀ / Real.sqrt 2) ((r • v) 1 * R₀ / Real.sqrt 2)
    ((r • v) 2 * R₀ / Real.sqrt 2) α β ν
  have hterm : ∀ ν : Fin 3,
      (fun r : ℝ ↦ V r ν * (fccRaySymMat a₀ R₀ v r).adjugate ν μ -
        ((R₀ ^ 5 / (16 * Real.sqrt 2)) *
          (fccVertexLin R₀ a₀ v α β ν * (fccAsymptMatrix R₀ a₀ v).adjugate ν μ)) * r ^ 5) =O[
        𝓝 0] (fun r ↦ r ^ 7) := fun ν ↦
    (isBigO_mul_pow_lead (fccStressVertex_ray_isBigO a₀ R₀ v α β ν)
      (fccSymMat_ray_adj_isBigO a₀ R₀ v ν μ)).congr_left fun r ↦ by ring
  let num : ℝ → ℝ := fun r ↦
    r * (R₀ / Real.sqrt 2 * ∑ ν : Fin 3, V r ν * (fccRaySymMat a₀ R₀ v r).adjugate ν μ)
  have hnum_O : (fun r : ℝ ↦ num r -
      (-(R₀ ^ 6 / 32) * fccForceNum R₀ a₀ v μ α β) * r ^ 6) =O[𝓝 0] (fun r ↦ r ^ 8) := by
    have hsum := ((hterm 0).add (hterm 1)).add (hterm 2)
    have hmul : (fun r : ℝ ↦ (R₀ / Real.sqrt 2 *
        ((V r 0 * (fccRaySymMat a₀ R₀ v r).adjugate 0 μ -
            ((R₀ ^ 5 / (16 * Real.sqrt 2)) *
              (fccVertexLin R₀ a₀ v α β 0 * (fccAsymptMatrix R₀ a₀ v).adjugate 0 μ)) * r ^ 5) +
          (V r 1 * (fccRaySymMat a₀ R₀ v r).adjugate 1 μ -
            ((R₀ ^ 5 / (16 * Real.sqrt 2)) *
              (fccVertexLin R₀ a₀ v α β 1 * (fccAsymptMatrix R₀ a₀ v).adjugate 1 μ)) * r ^ 5) +
          (V r 2 * (fccRaySymMat a₀ R₀ v r).adjugate 2 μ -
            ((R₀ ^ 5 / (16 * Real.sqrt 2)) *
              (fccVertexLin R₀ a₀ v α β 2 * (fccAsymptMatrix R₀ a₀ v).adjugate 2 μ)) * r ^ 5))) *
        (1 * r)) =O[𝓝 0] (fun r ↦ r ^ 8) :=
      ((hsum.const_mul_left (R₀ / Real.sqrt 2)).mul
        (isBigO_const_mul_id 1)).congr_right fun r ↦ by ring
    refine hmul.congr_left fun r ↦ ?_
    have hid : ∑ ν : Fin 3, fccVertexLin R₀ a₀ v α β ν * (fccAsymptMatrix R₀ a₀ v).adjugate ν μ =
        -fccForceNum R₀ a₀ v μ α β := fccForce_lin_identity R₀ a₀ v μ α β
    dsimp only [num]
    simp only [Fin.sum_univ_three] at hid ⊢
    rw [← neg_neg (fccForceNum R₀ a₀ v μ α β), ← hid]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    ring_nf; rw [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]; ring
  have hr_real := (tendsto_ratio_of_isBigO hd_ne
    (hnum_O.trans (isBigO_pow_le (by norm_num : 7 ≤ 8)))
    ((fccDet_ray_isBigO a₀ R₀ v).trans (isBigO_pow_le (by norm_num : 7 ≤ 8)))).2
  have hlim_eq :
      (-(R₀ ^ 6 / 32) * fccForceNum R₀ a₀ v μ α β) / (-(R₀ ^ 6 / 64) * fccAsymptDet R₀ a₀ v) =
        2 * (fccForceNum R₀ a₀ v μ α β / fccAsymptDet R₀ a₀ v) := by
    field_simp [hR₀, hdet]; ring
  rw [hlim_eq] at hr_real
  have hlim_c : Tendsto (fun r : ℝ ↦ -Complex.I * ((num r / fccRayDet a₀ R₀ v r : ℝ) : ℂ))
      (𝓝[≠] 0) (𝓝 (fccForceLimit R₀ a₀ v μ α β)) := by
    rw [fccForceLimit_def,
      show (-2 * Complex.I * ((fccForceNum R₀ a₀ v μ α β / fccAsymptDet R₀ a₀ v : ℝ) : ℂ)) =
        -Complex.I * ((2 * (fccForceNum R₀ a₀ v μ α β / fccAsymptDet R₀ a₀ v) : ℝ) : ℂ) by
        push_cast; ring]
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_real).const_mul (-Complex.I)
  refine hlim_c.congr' ?_
  filter_upwards [fccDet_eventually_ne hR₀ hdet] with r hr_det
  rw [fccRayDet_def] at hr_det
  rw [stressGreenForce_fcc_eq hK ha₀ hR₀ (r • v) hr_det μ α β, fccSymMat_det]
  simp only [num, V, fccRaySymMat_def, fccRayDet_def]; push_cast; ring

/-- Unconditional 3D FCC point-force stress Green's function ray limit for `7 * a₀ / 4 < R₀`
and `v ≠ 0`. -/
theorem stressGreenForce_fcc_tendsto_of_gt {K a₀ R₀ : ℝ} (hK : 0 < K) (ha₀ : 0 < a₀)
    (hR₀ : 7 * a₀ / 4 < R₀) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) (μ α β : Fin 3) :
    Tendsto (fun r : ℝ ↦
      (r : ℂ) * stressGreenForce (fccNeighbors R₀) (fccRefForce K a₀ R₀)
        (fun j ↦ bondStiffnessMatrix (2 * K) a₀ R₀ (R₀⁻¹ • fccNeighbors R₀ j))
        (r • v) μ α β) (𝓝[≠] 0) (𝓝 (fccForceLimit R₀ a₀ v μ α β)) :=
  stressGreenForce_fcc_tendsto hK.ne' ha₀.ne' (by linarith)
    (fccAsymptDet_pos ha₀ hR₀ hv).ne' μ α β

/-- Every component of `fccForceNum` is homogeneous of degree `5` in `k`. -/
theorem fccForceNum_homog_five (R₀ a₀ t : ℝ) (k : EuclideanSpace ℝ (Fin 3))
    (μ α β : Fin 3) :
    fccForceNum R₀ a₀ (t • k) μ α β = t ^ 5 * fccForceNum R₀ a₀ k μ α β := by
  revert μ α β
  refine forall_fin3
    (forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_))
    (forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_))
    (forall_fin3 (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_) (forall_fin3 ?_ ?_ ?_)) <;>
    · simp only [fccForceNum_def, fccForceNumSame_def, fccForceNumOpp_def,
        fccForceNumCross_def, fccForceNumMixed_def, PiLp.smul_apply, smul_eq_mul]
      ring

/-- Every component of the 3D FCC force-pinning asymptotic limit `fccForceLimit` is
homogeneous of degree `-1` in `k` (so all components scale as `1 / r²` in 3D real space,
resolving line 863's `1 / r` artifact caused by the missing `k_α` in Eq. 1085). -/
theorem fccForceLimit_homog_neg_one (R₀ a₀ : ℝ) {t : ℝ} (ht : t ≠ 0)
    (k : EuclideanSpace ℝ (Fin 3)) (μ α β : Fin 3) :
    fccForceLimit R₀ a₀ (t • k) μ α β = (t⁻¹ : ℂ) * fccForceLimit R₀ a₀ k μ α β := by
  rw [fccForceLimit_def, fccForceNum_homog_five, fccAsymptDet_homog_six, fccForceLimit_def]
  have hr : t ^ 5 * fccForceNum R₀ a₀ k μ α β / (t ^ 6 * fccAsymptDet R₀ a₀ k) =
      t⁻¹ * (fccForceNum R₀ a₀ k μ α β / fccAsymptDet R₀ a₀ k) := by
    by_cases hdet : fccAsymptDet R₀ a₀ k = 0
    · simp [hdet]
    · field_simp [ht, hdet]
  rw [hr]; push_cast; ring

/-- Errata refuting the four Appendix A 3D force-pinning numerators `n^α_{μν}`
(Eqs. 1085, 1088, 1094, 1100) at `R₀ = 1, a₀ = 1/2, k = (1, 1, 1)` and showing Eq. (1085) is
even in `k` (degree `4`) rather than odd (degree `5`). -/
theorem errata_fcc_forceNum_eq1085_to_1100 :
    let nTexSame := fun (R₀ a₀ ka kb kc : ℝ) ↦
      let c₀ := 2 * R₀ - 3 * a₀; let c₁ := R₀ - 2 * a₀; let c₂ := 2 * R₀ - a₀
      let k2 := ka ^ 2 + kb ^ 2 + kc ^ 2
      c₀ * k2 * (c₀ ^ 2 * k2 + 2 * a₀ * c₁ * (k2 - ka ^ 2)) - 3 * a₀ ^ 2 * c₂ * kb ^ 2 * kc ^ 2
    let nTexOpp := fun (R₀ a₀ ka kb kc : ℝ) ↦
      let c₀ := 2 * R₀ - 3 * a₀; let c₁ := R₀ - 2 * a₀
      let c₂ := 2 * R₀ - a₀; let c₃ := R₀ - a₀
      let k2 := ka ^ 2 + kb ^ 2 + kc ^ 2
      a₀ * ka * (2 * c₀ * c₁ * k2 ^ 2 + 3 * a₀ * (8 * c₃ - a₀) * kb ^ 2 * (ka ^ 2 + kb ^ 2) +
        a₀ * c₀ * k2 * ka ^ 2 - (16 * c₃ ^ 2 + a₀ * (2 * c₂ + a₀)) * k2 * kb ^ 2)
    let nTexCross := fun (R₀ a₀ ka kb kc : ℝ) ↦
      let c₀ := 2 * R₀ - 3 * a₀; let c₃ := R₀ - a₀
      let k2 := ka ^ 2 + kb ^ 2 + kc ^ 2
      c₀ * kb * (2 * c₀ * c₃ * k2 ^ 2 - 12 * R₀ * a₀ * k2 * ka ^ 2 -
        3 * a₀ ^ 2 * ((4 * ka ^ 2 - kb ^ 2) * (ka ^ 2 + kb ^ 2) - k2 * (ka ^ 2 - kb ^ 2)))
    let nTexMixed := fun (R₀ a₀ ka kb kc : ℝ) ↦
      let c₀ := 2 * R₀ - 3 * a₀
      2 * a₀ * c₀ * ka * kb * kc * (2 * c₀ * ka ^ 2 + (2 * R₀ + c₀) * (kb ^ 2 + kc ^ 2))
    (∀ R₀ a₀ ka kb kc : ℝ, nTexSame R₀ a₀ (-ka) (-kb) (-kc) = nTexSame R₀ a₀ ka kb kc) ∧
      (∀ R₀ a₀ ka kb kc : ℝ,
        fccForceNumOpp R₀ a₀ ka kb kc - nTexOpp R₀ a₀ ka kb kc =
          8 * a₀ ^ 2 * (4 * R₀ - 5 * a₀) * ka * kb ^ 2 * kc ^ 2) ∧
      nTexSame 1 (1 / 2) 1 1 1 ≠ fccForceNumSame 1 (1 / 2) 1 1 1 ∧
      nTexOpp 1 (1 / 2) 1 1 1 ≠ fccForceNumOpp 1 (1 / 2) 1 1 1 ∧
      nTexCross 1 (1 / 2) 1 1 1 ≠ fccForceNumCross 1 (1 / 2) 1 1 1 ∧
      nTexMixed 1 (1 / 2) 1 1 1 ≠ fccForceNumMixed 1 (1 / 2) 1 1 1 := by
  dsimp only
  refine ⟨fun R₀ a₀ ka kb kc ↦ by ring, fun R₀ a₀ ka kb kc ↦ ?_, ?_, ?_, ?_, ?_⟩
  · simp only [fccForceNumOpp_def]; ring
  · simp only [fccForceNumSame_def]; norm_num
  · simp only [fccForceNumOpp_def]; norm_num
  · simp only [fccForceNumCross_def]; norm_num
  · simp only [fccForceNumMixed_def]; norm_num

end Papers.arxiv_2312_09555

end
