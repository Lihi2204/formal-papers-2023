module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhengyu Li, Curtis Bright, Vijay Ganesh, "A
   SAT Solver and Computer Algebra Attack on the Minimum Kochen-Specker Problem",
   arXiv:2306.13319 (v1), https://arxiv.org/abs/2306.13319, DOI:
   https://doi.org/10.24963/ijcai.2024/210. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.KochenSpecker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2306_13319.Defs

import Mathlib.LinearAlgebra.CrossProduct

/-!
# The Conway–Kochen 31-Vector Kochen–Specker System

Formalizes the 31-vector three-dimensional Kochen–Specker system discovered by John Conway and
Simon Kochen (circa 1990), depicted on the cube `[-2, 2]^3` in Figure 2 (`ks31.pdf`) and cited
in Section 2 (lines 244–253), Section 3 (line 346), Table 1, and Table 2 of
`arxiv-new.tex` (`arXiv:2306.13319v1`), establishing the
3-dimensional Kochen–Specker theorem over both `ℝ` and `ℂ` (`[RCLike 𝕜]`).

## Main declarations

- `ck31Raw`: the `31` primitive integer vectors in `{0, ±1, ±2}³`
- `ck31Cube`: cube-scaled representatives lying on the boundary of `[-2, 2]³`
- `ck31Vec`: unit-normalized vectors in `EuclideanSpace 𝕜 (Fin 3)`
- `conwayKochenVectors`: the `Finset` of `31` unit vectors in `EuclideanSpace 𝕜 (Fin 3)`
- `ck31Vec_norm_one`, `ck31Vec_linearIndependent`, `conwayKochenVectors_card`,
  `isVectorSystem_conwayKochenVectors`
- `not_is010Colorable_orthogonalityGraphVec_ck31Vec`,
  `not_is010ColorableVectorSystem_conwayKochenVectors`
- `isKSVectorSystem_conwayKochenVectors`, `exists_ksVectorSystem_card_31`,
  `kochen_specker_theorem_3d`, `exists_ksGraph_fin_31`, `exists_ksGraph_3d`

## Source correspondence

- `arxiv-new.tex:244-253` & Figure 2 (`ks31.pdf`): `ck31Raw`, `ck31Cube`, `ck31Vec`,
  `conwayKochenVectors`, `kochen_specker_theorem_3d`.
- `arxiv-new.tex:346`, Table 1 & Table 2: `isKSVectorSystem_conwayKochenVectors`,
  `exists_ksVectorSystem_card_31`, `exists_ksGraph_fin_31`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_13319

open SimpleGraph InnerProductSpace

/-! ### 1. The 31 Integer Representatives, Cube Scaling, and Unit Vectors -/

section Vectors

/-- The `31` integer-coordinate vectors of the Conway–Kochen Kochen–Specker system in `ℤ³`,
listed in lexicographical order of primitive ray representatives from `{0, ±1, ±2}³`. -/
def ck31Raw : Fin 31 → Fin 3 → ℤ :=
  ![ ![2, 0, 1], ![2, 0, -1], ![2, -1, 1], ![2, -1, 0], ![2, -1, -1],
     ![1, 2, 1], ![1, 2, 0], ![1, 2, -1], ![1, 1, 2], ![1, 1, 1],
     ![1, 1, 0], ![1, 1, -1], ![1, 1, -2], ![1, 0, 2], ![1, 0, 1],
     ![1, 0, 0], ![1, 0, -1], ![1, 0, -2], ![1, -1, 2], ![1, -1, 1],
     ![1, -1, 0], ![1, -1, -1], ![1, -1, -2], ![0, 2, 1], ![0, 2, -1],
     ![0, 1, 2], ![0, 1, 1], ![0, 1, 0], ![0, 1, -1], ![0, 1, -2],
     ![0, 0, 1] ]

/-- Definitional expansion of `ck31Raw`. -/
theorem ck31Raw_def :
    ck31Raw =
      ![ ![2, 0, 1], ![2, 0, -1], ![2, -1, 1], ![2, -1, 0], ![2, -1, -1],
         ![1, 2, 1], ![1, 2, 0], ![1, 2, -1], ![1, 1, 2], ![1, 1, 1],
         ![1, 1, 0], ![1, 1, -1], ![1, 1, -2], ![1, 0, 2], ![1, 0, 1],
         ![1, 0, 0], ![1, 0, -1], ![1, 0, -2], ![1, -1, 2], ![1, -1, 1],
         ![1, -1, 0], ![1, -1, -1], ![1, -1, -2], ![0, 2, 1], ![0, 2, -1],
         ![0, 1, 2], ![0, 1, 1], ![0, 1, 0], ![0, 1, -1], ![0, 1, -2],
         ![0, 0, 1] ] := by
  rfl

private def rawMaxAbs (i : Fin 31) : ℤ :=
  max (max |ck31Raw i 0| |ck31Raw i 1|) |ck31Raw i 2|

private lemma rawMaxAbs_eq_one_or_two : ∀ i : Fin 31, rawMaxAbs i = 1 ∨ rawMaxAbs i = 2 := by
  decide

/-- The `31` Conway–Kochen vectors scaled to lie on the boundary of the cube `[-2, 2]³`
(as shown in Figure 2, `ks31.pdf`). -/
noncomputable def ck31Cube (i : Fin 31) : EuclideanSpace ℝ (Fin 3) :=
  (2 / max (max |(ck31Raw i 0 : ℝ)| |(ck31Raw i 1 : ℝ)|) |(ck31Raw i 2 : ℝ)|) •
    WithLp.toLp 2 (fun j ↦ (ck31Raw i j : ℝ))

/-- Definitional expansion of `ck31Cube`. -/
theorem ck31Cube_def :
    ck31Cube = fun i : Fin 31 ↦
      (2 / max (max |(ck31Raw i 0 : ℝ)| |(ck31Raw i 1 : ℝ)|) |(ck31Raw i 2 : ℝ)|) •
        WithLp.toLp 2 (fun j ↦ (ck31Raw i j : ℝ)) := by
  rfl

private lemma ck31Cube_max_eq (i : Fin 31) :
    max (max |(ck31Raw i 0 : ℝ)| |(ck31Raw i 1 : ℝ)|) |(ck31Raw i 2 : ℝ)| =
      (rawMaxAbs i : ℝ) := by
  simp only [rawMaxAbs, Int.cast_max, Int.cast_abs]

private lemma rawMaxAbs_pos_real (i : Fin 31) : (0 : ℝ) < (rawMaxAbs i : ℝ) := by
  rcases rawMaxAbs_eq_one_or_two i with h | h <;> simp [h]

/-- Every coordinate of `ck31Cube i` lies in `[-2, 2]`. -/
theorem ck31Cube_abs_le_two (i : Fin 31) (j : Fin 3) : |ck31Cube i j| ≤ 2 := by
  rw [ck31Cube, PiLp.smul_apply, smul_eq_mul, ck31Cube_max_eq]
  change |(2 / (rawMaxAbs i : ℝ)) * (ck31Raw i j : ℝ)| ≤ 2
  have hpos : (0 : ℝ) < (rawMaxAbs i : ℝ) := rawMaxAbs_pos_real i
  have hle_int : |ck31Raw i j| ≤ rawMaxAbs i := by
    fin_cases j
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _
  have hle : |(ck31Raw i j : ℝ)| ≤ (rawMaxAbs i : ℝ) := by
    rw [← Int.cast_abs]
    exact Int.cast_le.mpr hle_int
  rw [abs_mul, abs_of_pos (div_pos zero_lt_two hpos)]
  calc
    (2 / (rawMaxAbs i : ℝ)) * |(ck31Raw i j : ℝ)|
        ≤ (2 / (rawMaxAbs i : ℝ)) * (rawMaxAbs i : ℝ) := by gcongr
    _ = 2 := div_mul_cancel₀ 2 hpos.ne'

/-- Every `ck31Cube i` lies on the boundary of `[-2, 2]³`, having at least one coordinate with
absolute value `2`. -/
theorem ck31Cube_on_boundary (i : Fin 31) : ∃ j : Fin 3, |ck31Cube i j| = 2 := by
  have hmax : ∃ j : Fin 3, |ck31Raw i j| = rawMaxAbs i := by
    dsimp only [rawMaxAbs]
    rcases le_total |ck31Raw i 0| |ck31Raw i 1| with h01 | h01
    · rw [max_eq_right h01]
      rcases le_total |ck31Raw i 1| |ck31Raw i 2| with h12 | h12
      · rw [max_eq_right h12]; exact ⟨2, rfl⟩
      · rw [max_eq_left h12]; exact ⟨1, rfl⟩
    · rw [max_eq_left h01]
      rcases le_total |ck31Raw i 0| |ck31Raw i 2| with h02 | h02
      · rw [max_eq_right h02]; exact ⟨2, rfl⟩
      · rw [max_eq_left h02]; exact ⟨0, rfl⟩
  obtain ⟨j, hj⟩ := hmax
  refine ⟨j, ?_⟩
  have hpos : (0 : ℝ) < (rawMaxAbs i : ℝ) := rawMaxAbs_pos_real i
  rw [ck31Cube, PiLp.smul_apply, smul_eq_mul, ck31Cube_max_eq]
  change |(2 / (rawMaxAbs i : ℝ)) * (ck31Raw i j : ℝ)| = 2
  rw [abs_mul, abs_of_pos (div_pos zero_lt_two hpos), ← Int.cast_abs, hj]
  exact div_mul_cancel₀ 2 hpos.ne'

/-- Unnormalized embedding of `ck31Raw i` into `EuclideanSpace 𝕜 (Fin 3)`. -/
noncomputable def ck31VecRaw (𝕜 : Type*) [RCLike 𝕜] (i : Fin 31) :
    EuclideanSpace 𝕜 (Fin 3) :=
  WithLp.toLp 2 (fun j ↦ (ck31Raw i j : 𝕜))

/-- Definitional expansion of `ck31VecRaw`. -/
theorem ck31VecRaw_def (𝕜 : Type*) [RCLike 𝕜] (i : Fin 31) :
    ck31VecRaw 𝕜 i = WithLp.toLp 2 (fun j ↦ (ck31Raw i j : 𝕜)) := by
  rfl

/-- Unit-normalized `31` Conway–Kochen vectors in `EuclideanSpace 𝕜 (Fin 3)`. -/
noncomputable def ck31Vec (𝕜 : Type*) [RCLike 𝕜] (i : Fin 31) :
    EuclideanSpace 𝕜 (Fin 3) :=
  ((‖ck31VecRaw 𝕜 i‖⁻¹ : ℝ) : 𝕜) • ck31VecRaw 𝕜 i

/-- Definitional expansion of `ck31Vec`. -/
theorem ck31Vec_def (𝕜 : Type*) [RCLike 𝕜] :
    ck31Vec 𝕜 = fun i ↦ ((‖ck31VecRaw 𝕜 i‖⁻¹ : ℝ) : 𝕜) • ck31VecRaw 𝕜 i := by
  rfl

/-- The finite set of `31` unit vectors of the Conway–Kochen system in `EuclideanSpace 𝕜 (Fin 3)`.
-/
noncomputable def conwayKochenVectors (𝕜 : Type*) [RCLike 𝕜] :
    Finset (EuclideanSpace 𝕜 (Fin 3)) := by
  classical
  exact Finset.univ.image (ck31Vec 𝕜)

/-- Membership characterization for `conwayKochenVectors`. -/
@[simp]
theorem mem_conwayKochenVectors_iff (𝕜 : Type*) [RCLike 𝕜]
    {v : EuclideanSpace 𝕜 (Fin 3)} :
    v ∈ conwayKochenVectors 𝕜 ↔ ∃ i : Fin 31, ck31Vec 𝕜 i = v := by
  classical
  simp [conwayKochenVectors]

private def rawNormSq (i : Fin 31) : ℤ :=
  let v := ck31Raw i
  v 0 * v 0 + v 1 * v 1 + v 2 * v 2

private lemma rawNormSq_pos : ∀ i : Fin 31, 0 < rawNormSq i := by decide

private def rawDot (i j : Fin 31) : ℤ :=
  let u := ck31Raw i
  let v := ck31Raw j
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private def rawCrossNz (i j : Fin 31) : Bool :=
  let u := ck31Raw i
  let v := ck31Raw j
  u 1 * v 2 != u 2 * v 1 || u 2 * v 0 != u 0 * v 2 || u 0 * v 1 != u 1 * v 0

private def rawCrossRowOk (i : Fin 31) : Bool :=
  (List.finRange 31).all fun j ↦ i == j || rawCrossNz i j

private lemma rawCrossRowOk_all : ∀ i : Fin 31, rawCrossRowOk i = true := by decide

private lemma ck31VecRaw_ne_zero (𝕜 : Type*) [RCLike 𝕜] (i : Fin 31) :
    ck31VecRaw 𝕜 i ≠ 0 := by
  intro h0
  have hsq : ∑ j : Fin 3, (ck31Raw i j : 𝕜) * (ck31Raw i j : 𝕜) = 0 := by
    have hc : ∀ j : Fin 3, (ck31Raw i j : 𝕜) = 0 := fun j ↦ by
      simpa [ck31VecRaw] using congrFun (congrArg WithLp.ofLp h0) j
    simp [hc]
  have hcast : ((rawNormSq i : ℤ) : 𝕜) = 0 := by
    simpa [rawNormSq, Fin.sum_univ_three] using hsq
  exact (rawNormSq_pos i).ne' (Int.cast_eq_zero.mp hcast)

/-- Over `ℝ`, each `ck31Cube i` is the positive norm-rescaling of `ck31Vec ℝ i`. -/
theorem ck31Cube_eq_smul_ck31Vec (i : Fin 31) :
    ck31Cube i = ‖ck31Cube i‖ • ck31Vec ℝ i := by
  have hpos : (0 : ℝ) < (rawMaxAbs i : ℝ) := rawMaxAbs_pos_real i
  have hc_pos : 0 < 2 / (rawMaxAbs i : ℝ) := div_pos zero_lt_two hpos
  have hnz : ‖ck31VecRaw ℝ i‖ ≠ 0 := norm_ne_zero_iff.mpr (ck31VecRaw_ne_zero ℝ i)
  rw [ck31Cube, ck31Cube_max_eq]
  change (2 / (rawMaxAbs i : ℝ)) • ck31VecRaw ℝ i =
    ‖(2 / (rawMaxAbs i : ℝ)) • ck31VecRaw ℝ i‖ •
      ((‖ck31VecRaw ℝ i‖⁻¹ : ℝ) • ck31VecRaw ℝ i)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, smul_smul, mul_assoc,
    mul_inv_cancel₀ hnz, mul_one]

/-- Every `ck31Vec 𝕜 i` has unit norm. -/
theorem ck31Vec_norm_one (𝕜 : Type*) [RCLike 𝕜] (i : Fin 31) :
    ‖ck31Vec 𝕜 i‖ = 1 := by
  have hpos : 0 < ‖ck31VecRaw 𝕜 i‖ := norm_pos_iff.mpr (ck31VecRaw_ne_zero 𝕜 i)
  rw [ck31Vec, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

private lemma ck31Vec_scale_ne_zero (𝕜 : Type*) [RCLike 𝕜] (i : Fin 31) :
    ((‖ck31VecRaw 𝕜 i‖⁻¹ : ℝ) : 𝕜) ≠ 0 := by
  intro h
  have h0 : ‖ck31VecRaw 𝕜 i‖⁻¹ = 0 := RCLike.ofReal_eq_zero.mp h
  exact inv_ne_zero (norm_ne_zero_iff.mpr (ck31VecRaw_ne_zero 𝕜 i)) h0

private lemma linearIndependent_pair_smul_local {𝕜 : Type*} [Field 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] {u v : E} {c₁ c₂ : 𝕜} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (h : LinearIndependent 𝕜 ![u, v]) : LinearIndependent 𝕜 ![c₁ • u, c₂ • v] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  rcases h (s * c₁) (t * c₂) (by simpa only [smul_smul] using hst) with ⟨hs, ht⟩
  exact ⟨(mul_eq_zero.mp hs).resolve_right hc₁, (mul_eq_zero.mp ht).resolve_right hc₂⟩

/-- Any two distinct Conway–Kochen vectors are linearly independent over `𝕜`. -/
theorem ck31Vec_linearIndependent (𝕜 : Type*) [RCLike 𝕜] {i j : Fin 31} (hij : i ≠ j) :
    LinearIndependent 𝕜 ![ck31Vec 𝕜 i, ck31Vec 𝕜 j] := by
  apply linearIndependent_pair_smul_local
    (ck31Vec_scale_ne_zero 𝕜 i) (ck31Vec_scale_ne_zero 𝕜 j)
  have hrow := List.all_eq_true.mp (rawCrossRowOk_all i) j (List.mem_finRange j)
  have hnz : rawCrossNz i j = true := by
    simpa [hij] using hrow
  have hcross : crossProduct (fun t ↦ (ck31Raw i t : 𝕜)) (fun t ↦ (ck31Raw j t : 𝕜)) ≠ 0 := by
    intro h0
    have h0' := congrFun h0 0
    have h1' := congrFun h0 1
    have h2' := congrFun h0 2
    simp only [cross_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0' h1' h2'
    have hcast0 : ((ck31Raw i 1 * ck31Raw j 2 - ck31Raw i 2 * ck31Raw j 1 : ℤ) : 𝕜) = 0 := by
      simpa using h0'
    have hcast1 : ((ck31Raw i 2 * ck31Raw j 0 - ck31Raw i 0 * ck31Raw j 2 : ℤ) : 𝕜) = 0 := by
      simpa using h1'
    have hcast2 : ((ck31Raw i 0 * ck31Raw j 1 - ck31Raw i 1 * ck31Raw j 0 : ℤ) : 𝕜) = 0 := by
      simpa using h2'
    have hz0 : ck31Raw i 1 * ck31Raw j 2 = ck31Raw i 2 * ck31Raw j 1 :=
      sub_eq_zero.mp (Int.cast_eq_zero.mp hcast0)
    have hz1 : ck31Raw i 2 * ck31Raw j 0 = ck31Raw i 0 * ck31Raw j 2 :=
      sub_eq_zero.mp (Int.cast_eq_zero.mp hcast1)
    have hz2 : ck31Raw i 0 * ck31Raw j 1 = ck31Raw i 1 * ck31Raw j 0 :=
      sub_eq_zero.mp (Int.cast_eq_zero.mp hcast2)
    simp [rawCrossNz, hz0, hz1, hz2] at hnz
  have hli := crossProduct_ne_zero_iff_linearIndependent.mp hcross
  rw [LinearIndependent.pair_iff] at hli ⊢
  intro a b hab
  exact hli a b (by ext t; exact congrFun (congrArg WithLp.ofLp hab) t)

/-- The `31` vectors `ck31Vec 𝕜 i` are pairwise distinct. -/
theorem ck31Vec_injective (𝕜 : Type*) [RCLike 𝕜] : Function.Injective (ck31Vec 𝕜) := by
  intro i j hij
  by_contra hne
  have h := (LinearIndependent.pair_iff.mp (ck31Vec_linearIndependent 𝕜 hne)) 1 (-1)
  rw [hij, one_smul, neg_one_smul, add_neg_cancel] at h
  exact one_ne_zero (h rfl).1

/-- `conwayKochenVectors 𝕜` has exact cardinality `31`. -/
theorem conwayKochenVectors_card (𝕜 : Type*) [RCLike 𝕜] :
    (conwayKochenVectors 𝕜).card = 31 := by
  classical
  rw [conwayKochenVectors, Finset.card_image_of_injective Finset.univ (ck31Vec_injective 𝕜),
    Finset.card_fin]

/-- `conwayKochenVectors 𝕜` is a valid `3`-dimensional unit vector system over `𝕜`. -/
theorem isVectorSystem_conwayKochenVectors (𝕜 : Type*) [RCLike 𝕜] :
    IsVectorSystem 𝕜 (conwayKochenVectors 𝕜) := by
  rw [isVectorSystem_def, SimpleGraph.IsUnitVectorSystem,
    PaperLib.SimpleGraph.isUnitVectorSystem_iff]
  refine ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨i, rfl⟩ := (mem_conwayKochenVectors_iff 𝕜).mp hv
    exact ck31Vec_norm_one 𝕜 i
  · intro u hu v hv huv
    obtain ⟨i, rfl⟩ := (mem_conwayKochenVectors_iff 𝕜).mp hu
    obtain ⟨j, rfl⟩ := (mem_conwayKochenVectors_iff 𝕜).mp hv
    exact ck31Vec_linearIndependent 𝕜 (fun hij ↦ huv (congrArg (ck31Vec 𝕜) hij))

end Vectors

/-! ### 2. Non-`010`-Colorability by Unit Propagation -/

section NonColorable

private def rawOrth (i j : Fin 31) : Bool :=
  i != j && rawDot i j == 0

private def rawTri (i j k : Fin 31) : Bool :=
  rawOrth i j && rawOrth i k && rawOrth j k

private lemma adj_of_rawOrth {𝕜 : Type*} [RCLike 𝕜] {i j : Fin 31}
    (h : rawOrth i j = true) :
    (orthogonalityGraphVec 𝕜 (ck31Vec 𝕜)).Adj i j := by
  simp only [rawOrth, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rw [SimpleGraph.orthogonalityGraphVec, PaperLib.SimpleGraph.orthogonalityGraphVec_adj]
  refine ⟨h.1, ?_⟩
  rw [ck31Vec, ck31Vec, inner_smul_left, inner_smul_right]
  have hraw : ⟪ck31VecRaw 𝕜 i, ck31VecRaw 𝕜 j⟫_𝕜 = 0 := by
    rw [ck31VecRaw, ck31VecRaw, EuclideanSpace.inner_toLp_toLp]
    have hsum : (fun t ↦ (ck31Raw j t : 𝕜)) ⬝ᵥ star (fun t ↦ (ck31Raw i t : 𝕜)) =
        ((rawDot i j : ℤ) : 𝕜) := by
      simp only [dotProduct, Pi.star_apply, star_intCast, rawDot, Fin.sum_univ_three]
      push_cast
      ring
    rw [hsum, h.2, Int.cast_zero]
  rw [hraw, mul_zero, mul_zero]

private lemma cf {𝕜 : Type*} [RCLike 𝕜] {c : Fin 31 → Bool}
    (hc : (orthogonalityGraphVec 𝕜 (ck31Vec 𝕜)).Is010Coloring c)
    {i j : Fin 31} (hi : c i = true)
    (h : rawOrth i j = true := by decide) : c j = false := by
  cases hcj : c j
  · rfl
  · exact absurd ⟨hi, hcj⟩
      ((PaperLib.SimpleGraph.is010Coloring_iff.mp hc).1 i j (adj_of_rawOrth h))

private lemma ct {𝕜 : Type*} [RCLike 𝕜] {c : Fin 31 → Bool}
    (hc : (orthogonalityGraphVec 𝕜 (ck31Vec 𝕜)).Is010Coloring c)
    {i j k : Fin 31} (hi : c i = false) (hj : c j = false)
    (h : rawTri i j k = true := by decide) : c k = true := by
  simp only [rawTri, Bool.and_eq_true] at h
  cases hck : c k
  · exact absurd ⟨hi, hj, hck⟩
      ((PaperLib.SimpleGraph.is010Coloring_iff.mp hc).2 i j k (adj_of_rawOrth h.1.1)
        (adj_of_rawOrth h.1.2) (adj_of_rawOrth h.2))
  · rfl

private lemma ce {𝕜 : Type*} [RCLike 𝕜] {c : Fin 31 → Bool}
    (hc : (orthogonalityGraphVec 𝕜 (ck31Vec 𝕜)).Is010Coloring c)
    {i j : Fin 31} (hi : c i = true) (hj : c j = true)
    (h : rawOrth i j = true := by decide) : False :=
  (PaperLib.SimpleGraph.is010Coloring_iff.mp hc).1 i j (adj_of_rawOrth h) ⟨hi, hj⟩

private lemma ctr {𝕜 : Type*} [RCLike 𝕜] {c : Fin 31 → Bool}
    (hc : (orthogonalityGraphVec 𝕜 (ck31Vec 𝕜)).Is010Coloring c)
    {i j k : Fin 31} (hi : c i = false) (hj : c j = false) (hk : c k = false)
    (h : rawTri i j k = true := by decide) : False := by
  simp only [rawTri, Bool.and_eq_true] at h
  exact (PaperLib.SimpleGraph.is010Coloring_iff.mp hc).2 i j k (adj_of_rawOrth h.1.1)
    (adj_of_rawOrth h.1.2) (adj_of_rawOrth h.2) ⟨hi, hj, hk⟩

private lemma refute_15_true {𝕜 : Type*} [RCLike 𝕜] {c : Fin 31 → Bool}
    (hc : (orthogonalityGraphVec 𝕜 (ck31Vec 𝕜)).Is010Coloring c)
    (h15 : c 15 = true) : False := by
  have h26 : c 26 = false := cf hc h15
  have h27 : c 27 = false := cf hc h15
  have h28 : c 28 = false := cf hc h15
  have h30 : c 30 = false := cf hc h15
  cases h14 : c 14
  · have h16 : c 16 = true := ct hc h14 h27
    have h9 : c 9 = false := cf hc h16
    have h19 : c 19 = false := cf hc h16
    have h4 : c 4 = true := ct hc h9 h28
    have h6 : c 6 = false := cf hc h4
    have h3 : c 3 = true := ct hc h6 h30
    have h7 : c 7 = false := cf hc h3
    have h21 : c 21 = true := ct hc h7 h14
    have h10 : c 10 = false := cf hc h21
    have h22 : c 22 = true := ct hc h10 h19
    have h20 : c 20 = true := ct hc h10 h30
    have h0 : c 0 = false := cf hc h22
    have h11 : c 11 = false := cf hc h20
    have h17 : c 17 = true := ct hc h0 h27
    have h2 : c 2 = true := ct hc h11 h26
    exact ce hc h2 h17
  · have h11 : c 11 = false := cf hc h14
    have h16 : c 16 = false := cf hc h14
    have h21 : c 21 = false := cf hc h14
    have h27' : c 27 = false := cf hc h14
    have h2 : c 2 = true := ct hc h11 h26
    have h6 : c 6 = false := cf hc h2
    have h3 : c 3 = true := ct hc h6 h30
    have h5 : c 5 = false := cf hc h3
    have h19 : c 19 = true := ct hc h5 h16
    have h10 : c 10 = false := cf hc h19
    have h18 : c 18 = true := ct hc h10 h21
    have h20 : c 20 = true := ct hc h10 h30
    have h1 : c 1 = false := cf hc h18
    have h9 : c 9 = false := cf hc h20
    have h13 : c 13 = true := ct hc h1 h27'
    have h4 : c 4 = true := ct hc h9 h28
    exact ce hc h4 h13

private lemma refute_15_0_10_0_3_0_6_0 {𝕜 : Type*} [RCLike 𝕜] {c : Fin 31 → Bool}
    (hc : (orthogonalityGraphVec 𝕜 (ck31Vec 𝕜)).Is010Coloring c)
    (h15 : c 15 = false) (h10 : c 10 = false) (h3 : c 3 = false) (h6 : c 6 = false) :
    False := by
  have h30 : c 30 = true := ct hc h3 h6
  have h20 : c 20 = false := cf hc h30
  cases h14 : c 14
  · have h27 : c 27 = false := cf hc h30
    have h16 : c 16 = true := ct hc h14 h27
    have h9 : c 9 = false := cf hc h16
    have h19 : c 19 = false := cf hc h16
    have h22 : c 22 = true := ct hc h10 h19
    have h24 : c 24 = false := cf hc h22
    have h25 : c 25 = true := ct hc h15 h24
    have h7 : c 7 = false := cf hc h25
    have h21 : c 21 = true := ct hc h7 h14
    have h28 : c 28 = false := cf hc h21
    have h4 : c 4 = true := ct hc h9 h28
    have h26 : c 26 = true := ct hc h15 h28
    have h13 : c 13 = false := cf hc h4
    have h11 : c 11 = false := cf hc h26
    have h1 : c 1 = true := ct hc h13 h27
    have h8 : c 8 = true := ct hc h11 h20
    exact ce hc h1 h8
  · have h11 : c 11 = false := cf hc h14
    have h16 : c 16 = false := cf hc h14
    have h21 : c 21 = false := cf hc h14
    have h27 : c 27 = false := cf hc h14
    have h18 : c 18 = true := ct hc h10 h21
    have h23 : c 23 = false := cf hc h18
    have h29 : c 29 = true := ct hc h15 h23
    have h5 : c 5 = false := cf hc h29
    have h19 : c 19 = true := ct hc h5 h16
    have h26 : c 26 = false := cf hc h19
    have h2 : c 2 = true := ct hc h11 h26
    have h28 : c 28 = true := ct hc h15 h26
    have h17 : c 17 = false := cf hc h2
    have h9 : c 9 = false := cf hc h28
    have h0 : c 0 = true := ct hc h17 h27
    have h12 : c 12 = true := ct hc h9 h20
    exact ce hc h0 h12

private lemma refute_15_false {𝕜 : Type*} [RCLike 𝕜] {c : Fin 31 → Bool}
    (hc : (orthogonalityGraphVec 𝕜 (ck31Vec 𝕜)).Is010Coloring c)
    (h15 : c 15 = false) : False := by
  cases h10 : c 10
  · cases h3 : c 3
    · cases h6 : c 6
      · exact refute_15_0_10_0_3_0_6_0 hc h15 h10 h3 h6
      · have h2 : c 2 = false := cf hc h6
        have h4 : c 4 = false := cf hc h6
        have h30 : c 30 = false := cf hc h6
        have h20 : c 20 = true := ct hc h10 h30
        have h9 : c 9 = false := cf hc h20
        have h11 : c 11 = false := cf hc h20
        have h26 : c 26 = true := ct hc h2 h11
        have h28 : c 28 = true := ct hc h4 h9
        exact ce hc h26 h28
    · have h5 : c 5 = false := cf hc h3
      have h7 : c 7 = false := cf hc h3
      have h30 : c 30 = false := cf hc h3
      have h27 : c 27 = true := ct hc h15 h30
      have h14 : c 14 = false := cf hc h27
      have h16 : c 16 = false := cf hc h27
      have h19 : c 19 = true := ct hc h5 h16
      have h21 : c 21 = true := ct hc h7 h14
      have h26 : c 26 = false := cf hc h19
      have h28 : c 28 = false := cf hc h21
      exact ctr hc h15 h26 h28
  · have h19 : c 19 = false := cf hc h10
    have h20 : c 20 = false := cf hc h10
    have h21 : c 21 = false := cf hc h10
    have h30 : c 30 = false := cf hc h10
    have h27 : c 27 = true := ct hc h15 h30
    have h14 : c 14 = false := cf hc h27
    have h16 : c 16 = false := cf hc h27
    have h5 : c 5 = true := ct hc h16 h19
    have h7 : c 7 = true := ct hc h14 h21
    have h29 : c 29 = false := cf hc h5
    have h25 : c 25 = false := cf hc h7
    have h23 : c 23 = true := ct hc h15 h29
    have h24 : c 24 = true := ct hc h15 h25
    have h8 : c 8 = false := cf hc h24
    have h12 : c 12 = false := cf hc h23
    have h11 : c 11 = true := ct hc h8 h20
    have h9 : c 9 = true := ct hc h12 h20
    have h28 : c 28 = false := cf hc h9
    have h26 : c 26 = false := cf hc h11
    exact ctr hc h15 h26 h28

/-- The orthogonality graph of the `31` Conway–Kochen vectors is not `010`-colorable over any
`RCLike` scalar field `𝕜`. -/
theorem not_is010Colorable_orthogonalityGraphVec_ck31Vec (𝕜 : Type*) [RCLike 𝕜] :
    ¬ (orthogonalityGraphVec 𝕜 (ck31Vec 𝕜)).Is010Colorable := by
  rw [SimpleGraph.Is010Colorable, PaperLib.SimpleGraph.is010Colorable_iff]
  rintro ⟨c, hc⟩
  cases h15 : c 15
  · exact refute_15_false hc h15
  · exact refute_15_true hc h15

/-- Graph isomorphism between `orthogonalityGraphVec 𝕜 (ck31Vec 𝕜)` and
`orthogonalityGraph 𝕜 (conwayKochenVectors 𝕜)`. -/
noncomputable def conwayKochenGraphIso (𝕜 : Type*) [RCLike 𝕜] :
    orthogonalityGraphVec 𝕜 (ck31Vec 𝕜) ≃g orthogonalityGraph 𝕜 (conwayKochenVectors 𝕜) := by
  classical
  let f : Fin 31 → ↥(conwayKochenVectors 𝕜) :=
    fun i ↦ ⟨ck31Vec 𝕜 i, (mem_conwayKochenVectors_iff 𝕜).mpr ⟨i, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ck31Vec_injective 𝕜 congr(Subtype.val $hij), fun ⟨v, hv⟩ ↦ ?_⟩
    obtain ⟨i, rfl⟩ := (mem_conwayKochenVectors_iff 𝕜).mp hv
    exact ⟨i, rfl⟩
  exact
    { toEquiv := Equiv.ofBijective f hbij
      map_rel_iff' := fun {i j} ↦ by
        rw [orthogonalityGraph_adj, SimpleGraph.orthogonalityGraphVec,
          PaperLib.SimpleGraph.orthogonalityGraphVec_adj]
        simp [f, (ck31Vec_injective 𝕜).eq_iff] }

/-- `conwayKochenVectors 𝕜` is not `010`-colorable over `𝕜`. -/
theorem not_is010ColorableVectorSystem_conwayKochenVectors (𝕜 : Type*) [RCLike 𝕜] :
    ¬ Is010ColorableVectorSystem 𝕜 (conwayKochenVectors 𝕜) := by
  intro hcol
  rw [is010ColorableVectorSystem_def, SimpleGraph.IsVectorSystem010Colorable,
    PaperLib.SimpleGraph.isVectorSystem010Colorable_iff_orthogonalityGraphVec] at hcol
  exact not_is010Colorable_orthogonalityGraphVec_ck31Vec 𝕜
    ((PaperLib.SimpleGraph.Iso.is010Colorable_iff (conwayKochenGraphIso 𝕜)).mpr hcol)

end NonColorable

/-! ### 3. Headline Theorems: Conway–Kochen System and the 3D Kochen–Specker Theorem -/

section Headlines

/-- `conwayKochenVectors 𝕜` is a `3`-dimensional Kochen–Specker vector system over `𝕜`. -/
theorem isKSVectorSystem_conwayKochenVectors (𝕜 : Type*) [RCLike 𝕜] :
    IsKSVectorSystem 𝕜 (conwayKochenVectors 𝕜) := by
  rw [isKSVectorSystem_iff]
  exact ⟨isVectorSystem_conwayKochenVectors 𝕜,
    not_is010ColorableVectorSystem_conwayKochenVectors 𝕜⟩

/-- The orthogonality graph on `Fin 31` of `ck31Vec 𝕜` is a `3`-dimensional KS graph over `𝕜`.
-/
theorem isKSGraph_orthogonalityGraphVec_ck31Vec (𝕜 : Type*) [RCLike 𝕜] :
    IsKSGraph 𝕜 (orthogonalityGraphVec 𝕜 (ck31Vec 𝕜)) := by
  rw [isKSGraph_iff, isEmbeddableGraph_iff]
  exact ⟨⟨ck31Vec 𝕜, ck31Vec_norm_one 𝕜, fun _ _ hij ↦ ck31Vec_linearIndependent 𝕜 hij,
      fun _ _ huv ↦
        ((PaperLib.SimpleGraph.orthogonalityGraphVec_adj (ck31Vec 𝕜)).mp huv).2⟩,
    not_is010Colorable_orthogonalityGraphVec_ck31Vec 𝕜⟩

/-- Existence of a `31`-vector `3`-dimensional Kochen–Specker vector system over `𝕜`
(Table 1, Table 2, and Section 3). -/
theorem exists_ksVectorSystem_card_31 (𝕜 : Type*) [RCLike 𝕜] :
    ∃ S : Finset (EuclideanSpace 𝕜 (Fin 3)), S.card = 31 ∧ IsKSVectorSystem 𝕜 S :=
  ⟨conwayKochenVectors 𝕜, conwayKochenVectors_card 𝕜, isKSVectorSystem_conwayKochenVectors 𝕜⟩

/-- **The Kochen–Specker Theorem in dimension `3`** (Section 2): over any `RCLike` scalar
field `𝕜` (including `ℝ` and `ℂ`), there exists a finite `3`-dimensional KS vector system. -/
theorem kochen_specker_theorem_3d (𝕜 : Type*) [RCLike 𝕜] :
    ∃ S : Finset (EuclideanSpace 𝕜 (Fin 3)), IsKSVectorSystem 𝕜 S :=
  ⟨conwayKochenVectors 𝕜, isKSVectorSystem_conwayKochenVectors 𝕜⟩

/-- Existence of a `31`-vertex `3`-dimensional KS graph over `𝕜`, derived via
`exists_ksVectorSystem_card_iff_exists_ksGraph_fin`. -/
theorem exists_ksGraph_fin_31 (𝕜 : Type*) [RCLike 𝕜] :
    ∃ G : SimpleGraph (Fin 31), IsKSGraph 𝕜 G :=
  (exists_ksVectorSystem_card_iff_exists_ksGraph_fin 𝕜 31).mp
    (exists_ksVectorSystem_card_31 𝕜)

/-- Graph-theoretic form of the `3`-dimensional Kochen–Specker theorem in any universe `v`,
derived via `exists_ksVectorSystem_iff_exists_ksGraph`. -/
theorem exists_ksGraph_3d.{u, v} (𝕜 : Type u) [RCLike 𝕜] :
    ∃ (V : Type v), Finite V ∧ ∃ G : SimpleGraph V, IsKSGraph 𝕜 G :=
  (exists_ksVectorSystem_iff_exists_ksGraph 𝕜).mp (kochen_specker_theorem_3d 𝕜)

end Headlines

end Papers.arxiv_2306_13319
