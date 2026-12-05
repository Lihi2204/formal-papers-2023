module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Heydari, Kazuo Muroi, "Similarity of
   Triangles and Intercept Theorem in Elamite Mathematics", arXiv:2310.06997 (v1),
   https://arxiv.org/abs/2310.06997v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.TriangleSimilarity
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Susa Mathematical Text No. 18: Right-Triangle Transversal and Simultaneous System

Formalization of Section 6.1 (`SMT No. 18`) of Heydari and Muroi, *Similarity of Triangles and
Intercept Theorem in Elamite Mathematics* (`arXiv:2310.06997v1`), covering:
1. Sexagesimal positional and fractional conversions for every tablet value in `SMT No. 18`.
2. The planar right-triangle and transversal configuration (`Figure7` and `Figure8`), proving
   right angles at `E` and `F`, segment identities, similarity `Similar ![C, D, E] ![B, C, F]`
   via `EuclideanGeometry.triangle_transversal_similar`, and the intercept proportion
   `x / (z - w) = y / w` (`equ-SMT18-j`).
3. Step 1 (`equ-SMT18-a` through `equ-SMT18-i`) determining `w = 18` and `z = 30`.
4. Step 2 (`equ-SMT18-j` through `equ-SMT18-ka`) determining `x = 20` and `y = 30`, uniqueness
   of the solution `(20, 30, 30, 18)`, and an explicit planar realization in
   `EuclideanSpace ℝ (Fin 2)`.

All results are proved under standard Lean axioms.

## Source correspondence
* `Similarity.tex`, Section 6.1 (lines 322–597):
  - Obverse lines 1–9 & Reverse lines 1–3: `sexagesimalNat`, `sexagesimalFrac`, and
    `smt18_sexagesimal_*`.
  - `Figure7`, `Figure8`, and `\label{equ-SMT18-j}`: `IsSMT18Config`,
    `smt18_config_pos_and_segments`, `smt18_config_right_angles`,
    `smt18_config_similar_and_ratio`.
  - Step 1 (`\label{equ-SMT18-a}`–`\label{equ-SMT18-i}`): `IsSMT18System`, `smt18_equ_b`,
    `smt18_equ_c`, `smt18_equ_ca`, `smt18_equ_e_f`, `smt18_equ_g_h`, `smt18_step1`.
  - Step 2, unique solution, and concrete planar
    realization: `smt18_second_eq_check`, `smt18_step2`, `smt18_unique_solution`,
    `smt18_geometric_solution`, `smt18_planar_realization_exists`.
-/

public section

open scoped Affine EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_2310_06997

/-! ### 1. Sexagesimal Positional and Fractional Conversions -/

/-- Base-60 big-endian natural number represented by a list of sexagesimal digits. -/
@[expose] def sexagesimalNat (digits : List ℕ) : ℕ :=
  digits.foldl (fun acc d ↦ 60 * acc + d) 0

theorem sexagesimalNat_def :
    sexagesimalNat = fun digits ↦ digits.foldl (fun acc d ↦ 60 * acc + d) 0 := rfl

@[simp]
theorem sexagesimalNat_apply (digits : List ℕ) :
    sexagesimalNat digits = digits.foldl (fun acc d ↦ 60 * acc + d) 0 := rfl

noncomputable section

/-- Base-60 positional real number with integer digits `intDigits` before the semicolon and
fractional digits `fracDigits` after the semicolon. -/
@[expose] def sexagesimalFrac (intDigits fracDigits : List ℕ) : ℝ :=
  (sexagesimalNat intDigits : ℝ) +
    (sexagesimalNat fracDigits : ℝ) / (60 : ℝ) ^ fracDigits.length

end

theorem sexagesimalFrac_def :
    sexagesimalFrac = fun intDigits fracDigits ↦
      (sexagesimalNat intDigits : ℝ) +
        (sexagesimalNat fracDigits : ℝ) / (60 : ℝ) ^ fracDigits.length := rfl

@[simp]
theorem sexagesimalFrac_apply (intDigits fracDigits : List ℕ) :
    sexagesimalFrac intDigits fracDigits =
      (sexagesimalNat intDigits : ℝ) +
        (sexagesimalNat fracDigits : ℝ) / (60 : ℝ) ^ fracDigits.length := rfl

theorem smt18_sexagesimal_10_0 : sexagesimalNat [10, 0] = 600 := by
  simp

theorem smt18_sexagesimal_36_0_0 : sexagesimalNat [36, 0, 0] = 129600 := by
  simp

theorem smt18_sexagesimal_20_24 : sexagesimalNat [20, 24] = 1224 := by
  simp

theorem smt18_sexagesimal_2_24_0_0 : sexagesimalNat [2, 24, 0, 0] = 518400 := by
  simp

theorem smt18_sexagesimal_0_0_6 : sexagesimalFrac [] [0, 6] = 1 / 600 := by
  simp
  norm_num

theorem smt18_sexagesimal_14_24 : sexagesimalNat [14, 24] = 864 := by
  simp

theorem smt18_sexagesimal_3_27_21_36 : sexagesimalNat [3, 27, 21, 36] = 746496 := by
  simp

theorem smt18_sexagesimal_6_54_43_12 : sexagesimalNat [6, 54, 43, 12] = 1492992 := by
  simp

theorem smt18_sexagesimal_28_48 : sexagesimalNat [28, 48] = 1728 := by
  simp

theorem smt18_sexagesimal_49_12 : sexagesimalNat [49, 12] = 2952 := by
  simp

theorem smt18_sexagesimal_24_36 : sexagesimalNat [24, 36] = 1476 := by
  simp

theorem smt18_sexagesimal_10_5_9_36 : sexagesimalNat [10, 5, 9, 36] = 2178576 := by
  simp

theorem smt18_sexagesimal_3_10_26_24 : sexagesimalNat [3, 10, 26, 24] = 685584 := by
  simp

theorem smt18_sexagesimal_13_48 : sexagesimalNat [13, 48] = 828 := by
  simp

theorem smt18_sexagesimal_38_24 : sexagesimalNat [38, 24] = 2304 := by
  simp

theorem smt18_sexagesimal_10_48 : sexagesimalNat [10, 48] = 648 := by
  simp

theorem smt18_sexagesimal_5_24 : sexagesimalNat [5, 24] = 324 := by
  simp

theorem smt18_sexagesimal_0_40 : sexagesimalFrac [] [40] = 2 / 3 := by
  simp
  norm_num

theorem smt18_sexagesimal_15_0 : sexagesimalNat [15, 0] = 900 := by
  simp

/-! ### 2. Planar Right-Triangle and Transversal Configuration (`Figure7`, `Figure8`) -/

/-- Planar geometric configuration of SMT No. 18 (`Figure7` and `Figure8`): right triangle
`△ABD` with right angle at `A`, transversal `EC` parallel to `AB` with `E` strictly between `A`
and `D` and `C` strictly between `B` and `D`, and perpendicular `CF` onto `AB` parallel to `AD`
with `F` strictly between `A` and `B`. -/
@[expose] def IsSMT18Config (A B C D E F : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ⟪B -ᵥ A, D -ᵥ A⟫ = 0 ∧
    Sbtw ℝ A E D ∧
    Sbtw ℝ B C D ∧
    line[ℝ, E, C] ∥ line[ℝ, A, B] ∧
    Sbtw ℝ A F B ∧
    line[ℝ, C, F] ∥ line[ℝ, A, D]

theorem isSMT18Config_def :
    IsSMT18Config = fun A B C D E F ↦
      ⟪B -ᵥ A, D -ᵥ A⟫ = 0 ∧
        Sbtw ℝ A E D ∧
        Sbtw ℝ B C D ∧
        line[ℝ, E, C] ∥ line[ℝ, A, B] ∧
        Sbtw ℝ A F B ∧
        line[ℝ, C, F] ∥ line[ℝ, A, D] := rfl

@[simp]
theorem isSMT18Config_apply (A B C D E F : EuclideanSpace ℝ (Fin 2)) :
    IsSMT18Config A B C D E F ↔
      ⟪B -ᵥ A, D -ᵥ A⟫ = 0 ∧
        Sbtw ℝ A E D ∧
        Sbtw ℝ B C D ∧
        line[ℝ, E, C] ∥ line[ℝ, A, B] ∧
        Sbtw ℝ A F B ∧
        line[ℝ, C, F] ∥ line[ℝ, A, D] := Iff.rfl

private lemma smt18_not_collinear_ABD {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (hcfg : IsSMT18Config A B C D E F) :
    ¬Collinear ℝ ({A, B, D} : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨horth, hAED, _, _, hAFB, _⟩ := hcfg
  have hAB : A ≠ B := hAFB.left_ne_right
  have hAD : A ≠ D := hAED.left_ne_right
  intro hcol
  have hD_mem : D ∈ line[ℝ, A, B] := hcol.mem_affineSpan_of_mem_of_ne
    (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hAB
  have hD_dir : D -ᵥ A ∈ (line[ℝ, A, B]).direction :=
    AffineSubspace.vsub_mem_direction hD_mem (left_mem_affineSpan_pair ℝ A B)
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hD_dir
  obtain ⟨t, ht⟩ := hD_dir
  have hinner : t * ⟪B -ᵥ A, B -ᵥ A⟫ = 0 := by
    calc
      t * ⟪B -ᵥ A, B -ᵥ A⟫ = -⟪B -ᵥ A, t • (A -ᵥ B)⟫ := by
        rw [inner_smul_right, ← neg_vsub_eq_vsub_rev, inner_neg_right]
        ring
      _ = -⟪B -ᵥ A, D -ᵥ A⟫ := by rw [ht]
      _ = 0 := by rw [horth, neg_zero]
  have hBA_ne : B -ᵥ A ≠ 0 := vsub_ne_zero.mpr hAB.symm
  have ht0 : t = 0 :=
    (mul_eq_zero.mp hinner).resolve_right (inner_self_ne_zero.mpr hBA_ne)
  rw [ht0, zero_smul] at ht
  exact hAD (vsub_eq_zero_iff_eq.mp ht.symm).symm

private lemma smt18_parallelogram_AECF {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (hcfg : IsSMT18Config A B C D E F) :
    C -ᵥ E = F -ᵥ A ∧ C -ᵥ F = E -ᵥ A := by
  obtain ⟨horth, hAED, _, hEC_par, hAFB, hCF_par⟩ := hcfg
  have hAB : A ≠ B := hAFB.left_ne_right
  have hAD : A ≠ D := hAED.left_ne_right
  have hE_dir : E -ᵥ A ∈ (line[ℝ, A, D]).direction :=
    AffineSubspace.vsub_mem_direction hAED.wbtw.mem_affineSpan (left_mem_affineSpan_pair ℝ A D)
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hE_dir
  obtain ⟨α, hα⟩ := hE_dir
  have hF_dir : F -ᵥ A ∈ (line[ℝ, A, B]).direction :=
    AffineSubspace.vsub_mem_direction hAFB.wbtw.mem_affineSpan (left_mem_affineSpan_pair ℝ A B)
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hF_dir
  obtain ⟨γ, hγ⟩ := hF_dir
  have hCE_dir : C -ᵥ E ∈ (line[ℝ, A, B]).direction := by
    rw [← hEC_par.direction_eq]
    exact AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ E C)
      (left_mem_affineSpan_pair ℝ E C)
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hCE_dir
  obtain ⟨δ, hδ⟩ := hCE_dir
  have hCF_dir : C -ᵥ F ∈ (line[ℝ, A, D]).direction := by
    rw [← hCF_par.direction_eq]
    exact AffineSubspace.vsub_mem_direction (left_mem_affineSpan_pair ℝ C F)
      (right_mem_affineSpan_pair ℝ C F)
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hCF_dir
  obtain ⟨β, hβ⟩ := hCF_dir
  have hCA_eq : δ • (A -ᵥ B) + α • (A -ᵥ D) = γ • (A -ᵥ B) + β • (A -ᵥ D) := by
    calc
      δ • (A -ᵥ B) + α • (A -ᵥ D) = (C -ᵥ E) + (E -ᵥ A) := by rw [hδ, hα]
      _ = C -ᵥ A := vsub_add_vsub_cancel C E A
      _ = (C -ᵥ F) + (F -ᵥ A) := (vsub_add_vsub_cancel C F A).symm
      _ = γ • (A -ᵥ B) + β • (A -ᵥ D) := by rw [hβ, hγ, add_comm]
  have horth_AB_AD : ⟪A -ᵥ B, A -ᵥ D⟫ = 0 := by
    rw [← neg_vsub_eq_vsub_rev B A, ← neg_vsub_eq_vsub_rev D A, inner_neg_left, inner_neg_right,
      neg_neg, horth]
  have horth_AD_AB : ⟪A -ᵥ D, A -ᵥ B⟫ = 0 := by rw [real_inner_comm, horth_AB_AD]
  have hδγ : δ = γ := by
    have h1 : ⟪A -ᵥ B, δ • (A -ᵥ B) + α • (A -ᵥ D)⟫ =
        ⟪A -ᵥ B, γ • (A -ᵥ B) + β • (A -ᵥ D)⟫ := congrArg (inner ℝ (A -ᵥ B)) hCA_eq
    simp only [inner_add_right, inner_smul_right, horth_AB_AD, mul_zero, add_zero] at h1
    have hAB_ne : ⟪A -ᵥ B, A -ᵥ B⟫ ≠ 0 := inner_self_ne_zero.mpr (vsub_ne_zero.mpr hAB)
    exact mul_right_cancel₀ hAB_ne h1
  have hab : α = β := by
    have h2 : ⟪A -ᵥ D, δ • (A -ᵥ B) + α • (A -ᵥ D)⟫ =
        ⟪A -ᵥ D, γ • (A -ᵥ B) + β • (A -ᵥ D)⟫ := congrArg (inner ℝ (A -ᵥ D)) hCA_eq
    simp only [inner_add_right, inner_smul_right, horth_AD_AB, mul_zero, zero_add] at h2
    have hAD_ne : ⟪A -ᵥ D, A -ᵥ D⟫ ≠ 0 := inner_self_ne_zero.mpr (vsub_ne_zero.mpr hAD)
    exact mul_right_cancel₀ hAD_ne h2
  exact ⟨by rw [← hδ, ← hγ, hδγ], by rw [← hβ, ← hα, hab]⟩

/-- Positivity of the four dimensions `x = dist A E`, `y = dist E D`, `z = dist A B`,
`w = dist E C`, the inequality `w < z`, and the rectangle side relations `dist A F = w`,
`dist F B = z - w`, and `dist C F = x` (`Figure8`). -/
theorem smt18_config_pos_and_segments {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (hcfg : IsSMT18Config A B C D E F) :
    0 < dist A E ∧ 0 < dist E D ∧ 0 < dist E C ∧ dist E C < dist A B ∧
      dist A F = dist E C ∧ dist F B = dist A B - dist E C ∧ dist C F = dist A E := by
  obtain ⟨hCE_FA, hCF_EA⟩ := smt18_parallelogram_AECF hcfg
  obtain ⟨_, hAED, _, _, hAFB, _⟩ := hcfg
  have hx : 0 < dist A E := dist_pos.mpr hAED.ne_left.symm
  have hy : 0 < dist E D := dist_pos.mpr hAED.ne_right
  have hAF_pos : 0 < dist A F := dist_pos.mpr hAFB.ne_left.symm
  have hFB_pos : 0 < dist F B := dist_pos.mpr hAFB.ne_right
  have hAF_eq : dist A F = dist E C := by
    rw [dist_comm A F, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) F A,
      dist_comm E C, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) C E, hCE_FA]
  have hw : 0 < dist E C := hAF_eq ▸ hAF_pos
  have hsum : dist A F + dist F B = dist A B := Wbtw.dist_add_dist hAFB.wbtw
  have hFB_eq : dist F B = dist A B - dist E C := by linarith
  have hwz : dist E C < dist A B := by linarith
  have hCF_eq : dist C F = dist A E := by
    rw [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) C F,
      dist_comm A E, dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) E A, hCF_EA]
  exact ⟨hx, hy, hw, hwz, hAF_eq, hFB_eq, hCF_eq⟩

/-- Right angles at `E` (`⟪C -ᵥ E, D -ᵥ E⟫ = 0`) and `F` (`⟪B -ᵥ F, C -ᵥ F⟫ = 0`) in
`Figure8`. -/
theorem smt18_config_right_angles {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (hcfg : IsSMT18Config A B C D E F) :
    ⟪C -ᵥ E, D -ᵥ E⟫ = 0 ∧ ⟪B -ᵥ F, C -ᵥ F⟫ = 0 := by
  obtain ⟨hCE_FA, hCF_EA⟩ := smt18_parallelogram_AECF hcfg
  obtain ⟨horth, hAED, _, _, hAFB, _⟩ := hcfg
  have hE_dir : E -ᵥ A ∈ (line[ℝ, A, D]).direction :=
    AffineSubspace.vsub_mem_direction hAED.wbtw.mem_affineSpan (left_mem_affineSpan_pair ℝ A D)
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hE_dir
  obtain ⟨α, hα⟩ := hE_dir
  have hF_dir : F -ᵥ A ∈ (line[ℝ, A, B]).direction :=
    AffineSubspace.vsub_mem_direction hAFB.wbtw.mem_affineSpan (left_mem_affineSpan_pair ℝ A B)
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hF_dir
  obtain ⟨γ, hγ⟩ := hF_dir
  have hDE : D -ᵥ E = (1 + α) • (D -ᵥ A) := by
    have h1 : D -ᵥ E = (D -ᵥ A) - (E -ᵥ A) := (vsub_sub_vsub_cancel_right D E A).symm
    rw [h1, ← hα, ← neg_vsub_eq_vsub_rev D A, smul_neg, sub_neg_eq_add, add_smul, one_smul,
      add_comm]
  have hBF : B -ᵥ F = (1 + γ) • (B -ᵥ A) := by
    have h1 : B -ᵥ F = (B -ᵥ A) - (F -ᵥ A) := (vsub_sub_vsub_cancel_right B F A).symm
    rw [h1, ← hγ, ← neg_vsub_eq_vsub_rev B A, smul_neg, sub_neg_eq_add, add_smul, one_smul,
      add_comm]
  refine ⟨?_, ?_⟩
  · rw [hCE_FA, ← hγ, hDE, ← neg_vsub_eq_vsub_rev B A, smul_neg, inner_neg_left, inner_smul_left,
      inner_smul_right, horth]
    ring
  · rw [hBF, hCF_EA, ← hα, ← neg_vsub_eq_vsub_rev D A, smul_neg, inner_neg_right, inner_smul_left,
      inner_smul_right, horth]
    ring

/-- Similarity `Similar ![C, D, E] ![B, C, F]` deduced via
`EuclideanGeometry.triangle_transversal_similar`, together with the intercept proportion
`x / (z - w) = y / w`. -/
theorem smt18_config_similar_and_ratio {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (hcfg : IsSMT18Config A B C D E F) :
    Similar ![C, D, E] ![B, C, F] ∧
      dist A E / (dist A B - dist E C) = dist E D / dist E C := by
  have hnc_ABD := smt18_not_collinear_ABD hcfg
  obtain ⟨_, _, hw, hwz, _, hFB_eq, hCF_eq⟩ := smt18_config_pos_and_segments hcfg
  obtain ⟨_, hAED, hBCD, hEC_par, hAFB, hCF_par⟩ := hcfg
  have hnc_DAB : ¬Collinear ℝ ({D, A, B} : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hset : ({D, A, B} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B, D} := by
      ext; constructor <;> rintro (rfl | rfl | rfl) <;> simp
    rwa [hset]
  have hnc_BAD : ¬Collinear ℝ ({B, A, D} : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hset : ({B, A, D} : Set (EuclideanSpace ℝ (Fin 2))) = {A, B, D} := by
      ext; constructor <;> rintro (rfl | rfl | rfl) <;> simp
    rwa [hset]
  have hE_DA : E ∈ line[ℝ, D, A] := by
    rw [Set.pair_comm]
    exact hAED.wbtw.mem_affineSpan
  have hC_DB : C ∈ line[ℝ, D, B] := by
    rw [Set.pair_comm]
    exact hBCD.wbtw.mem_affineSpan
  have hF_BA : F ∈ line[ℝ, B, A] := by
    rw [Set.pair_comm]
    exact hAFB.wbtw.mem_affineSpan
  have hC_BD : C ∈ line[ℝ, B, D] := hBCD.wbtw.mem_affineSpan
  have hFC_par_AD : line[ℝ, F, C] ∥ line[ℝ, A, D] := by
    rwa [Set.pair_comm]
  obtain ⟨hsim1, _, _⟩ := EuclideanGeometry.triangle_transversal_similar
    hnc_DAB hE_DA hC_DB hEC_par
  obtain ⟨hsim2, _, _⟩ := EuclideanGeometry.triangle_transversal_similar
    hnc_BAD hF_BA hC_BD hFC_par_AD
  obtain ⟨k₁, hk₁, hDE_DA, hDC_DB, hEC_AB⟩ :=
    (EuclideanGeometry.similar_triangle_iff_exists_ratio D E C D A B).mp hsim1
  obtain ⟨k₂, hk₂, hBF_BA, hBC_BD, hFC_AD⟩ :=
    (EuclideanGeometry.similar_triangle_iff_exists_ratio B F C B A D).mp hsim2
  have hk : 0 < k₁ / k₂ := div_pos hk₁ hk₂
  have hk_ne : k₁ / k₂ ≠ 0 := hk.ne'
  have hCD_BC : dist C D = (k₁ / k₂) * dist B C := by
    rw [dist_comm C D, hDC_DB, dist_comm D B, hBC_BD]
    field_simp [hk₂.ne']
  have hCE_BF : dist C E = (k₁ / k₂) * dist B F := by
    rw [dist_comm C E, hEC_AB, dist_comm A B, hBF_BA]
    field_simp [hk₂.ne']
  have hDE_CF : dist D E = (k₁ / k₂) * dist C F := by
    rw [hDE_DA, dist_comm D A, dist_comm C F, hFC_AD]
    field_simp [hk₂.ne']
  have hsim : Similar ![C, D, E] ![B, C, F] :=
    (EuclideanGeometry.similar_triangle_iff_exists_ratio C D E B C F).mpr
      ⟨k₁ / k₂, hk, hCD_BC, hCE_BF, hDE_CF⟩
  have hFB_ne : dist F B ≠ 0 := by linarith
  have hCE_ne : dist E C ≠ 0 := hw.ne'
  have hratio : dist A E / (dist A B - dist E C) = dist E D / dist E C := by
    rw [← hCF_eq, ← hFB_eq, dist_comm E D, dist_comm E C, hDE_CF, hCE_BF, dist_comm B F]
    field_simp [hk_ne, hFB_ne, hCE_ne]
  exact ⟨hsim, hratio⟩

/-! ### 3. Step 1: Solving for `w` and `z` (`equ-SMT18-a` through `equ-SMT18-i`) -/

/-- Simultaneous system of three tablet equations `\label{equ-SMT18-a}` in SMT No. 18:
`x * y = 10,0`, `((1/2) * x * (z + w)) * ((1/2) * y * w) = 36,0,0`, and `z^2 + w^2 = 20,24`. -/
@[expose] def IsSMT18System (x y z w : ℝ) : Prop :=
  x * y = (sexagesimalNat [10, 0] : ℝ) ∧
    ((1 / 2) * x * (z + w)) * ((1 / 2) * y * w) = (sexagesimalNat [36, 0, 0] : ℝ) ∧
    z ^ 2 + w ^ 2 = (sexagesimalNat [20, 24] : ℝ)

theorem isSMT18System_def :
    IsSMT18System = fun x y z w ↦
      x * y = (sexagesimalNat [10, 0] : ℝ) ∧
        ((1 / 2) * x * (z + w)) * ((1 / 2) * y * w) = (sexagesimalNat [36, 0, 0] : ℝ) ∧
        z ^ 2 + w ^ 2 = (sexagesimalNat [20, 24] : ℝ) := rfl

@[simp]
theorem isSMT18System_apply (x y z w : ℝ) :
    IsSMT18System x y z w ↔
      x * y = (sexagesimalNat [10, 0] : ℝ) ∧
        ((1 / 2) * x * (z + w)) * ((1 / 2) * y * w) = (sexagesimalNat [36, 0, 0] : ℝ) ∧
        z ^ 2 + w ^ 2 = (sexagesimalNat [20, 24] : ℝ) := Iff.rfl

/-- Equation `\label{equ-SMT18-b}` (Obverse lines 4–7): `w * (z + w) = 14,24 = 864`. -/
theorem smt18_equ_b {x y z w : ℝ} (hsys : IsSMT18System x y z w) :
    w * (z + w) = (sexagesimalNat [14, 24] : ℝ) ∧ w * (z + w) = 864 := by
  obtain ⟨h1, h2, _⟩ := hsys
  rw [smt18_sexagesimal_10_0, Nat.cast_ofNat] at h1
  rw [smt18_sexagesimal_36_0_0, Nat.cast_ofNat] at h2
  have h4 : (x * y) * (w * (z + w)) = (sexagesimalNat [2, 24, 0, 0] : ℝ) := by
    rw [smt18_sexagesimal_2_24_0_0, Nat.cast_ofNat]
    calc
      (x * y) * (w * (z + w)) = 4 * (((1 / 2) * x * (z + w)) * ((1 / 2) * y * w)) := by ring
      _ = 4 * 129600 := by rw [h2]
      _ = 518400 := by norm_num
  rw [h1, smt18_sexagesimal_2_24_0_0, Nat.cast_ofNat] at h4
  have hval : w * (z + w) = 864 := by
    calc
      w * (z + w) = sexagesimalFrac [] [0, 6] * (600 * (w * (z + w))) := by
        rw [smt18_sexagesimal_0_0_6]; ring
      _ = (1 / 600) * 518400 := by rw [smt18_sexagesimal_0_0_6, h4]
      _ = 864 := by norm_num
  exact ⟨by rw [smt18_sexagesimal_14_24]; norm_num [hval], hval⟩

/-- Equation `\label{equ-SMT18-c}` (Obverse line 8):
`2 * w^2 * (z + w)^2 = 6,54,43,12 = 1492992`. -/
theorem smt18_equ_c {x y z w : ℝ} (hsys : IsSMT18System x y z w) :
    2 * w ^ 2 * (z + w) ^ 2 = (sexagesimalNat [6, 54, 43, 12] : ℝ) ∧
      2 * w ^ 2 * (z + w) ^ 2 = 1492992 := by
  have hb := (smt18_equ_b hsys).2
  have hsq : w ^ 2 * (z + w) ^ 2 = (sexagesimalNat [3, 27, 21, 36] : ℝ) := by
    rw [smt18_sexagesimal_3_27_21_36, Nat.cast_ofNat]
    calc
      w ^ 2 * (z + w) ^ 2 = (w * (z + w)) ^ 2 := by ring
      _ = 864 ^ 2 := by rw [hb]
      _ = 746496 := by norm_num
  have hval : 2 * w ^ 2 * (z + w) ^ 2 = 1492992 := by
    calc
      2 * w ^ 2 * (z + w) ^ 2 = 2 * (w ^ 2 * (z + w) ^ 2) := by ring
      _ = 2 * 746496 := by rw [hsq, smt18_sexagesimal_3_27_21_36]; norm_num
      _ = 1492992 := by norm_num
  exact ⟨by rw [smt18_sexagesimal_6_54_43_12]; norm_num [hval], hval⟩

/-- Equation `\label{equ-SMT18-ca}` (Obverse line 9): `2 * w * (z + w) = 28,48 = 1728`. -/
theorem smt18_equ_ca {x y z w : ℝ} (hsys : IsSMT18System x y z w) :
    2 * w * (z + w) = (sexagesimalNat [28, 48] : ℝ) ∧ 2 * w * (z + w) = 1728 := by
  have hb := (smt18_equ_b hsys).2
  have hval : 2 * w * (z + w) = 1728 := by linarith
  exact ⟨by rw [smt18_sexagesimal_28_48]; norm_num [hval], hval⟩

/-- Equations `\label{equ-SMT18-e}` and `\label{equ-SMT18-f}` for `X = (z + w)^2` and
`Y = 2 * w^2`: `X * Y = 6,54,43,12` and `X + Y = 49,12`. -/
theorem smt18_equ_e_f {x y z w : ℝ} (hsys : IsSMT18System x y z w) :
    (z + w) ^ 2 * (2 * w ^ 2) = (sexagesimalNat [6, 54, 43, 12] : ℝ) ∧
      (z + w) ^ 2 + 2 * w ^ 2 = (sexagesimalNat [49, 12] : ℝ) := by
  have hc := (smt18_equ_c hsys).2
  have hca := (smt18_equ_ca hsys).2
  have h3 := hsys.2.2
  rw [smt18_sexagesimal_20_24, Nat.cast_ofNat] at h3
  refine ⟨?_, ?_⟩
  · rw [smt18_sexagesimal_6_54_43_12]
    norm_num
    linarith [show (z + w) ^ 2 * (2 * w ^ 2) = 2 * w ^ 2 * (z + w) ^ 2 by ring]
  · rw [smt18_sexagesimal_49_12, Nat.cast_ofNat]
    calc
      (z + w) ^ 2 + 2 * w ^ 2 = (z ^ 2 + w ^ 2) + 2 * w * (z + w) := by ring
      _ = 1224 + 1728 := by rw [h3, hca]
      _ = 2952 := by norm_num

/-- Equations `\label{equ-SMT18-g}` and `\label{equ-SMT18-h}`: completing the square yields
`(X - Y) / 2 = 13,48 = 828`, `X = 38,24 = 2304`, and `Y = 10,48 = 648`. -/
theorem smt18_equ_g_h {x y z w : ℝ} (hw : 0 < w) (hwz : w < z) (hsys : IsSMT18System x y z w) :
    ((z + w) ^ 2 - 2 * w ^ 2) / 2 = (sexagesimalNat [13, 48] : ℝ) ∧
      (z + w) ^ 2 = (sexagesimalNat [38, 24] : ℝ) ∧
      2 * w ^ 2 = (sexagesimalNat [10, 48] : ℝ) := by
  obtain ⟨he, hf⟩ := smt18_equ_e_f hsys
  rw [smt18_sexagesimal_6_54_43_12] at he
  rw [smt18_sexagesimal_49_12] at hf
  norm_num at he hf
  set X : ℝ := (z + w) ^ 2
  set Y : ℝ := 2 * w ^ 2
  have hhalf_sum : (X + Y) / 2 = (sexagesimalNat [24, 36] : ℝ) := by
    rw [smt18_sexagesimal_24_36]
    norm_num
    linarith
  have hdiff_pos : 0 < (X - Y) / 2 := by
    have h1 : 2 * w < z + w := by linarith
    have h2 : (2 * w) ^ 2 < (z + w) ^ 2 := by nlinarith
    have h3 : 2 * w ^ 2 < (z + w) ^ 2 := by nlinarith
    dsimp [X, Y]
    linarith
  have hdiff_sq : ((X - Y) / 2) ^ 2 = 828 ^ 2 := by
    calc
      ((X - Y) / 2) ^ 2 = ((X + Y) / 2) ^ 2 - X * Y := by ring
      _ = (sexagesimalNat [24, 36] : ℝ) ^ 2 - 1492992 := by rw [hhalf_sum, he]
      _ = (sexagesimalNat [10, 5, 9, 36] : ℝ) - 1492992 := by
        rw [smt18_sexagesimal_24_36, smt18_sexagesimal_10_5_9_36]; norm_num
      _ = (sexagesimalNat [3, 10, 26, 24] : ℝ) := by
        rw [smt18_sexagesimal_10_5_9_36, smt18_sexagesimal_3_10_26_24]; norm_num
      _ = 828 ^ 2 := by rw [smt18_sexagesimal_3_10_26_24]; norm_num
  have hdiff : (X - Y) / 2 = 828 := by nlinarith
  have hX : X = 2304 := by linarith
  have hY : Y = 648 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [smt18_sexagesimal_13_48]; norm_num [hdiff]
  · rw [smt18_sexagesimal_38_24]; norm_num [hX]
  · rw [smt18_sexagesimal_10_48]; norm_num [hY]

/-- Step 1 of SMT No. 18: eliminating `x` and `y` from
`\label{equ-SMT18-a}` determines `w = 18` and `z = 30`. -/
theorem smt18_step1 {x y z w : ℝ} (hw : 0 < w) (hwz : w < z) (hsys : IsSMT18System x y z w) :
    w = 18 ∧ z = 30 := by
  obtain ⟨_, hX, hY⟩ := smt18_equ_g_h hw hwz hsys
  rw [smt18_sexagesimal_38_24] at hX
  rw [smt18_sexagesimal_10_48] at hY
  norm_num at hX hY
  have hw_sq : w ^ 2 = (sexagesimalNat [5, 24] : ℝ) := by
    rw [smt18_sexagesimal_5_24]
    norm_num
    linarith
  rw [smt18_sexagesimal_5_24] at hw_sq
  norm_num at hw_sq
  have hw_val : w = 18 := by nlinarith
  have hzw_pos : 0 < z + w := by linarith
  have hzw_val : z + w = 48 := by nlinarith
  exact ⟨hw_val, by linarith⟩

/-! ### 4. Step 2, Main Unique Solution, and Planar Realization -/

/-- Consistency check noted in `Similarity.tex`: substituting `w = 18` and `z = 30` into the
second equation of `\label{equ-SMT18-a}` reduces it to `x * y = 10,0`. -/
theorem smt18_second_eq_check (x y : ℝ) :
    ((1 / 2) * x * ((30 : ℝ) + 18)) * ((1 / 2) * y * 18) = (sexagesimalNat [36, 0, 0] : ℝ) ↔
      x * y = (sexagesimalNat [10, 0] : ℝ) := by
  rw [smt18_sexagesimal_36_0_0, smt18_sexagesimal_10_0]
  norm_num
  constructor <;> intro h <;> linarith

/-- Step 2 of SMT No. 18 (`\label{equ-SMT18-k}` and `\label{equ-SMT18-ka}`, Reverse lines 2–3):
combining `w = 18`, `z = 30`, `x / (z - w) = y / w`, and `x * y = 10,0` yields
`x = (0;40) * y`, `x = 20`, and `y = 30`. -/
theorem smt18_step2 {x y z w : ℝ} (hy : 0 < y) (hw : w = 18) (hz : z = 30)
    (hxy : x * y = (sexagesimalNat [10, 0] : ℝ)) (hratio : x / (z - w) = y / w) :
    x = sexagesimalFrac [] [40] * y ∧ x = 20 ∧ y = 30 := by
  rw [smt18_sexagesimal_10_0] at hxy
  norm_num at hxy
  rw [hw, hz] at hratio
  have hxk : x = (2 / 3) * y := by linarith
  have hy_sq : y ^ 2 = (sexagesimalNat [15, 0] : ℝ) := by
    rw [smt18_sexagesimal_15_0]
    norm_num
    calc
      y ^ 2 = (3 / 2) * (((2 / 3) * y) * y) := by ring
      _ = (3 / 2) * (x * y) := by rw [← hxk]
      _ = (3 / 2) * 600 := by rw [hxy]
      _ = 900 := by norm_num
  rw [smt18_sexagesimal_15_0] at hy_sq
  norm_num at hy_sq
  have hy_val : y = 30 := by nlinarith
  have hx_val : x = 20 := by linarith
  exact ⟨by rw [smt18_sexagesimal_0_40, hxk], hx_val, hy_val⟩

/-- Complete algebraic uniqueness theorem for SMT No. 18: any positive quadruple `(x, y, z, w)`
with `w < z` satisfying `\label{equ-SMT18-a}` and `\label{equ-SMT18-j}` has unique values
`x = 20`, `y = 30`, `z = 30`, and `w = 18`. -/
theorem smt18_unique_solution {x y z w : ℝ} (hy : 0 < y) (hw : 0 < w) (hwz : w < z)
    (hsys : IsSMT18System x y z w) (hratio : x / (z - w) = y / w) :
    x = 20 ∧ y = 30 ∧ z = 30 ∧ w = 18 := by
  obtain ⟨hw_val, hz_val⟩ := smt18_step1 hw hwz hsys
  obtain ⟨_, hx_val, hy_val⟩ := smt18_step2 hy hw_val hz_val hsys.1 hratio
  exact ⟨hx_val, hy_val, hz_val, hw_val⟩

/-- Main geometric theorem of Section 6.1: any planar right-triangle + transversal configuration
`A, B, C, D, E, F` in `EuclideanSpace ℝ (Fin 2)` satisfying the three tablet equations
`\label{equ-SMT18-a}` has unique dimensions `dist A E = 20`, `dist E D = 30`, `dist A B = 30`,
and `dist E C = 18`. -/
theorem smt18_geometric_solution {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (hcfg : IsSMT18Config A B C D E F)
    (hsys : IsSMT18System (dist A E) (dist E D) (dist A B) (dist E C)) :
    dist A E = 20 ∧ dist E D = 30 ∧ dist A B = 30 ∧ dist E C = 18 := by
  obtain ⟨_, hy, hw, hwz, _, _, _⟩ := smt18_config_pos_and_segments hcfg
  obtain ⟨_, hratio⟩ := smt18_config_similar_and_ratio hcfg
  exact smt18_unique_solution hy hw hwz hsys hratio

/-- Vertex `A = (0, 30)` of the planar realization of SMT No. 18. -/
def smt18PointA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 30]

/-- Vertex `B = (0, 0)` of the planar realization of SMT No. 18. -/
def smt18PointB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]

/-- Vertex `C = (20, 12)` of the planar realization of SMT No. 18. -/
def smt18PointC : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![20, 12]

/-- Vertex `D = (50, 30)` of the planar realization of SMT No. 18. -/
def smt18PointD : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![50, 30]

/-- Vertex `E = (20, 30)` of the planar realization of SMT No. 18. -/
def smt18PointE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![20, 30]

/-- Vertex `F = (0, 12)` of the planar realization of SMT No. 18. -/
def smt18PointF : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 12]

private lemma smt18_dist_toLp (a₁ a₂ b₁ b₂ : ℝ) :
    dist (WithLp.toLp 2 (![a₁, a₂] : Fin 2 → ℝ)) (WithLp.toLp 2 (![b₁, b₂] : Fin 2 → ℝ)) =
      √((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma smt18_lineMap_toLp (a₁ a₂ b₁ b₂ t : ℝ) :
    AffineMap.lineMap (WithLp.toLp 2 (![a₁, a₂] : Fin 2 → ℝ))
      (WithLp.toLp 2 (![b₁, b₂] : Fin 2 → ℝ)) t =
      WithLp.toLp 2 ![t * (b₁ - a₁) + a₁, t * (b₂ - a₂) + a₂] := by
  ext i
  fin_cases i <;> simp [AffineMap.lineMap_apply_module', smul_eq_mul]

/-- Non-vacuity and concrete realization of Section 6.1: there exist points
`A, B, C, D, E, F : EuclideanSpace ℝ (Fin 2)` satisfying the full geometric configuration
`IsSMT18Config` and all three tablet equations `IsSMT18System`, with side lengths
`dist A E = 20`, `dist E D = 30`, `dist A B = 30`, and `dist E C = 18`. -/
theorem smt18_planar_realization_exists :
    ∃ A B C D E F : EuclideanSpace ℝ (Fin 2),
      IsSMT18Config A B C D E F ∧
        IsSMT18System (dist A E) (dist E D) (dist A B) (dist E C) ∧
        dist A E = 20 ∧ dist E D = 30 ∧ dist A B = 30 ∧ dist E C = 18 := by
  refine ⟨smt18PointA, smt18PointB, smt18PointC, smt18PointD, smt18PointE, smt18PointF, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [smt18PointA, smt18PointB, smt18PointD]
    · rw [sbtw_iff_mem_image_Ioo_and_ne]
      refine ⟨⟨2 / 5, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
      · dsimp [smt18PointA, smt18PointD, smt18PointE]
        rw [smt18_lineMap_toLp]
        ext i; fin_cases i <;> norm_num
      · intro h
        have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
        simp [smt18PointA, smt18PointD] at h0
    · rw [sbtw_iff_mem_image_Ioo_and_ne]
      refine ⟨⟨2 / 5, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
      · dsimp [smt18PointB, smt18PointD, smt18PointC]
        rw [smt18_lineMap_toLp]
        ext i; fin_cases i <;> norm_num
      · intro h
        have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
        simp [smt18PointB, smt18PointD] at h0
    · refine EuclideanGeometry.similar_triangle_of_intercept (O := smt18PointD)
        (α := (5 / 3 : ℝ)) (by norm_num) ?_ ?_
      · ext i; fin_cases i <;> simp [smt18PointD, smt18PointE, smt18PointA]; norm_num
      · ext i; fin_cases i <;> simp [smt18PointD, smt18PointC, smt18PointB] <;> norm_num
    · rw [sbtw_iff_mem_image_Ioo_and_ne]
      refine ⟨⟨3 / 5, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
      · dsimp [smt18PointA, smt18PointB, smt18PointF]
        rw [smt18_lineMap_toLp]
        ext i; fin_cases i <;> norm_num
      · intro h
        have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
        simp [smt18PointA, smt18PointB] at h1
    · refine AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot.mpr ⟨?_, ?_⟩
      · rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair]
        have hCF : smt18PointC -ᵥ smt18PointF = (-2 / 5 : ℝ) • (smt18PointA -ᵥ smt18PointD) := by
          ext i; fin_cases i <;> simp [smt18PointF, smt18PointC, smt18PointD, smt18PointA];
            norm_num
        rw [hCF]
        refine Submodule.span_singleton_eq_span_singleton.mpr ?_
        refine ⟨Units.mk0 (-5 / 2 : ℝ) (by norm_num), ?_⟩
        simp only [Units.smul_mk0, smul_smul]
        norm_num
      · constructor
        · intro h
          have hC : smt18PointC ∈ line[ℝ, smt18PointC, smt18PointF] :=
            left_mem_affineSpan_pair ℝ smt18PointC smt18PointF
          rw [h] at hC
          exact False.elim (Set.notMem_empty smt18PointC hC)
        · intro h
          have hA : smt18PointA ∈ line[ℝ, smt18PointA, smt18PointD] :=
            left_mem_affineSpan_pair ℝ smt18PointA smt18PointD
          rw [h] at hA
          exact False.elim (Set.notMem_empty smt18PointA hA)
  · have hAE : dist smt18PointA smt18PointE = 20 := by
      dsimp [smt18PointA, smt18PointE]; rw [smt18_dist_toLp]
      rw [show (0 - 20 : ℝ) ^ 2 + (30 - 30) ^ 2 = 20 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hED : dist smt18PointE smt18PointD = 30 := by
      dsimp [smt18PointE, smt18PointD]; rw [smt18_dist_toLp]
      rw [show (20 - 50 : ℝ) ^ 2 + (30 - 30) ^ 2 = 30 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hAB : dist smt18PointA smt18PointB = 30 := by
      dsimp [smt18PointA, smt18PointB]; rw [smt18_dist_toLp]
      rw [show (0 - 0 : ℝ) ^ 2 + (30 - 0) ^ 2 = 30 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hEC : dist smt18PointE smt18PointC = 18 := by
      dsimp [smt18PointE, smt18PointC]; rw [smt18_dist_toLp]
      rw [show (20 - 20 : ℝ) ^ 2 + (30 - 12) ^ 2 = 18 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    refine ⟨?_, hAE, hED, hAB, hEC⟩
    rw [isSMT18System_apply, hAE, hED, hAB, hEC, smt18_sexagesimal_10_0,
      smt18_sexagesimal_36_0_0, smt18_sexagesimal_20_24]
    norm_num

end Papers.arxiv_2310_06997
