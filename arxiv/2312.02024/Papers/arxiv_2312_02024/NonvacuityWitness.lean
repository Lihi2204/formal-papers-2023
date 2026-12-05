module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudharshan K, Shantanu Nene, "Concyclic
   Centroids and the Anti-Fuhrmann Triangle", arXiv:2312.02024 (v1),
   https://arxiv.org/abs/2312.02024v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02024.AntiFuhrmannTriangle
public import Papers.arxiv_2312_02024.OrthologicCircumspheres
public import Papers.arxiv_2312_02024.OrthologicHyperbola
public import Papers.arxiv_2312_02024.RectangularHyperbola

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witness

Explicit rational witness in `EuclideanSpace ℝ (Fin 2)` using the $13$-$14$-$15$ Heronian
triangle $A = (0, 0)$, $B = (14, 0)$, $C = (5, 12)$ with incenter $I = (6, 4)$ and
circumrectangular hyperbola $\mathcal{H}_I$, proving that the standing and local nondegeneracy
hypotheses of all headline theorems in Sections 1–5 of `arXiv:2312.02024v1` are jointly
satisfiable on a non-degenerate, non-equilateral, non-right-angled Euclidean triangle.

## Main declarations
* `Papers.arxiv_2312_02024.nondegenerate_heronian_joint_witness`: unconditional joint witness
  satisfying every hypothesis bundle of Sections 1–5 (`IsNondegenerateRectHyperbola`,
  non-right-angled triangle, non-degenerate sub-triangles $\triangle_{BPC}, \triangle_{CPA},
  \triangle_{PAB}$, non-degenerate orthocenter triangles $\triangle_A, \triangle_B, \triangle_C$,
  non-degenerate Fuhrmann sub-triangles $\triangle_a, \triangle_b, \triangle_c$, non-degenerate
  Fuhrmann triangle $\triangle_f$, non-degenerate Anti-Fuhrmann triangle $\triangle_r$,
  non-degenerate sub-orthocenter triangle $H_A H_B H_C$, and $I \notin \Omega$, $I \ne H$).
-/

public section

open Affine EuclideanGeometry Matrix
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2312_02024

section NonvacuityWitness

private lemma pos_of_sSameSide_line
    {P₁ P₂ P₃ I : EuclideanSpace ℝ (Fin 2)} (a b c : ℝ) (hP12 : P₁ ≠ P₂)
    (hss : line[ℝ, P₁, P₂].SSameSide I P₃)
    (h1 : a * P₁ 0 + b * P₁ 1 + c = 0) (h2 : a * P₂ 0 + b * P₂ 1 + c = 0)
    (h3 : 0 < a * P₃ 0 + b * P₃ 1 + c) :
    0 < a * I 0 + b * I 1 + c := by
  by_contra hle; push Not at hle
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ a * v 0 + b * v 1
      map_add' := fun u v ↦ by
        change a * (u 0 + v 0) + b * (u 1 + v 1) = (a * u 0 + b * u 1) + (a * v 0 + b * v 1); ring
      map_smul' := fun r v ↦ by
        change a * (r * v 0) + b * (r * v 1) = r * (a * v 0 + b * v 1); ring }
  let S₀ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := AffineSubspace.mk' P₁ f.ker
  have hker : line[ℝ, P₁, P₂] ≤ S₀ := by
    refine affineSpan_pair_le_of_mem_of_mem (AffineSubspace.self_mem_mk' P₁ f.ker) ?_
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker]
    change a * (P₂ 0 - P₁ 0) + b * (P₂ 1 - P₁ 1) = 0; linarith
  rcases hss.1 with ⟨p₁, hp₁, p₂, hp₂, hsr⟩
  have hp₁' : p₁ ∈ S₀ := hker hp₁
  have hp₂' : p₂ ∈ S₀ := hker hp₂
  rw [AffineSubspace.mem_mk', LinearMap.mem_ker] at hp₁' hp₂'
  have hf₁ : f (I -ᵥ p₁) = a * I 0 + b * I 1 + c := by
    have heq : I -ᵥ p₁ = (I -ᵥ P₁) - (p₁ -ᵥ P₁) := (vsub_sub_vsub_cancel_right I p₁ P₁).symm
    rw [heq, map_sub, hp₁', sub_zero]
    change a * (I 0 - P₁ 0) + b * (I 1 - P₁ 1) = _; linarith
  have hf₂ : f (P₃ -ᵥ p₂) = a * P₃ 0 + b * P₃ 1 + c := by
    have heq : P₃ -ᵥ p₂ = (P₃ -ᵥ P₁) - (p₂ -ᵥ P₁) := (vsub_sub_vsub_cancel_right P₃ p₂ P₁).symm
    rw [heq, map_sub, hp₂', sub_zero]
    change a * (P₃ 0 - P₁ 0) + b * (P₃ 1 - P₁ 1) = _; linarith
  have hI_neg : a * I 0 + b * I 1 + c < 0 := by
    refine lt_of_le_of_ne hle fun heq ↦ hss.2.1 ?_
    have hmem : I ∈ S₀ := by
      rw [AffineSubspace.mem_mk', LinearMap.mem_ker]
      change a * (I 0 - P₁ 0) + b * (I 1 - P₁ 1) = 0; linarith
    have heqS : line[ℝ, P₁, P₂] = S₀ := by
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩
      have hfin1 : Module.finrank ℝ (line[ℝ, P₁, P₂]).direction = 1 := by
        rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hP12)]
      have hfin2 : Module.finrank ℝ S₀.direction = 1 := by
        have hsum := LinearMap.finrank_range_add_finrank_ker f
        have hsurj : Function.Surjective f := by
          intro y
          by_cases ha : a ≠ 0
          · refine ⟨!₂[y / a, 0], ?_⟩; change a * (y / a) + b * 0 = y; field_simp [ha]; ring
          · push Not at ha
            have hb : b ≠ 0 := fun hb0 ↦ by
              rw [ha, hb0] at h1 h3; linarith
            refine ⟨!₂[0, y / b], ?_⟩; change a * 0 + b * (y / b) = y; field_simp [hb]; ring
        have hrk : Module.finrank ℝ (LinearMap.range f) = 1 := by
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
        have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
        dsimp [S₀]; rw [AffineSubspace.direction_mk']; linarith
      exact AffineSubspace.ext_of_direction_eq
        (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hker) (by rw [hfin1, hfin2]))
        ⟨P₁, left_mem_affineSpan_pair ℝ P₁ P₂, AffineSubspace.self_mem_mk' P₁ f.ker⟩
    rwa [heqS]
  rcases hsr with h0 | h0 | ⟨r₁, r₂, hr₁, hr₂, hsmul⟩
  · rw [h0, map_zero] at hf₁; linarith
  · rw [h0, map_zero] at hf₂; linarith
  · have hmap := congrArg f hsmul
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hf₁, hf₂] at hmap
    nlinarith

/-- Explicit unconditional witness on the $13$-$14$-$15$ Heronian triangle
$A = (0, 0), B = (14, 0), C = (5, 12)$ with $P_0 = I = (6, 4)$ and circumrectangular hyperbola
$M = \mathrm{circumRectHyperbolaMatrix}\ A\ B\ C\ I$, simultaneously satisfying the standing and
local hypotheses of all headline theorems in Sections 1–5 of `arXiv:2312.02024v1`. -/
theorem nondegenerate_heronian_joint_witness :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[14, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[5, 12]
    let P₀ : EuclideanSpace ℝ (Fin 2) := !₂[6, 4]
    let e := AffineIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
    let M := circumRectHyperbolaMatrix A B C P₀
    ∃ (hABC : AffineIndependent ℝ ![A, B, C])
      (hBIC : AffineIndependent ℝ ![B, P₀, C])
      (hCIA : AffineIndependent ℝ ![C, P₀, A])
      (hIAB : AffineIndependent ℝ ![P₀, A, B]),
      let T := mkTriangle hABC
      P₀ = T.incenter ∧
      T.orthocenter ≠ T.points 0 ∧ T.orthocenter ≠ T.points 1 ∧ T.orthocenter ≠ T.points 2 ∧
      IsNondegenerateRectHyperbola M ∧
      T.points 0 ∈ ConicOn e M ∧ T.points 1 ∈ ConicOn e M ∧
      T.points 2 ∈ ConicOn e M ∧ P₀ ∈ ConicOn e M ∧
      P₀ ∉ T.circumsphere ∧ P₀ ≠ T.orthocenter ∧
      ∃ (hA : AffineIndependent ℝ ![T.points 0, subOrthocenterB hCIA, subOrthocenterC hIAB])
        (hB : AffineIndependent ℝ ![T.points 1, subOrthocenterC hIAB, subOrthocenterA hBIC])
        (hC : AffineIndependent ℝ ![T.points 2, subOrthocenterA hBIC, subOrthocenterB hCIA])
        (ha : AffineIndependent ℝ ![subOrthocenterA hBIC, T.points 1, T.points 2])
        (hb : AffineIndependent ℝ ![subOrthocenterB hCIA, T.points 2, T.points 0])
        (hc : AffineIndependent ℝ ![subOrthocenterC hIAB, T.points 1, T.points 0]),
        AffineIndependent ℝ
          ![subOrthocenterA hBIC, subOrthocenterB hCIA, subOrthocenterC hIAB] ∧
        AffineIndependent ℝ
          ![(fuhrmannSubTriangleA ha).circumcenter,
            (fuhrmannSubTriangleB hb).circumcenter,
            (fuhrmannSubTriangleC hc).circumcenter] ∧
        AffineIndependent ℝ
          ![(orthocenterTriangleA hA).circumcenter,
            (orthocenterTriangleB hB).circumcenter,
            (orthocenterTriangleC hC).circumcenter] := by
  intro A B C P₀ e M
  have hABC : AffineIndependent ℝ ![A, B, C] := by
    rw [affineIndependent_eucl_iff]; change (14 - 0) * (12 - 0) - (0 - 0) * (5 - 0) ≠ 0; norm_num
  have hBIC : AffineIndependent ℝ ![B, P₀, C] := by
    rw [affineIndependent_eucl_iff]; change (6 - 14) * (12 - 0) - (4 - 0) * (5 - 14) ≠ 0; norm_num
  have hCIA : AffineIndependent ℝ ![C, P₀, A] := by
    rw [affineIndependent_eucl_iff]; change (6 - 5) * (0 - 12) - (4 - 12) * (0 - 5) ≠ 0; norm_num
  have hIAB : AffineIndependent ℝ ![P₀, A, B] := by
    rw [affineIndependent_eucl_iff]; change (0 - 6) * (0 - 4) - (0 - 4) * (14 - 6) ≠ 0; norm_num
  set T := mkTriangle hABC
  have hT0 : T.points 0 = A := mkTriangle_points_zero hABC
  have hT1 : T.points 1 = B := mkTriangle_points_one hABC
  have hT2 : T.points 2 = C := mkTriangle_points_two hABC
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩
  have hI_eq : P₀ = T.incenter := by
    set I := T.incenter
    set r := T.inradius
    have hr : 0 < r := T.inradius_pos
    have hAB_orth : line[ℝ, T.points 0, T.points 1] = T.insphere.orthRadius (T.touchpoint ∅ 2) :=
      T.affineSpan_pair_eq_orthRadius_insphere (by decide) (by decide) (by decide)
    have hCA_orth : line[ℝ, T.points 2, T.points 0] = T.insphere.orthRadius (T.touchpoint ∅ 1) :=
      T.affineSpan_pair_eq_orthRadius_insphere (by decide) (by decide) (by decide)
    have hBC_orth : line[ℝ, T.points 1, T.points 2] = T.insphere.orthRadius (T.touchpoint ∅ 0) :=
      T.affineSpan_pair_eq_orthRadius_insphere (by decide) (by decide) (by decide)
    set F := T.touchpoint ∅ 2
    set E := T.touchpoint ∅ 1
    set D := T.touchpoint ∅ 0
    have hF_mem : F ∈ line[ℝ, T.points 0, T.points 1] := by
      convert T.touchpoint_mem_affineSpan ∅ 2
      ext x; simp [Simplex.range_faceOpposite_points]; grind
    have hF_y : F 1 = 0 := by
      have hdir := (AffineSubspace.vsub_right_mem_direction_iff_mem
        (left_mem_affineSpan_pair ℝ (T.points 0) (T.points 1)) F).mpr hF_mem
      rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hdir
      rcases hdir with ⟨t, ht⟩
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ht
      change t * ((T.points 0) 1 - (T.points 1) 1) = F 1 - (T.points 0) 1 at h1
      rw [hT0, hT1] at h1; norm_num [A, B] at h1; exact h1.symm
    have hA_orthF : ⟪T.points 0 -ᵥ F, F -ᵥ I⟫ = 0 := by
      have hm : T.points 0 ∈ T.insphere.orthRadius F := hAB_orth ▸ left_mem_affineSpan_pair ℝ _ _
      rwa [Sphere.mem_orthRadius_iff_inner_left, T.insphere_center] at hm
    have hB_orthF : ⟪T.points 1 -ᵥ F, F -ᵥ I⟫ = 0 := by
      have hm : T.points 1 ∈ T.insphere.orthRadius F := hAB_orth ▸ right_mem_affineSpan_pair ℝ _ _
      rwa [Sphere.mem_orthRadius_iff_inner_left, T.insphere_center] at hm
    have hF_x : F 0 = I 0 := by
      rw [eucl_inner_eq, hT0] at hA_orthF
      rw [eucl_inner_eq, hT1] at hB_orthF
      change (0 - F 0) * (F 0 - I 0) + (0 - F 1) * (F 1 - I 1) = 0 at hA_orthF
      change (14 - F 0) * (F 0 - I 0) + (0 - F 1) * (F 1 - I 1) = 0 at hB_orthF
      linarith
    have hI1_sq : I 1 ^ 2 = r ^ 2 := by
      have hd := T.dist_incenter 2
      rw [← sq_eq_sq₀ dist_nonneg hr.le, eucl_dist_sq] at hd
      change (I 0 - F 0) ^ 2 + (I 1 - F 1) ^ 2 = r ^ 2 at hd
      rw [hF_x, hF_y] at hd; linarith
    have hI1_pos : 0 < I 1 := by
      have hss := T.sSameSide_affineSpan_pair_incenter_point
        (i₁ := 2) (i₂ := 0) (i₃ := 1) (by decide) (by decide) (by decide)
      rw [hT0, hT1, hT2] at hss
      have hpos := pos_of_sSameSide_line 0 1 0
        (hABC.injective.ne (by decide : (0 : Fin 3) ≠ 1)) hss
        (by norm_num [A]) (by norm_num [B]) (by norm_num [C])
      linarith
    have hI1_eq : I 1 = r := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hI1_sq with h1 | h2
      · exact h1
      · linarith
    have hE_mem : E ∈ line[ℝ, T.points 2, T.points 0] := by
      convert T.touchpoint_mem_affineSpan ∅ 1
      ext x; simp [Simplex.range_faceOpposite_points]; grind
    have hC_orthE : ⟪T.points 2 -ᵥ E, E -ᵥ I⟫ = 0 := by
      have hm : T.points 2 ∈ T.insphere.orthRadius E := hCA_orth ▸ left_mem_affineSpan_pair ℝ _ _
      rwa [Sphere.mem_orthRadius_iff_inner_left, T.insphere_center] at hm
    have hA_orthE : ⟪T.points 0 -ᵥ E, E -ᵥ I⟫ = 0 := by
      have hm : T.points 0 ∈ T.insphere.orthRadius E := hCA_orth ▸ right_mem_affineSpan_pair ℝ _ _
      rwa [Sphere.mem_orthRadius_iff_inner_left, T.insphere_center] at hm
    have hEq_CA : (12 * I 0 - 5 * r) ^ 2 = 169 * r ^ 2 := by
      have hdir := (AffineSubspace.vsub_right_mem_direction_iff_mem
        (right_mem_affineSpan_pair ℝ (T.points 2) (T.points 0)) E).mpr hE_mem
      rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hdir
      rcases hdir with ⟨t, ht_eq⟩
      set s := t
      have hE0 : E 0 = 5 * s := by
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ht_eq
        change t * ((T.points 2) 0 - (T.points 0) 0) = E 0 - (T.points 0) 0 at h1
        rw [hT0, hT2] at h1; norm_num [A, C] at h1; dsimp [s]; linarith
      have hE1 : E 1 = 12 * s := by
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ht_eq
        change t * ((T.points 2) 1 - (T.points 0) 1) = E 1 - (T.points 0) 1 at h1
        rw [hT0, hT2] at h1; norm_num [A, C] at h1; dsimp [s]; linarith
      rw [eucl_inner_eq, hT2] at hC_orthE
      rw [eucl_inner_eq, hT0] at hA_orthE
      change (5 - E 0) * (E 0 - I 0) + (12 - E 1) * (E 1 - I 1) = 0 at hC_orthE
      change (0 - E 0) * (E 0 - I 0) + (0 - E 1) * (E 1 - I 1) = 0 at hA_orthE
      rw [hE0, hE1, hI1_eq] at hC_orthE hA_orthE
      have hs : 169 * s = 5 * I 0 + 12 * r := by linarith
      have hd := T.dist_incenter 1
      rw [← sq_eq_sq₀ dist_nonneg hr.le, eucl_dist_sq] at hd
      change (I 0 - E 0) ^ 2 + (I 1 - E 1) ^ 2 = r ^ 2 at hd
      rw [hE0, hE1, hI1_eq] at hd
      change (I 0 - 5 * s) ^ 2 + (r - 12 * s) ^ 2 = r ^ 2 at hd
      have hmul : (12 * I 0 - 5 * r) ^ 2 + (169 * s - (5 * I 0 + 12 * r)) ^ 2 =
          169 * ((I 0 - 5 * s) ^ 2 + (r - 12 * s) ^ 2) := by ring
      rw [hs, sub_self, zero_pow two_ne_zero, add_zero, hd] at hmul; exact hmul
    have hD_mem : D ∈ line[ℝ, T.points 1, T.points 2] := by
      convert T.touchpoint_mem_affineSpan ∅ 0
      ext x; simp [Simplex.range_faceOpposite_points]; grind
    have hB_orthD : ⟪T.points 1 -ᵥ D, D -ᵥ I⟫ = 0 := by
      have hm : T.points 1 ∈ T.insphere.orthRadius D := hBC_orth ▸ left_mem_affineSpan_pair ℝ _ _
      rwa [Sphere.mem_orthRadius_iff_inner_left, T.insphere_center] at hm
    have hC_orthD : ⟪T.points 2 -ᵥ D, D -ᵥ I⟫ = 0 := by
      have hm : T.points 2 ∈ T.insphere.orthRadius D := hBC_orth ▸ right_mem_affineSpan_pair ℝ _ _
      rwa [Sphere.mem_orthRadius_iff_inner_left, T.insphere_center] at hm
    have hEq_BC : (4 * I 0 + 3 * r - 56) ^ 2 = 25 * r ^ 2 := by
      have hdir := (AffineSubspace.vsub_right_mem_direction_iff_mem
        (left_mem_affineSpan_pair ℝ (T.points 1) (T.points 2)) D).mpr hD_mem
      rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hdir
      rcases hdir with ⟨u, hu_eq⟩
      set t := -u
      have hD0 : D 0 = 14 - 9 * t := by
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hu_eq
        change u * ((T.points 1) 0 - (T.points 2) 0) = D 0 - (T.points 1) 0 at h1
        rw [hT1, hT2] at h1; norm_num [B, C] at h1; dsimp [t]; linarith
      have hD1 : D 1 = 12 * t := by
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hu_eq
        change u * ((T.points 1) 1 - (T.points 2) 1) = D 1 - (T.points 1) 1 at h1
        rw [hT1, hT2] at h1; norm_num [B, C] at h1; dsimp [t]; linarith
      rw [eucl_inner_eq, hT1] at hB_orthD
      rw [eucl_inner_eq, hT2] at hC_orthD
      change (14 - D 0) * (D 0 - I 0) + (0 - D 1) * (D 1 - I 1) = 0 at hB_orthD
      change (5 - D 0) * (D 0 - I 0) + (12 - D 1) * (D 1 - I 1) = 0 at hC_orthD
      rw [hD0, hD1, hI1_eq] at hB_orthD hC_orthD
      have ht : 75 * t = 42 - 3 * I 0 + 4 * r := by linarith
      have hd := T.dist_incenter 0
      rw [← sq_eq_sq₀ dist_nonneg hr.le, eucl_dist_sq] at hd
      change (I 0 - D 0) ^ 2 + (I 1 - D 1) ^ 2 = r ^ 2 at hd
      rw [hD0, hD1, hI1_eq] at hd
      have hmul : 9 * ((4 * I 0 + 3 * r - 56) ^ 2 + (75 * t - (42 - 3 * I 0 + 4 * r)) ^ 2) =
          225 * ((I 0 - (14 - 9 * t)) ^ 2 + (r - 12 * t) ^ 2) := by ring
      rw [ht, sub_self, zero_pow two_ne_zero, add_zero, hd] at hmul; linarith
    have hside_CA : 0 < 12 * I 0 - 5 * r := by
      have hss := T.sSameSide_affineSpan_pair_incenter_point
        (i₁ := 1) (i₂ := 2) (i₃ := 0) (by decide) (by decide) (by decide)
      rw [hT0, hT1, hT2] at hss
      have hpos := pos_of_sSameSide_line 12 (-5) 0
        (hABC.injective.ne (by decide : (2 : Fin 3) ≠ 0)) hss
        (by norm_num [C]) (by norm_num [A]) (by norm_num [B])
      rw [hI1_eq] at hpos; linarith
    have hside_BC : 4 * I 0 + 3 * r - 56 < 0 := by
      have hss := T.sSameSide_affineSpan_pair_incenter_point
        (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
      rw [hT0, hT1, hT2] at hss
      have hpos := pos_of_sSameSide_line (-4) (-3) 56
        (hABC.injective.ne (by decide : (1 : Fin 3) ≠ 2)) hss
        (by norm_num [B]) (by norm_num [C]) (by norm_num [A])
      rw [hI1_eq] at hpos; linarith
    have hlin1 : 12 * I 0 - 5 * r = 13 * r := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (12 * I 0 - 5 * r) ^ 2 = (13 * r) ^ 2 by
        linarith) with h1 | h2
      · exact h1
      · linarith
    have hlin2 : 4 * I 0 + 3 * r - 56 = -5 * r := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (4 * I 0 + 3 * r - 56) ^ 2 = (5 * r) ^ 2 by
        linarith) with h1 | h2
      · linarith
      · linarith
    have hr_val : r = 4 := by linarith
    have hI0_val : I 0 = 6 := by linarith
    have hI1_val : I 1 = 4 := by linarith
    refine fin2_ext_eq ?_ ?_
    · rw [hI0_val]; norm_num [P₀]
    · rw [hI1_val]; norm_num [P₀]
  have hH_eq : T.orthocenter = !₂[5, 15 / 4] := by
    change e (mkTriangle hABC).orthocenter = !₂[5, 15 / 4]
    rw [mkTriangle_orthocenter_coord e hABC rfl rfl rfl]
    refine fin2_ext_eq ?_ ?_ <;> norm_num
  have hO_eq : T.circumcenter = !₂[7, 33 / 8] := by
    change e (mkTriangle hABC).circumcenter = !₂[7, 33 / 8]
    rw [circumcenter_unitBase_coord e T (c := 14) (x₃ := 5) (y₃ := 12) (by norm_num) (by norm_num)
      (by rw [hT0]; rfl) (by rw [hT1]; rfl) (by rw [hT2]; rfl)]
    refine fin2_ext_eq ?_ ?_ <;> norm_num
  have hH0 : T.orthocenter ≠ T.points 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [hH_eq, hT0] at h0; norm_num [A] at h0
  have hH1 : T.orthocenter ≠ T.points 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [hH_eq, hT1] at h0; norm_num [B] at h0
  have hH2 : T.orthocenter ≠ T.points 2 := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    rw [hH_eq, hT2] at h1; norm_num [C] at h1
  have hP0 : P₀ ≠ T.points 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [hT0] at h0; norm_num [P₀, A] at h0
  have hP1 : P₀ ≠ T.points 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [hT1] at h0; norm_num [P₀, B] at h0
  have hP2 : P₀ ≠ T.points 2 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [hT2] at h0; norm_num [P₀, C] at h0
  have hP_orth : P₀ ≠ T.orthocenter := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [hH_eq] at h0; norm_num [P₀] at h0
  have hM_rect : IsRectangularHyperbola M := by
    have h := isRectangularHyperbola_circumRectHyperbolaMatrix e T
      (hT0 ▸ hP0) (hT1 ▸ hP1) (hT2 ▸ hP2) hP_orth
    rwa [hT0, hT1, hT2] at h
  have hM_det : M.det ≠ 0 := by
    rw [det_fin_three]; dsimp only [M]; rw [circumRectHyperbolaMatrix_def]; norm_num [A, B, C, P₀]
  have hR2 : T.circumradius ^ 2 = 4225 / 64 := by
    have h0R : dist (T.points 0) T.circumcenter = T.circumradius :=
      Metric.mem_sphere.mp (T.mem_circumsphere 0)
    rw [← h0R, eucl_dist_sq, hT0, hO_eq]; norm_num [A]
  have hP_circ : P₀ ∉ T.circumsphere := fun hmem ↦ by
    have hd : dist P₀ T.circumcenter ^ 2 = T.circumradius ^ 2 := by
      simpa [Affine.Simplex.circumsphere_center, Affine.Simplex.circumsphere_radius] using
        congrArg (· ^ 2) (Metric.mem_sphere.mp hmem)
    rw [hR2, eucl_dist_sq, hO_eq] at hd; norm_num [P₀] at hd
  have heHA : subOrthocenterA hBIC = !₂[-2, -2] := by
    change e (subOrthocenterA hBIC) = !₂[-2, -2]
    rw [subOrthocenterA_def, mkTriangle_orthocenter_coord e hBIC rfl rfl rfl]
    refine fin2_ext_eq ?_ ?_ <;> norm_num
  have heHB : subOrthocenterB hCIA = !₂[12, 3 / 2] := by
    change e (subOrthocenterB hCIA) = !₂[12, 3 / 2]
    rw [subOrthocenterB_def, mkTriangle_orthocenter_coord e hCIA rfl rfl rfl]
    refine fin2_ext_eq ?_ ?_ <;> norm_num
  have heHC : subOrthocenterC hIAB = !₂[6, 12] := by
    change e (subOrthocenterC hIAB) = !₂[6, 12]
    rw [subOrthocenterC_def, mkTriangle_orthocenter_coord e hIAB rfl rfl rfl]
    refine fin2_ext_eq ?_ ?_ <;> norm_num
  have hA : AffineIndependent ℝ ![T.points 0, subOrthocenterB hCIA, subOrthocenterC hIAB] := by
    rw [hT0, heHB, heHC, affineIndependent_eucl_iff]
    change (12 - 0) * (12 - 0) - (3 / 2 - 0) * (6 - 0) ≠ 0; norm_num
  have hB : AffineIndependent ℝ ![T.points 1, subOrthocenterC hIAB, subOrthocenterA hBIC] := by
    rw [hT1, heHC, heHA, affineIndependent_eucl_iff]
    change (6 - 14) * (-2 - 0) - (12 - 0) * (-2 - 14) ≠ 0; norm_num
  have hC : AffineIndependent ℝ ![T.points 2, subOrthocenterA hBIC, subOrthocenterB hCIA] := by
    rw [hT2, heHA, heHB, affineIndependent_eucl_iff]
    change (-2 - 5) * (3 / 2 - 12) - (-2 - 12) * (12 - 5) ≠ 0; norm_num
  have ha : AffineIndependent ℝ ![subOrthocenterA hBIC, T.points 1, T.points 2] := by
    rw [heHA, hT1, hT2, affineIndependent_eucl_iff]
    change (14 - -2) * (12 - -2) - (0 - -2) * (5 - -2) ≠ 0; norm_num
  have hb : AffineIndependent ℝ ![subOrthocenterB hCIA, T.points 2, T.points 0] := by
    rw [heHB, hT2, hT0, affineIndependent_eucl_iff]
    change (5 - 12) * (0 - 3 / 2) - (12 - 3 / 2) * (0 - 12) ≠ 0; norm_num
  have hc : AffineIndependent ℝ ![subOrthocenterC hIAB, T.points 1, T.points 0] := by
    rw [heHC, hT1, hT0, affineIndependent_eucl_iff]
    change (14 - 6) * (0 - 12) - (0 - 12) * (0 - 6) ≠ 0; norm_num
  have hH : AffineIndependent ℝ
      ![subOrthocenterA hBIC, subOrthocenterB hCIA, subOrthocenterC hIAB] := by
    rw [heHA, heHB, heHC, affineIndependent_eucl_iff]
    change (12 - -2) * (12 - -2) - (3 / 2 - -2) * (6 - -2) ≠ 0; norm_num
  have heOA : (orthocenterTriangleA hA).circumcenter = !₂[11 / 2, 19 / 4] := by
    refine circumcenter_eucl_eq' (orthocenterTriangleA hA) _ ?_ ?_
    · rw [orthocenterTriangleA_def]
      simp only [mkTriangle_points_zero, mkTriangle_points_one]
      rw [hT0, heHB, eucl_dist_sq, eucl_dist_sq]; norm_num [A]
    · rw [orthocenterTriangleA_def]
      simp only [mkTriangle_points_zero, mkTriangle_points_two]
      rw [hT0, heHC, eucl_dist_sq, eucl_dist_sq]; norm_num [A]
  have heOB : (orthocenterTriangleB hB).circumcenter = !₂[11 / 2, 3] := by
    refine circumcenter_eucl_eq' (orthocenterTriangleB hB) _ ?_ ?_
    · rw [orthocenterTriangleB_def]
      simp only [mkTriangle_points_zero, mkTriangle_points_one]
      rw [hT1, heHC, eucl_dist_sq, eucl_dist_sq]; norm_num [B]
    · rw [orthocenterTriangleB_def]
      simp only [mkTriangle_points_zero, mkTriangle_points_two]
      rw [hT1, heHA, eucl_dist_sq, eucl_dist_sq]; norm_num [B]
  have heOC : (orthocenterTriangleC hC).circumcenter = !₂[4, 15 / 4] := by
    refine circumcenter_eucl_eq' (orthocenterTriangleC hC) _ ?_ ?_
    · rw [orthocenterTriangleC_def]
      simp only [mkTriangle_points_zero, mkTriangle_points_one]
      rw [hT2, heHA, eucl_dist_sq, eucl_dist_sq]; norm_num [C]
    · rw [orthocenterTriangleC_def]
      simp only [mkTriangle_points_zero, mkTriangle_points_two]
      rw [hT2, heHB, eucl_dist_sq, eucl_dist_sq]; norm_num [C]
  have hr : AffineIndependent ℝ
      ![(orthocenterTriangleA hA).circumcenter,
        (orthocenterTriangleB hB).circumcenter,
        (orthocenterTriangleC hC).circumcenter] := by
    rw [heOA, heOB, heOC, affineIndependent_eucl_iff]
    change (11 / 2 - 11 / 2) * (15 / 4 - 19 / 4) - (3 - 19 / 4) * (4 - 11 / 2) ≠ 0; norm_num
  have heOa : (fuhrmannSubTriangleA ha).circumcenter = !₂[11 / 2, 3] := by
    refine circumcenter_eucl_eq' (fuhrmannSubTriangleA ha) _ ?_ ?_
    · rw [fuhrmannSubTriangleA_def]
      simp only [mkTriangle_points_zero, mkTriangle_points_one]
      rw [heHA, hT1, eucl_dist_sq, eucl_dist_sq]; norm_num [B]
    · rw [fuhrmannSubTriangleA_def]
      simp only [mkTriangle_points_zero, mkTriangle_points_two]
      rw [heHA, hT2, eucl_dist_sq, eucl_dist_sq]; norm_num [C]
  have heOb : (fuhrmannSubTriangleB hb).circumcenter = !₂[11 / 2, 19 / 4] := by
    refine circumcenter_eucl_eq' (fuhrmannSubTriangleB hb) _ ?_ ?_
    · rw [fuhrmannSubTriangleB_def]
      simp only [mkTriangle_points_zero, mkTriangle_points_one]
      rw [heHB, hT2, eucl_dist_sq, eucl_dist_sq]; norm_num [C]
    · rw [fuhrmannSubTriangleB_def]
      simp only [mkTriangle_points_zero, mkTriangle_points_two]
      rw [heHB, hT0, eucl_dist_sq, eucl_dist_sq]; norm_num [A]
  have heOc : (fuhrmannSubTriangleC hc).circumcenter = !₂[7, 4] := by
    refine circumcenter_eucl_eq' (fuhrmannSubTriangleC hc) _ ?_ ?_
    · rw [fuhrmannSubTriangleC_def]
      simp only [mkTriangle_points_zero, mkTriangle_points_one]
      rw [heHC, hT1, eucl_dist_sq, eucl_dist_sq]; norm_num [B]
    · rw [fuhrmannSubTriangleC_def]
      simp only [mkTriangle_points_zero, mkTriangle_points_two]
      rw [heHC, hT0, eucl_dist_sq, eucl_dist_sq]; norm_num [A]
  have hf : AffineIndependent ℝ
      ![(fuhrmannSubTriangleA ha).circumcenter,
        (fuhrmannSubTriangleB hb).circumcenter,
        (fuhrmannSubTriangleC hc).circumcenter] := by
    rw [heOa, heOb, heOc, affineIndependent_eucl_iff]
    change (11 / 2 - 11 / 2) * (4 - 3) - (19 / 4 - 3) * (7 - 11 / 2) ≠ 0; norm_num
  have hM0 : T.points 0 ∈ ConicOn e M := by
    have h := mem_conicOn_circumRectHyperbolaMatrix_zero e T P₀
    rw [hT0, hT1, hT2] at h; rw [hT0]; exact h
  have hM1 : T.points 1 ∈ ConicOn e M := by
    have h := mem_conicOn_circumRectHyperbolaMatrix_one e T P₀
    rw [hT0, hT1, hT2] at h; rw [hT1]; exact h
  have hM2 : T.points 2 ∈ ConicOn e M := by
    have h := mem_conicOn_circumRectHyperbolaMatrix_two e T P₀
    rw [hT0, hT1, hT2] at h; rw [hT2]; exact h
  have hMP : P₀ ∈ ConicOn e M := by
    have h := mem_conicOn_circumRectHyperbolaMatrix_point e T P₀
    rw [hT0, hT1, hT2] at h; exact h
  refine ⟨hABC, hBIC, hCIA, hIAB, hI_eq, hH0, hH1, hH2,
    (isNondegenerateRectHyperbola_def M).mpr ⟨hM_rect, hM_det⟩,
    hM0, hM1, hM2, hMP, hP_circ, hP_orth, hA, hB, hC, ha, hb, hc, hH, hf, hr⟩

end NonvacuityWitness

end Papers.arxiv_2312_02024
