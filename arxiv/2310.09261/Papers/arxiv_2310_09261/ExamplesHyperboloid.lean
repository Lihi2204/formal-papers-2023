module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Gregor Kemper, "Global
   Positioning: the Uniqueness Question and a New Solution Method", arXiv:2310.09261 (v1),
   https://arxiv.org/abs/2310.09261v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09261.Examples

import Mathlib.Analysis.Convex.Combination

/-!
# Section 4 Hyperboloid Counterexamples and `m = n + 1` Examples

This module formalizes the remaining mathematical examples and counterexamples from Section 4 of
Mireille Boutin and Gregor Kemper, *Global Positioning: the Uniqueness Question and a New Solution
Method* (`arXiv:2310.09261v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `exFiveX`, `exFiveX'`, `exFiveA`, `exFiveHyperbola`, `example_exFive_distances`,
  `example_exFive_hyperbola`, `example_exFive_generalPosition`, `example_exFive_nonunique`,
  `example_exFive_no_nontrivial_isometry`, `example_exFive_subset4_counterexample`:
  2D 5-point hyperbola nonuniqueness and Hou (2022) counterexamples.
* `ex3DX`, `ex3DX'`, `ex3DA`, `ex3DSub5`, `ex3DHyperboloid`, `example_ex3D_distances`,
  `example_ex3D_generalPosition`, `example_ex3D_hyperboloid_nonunique`,
  `example_ex3D_no_nontrivial_isometry`, `example_ex3D_sub5_counterexample`,
  `example_ex3D_convexHull`: 3D 7-point and 5-point counterexamples to Hou (2022) and
  Abel–Chaffee (1991).
* `example_exUnique_rank_and_characterization`, `example_exUnique_exterior_ray_cone_pair`,
  `example_exUnique_exterior_ray_cone`, `exUniquePoints`, `exUniquePoints2`, `exUniquePoints3`,
  `example_exUnique_gps1_cone_ray`, `example_exUnique_gps2_cone_ray`,
  `example_exUnique_gps3_cone_ray`: `m = n + 1` uniqueness characterization and exterior-ray
  cone loci for all three panels of  (, `GPS_Unique1/2/3`).

## Source correspondence

* `unknown_emission.tex`, Section 4 (`sExamples`, lines 1700–1939): ,
  , , ,  (`GPS_Unique1`,
  `GPS_Unique2`, `GPS_Unique3`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_09261

open scoped RealInnerProductSpace
open Finset

noncomputable section

private lemma inner_fin2 (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma inner_fin3 (p q : EuclideanSpace ℝ (Fin 3)) :
    ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma real_norm_sq_fin2 (P F : EuclideanSpace ℝ (Fin 2)) :
    ‖P - F‖ ^ 2 = (P 0 - F 0) ^ 2 + (P 1 - F 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl

/-! ### Private rigidity helpers via distinct centroid distances -/

private def centroid {m n : ℕ} (a : Fin m → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, a i

private def sqDistToCentroidZ {m n : ℕ} (z : Fin m → Fin n → ℤ) (i : Fin m) : ℤ :=
  ∑ j : Fin n, ((m : ℤ) * z i j - ∑ k : Fin m, z k j) ^ 2

private lemma sqDistToCentroidZ_cast {m n : ℕ} (hm : (m : ℝ) ≠ 0) {s : ℤ} (hs : (s : ℝ) ≠ 0)
    (z : Fin m → Fin n → ℤ) (i : Fin m) :
    (sqDistToCentroidZ z i : ℝ) / ((m : ℝ) * (s : ℝ)) ^ 2 =
      ‖toEuclidZ s z i - centroid (toEuclidZ s z)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, sqDistToCentroidZ, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Int.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum,
    PiLp.sub_apply, centroid, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    toEuclidZ_apply, ← Finset.sum_div]
  field_simp [hm, hs]

private lemma sum_norm_sub_eq_centroid {m n : ℕ} (hm : 0 < m)
    (a : Fin m → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin m, ‖y - a i‖ ^ 2 =
      (m : ℝ) * ‖y - centroid a‖ ^ 2 + ∑ i : Fin m, ‖a i - centroid a‖ ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum_zero : ∑ i : Fin m, (a i - centroid a) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ m (centroid a), centroid, smul_smul, mul_inv_cancel₀ hm0,
      one_smul, sub_self]
  have hterm (i : Fin m) :
      ‖y - a i‖ ^ 2 =
        ‖y - centroid a‖ ^ 2 - 2 * ⟪y - centroid a, a i - centroid a⟫ +
          ‖a i - centroid a‖ ^ 2 := by
    rw [show y - a i = (y - centroid a) - (a i - centroid a) by abel, norm_sub_sq_real]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum,
    hsum_zero, inner_zero_right, mul_zero, sub_zero]

private lemma no_nontrivial_isometry_of_distinct_centroid_dist {m n : ℕ} (hm : 0 < m)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (hspan : affineSpan ℝ (Set.range a) = ⊤)
    (hdist : Function.Injective (fun i ↦ ‖a i - centroid a‖ ^ 2))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Isometry f) (himg : f '' Set.range a ⊆ Set.range a) : f = id := by
  have ha_inj : Function.Injective a := fun i j hij ↦ hdist (by dsimp only; rw [hij])
  have hex : ∀ i : Fin m, ∃ j : Fin m, f (a i) = a j := fun i ↦ by
    obtain ⟨j, hj⟩ := himg ⟨a i, Set.mem_range_self i, rfl⟩; exact ⟨j, hj.symm⟩
  let g : Fin m → Fin m := fun i ↦ Classical.choose (hex i)
  have hg_spec : ∀ i, f (a i) = a (g i) := fun i ↦ Classical.choose_spec (hex i)
  have hg_bij : Function.Bijective g := Finite.injective_iff_bijective.mp fun i₁ i₂ h ↦
    ha_inj (hf.injective (by rw [hg_spec, hg_spec, h]))
  have hfix : ∀ i : Fin m, f (a i) = a i := fun i ↦ by
    have hsum_eq : ∑ j : Fin m, ‖a (g i) - a j‖ ^ 2 = ∑ j : Fin m, ‖a i - a j‖ ^ 2 := by
      calc
        ∑ j : Fin m, ‖a (g i) - a j‖ ^ 2
            = ∑ j : Fin m, ‖a (g i) - a (g j)‖ ^ 2 :=
              ((Equiv.ofBijective g hg_bij).sum_comp (fun k ↦ ‖a (g i) - a k‖ ^ 2)).symm
        _ = ∑ j : Fin m, dist (f (a i)) (f (a j)) ^ 2 :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hg_spec, hg_spec, dist_eq_norm]
        _ = ∑ j : Fin m, ‖a i - a j‖ ^ 2 :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hf.dist_eq, dist_eq_norm]
    rw [sum_norm_sub_eq_centroid hm, sum_norm_sub_eq_centroid hm] at hsum_eq
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hgi : g i = i := hdist (by nlinarith)
    rw [hg_spec, hgi]
  funext y
  have horth : ∀ v ∈ vectorSpan ℝ (Set.range a), ⟪v, f y - y⟫ = 0 := by
    intro v hv; rw [vectorSpan_def] at hv
    induction hv using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      have hdi : ‖f y - a i‖ ^ 2 = ‖y - a i‖ ^ 2 := by
        conv_lhs => rw [← dist_eq_norm, ← hfix i, hf.dist_eq, dist_eq_norm]
      have hdj : ‖f y - a j‖ ^ 2 = ‖y - a j‖ ^ 2 := by
        conv_lhs => rw [← dist_eq_norm, ← hfix j, hf.dist_eq, dist_eq_norm]
      rw [norm_sub_sq_real, norm_sub_sq_real] at hdi hdj
      dsimp only
      rw [vsub_eq_sub, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_comm (f y) (a i), real_inner_comm y (a i),
        real_inner_comm (f y) (a j), real_inner_comm y (a j)]
      linarith
    | zero => simp
    | add _ _ _ _ hx hy => simp [inner_add_left, hx, hy]
    | smul _ _ _ hx => simp [inner_smul_left, hx]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth (f y - y)
    ((AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ _ _ hspan) ▸ Submodule.mem_top)))

private lemma no_isometry_of_toEuclidZ {m n : ℕ} (hm : 0 < m) {s : ℤ} (hs : (s : ℝ) ≠ 0)
    {z : Fin m → Fin n → ℤ} (hspan : affineSpan ℝ (Set.range (toEuclidZ s z)) = ⊤)
    (hdist : ∀ i j : Fin m, i < j → sqDistToCentroidZ z i ≠ sqDistToCentroidZ z j) :
    ∀ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Isometry f → f '' Set.range (toEuclidZ s z) ⊆ Set.range (toEuclidZ s z) → f = id := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hms : ((m : ℝ) * (s : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hm0 hs)
  refine fun f hf himg ↦
    no_nontrivial_isometry_of_distinct_centroid_dist hm hspan (fun i j hij ↦ ?_) hf himg
  dsimp only at hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso; apply hdist i j hlt
    rw [← sqDistToCentroidZ_cast hm0 hs z i, ← sqDistToCentroidZ_cast hm0 hs z j] at hij
    exact Int.cast_injective ((div_left_inj₀ hms).mp hij)
  · rfl
  · exfalso; apply hdist j i hgt
    rw [← sqDistToCentroidZ_cast hm0 hs z i, ← sqDistToCentroidZ_cast hm0 hs z j] at hij
    exact Int.cast_injective ((div_left_inj₀ hms).mp hij.symm)

/-! ### Section 4, Example  -/

/-- User position `x = (0, 15)` in . -/
def exFiveX : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 15]

theorem exFiveX_def : exFiveX = WithLp.toLp 2 ![0, 15] := by unfold exFiveX; rfl

/-- Second focus `x' = (0, -15)` in . -/
def exFiveX' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -15]

theorem exFiveX'_def : exFiveX' = WithLp.toLp 2 ![0, -15] := by unfold exFiveX'; rfl

private def exFiveZ : Fin 5 → Fin 2 → ℤ :=
  ![![-1152, 936], ![-256, 408], ![-108, 369], ![360, 450], ![640, 600]]

/-- Five exact rational satellite positions in . -/
def exFiveA : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![-144 / 5, 117 / 5], WithLp.toLp 2 ![-32 / 5, 51 / 5],
    WithLp.toLp 2 ![-27 / 10, 369 / 40], WithLp.toLp 2 ![9, 45 / 4],
    WithLp.toLp 2 ![16, 15]]

theorem exFiveA_def : exFiveA = ![WithLp.toLp 2 ![-144 / 5, 117 / 5],
    WithLp.toLp 2 ![-32 / 5, 51 / 5], WithLp.toLp 2 ![-27 / 10, 369 / 40],
    WithLp.toLp 2 ![9, 45 / 4], WithLp.toLp 2 ![16, 15]] := by unfold exFiveA; rfl

private lemma exFiveZ_eq : toEuclidZ 40 exFiveZ = exFiveA := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toEuclidZ_apply, exFiveA_def, exFiveZ] <;> norm_num

private lemma exFive_not_collinear :
    ¬ Collinear ℝ (focusQuadricSet exFiveX (WithLp.toLp 2 ![0, 5 / 3]) 9) := by
  refine (not_collinear_focusQuadricSet_iff (by norm_num)).mpr (Or.inl ?_)
  rw [exFiveX_def, inner_fin2]; dsimp; norm_num

/-- Hyperbola `Q` (`16 y^2 - 9 x^2 = 1296`, `e = 5/3`, `d = 18`) in . -/
def exFiveHyperbola : FocusQuadric 2 :=
  FocusQuadric.mk exFiveX (WithLp.toLp 2 ![0, 5 / 3]) 9 exFive_not_collinear

private lemma exFive_distX :
    ∀ i : Fin 5, ‖exFiveA i - exFiveX‖ = ![30, 8, 51 / 8, 39 / 4, 16] i := fun i ↦
  norm_sub_fin2_eq (by fin_cases i <;> dsimp <;> norm_num)
    (by rw [exFiveA_def, exFiveX_def]; fin_cases i <;> dsimp <;> norm_num)

/-- Exact rational distances from `exFiveX`, `exFiveX'`, and `exFiveA` in . -/
theorem example_exFive_distances :
    ‖exFiveX' - exFiveX‖ = 30 ∧
      (‖exFiveA 0 - exFiveX‖ = 30 ∧ ‖exFiveA 1 - exFiveX‖ = 8 ∧
        ‖exFiveA 2 - exFiveX‖ = 51 / 8 ∧ ‖exFiveA 3 - exFiveX‖ = 39 / 4 ∧
        ‖exFiveA 4 - exFiveX‖ = 16) ∧
      (‖exFiveA 0 - exFiveX'‖ = 48 ∧ ‖exFiveA 1 - exFiveX'‖ = 26 ∧
        ‖exFiveA 2 - exFiveX'‖ = 195 / 8 ∧ ‖exFiveA 3 - exFiveX'‖ = 111 / 4 ∧
        ‖exFiveA 4 - exFiveX'‖ = 34) ∧
      ∀ i : Fin 5, ‖exFiveA i - exFiveX'‖ = ‖exFiveA i - exFiveX‖ + 18 := by
  have he : ∀ i : Fin 5, ‖exFiveA i - exFiveX'‖ = ![48, 26, 195 / 8, 111 / 4, 34] i := fun i ↦
    norm_sub_fin2_eq (by fin_cases i <;> dsimp <;> norm_num)
      (by rw [exFiveA_def, exFiveX'_def]; fin_cases i <;> dsimp <;> norm_num)
  refine ⟨norm_sub_fin2_eq (by norm_num) (by rw [exFiveX'_def, exFiveX_def]; dsimp; norm_num),
    ⟨exFive_distX 0, exFive_distX 1, exFive_distX 2, exFive_distX 3, exFive_distX 4⟩,
    ⟨he 0, he 1, he 2, he 3, he 4⟩, fun i ↦ ?_⟩
  rw [he i, exFive_distX i]; fin_cases i <;> dsimp <;> norm_num

/-- Hyperbola equation, sheet membership, and sheet distance `d = 18` in . -/
theorem example_exFive_hyperbola :
    exFiveHyperbola.IsHyperboloidOfRevolution ∧
      exFiveHyperbola.eccentricity = 5 / 3 ∧
      exFiveHyperbola.semilatusRectum = 16 ∧
      exFiveHyperbola.focus = exFiveX ∧
      exFiveHyperbola.otherFocus = exFiveX' ∧
      (∀ P : EuclideanSpace ℝ (Fin 2),
        P ∈ exFiveHyperbola.pointSet ↔ 16 * P 1 ^ 2 - 9 * P 0 ^ 2 = 1296) ∧
      (∀ i : Fin 5, exFiveA i ∈ posSheet exFiveX (WithLp.toLp 2 ![0, 5 / 3]) 9) ∧
      (∃ S, exFiveHyperbola.IsSheet S ∧ ∀ i, exFiveA i ∈ S) ∧
      setDistance (posSheet exFiveX (WithLp.toLp 2 ![0, 5 / 3]) 9)
        (negSheet exFiveX (WithLp.toLp 2 ![0, 5 / 3]) 9) = 18 := by
  have hecc : ‖WithLp.toLp 2 ![(0 : ℝ), 5 / 3]‖ = 5 / 3 :=
    norm_fin2_eq (by norm_num) (by dsimp; norm_num)
  have hl : ⟪WithLp.toLp 2 ![(0 : ℝ), 5 / 3], exFiveX⟫ - (9 : ℝ) = 16 := by
    rw [exFiveX_def, inner_fin2]; dsimp; norm_num
  have hpos : ∀ i : Fin 5, exFiveA i ∈ posSheet exFiveX (WithLp.toLp 2 ![0, 5 / 3]) 9 := fun i ↦ by
    rw [mem_posSheet, exFive_distX i, inner_fin2, exFiveA_def]; fin_cases i <;> dsimp <;> norm_num
  refine ⟨by unfold exFiveHyperbola; rw [FocusQuadric.isHyperboloidOfRevolution_iff,
      FocusQuadric.eccentricity_mk, FocusQuadric.semilatusRectum_mk, hecc, hl]; norm_num,
    by unfold exFiveHyperbola; rw [FocusQuadric.eccentricity_mk, hecc],
    by unfold exFiveHyperbola; rw [FocusQuadric.semilatusRectum_mk, hl]; norm_num,
    by unfold exFiveHyperbola; rfl,
    by unfold exFiveHyperbola; rw [FocusQuadric.otherFocus_mk, otherFocus_def, hecc, hl,
      exFiveX_def, exFiveX'_def]; ext k; fin_cases k <;> dsimp <;> norm_num,
    fun P ↦ by
      unfold exFiveHyperbola
      rw [FocusQuadric.pointSet_mk, mem_focusQuadricSet,
        ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, real_norm_sq_fin2, exFiveX_def,
        inner_fin2]; dsimp; constructor <;> intro h <;> linarith,
    hpos, exists_isSheet_pos (hnc := exFive_not_collinear) (by norm_num) hpos,
    by rw [setDistance_hyperboloid_sheets (by rw [hecc]; norm_num) (by rw [hl]; norm_num),
         hecc, hl]; norm_num⟩

/-- General position of both `exFiveA` and `tupleWithUser exFiveX exFiveA` in . -/
theorem example_exFive_generalPosition :
    InLinearGeneralPosition exFiveA ∧
      EuclideanSpace.InGeneralPosition exFiveA ∧
      InLinearGeneralPosition (tupleWithUser exFiveX exFiveA) ∧
      EuclideanSpace.InGeneralPosition (tupleWithUser exFiveX exFiveA) ∧
      (¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, exFiveA i ∈ H) := by
  let zWith : Fin 6 → Fin 2 → ℤ :=
    ![![0, 600], ![-1152, 936], ![-256, 408], ![-108, 369], ![360, 450], ![640, 600]]
  have hqWith : toEuclidZ 40 zWith = tupleWithUser exFiveX exFiveA := by
    ext i j
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · rw [tupleWithUser_zero, exFiveX_def]
      fin_cases j
      · simp [toEuclidZ_apply, zWith]
      · simp [toEuclidZ_apply, zWith]; norm_num
    · rw [tupleWithUser_succ, exFiveA_def]
      fin_cases i <;> fin_cases j <;> simp [toEuclidZ_apply, zWith] <;> norm_num
  have hgp_with : EuclideanSpace.InGeneralPosition (tupleWithUser exFiveX exFiveA) := by
    rw [← hqWith]
    exact inGeneralPosition_fin2_of_det3Z (by norm_num) (by norm_num) zWith (by decide)
  have hgp : EuclideanSpace.InGeneralPosition exFiveA := by
    have hcomp : tupleWithUser exFiveX exFiveA ∘ Fin.succ = exFiveA :=
      funext fun i ↦ tupleWithUser_succ exFiveX exFiveA i
    rw [← hcomp]; exact hgp_with.comp_injective (Fin.succ_injective 5)
  exact ⟨(inLinearGeneralPosition_iff_inGeneralPosition _).mpr hgp, hgp,
    (inLinearGeneralPosition_iff_inGeneralPosition _).mpr hgp_with, hgp_with,
    not_mem_affineHyperplane_of_inGeneralPosition (by norm_num) (by norm_num) hgp⟩

/-- Nonuniqueness in : `(t - 18, exFiveX')` is a distinct second solution. -/
theorem example_exFive_nonunique (t : ℝ) :
    exFiveX' ≠ exFiveX ∧
      (t - 18, exFiveX') ≠ (t, exFiveX) ∧
      IsBasicSolution exFiveA (setupTimes exFiveA exFiveX t) (t - 18, exFiveX') ∧
      {sol | IsBasicSolution exFiveA (setupTimes exFiveA exFiveX t) sol} =
        {(t, exFiveX), (t - 18, exFiveX')} ∧
      {sol | IsBasicSolution exFiveA (setupTimes exFiveA exFiveX t) sol}.ncard = 2 := by
  have hhyp := example_exFive_hyperbola
  obtain ⟨heq, hcard⟩ := basicSolutions_eq_pair_of_hyperboloid (by norm_num)
    example_exFive_generalPosition.2.2.2.2 (by norm_num) example_exFive_distances.2.2.2 hhyp.1
    hhyp.2.2.2.1 hhyp.2.2.2.2.2.2.2.1 t
  have hxne : exFiveX' ≠ exFiveX := fun h ↦ by
    have h1 := congr_fun (congr_arg WithLp.ofLp h) 1
    rw [exFiveX'_def, exFiveX_def] at h1; dsimp at h1; norm_num at h1
  exact ⟨hxne, fun h ↦ hxne (congrArg Prod.snd h),
    by rw [← Set.mem_ofPred_eq (p := fun sol ↦
         IsBasicSolution exFiveA (setupTimes exFiveA exFiveX t) sol), heq]; simp,
    heq, hcard⟩

/-- Symmetry-freeness of `exFiveA`: no non-identity Euclidean isometry preserves `exFiveA`. -/
theorem example_exFive_no_nontrivial_isometry :
    ∀ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Isometry f → f '' Set.range exFiveA ⊆ Set.range exFiveA → f = id := by
  have hspan : affineSpan ℝ (Set.range (toEuclidZ 40 exFiveZ)) = ⊤ := by
    rw [exFiveZ_eq]
    exact (not_mem_affineHyperplane_iff_affineSpan_eq_top (by norm_num) exFiveA).mp
      example_exFive_generalPosition.2.2.2.2
  simpa only [exFiveZ_eq] using
    no_isometry_of_toEuclidZ (by norm_num) (by norm_num) hspan (by decide)

/-- Dropping any one of the five points in `exFiveA` still gives a 4-point counterexample to
Hou (2022) in dimension 2. -/
theorem example_exFive_subset4_counterexample (k : Fin 5) :
    let sub : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ exFiveA (k.succAbove i)
    InLinearGeneralPosition sub ∧
      EuclideanSpace.InGeneralPosition sub ∧
      (¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, sub i ∈ H) ∧
      (∀ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        Isometry f → f '' Set.range sub ⊆ Set.range sub → f = id) ∧
      ∀ t : ℝ,
        {sol | IsBasicSolution sub (setupTimes sub exFiveX t) sol} =
            {(t, exFiveX), (t - 18, exFiveX')} ∧
          {sol | IsBasicSolution sub (setupTimes sub exFiveX t) sol}.ncard = 2 := by
  dsimp only
  let subZ : Fin 4 → Fin 2 → ℤ := fun i ↦ exFiveZ (k.succAbove i)
  have hsubZ : toEuclidZ 40 subZ = fun i ↦ exFiveA (k.succAbove i) := by
    ext i j; simp [toEuclidZ_apply, subZ, ← exFiveZ_eq]
  have hgp : EuclideanSpace.InGeneralPosition (fun i ↦ exFiveA (k.succAbove i)) :=
    example_exFive_generalPosition.2.1.comp_injective Fin.succAbove_right_injective
  have hnh := not_mem_affineHyperplane_of_inGeneralPosition (by norm_num) (by norm_num) hgp
  have hspan : affineSpan ℝ (Set.range (toEuclidZ 40 subZ)) = ⊤ := by
    rw [hsubZ]; exact (not_mem_affineHyperplane_iff_affineSpan_eq_top (by norm_num) _).mp hnh
  have hdist : ∀ k₀ : Fin 5, ∀ i j : Fin 4, i < j →
      sqDistToCentroidZ (fun r ↦ exFiveZ (k₀.succAbove r)) i ≠
        sqDistToCentroidZ (fun r ↦ exFiveZ (k₀.succAbove r)) j := by decide
  have hisom := no_isometry_of_toEuclidZ (by norm_num) (by norm_num) hspan (hdist k)
  rw [hsubZ] at hisom
  obtain ⟨S, hSQ, haS⟩ := example_exFive_hyperbola.2.2.2.2.2.2.2.1
  exact ⟨(inLinearGeneralPosition_iff_inGeneralPosition _).mpr hgp, hgp, hnh, hisom, fun t ↦
    basicSolutions_eq_pair_of_hyperboloid (by norm_num) hnh (by norm_num)
      (fun i ↦ example_exFive_distances.2.2.2 (k.succAbove i)) example_exFive_hyperbola.1
      example_exFive_hyperbola.2.2.2.1 ⟨S, hSQ, fun i ↦ haS (k.succAbove i)⟩ t⟩

/-! ### Section 4, Example  -/

/-- User position `x = (0, 0, 15)` in . -/
def ex3DX : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 15]

theorem ex3DX_def : ex3DX = WithLp.toLp 2 ![0, 0, 15] := by unfold ex3DX; rfl

/-- Second focus `x' = (0, 0, -15)` in . -/
def ex3DX' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -15]

theorem ex3DX'_def : ex3DX' = WithLp.toLp 2 ![0, 0, -15] := by unfold ex3DX'; rfl

private def ex3DZ : Fin 7 → Fin 3 → ℤ :=
  ![![0, 0, 45], ![-144, 0, 117], ![0, -144, 117], ![32, 0, 51], ![0, -32, 51],
    ![48, -64, 75], ![48, 64, 75]]

/-- Seven exact rational satellite positions `a₀, a₁', a₁'', a₂', a₂'', a₅', a₅''`. -/
def ex3DA : Fin 7 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![0, 0, 9], WithLp.toLp 2 ![-144 / 5, 0, 117 / 5],
    WithLp.toLp 2 ![0, -144 / 5, 117 / 5], WithLp.toLp 2 ![32 / 5, 0, 51 / 5],
    WithLp.toLp 2 ![0, -32 / 5, 51 / 5], WithLp.toLp 2 ![48 / 5, -64 / 5, 15],
    WithLp.toLp 2 ![48 / 5, 64 / 5, 15]]

theorem ex3DA_def : ex3DA = ![WithLp.toLp 2 ![0, 0, 9], WithLp.toLp 2 ![-144 / 5, 0, 117 / 5],
    WithLp.toLp 2 ![0, -144 / 5, 117 / 5], WithLp.toLp 2 ![32 / 5, 0, 51 / 5],
    WithLp.toLp 2 ![0, -32 / 5, 51 / 5], WithLp.toLp 2 ![48 / 5, -64 / 5, 15],
    WithLp.toLp 2 ![48 / 5, 64 / 5, 15]] := by unfold ex3DA; rfl

private lemma ex3DZ_eq : toEuclidZ 5 ex3DZ = ex3DA := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toEuclidZ_apply, ex3DA_def, ex3DZ] <;> norm_num

private lemma ex3D_not_collinear :
    ¬ Collinear ℝ (focusQuadricSet ex3DX (WithLp.toLp 2 ![0, 0, 5 / 3]) 9) := by
  refine (not_collinear_focusQuadricSet_iff (by norm_num)).mpr (Or.inl ?_)
  rw [ex3DX_def, inner_fin3]; dsimp; norm_num

/-- Hyperboloid of revolution `Q` in . -/
def ex3DHyperboloid : FocusQuadric 3 :=
  FocusQuadric.mk ex3DX (WithLp.toLp 2 ![0, 0, 5 / 3]) 9 ex3D_not_collinear

private lemma ex3D_distX :
    ∀ i : Fin 7, ‖ex3DA i - ex3DX‖ = ![6, 30, 30, 8, 8, 16, 16] i := fun i ↦
  norm_sub_fin3_eq (by fin_cases i <;> dsimp <;> norm_num)
    (by rw [ex3DA_def, ex3DX_def]; fin_cases i <;> dsimp <;> norm_num)

/-- Exact distances to `ex3DX` and `ex3DX'` in . -/
theorem example_ex3D_distances :
    ‖ex3DX' - ex3DX‖ = 30 ∧
      (‖ex3DA 0 - ex3DX‖ = 6 ∧ ‖ex3DA 1 - ex3DX‖ = 30 ∧ ‖ex3DA 2 - ex3DX‖ = 30 ∧
        ‖ex3DA 3 - ex3DX‖ = 8 ∧ ‖ex3DA 4 - ex3DX‖ = 8 ∧ ‖ex3DA 5 - ex3DX‖ = 16 ∧
        ‖ex3DA 6 - ex3DX‖ = 16) ∧
      (‖ex3DA 0 - ex3DX'‖ = 24 ∧ ‖ex3DA 1 - ex3DX'‖ = 48 ∧ ‖ex3DA 2 - ex3DX'‖ = 48 ∧
        ‖ex3DA 3 - ex3DX'‖ = 26 ∧ ‖ex3DA 4 - ex3DX'‖ = 26 ∧ ‖ex3DA 5 - ex3DX'‖ = 34 ∧
        ‖ex3DA 6 - ex3DX'‖ = 34) ∧
      ∀ i : Fin 7, ‖ex3DA i - ex3DX'‖ = ‖ex3DA i - ex3DX‖ + 18 := by
  have he : ∀ i : Fin 7, ‖ex3DA i - ex3DX'‖ = ![24, 48, 48, 26, 26, 34, 34] i := fun i ↦
    norm_sub_fin3_eq (by fin_cases i <;> dsimp <;> norm_num)
      (by rw [ex3DA_def, ex3DX'_def]; fin_cases i <;> dsimp <;> norm_num)
  refine ⟨norm_sub_fin3_eq (by norm_num) (by rw [ex3DX'_def, ex3DX_def]; dsimp; norm_num),
    ⟨ex3D_distX 0, ex3D_distX 1, ex3D_distX 2, ex3D_distX 3, ex3D_distX 4, ex3D_distX 5,
      ex3D_distX 6⟩,
    ⟨he 0, he 1, he 2, he 3, he 4, he 5, he 6⟩, fun i ↦ ?_⟩
  rw [he i, ex3D_distX i]; fin_cases i <;> dsimp <;> norm_num

/-- Linear general position and non-coplanarity of the seven points `ex3DA` in . -/
theorem example_ex3D_generalPosition :
    InLinearGeneralPosition ex3DA ∧
      EuclideanSpace.InGeneralPosition ex3DA ∧
      (¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, ex3DA i ∈ H) := by
  have hgp : EuclideanSpace.InGeneralPosition ex3DA := by
    rw [← ex3DZ_eq]
    exact inGeneralPosition_fin3_of_det4Z (by norm_num) (by norm_num) ex3DZ (by decide)
  exact ⟨(inLinearGeneralPosition_iff_inGeneralPosition _).mpr hgp, hgp,
    not_mem_affineHyperplane_of_inGeneralPosition (by norm_num) (by norm_num) hgp⟩

/-- Hyperboloid sheet membership and nonuniqueness (`2` basic solutions for `m = 7`). -/
theorem example_ex3D_hyperboloid_nonunique :
    ex3DHyperboloid.IsHyperboloidOfRevolution ∧
      ex3DHyperboloid.eccentricity = 5 / 3 ∧
      ex3DHyperboloid.semilatusRectum = 16 ∧
      ex3DHyperboloid.focus = ex3DX ∧
      ex3DHyperboloid.otherFocus = ex3DX' ∧
      (∀ i : Fin 7, ex3DA i ∈ posSheet ex3DX (WithLp.toLp 2 ![0, 0, 5 / 3]) 9) ∧
      (∃ S, ex3DHyperboloid.IsSheet S ∧ ∀ i, ex3DA i ∈ S) ∧
      ∀ t : ℝ,
        (t - 18, ex3DX') ≠ (t, ex3DX) ∧
          {sol | IsBasicSolution ex3DA (setupTimes ex3DA ex3DX t) sol} =
            {(t, ex3DX), (t - 18, ex3DX')} ∧
          {sol | IsBasicSolution ex3DA (setupTimes ex3DA ex3DX t) sol}.ncard = 2 := by
  have hecc : ‖WithLp.toLp 2 ![(0 : ℝ), 0, 5 / 3]‖ = 5 / 3 :=
    norm_fin3_eq (by norm_num) (by dsimp; norm_num)
  have hl : ⟪WithLp.toLp 2 ![(0 : ℝ), 0, 5 / 3], ex3DX⟫ - (9 : ℝ) = 16 := by
    rw [ex3DX_def, inner_fin3]; dsimp; norm_num
  have hhyp : ex3DHyperboloid.IsHyperboloidOfRevolution := by
    unfold ex3DHyperboloid
    rw [FocusQuadric.isHyperboloidOfRevolution_iff, FocusQuadric.eccentricity_mk,
      FocusQuadric.semilatusRectum_mk, hecc, hl]; norm_num
  have hF : ex3DHyperboloid.focus = ex3DX := by unfold ex3DHyperboloid; rfl
  have hpos : ∀ i : Fin 7, ex3DA i ∈ posSheet ex3DX (WithLp.toLp 2 ![0, 0, 5 / 3]) 9 := fun i ↦ by
    rw [mem_posSheet, ex3D_distX i, inner_fin3, ex3DA_def]; fin_cases i <;> dsimp <;> norm_num
  have hS : ∃ S, ex3DHyperboloid.IsSheet S ∧ ∀ i, ex3DA i ∈ S :=
    exists_isSheet_pos (hnc := ex3D_not_collinear) (by norm_num) hpos
  refine ⟨hhyp, by unfold ex3DHyperboloid; rw [FocusQuadric.eccentricity_mk, hecc],
    by unfold ex3DHyperboloid; rw [FocusQuadric.semilatusRectum_mk, hl]; norm_num, hF,
    by unfold ex3DHyperboloid; rw [FocusQuadric.otherFocus_mk, otherFocus_def, hecc, hl,
         ex3DX_def, ex3DX'_def]; ext k; fin_cases k <;> dsimp <;> norm_num,
    hpos, hS, fun t ↦ ?_⟩
  obtain ⟨heq, hcard⟩ := basicSolutions_eq_pair_of_hyperboloid (by norm_num)
    example_ex3D_generalPosition.2.2 (by norm_num) example_ex3D_distances.2.2.2 hhyp hF hS t
  have hxne : ex3DX' ≠ ex3DX := fun h ↦ by
    have h2 := congr_fun (congr_arg WithLp.ofLp h) 2
    rw [ex3DX'_def, ex3DX_def] at h2; dsimp at h2; norm_num at h2
  exact ⟨fun h ↦ hxne (congrArg Prod.snd h), heq, hcard⟩

/-- Symmetry-freeness of `ex3DA`: all 7 distances to centroid are pairwise distinct. -/
theorem example_ex3D_no_nontrivial_isometry :
    ∀ f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      Isometry f → f '' Set.range ex3DA ⊆ Set.range ex3DA → f = id := by
  have hspan : affineSpan ℝ (Set.range (toEuclidZ 5 ex3DZ)) = ⊤ := by
    rw [ex3DZ_eq]
    exact (not_mem_affineHyperplane_iff_affineSpan_eq_top (by norm_num) ex3DA).mp
      example_ex3D_generalPosition.2.2
  simpa only [ex3DZ_eq] using
    no_isometry_of_toEuclidZ (by norm_num) (by norm_num) hspan (by decide)

/-- The 5-point subset `{a₀, a₁', a₁'', a₂', a₂''}` of `ex3DA` in . -/
def ex3DSub5 : Fin 5 → EuclideanSpace ℝ (Fin 3) := fun i ↦ ex3DA (Fin.castLE (by omega) i)

theorem ex3DSub5_def : ex3DSub5 = fun i ↦ ex3DA (Fin.castLE (by omega) i) := by
  unfold ex3DSub5; rfl

@[simp]
theorem ex3DSub5_apply (i : Fin 5) : ex3DSub5 i = ex3DA (Fin.castLE (by omega) i) := by
  unfold ex3DSub5; rfl

/-- Counterexample to Hou (2022) and Abel–Chaffee (1991, `m ≥ 6`) on `ex3DSub5`. -/
theorem example_ex3D_sub5_counterexample :
    InLinearGeneralPosition ex3DSub5 ∧
      EuclideanSpace.InGeneralPosition ex3DSub5 ∧
      (¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, ex3DSub5 i ∈ H) ∧
      (∀ f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        Isometry f → f '' Set.range ex3DSub5 ⊆ Set.range ex3DSub5 → f = id) ∧
      ∀ t : ℝ,
        {sol | IsBasicSolution ex3DSub5 (setupTimes ex3DSub5 ex3DX t) sol} =
            {(t, ex3DX), (t - 18, ex3DX')} ∧
          {sol | IsBasicSolution ex3DSub5 (setupTimes ex3DSub5 ex3DX t) sol}.ncard = 2 := by
  let subZ : Fin 5 → Fin 3 → ℤ := fun i ↦ ex3DZ (Fin.castLE (by omega) i)
  have hsubZ : toEuclidZ 5 subZ = ex3DSub5 := by
    ext i j; simp [toEuclidZ_apply, subZ, ex3DSub5_apply, ← ex3DZ_eq]
  have hgp : EuclideanSpace.InGeneralPosition ex3DSub5 :=
    example_ex3D_generalPosition.2.1.comp_injective (Fin.castLE_injective (by omega))
  have hnh := not_mem_affineHyperplane_of_inGeneralPosition (by norm_num) (by norm_num) hgp
  have hspan : affineSpan ℝ (Set.range (toEuclidZ 5 subZ)) = ⊤ := by
    rw [hsubZ]; exact (not_mem_affineHyperplane_iff_affineSpan_eq_top (by norm_num) _).mp hnh
  have hisom := no_isometry_of_toEuclidZ (by norm_num) (by norm_num) hspan (by decide)
  rw [hsubZ] at hisom
  obtain ⟨S, hSQ, haS⟩ := example_ex3D_hyperboloid_nonunique.2.2.2.2.2.2.1
  exact ⟨(inLinearGeneralPosition_iff_inGeneralPosition _).mpr hgp, hgp, hnh, hisom, fun t ↦
    basicSolutions_eq_pair_of_hyperboloid (by norm_num) hnh (by norm_num)
      (fun i ↦ example_ex3D_distances.2.2.2 (Fin.castLE (by omega) i))
      example_ex3D_hyperboloid_nonunique.1 example_ex3D_hyperboloid_nonunique.2.2.2.1
      ⟨S, hSQ, fun i ↦ haS (Fin.castLE (by omega) i)⟩ t⟩

/-- Convex hull counterexample to Abel–Chaffee (1991, p. 955) in . -/
theorem example_ex3D_convexHull :
    ex3DX =
        (14 / 54 : ℝ) • ex3DA 0 + (10 / 54 : ℝ) • ex3DA 1 + (15 / 54 : ℝ) • ex3DA 5 +
          (15 / 54 : ℝ) • ex3DA 6 ∧
      ex3DX ∈
        convexHull ℝ ({ex3DA 0, ex3DA 1, ex3DA 5, ex3DA 6} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      ex3DX ∈ convexHull ℝ (Set.range ex3DA) := by
  have hex :
      ex3DX =
        (14 / 54 : ℝ) • ex3DA 0 + (10 / 54 : ℝ) • ex3DA 1 + (15 / 54 : ℝ) • ex3DA 5 +
          (15 / 54 : ℝ) • ex3DA 6 := by
    ext k; fin_cases k <;>
      simp only [ex3DX_def, ex3DA_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      dsimp <;> norm_num
  let z : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![ex3DA 0, ex3DA 1, ex3DA 5, ex3DA 6]
  let w : Fin 4 → ℝ := ![14 / 54, 10 / 54, 15 / 54, 15 / 54]
  have hws1 : ∑ i ∈ (Finset.univ : Finset (Fin 4)), w i = 1 := by
    rw [Fin.sum_univ_four]; dsimp [w]; norm_num
  have hmem4 :
      ex3DX ∈
        convexHull ℝ ({ex3DA 0, ex3DA 1, ex3DA 5, ex3DA 6} : Set (EuclideanSpace ℝ (Fin 3))) := by
    have hcm : (Finset.univ : Finset (Fin 4)).centerMass w z = ex3DX := by
      rw [Finset.centerMass_eq_of_sum_1 _ z hws1, Fin.sum_univ_four, hex]; dsimp [w, z]
    exact hcm ▸ Finset.centerMass_mem_convexHull Finset.univ
      (fun i _ ↦ by fin_cases i <;> dsimp [w] <;> norm_num) (by linarith)
      (fun i _ ↦ by fin_cases i <;> simp [z])
  refine ⟨hex, hmem4, convexHull_mono (fun p hp ↦ ?_) hmem4⟩
  rcases hp with rfl | rfl | rfl | hp
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨5, rfl⟩
  · rw [Set.mem_singleton_iff.mp hp]; exact ⟨6, rfl⟩

/-! ### Section 4, Example  -/

private lemma not_all_mem_line {a : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H)
    (p v : EuclideanSpace ℝ (Fin 2)) (hmem : ∀ i : Fin 3, a i ∈ AffineSubspace.mk' p (ℝ ∙ v)) :
    False := by
  have hL_dim : Module.finrank ℝ (AffineSubspace.mk' p (ℝ ∙ v)).direction < 2 := by
    have hle1 : Module.finrank ℝ (ℝ ∙ v) ≤ 1 := by
      simpa using finrank_span_le_card ({v} : Set _)
    rw [AffineSubspace.direction_mk']; omega
  have hle : affineSpan ℝ (Set.range a) ≤ AffineSubspace.mk' p (ℝ ∙ v) :=
    affineSpan_le.mpr (Set.range_subset_iff.mpr hmem)
  rw [(not_mem_affineHyperplane_iff_affineSpan_eq_top (by norm_num) a).mp hnh, top_le_iff] at hle
  have hdir : (AffineSubspace.mk' p (ℝ ∙ v)).direction = ⊤ := by simp [hle]
  rw [hdir, finrank_top, finrank_euclideanSpace_fin] at hL_dim; omega

/-- General statement of : for `m ≤ n + 1`, `rank(A) < n + 2`; when
`m = n + 1` with `n ≥ 2` and non-coplanar `a`, `rank(A) = n + 1` and uniqueness is determined by
whether `Q` is a hyperboloid of revolution. -/
theorem example_exUnique_rank_and_characterization :
    (∀ {m n : ℕ}, m ≤ n + 1 →
      ∀ (a : Fin m → EuclideanSpace ℝ (Fin n)) (tObs : Fin m → ℝ),
        (matrixA a tObs).rank < n + 2) ∧
      ∀ {n : ℕ}, 2 ≤ n →
        ∀ {a : Fin (n + 1) → EuclideanSpace ℝ (Fin n)},
          (¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H) →
          ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
            (matrixA a (setupTimes a x t)).rank = n + 1 ∧
              (∃! Q : FocusQuadric n, Q.focus = x ∧ ∃ S, Q.IsSheet S ∧ ∀ i, a i ∈ S) ∧
              ∀ Q : FocusQuadric n, Q.focus = x → (∃ S, Q.IsSheet S ∧ ∀ i, a i ∈ S) →
                ({sol | IsBasicSolution a (setupTimes a x t) sol}.ncard = 2 ↔
                    Q.IsHyperboloidOfRevolution) ∧
                  ({sol | IsBasicSolution a (setupTimes a x t) sol} = {(t, x)} ↔
                    ¬ Q.IsHyperboloidOfRevolution) := by
  refine ⟨fun {m n} hm a tObs ↦ ?_, fun {n} hn a hnh x t ↦ ?_⟩
  · have hle : (matrixA a tObs).rank ≤ m := by
      simpa [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using
        Submodule.finrank_le (LinearMap.range (matrixA a tObs).mulVecLin)
    omega
  · have hB : (matrixB a).rank = n + 1 :=
      (not_mem_affineHyperplane_iff_matrixB_rank (by omega) a).mp hnh
    have hle1 : n + 1 ≤ (matrixA a (setupTimes a x t)).rank := by
      have h := rank_matrixB_le_rank_matrixA a (setupTimes a x t); omega
    have hle2 : (matrixA a (setupTimes a x t)).rank ≤ n + 1 := by
      simpa [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using
        Submodule.finrank_le (LinearMap.range (matrixA a (setupTimes a x t)).mulVecLin)
    refine ⟨by omega, theorem_tUnique_partA_unique hn hnh x t (by omega), fun Q hF hS ↦
      ⟨(theorem_tUnique_partD hn hnh x t hF hS).1.symm, ?_⟩⟩
    rw [← (theorem_tUnique hn hnh x t).2]
    refine ⟨fun hnot hhyp ↦ hnot ⟨Q, hhyp, hF, hS⟩, fun hnot ⟨Q', hQ'hyp, hQ'F, hQ'S⟩ ↦ ?_⟩
    exact hnot ((theorem_tUnique_partA_unique hn hnh x t (by omega)).unique ⟨hQ'F, hQ'S⟩
      ⟨hF, hS⟩ ▸ hQ'hyp)

/-- Cone-ray locus in `ℝ^2`: for any pair `i ≠ j` of the three satellites
and `s > 0`, on the exterior ray `x = a i - s • (a j - a i)`, all three satellites lie on a cone
of revolution with vertex `x`, giving `quadDiscriminant = 0` and a unique solution. -/
theorem example_exUnique_exterior_ray_cone_pair (a : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ r, a r ∈ H) {i j : Fin 3} (hij : i ≠ j)
    {s : ℝ} (hs : 0 < s) :
    let x := a i - s • (a j - a i)
    (∃ Q : FocusQuadric 2, Q.IsConeOfRevolution ∧ Q.focus = x ∧ ∃ S, Q.IsSheet S ∧ ∀ r, a r ∈ S) ∧
      ∀ t : ℝ,
        quadDiscriminant a (setupTimes a x t) = 0 ∧
          {sol | IsBasicSolution a (setupTimes a x t) sol} = {(t, x)} := by
  intro x
  let k : Fin 3 := if 0 ≠ i ∧ 0 ≠ j then 0 else if 1 ≠ i ∧ 1 ≠ j then 1 else 2
  have hk_ne : k ≠ i ∧ k ≠ j ∧ ∀ r : Fin 3, r = i ∨ r = j ∨ r = k := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (dsimp only [k]; decide)
  let v₁ := a j - a i; let v₂ := a k - x; let D : ℝ := v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ not_all_mem_line hnh (a i) (a k - a i) fun r ↦ by
    rw [AffineSubspace.mem_mk', vsub_eq_sub]
    rcases hk_ne.2.2 r with rfl | rfl | rfl
    · rw [sub_self]; exact Submodule.zero_mem _
    · rw [sub_eq_zero.mp h0, sub_self]; exact Submodule.zero_mem _
    · exact Submodule.mem_span_singleton_self _
  have hD_ne : D ≠ 0 := fun hD0 ↦ by
    have hdep : v₂ 0 • v₁ = v₁ 0 • v₂ ∧ v₂ 1 • v₁ = v₁ 1 • v₂ :=
      ⟨by ext c; fin_cases c <;> dsimp <;> linarith [hD0],
       by ext c; fin_cases c <;> dsimp <;> linarith [hD0]⟩
    obtain ⟨c, hc⟩ : ∃ c : ℝ, v₂ = c • v₁ := by
      by_cases h0 : v₁ 0 ≠ 0
      · exact ⟨v₂ 0 / v₁ 0, calc
          v₂ = ((v₁ 0)⁻¹ * v₁ 0) • v₂ := by rw [inv_mul_cancel₀ h0, one_smul]
          _ = (v₁ 0)⁻¹ • (v₁ 0 • v₂) := mul_smul _ _ _
          _ = (v₁ 0)⁻¹ • (v₂ 0 • v₁) := by rw [hdep.1]
          _ = (v₂ 0 / v₁ 0) • v₁ := by rw [smul_smul, div_eq_mul_inv, mul_comm]⟩
      · have h1 : v₁ 1 ≠ 0 := fun h1z ↦
          hv₁_ne (by ext c; fin_cases c <;> simp [not_ne_iff.mp h0, h1z])
        exact ⟨v₂ 1 / v₁ 1, calc
          v₂ = ((v₁ 1)⁻¹ * v₁ 1) • v₂ := by rw [inv_mul_cancel₀ h1, one_smul]
          _ = (v₁ 1)⁻¹ • (v₁ 1 • v₂) := mul_smul _ _ _
          _ = (v₁ 1)⁻¹ • (v₂ 1 • v₁) := by rw [hdep.2]
          _ = (v₂ 1 / v₁ 1) • v₁ := by rw [smul_smul, div_eq_mul_inv, mul_comm]⟩
    refine not_all_mem_line hnh x v₁ fun r ↦ ?_
    rw [AffineSubspace.mem_mk', vsub_eq_sub]
    rcases hk_ne.2.2 r with rfl | rfl | rfl
    · rw [show a r - x = s • v₁ by simp only [x, v₁]; module]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₁)
    · rw [show a r - x = (s + 1) • v₁ by simp only [x, v₁]; module]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₁)
    · change v₂ ∈ _; rw [hc]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₁)
  let u : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![(‖v₁‖ * v₂ 1 - v₁ 1 * ‖v₂‖) / D, (v₁ 0 * ‖v₂‖ - ‖v₁‖ * v₂ 0) / D]
  let α : ℝ := ⟪u, x⟫
  have huv₁ : ⟪u, v₁⟫ = ‖v₁‖ := by
    rw [inner_fin2]; dsimp [u]
    calc ((‖v₁‖ * v₂ 1 - v₁ 1 * ‖v₂‖) / D) * v₁ 0 + ((v₁ 0 * ‖v₂‖ - ‖v₁‖ * v₂ 0) / D) * v₁ 1
        = ‖v₁‖ * D / D := by dsimp only [D]; ring
      _ = ‖v₁‖ := mul_div_cancel_right₀ _ hD_ne
  have huv₂ : ⟪u, v₂⟫ = ‖v₂‖ := by
    rw [inner_fin2]; dsimp [u]
    calc ((‖v₁‖ * v₂ 1 - v₁ 1 * ‖v₂‖) / D) * v₂ 0 + ((v₁ 0 * ‖v₂‖ - ‖v₁‖ * v₂ 0) / D) * v₂ 1
        = ‖v₂‖ * D / D := by dsimp only [D]; ring
      _ = ‖v₂‖ := mul_div_cancel_right₀ _ hD_ne
  have hu_ge : 1 ≤ ‖u‖ := by
    have hcs := le_trans (le_abs_self ⟪u, v₁⟫) (abs_real_inner_le_norm u v₁)
    rw [huv₁] at hcs; have hv₁_pos : 0 < ‖v₁‖ := norm_pos_iff.mpr hv₁_ne; nlinarith
  have hu_gt : 1 < ‖u‖ := lt_of_le_of_ne hu_ge fun hu1 ↦ by
    have hu_eq1 : ‖u‖ = 1 := hu1.symm
    have hmul (w : EuclideanSpace ℝ (Fin 2)) (hw : ⟪u, w⟫ = ‖w‖) : w = ‖w‖ • u := by
      have heq : ‖w - ‖w‖ • u‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hu_eq1,
          mul_one, real_inner_smul_right, real_inner_comm u w, hw]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp heq))
    apply hD_ne; dsimp only [D]; rw [hmul v₁ huv₁, hmul v₂ huv₂]
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  have hnc : ¬ Collinear ℝ (focusQuadricSet x u α) :=
    (not_collinear_focusQuadricSet_iff (by norm_num)).mpr (Or.inr hu_gt)
  have hcone : (FocusQuadric.mk x u α hnc).IsConeOfRevolution := by
    rw [FocusQuadric.isConeOfRevolution_iff, FocusQuadric.eccentricity_mk,
      FocusQuadric.semilatusRectum_mk]; exact ⟨hu_gt, by simp [α]⟩
  have ha_pos : ∀ r : Fin 3, a r ∈ posSheet x u α := fun r ↦ by
    rw [mem_posSheet, show ⟪u, a r⟫ - α = ⟪u, a r - x⟫ by simp [α, inner_sub_right]]
    rcases hk_ne.2.2 r with rfl | rfl | rfl
    · rw [show a r - x = s • v₁ by simp only [x, v₁]; module, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs, real_inner_smul_right, huv₁]
    · rw [show a r - x = (s + 1) • v₁ by simp only [x, v₁]; module, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith), real_inner_smul_right, huv₁]
    · exact huv₂.symm
  have hS := exists_isSheet_pos (hnc := hnc) (by norm_num) ha_pos
  refine ⟨⟨FocusQuadric.mk x u α hnc, hcone, rfl, hS⟩, fun t ↦ ?_⟩
  have he := theorem_tUnique_partE (by norm_num) hnh x t rfl hS
  exact ⟨he.1.mp hcone, (he.2 hcone).2.2⟩

/-- Cone-ray locus in `ℝ^2`: on any exterior ray `x = a₀ - s • (a₁ - a₀)`
(`s > 0`), `a₀, a₁, a₂` lie on a cone of revolution with vertex `x`, giving a unique solution. -/
theorem example_exUnique_exterior_ray_cone (a : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H) {s : ℝ} (hs : 0 < s) :
    let x := a 0 - s • (a 1 - a 0)
    (∃ Q : FocusQuadric 2, Q.IsConeOfRevolution ∧ Q.focus = x ∧ ∃ S, Q.IsSheet S ∧ ∀ i, a i ∈ S) ∧
      ∀ t : ℝ,
        quadDiscriminant a (setupTimes a x t) = 0 ∧
          {sol | IsBasicSolution a (setupTimes a x t) sol} = {(t, x)} :=
  example_exUnique_exterior_ray_cone_pair a hnh (by decide : (0 : Fin 3) ≠ 1) hs

/-- First 2D `m = 3` configuration from  (`GPS_Unique1`). -/
def exUniquePoints : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![19 / 5, 23 / 10], WithLp.toLp 2 ![33 / 5, 5],
    WithLp.toLp 2 ![38 / 5, 21 / 10]]

theorem exUniquePoints_def : exUniquePoints = ![WithLp.toLp 2 ![19 / 5, 23 / 10],
    WithLp.toLp 2 ![33 / 5, 5], WithLp.toLp 2 ![38 / 5, 21 / 10]] := by
  unfold exUniquePoints; rfl

/-- Non-coplanarity, linear general position, and exterior-ray cone uniqueness for
`exUniquePoints` (, , `GPS_Unique1`). -/
theorem example_exUnique_gps1_cone_ray {s : ℝ} (hs : 0 < s) :
    let x := exUniquePoints 0 - s • (exUniquePoints 1 - exUniquePoints 0)
    (¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, exUniquePoints i ∈ H) ∧
      InLinearGeneralPosition exUniquePoints ∧
      EuclideanSpace.InGeneralPosition exUniquePoints ∧
      (∃ Q : FocusQuadric 2, Q.IsConeOfRevolution ∧ Q.focus = x ∧
        ∃ S, Q.IsSheet S ∧ ∀ i, exUniquePoints i ∈ S) ∧
      ∀ t : ℝ,
        quadDiscriminant exUniquePoints (setupTimes exUniquePoints x t) = 0 ∧
          {sol | IsBasicSolution exUniquePoints (setupTimes exUniquePoints x t) sol} =
            {(t, x)} := by
  let z : Fin 3 → Fin 2 → ℤ := ![![38, 23], ![66, 50], ![76, 21]]
  have hq : toEuclidZ 10 z = exUniquePoints := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toEuclidZ_apply, exUniquePoints_def, z] <;> norm_num
  have hgp : EuclideanSpace.InGeneralPosition exUniquePoints := by
    rw [← hq]; exact inGeneralPosition_fin2_of_det3Z (by norm_num) (by norm_num) z (by decide)
  have hnh := not_mem_affineHyperplane_of_inGeneralPosition (by norm_num) (by norm_num) hgp
  obtain ⟨hQ, huniq⟩ := example_exUnique_exterior_ray_cone exUniquePoints hnh hs
  exact ⟨hnh, (inLinearGeneralPosition_iff_inGeneralPosition _).mpr hgp, hgp, hQ, huniq⟩

/-- Second 2D `m = 3` configuration from  (`GPS_Unique2`). -/
def exUniquePoints2 : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![119 / 25, 173 / 50], WithLp.toLp 2 ![211 / 50, 47 / 10],
    WithLp.toLp 2 ![133 / 25, 191 / 25]]

theorem exUniquePoints2_def : exUniquePoints2 = ![WithLp.toLp 2 ![119 / 25, 173 / 50],
    WithLp.toLp 2 ![211 / 50, 47 / 10], WithLp.toLp 2 ![133 / 25, 191 / 25]] := by
  unfold exUniquePoints2; rfl

/-- Non-coplanarity, linear general position, and exterior-ray cone uniqueness for all six
exterior rays of `exUniquePoints2` (, , `GPS_Unique2`). -/
theorem example_exUnique_gps2_cone_ray {i j : Fin 3} (hij : i ≠ j) {s : ℝ} (hs : 0 < s) :
    let x := exUniquePoints2 i - s • (exUniquePoints2 j - exUniquePoints2 i)
    (¬ ∃ H, IsAffineHyperplane H ∧ ∀ r, exUniquePoints2 r ∈ H) ∧
      InLinearGeneralPosition exUniquePoints2 ∧
      EuclideanSpace.InGeneralPosition exUniquePoints2 ∧
      (∃ Q : FocusQuadric 2, Q.IsConeOfRevolution ∧ Q.focus = x ∧
        ∃ S, Q.IsSheet S ∧ ∀ r, exUniquePoints2 r ∈ S) ∧
      ∀ t : ℝ,
        quadDiscriminant exUniquePoints2 (setupTimes exUniquePoints2 x t) = 0 ∧
          {sol | IsBasicSolution exUniquePoints2 (setupTimes exUniquePoints2 x t) sol} =
            {(t, x)} := by
  let z : Fin 3 → Fin 2 → ℤ := ![![238, 173], ![211, 235], ![266, 382]]
  have hq : toEuclidZ 50 z = exUniquePoints2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toEuclidZ_apply, exUniquePoints2_def, z] <;> norm_num
  have hgp : EuclideanSpace.InGeneralPosition exUniquePoints2 := by
    rw [← hq]; exact inGeneralPosition_fin2_of_det3Z (by norm_num) (by norm_num) z (by decide)
  have hnh := not_mem_affineHyperplane_of_inGeneralPosition (by norm_num) (by norm_num) hgp
  obtain ⟨hQ, huniq⟩ := example_exUnique_exterior_ray_cone_pair exUniquePoints2 hnh hij hs
  exact ⟨hnh, (inLinearGeneralPosition_iff_inGeneralPosition _).mpr hgp, hgp, hQ, huniq⟩

/-- Third 2D `m = 3` configuration from  (`GPS_Unique3`). -/
def exUniquePoints3 : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![37 / 10, 133 / 25], WithLp.toLp 2 ![23 / 5, 91 / 25],
    WithLp.toLp 2 ![31 / 10, 377 / 50]]

theorem exUniquePoints3_def : exUniquePoints3 = ![WithLp.toLp 2 ![37 / 10, 133 / 25],
    WithLp.toLp 2 ![23 / 5, 91 / 25], WithLp.toLp 2 ![31 / 10, 377 / 50]] := by
  unfold exUniquePoints3; rfl

/-- Non-coplanarity, linear general position, and exterior-ray cone uniqueness for all six
exterior rays of `exUniquePoints3` (, , `GPS_Unique3`). -/
theorem example_exUnique_gps3_cone_ray {i j : Fin 3} (hij : i ≠ j) {s : ℝ} (hs : 0 < s) :
    let x := exUniquePoints3 i - s • (exUniquePoints3 j - exUniquePoints3 i)
    (¬ ∃ H, IsAffineHyperplane H ∧ ∀ r, exUniquePoints3 r ∈ H) ∧
      InLinearGeneralPosition exUniquePoints3 ∧
      EuclideanSpace.InGeneralPosition exUniquePoints3 ∧
      (∃ Q : FocusQuadric 2, Q.IsConeOfRevolution ∧ Q.focus = x ∧
        ∃ S, Q.IsSheet S ∧ ∀ r, exUniquePoints3 r ∈ S) ∧
      ∀ t : ℝ,
        quadDiscriminant exUniquePoints3 (setupTimes exUniquePoints3 x t) = 0 ∧
          {sol | IsBasicSolution exUniquePoints3 (setupTimes exUniquePoints3 x t) sol} =
            {(t, x)} := by
  let z : Fin 3 → Fin 2 → ℤ := ![![185, 266], ![230, 182], ![155, 377]]
  have hq : toEuclidZ 50 z = exUniquePoints3 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toEuclidZ_apply, exUniquePoints3_def, z] <;> norm_num
  have hgp : EuclideanSpace.InGeneralPosition exUniquePoints3 := by
    rw [← hq]; exact inGeneralPosition_fin2_of_det3Z (by norm_num) (by norm_num) z (by decide)
  have hnh := not_mem_affineHyperplane_of_inGeneralPosition (by norm_num) (by norm_num) hgp
  obtain ⟨hQ, huniq⟩ := example_exUnique_exterior_ray_cone_pair exUniquePoints3 hnh hij hs
  exact ⟨hnh, (inLinearGeneralPosition_iff_inGeneralPosition _).mpr hgp, hgp, hQ, huniq⟩

end

end Papers.arxiv_2310_09261
