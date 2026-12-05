module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: R. Cavoretto, F. Dell'Accio, A. De Rossi,
F. Di Tommaso, N. Siar, A. Sommariva, and M. Vianello, "Numerical cubature on scattered data by
adaptive interpolation", arXiv:2307.07203 (v1), https://arxiv.org/abs/2307.07203. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2307_07203.MultinodeBounds

import PaperLib.NumericalAnalysis.Approximation.Shepard.Classical
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Jackson Compactness of Balls and Boxes, Benchmark Integrands, and Curved Domains

Jackson-type polynomial approximation theorems on closed Euclidean balls ($k_j = j$) and closed
$L^\infty$-hypercubes and planar rectangles ($k_j = j + 1$), together with the Section 3 benchmark
test functions ($f_1, f_2, f_3, f_4$) and curved nonstandard planar domains (circular lune and
asymmetric circular annulus) of Cavoretto et al. (`arXiv:2307.07203v1`).

## Main declarations

* **Jackson compactness (`Papers.arxiv_2307_07203`)**:
  `exists_bestUniformPolyError_closedBall_le`, `isJacksonCompactSet_closedBall`,
  `exists_bestUniformPolyError_closedInfCube_le`, `isJacksonCompactSet_closedInfCube`,
  `exists_bestUniformPolyError_planarBox_le`, `isJacksonCompactSet_planarBox`.
* **Section 3 benchmark integrands (`Papers.arxiv_2307_07203`)**: `frankeTest`,
  `contDiff_frankeTest`, `memCd1_frankeTest`, `glaubitzTest`, `glaubitzTest_pos`,
  `contDiff_glaubitzTest`, `memCd1_glaubitzTest`, `weightedDomainIntegral_glaubitzTest`,
  `unitSquareCenter`, `radialPowerTest3`, `radialPowerTest7`, `radialPowerTest3_eq_norm_pow`,
  `radialPowerTest7_eq_norm_pow`, `contDiff_radialPowerTest3`, `contDiff_radialPowerTest7`,
  `contDiffOn_radialPowerTest3_unitSquare`, `contDiffOn_radialPowerTest7_unitSquare`,
  `memCd1_one_radialPowerTest3`, `memCd1_two_radialPowerTest3`,
  `memCd1_five_radialPowerTest7`, `memCd1_six_radialPowerTest7`,
  `not_contDiffOn_three_radialPowerTest3`, `not_contDiffOn_seven_radialPowerTest7`.
* **Section 3 curved nonstandard domains (`Papers.arxiv_2307_07203`)**: `diskDifference`,
  `isCompact_diskDifference`, `IsCircularLuneDomain`, `IsCircularLuneDomain.interior_nonempty`,
  `IsAsymmetricAnnulusDomain`, `IsAsymmetricAnnulusDomain.interior_nonempty`,
  `benchmarkCircularLune`, `isCircularLuneDomain_benchmarkCircularLune`,
  `isCompact_benchmarkCircularLune`, `nonempty_interior_benchmarkCircularLune`,
  `not_convex_benchmarkCircularLune`, `benchmarkAsymmetricAnnulus`,
  `isAsymmetricAnnulusDomain_benchmarkAsymmetricAnnulus`, `isCompact_benchmarkAsymmetricAnnulus`,
  `nonempty_interior_benchmarkAsymmetricAnnulus`, `not_convex_benchmarkAsymmetricAnnulus`.

## Source correspondence

`main.tex` (arXiv:2307.07203v1):
* Section 2 Jackson compact set examples (lines 111–114):
  `exists_bestUniformPolyError_closedBall_le`, `isJacksonCompactSet_closedBall`,
  `exists_bestUniformPolyError_closedInfCube_le`, `isJacksonCompactSet_closedInfCube`,
  `exists_bestUniformPolyError_planarBox_le`, `isJacksonCompactSet_planarBox`.
* Section 3 cubature test functions $f_1, f_2, f_3, f_4$ (lines 440–455):
  `frankeTest`, `glaubitzTest`, `weightedDomainIntegral_glaubitzTest`, `unitSquareCenter`,
  `radialPowerTest3`, `radialPowerTest7`, `contDiff_radialPowerTest3`, `contDiff_radialPowerTest7`,
  `memCd1_two_radialPowerTest3`, `memCd1_six_radialPowerTest7`,
  `not_contDiffOn_three_radialPowerTest3`, `not_contDiffOn_seven_radialPowerTest7`.
* Section 3 curved nonstandard integration domains (lines 511–513): `diskDifference`,
  `IsCircularLuneDomain`,
  `IsAsymmetricAnnulusDomain`, `benchmarkCircularLune`, `benchmarkAsymmetricAnnulus`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_07203

open MeasureTheory Set Filter Function RadialBasis
open Shepard (supNormOn supNormOn_def supNormOn_nonneg abs_le_supNormOn contDiff_norm_rpow
  contDiffAt_norm_rpow_of_ne_zero iteratedFDeriv_norm_rpow_zero
  norm_rpow_even_mem_euclideanPolySubspace not_contDiffAt_posPart_pow)
open MvPolynomial (PrincipalLattice)
open scoped BigOperators Topology ContDiff

local notation:max "Euc " s:arg => EuclideanSpace ℝ (Fin s)
local notation:max "Poly " s:arg n:arg => RadialBasis.euclideanPolySubspace s n
local notation:max "Mon " s:arg α:arg => RadialBasis.euclideanMonomial s α
local notation:max "eSingle " j:arg => EuclideanSpace.single j (1 : ℝ)

/-! ### 1. Polynomial Algebra and Affine Pullback Helpers -/

private noncomputable def diagCLM {s : ℕ} (v : Fin s → ℝ) : Euc s →L[ℝ] Euc s :=
  ∑ i : Fin s, v i • (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (eSingle i)
private lemma sum_smul_single_apply {s : ℕ} (w : Fin s → ℝ) (j : Fin s) :
    (∑ i : Fin s, w i • eSingle i) j = w j := by classical simp [Pi.single_apply]
private lemma diagCLM_apply {s : ℕ} (v : Fin s → ℝ) (x : Euc s) (j : Fin s) :
    diagCLM v x j = v j * x j := by
  have heq : diagCLM v x = ∑ i : Fin s, (v i * x i) • eSingle i := by simp [diagCLM, smul_smul]
  rw [heq, sum_smul_single_apply]
private lemma pow_mem_poly {s deg : ℕ} {p : Euc s → ℝ} (hp : p ∈ Poly s deg) (k : ℕ) :
    p ^ k ∈ Poly s (k * deg) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact const_mem_euclideanPolySubspace s 0 1
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_euclideanPolySubspace ih hp
private lemma finset_prod_mem_poly {s : ℕ} {ι : Type*} (u : Finset ι) {deg : ι → ℕ}
    {g : ι → Euc s → ℝ} (hg : ∀ i ∈ u, g i ∈ Poly s (deg i)) :
    (∏ i ∈ u, g i) ∈ Poly s (∑ i ∈ u, deg i) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact const_mem_euclideanPolySubspace s 0 1
  | insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_euclideanPolySubspace (hg a (Finset.mem_insert_self a u))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
private lemma exists_poly_approx_le {s d : ℕ} {Ω : Set (Euc s)} (hΩ : IsCompact Ω)
    {g : Euc s → ℝ} (hg : ContinuousOn g Ω) {B : ℝ}
    (hB : bestUniformPolyError s d Ω g ≤ B) : ∃ P ∈ Poly s d, ∀ z ∈ Ω, |g z - P z| ≤ B := by
  obtain ⟨P, hP, hP_err⟩ := exists_bestUniformPolyApprox hΩ hg
  have hbdd : BddAbove ((fun z ↦ |g z - P z|) '' Ω) := (hΩ.image_of_continuousOn
    (hg.sub (continuous_of_mem_euclideanPolySubspace hP).continuousOn).abs).bddAbove
  exact ⟨P, hP, fun z hz ↦ (abs_le_supNormOn hbdd hz).trans (hP_err.trans_le hB)⟩
private lemma poly_repr_sum {s d : ℕ} {P : Euc s → ℝ} (hP : P ∈ Poly s d) (z : Euc s) :
    P z = ∑ α : PrincipalLattice s d, (euclideanPolyBasis s d).repr ⟨P, hP⟩ α * Mon s α.1 z := by
  have h := congrArg (Submodule.subtype (Poly s d)) ((euclideanPolyBasis s d).sum_repr ⟨P, hP⟩)
  simpa only [Submodule.subtype_apply, map_sum, map_smul, coe_euclideanPolyBasis,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun h z).symm

private lemma bestUniformPolyError_le_of_affine {s n : ℕ} {Ω₀ Ω : Set (Euc s)}
    (hΩ₀ : IsCompact Ω₀) (L L_inv : Euc s →L[ℝ] Euc s) (b b_inv : Euc s)
    (hinv : ∀ y ∈ Ω, L_inv y + b_inv ∈ Ω₀ ∧ L (L_inv y + b_inv) + b = y)
    {f : Euc s → ℝ} (hf : ContinuousOn (fun x ↦ f (L x + b)) Ω₀) :
    bestUniformPolyError s n Ω f ≤ bestUniformPolyError s n Ω₀ (fun x ↦ f (L x + b)) := by
  rw [bestUniformPolyError_def]; refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨⟨p, hp⟩, rfl⟩
  let q : Euc s → ℝ := fun y ↦ p (L_inv.toLinearMap y + b_inv)
  have hq : q ∈ Poly s n := comp_linearMap_add_mem_euclideanPolySubspace hp L_inv.toLinearMap b_inv
  refine (bestUniformPolyError_le_of_mem Ω f hq).trans ?_
  have hbdd₀ : BddAbove ((fun x ↦ |f (L x + b) - p x|) '' Ω₀) := (hΩ₀.image_of_continuousOn
    (hf.sub (continuous_of_mem_euclideanPolySubspace hp).continuousOn).abs).bddAbove
  rw [supNormOn_def]; rcases Ω.eq_empty_or_nonempty with rfl | hne
  · simp only [Set.image_empty, Real.sSup_empty]; exact supNormOn_nonneg Ω₀ _
  · refine csSup_le (hne.image _) ?_; rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hx₀, hxy⟩ := hinv y hy
    have heval : f y - q y = f (L (L_inv y + b_inv) + b) - p (L_inv y + b_inv) := by
      dsimp only [q]; rw [hxy]; rfl
    change |f y - q y| ≤ supNormOn Ω₀ (fun x ↦ f (L x + b) - p x)
    rw [heval]; exact abs_le_supNormOn hbdd₀ hx₀

private lemma bestUniformPolyError_scale_shift_le {s n k : ℕ} {Ω₀ Ω : Set (Euc s)}
    (hΩ₀ : IsCompact Ω₀) (P₀ : Euc s) {R : ℝ} (hR : 0 < R)
    (hmaps : MapsTo (fun x ↦ R • x + P₀) Ω₀ Ω) (hinv : ∀ y ∈ Ω, R⁻¹ • (y - P₀) ∈ Ω₀)
    {f : Euc s → ℝ} (hf : ContDiffOn ℝ k f Ω) :
    ContDiffOn ℝ k (fun x ↦ f (R • x + P₀)) Ω₀ ∧
      bestUniformPolyError s n Ω f ≤ bestUniformPolyError s n Ω₀ (fun x ↦ f (R • x + P₀)) := by
  let L : Euc s →L[ℝ] Euc s := R • ContinuousLinearMap.id ℝ (Euc s)
  let L_inv : Euc s →L[ℝ] Euc s := R⁻¹ • ContinuousLinearMap.id ℝ (Euc s)
  have hf₀ : ContDiffOn ℝ k (fun x ↦ f (L x + P₀)) Ω₀ :=
    hf.comp (L.contDiff.add contDiff_const).contDiffOn hmaps
  refine ⟨hf₀, bestUniformPolyError_le_of_affine hΩ₀ L L_inv P₀ (-(R⁻¹ • P₀)) (fun y hy ↦ ?_)
    hf₀.continuousOn⟩
  refine ⟨?_, by simp [L, L_inv, smul_add, smul_smul, mul_inv_cancel₀ hR.ne']⟩
  simpa [L_inv, smul_sub, sub_eq_add_neg] using hinv y hy

/-! ### 2. Jackson Compactness of Closed Euclidean Balls ($k_j = j$) -/

private noncomputable def ballProjInit (s : ℕ) : Euc (s + 1) →L[ℝ] Euc s :=
  ∑ i : Fin s, (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).smulRight (eSingle i)
private lemma ballProjInit_apply {s : ℕ} (z : Euc (s + 1)) (i : Fin s) :
    ballProjInit s z i = z i.castSucc := by
  have heq : ballProjInit s z = ∑ j : Fin s, z j.castSucc • eSingle j := by simp [ballProjInit]
  rw [heq, sum_smul_single_apply]
private lemma norm_ballProjInit_le {s : ℕ} (z : Euc (s + 1)) : ‖ballProjInit s z‖ ≤ ‖z‖ := by
  have hsq : ‖ballProjInit s z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp_rw [ballProjInit_apply]; linarith [sq_nonneg (z (Fin.last s))]
  nlinarith [norm_nonneg (ballProjInit s z), norm_nonneg z]
private noncomputable def ballRadialProj (s : ℕ) (z : Euc (s + 1)) : Euc s :=
  (‖z‖ ^ (-1 : ℝ)) • ballProjInit s z
private lemma ballRadialProj_mem_unitBall {s : ℕ} (z : Euc (s + 1)) :
    ballRadialProj s z ∈ Metric.closedBall (0 : Euc s) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, ballRadialProj, Real.rpow_neg_one, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    exact (mul_le_mul_of_nonneg_left (norm_ballProjInit_le z) (inv_nonneg.mpr hpos.le)).trans_eq
      (inv_mul_cancel₀ hpos.ne')
private lemma contDiffOn_ballRadialProj (s : ℕ) :
    ContDiffOn ℝ ∞ (ballRadialProj s) {z : Euc (s + 1) | z ≠ 0} := fun _ hz ↦
  ((contDiffAt_norm_rpow_of_ne_zero hz).smul
    (ballProjInit s).contDiff.contDiffAt).contDiffWithinAt
private noncomputable def sphereLift {s : ℕ} (x : Euc s) (sgn : ℝ) : Euc (s + 1) :=
  WithLp.toLp 2 (Fin.snoc (fun i : Fin s ↦ x i) (sgn * Real.sqrt (1 - ‖x‖ ^ 2)))
private lemma sphereLift_mem_sphere {s : ℕ} {x : Euc s}
    (hx : x ∈ Metric.closedBall (0 : Euc s) 1) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) :
    sphereLift x sgn ∈ Metric.sphere (0 : Euc (s + 1)) 1 := by
  have hx1 : ‖x‖ ≤ 1 := by simpa using hx
  have h1mx : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖sphereLift x sgn‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [sphereLift, Fin.snoc_castSucc, Fin.snoc_last, mul_pow, hsgn, one_mul,
      Real.sq_sqrt h1mx, ← EuclideanSpace.real_norm_sq_eq]; ring
  nlinarith [norm_nonneg (sphereLift x sgn)]
private lemma ballRadialProj_sphereLift {s : ℕ} {x : Euc s}
    (hx : x ∈ Metric.closedBall (0 : Euc s) 1) {sgn : ℝ} (hsgn : sgn ^ 2 = 1) :
    ballRadialProj s (sphereLift x sgn) = x := by
  have hnorm : ‖sphereLift x sgn‖ = 1 := by simpa using sphereLift_mem_sphere hx hsgn
  ext i; rw [ballRadialProj, hnorm]; simp [ballProjInit_apply, sphereLift]

private lemma exists_bestUniformPolyError_unitClosedBall_le {s j : ℕ} (hj : 1 ≤ j) {f₀ : Euc s → ℝ}
    (hf₀ : ContDiffOn ℝ j f₀ (Metric.closedBall (0 : Euc s) 1)) : ∃ c ≥ 0, ∀ n : ℕ, 1 ≤ n →
      bestUniformPolyError s n (Metric.closedBall (0 : Euc s) 1) f₀ ≤ c / (n : ℝ) ^ j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  let U : Set (Euc (s + 1)) := {z | z ≠ 0}; let S : Set (Euc (s + 1)) := Metric.sphere 0 1
  have hS : IsCompact S := isCompact_sphere 0 1
  have hSU : S ⊆ U := fun z hz h0 ↦ by simp [S, h0] at hz
  let g : Euc (s + 1) → ℝ := f₀ ∘ ballRadialProj s
  have hg : ContDiffOn ℝ (m + 1) g U := hf₀.comp
    ((contDiffOn_ballRadialProj s).of_le (by simp)) (fun z _ ↦ ballRadialProj_mem_unitBall z)
  obtain ⟨c, hc_pos, hc⟩ := exists_bestUniformPolyError_le_of_contDiffOn_open hS isOpen_ne hSU hg
  refine ⟨c, hc_pos.le, fun n hn ↦ ?_⟩
  obtain ⟨P, hP, hP_err⟩ := exists_poly_approx_le hS (hg.mono hSU).continuousOn (hc n hn)
  let coeff : PrincipalLattice (s + 1) n → ℝ := (euclideanPolyBasis (s + 1) n).repr ⟨P, hP⟩
  let radPoly : Euc s → ℝ := fun x ↦ 1 - ‖x‖ ^ ((2 : ℕ) : ℝ)
  have hrad_mem : radPoly ∈ Poly s 2 := (Poly s 2).sub_mem (const_mem_euclideanPolySubspace s 2 1)
    (by simpa using norm_rpow_even_mem_euclideanPolySubspace s 1)
  let term (α : PrincipalLattice (s + 1) n) : Euc s → ℝ :=
    if Even (α.1 (Fin.last s)) then
      Mon s (fun i ↦ α.1 i.castSucc) * radPoly ^ (α.1 (Fin.last s) / 2) else 0
  have hterm_mem (α : PrincipalLattice (s + 1) n) : term α ∈ Poly s n := by
    dsimp only [term]; split_ifs with hev
    · have h1 := euclideanMonomial_mem_euclideanPolySubspace (deg := ∑ i : Fin s, α.1 i.castSucc)
        (α := fun i ↦ α.1 i.castSucc) le_rfl
      have hmul := Nat.div_mul_cancel (even_iff_two_dvd.mp hev)
      have h2 := monotone_euclideanPolySubspace s hmul.le (pow_mem_poly hrad_mem _)
      exact monotone_euclideanPolySubspace s (by simpa [Fin.sum_univ_castSucc] using α.2)
        (mul_mem_euclideanPolySubspace h1 h2)
    · exact (Poly s n).zero_mem
  let q : Euc s → ℝ := ∑ α : PrincipalLattice (s + 1) n, coeff α • term α
  have hq_mem : q ∈ Poly s n := (Poly s n).sum_mem fun α _ ↦ (Poly s n).smul_mem _ (hterm_mem α)
  refine (bestUniformPolyError_le_of_mem _ f₀ hq_mem).trans ?_; rw [supNormOn_def]
  have hball_ne : (Metric.closedBall (0 : Euc s) 1).Nonempty := ⟨0, by simp⟩
  refine csSup_le (hball_ne.image _) ?_; rintro _ ⟨x, hx, rfl⟩; dsimp only
  have hx1 : ‖x‖ ≤ 1 := by simpa using hx
  have h1mx : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  let zPos := sphereLift x 1; let zNeg := sphereLift x (-1)
  have hzPos : zPos ∈ S := sphereLift_mem_sphere hx (by norm_num)
  have hzNeg : zNeg ∈ S := sphereLift_mem_sphere hx (by norm_num)
  have hgPos : g zPos = f₀ x := congrArg f₀ (ballRadialProj_sphereLift hx (by norm_num))
  have hgNeg : g zNeg = f₀ x := congrArg f₀ (ballRadialProj_sphereLift hx (by norm_num))
  have hq_eq : q x = (P zPos + P zNeg) / 2 := by
    rw [poly_repr_sum hP zPos, poly_repr_sum hP zNeg, ← Finset.sum_add_distrib, Finset.sum_div]
    simp only [q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hmon (sgn : ℝ) : Mon (s + 1) α.1 (sphereLift x sgn) = Mon s (fun i ↦ α.1 i.castSucc) x *
        (sgn ^ α.1 (Fin.last s) * (Real.sqrt (1 - ‖x‖ ^ 2)) ^ α.1 (Fin.last s)) := by
      rw [euclideanMonomial_def, Fin.prod_univ_castSucc, euclideanMonomial_def]
      simp [sphereLift, mul_pow]
    rw [hmon 1, hmon (-1), one_pow, one_mul]; dsimp only [term]
    by_cases hev : Even (α.1 (Fin.last s))
    · simp only [hev, ↓reduceIte, Even.neg_one_pow, one_mul]
      have hk := (Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)).symm
      have hpow : (Real.sqrt (1 - ‖x‖ ^ 2)) ^ α.1 (Fin.last s) =
          radPoly x ^ (α.1 (Fin.last s) / 2) := by
        conv_lhs => rw [hk, pow_mul, Real.sq_sqrt h1mx]
        simp [radPoly]
      rw [hpow]; simp only [Pi.mul_apply, Pi.pow_apply]; ring
    · simp only [hev, ↓reduceIte, (Nat.not_even_iff_odd.mp hev).neg_one_pow, Pi.zero_apply]; ring
  have hdiff : f₀ x - q x = ((g zPos - P zPos) + (g zNeg - P zNeg)) / 2 := by
    rw [hq_eq, hgPos, hgNeg]; ring
  rw [hdiff, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  linarith [abs_add_le (g zPos - P zPos) (g zNeg - P zNeg), hP_err zPos hzPos, hP_err zNeg hzNeg]

/-- **Multivariate Jackson inequality on closed Euclidean balls** (`k_j = j` for `j ≥ 1`):
for $f \in C^j(B_R(P_0))$ with $j \ge 1$ and $R > 0$, there exists $c \ge 0$ such that
$E_n(f; B_R(P_0)) \le c / n^j$ for all $n \ge 1$. -/
theorem exists_bestUniformPolyError_closedBall_le {s j : ℕ} (hj : 1 ≤ j) (P₀ : Euc s) {R : ℝ}
    (hR : 0 < R) {f : Euc s → ℝ} (hf : ContDiffOn ℝ j f (Metric.closedBall P₀ R)) :
    ∃ c ≥ 0, ∀ n : ℕ, 1 ≤ n →
      bestUniformPolyError s n (Metric.closedBall P₀ R) f ≤ c / (n : ℝ) ^ j := by
  have hmaps : MapsTo (fun x ↦ R • x + P₀) (Metric.closedBall (0 : Euc s) 1)
      (Metric.closedBall P₀ R) := fun x hx ↦ by
    have hx1 : ‖x‖ ≤ 1 := by simpa using hx
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg hR.le]; nlinarith
  have hinv : ∀ y ∈ Metric.closedBall P₀ R, R⁻¹ • (y - P₀) ∈ Metric.closedBall (0 : Euc s) 1 :=
    fun y hy ↦ by
      have hyR : ‖y - P₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      exact (mul_le_mul_of_nonneg_left hyR (inv_nonneg.mpr hR.le)).trans_eq
        (inv_mul_cancel₀ hR.ne')
  have hf₀ := (bestUniformPolyError_scale_shift_le (n := 0) (isCompact_closedBall 0 1) P₀ hR hmaps
    hinv hf).1
  obtain ⟨c, hc0, hc⟩ := exists_bestUniformPolyError_unitClosedBall_le hj hf₀
  exact ⟨c, hc0, fun n hn ↦ (bestUniformPolyError_scale_shift_le (isCompact_closedBall 0 1) P₀ hR
    hmaps hinv hf).2.trans (hc n hn)⟩

/-- Every closed Euclidean ball $B_R(P_0)$ of positive radius $R > 0$ is a Jackson compact set. -/
theorem isJacksonCompactSet_closedBall {s : ℕ} (P₀ : Euc s) {R : ℝ} (hR : 0 < R) :
    IsJacksonCompactSet (Metric.closedBall P₀ R) := by
  refine ⟨isCompact_closedBall P₀ R, fun j ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine ⟨1, Nat.one_pos, fun f _ ↦ ⟨supNormOn (Metric.closedBall P₀ R) f,
      supNormOn_nonneg _ f, fun n _ ↦ ?_⟩⟩
    simpa using bestUniformPolyError_le_of_mem (Metric.closedBall P₀ R) f (Poly s n).zero_mem
  · exact ⟨j, hj, fun f hf ↦ exists_bestUniformPolyError_closedBall_le hj P₀ hR hf⟩

/-! ### 3. Jackson Compactness of Hypercubes and Planar Boxes ($k_j = j + 1$) -/

private def boolSign (b : Bool) : ℝ := if b then 1 else -1
private lemma boolSign_sq (b : Bool) : (boolSign b) ^ 2 = 1 := by cases b <;> norm_num [boolSign]
private lemma sum_prod_boolSign_pow {m : ℕ} (α : Fin m → ℕ) :
    ∑ ε : Fin m → Bool, ∏ k : Fin m, (boolSign (ε k)) ^ (α k) =
      if ∀ k, Even (α k) then (2 : ℝ) ^ m else 0 := by
  classical
  rw [(Fintype.prod_sum fun k b ↦ (boolSign b) ^ (α k)).symm]
  have hterm (k : Fin m) : ∑ b : Bool, (boolSign b) ^ (α k) = if Even (α k) then 2 else 0 := by
    rw [Fintype.sum_bool]; simp only [boolSign, ↓reduceIte, Bool.false_eq_true, one_pow]
    split_ifs with he
    · rw [he.neg_one_pow]; norm_num
    · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]; norm_num
  simp_rw [hterm]; split_ifs with hall
  · simp [hall]
  · push Not at hall; obtain ⟨k₀, hk₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])

private def inlIdx {s : ℕ} (i : Fin s) : Fin (s + s) := finSumFinEquiv (Sum.inl i)
private def inrIdx {s : ℕ} (i : Fin s) : Fin (s + s) := finSumFinEquiv (Sum.inr i)
private def pairRadiusSq {s : ℕ} (i : Fin s) (z : Euc (s + s)) : ℝ :=
  (z (inlIdx i)) ^ 2 + (z (inrIdx i)) ^ 2
private noncomputable def cliffordProj (s : ℕ) (z : Euc (s + s)) : Euc s :=
  ∑ i : Fin s, (((z (inlIdx i)) ^ 2 - (z (inrIdx i)) ^ 2) / pairRadiusSq i z) • eSingle i
private lemma cliffordProj_apply {s : ℕ} (z : Euc (s + s)) (i : Fin s) :
    cliffordProj s z i = ((z (inlIdx i)) ^ 2 - (z (inrIdx i)) ^ 2) / pairRadiusSq i z :=
  sum_smul_single_apply _ i
private lemma cliffordProj_mem_unitCube {s : ℕ} {z : Euc (s + s)}
    (hz : ∀ i : Fin s, 0 < pairRadiusSq i z) :
    cliffordProj s z ∈ closedInfCube (0 : Euc s) 1 := fun i ↦ by
  have hpos := hz i
  simp only [PiLp.zero_apply, sub_zero, cliffordProj_apply, abs_div, abs_of_pos hpos]
  rw [div_le_one hpos, abs_le]; dsimp only [pairRadiusSq]
  exact ⟨by nlinarith [sq_nonneg (z (inlIdx i)), sq_nonneg (z (inrIdx i))],
    by nlinarith [sq_nonneg (z (inlIdx i)), sq_nonneg (z (inrIdx i))]⟩
private lemma contDiffOn_cliffordProj (s : ℕ) :
    ContDiffOn ℝ ∞ (cliffordProj s) {z : Euc (s + s) | ∀ i : Fin s, 0 < pairRadiusSq i z} := by
  let U : Set (Euc (s + s)) := {z | ∀ i : Fin s, 0 < pairRadiusSq i z}
  refine ContDiffOn.sum fun i _ ↦ ?_
  have hu : ContDiffOn ℝ ∞ (fun z : Euc (s + s) ↦ z (inlIdx i)) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (inlIdx i)).contDiff.contDiffOn
  have hv : ContDiffOn ℝ ∞ (fun z : Euc (s + s) ↦ z (inrIdx i)) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (inrIdx i)).contDiff.contDiffOn
  exact (((hu.pow 2).sub (hv.pow 2)).div ((hu.pow 2).add (hv.pow 2))
    fun z hz ↦ (hz i).ne').smul contDiffOn_const
private noncomputable def cliffordLift {s : ℕ} (x : Euc s) (ε : Fin (s + s) → Bool) :
    Euc (s + s) := WithLp.toLp 2 fun k ↦ boolSign (ε k) *
  match finSumFinEquiv.symm k with
  | Sum.inl i => Real.sqrt ((1 + x i) / 2) | Sum.inr i => Real.sqrt ((1 - x i) / 2)
private lemma cliffordLift_sq_inl {s : ℕ} {x : Euc s} (hx : x ∈ closedInfCube (0 : Euc s) 1)
    (ε : Fin (s + s) → Bool) (i : Fin s) : (cliffordLift x ε (inlIdx i)) ^ 2 = (1 + x i) / 2 := by
  have hxi := abs_le.mp (by simpa using hx i)
  simp only [cliffordLift, inlIdx, Equiv.symm_apply_apply, mul_pow, boolSign_sq, one_mul]
  exact Real.sq_sqrt (by linarith)
private lemma cliffordLift_sq_inr {s : ℕ} {x : Euc s} (hx : x ∈ closedInfCube (0 : Euc s) 1)
    (ε : Fin (s + s) → Bool) (i : Fin s) : (cliffordLift x ε (inrIdx i)) ^ 2 = (1 - x i) / 2 := by
  have hxi := abs_le.mp (by simpa using hx i)
  simp only [cliffordLift, inrIdx, Equiv.symm_apply_apply, mul_pow, boolSign_sq, one_mul]
  exact Real.sq_sqrt (by linarith)

private lemma exists_bestUniformPolyError_unitInfCube_le {s j : ℕ} {f₀ : Euc s → ℝ}
    (hf₀ : ContDiffOn ℝ (j + 1) f₀ (closedInfCube (0 : Euc s) 1)) : ∃ c ≥ 0, ∀ n : ℕ, 1 ≤ n →
      bestUniformPolyError s n (closedInfCube (0 : Euc s) 1) f₀ ≤ c / (n : ℝ) ^ (j + 1) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine ⟨0, le_rfl, fun n _ ↦ ?_⟩
    have hf_const : f₀ = fun _ ↦ f₀ 0 := funext fun x ↦ congrArg f₀ (Subsingleton.elim x 0)
    rw [hf_const, bestUniformPolyError_eq_zero_of_mem _ (const_mem_euclideanPolySubspace 0 n _)]
    simp
  · let U : Set (Euc (s + s)) := {z | ∀ i : Fin s, 0 < pairRadiusSq i z}
    let T : Set (Euc (s + s)) := {z | ∀ i : Fin s, pairRadiusSq i z = 1}
    have hcont_r (i : Fin s) : Continuous (pairRadiusSq i) :=
      ((PiLp.continuous_apply 2 _ (inlIdx i)).pow 2).add
        ((PiLp.continuous_apply 2 _ (inrIdx i)).pow 2)
    have hU : IsOpen U := by
      rw [show U = ⋂ i : Fin s, {z | 0 < pairRadiusSq i z} by ext; simp [U]]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (hcont_r i)
    have hT_closed : IsClosed T := by
      rw [show T = ⋂ i : Fin s, {z | pairRadiusSq i z = 1} by ext; simp [T]]
      exact isClosed_iInter fun i ↦ isClosed_eq (hcont_r i) continuous_const
    have hT : IsCompact T := by
      refine (isCompact_closedBall (0 : Euc (s + s)) (Real.sqrt s)).of_isClosed_subset hT_closed
        fun z hz ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖z‖ ^ 2 = (s : ℝ) := by
        rw [EuclideanSpace.real_norm_sq_eq, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type,
          ← Finset.sum_add_distrib]
        exact (Finset.sum_congr rfl fun i _ ↦ hz i).trans (by simp)
      nlinarith [norm_nonneg z, Real.sqrt_nonneg s, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) s)]
    have h0_cube : (0 : Euc s) ∈ closedInfCube (0 : Euc s) 1 := fun _ ↦ by simp
    have hTU : T ⊆ U := fun z hz i ↦ by rw [hz i]; exact zero_lt_one
    let g : Euc (s + s) → ℝ := f₀ ∘ cliffordProj s
    have hg : ContDiffOn ℝ (j + 1) g U := hf₀.comp
      ((contDiffOn_cliffordProj s).of_le (by simp)) (fun _ hz ↦ cliffordProj_mem_unitCube hz)
    obtain ⟨c, hc_pos, hc⟩ := exists_bestUniformPolyError_le_of_contDiffOn_open hT hU hTU hg
    refine ⟨c, hc_pos.le, fun n hn ↦ ?_⟩
    have hrate : bestUniformPolyError (s + s) (2 * n) T g ≤ c / (n : ℝ) ^ (j + 1) :=
      (hc (2 * n) (by omega)).trans <| div_le_div_of_nonneg_left hc_pos.le
        (pow_pos (by exact_mod_cast hn) _)
        (pow_le_pow_left₀ (Nat.cast_nonneg n) (by push_cast; linarith) (j + 1))
    obtain ⟨P, hP, hP_err⟩ := exists_poly_approx_le hT (hg.mono hTU).continuousOn hrate
    let coeff : PrincipalLattice (s + s) (2 * n) → ℝ :=
      (euclideanPolyBasis (s + s) (2 * n)).repr ⟨P, hP⟩
    let uPoly (i : Fin s) : Euc s → ℝ := (1 / 2 : ℝ) • ((fun _ ↦ (1 : ℝ)) + Mon s (Pi.single i 1))
    let vPoly (i : Fin s) : Euc s → ℝ := (1 / 2 : ℝ) • ((fun _ ↦ (1 : ℝ)) - Mon s (Pi.single i 1))
    have hu_mem (i : Fin s) : uPoly i ∈ Poly s 1 := (Poly s 1).smul_mem _ <|
      (Poly s 1).add_mem (const_mem_euclideanPolySubspace s 1 1)
        (euclideanMonomial_mem_euclideanPolySubspace (by classical simp [Pi.single_apply]))
    have hv_mem (i : Fin s) : vPoly i ∈ Poly s 1 := (Poly s 1).smul_mem _ <|
      (Poly s 1).sub_mem (const_mem_euclideanPolySubspace s 1 1)
        (euclideanMonomial_mem_euclideanPolySubspace (by classical simp [Pi.single_apply]))
    let term (α : PrincipalLattice (s + s) (2 * n)) : Euc s → ℝ :=
      if ∀ k, Even (α.1 k) then
        ∏ i : Fin s, uPoly i ^ (α.1 (inlIdx i) / 2) * vPoly i ^ (α.1 (inrIdx i) / 2) else 0
    have hterm_mem (α : PrincipalLattice (s + s) (2 * n)) : term α ∈ Poly s n := by
      dsimp only [term]; split_ifs with hall
      · have hprod := finset_prod_mem_poly (s := s) Finset.univ
          (deg := fun i : Fin s ↦ α.1 (inlIdx i) / 2 + α.1 (inrIdx i) / 2)
          (g := fun i ↦ uPoly i ^ (α.1 (inlIdx i) / 2) * vPoly i ^ (α.1 (inrIdx i) / 2))
          fun i _ ↦ mul_mem_euclideanPolySubspace
            (by simpa using pow_mem_poly (hu_mem i) (α.1 (inlIdx i) / 2))
            (by simpa using pow_mem_poly (hv_mem i) (α.1 (inrIdx i) / 2))
        have hsum2 : 2 * ∑ i : Fin s, (α.1 (inlIdx i) / 2 + α.1 (inrIdx i) / 2) =
            ∑ k : Fin (s + s), α.1 k := by
          rw [Finset.mul_sum, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Nat.mul_add, Nat.mul_div_cancel' (even_iff_two_dvd.mp (hall (inlIdx i))),
            Nat.mul_div_cancel' (even_iff_two_dvd.mp (hall (inrIdx i)))]; rfl
        exact monotone_euclideanPolySubspace s (by have := α.2; omega) hprod
      · exact (Poly s n).zero_mem
    let q : Euc s → ℝ := ∑ α : PrincipalLattice (s + s) (2 * n), coeff α • term α
    have hq_mem : q ∈ Poly s n := (Poly s n).sum_mem fun α _ ↦ (Poly s n).smul_mem _ (hterm_mem α)
    refine (bestUniformPolyError_le_of_mem _ f₀ hq_mem).trans ?_; rw [supNormOn_def]
    have hcube_ne : (closedInfCube (0 : Euc s) 1).Nonempty := ⟨0, h0_cube⟩
    refine csSup_le (hcube_ne.image _) ?_; rintro _ ⟨x, hx, rfl⟩; dsimp only
    have hzT (ε : Fin (s + s) → Bool) : cliffordLift x ε ∈ T := fun i ↦ by
      dsimp only [pairRadiusSq]; rw [cliffordLift_sq_inl hx, cliffordLift_sq_inr hx]; ring
    have hg_eq (ε : Fin (s + s) → Bool) : g (cliffordLift x ε) = f₀ x := by
      refine congrArg f₀ (PiLp.ext fun i ↦ ?_)
      rw [cliffordProj_apply, show pairRadiusSq i (cliffordLift x ε) = 1 from hzT ε i,
        cliffordLift_sq_inl hx, cliffordLift_sq_inr hx]; ring
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (s + s) := by positivity
    have hcard : (Fintype.card (Fin (s + s) → Bool) : ℝ) = (2 : ℝ) ^ (s + s) := by simp
    have hq_avg : q x = ((2 : ℝ) ^ (s + s))⁻¹ *
        ∑ ε : Fin (s + s) → Bool, P (cliffordLift x ε) := by
      simp_rw [poly_repr_sum hP]; rw [Finset.sum_comm, Finset.mul_sum]
      simp only [q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      let z₀ := cliffordLift x (fun _ ↦ true)
      have hmon (ε : Fin (s + s) → Bool) : Mon (s + s) α.1 (cliffordLift x ε) =
          Mon (s + s) α.1 z₀ * ∏ k : Fin (s + s), (boolSign (ε k)) ^ α.1 k := by
        rw [euclideanMonomial_def, euclideanMonomial_def, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [show cliffordLift x ε k = boolSign (ε k) * z₀ k by simp [cliffordLift, z₀, boolSign],
          mul_pow, mul_comm]
      simp_rw [hmon, ← mul_assoc, ← Finset.mul_sum, sum_prod_boolSign_pow]
      dsimp only [term]; split_ifs with hall
      · have hprod_eq : Mon (s + s) α.1 z₀ = (∏ i : Fin s, uPoly i ^ (α.1 (inlIdx i) / 2) *
            vPoly i ^ (α.1 (inrIdx i) / 2)) x := by
          rw [euclideanMonomial_def, ← finSumFinEquiv.prod_comp, Fintype.prod_sum_type,
            ← Finset.prod_mul_distrib, Finset.prod_apply]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hkl := (Nat.mul_div_cancel' (even_iff_two_dvd.mp (hall (inlIdx i)))).symm
          have hkr := (Nat.mul_div_cancel' (even_iff_two_dvd.mp (hall (inrIdx i)))).symm
          change z₀ (inlIdx i) ^ α.1 (inlIdx i) * z₀ (inrIdx i) ^ α.1 (inrIdx i) = _
          conv_lhs =>
            rw [hkl, hkr, pow_mul, pow_mul, cliffordLift_sq_inl hx, cliffordLift_sq_inr hx]
          simp only [Pi.mul_apply, Pi.pow_apply, uPoly, vPoly, Pi.smul_apply, Pi.add_apply,
            Pi.sub_apply, euclideanMonomial_single_one, smul_eq_mul]; ring
        rw [hprod_eq]; dsimp only [coeff]; field_simp [h2pos.ne']
      · simp
    have hdiff : f₀ x - q x = ((2 : ℝ) ^ (s + s))⁻¹ *
        ∑ ε : Fin (s + s) → Bool, (g (cliffordLift x ε) - P (cliffordLift x ε)) := by
      simp_rw [hg_eq]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
        mul_sub, inv_mul_cancel_left₀ h2pos.ne', hq_avg]
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr h2pos)]
    calc ((2 : ℝ) ^ (s + s))⁻¹ *
          |∑ ε : Fin (s + s) → Bool, (g (cliffordLift x ε) - P (cliffordLift x ε))|
        ≤ ((2 : ℝ) ^ (s + s))⁻¹ *
          ∑ ε : Fin (s + s) → Bool, |g (cliffordLift x ε) - P (cliffordLift x ε)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr h2pos.le)
      _ ≤ ((2 : ℝ) ^ (s + s))⁻¹ * ∑ _ε : Fin (s + s) → Bool, (c / (n : ℝ) ^ (j + 1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ hP_err _ (hzT ε))
            (inv_nonneg.mpr h2pos.le)
      _ = c / (n : ℝ) ^ (j + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
            inv_mul_cancel_left₀ h2pos.ne']

/-- **Multivariate Jackson inequality on closed $L^\infty$-hypercubes**:
for $f \in C^{j+1}(R_r(Q))$ with $r > 0$, there exists $c \ge 0$ such that
$E_n(f; R_r(Q)) \le c / n^{j+1}$ for all $n \ge 1$. -/
theorem exists_bestUniformPolyError_closedInfCube_le {s j : ℕ} (Q : Euc s) {r : ℝ} (hr : 0 < r)
    {f : Euc s → ℝ} (hf : ContDiffOn ℝ (j + 1) f (closedInfCube Q r)) :
    ∃ c ≥ 0, ∀ n : ℕ, 1 ≤ n →
      bestUniformPolyError s n (closedInfCube Q r) f ≤ c / (n : ℝ) ^ (j + 1) := by
  have hmaps : MapsTo (fun x ↦ r • x + Q) (closedInfCube (0 : Euc s) 1) (closedInfCube Q r) :=
    fun x hx i ↦ by
      have hxi : |x i| ≤ 1 := by simpa using hx i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_right, abs_mul,
        abs_of_pos hr]; nlinarith
  have hinv : ∀ y ∈ closedInfCube Q r, r⁻¹ • (y - Q) ∈ closedInfCube (0 : Euc s) 1 :=
    fun y hy i ↦ by
      simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, sub_zero, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hr)]
      exact (mul_le_mul_of_nonneg_left (hy i) (inv_nonneg.mpr hr.le)).trans_eq
        (inv_mul_cancel₀ hr.ne')
  have hf₀ := (bestUniformPolyError_scale_shift_le (n := 0) (isCompact_closedInfCube 0 1) Q hr
    hmaps hinv hf).1
  obtain ⟨c, hc0, hc⟩ := exists_bestUniformPolyError_unitInfCube_le hf₀
  exact ⟨c, hc0, fun n hn ↦ (bestUniformPolyError_scale_shift_le (isCompact_closedInfCube 0 1) Q hr
    hmaps hinv hf).2.trans (hc n hn)⟩

/-- Every closed $L^\infty$-hypercube $R_r(Q)$ with $r > 0$ is a Jackson compact set
with smoothness index $k_j = j + 1$. -/
theorem isJacksonCompactSet_closedInfCube {s : ℕ} (Q : Euc s) {r : ℝ} (hr : 0 < r) :
    IsJacksonCompactSet (closedInfCube Q r) := by
  refine ⟨isCompact_closedInfCube Q r, fun j ↦ ⟨j + 1, Nat.succ_pos j, fun f hf ↦ ?_⟩⟩
  obtain ⟨c, hc0, hc⟩ := exists_bestUniformPolyError_closedInfCube_le Q hr hf
  exact ⟨c, hc0, fun n hn ↦ (hc n hn).trans <| div_le_div_of_nonneg_left hc0
    (pow_pos (by exact_mod_cast hn) j) (pow_le_pow_right₀ (by exact_mod_cast hn) (Nat.le_succ j))⟩

private lemma abs_box_inv_le_one {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    |2 / (b - a) * t + -(a + b) / (b - a)| ≤ 1 := by
  have hd : 0 < b - a := sub_pos.mpr hab
  rw [show 2 / (b - a) * t + -(a + b) / (b - a) = (2 * t - a - b) / (b - a) by ring, abs_le]
  exact ⟨(le_div_iff₀ hd).mpr (by linarith [ht.1]), (div_le_iff₀ hd).mpr (by linarith [ht.2])⟩

/-- **Multivariate Jackson inequality on planar rectangles**:
for $f \in C^{j+1}([a_0, b_0] \times [a_1, b_1])$ with $a_0 < b_0$ and $a_1 < b_1$, there exists
$c \ge 0$ such that $E_n(f; [a_0, b_0] \times [a_1, b_1]) \le c / n^{j+1}$ for all $n \ge 1$. -/
theorem exists_bestUniformPolyError_planarBox_le {j : ℕ} {a₀ b₀ a₁ b₁ : ℝ} (ha₀ : a₀ < b₀)
    (ha₁ : a₁ < b₁) {f : Euc 2 → ℝ} (hf : ContDiffOn ℝ (j + 1) f (planarBox a₀ b₀ a₁ b₁)) :
    ∃ c ≥ 0, ∀ n : ℕ, 1 ≤ n →
      bestUniformPolyError 2 n (planarBox a₀ b₀ a₁ b₁) f ≤ c / (n : ℝ) ^ (j + 1) := by
  have hd0 : 0 < b₀ - a₀ := sub_pos.mpr ha₀; have hd1 : 0 < b₁ - a₁ := sub_pos.mpr ha₁
  let L := diagCLM ![(b₀ - a₀) / 2, (b₁ - a₁) / 2]
  let L_inv := diagCLM ![2 / (b₀ - a₀), 2 / (b₁ - a₁)]
  let b : Euc 2 := WithLp.toLp 2 ![(a₀ + b₀) / 2, (a₁ + b₁) / 2]
  let b_inv : Euc 2 := WithLp.toLp 2 ![-(a₀ + b₀) / (b₀ - a₀), -(a₁ + b₁) / (b₁ - a₁)]
  have hmaps : MapsTo (fun x ↦ L x + b) (closedInfCube (0 : Euc 2) 1) (planarBox a₀ b₀ a₁ b₁) :=
    fun x hx ↦ by
      have hx0 := abs_le.mp (by simpa using hx 0); have hx1 := abs_le.mp (by simpa using hx 1)
      rw [mem_planarBox_iff]
      simp only [PiLp.add_apply, L, diagCLM_apply, b, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_Icc]
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hf₀ : ContDiffOn ℝ (j + 1) (fun x ↦ f (L x + b)) (closedInfCube (0 : Euc 2) 1) :=
    hf.comp (L.contDiff.add contDiff_const).contDiffOn hmaps
  obtain ⟨c, hc0, hc⟩ := exists_bestUniformPolyError_unitInfCube_le hf₀
  refine ⟨c, hc0, fun n hn ↦ (bestUniformPolyError_le_of_affine (isCompact_closedInfCube 0 1)
    L L_inv b b_inv (fun y hy ↦ ⟨fun i ↦ ?_, PiLp.ext fun i ↦ ?_⟩)
    hf₀.continuousOn).trans (hc n hn)⟩
  · obtain ⟨hy0, hy1⟩ := mem_planarBox_iff.mp hy
    fin_cases i <;>
      simp only [PiLp.add_apply, PiLp.zero_apply, sub_zero, L_inv, diagCLM_apply, b_inv,
        Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact abs_box_inv_le_one ha₀ hy0
    · exact abs_box_inv_le_one ha₁ hy1
  · fin_cases i <;>
      simp only [PiLp.add_apply, L, L_inv, diagCLM_apply, b, b_inv, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      [field_simp [hd0.ne']; field_simp [hd1.ne']] <;> ring

/-- Every non-degenerate planar box $[a_0, b_0] \times [a_1, b_1]$ ($a_0 < b_0$, $a_1 < b_1$) is
a Jackson compact set with smoothness index $k_j = j + 1$. -/
theorem isJacksonCompactSet_planarBox {a₀ b₀ a₁ b₁ : ℝ} (ha₀ : a₀ < b₀) (ha₁ : a₁ < b₁) :
    IsJacksonCompactSet (planarBox a₀ b₀ a₁ b₁) := by
  refine ⟨isCompact_planarBox a₀ b₀ a₁ b₁,
    fun j ↦ ⟨j + 1, Nat.succ_pos j, fun f hf ↦ ?_⟩⟩
  obtain ⟨c, hc0, hc⟩ := exists_bestUniformPolyError_planarBox_le ha₀ ha₁ hf
  exact ⟨c, hc0, fun n hn ↦ (hc n hn).trans <| div_le_div_of_nonneg_left hc0
    (pow_pos (by exact_mod_cast hn) j) (pow_le_pow_right₀ (by exact_mod_cast hn) (Nat.le_succ j))⟩

/-! ### 4. Section 3 Smooth Benchmark Integrands: Franke ($f_1$) and Glaubitz ($f_2$) -/

/-- Franke's bivariate smooth benchmark test function $f_1 : \mathbb{R}^2 \to \mathbb{R}$. -/
noncomputable def frankeTest (P : Euc 2) : ℝ :=
  (3 / 4 : ℝ) * Real.exp (-(((9 * P 0 - 2) ^ 2 + (9 * P 1 - 2) ^ 2) / 4)) +
    (3 / 4 : ℝ) * Real.exp (-((9 * P 0 + 1) ^ 2 / 49 + (9 * P 1 + 1) / 10)) +
    (1 / 2 : ℝ) * Real.exp (-(((9 * P 0 - 7) ^ 2 + (9 * P 1 - 3) ^ 2) / 4)) -
    (1 / 5 : ℝ) * Real.exp (-((9 * P 0 - 4) ^ 2 + (9 * P 1 - 7) ^ 2))
theorem frankeTest_def (P : Euc 2) : frankeTest P =
    (3 / 4 : ℝ) * Real.exp (-(((9 * P 0 - 2) ^ 2 + (9 * P 1 - 2) ^ 2) / 4)) +
      (3 / 4 : ℝ) * Real.exp (-((9 * P 0 + 1) ^ 2 / 49 + (9 * P 1 + 1) / 10)) +
      (1 / 2 : ℝ) * Real.exp (-(((9 * P 0 - 7) ^ 2 + (9 * P 1 - 3) ^ 2) / 4)) -
      (1 / 5 : ℝ) * Real.exp (-((9 * P 0 - 4) ^ 2 + (9 * P 1 - 7) ^ 2)) := rfl
/-- Franke's benchmark function `frankeTest` ($f_1$) is $C^\infty$ smooth on $\mathbb{R}^2$. -/
theorem contDiff_frankeTest : ContDiff ℝ ∞ frankeTest := by
  have hc0 : ContDiff ℝ ∞ (fun P : Euc 2 ↦ P 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ ∞ (fun P : Euc 2 ↦ P 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  rw [funext frankeTest_def]; fun_prop
/-- On every planar convex body $\Omega$, `frankeTest` belongs to $C^{d,1}(\Omega)$ for all $d$. -/
theorem memCd1_frankeTest {d : ℕ} {Ω : Set (Euc 2)} (hΩ : IsConvexBody Ω) :
    MemCd1 2 d Ω frankeTest :=
  MemCd1.of_contDiffOn_succ hΩ (contDiff_frankeTest.of_le (by simp)).contDiffOn

/-- Glaubitz's bivariate rational benchmark $f_2(x, y) = \frac{1}{(1 + x^2)(1 + y^2)}$. -/
noncomputable def glaubitzTest (P : Euc 2) : ℝ := 1 / ((1 + (P 0) ^ 2) * (1 + (P 1) ^ 2))
theorem glaubitzTest_def (P : Euc 2) :
    glaubitzTest P = 1 / ((1 + (P 0) ^ 2) * (1 + (P 1) ^ 2)) := rfl
/-- Strict positivity of `glaubitzTest` ($f_2$) across $\mathbb{R}^2$. -/
theorem glaubitzTest_pos (P : Euc 2) : 0 < glaubitzTest P := by rw [glaubitzTest_def]; positivity
/-- Glaubitz's benchmark function `glaubitzTest` ($f_2$) is $C^\infty$ smooth on $\mathbb{R}^2$. -/
theorem contDiff_glaubitzTest : ContDiff ℝ ∞ glaubitzTest := by
  have hc0 : ContDiff ℝ ∞ (fun P : Euc 2 ↦ P 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ ∞ (fun P : Euc 2 ↦ P 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact contDiff_const.div
    ((contDiff_const.add (hc0.pow 2)).mul (contDiff_const.add (hc1.pow 2))) fun _ ↦ by positivity
/-- On every planar convex body $\Omega$, `glaubitzTest` lies in $C^{d,1}(\Omega)$ for all $d$. -/
theorem memCd1_glaubitzTest {d : ℕ} {Ω : Set (Euc 2)} (hΩ : IsConvexBody Ω) :
    MemCd1 2 d Ω glaubitzTest :=
  MemCd1.of_contDiffOn_succ hΩ (contDiff_glaubitzTest.of_le (by simp)).contDiffOn

/-- Exact closed-form integral $\int_{[-1, 1]^2} f_2(P)\,dP = \pi^2 / 4$ of `glaubitzTest`. -/
theorem weightedDomainIntegral_glaubitzTest :
    weightedDomainIntegral (planarBox (-1) 1 (-1) 1) (fun _ ↦ 1) glaubitzTest =
      Real.pi ^ 2 / 4 := by
  rw [weightedDomainIntegral_def]
  let e : (ℝ × ℝ) ≃ᵐ Euc 2 :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm.trans (PiLp.volume_preserving_toLp (Fin 2))
  have hpre : e ⁻¹' planarBox (-1) 1 (-1) 1 = Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    ext ⟨x, y⟩
    change x ∈ Set.Icc (-1) 1 ∧ y ∈ Set.Icc (-1) 1 ↔ x ∈ Set.Icc (-1) 1 ∧ y ∈ Set.Icc (-1) 1; rfl
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun P : Euc 2 ↦ glaubitzTest P * 1) (planarBox (-1) 1 (-1) 1), hpre]
  have hfun (z : ℝ × ℝ) : glaubitzTest (e z) * 1 =
      (1 / (1 + z.1 ^ 2)) * (1 / (1 + z.2 ^ 2)) := by
    rcases z with ⟨x, y⟩
    change (1 / ((1 + x ^ 2) * (1 + y ^ 2))) * 1 = (1 / (1 + x ^ 2)) * (1 / (1 + y ^ 2))
    simp only [one_div, mul_one, mul_inv_rev]; ring
  simp_rw [hfun]
  have hprod := setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun x : ℝ ↦ 1 / (1 + x ^ 2)) (fun y : ℝ ↦ 1 / (1 + y ^ 2))
    (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)
  change ∫ z in Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1,
      (1 / (1 + z.1 ^ 2)) * (1 / (1 + z.2 ^ 2)) ∂(volume.prod volume) = _
  rw [hprod]
  have h1d : ∫ x in Set.Icc (-1 : ℝ) 1, 1 / (1 + x ^ 2) = Real.pi / 2 := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcont : Continuous (fun x : ℝ ↦ 1 / (1 + x ^ 2)) :=
      continuous_const.div (continuous_const.add (continuous_id.pow 2)) fun _ ↦ by positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_arctan x)
      (hcont.intervalIntegrable (-1) 1), Real.arctan_one, Real.arctan_neg, Real.arctan_one]; ring
  rw [h1d]; ring

/-! ### 5. Section 3 Finite-Regularity Radial Power Benchmarks ($f_3, f_4$) -/

/-- Center $(1/2, 1/2) \in [0, 1]^2$ of the radial power test functions $f_3$ and $f_4$. -/
noncomputable def unitSquareCenter : Euc 2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
theorem unitSquareCenter_def : unitSquareCenter = WithLp.toLp 2 ![1 / 2, 1 / 2] := rfl
@[simp, grind =] theorem unitSquareCenter_apply_zero : unitSquareCenter 0 = 1 / 2 := rfl
@[simp, grind =] theorem unitSquareCenter_apply_one : unitSquareCenter 1 = 1 / 2 := rfl
/-- Finite-regularity radial power benchmark $f_3(x, y) = ((x - 1/2)^2 + (y - 1/2)^2)^{3/2}$. -/
noncomputable def radialPowerTest3 (P : Euc 2) : ℝ :=
  ((P 0 - 1 / 2) ^ 2 + (P 1 - 1 / 2) ^ 2) ^ (3 / 2 : ℝ)
theorem radialPowerTest3_def (P : Euc 2) :
    radialPowerTest3 P = ((P 0 - 1 / 2) ^ 2 + (P 1 - 1 / 2) ^ 2) ^ (3 / 2 : ℝ) := rfl
/-- Finite-regularity radial power benchmark $f_4(x, y) = ((x - 1/2)^2 + (y - 1/2)^2)^{7/2}$. -/
noncomputable def radialPowerTest7 (P : Euc 2) : ℝ :=
  ((P 0 - 1 / 2) ^ 2 + (P 1 - 1 / 2) ^ 2) ^ (7 / 2 : ℝ)
theorem radialPowerTest7_def (P : Euc 2) :
    radialPowerTest7 P = ((P 0 - 1 / 2) ^ 2 + (P 1 - 1 / 2) ^ 2) ^ (7 / 2 : ℝ) := rfl

private lemma rpow_half_norm_sq_eq (P : Euc 2) (k : ℕ) :
    ((P 0 - 1 / 2) ^ 2 + (P 1 - 1 / 2) ^ 2) ^ ((k : ℝ) / 2) = ‖P - unitSquareCenter‖ ^ k := by
  have hsq : (P 0 - 1 / 2) ^ 2 + (P 1 - 1 / 2) ^ 2 = ‖P - unitSquareCenter‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rfl
  rw [hsq, ← Real.rpow_natCast ‖P - unitSquareCenter‖ 2, ← Real.rpow_mul (norm_nonneg _),
    show ((2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
/-- Representation $f_3(P) = \|P - (1/2, 1/2)\|_2^3$ of `radialPowerTest3`. -/
theorem radialPowerTest3_eq_norm_pow (P : Euc 2) :
    radialPowerTest3 P = ‖P - unitSquareCenter‖ ^ 3 := by
  simpa [radialPowerTest3_def] using rpow_half_norm_sq_eq P 3
/-- Representation $f_4(P) = \|P - (1/2, 1/2)\|_2^7$ of `radialPowerTest7`. -/
theorem radialPowerTest7_eq_norm_pow (P : Euc 2) :
    radialPowerTest7 P = ‖P - unitSquareCenter‖ ^ 7 := by
  simpa [radialPowerTest7_def] using rpow_half_norm_sq_eq P 7
/-- Global $C^2$ smoothness of `radialPowerTest3` ($f_3$). -/
theorem contDiff_radialPowerTest3 : ContDiff ℝ 2 radialPowerTest3 := by
  rw [show radialPowerTest3 = fun P : Euc 2 ↦ ‖P - unitSquareCenter‖ ^ (3 : ℝ) from
    funext fun P ↦ by simp [radialPowerTest3_eq_norm_pow]]
  exact (contDiff_norm_rpow (by norm_num : ((2 : ℕ) : ℝ) < 3)).comp
    (contDiff_id.sub contDiff_const)
/-- Global $C^6$ smoothness of `radialPowerTest7` ($f_4$). -/
theorem contDiff_radialPowerTest7 : ContDiff ℝ 6 radialPowerTest7 := by
  rw [show radialPowerTest7 = fun P : Euc 2 ↦ ‖P - unitSquareCenter‖ ^ (7 : ℝ) from
    funext fun P ↦ by simp [radialPowerTest7_eq_norm_pow]]
  exact (contDiff_norm_rpow (by norm_num : ((6 : ℕ) : ℝ) < 7)).comp
    (contDiff_id.sub contDiff_const)
/-- Restriction $f_3 \in C^2([0, 1]^2)$ of `radialPowerTest3` on the unit square. -/
theorem contDiffOn_radialPowerTest3_unitSquare :
    ContDiffOn ℝ 2 radialPowerTest3 (planarBox 0 1 0 1) := contDiff_radialPowerTest3.contDiffOn
/-- Restriction $f_4 \in C^6([0, 1]^2)$ of `radialPowerTest7` on the unit square. -/
theorem contDiffOn_radialPowerTest7_unitSquare :
    ContDiffOn ℝ 6 radialPowerTest7 (planarBox 0 1 0 1) := contDiff_radialPowerTest7.contDiffOn
/-- On every planar convex body $\Omega$, `radialPowerTest3` belongs to $C^{1,1}(\Omega)$. -/
theorem memCd1_one_radialPowerTest3 {Ω : Set (Euc 2)} (hΩ : IsConvexBody Ω) :
    MemCd1 2 1 Ω radialPowerTest3 :=
  MemCd1.of_contDiffOn_succ hΩ contDiff_radialPowerTest3.contDiffOn
/-- On every planar convex body $\Omega$, `radialPowerTest7` belongs to $C^{5,1}(\Omega)$. -/
theorem memCd1_five_radialPowerTest7 {Ω : Set (Euc 2)} (hΩ : IsConvexBody Ω) :
    MemCd1 2 5 Ω radialPowerTest7 :=
  MemCd1.of_contDiffOn_succ hΩ contDiff_radialPowerTest7.contDiffOn

private lemma memCd1_shifted_norm_odd_pow {m : ℕ} (hm : 1 ≤ m) (c₀ : Euc 2) {Ω : Set (Euc 2)}
    (hΩ : IsConvexBody Ω) : MemCd1 2 (2 * m) Ω (fun P : Euc 2 ↦ ‖P - c₀‖ ^ (2 * m + 1)) := by
  let μ : ℝ := ((2 * m + 1 : ℕ) : ℝ); let φ : Euc 2 → ℝ := fun z ↦ ‖z‖ ^ μ
  have hlt : ((2 * m : ℕ) : ℝ) < μ := by dsimp only [μ]; exact_mod_cast Nat.lt_succ_self (2 * m)
  have hφ_cd : ContDiff ℝ (2 * m) φ := contDiff_norm_rpow hlt
  let g := iteratedFDeriv ℝ (2 * m) φ
  have hg_zero : g 0 = 0 := iteratedFDeriv_norm_rpow_zero (by omega) hlt
  have hg_at : ∀ {z : Euc 2}, z ≠ 0 → ContDiffAt ℝ (1 : ℕ) g z := fun {z} hz ↦
    (contDiffAt_norm_rpow_of_ne_zero hz).iteratedFDeriv_right
      (by rw [← Nat.cast_add]; exact WithTop.coe_le_coe.mpr le_top)
  have hg_homog : ∀ {t : ℝ}, 0 < t → ∀ z : Euc 2, g (t • z) = t • g z := fun {t} ht z ↦ by
    let L : Euc 2 →L[ℝ] Euc 2 := t • ContinuousLinearMap.id ℝ (Euc 2)
    have hcomp : φ ∘ L = (t ^ (2 * m + 1)) • φ := funext fun y ↦ by
      simp only [Function.comp_apply, φ, L, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_of_nonneg ht.le, μ, Real.rpow_natCast, Pi.smul_apply, smul_eq_mul, mul_pow]
    ext v
    have hlhs : iteratedFDeriv ℝ (2 * m) (φ ∘ L) z v = t ^ (2 * m) * g (t • z) v := by
      rw [L.iteratedFDeriv_comp_right hφ_cd z le_rfl]
      change (g (t • z)) (fun i ↦ t • v i) = _
      rw [(g (t • z)).map_smul_univ (fun _ ↦ t) v]; simp [Finset.prod_const, smul_eq_mul]
    have hrhs : iteratedFDeriv ℝ (2 * m) ((t ^ (2 * m + 1)) • φ) z v =
        t ^ (2 * m + 1) * g z v := by
      rw [iteratedFDeriv_const_smul_apply hφ_cd.contDiffAt]; simp [g, smul_eq_mul]
    have heq := congrArg (fun M ↦ M v) (congrArg (fun h ↦ iteratedFDeriv ℝ (2 * m) h z) hcomp)
    rw [hlhs, hrhs, pow_succ] at heq; simp only [smul_apply, smul_eq_mul]
    exact mul_left_cancel₀ (pow_ne_zero (2 * m) ht.ne') (by linarith)
  have hcont_sph : ContinuousOn (iteratedFDeriv ℝ (2 * m + 1) φ) (Metric.sphere (0 : Euc 2) 1) :=
    fun u hu ↦ ((contDiffAt_norm_rpow_of_ne_zero (by intro h0; simp [h0] at hu)
      ).iteratedFDeriv_right (m := (0 : ℕ))
        (by rw [← Nat.cast_add]; exact WithTop.coe_le_coe.mpr le_top)
      ).continuousAt.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere (0 : Euc 2) 1).exists_bound_of_continuousOn hcont_sph
  let M : ℝ := max M₀ 0; have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hfderiv_le : ∀ {z : Euc 2}, z ≠ 0 → ‖fderiv ℝ g z‖ ≤ M := fun {z} hz ↦ by
    let t : ℝ := ‖z‖; have ht : 0 < t := norm_pos_iff.mpr hz; let u : Euc 2 := t⁻¹ • z
    have hu_sph : u ∈ Metric.sphere (0 : Euc 2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
        inv_mul_cancel₀ ht.ne']
    have hu0 : u ≠ 0 := by intro h0; simp [h0] at hu_sph
    have htu : t • u = z := smul_inv_smul₀ ht.ne' z
    let L : Euc 2 →L[ℝ] Euc 2 := t • ContinuousLinearMap.id ℝ (Euc 2)
    have hLu : L u = z := by simp [L, htu]
    have hfun : g ∘ L = fun y ↦ t • g y := funext fun y ↦ hg_homog ht y
    have hfd1 : HasFDerivAt (g ∘ L) ((fderiv ℝ g z).comp L) u :=
      HasFDerivAt.comp u (hLu ▸ ((hg_at hz).differentiableAt one_ne_zero).hasFDerivAt) L.hasFDerivAt
    have hfd2 : HasFDerivAt (fun y ↦ t • g y) (t • fderiv ℝ g u) u :=
      ((hg_at hu0).differentiableAt one_ne_zero).hasFDerivAt.const_smul t
    have heq_clm : t • fderiv ℝ g z = t • fderiv ℝ g u := by
      have hcomp_L : (fderiv ℝ g z).comp L = t • fderiv ℝ g z := by ext v w; simp [L]
      rw [hfun, hcomp_L] at hfd1; exact hfd1.unique hfd2
    have hgu_eq : fderiv ℝ g z = fderiv ℝ g u := by
      simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using congrArg (t⁻¹ • ·) heq_clm
    rw [hgu_eq, show ‖fderiv ℝ g u‖ = ‖iteratedFDeriv ℝ (2 * m + 1) φ u‖ from
      norm_fderiv_iteratedFDeriv]
    exact (hM₀ u hu_sph).trans (le_max_left M₀ 0)
  have hseg_avoid : ∀ {P Q : Euc 2}, (0 : Euc 2) ∉ segment ℝ P Q →
      ‖g P - g Q‖ ≤ M * ‖P - Q‖ := fun {P Q} h0 ↦ by
    have hne : ∀ z ∈ segment ℝ P Q, z ≠ 0 := fun z hz hz0 ↦ h0 (hz0 ▸ hz)
    simpa [norm_sub_rev] using (convex_segment P Q).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ (hg_at (hne z hz)).differentiableAt one_ne_zero)
      (fun z hz ↦ hfderiv_le (hne z hz)) (left_mem_segment ℝ P Q) (right_mem_segment ℝ P Q)
  have hnorm_le (P : Euc 2) : ‖g P‖ ≤ M * ‖P‖ := by
    rcases eq_or_ne P 0 with rfl | hP0
    · simp [hg_zero]
    · have h1 : ‖g P - g ((1 / 2 : ℝ) • P)‖ ≤ M * ‖P - (1 / 2 : ℝ) • P‖ :=
        hseg_avoid fun ⟨a, b, ha, hb, hab, hcomb⟩ ↦ hP0 <|
          ((smul_eq_zero.mp (by rw [add_smul, mul_smul]; exact hcomb :
            (a + b * (1 / 2)) • P = 0)).resolve_left (by linarith))
      rw [hg_homog (by norm_num : (0 : ℝ) < 1 / 2) P,
        show g P - (1 / 2 : ℝ) • g P = (1 / 2 : ℝ) • g P by
          ext v; simp only [sub_apply, smul_apply, smul_eq_mul]; ring,
        show P - (1 / 2 : ℝ) • P = (1 / 2 : ℝ) • P by
          ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring,
        norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
      linarith
  have hlip (P Q : Euc 2) : ‖g P - g Q‖ ≤ M * ‖P - Q‖ := by
    by_cases h0 : (0 : Euc 2) ∈ segment ℝ P Q
    · obtain ⟨a, b, ha, hb, hab, hcomb⟩ := h0
      have hPn : ‖P‖ = b * ‖P - Q‖ := by
        conv_lhs => rw [show P = b • (P - Q) by
          ext i; have hi := congrArg (fun v : Euc 2 ↦ v i) hcomb
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
            smul_eq_mul] at hi ⊢
          calc P i = (a + b) * P i - (a * P i + b * Q i) := by rw [hab, hi]; ring
            _ = b * (P i - Q i) := by ring]
        rw [norm_smul, Real.norm_of_nonneg hb]
      have hQn : ‖Q‖ = a * ‖P - Q‖ := by
        conv_lhs => rw [show Q = -(a • (P - Q)) by
          ext i; have hi := congrArg (fun v : Euc 2 ↦ v i) hcomb
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply,
            PiLp.zero_apply, smul_eq_mul] at hi ⊢
          calc Q i = (a + b) * Q i - (a * P i + b * Q i) := by rw [hab, hi]; ring
            _ = -(a * (P i - Q i)) := by ring]
        rw [norm_neg, norm_smul, Real.norm_of_nonneg ha]
      calc ‖g P - g Q‖ ≤ ‖g P‖ + ‖g Q‖ := norm_sub_le _ _
        _ ≤ M * ‖P‖ + M * ‖Q‖ := add_le_add (hnorm_le P) (hnorm_le Q)
        _ = M * ‖P - Q‖ := by rw [← mul_add, hPn, hQn, ← add_mul, add_comm, hab, one_mul]
    · exact hseg_avoid h0
  let F : Euc 2 → ℝ := fun P ↦ ‖P - c₀‖ ^ (2 * m + 1)
  have hF_eq : F = fun P ↦ φ (P - c₀) := funext fun P ↦ by
    dsimp only [F, φ, μ]; rw [Real.rpow_natCast]
  have hF_cd : ContDiff ℝ (2 * m) F := by
    rw [hF_eq]; exact hφ_cd.comp (contDiff_id.sub contDiff_const)
  refine ⟨hF_cd.contDiffOn, M, hM_nonneg, fun α hα P hP Q hQ ↦ ?_⟩
  have hlen : (multiIndexCoordList α).length = 2 * m := by
    rw [length_multiIndexCoordList, hα]
  have hF_len : ContDiff ℝ (multiIndexCoordList α).length F := by rw [hlen]; exact hF_cd
  have hshift (x : Euc 2) : iteratedFDeriv ℝ (2 * m) F x = g (x - c₀) := by
    rw [hF_eq]; exact iteratedFDeriv_comp_sub (f := φ) (2 * m) c₀ x
  change |multiPartialWithin α Ω F P - multiPartialWithin α Ω F Q| ≤ M * ‖P - Q‖
  rw [multiPartialWithin_def, multiPartialWithin_def,
    iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn hF_len.contDiffAt hP,
    iteratedFDerivWithin_eq_iteratedFDeriv hΩ.uniqueDiffOn hF_len.contDiffAt hQ]
  let v : Fin (multiIndexCoordList α).length → Euc 2 :=
    fun i ↦ eSingle ((multiIndexCoordList α).get i)
  let D := iteratedFDeriv ℝ (multiIndexCoordList α).length F P -
    iteratedFDeriv ℝ (multiIndexCoordList α).length F Q
  have hsub_le : |iteratedFDeriv ℝ (multiIndexCoordList α).length F P v -
      iteratedFDeriv ℝ (multiIndexCoordList α).length F Q v| ≤ ‖D‖ := by
    change ‖D v‖ ≤ ‖D‖
    exact (D.le_opNorm v).trans_eq (by rw [Finset.prod_eq_one (fun i _ ↦ by simp [v]), mul_one])
  refine hsub_le.trans ?_; dsimp only [D]; rw [hlen, hshift P, hshift Q]
  exact (hlip (P - c₀) (Q - c₀)).trans_eq (by rw [sub_sub_sub_cancel_right])

/-- Optimal $C^{2,1}(\Omega)$ regularity of `radialPowerTest3` ($f_3$) on every planar convex body
$\Omega$. -/
theorem memCd1_two_radialPowerTest3 {Ω : Set (Euc 2)} (hΩ : IsConvexBody Ω) :
    MemCd1 2 2 Ω radialPowerTest3 := by
  rw [show radialPowerTest3 = fun P : Euc 2 ↦ ‖P - unitSquareCenter‖ ^ 3 from
    funext radialPowerTest3_eq_norm_pow]
  exact memCd1_shifted_norm_odd_pow (m := 1) le_rfl unitSquareCenter hΩ
/-- Optimal $C^{6,1}(\Omega)$ regularity of `radialPowerTest7` ($f_4$) on every planar convex body
$\Omega$. -/
theorem memCd1_six_radialPowerTest7 {Ω : Set (Euc 2)} (hΩ : IsConvexBody Ω) :
    MemCd1 2 6 Ω radialPowerTest7 := by
  rw [show radialPowerTest7 = fun P : Euc 2 ↦ ‖P - unitSquareCenter‖ ^ 7 from
    funext radialPowerTest7_eq_norm_pow]
  exact memCd1_shifted_norm_odd_pow (m := 3) (by omega) unitSquareCenter hΩ

private lemma not_contDiffOn_unitSquare_norm_odd_pow (k : ℕ) :
    ¬ ContDiffOn ℝ (2 * k + 1) (fun P : Euc 2 ↦ ‖P - unitSquareCenter‖ ^ (2 * k + 1))
        (planarBox 0 1 0 1) := by
  intro hf
  have hmem_int : unitSquareCenter ∈ interior (planarBox 0 1 0 1) :=
    mem_interior.mpr ⟨{P | P 0 ∈ Set.Ioo 0 1 ∧ P 1 ∈ Set.Ioo 0 1},
      fun P hP ↦ ⟨Set.Ioo_subset_Icc_self hP.1, Set.Ioo_subset_Icc_self hP.2⟩,
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)), by norm_num, by norm_num⟩
  have hf_at := hf.contDiffAt (mem_interior_iff_mem_nhds.mp hmem_int)
  let γ : ℝ → Euc 2 := fun t ↦ unitSquareCenter + t • eSingle (0 : Fin 2)
  have hγ : ContDiffAt ℝ (2 * k + 1) γ 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have habs_cd : ContDiffAt ℝ (2 * k + 1) (fun t : ℝ ↦ |t| ^ (2 * k + 1)) 0 := by
    have hcomp : ContDiffAt ℝ (2 * k + 1)
        ((fun P : Euc 2 ↦ ‖P - unitSquareCenter‖ ^ (2 * k + 1)) ∘ γ) 0 := by
      refine ContDiffAt.comp 0 ?_ hγ; rw [show γ 0 = unitSquareCenter by simp [γ]]; exact hf_at
    convert hcomp using 1; ext t; simp [γ, norm_smul, Real.norm_eq_abs]
  have hpos_eq : (fun t : ℝ ↦ (max t 0) ^ (((2 * k + 1 : ℕ) : ℝ))) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * (|t| ^ (2 * k + 1) + t ^ (2 * k + 1)) := funext fun t ↦ by
    rw [Real.rpow_natCast]; rcases le_or_gt 0 t with ht | ht
    · rw [max_eq_left ht, abs_of_nonneg ht]; ring
    · rw [max_eq_right ht.le, abs_of_neg ht, Odd.neg_pow ⟨k, rfl⟩, zero_pow (by omega)]; ring
  have hpos_cd : ContDiffAt ℝ (2 * k + 1)
      (fun t : ℝ ↦ (max t 0) ^ (((2 * k + 1 : ℕ) : ℝ))) 0 := by
    rw [hpos_eq]; exact contDiffAt_const.mul (habs_cd.add (contDiffAt_id.pow (2 * k + 1)))
  exact not_contDiffAt_posPart_pow (n := 2 * k + 1) (by omega) hpos_cd

/-- Sharpness of $f_3 \in C^2([0, 1]^2)$: `radialPowerTest3` is not $C^3$ on $[0, 1]^2$. -/
theorem not_contDiffOn_three_radialPowerTest3 :
    ¬ ContDiffOn ℝ 3 radialPowerTest3 (planarBox 0 1 0 1) := by
  rw [show radialPowerTest3 = fun P : Euc 2 ↦ ‖P - unitSquareCenter‖ ^ 3 from
    funext radialPowerTest3_eq_norm_pow]
  exact not_contDiffOn_unitSquare_norm_odd_pow 1
/-- Sharpness of $f_4 \in C^6([0, 1]^2)$: `radialPowerTest7` is not $C^7$ on $[0, 1]^2$. -/
theorem not_contDiffOn_seven_radialPowerTest7 :
    ¬ ContDiffOn ℝ 7 radialPowerTest7 (planarBox 0 1 0 1) := by
  rw [show radialPowerTest7 = fun P : Euc 2 ↦ ‖P - unitSquareCenter‖ ^ 7 from
    funext radialPowerTest7_eq_norm_pow]
  exact not_contDiffOn_unitSquare_norm_odd_pow 3

/-! ### 6. Section 3 Curved Nonstandard Domains: Circular Lune and Asymmetric Annulus -/

/-- Closed planar disk minus open planar disk
$\overline{B}_{r_1}(c_1) \setminus B_{r_2}(c_2) \subset \mathbb{R}^2$. -/
noncomputable def diskDifference (c₁ : Euc 2) (r₁ : ℝ) (c₂ : Euc 2) (r₂ : ℝ) : Set (Euc 2) :=
  Metric.closedBall c₁ r₁ \ Metric.ball c₂ r₂
theorem diskDifference_def (c₁ : Euc 2) (r₁ : ℝ) (c₂ : Euc 2) (r₂ : ℝ) :
    diskDifference c₁ r₁ c₂ r₂ = Metric.closedBall c₁ r₁ \ Metric.ball c₂ r₂ := rfl
@[simp, grind =] theorem mem_diskDifference_iff {c₁ c₂ P : Euc 2} {r₁ r₂ : ℝ} :
    P ∈ diskDifference c₁ r₁ c₂ r₂ ↔ dist P c₁ ≤ r₁ ∧ r₂ ≤ dist P c₂ := by
  rw [diskDifference_def, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, not_lt]
/-- Every `diskDifference c₁ r₁ c₂ r₂` is compact in $\mathbb{R}^2$. -/
theorem isCompact_diskDifference (c₁ : Euc 2) (r₁ : ℝ) (c₂ : Euc 2) (r₂ : ℝ) :
    IsCompact (diskDifference c₁ r₁ c₂ r₂) :=
  (isCompact_closedBall c₁ r₁).of_isClosed_subset
    (Metric.isClosed_closedBall.sdiff Metric.isOpen_ball) Set.sdiff_subset

/-- Geometric configuration of a circular lune: two positive-radius circles intersecting
transversally ($|r_1 - r_2| < \|c_1 - c_2\|_2 < r_1 + r_2$). -/
def IsCircularLuneDomain (c₁ : Euc 2) (r₁ : ℝ) (c₂ : Euc 2) (r₂ : ℝ) : Prop :=
  |r₁ - r₂| < dist c₁ c₂ ∧ dist c₁ c₂ < r₁ + r₂ ∧ 0 < r₁ ∧ 0 < r₂
theorem isCircularLuneDomain_def (c₁ : Euc 2) (r₁ : ℝ) (c₂ : Euc 2) (r₂ : ℝ) :
    IsCircularLuneDomain c₁ r₁ c₂ r₂ =
      (|r₁ - r₂| < dist c₁ c₂ ∧ dist c₁ c₂ < r₁ + r₂ ∧ 0 < r₁ ∧ 0 < r₂) := rfl
@[simp, grind =] theorem isCircularLuneDomain_iff {c₁ c₂ : Euc 2} {r₁ r₂ : ℝ} :
    IsCircularLuneDomain c₁ r₁ c₂ r₂ ↔
      |r₁ - r₂| < dist c₁ c₂ ∧ dist c₁ c₂ < r₁ + r₂ ∧ 0 < r₁ ∧ 0 < r₂ := Iff.rfl

/-- Geometric configuration of an asymmetric circular annulus: a positive-radius inner disk with
distinct center strictly contained inside the outer disk ($c_1 \ne c_2$ and
$\|c_1 - c_2\|_2 + r_2 < r_1$). -/
def IsAsymmetricAnnulusDomain (c₁ : Euc 2) (r₁ : ℝ) (c₂ : Euc 2) (r₂ : ℝ) : Prop :=
  c₁ ≠ c₂ ∧ 0 < r₂ ∧ dist c₁ c₂ + r₂ < r₁
theorem isAsymmetricAnnulusDomain_def (c₁ : Euc 2) (r₁ : ℝ) (c₂ : Euc 2) (r₂ : ℝ) :
    IsAsymmetricAnnulusDomain c₁ r₁ c₂ r₂ = (c₁ ≠ c₂ ∧ 0 < r₂ ∧ dist c₁ c₂ + r₂ < r₁) := rfl
@[simp, grind =] theorem isAsymmetricAnnulusDomain_iff {c₁ c₂ : Euc 2} {r₁ r₂ : ℝ} :
    IsAsymmetricAnnulusDomain c₁ r₁ c₂ r₂ ↔ c₁ ≠ c₂ ∧ 0 < r₂ ∧ dist c₁ c₂ + r₂ < r₁ := Iff.rfl

private lemma interior_diskDifference_nonempty_of_bounds {c₁ c₂ : Euc 2} {r₁ r₂ : ℝ}
    (hd_pos : 0 < dist c₁ c₂) (hlt_sum : dist c₁ c₂ < r₁ + r₂)
    (hdiff_lt : r₂ - r₁ < dist c₁ c₂) : (interior (diskDifference c₁ r₁ c₂ r₂)).Nonempty := by
  let d : ℝ := dist c₁ c₂; have hd_eq : ‖c₁ - c₂‖ = d := dist_eq_norm c₁ c₂ ▸ rfl
  let u : Euc 2 := d⁻¹ • (c₁ - c₂)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, hd_eq, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le),
      inv_mul_cancel₀ hd_pos.ne']
  let t : ℝ := (r₁ + r₂ - d) / 2
  have ht_pos : 0 < t := by dsimp only [t, d]; linarith
  have ht_lt : t < r₁ := by dsimp only [t, d]; linarith
  have hdt_gt : r₂ < d + t := by dsimp only [t, d]; linarith
  let P : Euc 2 := c₁ + t • u
  refine ⟨P, mem_interior.mpr ⟨Metric.ball c₁ r₁ \ Metric.closedBall c₂ r₂,
    fun Q hQ ↦ ⟨Metric.ball_subset_closedBall hQ.1,
      fun hQb ↦ hQ.2 (Metric.ball_subset_closedBall hQb)⟩,
    Metric.isOpen_ball.sdiff Metric.isClosed_closedBall, ?_, ?_⟩⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]; exact ht_lt
  · rw [Metric.mem_closedBall, not_le, dist_eq_norm]
    have hc : c₁ - c₂ = d • u := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
    have hP_sub : P - c₂ = (d + t) • u := by
      rw [show P - c₂ = (c₁ - c₂) + t • u by simp [P, add_sub_right_comm], hc, ← add_smul]
    rw [hP_sub, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ d + t), hu_norm, mul_one]
    exact hdt_gt

/-- Every circular lune domain has nonempty interior. -/
theorem IsCircularLuneDomain.interior_nonempty {c₁ c₂ : Euc 2} {r₁ r₂ : ℝ}
    (h : IsCircularLuneDomain c₁ r₁ c₂ r₂) : (interior (diskDifference c₁ r₁ c₂ r₂)).Nonempty :=
  interior_diskDifference_nonempty_of_bounds (lt_of_le_of_lt (abs_nonneg _) h.1) h.2.1
    (by linarith [(abs_lt.mp h.1).1])
/-- Every asymmetric circular annulus domain has nonempty interior. -/
theorem IsAsymmetricAnnulusDomain.interior_nonempty {c₁ c₂ : Euc 2} {r₁ r₂ : ℝ}
    (h : IsAsymmetricAnnulusDomain c₁ r₁ c₂ r₂) :
    (interior (diskDifference c₁ r₁ c₂ r₂)).Nonempty := by
  have hd_pos : 0 < dist c₁ c₂ := dist_pos.mpr h.1
  exact interior_diskDifference_nonempty_of_bounds hd_pos (by linarith [h.2.1, h.2.2])
    (by linarith [hd_pos, h.2.2])

/-- Concrete circular lune benchmark domain $\overline{B}_1(0, 0) \setminus B_1(1, 0)$. -/
noncomputable def benchmarkCircularLune : Set (Euc 2) :=
  diskDifference 0 1 (WithLp.toLp 2 ![1, 0]) 1
theorem benchmarkCircularLune_def :
    benchmarkCircularLune = diskDifference 0 1 (WithLp.toLp 2 ![1, 0]) 1 := rfl
/-- Concrete asymmetric circular annulus benchmark domain
$\overline{B}_2(0, 0) \setminus B_{1/2}(1/2, 0)$. -/
noncomputable def benchmarkAsymmetricAnnulus : Set (Euc 2) :=
  diskDifference 0 2 (WithLp.toLp 2 ![1 / 2, 0]) (1 / 2)
theorem benchmarkAsymmetricAnnulus_def :
    benchmarkAsymmetricAnnulus = diskDifference 0 2 (WithLp.toLp 2 ![1 / 2, 0]) (1 / 2) := rfl

private lemma dist_toLp_fin2_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (WithLp.toLp 2 ![x₁, y₁] : Euc 2) (WithLp.toLp 2 ![x₂, y₂]) ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
private lemma zero_eq_toLp_fin2 : (0 : Euc 2) = WithLp.toLp 2 ![0, 0] := by
  ext i; fin_cases i <;> rfl
private lemma not_convex_diskDifference_zero_axis {r₁ a r₂ x₀ y₀ : ℝ}
    (hr₁ : 0 ≤ r₁) (h_out : x₀ ^ 2 + y₀ ^ 2 ≤ r₁ ^ 2)
    (h_in : r₂ ^ 2 ≤ (x₀ - a) ^ 2 + y₀ ^ 2) (h_mid : (x₀ - a) ^ 2 < r₂ ^ 2) (hr₂ : 0 ≤ r₂) :
    ¬ Convex ℝ (diskDifference 0 r₁ (WithLp.toLp 2 ![a, 0]) r₂) := by
  intro hconv; let c₂ : Euc 2 := WithLp.toLp 2 ![a, 0]
  let Ppos : Euc 2 := WithLp.toLp 2 ![x₀, y₀]; let Pneg : Euc 2 := WithLp.toLp 2 ![x₀, -y₀]
  have hmem (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
      (WithLp.toLp 2 ![x₀, sgn * y₀] : Euc 2) ∈ diskDifference 0 r₁ c₂ r₂ := by
    rw [mem_diskDifference_iff]
    have h1 : dist (WithLp.toLp 2 ![x₀, sgn * y₀] : Euc 2) 0 ^ 2 ≤ r₁ ^ 2 := by
      rw [zero_eq_toLp_fin2, dist_toLp_fin2_sq, sub_zero, sub_zero, mul_pow, hsgn, one_mul]
      exact h_out
    have h2 : r₂ ^ 2 ≤ dist (WithLp.toLp 2 ![x₀, sgn * y₀] : Euc 2) c₂ ^ 2 := by
      rw [dist_toLp_fin2_sq, sub_zero, mul_pow, hsgn, one_mul]; exact h_in
    exact ⟨by nlinarith [dist_nonneg (x := (WithLp.toLp 2 ![x₀, sgn * y₀] : Euc 2)) (y := 0)],
      by nlinarith [dist_nonneg (x := (WithLp.toLp 2 ![x₀, sgn * y₀] : Euc 2)) (y := c₂)]⟩
  have hPpos : Ppos ∈ diskDifference 0 r₁ c₂ r₂ := by simpa [Ppos] using hmem 1 (by norm_num)
  have hPneg : Pneg ∈ diskDifference 0 r₁ c₂ r₂ := by simpa [Pneg] using hmem (-1) (by norm_num)
  have hmid := hconv hPpos hPneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid_eq : (1 / 2 : ℝ) • Ppos + (1 / 2 : ℝ) • Pneg = WithLp.toLp 2 ![x₀, 0] := by
    ext i; fin_cases i <;>
      (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Ppos, Pneg, Fin.zero_eta,
        Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
  rw [hmid_eq, mem_diskDifference_iff] at hmid
  have hlt : dist (WithLp.toLp 2 ![x₀, 0] : Euc 2) c₂ ^ 2 < r₂ ^ 2 := by
    rw [dist_toLp_fin2_sq]; linarith
  nlinarith [hmid.2, dist_nonneg (x := (WithLp.toLp 2 ![x₀, 0] : Euc 2)) (y := c₂)]

/-- `benchmarkCircularLune` satisfies `IsCircularLuneDomain`. -/
theorem isCircularLuneDomain_benchmarkCircularLune :
    IsCircularLuneDomain 0 1 (WithLp.toLp 2 ![1, 0]) 1 := by
  have hsq : dist (0 : Euc 2) (WithLp.toLp 2 ![1, 0]) ^ 2 = 1 := by
    rw [zero_eq_toLp_fin2, dist_toLp_fin2_sq]; norm_num
  have hd : dist (0 : Euc 2) (WithLp.toLp 2 ![1, 0]) = 1 := by
    nlinarith [dist_nonneg (x := (0 : Euc 2)) (y := WithLp.toLp 2 ![1, 0])]
  rw [isCircularLuneDomain_iff, hd]; norm_num
/-- Compactness of `benchmarkCircularLune`. -/
theorem isCompact_benchmarkCircularLune : IsCompact benchmarkCircularLune :=
  isCompact_diskDifference _ _ _ _
/-- Nonempty interior of `benchmarkCircularLune`. -/
theorem nonempty_interior_benchmarkCircularLune : (interior benchmarkCircularLune).Nonempty :=
  isCircularLuneDomain_benchmarkCircularLune.interior_nonempty
/-- `benchmarkCircularLune` is non-convex in $\mathbb{R}^2$. -/
theorem not_convex_benchmarkCircularLune : ¬ Convex ℝ benchmarkCircularLune := by
  rw [benchmarkCircularLune_def]
  exact not_convex_diskDifference_zero_axis (x₀ := 1 / 5) (y₀ := 4 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `benchmarkAsymmetricAnnulus` satisfies `IsAsymmetricAnnulusDomain`. -/
theorem isAsymmetricAnnulusDomain_benchmarkAsymmetricAnnulus :
    IsAsymmetricAnnulusDomain 0 2 (WithLp.toLp 2 ![1 / 2, 0]) (1 / 2) := by
  have hsq : dist (0 : Euc 2) (WithLp.toLp 2 ![1 / 2, 0]) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [zero_eq_toLp_fin2, dist_toLp_fin2_sq]; norm_num
  have hd : dist (0 : Euc 2) (WithLp.toLp 2 ![1 / 2, 0]) = 1 / 2 := by
    nlinarith [dist_nonneg (x := (0 : Euc 2)) (y := WithLp.toLp 2 ![1 / 2, 0])]
  rw [isAsymmetricAnnulusDomain_iff, hd]; refine ⟨fun h0 ↦ ?_, by norm_num, by norm_num⟩
  have hc := congrArg (fun v : Euc 2 ↦ v 0) h0; norm_num at hc
/-- Compactness of `benchmarkAsymmetricAnnulus`. -/
theorem isCompact_benchmarkAsymmetricAnnulus : IsCompact benchmarkAsymmetricAnnulus :=
  isCompact_diskDifference _ _ _ _
/-- Nonempty interior of `benchmarkAsymmetricAnnulus`. -/
theorem nonempty_interior_benchmarkAsymmetricAnnulus :
    (interior benchmarkAsymmetricAnnulus).Nonempty :=
  isAsymmetricAnnulusDomain_benchmarkAsymmetricAnnulus.interior_nonempty
/-- `benchmarkAsymmetricAnnulus` is non-convex in $\mathbb{R}^2$. -/
theorem not_convex_benchmarkAsymmetricAnnulus : ¬ Convex ℝ benchmarkAsymmetricAnnulus := by
  rw [benchmarkAsymmetricAnnulus_def]
  exact not_convex_diskDifference_zero_axis (x₀ := 1 / 2) (y₀ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2307_07203
