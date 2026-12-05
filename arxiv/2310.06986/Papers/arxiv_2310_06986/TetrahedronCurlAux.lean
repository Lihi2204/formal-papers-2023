module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Haubold, Sven Beuchler, Joachim
   Schöberl, "High Order Biorthogonal Functions in \({H}\)(curl)", arXiv:2310.06986,
   https://arxiv.org/abs/2310.06986, DOI: https://doi.org/10.1137/23m1606794. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06986.DuffyCalculus
public import Papers.arxiv_2310_06986.PetrovGalerkin

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Tetrahedral `H(curl)` Auxiliary Primal and Dual Basis Functions

Formalizes the first half of Section 4.3 of `arXiv:2310.06986` (`main.tex:621-767`) under standard
Lean axioms: the tetrahedral Duffy factors `f_i`, `g_{ij}`, `h_{ijk}` and their classical
gradients (`main.tex:636-649`), the primal basis functions (`Dual:TetBasis`) with vanishing
tangential traces on all four boundary faces of `refTetrahedron`, the auxiliary dual polynomials
`Q_{m-1,1}` and `Q_{m,2}` (`def:Qm1`, `def:Qm2`), the auxiliary dual vector fields
`\tilde{b}^{\blacktriangle,I}`, `\tilde{b}^{\blacktriangle,II}`, `\tilde{b}^{\blacktriangle,III}`
(`Tab:DualTet`), and all nine biorthogonality pairings of Lemma 4.11 (`Dual:tetcor`).

## Source correspondence

* `main.tex:624-649` (`Dual:TetBasis`): `tetF`, `tetG`, `tetH`, `tetWhitneyEdge`,
  `tetCurlAuxI`, `tetCurlAuxII`, `tetCurlAuxIII`, `tetCurlBasisI`–`tetCurlBasisIV`.
* `main.tex:710-754` (`def:Qm2`, `def:Qm1`, `Tab:DualTet`): `tetQ1`, `tetQ2`, `tetDualB`,
  `tetDualC`, `tetDualD`.
* `main.tex:756-767` (`Dual:tetcor`): the nine `l2InnerVec_tetCurlAux*_tetDual*` theorems.

## Formalization Notes

See `README.md#formalization-notes` and `TetrahedronCurl.lean` for compiling counterexamples
to the literal printed displays at `main.tex:750, 776, 780, 841, 844, 860, 877, 887`.
-/

public section

namespace Papers.arxiv_2310_06986

open Polynomial MeasureTheory Set

private lemma contPoly2 (P : ℝ[X]) : Continuous (fun p : Vec3 ↦ P.eval (p 2)) :=
  P.continuous.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2)

private lemma cont_tet_scale_x (P : ℝ[X]) {d : ℕ} (hd : P.natDegree ≤ d) :
    ContinuousOn
      (fun p : Vec3 ↦ P.eval (4 * p 0 / (1 - 2 * p 1 - p 2)) * ((1 - 2 * p 1 - p 2) / 4) ^ d)
      refTetrahedron :=
  continuousOn_refTetrahedron_scale_x hd

private lemma cont_tet_scale_y (P : ℝ[X]) {d : ℕ} (hd : P.natDegree ≤ d) :
    ContinuousOn (fun p : Vec3 ↦ P.eval (2 * p 1 / (1 - p 2)) * ((1 - p 2) / 2) ^ d)
      refTetrahedron :=
  continuousOn_refTetrahedron_scale_y hd

private lemma half_sub_pow_add2 {a b c : ℕ} (h : c = 2 + a + b) (z : ℝ) :
    ((1 - z) / 2) ^ c = ((1 - z) / 2) ^ 2 * (((1 - z) / 2) ^ a * ((1 - z) / 2) ^ b) := by
  rw [h, pow_add, pow_add]; ring

private lemma half_sub_pow_add1 {a b c : ℕ} (h : c = 1 + a + b) (χ : ℝ) :
    ((1 - χ) / 2) ^ c = ((1 - χ) / 2) * (((1 - χ) / 2) ^ a * ((1 - χ) / 2) ^ b) := by
  rw [h, pow_add, pow_add, pow_one]; ring

/-! ### 1. Tetrahedral Duffy Factors, Gradients, and Whitney Edge Function -/

/-- Tetrahedral Duffy factor `f_i(x, y, z) = \hat{L}_i(4x/(1-2y-z)) ((1-2y-z)/4)^i`. -/
noncomputable def tetF (i : ℕ) (p : Vec3) : ℝ :=
  (integratedLegendrePoly i).eval (4 * p 0 / (1 - 2 * p 1 - p 2)) * ((1 - 2 * p 1 - p 2) / 4) ^ i
/-- Definitional formula for `tetF`. -/
theorem tetF_def (i : ℕ) (p : Vec3) : tetF i p =
    (integratedLegendrePoly i).eval (4 * p 0 / (1 - 2 * p 1 - p 2)) *
      ((1 - 2 * p 1 - p 2) / 4) ^ i := by rfl
/-- Continuity of `tetF i` on `refTetrahedron`. -/
theorem continuousOn_tetF (i : ℕ) : ContinuousOn (tetF i) refTetrahedron :=
  cont_tet_scale_x _ (natDegree_integratedLegendrePoly_le i)
/-- Evaluation of `tetF i` in tetrahedral Duffy coordinates away from `\chi = 1, z = 1`. -/
theorem tetF_duffy (i : ℕ) {η χ z : ℝ} (hχ : χ ≠ 1) (hz : z ≠ 1) :
    tetF i (duffyTet η χ z) =
      (integratedLegendrePoly i).eval η * ((1 - χ) / 2) ^ i * ((1 - z) / 2) ^ i := by
  rw [tetF, four_mul_duffyTet_div hχ hz, one_sub_two_duffyTet_sub_eq, mul_pow, mul_assoc]

/-- Tetrahedral Duffy factor `g_{ij}(y, z) = \hat{P}_j^{2i}(2y/(1-z)) ((1-z)/2)^j`. -/
noncomputable def tetG (i j : ℕ) (p : Vec3) : ℝ :=
  (integratedJacobiPoly (2 * (i : ℝ)) j).eval (2 * p 1 / (1 - p 2)) * ((1 - p 2) / 2) ^ j
/-- Definitional formula for `tetG`. -/
theorem tetG_def (i j : ℕ) (p : Vec3) : tetG i j p =
    (integratedJacobiPoly (2 * (i : ℝ)) j).eval (2 * p 1 / (1 - p 2)) * ((1 - p 2) / 2) ^ j := by
  rfl
/-- Continuity of `tetG i j` on `refTetrahedron`. -/
theorem continuousOn_tetG (i j : ℕ) : ContinuousOn (tetG i j) refTetrahedron :=
  cont_tet_scale_y _ (natDegree_integratedJacobiPoly_le _ j)
/-- Evaluation of `tetG i j` in tetrahedral Duffy coordinates away from `z = 1`. -/
theorem tetG_duffy (i j : ℕ) {η χ z : ℝ} (hz : z ≠ 1) :
    tetG i j (duffyTet η χ z) =
      (integratedJacobiPoly (2 * (i : ℝ)) j).eval χ * ((1 - z) / 2) ^ j := by
  rw [tetG, two_mul_duffyTet_div hz, duffyTet_two]

/-- Tetrahedral vertical factor `h_{ijk}(z) = \hat{P}_k^{2i+2j}(z)`. -/
noncomputable def tetH (i j k : ℕ) (p : Vec3) : ℝ :=
  (integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) k).eval (p 2)
/-- Definitional formula for `tetH`. -/
theorem tetH_def (i j k : ℕ) (p : Vec3) :
    tetH i j k p = (integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) k).eval (p 2) := by rfl
/-- Continuity of `tetH i j k` on `refTetrahedron`. -/
theorem continuousOn_tetH (i j k : ℕ) : ContinuousOn (tetH i j k) refTetrahedron :=
  (contPoly2 _).continuousOn
/-- Evaluation of `tetH i j k` in tetrahedral Duffy coordinates. -/
theorem tetH_duffy (i j k : ℕ) (η χ z : ℝ) :
    tetH i j k (duffyTet η χ z) = (integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) k).eval z := by
  simp [tetH]

/-- Polynomial `(\chi / 2) P_{j-1}^{(\alpha, 0)}(\chi) - (j / 2) \hat{P}_j^{\alpha}(\chi)`
appearing in the third component of `\nabla g_{ij}`. -/
noncomputable def tetGDerivZPoly (α : ℝ) (j : ℕ) : ℝ[X] :=
  (Polynomial.C (1 / 2 : ℝ) * Polynomial.X) * Polynomial.jacobiPoly ℝ α 0 (j - 1) -
    Polynomial.C ((j : ℝ) / 2) * integratedJacobiPoly α j

/-- Evaluation formula for `tetGDerivZPoly`. -/
theorem eval_tetGDerivZPoly (α : ℝ) (j : ℕ) (χ : ℝ) :
    (tetGDerivZPoly α j).eval χ =
      χ / 2 * (Polynomial.jacobiPoly ℝ α 0 (j - 1)).eval χ -
        ((j : ℝ) / 2) * (integratedJacobiPoly α j).eval χ := by
  simp only [tetGDerivZPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

/-- Degree bound `\deg(\mathrm{tetGDerivZPoly}\ \alpha\ j) \le j - 1` for `1 \le j` (the
degree-`j` leading terms cancel identically). -/
theorem natDegree_tetGDerivZPoly_le (α : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    (tetGDerivZPoly α j).natDegree ≤ j - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hder : Polynomial.jacobiPoly ℝ α 0 (j - 1) = (integratedJacobiPoly α j).derivative :=
    (derivative_integratedJacobiPoly α hj).symm
  rw [tetGDerivZPoly, hder, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul, Polynomial.coeff_derivative, Polynomial.coeff_C_mul]
  rcases eq_or_lt_of_le (by omega : j ≤ k + 1) with hjk | hlt
  · subst hjk; push_cast; ring
  · have h0 : (integratedJacobiPoly α j).coeff (k + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_integratedJacobiPoly_le α j) hlt)
    rw [h0]; ring

/-- `HasGradientAt` formula for `tetF i` when `2 ≤ i` and `1 - 2 p 1 - p 2 ≠ 0`. -/
theorem hasGradientAt_tetF {i : ℕ} (hi : 2 ≤ i) {p : Vec3} (hp : 1 - 2 * p 1 - p 2 ≠ 0) :
    HasGradientAt (tetF i)
      (((1 - 2 * p 1 - p 2) / 4) ^ (i - 1) •
        vec3 ((legendrePoly (i - 1)).eval (4 * p 0 / (1 - 2 * p 1 - p 2)))
          ((1 / 2 : ℝ) * (legendrePoly (i - 2)).eval (4 * p 0 / (1 - 2 * p 1 - p 2)))
          ((1 / 4 : ℝ) * (legendrePoly (i - 2)).eval (4 * p 0 / (1 - 2 * p 1 - p 2)))) p := by
  change HasGradientAt (fun q : Vec3 ↦ (integratedLegendrePoly i).eval
    (4 * q 0 / (1 - 2 * q 1 - q 2)) * ((1 - 2 * q 1 - q 2) / 4) ^ i) _ p
  convert hasGradientAt_vec3_scale_x (integratedLegendrePoly i) (by omega : 1 ≤ i) hp using 1
  rw [derivative_integratedLegendrePoly (by omega)]
  refine ext_vec3 ?_ ?_ ?_ <;> simp only [vec3_smul, vec3_zero, vec3_one, vec3_two]
  · ring
  · rw [mul_eval_legendrePoly_sub_integratedLegendrePoly hi]; ring
  · rw [mul_eval_legendrePoly_sub_integratedLegendrePoly hi]; ring

/-- Gradient formula for `tetF i` when `2 ≤ i` and `1 - 2 p 1 - p 2 ≠ 0`. -/
theorem gradient_tetF {i : ℕ} (hi : 2 ≤ i) {p : Vec3} (hp : 1 - 2 * p 1 - p 2 ≠ 0) :
    gradient (tetF i) p =
      ((1 - 2 * p 1 - p 2) / 4) ^ (i - 1) •
        vec3 ((legendrePoly (i - 1)).eval (4 * p 0 / (1 - 2 * p 1 - p 2)))
          ((1 / 2 : ℝ) * (legendrePoly (i - 2)).eval (4 * p 0 / (1 - 2 * p 1 - p 2)))
          ((1 / 4 : ℝ) * (legendrePoly (i - 2)).eval (4 * p 0 / (1 - 2 * p 1 - p 2))) :=
  (hasGradientAt_tetF hi hp).gradient

/-- `HasGradientAt` formula for `tetG i j` when `1 ≤ j` and `p 2 ≠ 1`. -/
theorem hasGradientAt_tetG (i : ℕ) {j : ℕ} (hj : 1 ≤ j) {p : Vec3} (hp : p 2 ≠ 1) :
    HasGradientAt (tetG i j)
      (((1 - p 2) / 2) ^ (j - 1) •
        vec3 0 ((Polynomial.jacobiPoly ℝ (2 * (i : ℝ)) 0 (j - 1)).eval (2 * p 1 / (1 - p 2)))
          ((tetGDerivZPoly (2 * (i : ℝ)) j).eval (2 * p 1 / (1 - p 2)))) p := by
  change HasGradientAt (fun q : Vec3 ↦ (integratedJacobiPoly (2 * (i : ℝ)) j).eval
    (2 * q 1 / (1 - q 2)) * ((1 - q 2) / 2) ^ j) _ p
  convert hasGradientAt_vec3_scale_y (integratedJacobiPoly (2 * (i : ℝ)) j) hj hp using 1
  rw [derivative_integratedJacobiPoly _ hj, eval_tetGDerivZPoly]
  refine ext_vec3 ?_ ?_ ?_ <;> simp only [vec3_smul, vec3_zero, vec3_one, vec3_two] <;> ring

/-- Gradient formula for `tetG i j` when `1 ≤ j` and `p 2 ≠ 1`. -/
theorem gradient_tetG (i : ℕ) {j : ℕ} (hj : 1 ≤ j) {p : Vec3} (hp : p 2 ≠ 1) :
    gradient (tetG i j) p =
      ((1 - p 2) / 2) ^ (j - 1) •
        vec3 0 ((Polynomial.jacobiPoly ℝ (2 * (i : ℝ)) 0 (j - 1)).eval (2 * p 1 / (1 - p 2)))
          ((tetGDerivZPoly (2 * (i : ℝ)) j).eval (2 * p 1 / (1 - p 2))) :=
  (hasGradientAt_tetG i hj hp).gradient

/-- `HasGradientAt` formula for `tetH i j k` when `1 ≤ k`. -/
theorem hasGradientAt_tetH (i j : ℕ) {k : ℕ} (hk : 1 ≤ k) (p : Vec3) :
    HasGradientAt (tetH i j k)
      (vec3 0 0
        ((Polynomial.jacobiPoly ℝ (2 * (i : ℝ) + 2 * (j : ℝ)) 0 (k - 1)).eval (p 2))) p := by
  change HasGradientAt (fun q : Vec3 ↦
    (integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) k).eval (q 2)) _ p
  simpa [derivative_integratedJacobiPoly _ hk] using
    hasGradientAt_vec3_trd (integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) k) p

/-- Gradient formula for `tetH i j k` when `1 ≤ k`. -/
theorem gradient_tetH (i j : ℕ) {k : ℕ} (hk : 1 ≤ k) (p : Vec3) :
    gradient (tetH i j k) p =
      vec3 0 0 ((Polynomial.jacobiPoly ℝ (2 * (i : ℝ) + 2 * (j : ℝ)) 0 (k - 1)).eval (p 2)) :=
  (hasGradientAt_tetH i j hk p).gradient

/-- Lowest-order Nédélec / Whitney edge vector on edge `[1, 2]` of `refTetrahedron`,
normalized as `((1 - 2y - z) / 4, x / 2, x / 4) = 2 (\lambda_1 \nabla\lambda_2 - \lambda_2
\nabla\lambda_1)`. -/
noncomputable def tetWhitneyEdge (p : Vec3) : Vec3 :=
  vec3 ((1 - 2 * p 1 - p 2) / 4) (p 0 / 2) (p 0 / 4)
/-- Definitional formula for `tetWhitneyEdge`. -/
theorem tetWhitneyEdge_def (p : Vec3) :
    tetWhitneyEdge p = vec3 ((1 - 2 * p 1 - p 2) / 4) (p 0 / 2) (p 0 / 4) := by rfl
/-- Continuity of `tetWhitneyEdge` on `refTetrahedron`. -/
theorem continuousOn_tetWhitneyEdge : ContinuousOn tetWhitneyEdge refTetrahedron := by
  refine ContinuousOn.vec3 ?_ ?_ ?_
  · exact (((continuousOn_const.sub (continuousOn_const.mul
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).continuousOn)).sub
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 2).continuousOn).div_const 4)
  · exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).continuousOn.div_const 2
  · exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).continuousOn.div_const 4
/-- Evaluation of `tetWhitneyEdge` in tetrahedral Duffy coordinates. -/
theorem tetWhitneyEdge_duffy (η χ z : ℝ) :
    tetWhitneyEdge (duffyTet η χ z) =
      (((1 - χ) / 2) * ((1 - z) / 2)) • vec3 1 (η / 2) (η / 4) := by
  refine ext_vec3 ?_ ?_ ?_ <;> simp only [tetWhitneyEdge, vec3_zero, vec3_one, vec3_two,
    vec3_smul, duffyTet_zero, duffyTet_one, duffyTet_two] <;> ring

/-! ### 2. Auxiliary and Primal Tetrahedral `H(curl)` Basis Functions (`Dual:TetBasis`) -/

/-- Auxiliary type-I primal field
`\tilde{v}_{ijk}^{\blacktriangle, I} = (\nabla f_i) g_{ij} h_{ijk}`. -/
noncomputable def tetCurlAuxI (i j k : ℕ) (p : Vec3) : Vec3 :=
  let η := 4 * p 0 / (1 - 2 * p 1 - p 2)
  let wx := ((1 - 2 * p 1 - p 2) / 4) ^ (i - 1)
  let gh := tetG i j p * tetH i j k p
  vec3 ((legendrePoly (i - 1)).eval η * wx * gh)
    ((1 / 2 : ℝ) * ((legendrePoly (i - 2)).eval η * wx) * gh)
    ((1 / 4 : ℝ) * ((legendrePoly (i - 2)).eval η * wx) * gh)
/-- Definitional formula for `tetCurlAuxI`. -/
theorem tetCurlAuxI_def (i j k : ℕ) (p : Vec3) : tetCurlAuxI i j k p =
    vec3 ((legendrePoly (i - 1)).eval (4 * p 0 / (1 - 2 * p 1 - p 2)) *
        ((1 - 2 * p 1 - p 2) / 4) ^ (i - 1) * (tetG i j p * tetH i j k p))
      ((1 / 2 : ℝ) * ((legendrePoly (i - 2)).eval (4 * p 0 / (1 - 2 * p 1 - p 2)) *
        ((1 - 2 * p 1 - p 2) / 4) ^ (i - 1)) * (tetG i j p * tetH i j k p))
      ((1 / 4 : ℝ) * ((legendrePoly (i - 2)).eval (4 * p 0 / (1 - 2 * p 1 - p 2)) *
        ((1 - 2 * p 1 - p 2) / 4) ^ (i - 1)) * (tetG i j p * tetH i j k p)) := by rfl

/-- Auxiliary type-II primal field
`\tilde{v}_{ijk}^{\blacktriangle, II} = f_i (\nabla g_{ij}) h_{ijk}`. -/
noncomputable def tetCurlAuxII (i j k : ℕ) (p : Vec3) : Vec3 :=
  let χ := 2 * p 1 / (1 - p 2)
  let wy := ((1 - p 2) / 2) ^ (j - 1)
  let fh := tetF i p * tetH i j k p
  vec3 0
    (fh * ((Polynomial.jacobiPoly ℝ (2 * (i : ℝ)) 0 (j - 1)).eval χ * wy))
    (fh * ((tetGDerivZPoly (2 * (i : ℝ)) j).eval χ * wy))
/-- Definitional formula for `tetCurlAuxII`. -/
theorem tetCurlAuxII_def (i j k : ℕ) (p : Vec3) : tetCurlAuxII i j k p =
    vec3 0
      ((tetF i p * tetH i j k p) *
        ((Polynomial.jacobiPoly ℝ (2 * (i : ℝ)) 0 (j - 1)).eval (2 * p 1 / (1 - p 2)) *
          ((1 - p 2) / 2) ^ (j - 1)))
      ((tetF i p * tetH i j k p) *
        ((tetGDerivZPoly (2 * (i : ℝ)) j).eval (2 * p 1 / (1 - p 2)) *
          ((1 - p 2) / 2) ^ (j - 1))) := by rfl

/-- Auxiliary type-III primal field
`\tilde{v}_{ijk}^{\blacktriangle, III} = f_i g_{ij} (\nabla h_{ijk})`. -/
noncomputable def tetCurlAuxIII (i j k : ℕ) (p : Vec3) : Vec3 :=
  vec3 0 0
    (tetF i p * tetG i j p *
      (Polynomial.jacobiPoly ℝ (2 * (i : ℝ) + 2 * (j : ℝ)) 0 (k - 1)).eval (p 2))
/-- Definitional formula for `tetCurlAuxIII`. -/
theorem tetCurlAuxIII_def (i j k : ℕ) (p : Vec3) : tetCurlAuxIII i j k p =
    vec3 0 0 (tetF i p * tetG i j p *
      (Polynomial.jacobiPoly ℝ (2 * (i : ℝ) + 2 * (j : ℝ)) 0 (k - 1)).eval (p 2)) := by rfl

/-- Primal type-I tetrahedral `H(\mathrm{curl})` basis function `v_{ijk}^{\blacktriangle, I}`. -/
noncomputable def tetCurlBasisI (i j k : ℕ) : Vec3 → Vec3 :=
  tetCurlAuxI i j k + tetCurlAuxII i j k + tetCurlAuxIII i j k
/-- Definitional formula for `tetCurlBasisI`. -/
theorem tetCurlBasisI_def (i j k : ℕ) : tetCurlBasisI i j k =
    tetCurlAuxI i j k + tetCurlAuxII i j k + tetCurlAuxIII i j k := by rfl
/-- Primal type-II tetrahedral `H(\mathrm{curl})` basis function `v_{ijk}^{\blacktriangle, II}`. -/
noncomputable def tetCurlBasisII (i j k : ℕ) : Vec3 → Vec3 :=
  tetCurlAuxI i j k - tetCurlAuxII i j k + tetCurlAuxIII i j k
/-- Definitional formula for `tetCurlBasisII`. -/
theorem tetCurlBasisII_def (i j k : ℕ) : tetCurlBasisII i j k =
    tetCurlAuxI i j k - tetCurlAuxII i j k + tetCurlAuxIII i j k := by rfl
/-- Primal type-III tetrahedral `H(\mathrm{curl})` basis function
`v_{ijk}^{\blacktriangle, III}`. -/
noncomputable def tetCurlBasisIII (i j k : ℕ) : Vec3 → Vec3 :=
  tetCurlAuxI i j k + tetCurlAuxII i j k - tetCurlAuxIII i j k
/-- Definitional formula for `tetCurlBasisIII`. -/
theorem tetCurlBasisIII_def (i j k : ℕ) : tetCurlBasisIII i j k =
    tetCurlAuxI i j k + tetCurlAuxII i j k - tetCurlAuxIII i j k := by rfl
/-- Primal type-IV (Nédélec-edge) tetrahedral `H(\mathrm{curl})` basis function
`v_{1jk}^{\blacktriangle, IV}`. -/
noncomputable def tetCurlBasisIV (j k : ℕ) (p : Vec3) : Vec3 :=
  ((integratedJacobiPoly 3 j).eval (2 * p 1 / (1 - p 2)) * ((1 - p 2) / 2) ^ j *
    (integratedJacobiPoly (2 * (j : ℝ) + 3) k).eval (p 2)) • tetWhitneyEdge p
/-- Definitional formula for `tetCurlBasisIV`. -/
theorem tetCurlBasisIV_def (j k : ℕ) (p : Vec3) : tetCurlBasisIV j k p =
    ((integratedJacobiPoly 3 j).eval (2 * p 1 / (1 - p 2)) * ((1 - p 2) / 2) ^ j *
      (integratedJacobiPoly (2 * (j : ℝ) + 3) k).eval (p 2)) • tetWhitneyEdge p := by rfl

/-- Continuity of `tetCurlAuxI i j k` on `refTetrahedron`. -/
theorem continuousOn_tetCurlAuxI (i j k : ℕ) : ContinuousOn (tetCurlAuxI i j k) refTetrahedron := by
  have hgh : ContinuousOn (fun p : Vec3 ↦ tetG i j p * tetH i j k p) refTetrahedron :=
    (continuousOn_tetG i j).mul (continuousOn_tetH i j k)
  have h1 := cont_tet_scale_x (legendrePoly (i - 1)) (natDegree_legendrePoly (i - 1)).le
  have h2 := cont_tet_scale_x (d := i - 1) (legendrePoly (i - 2))
    ((natDegree_legendrePoly (i - 2)).le.trans (by omega))
  exact ContinuousOn.vec3 (h1.mul hgh) ((continuousOn_const.mul h2).mul hgh)
    ((continuousOn_const.mul h2).mul hgh)

/-- Continuity of `tetCurlAuxII i j k` on `refTetrahedron` for `1 ≤ j`. -/
theorem continuousOn_tetCurlAuxII (i : ℕ) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    ContinuousOn (tetCurlAuxII i j k) refTetrahedron := by
  have hfh : ContinuousOn (fun p : Vec3 ↦ tetF i p * tetH i j k p) refTetrahedron :=
    (continuousOn_tetF i).mul (continuousOn_tetH i j k)
  have h1 := cont_tet_scale_y (Polynomial.jacobiPoly ℝ (2 * (i : ℝ)) 0 (j - 1))
    (Polynomial.natDegree_jacobiPoly_le _ _ _ _)
  have h2 := cont_tet_scale_y (tetGDerivZPoly (2 * (i : ℝ)) j)
    (natDegree_tetGDerivZPoly_le _ hj)
  exact ContinuousOn.vec3 continuousOn_const (hfh.mul h1) (hfh.mul h2)

/-- Continuity of `tetCurlAuxIII i j k` on `refTetrahedron`. -/
theorem continuousOn_tetCurlAuxIII (i j k : ℕ) :
    ContinuousOn (tetCurlAuxIII i j k) refTetrahedron :=
  ContinuousOn.vec3 continuousOn_const continuousOn_const
    (((continuousOn_tetF i).mul (continuousOn_tetG i j)).mul (contPoly2 _).continuousOn)

/-- Continuity of `tetCurlBasisI i j k` on `refTetrahedron` for `1 ≤ j`. -/
theorem continuousOn_tetCurlBasisI (i : ℕ) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    ContinuousOn (tetCurlBasisI i j k) refTetrahedron :=
  ((continuousOn_tetCurlAuxI i j k).add (continuousOn_tetCurlAuxII i hj k)).add
    (continuousOn_tetCurlAuxIII i j k)

/-- Continuity of `tetCurlBasisII i j k` on `refTetrahedron` for `1 ≤ j`. -/
theorem continuousOn_tetCurlBasisII (i : ℕ) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    ContinuousOn (tetCurlBasisII i j k) refTetrahedron :=
  ((continuousOn_tetCurlAuxI i j k).sub (continuousOn_tetCurlAuxII i hj k)).add
    (continuousOn_tetCurlAuxIII i j k)

/-- Continuity of `tetCurlBasisIII i j k` on `refTetrahedron` for `1 ≤ j`. -/
theorem continuousOn_tetCurlBasisIII (i : ℕ) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    ContinuousOn (tetCurlBasisIII i j k) refTetrahedron :=
  ((continuousOn_tetCurlAuxI i j k).add (continuousOn_tetCurlAuxII i hj k)).sub
    (continuousOn_tetCurlAuxIII i j k)

/-- Continuity of `tetCurlBasisIV j k` on `refTetrahedron`. -/
theorem continuousOn_tetCurlBasisIV (j k : ℕ) :
    ContinuousOn (tetCurlBasisIV j k) refTetrahedron :=
  ((cont_tet_scale_y (integratedJacobiPoly 3 j) (natDegree_integratedJacobiPoly_le 3 j)).mul
    (contPoly2 _).continuousOn).smul continuousOn_tetWhitneyEdge

/-- Gradient characterization
`\tilde{v}_{ijk}^{\blacktriangle, I} = (\nabla f_i) g_{ij} h_{ijk}`. -/
theorem tetCurlAuxI_eq_gradient_mul {i : ℕ} (hi : 2 ≤ i) (j k : ℕ) {p : Vec3}
    (hp : 1 - 2 * p 1 - p 2 ≠ 0) :
    tetCurlAuxI i j k p = (tetG i j p * tetH i j k p) • gradient (tetF i) p := by
  rw [gradient_tetF hi hp]
  refine ext_vec3 ?_ ?_ ?_ <;> simp [tetCurlAuxI] <;> ring

/-- Gradient characterization
`\tilde{v}_{ijk}^{\blacktriangle, II} = f_i (\nabla g_{ij}) h_{ijk}`. -/
theorem tetCurlAuxII_eq_gradient_mul (i : ℕ) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) {p : Vec3}
    (hp : p 2 ≠ 1) :
    tetCurlAuxII i j k p = (tetF i p * tetH i j k p) • gradient (tetG i j) p := by
  rw [gradient_tetG i hj hp]
  refine ext_vec3 ?_ ?_ ?_ <;>
    simp only [tetCurlAuxII, vec3_zero, vec3_one, vec3_two, vec3_smul] <;> ring

/-- Gradient characterization
`\tilde{v}_{ijk}^{\blacktriangle, III} = f_i g_{ij} (\nabla h_{ijk})`. -/
theorem tetCurlAuxIII_eq_gradient_mul (i j : ℕ) {k : ℕ} (hk : 1 ≤ k) (p : Vec3) :
    tetCurlAuxIII i j k p = (tetF i p * tetG i j p) • gradient (tetH i j k) p := by
  rw [gradient_tetH i j hk p]
  refine ext_vec3 ?_ ?_ ?_ <;> simp [tetCurlAuxIII]

/-- Exact gradient identity `v_{ijk}^{\blacktriangle, I} = \nabla(f_i g_{ij} h_{ijk})` away from
the collapsed edges (`1 - 2 p 1 - p 2 ≠ 0` and `p 2 ≠ 1`). -/
theorem tetCurlBasisI_eq_gradient {i j k : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) {p : Vec3}
    (hp1 : 1 - 2 * p 1 - p 2 ≠ 0) (hp2 : p 2 ≠ 1) :
    gradient (fun q : Vec3 ↦ tetF i q * tetG i j q * tetH i j k q) p = tetCurlBasisI i j k p := by
  have hf := hasGradientAt_tetF hi hp1
  have hg := hasGradientAt_tetG i hj hp2
  have hh := hasGradientAt_tetH i j hk p
  have hfg := hasGradientAt_mul hf hg
  have hfgh := hasGradientAt_mul hfg hh
  rw [hfgh.gradient, tetCurlBasisI, Pi.add_apply, Pi.add_apply,
    tetCurlAuxI_eq_gradient_mul hi j k hp1,
    tetCurlAuxII_eq_gradient_mul i hj k hp2, tetCurlAuxIII_eq_gradient_mul i j hk p,
    hf.gradient, hg.gradient, hh.gradient]
  module

/-- Duffy coordinate evaluation of `tetCurlAuxI`. -/
theorem tetCurlAuxI_duffy (i j k : ℕ) {η χ z : ℝ} (hχ : χ ≠ 1) (hz : z ≠ 1) :
    tetCurlAuxI i j k (duffyTet η χ z) =
      let s := ((1 - χ) / 2) ^ (i - 1) * (integratedJacobiPoly (2 * (i : ℝ)) j).eval χ *
        ((1 - z) / 2) ^ (i - 1 + j) *
        (integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) k).eval z
      vec3 ((legendrePoly (i - 1)).eval η * s)
        ((1 / 2 : ℝ) * (legendrePoly (i - 2)).eval η * s)
        ((1 / 4 : ℝ) * (legendrePoly (i - 2)).eval η * s) := by
  rw [tetCurlAuxI, four_mul_duffyTet_div hχ hz, one_sub_two_duffyTet_sub_eq, tetG_duffy i j hz,
    tetH_duffy]
  refine ext_vec3 ?_ ?_ ?_ <;> simp only [vec3_zero, vec3_one, vec3_two, mul_pow, pow_add] <;> ring

/-- Duffy coordinate evaluation of `tetCurlAuxII`. -/
theorem tetCurlAuxII_duffy (i j k : ℕ) {η χ z : ℝ} (hχ : χ ≠ 1) (hz : z ≠ 1) :
    tetCurlAuxII i j k (duffyTet η χ z) =
      let s := (integratedLegendrePoly i).eval η * ((1 - χ) / 2) ^ i *
        ((1 - z) / 2) ^ (i + (j - 1)) *
        (integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) k).eval z
      vec3 0
        ((Polynomial.jacobiPoly ℝ (2 * (i : ℝ)) 0 (j - 1)).eval χ * s)
        ((tetGDerivZPoly (2 * (i : ℝ)) j).eval χ * s) := by
  rw [tetCurlAuxII, two_mul_duffyTet_div hz, duffyTet_two, tetF_duffy i hχ hz, tetH_duffy]
  refine ext_vec3 ?_ ?_ ?_ <;> simp only [vec3_zero, vec3_one, vec3_two, pow_add] <;> ring

/-- Duffy coordinate evaluation of `tetCurlAuxIII`. -/
theorem tetCurlAuxIII_duffy (i j k : ℕ) {η χ z : ℝ} (hχ : χ ≠ 1) (hz : z ≠ 1) :
    tetCurlAuxIII i j k (duffyTet η χ z) =
      vec3 0 0
        ((integratedLegendrePoly i).eval η * ((1 - χ) / 2) ^ i *
          (integratedJacobiPoly (2 * (i : ℝ)) j).eval χ * ((1 - z) / 2) ^ (i + j) *
          (Polynomial.jacobiPoly ℝ (2 * (i : ℝ) + 2 * (j : ℝ)) 0 (k - 1)).eval z) := by
  rw [tetCurlAuxIII, tetF_duffy i hχ hz, tetG_duffy i j hz, duffyTet_two]
  refine ext_vec3 ?_ ?_ ?_ <;> simp only [vec3_zero, vec3_one, vec3_two, pow_add]; ring

/-- Duffy coordinate evaluation of `tetCurlBasisIV`. -/
theorem tetCurlBasisIV_duffy (j k : ℕ) {η χ z : ℝ} (hz : z ≠ 1) :
    tetCurlBasisIV j k (duffyTet η χ z) =
      (((1 - χ) / 2) * (integratedJacobiPoly 3 j).eval χ * ((1 - z) / 2) ^ (j + 1) *
        (integratedJacobiPoly (2 * (j : ℝ) + 3) k).eval z) • vec3 1 (η / 2) (η / 4) := by
  rw [tetCurlBasisIV, two_mul_duffyTet_div hz, duffyTet_two, tetWhitneyEdge_duffy, smul_smul,
    pow_succ]
  congr 1; ring

private lemma tetF_eq_zero_of_abs {i : ℕ} (hi : 2 ≤ i) {p : Vec3}
    (hp : 4 * p 0 = 1 - 2 * p 1 - p 2 ∨ 4 * p 0 = -(1 - 2 * p 1 - p 2)) : tetF i p = 0 := by
  by_cases h0 : 1 - 2 * p 1 - p 2 = 0
  · rw [tetF, h0, zero_div, zero_pow (by omega), mul_zero]
  · rcases hp with h | h
    · rw [tetF, h, div_self h0, eval_one_integratedLegendrePoly hi, zero_mul]
    · rw [tetF, h, neg_div, div_self h0, eval_neg_one_integratedLegendrePoly (by omega), zero_mul]

private lemma tetG_eq_zero_of_back {i j : ℕ} (hj : 1 ≤ j) {p : Vec3} (hp : 2 * p 1 = -(1 - p 2)) :
    tetG i j p = 0 := by
  by_cases h0 : 1 - p 2 = 0
  · rw [tetG, h0, zero_div, zero_pow (by omega), mul_zero]
  · rw [tetG, hp, neg_div, div_self h0, eval_neg_one_integratedJacobiPoly _ hj, zero_mul]

private lemma tetH_eq_zero_of_bottom {i j k : ℕ} (hk : 1 ≤ k) {p : Vec3} (hp : p 2 = -1) :
    tetH i j k p = 0 := by
  rw [tetH, hp, eval_neg_one_integratedJacobiPoly _ hk]

private lemma tangential_trace_tetCurlAuxI {i j k : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (p : Vec3) :
    (p 2 = -1 → inner ℝ (tetCurlAuxI i j k p) (vec3 1 0 0) = 0 ∧
        inner ℝ (tetCurlAuxI i j k p) (vec3 0 1 0) = 0) ∧
    (2 * p 1 = -(1 - p 2) → inner ℝ (tetCurlAuxI i j k p) (vec3 1 0 0) = 0 ∧
        inner ℝ (tetCurlAuxI i j k p) (vec3 0 1 2) = 0) ∧
    (4 * p 0 = 1 - 2 * p 1 - p 2 → inner ℝ (tetCurlAuxI i j k p) (vec3 1 (-2) 0) = 0 ∧
        inner ℝ (tetCurlAuxI i j k p) (vec3 1 0 (-4)) = 0) ∧
    (4 * p 0 = -(1 - 2 * p 1 - p 2) → inner ℝ (tetCurlAuxI i j k p) (vec3 1 2 0) = 0 ∧
        inner ℝ (tetCurlAuxI i j k p) (vec3 1 0 4) = 0) := by
  refine ⟨fun hz ↦ ?_, fun hy ↦ ?_, fun hr ↦ ?_, fun hl ↦ ?_⟩
  · simp [tetCurlAuxI, tetH_eq_zero_of_bottom hk hz]
  · simp [tetCurlAuxI, tetG_eq_zero_of_back hj hy]
  · by_cases h0 : 1 - 2 * p 1 - p 2 = 0
    · simp [tetCurlAuxI, h0, zero_pow (by omega : i - 1 ≠ 0)]
    · simp only [tetCurlAuxI, hr, div_self h0, eval_one_legendrePoly, inner_vec3]
      constructor <;> ring
  · by_cases h0 : 1 - 2 * p 1 - p 2 = 0
    · simp [tetCurlAuxI, h0, zero_pow (by omega : i - 1 ≠ 0)]
    · have hpow : (-1 : ℝ) ^ (i - 1) = -((-1 : ℝ) ^ (i - 2)) := by
        rw [show i - 1 = (i - 2) + 1 by omega, pow_succ]; ring
      simp only [tetCurlAuxI, hl, neg_div, div_self h0, eval_neg_one_legendrePoly, inner_vec3]
      rw [hpow]; constructor <;> ring

private lemma tangential_trace_tetCurlAuxII {i j k : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (p : Vec3) :
    (p 2 = -1 → inner ℝ (tetCurlAuxII i j k p) (vec3 1 0 0) = 0 ∧
        inner ℝ (tetCurlAuxII i j k p) (vec3 0 1 0) = 0) ∧
    (2 * p 1 = -(1 - p 2) → inner ℝ (tetCurlAuxII i j k p) (vec3 1 0 0) = 0 ∧
        inner ℝ (tetCurlAuxII i j k p) (vec3 0 1 2) = 0) ∧
    (4 * p 0 = 1 - 2 * p 1 - p 2 → inner ℝ (tetCurlAuxII i j k p) (vec3 1 (-2) 0) = 0 ∧
        inner ℝ (tetCurlAuxII i j k p) (vec3 1 0 (-4)) = 0) ∧
    (4 * p 0 = -(1 - 2 * p 1 - p 2) → inner ℝ (tetCurlAuxII i j k p) (vec3 1 2 0) = 0 ∧
        inner ℝ (tetCurlAuxII i j k p) (vec3 1 0 4) = 0) := by
  refine ⟨fun hz ↦ ?_, fun hy ↦ ?_, fun hr ↦ ?_, fun hl ↦ ?_⟩
  · simp [tetCurlAuxII, tetH_eq_zero_of_bottom hk hz]
  · by_cases h0 : 1 - p 2 = 0
    · have hp1 : p 1 = 0 := by linarith
      have hp2 : p 2 = 1 := by linarith
      have h0x : 1 - 2 * p 1 - p 2 = 0 := by linarith
      have hF0 : tetF i p = 0 := by rw [tetF, h0x, zero_div, zero_pow (by omega), mul_zero]
      simp [tetCurlAuxII, hF0]
    · simp only [tetCurlAuxII, hy, neg_div, div_self h0, eval_tetGDerivZPoly,
        eval_neg_one_integratedJacobiPoly _ hj, inner_vec3]
      constructor <;> ring
  · simp [tetCurlAuxII, tetF_eq_zero_of_abs hi (Or.inl hr)]
  · simp [tetCurlAuxII, tetF_eq_zero_of_abs hi (Or.inr hl)]

private lemma tangential_trace_tetCurlAuxIII {i j k : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j)
    (p : Vec3) :
    (p 2 = -1 → inner ℝ (tetCurlAuxIII i j k p) (vec3 1 0 0) = 0 ∧
        inner ℝ (tetCurlAuxIII i j k p) (vec3 0 1 0) = 0) ∧
    (2 * p 1 = -(1 - p 2) → inner ℝ (tetCurlAuxIII i j k p) (vec3 1 0 0) = 0 ∧
        inner ℝ (tetCurlAuxIII i j k p) (vec3 0 1 2) = 0) ∧
    (4 * p 0 = 1 - 2 * p 1 - p 2 → inner ℝ (tetCurlAuxIII i j k p) (vec3 1 (-2) 0) = 0 ∧
        inner ℝ (tetCurlAuxIII i j k p) (vec3 1 0 (-4)) = 0) ∧
    (4 * p 0 = -(1 - 2 * p 1 - p 2) → inner ℝ (tetCurlAuxIII i j k p) (vec3 1 2 0) = 0 ∧
        inner ℝ (tetCurlAuxIII i j k p) (vec3 1 0 4) = 0) := by
  refine ⟨fun _ ↦ ?_, fun hy ↦ ?_, fun hr ↦ ?_, fun hl ↦ ?_⟩
  · simp [tetCurlAuxIII, inner_vec3]
  · simp [tetCurlAuxIII, tetG_eq_zero_of_back hj hy]
  · simp [tetCurlAuxIII, tetF_eq_zero_of_abs hi (Or.inl hr)]
  · simp [tetCurlAuxIII, tetF_eq_zero_of_abs hi (Or.inr hl)]

private lemma tangential_trace_comb {u v w : Vec3 → Vec3} {p : Vec3} (s₂ s₃ : ℝ)
    (hu : (p 2 = -1 → inner ℝ (u p) (vec3 1 0 0) = 0 ∧ inner ℝ (u p) (vec3 0 1 0) = 0) ∧
      (2 * p 1 = -(1 - p 2) → inner ℝ (u p) (vec3 1 0 0) = 0 ∧ inner ℝ (u p) (vec3 0 1 2) = 0) ∧
      (4 * p 0 = 1 - 2 * p 1 - p 2 → inner ℝ (u p) (vec3 1 (-2) 0) = 0 ∧
        inner ℝ (u p) (vec3 1 0 (-4)) = 0) ∧
      (4 * p 0 = -(1 - 2 * p 1 - p 2) → inner ℝ (u p) (vec3 1 2 0) = 0 ∧
        inner ℝ (u p) (vec3 1 0 4) = 0))
    (hv : (p 2 = -1 → inner ℝ (v p) (vec3 1 0 0) = 0 ∧ inner ℝ (v p) (vec3 0 1 0) = 0) ∧
      (2 * p 1 = -(1 - p 2) → inner ℝ (v p) (vec3 1 0 0) = 0 ∧ inner ℝ (v p) (vec3 0 1 2) = 0) ∧
      (4 * p 0 = 1 - 2 * p 1 - p 2 → inner ℝ (v p) (vec3 1 (-2) 0) = 0 ∧
        inner ℝ (v p) (vec3 1 0 (-4)) = 0) ∧
      (4 * p 0 = -(1 - 2 * p 1 - p 2) → inner ℝ (v p) (vec3 1 2 0) = 0 ∧
        inner ℝ (v p) (vec3 1 0 4) = 0))
    (hw : (p 2 = -1 → inner ℝ (w p) (vec3 1 0 0) = 0 ∧ inner ℝ (w p) (vec3 0 1 0) = 0) ∧
      (2 * p 1 = -(1 - p 2) → inner ℝ (w p) (vec3 1 0 0) = 0 ∧ inner ℝ (w p) (vec3 0 1 2) = 0) ∧
      (4 * p 0 = 1 - 2 * p 1 - p 2 → inner ℝ (w p) (vec3 1 (-2) 0) = 0 ∧
        inner ℝ (w p) (vec3 1 0 (-4)) = 0) ∧
      (4 * p 0 = -(1 - 2 * p 1 - p 2) → inner ℝ (w p) (vec3 1 2 0) = 0 ∧
        inner ℝ (w p) (vec3 1 0 4) = 0)) :
    (p 2 = -1 → inner ℝ (u p + s₂ • v p + s₃ • w p) (vec3 1 0 0) = 0 ∧
        inner ℝ (u p + s₂ • v p + s₃ • w p) (vec3 0 1 0) = 0) ∧
    (2 * p 1 = -(1 - p 2) → inner ℝ (u p + s₂ • v p + s₃ • w p) (vec3 1 0 0) = 0 ∧
        inner ℝ (u p + s₂ • v p + s₃ • w p) (vec3 0 1 2) = 0) ∧
    (4 * p 0 = 1 - 2 * p 1 - p 2 → inner ℝ (u p + s₂ • v p + s₃ • w p) (vec3 1 (-2) 0) = 0 ∧
        inner ℝ (u p + s₂ • v p + s₃ • w p) (vec3 1 0 (-4)) = 0) ∧
    (4 * p 0 = -(1 - 2 * p 1 - p 2) → inner ℝ (u p + s₂ • v p + s₃ • w p) (vec3 1 2 0) = 0 ∧
        inner ℝ (u p + s₂ • v p + s₃ • w p) (vec3 1 0 4) = 0) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ⟨?_, ?_⟩, fun h ↦ ⟨?_, ?_⟩, fun h ↦ ⟨?_, ?_⟩⟩ <;>
    simp [inner_add_left, real_inner_smul_left, (hu.1), (hu.2.1), (hu.2.2.1), (hu.2.2.2),
      (hv.1), (hv.2.1), (hv.2.2.1), (hv.2.2.2), (hw.1), (hw.2.1), (hw.2.2.1), (hw.2.2.2), h]

/-- Vanishing tangential boundary traces on all four faces of `refTetrahedron` for
`tetCurlBasisI`. -/
theorem tetCurlBasisI_tangential_trace {i j k : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (p : Vec3) :
    (p 2 = -1 → inner ℝ (tetCurlBasisI i j k p) (vec3 1 0 0) = 0 ∧
        inner ℝ (tetCurlBasisI i j k p) (vec3 0 1 0) = 0) ∧
    (2 * p 1 = -(1 - p 2) → inner ℝ (tetCurlBasisI i j k p) (vec3 1 0 0) = 0 ∧
        inner ℝ (tetCurlBasisI i j k p) (vec3 0 1 2) = 0) ∧
    (4 * p 0 = 1 - 2 * p 1 - p 2 → inner ℝ (tetCurlBasisI i j k p) (vec3 1 (-2) 0) = 0 ∧
        inner ℝ (tetCurlBasisI i j k p) (vec3 1 0 (-4)) = 0) ∧
    (4 * p 0 = -(1 - 2 * p 1 - p 2) → inner ℝ (tetCurlBasisI i j k p) (vec3 1 2 0) = 0 ∧
        inner ℝ (tetCurlBasisI i j k p) (vec3 1 0 4) = 0) := by
  simpa [tetCurlBasisI] using tangential_trace_comb 1 1
    (tangential_trace_tetCurlAuxI hi hj hk p) (tangential_trace_tetCurlAuxII hi hj hk p)
    (tangential_trace_tetCurlAuxIII hi hj p)

/-- Vanishing tangential boundary traces on all four faces of `refTetrahedron` for
`tetCurlBasisII`. -/
theorem tetCurlBasisII_tangential_trace {i j k : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (p : Vec3) :
    (p 2 = -1 → inner ℝ (tetCurlBasisII i j k p) (vec3 1 0 0) = 0 ∧
        inner ℝ (tetCurlBasisII i j k p) (vec3 0 1 0) = 0) ∧
    (2 * p 1 = -(1 - p 2) → inner ℝ (tetCurlBasisII i j k p) (vec3 1 0 0) = 0 ∧
        inner ℝ (tetCurlBasisII i j k p) (vec3 0 1 2) = 0) ∧
    (4 * p 0 = 1 - 2 * p 1 - p 2 → inner ℝ (tetCurlBasisII i j k p) (vec3 1 (-2) 0) = 0 ∧
        inner ℝ (tetCurlBasisII i j k p) (vec3 1 0 (-4)) = 0) ∧
    (4 * p 0 = -(1 - 2 * p 1 - p 2) → inner ℝ (tetCurlBasisII i j k p) (vec3 1 2 0) = 0 ∧
        inner ℝ (tetCurlBasisII i j k p) (vec3 1 0 4) = 0) := by
  simpa [tetCurlBasisII, sub_eq_add_neg] using tangential_trace_comb (-1) 1
    (tangential_trace_tetCurlAuxI hi hj hk p) (tangential_trace_tetCurlAuxII hi hj hk p)
    (tangential_trace_tetCurlAuxIII hi hj p)

/-- Vanishing tangential boundary traces on all four faces of `refTetrahedron` for
`tetCurlBasisIII`. -/
theorem tetCurlBasisIII_tangential_trace {i j k : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (p : Vec3) :
    (p 2 = -1 → inner ℝ (tetCurlBasisIII i j k p) (vec3 1 0 0) = 0 ∧
        inner ℝ (tetCurlBasisIII i j k p) (vec3 0 1 0) = 0) ∧
    (2 * p 1 = -(1 - p 2) → inner ℝ (tetCurlBasisIII i j k p) (vec3 1 0 0) = 0 ∧
        inner ℝ (tetCurlBasisIII i j k p) (vec3 0 1 2) = 0) ∧
    (4 * p 0 = 1 - 2 * p 1 - p 2 → inner ℝ (tetCurlBasisIII i j k p) (vec3 1 (-2) 0) = 0 ∧
        inner ℝ (tetCurlBasisIII i j k p) (vec3 1 0 (-4)) = 0) ∧
    (4 * p 0 = -(1 - 2 * p 1 - p 2) → inner ℝ (tetCurlBasisIII i j k p) (vec3 1 2 0) = 0 ∧
        inner ℝ (tetCurlBasisIII i j k p) (vec3 1 0 4) = 0) := by
  simpa [tetCurlBasisIII, sub_eq_add_neg] using tangential_trace_comb 1 (-1)
    (tangential_trace_tetCurlAuxI hi hj hk p) (tangential_trace_tetCurlAuxII hi hj hk p)
    (tangential_trace_tetCurlAuxIII hi hj p)

/-- Vanishing tangential boundary traces on all four faces of `refTetrahedron` for
`tetCurlBasisIV`. -/
theorem tetCurlBasisIV_tangential_trace {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (p : Vec3) :
    (p 2 = -1 → inner ℝ (tetCurlBasisIV j k p) (vec3 1 0 0) = 0 ∧
        inner ℝ (tetCurlBasisIV j k p) (vec3 0 1 0) = 0) ∧
    (2 * p 1 = -(1 - p 2) → inner ℝ (tetCurlBasisIV j k p) (vec3 1 0 0) = 0 ∧
        inner ℝ (tetCurlBasisIV j k p) (vec3 0 1 2) = 0) ∧
    (4 * p 0 = 1 - 2 * p 1 - p 2 → inner ℝ (tetCurlBasisIV j k p) (vec3 1 (-2) 0) = 0 ∧
        inner ℝ (tetCurlBasisIV j k p) (vec3 1 0 (-4)) = 0) ∧
    (4 * p 0 = -(1 - 2 * p 1 - p 2) → inner ℝ (tetCurlBasisIV j k p) (vec3 1 2 0) = 0 ∧
        inner ℝ (tetCurlBasisIV j k p) (vec3 1 0 4) = 0) := by
  refine ⟨fun hz ↦ ?_, fun hy ↦ ?_, fun hr ↦ ?_, fun hl ↦ ?_⟩
  · simp [tetCurlBasisIV, hz, eval_neg_one_integratedJacobiPoly _ hk]
  · by_cases h0 : 1 - p 2 = 0
    · simp [tetCurlBasisIV, h0, zero_pow (by omega : j ≠ 0)]
    · have harg : 2 * p 1 / (1 - p 2) = -1 := by rw [hy, neg_div, div_self h0]
      simp [tetCurlBasisIV, harg, eval_neg_one_integratedJacobiPoly _ hj]
  · simp only [tetCurlBasisIV, tetWhitneyEdge, real_inner_smul_left, inner_vec3]
    constructor <;> exact mul_eq_zero.mpr (Or.inr (by linarith))
  · simp only [tetCurlBasisIV, tetWhitneyEdge, real_inner_smul_left, inner_vec3]
    constructor <;> exact mul_eq_zero.mpr (Or.inr (by linarith))

/-! ### 3. Auxiliary Dual Polynomials and Vector Fields (`def:Qm1`, `def:Qm2`, `Tab:DualTet`) -/

/-- Auxiliary polynomial `Q_{m-1, 1}(\chi) = P_{m-1}^{(2l-1, 1)}(\chi) + \frac{m}{2l+m-1}
P_{m-1}^{(2l, 0)}(\chi)` (`def:Qm1`, `main.tex:735`). -/
noncomputable def tetQ1 (l m : ℕ) : ℝ[X] :=
  Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (m - 1) +
    Polynomial.C ((m : ℝ) / (2 * (l : ℝ) + (m : ℝ) - 1)) *
      Polynomial.jacobiPoly ℝ (2 * (l : ℝ)) 0 (m - 1)

/-- Auxiliary polynomial `Q_{m, 2}(\chi) = -\frac{\chi}{2} P_{m-1}^{(2l-1, 1)}(\chi) +
\frac{m}{2l+m-1} \frac{1-\chi}{2} P_{m-1}^{(2l, 0)}(\chi)` (`def:Qm2`, `main.tex:712`). -/
noncomputable def tetQ2 (l m : ℕ) : ℝ[X] :=
  (Polynomial.C (-1 / 2 : ℝ) * Polynomial.X) *
      Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (m - 1) +
    (Polynomial.C ((m : ℝ) / (2 * (l : ℝ) + (m : ℝ) - 1)) *
      (Polynomial.C (1 / 2 : ℝ) - Polynomial.C (1 / 2 : ℝ) * Polynomial.X)) *
      Polynomial.jacobiPoly ℝ (2 * (l : ℝ)) 0 (m - 1)

/-- Evaluation formula for `tetQ1`. -/
theorem eval_tetQ1 (l m : ℕ) (χ : ℝ) : (tetQ1 l m).eval χ =
    (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (m - 1)).eval χ +
      ((m : ℝ) / (2 * (l : ℝ) + (m : ℝ) - 1)) *
        (Polynomial.jacobiPoly ℝ (2 * (l : ℝ)) 0 (m - 1)).eval χ := by
  simp [tetQ1]

/-- Evaluation formula for `tetQ2`. -/
theorem eval_tetQ2 (l m : ℕ) (χ : ℝ) : (tetQ2 l m).eval χ =
    -(χ / 2) * (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (m - 1)).eval χ +
      ((m : ℝ) / (2 * (l : ℝ) + (m : ℝ) - 1)) * ((1 - χ) / 2) *
        (Polynomial.jacobiPoly ℝ (2 * (l : ℝ)) 0 (m - 1)).eval χ := by
  simp [tetQ2]; ring

/-- Key algebraic relation `\frac12 Q_{m, 2}(\chi) + \frac14 P_{m-1}^{(2l-1, 1)}(\chi) =
\frac12 \frac{1-\chi}{2} Q_{m-1, 1}(\chi)` unifying the `y`- and `z`-components of `D_{lmn}`. -/
theorem eval_tetQ2_add_quarter_jacobi (l m : ℕ) (χ : ℝ) :
    (1 / 2 : ℝ) * (tetQ2 l m).eval χ +
      (1 / 4 : ℝ) * (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (m - 1)).eval χ =
      (1 / 2 : ℝ) * ((1 - χ) / 2) * (tetQ1 l m).eval χ := by
  rw [eval_tetQ2, eval_tetQ1]; ring

/-- Degree bound `\deg(\mathrm{tetQ1}\ l\ m) \le m - 1`. -/
theorem natDegree_tetQ1_le (l m : ℕ) : (tetQ1 l m).natDegree ≤ m - 1 := by
  refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
  · exact Polynomial.natDegree_jacobiPoly_le ℝ (2 * (l : ℝ) - 1) 1 (m - 1)
  · exact (Polynomial.natDegree_C_mul_le ((m : ℝ) / (2 * (l : ℝ) + (m : ℝ) - 1))
      (Polynomial.jacobiPoly ℝ (2 * (l : ℝ)) 0 (m - 1))).trans
      (Polynomial.natDegree_jacobiPoly_le ℝ (2 * (l : ℝ)) 0 (m - 1))

/-- Degree bound `\deg(\mathrm{tetQ2}\ l\ m) \le m` for `1 ≤ m`. -/
theorem natDegree_tetQ2_le (l : ℕ) {m : ℕ} (hm : 1 ≤ m) : (tetQ2 l m).natDegree ≤ m := by
  have h1 : ((Polynomial.C (-1 / 2 : ℝ) * Polynomial.X) *
      Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (m - 1)).natDegree ≤ m := by
    have hcx : (Polynomial.C (-1 / 2 : ℝ) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le (-1 / 2 : ℝ) Polynomial.X).trans (by simp)
    exact (Polynomial.natDegree_mul_le).trans
      (by have := Polynomial.natDegree_jacobiPoly_le ℝ (2 * (l : ℝ) - 1) 1 (m - 1); omega)
  have h2 : ((Polynomial.C ((m : ℝ) / (2 * (l : ℝ) + (m : ℝ) - 1)) *
      (Polynomial.C (1 / 2 : ℝ) - Polynomial.C (1 / 2 : ℝ) * Polynomial.X)) *
      Polynomial.jacobiPoly ℝ (2 * (l : ℝ)) 0 (m - 1)).natDegree ≤ m := by
    have hlin : (Polynomial.C (1 / 2 : ℝ) -
        Polynomial.C (1 / 2 : ℝ) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le (1 / 2 : ℝ) Polynomial.X).trans (by simp)))
    have hc : (Polynomial.C ((m : ℝ) / (2 * (l : ℝ) + (m : ℝ) - 1)) *
        (Polynomial.C (1 / 2 : ℝ) -
          Polynomial.C (1 / 2 : ℝ) * Polynomial.X)).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le ((m : ℝ) / (2 * (l : ℝ) + (m : ℝ) - 1))
        (Polynomial.C (1 / 2 : ℝ) - Polynomial.C (1 / 2 : ℝ) * Polynomial.X)).trans hlin
    exact (Polynomial.natDegree_mul_le).trans
      (by have := Polynomial.natDegree_jacobiPoly_le ℝ (2 * (l : ℝ)) 0 (m - 1); omega)
  exact Polynomial.natDegree_add_le_of_degree_le h1 h2

/-- Auxiliary type-I dual field `\tilde{b}_{lmn}^{\blacktriangle, I}` (`B_{lmn}`,
`Tab:DualTet`). -/
noncomputable def tetDualB (l m n : ℕ) (p : Vec3) : Vec3 :=
  let η := 4 * p 0 / (1 - 2 * p 1 - p 2)
  let χ := 2 * p 1 / (1 - p 2)
  vec3 ((legendrePoly (l - 1)).eval η * ((1 - 2 * p 1 - p 2) / 4) ^ (l - 1) *
      ((Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (m - 1)).eval χ * ((1 - p 2) / 2) ^ (m - 1)) *
      (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (m : ℝ) - 1) 1 (n - 1)).eval (p 2)) 0 0
/-- Definitional formula for `tetDualB`. -/
theorem tetDualB_def (l m n : ℕ) (p : Vec3) : tetDualB l m n p =
    vec3 ((legendrePoly (l - 1)).eval (4 * p 0 / (1 - 2 * p 1 - p 2)) *
        ((1 - 2 * p 1 - p 2) / 4) ^ (l - 1) *
        ((Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (m - 1)).eval (2 * p 1 / (1 - p 2)) *
          ((1 - p 2) / 2) ^ (m - 1)) *
        (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (m : ℝ) - 1) 1 (n - 1)).eval (p 2)) 0 0 := by
  rfl

/-- Auxiliary type-II dual field `\tilde{b}_{lmn}^{\blacktriangle, II}` (`C_{lmn}`,
`Tab:DualTet`). -/
noncomputable def tetDualC (l m n : ℕ) (p : Vec3) : Vec3 :=
  let η := 4 * p 0 / (1 - 2 * p 1 - p 2)
  let χ := 2 * p 1 / (1 - p 2)
  let yz := (Polynomial.jacobiPoly ℝ (2 * (l : ℝ)) 0 (m - 1)).eval χ * ((1 - p 2) / 2) ^ (m - 1) *
    (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (m : ℝ) - 1) 1 (n - 1)).eval (p 2)
  vec3 (((l : ℝ) + 1) * ((Polynomial.jacobiPoly ℝ 1 1 (l - 1)).eval η *
      ((1 - 2 * p 1 - p 2) / 4) ^ (l - 1)) * yz)
    (-2 * (l : ℝ) * ((Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval η *
      ((1 - 2 * p 1 - p 2) / 4) ^ (l - 1)) * yz) 0
/-- Definitional formula for `tetDualC`. -/
theorem tetDualC_def (l m n : ℕ) (p : Vec3) : tetDualC l m n p =
    let yz := (Polynomial.jacobiPoly ℝ (2 * (l : ℝ)) 0 (m - 1)).eval (2 * p 1 / (1 - p 2)) *
      ((1 - p 2) / 2) ^ (m - 1) *
      (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (m : ℝ) - 1) 1 (n - 1)).eval (p 2)
    vec3 (((l : ℝ) + 1) * ((Polynomial.jacobiPoly ℝ 1 1 (l - 1)).eval
        (4 * p 0 / (1 - 2 * p 1 - p 2)) * ((1 - 2 * p 1 - p 2) / 4) ^ (l - 1)) * yz)
      (-2 * (l : ℝ) * ((Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval
        (4 * p 0 / (1 - 2 * p 1 - p 2)) * ((1 - 2 * p 1 - p 2) / 4) ^ (l - 1)) * yz) 0 := by rfl

/-- Auxiliary type-III dual field `\tilde{b}_{lmn}^{\blacktriangle, III}` (`D_{lmn}`,
`Tab:DualTet`). -/
noncomputable def tetDualD (l m n : ℕ) (p : Vec3) : Vec3 :=
  let η := 4 * p 0 / (1 - 2 * p 1 - p 2)
  let χ := 2 * p 1 / (1 - p 2)
  let pz := (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (m : ℝ)) 0 (n - 1)).eval (p 2)
  vec3 (-((l : ℝ) + 1) / (2 * (l : ℝ)) *
      ((Polynomial.jacobiPoly ℝ 1 1 (l - 1)).eval η * ((1 - 2 * p 1 - p 2) / 4) ^ (l - 1)) *
      ((tetQ1 l m).eval χ * ((1 - p 2) / 2) ^ (m - 1)) * pz)
    (((Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval η * ((1 - 2 * p 1 - p 2) / 4) ^ (l - 2)) *
      ((tetQ2 l m).eval χ * ((1 - p 2) / 2) ^ m) * pz)
    (((Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval η * ((1 - 2 * p 1 - p 2) / 4) ^ (l - 2)) *
      ((Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (m - 1)).eval χ * ((1 - p 2) / 2) ^ m) * pz)
/-- Definitional formula for `tetDualD`. -/
theorem tetDualD_def (l m n : ℕ) (p : Vec3) : tetDualD l m n p =
    let pz := (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (m : ℝ)) 0 (n - 1)).eval (p 2)
    vec3 (-((l : ℝ) + 1) / (2 * (l : ℝ)) * ((Polynomial.jacobiPoly ℝ 1 1 (l - 1)).eval
        (4 * p 0 / (1 - 2 * p 1 - p 2)) * ((1 - 2 * p 1 - p 2) / 4) ^ (l - 1)) *
        ((tetQ1 l m).eval (2 * p 1 / (1 - p 2)) * ((1 - p 2) / 2) ^ (m - 1)) * pz)
      (((Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval (4 * p 0 / (1 - 2 * p 1 - p 2)) *
        ((1 - 2 * p 1 - p 2) / 4) ^ (l - 2)) *
        ((tetQ2 l m).eval (2 * p 1 / (1 - p 2)) * ((1 - p 2) / 2) ^ m) * pz)
      (((Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval (4 * p 0 / (1 - 2 * p 1 - p 2)) *
        ((1 - 2 * p 1 - p 2) / 4) ^ (l - 2)) * ((Polynomial.jacobiPoly ℝ
        (2 * (l : ℝ) - 1) 1 (m - 1)).eval (2 * p 1 / (1 - p 2)) * ((1 - p 2) / 2) ^ m) * pz) := by
  rfl

/-- Continuity of `tetDualB l m n` on `refTetrahedron`. -/
theorem continuousOn_tetDualB (l m n : ℕ) : ContinuousOn (tetDualB l m n) refTetrahedron :=
  ContinuousOn.vec3
    (((cont_tet_scale_x (legendrePoly (l - 1)) (natDegree_legendrePoly (l - 1)).le).mul
      (cont_tet_scale_y _ (Polynomial.natDegree_jacobiPoly_le _ _ _ _))).mul
      (contPoly2 _).continuousOn)
    continuousOn_const continuousOn_const

/-- Continuity of `tetDualC l m n` on `refTetrahedron`. -/
theorem continuousOn_tetDualC (l m n : ℕ) : ContinuousOn (tetDualC l m n) refTetrahedron := by
  have hyz : ContinuousOn (fun p : Vec3 ↦
      (Polynomial.jacobiPoly ℝ (2 * (l : ℝ)) 0 (m - 1)).eval (2 * p 1 / (1 - p 2)) *
        ((1 - p 2) / 2) ^ (m - 1) *
        (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (m : ℝ) - 1) 1 (n - 1)).eval (p 2))
      refTetrahedron :=
    (cont_tet_scale_y _ (Polynomial.natDegree_jacobiPoly_le _ _ _ _)).mul (contPoly2 _).continuousOn
  have h1 := cont_tet_scale_x (Polynomial.jacobiPoly ℝ 1 1 (l - 1))
    (Polynomial.natDegree_jacobiPoly_le _ _ _ _)
  have h2 := cont_tet_scale_x (d := l - 1) (Polynomial.jacobiPoly ℝ 1 1 (l - 2))
    ((Polynomial.natDegree_jacobiPoly_le ℝ 1 1 (l - 2)).trans (by omega))
  exact ContinuousOn.vec3 ((continuousOn_const.mul h1).mul hyz)
    ((continuousOn_const.mul h2).mul hyz) continuousOn_const

/-- Continuity of `tetDualD l m n` on `refTetrahedron` for `1 ≤ m`. -/
theorem continuousOn_tetDualD (l : ℕ) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ContinuousOn (tetDualD l m n) refTetrahedron := by
  have hz : ContinuousOn (fun p : Vec3 ↦
      (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (m : ℝ)) 0 (n - 1)).eval (p 2)) refTetrahedron :=
    (contPoly2 _).continuousOn
  have hx1 := cont_tet_scale_x (Polynomial.jacobiPoly ℝ 1 1 (l - 1))
    (Polynomial.natDegree_jacobiPoly_le _ _ _ _)
  have hx2 := cont_tet_scale_x (Polynomial.jacobiPoly ℝ 1 1 (l - 2))
    (Polynomial.natDegree_jacobiPoly_le _ _ _ _)
  have hy1 := cont_tet_scale_y (tetQ1 l m) (natDegree_tetQ1_le l m)
  have hy2 := cont_tet_scale_y (tetQ2 l m) (natDegree_tetQ2_le l hm)
  have hy3 := cont_tet_scale_y (d := m) (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (m - 1))
    ((Polynomial.natDegree_jacobiPoly_le ℝ (2 * (l : ℝ) - 1) 1 (m - 1)).trans (by omega))
  exact ContinuousOn.vec3 (((continuousOn_const.mul hx1).mul hy1).mul hz)
    ((hx2.mul hy2).mul hz) ((hx2.mul hy3).mul hz)

/-- Duffy coordinate evaluation of `tetDualB`. -/
theorem tetDualB_duffy (l m n : ℕ) {η χ z : ℝ} (hχ : χ ≠ 1) (hz : z ≠ 1) :
    tetDualB l m n (duffyTet η χ z) =
      vec3 ((legendrePoly (l - 1)).eval η * ((1 - χ) / 2) ^ (l - 1) *
          (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (m - 1)).eval χ *
          ((1 - z) / 2) ^ (l - 1 + (m - 1)) *
          (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (m : ℝ) - 1) 1 (n - 1)).eval z) 0 0 := by
  rw [tetDualB, four_mul_duffyTet_div hχ hz, two_mul_duffyTet_div hz,
    one_sub_two_duffyTet_sub_eq, duffyTet_two]
  refine ext_vec3 ?_ ?_ ?_ <;> simp only [vec3_zero, vec3_one, vec3_two, mul_pow, pow_add]; ring

/-- Duffy coordinate evaluation of `tetDualC`. -/
theorem tetDualC_duffy (l m n : ℕ) {η χ z : ℝ} (hχ : χ ≠ 1) (hz : z ≠ 1) :
    tetDualC l m n (duffyTet η χ z) =
      let yz := ((1 - χ) / 2) ^ (l - 1) *
        (Polynomial.jacobiPoly ℝ (2 * (l : ℝ)) 0 (m - 1)).eval χ *
        ((1 - z) / 2) ^ (l - 1 + (m - 1)) *
        (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (m : ℝ) - 1) 1 (n - 1)).eval z
      vec3 (((l : ℝ) + 1) * (Polynomial.jacobiPoly ℝ 1 1 (l - 1)).eval η * yz)
        (-2 * (l : ℝ) * (Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval η * yz) 0 := by
  rw [tetDualC, four_mul_duffyTet_div hχ hz, two_mul_duffyTet_div hz,
    one_sub_two_duffyTet_sub_eq, duffyTet_two]
  refine ext_vec3 ?_ ?_ ?_ <;> simp only [vec3_zero, vec3_one, vec3_two, mul_pow, pow_add] <;> ring

/-- Duffy coordinate evaluation of `tetDualD` for `2 ≤ l` and `1 ≤ m`. -/
theorem tetDualD_duffy {l m : ℕ} (hl : 2 ≤ l) (hm : 1 ≤ m) (n : ℕ) {η χ z : ℝ}
    (hχ : χ ≠ 1) (hz : z ≠ 1) :
    tetDualD l m n (duffyTet η χ z) =
      let zf := ((1 - z) / 2) ^ (l + m - 2) *
        (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (m : ℝ)) 0 (n - 1)).eval z
      vec3 (-((l : ℝ) + 1) / (2 * (l : ℝ)) * (Polynomial.jacobiPoly ℝ 1 1 (l - 1)).eval η *
          ((1 - χ) / 2) ^ (l - 1) * (tetQ1 l m).eval χ * zf)
        ((Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval η * ((1 - χ) / 2) ^ (l - 2) *
          (tetQ2 l m).eval χ * zf)
        ((Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval η * ((1 - χ) / 2) ^ (l - 2) *
          (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (m - 1)).eval χ * zf) := by
  have hexp1 : l - 1 + (m - 1) = l + m - 2 := by omega
  have hexp2 : l - 2 + m = l + m - 2 := by omega
  rw [tetDualD, four_mul_duffyTet_div hχ hz, two_mul_duffyTet_div hz,
    one_sub_two_duffyTet_sub_eq, duffyTet_two]
  refine ext_vec3 ?_ ?_ ?_ <;> simp only [vec3_zero, vec3_one, vec3_two, mul_pow]
  · rw [← hexp1, pow_add]; ring
  · rw [← hexp2, pow_add]; ring
  · rw [← hexp2, pow_add]; ring

/-! ### 4. Normalization Constants and Lemma 4.11 (`Dual:tetcor`) -/

/-- Repaired normalization constant `\alpha^{(1)}_{lmn} = \frac{1}{2^5}(2l-1)(2m+2l-1)(m+2l-1)
(2n+2l+2m-1)(n+2l+2m-1)` (repairing the printed `1/2^7` in `main.tex:780`). -/
noncomputable def tetAlpha1 (l m n : ℕ) : ℝ :=
  (1 / 32 : ℝ) * (2 * (l : ℝ) - 1) * (2 * (m : ℝ) + 2 * (l : ℝ) - 1) *
    ((m : ℝ) + 2 * (l : ℝ) - 1) * (2 * (n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1) *
    ((n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1)
/-- Definitional formula for `tetAlpha1`. -/
theorem tetAlpha1_def (l m n : ℕ) : tetAlpha1 l m n =
    (1 / 32 : ℝ) * (2 * (l : ℝ) - 1) * (2 * (m : ℝ) + 2 * (l : ℝ) - 1) *
      ((m : ℝ) + 2 * (l : ℝ) - 1) * (2 * (n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1) *
      ((n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1) := by rfl

/-- Normalization constant `\alpha^{(2)}_{lmn}` (`main.tex:781`). -/
noncomputable def tetAlpha2 (l m n : ℕ) : ℝ :=
  (1 / 64 : ℝ) * (2 * (l : ℝ) - 1) * (2 * (m : ℝ) + 2 * (l : ℝ) - 1) *
    (2 * (n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1) * ((n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1)
/-- Definitional formula for `tetAlpha2`. -/
theorem tetAlpha2_def (l m n : ℕ) : tetAlpha2 l m n =
    (1 / 64 : ℝ) * (2 * (l : ℝ) - 1) * (2 * (m : ℝ) + 2 * (l : ℝ) - 1) *
      (2 * (n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1) *
      ((n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1) := by
  rfl

/-- Normalization constant `\alpha^{(3)}_{lmn}` (`main.tex:782`). -/
noncomputable def tetAlpha3 (l m n : ℕ) : ℝ :=
  (-1 / 32 : ℝ) * (l : ℝ) * (2 * (l : ℝ) - 1) * (2 * (m : ℝ) + 2 * (l : ℝ) - 1) *
    ((m : ℝ) + 2 * (l : ℝ) - 1) * (2 * (n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1)
/-- Definitional formula for `tetAlpha3`. -/
theorem tetAlpha3_def (l m n : ℕ) : tetAlpha3 l m n =
    (-1 / 32 : ℝ) * (l : ℝ) * (2 * (l : ℝ) - 1) * (2 * (m : ℝ) + 2 * (l : ℝ) - 1) *
      ((m : ℝ) + 2 * (l : ℝ) - 1) * (2 * (n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1) := by rfl

/-- Normalization constant `\alpha^{(4)}_{mn}` (`main.tex:783`). -/
noncomputable def tetAlpha4 (m n : ℕ) : ℝ :=
  (1 / 32 : ℝ) * (2 * (m : ℝ) + 2) * ((m : ℝ) + 2) *
    ((n : ℝ) + 2 * (m : ℝ) + 2) * (2 * (n : ℝ) + 2 * (m : ℝ) + 2)
/-- Definitional formula for `tetAlpha4`. -/
theorem tetAlpha4_def (m n : ℕ) : tetAlpha4 m n =
    (1 / 32 : ℝ) * (2 * (m : ℝ) + 2) * ((m : ℝ) + 2) *
      ((n : ℝ) + 2 * (m : ℝ) + 2) * (2 * (n : ℝ) + 2 * (m : ℝ) + 2) := by rfl

/-- Positivity of `tetAlpha1 l m n` for `2 ≤ l`, `1 ≤ m`, `1 ≤ n`. -/
theorem tetAlpha1_pos {l m n : ℕ} (hl : 2 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    0 < tetAlpha1 l m n := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < 2 * (l : ℝ) - 1 := by linarith
  have h2 : 0 < 2 * (m : ℝ) + 2 * (l : ℝ) - 1 := by linarith
  have h3 : 0 < (m : ℝ) + 2 * (l : ℝ) - 1 := by linarith
  have h4 : 0 < 2 * (n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1 := by linarith
  have h5 : 0 < (n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1 := by linarith
  unfold tetAlpha1; positivity

/-- Positivity of `tetAlpha2 l m n` for `2 ≤ l`, `1 ≤ m`, `1 ≤ n`. -/
theorem tetAlpha2_pos {l m n : ℕ} (hl : 2 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    0 < tetAlpha2 l m n := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < 2 * (l : ℝ) - 1 := by linarith
  have h2 : 0 < 2 * (m : ℝ) + 2 * (l : ℝ) - 1 := by linarith
  have h3 : 0 < 2 * (n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1 := by linarith
  have h4 : 0 < (n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1 := by linarith
  unfold tetAlpha2; positivity

/-- Negativity (hence non-vanishing) of `tetAlpha3 l m n` for `2 ≤ l`, `1 ≤ m`, `1 ≤ n`. -/
theorem tetAlpha3_neg {l m n : ℕ} (hl : 2 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    tetAlpha3 l m n < 0 := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < (l : ℝ) := by linarith
  have h2 : 0 < 2 * (l : ℝ) - 1 := by linarith
  have h3 : 0 < 2 * (m : ℝ) + 2 * (l : ℝ) - 1 := by linarith
  have h4 : 0 < (m : ℝ) + 2 * (l : ℝ) - 1 := by linarith
  have h5 : 0 < 2 * (n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1 := by linarith
  unfold tetAlpha3; nlinarith [mul_pos (mul_pos h1 h2) (mul_pos h3 (mul_pos h4 h5))]

/-- Positivity of `tetAlpha4 m n` for `1 ≤ m`, `1 ≤ n`. -/
theorem tetAlpha4_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : 0 < tetAlpha4 m n := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold tetAlpha4; positivity

private lemma l2InnerVec_tet_zero_of_duffy {u v : Vec3 → Vec3}
    (hu : ContinuousOn u refTetrahedron) (hv : ContinuousOn v refTetrahedron)
    {f g h : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (hh : ContinuousOn h (Icc (-1) 1))
    (hfgh : ∀ η ∈ Ioo (-1 : ℝ) 1, ∀ χ ∈ Ioo (-1 : ℝ) 1, ∀ z ∈ Ioo (-1 : ℝ) 1,
      inner ℝ (u (duffyTet η χ z)) (v (duffyTet η χ z)) = f η * g χ * h z)
    (hη : ∫ η in (-1 : ℝ)..1, f η = 0) : l2InnerVec refTetrahedron u v = 0 := by
  rw [l2InnerVec_def, integral_refTetrahedron_duffy_mul (hu.inner hv) hf hg hh hfgh, hη, zero_mul,
    zero_mul]

private lemma l2InnerVec_tet_duffy_diag {u v : Vec3 → Vec3}
    (hu : ContinuousOn u refTetrahedron) (hv : ContinuousOn v refTetrahedron)
    {f g h g' h' : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (hh : ContinuousOn h (Icc (-1) 1))
    (hfgh : ∀ η ∈ Ioo (-1 : ℝ) 1, ∀ χ ∈ Ioo (-1 : ℝ) 1, ∀ z ∈ Ioo (-1 : ℝ) 1,
      inner ℝ (u (duffyTet η χ z)) (v (duffyTet η χ z)) = f η * g χ * h z)
    {c₁ c₂ c₃ α : ℝ} {i l j m k n : ℕ}
    (hη : ∫ η in (-1 : ℝ)..1, f η = if i = l then c₁ else 0)
    (hχ_eq : i = l → (fun χ : ℝ ↦ ((1 - χ) / 2) * g χ) = g')
    (hχ_int : i = l → ∫ χ in (-1 : ℝ)..1, g' χ = if j = m then c₂ else 0)
    (hz_eq : i = l → j = m → (fun z : ℝ ↦ ((1 - z) / 2) ^ 2 * h z) = h')
    (hz_int : i = l → j = m → ∫ z in (-1 : ℝ)..1, h' z = if k = n then c₃ else 0)
    (hval : i = l → j = m → k = n → c₁ * c₂ * c₃ = α) :
    l2InnerVec refTetrahedron u v =
      α * kroneckerDelta i l * kroneckerDelta j m * kroneckerDelta k n := by
  rw [l2InnerVec_def, integral_refTetrahedron_duffy_mul (hu.inner hv) hf hg hh hfgh, hη]
  by_cases hil : i = l
  · subst hil; simp only [↓reduceIte, kroneckerDelta_self, mul_one, hχ_eq rfl, hχ_int rfl]
    by_cases hjm : j = m
    · subst hjm; simp only [↓reduceIte, kroneckerDelta_self, mul_one, hz_eq rfl rfl, hz_int rfl rfl]
      by_cases hkn : k = n
      · subst hkn; simp [hval rfl rfl rfl]
      · simp [hkn, kroneckerDelta_of_ne hkn]
    · simp [hjm, kroneckerDelta_of_ne hjm]
  · simp [hil, kroneckerDelta_of_ne hil]

/-- Orthogonality `\langle \tilde{v}_{ijk}^{\blacktriangle, II}, B_{lmn} \rangle = 0`. -/
theorem l2InnerVec_tetCurlAuxII_tetDualB (i j k l m n : ℕ) :
    l2InnerVec refTetrahedron (tetCurlAuxII i j k) (tetDualB l m n) = 0 := by
  rw [l2InnerVec_def]; simp [tetCurlAuxII, tetDualB]

/-- Orthogonality `\langle \tilde{v}_{ijk}^{\blacktriangle, III}, B_{lmn} \rangle = 0`. -/
theorem l2InnerVec_tetCurlAuxIII_tetDualB (i j k l m n : ℕ) :
    l2InnerVec refTetrahedron (tetCurlAuxIII i j k) (tetDualB l m n) = 0 := by
  rw [l2InnerVec_def]; simp [tetCurlAuxIII, tetDualB]

/-- Orthogonality `\langle \tilde{v}_{ijk}^{\blacktriangle, III}, C_{lmn} \rangle = 0`. -/
theorem l2InnerVec_tetCurlAuxIII_tetDualC (i j k l m n : ℕ) :
    l2InnerVec refTetrahedron (tetCurlAuxIII i j k) (tetDualC l m n) = 0 := by
  rw [l2InnerVec_def]; simp [tetCurlAuxIII, tetDualC]

/-- Orthogonality `\langle \tilde{v}_{ijk}^{\blacktriangle, I}, C_{lmn} \rangle = 0` for
`2 ≤ i, l`. -/
theorem l2InnerVec_tetCurlAuxI_tetDualC {i l : ℕ} (hi : 2 ≤ i) (hl : 2 ≤ l) (j k m n : ℕ) :
    l2InnerVec refTetrahedron (tetCurlAuxI i j k) (tetDualC l m n) = 0 := by
  let f (η : ℝ) : ℝ := ((l : ℝ) + 1) * (legendrePoly (i - 1)).eval η *
    (Polynomial.jacobiPoly ℝ 1 1 (l - 1)).eval η -
    (l : ℝ) * (legendrePoly (i - 2)).eval η * (Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval η
  let g (χ : ℝ) : ℝ := ((1 - χ) / 2) ^ (i - 1) * ((1 - χ) / 2) ^ (l - 1) *
    (integratedJacobiPoly (2 * (i : ℝ)) j).eval χ *
    (Polynomial.jacobiPoly ℝ (2 * (l : ℝ)) 0 (m - 1)).eval χ
  let h (z : ℝ) : ℝ := ((1 - z) / 2) ^ (i - 1 + j) * ((1 - z) / 2) ^ (l - 1 + (m - 1)) *
    (integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) k).eval z *
    (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (m : ℝ) - 1) 1 (n - 1)).eval z
  refine l2InnerVec_tet_zero_of_duffy (continuousOn_tetCurlAuxI i j k)
    (continuousOn_tetDualC l m n) (f := f) (g := g) (h := h) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun η _ χ hχ z hz ↦ ?_) (integral_gradF_cancel_jacobi_one_one hi hl)
  rw [tetCurlAuxI_duffy i j k hχ.2.ne hz.2.ne, tetDualC_duffy l m n hχ.2.ne hz.2.ne, inner_vec3]
  dsimp [f, g, h]; ring

/-- Orthogonality `\langle \tilde{v}_{ijk}^{\blacktriangle, I}, D_{lmn} \rangle = 0` for
`2 ≤ i, l` and `1 ≤ m`. -/
theorem l2InnerVec_tetCurlAuxI_tetDualD {i l m : ℕ} (hi : 2 ≤ i) (hl : 2 ≤ l) (hm : 1 ≤ m)
    (j k n : ℕ) : l2InnerVec refTetrahedron (tetCurlAuxI i j k) (tetDualD l m n) = 0 := by
  let f (η : ℝ) : ℝ := (-1 / (2 * (l : ℝ))) *
    (((l : ℝ) + 1) * (legendrePoly (i - 1)).eval η * (Polynomial.jacobiPoly ℝ 1 1 (l - 1)).eval η -
      (l : ℝ) * (legendrePoly (i - 2)).eval η * (Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval η)
  let g (χ : ℝ) : ℝ := ((1 - χ) / 2) ^ (i - 1) * ((1 - χ) / 2) ^ (l - 1) *
    (integratedJacobiPoly (2 * (i : ℝ)) j).eval χ * (tetQ1 l m).eval χ
  let h (z : ℝ) : ℝ := ((1 - z) / 2) ^ (i - 1 + j) * ((1 - z) / 2) ^ (l + m - 2) *
    (integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) k).eval z *
    (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (m : ℝ)) 0 (n - 1)).eval z
  refine l2InnerVec_tet_zero_of_duffy (continuousOn_tetCurlAuxI i j k)
    (continuousOn_tetDualD l hm n) (f := f) (g := g) (h := h) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun η _ χ hχ z hz ↦ ?_) ?_
  · rw [tetCurlAuxI_duffy i j k hχ.2.ne hz.2.ne, tetDualD_duffy hl hm n hχ.2.ne hz.2.ne, inner_vec3]
    have hpow : ((1 - χ) / 2) ^ (l - 1) = ((1 - χ) / 2) * ((1 - χ) / 2) ^ (l - 2) := by
      rw [show l - 1 = (l - 2) + 1 by omega, pow_succ']
    have hQ := eval_tetQ2_add_quarter_jacobi l m χ
    have hl0 : (l : ℝ) ≠ 0 := by positivity
    dsimp only [f, g]
    calc
      _ = (-((l : ℝ) + 1) / (2 * (l : ℝ)) * (legendrePoly (i - 1)).eval η *
            (Polynomial.jacobiPoly ℝ 1 1 (l - 1)).eval η) *
            (((1 - χ) / 2) ^ (i - 1) * ((1 - χ) / 2) ^ (l - 1) *
              (integratedJacobiPoly (2 * (i : ℝ)) j).eval χ * (tetQ1 l m).eval χ) * h z +
          ((legendrePoly (i - 2)).eval η * (Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval η) *
            (((1 - χ) / 2) ^ (i - 1) * ((1 - χ) / 2) ^ (l - 2) *
              (integratedJacobiPoly (2 * (i : ℝ)) j).eval χ *
              ((1 / 2 : ℝ) * (tetQ2 l m).eval χ +
                (1 / 4 : ℝ) * (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (m - 1)).eval χ)) *
            h z := by ring
      _ = _ := by rw [hQ, hpow]; field_simp [hl0]; ring
  · dsimp only [f]
    rw [intervalIntegral.integral_const_mul, integral_gradF_cancel_jacobi_one_one hi hl, mul_zero]

/-- Orthogonality `\langle \tilde{v}_{ijk}^{\blacktriangle, II}, D_{lmn} \rangle = 0` for
`2 ≤ i, l` and `1 ≤ j, m`. -/
theorem l2InnerVec_tetCurlAuxII_tetDualD {i j l m : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hl : 2 ≤ l)
    (hm : 1 ≤ m) (k n : ℕ) :
    l2InnerVec refTetrahedron (tetCurlAuxII i j k) (tetDualD l m n) = 0 := by
  let f (η : ℝ) : ℝ :=
    (integratedLegendrePoly i).eval η * (Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval η
  let g (χ : ℝ) : ℝ := ((1 - χ) / 2) ^ i * ((1 - χ) / 2) ^ (l - 2) *
    ((Polynomial.jacobiPoly ℝ (2 * (i : ℝ)) 0 (j - 1)).eval χ * (tetQ2 l m).eval χ +
      (tetGDerivZPoly (2 * (i : ℝ)) j).eval χ *
        (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (m - 1)).eval χ)
  let h (z : ℝ) : ℝ := ((1 - z) / 2) ^ (i + (j - 1)) * ((1 - z) / 2) ^ (l + m - 2) *
    (integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) k).eval z *
    (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (m : ℝ)) 0 (n - 1)).eval z
  rw [l2InnerVec_def, integral_refTetrahedron_duffy_mul
    ((continuousOn_tetCurlAuxII i hj k).inner (continuousOn_tetDualD l hm n))
    (f := f) (g := g) (h := h) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun η _ χ hχ z hz ↦ by
      rw [tetCurlAuxII_duffy i j k hχ.2.ne hz.2.ne, tetDualD_duffy hl hm n hχ.2.ne hz.2.ne,
        inner_vec3]
      dsimp [f, g, h]; ring)]
  by_cases hil : i = l
  · subst hil
    have hχ0 : ∫ χ in (-1 : ℝ)..1, ((1 - χ) / 2) * g χ = 0 := by
      let c : ℝ := (m : ℝ) / (2 * (i : ℝ) + (m : ℝ) - 1)
      let g₁ (χ : ℝ) : ℝ := c * (((1 - χ) / 2) ^ (2 * i) *
        (Polynomial.jacobiPoly ℝ ((2 * i : ℕ) : ℝ) 0 (j - 1)).eval χ *
        (Polynomial.jacobiPoly ℝ ((2 * i : ℕ) : ℝ) 0 (m - 1)).eval χ)
      let g₂ (χ : ℝ) : ℝ := ((j : ℝ) / 2) * (((1 - χ) / 2) ^ (2 * i - 1) *
        (integratedJacobiPoly ((2 * i : ℕ) : ℝ) j).eval χ *
        (Polynomial.jacobiPoly ℝ (((2 * i : ℕ) : ℝ) - 1) 1 (m - 1)).eval χ)
      have hfun : (fun χ : ℝ ↦ ((1 - χ) / 2) * g χ) = fun χ ↦ g₁ χ - g₂ χ := by
        ext χ
        have hp1 : ((1 - χ) / 2) ^ (2 * i - 1) =
            ((1 - χ) / 2) * (((1 - χ) / 2) ^ i * ((1 - χ) / 2) ^ (i - 2)) :=
          half_sub_pow_add1 (by omega) χ
        have hp2 : ((1 - χ) / 2) ^ (2 * i) = ((1 - χ) / 2) ^ (2 * i - 1) * ((1 - χ) / 2) := by
          conv_lhs => rw [show 2 * i = (2 * i - 1) + 1 by omega, pow_succ]
        dsimp only [g, g₁, g₂, c]
        rw [eval_tetQ2, eval_tetGDerivZPoly, hp2, hp1]; push_cast; ring
      rw [hfun, intervalIntegral.integral_sub ((by fun_prop : Continuous g₁).intervalIntegrable _ _)
        ((by fun_prop : Continuous g₂).intervalIntegrable _ _)]
      dsimp only [g₁, g₂]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_half_one_sub_pow_mul_jacobi_zero (2 * i) hj hm,
        integral_half_one_sub_pow_mul_integratedJacobi_mul_jacobi (s := 2 * i) (by omega) hj hm]
      split_ifs with hjm
      · subst hjm; push_cast; dsimp only [c]
        have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
        have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
        rw [show (j : ℝ) + 2 * (i : ℝ) - 1 = 2 * (i : ℝ) + (j : ℝ) - 1 by ring]
        field_simp [show 2 * (i : ℝ) + (j : ℝ) - 1 ≠ 0 by linarith,
          show 2 * (j : ℝ) + 2 * (i : ℝ) - 1 ≠ 0 by linarith]; ring
      · simp
    rw [hχ0, mul_zero, zero_mul]
  · have hη0 : ∫ η in (-1 : ℝ)..1, f η = 0 := by
      dsimp only [f]
      rw [integral_integratedLegendrePoly_mul_jacobi_one_one hi hl,
        ite_eq_right_iff.mpr fun h ↦ absurd h hil]
    rw [hη0, zero_mul, zero_mul]

/-- Diagonal pairing `\langle \tilde{v}_{ijk}^{\blacktriangle, I}, B_{lmn} \rangle`
(`Dual:tetcor`). -/
theorem l2InnerVec_tetCurlAuxI_tetDualB {i j k l m n : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hl : 2 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    l2InnerVec refTetrahedron (tetCurlAuxI i j k) (tetDualB l m n) =
      (tetAlpha1 l m n)⁻¹ * kroneckerDelta i l * kroneckerDelta j m * kroneckerDelta k n := by
  let f (η : ℝ) : ℝ := (legendrePoly (i - 1)).eval η * (legendrePoly (l - 1)).eval η
  let g (χ : ℝ) : ℝ := ((1 - χ) / 2) ^ (i - 1) * ((1 - χ) / 2) ^ (l - 1) *
    (integratedJacobiPoly (2 * (i : ℝ)) j).eval χ *
    (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (m - 1)).eval χ
  let h (z : ℝ) : ℝ := ((1 - z) / 2) ^ (i - 1 + j) * ((1 - z) / 2) ^ (l - 1 + (m - 1)) *
    (integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) k).eval z *
    (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (m : ℝ) - 1) 1 (n - 1)).eval z
  let g' (χ : ℝ) : ℝ := ((1 - χ) / 2) ^ (2 * i - 1) *
    (integratedJacobiPoly ((2 * i : ℕ) : ℝ) j).eval χ *
    (Polynomial.jacobiPoly ℝ (((2 * i : ℕ) : ℝ) - 1) 1 (m - 1)).eval χ
  let h' (z : ℝ) : ℝ := ((1 - z) / 2) ^ (2 * i + 2 * j - 1) *
    (integratedJacobiPoly ((2 * i + 2 * j : ℕ) : ℝ) k).eval z *
    (Polynomial.jacobiPoly ℝ (((2 * i + 2 * j : ℕ) : ℝ) - 1) 1 (n - 1)).eval z
  refine l2InnerVec_tet_duffy_diag (continuousOn_tetCurlAuxI i j k) (continuousOn_tetDualB l m n)
    (f := f) (g := g) (h := h) (g' := g') (h' := h') (c₁ := 2 / (2 * (l : ℝ) - 1))
    (c₂ := 4 / ((2 * (m : ℝ) + 2 * (l : ℝ) - 1) * ((m : ℝ) + 2 * (l : ℝ) - 1)))
    (c₃ := 4 / ((2 * (n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1) *
      ((n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1)))
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun η _ χ hχ z hz ↦ by
      rw [tetCurlAuxI_duffy i j k hχ.2.ne hz.2.ne, tetDualB_duffy l m n hχ.2.ne hz.2.ne, inner_vec3]
      dsimp [f, g, h]; ring)
    ?_ (fun hil ↦ by
      subst hil; ext χ; dsimp [g, g']
      rw [half_sub_pow_add1 (by omega : 2 * i - 1 = 1 + (i - 1) + (i - 1))]; push_cast; ring)
    (fun hil ↦ by
      subst hil; simpa [g', Nat.cast_mul, Nat.cast_ofNat] using
        integral_half_one_sub_pow_mul_integratedJacobi_mul_jacobi (s := 2 * i) (by omega) hj hm)
    (fun hil hjm ↦ by
      subst hil; subst hjm; ext z; dsimp [h, h']
      rw [half_sub_pow_add2 (by omega : 2 * i + 2 * j - 1 = 2 + (i - 1 + j) + (i - 1 + (j - 1)))]
      push_cast; ring)
    (fun hil hjm ↦ by
      subst hil; subst hjm; simpa [h', Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc] using
        integral_half_one_sub_pow_mul_integratedJacobi_mul_jacobi (s := 2 * i + 2 * j)
          (by omega) hk hn) ?_
  · dsimp [f]; rw [integral_legendrePoly_mul]; split_ifs with h1 h2 h2 <;> try omega
    · rw [Nat.cast_sub (by omega), Nat.cast_one]; ring_nf
    · rfl
  · rintro rfl rfl rfl
    have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hd1 : 2 * (i : ℝ) - 1 ≠ 0 := by linarith
    have hd2 : 2 * (j : ℝ) + 2 * (i : ℝ) - 1 ≠ 0 := by linarith
    have hd3 : (j : ℝ) + 2 * (i : ℝ) - 1 ≠ 0 := by linarith
    have hd4 : 2 * (k : ℝ) + 2 * (i : ℝ) + 2 * (j : ℝ) - 1 ≠ 0 := by linarith
    have hd5 : (k : ℝ) + 2 * (i : ℝ) + 2 * (j : ℝ) - 1 ≠ 0 := by linarith
    refine eq_inv_of_mul_eq_one_left ?_
    dsimp [tetAlpha1]
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_eq_mul_div,
      div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero hd1 (mul_ne_zero hd2 hd3))
        (mul_ne_zero hd4 hd5))]
    ring

/-- Diagonal pairing `\langle \tilde{v}_{ijk}^{\blacktriangle, II}, C_{lmn} \rangle`
(`Dual:tetcor`). -/
theorem l2InnerVec_tetCurlAuxII_tetDualC {i j k l m n : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hl : 2 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    l2InnerVec refTetrahedron (tetCurlAuxII i j k) (tetDualC l m n) =
      (tetAlpha2 l m n)⁻¹ * kroneckerDelta i l * kroneckerDelta j m * kroneckerDelta k n := by
  let f (η : ℝ) : ℝ := (-2 * (l : ℝ)) *
    ((integratedLegendrePoly i).eval η * (Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval η)
  let g (χ : ℝ) : ℝ := ((1 - χ) / 2) ^ i * ((1 - χ) / 2) ^ (l - 1) *
    (Polynomial.jacobiPoly ℝ (2 * (i : ℝ)) 0 (j - 1)).eval χ *
    (Polynomial.jacobiPoly ℝ (2 * (l : ℝ)) 0 (m - 1)).eval χ
  let h (z : ℝ) : ℝ := ((1 - z) / 2) ^ (i + (j - 1)) * ((1 - z) / 2) ^ (l - 1 + (m - 1)) *
    (integratedJacobiPoly (2 * (i : ℝ) + 2 * (j : ℝ)) k).eval z *
    (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (m : ℝ) - 1) 1 (n - 1)).eval z
  let g' (χ : ℝ) : ℝ := ((1 - χ) / 2) ^ (2 * i) *
    (Polynomial.jacobiPoly ℝ ((2 * i : ℕ) : ℝ) 0 (j - 1)).eval χ *
    (Polynomial.jacobiPoly ℝ ((2 * i : ℕ) : ℝ) 0 (m - 1)).eval χ
  let h' (z : ℝ) : ℝ := ((1 - z) / 2) ^ (2 * i + 2 * j - 1) *
    (integratedJacobiPoly ((2 * i + 2 * j : ℕ) : ℝ) k).eval z *
    (Polynomial.jacobiPoly ℝ (((2 * i + 2 * j : ℕ) : ℝ) - 1) 1 (n - 1)).eval z
  refine l2InnerVec_tet_duffy_diag (continuousOn_tetCurlAuxII i hj k)
    (continuousOn_tetDualC l m n) (f := f) (g := g) (h := h) (g' := g') (h' := h')
    (c₁ := 8 / (2 * (l : ℝ) - 1)) (c₂ := 2 / (2 * (m : ℝ) + 2 * (l : ℝ) - 1))
    (c₃ := 4 / ((2 * (n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1) *
      ((n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1)))
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun η _ χ hχ z hz ↦ by
      rw [tetCurlAuxII_duffy i j k hχ.2.ne hz.2.ne, tetDualC_duffy l m n hχ.2.ne hz.2.ne,
        inner_vec3]
      dsimp [f, g, h]; ring)
    ?_ (fun hil ↦ by
      subst hil; ext χ; dsimp [g, g']
      rw [half_sub_pow_add1 (by omega : 2 * i = 1 + i + (i - 1))]; push_cast; ring)
    (fun hil ↦ by
      subst hil; simpa [g', Nat.cast_mul, Nat.cast_ofNat] using
        integral_half_one_sub_pow_mul_jacobi_zero (2 * i) hj hm)
    (fun hil hjm ↦ by
      subst hil; subst hjm; ext z; dsimp [h, h']
      rw [half_sub_pow_add2 (by omega : 2 * i + 2 * j - 1 = 2 + (i + (j - 1)) + (i - 1 + (j - 1)))]
      push_cast; ring)
    (fun hil hjm ↦ by
      subst hil; subst hjm; simpa [h', Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc] using
        integral_half_one_sub_pow_mul_integratedJacobi_mul_jacobi (s := 2 * i + 2 * j)
          (by omega) hk hn) ?_
  · dsimp [f]; rw [intervalIntegral.integral_const_mul,
      integral_integratedLegendrePoly_mul_jacobi_one_one hi hl]
    split_ifs with hil
    · subst hil; have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
      have hi0 : (i : ℝ) ≠ 0 := by linarith
      have hd1 : 2 * (i : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    · simp
  · rintro rfl rfl rfl
    have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hd1 : 2 * (i : ℝ) - 1 ≠ 0 := by linarith
    have hd2 : 2 * (j : ℝ) + 2 * (i : ℝ) - 1 ≠ 0 := by linarith
    have hd3 : 2 * (k : ℝ) + 2 * (i : ℝ) + 2 * (j : ℝ) - 1 ≠ 0 := by linarith
    have hd4 : (k : ℝ) + 2 * (i : ℝ) + 2 * (j : ℝ) - 1 ≠ 0 := by linarith
    refine eq_inv_of_mul_eq_one_left ?_
    dsimp [tetAlpha2]
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_eq_mul_div,
      div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero hd1 hd2) (mul_ne_zero hd3 hd4))]
    ring

/-- Diagonal pairing `\langle \tilde{v}_{ijk}^{\blacktriangle, III}, D_{lmn} \rangle`
(`Dual:tetcor`). -/
theorem l2InnerVec_tetCurlAuxIII_tetDualD {i j k l m n : ℕ} (hi : 2 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hl : 2 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    l2InnerVec refTetrahedron (tetCurlAuxIII i j k) (tetDualD l m n) =
      (tetAlpha3 l m n)⁻¹ * kroneckerDelta i l * kroneckerDelta j m * kroneckerDelta k n := by
  let f (η : ℝ) : ℝ :=
    (integratedLegendrePoly i).eval η * (Polynomial.jacobiPoly ℝ 1 1 (l - 2)).eval η
  let g (χ : ℝ) : ℝ := ((1 - χ) / 2) ^ i * ((1 - χ) / 2) ^ (l - 2) *
    (integratedJacobiPoly (2 * (i : ℝ)) j).eval χ *
    (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) - 1) 1 (m - 1)).eval χ
  let h (z : ℝ) : ℝ := ((1 - z) / 2) ^ (i + j) * ((1 - z) / 2) ^ (l + m - 2) *
    (Polynomial.jacobiPoly ℝ (2 * (i : ℝ) + 2 * (j : ℝ)) 0 (k - 1)).eval z *
    (Polynomial.jacobiPoly ℝ (2 * (l : ℝ) + 2 * (m : ℝ)) 0 (n - 1)).eval z
  let g' (χ : ℝ) : ℝ := ((1 - χ) / 2) ^ (2 * i - 1) *
    (integratedJacobiPoly ((2 * i : ℕ) : ℝ) j).eval χ *
    (Polynomial.jacobiPoly ℝ (((2 * i : ℕ) : ℝ) - 1) 1 (m - 1)).eval χ
  let h' (z : ℝ) : ℝ := ((1 - z) / 2) ^ (2 * i + 2 * j) *
    (Polynomial.jacobiPoly ℝ ((2 * i + 2 * j : ℕ) : ℝ) 0 (k - 1)).eval z *
    (Polynomial.jacobiPoly ℝ ((2 * i + 2 * j : ℕ) : ℝ) 0 (n - 1)).eval z
  refine l2InnerVec_tet_duffy_diag (continuousOn_tetCurlAuxIII i j k)
    (continuousOn_tetDualD l hm n) (f := f) (g := g) (h := h) (g' := g') (h' := h')
    (c₁ := -4 / ((l : ℝ) * (2 * (l : ℝ) - 1)))
    (c₂ := 4 / ((2 * (m : ℝ) + 2 * (l : ℝ) - 1) * ((m : ℝ) + 2 * (l : ℝ) - 1)))
    (c₃ := 2 / (2 * (n : ℝ) + 2 * (l : ℝ) + 2 * (m : ℝ) - 1))
    (by fun_prop) (by fun_prop) (by fun_prop)
    (fun η _ χ hχ z hz ↦ by
      rw [tetCurlAuxIII_duffy i j k hχ.2.ne hz.2.ne, tetDualD_duffy hl hm n hχ.2.ne hz.2.ne,
        inner_vec3]
      dsimp [f, g, h]; ring)
    (integral_integratedLegendrePoly_mul_jacobi_one_one hi hl)
    (fun hil ↦ by
      subst hil; ext χ; dsimp [g, g']
      rw [half_sub_pow_add1 (by omega : 2 * i - 1 = 1 + i + (i - 2))]; push_cast; ring)
    (fun hil ↦ by
      subst hil; simpa [g', Nat.cast_mul, Nat.cast_ofNat] using
        integral_half_one_sub_pow_mul_integratedJacobi_mul_jacobi (s := 2 * i) (by omega) hj hm)
    (fun hil hjm ↦ by
      subst hil; subst hjm; ext z; dsimp [h, h']
      rw [half_sub_pow_add2 (by omega : 2 * i + 2 * j = 2 + (i + j) + (i + j - 2))]
      push_cast; ring)
    (fun hil hjm ↦ by
      subst hil; subst hjm; simpa [h', Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc] using
        integral_half_one_sub_pow_mul_jacobi_zero (2 * i + 2 * j) hk hn) ?_
  rintro rfl rfl rfl
  have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hi0 : (i : ℝ) ≠ 0 := by linarith
  have hd1 : 2 * (i : ℝ) - 1 ≠ 0 := by linarith
  have hd2 : 2 * (j : ℝ) + 2 * (i : ℝ) - 1 ≠ 0 := by linarith
  have hd3 : (j : ℝ) + 2 * (i : ℝ) - 1 ≠ 0 := by linarith
  have hd4 : 2 * (k : ℝ) + 2 * (i : ℝ) + 2 * (j : ℝ) - 1 ≠ 0 := by linarith
  refine eq_inv_of_mul_eq_one_left ?_
  dsimp [tetAlpha3]
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_eq_mul_div,
    div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (mul_ne_zero hi0 hd1) (mul_ne_zero hd2 hd3)) hd4)]
  ring

end Papers.arxiv_2310_06986
