module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin,
Shing-Tung Yau, "A Robust Hessian-based Trust Region Algorithm for Spherical Conformal
Parameterizations", arXiv:2311.18474 (v1), https://arxiv.org/abs/2311.18474. Original paper
copyright (c) 2023 Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin, Shing-Tung Yau, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2311_18474.HessianRegularity
public import Papers.arxiv_2311_18474.SubspaceProcrustes

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Anisotropic Tetrahedron Witness for the Subproblem Factor Discrepancy

Constructs an explicit non-degenerate anisotropic tetrahedron embedding `vTet2` of
`tetrahedronSurface` evaluated at the regular spherical tetrahedron angles
`(tetSphTheta, tetSphPhi)` where:
1. the gradient `g₀ = sphericalGrad tetrahedronSurface vTet2 tetSphTheta tetSphPhi` is nonzero and
   parallel to `tetAltVec` (`(2 * √2 / 3) • tetAltVec`),
2. `tetAltVec` is a positive-curvature eigenvector of the spherical Hessian `H₀` with eigenvalue
   `(4 * √3 - 2) / 3 > 0`,
3. consequently, the Newton step `s = (-c / μ) • tetAltVec` (and its pinned reduction `sHat`) is
   the unique minimizer of the canonical halved trust-region model
   `Optimization.trQuadModel`, yet is strictly rejected by the unhalved model `unhalvedTrModel`
   (`\eqref{opt:subtr2D}`), all under standard Lean axioms.

## Main declarations

* `vTet2`, `tetAltVec`, `isNonDegenerateEmbedding_vTet2`: non-regular reference tetrahedron in
  $\mathbb{R}^3$ and alternating polar perturbation direction `[0, 0, 0, 0; 1, -1, -1, 1]ᵀ`.
* `vTet2_grad_hess_values`: exact spherical gradient and Hessian-eigenvalue evaluation at
  `(tetSphTheta, tetSphPhi)`.
* `exists_vTet2_newton_step_rejected_unhalvedTrModel`: non-degenerate witness separating
  `Optimization.trQuadModel` from `unhalvedTrModel` (`\eqref{opt:subtr2D}`).

## Source correspondence

Corresponds to `arXiv:2311.18474v1`, Section 4 (`\label{sec:algorithm}`, lines 920–928):
* `\label{opt:subtr2D}`, lines 922–928: `vTet2`,
  `exists_vTet2_newton_step_rejected_unhalvedTrModel`.

## Formalization notes

See `Papers/arxiv-2311.18474/README.md` (`## Formalization Notes` §5) on the omitted factor
$\frac{1}{2}$ in `\eqref{opt:subtr2D}` (`exists_vTet2_newton_step_rejected_unhalvedTrModel`).
-/

public section

namespace Papers.arxiv_2311_18474

open DiscreteConformal Filter Matrix Set
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### Anisotropic Tetrahedron Witness for the Missing $\frac{1}{2}$ in `\eqref{opt:subtr2D}` -/

section SubproblemTetrahedronWitness

/-- Non-regular reference tetrahedron in $\mathbb{R}^3$ breaking spherical equilibrium while
preserving Klein-4 and $(x \leftrightarrow y)$ reflection symmetry. -/
def vTet2 : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![1, 1, 2], WithLp.toLp 2 ![1, -1, -2],
    WithLp.toLp 2 ![-1, 1, -2], WithLp.toLp 2 ![-1, -1, 2]]

/-- Alternating polar perturbation direction `tetAltVec` (`[0, 0, 0, 0; 1, -1, -1, 1]ᵀ`). -/
def tetAltVec : Fin 2 × Fin 4 → ℝ := fun p ↦ if p.1 = 0 then 0 else ![1, -1, -1, 1] p.2

@[simp] lemma tetAltVec_apply (p : Fin 2 × Fin 4) :
    tetAltVec p = if p.1 = 0 then 0 else ![1, -1, -1, 1] p.2 := by rfl

private lemma tetAltVec_dot_self : tetAltVec ⬝ᵥ tetAltVec = 4 := by
  simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four]; norm_num

private lemma vTet2_tri_vals (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    triArea (vTet2 a) (vTet2 b) (vTet2 c) = 6 ∧
      triCotOpp (vTet2 a) (vTet2 b) (vTet2 c) =
        if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)
        then (4 / 3 : ℝ) else (1 / 3 : ℝ) := by
  have harea : triArea (vTet2 a) (vTet2 b) (vTet2 c) = 6 := by
    have hsq : (2 * triArea (vTet2 a) (vTet2 b) (vTet2 c)) ^ 2 = (2 * 6 : ℝ) ^ 2 := by
      rw [triArea_eq_norm_cross,
        show ∀ r : ℝ, (2 * ((1 / 2 : ℝ) * r)) ^ 2 = r ^ 2 from fun _ ↦ by ring]
      fin_cases a <;> fin_cases b <;> fin_cases c <;> try contradiction
      all_goals
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, vTet2,
          EuclideanGeometry.euclideanCross_apply, cross_apply, PiLp.sub_apply]; norm_num
    linarith [(sq_eq_sq₀ (mul_nonneg zero_le_two (triArea_nonneg _ _ _)) (by norm_num)).mp hsq]
  refine ⟨harea, ?_⟩
  rw [triCotOpp_def, harea]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> try contradiction
  all_goals
    simp only [vTet2, PiLp.inner_apply, Fin.sum_univ_three, PiLp.sub_apply, RCLike.inner_apply,
      conj_trivial]; norm_num

/-- Every triangular face of `tetrahedronSurface` under `vTet2` is non-degenerate (`area = 6`). -/
theorem isNonDegenerateEmbedding_vTet2 : IsNonDegenerateEmbedding tetrahedronSurface vTet2 := by
  intro F hF
  have hc : F = {0, 1, 2} ∨ F = {0, 1, 3} ∨ F = {0, 2, 3} ∨ F = {1, 2, 3} := by revert F hF; decide
  rcases hc with rfl | rfl | rfl | rfl <;>
    rw [faceArea_triple _ _ (by decide) (by decide) (by decide) hF,
      (vTet2_tri_vals _ _ _ (by decide) (by decide) (by decide)).1] <;> norm_num

private lemma cotWeight_vTet2_of_opp (i j k l : Fin 4) (hij : i ≠ j) (hkl : k ≠ l := by decide)
    (he : s(i, j) ∈ tetrahedronSurface.edges := by decide)
    (hfk : ({i, j, k} : Finset (Fin 4)) ∈ tetrahedronSurface.faces := by decide)
    (hfl : ({i, j, l} : Finset (Fin 4)) ∈ tetrahedronSurface.faces := by decide)
    (hki : k ≠ i := by decide) (hkj : k ≠ j := by decide)
    (hli : l ≠ i := by decide) (hlj : l ≠ j := by decide) :
    cotWeight tetrahedronSurface vTet2 i j =
      if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
      then (4 / 3 : ℝ) else (1 / 3 : ℝ) := by
  rw [cotWeight_eq_of_opposite _ _ he hkl hfk hfl hki hkj hli hlj,
    (vTet2_tri_vals i j k hij hki.symm hkj.symm).2,
    (vTet2_tri_vals i j l hij hli.symm hlj.symm).2]
  split_ifs <;> norm_num

private lemma cotWeight_vTet2 (i j : Fin 4) :
    cotWeight tetrahedronSurface vTet2 i j =
      if i = j then 0
      else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
      then (4 / 3 : ℝ) else (1 / 3 : ℝ) := by
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact cotWeight_vTet2_of_opp _ _ 2 3 hij |
        exact cotWeight_vTet2_of_opp _ _ 1 3 hij | exact cotWeight_vTet2_of_opp _ _ 1 2 hij |
        exact cotWeight_vTet2_of_opp _ _ 0 3 hij | exact cotWeight_vTet2_of_opp _ _ 0 2 hij |
        exact cotWeight_vTet2_of_opp _ _ 0 1 hij

private lemma discreteConformalEnergy_vTet2_eq (f : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    discreteConformalEnergy tetrahedronSurface vTet2 f =
      (2 / 3 : ℝ) * (‖f 0 - f 3‖ ^ 2 + ‖f 1 - f 2‖ ^ 2) +
        (1 / 6 : ℝ) * (‖f 0 - f 1‖ ^ 2 + ‖f 0 - f 2‖ ^ 2 +
          ‖f 1 - f 3‖ ^ 2 + ‖f 2 - f 3‖ ^ 2) -
        (triArea (f 0) (f 1) (f 2) + triArea (f 0) (f 1) (f 3) +
          triArea (f 0) (f 2) (f 3) + triArea (f 1) (f 2) (f 3)) := by
  have hdir_val : discreteDirichletEnergy tetrahedronSurface vTet2 f =
      (2 / 3 : ℝ) * (‖f 0 - f 3‖ ^ 2 + ‖f 1 - f 2‖ ^ 2) +
        (1 / 6 : ℝ) * (‖f 0 - f 1‖ ^ 2 + ‖f 0 - f 2‖ ^ 2 +
          ‖f 1 - f 3‖ ^ 2 + ‖f 2 - f 3‖ ^ 2) := by
    rw [discreteDirichletEnergy_def, sum_cotLaplacian_inner]
    simp only [Fin.sum_univ_four]
    rw [norm_sub_rev (f 1) (f 0), norm_sub_rev (f 2) (f 0), norm_sub_rev (f 3) (f 0),
      norm_sub_rev (f 2) (f 1), norm_sub_rev (f 3) (f 1), norm_sub_rev (f 3) (f 2)]
    simp [cotWeight_vTet2]; ring
  have harea : surfaceArea tetrahedronSurface f =
      triArea (f 0) (f 1) (f 2) + triArea (f 0) (f 1) (f 3) +
        triArea (f 0) (f 2) (f 3) + triArea (f 1) (f 2) (f 3) := by
    let g (F : Finset (Fin 4)) : ℝ :=
      if 3 ∉ F then triArea (f 0) (f 1) (f 2) else if 2 ∉ F then triArea (f 0) (f 1) (f 3)
      else if 1 ∉ F then triArea (f 0) (f 2) (f 3) else triArea (f 1) (f 2) (f 3)
    have hg : ∀ F ∈ tetrahedronSurface.faces.attach, faceArea tetrahedronSurface f F.1 F.2 =
        g F.1 := by
      rintro ⟨F, hF⟩ _
      have hc : F = {0, 1, 2} ∨ F = {0, 1, 3} ∨ F = {0, 2, 3} ∨ F = {1, 2, 3} := by
        revert F hF; decide
      rcases hc with rfl | rfl | rfl | rfl <;>
        simpa [g] using faceArea_triple tetrahedronSurface f (by decide) (by decide) (by decide) hF
    rw [surfaceArea_def, Finset.sum_congr rfl hg, Finset.sum_attach (f := g),
      show tetrahedronSurface.faces = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp [g]; ring
  rw [discreteConformalEnergy_def, hdir_val, harea]

private noncomputable def symPermMatrix (σ : Equiv.Perm (Fin 4)) (s₀ s₁ : ℝ) :
    Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 ∧ q.2 = σ p.2 then (if p.1 = 0 then s₀ else s₁) else 0

private lemma symPermMatrix_isSymm {σ : Equiv.Perm (Fin 4)} (hσ : ∀ i, σ (σ i) = i)
    (s₀ s₁ : ℝ) : (symPermMatrix σ s₀ s₁).IsSymm := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.transpose_apply, symPermMatrix, Matrix.of_apply]
  by_cases hab : b = a
  · subst hab; simp [show i = σ j ↔ j = σ i from ⟨fun h ↦ by rw [h, hσ], fun h ↦ by rw [h, hσ]⟩]
  · simp [hab, Ne.symm hab]

private lemma symPermMatrix_mulVec (σ : Equiv.Perm (Fin 4)) (s₀ s₁ : ℝ) (w : Fin 2 × Fin 4 → ℝ)
    (a : Fin 2) (i : Fin 4) :
    (symPermMatrix σ s₀ s₁ *ᵥ w) (a, i) = (if a = 0 then s₀ else s₁) * w (a, σ i) := by
  simp only [Matrix.mulVec, dotProduct, symPermMatrix, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun b _ hba ↦
      Finset.sum_eq_zero fun j _ ↦ by simp [hba.symm],
    Finset.sum_eq_single_of_mem (σ i) (Finset.mem_univ (σ i)) fun j _ hji ↦ by simp [hji]]
  simp

private lemma symPermMatrix_fixed_of_energy_inv
    (σ : Equiv.Perm (Fin 4)) (hσ : ∀ i, σ (σ i) = i) (s₀ s₁ : ℝ) (a ω₀ : Fin 2 × Fin 4 → ℝ)
    (hf₀ : IsNonDegenerateEmbedding tetrahedronSurface
      (sphCoordMap (sphThetaOf ω₀) (sphPhiOf ω₀)))
    (hfix : (fun ω ↦ a + symPermMatrix σ s₀ s₁ *ᵥ ω) ω₀ = ω₀)
    (hinv : ∀ ω : Fin 2 × Fin 4 → ℝ,
      sphericalConformalEnergy tetrahedronSurface vTet2
          (sphThetaOf (a + symPermMatrix σ s₀ s₁ *ᵥ ω))
          (sphPhiOf (a + symPermMatrix σ s₀ s₁ *ᵥ ω)) =
        sphericalConformalEnergy tetrahedronSurface vTet2 (sphThetaOf ω) (sphPhiOf ω)) :
    symPermMatrix σ s₀ s₁ *ᵥ sphericalGrad tetrahedronSurface vTet2 (sphThetaOf ω₀) (sphPhiOf ω₀) =
        sphericalGrad tetrahedronSurface vTet2 (sphThetaOf ω₀) (sphPhiOf ω₀) ∧
      ∀ u : Fin 2 × Fin 4 → ℝ,
        symPermMatrix σ s₀ s₁ *ᵥ (sphericalHessian tetrahedronSurface vTet2
          (sphThetaOf ω₀) (sphPhiOf ω₀) *ᵥ (symPermMatrix σ s₀ s₁ *ᵥ u)) =
          sphericalHessian tetrahedronSurface vTet2 (sphThetaOf ω₀) (sphPhiOf ω₀) *ᵥ u := by
  let D := symPermMatrix σ s₀ s₁
  let S : (Fin 2 × Fin 4 → ℝ) → (Fin 2 × Fin 4 → ℝ) := fun ω ↦ a + matrixMulVecCLM D ω
  have hS_eq : ∀ ω, S ω = a + D *ᵥ ω := fun ω ↦ by simp [S]
  have hfixS : S ω₀ = ω₀ := (hS_eq ω₀).trans hfix
  let G : (Fin 2 × Fin 4 → ℝ) → (Fin 2 × Fin 4 → ℝ) :=
    fun ω ↦ sphericalGrad tetrahedronSurface vTet2 (sphThetaOf ω) (sphPhiOf ω)
  have hSymm : D.IsSymm := symPermMatrix_isSymm hσ s₀ s₁
  have hcont_map : Continuous (fun ω : Fin 2 × Fin 4 → ℝ ↦
      sphCoordMap (sphThetaOf ω) (sphPhiOf ω)) := by
    refine continuous_pi fun i ↦ (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
      (continuous_pi fun c ↦ ?_)
    fin_cases c
    · exact (Real.continuous_cos.comp (continuous_apply (0, i))).mul
        (Real.continuous_sin.comp (continuous_apply (1, i)))
    · exact (Real.continuous_sin.comp (continuous_apply (0, i))).mul
        (Real.continuous_sin.comp (continuous_apply (1, i)))
    · exact Real.continuous_cos.comp (continuous_apply (1, i))
  have hΩ_open : IsOpen {ω : Fin 2 × Fin 4 → ℝ | IsNonDegenerateEmbedding tetrahedronSurface
      (sphCoordMap (sphThetaOf ω) (sphPhiOf ω))} :=
    (isOpen_nonDegenerateEmbedding tetrahedronSurface).preimage hcont_map
  have hS_cont : Continuous S := continuous_const.add (matrixMulVecCLM D).continuous
  have hU_mem : (S ⁻¹' {ω | IsNonDegenerateEmbedding tetrahedronSurface
      (sphCoordMap (sphThetaOf ω) (sphPhiOf ω))} ∩
      {ω | IsNonDegenerateEmbedding tetrahedronSurface (sphCoordMap (sphThetaOf ω) (sphPhiOf ω))}) ∈
      𝓝 ω₀ :=
    ((hΩ_open.preimage hS_cont).inter hΩ_open).mem_nhds
      ⟨by rw [Set.mem_preimage, Set.mem_ofPred_eq, hfixS]; exact hf₀, hf₀⟩
  have hS_fd : ∀ ω, HasFDerivAt S (matrixMulVecCLM D) ω :=
    fun ω ↦ (matrixMulVecCLM D).hasFDerivAt.const_add a
  have hG_eq : ∀ ω, IsNonDegenerateEmbedding tetrahedronSurface
        (sphCoordMap (sphThetaOf ω) (sphPhiOf ω)) →
      IsNonDegenerateEmbedding tetrahedronSurface
        (sphCoordMap (sphThetaOf (S ω)) (sphPhiOf (S ω))) → D *ᵥ G (S ω) = G ω := fun ω hω hSω ↦ by
    have hΦ1 := hasFDerivAt_sphericalConformalEnergy tetrahedronSurface vTet2 hω
    have hΦ2 := hasFDerivAt_sphericalConformalEnergy tetrahedronSurface vTet2 hSω
    rw [sphAnglesPack_sphThetaOf_sphPhiOf] at hΦ1 hΦ2
    have hcomp := (hΦ2.comp ω (hS_fd ω)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ω' ↦
      by change sphericalConformalEnergy tetrahedronSurface vTet2 (sphThetaOf ω') (sphPhiOf ω') =
          sphericalConformalEnergy tetrahedronSurface vTet2 (sphThetaOf (S ω')) (sphPhiOf (S ω'))
         rw [hS_eq]; exact (hinv ω').symm)
    ext p
    have hp := DFunLike.congr_fun (hcomp.unique hΦ1) (Pi.single p 1)
    simp only [ContinuousLinearMap.comp_apply, matrixMulVecCLM_apply, sphericalGradCLM_apply] at hp
    have hleft : G (S ω) ⬝ᵥ (D *ᵥ Pi.single p 1) = (D *ᵥ G (S ω)) p := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq, dotProduct_single, mul_one]
    exact hleft.symm.trans (hp.trans (by rw [dotProduct_single, mul_one]))
  have hG_fd := hasFDerivAt_sphericalGrad tetrahedronSurface vTet2 hf₀
  rw [sphAnglesPack_sphThetaOf_sphPhiOf] at hG_fd
  have hG_S : HasFDerivAt G
      (sphericalHessianCLM tetrahedronSurface vTet2 (sphThetaOf ω₀) (sphPhiOf ω₀)) (S ω₀) := by
    rw [hfixS]; exact hG_fd
  have hcomp_fd : HasFDerivAt G
      (((matrixMulVecCLM D).comp (sphericalHessianCLM tetrahedronSurface vTet2
        (sphThetaOf ω₀) (sphPhiOf ω₀))).comp (matrixMulVecCLM D)) ω₀ :=
    ((matrixMulVecCLM D).hasFDerivAt.comp ω₀ (hG_S.comp ω₀ (hS_fd ω₀))).congr_of_eventuallyEq
      (Filter.eventually_of_mem hU_mem fun ω ⟨hSω, hω⟩ ↦ by
        change G ω = matrixMulVecCLM D (G (S ω))
        rw [matrixMulVecCLM_apply]; exact (hG_eq ω hω hSω).symm)
  refine ⟨by simpa only [hfixS] using hG_eq ω₀ hf₀ (by rw [hfixS]; exact hf₀), fun u ↦ ?_⟩
  simpa only [ContinuousLinearMap.comp_apply, matrixMulVecCLM_apply,
    sphericalHessianCLM_apply] using DFunLike.congr_fun (hcomp_fd.unique hG_fd) u

private lemma eq_smul_tetAltVec_of_fixed (w : Fin 2 × Fin 4 → ℝ)
    (h1 : symPermMatrix ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩ (-1) (-1) *ᵥ w = w)
    (h2 : symPermMatrix ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩ (-1) (-1) *ᵥ w = w)
    (h3 : symPermMatrix ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩ 1 1 *ᵥ w = w)
    (h4 : symPermMatrix ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩ (-1) 1 *ᵥ w = w) :
    w = w (1, 0) • tetAltVec := by
  have e40 := congrFun h4 (0, 0); have e10 := congrFun h1 (0, 1)
  have e20 := congrFun h2 (0, 2); have e30 := congrFun h3 (0, 3)
  have e11 := congrFun h1 (1, 1); have e21 := congrFun h2 (1, 2); have e31 := congrFun h3 (1, 3)
  simp [symPermMatrix_mulVec] at e40 e10 e20 e30 e11 e21 e31
  ext ⟨a, i⟩; fin_cases a <;> fin_cases i <;> simp [tetAltVec_apply] <;> linarith

private lemma inv_sqrt3_lt_one_alg : (1 : ℝ) / Real.sqrt 3 < 1 := by
  rw [div_lt_one (by positivity), ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma inv_sqrt3_ge_neg_one : (-1 : ℝ) ≤ 1 / Real.sqrt 3 :=
  le_trans (by norm_num) (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 3)

private lemma tetSph_trig_eval (i : Fin 4) :
    Real.sin (tetSphPhi i) = 2 / Real.sqrt 6 ∧
      Real.cos (tetSphPhi i) = (1 / Real.sqrt 3) * ![1, -1, -1, 1] i ∧
      Real.cos (tetSphTheta i) = (Real.sqrt 2 / 2) * ![1, 1, -1, -1] i ∧
      Real.sin (tetSphTheta i) = (Real.sqrt 2 / 2) * ![1, -1, 1, -1] i := by
  have hcos : Real.cos (Real.arccos (1 / Real.sqrt 3)) = 1 / Real.sqrt 3 :=
    Real.cos_arccos inv_sqrt3_ge_neg_one inv_sqrt3_lt_one_alg.le
  have hsin : Real.sin (Real.arccos (1 / Real.sqrt 3)) = 2 / Real.sqrt 6 := by
    rw [Real.sin_arccos, div_pow, one_pow, Real.sq_sqrt (by norm_num),
      ← sq_eq_sq₀ (by positivity) (by positivity), Real.sq_sqrt (by norm_num), div_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hpi : Real.arccos (-1 / Real.sqrt 3) = Real.pi - Real.arccos (1 / Real.sqrt 3) := by
    rw [neg_div, Real.arccos_neg]
  have hpi_s : Real.sin (Real.arccos (-1 / Real.sqrt 3)) = 2 / Real.sqrt 6 := by
    rw [hpi, Real.sin_pi_sub, hsin]
  have hpi_c : Real.cos (Real.arccos (-1 / Real.sqrt 3)) = -1 / Real.sqrt 3 := by
    rw [hpi, Real.cos_pi_sub, hcos]; ring
  rw [tetSphPhi_def, tetSphTheta_def]; fin_cases i
  · exact ⟨hsin, by dsimp; rw [hcos]; ring, by simp [Real.cos_pi_div_four],
      by simp [Real.sin_pi_div_four]⟩
  · exact ⟨hpi_s, by dsimp; rw [hpi_c]; ring,
      by simp [show 7 * Real.pi / 4 = -(Real.pi / 4) + 2 * Real.pi by ring, Real.cos_add_two_pi,
        Real.cos_pi_div_four],
      by simp [show 7 * Real.pi / 4 = -(Real.pi / 4) + 2 * Real.pi by ring, Real.sin_add_two_pi,
        Real.sin_pi_div_four]⟩
  · exact ⟨hpi_s, by dsimp; rw [hpi_c]; ring,
      by simp [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four],
      by simp [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_four]⟩
  · exact ⟨hsin, by dsimp; rw [hcos]; ring,
      by simp [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_four],
      by simp [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_four]⟩

private lemma surfaceArea_tetrahedron_perm (σ : Equiv.Perm (Fin 4))
    (f : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    surfaceArea tetrahedronSurface (f ∘ σ) = surfaceArea tetrahedronSurface f := by
  have hcard3 : ∀ F : Finset (Fin 4), F ∈ tetrahedronSurface.faces ↔ F.card = 3 := by decide
  have hmem : ∀ F ∈ tetrahedronSurface.faces, F.image σ ∈ tetrahedronSurface.faces := fun F hF ↦
    (hcard3 _).mpr (by rw [Finset.card_image_of_injective F σ.injective]; exact (hcard3 F).mp hF)
  have himg : ∀ F ∈ tetrahedronSurface.faces, F.image σ.symm ∈ tetrahedronSurface.faces :=
    fun F hF ↦ (hcard3 _).mpr
      (by rw [Finset.card_image_of_injective F σ.symm.injective]; exact (hcard3 F).mp hF)
  rw [surfaceArea_def, surfaceArea_def]
  refine Finset.sum_bij (fun F _ ↦ ⟨F.1.image σ, hmem F.1 F.2⟩) (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (Finset.image_injective σ.injective (congrArg Subtype.val h)))
    (fun G _ ↦ ⟨⟨G.1.image σ.symm, himg G.1 G.2⟩, Finset.mem_attach _ _,
      Subtype.ext (by ext x; simp)⟩) (fun F _ ↦ ?_)
  let g := DiscreteConformal.faceVerts F.1 (tetrahedronSurface.face_card F.1 F.2)
  let g' : Fin 3 ↪ Fin 4 := g.trans σ.toEmbedding
  have hg' : Finset.univ.image g' = F.1.image σ := by
    rw [← DiscreteConformal.image_faceVerts F.1 (tetrahedronSurface.face_card F.1 F.2),
      Finset.image_image]; rfl
  rw [faceArea_def, faceArea_eq_triArea tetrahedronSurface f (hmem F.1 F.2) g' hg']; rfl

private lemma discreteConformalEnergy_vTet2_perm_isom (σ : Equiv.Perm (Fin 4))
    (U : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hpair : ∀ i j : Fin 4,
      ((σ i = 0 ∧ σ j = 3) ∨ (σ i = 3 ∧ σ j = 0) ∨
        (σ i = 1 ∧ σ j = 2) ∨ (σ i = 2 ∧ σ j = 1)) ↔
      ((i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))
    (f : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    discreteConformalEnergy tetrahedronSurface vTet2 (fun i ↦ U (f (σ i))) =
      discreteConformalEnergy tetrahedronSurface vTet2 f := by
  have hcot : ∀ i j, cotWeight tetrahedronSurface vTet2 (σ i) (σ j) =
      cotWeight tetrahedronSurface vTet2 i j := fun i j ↦ by
    simp only [cotWeight_vTet2, σ.injective.eq_iff, hpair i j]
  have hdir : discreteDirichletEnergy tetrahedronSurface vTet2 (fun i ↦ U (f (σ i))) =
      discreteDirichletEnergy tetrahedronSurface vTet2 f := by
    rw [discreteDirichletEnergy_def, sum_cotLaplacian_inner,
      discreteDirichletEnergy_def, sum_cotLaplacian_inner]
    congr 2
    calc (∑ i, ∑ j, cotWeight tetrahedronSurface vTet2 i j * ‖U (f (σ i)) - U (f (σ j))‖ ^ 2)
        = ∑ i, ∑ j, cotWeight tetrahedronSurface vTet2 (σ i) (σ j) * ‖f (σ i) - f (σ j)‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [← map_sub, U.norm_map, hcot i j]
      _ = ∑ i, ∑ j, cotWeight tetrahedronSurface vTet2 i j * ‖f i - f j‖ ^ 2 :=
          (Finset.sum_congr rfl fun i _ ↦
            Equiv.sum_comp σ fun j ↦
              cotWeight tetrahedronSurface vTet2 (σ i) j * ‖f (σ i) - f j‖ ^ 2).trans
            (Equiv.sum_comp σ fun i ↦
              ∑ j, cotWeight tetrahedronSurface vTet2 i j * ‖f i - f j‖ ^ 2)
  have harea : surfaceArea tetrahedronSurface (fun i ↦ U (f (σ i))) =
      surfaceArea tetrahedronSurface f := by
    rw [← surfaceArea_tetrahedron_perm σ f, surfaceArea_def, surfaceArea_def]
    exact Finset.sum_congr rfl fun F _ ↦
      faceArea_linearIsometry tetrahedronSurface U (f ∘ σ) F.1 F.2
  rw [discreteConformalEnergy_def, discreteConformalEnergy_def, hdir, harea]

private lemma vTet2_sym_fixed (σ : Equiv.Perm (Fin 4)) (hσ : ∀ i, σ (σ i) = i) (s₀ s₁ : ℝ)
    (a : Fin 2 × Fin 4 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hpair : ∀ i j : Fin 4,
      ((σ i = 0 ∧ σ j = 3) ∨ (σ i = 3 ∧ σ j = 0) ∨
        (σ i = 1 ∧ σ j = 2) ∨ (σ i = 2 ∧ σ j = 1)) ↔
      ((i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))
    (hcoord : ∀ (ω : Fin 2 × Fin 4 → ℝ) (i : Fin 4),
      sphCoordPoint (a (0, i) + s₀ * ω (0, σ i)) (a (1, i) + s₁ * ω (1, σ i)) =
        orthogonalLinearIsometry R hR (sphCoordPoint (ω (0, σ i)) (ω (1, σ i))))
    (hfix : a + symPermMatrix σ s₀ s₁ *ᵥ sphAnglesPack tetSphTheta tetSphPhi =
      sphAnglesPack tetSphTheta tetSphPhi) :
    symPermMatrix σ s₀ s₁ *ᵥ sphericalGrad tetrahedronSurface vTet2 tetSphTheta tetSphPhi =
        sphericalGrad tetrahedronSurface vTet2 tetSphTheta tetSphPhi ∧
      ∀ u : Fin 2 × Fin 4 → ℝ,
        symPermMatrix σ s₀ s₁ *ᵥ (sphericalHessian tetrahedronSurface vTet2 tetSphTheta tetSphPhi *ᵥ
          (symPermMatrix σ s₀ s₁ *ᵥ u)) =
          sphericalHessian tetrahedronSurface vTet2 tetSphTheta tetSphPhi *ᵥ u := by
  let ω₀ := sphAnglesPack tetSphTheta tetSphPhi
  have hf₀ : IsNonDegenerateEmbedding tetrahedronSurface
      (sphCoordMap (sphThetaOf ω₀) (sphPhiOf ω₀)) := by
    rw [sphThetaOf_sphAnglesPack, sphPhiOf_sphAnglesPack, sphCoordMap_tetSph]
    exact isNonDegenerateEmbedding_regularSphericalTetrahedron
  have hinv : ∀ ω : Fin 2 × Fin 4 → ℝ,
      sphericalConformalEnergy tetrahedronSurface vTet2
          (sphThetaOf (a + symPermMatrix σ s₀ s₁ *ᵥ ω))
          (sphPhiOf (a + symPermMatrix σ s₀ s₁ *ᵥ ω)) =
        sphericalConformalEnergy tetrahedronSurface vTet2 (sphThetaOf ω) (sphPhiOf ω) := fun ω ↦ by
    have hmap : sphCoordMap (sphThetaOf (a + symPermMatrix σ s₀ s₁ *ᵥ ω))
          (sphPhiOf (a + symPermMatrix σ s₀ s₁ *ᵥ ω)) =
        fun i ↦ orthogonalLinearIsometry R hR (sphCoordMap (sphThetaOf ω) (sphPhiOf ω) (σ i)) := by
      ext i c
      simp only [sphCoordMap_apply, sphThetaOf_apply, sphPhiOf_apply, Pi.add_apply,
        symPermMatrix_mulVec, Fin.isValue, ↓reduceIte, one_ne_zero]
      exact congrArg (· c) (hcoord ω i)
    simp only [sphericalConformalEnergy_def, hmap]
    exact discreteConformalEnergy_vTet2_perm_isom σ (orthogonalLinearIsometry R hR) hpair _
  simpa only [ω₀, sphThetaOf_sphAnglesPack, sphPhiOf_sphAnglesPack] using
    symPermMatrix_fixed_of_energy_inv σ hσ s₀ s₁ a ω₀ hf₀ hfix hinv

private noncomputable def tetAlpha0 : ℝ := Real.arccos (1 / Real.sqrt 3)

private lemma cos_tetAlpha0 : Real.cos tetAlpha0 = 1 / Real.sqrt 3 :=
  Real.cos_arccos inv_sqrt3_ge_neg_one inv_sqrt3_lt_one_alg.le

private lemma sin_tetAlpha0 : Real.sin tetAlpha0 = 2 / Real.sqrt 6 := by
  simpa [tetSphPhi_def, tetAlpha0] using (tetSph_trig_eval 0).1

private lemma tetAlpha0_mem_Ioo : tetAlpha0 ∈ Set.Ioo (Real.pi / 6) (Real.pi / 3) := by
  have hlt1 : (1 / 2 : ℝ) < 1 / Real.sqrt 3 := lt_of_pow_lt_pow_left₀ 2 (by positivity) <| by
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hlt2 : 1 / Real.sqrt 3 < Real.sqrt 3 / 2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) <| by
    rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq3 : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [show Real.pi / 6 = Real.arccos (Real.sqrt 3 / 2) by
        rw [← Real.cos_pi_div_six, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])],
      tetAlpha0]
    exact Real.arccos_lt_arccos inv_sqrt3_ge_neg_one hlt2 (by linarith)
  · rw [show Real.pi / 3 = Real.arccos (1 / 2) by
        rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])],
      tetAlpha0]
    exact Real.arccos_lt_arccos (by norm_num) hlt1 inv_sqrt3_lt_one_alg.le

private lemma sphCoordMap_tetCurve (t : ℝ) :
    let γ := sphAnglesPack tetSphTheta tetSphPhi + t • tetAltVec
    let f := sphCoordMap (sphThetaOf γ) (sphPhiOf γ)
    let r := Real.sqrt 2 / 2
    let s := Real.sin (tetAlpha0 + t)
    let c := Real.cos (tetAlpha0 + t)
    f 0 = WithLp.toLp 2 ![r * s, r * s, c] ∧
      f 1 = WithLp.toLp 2 ![r * s, -(r * s), -c] ∧
      f 2 = WithLp.toLp 2 ![-(r * s), r * s, -c] ∧
      f 3 = WithLp.toLp 2 ![-(r * s), -(r * s), c] := by
  intro γ f r s c
  have hpi : Real.arccos (-1 / Real.sqrt 3) = Real.pi - tetAlpha0 := by
    rw [neg_div, Real.arccos_neg, tetAlpha0]
  have hθ : ∀ i : Fin 4, sphThetaOf γ i = tetSphTheta i := fun i ↦ by simp [γ, sphThetaOf_apply]
  have hφ : ∀ i : Fin 4, Real.sin (sphPhiOf γ i) = s ∧
      Real.cos (sphPhiOf γ i) = ![c, -c, -c, c] i := fun i ↦ by
    fin_cases i
    · simp [γ, sphPhiOf_apply, tetSphPhi_def, tetAlpha0, s, c]
    · simp [γ, sphPhiOf_apply, tetSphPhi_def, hpi,
        show Real.pi - tetAlpha0 + -t = Real.pi - (tetAlpha0 + t) by ring,
        Real.sin_pi_sub, Real.cos_pi_sub, s, c]
    · simp [γ, sphPhiOf_apply, tetSphPhi_def, hpi,
        show Real.pi - tetAlpha0 + -t = Real.pi - (tetAlpha0 + t) by ring,
        Real.sin_pi_sub, Real.cos_pi_sub, s, c]
    · simp [γ, sphPhiOf_apply, tetSphPhi_def, tetAlpha0, s, c]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine PiLp.ext fun k ↦ ?_
    rcases (by fin_cases k <;> decide : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · dsimp only [f, r]; rw [sphCoordMap_apply, sphCoordPoint_zero, hθ,
        (tetSph_trig_eval _).2.2.1, (hφ _).1]; simp
    · dsimp only [f, r]; rw [sphCoordMap_apply, sphCoordPoint_one, hθ,
        (tetSph_trig_eval _).2.2.2, (hφ _).1]; simp
    · dsimp only [f]; rw [sphCoordMap_apply, sphCoordPoint_two, (hφ _).2]; simp

private lemma tetCurve_nonDegenerate_and_energy {t : ℝ} (ht : t ∈ Metric.ball 0 (Real.pi / 6)) :
    let γ := sphAnglesPack tetSphTheta tetSphPhi + t • tetAltVec
    let f := sphCoordMap (sphThetaOf γ) (sphPhiOf γ)
    IsNonDegenerateEmbedding tetrahedronSurface f ∧
      sphericalConformalEnergy tetrahedronSurface vTet2 (sphThetaOf γ) (sphPhiOf γ) =
        20 / 3 - 4 * Real.cos (tetAlpha0 + t) ^ 2 -
          4 * Real.sin (tetAlpha0 + t) * Real.sqrt (1 + 3 * Real.cos (tetAlpha0 + t) ^ 2) := by
  intro γ f
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
  obtain ⟨hlo, hhi⟩ := tetAlpha0_mem_Ioo; rcases ht with ⟨ht1, ht2⟩
  have hs_pos : 0 < Real.sin (tetAlpha0 + t) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  set s := Real.sin (tetAlpha0 + t); set c := Real.cos (tetAlpha0 + t)
  set A := s * Real.sqrt (1 + 3 * c ^ 2)
  have hA_pos : 0 < A := by positivity
  obtain ⟨hf0, hf1, hf2, hf3⟩ := sphCoordMap_tetCurve t
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (tetAlpha0 + t)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs4 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]; norm_num
  have htri (x y z : Fin 3 → ℝ)
      (hx : ((x 1 - y 1) * (y 2 - z 2) - (x 2 - y 2) * (y 1 - z 1)) ^ 2 +
          ((x 2 - y 2) * (y 0 - z 0) - (x 0 - y 0) * (y 2 - z 2)) ^ 2 +
          ((x 0 - y 0) * (y 1 - z 1) - (x 1 - y 1) * (y 0 - z 0)) ^ 2 =
        4 * s ^ 2 * (1 + 3 * c ^ 2)) :
      triArea (WithLp.toLp 2 x) (WithLp.toLp 2 y) (WithLp.toLp 2 z) = A := by
    have hsq : ‖EuclideanGeometry.euclideanCross (WithLp.toLp 2 x - WithLp.toLp 2 y)
        (WithLp.toLp 2 y - WithLp.toLp 2 z)‖ ^ 2 = 4 * s ^ 2 * (1 + 3 * c ^ 2) := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        EuclideanGeometry.euclideanCross_apply, cross_apply, PiLp.sub_apply, Real.norm_eq_abs,
        sq_abs]
      exact hx
    have h2 : (2 * triArea (WithLp.toLp 2 x) (WithLp.toLp 2 y) (WithLp.toLp 2 z)) ^ 2 =
        (2 * A) ^ 2 := by
      rw [triArea_eq_norm_cross,
        show ∀ r : ℝ, (2 * ((1 / 2 : ℝ) * r)) ^ 2 = r ^ 2 from fun _ ↦ by ring, hsq]
      dsimp [A]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
      ((sq_eq_sq₀ (mul_nonneg zero_le_two (triArea_nonneg _ _ _)) (by positivity)).mp h2)
  have harea4 : triArea (f 0) (f 1) (f 2) = A ∧ triArea (f 0) (f 1) (f 3) = A ∧
      triArea (f 0) (f 2) (f 3) = A ∧ triArea (f 1) (f 2) (f 3) = A := by
    dsimp only [f, γ]; rw [hf0, hf1, hf2, hf3]
    refine ⟨htri _ _ _ ?_, htri _ _ _ ?_, htri _ _ _ ?_, htri _ _ _ ?_⟩ <;>
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        ring_nf; rw [hs4, hs2]; linear_combination 4 * s ^ 2 * hsc
  have hnd : IsNonDegenerateEmbedding tetrahedronSurface f := by
    intro F hF
    have hc : F = {0, 1, 2} ∨ F = {0, 1, 3} ∨ F = {0, 2, 3} ∨ F = {1, 2, 3} := by
      revert F hF; decide
    rcases hc with rfl | rfl | rfl | rfl <;>
      · rw [faceArea_triple _ _ (by decide) (by decide) (by decide) hF]
        first | rw [harea4.1] | rw [harea4.2.1] | rw [harea4.2.2.1] | rw [harea4.2.2.2]
        exact hA_pos
  refine ⟨hnd, ?_⟩
  have hnorm_sq (x y : Fin 3 → ℝ) : ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ^ 2 =
      (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs,
      sq_abs]
  have hnorms : (‖f 0 - f 3‖ ^ 2 = 4 * s ^ 2 ∧ ‖f 1 - f 2‖ ^ 2 = 4 * s ^ 2) ∧
      (‖f 0 - f 1‖ ^ 2 = 2 * s ^ 2 + 4 * c ^ 2 ∧ ‖f 0 - f 2‖ ^ 2 = 2 * s ^ 2 + 4 * c ^ 2 ∧
       ‖f 1 - f 3‖ ^ 2 = 2 * s ^ 2 + 4 * c ^ 2 ∧ ‖f 2 - f 3‖ ^ 2 = 2 * s ^ 2 + 4 * c ^ 2) := by
    dsimp only [f, γ]; rw [hf0, hf1, hf2, hf3]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
      · rw [hnorm_sq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]; ring_nf; rw [hs2]; ring
  have hE : (2 / 3 : ℝ) * (‖f 0 - f 3‖ ^ 2 + ‖f 1 - f 2‖ ^ 2) +
      (1 / 6 : ℝ) * (‖f 0 - f 1‖ ^ 2 + ‖f 0 - f 2‖ ^ 2 + ‖f 1 - f 3‖ ^ 2 + ‖f 2 - f 3‖ ^ 2) -
      (triArea (f 0) (f 1) (f 2) + triArea (f 0) (f 1) (f 3) +
        triArea (f 0) (f 2) (f 3) + triArea (f 1) (f 2) (f 3)) =
      20 / 3 - 4 * c ^ 2 - 4 * s * Real.sqrt (1 + 3 * c ^ 2) := by
    rw [hnorms.1.1, hnorms.1.2, hnorms.2.1, hnorms.2.2.1, hnorms.2.2.2.1, hnorms.2.2.2.2,
      harea4.1, harea4.2.1, harea4.2.2.1, harea4.2.2.2]
    linear_combination (20 / 3 : ℝ) * hsc
  rw [sphericalConformalEnergy_def, discreteConformalEnergy_vTet2_eq]; exact hE

private lemma hasDerivAt_tetCurve_model (t : ℝ) :
    HasDerivAt
      (fun x ↦ 20 / 3 - 4 * Real.cos (tetAlpha0 + x) ^ 2 -
        4 * Real.sin (tetAlpha0 + x) * Real.sqrt (1 + 3 * Real.cos (tetAlpha0 + x) ^ 2))
      (8 * Real.cos (tetAlpha0 + t) * Real.sin (tetAlpha0 + t) +
        8 * Real.cos (tetAlpha0 + t) * (1 - 3 * Real.cos (tetAlpha0 + t) ^ 2) /
          Real.sqrt (1 + 3 * Real.cos (tetAlpha0 + t) ^ 2)) t := by
  have hu : HasDerivAt (fun x ↦ tetAlpha0 + x) 1 t := (hasDerivAt_id t).const_add tetAlpha0
  have hc : HasDerivAt (fun x ↦ Real.cos (tetAlpha0 + x)) (-Real.sin (tetAlpha0 + t)) t := by
    simpa only [mul_one] using hu.cos
  have hs : HasDerivAt (fun x ↦ Real.sin (tetAlpha0 + x)) (Real.cos (tetAlpha0 + t)) t := by
    simpa only [mul_one] using hu.sin
  have hR_pos : 0 < 1 + 3 * Real.cos (tetAlpha0 + t) ^ 2 := by positivity
  have hsqrt := (((hc.fun_pow 2).const_mul 3).const_add 1).sqrt hR_pos.ne'
  refine (((hasDerivAt_const t (20 / 3 : ℝ)).fun_sub ((hc.fun_pow 2).const_mul 4)).fun_sub
    ((hs.const_mul 4).fun_mul hsqrt)).congr_deriv ?_
  have hr_ne : Real.sqrt (1 + 3 * Real.cos (tetAlpha0 + t) ^ 2) ≠ 0 := by positivity
  have hsc : Real.sin (tetAlpha0 + t) ^ 2 = 1 - Real.cos (tetAlpha0 + t) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (tetAlpha0 + t)]
  field_simp [hr_ne]
  rw [mul_comm (Real.cos (tetAlpha0 + t) ^ 2) 3, Real.sq_sqrt hR_pos.le, hsc]; ring

private lemma hasDerivAt_tetCurve_modelDeriv_zero :
    HasDerivAt
      (fun x ↦ 8 * Real.cos (tetAlpha0 + x) * Real.sin (tetAlpha0 + x) +
        8 * Real.cos (tetAlpha0 + x) * (1 - 3 * Real.cos (tetAlpha0 + x) ^ 2) /
          Real.sqrt (1 + 3 * Real.cos (tetAlpha0 + x) ^ 2))
      (4 * ((4 * Real.sqrt 3 - 2) / 3)) 0 := by
  have hu : HasDerivAt (fun x ↦ tetAlpha0 + x) 1 0 := (hasDerivAt_id 0).const_add tetAlpha0
  have hc : HasDerivAt (fun x ↦ Real.cos (tetAlpha0 + x)) (-Real.sin (tetAlpha0 + 0)) 0 := by
    simpa only [mul_one] using hu.cos
  have hs : HasDerivAt (fun x ↦ Real.sin (tetAlpha0 + x)) (Real.cos (tetAlpha0 + 0)) 0 := by
    simpa only [mul_one] using hu.sin
  have hR_pos : 0 < 1 + 3 * Real.cos (tetAlpha0 + 0) ^ 2 := by positivity
  have hsqrt := (((hc.fun_pow 2).const_mul 3).const_add 1).sqrt hR_pos.ne'
  have hB := (hasDerivAt_const 0 (1 : ℝ)).fun_sub ((hc.fun_pow 2).const_mul 3)
  refine (((hc.const_mul 8).fun_mul hs).fun_add
    (((hc.const_mul 8).fun_mul hB).fun_div hsqrt (Real.sqrt_pos.mpr hR_pos).ne')).congr_deriv ?_
  rw [add_zero, cos_tetAlpha0, sin_tetAlpha0]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_4 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]; norm_num
  have hs3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hs3]
  have hs3_4 : Real.sqrt 3 ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs3]; norm_num
  have h26 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hr2 : Real.sqrt (1 + 3 * (1 / Real.sqrt 3) ^ 2) = Real.sqrt 2 := by
    rw [div_pow, one_pow, hs3]; norm_num
  have h13 : 1 - 3 * (1 / Real.sqrt 3) ^ 2 = 0 := by rw [div_pow, one_pow, hs3]; norm_num
  rw [hr2, h13, mul_zero, zero_add, h26]; simp only [Nat.reduceSub, pow_one]
  field_simp [show Real.sqrt 3 ≠ 0 by positivity, show Real.sqrt 2 ≠ 0 by positivity]
  ring_nf; rw [hs2, hs2_4, hs3_3, hs3_4]; ring

private lemma sphCoordPoint_linear_orthog {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) {θ₀ θ φ₀ φ s₀ s₁ : ℝ}
    (h0 : (Real.cos θ₀ * Real.cos (s₀ * θ) - Real.sin θ₀ * Real.sin (s₀ * θ)) *
        (Real.sin φ₀ * Real.cos (s₁ * φ) + Real.cos φ₀ * Real.sin (s₁ * φ)) =
      R 0 0 * (Real.cos θ * Real.sin φ) + R 0 1 * (Real.sin θ * Real.sin φ) + R 0 2 * Real.cos φ)
    (h1 : (Real.sin θ₀ * Real.cos (s₀ * θ) + Real.cos θ₀ * Real.sin (s₀ * θ)) *
        (Real.sin φ₀ * Real.cos (s₁ * φ) + Real.cos φ₀ * Real.sin (s₁ * φ)) =
      R 1 0 * (Real.cos θ * Real.sin φ) + R 1 1 * (Real.sin θ * Real.sin φ) + R 1 2 * Real.cos φ)
    (h2 : Real.cos φ₀ * Real.cos (s₁ * φ) - Real.sin φ₀ * Real.sin (s₁ * φ) =
      R 2 0 * (Real.cos θ * Real.sin φ) + R 2 1 * (Real.sin θ * Real.sin φ) + R 2 2 * Real.cos φ) :
    sphCoordPoint (θ₀ + s₀ * θ) (φ₀ + s₁ * φ) =
      orthogonalLinearIsometry R hR (sphCoordPoint θ φ) := by
  ext k
  rcases (by fin_cases k <;> decide : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · simp only [sphCoordPoint_zero, orthogonalLinearIsometry_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, sphCoordPoint_one, sphCoordPoint_two]
    rw [Real.cos_add, Real.sin_add]; exact h0
  · simp only [sphCoordPoint_one, orthogonalLinearIsometry_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, sphCoordPoint_zero, sphCoordPoint_two]
    rw [Real.sin_add, Real.sin_add]; exact h1
  · simp only [sphCoordPoint_two, orthogonalLinearIsometry_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, sphCoordPoint_zero, sphCoordPoint_one]
    rw [Real.cos_add]; exact h2

/-- Exact spherical gradient and Hessian evaluation on `vTet2` at `(tetSphTheta, tetSphPhi)`. -/
theorem vTet2_grad_hess_values :
    sphericalGrad tetrahedronSurface vTet2 tetSphTheta tetSphPhi =
        ((2 * Real.sqrt 2) / 3) • tetAltVec ∧
      sphericalHessian tetrahedronSurface vTet2 tetSphTheta tetSphPhi *ᵥ tetAltVec =
        ((4 * Real.sqrt 3 - 2) / 3) • tetAltVec := by
  let σ₁ : Equiv.Perm (Fin 4) := ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
  let σ₂ : Equiv.Perm (Fin 4) := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
  let σ₃ : Equiv.Perm (Fin 4) := ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩
  let σ₄ : Equiv.Perm (Fin 4) := ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
  let R₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, -1, 0], ![0, 0, -1]]
  let R₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]]
  let R₃ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-1, 0, 0], ![0, -1, 0], ![0, 0, 1]]
  let R₄ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
  have orth (R : Matrix (Fin 3) (Fin 3) ℝ) (h : Rᵀ * R = 1) :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mpr h
  have hR₁ := orth R₁ (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [R₁, Matrix.mul_apply, Fin.sum_univ_three])
  have hR₂ := orth R₂ (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [R₂, Matrix.mul_apply, Fin.sum_univ_three])
  have hR₃ := orth R₃ (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [R₃, Matrix.mul_apply, Fin.sum_univ_three])
  have hR₄ := orth R₄ (by ext i j; fin_cases i <;> fin_cases j <;>
    simp [R₄, Matrix.mul_apply, Fin.sum_univ_three])
  let a₁ : Fin 2 × Fin 4 → ℝ := fun p ↦ if p.1 = 0 then 2 * Real.pi else Real.pi
  let a₂ : Fin 2 × Fin 4 → ℝ :=
    fun p ↦ if p.1 = 0 then ![Real.pi, 3 * Real.pi, Real.pi, 3 * Real.pi] p.2 else Real.pi
  let a₃ : Fin 2 × Fin 4 → ℝ :=
    fun p ↦ if p.1 = 0 then ![-Real.pi, Real.pi, -Real.pi, Real.pi] p.2 else 0
  let a₄ : Fin 2 × Fin 4 → ℝ :=
    fun p ↦ if p.1 = 0 then ![Real.pi / 2, 5 * Real.pi / 2, 5 * Real.pi / 2, 5 * Real.pi / 2] p.2
      else 0
  have h3pi : Real.cos (3 * Real.pi) = -1 ∧ Real.sin (3 * Real.pi) = 0 := by
    rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi,
      Real.sin_add_two_pi, Real.cos_pi, Real.sin_pi]; exact ⟨rfl, rfl⟩
  have h5pi : Real.cos (5 * Real.pi / 2) = 0 ∧ Real.sin (5 * Real.pi / 2) = 1 := by
    rw [show 5 * Real.pi / 2 = Real.pi / 2 + 2 * Real.pi by ring, Real.cos_add_two_pi,
      Real.sin_add_two_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]; exact ⟨rfl, rfl⟩
  have ha₂ (i : Fin 4) : Real.cos (a₂ (0, i)) = -1 ∧ Real.sin (a₂ (0, i)) = 0 := by
    fin_cases i
    · simp [a₂]
    · change Real.cos (3 * Real.pi) = -1 ∧ Real.sin (3 * Real.pi) = 0; exact h3pi
    · simp [a₂]
    · change Real.cos (3 * Real.pi) = -1 ∧ Real.sin (3 * Real.pi) = 0; exact h3pi
  have ha₄ (i : Fin 4) : Real.cos (a₄ (0, i)) = 0 ∧ Real.sin (a₄ (0, i)) = 1 := by
    fin_cases i
    · simp [a₄]
    all_goals change Real.cos (5 * Real.pi / 2) = 0 ∧ Real.sin (5 * Real.pi / 2) = 1; exact h5pi
  have hs1 := vTet2_sym_fixed σ₁ (by decide) (-1) (-1) a₁ R₁ hR₁ (by decide)
    (fun _ _ ↦ sphCoordPoint_linear_orthog hR₁
      (by simp [a₁, R₁]) (by simp [a₁, R₁]) (by simp [a₁, R₁]))
    (by ext ⟨b, i⟩; fin_cases b
        · fin_cases i <;> simp [a₁, σ₁, symPermMatrix_mulVec, tetSphTheta_def] <;> ring
        · fin_cases i <;> simp [a₁, σ₁, symPermMatrix_mulVec, tetSphPhi_def, neg_div,
            Real.arccos_neg] <;> ring)
  have hs2 := vTet2_sym_fixed σ₂ (by decide) (-1) (-1) a₂ R₂ hR₂ (by decide)
    (fun _ i ↦ sphCoordPoint_linear_orthog hR₂
      (by rw [(ha₂ i).1, (ha₂ i).2]; simp [a₂, R₂])
      (by rw [(ha₂ i).1, (ha₂ i).2]; simp [a₂, R₂]) (by simp [a₂, R₂]))
    (by ext ⟨b, i⟩; fin_cases b
        · fin_cases i <;> simp [a₂, σ₂, symPermMatrix_mulVec, tetSphTheta_def] <;> ring
        · fin_cases i <;> simp [a₂, σ₂, symPermMatrix_mulVec, tetSphPhi_def, neg_div,
            Real.arccos_neg] <;> ring)
  have hs3 := vTet2_sym_fixed σ₃ (by decide) 1 1 a₃ R₃ hR₃ (by decide)
    (fun _ i ↦ sphCoordPoint_linear_orthog hR₃
      (by fin_cases i <;> simp [a₃, R₃]) (by fin_cases i <;> simp [a₃, R₃]) (by simp [a₃, R₃]))
    (by ext ⟨b, i⟩; fin_cases b
        · fin_cases i <;> simp [a₃, σ₃, symPermMatrix_mulVec, tetSphTheta_def] <;> ring
        · fin_cases i <;> simp [a₃, σ₃, symPermMatrix_mulVec, tetSphPhi_def])
  have hs4 := vTet2_sym_fixed σ₄ (by decide) (-1) 1 a₄ R₄ hR₄ (by decide)
    (fun _ i ↦ sphCoordPoint_linear_orthog hR₄
      (by rw [(ha₄ i).1, (ha₄ i).2]; simp [a₄, R₄])
      (by rw [(ha₄ i).1, (ha₄ i).2]; simp [a₄, R₄]) (by simp [a₄, R₄]))
    (by ext ⟨b, i⟩; fin_cases b
        · fin_cases i <;> simp [a₄, σ₄, symPermMatrix_mulVec, tetSphTheta_def] <;> ring
        · fin_cases i <;> simp [a₄, σ₄, symPermMatrix_mulVec, tetSphPhi_def])
  let g₀ := sphericalGrad tetrahedronSurface vTet2 tetSphTheta tetSphPhi
  let H₀ := sphericalHessian tetrahedronSurface vTet2 tetSphTheta tetSphPhi
  have hg_alt : g₀ = g₀ (1, 0) • tetAltVec :=
    eq_smul_tetAltVec_of_fixed g₀ hs1.1 hs2.1 hs3.1 hs4.1
  have hD (σ : Equiv.Perm (Fin 4)) (s₀ s₁ : ℝ)
      (h : ∀ i, s₁ * ![1, -1, -1, 1] (σ i) = ![1, -1, -1, 1] i) :
      symPermMatrix σ s₀ s₁ *ᵥ tetAltVec = tetAltVec := by
    ext ⟨b, i⟩; fin_cases b
    · simp [symPermMatrix_mulVec]
    · simpa [symPermMatrix_mulVec] using h i
  have hw_alt : H₀ *ᵥ tetAltVec = (H₀ *ᵥ tetAltVec) (1, 0) • tetAltVec :=
    eq_smul_tetAltVec_of_fixed (H₀ *ᵥ tetAltVec)
      (by simpa [hD σ₁ (-1) (-1) (fun i ↦ by fin_cases i <;> simp [σ₁])] using hs1.2 tetAltVec)
      (by simpa [hD σ₂ (-1) (-1) (fun i ↦ by fin_cases i <;> simp [σ₂])] using hs2.2 tetAltVec)
      (by simpa [hD σ₃ 1 1 (fun i ↦ by fin_cases i <;> simp [σ₃])] using hs3.2 tetAltVec)
      (by simpa [hD σ₄ (-1) 1 (fun i ↦ by fin_cases i <;> simp [σ₄])] using hs4.2 tetAltVec)
  let ω₀ := sphAnglesPack tetSphTheta tetSphPhi
  let γ : ℝ → Fin 2 × Fin 4 → ℝ := fun t ↦ ω₀ + t • tetAltVec
  let G : (Fin 2 × Fin 4 → ℝ) → (Fin 2 × Fin 4 → ℝ) :=
    fun ω ↦ sphericalGrad tetrahedronSurface vTet2 (sphThetaOf ω) (sphPhiOf ω)
  have hγ_deriv : ∀ t, HasDerivAt γ tetAltVec t := fun t ↦
    (((hasDerivAt_id t).smul_const tetAltVec).const_add ω₀).congr_deriv (one_smul ℝ tetAltVec)
  have hdot_G : ∀ t ∈ Metric.ball (0 : ℝ) (Real.pi / 6), G (γ t) ⬝ᵥ tetAltVec =
      8 * Real.cos (tetAlpha0 + t) * Real.sin (tetAlpha0 + t) +
        8 * Real.cos (tetAlpha0 + t) * (1 - 3 * Real.cos (tetAlpha0 + t) ^ 2) /
          Real.sqrt (1 + 3 * Real.cos (tetAlpha0 + t) ^ 2) := fun t ht ↦ by
    have hE_fd := hasFDerivAt_sphericalConformalEnergy tetrahedronSurface vTet2
      (tetCurve_nonDegenerate_and_energy ht).1
    rw [sphAnglesPack_sphThetaOf_sphPhiOf] at hE_fd
    have hE_d : HasDerivAt (fun x ↦ sphericalConformalEnergy tetrahedronSurface vTet2
        (sphThetaOf (γ x)) (sphPhiOf (γ x))) (G (γ t) ⬝ᵥ tetAltVec) t := by
      simpa [Function.comp_def, sphericalGradCLM_apply, G] using
        hE_fd.comp_hasDerivAt t (hγ_deriv t)
    have hev : (fun x ↦ sphericalConformalEnergy tetrahedronSurface vTet2 (sphThetaOf (γ x))
          (sphPhiOf (γ x))) =ᶠ[𝓝 t] (fun x ↦ 20 / 3 - 4 * Real.cos (tetAlpha0 + x) ^ 2 -
          4 * Real.sin (tetAlpha0 + x) * Real.sqrt (1 + 3 * Real.cos (tetAlpha0 + x) ^ 2)) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) fun x hx ↦
        (tetCurve_nonDegenerate_and_energy hx).2
    exact (hE_d.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_tetCurve_model t)
  have hγ0 : γ 0 = ω₀ := by simp [γ]
  have hdot_alt (w : Fin 2 × Fin 4 → ℝ) (hw : w = w (1, 0) • tetAltVec) :
      w ⬝ᵥ tetAltVec = 4 * w (1, 0) := by
    conv_lhs => rw [hw]
    rw [smul_dotProduct, smul_eq_mul, tetAltVec_dot_self, mul_comm]
  have hg_val : g₀ (1, 0) = (2 * Real.sqrt 2) / 3 := by
    have h0 := hdot_G 0 (Metric.mem_ball_self (by positivity))
    have hG0 : G (γ 0) = g₀ := by
      rw [hγ0]; simp only [G, ω₀, sphThetaOf_sphAnglesPack, sphPhiOf_sphAnglesPack]; rfl
    rw [hG0, add_zero, cos_tetAlpha0, sin_tetAlpha0] at h0
    have h13 : 1 - 3 * (1 / Real.sqrt 3) ^ 2 = 0 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h36 : Real.sqrt 3 * Real.sqrt 6 = 3 * Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by norm_num), show (3 * 6 : ℝ) = 3 ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hg_dot : g₀ ⬝ᵥ tetAltVec = 8 * Real.sqrt 2 / 3 := by
      rw [h0, h13, mul_zero, zero_div, add_zero,
        show 8 * (1 / Real.sqrt 3) * (2 / Real.sqrt 6) = 16 / (Real.sqrt 3 * Real.sqrt 6) by ring,
        div_eq_div_iff (by positivity) (by norm_num), h36]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [hdot_alt g₀ hg_alt]
  have hf0 : IsNonDegenerateEmbedding tetrahedronSurface (sphCoordMap tetSphTheta tetSphPhi) :=
    sphCoordMap_tetSph ▸ isNonDegenerateEmbedding_regularSphericalTetrahedron
  have hG_d : HasDerivAt (fun x ↦ G (γ x)) (H₀ *ᵥ tetAltVec) 0 := by
    have hH_fd : HasFDerivAt G
        (sphericalHessianCLM tetrahedronSurface vTet2 tetSphTheta tetSphPhi) (γ 0) :=
      hγ0.symm ▸ hasFDerivAt_sphericalGrad tetrahedronSurface vTet2 hf0
    simpa [Function.comp_def, sphericalHessianCLM_apply, H₀] using
      hH_fd.comp_hasDerivAt 0 (hγ_deriv 0)
  have hdot_d : HasDerivAt (fun x ↦ G (γ x) ⬝ᵥ tetAltVec) ((H₀ *ᵥ tetAltVec) ⬝ᵥ tetAltVec) 0 := by
    simpa [dotProduct] using HasDerivAt.fun_sum fun p _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 × Fin 4 ↦ ℝ)
        p).hasFDerivAt.comp_hasDerivAt 0 hG_d).mul_const (tetAltVec p)
  have hH_val : (H₀ *ᵥ tetAltVec) (1, 0) = (4 * Real.sqrt 3 - 2) / 3 := by
    have hev : (fun x ↦ G (γ x) ⬝ᵥ tetAltVec) =ᶠ[𝓝 0]
        (fun x ↦ 8 * Real.cos (tetAlpha0 + x) * Real.sin (tetAlpha0 + x) +
          8 * Real.cos (tetAlpha0 + x) * (1 - 3 * Real.cos (tetAlpha0 + x) ^ 2) /
            Real.sqrt (1 + 3 * Real.cos (tetAlpha0 + x) ^ 2)) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by positivity)) hdot_G
    have hH_dot : (H₀ *ᵥ tetAltVec) ⬝ᵥ tetAltVec = 4 * ((4 * Real.sqrt 3 - 2) / 3) :=
      (hdot_d.congr_of_eventuallyEq hev.symm).unique hasDerivAt_tetCurve_modelDeriv_zero
    linarith [hdot_alt (H₀ *ᵥ tetAltVec) hw_alt]
  exact ⟨hg_alt.trans (by rw [hg_val]), hw_alt.trans (by rw [hH_val])⟩

/-- Non-degenerate anisotropic tetrahedron witness showing that omitting $\frac{1}{2}$ in
`\eqref{opt:subtr2D}` rejects the positive-curvature Newton step `s` (and its pinned reduction
`sHat`), whereas `Optimization.trQuadModel` uniquely selects it. -/
theorem exists_vTet2_newton_step_rejected_unhalvedTrModel :
    let θ := tetSphTheta
    let φ := tetSphPhi
    let g := sphericalGrad tetrahedronSurface vTet2 θ φ
    let H := sphericalHessian tetrahedronSurface vTet2 θ φ
    let c := (2 * Real.sqrt 2) / 3
    let μ := (4 * Real.sqrt 3 - 2) / 3
    let s := (-c / μ) • tetAltVec
    let Δ := ‖WithLp.toLp 2 s‖
    let gHat := pinnedGrad tetrahedronSurface vTet2 θ φ 0
    let HHat := pinnedHessian tetrahedronSurface vTet2 θ φ 0
    let sHat := restrictPinned 0 s
    IsNonDegenerateEmbedding tetrahedronSurface vTet2 ∧
      IsNonDegenerateEmbedding tetrahedronSurface (sphCoordMap θ φ) ∧
      0 < μ ∧ 0 < Δ ∧
      H *ᵥ s = -g ∧
      HHat *ᵥ sHat = -gHat ∧
      0 < s ⬝ᵥ (H *ᵥ s) ∧
      0 < sHat ⬝ᵥ (HHat *ᵥ sHat) ∧
      IsMinOn (Optimization.trQuadModel H g) (subspaceTrFeasible s g Δ) s ∧
      (∀ d ∈ subspaceTrFeasible s g Δ,
        IsMinOn (Optimization.trQuadModel H g) (subspaceTrFeasible s g Δ) d → d = s) ∧
      IsMinOn (Optimization.trQuadModel HHat gHat) (subspaceTrFeasible sHat gHat Δ) sHat ∧
      (∀ d ∈ subspaceTrFeasible sHat gHat Δ,
        IsMinOn (Optimization.trQuadModel HHat gHat) (subspaceTrFeasible sHat gHat Δ) d →
          d = sHat) ∧
      ¬ IsMinOn (unhalvedTrModel H g) (subspaceTrFeasible s g Δ) s ∧
      ¬ IsMinOn (unhalvedTrModel HHat gHat) (subspaceTrFeasible sHat gHat Δ) sHat := by
  intro θ φ g H c μ s Δ gHat HHat sHat
  obtain ⟨hg, hH⟩ := vTet2_grad_hess_values
  change g = c • tetAltVec at hg
  change H *ᵥ tetAltVec = μ • tetAltVec at hH
  have hf : IsNonDegenerateEmbedding tetrahedronSurface (sphCoordMap θ φ) :=
    sphCoordMap_tetSph ▸ isNonDegenerateEmbedding_regularSphericalTetrahedron
  have hc_pos : 0 < c := by positivity
  have hsqrt3_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hμ_pos : 0 < μ := by dsimp [μ]; linarith
  have hs_ne : s ≠ 0 := fun hs0 ↦ by
    have h0 := congrFun hs0 (1, 0)
    simp only [s, Pi.smul_apply, tetAltVec_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
      Matrix.cons_val_zero, smul_eq_mul, mul_one, Pi.zero_apply] at h0
    exact (div_ne_zero (neg_ne_zero.mpr hc_pos.ne') hμ_pos.ne') h0
  have hΔ_pos : 0 < Δ := norm_pos_iff.mpr fun h ↦ hs_ne (congrArg WithLp.ofLp h)
  have hNewton : H *ᵥ s = -g := by
    dsimp [s]; rw [mulVec_smul, hH, smul_smul, div_mul_cancel₀ _ hμ_pos.ne', neg_smul, ← hg]
  have hext_s : extendPinned 0 sHat = s :=
    extendPinned_restrictPinned_of_apply_eq_zero (by simp [s])
  have hNewtonHat : HHat *ᵥ sHat = -gHat :=
    (pinnedHessian_mulVec_eq_neg_pinnedGrad_iff tetrahedronSurface vTet2 hf 0 sHat).mpr
      (hext_s ▸ hNewton)
  let eAlt := restrictPinned 0 tetAltVec
  have hext_alt : extendPinned 0 eAlt = tetAltVec :=
    extendPinned_restrictPinned_of_apply_eq_zero (by simp)
  have heAlt_sq : eAlt ⬝ᵥ eAlt = 4 := by
    have hsq : ‖WithLp.toLp 2 eAlt‖ ^ 2 = ‖WithLp.toLp 2 tetAltVec‖ ^ 2 := by
      rw [← norm_toLp_extendPinned 0 eAlt, hext_alt]
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] at hsq
    simpa only [dotProduct, ← sq] using
      hsq.trans (by simpa only [dotProduct, ← sq] using tetAltVec_dot_self)
  have hsHat_eq : sHat = (-c / μ) • eAlt := by
    ext p; dsimp only [sHat, s, eAlt]
    rw [restrictPinned_apply, Pi.smul_apply, Pi.smul_apply, restrictPinned_apply]
  have hgHat_eq : gHat = c • eAlt := by
    ext p; dsimp only [gHat, eAlt]
    rw [pinnedGrad_def, restrictPinned_apply, Pi.smul_apply, restrictPinned_apply]
    exact congrFun hg p.1
  have hpos_dir {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (v : ι → ℝ)
      (hv : M *ᵥ v = μ • v) (hv2 : v ⬝ᵥ v = 4) (a b : ι → ℝ)
      (ha : a ∈ Submodule.span ℝ ({v} : Set (ι → ℝ)))
      (hb : b ∈ Submodule.span ℝ ({v} : Set (ι → ℝ))) :
      ∀ w ∈ Submodule.span ℝ ({a, b} : Set (ι → ℝ)), w ≠ 0 → 0 < w ⬝ᵥ (M *ᵥ w) := by
    intro w hw hwne
    have hle : Submodule.span ℝ ({a, b} : Set (ι → ℝ)) ≤ Submodule.span ℝ ({v} : Set (ι → ℝ)) :=
      Submodule.span_le.mpr (by rintro z (rfl | rfl) <;> assumption)
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp (hle hw)
    have ht2 : 0 < t * t := mul_self_pos.mpr fun h ↦ hwne (by simp [h])
    rw [mulVec_smul, hv, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hv2]; nlinarith [hμ_pos]
  have hPos := hpos_dir H tetAltVec hH tetAltVec_dot_self s g
    (Submodule.smul_mem _ (-c / μ) (Submodule.subset_span rfl))
    (by rw [hg]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl))
  have hsHat_norm : ‖WithLp.toLp 2 sHat‖ ≤ Δ := by rw [← norm_toLp_extendPinned 0 sHat, hext_s]
  have hsHat_ne : sHat ≠ 0 := fun h ↦ by
    have hn := norm_toLp_extendPinned 0 sHat
    rw [hext_s, h] at hn
    have h0 : ‖WithLp.toLp 2 (0 : PinnedSphCoord (Fin 4) 0 → ℝ)‖ = 0 := norm_zero
    linarith [hΔ_pos]
  have hHe : HHat *ᵥ eAlt = μ • eAlt := by
    dsimp only [HHat]
    rw [pinnedHessian_def, ← restrictPinned_mulVec_extendPinned H 0 eAlt, hext_alt, hH]
    ext p; dsimp only [eAlt]
    rw [restrictPinned_apply, Pi.smul_apply, Pi.smul_apply, restrictPinned_apply]
  have hPosHat := hpos_dir HHat eAlt hHe heAlt_sq sHat gHat
    (by rw [hsHat_eq]; exact Submodule.smul_mem _ (-c / μ) (Submodule.subset_span rfl))
    (by rw [hgHat_eq]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl))
  have hcurv : 0 < s ⬝ᵥ (H *ᵥ s) := hPos s (Submodule.subset_span (by simp)) hs_ne
  have hcurvHat : 0 < sHat ⬝ᵥ (HHat *ᵥ sHat) :=
    hPosHat sHat (Submodule.subset_span (by simp)) hsHat_ne
  have htr := isMinOn_newton_step_subspaceTrFeasible (sphericalHessian_isSymm _ _ hf)
    hNewton le_rfl hPos
  have htrHat := isMinOn_newton_step_subspaceTrFeasible (pinnedHessian_isSymm _ _ hf 0)
    hNewtonHat hsHat_norm hPosHat
  have hunh := not_isMinOn_newton_step_unhalvedTrModel hNewton hcurv le_rfl
  have hunhHat := not_isMinOn_newton_step_unhalvedTrModel hNewtonHat hcurvHat hsHat_norm
  exact ⟨isNonDegenerateEmbedding_vTet2, hf, hμ_pos, hΔ_pos, hNewton, hNewtonHat, hcurv, hcurvHat,
    htr.2.2.1, htr.2.2.2, htrHat.2.2.1, htrHat.2.2.2, hunh.2.2.2.2, hunhHat.2.2.2.2⟩

end SubproblemTetrahedronWitness

end Papers.arxiv_2311_18474

