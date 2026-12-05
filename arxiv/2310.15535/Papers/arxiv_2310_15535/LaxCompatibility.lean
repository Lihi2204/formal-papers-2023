module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Pan-Collantes, "Integrable
   (3+1)-dimensional generalization for dispersionless Davey--Stewartson system",
   arXiv:2310.15535 (v1), https://arxiv.org/abs/2310.15535, DOI:
   https://doi.org/10.1007/s12346-024-01009-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15535.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Contact Lax Compatibility, Evolutionary Determinant, and Theorem 1 (Lax Pair)

Formalizes Section 2 (Proposition 1, eq. (5), Remark 1 reduction), Section 3 (dispersionless
matrix form eq. (11), evolutionary matrix and determinant eq. (12), Theorem 1 Lax-pair equivalence
eq. (13), Remark 2 Sergyeyev Example 1 eq. (14)), and Section 4 first half (eq. (15), Remark 3
inadmissibility in eqs. (6)--(7), strictly $(3+1)$D witness), under standard Lean axioms.

## Main theorems
* `proposition_one_zero_curvature`, `eq_five_ext_zero_curvature`,
  `remark_one_hamiltonian_reduction`
* `isNuevo4DSolutionOn_iff_dispersionless`, `nuevo4DMatrix2_submatrix_swap_eq_evolMatrix`,
  `nuevo4DEvolMatrix_det`, `isUnit_nuevo4DEvolMatrix`
* `nuevo4DLaxL_eq_contactLaxL`, `nuevo4DLaxM_eq_contactLaxM`, `nuevo4D_zeroCurvature_laurent`,
  `isNuevo4DSolutionOn_iff_zeroCurvature`, `theorem_one_contact_lax_pair`, `theorem_one_lax_pair`
* `remark_two_sergyeyev_example1`, `remark_three_not_admissible_poly`,
  `remark_three_not_admissible_rat_f`, `remark_three_not_admissible_rat`,
  `exists_strictly_3d1_nuevo4D_solution`

## Source correspondence
- `arXiv:2310.15535v1`, Section 2, Prop. 1, eq. (5), Remark 1: `proposition_one_zero_curvature`,
  `eq_five_ext_zero_curvature`, `remark_one_hamiltonian_reduction`.
- `arXiv:2310.15535v1`, Section 3, eqs. (11)--(12): `isNuevo4DSolutionOn_iff_dispersionless`,
  `nuevo4DMatrix2_submatrix_swap_eq_evolMatrix`, `nuevo4DEvolMatrix_det`,
  `isUnit_nuevo4DEvolMatrix`.
- `arXiv:2310.15535v1`, Section 3, Theorem 1 & Section 4, eqs. (13), (15):
  `nuevo4DLaxL_eq_contactLaxL`, `nuevo4DLaxM_eq_contactLaxM`, `nuevo4D_zeroCurvature_laurent`,
  `isNuevo4DSolutionOn_iff_zeroCurvature`, `theorem_one_contact_lax_pair`, `theorem_one_lax_pair`.
- `arXiv:2310.15535v1`, Section 3, Remark 2 (eq. (14)) & Section 4, Remark 3 (eqs. (6)--(7)):
  `remark_two_sergyeyev_example1`, `remark_three_not_admissible_poly`,
  `remark_three_not_admissible_rat_f`, `remark_three_not_admissible_rat`.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2310_15535

open PaperLib

local notation "cS" => TauCeti.CoordinateSpace
local notation "cD" => TauCeti.coordinateDeriv

private def coordCLM (d : ℕ) (j : Fin d) : cS d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j).comp
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).toContinuousLinearMap

private lemma diffAt_of_c2 {d : ℕ} {Ω : Set (cS d)} (hΩ : IsOpen Ω) {f : cS d → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω) {q : cS d} (hq : q ∈ Ω) : DifferentiableAt ℝ f q :=
  (hf.contDiffAt (hΩ.mem_nhds hq)).differentiableAt two_ne_zero

private lemma diffAt_div_real {f g : cS 5 → ℝ} {ξ : cS 5} (hf : DifferentiableAt ℝ f ξ)
    (hg : DifferentiableAt ℝ g ξ) (hg0 : g ξ ≠ 0) :
    DifferentiableAt ℝ (fun r ↦ f r / g r) ξ := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hg0)

private lemma diffAt_st {f : cS 4 → ℝ} {Ω₄ : Set (cS 4)} (hΩ₄ : IsOpen Ω₄)
    (hf : ContDiffOn ℝ 2 f Ω₄) {ξ : cS 5} (hξ : ContactLaxPair.spacetimeProj ξ ∈ Ω₄) :
    DifferentiableAt ℝ (fun z ↦ f (ContactLaxPair.spacetimeProj z)) ξ :=
  (diffAt_of_c2 hΩ₄ hf hξ).comp ξ ContactLaxPair.spacetimeProj.differentiableAt

private lemma spacetimeProj_single_castSucc (μ : Fin 4) :
    ContactLaxPair.spacetimeProj (EuclideanSpace.single μ.castSucc (1 : ℝ)) =
      EuclideanSpace.single μ 1 := by
  ext i; simp [ContactLaxPair.spacetimeProj_apply, Fin.castSucc_inj]

private lemma spacetimeProj_single_four :
    ContactLaxPair.spacetimeProj (EuclideanSpace.single (4 : Fin 5) (1 : ℝ)) = 0 := by
  ext i; fin_cases i <;> simp [ContactLaxPair.spacetimeProj_apply]

private lemma cd_spacetime_comp {f : cS 4 → ℝ} {ξ : cS 5} (μ : Fin 4)
    (hf : DifferentiableAt ℝ f (ContactLaxPair.spacetimeProj ξ)) :
    cD [μ.castSucc] (fun r ↦ f (ContactLaxPair.spacetimeProj r)) ξ =
      cD [μ] f (ContactLaxPair.spacetimeProj ξ) :=
  ContactLaxPair.coordinateDeriv_singleton_comp_clm_of_map_single_eq_single
    ContactLaxPair.spacetimeProj μ.castSucc μ (spacetimeProj_single_castSucc μ) hf

private lemma cd_four_spacetime_comp (f : cS 4 → ℝ) (ξ : cS 5) :
    cD [4] (fun r ↦ f (ContactLaxPair.spacetimeProj r)) ξ = 0 :=
  ContactLaxPair.coordinateDeriv_singleton_comp_clm_of_map_single_eq_zero
    ContactLaxPair.spacetimeProj f ξ 4 spacetimeProj_single_four

/-! ### Section 2: Proposition 1, eq. (5), and Remark 1 helper -/

/-- Proposition 1 (`arXiv:2310.15535v1`, Section 2): compatibility of a $C^2$ contact Lax pair
on an open domain $\Omega \subseteq \mathbb{R}^5$ is equivalent to vanishing of the contact
zero-curvature functional. -/
theorem proposition_one_zero_curvature {f g : cS 5 → ℝ} {Ω : Set (cS 5)} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 2 f Ω) (hg : ContDiffOn ℝ 2 g Ω) :
    ContactLaxPair.IsCompatibleContactLaxPairOn f g Ω ↔
      ∀ ξ ∈ Ω, ContactLaxPair.contactZeroCurvature f g ξ = 0 :=
  ContactLaxPair.isCompatibleContactLaxPairOn_iff hΩ hf hg

/-- Equation (5) (`arXiv:2310.15535v1`, Section 2): chain-rule expansion of the contact
zero-curvature functional for functions $F, G : \mathbb{R} \times \mathbb{R}^N \to \mathbb{R}$
evaluated along $(p, u(x, y, z, t))$. -/
theorem eq_five_ext_zero_curvature {N : ℕ} {F G : ℝ × cS N → ℝ} {u : cS 4 → cS N} {ξ : cS 5}
    (hF : DifferentiableAt ℝ F (ξ 4, u (ContactLaxPair.spacetimeProj ξ)))
    (hG : DifferentiableAt ℝ G (ξ 4, u (ContactLaxPair.spacetimeProj ξ)))
    (hu : DifferentiableAt ℝ u (ContactLaxPair.spacetimeProj ξ)) :
    ContactLaxPair.contactZeroCurvature
        (fun r ↦ F (r 4, u (ContactLaxPair.spacetimeProj r)))
        (fun r ↦ G (r 4, u (ContactLaxPair.spacetimeProj r))) ξ =
      ∑ i : Fin N,
        (cD [i] (fun w ↦ F (ξ 4, w)) (u (ContactLaxPair.spacetimeProj ξ)) *
            cD [3] (fun s ↦ u s i) (ContactLaxPair.spacetimeProj ξ) -
          cD [i] (fun w ↦ G (ξ 4, w)) (u (ContactLaxPair.spacetimeProj ξ)) *
            cD [1] (fun s ↦ u s i) (ContactLaxPair.spacetimeProj ξ) +
          (deriv (fun p ↦ F (p, u (ContactLaxPair.spacetimeProj ξ))) (ξ 4) *
              cD [i] (fun w ↦ G (ξ 4, w)) (u (ContactLaxPair.spacetimeProj ξ)) -
            deriv (fun p ↦ G (p, u (ContactLaxPair.spacetimeProj ξ))) (ξ 4) *
              cD [i] (fun w ↦ F (ξ 4, w)) (u (ContactLaxPair.spacetimeProj ξ))) *
            cD [0] (fun s ↦ u s i) (ContactLaxPair.spacetimeProj ξ) +
          ((F (ξ 4, u (ContactLaxPair.spacetimeProj ξ)) -
              ξ 4 * deriv (fun p ↦ F (p, u (ContactLaxPair.spacetimeProj ξ))) (ξ 4)) *
              cD [i] (fun w ↦ G (ξ 4, w)) (u (ContactLaxPair.spacetimeProj ξ)) -
            (G (ξ 4, u (ContactLaxPair.spacetimeProj ξ)) -
              ξ 4 * deriv (fun p ↦ G (p, u (ContactLaxPair.spacetimeProj ξ))) (ξ 4)) *
              cD [i] (fun w ↦ F (ξ 4, w)) (u (ContactLaxPair.spacetimeProj ξ))) *
            cD [2] (fun s ↦ u s i) (ContactLaxPair.spacetimeProj ξ)) :=
  ContactLaxPair.contactZeroCurvature_comp_state hF hG hu

/-- Remark 1 (`arXiv:2310.15535v1`, Section 2): a $z$-independent contact Lax pair induces a
compatible $(2+1)$D Hamiltonian Lax pair with zero symplectic curvature. -/
theorem remark_one_hamiltonian_reduction {f₀ g₀ : cS 4 → ℝ} {Ω₄ : Set (cS 4)} (hΩ₄ : IsOpen Ω₄)
    (hf₀ : ContDiffOn ℝ 2 f₀ Ω₄) (hg₀ : ContDiffOn ℝ 2 g₀ Ω₄)
    (hcompat : ContactLaxPair.IsCompatibleContactLaxPairOn
      (f₀ ∘ ContactLaxPair.dropZSpectralProj) (g₀ ∘ ContactLaxPair.dropZSpectralProj)
      (ContactLaxPair.dropZSpectralProj ⁻¹' Ω₄)) :
    (∀ q ∈ Ω₄, ContactLaxPair.hamiltonianZeroCurvature f₀ g₀ q = 0) ∧
      ContactLaxPair.IsCompatibleHamiltonianLaxPairOn f₀ g₀ Ω₄ :=
  ContactLaxPair.isCompatibleHamiltonianLaxPairOn_of_contact_pullback hΩ₄ hf₀ hg₀ hcompat

/-! ### Section 3: Dispersionless Matrix Form and Evolutionary Determinant (eqs. (11)--(12)) -/

private lemma mulVec_nuevo4D_0 (c : ℝ) (y : cS 6) (w : Fin 6 → ℝ) (i : Fin 6) :
    (nuevo4DMatrices c 0 y).mulVec w i = match i with
      | 0 => y 2 * w 0 + 2 * y 3 * w 1 + y 1 * w 3
      | 1 => y 2 * w 1 + y 1 * w 2
      | 2 => -2 * y 3 * w 0 | 3 => 0
      | 4 => 2 * c * y 1 * w 0 + (y 4 / y 1) * w 1 - w 4
      | 5 => (y 4 / y 1) * w 0 - w 5 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  fin_cases i <;> simp [nuevo4DMatrices_apply] <;> ring

private lemma mulVec_nuevo4D_1 (c : ℝ) (y : cS 6) (w : Fin 6 → ℝ) (i : Fin 6) :
    (nuevo4DMatrices c 1 y).mulVec w i = match i with
      | 0 => w 5 | 1 => w 4 | 2 => -w 2 | 3 => -w 3 | 4 => 0 | 5 => -2 * c * w 1 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  fin_cases i <;> simp [nuevo4DMatrices_apply]

private lemma mulVec_nuevo4D_2 (c : ℝ) (y : cS 6) (w : Fin 6 → ℝ) (i : Fin 6) :
    (nuevo4DMatrices c 2 y).mulVec w i = match i with
      | 0 => y 5 * w 0 - 2 * y 1 * w 2 - y 0 * w 5
      | 1 => 2 * y 4 * w 0 + y 5 * w 1 - y 0 * w 4 - 2 * y 1 * w 5
      | 2 => y 3 * w 1 + y 0 * w 2 + 2 * y 1 * w 3
      | 3 => y 3 * w 0 + y 0 * w 3 | 4 => c * y 1 * w 1
      | 5 => -3 * c * y 1 * w 0 + ((2 * c * y 0 * y 1 - 2 * y 4) / y 1) * w 1 + 2 * w 4 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  fin_cases i <;> simp [nuevo4DMatrices_apply] <;> ring

private lemma mulVec_nuevo4D_3 (c : ℝ) (y : cS 6) (w : Fin 6 → ℝ) (i : Fin 6) :
    (nuevo4DMatrices c 3 y).mulVec w i = match i with
      | 0 => -w 0 | 1 => -w 1 | _ => 0 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  fin_cases i <;> simp [nuevo4DMatrices_apply]

/-- Equivalence between `IsNuevo4DSolutionOn` and the first-order dispersionless matrix form
$\sum_\mu A_\mu(\mathbf{u}) \partial_\mu \mathbf{u} = 0$ of eq. (11). -/
theorem isNuevo4DSolutionOn_iff_dispersionless {c : ℝ} {u v w r q s : cS 4 → ℝ}
    {Ω₄ : Set (cS 4)} (hu : ContDiffOn ℝ 2 u Ω₄) (hv : ContDiffOn ℝ 2 v Ω₄)
    (hw : ContDiffOn ℝ 2 w Ω₄) (hr : ContDiffOn ℝ 2 r Ω₄) (hq : ContDiffOn ℝ 2 q Ω₄)
    (hs : ContDiffOn ℝ 2 s Ω₄) (hv0 : ∀ ξ ∈ Ω₄, v ξ ≠ 0) :
    IsNuevo4DSolutionOn c u v w r q s Ω₄ ↔
      IsDispersionlessSystem4D 6 6 (nuevo4DMatrices c) (nuevo4DState u v w r q s) Ω₄ := by
  rw [isNuevo4DSolutionOn_iff, isDispersionlessSystem4D_iff,
    ContactLaxPair.isDispersionlessSolutionOn_iff]
  have hres (ξ : cS 4) (i : Fin 6) :
      ContactLaxPair.dispersionlessResidual (nuevo4DMatrices c) (nuevo4DState u v w r q s) ξ i =
        match i with
        | 0 => 2 * r ξ * cD [0] v ξ + v ξ * cD [0] r ξ + s ξ * cD [2] u ξ -
            u ξ * cD [2] s ξ + w ξ * cD [0] u ξ - 2 * v ξ * cD [2] w ξ + cD [1] s ξ - cD [3] u ξ
        | 1 => 2 * q ξ * cD [2] u ξ - u ξ * cD [2] q ξ + s ξ * cD [2] v ξ -
            2 * v ξ * cD [2] s ξ + v ξ * cD [0] w ξ + w ξ * cD [0] v ξ + cD [1] q ξ - cD [3] v ξ
        | 2 => -2 * r ξ * cD [0] u ξ + r ξ * cD [2] v ξ + 2 * v ξ * cD [2] r ξ +
            u ξ * cD [2] w ξ - cD [1] w ξ
        | 3 => r ξ * cD [2] u ξ + u ξ * cD [2] r ξ - cD [1] r ξ
        | 4 => 2 * c * v ξ * cD [0] u ξ + c * v ξ * cD [2] v ξ + (q ξ / v ξ) * cD [0] v ξ -
            cD [0] q ξ
        | 5 => (q ξ / v ξ) * cD [0] u ξ - 3 * c * v ξ * cD [2] u ξ - 2 * c * cD [1] v ξ +
            ((2 * c * u ξ * v ξ - 2 * q ξ) / v ξ) * cD [2] v ξ + 2 * cD [2] q ξ - cD [0] s ξ := by
    rw [ContactLaxPair.dispersionlessResidual_apply, Finset.sum_apply, Fin.sum_univ_four,
      mulVec_nuevo4D_0, mulVec_nuevo4D_1, mulVec_nuevo4D_2, mulVec_nuevo4D_3]
    simp only [nuevo4DState_apply_zero, nuevo4DState_apply_one, nuevo4DState_apply_two,
      nuevo4DState_apply_three, nuevo4DState_apply_four, nuevo4DState_apply_five]
    fin_cases i <;> simp <;> ring
  constructor
  · rintro ⟨_, _, _, _, _, _, _, hpde⟩
    refine ⟨by norm_num, by norm_num, fun ξ hξ ↦ ?_⟩
    rcases hpde ξ hξ with ⟨e1, e2, e3, e4, e5, e6⟩
    ext i; rw [Pi.zero_apply, hres ξ i]; fin_cases i <;> simp <;> linarith
  · rintro ⟨_, _, hdisp⟩
    refine ⟨hu, hv, hw, hr, hq, hs, hv0, fun ξ hξ ↦ ?_⟩
    have hzero := fun i : Fin 6 ↦ congrFun (hdisp ξ hξ) i
    simp only [Pi.zero_apply, hres ξ] at hzero
    have h0 := hzero 0; have h1 := hzero 1; have h2 := hzero 2
    have h3 := hzero 3; have h4 := hzero 4; have h5 := hzero 5
    dsimp at h0 h1 h2 h3 h4 h5
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Swapping columns `3` ($r_z$) and `4` ($q_z$) of `nuevo4DMatrices c 2` yields
`nuevo4DEvolMatrix`. -/
theorem nuevo4DMatrix2_submatrix_swap_eq_evolMatrix (c u v w r q s : ℝ) :
    (nuevo4DMatrices c 2 (WithLp.toLp 2 ![u, v, w, r, q, s])).submatrix id
        (Equiv.swap (3 : Fin 6) 4) =
      nuevo4DEvolMatrix c u v q r s := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, Equiv.swap_apply_def, nuevo4DMatrices_apply,
      nuevo4DEvolMatrix_apply]

/-- Equation (12) (`arXiv:2310.15535v1`, Section 3): determinant of the $z$-evolutionary matrix
via Laplace expansion along rows `4`, `3`, `5`/`2`. -/
theorem nuevo4DEvolMatrix_det (c u v q r s : ℝ) :
    (nuevo4DEvolMatrix c u v q r s).det = nuevo4DEvolDet c u v r q s := by
  have hs4 (k : Fin 5) : (4 : Fin 6).succAbove k = ![0, 1, 2, 3, 5] k := by fin_cases k <;> decide
  have hs1 (k : Fin 5) : (1 : Fin 6).succAbove k = ![0, 2, 3, 4, 5] k := by fin_cases k <;> decide
  have hs3' (k : Fin 4) : (3 : Fin 5).succAbove k = ![0, 1, 2, 4] k := by fin_cases k <;> decide
  have hs3'' (k : Fin 3) : (3 : Fin 4).succAbove k = ![0, 1, 2] k := by fin_cases k <;> decide
  have hs2'' (k : Fin 3) : (2 : Fin 4).succAbove k = ![0, 1, 3] k := by fin_cases k <;> decide
  have hs1'' (k : Fin 3) : (1 : Fin 4).succAbove k = ![0, 2, 3] k := by fin_cases k <;> decide
  let E := nuevo4DEvolMatrix c u v q r s
  have hrow4 : E.det =
      -(c * v) * (E.submatrix (4 : Fin 6).succAbove (1 : Fin 6).succAbove).det := by
    rw [Matrix.det_succ_row E 4, Fin.sum_univ_six]
    have hE4 : ∀ j : Fin 6, E 4 j = if j = 1 then c * v else 0 := fun j ↦ by
      fin_cases j <;> simp [E, nuevo4DEvolMatrix_apply]
    simp only [hE4, Fin.isValue]; norm_num
  let M41 := E.submatrix (4 : Fin 6).succAbove (1 : Fin 6).succAbove
  have hrow3 : M41.det =
      -r * (M41.submatrix (3 : Fin 5).succAbove (0 : Fin 5).succAbove).det +
        u * (M41.submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove).det := by
    rw [Matrix.det_succ_row M41 3, Fin.sum_univ_five]
    have hM3 : ∀ j : Fin 5, M41 3 j = if j = 0 then r else if j = 3 then u else 0 := fun j ↦ by
      fin_cases j <;> simp [M41, E, Matrix.submatrix_apply, hs4, hs1, nuevo4DEvolMatrix_apply]
    simp only [hM3, Fin.isValue]; norm_num
  let M_r := M41.submatrix (3 : Fin 5).succAbove (0 : Fin 5).succAbove
  have hMr : M_r.det =
      2 * (M_r.submatrix (3 : Fin 4).succAbove (1 : Fin 4).succAbove).det := by
    rw [Matrix.det_succ_row M_r 3, Fin.sum_univ_four]
    have hMr3 : ∀ j : Fin 4, M_r 3 j = if j = 1 then 2 else 0 := fun j ↦ by
      fin_cases j <;>
        simp [M_r, M41, E, Matrix.submatrix_apply, hs4, hs1, hs3', nuevo4DEvolMatrix_apply]
    simp only [hMr3, Fin.isValue]; norm_num
  let M_u := M41.submatrix (3 : Fin 5).succAbove (3 : Fin 5).succAbove
  have hMu : M_u.det =
      -u * (M_u.submatrix (2 : Fin 4).succAbove (1 : Fin 4).succAbove).det := by
    rw [Matrix.det_succ_row M_u 2, Fin.sum_univ_four]
    have hMu2 : ∀ j : Fin 4, M_u 2 j = if j = 1 then u else 0 := fun j ↦ by
      fin_cases j <;>
        simp [M_u, M41, E, Matrix.submatrix_apply, hs4, hs1, hs3', nuevo4DEvolMatrix_apply]
    simp only [hMu2, Fin.isValue]; norm_num
  have hdet_r : (M_r.submatrix (3 : Fin 4).succAbove (1 : Fin 4).succAbove).det =
      -8 * v ^ 3 := by
    have hmat : M_r.submatrix (3 : Fin 4).succAbove (1 : Fin 4).succAbove =
        Matrix.of ![![-2 * v, 0, -u], ![0, 0, -2 * v], ![u, 2 * v, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M_r, M41, E, Matrix.submatrix_apply, hs4, hs1, hs3', hs3'', hs1'',
          nuevo4DEvolMatrix_apply]
    rw [hmat, Matrix.det_fin_three]; simp; ring
  have hdet_u : (M_u.submatrix (2 : Fin 4).succAbove (1 : Fin 4).succAbove).det =
      4 * s * v - 4 * q * u + 3 * c * v * u ^ 2 := by
    have hmat : M_u.submatrix (2 : Fin 4).succAbove (1 : Fin 4).succAbove =
        Matrix.of ![![s, 0, -u], ![2 * q, -u, -2 * v], ![-3 * c * v, 2, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M_u, M41, E, Matrix.submatrix_apply, hs4, hs1, hs3', hs2'', hs1'',
          nuevo4DEvolMatrix_apply]
    rw [hmat, Matrix.det_fin_three]; simp; ring
  rw [hrow4, hrow3, hMr, hMu, hdet_r, hdet_u, nuevo4DEvolDet_apply]; ring

/-- Nonvanishing of `nuevo4DEvolDet` implies invertibility of the $z$-evolutionary matrix. -/
theorem isUnit_nuevo4DEvolMatrix {c u v q r s : ℝ}
    (hdet : nuevo4DEvolDet c u v r q s ≠ 0) : IsUnit (nuevo4DEvolMatrix c u v q r s) := by
  rw [Matrix.isUnit_iff_isUnit_det, nuevo4DEvolMatrix_det]
  exact hdet.isUnit

/-! ### Section 3 & 4: Theorem 1 Lax-Pair Equivalence (eqs. (13), (15)) -/

private lemma cd_nuevo4DF {u v : cS 4 → ℝ} {Ω₄ : Set (cS 4)} (hΩ₄ : IsOpen Ω₄)
    (hu : ContDiffOn ℝ 2 u Ω₄) (hv : ContDiffOn ℝ 2 v Ω₄) {ξ : cS 5} (hξ : ξ ∈ spectralLift Ω₄) :
    (∀ μ : Fin 4, cD [μ.castSucc] (nuevo4DF u v) ξ =
        cD [μ] u (ContactLaxPair.spacetimeProj ξ) +
          cD [μ] v (ContactLaxPair.spacetimeProj ξ) / ξ 4) ∧
      cD [4] (nuevo4DF u v) ξ = -(v (ContactLaxPair.spacetimeProj ξ) / ξ 4 ^ 2) := by
  rw [mem_spectralLift] at hξ
  have du := diffAt_of_c2 hΩ₄ hu hξ.1; have dv := diffAt_of_c2 hΩ₄ hv hξ.1
  have duL := diffAt_st hΩ₄ hu hξ.1; have dvL := diffAt_st hΩ₄ hv hξ.1
  have dp : DifferentiableAt ℝ (fun r : cS 5 ↦ r 4) ξ := (coordCLM 5 4).differentiableAt
  have hp0 : ξ 4 ≠ 0 := hξ.2; have dvDiv := diffAt_div_real dvL dp hp0
  refine ⟨fun μ ↦ ?_, ?_⟩
  · rw [nuevo4DF_def, ContactLaxPair.coordinateDeriv_singleton_add μ.castSucc duL dvDiv,
      ContactLaxPair.coordinateDeriv_singleton_div μ.castSucc dvL dp hp0,
      cd_spacetime_comp μ du, cd_spacetime_comp μ dv,
      ContactLaxPair.coordinateDeriv_singleton_coord]
    have hne : (4 : Fin 5) ≠ μ.castSucc := Fin.ne_of_gt μ.is_lt
    simp [hne]; field_simp [hp0]
  · rw [nuevo4DF_def, ContactLaxPair.coordinateDeriv_singleton_add 4 duL dvDiv,
      ContactLaxPair.coordinateDeriv_singleton_div 4 dvL dp hp0,
      cd_four_spacetime_comp u ξ, cd_four_spacetime_comp v ξ,
      ContactLaxPair.coordinateDeriv_singleton_coord]
    simp; ring

private lemma cd_nuevo4DG {c : ℝ} {v w r q s : cS 4 → ℝ} {Ω₄ : Set (cS 4)} (hΩ₄ : IsOpen Ω₄)
    (hv : ContDiffOn ℝ 2 v Ω₄) (hw : ContDiffOn ℝ 2 w Ω₄) (hr : ContDiffOn ℝ 2 r Ω₄)
    (hq : ContDiffOn ℝ 2 q Ω₄) (hs : ContDiffOn ℝ 2 s Ω₄) {ξ : cS 5} (hξ : ξ ∈ spectralLift Ω₄) :
    (∀ μ : Fin 4, cD [μ.castSucc] (nuevo4DG c v w r q s) ξ =
        cD [μ] r (ContactLaxPair.spacetimeProj ξ) * ξ 4 ^ 2 +
          cD [μ] w (ContactLaxPair.spacetimeProj ξ) * ξ 4 +
          cD [μ] s (ContactLaxPair.spacetimeProj ξ) +
          cD [μ] q (ContactLaxPair.spacetimeProj ξ) / ξ 4 +
          2 * c * v (ContactLaxPair.spacetimeProj ξ) *
            cD [μ] v (ContactLaxPair.spacetimeProj ξ) / ξ 4 ^ 2) ∧
      cD [4] (nuevo4DG c v w r q s) ξ =
        2 * r (ContactLaxPair.spacetimeProj ξ) * ξ 4 + w (ContactLaxPair.spacetimeProj ξ) -
          q (ContactLaxPair.spacetimeProj ξ) / ξ 4 ^ 2 -
          2 * c * v (ContactLaxPair.spacetimeProj ξ) ^ 2 / ξ 4 ^ 3 := by
  rw [mem_spectralLift] at hξ
  have dv := diffAt_of_c2 hΩ₄ hv hξ.1; have dw := diffAt_of_c2 hΩ₄ hw hξ.1
  have dr := diffAt_of_c2 hΩ₄ hr hξ.1; have dq := diffAt_of_c2 hΩ₄ hq hξ.1
  have ds := diffAt_of_c2 hΩ₄ hs hξ.1
  have dvL := diffAt_st hΩ₄ hv hξ.1; have dwL := diffAt_st hΩ₄ hw hξ.1
  have drL := diffAt_st hΩ₄ hr hξ.1; have dqL := diffAt_st hΩ₄ hq hξ.1
  have dsL := diffAt_st hΩ₄ hs hξ.1
  have dp : DifferentiableAt ℝ (fun z : cS 5 ↦ z 4) ξ := (coordCLM 5 4).differentiableAt
  have hp0 : ξ 4 ≠ 0 := hξ.2; have hp2 : ξ 4 ^ 2 ≠ 0 := pow_ne_zero 2 hp0
  have d1 := drL.fun_mul (dp.fun_pow 2); have d2 := dwL.fun_mul dp
  have d4 := diffAt_div_real dqL dp hp0
  have d5 :=
    diffAt_div_real ((differentiableAt_const c).fun_mul (dvL.fun_pow 2)) (dp.fun_pow 2) hp2
  let st := ContactLaxPair.spacetimeProj ξ
  have hstep (i : Fin 5) : cD [i] (nuevo4DG c v w r q s) ξ =
      (cD [i] (fun z ↦ r (ContactLaxPair.spacetimeProj z)) ξ * ξ 4 ^ 2 +
        r st * (2 * ξ 4 * cD [i] (fun z : cS 5 ↦ z 4) ξ)) +
      (cD [i] (fun z ↦ w (ContactLaxPair.spacetimeProj z)) ξ * ξ 4 +
        w st * cD [i] (fun z : cS 5 ↦ z 4) ξ) +
      cD [i] (fun z ↦ s (ContactLaxPair.spacetimeProj z)) ξ +
      (cD [i] (fun z ↦ q (ContactLaxPair.spacetimeProj z)) ξ * ξ 4 -
        q st * cD [i] (fun z : cS 5 ↦ z 4) ξ) / ξ 4 ^ 2 +
      ((0 * v st ^ 2 + c * (2 * v st *
          cD [i] (fun z ↦ v (ContactLaxPair.spacetimeProj z)) ξ)) * ξ 4 ^ 2 -
        c * v st ^ 2 * (2 * ξ 4 * cD [i] (fun z : cS 5 ↦ z 4) ξ)) / (ξ 4 ^ 2) ^ 2 := by
    rw [nuevo4DG_def,
      ContactLaxPair.coordinateDeriv_singleton_add i (((d1.fun_add d2).fun_add dsL).fun_add d4)
        d5,
      ContactLaxPair.coordinateDeriv_singleton_add i ((d1.fun_add d2).fun_add dsL) d4,
      ContactLaxPair.coordinateDeriv_singleton_add i (d1.fun_add d2) dsL,
      ContactLaxPair.coordinateDeriv_singleton_add i d1 d2,
      ContactLaxPair.coordinateDeriv_singleton_mul i drL (dp.fun_pow 2),
      ContactLaxPair.coordinateDeriv_singleton_pow i dp 2,
      ContactLaxPair.coordinateDeriv_singleton_mul i dwL dp,
      ContactLaxPair.coordinateDeriv_singleton_div i dqL dp hp0,
      ContactLaxPair.coordinateDeriv_singleton_div i
        ((differentiableAt_const c).fun_mul (dvL.fun_pow 2)) (dp.fun_pow 2) hp2,
      ContactLaxPair.coordinateDeriv_singleton_mul i (differentiableAt_const c) (dvL.fun_pow 2),
      ContactLaxPair.coordinateDeriv_singleton_const i c ξ,
      ContactLaxPair.coordinateDeriv_singleton_pow i dvL 2,
      ContactLaxPair.coordinateDeriv_singleton_pow i dp 2]
    dsimp only [st]; norm_num
  refine ⟨fun μ ↦ ?_, ?_⟩
  · rw [hstep μ.castSucc, cd_spacetime_comp μ dr, cd_spacetime_comp μ dw,
      cd_spacetime_comp μ ds, cd_spacetime_comp μ dq, cd_spacetime_comp μ dv,
      ContactLaxPair.coordinateDeriv_singleton_coord]
    have hne : (4 : Fin 5) ≠ μ.castSucc := Fin.ne_of_gt μ.is_lt
    simp [hne]; field_simp [hp0]; ring
  · rw [hstep 4, cd_four_spacetime_comp r ξ, cd_four_spacetime_comp w ξ,
      cd_four_spacetime_comp s ξ, cd_four_spacetime_comp q ξ, cd_four_spacetime_comp v ξ,
      ContactLaxPair.coordinateDeriv_singleton_coord]
    simp; field_simp [hp0]; ring

/-- Identification of the explicit first Lax operator `nuevo4DLaxL` (eq. (13)) with the contact
Lax operator `contactLaxL (nuevo4DF u v)` on `spectralLift Ω₄`. -/
theorem nuevo4DLaxL_eq_contactLaxL {u v : cS 4 → ℝ} {χ : cS 5 → ℝ} {Ω₄ : Set (cS 4)}
    (hΩ₄ : IsOpen Ω₄) (hu : ContDiffOn ℝ 2 u Ω₄) (hv : ContDiffOn ℝ 2 v Ω₄)
    {ξ : cS 5} (hξ : ξ ∈ spectralLift Ω₄) :
    nuevo4DLaxL u v χ ξ = ContactLaxPair.contactLaxL (nuevo4DF u v) χ ξ := by
  have hp0 : ξ 4 ≠ 0 := (mem_spectralLift Ω₄ ξ).mp hξ |>.2
  obtain ⟨hμ, h4⟩ := cd_nuevo4DF hΩ₄ hu hv hξ
  have h0 : cD [0] (nuevo4DF u v) ξ = _ := hμ 0
  have h2 : cD [2] (nuevo4DF u v) ξ = _ := hμ 2
  rw [nuevo4DLaxL_apply, ContactLaxPair.contactLaxL_apply, ContactLaxPair.contactVectorOp_apply,
    nuevo4DF_apply, h0, h2, h4]
  dsimp only; field_simp [hp0]; ring

/-- Identification of the explicit second Lax operator `nuevo4DLaxM` (eq. (13)) with the contact
Lax operator `contactLaxM (nuevo4DG c v w r q s)` on `spectralLift Ω₄`. -/
theorem nuevo4DLaxM_eq_contactLaxM {c : ℝ} {v w r q s : cS 4 → ℝ} {χ : cS 5 → ℝ}
    {Ω₄ : Set (cS 4)} (hΩ₄ : IsOpen Ω₄) (hv : ContDiffOn ℝ 2 v Ω₄)
    (hw : ContDiffOn ℝ 2 w Ω₄) (hr : ContDiffOn ℝ 2 r Ω₄) (hq : ContDiffOn ℝ 2 q Ω₄)
    (hs : ContDiffOn ℝ 2 s Ω₄) {ξ : cS 5} (hξ : ξ ∈ spectralLift Ω₄) :
    nuevo4DLaxM c v w r q s χ ξ = ContactLaxPair.contactLaxM (nuevo4DG c v w r q s) χ ξ := by
  have hp0 : ξ 4 ≠ 0 := (mem_spectralLift Ω₄ ξ).mp hξ |>.2
  obtain ⟨hμ, h4⟩ := cd_nuevo4DG hΩ₄ hv hw hr hq hs hξ
  have h0 : cD [0] (nuevo4DG c v w r q s) ξ = _ := hμ 0
  have h2 : cD [2] (nuevo4DG c v w r q s) ξ = _ := hμ 2
  rw [nuevo4DLaxM_apply, ContactLaxPair.contactLaxM_apply, ContactLaxPair.contactVectorOp_apply,
    nuevo4DG_apply, h0, h2, h4]
  dsimp only; field_simp [hp0]; ring

/-- Laurent polynomial expansion in the spectral variable `p = ξ 4` of the contact zero-curvature
functional for `(nuevo4DF u v, nuevo4DG c v w r q s)`. -/
theorem nuevo4D_zeroCurvature_laurent {c : ℝ} {u v w r q s : cS 4 → ℝ} {Ω₄ : Set (cS 4)}
    (hΩ₄ : IsOpen Ω₄) (hu : ContDiffOn ℝ 2 u Ω₄) (hv : ContDiffOn ℝ 2 v Ω₄)
    (hw : ContDiffOn ℝ 2 w Ω₄) (hr : ContDiffOn ℝ 2 r Ω₄) (hq : ContDiffOn ℝ 2 q Ω₄)
    (hs : ContDiffOn ℝ 2 s Ω₄) {ξ : cS 5} (hξ : ξ ∈ spectralLift Ω₄)
    (hvξ : v (ContactLaxPair.spacetimeProj ξ) ≠ 0) :
    ξ 4 ^ 3 * ContactLaxPair.contactZeroCurvature (nuevo4DF u v) (nuevo4DG c v w r q s) ξ =
      let st := ContactLaxPair.spacetimeProj ξ;
      let e1 := cD [3] u st - (2 * r st * cD [0] v st + v st * cD [0] r st +
        s st * cD [2] u st - u st * cD [2] s st + w st * cD [0] u st -
        2 * v st * cD [2] w st + cD [1] s st);
      let e2 := cD [3] v st - (2 * q st * cD [2] u st - u st * cD [2] q st +
        s st * cD [2] v st - 2 * v st * cD [2] s st + v st * cD [0] w st +
        w st * cD [0] v st + cD [1] q st);
      let e3 := cD [1] w st - (-2 * r st * cD [0] u st + r st * cD [2] v st +
        2 * v st * cD [2] r st + u st * cD [2] w st);
      let e4 := cD [1] r st - (r st * cD [2] u st + u st * cD [2] r st);
      let e5 := cD [0] q st - (2 * c * v st * cD [0] u st + c * v st * cD [2] v st +
        (q st / v st) * cD [0] v st);
      let e6 := cD [0] s st - ((q st / v st) * cD [0] u st - 3 * c * v st * cD [2] u st -
        2 * c * cD [1] v st + ((2 * c * u st * v st - 2 * q st) / v st) * cD [2] v st +
        2 * cD [2] q st);
      -(e4 * ξ 4 ^ 5) - e3 * ξ 4 ^ 4 + e1 * ξ 4 ^ 3 + e2 * ξ 4 ^ 2 -
        v st * e6 * ξ 4 - v st * e5 := by
  have hp0 : ξ 4 ≠ 0 := (mem_spectralLift Ω₄ ξ).mp hξ |>.2
  obtain ⟨hfμ, hf4⟩ := cd_nuevo4DF hΩ₄ hu hv hξ
  obtain ⟨hgμ, hg4⟩ := cd_nuevo4DG hΩ₄ hv hw hr hq hs hξ
  have hf0 : cD [0] (nuevo4DF u v) ξ = _ := hfμ 0
  have hf2 : cD [2] (nuevo4DF u v) ξ = _ := hfμ 2
  have hf3 : cD [3] (nuevo4DF u v) ξ = _ := hfμ 3
  have hg0 : cD [0] (nuevo4DG c v w r q s) ξ = _ := hgμ 0
  have hg1 : cD [1] (nuevo4DG c v w r q s) ξ = _ := hgμ 1
  have hg2 : cD [2] (nuevo4DG c v w r q s) ξ = _ := hgμ 2
  rw [ContactLaxPair.contactZeroCurvature_apply, ContactLaxPair.contactBracket_apply,
    nuevo4DF_apply, nuevo4DG_apply, hf3, hg1, hf4, hg0, hg4, hf0, hf2, hg2]
  dsimp only; field_simp [hp0, hvξ]; ring

/-- Equivalence between `IsNuevo4DSolutionOn` and vanishing of the contact zero-curvature
functional on `spectralLift Ω₄`. -/
theorem isNuevo4DSolutionOn_iff_zeroCurvature {c : ℝ} {u v w r q s : cS 4 → ℝ}
    {Ω₄ : Set (cS 4)} (hΩ₄ : IsOpen Ω₄) (hu : ContDiffOn ℝ 2 u Ω₄)
    (hv : ContDiffOn ℝ 2 v Ω₄) (hw : ContDiffOn ℝ 2 w Ω₄) (hr : ContDiffOn ℝ 2 r Ω₄)
    (hq : ContDiffOn ℝ 2 q Ω₄) (hs : ContDiffOn ℝ 2 s Ω₄) (hv0 : ∀ x ∈ Ω₄, v x ≠ 0) :
    IsNuevo4DSolutionOn c u v w r q s Ω₄ ↔
      ∀ ξ ∈ spectralLift Ω₄,
        ContactLaxPair.contactZeroCurvature (nuevo4DF u v) (nuevo4DG c v w r q s) ξ = 0 := by
  constructor
  · intro hsol ξ hξ
    obtain ⟨hst, hp0⟩ := (mem_spectralLift Ω₄ ξ).mp hξ
    rw [isNuevo4DSolutionOn_iff] at hsol
    rcases hsol.2.2.2.2.2.2.2 _ hst with ⟨eq1, eq2, eq3, eq4, eq5, eq6⟩
    have hlaur := @nuevo4D_zeroCurvature_laurent c u v w r q s Ω₄ hΩ₄ hu hv hw hr hq hs ξ hξ
      (hv0 _ hst)
    dsimp only at hlaur; rw [eq1, eq2, eq3, eq4, eq5, eq6] at hlaur
    exact (mul_eq_zero.mp (hlaur.trans (by ring) :
      ξ 4 ^ 3 * ContactLaxPair.contactZeroCurvature (nuevo4DF u v)
        (nuevo4DG c v w r q s) ξ = 0)).resolve_left (pow_ne_zero 3 hp0)
  · intro hzc
    rw [isNuevo4DSolutionOn_iff]
    refine ⟨hu, hv, hw, hr, hq, hs, hv0, fun st hst ↦ ?_⟩
    let e1 := cD [3] u st - (2 * r st * cD [0] v st + v st * cD [0] r st + s st * cD [2] u st -
      u st * cD [2] s st + w st * cD [0] u st - 2 * v st * cD [2] w st + cD [1] s st)
    let e2 := cD [3] v st - (2 * q st * cD [2] u st - u st * cD [2] q st + s st * cD [2] v st -
      2 * v st * cD [2] s st + v st * cD [0] w st + w st * cD [0] v st + cD [1] q st)
    let e3 := cD [1] w st - (-2 * r st * cD [0] u st + r st * cD [2] v st +
      2 * v st * cD [2] r st + u st * cD [2] w st)
    let e4 := cD [1] r st - (r st * cD [2] u st + u st * cD [2] r st)
    let e5 := cD [0] q st - (2 * c * v st * cD [0] u st + c * v st * cD [2] v st +
      (q st / v st) * cD [0] v st)
    let e6 := cD [0] s st - ((q st / v st) * cD [0] u st - 3 * c * v st * cD [2] u st -
      2 * c * cD [1] v st + ((2 * c * u st * v st - 2 * q st) / v st) * cD [2] v st +
      2 * cD [2] q st)
    have hprobe (p : ℝ) (hp : p ≠ 0) :
        -(e4 * p ^ 5) - e3 * p ^ 4 + e1 * p ^ 3 + e2 * p ^ 2 -
          v st * e6 * p - v st * e5 = 0 := by
      let ξ : cS 5 := WithLp.toLp 2 ![st 0, st 1, st 2, st 3, p]
      have hsp : ContactLaxPair.spacetimeProj ξ = st := by
        ext i; fin_cases i <;> simp [ContactLaxPair.spacetimeProj_apply, ξ]
      have hξ : ξ ∈ spectralLift Ω₄ := by rw [mem_spectralLift, hsp]; exact ⟨hst, hp⟩
      have hlaur := @nuevo4D_zeroCurvature_laurent c u v w r q s Ω₄ hΩ₄ hu hv hw hr hq hs ξ hξ
        (by rw [hsp]; exact hv0 st hst)
      rw [hzc ξ hξ, mul_zero, hsp] at hlaur; exact hlaur.symm
    have hm3 := hprobe (-3) (by norm_num); have hm2 := hprobe (-2) (by norm_num)
    have hm1 := hprobe (-1) (by norm_num); have hp1 := hprobe 1 (by norm_num)
    have hp2 := hprobe 2 (by norm_num); have hp3 := hprobe 3 (by norm_num)
    have hvne := hv0 st hst
    exact ⟨sub_eq_zero.mp (by linarith), sub_eq_zero.mp (by linarith),
      sub_eq_zero.mp (by linarith), sub_eq_zero.mp (by linarith),
      sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : v st * e5 = 0)).resolve_left hvne),
      sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : v st * e6 = 0)).resolve_left hvne)⟩

/-- Contact Lax-pair form of Theorem 1: `IsNuevo4DSolutionOn` is equivalent to compatibility
of `(nuevo4DF u v, nuevo4DG c v w r q s)` on `spectralLift Ω₄`. -/
theorem theorem_one_contact_lax_pair {c : ℝ} {u v w r q s : cS 4 → ℝ} {Ω₄ : Set (cS 4)}
    (hΩ₄ : IsOpen Ω₄) (hu : ContDiffOn ℝ 2 u Ω₄) (hv : ContDiffOn ℝ 2 v Ω₄)
    (hw : ContDiffOn ℝ 2 w Ω₄) (hr : ContDiffOn ℝ 2 r Ω₄) (hq : ContDiffOn ℝ 2 q Ω₄)
    (hs : ContDiffOn ℝ 2 s Ω₄) (hv0 : ∀ x ∈ Ω₄, v x ≠ 0) :
    IsNuevo4DSolutionOn c u v w r q s Ω₄ ↔
      ContactLaxPair.IsCompatibleContactLaxPairOn (nuevo4DF u v) (nuevo4DG c v w r q s)
        (spectralLift Ω₄) :=
  (isNuevo4DSolutionOn_iff_zeroCurvature hΩ₄ hu hv hw hr hq hs hv0).trans
    (proposition_one_zero_curvature (isOpen_spectralLift hΩ₄) (contDiffOn_nuevo4DF hu hv)
      (contDiffOn_nuevo4DG hv hw hr hq hs)).symm

private lemma contactLaxL_congr_open {f φ₁ φ₂ : cS 5 → ℝ} {Ω : Set (cS 5)} (hΩ : IsOpen Ω)
    (hφ : ∀ ξ ∈ Ω, φ₁ ξ = φ₂ ξ) {ξ : cS 5} (hξ : ξ ∈ Ω) :
    ContactLaxPair.contactLaxL f φ₁ ξ = ContactLaxPair.contactLaxL f φ₂ ξ := by
  have hev : φ₁ =ᶠ[nhds ξ] φ₂ := Filter.eventuallyEq_of_mem (hΩ.mem_nhds hξ) hφ
  have hd (i : Fin 5) : cD [i] φ₁ ξ = cD [i] φ₂ ξ := (hev.coordinateDeriv [i]).eq_of_nhds
  rw [ContactLaxPair.contactLaxL_apply, ContactLaxPair.contactLaxL_apply,
    ContactLaxPair.contactVectorOp_apply, ContactLaxPair.contactVectorOp_apply,
    hd 0, hd 1, hd 2, hd 4]

private lemma contactLaxM_congr_open {g ψ₁ ψ₂ : cS 5 → ℝ} {Ω : Set (cS 5)} (hΩ : IsOpen Ω)
    (hψ : ∀ ξ ∈ Ω, ψ₁ ξ = ψ₂ ξ) {ξ : cS 5} (hξ : ξ ∈ Ω) :
    ContactLaxPair.contactLaxM g ψ₁ ξ = ContactLaxPair.contactLaxM g ψ₂ ξ := by
  have hev : ψ₁ =ᶠ[nhds ξ] ψ₂ := Filter.eventuallyEq_of_mem (hΩ.mem_nhds hξ) hψ
  have hd (i : Fin 5) : cD [i] ψ₁ ξ = cD [i] ψ₂ ξ := (hev.coordinateDeriv [i]).eq_of_nhds
  rw [ContactLaxPair.contactLaxM_apply, ContactLaxPair.contactLaxM_apply,
    ContactLaxPair.contactVectorOp_apply, ContactLaxPair.contactVectorOp_apply,
    hd 0, hd 2, hd 3, hd 4]

/-- **Theorem 1 (Lax-pair compatibility, `arXiv:2310.15535v1`, Section 3)**: on an open domain
$\Omega_4$ with $C^2$ fields and $v \neq 0$, `(u, v, w, r, q, s)` solves the $(3+1)$D system
(11) if and only if the explicit Lax operators `(nuevo4DLaxL, nuevo4DLaxM)` of eq. (13) commute
on `spectralLift Ω₄`. -/
theorem theorem_one_lax_pair {c : ℝ} {u v w r q s : cS 4 → ℝ} {Ω₄ : Set (cS 4)} (hΩ₄ : IsOpen Ω₄)
    (hu : ContDiffOn ℝ 2 u Ω₄) (hv : ContDiffOn ℝ 2 v Ω₄) (hw : ContDiffOn ℝ 2 w Ω₄)
    (hr : ContDiffOn ℝ 2 r Ω₄) (hq : ContDiffOn ℝ 2 q Ω₄) (hs : ContDiffOn ℝ 2 s Ω₄)
    (hv0 : ∀ x ∈ Ω₄, v x ≠ 0) :
    IsNuevo4DSolutionOn c u v w r q s Ω₄ ↔ IsCompatibleNuevo4DLaxPairOn c u v w r q s Ω₄ := by
  rw [theorem_one_contact_lax_pair hΩ₄ hu hv hw hr hq hs hv0,
    ContactLaxPair.isCompatibleContactLaxPairOn_iff_lax_comm, isCompatibleNuevo4DLaxPairOn_iff]
  have hopen := isOpen_spectralLift hΩ₄
  refine forall₂_congr fun χ _ ↦ forall₂_congr fun ξ hξ ↦ ?_
  have hlhs : nuevo4DLaxL u v (nuevo4DLaxM c v w r q s χ) ξ =
      ContactLaxPair.contactLaxL (nuevo4DF u v)
        (ContactLaxPair.contactLaxM (nuevo4DG c v w r q s) χ) ξ := by
    rw [nuevo4DLaxL_eq_contactLaxL hΩ₄ hu hv hξ]
    exact contactLaxL_congr_open hopen
      (fun r hr' ↦ nuevo4DLaxM_eq_contactLaxM hΩ₄ hv hw hr hq hs hr') hξ
  have hrhs : nuevo4DLaxM c v w r q s (nuevo4DLaxL u v χ) ξ =
      ContactLaxPair.contactLaxM (nuevo4DG c v w r q s)
        (ContactLaxPair.contactLaxL (nuevo4DF u v) χ) ξ := by
    rw [nuevo4DLaxM_eq_contactLaxM hΩ₄ hv hw hr hq hs hξ]
    exact contactLaxM_congr_open hopen (fun r hr' ↦ nuevo4DLaxL_eq_contactLaxL hΩ₄ hu hv hr') hξ
  rw [hlhs, hrhs]

/-! ### Remarks 2 and 3, and Strictly `(3+1)`D Witness -/

/-- Remark 2 (`arXiv:2310.15535v1`, Section 3, eq. (14)): setting $c = 0$ and $q = s = 0$ reduces
the $(3+1)$D system (11) to Sergyeyev's four-component integrable system. -/
theorem remark_two_sergyeyev_example1 {u v w r : cS 4 → ℝ} {Ω₄ : Set (cS 4)}
    (hv0 : ∀ ξ ∈ Ω₄, v ξ ≠ 0) :
    IsNuevo4DSolutionOn 0 u v w r 0 0 Ω₄ ↔ IsSergyeyevExample1SolutionOn u v w r Ω₄ := by
  rw [isNuevo4DSolutionOn_iff, isSergyeyevExample1SolutionOn_iff]
  have hzcd : ∀ (i : Fin 4) (ξ : cS 4), cD [i] (0 : cS 4 → ℝ) ξ = 0 := fun i ξ ↦ by simp
  constructor
  · rintro ⟨hu, hv, hw, hr, _, _, _, hpde⟩
    refine ⟨hu, hv, hw, hr, fun ξ hξ ↦ ?_⟩
    rcases hpde ξ hξ with ⟨e1, e2, e3, e4, _, _⟩
    simp only [Pi.zero_apply, hzcd] at e1 e2 e3 e4
    refine ⟨?_, ?_, e3, e4⟩ <;> linarith
  · rintro ⟨hu, hv, hw, hr, hpde⟩
    refine ⟨hu, hv, hw, hr, contDiffOn_const, contDiffOn_const, hv0, fun ξ hξ ↦ ?_⟩
    rcases hpde ξ hξ with ⟨e1, e2, e3, e4⟩
    simp only [Pi.zero_apply, hzcd, zero_div, mul_zero, zero_mul, sub_zero, add_zero]
    refine ⟨by linarith, by linarith, by linarith, by linarith, trivial, trivial⟩

/-- Remark 3 (`arXiv:2310.15535v1`, Section 4): when $v \neq 0$, $p \mapsto u + v/p$ cannot
belong to Sergyeyev's polynomial admissible Lax class `admissiblePolyF` (eq. (6)). -/
theorem remark_three_not_admissible_poly {u v : ℝ} (hv : v ≠ 0) :
    ¬ ∃ (n : ℕ) (vvec : Fin (n + 1) → ℝ),
      ∀ p : ℝ, p ≠ 0 → u + v / p = admissiblePolyF n vvec p := by
  rintro ⟨n, vvec, h⟩
  let B : ℝ := 1 + ∑ j : Fin (n + 1), |vvec j|
  obtain ⟨N, hN⟩ := exists_nat_gt ((|u| + B) / |v|)
  let p : ℝ := ((N : ℝ) + 1)⁻¹
  have hp_pos : 0 < p := inv_pos.mpr (by positivity)
  have hp_le : p ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hpoly : |admissiblePolyF n vvec p| ≤ B := by
    rw [admissiblePolyF_apply]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_pow, abs_of_pos hp_pos]; exact pow_le_one₀ hp_pos.le hp_le
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_pow, abs_of_pos hp_pos]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hp_pos.le hp_le)
  have hlhs : B < |u + v / p| := by
    have hdiv : v / p = v * ((N : ℝ) + 1) := by simp [p]
    have hmul : |u| + B < |v| * ((N : ℝ) + 1) :=
      (div_lt_iff₀' (abs_pos.mpr hv)).mp (hN.trans (lt_add_one _))
    have htri : |v| * ((N : ℝ) + 1) ≤ |u + v * ((N : ℝ) + 1)| + |u| := by
      simpa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)] using
        abs_sub (u + v * ((N : ℝ) + 1)) u
    rw [hdiv]; linarith
  have heq := congrArg abs (h p hp_pos.ne')
  linarith

private lemma ratDen_large {n : ℕ} (w : Fin n → ℝ) {p : ℝ} (hp : 0 < p)
    (hpw : 2 * ∑ k : Fin n, |w k| ≤ p) (k : Fin n) :
    p / 2 ≤ |w k - p| ∧ w k ≠ p := by
  have hk : |w k| ≤ ∑ j : Fin n, |w j| :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (w j)) (Finset.mem_univ k)
  have hsub : p / 2 ≤ p - w k := by linarith [le_abs_self (w k)]
  have hpos : 0 < p - w k := lt_of_lt_of_le (half_pos hp) hsub
  exact ⟨by rw [abs_sub_comm, abs_of_pos hpos]; exact hsub, fun heq ↦ by linarith⟩

private lemma abs_ratSum_le {n : ℕ} (b w : Fin n → ℝ) {p δ : ℝ} (hδ : 0 < δ)
    (hden : ∀ k : Fin n, δ ≤ |w k - p|) :
    |∑ k : Fin n, b k / (w k - p)| ≤ (∑ k : Fin n, |b k|) / δ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k : Fin n, |b k / (w k - p)|
      = ∑ k : Fin n, |b k| / |w k - p| := by simp [abs_div]
    _ ≤ ∑ k : Fin n, |b k| / δ := Finset.sum_le_sum fun k _ ↦
        div_le_div_of_nonneg_left (abs_nonneg _) hδ (hden k)
    _ = (∑ k : Fin n, |b k|) / δ := (Finset.sum_div _ _ _).symm

/-- Remark 3 (`arXiv:2310.15535v1`, Section 4): when $u \neq 0$, $p \mapsto u + v/p$ cannot
belong to Sergyeyev's rational admissible Lax class `admissibleRatF` (eq. (7)). -/
theorem remark_three_not_admissible_rat_f {u v : ℝ} (hu : u ≠ 0) :
    ¬ ∃ (m : ℕ) (a vvec : Fin m → ℝ),
      ∀ p : ℝ, p ≠ 0 → (∀ j, vvec j ≠ p) → u + v / p = admissibleRatF m a vvec p := by
  rintro ⟨m, a, vvec, h⟩
  let Sv : ℝ := ∑ j : Fin m, |vvec j|; let Sa : ℝ := ∑ j : Fin m, |a j|
  let p : ℝ := max 1 (max (2 * Sv) ((2 * Sa + |v| + 1) / |u|))
  have hp_pos : 0 < p := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hp2Sv : 2 * Sv ≤ p := (le_max_left _ _).trans (le_max_right _ _)
  have hden := ratDen_large vvec hp_pos hp2Sv
  have hrat : |admissibleRatF m a vvec p| ≤ 2 * Sa / p := by
    rw [admissibleRatF_apply]
    exact (abs_ratSum_le a vvec (half_pos hp_pos) fun j ↦ (hden j).1).trans_eq (by ring)
  have hmul : 2 * Sa + |v| + 1 ≤ |u| * p :=
    (div_le_iff₀' (abs_pos.mpr hu)).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hstrict : 2 * Sa / p + |v| / p < |u| := by rw [← add_div, div_lt_iff₀ hp_pos]; linarith
  have htri : |u| ≤ |u + v / p| + |v| / p := by
    simpa [abs_div, abs_of_pos hp_pos] using abs_sub (u + v / p) (v / p)
  have heq := congrArg abs (h p hp_pos.ne' fun j ↦ (hden j).2)
  linarith

/-- Remark 3 (`arXiv:2310.15535v1`, Section 4): whenever $c v^2 \neq 0 \lor r \neq 0 \lor w \neq 0
\lor s \neq 0$ (in particular at $c = -1, v \neq 0$), the second Lax function $g$ does not belong
to `admissibleRatG` (eq. (7)). -/
theorem remark_three_not_admissible_rat {c v w r q s : ℝ}
    (hne : c * v ^ 2 ≠ 0 ∨ r ≠ 0 ∨ w ≠ 0 ∨ s ≠ 0) :
    ¬ ∃ (n : ℕ) (b wvec : Fin n → ℝ),
      ∀ p : ℝ, p ≠ 0 → (∀ k, wvec k ≠ p) →
        r * p ^ 2 + w * p + s + q / p + c * v ^ 2 / p ^ 2 = admissibleRatG n b wvec p := by
  rintro ⟨n, b, wvec, h⟩
  let Sw : ℝ := ∑ k : Fin n, |wvec k|; let Sb : ℝ := ∑ k : Fin n, |b k|
  let K : ℝ := 2 * Sb + |q| + |c * v ^ 2|
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Sb := Finset.sum_nonneg fun k _ ↦ abs_nonneg (b k)
    positivity
  have hlarge (p : ℝ) (hp1 : 1 ≤ p) (hp2Sw : 2 * Sw ≤ p) : |r * p ^ 2 + w * p + s| * p ≤ K := by
    have hp_pos : 0 < p := lt_of_lt_of_le one_pos hp1
    have hden := ratDen_large wvec hp_pos hp2Sw
    have hrat : |admissibleRatG n b wvec p| ≤ 2 * Sb / p := by
      rw [admissibleRatG_apply]
      exact (abs_ratSum_le b wvec (half_pos hp_pos) fun k ↦ (hden k).1).trans_eq (by ring)
    have heq := congrArg abs (h p hp_pos.ne' fun k ↦ (hden k).2)
    have hpoly : |r * p ^ 2 + w * p + s| ≤ 2 * Sb / p + |q| / p + |c * v ^ 2| / p ^ 2 := by
      have htri : |r * p ^ 2 + w * p + s| ≤
          |admissibleRatG n b wvec p| + |q / p + c * v ^ 2 / p ^ 2| := by
        have hsub : |(r * p ^ 2 + w * p + s + q / p + c * v ^ 2 / p ^ 2) -
            (q / p + c * v ^ 2 / p ^ 2)| = |r * p ^ 2 + w * p + s| := by ring_nf
        rw [← hsub, ← heq]; exact abs_sub _ _
      have hqcv : |q / p + c * v ^ 2 / p ^ 2| ≤ |q| / p + |c * v ^ 2| / p ^ 2 :=
        (abs_add_le _ _).trans_eq (by simp [abs_div, abs_pow, abs_of_pos hp_pos])
      linarith
    calc |r * p ^ 2 + w * p + s| * p
        ≤ (2 * Sb / p + |q| / p + |c * v ^ 2| / p ^ 2) * p :=
            mul_le_mul_of_nonneg_right hpoly hp_pos.le
      _ = 2 * Sb + |q| + |c * v ^ 2| / p := by field_simp [hp_pos.ne']
      _ ≤ K := by have := div_le_self (abs_nonneg (c * v ^ 2)) hp1; linarith
  have hr0 : r = 0 := by
    by_contra hr
    let p : ℝ := max (max 1 (2 * Sw)) ((|w| + |s| + K + 1) / |r|)
    have hp1 : 1 ≤ p := (le_max_left _ _).trans (le_max_left _ _)
    have hp2Sw : 2 * Sw ≤ p := (le_max_right _ _).trans (le_max_left _ _)
    have hpL : |w| + |s| + K + 1 ≤ |r| * p :=
      (div_le_iff₀' (abs_pos.mpr hr)).mp (le_max_right _ _)
    have hp_pos : 0 < p := lt_of_lt_of_le one_pos hp1
    have h1 : |r| * p ^ 2 = |(r * p ^ 2 + w * p + s) - (w * p + s)| := by
      rw [show (r * p ^ 2 + w * p + s) - (w * p + s) = r * p ^ 2 by ring,
        abs_mul, abs_pow, abs_of_pos hp_pos]
    have h3 : |w * p + s| ≤ |w| * p + |s| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos hp_pos])
    have hmul : |w| * p + |s| * p + K * p + p ≤ |r| * p ^ 2 := by nlinarith
    have hlow : K + 1 ≤ |r * p ^ 2 + w * p + s| := by
      linarith [abs_sub (r * p ^ 2 + w * p + s) (w * p + s),
        le_mul_of_one_le_right (abs_nonneg s) hp1, le_mul_of_one_le_right hK0 hp1]
    have hmp := mul_le_mul_of_nonneg_right hlow hp_pos.le
    nlinarith [hlarge p hp1 hp2Sw]
  have hw0 : w = 0 := by
    by_contra hw
    let p : ℝ := max (max 1 (2 * Sw)) ((|s| + K + 1) / |w|)
    have hp1 : 1 ≤ p := (le_max_left _ _).trans (le_max_left _ _)
    have hp2Sw : 2 * Sw ≤ p := (le_max_right _ _).trans (le_max_left _ _)
    have hpL : |s| + K + 1 ≤ |w| * p := (div_le_iff₀' (abs_pos.mpr hw)).mp (le_max_right _ _)
    have hp_pos : 0 < p := lt_of_lt_of_le one_pos hp1
    have h1 : |w| * p = |(w * p + s) - s| := by
      rw [add_sub_cancel_right, abs_mul, abs_of_pos hp_pos]
    have hlow : K + 1 ≤ |r * p ^ 2 + w * p + s| := by
      rw [hr0, zero_mul, zero_add]
      linarith [abs_sub (w * p + s) s, le_mul_of_one_le_right (abs_nonneg s) hp1,
        le_mul_of_one_le_right hK0 hp1]
    have hmp := mul_le_mul_of_nonneg_right hlow hp_pos.le
    nlinarith [hlarge p hp1 hp2Sw]
  have hs0 : s = 0 := by
    by_contra hs
    let p : ℝ := max (max 1 (2 * Sw)) ((K + 1) / |s|)
    have hp1 : 1 ≤ p := (le_max_left _ _).trans (le_max_left _ _)
    have hp2Sw : 2 * Sw ≤ p := (le_max_right _ _).trans (le_max_left _ _)
    have hsp : K + 1 ≤ |s| * p := (div_le_iff₀' (abs_pos.mpr hs)).mp (le_max_right _ _)
    have hl := hlarge p hp1 hp2Sw
    rw [hr0, hw0, zero_mul, zero_mul, zero_add, zero_add] at hl; linarith
  have hcv : c * v ^ 2 ≠ 0 := by tauto
  let S0 : Finset (Fin n) := Finset.univ.filter fun k ↦ wvec k ≠ 0
  let δ : ℝ := if hS : S0.Nonempty then (S0.inf' hS fun k ↦ |wvec k|) / 2 else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; split_ifs with hS
    · obtain ⟨k₀, hk₀, heq⟩ := S0.exists_mem_eq_inf' hS fun k ↦ |wvec k|
      rw [heq]; exact half_pos (abs_pos.mpr (Finset.mem_filter.mp hk₀).2)
    · exact one_pos
  have hδ_le (k : Fin n) (hk : wvec k ≠ 0) : 2 * δ ≤ |wvec k| := by
    have hkS : k ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    dsimp only [δ]; split_ifs with hS
    · linarith [Finset.inf'_le (fun j ↦ |wvec j|) hkS]
    · exact absurd ⟨k, hkS⟩ hS
  let C : ℝ := |q| + Sb + 1
  let p : ℝ := min 1 (min δ (|c * v ^ 2| / (2 * C)))
  have hp_pos : 0 < p :=
    lt_min one_pos (lt_min hδ_pos (div_pos (abs_pos.mpr hcv) (by positivity)))
  have hpC : p ≤ |c * v ^ 2| / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
  have hden (k : Fin n) : p ≤ |wvec k - p| ∧ wvec k ≠ p := by
    by_cases hk : wvec k = 0
    · simp [hk, abs_of_pos hp_pos, hp_pos.ne]
    · have h2δ := hδ_le k hk; have hpδ : p ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
      have hpabs : |p| = p := abs_of_pos hp_pos
      have hle : p ≤ |wvec k - p| := by linarith [abs_sub_abs_le_abs_sub (wvec k) p]
      exact ⟨hle, fun heq ↦ by rw [heq, sub_self, abs_zero] at hle; linarith⟩
  have hrat : |admissibleRatG n b wvec p| ≤ Sb / p :=
    admissibleRatG_apply n b wvec p ▸ abs_ratSum_le b wvec hp_pos fun k ↦ (hden k).1
  have heq := congrArg abs (h p hp_pos.ne' fun k ↦ (hden k).2)
  have htri : |c * v ^ 2| / p ^ 2 ≤ Sb / p + |q| / p := by
    have hsub : |(r * p ^ 2 + w * p + s + q / p + c * v ^ 2 / p ^ 2) - (q / p)| =
        |c * v ^ 2| / p ^ 2 := by
      rw [hr0, hw0, hs0, show 0 * p ^ 2 + 0 * p + 0 + q / p + c * v ^ 2 / p ^ 2 - q / p =
        c * v ^ 2 / p ^ 2 by ring, abs_div, abs_pow, abs_of_pos hp_pos]
    have h1 := hsub.symm.trans_le
      (abs_sub (r * p ^ 2 + w * p + s + q / p + c * v ^ 2 / p ^ 2) (q / p))
    rw [heq, abs_div, abs_of_pos hp_pos] at h1; linarith
  have hmul : |c * v ^ 2| ≤ C * p := (div_le_iff₀ hp_pos).mp <| by
    have hm := mul_le_mul_of_nonneg_right htri hp_pos.le
    have h1' : |c * v ^ 2| / p ^ 2 * p = |c * v ^ 2| / p := by field_simp [hp_pos.ne']
    have h2' : (Sb / p + |q| / p) * p = Sb + |q| := by field_simp [hp_pos.ne']
    dsimp only [C]; linarith
  have hcontra : p * (2 * C) ≤ |c * v ^ 2| :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C)).mp hpC
  have hCp : 0 < C * p := mul_pos (by positivity) hp_pos; linarith

/-- Strictly $(3+1)$-dimensional smooth solution witness on the open half-space
$\Omega_4 = \{(x, y, z, t) \mid 0 < y + z\}$ with $c = -1$, nonvanishing $z$-derivative
$\partial_z r = 1 \neq 0$, nondegenerate evolutionary determinant, and compatible Lax pair. -/
theorem exists_strictly_3d1_nuevo4D_solution :
    ∃ (u v w r q s : cS 4 → ℝ) (Ω₄ : Set (cS 4)),
      IsOpen Ω₄ ∧ Ω₄.Nonempty ∧
      ContDiff ℝ (⊤ : ℕ∞) u ∧ ContDiff ℝ (⊤ : ℕ∞) v ∧ ContDiff ℝ (⊤ : ℕ∞) w ∧
      ContDiff ℝ (⊤ : ℕ∞) r ∧ ContDiff ℝ (⊤ : ℕ∞) q ∧ ContDiff ℝ (⊤ : ℕ∞) s ∧
      IsNuevo4DSolutionOn (-1) u v w r q s Ω₄ ∧
      IsCompatibleNuevo4DLaxPairOn (-1) u v w r q s Ω₄ ∧
      (∀ ξ ∈ Ω₄, nuevo4DEvolDet (-1) (u ξ) (v ξ) (r ξ) (q ξ) (s ξ) ≠ 0) ∧
      (∃ ξ ∈ Ω₄, cD [2] r ξ ≠ 0) := by
  let u : cS 4 → ℝ := fun _ ↦ 1; let v : cS 4 → ℝ := fun _ ↦ 1
  let w : cS 4 → ℝ := fun ξ ↦ 2 * ξ 1; let r : cS 4 → ℝ := fun ξ ↦ 1 + ξ 1 + ξ 2
  let q : cS 4 → ℝ := fun _ ↦ 1; let s : cS 4 → ℝ := fun _ ↦ 1
  let Ω₄ : Set (cS 4) := {ξ | 0 < ξ 1 + ξ 2}
  have hopen : IsOpen Ω₄ :=
    isOpen_lt continuous_const ((coordCLM 4 1).continuous.add (coordCLM 4 2).continuous)
  have hξ₀ : WithLp.toLp 2 ![0, 1, 0, 0] ∈ Ω₄ := by change (0 : ℝ) < 1 + 0; norm_num
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := contDiff_const.mul (coordCLM 4 1).contDiff
  have hr : ContDiff ℝ (⊤ : ℕ∞) r :=
    (contDiff_const.add (coordCLM 4 1).contDiff).add (coordCLM 4 2).contDiff
  have hdw (i : Fin 4) (ξ : cS 4) : cD [i] w ξ = if i = 1 then 2 else 0 := by
    have hsm : w = fun y : cS 4 ↦ (2 : ℝ) • y 1 := rfl
    rw [hsm, ContactLaxPair.coordinateDeriv_singleton_const_smul,
      ContactLaxPair.coordinateDeriv_singleton_coord]
    fin_cases i <;> norm_num
  have hdr (i : Fin 4) (ξ : cS 4) :
      cD [i] r ξ = (if i = 1 then 1 else 0) + (if i = 2 then 1 else 0) := by
    have d2 : DifferentiableAt ℝ (fun y : cS 4 ↦ y 1) ξ := (coordCLM 4 1).differentiableAt
    have d3 : DifferentiableAt ℝ (fun y : cS 4 ↦ y 2) ξ := (coordCLM 4 2).differentiableAt
    change cD [i] (fun y : cS 4 ↦ (1 + y 1) + y 2) ξ = _
    rw [ContactLaxPair.coordinateDeriv_singleton_add i ((differentiableAt_const 1).fun_add d2) d3,
      ContactLaxPair.coordinateDeriv_singleton_add i (differentiableAt_const 1) d2,
      ContactLaxPair.coordinateDeriv_singleton_const,
      ContactLaxPair.coordinateDeriv_singleton_coord,
      ContactLaxPair.coordinateDeriv_singleton_coord]
    fin_cases i <;> norm_num
  have hw2 : ContDiffOn ℝ 2 w Ω₄ := hw.contDiffOn.of_le (by simp)
  have hr2 : ContDiffOn ℝ 2 r Ω₄ := hr.contDiffOn.of_le (by simp)
  have hsol : IsNuevo4DSolutionOn (-1) u v w r q s Ω₄ := by
    rw [isNuevo4DSolutionOn_iff]
    refine ⟨contDiffOn_const, contDiffOn_const, hw2, hr2, contDiffOn_const, contDiffOn_const,
      fun _ _ ↦ one_ne_zero, fun ξ _ ↦ ?_⟩
    simp only [u, v, q, s, ContactLaxPair.coordinateDeriv_singleton_const, hdw, hdr]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hcompat : IsCompatibleNuevo4DLaxPairOn (-1) u v w r q s Ω₄ :=
    (theorem_one_lax_pair hopen contDiffOn_const contDiffOn_const hw2 hr2 contDiffOn_const
      contDiffOn_const fun _ _ ↦ one_ne_zero).mp hsol
  have hdet (ξ : cS 4) (hξ : ξ ∈ Ω₄) : nuevo4DEvolDet (-1) (u ξ) (v ξ) (r ξ) (q ξ) (s ξ) ≠ 0 := by
    rw [nuevo4DEvolDet_apply]; have hpos : (0 : ℝ) < ξ 1 + ξ 2 := hξ
    change (-1 : ℝ) * 1 * (3 * (-1) * 1 ^ 4 * 1 - 4 * 1 * 1 ^ 3 -
      16 * (1 + ξ 1 + ξ 2) * 1 ^ 3 + 4 * 1 * 1 ^ 2 * 1) ≠ 0; linarith
  exact ⟨u, v, w, r, q, s, Ω₄, hopen, ⟨_, hξ₀⟩, contDiff_const, contDiff_const, hw, hr,
    contDiff_const, contDiff_const, hsol, hcompat, hdet, ⟨_, hξ₀, by simp [hdr]⟩⟩

end Papers.arxiv_2310_15535
