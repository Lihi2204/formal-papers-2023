module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Cavoretto, Alessandra De Rossi,
   Sandro Lancellotti, "Bayesian Approach for Radial Kernel Parameter Tuning", arXiv:2311.04311,
   https://arxiv.org/abs/2311.04311. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2311_04311.RBFTheory

/-!
# Leave-One-Out Cross Validation and Rippa's Formula

Formalization under standard Lean axioms of Section 3.1 (Leave-One-Out Cross Validation) of
Roberto Cavoretto, Alessandra De Rossi, and Sandro Lancellotti, *"Bayesian Approach for Radial
Kernel Parameter Tuning"* (`arXiv:2311.04311`).

## Main declarations

* `Papers.arxiv_2311_04311.loocvSubmatrix`, `Papers.arxiv_2311_04311.partialInterpolantCoeffs`,
  `Papers.arxiv_2311_04311.partialInterpolant`: leave-one-out principal collocation submatrix,
  reduced coefficient vector, and partial RBF interpolant $P_f^j$ trained on
  $(X \setminus \{x_j\}, F \setminus \{f_j\})$, together with positive definiteness, exact
  interpolation $P_f^j(x_i) = f_i$ for $i \ne j$, and uniqueness in the reduced kernel span.
* `Papers.arxiv_2311_04311.loocvError`, `Papers.arxiv_2311_04311.rippa_loocvError_eq`,
  `Papers.arxiv_2311_04311.rippa_loocvError_eq_of_spd`: leave-one-out validation error
  $e_j(\varepsilon) = f(x_j) - P_f^j(x_j)$ and Rippa's closed-form identity
  $e_j(\varepsilon) = c_j / (\mathsf{K}_\varepsilon^{-1})_{jj}$.
* `Papers.arxiv_2311_04311.loocvCost`, `Papers.arxiv_2311_04311.rippaCost`,
  `Papers.arxiv_2311_04311.loocvCost_eq_rippaCost`,
  `Papers.arxiv_2311_04311.loocvCost_eq_rippaCost_of_spd`: $\ell^\infty$ LOOCV cost functional
  $Er(\varepsilon)$ and its equivalence with the Rippa cost functional.
* `Papers.arxiv_2311_04311.equallySpacedShapeGrid`,
  `Papers.arxiv_2311_04311.exists_loocv_grid_minimizer`,
  `Papers.arxiv_2311_04311.exists_rippa_grid_minimizer`: equally spaced shape-parameter grid in
  $(0, \varepsilon_{\max}]$, strict monotonicity, injectivity, and existence of discrete grid
  minimizers.
* `Papers.arxiv_2311_04311.exists_nontrivial_rippa_loocv_witness`: concrete non-vacuity witness on
  three non-collinear points in $\mathbb{R}^2$ with the Matérn-$C^2$ radial kernel.

## Source correspondence

`revised_jcam_paper_clean_version.tex`, Section 3, Subsection *Leave One Out Cross Validation*:
* Equation `\eqref{ker_pinterp}` and partial interpolation conditions: `loocvSubmatrix`,
  `partialInterpolantCoeffs`, `partialInterpolant`, `partialInterpolant_apply_ne`, and
  `existsUnique_partialInterpolant`.
* Leave-one-out error $e_j(\varepsilon) = f(\boldsymbol{x}_j) - P_f^j(\boldsymbol{x}_j)$ and
  Rippa's closed-form rule $e_j(\varepsilon) = c_j / (\mathsf{K}_\varepsilon^{-1})_{jj}$:
  `loocvError`, `posDef_inv_of_posDef`, `inv_diag_pos_of_posDef`, `rippa_loocvError_eq`, and
  `rippa_loocvError_eq_of_spd`.
* Equation `\eqref{error_function}` and $\ell^\infty$ error norm: `loocvCost`, `rippaCost`,
  `loocvCost_eq_rippaCost`, `loocvCost_eq_rippaCost_of_spd`, `loocvCost_nonneg`,
  `abs_loocvError_le_loocvCost`, `loocvCost_eq_zero_iff`, and `loocvCost_eq_norm_toLp_top`.
* Equally spaced shape-parameter grid in $(0, \varepsilon_{\max}]$ and discrete optimization:
  `equallySpacedShapeGrid`, `equallySpacedShapeGrid_pos`, `equallySpacedShapeGrid_le`,
  `strictMono_equallySpacedShapeGrid`, `injective_equallySpacedShapeGrid`,
  `exists_loocv_grid_minimizer`, and `exists_rippa_grid_minimizer`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2311_04311

/-! ### 1. Leave-One-Out Submatrices and Partial RBF Interpolants -/

section PartialInterpolant

/-- Leave-one-out principal submatrix of `K` obtained by removing row and column `j`. -/
def loocvSubmatrix {ι : Type*} (K : Matrix ι ι ℝ) (j : ι) :
    Matrix {k : ι // k ≠ j} {k : ι // k ≠ j} ℝ :=
  K.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `loocvSubmatrix`. -/
theorem loocvSubmatrix_def {ι : Type*} (K : Matrix ι ι ℝ) (j : ι) :
    loocvSubmatrix K j = K.submatrix Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `loocvSubmatrix`. -/
@[simp, grind =]
theorem loocvSubmatrix_apply {ι : Type*} (K : Matrix ι ι ℝ) (j : ι)
    (a b : {k : ι // k ≠ j}) :
    loocvSubmatrix K j a b = K a.1 b.1 := by
  rfl

/-- Symmetry of the leave-one-out submatrix `loocvSubmatrix K j` when `K` is symmetric. -/
theorem isSymm_loocvSubmatrix {ι : Type*} {K : Matrix ι ι ℝ} (hK : K.IsSymm) (j : ι) :
    (loocvSubmatrix K j).IsSymm :=
  hK.submatrix Subtype.val

/-- Positive definiteness of the leave-one-out principal submatrix `loocvSubmatrix K j` whenever
`K` is positive definite. -/
theorem posDef_loocvSubmatrix {ι : Type*} {K : Matrix ι ι ℝ} (hK : K.PosDef) (j : ι) :
    (loocvSubmatrix K j).PosDef :=
  hK.submatrix Subtype.val_injective

/-- Positive definiteness of the leave-one-out collocation submatrix for a strictly
positive-definite kernel at pairwise distinct nodes. -/
theorem posDef_loocvSubmatrix_rbfCollocationMatrix {V : Type*} {n : ℕ} {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin (n + 1) → V} (hx : Function.Injective x)
    (j : Fin (n + 1)) :
    (loocvSubmatrix (rbfCollocationMatrix κ x) j).PosDef :=
  posDef_loocvSubmatrix (posDef_rbfCollocationMatrix hκ hx) j

/-- Coefficient vector of the $j$-th leave-one-out partial interpolant $P_f^j$, obtained by
inverting the reduced collocation matrix on $X \setminus \{x_j\}$. -/
noncomputable def partialInterpolantCoeffs {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    {k : Fin (n + 1) // k ≠ j} → ℝ :=
  (loocvSubmatrix (rbfCollocationMatrix κ x) j)⁻¹ *ᵥ fun k ↦ f k.1

/-- Definitional unfolding of `partialInterpolantCoeffs`. -/
theorem partialInterpolantCoeffs_def {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    partialInterpolantCoeffs κ x f j =
      (loocvSubmatrix (rbfCollocationMatrix κ x) j)⁻¹ *ᵥ fun k ↦ f k.1 := by
  rfl

/-- Coordinate evaluation of `partialInterpolantCoeffs`. -/
@[simp, grind =]
theorem partialInterpolantCoeffs_apply {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (k : {k : Fin (n + 1) // k ≠ j}) :
    partialInterpolantCoeffs κ x f j k =
      ((loocvSubmatrix (rbfCollocationMatrix κ x) j)⁻¹ *ᵥ fun m ↦ f m.1) k := by
  rfl

/-- The coefficient vector `partialInterpolantCoeffs κ x f j` solves the reduced collocation
linear system on $X \setminus \{x_j\}$. -/
theorem loocvSubmatrix_mulVec_partialInterpolantCoeffs {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    {x : Fin (n + 1) → V} (hK : (rbfCollocationMatrix κ x).PosDef)
    (f : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    loocvSubmatrix (rbfCollocationMatrix κ x) j *ᵥ partialInterpolantCoeffs κ x f j =
      fun k ↦ f k.1 := by
  have hSub : (loocvSubmatrix (rbfCollocationMatrix κ x) j).PosDef :=
    posDef_loocvSubmatrix hK j
  rw [partialInterpolantCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hSub.isUnit), Matrix.one_mulVec]

/-- Characterization of solutions to the reduced collocation system on $X \setminus \{x_j\}$. -/
theorem loocvSubmatrix_mulVec_eq_iff {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    {x : Fin (n + 1) → V} (hK : (rbfCollocationMatrix κ x).PosDef)
    (f : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (c : {k : Fin (n + 1) // k ≠ j} → ℝ) :
    loocvSubmatrix (rbfCollocationMatrix κ x) j *ᵥ c = (fun k ↦ f k.1) ↔
      c = partialInterpolantCoeffs κ x f j := by
  have hSub : (loocvSubmatrix (rbfCollocationMatrix κ x) j).PosDef :=
    posDef_loocvSubmatrix hK j
  refine ⟨fun hc ↦ ?_,
    fun hc ↦ hc ▸ loocvSubmatrix_mulVec_partialInterpolantCoeffs κ hK f j⟩
  rw [partialInterpolantCoeffs_def, ← hc, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hSub.isUnit), Matrix.one_mulVec]

/-- Leave-one-out partial radial kernel interpolant
$P_f^j(z) = \sum_{k \ne j} c_k^{(j)} \kappa(z, x_k)$ constructed from $(X \setminus \{x_j\},
F \setminus \{f_j\})$. -/
noncomputable def partialInterpolant {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (z : V) : ℝ :=
  ∑ k : {k : Fin (n + 1) // k ≠ j}, partialInterpolantCoeffs κ x f j k * κ z (x k.1)

/-- Definitional unfolding of `partialInterpolant`. -/
theorem partialInterpolant_def {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    partialInterpolant κ x f j = fun z ↦
      ∑ k : {k : Fin (n + 1) // k ≠ j}, partialInterpolantCoeffs κ x f j k * κ z (x k.1) := by
  rfl

/-- Pointwise evaluation of `partialInterpolant`. -/
@[simp, grind =]
theorem partialInterpolant_apply {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (z : V) :
    partialInterpolant κ x f j z =
      ∑ k : {k : Fin (n + 1) // k ≠ j}, partialInterpolantCoeffs κ x f j k * κ z (x k.1) := by
  rfl

/-- Exact interpolation property $P_f^j(x_i) = f_i$ of the partial interpolant at every training
node $x_i$ with $i \ne j$. -/
theorem partialInterpolant_apply_ne {V : Type*} {n : ℕ} {κ : V → V → ℝ}
    (hκ : ∀ a b, κ a b = κ b a) {x : Fin (n + 1) → V}
    (hK : (rbfCollocationMatrix κ x).PosDef) (f : Fin (n + 1) → ℝ)
    {i j : Fin (n + 1)} (hi : i ≠ j) :
    partialInterpolant κ x f j (x i) = f i := by
  rw [partialInterpolant_apply]
  have hsymm : (loocvSubmatrix (rbfCollocationMatrix κ x) j).IsSymm :=
    isSymm_loocvSubmatrix (isSymm_rbfCollocationMatrix hκ x) j
  have hrow := congrFun (loocvSubmatrix_mulVec_partialInterpolantCoeffs κ hK f j) ⟨i, hi⟩
  simp only [Matrix.mulVec, dotProduct] at hrow
  have hflip : ∀ k : {k : Fin (n + 1) // k ≠ j},
      partialInterpolantCoeffs κ x f j k * κ (x i) (x k.1) =
        loocvSubmatrix (rbfCollocationMatrix κ x) j ⟨i, hi⟩ k *
          partialInterpolantCoeffs κ x f j k := by
    intro k
    have hentry : loocvSubmatrix (rbfCollocationMatrix κ x) j k ⟨i, hi⟩ =
        loocvSubmatrix (rbfCollocationMatrix κ x) j ⟨i, hi⟩ k :=
      congrFun (congrFun hsymm.eq ⟨i, hi⟩) k
    rw [loocvSubmatrix_apply, loocvSubmatrix_apply, rbfCollocationMatrix_apply,
      rbfCollocationMatrix_apply] at hentry
    rw [hκ (x i) (x k.1), hentry, loocvSubmatrix_apply, rbfCollocationMatrix_apply, mul_comm]
  simp_rw [hflip]
  exact hrow

/-- Exact interpolation property $P_f^j(x_i) = f_i$ for a strictly positive-definite kernel at
pairwise distinct nodes whenever $i \ne j$. -/
theorem partialInterpolant_apply_ne_of_spd {V : Type*} {n : ℕ} {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin (n + 1) → V} (hx : Function.Injective x)
    (f : Fin (n + 1) → ℝ) {i j : Fin (n + 1)} (hi : i ≠ j) :
    partialInterpolant κ x f j (x i) = f i :=
  partialInterpolant_apply_ne hκ.symm (posDef_rbfCollocationMatrix hκ hx) f hi

/-- Every partial interpolant `partialInterpolant κ x f j` belongs to the span of the reduced
nodal kernel sections $\{z \mapsto \kappa(z, x_k) : k \ne j\}$. -/
theorem partialInterpolant_mem_span {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    partialInterpolant κ x f j ∈
      Submodule.span ℝ (Set.range fun k : {k : Fin (n + 1) // k ≠ j} ↦ fun z ↦ κ z (x k.1)) := by
  rw [partialInterpolant_def, show (fun z ↦
      ∑ k : {k : Fin (n + 1) // k ≠ j}, partialInterpolantCoeffs κ x f j k * κ z (x k.1)) =
      ∑ k : {k : Fin (n + 1) // k ≠ j},
        partialInterpolantCoeffs κ x f j k • (fun z ↦ κ z (x k.1)) from by
    ext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
  exact Submodule.sum_mem _ fun k _kmem ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Existence and uniqueness of the $j$-th leave-one-out partial interpolant $P_f^j$ in
$\mathrm{span}\{\kappa(\cdot, x_k) : k \ne j\}$ matching $f_i$ for all $i \ne j$. -/
theorem existsUnique_partialInterpolant {V : Type*} {n : ℕ} {κ : V → V → ℝ}
    (hκ : ∀ a b, κ a b = κ b a) {x : Fin (n + 1) → V}
    (hK : (rbfCollocationMatrix κ x).PosDef) (f : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    ∃! s : V → ℝ,
      s ∈ Submodule.span ℝ
        (Set.range fun k : {k : Fin (n + 1) // k ≠ j} ↦ fun z ↦ κ z (x k.1)) ∧
        ∀ i : Fin (n + 1), i ≠ j → s (x i) = f i := by
  refine ⟨partialInterpolant κ x f j,
    ⟨partialInterpolant_mem_span κ x f j, fun i hi ↦ partialInterpolant_apply_ne hκ hK f hi⟩, ?_⟩
  rintro s ⟨hs, hinterp⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hs
  obtain ⟨c, hc⟩ := hs
  subst hc
  have hmul : loocvSubmatrix (rbfCollocationMatrix κ x) j *ᵥ c = fun k ↦ f k.1 := by
    ext k
    simpa only [Matrix.mulVec, dotProduct, loocvSubmatrix_apply, rbfCollocationMatrix_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hinterp k.1 k.2
  rw [(loocvSubmatrix_mulVec_eq_iff κ hK f j c).mp hmul, partialInterpolant_def]
  ext z
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end PartialInterpolant

/-! ### 2. Leave-One-Out Error and Rippa's Closed-Form Formula -/

section RippaFormula

/-- Leave-one-out cross-validation (LOOCV) error
$e_j(\varepsilon) = f(x_j) - P_f^j(x_j)$ at the held-out validation node $x_j$. -/
noncomputable def loocvError {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  f j - partialInterpolant κ x f j (x j)

/-- Definitional unfolding of `loocvError`. -/
theorem loocvError_def {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) :
    loocvError κ x f = fun j ↦ f j - partialInterpolant κ x f j (x j) := by
  rfl

/-- Pointwise evaluation of `loocvError`. -/
@[simp, grind =]
theorem loocvError_apply {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    loocvError κ x f j = f j - partialInterpolant κ x f j (x j) := by
  rfl

/-- The inverse of a finite positive-definite matrix is positive definite. -/
theorem posDef_inv_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosDef) :
    K⁻¹.PosDef :=
  hK.inv

/-- Every diagonal entry of the inverse of a finite positive-definite matrix is strictly
positive. -/
theorem inv_diag_pos_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosDef) (j : ι) :
    0 < K⁻¹ j j :=
  (posDef_inv_of_posDef hK).diag_pos

/-- Every diagonal entry of the inverse of a finite positive-definite matrix is nonzero. -/
theorem inv_diag_ne_zero_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosDef) (j : ι) :
    K⁻¹ j j ≠ 0 :=
  (inv_diag_pos_of_posDef hK j).ne'

/-- **Rippa's closed-form LOOCV formula**: when $\kappa$ is symmetric and the full collocation
matrix $\mathsf{K}_\varepsilon$ is positive definite, the $j$-th leave-one-out error satisfies
$e_j(\varepsilon) = c_j / (\mathsf{K}_\varepsilon^{-1})_{jj}$, where $\boldsymbol{c} =
\mathsf{K}_\varepsilon^{-1} \boldsymbol{f}$. -/
theorem rippa_loocvError_eq {V : Type*} {n : ℕ} {κ : V → V → ℝ}
    (hκ : ∀ a b, κ a b = κ b a) {x : Fin (n + 1) → V}
    (hK : (rbfCollocationMatrix κ x).PosDef) (f : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    loocvError κ x f j = rbfInterpCoeffs κ x f j / (rbfCollocationMatrix κ x)⁻¹ j j := by
  let w : Fin (n + 1) → ℝ :=
    fun k ↦ if hk : k = j then 0 else partialInterpolantCoeffs κ x f j ⟨k, hk⟩
  have hmul_eval : ∀ i : Fin (n + 1),
      (rbfCollocationMatrix κ x *ᵥ w) i = partialInterpolant κ x f j (x i) := by
    intro i
    rw [Matrix.mulVec, dotProduct, partialInterpolant_apply,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hdiag : rbfCollocationMatrix κ x i j * w j = 0 := by
      simp [w]
    rw [hdiag, zero_add, ← Finset.sum_coe_sort (Finset.univ.erase j)]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun k ↦ by simp) _ _ fun k ↦ ?_
    have hk : k.1 ≠ j := (Finset.mem_erase.mp k.2).1
    change rbfCollocationMatrix κ x i k.1 * w k.1 =
      partialInterpolantCoeffs κ x f j ⟨k.1, hk⟩ * κ (x i) (x k.1)
    dsimp only [w]
    split_ifs with h
    · exact (hk h).elim
    · rw [rbfCollocationMatrix_apply, mul_comm]
  have hKw : rbfCollocationMatrix κ x *ᵥ w =
      f - loocvError κ x f j • Pi.single j (1 : ℝ) := by
    ext i
    rw [hmul_eval i]
    by_cases hi : i = j
    · subst hi
      simp [loocvError_apply]
    · rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hi, mul_zero, sub_zero]
      exact partialInterpolant_apply_ne hκ hK f hi
  have hinv : w =
      rbfInterpCoeffs κ x f -
        loocvError κ x f j • ((rbfCollocationMatrix κ x)⁻¹ *ᵥ Pi.single j (1 : ℝ)) := by
    calc w = ((rbfCollocationMatrix κ x)⁻¹ * rbfCollocationMatrix κ x) *ᵥ w := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit),
            Matrix.one_mulVec]
      _ = (rbfCollocationMatrix κ x)⁻¹ *ᵥ (rbfCollocationMatrix κ x *ᵥ w) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = (rbfCollocationMatrix κ x)⁻¹ *ᵥ (f - loocvError κ x f j • Pi.single j (1 : ℝ)) := by
          rw [hKw]
      _ = rbfInterpCoeffs κ x f -
            loocvError κ x f j • ((rbfCollocationMatrix κ x)⁻¹ *ᵥ Pi.single j (1 : ℝ)) := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, rbfInterpCoeffs_def]
  have hj := congrFun hinv j
  have hwj : w j = 0 := by simp [w]
  have hcolj : ((rbfCollocationMatrix κ x)⁻¹ *ᵥ Pi.single j (1 : ℝ)) j =
      (rbfCollocationMatrix κ x)⁻¹ j j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hwj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcolj] at hj
  have hmul : loocvError κ x f j * (rbfCollocationMatrix κ x)⁻¹ j j = rbfInterpCoeffs κ x f j := by
    linarith [hj]
  exact eq_div_of_mul_eq (inv_diag_ne_zero_of_posDef hK j) hmul

/-- **Rippa's closed-form LOOCV formula for strictly positive-definite kernels**: for a strictly
positive-definite kernel $\kappa$ and pairwise distinct nodes $x_0, \dots, x_n$, the $j$-th
LOOCV error equals $c_j / (\mathsf{K}_\varepsilon^{-1})_{jj}$. -/
theorem rippa_loocvError_eq_of_spd {V : Type*} {n : ℕ} {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin (n + 1) → V} (hx : Function.Injective x)
    (f : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    loocvError κ x f j = rbfInterpCoeffs κ x f j / (rbfCollocationMatrix κ x)⁻¹ j j :=
  rippa_loocvError_eq hκ.symm (posDef_rbfCollocationMatrix hκ hx) f j

/-- In the square interpolation case $m = n$ and $\tilde{x} = x$ of least-squares RBF
approximation, Rippa's closed-form formula holds with the least-squares coefficient vector
`rbfApproxCoeffs κ x x f`. -/
theorem rippa_loocvError_eq_of_rbfApproxCoeffs {V : Type*} {n : ℕ} {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin (n + 1) → V} (hx : Function.Injective x)
    (f : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    loocvError κ x f j = rbfApproxCoeffs κ x x f j / (rbfCollocationMatrix κ x)⁻¹ j j := by
  rw [rbfApproxCoeffs_self hκ hx f]
  exact rippa_loocvError_eq_of_spd hκ hx f j

end RippaFormula

/-! ### 3. LOOCV Cost Functional -/

section LOOCVCost

/-- Leave-one-out cross-validation $\ell^\infty$ cost functional
$Er(\varepsilon) = \max_{0 \le j \le n} |e_j(\varepsilon)|$. -/
noncomputable def loocvCost {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ |loocvError κ x f j|

/-- Definitional unfolding of `loocvCost`. -/
theorem loocvCost_def {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) :
    loocvCost κ x f =
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ |loocvError κ x f j| := by
  rfl

/-- Evaluation of `loocvCost` as a finite supremum of absolute LOOCV errors. -/
@[simp, grind =]
theorem loocvCost_apply {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) :
    loocvCost κ x f =
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ |loocvError κ x f j| := by
  rfl

/-- Rippa's closed-form LOOCV $\ell^\infty$ cost functional
$\max_{0 \le j \le n} |c_j / (\mathsf{K}_\varepsilon^{-1})_{jj}|$. -/
noncomputable def rippaCost {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦
    |rbfInterpCoeffs κ x f j / (rbfCollocationMatrix κ x)⁻¹ j j|

/-- Definitional unfolding of `rippaCost`. -/
theorem rippaCost_def {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) :
    rippaCost κ x f = Finset.univ.sup' Finset.univ_nonempty fun j ↦
      |rbfInterpCoeffs κ x f j / (rbfCollocationMatrix κ x)⁻¹ j j| := by
  rfl

/-- Evaluation of `rippaCost` as a finite supremum of Rippa ratios. -/
@[simp, grind =]
theorem rippaCost_apply {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) :
    rippaCost κ x f = Finset.univ.sup' Finset.univ_nonempty fun j ↦
      |rbfInterpCoeffs κ x f j / (rbfCollocationMatrix κ x)⁻¹ j j| := by
  rfl

/-- Equivalence between the direct LOOCV cost functional `loocvCost` and Rippa's closed-form cost
functional `rippaCost` whenever $\kappa$ is symmetric and $\mathsf{K}_\varepsilon$ is positive
definite. -/
theorem loocvCost_eq_rippaCost {V : Type*} {n : ℕ} {κ : V → V → ℝ}
    (hκ : ∀ a b, κ a b = κ b a) {x : Fin (n + 1) → V}
    (hK : (rbfCollocationMatrix κ x).PosDef) (f : Fin (n + 1) → ℝ) :
    loocvCost κ x f = rippaCost κ x f := by
  rw [loocvCost_def, rippaCost_def]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _hj ↦ ?_
  rw [rippa_loocvError_eq hκ hK f j]

/-- Equivalence between `loocvCost` and `rippaCost` for a strictly positive-definite kernel at
pairwise distinct nodes. -/
theorem loocvCost_eq_rippaCost_of_spd {V : Type*} {n : ℕ} {κ : V → V → ℝ}
    (hκ : Matrix.IsStrictlyPosDefKernel κ) {x : Fin (n + 1) → V} (hx : Function.Injective x)
    (f : Fin (n + 1) → ℝ) :
    loocvCost κ x f = rippaCost κ x f :=
  loocvCost_eq_rippaCost hκ.symm (posDef_rbfCollocationMatrix hκ hx) f

/-- Every individual absolute LOOCV error $|e_j|$ is bounded above by `loocvCost κ x f`. -/
theorem abs_loocvError_le_loocvCost {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    |loocvError κ x f j| ≤ loocvCost κ x f := by
  rw [loocvCost_def]
  exact Finset.le_sup' (fun k ↦ |loocvError κ x f k|) (Finset.mem_univ j)

/-- Nonnegativity of the LOOCV cost functional `loocvCost κ x f`. -/
theorem loocvCost_nonneg {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) :
    0 ≤ loocvCost κ x f :=
  (abs_nonneg (loocvError κ x f 0)).trans (abs_loocvError_le_loocvCost κ x f 0)

/-- Upper-bound characterization of `loocvCost κ x f`. -/
theorem loocvCost_le_iff {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) {M : ℝ} :
    loocvCost κ x f ≤ M ↔ ∀ j : Fin (n + 1), |loocvError κ x f j| ≤ M := by
  rw [loocvCost_def, Finset.sup'_le_iff]
  simp

/-- The LOOCV cost vanishes if and only if every leave-one-out error $e_j$ is zero. -/
theorem loocvCost_eq_zero_iff {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) :
    loocvCost κ x f = 0 ↔ ∀ j : Fin (n + 1), loocvError κ x f j = 0 := by
  rw [le_antisymm_iff, and_iff_left (loocvCost_nonneg κ x f), loocvCost_le_iff]
  simp

/-- Identification of `loocvCost κ x f` with the $\ell^\infty$ norm
$\|\boldsymbol{e}\|_\infty$ of the LOOCV error vector. -/
theorem loocvCost_eq_norm_toLp_top {V : Type*} {n : ℕ} (κ : V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) :
    loocvCost κ x f = ‖WithLp.toLp ⊤ (loocvError κ x f)‖ := by
  rw [loocvCost_def, PiLp.norm_eq_ciSup, Finset.sup'_univ_eq_ciSup]
  rfl

end LOOCVCost

/-! ### 4. Equally Spaced Shape-Parameter Grid and Discrete Minimizer -/

section ShapeParameterGrid

/-- Finite grid of `M + 1` equally spaced positive shape-parameter candidates in
$(0, \varepsilon_{\max}]$, defined by $\varepsilon_k = (k + 1) \frac{\varepsilon_{\max}}{M + 1}$
for $k \in \{0, \dots, M\}$. -/
noncomputable def equallySpacedShapeGrid (εMax : ℝ) (M : ℕ) (k : Fin (M + 1)) : ℝ :=
  ((k.1 + 1 : ℕ) : ℝ) * (εMax / ((M + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `equallySpacedShapeGrid`. -/
theorem equallySpacedShapeGrid_def (εMax : ℝ) (M : ℕ) :
    equallySpacedShapeGrid εMax M = fun k : Fin (M + 1) ↦
      ((k.1 + 1 : ℕ) : ℝ) * (εMax / ((M + 1 : ℕ) : ℝ)) := by
  rfl

/-- Pointwise evaluation of `equallySpacedShapeGrid`. -/
@[simp, grind =]
theorem equallySpacedShapeGrid_apply (εMax : ℝ) (M : ℕ) (k : Fin (M + 1)) :
    equallySpacedShapeGrid εMax M k =
      ((k.1 + 1 : ℕ) : ℝ) * (εMax / ((M + 1 : ℕ) : ℝ)) := by
  rfl

/-- Every candidate parameter on `equallySpacedShapeGrid εMax M` is strictly positive whenever
$\varepsilon_{\max} > 0$. -/
theorem equallySpacedShapeGrid_pos {εMax : ℝ} (hε : 0 < εMax) (M : ℕ) (k : Fin (M + 1)) :
    0 < equallySpacedShapeGrid εMax M k := by
  rw [equallySpacedShapeGrid_apply]
  exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos k.1))
    (div_pos hε (Nat.cast_pos.mpr (Nat.succ_pos M)))

/-- Every candidate parameter on `equallySpacedShapeGrid εMax M` satisfies
$\varepsilon_k \le \varepsilon_{\max}$ whenever $\varepsilon_{\max} \ge 0$. -/
theorem equallySpacedShapeGrid_le {εMax : ℝ} (hε : 0 ≤ εMax) (M : ℕ) (k : Fin (M + 1)) :
    equallySpacedShapeGrid εMax M k ≤ εMax := by
  rw [equallySpacedShapeGrid_apply]
  have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos M)
  have hk : ((k.1 + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.succ_le_of_lt k.isLt)
  calc ((k.1 + 1 : ℕ) : ℝ) * (εMax / ((M + 1 : ℕ) : ℝ))
      ≤ ((M + 1 : ℕ) : ℝ) * (εMax / ((M + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hk (div_nonneg hε hMpos.le)
    _ = εMax := mul_div_cancel₀ εMax hMpos.ne'

/-- The final grid point `Fin.last M` of `equallySpacedShapeGrid εMax M` equals
$\varepsilon_{\max}$. -/
theorem equallySpacedShapeGrid_last (εMax : ℝ) (M : ℕ) :
    equallySpacedShapeGrid εMax M (Fin.last M) = εMax := by
  rw [equallySpacedShapeGrid_apply, Fin.val_last]
  have hMne : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
  exact mul_div_cancel₀ εMax hMne

/-- Strict monotonicity of `equallySpacedShapeGrid εMax M` whenever $\varepsilon_{\max} > 0$. -/
theorem strictMono_equallySpacedShapeGrid {εMax : ℝ} (hε : 0 < εMax) (M : ℕ) :
    StrictMono (equallySpacedShapeGrid εMax M) := by
  intro a b hab
  rw [equallySpacedShapeGrid_apply, equallySpacedShapeGrid_apply]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.succ_lt_succ hab))
    (div_pos hε (Nat.cast_pos.mpr (Nat.succ_pos M)))

/-- Injectivity of `equallySpacedShapeGrid εMax M` whenever $\varepsilon_{\max} \ne 0$. -/
theorem injective_equallySpacedShapeGrid_of_ne_zero {εMax : ℝ} (hε : εMax ≠ 0) (M : ℕ) :
    Function.Injective (equallySpacedShapeGrid εMax M) := by
  intro a b hab
  rw [equallySpacedShapeGrid_apply, equallySpacedShapeGrid_apply] at hab
  have hstep : εMax / ((M + 1 : ℕ) : ℝ) ≠ 0 :=
    div_ne_zero hε (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M))
  have hcast : ((a.1 + 1 : ℕ) : ℝ) = ((b.1 + 1 : ℕ) : ℝ) := mul_right_cancel₀ hstep hab
  exact Fin.ext (Nat.succ.inj (Nat.cast_injective hcast))

/-- Injectivity of `equallySpacedShapeGrid εMax M` whenever $\varepsilon_{\max} > 0$. -/
theorem injective_equallySpacedShapeGrid {εMax : ℝ} (hε : 0 < εMax) (M : ℕ) :
    Function.Injective (equallySpacedShapeGrid εMax M) :=
  (strictMono_equallySpacedShapeGrid hε M).injective

/-- Existence of a discrete grid minimizer for the LOOCV cost functional over any finite
nonempty shape-parameter grid `grid : Fin (M + 1) → ℝ`. -/
theorem exists_loocv_grid_minimizer {V : Type*} {n M : ℕ} (κ : ℝ → V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) (grid : Fin (M + 1) → ℝ) :
    ∃ kStar : Fin (M + 1), ∀ k : Fin (M + 1),
      loocvCost (κ (grid kStar)) x f ≤ loocvCost (κ (grid k)) x f := by
  obtain ⟨kStar, _hkStar, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun k : Fin (M + 1) ↦ loocvCost (κ (grid k)) x f) Finset.univ_nonempty
  exact ⟨kStar, fun k ↦ hmin k (Finset.mem_univ k)⟩

/-- Existence of a simultaneous discrete grid minimizer for Rippa's closed-form cost functional
`rippaCost` and the direct LOOCV cost functional `loocvCost` when every grid parameter produces a
symmetric kernel with positive-definite collocation matrix. -/
theorem exists_rippa_grid_minimizer {V : Type*} {n M : ℕ} (κ : ℝ → V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) (grid : Fin (M + 1) → ℝ)
    (hκ : ∀ k : Fin (M + 1), ∀ a b, κ (grid k) a b = κ (grid k) b a)
    (hK : ∀ k : Fin (M + 1), (rbfCollocationMatrix (κ (grid k)) x).PosDef) :
    ∃ kStar : Fin (M + 1),
      (∀ k : Fin (M + 1), rippaCost (κ (grid kStar)) x f ≤ rippaCost (κ (grid k)) x f) ∧
      (∀ k : Fin (M + 1), loocvCost (κ (grid kStar)) x f ≤ loocvCost (κ (grid k)) x f) ∧
      loocvCost (κ (grid kStar)) x f = rippaCost (κ (grid kStar)) x f := by
  obtain ⟨kStar, hkStar⟩ := exists_loocv_grid_minimizer κ x f grid
  refine ⟨kStar, fun k ↦ ?_, hkStar, loocvCost_eq_rippaCost (hκ kStar) (hK kStar) f⟩
  rw [← loocvCost_eq_rippaCost (hκ kStar) (hK kStar) f,
    ← loocvCost_eq_rippaCost (hκ k) (hK k) f]
  exact hkStar k

/-- Existence of a simultaneous discrete grid minimizer for `rippaCost` and `loocvCost` when
every grid parameter yields a strictly positive-definite kernel and `x` is injective. -/
theorem exists_rippa_grid_minimizer_of_spd {V : Type*} {n M : ℕ} (κ : ℝ → V → V → ℝ)
    (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ) (grid : Fin (M + 1) → ℝ)
    (hκ : ∀ k : Fin (M + 1), Matrix.IsStrictlyPosDefKernel (κ (grid k)))
    (hx : Function.Injective x) :
    ∃ kStar : Fin (M + 1),
      (∀ k : Fin (M + 1), rippaCost (κ (grid kStar)) x f ≤ rippaCost (κ (grid k)) x f) ∧
      (∀ k : Fin (M + 1), loocvCost (κ (grid kStar)) x f ≤ loocvCost (κ (grid k)) x f) ∧
      loocvCost (κ (grid kStar)) x f = rippaCost (κ (grid kStar)) x f :=
  exists_rippa_grid_minimizer κ x f grid (fun k ↦ (hκ k).symm)
    (fun k ↦ posDef_rbfCollocationMatrix (hκ k) hx)

/-- Existence of a simultaneous discrete minimizer of `rippaCost` and `loocvCost` over the equally
spaced shape-parameter grid `equallySpacedShapeGrid εMax M` in $(0, \varepsilon_{\max}]$. -/
theorem exists_equallySpacedShapeGrid_rippa_minimizer {V : Type*} {n : ℕ}
    (κ : ℝ → V → V → ℝ) (x : Fin (n + 1) → V) (f : Fin (n + 1) → ℝ)
    {εMax : ℝ} (hε : 0 < εMax) (M : ℕ)
    (hκ : ∀ ε > 0, Matrix.IsStrictlyPosDefKernel (κ ε))
    (hx : Function.Injective x) :
    ∃ kStar : Fin (M + 1),
      (∀ k : Fin (M + 1),
        rippaCost (κ (equallySpacedShapeGrid εMax M kStar)) x f ≤
          rippaCost (κ (equallySpacedShapeGrid εMax M k)) x f) ∧
      (∀ k : Fin (M + 1),
        loocvCost (κ (equallySpacedShapeGrid εMax M kStar)) x f ≤
          loocvCost (κ (equallySpacedShapeGrid εMax M k)) x f) ∧
      loocvCost (κ (equallySpacedShapeGrid εMax M kStar)) x f =
        rippaCost (κ (equallySpacedShapeGrid εMax M kStar)) x f :=
  exists_rippa_grid_minimizer_of_spd κ x f (equallySpacedShapeGrid εMax M)
    (fun k ↦ hκ _ (equallySpacedShapeGrid_pos hε M k)) hx

end ShapeParameterGrid

/-! ### 5. Benchmark Non-Vacuity Witness on Euclidean Domains -/

section BenchmarkWitnesses

/-- Concrete non-vacuity witness on $\mathbb{R}^2$: for three non-collinear points
$x_0 = (0, 0)$, $x_1 = (1, 0)$, $x_2 = (0, 1)$ in $\mathbb{R}^2$ and the Matérn-$C^2$ radial
kernel at shape parameter $\varepsilon = 1$, the points are affinely independent (hence
non-collinear and pairwise distinct), the $3 \times 3$ collocation matrix and all three $2 \times 2$
leave-one-out submatrices are positive definite, every diagonal entry of $\mathsf{K}_1^{-1}$ is
strictly positive, Rippa's closed-form identity $e_j(1) = c_j / (\mathsf{K}_1^{-1})_{jj}$ and cost
equivalence hold for every data vector $f : \mathrm{Fin}\,3 \to \mathbb{R}$, and a simultaneous
discrete grid minimizer exists on the 500-point equally spaced grid in $(0, 20]$. -/
theorem exists_nontrivial_rippa_loocv_witness :
    let V := EuclideanSpace ℝ (Fin 2)
    let κGrid : ℝ → V → V → ℝ := fun ε ↦ radialKernel (RadialBasis.maternC2Profile 1) ε
    let κ : V → V → ℝ := κGrid 1
    let x : Fin 3 → V := ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    let grid : Fin 500 → ℝ := equallySpacedShapeGrid 20 499
    AffineIndependent ℝ x ∧
      ¬ Collinear ℝ (Set.range x) ∧
      Function.Injective x ∧
      (rbfCollocationMatrix κ x).PosDef ∧
      (∀ j : Fin 3, (loocvSubmatrix (rbfCollocationMatrix κ x) j).PosDef) ∧
      (∀ j : Fin 3, 0 < (rbfCollocationMatrix κ x)⁻¹ j j) ∧
      (∀ (f : Fin 3 → ℝ) (i j : Fin 3), i ≠ j → partialInterpolant κ x f j (x i) = f i) ∧
      (∀ (f : Fin 3 → ℝ) (j : Fin 3),
        loocvError κ x f j = rbfInterpCoeffs κ x f j / (rbfCollocationMatrix κ x)⁻¹ j j) ∧
      (∀ f : Fin 3 → ℝ, loocvCost κ x f = rippaCost κ x f) ∧
      (∀ f : Fin 3 → ℝ, ∃ kStar : Fin 500,
        (∀ k : Fin 500, rippaCost (κGrid (grid kStar)) x f ≤ rippaCost (κGrid (grid k)) x f) ∧
        (∀ k : Fin 500, loocvCost (κGrid (grid kStar)) x f ≤ loocvCost (κGrid (grid k)) x f) ∧
        loocvCost (κGrid (grid kStar)) x f = rippaCost (κGrid (grid kStar)) x f) := by
  intro V κGrid κ x grid
  have hAff : AffineIndependent ℝ x := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ x 0]
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    let e : Fin 2 ≃ {k : Fin 3 // k ≠ 0} :=
      { toFun := fun m ↦ ⟨m.succ, Fin.succ_ne_zero m⟩
        invFun := fun k ↦ k.1.pred k.2
        left_inv := fun m ↦ Fin.pred_succ m
        right_inv := fun k ↦ Subtype.ext (Fin.succ_pred k.1 k.2) }
    have hg' : g ⟨1, by decide⟩ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        g ⟨2, by decide⟩ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = 0 := by
      have hsum := (Fintype.sum_equiv e
        (fun m : Fin 2 ↦ g (e m) • (x (e m).1 -ᵥ x 0))
        (fun k : {k : Fin 3 // k ≠ 0} ↦ g k • (x k.1 -ᵥ x 0))
        (fun _m ↦ rfl)).trans hg
      rw [Fin.sum_univ_two] at hsum
      simpa [e, x, vsub_eq_sub] using hsum
    have hg1 : g ⟨1, by decide⟩ = 0 := by
      have h0 := congrArg (fun v : V ↦ v 0) hg'
      simpa using h0
    have hg2 : g ⟨2, by decide⟩ = 0 := by
      have h1 := congrArg (fun v : V ↦ v 1) hg'
      simpa using h1
    rcases i with ⟨k, hk⟩
    fin_cases k
    · exact (hk rfl).elim
    · exact hg1
    · exact hg2
  have hNotCollinear : ¬ Collinear ℝ (Set.range x) :=
    affineIndependent_iff_not_collinear.mp hAff
  have hx : Function.Injective x := hAff.injective
  have hκ : Matrix.IsStrictlyPosDefKernel κ :=
    isStrictlyPosDefKernel_radialKernel_maternC2 one_pos
  have hK : (rbfCollocationMatrix κ x).PosDef :=
    posDef_rbfCollocationMatrix hκ hx
  refine ⟨hAff, hNotCollinear, hx, hK,
    fun j ↦ posDef_loocvSubmatrix hK j,
    fun j ↦ inv_diag_pos_of_posDef hK j,
    fun f i j hi ↦ partialInterpolant_apply_ne_of_spd hκ hx f hi,
    fun f j ↦ rippa_loocvError_eq_of_spd hκ hx f j,
    fun f ↦ loocvCost_eq_rippaCost_of_spd hκ hx f,
    fun f ↦ exists_equallySpacedShapeGrid_rippa_minimizer κGrid x f (by norm_num) 499
      (fun _ε hε ↦ isStrictlyPosDefKernel_radialKernel_maternC2 hε) hx⟩

end BenchmarkWitnesses

end Papers.arxiv_2311_04311
