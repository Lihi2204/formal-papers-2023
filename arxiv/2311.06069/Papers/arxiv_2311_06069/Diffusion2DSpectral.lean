module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Briant, Paul Mycek, Mayeul
   Destouches, Olivier Goux, Serge Gratton, Selime Gürol, Ehouarn Simon, Anthony T. Weaver, "A
   filtered multilevel Monte Carlo method for estimating the expectation of cell-centered
   discretized random fields", arXiv:2311.06069, https://arxiv.org/abs/2311.06069, DOI:
   https://doi.org/10.1615/Int.J.UncertaintyQuantification.2025057754. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2311_06069.CostAndSpectral1D
public import Papers.arxiv_2311_06069.ShapiroAndSpectralWitnesses

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# 2D Staggered Discretization, Kronecker Operators, and 2D Spectral Variance (Section 4.3)

Formalization of Section 4.3 and Figure `\label{fig:2d_discr}` of
Briant et al. (`arXiv:2311.06069`):
- Cartesian indexing `cartesianIndexEquiv`, cell centers `cellCenter2D` on `(0, 2) × (0, 1)`,
  staggered vertical/horizontal edge centers `edgeXCenter2D` / `edgeYCenter2D`, two-point
  length-scale restriction `restrictEdgeX2D` / `restrictEdgeY2D` with midpoint identities, and
  heterogeneous diagonal diffusivity tensor `diffusionTensor2D`.
- 2D Kronecker Gram matrices (`gram2D`, `gram2DFlat`), Kronecker prolongation, restriction, and
  Shapiro filters (`prolongation2D`, `restriction2D`, `shapiroFilter2D`,
  `filteredProlongation2D`, `filteredRestriction2D`), Gram preservation, symmetry, and
  2D Hartley diagonalization (`hartleyMatrix2D`, `hartleyMatrix2DFlat`,
  `reorderedHartleyMatrix2DFlat`).
- 2D spectral variance `spectralVariance2DExact` (`2 n_L^{-2}`) vs. `spectralVariance2DPaper`
  (`4 n_L^{-2}`), rectangular cumulative spectral variance `cumulativeSpectralVariance2D`, Parseval
  identity `sum_spectralVariance2D_eq`, explicit counterexample
  `spectralVariance2DPaper_counterexample`, and a `4 × 2` (`mx = 2, my = 1`) 2D witness.

## Source correspondence

- `body-final.tex`, Section 4.3:
  - `\label{eq:2d_diffusion_tensor_field}`: `diffusionTensor2D`, `diffusionTensor2D_posDef`.
  - `\label{fig:2d_discr}` (`fig-discr.tex`): `cartesianIndexEquiv`,
    `cellCenter2D`, `edgeXCenter2D`, `edgeYCenter2D`, `restrictEdgeX2D`, `restrictEdgeY2D`,
    `edgeXCenter2D_midpoint`, `edgeYCenter2D_midpoint`, `cellCenter2D_coarse_eq_centroid`.
  - `\label{eq:prop_restr_prolong}`, Kronecker operators: `gram2D`, `gram2DFlat`,
    `prolongation2D`, `restriction2D`, `shapiroFilter2D`, `filteredProlongation2D`,
    `filteredRestriction2D`, `transpose_prolongation2D_mul_gram2D_mul`, `shapiroFilter2D_isSymm`,
    `shapiroFilter2D_mul_hartleyMatrix2D`, `hartleyMatrix2D_orthog`,
    `reorderedHartleyMatrix2DFlat_mul_transpose`.
  - `\label{eq:2D_spectral_var_field}`, line 1427: `spectralVariance2DExact`,
    `spectralVariance2DPaper`, `cumulativeSpectralVariance2D`, `sum_spectralVariance2D_eq`,
    `cumulativeSpectralVariance2D_last_eq_sum`, `cumulativeSpectralVariance2D_exact_last`,
    `spectralVariance2DPaper_counterexample`, `twoDim_diffusion_spectral_witness`.

## Formalization Notes

- In `\label{eq:2D_spectral_var_field}` (`body-final.tex`, lines 1374–1381), the 2D spectral
  variance $\nu_k$ is defined with prefactor $4 n_L^{-2}$ for $\mathbf{W}_L = 2 n_L^{-1}
  \mathbf{I}_{n_L}$ and $\mathbf{H}_L \mathbf{H}_L^\top = n_L \mathbf{I}_{n_L}$, which yields
  $\sum_{k=0}^{n_L - 1} \nu_k = \nu^{\mathrm{cml}}_{n_L^y - 1} =
  2\mathcal{V}(\hat{\boldsymbol{\theta}}_L)$ (`spectralVariance2DPaper_counterexample`). The
  repaired prefactor $2 n_L^{-2}$ (`spectralVariance2DExact`) restores exact equality with
  $\mathcal{V}(\hat{\boldsymbol{\theta}}_L)$ (`sum_spectralVariance2D_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2311_06069

open scoped Matrix Kronecker BigOperators ENNReal NNReal ProbabilityTheory
open Matrix MeasureTheory Finset

/-! ### Cartesian Indexing, Staggered Grids (`fig:2d_discr`), and Diffusivity Tensor -/

section StaggeredGrid2D

/-- Cartesian flattening `(i, j) ↦ j * nx + i` on a 2D grid of size `nx × ny`. -/
def cartesianIndexEquiv (nx ny : ℕ) : Fin nx × Fin ny ≃ Fin (ny * nx) :=
  (Equiv.prodComm (Fin nx) (Fin ny)).trans finProdFinEquiv

theorem cartesianIndexEquiv_def (nx ny : ℕ) :
    cartesianIndexEquiv nx ny = (Equiv.prodComm (Fin nx) (Fin ny)).trans finProdFinEquiv := rfl

@[simp] theorem cartesianIndexEquiv_val (nx ny : ℕ) (i : Fin nx) (j : Fin ny) :
    (cartesianIndexEquiv nx ny (i, j)).val = j.val * nx + i.val := by
  dsimp [cartesianIndexEquiv, finProdFinEquiv]; ring

theorem cartesianIndexEquiv_symm_val (nx ny : ℕ) (k : Fin (ny * nx)) :
    ((cartesianIndexEquiv nx ny).symm k).1.val = k.val % nx ∧
      ((cartesianIndexEquiv nx ny).symm k).2.val = k.val / nx := by
  rcases eq_or_ne nx 0 with rfl | hnx
  · exact absurd k.isLt (by simp)
  · rcases hsymm : (cartesianIndexEquiv nx ny).symm k with ⟨a, b⟩
    have hk : k.val = nx * b.val + a.val := by
      have h1 := congrArg (fun p ↦ (cartesianIndexEquiv nx ny p).val) hsymm
      rw [(cartesianIndexEquiv nx ny).apply_symm_apply, cartesianIndexEquiv_val,
        Nat.mul_comm b.val nx] at h1
      exact h1
    exact ⟨by rw [hk, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt],
      by rw [hk, Nat.mul_add_div (Nat.pos_of_ne_zero hnx), Nat.div_eq_of_lt a.isLt, add_zero]⟩

/-- Cell center `(x_i, y_j) = (2(i + 1/2)/nx, (j + 1/2)/ny)` on `(0, 2) × (0, 1)`. -/
noncomputable def cellCenter2D (nx ny : ℕ) (i : Fin nx) (j : Fin ny) : ℝ × ℝ :=
  (2 * ((i : ℝ) + 1 / 2) / nx, ((j : ℝ) + 1 / 2) / ny)

theorem cellCenter2D_def (nx ny : ℕ) (i : Fin nx) (j : Fin ny) :
    cellCenter2D nx ny i j = (2 * ((i : ℝ) + 1 / 2) / nx, ((j : ℝ) + 1 / 2) / ny) := rfl

@[simp, grind =] theorem cellCenter2D_apply (nx ny : ℕ) (i : Fin nx) (j : Fin ny) :
    cellCenter2D nx ny i j = (2 * ((i : ℝ) + 1 / 2) / nx, ((j : ℝ) + 1 / 2) / ny) := rfl

theorem cellCenter2D_mem_Ioo {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny) (i : Fin nx) (j : Fin ny) :
    cellCenter2D nx ny i j ∈ Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioo (0 : ℝ) 1 := by
  have hnxR : (0 : ℝ) < nx := Nat.cast_pos.mpr hnx
  have hnyR : (0 : ℝ) < ny := Nat.cast_pos.mpr hny
  have hiR : (i : ℝ) + 1 ≤ nx := by exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hjR : (j : ℝ) + 1 ≤ ny := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  refine ⟨⟨div_pos (by positivity) hnxR, (div_lt_iff₀ hnxR).mpr (by linarith)⟩,
    ⟨div_pos (by positivity) hnyR, (div_lt_one hnyR).mpr (by linarith)⟩⟩

theorem cellCenter2D_injective {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny) :
    Function.Injective (fun p : Fin nx × Fin ny ↦ cellCenter2D nx ny p.1 p.2) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hnxR : (nx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnx.ne'
  have hnyR : (ny : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hny.ne'
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [cellCenter2D_apply] at hx hy
  have hi : (i₁ : ℝ) = (i₂ : ℝ) := by
    have := (div_left_inj₀ hnxR).mp hx
    linarith
  have hj : (j₁ : ℝ) = (j₂ : ℝ) := by
    have := (div_left_inj₀ hnyR).mp hy
    linarith
  exact Prod.ext (Fin.ext (by exact_mod_cast hi)) (Fin.ext (by exact_mod_cast hj))

/-- Coarse cell center is the centroid of its four nested fine cell centers. -/
theorem cellCenter2D_coarse_eq_centroid {mx my : ℕ} (hmx : 0 < mx) (hmy : 0 < my)
    (i : Fin mx) (j : Fin my) :
    ((1 / 4 : ℝ) •
      (cellCenter2D (2 * mx) (2 * my) ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ +
       cellCenter2D (2 * mx) (2 * my) ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ +
       cellCenter2D (2 * mx) (2 * my) ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ +
       cellCenter2D (2 * mx) (2 * my) ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩)) =
      cellCenter2D mx my i j := by
  have hmxR : (mx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmx.ne'
  have hmyR : (my : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmy.ne'
  ext <;> simp [cellCenter2D_apply] <;> field_simp [hmxR, hmyR] <;> ring

/-- Vertical-edge center for `D11` on `(0, 2) × (0, 1)`: `(2i/nx, (j + 1/2)/ny)`. -/
noncomputable def edgeXCenter2D (nx ny : ℕ) (i : Fin (nx + 1)) (j : Fin ny) : ℝ × ℝ :=
  (2 * (i : ℝ) / nx, ((j : ℝ) + 1 / 2) / ny)

theorem edgeXCenter2D_def (nx ny : ℕ) (i : Fin (nx + 1)) (j : Fin ny) :
    edgeXCenter2D nx ny i j = (2 * (i : ℝ) / nx, ((j : ℝ) + 1 / 2) / ny) := rfl

@[simp, grind =] theorem edgeXCenter2D_apply (nx ny : ℕ) (i : Fin (nx + 1)) (j : Fin ny) :
    edgeXCenter2D nx ny i j = (2 * (i : ℝ) / nx, ((j : ℝ) + 1 / 2) / ny) := rfl

/-- Horizontal-edge center for `D22` on `(0, 2) × (0, 1)`: `(2(i + 1/2)/nx, j/ny)`. -/
noncomputable def edgeYCenter2D (nx ny : ℕ) (i : Fin nx) (j : Fin (ny + 1)) : ℝ × ℝ :=
  (2 * ((i : ℝ) + 1 / 2) / nx, (j : ℝ) / ny)

theorem edgeYCenter2D_def (nx ny : ℕ) (i : Fin nx) (j : Fin (ny + 1)) :
    edgeYCenter2D nx ny i j = (2 * ((i : ℝ) + 1 / 2) / nx, (j : ℝ) / ny) := rfl

@[simp, grind =] theorem edgeYCenter2D_apply (nx ny : ℕ) (i : Fin nx) (j : Fin (ny + 1)) :
    edgeYCenter2D nx ny i j = (2 * ((i : ℝ) + 1 / 2) / nx, (j : ℝ) / ny) := rfl

/-- Coarse-grid restriction of vertical-edge field `D11` by averaging the two nearest vertical-edge
points along `y`. -/
noncomputable def restrictEdgeX2D (mx my : ℕ) (D11 : Fin (2 * mx + 1) → Fin (2 * my) → ℝ) :
    Fin (mx + 1) → Fin my → ℝ :=
  fun i j ↦ (D11 ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ +
    D11 ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩) / 2

theorem restrictEdgeX2D_def (mx my : ℕ) (D11 : Fin (2 * mx + 1) → Fin (2 * my) → ℝ)
    (i : Fin (mx + 1)) (j : Fin my) :
    restrictEdgeX2D mx my D11 i j = (D11 ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ +
      D11 ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩) / 2 := rfl

@[simp, grind =] theorem restrictEdgeX2D_apply (mx my : ℕ)
    (D11 : Fin (2 * mx + 1) → Fin (2 * my) → ℝ) (i : Fin (mx + 1)) (j : Fin my) :
    restrictEdgeX2D mx my D11 i j = (D11 ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ +
      D11 ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩) / 2 := rfl

theorem restrictEdgeX2D_const (mx my : ℕ) (c : ℝ) :
    restrictEdgeX2D mx my (fun _ _ ↦ c) = fun _ _ ↦ c := by
  ext i j; simp only [restrictEdgeX2D_apply]; ring

/-- Coarse-grid restriction of horizontal-edge field `D22` by averaging the two nearest
horizontal-edge points along `x`. -/
noncomputable def restrictEdgeY2D (mx my : ℕ) (D22 : Fin (2 * mx) → Fin (2 * my + 1) → ℝ) :
    Fin mx → Fin (my + 1) → ℝ :=
  fun i j ↦ (D22 ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ +
    D22 ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩) / 2

theorem restrictEdgeY2D_def (mx my : ℕ) (D22 : Fin (2 * mx) → Fin (2 * my + 1) → ℝ)
    (i : Fin mx) (j : Fin (my + 1)) :
    restrictEdgeY2D mx my D22 i j = (D22 ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ +
      D22 ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩) / 2 := rfl

@[simp, grind =] theorem restrictEdgeY2D_apply (mx my : ℕ)
    (D22 : Fin (2 * mx) → Fin (2 * my + 1) → ℝ) (i : Fin mx) (j : Fin (my + 1)) :
    restrictEdgeY2D mx my D22 i j = (D22 ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ +
      D22 ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩) / 2 := rfl

theorem restrictEdgeY2D_const (mx my : ℕ) (c : ℝ) :
    restrictEdgeY2D mx my (fun _ _ ↦ c) = fun _ _ ↦ c := by
  ext i j; simp only [restrictEdgeY2D_apply]; ring

/-- Each coarse `D11` edge center is the midpoint of its two averaged fine `D11` points. -/
theorem edgeXCenter2D_midpoint {mx my : ℕ} (hmx : 0 < mx) (hmy : 0 < my)
    (i : Fin (mx + 1)) (j : Fin my) :
    (1 / 2 : ℝ) •
      (edgeXCenter2D (2 * mx) (2 * my) ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ +
       edgeXCenter2D (2 * mx) (2 * my) ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩) =
      edgeXCenter2D mx my i j := by
  have hmxR : (mx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmx.ne'
  have hmyR : (my : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmy.ne'
  ext <;> simp [edgeXCenter2D_apply] <;> field_simp [hmxR, hmyR] <;> ring

/-- Each coarse `D22` edge center is the midpoint of its two averaged fine `D22` points. -/
theorem edgeYCenter2D_midpoint {mx my : ℕ} (hmx : 0 < mx) (hmy : 0 < my)
    (i : Fin mx) (j : Fin (my + 1)) :
    (1 / 2 : ℝ) •
      (edgeYCenter2D (2 * mx) (2 * my) ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ +
       edgeYCenter2D (2 * mx) (2 * my) ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩) =
      edgeYCenter2D mx my i j := by
  have hmxR : (mx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmx.ne'
  have hmyR : (my : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmy.ne'
  ext <;> simp [edgeYCenter2D_apply] <;> field_simp [hmxR, hmyR] <;> ring

/-- Heterogeneous 2D Matérn diffusivity tensor
`K = (2m - 4)⁻¹ * diag(D11^2, D22^2)` at a spatial location. -/
noncomputable def diffusionTensor2D (m : ℕ) (d11 d22 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![maternDiffusivityCoeff m 2 d11, maternDiffusivityCoeff m 2 d22]

theorem diffusionTensor2D_def (m : ℕ) (d11 d22 : ℝ) :
    diffusionTensor2D m d11 d22 =
      Matrix.diagonal ![maternDiffusivityCoeff m 2 d11, maternDiffusivityCoeff m 2 d22] := rfl

@[simp, grind =] theorem diffusionTensor2D_apply (m : ℕ) (d11 d22 : ℝ) (i j : Fin 2) :
    diffusionTensor2D m d11 d22 i j =
      if i = j then ![maternDiffusivityCoeff m 2 d11, maternDiffusivityCoeff m 2 d22] i else 0 :=
  Matrix.diagonal_apply _ i j

theorem diffusionTensor2D_isSymm (m : ℕ) (d11 d22 : ℝ) : (diffusionTensor2D m d11 d22).IsSymm :=
  Matrix.diagonal_transpose _

theorem diffusionTensor2D_posDef {m : ℕ} (hm : 2 < m) {d11 d22 : ℝ} (hd11 : d11 ≠ 0)
    (hd22 : d22 ≠ 0) : (diffusionTensor2D m d11 d22).PosDef := by
  have h1 : 0 < maternDiffusivityCoeff m 2 d11 :=
    maternDiffusivityCoeff_pos (by norm_num; exact_mod_cast hm) hd11
  have h2 : 0 < maternDiffusivityCoeff m 2 d22 :=
    maternDiffusivityCoeff_pos (by norm_num; exact_mod_cast hm) hd22
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (diffusionTensor2D_isSymm m d11 d22)) fun x hx ↦ ?_
  rw [show star x ⬝ᵥ (diffusionTensor2D m d11 d22 *ᵥ x) =
      maternDiffusivityCoeff m 2 d11 * x 0 ^ 2 + maternDiffusivityCoeff m 2 d22 * x 1 ^ 2 by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring]
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, x i ≠ 0 := by by_contra! h; exact hx (funext h)
  fin_cases i
  · exact add_pos_of_pos_of_nonneg (mul_pos h1 (sq_pos_of_ne_zero hi)) (by positivity)
  · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos h2 (sq_pos_of_ne_zero hi))

end StaggeredGrid2D

/-! ### 2D Kronecker Gram, Transfer, Filter, and Hartley Operators -/

section KroneckerOperators2D

/-- 2D Gram matrix `W = 2 (nx * ny)⁻¹ I` on `Fin nx × Fin ny` for `(0, 2) × (0, 1)`. -/
noncomputable def gram2D (nx ny : ℕ) : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  (2 * ((nx * ny : ℕ) : ℝ)⁻¹) • (1 : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ)

theorem gram2D_def (nx ny : ℕ) :
    gram2D nx ny =
      (2 * ((nx * ny : ℕ) : ℝ)⁻¹) • (1 : Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ) := rfl

theorem gram2D_eq_kronecker (nx ny : ℕ) :
    gram2D nx ny = (2 : ℝ) • (uniformGramMatrix nx ⊗ₖ uniformGramMatrix ny) := by
  rw [gram2D_def, uniformGramMatrix_def, uniformGramMatrix_def, Matrix.smul_kronecker,
    Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul, smul_smul, Nat.cast_mul, mul_inv]
  ring_nf

theorem posDef_gram2D {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny) : (gram2D nx ny).PosDef := by
  rw [gram2D_def]
  exact Matrix.PosDef.one.smul
    (mul_pos two_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos hnx hny))))

/-- Flattened 2D Gram matrix `W = 2 (ny * nx)⁻¹ I = 2 • uniformGramMatrix (ny * nx)`. -/
noncomputable def gram2DFlat (nx ny : ℕ) : Matrix (Fin (ny * nx)) (Fin (ny * nx)) ℝ :=
  (2 : ℝ) • uniformGramMatrix (ny * nx)

theorem gram2DFlat_def (nx ny : ℕ) :
    gram2DFlat nx ny = (2 : ℝ) • uniformGramMatrix (ny * nx) := rfl

theorem gram2DFlat_eq_smul_one (nx ny : ℕ) :
    gram2DFlat nx ny =
      (2 * ((ny * nx : ℕ) : ℝ)⁻¹) • (1 : Matrix (Fin (ny * nx)) (Fin (ny * nx)) ℝ) := by
  rw [gram2DFlat_def, uniformGramMatrix_def, smul_smul]

theorem gram2DFlat_eq_reindex_gram2D (nx ny : ℕ) :
    gram2DFlat nx ny =
      (gram2D nx ny).reindex (cartesianIndexEquiv nx ny) (cartesianIndexEquiv nx ny) := by
  ext i j
  simp only [gram2DFlat_eq_smul_one, Matrix.reindex_apply, Matrix.submatrix_apply, gram2D_def,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    (cartesianIndexEquiv nx ny).symm.injective.eq_iff, Nat.mul_comm nx ny]

theorem posDef_gram2DFlat {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny) :
    (gram2DFlat nx ny).PosDef := by
  have : NeZero (ny * nx) := ⟨(Nat.mul_pos hny hnx).ne'⟩
  rw [gram2DFlat_def]
  exact (posDef_uniformGramMatrix (ny * nx)).smul two_pos

/-- 2D Kronecker prolongation `P_2D = gridProlongation1D mx ⊗ₖ gridProlongation1D my`. -/
def prolongation2D (mx my : ℕ) : Matrix (Fin (2 * mx) × Fin (2 * my)) (Fin mx × Fin my) ℝ :=
  gridProlongation1D mx ⊗ₖ gridProlongation1D my

theorem prolongation2D_def (mx my : ℕ) :
    prolongation2D mx my = gridProlongation1D mx ⊗ₖ gridProlongation1D my := rfl

@[simp, grind =] theorem prolongation2D_apply (mx my : ℕ) (ix : Fin (2 * mx)) (iy : Fin (2 * my))
    (jx : Fin mx) (jy : Fin my) :
    prolongation2D mx my (ix, iy) (jx, jy) =
      gridProlongation1D mx ix jx * gridProlongation1D my iy jy := rfl

/-- 2D Kronecker restriction `R_2D = gridRestriction1D mx ⊗ₖ gridRestriction1D my`. -/
def restriction2D (mx my : ℕ) : Matrix (Fin mx × Fin my) (Fin (2 * mx) × Fin (2 * my)) ℝ :=
  gridRestriction1D mx ⊗ₖ gridRestriction1D my

theorem restriction2D_def (mx my : ℕ) :
    restriction2D mx my = gridRestriction1D mx ⊗ₖ gridRestriction1D my := rfl

@[simp, grind =] theorem restriction2D_apply (mx my : ℕ) (jx : Fin mx) (jy : Fin my)
    (ix : Fin (2 * mx)) (iy : Fin (2 * my)) :
    restriction2D mx my (jx, jy) (ix, iy) =
      gridRestriction1D mx jx ix * gridRestriction1D my jy iy := rfl

/-- 2D Kronecker second-order Shapiro filter `S_2D = shapiroFilter nx ⊗ₖ shapiroFilter ny`. -/
noncomputable def shapiroFilter2D (nx ny : ℕ) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  shapiroFilter nx ⊗ₖ shapiroFilter ny

theorem shapiroFilter2D_def (nx ny : ℕ) :
    shapiroFilter2D nx ny = shapiroFilter nx ⊗ₖ shapiroFilter ny := rfl

@[simp, grind =] theorem shapiroFilter2D_apply (nx ny : ℕ) (ix : Fin nx) (iy : Fin ny)
    (jx : Fin nx) (jy : Fin ny) :
    shapiroFilter2D nx ny (ix, iy) (jx, jy) = shapiroFilter nx ix jx * shapiroFilter ny iy jy := rfl

/-- 2D filtered Kronecker prolongation
`filteredGridProlongation1D mx ⊗ₖ filteredGridProlongation1D my`. -/
noncomputable def filteredProlongation2D (mx my : ℕ) :
    Matrix (Fin (2 * mx) × Fin (2 * my)) (Fin mx × Fin my) ℝ :=
  filteredGridProlongation1D mx ⊗ₖ filteredGridProlongation1D my

theorem filteredProlongation2D_def (mx my : ℕ) :
    filteredProlongation2D mx my =
      filteredGridProlongation1D mx ⊗ₖ filteredGridProlongation1D my := rfl

theorem filteredProlongation2D_eq_shapiroFilter2D_mul (mx my : ℕ) :
    filteredProlongation2D mx my = shapiroFilter2D (2 * mx) (2 * my) * prolongation2D mx my := by
  rw [filteredProlongation2D_def, shapiroFilter2D_def, prolongation2D_def,
    filteredGridProlongation1D_def, filteredGridProlongation1D_def, ← Matrix.mul_kronecker_mul]

/-- 2D filtered Kronecker restriction
`filteredGridRestriction1D mx ⊗ₖ filteredGridRestriction1D my`. -/
noncomputable def filteredRestriction2D (mx my : ℕ) :
    Matrix (Fin mx × Fin my) (Fin (2 * mx) × Fin (2 * my)) ℝ :=
  filteredGridRestriction1D mx ⊗ₖ filteredGridRestriction1D my

theorem filteredRestriction2D_def (mx my : ℕ) :
    filteredRestriction2D mx my =
      filteredGridRestriction1D mx ⊗ₖ filteredGridRestriction1D my := rfl

theorem filteredRestriction2D_eq_mul_shapiroFilter2D (mx my : ℕ) :
    filteredRestriction2D mx my = restriction2D mx my * shapiroFilter2D (2 * mx) (2 * my) := by
  rw [filteredRestriction2D_def, shapiroFilter2D_def, restriction2D_def,
    filteredGridRestriction1D_def, filteredGridRestriction1D_def, ← Matrix.mul_kronecker_mul]

theorem transpose_filteredProlongation2D (mx my : ℕ) :
    (filteredProlongation2D mx my)ᵀ = filteredRestriction2D mx my := by
  rw [filteredProlongation2D_def, ← Matrix.kroneckerMap_transpose,
    transpose_filteredGridProlongation1D, transpose_filteredGridProlongation1D,
    filteredRestriction2D_def]

/-- 2D Kronecker cell-centered Hartley matrix
`Matrix.cellHartleyMatrix nx ⊗ₖ Matrix.cellHartleyMatrix ny`. -/
noncomputable def hartleyMatrix2D (nx ny : ℕ) :
    Matrix (Fin nx × Fin ny) (Fin nx × Fin ny) ℝ :=
  Matrix.cellHartleyMatrix nx ⊗ₖ Matrix.cellHartleyMatrix ny

theorem hartleyMatrix2D_def (nx ny : ℕ) :
    hartleyMatrix2D nx ny = Matrix.cellHartleyMatrix nx ⊗ₖ Matrix.cellHartleyMatrix ny := rfl

@[simp, grind =] theorem hartleyMatrix2D_apply (nx ny : ℕ) (ix : Fin nx) (iy : Fin ny)
    (kx : Fin nx) (ky : Fin ny) :
    hartleyMatrix2D nx ny (ix, iy) (kx, ky) =
      Matrix.cellHartleyMatrix nx ix kx * Matrix.cellHartleyMatrix ny iy ky := rfl

/-- Flattened 2D Hartley matrix in Cartesian order `k = j * nx + i`. -/
noncomputable def hartleyMatrix2DFlat (nx ny : ℕ) :
    Matrix (Fin (ny * nx)) (Fin (ny * nx)) ℝ :=
  (hartleyMatrix2D nx ny).reindex (cartesianIndexEquiv nx ny) (cartesianIndexEquiv nx ny)

theorem hartleyMatrix2DFlat_def (nx ny : ℕ) :
    hartleyMatrix2DFlat nx ny =
      (hartleyMatrix2D nx ny).reindex (cartesianIndexEquiv nx ny) (cartesianIndexEquiv nx ny) := rfl

/-- Flattened frequency-reordered 2D Hartley matrix
`(Matrix.cellHartleyMatrix (2 * mx) * hartleyReorderMatrix mx) ⊗ₖ
  (Matrix.cellHartleyMatrix (2 * my) * hartleyReorderMatrix my)` in Cartesian order. -/
noncomputable def reorderedHartleyMatrix2DFlat (mx my : ℕ) :
    Matrix (Fin ((2 * my) * (2 * mx))) (Fin ((2 * my) * (2 * mx))) ℝ :=
  ((Matrix.cellHartleyMatrix (2 * mx) * hartleyReorderMatrix mx) ⊗ₖ
    (Matrix.cellHartleyMatrix (2 * my) * hartleyReorderMatrix my)).reindex
    (cartesianIndexEquiv (2 * mx) (2 * my)) (cartesianIndexEquiv (2 * mx) (2 * my))

theorem reorderedHartleyMatrix2DFlat_def (mx my : ℕ) :
    reorderedHartleyMatrix2DFlat mx my =
      ((Matrix.cellHartleyMatrix (2 * mx) * hartleyReorderMatrix mx) ⊗ₖ
        (Matrix.cellHartleyMatrix (2 * my) * hartleyReorderMatrix my)).reindex
        (cartesianIndexEquiv (2 * mx) (2 * my)) (cartesianIndexEquiv (2 * mx) (2 * my)) := rfl

/-- Adjoint, transfer orthogonality (`R_2D * P_2D = 4 • 1`), and Gram preservation
(`P_2Dᵀ * W_1 * P_2D = W_0`) for 2D Kronecker transfer operators. -/
theorem transpose_prolongation2D_mul_gram2D_mul (mx my : ℕ) :
    restriction2D mx my = (prolongation2D mx my)ᵀ ∧
      restriction2D mx my * prolongation2D mx my = (4 : ℝ) • 1 ∧
      (prolongation2D mx my)ᵀ * gram2D (2 * mx) (2 * my) * prolongation2D mx my =
        gram2D mx my := by
  have hR : restriction2D mx my = (prolongation2D mx my)ᵀ := by
    simp only [restriction2D_def, prolongation2D_def, ← Matrix.kroneckerMap_transpose,
      transpose_gridProlongation1D]
  have hRP : restriction2D mx my * prolongation2D mx my = (4 : ℝ) • 1 := by
    rw [restriction2D_def, prolongation2D_def, ← Matrix.mul_kronecker_mul,
      gridRestriction1D_mul_gridProlongation1D, gridRestriction1D_mul_gridProlongation1D,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
    norm_num
  refine ⟨hR, hRP, ?_⟩
  calc (prolongation2D mx my)ᵀ * gram2D (2 * mx) (2 * my) * prolongation2D mx my
      = (2 : ℝ) • (((gridProlongation1D mx)ᵀ ⊗ₖ (gridProlongation1D my)ᵀ) *
          (uniformGramMatrix (2 * mx) ⊗ₖ uniformGramMatrix (2 * my)) *
          (gridProlongation1D mx ⊗ₖ gridProlongation1D my)) := by
        rw [prolongation2D_def, gram2D_eq_kronecker, ← Matrix.kroneckerMap_transpose,
          Matrix.mul_smul, Matrix.smul_mul]
    _ = (2 : ℝ) • (((gridProlongation1D mx)ᵀ * uniformGramMatrix (2 * mx) *
            gridProlongation1D mx) ⊗ₖ
          ((gridProlongation1D my)ᵀ * uniformGramMatrix (2 * my) *
            gridProlongation1D my)) := by
        simp only [← Matrix.mul_kronecker_mul]
    _ = gram2D mx my := by
        rw [gridProlongation1D_gram_preserving, gridProlongation1D_gram_preserving,
          ← gram2D_eq_kronecker]

theorem shapiroFilter2D_isSymm (nx ny : ℕ) : (shapiroFilter2D nx ny).IsSymm :=
  (isSymm_shapiroFilter nx).kronecker (isSymm_shapiroFilter ny)

theorem shapiroFilter2D_mul_hartleyMatrix2D (nx ny : ℕ) :
    shapiroFilter2D nx ny * hartleyMatrix2D nx ny =
      hartleyMatrix2D nx ny * Matrix.diagonal (fun p : Fin nx × Fin ny ↦
        Real.cos ((p.1 : ℝ) * Real.pi / nx) ^ 2 * Real.cos ((p.2 : ℝ) * Real.pi / ny) ^ 2) := by
  rw [shapiroFilter2D_def, hartleyMatrix2D_def, ← Matrix.mul_kronecker_mul,
    shapiroFilter_mul_cellHartleyMatrix_general nx, shapiroFilter_mul_cellHartleyMatrix_general ny,
    Matrix.mul_kronecker_mul]
  congr 1; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.ext_iff]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]

theorem prolongation2D_mul_hartleyMatrix2D (mx my : ℕ) :
    prolongation2D mx my * hartleyMatrix2D mx my =
      hartleyMatrix2D (2 * mx) (2 * my) *
        ((hartleyBlockCoupling mx)ᵀ ⊗ₖ (hartleyBlockCoupling my)ᵀ) := by
  rw [prolongation2D_def, hartleyMatrix2D_def, ← Matrix.mul_kronecker_mul,
    prolong_mul_cellHartleyMatrix, prolong_mul_cellHartleyMatrix, Matrix.mul_kronecker_mul,
    ← hartleyMatrix2D_def]

theorem restriction2D_mul_hartleyMatrix2D (mx my : ℕ) :
    restriction2D mx my * hartleyMatrix2D (2 * mx) (2 * my) =
      (4 : ℝ) • (hartleyMatrix2D mx my * (hartleyBlockCoupling mx ⊗ₖ hartleyBlockCoupling my)) := by
  rw [restriction2D_def, hartleyMatrix2D_def, ← Matrix.mul_kronecker_mul,
    restrict_mul_cellHartleyMatrix, restrict_mul_cellHartleyMatrix, Matrix.smul_kronecker,
    Matrix.kronecker_smul, smul_smul, Matrix.mul_kronecker_mul, ← hartleyMatrix2D_def]
  norm_num

theorem hartleyMatrix2D_orthog (nx ny : ℕ) :
    hartleyMatrix2D nx ny * (hartleyMatrix2D nx ny)ᵀ = ((nx * ny : ℕ) : ℝ) • 1 ∧
      (hartleyMatrix2D nx ny)ᵀ * hartleyMatrix2D nx ny = ((nx * ny : ℕ) : ℝ) • 1 ∧
      hartleyMatrix2DFlat nx ny * (hartleyMatrix2DFlat nx ny)ᵀ = ((ny * nx : ℕ) : ℝ) • 1 := by
  have h1 : hartleyMatrix2D nx ny * (hartleyMatrix2D nx ny)ᵀ = ((nx * ny : ℕ) : ℝ) • 1 := by
    rw [hartleyMatrix2D_def, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
      Matrix.cellHartleyMatrix_mul_transpose nx, Matrix.cellHartleyMatrix_mul_transpose ny,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul,
      Nat.cast_mul, mul_comm]
  refine ⟨h1, by
    rw [hartleyMatrix2D_def, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
      Matrix.cellHartleyMatrix_transpose_mul nx, Matrix.cellHartleyMatrix_transpose_mul ny,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul,
      Nat.cast_mul, mul_comm], ?_⟩
  rw [hartleyMatrix2DFlat_def, Matrix.reindex_apply, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, h1]
  ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply, Nat.mul_comm nx ny]

theorem reorderedHartleyMatrix2DFlat_mul_transpose (mx my : ℕ) :
    reorderedHartleyMatrix2DFlat mx my * (reorderedHartleyMatrix2DFlat mx my)ᵀ =
      (((2 * my) * (2 * mx) : ℕ) : ℝ) • 1 := by
  rw [reorderedHartleyMatrix2DFlat_def, Matrix.reindex_apply, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv,
    show ((Matrix.cellHartleyMatrix (2 * mx) * hartleyReorderMatrix mx) ⊗ₖ
          (Matrix.cellHartleyMatrix (2 * my) * hartleyReorderMatrix my)) *
        ((Matrix.cellHartleyMatrix (2 * mx) * hartleyReorderMatrix mx) ⊗ₖ
          (Matrix.cellHartleyMatrix (2 * my) * hartleyReorderMatrix my))ᵀ =
        (((2 * mx) * (2 * my) : ℕ) : ℝ) • 1 by
      rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
        (reorderedHartleyMatrix_mul_transpose mx).1, (reorderedHartleyMatrix_mul_transpose my).1,
        Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
      congr 1; push_cast; ring]
  ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply, Nat.mul_comm (2 * mx) (2 * my)]

end KroneckerOperators2D

/-! ### 2D Spectral Variance, Parseval Decomposition, and Erratum Counterexample -/

section SpectralVariance2D

/-- Repaired 2D spectral variance on `(0, 2) × (0, 1)` with exact prefactor `2 n_L^{-2}`. -/
noncomputable def spectralVariance2DExact {Ω : Type*} [MeasurableSpace Ω] {nx ny : ℕ}
    (H_L : Matrix (Fin (ny * nx)) (Fin (ny * nx)) ℝ) (θHat : Ω → Fin (ny * nx) → ℝ)
    (μ : Measure Ω) (k : Fin (ny * nx)) : ℝ :=
  2 * spectralVariance1D H_L θHat μ k

theorem spectralVariance2DExact_def {Ω : Type*} [MeasurableSpace Ω] {nx ny : ℕ}
    (H_L : Matrix (Fin (ny * nx)) (Fin (ny * nx)) ℝ) (θHat : Ω → Fin (ny * nx) → ℝ)
    (μ : Measure Ω) (k : Fin (ny * nx)) :
    spectralVariance2DExact H_L θHat μ k = 2 * spectralVariance1D H_L θHat μ k := rfl

@[simp, grind =] theorem spectralVariance2DExact_apply {Ω : Type*} [MeasurableSpace Ω] {nx ny : ℕ}
    (H_L : Matrix (Fin (ny * nx)) (Fin (ny * nx)) ℝ) (θHat : Ω → Fin (ny * nx) → ℝ)
    (μ : Measure Ω) (k : Fin (ny * nx)) :
    spectralVariance2DExact H_L θHat μ k =
      2 * ((ny * nx : ℕ) : ℝ)⁻¹ ^ 2 *
        ∫ ω, (H_L.col k ⬝ᵥ centeredRV θHat μ ω) ^ 2 ∂μ := by
  rw [spectralVariance2DExact_def, spectralVariance1D_apply, mul_assoc]; rfl

theorem spectralVariance2DExact_eq_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx ny : ℕ} (H_L : Matrix (Fin (ny * nx)) (Fin (ny * nx)) ℝ) (θHat : Ω → Fin (ny * nx) → ℝ)
    (hInt : ∀ i : Fin (ny * nx), Integrable (fun ω ↦ θHat ω i) μ) (k : Fin (ny * nx)) :
    spectralVariance2DExact H_L θHat μ k =
      2 * ((ny * nx : ℕ) : ℝ)⁻¹ ^ 2 *
        ProbabilityTheory.variance (fun ω ↦ H_L.col k ⬝ᵥ θHat ω) μ := by
  rw [spectralVariance2DExact_def, spectralVariance1D_eq_variance H_L θHat hInt k, mul_assoc]

/-- Source 2D spectral variance formula with prefactor `4 n_L^{-2}`. -/
noncomputable def spectralVariance2DPaper {Ω : Type*} [MeasurableSpace Ω] {nx ny : ℕ}
    (H_L : Matrix (Fin (ny * nx)) (Fin (ny * nx)) ℝ) (θHat : Ω → Fin (ny * nx) → ℝ)
    (μ : Measure Ω) (k : Fin (ny * nx)) : ℝ :=
  4 * spectralVariance1D H_L θHat μ k

theorem spectralVariance2DPaper_def {Ω : Type*} [MeasurableSpace Ω] {nx ny : ℕ}
    (H_L : Matrix (Fin (ny * nx)) (Fin (ny * nx)) ℝ) (θHat : Ω → Fin (ny * nx) → ℝ)
    (μ : Measure Ω) (k : Fin (ny * nx)) :
    spectralVariance2DPaper H_L θHat μ k = 4 * spectralVariance1D H_L θHat μ k := rfl

@[simp, grind =] theorem spectralVariance2DPaper_apply {Ω : Type*} [MeasurableSpace Ω] {nx ny : ℕ}
    (H_L : Matrix (Fin (ny * nx)) (Fin (ny * nx)) ℝ) (θHat : Ω → Fin (ny * nx) → ℝ)
    (μ : Measure Ω) (k : Fin (ny * nx)) :
    spectralVariance2DPaper H_L θHat μ k =
      4 * ((ny * nx : ℕ) : ℝ)⁻¹ ^ 2 *
        ∫ ω, (H_L.col k ⬝ᵥ centeredRV θHat μ ω) ^ 2 ∂μ := by
  rw [spectralVariance2DPaper_def, spectralVariance1D_apply, mul_assoc]; rfl

/-- Rectangular 2D cumulative spectral variance
`ν_k^{cml} = ∑_{j=0}^k ∑_{i=0}^{2k+1} ν_{j * nx + i}`. -/
def cumulativeSpectralVariance2D (nx ny : ℕ) (ν : Fin (ny * nx) → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (2 * k + 2),
    if h : j * nx + i < ny * nx then ν ⟨j * nx + i, h⟩ else 0

theorem cumulativeSpectralVariance2D_def (nx ny : ℕ) (ν : Fin (ny * nx) → ℝ) (k : ℕ) :
    cumulativeSpectralVariance2D nx ny ν k =
      ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (2 * k + 2),
        if h : j * nx + i < ny * nx then ν ⟨j * nx + i, h⟩ else 0 := rfl

@[simp, grind =] theorem cumulativeSpectralVariance2D_apply (nx ny : ℕ) (ν : Fin (ny * nx) → ℝ)
    (k : ℕ) :
    cumulativeSpectralVariance2D nx ny ν k =
      ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (2 * k + 2),
        if h : j * nx + i < ny * nx then ν ⟨j * nx + i, h⟩ else 0 := rfl

/-- 2D spectral Parseval identity: for `W_L = gram2DFlat nx ny` and `H_L * H_Lᵀ = n_L • 1`,
`spectralVariance2DExact` sums to `weightedVecVariance W_L θHat μ`, whereas
`spectralVariance2DPaper` sums to `2 * weightedVecVariance W_L θHat μ`. -/
theorem sum_spectralVariance2D_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {nx ny : ℕ} (hnx : 0 < nx) (hny : 0 < ny)
    (H_L : Matrix (Fin (ny * nx)) (Fin (ny * nx)) ℝ)
    (hH : H_L * H_Lᵀ = ((ny * nx : ℕ) : ℝ) • (1 : Matrix (Fin (ny * nx)) (Fin (ny * nx)) ℝ))
    (θHat : Ω → Fin (ny * nx) → ℝ)
    (hInt : ∀ i : Fin (ny * nx), Integrable (fun ω ↦ θHat ω i) μ)
    (hSq : ∀ i : Fin (ny * nx), Integrable (fun ω ↦ (θHat ω i - (∫ ω', θHat ω' ∂μ) i) ^ 2) μ) :
    ∑ k : Fin (ny * nx), spectralVariance2DExact H_L θHat μ k =
        weightedVecVariance (gram2DFlat nx ny) θHat μ ∧
      ∑ k : Fin (ny * nx), spectralVariance2DPaper H_L θHat μ k =
        2 * weightedVecVariance (gram2DFlat nx ny) θHat μ := by
  have h1D := sum_spectralVariance1D_eq_weightedVariance (Nat.mul_pos hny hnx) H_L hH θHat hInt hSq
  have hvar2 : weightedVecVariance (gram2DFlat nx ny) θHat μ =
      2 * weightedVecVariance (uniformGramMatrix (ny * nx)) θHat μ := by
    simp only [weightedVecVariance_apply, gram2DFlat_def, weightedVecNormSq_apply,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, integral_const_mul]
  have hexact : ∑ k : Fin (ny * nx), spectralVariance2DExact H_L θHat μ k =
      weightedVecVariance (gram2DFlat nx ny) θHat μ := by
    rw [hvar2, h1D.2.1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (spectralVariance2DExact_def H_L θHat μ k).symm
  refine ⟨hexact, ?_⟩
  rw [← hexact, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [spectralVariance2DPaper_def, spectralVariance2DExact_def]; ring

/-- At `nx = 2 * ny` (`0 < ny`), `cumulativeSpectralVariance2D` at `ny - 1` sums all modes. -/
theorem cumulativeSpectralVariance2D_last_eq_sum {nx ny : ℕ} (hny : 0 < ny) (hxy : nx = 2 * ny)
    (ν : Fin (ny * nx) → ℝ) :
    cumulativeSpectralVariance2D nx ny ν (ny - 1) = ∑ idx : Fin (ny * nx), ν idx := by
  subst hxy
  rw [cumulativeSpectralVariance2D_apply, Nat.sub_add_cancel hny,
    show 2 * (ny - 1) + 2 = 2 * ny by omega, ← Fin.sum_univ_eq_sum_range]
  calc ∑ j : Fin ny, ∑ i ∈ Finset.range (2 * ny),
        (if h : j.val * (2 * ny) + i < ny * (2 * ny) then ν ⟨j.val * (2 * ny) + i, h⟩ else 0)
      = ∑ j : Fin ny, ∑ i : Fin (2 * ny), ν (cartesianIndexEquiv (2 * ny) ny (i, j)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [dite_eq_left (by nlinarith [j.isLt, i.isLt])]; congr 1; ext; simp
    _ = ∑ idx : Fin (ny * (2 * ny)), ν idx := by
        rw [← Fintype.sum_prod_type_right (fun p : Fin (2 * ny) × Fin ny ↦
          ν (cartesianIndexEquiv (2 * ny) ny p))]
        exact (cartesianIndexEquiv (2 * ny) ny).sum_comp ν

/-- Repaired Parseval cumulative identity on a `2 * ny × ny` 2D grid. -/
theorem cumulativeSpectralVariance2D_exact_last {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ny : ℕ} (hny : 0 < ny)
    (H_L : Matrix (Fin (ny * (2 * ny))) (Fin (ny * (2 * ny))) ℝ)
    (hH : H_L * H_Lᵀ = ((ny * (2 * ny) : ℕ) : ℝ) •
      (1 : Matrix (Fin (ny * (2 * ny))) (Fin (ny * (2 * ny))) ℝ))
    (θHat : Ω → Fin (ny * (2 * ny)) → ℝ)
    (hInt : ∀ i : Fin (ny * (2 * ny)), Integrable (fun ω ↦ θHat ω i) μ)
    (hSq : ∀ i : Fin (ny * (2 * ny)),
      Integrable (fun ω ↦ (θHat ω i - (∫ ω', θHat ω' ∂μ) i) ^ 2) μ) :
    cumulativeSpectralVariance2D (2 * ny) ny
        (spectralVariance2DExact H_L θHat μ) (ny - 1) =
      weightedVecVariance (gram2DFlat (2 * ny) ny) θHat μ := by
  rw [cumulativeSpectralVariance2D_last_eq_sum hny rfl]
  exact (sum_spectralVariance2D_eq (by omega) hny H_L hH θHat hInt hSq).1

private lemma integral_pi_apply_fin8 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Fin 8 → ℝ} (hf : ∀ k : Fin 8, Integrable (fun ω ↦ f ω k) μ) (k : Fin 8) :
    (∫ ω, f ω ∂μ) k = ∫ ω, f ω k ∂μ := by
  rw [show f = fun ω ↦ ∑ j : Fin 8, f ω j • Pi.single j (1 : ℝ) from by
    ext ω i; simp [Finset.sum_apply, Pi.single_apply],
    integral_finsetSum _ fun j _ ↦ (hf j).smul_const _]
  simp [integral_smul_const, Finset.sum_apply, Pi.single_apply]

/-- Counterexample disproving the `4 n_L^{-2}` 2D spectral variance formula
(`ν_1^{cml,paper} = 4 ≠ 2`) and validating `spectralVariance2DExact` (`ν_1^{cml,exact} = 2`)
on a `4 × 2` Cartesian grid. -/
theorem spectralVariance2DPaper_counterexample (θ_L : Fin 8 → ℝ) :
    let W_L : Matrix (Fin 8) (Fin 8) ℝ := gram2DFlat 4 2
    let H_L : Matrix (Fin 8) (Fin 8) ℝ := reorderedHartleyMatrix2DFlat 2 1
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (θHat : Ω → Fin 8 → ℝ),
      ∫ ω, θHat ω ∂μ = θ_L ∧ weightedVecVariance W_L θHat μ = 2 ∧
      cumulativeSpectralVariance2D 4 2 (spectralVariance2DExact H_L θHat μ) 1 =
        weightedVecVariance W_L θHat μ ∧
      cumulativeSpectralVariance2D 4 2 (spectralVariance2DPaper H_L θHat μ) 1 = 4 ∧
      cumulativeSpectralVariance2D 4 2 (spectralVariance2DPaper H_L θHat μ) 1 =
        2 * weightedVecVariance W_L θHat μ ∧
      cumulativeSpectralVariance2D 4 2 (spectralVariance2DPaper H_L θHat μ) 1 ≠
        weightedVecVariance W_L θHat μ := by
  intro W_L H_L
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      smul_eq_mul, Pi.one_apply, one_div]
    rw [← two_mul, mul_one, mul_comm, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
  let θHat : Bool → Fin 8 → ℝ := fun b k ↦ θ_L k + if b then 1 else -1
  have hmean : ∫ b, θHat b ∂μ = θ_L := by
    ext k
    rw [integral_pi_apply_fin8 (fun _ ↦ Integrable.of_finite) k,
      integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_dirac, integral_dirac]
    simp only [θHat, ↓reduceIte, Bool.false_eq_true, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]; ring
  have hvar : weightedVecVariance W_L θHat μ = 2 := by
    have hpt (b : Bool) : weightedVecNormSq W_L (centeredRV θHat μ b) = 2 := by
      rw [centeredRV_def, hmean]
      have hsq (k : Fin 8) : (θHat b k - θ_L k) * ((2 * ((2 * 4 : ℕ) : ℝ)⁻¹) *
          (θHat b k - θ_L k)) = 1 / 4 := by
        cases b <;> simp [θHat] <;> norm_num
      simp only [weightedVecNormSq_apply, W_L, gram2DFlat_eq_smul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      simp only [hsq]; norm_num
    simp_rw [weightedVecVariance_apply, hpt, integral_const, probReal_univ, one_smul]
  have hH : H_L * H_Lᵀ = ((2 * 4 : ℕ) : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
    simpa [H_L] using reorderedHartleyMatrix2DFlat_mul_transpose 2 1
  have hsum := sum_spectralVariance2D_eq (μ := μ) (nx := 4) (ny := 2) (by decide) (by decide)
    H_L hH θHat (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
  have hlast_exact : cumulativeSpectralVariance2D 4 2 (spectralVariance2DExact H_L θHat μ) 1 =
      weightedVecVariance W_L θHat μ := by
    simpa using cumulativeSpectralVariance2D_exact_last (μ := μ) (ny := 2) (by decide) H_L hH θHat
      (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite)
  have hlast_paper :
      cumulativeSpectralVariance2D 4 2 (spectralVariance2DPaper H_L θHat μ) 1 = 4 := by
    rw [cumulativeSpectralVariance2D_last_eq_sum (nx := 4) (ny := 2) (by decide) rfl, hsum.2, hvar]
    norm_num
  exact ⟨Bool, inferInstance, μ, hprob, θHat, hmean, hvar, hlast_exact, hlast_paper,
    by rw [hlast_paper, hvar]; norm_num, by rw [hlast_paper, hvar]; norm_num⟩

/-- Concrete 2D staggered-grid and Kronecker witness matching `fig:2d_discr` (`2 × 1` coarse,
`4 × 2` fine grid on `(0, 2) × (0, 1)` with `m = 10` Matérn tensor). -/
theorem twoDim_diffusion_spectral_witness :
    let K := diffusionTensor2D 10 (12 / 100 : ℝ) (2 / 100 : ℝ)
    let D11 : Fin 5 → Fin 2 → ℝ := fun i j ↦ (i : ℝ) + 2 * (j : ℝ)
    let D22 : Fin 4 → Fin 3 → ℝ := fun i j ↦ 3 * (i : ℝ) + (j : ℝ)
    K.PosDef ∧ K 0 0 = 9 / 10000 ∧ K 1 1 = 1 / 40000 ∧
      restrictEdgeX2D 2 1 D11 1 0 = 3 ∧ restrictEdgeY2D 2 1 D22 1 1 = 19 / 2 ∧
      (gram2D 4 2).PosDef ∧
      (prolongation2D 2 1)ᵀ * gram2D 4 2 * prolongation2D 2 1 = gram2D 2 1 ∧
      (shapiroFilter2D 4 2).IsSymm ∧
      (shapiroFilter2D 4 2 * hartleyMatrix2D 4 2) (0, 0) (1, 1) = 0 ∧
      reorderedHartleyMatrix2DFlat 2 1 * (reorderedHartleyMatrix2DFlat 2 1)ᵀ =
        (8 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  dsimp only
  have hK : (diffusionTensor2D 10 (12 / 100 : ℝ) (2 / 100 : ℝ)).PosDef :=
    diffusionTensor2D_posDef (by decide) (by norm_num) (by norm_num)
  have hP := (transpose_prolongation2D_mul_gram2D_mul 2 1).2.2
  have hS : (shapiroFilter2D 4 2 * hartleyMatrix2D 4 2) (0, 0) (1, 1) = 0 := by
    have h0 := congrFun (congrFun (shapiroFilter2D_mul_hartleyMatrix2D 4 2) (0, 0)) (1, 1)
    rw [Matrix.mul_diagonal] at h0
    simpa [Real.cos_pi_div_two] using h0
  refine ⟨hK, by simp [maternDiffusivityCoeff_def]; norm_num,
    by simp [maternDiffusivityCoeff_def]; norm_num,
    by simp [restrictEdgeX2D_apply]; norm_num,
    by simp [restrictEdgeY2D_apply]; norm_num,
    posDef_gram2D (by decide) (by decide), by simpa using hP, shapiroFilter2D_isSymm 4 2, hS,
    by simpa using reorderedHartleyMatrix2DFlat_mul_transpose 2 1⟩

end SpectralVariance2D

end Papers.arxiv_2311_06069
