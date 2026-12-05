module

/- Source paper attribution (adapted work): Jack Dalton and Ognian Trifonov,
"Lattice Points Close to a Helix", arXiv:2303.00545v1 (2023-03-01),
https://arxiv.org/abs/2303.00545v1. Copyright (c) 2023 Jack Dalton and Ognian Trifonov.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors or licensors is implied. -/

public import PaperLib.Geometry.DifferentialGeometry.FundamentalTheorem
public import PaperLib.GroupTheory.ArithmeticLattice.EuclideanLattice
public import Papers.arxiv_2303_00545.EuclideanGeometry

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Three-Dimensional Affine Lattices, Separation Constants, and Helix Triangle Formulas

This module formalizes Definition 2 (affine lattices in $\mathbb{R}^3$), Lemmas 11 and 12
(minimum nonzero lattice vector norm and minimum non-collinear lattice triangle area),
and Lemma 9 (exact chord-length and triangle-area formulas on any helix of constant
positive curvature and torsion) from Sections 1–2 of Dalton and Trifonov,
*Lattice Points Close to a Helix* (`arXiv:2303.00545v1`).

## Main declarations

- `Papers.arxiv_2303_00545.linearLattice`, `Papers.arxiv_2303_00545.affineLattice`: Definition 2
  (the linear sublattice $\mathbb{Z}v_1 + \mathbb{Z}v_2 + \mathbb{Z}v_3$ and affine translate
  $\mathcal{L}(v_0, v_1, v_2, v_3) = v_0 + \mathbb{Z}v_1 + \mathbb{Z}v_2 + \mathbb{Z}v_3$ in
  $\mathbb{R}^3$, with membership API and `EuclideanLattice.stdIntLattice 3` identification).
- `Papers.arxiv_2303_00545.affineLatticeMinDist`,
  `Papers.arxiv_2303_00545.exists_pos_le_norm_zcomb`: Lemma 11 (every linearly
  independent triple $v_1, v_2, v_3 \in \mathbb{R}^3$ has a strictly positive minimum nonzero
  $\mathbb{Z}$-combination norm).
- `Papers.arxiv_2303_00545.affineLatticeCrossMinArea`,
  `Papers.arxiv_2303_00545.exists_affineLattice_sep_constants`: Lemma 12 (every affine
  lattice $\mathcal{L} \subseteq \mathbb{R}^3$ admits positive separation constants
  $\mathcal{D}_{\mathcal{L}}, \mathcal{A}_{\mathcal{L}} > 0$ for distinct point pairs and
  non-collinear triples, evaluating to $1$ and $1/2$ on $\mathbb{Z}^3$).
- `Papers.arxiv_2303_00545.helix_dist_sq_eq`,
  `Papers.arxiv_2303_00545.helix_triangleArea_sq_eq`,
  `Papers.arxiv_2303_00545.helix_dist_lt_arclength`: Lemma 9 (exact chord-length
  squares, area-squared decomposition $(T_1 + T_2 + T_3)/4$, and strict chord-below-arclength bound
  on any unit-speed helix with curvature $\kappa > 0$ and torsion $\tau$).

## Source correspondence

- `main.tex`:
  - Definition 2 (lines 164–170): `Papers.arxiv_2303_00545.affineLattice`,
    `Papers.arxiv_2303_00545.mem_affineLattice_iff`.
  - Lemma 11 (lines 422–434): `Papers.arxiv_2303_00545.exists_pos_le_norm_zcomb`,
    `Papers.arxiv_2303_00545.affineLatticeMinDist_pos`.
  - Lemma 12 (lines 436–476):
    `Papers.arxiv_2303_00545.exists_affineLattice_sep_constants`,
    `Papers.arxiv_2303_00545.affineLatticeMinDist_le_dist`,
    `Papers.arxiv_2303_00545.affineLatticeCrossMinArea_le_triangleArea`.
  - Lemma 9 (lines 290–396): `Papers.arxiv_2303_00545.helix_dist_sq_eq`,
    `Papers.arxiv_2303_00545.helix_triangleArea_sq_eq`.
-/

public section

namespace Papers.arxiv_2303_00545

open InnerProductGeometry Module PaperLib Set Submodule WithLp
open scoped EuclideanSpace Matrix Pointwise RealInnerProductSpace

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Definition 2: Affine Lattices in $\mathbb{R}^3$ and Separation Lemmas (Lemmas 11 and 12) -/

section AffineLattice3

/-- The $\mathbb{Z}$-submodule spanned by `v₁, v₂, v₃ : ℝ³`. -/
def linearLattice (v₁ v₂ v₃ : ℝ³) : Submodule ℤ ℝ³ :=
  Submodule.span ℤ (Set.range ![v₁, v₂, v₃])

/-- Definitional unfolding of `Papers.arxiv_2303_00545.linearLattice`. -/
theorem linearLattice_def (v₁ v₂ v₃ : ℝ³) :
    linearLattice v₁ v₂ v₃ = Submodule.span ℤ (Set.range ![v₁, v₂, v₃]) := by
  rfl

/-- Membership characterization for `Papers.arxiv_2303_00545.linearLattice`. -/
@[simp, grind =]
theorem mem_linearLattice_iff (v₁ v₂ v₃ x : ℝ³) :
    x ∈ linearLattice v₁ v₂ v₃ ↔ ∃ m n p : ℤ, x = m • v₁ + n • v₂ + p • v₃ := by
  rw [linearLattice_def]
  have hrange : Set.range ![v₁, v₂, v₃] = {v₁, v₂, v₃} := by
    ext y
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [hrange]
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
    | zero => exact ⟨0, 0, 0, by simp⟩
    | add _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨m₁, n₁, p₁, rfl⟩
      rcases ih2 with ⟨m₂, n₂, p₂, rfl⟩
      refine ⟨m₁ + m₂, n₁ + n₂, p₁ + p₂, ?_⟩
      simp only [add_zsmul]
      abel
    | smul c _ _ ih =>
      rcases ih with ⟨m, n, p, rfl⟩
      refine ⟨c * m, c * n, c * p, ?_⟩
      simp only [smul_add, mul_zsmul]
  · rintro ⟨m, n, p, rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ m (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ n (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ p (Submodule.subset_span (by simp)))

/-- The affine lattice $\mathcal{L}(v_0, v_1, v_2, v_3) =
\{v_0 + m v_1 + n v_2 + p v_3 : m, n, p \in \mathbb{Z}\}$ in $\mathbb{R}^3$. -/
def affineLattice (v₀ v₁ v₂ v₃ : ℝ³) : Set ℝ³ :=
  {x : ℝ³ | ∃ m n p : ℤ, x = v₀ + m • v₁ + n • v₂ + p • v₃}

/-- Definitional unfolding of `Papers.arxiv_2303_00545.affineLattice`. -/
theorem affineLattice_def (v₀ v₁ v₂ v₃ : ℝ³) :
    affineLattice v₀ v₁ v₂ v₃ = {x : ℝ³ | ∃ m n p : ℤ, x = v₀ + m • v₁ + n • v₂ + p • v₃} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2303_00545.affineLattice`. -/
@[simp, grind =]
theorem mem_affineLattice_iff (v₀ v₁ v₂ v₃ x : ℝ³) :
    x ∈ affineLattice v₀ v₁ v₂ v₃ ↔ ∃ m n p : ℤ, x = v₀ + m • v₁ + n • v₂ + p • v₃ := by
  rfl

/-- `affineLattice v₀ v₁ v₂ v₃` is the translate `v₀ +ᵥ (linearLattice v₁ v₂ v₃ : Set ℝ³)`. -/
theorem affineLattice_eq_vadd_linearLattice (v₀ v₁ v₂ v₃ : ℝ³) :
    affineLattice v₀ v₁ v₂ v₃ = v₀ +ᵥ (linearLattice v₁ v₂ v₃ : Set ℝ³) := by
  ext x
  simp only [mem_affineLattice_iff, Set.mem_vadd_set, SetLike.mem_coe, mem_linearLattice_iff,
    vadd_eq_add]
  constructor
  · rintro ⟨m, n, p, rfl⟩
    exact ⟨m • v₁ + n • v₂ + p • v₃, ⟨m, n, p, rfl⟩, by abel⟩
  · rintro ⟨_, ⟨m, n, p, rfl⟩, rfl⟩
    exact ⟨m, n, p, by abel⟩

/-- The difference of two points in `affineLattice v₀ v₁ v₂ v₃` belongs to `linearLattice v₁ v₂ v₃`.
-/
theorem sub_mem_linearLattice_of_mem_affineLattice {v₀ v₁ v₂ v₃ A B : ℝ³}
    (hA : A ∈ affineLattice v₀ v₁ v₂ v₃) (hB : B ∈ affineLattice v₀ v₁ v₂ v₃) :
    B - A ∈ linearLattice v₁ v₂ v₃ := by
  rw [affineLattice_eq_vadd_linearLattice] at hA hB
  rcases hA with ⟨u, hu, rfl⟩
  rcases hB with ⟨w, hw, rfl⟩
  dsimp only
  rw [vadd_eq_add, vadd_eq_add, add_sub_add_left_eq_sub]
  exact Submodule.sub_mem _ hw hu

/-- On the standard basis of $\mathbb{R}^3$ with origin $0$,
`Papers.arxiv_2303_00545.affineLattice` coincides with `EuclideanLattice.stdIntLattice 3`. -/
theorem affineLattice_stdIntBasis_eq :
    affineLattice 0 (EuclideanSpace.basisFun (Fin 3) ℝ 0)
      (EuclideanSpace.basisFun (Fin 3) ℝ 1) (EuclideanSpace.basisFun (Fin 3) ℝ 2) =
      (EuclideanLattice.stdIntLattice 3 : Set ℝ³) := by
  ext x
  rw [affineLattice_eq_vadd_linearLattice, zero_vadd, linearLattice_def,
    EuclideanLattice.stdIntLattice_def]
  have hrange :
      Set.range ![EuclideanSpace.basisFun (Fin 3) ℝ 0, EuclideanSpace.basisFun (Fin 3) ℝ 1,
          EuclideanSpace.basisFun (Fin 3) ℝ 2] =
        Set.range (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
    ext y
    simp only [Set.mem_range, OrthonormalBasis.coe_toBasis]
    constructor <;> rintro ⟨i, rfl⟩ <;> exact ⟨i, by fin_cases i <;> rfl⟩
  rw [hrange]

private noncomputable def latticeBasis {v₁ v₂ v₃ : ℝ³}
    (hv : LinearIndependent ℝ ![v₁, v₂, v₃]) : Basis (Fin 3) ℝ ℝ³ :=
  basisOfLinearIndependentOfCardEqFinrank hv (by simp)

private lemma linearLattice_eq_span_latticeBasis {v₁ v₂ v₃ : ℝ³}
    (hv : LinearIndependent ℝ ![v₁, v₂, v₃]) :
    linearLattice v₁ v₂ v₃ = Submodule.span ℤ (Set.range (latticeBasis hv)) := by
  rw [linearLattice_def]
  congr 1
  ext y
  simp [latticeBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- The canonical shortest nonzero vector norm $\mathcal{D}_{\mathcal{L}}$ of the affine lattice
generated by `v₁, v₂, v₃`. -/
noncomputable def affineLatticeMinDist (v₁ v₂ v₃ : ℝ³) : ℝ :=
  EuclideanLattice.shortestVector (linearLattice v₁ v₂ v₃)

/-- Definitional unfolding of `Papers.arxiv_2303_00545.affineLatticeMinDist`. -/
theorem affineLatticeMinDist_def (v₁ v₂ v₃ : ℝ³) :
    affineLatticeMinDist v₁ v₂ v₃ = EuclideanLattice.shortestVector (linearLattice v₁ v₂ v₃) := by
  rfl

/-- For linearly independent `v₁, v₂, v₃ : ℝ³`, `affineLatticeMinDist v₁ v₂ v₃ > 0`. -/
theorem affineLatticeMinDist_pos {v₁ v₂ v₃ : ℝ³} (hv : LinearIndependent ℝ ![v₁, v₂, v₃]) :
    0 < affineLatticeMinDist v₁ v₂ v₃ := by
  let b := latticeBasis hv
  have hsub : linearLattice v₁ v₂ v₃ = Submodule.span ℤ (Set.range b) :=
    linearLattice_eq_span_latticeBasis hv
  have hdisc : DiscreteTopology (Submodule.span ℤ (Set.range b)) := inferInstance
  have hlat : IsZLattice ℝ (Submodule.span ℤ (Set.range b)) := ⟨ZSpan.span_top b⟩
  rw [affineLatticeMinDist_def, hsub]
  exact @EuclideanLattice.shortestVector_pos 3 (Submodule.span ℤ (Set.range b)) hdisc hlat
    (by decide)

/-- Every pair of distinct points in `affineLattice v₀ v₁ v₂ v₃` has distance at least
`affineLatticeMinDist v₁ v₂ v₃`. -/
theorem affineLatticeMinDist_le_dist {v₀ v₁ v₂ v₃ A₀ A₁ : ℝ³}
    (hA₀ : A₀ ∈ affineLattice v₀ v₁ v₂ v₃) (hA₁ : A₁ ∈ affineLattice v₀ v₁ v₂ v₃)
    (hne : A₀ ≠ A₁) :
    affineLatticeMinDist v₁ v₂ v₃ ≤ dist A₀ A₁ := by
  rw [dist_comm, dist_eq_norm]
  exact EuclideanLattice.shortestVector_le_norm
    (sub_mem_linearLattice_of_mem_affineLattice hA₀ hA₁) (sub_ne_zero.mpr hne.symm)

/-- For any linearly independent triple `v₁, v₂, v₃ : ℝ³`, there exists `c > 0` such that
$\|m_1 v_1 + m_2 v_2 + m_3 v_3\| \ge c$ for all
$(m_1, m_2, m_3) \in \mathbb{Z}^3 \setminus \{(0, 0, 0)\}$. -/
theorem exists_pos_le_norm_zcomb {v₁ v₂ v₃ : ℝ³} (hv : LinearIndependent ℝ ![v₁, v₂, v₃]) :
    ∃ c > 0, ∀ m₁ m₂ m₃ : ℤ, (m₁, m₂, m₃) ≠ (0, 0, 0) →
      c ≤ ‖m₁ • v₁ + m₂ • v₂ + m₃ • v₃‖ := by
  refine ⟨affineLatticeMinDist v₁ v₂ v₃, affineLatticeMinDist_pos hv, fun m₁ m₂ m₃ hm ↦ ?_⟩
  have hmem : m₁ • v₁ + m₂ • v₂ + m₃ • v₃ ∈ linearLattice v₁ v₂ v₃ :=
    (mem_linearLattice_iff v₁ v₂ v₃ _).mpr ⟨m₁, m₂, m₃, rfl⟩
  have hne : m₁ • v₁ + m₂ • v₂ + m₃ • v₃ ≠ 0 := by
    intro hzero
    have hlin : (m₁ : ℝ) • ![v₁, v₂, v₃] 0 + (m₂ : ℝ) • ![v₁, v₂, v₃] 1 +
        (m₃ : ℝ) • ![v₁, v₂, v₃] 2 = 0 := by
      simpa [Int.cast_smul_eq_zsmul] using hzero
    have hsum : ∑ i : Fin 3, (![(m₁ : ℝ), (m₂ : ℝ), (m₃ : ℝ)] i) • ![v₁, v₂, v₃] i = 0 := by
      rw [Fin.sum_univ_three]
      exact hlin
    have hzero_coeff := (Fintype.linearIndependent_iff.mp hv)
      ![(m₁ : ℝ), (m₂ : ℝ), (m₃ : ℝ)] hsum
    have hm1 : m₁ = 0 := by
      have := congrArg id (hzero_coeff 0)
      simpa using this
    have hm2 : m₂ = 0 := by
      have := congrArg id (hzero_coeff 1)
      simpa using this
    have hm3 : m₃ = 0 := by
      have := congrArg id (hzero_coeff 2)
      simpa using this
    exact hm (by simp [hm1, hm2, hm3])
  exact EuclideanLattice.shortestVector_le_norm hmem hne

/-- The cross products `(v₁ × v₂, v₂ × v₃, v₁ × v₃)` of a linearly independent triple
`(v₁, v₂, v₃)` in $\mathbb{R}^3$ are linearly independent. -/
theorem linearIndependent_cross3 {v₁ v₂ v₃ : ℝ³} (hv : LinearIndependent ℝ ![v₁, v₂, v₃]) :
    LinearIndependent ℝ ![cross3 v₁ v₂, cross3 v₂ v₃, cross3 v₁ v₃] := by
  have htri_ne : tripleProduct3 v₁ v₂ v₃ ≠ 0 := by
    let e₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let b := latticeBasis hv
    have hu : IsUnit (e₀.det b) := e₀.isUnit_det b
    have hfun : (fun i : Fin 3 ↦ b i) = ![v₁, v₂, v₃] := by
      ext i j
      simp [b, latticeBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hdet_eq : e₀.det b = tripleProduct3 v₁ v₂ v₃ := by
      change e₀.det (fun i : Fin 3 ↦ b i) = _
      rw [hfun, ← Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 3) ℝ) rfl,
        ← tripleProduct3_eq_volumeForm]
    rw [← hdet_eq]
    exact hu.ne_zero
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hc_sum : c 0 • cross3 v₁ v₂ + c 1 • cross3 v₂ v₃ + c 2 • cross3 v₁ v₃ = 0 := by
    simpa [Fin.sum_univ_three] using hc
  have hc0 : ⟪c 0 • cross3 v₁ v₂ + c 1 • cross3 v₂ v₃ + c 2 • cross3 v₁ v₃, v₃⟫ = 0 := by
    rw [hc_sum, inner_zero_left]
  have hc1 : ⟪c 0 • cross3 v₁ v₂ + c 1 • cross3 v₂ v₃ + c 2 • cross3 v₁ v₃, v₁⟫ = 0 := by
    rw [hc_sum, inner_zero_left]
  have hc2 : ⟪c 0 • cross3 v₁ v₂ + c 1 • cross3 v₂ v₃ + c 2 • cross3 v₁ v₃, v₂⟫ = 0 := by
    rw [hc_sum, inner_zero_left]
  simp only [inner_add_left, real_inner_smul_left, inner_cross3_left_self, inner_cross3_right_self,
    mul_zero, add_zero, zero_add] at hc0 hc1 hc2
  fin_cases i
  · rw [← tripleProduct3_eq_inner_cross3_left] at hc0
    exact (mul_eq_zero.mp hc0).resolve_right htri_ne
  · rw [← tripleProduct3_eq_inner_cross3_left, ← tripleProduct3_cyclic v₁ v₂ v₃] at hc1
    exact (mul_eq_zero.mp hc1).resolve_right htri_ne
  · rw [← tripleProduct3_eq_inner_cross3_left, tripleProduct3_swap_right v₁ v₃ v₂] at hc2
    exact (mul_eq_zero.mp hc2).resolve_right (neg_ne_zero.mpr htri_ne)

/-- The canonical lower bound $\mathcal{A}_{\mathcal{L}} = \frac{1}{2}\mathcal{D}(\mathbb{Z}
(v_1 \times v_2) + \mathbb{Z}(v_2 \times v_3) + \mathbb{Z}(v_1 \times v_3))$ for non-collinear
triangle areas in $\mathcal{L}(v_0, v_1, v_2, v_3)$. -/
noncomputable def affineLatticeCrossMinArea (v₁ v₂ v₃ : ℝ³) : ℝ :=
  (1 / 2 : ℝ) * affineLatticeMinDist (cross3 v₁ v₂) (cross3 v₂ v₃) (cross3 v₁ v₃)

/-- Definitional unfolding of `Papers.arxiv_2303_00545.affineLatticeCrossMinArea`. -/
theorem affineLatticeCrossMinArea_def (v₁ v₂ v₃ : ℝ³) :
    affineLatticeCrossMinArea v₁ v₂ v₃ =
      (1 / 2 : ℝ) * affineLatticeMinDist (cross3 v₁ v₂) (cross3 v₂ v₃) (cross3 v₁ v₃) := by
  rfl

/-- For linearly independent `v₁, v₂, v₃ : ℝ³`, `affineLatticeCrossMinArea v₁ v₂ v₃ > 0`. -/
theorem affineLatticeCrossMinArea_pos {v₁ v₂ v₃ : ℝ³} (hv : LinearIndependent ℝ ![v₁, v₂, v₃]) :
    0 < affineLatticeCrossMinArea v₁ v₂ v₃ := by
  rw [affineLatticeCrossMinArea_def]
  exact mul_pos (by norm_num) (affineLatticeMinDist_pos (linearIndependent_cross3 hv))

/-- Every non-collinear triangle with vertices in `affineLattice v₀ v₁ v₂ v₃` has area at least
`affineLatticeCrossMinArea v₁ v₂ v₃`. -/
theorem affineLatticeCrossMinArea_le_triangleArea {v₀ v₁ v₂ v₃ A₀ A₁ A₂ : ℝ³}
    (hA₀ : A₀ ∈ affineLattice v₀ v₁ v₂ v₃) (hA₁ : A₁ ∈ affineLattice v₀ v₁ v₂ v₃)
    (hA₂ : A₂ ∈ affineLattice v₀ v₁ v₂ v₃) (hncol : ¬ Collinear ℝ ({A₀, A₁, A₂} : Set ℝ³)) :
    affineLatticeCrossMinArea v₁ v₂ v₃ ≤ triangleArea A₀ A₁ A₂ := by
  have hd₁ : A₁ - A₀ ∈ linearLattice v₁ v₂ v₃ :=
    sub_mem_linearLattice_of_mem_affineLattice hA₀ hA₁
  have hd₂ : A₂ - A₀ ∈ linearLattice v₁ v₂ v₃ :=
    sub_mem_linearLattice_of_mem_affineLattice hA₀ hA₂
  obtain ⟨m₁, n₁, p₁, h1⟩ := (mem_linearLattice_iff v₁ v₂ v₃ _).mp hd₁
  obtain ⟨m₂, n₂, p₂, h2⟩ := (mem_linearLattice_iff v₁ v₂ v₃ _).mp hd₂
  have hpos : 0 < triangleArea A₀ A₁ A₂ := (triangleArea_pos_iff_not_collinear A₀ A₁ A₂).mpr hncol
  rw [triangleArea_eq_half_norm_cross3] at hpos ⊢
  have hcross_ne : cross3 (A₁ - A₀) (A₂ - A₀) ≠ 0 := by
    intro h0
    rw [h0, norm_zero, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  let q : ℤ := m₁ * n₂ - m₂ * n₁
  let r : ℤ := n₁ * p₂ - n₂ * p₁
  let s : ℤ := m₁ * p₂ - m₂ * p₁
  have hcross_eq :
      cross3 (A₁ - A₀) (A₂ - A₀) =
        q • cross3 v₁ v₂ + r • cross3 v₂ v₃ + s • cross3 v₁ v₃ := by
    rw [h1, h2]
    simp only [cross3_add_left, cross3_add_right, ← Int.cast_smul_eq_zsmul ℝ]
    simp only [cross3_smul_left, cross3_smul_right, cross3_self, smul_zero, add_zero, zero_add]
    have h21 : cross3 v₂ v₁ = -cross3 v₁ v₂ := cross3_anticomm v₂ v₁
    have h32 : cross3 v₃ v₂ = -cross3 v₂ v₃ := cross3_anticomm v₃ v₂
    have h31 : cross3 v₃ v₁ = -cross3 v₁ v₃ := cross3_anticomm v₃ v₁
    rw [h21, h32, h31]
    simp only [smul_neg]
    push_cast [q, r, s]
    module
  have hmem_cross :
      cross3 (A₁ - A₀) (A₂ - A₀) ∈
        linearLattice (cross3 v₁ v₂) (cross3 v₂ v₃) (cross3 v₁ v₃) :=
    (mem_linearLattice_iff _ _ _ _).mpr ⟨q, r, s, hcross_eq⟩
  have hnorm_ge :
      affineLatticeMinDist (cross3 v₁ v₂) (cross3 v₂ v₃) (cross3 v₁ v₃) ≤
        ‖cross3 (A₁ - A₀) (A₂ - A₀)‖ :=
    EuclideanLattice.shortestVector_le_norm hmem_cross hcross_ne
  rw [affineLatticeCrossMinArea_def]
  linarith

/-- Every affine lattice $\mathcal{L} = \mathcal{L}(v_0, v_1, v_2, v_3)$ with $v_1, v_2, v_3$
linearly independent in $\mathbb{R}^3$ admits positive constants $\mathcal{D}_{\mathcal{L}} > 0$
and $\mathcal{A}_{\mathcal{L}} > 0$ bounding distinct lattice distances and non-collinear lattice
triangle areas from below. -/
theorem exists_affineLattice_sep_constants (v₀ : ℝ³) {v₁ v₂ v₃ : ℝ³}
    (hv : LinearIndependent ℝ ![v₁, v₂, v₃]) :
    ∃ D_L > 0, ∃ A_L > 0,
      (∀ A₀ ∈ affineLattice v₀ v₁ v₂ v₃, ∀ A₁ ∈ affineLattice v₀ v₁ v₂ v₃,
        A₀ ≠ A₁ → D_L ≤ dist A₀ A₁) ∧
      (∀ A₀ ∈ affineLattice v₀ v₁ v₂ v₃, ∀ A₁ ∈ affineLattice v₀ v₁ v₂ v₃,
        ∀ A₂ ∈ affineLattice v₀ v₁ v₂ v₃, ¬ Collinear ℝ ({A₀, A₁, A₂} : Set ℝ³) →
          A_L ≤ triangleArea A₀ A₁ A₂) :=
  ⟨affineLatticeMinDist v₁ v₂ v₃, affineLatticeMinDist_pos hv,
    affineLatticeCrossMinArea v₁ v₂ v₃, affineLatticeCrossMinArea_pos hv,
    fun _ h0 _ h1 hne ↦ affineLatticeMinDist_le_dist h0 h1 hne,
    fun _ h0 _ h1 _ h2 hncol ↦ affineLatticeCrossMinArea_le_triangleArea h0 h1 h2 hncol⟩

/-- On the standard basis of $\mathbb{R}^3$, `affineLatticeMinDist` equals `1`. -/
theorem affineLatticeMinDist_stdIntBasis :
    affineLatticeMinDist (EuclideanSpace.basisFun (Fin 3) ℝ 0)
      (EuclideanSpace.basisFun (Fin 3) ℝ 1) (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 1 := by
  have hsub :
      linearLattice (EuclideanSpace.basisFun (Fin 3) ℝ 0)
        (EuclideanSpace.basisFun (Fin 3) ℝ 1) (EuclideanSpace.basisFun (Fin 3) ℝ 2) =
        EuclideanLattice.stdIntLattice 3 := by
    ext x
    have h0 := affineLattice_stdIntBasis_eq
    have hx : x ∈ affineLattice 0 (EuclideanSpace.basisFun (Fin 3) ℝ 0)
        (EuclideanSpace.basisFun (Fin 3) ℝ 1) (EuclideanSpace.basisFun (Fin 3) ℝ 2) ↔
        x ∈ (EuclideanLattice.stdIntLattice 3 : Set ℝ³) := by rw [h0]
    rw [affineLattice_eq_vadd_linearLattice, zero_vadd] at hx
    exact hx
  rw [affineLatticeMinDist_def, hsub, EuclideanLattice.shortestVector_stdIntLattice (by decide)]

/-- On the standard basis of $\mathbb{R}^3$, `affineLatticeCrossMinArea` equals `1 / 2`. -/
theorem affineLatticeCrossMinArea_stdIntBasis :
    affineLatticeCrossMinArea (EuclideanSpace.basisFun (Fin 3) ℝ 0)
      (EuclideanSpace.basisFun (Fin 3) ℝ 1) (EuclideanSpace.basisFun (Fin 3) ℝ 2) = 1 / 2 := by
  let e₀ := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let e₁ := EuclideanSpace.basisFun (Fin 3) ℝ 1
  let e₂ := EuclideanSpace.basisFun (Fin 3) ℝ 2
  have hc01 : cross3 e₀ e₁ = e₂ := by
    ext i
    fin_cases i <;>
      simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two, e₀, e₁, e₂,
        EuclideanSpace.basisFun_apply]
  have hc12 : cross3 e₁ e₂ = e₀ := by
    ext i
    fin_cases i <;>
      simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two, e₀, e₁, e₂,
        EuclideanSpace.basisFun_apply]
  have hc02 : cross3 e₀ e₂ = -e₁ := by
    ext i
    fin_cases i <;>
      simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two, e₀, e₁, e₂,
        EuclideanSpace.basisFun_apply]
  have hsub :
      linearLattice (cross3 e₀ e₁) (cross3 e₁ e₂) (cross3 e₀ e₂) =
        EuclideanLattice.stdIntLattice 3 := by
    ext x
    simp only [mem_linearLattice_iff]
    have hstd : x ∈ EuclideanLattice.stdIntLattice 3 ↔
        x ∈ linearLattice e₀ e₁ e₂ := by
      have h0 := affineLattice_stdIntBasis_eq
      have hx : x ∈ affineLattice 0 e₀ e₁ e₂ ↔ x ∈ (EuclideanLattice.stdIntLattice 3 : Set ℝ³) :=
        by rw [h0]
      rw [affineLattice_eq_vadd_linearLattice, zero_vadd] at hx
      exact hx.symm
    rw [hstd, mem_linearLattice_iff, hc01, hc12, hc02]
    constructor
    · rintro ⟨m, n, p, rfl⟩
      refine ⟨n, -p, m, ?_⟩
      simp only [smul_neg, neg_zsmul]
      abel
    · rintro ⟨m, n, p, rfl⟩
      refine ⟨p, m, -n, ?_⟩
      simp only [neg_zsmul, smul_neg, neg_neg]
      abel
  rw [affineLatticeCrossMinArea_def, affineLatticeMinDist_def]
  change (1 / 2 : ℝ) * EuclideanLattice.shortestVector
    (linearLattice (cross3 e₀ e₁) (cross3 e₁ e₂) (cross3 e₀ e₂)) = 1 / 2
  rw [hsub, EuclideanLattice.shortestVector_stdIntLattice (by decide), mul_one]

end AffineLattice3

/-! ### Lemma 9: Exact Chord Lengths and Triangle Area on a Helix -/

section HelixFormulas

private lemma dist_sq_circularHelix (a b u v : ℝ) :
    dist (circularHelix a b u) (circularHelix a b v) ^ 2 =
      4 * a ^ 2 * Real.sin ((v - u) / 2) ^ 2 + b ^ 2 * (v - u) ^ 2 := by
  have hdiff_cos :
      dist (circularHelix a b u) (circularHelix a b v) ^ 2 =
        a ^ 2 * (2 - 2 * (Real.cos v * Real.cos u + Real.sin v * Real.sin u)) +
          b ^ 2 * (v - u) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Fin.isValue, PiLp.sub_apply, circularHelix_apply_zero,
      circularHelix_apply_one, circularHelix_apply_two, Real.norm_eq_abs, sq_abs]
    linear_combination a ^ 2 * (Real.sin_sq_add_cos_sq u + Real.sin_sq_add_cos_sq v)
  have hcos_half : Real.cos (v - u) = 1 - 2 * Real.sin ((v - u) / 2) ^ 2 := by
    have htm := Real.cos_two_mul ((v - u) / 2)
    have h2 : 2 * ((v - u) / 2) = v - u := by ring
    have hcs : Real.cos ((v - u) / 2) ^ 2 = 1 - Real.sin ((v - u) / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq ((v - u) / 2)]
    rw [h2, hcs] at htm
    linarith
  rw [hdiff_cos, ← Real.cos_sub v u, hcos_half]
  ring

private lemma inner_circularHelix_sub (a b t₀ t₁ t₂ : ℝ) :
    ⟪circularHelix a b t₀ - circularHelix a b t₁,
        circularHelix a b t₂ - circularHelix a b t₁⟫ =
      -4 * a ^ 2 * Real.sin ((t₁ - t₀) / 2) * Real.sin ((t₂ - t₁) / 2) *
          Real.cos (((t₁ - t₀) + (t₂ - t₁)) / 2) -
        b ^ 2 * (t₁ - t₀) * (t₂ - t₁) := by
  let h₁ := t₁ - t₀
  let h₂ := t₂ - t₁
  have ht02 : t₂ - t₀ = h₁ + h₂ := by dsimp [h₁, h₂]; ring
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, PiLp.sub_apply,
    circularHelix_apply_zero, circularHelix_apply_one, circularHelix_apply_two]
  have h1 : Real.cos t₀ * Real.cos t₂ + Real.sin t₀ * Real.sin t₂ = Real.cos (h₁ + h₂) := by
    rw [mul_comm (Real.cos t₀), mul_comm (Real.sin t₀), ← Real.cos_sub t₂ t₀, ht02]
  have h2 : Real.cos t₁ * Real.cos t₂ + Real.sin t₁ * Real.sin t₂ = Real.cos h₂ := by
    rw [mul_comm (Real.cos t₁), mul_comm (Real.sin t₁), ← Real.cos_sub t₂ t₁]
  have h3 : Real.cos t₀ * Real.cos t₁ + Real.sin t₀ * Real.sin t₁ = Real.cos h₁ := by
    rw [mul_comm (Real.cos t₀), mul_comm (Real.sin t₀), ← Real.cos_sub t₁ t₀]
  have htrig :
      Real.cos (h₁ + h₂) - Real.cos h₂ - Real.cos h₁ + 1 =
        -4 * Real.sin (h₁ / 2) * Real.sin (h₂ / 2) * Real.cos ((h₁ + h₂) / 2) := by
    set u₁ := h₁ / 2
    set u₂ := h₂ / 2
    have ha : h₁ = 2 * u₁ := by dsimp [u₁]; ring
    have hb : h₂ = 2 * u₂ := by dsimp [u₂]; ring
    have hcos_sum :
        Real.cos (h₁ + h₂) = Real.cos h₁ * Real.cos h₂ - Real.sin h₁ * Real.sin h₂ :=
      Real.cos_add h₁ h₂
    have hcos_half :
        Real.cos ((h₁ + h₂) / 2) = Real.cos u₁ * Real.cos u₂ - Real.sin u₁ * Real.sin u₂ := by
      rw [show (h₁ + h₂) / 2 = u₁ + u₂ by dsimp [u₁, u₂]; ring]
      exact Real.cos_add u₁ u₂
    rw [hcos_sum, hcos_half, ha, hb]
    have hs1 : Real.cos u₁ ^ 2 = 1 - Real.sin u₁ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq u₁]
    have hs2 : Real.cos u₂ ^ 2 = 1 - Real.sin u₂ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq u₂]
    rw [Real.cos_two_mul, Real.cos_two_mul, Real.sin_two_mul, Real.sin_two_mul, hs1, hs2]
    ring
  have heq :
      (a * Real.cos t₀ - a * Real.cos t₁) * (a * Real.cos t₂ - a * Real.cos t₁) +
          (a * Real.sin t₀ - a * Real.sin t₁) * (a * Real.sin t₂ - a * Real.sin t₁) +
          (b * t₀ - b * t₁) * (b * t₂ - b * t₁) =
        a ^ 2 * ((Real.cos t₀ * Real.cos t₂ + Real.sin t₀ * Real.sin t₂) -
            (Real.cos t₁ * Real.cos t₂ + Real.sin t₁ * Real.sin t₂) -
            (Real.cos t₀ * Real.cos t₁ + Real.sin t₀ * Real.sin t₁) +
            (Real.cos t₁ ^ 2 + Real.sin t₁ ^ 2)) -
          b ^ 2 * (t₁ - t₀) * (t₂ - t₁) := by
    ring
  rw [heq, h1, h2, h3, show Real.cos t₁ ^ 2 + Real.sin t₁ ^ 2 = 1 from Real.cos_sq_add_sin_sq t₁,
    htrig]
  ring

private lemma sqrt_a_sq_add_b_sq {κ τ : ℝ} (hκ : 0 < κ) :
    √((κ / (κ ^ 2 + τ ^ 2)) ^ 2 + (τ / (κ ^ 2 + τ ^ 2)) ^ 2) = (√(κ ^ 2 + τ ^ 2))⁻¹ := by
  have hkt : 0 < κ ^ 2 + τ ^ 2 := by positivity
  have heq : (κ / (κ ^ 2 + τ ^ 2)) ^ 2 + (τ / (κ ^ 2 + τ ^ 2)) ^ 2 = (κ ^ 2 + τ ^ 2)⁻¹ := by
    field_simp [hkt.ne']
  rw [heq, Real.sqrt_inv]

/-- Exact chord-length formulas for three points $A_0, A_1, A_2$ on a unit-speed helix $\gamma$ of
curvature $\kappa > 0$ and torsion $\tau$ at arc-length parameters $s_0, s_1, s_2$. -/
theorem helix_dist_sq_eq {γ : ℝ → ℝ³} {κ τ s₀ s₁ s₂ : ℝ}
    (hγ : IsUnitSpeedHelix γ κ τ) :
    let a := κ / (κ ^ 2 + τ ^ 2)
    let b := τ / (κ ^ 2 + τ ^ 2)
    let t₀ := s₀ / √(a ^ 2 + b ^ 2)
    let t₁ := s₁ / √(a ^ 2 + b ^ 2)
    let t₂ := s₂ / √(a ^ 2 + b ^ 2)
    let h₁ := t₁ - t₀
    let h₂ := t₂ - t₁
    dist (γ s₀) (γ s₁) ^ 2 = 4 * a ^ 2 * Real.sin (h₁ / 2) ^ 2 + b ^ 2 * h₁ ^ 2 ∧
      dist (γ s₁) (γ s₂) ^ 2 = 4 * a ^ 2 * Real.sin (h₂ / 2) ^ 2 + b ^ 2 * h₂ ^ 2 ∧
      dist (γ s₀) (γ s₂) ^ 2 =
        4 * a ^ 2 * Real.sin ((h₁ + h₂) / 2) ^ 2 + b ^ 2 * (h₁ + h₂) ^ 2 := by
  obtain ⟨ρ, c, _, heq⟩ := hγ.exists_rigidMotion_eq_unitSpeedHelix
  have hκ := (isUnitSpeedHelix_iff.mp hγ).1
  have hdist_std : ∀ u v : ℝ,
      dist (γ u) (γ v) = dist (unitSpeedHelix κ τ u) (unitSpeedHelix κ τ v) := fun u v ↦ by
    rw [heq u, heq v, dist_add_right, ρ.dist_map]
  have ht_eq : ∀ s : ℝ,
      s / √((κ / (κ ^ 2 + τ ^ 2)) ^ 2 + (τ / (κ ^ 2 + τ ^ 2)) ^ 2) = s * √(κ ^ 2 + τ ^ 2) :=
    fun s ↦ by rw [sqrt_a_sq_add_b_sq hκ, div_inv_eq_mul]
  dsimp only
  simp only [hdist_std, unitSpeedHelix_def, ← ht_eq, dist_sq_circularHelix]
  refine ⟨trivial, trivial, ?_⟩
  have hsum : s₂ / √((κ / (κ ^ 2 + τ ^ 2)) ^ 2 + (τ / (κ ^ 2 + τ ^ 2)) ^ 2) -
        s₀ / √((κ / (κ ^ 2 + τ ^ 2)) ^ 2 + (τ / (κ ^ 2 + τ ^ 2)) ^ 2) =
      (s₁ / √((κ / (κ ^ 2 + τ ^ 2)) ^ 2 + (τ / (κ ^ 2 + τ ^ 2)) ^ 2) -
        s₀ / √((κ / (κ ^ 2 + τ ^ 2)) ^ 2 + (τ / (κ ^ 2 + τ ^ 2)) ^ 2)) +
      (s₂ / √((κ / (κ ^ 2 + τ ^ 2)) ^ 2 + (τ / (κ ^ 2 + τ ^ 2)) ^ 2) -
        s₁ / √((κ / (κ ^ 2 + τ ^ 2)) ^ 2 + (τ / (κ ^ 2 + τ ^ 2)) ^ 2)) := by ring
  rw [hsum]

/-- Exact decomposition of $(\mathrm{Area}(\triangle A_0 A_1 A_2))^2$ into
$(T_1 + T_2 + T_3) / 4$ on a unit-speed helix of curvature $\kappa > 0$ and torsion $\tau$ for
$s_0 < s_1 < s_2$. -/
theorem helix_triangleArea_sq_eq {γ : ℝ → ℝ³} {κ τ s₀ s₁ s₂ : ℝ}
    (hγ : IsUnitSpeedHelix γ κ τ) (hs₀₁ : s₀ < s₁) (hs₁₂ : s₁ < s₂) :
    let a := κ / (κ ^ 2 + τ ^ 2)
    let b := τ / (κ ^ 2 + τ ^ 2)
    let t₀ := s₀ / √(a ^ 2 + b ^ 2)
    let t₁ := s₁ / √(a ^ 2 + b ^ 2)
    let t₂ := s₂ / √(a ^ 2 + b ^ 2)
    let h₁ := t₁ - t₀
    let h₂ := t₂ - t₁
    let T₁ := 16 * a ^ 4 * Real.sin (h₁ / 2) ^ 2 * Real.sin (h₂ / 2) ^ 2 *
      Real.sin ((h₁ + h₂) / 2) ^ 2
    let T₂ := a ^ 2 * b ^ 2 * h₁ ^ 2 * h₂ ^ 2 *
      (Real.sin (h₂ / 2) / (h₂ / 2) - Real.sin (h₁ / 2) / (h₁ / 2)) ^ 2
    let T₃ := 16 * a ^ 2 * b ^ 2 * h₁ * h₂ * Real.sin (h₁ / 2) * Real.sin (h₂ / 2) *
      Real.sin ((h₁ + h₂) / 4) ^ 2
    triangleArea (γ s₀) (γ s₁) (γ s₂) ^ 2 = (T₁ + T₂ + T₃) / 4 := by
  extract_lets a b t₀ t₁ t₂ h₁ h₂ T₁ T₂ T₃
  obtain ⟨ρ, c, _, heq⟩ := hγ.exists_rigidMotion_eq_unitSpeedHelix
  have hκ := (isUnitSpeedHelix_iff.mp hγ).1
  have ht_eq : ∀ s : ℝ,
      s / √((κ / (κ ^ 2 + τ ^ 2)) ^ 2 + (τ / (κ ^ 2 + τ ^ 2)) ^ 2) = s * √(κ ^ 2 + τ ^ 2) :=
    fun s ↦ by rw [sqrt_a_sq_add_b_sq hκ, div_inv_eq_mul]
  have hkt : 0 < κ ^ 2 + τ ^ 2 := by positivity
  have hab_pos : 0 < √(a ^ 2 + b ^ 2) := by
    rw [show a = κ / (κ ^ 2 + τ ^ 2) from rfl, show b = τ / (κ ^ 2 + τ ^ 2) from rfl,
      sqrt_a_sq_add_b_sq hκ]
    exact inv_pos.mpr (Real.sqrt_pos.mpr hkt)
  have hh₁_pos : 0 < h₁ := by
    rw [show h₁ = (s₁ - s₀) / √(a ^ 2 + b ^ 2) by dsimp [h₁, t₀, t₁]; ring]
    exact div_pos (sub_pos.mpr hs₀₁) hab_pos
  have hh₂_pos : 0 < h₂ := by
    rw [show h₂ = (s₂ - s₁) / √(a ^ 2 + b ^ 2) by dsimp [h₂, t₁, t₂]; ring]
    exact div_pos (sub_pos.mpr hs₁₂) hab_pos
  have harea_eq :
      triangleArea (γ s₀) (γ s₁) (γ s₂) =
        triangleArea (circularHelix a b t₀) (circularHelix a b t₁) (circularHelix a b t₂) := by
    rw [heq s₀, heq s₁, heq s₂]
    have hrm := triangleArea_rigidMotion ρ.toLinearIsometry c
      (unitSpeedHelix κ τ s₀) (unitSpeedHelix κ τ s₁) (unitSpeedHelix κ τ s₂)
    change triangleArea (ρ (unitSpeedHelix κ τ s₀) + c) (ρ (unitSpeedHelix κ τ s₁) + c)
      (ρ (unitSpeedHelix κ τ s₂) + c) =
      triangleArea (unitSpeedHelix κ τ s₀) (unitSpeedHelix κ τ s₁) (unitSpeedHelix κ τ s₂) at hrm
    rw [hrm]
    simp only [unitSpeedHelix_def, ← ht_eq]
    rfl
  have hsq_nonneg :
      0 ≤ ‖circularHelix a b t₀ - circularHelix a b t₁‖ ^ 2 *
          ‖circularHelix a b t₂ - circularHelix a b t₁‖ ^ 2 -
          ⟪circularHelix a b t₀ - circularHelix a b t₁,
            circularHelix a b t₂ - circularHelix a b t₁⟫ ^ 2 := by
    rw [← norm_cross3_sq]
    exact sq_nonneg _
  rw [harea_eq, ← triangleArea_swap_left (circularHelix a b t₀) (circularHelix a b t₁)
    (circularHelix a b t₂), triangleArea_def, mul_pow, Real.sq_sqrt hsq_nonneg]
  have hnorm1 : ‖circularHelix a b t₀ - circularHelix a b t₁‖ ^ 2 =
      4 * a ^ 2 * Real.sin (h₁ / 2) ^ 2 + b ^ 2 * h₁ ^ 2 := by
    rw [← dist_eq_norm, dist_sq_circularHelix]
  have hnorm2 : ‖circularHelix a b t₂ - circularHelix a b t₁‖ ^ 2 =
      4 * a ^ 2 * Real.sin (h₂ / 2) ^ 2 + b ^ 2 * h₂ ^ 2 := by
    rw [← dist_eq_norm, dist_comm, dist_sq_circularHelix]
  have hinner :
      ⟪circularHelix a b t₀ - circularHelix a b t₁,
          circularHelix a b t₂ - circularHelix a b t₁⟫ =
        -4 * a ^ 2 * Real.sin (h₁ / 2) * Real.sin (h₂ / 2) * Real.cos ((h₁ + h₂) / 2) -
          b ^ 2 * h₁ * h₂ :=
    inner_circularHelix_sub a b t₀ t₁ t₂
  rw [hnorm1, hnorm2, hinner]
  have h1mc :
      1 - Real.cos ((h₁ + h₂) / 2) ^ 2 = Real.sin ((h₁ + h₂) / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq ((h₁ + h₂) / 2)]
  have hcos_quarter :
      1 - Real.cos ((h₁ + h₂) / 2) = 2 * Real.sin ((h₁ + h₂) / 4) ^ 2 := by
    have htm := Real.cos_two_mul ((h₁ + h₂) / 4)
    have h2 : 2 * ((h₁ + h₂) / 4) = (h₁ + h₂) / 2 := by ring
    have hcs : Real.cos ((h₁ + h₂) / 4) ^ 2 = 1 - Real.sin ((h₁ + h₂) / 4) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq ((h₁ + h₂) / 4)]
    rw [h2, hcs] at htm
    linarith
  have hpoly :
      (1 / 2 : ℝ) ^ 2 *
          ((4 * a ^ 2 * Real.sin (h₁ / 2) ^ 2 + b ^ 2 * h₁ ^ 2) *
              (4 * a ^ 2 * Real.sin (h₂ / 2) ^ 2 + b ^ 2 * h₂ ^ 2) -
            (-4 * a ^ 2 * Real.sin (h₁ / 2) * Real.sin (h₂ / 2) *
                Real.cos ((h₁ + h₂) / 2) - b ^ 2 * h₁ * h₂) ^ 2) =
        4 * a ^ 4 * Real.sin (h₁ / 2) ^ 2 * Real.sin (h₂ / 2) ^ 2 *
            (1 - Real.cos ((h₁ + h₂) / 2) ^ 2) +
          a ^ 2 * b ^ 2 * (h₁ * Real.sin (h₂ / 2) - h₂ * Real.sin (h₁ / 2)) ^ 2 +
          2 * a ^ 2 * b ^ 2 * h₁ * h₂ * Real.sin (h₁ / 2) * Real.sin (h₂ / 2) *
            (1 - Real.cos ((h₁ + h₂) / 2)) := by
    ring
  have hT2_alg :
      a ^ 2 * b ^ 2 * h₁ ^ 2 * h₂ ^ 2 *
          (Real.sin (h₂ / 2) / (h₂ / 2) - Real.sin (h₁ / 2) / (h₁ / 2)) ^ 2 =
        4 * a ^ 2 * b ^ 2 * (h₁ * Real.sin (h₂ / 2) - h₂ * Real.sin (h₁ / 2)) ^ 2 := by
    field_simp [hh₁_pos.ne', hh₂_pos.ne']
    ring
  dsimp only [T₁, T₂, T₃]
  rw [hT2_alg, hpoly, h1mc, hcos_quarter]
  ring

/-- Strict chord-below-arclength bound on a unit-speed helix of curvature $\kappa > 0$ and
torsion $\tau$: for any $s_0 < s_1$, $\mathrm{dist}(\gamma(s_0), \gamma(s_1)) < s_1 - s_0$. -/
theorem helix_dist_lt_arclength {γ : ℝ → ℝ³} {κ τ s₀ s₁ : ℝ}
    (hγ : IsUnitSpeedHelix γ κ τ) (hs : s₀ < s₁) :
    dist (γ s₀) (γ s₁) < s₁ - s₀ := by
  have hκ := (isUnitSpeedHelix_iff.mp hγ).1
  let a := κ / (κ ^ 2 + τ ^ 2)
  let b := τ / (κ ^ 2 + τ ^ 2)
  have hkt : 0 < κ ^ 2 + τ ^ 2 := by positivity
  have ha : 0 < a := div_pos hκ hkt
  have hab_pos : 0 < √(a ^ 2 + b ^ 2) := by
    rw [sqrt_a_sq_add_b_sq hκ]
    exact inv_pos.mpr (Real.sqrt_pos.mpr hkt)
  obtain ⟨hd, _, _⟩ := helix_dist_sq_eq (s₀ := s₀) (s₁ := s₁) (s₂ := s₁ + 1) hγ
  let t₀ := s₀ / √(a ^ 2 + b ^ 2)
  let t₁ := s₁ / √(a ^ 2 + b ^ 2)
  let h₁ := t₁ - t₀
  have hh₁ : 0 < h₁ := by
    rw [show h₁ = (s₁ - s₀) / √(a ^ 2 + b ^ 2) by dsimp [h₁, t₀, t₁]; ring]
    exact div_pos (sub_pos.mpr hs) hab_pos
  have hsin_lt : |Real.sin (h₁ / 2)| < h₁ / 2 := by
    have hu : 0 < h₁ / 2 := by linarith
    by_cases hu1 : h₁ / 2 ≤ 1
    · by_cases hsn : 0 ≤ Real.sin (h₁ / 2)
      · rw [abs_of_nonneg hsn]; exact Real.sin_lt hu
      · have hpos : 0 < Real.sin (h₁ / 2) :=
          Real.sin_pos_of_pos_of_lt_pi hu (by linarith [Real.two_le_pi])
        linarith
    · exact (Real.abs_sin_le_one _).trans_lt (lt_of_not_ge hu1)
  have hsin_sq_lt : 4 * a ^ 2 * Real.sin (h₁ / 2) ^ 2 < a ^ 2 * h₁ ^ 2 := by
    have hsq : Real.sin (h₁ / 2) ^ 2 < (h₁ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (h₁ / 2))]
      exact sq_lt_sq' (by linarith [abs_nonneg (Real.sin (h₁ / 2)), hsin_lt]) hsin_lt
    have : 4 * a ^ 2 * Real.sin (h₁ / 2) ^ 2 < 4 * a ^ 2 * (h₁ / 2) ^ 2 :=
      mul_lt_mul_of_pos_left hsq (by positivity)
    linarith
  have hsq_lt : dist (γ s₀) (γ s₁) ^ 2 < (s₁ - s₀) ^ 2 := by
    have hs_eq : (s₁ - s₀) ^ 2 = (a ^ 2 + b ^ 2) * h₁ ^ 2 := by
      have hsub : s₁ - s₀ = √(a ^ 2 + b ^ 2) * h₁ := by
        dsimp [h₁, t₀, t₁]
        field_simp [hab_pos.ne']
      rw [hsub, mul_pow, Real.sq_sqrt (by positivity)]
    change dist (γ s₀) (γ s₁) ^ 2 = 4 * a ^ 2 * Real.sin (h₁ / 2) ^ 2 + b ^ 2 * h₁ ^ 2 at hd
    rw [hd, hs_eq]
    linarith
  exact (sq_lt_sq₀ dist_nonneg (sub_pos.mpr hs).le).mp hsq_lt

end HelixFormulas

end Papers.arxiv_2303_00545
