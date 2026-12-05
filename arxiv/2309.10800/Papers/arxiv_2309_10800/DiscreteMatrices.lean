module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Xianfeng David Gu,
   Tzu-Chieh Wei, "Quantum Algorithm for Estimating Betti Numbers Using Cohomology Approach",
   arXiv:2309.10800, https://arxiv.org/abs/2309.10800. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cell
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Input Model, Discrete Hodge Operators, and Refutations of Lemmas 1 and 2

This module formalizes:

1. **Input Model (`Section II.A`, `main.tex:177-200`)**: the simplex-intersection oracle `f`,
   adjacency matrices `F_r`, and face-incidence matrices `G_{r+1}` on any finite
   `AbstractSimplicialComplex`, together with exact row-sparsity and closed-surface
   double-counting (`3 |S₂| = 2 |S₁|`, `|S₂| ≥ 4`, `|S₁| ≥ 6`).
2. **Poincaré Dual Cell Construction (`lemma: poincaredualityconstruction`, `main.tex:1425-1442`)**:
   built directly on `TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision K`, proving
   downward closure, barycenter intersection, and the dimension bound `card ≤ n - r + 1`.
3. **Discrete Hodge Star, Weighted Codifferential & Geometry Constants (`lemma: discreteform`,
   `lemma: generalcodiffoperator`, `main.tex:1216-1231`, `1280-1286`, `1458-1483`, `1553-1559`)**:
   exact diagonal Hodge star `★_r`, inverse sign `(-1)^(r(n-r))`, exact weighted adjointness
   `⟨d α, β⟩_{r+1} = ⟨α, δ β⟩_r`, 2D equilateral triangle area `√3 a² / 4` (noting the factor-of-2
   typo `√3 a² / 2` at `main.tex:1283`), and exact 3D regular tetrahedron dual-edge calculation
   `a / √6` (`main.tex:1559`).
4. **Refutation & Exact Formulas for Lemma 1 (`lemma: ACP`, `main.tex:622-630`, `1343-1388`)**:
   for **every** closed triangulated 2-manifold `K` (`IsClosedSurfaceTriangulation K`, inhabited
   unconditionally by the tetrahedron boundary `∂Δ³`), we prove:
   - Exact Frobenius norms: `‖A‖_F = √(48 |S₂|)`, `‖C‖_F = √(3 |S₂|)`, `‖P‖_F = √(8 |S₁|)`;
   - Literal disproofs of all three claims in Lemma 1: `‖A‖_F ≠ √40 |S₂|`, `‖C‖_F ≠ √3 |S₂|`,
     and `‖P‖_F ≠ √2 |S₁|`;
   - Singularity of `A` and `K`: `A *ᵥ 1 = 0`, `det A = 0`, `¬ IsUnit A`, and `K *ᵥ 1 = 0`,
     `det K = 0`, `¬ IsUnit K` (refuting literal inverses `A⁻¹`, `K⁻¹` at `main.tex:619`, `661`).
5. **Refutation of Lemma 2 (`lemma: generallinearequation`, `main.tex:745-748`)**:
   - `|S₂| ≠ |S₁|` on every closed triangulated 2-manifold (refuting size `|S_r| × |S_r|`);
   - Unbounded row sparsity at `r = 0`: on the explicit closed triangulated 2-sphere bipyramid
     `bipyramidComplex m` (`m ≥ 3`), the north pole vertex has degree `m`, so `P⁰` has row sparsity
     `≥ m` (refuting `O(r)` sparsity).
-/

public section

namespace Papers.arxiv_2309_10800

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

section InputModelAndClosedSurfaces

variable {ι : Type*}

/-- Simplex-intersection indicator `f(σ, τ)` (`main.tex:181-185`): `true` iff `σ ∩ τ ≠ ∅`. -/
def simplexIntersects [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (σ τ : TauCeti.SetLike.Face K) : Bool :=
  decide (¬ Disjoint σ.1 τ.1)

/-- The `r`-simplex face-adjacency matrix `F_r` (`main.tex:186`): entry `(i, j)` is `1` iff
`i ≠ j` and the `r`-simplices `i, j` share a common `(r-1)`-face (`|i ∩ j| = r`), else `0`. -/
def simplexAdjMatrix [DecidableEq ι] (K : AbstractSimplicialComplex ι) (r : ℕ) :
    Matrix (AbstractSimplicialComplex.RealizationCell K r)
      (AbstractSimplicialComplex.RealizationCell K r) ℝ :=
  Matrix.of fun i j => if i ≠ j ∧ (i.1.1 ∩ j.1.1).card = r then 1 else 0

/-- The face-incidence matrix `G_{r+1}` (`main.tex:186`): entry `(i, j)` is `1` iff the
`r`-simplex `j` is a face of the `(r+1)`-simplex `i` (`j ⊆ i`), else `0`. -/
def simplexIncMatrix [DecidableEq ι] (K : AbstractSimplicialComplex ι) (r : ℕ) :
    Matrix (AbstractSimplicialComplex.RealizationCell K (r + 1))
      (AbstractSimplicialComplex.RealizationCell K r) ℝ :=
  Matrix.of fun i j => if j.1.1 ⊆ i.1.1 then 1 else 0

/-- `F_r` is symmetric (`main.tex:186`). -/
theorem simplexAdjMatrix_transpose [DecidableEq ι] (K : AbstractSimplicialComplex ι) (r : ℕ) :
    (simplexAdjMatrix K r)ᵀ = simplexAdjMatrix K r := by
  ext i j
  simp only [Matrix.transpose_apply, simplexAdjMatrix, Matrix.of_apply, Finset.inter_comm,
    ne_comm]

/-- Every row of `G_{r+1}` has exactly `r + 2` nonzero entries (each `(r+1)`-simplex has `r + 2`
codimension-1 faces; `main.tex:186`, `191`, `1520`). -/
theorem simplexIncMatrix_row_support_card [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (r : ℕ)
    [Fintype (AbstractSimplicialComplex.RealizationCell K r)]
    (c : AbstractSimplicialComplex.RealizationCell K (r + 1)) :
    (Finset.univ.filter fun d : AbstractSimplicialComplex.RealizationCell K r =>
      simplexIncMatrix K r c d ≠ 0).card = r + 2 := by
  classical
  have hset :
      (Finset.univ.filter fun d : AbstractSimplicialComplex.RealizationCell K r =>
        simplexIncMatrix K r c d ≠ 0) =
      Finset.univ.image c.face := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, simplexIncMatrix, Matrix.of_apply,
      ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, Classical.not_not, Finset.mem_image]
    exact (c.exists_face_eq_iff_subset d).symm
  rw [hset, Finset.card_image_of_injective _ c.face_injective, Finset.card_univ, Fintype.card_fin]

/-- A finite `AbstractSimplicialComplex` is a **closed triangulated 2-manifold (pseudomanifold)**
if it has at least one 2-simplex, no 3-simplices, and every 1-simplex (edge) is a face of exactly
two distinct 2-simplices (triangles) (`main.tex:186`, `816`). -/
structure IsClosedSurfaceTriangulation (K : AbstractSimplicialComplex ι) : Prop where
  nonempty_faces : Nonempty (AbstractSimplicialComplex.RealizationCell K 2)
  no_three_simplices : IsEmpty (AbstractSimplicialComplex.RealizationCell K 3)
  edge_in_two_faces :
    ∀ e : AbstractSimplicialComplex.RealizationCell K 1,
      ∃ f₁ f₂ : AbstractSimplicialComplex.RealizationCell K 2,
        f₁ ≠ f₂ ∧
        ∀ f : AbstractSimplicialComplex.RealizationCell K 2,
          e.1.1 ⊆ f.1.1 ↔ f = f₁ ∨ f = f₂

/-- Equivalent finset-cardinality form of `edge_in_two_faces`. -/
theorem IsClosedSurfaceTriangulation.card_faces_containing_edge [DecidableEq ι]
    {K : AbstractSimplicialComplex ι}
    (hK : IsClosedSurfaceTriangulation K)
    [Fintype (AbstractSimplicialComplex.RealizationCell K 2)]
    (e : AbstractSimplicialComplex.RealizationCell K 1) :
    (Finset.univ.filter fun f : AbstractSimplicialComplex.RealizationCell K 2 =>
      e.1.1 ⊆ f.1.1).card = 2 := by
  obtain ⟨f₁, f₂, hne, hiff⟩ := hK.edge_in_two_faces e
  have hset :
      (Finset.univ.filter fun f : AbstractSimplicialComplex.RealizationCell K 2 =>
        e.1.1 ⊆ f.1.1) = {f₁, f₂} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact hiff f
  rw [hset, Finset.card_pair hne]

/-- Two distinct 2-simplices share at most one 1-simplex (edge). -/
theorem unique_shared_edge_of_ne_faces {K : AbstractSimplicialComplex ι}
    {f₁ f₂ : AbstractSimplicialComplex.RealizationCell K 2} (hne : f₁ ≠ f₂)
    {e₁ e₂ : AbstractSimplicialComplex.RealizationCell K 1}
    (h11 : e₁.1.1 ⊆ f₁.1.1) (h12 : e₁.1.1 ⊆ f₂.1.1)
    (h21 : e₂.1.1 ⊆ f₁.1.1) (h22 : e₂.1.1 ⊆ f₂.1.1) :
    e₁ = e₂ := by
  classical
  by_contra he
  have hne_set : e₁.1.1 ≠ e₂.1.1 := fun h => he (AbstractSimplicialComplex.RealizationCell.ext h)
  have hsub1 : e₁.1.1 ∪ e₂.1.1 ⊆ f₁.1.1 := Finset.union_subset h11 h21
  have hsub2 : e₁.1.1 ∪ e₂.1.1 ⊆ f₂.1.1 := Finset.union_subset h12 h22
  have hcard_ge : 3 ≤ (e₁.1.1 ∪ e₂.1.1).card := by
    have hlt : e₁.1.1.card < (e₁.1.1 ∪ e₂.1.1).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_union_left, ?_⟩
      intro heq
      have h21' : e₂.1.1 ⊆ e₁.1.1 := by
        rw [heq]; exact Finset.subset_union_right
      exact hne_set ((Finset.eq_of_subset_of_card_le h21' (by rw [e₁.2, e₂.2])).symm)
    rw [e₁.2] at hlt
    omega
  have hf1 : e₁.1.1 ∪ e₂.1.1 = f₁.1.1 :=
    Finset.eq_of_subset_of_card_le hsub1 (by rw [f₁.2]; exact hcard_ge)
  have hf2 : e₁.1.1 ∪ e₂.1.1 = f₂.1.1 :=
    Finset.eq_of_subset_of_card_le hsub2 (by rw [f₂.2]; exact hcard_ge)
  exact hne (AbstractSimplicialComplex.RealizationCell.ext (hf1.symm.trans hf2))

/-- In any closed triangulated 2-manifold, every 2-simplex has exactly `3` distinct adjacent
2-simplices sharing an edge with it (`main.tex:186`, `626`). -/
theorem card_adjacent_faces_eq_three [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (hK : IsClosedSurfaceTriangulation K)
    [Fintype (AbstractSimplicialComplex.RealizationCell K 2)]
    (f : AbstractSimplicialComplex.RealizationCell K 2) :
    (Finset.univ.filter fun g : AbstractSimplicialComplex.RealizationCell K 2 =>
      g ≠ f ∧ (f.1.1 ∩ g.1.1).card = 2).card = 3 := by
  classical
  have hex : ∀ j : Fin 3,
      ∃! g : AbstractSimplicialComplex.RealizationCell K 2,
        g ≠ f ∧ (f.face j).1.1 ⊆ g.1.1 := by
    intro j
    obtain ⟨f₁, f₂, hne, hiff⟩ := hK.edge_in_two_faces (f.face j)
    have hf_sub : (f.face j).1.1 ⊆ f.1.1 := by
      rw [AbstractSimplicialComplex.RealizationCell.face_val]; exact Finset.erase_subset _ _
    rcases (hiff f).mp hf_sub with rfl | rfl
    · refine ⟨f₂, ⟨hne.symm, (hiff f₂).mpr (Or.inr rfl)⟩, ?_⟩
      rintro g ⟨hgne, hgsub⟩
      rcases (hiff g).mp hgsub with rfl | rfl
      · exact absurd rfl hgne
      · rfl
    · refine ⟨f₁, ⟨hne, (hiff f₁).mpr (Or.inl rfl)⟩, ?_⟩
      rintro g ⟨hgne, hgsub⟩
      rcases (hiff g).mp hgsub with rfl | rfl
      · rfl
      · exact absurd rfl hgne
  choose adj hadj hadj_uniq using hex
  have hinj : Function.Injective adj := by
    intro j₁ j₂ heq
    have hsub1 : (f.face j₁).1.1 ⊆ f.1.1 := by
      rw [AbstractSimplicialComplex.RealizationCell.face_val]; exact Finset.erase_subset _ _
    have hsub2 : (f.face j₂).1.1 ⊆ f.1.1 := by
      rw [AbstractSimplicialComplex.RealizationCell.face_val]; exact Finset.erase_subset _ _
    have hedge : f.face j₁ = f.face j₂ :=
      unique_shared_edge_of_ne_faces (hadj j₁).1.symm hsub1 (hadj j₁).2 hsub2 (heq ▸ (hadj j₂).2)
    exact f.face_injective hedge
  have hset :
      (Finset.univ.filter fun g : AbstractSimplicialComplex.RealizationCell K 2 =>
        g ≠ f ∧ (f.1.1 ∩ g.1.1).card = 2) =
      Finset.univ.image adj := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hgne, hcard2⟩
      have hne_inter : (f.1.1 ∩ g.1.1).Nonempty := Finset.card_pos.mp (by omega)
      have hmemK : f.1.1 ∩ g.1.1 ∈ K :=
        (K.isRelLowerSet_faces f.1.2).2 Finset.inter_subset_left hne_inter
      let e : AbstractSimplicialComplex.RealizationCell K 1 := ⟨⟨f.1.1 ∩ g.1.1, hmemK⟩, hcard2⟩
      obtain ⟨j, hj⟩ := (f.exists_face_eq_iff_subset e).mpr Finset.inter_subset_left
      refine ⟨j, ?_⟩
      symm
      apply hadj_uniq j g
      refine ⟨hgne, ?_⟩
      rw [hj]
      exact Finset.inter_subset_right
    · rintro ⟨j, rfl⟩
      refine ⟨(hadj j).1, ?_⟩
      have hsub_inter : (f.face j).1.1 ⊆ f.1.1 ∩ (adj j).1.1 :=
        Finset.subset_inter (by
          rw [AbstractSimplicialComplex.RealizationCell.face_val]; exact Finset.erase_subset _ _)
          (hadj j).2
      have hle : 2 ≤ (f.1.1 ∩ (adj j).1.1).card := by
        simpa only [(f.face j).2] using Finset.card_le_card hsub_inter
      have hlt : (f.1.1 ∩ (adj j).1.1).card < 3 := by
        have hss : f.1.1 ∩ (adj j).1.1 ⊂ f.1.1 := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.inter_subset_left, ?_⟩
          intro heq
          have hsub : f.1.1 ⊆ (adj j).1.1 := by
            rw [← heq]; exact Finset.inter_subset_right
          have heqf : f.1.1 = (adj j).1.1 :=
            Finset.eq_of_subset_of_card_le hsub (by rw [f.2, (adj j).2])
          exact (hadj j).1 (AbstractSimplicialComplex.RealizationCell.ext heqf.symm)
        simpa only [f.2] using Finset.card_lt_card hss
      omega
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Double-counting edge-face incidences in a closed triangulated 2-manifold:
`3 |S₂| = 2 |S₁|`. -/
theorem three_mul_card_faces_eq_two_mul_card_edges [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (hK : IsClosedSurfaceTriangulation K)
    [Fintype (AbstractSimplicialComplex.RealizationCell K 1)]
    [Fintype (AbstractSimplicialComplex.RealizationCell K 2)] :
    3 * Fintype.card (AbstractSimplicialComplex.RealizationCell K 2) =
      2 * Fintype.card (AbstractSimplicialComplex.RealizationCell K 1) := by
  classical
  have h1 :
      ∑ f : AbstractSimplicialComplex.RealizationCell K 2,
        ∑ e : AbstractSimplicialComplex.RealizationCell K 1,
          (if e.1.1 ⊆ f.1.1 then (1 : ℕ) else 0) =
      3 * Fintype.card (AbstractSimplicialComplex.RealizationCell K 2) := by
    have hrow : ∀ f : AbstractSimplicialComplex.RealizationCell K 2,
        ∑ e : AbstractSimplicialComplex.RealizationCell K 1,
          (if e.1.1 ⊆ f.1.1 then (1 : ℕ) else 0) = 3 := by
      intro f
      rw [← Finset.card_filter]
      have h := simplexIncMatrix_row_support_card K 1 f
      convert h using 2
      ext e
      simp [simplexIncMatrix]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have h2 :
      ∑ e : AbstractSimplicialComplex.RealizationCell K 1,
        ∑ f : AbstractSimplicialComplex.RealizationCell K 2,
          (if e.1.1 ⊆ f.1.1 then (1 : ℕ) else 0) =
      2 * Fintype.card (AbstractSimplicialComplex.RealizationCell K 1) := by
    have hcol : ∀ e : AbstractSimplicialComplex.RealizationCell K 1,
        ∑ f : AbstractSimplicialComplex.RealizationCell K 2,
          (if e.1.1 ⊆ f.1.1 then (1 : ℕ) else 0) = 2 := by
      intro e
      rw [← Finset.card_filter]
      exact hK.card_faces_containing_edge e
    simp_rw [hcol, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [← h1, ← h2, Finset.sum_comm]

/-- Every closed triangulated 2-manifold has at least `4` triangular faces. -/
theorem four_le_card_faces [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (hK : IsClosedSurfaceTriangulation K)
    [Fintype (AbstractSimplicialComplex.RealizationCell K 2)] :
    4 ≤ Fintype.card (AbstractSimplicialComplex.RealizationCell K 2) := by
  classical
  obtain ⟨f⟩ := hK.nonempty_faces
  set S := Finset.univ.filter fun g : AbstractSimplicialComplex.RealizationCell K 2 =>
    g ≠ f ∧ (f.1.1 ∩ g.1.1).card = 2
  have hScard : S.card = 3 := card_adjacent_faces_eq_three hK f
  have hf_notMem : f ∉ S := by simp [S]
  have hcard_ins : (insert f S).card = 4 := by
    rw [Finset.card_insert_of_notMem hf_notMem, hScard]
  rw [← hcard_ins]
  exact Finset.card_le_univ _

/-- Every closed triangulated 2-manifold has at least `4` faces and at least `6` edges. -/
theorem four_le_card_faces_and_six_le_card_edges [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (hK : IsClosedSurfaceTriangulation K)
    [Fintype (AbstractSimplicialComplex.RealizationCell K 1)]
    [Fintype (AbstractSimplicialComplex.RealizationCell K 2)] :
    4 ≤ Fintype.card (AbstractSimplicialComplex.RealizationCell K 2) ∧
      6 ≤ Fintype.card (AbstractSimplicialComplex.RealizationCell K 1) := by
  have h4 := four_le_card_faces hK
  have h32 := three_mul_card_faces_eq_two_mul_card_edges hK
  exact ⟨h4, by omega⟩

end InputModelAndClosedSurfaces

section PoincareDualAndDiscreteHodgeStar

variable {ι : Type*}

/-- **Poincaré Dual Cell (`lemma: poincaredualityconstruction`, `main.tex:1425-1442`)**:
The dual cell `σ̄` of a face `σ` of `K` is the subcomplex of `TauCeti`'s barycentric subdivision
`barycentricSubdivision K` consisting of chains of faces `σ ⊆ τ₁ ⊂ ⋯ ⊂ τ_k` all containing `σ`. -/
def poincareDualCell (K : AbstractSimplicialComplex ι) (σ : TauCeti.SetLike.Face K) :
    Set (Finset (TauCeti.SetLike.Face K)) :=
  {ρ | ρ ∈ TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex ∧
    ∀ τ ∈ ρ, σ.1 ⊆ τ.1}

/-- The Poincaré dual cell is downward-closed (a subcomplex of the barycentric subdivision). -/
theorem poincareDualCell_down_closed (K : AbstractSimplicialComplex ι)
    (σ : TauCeti.SetLike.Face K) {ρ ρ' : Finset (TauCeti.SetLike.Face K)}
    (hρ : ρ ∈ poincareDualCell K σ) (hsub : ρ' ⊆ ρ) (hne : ρ'.Nonempty) :
    ρ' ∈ poincareDualCell K σ :=
  ⟨((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    K.toPreAbstractSimplicialComplex).isRelLowerSet_faces hρ.1).2 hsub hne,
    fun τ hτ => hρ.2 τ (hsub hτ)⟩

/-- The barycenter `{σ}` belongs to the dual cell `σ̄` (`main.tex:1440`). -/
theorem singleton_mem_poincareDualCell (K : AbstractSimplicialComplex ι)
    (σ : TauCeti.SetLike.Face K) :
    {σ} ∈ poincareDualCell K σ := by
  refine ⟨(TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    K.toPreAbstractSimplicialComplex).singleton_mem σ, ?_⟩
  intro τ hτ
  rw [Finset.mem_singleton.mp hτ]

/-- **Dimension bound of the Poincaré dual cell (`main.tex:1440`)**:
If every simplex of `K` has dimension `≤ n` (card `≤ n + 1`) and `σ` is an `r`-simplex (card
`r + 1`), then every simplex `ρ` of the dual cell `σ̄` has at most `n - r + 1` vertices (dimension
`≤ n - r`). -/
theorem card_le_of_mem_poincareDualCell (K : AbstractSimplicialComplex ι) {n r : ℕ}
    (hdim : ∀ τ : TauCeti.SetLike.Face K, τ.1.card ≤ n + 1)
    {σ : TauCeti.SetLike.Face K} (hσ : σ.1.card = r + 1)
    {ρ : Finset (TauCeti.SetLike.Face K)} (hρ : ρ ∈ poincareDualCell K σ) :
    ρ.card ≤ n - r + 1 := by
  classical
  have hinj : Set.InjOn (fun τ : TauCeti.SetLike.Face K => τ.1.card) (ρ : Set _) := by
    intro τ₁ hτ₁ τ₂ hτ₂ hcard
    have hcomp :=
      TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
        hρ.1 hτ₁ hτ₂
    rcases hcomp with hsub | hsub
    · exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard.ge)
    · exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
  have hsubIcc :
      ρ.image (fun τ : TauCeti.SetLike.Face K => τ.1.card) ⊆ Finset.Icc (r + 1) (n + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨τ, hτ, rfl⟩
    rw [Finset.mem_Icc]
    refine ⟨?_, hdim τ⟩
    rw [← hσ]
    exact Finset.card_le_card (hρ.2 τ hτ)
  have hle := Finset.card_le_card hsubIcc
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at hle
  have hrn : r ≤ n := by
    have := hdim σ
    omega
  omega

/-- Weighted discrete inner product `⟨x, y⟩_w = ∑ i, w i * x i * y i`. -/
def weightedInner {α : Type*} [Fintype α] (w : α → ℝ) (x y : α → ℝ) : ℝ :=
  ∑ i : α, w i * x i * y i

/-- Diagonal Hodge star scaling `(★ ω)(σ) = (dual σ / primal σ) * ω(σ)` (`main.tex:1467`). -/
def discreteHodgeStar {α : Type*} (primal dual : α → ℝ) (ω : α → ℝ) : α → ℝ :=
  fun σ => (dual σ / primal σ) * ω σ

/-- Exact ratio identity `ω(σ) / |σ| = (★ ω)(σ̄) / |σ̄|` (`main.tex:1467`). -/
theorem discreteHodgeStar_ratio {α : Type*} (primal dual : α → ℝ) (ω : α → ℝ) (σ : α)
    (hp : primal σ ≠ 0) (hd : dual σ ≠ 0) :
    ω σ / primal σ = discreteHodgeStar primal dual ω σ / dual σ := by
  simp only [discreteHodgeStar]
  field_simp [hp, hd]

/-- The inverse Hodge star sign identity `((-1)^(r*(n-r)))^2 = 1` (`main.tex:1463`). -/
theorem hodgeStar_sign_sq (r n : ℕ) :
    ((-1 : ℝ) ^ (r * (n - r))) * ((-1 : ℝ) ^ (r * (n - r))) = 1 := by
  rw [← sq, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- Weighted discrete codifferential `δ = W_r⁻¹ dᵀ W_{r+1}` (`main.tex:1479`):
`(δ Ω)(σ) = (primal_r σ / dual_r σ) * ∑ τ, d(τ, σ) * (dual_{r+1} τ / primal_{r+1} τ) * Ω τ`. -/
def weightedCodiff {α β : Type*} [Fintype β]
    (primal_r dual_r : α → ℝ) (primal_s dual_s : β → ℝ)
    (dMat : Matrix β α ℝ) (Ω : β → ℝ) : α → ℝ :=
  fun σ => (primal_r σ / dual_r σ) *
    ∑ τ : β, dMat τ σ * (dual_s τ / primal_s τ) * Ω τ

/-- **Exact metric adjointness of the discrete codifferential**:
`⟨d ω, Ω⟩_{r+1} = ⟨ω, δ Ω⟩_r` with respect to the Hodge-star weighted inner products. -/
theorem weightedInner_d_eq_weightedInner_codiff {α β : Type*} [Fintype α] [Fintype β]
    (primal_r dual_r : α → ℝ) (primal_s dual_s : β → ℝ)
    (hpr : ∀ σ, primal_r σ ≠ 0) (hdr : ∀ σ, dual_r σ ≠ 0)
    (dMat : Matrix β α ℝ) (ω : α → ℝ) (Ω : β → ℝ) :
    weightedInner (fun τ => dual_s τ / primal_s τ) (dMat *ᵥ ω) Ω =
      weightedInner (fun σ => dual_r σ / primal_r σ) ω
        (weightedCodiff primal_r dual_r primal_s dual_s dMat Ω) := by
  simp only [weightedInner, weightedCodiff, Matrix.mulVec, dotProduct]
  have h1 : ∀ τ : β,
      dual_s τ / primal_s τ * (∑ σ : α, dMat τ σ * ω σ) * Ω τ =
      ∑ σ : α, (dual_s τ / primal_s τ) * dMat τ σ * ω σ * Ω τ := by
    intro τ
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => by ring
  have h2 : ∀ σ : α,
      dual_r σ / primal_r σ * ω σ *
        (primal_r σ / dual_r σ * ∑ τ : β, dMat τ σ * (dual_s τ / primal_s τ) * Ω τ) =
      ∑ τ : β, (dual_s τ / primal_s τ) * dMat τ σ * ω σ * Ω τ := by
    intro σ
    have hcancel : (dual_r σ / primal_r σ) * (primal_r σ / dual_r σ) = 1 := by
      field_simp [hpr σ, hdr σ]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    calc
      dual_r σ / primal_r σ * ω σ *
          (primal_r σ / dual_r σ * (dMat τ σ * (dual_s τ / primal_s τ) * Ω τ))
          = ((dual_r σ / primal_r σ) * (primal_r σ / dual_r σ)) *
            ((dual_s τ / primal_s τ) * dMat τ σ * ω σ * Ω τ) := by ring
      _ = _ := by rw [hcancel, one_mul]
  simp_rw [h1, h2]
  exact Finset.sum_comm

/-- **2D Equilateral Geometry Constants (`main.tex:207`, `1281-1286`)**:
For an equilateral triangle of side `a > 0`, the cotangent edge weight is `w = 1/√3`
(`main.tex:1281`), the true triangle area is `|f| = √3 a² / 4` (`main.tex:207`, NOT `√3 a² / 2`
as miswritten at `main.tex:1283`), and therefore `1 / (w * |f|) = 4 / a²` (equals `4` at `a = 1`,
not `2` as at `main.tex:1286`). -/
theorem equilateral_2d_constants (a : ℝ) (ha : 0 < a) :
    let w : ℝ := (1 / 2) * (Real.cot (Real.pi / 3) + Real.cot (Real.pi / 3))
    let area : ℝ := Real.sqrt 3 / 4 * a ^ 2
    w = 1 / Real.sqrt 3 ∧ 1 / (w * area) = 4 / a ^ 2 := by
  intro w area
  have hcot : Real.cot (Real.pi / 3) = 1 / Real.sqrt 3 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    field_simp
  have hw : w = 1 / Real.sqrt 3 := by
    dsimp only [w]
    rw [hcot]
    ring
  refine ⟨hw, ?_⟩
  rw [hw]
  dsimp only [area]
  have hsq : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hsq, ha.ne']

/-- **3D Regular Tetrahedron Geometry Constants (`main.tex:1559`)**:
For two regular tetrahedra of edge length `a > 0` sharing a triangular face `σ`, the face area is
`|σ| = √3 a² / 4`, the tetrahedron volume is `V = a³ / (6√2)`, the circumcenter-to-circumcenter
dual edge length is `2 * √(R² - r_f²) = a / √6` (`R = a√6/4`, `r_f = a/√3`), and the coefficient
`(|σ| / |oō|) * (1 / V)` equals `9 / a²`. -/
theorem regular_tetrahedron_3d_constants (a : ℝ) (ha : 0 < a) :
    let R : ℝ := a * Real.sqrt 6 / 4
    let r_f : ℝ := a / Real.sqrt 3
    let dualLen : ℝ := 2 * Real.sqrt (R ^ 2 - r_f ^ 2)
    let faceArea : ℝ := Real.sqrt 3 * a ^ 2 / 4
    let vol : ℝ := a ^ 3 / (6 * Real.sqrt 2)
    dualLen = a / Real.sqrt 6 ∧ (faceArea / dualLen) * (1 / vol) = 9 / a ^ 2 := by
  intro R r_f dualLen faceArea vol
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hdiff : R ^ 2 - r_f ^ 2 = (a / (2 * Real.sqrt 6)) ^ 2 := by
    dsimp only [R, r_f]
    rw [div_pow, mul_pow, h6, div_pow, h3, div_pow, mul_pow, h6]
    ring
  have hdual : dualLen = a / Real.sqrt 6 := by
    dsimp only [dualLen]
    rw [hdiff, Real.sqrt_sq (by positivity)]
    ring
  refine ⟨hdual, ?_⟩
  rw [hdual]
  dsimp only [faceArea, vol]
  have ha_ne : a ≠ 0 := ha.ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [ha_ne, hs2, hs3, hs6]
  calc
    Real.sqrt 3 * Real.sqrt 6 * 6 * Real.sqrt 2
        = 6 * ((Real.sqrt 2 * Real.sqrt 3) * Real.sqrt 6) := by ring
    _ = 6 * (Real.sqrt 6 * Real.sqrt 6) := by rw [h23]
    _ = 6 * (Real.sqrt 6) ^ 2 := by rw [sq]
    _ = 6 * 6 := by rw [h6]
    _ = 4 * 9 := by ring

end PoincareDualAndDiscreteHodgeStar

section RefutationLemma1ACP

variable {ι : Type*} [LinearOrder ι]

/-- **Matrix `A` of Lemma 1 (`lemma: ACP`, `main.tex:626`, `1343`)**:
Size `|S₂| × |S₂|`, diagonal `-6`, off-diagonal `2` on pairs of adjacent 2-simplices sharing an
edge, and `0` elsewhere. -/
def matrixA (K : AbstractSimplicialComplex ι) :
    Matrix (AbstractSimplicialComplex.RealizationCell K 2)
      (AbstractSimplicialComplex.RealizationCell K 2) ℝ :=
  Matrix.of fun i j =>
    if i = j then (-6 : ℝ)
    else if (i.1.1 ∩ j.1.1).card = 2 then 2
    else 0

/-- **Matrix `C` of Lemma 1 (`lemma: ACP`, `main.tex:627`, `1375`)**:
Size `|S₂| × |S₁|`, entry `1` if edge `j` lies on the boundary of face `i`, and `0` elsewhere. -/
def matrixC (K : AbstractSimplicialComplex ι) :
    Matrix (AbstractSimplicialComplex.RealizationCell K 2)
      (AbstractSimplicialComplex.RealizationCell K 1) ℝ :=
  simplexIncMatrix K 1

/-- **Matrix `P` of Lemma 1 (`lemma: ACP`, `main.tex:628`, `1387`)**:
Size `|S₁| × |S₂|`, entry `2 * sign i j` if edge `i` lies on face `j` (with `|sign i j| = 1`),
and `0` elsewhere. -/
def matrixP (K : AbstractSimplicialComplex ι)
    (sign : AbstractSimplicialComplex.RealizationCell K 1 →
      AbstractSimplicialComplex.RealizationCell K 2 → ℝ) :
    Matrix (AbstractSimplicialComplex.RealizationCell K 1)
      (AbstractSimplicialComplex.RealizationCell K 2) ℝ :=
  Matrix.of fun i j => if i.1.1 ⊆ j.1.1 then 2 * sign i j else 0

/-- **Matrix `K` of Section IV.C (`eqn: exact`, `main.tex:654`, `1413`)**:
Uniform vertex-Laplacian matrix (up to the nonzero cotangent edge weight `w = 1/√3`):
diagonal entry `deg(v)`, off-diagonal `-1` on adjacent vertices. -/
def matrixK (K : AbstractSimplicialComplex ι)
    [Fintype (AbstractSimplicialComplex.RealizationCell K 1)] :
    Matrix (AbstractSimplicialComplex.RealizationCell K 0)
      (AbstractSimplicialComplex.RealizationCell K 0) ℝ :=
  Matrix.of fun u v =>
    if u = v then
      ((Finset.univ.filter fun e : AbstractSimplicialComplex.RealizationCell K 1 =>
        u.1.1 ⊆ e.1.1).card : ℝ)
    else @ite ℝ ((u.1.1 ∪ v.1.1) ∈ K) (Classical.propDecidable _) (-1) 0

private lemma frobenius_norm_sq_real {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) :
    ‖M‖ ^ 2 = ∑ i : α, ∑ j : β, (M i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : α, ∑ j : β, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

/-- **Exact Frobenius Norm of `A`** (repair of Lemma 1 item 1, `main.tex:626`):
for every closed triangulated 2-manifold `K`, `‖A‖_F = √(48 |S₂|)` (NOT `√40 |S₂|`). -/
theorem frobenius_norm_matrixA {K : AbstractSimplicialComplex ι}
    (hK : IsClosedSurfaceTriangulation K)
    [Fintype (AbstractSimplicialComplex.RealizationCell K 2)] :
    ‖matrixA K‖ =
      Real.sqrt (48 * Fintype.card (AbstractSimplicialComplex.RealizationCell K 2)) := by
  have hrow : ∀ f : AbstractSimplicialComplex.RealizationCell K 2,
      ∑ g : AbstractSimplicialComplex.RealizationCell K 2, (matrixA K f g) ^ 2 = 48 := by
    intro f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f)]
    have hdiag : (matrixA K f f) ^ 2 = 36 := by simp [matrixA]; norm_num
    rw [hdiag]
    have hoff :
        ∑ g ∈ Finset.univ.erase f, (matrixA K f g) ^ 2 =
        ∑ g ∈ Finset.univ.filter (fun g : AbstractSimplicialComplex.RealizationCell K 2 =>
          g ≠ f ∧ (f.1.1 ∩ g.1.1).card = 2), (4 : ℝ) := by
      rw [Finset.sum_filter]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f)]
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun g hg => ?_
      have hne : g ≠ f := (Finset.mem_erase.mp hg).1
      simp only [matrixA, Matrix.of_apply, Ne.symm hne, ↓reduceIte, hne, not_false_eq_true,
        true_and]
      by_cases h2 : (f.1.1 ∩ g.1.1).card = 2 <;> simp [h2]; norm_num
    rw [hoff, Finset.sum_const, card_adjacent_faces_eq_three hK f, nsmul_eq_mul]
    norm_num
  have hsq : ‖matrixA K‖ ^ 2 =
      48 * Fintype.card (AbstractSimplicialComplex.RealizationCell K 2) := by
    rw [frobenius_norm_sq_real]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [← Real.sqrt_sq (norm_nonneg (matrixA K)), hsq]

/-- **Refutation of Lemma 1 Item 1 (`lemma: ACP`, `main.tex:626`, `1343`)**:
For **every** closed triangulated 2-manifold `K`, `‖A‖_F ≠ √40 * |S₂|`. -/
theorem not_lemma_ACP_normA {K : AbstractSimplicialComplex ι}
    (hK : IsClosedSurfaceTriangulation K)
    [Fintype (AbstractSimplicialComplex.RealizationCell K 2)] :
    ‖matrixA K‖ ≠
      Real.sqrt 40 * Fintype.card (AbstractSimplicialComplex.RealizationCell K 2) := by
  intro heq
  rw [frobenius_norm_matrixA hK] at heq
  have hsq := congrArg (fun x : ℝ => x ^ 2) heq
  have h4 := four_le_card_faces hK
  set F : ℕ := Fintype.card (AbstractSimplicialComplex.RealizationCell K 2)
  have hFr : (4 : ℝ) ≤ F := by exact_mod_cast h4
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  nlinarith

/-- **Exact Frobenius Norm of `C`** (repair of Lemma 1 item 2, `main.tex:627`):
for every finite simplicial complex `K`, `‖C‖_F = √(3 |S₂|)` (NOT `√3 |S₂|`). -/
theorem frobenius_norm_matrixC (K : AbstractSimplicialComplex ι)
    [Fintype (AbstractSimplicialComplex.RealizationCell K 1)]
    [Fintype (AbstractSimplicialComplex.RealizationCell K 2)] :
    ‖matrixC K‖ =
      Real.sqrt (3 * Fintype.card (AbstractSimplicialComplex.RealizationCell K 2)) := by
  have hrow : ∀ f : AbstractSimplicialComplex.RealizationCell K 2,
      ∑ e : AbstractSimplicialComplex.RealizationCell K 1, (matrixC K f e) ^ 2 = 3 := by
    intro f
    have h1 :
        ∑ e : AbstractSimplicialComplex.RealizationCell K 1, (matrixC K f e) ^ 2 =
        ((Finset.univ.filter fun e : AbstractSimplicialComplex.RealizationCell K 1 =>
          simplexIncMatrix K 1 f e ≠ 0).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [matrixC, simplexIncMatrix, Matrix.of_apply]
      by_cases h : e.1.1 ⊆ f.1.1 <;> simp [h]
    rw [h1, simplexIncMatrix_row_support_card K 1 f]
    norm_num
  have hsq : ‖matrixC K‖ ^ 2 =
      3 * Fintype.card (AbstractSimplicialComplex.RealizationCell K 2) := by
    rw [frobenius_norm_sq_real]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [← Real.sqrt_sq (norm_nonneg (matrixC K)), hsq]

/-- **Refutation of Lemma 1 Item 2 (`lemma: ACP`, `main.tex:627`, `1375`)**:
For **every** closed triangulated 2-manifold `K`, `‖C‖_F ≠ √3 * |S₂|`. -/
theorem not_lemma_ACP_normC {K : AbstractSimplicialComplex ι}
    (hK : IsClosedSurfaceTriangulation K)
    [Fintype (AbstractSimplicialComplex.RealizationCell K 1)]
    [Fintype (AbstractSimplicialComplex.RealizationCell K 2)] :
    ‖matrixC K‖ ≠
      Real.sqrt 3 * Fintype.card (AbstractSimplicialComplex.RealizationCell K 2) := by
  intro heq
  rw [frobenius_norm_matrixC K] at heq
  have hsq := congrArg (fun x : ℝ => x ^ 2) heq
  have h4 := four_le_card_faces hK
  set F : ℕ := Fintype.card (AbstractSimplicialComplex.RealizationCell K 2)
  have hFr : (4 : ℝ) ≤ F := by exact_mod_cast h4
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  nlinarith

/-- **Exact Frobenius Norm of `P`** (repair of Lemma 1 item 3, `main.tex:628`):
for every closed triangulated 2-manifold `K` and any `±1` orientation signs,
`‖P‖_F = √(8 |S₁|)` (NOT `√2 |S₁|`). -/
theorem frobenius_norm_matrixP {K : AbstractSimplicialComplex ι}
    (hK : IsClosedSurfaceTriangulation K)
    [Fintype (AbstractSimplicialComplex.RealizationCell K 1)]
    [Fintype (AbstractSimplicialComplex.RealizationCell K 2)]
    (sign : AbstractSimplicialComplex.RealizationCell K 1 →
      AbstractSimplicialComplex.RealizationCell K 2 → ℝ)
    (hsign : ∀ e f, (sign e f) ^ 2 = 1) :
    ‖matrixP K sign‖ =
      Real.sqrt (8 * Fintype.card (AbstractSimplicialComplex.RealizationCell K 1)) := by
  have hrow : ∀ e : AbstractSimplicialComplex.RealizationCell K 1,
      ∑ f : AbstractSimplicialComplex.RealizationCell K 2, (matrixP K sign e f) ^ 2 = 8 := by
    intro e
    have h1 :
        ∑ f : AbstractSimplicialComplex.RealizationCell K 2, (matrixP K sign e f) ^ 2 =
        ∑ f ∈ Finset.univ.filter (fun f : AbstractSimplicialComplex.RealizationCell K 2 =>
          e.1.1 ⊆ f.1.1), (4 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [matrixP, Matrix.of_apply]
      split_ifs
      · rw [mul_pow, hsign e f]; norm_num
      · norm_num
    rw [h1, Finset.sum_const, hK.card_faces_containing_edge e, nsmul_eq_mul]
    norm_num
  have hsq : ‖matrixP K sign‖ ^ 2 =
      8 * Fintype.card (AbstractSimplicialComplex.RealizationCell K 1) := by
    rw [frobenius_norm_sq_real]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [← Real.sqrt_sq (norm_nonneg (matrixP K sign)), hsq]

/-- **Refutation of Lemma 1 Item 3 (`lemma: ACP`, `main.tex:628`, `1387`)**:
For **every** closed triangulated 2-manifold `K`, `‖P‖_F ≠ √2 * |S₁|`. -/
theorem not_lemma_ACP_normP {K : AbstractSimplicialComplex ι}
    (hK : IsClosedSurfaceTriangulation K)
    [Fintype (AbstractSimplicialComplex.RealizationCell K 1)]
    [Fintype (AbstractSimplicialComplex.RealizationCell K 2)]
    (sign : AbstractSimplicialComplex.RealizationCell K 1 →
      AbstractSimplicialComplex.RealizationCell K 2 → ℝ)
    (hsign : ∀ e f, (sign e f) ^ 2 = 1) :
    ‖matrixP K sign‖ ≠
      Real.sqrt 2 * Fintype.card (AbstractSimplicialComplex.RealizationCell K 1) := by
  intro heq
  rw [frobenius_norm_matrixP hK sign hsign] at heq
  have hsq := congrArg (fun x : ℝ => x ^ 2) heq
  have h6 := (four_le_card_faces_and_six_le_card_edges hK).2
  set E : ℕ := Fintype.card (AbstractSimplicialComplex.RealizationCell K 1)
  have hEr : (6 : ℝ) ≤ E := by exact_mod_cast h6
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  nlinarith

/-- **Singularity of `A` (`main.tex:611`, `614`, `619`, `626`)**:
Every row of `A` sums to `-6 + 3 * 2 = 0`, so `A *ᵥ 1 = 0`, `det A = 0`, and `A` is NOT
invertible on ANY closed triangulated 2-manifold. -/
theorem matrixA_mulVec_ones {K : AbstractSimplicialComplex ι}
    (hK : IsClosedSurfaceTriangulation K)
    [Fintype (AbstractSimplicialComplex.RealizationCell K 2)] :
    matrixA K *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  ext f
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f)]
  have hdiag : matrixA K f f = -6 := by simp [matrixA]
  rw [hdiag]
  have hoff :
      ∑ g ∈ Finset.univ.erase f, matrixA K f g =
      ∑ g ∈ Finset.univ.filter (fun g : AbstractSimplicialComplex.RealizationCell K 2 =>
        g ≠ f ∧ (f.1.1 ∩ g.1.1).card = 2), (2 : ℝ) := by
    rw [Finset.sum_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ f)]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hne : g ≠ f := (Finset.mem_erase.mp hg).1
    simp [matrixA, Ne.symm hne, hne]
  rw [hoff, Finset.sum_const, card_adjacent_faces_eq_three hK f, nsmul_eq_mul]
  norm_num

/-- `A` has determinant `0` and is not a unit on any closed triangulated 2-manifold. -/
theorem matrixA_not_isUnit {K : AbstractSimplicialComplex ι}
    (hK : IsClosedSurfaceTriangulation K)
    [Fintype (AbstractSimplicialComplex.RealizationCell K 2)] :
    (matrixA K).det = 0 ∧ ¬ IsUnit (matrixA K) := by
  obtain ⟨f⟩ := hK.nonempty_faces
  have h1ne : (fun _ : AbstractSimplicialComplex.RealizationCell K 2 => (1 : ℝ)) ≠ 0 := by
    intro h0
    have := congrFun h0 f
    norm_num at this
  have hnot_unit : ¬ IsUnit (matrixA K) := by
    intro hu
    obtain ⟨B, hB⟩ := hu.exists_left_inv
    have := congrArg (fun M =>
      M *ᵥ (fun _ : AbstractSimplicialComplex.RealizationCell K 2 => (1 : ℝ))) hB
    rw [← Matrix.mulVec_mulVec, matrixA_mulVec_ones hK, Matrix.mulVec_zero,
      Matrix.one_mulVec] at this
    exact h1ne this.symm
  have hdet : (matrixA K).det = 0 := by
    by_contra hne
    exact hnot_unit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  exact ⟨hdet, hnot_unit⟩

/-- **Singularity of `K` (`eqn: exact`, `main.tex:654`, `661`, `1413`)**:
Every row of the vertex Laplacian `K` sums to `0`, so `K *ᵥ 1 = 0`, `det K = 0`, and `K` is
NOT invertible on any nonempty simplicial complex. -/
theorem matrixK_mulVec_ones (K : AbstractSimplicialComplex ι)
    [Fintype (AbstractSimplicialComplex.RealizationCell K 0)]
    [Fintype (AbstractSimplicialComplex.RealizationCell K 1)] :
    matrixK K *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  classical
  ext u
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hdiag : matrixK K u u =
      ((Finset.univ.filter fun e : AbstractSimplicialComplex.RealizationCell K 1 =>
        u.1.1 ⊆ e.1.1).card : ℝ) := by simp [matrixK]
  rw [hdiag]
  have hbij :
      (Finset.univ.filter fun v : AbstractSimplicialComplex.RealizationCell K 0 =>
        v ≠ u ∧ (u.1.1 ∪ v.1.1) ∈ K).card =
      (Finset.univ.filter fun e : AbstractSimplicialComplex.RealizationCell K 1 =>
        u.1.1 ⊆ e.1.1).card := by
    refine Finset.card_bij
      (fun v hv =>
        ⟨⟨u.1.1 ∪ v.1.1, (Finset.mem_filter.mp hv).2.2⟩, by
          change (u.1.1 ∪ v.1.1).card = 2
          have hvne : v.1.1 ≠ u.1.1 := fun h =>
            (Finset.mem_filter.mp hv).2.1 (AbstractSimplicialComplex.RealizationCell.ext h)
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp u.2
          obtain ⟨b, hb⟩ := Finset.card_eq_one.mp v.2
          have hab : a ≠ b := fun h => hvne (by rw [ha, hb, h])
          rw [ha, hb]
          exact Finset.card_pair hab⟩)
      ?_ ?_ ?_
    · intro v _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.subset_union_left
    · intro v₁ hv₁ v₂ hv₂ heq
      have hset : u.1.1 ∪ v₁.1.1 = u.1.1 ∪ v₂.1.1 := congrArg (fun x => x.1.1) heq
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp u.2
      obtain ⟨b₁, hb₁⟩ := Finset.card_eq_one.mp v₁.2
      obtain ⟨b₂, hb₂⟩ := Finset.card_eq_one.mp v₂.2
      have hne1 : b₁ ≠ a := fun h =>
        (Finset.mem_filter.mp hv₁).2.1
          (AbstractSimplicialComplex.RealizationCell.ext (by rw [hb₁, ha, h]))
      have hmem : b₁ ∈ ({a} ∪ {b₂} : Finset ι) := by
        rw [← ha, ← hb₂, ← hset, hb₁]
        simp
      simp only [Finset.mem_union, Finset.mem_singleton, hne1, false_or] at hmem
      exact AbstractSimplicialComplex.RealizationCell.ext (by rw [hb₁, hb₂, hmem])
    · intro e he
      have hsub : u.1.1 ⊆ e.1.1 := (Finset.mem_filter.mp he).2
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp u.2
      have hae : a ∈ e.1.1 := hsub (by rw [ha]; simp)
      have hcard_erase : (e.1.1.erase a).card = 1 := by
        rw [Finset.card_erase_of_mem hae, e.2]
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard_erase
      have hba : b ≠ a := by
        have : b ∈ e.1.1.erase a := by rw [hb]; simp
        exact (Finset.mem_erase.mp this).1
      have he_eq : e.1.1 = {a} ∪ {b} := by
        have := Finset.insert_erase hae
        rw [hb] at this
        simpa [Finset.union_comm] using this.symm
      refine ⟨AbstractSimplicialComplex.RealizationCell.vertex K b, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          AbstractSimplicialComplex.RealizationCell.vertex_val]
        refine ⟨?_, ?_⟩
        · intro hvu
          have : ({b} : Finset ι) = {a} := by
            rw [← ha, ← hvu, AbstractSimplicialComplex.RealizationCell.vertex_val]
          exact hba (Finset.singleton_injective this)
        · rw [ha, ← he_eq]
          exact e.1.2
      · exact AbstractSimplicialComplex.RealizationCell.ext (by
          simp [ha, he_eq, AbstractSimplicialComplex.RealizationCell.vertex_val])
  have hoff :
      ∑ v ∈ Finset.univ.erase u, matrixK K u v =
      -((Finset.univ.filter fun v : AbstractSimplicialComplex.RealizationCell K 0 =>
        v ≠ u ∧ (u.1.1 ∪ v.1.1) ∈ K).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Nat.cast_zero, neg_zero, zero_add]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hne : v ≠ u := (Finset.mem_erase.mp hv).1
    simp only [matrixK, Matrix.of_apply, Ne.symm hne, ↓reduceIte, hne, not_false_eq_true,
      true_and]
    by_cases hmem : (u.1.1 ∪ v.1.1) ∈ K <;> simp [hmem]
  rw [hoff, hbij, add_neg_cancel]

/-- `K` has determinant `0` and is not a unit on any nonempty simplicial complex. -/
theorem matrixK_not_isUnit [Nonempty ι] (K : AbstractSimplicialComplex ι)
    [Fintype (AbstractSimplicialComplex.RealizationCell K 0)]
    [Fintype (AbstractSimplicialComplex.RealizationCell K 1)] :
    (matrixK K).det = 0 ∧ ¬ IsUnit (matrixK K) := by
  obtain ⟨v₀⟩ := ‹Nonempty ι›
  let u₀ := AbstractSimplicialComplex.RealizationCell.vertex K v₀
  have h1ne : (fun _ : AbstractSimplicialComplex.RealizationCell K 0 => (1 : ℝ)) ≠ 0 := by
    intro h0
    have := congrFun h0 u₀
    norm_num at this
  have hnot_unit : ¬ IsUnit (matrixK K) := by
    intro hu
    obtain ⟨B, hB⟩ := hu.exists_left_inv
    have := congrArg (fun M =>
      M *ᵥ (fun _ : AbstractSimplicialComplex.RealizationCell K 0 => (1 : ℝ))) hB
    rw [← Matrix.mulVec_mulVec, matrixK_mulVec_ones K, Matrix.mulVec_zero,
      Matrix.one_mulVec] at this
    exact h1ne this.symm
  have hdet : (matrixK K).det = 0 := by
    by_contra hne
    exact hnot_unit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  exact ⟨hdet, hnot_unit⟩

end RefutationLemma1ACP

section UnconditionalNonVacuityAndLemma2Refutation

/-- **Unconditional Non-Degenerate Witness**: the boundary of the 3-simplex `∂Δ³` (tetrahedron:
4 vertices, 6 edges, 4 triangular faces) is a genuine closed triangulated 2-manifold
(`IsClosedSurfaceTriangulation`). -/
def tetrahedronBoundary : AbstractSimplicialComplex (Fin 4) where
  faces := {s : Finset (Fin 4) | s.Nonempty ∧ s.card ≤ 3}
  isRelLowerSet_faces := fun {_} hx =>
    ⟨hx.1, fun {_} hsub hne => ⟨hne, (Finset.card_le_card hsub).trans hx.2⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by simp⟩

theorem isClosedSurfaceTriangulation_tetrahedronBoundary :
    IsClosedSurfaceTriangulation tetrahedronBoundary := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨⟨{0, 1, 2}, ⟨by decide, by decide⟩⟩, by decide⟩⟩
  · refine ⟨fun c => ?_⟩
    have hle : c.1.1.card ≤ 3 := c.1.2.2
    have heq : c.1.1.card = 4 := c.2
    omega
  · intro e
    have hcard : e.1.1.card = 2 := e.2
    have hcompl : (Finset.univ \ e.1.1).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hcard]
    obtain ⟨v₁, v₂, hvne, hveq⟩ := Finset.card_eq_two.mp hcompl
    have hv1 : v₁ ∉ e.1.1 := (Finset.mem_sdiff.mp (by rw [hveq]; simp)).2
    have hv2 : v₂ ∉ e.1.1 := (Finset.mem_sdiff.mp (by rw [hveq]; simp)).2
    let f₁ : AbstractSimplicialComplex.RealizationCell tetrahedronBoundary 2 :=
      ⟨⟨insert v₁ e.1.1, ⟨Finset.insert_nonempty _ _, by
        rw [Finset.card_insert_of_notMem hv1, hcard]⟩⟩,
        by rw [Finset.card_insert_of_notMem hv1, hcard]⟩
    let f₂ : AbstractSimplicialComplex.RealizationCell tetrahedronBoundary 2 :=
      ⟨⟨insert v₂ e.1.1, ⟨Finset.insert_nonempty _ _, by
        rw [Finset.card_insert_of_notMem hv2, hcard]⟩⟩,
        by rw [Finset.card_insert_of_notMem hv2, hcard]⟩
    refine ⟨f₁, f₂, ?_, ?_⟩
    · intro heq
      have hv1_in : v₁ ∈ f₂.1.1 := by rw [← heq]; simp [f₁]
      simp only [f₂, Finset.mem_insert] at hv1_in
      rcases hv1_in with h | h
      · exact hvne h
      · exact hv1 h
    · intro f
      constructor
      · intro hsub
        have hdiff : (f.1.1 \ e.1.1).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub, f.2, hcard]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdiff
        have hw_mem : w ∈ Finset.univ \ e.1.1 :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
            (Finset.mem_sdiff.mp (by rw [hw]; simp)).2⟩
        rw [hveq, Finset.mem_insert, Finset.mem_singleton] at hw_mem
        have hf_eq : f.1.1 = insert w e.1.1 := by
          have := Finset.union_sdiff_of_subset hsub
          rw [hw, Finset.union_comm] at this
          simpa using this.symm
        rcases hw_mem with rfl | rfl
        · left; exact AbstractSimplicialComplex.RealizationCell.ext hf_eq
        · right; exact AbstractSimplicialComplex.RealizationCell.ext hf_eq
      · rintro (rfl | rfl)
        · exact Finset.subset_insert v₁ e.1.1
        · exact Finset.subset_insert v₂ e.1.1

/-- **Refutation 1 of Lemma 2 (`lemma: generallinearequation`, `main.tex:745-748`)**:
In any closed triangulated 2-manifold, `|S₂| ≠ |S₁|`, refuting the claim that `A^r`, `C^r`, and
`P^r` all have size `|S_r| × |S_r|` (at `r = 1`, `A¹` is `|S₂| × |S₂|`, `C¹` is `|S₂| × |S₁|`,
and `P¹` is `|S₁| × |S₂|`). -/
theorem not_lemma_generallinearequation_equal_sizes {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (hK : IsClosedSurfaceTriangulation K)
    [Fintype (AbstractSimplicialComplex.RealizationCell K 1)]
    [Fintype (AbstractSimplicialComplex.RealizationCell K 2)] :
    Fintype.card (AbstractSimplicialComplex.RealizationCell K 2) ≠
      Fintype.card (AbstractSimplicialComplex.RealizationCell K 1) := by
  have h32 := three_mul_card_faces_eq_two_mul_card_edges hK
  have h4 := (four_le_card_faces_and_six_le_card_edges hK).1
  omega

/-- Vertices of the `m`-gonal bipyramid (`m ≥ 3`): `Sum.inl true` = north pole,
`Sum.inl false` = south pole, `Sum.inr k` = `k`-th equatorial vertex (`k : Fin m`). -/
abbrev BipyramidVert (m : ℕ) := Bool ⊕ Fin m

/-- The `m`-gonal bipyramid triangulation of the 2-sphere (`m ≥ 3`): `m + 2` vertices, `3m` edges,
`2m` triangles, closed orientable 2-manifold whose north pole has vertex degree `m`. -/
def bipyramidFacets (m : ℕ) [NeZero m] : Finset (Finset (BipyramidVert m)) :=
  Finset.univ.image fun p : Bool × Fin m =>
    ({Sum.inl p.1, Sum.inr p.2, Sum.inr (p.2 + 1)} : Finset (BipyramidVert m))

/-- The `m`-gonal bipyramid abstract simplicial complex (`m ≥ 3`). -/
def bipyramidComplex (m : ℕ) [NeZero m] : AbstractSimplicialComplex (BipyramidVert m) where
  faces := {s | s.Nonempty ∧ ∃ t ∈ bipyramidFacets m, s ⊆ t}
  isRelLowerSet_faces := fun {_} hx =>
    ⟨hx.1, fun {_} hsub hne => ⟨hne, let ⟨t, ht, hst⟩ := hx.2; ⟨t, ht, hsub.trans hst⟩⟩⟩
  singleton_mem v := by
    refine ⟨Finset.singleton_nonempty v, ?_⟩
    cases v with
    | inl b =>
      refine ⟨{Sum.inl b, Sum.inr 0, Sum.inr (0 + 1)}, ?_, by simp⟩
      exact Finset.mem_image.mpr ⟨(b, 0), Finset.mem_univ _, rfl⟩
    | inr k =>
      refine ⟨{Sum.inl true, Sum.inr k, Sum.inr (k + 1)}, ?_, by simp⟩
      exact Finset.mem_image.mpr ⟨(true, k), Finset.mem_univ _, rfl⟩

/-- The `m`-gonal bipyramid (`m ≥ 3`) is a genuine closed triangulated 2-manifold
(`IsClosedSurfaceTriangulation`). -/
theorem isClosedSurfaceTriangulation_bipyramid {m : ℕ} (hm : 3 ≤ m) [NeZero m] :
    IsClosedSurfaceTriangulation (bipyramidComplex m) := by
  have hk_ne_succ : ∀ k : Fin m, k ≠ k + 1 := by
    intro k h
    have hv : k.val = (k.val + 1) % m := by
      have := congrArg Fin.val h
      simpa [Fin.val_add] using this
    by_cases hlt : k.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : k.val + 1 = m := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hk_add_two_ne : ∀ k : Fin m, k + 1 + 1 ≠ k := by
    intro k h
    have hv : ((k.val + 1) % m + 1) % m = k.val := by
      have := congrArg Fin.val h
      simpa [Fin.val_add] using this
    have hlt : k.val < m := k.isLt
    by_cases h1 : k.val + 1 < m
    · rw [Nat.mod_eq_of_lt h1] at hv
      by_cases h2 : k.val + 1 + 1 < m
      · rw [Nat.mod_eq_of_lt h2] at hv; omega
      · have : k.val + 1 + 1 = m := by omega
        rw [this, Nat.mod_self] at hv; omega
    · have hk1 : k.val + 1 = m := by omega
      rw [hk1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hfacet_card : ∀ t ∈ bipyramidFacets m, t.card = 3 := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨⟨b, k⟩, _, rfl⟩
    have h1 : Sum.inl b ∉ ({Sum.inr k, Sum.inr (k + 1)} : Finset (BipyramidVert m)) := by simp
    have h2 : (Sum.inr k : BipyramidVert m) ≠ Sum.inr (k + 1) := by
      intro h; exact hk_ne_succ k (Sum.inr.inj h)
    rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]
  have hface_eq_facet : ∀ f : AbstractSimplicialComplex.RealizationCell (bipyramidComplex m) 2,
      f.1.1 ∈ bipyramidFacets m := by
    intro f
    rcases f.1.2.2 with ⟨t, ht, hsub⟩
    have heq : f.1.1 = t := Finset.eq_of_subset_of_card_le hsub (by rw [f.2, hfacet_card t ht])
    rwa [heq]
  have hpred_succ : ∀ a b : Fin m, ({a, a + 1} : Finset (Fin m)) = {b, b + 1} → a = b := by
    intro a b heq
    have ha : a ∈ ({b, b + 1} : Finset (Fin m)) := by rw [← heq]; simp
    have ha1 : a + 1 ∈ ({b, b + 1} : Finset (Fin m)) := by rw [← heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha1
    rcases ha with rfl | rfl
    · rfl
    · rcases ha1 with h | h
      · exact absurd h (hk_add_two_ne b)
      · exact absurd h.symm (hk_ne_succ (b + 1))
  refine ⟨?_, ?_, ?_⟩
  · let t₀ : Finset (BipyramidVert m) := {Sum.inl true, Sum.inr 0, Sum.inr (0 + 1)}
    have ht₀ : t₀ ∈ bipyramidFacets m :=
      Finset.mem_image.mpr ⟨(true, 0), Finset.mem_univ _, rfl⟩
    exact ⟨⟨⟨t₀, ⟨by simp [t₀], t₀, ht₀, Finset.Subset.refl _⟩⟩, hfacet_card t₀ ht₀⟩⟩
  · refine ⟨fun c => ?_⟩
    rcases c.1.2.2 with ⟨t, ht, hsub⟩
    have hle := (Finset.card_le_card hsub).trans_eq (hfacet_card t ht)
    have h4 : c.1.1.card = 4 := c.2
    omega
  · intro e
    rcases e.1.2.2 with ⟨t, ht, hesub⟩
    rcases Finset.mem_image.mp ht with ⟨⟨b, k⟩, _, rfl⟩
    have hcard_t : ({Sum.inl b, Sum.inr k, Sum.inr (k + 1)} : Finset (BipyramidVert m)).card = 3 :=
      hfacet_card _ ht
    have he_cases :
        e.1.1 = {Sum.inr k, Sum.inr (k + 1)} ∨
        e.1.1 = {Sum.inl b, Sum.inr k} ∨
        e.1.1 = {Sum.inl b, Sum.inr (k + 1)} := by
      have hdiff : ({Sum.inl b, Sum.inr k, Sum.inr (k + 1)} \ e.1.1).card = 1 := by
        rw [Finset.card_sdiff_of_subset hesub, hcard_t, e.2]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hdiff
      have hw_mem : w ∈ ({Sum.inl b, Sum.inr k, Sum.inr (k + 1)} : Finset (BipyramidVert m)) := by
        have : w ∈ {Sum.inl b, Sum.inr k, Sum.inr (k + 1)} \ e.1.1 := by rw [hw]; simp
        exact (Finset.mem_sdiff.mp this).1
      have he_eq : e.1.1 = ({Sum.inl b, Sum.inr k, Sum.inr (k + 1)} : Finset _).erase w := by
        ext x
        simp only [Finset.mem_erase]
        constructor
        · intro hx
          refine ⟨?_, hesub hx⟩
          intro hxw
          have : w ∉ e.1.1 := (Finset.mem_sdiff.mp (by rw [hw]; simp)).2
          exact this (hxw ▸ hx)
        · rintro ⟨hxw, hxt⟩
          by_contra hxnot
          have : x ∈ {Sum.inl b, Sum.inr k, Sum.inr (k + 1)} \ e.1.1 :=
            Finset.mem_sdiff.mpr ⟨hxt, hxnot⟩
          rw [hw, Finset.mem_singleton] at this
          exact hxw this
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
      have h1 : (Sum.inl b : BipyramidVert m) ≠ Sum.inr k := by simp
      have h2 : (Sum.inl b : BipyramidVert m) ≠ Sum.inr (k + 1) := by simp
      have h3 : (Sum.inr k : BipyramidVert m) ≠ Sum.inr (k + 1) := fun h =>
        hk_ne_succ k (Sum.inr.inj h)
      rcases hw_mem with rfl | rfl | rfl
      · left
        rw [he_eq, Finset.erase_insert (by simp [h1, h2])]
      · right; right
        rw [he_eq, Finset.insert_comm (Sum.inl b) (Sum.inr k),
          Finset.erase_insert (by simp [h1.symm, h3])]
      · right; left
        rw [he_eq, Finset.pair_comm (Sum.inr k) (Sum.inr (k + 1)),
          Finset.insert_comm (Sum.inl b) (Sum.inr (k + 1)),
          Finset.erase_insert (by simp [h2.symm, h3.symm])]
    let mkFace : Bool × Fin m → AbstractSimplicialComplex.RealizationCell (bipyramidComplex m) 2 :=
      fun p =>
        let s : Finset (BipyramidVert m) := {Sum.inl p.1, Sum.inr p.2, Sum.inr (p.2 + 1)}
        have hs : s ∈ bipyramidFacets m := Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
        ⟨⟨s, ⟨by simp [s], s, hs, Finset.Subset.refl _⟩⟩, hfacet_card s hs⟩
    rcases he_cases with heq | heq | heq
    · refine ⟨mkFace (true, k), mkFace (false, k), ?_, ?_⟩
      · intro h
        have h1 : (Sum.inl true : BipyramidVert m) ∈ (mkFace (false, k)).1.1 := by
          rw [← h]; simp [mkFace]
        simp [mkFace] at h1
      · intro f
        constructor
        · intro hsub
          have hf := hface_eq_facet f
          rcases Finset.mem_image.mp hf with ⟨⟨b', k'⟩, _, hfeq⟩
          rw [heq, ← hfeq] at hsub
          have hk1 : Sum.inr k ∈ ({Sum.inl b', Sum.inr k', Sum.inr (k' + 1)} : Finset _) :=
            hsub (by simp)
          have hk2 : Sum.inr (k + 1) ∈ ({Sum.inl b', Sum.inr k', Sum.inr (k' + 1)} : Finset _) :=
            hsub (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq,
            reduceCtorEq, false_or] at hk1 hk2
          have hpair : ({k, k + 1} : Finset (Fin m)) = {k', k' + 1} := by
            apply Finset.eq_of_subset_of_card_le
            · intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
              rcases hx with rfl | rfl <;> assumption
            · rw [Finset.card_pair (hk_ne_succ k), Finset.card_pair (hk_ne_succ k')]
          have hkk' : k = k' := hpred_succ k k' hpair
          subst hkk'
          cases b'
          · right; exact AbstractSimplicialComplex.RealizationCell.ext hfeq.symm
          · left; exact AbstractSimplicialComplex.RealizationCell.ext hfeq.symm
        · rintro (rfl | rfl) <;> (rw [heq]; intro x hx; simp only [Finset.mem_insert,
            Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [mkFace])
    · refine ⟨mkFace (b, k), mkFace (b, k - 1), ?_, ?_⟩
      · intro h
        have hset_eq := congrArg (fun x => x.1.1) h
        have hk1 : Sum.inr (k + 1) ∈ (mkFace (b, k - 1)).1.1 := by
          rw [← hset_eq]; simp [mkFace]
        simp only [mkFace, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq,
          false_or, sub_add_cancel] at hk1
        rcases hk1 with h1 | h2
        · exact absurd (by rw [h1, sub_add_cancel] : k + 1 + 1 = k) (hk_add_two_ne k)
        · exact hk_ne_succ k h2.symm
      · intro f
        constructor
        · intro hsub
          have hf := hface_eq_facet f
          rcases Finset.mem_image.mp hf with ⟨⟨b', k'⟩, _, hfeq⟩
          rw [heq, ← hfeq] at hsub
          have hb1 : Sum.inl b ∈ ({Sum.inl b', Sum.inr k', Sum.inr (k' + 1)} : Finset _) :=
            hsub (by simp)
          have hk1 : Sum.inr k ∈ ({Sum.inl b', Sum.inr k', Sum.inr (k' + 1)} : Finset _) :=
            hsub (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
            reduceCtorEq, false_or, or_false] at hb1 hk1
          subst hb1
          rcases hk1 with rfl | hk'
          · left; exact AbstractSimplicialComplex.RealizationCell.ext hfeq.symm
          · right
            have : k' = k - 1 := by rw [hk']; simp
            subst this
            exact AbstractSimplicialComplex.RealizationCell.ext hfeq.symm
        · rintro (rfl | rfl) <;> (rw [heq]; intro x hx; simp only [Finset.mem_insert,
            Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [mkFace])
    · refine ⟨mkFace (b, k + 1), mkFace (b, k), ?_, ?_⟩
      · intro h
        have hset_eq := congrArg (fun x => x.1.1) h
        have hk2 : Sum.inr (k + 1 + 1) ∈ (mkFace (b, k)).1.1 := by
          rw [← hset_eq]; simp [mkFace]
        simp only [mkFace, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq,
          false_or] at hk2
        rcases hk2 with h1 | h2
        · exact absurd h1 (hk_add_two_ne k)
        · exact hk_ne_succ (k + 1) h2.symm
      · intro f
        constructor
        · intro hsub
          have hf := hface_eq_facet f
          rcases Finset.mem_image.mp hf with ⟨⟨b', k'⟩, _, hfeq⟩
          rw [heq, ← hfeq] at hsub
          have hb1 : Sum.inl b ∈ ({Sum.inl b', Sum.inr k', Sum.inr (k' + 1)} : Finset _) :=
            hsub (by simp)
          have hk1 : Sum.inr (k + 1) ∈ ({Sum.inl b', Sum.inr k', Sum.inr (k' + 1)} : Finset _) :=
            hsub (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
            reduceCtorEq, false_or, or_false] at hb1 hk1
          subst hb1
          rcases hk1 with hk' | hk'
          · left; subst hk'; exact AbstractSimplicialComplex.RealizationCell.ext hfeq.symm
          · right
            have : k = k' := add_right_cancel hk'
            subst this
            exact AbstractSimplicialComplex.RealizationCell.ext hfeq.symm
        · rintro (rfl | rfl) <;> (rw [heq]; intro x hx; simp only [Finset.mem_insert,
            Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp [mkFace])

/-- **Refutation 2 of Lemma 2 (`lemma: generallinearequation`, `main.tex:745-748`, `1520`)**:
At `r = 0`, the number of `1`-simplices incident to the north-pole `0`-simplex of the closed
triangulated 2-manifold `bipyramidComplex m` (`m ≥ 3`) is at least `m` (unbounded as `m → ∞`),
refuting any `O(r)` (or constant) row-sparsity bound on `P^0` across triangulated 2-manifolds. -/
theorem bipyramid_northPole_degree_ge {m : ℕ} [NeZero m] :
    ∃ S : Finset (AbstractSimplicialComplex.RealizationCell (bipyramidComplex m) 1),
      S.card = m ∧
      ∀ e ∈ S, (AbstractSimplicialComplex.RealizationCell.vertex (bipyramidComplex m)
        (Sum.inl true)).1.1 ⊆ e.1.1 := by
  let edgeOf : Fin m → AbstractSimplicialComplex.RealizationCell (bipyramidComplex m) 1 :=
    fun k =>
      let s : Finset (BipyramidVert m) := {Sum.inl true, Sum.inr k}
      have hs : s ∈ bipyramidComplex m := by
        refine ⟨by simp [s], {Sum.inl true, Sum.inr k, Sum.inr (k + 1)},
          Finset.mem_image.mpr ⟨(true, k), Finset.mem_univ _, rfl⟩, ?_⟩
        intro x hx
        simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp
      ⟨⟨s, hs⟩, Finset.card_pair (by simp)⟩
  have hinj : Function.Injective edgeOf := by
    intro k₁ k₂ heq
    have hset : (edgeOf k₁).1.1 = (edgeOf k₂).1.1 := congrArg (fun x => x.1.1) heq
    have hmem : (Sum.inr k₁ : BipyramidVert m) ∈ (edgeOf k₂).1.1 := by
      rw [← hset]; simp [edgeOf]
    simp only [edgeOf, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq,
      false_or] at hmem
    exact hmem
  refine ⟨Finset.univ.image edgeOf, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro e he
    rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
    simp [edgeOf, AbstractSimplicialComplex.RealizationCell.vertex_val]

end UnconditionalNonVacuityAndLemma2Refutation

end

end Papers.arxiv_2309_10800
