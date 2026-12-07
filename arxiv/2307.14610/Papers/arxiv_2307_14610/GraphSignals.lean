module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Pesenson, "Exact positive cubature
   formulas via generalized sampling on combinatorial graphs", arXiv:2307.14610,
   https://arxiv.org/abs/2307.14610. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Analysis of Graph Signals, Weighted Laplacians, and Paley–Wiener Spaces

This module formalizes Section 2 of Isaac Pesenson's paper *Exact positive
cubature formulas via generalized sampling on combinatorial graphs* (`arXiv:2307.14610`):

1. **Finite undirected weighted graphs**: `WeightedGraph V`, carrying a symmetric nonnegative
   edge-weight function `weight : V → V → ℝ` vanishing on the diagonal, together with its
   underlying simple graph `WeightedGraph.toSimpleGraph`, connectedness predicate
   `WeightedGraph.Connected`, and induced subgraphs `WeightedGraph.inducedSubgraph`.
2. **Signal norms and weighted gradient energy**: the Hilbert space `EuclideanSpace ℂ V`
   ($\ell^2(G)$), the $\ell^1$ norm `l1Norm`, the weighted gradient energy `gradEnergy` and norm
   `gradNorm`, and the norm comparison `norm_l2_le_l1Norm`.
3. **Weighted combinatorial Laplacian**: the linear operator `WeightedGraph.laplacian`, its
discrete Green / Dirichlet energy identity
   `re_inner_laplacian_self_eq_gradEnergy` (`\|L^{1/2} f\|_{\ell^2}^2 = \|\nabla
   f\|_{\ell^2}^2`), self-adjointness and positivity (`isSymmetric_laplacian`,
   `isPositive_laplacian`), characterization of its kernel on connected graphs
   (`Connected.laplacian_eq_zero_iff_const`), and the normalized zero-eigenfunction
   `zeroEigenfunction` ($\varphi_0 = \chi_G / \sqrt{|V|}$).
4. **Paley–Wiener spaces and variation sublevels**: the bandlimited subspace
   `WeightedGraph.paleyWiener ω`
   ($\mathbf{E}_\omega(G) = \mathrm{ran}(\mathbf{1}_{[0, \omega]}(L))$), the Bernstein
   gradient bound `gradNorm_le_sqrt_mul_norm_of_mem_paleyWiener`, spectral eigenbasis
   complex conjugation and real/imaginary parts, and the sublevel set
   `WeightedGraph.variationSublevel τ` ($\mathcal{X}_\tau(G)$).

## Main declarations

- `Papers.arxiv_2307_14610.WeightedGraph`, `Papers.arxiv_2307_14610.WeightedGraph.Connected`,
  `Papers.arxiv_2307_14610.WeightedGraph.inducedSubgraph`: finite undirected weighted graphs and
  induced subgraphs.
- `Papers.arxiv_2307_14610.l1Norm`, `Papers.arxiv_2307_14610.norm_l2_le_l1Norm`: $\ell^1(G)$
  norm and comparison with $\ell^2(G)$.
- `Papers.arxiv_2307_14610.WeightedGraph.gradEnergy`,
  `Papers.arxiv_2307_14610.WeightedGraph.gradNorm`: weighted discrete gradient energy and norm.
- `Papers.arxiv_2307_14610.WeightedGraph.laplacian`,
  `Papers.arxiv_2307_14610.WeightedGraph.re_inner_laplacian_self_eq_gradEnergy`,
  `Papers.arxiv_2307_14610.WeightedGraph.isSymmetric_laplacian`,
  `Papers.arxiv_2307_14610.WeightedGraph.isPositive_laplacian`,
  `Papers.arxiv_2307_14610.zeroEigenfunction`: weighted graph Laplacian and zero eigenfunction.
- `Papers.arxiv_2307_14610.WeightedGraph.paleyWiener`,
  `Papers.arxiv_2307_14610.WeightedGraph.gradNorm_le_sqrt_mul_norm_of_mem_paleyWiener`,
  `Papers.arxiv_2307_14610.WeightedGraph.variationSublevel`,
  `Papers.arxiv_2307_14610.WeightedGraph.paleyWiener_subset_variationSublevel`: Paley–Wiener
  bandlimited subspaces and variation sublevels.

## Source correspondence

- Section 2:
  - Eq. (2.1): `WeightedGraph.gradEnergy`, `WeightedGraph.gradNorm`.
  - Eq. (2.2): `WeightedGraph.laplacian`.
  - Eq. (2.3): `WeightedGraph.re_inner_laplacian_self_eq_gradEnergy`.
  - Definition 2 and Eq. (2.4): `WeightedGraph.paleyWiener`,
    `WeightedGraph.gradNorm_le_sqrt_mul_norm_of_mem_paleyWiener`.
  - Definition 3: `WeightedGraph.variationSublevel`,
    `WeightedGraph.paleyWiener_subset_variationSublevel`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2307_14610

/-! ### Finite Undirected Weighted Graphs -/

/-- An undirected weighted graph on a vertex type `V` with symmetric nonnegative edge weights
vanishing on the diagonal. Edges are pairs `(u, v)` with `weight u v ≠ 0`. -/
@[ext]
structure WeightedGraph (V : Type*) where
  /-- Edge weight function `w : V × V → ℝ`. -/
  weight : V → V → ℝ
  /-- Nonnegativity of edge weights. -/
  weight_nonneg : ∀ u v : V, 0 ≤ weight u v
  /-- Symmetry of edge weights: `w(u, v) = w(v, u)`. -/
  weight_symm : ∀ u v : V, weight u v = weight v u
  /-- Zero diagonal weights (no self-loops): `w(u, u) = 0`. -/
  weight_diag : ∀ u : V, weight u u = 0

namespace WeightedGraph

variable {V : Type*} (G : WeightedGraph V)

/-- Strict positivity of an edge weight when the weight is nonzero. -/
theorem weight_pos_of_ne_zero {u v : V} (h : G.weight u v ≠ 0) : 0 < G.weight u v :=
  lt_of_le_of_ne (G.weight_nonneg u v) h.symm

/-- The underlying simple graph on `V` whose edges are pairs `{u, v}` with `G.weight u v ≠ 0`. -/
@[expose]
def toSimpleGraph : SimpleGraph V where
  Adj u v := G.weight u v ≠ 0
  symm := ⟨fun _ _ h ↦ by rwa [G.weight_symm]⟩
  loopless := ⟨fun u h ↦ h (G.weight_diag u)⟩

@[simp]
theorem toSimpleGraph_adj (u v : V) : G.toSimpleGraph.Adj u v ↔ G.weight u v ≠ 0 :=
  Iff.rfl

theorem toSimpleGraph_def :
    G.toSimpleGraph =
      { Adj := fun u v ↦ G.weight u v ≠ 0
        symm := ⟨fun _ _ h ↦ by rwa [G.weight_symm]⟩
        loopless := ⟨fun u h ↦ h (G.weight_diag u)⟩ } :=
  rfl

/-- A weighted graph is *connected* if its underlying simple graph of nonzero-weight edges is
connected. -/
abbrev Connected : Prop :=
  G.toSimpleGraph.Connected

/-- The induced weighted subgraph on a subset `S : Finset V` of vertices, keeping weights between
vertices in `S`. -/
@[expose]
def inducedSubgraph (S : Finset V) : WeightedGraph S where
  weight u v := G.weight u.1 v.1
  weight_nonneg u v := G.weight_nonneg u.1 v.1
  weight_symm u v := G.weight_symm u.1 v.1
  weight_diag u := G.weight_diag u.1

@[simp]
theorem inducedSubgraph_weight (S : Finset V) (u v : S) :
    (G.inducedSubgraph S).weight u v = G.weight u.1 v.1 :=
  rfl

theorem inducedSubgraph_def (S : Finset V) :
    G.inducedSubgraph S =
      { weight := fun u v ↦ G.weight u.1 v.1
        weight_nonneg := fun u v ↦ G.weight_nonneg u.1 v.1
        weight_symm := fun u v ↦ G.weight_symm u.1 v.1
        weight_diag := fun u ↦ G.weight_diag u.1 } :=
  rfl

end WeightedGraph

/-! ### $\ell^1(G)$ and $\ell^2(G)$ Norms on Graph Signals -/

section Norms

variable {V : Type*} [Fintype V]

/-- The $\ell^1(G)$ norm `∑ v, ‖f v‖` of a complex-valued signal `f : V → ℂ`. -/
@[expose]
noncomputable def l1Norm (f : V → ℂ) : ℝ :=
  ∑ v : V, ‖f v‖

theorem l1Norm_def (f : V → ℂ) : l1Norm f = ∑ v : V, ‖f v‖ :=
  rfl

@[simp]
theorem l1Norm_zero : l1Norm (0 : V → ℂ) = 0 := by
  simp [l1Norm]

theorem l1Norm_nonneg (f : V → ℂ) : 0 ≤ l1Norm f :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem l1Norm_add_le (f g : V → ℂ) : l1Norm (f + g) ≤ l1Norm f + l1Norm g := by
  simp only [l1Norm, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ norm_add_le _ _

theorem l1Norm_smul (c : ℂ) (f : V → ℂ) : l1Norm (c • f) = ‖c‖ * l1Norm f := by
  simp only [l1Norm, Pi.smul_apply, smul_eq_mul, norm_mul, Finset.mul_sum]

/-- The $\ell^2(G)$ norm is bounded above by the $\ell^1(G)$ norm: `‖f‖_{\ell^2} ≤ ‖f‖_{\ell^1}`. -/
theorem norm_l2_le_l1Norm (f : V → ℂ) :
    ‖(WithLp.toLp 2 f : EuclideanSpace ℂ V)‖ ≤ l1Norm f := by
  refine (sq_le_sq₀ (norm_nonneg _) (l1Norm_nonneg f)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, l1Norm] using
    Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun v ↦ ‖f v‖)
      fun _ _ ↦ norm_nonneg _

/-- Cauchy–Schwarz bound from $\ell^2(G)$ to $\ell^1(G)$:
`‖f‖_{\ell^1} ≤ √|V| · ‖f‖_{\ell^2}`. -/
theorem l1Norm_le_sqrt_card_mul_norm_l2 (f : V → ℂ) :
    l1Norm f ≤ Real.sqrt (Fintype.card V : ℝ) * ‖(WithLp.toLp 2 f : EuclideanSpace ℂ V)‖ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset V) (fun _ ↦ (1 : ℝ))
    (fun v ↦ ‖f v‖)
  have h1 : (∑ _v : V, (1 : ℝ) ^ 2) = (Fintype.card V : ℝ) := by simp
  have h2 : (∑ v : V, ‖f v‖ ^ 2) = ‖(WithLp.toLp 2 f : EuclideanSpace ℂ V)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  rw [h1, h2] at hcs
  simpa [l1Norm, Real.sqrt_sq (norm_nonneg _)] using hcs

end Norms

/-! ### Weighted Gradient Energy, Gradient Norm, and Weighted Laplacian -/

namespace WeightedGraph

variable {V : Type*} [Fintype V] (G : WeightedGraph V)

/-- The weighted Dirichlet / gradient energy `(1 / 2) ∑_{u, v} ‖f u - f v‖^2 * w(u, v)`. -/
@[expose]
noncomputable def gradEnergy (f : V → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, ‖f u - f v‖ ^ 2 * G.weight u v

theorem gradEnergy_def (f : V → ℂ) :
    G.gradEnergy f = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, ‖f u - f v‖ ^ 2 * G.weight u v :=
  rfl

theorem gradEnergy_nonneg (f : V → ℂ) : 0 ≤ G.gradEnergy f :=
  mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _)
      (G.weight_nonneg _ _))

@[simp]
theorem gradEnergy_zero : G.gradEnergy 0 = 0 := by
  simp [gradEnergy]

/-- Adding a constant signal does not change the weighted gradient energy. -/
theorem gradEnergy_add_const (f : V → ℂ) (c : ℂ) :
    G.gradEnergy (fun v ↦ f v + c) = G.gradEnergy f := by
  simp [gradEnergy]

/-- The weighted gradient norm `‖∇ f‖_{\ell^2(G)}`. -/
@[expose]
noncomputable def gradNorm (f : V → ℂ) : ℝ :=
  Real.sqrt (G.gradEnergy f)

theorem gradNorm_def (f : V → ℂ) : G.gradNorm f = Real.sqrt (G.gradEnergy f) :=
  rfl

theorem gradNorm_nonneg (f : V → ℂ) : 0 ≤ G.gradNorm f :=
  Real.sqrt_nonneg _

@[simp]
theorem gradNorm_sq (f : V → ℂ) : G.gradNorm f ^ 2 = G.gradEnergy f :=
  Real.sq_sqrt (G.gradEnergy_nonneg f)

@[simp]
theorem gradNorm_zero : G.gradNorm 0 = 0 := by
  simp [gradNorm]

/-- Adding a constant signal leaves the weighted gradient norm unchanged. -/
theorem gradNorm_add_const (f : V → ℂ) (c : ℂ) :
    G.gradNorm (fun v ↦ f v + c) = G.gradNorm f := by
  simp [gradNorm, gradEnergy_add_const]

/-- The weighted combinatorial Laplace operator `(L f)(v) = ∑_u (f(v) - f(u)) w(v, u)` on
`EuclideanSpace ℂ V`. -/
@[expose]
noncomputable def laplacian : EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V where
  toFun f := WithLp.toLp 2 fun v ↦ ∑ u : V, (f v - f u) * (G.weight v u : ℂ)
  map_add' f g := by
    ext v
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  map_smul' c f := by
    ext v
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by ring

@[simp]
theorem laplacian_apply (f : EuclideanSpace ℂ V) (v : V) :
    G.laplacian f v = ∑ u : V, (f v - f u) * (G.weight v u : ℂ) :=
  rfl

/-- Discrete Green's identity for the weighted Laplacian:
`⟪L f, g⟫_ℂ = (1 / 2) ∑_{u, v} (g v - g u) * star (f v - f u) * w(v, u)`. -/
theorem inner_laplacian_eq_half_sum (f g : EuclideanSpace ℂ V) :
    ⟪G.laplacian f, g⟫_ℂ =
      (1 / 2 : ℂ) * ∑ v : V, ∑ u : V,
        (g v - g u) * star (f v - f u) * (G.weight v u : ℂ) := by
  have hL : ⟪G.laplacian f, g⟫_ℂ =
      ∑ v : V, ∑ u : V, g v * star (f v - f u) * (G.weight v u : ℂ) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [laplacian_apply, RCLike.inner_apply, map_sum, map_mul, Complex.star_def,
      Complex.conj_ofReal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  have hswap : (∑ v : V, ∑ u : V, g v * star (f v - f u) * (G.weight v u : ℂ)) =
      ∑ v : V, ∑ u : V, -(g u * star (f v - f u) * (G.weight v u : ℂ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [G.weight_symm u v, ← neg_sub (f v) (f u), star_neg]
    ring
  have h2 : (2 : ℂ) * ⟪G.laplacian f, g⟫_ℂ =
      ∑ v : V, ∑ u : V, (g v - g u) * star (f v - f u) * (G.weight v u : ℂ) := by
    calc (2 : ℂ) * ⟪G.laplacian f, g⟫_ℂ
        = ⟪G.laplacian f, g⟫_ℂ + ⟪G.laplacian f, g⟫_ℂ := two_mul _
      _ = (∑ v : V, ∑ u : V, g v * star (f v - f u) * (G.weight v u : ℂ)) +
            ∑ v : V, ∑ u : V, -(g u * star (f v - f u) * (G.weight v u : ℂ)) :=
          congrArg₂ (· + ·) hL (hL.trans hswap)
      _ = ∑ v : V, ∑ u : V, (g v - g u) * star (f v - f u) * (G.weight v u : ℂ) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
  rw [← h2]
  ring

/-- Quadratic form identity:
`re ⟪L f, f⟫_ℂ = ‖∇ f‖_{\ell^2(G)}^2` (i.e. `‖L^{1/2} f‖_{\ell^2}^2 = ‖∇ f‖_{\ell^2}^2`). -/
theorem re_inner_laplacian_self_eq_gradEnergy (f : EuclideanSpace ℂ V) :
    RCLike.re ⟪G.laplacian f, f⟫_ℂ = G.gradEnergy f := by
  rw [G.inner_laplacian_eq_half_sum]
  have hterm : ∀ v u : V,
      (f v - f u) * star (f v - f u) * (G.weight v u : ℂ) =
        ((‖f v - f u‖ ^ 2 * G.weight v u : ℝ) : ℂ) := fun v u ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  simp_rw [hterm]
  have hsum : (∑ v : V, ∑ u : V, ((‖f v - f u‖ ^ 2 * G.weight v u : ℝ) : ℂ)) =
      ((∑ v : V, ∑ u : V, ‖f v - f u‖ ^ 2 * G.weight v u : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hsum, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul]
  rfl

/-- Quadratic form identity in terms of `gradNorm`: `re ⟪L f, f⟫_ℂ = ‖∇ f‖_{\ell^2(G)}^2`. -/
theorem re_inner_laplacian_self_eq_gradNorm_sq (f : EuclideanSpace ℂ V) :
    RCLike.re ⟪G.laplacian f, f⟫_ℂ = G.gradNorm f ^ 2 := by
  rw [G.re_inner_laplacian_self_eq_gradEnergy, G.gradNorm_sq]

/-- The weighted graph Laplacian is symmetric (self-adjoint) on `EuclideanSpace ℂ V`. -/
theorem isSymmetric_laplacian : G.laplacian.IsSymmetric := fun f g ↦ by
  rw [G.inner_laplacian_eq_half_sum, ← inner_conj_symm, G.inner_laplacian_eq_half_sum,
    map_mul]
  congr 1
  · exact Complex.ext (by simp) (by simp)
  · rw [Finset.sum_comm]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [map_mul, Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal,
      G.weight_symm u v]
    rw [← neg_sub (f.ofLp v) (f.ofLp u), map_neg]
    ring

/-- The weighted graph Laplacian is positive semidefinite on `EuclideanSpace ℂ V`. -/
theorem isPositive_laplacian : G.laplacian.IsPositive :=
  ⟨G.isSymmetric_laplacian, fun f ↦ by
    rw [G.re_inner_laplacian_self_eq_gradEnergy]
    exact G.gradEnergy_nonneg f⟩

/-- `G.laplacian f = 0` iff `f` is constant along every edge with positive weight. -/
theorem laplacian_eq_zero_iff_forall_weight_eq (f : EuclideanSpace ℂ V) :
    G.laplacian f = 0 ↔ ∀ u v : V, G.weight u v ≠ 0 → f u = f v := by
  constructor
  · intro hL u v hw
    have hE : G.gradEnergy f = 0 := by
      rw [← G.re_inner_laplacian_self_eq_gradEnergy, hL, inner_zero_left, map_zero]
    have hsum : ∑ x : V, ∑ y : V, ‖f x - f y‖ ^ 2 * G.weight x y = 0 := by
      linarith [show G.gradEnergy f =
        (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, ‖f x - f y‖ ^ 2 * G.weight x y from rfl]
    have hrow : ∑ y : V, ‖f u - f y‖ ^ 2 * G.weight u y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        Finset.sum_nonneg fun y _ ↦ mul_nonneg (sq_nonneg _) (G.weight_nonneg x y)).mp
        hsum u (Finset.mem_univ u)
    have hcell : ‖f u - f v‖ ^ 2 * G.weight u v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
        mul_nonneg (sq_nonneg _) (G.weight_nonneg u y)).mp hrow v (Finset.mem_univ v)
    rcases mul_eq_zero.mp hcell with hnorm | hw0
    · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
    · exact False.elim (hw hw0)
  · intro hconst
    ext v
    simp only [laplacian_apply, PiLp.zero_apply]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hw : G.weight v u = 0
    · simp [hw]
    · simp [hconst v u hw]

/-- On a connected weighted graph, `G.laplacian f = 0` iff `f` is constant on `V`. -/
theorem Connected.laplacian_eq_zero_iff_const (hG : G.Connected) (f : EuclideanSpace ℂ V) :
    G.laplacian f = 0 ↔ ∀ u v : V, f u = f v := by
  rw [G.laplacian_eq_zero_iff_forall_weight_eq]
  refine ⟨fun h u v ↦ ?_, fun h u v _ ↦ h u v⟩
  obtain ⟨p⟩ := hG.preconnected u v
  induction p with
  | nil => rfl
  | @cons _ b c hadj _ ih => exact (h _ b hadj).trans ih

end WeightedGraph

/-! ### Normalized Zero Eigenfunction $\varphi_0 = \chi_G / \sqrt{|V|}$ -/

section ZeroEigenfunction

variable (V : Type*) [Fintype V]

/-- The normalized constant function `φ₀(v) = 1 / √|V|` on `V`, corresponding to the zero
eigenvalue of the graph Laplacian. -/
@[expose]
noncomputable def zeroEigenfunction : EuclideanSpace ℂ V :=
  WithLp.toLp 2 fun _ : V ↦ ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ)

@[simp]
theorem zeroEigenfunction_apply (v : V) :
    zeroEigenfunction V v = ((1 / Real.sqrt (Fintype.card V : ℝ) : ℝ) : ℂ) :=
  rfl

/-- On a nonempty finite vertex set, `zeroEigenfunction V` has unit $\ell^2$ norm. -/
theorem norm_zeroEigenfunction [Nonempty V] : ‖zeroEigenfunction V‖ = 1 := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine (sq_eq_one_iff.mp ?_).resolve_right (by linarith [norm_nonneg (zeroEigenfunction V)])
  rw [EuclideanSpace.norm_sq_eq]
  simp only [zeroEigenfunction_apply, Complex.norm_real, Real.norm_eq_abs, one_div, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hcard.le, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hcard.ne'

/-- `zeroEigenfunction V` lies in the kernel of `G.laplacian` for every weighted graph `G`. -/
@[simp]
theorem WeightedGraph.laplacian_zeroEigenfunction (G : WeightedGraph V) :
    G.laplacian (zeroEigenfunction V) = 0 := by
  ext v
  simp [G.laplacian_apply]

end ZeroEigenfunction

/-! ### Paley–Wiener Spaces $\mathbf{E}_\omega(G)$ and Variation Sublevels $\mathcal{X}_\tau(G)$ -/

section ConjSignal

variable {V : Type*}

/-- Entrywise complex conjugation on `EuclideanSpace ℂ V`. -/
@[expose]
noncomputable def conjSignal (f : EuclideanSpace ℂ V) : EuclideanSpace ℂ V :=
  WithLp.toLp 2 fun v ↦ star (f v)

@[simp]
theorem conjSignal_apply (f : EuclideanSpace ℂ V) (v : V) :
    conjSignal f v = star (f v) :=
  rfl

end ConjSignal

namespace WeightedGraph

variable {V : Type*} [Fintype V] (G : WeightedGraph V)

/-- **Paley–Wiener space of bandlimited signals**:
$\mathbf{E}_\omega(G) \subset \ell^2(G)$ is the point-spectral subspace of the weighted Laplacian
`G.laplacian` selected by `(-∞, ω]` (equivalently `[0, ω]` since `L ≥ 0`). -/
@[expose]
noncomputable def paleyWiener (ω : ℝ) : Submodule ℂ (EuclideanSpace ℂ V) :=
  Module.End.pointSpectralSubspace G.laplacian (Set.Iic ω)

theorem paleyWiener_def (ω : ℝ) :
    G.paleyWiener ω = Module.End.pointSpectralSubspace G.laplacian (Set.Iic ω) :=
  rfl

/-- In any ordered eigenbasis of `G.laplacian`, `G.paleyWiener ω` is spanned by the eigenvectors
whose eigenvalues are at most `ω`. -/
theorem paleyWiener_eq_eigenvectorSpan {n : ℕ}
    (hn : Module.finrank ℂ (EuclideanSpace ℂ V) = n) (ω : ℝ) :
    G.paleyWiener ω =
      G.isSymmetric_laplacian.eigenvectorSpan hn
        {i | G.isSymmetric_laplacian.eigenvalues hn i ≤ ω} :=
  G.isSymmetric_laplacian.pointSpectralSubspace_eq_eigenvectorSpan hn (Set.Iic ω)

/-- The orthogonal projection onto `G.paleyWiener ω` coincides with the functional calculus
`𝟙_{(-∞, ω]}(L)` of `G.laplacian`. -/
theorem coe_starProjection_paleyWiener (ω : ℝ) :
    ((G.paleyWiener ω).starProjection : EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V) =
      G.isSymmetric_laplacian.cfc ((Set.Iic ω).indicator 1) :=
  G.isSymmetric_laplacian.coe_starProjection_pointSpectralSubspace (Set.Iic ω)

/-- **Bernstein gradient inequality** (Eq. (2.4) for `t = 1/2`): every bandlimited signal
`f ∈ G.paleyWiener ω` (with `0 ≤ ω`) satisfies `‖∇ f‖_{\ell^2(G)} ≤ √ω · ‖f‖_{\ell^2(G)}`. -/
theorem gradNorm_le_sqrt_mul_norm_of_mem_paleyWiener {ω : ℝ} (hω : 0 ≤ ω)
    {f : EuclideanSpace ℂ V} (hf : f ∈ G.paleyWiener ω) :
    G.gradNorm f ≤ Real.sqrt ω * ‖f‖ := by
  have hquad : RCLike.re ⟪G.laplacian f, f⟫_ℂ ≤ ω * ‖f‖ ^ 2 :=
    G.isSymmetric_laplacian.re_inner_apply_self_le_of_pointSpectrumIn
      (fun x hx ↦ Module.End.map_pointSpectralSubspace_le ⟨x, hx, rfl⟩)
      (Module.End.pointSpectrumIn_pointSpectralSubspace G.laplacian (Set.Iic ω)) hf
  rw [G.re_inner_laplacian_self_eq_gradNorm_sq] at hquad
  refine (sq_le_sq₀ (G.gradNorm_nonneg f) (by positivity)).mp ?_
  calc G.gradNorm f ^ 2 ≤ ω * ‖f‖ ^ 2 := hquad
    _ = (Real.sqrt ω * ‖f‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hω]

/-- Because `G.weight` is real-valued, `G.laplacian` commutes with entrywise conjugation. -/
theorem laplacian_conjSignal (f : EuclideanSpace ℂ V) :
    G.laplacian (conjSignal f) = conjSignal (G.laplacian f) := by
  ext v
  simp only [laplacian_apply, conjSignal_apply, map_sum, map_mul, map_sub,
    Complex.star_def, Complex.conj_ofReal]

/-- `G.paleyWiener ω` is closed under entrywise complex conjugation. -/
theorem conjSignal_mem_paleyWiener {ω : ℝ} {f : EuclideanSpace ℂ V} (hf : f ∈ G.paleyWiener ω) :
    conjSignal f ∈ G.paleyWiener ω := by
  rw [paleyWiener_def, Module.End.pointSpectralSubspace_eq_span] at hf ⊢
  refine Submodule.span_induction (fun x hx ↦ ?_) (by convert Submodule.zero_mem _; ext v; simp)
    (fun x y _ _ hx hy ↦ ?_) (fun c x _ hx ↦ ?_) hf
  · obtain ⟨μ, hμ, hvec, hne⟩ := hx
    refine Submodule.subset_span ⟨μ, hμ, Module.End.mem_genEigenspace_one.mpr ?_, fun h0 ↦ hne ?_⟩
    · calc G.laplacian (conjSignal x) = conjSignal (G.laplacian x) := G.laplacian_conjSignal x
        _ = conjSignal ((μ : ℂ) • x) :=
            congrArg conjSignal (Module.End.mem_genEigenspace_one.mp hvec)
        _ = (μ : ℂ) • conjSignal x := by
            ext v
            simp [Complex.conj_ofReal]
    · ext v
      have hv := congrFun (congrArg WithLp.ofLp h0) v
      simp only [conjSignal_apply, PiLp.zero_apply, star_eq_zero] at hv ⊢
      exact hv
  · have hadd : conjSignal (x + y) = conjSignal x + conjSignal y := by ext v; simp
    rw [hadd]
    exact Submodule.add_mem _ hx hy
  · have hsmul : conjSignal (c • x) = star c • conjSignal x := by ext v; simp
    rw [hsmul]
    exact Submodule.smul_mem _ _ hx

/-- The entrywise real part of a signal in `G.paleyWiener ω` remains in `G.paleyWiener ω`. -/
theorem reSignal_mem_paleyWiener {ω : ℝ} {f : EuclideanSpace ℂ V} (hf : f ∈ G.paleyWiener ω) :
    (WithLp.toLp 2 fun v ↦ ((f v).re : ℂ)) ∈ G.paleyWiener ω := by
  have heq : (WithLp.toLp 2 fun v ↦ ((f v).re : ℂ)) =
      ((1 / 2 : ℂ)) • (f + conjSignal f) := by
    ext v
    simp only [PiLp.smul_apply, PiLp.add_apply, conjSignal_apply, Complex.star_def, smul_eq_mul]
    rw [Complex.add_conj]
    push_cast
    ring
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ hf (G.conjSignal_mem_paleyWiener hf))

/-- The entrywise imaginary part of a signal in `G.paleyWiener ω` remains in `G.paleyWiener ω`.
-/
theorem imSignal_mem_paleyWiener {ω : ℝ} {f : EuclideanSpace ℂ V} (hf : f ∈ G.paleyWiener ω) :
    (WithLp.toLp 2 fun v ↦ ((f v).im : ℂ)) ∈ G.paleyWiener ω := by
  have heq : (WithLp.toLp 2 fun v ↦ ((f v).im : ℂ)) =
      (-(Complex.I / 2)) • (f - conjSignal f) := by
    ext v
    simp only [PiLp.smul_apply, PiLp.sub_apply, conjSignal_apply, Complex.star_def, smul_eq_mul]
    rw [Complex.sub_conj]
    calc ((f v).im : ℂ) = ((f v).im : ℂ) * (-Complex.I * Complex.I) := by simp
      _ = -(Complex.I / 2) * (((2 * (f v).im : ℝ) : ℂ) * Complex.I) := by
          push_cast
          ring
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hf (G.conjSignal_mem_paleyWiener hf))

/-- **Variation sublevel set**:
$\mathcal{X}_\tau(G) = \{f \in \ell^2(G) : \|\nabla f\|_{\ell^2(G)} \le
\sqrt{\tau} \|f\|_{\ell^2(G)}\}$. -/
@[expose]
def variationSublevel (τ : ℝ) : Set (EuclideanSpace ℂ V) :=
  {f : EuclideanSpace ℂ V | G.gradNorm f ≤ Real.sqrt τ * ‖f‖}

theorem mem_variationSublevel_iff (τ : ℝ) (f : EuclideanSpace ℂ V) :
    f ∈ G.variationSublevel τ ↔ G.gradNorm f ≤ Real.sqrt τ * ‖f‖ :=
  Iff.rfl

/-- `G.variationSublevel τ` is closed under complex scalar multiplication. -/
theorem smul_mem_variationSublevel {τ : ℝ} {f : EuclideanSpace ℂ V}
    (hf : f ∈ G.variationSublevel τ) (c : ℂ) :
    c • f ∈ G.variationSublevel τ := by
  rw [mem_variationSublevel_iff] at hf ⊢
  have hgrad : G.gradNorm (c • f.ofLp) = ‖c‖ * G.gradNorm f.ofLp := by
    unfold gradNorm gradEnergy
    have hsum :
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, ‖(c • f.ofLp) u - (c • f.ofLp) v‖ ^ 2 * G.weight u v =
          ‖c‖ ^ 2 * ((1 / 2 : ℝ) * ∑ u : V, ∑ v : V, ‖f.ofLp u - f.ofLp v‖ ^ 2 * G.weight u v) := by
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, mul_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]
  have hcoe : (c • f).ofLp = c • f.ofLp := rfl
  rw [hcoe, hgrad, norm_smul]
  calc ‖c‖ * G.gradNorm f.ofLp ≤ ‖c‖ * (Real.sqrt τ * ‖f‖) :=
        mul_le_mul_of_nonneg_left hf (norm_nonneg _)
    _ = Real.sqrt τ * (‖c‖ * ‖f‖) := by ring

/-- Every `G.variationSublevel τ` contains `zeroEigenfunction V`, so it is always nonempty. -/
theorem zeroEigenfunction_mem_variationSublevel (τ : ℝ) :
    zeroEigenfunction V ∈ G.variationSublevel τ := by
  rw [mem_variationSublevel_iff]
  have h0 : G.gradNorm (zeroEigenfunction V) = 0 := by
    rw [gradNorm, gradEnergy]
    simp [zeroEigenfunction_apply]
  rw [h0]
  positivity

/-- For every `0 ≤ ω`, the Paley–Wiener space is contained in the variation sublevel set:
`G.paleyWiener ω ⊆ G.variationSublevel ω`. -/
theorem paleyWiener_subset_variationSublevel {ω : ℝ} (hω : 0 ≤ ω) :
    (G.paleyWiener ω : Set (EuclideanSpace ℂ V)) ⊆ G.variationSublevel ω :=
  fun _ hf ↦ G.gradNorm_le_sqrt_mul_norm_of_mem_paleyWiener hω hf

end WeightedGraph

end Papers.arxiv_2307_14610
