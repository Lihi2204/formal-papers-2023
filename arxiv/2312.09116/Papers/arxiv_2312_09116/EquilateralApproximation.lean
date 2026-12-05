module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chong-Son Dröge and Anna Weller,
   "Numerical Computation of Non-Equilateral Quantum Graph Spectra",
   arXiv:2312.09116 (v1), https://arxiv.org/abs/2312.09116v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2312_09116.EdgeSubdivision
public import Papers.arxiv_2312_09116.HarmonicLaplacian

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Equilateral Quantum Graph Spectra, GCD Representations, and Floor/Ceil Approximations

This module formalizes Section 4 and Section 5.1 of
Chong-Son Dröge and Anna Weller, "Numerical Computation of Non-Equilateral Quantum Graph Spectra"
(`arXiv:2312.09116v1`):

1. **Equilateral metric graphs and Theorem 3 (`\label{th:equilateral_spectrum}`, lines 338–353)**:
   defines `IsEquilateral`, relates the vertex-reduced NEP matrix $\mathbf{H}(\lambda)$ to the
   harmonic graph Laplacian $\Delta_{\mathcal{G}}$ via `equilateral_nepMatrix_mulVec_eq_zero_iff`,
   and proves `equilateral_isNKEigenvalue_iff_harmLapEigenvalue` identifying non-Dirichlet
   Neumann–Kirchhoff eigenvalues $\lambda$ of an equilateral metric graph of edge length $\ell > 0$
   with $1 - \cos(\sqrt{\lambda}\,\ell) \in \mathrm{spec}(\Delta_{\mathcal{G}})$.
2. **Vertex eigenvalue branch rule (`\eqref{eq:vertex_eigenvalue_rule}`, lines 357–366) and $K_4$
   ground-branch witness**: defines `vertexEigenvalueBranch`, proves the trigonometric inversion
   identity `one_sub_cos_sqrt_vertexEigenvalueBranch` and full surjectivity over all
   $k \in \mathbb{N}$ (`exists_nat_vertexEigenvalueBranch_eq`), and exhibits the $K_4$ witness
   `exists_k4_eigenvalue_not_pos_branch` showing that $k = 0$ is required alongside $k \ge 1$.
3. **Exact equilateral GCD representations and irrationality obstruction (lines 395–400 & Figure
   1(a))**: constructs exact equilateral subdivisions for positive integer edge lengths via
   `Finset.gcd` (`equilateralNatRepresentation`, instantiated on Figure 1(a) with lengths
   $(2, 4, 6)$ and $h = 2$) and positive rational edge lengths (`equilateralRatRepresentation`),
   and proves `not_exists_equilateral_subdivision_of_irrational_ratio` when an edge-length ratio is
   irrational.
4. **Equilateral approximations, $\ell_2$ distance, and Algorithm 1 (Definitions 2–4, lines
   477–504; Algorithm 1, lines 525–538; Figures 1(b) & 2)**: defines `withEdgeLen`,
   `equilateralApproxDist`, `IsEquilateralFloorApprox`, `IsEquilateralCeilApprox`, and the floor
   and ceil subdivision approximations (`floorApproxGraph`, `ceilApproxGraph`), proves the
   $\sqrt{|E|}\,h$ $\ell_2$-distance bound and convergence to $0$ for $h = 2^{-J}$ as
   $J \to \infty$, and instantiates Figures 1(b) and 2.

## Main declarations

- **Equilateral spectrum (Theorem 3)**: `IsEquilateral`, `isEquilateral_def`,
  `IsEquilateral.edgeLen_eq`, `isEquilateral_simpleGraphMetricGraph`,
  `equilateral_nepMatrix_mulVec_eq_zero_iff`,
  `equilateral_isNKEigenvalue_iff_harmLapEigenvalue`.
- **Vertex eigenvalue branch rule**: `vertexEigenvalueBranch`, `vertexEigenvalueBranch_def`,
  `one_sub_cos_sqrt_vertexEigenvalueBranch`, `exists_nat_vertexEigenvalueBranch_eq`,
  `exists_k4_eigenvalue_not_pos_branch`.
- **Rational/integer GCD representations and irrationality obstruction**:
  `equilateralNatRepresentation`, `fig1aStarGraph`, `fig1a_equilateralNatRepresentation`,
  `equilateralRatRepresentation`, `not_exists_equilateral_subdivision_of_irrational_ratio`.
- **Definitions 2–4, Algorithm 1, and Figures 1(b) & 2**: `withEdgeLen`, `withEdgeLen_def`,
  `withEdgeLen_edgeLen`, `equilateralApproxDist`, `equilateralApproxDist_def`,
  `equilateralApproxDist_nonneg`, `IsEquilateralFloorApprox`, `isEquilateralFloorApprox_def`,
  `IsEquilateralCeilApprox`, `isEquilateralCeilApprox_def`, `floorSubdivCount`,
  `ceilSubdivCount`, `floorApproxLen`, `ceilApproxLen`, `floorSubdivPNat`, `ceilSubdivPNat`,
  `floorApproxGraph`, `ceilApproxGraph`,
  `isEquilateral_floorApproxGraph`, `isEquilateral_ceilApproxGraph`,
  `isEquilateralFloorApprox_floorApproxLen`, `isEquilateralCeilApprox_ceilApproxLen`,
  `equilateralApproxDist_floorApproxLen_le`, `equilateralApproxDist_ceilApproxLen_le`,
  `tendsto_equilateralApproxDist_floorApproxLen`,
  `tendsto_equilateralApproxDist_ceilApproxLen`, `fig1bPathGraph`, `fig1b_floorApprox_witness`,
  `fig2PathGraph`, `fig2_floorApprox_sequence_witness`.

## Source correspondence

`main.tex` (`arXiv:2312.09116v1`, Sections 4 and 5.1):
- Theorem 3 (`\label{th:equilateral_spectrum}`, lines 338–353): `IsEquilateral`,
  `equilateral_nepMatrix_mulVec_eq_zero_iff`, `equilateral_isNKEigenvalue_iff_harmLapEigenvalue`.
- Equation `\eqref{eq:vertex_eigenvalue_rule}` (lines 357–366): `vertexEigenvalueBranch`,
  `one_sub_cos_sqrt_vertexEigenvalueBranch`, `exists_nat_vertexEigenvalueBranch_eq`,
  `exists_k4_eigenvalue_not_pos_branch`.
- Lines 395–400 and Figure 1(a) (`\label{fig:extended_equil_graph_representation}`, lines
  405–438): `equilateralNatRepresentation`, `fig1aStarGraph`,
  `fig1a_equilateralNatRepresentation`, `equilateralRatRepresentation`,
  `not_exists_equilateral_subdivision_of_irrational_ratio`.
- Definitions 2–4 (lines 477–504), Algorithm 1 (`\label{alg:floor_equi_approximation}`, lines
  525–538), Figure 1(b) (`\label{fig:equilateral_approximation_graph}`, lines 441–467), and
  Figure 2 (`\label{fig:equi_floor_approximation}`, lines 541–605): `withEdgeLen`,
  `equilateralApproxDist`, `IsEquilateralFloorApprox`, `IsEquilateralCeilApprox`,
  `floorSubdivCount`, `ceilSubdivCount`, `floorApproxLen`, `ceilApproxLen`, `floorApproxGraph`,
  `ceilApproxGraph`, `equilateralApproxDist_floorApproxLen_le`,
  `equilateralApproxDist_ceilApproxLen_le`, `tendsto_equilateralApproxDist_floorApproxLen`,
  `tendsto_equilateralApproxDist_ceilApproxLen`, `fig1b_floorApprox_witness`,
  `fig2_floorApprox_sequence_witness`.

## Formalization Notes

- `arXiv:2312.09116v1`, Section 4 (`\eqref{eq:vertex_eigenvalue_rule}`, lines 357–366): the text
  specifies $k = 1, 2, 3, \ldots$ in the branch formula for vertex eigenvalues $\lambda_{\mu, k}$,
  omitting the $k = 0$ even branch $\lambda_{\mu, 0} = (\arccos(1 - \mu) / \ell)^2$ needed to
  recover eigenvalues in $(0, (\pi / \ell)^2)$. On $K_4$ with $\ell = 1$,
  $\lambda_0 = \arccos(-1/3)^2$ is a Neumann–Kirchhoff eigenvalue (corresponding to $\mu = 4/3$)
  attained uniquely at $k = 0$ and not for any $k \ge 1$ (`exists_k4_eigenvalue_not_pos_branch`).
-/

public section

namespace Papers.arxiv_2312_09116

open Filter Finset Matrix MeasureTheory MetricGraph Set SimpleGraph
open scoped InnerProductSpace Topology

/-! ### 1. Equilateral Metric Graphs and Theorem 3 -/

section EquilateralSpectrum

/-- A compact rayless metric graph `G` is equilateral with edge length `ℓ` if every bounded edge
has length `ℓ` (`main.tex` line 338). -/
def IsEquilateral {V BEdge : Type*} (G : MetricGraph V BEdge Empty) (ℓ : ℝ) : Prop :=
  ∀ e : BEdge, G.edgeLen e = ℓ

/-- Definitional expansion of `IsEquilateral`. -/
theorem isEquilateral_def {V BEdge : Type*} (G : MetricGraph V BEdge Empty) (ℓ : ℝ) :
    IsEquilateral G ℓ ↔ ∀ e : BEdge, G.edgeLen e = ℓ :=
  Iff.rfl

/-- Unfolding helper for `IsEquilateral`. -/
theorem IsEquilateral.edgeLen_eq {V BEdge : Type*} {G : MetricGraph V BEdge Empty} {ℓ : ℝ}
    (h : IsEquilateral G ℓ) (e : BEdge) : G.edgeLen e = ℓ :=
  h e

/-- The simple-graph metric realization with constant edge length `ℓ > 0` is equilateral. -/
theorem isEquilateral_simpleGraphMetricGraph {V : Type*} (G : SimpleGraph V)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsEquilateral (simpleGraphMetricGraph G (fun _ ↦ ℓ) (fun _ ↦ hℓ)) ℓ :=
  fun _ ↦ rfl

/-- On an equilateral simple graph with positive vertex degrees and $\sin(\sqrt{\lambda}\,\ell) \neq
0$, $\mathbf{H}(\lambda)x = 0$ holds if and only if $x$ is an eigenvector of the harmonic graph
Laplacian $\Delta_{\mathcal{G}}$ with eigenvalue $1 - \cos(\sqrt{\lambda}\,\ell)$ (`main.tex`
lines 341–343). -/
theorem equilateral_nepMatrix_mulVec_eq_zero_iff
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) {ℓ lam : ℝ} (hsin : Real.sin (Real.sqrt lam * ℓ) ≠ 0)
    (x : V → ℝ) :
    nepMatrix G (fun _ ↦ ℓ) lam *ᵥ x = 0 ↔
      harmLapMatrix G *ᵥ x = (1 - Real.cos (Real.sqrt lam * ℓ)) • x := by
  have hsin_inv : (Real.sin (Real.sqrt lam * ℓ))⁻¹ ≠ 0 := inv_ne_zero hsin
  simp only [funext_iff, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
  refine forall_congr' fun i ↦ ?_
  have hdeg_ne : (G.degree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg i).ne'
  rw [nepMatrix_mulVec_apply, harmLapMatrix_mulVec_apply_of_degree_pos G (hdeg i), ← Finset.mul_sum,
    Finset.sum_attach (G.neighborFinset i)
      (fun v ↦ x v - Real.cos (Real.sqrt lam * ℓ) * x i),
    Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree i, nsmul_eq_mul,
    mul_eq_zero, or_iff_right hsin_inv, sub_eq_zero]
  constructor
  · intro hsum
    have havg : (G.degree i : ℝ)⁻¹ * ∑ v ∈ G.neighborFinset i, x v =
        Real.cos (Real.sqrt lam * ℓ) * x i := by
      rw [hsum, ← mul_assoc, inv_mul_cancel₀ hdeg_ne, one_mul]
    rw [havg]; ring
  · intro heig
    have havg : (G.degree i : ℝ)⁻¹ * ∑ v ∈ G.neighborFinset i, x v =
        Real.cos (Real.sqrt lam * ℓ) * x i := by linarith
    calc ∑ v ∈ G.neighborFinset i, x v
        = (G.degree i : ℝ) * ((G.degree i : ℝ)⁻¹ * ∑ v ∈ G.neighborFinset i, x v) := by
            rw [← mul_assoc, mul_inv_cancel₀ hdeg_ne, one_mul]
      _ = (G.degree i : ℝ) * (Real.cos (Real.sqrt lam * ℓ) * x i) := by rw [havg]

private lemma exists_edgeH2_of_edgeBoundarySin_local {L : ℝ} (hL : 0 < L) {z : ℝ} (hz : 0 ≤ z)
    (a b : ℝ) :
    ∃ w : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2 2,
      (∀ x ∈ Icc 0 L, TauCeti.Wkp.intervalVal hL w x = edgeBoundarySin L z a b x) ∧
      (∀ x ∈ Icc 0 L,
        TauCeti.Wkp.intervalDeriv hL w x = deriv (edgeBoundarySin L z a b) x) ∧
      (fun x ↦ -TauCeti.Wkp.secondDeriv L w x) =ᵐ[volume.restrict (Ioo 0 L)]
        fun x ↦ z * TauCeti.Wkp.intervalVal hL w x := by
  have hcd : ContDiff ℝ ⊤ (edgeBoundarySin L z a b) := by
    rw [show edgeBoundarySin L z a b = fun x ↦ (Real.sin (Real.sqrt z * L))⁻¹ *
      (a * Real.sin (Real.sqrt z * (L - x)) + b * Real.sin (Real.sqrt z * x)) from
      funext (edgeBoundarySin_def L z a b)]
    fun_prop
  have hd2 : iteratedDeriv 2 (edgeBoundarySin L z a b) =
      fun t ↦ -z * edgeBoundarySin L z a b t := by
    ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hasDerivAt_deriv_edgeBoundarySin L hz a b t).deriv
  have hcd2 : ContDiff ℝ 2 (edgeBoundarySin L z a b) := hcd.of_le le_top
  have hmem : ∀ {f : ℝ → ℝ}, Continuous f → MemLp f 2 (volume.restrict (Ioo 0 L)) := fun hf ↦
    hf.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  obtain ⟨w, hw0, hw1, hw2⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hcd2.contDiffOn
    (hmem hcd2.continuous) (hmem (hcd2.continuous_deriv (by norm_num)))
    (hmem (hcd2.continuous_iteratedDeriv 2 (by norm_num)))
  have hval_ae := (TauCeti.Wkp.value_ae_eq_intervalVal hL w).symm.trans hw0
  rw [restrict_Ioo_eq_restrict_Icc] at hval_ae
  have hval_eq : EqOn (TauCeti.Wkp.intervalVal hL w) (edgeBoundarySin L z a b) (Icc 0 L) :=
    Measure.eqOn_Icc_of_ae_eq volume hL.ne hval_ae
      (TauCeti.Wkp.continuous_intervalVal hL w).continuousOn hcd2.continuous.continuousOn
  have hder_ae := (TauCeti.Wkp.gradient_ae_eq_intervalDeriv hL w).symm.trans hw1
  rw [restrict_Ioo_eq_restrict_Icc] at hder_ae
  have hder_eq : EqOn (TauCeti.Wkp.intervalDeriv hL w)
      (deriv (edgeBoundarySin L z a b)) (Icc 0 L) :=
    Measure.eqOn_Icc_of_ae_eq volume hL.ne hder_ae
      (TauCeti.Wkp.continuous_intervalDeriv hL w).continuousOn
      (hcd2.continuous_deriv (by norm_num)).continuousOn
  refine ⟨w, hval_eq, hder_eq, ?_⟩
  filter_upwards [hw2, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  rw [TauCeti.Wkp.secondDeriv_def, hx, hd2, hval_eq (Ioo_subset_Icc_self hxIoo)]; ring

private noncomputable def incidHalfEdgeEquivNeighborLocal {V : Type*} (G : SimpleGraph V)
    (ℓ : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) (hℓ : ∀ e, 0 < ℓ e) (v : V) :
    (simpleGraphMetricGraph G ℓ hℓ).IncidHalfEdge v ≃ { w : V // G.Adj v w } where
  toFun
    | .outEdge e he => ⟨(simpleGraphMetricGraph G ℓ hℓ).tgt e,
        he ▸ simpleGraphMetricGraph_adj G ℓ hℓ e⟩
    | .inEdge e he => ⟨(simpleGraphMetricGraph G ℓ hℓ).src e,
        he ▸ (simpleGraphMetricGraph_adj G ℓ hℓ e).symm⟩
    | .ray r _ => r.elim
  invFun w := by
    classical
    let e : { p : Sym2 V // p ∈ G.edgeSet } := ⟨s(v, w.1), G.mem_edgeSet.mpr w.2⟩
    exact if h : (simpleGraphMetricGraph G ℓ hℓ).src e = v ∧
        (simpleGraphMetricGraph G ℓ hℓ).tgt e = w.1 then .outEdge e h.1
    else .inEdge e (by
      rcases Sym2.eq_iff.mp (simpleGraphMetricGraph_endpoints G ℓ hℓ e) with h1 | h2
      · exact (h h1).elim
      · exact h2.2)
  left_inv h := by
    classical
    let Γ := simpleGraphMetricGraph G ℓ hℓ
    cases h with
    | outEdge e he =>
      have hadj := simpleGraphMetricGraph_adj G ℓ hℓ e
      have he_eq : (⟨s(v, Γ.tgt e), G.mem_edgeSet.mpr (he ▸ hadj)⟩ :
          { p : Sym2 V // p ∈ G.edgeSet }) = e :=
        Subtype.ext (he ▸ simpleGraphMetricGraph_endpoints G ℓ hℓ e)
      dsimp only; rw [dite_eq_left_of_eq_true
        (eq_true ⟨(congrArg Γ.src he_eq).trans he, congrArg Γ.tgt he_eq⟩)]; congr 1
    | inEdge e he =>
      have hadj := simpleGraphMetricGraph_adj G ℓ hℓ e
      have hsym : s(v, Γ.src e) = e.1 := by
        rw [← he, Sym2.eq_swap]; exact simpleGraphMetricGraph_endpoints G ℓ hℓ e
      have he_eq : (⟨s(v, Γ.src e), G.mem_edgeSet.mpr (he ▸ hadj.symm)⟩ :
          { p : Sym2 V // p ∈ G.edgeSet }) = e := Subtype.ext hsym
      have hnot : ¬ (Γ.src ⟨s(v, Γ.src e), G.mem_edgeSet.mpr (he ▸ hadj.symm)⟩ = v ∧
          Γ.tgt ⟨s(v, Γ.src e), G.mem_edgeSet.mpr (he ▸ hadj.symm)⟩ = Γ.src e) := fun hc ↦
        G.ne_of_adj hadj (((congrArg Γ.src he_eq).symm.trans hc.1).trans he.symm)
      dsimp only; rw [dite_eq_right_of_eq_false (eq_false hnot)]; congr 1
    | ray r _ => exact r.elim
  right_inv w := by
    classical
    dsimp only
    split_ifs with hc
    · exact Subtype.ext hc.2
    · apply Subtype.ext
      rcases Sym2.eq_iff.mp
        (simpleGraphMetricGraph_endpoints G ℓ hℓ ⟨s(v, w.1), G.mem_edgeSet.mpr w.2⟩) with h1 | h2
      · exact (hc h1).elim
      · exact h2.1

private lemma sum_halfEdgeNormalDerivL_eq_local
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) (hℓ : ∀ e, 0 < ℓ e)
    (z : ℝ) (Φ : V → ℝ) (U : (simpleGraphMetricGraph G ℓ hℓ).GraphH2)
    (hder : ∀ (e : { p : Sym2 V // p ∈ G.edgeSet }) (x : ℝ) (_ : x ∈ Icc 0 (ℓ e)),
      edgeH2Deriv U e x = deriv (edgeBoundarySin (ℓ e) z
        (Φ ((simpleGraphMetricGraph G ℓ hℓ).src e))
        (Φ ((simpleGraphMetricGraph G ℓ hℓ).tgt e))) x)
    (i : V) [Fintype ((simpleGraphMetricGraph G ℓ hℓ).IncidHalfEdge i)] :
    (∑ h : (simpleGraphMetricGraph G ℓ hℓ).IncidHalfEdge i,
      (simpleGraphMetricGraph G ℓ hℓ).halfEdgeNormalDerivL h U) =
      Real.sqrt z * (nepMatrix G ℓ z *ᵥ Φ) i := by
  classical
  rw [← Equiv.sum_comp (incidHalfEdgeEquivNeighborLocal G ℓ hℓ i).symm]
  let g : V → ℝ := fun w ↦ if h : G.Adj i w then
    (Real.sin (Real.sqrt z * ℓ ⟨s(i, w), G.mem_edgeSet.mpr h⟩))⁻¹ *
      (Real.sqrt z * (Φ w - Real.cos (Real.sqrt z * ℓ ⟨s(i, w), G.mem_edgeSet.mpr h⟩) * Φ i))
    else 0
  have hnb : (∑ w : { w : V // G.Adj i w }, (simpleGraphMetricGraph G ℓ hℓ).halfEdgeNormalDerivL
      ((incidHalfEdgeEquivNeighborLocal G ℓ hℓ i).symm w) U) =
      ∑ w ∈ G.neighborFinset i, g w := by
    rw [← Finset.sum_coe_sort (G.neighborFinset i) g,
      ← Equiv.sum_comp (Equiv.subtypeEquivRight fun w ↦ G.mem_neighborFinset i w).symm
        (fun w : G.neighborFinset i ↦ g w)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hadj : G.Adj i w.1 := w.2
    change (simpleGraphMetricGraph G ℓ hℓ).halfEdgeNormalDerivL
      ((incidHalfEdgeEquivNeighborLocal G ℓ hℓ i).symm ⟨w.1, hadj⟩) U = g w.1
    dsimp only [incidHalfEdgeEquivNeighborLocal, Equiv.coe_fn_symm_mk, g]
    rw [dite_eq_left_of_eq_true (eq_true hadj)]
    let e : { p : Sym2 V // p ∈ G.edgeSet } := ⟨s(i, w.1), G.mem_edgeSet.mpr hadj⟩
    split_ifs with hc
    · rw [halfEdgeNormalDerivL_outEdge, hder e 0 (left_mem_Icc.2 (hℓ e).le),
        deriv_edgeBoundarySin_zero, hc.1, hc.2]; ring
    · rw [halfEdgeNormalDerivL_inEdge, simpleGraphMetricGraph_edgeLen,
        hder e (ℓ e) (right_mem_Icc.2 (hℓ e).le), neg_deriv_edgeBoundarySin_right]
      rcases Sym2.eq_iff.mp (simpleGraphMetricGraph_endpoints G ℓ hℓ e) with h1 | h2
      · exact (hc h1).elim
      · rw [h2.1, h2.2]; ring
  rw [hnb, nepMatrix_mulVec_apply, ← Finset.sum_attach (G.neighborFinset i) g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hadj : G.Adj i w.1 := (G.mem_neighborFinset i w.1).mp w.2
  simp only [g, hadj, ↓reduceDIte]; ring

private theorem isNKEigenvalue_iff_exists_nepMatrix_mulVec_eq_zero_of_degree_pos
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v)
    (ℓ : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) (hℓ : ∀ e, 0 < ℓ e)
    {z : ℝ} (hz : 0 ≤ z)
    (hnonv : ∀ (k : ℕ) (e : { p : Sym2 V // p ∈ G.edgeSet }), z ≠ (k * Real.pi / ℓ e) ^ 2) :
    IsNKEigenvalue (simpleGraphMetricGraph G ℓ hℓ) z ↔
      ∃ Φ : V → ℝ, Φ ≠ 0 ∧ nepMatrix G ℓ z *ᵥ Φ = 0 := by
  by_cases hV : Nonempty V
  · have hadj_ex : ∀ v₀ : V, ∃ w : V, G.Adj v₀ w := fun v₀ ↦ by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp ((G.card_neighborFinset_eq_degree v₀).symm ▸ hdeg v₀)
      exact ⟨w, (G.mem_neighborFinset v₀ w).mp hw⟩
    have hsin : ∀ e : { p : Sym2 V // p ∈ G.edgeSet }, Real.sin (Real.sqrt z * ℓ e) ≠ 0 := by
      intro e h0; obtain ⟨k, hk⟩ := (sin_sqrt_mul_eq_zero_iff hz (hℓ e)).mp h0; exact hnonv k e hk
    have hz_pos : 0 < z := by
      obtain ⟨v₀⟩ := hV; obtain ⟨w, hadj⟩ := hadj_ex v₀
      refine lt_of_le_of_ne hz ?_; rintro rfl
      simpa using hsin ⟨s(v₀, w), G.mem_edgeSet.mpr hadj⟩
    have hsqrt_ne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz_pos).ne'
    constructor
    · rintro ⟨U, hU, hact⟩
      let u := OperatorDomain.toFormDomain U
      let Φ : V → ℝ := fun v ↦ FormDomain.vertexVal u v
      have hedge_ode (e : { p : Sym2 V // p ∈ G.edgeSet }) :
          (fun x ↦ -TauCeti.Wkp.secondDeriv (ℓ e) (U.1 e) x) =ᵐ[volume.restrict (Ioo 0 (ℓ e))]
            fun x ↦ z * TauCeti.Wkp.intervalVal (hℓ e) (U.1 e) x := by
        have ha1 := OperatorDomain.schrodingerAction_ae_eq 0 U e; rw [hact] at ha1
        have h0e : ((0 : (simpleGraphMetricGraph G ℓ hℓ).GraphL2) e : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioo 0 (ℓ e))] 0 :=
          Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (ℓ e)))
        have hsmul_def : (z • OperatorDomain.toL2 U) e = z • OperatorDomain.toL2 U e := rfl
        filter_upwards [ha1, h0e, Lp.coeFn_smul z (OperatorDomain.toL2 U e),
          FormDomain.toL2_ae_eq_edgeRep u e] with x hx1 h0 hsmul hx2
        have hsec : edgeH2SecondDeriv U.1 e x = TauCeti.Wkp.secondDeriv (ℓ e) (U.1 e) x := rfl
        have hval : edgeH2Val U.1 e x = TauCeti.Wkp.intervalVal (hℓ e) (U.1 e) x := rfl
        rw [h0, Pi.zero_apply, zero_mul, add_zero, hsec, hsmul_def, hsmul, Pi.smul_apply,
          smul_eq_mul, OperatorDomain.toL2_eq, hx2, ← OperatorDomain.edgeH2Val_eq_edgeRep,
          hval] at hx1
        exact hx1.symm
      have hrecon (e : { p : Sym2 V // p ∈ G.edgeSet }) :=
        eq_edgeBoundarySin_of_schrodinger_eq (hℓ e) hz (hsin e) (hedge_ode e)
      have h0e (e : { p : Sym2 V // p ∈ G.edgeSet }) :
          TauCeti.Wkp.intervalVal (hℓ e) (U.1 e) 0 =
            Φ ((simpleGraphMetricGraph G ℓ hℓ).src e) := by
        change edgeH2Val U.1 e 0 =
          FormDomain.vertexVal u ((simpleGraphMetricGraph G ℓ hℓ).src e)
        rw [OperatorDomain.edgeH2Val_eq_edgeRep, FormDomain.edgeRep_at_zero]
      have hLe (e : { p : Sym2 V // p ∈ G.edgeSet }) :
          TauCeti.Wkp.intervalVal (hℓ e) (U.1 e) (ℓ e) =
            Φ ((simpleGraphMetricGraph G ℓ hℓ).tgt e) := by
        change edgeH2Val U.1 e (ℓ e) =
          FormDomain.vertexVal u ((simpleGraphMetricGraph G ℓ hℓ).tgt e)
        rw [OperatorDomain.edgeH2Val_eq_edgeRep, ← simpleGraphMetricGraph_edgeLen G ℓ hℓ e,
          FormDomain.edgeRep_at_edgeLen]
      refine ⟨Φ, fun hΦ0 ↦ hU ?_, ?_⟩
      · apply OperatorDomain.injective_toFormDomain; apply FormDomain.injective_toL2
        rw [map_zero, map_zero]; ext e
        have h0e' : ((0 : (simpleGraphMetricGraph G ℓ hℓ).GraphL2) e : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioo 0 (ℓ e))] 0 :=
          Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (ℓ e)))
        filter_upwards [FormDomain.toL2_ae_eq_edgeRep u e, h0e',
          ae_restrict_mem measurableSet_Ioo] with x hx h0 hxIoo
        have hv := (hrecon e).1 x (Ioo_subset_Icc_self hxIoo)
        rw [h0e e, hLe e, hΦ0] at hv
        rw [hx, ← OperatorDomain.edgeH2Val_eq_edgeRep]
        change TauCeti.Wkp.intervalVal (hℓ e) (U.1 e) x = _
        rw [hv, Pi.zero_apply, Pi.zero_apply, edgeBoundarySin_def, zero_mul, zero_mul, add_zero,
          mul_zero, h0, Pi.zero_apply]
      · ext i; rw [Pi.zero_apply]
        let _ : Fintype ((simpleGraphMetricGraph G ℓ hℓ).IncidHalfEdge i) := Fintype.ofFinite _
        have hkirch := OperatorDomain.sum_halfEdgeNormalDerivL_eq U (Set.notMem_empty i)
        rw [Pi.zero_apply, zero_mul, sum_halfEdgeNormalDerivL_eq_local G ℓ hℓ z Φ U.1
          (fun e x hx ↦ by
            have hd := (hrecon e).2 x hx; rwa [h0e e, hLe e] at hd) i] at hkirch
        exact (mul_eq_zero.mp hkirch).resolve_left hsqrt_ne
    · rintro ⟨Φ, hΦ0, hH⟩
      choose y hy_val hy_der hy_eq using fun e : { p : Sym2 V // p ∈ G.edgeSet } ↦
        exists_edgeH2_of_edgeBoundarySin_local (hℓ e) hz
          (Φ ((simpleGraphMetricGraph G ℓ hℓ).src e))
          (Φ ((simpleGraphMetricGraph G ℓ hℓ).tgt e))
      let U0 : (simpleGraphMetricGraph G ℓ hℓ).GraphH2 := WithLp.toLp 2 y
      have hU0_val (e : { p : Sym2 V // p ∈ G.edgeSet }) (x : ℝ) (hx : x ∈ Icc 0 (ℓ e)) :
          edgeH2Val U0 e x = edgeBoundarySin (ℓ e) z
            (Φ ((simpleGraphMetricGraph G ℓ hℓ).src e))
            (Φ ((simpleGraphMetricGraph G ℓ hℓ).tgt e)) x :=
        hy_val e x hx
      have htrace (v : V) (h : (simpleGraphMetricGraph G ℓ hℓ).IncidHalfEdge v) :
          (simpleGraphMetricGraph G ℓ hℓ).halfEdgeTraceL h
            ((simpleGraphMetricGraph G ℓ hℓ).graphH2ToH1 U0) = Φ v := by
        cases h with
        | outEdge e he =>
          rw [halfEdgeTraceL_outEdge, graphH2ToH1_apply, edgeH1RepMap_def]
          have h1 : edgeH2Val U0 e 0 = Φ v := by
            rw [hU0_val e 0 (left_mem_Icc.2 (hℓ e).le), edgeBoundarySin_zero (hsin e), he]
          rw [edgeH2Val_def, TauCeti.Wkp.intervalVal_def,
            projIcc_of_mem ((simpleGraphMetricGraph G ℓ hℓ).edgeLen_nonneg e)
              (left_mem_Icc.2 ((simpleGraphMetricGraph G ℓ hℓ).edgeLen_nonneg e))] at h1
          exact h1
        | inEdge e he =>
          rw [halfEdgeTraceL_inEdge, graphH2ToH1_apply, edgeH1RepMap_def]
          have h1 : edgeH2Val U0 e (ℓ e) = Φ v := by
            rw [hU0_val e (ℓ e) (right_mem_Icc.2 (hℓ e).le), edgeBoundarySin_right (hsin e), he]
          rw [edgeH2Val_def, TauCeti.Wkp.intervalVal_def] at h1
          have h1' : ((TauCeti.W1p.intervalRepresentativeL (hℓ e))
              (TauCeti.Wkp.lowerOrder 1 (U0.ofLp e)))
              (projIcc 0 (ℓ e) (hℓ e).le (ℓ e)) = Φ v := h1
          rw [projIcc_of_mem (hℓ e).le (right_mem_Icc.2 (hℓ e).le)] at h1'
          exact h1'
        | ray r _ => exact r.elim
      have hform : (simpleGraphMetricGraph G ℓ hℓ).graphH2ToH1 U0 ∈
          (simpleGraphMetricGraph G ℓ hℓ).formDomainSubmodule ∅ :=
        mem_formDomainSubmodule_iff.mpr
          ⟨fun v h₁ h₂ ↦ (htrace v h₁).trans (htrace v h₂).symm, fun _ hv ↦ hv.elim⟩
      let U : (simpleGraphMetricGraph G ℓ hℓ).OperatorDomain ∅ 0 :=
        ⟨U0, OperatorDomain.mem_operatorDomainSubmodule_iff.mpr
          ⟨hform, fun i _ _ ↦ by
            rw [Pi.zero_apply, zero_mul,
              sum_halfEdgeNormalDerivL_eq_local G ℓ hℓ z Φ U0 (fun e x hx ↦ hy_der e x hx) i,
              hH, Pi.zero_apply, mul_zero]⟩⟩
      refine ⟨U, fun hU0_zero ↦ hΦ0 ?_, ?_⟩
      · ext v₀; rw [Pi.zero_apply]; obtain ⟨w, hadj⟩ := hadj_ex v₀
        let e₀ : { p : Sym2 V // p ∈ G.edgeSet } := ⟨s(v₀, w), G.mem_edgeSet.mpr hadj⟩
        have hU0_eq : U0 = 0 := congrArg Subtype.val hU0_zero
        have h0val (x : ℝ) : edgeH2Val U0 e₀ x = 0 := by
          have h0 : U0 e₀ = 0 := by rw [hU0_eq]; rfl
          rw [edgeH2Val_def, h0]
          refine (TauCeti.Wkp.intervalVal_def _ 0 x).trans ?_
          have hlo : TauCeti.Wkp.lowerOrder 1
              (0 : (simpleGraphMetricGraph G ℓ hℓ).EdgeH2 e₀) = 0 := by
            rw [← TauCeti.Wkp.lowerOrderL_apply 1 0]; exact map_zero _
          rw [hlo]
          change TauCeti.W1p.intervalRepresentativeL _
            (0 : (simpleGraphMetricGraph G ℓ hℓ).EdgeH1 e₀) _ = 0
          rw [map_zero, ContinuousMap.zero_apply]
        rcases Sym2.eq_iff.mp (simpleGraphMetricGraph_endpoints G ℓ hℓ e₀) with h1 | h2
        · have hv := hU0_val e₀ 0 (left_mem_Icc.2 (hℓ e₀).le)
          rw [h0val 0, edgeBoundarySin_zero (hsin e₀), h1.1] at hv; exact hv.symm
        · have hv := hU0_val e₀ (ℓ e₀) (right_mem_Icc.2 (hℓ e₀).le)
          rw [h0val (ℓ e₀), edgeBoundarySin_right (hsin e₀), h2.2] at hv; exact hv.symm
      · ext e
        have h0e' : ((0 : (simpleGraphMetricGraph G ℓ hℓ).GraphL2) e : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioo 0 (ℓ e))] 0 :=
          Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (ℓ e)))
        have hsmul_def : (z • OperatorDomain.toL2 U) e = z • OperatorDomain.toL2 U e := rfl
        filter_upwards [OperatorDomain.schrodingerAction_ae_eq 0 U e, hy_eq e, h0e',
          Lp.coeFn_smul z (OperatorDomain.toL2 U e),
          FormDomain.toL2_ae_eq_edgeRep (OperatorDomain.toFormDomain U) e]
          with x hx1 hx2 h0 hsmul hx3
        have hsec : edgeH2SecondDeriv U.1 e x = TauCeti.Wkp.secondDeriv (ℓ e) (y e) x := rfl
        have hval : edgeH2Val U.1 e x = TauCeti.Wkp.intervalVal (hℓ e) (y e) x := rfl
        rw [hx1, h0, Pi.zero_apply, zero_mul, add_zero, hsec, hx2, hsmul_def, hsmul, Pi.smul_apply,
          smul_eq_mul, OperatorDomain.toL2_eq, hx3, ← OperatorDomain.edgeH2Val_eq_edgeRep, hval]
  · rw [not_nonempty_iff] at hV
    exact ⟨fun ⟨U, hU, _⟩ ↦ absurd (Subsingleton.elim U 0) hU,
      fun ⟨Φ, hΦ, _⟩ ↦ absurd (Subsingleton.elim Φ 0) hΦ⟩

/-- **Theorem 3 (`\label{th:equilateral_spectrum}`, `main.tex` lines 347–353)**: on an equilateral
simple metric graph with positive vertex degrees and constant edge length `ℓ > 0`, a real number
`lam ≥ 0` outside the Dirichlet edge spectrum `lam ≠ (k * π / ℓ)²` (`k ∈ ℕ`) is a
Neumann–Kirchhoff eigenvalue if and only if `1 - cos(√lam * ℓ)` is an eigenvalue of the harmonic
graph Laplacian `harmLapMatrix G`. -/
theorem equilateral_isNKEigenvalue_iff_harmLapEigenvalue
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) {ℓ : ℝ} (hℓ : 0 < ℓ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hnonv : ∀ k : ℕ, lam ≠ (k * Real.pi / ℓ) ^ 2) :
    IsNKEigenvalue (simpleGraphMetricGraph G (fun _ ↦ ℓ) (fun _ ↦ hℓ)) lam ↔
      ∃ i : Fin (Fintype.card V), harmLapEigenvalue G i = 1 - Real.cos (Real.sqrt lam * ℓ) := by
  have hsin : Real.sin (Real.sqrt lam * ℓ) ≠ 0 := by
    intro h0; obtain ⟨k, hk⟩ := (sin_sqrt_mul_eq_zero_iff hlam hℓ).mp h0; exact hnonv k hk
  refine (isNKEigenvalue_iff_exists_nepMatrix_mulVec_eq_zero_of_degree_pos G hdeg (fun _ ↦ ℓ)
    (fun _ ↦ hℓ) hlam (fun k _ ↦ hnonv k)).trans ?_
  refine (exists_congr fun x ↦ and_congr_right fun _ ↦
    equilateral_nepMatrix_mulVec_eq_zero_iff G hdeg hsin x).trans ?_
  exact exists_harmLapMatrix_eigenvector_iff_exists_harmLapEigenvalue G hdeg
    (1 - Real.cos (Real.sqrt lam * ℓ))

end EquilateralSpectrum

/-! ### 2. Vertex Eigenvalue Branch Rule and $K_4$ Ground-Branch Witness -/

section VertexEigenvalueRule

/-- Vertex eigenvalue branch formula `\eqref{eq:vertex_eigenvalue_rule}` (`main.tex` lines
358–364), indexed by `k : ℕ` (`k = 0, 1, 2, ...`). -/
@[expose] noncomputable def vertexEigenvalueBranch (ℓ mu : ℝ) (k : ℕ) : ℝ :=
  if Even k then ((Real.arccos (1 - mu) + (k : ℝ) * Real.pi) / ℓ) ^ 2
  else ((Real.arccos (1 - mu) - ((k + 1 : ℕ) : ℝ) * Real.pi) / ℓ) ^ 2

/-- Definitional expansion of `vertexEigenvalueBranch`. -/
theorem vertexEigenvalueBranch_def (ℓ mu : ℝ) (k : ℕ) :
    vertexEigenvalueBranch ℓ mu k =
      if Even k then ((Real.arccos (1 - mu) + (k : ℝ) * Real.pi) / ℓ) ^ 2
      else ((Real.arccos (1 - mu) - ((k + 1 : ℕ) : ℝ) * Real.pi) / ℓ) ^ 2 := rfl

/-- Every branch `k : ℕ` of `vertexEigenvalueBranch ℓ mu k` solves
`1 - cos(√λ * ℓ) = mu` whenever `0 < ℓ` and `mu ∈ [0, 2]`. -/
theorem one_sub_cos_sqrt_vertexEigenvalueBranch {ℓ mu : ℝ} (hℓ : 0 < ℓ)
    (hmu : mu ∈ Set.Icc (0 : ℝ) 2) (k : ℕ) :
    1 - Real.cos (Real.sqrt (vertexEigenvalueBranch ℓ mu k) * ℓ) = mu := by
  set θ := Real.arccos (1 - mu)
  have hcos : Real.cos θ = 1 - mu :=
    Real.cos_arccos (by linarith [hmu.1, hmu.2]) (by linarith [hmu.1, hmu.2])
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi _
  rw [vertexEigenvalueBranch_def]; split_ifs with hk
  · obtain ⟨m, rfl⟩ := hk
    rw [Real.sqrt_sq (by positivity), div_mul_cancel₀ _ hℓ.ne',
      show θ + ((m + m : ℕ) : ℝ) * Real.pi = θ + (m : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, hcos]; ring
  · obtain ⟨m, hodd⟩ := Nat.not_even_iff_odd.mp hk
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    rw [show ((θ - ((k + 1 : ℕ) : ℝ) * Real.pi) / ℓ) ^ 2 =
        ((((k + 1 : ℕ) : ℝ) * Real.pi - θ) / ℓ) ^ 2 by ring,
      Real.sqrt_sq (div_nonneg (by nlinarith [Real.pi_pos]) hℓ.le), div_mul_cancel₀ _ hℓ.ne',
      show ((k + 1 : ℕ) : ℝ) * Real.pi - θ = (-θ) + (m + 1 : ℕ) * (2 * Real.pi) by
        rw [hodd]; push_cast; ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_neg, hcos]; ring

/-- Every `lam ≥ 0` is recovered by `vertexEigenvalueBranch ℓ (1 - cos(√lam * ℓ)) k` at
`k = ⌊√lam * ℓ / π⌋`. -/
theorem exists_nat_vertexEigenvalueBranch_eq {ℓ lam : ℝ} (hℓ : 0 < ℓ) (hlam : 0 ≤ lam) :
    ∃ k : ℕ, lam = vertexEigenvalueBranch ℓ (1 - Real.cos (Real.sqrt lam * ℓ)) k := by
  set x := Real.sqrt lam * ℓ
  set k := Nat.floor (x / Real.pi)
  refine ⟨k, ?_⟩
  have hk_le : (k : ℝ) * Real.pi ≤ x :=
    (le_div_iff₀ Real.pi_pos).mp (Nat.floor_le (div_nonneg (by positivity) Real.pi_pos.le))
  have hlt_k1 : x < ((k + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast; exact (div_lt_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one _)
  rw [vertexEigenvalueBranch_def, show 1 - (1 - Real.cos x) = Real.cos x by ring]
  split_ifs with hk
  · obtain ⟨m, hm⟩ := hk
    have hper : Real.cos x = Real.cos (x - (k : ℝ) * Real.pi) := by
      (conv_lhs => rw [show x = (x - (k : ℝ) * Real.pi) + (m : ℕ) * (2 * Real.pi) by
        rw [hm]; push_cast; ring])
      rw [Real.cos_add_nat_mul_two_pi]
    have harc : Real.arccos (Real.cos x) = x - (k : ℝ) * Real.pi := by
      rw [hper]; refine Real.arccos_cos (sub_nonneg.mpr hk_le) ?_
      have h1 : x < (k : ℝ) * Real.pi + Real.pi := by simpa [add_mul] using hlt_k1
      linarith
    rw [harc, sub_add_cancel, mul_div_cancel_right₀ _ hℓ.ne', Real.sq_sqrt hlam]
  · obtain ⟨m, hodd⟩ := Nat.not_even_iff_odd.mp hk
    have hper : Real.cos x = Real.cos (((k + 1 : ℕ) : ℝ) * Real.pi - x) := by
      rw [show ((k + 1 : ℕ) : ℝ) * Real.pi - x = (-x) + (m + 1 : ℕ) * (2 * Real.pi) by
        rw [hodd]; push_cast; ring, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
    have harc : Real.arccos (Real.cos x) = ((k + 1 : ℕ) : ℝ) * Real.pi - x := by
      rw [hper]; refine Real.arccos_cos (sub_nonneg.mpr hlt_k1.le) ?_
      have h1 : ((k + 1 : ℕ) : ℝ) * Real.pi = (k : ℝ) * Real.pi + Real.pi := by push_cast; ring
      linarith
    rw [harc, sub_sub_cancel_left, show (-x / ℓ) ^ 2 = (x / ℓ) ^ 2 by ring,
      mul_div_cancel_right₀ _ hℓ.ne', Real.sq_sqrt hlam]

/-- **$K_4$ counterexample to $k \ge 1$ in `\eqref{eq:vertex_eigenvalue_rule}`**: on the equilateral
complete graph $K_4$ with $\ell = 1$, $\lambda_0 = \arccos(-1/3)^2$ is a non-Dirichlet
Neumann–Kirchhoff eigenvalue (with $\mu = 4/3$) that equals `vertexEigenvalueBranch 1 (4 / 3) 0`
and does not equal `vertexEigenvalueBranch 1 (4 / 3) k` for any $k \ge 1$. -/
theorem exists_k4_eigenvalue_not_pos_branch :
    let lam₀ := (Real.arccos (-1 / 3)) ^ 2
    IsNKEigenvalue (simpleGraphMetricGraph (⊤ : SimpleGraph (Fin 4)) (fun _ ↦ 1)
        (fun _ ↦ zero_lt_one)) lam₀ ∧
      (∀ k : ℕ, lam₀ ≠ (k * Real.pi / 1) ^ 2) ∧
      lam₀ = vertexEigenvalueBranch 1 (4 / 3) 0 ∧
      (∀ k : ℕ, 1 ≤ k → lam₀ ≠ vertexEigenvalueBranch 1 (4 / 3) k) := by
  intro lam₀
  set θ₀ := Real.arccos (-1 / 3)
  have hθ₀_pos : 0 < θ₀ := Real.arccos_pos.mpr (by norm_num)
  have hθ₀_lt_pi : θ₀ < Real.pi := Real.arccos_lt_pi.mpr (by norm_num)
  have hcos : Real.cos θ₀ = -1 / 3 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsqrt : Real.sqrt lam₀ = θ₀ := Real.sqrt_sq hθ₀_pos.le
  have hnonv : ∀ k : ℕ, lam₀ ≠ (k * Real.pi / 1) ^ 2 := fun k hk ↦ by
    have hsq := congrArg Real.sqrt hk
    rw [hsqrt, Real.sqrt_sq (by positivity), div_one] at hsq
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp at hsq; linarith
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hkpos; nlinarith [Real.pi_pos]
  have hdeg : ∀ v : Fin 4, 0 < (⊤ : SimpleGraph (Fin 4)).degree v := fun v ↦ by
    rw [IsRegularOfDegree.top.degree_eq v]; decide
  have hnk : IsNKEigenvalue (simpleGraphMetricGraph (⊤ : SimpleGraph (Fin 4)) (fun _ ↦ 1)
      (fun _ ↦ zero_lt_one)) lam₀ := by
    rw [equilateral_isNKEigenvalue_iff_harmLapEigenvalue (⊤ : SimpleGraph (Fin 4)) hdeg
      zero_lt_one (sq_nonneg _) hnonv, hsqrt, mul_one, hcos]
    convert top_fin_four_connected_not_isBipartite_and_spectrum.2.2.1 using 3; norm_num
  have hk0 : lam₀ = vertexEigenvalueBranch 1 (4 / 3) 0 := by
    rw [vertexEigenvalueBranch_def, ite_eq_left Even.zero]
    norm_num [lam₀, θ₀]
  refine ⟨hnk, hnonv, hk0, fun k hk1 hbranch ↦ ?_⟩
  rw [vertexEigenvalueBranch_def, show (1 : ℝ) - 4 / 3 = -1 / 3 by norm_num] at hbranch
  split_ifs at hbranch with hev
  · have hsq := congrArg Real.sqrt hbranch
    rw [hsqrt, Real.sqrt_sq (by positivity), div_one] at hsq
    change θ₀ = θ₀ + (k : ℝ) * Real.pi at hsq
    have hk_cast : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1; nlinarith [Real.pi_pos]
  · rw [show ((θ₀ - ((k + 1 : ℕ) : ℝ) * Real.pi) / 1) ^ 2 =
      ((((k + 1 : ℕ) : ℝ) * Real.pi - θ₀) / 1) ^ 2 by ring] at hbranch
    have hk2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hk1
    have hsq := congrArg Real.sqrt hbranch
    rw [hsqrt, Real.sqrt_sq (by nlinarith [Real.pi_pos]), div_one] at hsq
    change θ₀ = ((k + 1 : ℕ) : ℝ) * Real.pi - θ₀ at hsq
    nlinarith [Real.pi_pos]

end VertexEigenvalueRule

/-! ### 3. Exact Equilateral GCD Representations and Irrationality Obstruction -/

section EquilateralRepresentations

/-- **Exact equilateral GCD representation for integer edge lengths** (`main.tex` lines 395–396):
if every edge `e` has positive integer length `lenNat e : ℕ+`, then subdividing each edge `e`
into `N e = lenNat e / gcd(lenNat)` equal sub-edges yields an equilateral metric graph of edge
length `g = gcd(lenNat)` with identical Neumann–Kirchhoff and variational eigenvalues. -/
theorem equilateralNatRepresentation {V BEdge : Type*} [Finite V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (lenNat : BEdge → ℕ+)
    (hlen : ∀ e : BEdge, G.edgeLen e = (lenNat e : ℝ)) :
    ∃ (g : ℕ) (_ : 0 < g) (N : BEdge → ℕ+),
      g = Finset.univ.gcd (fun e : BEdge ↦ (lenNat e : ℕ)) ∧
      (∀ e : BEdge, (N e : ℕ) = (lenNat e : ℕ) / g) ∧
      IsEquilateral (subdivideEdges G N) (g : ℝ) ∧
      (∀ lam : ℝ, IsNKEigenvalue (subdivideEdges G N) lam ↔ IsNKEigenvalue G lam) ∧
      (∀ k : ℕ, (subdivideEdges G N).schrodingerEigval ∅ 0 0 k = G.schrodingerEigval ∅ 0 0 k) := by
  let g : ℕ := Finset.univ.gcd fun e : BEdge ↦ (lenNat e : ℕ)
  let e₀ : BEdge := Classical.arbitrary BEdge
  have hg : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦
    (lenNat e₀).pos.ne' ((Finset.gcd_eq_zero_iff.mp hg0) e₀ (Finset.mem_univ e₀))
  have hdvd : ∀ e : BEdge, g ∣ (lenNat e : ℕ) := fun e ↦ Finset.gcd_dvd (Finset.mem_univ e)
  let N : BEdge → ℕ+ := fun e ↦
    ⟨(lenNat e : ℕ) / g, Nat.div_pos (Nat.le_of_dvd (lenNat e).pos (hdvd e)) hg⟩
  refine ⟨g, hg, N, rfl, fun _ ↦ rfl, fun p ↦ ?_,
    isNKEigenvalue_subdivideEdges_iff G N, schrodingerEigval_subdivideEdges_eq G N⟩
  rw [subdivideEdges_edgeLen, hlen p.1]
  have hmul : (g : ℝ) * (N p.1 : ℝ) = (lenNat p.1 : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' (hdvd p.1)
  exact (div_eq_iff (Nat.cast_ne_zero.mpr (N p.1).pos.ne')).mpr hmul.symm

/-- Figure 1(a) 4-vertex star metric graph with edge lengths `(2, 4, 6)` (`main.tex` lines
408–437). -/
@[expose] noncomputable def fig1aStarGraph : MetricGraph (Fin 4) (Fin 3) Empty :=
  ofEdgeLen (fun _ ↦ 0) (fun | 0 => 1 | 1 => 2 | 2 => 3)
    (fun | 0 => 2 | 1 => 4 | 2 => 6)
    (fun | 0 => by norm_num | 1 => by norm_num | 2 => by norm_num) Empty.elim

/-- Concrete instantiation of `equilateralNatRepresentation` on Figure 1(a) (`(2, 4, 6) ↦ h = 2`
with subdivision counts `(1, 2, 3)`). -/
theorem fig1a_equilateralNatRepresentation :
    ∃ (N : Fin 3 → ℕ+),
      (N 0 : ℕ) = 1 ∧ (N 1 : ℕ) = 2 ∧ (N 2 : ℕ) = 3 ∧
      IsEquilateral (subdivideEdges fig1aStarGraph N) 2 ∧
      (∀ lam : ℝ,
        IsNKEigenvalue (subdivideEdges fig1aStarGraph N) lam ↔ IsNKEigenvalue fig1aStarGraph lam) ∧
      (∀ k : ℕ,
        (subdivideEdges fig1aStarGraph N).schrodingerEigval ∅ 0 0 k =
          fig1aStarGraph.schrodingerEigval ∅ 0 0 k) := by
  let lenNat : Fin 3 → ℕ+ := fun | 0 => ⟨2, by decide⟩ | 1 => ⟨4, by decide⟩ | 2 => ⟨6, by decide⟩
  obtain ⟨g, _, N, hg_eq, hN_eq, heq, hnk, heig⟩ :=
    equilateralNatRepresentation fig1aStarGraph lenNat
      (fun e ↦ by fin_cases e <;> simp [fig1aStarGraph, lenNat])
  have hg2 : g = 2 := by rw [hg_eq]; decide
  refine ⟨N, ?_, ?_, ?_, ?_, hnk, heig⟩
  · rw [hN_eq 0, hg2]; decide
  · rw [hN_eq 1, hg2]; decide
  · rw [hN_eq 2, hg2]; decide
  · simpa [hg2] using heq

/-- **Exact equilateral representation for positive rational edge lengths** (`main.tex` line 397):
every compact rayless metric graph with positive rational edge lengths admits a uniform
subdivision `subdivideEdges G N` that is equilateral with edge length `h > 0` and has the same
spectrum. -/
theorem equilateralRatRepresentation {V BEdge : Type*} [Finite V] [Fintype BEdge] [Nonempty BEdge]
    (G : MetricGraph V BEdge Empty) (lenRat : BEdge → ℚ)
    (hlenPos : ∀ e : BEdge, 0 < lenRat e)
    (hlen : ∀ e : BEdge, G.edgeLen e = (lenRat e : ℝ)) :
    ∃ (h : ℝ) (_ : 0 < h) (N : BEdge → ℕ+),
      IsEquilateral (subdivideEdges G N) h ∧
      (∀ lam : ℝ, IsNKEigenvalue (subdivideEdges G N) lam ↔ IsNKEigenvalue G lam) ∧
      (∀ k : ℕ, (subdivideEdges G N).schrodingerEigval ∅ 0 0 k = G.schrodingerEigval ∅ 0 0 k) := by
  let D : ℕ := ∏ e : BEdge, (lenRat e).den
  have hD_pos : 0 < D := Finset.prod_pos fun e _ ↦ (lenRat e).den_pos
  have hdvd : ∀ e : BEdge, (lenRat e).den ∣ D := fun e ↦
    Finset.dvd_prod_of_mem _ (Finset.mem_univ e)
  let lenNat : BEdge → ℕ+ := fun e ↦
    ⟨(lenRat e).num.toNat * (D / (lenRat e).den),
      Nat.mul_pos (Int.pos_iff_toNat_pos.mp (Rat.num_pos.mpr (hlenPos e)))
        (Nat.div_pos (Nat.le_of_dvd hD_pos (hdvd e)) (lenRat e).den_pos)⟩
  let G_scaled : MetricGraph V BEdge Empty :=
    { src := G.src, tgt := G.tgt, rayOrigin := G.rayOrigin
      edgeLenPos := fun e ↦
        ⟨(D : ℝ) * G.edgeLen e, mul_pos (Nat.cast_pos.mpr hD_pos) (G.edgeLen_pos e)⟩ }
  have hscaled : ∀ e : BEdge, G_scaled.edgeLen e = (lenNat e : ℝ) := by
    intro e; change (D : ℝ) * G.edgeLen e = (lenNat e : ℝ); rw [hlen e]
    have hnum_cast : (((lenRat e).num.toNat : ℕ) : ℝ) = ((lenRat e).num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr (hlenPos e)).le
    have hD_cast : ((D / (lenRat e).den : ℕ) : ℝ) * ((lenRat e).den : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (hdvd e)
    have hrat_cast : ((lenRat e : ℚ) : ℝ) = ((lenRat e).num : ℝ) / ((lenRat e).den : ℝ) := by
      conv_lhs => rw [← Rat.num_div_den (lenRat e)]
      push_cast; rfl
    have hden_ne : ((lenRat e).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lenRat e).den_pos.ne'
    dsimp only [lenNat, PNat.mk_coe]; rw [Nat.cast_mul, hnum_cast, hrat_cast, ← hD_cast]
    field_simp [hden_ne]
  obtain ⟨g, hg, N, hg_eq, hN_eq, _, _, _⟩ := equilateralNatRepresentation G_scaled lenNat hscaled
  refine ⟨(g : ℝ) / (D : ℝ), div_pos (Nat.cast_pos.mpr hg) (Nat.cast_pos.mpr hD_pos), N,
    fun p ↦ ?_, isNKEigenvalue_subdivideEdges_iff G N, schrodingerEigval_subdivideEdges_eq G N⟩
  rw [subdivideEdges_edgeLen]
  have hdvd_g : g ∣ (lenNat p.1 : ℕ) := hg_eq ▸ Finset.gcd_dvd (Finset.mem_univ p.1)
  have hmul_nat : g * (N p.1 : ℕ) = (lenNat p.1 : ℕ) := by
    rw [hN_eq p.1]; exact Nat.mul_div_cancel' hdvd_g
  have hmul_real : (g : ℝ) * (N p.1 : ℝ) = (D : ℝ) * G.edgeLen p.1 :=
    (by exact_mod_cast hmul_nat : (g : ℝ) * (N p.1 : ℝ) = (lenNat p.1 : ℝ)).trans
      (hscaled p.1).symm
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (N p.1).pos.ne')
    (Nat.cast_ne_zero.mpr hD_pos.ne'), mul_comm (G.edgeLen p.1), hmul_real]

/-- **Irrationality obstruction to exact equilateral subdivision** (`main.tex` line 398): if the
ratio of two edge lengths `G.edgeLen e₁ / G.edgeLen e₂` is irrational, no uniform subdivision
`subdivideEdges G N` can be equilateral. -/
theorem not_exists_equilateral_subdivision_of_irrational_ratio {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) {e₁ e₂ : BEdge}
    (hirr : Irrational (G.edgeLen e₁ / G.edgeLen e₂)) (N : BEdge → ℕ+) (h : ℝ) :
    ¬ IsEquilateral (subdivideEdges G N) h := by
  intro heq
  have he1 : G.edgeLen e₁ = h * (N e₁ : ℝ) :=
    (div_eq_iff (Nat.cast_ne_zero.mpr (N e₁).pos.ne')).mp (heq ⟨e₁, ⟨0, (N e₁).pos⟩⟩)
  have he2 : G.edgeLen e₂ = h * (N e₂ : ℝ) :=
    (div_eq_iff (Nat.cast_ne_zero.mpr (N e₂).pos.ne')).mp (heq ⟨e₂, ⟨0, (N e₂).pos⟩⟩)
  have hh_ne : h ≠ 0 := fun hh0 ↦ (G.edgeLen_pos e₂).ne' (by rw [he2, hh0, zero_mul])
  refine hirr.ne_rat (((N e₁ : ℕ) : ℚ) / ((N e₂ : ℕ) : ℚ)) ?_
  rw [he1, he2, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  exact mul_div_mul_left _ _ hh_ne

end EquilateralRepresentations

/-! ### 4. Equilateral Approximations, $\ell_2$ Distance, and Algorithm 1 -/

section EquilateralApproximations

/-- Replace the edge-length assignment of a compact rayless metric graph `G` while keeping the
exact same underlying combinatorial graph (`src`, `tgt`, `rayOrigin`). -/
@[expose] noncomputable def withEdgeLen {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (ℓ' : BEdge → ℝ) (hℓ' : ∀ e, 0 < ℓ' e) : MetricGraph V BEdge Empty where
  src := G.src; tgt := G.tgt; edgeLenPos e := ⟨ℓ' e, hℓ' e⟩; rayOrigin := G.rayOrigin

/-- Definitional expansion of `withEdgeLen`. -/
theorem withEdgeLen_def {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (ℓ' : BEdge → ℝ) (hℓ' : ∀ e, 0 < ℓ' e) :
    withEdgeLen G ℓ' hℓ' =
      { src := G.src, tgt := G.tgt, edgeLenPos := fun e ↦ ⟨ℓ' e, hℓ' e⟩,
        rayOrigin := G.rayOrigin } := rfl

@[simp, grind =]
theorem withEdgeLen_edgeLen {V BEdge : Type*} (G : MetricGraph V BEdge Empty)
    (ℓ' : BEdge → ℝ) (hℓ' : ∀ e, 0 < ℓ' e) (e : BEdge) :
    (withEdgeLen G ℓ' hℓ').edgeLen e = ℓ' e := rfl

/-- Euclidean ($\ell_2$) edge-length distance $\mathrm{dist}(\Gamma, \widetilde{\Gamma}_h)
:= \|\boldsymbol{\ell} - \tilde{\boldsymbol{\ell}}_h\|_2$ from Definition 3 (`main.tex` lines
484–490). -/
@[expose] noncomputable def equilateralApproxDist {V BEdge : Type*} [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (ℓApprox : BEdge → ℝ) : ℝ :=
  Real.sqrt (∑ e : BEdge, (G.edgeLen e - ℓApprox e) ^ 2)

/-- Definitional expansion of `equilateralApproxDist`. -/
theorem equilateralApproxDist_def {V BEdge : Type*} [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (ℓApprox : BEdge → ℝ) :
    equilateralApproxDist G ℓApprox = Real.sqrt (∑ e : BEdge, (G.edgeLen e - ℓApprox e) ^ 2) := rfl

/-- `equilateralApproxDist` is always nonnegative. -/
theorem equilateralApproxDist_nonneg {V BEdge : Type*} [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (ℓApprox : BEdge → ℝ) :
    0 ≤ equilateralApproxDist G ℓApprox := Real.sqrt_nonneg _

/-- Predicate for an equilateral floor approximation (`main.tex` Definition 4, line 502): every
approximated edge length satisfies $\tilde{\ell}_{h, e} \le \ell_e$. -/
def IsEquilateralFloorApprox {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (ℓApprox : BEdge → ℝ) : Prop :=
  ∀ e : BEdge, ℓApprox e ≤ G.edgeLen e

/-- Definitional expansion of `IsEquilateralFloorApprox`. -/
theorem isEquilateralFloorApprox_def {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (ℓApprox : BEdge → ℝ) :
    IsEquilateralFloorApprox G ℓApprox ↔ ∀ e : BEdge, ℓApprox e ≤ G.edgeLen e := Iff.rfl

/-- Predicate for an equilateral ceil approximation (`main.tex` Definition 4, line 503): every
approximated edge length satisfies $\ell_e \le \tilde{\ell}_{h, e}$. -/
def IsEquilateralCeilApprox {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (ℓApprox : BEdge → ℝ) : Prop :=
  ∀ e : BEdge, G.edgeLen e ≤ ℓApprox e

/-- Definitional expansion of `IsEquilateralCeilApprox`. -/
theorem isEquilateralCeilApprox_def {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (ℓApprox : BEdge → ℝ) :
    IsEquilateralCeilApprox G ℓApprox ↔ ∀ e : BEdge, G.edgeLen e ≤ ℓApprox e := Iff.rfl

/-- Algorithm 1 floor subdivision count $N_e = \lfloor \ell_e / h \rfloor$ (`main.tex` line
532). -/
@[expose] noncomputable def floorSubdivCount {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (h : ℝ) (e : BEdge) : ℕ :=
  Nat.floor (G.edgeLen e / h)

/-- Algorithm 1 ceil subdivision count $N_e = \lceil \ell_e / h \rceil$ (`main.tex` line 523). -/
@[expose] noncomputable def ceilSubdivCount {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (h : ℝ) (e : BEdge) : ℕ :=
  Nat.ceil (G.edgeLen e / h)

/-- Algorithm 1 floor approximated edge length $(\tilde{\ell}_h)_e = h \cdot
\lfloor \ell_e / h \rfloor$ (`main.tex` line 533). -/
@[expose] noncomputable def floorApproxLen {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (h : ℝ) (e : BEdge) : ℝ :=
  h * (floorSubdivCount G h e : ℝ)

/-- Algorithm 1 ceil approximated edge length $(\tilde{\ell}_h)_e = h \cdot
\lceil \ell_e / h \rceil$ (`main.tex` line 523). -/
@[expose] noncomputable def ceilApproxLen {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (h : ℝ) (e : BEdge) : ℝ :=
  h * (ceilSubdivCount G h e : ℝ)

/-- Positive-integer floor subdivision count `N_e = ⌊ℓ_e / h⌋ : ℕ+` when `h ≤ ℓ_e`. -/
@[expose] noncomputable def floorSubdivPNat {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (h : ℝ) (hh : 0 < h) (hle : ∀ e : BEdge, h ≤ G.edgeLen e)
    (e : BEdge) : ℕ+ :=
  ⟨floorSubdivCount G h e,
    show 0 < floorSubdivCount G h e from Nat.floor_pos.mpr ((one_le_div hh).mpr (hle e))⟩

/-- Positive-integer ceil subdivision count `N_e = ⌈ℓ_e / h⌉ : ℕ+` for `h > 0`. -/
@[expose] noncomputable def ceilSubdivPNat {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (h : ℝ) (hh : 0 < h) (e : BEdge) : ℕ+ :=
  ⟨ceilSubdivCount G h e,
    show 0 < ceilSubdivCount G h e from Nat.ceil_pos.mpr (div_pos (G.edgeLen_pos e) hh)⟩

/-- Equilateral floor approximation graph $\widetilde{\Gamma}_{\mathrm{fl}, h}$ from Algorithm
1 (`main.tex` line 535), constructed when $0 < h \le \ell_e$ for every edge $e$. -/
@[expose] noncomputable def floorApproxGraph {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (h : ℝ) (hh : 0 < h) (hle : ∀ e : BEdge, h ≤ G.edgeLen e) :
    MetricGraph (V ⊕ Σ e : BEdge, Fin ((floorSubdivPNat G h hh hle e : ℕ) - 1))
      (Σ e : BEdge, Fin (floorSubdivPNat G h hh hle e : ℕ)) Empty :=
  subdivideEdges
    (withEdgeLen G (floorApproxLen G h) fun e ↦
      show 0 < floorApproxLen G h e from
        mul_pos hh (Nat.cast_pos.mpr (floorSubdivPNat G h hh hle e).pos))
    (floorSubdivPNat G h hh hle)

/-- Equilateral ceil approximation graph $\widetilde{\Gamma}_{\mathrm{ce}, h}$ from Algorithm 1
(`main.tex` line 523), constructed for any $h > 0$. -/
@[expose] noncomputable def ceilApproxGraph {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (h : ℝ) (hh : 0 < h) :
    MetricGraph (V ⊕ Σ e : BEdge, Fin ((ceilSubdivPNat G h hh e : ℕ) - 1))
      (Σ e : BEdge, Fin (ceilSubdivPNat G h hh e : ℕ)) Empty :=
  subdivideEdges
    (withEdgeLen G (ceilApproxLen G h) fun e ↦
      show 0 < ceilApproxLen G h e from
        mul_pos hh (Nat.cast_pos.mpr (ceilSubdivPNat G h hh e).pos))
    (ceilSubdivPNat G h hh)

/-- `floorApproxGraph G h hh hle` is equilateral with edge length `h`. -/
theorem isEquilateral_floorApproxGraph {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (h : ℝ) (hh : 0 < h) (hle : ∀ e : BEdge, h ≤ G.edgeLen e) :
    IsEquilateral (floorApproxGraph G h hh hle) h := by
  intro p
  rw [floorApproxGraph, subdivideEdges_edgeLen, withEdgeLen_edgeLen]
  dsimp only [floorApproxLen, floorSubdivPNat]
  exact mul_div_cancel_right₀ h
    (Nat.cast_pos.mpr (Nat.floor_pos.mpr ((one_le_div hh).mpr (hle p.1)))).ne'

/-- `ceilApproxGraph G h hh` is equilateral with edge length `h`. -/
theorem isEquilateral_ceilApproxGraph {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) (h : ℝ) (hh : 0 < h) :
    IsEquilateral (ceilApproxGraph G h hh) h := by
  intro p
  rw [ceilApproxGraph, subdivideEdges_edgeLen, withEdgeLen_edgeLen]
  dsimp only [ceilApproxLen, ceilSubdivPNat]
  exact mul_div_cancel_right₀ h
    (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (div_pos (G.edgeLen_pos p.1) hh))).ne'

/-- `floorApproxLen G h` satisfies `IsEquilateralFloorApprox` for every `h > 0`. -/
theorem isEquilateralFloorApprox_floorApproxLen {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) {h : ℝ} (hh : 0 < h) :
    IsEquilateralFloorApprox G (floorApproxLen G h) := fun e ↦ by
  dsimp only [floorApproxLen, floorSubdivCount]
  rw [mul_comm]
  exact (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (G.edgeLen_pos e).le hh.le))

/-- `ceilApproxLen G h` satisfies `IsEquilateralCeilApprox` for every `h > 0`. -/
theorem isEquilateralCeilApprox_ceilApproxLen {V BEdge : Type*}
    (G : MetricGraph V BEdge Empty) {h : ℝ} (hh : 0 < h) :
    IsEquilateralCeilApprox G (ceilApproxLen G h) := fun e ↦ by
  dsimp only [ceilApproxLen, ceilSubdivCount]
  exact (div_le_iff₀' hh).mp (Nat.le_ceil (G.edgeLen e / h))

/-- Euclidean distance bound `equilateralApproxDist G (floorApproxLen G h) ≤ √|E| * h`. -/
theorem equilateralApproxDist_floorApproxLen_le {V BEdge : Type*} [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) {h : ℝ} (hh : 0 < h) :
    equilateralApproxDist G (floorApproxLen G h) ≤ Real.sqrt (Fintype.card BEdge) * h := by
  rw [equilateralApproxDist_def]
  have hterm : ∀ e : BEdge, (G.edgeLen e - floorApproxLen G h e) ^ 2 ≤ h ^ 2 := fun e ↦ by
    have hlow := sub_nonneg.mpr (isEquilateralFloorApprox_floorApproxLen G hh e)
    have hmul : G.edgeLen e < ((floorSubdivCount G h e : ℝ) + 1) * h :=
      (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (G.edgeLen e / h))
    have hhigh : G.edgeLen e - floorApproxLen G h e ≤ h := by dsimp only [floorApproxLen]; linarith
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hlow, abs_of_pos hh]; exact hhigh)
  have hsum : ∑ e : BEdge, (G.edgeLen e - floorApproxLen G h e) ^ 2 ≤
      (Fintype.card BEdge : ℝ) * h ^ 2 :=
    (Finset.sum_le_sum fun e _ ↦ hterm e).trans (by simp)
  calc Real.sqrt (∑ e : BEdge, (G.edgeLen e - floorApproxLen G h e) ^ 2)
      ≤ Real.sqrt ((Fintype.card BEdge : ℝ) * h ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (Fintype.card BEdge) * h := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hh.le]

/-- Euclidean distance bound `equilateralApproxDist G (ceilApproxLen G h) ≤ √|E| * h`. -/
theorem equilateralApproxDist_ceilApproxLen_le {V BEdge : Type*} [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) {h : ℝ} (hh : 0 < h) :
    equilateralApproxDist G (ceilApproxLen G h) ≤ Real.sqrt (Fintype.card BEdge) * h := by
  rw [equilateralApproxDist_def]
  have hterm : ∀ e : BEdge, (G.edgeLen e - ceilApproxLen G h e) ^ 2 ≤ h ^ 2 := fun e ↦ by
    have hlow := sub_nonneg.mpr (isEquilateralCeilApprox_ceilApproxLen G hh e)
    have hlt := Nat.ceil_lt_add_one (div_nonneg (G.edgeLen_pos e).le hh.le)
    have hhigh : ceilApproxLen G h e - G.edgeLen e ≤ h := by
      dsimp only [ceilApproxLen, ceilSubdivCount] at *
      have hmul := mul_lt_mul_of_pos_right hlt hh
      rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hmul; linarith
    rw [show (G.edgeLen e - ceilApproxLen G h e) ^ 2 =
      (ceilApproxLen G h e - G.edgeLen e) ^ 2 by ring]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hlow, abs_of_pos hh]; exact hhigh)
  have hsum : ∑ e : BEdge, (G.edgeLen e - ceilApproxLen G h e) ^ 2 ≤
      (Fintype.card BEdge : ℝ) * h ^ 2 :=
    (Finset.sum_le_sum fun e _ ↦ hterm e).trans (by simp)
  calc Real.sqrt (∑ e : BEdge, (G.edgeLen e - ceilApproxLen G h e) ^ 2)
      ≤ Real.sqrt ((Fintype.card BEdge : ℝ) * h ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (Fintype.card BEdge) * h := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hh.le]

/-- **Convergence of Algorithm 1 floor approximations** (`main.tex` line 522): for $h_J = 2^{-J}$,
$\mathrm{dist}(\Gamma, \widetilde{\Gamma}_{\mathrm{fl}, 2^{-J}}) \to 0$ as $J \to \infty$. -/
theorem tendsto_equilateralApproxDist_floorApproxLen {V BEdge : Type*} [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) :
    Tendsto (fun J : ℕ ↦ equilateralApproxDist G (floorApproxLen G ((2 : ℝ)⁻¹ ^ J)))
      atTop (nhds 0) := by
  have hpow : Tendsto (fun J : ℕ ↦ (2 : ℝ)⁻¹ ^ J) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hpow.const_mul (Real.sqrt (Fintype.card BEdge)))
    (fun J ↦ equilateralApproxDist_nonneg G _)
    (fun J ↦ equilateralApproxDist_floorApproxLen_le G (pow_pos (by norm_num) J))

/-- **Convergence of Algorithm 1 ceil approximations** (`main.tex` line 523): for $h_J = 2^{-J}$,
$\mathrm{dist}(\Gamma, \widetilde{\Gamma}_{\mathrm{ce}, 2^{-J}}) \to 0$ as $J \to \infty$. -/
theorem tendsto_equilateralApproxDist_ceilApproxLen {V BEdge : Type*} [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) :
    Tendsto (fun J : ℕ ↦ equilateralApproxDist G (ceilApproxLen G ((2 : ℝ)⁻¹ ^ J)))
      atTop (nhds 0) := by
  have hpow : Tendsto (fun J : ℕ ↦ (2 : ℝ)⁻¹ ^ J) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hpow.const_mul (Real.sqrt (Fintype.card BEdge)))
    (fun J ↦ equilateralApproxDist_nonneg G _)
    (fun J ↦ equilateralApproxDist_ceilApproxLen_le G (pow_pos (by norm_num) J))

/-- Figure 1(b) 3-vertex path graph with edge lengths `ℓ₁ = √2` and `ℓ₂ = 2.8` (`main.tex` lines
444–466). -/
@[expose] noncomputable def fig1bPathGraph : MetricGraph (Fin 3) (Fin 2) Empty :=
  ofEdgeLen (fun _ ↦ 0) (fun | 0 => 1 | 1 => 2)
    (fun | 0 => Real.sqrt 2 | 1 => 2.8)
    (fun | 0 => Real.sqrt_pos.mpr (by norm_num) | 1 => by norm_num) Empty.elim

/-- Concrete witness for Figure 1(b): at step size `h = 1.4`, `fig1bPathGraph` has floor
subdivision counts `(1, 2)` and approximated edge lengths `(1.4, 2.8)`. -/
theorem fig1b_floorApprox_witness :
    let h : ℝ := 1.4
    have hh : 0 < h := by norm_num
    have hle : ∀ e : Fin 2, h ≤ fig1bPathGraph.edgeLen e := fun e ↦ by
      fin_cases e
      · change (1.4 : ℝ) ≤ Real.sqrt 2
        calc (1.4 : ℝ) = Real.sqrt ((1.4 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
      · change (1.4 : ℝ) ≤ 2.8; norm_num
    floorSubdivCount fig1bPathGraph h 0 = 1 ∧
      floorSubdivCount fig1bPathGraph h 1 = 2 ∧
      floorApproxLen fig1bPathGraph h 0 = 1.4 ∧
      floorApproxLen fig1bPathGraph h 1 = 2.8 ∧
      IsEquilateral (floorApproxGraph fig1bPathGraph h hh hle) h ∧
      IsEquilateralFloorApprox fig1bPathGraph (floorApproxLen fig1bPathGraph h) := by
  intro h hh hle
  have hc0 : floorSubdivCount fig1bPathGraph h 0 = 1 := by
    dsimp only [floorSubdivCount]
    rw [Nat.floor_eq_iff (div_nonneg (fig1bPathGraph.edgeLen_pos 0).le hh.le)]
    simp only [fig1bPathGraph, ofEdgeLen_edgeLen]
    change ((1 : ℕ) : ℝ) ≤ Real.sqrt 2 / h ∧ Real.sqrt 2 / h < ((1 : ℕ) : ℝ) + 1
    rw [le_div_iff₀ hh, div_lt_iff₀ hh]
    have hlow : (1.4 : ℝ) ≤ Real.sqrt 2 := hle 0
    have hhigh : Real.sqrt 2 < 2.8 := by
      calc Real.sqrt 2 < Real.sqrt ((2.8 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 2.8 := Real.sqrt_sq (by norm_num)
    exact ⟨by norm_num [h]; linarith, by norm_num [h]; linarith⟩
  have hc1 : floorSubdivCount fig1bPathGraph h 1 = 2 := by
    dsimp only [floorSubdivCount]
    rw [Nat.floor_eq_iff (div_nonneg (fig1bPathGraph.edgeLen_pos 1).le hh.le)]
    simp only [fig1bPathGraph, ofEdgeLen_edgeLen]
    change ((2 : ℕ) : ℝ) ≤ (2.8 : ℝ) / h ∧ (2.8 : ℝ) / h < ((2 : ℕ) : ℝ) + 1
    rw [le_div_iff₀ hh, div_lt_iff₀ hh]; norm_num [h]
  refine ⟨hc0, hc1, ?_, ?_, isEquilateral_floorApproxGraph fig1bPathGraph h hh hle,
    isEquilateralFloorApprox_floorApproxLen fig1bPathGraph hh⟩
  · dsimp only [floorApproxLen]; rw [hc0]; norm_num [h]
  · dsimp only [floorApproxLen]; rw [hc1]; norm_num [h]

/-- Figure 2 3-vertex path graph with edge lengths `ℓ₁ = 0.9` and `ℓ₂ = 1.2` (`main.tex` lines
547–604). -/
@[expose] noncomputable def fig2PathGraph : MetricGraph (Fin 3) (Fin 2) Empty :=
  ofEdgeLen (fun _ ↦ 0) (fun | 0 => 1 | 1 => 2)
    (fun | 0 => 0.9 | 1 => 1.2)
    (fun | 0 => by norm_num | 1 => by norm_num) Empty.elim

/-- Concrete witness for Figure 2: along `h ∈ {0.5, 0.25, 0.125}`, `fig2PathGraph` yields floor
approximations `(0.5, 1)`, `(0.75, 1)`, and `(0.875, 1.125)`. -/
theorem fig2_floorApprox_sequence_witness :
    (floorApproxLen fig2PathGraph 0.5 0 = 0.5 ∧
        floorApproxLen fig2PathGraph 0.5 1 = 1 ∧
        IsEquilateralFloorApprox fig2PathGraph (floorApproxLen fig2PathGraph 0.5)) ∧
      (floorApproxLen fig2PathGraph 0.25 0 = 0.75 ∧
        floorApproxLen fig2PathGraph 0.25 1 = 1 ∧
        IsEquilateralFloorApprox fig2PathGraph (floorApproxLen fig2PathGraph 0.25)) ∧
      (floorApproxLen fig2PathGraph 0.125 0 = 0.875 ∧
        floorApproxLen fig2PathGraph 0.125 1 = 1.125 ∧
        IsEquilateralFloorApprox fig2PathGraph (floorApproxLen fig2PathGraph 0.125)) := by
  have h_step (h : ℝ) (hh : 0 < h) (n₀ n₁ : ℕ)
      (hn₀ : (n₀ : ℝ) * h ≤ 0.9 ∧ 0.9 < ((n₀ : ℝ) + 1) * h)
      (hn₁ : (n₁ : ℝ) * h ≤ 1.2 ∧ 1.2 < ((n₁ : ℝ) + 1) * h) :
      floorApproxLen fig2PathGraph h 0 = h * n₀ ∧
        floorApproxLen fig2PathGraph h 1 = h * n₁ ∧
        IsEquilateralFloorApprox fig2PathGraph (floorApproxLen fig2PathGraph h) := by
    have hc0 : floorSubdivCount fig2PathGraph h 0 = n₀ := by
      dsimp only [floorSubdivCount]
      rw [Nat.floor_eq_iff (div_nonneg (fig2PathGraph.edgeLen_pos 0).le hh.le)]
      simp only [fig2PathGraph, ofEdgeLen_edgeLen]
      change (n₀ : ℝ) ≤ (0.9 : ℝ) / h ∧ (0.9 : ℝ) / h < (n₀ : ℝ) + 1
      rw [le_div_iff₀ hh, div_lt_iff₀ hh]; exact hn₀
    have hc1 : floorSubdivCount fig2PathGraph h 1 = n₁ := by
      dsimp only [floorSubdivCount]
      rw [Nat.floor_eq_iff (div_nonneg (fig2PathGraph.edgeLen_pos 1).le hh.le)]
      simp only [fig2PathGraph, ofEdgeLen_edgeLen]
      change (n₁ : ℝ) ≤ (1.2 : ℝ) / h ∧ (1.2 : ℝ) / h < (n₁ : ℝ) + 1
      rw [le_div_iff₀ hh, div_lt_iff₀ hh]; exact hn₁
    refine ⟨?_, ?_, isEquilateralFloorApprox_floorApproxLen fig2PathGraph hh⟩
    · dsimp only [floorApproxLen]; rw [hc0]
    · dsimp only [floorApproxLen]; rw [hc1]
  obtain ⟨a0, a1, a2⟩ := h_step 0.5 (by norm_num) 1 2 (by norm_num) (by norm_num)
  obtain ⟨b0, b1, b2⟩ := h_step 0.25 (by norm_num) 3 4 (by norm_num) (by norm_num)
  obtain ⟨c0, c1, c2⟩ := h_step 0.125 (by norm_num) 7 9 (by norm_num) (by norm_num)
  exact ⟨⟨by linarith, by linarith, a2⟩, ⟨by linarith, by linarith, b2⟩,
    ⟨by linarith, by linarith, c2⟩⟩

end EquilateralApproximations

end Papers.arxiv_2312_09116
