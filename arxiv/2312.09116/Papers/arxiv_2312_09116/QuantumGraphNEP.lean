module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chong-Son Dröge and Anna Weller,
   "Numerical Computation of Non-Equilateral Quantum Graph Spectra",
   arXiv:2312.09116 (v1), https://arxiv.org/abs/2312.09116v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.MetricGraph.SchrodingerDomain
public import PaperLib.Analysis.MetricGraph.SchrodingerStability
public import Mathlib.Analysis.Normed.Operator.NormedSpace

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Quantum Graph Spectra and Vertex-Reduced Nonlinear Eigenvalue Problem

This module formalizes Sections 2.2 and 3 (through Theorem 2 and Remark 1) of Chong-Son Dröge
and Anna Weller, "Numerical Computation of Non-Equilateral Quantum Graph Spectra"
(`arXiv:2312.09116v1`):

1. **Simple-graph metric realization and Neumann–Kirchhoff spectrum (`simpleGraphMetricGraph`,
   `IsNKEigenvalue`)**: compact rayless metric graph realization $\Gamma$ of a simple graph
   $\mathcal{G} = (\mathcal{V}, \mathcal{E})$ with positive edge lengths
   $\ell : \mathcal{E} \to \mathbb{R}_{>0}$, strong and weak Neumann–Kirchhoff eigenvalue
   characterizations, equivalence with the Courant–Fischer variational spectrum
   `MetricGraph.schrodingerEigval ∅ 0 0 k`, nonnegativity $\lambda \ge 0$, ground-state
   eigenvalue $\lambda_0 = 0$, and strict spectral gap $0 < \lambda_1$ on connected graphs.
2. **Vertex-reduced NEP matrix (`nepMatrix`)**: the $n \times n$ symmetric cotangent/cosecant
   matrix $\mathbf{H}(z)$ of `\eqref{eq:H_matrix}`, entrywise evaluation rules, matrix-vector
   Kirchhoff action `\eqref{eq:eigfunc_condition}`, and symmetry.
3. **Edge boundary-value reconstruction (`edgeBoundarySin`)**: explicit Dirichlet sine
   interpolant `\eqref{al:vertex_eigfunc_boundary}` on $[0, L]$, first and second classical
   derivatives, inward normal derivatives at $x = 0$ and $x = L$, and $H^2(0, L)$ uniqueness via
   Sturm–Liouville Cauchy uniqueness.
4. **Vertex-eigenvalue characterization (`isNKEigenvalue_iff_exists_nepMatrix_mulVec_eq_zero`,
   `isNKEigenvalue_iff_det_nepMatrix_eq_zero`)**: Theorem 2 and
   determinant singularity criterion outside the non-vertex Dirichlet spectrum
   $z = (k \pi / \ell_e)^2$.

## Main declarations

- **Metric realization and Neumann–Kirchhoff eigenvalues**: `simpleGraphMetricGraph`,
  `simpleGraphMetricGraph_def`, `simpleGraphMetricGraph_edgeLen`,
  `simpleGraphMetricGraph_endpoints`, `simpleGraphMetricGraph_adj`, `IsNKEigenvalue`,
  `isNKEigenvalue_def`, `isNKEigenvalue_iff_exists_formDomain`,
  `isNKEigenvalue_iff_exists_schrodingerEigval`, `IsNKEigenvalue.nonneg`, `isNKEigenvalue_zero`,
  `connected_schrodingerEigval_one_pos`.
- **Vertex-reduced NEP matrix**: `nepMatrix`, `nepMatrix_def`, `nepMatrix_apply_self`,
  `nepMatrix_apply_of_adj`, `nepMatrix_apply_of_ne_not_adj`, `nepMatrix_mulVec_apply`,
  `isSymm_nepMatrix`.
- **Edge boundary-value reconstruction**: `edgeBoundarySin`, `edgeBoundarySin_def`,
  `edgeBoundarySin_zero`, `edgeBoundarySin_right`, `hasDerivAt_edgeBoundarySin`,
  `deriv_edgeBoundarySin_eq`, `hasDerivAt_deriv_edgeBoundarySin`,
  `deriv_edgeBoundarySin_zero`, `neg_deriv_edgeBoundarySin_right`,
  `eq_edgeBoundarySin_of_schrodinger_eq`.
- **Theorem 2 and determinant criterion**: `sin_sqrt_mul_eq_zero_iff`,
  `isNKEigenvalue_iff_exists_nepMatrix_mulVec_eq_zero`,
  `isNKEigenvalue_iff_det_nepMatrix_eq_zero`.

## Source correspondence

`main.tex` (`arXiv:2312.09116v1`, Sections 2.2 and 3):
- Lines 168–252 (`\subsection{Metric and Quantum Graphs}` and Neumann–Kirchhoff spectrum):
  `simpleGraphMetricGraph`, `IsNKEigenvalue`, `isNKEigenvalue_iff_exists_formDomain`,
  `isNKEigenvalue_iff_exists_schrodingerEigval`, `IsNKEigenvalue.nonneg`, `isNKEigenvalue_zero`,
  `connected_schrodingerEigval_one_pos`.
- Theorem 2 (`\label{th:NEP_vertex}`, `\eqref{eq:NEP_H}`–`\eqref{eq:eigfunc_condition}`,
  lines 257–299) and Remark 1 (`\label{re:nonvertex}`, lines 306–314): `nepMatrix`,
  `nepMatrix_mulVec_apply`, `isSymm_nepMatrix`, `edgeBoundarySin`,
  `eq_edgeBoundarySin_of_schrodinger_eq`, `sin_sqrt_mul_eq_zero_iff`,
  `isNKEigenvalue_iff_exists_nepMatrix_mulVec_eq_zero`,
  `isNKEigenvalue_iff_det_nepMatrix_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory MetricGraph Set SimpleGraph
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2312_09116

/-! ### 1. Simple-Graph Metric Realization and Neumann–Kirchhoff Spectrum -/

section MetricGraphRealization

/-- Compact rayless metric graph realization $\Gamma$ of a simple graph `G` with positive edge
lengths `ℓ : { p : Sym2 V // p ∈ G.edgeSet } → ℝ`, orienting each unordered edge via
`Quot.out`. -/
noncomputable def simpleGraphMetricGraph {V : Type*} (G : SimpleGraph V)
    (ℓ : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) (hℓ : ∀ e, 0 < ℓ e) :
    MetricGraph V { p : Sym2 V // p ∈ G.edgeSet } Empty where
  src e := (Quot.out e.1).1
  tgt e := (Quot.out e.1).2
  edgeLenPos e := ⟨ℓ e, hℓ e⟩
  rayOrigin := Empty.elim

/-- Definitional expansion of `simpleGraphMetricGraph`. -/
theorem simpleGraphMetricGraph_def {V : Type*} (G : SimpleGraph V)
    (ℓ : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) (hℓ : ∀ e, 0 < ℓ e) :
    simpleGraphMetricGraph G ℓ hℓ =
      ⟨fun e ↦ (Quot.out e.1).1, fun e ↦ (Quot.out e.1).2, fun e ↦ ⟨ℓ e, hℓ e⟩, Empty.elim⟩ :=
  rfl

@[simp, grind =]
theorem simpleGraphMetricGraph_edgeLen {V : Type*} (G : SimpleGraph V)
    (ℓ : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) (hℓ : ∀ e, 0 < ℓ e)
    (e : { p : Sym2 V // p ∈ G.edgeSet }) :
    (simpleGraphMetricGraph G ℓ hℓ).edgeLen e = ℓ e :=
  rfl

@[simp, grind =]
theorem simpleGraphMetricGraph_endpoints {V : Type*} (G : SimpleGraph V)
    (ℓ : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) (hℓ : ∀ e, 0 < ℓ e)
    (e : { p : Sym2 V // p ∈ G.edgeSet }) :
    s((simpleGraphMetricGraph G ℓ hℓ).src e, (simpleGraphMetricGraph G ℓ hℓ).tgt e) = e.1 :=
  Quot.out_eq e.1

@[simp]
theorem simpleGraphMetricGraph_adj {V : Type*} (G : SimpleGraph V)
    (ℓ : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) (hℓ : ∀ e, 0 < ℓ e)
    (e : { p : Sym2 V // p ∈ G.edgeSet }) :
    G.Adj ((simpleGraphMetricGraph G ℓ hℓ).src e) ((simpleGraphMetricGraph G ℓ hℓ).tgt e) :=
  G.mem_edgeSet.mp ((simpleGraphMetricGraph_endpoints G ℓ hℓ e).symm ▸ e.2)

/-- `lam : ℝ` is a Neumann–Kirchhoff eigenvalue of the compact rayless metric graph `Γ` if there
exists a nonzero `U ∈ Γ.OperatorDomain ∅ 0` solving `-U'' = lam • U`. -/
def IsNKEigenvalue {V BEdge : Type*} [Fintype BEdge]
    (Γ : MetricGraph V BEdge Empty) (lam : ℝ) : Prop :=
  ∃ U : Γ.OperatorDomain ∅ 0, U ≠ 0 ∧
    OperatorDomain.schrodingerAction 0 U = lam • OperatorDomain.toL2 U

/-- Definitional expansion of `IsNKEigenvalue`. -/
theorem isNKEigenvalue_def {V BEdge : Type*} [Fintype BEdge]
    (Γ : MetricGraph V BEdge Empty) (lam : ℝ) :
    IsNKEigenvalue Γ lam ↔
      ∃ U : Γ.OperatorDomain ∅ 0, U ≠ 0 ∧
        OperatorDomain.schrodingerAction 0 U = lam • OperatorDomain.toL2 U :=
  Iff.rfl

/-- Strong Neumann–Kirchhoff eigenvalues coincide with weak variational eigenvalues in
`Γ.FormDomain ∅`. -/
theorem isNKEigenvalue_iff_exists_formDomain {V BEdge : Type*} [Finite V] [Fintype BEdge]
    (Γ : MetricGraph V BEdge Empty) (lam : ℝ) :
    IsNKEigenvalue Γ lam ↔
      ∃ u : Γ.FormDomain ∅, u ≠ 0 ∧
        ∀ w : Γ.FormDomain ∅,
          Γ.schrodingerForm ∅ 0 0 u w = lam * ⟪FormDomain.toL2 u, FormDomain.toL2 w⟫_ℝ := by
  constructor
  · rintro ⟨U, hU, hact⟩
    refine ⟨OperatorDomain.toFormDomain U, ?_, fun w ↦ ?_⟩
    · intro hu0
      apply hU
      exact OperatorDomain.injective_toFormDomain (hu0.trans (map_zero _).symm)
    · rw [OperatorDomain.schrodingerForm_eq_inner 0 U w, hact, real_inner_smul_left,
        OperatorDomain.toL2_eq]
  · rintro ⟨u, hu0, hu⟩
    obtain ⟨U, ⟨hUf, hUa, _⟩, _⟩ :=
      Γ.existsUnique_operatorDomain_of_isWeakEigenfunction ∅ 0 0 lam hu
    refine ⟨U, ?_, ?_⟩
    · intro hU0
      apply hu0
      rw [← hUf, hU0, map_zero]
    · rw [hUa, OperatorDomain.toL2_eq, hUf]

/-- The Neumann–Kirchhoff eigenvalues of a compact rayless metric graph with at least one edge are
precisely the Courant–Fischer variational eigenvalues `Γ.schrodingerEigval ∅ 0 0 k` (`k : ℕ`). -/
theorem isNKEigenvalue_iff_exists_schrodingerEigval {V BEdge : Type*} [Finite V] [Fintype BEdge]
    [Nonempty BEdge] (Γ : MetricGraph V BEdge Empty) (lam : ℝ) :
    IsNKEigenvalue Γ lam ↔ ∃ k : ℕ, Γ.schrodingerEigval ∅ 0 0 k = lam := by
  obtain ⟨basis, eigvec, _, _, hJ, ha_eig⟩ := Γ.exists_schrodinger_eigenbasis ∅ 0 0
  rw [isNKEigenvalue_iff_exists_formDomain]
  constructor
  · rintro ⟨u, hu0, hu⟩
    have hJu0 : FormDomain.toL2 u ≠ 0 := by
      intro h0
      exact hu0 (FormDomain.injective_toL2 (h0.trans (map_zero _).symm))
    have hex : ∃ k : ℕ, ⟪basis k, FormDomain.toL2 u⟫_ℝ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hJu0
      apply basis.repr.injective
      ext k
      rw [basis.repr_apply_apply]
      simpa using hall k
    obtain ⟨k, hk⟩ := hex
    refine ⟨k, ?_⟩
    have h1 := hu (eigvec k)
    have h2 := ha_eig k u
    rw [Γ.schrodingerForm_symm ∅ 0 0 u (eigvec k), h2, hJ k] at h1
    have h1' : Γ.schrodingerEigval ∅ 0 0 k * ⟪basis k, FormDomain.toL2 u⟫_ℝ =
        lam * ⟪basis k, FormDomain.toL2 u⟫_ℝ :=
      h1.trans (congrArg (lam * ·) (real_inner_comm _ _))
    exact mul_right_cancel₀ hk h1'
  · rintro ⟨k, rfl⟩
    refine ⟨eigvec k, ?_, ha_eig k⟩
    intro h0
    have h1 : ‖FormDomain.toL2 (eigvec k)‖ = 1 := by
      rw [hJ k]
      exact basis.orthonormal.1 k
    rw [h0, map_zero, norm_zero] at h1
    norm_num at h1

/-- Every Neumann–Kirchhoff eigenvalue is nonnegative (`main.tex` lines 242–246). -/
theorem IsNKEigenvalue.nonneg {V BEdge : Type*} [Finite V] [Fintype BEdge]
    {Γ : MetricGraph V BEdge Empty} {lam : ℝ} (hlam : IsNKEigenvalue Γ lam) :
    0 ≤ lam := by
  let _ := Fintype.ofFinite V
  obtain ⟨u, hu0, hu⟩ := (isNKEigenvalue_iff_exists_formDomain Γ lam).mp hlam
  have hform : Γ.schrodingerForm ∅ 0 0 u u = ‖FormDomain.toDerivL2 u‖ ^ 2 := by
    rw [Γ.schrodingerForm_apply, real_inner_self_eq_norm_sq]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    have hpot : ∑ e : BEdge, ∫ x in Ioo 0 (Γ.edgeLen e),
        ((0 : Lp ℝ 2 (volume.restrict (Ioo 0 (Γ.edgeLen e)))) : ℝ → ℝ) x *
          FormDomain.edgeRep u e x * FormDomain.edgeRep u e x = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hzero : (fun x ↦ ((0 : Lp ℝ 2 (volume.restrict (Ioo 0 (Γ.edgeLen e)))) : ℝ → ℝ) x *
          FormDomain.edgeRep u e x * FormDomain.edgeRep u e x) =ᵐ[volume.restrict
            (Ioo 0 (Γ.edgeLen e))] fun _ ↦ 0 := by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (Γ.edgeLen e)))] with x hx
        rw [hx, Pi.zero_apply, zero_mul, zero_mul]
      rw [integral_congr_ae hzero, integral_zero]
    simp only [PiLp.zero_apply, hpot, add_zero]
  have hdiag := hu u
  rw [hform, real_inner_self_eq_norm_sq] at hdiag
  have hJu0 : FormDomain.toL2 u ≠ 0 := by
    intro h0
    exact hu0 (FormDomain.injective_toL2 (h0.trans (map_zero _).symm))
  have hpos : 0 < ‖FormDomain.toL2 u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hJu0)
  exact nonneg_of_mul_nonneg_left (hdiag ▸ sq_nonneg _) hpos

/-- `0` is always a Neumann–Kirchhoff eigenvalue on any compact rayless metric graph with at
least one edge (`main.tex` line 238). -/
theorem isNKEigenvalue_zero {V BEdge : Type*} [Finite V] [Fintype BEdge] [Nonempty BEdge]
    (Γ : MetricGraph V BEdge Empty) :
    IsNKEigenvalue Γ 0 :=
  (isNKEigenvalue_iff_exists_schrodingerEigval Γ 0).mpr ⟨0, Γ.schrodingerEigval_empty_zero_zero⟩

/-- On a connected nontrivial finite simple graph with positive edge lengths, the ground-state
eigenvalue `0` is simple: the next variational eigenvalue satisfies `0 < λ₁` (`main.tex`
line 238). -/
theorem connected_schrodingerEigval_one_pos {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (ℓ : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) (hℓ : ∀ e, 0 < ℓ e) :
    0 < (simpleGraphMetricGraph G ℓ hℓ).schrodingerEigval ∅ 0 0 1 := by
  let Γ := simpleGraphMetricGraph G ℓ hℓ
  have hedge : Nonempty { p : Sym2 V // p ∈ G.edgeSet } := by
    obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
    obtain ⟨p⟩ := hconn v₀ v₁
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ w _ hadj _ => exact ⟨⟨s(v₀, w), G.mem_edgeSet.mpr hadj⟩⟩
  obtain ⟨basis, eigvec, hmono, _, hJ, ha_eig⟩ := Γ.exists_schrodinger_eigenbasis ∅ 0 0
  have hle1 : 0 ≤ Γ.schrodingerEigval ∅ 0 0 1 :=
    calc
      0 = Γ.schrodingerEigval ∅ 0 0 0 := Γ.schrodingerEigval_empty_zero_zero.symm
      _ ≤ Γ.schrodingerEigval ∅ 0 0 1 := hmono (Nat.zero_le 1)
  refine lt_of_le_of_ne hle1 fun h01 ↦ ?_
  have heig_const : ∀ i : ℕ, Γ.schrodingerEigval ∅ 0 0 i = 0 →
      ∃ c : ℝ, ∀ e : { p : Sym2 V // p ∈ G.edgeSet }, ∀ x ∈ Icc 0 (ℓ e),
        FormDomain.edgeRep (eigvec i) e x = c := by
    intro i hi
    have hform0 : Γ.schrodingerForm ∅ 0 0 (eigvec i) (eigvec i) = 0 := by
      rw [ha_eig i (eigvec i), hi, zero_mul]
    have hderiv0 : FormDomain.toDerivL2 (eigvec i) = 0 := by
      have hsq : ‖FormDomain.toDerivL2 (eigvec i)‖ ^ 2 = 0 := by
        rw [Γ.schrodingerForm_apply, real_inner_self_eq_norm_sq] at hform0
        have hpot : ∑ e : { p : Sym2 V // p ∈ G.edgeSet }, ∫ x in Ioo 0 (Γ.edgeLen e),
            ((0 : Γ.GraphL2) e : ℝ → ℝ) x * FormDomain.edgeRep (eigvec i) e x *
              FormDomain.edgeRep (eigvec i) e x = 0 := by
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          have hz : (fun x ↦ ((0 : Γ.GraphL2) e : ℝ → ℝ) x *
              FormDomain.edgeRep (eigvec i) e x * FormDomain.edgeRep (eigvec i) e x) =ᵐ[
                volume.restrict (Ioo 0 (Γ.edgeLen e))] fun _ ↦ 0 := by
            filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (Γ.edgeLen e)))] with x hx
            change ((0 : Lp ℝ 2 (volume.restrict (Ioo 0 (Γ.edgeLen e)))) : ℝ → ℝ) x *
              FormDomain.edgeRep (eigvec i) e x * FormDomain.edgeRep (eigvec i) e x = 0
            rw [hx, Pi.zero_apply, zero_mul, zero_mul]
          rw [integral_congr_ae hz, integral_zero]
        rw [hpot, add_zero] at hform0
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hform0
        exact hform0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hedge_eq (e : { p : Sym2 V // p ∈ G.edgeSet }) (x : ℝ) (hx : x ∈ Icc 0 (ℓ e)) :
        FormDomain.edgeRep (eigvec i) e x = FormDomain.vertexVal (eigvec i) (Γ.src e) := by
      have hsub := FormDomain.edgeRep_sub_eq_intervalIntegral (eigvec i) e hx
        (Set.left_mem_Icc.mpr (hℓ e).le)
      have hgrad_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 x →
          ((FormDomain.toDerivL2 (eigvec i)).ofLp e : ℝ → ℝ) t = 0 := by
        rw [hderiv0]
        have h0 : ((0 : Γ.GraphL2).ofLp e : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioo 0 (Γ.edgeLen e))] 0 :=
          Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (Γ.edgeLen e)))
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at h0
        filter_upwards [h0, compl_mem_ae_iff.mpr (measure_singleton x)] with t ht htx htu
        rw [Set.uIoc_of_le hx.1] at htu
        have htx' : t ≠ x := fun h ↦ htx h
        have htIoo : t ∈ Ioo 0 (Γ.edgeLen e) := by
          rw [simpleGraphMetricGraph_edgeLen]
          exact ⟨htu.1, (lt_of_le_of_ne htu.2 htx').trans_le hx.2⟩
        exact ht htIoo
      rw [intervalIntegral.integral_congr_ae hgrad_ae, intervalIntegral.integral_zero,
        sub_eq_zero, FormDomain.edgeRep_at_zero] at hsub
      exact hsub
    have hadj_eq {u v : V} (hadj : G.Adj u v) :
        FormDomain.vertexVal (eigvec i) u = FormDomain.vertexVal (eigvec i) v := by
      let e : { p : Sym2 V // p ∈ G.edgeSet } := ⟨s(u, v), G.mem_edgeSet.mpr hadj⟩
      have hright := hedge_eq e (ℓ e) (Set.right_mem_Icc.mpr (hℓ e).le)
      rw [← simpleGraphMetricGraph_edgeLen G ℓ hℓ e, FormDomain.edgeRep_at_edgeLen] at hright
      rcases Sym2.eq_iff.mp (simpleGraphMetricGraph_endpoints G ℓ hℓ e) with h1 | h2
      · rw [← h1.1, ← h1.2]; exact hright.symm
      · rw [← h2.1, ← h2.2]; exact hright
    have hv_const : ∀ u v : V,
        FormDomain.vertexVal (eigvec i) u = FormDomain.vertexVal (eigvec i) v := by
      intro u v
      obtain ⟨p⟩ := hconn u v
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hadj_eq hadj).trans ih
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    refine ⟨FormDomain.vertexVal (eigvec i) v₀, fun e x hx ↦ ?_⟩
    exact (hedge_eq e x hx).trans (hv_const (Γ.src e) v₀)
  obtain ⟨c₀, hc₀⟩ := heig_const 0 Γ.schrodingerEigval_empty_zero_zero
  obtain ⟨c₁, hc₁⟩ := heig_const 1 h01.symm
  have hc_ne : ∀ (i : ℕ) (c : ℝ),
      (∀ e : { p : Sym2 V // p ∈ G.edgeSet }, ∀ x ∈ Icc 0 (ℓ e),
        FormDomain.edgeRep (eigvec i) e x = c) → c ≠ 0 := by
    intro i c hc hc0
    subst hc0
    have hL2 : FormDomain.toL2 (eigvec i) = 0 := by
      ext e
      have h0e : ((0 : Γ.GraphL2) e : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 (ℓ e))] 0 := by
        rw [PiLp.zero_apply]
        exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (ℓ e)))
      filter_upwards [FormDomain.toL2_ae_eq_edgeRep (eigvec i) e, h0e,
        ae_restrict_mem measurableSet_Ioo] with x hx h0 hxIoo
      rw [hx, hc e x (Ioo_subset_Icc_self hxIoo), h0, Pi.zero_apply]
    have hnorm : ‖basis i‖ = 1 := basis.orthonormal.1 i
    rw [← hJ i, hL2, norm_zero] at hnorm
    norm_num at hnorm
  have horth : ⟪basis 0, basis 1⟫_ℝ = 0 := basis.orthonormal.2 (by decide)
  rw [← hJ 0, ← hJ 1, Γ.inner_graphL2_eq_sum] at horth
  have hsum_eq : (∑ e : { p : Sym2 V // p ∈ G.edgeSet },
      ∫ x in Ioo 0 (Γ.edgeLen e), FormDomain.edgeRep (eigvec 0) e x *
        FormDomain.edgeRep (eigvec 1) e x) =
      c₀ * c₁ * ∑ e : { p : Sym2 V // p ∈ G.edgeSet }, ℓ e := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hae : (fun x ↦ FormDomain.edgeRep (eigvec 0) e x * FormDomain.edgeRep (eigvec 1) e x) =ᵐ[
        volume.restrict (Ioo 0 (Γ.edgeLen e))] fun _ ↦ c₀ * c₁ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [hc₀ e x (Ioo_subset_Icc_self hx), hc₁ e x (Ioo_subset_Icc_self hx)]
    rw [integral_congr_ae hae, setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (Γ.edgeLen_nonneg e)), simpleGraphMetricGraph_edgeLen,
      sub_zero, smul_eq_mul, mul_comm]
  have hsum_int : (∑ e : { p : Sym2 V // p ∈ G.edgeSet },
      ∫ x in Ioo 0 (Γ.edgeLen e), FormDomain.edgeRep (eigvec 0) e x *
        FormDomain.edgeRep (eigvec 1) e x) = 0 := by
    refine (Finset.sum_congr rfl fun e _ ↦ integral_congr_ae ?_).trans horth
    filter_upwards [FormDomain.toL2_ae_eq_edgeRep (eigvec 0) e,
      FormDomain.toL2_ae_eq_edgeRep (eigvec 1) e] with x h0 h1
    rw [h0, h1]
  have hlen_pos : 0 < ∑ e : { p : Sym2 V // p ∈ G.edgeSet }, ℓ e :=
    Finset.sum_pos (fun e _ ↦ hℓ e) Finset.univ_nonempty
  have hprod0 : c₀ * c₁ * ∑ e : { p : Sym2 V // p ∈ G.edgeSet }, ℓ e = 0 :=
    hsum_eq.symm.trans hsum_int
  rw [mul_eq_zero, mul_eq_zero] at hprod0
  rcases hprod0 with (hc0_eq | hc1_eq) | hlen0
  · exact hc_ne 0 c₀ hc₀ hc0_eq
  · exact hc_ne 1 c₁ hc₁ hc1_eq
  · exact hlen_pos.ne' hlen0

end MetricGraphRealization

/-! ### 2. Vertex-Reduced Nonlinear Eigenvalue Problem Matrix $\mathbf{H}(z)$ -/

section NEPMatrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (ℓ : { p : Sym2 V // p ∈ G.edgeSet } → ℝ)

/-- Vertex-reduced nonlinear eigenvalue problem matrix $\mathbf{H}(z) \in \mathbb{R}^{V \times V}$
from `\eqref{eq:H_matrix}` (`main.tex` lines 267–274). -/
noncomputable def nepMatrix (z : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      -∑ v ∈ (G.neighborFinset i).attach,
        Real.cot (Real.sqrt z *
          ℓ ⟨s(i, v.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset i v.1).mp v.2)⟩)
    else if h : G.Adj i j then
      (Real.sin (Real.sqrt z * ℓ ⟨s(i, j), G.mem_edgeSet.mpr h⟩))⁻¹
    else 0

/-- Definitional expansion of `nepMatrix`. -/
theorem nepMatrix_def (z : ℝ) :
    nepMatrix G ℓ z =
      Matrix.of fun i j ↦
        if i = j then
          -∑ v ∈ (G.neighborFinset i).attach,
            Real.cot (Real.sqrt z *
              ℓ ⟨s(i, v.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset i v.1).mp v.2)⟩)
        else if h : G.Adj i j then
          (Real.sin (Real.sqrt z * ℓ ⟨s(i, j), G.mem_edgeSet.mpr h⟩))⁻¹
        else 0 :=
  rfl

@[simp, grind =]
theorem nepMatrix_apply_self (z : ℝ) (i : V) :
    nepMatrix G ℓ z i i =
      -∑ v ∈ (G.neighborFinset i).attach,
        Real.cot (Real.sqrt z *
          ℓ ⟨s(i, v.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset i v.1).mp v.2)⟩) := by
  simp [nepMatrix_def]

@[simp, grind =]
theorem nepMatrix_apply_of_adj (z : ℝ) {i j : V} (h : G.Adj i j) :
    nepMatrix G ℓ z i j = (Real.sin (Real.sqrt z * ℓ ⟨s(i, j), G.mem_edgeSet.mpr h⟩))⁻¹ := by
  have hne : i ≠ j := G.ne_of_adj h
  simp [nepMatrix_def, hne, h]

@[simp, grind =]
theorem nepMatrix_apply_of_ne_not_adj (z : ℝ) {i j : V} (hne : i ≠ j) (hnadj : ¬ G.Adj i j) :
    nepMatrix G ℓ z i j = 0 := by
  simp [nepMatrix_def, hne, hnadj]

/-- Entrywise action of $\mathbf{H}(z)$ on a vertex vector $\Phi \in \mathbb{R}^V$, matching the
scaled vertex Kirchhoff condition `\eqref{eq:eigfunc_condition}` (`main.tex` line 294). -/
theorem nepMatrix_mulVec_apply (z : ℝ) (Φ : V → ℝ) (i : V) :
    (nepMatrix G ℓ z *ᵥ Φ) i =
      ∑ v ∈ (G.neighborFinset i).attach,
        (Real.sin (Real.sqrt z *
          ℓ ⟨s(i, v.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset i v.1).mp v.2)⟩))⁻¹ *
          (Φ v.1 - Real.cos (Real.sqrt z *
            ℓ ⟨s(i, v.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset i v.1).mp v.2)⟩) * Φ i) := by
  rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), nepMatrix_apply_self]
  have hoff : (∑ j ∈ Finset.univ.erase i, nepMatrix G ℓ z i j * Φ j) =
      ∑ v ∈ (G.neighborFinset i).attach,
        (Real.sin (Real.sqrt z *
          ℓ ⟨s(i, v.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset i v.1).mp v.2)⟩))⁻¹ * Φ v.1 := by
    let g : V → ℝ := fun v ↦
      if h : G.Adj i v then
        (Real.sin (Real.sqrt z * ℓ ⟨s(i, v), G.mem_edgeSet.mpr h⟩))⁻¹ * Φ v
      else 0
    have hattach : (∑ v ∈ (G.neighborFinset i).attach,
        (Real.sin (Real.sqrt z *
          ℓ ⟨s(i, v.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset i v.1).mp v.2)⟩))⁻¹ * Φ v.1) =
        ∑ v ∈ G.neighborFinset i, g v := by
      rw [← Finset.sum_attach (G.neighborFinset i) g]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hadj : G.Adj i v.1 := (G.mem_neighborFinset i v.1).mp v.2
      simp [g, hadj]
    rw [hattach]
    refine (Finset.sum_subset_zero_on_sdiff (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun v hv ↦ ?_)).symm
    · rw [Finset.mem_erase]
      rw [G.mem_neighborFinset] at hv
      exact ⟨(G.ne_of_adj hv).symm, Finset.mem_univ v⟩
    · simp only [Finset.mem_sdiff, Finset.mem_erase, G.mem_neighborFinset] at hv
      rw [nepMatrix_apply_of_ne_not_adj G ℓ z hv.1.1.symm hv.2, zero_mul]
    · rw [G.mem_neighborFinset] at hv
      simp [g, hv]
  rw [hoff, neg_mul, ← sub_eq_neg_add, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Real.cot_eq_cos_div_sin, div_eq_inv_mul]
  ring

/-- The vertex-reduced NEP matrix $\mathbf{H}(z)$ is symmetric for every `z : ℝ`. -/
theorem isSymm_nepMatrix (z : ℝ) : (nepMatrix G ℓ z).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hadj : G.Adj i j
    · rw [nepMatrix_apply_of_adj G ℓ z hadj.symm, nepMatrix_apply_of_adj G ℓ z hadj]
      exact congrArg
        (fun e : { p : Sym2 V // p ∈ G.edgeSet } ↦ (Real.sin (Real.sqrt z * ℓ e))⁻¹)
        (Subtype.ext Sym2.eq_swap)
    · have hadj' : ¬ G.Adj j i := fun h ↦ hadj h.symm
      rw [nepMatrix_apply_of_ne_not_adj G ℓ z (Ne.symm hij) hadj',
        nepMatrix_apply_of_ne_not_adj G ℓ z hij hadj]

end NEPMatrix

/-! ### 3. Edge Boundary-Value Reconstruction and $H^2(0, L)$ Uniqueness -/

section EdgeBoundaryReconstruction

/-- Dirichlet sine boundary-value solution on $[0, L]$ taking values `a` at `x = 0` and `b` at
`x = L` (`\eqref{al:vertex_eigfunc_boundary}`, `main.tex` line 287). -/
noncomputable def edgeBoundarySin (L z a b x : ℝ) : ℝ :=
  (Real.sin (Real.sqrt z * L))⁻¹ *
    (a * Real.sin (Real.sqrt z * (L - x)) + b * Real.sin (Real.sqrt z * x))

/-- Definitional expansion of `edgeBoundarySin`. -/
theorem edgeBoundarySin_def (L z a b x : ℝ) :
    edgeBoundarySin L z a b x =
      (Real.sin (Real.sqrt z * L))⁻¹ *
        (a * Real.sin (Real.sqrt z * (L - x)) + b * Real.sin (Real.sqrt z * x)) :=
  rfl

/-- Left endpoint value `edgeBoundarySin L z a b 0 = a` when `sin(√z L) ≠ 0`. -/
theorem edgeBoundarySin_zero {L z : ℝ} (hsin : Real.sin (Real.sqrt z * L) ≠ 0) (a b : ℝ) :
    edgeBoundarySin L z a b 0 = a := by
  rw [edgeBoundarySin_def, sub_zero, mul_zero, Real.sin_zero, mul_zero, add_zero,
    mul_comm a, inv_mul_cancel_left₀ hsin]

/-- Right endpoint value `edgeBoundarySin L z a b L = b` when `sin(√z L) ≠ 0`. -/
theorem edgeBoundarySin_right {L z : ℝ} (hsin : Real.sin (Real.sqrt z * L) ≠ 0) (a b : ℝ) :
    edgeBoundarySin L z a b L = b := by
  rw [edgeBoundarySin_def, sub_self, mul_zero, Real.sin_zero, mul_zero, zero_add,
    mul_comm b, inv_mul_cancel_left₀ hsin]

/-- Classical first derivative of `edgeBoundarySin L z a b` at any `x : ℝ`. -/
theorem hasDerivAt_edgeBoundarySin (L z a b x : ℝ) :
    HasDerivAt (edgeBoundarySin L z a b)
      ((Real.sin (Real.sqrt z * L))⁻¹ * Real.sqrt z *
        (-a * Real.cos (Real.sqrt z * (L - x)) + b * Real.cos (Real.sqrt z * x))) x := by
  have h1 : HasDerivAt (fun t ↦ Real.sqrt z * (L - t)) (-Real.sqrt z) x := by
    simpa using ((hasDerivAt_const x L).sub (hasDerivAt_id x)).const_mul (Real.sqrt z)
  have h2 : HasDerivAt (fun t ↦ Real.sqrt z * t) (Real.sqrt z) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.sqrt z)
  have hs1 := (Real.hasDerivAt_sin (Real.sqrt z * (L - x))).comp x h1
  have hs2 := (Real.hasDerivAt_sin (Real.sqrt z * x)).comp x h2
  have hcomb := ((hs1.const_mul a).add (hs2.const_mul b)).const_mul (Real.sin (Real.sqrt z * L))⁻¹
  refine hcomb.congr_deriv ?_
  ring

/-- Pointwise formula for `deriv (edgeBoundarySin L z a b) x`. -/
theorem deriv_edgeBoundarySin_eq (L z a b x : ℝ) :
    deriv (edgeBoundarySin L z a b) x =
      (Real.sin (Real.sqrt z * L))⁻¹ * Real.sqrt z *
        (-a * Real.cos (Real.sqrt z * (L - x)) + b * Real.cos (Real.sqrt z * x)) :=
  (hasDerivAt_edgeBoundarySin L z a b x).deriv

/-- Classical second derivative of `edgeBoundarySin L z a b` for `0 ≤ z`, solving
`-y'' = z * y` everywhere on `ℝ`. -/
theorem hasDerivAt_deriv_edgeBoundarySin (L : ℝ) {z : ℝ} (hz : 0 ≤ z) (a b x : ℝ) :
    HasDerivAt (deriv (edgeBoundarySin L z a b)) (-z * edgeBoundarySin L z a b x) x := by
  have hfun : deriv (edgeBoundarySin L z a b) =
      fun t ↦ (Real.sin (Real.sqrt z * L))⁻¹ * Real.sqrt z *
        (-a * Real.cos (Real.sqrt z * (L - t)) + b * Real.cos (Real.sqrt z * t)) :=
    funext (deriv_edgeBoundarySin_eq L z a b)
  rw [hfun]
  have h1 : HasDerivAt (fun t ↦ Real.sqrt z * (L - t)) (-Real.sqrt z) x := by
    simpa using ((hasDerivAt_const x L).sub (hasDerivAt_id x)).const_mul (Real.sqrt z)
  have h2 : HasDerivAt (fun t ↦ Real.sqrt z * t) (Real.sqrt z) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.sqrt z)
  have hc1 := (Real.hasDerivAt_cos (Real.sqrt z * (L - x))).comp x h1
  have hc2 := (Real.hasDerivAt_cos (Real.sqrt z * x)).comp x h2
  have hcomb := ((hc1.const_mul (-a)).add (hc2.const_mul b)).const_mul
    ((Real.sin (Real.sqrt z * L))⁻¹ * Real.sqrt z)
  refine hcomb.congr_deriv ?_
  rw [edgeBoundarySin_def]
  have hsq : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt hz
  calc
    (Real.sin (Real.sqrt z * L))⁻¹ * Real.sqrt z *
        (-a * (-Real.sin (Real.sqrt z * (L - x)) * -Real.sqrt z) +
          b * (-Real.sin (Real.sqrt z * x) * Real.sqrt z))
      = -(Real.sqrt z * Real.sqrt z) * ((Real.sin (Real.sqrt z * L))⁻¹ *
          (a * Real.sin (Real.sqrt z * (L - x)) + b * Real.sin (Real.sqrt z * x))) := by ring
    _ = -z * ((Real.sin (Real.sqrt z * L))⁻¹ *
          (a * Real.sin (Real.sqrt z * (L - x)) + b * Real.sin (Real.sqrt z * x))) := by rw [hsq]

/-- Inward normal derivative at the left endpoint `x = 0`. -/
theorem deriv_edgeBoundarySin_zero (L z a b : ℝ) :
    deriv (edgeBoundarySin L z a b) 0 =
      (Real.sin (Real.sqrt z * L))⁻¹ * Real.sqrt z * (b - a * Real.cos (Real.sqrt z * L)) := by
  rw [deriv_edgeBoundarySin_eq, sub_zero, mul_zero, Real.cos_zero, mul_one]
  ring

/-- Inward normal derivative `-y'(L)` at the right endpoint `x = L`. -/
theorem neg_deriv_edgeBoundarySin_right (L z a b : ℝ) :
    -deriv (edgeBoundarySin L z a b) L =
      (Real.sin (Real.sqrt z * L))⁻¹ * Real.sqrt z * (a - b * Real.cos (Real.sqrt z * L)) := by
  rw [deriv_edgeBoundarySin_eq, sub_self, mul_zero, Real.cos_zero, mul_one]
  ring

private theorem contDiff_edgeBoundarySin (L z a b : ℝ) :
    ContDiff ℝ ⊤ (edgeBoundarySin L z a b) := by
  unfold edgeBoundarySin
  fun_prop

private lemma exists_edgeH2_of_contDiff {L : ℝ} (hL : 0 < L) {φ hd1 hd2 : ℝ → ℝ}
    (hcd : ContDiff ℝ ⊤ φ) (hd1_eq : deriv φ = hd1) (hd2_eq : iteratedDeriv 2 φ = hd2) :
    ∃ w : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2 2,
      (∀ x ∈ Icc 0 L, TauCeti.Wkp.intervalVal hL w x = φ x) ∧
      (∀ x ∈ Icc 0 L, TauCeti.Wkp.intervalDeriv hL w x = hd1 x) ∧
      (fun x ↦ TauCeti.Wkp.secondDeriv L w x) =ᵐ[volume.restrict (Ioo 0 L)] hd2 := by
  have hcd2 : ContDiff ℝ 2 φ := hcd.of_le le_top
  have hc0 : Continuous φ := hcd2.continuous
  have hc1 : Continuous hd1 := hd1_eq ▸ hcd2.continuous_deriv (by norm_num)
  have hc2 : Continuous hd2 := hd2_eq ▸ hcd2.continuous_iteratedDeriv 2 (by norm_num)
  have hmem : ∀ {f : ℝ → ℝ}, Continuous f → MemLp f 2 (volume.restrict (Ioo 0 L)) := fun hf ↦
    hf.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  obtain ⟨w, hw0, hw1, hw2⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hcd2.contDiffOn (hmem hc0)
    (hd1_eq.symm ▸ hmem hc1) (hd2_eq.symm ▸ hmem hc2)
  have hval_ae : (TauCeti.Wkp.intervalVal hL w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] φ :=
    (TauCeti.Wkp.value_ae_eq_intervalVal hL w).symm.trans hw0
  rw [restrict_Ioo_eq_restrict_Icc] at hval_ae
  have hval_eq : EqOn (TauCeti.Wkp.intervalVal hL w) φ (Icc 0 L) :=
    Measure.eqOn_Icc_of_ae_eq volume hL.ne hval_ae
      (TauCeti.Wkp.continuous_intervalVal hL w).continuousOn hc0.continuousOn
  have hder_ae : (TauCeti.Wkp.intervalDeriv hL w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] hd1 := by
    rw [← hd1_eq]
    exact (TauCeti.Wkp.gradient_ae_eq_intervalDeriv hL w).symm.trans hw1
  rw [restrict_Ioo_eq_restrict_Icc] at hder_ae
  have hder_eq : EqOn (TauCeti.Wkp.intervalDeriv hL w) hd1 (Icc 0 L) :=
    Measure.eqOn_Icc_of_ae_eq volume hL.ne hder_ae
      (TauCeti.Wkp.continuous_intervalDeriv hL w).continuousOn hc1.continuousOn
  refine ⟨w, hval_eq, hder_eq, ?_⟩
  rw [← hd2_eq]
  exact hw2

private lemma exists_edgeH2_of_edgeBoundarySin {L : ℝ} (hL : 0 < L) {z : ℝ} (hz : 0 ≤ z)
    (a b : ℝ) :
    ∃ w : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2 2,
      (∀ x ∈ Icc 0 L, TauCeti.Wkp.intervalVal hL w x = edgeBoundarySin L z a b x) ∧
      (∀ x ∈ Icc 0 L,
        TauCeti.Wkp.intervalDeriv hL w x = deriv (edgeBoundarySin L z a b) x) ∧
      (fun x ↦ -TauCeti.Wkp.secondDeriv L w x) =ᵐ[volume.restrict (Ioo 0 L)]
        fun x ↦ z * TauCeti.Wkp.intervalVal hL w x := by
  have hd2 : iteratedDeriv 2 (edgeBoundarySin L z a b) =
      fun t ↦ -z * edgeBoundarySin L z a b t := by
    ext t
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hasDerivAt_deriv_edgeBoundarySin L hz a b t).deriv
  obtain ⟨w, hw0, hw1, hw2⟩ :=
    exists_edgeH2_of_contDiff hL (contDiff_edgeBoundarySin L z a b) rfl hd2
  refine ⟨w, hw0, hw1, ?_⟩
  filter_upwards [hw2, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  rw [hx, hw0 x (Ioo_subset_Icc_self hxIoo)]
  ring

private lemma exists_edgeH2_sin_branch {L : ℝ} (hL : 0 < L) {z : ℝ} (hz : 0 ≤ z) (c : ℝ) :
    ∃ w : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2 2,
      (∀ x ∈ Icc 0 L, TauCeti.Wkp.intervalVal hL w x = c * Real.sin (Real.sqrt z * x)) ∧
      TauCeti.Wkp.intervalDeriv hL w 0 = c * Real.sqrt z ∧
      (fun x ↦ -TauCeti.Wkp.secondDeriv L w x) =ᵐ[volume.restrict (Ioo 0 L)]
        fun x ↦ z * TauCeti.Wkp.intervalVal hL w x := by
  let ψ : ℝ → ℝ := fun x ↦ c * Real.sin (Real.sqrt z * x)
  have hcd : ContDiff ℝ ⊤ ψ := by unfold ψ; fun_prop
  have hd_psi (x : ℝ) : HasDerivAt ψ (c * Real.sqrt z * Real.cos (Real.sqrt z * x)) x := by
    have h1 : HasDerivAt (fun t ↦ Real.sqrt z * t) (Real.sqrt z) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.sqrt z)
    simpa [ψ, mul_assoc, mul_left_comm, mul_comm] using
      ((Real.hasDerivAt_sin (Real.sqrt z * x)).comp x h1).const_mul c
  have hd1_eq : deriv ψ = fun x ↦ c * Real.sqrt z * Real.cos (Real.sqrt z * x) :=
    funext fun x ↦ (hd_psi x).deriv
  have hd2_eq : iteratedDeriv 2 ψ = fun x ↦ -z * ψ x := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_eq]
    have h1 : HasDerivAt (fun t ↦ Real.sqrt z * t) (Real.sqrt z) x := by
      simpa using (hasDerivAt_id x).const_mul (Real.sqrt z)
    have h2 := ((Real.hasDerivAt_cos (Real.sqrt z * x)).comp x h1).const_mul (c * Real.sqrt z)
    change deriv (fun y ↦ c * Real.sqrt z * (Real.cos ∘ (Real.sqrt z * ·)) y) x = _
    rw [h2.deriv]
    have hsq : Real.sqrt z * Real.sqrt z = z := Real.mul_self_sqrt hz
    calc
      c * Real.sqrt z * (-Real.sin (Real.sqrt z * x) * Real.sqrt z)
        = -(Real.sqrt z * Real.sqrt z) * (c * Real.sin (Real.sqrt z * x)) := by ring
      _ = -z * ψ x := by rw [hsq]
  obtain ⟨w, hw0, hw1, hw2⟩ := exists_edgeH2_of_contDiff hL hcd hd1_eq hd2_eq
  refine ⟨w, hw0, ?_, ?_⟩
  · rw [hw1 0 (left_mem_Icc.2 hL.le), mul_zero, Real.cos_zero, mul_one]
  · filter_upwards [hw2, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    rw [hx, hw0 x (Ioo_subset_Icc_self hxIoo)]
    ring

private lemma intervalVal_sub {L : ℝ} (hL : 0 < L)
    (u v : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2 2) (x : ℝ) :
    TauCeti.Wkp.intervalVal hL (u - v) x =
      TauCeti.Wkp.intervalVal hL u x - TauCeti.Wkp.intervalVal hL v x := by
  have h1 : (TauCeti.Wkp.lowerOrder 1 (u - v) :
      TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2) =
      (TauCeti.Wkp.lowerOrder 1 u : TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2) -
      (TauCeti.Wkp.lowerOrder 1 v : TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2) := by
    rw [← TauCeti.Wkp.lowerOrderL_apply 1 (u - v),
      ← TauCeti.Wkp.lowerOrderL_apply 1 u, ← TauCeti.Wkp.lowerOrderL_apply 1 v]
    exact map_sub (TauCeti.Wkp.lowerOrderL 1) u v
  have h2 := map_sub (TauCeti.W1p.intervalRepresentativeL hL)
    (TauCeti.Wkp.lowerOrder 1 u : TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2)
    (TauCeti.Wkp.lowerOrder 1 v : TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2)
  rw [TauCeti.Wkp.intervalVal_def, TauCeti.Wkp.intervalVal_def, TauCeti.Wkp.intervalVal_def]
  exact ((congrArg
    (fun f : TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2 ↦
      TauCeti.W1p.intervalRepresentativeL hL f (projIcc 0 L hL.le x)) h1).trans
    (DFunLike.congr_fun h2 (projIcc 0 L hL.le x))).trans (by rfl)

private lemma intervalVal_zero {L : ℝ} (hL : 0 < L) (x : ℝ) :
    TauCeti.Wkp.intervalVal hL 0 x = 0 := by
  rw [TauCeti.Wkp.intervalVal_def]
  have h1 : TauCeti.Wkp.lowerOrder 1
      (0 : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2 2) = 0 := by
    rw [← TauCeti.Wkp.lowerOrderL_apply 1 0]
    exact map_zero (TauCeti.Wkp.lowerOrderL 1)
  rw [h1]
  change TauCeti.W1p.intervalRepresentativeL hL
    (0 : TauCeti.W1p (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2)
    (projIcc 0 L hL.le x) = 0
  rw [map_zero, ContinuousMap.zero_apply]

private lemma secondDeriv_sub_ae (L : ℝ)
    (u v : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2 2) :
    (fun x ↦ TauCeti.Wkp.secondDeriv L (u - v) x) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ TauCeti.Wkp.secondDeriv L u x - TauCeti.Wkp.secondDeriv L v x := by
  have h1 : TauCeti.Wkp.iteratedGradient 1 (u - v) =
      TauCeti.Wkp.iteratedGradient 1 u - TauCeti.Wkp.iteratedGradient 1 v := by
    rw [← TauCeti.Wkp.iteratedGradientL_apply 1 (u - v),
      ← TauCeti.Wkp.iteratedGradientL_apply 1 u,
      ← TauCeti.Wkp.iteratedGradientL_apply 1 v]
    exact map_sub (TauCeti.Wkp.iteratedGradientL 1) u v
  filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.iteratedGradient 1 u)
    (TauCeti.Wkp.iteratedGradient 1 v)] with x hx
  rw [TauCeti.Wkp.secondDeriv_def, TauCeti.Wkp.secondDeriv_def, TauCeti.Wkp.secondDeriv_def,
    h1, hx, Pi.sub_apply]
  rfl

/-- **Uniqueness of the edge Dirichlet problem in $H^2(0, L)$**: if $y \in W^{2,2}(0, L)$ solves
$-y'' = z y$ almost everywhere on $(0, L)$ with $z \ge 0$ and $\sin(\sqrt{z} L) \neq 0$, then $y$
and $y'$ coincide everywhere on $[0, L]$ with `edgeBoundarySin L z (y 0) (y L)` and its
derivative. -/
theorem eq_edgeBoundarySin_of_schrodinger_eq {L : ℝ} (hL : 0 < L) {z : ℝ} (hz : 0 ≤ z)
    (hsin : Real.sin (Real.sqrt z * L) ≠ 0)
    {y : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo 0 L, isOpen_Ioo⟩ 2 2}
    (heq : (fun x ↦ -TauCeti.Wkp.secondDeriv L y x) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ z * TauCeti.Wkp.intervalVal hL y x) :
    (∀ x ∈ Icc 0 L,
      TauCeti.Wkp.intervalVal hL y x =
        edgeBoundarySin L z (TauCeti.Wkp.intervalVal hL y 0)
          (TauCeti.Wkp.intervalVal hL y L) x) ∧
    (∀ x ∈ Icc 0 L,
      TauCeti.Wkp.intervalDeriv hL y x =
        deriv (edgeBoundarySin L z (TauCeti.Wkp.intervalVal hL y 0)
          (TauCeti.Wkp.intervalVal hL y L)) x) := by
  have hz_pos : 0 < z := by
    refine lt_of_le_of_ne hz ?_
    rintro rfl
    simp at hsin
  have hsqrt_ne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz_pos).ne'
  set a := TauCeti.Wkp.intervalVal hL y 0
  set b := TauCeti.Wkp.intervalVal hL y L
  obtain ⟨w, hw_val, hw_der, hw_eq⟩ := exists_edgeH2_of_edgeBoundarySin hL hz a b
  let d := y - w
  have hd_eq : (fun x ↦ -TauCeti.Wkp.secondDeriv L d x) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ z * TauCeti.Wkp.intervalVal hL d x := by
    filter_upwards [heq, hw_eq, secondDeriv_sub_ae L y w] with x hx1 hx2 hsub
    rw [hsub, intervalVal_sub]
    linarith
  have hd_zero : TauCeti.Wkp.intervalVal hL d 0 = 0 := by
    rw [intervalVal_sub, hw_val 0 (left_mem_Icc.2 hL.le), edgeBoundarySin_zero hsin]
    exact sub_self a
  have hd_right : TauCeti.Wkp.intervalVal hL d L = 0 := by
    rw [intervalVal_sub, hw_val L (right_mem_Icc.2 hL.le), edgeBoundarySin_right hsin]
    exact sub_self b
  let c := TauCeti.Wkp.intervalDeriv hL d 0 / Real.sqrt z
  obtain ⟨w₀, hw₀_val, hw₀_der, hw₀_eq⟩ := exists_edgeH2_sin_branch hL hz c
  have hd₀_eq : (fun x ↦ -TauCeti.Wkp.secondDeriv L (d - w₀) x +
      (0 : Lp ℝ 2 (volume.restrict (Ioo 0 L))) x * TauCeti.Wkp.intervalVal hL (d - w₀) x)
      =ᵐ[volume.restrict (Ioo 0 L)] fun x ↦ z * TauCeti.Wkp.intervalVal hL (d - w₀) x := by
    filter_upwards [hd_eq, hw₀_eq, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 L)),
      secondDeriv_sub_ae L d w₀] with x hx1 hx2 h0 hsub
    rw [h0, Pi.zero_apply, zero_mul, add_zero, hsub, intervalVal_sub]
    linarith
  have hd₀_val0 : TauCeti.Wkp.intervalVal hL (d - w₀) 0 = 0 := by
    rw [intervalVal_sub, hd_zero, hw₀_val 0 (left_mem_Icc.2 hL.le), mul_zero, Real.sin_zero,
      mul_zero, sub_zero]
  have hd₀_der0 : TauCeti.Wkp.intervalDeriv hL (d - w₀) 0 = 0 := by
    have hder : TauCeti.Wkp.intervalDeriv hL (d - w₀) 0 =
        TauCeti.Wkp.intervalDeriv hL d 0 - TauCeti.Wkp.intervalDeriv hL w₀ 0 := by
      rw [TauCeti.Wkp.intervalDeriv_def, TauCeti.Wkp.intervalDeriv_def,
        TauCeti.Wkp.intervalDeriv_def, map_sub, ContinuousMap.coe_sub, Pi.sub_apply]
    rw [hder, hw₀_der]
    dsimp [c]
    rw [div_mul_cancel₀ _ hsqrt_ne, sub_self]
  have hd₀_zero : d - w₀ = 0 :=
    TauCeti.Wkp.eq_zero_of_schrodinger_cauchy_zero hL 0 z hd₀_eq hd₀_val0 hd₀_der0
  have hd_eq_w₀ : d = w₀ := sub_eq_zero.mp hd₀_zero
  have hc_zero : c = 0 := by
    have hLval := hw₀_val L (right_mem_Icc.2 hL.le)
    rw [← hd_eq_w₀, hd_right] at hLval
    exact (mul_eq_zero.mp hLval.symm).resolve_right hsin
  have hd_der0 : TauCeti.Wkp.intervalDeriv hL d 0 = 0 :=
    (div_eq_zero_iff.mp hc_zero).resolve_right hsqrt_ne
  have hd_eq_zero : d = 0 := by
    refine TauCeti.Wkp.eq_zero_of_schrodinger_cauchy_zero hL 0 z ?_ hd_zero hd_der0
    filter_upwards [hd_eq, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 L))] with x hx h0
    rw [h0, Pi.zero_apply, zero_mul, add_zero]
    exact hx
  have hy_eq_w : y = w := sub_eq_zero.mp hd_eq_zero
  exact ⟨fun x hx ↦ hy_eq_w ▸ hw_val x hx, fun x hx ↦ hy_eq_w ▸ hw_der x hx⟩

end EdgeBoundaryReconstruction

/-! ### 4. Theorem 2: Vertex-Reduced NEP Equivalence -/

section VertexNEPEquivalence

/-- Non-vertex resonance characterization (`main.tex` lines 258, 307–310): for $z \ge 0$ and
$L > 0$, $\sin(\sqrt{z} L) = 0$ if and only if $z = (k \pi / L)^2$ for some $k \in \mathbb{N}$. -/
theorem sin_sqrt_mul_eq_zero_iff {z L : ℝ} (hz : 0 ≤ z) (hL : 0 < L) :
    Real.sin (Real.sqrt z * L) = 0 ↔ ∃ k : ℕ, z = (k * Real.pi / L) ^ 2 := by
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hn_nonneg : 0 ≤ (n : ℝ) := by
      have hprod : 0 ≤ (n : ℝ) * Real.pi := hn ▸ mul_nonneg (Real.sqrt_nonneg z) hL.le
      exact nonneg_of_mul_nonneg_left hprod Real.pi_pos
    have hn_int : 0 ≤ n := Int.cast_nonneg_iff.mp hn_nonneg
    refine ⟨n.toNat, ?_⟩
    have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hn_int
    rw [hcast] at *
    have hsqrt : Real.sqrt z = (n : ℝ) * Real.pi / L := (eq_div_iff hL.ne').mpr hn.symm
    rw [← Real.sq_sqrt hz, hsqrt]
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ℤ), ?_⟩
    have hk_nonneg : 0 ≤ (k : ℝ) * Real.pi / L := by positivity
    rw [Real.sqrt_sq hk_nonneg, div_mul_cancel₀ _ hL.ne', Int.cast_natCast]

private noncomputable def incidHalfEdgeEquivNeighbor {V : Type*} (G : SimpleGraph V)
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
        (simpleGraphMetricGraph G ℓ hℓ).tgt e = w.1 then
      .outEdge e h.1
    else
      .inEdge e (by
        have hor := Sym2.eq_iff.mp (simpleGraphMetricGraph_endpoints G ℓ hℓ e)
        rcases hor with h1 | h2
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
      have hsrc : Γ.src ⟨s(v, Γ.tgt e), G.mem_edgeSet.mpr (he ▸ hadj)⟩ = v :=
        (congrArg Γ.src he_eq).trans he
      have htgt : Γ.tgt ⟨s(v, Γ.tgt e), G.mem_edgeSet.mpr (he ▸ hadj)⟩ = Γ.tgt e :=
        congrArg Γ.tgt he_eq
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true ⟨hsrc, htgt⟩)]
      congr 1
    | inEdge e he =>
      have hadj := simpleGraphMetricGraph_adj G ℓ hℓ e
      have hne : Γ.src e ≠ Γ.tgt e := G.ne_of_adj hadj
      have hsym : s(v, Γ.src e) = e.1 := by
        rw [← he, Sym2.eq_swap]
        exact simpleGraphMetricGraph_endpoints G ℓ hℓ e
      have he_eq : (⟨s(v, Γ.src e), G.mem_edgeSet.mpr (he ▸ hadj.symm)⟩ :
          { p : Sym2 V // p ∈ G.edgeSet }) = e :=
        Subtype.ext hsym
      have hnot : ¬ (Γ.src ⟨s(v, Γ.src e), G.mem_edgeSet.mpr (he ▸ hadj.symm)⟩ = v ∧
          Γ.tgt ⟨s(v, Γ.src e), G.mem_edgeSet.mpr (he ▸ hadj.symm)⟩ = Γ.src e) := by
        intro hc
        have hsrc : Γ.src e = v := (congrArg Γ.src he_eq).symm.trans hc.1
        exact hne (hsrc.trans he.symm)
      dsimp only
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
      congr 1
    | ray r _ => exact r.elim
  right_inv w := by
    classical
    dsimp only
    split_ifs with hc
    · exact Subtype.ext hc.2
    · apply Subtype.ext
      have hor := Sym2.eq_iff.mp
        (simpleGraphMetricGraph_endpoints G ℓ hℓ ⟨s(v, w.1), G.mem_edgeSet.mpr w.2⟩)
      rcases hor with h1 | h2
      · exact (hc h1).elim
      · exact h2.1

private lemma sum_halfEdgeNormalDerivL_eq_sqrt_mul_nepMatrix_mulVec
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) (hℓ : ∀ e, 0 < ℓ e)
    (z : ℝ) (Φ : V → ℝ) (U : (simpleGraphMetricGraph G ℓ hℓ).GraphH2)
    (hder : ∀ (e : { p : Sym2 V // p ∈ G.edgeSet }) (x : ℝ) (_ : x ∈ Icc 0 (ℓ e)),
      edgeH2Deriv U e x =
        deriv (edgeBoundarySin (ℓ e) z
          (Φ ((simpleGraphMetricGraph G ℓ hℓ).src e))
          (Φ ((simpleGraphMetricGraph G ℓ hℓ).tgt e))) x)
    (i : V) [Fintype ((simpleGraphMetricGraph G ℓ hℓ).IncidHalfEdge i)] :
    (∑ h : (simpleGraphMetricGraph G ℓ hℓ).IncidHalfEdge i,
      (simpleGraphMetricGraph G ℓ hℓ).halfEdgeNormalDerivL h U) =
      Real.sqrt z * (nepMatrix G ℓ z *ᵥ Φ) i := by
  classical
  rw [← Equiv.sum_comp (incidHalfEdgeEquivNeighbor G ℓ hℓ i).symm]
  have hnb : (∑ w : { w : V // G.Adj i w },
      (simpleGraphMetricGraph G ℓ hℓ).halfEdgeNormalDerivL
        ((incidHalfEdgeEquivNeighbor G ℓ hℓ i).symm w) U) =
      ∑ w ∈ (G.neighborFinset i).attach,
        (Real.sin (Real.sqrt z *
          ℓ ⟨s(i, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset i w.1).mp w.2)⟩))⁻¹ *
          (Real.sqrt z * (Φ w.1 - Real.cos (Real.sqrt z *
            ℓ ⟨s(i, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset i w.1).mp w.2)⟩) * Φ i)) := by
    let g : V → ℝ := fun w ↦
      if h : G.Adj i w then
        (Real.sin (Real.sqrt z * ℓ ⟨s(i, w), G.mem_edgeSet.mpr h⟩))⁻¹ *
          (Real.sqrt z * (Φ w - Real.cos (Real.sqrt z * ℓ ⟨s(i, w), G.mem_edgeSet.mpr h⟩) * Φ i))
      else 0
    have hattach : (∑ w ∈ (G.neighborFinset i).attach,
        (Real.sin (Real.sqrt z *
          ℓ ⟨s(i, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset i w.1).mp w.2)⟩))⁻¹ *
          (Real.sqrt z * (Φ w.1 - Real.cos (Real.sqrt z *
            ℓ ⟨s(i, w.1), G.mem_edgeSet.mpr ((G.mem_neighborFinset i w.1).mp w.2)⟩) * Φ i))) =
        ∑ w ∈ G.neighborFinset i, g w := by
      rw [← Finset.sum_attach (G.neighborFinset i) g]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hadj : G.Adj i w.1 := (G.mem_neighborFinset i w.1).mp w.2
      simp [g, hadj]
    rw [hattach, ← Finset.sum_coe_sort (G.neighborFinset i) g,
      ← Equiv.sum_comp (Equiv.subtypeEquivRight fun w ↦ G.mem_neighborFinset i w).symm
        (fun w : G.neighborFinset i ↦ g w)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have heq_val :
        (((Equiv.subtypeEquivRight fun u ↦ G.mem_neighborFinset i u).symm w :
          G.neighborFinset i) : V) = (w : V) := rfl
    rw [heq_val]
    dsimp only [incidHalfEdgeEquivNeighbor, Equiv.coe_fn_symm_mk, g]
    rw [dite_eq_left_of_eq_true (eq_true w.2)]
    let e : { p : Sym2 V // p ∈ G.edgeSet } := ⟨s(i, w.1), G.mem_edgeSet.mpr w.2⟩
    split_ifs with hc
    · rw [halfEdgeNormalDerivL_outEdge, hder e 0 (left_mem_Icc.2 (hℓ e).le),
        deriv_edgeBoundarySin_zero, hc.1, hc.2]
      ring
    · rw [halfEdgeNormalDerivL_inEdge, simpleGraphMetricGraph_edgeLen,
        hder e (ℓ e) (right_mem_Icc.2 (hℓ e).le), neg_deriv_edgeBoundarySin_right]
      have hor := Sym2.eq_iff.mp (simpleGraphMetricGraph_endpoints G ℓ hℓ e)
      rcases hor with h1 | h2
      · exact (hc h1).elim
      · rw [h2.1, h2.2]
        ring
  rw [hnb, nepMatrix_mulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  ring

/-- **Theorem 2 (`\label{th:NEP_vertex}`, `main.tex` lines 257–299)**: on a connected nontrivial
finite simple graph `G` with positive edge lengths `ℓ`, a real number $z \ge 0$ outside the
non-vertex Dirichlet spectrum $z \neq (k \pi / \ell_e)^2$ ($k \in \mathbb{N}$, $e \in E$) is a
Neumann–Kirchhoff eigenvalue of $\Gamma = \mathrm{simpleGraphMetricGraph}(G, \ell)$ if and only if
$\mathbf{H}(z)\Phi = 0$ has a nontrivial vertex vector $\Phi \neq 0$. -/
theorem isNKEigenvalue_iff_exists_nepMatrix_mulVec_eq_zero
    {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (ℓ : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) (hℓ : ∀ e, 0 < ℓ e)
    {z : ℝ} (hz : 0 ≤ z)
    (hnonv : ∀ (k : ℕ) (e : { p : Sym2 V // p ∈ G.edgeSet }), z ≠ (k * Real.pi / ℓ e) ^ 2) :
    IsNKEigenvalue (simpleGraphMetricGraph G ℓ hℓ) z ↔
      ∃ Φ : V → ℝ, Φ ≠ 0 ∧ nepMatrix G ℓ z *ᵥ Φ = 0 := by
  have hsin : ∀ e : { p : Sym2 V // p ∈ G.edgeSet }, Real.sin (Real.sqrt z * ℓ e) ≠ 0 := by
    intro e h0
    obtain ⟨k, hk⟩ := (sin_sqrt_mul_eq_zero_iff hz (hℓ e)).mp h0
    exact hnonv k e hk
  have hz_pos : 0 < z := by
    obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
    obtain ⟨p⟩ := hconn v₀ v₁
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ w _ hadj _ =>
      let e₀ : { p : Sym2 V // p ∈ G.edgeSet } := ⟨s(v₀, w), G.mem_edgeSet.mpr hadj⟩
      refine lt_of_le_of_ne hz ?_
      rintro rfl
      simpa using hsin e₀
  have hsqrt_ne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz_pos).ne'
  constructor
  · rintro ⟨U, hU, hact⟩
    let u := OperatorDomain.toFormDomain U
    let Φ : V → ℝ := fun v ↦ FormDomain.vertexVal u v
    have hedge_ode (e : { p : Sym2 V // p ∈ G.edgeSet }) :
        (fun x ↦ -TauCeti.Wkp.secondDeriv (ℓ e) (U.1 e) x) =ᵐ[volume.restrict (Ioo 0 (ℓ e))]
          fun x ↦ z * TauCeti.Wkp.intervalVal (hℓ e) (U.1 e) x := by
      have ha1 := OperatorDomain.schrodingerAction_ae_eq 0 U e
      rw [hact] at ha1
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
    have hrecon (e : { p : Sym2 V // p ∈ G.edgeSet }) :
        (∀ x ∈ Icc 0 (ℓ e),
          edgeH2Val U.1 e x = edgeBoundarySin (ℓ e) z
            (Φ ((simpleGraphMetricGraph G ℓ hℓ).src e))
            (Φ ((simpleGraphMetricGraph G ℓ hℓ).tgt e)) x) ∧
        (∀ x ∈ Icc 0 (ℓ e),
          edgeH2Deriv U.1 e x =
            deriv (edgeBoundarySin (ℓ e) z
              (Φ ((simpleGraphMetricGraph G ℓ hℓ).src e))
              (Φ ((simpleGraphMetricGraph G ℓ hℓ).tgt e))) x) := by
      have h0 : TauCeti.Wkp.intervalVal (hℓ e) (U.1 e) 0 =
          Φ ((simpleGraphMetricGraph G ℓ hℓ).src e) := by
        change edgeH2Val U.1 e 0 = FormDomain.vertexVal u ((simpleGraphMetricGraph G ℓ hℓ).src e)
        rw [OperatorDomain.edgeH2Val_eq_edgeRep, FormDomain.edgeRep_at_zero]
      have hL : TauCeti.Wkp.intervalVal (hℓ e) (U.1 e) (ℓ e) =
          Φ ((simpleGraphMetricGraph G ℓ hℓ).tgt e) := by
        change edgeH2Val U.1 e (ℓ e) =
          FormDomain.vertexVal u ((simpleGraphMetricGraph G ℓ hℓ).tgt e)
        rw [OperatorDomain.edgeH2Val_eq_edgeRep,
          ← simpleGraphMetricGraph_edgeLen G ℓ hℓ e, FormDomain.edgeRep_at_edgeLen]
      have hpair := eq_edgeBoundarySin_of_schrodinger_eq (hℓ e) hz (hsin e) (hedge_ode e)
      rw [h0, hL] at hpair
      exact hpair
    refine ⟨Φ, ?_, ?_⟩
    · intro hΦ0
      apply hU
      apply OperatorDomain.injective_toFormDomain
      apply FormDomain.injective_toL2
      rw [map_zero, map_zero]
      ext e
      have h0e : ((0 : (simpleGraphMetricGraph G ℓ hℓ).GraphL2) e : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo 0 (ℓ e))] 0 :=
        Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (ℓ e)))
      filter_upwards [FormDomain.toL2_ae_eq_edgeRep u e, h0e,
        ae_restrict_mem measurableSet_Ioo] with x hx h0 hxIoo
      rw [hx, ← OperatorDomain.edgeH2Val_eq_edgeRep,
        (hrecon e).1 x (Ioo_subset_Icc_self hxIoo), hΦ0, Pi.zero_apply, Pi.zero_apply,
        edgeBoundarySin_def, zero_mul, zero_mul, add_zero, mul_zero, h0, Pi.zero_apply]
    · ext i
      rw [Pi.zero_apply]
      let _ : Fintype ((simpleGraphMetricGraph G ℓ hℓ).IncidHalfEdge i) := Fintype.ofFinite _
      have hkirch := OperatorDomain.sum_halfEdgeNormalDerivL_eq U (Set.notMem_empty i)
      rw [Pi.zero_apply, zero_mul,
        sum_halfEdgeNormalDerivL_eq_sqrt_mul_nepMatrix_mulVec G ℓ hℓ z Φ U.1
          (fun e x hx ↦ (hrecon e).2 x hx) i] at hkirch
      exact (mul_eq_zero.mp hkirch).resolve_left hsqrt_ne
  · rintro ⟨Φ, hΦ0, hH⟩
    choose y hy_val hy_der hy_eq using fun e : { p : Sym2 V // p ∈ G.edgeSet } ↦
      exists_edgeH2_of_edgeBoundarySin (hℓ e) hz
        (Φ ((simpleGraphMetricGraph G ℓ hℓ).src e))
        (Φ ((simpleGraphMetricGraph G ℓ hℓ).tgt e))
    let U0 : (simpleGraphMetricGraph G ℓ hℓ).GraphH2 := WithLp.toLp 2 y
    have hU0_val (e : { p : Sym2 V // p ∈ G.edgeSet }) (x : ℝ) (hx : x ∈ Icc 0 (ℓ e)) :
        edgeH2Val U0 e x = edgeBoundarySin (ℓ e) z
          (Φ ((simpleGraphMetricGraph G ℓ hℓ).src e))
          (Φ ((simpleGraphMetricGraph G ℓ hℓ).tgt e)) x :=
      hy_val e x hx
    have hU0_der (e : { p : Sym2 V // p ∈ G.edgeSet }) (x : ℝ) (hx : x ∈ Icc 0 (ℓ e)) :
        edgeH2Deriv U0 e x =
          deriv (edgeBoundarySin (ℓ e) z
            (Φ ((simpleGraphMetricGraph G ℓ hℓ).src e))
            (Φ ((simpleGraphMetricGraph G ℓ hℓ).tgt e))) x :=
      hy_der e x hx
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
        have hlen : (simpleGraphMetricGraph G ℓ hℓ).edgeLen e = ℓ e := rfl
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
    have hU0_mem : U0 ∈ (simpleGraphMetricGraph G ℓ hℓ).operatorDomainSubmodule ∅ 0 := by
      rw [OperatorDomain.mem_operatorDomainSubmodule_iff]
      refine ⟨hform, fun i _ _ ↦ ?_⟩
      rw [Pi.zero_apply, zero_mul,
        sum_halfEdgeNormalDerivL_eq_sqrt_mul_nepMatrix_mulVec G ℓ hℓ z Φ U0 hU0_der i, hH,
        Pi.zero_apply, mul_zero]
    let U : (simpleGraphMetricGraph G ℓ hℓ).OperatorDomain ∅ 0 := ⟨U0, hU0_mem⟩
    refine ⟨U, ?_, ?_⟩
    · intro hU0_zero
      have hΦ_zero : Φ = 0 := by
        ext v₀
        rw [Pi.zero_apply]
        obtain ⟨v₁, v₂, h12⟩ := exists_pair_ne V
        have hex_ne : ∃ v' : V, v₀ ≠ v' := by
          by_cases hv : v₀ = v₁
          · exact ⟨v₂, hv ▸ h12⟩
          · exact ⟨v₁, hv⟩
        obtain ⟨v', hne⟩ := hex_ne
        obtain ⟨p⟩ := hconn v₀ v'
        cases p with
        | nil => exact (hne rfl).elim
        | @cons _ w _ hadj _ =>
          let e₀ : { p : Sym2 V // p ∈ G.edgeSet } := ⟨s(v₀, w), G.mem_edgeSet.mpr hadj⟩
          have hor := Sym2.eq_iff.mp (simpleGraphMetricGraph_endpoints G ℓ hℓ e₀)
          have hU0_eq : U0 = 0 := congrArg Subtype.val hU0_zero
          have hzero_val (x : ℝ) : edgeH2Val U0 e₀ x = 0 := by
            have h0 : U0 e₀ = 0 := by rw [hU0_eq]; rfl
            rw [edgeH2Val_def, h0]
            exact intervalVal_zero (hℓ e₀) x
          rcases hor with h1 | h2
          · have hv := hU0_val e₀ 0 (left_mem_Icc.2 (hℓ e₀).le)
            rw [hzero_val 0, edgeBoundarySin_zero (hsin e₀), h1.1] at hv
            exact hv.symm
          · have hv := hU0_val e₀ (ℓ e₀) (right_mem_Icc.2 (hℓ e₀).le)
            rw [hzero_val (ℓ e₀), edgeBoundarySin_right (hsin e₀), h2.2] at hv
            exact hv.symm
      exact hΦ0 hΦ_zero
    · ext e
      have h0e : ((0 : (simpleGraphMetricGraph G ℓ hℓ).GraphL2) e : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo 0 (ℓ e))] 0 :=
        Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 (ℓ e)))
      have hsmul_def : (z • OperatorDomain.toL2 U) e = z • OperatorDomain.toL2 U e := rfl
      filter_upwards [OperatorDomain.schrodingerAction_ae_eq 0 U e, hy_eq e, h0e,
        Lp.coeFn_smul z (OperatorDomain.toL2 U e),
        FormDomain.toL2_ae_eq_edgeRep (OperatorDomain.toFormDomain U) e] with x hx1 hx2 h0 hsmul hx3
      have hsec : edgeH2SecondDeriv U.1 e x = TauCeti.Wkp.secondDeriv (ℓ e) (y e) x := rfl
      have hval : edgeH2Val U.1 e x = TauCeti.Wkp.intervalVal (hℓ e) (y e) x := rfl
      rw [hx1, h0, Pi.zero_apply, zero_mul, add_zero, hsec, hx2, hsmul_def, hsmul, Pi.smul_apply,
        smul_eq_mul, OperatorDomain.toL2_eq, hx3, ← OperatorDomain.edgeH2Val_eq_edgeRep, hval]

/-- Determinant singularity characterization (`main.tex` line 314): outside the non-vertex
Dirichlet spectrum, `z ≥ 0` is a Neumann–Kirchhoff eigenvalue if and only if
$\det \mathbf{H}(z) = 0$. -/
theorem isNKEigenvalue_iff_det_nepMatrix_eq_zero
    {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (ℓ : { p : Sym2 V // p ∈ G.edgeSet } → ℝ) (hℓ : ∀ e, 0 < ℓ e)
    {z : ℝ} (hz : 0 ≤ z)
    (hnonv : ∀ (k : ℕ) (e : { p : Sym2 V // p ∈ G.edgeSet }), z ≠ (k * Real.pi / ℓ e) ^ 2) :
    IsNKEigenvalue (simpleGraphMetricGraph G ℓ hℓ) z ↔ (nepMatrix G ℓ z).det = 0 :=
  (isNKEigenvalue_iff_exists_nepMatrix_mulVec_eq_zero G hconn ℓ hℓ hz hnonv).trans
    Matrix.exists_mulVec_eq_zero_iff

end VertexNEPEquivalence

end Papers.arxiv_2312_09116
