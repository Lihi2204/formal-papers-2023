module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hafemann, Boris Vertman, "Extremals of
   determinants for Laplacians on discrete surfaces", arXiv:2312.01782,
   https://arxiv.org/abs/2312.01782. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01782.CotanVariations
public import Papers.arxiv_2312_01782.MatrixCalculus
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# General Resolvent-Constancy Stationary-Point Criteria

General spectral-determinant stationary-point criteria at equilateral discrete metrics under
resolvent constancy (Section 6, Remark `\ref{remark-constant}`) for Paul Hafemann and Boris
Vertman, *Extremals of determinants for Laplacians on discrete surfaces* (`arXiv:2312.01782`).

## Main declarations

* `eventually_notMem_finite_add`, `cotanLaplacian_eq_smul_add_smul_adjMatrix`
* `hasDerivAt_log_pseudoDet_cotanLaplacian_of_resolventConst`,
  `hasDerivAt_pseudoDet_cotanLaplacian_of_resolventConst`,
  `hasDerivAt_log_pseudoDet_normCotanLaplacian_of_resolventConst`,
  `hasDerivAt_pseudoDet_normCotanLaplacian_of_resolventConst`: stationary-point criteria for
  $\log \det' \Delta_{\mathrm{cot}}$, $\det' \Delta_{\mathrm{cot}}$,
  $\log \det' \Delta'_{\mathrm{cot}}$, and $\det' \Delta'_{\mathrm{cot}}$ when the resolvent
  $(\Delta_{\mathrm{cot}}(l(0)) + \delta I)^{-1}$ has constant diagonal and edge entries for
  frequently many small $\delta > 0$.
* `hasDerivAt_log_pseudoDet_cotanLaplacian_of_resolventConst_off_discrete`,
  `hasDerivAt_log_pseudoDet_normCotanLaplacian_of_resolventConst_off_discrete`: versions assuming
  resolvent constancy outside a discrete subset of `(0, ∞)`.

## Source correspondence (`HafVer-final.tex`)

* Section 6, Remark `\ref{remark-constant}`:
  `hasDerivAt_log_pseudoDet_cotanLaplacian_of_resolventConst`,
  `hasDerivAt_pseudoDet_cotanLaplacian_of_resolventConst`,
  `hasDerivAt_log_pseudoDet_normCotanLaplacian_of_resolventConst`,
  `hasDerivAt_pseudoDet_normCotanLaplacian_of_resolventConst`,
  `hasDerivAt_log_pseudoDet_cotanLaplacian_of_resolventConst_off_discrete`,
  `hasDerivAt_log_pseudoDet_normCotanLaplacian_of_resolventConst_off_discrete`.

## Formalization Notes

None for the statements in this module.
-/

public section

namespace Papers.arxiv_2312_01782

open Filter Set Topology
open scoped Matrix Matrix.Norms.Operator

/-! ### Resolvent Structure and Neighborhood Spectral Regularity -/

section ResolventAndNeighborhood

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma hasDerivAt_pi_iff {ι F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousSMul ℝ F] {d : ℝ → ι → F} {d' : ι → F} {t₀ : ℝ} :
    HasDerivAt d d' t₀ ↔ ∀ i, HasDerivAt (fun t ↦ d t i) (d' i) t₀ := by
  simp only [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS,
    ContinuousLinearMap.toSpanSingleton_apply]
  exact Asymptotics.isLittleOTVS_pi

private lemma eventually_nhdsGT_pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ :=
  eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ hδ ↦ hδ)

/-- For any finite set `S : Set ℝ` and real shift `a : ℝ`, `a + δ ∉ S` for all sufficiently small
`δ > 0`. -/
lemma eventually_notMem_finite_add {S : Set ℝ} (hS : S.Finite) (a : ℝ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, a + δ ∉ S := by
  have hfin : (((fun δ : ℝ ↦ a + δ) ⁻¹' S) \ {0}).Finite :=
    (hS.preimage (add_right_injective a).injOn).sdiff
  have hopen : IsOpen ((((fun δ : ℝ ↦ a + δ) ⁻¹' S) \ {0})ᶜ) := hfin.isClosed.isOpen_compl
  have hmem : (0 : ℝ) ∈ (((fun δ : ℝ ↦ a + δ) ⁻¹' S) \ {0})ᶜ := by simp
  refine (eventually_nhdsGT_pos.and (nhdsWithin_le_nhds (hopen.mem_nhds hmem))).mono ?_
  rintro δ ⟨hδ_pos, hcompl⟩ haδ
  exact hcompl ⟨haδ, ne_of_gt hδ_pos⟩

/-- At an equilateral discrete metric on a `d`-regular closed triangulated surface, the
unnormalized cotangent Laplacian equals
$d \cdot (2 / \sqrt{3}) I - (2 / \sqrt{3}) A(T_{\mathrm{graph}})$. -/
lemma cotanLaplacian_eq_smul_add_smul_adjMatrix
    (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ)
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T l f i = Real.pi / 3)
    {d : ℕ} (hdeg : ∀ i : V, T.graph.degree i = d) :
    cotanLaplacian T l =
      ((d : ℝ) * (2 / Real.sqrt 3)) • (1 : Matrix V V ℝ) +
        (-(2 / Real.sqrt 3)) • T.graph.adjMatrix ℝ := by
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, SimpleGraph.adjMatrix_apply]
  by_cases hij : i = j
  · subst hij
    have hirr : ¬ T.graph.Adj i i := T.graph.loopless.irrefl i
    simp only [Matrix.one_apply_eq, hirr, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero]
    rw [cotanLaplacian_apply_diag, show ∑ k : V, cotWeight T l i k =
        ∑ k ∈ T.graph.neighborFinset i, cotWeight T l i k from
      (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ cotWeight_eq_zero_of_notMem T l
        ((T.graph_adj_iff i k).not.mp ((SimpleGraph.mem_neighborFinset _ _ _).not.mp hk))).symm,
      Finset.sum_congr rfl fun k hk ↦ cotWeight_eq_of_all_angles_eq_pi_div_three T l hang
        ((T.graph_adj_iff i k).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hk)),
      Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hdeg i, nsmul_eq_mul]
  · rw [cotanLaplacian_apply_offDiag T l hij, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero,
      zero_add]
    split_ifs with hadj
    · rw [smul_eq_mul, mul_one,
        cotWeight_eq_of_all_angles_eq_pi_div_three T l hang ((T.graph_adj_iff i j).mp hadj)]
    · rw [smul_eq_mul, mul_zero,
        cotWeight_eq_zero_of_notMem T l ((T.graph_adj_iff i j).not.mp hadj), neg_zero]

private lemma eventually_isDiscreteMetric
    (T : DiscreteConformal.TriangulatedSurface V) (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0)) :
    ∀ᶠ ε : ℝ in 𝓝 0, IsDiscreteMetric T (l ε) := by
  let l' : ℝ → Sym2 V → ℝ := fun ε e ↦ if e ∈ T.edges then l ε e else 1
  have hcont : ContinuousAt l' 0 := continuousAt_pi.mpr fun e ↦ by
    by_cases he : e ∈ T.edges
    · simp only [l', he, ↓reduceIte]; exact (hl_diff e he).continuousAt
    · simp only [l', he, ↓reduceIte]; exact continuousAt_const
  have hl'0 : IsDiscreteMetric T (l' 0) := by
    rw [isDiscreteMetric_iff]
    refine ⟨fun e he ↦ by simp [l', he, hl0.edge_pos he],
      fun f hf i hi j hj k hk hij hjk hik ↦ ?_⟩
    simp only [l', T.edge_mem_of_face f hf i hi j hj hij,
      T.edge_mem_of_face f hf j hj k hk hjk, T.edge_mem_of_face f hf k hk i hi hik.symm, ↓reduceIte]
    exact hl0.tri_ineq hf hi hj hk hij hjk hik
  refine (hcont.eventually ((isOpen_isDiscreteMetric T).mem_nhds hl'0)).mono fun ε hε ↦ ?_
  rw [isDiscreteMetric_iff] at hε ⊢
  refine ⟨fun e he ↦ by simpa [l', he] using hε.1 e he,
    fun f hf i hi j hj k hk hij hjk hik ↦ ?_⟩
  have htri := hε.2 f hf i hi j hj k hk hij hjk hik
  simpa [l', T.edge_mem_of_face f hf i hi j hj hij,
    T.edge_mem_of_face f hf j hj k hk hjk, T.edge_mem_of_face f hf k hk i hi hik.symm] using htri

private lemma eventually_cotanLaplacian_posSemidef_and_rank
    (T : DiscreteConformal.TriangulatedSurface V) (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hw0 : ∀ i j : V, s(i, j) ∈ T.edges → 0 < cotWeight T (l 0) i j) :
    ∀ᶠ ε : ℝ in 𝓝 0,
      IsDiscreteMetric T (l ε) ∧ (∀ i : V, 0 < localArea T (l ε) i) ∧
        (cotanLaplacian T (l ε)).PosSemidef ∧
        (cotanLaplacian T (l ε)).rank = Fintype.card V - 1 := by
  have hmet := eventually_isDiscreteMetric T l hl_diff hl0
  have hpos_pair :
      ∀ i j : V, ∀ᶠ ε : ℝ in 𝓝 0, s(i, j) ∈ T.edges → 0 < cotWeight T (l ε) i j :=
    fun i j ↦ by
      by_cases hij : s(i, j) ∈ T.edges
      · exact ((differentiableAt_cotWeight T l hl_diff hl0 i j).continuousAt.eventually
          (lt_mem_nhds (hw0 i j hij))).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ absurd h hij
  have hpos_all :
      ∀ᶠ ε : ℝ in 𝓝 0, ∀ i j : V, s(i, j) ∈ T.edges → 0 < cotWeight T (l ε) i j :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hpos_pair i j
  refine (hmet.and hpos_all).mono fun ε ⟨hε_met, hε_pos⟩ ↦
    ⟨hε_met, fun i ↦ localArea_pos T hε_met i,
      cotanLaplacian_posSemidef T (l ε) (fun i j ↦ by
        by_cases hij : s(i, j) ∈ T.edges
        · exact (hε_pos i j hij).le
        · rw [cotWeight_eq_zero_of_notMem T (l ε) hij]),
      cotanLaplacian_rank_eq T (l ε) hε_pos⟩

private lemma hasDerivAt_cotanLaplacian_entrywise
    (T : DiscreteConformal.TriangulatedSurface V) (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0)) :
    HasDerivAt (fun ε ↦ cotanLaplacian T (l ε))
      (Matrix.of fun i j ↦ deriv (fun ε ↦ cotanLaplacian T (l ε) i j) 0) 0 := by
  refine hasDerivAt_matrix_of_entrywise fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hd : HasDerivAt (fun ε ↦ ∑ k : V, cotWeight T (l ε) i k)
        (∑ k : V, deriv (fun ε ↦ cotWeight T (l ε) i k) 0) 0 :=
      HasDerivAt.fun_sum fun k _ ↦
        (differentiableAt_cotWeight T l hl_diff hl0 i k).hasDerivAt
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦
      cotanLaplacian_apply_diag T (l ε) i)).congr_deriv ?_
    change ∑ k : V, deriv (fun ε ↦ cotWeight T (l ε) i k) 0 =
      deriv (fun ε ↦ cotanLaplacian T (l ε) i i) 0
    rw [← deriv_fun_sum fun k _ ↦ differentiableAt_cotWeight T l hl_diff hl0 i k]
    exact Filter.EventuallyEq.deriv_eq
      (Eventually.of_forall fun ε ↦ (cotanLaplacian_apply_diag T (l ε) i).symm)
  · have hd := (differentiableAt_cotWeight T l hl_diff hl0 i j).neg.hasDerivAt
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun ε ↦
      cotanLaplacian_apply_offDiag T (l ε) hij)).congr_deriv ?_
    change deriv (fun ε ↦ -cotWeight T (l ε) i j) 0 =
      deriv (fun ε ↦ cotanLaplacian T (l ε) i j) 0
    exact Filter.EventuallyEq.deriv_eq
      (Eventually.of_forall fun ε ↦ (cotanLaplacian_apply_offDiag T (l ε) hij).symm)

private lemma hasDerivAt_localArea_vec
    (T : DiscreteConformal.TriangulatedSurface V) (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0)) :
    HasDerivAt (fun ε (i : V) ↦ localArea T (l ε) i)
      (fun i ↦ deriv (fun ε ↦ localArea T (l ε) i) 0) 0 :=
  hasDerivAt_pi_iff.mpr fun i ↦ (differentiableAt_localArea T l hl_diff hl0 i).hasDerivAt

private lemma cotanLaplacian_deriv_entry_eq_zero_of_not_adj
    (T : DiscreteConformal.TriangulatedSurface V) (l : ℝ → Sym2 V → ℝ)
    {i j : V} (hij : i ≠ j) (hadj : ¬ T.graph.Adj i j) :
    deriv (fun ε ↦ cotanLaplacian T (l ε) i j) 0 = 0 := by
  have h0 : (fun ε ↦ cotanLaplacian T (l ε) i j) = fun _ ↦ 0 := funext fun ε ↦ by
    rw [cotanLaplacian_apply_offDiag T (l ε) hij,
      cotWeight_eq_zero_of_notMem T (l ε) ((T.graph_adj_iff i j).not.mp hadj), neg_zero]
  rw [h0, deriv_const]

private lemma normCotanLaplacian_deriv_entry_eq_zero_of_not_adj
    (T : DiscreteConformal.TriangulatedSurface V) (l : ℝ → Sym2 V → ℝ)
    {i j : V} (hij : i ≠ j) (hadj : ¬ T.graph.Adj i j) :
    deriv (fun ε ↦ normCotanLaplacian T (l ε) i j) 0 = 0 := by
  have h0 : (fun ε ↦ normCotanLaplacian T (l ε) i j) = fun _ ↦ 0 := funext fun ε ↦ by
    rw [normCotanLaplacian_apply, cotanLaplacian_apply_offDiag T (l ε) hij,
      cotWeight_eq_zero_of_notMem T (l ε) ((T.graph_adj_iff i j).not.mp hadj), neg_zero, mul_zero]
  rw [h0, deriv_const]

private lemma posDef_posSemidef_add_smul {W : Type*} [Finite W] [DecidableEq W]
    {M : Matrix W W ℝ} (hM : M.PosSemidef) {δ : ℝ} (hδ : 0 < δ) :
    (M + δ • (1 : Matrix W W ℝ)).PosDef := by
  cases nonempty_fintype W
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (hM.isHermitian.add (Matrix.isHermitian_one.smul (star_trivial δ))) fun x hx ↦ ?_
  have h1 : 0 ≤ star x ⬝ᵥ M *ᵥ x := hM.dotProduct_mulVec_nonneg x
  have h2 : 0 < δ * (star x ⬝ᵥ x) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact mul_pos hδ (Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
      ⟨i, Finset.mem_univ i, by simpa using mul_self_pos.mpr hi⟩)
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]
  exact add_pos_of_nonneg_of_pos h1 h2

private lemma inv_posSemidef_add_smul_isSymm {M : Matrix V V ℝ} (hM : M.PosSemidef)
    {δ : ℝ} (hδ : 0 < δ) : (M + δ • (1 : Matrix V V ℝ))⁻¹.IsSymm :=
  (posDef_posSemidef_add_smul hM hδ).inv.isHermitian.isSymm

private lemma hasDerivAt_pseudoDet_zero_of_hasDerivAt_log {f : ℝ → ℝ}
    (hf_ev : ∀ᶠ ε : ℝ in 𝓝 0, 0 < f ε)
    (hlog : HasDerivAt (fun ε ↦ Real.log (f ε)) 0 0) :
    HasDerivAt f 0 0 := by
  have hexp := (Real.hasDerivAt_exp (Real.log (f 0))).comp 0 hlog
  rw [mul_zero] at hexp
  exact hexp.congr_of_eventuallyEq (hf_ev.mono fun ε hε ↦ (Real.exp_log hε).symm)

private lemma degree_regular_of_resolventConst_at
    (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ)
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T l f i = Real.pi / 3)
    {δ x₀ x₁ : ℝ} (hδ : 0 < δ)
    (hx₀ : ∀ i : V, (cotanLaplacian T l + δ • (1 : Matrix V V ℝ))⁻¹ i i = x₀)
    (hx₁ : ∀ i j : V, T.graph.Adj i j →
      (cotanLaplacian T l + δ • (1 : Matrix V V ℝ))⁻¹ i j = x₁) :
    ∃ d : ℕ, ∀ i : V, T.graph.degree i = d := by
  have hpsd : (cotanLaplacian T l).PosSemidef :=
    cotanLaplacian_posSemidef T l fun i j ↦ by
      by_cases hij : s(i, j) ∈ T.edges
      · rw [cotWeight_eq_of_all_angles_eq_pi_div_three T l hang hij]; positivity
      · rw [cotWeight_eq_zero_of_notMem T l hij]
  let M : Matrix V V ℝ := cotanLaplacian T l + δ • (1 : Matrix V V ℝ)
  have hpd : M.PosDef := posDef_posSemidef_add_smul hpsd hδ
  have hinv_pd : M⁻¹.PosDef := hpd.inv
  obtain ⟨e₀, he₀⟩ := T.edges_nonempty
  induction e₀ using Sym2.ind with
  | _ u₀ v₀ =>
    have huv₀ : u₀ ≠ v₀ := T.ne_of_mem_edges he₀
    have hadj₀ : T.graph.Adj u₀ v₀ := (T.graph_adj_iff u₀ v₀).mpr he₀
    let z : V → ℝ := Pi.single u₀ 1 - Pi.single v₀ 1
    have hz_ne : z ≠ 0 := fun hz ↦ by
      have h := congrFun hz u₀
      simp [z, huv₀] at h
    have hz_pos : 0 < star z ⬝ᵥ (M⁻¹ *ᵥ z) := hinv_pd.dotProduct_mulVec_pos hz_ne
    have hx₀' : ∀ i : V, M⁻¹ i i = x₀ := hx₀
    have hx₁' : ∀ i j : V, T.graph.Adj i j → M⁻¹ i j = x₁ := hx₁
    have hz_eval : star z ⬝ᵥ (M⁻¹ *ᵥ z) = 2 * (x₀ - x₁) := by
      simp only [z, star_trivial, Matrix.mulVec_sub, Matrix.mulVec_single_one, sub_dotProduct,
        dotProduct_sub, single_dotProduct, one_mul, Matrix.col_apply]
      rw [hx₀' u₀, hx₀' v₀, hx₁' u₀ v₀ hadj₀, hx₁' v₀ u₀ hadj₀.symm]
      ring
    have hx_ne : x₀ - x₁ ≠ 0 := by linarith
    have hmul_one : M * M⁻¹ = 1 :=
      Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hpd.det_pos.ne')
    have hrow : ∀ i : V,
        (T.graph.degree i : ℝ) * (2 / Real.sqrt 3) * (x₀ - x₁) = 1 - δ * x₀ := fun i ↦ by
      have hi := congrFun (congrFun hmul_one i) i
      rw [Matrix.one_apply_eq, Matrix.mul_apply,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hi
      have hdiag_i : M i i = (T.graph.degree i : ℝ) * (2 / Real.sqrt 3) + δ := by
        simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one, cotanLaplacian_apply_diag]
        congr 1
        rw [show ∑ k : V, cotWeight T l i k =
            ∑ k ∈ T.graph.neighborFinset i, cotWeight T l i k from
          (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ cotWeight_eq_zero_of_notMem T l
            ((T.graph_adj_iff i k).not.mp ((SimpleGraph.mem_neighborFinset _ _ _).not.mp hk))).symm,
          Finset.sum_congr rfl fun k hk ↦ cotWeight_eq_of_all_angles_eq_pi_div_three T l hang
            ((T.graph_adj_iff i k).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hk)),
          Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
      have hoff_i : ∑ j ∈ Finset.univ.erase i, M i j * M⁻¹ j i =
          -(T.graph.degree i : ℝ) * (2 / Real.sqrt 3) * x₁ := by
        have hsub : ∑ j ∈ Finset.univ.erase i, M i j * M⁻¹ j i =
            ∑ j ∈ T.graph.neighborFinset i, M i j * M⁻¹ j i := by
          refine (Finset.sum_subset (fun j hj ↦ Finset.mem_erase.mpr
            ⟨(T.graph.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hj)).symm,
              Finset.mem_univ j⟩) fun j hj hnot ↦ ?_).symm
          have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hnadj : s(i, j) ∉ T.edges :=
            (T.graph_adj_iff i j).not.mp ((SimpleGraph.mem_neighborFinset _ _ _).not.mp hnot)
          have hMij : M i j = 0 := by
            simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hji,
              smul_eq_mul, mul_zero, add_zero, cotanLaplacian_apply_offDiag T l hji,
              cotWeight_eq_zero_of_notMem T l hnadj, neg_zero]
          rw [hMij, zero_mul]
        rw [hsub, Finset.sum_congr rfl fun j hj ↦ show M i j * M⁻¹ j i =
            -(2 / Real.sqrt 3) * x₁ from by
          have hadj : T.graph.Adj i j := (SimpleGraph.mem_neighborFinset _ _ _).mp hj
          have hji : i ≠ j := T.graph.ne_of_adj hadj
          have hMij : M i j = -(2 / Real.sqrt 3) := by
            simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hji,
              smul_eq_mul, mul_zero, add_zero, cotanLaplacian_apply_offDiag T l hji,
              cotWeight_eq_of_all_angles_eq_pi_div_three T l hang
                ((T.graph_adj_iff i j).mp hadj)]
          rw [hMij, hx₁' j i hadj.symm],
          Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
        ring
      rw [hdiag_i, hx₀' i, hoff_i] at hi
      linarith
    obtain ⟨v_base⟩ := T.nonempty
    refine ⟨T.graph.degree v_base, fun i ↦ ?_⟩
    have hc : (2 / Real.sqrt 3 : ℝ) * (x₀ - x₁) ≠ 0 := mul_ne_zero (by positivity) hx_ne
    have heq_r : (T.graph.degree i : ℝ) = (T.graph.degree v_base : ℝ) :=
      mul_right_cancel₀ hc (by linarith [hrow i, hrow v_base])
    exact Nat.cast_injective heq_r

/-- **Resolvent-constancy criterion (unnormalized cotangent Laplacian)**: if for frequently many
small $\delta > 0$ (for example, all $\delta > 0$ outside a discrete or countable set of
exceptional values), $(\Delta_{\mathrm{cot}}(l(0)) + \delta I)^{-1}$ has constant diagonal entries
and constant entries along edges of $T$, then
$\left.\frac{d}{d\varepsilon}\right|_0 \log \det' \Delta_{\mathrm{cot}}(l(\varepsilon)) = 0$. -/
theorem hasDerivAt_log_pseudoDet_cotanLaplacian_of_resolventConst
    (T : DiscreteConformal.TriangulatedSurface V) (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T (l 0) f i = Real.pi / 3)
    (hres : ∃ᶠ δ : ℝ in 𝓝[>] 0,
      ∃ x₀ x₁ : ℝ,
        (∀ i : V, (cotanLaplacian T (l 0) + δ • (1 : Matrix V V ℝ))⁻¹ i i = x₀) ∧
        (∀ i j : V, T.graph.Adj i j →
          (cotanLaplacian T (l 0) + δ • (1 : Matrix V V ℝ))⁻¹ i j = x₁)) :
    HasDerivAt (fun ε ↦ Real.log (pseudoDet (cotanLaplacian T (l ε)))) 0 0 := by
  have hw0 : ∀ i j : V, s(i, j) ∈ T.edges → 0 < cotWeight T (l 0) i j := fun i j hij ↦ by
    rw [cotWeight_eq_of_all_angles_eq_pi_div_three T (l 0) hang hij]; positivity
  have hev := eventually_cotanLaplacian_posSemidef_and_rank T l hl_diff hl0 hw0
  have hr : ∀ᶠ ε : ℝ in 𝓝 0,
      (cotanLaplacian T (l ε)).PosSemidef ∧ (cotanLaplacian T (l ε)).rank = Fintype.card V - 1 :=
    hev.mono fun _ h ↦ ⟨h.2.2.1, h.2.2.2⟩
  let L' : Matrix V V ℝ := Matrix.of fun i j ↦ deriv (fun ε ↦ cotanLaplacian T (l ε) i j) 0
  have hL_deriv : HasDerivAt (fun ε ↦ cotanLaplacian T (l ε)) L' 0 :=
    hasDerivAt_cotanLaplacian_entrywise T l hl_diff hl0
  obtain ⟨hlog_deriv, htend⟩ := hasDerivAt_log_pseudoDet hL_deriv hr
  have hL'_tr : L'.trace = 0 :=
    sum_entry_deriv_cotanLaplacian_diag_eq_zero T l hl_diff hl0 hang
  have hL'_off : (∑ i : V, ∑ j ∈ Finset.univ.erase i, L' i j) = 0 :=
    sum_entry_deriv_cotanLaplacian_offDiag_eq_zero T l hl_diff hl0 hang
  have hfreq0 : ∃ᶠ δ : ℝ in 𝓝[>] 0,
      Matrix.trace (L' * (cotanLaplacian T (l 0) + δ • 1)⁻¹) = 0 :=
    (hres.and_eventually eventually_nhdsGT_pos).mono fun δ ⟨⟨x₀, x₁, hx₀, hx₁⟩, hδ0⟩ ↦
      trace_mul_eq_zero_of_symm_right L' _
        (inv_posSemidef_add_smul_isSymm hev.self_of_nhds.2.2.1 hδ0)
        hL'_tr hL'_off x₀ x₁ hx₀ fun i j hij hne ↦ hx₁ i j (by_contra fun hn ↦
          hne (cotanLaplacian_deriv_entry_eq_zero_of_not_adj T l hij hn))
  have hval : deriv (fun t ↦ Real.log (pseudoDet (cotanLaplacian T (l t)))) 0 = 0 :=
    tendsto_nhds_unique_of_frequently_eq
      (htend.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))) tendsto_const_nhds hfreq0
  exact hlog_deriv.congr_deriv (hlog_deriv.deriv.symm.trans hval)

/-- Direct determinant form of `hasDerivAt_log_pseudoDet_cotanLaplacian_of_resolventConst`:
$\left.\frac{d}{d\varepsilon}\right|_0 \det' \Delta_{\mathrm{cot}}(l(\varepsilon)) = 0$. -/
theorem hasDerivAt_pseudoDet_cotanLaplacian_of_resolventConst
    (T : DiscreteConformal.TriangulatedSurface V) (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T (l 0) f i = Real.pi / 3)
    (hres : ∃ᶠ δ : ℝ in 𝓝[>] 0,
      ∃ x₀ x₁ : ℝ,
        (∀ i : V, (cotanLaplacian T (l 0) + δ • (1 : Matrix V V ℝ))⁻¹ i i = x₀) ∧
        (∀ i j : V, T.graph.Adj i j →
          (cotanLaplacian T (l 0) + δ • (1 : Matrix V V ℝ))⁻¹ i j = x₁)) :
    HasDerivAt (fun ε ↦ pseudoDet (cotanLaplacian T (l ε))) 0 0 := by
  have hw0 : ∀ i j : V, s(i, j) ∈ T.edges → 0 < cotWeight T (l 0) i j := fun i j hij ↦ by
    rw [cotWeight_eq_of_all_angles_eq_pi_div_three T (l 0) hang hij]; positivity
  have hev := eventually_cotanLaplacian_posSemidef_and_rank T l hl_diff hl0 hw0
  exact hasDerivAt_pseudoDet_zero_of_hasDerivAt_log
    (hev.mono fun _ h ↦ pseudoDet_pos_of_posSemidef h.2.2.1)
    (hasDerivAt_log_pseudoDet_cotanLaplacian_of_resolventConst T l hl_diff hl0 hang hres)

private lemma log_pseudoDet_normCotanLaplacian_eq
    (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ) :
    Real.log (pseudoDet (Matrix.diagonal (fun i ↦ (localArea T l i)⁻¹) * cotanLaplacian T l)) =
      Real.log (pseudoDet (normCotanLaplacian T l)) := by
  rw [← normCotanLaplacian_eq_diagonal_mul]

private lemma normCotanLaplacian_inv_eq_smul_cotanLaplacian_inv
    (T : DiscreteConformal.TriangulatedSurface V) (l : Sym2 V → ℝ)
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T l f i = Real.pi / 3)
    {A₀ : ℝ} (hA₀_pos : 0 < A₀) (hA₀_eq : ∀ i : V, localArea T l i = A₀)
    {δ : ℝ} (hδ : 0 < δ) :
    (normCotanLaplacian T l + δ • (1 : Matrix V V ℝ))⁻¹ =
      A₀ • (cotanLaplacian T l + (A₀ * δ) • (1 : Matrix V V ℝ))⁻¹ := by
  have hpsd : (cotanLaplacian T l).PosSemidef :=
    cotanLaplacian_posSemidef T l fun i j ↦ by
      by_cases hij : s(i, j) ∈ T.edges
      · rw [cotWeight_eq_of_all_angles_eq_pi_div_three T l hang hij]; positivity
      · rw [cotWeight_eq_zero_of_notMem T l hij]
  have hpd : (cotanLaplacian T l + (A₀ * δ) • (1 : Matrix V V ℝ)).PosDef :=
    posDef_posSemidef_add_smul hpsd (mul_pos hA₀_pos hδ)
  have hunit : IsUnit (cotanLaplacian T l + (A₀ * δ) • (1 : Matrix V V ℝ)).det :=
    isUnit_iff_ne_zero.mpr hpd.det_pos.ne'
  have hL_eq : normCotanLaplacian T l = A₀⁻¹ • cotanLaplacian T l := by
    ext i j
    rw [normCotanLaplacian_apply, hA₀_eq i, Matrix.smul_apply, smul_eq_mul]
  have hN0 : normCotanLaplacian T l + δ • (1 : Matrix V V ℝ) =
      A₀⁻¹ • (cotanLaplacian T l + (A₀ * δ) • (1 : Matrix V V ℝ)) := by
    rw [hL_eq, smul_add, smul_smul, inv_mul_cancel_left₀ hA₀_pos.ne']
  refine Matrix.inv_eq_right_inv ?_
  rw [hN0, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hA₀_pos.ne', one_smul]
  exact Matrix.mul_nonsing_inv _ hunit

/-- **Resolvent-constancy criterion (area-normalized cotangent Laplacian)**: if $l(\varepsilon)$
preserves total area to first order at `0`, and for frequently many small $\delta > 0$,
$(\Delta_{\mathrm{cot}}(l(0)) + \delta I)^{-1}$ has constant diagonal entries and constant entries
along edges of $T$, then
$\left.\frac{d}{d\varepsilon}\right|_0 \log \det' \Delta'_{\mathrm{cot}}(l(\varepsilon)) = 0$.
(Vertex-degree regularity and constancy of local vertex areas follow automatically from resolvent
constancy at any $\delta > 0$.) -/
theorem hasDerivAt_log_pseudoDet_normCotanLaplacian_of_resolventConst
    (T : DiscreteConformal.TriangulatedSurface V)
    (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T (l 0) f i = Real.pi / 3)
    (harea : deriv (fun ε ↦ totalArea T (l ε)) 0 = 0)
    (hres : ∃ᶠ δ : ℝ in 𝓝[>] 0,
      ∃ x₀ x₁ : ℝ,
        (∀ i : V, (cotanLaplacian T (l 0) + δ • (1 : Matrix V V ℝ))⁻¹ i i = x₀) ∧
        (∀ i j : V, T.graph.Adj i j →
          (cotanLaplacian T (l 0) + δ • (1 : Matrix V V ℝ))⁻¹ i j = x₁)) :
    HasDerivAt (fun ε ↦ Real.log (pseudoDet (normCotanLaplacian T (l ε)))) 0 0 := by
  obtain ⟨δ_wit, ⟨x₀_wit, x₁_wit, hx₀_wit, hx₁_wit⟩, hδ_wit⟩ :=
    (hres.and_eventually eventually_nhdsGT_pos).exists
  obtain ⟨d, hdeg⟩ :=
    degree_regular_of_resolventConst_at T (l 0) hang hδ_wit hx₀_wit hx₁_wit
  have hw0 : ∀ i j : V, s(i, j) ∈ T.edges → 0 < cotWeight T (l 0) i j := fun i j hij ↦ by
    rw [cotWeight_eq_of_all_angles_eq_pi_div_three T (l 0) hang hij]; positivity
  have hev := eventually_cotanLaplacian_posSemidef_and_rank T l hl_diff hl0 hw0
  obtain ⟨A₀, hA₀_pos, hA₀_eq⟩ :=
    localArea_const_eq_of_all_angles_eq_pi_div_three T (l 0) hl0 hang hdeg
  let d_fn : ℝ → V → ℝ := fun ε i ↦ localArea T (l ε) i
  let d' : V → ℝ := fun i ↦ deriv (fun ε ↦ localArea T (l ε) i) 0
  let L_fn : ℝ → Matrix V V ℝ := fun ε ↦ cotanLaplacian T (l ε)
  let L' : Matrix V V ℝ := Matrix.of fun i j ↦ deriv (fun ε ↦ cotanLaplacian T (l ε) i j) 0
  have hd_deriv : HasDerivAt d_fn d' 0 := hasDerivAt_localArea_vec T l hl_diff hl0
  have hL_deriv : HasDerivAt L_fn L' 0 := hasDerivAt_cotanLaplacian_entrywise T l hl_diff hl0
  have hr : ∀ᶠ ε : ℝ in 𝓝 0,
      (∀ i : V, 0 < d_fn ε i) ∧ (L_fn ε).PosSemidef ∧ (L_fn ε).rank = Fintype.card V - 1 :=
    hev.mono fun _ h ↦ ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  let N' : Matrix V V ℝ := Matrix.of fun i j ↦ deriv (fun ε ↦ normCotanLaplacian T (l ε) i j) 0
  have hN_entry : ∀ i j : V,
      HasDerivAt (fun t ↦ (Matrix.diagonal (fun k ↦ (d_fn t k)⁻¹) * L_fn t) i j) (N' i j) 0 := by
    intro i j
    have h1 := (differentiableAt_localArea T l hl_diff hl0 i).inv (localArea_pos T hl0 i).ne'
    have h2 : DifferentiableAt ℝ (fun ε ↦ cotanLaplacian T (l ε) i j) 0 := by
      simp only [cotanLaplacian_apply]
      split_ifs
      · exact DifferentiableAt.fun_sum fun k _ ↦ differentiableAt_cotWeight T l hl_diff hl0 i k
      · exact (differentiableAt_cotWeight T l hl_diff hl0 i j).neg
    refine ((h1.mul h2).hasDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun ε ↦ by simp [d_fn, L_fn])).congr_deriv ?_
    change deriv (fun ε ↦ (localArea T (l ε) i)⁻¹ * cotanLaplacian T (l ε) i j) 0 = N' i j
    simp only [N', Matrix.of_apply, normCotanLaplacian_apply]
  have hcongr_sqrt : Matrix.diagonal (fun i : V ↦ (Real.sqrt (d_fn 0 i))⁻¹) * L_fn 0 *
      Matrix.diagonal (fun i : V ↦ (Real.sqrt (d_fn 0 i))⁻¹) =
      normCotanLaplacian T (l 0) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [d_fn, L_fn, hA₀_eq i, hA₀_eq j]
    rw [mul_comm (Real.sqrt A₀)⁻¹ (cotanLaplacian T (l 0) i j), mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hA₀_pos.le, normCotanLaplacian_apply, hA₀_eq i, mul_comm]
  have hN0_eq : Matrix.diagonal (fun i ↦ (d_fn 0 i)⁻¹) * L_fn 0 = normCotanLaplacian T (l 0) :=
    (normCotanLaplacian_eq_diagonal_mul T (l 0)).symm
  have hN'_tr : N'.trace = 0 :=
    sum_entry_deriv_normCotanLaplacian_diag_eq_zero T hdeg l hl_diff hl0 hang harea
  have hN'_off : (∑ i : V, ∑ j ∈ Finset.univ.erase i, N' i j) = 0 :=
    sum_entry_deriv_normCotanLaplacian_offDiag_eq_zero T hdeg l hl_diff hl0 hang harea
  let N : ℝ → Matrix V V ℝ := fun t ↦ Matrix.diagonal (fun i ↦ (d_fn t i)⁻¹) * L_fn t
  have hN_deriv_eq : deriv N 0 = N' := by
    have hdiff : ∀ i j : V, DifferentiableAt ℝ (fun t ↦ N t i j) 0 :=
      fun i j ↦ (hN_entry i j).differentiableAt
    ext i j
    change deriv (fun t (i j : V) ↦ N t i j) 0 i j = N' i j
    rw [congrFun (congrFun (deriv_pi fun i' ↦ differentiableAt_pi.mpr fun j' ↦ hdiff i' j') i) j,
      congrFun (deriv_pi fun j' ↦ hdiff i j') j, (hN_entry i j).deriv]
  have hfreq_scaled : ∃ᶠ δ : ℝ in 𝓝[>] 0,
      0 < δ ∧ ∃ x₀ x₁ : ℝ,
        (∀ i : V, (cotanLaplacian T (l 0) + (A₀ * δ) • (1 : Matrix V V ℝ))⁻¹ i i = x₀) ∧
        (∀ i j : V, T.graph.Adj i j →
          (cotanLaplacian T (l 0) + (A₀ * δ) • (1 : Matrix V V ℝ))⁻¹ i j = x₁) := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [mem_nhdsWithin] at hU
    obtain ⟨O, hO_open, h0O, hOU⟩ := hU
    obtain ⟨r, hr_pos, hrO⟩ := Metric.isOpen_iff.mp hO_open 0 h0O
    have hIoo_mem : Set.Ioo (0 : ℝ) (A₀ * r) ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Set.Iio (A₀ * r), isOpen_Iio, mul_pos hA₀_pos hr_pos,
        fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
    obtain ⟨u, hu_Ioo, x₀, x₁, hx₀, hx₁⟩ := Filter.frequently_iff.mp hres hIoo_mem
    have hδ_pos : 0 < A₀⁻¹ * u := mul_pos (inv_pos.mpr hA₀_pos) hu_Ioo.1
    have hδ_lt : A₀⁻¹ * u < r := by
      calc A₀⁻¹ * u < A₀⁻¹ * (A₀ * r) := mul_lt_mul_of_pos_left hu_Ioo.2 (inv_pos.mpr hA₀_pos)
        _ = r := inv_mul_cancel_left₀ hA₀_pos.ne' r
    have hAu : A₀ * (A₀⁻¹ * u) = u := mul_inv_cancel_left₀ hA₀_pos.ne' u
    refine ⟨A₀⁻¹ * u, hOU ⟨hrO (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact hδ_lt), hδ_pos⟩, hδ_pos, x₀, x₁,
      fun i ↦ by rw [hAu]; exact hx₀ i,
      fun i j hadj ↦ by rw [hAu]; exact hx₁ i j hadj⟩
  have hfreq0 : ∃ᶠ δ : ℝ in 𝓝[>] 0, Matrix.trace (deriv N 0 * (N 0 + δ • 1)⁻¹) = 0 := by
    change ∃ᶠ δ : ℝ in 𝓝[>] 0,
      Matrix.trace (deriv N 0 * (Matrix.diagonal (fun i ↦ (d_fn 0 i)⁻¹) * L_fn 0 + δ • 1)⁻¹) = 0
    rw [hN0_eq, hN_deriv_eq]
    refine hfreq_scaled.mono fun δ ⟨hδ0, x₀, x₁, hx₀, hx₁⟩ ↦ ?_
    have hinv_symm : (normCotanLaplacian T (l 0) + δ • (1 : Matrix V V ℝ))⁻¹.IsSymm := by
      have hD := inv_posSemidef_add_smul_isSymm
        (posSemidef_diagHalfInv_mul (d := d_fn 0) hev.self_of_nhds.2.2.1) hδ0
      rwa [hcongr_sqrt] at hD
    have hinv_eq :=
      normCotanLaplacian_inv_eq_smul_cotanLaplacian_inv T (l 0) hang hA₀_pos hA₀_eq hδ0
    exact trace_mul_eq_zero_of_symm_right N' _ hinv_symm hN'_tr hN'_off
      (A₀ * x₀) (A₀ * x₁)
      (fun i ↦ by rw [hinv_eq, Matrix.smul_apply, smul_eq_mul, hx₀ i])
      fun i j hij hne ↦ by
        have hadj : T.graph.Adj i j :=
          by_contra fun hn ↦ hne (normCotanLaplacian_deriv_entry_eq_zero_of_not_adj T l hij hn)
        rw [hinv_eq, Matrix.smul_apply, smul_eq_mul, hx₁ i j hadj]
  have hdiff_log :=
    differentiableAt_log_pseudoDet_leftInvMul hd_deriv hL_deriv hr ⟨A₀, hA₀_pos, hA₀_eq⟩
  have htend :=
    tendsto_trace_mul_inv_add_smul_leftInvMul hd_deriv hL_deriv hr ⟨A₀, hA₀_pos, hA₀_eq⟩
  have hval := tendsto_nhds_unique_of_frequently_eq htend tendsto_const_nhds hfreq0
  exact (hdiff_log.hasDerivAt.congr_deriv hval).congr_of_eventuallyEq
    (Eventually.of_forall fun ε ↦ (log_pseudoDet_normCotanLaplacian_eq T (l ε)).symm)

/-- Direct determinant form of `hasDerivAt_log_pseudoDet_normCotanLaplacian_of_resolventConst`:
$\left.\frac{d}{d\varepsilon}\right|_0 \det' \Delta'_{\mathrm{cot}}(l(\varepsilon)) = 0$. -/
theorem hasDerivAt_pseudoDet_normCotanLaplacian_of_resolventConst
    (T : DiscreteConformal.TriangulatedSurface V)
    (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T (l 0) f i = Real.pi / 3)
    (harea : deriv (fun ε ↦ totalArea T (l ε)) 0 = 0)
    (hres : ∃ᶠ δ : ℝ in 𝓝[>] 0,
      ∃ x₀ x₁ : ℝ,
        (∀ i : V, (cotanLaplacian T (l 0) + δ • (1 : Matrix V V ℝ))⁻¹ i i = x₀) ∧
        (∀ i j : V, T.graph.Adj i j →
          (cotanLaplacian T (l 0) + δ • (1 : Matrix V V ℝ))⁻¹ i j = x₁)) :
    HasDerivAt (fun ε ↦ pseudoDet (normCotanLaplacian T (l ε))) 0 0 := by
  have hw0 : ∀ i j : V, s(i, j) ∈ T.edges → 0 < cotWeight T (l 0) i j := fun i j hij ↦ by
    rw [cotWeight_eq_of_all_angles_eq_pi_div_three T (l 0) hang hij]; positivity
  have hev := eventually_cotanLaplacian_posSemidef_and_rank T l hl_diff hl0 hw0
  have hpos_ev : ∀ᶠ ε : ℝ in 𝓝 0, 0 < pseudoDet (normCotanLaplacian T (l ε)) :=
    hev.mono fun ε h ↦ by
      rw [normCotanLaplacian_eq_diagonal_mul]
      exact pseudoDet_diagMul_pos h.2.1 h.2.2.1
  exact hasDerivAt_pseudoDet_zero_of_hasDerivAt_log hpos_ev
    (hasDerivAt_log_pseudoDet_normCotanLaplacian_of_resolventConst
      T l hl_diff hl0 hang harea hres)

private lemma frequently_nhdsGT_notMem_of_discrete
    (S : Set ↥(Set.Ioi (0 : ℝ))) [DiscreteTopology S] :
    ∃ᶠ δ : ℝ in 𝓝[>] 0, ∀ hδ : 0 < δ, (⟨δ, hδ⟩ : ↥(Set.Ioi (0 : ℝ))) ∉ S := by
  rw [Filter.frequently_iff]
  intro U hU
  rw [mem_nhdsWithin] at hU
  obtain ⟨O, hO_open, h0O, hOU⟩ := hU
  obtain ⟨r, hr_pos, hrO⟩ := Metric.isOpen_iff.mp hO_open 0 h0O
  by_contra! hall
  let x₀ : ℝ := r / 2
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₀_lt : x₀ < r := half_lt_self hr_pos
  let p₀ : ↥(Set.Ioi (0 : ℝ)) := ⟨x₀, hx₀_pos⟩
  have hp₀ : p₀ ∈ S := by
    have hU₀ : x₀ ∈ U := hOU ⟨hrO (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]
      exact hx₀_lt), hx₀_pos⟩
    obtain ⟨_, hS₀⟩ := hall x₀ hU₀
    exact hS₀
  obtain ⟨ε, hε_pos, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_discrete ({(⟨p₀, hp₀⟩ : S)} : Set S)) ⟨p₀, hp₀⟩ rfl
  let η : ℝ := min (ε / 2) (r / 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_lt_ε : η < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
  have hη_le_r : η ≤ r / 4 := min_le_right _ _
  let x₁ : ℝ := x₀ + η
  have hx₁_pos : 0 < x₁ := add_pos hx₀_pos hη_pos
  have hx₁_lt : x₁ < r := by change r / 2 + η < r; linarith
  let p₁ : ↥(Set.Ioi (0 : ℝ)) := ⟨x₁, hx₁_pos⟩
  have hp₁ : p₁ ∈ S := by
    have hU₁ : x₁ ∈ U := hOU ⟨hrO (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx₁_pos]
      exact hx₁_lt), hx₁_pos⟩
    obtain ⟨_, hS₁⟩ := hall x₁ hU₁
    exact hS₁
  have hdist : dist (⟨p₁, hp₁⟩ : S) ⟨p₀, hp₀⟩ < ε := by
    change |x₁ - x₀| < ε
    have hsub : x₁ - x₀ = η := by ring
    rw [hsub, abs_of_pos hη_pos]
    exact hη_lt_ε
  have heq := Set.mem_singleton_iff.mp (hball (Metric.mem_ball.mpr hdist))
  have hx_eq : x₁ = x₀ := congrArg (fun q : S ↦ (q.1.1 : ℝ)) heq
  linarith [show x₁ = x₀ + η from rfl]

/-- Resolvent-constancy criterion for $\log \det' \Delta_{\mathrm{cot}}$ when
$(\Delta_{\mathrm{cot}}(l(0)) + \delta I)^{-1}$ has constant diagonal and constant edge entries for
all $\delta > 0$ outside a discrete subset `S` of `(0, ∞)`. -/
theorem hasDerivAt_log_pseudoDet_cotanLaplacian_of_resolventConst_off_discrete
    (T : DiscreteConformal.TriangulatedSurface V) (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T (l 0) f i = Real.pi / 3)
    (S : Set ↥(Set.Ioi (0 : ℝ))) [DiscreteTopology S]
    (hres : ∀ (δ : ℝ) (hδ : 0 < δ), (⟨δ, hδ⟩ : ↥(Set.Ioi (0 : ℝ))) ∉ S →
      ∃ x₀ x₁ : ℝ,
        (∀ i : V, (cotanLaplacian T (l 0) + δ • (1 : Matrix V V ℝ))⁻¹ i i = x₀) ∧
        (∀ i j : V, T.graph.Adj i j →
          (cotanLaplacian T (l 0) + δ • (1 : Matrix V V ℝ))⁻¹ i j = x₁)) :
    HasDerivAt (fun ε ↦ Real.log (pseudoDet (cotanLaplacian T (l ε)))) 0 0 :=
  hasDerivAt_log_pseudoDet_cotanLaplacian_of_resolventConst T l hl_diff hl0 hang
    (((frequently_nhdsGT_notMem_of_discrete S).and_eventually eventually_nhdsGT_pos).mono
      fun δ ⟨hnot, hδ⟩ ↦ hres δ hδ (hnot hδ))

/-- Resolvent-constancy criterion for $\log \det' \Delta'_{\mathrm{cot}}$ when
$(\Delta_{\mathrm{cot}}(l(0)) + \delta I)^{-1}$ has constant diagonal and constant edge entries for
all $\delta > 0$ outside a discrete subset `S` of `(0, ∞)`. -/
theorem hasDerivAt_log_pseudoDet_normCotanLaplacian_of_resolventConst_off_discrete
    (T : DiscreteConformal.TriangulatedSurface V)
    (l : ℝ → Sym2 V → ℝ)
    (hl_diff : ∀ e ∈ T.edges, DifferentiableAt ℝ (fun ε ↦ l ε e) 0)
    (hl0 : IsDiscreteMetric T (l 0))
    (hang : ∀ f ∈ T.faces, ∀ i ∈ f, faceAngleAt T (l 0) f i = Real.pi / 3)
    (harea : deriv (fun ε ↦ totalArea T (l ε)) 0 = 0)
    (S : Set ↥(Set.Ioi (0 : ℝ))) [DiscreteTopology S]
    (hres : ∀ (δ : ℝ) (hδ : 0 < δ), (⟨δ, hδ⟩ : ↥(Set.Ioi (0 : ℝ))) ∉ S →
      ∃ x₀ x₁ : ℝ,
        (∀ i : V, (cotanLaplacian T (l 0) + δ • (1 : Matrix V V ℝ))⁻¹ i i = x₀) ∧
        (∀ i j : V, T.graph.Adj i j →
          (cotanLaplacian T (l 0) + δ • (1 : Matrix V V ℝ))⁻¹ i j = x₁)) :
    HasDerivAt (fun ε ↦ Real.log (pseudoDet (normCotanLaplacian T (l ε)))) 0 0 :=
  hasDerivAt_log_pseudoDet_normCotanLaplacian_of_resolventConst T l hl_diff hl0 hang harea
    (((frequently_nhdsGT_notMem_of_discrete S).and_eventually eventually_nhdsGT_pos).mono
      fun δ ⟨hnot, hδ⟩ ↦ hres δ hδ (hnot hδ))

end ResolventAndNeighborhood

end Papers.arxiv_2312_01782
