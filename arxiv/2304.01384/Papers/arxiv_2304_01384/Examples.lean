module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Budhiraja, Adam Waterbury, Pavlos
   Zoubouloglou, "Large deviations for empirical measures of self-interacting Markov chains",
   arXiv:2304.01384, https://arxiv.org/abs/2304.01384, DOI:
   https://doi.org/10.1016/j.spa.2025.104640. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2304_01384.AuxiliaryAndRemarks
public import Papers.arxiv_2304_01384.RateFunction

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Self-Interacting Markov Chains: Concrete Model Families and Rate Identifications

This module formalizes Section 8 of Amarjit Budhiraja, Adam Waterbury, and
Pavlos Zoubouloglou, *Large deviations for empirical measures of self-interacting Markov chains*
(`arXiv:2304.01384`), verifying the regularity hypotheses across five concrete families of
self-interacting Markov chains and identifying the dynamical rate function with the classical
Donsker–Varadhan static rate functional for state-homogeneous chains, under standard Lean axioms.

## Main declarations and source correspondence

- Section 8, Example 1 (`\label{ex:sec8example1}`, `main.tex`,
  lines 2735–2748): `constSimcKernel`, `matrixPosAdjacency`,
  `isRegularSelfInteractingModel_constSimcKernel`, `simcRate_constSimcKernel_eq_staticRate`.
- Section 8, Example 2 (`\label{ex:oldmodel}`, lines 2750–2760): `polyaUrnKernel`,
  `isStochasticMatrix_polyaUrnKernel`, `sum_product_pos_polyaUrnKernel`,
  `isRegularSelfInteractingModel_polyaUrnKernel`.
- Section 8, Example 3 (lines 2763–2773): `stateIndepUrnKernel`, `allOnesAdjacency`,
  `hasEmpiricalNondegeneracy_stateIndepUrnKernel`,
  `isRegularSelfInteractingModel_stateIndepUrnKernel`, `cycle3Matrix`,
  `not_block_decay_cycle3Matrix`.
- Section 8, Example 4 (`\eqref{eq:137nn}` and Personalized PageRank, lines 2774–2808):
  `genQsdKernel`, `isRegularSelfInteractingModel_genQsdKernel`, `webOutDegree`, `webLinkKernel`,
  `personalizedPageRankKernel`, `pprOptionMatrix`, `personalizedPageRankKernel_eq_genQsdKernel`,
  `isRegularSelfInteractingModel_personalizedPageRankKernel`.
- Section 8, Example 5 (`\label{ex:edgereinforced}`, `\eqref{eq:958nn}`, lines 2809–2846):
  `DirectedEdge`, `revEdge`, `symEdgeMass`, `edgeLineAdjacency`, `isIrreducible_edgeLineAdjacency`,
  `edgeReinforcedKernel`, `isRegularSelfInteractingModel_edgeReinforcedKernel`,
  `edgeFirstVertexMap`, `continuous_edgeFirstVertexMap`, `edgeFirstVertexMap_empiricalMeasure`.

## Formalization Notes

- In `arXiv:2304.01384` (`main.tex`, Section 8, Example 3, lines
  2768–2770), with $\alpha \doteq \inf_{x, y \in \Delta^o} \sum_{k=1}^d M^k(x, y) > 0$, the
  intermediate display claims $P(L^{k(d+1)}(x) = 0) \le (1 - \alpha) P(L^{kd}(x) = 0)$. Because
  $G(m)_{x, y} = (m M)_y$ averages rows of $M$ against the occupation measure $m$ rather than
  iterating $M$ along single trajectories, $\alpha$ can equal $1$ while the chain remains trapped
  on a proper subset of states over finite horizons: for the irreducible $3$-cycle `cycle3Matrix`
  on `Fin 3` started at $x_0 = 0$, $\alpha = 1$ so $1 - \alpha = 0$, whereas at $k = 1, d = 3$ and
  state $2$, $P(L^4(2) = 0) = 1 / 6 > 0 = (1 - \alpha) P(L^3(2) = 0)$
  (`not_block_decay_cycle3Matrix`). Nevertheless, `HasEmpiricalNondegeneracy` and
  `IsRegularSelfInteractingModel` hold unconditionally for every irreducible stochastic matrix $M$
  (`hasEmpiricalNondegeneracy_stateIndepUrnKernel`,
  `isRegularSelfInteractingModel_stateIndepUrnKernel`) by propagating positive occupation mass
  along paths of $M$ via harmonic series divergence $\sum_{n \ge n_0} M(u, v) / (n + 1) = \infty$.
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set TauCeti.Probability
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2304_01384

/-! ### 0. Shared Multi-Step Domination Helpers -/

section SharedDomination
private theorem exists_pos_of_sum_pos {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra! hall; exact h.not_ge (Finset.sum_nonpos hall)
private theorem list_take_prod_ge_mul_pow {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} (hA_nn : ∀ x y, 0 ≤ A x y) {c : ℝ} (hc_nn : 0 ≤ c) {K : ℕ}
    (F : Fin K → Matrix S S ℝ) (hF_nn : ∀ i x y, 0 ≤ F i x y)
    (hdom : ∀ i x y, c * A x y ≤ F i x y) :
    ∀ j ≤ K, ∀ x y : S, (c ^ j) * (A ^ j) x y ≤ (((List.ofFn F).take j).prod) x y
  | 0, _, _, _ => by simp
  | j + 1, hj, x, y => by
    have hj_lt : j < K := Nat.lt_of_succ_le hj
    have htake : (List.ofFn F).take (j + 1) = (List.ofFn F).take j ++ [F ⟨j, hj_lt⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hj_lt]), Option.toList_some]; simp
    rw [htake, List.prod_append, List.prod_singleton, pow_succ, pow_succ, Matrix.mul_apply,
      Matrix.mul_apply]
    have hprev_nn : ∀ a b, 0 ≤ (((List.ofFn F).take j).prod) a b := by
      clear hj hj_lt htake
      induction j with
      | zero => intro a b; by_cases h : a = b <;> simp [h]
      | succ r ihr =>
        intro a b; by_cases hr : r < K
        · have ht : (List.ofFn F).take (r + 1) = (List.ofFn F).take r ++ [F ⟨r, hr⟩] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hr]), Option.toList_some]
            simp
          rw [ht, List.prod_append, List.prod_singleton, Matrix.mul_apply]
          exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ihr a z) (hF_nn ⟨r, hr⟩ z b)
        · have hge : K ≤ r := not_lt.mp hr
          rw [List.take_of_length_le (by simp [Nat.le_succ_of_le hge])]
          rw [List.take_of_length_le (by simp [hge])] at ihr; exact ihr a b
    calc (c ^ j * c) * ∑ z : S, (A ^ j) x z * A z y
        = ∑ z : S, ((c ^ j) * (A ^ j) x z) * (c * A z y) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ z : S, (((List.ofFn F).take j).prod) x z * F ⟨j, hj_lt⟩ z y :=
          Finset.sum_le_sum fun z _ ↦ mul_le_mul
            (list_take_prod_ge_mul_pow hA_nn hc_nn F hF_nn hdom j hj_lt.le x z)
            (hdom ⟨j, hj_lt⟩ z y) (mul_nonneg hc_nn (hA_nn z y)) (hprev_nn x z)
private theorem sum_product_pos_of_dom_adjacency {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {A : Matrix S S ℝ} (hA_adj : IsAdjacencyMatrix A)
    (hA_irr : A.IsIrreducible) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hdom : ∀ m x y, δ₀ * A x y ≤ G m x y)
    (m : Fin (Fintype.card S) → ProbabilityMeasure S) (x y : S) :
    0 < (∑ j ∈ Finset.Icc 1 (Fintype.card S),
      ((List.ofFn (fun i : Fin (Fintype.card S) ↦ G (m i))).take j).prod) x y := by
  have hA_sum := sum_pow_pos_of_isIrreducible hA_irr x y; rw [Matrix.sum_apply] at hA_sum ⊢
  obtain ⟨j, hj_mem, hj_pos⟩ := exists_pos_of_sum_pos hA_sum
  refine Finset.sum_pos' (fun k hk ↦ ?_) ⟨j, hj_mem, ?_⟩
  · exact (mul_nonneg (pow_nonneg hδ₀.le k) (Matrix.pow_apply_nonneg hA_adj.nonneg k x y)).trans
      (list_take_prod_ge_mul_pow hA_adj.nonneg hδ₀.le _ (fun i a b ↦ (hG (m i)).nonneg a b)
        (fun i a b ↦ hdom (m i) a b) k (Finset.mem_Icc.mp hk).2 x y)
  · exact lt_of_lt_of_le (mul_pos (pow_pos hδ₀ j) hj_pos)
      (list_take_prod_ge_mul_pow hA_adj.nonneg hδ₀.le _ (fun i a b ↦ (hG (m i)).nonneg a b)
        (fun i a b ↦ hdom (m i) a b) j (Finset.mem_Icc.mp hj_mem).2 x y)
private theorem isRegularSelfInteractingModel_of_dom_adjacency {S Ω : Type*} [Fintype S]
    [Nonempty S] [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace Ω] {G : ProbabilityMeasure S → Matrix S S ℝ}
    (hG : ∀ m, IsStochasticMatrix (G m)) {A : Matrix S S ℝ} (hA_adj : IsAdjacencyMatrix A)
    (hA_irr : A.IsIrreducible) (hA_comp : IsCompatibleAdjacency G A) (hAff : IsKernelAffine G)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hdom : ∀ m x y, δ₀ * A x y ≤ G m x y) {x₀ : S} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S} (hX : IsSelfInteractingChain G x₀ P X) :
    IsRegularSelfInteractingModel G A x₀ P X := by
  classical
  have hLip : IsKernelLipschitz G := hAff.isKernelLipschitz hG
  have hcomm : HasCommunicationStructure G A := ⟨hA_adj, hA_irr, hA_comp, δ₀, hδ₀,
    fun x y hxy m ↦ by
      have h1 : A x y = 1 := hxy
      calc δ₀ * minProbMass m ≤ δ₀ * 1 := mul_le_mul_of_nonneg_left (minProbMass_le_one m) hδ₀.le
        _ = δ₀ * A x y := by rw [h1]
        _ ≤ G m x y := hdom m x y⟩
  have hG_irr : ∀ m, (G m).IsIrreducible := fun m ↦
    isIrreducible_of_pos_imp_pos hA_irr (hG m).nonneg fun x y hpos ↦
      lt_of_lt_of_le (mul_pos hδ₀ hpos) (hdom m x y)
  obtain ⟨hfix, hnondeg⟩ := remark_brouwer_positiveFixedPoint_and_nondegeneracy hG hLip hG_irr hX
    Fintype.card_pos (sum_product_pos_of_dom_adjacency hG hA_adj hA_irr hδ₀ hdom)
  exact ⟨hG, hX, hAff, hcomm, hfix, hnondeg⟩
end SharedDomination

/-! ### 1. Constant Irreducible Kernel and Donsker–Varadhan Rate Identification -/

section ConstantKernel
/-- Constant self-interacting kernel map $G(m) = P_0$ of a transition matrix $P_0$. -/
abbrev constSimcKernel {S : Type*} [MeasurableSpace S] (P₀ : Matrix S S ℝ) :
    ProbabilityMeasure S → Matrix S S ℝ := fun _ ↦ P₀
theorem constSimcKernel_apply {S : Type*} [MeasurableSpace S] (P₀ : Matrix S S ℝ)
    (m : ProbabilityMeasure S) : constSimcKernel P₀ m = P₀ := rfl
/-- Positivity-indicator adjacency matrix $A(x, y) = \mathbf{1}_{\{P_0(x, y) > 0\}}$ of $P_0$. -/
noncomputable def matrixPosAdjacency {S : Type*} (P₀ : Matrix S S ℝ) : Matrix S S ℝ :=
  Matrix.of fun x y ↦ if 0 < P₀ x y then 1 else 0
@[simp] theorem matrixPosAdjacency_apply {S : Type*} (P₀ : Matrix S S ℝ) (x y : S) :
    matrixPosAdjacency P₀ x y = if 0 < P₀ x y then 1 else 0 := rfl
theorem isAdjacencyMatrix_matrixPosAdjacency {S : Type*} (P₀ : Matrix S S ℝ) :
    IsAdjacencyMatrix (matrixPosAdjacency P₀) := fun x y ↦ by
  simp only [matrixPosAdjacency_apply]; split_ifs <;> simp
theorem isCompatibleAdjacency_constSimcKernel {S : Type*} [Fintype S] [MeasurableSpace S]
    {P₀ : Matrix S S ℝ} (hP₀ : IsStochasticMatrix P₀) :
    IsCompatibleAdjacency (constSimcKernel P₀) (matrixPosAdjacency P₀) :=
  ⟨isAdjacencyMatrix_matrixPosAdjacency P₀, fun x y h0 _ ↦ by
    simp only [matrixPosAdjacency_apply, ite_eq_right_iff, one_ne_zero, imp_false, not_lt] at h0
    exact le_antisymm h0 (hP₀.nonneg x y)⟩
/-- Every self-interacting Markov chain with constant irreducible stochastic transition matrix
$G(m) = P_0$ satisfies `IsRegularSelfInteractingModel` with `matrixPosAdjacency P₀`. -/
theorem isRegularSelfInteractingModel_constSimcKernel {S Ω : Type*} [Fintype S] [Nonempty S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace Ω] {P₀ : Matrix S S ℝ} (hP₀ : IsStochasticMatrix P₀)
    (hirr : P₀.IsIrreducible) {x₀ : S} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain (constSimcKernel P₀) x₀ P X) :
    IsRegularSelfInteractingModel (constSimcKernel P₀) (matrixPosAdjacency P₀) x₀ P X := by
  classical
  have hA_adj := isAdjacencyMatrix_matrixPosAdjacency P₀
  have hA_irr : (matrixPosAdjacency P₀).IsIrreducible :=
    isIrreducible_of_pos_imp_pos hirr hA_adj.nonneg fun x y hpos ↦ by
      rw [matrixPosAdjacency_apply, ite_eq_left_iff.mpr fun h ↦ absurd hpos h]; exact zero_lt_one
  let hfin := (posSupport (matrixPosAdjacency P₀)).toFinite; let suppFin := hfin.toFinset
  have hsupp_ne : suppFin.Nonempty := by
    let x₁ := Classical.arbitrary S; obtain ⟨y₁, hy₁⟩ := exists_row_pos_of_isIrreducible hA_irr x₁
    exact ⟨(x₁, y₁), hfin.mem_toFinset.mpr ((hA_adj x₁ y₁).resolve_left fun h0 ↦ by linarith)⟩
  let δ₀ : ℝ := suppFin.inf' hsupp_ne (fun p ↦ P₀ p.1 p.2)
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun p hp ↦ by
    have hmem : matrixPosAdjacency P₀ p.1 p.2 = 1 := hfin.mem_toFinset.mp hp
    simpa only [matrixPosAdjacency_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
      using hmem
  refine isRegularSelfInteractingModel_of_dom_adjacency (fun _ ↦ hP₀) hA_adj hA_irr
    (isCompatibleAdjacency_constSimcKernel hP₀)
    (fun κ _ _ _ _ ↦ by ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring)
    hδ₀_pos (fun _ x y ↦ ?_) hX
  rcases hA_adj x y with h0 | h1
  · rw [h0, mul_zero]; exact hP₀.nonneg x y
  · rw [h1, mul_one]; have hmem : (x, y) ∈ posSupport (matrixPosAdjacency P₀) := h1
    exact Finset.inf'_le (fun p : S × S ↦ P₀ p.1 p.2) (hfin.mem_toFinset.mpr hmem)
/-- Canonical path-space instantiation of `IsRegularSelfInteractingModel` for `constSimcKernel`. -/
theorem isRegularSelfInteractingModel_constSimcKernel_canonical {S : Type*} [Fintype S]
    [Nonempty S] [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    {P₀ : Matrix S S ℝ} (hP₀ : IsStochasticMatrix P₀) (hirr : P₀.IsIrreducible) (x₀ : S) :
    IsRegularSelfInteractingModel (constSimcKernel P₀) (matrixPosAdjacency P₀) x₀
      (simcCanonicalLaw (constSimcKernel P₀) (fun _ ↦ hP₀) x₀) (fun n ω ↦ ω n) :=
  isRegularSelfInteractingModel_constSimcKernel hP₀ hirr
    (isSelfInteractingChain_canonical (constSimcKernel P₀) (fun _ ↦ hP₀) x₀)
private theorem klDiv_probMeasure_eq_sum_ofReal_klFun {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {ν μ : ProbabilityMeasure α}
    (hac : ∀ x : α, probMass μ x = 0 → probMass ν x = 0) :
    klDiv (ν : Measure α) (μ : Measure α) =
      ∑ x : α, ENNReal.ofReal (probMass μ x * klFun (probMass ν x / probMass μ x)) := by
  rw [klDiv_probMeasure_eq_ofReal_sum hac]
  have hterm : ∀ x : α, probMass μ x * klFun (probMass ν x / probMass μ x) =
      probMass ν x * Real.log (probMass ν x / probMass μ x) + probMass μ x - probMass ν x :=
    fun x ↦ by
      by_cases hμx : probMass μ x = 0
      · simp [hμx, hac x hμx]
      · rw [klFun_apply]; field_simp [hμx]
  have hsum_eq : ∑ x : α, probMass ν x * Real.log (probMass ν x / probMass μ x) =
      ∑ x : α, probMass μ x * klFun (probMass ν x / probMass μ x) := by
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_probMass]; ring
  rw [hsum_eq, ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (probMass_nonneg μ x)
    (klFun_nonneg (div_nonneg (probMass_nonneg ν x) (probMass_nonneg μ x)))]
private theorem integrableOn_exp_neg_Ici_zero :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Set.Ici 0) := by
  rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]; exact integrableOn_exp_neg_Ioi 0
private theorem lintegral_finsetSum_meas {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]; rw [lintegral_add_left (hf i (Finset.mem_insert_self i t)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]
private theorem klFun_coord_jensen_le {u v : ℝ → ℝ} (hu_meas : Measurable u)
    (hv_meas : Measurable v) (hu_nn : ∀ s, 0 ≤ u s) (hv_nn : ∀ s, 0 ≤ v s) {B : ℝ} (hB : 0 ≤ B)
    (huv_le : ∀ s, u s ≤ B * v s) {vBar : ℝ} (hvBar_pos : 0 < vBar)
    (hv_int : ∫ s in Set.Ici (0 : ℝ), Real.exp (-s) * v s = vBar)
    (hint_v : IntegrableOn (fun s ↦ Real.exp (-s) * v s) (Set.Ici 0)) :
    ENNReal.ofReal (vBar * klFun ((∫ s in Set.Ici (0 : ℝ), Real.exp (-s) * u s) / vBar)) ≤
      ∫⁻ s in Set.Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-s) * (v s * klFun (u s / v s))) := by
  let g : ℝ → ℝ := fun s ↦ u s / v s; have hg_meas : Measurable g := hu_meas.div hv_meas
  have hg_nn : ∀ s, 0 ≤ g s := fun s ↦ div_nonneg (hu_nn s) (hv_nn s)
  have hg_le : ∀ s, g s ≤ B := fun s ↦ by
    by_cases hvs : v s = 0
    · simp [g, hvs, hB]
    · exact (div_le_iff₀ (lt_of_le_of_ne (hv_nn s) (Ne.symm hvs))).mpr (huv_le s)
  have hvg_eq : ∀ s, v s * g s = u s := fun s ↦ by
    by_cases hvs : v s = 0
    · simp [g, hvs, le_antisymm (by simpa [hvs] using huv_le s) (hu_nn s)]
    · exact mul_div_cancel₀ (u s) hvs
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).exists_bound_of_continuousOn
    continuous_klFun.continuousOn
  let C_kl : ℝ := max C₀ 0
  have hC_kl : ∀ s, ‖klFun (g s)‖ ≤ C_kl := fun s ↦
    (hC₀ (g s) ⟨hg_nn s, hg_le s⟩).trans (le_max_left C₀ 0)
  let d : ℝ → ℝ := fun s ↦ Real.exp (-s) * v s / vBar
  have hd_meas : Measurable d :=
    (((Real.continuous_exp.comp continuous_neg).measurable.mul hv_meas)).div_const vBar
  have hd_nn : ∀ s, 0 ≤ d s := fun s ↦
    div_nonneg (mul_nonneg (Real.exp_pos (-s)).le (hv_nn s)) hvBar_pos.le
  have hd_int : IntegrableOn d (Set.Ici 0) := hint_v.div_const vBar
  let μ₀ : Measure ℝ := volume.restrict (Set.Ici (0 : ℝ))
  let fd : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (d s)
  have hfd_meas : Measurable fd := ENNReal.measurable_ofReal.comp hd_meas
  have hfd_lt : ∀ᵐ s ∂μ₀, fd s < ∞ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  let ρ : Measure ℝ := μ₀.withDensity fd
  have hρ_prob : IsProbabilityMeasure ρ := ⟨by
    change μ₀.withDensity fd Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hd_int (Eventually.of_forall hd_nn)]
    simp only [d, div_eq_mul_inv]
    rw [integral_mul_const, hv_int, mul_inv_cancel₀ hvBar_pos.ne', ENNReal.ofReal_one]⟩
  have hg_int_ρ : Integrable g ρ := ⟨hg_meas.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := B) (Eventually.of_forall fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn s)]; exact hg_le s)⟩
  have hkl_int_ρ : Integrable (klFun ∘ g) ρ :=
    ⟨(continuous_klFun.measurable.comp hg_meas).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := C_kl) (Eventually.of_forall hC_kl)⟩
  have hjensen := convexOn_klFun.map_integral_le continuous_klFun.continuousOn isClosed_Ici
    (Eventually.of_forall hg_nn) hg_int_ρ hkl_int_ρ
  have hint_g_eq : ∫ s, g s ∂ρ = (∫ s in Set.Ici (0 : ℝ), Real.exp (-s) * u s) / vBar := by
    change ∫ s, g s ∂μ₀.withDensity fd = _
    rw [integral_withDensity_eq_integral_toReal_smul hfd_meas hfd_lt g]
    have hcongr : (fun s ↦ (fd s).toReal • g s) = fun s ↦ (Real.exp (-s) * u s) * vBar⁻¹ :=
      funext fun s ↦ by
        rw [ENNReal.toReal_ofReal (hd_nn s), smul_eq_mul]
        calc (Real.exp (-s) * v s / vBar) * g s = Real.exp (-s) * (v s * g s) * vBar⁻¹ := by ring
          _ = (Real.exp (-s) * u s) * vBar⁻¹ := by rw [hvg_eq s]
    rw [hcongr, integral_mul_const, div_eq_mul_inv]
  have hint_kl_eq : vBar * ∫ s, (klFun ∘ g) s ∂ρ =
      ∫ s in Set.Ici (0 : ℝ), Real.exp (-s) * (v s * klFun (u s / v s)) := by
    change vBar * ∫ s, (klFun ∘ g) s ∂μ₀.withDensity fd = _
    rw [integral_withDensity_eq_integral_toReal_smul hfd_meas hfd_lt (klFun ∘ g),
      ← integral_const_mul]
    refine congrArg (fun f : ℝ → ℝ ↦ ∫ s in Set.Ici (0 : ℝ), f s) (funext fun s ↦ ?_)
    rw [ENNReal.toReal_ofReal (hd_nn s), smul_eq_mul, Function.comp_apply]
    dsimp only [d, g]; field_simp [hvBar_pos.ne']
  have hrhs_int : IntegrableOn (fun s ↦ Real.exp (-s) * (v s * klFun (u s / v s))) (Set.Ici 0) := by
    refine (hint_v.mul_const C_kl).mono' (((Real.continuous_exp.comp continuous_neg).measurable.mul
      (hv_meas.mul (continuous_klFun.measurable.comp hg_meas))).aestronglyMeasurable) ?_
    filter_upwards with s; have hkl_nn := klFun_nonneg (hg_nn s)
    have hkl_le : klFun (g s) ≤ C_kl := by
      have h := hC_kl s; rwa [Real.norm_eq_abs, abs_of_nonneg hkl_nn] at h
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos (-s)).le
      (mul_nonneg (hv_nn s) hkl_nn)), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkl_le (hv_nn s))
      (Real.exp_pos (-s)).le
  rw [← ofReal_integral_eq_lintegral_ofReal hrhs_int (Eventually.of_forall fun s ↦
    mul_nonneg (Real.exp_pos (-s)).le (mul_nonneg (hv_nn s) (klFun_nonneg (hg_nn s))))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← hint_g_eq, ← hint_kl_eq]; exact mul_le_mul_of_nonneg_left hjensen hvBar_pos.le
/-- **Donsker–Varadhan rate identification**: for any constant stochastic transition map
$G(m) = P_0$ with `matrixPosAdjacency P₀`, `simcRate` coincides with `staticRate`. -/
theorem simcRate_constSimcKernel_eq_staticRate {S : Type*} [Fintype S] [TopologicalSpace S]
    [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S] {P₀ : Matrix S S ℝ}
    (hP₀ : IsStochasticMatrix P₀) (m : ProbabilityMeasure S) :
    simcRate (constSimcKernel P₀) (fun _ ↦ hP₀) (matrixPosAdjacency P₀) m =
      staticRate (constSimcKernel P₀) (fun _ ↦ hP₀) m := by
  refine le_antisymm
    (simcRate_le_staticRate (fun _ ↦ hP₀) (isCompatibleAdjacency_constSimcKernel hP₀) m)
    (le_iInf₂ fun η hadm ↦ le_iInf₂ fun M hM ↦ ?_)
  by_cases hcost_top : rateControlCost (constSimcKernel P₀) (fun _ ↦ hP₀) η M = ∞
  · rw [hcost_top]; exact le_top
  have hcost_lt : rateControlCost (constSimcKernel P₀) (fun _ ↦ hP₀) η M < ∞ :=
    lt_top_iff_ne_top.mpr hcost_top; have hη : IsMeasurableRateControl η := hadm.1
  have hint_pair : ∀ p : S × S,
      IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * probMass (η s) p) (Set.Ici 0) := fun p ↦ by
    refine integrableOn_exp_neg_Ici_zero.mono'
      (((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable).mul
        (hη.aestronglyMeasurable_on ((measurable_iff_forall_probMass.mp measurable_id) p)
          Subset.rfl measurableSet_Ici)) ?_
    filter_upwards with s; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-s)),
      abs_of_nonneg (probMass_nonneg (η s) p)]
    exact mul_le_of_le_one_right (Real.exp_pos (-s)).le (probMass_le_one (η s) p)
  have hint_fst : ∀ x : S,
      IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * probMass (fstProb (η s)) x) (Ici 0) := fun x ↦ by
    rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    exact hη.integrableOn_exp_neg_mul_fstProb_Ioi x
  let w : S × S → ℝ := fun p ↦ ∫ s in Ici (0 : ℝ), Real.exp (-s) * probMass (η s) p
  have hw0 : ∀ p, 0 ≤ w p := fun p ↦ setIntegral_nonneg measurableSet_Ici fun s _ ↦
    mul_nonneg (Real.exp_pos (-s)).le (probMass_nonneg (η s) p)
  have hw1 : ∑ p : S × S, w p = 1 := by
    dsimp only [w]; rw [← integral_finsetSum _ fun p _ ↦ hint_pair p]
    have hsum_s : (fun s : ℝ ↦ ∑ p : S × S, Real.exp (-s) * probMass (η s) p) =
        fun s ↦ Real.exp (-s) := funext fun s ↦ by
      rw [← Finset.mul_sum, sum_probMass (η s), mul_one]
    rw [hsum_s, integral_Ici_eq_integral_Ioi, integral_exp_neg_Ioi_zero]
  let γ : ProbabilityMeasure (S × S) := probOfWeights w hw0 hw1
  have hfst : fstProb γ = m := ext_probMass fun x ↦ by
    rw [probMass_fstProb]; dsimp only [γ]; simp_rw [probMass_probOfWeights]; dsimp only [w]
    rw [← integral_finsetSum _ fun y _ ↦ hint_pair (x, y)]
    have hrow : (fun s : ℝ ↦ ∑ y : S, Real.exp (-s) * probMass (η s) (x, y)) =
        fun s ↦ Real.exp (-s) * probMass (fstProb (η s)) x := funext fun s ↦ by
      rw [← Finset.mul_sum, ← probMass_fstProb]
    rw [hrow, ← hM.probMass_eq_integral_Ici_exp_neg hη x]
  have hsnd : sndProb γ = m := ext_probMass fun x ↦ by
    rw [probMass_sndProb]; dsimp only [γ]; simp_rw [probMass_probOfWeights]; dsimp only [w]
    rw [← integral_finsetSum _ fun z _ ↦ hint_pair (z, x)]
    have hcol_eq : ∀ᵐ s ∂volume.restrict (Set.Ici (0 : ℝ)),
        (∑ z : S, Real.exp (-s) * probMass (η s) (z, x)) =
          Real.exp (-s) * probMass (fstProb (η s)) x := by
      filter_upwards [hadm.2.2.1] with s hs; rw [← Finset.mul_sum, ← probMass_sndProb, ← hs]
    rw [integral_congr_ae hcol_eq, ← hM.probMass_eq_integral_Ici_exp_neg hη x]
  let νBar : ProbabilityMeasure (S × S) := semiDirectProb m P₀ hP₀
  let νS : ℝ → ProbabilityMeasure (S × S) :=
    fun s ↦ semiDirectProb (fstProb (η (Real.toNNReal s))) P₀ hP₀
  let ηS : ℝ → ProbabilityMeasure (S × S) := fun s ↦ η (Real.toNNReal s)
  have hm_νS : Measurable νS := measurable_iff_forall_probMass.mpr fun p ↦ by
    simp only [νS, probMass_semiDirectProb]; exact (((measurable_iff_forall_probMass.mp
      measurable_fstProb) p.1).comp hη.measurable_comp_toNNReal).mul_const _
  have hm_ηS : Measurable ηS := hη.measurable_comp_toNNReal
  have hcost_eq : rateControlCost (constSimcKernel P₀) (fun _ ↦ hP₀) η M = ∫⁻ s in Set.Ici (0 : ℝ),
      ENNReal.ofReal (Real.exp (-s)) * klDiv (ηS s : Measure (S × S)) (νS s : Measure (S × S)) := by
    rw [rateControlCost_eq_joint_lintegral]; refine setLIntegral_congr_fun measurableSet_Ici
      fun s hs ↦ by dsimp only [ηS, νS]; rw [Real.coe_toNNReal s hs]
  have hm_kl_prod : Measurable (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-s)) *
      klDiv (ηS s : Measure (S × S)) (νS s : Measure (S × S))) :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp continuous_neg).measurable).mul
      (measurable_klDiv_probMeasure.comp (hm_ηS.prodMk hm_νS))
  have hae_fin : ∀ᵐ s ∂volume.restrict (Set.Ici (0 : ℝ)),
      klDiv (ηS s : Measure (S × S)) (νS s : Measure (S × S)) ≠ ∞ := by
    filter_upwards [ae_lt_top hm_kl_prod (hcost_eq ▸ hcost_lt).ne] with s hs htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos (-s))).ne'] at hs
    exact lt_irrefl ∞ hs
  have hac_bar : ∀ p : S × S, probMass νBar p = 0 → probMass γ p = 0 := fun p hp0 ↦ by
    simp only [νBar, probMass_semiDirectProb] at hp0
    dsimp only [γ]; rw [probMass_probOfWeights]; dsimp only [w]
    rcases mul_eq_zero.mp hp0 with hm0 | hP0
    · have hf0 : ∫ s in Set.Ici (0 : ℝ), Real.exp (-s) * probMass (fstProb (η s)) p.1 = 0 := by
        rw [← hM.probMass_eq_integral_Ici_exp_neg hη p.1, hm0]
      have hae0 := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun s ↦
        mul_nonneg (Real.exp_pos (-s)).le (probMass_nonneg (fstProb (η s)) p.1))
        (hint_fst p.1)).mp hf0
      refine integral_eq_zero_of_ae ?_; filter_upwards [hae0] with s hs
      have hfst0 : probMass (fstProb (η s)) p.1 = 0 :=
        (mul_eq_zero.mp hs).resolve_left (Real.exp_pos (-s)).ne'
      have hp_le : probMass (η s) p ≤ probMass (fstProb (η s)) p.1 := by
        rw [probMass_fstProb]; exact Finset.single_le_sum (f := fun y ↦ probMass (η s) (p.1, y))
          (fun y _ ↦ probMass_nonneg (η s) (p.1, y)) (Finset.mem_univ p.2)
      rw [le_antisymm (hp_le.trans_eq hfst0) (probMass_nonneg (η s) p), mul_zero]; rfl
    · refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_fin, ae_restrict_mem measurableSet_Ici] with s hfin hs
      have hac_s := (klDiv_probMeasure_ne_top_iff (ηS s) (νS s)).mp hfin p
      have hη0 : probMass (η s) p = 0 := by
        have h := hac_s (by simp [νS, hP0]); dsimp only [ηS] at h; rwa [Real.coe_toNNReal s hs] at h
      rw [hη0, mul_zero]; rfl
  let term : S × S → ℝ → ℝ≥0∞ := fun p s ↦ ENNReal.ofReal
    (Real.exp (-s) * (probMass (νS s) p * klFun (probMass (ηS s) p / probMass (νS s) p)))
  have hterm_meas : ∀ p, Measurable (term p) := fun p ↦ by
    have hm1 := (measurable_iff_forall_probMass.mp hm_ηS) p
    have hm2 := (measurable_iff_forall_probMass.mp hm_νS) p
    exact ENNReal.measurable_ofReal.comp (((Real.continuous_exp.comp continuous_neg).measurable).mul
      (hm2.mul (continuous_klFun.measurable.comp (hm1.div hm2))))
  have hcost_sum : rateControlCost (constSimcKernel P₀) (fun _ ↦ hP₀) η M =
      ∑ p : S × S, ∫⁻ s in Set.Ici (0 : ℝ), term p s := by
    rw [hcost_eq]
    have hae_sum : ∀ᵐ s ∂volume.restrict (Set.Ici (0 : ℝ)), ENNReal.ofReal (Real.exp (-s)) *
        klDiv (ηS s : Measure (S × S)) (νS s : Measure (S × S)) = ∑ p : S × S, term p s := by
      filter_upwards [hae_fin] with s hfin
      rw [klDiv_probMeasure_eq_sum_ofReal_klFun
        ((klDiv_probMeasure_ne_top_iff (ηS s) (νS s)).mp hfin), Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ (ENNReal.ofReal_mul (Real.exp_pos (-s)).le).symm
    rw [lintegral_congr_ae hae_sum, lintegral_finsetSum_meas _ _ fun p _ ↦ hterm_meas p]
  calc staticRate (constSimcKernel P₀) (fun _ ↦ hP₀) m
      ≤ klDiv (γ : Measure (S × S)) (νBar : Measure (S × S)) := iInf₂_le γ ⟨hfst, hsnd⟩
    _ = ∑ p : S × S, ENNReal.ofReal (probMass νBar p * klFun (probMass γ p / probMass νBar p)) :=
        klDiv_probMeasure_eq_sum_ofReal_klFun hac_bar
    _ ≤ ∑ p : S × S, ∫⁻ s in Set.Ici (0 : ℝ), term p s := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        by_cases hp0 : probMass νBar p = 0
        · simp [hp0]
        · have hp_pos : 0 < probMass νBar p :=
            lt_of_le_of_ne (probMass_nonneg νBar p) (Ne.symm hp0)
          have hP_pos : 0 < P₀ p.1 p.2 := by
            by_contra hle; push Not at hle
            exact hp0 (by simp [νBar, le_antisymm hle (hP₀.nonneg p.1 p.2)])
          let u : ℝ → ℝ := fun s ↦ probMass (ηS s) p; let v : ℝ → ℝ := fun s ↦ probMass (νS s) p
          have hu_eq : ∀ s ∈ Set.Ici (0 : ℝ), u s = probMass (η s) p := fun s hs ↦ by
            dsimp only [u, ηS]; rw [Real.coe_toNNReal s hs]
          have hv_eq : ∀ s ∈ Set.Ici (0 : ℝ), v s = probMass (fstProb (η s)) p.1 * P₀ p.1 p.2 :=
            fun s hs ↦ by dsimp only [v, νS]; rw [probMass_semiDirectProb, Real.coe_toNNReal s hs]
          have hint_v : IntegrableOn (fun s ↦ Real.exp (-s) * v s) (Set.Ici 0) :=
            Integrable.congr ((hint_fst p.1).mul_const (P₀ p.1 p.2)) (by
              filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs; rw [hv_eq s hs]; ring)
          have hv_int : ∫ s in Set.Ici (0 : ℝ), Real.exp (-s) * v s = probMass νBar p := by
            have hcongr : ∫ s in Set.Ici (0 : ℝ), Real.exp (-s) * v s =
                ∫ s in Set.Ici (0 : ℝ), (Real.exp (-s) * probMass (fstProb (η s)) p.1) * P₀ p.1 p.2
              := setIntegral_congr_fun measurableSet_Ici fun s hs ↦ by rw [hv_eq s hs]; ring
            rw [hcongr, integral_mul_const, ← hM.probMass_eq_integral_Ici_exp_neg hη p.1]
            simp [νBar]
          have hu_int : ∫ s in Set.Ici (0 : ℝ), Real.exp (-s) * u s = probMass γ p := by
            dsimp only [γ]; rw [probMass_probOfWeights]
            exact setIntegral_congr_fun measurableSet_Ici fun s hs ↦ by rw [hu_eq s hs]
          rw [← hu_int]
          exact klFun_coord_jensen_le ((measurable_iff_forall_probMass.mp hm_ηS) p)
            ((measurable_iff_forall_probMass.mp hm_νS) p) (fun s ↦ probMass_nonneg (ηS s) p)
            (fun s ↦ probMass_nonneg (νS s) p) (inv_pos.mpr hP_pos).le
            (fun s ↦ by
              have hle_fst : u s ≤ probMass (fstProb (ηS s)) p.1 := by
                rw [probMass_fstProb]; exact Finset.single_le_sum
                  (f := fun y ↦ probMass (ηS s) (p.1, y))
                  (fun y _ ↦ probMass_nonneg (ηS s) (p.1, y)) (Finset.mem_univ p.2)
              calc u s ≤ probMass (fstProb (ηS s)) p.1 := hle_fst
                _ = (P₀ p.1 p.2)⁻¹ * (probMass (fstProb (ηS s)) p.1 * P₀ p.1 p.2) := by
                    field_simp [hP_pos.ne']
                _ = (P₀ p.1 p.2)⁻¹ * v s := by dsimp only [v, νS]; rw [probMass_semiDirectProb])
            hp_pos hv_int hint_v
    _ = rateControlCost (constSimcKernel P₀) (fun _ ↦ hP₀) η M := hcost_sum.symm
end ConstantKernel

/-! ### 2. Generalized Pólya Urn Models -/

section PolyaUrn
/-- Generalized Pólya urn kernel map $G(m)_{x, y} = \sum_{z \in S} m(z) M^z(x, y)$. -/
noncomputable def polyaUrnKernel {S : Type*} [Fintype S] [MeasurableSpace S]
    (M : S → Matrix S S ℝ) (m : ProbabilityMeasure S) : Matrix S S ℝ :=
  Matrix.of fun x y ↦ ∑ z : S, probMass m z * M z x y
@[simp] theorem polyaUrnKernel_apply {S : Type*} [Fintype S] [MeasurableSpace S]
    (M : S → Matrix S S ℝ) (m : ProbabilityMeasure S) (x y : S) :
    polyaUrnKernel M m x y = ∑ z : S, probMass m z * M z x y := rfl
/-- Each evaluation of `polyaUrnKernel M` is row-stochastic when all $M^z$ are row-stochastic. -/
theorem isStochasticMatrix_polyaUrnKernel {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {M : S → Matrix S S ℝ} (hM : ∀ z, IsStochasticMatrix (M z))
    (m : ProbabilityMeasure S) : IsStochasticMatrix (polyaUrnKernel M m) := by
  refine ⟨fun x y ↦ Finset.sum_nonneg fun z _ ↦
    mul_nonneg (probMass_nonneg m z) ((hM z).nonneg x y), fun x ↦ ?_⟩
  simp_rw [polyaUrnKernel_apply]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, (hM _).row_sum, mul_one, sum_probMass]
private theorem exists_uniform_dom_polyaUrnKernel {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {A : Matrix S S ℝ}
    (hA_adj : IsAdjacencyMatrix A) (hA_irr : A.IsIrreducible) {M : S → Matrix S S ℝ}
    (hM : ∀ z, IsStochasticMatrix (M z)) (hsupp : ∀ z x y, 0 < M z x y ↔ (x, y) ∈ posSupport A) :
    ∃ δ₀ > 0, ∀ m x y, δ₀ * A x y ≤ polyaUrnKernel M m x y := by
  classical
  let hfin := (posSupport A).toFinite; let suppFin := hfin.toFinset
  have hsupp_ne : suppFin.Nonempty := by
    let x₁ := Classical.arbitrary S; obtain ⟨y₁, hy₁⟩ := exists_row_pos_of_isIrreducible hA_irr x₁
    exact ⟨(x₁, y₁), hfin.mem_toFinset.mpr ((hA_adj x₁ y₁).resolve_left fun h0 ↦ by linarith)⟩
  let δ₀ : ℝ := suppFin.inf' hsupp_ne
    (fun p ↦ Finset.univ.inf' Finset.univ_nonempty (fun z ↦ M z p.1 p.2))
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun p hp ↦
    (Finset.lt_inf'_iff _).mpr fun z _ ↦ (hsupp z p.1 p.2).mpr (hfin.mem_toFinset.mp hp)
  refine ⟨δ₀, hδ₀_pos, fun m a b ↦ ?_⟩
  rcases hA_adj a b with h0 | h1
  · rw [h0, mul_zero]; exact (isStochasticMatrix_polyaUrnKernel hM m).nonneg a b
  · rw [h1, mul_one, polyaUrnKernel_apply]; have hab : (a, b) ∈ suppFin := hfin.mem_toFinset.mpr h1
    calc δ₀ = ∑ z : S, probMass m z * δ₀ := by rw [← Finset.sum_mul, sum_probMass m, one_mul]
      _ ≤ ∑ z : S, probMass m z * M z a b := Finset.sum_le_sum fun z _ ↦
          mul_le_mul_of_nonneg_left ((Finset.inf'_le (fun p : S × S ↦
            Finset.univ.inf' Finset.univ_nonempty (fun w ↦ M w p.1 p.2)) hab).trans
            (Finset.inf'_le (fun w : S ↦ M w a b) (Finset.mem_univ z))) (probMass_nonneg m z)
/-- Uniform positivity of $\sum_{j=1}^{|S|} G(m_1)\cdots G(m_j)$ for `polyaUrnKernel M` when each
$M^z$ has positivity support equal to that of an irreducible adjacency matrix $A$. -/
theorem sum_product_pos_polyaUrnKernel {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {A : Matrix S S ℝ}
    (hA_adj : IsAdjacencyMatrix A) (hA_irr : A.IsIrreducible) {M : S → Matrix S S ℝ}
    (hM : ∀ z, IsStochasticMatrix (M z)) (hsupp : ∀ z x y, 0 < M z x y ↔ (x, y) ∈ posSupport A)
    (m : Fin (Fintype.card S) → ProbabilityMeasure S) (x y : S) :
    0 < (∑ j ∈ Finset.Icc 1 (Fintype.card S),
      ((List.ofFn (fun i : Fin (Fintype.card S) ↦ polyaUrnKernel M (m i))).take j).prod) x y := by
  obtain ⟨δ₀, hδ₀_pos, hdom⟩ := exists_uniform_dom_polyaUrnKernel hA_adj hA_irr hM hsupp
  exact sum_product_pos_of_dom_adjacency (isStochasticMatrix_polyaUrnKernel hM) hA_adj hA_irr
    hδ₀_pos hdom m x y
/-- Every generalized Pólya urn chain driven by `polyaUrnKernel M` with irreducible common support
adjacency matrix $A$ satisfies `IsRegularSelfInteractingModel`. -/
theorem isRegularSelfInteractingModel_polyaUrnKernel {S Ω : Type*} [Fintype S] [Nonempty S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace Ω] {A : Matrix S S ℝ} (hA_adj : IsAdjacencyMatrix A)
    (hA_irr : A.IsIrreducible) {M : S → Matrix S S ℝ} (hM : ∀ z, IsStochasticMatrix (M z))
    (hsupp : ∀ z x y, 0 < M z x y ↔ (x, y) ∈ posSupport A) {x₀ : S} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain (polyaUrnKernel M) x₀ P X) :
    IsRegularSelfInteractingModel (polyaUrnKernel M) A x₀ P X := by
  obtain ⟨δ₀, hδ₀_pos, hdom⟩ := exists_uniform_dom_polyaUrnKernel hA_adj hA_irr hM hsupp
  refine isRegularSelfInteractingModel_of_dom_adjacency (isStochasticMatrix_polyaUrnKernel hM)
    hA_adj hA_irr ⟨hA_adj, fun x y h0 m ↦ ?_⟩
    (fun κ _ _ m₁ m₂ ↦ by
      ext x y; simp only [polyaUrnKernel_apply, probMass_convexCombProb, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
        ← Finset.mul_sum])
    hδ₀_pos hdom hX
  have hnot : (x, y) ∉ posSupport A := hA_adj.notMem_posSupport_iff.mpr h0
  rw [polyaUrnKernel_apply]; refine Finset.sum_eq_zero fun z _ ↦ ?_
  rw [le_antisymm (not_lt.mp fun hp ↦ hnot ((hsupp z x y).mp hp)) ((hM z).nonneg x y), mul_zero]
/-- Canonical path-space instantiation of `IsRegularSelfInteractingModel` for `polyaUrnKernel`. -/
theorem isRegularSelfInteractingModel_polyaUrnKernel_canonical {S : Type*} [Fintype S] [Nonempty S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    {A : Matrix S S ℝ} (hA_adj : IsAdjacencyMatrix A) (hA_irr : A.IsIrreducible)
    {M : S → Matrix S S ℝ} (hM : ∀ z, IsStochasticMatrix (M z))
    (hsupp : ∀ z x y, 0 < M z x y ↔ (x, y) ∈ posSupport A) (x₀ : S) :
    IsRegularSelfInteractingModel (polyaUrnKernel M) A x₀
      (simcCanonicalLaw (polyaUrnKernel M) (isStochasticMatrix_polyaUrnKernel hM) x₀)
      (fun n ω ↦ ω n) :=
  isRegularSelfInteractingModel_polyaUrnKernel hA_adj hA_irr hM hsupp
    (isSelfInteractingChain_canonical (polyaUrnKernel M) (isStochasticMatrix_polyaUrnKernel hM) x₀)
end PolyaUrn

/-! ### 3. State-Independent Reinforced Urn and 3-Cycle Block-Decay Counterexample -/

section StateIndepUrn
/-- State-independent occupation kernel map $G(m)_{x, y} = (m M)_y = \sum_z m(z) M(z, y)$. -/
noncomputable def stateIndepUrnKernel {S : Type*} [Fintype S] [MeasurableSpace S]
    (M : Matrix S S ℝ) (m : ProbabilityMeasure S) : Matrix S S ℝ :=
  Matrix.of fun _ y ↦ ∑ z : S, probMass m z * M z y
@[simp] theorem stateIndepUrnKernel_apply {S : Type*} [Fintype S] [MeasurableSpace S]
    (M : Matrix S S ℝ) (m : ProbabilityMeasure S) (x y : S) :
    stateIndepUrnKernel M m x y = ∑ z : S, probMass m z * M z y := rfl
/-- All-ones communication adjacency matrix $A_{x, y} = 1$ on $S$. -/
def allOnesAdjacency (S : Type*) : Matrix S S ℝ := Matrix.of fun _ _ ↦ 1
@[simp] theorem allOnesAdjacency_apply {S : Type*} (x y : S) : allOnesAdjacency S x y = 1 := rfl
theorem isAdjacencyMatrix_allOnesAdjacency (S : Type*) :
    IsAdjacencyMatrix (allOnesAdjacency S) := fun _ _ ↦ Or.inr rfl
theorem isIrreducible_allOnesAdjacency (S : Type*) : (allOnesAdjacency S).IsIrreducible :=
  ⟨fun _ _ ↦ zero_le_one, fun x y ↦
    ⟨@Quiver.Hom.toPath S (allOnesAdjacency S).toQuiver x y ⟨zero_lt_one⟩, Nat.one_pos⟩⟩
/-- Every evaluation of `stateIndepUrnKernel M` is row-stochastic when $M$ is row-stochastic. -/
theorem isStochasticMatrix_stateIndepUrnKernel {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {M : Matrix S S ℝ} (hM : IsStochasticMatrix M)
    (m : ProbabilityMeasure S) : IsStochasticMatrix (stateIndepUrnKernel M m) := by
  refine ⟨fun _ y ↦ Finset.sum_nonneg fun z _ ↦
    mul_nonneg (probMass_nonneg m z) (hM.nonneg z y), fun _ ↦ ?_⟩
  simp_rw [stateIndepUrnKernel_apply]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hM.row_sum, mul_one, sum_probMass]
private theorem probMass_empiricalMeasure_pos_iff {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {u : ℕ → S} {n : ℕ} {z : S} :
    0 < probMass (empiricalMeasure u n) z ↔ ∃ i ≤ n, u i = z := by
  rw [probMass_empiricalMeasure,
    mul_pos_iff_of_pos_left (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))]
  constructor
  · intro hpos; obtain ⟨i, hi_mem, hi_pos⟩ := exists_pos_of_sum_pos hpos
    refine ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem), ?_⟩
    by_contra hne; have hnot : u i ∉ ({z} : Set S) := hne
    rw [Set.indicator_of_notMem hnot] at hi_pos; exact lt_irrefl 0 hi_pos
  · rintro ⟨i, hi_le, hiz⟩
    exact Finset.sum_pos' (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le), by simp [hiz]⟩
private theorem propagate_visit_prob_one_stateIndepUrn {S Ω : Type*} [Fintype S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace Ω] {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) {x₀ : S} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain (stateIndepUrnKernel M) x₀ P X) {u v : S} (huv : 0 < M u v)
    (hu : P {ω | ∃ n : ℕ, X n ω = u} = 1) : P {ω | ∃ n : ℕ, X n ω = v} = 1 := by
  classical
  let V_v : Set Ω := {ω | ∃ n : ℕ, X n ω = v}
  have hVv_meas : MeasurableSet V_v := by
    have heq : V_v = ⋃ n : ℕ, X n ⁻¹' {v} := by ext ω; simp [V_v]
    exact heq ▸ MeasurableSet.iUnion fun n ↦ (hX.measurable_step n) (measurableSet_singleton v)
  let V_u : Set Ω := {ω | ∃ n : ℕ, X n ω = u}
  have hVu_meas : MeasurableSet V_u := by
    have heq : V_u = ⋃ n : ℕ, X n ⁻¹' {u} := by ext ω; simp [V_u]
    exact heq ▸ MeasurableSet.iUnion fun n ↦ (hX.measurable_step n) (measurableSet_singleton u)
  have hVu_compl : P V_uᶜ = 0 := (prob_compl_eq_zero_iff hVu_meas).mpr hu
  let Hit : ℕ → Set Ω := fun n₀ ↦ {ω | X n₀ ω = u ∧ ∀ i < n₀, X i ω ≠ u}
  have hHit_null : ∀ n₀ : ℕ, P (Hit n₀ ∩ V_vᶜ) = 0 := fun n₀ ↦ by
    let F : ℕ → Set Ω := fun m ↦
      {ω | X n₀ ω = u ∧ (∀ i < n₀, X i ω ≠ u) ∧ ∀ j ∈ Finset.Ioc n₀ (n₀ + m), X j ω ≠ v}
    have hF_meas : ∀ m, MeasurableSet (F m) := fun m ↦ by
      have heq : F m = (X n₀ ⁻¹' {u}) ∩ (⋂ i ∈ Finset.range n₀, X i ⁻¹' ({u} : Set S)ᶜ) ∩
          (⋂ j ∈ Finset.Ioc n₀ (n₀ + m), X j ⁻¹' ({v} : Set S)ᶜ) := by ext ω; simp [F, and_assoc]
      rw [heq]; exact (((hX.measurable_step n₀) (measurableSet_singleton u)).inter
        (Finset.measurableSet_biInter _ fun i _ ↦ (hX.measurable_step i) MeasurableSet.of_discrete)
        ).inter (Finset.measurableSet_biInter _ fun j _ ↦
          (hX.measurable_step j) MeasurableSet.of_discrete)
    have hF_comap : ∀ m,
        MeasurableSet[MeasurableSpace.comap (fun ω (i : Fin (n₀ + m + 1)) ↦ X i ω) inferInstance]
          (F m) := fun m ↦
      ⟨{w : Fin (n₀ + m + 1) → S | w ⟨n₀, Nat.lt_succ_of_le (Nat.le_add_right n₀ m)⟩ = u ∧
          (∀ i : Fin n₀, w ⟨i.1, by omega⟩ ≠ u) ∧ ∀ j : Fin (n₀ + m + 1), n₀ < j.1 → w j ≠ v},
        MeasurableSet.of_discrete, by
          ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, F, Finset.mem_Ioc]
          exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun i hi ↦ h2 ⟨i, hi⟩,
              fun j ⟨hj1, hj2⟩ ↦ h3 ⟨j, Nat.lt_succ_of_le hj2⟩ hj1⟩,
            fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun i ↦ h2 i.1 i.2,
              fun j hj ↦ h3 j.1 ⟨hj, Nat.le_of_lt_succ j.2⟩⟩⟩⟩
    have hF_step : ∀ m : ℕ, P.real (F (m + 1)) ≤
        (1 - M u v / ((n₀ + m + 1 : ℕ) : ℝ)) * P.real (F m) := fun m ↦ by
      let t : ℕ := n₀ + m
      have ht_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos t)
      have hpart : F m = F (m + 1) ∪ (F m ∩ {ω | X (t + 1) ω = v}) := by
        ext ω; simp only [F, t, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Finset.mem_Ioc]
        refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun h ↦ ?_⟩
        · by_cases hv : X (n₀ + m + 1) ω = v
          · exact Or.inr ⟨⟨h1, h2, h3⟩, hv⟩
          · refine Or.inl ⟨h1, h2, fun j ⟨hj1, hj2⟩ ↦ ?_⟩
            rcases Nat.of_le_succ hj2 with hle | rfl; exacts [h3 j ⟨hj1, hle⟩, hv]
        · rcases h with ⟨h1, h2, h3⟩ | ⟨⟨h1, h2, h3⟩, _⟩
          · exact ⟨h1, h2, fun j ⟨hj1, hj2⟩ ↦ h3 j ⟨hj1, Nat.le_succ_of_le hj2⟩⟩
          · exact ⟨h1, h2, h3⟩
      have hdisj : Disjoint (F (m + 1)) (F m ∩ {ω | X (t + 1) ω = v}) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦
          h1.2.2 (n₀ + m + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩) h2.2
      have hhit_ge : (M u v / ((t + 1 : ℕ) : ℝ)) * P.real (F m) ≤
          P.real (F m ∩ {ω | X (t + 1) ω = v}) := by
        rw [hX.condProb_step t v (F m) (hF_comap m)]
        calc (M u v / ((t + 1 : ℕ) : ℝ)) * P.real (F m)
            = ∫ _ω in F m, (M u v / ((t + 1 : ℕ) : ℝ)) ∂P := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ ω in F m, stateIndepUrnKernel M (empiricalMeasure (fun i ↦ X i ω) t) (X t ω) v ∂P
              := by
              refine setIntegral_mono_on (integrableOn_const (measure_ne_top P _)) ?_
                (hF_meas m) fun ω hω ↦ ?_
              · let fG : (Fin (t + 1) → S) → ℝ :=
                  fun w ↦ stateIndepUrnKernel M (empiricalMeasureOfFintype w) (w (Fin.last t)) v
                have hmeasG : Measurable (fun ω ↦
                    stateIndepUrnKernel M (empiricalMeasure (fun i ↦ X i ω) t) (X t ω) v) := by
                  have hfin : (fun ω ↦ stateIndepUrnKernel M
                      (empiricalMeasure (fun i ↦ X i ω) t) (X t ω) v) =
                      fG ∘ fun ω (i : Fin (t + 1)) ↦ X i ω := by
                    ext ω; change stateIndepUrnKernel M (empiricalMeasure _ t) _ v =
                      stateIndepUrnKernel M (empiricalMeasureOfFintype _) _ v
                    rw [empiricalMeasure_eq_empiricalMeasureOfFintype (S := S)]; rfl
                  exact hfin ▸ Measurable.of_discrete.comp
                    (measurable_pi_iff.mpr fun i ↦ hX.measurable_step i.1)
                refine Integrable.integrableOn ⟨hmeasG.aestronglyMeasurable,
                  HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun ω ↦ ?_)⟩
                have hst := isStochasticMatrix_stateIndepUrnKernel hM
                  (empiricalMeasure (fun i ↦ X i ω) t)
                rw [Real.norm_eq_abs, abs_of_nonneg (hst.nonneg _ _)]
                exact (Finset.single_le_sum (f := fun y ↦ stateIndepUrnKernel M
                  (empiricalMeasure (fun i ↦ X i ω) t) (X t ω) y)
                  (fun y _ ↦ hst.nonneg _ y) (Finset.mem_univ v)).trans_eq (hst.row_sum _)
              · have hu_mass : ((t + 1 : ℕ) : ℝ)⁻¹ ≤
                    probMass (empiricalMeasure (fun i ↦ X i ω) t) u := by
                  rw [probMass_empiricalMeasure]; refine (mul_one ((t + 1 : ℕ) : ℝ)⁻¹).symm.trans_le
                    (mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr ht_pos).le)
                  have h1 : (1 : ℝ) = ({u} : Set S).indicator 1 (X n₀ ω) := by simp [hω.1]
                  rw [h1]; exact Finset.single_le_sum
                    (f := fun i ↦ ({u} : Set S).indicator (1 : S → ℝ) (X i ω))
                    (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
                    (Finset.mem_range.mpr (by omega))
                calc M u v / ((t + 1 : ℕ) : ℝ) = ((t + 1 : ℕ) : ℝ)⁻¹ * M u v := div_eq_inv_mul _ _
                  _ ≤ probMass (empiricalMeasure (fun i ↦ X i ω) t) u * M u v :=
                      mul_le_mul_of_nonneg_right hu_mass huv.le
                  _ ≤ ∑ z : S, probMass (empiricalMeasure (fun i ↦ X i ω) t) z * M z v :=
                      Finset.single_le_sum
                        (f := fun z ↦ probMass (empiricalMeasure (fun i ↦ X i ω) t) z * M z v)
                        (fun z _ ↦ mul_nonneg (probMass_nonneg _ z) (hM.nonneg z v))
                        (Finset.mem_univ u)
                  _ = stateIndepUrnKernel M (empiricalMeasure (fun i ↦ X i ω) t) (X t ω) v := rfl
      have hadd : P.real (F m) = P.real (F (m + 1)) + P.real (F m ∩ {ω | X (t + 1) ω = v}) := by
        conv_lhs => rw [hpart]
        exact measureReal_union hdisj
          ((hF_meas m).inter ((hX.measurable_step (t + 1)) (measurableSet_singleton v)))
      change P.real (F (m + 1)) ≤ (1 - M u v / ((t + 1 : ℕ) : ℝ)) * P.real (F m); linarith
    have hF_exp : ∀ m : ℕ, P.real (F m) ≤
        Real.exp (-M u v * ∑ k ∈ Finset.range m, ((n₀ + k + 1 : ℕ) : ℝ)⁻¹) := fun m ↦ by
      induction m with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Real.exp_zero]
        exact (measureReal_mono (Set.subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ
      | succ m ihm =>
        have hexp_1 : 1 - M u v / ((n₀ + m + 1 : ℕ) : ℝ) ≤
            Real.exp (-(M u v / ((n₀ + m + 1 : ℕ) : ℝ))) := by
          linarith [Real.add_one_le_exp (-(M u v / ((n₀ + m + 1 : ℕ) : ℝ)))]
        calc P.real (F (m + 1)) ≤ (1 - M u v / ((n₀ + m + 1 : ℕ) : ℝ)) * P.real (F m) := hF_step m
          _ ≤ Real.exp (-(M u v / ((n₀ + m + 1 : ℕ) : ℝ))) *
                Real.exp (-M u v * ∑ k ∈ Finset.range m, ((n₀ + k + 1 : ℕ) : ℝ)⁻¹) :=
              mul_le_mul hexp_1 ihm measureReal_nonneg (Real.exp_pos _).le
          _ = Real.exp (-M u v * ∑ k ∈ Finset.range (m + 1), ((n₀ + k + 1 : ℕ) : ℝ)⁻¹) := by
              rw [← Real.exp_add, Finset.sum_range_succ]; congr 1; ring
    have hlog_le : ∀ m : ℕ, Real.log ((n₀ + m + 1 : ℕ) : ℝ) - Real.log ((n₀ + 1 : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.range m, ((n₀ + k + 1 : ℕ) : ℝ)⁻¹ := fun m ↦ by
      rw [← Finset.sum_range_sub (fun k ↦ Real.log ((n₀ + k + 1 : ℕ) : ℝ)) m]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      let r : ℝ := ((n₀ + k + 1 : ℕ) : ℝ); have hr_pos : 0 < r := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hcast : ((n₀ + (k + 1) + 1 : ℕ) : ℝ) = r + 1 := by dsimp [r]; push_cast; ring
      rw [hcast, ← Real.log_div (by positivity) hr_pos.ne']
      calc Real.log ((r + 1) / r)
          ≤ (r + 1) / r - 1 := Real.log_le_sub_one_of_pos (div_pos (by positivity) hr_pos)
        _ = r⁻¹ := by field_simp [hr_pos.ne']; ring
    have hsub_F : ∀ m : ℕ, Hit n₀ ∩ V_vᶜ ⊆ F m := fun m _ ⟨⟨h1, h2⟩, hnv⟩ ↦
      ⟨h1, h2, fun j _ hjv ↦ hnv ⟨j, hjv⟩⟩
    have htend_zero : Tendsto (fun m : ℕ ↦
        Real.exp (-M u v * (Real.log ((n₀ + m + 1 : ℕ) : ℝ) - Real.log ((n₀ + 1 : ℕ) : ℝ))))
        atTop (𝓝 0) := by
      have hlog_top : Tendsto (fun m : ℕ ↦ Real.log ((n₀ + m + 1 : ℕ) : ℝ)) atTop atTop := by
        have hnat : Tendsto (fun m : ℕ ↦ ((m + (n₀ + 1) : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (n₀ + 1))
        exact (Real.tendsto_log_atTop.comp hnat).congr fun m ↦ by
          dsimp only [Function.comp_apply]; congr 1; push_cast; ring
      exact Real.tendsto_exp_atBot.comp
        ((hlog_top.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg (neg_lt_zero.mpr huv))
    have hreal0 : P.real (Hit n₀ ∩ V_vᶜ) = 0 := le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds htend_zero fun m ↦
        ((measureReal_mono (hsub_F m) (measure_ne_top P _)).trans (hF_exp m)).trans
          (Real.exp_le_exp.mpr (by nlinarith [hlog_le m, huv])))
      measureReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff _).mp hreal0).resolve_right (measure_ne_top P _)
  have hcov : V_vᶜ ⊆ V_uᶜ ∪ ⋃ n₀ : ℕ, Hit n₀ ∩ V_vᶜ := fun ω hnv ↦ by
    by_cases hvu : ω ∈ V_u
    · exact Or.inr (Set.mem_iUnion.mpr
        ⟨Nat.find hvu, ⟨Nat.find_spec hvu, fun i hi ↦ Nat.find_min hvu hi⟩, hnv⟩)
    · exact Or.inl hvu
  exact (prob_compl_eq_zero_iff hVv_meas).mp
    (measure_mono_null hcov (measure_union_null hVu_compl (measure_iUnion_null hHit_null)))
/-- **Unconditional empirical nondegeneracy for `stateIndepUrnKernel`**: for every irreducible
stochastic matrix $M$, any self-interacting Markov chain driven by $G(m)_{x, y} = (m M)_y$ almost
surely charges every state. -/
theorem hasEmpiricalNondegeneracy_stateIndepUrnKernel {S Ω : Type*} [Fintype S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace Ω] {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) (hirr : M.IsIrreducible)
    {x₀ : S} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain (stateIndepUrnKernel M) x₀ P X) :
    HasEmpiricalNondegeneracy P X := by
  intro z
  have hset_eq : {ω | ∃ n : ℕ, 0 < probMass (empiricalMeasure (fun i ↦ X i ω) n) z} =
      {ω | ∃ n : ℕ, X n ω = z} := by
    ext ω; simp only [Set.mem_ofPred_eq, probMass_empiricalMeasure_pos_iff]
    exact ⟨fun ⟨_, _, _, hXi⟩ ↦ ⟨_, hXi⟩, fun ⟨i, hXi⟩ ↦ ⟨i, i, le_rfl, hXi⟩⟩
  rw [hset_eq]
  have hx₀ : P {ω | ∃ n : ℕ, X n ω = x₀} = 1 := by
    have hmeas : MeasurableSet {ω | ∃ n : ℕ, X n ω = x₀} := by
      have heq : {ω | ∃ n : ℕ, X n ω = x₀} = ⋃ n : ℕ, X n ⁻¹' {x₀} := by ext ω; simp
      exact heq ▸ MeasurableSet.iUnion fun n ↦ (hX.measurable_step n) (measurableSet_singleton x₀)
    rw [← prob_compl_eq_zero_iff hmeas]
    have hsub : {ω | ∃ n : ℕ, X n ω = x₀}ᶜ ⊆ {ω | ¬ X 0 ω = x₀} := fun _ hω h0 ↦ hω ⟨0, h0⟩
    exact measure_mono_null hsub (ae_iff.mp hX.init_ae)
  have hpath_prop : ∀ {y : S} (_ : @Quiver.Path S M.toQuiver x₀ y),
      P {ω | ∃ n : ℕ, X n ω = y} = 1 := by
    intro y p; induction p with
    | nil => exact hx₀
    | @cons a b q e ih => exact propagate_visit_prob_one_stateIndepUrn hM hX e.down ih
  obtain ⟨p, _⟩ := hirr.connected x₀ z; exact hpath_prop p
/-- Every self-interacting Markov chain driven by `stateIndepUrnKernel M` for an irreducible
stochastic matrix $M$ satisfies `IsRegularSelfInteractingModel` with `allOnesAdjacency S`. -/
theorem isRegularSelfInteractingModel_stateIndepUrnKernel {S Ω : Type*} [Fintype S] [Nonempty S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace Ω] {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) (hirr : M.IsIrreducible)
    {x₀ : S} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain (stateIndepUrnKernel M) x₀ P X) :
    IsRegularSelfInteractingModel (stateIndepUrnKernel M) (allOnesAdjacency S) x₀ P X := by
  classical
  have hG : ∀ m, IsStochasticMatrix (stateIndepUrnKernel M m) :=
    isStochasticMatrix_stateIndepUrnKernel hM
  have hAff : IsKernelAffine (stateIndepUrnKernel M) := fun κ _ _ m₁ m₂ ↦ by
    ext x y; simp only [stateIndepUrnKernel_apply, probMass_convexCombProb, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc,
      ← Finset.mul_sum]
  have hcomm : HasCommunicationStructure (stateIndepUrnKernel M) (allOnesAdjacency S) := by
    let Mpos : Finset (S × S) := Finset.univ.filter fun p ↦ 0 < M p.1 p.2
    have hMpos_ne : Mpos.Nonempty := by
      let y₀ := Classical.arbitrary S; obtain ⟨z₀, hz₀⟩ := exists_col_pos_of_isIrreducible hirr y₀
      exact ⟨(z₀, y₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀⟩⟩
    let δ₀ : ℝ := Mpos.inf' hMpos_ne (fun p ↦ M p.1 p.2)
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun p hp ↦ (Finset.mem_filter.mp hp).2
    refine ⟨isAdjacencyMatrix_allOnesAdjacency S, isIrreducible_allOnesAdjacency S,
      isCompatibleAdjacency_of_ones _, δ₀, hδ₀_pos, fun x y _ m ↦ ?_⟩
    obtain ⟨z_y, hzy_pos⟩ := exists_col_pos_of_isIrreducible hirr y
    have hδ₀_le : δ₀ ≤ M z_y y := Finset.inf'_le (fun p : S × S ↦ M p.1 p.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (z_y, y), hzy_pos⟩)
    calc δ₀ * minProbMass m = minProbMass m * δ₀ := mul_comm _ _
      _ ≤ probMass m z_y * M z_y y :=
          mul_le_mul (minProbMass_le m z_y) hδ₀_le hδ₀_pos.le (probMass_nonneg m z_y)
      _ ≤ ∑ z : S, probMass m z * M z y :=
          Finset.single_le_sum (f := fun z ↦ probMass m z * M z y)
            (fun z _ ↦ mul_nonneg (probMass_nonneg m z) (hM.nonneg z y)) (Finset.mem_univ z_y)
      _ = stateIndepUrnKernel M m x y := rfl
  have hfix : HasPositiveFixedPoint (stateIndepUrnKernel M) := by
    obtain ⟨πstar, hstat, _⟩ := existsUnique_stationary_of_isIrreducible hM hirr
    refine ⟨πstar, isStrictlyPositiveProb_of_stationary_of_isIrreducible hM hirr hstat, fun y ↦ ?_⟩
    simp_rw [stateIndepUrnKernel_apply, ← Finset.sum_mul, sum_probMass πstar, one_mul]
    exact hstat y
  exact ⟨hG, hX, hAff, hcomm, hfix, hasEmpiricalNondegeneracy_stateIndepUrnKernel hM hirr hX⟩
/-- Canonical path-space instantiation of `IsRegularSelfInteractingModel` for `stateIndepUrnKernel`.
-/
theorem isRegularSelfInteractingModel_stateIndepUrnKernel_canonical {S : Type*} [Fintype S]
    [Nonempty S] [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) (hirr : M.IsIrreducible) (x₀ : S) :
    IsRegularSelfInteractingModel (stateIndepUrnKernel M) (allOnesAdjacency S) x₀
      (simcCanonicalLaw (stateIndepUrnKernel M) (isStochasticMatrix_stateIndepUrnKernel hM) x₀)
      (fun n ω ↦ ω n) :=
  isRegularSelfInteractingModel_stateIndepUrnKernel hM hirr
    (isSelfInteractingChain_canonical (stateIndepUrnKernel M)
      (isStochasticMatrix_stateIndepUrnKernel hM) x₀)
/-- Deterministic $3$-cycle stochastic matrix $0 \to 1 \to 2 \to 0$ on `Fin 3`. -/
def cycle3Matrix : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if j = i + 1 then 1 else 0
@[simp] theorem cycle3Matrix_apply (i j : Fin 3) :
    cycle3Matrix i j = if j = i + 1 then 1 else 0 := rfl
theorem isStochasticMatrix_cycle3Matrix : IsStochasticMatrix cycle3Matrix := by
  refine ⟨fun i j ↦ by simp only [cycle3Matrix_apply]; split_ifs <;> norm_num, fun i ↦ ?_⟩
  rw [Fin.sum_univ_three]; fin_cases i <;> simp
theorem sum_pow_cycle3Matrix_eq_one (x y : Fin 3) :
    (∑ k ∈ Finset.Icc 1 (Fintype.card (Fin 3)), (cycle3Matrix ^ k)) x y = 1 := by
  have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hcard, hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Matrix.add_apply]
  have hp2 : ∀ a b : Fin 3, (cycle3Matrix ^ 2) a b = if b = a + 2 then 1 else 0 := fun a b ↦ by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]; fin_cases a <;> fin_cases b <;> simp
  have hp3 : ∀ a b : Fin 3, (cycle3Matrix ^ 3) a b = if b = a then 1 else 0 := fun a b ↦ by
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
    simp only [hp2, cycle3Matrix_apply]; fin_cases a <;> fin_cases b <;> simp
  rw [show (cycle3Matrix ^ 1) x y = cycle3Matrix x y from
    congrFun (congrFun (pow_one cycle3Matrix) x) y, hp2, hp3]
  fin_cases x <;> fin_cases y <;> simp
theorem isIrreducible_cycle3Matrix : cycle3Matrix.IsIrreducible := by
  refine (Matrix.isIrreducible_iff_exists_pow_pos isStochasticMatrix_cycle3Matrix.nonneg).mpr
    fun x y ↦ ?_
  have hsum : 0 < ∑ k ∈ Finset.Icc 1 (Fintype.card (Fin 3)), (cycle3Matrix ^ k) x y := by
    rw [← Matrix.sum_apply, sum_pow_cycle3Matrix_eq_one]; exact zero_lt_one
  obtain ⟨k, hk_mem, hk_pos⟩ := exists_pos_of_sum_pos hsum
  exact ⟨k, (Finset.mem_Icc.mp hk_mem).1, hk_pos⟩
private theorem probMass_empiricalMeasureOfFintype_eq {κ S : Type*} [Fintype κ] [Nonempty κ]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] (u : κ → S) (z : S) :
    probMass (empiricalMeasureOfFintype u) z =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, if u i = z then 1 else 0 := by
  rw [congrFun (probMass_def _) _, Measure.real,
    empiricalMeasureOfFintype_apply (measurableSet_singleton z), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun i _ ↦ by by_cases h : u i = z <;> simp [h]]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : u i = z <;> simp [h]
private theorem cycle3_urn_apply_one {n : ℕ} (u : Fin (n + 1) → Fin 3) (x : Fin 3) :
    stateIndepUrnKernel cycle3Matrix (empiricalMeasureOfFintype u) x 1 =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), if u i = 0 then 1 else 0 := by
  rw [stateIndepUrnKernel_apply, Fin.sum_univ_three]; simp only [cycle3Matrix_apply]; norm_num
  simpa [Fintype.card_fin] using probMass_empiricalMeasureOfFintype_eq u 0
private theorem cycle3_urn_apply_zero_of_no2 {n : ℕ} (u : Fin (n + 1) → Fin 3) (x : Fin 3)
    (hu : ∀ i : Fin (n + 1), u i ≠ 2) :
    stateIndepUrnKernel cycle3Matrix (empiricalMeasureOfFintype u) x 0 = 0 := by
  rw [stateIndepUrnKernel_apply, Fin.sum_univ_three]; simp only [cycle3Matrix_apply]; norm_num
  rw [probMass_empiricalMeasureOfFintype_eq,
    Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hu i), mul_zero]
/-- **Counterexample to the intermediate block-decay display**: for `cycle3Matrix` on `Fin 3`
($d = 3$) started at $x_0 = 0$ under `simcCanonicalLaw`, the minimum power sum
$\alpha = \inf_{x, y} \sum_{k=1}^3 (M^k)_{x, y}$ equals $1$ (so $1 - \alpha = 0$), whereas
$P(L^4(2) = 0) = 1 / 6 > (1 - \alpha) P(L^3(2) = 0)$. -/
theorem not_block_decay_cycle3Matrix :
    let α : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : Fin 3 × Fin 3 ↦
      (∑ k ∈ Finset.Icc 1 (Fintype.card (Fin 3)), (cycle3Matrix ^ k)) p.1 p.2)
    let P := simcCanonicalLaw (stateIndepUrnKernel cycle3Matrix)
      (isStochasticMatrix_stateIndepUrnKernel isStochasticMatrix_cycle3Matrix) 0
    α = 1 ∧ P.real {ω | probMass (empiricalMeasure ω 3) 2 = 0} = 1 / 6 ∧
      (1 - α) * P.real {ω | probMass (empiricalMeasure ω 2) 2 = 0} <
        P.real {ω | probMass (empiricalMeasure ω 3) 2 = 0} := by
  intro α P
  have hα : α = 1 := by
    simp_rw [α, sum_pow_cycle3Matrix_eq_one]
    exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ (0, 0)))
      (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
  let G := stateIndepUrnKernel cycle3Matrix
  let hG := isStochasticMatrix_stateIndepUrnKernel isStochasticMatrix_cycle3Matrix
  let u₀ : Fin 1 → Fin 3 := fun _ ↦ 0; let u₁ : Fin 2 → Fin 3 := Fin.snoc u₀ 1
  let u₂ : Fin 3 → Fin 3 := Fin.snoc u₁ 1; let u₃ : Fin 4 → Fin 3 := Fin.snoc u₂ 1
  have hu₀ : simcPrefixPMF G hG 0 0 u₀ = 1 := by simp [u₀]
  have hu₁ : simcPrefixPMF G hG 0 1 u₁ = 1 := by
    rw [simcPrefixPMF_succ_apply_snoc, hu₀, one_mul]
    have h1 : G (empiricalMeasureOfFintype u₀) (u₀ (Fin.last 0)) 1 = 1 := by
      have hs : (∑ i : Fin 1, if u₀ i = 0 then (1 : ℝ) else 0) = 1 := by simp [u₀]
      exact (cycle3_urn_apply_one u₀ _).trans (by rw [hs]; norm_num)
    rw [h1, ENNReal.ofReal_one]
  have hu₂ : simcPrefixPMF G hG 0 2 u₂ = ENNReal.ofReal (1 / 2) := by
    rw [simcPrefixPMF_succ_apply_snoc, hu₁, one_mul]
    have h2 : G (empiricalMeasureOfFintype u₁) (u₁ (Fin.last 1)) 1 = 1 / 2 := by
      have hs : (∑ i : Fin 2, if u₁ i = 0 then (1 : ℝ) else 0) = 1 := by
        simp only [Fin.isValue, Finset.sum_boole, Nat.cast_eq_one]; decide
      exact (cycle3_urn_apply_one u₁ _).trans (by rw [hs]; norm_num)
    rw [h2]
  have hu₃ : simcPrefixPMF G hG 0 3 u₃ = ENNReal.ofReal (1 / 6) := by
    rw [simcPrefixPMF_succ_apply_snoc, hu₂]
    have h3 : G (empiricalMeasureOfFintype u₂) (u₂ (Fin.last 2)) 1 = 1 / 3 := by
      have hs : (∑ i : Fin 3, if u₂ i = 0 then (1 : ℝ) else 0) = 1 := by
        simp only [Fin.isValue, Finset.sum_boole, Nat.cast_eq_one]; decide
      exact (cycle3_urn_apply_one u₂ _).trans (by rw [hs]; norm_num)
    rw [h3, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hno_step0 : ∀ {n : ℕ} (w : Fin (n + 2) → Fin 3), (∀ i : Fin (n + 2), w i ≠ 2) →
      w (Fin.last (n + 1)) = 0 → simcPrefixPMF G hG 0 (n + 1) w = 0 := fun w hw hlast ↦ by
    rw [simcPrefixPMF_succ_apply]
    have hz : G (empiricalMeasureOfFintype (Fin.init w)) (w (Fin.castSucc (Fin.last _)))
        (w (Fin.last _)) = 0 := by
      rw [hlast]; exact cycle3_urn_apply_zero_of_no2 (Fin.init w) _ fun j ↦ hw j.castSucc
    rw [hz, ENNReal.ofReal_zero, mul_zero]
  have hzero_other : ∀ w : Fin 4 → Fin 3, (∀ i : Fin 4, w i ≠ 2) → w ≠ u₃ →
      simcPrefixPMF G hG 0 3 w = 0 := fun w hw hne ↦ by
    have h1_or_0 : ∀ i : Fin 4, w i ≠ 1 → w i = 0 := fun i hi1 ↦ by
      have hi2 := hw i; generalize hx : w i = x at hi1 hi2; fin_cases x <;> simp_all
    by_cases hw3 : w 3 = 1
    · by_cases hw2 : w 2 = 1
      · by_cases hw1 : w 1 = 1
        · by_cases hw0 : w 0 = 0
          · refine absurd (funext fun i ↦ ?_) hne; fin_cases i; exacts [hw0, hw1, hw2, hw3]
          · rw [simcPrefixPMF_succ_apply, simcPrefixPMF_succ_apply, simcPrefixPMF_succ_apply]
            have hz0 : simcPrefixPMF G hG 0 0 (Fin.init (Fin.init (Fin.init w))) = 0 := by
              rw [simcPrefixPMF_zero, PMF.pure_apply]; split_ifs with h
              · exact absurd (congrFun h 0) hw0
              · rfl
            rw [hz0]; simp
        · rw [simcPrefixPMF_succ_apply, simcPrefixPMF_succ_apply]
          simp [hno_step0 (Fin.init (Fin.init w)) (fun j ↦ hw j.castSucc.castSucc) (h1_or_0 1 hw1)]
      · rw [simcPrefixPMF_succ_apply]
        simp [hno_step0 (Fin.init w) (fun j ↦ hw j.castSucc) (h1_or_0 2 hw2)]
    · exact hno_step0 w hw (h1_or_0 3 hw3)
  have hP4 : P.real {ω | probMass (empiricalMeasure ω 3) 2 = 0} = 1 / 6 := by
    let π₃ : (ℕ → Fin 3) → (Fin 4 → Fin 3) := fun ω i ↦ ω i
    have hπ₃ : Measurable π₃ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    let S₃ : Set (Fin 4 → Fin 3) := {w | ∀ i : Fin 4, w i ≠ 2}
    have hpre : {ω : ℕ → Fin 3 | probMass (empiricalMeasure ω 3) 2 = 0} = π₃ ⁻¹' S₃ := by
      ext ω; have hnn := probMass_nonneg (empiricalMeasure ω 3) 2
      have h0_iff : probMass (empiricalMeasure ω 3) 2 = 0 ↔
          ¬ 0 < probMass (empiricalMeasure ω 3) 2 :=
        ⟨fun h hp ↦ by linarith, fun h ↦ le_antisymm (not_lt.mp h) hnn⟩
      rw [Set.mem_ofPred_eq, h0_iff, probMass_empiricalMeasure_pos_iff]
      simp only [not_exists, not_and, S₃, π₃, Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun h i ↦ h i.1 (Nat.le_of_lt_succ i.2), fun h i hi ↦ h ⟨i, Nat.lt_succ_of_le hi⟩⟩
    rw [hpre, ← map_measureReal_apply hπ₃ MeasurableSet.of_discrete]
    change ((simcCanonicalLaw G hG 0).map π₃).real S₃ = 1 / 6
    rw [map_prefix_simcCanonicalLaw, Measure.real, PMF.toMeasure_apply_fintype]
    have hu₃_mem : u₃ ∈ S₃ := fun i ↦ by fin_cases i <;> decide
    have hsum_eq : (∑ w : Fin 4 → Fin 3, S₃.indicator (simcPrefixPMF G hG 0 3) w) =
        ENNReal.ofReal (1 / 6) := by
      rw [Finset.sum_eq_single u₃]
      · simp [Set.indicator_of_mem hu₃_mem, hu₃]
      · intro w _ hw_ne; by_cases hwS : w ∈ S₃
        · simp [Set.indicator_of_mem hwS, hzero_other w hwS hw_ne]
        · simp [Set.indicator_of_notMem hwS]
      · intro hnot; exact absurd (Finset.mem_univ u₃) hnot
    rw [hsum_eq, ENNReal.toReal_ofReal (by norm_num)]
  refine ⟨hα, hP4, ?_⟩; rw [hα, sub_self, zero_mul, hP4]; norm_num
end StateIndepUrn

/-! ### 4. Generalized QSD Kernels and Personalized PageRank -/

section GeneralizedQSDAndPageRank
/-- Generalized QSD kernel map $G(m)_{x, y} = P_{x, y} + P_{x, 0} \sum_{z \in S} m(z) M^x(z, y)$. -/
noncomputable def genQsdKernel {S : Type*} [Fintype S] [MeasurableSpace S]
    (P : Matrix (Option S) (Option S) ℝ) (M : S → Matrix S S ℝ) (m : ProbabilityMeasure S) :
    Matrix S S ℝ :=
  Matrix.of fun x y ↦ P (some x) (some y) + P (some x) none * ∑ z : S, probMass m z * M x z y
@[simp] theorem genQsdKernel_apply {S : Type*} [Fintype S] [MeasurableSpace S]
    (P : Matrix (Option S) (Option S) ℝ) (M : S → Matrix S S ℝ) (m : ProbabilityMeasure S)
    (x y : S) : genQsdKernel P M m x y =
      P (some x) (some y) + P (some x) none * ∑ z : S, probMass m z * M x z y := rfl
@[simp] theorem genQsdKernel_one {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    (P : Matrix (Option S) (Option S) ℝ) (m : ProbabilityMeasure S) :
    genQsdKernel P (fun _ ↦ 1) m = qsdSimcKernel P m := by
  ext x y; simp only [genQsdKernel_apply, qsdSimcKernel_apply, Matrix.one_apply]; congr 2
  have hite : ∀ z : S, probMass m z * (if z = y then (1 : ℝ) else 0) =
      if z = y then probMass m z else 0 := fun z ↦ by split_ifs <;> ring
  simp_rw [hite]; simp
/-- Each evaluation of `genQsdKernel P M` is row-stochastic when $P$ and all $M^x$ are. -/
theorem isStochasticMatrix_genQsdKernel {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix (Option S) (Option S) ℝ} (hP : IsStochasticMatrix P)
    {M : S → Matrix S S ℝ} (hM : ∀ x, IsStochasticMatrix (M x)) (m : ProbabilityMeasure S) :
    IsStochasticMatrix (genQsdKernel P M m) := by
  refine ⟨fun x y ↦ add_nonneg (hP.nonneg (some x) (some y)) (mul_nonneg (hP.nonneg (some x) none)
    (Finset.sum_nonneg fun z _ ↦ mul_nonneg (probMass_nonneg m z) ((hM x).nonneg z y))), fun x ↦ ?_⟩
  simp_rw [genQsdKernel_apply]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, (hM x).row_sum, mul_one, sum_probMass m, mul_one]; rw [add_comm]
  simpa [Fintype.sum_option] using hP.row_sum (some x)
/-- Every self-interacting Markov chain driven by `genQsdKernel P M` with irreducible `subKernel P`
and irreducible kernels $M^x$ satisfies `IsRegularSelfInteractingModel` with `qsdAdjacency P`. -/
theorem isRegularSelfInteractingModel_genQsdKernel {S Ω : Type*} [Fintype S] [Nonempty S]
    [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace Ω] {P : Matrix (Option S) (Option S) ℝ} (hP : IsStochasticMatrix P)
    (hirrP : (subKernel P).IsIrreducible) {M : S → Matrix S S ℝ}
    (hM : ∀ x, IsStochasticMatrix (M x)) (hirrM : ∀ x, (M x).IsIrreducible) {x₀ : S}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain (genQsdKernel P M) x₀ μ X) :
    IsRegularSelfInteractingModel (genQsdKernel P M) (qsdAdjacency P) x₀ μ X := by
  classical
  have hG : ∀ m, IsStochasticMatrix (genQsdKernel P M m) := isStochasticMatrix_genQsdKernel hP hM
  have hAff : IsKernelAffine (genQsdKernel P M) := fun κ _ _ m₁ m₂ ↦ by
    ext x y; simp only [genQsdKernel_apply, probMass_convexCombProb, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    have hlin : (∑ z : S, (κ * probMass m₁ z + (1 - κ) * probMass m₂ z) * M x z y) =
        κ * (∑ z : S, probMass m₁ z * M x z y) + (1 - κ) * (∑ z : S, probMass m₂ z * M x z y) := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hlin]; ring
  have hLip : IsKernelLipschitz (genQsdKernel P M) := hAff.isKernelLipschitz hG
  have hA_adj : IsAdjacencyMatrix (qsdAdjacency P) := fun x y ↦ by
    simp only [qsdAdjacency_apply]; split_ifs <;> simp
  have hA_irr : (qsdAdjacency P).IsIrreducible :=
    isIrreducible_of_pos_imp_pos hirrP hA_adj.nonneg fun x y hpos ↦ by
      rw [subKernel_apply] at hpos
      have hsum_pos := add_pos_of_pos_of_nonneg hpos (hP.nonneg (some x) none)
      rw [qsdAdjacency_apply, ite_eq_left_iff.mpr fun h ↦ absurd hsum_pos h]; exact zero_lt_one
  have hA_comp : IsCompatibleAdjacency (genQsdKernel P M) (qsdAdjacency P) := ⟨hA_adj,
    fun x y h0 m ↦ by
      simp only [qsdAdjacency_apply, ite_eq_right_iff, one_ne_zero, imp_false, not_lt] at h0
      have hxy : P (some x) (some y) = 0 :=
        le_antisymm (by linarith [hP.nonneg (some x) none]) (hP.nonneg (some x) (some y))
      have hx0 : P (some x) none = 0 :=
        le_antisymm (by linarith [hP.nonneg (some x) (some y)]) (hP.nonneg (some x) none)
      simp [genQsdKernel_apply, hxy, hx0]⟩
  have hcomm : HasCommunicationStructure (genQsdKernel P M) (qsdAdjacency P) := by
    let hfin := (posSupport (qsdAdjacency P)).toFinite; let suppFin := hfin.toFinset
    have hsupp_ne : suppFin.Nonempty := by
      let x₁ := Classical.arbitrary S; obtain ⟨y₁, hy₁⟩ := exists_row_pos_of_isIrreducible hA_irr x₁
      exact ⟨(x₁, y₁), hfin.mem_toFinset.mpr ((hA_adj x₁ y₁).resolve_left fun h0 ↦ by linarith)⟩
    let cP : ℝ := suppFin.inf' hsupp_ne (fun p ↦ P (some p.1) (some p.2) + P (some p.1) none)
    have hcP_pos : 0 < cP := (Finset.lt_inf'_iff _).mpr fun p hp ↦ by
      have hmem : qsdAdjacency P p.1 p.2 = 1 := hfin.mem_toFinset.mp hp
      simpa only [qsdAdjacency_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not] using hmem
    let cM : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : S × S ↦ ∑ z : S, M p.1 z p.2)
    have hcM_pos : 0 < cM := (Finset.lt_inf'_iff _).mpr fun p _ ↦
      col_sum_pos_of_isIrreducible (hirrM p.1) p.2
    have hcM_le_one : cM ≤ 1 := by
      by_contra hgt; push Not at hgt; let x₁ := Classical.arbitrary S
      have hlt : ∑ _y : S, (1 : ℝ) < ∑ y : S, ∑ z : S, M x₁ z y :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ ↦
          hgt.trans_le (Finset.inf'_le (fun p : S × S ↦ ∑ z : S, M p.1 z p.2)
            (Finset.mem_univ (x₁, y)))
      have heq : ∑ y : S, ∑ z : S, M x₁ z y = ∑ _y : S, (1 : ℝ) := by
        rw [Finset.sum_comm]; simp_rw [(hM x₁).row_sum]
      exact hlt.ne heq.symm
    refine ⟨hA_adj, hA_irr, hA_comp, cP * cM, mul_pos hcP_pos hcM_pos, fun x y hxy m ↦ ?_⟩
    have hcP_le : cP ≤ P (some x) (some y) + P (some x) none :=
      Finset.inf'_le (fun p : S × S ↦ P (some p.1) (some p.2) + P (some p.1) none)
        (hfin.mem_toFinset.mpr hxy)
    have hcM_le : cM ≤ ∑ z : S, M x z y :=
      Finset.inf'_le (fun p : S × S ↦ ∑ z : S, M p.1 z p.2) (Finset.mem_univ (x, y))
    have hprod_le_one : cM * minProbMass m ≤ 1 :=
      (mul_le_mul hcM_le_one (minProbMass_le_one m) (minProbMass_nonneg m) zero_le_one).trans_eq
        (one_mul 1)
    have hcol_le : cM * minProbMass m ≤ ∑ z : S, probMass m z * M x z y := by
      calc cM * minProbMass m ≤ (∑ z : S, M x z y) * minProbMass m :=
            mul_le_mul_of_nonneg_right hcM_le (minProbMass_nonneg m)
        _ = ∑ z : S, minProbMass m * M x z y := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ ∑ z : S, probMass m z * M x z y := Finset.sum_le_sum fun z _ ↦
              mul_le_mul_of_nonneg_right (minProbMass_le m z) ((hM x).nonneg z y)
    calc (cP * cM) * minProbMass m = cP * (cM * minProbMass m) := mul_assoc _ _ _
      _ ≤ (P (some x) (some y) + P (some x) none) * (cM * minProbMass m) :=
          mul_le_mul_of_nonneg_right hcP_le (mul_nonneg hcM_pos.le (minProbMass_nonneg m))
      _ = P (some x) (some y) * (cM * minProbMass m) + P (some x) none * (cM * minProbMass m) :=
          add_mul _ _ _
      _ ≤ P (some x) (some y) * 1 + P (some x) none * ∑ z : S, probMass m z * M x z y :=
          add_le_add (mul_le_mul_of_nonneg_left hprod_le_one (hP.nonneg (some x) (some y)))
            (mul_le_mul_of_nonneg_left hcol_le (hP.nonneg (some x) none))
      _ = genQsdKernel P M m x y := by simp
  have hG_irr : ∀ m : ProbabilityMeasure S, (genQsdKernel P M m).IsIrreducible := fun m ↦
    isIrreducible_of_pos_imp_pos hirrP (hG m).nonneg fun x y hpos ↦
      add_pos_of_pos_of_nonneg hpos (mul_nonneg (hP.nonneg (some x) none)
        (Finset.sum_nonneg fun z _ ↦ mul_nonneg (probMass_nonneg m z) ((hM x).nonneg z y)))
  have hpow_dom : ∀ (m : ProbabilityMeasure S) (j : ℕ) (x y : S),
      ((subKernel P) ^ j) x y ≤ ((genQsdKernel P M m) ^ j) x y := by
    intro m j; induction j with
    | zero => intro _ _; simp
    | succ k ih =>
      intro x y; rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_le_sum fun z _ ↦ mul_le_mul (ih x z) ?_ (hirrP.nonneg z y)
        (Matrix.pow_apply_nonneg (hG m).nonneg k x z)
      simp only [subKernel_apply, genQsdKernel_apply]
      have hnn : 0 ≤ P (some z) none * ∑ w : S, probMass m w * M z w y :=
        mul_nonneg (hP.nonneg (some z) none)
          (Finset.sum_nonneg fun w _ ↦ mul_nonneg (probMass_nonneg m w) ((hM z).nonneg w y))
      linarith
  exact ⟨hG, hX, hAff, hcomm, hasPositiveFixedPoint_of_forall_isIrreducible hG hLip hG_irr,
    hasEmpiricalNondegeneracy_of_uniform_pow_pos hG hLip hX Fintype.card_pos fun m x y ↦
      lt_of_lt_of_le (sum_pow_pos_of_isIrreducible hirrP x y) (by
        simp_rw [Matrix.sum_apply]; exact Finset.sum_le_sum fun j _ ↦ hpow_dom m j x y)⟩
/-- Out-degree $D_x^+ = \sum_{y \in S} \mathcal{V}(x, y)$ of webpage $x$ in `V_links`. -/
def webOutDegree {S : Type*} [Fintype S] (V_links : Matrix S S ℝ) (x : S) : ℝ :=
  ∑ y : S, V_links x y
/-- Normalized hyperlink transition matrix $Q_{x, y} = \mathcal{V}(x, y) / D_x^+$. -/
noncomputable def webLinkKernel {S : Type*} [Fintype S] (V_links : Matrix S S ℝ) : Matrix S S ℝ :=
  Matrix.of fun x y ↦ V_links x y / webOutDegree V_links x
@[simp] theorem webLinkKernel_apply {S : Type*} [Fintype S] (V_links : Matrix S S ℝ) (x y : S) :
    webLinkKernel V_links x y = V_links x y / webOutDegree V_links x := rfl
theorem isStochasticMatrix_webLinkKernel {S : Type*} [Fintype S] {V_links : Matrix S S ℝ}
    (hV_nn : ∀ x y, 0 ≤ V_links x y) (hdeg : ∀ x, 0 < webOutDegree V_links x) :
    IsStochasticMatrix (webLinkKernel V_links) := by
  refine ⟨fun x y ↦ div_nonneg (hV_nn x y) (hdeg x).le, fun x ↦ ?_⟩
  simp_rw [webLinkKernel_apply]; rw [← Finset.sum_div]; exact div_self (hdeg x).ne'
/-- Personalized PageRank self-interacting transition map
$G(m)_{x, y} = (1 - \alpha_x) Q_{x, y} + \alpha_x (\theta q_y + (1 - \theta) (m M^x)_y)$. -/
noncomputable def personalizedPageRankKernel {S : Type*} [Fintype S] [MeasurableSpace S]
    (V_links : Matrix S S ℝ) (α : S → ℝ) (θ : ℝ) (q : ProbabilityMeasure S)
    (M : S → Matrix S S ℝ) (m : ProbabilityMeasure S) : Matrix S S ℝ :=
  Matrix.of fun x y ↦ (1 - α x) * webLinkKernel V_links x y +
    α x * (θ * probMass q y + (1 - θ) * ∑ z : S, probMass m z * M x z y)
@[simp] theorem personalizedPageRankKernel_apply {S : Type*} [Fintype S] [MeasurableSpace S]
    (V_links : Matrix S S ℝ) (α : S → ℝ) (θ : ℝ) (q : ProbabilityMeasure S)
    (M : S → Matrix S S ℝ) (m : ProbabilityMeasure S) (x y : S) :
    personalizedPageRankKernel V_links α θ q M m x y = (1 - α x) * webLinkKernel V_links x y +
      α x * (θ * probMass q y + (1 - θ) * ∑ z : S, probMass m z * M x z y) := rfl
/-- Absorbing-state transition matrix $P$ on `Option S` representing the PageRank damping and
teleportation part $P_{x, y} = (1 - \alpha_x) Q_{x, y} + \theta \alpha_x q_y$,
$P_{x, 0} = \alpha_x (1 - \theta)$. -/
noncomputable def pprOptionMatrix {S : Type*} [Fintype S] [MeasurableSpace S]
    (V_links : Matrix S S ℝ) (α : S → ℝ) (θ : ℝ) (q : ProbabilityMeasure S) :
    Matrix (Option S) (Option S) ℝ :=
  Matrix.of fun u v ↦ match u, v with
    | none, none => 1 | none, some _ => 0 | some x, none => α x * (1 - θ)
    | some x, some y => (1 - α x) * webLinkKernel V_links x y + θ * α x * probMass q y
/-- Decomposition of `personalizedPageRankKernel` as `genQsdKernel (pprOptionMatrix ...) M`. -/
theorem personalizedPageRankKernel_eq_genQsdKernel {S : Type*} [Fintype S] [MeasurableSpace S]
    (V_links : Matrix S S ℝ) (α : S → ℝ) (θ : ℝ) (q : ProbabilityMeasure S)
    (M : S → Matrix S S ℝ) : personalizedPageRankKernel V_links α θ q M =
      genQsdKernel (pprOptionMatrix V_links α θ q) M := by
  ext m x y
  simp only [personalizedPageRankKernel_apply, genQsdKernel_apply, pprOptionMatrix, Matrix.of_apply]
  ring
theorem isStochasticMatrix_pprOptionMatrix {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {V_links : Matrix S S ℝ} (hV_nn : ∀ x y, 0 ≤ V_links x y)
    (hdeg : ∀ x, 0 < webOutDegree V_links x) {α : S → ℝ} (hα : ∀ x, 0 < α x ∧ α x < 1)
    {θ : ℝ} (hθ : 0 < θ ∧ θ ≤ 1) (q : ProbabilityMeasure S) :
    IsStochasticMatrix (pprOptionMatrix V_links α θ q) := by
  have hQ := isStochasticMatrix_webLinkKernel hV_nn hdeg
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · cases u <;> cases v <;> simp only [pprOptionMatrix, Matrix.of_apply]
    · exact zero_le_one
    · exact le_rfl
    · exact mul_nonneg (hα _).1.le (sub_nonneg.mpr hθ.2)
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hα _).2.le) (hQ.nonneg _ _))
        (mul_nonneg (mul_nonneg hθ.1.le (hα _).1.le) (probMass_nonneg q _))
  · cases u with
    | none => simp [Fintype.sum_option, pprOptionMatrix]
    | some x =>
      rw [Fintype.sum_option]; simp only [pprOptionMatrix, Matrix.of_apply]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hQ.row_sum x,
        sum_probMass q]; ring
theorem isIrreducible_subKernel_pprOptionMatrix {S : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {V_links : Matrix S S ℝ} (hV_nn : ∀ x y, 0 ≤ V_links x y)
    (hdeg : ∀ x, 0 < webOutDegree V_links x) {α : S → ℝ} (hα : ∀ x, 0 < α x ∧ α x < 1)
    {θ : ℝ} (hθ : 0 < θ ∧ θ ≤ 1) {q : ProbabilityMeasure S} (hq : IsStrictlyPositiveProb q) :
    (subKernel (pprOptionMatrix V_links α θ q)).IsIrreducible := by
  have hP := isStochasticMatrix_pprOptionMatrix hV_nn hdeg hα hθ q
  have hQ := isStochasticMatrix_webLinkKernel hV_nn hdeg
  refine ⟨fun x y ↦ hP.nonneg (some x) (some y), fun x y ↦ ?_⟩
  have hpos : 0 < subKernel (pprOptionMatrix V_links α θ q) x y := by
    simp only [subKernel_apply, pprOptionMatrix, Matrix.of_apply]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (hα x).2.le) (hQ.nonneg x y))
      (mul_pos (mul_pos hθ.1 (hα x).1) (hq y))
  exact ⟨@Quiver.Hom.toPath S (subKernel (pprOptionMatrix V_links α θ q)).toQuiver x y ⟨hpos⟩,
    Nat.one_pos⟩
theorem qsdAdjacency_pprOptionMatrix_eq_allOnes {S : Type*} [Fintype S]
    [MeasurableSpace S] {V_links : Matrix S S ℝ} (hV_nn : ∀ x y, 0 ≤ V_links x y)
    (hdeg : ∀ x, 0 < webOutDegree V_links x) {α : S → ℝ} (hα : ∀ x, 0 < α x ∧ α x < 1)
    {θ : ℝ} (hθ : 0 < θ ∧ θ ≤ 1) {q : ProbabilityMeasure S} (hq : IsStrictlyPositiveProb q) :
    qsdAdjacency (pprOptionMatrix V_links α θ q) = allOnesAdjacency S := by
  classical
  have hQ := isStochasticMatrix_webLinkKernel hV_nn hdeg
  ext x y; rw [qsdAdjacency_apply, allOnesAdjacency_apply]
  have hpos : 0 < pprOptionMatrix V_links α θ q (some x) (some y) +
      pprOptionMatrix V_links α θ q (some x) none := by
    simp only [pprOptionMatrix, Matrix.of_apply]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (hα x).2.le) (hQ.nonneg x y))
        (mul_pos (mul_pos hθ.1 (hα x).1) (hq y)))
      (mul_nonneg (hα x).1.le (sub_nonneg.mpr hθ.2))
  exact ite_eq_left_iff.mpr fun h ↦ absurd hpos h
/-- Every Personalized PageRank self-interacting Markov chain with positive out-degrees,
$\alpha_x \in (0, 1)$, $\theta \in (0, 1]$, strictly positive teleportation measure $q$, and
irreducible preference kernels $M^x$ satisfies `IsRegularSelfInteractingModel`. -/
theorem isRegularSelfInteractingModel_personalizedPageRankKernel {S Ω : Type*} [Fintype S]
    [Nonempty S] [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace Ω] {V_links : Matrix S S ℝ} (hV_nn : ∀ x y, 0 ≤ V_links x y)
    (hdeg : ∀ x, 0 < webOutDegree V_links x) {α : S → ℝ} (hα : ∀ x, 0 < α x ∧ α x < 1)
    {θ : ℝ} (hθ : 0 < θ ∧ θ ≤ 1) {q : ProbabilityMeasure S} (hq : IsStrictlyPositiveProb q)
    {M : S → Matrix S S ℝ} (hM : ∀ x, IsStochasticMatrix (M x))
    (hirrM : ∀ x, (M x).IsIrreducible) {x₀ : S} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → S}
    (hX : IsSelfInteractingChain (personalizedPageRankKernel V_links α θ q M) x₀ μ X) :
    IsRegularSelfInteractingModel (personalizedPageRankKernel V_links α θ q M)
      (allOnesAdjacency S) x₀ μ X := by
  rw [personalizedPageRankKernel_eq_genQsdKernel] at hX ⊢
  rw [← qsdAdjacency_pprOptionMatrix_eq_allOnes hV_nn hdeg hα hθ hq]
  exact isRegularSelfInteractingModel_genQsdKernel
    (isStochasticMatrix_pprOptionMatrix hV_nn hdeg hα hθ q)
    (isIrreducible_subKernel_pprOptionMatrix hV_nn hdeg hα hθ hq) hM hirrM hX
end GeneralizedQSDAndPageRank

/-! ### 5. Edge-Reinforced Random Walk on a Connected Undirected Graph -/

section EdgeReinforcedRandomWalk
/-- Directed-edge state space $\Delta^o = \{(x, y) \in V \times V : G.\mathrm{Adj}\,x\,y\}$. -/
abbrev DirectedEdge {V : Type*} (G_graph : SimpleGraph V) : Type _ :=
  {e : V × V // G_graph.Adj e.1 e.2}
/-- Reversed directed edge $z^r = (z_2, z_1)$ in `DirectedEdge G_graph`. -/
def revEdge {V : Type*} {G_graph : SimpleGraph V} (z : DirectedEdge G_graph) : DirectedEdge G_graph
    := ⟨(z.1.2, z.1.1), z.2.symm⟩
@[simp] theorem revEdge_revEdge {V : Type*} {G_graph : SimpleGraph V} (z : DirectedEdge G_graph) :
    revEdge (revEdge z) = z := by ext <;> rfl
theorem revEdge_involutive {V : Type*} {G_graph : SimpleGraph V} :
    Function.Involutive (revEdge (G_graph := G_graph)) := revEdge_revEdge
/-- Symmetrized undirected edge weight $\hat m(z) = \frac{1}{2}(m(z) + m(z^r))$. -/
noncomputable def symEdgeMass {V : Type*} {G_graph : SimpleGraph V} [MeasurableSpace V]
    (m : ProbabilityMeasure (DirectedEdge G_graph)) (z : DirectedEdge G_graph) : ℝ :=
  (probMass m z + probMass m (revEdge z)) / 2
theorem symEdgeMass_nonneg {V : Type*} {G_graph : SimpleGraph V} [MeasurableSpace V]
    (m : ProbabilityMeasure (DirectedEdge G_graph)) (z : DirectedEdge G_graph) :
    0 ≤ symEdgeMass m z :=
  div_nonneg (add_nonneg (probMass_nonneg m z) (probMass_nonneg m (revEdge z))) zero_le_two
theorem sum_symEdgeMass {V : Type*} [Fintype V] {G_graph : SimpleGraph V} [DecidableRel G_graph.Adj]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (m : ProbabilityMeasure (DirectedEdge G_graph)) :
    ∑ z : DirectedEdge G_graph, symEdgeMass m z = 1 := by
  have hrev_sum : ∑ z : DirectedEdge G_graph, probMass m (revEdge z) =
      ∑ z : DirectedEdge G_graph, probMass m z :=
    revEdge_involutive.bijective.sum_comp (fun z ↦ probMass m z)
  simp_rw [symEdgeMass, ← Finset.sum_div, Finset.sum_add_distrib, hrev_sum, sum_probMass m]
  norm_num
/-- Directed-edge line-graph adjacency matrix $A(z, \tilde z) = \mathbf{1}_{\{z_2 = \tilde z_1\}}$.
-/
def edgeLineAdjacency {V : Type*} [DecidableEq V] (G_graph : SimpleGraph V) :
    Matrix (DirectedEdge G_graph) (DirectedEdge G_graph) ℝ :=
  Matrix.of fun z z' ↦ if z.1.2 = z'.1.1 then 1 else 0
@[simp] theorem edgeLineAdjacency_apply {V : Type*} [DecidableEq V] (G_graph : SimpleGraph V)
    (z z' : DirectedEdge G_graph) :
    edgeLineAdjacency G_graph z z' = if z.1.2 = z'.1.1 then 1 else 0 := rfl
theorem isAdjacencyMatrix_edgeLineAdjacency {V : Type*} [DecidableEq V]
    (G_graph : SimpleGraph V) : IsAdjacencyMatrix (edgeLineAdjacency G_graph) := fun z z' ↦ by
  simp only [edgeLineAdjacency_apply]; split_ifs <;> simp
/-- Every nontrivial connected simple graph has a nonempty directed-edge set. -/
theorem nonempty_directedEdge_of_connected {V : Type*} [Nontrivial V] {G_graph : SimpleGraph V}
    (hconn : G_graph.Connected) : Nonempty (DirectedEdge G_graph) := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨w, hadj, _⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne huv (hconn u v).some
  exact ⟨⟨(u, w), hadj⟩⟩
/-- If $G$ is connected, then the directed-edge adjacency matrix `edgeLineAdjacency G` is
irreducible. -/
theorem isIrreducible_edgeLineAdjacency {V : Type*} [DecidableEq V] {G_graph : SimpleGraph V}
    (hconn : G_graph.Connected) : (edgeLineAdjacency G_graph).IsIrreducible := by
  refine ⟨(isAdjacencyMatrix_edgeLineAdjacency G_graph).nonneg, fun z z' ↦ ?_⟩
  let Q : Quiver (DirectedEdge G_graph) := (edgeLineAdjacency G_graph).toQuiver
  suffices ∀ {y x : V} (_ : G_graph.Walk y x) (e e' : DirectedEdge G_graph),
      e.1.2 = x → e'.1.1 = y →
      ∃ p : @Quiver.Path _ Q e e', 0 < @Quiver.Path.length _ Q e e' p from
    this (hconn z'.1.1 z.1.2).some z z' rfl rfl
  intro y x w; induction w with
  | nil =>
    intro e e' he he'; have hpos : 0 < edgeLineAdjacency G_graph e e' := by
      rw [edgeLineAdjacency_apply, ite_eq_left_iff.mpr fun h ↦ absurd (he.trans he'.symm) h]
      exact zero_lt_one
    exact ⟨@Quiver.Hom.toPath _ Q e e' ⟨hpos⟩, Nat.one_pos⟩
  | @cons a b c hadj wrest ih =>
    intro e e' he he'; let emid : DirectedEdge G_graph := ⟨(b, a), hadj.symm⟩
    obtain ⟨p_rest, _⟩ := ih e emid he rfl
    have hstep : 0 < edgeLineAdjacency G_graph emid e' := by
      rw [edgeLineAdjacency_apply, ite_eq_left_iff.mpr fun h ↦ absurd he'.symm h]
      exact zero_lt_one
    exact ⟨@Quiver.Path.cons _ Q e emid e' p_rest ⟨hstep⟩, Nat.succ_pos _⟩
private theorem row_sum_edgeLineAdjacency {V : Type*} [Fintype V] [DecidableEq V]
    (G_graph : SimpleGraph V) [DecidableRel G_graph.Adj] (z : DirectedEdge G_graph) :
    ∑ z' : DirectedEdge G_graph, edgeLineAdjacency G_graph z z' = (G_graph.degree z.1.2 : ℝ) := by
  simp_rw [edgeLineAdjacency_apply]; rw [Finset.sum_boole]; congr 1
  rw [← G_graph.card_neighborFinset_eq_degree z.1.2]
  refine Finset.card_bij (fun z' _ ↦ z'.1.2)
    (fun z' hz' ↦ (G_graph.mem_neighborFinset z.1.2 z'.1.2).mpr
      ((Finset.mem_filter.mp hz').2 ▸ z'.2))
    (fun z₁ hz₁ z₂ hz₂ h2 ↦ Subtype.ext (Prod.ext
      ((Finset.mem_filter.mp hz₁).2.symm.trans (Finset.mem_filter.mp hz₂).2) h2))
    (fun y hy ↦ ⟨⟨(z.1.2, y), (G_graph.mem_neighborFinset z.1.2 y).mp hy⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
/-- Self-interacting transition map on `DirectedEdge G_graph` for the edge-reinforced random walk
with reinforcement weight $\delta \in (0, 1)$. -/
noncomputable def edgeReinforcedKernel {V : Type*} [Fintype V] [DecidableEq V]
    (G_graph : SimpleGraph V) [DecidableRel G_graph.Adj] [MeasurableSpace V] (δ : ℝ)
    (m : ProbabilityMeasure (DirectedEdge G_graph)) :
    Matrix (DirectedEdge G_graph) (DirectedEdge G_graph) ℝ :=
  Matrix.of fun z z' ↦ edgeLineAdjacency G_graph z z' *
    (δ * symEdgeMass m z' + (G_graph.degree z.1.2 : ℝ)⁻¹ *
      (1 - δ * ∑ zBar : DirectedEdge G_graph,
        symEdgeMass m zBar * edgeLineAdjacency G_graph z zBar))
@[simp] theorem edgeReinforcedKernel_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G_graph : SimpleGraph V) [DecidableRel G_graph.Adj] [MeasurableSpace V] (δ : ℝ)
    (m : ProbabilityMeasure (DirectedEdge G_graph)) (z z' : DirectedEdge G_graph) :
    edgeReinforcedKernel G_graph δ m z z' = edgeLineAdjacency G_graph z z' *
      (δ * symEdgeMass m z' + (G_graph.degree z.1.2 : ℝ)⁻¹ *
        (1 - δ * ∑ zBar : DirectedEdge G_graph,
          symEdgeMass m zBar * edgeLineAdjacency G_graph z zBar)) := rfl
private theorem sum_symEdgeMass_mul_edgeLineAdjacency_le_one {V : Type*} [Fintype V]
    [DecidableEq V] (G_graph : SimpleGraph V) [DecidableRel G_graph.Adj] [MeasurableSpace V]
    [MeasurableSingletonClass V] (m : ProbabilityMeasure (DirectedEdge G_graph))
    (z : DirectedEdge G_graph) :
    ∑ zBar : DirectedEdge G_graph, symEdgeMass m zBar * edgeLineAdjacency G_graph z zBar ≤ 1 := by
  calc ∑ zBar : DirectedEdge G_graph, symEdgeMass m zBar * edgeLineAdjacency G_graph z zBar
      ≤ ∑ zBar : DirectedEdge G_graph, symEdgeMass m zBar * 1 := Finset.sum_le_sum fun zBar _ ↦
        mul_le_mul_of_nonneg_left (by simp only [edgeLineAdjacency_apply]; split_ifs <;> norm_num)
          (symEdgeMass_nonneg m zBar)
    _ = 1 := by simp_rw [mul_one]; exact sum_symEdgeMass m
private theorem edgeReinforcedKernel_ge_mul_adjacency {V : Type*} [Fintype V] [DecidableEq V]
    (G_graph : SimpleGraph V) [DecidableRel G_graph.Adj] [MeasurableSpace V]
    [MeasurableSingletonClass V] {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (m : ProbabilityMeasure (DirectedEdge G_graph)) (z z' : DirectedEdge G_graph) :
    ((1 - δ) / (Fintype.card V : ℝ)) * edgeLineAdjacency G_graph z z' ≤
      edgeReinforcedKernel G_graph δ m z z' := by
  rcases isAdjacencyMatrix_edgeLineAdjacency G_graph z z' with h0 | h1
  · rw [edgeReinforcedKernel_apply, h0, mul_zero, zero_mul]
  · rw [edgeReinforcedKernel_apply, h1, mul_one, one_mul]
    have hdeg_pos : (0 : ℝ) < (G_graph.degree z.1.2 : ℝ) := Nat.cast_pos.mpr z.2.degree_pos_right
    have hdeg_le : (G_graph.degree z.1.2 : ℝ) ≤ (Fintype.card V : ℝ) :=
      Nat.cast_le.mpr (G_graph.degree_lt_card_verts z.1.2).le
    have hsum_le := sum_symEdgeMass_mul_edgeLineAdjacency_le_one G_graph m z
    have h1sub : 1 - δ ≤ 1 - δ * ∑ zBar : DirectedEdge G_graph,
        symEdgeMass m zBar * edgeLineAdjacency G_graph z zBar := by nlinarith
    calc (1 - δ) / (Fintype.card V : ℝ)
        ≤ (1 - δ) / (G_graph.degree z.1.2 : ℝ) :=
          div_le_div_of_nonneg_left (sub_pos.mpr hδ₁).le hdeg_pos hdeg_le
      _ = (G_graph.degree z.1.2 : ℝ)⁻¹ * (1 - δ) := div_eq_inv_mul _ _
      _ ≤ (G_graph.degree z.1.2 : ℝ)⁻¹ * (1 - δ * ∑ zBar : DirectedEdge G_graph,
            symEdgeMass m zBar * edgeLineAdjacency G_graph z zBar) :=
          mul_le_mul_of_nonneg_left h1sub (inv_pos.mpr hdeg_pos).le
      _ ≤ δ * symEdgeMass m z' + (G_graph.degree z.1.2 : ℝ)⁻¹ *
            (1 - δ * ∑ zBar : DirectedEdge G_graph,
              symEdgeMass m zBar * edgeLineAdjacency G_graph z zBar) :=
          le_add_of_nonneg_left (mul_nonneg hδ₀.le (symEdgeMass_nonneg m z'))
/-- Every evaluation of `edgeReinforcedKernel G_graph δ` for $\delta \in (0, 1)$ is row-stochastic.
-/
theorem isStochasticMatrix_edgeReinforcedKernel {V : Type*} [Fintype V] [DecidableEq V]
    (G_graph : SimpleGraph V) [DecidableRel G_graph.Adj] [MeasurableSpace V]
    [MeasurableSingletonClass V] {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (m : ProbabilityMeasure (DirectedEdge G_graph)) :
    IsStochasticMatrix (edgeReinforcedKernel G_graph δ m) := by
  refine ⟨fun z z' ↦ (mul_nonneg (div_nonneg (sub_pos.mpr hδ₁).le (Nat.cast_nonneg _))
    ((isAdjacencyMatrix_edgeLineAdjacency G_graph).nonneg z z')).trans
    (edgeReinforcedKernel_ge_mul_adjacency G_graph hδ₀ hδ₁ m z z'), fun z ↦ ?_⟩
  let S_z : ℝ :=
    ∑ zBar : DirectedEdge G_graph, symEdgeMass m zBar * edgeLineAdjacency G_graph z zBar
  have hdeg_ne : (G_graph.degree z.1.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr z.2.degree_pos_right.ne'
  have hterm : ∀ z' : DirectedEdge G_graph, edgeReinforcedKernel G_graph δ m z z' =
      δ * (symEdgeMass m z' * edgeLineAdjacency G_graph z z') +
        edgeLineAdjacency G_graph z z' * ((G_graph.degree z.1.2 : ℝ)⁻¹ * (1 - δ * S_z)) :=
    fun z' ↦ by simp only [edgeReinforcedKernel_apply, S_z]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, row_sum_edgeLineAdjacency]
  change δ * S_z + (G_graph.degree z.1.2 : ℝ) * ((G_graph.degree z.1.2 : ℝ)⁻¹ * (1 - δ * S_z)) = 1
  rw [← mul_assoc, mul_inv_cancel₀ hdeg_ne, one_mul]; ring
/-- Every edge-reinforced random walk on the directed-edge space of a finite nontrivial connected
simple graph with $\delta \in (0, 1)$ satisfies `IsRegularSelfInteractingModel`. -/
theorem isRegularSelfInteractingModel_edgeReinforcedKernel {V Ω : Type*} [Fintype V] [Nontrivial V]
    [DecidableEq V] [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Ω] {G_graph : SimpleGraph V} [DecidableRel G_graph.Adj]
    (hconn : G_graph.Connected) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {z₀ : DirectedEdge G_graph} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → DirectedEdge G_graph}
    (hZ : IsSelfInteractingChain (edgeReinforcedKernel G_graph δ) z₀ P Z) :
    have : Nonempty (DirectedEdge G_graph) := nonempty_directedEdge_of_connected hconn
    IsRegularSelfInteractingModel (edgeReinforcedKernel G_graph δ) (edgeLineAdjacency G_graph)
      z₀ P Z := by
  have : Nonempty (DirectedEdge G_graph) := nonempty_directedEdge_of_connected hconn
  refine isRegularSelfInteractingModel_of_dom_adjacency
    (isStochasticMatrix_edgeReinforcedKernel G_graph hδ₀ hδ₁)
    (isAdjacencyMatrix_edgeLineAdjacency G_graph) (isIrreducible_edgeLineAdjacency hconn)
    ⟨isAdjacencyMatrix_edgeLineAdjacency G_graph,
      fun z z' h0 m ↦ by rw [edgeReinforcedKernel_apply, h0, zero_mul]⟩
    (fun κ _ _ m₁ m₂ ↦ by
      ext z z'
      have hsym : ∀ u : DirectedEdge G_graph, symEdgeMass (convexCombProb κ ‹_› ‹_› m₁ m₂) u =
          κ * symEdgeMass m₁ u + (1 - κ) * symEdgeMass m₂ u := fun u ↦ by
        simp only [symEdgeMass, probMass_convexCombProb]; ring
      simp only [edgeReinforcedKernel_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hsym]
      have hlin : (∑ zBar : DirectedEdge G_graph,
          (κ * symEdgeMass m₁ zBar + (1 - κ) * symEdgeMass m₂ zBar) *
            edgeLineAdjacency G_graph z zBar) =
          κ * (∑ zBar : DirectedEdge G_graph,
            symEdgeMass m₁ zBar * edgeLineAdjacency G_graph z zBar) +
          (1 - κ) * (∑ zBar : DirectedEdge G_graph,
            symEdgeMass m₂ zBar * edgeLineAdjacency G_graph z zBar) := by
        simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hlin]; ring)
    (div_pos (sub_pos.mpr hδ₁) (Nat.cast_pos.mpr Fintype.card_pos))
    (edgeReinforcedKernel_ge_mul_adjacency G_graph hδ₀ hδ₁) hZ
/-- First-vertex marginal pushforward $\mathcal{P}(\Delta^o) \to \mathcal{P}(V)$ mapping a measure
on directed edges to its initial-vertex marginal. -/
noncomputable def edgeFirstVertexMap {V : Type*} {G_graph : SimpleGraph V} [MeasurableSpace V]
    (m : ProbabilityMeasure (DirectedEdge G_graph)) : ProbabilityMeasure V :=
  ⟨(m : Measure (DirectedEdge G_graph)).map (fun z ↦ z.1.1),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_fst.comp measurable_subtype_coe).aemeasurable).mpr inferInstance⟩
@[simp] theorem probMass_edgeFirstVertexMap {V : Type*} [Fintype V] [DecidableEq V]
    {G_graph : SimpleGraph V} [DecidableRel G_graph.Adj] [MeasurableSpace V]
    [MeasurableSingletonClass V] (m : ProbabilityMeasure (DirectedEdge G_graph)) (x : V) :
    probMass (edgeFirstVertexMap m) x =
      ∑ z : DirectedEdge G_graph, if z.1.1 = x then probMass m z else 0 := by
  have hmeas : Measurable (fun z : DirectedEdge G_graph ↦ z.1.1) :=
    measurable_fst.comp measurable_subtype_coe
  rw [congrFun (probMass_def _) _, edgeFirstVertexMap, ProbabilityMeasure.coe_mk,
    map_measureReal_apply hmeas (measurableSet_singleton x), measureReal_eq_sum_probMass,
    ← Finset.sum_filter]
  congr 1; ext z; simp
/-- Continuity of the contraction map `edgeFirstVertexMap` in the weak topology. -/
theorem continuous_edgeFirstVertexMap {V : Type*} [Finite V] {G_graph : SimpleGraph V}
    [TopologicalSpace V] [DiscreteTopology V] [MeasurableSpace V] [BorelSpace V] :
    Continuous (edgeFirstVertexMap (G_graph := G_graph)) := by
  classical
  cases nonempty_fintype V
  rw [continuous_iff_continuousAt]; intro m₀; rw [ContinuousAt, tendsto_iff_forall_probMass]
  intro x; simp_rw [probMass_edgeFirstVertexMap]; refine tendsto_finsetSum _ fun z _ ↦ ?_
  by_cases hz : z.1.1 = x
  · simpa [hz] using (continuous_probMass z).continuousAt.tendsto
  · simp [hz]
/-- Contraction identity $L^{n, X} = \mathrm{edgeFirstVertexMap}(L^{n, Z})$ whenever
$Z_i = (X_i, X_{i+1})$ tracks consecutive vertices of $X$. -/
theorem edgeFirstVertexMap_empiricalMeasure {V : Type*} [Finite V] {G_graph : SimpleGraph V}
    [MeasurableSpace V] [MeasurableSingletonClass V] (X : ℕ → V) (Z : ℕ → DirectedEdge G_graph)
    (hZ : ∀ i, (Z i).1.1 = X i) (n : ℕ) :
    edgeFirstVertexMap (empiricalMeasure Z n) = empiricalMeasure X n := by
  classical
  cases nonempty_fintype V; refine ext_probMass fun x ↦ ?_
  rw [probMass_edgeFirstVertexMap]; simp_rw [probMass_empiricalMeasure]
  let indZ : DirectedEdge G_graph → DirectedEdge G_graph → ℝ :=
    fun z w ↦ ({z} : Set (DirectedEdge G_graph)).indicator (1 : DirectedEdge G_graph → ℝ) w
  have hswap : (∑ z : DirectedEdge G_graph,
      if z.1.1 = x then ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), indZ z (Z i) else 0) =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1),
        ∑ z : DirectedEdge G_graph, if z.1.1 = x then indZ z (Z i) else 0 := by
    have hite : ∀ z : DirectedEdge G_graph,
        (if z.1.1 = x then ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), indZ z (Z i)
        else 0) = ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1),
          if z.1.1 = x then indZ z (Z i) else 0 := fun z ↦ by split_ifs <;> simp
    simp_rw [hite, ← Finset.mul_sum]; rw [Finset.sum_comm]
  change (∑ z : DirectedEdge G_graph,
      if z.1.1 = x then ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), indZ z (Z i) else 0) = _
  rw [hswap]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (Z i)]
  · by_cases hx : X i = x <;> simp [indZ, hZ i, hx]
  · intro z _ hne
    have hnot : Z i ∉ ({z} : Set (DirectedEdge G_graph)) := fun h ↦ hne h.symm
    dsimp only [indZ]; rw [Set.indicator_of_notMem hnot, ite_self]
  · intro hnot; exact absurd (Finset.mem_univ (Z i)) hnot
end EdgeReinforcedRandomWalk

end Papers.arxiv_2304_01384
