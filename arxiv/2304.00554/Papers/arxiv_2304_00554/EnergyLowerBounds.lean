module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nijara Konch, A. Bharali, S. Pirzada, "On
   the eigenvalues and energy of the $A_\alpha$-matrix of graphs", arXiv:2304.00554,
   https://arxiv.org/abs/2304.00554. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00554.Eigenvalues
public import Papers.arxiv_2304_00554.ZagrebBounds

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Lower Bounds for the $A_\alpha$-Energy of Graphs

Formalizes Section 4 (`main.tex:239-371`) of Konch–Bharali–Pirzada (`arXiv:2304.00554`) on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms:

* `\label{theorem2.1}` (`L242-278`): `thm_2_1_convexAdjEnergy_ge_sqrt_two_var` and repaired
  `thm_2_1_convexAdjEnergy_eq_sqrt_two_var_iff` ($y = 0$ or $\{\bar{p} \pm h, [\bar{p}]^{n-2}\}$).
* `\label{theorem 3}` (`L280-336`): `sortedConvexAdjAbsDev_zero_pos`, unconditional
  `thm_3_convexAdjEnergy_ge`, `thm_3_convexAdjEnergy_eq_iff_general`,
  `thm_3_convexAdjEnergy_eq_spectrum_general`, `thm_3_convexAdjEnergy_eq_nonregular_ratio`,
  and `thm_3_convexAdjEnergy_eq_iff_connected`.
* `\label{corollary 1}` (`L338-361`): `sortedConvexAdjAbsDev_zero_le_sqrt_cor1Const_div` (no
  unproved $s_0 = p_0 - \bar{p}$), `cor_1_convexAdjEnergy_ge`, `cor_1_convexAdjEnergy_eq_iff`,
  and `cor_1_convexAdjEnergy_eq_iff_iso_top_fin_three`.
* `\label{corollary2}` (`L362-371`): strict lower bound `cor_2_convexAdjEnergy_gt`.
-/

public section

open scoped Matrix Polynomial Finset
open SimpleGraph

namespace Papers.arxiv_2304_00554

/-! ### 1. Algebraic, Spectral, and Connected-Component Helpers -/

section Helpers

private lemma sq_sum_sub_sum_sq {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2 = ∑ i ∈ s, f i * ∑ j ∈ s.erase i, f j := by
  have h1 : (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i * ∑ j ∈ s, f j := by rw [sq, Finset.sum_mul]
  rw [h1, Finset.sum_congr rfl fun i hi ↦ by rw [← Finset.add_sum_erase s f hi, mul_add, ← sq],
    Finset.sum_add_distrib]; ring

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  have hnn : 0 ≤ ∑ i ∈ s, f i * ∑ j ∈ s.erase i, f j := Finset.sum_nonneg fun i hi ↦
    mul_nonneg (hf i hi) (Finset.sum_nonneg fun j hj ↦ hf j (Finset.mem_of_mem_erase hj))
  linarith [sq_sum_sub_sum_sq s f]

private lemma sum_sq_eq_sq_sum_iff_of_pos {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) : ∑ i ∈ s, f i ^ 2 = (∑ i ∈ s, f i) ^ 2 ↔ s.card ≤ 1 := by
  classical
  have hnn : ∀ i ∈ s, 0 ≤ f i * ∑ j ∈ s.erase i, f j := fun i hi ↦
    mul_nonneg (hf i hi).le (Finset.sum_nonneg fun j hj ↦ (hf j (Finset.mem_of_mem_erase hj)).le)
  rw [eq_comm, ← sub_eq_zero, sq_sum_sub_sum_sq, Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine ⟨fun h ↦ Finset.card_le_one.mpr fun i hi j hj ↦ by_contra fun hij ↦ ?_, fun hc i hi ↦ ?_⟩
  · have hsub := (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
      (hf k (Finset.mem_of_mem_erase hk)).le).mp
      ((mul_eq_zero.mp (h i hi)).resolve_left (hf i hi).ne')
    exact (hf j hj).ne' (hsub j (Finset.mem_erase.mpr ⟨fun hji ↦ hij hji.symm, hj⟩))
  · have hsub : s.erase i = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦
      (Finset.mem_erase.mp hj).1 (Finset.card_le_one.mp hc j (Finset.mem_of_mem_erase hj) i hi)
    rw [hsub, Finset.sum_empty, mul_zero]

private lemma multiset_eq_replicate_two {S : Multiset ℝ} {μ₁ μ₂ : ℝ} (hμ : μ₁ ≠ μ₂)
    (hsub : ∀ μ ∈ S, μ = μ₁ ∨ μ = μ₂) :
    S = Multiset.replicate (S.count μ₁) μ₁ + Multiset.replicate (S.count μ₂) μ₂ := by
  refine Multiset.ext.mpr fun x ↦ ?_
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  rcases eq_or_ne x μ₁ with rfl | hx1; · simp [hμ.symm]
  rcases eq_or_ne x μ₂ with rfl | hx2; · simp [hμ]
  simp [hx1.symm, hx2.symm, Multiset.count_eq_zero.mpr fun hm ↦ (hsub x hm).elim hx1 hx2]

private lemma multiset_eq_replicate_four {S : Multiset ℝ} {v₁ v₂ v₃ v₄ : ℝ}
    (h24 : v₂ < v₄) (h43 : v₄ < v₃) (h31 : v₃ < v₁)
    (hsub : ∀ x ∈ S, x = v₁ ∨ x = v₂ ∨ x = v₃ ∨ x = v₄) :
    S = Multiset.replicate (S.count v₁) v₁ + Multiset.replicate (S.count v₂) v₂ +
      Multiset.replicate (S.count v₃) v₃ + Multiset.replicate (S.count v₄) v₄ := by
  have h21 : v₂ < v₁ := h24.trans (h43.trans h31); have h41 : v₄ < v₁ := h43.trans h31
  have h23 : v₂ < v₃ := h24.trans h43
  refine Multiset.ext.mpr fun x ↦ ?_
  simp only [Multiset.count_add, Multiset.count_replicate]
  rcases eq_or_ne x v₁ with rfl | h1; · simp [h21.ne, h31.ne, h41.ne]
  rcases eq_or_ne x v₂ with rfl | h2; · simp [h21.ne', h23.ne', h24.ne']
  rcases eq_or_ne x v₃ with rfl | h3; · simp [h31.ne', h23.ne, h43.ne]
  rcases eq_or_ne x v₄ with rfl | h4; · simp [h41.ne', h24.ne, h43.ne']
  simp [h1.symm, h2.symm, h3.symm, h4.symm, Multiset.count_eq_zero.mpr fun hm ↦ by
    rcases hsub x hm with rfl | rfl | rfl | rfl <;> contradiction]

private lemma sortedConvexAdjEigenvalue_mem_spectrum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) (i : Fin (Fintype.card V)) :
    G.sortedConvexAdjEigenvalue α i ∈ G.convexAdjSpectrum α :=
  convexAdjSpectrum_eq_map_univ_sorted G α ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i)

private lemma convexAdjSpectrum_sum_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    (G.convexAdjSpectrum α).sum =
      ∑ i : Fin (Fintype.card V), G.sortedConvexAdjEigenvalue α i := by
  rw [convexAdjSpectrum_eq_map_univ_sorted, ← Finset.sum_eq_multiset_sum]

private lemma convexAdjEnergy_eq_multiset_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    convexAdjEnergy G α =
      ((G.convexAdjSpectrum α).map fun p ↦ |p - convexAdjMean G α|).sum := by
  rw [convexAdjEnergy_def, convexAdjSpectrum_eq_map_univ_sorted, Multiset.map_map,
    ← Finset.sum_eq_multiset_sum]; simp_rw [convexAdjDeviation_def]; rfl

private lemma convexAdjEnergyVar_eq_multiset_sum {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    convexAdjEnergyVar G α =
      ((G.convexAdjSpectrum α).map fun p ↦ (p - convexAdjMean G α) ^ 2).sum := by
  rw [← lemma_2_sum_sq_deviation, convexAdjSpectrum_eq_map_univ_sorted, Multiset.map_map,
    ← Finset.sum_eq_multiset_sum]; simp_rw [convexAdjDeviation_def]; rfl

private lemma sortedConvexAdjAbsDev_zero_eq_of_le_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (α M : ℝ)
    (hle : ∀ p ∈ G.convexAdjSpectrum α, |p - convexAdjMean G α| ≤ M)
    (hmem : ∃ p ∈ G.convexAdjSpectrum α, |p - convexAdjMean G α| = M) :
    sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ = M := by
  refine le_antisymm ?_ ?_
  · obtain ⟨j, hj⟩ := exists_sortedConvexAdjAbsDev_eq G α ⟨0, Fintype.card_pos⟩
    rw [hj, convexAdjDeviation_def]; exact hle _ (sortedConvexAdjEigenvalue_mem_spectrum G α j)
  · obtain ⟨p, hp, hpeq⟩ := hmem; rw [convexAdjSpectrum_eq_map_univ_sorted] at hp
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hp; rw [← hpeq, ← convexAdjDeviation_def]
    exact abs_convexAdjDeviation_le_sortedConvexAdjAbsDev_zero G α j

private lemma sortedConvexAdjAbsDev_last_eq_of_ge_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (α m : ℝ)
    (hge : ∀ p ∈ G.convexAdjSpectrum α, m ≤ |p - convexAdjMean G α|)
    (hmem : ∃ p ∈ G.convexAdjSpectrum α, |p - convexAdjMean G α| = m) :
    sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      m := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hpeq⟩ := hmem; rw [convexAdjSpectrum_eq_map_univ_sorted] at hp
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hp; rw [← hpeq, ← convexAdjDeviation_def]
    exact sortedConvexAdjAbsDev_last_le_abs_convexAdjDeviation G α j
  · obtain ⟨j, hj⟩ := exists_sortedConvexAdjAbsDev_eq G α
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    rw [hj, convexAdjDeviation_def]; exact hge _ (sortedConvexAdjEigenvalue_mem_spectrum G α j)

private lemma sortedConvexAdjEigenvalue_zero_sub_mean_pos {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    convexAdjMean G α < G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩ := by
  have hge := lemma_4_maxEigenvalue_ge G α
  rw [G.convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero hα0 hα1.le] at hge
  have hpos : (0 : ℝ) < 2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) := by
    have : 0 < #G.edgeFinset := hm; have := Fintype.card_pos (α := V); positivity
  rw [convexAdjMean_def]
  linarith [mul_lt_of_lt_one_left hpos hα1, show 2 * α * (#G.edgeFinset : ℝ) /
    (Fintype.card V : ℝ) = α * (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) by ring]

private lemma sortedConvexAdjEigenvalue_zero_pos {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (hm : 1 ≤ #G.edgeFinset)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    0 < G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩ :=
  lt_of_le_of_lt (by rw [convexAdjMean_def]; positivity)
    (sortedConvexAdjEigenvalue_zero_sub_mean_pos G hm hα0 hα1)

private lemma sortedConvexAdjEigenvalue_zero_eq_add {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {α h : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hmem : convexAdjMean G α + h ∈ G.convexAdjSpectrum α)
    (hle : ∀ p ∈ G.convexAdjSpectrum α, p ≤ convexAdjMean G α + h) :
    G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩ = convexAdjMean G α + h ∧
      G.convexAdjSpectralRadius α = convexAdjMean G α + h := by
  rw [convexAdjSpectrum_eq_map_univ_sorted] at hmem; obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hmem
  have hp0 : G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩ = convexAdjMean G α + h :=
    le_antisymm (hle _ (sortedConvexAdjEigenvalue_mem_spectrum G α _))
      (hj ▸ G.sortedConvexAdjEigenvalue_antitone α (Fin.zero_le j))
  exact ⟨hp0, by rw [G.convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero hα0 hα1.le, hp0]⟩

private lemma connected_isRegularOfDegree_one_eq_top {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hreg1 : G.IsRegularOfDegree 1) : G = ⊤ := by
  classical
  obtain ⟨v₀⟩ := hG.nonempty
  obtain ⟨w₀, hw₀⟩ :=
    Finset.card_eq_one.mp ((G.card_neighborFinset_eq_degree v₀).trans (hreg1 v₀))
  have hadj0 : G.Adj v₀ w₀ := (G.mem_neighborFinset v₀ w₀).mp (hw₀ ▸ Finset.mem_singleton_self _)
  obtain ⟨z₀, hz₀⟩ :=
    Finset.card_eq_one.mp ((G.card_neighborFinset_eq_degree w₀).trans (hreg1 w₀))
  have hv_z : v₀ = z₀ :=
    Finset.mem_singleton.mp (hz₀ ▸ (G.mem_neighborFinset w₀ v₀).mpr hadj0.symm)
  rw [← hv_z] at hz₀
  have hwalk : ∀ {x y : V}, G.Walk x y → x ∈ ({v₀, w₀} : Finset V) →
      y ∈ ({v₀, w₀} : Finset V) := fun p ↦ by
    induction p with
    | nil => exact id
    | @cons u v _ huv _ ih =>
      intro hu; refine ih ?_; have hvN := (G.mem_neighborFinset u v).mpr huv
      rcases Finset.mem_insert.mp hu with rfl | huw
      · rw [hw₀, Finset.mem_singleton] at hvN; simp [hvN]
      · rw [Finset.mem_singleton.mp huw, hz₀, Finset.mem_singleton] at hvN; simp [hvN]
  have hmem : ∀ x : V, x = v₀ ∨ x = w₀ := fun x ↦ by
    simpa using hwalk (hG v₀ x).some (Finset.mem_insert_self _ _)
  ext u v; refine ⟨fun h ↦ G.ne_of_adj h, fun huv ↦ ?_⟩
  rcases hmem u with rfl | rfl <;> rcases hmem v with rfl | rfl <;>
    first | exact absurd rfl huv | exact hadj0 | exact hadj0.symm

private lemma isRegular_two_mul_edges_and_var {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : G.IsRegularOfDegree r) (α : ℝ) :
    2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) ∧
      convexAdjEnergyVar G α = (Fintype.card V : ℝ) * (r : ℝ) * (1 - α) ^ 2 := by
  have h2m : 2 * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) := by
    have hsum : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [← hsum]; simp_rw [fun v ↦ show (G.degree v : ℝ) = r from congrArg Nat.cast (hr v)]
    simp [nsmul_eq_mul]
  refine ⟨h2m, ?_⟩
  rw [convexAdjEnergyVar_eq_alpha_sq_degVar_add, hr.degreeVariance_eq_zero, mul_zero, mul_zero,
    zero_add, h2m]; ring

private lemma induce_connectedComponent_degree_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.ConnectedComponent)
    [DecidableEq G.ConnectedComponent]
    [DecidableRel (G.induce {v : V | G.connectedComponentMk v = c}).Adj]
    {u : V} (hu : G.connectedComponentMk u = c) :
    G.degree u = (G.induce {v : V | G.connectedComponentMk v = c}).degree ⟨u, hu⟩ := by
  let Hc := G.induce {v : V | G.connectedComponentMk v = c}
  rw [← G.card_neighborFinset_eq_degree, ← Hc.card_neighborFinset_eq_degree]
  exact Finset.card_bij (fun w hw ↦ ⟨w, (ConnectedComponent.eq.mpr
      ((G.mem_neighborFinset u w).mp hw).reachable).symm.trans hu⟩)
    (fun w hw ↦ (Hc.mem_neighborFinset ⟨u, hu⟩ _).mpr ((G.mem_neighborFinset u w).mp hw))
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun ⟨w, hw⟩ hwm ↦ ⟨w, (G.mem_neighborFinset u w).mpr
      ((Hc.mem_neighborFinset ⟨u, hu⟩ ⟨w, hw⟩).mp hwm), rfl⟩)

private lemma convexAdjSpectrum_eq_sum_connectedComponent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq G.ConnectedComponent]
    [∀ c : G.ConnectedComponent,
      DecidableRel (G.induce {v : V | G.connectedComponentMk v = c}).Adj] (α : ℝ) :
    G.convexAdjSpectrum α = ∑ c : G.ConnectedComponent,
      (G.induce {v : V | G.connectedComponentMk v = c}).convexAdjSpectrum α := by
  let e := Fintype.equivFin G.ConnectedComponent
  let bfn : V → Fin (Fintype.card G.ConnectedComponent) := fun v ↦ e (G.connectedComponentMk v)
  have hbt : (G.convexAdjMatrix α).BlockTriangular bfn := fun u v huv ↦
    have hne : G.connectedComponentMk u ≠ G.connectedComponentMk v :=
      fun h ↦ by have : bfn u = bfn v := congrArg e h; omega
    G.convexAdjMatrix_apply_of_ne_not_adj α (fun h ↦ hne (congrArg _ h))
      fun hadj ↦ hne (ConnectedComponent.eq.mpr hadj.reachable)
  have himg : Finset.image bfn Finset.univ = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦
    let ⟨v, hv⟩ := (e.symm i).exists_rep
    Finset.mem_image.mpr ⟨v, Finset.mem_univ _,
      by simp [bfn, show G.connectedComponentMk v = e.symm i from hv]⟩
  have hblock (c : G.ConnectedComponent) :
      ((G.convexAdjMatrix α).toSquareBlock bfn (e c)).charpoly =
        (G.induce {v : V | G.connectedComponentMk v = c}).convexAdjCharpoly α := by
    let Hc := G.induce {v : V | G.connectedComponentMk v = c}
    let eqv : {v : V // bfn v = e c} ≃ {v : V // G.connectedComponentMk v = c} :=
      Equiv.subtypeEquivRight fun v ↦ by simp [bfn, e.apply_eq_iff_eq]
    have hmat : Matrix.reindex eqv eqv ((G.convexAdjMatrix α).toSquareBlock bfn (e c)) =
        Hc.convexAdjMatrix α := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
        Matrix.of_apply, eqv, Equiv.subtypeEquivRight_symm_apply]
      by_cases huv : u = v
      · subst huv; simp [Hc, induce_connectedComponent_degree_eq G c hu]
      · simp [Hc, huv, show (⟨u, hu⟩ : {x : V // G.connectedComponentMk x = c}) ≠ ⟨v, hv⟩ from
          mt (congrArg Subtype.val) huv]
    rw [← Matrix.charpoly_reindex eqv _, hmat, convexAdjCharpoly_def]
  have hcp : G.convexAdjCharpoly α = ∏ c : G.ConnectedComponent,
      (G.induce {v : V | G.connectedComponentMk v = c}).convexAdjCharpoly α := by
    rw [convexAdjCharpoly_def, hbt.charpoly, himg]
    exact Fintype.prod_equiv e.symm _ _ fun i ↦ by rw [← hblock (e.symm i), e.apply_symm_apply]
  rw [convexAdjSpectrum_def, hcp, Polynomial.roots_prod _ Finset.univ (Finset.prod_ne_zero_iff.mpr
    fun c _ ↦ ((G.induce _).monic_convexAdjCharpoly α).ne_zero)]; rfl

private lemma connectedComponent_induce_connected {V : Type*} (G : SimpleGraph V)
    (c : G.ConnectedComponent) : (G.induce {v : V | G.connectedComponentMk v = c}).Connected := by
  obtain ⟨v₀, hv₀⟩ := c.exists_rep
  have : Nonempty {v : V // G.connectedComponentMk v = c} := ⟨⟨v₀, hv₀⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  obtain ⟨p⟩ := ConnectedComponent.exact (hu.trans hv.symm)
  suffices h : ∀ {x y : V} (q : G.Walk x y) (hx : G.connectedComponentMk x = c),
      ∃ hy : G.connectedComponentMk y = c,
        (G.induce {w : V | G.connectedComponentMk w = c}).Reachable ⟨x, hx⟩ ⟨y, hy⟩ from
    (h p hu).2
  intro x y q; induction q with
  | nil => exact fun hx ↦ ⟨hx, Reachable.refl _⟩
  | @cons a b _ hab _ ih =>
    intro ha; let hb := (ConnectedComponent.eq.mpr hab.reachable).symm.trans ha
    obtain ⟨hd, hbd⟩ := ih hb
    exact ⟨hd, (Adj.reachable (show (G.induce _).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)).trans hbd⟩

private lemma multiplicity_le_of_two_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {μ₁ μ₂ : ℝ} (hμ : μ₂ < μ₁) {a b : ℕ} (hμ1_pos : 0 < μ₁)
    (hspec : G.convexAdjSpectrum α = Multiset.replicate a μ₁ + Multiset.replicate b μ₂) :
    a ≤ b ∧ (a = b → G.IsRegularOfDegree 1) := by
  classical
  have hdecomp := convexAdjSpectrum_eq_sum_connectedComponent G α
  let H (c : G.ConnectedComponent) := G.induce {v : V | G.connectedComponentMk v = c}
  have hcomp (c) : (H c |>.convexAdjSpectrum α).count μ₁ ≤ (H c |>.convexAdjSpectrum α).count μ₂ ∧
      ((H c |>.convexAdjSpectrum α).count μ₁ = (H c |>.convexAdjSpectrum α).count μ₂ →
        Fintype.card {v : V | G.connectedComponentMk v = c} = 2) := by
    have hconn := connectedComponent_induce_connected G c
    have : Nonempty {v : V | G.connectedComponentMk v = c} := hconn.nonempty
    have hsub : ∀ μ ∈ (H c).convexAdjSpectrum α, μ = μ₁ ∨ μ = μ₂ := fun μ hμm ↦ by
      have hm := hdecomp ▸ Multiset.mem_sum.mpr ⟨c, Finset.mem_univ c, hμm⟩
      rw [hspec, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate] at hm
      exact hm.elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)
    have hcard_sum : ((H c).convexAdjSpectrum α).count μ₁ + ((H c).convexAdjSpectrum α).count μ₂ =
        Fintype.card {v : V | G.connectedComponentMk v = c} := by
      have hlen := congrArg Multiset.card (multiset_eq_replicate_two hμ.ne' hsub)
      rw [(H c).card_convexAdjSpectrum α, Multiset.card_add, Multiset.card_replicate,
        Multiset.card_replicate] at hlen; exact hlen.symm
    by_cases hμ₁_mem : μ₁ ∈ (H c).convexAdjSpectrum α
    · rcases Nat.lt_or_ge (Fintype.card {v : V | G.connectedComponentMk v = c}) 2 with h1 | h2
      · have hcard1 : Fintype.card {v : V | G.connectedComponentMk v = c} = 1 :=
          le_antisymm (by omega) Fintype.card_pos
        have := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
        have hmat0 : (H c).convexAdjMatrix α = 0 := by
          ext u v; obtain rfl := Subsingleton.elim u v
          have hd : (H c).degree u = 0 := by have := (H c).degree_lt_card_verts u; omega
          rw [convexAdjMatrix_apply_self, hd, Nat.cast_zero, mul_zero]; rfl
        rw [convexAdjSpectrum_def, convexAdjCharpoly_def, hmat0, Matrix.charpoly_zero, hcard1,
          pow_one, Polynomial.roots_X, Multiset.mem_singleton] at hμ₁_mem
        exact absurd hμ₁_mem hμ1_pos.ne'
      · have hrad_eq : (H c).convexAdjSpectralRadius α = μ₁ := by
          rw [(H c).convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero hα0 hα1.le]
          refine le_antisymm ((hsub _ (sortedConvexAdjEigenvalue_mem_spectrum (H c) α _)).elim
            le_of_eq (· ▸ hμ.le)) ?_
          obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp
            (convexAdjSpectrum_eq_map_univ_sorted (H c) α ▸ hμ₁_mem)
          exact hj ▸ (H c).sortedConvexAdjEigenvalue_antitone α (Fin.zero_le j)
        have hc1 : ((H c).convexAdjSpectrum α).count μ₁ = 1 := by
          rw [← hrad_eq, ← convexAdjMultiplicity_def]
          exact proposition_1_eigenvalueMultiplicity_maxEigenvalue hconn hα0 hα1
        exact ⟨by omega, fun _ ↦ by omega⟩
    · have := Multiset.count_eq_zero.mpr hμ₁_mem
      have : 1 ≤ Fintype.card {v : V | G.connectedComponentMk v = c} := Fintype.card_pos
      exact ⟨by omega, fun _ ↦ by omega⟩
  have hcnt (μ : ℝ) := (congrArg (Multiset.count μ) hdecomp).trans Multiset.count_sum'
  have ha_eq : a = ∑ c : G.ConnectedComponent, ((H c).convexAdjSpectrum α).count μ₁ := by
    have h := hcnt μ₁; simpa [H, hspec, Multiset.count_replicate, hμ.ne, hμ.ne'] using h
  have hb_eq : b = ∑ c : G.ConnectedComponent, ((H c).convexAdjSpectrum α).count μ₂ := by
    have h := hcnt μ₂; simpa [H, hspec, Multiset.count_replicate, hμ.ne, hμ.ne'] using h
  refine ⟨ha_eq ▸ hb_eq ▸ Finset.sum_le_sum fun c _ ↦ (hcomp c).1, fun hab u ↦ ?_⟩
  have hall := (Finset.sum_eq_sum_iff_of_le fun c _ ↦ (hcomp c).1).mp
    (by rw [← ha_eq, ← hb_eq, hab])
  let c := G.connectedComponentMk u
  have hcard2 := (hcomp c).2 (hall c (Finset.mem_univ c))
  have hdeg_lt : (H c).degree ⟨u, rfl⟩ < 2 := hcard2 ▸ (H c).degree_lt_card_verts ⟨u, rfl⟩
  have hdeg_pos : 1 ≤ (H c).degree ⟨u, rfl⟩ := by
    obtain ⟨w, hw⟩ := Finset.exists_mem_ne (s := (Finset.univ : Finset
      {v : V | G.connectedComponentMk v = c})) (by rw [Finset.card_univ, hcard2]; omega) ⟨u, rfl⟩
    obtain ⟨p⟩ := connectedComponent_induce_connected G c ⟨u, rfl⟩ w
    cases p with
    | nil => exact absurd rfl hw.2.symm
    | @cons _ z _ hadj _ =>
      rw [← (H c).card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨z, ((H c).mem_neighborFinset ⟨u, rfl⟩ z).mpr hadj⟩
  rw [induce_connectedComponent_degree_eq G c (u := u) rfl]
  exact le_antisymm (Nat.lt_succ_iff.mp (by convert hdeg_lt)) (by convert hdeg_pos)

private lemma isRegular_sortedConvexAdjAbsDev_zero_eq {V : Type*} [Nonempty V] [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ = (r : ℝ) * (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hmean : convexAdjMean G α = α * (r : ℝ) := isRegularOfDegree_convexAdjMean_eq hreg α
  have hr0 : G.convexAdjSpectralRadius 0 = (r : ℝ) := by
    rw [(lemma_4_maxEigenvalue_eq_iff_isRegular G le_rfl zero_le_one).mpr hreg.isRegular,
      ← G.averageDegree_def, hreg.averageDegree_eq]
  have hmat_sub : G.convexAdjMatrix α - (α * (r : ℝ)) • (1 : Matrix V V ℝ) =
      (1 - α) • G.convexAdjMatrix 0 := by
    ext u v; rcases eq_or_ne u v with rfl | huv; · simp [hreg u]
    · simp [huv]
  refine sortedConvexAdjAbsDev_zero_eq_of_le_of_mem G α ((r : ℝ) * (1 - α)) (fun p hp ↦ ?_) ?_
  · obtain ⟨v, hv0, hv_eig⟩ := (mem_convexAdjSpectrum_iff_exists_eigenvector G α p).mp hp
    let μ : ℝ := (p - α * (r : ℝ)) / (1 - α)
    have hA0_eig : G.convexAdjMatrix 0 *ᵥ v = μ • v := by
      have hv_sub : (1 - α) • (G.convexAdjMatrix 0 *ᵥ v) = (p - α * (r : ℝ)) • v := by
        rw [← Matrix.smul_mulVec, ← hmat_sub, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec, hv_eig, sub_smul]
      ext u; have hu := congrFun hv_sub u; simp only [Pi.smul_apply, smul_eq_mul] at hu ⊢
      dsimp [μ]; rw [div_mul_eq_mul_div, eq_div_iff h1α.ne']; linarith
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp (convexAdjSpectrum_eq_map_univ_sorted G 0 ▸
      (mem_convexAdjSpectrum_iff_exists_eigenvector G 0 μ).mpr ⟨v, hv0, hA0_eig⟩)
    have hj_le : |μ| ≤ (r : ℝ) := by
      rw [← hj, sortedConvexAdjEigenvalue_def, ← hr0, convexAdjSpectralRadius_def]
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
      simpa [Matrix.IsHermitian.eigenvalues, e] using
        (G.isSymm_convexAdjMatrix 0).abs_eigenvalue_le_realSpectralRadius (e j)
    rw [show p - convexAdjMean G α = (1 - α) * μ by rw [hmean]; dsimp [μ]; field_simp [h1α.ne'],
      abs_mul, abs_of_pos h1α, mul_comm]; exact mul_le_mul_of_nonneg_right hj_le h1α.le
  · have hp0 : G.sortedConvexAdjEigenvalue α ⟨0, Fintype.card_pos⟩ = (r : ℝ) := by
      rw [← G.convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero hα0 hα1.le,
        (lemma_4_maxEigenvalue_eq_iff_isRegular G hα0 hα1.le).mpr hreg.isRegular,
        ← G.averageDegree_def, hreg.averageDegree_eq]
    refine ⟨_, sortedConvexAdjEigenvalue_mem_spectrum G α ⟨0, Fintype.card_pos⟩, ?_⟩
    rw [hp0, hmean, show (r : ℝ) - α * (r : ℝ) = (r : ℝ) * (1 - α) by ring,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) h1α.le)]

private lemma ratio_bounds_ineq_and_eq_iff {L r x y : ℝ} (hL : 0 < L) (hx : L ≤ x) (hxy : x ≤ y)
    (hy : y ≤ r * L) (hr : 1 < r) :
    Real.sqrt r / (1 + r) ≤ Real.sqrt (x * y) / (x + y) ∧
      (Real.sqrt (x * y) / (x + y) = Real.sqrt r / (1 + r) ↔ x = L ∧ y = r * L) := by
  have hx_pos : 0 < x := hL.trans_le hx; have hy_pos : 0 < y := hx_pos.trans_le hxy
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hden : 0 < (1 + r) ^ 2 * (x + y) ^ 2 := by positivity
  have hid : x * y / (x + y) ^ 2 - r / (1 + r) ^ 2 =
      ((r * x - y) * (r * y - x)) / ((1 + r) ^ 2 * (x + y) ^ 2) := by
    field_simp [(by linarith : 1 + r ≠ 0), (by linarith : x + y ≠ 0)]; ring
  have h1_nn : 0 ≤ r * x - y := by nlinarith
  have h2_pos : 0 < r * y - x := by nlinarith
  have hsq_le : (Real.sqrt r / (1 + r)) ^ 2 ≤ (Real.sqrt (x * y) / (x + y)) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hr_pos.le, Real.sq_sqrt (mul_nonneg hx_pos.le hy_pos.le),
      ← sub_nonneg, hid]; exact div_nonneg (mul_nonneg h1_nn h2_pos.le) hden.le
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt r / (1 + r)),
      ← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (x * y) / (x + y))]
    exact Real.sqrt_le_sqrt hsq_le
  · rw [← sq_eq_sq₀ (by positivity : 0 ≤ Real.sqrt (x * y) / (x + y))
        (by positivity : 0 ≤ Real.sqrt r / (1 + r)), div_pow, div_pow, Real.sq_sqrt hr_pos.le,
      Real.sq_sqrt (mul_nonneg hx_pos.le hy_pos.le), ← sub_eq_zero, hid, div_eq_zero_iff,
      or_iff_left hden.ne', mul_eq_zero, or_iff_left h2_pos.ne', sub_eq_zero]
    exact ⟨fun heq ↦ let hxL := le_antisymm (by nlinarith) hx; ⟨hxL, by rw [← heq, hxL]⟩,
      fun ⟨hxl, hyr⟩ ↦ by rw [hxl, hyr]⟩

end Helpers

/-! ### 2. `theorem2.1`: Variance Lower Bound $E(A_\alpha(G)) \ge \sqrt{2y}$ -/

section Theorem2_1

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma partition_deviation_sums [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) :
    let Spos := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < convexAdjDeviation G α i
    let Sneg := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ convexAdjDeviation G α i < 0
    ∑ i ∈ Spos, convexAdjDeviation G α i = ∑ i ∈ Sneg, (-convexAdjDeviation G α i) ∧
      convexAdjEnergy G α =
        ∑ i ∈ Spos, convexAdjDeviation G α i + ∑ i ∈ Sneg, (-convexAdjDeviation G α i) ∧
      convexAdjEnergyVar G α =
        ∑ i ∈ Spos, convexAdjDeviation G α i ^ 2 +
          ∑ i ∈ Sneg, (-convexAdjDeviation G α i) ^ 2 := by
  intro Spos Sneg
  have hdisj : Disjoint Spos Sneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
  have hzero : ∀ i, i ∉ Spos ∪ Sneg → convexAdjDeviation G α i = 0 := fun i hi ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt,
      Spos, Sneg] at hi; linarith
  refine ⟨?_, ?_, ?_⟩
  · have hsum0 : ∑ i : Fin (Fintype.card V), convexAdjDeviation G α i =
        ∑ i ∈ Spos, convexAdjDeviation G α i - ∑ i ∈ Sneg, (-convexAdjDeviation G α i) := by
      rw [← Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ hzero i hi),
        Finset.sum_union hdisj, Finset.sum_neg_distrib]; ring
    linarith [lemma_2_sum_deviation_eq_zero G α]
  · rw [convexAdjEnergy_def, ← Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi ↦ by rw [hzero i hi, abs_zero]), Finset.sum_union hdisj]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i hi ↦ abs_of_pos (Finset.mem_filter.mp hi).2)
      (Finset.sum_congr rfl fun i hi ↦ abs_of_neg (Finset.mem_filter.mp hi).2)
  · rw [← lemma_2_sum_sq_deviation, ← Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi ↦ by rw [hzero i hi, zero_pow two_ne_zero]), Finset.sum_union hdisj]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ ↦ (neg_sq _).symm)

/-- Non-strict $A_\alpha$-energy variance lower bound: for any nonempty finite graph `G` and
$\alpha \in \mathbb{R}$, $\sqrt{2y} \le E(A_\alpha(G))$. -/
theorem thm_2_1_convexAdjEnergy_ge_sqrt_two_var [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) :
    Real.sqrt (2 * convexAdjEnergyVar G α) ≤ convexAdjEnergy G α := by
  let Spos := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < convexAdjDeviation G α i
  let Sneg := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ convexAdjDeviation G α i < 0
  obtain ⟨hPN, hE, hy⟩ := partition_deviation_sums G α
  have hpos_le := sum_sq_le_sq_sum_of_nonneg Spos fun i hi ↦ (Finset.mem_filter.mp hi).2.le
  have hneg_le := sum_sq_le_sq_sum_of_nonneg Sneg
    fun i hi ↦ neg_nonneg.mpr (Finset.mem_filter.mp hi).2.le
  rw [← hPN] at hneg_le; rw [← Real.sqrt_sq (convexAdjEnergy_nonneg G α)]
  exact Real.sqrt_le_sqrt (by rw [hy, hE, ← hPN]; nlinarith)

/-- Equality characterization for `thm_2_1_convexAdjEnergy_ge_sqrt_two_var`:
$E(A_\alpha(G)) = \sqrt{2y}$ iff $y = 0$ or $n \ge 2$ with
$\mathrm{Spec}(A_\alpha(G)) = \{\bar{p}+h, \bar{p}-h, [\bar{p}]^{n-2}\}$ for some $h > 0$. -/
theorem thm_2_1_convexAdjEnergy_eq_sqrt_two_var_iff [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) :
    convexAdjEnergy G α = Real.sqrt (2 * convexAdjEnergyVar G α) ↔
      convexAdjEnergyVar G α = 0 ∨
        (2 ≤ Fintype.card V ∧
          ∃ h : ℝ, 0 < h ∧
            G.convexAdjSpectrum α =
              {convexAdjMean G α + h, convexAdjMean G α - h} +
                Multiset.replicate (Fintype.card V - 2) (convexAdjMean G α)) := by
  let η := convexAdjDeviation G α
  set Spos := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < η i
  set Sneg := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ η i < 0
  obtain ⟨hPN, hE, hy⟩ := partition_deviation_sums G α
  change ∑ i ∈ Spos, η i = ∑ i ∈ Sneg, (-η i) at hPN
  change convexAdjEnergy G α = ∑ i ∈ Spos, η i + ∑ i ∈ Sneg, (-η i) at hE
  change convexAdjEnergyVar G α = ∑ i ∈ Spos, η i ^ 2 + ∑ i ∈ Sneg, (-η i) ^ 2 at hy
  constructor
  · intro heq
    have hsq : convexAdjEnergy G α ^ 2 = 2 * convexAdjEnergyVar G α := by
      rw [heq, Real.sq_sqrt (mul_nonneg zero_le_two (convexAdjEnergyVar_nonneg G α))]
    have hpos_le := sum_sq_le_sq_sum_of_nonneg Spos fun i hi ↦ (Finset.mem_filter.mp hi).2.le
    have hneg_le := sum_sq_le_sq_sum_of_nonneg Sneg
      fun i hi ↦ neg_nonneg.mpr (Finset.mem_filter.mp hi).2.le
    have hsum_diff : ((∑ i ∈ Spos, η i) ^ 2 - ∑ i ∈ Spos, η i ^ 2) +
        ((∑ i ∈ Sneg, (-η i)) ^ 2 - ∑ i ∈ Sneg, (-η i) ^ 2) = 0 := by
      rw [hy, hE, ← hPN] at hsq; rw [← hPN]; linarith
    have hcpos : Spos.card ≤ 1 :=
      (sum_sq_eq_sq_sum_iff_of_pos Spos fun i hi ↦ (Finset.mem_filter.mp hi).2).mp (by linarith)
    have hcneg : Sneg.card ≤ 1 := (sum_sq_eq_sq_sum_iff_of_pos Sneg
      fun i hi ↦ neg_pos.mpr (Finset.mem_filter.mp hi).2).mp (by linarith)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcpos with hc0 | hc1
    · left; have hSpos_e : Spos = ∅ := Finset.card_eq_zero.mp hc0
      have hE0 : convexAdjEnergy G α = 0 := by rw [hE, ← hPN, hSpos_e, Finset.sum_empty, add_zero]
      rw [hE0, zero_pow two_ne_zero] at hsq; linarith
    · right; obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hc1
      have hi₀_mem : i₀ ∈ Spos := hi₀ ▸ Finset.mem_singleton_self i₀
      have hpos_h : 0 < η i₀ := (Finset.mem_filter.mp hi₀_mem).2
      have hSneg_ne : Sneg.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by
        rw [hi₀, Finset.sum_singleton, h, Finset.sum_empty] at hPN; linarith
      obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp
        (by have := Finset.card_pos.mpr hSneg_ne; omega : Sneg.card = 1)
      have hj₀_mem : j₀ ∈ Sneg := hj₀ ▸ Finset.mem_singleton_self j₀
      have hij : i₀ ≠ j₀ := fun h ↦ by
        have := (Finset.mem_filter.mp hj₀_mem).2; subst h; linarith
      have hj₀_eq : η j₀ = -η i₀ := by
        rw [hi₀, Finset.sum_singleton, hj₀, Finset.sum_singleton] at hPN; linarith
      refine ⟨by simpa [Finset.card_pair hij] using Finset.card_le_univ ({i₀, j₀} : Finset _),
        η i₀, hpos_h, ?_⟩
      have hother (k) (hki : k ≠ i₀) (hkj : k ≠ j₀) : η k = 0 := by
        have h1 : k ∉ Spos := by rw [hi₀, Finset.mem_singleton]; exact hki
        have h2 : k ∉ Sneg := by rw [hj₀, Finset.mem_singleton]; exact hkj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Spos, Sneg] at h1 h2
        linarith
      let rest := (Finset.univ.erase i₀).erase j₀
      have hval : (Finset.univ : Finset (Fin (Fintype.card V))).val = i₀ ::ₘ j₀ ::ₘ rest.val := by
        have h1 := congrArg Finset.val (Finset.insert_erase (Finset.mem_univ i₀)).symm
        have h2 := congrArg Finset.val
          (Finset.insert_erase (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩)).symm
        rw [Finset.insert_val_of_notMem (Finset.notMem_erase _ _)] at h1 h2; rw [h1, h2]
      have hrest_card : rest.card = Fintype.card V - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
      rw [convexAdjSpectrum_eq_map_univ_sorted, hval, Multiset.map_cons, Multiset.map_cons,
        show G.sortedConvexAdjEigenvalue α i₀ = convexAdjMean G α + η i₀ by
          dsimp [η]; rw [convexAdjDeviation_def]; ring,
        show G.sortedConvexAdjEigenvalue α j₀ = convexAdjMean G α - η i₀ by
          dsimp [η] at hj₀_eq ⊢; rw [sub_eq_add_neg, ← hj₀_eq, convexAdjDeviation_def]; ring,
        Multiset.map_congr rfl (g := fun _ ↦ convexAdjMean G α) fun k hk ↦ by
          have hm := Finset.mem_def.mpr hk
          have h0 := hother k (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
            (Finset.mem_erase.mp hm).1
          dsimp [η] at h0; rw [convexAdjDeviation_def] at h0; linarith,
        Multiset.map_const', Finset.card_val, hrest_card]; rfl
  · rintro (hy0 | ⟨_, h, hh, hspec⟩)
    · rw [← lemma_2_sum_sq_deviation] at hy0
      have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hy0
      rw [convexAdjEnergy_def, Finset.sum_eq_zero fun i hi ↦ by
        rw [sq_eq_zero_iff.mp (hall0 i hi), abs_zero], ← lemma_2_sum_sq_deviation, hy0, mul_zero,
        Real.sqrt_zero]
    · have hE_eq : convexAdjEnergy G α = 2 * h := by
        rw [convexAdjEnergy_eq_multiset_sum, hspec, Multiset.map_add, Multiset.sum_add]
        simp [Multiset.insert_eq_cons, abs_of_pos hh]; ring
      have hy_eq : convexAdjEnergyVar G α = 2 * h ^ 2 := by
        rw [convexAdjEnergyVar_eq_multiset_sum, hspec, Multiset.map_add, Multiset.sum_add]
        simp [Multiset.insert_eq_cons]; ring
      rw [hE_eq, hy_eq, show 2 * (2 * h ^ 2) = (2 * h) ^ 2 by ring, Real.sqrt_sq (by linarith)]

end Theorem2_1

/-! ### 3. `theorem 3`: Oboudi–AM-GM Lower Bound and Equality Characterizations -/

section Theorem3

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Strict positivity of the largest absolute deviation `s_0` when $1 \le m$ and $\alpha < 1$. -/
theorem sortedConvexAdjAbsDev_zero_pos [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : 1 ≤ #G.edgeFinset) {α : ℝ} (hα1 : α < 1) :
    0 < sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ := by
  have hy := convexAdjEnergyVar_pos G hm hα1
  have hsum : 0 < ∑ i : Fin (Fintype.card V), sortedConvexAdjAbsDev G α i ^ 2 := by
    rwa [sum_sq_sortedConvexAdjAbsDev, lemma_2_sum_sq_deviation]
  by_contra hle
  have hs0_eq : sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ = 0 :=
    le_antisymm (not_lt.mp hle) (sortedConvexAdjAbsDev_nonneg G α _)
  have hall : ∑ i : Fin (Fintype.card V), sortedConvexAdjAbsDev G α i ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [le_antisymm ((sortedConvexAdjAbsDev_antitone G α (Fin.zero_le i)).trans_eq hs0_eq)
        (sortedConvexAdjAbsDev_nonneg G α i), zero_pow two_ne_zero]
  linarith

private lemma oboudi_energy_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) {α : ℝ} :
    let s0 := sortedConvexAdjAbsDev G α ⟨0, by omega⟩
    let slast := sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩
    convexAdjEnergyVar G α + (Fintype.card V : ℝ) * s0 * slast =
        convexAdjEnergy G α * (s0 + slast) ↔
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ Fintype.card V ∧
        (∀ i : Fin (Fintype.card V), i.1 < t → sortedConvexAdjAbsDev G α i = s0) ∧
        (∀ i : Fin (Fintype.card V), t ≤ i.1 → sortedConvexAdjAbsDev G α i = slast) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h := lemma_3_oboudi_eq_iff (by omega : 1 ≤ Fintype.card V)
    (sortedConvexAdjAbsDev_antitone G α)
  rw [sum_sq_sortedConvexAdjAbsDev, lemma_2_sum_sq_deviation,
    ← convexAdjEnergy_eq_sum_sorted, eq_comm] at h; exact h

private lemma oboudi_am_gm_ineqs (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hm : 1 ≤ #G.edgeFinset) {α : ℝ} (hα1 : α < 1) :
    let s0 := sortedConvexAdjAbsDev G α ⟨0, by omega⟩
    let slast := sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩
    convexAdjEnergyVar G α + (Fintype.card V : ℝ) * s0 * slast ≤
        convexAdjEnergy G α * (s0 + slast) ∧
      2 * Real.sqrt (convexAdjEnergyVar G α * (Fintype.card V : ℝ)) * Real.sqrt (s0 * slast) ≤
        convexAdjEnergyVar G α + (Fintype.card V : ℝ) * s0 * slast ∧
      (convexAdjEnergyVar G α + (Fintype.card V : ℝ) * s0 * slast =
          2 * Real.sqrt (convexAdjEnergyVar G α * (Fintype.card V : ℝ)) * Real.sqrt (s0 * slast) ↔
        convexAdjEnergyVar G α = (Fintype.card V : ℝ) * s0 * slast) := by
  intro s0 slast; have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hslast_nn := sortedConvexAdjAbsDev_nonneg G α ⟨Fintype.card V - 1, by omega⟩
  have hy_nn := convexAdjEnergyVar_nonneg G α
  have hs0_pos := sortedConvexAdjAbsDev_zero_pos G hm hα1
  have hob :=
    lemma_3_oboudi_ineq (by omega : 1 ≤ Fintype.card V) (sortedConvexAdjAbsDev_antitone G α)
  rw [sum_sq_sortedConvexAdjAbsDev, lemma_2_sum_sq_deviation,
    ← convexAdjEnergy_eq_sum_sorted] at hob
  have hdiff : (Real.sqrt (convexAdjEnergyVar G α) -
        Real.sqrt ((Fintype.card V : ℝ) * s0 * slast)) ^ 2 =
      convexAdjEnergyVar G α + (Fintype.card V : ℝ) * s0 * slast -
        2 * Real.sqrt (convexAdjEnergyVar G α * (Fintype.card V : ℝ)) *
          Real.sqrt (s0 * slast) := by
    rw [sub_sq, Real.sq_sqrt hy_nn, Real.sq_sqrt (by positivity), mul_assoc 2,
      ← Real.sqrt_mul hy_nn,
      show convexAdjEnergyVar G α * ((Fintype.card V : ℝ) * s0 * slast) =
        (convexAdjEnergyVar G α * (Fintype.card V : ℝ)) * (s0 * slast) by ring,
      Real.sqrt_mul (mul_nonneg hy_nn (Nat.cast_nonneg _)), ← mul_assoc]; ring
  refine ⟨hob, by linarith [sq_nonneg (Real.sqrt (convexAdjEnergyVar G α) -
    Real.sqrt ((Fintype.card V : ℝ) * s0 * slast))], ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩⟩
  · have hsr := congrArg (· ^ 2) (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith :
      (Real.sqrt (convexAdjEnergyVar G α) - Real.sqrt ((Fintype.card V : ℝ) * s0 * slast)) ^ 2 =
        0)))
    rwa [Real.sq_sqrt hy_nn, Real.sq_sqrt (by positivity)] at hsr
  · rw [← heq, sub_self, zero_pow two_ne_zero] at hdiff; linarith

/-- Unconditional Oboudi–AM-GM energy lower bound:
$2\sqrt{yn}\sqrt{s_0 s_{n-1}}/(s_0 + s_{n-1}) \le E$ for $n \ge 2, m \ge 1, \alpha < 1$. -/
theorem thm_3_convexAdjEnergy_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hm : 1 ≤ #G.edgeFinset) {α : ℝ} (hα1 : α < 1) :
    let s0 := sortedConvexAdjAbsDev G α ⟨0, by omega⟩
    let slast := sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩
    2 * Real.sqrt (convexAdjEnergyVar G α * (Fintype.card V : ℝ)) *
        (Real.sqrt (s0 * slast) / (s0 + slast)) ≤
      convexAdjEnergy G α := by
  intro s0 slast; have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hsum_pos : 0 < s0 + slast := add_pos_of_pos_of_nonneg
    (sortedConvexAdjAbsDev_zero_pos G hm hα1) (sortedConvexAdjAbsDev_nonneg G α _)
  obtain ⟨hob, ham, _⟩ := oboudi_am_gm_ineqs G hn hm hα1
  rw [show 2 * Real.sqrt (convexAdjEnergyVar G α * (Fintype.card V : ℝ)) *
      (Real.sqrt (s0 * slast) / (s0 + slast)) = (2 * Real.sqrt (convexAdjEnergyVar G α *
      (Fintype.card V : ℝ)) * Real.sqrt (s0 * slast)) / (s0 + slast) by ring]
  exact (div_le_div_of_nonneg_right (ham.trans hob) hsum_pos.le).trans_eq
    (mul_div_cancel_right₀ _ hsum_pos.ne')

/-- General equality characterization for `thm_3_convexAdjEnergy_ge`: Oboudi two-value condition
AND `convexAdjEnergyVar G α = (Fintype.card V : ℝ) * s0 * slast`. -/
theorem thm_3_convexAdjEnergy_eq_iff_general (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hm : 1 ≤ #G.edgeFinset) {α : ℝ} (hα1 : α < 1) :
    let s0 := sortedConvexAdjAbsDev G α ⟨0, by omega⟩
    let slast := sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩
    convexAdjEnergy G α = 2 * Real.sqrt (convexAdjEnergyVar G α * (Fintype.card V : ℝ)) *
        (Real.sqrt (s0 * slast) / (s0 + slast)) ↔
      (∃ t : ℕ, 1 ≤ t ∧ t ≤ Fintype.card V ∧
          (∀ i : Fin (Fintype.card V), i.1 < t → sortedConvexAdjAbsDev G α i = s0) ∧
          (∀ i : Fin (Fintype.card V), t ≤ i.1 → sortedConvexAdjAbsDev G α i = slast)) ∧
        convexAdjEnergyVar G α = (Fintype.card V : ℝ) * s0 * slast := by
  intro s0 slast; have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hsum_pos : 0 < s0 + slast := add_pos_of_pos_of_nonneg
    (sortedConvexAdjAbsDev_zero_pos G hm hα1) (sortedConvexAdjAbsDev_nonneg G α _)
  obtain ⟨hob, ham, ham_iff⟩ := oboudi_am_gm_ineqs G hn hm hα1
  have hob_iff := oboudi_energy_eq_iff G hn (α := α)
  rw [show 2 * Real.sqrt (convexAdjEnergyVar G α * (Fintype.card V : ℝ)) *
      (Real.sqrt (s0 * slast) / (s0 + slast)) = (2 * Real.sqrt (convexAdjEnergyVar G α *
      (Fintype.card V : ℝ)) * Real.sqrt (s0 * slast)) / (s0 + slast) by ring,
    eq_div_iff hsum_pos.ne']
  exact ⟨fun heq ↦ ⟨hob_iff.mp (by linarith), ham_iff.mp (by linarith)⟩,
    fun ⟨ht, hy⟩ ↦ (hob_iff.mpr ht).symm.trans (ham_iff.mpr hy)⟩

private lemma two_value_spectrum_imp_thm3_eq [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) (hm : 1 ≤ #G.edgeFinset)
    {α : ℝ} (hα1 : α < 1) {h k : ℝ} {l' m' a b : ℕ}
    (hl' : 1 ≤ l') (hb : 1 ≤ b) (hk : 0 < k) (hkh : k < h)
    (hcard : l' + m' + a + b = Fintype.card V)
    (hrel1 : (l' : ℝ) * h = (b : ℝ) * k) (hrel2 : (m' : ℝ) * h = (a : ℝ) * k)
    (hspec : G.convexAdjSpectrum α =
      Multiset.replicate l' (convexAdjMean G α + h) +
        Multiset.replicate m' (convexAdjMean G α - h) +
        Multiset.replicate a (convexAdjMean G α + k) +
        Multiset.replicate b (convexAdjMean G α - k)) :
    let s0 := sortedConvexAdjAbsDev G α ⟨0, by omega⟩
    let slast := sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩
    convexAdjEnergy G α = 2 * Real.sqrt (convexAdjEnergyVar G α * (Fintype.card V : ℝ)) *
      (Real.sqrt (s0 * slast) / (s0 + slast)) := by
  intro s0 slast
  have hdev : ∀ p ∈ G.convexAdjSpectrum α,
      |p - convexAdjMean G α| = h ∨ |p - convexAdjMean G α| = k := fun p hp ↦ by
    rw [hspec] at hp; simp only [Multiset.mem_add, Multiset.mem_replicate] at hp
    rcases hp with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;>
      [left; left; right; right] <;> simp [abs_neg, abs_of_pos hk, abs_of_pos (hk.trans hkh)]
  have hs0_val : s0 = h := sortedConvexAdjAbsDev_zero_eq_of_le_of_mem G α h
    (fun p hp ↦ (hdev p hp).elim le_of_eq (· ▸ hkh.le))
    ⟨convexAdjMean G α + h, by
      rw [hspec]; simp only [Multiset.mem_add, Multiset.mem_replicate]
      exact Or.inl (Or.inl (Or.inl ⟨by omega, trivial⟩)), by simp [abs_of_pos (hk.trans hkh)]⟩
  have hslast_val : slast = k := sortedConvexAdjAbsDev_last_eq_of_ge_of_mem G α k
    (fun p hp ↦ (hdev p hp).elim (· ▸ hkh.le) (fun e ↦ e ▸ le_rfl))
    ⟨convexAdjMean G α - k, by
      rw [hspec]; simp only [Multiset.mem_add, Multiset.mem_replicate]
      exact Or.inr ⟨by omega, trivial⟩, by simp [abs_of_pos hk]⟩
  have hE_val : convexAdjEnergy G α = ((l' : ℝ) + (m' : ℝ)) * h + ((a : ℝ) + (b : ℝ)) * k := by
    rw [convexAdjEnergy_eq_multiset_sum, hspec]
    simp [abs_of_pos (hk.trans hkh), abs_of_pos hk]; ring
  have hy_val :
      convexAdjEnergyVar G α = ((l' : ℝ) + (m' : ℝ)) * h ^ 2 + ((a : ℝ) + (b : ℝ)) * k ^ 2 := by
    rw [convexAdjEnergyVar_eq_multiset_sum, hspec]; simp; ring
  have hcardR : (Fintype.card V : ℝ) = (l' : ℝ) + (m' : ℝ) + (a : ℝ) + (b : ℝ) := by
    exact_mod_cast hcard.symm
  have hy_eq : convexAdjEnergyVar G α = (Fintype.card V : ℝ) * s0 * slast := by
    rw [hy_val, hs0_val, hslast_val, hcardR]; linear_combination (h - k) * hrel1 + (h - k) * hrel2
  refine (thm_3_convexAdjEnergy_eq_iff_general G hn hm hα1).mpr
    ⟨(oboudi_energy_eq_iff G hn (α := α)).mp ?_, hy_eq⟩
  dsimp only [s0, slast] at hs0_val hslast_val
  rw [hE_val, hy_val, hs0_val, hslast_val, hcardR]; ring

private lemma isRegularOfDegree_one_thm3_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hm : 1 ≤ #G.edgeFinset) {α : ℝ} (hα1 : α < 1)
    (hreg1 : G.IsRegularOfDegree 1) :
    let s0 := sortedConvexAdjAbsDev G α ⟨0, by omega⟩
    let slast := sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩
    convexAdjEnergy G α = 2 * Real.sqrt (convexAdjEnergyVar G α * (Fintype.card V : ℝ)) *
      (Real.sqrt (s0 * slast) / (s0 + slast)) := by
  intro s0 slast; have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hpbar : convexAdjMean G α = α := by
    rw [isRegularOfDegree_convexAdjMean_eq hreg1 α, Nat.cast_one, mul_one]
  have hsub : G.convexAdjMatrix α - α • (1 : Matrix V V ℝ) = (1 - α) • G.adjMatrix ℝ := by
    ext u v; rcases eq_or_ne u v with rfl | huv; · simp [hreg1 u]
    · simp [huv, adjMatrix_apply]
  have hA2 : (G.adjMatrix ℝ) ^ 2 = 1 := by
    ext u v; rw [sq, Matrix.mul_apply]; by_cases huv : u = v
    · subst huv; rw [Matrix.one_apply_eq]
      simp_rw [show ∀ w : V, G.adjMatrix ℝ u w * G.adjMatrix ℝ w u =
        if G.Adj u w then (1 : ℝ) else 0 from fun w ↦ by simp [adjMatrix_apply, G.adj_comm]]
      simp_rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        show Finset.univ.filter (fun w : V ↦ G.Adj u w) = G.neighborFinset u from
          Finset.ext fun w ↦ by simp [mem_neighborFinset],
        G.card_neighborFinset_eq_degree, hreg1 u, nsmul_eq_mul, mul_one, Nat.cast_one]
    · rw [Matrix.one_apply_ne huv]; refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hw : G.Adj u w ∧ G.Adj w v
      · have h2 := Finset.card_le_card (show ({u, v} : Finset V) ⊆ G.neighborFinset w from
          fun x hx ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact (G.mem_neighborFinset w _).mpr hw.1.symm
            · rw [Finset.mem_singleton.mp hx]; exact (G.mem_neighborFinset w v).mpr hw.2)
        rw [Finset.card_pair huv, G.card_neighborFinset_eq_degree, hreg1 w] at h2; omega
      · rw [not_and_or] at hw; rcases hw with h | h <;> simp [adjMatrix_apply, h]
  have hmat : (G.convexAdjMatrix α - α • (1 : Matrix V V ℝ)) ^ 2 =
      (1 - α) ^ 2 • (1 : Matrix V V ℝ) := by
    rw [hsub, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, ← sq, hA2]
  have hall_abs (i : Fin (Fintype.card V)) : |convexAdjDeviation G α i| = 1 - α := by
    obtain ⟨v, hv0, hve⟩ := (mem_convexAdjSpectrum_iff_exists_eigenvector G α _).mp
      (sortedConvexAdjEigenvalue_mem_spectrum G α i)
    have h1 : (G.convexAdjMatrix α - α • (1 : Matrix V V ℝ)) *ᵥ v =
        (G.sortedConvexAdjEigenvalue α i - α) • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hve, sub_smul]
    have hv2 : (G.convexAdjMatrix α - α • (1 : Matrix V V ℝ)) ^ 2 *ᵥ v =
        (G.sortedConvexAdjEigenvalue α i - α) ^ 2 • v := by
      rw [sq, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h1, smul_smul, ← sq]
    rw [hmat, Matrix.smul_mulVec, Matrix.one_mulVec] at hv2
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hv0
    rw [convexAdjDeviation_def, hpbar, ← Real.sqrt_sq_eq_abs,
      (mul_right_cancel₀ hu (congrFun hv2 u)).symm, Real.sqrt_sq h1α.le]
  have hall_s (i : Fin (Fintype.card V)) : sortedConvexAdjAbsDev G α i = 1 - α := by
    obtain ⟨j, hj⟩ := exists_sortedConvexAdjAbsDev_eq G α i; exact hj.trans (hall_abs j)
  have hy_eq : convexAdjEnergyVar G α = (Fintype.card V : ℝ) * s0 * slast := by
    dsimp only [s0, slast]; rw [← lemma_2_sum_sq_deviation, hall_s, hall_s]
    simp_rw [fun i ↦ show convexAdjDeviation G α i ^ 2 = (1 - α) ^ 2 by rw [← sq_abs, hall_abs i],
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact (thm_3_convexAdjEnergy_eq_iff_general G hn hm hα1).mpr ⟨⟨Fintype.card V, by omega,
    le_rfl, fun i _ ↦ (hall_s i).trans (hall_s _).symm, fun i hi ↦ by omega⟩, hy_eq⟩

private lemma count_first_of_four_replicate {S : Multiset ℝ} {μ₁ μ₂ μ₃ μ₄ : ℝ}
    (h12 : μ₂ < μ₁) (h13 : μ₃ < μ₁) (h14 : μ₄ < μ₁) {l' m' a b : ℕ}
    (hspec : S = Multiset.replicate l' μ₁ + Multiset.replicate m' μ₂ +
      Multiset.replicate a μ₃ + Multiset.replicate b μ₄) : l' = S.count μ₁ := by
  have h := congrArg (Multiset.count μ₁) hspec
  simp only [Multiset.count_add, Multiset.count_replicate] at h
  split_ifs at h <;> first | exact h.symm | linarith

private lemma four_replicate_regular_eq {l' m' a b : ℕ} (r α : ℝ) :
    Multiset.replicate l' r + Multiset.replicate m' (r * (2 * α - 1)) +
        Multiset.replicate a (r * α + (1 - α)) + Multiset.replicate b (r * α - (1 - α)) =
      Multiset.replicate l' (α * r + r * (1 - α)) +
        Multiset.replicate m' (α * r - r * (1 - α)) +
        Multiset.replicate a (α * r + (1 - α)) + Multiset.replicate b (α * r - (1 - α)) := by
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;> (congr 1; ring)

/-- General spectral equality characterization for `thm_3_convexAdjEnergy_ge`, including
two-eigenvalue graphs ($1$-regular, disconnected $2 K_3$, $K_2 \sqcup K_1$ at $\alpha = 1/2$)
and four-eigenvalue regular and non-regular graphs. -/
theorem thm_3_convexAdjEnergy_eq_spectrum_general (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hm : 1 ≤ #G.edgeFinset) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    let s0 := sortedConvexAdjAbsDev G α ⟨0, by omega⟩
    let slast := sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩
    convexAdjEnergy G α =
        2 * Real.sqrt (convexAdjEnergyVar G α * (Fintype.card V : ℝ)) *
          (Real.sqrt (s0 * slast) / (s0 + slast)) ↔
      G.IsRegularOfDegree 1 ∨
        (∃ r : ℕ, G.IsRegularOfDegree r ∧ 2 ≤ r ∧
          ∃ l' m' a b : ℕ, 1 ≤ l' ∧ 1 ≤ b ∧
            l' + m' + a + b = Fintype.card V ∧ b = l' * r ∧ a = m' * r ∧
            G.convexAdjSpectrum α =
              Multiset.replicate l' (r : ℝ) +
                Multiset.replicate m' ((r : ℝ) * (2 * α - 1)) +
                Multiset.replicate a ((r : ℝ) * α + (1 - α)) +
                Multiset.replicate b ((r : ℝ) * α - (1 - α))) ∨
        (¬ G.IsRegular ∧ ∃ h k : ℝ, ∃ l' m' a b : ℕ,
          1 ≤ l' ∧ 1 ≤ b ∧
            2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) * (1 - α) < h ∧
            0 < k ∧ k < h ∧ l' + m' + a + b = Fintype.card V ∧
            (l' : ℝ) * h = (b : ℝ) * k ∧ (m' : ℝ) * h = (a : ℝ) * k ∧
            G.convexAdjSpectrum α =
              Multiset.replicate l' (convexAdjMean G α + h) +
                Multiset.replicate m' (convexAdjMean G α - h) +
                Multiset.replicate a (convexAdjMean G α + k) +
                Multiset.replicate b (convexAdjMean G α - k)) := by
  intro s0 slast; have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · intro heq
    obtain ⟨⟨t, _, _, hs1, hs2⟩, hy_eq⟩ :=
      (thm_3_convexAdjEnergy_eq_iff_general G hn hm hα1).mp heq
    change convexAdjEnergyVar G α = (Fintype.card V : ℝ) * s0 * slast at hy_eq
    have hs0_pos := sortedConvexAdjAbsDev_zero_pos G hm hα1
    have hy_pos := convexAdjEnergyVar_pos G hm hα1
    have hslast_pos : 0 < slast := by_contra fun hle ↦ by
      have h0 : slast = 0 := le_antisymm (not_lt.mp hle) (sortedConvexAdjAbsDev_nonneg G α _)
      rw [h0, mul_zero] at hy_eq; linarith
    have hslast_le : slast ≤ s0 :=
      sortedConvexAdjAbsDev_antitone G α (Fin.mk_le_mk.mpr (by omega))
    rcases eq_or_lt_of_le hslast_le with h_eq | h_lt
    · left
      have hall_abs (i) : |convexAdjDeviation G α i| = s0 := by
        obtain ⟨j, hj⟩ := exists_index_sortedConvexAdjAbsDev_eq G α i; rw [← hj]
        exact (lt_or_ge j.1 t).elim (hs1 j) fun hjt ↦ (hs2 j hjt).trans h_eq
      have hp0_eq : G.sortedConvexAdjEigenvalue α ⟨0, by omega⟩ = convexAdjMean G α + s0 := by
        have h0 := hall_abs ⟨0, by omega⟩
        rw [convexAdjDeviation_def, abs_of_pos (sub_pos.mpr
          (sortedConvexAdjEigenvalue_zero_sub_mean_pos G hm hα0 hα1))] at h0; linarith
      let μ₁ := convexAdjMean G α + s0; let μ₂ := convexAdjMean G α - s0
      have hμ_lt : μ₂ < μ₁ := by dsimp [μ₁, μ₂]; linarith
      have hμ₁_pos : 0 < μ₁ := by
        dsimp [μ₁]; rw [← hp0_eq]; exact sortedConvexAdjEigenvalue_zero_pos G hm hα0 hα1
      let a := (G.convexAdjSpectrum α).count μ₁; let b := (G.convexAdjSpectrum α).count μ₂
      have hspec_eq : G.convexAdjSpectrum α =
          Multiset.replicate a μ₁ + Multiset.replicate b μ₂ :=
        multiset_eq_replicate_two hμ_lt.ne' fun p hp ↦ by
          obtain ⟨i, -, rfl⟩ :=
            Multiset.mem_map.mp (convexAdjSpectrum_eq_map_univ_sorted G α ▸ hp)
          have hi := hall_abs i; rw [convexAdjDeviation_def, abs_eq hs0_pos.le] at hi
          exact hi.elim (fun h ↦ Or.inl (by dsimp [μ₁]; linarith))
            (fun h ↦ Or.inr (by dsimp [μ₂]; linarith))
      have hcard_ab : a + b = Fintype.card V := by
        have h := G.card_convexAdjSpectrum α; rw [hspec_eq] at h
        simpa [Multiset.card_add, Multiset.card_replicate] using h
      have hsum_dev : ((a : ℝ) - (b : ℝ)) * s0 = 0 := by
        have htr := lemma_2_sum_eigenvalues G α
        rw [← convexAdjSpectrum_sum_eq, hspec_eq, Multiset.sum_add, Multiset.sum_replicate,
          Multiset.sum_replicate, nsmul_eq_mul, nsmul_eq_mul] at htr
        have hcardR : (a : ℝ) + (b : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hcard_ab
        rw [show 2 * α * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * convexAdjMean G α by
          rw [convexAdjMean_def, mul_div_cancel₀ _ hn_ne]] at htr
        dsimp [μ₁, μ₂] at htr; linear_combination htr - convexAdjMean G α * hcardR
      exact (multiplicity_le_of_two_eigenvalues G hα0 hα1 hμ_lt hμ₁_pos hspec_eq).2
        (Nat.cast_injective
          (sub_eq_zero.mp ((mul_eq_zero.mp hsum_dev).resolve_right hs0_pos.ne')))
    · right; let pbar := convexAdjMean G α
      let l' := (G.convexAdjSpectrum α).count (pbar + s0)
      let m' := (G.convexAdjSpectrum α).count (pbar - s0)
      let a := (G.convexAdjSpectrum α).count (pbar + slast)
      let b := (G.convexAdjSpectrum α).count (pbar - slast)
      have hspec_eq := multiset_eq_replicate_four (S := G.convexAdjSpectrum α) (v₁ := pbar + s0)
        (v₂ := pbar - s0) (v₃ := pbar + slast) (v₄ := pbar - slast) (by linarith) (by linarith)
        (by linarith) fun p hp ↦ by
          obtain ⟨i, -, rfl⟩ :=
            Multiset.mem_map.mp (convexAdjSpectrum_eq_map_univ_sorted G α ▸ hp)
          obtain ⟨j, hj⟩ := exists_index_sortedConvexAdjAbsDev_eq G α i
          rcases (lt_or_ge j.1 t).elim (fun h ↦ Or.inl (hs1 j h))
              (fun h ↦ Or.inr (hs2 j h)) with h | h <;> rw [hj, convexAdjDeviation_def] at h
          · rw [abs_eq hs0_pos.le] at h
            exact h.elim (fun e ↦ Or.inl (by linarith)) (fun e ↦ Or.inr (Or.inl (by linarith)))
          · rw [abs_eq hslast_pos.le] at h
            exact h.elim (fun e ↦ Or.inr (Or.inr (Or.inl (by linarith))))
              (fun e ↦ Or.inr (Or.inr (Or.inr (by linarith))))
      have hcard_all : l' + m' + a + b = Fintype.card V := by
        have h := G.card_convexAdjSpectrum α; rw [hspec_eq] at h
        simpa [Multiset.card_add, Multiset.card_replicate, add_assoc] using h
      have hy_count : convexAdjEnergyVar G α =
          ((l' : ℝ) + (m' : ℝ)) * s0 ^ 2 + ((a : ℝ) + (b : ℝ)) * slast ^ 2 := by
        rw [convexAdjEnergyVar_eq_multiset_sum, hspec_eq]; simp [pbar, nsmul_eq_mul]; ring
      have hcardR : (l' : ℝ) + (m' : ℝ) + (a : ℝ) + (b : ℝ) = (Fintype.card V : ℝ) := by
        exact_mod_cast hcard_all
      have heq2 : ((l' : ℝ) + (m' : ℝ)) * s0 = ((a : ℝ) + (b : ℝ)) * slast := sub_eq_zero.mp
        ((mul_eq_zero.mp (by linear_combination hy_eq - hy_count - s0 * slast * hcardR :
          (s0 - slast) * (((l' : ℝ) + (m' : ℝ)) * s0 - ((a : ℝ) + (b : ℝ)) * slast) = 0)
          ).resolve_left (sub_pos.mpr h_lt).ne')
      have htr_dev : ((l' : ℝ) - (m' : ℝ)) * s0 + ((a : ℝ) - (b : ℝ)) * slast = 0 := by
        have htr := lemma_2_sum_eigenvalues G α
        rw [← convexAdjSpectrum_sum_eq, hspec_eq] at htr
        simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul] at htr
        rw [show 2 * α * (#G.edgeFinset : ℝ) = (Fintype.card V : ℝ) * pbar by
          dsimp [pbar]; rw [convexAdjMean_def, mul_div_cancel₀ _ hn_ne]] at htr
        linear_combination htr - pbar * hcardR
      have hrel1 : (l' : ℝ) * s0 = (b : ℝ) * slast := by linarith
      have hrel2 : (m' : ℝ) * s0 = (a : ℝ) * slast := by linarith
      have hl'_pos : 1 ≤ l' := by_contra fun hl0 ↦ by
        have hl'_zero : l' = 0 := by omega
        have hb_zero : b = 0 := Nat.cast_eq_zero.mp ((mul_eq_zero.mp (by
          rw [hl'_zero, Nat.cast_zero, zero_mul] at hrel1; exact hrel1.symm)).resolve_right
          hslast_pos.ne')
        have hspec2 : G.convexAdjSpectrum α =
            Multiset.replicate a (pbar + slast) + Multiset.replicate m' (pbar - s0) := by
          rw [hspec_eq]
          change Multiset.replicate l' _ + Multiset.replicate m' _ +
            Multiset.replicate a _ + Multiset.replicate b _ = _
          rw [hl'_zero, hb_zero, Multiset.replicate_zero, Multiset.replicate_zero,
            zero_add, add_zero, add_comm]
        have hp0_mem := sortedConvexAdjEigenvalue_mem_spectrum G α ⟨0, by omega⟩
        rw [hspec2, Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_replicate] at hp0_mem
        have := sortedConvexAdjEigenvalue_zero_sub_mean_pos G hm hα0 hα1
        have hp0_eq : G.sortedConvexAdjEigenvalue α ⟨0, by omega⟩ = pbar + slast :=
          hp0_mem.elim (fun h ↦ h.2) fun h ↦ by linarith [h.2]
        have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr fun ha0 ↦ by
          have : m' = 0 := Nat.cast_eq_zero.mp ((mul_eq_zero.mp (by
            rw [ha0, Nat.cast_zero, zero_mul] at hrel2; exact hrel2)).resolve_right hs0_pos.ne')
          omega
        have ham' := (multiplicity_le_of_two_eigenvalues G hα0 hα1 (by linarith :
          pbar - s0 < pbar + slast) (hp0_eq ▸ sortedConvexAdjEigenvalue_zero_pos G hm hα0 hα1)
          hspec2).1
        have : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
        nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ham') hs0_pos.le]
      have hb_pos : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr fun hb0 ↦ by
        have : l' = 0 := Nat.cast_eq_zero.mp ((mul_eq_zero.mp (by
          rw [hb0, Nat.cast_zero, zero_mul] at hrel1; exact hrel1)).resolve_right hs0_pos.ne')
        omega
      obtain ⟨hp0_eq, -⟩ := sortedConvexAdjEigenvalue_zero_eq_add G (h := s0) hα0 hα1
        (by rw [hspec_eq]; simp only [Multiset.mem_add, Multiset.mem_replicate]
            exact Or.inl (Or.inl (Or.inl ⟨Nat.ne_of_gt hl'_pos, rfl⟩))) fun p hp ↦ by
          rw [hspec_eq] at hp; simp only [Multiset.mem_add, Multiset.mem_replicate] at hp
          rcases hp with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> linarith
      have hpbar_eq : pbar = α * (2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ)) := by
        dsimp [pbar]; rw [convexAdjMean_def]; ring
      have hs0_ge_avg : 2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) * (1 - α) ≤ s0 := by
        have h4 := lemma_4_maxEigenvalue_ge G α
        rw [G.convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero hα0 hα1.le, hp0_eq] at h4
        linarith
      by_cases hreg : G.IsRegular
      · left; obtain ⟨r, hr⟩ := (G.isRegular_iff).mp hreg
        have hs0_eq : s0 = (r : ℝ) * (1 - α) := isRegular_sortedConvexAdjAbsDev_zero_eq hr hα0 hα1
        have hr_ne0 : r ≠ 0 := fun hr0 ↦ by
          subst hr0; have h0 := (isRegular_two_mul_edges_and_var hr α).1
          rw [Nat.cast_zero, mul_zero] at h0; exact absurd (Nat.cast_eq_zero.mp (by linarith :
            (#G.edgeFinset : ℝ) = 0)) (by omega)
        have hslast_eq : slast = 1 - α := by
          rw [(isRegular_two_mul_edges_and_var hr α).2, hs0_eq] at hy_eq
          exact (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hy_eq :
            ((Fintype.card V : ℝ) * (r : ℝ) * (1 - α)) * ((1 - α) - slast) = 0)).resolve_left
            (mul_ne_zero (mul_ne_zero hn_ne (Nat.cast_ne_zero.mpr hr_ne0)) h1α.ne'))).symm
        have hr_ge2 : 2 ≤ r := Nat.succ_le_of_lt
          (by exact_mod_cast (show (1 : ℝ) < r by nlinarith [h_lt, hs0_eq, hslast_eq]))
        have hmul_nat (x y : ℕ) (hxy : (x : ℝ) * s0 = (y : ℝ) * slast) : y = x * r :=
          Nat.cast_injective (show (y : ℝ) = ((x * r : ℕ) : ℝ) by
            rw [hs0_eq, hslast_eq] at hxy; push_cast
            have hfac : ((x : ℝ) * (r : ℝ) - (y : ℝ)) * (1 - α) = 0 := by linear_combination hxy
            linarith [(mul_eq_zero.mp hfac).resolve_right h1α.ne'])
        refine ⟨r, hr, hr_ge2, l', m', a, b, hl'_pos, hb_pos, hcard_all, hmul_nat l' b hrel1,
          hmul_nat m' a hrel2, ?_⟩
        rw [hspec_eq, four_replicate_regular_eq (r : ℝ) α]
        change Multiset.replicate l' _ + Multiset.replicate m' _ +
          Multiset.replicate a _ + Multiset.replicate b _ = _
        dsimp [pbar]; rw [isRegularOfDegree_convexAdjMean_eq hr α, hs0_eq, hslast_eq]
      · right
        have hs0_gt_avg : 2 * (#G.edgeFinset : ℝ) / (Fintype.card V : ℝ) * (1 - α) < s0 :=
          lt_of_le_of_ne hs0_ge_avg fun heq ↦ hreg (by
            rw [← lemma_4_maxEigenvalue_eq_iff_isRegular G hα0 hα1.le,
              G.convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero hα0 hα1.le, hp0_eq]
            linarith)
        exact ⟨hreg, s0, slast, l', m', a, b, hl'_pos, hb_pos, hs0_gt_avg, hslast_pos, h_lt,
          hcard_all, hrel1, hrel2, hspec_eq⟩
  · rintro (hreg1 | ⟨r, hr, hr2, l', m', a, b, hl', hb, hcard, hbr, har, hspec⟩ |
        ⟨_, h, k, l', m', a, b, hl', hb, _, hk_pos, hkh, hcard, hrel1, hrel2, hspec⟩)
    · exact isRegularOfDegree_one_thm3_eq G hn hm hα1 hreg1
    · have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      have hspec' := hspec.trans (four_replicate_regular_eq (r : ℝ) α)
      rw [← isRegularOfDegree_convexAdjMean_eq hr α] at hspec'
      exact two_value_spectrum_imp_thm3_eq G hn hm hα1 hl' hb h1α (by nlinarith) hcard
        (by rw [hbr, Nat.cast_mul]; ring) (by rw [har, Nat.cast_mul]; ring) hspec'
    · exact two_value_spectrum_imp_thm3_eq G hn hm hα1 hl' hb hk_pos hkh hcard hrel1 hrel2
        hspec

/-- Multiplicity-ratio identities for nonregular equality (`l' * h = b * k`, `m' * h = a * k`):
`l' * a = m' * b`, `m' = 0 ↔ a = 0`, and for `0 < m'` with `r := l'/m'`, `(1 + r)(m' + a) = n`. -/
theorem thm_3_convexAdjEnergy_eq_nonregular_ratio {n : ℕ} {h k : ℝ} {l' m' a b : ℕ}
    (hh : h ≠ 0) (hk : 0 < k) (hcard : l' + m' + a + b = n)
    (hrel1 : (l' : ℝ) * h = (b : ℝ) * k) (hrel2 : (m' : ℝ) * h = (a : ℝ) * k) :
    l' * a = m' * b ∧ (m' = 0 ↔ a = 0) ∧
      (0 < m' → let r : ℝ := (l' : ℝ) / (m' : ℝ)
        r = (b : ℝ) / (a : ℝ) ∧ (l' : ℝ) = (m' : ℝ) * r ∧ (b : ℝ) = (a : ℝ) * r ∧
          (1 + r) * ((m' : ℝ) + (a : ℝ)) = (n : ℝ)) := by
  have hprod : l' * a = m' * b := Nat.cast_injective ((mul_left_inj' hk.ne').mp (show
    ((l' * a : ℕ) : ℝ) * k = ((m' * b : ℕ) : ℝ) * k by
    push_cast; linear_combination (m' : ℝ) * hrel1 - (l' : ℝ) * hrel2))
  have hm0 : m' = 0 ↔ a = 0 := ⟨fun hm' ↦ Nat.cast_eq_zero.mp ((mul_eq_zero.mp (by
    rw [hm', Nat.cast_zero, zero_mul] at hrel2; exact hrel2.symm)).resolve_right hk.ne'),
    fun ha0 ↦ Nat.cast_eq_zero.mp ((mul_eq_zero.mp (by
      rw [ha0, Nat.cast_zero, zero_mul] at hrel2; exact hrel2)).resolve_right hh)⟩
  refine ⟨hprod, hm0, fun hm_pos ↦ ?_⟩
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun ha0 ↦ by rw [hm0.mpr ha0] at hm_pos; omega
  have hmR : (m' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
  have hr_eq : (l' : ℝ) / (m' : ℝ) = (b : ℝ) / (a : ℝ) := by
    field_simp [hmR, haR]; exact_mod_cast hprod
  refine ⟨hr_eq, by field_simp [hmR], by rw [hr_eq]; field_simp [haR], ?_⟩
  have h1 : (m' : ℝ) * ((l' : ℝ) / (m' : ℝ)) = (l' : ℝ) := by field_simp [hmR]
  have h2 : (a : ℝ) * ((l' : ℝ) / (m' : ℝ)) = (b : ℝ) := by rw [hr_eq]; field_simp [haR]
  rw [show (n : ℝ) = (l' : ℝ) + (m' : ℝ) + (a : ℝ) + (b : ℝ) by exact_mod_cast hcard.symm]
  linear_combination h1 + h2

private lemma top_abs_dev_summary (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (htop : G = ⊤) :
    let s0 := sortedConvexAdjAbsDev G α ⟨0, by omega⟩
    let slast := sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩
    G.IsRegularOfDegree (Fintype.card V - 1) ∧
      s0 = ((Fintype.card V : ℝ) - 1) * (1 - α) ∧ slast = 1 - α ∧
      convexAdjEnergy G α = 2 * ((Fintype.card V : ℝ) - 1) * (1 - α) ∧
      convexAdjEnergyVar G α =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * (1 - α) ^ 2 := by
  intro s0 slast; have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let e : G ≃g (⊤ : SimpleGraph V) := ⟨Equiv.refl V, fun {u v} ↦ by rw [htop]; rfl⟩
  have hreg : G.IsRegularOfDegree (Fintype.card V - 1) := fun v ↦
    (e.degree_eq v).symm ▸ IsRegularOfDegree.top (e v)
  have hspec : G.convexAdjSpectrum α = {(Fintype.card V : ℝ) - 1} +
      Multiset.replicate (Fintype.card V - 1) (α * (Fintype.card V : ℝ) - 1) :=
    (e.convexAdjSpectrum_eq α).trans (lemma_1_convexAdjSpectrum_top α)
  have hpbar : convexAdjMean G α = α * ((Fintype.card V : ℝ) - 1) := by
    rw [isRegularOfDegree_convexAdjMean_eq hreg α, Nat.cast_sub (by omega : 1 ≤ Fintype.card V),
      Nat.cast_one]
  have hn_ge2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hd1 : (Fintype.card V : ℝ) - 1 - convexAdjMean G α =
      ((Fintype.card V : ℝ) - 1) * (1 - α) := by rw [hpbar]; ring
  have hd2 : α * (Fintype.card V : ℝ) - 1 - convexAdjMean G α = -(1 - α) := by rw [hpbar]; ring
  refine ⟨hreg, ?_, ?_, ?_, ?_⟩
  · rw [show s0 = sortedConvexAdjAbsDev G α ⟨0, Fintype.card_pos⟩ from rfl,
      isRegular_sortedConvexAdjAbsDev_zero_eq hreg hα0 hα1,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  · refine sortedConvexAdjAbsDev_last_eq_of_ge_of_mem G α (1 - α) (fun p hp ↦ ?_)
      ⟨α * (Fintype.card V : ℝ) - 1,
        by rw [hspec, Multiset.mem_add, Multiset.mem_replicate]; exact Or.inr ⟨by omega, rfl⟩,
        by rw [hd2, abs_neg, abs_of_pos h1α]⟩
    rw [hspec, Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate] at hp
    rcases hp with rfl | ⟨_, rfl⟩
    · rw [hd1, abs_of_pos (by nlinarith)]; nlinarith
    · rw [hd2, abs_neg, abs_of_pos h1α]
  · rw [convexAdjEnergy_eq_multiset_sum, hspec, Multiset.map_add, Multiset.sum_add,
      Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_replicate,
      Multiset.sum_replicate, nsmul_eq_mul, hd1, hd2, abs_neg, abs_of_pos h1α,
      abs_of_pos (by nlinarith : 0 < ((Fintype.card V : ℝ) - 1) * (1 - α)),
      Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]; ring
  · rw [convexAdjEnergyVar_eq_multiset_sum, hspec]
    simp [hd1, hd2, Nat.cast_sub (by omega : 1 ≤ Fintype.card V)]; ring

private lemma connected_four_spec_aux {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {h k : ℝ} {l' m' a b : ℕ} (hl' : 1 ≤ l') (hk : 0 < k) (hkh : k < h)
    (hcard : l' + m' + a + b = Fintype.card V)
    (hrel1 : (l' : ℝ) * h = (b : ℝ) * k) (hrel2 : (m' : ℝ) * h = (a : ℝ) * k)
    (hspec : G.convexAdjSpectrum α =
      Multiset.replicate l' (convexAdjMean G α + h) +
        Multiset.replicate m' (convexAdjMean G α - h) +
        Multiset.replicate a (convexAdjMean G α + k) +
        Multiset.replicate b (convexAdjMean G α - k)) :
    G = ⊤ ∨
      ∃ l b' : ℕ, ∃ k' : ℝ, 2 ≤ l ∧ 2 ≤ b' ∧ 0 < k' ∧ l * (b' + 1) = Fintype.card V ∧
        G.convexAdjSpectrum α =
          {convexAdjMean G α + (b' : ℝ) * k'} +
            Multiset.replicate (l - 1) (convexAdjMean G α - (b' : ℝ) * k') +
            Multiset.replicate (b' * (l - 1)) (convexAdjMean G α + k') +
            Multiset.replicate b' (convexAdjMean G α - k') := by
  have : Nonempty V := hG.nonempty
  obtain ⟨-, hrad_eq⟩ := sortedConvexAdjEigenvalue_zero_eq_add G (h := h) hα0 hα1
    (by rw [hspec]; simp only [Multiset.mem_add, Multiset.mem_replicate]
        exact Or.inl (Or.inl (Or.inl ⟨Nat.ne_of_gt hl', trivial⟩))) fun p hp ↦ by
      rw [hspec] at hp; simp only [Multiset.mem_add, Multiset.mem_replicate] at hp
      rcases hp with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> linarith
  have hl'_eq1 : l' = 1 :=
    (count_first_of_four_replicate (by linarith) (by linarith) (by linarith) hspec).trans (by
      rw [← hrad_eq, ← convexAdjMultiplicity_def]
      exact proposition_1_eigenvalueMultiplicity_maxEigenvalue hG hα0 hα1)
  have hh_eq : h = (b : ℝ) * k := by rw [hl'_eq1, Nat.cast_one, one_mul] at hrel1; exact hrel1
  have hb2 : 2 ≤ b := Nat.succ_le_of_lt (by exact_mod_cast (show (1 : ℝ) < b by nlinarith))
  have ha : a = b * m' := Nat.cast_injective (show (a : ℝ) = ((b * m' : ℕ) : ℝ) by
    rw [hh_eq] at hrel2; push_cast
    linarith [(mul_eq_zero.mp (by linear_combination -hrel2 :
      ((a : ℝ) - (b : ℝ) * (m' : ℝ)) * k = 0)).resolve_right hk.ne'])
  rcases Nat.eq_zero_or_pos m' with rfl | hm'_pos
  · left; rw [mul_zero] at ha
    have hto : (G.convexAdjSpectrum α).toFinset =
        {convexAdjMean G α + h, convexAdjMean G α - k} := by
      ext x; rw [Multiset.mem_toFinset, hspec, ha, hl'_eq1, Multiset.replicate_zero,
        Multiset.replicate_zero, add_zero, add_zero, Multiset.mem_add, Multiset.mem_replicate,
        Multiset.mem_replicate, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hm ↦ hm.elim (fun h1 ↦ Or.inl h1.2) (fun h2 ↦ Or.inr h2.2),
        fun hm ↦ hm.elim (fun h1 ↦ Or.inl ⟨by omega, h1⟩) (fun h2 ↦ Or.inr ⟨by omega, h2⟩)⟩
    exact (thm_2_two_distinct_convexAdjEigenvalues_iff_complete hG hn hα0 hα1).mp
      (by rw [hto, Finset.card_pair (by linarith)])
  · right; refine ⟨m' + 1, b, k, by omega, hb2, hk, by rw [← hcard, hl'_eq1, ha]; ring, ?_⟩
    rw [hspec, hl'_eq1, Multiset.replicate_one, hh_eq, ha, Nat.add_sub_cancel]

/-- Connected spectral equality characterization for the Oboudi–AM-GM energy bound: for
connected $G$ ($n \ge 2$, $m \ge 1$, $\alpha \in [0, 1)$), equality holds iff $G = K_n$ or $G$ has
spectrum $\{\bar{p}+bk, [\bar{p}-bk]^{l-1}, [\bar{p}+k]^{b(l-1)}, [\bar{p}-k]^b\}$
($l, b \ge 2, k > 0, l(b+1)=n$). -/
theorem thm_3_convexAdjEnergy_eq_iff_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) (hm : 1 ≤ #G.edgeFinset)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    let s0 := sortedConvexAdjAbsDev G α ⟨0, by omega⟩
    let slast := sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩
    convexAdjEnergy G α = 2 * Real.sqrt (convexAdjEnergyVar G α * (Fintype.card V : ℝ)) *
        (Real.sqrt (s0 * slast) / (s0 + slast)) ↔
      G = ⊤ ∨
        (∃ l b : ℕ, ∃ k : ℝ, 2 ≤ l ∧ 2 ≤ b ∧ 0 < k ∧ l * (b + 1) = Fintype.card V ∧
          G.convexAdjSpectrum α =
            {convexAdjMean G α + (b : ℝ) * k} +
              Multiset.replicate (l - 1) (convexAdjMean G α - (b : ℝ) * k) +
              Multiset.replicate (b * (l - 1)) (convexAdjMean G α + k) +
              Multiset.replicate b (convexAdjMean G α - k)) := by
  intro s0 slast; have : Nonempty V := hG.nonempty; have h1α : 0 < 1 - α := sub_pos.mpr hα1
  constructor
  · intro heq
    rcases (thm_3_convexAdjEnergy_eq_spectrum_general G hn hm hα0 hα1).mp heq with
        hreg1 | ⟨r, hr, hr2, l', m', a, b, hl', _, hcard, hbr, har, hspec⟩ |
        ⟨_, h, k, l', m', a, b, hl', _, _, hk_pos, hkh, hcard, hrel1, hrel2, hspec⟩
    · exact Or.inl (connected_isRegularOfDegree_one_eq_top hG hreg1)
    · have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      have hspec' := hspec.trans (four_replicate_regular_eq (r : ℝ) α)
      rw [← isRegularOfDegree_convexAdjMean_eq hr α] at hspec'
      exact connected_four_spec_aux hG hn hα0 hα1 hl' h1α (by nlinarith) hcard
        (by rw [hbr, Nat.cast_mul]; ring) (by rw [har, Nat.cast_mul]; ring) hspec'
    · exact connected_four_spec_aux hG hn hα0 hα1 hl' hk_pos hkh hcard hrel1 hrel2 hspec
  · rintro (htop | ⟨l, b, k, hl, hb, hk, hnl, hspec⟩)
    · obtain ⟨_, hs0_val, hslast_val, hE, hy⟩ := top_abs_dev_summary G hn hα0 hα1 htop
      let nR : ℝ := Fintype.card V
      have hn_ge2 : (2 : ℝ) ≤ nR := by dsimp [nR]; exact_mod_cast hn
      dsimp only [s0, slast]; change _ = 2 * Real.sqrt (convexAdjEnergyVar G α * nR) * _
      rw [hE, hy, hs0_val, hslast_val,
        show nR * (nR - 1) * (1 - α) ^ 2 * nR = (nR * (1 - α)) ^ 2 * (nR - 1) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by nlinarith),
        show (nR - 1) * (1 - α) * (1 - α) = (1 - α) ^ 2 * (nR - 1) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1α.le,
        show (nR - 1) * (1 - α) + (1 - α) = nR * (1 - α) by ring]
      have hsq := Real.mul_self_sqrt (by linarith : 0 ≤ nR - 1)
      field_simp [show nR ≠ 0 by linarith, h1α.ne']; linarith
    · have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      have hcard' : 1 + (l - 1) + b * (l - 1) + b = Fintype.card V := by
        rw [← hnl, show 1 + (l - 1) + b * (l - 1) + b = (1 + (l - 1)) * (b + 1) by ring,
          show 1 + (l - 1) = l by omega]
      refine two_value_spectrum_imp_thm3_eq G hn hm hα1 (h := (b : ℝ) * k) le_rfl (by omega)
        hk (by nlinarith) hcard' (by simp) ?_ (by rwa [Multiset.replicate_one])
      push_cast; rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]; ring

end Theorem3

/-! ### 4. `corollary 1` and `corollary2` -/

section Corollaries1And2

private lemma cor1Const_div_sq_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (α : ℝ) :
    ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) *
        (α ^ 2 * ((#G.edgeFinset : ℝ) * (2 * (#G.edgeFinset : ℝ) /
            ((Fintype.card V : ℝ) - 1) + (Fintype.card V : ℝ) - 2)) +
          (1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) -
          4 * α ^ 2 * (#G.edgeFinset : ℝ) ^ 2 / (Fintype.card V : ℝ)) =
      cor1Const G α / (Fintype.card V : ℝ) ^ 2 := by
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cor1Const_def]; have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  field_simp [hn_ne, show (Fintype.card V : ℝ) - 1 ≠ 0 by linarith]; ring

private lemma convexAdjMatrix_trace {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    (G.convexAdjMatrix α).trace = 2 * α * (#G.edgeFinset : ℝ) := by
  rw [Matrix.trace]; simp only [Matrix.diag_apply, convexAdjMatrix_apply_self, ← Finset.mul_sum]
  rw [show ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) by
    simpa using congrArg (Nat.cast (R := ℝ)) G.sum_degrees_eq_twice_card_edges]; ring

private lemma convexAdjMatrix_sq_trace {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    ((G.convexAdjMatrix α) ^ 2).trace =
      α ^ 2 * G.firstZagrebIndex + (1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) := by
  rw [← lemma_2_sum_sq_eigenvalues G α,
    (G.isHermitian_convexAdjMatrix α).trace_pow_eq_sum_eigenvalues_pow 2]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  exact Fintype.sum_equiv e.symm _ _ fun j ↦ by
    simp [sortedConvexAdjEigenvalue_def, Matrix.IsHermitian.eigenvalues, e]

/-- Universal Chen–Wang + de Caen bound on the largest absolute eigenvalue deviation:
for $n \ge 2$ and $\alpha \in \mathbb{R}$, $s_0 \le \frac{\sqrt{c}}{n}$. -/
theorem sortedConvexAdjAbsDev_zero_le_sqrt_cor1Const_div {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) (α : ℝ) :
    sortedConvexAdjAbsDev G α ⟨0, by omega⟩ ≤
      Real.sqrt (cor1Const G α) / (Fintype.card V : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  obtain ⟨k, hk⟩ := exists_sortedConvexAdjAbsDev_eq G α ⟨0, Fintype.card_pos⟩
  rw [hk, convexAdjDeviation_def, sortedConvexAdjEigenvalue_def, convexAdjMean_def]
  have h5 := lemma_5_symm_abs_eigenvalue_sub_trace_div_le (G.isSymm_convexAdjMatrix α) k
  rw [convexAdjMatrix_trace, convexAdjMatrix_sq_trace] at h5
  refine h5.trans ((Real.sqrt_le_sqrt (?_ : _ ≤ cor1Const G α / (Fintype.card V : ℝ) ^ 2)
    ).trans_eq (by rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hn_pos.le]))
  rw [← cor1Const_div_sq_eq G hn α]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) hn_pos.le)
  have := mul_le_mul_of_nonneg_left (lemma_6_de_caen G hn) (sq_nonneg α)
  rw [show (2 * α * (#G.edgeFinset : ℝ)) ^ 2 = 4 * α ^ 2 * (#G.edgeFinset : ℝ) ^ 2 by ring]
  linarith

private lemma cor1Const_pos {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hm : 1 ≤ #G.edgeFinset) {α : ℝ} (hα1 : α < 1) :
    0 < cor1Const G α := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact Real.sqrt_pos.mp ((div_pos_iff_of_pos_right
    (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card V)).mp (lt_of_lt_of_le
      (sortedConvexAdjAbsDev_zero_pos G hm hα1)
      (sortedConvexAdjAbsDev_zero_le_sqrt_cor1Const_div G hn α)))

private lemma eq_top_of_sortedConvexAdjAbsDev_zero_eq_sqrt_cor1Const_div {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) (hm : 1 ≤ #G.edgeFinset) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (heq : sortedConvexAdjAbsDev G α ⟨0, by omega⟩ =
      Real.sqrt (cor1Const G α) / (Fintype.card V : ℝ)) : G = ⊤ := by
  have : Nonempty V := hG.nonempty; have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
  obtain ⟨k, hk⟩ := exists_sortedConvexAdjAbsDev_eq G α ⟨0, Fintype.card_pos⟩
  let η := convexAdjDeviation G α; let s := Finset.univ.erase k
  have hs_sum : ∑ i ∈ s, η i = -η k := by
    linarith [lemma_2_sum_deviation_eq_zero G α,
      Finset.add_sum_erase Finset.univ η (Finset.mem_univ k)]
  have hs_sq : ∑ i ∈ s, η i ^ 2 = convexAdjEnergyVar G α - η k ^ 2 := by
    linarith [lemma_2_sum_sq_deviation G α,
      Finset.add_sum_erase Finset.univ (fun i ↦ η i ^ 2) (Finset.mem_univ k)]
  have hs_card : (s.card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hc_eq : η k ^ 2 = cor1Const G α / (Fintype.card V : ℝ) ^ 2 := by
    have h2 := congrArg (· ^ 2) (hk.symm.trans heq)
    rwa [sq_abs, div_pow, Real.sq_sqrt (cor1Const_pos G hn hm hα1).le] at h2
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := η)
  rw [hs_sum, hs_sq, hs_card, neg_sq] at hcs
  have hk_sq : η k ^ 2 = ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) *
      convexAdjEnergyVar G α := le_antisymm
    (by rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]; nlinarith)
    (by rw [hc_eq, ← cor1Const_div_sq_eq G hn α]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [convexAdjEnergyVar_def]
        linarith [mul_le_mul_of_nonneg_left (lemma_6_de_caen G hn) (sq_nonneg α)])
  let c0 : ℝ := (-η k) / ((Fintype.card V : ℝ) - 1)
  have hvar0 : ∑ i ∈ s, (η i - c0) ^ 2 = 0 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      show ∑ i ∈ s, 2 * η i * c0 = 2 * c0 * ∑ i ∈ s, η i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      Finset.sum_const, nsmul_eq_mul, hs_card, hs_sq, hs_sum]
    dsimp [c0]; have hn_ne := hn_pos.ne'; have hn1_ne := hn1_pos.ne'; field_simp
    linarith [show (Fintype.card V : ℝ) * η k ^ 2 = ((Fintype.card V : ℝ) - 1) *
      convexAdjEnergyVar G α by rw [hk_sq]; field_simp]
  have hall_eq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hvar0
  have hdev (i) : G.sortedConvexAdjEigenvalue α i = convexAdjMean G α + η i := by
    dsimp [η]; rw [convexAdjDeviation_def]; ring
  have hconst (i : Fin (Fintype.card V)) (hik : i ≠ k) :
      G.sortedConvexAdjEigenvalue α i = convexAdjMean G α + c0 := by
    have := sq_eq_zero_iff.mp (hall_eq i (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩))
    rw [hdev i]; linarith
  have hne_eig : G.sortedConvexAdjEigenvalue α k ≠ convexAdjMean G α + c0 := fun heq_k ↦ by
    have hkc : η k = c0 := by rw [hdev k] at heq_k; linarith
    dsimp [c0] at hkc; rw [eq_div_iff hn1_pos.ne'] at hkc
    have hk0 : η k = 0 :=
      (mul_eq_zero.mp (by linarith : (Fintype.card V : ℝ) * η k = 0)).resolve_left hn_pos.ne'
    exact (hk ▸ sortedConvexAdjAbsDev_zero_pos G hm hα1).ne'
      (by dsimp [η] at hk0; rw [hk0, abs_zero])
  have hto : (G.convexAdjSpectrum α).toFinset =
      {G.sortedConvexAdjEigenvalue α k, convexAdjMean G α + c0} := by
    ext x; rw [Multiset.mem_toFinset, convexAdjSpectrum_eq_map_univ_sorted, Multiset.mem_map,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨i, _, hi⟩ ↦ hi ▸ (eq_or_ne i k).elim (fun h ↦ Or.inl (congrArg _ h))
      fun hik ↦ Or.inr (hconst i hik), fun hx ↦ hx.elim (fun h ↦ ⟨k, Finset.mem_univ k, h.symm⟩)
      fun h ↦ let ⟨j, hj⟩ := Finset.exists_mem_ne (s := Finset.univ) (by
        rw [Finset.card_univ, Fintype.card_fin]; omega) k
        ⟨j, Finset.mem_univ j, h.symm ▸ hconst j hj.2⟩⟩
  exact (thm_2_two_distinct_convexAdjEigenvalues_iff_complete hG hn hα0 hα1).mp
    (by rw [hto, Finset.card_pair hne_eig])

private lemma cor_energy_chain {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V) (hm : 2 ≤ #G.edgeFinset)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {r : ℝ} (hr : 1 < r)
    (hslast : Real.sqrt (cor1Const G α) / (r * (Fintype.card V : ℝ)) ≤
      sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩) :
    let s0 := sortedConvexAdjAbsDev G α ⟨0, by omega⟩
    let slast := sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩
    2 * Real.sqrt r / (1 + r) *
        Real.sqrt (((1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) +
          α ^ 2 / 2 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2) *
          (Fintype.card V : ℝ)) ≤ convexAdjEnergy G α ∧
      (convexAdjEnergy G α =
          2 * Real.sqrt r / (1 + r) *
            Real.sqrt (((1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) +
              α ^ 2 / 2 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2) *
              (Fintype.card V : ℝ)) →
        G = ⊤ ∧ s0 = r * slast) := by
  intro s0 slast; have : Nonempty V := hG.nonempty
  let M : ℝ := ((1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) +
    α ^ 2 / 2 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2) * (Fintype.card V : ℝ)
  change 2 * Real.sqrt r / (1 + r) * Real.sqrt M ≤ _ ∧
    (_ = 2 * Real.sqrt r / (1 + r) * Real.sqrt M → _)
  let L := Real.sqrt (cor1Const G α) / (r * (Fintype.card V : ℝ))
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hL_pos : 0 < L :=
    div_pos (Real.sqrt_pos.mpr (cor1Const_pos G (by omega) (by omega) hα1)) (by positivity)
  have hs0_le : s0 ≤ r * L := by
    have h := sortedConvexAdjAbsDev_zero_le_sqrt_cor1Const_div G (by omega) α; dsimp [s0, L]
    rwa [show r * (Real.sqrt (cor1Const G α) / (r * (Fintype.card V : ℝ))) =
      Real.sqrt (cor1Const G α) / (Fintype.card V : ℝ) by field_simp [(zero_lt_one.trans hr).ne']]
  obtain ⟨hratio', hratio_iff⟩ := ratio_bounds_ineq_and_eq_iff hL_pos hslast
    (sortedConvexAdjAbsDev_antitone G α (Fin.mk_le_mk.mpr (by omega))) hs0_le hr
  have hratio : Real.sqrt r / (1 + r) ≤ Real.sqrt (s0 * slast) / (s0 + slast) := by
    rwa [mul_comm s0 slast, add_comm s0 slast]
  have hmil : M ≤ convexAdjEnergyVar G α * (Fintype.card V : ℝ) := by
    have hM := mul_le_mul_of_nonneg_left (theorem_2_milovanovic_ineq G) (sq_nonneg α)
    exact mul_le_mul_of_nonneg_right (by rw [convexAdjEnergyVar_def]; linarith [hM, show
      α ^ 2 * (4 * (#G.edgeFinset : ℝ) ^ 2 / (Fintype.card V : ℝ) +
        ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 / 2) = 4 * α ^ 2 *
        (#G.edgeFinset : ℝ) ^ 2 / (Fintype.card V : ℝ) + α ^ 2 / 2 *
        ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2 by ring]) hn_pos.le
  have h0_le : 2 * Real.sqrt r / (1 + r) * Real.sqrt M ≤
      2 * Real.sqrt (convexAdjEnergyVar G α * (Fintype.card V : ℝ)) *
        (Real.sqrt r / (1 + r)) := by
    have hsqrt_le := Real.sqrt_le_sqrt hmil
    rw [show 2 * Real.sqrt r / (1 + r) * Real.sqrt M =
      2 * Real.sqrt M * (Real.sqrt r / (1 + r)) by ring]; gcongr
  have h1_le : 2 * Real.sqrt (convexAdjEnergyVar G α * (Fintype.card V : ℝ)) *
      (Real.sqrt r / (1 + r)) ≤
      2 * Real.sqrt (convexAdjEnergyVar G α * (Fintype.card V : ℝ)) *
        (Real.sqrt (s0 * slast) / (s0 + slast)) :=
    mul_le_mul_of_nonneg_left hratio (by positivity)
  have hthm3 := thm_3_convexAdjEnergy_ge G (by omega) (by omega) hα1
  refine ⟨h0_le.trans (h1_le.trans hthm3), fun heq ↦ ?_⟩
  have hratio_eq : Real.sqrt (s0 * slast) / (s0 + slast) = Real.sqrt r / (1 + r) :=
    mul_left_cancel₀ (mul_pos two_pos
      (Real.sqrt_pos.mpr (mul_pos (convexAdjEnergyVar_pos G (by omega) hα1) hn_pos))).ne'
      (by linarith [hthm3])
  dsimp only [s0, slast] at hratio_eq
  rw [mul_comm (sortedConvexAdjAbsDev G α ⟨0, _⟩),
    add_comm (sortedConvexAdjAbsDev G α ⟨0, _⟩)] at hratio_eq
  have hbounds := hratio_iff.mp hratio_eq
  have hs0_eq : sortedConvexAdjAbsDev G α ⟨0, by omega⟩ =
      Real.sqrt (cor1Const G α) / (Fintype.card V : ℝ) := by
    rw [hbounds.2]; dsimp [L]; field_simp [(zero_lt_one.trans hr).ne']
  exact ⟨eq_top_of_sortedConvexAdjAbsDev_zero_eq_sqrt_cor1Const_div hG (by omega) (by omega)
    hα0 hα1 hs0_eq, by dsimp only [s0, slast]; rw [hbounds.1, hbounds.2]⟩

/-- For connected $G$ ($n \ge 3, m \ge 2, \alpha \in [0, 1)$) with
$s_{n-1} \ge \frac{\sqrt{c}}{2n}$,
$\frac{2\sqrt{2}}{3} \sqrt{((1-\alpha)^2 2m + \frac{\alpha^2}{2}(\Delta - \delta)^2)n} \le E$. -/
theorem cor_1_convexAdjEnergy_ge {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V) (hm : 2 ≤ #G.edgeFinset)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hslast : Real.sqrt (cor1Const G α) / (2 * (Fintype.card V : ℝ)) ≤
      sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩) :
    2 * Real.sqrt 2 / 3 *
        Real.sqrt (((1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) +
          α ^ 2 / 2 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2) * (Fintype.card V : ℝ)) ≤
      convexAdjEnergy G α := by
  have hc := (cor_energy_chain hG hn hm hα0 hα1 (by norm_num : (1 : ℝ) < 2) hslast).1
  rwa [show (1 : ℝ) + 2 = 3 by norm_num] at hc

/-- Equality characterization for `cor_1_convexAdjEnergy_ge`: equality holds iff
`Fintype.card V = 3 ∧ G = ⊤`. -/
theorem cor_1_convexAdjEnergy_eq_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V) (hm : 2 ≤ #G.edgeFinset)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hslast : Real.sqrt (cor1Const G α) / (2 * (Fintype.card V : ℝ)) ≤
      sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩) :
    convexAdjEnergy G α =
        2 * Real.sqrt 2 / 3 *
          Real.sqrt (((1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) +
            α ^ 2 / 2 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2) * (Fintype.card V : ℝ)) ↔
      Fintype.card V = 3 ∧ G = ⊤ := by
  have : Nonempty V := hG.nonempty; have h1α : 0 < 1 - α := sub_pos.mpr hα1
  constructor
  · intro heq
    have hc := (cor_energy_chain hG hn hm hα0 hα1 (by norm_num : (1 : ℝ) < 2) hslast).2
    rw [show (1 : ℝ) + 2 = 3 by norm_num] at hc
    obtain ⟨htop, hs0_2⟩ := hc heq
    obtain ⟨_, hs0_top, hslast_top, _, _⟩ := top_abs_dev_summary G (by omega) hα0 hα1 htop
    rw [hs0_top, hslast_top] at hs0_2
    exact ⟨Nat.cast_injective (by norm_num; exact sub_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination hs0_2 : ((Fintype.card V : ℝ) - 3) * (1 - α) = 0)).resolve_right
      h1α.ne')), htop⟩
  · rintro ⟨hcard3, htop⟩
    obtain ⟨hreg, _, _, hE, _⟩ := top_abs_dev_summary G (by omega) hα0 hα1 htop
    have hm3 : #G.edgeFinset = 3 := by
      have h2m := G.sum_degrees_eq_twice_card_edges
      simp_rw [hreg _] at h2m; simp [hcard3] at h2m; omega
    rw [hE, show (#G.edgeFinset : ℝ) = 3 by exact_mod_cast hm3,
      show (Fintype.card V : ℝ) = 3 by exact_mod_cast hcard3,
      show G.maxDegree = 2 by rw [hreg.maxDegree_eq, hcard3],
      show G.minDegree = 2 by rw [hreg.minDegree_eq, hcard3], Nat.cast_ofNat,
      show ((1 - α) ^ 2 * (2 * 3) + α ^ 2 / 2 * ((2 : ℝ) - 2) ^ 2) * 3 =
          (3 * Real.sqrt 2 * (1 - α)) ^ 2 by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring,
      Real.sqrt_sq (by positivity), show (3 : ℝ) - 1 = 2 by norm_num,
      show 2 * Real.sqrt 2 / 3 * (3 * Real.sqrt 2 * (1 - α)) =
        2 * (Real.sqrt 2 * Real.sqrt 2) * (1 - α) by ring, Real.mul_self_sqrt (by norm_num)]

/-- Isomorphism-form equality characterization for `cor_1_convexAdjEnergy_ge`:
equality holds iff `Nonempty (G ≃g (⊤ : SimpleGraph (Fin 3)))`. -/
theorem cor_1_convexAdjEnergy_eq_iff_iso_top_fin_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hm : 2 ≤ #G.edgeFinset) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hslast : Real.sqrt (cor1Const G α) / (2 * (Fintype.card V : ℝ)) ≤
      sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩) :
    convexAdjEnergy G α =
        2 * Real.sqrt 2 / 3 *
          Real.sqrt (((1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) +
            α ^ 2 / 2 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2) * (Fintype.card V : ℝ)) ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin 3))) := by
  rw [cor_1_convexAdjEnergy_eq_iff hG hn hm hα0 hα1 hslast]
  refine ⟨fun ⟨h3, htop⟩ ↦ let e := Fintype.equivFinOfCardEq h3
    ⟨{ toEquiv := e, map_rel_iff' := fun {u v} ↦ by rw [htop]; simp [e.injective.ne_iff] }⟩,
    fun ⟨e⟩ ↦ ⟨(Fintype.card_congr e.toEquiv).trans (Fintype.card_fin 3), by
      ext u v; exact ⟨fun h ↦ G.ne_of_adj h, fun huv ↦ e.map_rel_iff.mp (e.injective.ne huv)⟩⟩⟩

/-- For connected $G$ ($n \ge 3, m \ge 2$, $\alpha \in [0, 1)$) with
$s_{n-1} \ge \frac{\sqrt{c}}{n^3}$,
$\frac{2n}{1+n^2} \sqrt{((1-\alpha)^2 2m + \frac{\alpha^2}{2}(\Delta - \delta)^2)n} < E$. -/
theorem cor_2_convexAdjEnergy_gt {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V) (hm : 2 ≤ #G.edgeFinset)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hslast : Real.sqrt (cor1Const G α) / ((Fintype.card V : ℝ) ^ 3) ≤
      sortedConvexAdjAbsDev G α ⟨Fintype.card V - 1, by omega⟩) :
    2 * (Fintype.card V : ℝ) / (1 + (Fintype.card V : ℝ) ^ 2) *
        Real.sqrt (((1 - α) ^ 2 * (2 * (#G.edgeFinset : ℝ)) +
          α ^ 2 / 2 * ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ 2) * (Fintype.card V : ℝ)) <
      convexAdjEnergy G α := by
  have : Nonempty V := hG.nonempty; have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let nR : ℝ := Fintype.card V; have hn_ge3 : 3 ≤ nR := by dsimp [nR]; exact_mod_cast hn
  have hc := cor_energy_chain hG hn hm hα0 hα1 (by nlinarith : 1 < nR ^ 2)
    (by simpa [nR, pow_succ] using hslast)
  rw [Real.sqrt_sq (by linarith : 0 ≤ nR)] at hc
  refine hc.1.lt_of_ne fun heq ↦ ?_
  obtain ⟨htop, hs0_n2⟩ := hc.2 heq.symm
  obtain ⟨_, hs0_top, hslast_top, _, _⟩ := top_abs_dev_summary G (by omega) hα0 hα1 htop
  rw [hs0_top, hslast_top] at hs0_n2
  nlinarith [(mul_eq_zero.mp (by linear_combination -hs0_n2 :
    (nR ^ 2 - (nR - 1)) * (1 - α) = 0)).resolve_right h1α.ne']

end Corollaries1And2

end Papers.arxiv_2304_00554
