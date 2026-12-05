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
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.DistanceRegular.EdgeRegular

/-!
# Spectral and Zagreb Counterexamples (`arXiv:2304.00554`, Sections 2–3)

Formalizes genuine simple-graph and real-matrix disproofs for discrepancies in Sections 2 and 3 of
the compiled source of Konch–Bharali–Pirzada (`arXiv:2304.00554`), using standard Lean axioms
only, together with shared disjoint-sum spectral helpers used by
`Papers.arxiv_2304_00554.EnergyCounterexamples`:

* Section 2 preliminaries:
  - `counterexample_lemma_5_nonsymm`: $3 \times 3$ cyclic permutation matrix disproving Chen–Wang
    without symmetry.
  - `counterexample_theorem_2_milovanovic_eq_paw`: paw graph disproving necessity of regularity
    in Milovanović's Zagreb equality.
  - `counterexample_lemma_8_fath_tabar_eq_p4`: $P_4$ disproving necessity of regularity in
    Fath–Tabar's Zagreb equality.
  - `counterexample_proposition_1_alpha_one`: $K_2$ at $\alpha = 1$ disproving multiplicity $1$
    for the largest $A_\alpha$-eigenvalue without $\alpha < 1$.
* Section 3 SRG errata:
  - `counterexample_srg_discriminant_typo`: $C_5$ at $\alpha = 1/2$ refuting the un-squared $d$.
  - `counterexample_srg_multiplicity_sign_swap`: $C_4$ at $\alpha = 0$ refuting swapped signs
    in $m_1, m_2$.
  - `counterexample_srg_disconnected_two_k2`: $2K_2$ refuting omission of $c > 0$.
  - `counterexample_srg_complete_k3`: $K_3$ refuting omission of $r + 1 < n$.
  - `counterexample_srg_alpha_one`: $C_5$ at $\alpha = 1$ refuting omission of $\alpha < 1$.
-/

public section

open scoped Matrix Polynomial Finset
open SimpleGraph

namespace Papers.arxiv_2304_00554

/-! ### 1. Paw Graph and Disjoint-Sum Spectral Helpers -/

section GraphsAndHelpers

/-- The paw graph on `Fin 4`: triangle `0-1-2` together with pendant edge `2-3`. -/
def pawGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hne, h | h | h⟩
    · exact ⟨hne.symm, Or.inl ⟨h.2, h.1⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨h.2, h.1⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl ⟨h.2, h.1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `pawGraph`. -/
theorem pawGraph_adj (u v : Fin 4) :
    pawGraph.Adj u v ↔
      u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)) :=
  Iff.rfl

/-- Definitional expansion of `pawGraph`. -/
theorem pawGraph_def :
    pawGraph =
      { Adj := fun u v : Fin 4 ↦
          u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := by
  ext u v
  exact pawGraph_adj u v

/-- Decidable adjacency on `pawGraph`. -/
instance instDecidableRelPawGraphAdj : DecidableRel pawGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (pawGraph_adj u v)

private lemma isRegularOfDegree_convert {V : Type*} {G : SimpleGraph V}
    {lf₁ lf₂ : G.LocallyFinite} {d : ℕ}
    (h : @SimpleGraph.IsRegularOfDegree V G lf₁ d) :
    @SimpleGraph.IsRegularOfDegree V G lf₂ d := fun v ↦ by
  convert h v

/-- Vertex degree of `Sum.inl v` in the disjoint union `G ⊕g H` equals `G.degree v`. -/
theorem degree_sum_inl {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) [Fintype (G.neighborSet v)]
    [Fintype ((G ⊕g H).neighborSet (Sum.inl v))] :
    (G ⊕g H).degree (Sum.inl v) = G.degree v := by
  rw [← (G ⊕g H).card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
  let e : ↥((G ⊕g H).neighborSet (Sum.inl v)) ≃ ↥(G.neighborSet v) :=
    { toFun := fun ⟨x, hx⟩ ↦ by
        rcases x with u | w
        · exact ⟨u, (sum_adj_inl (G := G) (H := H)).mp hx⟩
        · exact absurd hx (not_adj_sum_inl_inr (G := G) (H := H) v w)
      invFun := fun x ↦ ⟨Sum.inl x.1, (sum_adj_inl (G := G) (H := H)).mpr x.2⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with u | w
        · rfl
        · exact absurd hx (not_adj_sum_inl_inr (G := G) (H := H) v w)
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact Fintype.card_congr e

/-- Vertex degree of `Sum.inr w` in the disjoint union `G ⊕g H` equals `H.degree w`. -/
theorem degree_sum_inr {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (w : W) [Fintype (H.neighborSet w)]
    [Fintype ((G ⊕g H).neighborSet (Sum.inr w))] :
    (G ⊕g H).degree (Sum.inr w) = H.degree w := by
  rw [← (G ⊕g H).card_neighborSet_eq_degree, ← H.card_neighborSet_eq_degree]
  let e : ↥((G ⊕g H).neighborSet (Sum.inr w)) ≃ ↥(H.neighborSet w) :=
    { toFun := fun ⟨x, hx⟩ ↦ by
        rcases x with v | u
        · exact absurd hx.symm (not_adj_sum_inl_inr (G := G) (H := H) v w)
        · exact ⟨u, (sum_adj_inr (G := G) (H := H)).mp hx⟩
      invFun := fun x ↦ ⟨Sum.inr x.1, (sum_adj_inr (G := G) (H := H)).mpr x.2⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with v | u
        · exact absurd hx.symm (not_adj_sum_inl_inr (G := G) (H := H) v w)
        · rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact Fintype.card_congr e

/-- Edge count of a disjoint union `G ⊕g H` equals `#G.edgeFinset + #H.edgeFinset`. -/
theorem card_edgeFinset_sum {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] :
    #(G ⊕g H).edgeFinset = #G.edgeFinset + #H.edgeFinset := by
  have hS := (G ⊕g H).sum_degrees_eq_twice_card_edges
  have hG := G.sum_degrees_eq_twice_card_edges
  have hH := H.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hS
  have hl : ∑ v : V, (G ⊕g H).degree (Sum.inl v) = ∑ v : V, G.degree v :=
    Finset.sum_congr rfl fun v _ ↦ by convert degree_sum_inl G H v
  have hr : ∑ w : W, (G ⊕g H).degree (Sum.inr w) = ∑ w : W, H.degree w :=
    Finset.sum_congr rfl fun w _ ↦ by convert degree_sum_inr G H w
  rw [hl, hr, hG, hH] at hS
  omega

/-- The $A_\alpha$-spectrum multiset of `G ⊕g H` is `G.convexAdjSpectrum α + H.convexAdjSpectrum α`.
-/
theorem convexAdjSpectrum_sum {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] (α : ℝ) :
    (G ⊕g H).convexAdjSpectrum α = G.convexAdjSpectrum α + H.convexAdjSpectrum α := by
  have hmat : (G ⊕g H).convexAdjMatrix α =
      Matrix.fromBlocks (G.convexAdjMatrix α) 0 0 (H.convexAdjMatrix α) := by
    ext (u | u) (v | v)
    · by_cases huv : u = v
      · subst huv
        rw [Matrix.fromBlocks_apply₁₁, convexAdjMatrix_apply_self,
          convexAdjMatrix_apply_self, degree_sum_inl]
      · rw [Matrix.fromBlocks_apply₁₁,
          convexAdjMatrix_apply_ne _ _ (Sum.inl_injective.ne huv),
          convexAdjMatrix_apply_ne _ _ huv]
        simp only [sum_adj_inl]
    · rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        convexAdjMatrix_apply_ne _ _ Sum.inl_ne_inr, ite_eq_right_iff]
      intro h; exact absurd h (not_adj_sum_inl_inr u v)
    · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        convexAdjMatrix_apply_ne _ _ Sum.inr_ne_inl, ite_eq_right_iff]
      intro h; exact absurd h.symm (not_adj_sum_inl_inr v u)
    · by_cases huv : u = v
      · subst huv
        rw [Matrix.fromBlocks_apply₂₂, convexAdjMatrix_apply_self,
          convexAdjMatrix_apply_self, degree_sum_inr]
      · rw [Matrix.fromBlocks_apply₂₂,
          convexAdjMatrix_apply_ne _ _ (Sum.inr_injective.ne huv),
          convexAdjMatrix_apply_ne _ _ huv]
        simp only [sum_adj_inr]
  have hcp : (G ⊕g H).convexAdjCharpoly α = G.convexAdjCharpoly α * H.convexAdjCharpoly α := by
    rw [convexAdjCharpoly_def, convexAdjCharpoly_def, convexAdjCharpoly_def, hmat,
      Matrix.charpoly_fromBlocks_zero₁₂]
  rw [convexAdjSpectrum_def, convexAdjSpectrum_def, convexAdjSpectrum_def, hcp,
    Polynomial.roots_mul (mul_ne_zero (G.monic_convexAdjCharpoly α).ne_zero
      (H.monic_convexAdjCharpoly α).ne_zero)]

/-- Expresses `convexAdjEnergy G α` directly as the multiset sum over `G.convexAdjSpectrum α`. -/
theorem convexAdjEnergy_eq_sum_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    convexAdjEnergy G α =
      ((G.convexAdjSpectrum α).map fun p ↦ |p - convexAdjMean G α|).sum := by
  rw [convexAdjEnergy_def, convexAdjSpectrum_eq_map_univ_sorted, Multiset.map_map,
    ← Finset.sum_eq_multiset_sum]
  simp_rw [convexAdjDeviation_def]
  rfl

end GraphsAndHelpers

/-! ### 2. Section 2 Counterexamples -/

section Section2Counterexamples

/-- Disproof of the Chen–Wang spectral upper bound without symmetry: the $3 \times 3$ nonnegative
cyclic permutation matrix `B` has `1` as its unique real eigenvalue (with eigenvector
`fun _ ↦ 1`), while the trace-based bound evaluates to `0 < 1`. -/
theorem counterexample_lemma_5_nonsymm :
    let B : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if (i.1 + 1) % 3 = j.1 then 1 else 0
    (∀ i j : Fin 3, 0 ≤ B i j) ∧
      3 ≤ Fintype.card (Fin 3) ∧
      (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ B *ᵥ v = (1 : ℝ) • v) ∧
      B.charpoly.eval 1 = 0 ∧
      (∀ μ : ℝ, B.charpoly.eval μ = 0 → μ = 1) ∧
      B.trace / (Fintype.card (Fin 3) : ℝ) +
        Real.sqrt (((Fintype.card (Fin 3) : ℝ) - 1) / (Fintype.card (Fin 3) : ℝ) *
          ((B ^ 2).trace - B.trace ^ 2 / (Fintype.card (Fin 3) : ℝ))) = 0 ∧
      B.trace / (Fintype.card (Fin 3) : ℝ) +
        Real.sqrt (((Fintype.card (Fin 3) : ℝ) - 1) / (Fintype.card (Fin 3) : ℝ) *
          ((B ^ 2).trace - B.trace ^ 2 / (Fintype.card (Fin 3) : ℝ))) < 1 := by
  intro B
  have hnn : ∀ i j : Fin 3, 0 ≤ B i j := fun i j ↦ by
    dsimp [B]; split_ifs <;> norm_num
  have hv : B *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : Fin 3 ↦ (1 : ℝ)) := by
    ext i
    fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, B, Matrix.of_apply,
        Fin.val_zero, Fin.val_one, Fin.val_two, Pi.smul_apply, smul_eq_mul, mul_one] <;>
      norm_num
  have hcp : ∀ μ : ℝ, B.charpoly.eval μ = μ ^ 3 - 1 := fun μ ↦ by
    rw [Matrix.eval_charpoly, Matrix.det_fin_three]
    simp [B, Matrix.scalar_apply]
    ring
  have heval1 : B.charpoly.eval 1 = 0 := by rw [hcp]; norm_num
  have huniq : ∀ μ : ℝ, B.charpoly.eval μ = 0 → μ = 1 := fun μ hμ ↦ by
    rw [hcp] at hμ
    have hfac : (μ - 1) * ((μ + 1 / 2) ^ 2 + 3 / 4) = 0 := by linarith
    have hpos : (μ + 1 / 2) ^ 2 + 3 / 4 ≠ 0 := by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos)
  have htr : B.trace = 0 := by
    simp only [B, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.of_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  have htr2 : (B ^ 2).trace = 0 := by
    rw [sq]
    simp only [B, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  have hrhs : B.trace / (Fintype.card (Fin 3) : ℝ) +
      Real.sqrt (((Fintype.card (Fin 3) : ℝ) - 1) / (Fintype.card (Fin 3) : ℝ) *
        ((B ^ 2).trace - B.trace ^ 2 / (Fintype.card (Fin 3) : ℝ))) = 0 := by
    rw [htr, htr2, Fintype.card_fin]
    norm_num
  exact ⟨hnn, le_rfl, ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0), hv⟩, heval1, huniq,
    hrhs, by linarith⟩

/-- Disproof of the necessity of regularity in Milovanović's Zagreb equality: the paw graph
`pawGraph` on `Fin 4` is connected and non-regular yet achieves equality
$M_1(G) = \frac{4m^2}{n} + \frac{(\Delta - \delta)^2}{2} = 18$. -/
theorem counterexample_theorem_2_milovanovic_eq_paw :
    pawGraph.Connected ∧ ¬ pawGraph.IsRegular ∧
      pawGraph.firstZagrebIndex =
        4 * (#pawGraph.edgeFinset : ℝ) ^ 2 / (Fintype.card (Fin 4) : ℝ) +
          ((pawGraph.maxDegree : ℝ) - (pawGraph.minDegree : ℝ)) ^ 2 / 2 := by
  have h0 : pawGraph.neighborFinset 0 = {1, 2} := by
    ext x; fin_cases x <;> simp [mem_neighborFinset, pawGraph_adj]
  have h1 : pawGraph.neighborFinset 1 = {0, 2} := by
    ext x; fin_cases x <;> simp [mem_neighborFinset, pawGraph_adj]
  have h2 : pawGraph.neighborFinset 2 = {0, 1, 3} := by
    ext x; fin_cases x <;> simp [mem_neighborFinset, pawGraph_adj]
  have h3 : pawGraph.neighborFinset 3 = {2} := by
    ext x; fin_cases x <;> simp [mem_neighborFinset, pawGraph_adj]
  have hd0 : pawGraph.degree 0 = 2 := by rw [← card_neighborFinset_eq_degree, h0]; decide
  have hd1 : pawGraph.degree 1 = 2 := by rw [← card_neighborFinset_eq_degree, h1]; decide
  have hd2 : pawGraph.degree 2 = 3 := by rw [← card_neighborFinset_eq_degree, h2]; decide
  have hd3 : pawGraph.degree 3 = 1 := by rw [← card_neighborFinset_eq_degree, h3]; decide
  have hconn : pawGraph.Connected := by
    have hr2 : ∀ x : Fin 4, pawGraph.Reachable 2 x := fun x ↦ by
      fin_cases x
      · exact ((pawGraph_adj 2 0).mpr (by decide)).reachable
      · exact ((pawGraph_adj 2 1).mpr (by decide)).reachable
      · exact Reachable.refl 2
      · exact ((pawGraph_adj 2 3).mpr (by decide)).reachable
    exact ⟨fun u v ↦ (hr2 u).symm.trans (hr2 v)⟩
  have hnreg : ¬ pawGraph.IsRegular := by
    rintro ⟨d, hreg⟩
    have h23 := (hreg 2).trans (hreg 3).symm
    rw [hd2, hd3] at h23
    omega
  have hm : #pawGraph.edgeFinset = 4 := by
    have hsum := pawGraph.sum_degrees_eq_twice_card_edges
    rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3] at hsum
    omega
  have hz : pawGraph.firstZagrebIndex = 18 := by
    rw [pawGraph.firstZagrebIndex_eq_sum_degree_sq, Fin.sum_univ_four, hd0, hd1, hd2, hd3]
    norm_num
  have hmax : pawGraph.maxDegree = 3 := by
    refine le_antisymm (pawGraph.maxDegree_le_of_forall_degree_le 3 fun v ↦ ?_)
      (hd2 ▸ pawGraph.degree_le_maxDegree 2)
    fin_cases v <;> simp [hd0, hd1, hd2, hd3]
  have hmin : pawGraph.minDegree = 1 := by
    refine le_antisymm (hd3 ▸ pawGraph.minDegree_le_degree 3)
      (pawGraph.le_minDegree_of_forall_le_degree 1 fun v ↦ ?_)
    fin_cases v <;> simp [hd0, hd1, hd2, hd3]
  refine ⟨hconn, hnreg, ?_⟩
  rw [hz, hm, hmax, hmin, Fintype.card_fin]
  norm_num

/-- Disproof of the necessity of regularity in Fath–Tabar's Zagreb equality: `pathGraph 4` is
connected and non-regular yet achieves equality
$M_1(P_4) = \frac{4m^2}{n} + \frac{n}{4}(\Delta - \delta)^2 = 10$. -/
theorem counterexample_lemma_8_fath_tabar_eq_p4 :
    (pathGraph 4).Connected ∧ ¬ (pathGraph 4).IsRegular ∧
      (pathGraph 4).firstZagrebIndex =
        4 * (#(pathGraph 4).edgeFinset : ℝ) ^ 2 / (Fintype.card (Fin 4) : ℝ) +
          (Fintype.card (Fin 4) : ℝ) / 4 *
            (((pathGraph 4).maxDegree : ℝ) - ((pathGraph 4).minDegree : ℝ)) ^ 2 := by
  have h0 : (pathGraph 4).neighborFinset 0 = {1} := by
    ext x; fin_cases x <;> simp [mem_neighborFinset, pathGraph_adj]
  have h1 : (pathGraph 4).neighborFinset 1 = {0, 2} := by
    ext x; fin_cases x <;> simp [mem_neighborFinset, pathGraph_adj]
  have h2 : (pathGraph 4).neighborFinset 2 = {1, 3} := by
    ext x; fin_cases x <;> simp [mem_neighborFinset, pathGraph_adj]
  have h3 : (pathGraph 4).neighborFinset 3 = {2} := by
    ext x; fin_cases x <;> simp [mem_neighborFinset, pathGraph_adj]
  have hd0 : (pathGraph 4).degree 0 = 1 := by rw [← card_neighborFinset_eq_degree, h0]; decide
  have hd1 : (pathGraph 4).degree 1 = 2 := by rw [← card_neighborFinset_eq_degree, h1]; decide
  have hd2 : (pathGraph 4).degree 2 = 2 := by rw [← card_neighborFinset_eq_degree, h2]; decide
  have hd3 : (pathGraph 4).degree 3 = 1 := by rw [← card_neighborFinset_eq_degree, h3]; decide
  have hnreg : ¬ (pathGraph 4).IsRegular := by
    rintro ⟨d, hreg⟩
    have h01 := (hreg 0).trans (hreg 1).symm
    rw [hd0, hd1] at h01
    omega
  have hm : #(pathGraph 4).edgeFinset = 3 := by
    have hsum := (pathGraph 4).sum_degrees_eq_twice_card_edges
    rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3] at hsum
    omega
  have hz : (pathGraph 4).firstZagrebIndex = 10 := by
    rw [(pathGraph 4).firstZagrebIndex_eq_sum_degree_sq, Fin.sum_univ_four, hd0, hd1, hd2, hd3]
    norm_num
  have hmax : (pathGraph 4).maxDegree = 2 := by
    refine le_antisymm ((pathGraph 4).maxDegree_le_of_forall_degree_le 2 fun v ↦ ?_)
      (hd1 ▸ (pathGraph 4).degree_le_maxDegree 1)
    fin_cases v <;> simp [hd0, hd1, hd2, hd3]
  have hmin : (pathGraph 4).minDegree = 1 := by
    refine le_antisymm (hd0 ▸ (pathGraph 4).minDegree_le_degree 0)
      ((pathGraph 4).le_minDegree_of_forall_le_degree 1 fun v ↦ ?_)
    fin_cases v <;> simp [hd0, hd1, hd2, hd3]
  refine ⟨connected_pathGraph_add_one 3, hnreg, ?_⟩
  rw [hz, hm, hmax, hmin, Fintype.card_fin]
  norm_num

/-- Disproof of simplicity of the largest $A_\alpha$-eigenvalue without $\alpha < 1$: on the
connected graph `K₂ = (⊤ : SimpleGraph (Fin 2))` at `α = 1`, the largest eigenvalue is `1` with
multiplicity `2 ≠ 1`. -/
theorem counterexample_proposition_1_alpha_one :
    let G := (⊤ : SimpleGraph (Fin 2))
    G.Connected ∧ G.convexAdjSpectralRadius 1 = 1 ∧
      G.sortedConvexAdjEigenvalue 1 ⟨0, by decide⟩ = 1 ∧
      convexAdjMultiplicity G 1 (G.convexAdjSpectralRadius 1) = 2 ∧
      convexAdjMultiplicity G 1 (G.convexAdjSpectralRadius 1) ≠ 1 := by
  intro G
  have hreg : G.IsRegularOfDegree 1 := IsRegularOfDegree.top
  have hmax : G.maxDegree = 1 := hreg.maxDegree_eq
  have hrad : G.convexAdjSpectralRadius 1 = 1 := by
    rw [G.convexAdjSpectralRadius_one, hmax, Nat.cast_one]
  have hp0 : G.sortedConvexAdjEigenvalue 1 ⟨0, by decide⟩ = 1 := by
    rw [← G.convexAdjSpectralRadius_eq_sortedConvexAdjEigenvalue_zero zero_le_one le_rfl, hrad]
  have hspec : G.convexAdjSpectrum 1 = {(1 : ℝ), 1} := by
    rw [lemma_1_convexAdjSpectrum_top 1, Fintype.card_fin]
    norm_num
  have hmult : convexAdjMultiplicity G 1 (G.convexAdjSpectralRadius 1) = 2 := by
    rw [hrad, convexAdjMultiplicity_def, hspec]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    norm_num
  exact ⟨connected_top, hrad, hp0, hmult, by omega⟩

end Section2Counterexamples

/-! ### 3. Section 3 Strongly Regular Graph Errata -/

section SRGErrata

/-- Disproof of the un-squared discriminant formula for strongly regular graphs: on `cycleGraph 5`
(`(5, 2, 0, 1)`-SRG) at `α = 1 / 2`, the un-squared expression evaluates to `1 / 2`, whereas the
true discriminant `srgConvexAdjDiscriminant 2 0 1 (1 / 2)` is `5 / 4`. -/
theorem counterexample_srg_discriminant_typo :
    let dPaper : ℝ :=
      (2 * (2 : ℝ) * (1 / 2) + (1 - 1 / 2) * ((0 : ℝ) - 1)) +
        4 * (((2 : ℝ) - 1) * (1 - 1 / 2) ^ 2 -
          (2 : ℝ) * (1 / 2) * (1 - 1 / 2) * ((0 : ℝ) - 1) - (2 : ℝ) ^ 2 * (1 / 2) ^ 2)
    (cycleGraph 5).IsSRGWith 5 2 0 1 ∧
      dPaper = 1 / 2 ∧
      srgConvexAdjDiscriminant 2 0 1 (1 / 2) = 5 / 4 ∧
      dPaper ≠ srgConvexAdjDiscriminant 2 0 1 (1 / 2) := by
  intro dPaper
  have h1 : dPaper = 1 / 2 := by dsimp [dPaper]; norm_num
  have h2 : srgConvexAdjDiscriminant 2 0 1 (1 / 2) = 5 / 4 := by
    rw [srgConvexAdjDiscriminant_two_zero_one]; norm_num
  exact ⟨isSRGWith_cycleGraph_five, h1, h2, by linarith⟩

/-- Disproof of the swapped $\pm$ signs in the strongly regular multiplicity formulas: on
`cycleGraph 4` (`(4, 2, 0, 2)`-SRG) at `α = 0`, the true multiplicities of `0` and `-2` are `2`
and `1`, whereas the swapped signs yield `1` and `2`. -/
theorem counterexample_srg_multiplicity_sign_swap :
    let m : ℝ := (#(cycleGraph 4).edgeFinset : ℝ)
    let B : ℝ := 2 * (2 : ℝ) * 0 + (1 - 0) * ((0 : ℝ) - 2)
    let d : ℝ := srgConvexAdjDiscriminant 2 0 2 0
    let m₁Paper : ℝ := 1 / 2 * (((4 : ℝ) - 1) + (B * ((4 : ℝ) - 1) + 2 * (2 - 2 * 0 * m)) /
      Real.sqrt d)
    let m₂Paper : ℝ := 1 / 2 * (((4 : ℝ) - 1) - (B * ((4 : ℝ) - 1) + 2 * (2 - 2 * 0 * m)) /
      Real.sqrt d)
    (cycleGraph 4).IsSRGWith 4 2 0 2 ∧
      srgConvexAdjEigPos 2 0 2 0 = 0 ∧
      srgConvexAdjEigNeg 2 0 2 0 = -2 ∧
      convexAdjMultiplicity (cycleGraph 4) 0 0 = 2 ∧
      convexAdjMultiplicity (cycleGraph 4) 0 (-2) = 1 ∧
      m₁Paper = 1 ∧
      m₂Paper = 2 ∧
      m₁Paper ≠ (convexAdjMultiplicity (cycleGraph 4) 0 (srgConvexAdjEigPos 2 0 2 0) : ℝ) ∧
      m₂Paper ≠ (convexAdjMultiplicity (cycleGraph 4) 0 (srgConvexAdjEigNeg 2 0 2 0) : ℝ) := by
  intro m B d m₁Paper m₂Paper
  have hsrg := isSRGWith_cycleGraph_four
  have hspec := srg_convexAdjSpectrum_eq hsrg (by decide) (by decide) (zero_lt_one (α := ℝ))
  have hd : d = 4 := by dsimp [d]; rw [srgConvexAdjDiscriminant_def]; norm_num
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpos : srgConvexAdjEigPos 2 0 2 0 = 0 := by
    rw [srgConvexAdjEigPos_def, show srgConvexAdjDiscriminant 2 0 2 0 = 4 from hd]
    norm_num [hsq4]
  have hneg : srgConvexAdjEigNeg 2 0 2 0 = -2 := by
    rw [srgConvexAdjEigNeg_def, show srgConvexAdjDiscriminant 2 0 2 0 = 4 from hd]
    norm_num [hsq4]
  have hm1R : (convexAdjMultiplicity (cycleGraph 4) 0 0 : ℝ) = 2 := by
    have h := hspec.2.2.1
    rw [hpos, show srgConvexAdjDiscriminant 2 0 2 0 = 4 from hd, hsq4] at h
    linarith
  have hm2R : (convexAdjMultiplicity (cycleGraph 4) 0 (-2) : ℝ) = 1 := by
    have h := hspec.2.2.2
    rw [hneg, show srgConvexAdjDiscriminant 2 0 2 0 = 4 from hd, hsq4] at h
    linarith
  have hm1 : convexAdjMultiplicity (cycleGraph 4) 0 0 = 2 := by exact_mod_cast hm1R
  have hm2 : convexAdjMultiplicity (cycleGraph 4) 0 (-2) = 1 := by exact_mod_cast hm2R
  have hp1 : m₁Paper = 1 := by
    dsimp [m₁Paper, B, d]
    rw [show srgConvexAdjDiscriminant 2 0 2 0 = 4 from hd, hsq4]
    norm_num
  have hp2 : m₂Paper = 2 := by
    dsimp [m₂Paper, B, d]
    rw [show srgConvexAdjDiscriminant 2 0 2 0 = 4 from hd, hsq4]
    norm_num
  refine ⟨hsrg, hpos, hneg, hm1, hm2, hp1, hp2, ?_, ?_⟩
  · rw [hp1, hpos, hm1]; norm_num
  · rw [hp2, hneg, hm2]; norm_num

/-- Disproof of the strongly regular spectrum theorem without `0 < c` (disconnected SRGs):
`(⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))` satisfies `IsSRGWith 4 1 0 0`, yet at
`α = 0` the principal eigenvalue `r = 1` has multiplicity `2 ≠ 1`. -/
theorem counterexample_srg_disconnected_two_k2 :
    let G := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))
    G.IsSRGWith 4 1 0 0 ∧ ¬ G.Connected ∧
      convexAdjMultiplicity G 0 1 = 2 ∧ convexAdjMultiplicity G 0 1 ≠ 1 := by
  intro G
  have hreg : G.IsRegularOfDegree 1 := fun x ↦ by
    rcases x with a | a <;>
      [rw [degree_sum_inl]; rw [degree_sum_inr]] <;>
      simp [IsRegularOfDegree.top.degree_eq]
  have hsrg : G.IsSRGWith 4 1 0 0 :=
    { card := by simp
      regular := isRegularOfDegree_convert hreg
      of_adj := fun u v huv ↦ by
        rw [← card_neighborFinset_inter_eq_card_commonNeighbors, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hx
        rcases u with a | a <;> rcases v with b | b <;> rcases x with c | c
        · have h1 := (sum_adj_inl.mp huv).ne
          have h2 := (sum_adj_inl.mp hx.1).ne
          have h3 := (sum_adj_inl.mp hx.2).ne
          fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
        · exact not_adj_sum_inl_inr a c hx.1
        · exact not_adj_sum_inl_inr a b huv
        · exact not_adj_sum_inl_inr a b huv
        · exact not_adj_sum_inl_inr b a huv.symm
        · exact not_adj_sum_inl_inr b a huv.symm
        · exact not_adj_sum_inl_inr c b hx.2.symm
        · have h1 := (sum_adj_inr.mp huv).ne
          have h2 := (sum_adj_inr.mp hx.1).ne
          have h3 := (sum_adj_inr.mp hx.2).ne
          fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
      of_not_adj := fun u v hne hnadj ↦ by
        rw [← card_neighborFinset_inter_eq_card_commonNeighbors, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hx
        rcases u with a | a <;> rcases v with b | b <;> rcases x with c | c
        · exact hnadj (sum_adj_inl.mpr (Sum.inl_injective.ne_iff.mp hne))
        · exact hnadj (sum_adj_inl.mpr (Sum.inl_injective.ne_iff.mp hne))
        · exact not_adj_sum_inl_inr c b hx.2.symm
        · exact not_adj_sum_inl_inr a c hx.1
        · exact not_adj_sum_inl_inr c a hx.1.symm
        · exact not_adj_sum_inl_inr b c hx.2
        · exact hnadj (sum_adj_inr.mpr (Sum.inr_injective.ne_iff.mp hne))
        · exact hnadj (sum_adj_inr.mpr (Sum.inr_injective.ne_iff.mp hne)) }
  have hspec : G.convexAdjSpectrum 0 = {(1 : ℝ), 1, -1, -1} := by
    rw [convexAdjSpectrum_sum, lemma_1_convexAdjSpectrum_top (V := Fin 2) 0]
    norm_num
  have hmult : convexAdjMultiplicity G 0 1 = 2 := by
    rw [convexAdjMultiplicity_def, hspec]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    norm_num
  exact ⟨hsrg, not_connected_sum, hmult, by omega⟩

/-- Disproof of the strongly regular spectrum theorem without `r + 1 < n`:
`(⊤ : SimpleGraph (Fin 3))` is connected and satisfies `IsSRGWith 3 2 1 1` with `0 < c`, yet at
`α = 0` we have `srgConvexAdjEigPos 2 1 1 0 = 1 ∉ G.convexAdjSpectrum 0` (true multiplicity `0`),
while the closed-form multiplicity formulas predict `2` and `0` instead of `0` and `2`. -/
theorem counterexample_srg_complete_k3 :
    let G := (⊤ : SimpleGraph (Fin 3))
    let m : ℝ := (#G.edgeFinset : ℝ)
    let B : ℝ := 2 * (2 : ℝ) * 0 + (1 - 0) * ((1 : ℝ) - 1)
    let d : ℝ := srgConvexAdjDiscriminant 2 1 1 0
    let m₁Paper : ℝ := 1 / 2 * (((3 : ℝ) - 1) + (B * ((3 : ℝ) - 1) + 2 * (2 - 2 * 0 * m)) /
      Real.sqrt d)
    let m₂Paper : ℝ := 1 / 2 * (((3 : ℝ) - 1) - (B * ((3 : ℝ) - 1) + 2 * (2 - 2 * 0 * m)) /
      Real.sqrt d)
    G.Connected ∧ G.IsSRGWith 3 2 1 1 ∧ 0 < (1 : ℕ) ∧ 2 + 1 = 3 ∧
      d = 4 ∧ srgConvexAdjEigPos 2 1 1 0 = 1 ∧ srgConvexAdjEigNeg 2 1 1 0 = -1 ∧
      (1 : ℝ) ∉ G.convexAdjSpectrum 0 ∧
      convexAdjMultiplicity G 0 (srgConvexAdjEigPos 2 1 1 0) = 0 ∧
      convexAdjMultiplicity G 0 (srgConvexAdjEigNeg 2 1 1 0) = 2 ∧
      m₁Paper = 2 ∧ m₂Paper = 0 ∧
      m₁Paper ≠ (convexAdjMultiplicity G 0 (srgConvexAdjEigPos 2 1 1 0) : ℝ) ∧
      m₂Paper ≠ (convexAdjMultiplicity G 0 (srgConvexAdjEigNeg 2 1 1 0) : ℝ) := by
  intro G m B d m₁Paper m₂Paper
  have hsrg : G.IsSRGWith 3 2 1 1 :=
    { card := Fintype.card_fin 3
      regular := IsRegularOfDegree.top
      of_adj := fun u v huv ↦ by
        rw [← card_neighborFinset_inter_eq_card_commonNeighbors]
        fin_cases u <;> fin_cases v <;> first | exact absurd rfl (G.ne_of_adj huv) | decide
      of_not_adj := fun _ _ hne hnadj ↦ False.elim (hnadj hne) }
  have hd : d = 4 := by dsimp [d]; rw [srgConvexAdjDiscriminant_def]; norm_num
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpos : srgConvexAdjEigPos 2 1 1 0 = 1 := by
    rw [srgConvexAdjEigPos_def, show srgConvexAdjDiscriminant 2 1 1 0 = 4 from hd]
    norm_num [hsq4]
  have hneg : srgConvexAdjEigNeg 2 1 1 0 = -1 := by
    rw [srgConvexAdjEigNeg_def, show srgConvexAdjDiscriminant 2 1 1 0 = 4 from hd]
    norm_num [hsq4]
  have hspec : G.convexAdjSpectrum 0 = {(2 : ℝ), -1, -1} := by
    rw [lemma_1_convexAdjSpectrum_top 0, Fintype.card_fin]
    norm_num
    exact Multiset.cons_swap _ _ _
  have hnot : (1 : ℝ) ∉ G.convexAdjSpectrum 0 := by rw [hspec]; norm_num
  have hm1 : convexAdjMultiplicity G 0 (srgConvexAdjEigPos 2 1 1 0) = 0 := by
    rw [hpos, convexAdjMultiplicity_def, Multiset.count_eq_zero.mpr hnot]
  have hm2 : convexAdjMultiplicity G 0 (srgConvexAdjEigNeg 2 1 1 0) = 2 := by
    rw [hneg, convexAdjMultiplicity_def, hspec]
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
    norm_num
  have hp1 : m₁Paper = 2 := by
    dsimp [m₁Paper, B, d]
    rw [show srgConvexAdjDiscriminant 2 1 1 0 = 4 from hd, hsq4]
    norm_num
  have hp2 : m₂Paper = 0 := by
    dsimp [m₂Paper, B, d]
    rw [show srgConvexAdjDiscriminant 2 1 1 0 = 4 from hd, hsq4]
    norm_num
  refine ⟨connected_top, hsrg, Nat.one_pos, rfl, hd, hpos, hneg, hnot, hm1, hm2, hp1, hp2, ?_,
    ?_⟩
  · rw [hp1, hm1]; norm_num
  · rw [hp2, hm2]; norm_num

/-- Disproof of the strongly regular multiplicity formulas at `α = 1`: on `cycleGraph 5`
(`(5, 2, 0, 1)`-SRG), `srgConvexAdjDiscriminant 2 0 1 1` vanishes (division by zero) and the
principal eigenvalue `r = 2` has multiplicity `5 ≠ 1`. -/
theorem counterexample_srg_alpha_one :
    (cycleGraph 5).IsSRGWith 5 2 0 1 ∧
      srgConvexAdjDiscriminant 2 0 1 1 = 0 ∧
      convexAdjMultiplicity (cycleGraph 5) 1 2 = 5 ∧
      convexAdjMultiplicity (cycleGraph 5) 1 2 ≠ 1 := by
  have hd : srgConvexAdjDiscriminant 2 0 1 1 = 0 := by
    rw [srgConvexAdjDiscriminant_two_zero_one]; norm_num
  have hspec : (cycleGraph 5).convexAdjSpectrum 1 = Multiset.replicate 5 (2 : ℝ) := by
    rw [cycleGraph_five_srg_convexAdjSpectrum 1]
    norm_num
  have hm : convexAdjMultiplicity (cycleGraph 5) 1 2 = 5 := by
    rw [convexAdjMultiplicity_def, hspec, Multiset.count_replicate_self]
  exact ⟨isSRGWith_cycleGraph_five, hd, hm, by omega⟩

end SRGErrata

end Papers.arxiv_2304_00554
