module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iswar Mahato, M. Rajesh Kannan, "Extremal
   problems for the eccentricity matrices of complements of trees", arXiv:2301.01708 (v1),
   https://arxiv.org/abs/2301.01708. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01708.SpectralRadius
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum

import Mathlib.Tactic.Linter.Style
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Yuan's Theorem, Hofmeister's Cubic, and Odd-Order Extremal Trees

This module formalizes Yuan's minimum theorem for the second largest adjacency eigenvalue
$\lambda_2(T)$ of trees, Hofmeister's cubic polynomial and its unique positive real root, and the
odd-order ($n = 2s + 3$) upper bound and equality characterization for Hofmeister's maximum
theorem from Section 2 of Iswar Mahato and M. Rajesh Kannan, *Extremal problems for the
eccentricity matrices of complements of trees* (`arXiv:2301.01708v1`), under standard Lean
axioms.

## Main declarations

- **Yuan's theorem**: `adjSecondEigenvalue_treeT3`, `adjSecondEigenvalue_pathGraph_five`,
  `one_le_adjSecondEigenvalue_of_four_le_diam`, `one_le_adjSecondEigenvalue`.
- **Hofmeister's cubic & root**: `hofmeisterCubic`, `hofmeisterRoot`, `one_lt_hofmeisterRoot`,
  `hofmeisterRoot_pos`, `isRoot_hofmeisterCubic_hofmeisterRoot`,
  `eq_hofmeisterRoot_of_pos_of_isRoot`, `sqrt_lt_hofmeisterRoot`.
- **Odd-order trees**: `adjSecondEigenvalue_odd_le_and_eq_iff`.

## Source correspondence

- Section 2, Theorem 2.5 (`24-12-22.tex`, lines 204–206): `one_le_adjSecondEigenvalue`.
- Section 2, Theorem 2.6 (`24-12-22.tex`, lines 208–214, odd-order case and cubic):
  `hofmeisterCubic`, `hofmeisterRoot`, `adjSecondEigenvalue_odd_le_and_eq_iff`.
-/

public section

open SimpleGraph Polynomial
open scoped Matrix

namespace Papers.arxiv_2301_01708
/-! ### 1. Cauchy Interlacing Helpers, Root Counting, and Yuan's Minimum $\lambda_2(T)$ Theorem -/

section YuanMinSecondEigenvalue

private lemma adjSecondEigenvalue_le_of_embedding {W V : Type*} [Fintype W] [DecidableEq W]
    [Nontrivial W] [Fintype V] [DecidableEq V] [Nontrivial V]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (f : H ↪g G) : adjSecondEigenvalue H ≤ adjSecondEigenvalue G := by
  have hsub : (G.adjMatrix ℝ).submatrix f.toEmbedding f.toEmbedding = H.adjMatrix ℝ := by
    ext u v; simp [Matrix.submatrix_apply, adjMatrix_apply, f.map_adj_iff]
  have hinter := G.isHermitian_adjMatrix_real.eigenvalues₀_submatrix_le f.toEmbedding
    ⟨1, Fintype.one_lt_card⟩
  have hH : (G.isHermitian_adjMatrix_real.submatrix f.toEmbedding).eigenvalues₀
      ⟨1, Fintype.one_lt_card⟩ = H.adjEigenvalues ⟨1, Fintype.one_lt_card⟩ := by
    rw [adjEigenvalues_def]; congr 1
  have hG : G.isHermitian_adjMatrix_real.eigenvalues₀
      (Fin.castLE (Fintype.card_le_of_embedding f.toEmbedding) ⟨1, Fintype.one_lt_card⟩) =
      G.adjEigenvalues ⟨1, Fintype.one_lt_card⟩ := by rw [adjEigenvalues_def]; rfl
  rw [adjSecondEigenvalue_def, adjSecondEigenvalue_def, ← hH, ← hG]; exact hinter

/-- Cauchy interlacing bound bounding `adjSecondEigenvalue G` by the spectral radius of `G - c`. -/
lemma adjSecondEigenvalue_le_adjSpectralRadius_induce_compl_singleton
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 3 ≤ Fintype.card V) (c : V) :
    adjSecondEigenvalue G ≤ (G.induce ({c}ᶜ : Set V)).adjSpectralRadius := by
  let U := ({c}ᶜ : Set V)
  have hcardU : Fintype.card U = Fintype.card V - 1 := by
    change Fintype.card {x : V // x ≠ c} = Fintype.card V - 1; simp [Fintype.card_subtype_compl]
  have hposU : 0 < Fintype.card U := by omega
  have : Nonempty U := Fintype.card_pos_iff.mp hposU
  let emb : U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : (G.adjMatrix ℝ).submatrix emb emb = (G.induce U).adjMatrix ℝ := by
    ext u v; simp [emb, Matrix.submatrix_apply, adjMatrix_apply]
  have hinter := G.isHermitian_adjMatrix_real.eigenvalues₀_le_eigenvalues₀_submatrix emb ⟨0, hposU⟩
  have hidx : Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding emb))
      ((⟨0, hposU⟩ : Fin (Fintype.card U)).addNat (Fintype.card V - Fintype.card U)) =
      ⟨1, Fintype.one_lt_card⟩ := by ext; simp [hcardU]; omega
  rw [hidx] at hinter
  have hU : (G.isHermitian_adjMatrix_real.submatrix emb).eigenvalues₀ ⟨0, hposU⟩ =
      (G.induce U).adjSpectralRadius := by
    rw [(G.induce U).adjSpectralRadius_eq_adjEigenvalues_zero, adjEigenvalues_def]; congr 1
  rw [adjSecondEigenvalue_def, adjEigenvalues_def, ← hU]; exact hinter

private lemma card_filter_charpoly_roots_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ → Prop) [DecidablePred p] :
    (((G.adjMatrix ℝ).charpoly.roots).filter p).card =
      (Finset.univ.filter fun i ↦ p (G.adjEigenvalues i)).card := by
  rw [G.roots_charpoly_adjMatrix_real, Multiset.filter_map, Multiset.card_map, Finset.card_def,
    Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ Iff.rfl)

private lemma two_le_card_filter_of_first_two {n : ℕ} (hn : 1 < n) {P : Fin n → Prop}
    [DecidablePred P] (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, hn⟩) :
    2 ≤ (Finset.univ.filter P).card := by
  have hsub : ({⟨0, by omega⟩, ⟨1, hn⟩} : Finset (Fin n)) ⊆ Finset.univ.filter P := fun i hi ↦ by
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · simp [h0]
    · rw [Finset.mem_singleton.mp hi']; simp [h1]
  have hc : ({⟨0, by omega⟩, ⟨1, hn⟩} : Finset (Fin n)).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_singleton]
  exact hc ▸ Finset.card_le_card hsub

/-- If `(G.adjMatrix ℝ).charpoly` has at most one real root `≥ μ`, then
`adjSecondEigenvalue G < μ`. -/
lemma adjSecondEigenvalue_lt_of_card_filter_ge_le_one
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {μ : ℝ}
    (hcard : (((G.adjMatrix ℝ).charpoly.roots).filter (fun x ↦ μ ≤ x)).card ≤ 1) :
    adjSecondEigenvalue G < μ := by
  by_contra! hge; rw [adjSecondEigenvalue_def] at hge; rw [card_filter_charpoly_roots_eq] at hcard
  have := two_le_card_filter_of_first_two Fintype.one_lt_card (P := fun i ↦ μ ≤ G.adjEigenvalues i)
    (hge.trans (G.adjEigenvalues_antitone (Fin.zero_le _))) hge
  omega

/-- Exact identification of `adjSecondEigenvalue G` from the top two roots of `charpoly`. -/
lemma adjSecondEigenvalue_eq_of_roots_cons
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r₁ r₂ : ℝ} {S : Multiset ℝ}
    (hr : r₂ ≤ r₁) (hS : ∀ x ∈ S, x ≤ r₂)
    (hroots : (G.adjMatrix ℝ).charpoly.roots = r₁ ::ₘ r₂ ::ₘ S) :
    adjSecondEigenvalue G = r₂ := by
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    rw [adjSecondEigenvalue_def] at hlt
    have hcard : (((G.adjMatrix ℝ).charpoly.roots).filter (fun x ↦ r₂ < x)).card ≤ 1 := by
      rw [hroots, Multiset.filter_cons, Multiset.filter_cons,
        Multiset.filter_eq_nil.mpr fun x hx ↦ not_lt.mpr (hS x hx)]
      simp only [lt_irrefl, ↓reduceIte, zero_add]; split_ifs <;> simp
    rw [card_filter_charpoly_roots_eq] at hcard
    have := two_le_card_filter_of_first_two Fintype.one_lt_card
      (P := fun i ↦ r₂ < G.adjEigenvalues i)
      (hlt.trans_le (G.adjEigenvalues_antitone (Fin.zero_le _))) hlt
    omega
  · by_contra! hlt
    have htwo : 2 ≤ (((G.adjMatrix ℝ).charpoly.roots).filter (fun x ↦ r₂ ≤ x)).card := by
      rw [hroots, Multiset.filter_cons_of_pos _ hr, Multiset.filter_cons_of_pos _ le_rfl]; simp
    rw [card_filter_charpoly_roots_eq] at htwo
    have hsub : Finset.univ.filter (fun i ↦ r₂ ≤ G.adjEigenvalues i) ⊆ {⟨0, Fintype.card_pos⟩} := by
      intro i hi; by_cases hi0 : i = ⟨0, Fintype.card_pos⟩
      · simp [hi0]
      · have h1 : (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)) ≤ i :=
          Nat.one_le_iff_ne_zero.mpr fun h ↦ hi0 (Fin.ext h)
        have hle := G.adjEigenvalues_antitone h1
        rw [← adjSecondEigenvalue_def] at hle
        linarith [(Finset.mem_filter.mp hi).2]
    have hone : (Finset.univ.filter (fun i ↦ r₂ ≤ G.adjEigenvalues i)).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    omega

/-- Exact second largest adjacency eigenvalue of `treeT3 a b`:
`adjSecondEigenvalue (treeT3 a b) = treeT3AdjPosRoot2 a b`. -/
theorem adjSecondEigenvalue_treeT3 (a b : ℕ) :
    adjSecondEigenvalue (treeT3 a b) = treeT3AdjPosRoot2 a b := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a; have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hr2_pos : 0 < treeT3AdjPosRoot2 a b := by
    rw [treeT3AdjPosRoot2_def]
    have := (Real.sqrt_lt' (by linarith : (0 : ℝ) < a + b + 3)).mpr
      (by nlinarith : (a + b + 3 : ℝ) ^ 2 - 4 * (a + 1) * (b + 1) < (a + b + 3) ^ 2)
    exact Real.sqrt_pos.mpr (by linarith)
  have hr2_le_r1 : treeT3AdjPosRoot2 a b ≤ treeT3AdjPosRoot1 a b := by
    rw [treeT3AdjPosRoot1_def, treeT3AdjPosRoot2_def]
    exact Real.sqrt_le_sqrt
      (by linarith [Real.sqrt_nonneg ((a + b + 3 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) * (b + 1 : ℝ))])
  refine adjSecondEigenvalue_eq_of_roots_cons
    (S := (-treeT3AdjPosRoot1 a b) ::ₘ (-treeT3AdjPosRoot2 a b) ::ₘ Multiset.replicate (a + b) 0)
    hr2_le_r1 (fun x hx ↦ ?_) ?_
  · simp only [Multiset.mem_cons, Multiset.mem_replicate] at hx
    rcases hx with rfl | rfl | ⟨-, rfl⟩ <;> linarith
  · rw [charpoly_adjMatrix_treeT3]
    have hp (r : ℝ) : (X + C r : ℝ[X]) = X - C (-r) := by rw [map_neg, sub_neg_eq_add]
    rw [hp, hp]
    have hn : ∀ r : ℝ, (X - C r : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero
    have hx : (X ^ (a + b) : ℝ[X]) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx (hn _))
          (hn _)) (hn _)) (hn _)),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hx (hn _)) (hn _)) (hn _)),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hx (hn _)) (hn _)),
      Polynomial.roots_mul (mul_ne_zero hx (hn _)), Polynomial.roots_pow, Polynomial.roots_X,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
    simp only [← Multiset.singleton_add]; abel

/-- The second largest adjacency eigenvalue of `pathGraph 5` equals `1`. -/
theorem adjSecondEigenvalue_pathGraph_five : adjSecondEigenvalue (pathGraph 5) = 1 := by
  rw [adjSecondEigenvalue_def]
  have hi : (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card (Fin 5))) =
      Fin.cast (Fintype.card_fin 5).symm ⟨1, by decide⟩ := rfl
  rw [hi, adjEigenvalues_pathGraph_eq_pathAdjEigenvalue, pathAdjEigenvalue_apply]
  have hval : ((⟨1, by decide⟩ : Fin 5).val : ℝ) = 1 := by norm_num
  rw [hval, show (1 + 1) * Real.pi / ((5 : ℕ) + 1 : ℝ) = Real.pi / 3 by push_cast; ring,
    Real.cos_pi_div_three]; norm_num

/-- For any finite tree `T` with `4 ≤ T.diam`, `1 ≤ adjSecondEigenvalue T`. -/
theorem one_le_adjSecondEigenvalue_of_four_le_diam {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hd : 4 ≤ T.diam) :
    1 ≤ adjSecondEigenvalue T := by
  obtain ⟨u, v, huv⟩ := T.exists_dist_eq_diam
  obtain ⟨emb⟩ := hT.exists_embedding_pathGraph_of_le_dist (k := 4) (by omega : 4 ≤ T.dist u v)
  rw [← adjSecondEigenvalue_pathGraph_five]; exact adjSecondEigenvalue_le_of_embedding emb

/-- **Yuan's minimum $\lambda_2(T)$ theorem**: for any finite tree `T` on `4 ≤ Fintype.card V`
vertices that is isomorphic neither to `canonicalStarGraph (Fintype.card V - 1)` nor to
`treeT3 0 (Fintype.card V - 4)`, `1 ≤ adjSecondEigenvalue T`. -/
theorem one_le_adjSecondEigenvalue {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hV : 4 ≤ Fintype.card V)
    (hstar : ¬ Nonempty (T ≃g canonicalStarGraph (Fintype.card V - 1)))
    (ht3 : ¬ Nonempty (T ≃g treeT3 0 (Fintype.card V - 4))) :
    1 ≤ adjSecondEigenvalue T := by
  have hd3 : 3 ≤ T.diam := (compl_connected_iff_three_le_diam hT (by omega)).mp
    ((compl_connected_iff_not_iso_starGraph hT (by omega)).mpr hstar)
  rcases (show T.diam = 3 ∨ 4 ≤ T.diam by omega) with hd_eq | hd_ge
  · obtain ⟨a, b, hab_le, hab_card, ⟨φ⟩⟩ := (diam_eq_three_iff_exists_iso_treeT3 hT).mp hd_eq
    have ha_pos : 1 ≤ a := by
      rcases eq_or_ne a 0 with rfl | _
      · exact (ht3 ⟨(show b = Fintype.card V - 4 by omega) ▸ φ⟩).elim
      · omega
    rw [adjSecondEigenvalue_iso φ]; change 1 ≤ adjSecondEigenvalue (treeT3 a b)
    rw [adjSecondEigenvalue_treeT3, treeT3AdjPosRoot2_def]
    have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha_pos
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (ha_pos.trans hab_le)
    have hsq : Real.sqrt ((a + b + 3 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) * (b + 1 : ℝ)) ≤ a + b + 1 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    exact Real.le_sqrt_of_sq_le (by linarith)
  · exact one_le_adjSecondEigenvalue_of_four_le_diam hT hd_ge

end YuanMinSecondEigenvalue

/-! ### 2. Tree and Branch Spectral Radius Bounds and Star Equality Characterization -/

section TreeAndBranchSpectralBounds

/-- Every tree is bipartite (via distance parity from a root). -/
lemma isBipartite_of_isTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) :
    T.IsBipartite := by
  obtain ⟨r⟩ := hT.connected.nonempty
  refine ⟨Coloring.mk (fun v ↦ ⟨T.dist r v % 2, Nat.mod_lt _ (by decide)⟩) fun {u v} huv heq ↦ ?_⟩
  have hmod : T.dist r u % 2 = T.dist r v % 2 := Fin.ext_iff.mp heq
  have hbr : T.IsBridge s(u, v) := hT.isBridge_of_adj huv
  by_cases hru : r ∈ T.bridgeReachSet u v
  · have hd := hbr.dist_eq_add_one_add_of_adj huv hru (T.self_mem_bridgeReachSet v u)
    rw [dist_self, add_zero] at hd; omega
  · have hrv := (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr r).mpr hru
    have hbr' : T.IsBridge s(v, u) := by rwa [Sym2.eq_swap]
    have hd := hbr'.dist_eq_add_one_add_of_adj huv.symm hrv (T.self_mem_bridgeReachSet u v)
    rw [dist_self, add_zero] at hd; omega

private lemma adjSpectralRadius_canonicalStarGraph (k : ℕ) :
    (canonicalStarGraph k).adjSpectralRadius = Real.sqrt k := by
  rcases eq_or_ne k 0 with rfl | hk
  · have : Subsingleton (Option (Fin 0)) := ⟨fun a b ↦ by cases a with
      | none => cases b with | none => rfl | some j => exact j.elim0
      | some i => exact i.elim0⟩
    have hbot : canonicalStarGraph 0 = ⊥ := by ext u v; simp [Subsingleton.elim u v]
    simp [hbot]
  · have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hconn : (canonicalStarGraph k).Connected := by
      rw [connected_iff_exists_forall_reachable]
      exact ⟨none, fun x ↦ by cases x with
        | none => exact .rfl
        | some _ => exact Adj.reachable (by simp [canonicalStarGraph_def, starGraph_adj])⟩
    let v : Option (Fin k) → ℝ := fun o ↦ match o with | none => Real.sqrt k | some _ => 1
    have hv_nn : ∀ o, 0 ≤ v o := fun o ↦ by cases o <;> positivity
    have hv_ne : v ≠ 0 := fun h0 ↦ by have := congrFun h0 none; simp [v, hk] at this
    have heig : (canonicalStarGraph k).adjMatrix ℝ *ᵥ v = Real.sqrt k • v := by
      ext o; rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      cases o with
      | none =>
        have hnb : (canonicalStarGraph k).neighborFinset none =
            Finset.univ.map ⟨Option.some, Option.some_injective _⟩ := by
          ext x; cases x <;> simp [canonicalStarGraph_def, starGraph_adj]
        rw [hnb, Finset.sum_map]; simp [v, Real.mul_self_sqrt hk_pos.le]
      | some i =>
        have hnb : (canonicalStarGraph k).neighborFinset (some i) = {none} := by
          ext x; cases x <;> simp [canonicalStarGraph_def, starGraph_adj]
        rw [hnb, Finset.sum_singleton]; simp [v]
    exact (hconn.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul hv_nn hv_ne heig).symm

private lemma adjSpectralRadius_eq_zero_of_subsingleton {W : Type*} [Fintype W] [Subsingleton W]
    (B : SimpleGraph W) [DecidableRel B.Adj] : B.adjSpectralRadius = 0 := by
  rw [adjSpectralRadius_def]
  have hm0 : B.adjMatrix ℝ = 0 := by ext u v; simp [adjMatrix_apply, Subsingleton.elim u v]
  rw [hm0, Matrix.realSpectralRadius_zero]

private lemma isTree_adjSpectralRadius_le_sqrt_card_sub_one {W : Type*} [Fintype W]
    {B : SimpleGraph W} [DecidableRel B.Adj] (hB : B.IsTree) :
    B.adjSpectralRadius ≤ Real.sqrt ((Fintype.card W : ℝ) - 1) := by
  classical
  have : Nonempty W := hB.connected.nonempty
  have hm : 1 ≤ Fintype.card W := Fintype.card_pos
  rcases eq_or_lt_of_le hm with hm1 | hm2
  · have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hm1.symm.le
    rw [adjSpectralRadius_eq_zero_of_subsingleton, ← hm1]; norm_num
  · have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hm2
    let i0 : Fin (Fintype.card W) := ⟨0, Fintype.card_pos⟩
    have hne : i0 ≠ Fin.rev i0 := fun h ↦ by
      have hv := Fin.ext_iff.mp h; simp only [i0, Fin.val_rev] at hv; omega
    have he0 : B.adjEigenvalues i0 = B.adjSpectralRadius :=
      B.adjSpectralRadius_eq_adjEigenvalues_zero.symm
    have hel : B.adjEigenvalues (Fin.rev i0) = -B.adjSpectralRadius := by
      rw [(isBipartite_of_isTree hB).adjEigenvalues_rev i0, he0]
    have hle_sum : 2 * B.adjSpectralRadius ^ 2 ≤ ∑ i, B.adjEigenvalues i ^ 2 := by
      calc 2 * B.adjSpectralRadius ^ 2
          = ∑ i ∈ ({i0, Fin.rev i0} : Finset _), B.adjEigenvalues i ^ 2 := by
            rw [Finset.sum_pair hne, he0, hel]; ring
        _ ≤ ∑ i, B.adjEigenvalues i ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hedges : B.edgeFinset.card = Fintype.card W - 1 := by have := hB.card_edgeFinset; omega
    rw [B.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset, hedges, Nat.cast_sub hm,
      Nat.cast_one] at hle_sum
    exact Real.le_sqrt_of_sq_le (by linarith)

private lemma isTree_adjSpectralRadius_eq_sqrt_card_sub_one_iff {W : Type*} [Fintype W]
    {B : SimpleGraph W} [DecidableRel B.Adj] (hB : B.IsTree) :
    B.adjSpectralRadius = Real.sqrt ((Fintype.card W : ℝ) - 1) ↔
      Fintype.card W = 1 ∨ Nonempty (B ≃g canonicalStarGraph (Fintype.card W - 1)) := by
  classical
  have : Nonempty W := hB.connected.nonempty
  have hm : 1 ≤ Fintype.card W := Fintype.card_pos
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le hm with hm1 | hm2
    · exact Or.inl hm1.symm
    · right; by_contra hnot
      have hd3 : 3 ≤ B.diam := (compl_connected_iff_three_le_diam hB (by omega)).mp
        ((compl_connected_iff_not_iso_starGraph hB (by omega)).mpr hnot)
      obtain ⟨u, v, huv⟩ := B.exists_dist_eq_diam
      obtain ⟨emb⟩ := hB.exists_embedding_pathGraph_of_le_dist (k := 3) (by omega : 3 ≤ B.dist u v)
      have hm4 : 4 ≤ Fintype.card W := by simpa using Fintype.card_le_of_embedding emb.toEmbedding
      have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hm2
      let i0 : Fin (Fintype.card W) := ⟨0, Fintype.card_pos⟩
      let i1 : Fin (Fintype.card W) := ⟨1, Fintype.one_lt_card⟩
      have hne0l : i0 ≠ Fin.rev i0 := fun h ↦ by
        have hv := Fin.ext_iff.mp h; simp only [i0, Fin.val_rev] at hv; omega
      have hi1_not : i1 ∉ ({i0, Fin.rev i0} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1, Fin.val_rev]; omega
      have he0 : B.adjEigenvalues i0 = B.adjSpectralRadius :=
        B.adjSpectralRadius_eq_adjEigenvalues_zero.symm
      have hel : B.adjEigenvalues (Fin.rev i0) = -B.adjSpectralRadius := by
        rw [(isBipartite_of_isTree hB).adjEigenvalues_rev i0, he0]
      have hsq : B.adjSpectralRadius ^ 2 = (Fintype.card W : ℝ) - 1 := by
        rw [heq, Real.sq_sqrt (by
          have : (1 : ℝ) ≤ Fintype.card W := by exact_mod_cast hm
          linarith)]
      have hedges : B.edgeFinset.card = Fintype.card W - 1 := by have := hB.card_edgeFinset; omega
      have htot : ∑ i, B.adjEigenvalues i ^ 2 = 2 * ((Fintype.card W : ℝ) - 1) := by
        rw [B.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset, hedges, Nat.cast_sub hm,
          Nat.cast_one]
      have hpair : ∑ i ∈ ({i0, Fin.rev i0} : Finset _), B.adjEigenvalues i ^ 2 =
          2 * ((Fintype.card W : ℝ) - 1) := by
        rw [Finset.sum_pair hne0l, he0, hel, neg_sq, ← two_mul, hsq]
      have hsdiff : ∑ i ∈ Finset.univ \ ({i0, Fin.rev i0} : Finset _),
          B.adjEigenvalues i ^ 2 = 0 := by
        have := Finset.sum_sdiff (s₁ := ({i0, Fin.rev i0} : Finset _))
          (s₂ := Finset.univ) (Finset.subset_univ _) (f := fun i ↦ B.adjEigenvalues i ^ 2)
        linarith
      have hsec0 : adjSecondEigenvalue B = 0 := by
        rw [adjSecondEigenvalue_def]
        exact sq_eq_zero_iff.mp <|
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsdiff i1
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i1, hi1_not⟩)
      have hp4 : 0 < adjSecondEigenvalue (pathGraph 4) := by
        rw [adjSecondEigenvalue_iso (endStarTreeZeroZeroIsoPathGraph 3).symm]
        change 0 < adjSecondEigenvalue (treeT3 0 0)
        rw [adjSecondEigenvalue_treeT3, treeT3AdjPosRoot2_def]
        refine Real.sqrt_pos.mpr ?_; norm_num
        linarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)).mpr (by norm_num : (5 : ℝ) < 3 ^ 2)]
      linarith [adjSecondEigenvalue_le_of_embedding emb]
  · rcases h with hm1 | hφ
    · have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hm1.le
      rw [adjSpectralRadius_eq_zero_of_subsingleton, hm1]; norm_num
    · obtain ⟨φ⟩ := hφ
      rw [φ.adjSpectralRadius_eq, adjSpectralRadius_canonicalStarGraph, Nat.cast_sub hm,
        Nat.cast_one]

private lemma exists_branch_eigenvector_of_induce_compl {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (c : V)
    {v : ({c}ᶜ : Set V) → ℝ} (hv : v ≠ 0) {r : ℝ}
    (heig : (T.induce ({c}ᶜ : Set V)).adjMatrix ℝ *ᵥ v = r • v) :
    ∃ y : V, T.Adj c y ∧
      ∀ [Fintype (T.bridgeReachSet y c)] [DecidableRel (T.induce (T.bridgeReachSet y c)).Adj],
        ∃ vy : T.bridgeReachSet y c → ℝ, vy ≠ 0 ∧
          (T.induce (T.bridgeReachSet y c)).adjMatrix ℝ *ᵥ vy = r • vy := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hv
  have hx₀_mem : x₀.1 ∈ (⋃ y ∈ T.neighborSet c, T.bridgeReachSet y c) := by
    rw [hT.biUnion_bridgeReachSet_neighborSet c]; exact x₀.2
  simp only [Set.mem_iUnion, mem_neighborSet] at hx₀_mem
  obtain ⟨y, hcy, hx₀_br⟩ := hx₀_mem
  refine ⟨y, hcy, fun {_} {_} ↦ ?_⟩
  have hsub : T.bridgeReachSet y c ⊆ ({c}ᶜ : Set V) := fun z hz hzc ↦
    (hT.isBridge_of_adj hcy).notMem_bridgeReachSet_swap (hzc ▸ hz)
  refine ⟨fun z ↦ v ⟨z.1, hsub z.2⟩, Function.ne_iff.mpr ⟨⟨x₀.1, hx₀_br⟩, hx₀⟩, ?_⟩
  ext z; have hz_eq := congrFun heig ⟨z.1, hsub z.2⟩
  rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hz_eq ⊢; rw [← hz_eq]
  let emb : T.bridgeReachSet y c ↪ ({c}ᶜ : Set V) :=
    ⟨fun w ↦ ⟨w.1, hsub w.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hnb : (T.induce ({c}ᶜ : Set V)).neighborFinset ⟨z.1, hsub z.2⟩ =
      ((T.induce (T.bridgeReachSet y c)).neighborFinset z).map emb := by
    ext ⟨w, hwc⟩; simp only [mem_neighborFinset, Finset.mem_map, emb]
    refine ⟨fun hzw ↦ ?_, fun ⟨⟨_, _⟩, hzw', heq⟩ ↦ by cases Subtype.mk.inj heq; exact hzw'⟩
    change T.Adj z.1 w at hzw
    refine ⟨⟨w, (mem_bridgeReachSet.mp z.2).trans (Adj.reachable (deleteEdges_adj.mpr ⟨hzw, ?_⟩))⟩,
      hzw, rfl⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> [exact hwc h2; exact hsub z.2 h1]
  rw [hnb, Finset.sum_map]; rfl

/-- Strict upper bound on `adjSpectralRadius (T - c)` from strict bounds on all branches at `c`. -/
lemma adjSpectralRadius_induce_compl_lt_of_branches {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (c : V) {μ : ℝ} (hμ : 0 < μ)
    (hbr : ∀ y : V, T.Adj c y →
      ∀ [Fintype (T.bridgeReachSet y c)] [DecidableRel (T.induce (T.bridgeReachSet y c)).Adj],
        (T.induce (T.bridgeReachSet y c)).adjSpectralRadius < μ) :
    (T.induce ({c}ᶜ : Set V)).adjSpectralRadius < μ := by
  classical
  rcases isEmpty_or_nonempty ({c}ᶜ : Set V) with _ | _
  · rw [adjSpectralRadius_isEmpty]; exact hμ
  · obtain ⟨v, -, hv1, heig⟩ :=
      (T.induce ({c}ᶜ : Set V)).exists_unit_nonneg_eigenvector_adjSpectralRadius
    obtain ⟨y, hcy, hvy_ex⟩ :=
      exists_branch_eigenvector_of_induce_compl hT c (fun h0 ↦ by simp [h0] at hv1) heig
    obtain ⟨vy, hvy_ne, hvy_eig⟩ := hvy_ex
    have habs := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hvy_ne hvy_eig
    rw [abs_of_nonneg (T.induce ({c}ᶜ : Set V)).adjSpectralRadius_nonneg,
      ← adjSpectralRadius_def] at habs
    exact habs.trans_lt (hbr y hcy)

private lemma adjSpectralRadius_induce_compl_le_of_branches {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (c : V) {μ : ℝ} (hμ : 0 ≤ μ)
    (hbr : ∀ y : V, T.Adj c y →
      ∀ [Fintype (T.bridgeReachSet y c)] [DecidableRel (T.induce (T.bridgeReachSet y c)).Adj],
        (T.induce (T.bridgeReachSet y c)).adjSpectralRadius ≤ μ) :
    (T.induce ({c}ᶜ : Set V)).adjSpectralRadius ≤ μ :=
  le_of_forall_pos_lt_add fun _ hε ↦ adjSpectralRadius_induce_compl_lt_of_branches hT c
    (by linarith) fun y hcy _ _ ↦ (hbr y hcy).trans_lt (by linarith)

/-- Spectral radius bound `≤ √k` on a tree branch of cardinality `≤ k + 1`. -/
lemma branch_adjSpectralRadius_le_of_ncard_le {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) {c y : V} {k : ℕ}
    (hnc : (T.bridgeReachSet y c).ncard ≤ k + 1)
    [Fintype (T.bridgeReachSet y c)] [DecidableRel (T.induce (T.bridgeReachSet y c)).Adj] :
    (T.induce (T.bridgeReachSet y c)).adjSpectralRadius ≤ Real.sqrt k := by
  refine (isTree_adjSpectralRadius_le_sqrt_card_sub_one
    (hT.isTree_induce_bridgeReachSet y c)).trans ?_
  have hcard_eq : Fintype.card (T.bridgeReachSet y c) = (T.bridgeReachSet y c).ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  rw [hcard_eq]; refine Real.sqrt_le_sqrt ?_
  have : ((T.bridgeReachSet y c).ncard : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hnc
  linarith

end TreeAndBranchSpectralBounds

/-! ### 3. Hofmeister's Cubic Polynomial and Its Unique Positive Root -/

section HofmeisterCubic

/-- **Hofmeister's cubic polynomial** $x^3 + x^2 - (s + 1)x - s$ governing $\lambda_2$ of the
even-order extremal family $T_{2s + 4, 5}^{s - 1, s - 1}$. -/
@[nolint defsWithUnderscore]
noncomputable def hofmeisterCubic (s : ℕ) : ℝ[X] :=
  X ^ 3 + X ^ 2 - C ((s : ℝ) + 1) * X - C (s : ℝ)

/-- Definitional unfolding of `hofmeisterCubic`. -/
theorem hofmeisterCubic_def (s : ℕ) :
    hofmeisterCubic s = X ^ 3 + X ^ 2 - C ((s : ℝ) + 1) * X - C (s : ℝ) := by
  rfl

/-- Pointwise evaluation of `hofmeisterCubic s`. -/
@[simp, grind =]
theorem eval_hofmeisterCubic (s : ℕ) (x : ℝ) :
    (hofmeisterCubic s).eval x = x ^ 3 + x ^ 2 - ((s : ℝ) + 1) * x - (s : ℝ) := by
  simp [hofmeisterCubic_def]

private lemma hofmeisterCubic_div_strictMonoOn {s : ℕ} (hs : 1 ≤ s) :
    StrictMonoOn (fun x : ℝ ↦ (hofmeisterCubic s).eval x / x) (Set.Ioi 0) := by
  intro x hx y hy hxy; dsimp only
  have hx0 : 0 < x := hx; have hy0 : 0 < y := hy; have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hxeq : (hofmeisterCubic s).eval x / x = x ^ 2 + x - ((s : ℝ) + 1) - (s : ℝ) / x := by
    rw [eval_hofmeisterCubic]; field_simp
  have hyeq : (hofmeisterCubic s).eval y / y = y ^ 2 + y - ((s : ℝ) + 1) - (s : ℝ) / y := by
    rw [eval_hofmeisterCubic]; field_simp
  rw [hxeq, hyeq]; linarith [sq_lt_sq' (by linarith) hxy, div_lt_div_of_pos_left hs_pos hx0 hxy]

/-- Existence of a real root `> 1` of `hofmeisterCubic s` for `1 ≤ s`. -/
theorem hofmeisterCubic_exists_pos_root {s : ℕ} (hs : 1 ≤ s) :
    ∃ r : ℝ, 1 < r ∧ Polynomial.IsRoot (hofmeisterCubic s) r := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hf1 : (hofmeisterCubic s).eval 1 < 0 := by rw [eval_hofmeisterCubic]; linarith
  have hf2 : 0 < (hofmeisterCubic s).eval ((s : ℝ) + 1) := by rw [eval_hofmeisterCubic]; nlinarith
  obtain ⟨r, ⟨hr1, _⟩, hr0⟩ := intermediate_value_Icc (by linarith : (1 : ℝ) ≤ (s : ℝ) + 1)
    (hofmeisterCubic s).continuous.continuousOn ⟨hf1.le, hf2.le⟩
  exact ⟨r, hr1.lt_of_ne fun heq ↦ by subst heq; linarith, hr0⟩

/-- The unique positive real root of `hofmeisterCubic s` for `1 ≤ s` (and `0` for `s = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def hofmeisterRoot (s : ℕ) : ℝ :=
  if hs : 1 ≤ s then Classical.choose (hofmeisterCubic_exists_pos_root hs) else 0

/-- Definitional unfolding of `hofmeisterRoot`. -/
theorem hofmeisterRoot_def (s : ℕ) :
    hofmeisterRoot s =
      if hs : 1 ≤ s then Classical.choose (hofmeisterCubic_exists_pos_root hs) else 0 := by
  rfl

/-- For `1 ≤ s`, `1 < hofmeisterRoot s`. -/
theorem one_lt_hofmeisterRoot {s : ℕ} (hs : 1 ≤ s) : 1 < hofmeisterRoot s := by
  rw [hofmeisterRoot_def]; split_ifs
  exact (Classical.choose_spec (hofmeisterCubic_exists_pos_root hs)).1

/-- For `1 ≤ s`, `0 < hofmeisterRoot s`. -/
theorem hofmeisterRoot_pos {s : ℕ} (hs : 1 ≤ s) : 0 < hofmeisterRoot s :=
  zero_lt_one.trans (one_lt_hofmeisterRoot hs)

/-- For `1 ≤ s`, `hofmeisterRoot s` is a root of `hofmeisterCubic s`. -/
theorem isRoot_hofmeisterCubic_hofmeisterRoot {s : ℕ} (hs : 1 ≤ s) :
    Polynomial.IsRoot (hofmeisterCubic s) (hofmeisterRoot s) := by
  rw [hofmeisterRoot_def]; split_ifs
  exact (Classical.choose_spec (hofmeisterCubic_exists_pos_root hs)).2

/-- Uniqueness of `hofmeisterRoot s`: any positive real root of `hofmeisterCubic s` (`1 ≤ s`)
equals `hofmeisterRoot s`. -/
theorem eq_hofmeisterRoot_of_pos_of_isRoot {s : ℕ} (hs : 1 ≤ s) {x : ℝ} (hx : 0 < x)
    (hroot : Polynomial.IsRoot (hofmeisterCubic s) x) :
    x = hofmeisterRoot s := by
  have heq : (hofmeisterCubic s).eval x / x =
      (hofmeisterCubic s).eval (hofmeisterRoot s) / hofmeisterRoot s := by
    rw [hroot.eq_zero, (isRoot_hofmeisterCubic_hofmeisterRoot hs).eq_zero, zero_div, zero_div]
  exact (hofmeisterCubic_div_strictMonoOn hs).injOn hx (hofmeisterRoot_pos hs) heq

private lemma lt_hofmeisterRoot_of_eval_neg {s : ℕ} (hs : 1 ≤ s) {u : ℝ} (hu : 0 < u)
    (heval : (hofmeisterCubic s).eval u < 0) : u < hofmeisterRoot s := by
  by_contra! hge
  rcases eq_or_lt_of_le hge with rfl | hlt
  · exact absurd (isRoot_hofmeisterCubic_hofmeisterRoot hs).eq_zero heval.ne
  · have hmono := hofmeisterCubic_div_strictMonoOn hs (hofmeisterRoot_pos hs) hu hlt
    dsimp only at hmono
    rw [(isRoot_hofmeisterCubic_hofmeisterRoot hs).eq_zero, zero_div] at hmono
    linarith [div_neg_of_neg_of_pos heval hu]

/-- For every `1 ≤ s`, `√(((2s + 4) - 3) / 2) = √(s + 1/2) < hofmeisterRoot s`. -/
theorem sqrt_lt_hofmeisterRoot {s : ℕ} (hs : 1 ≤ s) :
    Real.sqrt (((2 * (s : ℝ) + 4) - 3) / 2) < hofmeisterRoot s := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  set u := Real.sqrt (((2 * (s : ℝ) + 4) - 3) / 2)
  have hu_sq : u ^ 2 = (s : ℝ) + 1 / 2 := by rw [Real.sq_sqrt (by linarith)]; ring
  have hu_gt_one : 1 < u := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  refine lt_hofmeisterRoot_of_eval_neg hs (zero_lt_one.trans hu_gt_one) ?_
  have heval : (hofmeisterCubic s).eval u = (1 - u) / 2 := by
    rw [eval_hofmeisterCubic, show u ^ 3 = u * u ^ 2 by ring, hu_sq]; ring
  linarith

/-- A monic real polynomial of degree `n` with `n` strictly increasing roots splits completely. -/
lemma monic_eq_prod_of_strictMono_roots {n : ℕ} {p : ℝ[X]} (hm : p.Monic)
    (hd : p.natDegree = n) {r : Fin n → ℝ} (hr_mono : StrictMono r) (hr : ∀ i, p.IsRoot (r i)) :
    p = ∏ i : Fin n, (X - C (r i)) := by
  induction n generalizing p with
  | zero =>
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
    have hc0 : p.coeff 0 = 1 := by rw [← hd]; exact hm.leadingCoeff
    simp [hc0]
  | succ n ih =>
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (hr 0)
    have hqm : q.Monic := by
      rw [Polynomial.Monic.def]
      have hlc := hm.leadingCoeff
      rw [hq, Polynomial.leadingCoeff_mul, (Polynomial.monic_X_sub_C _).leadingCoeff,
        one_mul] at hlc
      exact hlc
    have hqd : q.natDegree = n := by
      have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero (r 0)) hqm.ne_zero
      rw [← hq, hd, Polynomial.natDegree_X_sub_C] at this; omega
    have hqr : ∀ i : Fin n, q.IsRoot (r i.succ) := fun i ↦ by
      have h0 : p.eval (r i.succ) = 0 := hr i.succ
      rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
      exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (hr_mono (Fin.succ_pos i)).ne')
    rw [hq, ih hqm hqd (hr_mono.comp Fin.strictMono_succ) hqr, Fin.prod_univ_succ]; rfl

/-- Complete real linear factorization of `hofmeisterCubic s` for `1 ≤ s`. -/
lemma exists_factorization_hofmeisterCubic {s : ℕ} (hs : 1 ≤ s) :
    ∃ r₁ r₂ : ℝ, r₁ < -hofmeisterRoot s ∧ -1 < r₂ ∧ r₂ < 0 ∧
      hofmeisterCubic s = (X - C r₁) * (X - C r₂) * (X - C (hofmeisterRoot s)) := by
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  let r₃ := hofmeisterRoot s
  have hr₃_gt_one : 1 < r₃ := one_lt_hofmeisterRoot hs
  have hr₃_lt : r₃ < (s : ℝ) + 2 := by
    by_contra! hge
    have hpos_s2 : 0 < (s : ℝ) + 2 := by linarith
    have heval_s2 : 0 < (hofmeisterCubic s).eval ((s : ℝ) + 2) := by
      rw [eval_hofmeisterCubic]; nlinarith
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq, (isRoot_hofmeisterCubic_hofmeisterRoot hs).eq_zero] at heval_s2; linarith
    · have hmono := hofmeisterCubic_div_strictMonoOn hs hpos_s2 (hofmeisterRoot_pos hs) hlt
      dsimp only at hmono
      rw [(isRoot_hofmeisterCubic_hofmeisterRoot hs).eq_zero, zero_div] at hmono
      linarith [div_pos heval_s2 hpos_s2]
  have hr₃_sq_gt : (s : ℝ) < r₃ ^ 2 := by
    have hsq := sq_lt_sq'
      (by linarith [Real.sqrt_nonneg (((2 * (s : ℝ) + 4) - 3) / 2)]) (sqrt_lt_hofmeisterRoot hs)
    rw [Real.sq_sqrt (by linarith)] at hsq; linarith
  have heval_neg_s2 : (hofmeisterCubic s).eval (-((s : ℝ) + 2)) < 0 := by
    rw [eval_hofmeisterCubic]; nlinarith
  have heval_neg_r₃ : 0 < (hofmeisterCubic s).eval (-r₃) := by
    have h0 := (isRoot_hofmeisterCubic_hofmeisterRoot hs).eq_zero
    rw [eval_hofmeisterCubic] at h0 ⊢; linarith
  obtain ⟨r₁, ⟨_, hr₁_le⟩, hr₁_root⟩ := intermediate_value_Icc (by linarith : -((s : ℝ) + 2) ≤ -r₃)
    (hofmeisterCubic s).continuous.continuousOn ⟨heval_neg_s2.le, heval_neg_r₃.le⟩
  have hr₁_lt : r₁ < -r₃ := hr₁_le.lt_of_ne fun heq ↦ by subst heq; linarith
  have heval_neg1 : 0 < (hofmeisterCubic s).eval (-1) := by rw [eval_hofmeisterCubic]; linarith
  have heval_zero : (hofmeisterCubic s).eval 0 < 0 := by rw [eval_hofmeisterCubic]; linarith
  obtain ⟨r₂, ⟨hr₂_ge, hr₂_le⟩, hr₂_root⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 0)
    (hofmeisterCubic s).continuous.continuousOn ⟨heval_zero.le, heval_neg1.le⟩
  have hr₂_gt : -1 < r₂ := hr₂_ge.lt_of_ne fun heq ↦ by subst heq; linarith
  have hr₂_lt : r₂ < 0 := hr₂_le.lt_of_ne fun heq ↦ by subst heq; linarith
  have hprod := monic_eq_prod_of_strictMono_roots (p := hofmeisterCubic s)
    (by rw [hofmeisterCubic_def]; monicity!) (by rw [hofmeisterCubic_def]; compute_degree!)
    (r := ![r₁, r₂, r₃])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith)
    (fun i ↦ by
      fin_cases i
      · exact hr₁_root
      · exact hr₂_root
      · exact isRoot_hofmeisterCubic_hofmeisterRoot hs)
  refine ⟨r₁, r₂, hr₁_lt, hr₂_gt, hr₂_lt, ?_⟩
  simpa [Fin.prod_univ_three, mul_assoc] using hprod

end HofmeisterCubic

/-! ### 4. Odd-Order Trees ($n = 2s + 3$): Bound and Equality Characterization -/

section OddOrderTrees

private noncomputable def isTreeIsoOfInjectiveHom {V W : Type*} [Fintype V] [Fintype W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} (h₁ : T₁.IsTree) (h₂ : T₂.IsTree)
    (hcard : Fintype.card V = Fintype.card W) (f : T₁ →g T₂) (hf : Function.Injective f) :
    T₁ ≃g T₂ := by
  classical
  let e : V ≃ W :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩)
  let H : SimpleGraph W := T₁.map e
  have hH_le : H ≤ T₂ := fun x y hxy ↦ by
    obtain ⟨_, u, v, huv, rfl, rfl⟩ := (map_adj' e T₁ x y).mp hxy; exact f.map_adj huv
  have hiso₁ : T₁ ≃g H :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦
        ⟨fun h ↦ by
          obtain ⟨_, a, b, hab, ha, hb⟩ := (map_adj' e T₁ (e u) (e v)).mp h
          rwa [← e.injective ha, ← e.injective hb],
         fun h ↦ (map_adj' e T₁ (e u) (e v)).mpr ⟨e.injective.ne h.ne, u, v, h, rfl, rfl⟩⟩ }
  have hH_edges : H.edgeFinset.card = T₂.edgeFinset.card := by
    have hc1 := h₁.card_edgeFinset; have hc2 := h₂.card_edgeFinset
    have heq : T₁.edgeFinset.card = H.edgeFinset.card := by
      simpa only [← coe_edgeFinset, Finset.coe_sort_coe, Fintype.card_coe] using
        Fintype.card_congr (Iso.mapEdgeSet hiso₁)
    omega
  have hed_eq : H.edgeFinset = T₂.edgeFinset := Finset.eq_of_subset_of_card_le
    (fun ed hed ↦ mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hH_le (mem_edgeFinset.mp hed)))
    hH_edges.ge
  have hH_eq : H = T₂ := by
    ext x y; rw [← mem_edgeSet, ← mem_edgeSet, ← coe_edgeFinset, ← coe_edgeFinset, hed_eq]
  exact hH_eq ▸ hiso₁

private def canonicalStarLeafPermIso {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    canonicalStarGraph k ≃g canonicalStarGraph k where
  toEquiv := Equiv.optionCongr σ
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp [canonicalStarGraph_def, starGraph_adj]

private def canonicalStarOneSwapIso : canonicalStarGraph 1 ≃g canonicalStarGraph 1 where
  toEquiv :=
    { toFun := fun o ↦ match o with | none => some 0 | some _ => none
      invFun := fun o ↦ match o with | none => some 0 | some _ => none
      left_inv := fun o ↦ by cases o with | none => rfl | some i => fin_cases i; rfl
      right_inv := fun o ↦ by cases o with | none => rfl | some i => fin_cases i; rfl }
  map_rel_iff' {a b} := by
    cases a with
    | none => cases b with
      | none => simp [canonicalStarGraph_def]
      | some j => fin_cases j; simp [canonicalStarGraph_def, starGraph_adj]
    | some i => fin_cases i; cases b with
      | none => simp [canonicalStarGraph_def, starGraph_adj]
      | some j => fin_cases j; simp [canonicalStarGraph_def]

/-- Automorphism normalization on `canonicalStarGraph k` sending a chosen vertex to `none` or
`some 0`. -/
lemma normStarIso {W : Type*} {G : SimpleGraph W} {k : ℕ} (hk : 1 ≤ k)
    (ψ : G ≃g canonicalStarGraph k) (w : W) :
    (∃ ψ' : G ≃g canonicalStarGraph k, ψ' w = none) ∨
      (2 ≤ k ∧ ∃ ψ' : G ≃g canonicalStarGraph k, ψ' w = some ⟨0, by omega⟩) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · cases hψ : ψ w with
    | none => exact Or.inl ⟨ψ, hψ⟩
    | some i =>
      fin_cases i; refine Or.inl ⟨ψ.trans canonicalStarOneSwapIso, ?_⟩
      change canonicalStarOneSwapIso (ψ w) = none; rw [hψ]; rfl
  · cases hψ : ψ w with
    | none => exact Or.inl ⟨ψ, hψ⟩
    | some i =>
      refine Or.inr ⟨hk2, ψ.trans (canonicalStarLeafPermIso (Equiv.swap i ⟨0, by omega⟩)), ?_⟩
      change (Equiv.optionCongr (Equiv.swap i ⟨0, by omega⟩)) (ψ w) = some ⟨0, by omega⟩
      rw [hψ]; simp

private lemma lt_adjSpectralRadius_and_le_adjSecondEigenvalue_of_zero_at
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {μ : ℝ}
    {u : V → ℝ} (hu_ne : u ≠ 0) (hu_eig : G.adjMatrix ℝ *ᵥ u = μ • u) {c : V} (huc : u c = 0) :
    μ < G.adjSpectralRadius ∧ μ ≤ adjSecondEigenvalue G := by
  have hmem : μ ∈ G.spectrumMultiset :=
    (G.mem_spectrumMultiset_iff_exists_eigenvector μ).mpr
      ⟨u, hu_ne, (G.mem_eigenspace_iff μ u).mpr hu_eig⟩
  rw [G.spectrumMultiset_eq_map_adjEigenvalues, Multiset.mem_map] at hmem
  obtain ⟨i, -, hi_eq⟩ := hmem
  have hlt_rho : μ < G.adjSpectralRadius := by
    refine (hi_eq ▸ G.adjEigenvalues_le_adjSpectralRadius i).lt_of_ne fun heq ↦ ?_
    let w : V → ℝ := fun v ↦ |u v|
    have hw_nn : ∀ v, 0 ≤ w v := fun _ ↦ abs_nonneg _
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hu_ne
    have hw_ne : w ≠ 0 := Function.ne_iff.mpr ⟨v₀, abs_ne_zero.mpr hv₀⟩
    have hw_dot : w ⬝ᵥ w = u ⬝ᵥ u := Finset.sum_congr rfl fun v _ ↦ by
      dsimp [w]; rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
    have hu_ray : u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) = G.adjSpectralRadius * (w ⬝ᵥ w) := by
      rw [hu_eig, dotProduct_smul, smul_eq_mul, heq, hw_dot]
    have hle_abs : u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) ≤ w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, w]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hxy : G.Adj x y
      · simp only [adjMatrix_apply, hxy, ↓reduceIte, one_mul, ← abs_mul]; exact le_abs_self _
      · simp [adjMatrix_apply, hxy]
    have hatt : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) =
        (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue * (w ⬝ᵥ w) := by
      rw [← G.adjSpectralRadius_eq_maxEigenvalue]
      exact le_antisymm (G.adjSpectralRadius_dotProduct_mulVec_le w) (hu_ray ▸ hle_abs)
    have hw_eig : G.adjMatrix ℝ *ᵥ w = G.adjSpectralRadius • w := by
      rw [G.adjSpectralRadius_eq_maxEigenvalue]
      exact (G.isSymm_adjMatrix (α := ℝ)).mulVec_eq_maxEigenvalue_smul_of_dotProduct hatt
    have hpos := hG.pos_of_adjMatrix_mulVec_eq_smul hw_nn hw_ne hw_eig c
    simp [w, huc] at hpos
  refine ⟨hlt_rho, ?_⟩
  have hi_ne0 : i ≠ ⟨0, Fintype.card_pos⟩ := fun h0 ↦ by
    rw [h0, ← G.adjSpectralRadius_eq_adjEigenvalues_zero] at hi_eq; linarith
  rw [adjSecondEigenvalue_def, ← hi_eq]
  exact G.adjEigenvalues_antitone (Nat.one_le_iff_ne_zero.mpr fun h ↦ hi_ne0 (Fin.ext h))

private lemma endStarTree_sum_neighborFinset {d a b : ℕ} (hd : 3 ≤ d)
    (u : EndStarVertex d a b → ℝ) (v : EndStarVertex d a b) :
    ∑ w ∈ (endStarTree d a b).neighborFinset v, u w =
      match v with
      | .leftLeaf _ => u (.spine ⟨1, by omega⟩)
      | .rightLeaf _ => u (.spine ⟨d - 1, by omega⟩)
      | .spine i =>
        if _ : i.1 = 0 then u (.spine ⟨1, by omega⟩)
        else if _ : i.1 = d then u (.spine ⟨d - 1, by omega⟩)
        else if _ : i.1 = 1 then
          u (.spine ⟨0, by omega⟩) + u (.spine ⟨2, by omega⟩) + ∑ j : Fin a, u (.leftLeaf j)
        else if _ : i.1 = d - 1 then
          u (.spine ⟨d - 2, by omega⟩) + u (.spine ⟨d, by omega⟩) + ∑ k : Fin b, u (.rightLeaf k)
        else u (.spine ⟨i.1 - 1, by omega⟩) + u (.spine ⟨i.1 + 1, by omega⟩) := by
  have hmin : min 1 d = 1 := Nat.min_eq_left (by omega)
  cases v with
  | leftLeaf j =>
    have hnb : (endStarTree d a b).neighborFinset (.leftLeaf j) = {.spine ⟨1, by omega⟩} := by
      ext w; cases w <;> simp [Fin.ext_iff, hmin]
    rw [hnb, Finset.sum_singleton]
  | rightLeaf k =>
    have hnb : (endStarTree d a b).neighborFinset (.rightLeaf k) = {.spine ⟨d - 1, by omega⟩} := by
      ext w; cases w <;> simp [Fin.ext_iff]
    rw [hnb, Finset.sum_singleton]
  | spine i =>
    have hmem : ∀ w, w ∈ (endStarTree d a b).neighborFinset (.spine i) ↔
        match w with
        | .spine k => i.1 + 1 = k.1 ∨ k.1 + 1 = i.1
        | .leftLeaf _ => i.1 = 1
        | .rightLeaf _ => i.1 = d - 1 := fun w ↦ by
      cases w <;> simp [pathGraph_adj, Fin.ext_iff, hmin]
    dsimp only; split_ifs with hi0 hid hi1 hid1
    · have hnb : (endStarTree d a b).neighborFinset (.spine i) = {.spine ⟨1, by omega⟩} := by
        ext w; rw [hmem]; cases w with
        | spine k =>
          simp only [Finset.mem_singleton, EndStarVertex.spine.injEq, Fin.ext_iff, hi0]; omega
        | leftLeaf _ => simp [hi0]
        | rightLeaf _ => simp only [Finset.mem_singleton, reduceCtorEq, iff_false, hi0]; omega
      rw [hnb, Finset.sum_singleton]
    · have hnb : (endStarTree d a b).neighborFinset (.spine i) = {.spine ⟨d - 1, by omega⟩} := by
        ext w; rw [hmem]; cases w with
        | spine k =>
          have := k.2
          simp only [Finset.mem_singleton, EndStarVertex.spine.injEq, Fin.ext_iff, hid]; omega
        | leftLeaf _ => simp only [Finset.mem_singleton, reduceCtorEq, iff_false, hid]; omega
        | rightLeaf _ => simp only [Finset.mem_singleton, reduceCtorEq, iff_false, hid]; omega
      rw [hnb, Finset.sum_singleton]
    · have hnb : (endStarTree d a b).neighborFinset (.spine i) =
          insert (.spine ⟨0, by omega⟩) (insert (.spine ⟨2, by omega⟩)
            (Finset.univ.image EndStarVertex.leftLeaf)) := by
        ext w; rw [hmem]; cases w with
        | spine k =>
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
            EndStarVertex.spine.injEq, reduceCtorEq, exists_false, or_false, Fin.ext_iff, hi1]
          omega
        | leftLeaf _ => simp [hi1]
        | rightLeaf _ =>
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq,
            exists_false, or_false, iff_false, hi1]; omega
      rw [hnb, Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp),
        Finset.sum_image (fun _ _ _ _ h ↦ EndStarVertex.leftLeaf.inj h), add_assoc]
    · have hnb : (endStarTree d a b).neighborFinset (.spine i) =
          insert (.spine ⟨d - 2, by omega⟩) (insert (.spine ⟨d, by omega⟩)
            (Finset.univ.image EndStarVertex.rightLeaf)) := by
        ext w; rw [hmem]; cases w with
        | spine k =>
          have := k.2
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
            EndStarVertex.spine.injEq, reduceCtorEq, exists_false, or_false, Fin.ext_iff, hid1]
          omega
        | leftLeaf _ =>
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq,
            exists_false, or_false, iff_false, hid1]; omega
        | rightLeaf _ => simp [hid1]
      rw [hnb, Finset.sum_insert (by simp [Fin.ext_iff]; omega), Finset.sum_insert (by simp),
        Finset.sum_image (fun _ _ _ _ h ↦ EndStarVertex.rightLeaf.inj h), add_assoc]
    · have hnb : (endStarTree d a b).neighborFinset (.spine i) =
          {.spine ⟨i.1 - 1, by omega⟩, .spine ⟨i.1 + 1, by omega⟩} := by
        ext w; rw [hmem]; cases w with
        | spine k =>
          simp only [Finset.mem_insert, Finset.mem_singleton, EndStarVertex.spine.injEq,
            Fin.ext_iff]; omega
        | leftLeaf _ => simp [hi1]
        | rightLeaf _ => simp [hid1]
      rw [hnb, Finset.sum_pair (by simp [Fin.ext_iff])]

private lemma adjSecondEigenvalue_odd_le {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {s : ℕ} (hs : 1 ≤ s)
    (hcard : Fintype.card V = 2 * s + 3) : adjSecondEigenvalue T ≤ Real.sqrt s := by
  classical
  obtain ⟨c, hc⟩ := hT.exists_centroid
  exact (adjSecondEigenvalue_le_adjSpectralRadius_induce_compl_singleton T (by omega) c).trans
    (adjSpectralRadius_induce_compl_le_of_branches hT c (Real.sqrt_nonneg _) fun y hcy _ _ ↦
      branch_adjSpectralRadius_le_of_ncard_le hT (by have := hc y hcy; omega))

private lemma adjSecondEigenvalue_endStarTree_four_odd {s : ℕ} (hs : 1 ≤ s) :
    adjSecondEigenvalue (endStarTree 4 (s - 1) (s - 1)) = Real.sqrt s := by
  have hc : Fintype.card (EndStarVertex 4 (s - 1) (s - 1)) = 2 * s + 3 := by
    rw [card_endStarVertex]; omega
  refine le_antisymm (adjSecondEigenvalue_odd_le (isTree_endStarTree 4 _ _) hs hc) ?_
  have hs' : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  let u : EndStarVertex 4 (s - 1) (s - 1) → ℝ := fun v ↦ match v with
    | .spine ⟨0, _⟩ | .leftLeaf _ => 1 | .spine ⟨1, _⟩ => Real.sqrt s | .spine ⟨2, _⟩ => 0
    | .spine ⟨3, _⟩ => -Real.sqrt s | .spine ⟨4, _⟩ | .rightLeaf _ => -1
  have hu_ne : u ≠ 0 := Function.ne_iff.mpr ⟨.spine 0, by simp [u]⟩
  have hu_eig : (endStarTree 4 (s - 1) (s - 1)).adjMatrix ℝ *ᵥ u = Real.sqrt s • u := by
    rw [← SimpleGraph.mem_eigenspace_iff, SimpleGraph.mem_eigenspace_iff_sum_neighborFinset]
    intro v; rw [endStarTree_sum_neighborFinset (by decide : 3 ≤ 4) u v]
    cases v with
    | spine i => fin_cases i <;> simp [u, Nat.cast_sub hs, Real.mul_self_sqrt hs']; ring
    | leftLeaf _ => simp [u]
    | rightLeaf _ => simp [u]
  exact (lt_adjSpectralRadius_and_le_adjSecondEigenvalue_of_zero_at
    (connected_endStarTree 4 _ _) hu_ne hu_eig (c := .spine 2) rfl).2

private lemma adjSecondEigenvalue_endStarTree_five_odd {s : ℕ} (hs : 2 ≤ s) :
    adjSecondEigenvalue (endStarTree 5 (s - 2) (s - 1)) = Real.sqrt s := by
  have hc : Fintype.card (EndStarVertex 5 (s - 2) (s - 1)) = 2 * s + 3 := by
    rw [card_endStarVertex]; omega
  refine le_antisymm (adjSecondEigenvalue_odd_le (isTree_endStarTree 5 _ _) (by omega) hc) ?_
  have hs' : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  let u : EndStarVertex 5 (s - 2) (s - 1) → ℝ := fun v ↦ match v with
    | .spine ⟨0, _⟩ | .spine ⟨2, _⟩ | .leftLeaf _ => Real.sqrt s | .spine ⟨1, _⟩ => s
    | .spine ⟨3, _⟩ => 0 | .spine ⟨4, _⟩ => -Real.sqrt s | .spine ⟨5, _⟩ | .rightLeaf _ => -1
  have hu_ne : u ≠ 0 := Function.ne_iff.mpr ⟨.spine 5, by simp [u]⟩
  have hu_eig : (endStarTree 5 (s - 2) (s - 1)).adjMatrix ℝ *ᵥ u = Real.sqrt s • u := by
    rw [← SimpleGraph.mem_eigenspace_iff, SimpleGraph.mem_eigenspace_iff_sum_neighborFinset]
    intro v; rw [endStarTree_sum_neighborFinset (by decide : 3 ≤ 5) u v]
    cases v with
    | spine i =>
      fin_cases i <;>
        simp [u, Nat.cast_sub hs, Nat.cast_sub (by omega : 1 ≤ s), Real.mul_self_sqrt hs'] <;> ring
    | leftLeaf _ => simp [u, Real.mul_self_sqrt hs']
    | rightLeaf _ => simp [u]
  exact (lt_adjSpectralRadius_and_le_adjSecondEigenvalue_of_zero_at
    (connected_endStarTree 5 _ _) hu_ne hu_eig (c := .spine 3) rfl).2

private lemma adjSecondEigenvalue_endStarTree_six_odd {s : ℕ} (hs : 2 ≤ s) :
    adjSecondEigenvalue (endStarTree 6 (s - 2) (s - 2)) = Real.sqrt s := by
  have hc : Fintype.card (EndStarVertex 6 (s - 2) (s - 2)) = 2 * s + 3 := by
    rw [card_endStarVertex]; omega
  refine le_antisymm (adjSecondEigenvalue_odd_le (isTree_endStarTree 6 _ _) (by omega) hc) ?_
  have hs' : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  let u : EndStarVertex 6 (s - 2) (s - 2) → ℝ := fun v ↦ match v with
    | .spine ⟨0, _⟩ | .spine ⟨2, _⟩ | .leftLeaf _ => 1 | .spine ⟨1, _⟩ => Real.sqrt s
    | .spine ⟨3, _⟩ => 0 | .spine ⟨4, _⟩ | .spine ⟨6, _⟩ | .rightLeaf _ => -1
    | .spine ⟨5, _⟩ => -Real.sqrt s
  have hu_ne : u ≠ 0 := Function.ne_iff.mpr ⟨.spine 0, by simp [u]⟩
  have hu_eig : (endStarTree 6 (s - 2) (s - 2)).adjMatrix ℝ *ᵥ u = Real.sqrt s • u := by
    rw [← SimpleGraph.mem_eigenspace_iff, SimpleGraph.mem_eigenspace_iff_sum_neighborFinset]
    intro v; rw [endStarTree_sum_neighborFinset (by decide : 3 ≤ 6) u v]
    cases v with
    | spine i => fin_cases i <;> simp [u, Nat.cast_sub hs, Real.mul_self_sqrt hs'] <;> ring
    | leftLeaf _ => simp [u]
    | rightLeaf _ => simp [u]
  exact (lt_adjSpectralRadius_and_le_adjSecondEigenvalue_of_zero_at
    (connected_endStarTree 6 _ _) hu_ne hu_eig (c := .spine 3) rfl).2

private lemma adj_centroid_iff_eq_of_mem_bridgeReachSet {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {c y z : V} (hcy : T.Adj c y) (hz : z ∈ T.bridgeReachSet y c) :
    T.Adj c z ↔ z = y := by
  refine ⟨fun hcz ↦ ?_, fun h ↦ h ▸ hcy⟩; by_contra hzy
  exact Set.disjoint_left.mp (hT.pairwise_disjoint_bridgeReachSet_neighborSet c
    (i := ⟨z, hcz⟩) (j := ⟨y, hcy⟩) fun h ↦ hzy (congrArg Subtype.val h))
    (T.self_mem_bridgeReachSet z c) hz

private lemma adjSecondEigenvalue_lt_of_unique_branch_attaining
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hV : 3 ≤ Fintype.card V)
    (c y₁ : V) (hcy₁ : T.Adj c y₁) {μ : ℝ} (hμ : 0 < μ)
    (hcard₁ : ∀ [Fintype (T.bridgeReachSet y₁ c)], 2 ≤ Fintype.card (T.bridgeReachSet y₁ c))
    (hB₁_eq : ∀ [Fintype (T.bridgeReachSet y₁ c)]
      [DecidableRel (T.induce (T.bridgeReachSet y₁ c)).Adj],
      (T.induce (T.bridgeReachSet y₁ c)).adjSpectralRadius = μ)
    (hother : ∀ y : V, T.Adj c y → y ≠ y₁ →
      ∀ [Fintype (T.bridgeReachSet y c)] [DecidableRel (T.induce (T.bridgeReachSet y c)).Adj],
        (T.induce (T.bridgeReachSet y c)).adjSpectralRadius < μ) :
    adjSecondEigenvalue T < μ := by
  classical
  have hle : adjSecondEigenvalue T ≤ μ :=
    (adjSecondEigenvalue_le_adjSpectralRadius_induce_compl_singleton T hV c).trans
      (adjSpectralRadius_induce_compl_le_of_branches hT c hμ.le fun y hcy _ _ ↦ by
        rcases eq_or_ne y y₁ with rfl | hy <;> [exact hB₁_eq.le; exact (hother y hcy hy).le])
  refine hle.lt_of_ne fun heq ↦ ?_
  have hmem : μ ∈ T.spectrumMultiset := by
    rw [T.spectrumMultiset_eq_map_adjEigenvalues, Multiset.mem_map]
    rw [adjSecondEigenvalue_def] at heq
    exact ⟨⟨1, Fintype.one_lt_card⟩, Finset.mem_val.mpr (Finset.mem_univ _), heq⟩
  obtain ⟨u, hu_ne, hu_eig_mem⟩ := (T.mem_spectrumMultiset_iff_exists_eigenvector μ).mp hmem
  have hu_sum := (T.mem_eigenspace_iff_sum_neighborFinset μ u).mp hu_eig_mem
  let B₁ := T.induce (T.bridgeReachSet y₁ c)
  have hB₁_tree : B₁.IsTree := hT.isTree_induce_bridgeReachSet y₁ c
  have : Nontrivial (T.bridgeReachSet y₁ c) := Fintype.one_lt_card_iff_nontrivial.mp hcard₁
  obtain ⟨w₁, hw₁_pos, -, hw₁_eig⟩ :=
    hB₁_tree.connected.exists_pos_unit_eigenvector_adjSpectralRadius
  have hB₁_rho : B₁.adjSpectralRadius = μ := hB₁_eq
  rw [hB₁_rho] at hw₁_eig
  have hmap_nb : ∀ {y : V} (hcy : T.Adj c y) (z : T.bridgeReachSet y c),
      (T.neighborFinset z.1).erase c =
        ((T.induce (T.bridgeReachSet y c)).neighborFinset z).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro y hcy z; ext w
    simp only [Finset.mem_erase, mem_neighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨hwc, hzw⟩ ↦ ⟨⟨w, ?_⟩, hzw, rfl⟩, fun ⟨⟨w', hw'⟩, hzw', heq_w⟩ ↦
      ⟨fun hwc ↦ ?_, heq_w ▸ hzw'⟩⟩
    · refine (mem_bridgeReachSet.mp z.2).trans (Adj.reachable (deleteEdges_adj.mpr ⟨hzw, ?_⟩))
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact hwc h2
      · have hz2 := z.2; rw [h1] at hz2
        exact (hT.isBridge_of_adj hcy).notMem_bridgeReachSet_swap hz2
    · dsimp at heq_w; rw [heq_w, hwc] at hw'
      exact (hT.isBridge_of_adj hcy).notMem_bridgeReachSet_swap hw'
  let u₁ : T.bridgeReachSet y₁ c → ℝ := fun z ↦ u z.1
  let y₁Sub : T.bridgeReachSet y₁ c := ⟨y₁, T.self_mem_bridgeReachSet y₁ c⟩
  have hB₁_u₁ : ∀ z : T.bridgeReachSet y₁ c,
      (B₁.adjMatrix ℝ *ᵥ u₁) z = μ * u₁ z - if z = y₁Sub then u c else 0 := by
    intro z; rw [adjMatrix_mulVec_apply]; have hsum_z := hu_sum z.1
    by_cases hzy₁ : z = y₁Sub
    · subst hzy₁; simp only [↓reduceIte]
      have hc_in : c ∈ T.neighborFinset y₁ := (mem_neighborFinset T y₁ c).mpr hcy₁.symm
      rw [← Finset.add_sum_erase _ _ hc_in, hmap_nb hcy₁ y₁Sub, Finset.sum_map] at hsum_z
      change u c + ∑ x ∈ B₁.neighborFinset y₁Sub, u₁ x = μ * u₁ y₁Sub at hsum_z; linarith
    · simp only [hzy₁, ↓reduceIte, sub_zero]
      have hc_nin : c ∉ T.neighborFinset z.1 := fun hcz ↦ hzy₁ (Subtype.ext
        ((adj_centroid_iff_eq_of_mem_bridgeReachSet hT hcy₁ z.2).mp
          ((mem_neighborFinset T z.1 c).mp hcz).symm))
      rw [← Finset.erase_eq_of_notMem hc_nin, hmap_nb hcy₁ z, Finset.sum_map] at hsum_z
      exact hsum_z
  have hsym : w₁ ⬝ᵥ (B₁.adjMatrix ℝ *ᵥ u₁) = μ * (w₁ ⬝ᵥ u₁) := by
    rw [(B₁.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm,
      dotProduct_comm u₁ (B₁.adjMatrix ℝ *ᵥ w₁), hw₁_eig, smul_dotProduct, smul_eq_mul]
  have hdot2 : w₁ ⬝ᵥ (B₁.adjMatrix ℝ *ᵥ u₁) = μ * (w₁ ⬝ᵥ u₁) - w₁ y₁Sub * u c := by
    simp only [dotProduct]
    have hfun : ∀ z, w₁ z * (B₁.adjMatrix ℝ *ᵥ u₁) z =
        μ * (w₁ z * u₁ z) - if z = y₁Sub then w₁ y₁Sub * u c else 0 := fun z ↦ by
      rw [hB₁_u₁ z]; by_cases hz : z = y₁Sub <;> [subst hz; skip] <;> simp [*] <;> ring
    simp_rw [hfun, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have huc : u c = 0 :=
    (mul_eq_zero.mp (by linarith : w₁ y₁Sub * u c = 0)).resolve_left (hw₁_pos y₁Sub).ne'
  have hubr_eig : ∀ (y : V) (hcy : T.Adj c y),
      (T.induce (T.bridgeReachSet y c)).adjMatrix ℝ *ᵥ (fun z : T.bridgeReachSet y c ↦ u z.1) =
        μ • (fun z : T.bridgeReachSet y c ↦ u z.1) := by
    intro y hcy; ext z; rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    have hsum_z := hu_sum z.1
    have her : ∑ w ∈ T.neighborFinset z.1, u w = ∑ w ∈ (T.neighborFinset z.1).erase c, u w := by
      by_cases hzc : c ∈ T.neighborFinset z.1
      · rw [← Finset.add_sum_erase _ _ hzc, huc, zero_add]
      · rw [Finset.erase_eq_of_notMem hzc]
    rw [her, hmap_nb hcy z, Finset.sum_map] at hsum_z; exact hsum_z
  have hother_zero : ∀ (y : V) (hcy : T.Adj c y), y ≠ y₁ →
      ∀ z ∈ T.bridgeReachSet y c, u z = 0 := by
    intro y hcy hy z hz; by_contra huz
    have habs := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul
      (Function.ne_iff.mpr ⟨⟨z, hz⟩, huz⟩) (hubr_eig y hcy)
    rw [abs_of_pos hμ, ← SimpleGraph.adjSpectralRadius_def] at habs
    exact not_lt_of_ge habs (hother y hcy hy)
  have huy₁ : u y₁ = 0 := by
    have hsum_c := hu_sum c; rw [huc, mul_zero,
      ← Finset.add_sum_erase _ _ ((mem_neighborFinset T c y₁).mpr hcy₁)] at hsum_c
    have her0 : ∑ y ∈ (T.neighborFinset c).erase y₁, u y = 0 := Finset.sum_eq_zero fun y hy ↦
      hother_zero y ((mem_neighborFinset T c y).mp (Finset.mem_erase.mp hy).2)
        (Finset.mem_erase.mp hy).1 y (T.self_mem_bridgeReachSet y c)
    linarith
  have hu₁_zero : u₁ = 0 := by
    by_contra hu₁_ne
    linarith [(lt_adjSpectralRadius_and_le_adjSecondEigenvalue_of_zero_at
      hB₁_tree.connected hu₁_ne (hubr_eig y₁ hcy₁) (c := y₁Sub) huy₁).1, hB₁_rho]
  apply hu_ne; ext x
  by_cases hxc : x = c
  · simp [hxc, huc]
  · have hx_mem : x ∈ (⋃ y ∈ T.neighborSet c, T.bridgeReachSet y c) := by
      rw [hT.biUnion_bridgeReachSet_neighborSet c]; exact hxc
    simp only [Set.mem_iUnion, mem_neighborSet] at hx_mem
    obtain ⟨y, hcy, hxy⟩ := hx_mem
    rcases eq_or_ne y y₁ with rfl | hy
    · exact congrFun hu₁_zero ⟨x, hxy⟩
    · exact hother_zero y hcy hy x hxy

private noncomputable def glueTwoStarsToEndStarTreeIso
    {V : Type*} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {d m a b s : ℕ} (hm_lo : 2 ≤ m) (hm_hi : m ≤ 3) (hdm_lo : 2 ≤ d - m) (hdm_hi : d - m ≤ 3)
    (hcard : Fintype.card V = d + 1 + a + b)
    {c y₁ y₂ : V} (hcy₁ : T.Adj c y₁) (hcy₂ : T.Adj c y₂) (hne12 : y₁ ≠ y₂)
    (ψ₁ : T.induce (T.bridgeReachSet y₁ c) ≃g canonicalStarGraph s)
    (ψ₂ : T.induce (T.bridgeReachSet y₂ c) ≃g canonicalStarGraph s)
    (encL : Fin m ⊕ Fin a → Option (Fin s)) (hencL : Function.Injective encL)
    (encR : Fin (d - m) ⊕ Fin b → Option (Fin s)) (hencR : Function.Injective encR)
    (hL1 : encL (.inl ⟨1, by omega⟩) = none)
    (hRd1 : encR (.inl ⟨d - 1 - (m + 1), by omega⟩) = none)
    (hLm : ψ₁ ⟨y₁, T.self_mem_bridgeReachSet y₁ c⟩ = encL (.inl ⟨m - 1, by omega⟩))
    (hRm : ψ₂ ⟨y₂, T.self_mem_bridgeReachSet y₂ c⟩ = encR (.inl ⟨0, by omega⟩)) :
    T ≃g endStarTree d a b := by
  have hdisj : Disjoint (T.bridgeReachSet y₁ c) (T.bridgeReachSet y₂ c) :=
    hT.pairwise_disjoint_bridgeReachSet_neighborSet c (i := ⟨y₁, hcy₁⟩) (j := ⟨y₂, hcy₂⟩)
      (fun h ↦ hne12 (congrArg Subtype.val h))
  have hc₁ : c ∉ T.bridgeReachSet y₁ c := (hT.isBridge_of_adj hcy₁).notMem_bridgeReachSet_swap
  have hc₂ : c ∉ T.bridgeReachSet y₂ c := (hT.isBridge_of_adj hcy₂).notMem_bridgeReachSet_swap
  let split : EndStarVertex d a b → (Fin m ⊕ Fin a) ⊕ Unit ⊕ (Fin (d - m) ⊕ Fin b)
    | .leftLeaf j => .inl (.inr j) | .rightLeaf k => .inr (.inr (.inr k))
    | .spine i => if hi : i.1 < m then .inl (.inl ⟨i.1, hi⟩)
      else if _ : i.1 = m then .inr (.inl ()) else .inr (.inr (.inl ⟨i.1 - (m + 1), by omega⟩))
  let unsplit : (Fin m ⊕ Fin a) ⊕ Unit ⊕ (Fin (d - m) ⊕ Fin b) → EndStarVertex d a b
    | .inl (.inl i) => .spine ⟨i.1, by omega⟩ | .inl (.inr j) => .leftLeaf j
    | .inr (.inl ()) => .spine ⟨m, by omega⟩
    | .inr (.inr (.inl i)) => .spine ⟨m + 1 + i.1, by omega⟩ | .inr (.inr (.inr k)) => .rightLeaf k
  have hinj_split : Function.Injective split := Function.LeftInverse.injective (g := unsplit)
    fun u ↦ by
      cases u with
      | leftLeaf _ => rfl
      | rightLeaf _ => rfl
      | spine i =>
        dsimp [split, unsplit]; split_ifs with h1 h2
        · rfl
        · exact congrArg EndStarVertex.spine (Fin.ext h2.symm)
        · exact congrArg EndStarVertex.spine (Fin.ext (by dsimp; omega))
  let join : (Fin m ⊕ Fin a) ⊕ Unit ⊕ (Fin (d - m) ⊕ Fin b) → V :=
    Sum.elim (fun x ↦ (ψ₁.symm (encL x)).1)
      (Sum.elim (fun _ ↦ c) (fun z ↦ (ψ₂.symm (encR z)).1))
  let f : EndStarVertex d a b → V := join ∘ split
  have hinj_join : Function.Injective join := by
    rintro (x₁ | ⟨⟩ | z₁) (x₂ | ⟨⟩ | z₂) heq <;> dsimp [join] at heq
    · exact congrArg Sum.inl (hencL (ψ₁.symm.injective (Subtype.ext heq)))
    · have hm := (ψ₁.symm (encL x₁)).2; rw [heq] at hm; exact (hc₁ hm).elim
    · have hm := (ψ₁.symm (encL x₁)).2; rw [heq] at hm
      exact (Set.disjoint_left.mp hdisj hm (ψ₂.symm (encR z₂)).2).elim
    · have hm := (ψ₁.symm (encL x₂)).2; rw [← heq] at hm; exact (hc₁ hm).elim
    · rfl
    · have hm := (ψ₂.symm (encR z₂)).2; rw [← heq] at hm; exact (hc₂ hm).elim
    · have hm := (ψ₂.symm (encR z₁)).2; rw [heq] at hm
      exact (Set.disjoint_right.mp hdisj hm (ψ₁.symm (encL x₂)).2).elim
    · have hm := (ψ₂.symm (encR z₁)).2; rw [heq] at hm; exact (hc₂ hm).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (hencR (ψ₂.symm.injective (Subtype.ext heq)))
  have hadj_star : ∀ {y : V} (ψ : T.induce (T.bridgeReachSet y c) ≃g canonicalStarGraph s)
      {o₁ o₂ : Option (Fin s)}, (o₁ = none ∧ o₂ ≠ none ∨ o₂ = none ∧ o₁ ≠ none) →
      T.Adj (ψ.symm o₁).1 (ψ.symm o₂).1 := by
    intro y ψ o₁ o₂ h; change (T.induce (T.bridgeReachSet y c)).Adj (ψ.symm o₁) (ψ.symm o₂)
    refine ψ.symm.map_adj_iff.mpr ?_; rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp h2
      rw [h1, hi]; simp [canonicalStarGraph_def, starGraph_adj]
    · obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp h1
      rw [h2, hi]; simp [canonicalStarGraph_def, starGraph_adj]
  have hf_y₁ : (ψ₁.symm (encL (.inl ⟨m - 1, by omega⟩))).1 = y₁ :=
    congrArg Subtype.val (ψ₁.symm_apply_eq.mpr hLm.symm)
  have hf_y₂ : (ψ₂.symm (encR (.inl ⟨0, by omega⟩))).1 = y₂ :=
    congrArg Subtype.val (ψ₂.symm_apply_eq.mpr hRm.symm)
  have hmin : min 1 d = 1 := Nat.min_eq_left (by omega)
  have hf_lt : ∀ (k : Fin (d + 1)) (hlt : k.1 < m),
      f (.spine k) = (ψ₁.symm (encL (.inl ⟨k.1, hlt⟩))).1 := by
    intro k hlt; dsimp [f, split, join]; split_ifs; rfl
  have hf_eq : ∀ (k : Fin (d + 1)), k.1 = m → f (.spine k) = c := by
    intro k heq; dsimp [f, split, join]; split_ifs with h1 <;> [omega; rfl]
  have hf_gt : ∀ (k : Fin (d + 1)) (hgt : m < k.1),
      f (.spine k) = (ψ₂.symm (encR (.inl ⟨k.1 - (m + 1), by omega⟩))).1 := by
    intro k hgt; dsimp [f, split, join]; split_ifs with h1 h2 <;> [omega; omega; rfl]
  have hspine_step : ∀ (k₁ k₂ : Fin (d + 1)), k₁.1 + 1 = k₂.1 →
      T.Adj (f (.spine k₁)) (f (.spine k₂)) := by
    intro k₁ k₂ hk; have hk2_le : k₂.1 ≤ d := Nat.le_of_lt_succ k₂.2
    rcases lt_trichotomy k₂.1 m with hlt2 | heq2 | hgt2
    · have hlt1 : k₁.1 < m := by omega
      rw [hf_lt k₁ hlt1, hf_lt k₂ hlt2]; refine hadj_star ψ₁ ?_
      rcases (show k₁.1 = 0 ∧ k₂.1 = 1 ∨ k₁.1 = 1 ∧ k₂.1 = 2 by omega) with ⟨h0, h1⟩ | ⟨h1, h2⟩
      · right; have he2 : (⟨k₂.1, hlt2⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext h1
        exact ⟨he2 ▸ hL1, fun hc ↦ by
          have := Fin.ext_iff.mp (Sum.inl.inj (hencL (hc.trans (he2 ▸ hL1).symm)))
          dsimp at this; omega⟩
      · left; have he1 : (⟨k₁.1, hlt1⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext h1
        exact ⟨he1 ▸ hL1, fun hc ↦ by
          have := Fin.ext_iff.mp (Sum.inl.inj (hencL (hc.trans (he1 ▸ hL1).symm)))
          dsimp at this; omega⟩
    · have hlt1 : k₁.1 < m := by omega
      have he1 : (⟨k₁.1, hlt1⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hf_lt k₁ hlt1, he1, hf_y₁, hf_eq k₂ heq2]; exact hcy₁.symm
    · rcases eq_or_lt_of_le (by omega : m ≤ k₁.1) with heq1 | hgt1
      · have he2 : (⟨k₂.1 - (m + 1), by omega⟩ : Fin (d - m)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hf_eq k₁ heq1.symm, hf_gt k₂ hgt2, he2, hf_y₂]; exact hcy₂
      · rw [hf_gt k₁ hgt1, hf_gt k₂ hgt2]; refine hadj_star ψ₂ ?_
        rcases (show k₂.1 = d - 1 ∨ k₁.1 = d - 1 by omega) with hd2 | hd1
        · right
          have he2 : (⟨k₂.1 - (m + 1), by omega⟩ : Fin (d - m)) =
              ⟨d - 1 - (m + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          exact ⟨he2 ▸ hRd1, fun hc ↦ by
            have := Fin.ext_iff.mp (Sum.inl.inj (hencR (hc.trans (he2 ▸ hRd1).symm)))
            dsimp at this; omega⟩
        · left
          have he1 : (⟨k₁.1 - (m + 1), by omega⟩ : Fin (d - m)) =
              ⟨d - 1 - (m + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          exact ⟨he1 ▸ hRd1, fun hc ↦ by
            have := Fin.ext_iff.mp (Sum.inl.inj (hencR (hc.trans (he1 ▸ hRd1).symm)))
            dsimp at this; omega⟩
  have hll : ∀ j, T.Adj (f (.spine ⟨1, by omega⟩)) (f (.leftLeaf j)) := fun j ↦ by
    rw [hf_lt ⟨1, by omega⟩ (by dsimp; omega)]
    exact hadj_star ψ₁ (Or.inl ⟨hL1, fun hc ↦ by cases hencL (hc.trans hL1.symm)⟩)
  have hrl : ∀ k, T.Adj (f (.spine ⟨d - 1, by omega⟩)) (f (.rightLeaf k)) := fun k ↦ by
    rw [hf_gt ⟨d - 1, by omega⟩ (by dsimp; omega)]
    exact hadj_star ψ₂ (Or.inl ⟨hRd1, fun hc ↦ by cases hencR (hc.trans hRd1.symm)⟩)
  refine (isTreeIsoOfInjectiveHom (isTree_endStarTree d a b) hT
    (by rw [card_endStarVertex, hcard]) ⟨f, fun {u v} hadj ↦ ?_⟩ (hinj_join.comp hinj_split)).symm
  cases u with
  | spine i =>
    cases v with
    | spine i' =>
      rw [endStarTree_adj_spine_spine, pathGraph_adj] at hadj
      exact hadj.elim (hspine_step i i') fun h ↦ (hspine_step i' i h).symm
    | leftLeaf j =>
      simp only [endStarTree_adj_spine_leftLeaf, Fin.ext_iff, hmin] at hadj
      have hi_eq : i = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi_eq]; exact hll j
    | rightLeaf k =>
      simp only [endStarTree_adj_spine_rightLeaf, Fin.ext_iff] at hadj
      have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi_eq]; exact hrl k
  | leftLeaf j =>
    cases v with
    | spine i' =>
      simp only [endStarTree_adj_leftLeaf_spine, Fin.ext_iff, hmin] at hadj
      have hi_eq : i' = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi_eq]; exact (hll j).symm
    | leftLeaf _ => simp at hadj
    | rightLeaf _ => simp at hadj
  | rightLeaf k =>
    cases v with
    | spine i' =>
      simp only [endStarTree_adj_rightLeaf_spine, Fin.ext_iff] at hadj
      have hi_eq : i' = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi_eq]; exact (hrl k).symm
    | leftLeaf _ => simp at hadj
    | rightLeaf _ => simp at hadj

private def starEnc2L {s : ℕ} (hs : 1 ≤ s) : Fin 2 ⊕ Fin (s - 1) → Option (Fin s)
  | .inl ⟨0, _⟩ => some ⟨0, by omega⟩ | .inl ⟨1, _⟩ => none | .inr j => some ⟨j.1 + 1, by omega⟩

private def starEnc2R {s : ℕ} (hs : 1 ≤ s) : Fin 2 ⊕ Fin (s - 1) → Option (Fin s)
  | .inl ⟨0, _⟩ => none | .inl ⟨1, _⟩ => some ⟨0, by omega⟩ | .inr k => some ⟨k.1 + 1, by omega⟩

private def starEnc3L {s : ℕ} (hs : 2 ≤ s) : Fin 3 ⊕ Fin (s - 2) → Option (Fin s)
  | .inl ⟨0, _⟩ => some ⟨1, by omega⟩ | .inl ⟨1, _⟩ => none | .inl ⟨2, _⟩ => some ⟨0, by omega⟩
  | .inr j => some ⟨j.1 + 2, by omega⟩

private def starEnc3R {s : ℕ} (hs : 2 ≤ s) : Fin 3 ⊕ Fin (s - 2) → Option (Fin s)
  | .inl ⟨0, _⟩ => some ⟨0, by omega⟩ | .inl ⟨1, _⟩ => none | .inl ⟨2, _⟩ => some ⟨1, by omega⟩
  | .inr k => some ⟨k.1 + 2, by omega⟩

private lemma injective_starEnc2L {s : ℕ} (hs : 1 ≤ s) : Function.Injective (starEnc2L hs) := by
  rintro (i₁ | j₁) (i₂ | j₂) h
  · fin_cases i₁ <;> fin_cases i₂ <;> simp [starEnc2L] at h ⊢
  · fin_cases i₁ <;> simp [starEnc2L, Fin.ext_iff] at h
  · fin_cases i₂ <;> simp [starEnc2L, Fin.ext_iff] at h
  · simp only [starEnc2L, Option.some.injEq, Fin.ext_iff] at h
    exact congrArg Sum.inr (Fin.ext (by omega))

private lemma injective_starEnc2R {s : ℕ} (hs : 1 ≤ s) : Function.Injective (starEnc2R hs) := by
  rintro (i₁ | k₁) (i₂ | k₂) h
  · fin_cases i₁ <;> fin_cases i₂ <;> simp [starEnc2R] at h ⊢
  · fin_cases i₁ <;> simp [starEnc2R, Fin.ext_iff] at h
  · fin_cases i₂ <;> simp [starEnc2R, Fin.ext_iff] at h
  · simp only [starEnc2R, Option.some.injEq, Fin.ext_iff] at h
    exact congrArg Sum.inr (Fin.ext (by omega))

private lemma injective_starEnc3L {s : ℕ} (hs : 2 ≤ s) : Function.Injective (starEnc3L hs) := by
  rintro (i₁ | j₁) (i₂ | j₂) h
  · fin_cases i₁ <;> fin_cases i₂ <;> simp [starEnc3L, Fin.ext_iff] at h ⊢
  · fin_cases i₁ <;> simp [starEnc3L, Fin.ext_iff] at h
  · fin_cases i₂ <;> simp [starEnc3L, Fin.ext_iff] at h
  · simp only [starEnc3L, Option.some.injEq, Fin.ext_iff] at h
    exact congrArg Sum.inr (Fin.ext (by omega))

private lemma injective_starEnc3R {s : ℕ} (hs : 2 ≤ s) : Function.Injective (starEnc3R hs) := by
  rintro (i₁ | k₁) (i₂ | k₂) h
  · fin_cases i₁ <;> fin_cases i₂ <;> simp [starEnc3R, Fin.ext_iff] at h ⊢
  · fin_cases i₁ <;> simp [starEnc3R, Fin.ext_iff] at h
  · fin_cases i₂ <;> simp [starEnc3R, Fin.ext_iff] at h
  · simp only [starEnc3R, Option.some.injEq, Fin.ext_iff] at h
    exact congrArg Sum.inr (Fin.ext (by omega))

private lemma iso_endStarTree_of_two_star_branches
    {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {s : ℕ} (hs : 1 ≤ s) (hcard : Fintype.card V = 2 * s + 3)
    {c y₁ y₂ : V} (hcy₁ : T.Adj c y₁) (hcy₂ : T.Adj c y₂) (hne12 : y₁ ≠ y₂)
    (φ₁ : T.induce (T.bridgeReachSet y₁ c) ≃g canonicalStarGraph s)
    (φ₂ : T.induce (T.bridgeReachSet y₂ c) ≃g canonicalStarGraph s) :
    Nonempty (T ≃g endStarTree 4 (s - 1) (s - 1)) ∨
      (2 ≤ s ∧ Nonempty (T ≃g endStarTree 5 (s - 2) (s - 1))) ∨
      (2 ≤ s ∧ Nonempty (T ≃g endStarTree 6 (s - 2) (s - 2))) := by
  rcases normStarIso hs φ₁ ⟨y₁, T.self_mem_bridgeReachSet y₁ c⟩ with ⟨ψ₁, h₁⟩ | ⟨hs2, ψ₁, h₁⟩ <;>
    rcases normStarIso hs φ₂ ⟨y₂, T.self_mem_bridgeReachSet y₂ c⟩ with ⟨ψ₂, h₂⟩ | ⟨hs2', ψ₂, h₂⟩
  · exact Or.inl ⟨glueTwoStarsToEndStarTreeIso hT (d := 4) (m := 2) (by decide) (by decide)
      (by decide) (by decide) (by omega) hcy₁ hcy₂ hne12 ψ₁ ψ₂ (starEnc2L hs)
      (injective_starEnc2L hs) (starEnc2R hs) (injective_starEnc2R hs) rfl rfl h₁ h₂⟩
  · exact Or.inr (Or.inl ⟨hs2', ⟨glueTwoStarsToEndStarTreeIso hT (d := 5) (m := 3) (by decide)
      (by decide) (by decide) (by decide) (by omega) hcy₂ hcy₁ hne12.symm ψ₂ ψ₁ (starEnc3L hs2')
      (injective_starEnc3L hs2') (starEnc2R hs) (injective_starEnc2R hs) rfl rfl h₂ h₁⟩⟩)
  · exact Or.inr (Or.inl ⟨hs2, ⟨glueTwoStarsToEndStarTreeIso hT (d := 5) (m := 3) (by decide)
      (by decide) (by decide) (by decide) (by omega) hcy₁ hcy₂ hne12 ψ₁ ψ₂ (starEnc3L hs2)
      (injective_starEnc3L hs2) (starEnc2R hs) (injective_starEnc2R hs) rfl rfl h₁ h₂⟩⟩)
  · exact Or.inr (Or.inr ⟨hs2, ⟨glueTwoStarsToEndStarTreeIso hT (d := 6) (m := 3) (by decide)
      (by decide) (by decide) (by decide) (by omega) hcy₁ hcy₂ hne12 ψ₁ ψ₂ (starEnc3L hs2)
      (injective_starEnc3L hs2) (starEnc3R hs2) (injective_starEnc3R hs2) rfl rfl h₁ h₂⟩⟩)

/-- Odd-order (`2s + 3`) upper bound `λ₂(T) ≤ √s` and characterization of the extremal trees. -/
lemma adjSecondEigenvalue_odd_le_and_eq_iff
    {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {s : ℕ} (hs : 1 ≤ s)
    (hcard : Fintype.card V = 2 * s + 3) :
    adjSecondEigenvalue T ≤ Real.sqrt s ∧
      (adjSecondEigenvalue T = Real.sqrt s ↔
        Nonempty (T ≃g endStarTree 4 (s - 1) (s - 1)) ∨
          (2 ≤ s ∧ Nonempty (T ≃g endStarTree 5 (s - 2) (s - 1))) ∨
          (2 ≤ s ∧ Nonempty (T ≃g endStarTree 6 (s - 2) (s - 2)))) := by
  classical
  have hs_pos : (0 : ℝ) < Real.sqrt s := Real.sqrt_pos.mpr (by exact_mod_cast hs)
  obtain ⟨c, hc⟩ := hT.exists_centroid
  have hV3 : 3 ≤ Fintype.card V := by omega
  have hbr_le : ∀ y : V, T.Adj c y →
      ∀ [Fintype (T.bridgeReachSet y c)] [DecidableRel (T.induce (T.bridgeReachSet y c)).Adj],
        (T.induce (T.bridgeReachSet y c)).adjSpectralRadius ≤ Real.sqrt s := fun y hcy _ _ ↦
    branch_adjSpectralRadius_le_of_ncard_le hT (by have := hc y hcy; omega)
  refine ⟨adjSecondEigenvalue_odd_le hT hs hcard, ⟨fun heq ↦ ?_, fun h_iso ↦ ?_⟩⟩
  · let att : Finset V := (T.neighborFinset c).filter fun y ↦
      (T.induce (T.bridgeReachSet y c)).adjSpectralRadius = Real.sqrt s
    have hatt_two : 2 ≤ att.card := by
      by_contra! hlt2
      rcases Nat.eq_zero_or_pos att.card with h0 | hpos
      · have hemp : att = ∅ := Finset.card_eq_zero.mp h0
        have hlt_all : ∀ y : V, T.Adj c y →
            ∀ [Fintype (T.bridgeReachSet y c)] [DecidableRel (T.induce (T.bridgeReachSet y c)).Adj],
              (T.induce (T.bridgeReachSet y c)).adjSpectralRadius < Real.sqrt s := fun y hcy _ _ ↦
          (hbr_le y hcy).lt_of_ne fun heq_y ↦ Finset.notMem_empty y <| hemp ▸ Finset.mem_filter.mpr
            ⟨(mem_neighborFinset T c y).mpr hcy, by convert heq_y⟩
        linarith [(adjSecondEigenvalue_le_adjSpectralRadius_induce_compl_singleton T hV3 c).trans_lt
          (adjSpectralRadius_induce_compl_lt_of_branches hT c hs_pos hlt_all)]
      · obtain ⟨y₁, hy₁_eq⟩ := Finset.card_eq_one.mp (by omega : att.card = 1)
        obtain ⟨hcy₁, hB₁_eq⟩ := Finset.mem_filter.mp (hy₁_eq ▸ Finset.mem_singleton_self y₁)
        rw [mem_neighborFinset] at hcy₁
        have hnt₁ : Nontrivial (T.bridgeReachSet y₁ c) := by
          by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
          linarith [adjSpectralRadius_eq_zero_of_subsingleton (T.induce (T.bridgeReachSet y₁ c))]
        have hother : ∀ y : V, T.Adj c y → y ≠ y₁ →
            ∀ [Fintype (T.bridgeReachSet y c)] [DecidableRel (T.induce (T.bridgeReachSet y c)).Adj],
              (T.induce (T.bridgeReachSet y c)).adjSpectralRadius < Real.sqrt s :=
          fun y hcy hne _ _ ↦ (hbr_le y hcy).lt_of_ne fun heq_y ↦ hne <| Finset.mem_singleton.mp <|
            hy₁_eq ▸ Finset.mem_filter.mpr ⟨(mem_neighborFinset T c y).mpr hcy, by convert heq_y⟩
        linarith [adjSecondEigenvalue_lt_of_unique_branch_attaining hT hV3 c y₁ hcy₁ hs_pos
          (fun {_} ↦ Fintype.one_lt_card) (by intro _ _; convert hB₁_eq) hother]
    obtain ⟨s₂, hs₂_sub, hs₂_card⟩ := Finset.exists_subset_card_eq hatt_two
    obtain ⟨y₁, y₂, hne12, rfl⟩ := Finset.card_eq_two.mp hs₂_card
    obtain ⟨hcy₁, hB₁_eq⟩ := Finset.mem_filter.mp (hs₂_sub (Finset.mem_insert_self y₁ _))
    obtain ⟨hcy₂, hB₂_eq⟩ := Finset.mem_filter.mp
      (hs₂_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂)))
    rw [mem_neighborFinset] at hcy₁ hcy₂
    have hstar_branch : ∀ {y : V} (hcy : T.Adj c y),
        (T.induce (T.bridgeReachSet y c)).adjSpectralRadius = Real.sqrt s →
        Nonempty (T.induce (T.bridgeReachSet y c) ≃g canonicalStarGraph s) := by
      intro y hcy hBy
      have hle_s1 : (T.bridgeReachSet y c).ncard ≤ s + 1 := by have := hc y hcy; omega
      have hcard_eq : Fintype.card (T.bridgeReachSet y c) = (T.bridgeReachSet y c).ncard := by
        rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
      have hle_c := isTree_adjSpectralRadius_le_sqrt_card_sub_one
        (hT.isTree_induce_bridgeReachSet y c)
      rw [hBy, hcard_eq] at hle_c
      have hsq : (s : ℝ) ≤ ((T.bridgeReachSet y c).ncard : ℝ) - 1 := by
        have := mul_self_le_mul_self hs_pos.le hle_c
        rwa [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by
          by_contra! hn; linarith [Real.sqrt_eq_zero_of_nonpos hn.le])] at this
      have hnc : (T.bridgeReachSet y c).ncard = s + 1 := le_antisymm hle_s1 (by
        have : (s + 1 : ℝ) ≤ ((T.bridgeReachSet y c).ncard : ℝ) := by linarith
        exact_mod_cast this)
      have heq_sqrt : (T.induce (T.bridgeReachSet y c)).adjSpectralRadius =
          Real.sqrt ((Fintype.card (T.bridgeReachSet y c) : ℝ) - 1) := by
        rw [hBy, hcard_eq, hnc]; push_cast; ring_nf
      rcases (isTree_adjSpectralRadius_eq_sqrt_card_sub_one_iff
        (hT.isTree_induce_bridgeReachSet y c)).mp heq_sqrt with hc1 | hiso
      · omega
      · rwa [hcard_eq, hnc, Nat.add_sub_cancel] at hiso
    obtain ⟨φ₁⟩ := hstar_branch hcy₁ hB₁_eq
    obtain ⟨φ₂⟩ := hstar_branch hcy₂ hB₂_eq
    exact iso_endStarTree_of_two_star_branches hT hs hcard hcy₁ hcy₂ hne12 φ₁ φ₂
  · rcases h_iso with hφ | ⟨hs2, hφ⟩ | ⟨hs2, hφ⟩
    · obtain ⟨φ⟩ := hφ; rw [adjSecondEigenvalue_iso φ, adjSecondEigenvalue_endStarTree_four_odd hs]
    · obtain ⟨φ⟩ := hφ; rw [adjSecondEigenvalue_iso φ, adjSecondEigenvalue_endStarTree_five_odd hs2]
    · obtain ⟨φ⟩ := hφ; rw [adjSecondEigenvalue_iso φ, adjSecondEigenvalue_endStarTree_six_odd hs2]

end OddOrderTrees

end Papers.arxiv_2301_01708
