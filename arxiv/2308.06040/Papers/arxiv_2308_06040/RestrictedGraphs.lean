module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Chauhan, A. Satyanarayana Reddy,
   "Algebraic connectivity of Kronecker products of line graphs", arXiv:2308.06040,
   https://arxiv.org/abs/2308.06040, DOI: https://doi.org/10.1142/S1793830923500751. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.IntervalIndex.BlockMetric
public import PaperLib.Combinatorics.SimpleGraph.TotalMutualVisibility.GeneralizedComplete
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2308_06040.CutpointAndDas
public import Papers.arxiv_2308_06040.Defs
public import Papers.arxiv_2308_06040.Isomorphisms
public import Papers.arxiv_2308_06040.KroneckerSpectrum
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

import Mathlib.Algebra.Order.Chebyshev

/-!
# Restricted Block Graphs, De Lima's Signless Laplacian Bound, and Kronecker Products

Formalization under standard Lean axioms of de Lima et al.'s signless Laplacian bound,
`blockStructureGraph_isTree`,
`algebraicConnectivity_tensorProd_top_eq_sub_one_of_isRestrictedGraph`, and windmill graph
applications.
-/

@[expose] public section

namespace Papers.arxiv_2308_06040

open Matrix SimpleGraph PaperLib.SimpleGraph
open scoped Matrix

/-! ### 1. De Lima Family Quadratic Form and Minimum Signless Laplacian Eigenvalue -/

section DeLimaSmallQ

private lemma sum_sum_ite_ne_add_sq {V : Type*} [DecidableEq V] (B : Finset V) (x : V → ℝ) :
    ∑ u ∈ B, ∑ v ∈ B, (if u ≠ v then (x u + x v) ^ 2 else 0) =
      2 * ((B.card : ℝ) - 2) * ∑ u ∈ B, x u ^ 2 + 2 * (∑ u ∈ B, x u) ^ 2 := by
  have hterm : ∀ u v : V, (if u ≠ v then (x u + x v) ^ 2 else 0) =
      (x u ^ 2 + 2 * x u * x v + x v ^ 2) - (if u = v then 4 * x u ^ 2 else 0) :=
    fun u v ↦ by by_cases huv : u = v <;> simp [huv] <;> ring
  have h2 : ∑ u ∈ B, ∑ v ∈ B, 2 * x u * x v = 2 * (∑ u ∈ B, x u) ^ 2 := by
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have h4 : ∑ u ∈ B, ∑ v ∈ B, (if u = v then 4 * x u ^ 2 else 0) = 4 * ∑ u ∈ B, x u ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u hu ↦ by simp [hu]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [h2, h4, ← Finset.mul_sum]; ring

private lemma dotProduct_signlessLapMatrix_ge_aux {δ : ℕ} (hδ : 2 ≤ δ) :
    ∀ {V : Type*} [Fintype V] {H : SimpleGraph V}, InDeLimaFamily δ H →
      ∀ [DecidableEq V] [DecidableRel H.Adj] (x : V → ℝ),
        ((δ : ℝ) - 1) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ x) := by
  intro V _ H hH; induction hH with
  | @complete W _ hr =>
    intro _ _ x; rw [dotProduct_signlessLapMatrix_mulVec]
    have htop : ∑ u : W, ∑ v : W, (if (⊤ : SimpleGraph W).Adj u v then (x u + x v) ^ 2 else 0) =
        2 * ((Fintype.card W : ℝ) - 2) * (x ⬝ᵥ x) + 2 * (∑ u : W, x u) ^ 2 := by
      simpa only [Finset.card_univ, top_adj, dotProduct, sq] using
        sum_sum_ite_ne_add_sq (Finset.univ : Finset W) x
    have hcard : (δ : ℝ) + 1 ≤ Fintype.card W := by exact_mod_cast hr
    have h1 : ((δ : ℝ) - 1) * (x ⬝ᵥ x) ≤ ((Fintype.card W : ℝ) - 2) * (x ⬝ᵥ x) :=
      mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun u _ ↦ mul_self_nonneg _)
    rw [htop]; linarith [sq_nonneg (∑ u : W, x u)]
  | @iso V' W' _ _ G H' _ e ih =>
    intro _ _ x; let _ := Classical.decEq W'; let _ := Classical.decRel H'.Adj
    let y : W' → ℝ := fun w ↦ x (e w)
    have hdot_eq : y ⬝ᵥ y = x ⬝ᵥ x :=
      Fintype.sum_equiv e.toEquiv (fun w ↦ y w * y w) (fun v ↦ x v * x v) fun _ ↦ rfl
    have hquad_eq : x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x) = y ⬝ᵥ (H'.signlessLapMatrix ℝ *ᵥ y) := by
      rw [G.dotProduct_signlessLapMatrix_mulVec, H'.dotProduct_signlessLapMatrix_mulVec]
      congr 1; refine (Fintype.sum_equiv e.toEquiv _ _ fun w₁ ↦ ?_).symm
      exact Fintype.sum_equiv e.toEquiv _ _ fun w₂ ↦ by simp [y, e.map_rel_iff]
    rw [hquad_eq, ← hdot_eq]; exact ih y
  | @ksum V' W' _ _ instDec G H' hH' S₁ S₂ r k hr hk hkr hdecomp ih =>
    intro instDec' _ x; cases Subsingleton.elim instDec instDec'
    let _ := Classical.decEq W'; let _ := Classical.decRel H'.Adj
    obtain ⟨hunion, hinter_card, hS₂_card, ⟨e⟩, hS₂_top, -⟩ := hdecomp
    let C : Finset V' := S₁ ∩ S₂; let B : Finset V' := S₂ \ S₁
    have hS1B_disj : Disjoint S₁ B := Finset.disjoint_sdiff
    have hS1B_union : S₁ ∪ B = Finset.univ := hunion ▸ Finset.union_sdiff_self_eq_union
    have hCB_disj : Disjoint C B := hS1B_disj.mono_left Finset.inter_subset_left
    have hCB_union : C ∪ B = S₂ := Finset.ext fun z ↦ by simp [C, B]; tauto
    have hB_card : B.card = r - k := by
      have := (Finset.card_union_of_disjoint hCB_disj).symm.trans (congrArg Finset.card hCB_union)
      dsimp only [C] at this; omega
    let F : V' → V' → ℝ := fun u v ↦ if G.Adj u v then (x u + x v) ^ 2 else 0
    have hF_nn : ∀ u v : V', 0 ≤ F u v := fun u v ↦ by dsimp only [F]; split_ifs <;> positivity
    have hG_split : 2 * (x ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ x)) =
        (∑ u ∈ S₁, ∑ v ∈ S₁, F u v) + (∑ u ∈ S₁, ∑ v ∈ B, F u v) +
          (∑ u ∈ B, ∑ v ∈ S₁, F u v) + (∑ u ∈ B, ∑ v ∈ B, F u v) := by
      rw [G.dotProduct_signlessLapMatrix_mulVec, mul_div_cancel₀ _ two_ne_zero]
      have houter (g : V' → ℝ) : ∑ u : V', g u = (∑ u ∈ S₁, g u) + ∑ u ∈ B, g u := by
        rw [← Finset.sum_union hS1B_disj, hS1B_union]
      rw [houter (fun u ↦ ∑ v : V', F u v)]
      simp_rw [fun u ↦ houter (F u), Finset.sum_add_distrib]; ring
    have hS1_quad : 2 * ((δ : ℝ) - 1) * (∑ u ∈ S₁, x u ^ 2) ≤ ∑ u ∈ S₁, ∑ v ∈ S₁, F u v := by
      let y : W' → ℝ := fun w ↦ x (e.symm w).1; have h_ih := ih y
      have hdot_y : y ⬝ᵥ y = ∑ u ∈ S₁, x u ^ 2 :=
        (Fintype.sum_equiv e.symm.toEquiv _ _ fun w ↦ by simp [y, sq]).trans
          (Finset.sum_coe_sort S₁ fun u ↦ x u ^ 2)
      have hquad_y : 2 * (y ⬝ᵥ (H'.signlessLapMatrix ℝ *ᵥ y)) = ∑ u ∈ S₁, ∑ v ∈ S₁, F u v := by
        rw [H'.dotProduct_signlessLapMatrix_mulVec, mul_div_cancel₀ _ two_ne_zero]
        refine (Fintype.sum_equiv e.symm.toEquiv _ (fun a : S₁ ↦ ∑ b : S₁, F a.1 b.1)
          fun w₁ ↦ ?_).trans ?_
        · refine Fintype.sum_equiv e.symm.toEquiv _ (fun b : S₁ ↦ F (e.symm w₁).1 b.1)
            fun w₂ ↦ ?_
          have hadj : H'.Adj w₁ w₂ ↔ G.Adj (e.symm w₁).1 (e.symm w₂).1 := by
            simpa only [induce_adj] using (e.symm.map_rel_iff (a := w₁) (b := w₂)).symm
          simp [y, F, hadj]
        · exact (Finset.sum_coe_sort S₁ (fun u ↦ ∑ b : S₁, F u b.1)).trans
            (Finset.sum_congr rfl fun u _ ↦ Finset.sum_coe_sort S₁ fun v ↦ F u v)
      rw [hdot_y] at h_ih; linarith
    have hS2_adj {u v : V'} (hu : u ∈ S₂) (hv : v ∈ S₂) (huv : u ≠ v) : G.Adj u v :=
      show (G.induce (S₂ : Set V')).Adj ⟨u, hu⟩ ⟨v, hv⟩ by
        rw [hS₂_top, top_adj]; exact fun h ↦ huv (congrArg Subtype.val h)
    let SC := ∑ c ∈ C, x c; let QC := ∑ c ∈ C, x c ^ 2
    let SB := ∑ b ∈ B, x b; let QB := ∑ b ∈ B, x b ^ 2
    have hCB_sum : ∑ c ∈ C, ∑ b ∈ B, (x c + x b) ^ 2 ≤ ∑ u ∈ S₁, ∑ v ∈ B, F u v := by
      have heq : ∑ c ∈ C, ∑ b ∈ B, (x c + x b) ^ 2 = ∑ c ∈ C, ∑ b ∈ B, F c b :=
        Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun b hb ↦ by
          simp [F, hS2_adj (Finset.mem_inter.mp hc).2 (Finset.mem_sdiff.mp hb).1
            (fun h ↦ Finset.disjoint_left.mp hCB_disj hc (h ▸ hb))]
      rw [heq]; exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
        fun u _ _ ↦ Finset.sum_nonneg fun v _ ↦ hF_nn u v
    have hBC_sum : ∑ c ∈ C, ∑ b ∈ B, (x c + x b) ^ 2 ≤ ∑ u ∈ B, ∑ v ∈ S₁, F u v :=
      (by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by simp only [F, G.adj_comm, add_comm] :
        ∑ u ∈ S₁, ∑ v ∈ B, F u v = ∑ u ∈ B, ∑ v ∈ S₁, F u v) ▸ hCB_sum
    have hBB_sum : ∑ u ∈ B, ∑ v ∈ B, F u v = 2 * ((B.card : ℝ) - 2) * QB + 2 * SB ^ 2 := by
      rw [← sum_sum_ite_ne_add_sq B x]
      exact Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ by
        by_cases huv : u = v; · simp [F, huv]
        simp [F, huv, hS2_adj (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hv).1 huv]
    have hCB_eval : ∑ c ∈ C, ∑ b ∈ B, (x c + x b) ^ 2 =
        (B.card : ℝ) * QC + 2 * SC * SB + (C.card : ℝ) * QB := by
      simp_rw [add_sq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ c ∈ C, ∑ b ∈ B, 2 * x c * x b = 2 * SC * SB := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; dsimp only [SC, SB]
      rw [← Finset.mul_sum, h2]
    have hdot_split : x ⬝ᵥ x = ∑ u ∈ S₁, x u ^ 2 + QB := by
      rw [dotProduct]; simp_rw [← sq]; rw [← hS1B_union, Finset.sum_union hS1B_disj]
    have hB_cast : (B.card : ℝ) = (r : ℝ) - (k : ℝ) := by rw [hB_card, Nat.cast_sub hkr]
    have hC_cast : (C.card : ℝ) = (k : ℝ) := by dsimp only [C]; rw [hinter_card]
    have hrem : 0 ≤ ((r : ℝ) - (k : ℝ)) * QC + 2 * SC * SB + SB ^ 2 +
        ((r : ℝ) - (δ : ℝ) - 1) * QB := by
      have hr1 : (δ : ℝ) + 1 ≤ r := by exact_mod_cast hr
      have hrδ : (0 : ℝ) ≤ (r : ℝ) - (δ : ℝ) - 1 := by linarith
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hC0 : C = ∅ := Finset.card_eq_zero.mp (by dsimp only [C]; exact hinter_card)
        simp only [SC, QC, hC0, Finset.sum_empty]
        nlinarith [sq_nonneg SB, (Finset.sum_nonneg fun b _ ↦ sq_nonneg (x b) : 0 ≤ QB)]
      · have hk_pos_R : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
        have hkr_R : (k : ℝ) < r := by exact_mod_cast (by omega : k < r)
        have h2kr_R : 2 * (k : ℝ) + (δ : ℝ) + 1 ≤ 2 * (r : ℝ) := by
          exact_mod_cast (by omega : 2 * k + δ + 1 ≤ 2 * r)
        have h2kr : 0 ≤ 2 * (r : ℝ) - 2 * (k : ℝ) - (δ : ℝ) - 1 := by linarith
        have hCS_C : SC ^ 2 ≤ (k : ℝ) * QC := by
          simpa [SC, QC, hC_cast] using sq_sum_le_card_mul_sum_sq (s := C) (f := x)
        have hCS_B : SB ^ 2 ≤ ((r : ℝ) - (k : ℝ)) * QB := by
          simpa [SB, QB, hB_cast] using sq_sum_le_card_mul_sum_sq (s := B) (f := x)
        have hpoly : ((k : ℝ) * ((r : ℝ) - (k : ℝ))) * (((r : ℝ) - (k : ℝ)) * QC +
              2 * SC * SB + SB ^ 2 + ((r : ℝ) - (δ : ℝ) - 1) * QB) =
            (((r : ℝ) - (k : ℝ)) * SC + (k : ℝ) * SB) ^ 2 +
              (k : ℝ) * (2 * (r : ℝ) - 2 * (k : ℝ) - (δ : ℝ) - 1) * SB ^ 2 +
              ((r : ℝ) - (k : ℝ)) ^ 2 * ((k : ℝ) * QC - SC ^ 2) +
              (k : ℝ) * ((r : ℝ) - (δ : ℝ) - 1) * (((r : ℝ) - (k : ℝ)) * QB - SB ^ 2) := by ring
        refine nonneg_of_mul_nonneg_right ?_
          (mul_pos hk_pos_R (by linarith : (0 : ℝ) < (r : ℝ) - k))
        rw [hpoly]
        linarith [sq_nonneg (((r : ℝ) - (k : ℝ)) * SC + (k : ℝ) * SB),
          mul_nonneg (mul_nonneg hk_pos_R.le h2kr) (sq_nonneg SB),
          mul_nonneg (sq_nonneg ((r : ℝ) - (k : ℝ))) (sub_nonneg.mpr hCS_C),
          mul_nonneg (mul_nonneg hk_pos_R.le hrδ) (sub_nonneg.mpr hCS_B)]
    rw [hCB_eval, hB_cast, hC_cast] at hCB_sum hBC_sum; rw [hB_cast] at hBB_sum
    have halg : 2 * (((r : ℝ) - (k : ℝ)) * QC + 2 * SC * SB + (k : ℝ) * QB) +
          (2 * ((r : ℝ) - (k : ℝ) - 2) * QB + 2 * SB ^ 2) - 2 * ((δ : ℝ) - 1) * QB =
        2 * (((r : ℝ) - (k : ℝ)) * QC + 2 * SC * SB + SB ^ 2 +
          ((r : ℝ) - (δ : ℝ) - 1) * QB) := by ring
    rw [hdot_split, mul_add]; linarith

/-- De Lima et al. quadratic-form inequality: for every graph `H` in `InDeLimaFamily δ` with
`2 ≤ δ`, `((δ : ℝ) - 1) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ x)`. -/
theorem dotProduct_signlessLapMatrix_ge_of_inDeLimaFamily {δ : ℕ} (hδ : 2 ≤ δ)
    {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : InDeLimaFamily δ H) (x : V → ℝ) :
    ((δ : ℝ) - 1) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ x) :=
  dotProduct_signlessLapMatrix_ge_aux hδ hH x

/-- If `2 ≤ δ`, `X` contains a spanning subgraph `H` in `InDeLimaFamily δ`, and `X` has two
distinct vertices `u ≠ v` of degree `δ` sharing the same closed neighborhood, then
`X.minSignlessLapEigenvalue = (δ : ℝ) - 1`. -/
theorem minSignlessLapEigenvalue_eq_sub_one_of_inDeLimaFamily {δ : ℕ} (hδ : 2 ≤ δ)
    {V : Type*} [Fintype V] {H X : SimpleGraph V} [DecidableRel X.Adj]
    (hH : InDeLimaFamily δ H) (hHX : H ≤ X)
    (htwins : ∃ u v : V, u ≠ v ∧ X.degree u = δ ∧ X.degree v = δ ∧
      insert u (X.neighborSet u) = insert v (X.neighborSet v)) :
    X.minSignlessLapEigenvalue = (δ : ℝ) - 1 := by
  classical
  obtain ⟨u, v, huv, hdu, hdv, hN⟩ := htwins; have hne : Nonempty V := ⟨u⟩
  refine le_antisymm ?_ ?_
  · have huv_adj : X.Adj u v :=
      ((hN ▸ Set.mem_insert u (X.neighborSet u)).resolve_left huv).symm
    have hN_other : ∀ w : V, w ≠ u → w ≠ v → (X.Adj w u ↔ X.Adj w v) := fun w hwu hwv ↦ by
      simpa [X.adj_comm, Set.mem_insert_iff, hwu, hwv] using congrArg (w ∈ ·) hN
    let y : V → ℝ := Pi.single u 1 - Pi.single v 1
    have hy_ne : y ≠ 0 := fun h0 ↦ by have hyu := congrFun h0 u; simp [y, huv] at hyu
    have hy_eig : X.signlessLapMatrix ℝ *ᵥ y = ((δ : ℝ) - 1) • y := by
      ext w; rw [X.signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      simp only [y, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply, Finset.sum_ite_eq',
        mem_neighborFinset]
      by_cases hwu : w = u; · subst hwu; simp [huv, huv_adj, hdu]; ring
      by_cases hwv : w = v; · subst hwv; simp [huv.symm, huv_adj.symm, hdv]; ring
      simp [hwu, hwv, hN_other w hwu hwv]
    exact X.minSignlessLapEigenvalue_le_of_eigenvector hy_ne hy_eig
  · refine le_minSignlessLapEigenvalue_of_dotProduct_mulVec fun x ↦
      (dotProduct_signlessLapMatrix_ge_of_inDeLimaFamily hδ hH x).trans ?_
    rw [H.dotProduct_signlessLapMatrix_mulVec, X.dotProduct_signlessLapMatrix_mulVec]
    refine div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) two_pos.le
    split_ifs with h1 h2 h2 <;>
      [exact le_rfl; exact absurd (hHX h1) h2; exact sq_nonneg _; exact le_rfl]

end DeLimaSmallQ

private lemma isBlock_eq_univ_of_forall_not_isCutVertex {V : Type*} {G : SimpleGraph V}
    {B : Set V} (hconn : G.Connected) (hno : ∀ v, ¬ G.IsCutVertex v) (hB : G.IsBlock B) :
    B = Set.univ := by
  have e := G.induceUnivIso
  exact hB.eq_of_subset (e.connected_iff.mpr hconn)
    (fun v hv ↦ hno (e v) (e.isCutVertex_iff.mpr hv)) (Set.subset_univ B)

private lemma not_isCutVertex_of_preconnected_induce_compl {V : Type*} {G : SimpleGraph V} {v : V}
    (h : (G.induce ({v}ᶜ : Set V)).Preconnected) : ¬ G.IsCutVertex v := by
  intro hv
  obtain ⟨x, y, hxv, hyv, -, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hv
  obtain ⟨p⟩ := h ⟨x, hxv⟩ ⟨y, hyv⟩
  have hmem : v ∈ (p.map (Embedding.induce ({v}ᶜ : Set V)).toHom).support :=
    hall (p.map (Embedding.induce ({v}ᶜ : Set V)).toHom)
  rw [Walk.support_map, List.mem_map] at hmem
  obtain ⟨z, -, hz⟩ := hmem
  exact z.property hz

private lemma isBlock_eq_of_inter_nontrivial {V : Type*} {G : SimpleGraph V} {B C : Set V}
    (hB : G.IsBlock B) (hC : G.IsBlock C) (hnt : (B ∩ C).Nontrivial) : B = C := by
  by_contra hne
  exact hnt.not_subsingleton (hB.inter_subsingleton hC hne)

private lemma isBlock_nontrivial_of_connected {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    {B : Set V} (hB : G.IsBlock B) (hconn : G.Connected) : B.Nontrivial := by
  obtain ⟨v, hvB⟩ := hB.nonempty
  refine hB.nontrivial_of_not_isIsolated hvB fun hiso ↦ ?_
  obtain ⟨w, hwv⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v w
  exact hiso p.snd (p.adj_snd (Walk.not_nil_of_ne hwv.symm))

/-! ### 2. Block Structure Tree of a Restricted Graph -/

section BlockStructureTree

private lemma isBridge_of_forall_adj_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    (hadj : G.Adj u v) (huniq : ∀ w : V, G.Adj v w → w = u) : G.IsBridge s(u, v) := by
  refine isBridge_iff.mpr fun ⟨w⟩ ↦ hadj.ne ?_
  have hnil : ∀ {x : V} (q : (G.deleteEdges {s(u, v)}).Walk v x), x = v
    | _, .nil => rfl
    | _, .cons h _ => let ⟨h1, h2⟩ := deleteEdges_adj.mp h
      (h2 (by rw [huniq _ h1, Sym2.eq_swap]; exact Set.mem_singleton _)).elim
  exact hnil w.reverse

private lemma one_le_encard_cutSet_of_nonempty_cutVertex {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hne : Nonempty G.CutVertex)
    (B : G.BlockVertex) : 1 ≤ ({v : V | G.IsCutVertex v ∧ v ∈ B.1}).encard := by
  obtain ⟨c₀⟩ := hne; obtain ⟨p⟩ := (blockCutGraph_connected_iff.mpr hconn) (.inl B) (.inr c₀)
  cases p with | @cons _ y _ hadj _ =>
    rcases y with B' | c; · simp at hadj
    exact Set.one_le_encard_iff_nonempty.mpr
      ⟨c.1, c.2, (G.blockCutGraph_adj_block_cutVertex B c).mp hadj⟩

private lemma encard_cutSet_ne_zero_of_nonempty_cutVertex {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hne : Nonempty G.CutVertex)
    (B : G.BlockVertex) : ({v : V | G.IsCutVertex v ∧ v ∈ B.1}).encard ≠ 0 := fun h0 ↦
  absurd (h0 ▸ one_le_encard_cutSet_of_nonempty_cutVertex hconn hne B) (by simp)

private lemma reachable_blockStructureGraph_inl {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (c₁ c₂ : G.CutVertex) :
    (blockStructureGraph G).Reachable (.inl c₁) (.inl c₂) := by
  classical
  have hlen : ∀ (n : ℕ) (a b : G.CutVertex) (p : G.blockCutGraph.Walk (.inr a) (.inr b)),
      p.length ≤ n → (blockStructureGraph G).Reachable (.inl a) (.inl b) := by
    intro n; induction n with
    | zero => intro a b p hp; exact (Sum.inr.inj (Walk.eq_of_length_eq_zero (p := p)
        (Nat.eq_zero_of_le_zero hp))) ▸ .refl _
    | succ n ih =>
      intro a b p hp; cases p with | nil => exact .refl _ | @cons _ z _ h1 q =>
        rcases z with B | c
        · cases q with | @cons _ w _ h2 q' =>
            rcases w with B' | c'; · simp at h2
            have hreach := ih c' b q' (by simp only [Walk.length_cons] at hp; omega)
            exact if h : a = c' then h ▸ hreach else
              (show (blockStructureGraph G).Adj (.inl a) (.inl c') from
                ⟨h, B, (G.blockCutGraph_adj_cutVertex_block a B).mp h1,
                  (G.blockCutGraph_adj_block_cutVertex B c').mp h2⟩).reachable.trans hreach
        · simp at h1
  obtain ⟨p⟩ := (blockCutGraph_connected_iff.mpr hconn) (.inr c₁) (.inr c₂)
  exact hlen p.length c₁ c₂ p le_rfl

private lemma blockStructureGraph_isBridge_inl_inl {V : Type*} [Finite V] {G : SimpleGraph V}
    (hres : IsRestrictedGraph G) (hne : Nonempty G.CutVertex) {c₁ c₂ : G.CutVertex}
    (h12 : c₁ ≠ c₂) (B : G.BlockVertex) (hc₁B : (c₁ : V) ∈ B.1) (hc₂B : (c₂ : V) ∈ B.1) :
    (blockStructureGraph G).IsBridge s(.inl c₁, .inl c₂) := by
  classical
  have htree : G.blockCutGraph.IsTree := blockCutGraph_isTree_iff.mpr hres.1.connected
  let e₀ : Sym2 G.BlockCutVertex := s(.inr c₁, .inl B)
  have he₀_bridge := isAcyclic_iff_forall_adj_isBridge.mp htree.isAcyclic
    ((G.blockCutGraph_adj_cutVertex_block c₁ B).mpr hc₁B)
  let toBC : BlockStructureVertex G → G.BlockCutVertex
    | .inl c => .inr c | .inr (.inl B') => .inl B'.1 | .inr (.inr _) => .inr hne.some
  have hB_cut_eq {c : G.CutVertex} (hcB : (c : V) ∈ B.1) : c = c₁ ∨ c = c₂ := by
    by_contra! hnot
    have h3 : (3 : ℕ∞) ≤ 2 := (Set.encard_eq_three.mpr ⟨c₁.1, c₂.1, c.1,
      fun h ↦ h12 (Subtype.ext h), fun h ↦ hnot.1 (Subtype.ext h.symm),
      fun h ↦ hnot.2 (Subtype.ext h.symm), rfl⟩) ▸ (Set.encard_le_encard
        (show ({c₁.1, c₂.1, c.1} : Set V) ⊆ {v | G.IsCutVertex v ∧ v ∈ B.1} from by
          rintro v (rfl | rfl | rfl) <;>
            first | exact ⟨c₁.2, hc₁B⟩ | exact ⟨c₂.2, hc₂B⟩ | exact ⟨c.2, hcB⟩)).trans
      (hres.2 B.1 B.2)
    norm_num at h3
  have hB_encard2 : (2 : ℕ∞) ≤ ({v : V | G.IsCutVertex v ∧ v ∈ B.1}).encard :=
    (Set.encard_pair fun h ↦ h12 (Subtype.ext h)) ▸ Set.encard_le_encard
      (show ({c₁.1, c₂.1} : Set V) ⊆ {v | G.IsCutVertex v ∧ v ∈ B.1} from by
        rintro v (rfl | rfl) <;> first | exact ⟨c₁.2, hc₁B⟩ | exact ⟨c₂.2, hc₂B⟩)
  have he₀_adj {B' : G.BlockVertex} {c : G.CutVertex} (hB' : B' ≠ B) (hcB' : (c : V) ∈ B'.1) :
      (G.blockCutGraph.deleteEdges {e₀}).Adj (.inr c) (.inl B') :=
    deleteEdges_adj.mpr ⟨(G.blockCutGraph_adj_cutVertex_block c B').mpr hcB', by simp [e₀, hB']⟩
  let e_bs : Sym2 (BlockStructureVertex G) := s(.inl c₁, .inl c₂)
  have hno0 := encard_cutSet_ne_zero_of_nonempty_cutVertex hres.1.connected hne
  have hstep {x y : BlockStructureVertex G}
      (hxy : ((blockStructureGraph G).deleteEdges {e_bs}).Adj x y) :
      (G.blockCutGraph.deleteEdges {e₀}).Reachable (toBC x) (toBC y) := by
    rw [deleteEdges_adj] at hxy
    rcases x with cₐ | Bₐ | Bₐ <;> rcases y with c_b | B_b | B_b
    · obtain ⟨hcab, B', hcₐB', hc_bB'⟩ := hxy.1
      have hB'B : B' ≠ B := by
        rintro rfl; rcases hB_cut_eq hcₐB' with rfl | rfl <;>
          rcases hB_cut_eq hc_bB' with rfl | rfl <;>
          first | exact hcab rfl | exact hxy.2 rfl | exact hxy.2 Sym2.eq_swap
      exact (he₀_adj hB'B hcₐB').reachable.trans (he₀_adj hB'B hc_bB').symm.reachable
    · exact (he₀_adj (fun h ↦ absurd (hB_encard2.trans (h ▸ B_b.2)) (by norm_num))
        hxy.1).reachable
    · exact False.elim (hno0 _ B_b.2)
    · exact (he₀_adj (fun h ↦ absurd (hB_encard2.trans (h ▸ Bₐ.2)) (by norm_num))
        hxy.1).symm.reachable
    all_goals exact False.elim (by first | exact hxy.1 | exact hno0 _ Bₐ.2 | exact hno0 _ B_b.2)
  rw [isBridge_iff]; rintro ⟨p⟩
  have hwalk {x y} (q : ((blockStructureGraph G).deleteEdges {e_bs}).Walk x y) :
      (G.blockCutGraph.deleteEdges {e₀}).Reachable (toBC x) (toBC y) := by
    induction q with | nil => exact .refl _ | cons h _ ih => exact (hstep h).trans ih
  have h2B : (G.blockCutGraph.deleteEdges {e₀}).Adj (.inr c₂) (.inl B) :=
    deleteEdges_adj.mpr ⟨(G.blockCutGraph_adj_cutVertex_block c₂ B).mpr hc₂B,
      by simp [e₀, h12.symm]⟩
  exact isBridge_iff.mp he₀_bridge ((hwalk p).trans h2B.reachable)

/-- For every finite restricted graph `G`, its block structure graph is a tree. -/
theorem blockStructureGraph_isTree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsRestrictedGraph G) : (blockStructureGraph G).IsTree := by
  have hconn := hG.1.connected
  rcases isEmpty_or_nonempty G.CutVertex with hno | hne
  · obtain ⟨v₀⟩ := hconn.nonempty; obtain ⟨B₀set, hB₀, -⟩ := G.exists_isBlock_mem v₀
    let B₀ : G.BlockVertex := ⟨B₀set, hB₀⟩
    have hB_uniq (B : G.BlockVertex) : B = B₀ := Subtype.ext (by
      have hnot : ∀ v, ¬ G.IsCutVertex v := fun v hv ↦ hno.false ⟨v, hv⟩
      exact (isBlock_eq_univ_of_forall_not_isCutVertex hconn hnot B.2).trans
        (isBlock_eq_univ_of_forall_not_isCutVertex hconn hnot B₀.2).symm)
    have hB0_enc : ({v : V | G.IsCutVertex v ∧ v ∈ B₀.1}).encard = 0 :=
      Set.encard_eq_zero.mpr (Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hno.false ⟨v, hv.1⟩)
    let x₀ : BlockStructureVertex G := .inr (.inl ⟨B₀, by simp [hB0_enc]⟩)
    let x₁ : BlockStructureVertex G := .inr (.inr ⟨B₀, hB0_enc⟩)
    have hcases : ∀ z : BlockStructureVertex G, z = x₀ ∨ z = x₁
      | .inl c => (hno.false c).elim
      | .inr (.inl B) => Or.inl (congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (hB_uniq B.1)))
      | .inr (.inr B) => Or.inr (congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (hB_uniq B.1)))
    have hstar : blockStructureGraph G = starGraph x₀ := by
      ext u v; rw [starGraph_adj]
      rcases hcases u with rfl | rfl <;> rcases hcases v with rfl | rfl <;> simp [x₀, x₁]
    exact hstar ▸ (isStarGraph_starGraph x₀).isTree
  · have hno0 := encard_cutSet_ne_zero_of_nonempty_cutVertex hconn hne
    have hreach_inl : ∀ x : BlockStructureVertex G,
        ∃ c : G.CutVertex, (blockStructureGraph G).Reachable x (.inl c)
      | .inl c => ⟨c, .refl _⟩
      | .inr (.inl B) =>
        let ⟨v, hv, hvB⟩ := Set.one_le_encard_iff_nonempty.mp
          (one_le_encard_cutSet_of_nonempty_cutVertex hconn hne B.1)
        ⟨⟨v, hv⟩, Adj.reachable (G := blockStructureGraph G) hvB⟩
      | .inr (.inr B) => False.elim (hno0 _ B.2)
    refine ⟨⟨fun x y ↦ let ⟨cx, hx⟩ := hreach_inl x; let ⟨cy, hy⟩ := hreach_inl y
      hx.trans ((reachable_blockStructureGraph_inl hconn cx cy).trans hy.symm)⟩, ?_⟩
    rw [isAcyclic_iff_forall_adj_isBridge]
    have hleaf_bridge {c : G.CutVertex} {B}
        (hadj : (blockStructureGraph G).Adj (.inl c) (.inr (.inl B))) :
        (blockStructureGraph G).IsBridge s(.inl c, .inr (.inl B)) :=
      isBridge_of_forall_adj_eq hadj fun z hz ↦ by
        rcases z with c' | B' | B'
        · have hsub : ({c.1, c'.1} : Set V) ⊆ {v : V | G.IsCutVertex v ∧ v ∈ B.1.1} := by
            rintro v (rfl | rfl) <;> first | exact ⟨c.2, hadj⟩ | exact ⟨c'.2, hz⟩
          by_contra hne_c
          have hle := (Set.encard_le_encard hsub).trans B.2
          rw [Set.encard_pair fun h ↦ hne_c (congrArg Sum.inl (Subtype.ext h.symm))] at hle
          norm_num at hle
        · exact False.elim hz
        · exact False.elim (hno0 _ B'.2)
    rintro (c₁ | B₁ | B₁) (c₂ | B₂ | B₂) hadj
    · exact blockStructureGraph_isBridge_inl_inl hG hne hadj.1 _ hadj.2.choose_spec.1
        hadj.2.choose_spec.2
    · exact hleaf_bridge hadj
    · exact False.elim (hno0 _ B₂.2)
    · rw [Sym2.eq_swap]; exact hleaf_bridge hadj.symm
    all_goals exact False.elim (by first | exact hadj | exact hno0 _ B₁.2 | exact hno0 _ B₂.2)

end BlockStructureTree

/-! ### 3. Star Block Structure, De Lima Membership, and Restricted-Graph Classification -/

section RestrictedTheorem

private lemma three_le_card_of_isCutVertex {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    (hv : G.IsCutVertex v) : 3 ≤ Fintype.card V := by
  classical
  obtain ⟨u, w, huv, hwv, -, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hv
  have huw : u ≠ w := by rintro rfl; simpa [huv.symm] using hall (Walk.nil : G.Walk u u)
  simpa [Finset.card_insert_of_notMem, huw, huv, hwv] using
    Finset.card_le_univ ({u, w, v} : Finset V)

private lemma eq_of_isUniversal_of_isCutVertex' {V : Type*} {G : SimpleGraph V} {u v : V}
    (hu : G.IsUniversal u) (hv : G.IsCutVertex v) : v = u := by
  by_contra hvu
  obtain ⟨x, y, hxv, hyv, -, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hv
  rcases eq_or_ne x y with rfl | hxy; · simpa [hxv.symm] using hall .nil
  rcases eq_or_ne x u with rfl | hxu; · simpa [hvu, hyv.symm] using hall (hu hxy).toWalk
  rcases eq_or_ne y u with rfl | hyu
  · simpa [hxv.symm, hvu] using hall (hu hxu.symm).symm.toWalk
  · simpa [hxv.symm, hvu, hyv.symm] using
      hall (.cons (hu hxu.symm).symm (.cons (hu hyu.symm) .nil))

private lemma degree_of_isUniversal {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} (hv : G.IsUniversal v) : G.degree v = Fintype.card V - 1 := by
  classical
  have hN : G.neighborFinset v = Finset.univ.erase v := by
    ext t; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.ne.symm, fun h ↦ hv h.symm⟩
  rw [← card_neighborFinset_eq_degree, hN, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]

private lemma exists_isCutVertex_of_three_le_card_blockVertex {V : Type*}
    {G : SimpleGraph V} [Fintype G.BlockVertex] (hconn : G.Connected)
    (hk : 3 ≤ Fintype.card G.BlockVertex) : Nontrivial V ∧ ∃ v₀ : V, G.IsCutVertex v₀ := by
  have hnt : Nontrivial V := by
    by_contra! hsub
    have h1 := Fintype.card_le_one_iff.mpr fun A B : G.BlockVertex ↦ Subtype.ext (Set.ext fun x ↦
      ⟨fun _ ↦ Subsingleton.elim x B.2.nonempty.some ▸ B.2.nonempty.some_mem,
       fun _ ↦ Subsingleton.elim x A.2.nonempty.some ▸ A.2.nonempty.some_mem⟩)
    omega
  refine ⟨hnt, ?_⟩; by_contra! hno
  have h1 := Fintype.card_le_one_iff.mpr fun A B : G.BlockVertex ↦ Subtype.ext
    ((isBlock_eq_univ_of_forall_not_isCutVertex hconn hno A.2).trans
      (isBlock_eq_univ_of_forall_not_isCutVertex hconn hno B.2).symm)
  omega

private lemma mem_block_of_isUniversal {V : Type*} {G : SimpleGraph V}
    {v₀ : V} (huniv : G.IsUniversal v₀) {B : Set V} (hB : G.IsBlock B) : v₀ ∈ B := by
  by_contra hv₀B; let C : Set V := insert v₀ B
  have hconnC : (G.induce C).Connected := .of_isUniversal (v := ⟨v₀, Set.mem_insert v₀ B⟩)
    fun ⟨_, _⟩ hyne ↦ huniv fun h ↦ hyne (Subtype.ext h)
  have hcutC : ∀ w : C, ¬ (G.induce C).IsCutVertex w := by
    rintro ⟨w, hwC⟩; by_cases hwv : w = v₀
    · have hBiso : G.induce B ≃g (G.induce C).induce ({⟨w, hwC⟩}ᶜ : Set C) :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, Set.mem_insert_of_mem _ hx⟩,
            fun h ↦ hv₀B (hwv ▸ Subtype.mk.inj h ▸ hx)⟩
          invFun := fun ⟨⟨x, hxC⟩, hxne⟩ ↦ ⟨x, (Set.mem_insert_iff.mp hxC).resolve_left
            fun h ↦ hxne (Subtype.ext (h.trans hwv.symm))⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      exact not_isCutVertex_of_preconnected_induce_compl
        (hBiso.connected_iff.mp hB.connected).preconnected
    · exact not_isCutVertex_of_preconnected_induce_compl (Connected.preconnected
        (.of_isUniversal (v := ⟨⟨v₀, Set.mem_insert v₀ B⟩, fun h ↦ hwv (Subtype.mk.inj h).symm⟩)
          fun ⟨⟨_, _⟩, _⟩ hne' ↦ huniv fun h ↦ hne' (Subtype.ext (Subtype.ext h))))
  exact hv₀B ((hB.eq_of_subset hconnC hcutC (Set.subset_insert v₀ B)) ▸ Set.mem_insert v₀ B)

private lemma unique_cutVertex_of_blockStructure_star {V : Type*} [Finite V] {G : SimpleGraph V}
    {c₀ : G.CutVertex} (hstar : blockStructureGraph G = starGraph (.inl c₀))
    (c : G.CutVertex) : c = c₀ := by
  by_contra hc_ne; obtain ⟨B₁, B₂, hB₁, hB₂, hB12, hcB₁, hcB₂⟩ := c.2.exists_isBlock_ne
  have hmem0 {B : Set V} (hB : G.IsBlock B) (hcB : (c : V) ∈ B) : (c₀ : V) ∈ B := by
    by_cases henc : ({v : V | G.IsCutVertex v ∧ v ∈ B}).encard ≤ 1
    · have hadj : (blockStructureGraph G).Adj (.inl c) (.inr (.inl ⟨⟨B, hB⟩, henc⟩)) := hcB
      rw [hstar, starGraph_adj] at hadj; cases hadj.2.resolve_left fun h ↦ hc_ne (Sum.inl.inj h)
    · obtain ⟨v, ⟨hv, hvB⟩, hvc⟩ : ({v : V | G.IsCutVertex v ∧ v ∈ B} \ {c.1}).Nonempty := by
        by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
        exact henc ((Set.encard_le_encard hempty).trans (by simp))
      have hadj : (blockStructureGraph G).Adj (.inl c) (.inl ⟨v, hv⟩) :=
        ⟨fun h ↦ hvc (congrArg Subtype.val h.symm), ⟨B, hB⟩, hcB, hvB⟩
      rw [hstar, starGraph_adj] at hadj
      obtain rfl : (⟨v, hv⟩ : G.CutVertex) = c₀ :=
        Sum.inl.inj (hadj.2.resolve_left fun h ↦ hc_ne (Sum.inl.inj h))
      exact hvB
  exact hB12 (isBlock_eq_of_inter_nontrivial hB₁ hB₂
    ⟨c.1, ⟨hcB₁, hcB₂⟩, c₀.1, ⟨hmem0 hB₁ hcB₁, hmem0 hB₂ hcB₂⟩, fun h ↦ hc_ne (Subtype.ext h)⟩)

private lemma isStarGraph_blockStructureGraph_of_unique_cutVertex {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) {v₀ : V} (hv₀ : G.IsCutVertex v₀)
    (huniv : G.IsUniversal v₀) : IsStarGraph (blockStructureGraph G) := by
  let c₀ : G.CutVertex := ⟨v₀, hv₀⟩
  have hno0 := encard_cutSet_ne_zero_of_nonempty_cutVertex hconn ⟨c₀⟩
  have hc_uniq (c : G.CutVertex) : c = c₀ :=
    Subtype.ext (eq_of_isUniversal_of_isCutVertex' huniv c.2)
  have hv0_all {P : G.BlockVertex → Prop} (B : Subtype P) : v₀ ∈ B.1.1 :=
    mem_block_of_isUniversal huniv B.1.2
  refine ⟨.inl c₀, ?_⟩; ext x y; rw [starGraph_adj]
  rcases x with c₁ | B₁ | B₁ <;> rcases y with c₂ | B₂ | B₂ <;> first
    | exact (hno0 _ B₁.2).elim | exact (hno0 _ B₂.2).elim
    | (simp [hc_uniq, c₀, hv0_all]; done) | exact ⟨False.elim, fun h ↦ by simp at h⟩

private lemma isStarGraph_blockStructureGraph_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    [Fintype G.BlockVertex] (hres : IsRestrictedGraph G) (hk : 3 ≤ Fintype.card G.BlockVertex) :
    IsStarGraph (blockStructureGraph G) ↔ ∃ v₀ : V, G.IsCutVertex v₀ ∧ G.IsUniversal v₀ := by
  have hconn := hres.1.connected
  obtain ⟨-, v_cut, hv_cut⟩ := exists_isCutVertex_of_three_le_card_blockVertex hconn hk
  have hno0 := encard_cutSet_ne_zero_of_nonempty_cutVertex hconn ⟨⟨v_cut, hv_cut⟩⟩
  constructor
  · rintro ⟨r, hr⟩; rcases r with c₀ | B₀ | B₀
    · have hc0_all (B : G.BlockVertex) : (c₀ : V) ∈ B.1 := by
        obtain ⟨v, hv, hvB⟩ := Set.one_le_encard_iff_nonempty.mp
          (one_le_encard_cutSet_of_nonempty_cutVertex hconn ⟨⟨v_cut, hv_cut⟩⟩ B)
        exact (congrArg Subtype.val (unique_cutVertex_of_blockStructure_star hr ⟨v, hv⟩)) ▸ hvB
      refine ⟨c₀.1, c₀.2, fun x hxc ↦ ?_⟩
      obtain ⟨Bx, hBx, hxB⟩ := G.exists_isBlock_mem x
      exact hres.1.isClique_of_isBlock hBx (hc0_all ⟨Bx, hBx⟩) hxB hxc
    · obtain ⟨B₁, B₂, hB12, hL₁, hL₂⟩ := exists_two_isLeafBlock_of_isCutVertex hconn hv_cut
      have hL_enc {B : Set V} (hL : IsLeafBlock G B) :
          ({v : V | G.IsCutVertex v ∧ v ∈ B}).encard ≤ 1 := by
        obtain ⟨c, hc, huniq⟩ := hL.existsUnique_cutVertex
        rw [show {v : V | G.IsCutVertex v ∧ v ∈ B} = {c} from
          Set.ext fun v ↦ ⟨huniq v, fun hv ↦ hv ▸ hc⟩, Set.encard_singleton]
      let x₁ : BlockStructureVertex G := .inr (.inl ⟨⟨B₁, hL₁.isBlock⟩, hL_enc hL₁⟩)
      let x₂ : BlockStructureVertex G := .inr (.inl ⟨⟨B₂, hL₂.isBlock⟩, hL_enc hL₂⟩)
      have hne12 : x₁ ≠ x₂ := fun h ↦
        hB12 (congrArg (fun z ↦ z.1.1) (Sum.inl.inj (Sum.inr.inj h)))
      by_cases h1 : x₁ = .inr (.inl B₀)
      · exact False.elim (show (blockStructureGraph G).Adj (.inr (.inl B₀)) x₂ from
          hr ▸ starGraph_adj.mpr ⟨h1 ▸ hne12, Or.inl rfl⟩)
      · exact False.elim (show (blockStructureGraph G).Adj (.inr (.inl B₀)) x₁ from
          hr ▸ starGraph_adj.mpr ⟨Ne.symm h1, Or.inl rfl⟩)
    · exact False.elim (hno0 _ B₀.2)
  · rintro ⟨v₀, hv₀, huniv⟩
    exact isStarGraph_blockStructureGraph_of_unique_cutVertex hconn hv₀ huniv

private lemma mem_block_of_adj_non_cut {V : Type*} [Finite V] {G : SimpleGraph V}
    {v₀ : V} (huniv : G.IsUniversal v₀) {B : Set V} (hB : G.IsBlock B)
    {x y : V} (hxB : x ∈ B) (hxv₀ : x ≠ v₀) (hxy : G.Adj x y) : y ∈ B := by
  obtain ⟨C, hC, hxyC⟩ := hxy.exists_isBlock_superset_pair
  exact (isBlock_eq_of_inter_nontrivial hB hC ⟨v₀, ⟨mem_block_of_isUniversal huniv hB,
    mem_block_of_isUniversal huniv hC⟩, x, ⟨hxB, hxyC (by simp)⟩, hxv₀.symm⟩) ▸ hxyC (by simp)

private lemma card_block_ge_minDegree_add_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V] {v₀ : V} (huniv : G.IsUniversal v₀)
    (B : G.BlockVertex) : G.minDegree + 1 ≤ B.1.ncard := by
  classical
  obtain ⟨x, hxB, y, hyB, hxy⟩ := isBlock_nontrivial_of_connected B.2 hconn
  obtain ⟨z, hzB, hzv₀⟩ : ∃ z ∈ B.1, z ≠ v₀ :=
    if hxv₀ : x = v₀ then ⟨y, hyB, fun hy ↦ hxy (hxv₀.trans hy.symm)⟩ else ⟨x, hxB, hxv₀⟩
  have hsub : insert z (G.neighborFinset z) ⊆ B.1.toFinset := fun w hw ↦
    Set.mem_toFinset.mpr ((Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ hzB) fun hwz ↦
      mem_block_of_adj_non_cut huniv B.2 hzB hzv₀ ((mem_neighborFinset G z w).mp hwz))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self z),
    card_neighborFinset_eq_degree, ← Set.ncard_eq_toFinset_card' B.1] at h1
  exact (Nat.add_le_add_right (G.minDegree_le_degree z) 1).trans h1

private lemma inDeLimaFamily_of_isUniversal_isCutVertex {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbg : IsBlockGraph G) [Nontrivial V]
    (hδ : 2 ≤ G.minDegree) {v₀ : V} (huniv : G.IsUniversal v₀) :
    InDeLimaFamily G.minDegree G := by
  classical
  have hconn := hbg.connected
  have hmem_all (B : G.BlockVertex) : v₀ ∈ B.1 := mem_block_of_isUniversal huniv B.2
  have hcard_all (B : G.BlockVertex) : G.minDegree + 1 ≤ B.1.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card' B.1]; exact card_block_ge_minDegree_add_one hconn huniv B
  let U (ℱ : Finset G.BlockVertex) : Finset V := ℱ.biUnion (fun B ↦ B.1.toFinset)
  have hfam : ∀ ℱ : Finset G.BlockVertex, ℱ.Nonempty →
      InDeLimaFamily G.minDegree (G.induce (U ℱ : Set V)) := by
    intro ℱ; induction ℱ using Finset.induction with
    | empty => intro hne; exact False.elim (Finset.not_nonempty_empty hne)
    | @insert B ℱ' hB_not ih =>
      intro _; rcases ℱ'.eq_empty_or_nonempty with rfl | hℱ'_ne
      · have hU_eq : U (insert B ∅) = B.1.toFinset := by simp [U]
        have htop : G.induce (U (insert B ∅) : Set V) = ⊤ := by
          ext ⟨x, hx⟩ ⟨y, hy⟩; rw [Finset.mem_coe, hU_eq, Set.mem_toFinset] at hx hy
          simp only [induce_adj, top_adj, ne_eq, Subtype.ext_iff]
          exact ⟨fun h ↦ h.ne, fun hxy ↦ hbg.isClique_of_isBlock B.2 hx hy hxy⟩
        rw [htop]; exact InDeLimaFamily.complete (by
          simp only [hU_eq, Finset.coe_sort_coe, Fintype.card_coe]; have := hcard_all B; omega)
      · let S := U (insert B ℱ'); let G_S := G.induce (S : Set V)
        let S₁ : Finset ↑(S : Set V) := Finset.univ.filter fun x ↦ x.1 ∈ U ℱ'
        let S₂ : Finset ↑(S : Set V) := Finset.univ.filter fun x ↦ x.1 ∈ B.1.toFinset
        have hm1 {w} (hw : w ∈ S) : ⟨w, hw⟩ ∈ S₁ ↔ w ∈ U ℱ' := by simp [S₁]
        have hm2 {w} (hw : w ∈ S) : ⟨w, hw⟩ ∈ S₂ ↔ w ∈ B.1.toFinset := by simp [S₂]
        have hmem_U {x : V} (hx : x ∈ S) : x ∈ B.1.toFinset ∪ U ℱ' := by
          simpa only [S, U, Finset.biUnion_insert, Finset.mem_union] using hx
        have hv0_U : v₀ ∈ U ℱ' :=
          Finset.mem_biUnion.mpr ⟨_, hℱ'_ne.choose_spec, Set.mem_toFinset.mpr (hmem_all _)⟩
        have hv0_B : v₀ ∈ B.1.toFinset := Set.mem_toFinset.mpr (hmem_all B)
        have hv0_S : v₀ ∈ S := Finset.mem_biUnion.mpr ⟨B, by simp, hv0_B⟩
        have hS12_union : S₁ ∪ S₂ = Finset.univ := by
          ext ⟨x, hx⟩; simp only [Finset.mem_union, hm1 hx, hm2 hx, Finset.mem_univ, iff_true]
          exact (Finset.mem_union.mp (hmem_U hx)).symm
        have hS12_inter : S₁ ∩ S₂ = {⟨v₀, hv0_S⟩} := by
          ext ⟨x, hx⟩; simp only [Finset.mem_inter, hm1 hx, hm2 hx, Finset.mem_singleton,
            Subtype.ext_iff]
          refine ⟨?_, fun h ↦ h ▸ ⟨hv0_U, hv0_B⟩⟩
          rintro ⟨hxU, hxB⟩; obtain ⟨B'', hB''ℱ, hxB''⟩ := Finset.mem_biUnion.mp hxU
          exact (B''.2.inter_subsingleton B.2 (fun h ↦ hB_not (Subtype.ext h ▸ hB''ℱ)))
            ⟨Set.mem_toFinset.mp hxB'', Set.mem_toFinset.mp hxB⟩ ⟨hmem_all B'', hmem_all B⟩
        have hS2_card : S₂.card = B.1.toFinset.card := Finset.card_bij (fun x _ ↦ x.1)
          (fun x hx ↦ (hm2 x.2).mp hx) (fun _ _ _ _ h ↦ Subtype.ext h) fun x hxB ↦
          ⟨⟨x, Finset.mem_biUnion.mpr ⟨B, by simp, hxB⟩⟩, (hm2 _).mpr hxB, rfl⟩
        let e₁ : G_S.induce (S₁ : Set ↑(S : Set V)) ≃g G.induce (U ℱ' : Set V) :=
          { toFun := fun x ↦ ⟨x.1.1, (hm1 x.1.2).mp x.2⟩
            invFun := fun x ↦ ⟨⟨x.1, by
              dsimp only [S, U]; rw [Finset.mem_coe, Finset.biUnion_insert, Finset.mem_union]
              exact Or.inr (Finset.mem_coe.mp x.2)⟩,
              Finset.mem_coe.mpr ((hm1 _).mpr (Finset.mem_coe.mp x.2))⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
        have hS2_top : G_S.induce (S₂ : Set ↑(S : Set V)) = ⊤ := by
          ext ⟨⟨x, hxS⟩, hx2⟩ ⟨⟨y, hyS⟩, hy2⟩
          simp only [induce_adj, top_adj, ne_eq, Subtype.ext_iff, G_S]
          exact ⟨fun h ↦ h.ne, fun hxy ↦ hbg.isClique_of_isBlock B.2
            (Set.mem_toFinset.mp ((hm2 hxS).mp hx2))
            (Set.mem_toFinset.mp ((hm2 hyS).mp hy2)) hxy⟩
        have hedges : ∀ u v : ↑(S : Set V), G_S.Adj u v →
            (u ∈ S₁ ∧ v ∈ S₁) ∨ (u ∈ S₂ ∧ v ∈ S₂) := fun ⟨u, huS⟩ ⟨v, hvS⟩ huv ↦ by
          have hadj_B {a b : V} (haB : a ∈ B.1.toFinset) (hav : a ≠ v₀) (hab : G.Adj a b) :
              b ∈ B.1.toFinset := Set.mem_toFinset.mpr
            (mem_block_of_adj_non_cut huniv B.2 (Set.mem_toFinset.mp haB) hav hab)
          have hS1_res {w : V} (hw : w ∈ S) (h : w ∉ B.1.toFinset) : ⟨w, hw⟩ ∈ S₁ :=
            (hm1 hw).mpr ((Finset.mem_union.mp (hmem_U hw)).resolve_left h)
          by_cases huB : u ∈ B.1.toFinset <;> by_cases hvB : v ∈ B.1.toFinset
          · exact Or.inr ⟨(hm2 huS).mpr huB, (hm2 hvS).mpr hvB⟩
          · exact Or.inl ⟨(hm1 huS).mpr ((by_contra fun h ↦
              hvB (hadj_B huB h huv) : u = v₀) ▸ hv0_U), hS1_res hvS hvB⟩
          · exact Or.inl ⟨hS1_res huS huB, (hm1 hvS).mpr ((by_contra fun h ↦
              huB (hadj_B hvB h huv.symm) : v = v₀) ▸ hv0_U)⟩
          · exact Or.inl ⟨hS1_res huS huB, hS1_res hvS hvB⟩
        exact InDeLimaFamily.ksum (ih hℱ'_ne) S₁ S₂ B.1.toFinset.card 1
          (by have := hcard_all B; omega) (by have := hcard_all B; omega)
          (by have := hcard_all B; omega) ⟨hS12_union, by rw [hS12_inter, Finset.card_singleton],
            hS2_card, ⟨e₁⟩, hS2_top, hedges⟩
  obtain ⟨v_any⟩ := ‹Nontrivial V›.to_nonempty; obtain ⟨B₀, hB₀, -⟩ := G.exists_isBlock_mem v_any
  have hU_all : (U Finset.univ : Set V) = Set.univ := Set.eq_univ_iff_forall.mpr fun v ↦
    let ⟨B, hB, hvB⟩ := G.exists_isBlock_mem v
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨B, hB⟩, by simp, Set.mem_toFinset.mpr hvB⟩)
  exact InDeLimaFamily.iso (hfam Finset.univ ⟨⟨B₀, hB₀⟩, Finset.mem_univ _⟩)
    { toFun := fun x ↦ x.1, invFun := fun v ↦ ⟨v, hU_all ▸ Set.mem_univ v⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }

/-- For every finite restricted graph `G` with at least `3` blocks such that
`G.tensorProd (⊤ : SimpleGraph (Fin m))` is connected,
`(G.tensorProd (⊤ : SimpleGraph (Fin m))).algebraicConnectivity = (m : ℝ) - 1` if and only if
`2 ≤ G.minDegree` and `(blockStructureGraph G).IsStarGraph`. -/
theorem algebraicConnectivity_tensorProd_top_eq_sub_one_of_isRestrictedGraph
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hres : IsRestrictedGraph G) (hk : 3 ≤ Nat.card G.BlockVertex) {m : ℕ}
    (hconn : (G.tensorProd (⊤ : SimpleGraph (Fin m))).Connected) :
    (G.tensorProd (⊤ : SimpleGraph (Fin m))).algebraicConnectivity = (m : ℝ) - 1 ↔
      2 ≤ G.minDegree ∧ IsStarGraph (blockStructureGraph G) := by
  classical
  let _ : Fintype G.BlockVertex := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hk
  have hG_conn := hres.1.connected; have : Nonempty V := hG_conn.nonempty
  obtain ⟨hnt, v_cut, hv_cut⟩ := exists_isCutVertex_of_three_le_card_blockVertex hG_conn hk
  have hcard3 : 3 ≤ Fintype.card V := three_le_card_of_isCutVertex hv_cut
  have hm_pos : 1 ≤ m := Fin.pos_iff_nonempty.mpr ⟨hconn.nonempty.some.2⟩
  have hm : 2 ≤ m := by
    by_contra! hm1; obtain rfl : m = 1 := by omega
    have hbot : G.tensorProd (⊤ : SimpleGraph (Fin 1)) = ⊥ := by
      ext ⟨u₁, i₁⟩ ⟨u₂, i₂⟩; simp [Subsingleton.elim i₁ i₂]
    rw [hbot] at hconn; obtain ⟨u, v, huv⟩ := hnt; obtain ⟨p⟩ := hconn (u, 0) (v, 0)
    cases p with | nil => exact huv rfl | cons hadj _ => simp at hadj
  have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hG_alg_le := algebraicConnectivity_le_one_of_isCutVertex G hv_cut hcard3
  constructor
  · intro ha; rw [algebraicConnectivity_tensorProd_top G hm] at ha
    have hQ_ge := (le_of_eq ha.symm).trans (min_le_right _ _)
    have hG_alg1 : G.algebraicConnectivity = 1 := le_antisymm hG_alg_le (le_of_mul_le_mul_left
      (by linarith [(le_of_eq ha.symm).trans (min_le_left _ _)]) hm_sub_pos)
    have hv_univ : G.IsUniversal v_cut :=
      (algebraicConnectivity_eq_one_iff_isUniversal_of_isCutVertex G hv_cut).mp hG_alg1
    refine ⟨?_, (isStarGraph_blockStructureGraph_iff hres hk).mpr ⟨v_cut, hv_cut, hv_univ⟩⟩
    by_contra! hmin_lt; obtain ⟨w, hw_deg⟩ := G.exists_minimal_degree_vertex
    have hdeg_vcut : G.degree v_cut = Fintype.card V - 1 := degree_of_isUniversal hv_univ
    have hwv : w ≠ v_cut := fun h ↦ by rw [h, hdeg_vcut] at hw_deg; omega
    have hadj_vw : G.Adj v_cut w := hv_univ hwv.symm
    have hw1 : G.degree w = 1 := by
      have := Finset.card_pos.mpr ⟨v_cut, (G.mem_neighborFinset w v_cut).mpr hadj_vw.symm⟩
      rw [card_neighborFinset_eq_degree] at this; omega
    have hNw : G.neighborFinset w = {v_cut} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(G.mem_neighborFinset w v_cut).mpr hadj_vw.symm, fun z hz ↦ by_contra fun hzv ↦ by
        have h2 := Finset.card_le_card (Finset.insert_subset_iff.mpr
          ⟨(G.mem_neighborFinset w v_cut).mpr hadj_vw.symm, Finset.singleton_subset_iff.mpr hz⟩)
        rw [Finset.card_pair (Ne.symm hzv), G.card_neighborFinset_eq_degree, hw1] at h2; omega⟩
    let c : ℝ := ((m : ℝ) - 1) * (G.degree v_cut : ℝ)
    let y : V → ℝ := fun z ↦ if z = v_cut then 1 else if z = w then -c else 0
    have hsum_pair (f : V → ℝ) (hf : ∀ z : V, z ≠ v_cut → z ≠ w → f z = 0) :
        ∑ z : V, f z = f v_cut + f w := by
      rw [← Finset.sum_subset (Finset.subset_univ {v_cut, w}) fun z _ hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz; exact hf z hz.1 hz.2,
        Finset.sum_pair hwv.symm]
    have hy_dot : y ⬝ᵥ y = 1 + c ^ 2 := by
      rw [dotProduct, hsum_pair _ fun z h1 h2 ↦ by simp [y, h1, h2]]; simp [y, hwv]; ring
    have hmcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm_pos, Nat.cast_one]
    have hQy_v : (genSignlessLapMatrix G (m - 1) ℝ *ᵥ y) v_cut = 0 := by
      rw [genSignlessLapMatrix_mulVec_apply, Finset.sum_eq_single w
        (fun z hz hzw ↦ by simp [y, ((G.mem_neighborFinset v_cut z).mp hz).ne.symm, hzw])
        (fun hnw ↦ absurd ((G.mem_neighborFinset v_cut w).mpr hadj_vw) hnw), hmcast]
      simp [y, hwv, c]
    have hQy_w : (genSignlessLapMatrix G (m - 1) ℝ *ᵥ y) w = 1 - ((m : ℝ) - 1) * c := by
      rw [genSignlessLapMatrix_mulVec_apply, hNw, Finset.sum_singleton, hw1, hmcast]
      simp [y, hwv]; ring
    have hQy_dot : y ⬝ᵥ (genSignlessLapMatrix G (m - 1) ℝ *ᵥ y) = -c + ((m : ℝ) - 1) * c ^ 2 := by
      rw [dotProduct, hsum_pair _ fun z h1 h2 ↦ by simp [y, h1, h2], hQy_v, hQy_w]
      simp [y, hwv]; ring
    have hlow := (mul_le_mul_of_nonneg_right hQ_ge (by rw [hy_dot]; positivity)).trans
      (minGenSignlessLapEigenvalue_mul_dotProduct_le G (m - 1) y)
    rw [hy_dot, hQy_dot, mul_add, mul_one] at hlow
    have hc_pos : 0 < c := mul_pos hm_sub_pos (by exact_mod_cast (by omega : 0 < G.degree v_cut))
    linarith
  · rintro ⟨hmin_deg, hstar⟩
    obtain ⟨v₀, hv₀_cut, hv₀_univ⟩ := (isStarGraph_blockStructureGraph_iff hres hk).mp hstar
    have hG_alg1 : G.algebraicConnectivity = 1 :=
      (algebraicConnectivity_eq_one_iff_isUniversal_of_isCutVertex G hv₀_cut).mpr hv₀_univ
    have hDeLima := inDeLimaFamily_of_isUniversal_isCutVertex hres.1 hmin_deg hv₀_univ
    obtain ⟨u, hu_deg⟩ := G.exists_minimal_degree_vertex
    obtain ⟨B₀, hB₀, huB₀⟩ := G.exists_isBlock_mem u
    have hv₀B₀ : v₀ ∈ B₀ := mem_block_of_isUniversal hv₀_univ hB₀
    have huv₀ : u ≠ v₀ := by
      rintro rfl
      have : Nontrivial G.BlockVertex := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨B₁, hB1⟩ := exists_ne (⟨B₀, hB₀⟩ : G.BlockVertex)
      have hpick {B : Set V} (hB : G.IsBlock B) : ∃ z ∈ B, z ≠ u :=
        let ⟨x, hx, y, hy, hxy⟩ := isBlock_nontrivial_of_connected hB hG_conn
        if hxu : x = u then ⟨y, hy, fun h ↦ hxy (hxu.trans h.symm)⟩ else ⟨x, hx, hxu⟩
      obtain ⟨z, hzB₀, hzu⟩ := hpick hB₀; obtain ⟨w, hwB₁, hwu⟩ := hpick B₁.2
      have hw_not_B0 : w ∉ B₀ := fun hw0 ↦ hB1 (Subtype.ext
        (isBlock_eq_of_inter_nontrivial B₁.2 hB₀
          ⟨u, ⟨mem_block_of_isUniversal hv₀_univ B₁.2, hv₀B₀⟩, w, ⟨hwB₁, hw0⟩, hwu.symm⟩))
      have hzw_nadj : ¬ G.Adj z w :=
        fun h ↦ hw_not_B0 (mem_block_of_adj_non_cut hv₀_univ hB₀ hzB₀ hzu h)
      have hwz : w ≠ z := fun h ↦ hw_not_B0 (h ▸ hzB₀)
      have hcard_le := Finset.card_le_univ (insert z (insert w (G.neighborFinset z)))
      rw [Finset.card_insert_of_notMem (by simp [hwz.symm, G.notMem_neighborFinset_self]),
        Finset.card_insert_of_notMem (by simp [mem_neighborFinset, hzw_nadj]),
        card_neighborFinset_eq_degree] at hcard_le
      have hdeg_v0 := degree_of_isUniversal hv₀_univ; have hmin_le := G.minDegree_le_degree z
      omega
    have hN_noncut {x : V} (hxB₀ : x ∈ B₀) (hxv₀ : x ≠ v₀) : insert x (G.neighborSet x) = B₀ := by
      ext t; simp only [Set.mem_insert_iff, mem_neighborSet]
      exact ⟨fun h ↦ h.elim (· ▸ hxB₀) (mem_block_of_adj_non_cut hv₀_univ hB₀ hxB₀ hxv₀),
        fun htB₀ ↦ by_cases (fun h : t = x ↦ .inl h)
          fun h ↦ .inr (hres.1.isClique_of_isBlock hB₀ hxB₀ htB₀ (Ne.symm h))⟩
    have hdeg_noncut {x : V} (hxB₀ : x ∈ B₀) (hxv₀ : x ≠ v₀) :
        G.degree x + 1 = B₀.toFinset.card := by
      rw [← card_neighborFinset_eq_degree,
        ← Finset.card_insert_of_notMem (G.notMem_neighborFinset_self x)]
      congr 1; ext t; simpa [Set.mem_insert_iff, mem_neighborSet, Set.mem_toFinset,
        mem_neighborFinset] using congrArg (t ∈ ·) (hN_noncut hxB₀ hxv₀)
    have hB0_card : G.minDegree + 1 = B₀.toFinset.card := hu_deg ▸ hdeg_noncut huB₀ huv₀
    obtain ⟨v, hv_sdiff⟩ := Finset.card_pos.mp (by
      have := Finset.card_le_card_sdiff_add_card (s := B₀.toFinset) (t := {u, v₀})
      have := Finset.card_pair huv₀; omega : 0 < (B₀.toFinset \ {u, v₀}).card)
    obtain ⟨hvB₀, hvu, hvv₀⟩ : v ∈ B₀ ∧ v ≠ u ∧ v ≠ v₀ := by
      simpa [Finset.mem_sdiff, Set.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
        using hv_sdiff
    have hv_deg : G.degree v = G.minDegree := by have := hdeg_noncut hvB₀ hvv₀; omega
    have hq1 : G.minSignlessLapEigenvalue = (G.minDegree : ℝ) - 1 :=
      minSignlessLapEigenvalue_eq_sub_one_of_inDeLimaFamily hmin_deg hDeLima le_rfl
        ⟨u, v, Ne.symm hvu, hu_deg.symm, hv_deg,
          (hN_noncut huB₀ huv₀).trans (hN_noncut hvB₀ hvv₀).symm⟩
    have hweyl := minSignlessLapEigenvalue_add_minDegree_le_minGenSignlessLapEigenvalue G hm
    have hm_cast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by rw [Nat.cast_sub hm, Nat.cast_ofNat]
    rw [hq1, hm_cast] at hweyl
    have hmin_r : (2 : ℝ) ≤ (G.minDegree : ℝ) := by exact_mod_cast hmin_deg
    have hq_ge : (m : ℝ) - 1 ≤ minGenSignlessLapEigenvalue G (m - 1) := by nlinarith
    rw [algebraicConnectivity_tensorProd_top G hm, hG_alg1, mul_one, min_eq_left hq_ge]

end RestrictedTheorem

/-! ### 4. Application to Windmill Graphs `W(η, μ)` via `SimpleGraph.generalizedCompleteGraph` -/

section WindmillRestricted

private def windmillPetal (η μ : ℕ) (i : Fin η) : Set (Unit ⊕ Σ _ : Fin η, Fin (μ - 1)) :=
  insert (.inl ()) {x | ∃ j : Fin (μ - 1), x = .inr ⟨i, j⟩}

private lemma windmillPetal_eq_of_mem {η μ : ℕ} {i₁ i₂ : Fin η} {j : Fin (μ - 1)}
    (h : Sum.inr ⟨i₁, j⟩ ∈ windmillPetal η μ i₂) : i₁ = i₂ := by
  simp only [windmillPetal, Set.mem_insert_iff, reduceCtorEq, Set.mem_ofPred_eq,
    Sum.inr.injEq, false_or] at h
  exact congrArg Sigma.fst h.choose_spec

private lemma isClique_windmillPetal (η μ : ℕ) (i : Fin η) :
    (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).IsClique (windmillPetal η μ i) := by
  rintro (_ | ⟨i₁, j₁⟩) hx (_ | ⟨i₂, j₂⟩) hy hne
  · exact (hne rfl).elim
  · exact generalizedCompleteGraph_adj_inl_inr (fun _ : Fin η ↦ μ - 1) () ⟨i₂, j₂⟩
  · exact generalizedCompleteGraph_adj_inr_inl (fun _ : Fin η ↦ μ - 1) ⟨i₁, j₁⟩ ()
  · have hi12 : i₁ = i₂ := (windmillPetal_eq_of_mem hx).trans (windmillPetal_eq_of_mem hy).symm
    subst hi12
    exact (generalizedCompleteGraph_adj_inr_inr (fun _ : Fin η ↦ μ - 1)
      ⟨i₁, j₁⟩ ⟨i₁, j₂⟩).mpr ⟨rfl, fun h ↦ hne (congrArg Sum.inr (congrArg (Sigma.mk i₁)
      (Fin.ext h)))⟩

private lemma not_reachable_sdiff_hub_windmill {η μ : ℕ} {i₁ i₂ : Fin η} (hi : i₁ ≠ i₂)
    (j₁ j₂ : Fin (μ - 1)) :
    ∀ p : (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).Walk (.inr ⟨i₁, j₁⟩) (.inr ⟨i₂, j₂⟩),
      Sum.inl () ∈ p.support := by
  intro p; by_contra hhub
  have hfst {a b} (q : (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).Walk a b)
      (hq : Sum.inl () ∉ q.support) :
      ∀ j, a = .inr ⟨i₁, j⟩ → ∃ j', b = .inr ⟨i₁, j'⟩ := by
    induction q with
    | nil => intro j rfl; exact ⟨j, rfl⟩
    | @cons u v w huv q' ih =>
      intro j rfl; rcases v with ⟨⟩ | ⟨i', j'⟩
      · exact False.elim (hq (List.mem_cons_of_mem _ q'.start_mem_support))
      · obtain rfl : i₁ = i' :=
          ((generalizedCompleteGraph_adj_inr_inr (fun _ : Fin η ↦ μ - 1)
            ⟨i₁, j⟩ ⟨i', j'⟩).mp huv).1
        exact ih (fun h ↦ hq (List.mem_cons_of_mem _ h)) j' rfl
  exact hi (congrArg Sigma.fst (Sum.inr.inj (hfst p hhub j₁ rfl).choose_spec)).symm

/-- When `2 ≤ η` and `2 ≤ μ`, the hub `Sum.inl ()` is a cut vertex of
`generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)` (`W(η, μ)`). -/
theorem isCutVertex_windmillGraph_hub {η μ : ℕ} (hη : 2 ≤ η) (hμ : 2 ≤ μ) :
    (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).IsCutVertex (.inl ()) :=
  isCutVertex_iff_exists_forall_walk_mem_support.mpr
    ⟨.inr ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩, .inr ⟨⟨1, by omega⟩, ⟨0, by omega⟩⟩,
      by simp, by simp,
      Connected.of_isUniversal (isUniversal_generalizedCompleteGraph_inl _ ()) _ _,
      not_reachable_sdiff_hub_windmill (Fin.ne_of_val_ne (by simp)) _ _⟩

private lemma isBlock_windmillPetal {η μ : ℕ} (hμ : 2 ≤ μ) (i : Fin η) :
    (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).IsBlock (windmillPetal η μ i) := by
  let G := generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1); let B := windmillPetal η μ i
  have htop : G.induce B = ⊤ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩; simp only [induce_adj, top_adj, ne_eq, Subtype.ext_iff]
    exact ⟨fun h ↦ h.ne, fun huv ↦ isClique_windmillPetal η μ i hu hv huv⟩
  have hconnB : (G.induce B).Connected := by
    have : Nonempty B := ⟨⟨.inl (), Set.mem_insert _ _⟩⟩; rw [htop]; exact connected_top
  have hcutB : ∀ v : B, ¬ (G.induce B).IsCutVertex v := fun v hv ↦ by
    rw [htop, isCutVertex_iff_exists_forall_walk_mem_support] at hv
    obtain ⟨x, y, hxv, hyv, -, hall⟩ := hv
    rcases eq_or_ne x y with rfl | hxy; · simpa [hxv.symm] using hall .nil
    simpa [hxv.symm, hyv.symm] using hall ((top_adj x y).mpr hxy).toWalk
  rw [isBlock_iff]; refine ⟨hconnB, hcutB, fun C hconnC hcutC hBC ↦ ?_⟩
  apply Set.Subset.antisymm hBC; intro z hzC; by_contra hzB
  obtain ⟨i', j', rfl, hii⟩ : ∃ i' j', z = .inr ⟨i', j'⟩ ∧ i' ≠ i := match z with
    | .inl () => (hzB (Set.mem_insert _ _)).elim
    | .inr ⟨i', j'⟩ => ⟨i', j', rfl, fun hii ↦ hzB (Set.mem_insert_of_mem _ ⟨j', hii ▸ rfl⟩)⟩
  let j0 : Fin (μ - 1) := ⟨0, by omega⟩
  let xC : C := ⟨.inr ⟨i, j0⟩, hBC (Set.mem_insert_of_mem _ ⟨j0, rfl⟩)⟩
  let zC : C := ⟨.inr ⟨i', j'⟩, hzC⟩; let hubC : C := ⟨.inl (), hBC (Set.mem_insert _ _)⟩
  refine hcutC hubC (isCutVertex_iff_exists_forall_walk_mem_support.mpr
    ⟨xC, zC, by simp [xC, hubC], by simp [zC, hubC], hconnC xC zC, fun q ↦ ?_⟩)
  have hmem : Sum.inl () ∈ (q.map (Embedding.induce C).toHom).support :=
    not_reachable_sdiff_hub_windmill hii.symm j0 j' (q.map (Embedding.induce C).toHom)
  rw [Walk.support_map, List.mem_map] at hmem
  obtain ⟨x, hx, hx1⟩ := hmem; exact (Subtype.ext hx1 : x = hubC) ▸ hx

private lemma existsUnique_windmillPetal_of_isBlock {η μ : ℕ} (hη : 2 ≤ η) (hμ : 2 ≤ μ)
    {B : Set (Unit ⊕ Σ _ : Fin η, Fin (μ - 1))}
    (hB : (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).IsBlock B) :
    ∃! i : Fin η, B = windmillPetal η μ i := by
  have hhub := mem_block_of_isUniversal (isUniversal_generalizedCompleteGraph_inl _ ()) hB
  have : Nontrivial (Unit ⊕ Σ _ : Fin η, Fin (μ - 1)) :=
    ⟨⟨.inl (), .inr ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩, by simp⟩⟩
  obtain ⟨x, hxB, y, hyB, hxy⟩ := isBlock_nontrivial_of_connected hB
    (.of_isUniversal (isUniversal_generalizedCompleteGraph_inl _ ()))
  obtain ⟨⟨⟩ | ⟨i, j⟩, hzB, hzhub⟩ : ∃ z ∈ B, z ≠ .inl () :=
    if hx : x = .inl () then ⟨y, hyB, fun h ↦ hxy (hx.trans h.symm)⟩ else ⟨x, hxB, hx⟩
  · exact False.elim (hzhub rfl)
  · refine ⟨i, isBlock_eq_of_inter_nontrivial hB (isBlock_windmillPetal hμ i) ⟨.inl (),
      ⟨hhub, Set.mem_insert _ _⟩, .inr ⟨i, j⟩, ⟨hzB, Set.mem_insert_of_mem _ ⟨j, rfl⟩⟩, by simp⟩,
      fun i' hi' ↦ (windmillPetal_eq_of_mem (hi' ▸ hzB)).symm⟩

/-- Every windmill graph `generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)` (`W(η, μ)`) with
`2 ≤ η` and `3 ≤ μ` is a restricted graph. -/
theorem isRestrictedGraph_windmillGraph {η μ : ℕ} (hη : 2 ≤ η) (hμ : 3 ≤ μ) :
    IsRestrictedGraph (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)) := by
  refine ⟨⟨.of_isUniversal (isUniversal_generalizedCompleteGraph_inl _ ()),
    fun B hB ↦ ?_⟩, fun B _ ↦ ?_⟩
  · obtain ⟨i, rfl, -⟩ := existsUnique_windmillPetal_of_isBlock hη (by omega) hB
    exact isClique_windmillPetal η μ i
  · have hsub : {v | (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).IsCutVertex v ∧ v ∈ B} ⊆
        {Sum.inl ()} := fun v hv ↦
      eq_of_isUniversal_of_isCutVertex' (isUniversal_generalizedCompleteGraph_inl _ ()) hv.1
    exact (Set.encard_le_encard hsub).trans (by rw [Set.encard_singleton]; norm_num)

/-- The windmill graph `generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)` (`W(η, μ)`) has
exactly `η` blocks when `2 ≤ η` and `3 ≤ μ`. -/
theorem card_blockVertex_windmillGraph {η μ : ℕ} (hη : 2 ≤ η) (hμ : 3 ≤ μ)
    [Fintype (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).BlockVertex] :
    Fintype.card (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).BlockVertex = η := by
  have hμ2 : 2 ≤ μ := by omega
  let e : Fin η ≃ (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).BlockVertex :=
    Equiv.ofBijective (fun i ↦ ⟨windmillPetal η μ i, isBlock_windmillPetal hμ2 i⟩)
      ⟨fun i₁ i₂ h ↦ by
        have heq : windmillPetal η μ i₁ = windmillPetal η μ i₂ := congrArg Subtype.val h
        have hm : Sum.inr ⟨i₁, (⟨0, by omega⟩ : Fin (μ - 1))⟩ ∈ windmillPetal η μ i₁ :=
          Set.mem_insert_of_mem _ ⟨⟨0, by omega⟩, rfl⟩
        exact windmillPetal_eq_of_mem (heq ▸ hm),
      fun B ↦ let ⟨i, hi, _⟩ := existsUnique_windmillPetal_of_isBlock hη hμ2 B.2
        ⟨i, Subtype.ext hi.symm⟩⟩
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin η)

/-- The block structure tree of `generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)` (`W(η, μ)`,
`2 ≤ η`, `3 ≤ μ`) is a star graph. -/
theorem isStarGraph_blockStructureGraph_windmillGraph {η μ : ℕ} (hη : 2 ≤ η) (hμ : 3 ≤ μ) :
    IsStarGraph (blockStructureGraph (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1))) :=
  isStarGraph_blockStructureGraph_of_unique_cutVertex
    (.of_isUniversal (isUniversal_generalizedCompleteGraph_inl _ ()))
    (isCutVertex_windmillGraph_hub hη (by omega)) (isUniversal_generalizedCompleteGraph_inl _ ())

/-- The minimum degree of `generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)` (`W(η, μ)`,
`2 ≤ η`, `3 ≤ μ`) is `μ - 1`. -/
theorem minDegree_windmillGraph {η μ : ℕ} (hη : 2 ≤ η) (hμ : 3 ≤ μ) :
    (generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).minDegree = μ - 1 := by
  let G := generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)
  let i0 : Fin η := ⟨0, by omega⟩; let j0 : Fin (μ - 1) := ⟨0, by omega⟩
  have hdeg_inr (i : Fin η) (j : Fin (μ - 1)) : G.degree (.inr ⟨i, j⟩) = μ - 1 := by
    have heq : G.neighborFinset (.inr ⟨i, j⟩) =
        insert (.inl ()) ((Finset.univ.erase j).image fun j' ↦ Sum.inr ⟨i, j'⟩) := by
      ext (⟨⟩ | ⟨i', j'⟩)
      · simp [G, mem_neighborFinset]
      · simp only [G, mem_neighborFinset, generalizedCompleteGraph_adj_inr_inr, Finset.mem_insert,
          Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, reduceCtorEq,
          Sum.inr.injEq, false_or]
        constructor
        · rintro ⟨rfl, hne⟩; exact ⟨j', fun h ↦ hne (congrArg Fin.val h.symm), rfl⟩
        · rintro ⟨l, hl, h⟩; obtain ⟨rfl, hheq⟩ := Sigma.ext_iff.mp h
          obtain rfl : l = j' := eq_of_heq hheq
          exact ⟨rfl, fun hval ↦ hl (Fin.ext hval.symm)⟩
    rw [← card_neighborFinset_eq_degree, heq, Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by
        obtain ⟨_, hh⟩ := Sigma.ext_iff.mp (Sum.inr.inj h); exact eq_of_heq hh),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  refine le_antisymm ((G.minDegree_le_degree (.inr ⟨i0, j0⟩)).trans_eq (hdeg_inr i0 j0))
    (G.le_minDegree_of_forall_le_degree (μ - 1) ?_)
  rintro (⟨⟩ | ⟨i, j⟩)
  · have hsub : Finset.univ.image (fun j : Fin (μ - 1) ↦ Sum.inr ⟨i0, j⟩) ⊆
        G.neighborFinset (.inl ()) :=
      Finset.image_subset_iff.mpr fun j _ ↦ by simp [G, mem_neighborFinset]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by
        obtain ⟨_, hh⟩ := Sigma.ext_iff.mp (Sum.inr.inj h); exact eq_of_heq hh),
      Finset.card_univ, Fintype.card_fin, card_neighborFinset_eq_degree] at hcard
    exact hcard
  · rw [hdeg_inr]

/-- For `3 ≤ η`, `3 ≤ μ`, and `2 ≤ m`, the algebraic connectivity of
`generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1) × K_m` (`W(η, μ) × K_m`) equals `(m : ℝ) - 1`. -/
theorem algebraicConnectivity_windmillGraph_tensorProd_top_of_restricted {η μ m : ℕ}
    (hη : 3 ≤ η) (hμ : 3 ≤ μ) (hm : 2 ≤ m) :
    ((generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)).tensorProd
        (⊤ : SimpleGraph (Fin m))).algebraicConnectivity =
      (m : ℝ) - 1 := by
  classical
  have hη2 : 2 ≤ η := by omega
  let W := generalizedCompleteGraph (fun _ : Fin η ↦ μ - 1)
  let _ : Fintype W.BlockVertex := Fintype.ofFinite _
  have hk : 3 ≤ Nat.card W.BlockVertex := by
    rw [Nat.card_eq_fintype_card, card_blockVertex_windmillGraph hη2 hμ]; exact hη
  let i0 : Fin η := ⟨0, by omega⟩; let j0 : Fin (μ - 1) := ⟨0, by omega⟩
  let j1 : Fin (μ - 1) := ⟨1, by omega⟩
  have : Nontrivial (Unit ⊕ Σ _ : Fin η, Fin (μ - 1)) := ⟨⟨.inl (), .inr ⟨i0, j0⟩, by simp⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hnb : ¬ W.IsBipartite := fun ⟨c⟩ ↦
    (by decide : ∀ a b c : Fin 2, a ≠ b → a ≠ c → b ≠ c → False) _ _ _
      (c.valid (generalizedCompleteGraph_adj_inl_inr (fun _ : Fin η ↦ μ - 1) () ⟨i0, j0⟩))
      (c.valid (generalizedCompleteGraph_adj_inl_inr (fun _ : Fin η ↦ μ - 1) () ⟨i0, j1⟩))
      (c.valid ((generalizedCompleteGraph_adj_inr_inr (fun _ : Fin η ↦ μ - 1)
        ⟨i0, j0⟩ ⟨i0, j1⟩).mpr ⟨rfl, by simp [j0, j1]⟩))
  exact (algebraicConnectivity_tensorProd_top_eq_sub_one_of_isRestrictedGraph
    (isRestrictedGraph_windmillGraph hη2 hμ) hk
    ((algebraicConnectivity_pos_iff_connected _).mp
      ((algebraicConnectivity_tensorProd_top_pos_iff W hm).mpr
        ⟨.of_isUniversal (isUniversal_generalizedCompleteGraph_inl _ ()), Or.inr hnb⟩))).mpr
    ⟨by rw [minDegree_windmillGraph hη2 hμ]; omega,
      isStarGraph_blockStructureGraph_windmillGraph hη2 hμ⟩

end WindmillRestricted

end Papers.arxiv_2308_06040
