module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Tomon, "Coloring lines and Delaunay
   graphs with respect to boxes", arXiv:2301.10129, https://arxiv.org/abs/2301.10129, DOI:
   https://doi.org/10.1002/rsa.21193. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10129.Defs
public import Papers.arxiv_2301_10129.GridBlocks
public import Papers.arxiv_2301_10129.BernoulliSampling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Box-Delaunay Graphs, Graph Containers, and Small Independence Number

This module formalizes Section 1.3 and Section 4
(, , random sparsification, and Theorem 1.4)
of István Tomon's *Coloring lines and Delaunay graphs with respect to boxes*
(`main.tex`, `arXiv:2301.10129`, lines 117–119 and 347–424)
under standard Lean axioms:

1. **Block graph `blockGraph` and spanning-subgraph bridge to `boxDelaunayGraph`**:
   `blockGraph`, `existsUnique_mem_blockFamily_of_adj`, `blockGraph_le_boxDelaunayGraph`, and
   `boxDelaunayGraph_indepNum_le_blockGraph_indepNum`.
2. **Supersaturation**: `exists_deg_ge_of_card_ge`.
3. **Graph container method**: `runContainer`, `reconContainer`,
   `sum_range_choose_le_exp_mul_div_pow`, and `exists_container_family`.
4. **Random sparsification and Theorem 1.4**:
   `prob_indepNum_le_alpha_ge` and `exists_pointSet_boxDelaunayGraph_indepNum_le`.

## Formalization Notes

In `main.tex` line 354, $s = 16 k^{2d}$ is written next to $N = (100 k^{2d})^{k(d-1)}
\binom{k+d-1}{d-1}$, and in line 406, $3n / N$ is written for $p = 4n / N$; using the Section 3
parameter $s = 100 k^{2d}$ and exact $p = 4 n_k / N$ yields all stated bounds.
-/

public section

namespace Papers.arxiv_2301_10129

open Finset MeasureTheory ProbabilityTheory
open scoped SimpleGraph

/-! ### 1. Block Graph `blockGraph` and Box-Delaunay Subgraph Relation -/

private lemma indepNum_le_of_emb {α β : Type*} [Finite β]
    {G : SimpleGraph α} {H : SimpleGraph β} (f : α ↪ β)
    (hf : ∀ x y, x ≠ y → H.Adj (f x) (f y) → G.Adj x y) : G.indepNum ≤ H.indepNum := by
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hJ : H.IsIndepSet ((I.map f : Finset β) : Set β) := fun u hu v hv hne hadj ↦ by
    rcases mem_map.mp hu with ⟨x, hx, rfl⟩; rcases mem_map.mp hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h ↦ hne (congrArg f h)
    exact hI.isIndepSet hx hy hxy (hf x y hxy hadj)
  exact hI.card_eq.symm ▸ (card_map f).symm.trans_le hJ.card_le_indepNum

private lemma boxDelaunayGraph_adj_of_box {d : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))}
    {x y : P} (hne : x ≠ y) (B : AxisBox d) (hx : (x : EuclideanSpace ℝ (Fin d)) ∈ B)
    (hy : (y : EuclideanSpace ℝ (Fin d)) ∈ B)
    (hsub : ∀ z ∈ P, z ∈ B → z = x.1 ∨ z = y.1) : (boxDelaunayGraph P).Adj x y := by
  rw [boxDelaunayGraph_adj]; refine ⟨hne, B, ?_⟩; ext z
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hzB, hzP⟩ ↦ hsub z hzP hzB,
    by rintro (rfl | rfl) <;> [exact ⟨hx, x.2⟩; exact ⟨hy, y.2⟩]⟩

/-- The block graph `G_Q` on a finite point set `Q ⊆ ℝᵈ`: two distinct points of `Q` are
adjacent iff some hierarchical block `B ∈ blockFamily d s k` contains both of them. -/
noncomputable def blockGraph (d s k : ℕ)
    (Q : Finset (EuclideanSpace ℝ (Fin d))) : SimpleGraph Q where
  Adj x y := x ≠ y ∧ ∃ B ∈ blockFamily d s k,
    (x : EuclideanSpace ℝ (Fin d)) ∈ B ∧ (y : EuclideanSpace ℝ (Fin d)) ∈ B
  symm := ⟨fun _ _ ⟨hne, B, hB, hx, hy⟩ ↦ ⟨hne.symm, B, hB, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `blockGraph d s k Q`. -/
@[simp, grind =]
theorem blockGraph_adj {d s k : ℕ} {Q : Finset (EuclideanSpace ℝ (Fin d))} (x y : Q) :
    (blockGraph d s k Q).Adj x y ↔ x ≠ y ∧ ∃ B ∈ blockFamily d s k,
      (x : EuclideanSpace ℝ (Fin d)) ∈ B ∧ (y : EuclideanSpace ℝ (Fin d)) ∈ B := Iff.rfl

/-- When `Q` consists of generic points in `[0, m]^d` and every sub-block in
`subBlockFamily d s k` contains at most one point of `Q`, each edge of `blockGraph d s k Q` is
witnessed by a unique block `B ∈ blockFamily d s k`. -/
theorem existsUnique_mem_blockFamily_of_adj {d s k m : ℕ}
    (hd : 1 ≤ d) (hs : 2 ≤ s) (hk : 1 ≤ k) (hm : m = s ^ k)
    {Q : Finset (EuclideanSpace ℝ (Fin d))} (hgen : ∀ x ∈ Q, IsGenericCubePoint d m x)
    (hsub : ∀ B' ∈ subBlockFamily d s k, ∀ x ∈ Q, ∀ y ∈ Q, x ∈ B' → y ∈ B' → x = y)
    {x y : Q} (hadj : (blockGraph d s k Q).Adj x y) :
    ∃! B : AxisBox d, B ∈ blockFamily d s k ∧
      (x : EuclideanSpace ℝ (Fin d)) ∈ B ∧ (y : EuclideanSpace ℝ (Fin d)) ∈ B := by
  rcases (blockGraph_adj x y).mp hadj with ⟨hne, B, hB, hxB, hyB⟩
  refine ⟨B, ⟨hB, hxB, hyB⟩, fun B' ⟨hB', hxB', hyB'⟩ ↦ ?_⟩; by_contra hBB'
  obtain ⟨Bs, hBs, hxs, hys⟩ := exists_mem_subBlockFamily_of_two_mem_two_blockFamily
    hd hs hk hm (hgen x.1 x.2) hB' hB hBB' hxB' hxB hyB' hyB
  exact hne (Subtype.ext (hsub Bs hBs x.1 x.2 y.1 y.2 hxs hys))

/-- If every block `B ∈ blockFamily d s k` contains at most `2` points of `P`, then
`blockGraph d s k P` is a spanning subgraph of `boxDelaunayGraph P`. -/
theorem blockGraph_le_boxDelaunayGraph {d s k : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hP : ∀ B ∈ blockFamily d s k, ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P,
      x ∈ B → y ∈ B → z ∈ B → x = y ∨ x = z ∨ y = z) :
    blockGraph d s k P ≤ boxDelaunayGraph P := fun x y hadj ↦ by
  rcases (blockGraph_adj x y).mp hadj with ⟨hne, B, hB, hxB, hyB⟩
  refine boxDelaunayGraph_adj_of_box hne B hxB hyB fun z hzP hzB ↦ ?_
  rcases hP B hB x.1 x.2 y.1 y.2 z hzP hxB hyB hzB with h | h | h
  · exact absurd (Subtype.ext h) hne
  · exact Or.inl h.symm
  · exact Or.inr h.symm

/-- If every block `B ∈ blockFamily d s k` contains at most `2` points of `P`, the independence
number of `boxDelaunayGraph P` is at most that of `blockGraph d s k P`. -/
theorem boxDelaunayGraph_indepNum_le_blockGraph_indepNum {d s k : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hP : ∀ B ∈ blockFamily d s k, ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P,
      x ∈ B → y ∈ B → z ∈ B → x = y ∨ x = z ∨ y = z) :
    (boxDelaunayGraph P).indepNum ≤ (blockGraph d s k P).indepNum :=
  indepNum_le_of_emb (Function.Embedding.refl P)
    fun _ _ _ hadj ↦ blockGraph_le_boxDelaunayGraph hP hadj

private lemma blockGraph_indepNum_le_induce {d s k : ℕ}
    {Q P : Finset (EuclideanSpace ℝ (Fin d))} {S : Finset Q} (hPS : P ⊆ S.image Subtype.val) :
    (blockGraph d s k P).indepNum ≤ ((blockGraph d s k Q).induce (S : Set Q)).indepNum := by
  classical
  have hm : ∀ x : P, ∃ q ∈ S, (q : EuclideanSpace ℝ (Fin d)) = x.1 := fun x ↦ mem_image.mp (hPS x.2)
  let f : P ↪ ↥(S : Set Q) := ⟨fun x ↦ ⟨(hm x).choose, (hm x).choose_spec.1⟩, fun _ _ h ↦
    Subtype.ext ((hm _).choose_spec.2.symm.trans
      ((congrArg (fun z : ↥(S : Set Q) ↦ z.1.1) h).trans (hm _).choose_spec.2))⟩
  refine indepNum_le_of_emb f fun x y hxy hadj ↦ ?_
  rw [SimpleGraph.induce_adj, blockGraph_adj] at hadj; rcases hadj with ⟨_, B, hB, hxB, hyB⟩
  exact (blockGraph_adj x y).mpr
    ⟨hxy, B, hB, (hm x).choose_spec.2 ▸ hxB, (hm y).choose_spec.2 ▸ hyB⟩

/-! ### 2. Supersaturation in `blockGraph` -/

private lemma card_filter_real {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ((s.filter p).card : ℝ) = ∑ x ∈ s, if p x then (1 : ℝ) else 0 := by
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, f x ^ 2 := by
  have h0 : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hx : (∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2) =
      2 * ((S.card : ℝ) * ∑ x ∈ S, f x ^ 2 - (∑ x ∈ S, f x) ^ 2) := by
    simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
      ← sum_mul, ← mul_sum]; ring
  linarith only [h0, hx]

/-- Supersaturation in `blockGraph d s k Q`: every subset `C ⊆ Q` of size at least
`lam * m ^ (d - 1)` (`lam ≥ 2`) contains a vertex with at least `(lam / 2) * |T_k|` neighbors in
`C`. -/
theorem exists_deg_ge_of_card_ge {d s k m : ℕ}
    (hd : 1 ≤ d) (hs : 2 ≤ s) (hk : 1 ≤ k) (hm : m = s ^ k)
    {Q : Finset (EuclideanSpace ℝ (Fin d))} [DecidableRel (blockGraph d s k Q).Adj]
    (hgen : ∀ x ∈ Q, IsGenericCubePoint d m x)
    (hsub : ∀ B' ∈ subBlockFamily d s k, ∀ x ∈ Q, ∀ y ∈ Q, x ∈ B' → y ∈ B' → x = y)
    {lam : ℝ} (hlam : 2 ≤ lam) {C : Finset Q}
    (hC : lam * (m : ℝ) ^ (d - 1) ≤ (C.card : ℝ)) :
    ∃ v ∈ C, (lam / 2) * ((tupleSumFinset d k).card : ℝ) ≤
      ((C.filter fun w ↦ (blockGraph d s k Q).Adj v w).card : ℝ) := by
  classical
  let G := blockGraph d s k Q; let ℬ := blockFamily d s k
  let T : ℝ := ((tupleSumFinset d k).card : ℝ); let M : ℝ := (m : ℝ) ^ (d - 1)
  have hm_pos : 1 ≤ m := hm ▸ Nat.one_le_pow k s (by omega)
  have hMp : 0 < M := by dsimp [M]; positivity
  have hTp : 0 < T := Nat.cast_pos.mpr (card_tupleSumFinset_pos hd)
  have hCp : (0 : ℝ) < C.card := lt_of_lt_of_le (by positivity) hC
  let nB (B : AxisBox d) : ℝ := ((C.filter fun v : Q ↦ v.1 ∈ B).card : ℝ)
  have hadj (v w : Q) : (if G.Adj v w then (1 : ℝ) else 0) =
      ∑ B ∈ ℬ, if v ≠ w ∧ v.1 ∈ B ∧ w.1 ∈ B then 1 else 0 := by
    split_ifs with hvw
    · obtain ⟨B₀, hB₀, huniq⟩ := existsUnique_mem_blockFamily_of_adj hd hs hk hm hgen hsub hvw
      have hfeq : (ℬ.filter fun B ↦ v ≠ w ∧ v.1 ∈ B ∧ w.1 ∈ B) = {B₀} := by
        ext B; simp only [mem_filter, mem_singleton]
        exact ⟨fun ⟨hB, _, hx, hy⟩ ↦ huniq B ⟨hB, hx, hy⟩,
          fun h ↦ h ▸ ⟨hB₀.1, ((blockGraph_adj v w).mp hvw).1, hB₀.2.1, hB₀.2.2⟩⟩
      rw [← sum_filter, hfeq, sum_singleton]
    · symm; exact sum_eq_zero fun B hB ↦ ite_eq_right_iff.mpr fun ⟨hne, hx, hy⟩ ↦
        absurd ((blockGraph_adj v w).mpr ⟨hne, B, hB, hx, hy⟩) hvw
  have hsum_deg : (∑ v ∈ C, ((C.filter fun w ↦ G.Adj v w).card : ℝ)) =
      ∑ B ∈ ℬ, (nB B ^ 2 - nB B) := by
    simp_rw [card_filter_real, hadj]; rw [(sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm]
    refine sum_congr rfl fun B _ ↦ ?_; let CB := C.filter fun v : Q ↦ v.1 ∈ B
    have hCB : (∑ v ∈ C, ∑ w ∈ C, if v ≠ w ∧ v.1 ∈ B ∧ w.1 ∈ B then (1 : ℝ) else 0) =
        ∑ v ∈ CB, ∑ w ∈ CB, if w ≠ v then (1 : ℝ) else 0 := by
      rw [sum_filter]; refine sum_congr rfl fun v _ ↦ ?_; split_ifs with hvB
      · rw [sum_filter]; refine sum_congr rfl fun w _ ↦ ?_
        by_cases hwB : w.1 ∈ B <;> by_cases hvw : v = w <;> simp [hvB, hwB, hvw, eq_comm]
      · exact sum_eq_zero fun _ _ ↦ by simp [hvB]
    have hin : ∀ v ∈ CB, (∑ w ∈ CB, if w ≠ v then (1 : ℝ) else 0) = (CB.card : ℝ) - 1 :=
      fun v hv ↦ by
      have h1 : (∑ w ∈ CB, if w ≠ v then (1 : ℝ) else 0) = ((CB.erase v).card : ℝ) := by
        rw [← card_filter_real, filter_ne']
      have h2 : ((CB.erase v).card : ℝ) + 1 = CB.card := by
        exact_mod_cast card_erase_add_one hv
      linarith only [h1, h2]
    rw [hCB, sum_congr rfl hin, sum_const, nsmul_eq_mul]; dsimp [nB, CB]; ring
  have hsum_nB : ∑ B ∈ ℬ, nB B = (C.card : ℝ) * T := by
    rw [(sum_congr rfl fun _ _ ↦ card_filter_real _ _).trans sum_comm]
    calc ∑ v ∈ C, ∑ B ∈ ℬ, (if v.1 ∈ B then (1 : ℝ) else 0)
        = ∑ _v ∈ C, T := sum_congr rfl fun v _ ↦ by
          rw [← card_filter_real]; dsimp [ℬ, T]
          exact_mod_cast card_filter_mem_blockFamily_eq hs hm (hgen v.1 v.2)
      _ = (C.card : ℝ) * T := by rw [sum_const, nsmul_eq_mul]
  have hcs := sq_sum_le_card_mul_sum_sq ℬ nB
  have hℬ : (ℬ.card : ℝ) = T * M := by dsimp [ℬ, T, M]; exact_mod_cast card_blockFamily hd hs hm
  rw [hsum_nB, hℬ] at hcs
  have hsq : lam * T * C.card ≤ ∑ B ∈ ℬ, nB B ^ 2 := by
    have h1 : (C.card : ℝ) ^ 2 * T ≤ M * ∑ B ∈ ℬ, nB B ^ 2 := by nlinarith only [hcs, hTp]
    have h2 : lam * M * ((C.card : ℝ) * T) ≤ (C.card : ℝ) ^ 2 * T :=
      (mul_le_mul_of_nonneg_right hC (by positivity)).trans_eq (by ring)
    nlinarith only [h1, h2, hMp]
  have hlb : (lam / 2) * T * C.card ≤ ∑ v ∈ C, ((C.filter fun w ↦ G.Adj v w).card : ℝ) := by
    have hsc : (∑ v ∈ C, ((C.filter fun w ↦ G.Adj v w).card : ℝ)) =
        ∑ B ∈ ℬ, nB B ^ 2 - (C.card : ℝ) * T := by rw [hsum_deg, sum_sub_distrib, hsum_nB]
    linarith only [hsq, hsc, show (lam / 2) * T * C.card ≤ (lam - 1) * T * C.card by
      nlinarith only [hlam, mul_pos hTp hCp]]
  by_contra! hlt; change ∀ v ∈ C, ((C.filter fun w ↦ G.Adj v w).card : ℝ) < (lam / 2) * T at hlt
  have hub : (∑ v ∈ C, ((C.filter fun w ↦ G.Adj v w).card : ℝ)) < C.card * ((lam / 2) * T) := by
    simpa [sum_const, nsmul_eq_mul] using
      sum_lt_sum_of_nonempty (card_pos.mp (Nat.cast_pos.mp hCp)) hlt
  linarith only [hlb, hub]

/-! ### 3. Graph Container Method -/

private def degIn {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Finset V) (u : V) : ℕ := (R.filter fun w ↦ G.Adj u w).card

private noncomputable def pickMaxDegVertex {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (hR : R.Nonempty) : V :=
  let eV := Fintype.equivFin V; let maxD := (R.image (degIn G R)).max' (hR.image _)
  let ties := R.filter fun u ↦ degIn G R u = maxD
  have hties : ties.Nonempty := let ⟨u, hu, hdu⟩ := mem_image.mp (max'_mem _ (hR.image _))
    ⟨u, mem_filter.mpr ⟨hu, hdu⟩⟩
  eV.symm ((ties.image eV).min' (hties.image _))

private lemma pickMaxDegVertex_spec {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {R : Finset V} (hR : R.Nonempty) :
    pickMaxDegVertex G R hR ∈ R ∧
      ∀ w ∈ R, degIn G R w ≤ degIn G R (pickMaxDegVertex G R hR) := by
  dsimp [pickMaxDegVertex]
  set eV := Fintype.equivFin V; set maxD := (R.image (degIn G R)).max' (hR.image _)
  set ties := R.filter fun u ↦ degIn G R u = maxD
  have hties : ties.Nonempty := let ⟨u, hu, hdu⟩ := mem_image.mp (max'_mem _ (hR.image _))
    ⟨u, mem_filter.mpr ⟨hu, hdu⟩⟩
  obtain ⟨u, hu, heq⟩ := mem_image.mp (min'_mem (ties.image eV) (hties.image _))
  rw [show eV.symm ((ties.image eV).min' (hties.image _)) = u by rw [← heq, Equiv.symm_apply_apply]]
  exact ⟨(mem_filter.mp hu).1,
    fun w hw ↦ (mem_filter.mp hu).2 ▸ le_max' _ _ (mem_image_of_mem _ hw)⟩

private noncomputable def containerStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (thresh : ℕ) (X : Finset V) :
    ℕ → Finset V → Finset V × Finset V
  | 0, R => (∅, R)
  | fuel + 1, R =>
    if h : R.card ≤ thresh then (∅, R)
    else if pickMaxDegVertex G R (card_pos.mp (by omega)) ∈ X then
      (insert (pickMaxDegVertex G R (card_pos.mp (by omega)))
        (containerStep G thresh X fuel (R.filter fun w ↦
          w ≠ pickMaxDegVertex G R (card_pos.mp (by omega)) ∧
          ¬ G.Adj (pickMaxDegVertex G R (card_pos.mp (by omega))) w)).1,
       (containerStep G thresh X fuel (R.filter fun w ↦
          w ≠ pickMaxDegVertex G R (card_pos.mp (by omega)) ∧
          ¬ G.Adj (pickMaxDegVertex G R (card_pos.mp (by omega))) w)).2)
    else containerStep G thresh X fuel (R.erase (pickMaxDegVertex G R (card_pos.mp (by omega))))

/-- Greedy container algorithm on `G : SimpleGraph V` with threshold `thresh`: starting from
`R = Finset.univ`, iteratively picks the first vertex `v ∈ R` (under `Fintype.equivFin V`) of
maximum degree in `G[R]`, adding `v` to the fingerprint and deleting `{v} ∪ N_{G[R]}(v)` when
`v ∈ I`, or deleting `v` alone when `v ∉ I`, stopping once `R.card ≤ thresh`. -/
noncomputable def runContainer {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (thresh : ℕ) (I : Finset V) :
    Finset V × Finset V := containerStep G thresh I (Fintype.card V) univ

/-- Deterministic container reconstruction `f(S)` depending solely on a fingerprint
`S : Finset V`, simulating the greedy maximum-degree deletion loop against `S`. -/
noncomputable def reconContainer {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (thresh : ℕ) (S : Finset V) : Finset V :=
  (containerStep G thresh S (Fintype.card V) univ).2

private lemma containerStep_fst_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (thresh : ℕ) (X : Finset V) :
    ∀ (fuel : ℕ) (R : Finset V), (containerStep G thresh X fuel R).1 ⊆ R
  | 0, R => empty_subset R
  | fuel + 1, R => by
    rw [containerStep]; split_ifs
    · exact empty_subset R
    · exact insert_subset_iff.mpr ⟨(pickMaxDegVertex_spec G (card_pos.mp (by omega))).1,
        (containerStep_fst_subset G thresh X fuel _).trans (filter_subset _ R)⟩
    · exact (containerStep_fst_subset G thresh X fuel _).trans (erase_subset _ R)

private lemma containerStep_snd_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (thresh : ℕ) (X : Finset V) :
    ∀ (fuel : ℕ) (R : Finset V), R.card ≤ fuel → (containerStep G thresh X fuel R).2.card ≤ thresh
  | 0, R, hR => by rw [containerStep]; dsimp; omega
  | fuel + 1, R, hR => by
    rw [containerStep]; split_ifs with h
    · exact h
    · have hvR := (pickMaxDegVertex_spec G (card_pos.mp (by omega : 0 < R.card))).1
      have hlt : (R.filter fun w ↦ w ≠ pickMaxDegVertex G R (card_pos.mp (by omega)) ∧
          ¬ G.Adj (pickMaxDegVertex G R (card_pos.mp (by omega))) w).card < R.card :=
        card_lt_card ⟨filter_subset _ R, fun hs ↦ (mem_filter.mp (hs hvR)).2.1 rfl⟩
      exact containerStep_snd_card_le G thresh X fuel _ (by omega)
    · have hlt := card_erase_lt_of_mem
        (pickMaxDegVertex_spec G (card_pos.mp (by omega : 0 < R.card))).1
      exact containerStep_snd_card_le G thresh X fuel _ (by omega)

private lemma containerStep_congr_of_inter_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (thresh : ℕ) (X : Finset V) :
    ∀ (fuel : ℕ) (R X' : Finset V), X' ∩ R = (containerStep G thresh X fuel R).1 →
      containerStep G thresh X' fuel R = containerStep G thresh X fuel R
  | 0, _, _, _ => rfl
  | fuel + 1, R, X', hX' => by
    rw [containerStep] at hX' ⊢; conv_rhs => rw [containerStep]
    split_ifs at hX' ⊢ with h hvX' hvX
    · rfl
    · set v := pickMaxDegVertex G R (card_pos.mp (by omega : 0 < R.card))
      set R' := R.filter fun w ↦ w ≠ v ∧ ¬ G.Adj v w
      have hsub := containerStep_fst_subset G thresh X fuel R'
      rw [containerStep_congr_of_inter_eq G thresh X fuel R' X' (by
        ext w; simp only [mem_inter]; refine ⟨fun ⟨hwX', hwR'⟩ ↦ ?_, fun hw ↦ ?_⟩
        · have hwXR : w ∈ X' ∩ R := mem_inter.mpr ⟨hwX', filter_subset _ R hwR'⟩
          rw [hX'] at hwXR; rcases mem_insert.mp hwXR with rfl | hw
          · exact absurd rfl (mem_filter.mp hwR').2.1
          · exact hw
        · have hwXR : w ∈ X' ∩ R := by rw [hX']; exact mem_insert_of_mem hw
          exact ⟨(mem_inter.mp hwXR).1, hsub hw⟩)]
    · have hvR := (pickMaxDegVertex_spec G (card_pos.mp (by omega : 0 < R.card))).1
      have hmem : pickMaxDegVertex G R (card_pos.mp (by omega)) ∈ X' ∩ R :=
        mem_inter.mpr ⟨hvX', hvR⟩
      rw [hX'] at hmem
      exact absurd (mem_erase.mp (containerStep_fst_subset G thresh X fuel _ hmem)).1 (by simp)
    · have hm : pickMaxDegVertex G R (card_pos.mp (by omega)) ∈ X' ∩ R := by
        rw [hX']; exact mem_insert_self _ _
      exact absurd (mem_inter.mp hm).1 hvX'
    · set v := pickMaxDegVertex G R (card_pos.mp (by omega : 0 < R.card))
      set R' := R.erase v; have hsub := containerStep_fst_subset G thresh X fuel R'
      exact containerStep_congr_of_inter_eq G thresh X fuel R' X' (by
        ext w; simp only [mem_inter, R', mem_erase]
        exact ⟨fun ⟨hwX', _, hwR⟩ ↦ hX' ▸ mem_inter.mpr ⟨hwX', hwR⟩, fun hw ↦
          let hwR' := mem_erase.mp (hsub hw); ⟨(mem_inter.mp (hX' ▸ hw)).1, hwR'.1, hwR'.2⟩⟩)

/-- Reconstructing from the fingerprint `(runContainer G thresh I).1` recovers the exact remainder
`(runContainer G thresh I).2`. -/
theorem reconContainer_runContainer_fst {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (thresh : ℕ) (I : Finset V) :
    reconContainer G thresh (runContainer G thresh I).1 = (runContainer G thresh I).2 :=
  congrArg Prod.snd (containerStep_congr_of_inter_eq G thresh I (Fintype.card V) univ
    (runContainer G thresh I).1 (inter_univ _))

/-- Every reconstructed container core `reconContainer G thresh S` has cardinality at most
`thresh`. -/
theorem card_reconContainer_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (thresh : ℕ) (S : Finset V) :
    (reconContainer G thresh S).card ≤ thresh :=
  containerStep_snd_card_le G thresh S (Fintype.card V) univ (by simp)

private lemma inter_subset_containerStep_union {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) (thresh : ℕ) :
    ∀ (fuel : ℕ) (R : Finset V),
      I ∩ R ⊆ (containerStep G thresh I fuel R).1 ∪ (containerStep G thresh I fuel R).2
  | 0, R => by simp [containerStep]
  | fuel + 1, R => by
    rw [containerStep]; split_ifs with h hvI
    · simp
    · set v := pickMaxDegVertex G R (card_pos.mp (by omega))
      intro u hu; rcases mem_inter.mp hu with ⟨huI, huR⟩; by_cases huv : u = v
      · subst huv; exact mem_union_left _ (mem_insert_self _ _)
      · have huR' : u ∈ I ∩ R.filter fun w ↦ w ≠ v ∧ ¬ G.Adj v w :=
          mem_inter.mpr ⟨huI, mem_filter.mpr ⟨huR, huv, hI hvI huI (Ne.symm huv)⟩⟩
        rcases mem_union.mp (inter_subset_containerStep_union hI thresh fuel _ huR') with h1 | h2
        · exact mem_union_left _ (mem_insert_of_mem h1)
        · exact mem_union_right _ h2
    · intro u hu; rcases mem_inter.mp hu with ⟨huI, huR⟩
      exact inter_subset_containerStep_union hI thresh fuel _
        (mem_inter.mpr ⟨huI, mem_erase.mpr ⟨fun e ↦ hvI (e ▸ huI), huR⟩⟩)

/-- Every independent set `I` of `G` is contained in the union of its fingerprint and
remainder. -/
theorem subset_runContainer_union {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) (thresh : ℕ) :
    I ⊆ (runContainer G thresh I).1 ∪ (runContainer G thresh I).2 := by
  have h := inter_subset_containerStep_union hI thresh (Fintype.card V) univ; rwa [inter_univ] at h

private lemma containerStep_exp_bound {d s k m : ℕ}
    (hd : 1 ≤ d) (hs : 2 ≤ s) (hk : 1 ≤ k) (hm : m = s ^ k)
    {Q : Finset (EuclideanSpace ℝ (Fin d))} [DecidableEq Q]
    [DecidableRel (blockGraph d s k Q).Adj] (hgen : ∀ x ∈ Q, IsGenericCubePoint d m x)
    (hsub : ∀ B' ∈ subBlockFamily d s k, ∀ x ∈ Q, ∀ y ∈ Q, x ∈ B' → y ∈ B' → x = y)
    (I : Finset Q) :
    ∀ (fuel : ℕ) (R : Finset Q),
      1 ≤ (containerStep (blockGraph d s k Q) (2 * m ^ (d - 1)) I fuel R).1.card →
      2 * (m : ℝ) ^ (d - 1) < Real.exp (- (((containerStep (blockGraph d s k Q)
        (2 * m ^ (d - 1)) I fuel R).1.card - 1 : ℕ) : ℝ) *
        (((tupleSumFinset d k).card : ℝ) / (2 * (m : ℝ) ^ (d - 1)))) * (R.card : ℝ)
  | 0, R, hS => by simp [containerStep] at hS
  | fuel + 1, R, hS => by
    let G := blockGraph d s k Q; let thresh := 2 * m ^ (d - 1)
    let T : ℝ := ((tupleSumFinset d k).card : ℝ); let M : ℝ := (m : ℝ) ^ (d - 1)
    have hMp : 0 < M := by have : 1 ≤ m := hm ▸ Nat.one_le_pow k s (by omega); dsimp [M]; positivity
    rw [containerStep] at hS ⊢; split_ifs at hS ⊢ with h hvI
    · simp at hS
    · have hR : R.Nonempty := card_pos.mp (by omega)
      set v := pickMaxDegVertex G R hR; have hv_spec := pickMaxDegVertex_spec G hR
      set R' := R.filter fun w ↦ w ≠ v ∧ ¬ G.Adj v w
      set S' := (containerStep G thresh I fuel R').1
      have hv_not : v ∉ S' := fun hvS' ↦
        (mem_filter.mp (containerStep_fst_subset G thresh I fuel R' hvS')).2.1 rfl
      change 2 * M < Real.exp (- (((insert v S').card - 1 : ℕ) : ℝ) * (T / (2 * M))) * R.card
      rw [show (insert v S').card - 1 = S'.card from by rw [card_insert_of_notMem hv_not]; omega]
      have hRgt : 2 * M < R.card :=
        (Nat.cast_lt.mpr (by omega : 2 * m ^ (d - 1) < R.card)).trans_eq' (by push_cast; rfl)
      rcases Nat.eq_zero_or_pos S'.card with h0 | hpos
      · rw [h0]; simpa using hRgt
      · have hih := containerStep_exp_bound hd hs hk hm hgen hsub I fuel R' hpos
        let lam : ℝ := (R.card : ℝ) / M
        have hlam : 2 ≤ lam := by dsimp [lam]; rw [le_div_iff₀ hMp]; linarith only [hRgt]
        obtain ⟨u₀, hu₀, hdu₀⟩ := exists_deg_ge_of_card_ge hd hs hk hm hgen hsub hlam
          (div_mul_cancel₀ _ hMp.ne').le
        have hdv : (lam / 2) * T ≤ degIn G R v := hdu₀.trans (Nat.cast_le.mpr (hv_spec.2 u₀ hu₀))
        have hpart : R'.card + (1 + degIn G R v) ≤ R.card := by
          let Nv := R.filter fun w ↦ G.Adj v w
          have hv_not_Nv : v ∉ Nv := fun hmem ↦ G.loopless.irrefl v (mem_filter.mp hmem).2
          have hdisj : Disjoint R' (insert v Nv) := disjoint_left.mpr fun w hwR' hwN ↦ by
            rcases mem_insert.mp hwN with rfl | hwNv
            · exact (mem_filter.mp hwR').2.1 rfl
            · exact (mem_filter.mp hwR').2.2 (mem_filter.mp hwNv).2
          have hc := card_le_card (union_subset (filter_subset _ R : R' ⊆ R)
            (insert_subset_iff.mpr ⟨hv_spec.1, (filter_subset _ R : Nv ⊆ R)⟩))
          rw [card_union_of_disjoint hdisj, card_insert_of_notMem hv_not_Nv] at hc
          dsimp [degIn, Nv] at hc ⊢; omega
        have hR'le : (R'.card : ℝ) ≤ Real.exp (- (T / (2 * M))) * R.card := by
          have hp : (R'.card : ℝ) + (1 + degIn G R v) ≤ R.card := by exact_mod_cast hpart
          have h2 : (R.card : ℝ) - (lam / 2) * T = (1 - T / (2 * M)) * R.card := by
            dsimp [lam]; field_simp [hMp.ne']
          exact (show (R'.card : ℝ) ≤ (1 - T / (2 * M)) * R.card by
            linarith only [hp, hdv, h2]).trans (mul_le_mul_of_nonneg_right
              (by linarith only [Real.add_one_le_exp (- (T / (2 * M)))]) (Nat.cast_nonneg _))
        change 2 * M < Real.exp (- (((S'.card - 1 : ℕ) : ℝ)) * (T / (2 * M))) * R'.card at hih
        rw [Nat.cast_sub hpos, Nat.cast_one] at hih
        calc 2 * M < Real.exp (- ((S'.card : ℝ) - 1) * (T / (2 * M))) * R'.card := hih
          _ ≤ Real.exp (- ((S'.card : ℝ) - 1) * (T / (2 * M))) *
                (Real.exp (- (T / (2 * M))) * R.card) :=
              mul_le_mul_of_nonneg_left hR'le (Real.exp_pos _).le
          _ = Real.exp (- (S'.card : ℝ) * (T / (2 * M))) * R.card := by
              rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    · exact (containerStep_exp_bound hd hs hk hm hgen hsub I fuel _ hS).trans_le
        (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (card_le_card (erase_subset _ R))) (Real.exp_pos _).le)

/-- Partial binomial sum upper bound `∑_{i ≤ z} N.choose i ≤ (exp 1 * N / z) ^ z` for
`1 ≤ z ≤ N`. -/
theorem sum_range_choose_le_exp_mul_div_pow {N z : ℕ} (hz : 1 ≤ z) (hzN : z ≤ N) :
    (∑ i ∈ Finset.range (z + 1), (N.choose i : ℝ)) ≤
      (Real.exp 1 * (N : ℝ) / (z : ℝ)) ^ z := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (hz.trans hzN)
  let x : ℝ := (z : ℝ) / N; have hxp : 0 < x := div_pos (Nat.cast_pos.mpr hz) hNp
  have hxl : x ≤ 1 := (div_le_one hNp).mpr (Nat.cast_le.mpr hzN)
  have hmul : x ^ z * (∑ i ∈ range (z + 1), (N.choose i : ℝ)) ≤ (Real.exp 1) ^ z := calc
    _ = ∑ i ∈ range (z + 1), x ^ z * N.choose i := mul_sum _ _ _
    _ ≤ ∑ i ∈ range (z + 1), x ^ i * N.choose i := sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hxp.le hxl
          (Nat.lt_succ_iff.mp (mem_range.mp hi))) (Nat.cast_nonneg _)
    _ ≤ ∑ i ∈ range (N + 1), x ^ i * N.choose i := sum_le_sum_of_subset_of_nonneg
        (range_mono (Nat.succ_le_succ hzN))
        fun _ _ _ ↦ mul_nonneg (pow_nonneg hxp.le _) (Nat.cast_nonneg _)
    _ = (x + 1) ^ N := by symm; simpa [one_pow, mul_assoc] using add_pow x 1 N
    _ ≤ (Real.exp x) ^ N := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) N
    _ = (Real.exp 1) ^ z := by
        rw [← Real.exp_nat_mul]; dsimp [x]
        rw [mul_div_cancel₀ _ hNp.ne', ← Real.exp_nat_mul, mul_one]
  exact ((le_div_iff₀ (pow_pos hxp z)).mpr (mul_comm (x ^ z) _ ▸ hmul)).trans_eq
    (by rw [← div_pow]; dsimp [x]; rw [div_div_eq_mul_div])

private lemma exp_neg_two_lt_quarter : Real.exp (-2) < 1 / 4 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by
    linarith only [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]
  linarith only [sq_lt_sq' (by linarith only [h2]) h2,
    show (Real.exp 1) ^ 2 = Real.exp 2 by rw [sq, ← Real.exp_add]; norm_num]

private lemma rpow_three_halves_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ ((3 : ℝ) / 2)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx,
    show ((3 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by push_cast; norm_num, Real.rpow_natCast]

private lemma param_log_bounds {d k s m N : ℕ} (hd : 3 ≤ d) (hk : 16 ≤ k)
    (hs : s = 100 * k ^ (2 * d)) (hm : m = s ^ k)
    (hN : N = m ^ (d - 1) * (tupleSumFinset d k).card) :
    let T : ℝ := ((tupleSumFinset d k).card : ℝ); let M : ℝ := (m : ℝ) ^ (d - 1)
    1 ≤ T ∧ T ≤ (k : ℝ) ^ d ∧ 10 ^ 8 * (k : ℝ) ^ (8 * d) ≤ M ∧
    2 * (k : ℝ) ≤ Real.log (N : ℝ) ∧ 1 ≤ Real.log (Real.log (N : ℝ)) ∧
    Real.log (k : ℝ) ≤ Real.log (Real.log (N : ℝ)) ∧
    Real.log (N : ℝ) ≤ ((d * (2 * d + 2) : ℕ) : ℝ) * (k : ℝ) * Real.log (k : ℝ) ∧
    Real.log (Real.log (N : ℝ)) ≤ ((d * (2 * d + 2) + 2 : ℕ) : ℝ) * (k : ℝ) := by
  intro T M
  have hk1r : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (by omega)
  have hk16r : (16 : ℝ) ≤ k := Nat.cast_le.mpr hk
  have hT1 : 1 ≤ T := Nat.one_le_cast.mpr (card_tupleSumFinset_pos (l := k) (by omega))
  have hTu : T ≤ (k : ℝ) ^ d := by
    dsimp [T]; exact_mod_cast card_tupleSumFinset_le_pow (k := k) (by omega) (by omega)
  have hsr : (s : ℝ) = 100 * (k : ℝ) ^ (2 * d) := by rw [hs]; push_cast; rfl
  have hs100 : (100 : ℝ) ≤ s := by have := one_le_pow₀ hk1r (n := 2 * d); rw [hsr]; linarith
  have hs1 : (1 : ℝ) ≤ s := by linarith only [hs100]
  have hs2k : (s : ℝ) ^ (2 * k) ≤ M := by
    dsimp [M]; rw [hm]; push_cast; rw [← pow_mul]
    exact pow_le_pow_right₀ hs1 (by nlinarith only [show 2 ≤ d - 1 by omega])
  have hMb : 10 ^ 8 * (k : ℝ) ^ (8 * d) ≤ M :=
    ((show (10 : ℝ) ^ 8 * (k : ℝ) ^ (8 * d) = (100 * (k : ℝ) ^ (2 * d)) ^ 4 by ring).trans_le
      (hsr ▸ pow_le_pow_right₀ hs1 (by omega))).trans hs2k
  have hMN : M ≤ N := by
    rw [hN]; push_cast; exact le_mul_of_one_le_right (by dsimp [M]; positivity) hT1
  have hexpN : Real.exp (2 * k) ≤ N := by
    have h2k : Real.exp (2 * k) ≤ (s : ℝ) ^ (2 * k) := by
      rw [show (2 : ℝ) * k = ((2 * k : ℕ) : ℝ) by push_cast; ring,
        ← Real.exp_one_rpow, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le
        (by linarith only [Real.exp_one_lt_d9, hs100]) _
    exact h2k.trans (hs2k.trans hMN)
  have hlogN : 2 * (k : ℝ) ≤ Real.log N :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hexpN)
  have hlogk1 : 1 ≤ Real.log k := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9, hk16r]))
  have hLLN_k : Real.log k ≤ Real.log (Real.log N) :=
    Real.log_le_log (by linarith only [hk16r]) (by linarith only [hlogN, hk16r])
  have hlogNu : Real.log N ≤ ((d * (2 * d + 2) : ℕ) : ℝ) * k * Real.log k := by
    have hs_ub : (s : ℝ) ≤ (k : ℝ) ^ (2 * d + 2) := by
      rw [hsr, show (k : ℝ) ^ (2 * d + 2) = (k : ℝ) ^ 2 * (k : ℝ) ^ (2 * d) by
        rw [← pow_add, add_comm]]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hk16r]) (by positivity)
    have hM_ub : M ≤ (k : ℝ) ^ ((2 * d + 2) * (k * (d - 1))) := by
      dsimp [M]; rw [hm]; push_cast; rw [← pow_mul]
      exact (pow_le_pow_left₀ (Nat.cast_nonneg s) hs_ub _).trans_eq (pow_mul _ _ _).symm
    have hexp_le : (2 * d + 2) * (k * (d - 1)) + d ≤ d * (2 * d + 2) * k := by
      have h1 : (2 * d + 2) * (k * (d - 1)) + (2 * d + 2) * k = d * (2 * d + 2) * k :=
        calc _ = (2 * d + 2) * k * (d - 1 + 1) := by ring
          _ = (2 * d + 2) * k * d := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
          _ = d * (2 * d + 2) * k := by ring
      have : d ≤ (2 * d + 2) * k := by nlinarith only [hk]
      omega
    have hN_ub : (N : ℝ) ≤ (k : ℝ) ^ (d * (2 * d + 2) * k) := by
      rw [hN]; push_cast; exact (mul_le_mul hM_ub hTu (by positivity) (by positivity)).trans
        ((pow_add _ _ _).symm.trans_le (pow_le_pow_right₀ hk1r hexp_le))
    exact (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hexpN) hN_ub).trans_eq
      (by rw [Real.log_pow]; push_cast; ring)
  have hLLNu : Real.log (Real.log N) ≤ ((d * (2 * d + 2) + 2 : ℕ) : ℝ) * k := by
    let D : ℝ := ((d * (2 * d + 2) : ℕ) : ℝ); have hDp : 0 < D := by dsimp [D]; positivity
    have hkp : (0 : ℝ) < k := by linarith only [hk16r]
    have hlogkp : 0 < Real.log k := by linarith only [hlogk1]
    calc Real.log (Real.log N) ≤ Real.log (D * k * Real.log k) :=
          Real.log_le_log (by linarith only [hlogN, hk16r]) hlogNu
      _ = Real.log D + Real.log k + Real.log (Real.log k) := by
          rw [Real.log_mul (mul_ne_zero hDp.ne' hkp.ne') hlogkp.ne', Real.log_mul hDp.ne' hkp.ne']
      _ ≤ D + k + k := by linarith only [Real.log_le_sub_one_of_pos hDp,
          Real.log_le_sub_one_of_pos hlogkp, Real.log_le_sub_one_of_pos hkp]
      _ ≤ ((d * (2 * d + 2) + 2 : ℕ) : ℝ) * k := by
          dsimp [D]; push_cast
          nlinarith only [hk1r, show (0 : ℝ) ≤ (d : ℝ) * (2 * d + 2) by positivity]
  exact ⟨hT1, hTu, hMb, hlogN, hlogk1.trans hLLN_k, hLLN_k, hlogNu, hLLNu⟩

/-- Graph container lemma: for `3 ≤ d`, there exists `c₁ > 0` such
that for all sufficiently large `k`, every `N`-point generic configuration `Q ⊆ [0, m]^d` with at
most one point per `subBlockFamily` box admits a container family `𝒞 ⊆ 2^Q` covering all
independent sets of `blockGraph d s k Q`, with container sizes at most `3 m ^ (d - 1)` and
cardinality bounded by `exp (c₁ * m ^ (d - 1) / |T_k| * (log log N) ^ 2)`. -/
theorem exists_container_family {d : ℕ} (hd : 3 ≤ d) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ (s m N : ℕ) (Q : Finset (EuclideanSpace ℝ (Fin d))),
        s = 100 * k ^ (2 * d) →
        m = s ^ k →
        N = m ^ (d - 1) * (tupleSumFinset d k).card →
        Q.card = N →
        (∀ x ∈ Q, IsGenericCubePoint d m x) →
        (∀ B' ∈ subBlockFamily d s k, ∀ x ∈ Q, ∀ y ∈ Q, x ∈ B' → y ∈ B' → x = y) →
        ∃ 𝒞 : Finset (Finset Q),
          (∀ I : Finset Q, (blockGraph d s k Q).IsIndepSet (I : Set Q) → ∃ C ∈ 𝒞, I ⊆ C) ∧
          (∀ C ∈ 𝒞, (C.card : ℝ) ≤ 3 * (m : ℝ) ^ (d - 1)) ∧
          (𝒞.card : ℝ) ≤
            Real.exp (c₁ * (m : ℝ) ^ (d - 1) / ((tupleSumFinset d k).card : ℝ) *
              (Real.log (Real.log (N : ℝ))) ^ 2) := by
  classical
  refine ⟨(2 * (d : ℝ) + 1) ^ 2, by positivity,
    max 16 ((2 * d + 1) * (d * (2 * d + 2) + 2) * (d - 1).factorial),
    fun k hk s m N Q hs hm hN hQcard hgen hsub ↦ ?_⟩
  have hk16 : 16 ≤ k := le_trans (le_max_left _ _) hk
  have hk_fac : (2 * d + 1) * (d * (2 * d + 2) + 2) * (d - 1).factorial ≤ k :=
    le_trans (le_max_right _ _) hk
  obtain ⟨hT1, hTu, hMb, _, hLLN1, hLLNk, _, hLLNu⟩ := param_log_bounds hd hk16 hs hm hN
  let T : ℝ := ((tupleSumFinset d k).card : ℝ); let M : ℝ := (m : ℝ) ^ (d - 1)
  let LLN : ℝ := Real.log (Real.log N); let G := blockGraph d s k Q; let thresh := 2 * m ^ (d - 1)
  let X : ℝ := (2 * d + 1) * (M / T) * LLN; let z : ℕ := Nat.floor X
  have hTp : 0 < T := by linarith only [hT1]
  have hMp : 0 < M := by
    linarith only [hMb, show (0 : ℝ) < 10 ^ 8 * (k : ℝ) ^ (8 * d) by positivity]
  have hMT : T ≤ M := by
    have hpow :=
      pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega) : (1 : ℝ) ≤ k) (by omega : d ≤ 8 * d)
    nlinarith only [hTu, hpow, hMb, show (0 : ℝ) ≤ (k : ℝ) ^ (8 * d) by positivity]
  have hd7 : (7 : ℝ) ≤ 2 * d + 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hX7 : 7 ≤ X := by
    have h1 : 7 ≤ (2 * (d : ℝ) + 1) * (M / T) := by nlinarith only [hd7, (one_le_div hTp).mpr hMT]
    dsimp [X]; nlinarith only [h1, hLLN1]
  have hXM : X ≤ M := by
    have hfp : (0 : ℝ) < (d - 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hTlb : (k : ℝ) ^ 2 / (d - 1).factorial ≤ T :=
      (div_le_div_of_nonneg_right (pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega))
        (by omega : 2 ≤ d - 1)) hfp.le).trans (pow_div_factorial_le_card_tupleSumFinset (by omega))
    have hprod : (2 * (d : ℝ) + 1) * LLN ≤ T := by
      have h1 : (2 * (d : ℝ) + 1) * LLN ≤ ((2 * d + 1) * (d * (2 * d + 2) + 2) : ℕ) * k :=
        (mul_le_mul_of_nonneg_left hLLNu
          (by positivity : (0 : ℝ) ≤ 2 * d + 1)).trans_eq (by push_cast; ring)
      have h2 : (((2 * d + 1) * (d * (2 * d + 2) + 2) * (d - 1).factorial : ℕ) : ℝ) ≤ k :=
        Nat.cast_le.mpr hk_fac
      have h3 : ((2 * d + 1) * (d * (2 * d + 2) + 2) : ℕ) * (k : ℝ) ≤
          (k : ℝ) ^ 2 / (d - 1).factorial := by
        rw [le_div_iff₀ hfp]; push_cast at h2 ⊢; nlinarith only [h2, Nat.cast_nonneg (α := ℝ) k]
      exact h1.trans (h3.trans hTlb)
    dsimp [X]; rw [show (2 * (d : ℝ) + 1) * (M / T) * LLN = M * ((2 * d + 1) * LLN / T) by ring]
    exact mul_le_of_le_one_right hMp.le ((div_le_one hTp).mpr hprod)
  have hz1 : 1 ≤ z := Nat.le_floor (by norm_num; linarith only [hX7])
  have hzX : (z : ℝ) ≤ X := Nat.floor_le (by linarith only [hX7])
  have hMN : M ≤ N := by rw [hN]; push_cast; exact le_mul_of_one_le_right hMp.le hT1
  have hzN : z ≤ N := Nat.cast_le.mp (hzX.trans (hXM.trans hMN))
  let 𝒞 : Finset (Finset Q) :=
    ((univ : Finset Q).powerset.filter fun S ↦ S.card ≤ z).image fun S ↦
      S ∪ reconContainer G thresh S
  refine ⟨𝒞, fun I hI ↦ ?_, fun C hC ↦ ?_, ?_⟩
  · let S := (runContainer G thresh I).1
    have hS_card : S.card ≤ z := by
      refine Nat.le_floor ?_; rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
      · rw [hS0]; simp; linarith only [hX7]
      · have hexp := containerStep_exp_bound (by omega) (by
          rw [hs]; have : 1 ≤ k ^ (2 * d) := Nat.one_le_pow _ _ (by omega); omega)
          (by omega) hm hgen hsub I (Fintype.card Q) univ hSpos
        change 2 * M < Real.exp (- ((S.card - 1 : ℕ) : ℝ) * (T / (2 * M))) *
          (univ : Finset Q).card at hexp
        rw [card_univ, Fintype.card_coe, hQcard, hN] at hexp
        have hdiv : 2 / T < Real.exp (- ((S.card - 1 : ℕ) : ℝ) * (T / (2 * M))) := by
          rw [div_lt_iff₀ hTp]
          rw [show Real.exp (- ((S.card - 1 : ℕ) : ℝ) * (T / (2 * M))) *
              (((m ^ (d - 1) * (tupleSumFinset d k).card : ℕ) : ℝ)) =
              (Real.exp (- ((S.card - 1 : ℕ) : ℝ) * (T / (2 * M))) * T) * M by
            push_cast; dsimp [M, T]; ring] at hexp
          exact lt_of_mul_lt_mul_right hexp hMp.le
        have hlog := Real.log_lt_log (div_pos (by norm_num) hTp) hdiv
        rw [Real.log_exp, Real.log_div (by norm_num) hTp.ne'] at hlog
        have hTkd : Real.log T ≤ d * Real.log k :=
          (Real.log_le_log hTp hTu).trans_eq (Real.log_pow _ _)
        have hS1lt : ((S.card - 1 : ℕ) : ℝ) * (T / (2 * M)) < d * Real.log k := by
          linarith only [hlog, hTkd, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
        have hS1bd : ((S.card - 1 : ℕ) : ℝ) ≤ 2 * d * (M / T) * LLN := by
          have hm1 : ((S.card - 1 : ℕ) : ℝ) ≤ (d * Real.log k) * (2 * M / T) := by
            have := mul_le_mul_of_nonneg_right hS1lt.le (by positivity : 0 ≤ 2 * M / T)
            rwa [mul_assoc, div_mul_div_cancel₀ (by positivity : (2 * M) ≠ 0),
              div_self hTp.ne', mul_one] at this
          exact (hm1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLLNk (by positivity)) (by positivity))).trans_eq (by ring)
        have hMT1 : 1 ≤ (M / T) * LLN := by nlinarith only [(one_le_div hTp).mpr hMT, hLLN1]
        have hcast : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
          rw [Nat.cast_sub hSpos, Nat.cast_one]
        have hXeq : X = 2 * d * (M / T) * LLN + (M / T) * LLN := by dsimp [X]; ring
        linarith only [hS1bd, hMT1, hcast, hXeq]
    refine ⟨S ∪ reconContainer G thresh S, mem_image.mpr
      ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S), hS_card⟩, rfl⟩, ?_⟩
    rw [reconContainer_runContainer_fst]; exact subset_runContainer_union hI thresh
  · rcases mem_image.mp hC with ⟨S, hS, rfl⟩
    have hSc : (S.card : ℝ) ≤ M := (Nat.cast_le.mpr (mem_filter.mp hS).2).trans (hzX.trans hXM)
    have hRc : ((reconContainer G thresh S).card : ℝ) ≤ 2 * M :=
      (Nat.cast_le.mpr (card_reconContainer_le G thresh S)).trans_eq
        (by dsimp [thresh, M]; push_cast; ring)
    have hu : ((S ∪ reconContainer G thresh S).card : ℝ) ≤
        S.card + (reconContainer G thresh S).card := by
      exact_mod_cast card_union_le S (reconContainer G thresh S)
    linarith only [hSc, hRc, hu]
  · have hfilt : ((univ : Finset Q).powerset.filter fun S ↦ S.card ≤ z) =
        (range (z + 1)).biUnion fun i ↦ (univ : Finset Q).powersetCard i := by
      ext S; simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_biUnion, mem_range,
        mem_powersetCard, Nat.lt_succ_iff]
      exact ⟨fun h ↦ ⟨S.card, h, rfl⟩, fun ⟨_, hi, heq⟩ ↦ heq ▸ hi⟩
    have hcsum : (𝒞.card : ℝ) ≤ ∑ i ∈ range (z + 1), (N.choose i : ℝ) := by
      exact_mod_cast (card_image_le.trans (by
        rw [hfilt]; exact card_biUnion_le.trans_eq (sum_congr rfl fun _ _ ↦ by
          rw [card_powersetCard, card_univ, Fintype.card_coe, hQcard])))
    have hzMT : M / T ≤ z := by
      have hzh : X / 2 ≤ z := by
        have := Nat.lt_floor_add_one X; dsimp [z]; linarith only [this, hX7]
      have hmt := mul_le_mul_of_nonneg_left hLLN1 (div_nonneg hMp.le hTp.le)
      dsimp [X] at hzh; nlinarith only [hzh, hd7, hmt, hLLN1]
    have hzp : (0 : ℝ) < z := Nat.cast_pos.mpr hz1
    have hbase : Real.exp 1 * N / z ≤ (k : ℝ) ^ (2 * d + 1) := by
      have h1 : Real.exp 1 * N / z ≤ Real.exp 1 * (M * T) / (M / T) := by
        rw [show (N : ℝ) = M * T by rw [hN]; push_cast; rfl]
        exact div_le_div_of_nonneg_left (by positivity) (div_pos hMp hTp) hzMT
      have hk16r : (16 : ℝ) ≤ k := by exact_mod_cast hk16
      have h3 : Real.exp 1 * T ^ 2 ≤ (k : ℝ) * ((k : ℝ) ^ d) ^ 2 :=
        mul_le_mul (by linarith only [hk16r, Real.exp_one_lt_d9])
          (pow_le_pow_left₀ hTp.le hTu 2) (by positivity) (by positivity)
      exact ((h1.trans_eq (by field_simp [hMp.ne', hTp.ne'])).trans h3).trans_eq
        (by rw [← pow_mul, ← pow_succ']; congr 1; omega)
    have hbp : 0 < Real.exp 1 * N / z := by
      have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (hz1.trans hzN); positivity
    have hlogb : Real.log (Real.exp 1 * N / z) ≤ (2 * d + 1) * LLN :=
      (Real.log_le_log hbp hbase).trans
        (by rw [Real.log_pow]; push_cast; exact mul_le_mul_of_nonneg_left hLLNk (by positivity))
    have hexpb : (Real.exp 1 * N / z) ^ z ≤ Real.exp ((2 * d + 1) ^ 2 * M / T * LLN ^ 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbp, mul_comm]; refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul hzX hlogb (Real.log_nonneg (by
        rw [le_div_iff₀ hzp]
        have hzNr : (z : ℝ) ≤ N := Nat.cast_le.mpr hzN
        have he1 : 1 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        nlinarith only [hzNr, he1, hzp])) (by linarith only [hX7])
      exact hmul.trans_eq (by dsimp [X]; ring)
    exact hcsum.trans ((sum_range_choose_le_exp_mul_div_pow hz1 hzN).trans hexpb)

/-! ### 4. Random Sparsification and Induced Independence Number -/

private lemma bernoulli_p_le_inv_T32 {N n_k : ℕ} {T : ℝ} {p : unitInterval} (hN : 0 < (N : ℝ))
    (hT32 : 0 < T ^ ((3 : ℝ) / 2)) (hnk : n_k = Nat.floor ((N : ℝ) / (400 * T ^ ((3 : ℝ) / 2))))
    (hp : (p : ℝ) = 4 * (n_k : ℝ) / (N : ℝ)) : (p : ℝ) ≤ 1 / (100 * T ^ ((3 : ℝ) / 2)) := by
  have hle : (n_k : ℝ) ≤ (N : ℝ) / (400 * T ^ ((3 : ℝ) / 2)) := hnk ▸ Nat.floor_le (by positivity)
  rw [hp, div_le_div_iff₀ hN (by positivity)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num))
    (by positivity)).trans_eq (by field_simp [hT32.ne']; ring)

private lemma bernoulli_real_add_compl {V : Type*} (Q : Finset V) (p : unitInterval)
    (E : Set (Q → Bool)) :
    (bernoulliHomMeasure Q p).real E + (bernoulliHomMeasure Q p).real Eᶜ = 1 := by
  have hm : MeasurableSet E := by rw [measurableSpace_pi_bool_eq_top]; trivial
  rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top _ _)
    (measure_ne_top _ _), measure_add_measure_compl hm, measure_univ, ENNReal.toReal_one]

/-- Random sparsification independence-number bound: sampling vertices of `Q` independently at
rate `p = 4 n_k / N` yields an induced subgraph of `blockGraph d s k Q` whose independence number
is at most `10 c₁ m ^ (d - 1) / |T_k| * (log log N) ^ 2` with probability at least `3 / 4`. -/
theorem prob_indepNum_le_alpha_ge {d : ℕ} (hd : 3 ≤ d) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ (s m N n_k : ℕ) (p : unitInterval) (Q : Finset (EuclideanSpace ℝ (Fin d))),
        s = 100 * k ^ (2 * d) →
        m = s ^ k →
        N = m ^ (d - 1) * (tupleSumFinset d k).card →
        n_k = Nat.floor ((N : ℝ) / (400 * ((tupleSumFinset d k).card : ℝ) ^ ((3 : ℝ) / 2))) →
        (p : ℝ) = 4 * (n_k : ℝ) / (N : ℝ) →
        Q.card = N →
        (∀ x ∈ Q, IsGenericCubePoint d m x) →
        (∀ B' ∈ subBlockFamily d s k, ∀ x ∈ Q, ∀ y ∈ Q, x ∈ B' → y ∈ B' → x = y) →
        (3 : ℝ) / 4 ≤
          (bernoulliHomMeasure Q p).real
            {ω | (((blockGraph d s k Q).induce
              (bernoulliSubset univ ω : Set Q)).indepNum : ℝ) ≤
              10 * c₁ * (m : ℝ) ^ (d - 1) / ((tupleSumFinset d k).card : ℝ) *
                (Real.log (Real.log (N : ℝ))) ^ 2} := by
  classical
  obtain ⟨c₀, _, k₁, hk₁⟩ := exists_container_family hd
  let c₁ : ℝ := max c₀ 1; have hc₁ : 1 ≤ c₁ := le_max_right _ _
  refine ⟨c₁, by linarith only [hc₁], max k₁ 16,
    fun k hk s m N n_k p Q hs hm hN hn_k hp hQcard hgen hsub ↦ ?_⟩
  obtain ⟨𝒞, h𝒞_cov, h𝒞_size, h𝒞_card0⟩ :=
    hk₁ k (le_trans (le_max_left _ _) hk) s m N Q hs hm hN hQcard hgen hsub
  have hk16 : 16 ≤ k := le_trans (le_max_right _ _) hk
  obtain ⟨hT1, hTu, hMb, _, hLLN1, _, _, _⟩ := param_log_bounds hd hk16 hs hm hN
  let T : ℝ := ((tupleSumFinset d k).card : ℝ); let M : ℝ := (m : ℝ) ^ (d - 1)
  let LLN : ℝ := Real.log (Real.log (N : ℝ)); let α : ℝ := 10 * c₁ * M / T * LLN ^ 2
  have hTp : 0 < T := by linarith only [hT1]
  have hM_pos : 0 < M := by
    linarith only [hMb, show (0 : ℝ) < 10 ^ 8 * (k : ℝ) ^ (8 * d) by positivity]
  have hNp : 0 < (N : ℝ) := by rw [show (N : ℝ) = M * T by rw [hN]; push_cast; rfl]; positivity
  have h𝒞_card : (𝒞.card : ℝ) ≤ Real.exp (c₁ * M / T * LLN ^ 2) :=
    h𝒞_card0.trans (Real.exp_le_exp.mpr (((show c₀ * M / T * LLN ^ 2 =
      c₀ * (M / T * LLN ^ 2) by ring).trans_le (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (by positivity))).trans_eq (by ring)))
  have hpub := bernoulli_p_le_inv_T32 hNp (by positivity : 0 < T ^ ((3 : ℝ) / 2)) hn_k hp
  have hlam : ∀ C ∈ 𝒞, 2 * ((p : ℝ) * C.card) ≤ α := fun C hC ↦ by
    have hT_le : T ≤ T ^ ((3 : ℝ) / 2) :=
      (Real.rpow_one T).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num))
    have h1 : 2 * ((p : ℝ) * C.card) ≤ (6 / 100) * (M / T) := calc
      _ ≤ 2 * (1 / (100 * T ^ ((3 : ℝ) / 2)) * (3 * M)) := by gcongr; exact h𝒞_size C hC
      _ = (6 / 100) * (M / T ^ ((3 : ℝ) / 2)) := by ring
      _ ≤ (6 / 100) * (M / T) := by gcongr
    have hcoef : (6 : ℝ) / 100 ≤ 10 * c₁ * LLN ^ 2 := by
      nlinarith only [hc₁, one_le_pow₀ hLLN1 (n := 2)]
    exact h1.trans
      ((mul_le_mul_of_nonneg_right hcoef (by positivity)).trans_eq (by dsimp [α]; ring))
  have hunion : (bernoulliHomMeasure Q p).real
      {ω | ∃ C ∈ 𝒞, α ≤ ((bernoulliSubset C ω).card : ℝ)} ≤ 1 / 4 := by
    refine (bernoulliHomMeasure_real_exists_card_bernoulliSubset_ge_le p 𝒞 hlam).trans ?_
    have hk_MT : (k : ℝ) ≤ M / T := (le_div_iff₀ hTp).mpr <| by
      have h1 : (k : ℝ) * T ≤ (k : ℝ) ^ (8 * d) := ((mul_le_mul_of_nonneg_left hTu
        (Nat.cast_nonneg k)).trans_eq (pow_succ' _ _).symm).trans
        (pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega)) (by omega))
      linarith only [h1, hMb, show (0 : ℝ) ≤ (k : ℝ) ^ (8 * d) by positivity]
    let B : ℝ := c₁ * M / T * LLN ^ 2
    have hB3 : 3 ≤ B := by
      have h3 : 3 ≤ c₁ * (M / T) := by nlinarith only [hc₁, (Nat.cast_le.mpr hk16).trans hk_MT]
      rw [show B = (c₁ * (M / T)) * LLN ^ 2 by dsimp [B]; ring]
      nlinarith only [h3, one_le_pow₀ hLLN1 (n := 2)]
    have hBexp : B + (-α / 6) ≤ -2 := by
      have heq : B + (-α / 6) = -(2 / 3) * B := by dsimp [B, α]; ring
      linarith only [hB3, heq]
    exact (mul_le_mul_of_nonneg_right h𝒞_card (Real.exp_pos (-α / 6)).le).trans
      ((Real.exp_add B (-α / 6)).symm.trans_le
        ((Real.exp_le_exp.mpr hBexp).trans exp_neg_two_lt_quarter.le))
  let E : Set (Q → Bool) := {ω | (((blockGraph d s k Q).induce
    (bernoulliSubset univ ω : Set Q)).indepNum : ℝ) ≤ α}
  have hEc : Eᶜ ⊆ {ω | ∃ C ∈ 𝒞, α ≤ ((bernoulliSubset C ω).card : ℝ)} := fun ω hω ↦ by
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    obtain ⟨I₀, hI₀⟩ := ((blockGraph d s k Q).induce
      (bernoulliSubset univ ω : Set Q)).exists_isNIndepSet_indepNum
    let I : Finset Q := I₀.map ⟨Subtype.val, Subtype.val_injective⟩
    obtain ⟨C, hC, hIC⟩ := h𝒞_cov I fun u hu v hv hne hadj ↦ by
      rcases mem_map.mp hu with ⟨u', hu', rfl⟩; rcases mem_map.mp hv with ⟨v', hv', rfl⟩
      exact hI₀.isIndepSet hu' hv' (fun h ↦ hne (congrArg Subtype.val h)) hadj
    refine ⟨C, hC, hω.le.trans ?_⟩; rw [← hI₀.card_eq]
    exact_mod_cast (card_map _).symm.trans_le (card_le_card fun x hx ↦ by
      rcases mem_map.mp hx with ⟨x', hx', rfl⟩
      exact mem_filter.mpr ⟨hIC hx, (mem_filter.mp x'.2).2⟩)
  change (3 : ℝ) / 4 ≤ (bernoulliHomMeasure Q p).real E
  linarith only [(measureReal_mono hEc).trans hunion, bernoulli_real_add_compl Q p E]

/-! ### 5. Box-Delaunay Graphs with Small Independence Number -/

private noncomputable def shiftVec (d : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ if i.val = 0 then t else 0

private lemma boxDelaunayGraph_indepNum_disjoint_slices {d m q : ℕ} (hd : 1 ≤ d)
    (P_fn : ℕ → Finset (EuclideanSpace ℝ (Fin d)))
    (hslice : ∀ j < q, ∀ x ∈ P_fn j,
      (j : ℝ) * ((m : ℝ) + 1) < x ⟨0, hd⟩ ∧ x ⟨0, hd⟩ < (j : ℝ) * ((m : ℝ) + 1) + m) :
    (boxDelaunayGraph ((range q).biUnion P_fn)).indepNum ≤
      ∑ j ∈ range q, (boxDelaunayGraph (P_fn j)).indepNum := by
  classical
  obtain ⟨I, hI⟩ := (boxDelaunayGraph ((range q).biUnion P_fn)).exists_isNIndepSet_indepNum
  let I_j (j : ℕ) : Finset (P_fn j) :=
    (P_fn j).attach.filter fun x ↦ (x : EuclideanSpace ℝ (Fin d)) ∈ I.image Subtype.val
  have hI_j : ∀ j ∈ range q, (boxDelaunayGraph (P_fn j)).IsIndepSet (I_j j : Set (P_fn j)) :=
    fun j hj x hx y hy hxy h ↦ by
      rcases (boxDelaunayGraph_adj x y).mp h with ⟨_, B, hB⟩
      rcases mem_image.mp (mem_filter.mp hx).2 with ⟨x', hx', hxx'⟩
      rcases mem_image.mp (mem_filter.mp hy).2 with ⟨y', hy', hyy'⟩
      have hx'y' : x' ≠ y' :=
        fun e ↦ hxy (Subtype.ext (hxx'.symm.trans ((congrArg Subtype.val e).trans hyy')))
      refine hI.isIndepSet hx' hy' hx'y' (boxDelaunayGraph_adj_of_box hx'y' (AxisBox.span x.1 y.1)
        (hxx' ▸ AxisBox.left_mem_span _ _) (hyy' ▸ AxisBox.right_mem_span _ _) fun z hzP hzsp ↦ ?_)
      rcases mem_biUnion.mp hzP with ⟨l, hl, hzl⟩
      have hlj : l = j := by
        by_contra hne; have bx := hslice j (mem_range.mp hj) x.1 x.2
        have by_ := hslice j (mem_range.mp hj) y.1 y.2; have bz := hslice l (mem_range.mp hl) z hzl
        have hzc := hzsp ⟨0, hd⟩; rw [AxisBox.lower_span, AxisBox.upper_span] at hzc
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        rcases lt_trichotomy l j with hlt | rfl | hgt
        · nlinarith only [lt_min bx.1 by_.1, bz.2, hzc.1, hm0,
            (by exact_mod_cast Nat.succ_le_of_lt hlt : (l : ℝ) + 1 ≤ j)]
        · exact hne rfl
        · nlinarith only [max_lt bx.2 by_.2, bz.1, hzc.2, hm0,
            (by exact_mod_cast Nat.succ_le_of_lt hgt : (j : ℝ) + 1 ≤ l)]
      subst hlj
      have hzin : z ∈ (B : Set _) ∩ (P_fn l : Set _) := ⟨AxisBox.span_subset
        (show x.1 ∈ (B : Set _) ∩ (P_fn l : Set _) by rw [hB]; exact Or.inl rfl).1
        (show y.1 ∈ (B : Set _) ∩ (P_fn l : Set _) by rw [hB]; exact Or.inr rfl).1 hzsp, hzl⟩
      rw [hB] at hzin
      rcases hzin with rfl | rfl <;> [exact Or.inl hxx'.symm; exact Or.inr hyy'.symm]
  have hcov : I.image Subtype.val ⊆ (range q).biUnion fun j ↦ (I_j j).image Subtype.val :=
    fun z hz ↦ by
      rcases mem_image.mp hz with ⟨z', hz', rfl⟩; rcases mem_biUnion.mp z'.2 with ⟨j, hj, hzj⟩
      exact mem_biUnion.mpr ⟨j, hj, mem_image.mpr ⟨⟨z', hzj⟩,
        mem_filter.mpr ⟨mem_attach _ _, mem_image.mpr ⟨z', hz', rfl⟩⟩, rfl⟩⟩
  rw [← hI.card_eq, ← card_image_of_injective I Subtype.val_injective]
  exact (card_le_card hcov).trans (card_biUnion_le.trans
    ((sum_congr rfl fun _ _ ↦ card_image_of_injective _ Subtype.val_injective).trans_le
      (sum_le_sum fun j hj ↦ (hI_j j hj).card_le_indepNum)))

private lemma boxDelaunayGraph_indepNum_image_add_le {d : ℕ}
    (P : Finset (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) :
    (boxDelaunayGraph (P.image (· + v))).indepNum ≤ (boxDelaunayGraph P).indepNum := by
  classical
  have hm : ∀ x : P.image (· + v), x.1 - v ∈ P := fun x ↦ by
    rcases mem_image.mp x.2 with ⟨y, hy, hyx⟩; rwa [← hyx, add_sub_cancel_right]
  let f : P.image (· + v) ↪ P := ⟨fun x ↦ ⟨x.1 - v, hm x⟩,
    fun _ _ h ↦ Subtype.ext (sub_left_inj.mp (congrArg (fun z : P ↦ z.1) h))⟩
  refine indepNum_le_of_emb f fun x y hxy hadj ↦ ?_
  rcases (boxDelaunayGraph_adj (f x) (f y)).mp hadj with ⟨_, B, hB⟩
  let B' : AxisBox d := ⟨fun i ↦ B.lower i + v i, fun i ↦ B.upper i + v i,
    fun i ↦ add_le_add (B.lower_le_upper i) le_rfl⟩
  have hsh : ∀ w, w ∈ B' ↔ w - v ∈ B := fun w ↦ forall_congr' fun i ↦ by
    simp only [PiLp.sub_apply]; constructor <;> intro h <;> exact ⟨by linarith, by linarith⟩
  refine boxDelaunayGraph_adj_of_box hxy B'
    ((hsh x.1).mpr (show x.1 - v ∈ (B : Set _) ∩ (P : Set _) by rw [hB]; exact Or.inl rfl).1)
    ((hsh y.1).mpr (show y.1 - v ∈ (B : Set _) ∩ (P : Set _) by rw [hB]; exact Or.inr rfl).1)
    fun z hzP hzB' ↦ ?_
  have hzm : z - v ∈ (B : Set _) ∩ (P : Set _) := ⟨(hsh z).mp hzB', hm ⟨z, hzP⟩⟩
  rw [hB] at hzm; rcases hzm with h | h <;>
    [exact Or.inl (sub_left_inj.mp h); exact Or.inr (sub_left_inj.mp h)]

private lemma boxDelaunayGraph_indepNum_mono {d : ℕ}
    {R P : Finset (EuclideanSpace ℝ (Fin d))} (hRP : R ⊆ P) :
    (boxDelaunayGraph R).indepNum ≤ (boxDelaunayGraph P).indepNum := by
  classical
  let emb : R ↪ P :=
    ⟨fun x ↦ ⟨x.1, hRP x.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun z : P ↦ z.1) h)⟩
  refine indepNum_le_of_emb emb fun x y hxy hadj ↦ ?_
  rcases (boxDelaunayGraph_adj (emb x) (emb y)).mp hadj with ⟨_, B, hB⟩
  refine boxDelaunayGraph_adj_of_box hxy B
    (show x.1 ∈ (B : Set _) ∩ (P : Set _) by rw [hB]; exact Or.inl rfl).1
    (show y.1 ∈ (B : Set _) ∩ (P : Set _) by rw [hB]; exact Or.inr rfl).1 fun z hzR hzB ↦ ?_
  have hzm : z ∈ (B : Set _) ∩ (P : Set _) := ⟨hzB, hRP hzR⟩; rw [hB] at hzm; exact hzm

private noncomputable def scaleNk (d k : ℕ) : ℕ :=
  let s := 100 * k ^ (2 * d); let m := s ^ k; let N := m ^ (d - 1) * (tupleSumFinset d k).card
  Nat.floor ((N : ℝ) / (400 * ((tupleSumFinset d k).card : ℝ) ^ ((3 : ℝ) / 2)))

private lemma scaleNk_eq {d k s m N : ℕ} (hs : s = 100 * k ^ (2 * d)) (hm : m = s ^ k)
    (hN : N = m ^ (d - 1) * (tupleSumFinset d k).card) :
    scaleNk d k =
      Nat.floor ((N : ℝ) / (400 * ((tupleSumFinset d k).card : ℝ) ^ ((3 : ℝ) / 2))) := by
  subst hs hm hN; rfl

private lemma four_le_scaleNk {d k s m N : ℕ} (hd : 3 ≤ d) (hk : 16 ≤ k)
    (hs : s = 100 * k ^ (2 * d)) (hm : m = s ^ k)
    (hN : N = m ^ (d - 1) * (tupleSumFinset d k).card) : 4 ≤ scaleNk d k := by
  obtain ⟨hT1, hTu, hMb, _, _, _, _, _⟩ := param_log_bounds hd hk hs hm hN
  let T : ℝ := ((tupleSumFinset d k).card : ℝ)
  have hT32 : T ^ ((3 : ℝ) / 2) ≤ (k : ℝ) ^ (2 * d) :=
    ((Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)).trans_eq (Real.rpow_natCast T 2)).trans
      ((pow_le_pow_left₀ (by positivity) hTu 2).trans_eq (by rw [← pow_mul]; congr 1; omega))
  rw [scaleNk_eq hs hm hN]; refine Nat.le_floor ?_; rw [le_div_iff₀ (by positivity)]
  have hNe : (N : ℝ) = (m : ℝ) ^ (d - 1) * T := by rw [hN]; push_cast; rfl
  have hk28 : (k : ℝ) ^ (2 * d) ≤ (k : ℝ) ^ (8 * d) :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega)) (by omega)
  have hM4 : 1600 * T ^ ((3 : ℝ) / 2) ≤ (m : ℝ) ^ (d - 1) := by
    nlinarith only [hT32, hk28, hMb, show (0 : ℝ) ≤ (k : ℝ) ^ (2 * d) by positivity]
  linarith only [hNe, hM4.trans (le_mul_of_one_le_right (by positivity) hT1)]

private lemma scaleNk_step_bounds {d k s m N s1 m1 N1 : ℕ}
    (hd : 3 ≤ d) (hk : 16 ≤ k) (hk2d : 2 ^ d ≤ k) (hs : s = 100 * k ^ (2 * d)) (hm : m = s ^ k)
    (hN : N = m ^ (d - 1) * (tupleSumFinset d k).card) (hs1 : s1 = 100 * (k + 1) ^ (2 * d))
    (hm1 : m1 = s1 ^ (k + 1)) (hN1 : N1 = m1 ^ (d - 1) * (tupleSumFinset d (k + 1)).card) :
    scaleNk d k + 1 ≤ scaleNk d (k + 1) ∧ (scaleNk d (k + 1) : ℝ) ≤ (N : ℝ) ^ 4 := by
  obtain ⟨hT1, _, hMb, _, _, _, _, _⟩ := param_log_bounds hd hk hs hm hN
  obtain ⟨hT11, hT1u, _, _, _, _, _, _⟩ := param_log_bounds hd (by omega) hs1 hm1 hN1
  let T : ℝ := ((tupleSumFinset d k).card : ℝ); let M : ℝ := (m : ℝ) ^ (d - 1)
  let T1 : ℝ := ((tupleSumFinset d (k + 1)).card : ℝ); let M1 : ℝ := (m1 : ℝ) ^ (d - 1)
  have hT32 : 1 ≤ T ^ ((3 : ℝ) / 2) := Real.one_le_rpow hT1 (by norm_num)
  have hT1_32 : 1 ≤ T1 ^ ((3 : ℝ) / 2) := Real.one_le_rpow hT11 (by norm_num)
  have hk1r : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (by omega)
  have hk2 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by push_cast; linarith only [hk1r]
  have hsr : (s : ℝ) = 100 * (k : ℝ) ^ (2 * d) := by rw [hs]; push_cast; rfl
  have hs1r : (s1 : ℝ) = 100 * ((k : ℝ) + 1) ^ (2 * d) := by rw [hs1]; push_cast; rfl
  have hs1g : (1 : ℝ) ≤ s := by have := one_le_pow₀ hk1r (n := 2 * d); rw [hsr]; linarith
  have hNe : (N : ℝ) = M * T := by rw [hN]; push_cast; rfl
  have hN1e : (N1 : ℝ) = M1 * T1 := by rw [hN1]; push_cast; rfl
  have h2k2d : (2 : ℝ) ^ (2 * d) * (k : ℝ) ^ (2 * d) ≤ ((k : ℝ) ^ (2 * d)) ^ 2 := by
    have h2 : (2 : ℝ) ^ (2 * d) ≤ (k : ℝ) ^ 2 := by
      rw [mul_comm 2 d, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk2d : (2 : ℝ) ^ d ≤ k) 2
    rw [sq]; exact mul_le_mul_of_nonneg_right
      (h2.trans (pow_le_pow_right₀ hk1r (by omega))) (by positivity)
  rw [scaleNk_eq hs hm hN, scaleNk_eq hs1 hm1 hN1]; constructor
  · have hTT1 : T ≤ T1 := by
      dsimp [T, T1]; exact_mod_cast (by
        rw [card_tupleSumFinset (by omega), card_tupleSumFinset (by omega)]
        exact Nat.choose_le_choose (d - 1) (by omega))
    have hmm1 : (m : ℝ) * s ≤ m1 := by
      have hs_le : s ≤ s1 := by rw [hs, hs1]; gcongr; omega
      exact_mod_cast (by rw [hm, hm1, pow_succ]; gcongr : m * s ≤ m1)
    have hMM1 : M * (s : ℝ) ^ 2 ≤ M1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1g (by omega)) (by positivity)).trans
        ((mul_pow _ _ _).symm.trans_le (pow_le_pow_left₀ (by positivity) hmm1 _))
    have hT1ub : T1 ^ ((3 : ℝ) / 2) ≤ (2 * (k : ℝ)) ^ (2 * d) :=
      ((Real.rpow_le_rpow_of_exponent_le hT11 (by norm_num)).trans_eq
        (Real.rpow_natCast T1 2)).trans ((pow_le_pow_left₀ (by positivity) hT1u 2).trans
        ((pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hk2 d) 2).trans_eq
          (by rw [← pow_mul]; congr 1; omega)))
    have hssq : 4 * (2 * (k : ℝ)) ^ (2 * d) ≤ (s : ℝ) ^ 2 := by
      rw [mul_pow, hsr]; linarith only [h2k2d, sq_nonneg ((k : ℝ) ^ (2 * d)),
        show (100 * (k : ℝ) ^ (2 * d)) ^ 2 = 10000 * ((k : ℝ) ^ (2 * d)) ^ 2 by ring]
    have hmain : (N : ℝ) * 4 ≤ (N1 : ℝ) / T1 ^ ((3 : ℝ) / 2) := by
      rw [le_div_iff₀ (by linarith only [hT1_32]), hNe, hN1e]
      calc M * T * 4 * T1 ^ ((3 : ℝ) / 2) = (M * T) * (4 * T1 ^ ((3 : ℝ) / 2)) := by ring
        _ ≤ (M * T) * (s : ℝ) ^ 2 := by
            gcongr; exact (mul_le_mul_of_nonneg_left hT1ub (by norm_num)).trans hssq
        _ ≤ M1 * T1 := (show (M * T) * (s : ℝ) ^ 2 = M * (s : ℝ) ^ 2 * T by ring).symm ▸ by gcongr
    have hNg : 400 ≤ (N : ℝ) := by
      have hM4 : 400 ≤ M := by linarith only [hMb, (one_le_pow₀ hk1r : (1 : ℝ) ≤ (k : ℝ) ^ (8 * d))]
      rw [hNe]; exact hM4.trans (le_mul_of_one_le_right (by linarith only [hM4]) hT1)
    have hdiv1 : (N : ℝ) / (400 * T ^ ((3 : ℝ) / 2)) ≤ (N : ℝ) / 400 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hT32])
    have hdiv2 : (N : ℝ) * 4 / 400 ≤ (N1 : ℝ) / (400 * T1 ^ ((3 : ℝ) / 2)) :=
      (div_le_div_of_nonneg_right hmain (by norm_num)).trans_eq (by ring)
    refine Nat.le_floor ?_; push_cast
    linarith only [Nat.floor_le (by positivity : 0 ≤ (N : ℝ) / (400 * T ^ ((3 : ℝ) / 2))),
      hdiv1, hNg, hdiv2]
  · have hnk1_le : (Nat.floor ((N1 : ℝ) / (400 * T1 ^ ((3 : ℝ) / 2))) : ℝ) ≤ N1 :=
      (Nat.floor_le (by positivity)).trans (div_le_self (by positivity) (by linarith only [hT1_32]))
    have hs1s2 : (s1 : ℝ) ≤ (s : ℝ) ^ 2 := by
      rw [hsr, hs1r]
      have h1 : 100 * ((k : ℝ) + 1) ^ (2 * d) ≤ 100 * (2 * (k : ℝ)) ^ (2 * d) := by
        gcongr; push_cast at hk2; exact hk2
      rw [mul_pow] at h1; linarith only [h1, h2k2d, sq_nonneg ((k : ℝ) ^ (2 * d)),
        show (100 * (k : ℝ) ^ (2 * d)) ^ 2 = 10000 * ((k : ℝ) ^ (2 * d)) ^ 2 by ring]
    have hmm3 : (m1 : ℝ) ≤ (m : ℝ) ^ 3 := by
      rw [hm, hm1]; push_cast
      exact ((pow_le_pow_left₀ (by positivity) hs1s2 _).trans_eq (pow_mul _ _ _).symm).trans
        ((pow_le_pow_right₀ hs1g (by omega : 2 * (k + 1) ≤ 3 * k)).trans_eq
          (by rw [mul_comm 3 k, pow_mul]))
    have hMM3 : M1 ≤ M ^ 3 :=
      (pow_le_pow_left₀ (by positivity) hmm3 _).trans_eq (by rw [← pow_mul, mul_comm 3, pow_mul])
    have hT1M : T1 ≤ M := by
      have h2 : (2 * (k : ℝ)) ^ d ≤ s := by
        rw [mul_pow, hsr]
        have hm : (2 : ℝ) ^ d * (k : ℝ) ^ d ≤ (k : ℝ) ^ (2 * d) :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hk2d : (2 : ℝ) ^ d ≤ k)
            (by positivity)).trans ((pow_succ' (k : ℝ) d).symm.trans_le
            (pow_le_pow_right₀ hk1r (by omega)))
        linarith only [hm, show (0 : ℝ) ≤ (k : ℝ) ^ (2 * d) by positivity]
      have h3 : (s : ℝ) ≤ M := by
        dsimp [M]; rw [hm]; push_cast; rw [← pow_mul]
        exact (pow_one (s : ℝ)).symm.trans_le
          (pow_le_pow_right₀ hs1g (Nat.mul_pos (by omega) (by omega)))
      exact hT1u.trans ((pow_le_pow_left₀ (by positivity) hk2 d).trans (h2.trans h3))
    have hN1M4 : (N1 : ℝ) ≤ M ^ 4 := by
      rw [hN1e]; exact (mul_le_mul hMM3 hT1M (by positivity) (by positivity)).trans_eq (by ring)
    have hMN : M ≤ N := by rw [hNe]; exact le_mul_of_one_le_right (by positivity) hT1
    exact hnk1_le.trans (hN1M4.trans (pow_le_pow_left₀ (by positivity) hMN 4))

private lemma exists_base_pointSet {d : ℕ} (hd : 3 ≤ d) {c₁ : ℝ} {k s m N : ℕ} (hk16 : 16 ≤ k)
    (hs : s = 100 * k ^ (2 * d)) (hm : m = s ^ k)
    (hN : N = m ^ (d - 1) * (tupleSumFinset d k).card)
    (hprob : ∀ (p : unitInterval) (Q : Finset (EuclideanSpace ℝ (Fin d))),
      (p : ℝ) = 4 * (scaleNk d k : ℝ) / (N : ℝ) → Q.card = N →
      (∀ x ∈ Q, IsGenericCubePoint d m x) →
      (∀ B' ∈ subBlockFamily d s k, ∀ x ∈ Q, ∀ y ∈ Q, x ∈ B' → y ∈ B' → x = y) →
      (3 : ℝ) / 4 ≤ (bernoulliHomMeasure Q p).real
        {ω | (((blockGraph d s k Q).induce (bernoulliSubset univ ω : Set Q)).indepNum : ℝ) ≤
          10 * c₁ * (m : ℝ) ^ (d - 1) / ((tupleSumFinset d k).card : ℝ) *
            (Real.log (Real.log (N : ℝ))) ^ 2}) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
      P.card = scaleNk d k ∧ (∀ x ∈ P, IsGenericCubePoint d m x) ∧
      ((boxDelaunayGraph P).indepNum : ℝ) ≤
        10 * c₁ * (m : ℝ) ^ (d - 1) / ((tupleSumFinset d k).card : ℝ) *
          (Real.log (Real.log (N : ℝ))) ^ 2 := by
  classical
  obtain ⟨hT1, _, hMb, _, _, _, _, _⟩ := param_log_bounds hd hk16 hs hm hN
  have hnk4 : 4 ≤ scaleNk d k := four_le_scaleNk hd hk16 hs hm hN
  let T : ℝ := ((tupleSumFinset d k).card : ℝ); have hTp : 0 < T := by linarith only [hT1]
  have hT32 : 1 ≤ T ^ ((3 : ℝ) / 2) := Real.one_le_rpow hT1 (by norm_num)
  have hMp : 0 < (m : ℝ) ^ (d - 1) := by
    linarith only [hMb, show (0 : ℝ) < 10 ^ 8 * (k : ℝ) ^ (8 * d) by positivity]
  have hNp : 0 < (N : ℝ) := by
    rw [show (N : ℝ) = (m : ℝ) ^ (d - 1) * T by rw [hN]; push_cast; rfl]; positivity
  have hnk_le : (scaleNk d k : ℝ) ≤ (N : ℝ) / (400 * T ^ ((3 : ℝ) / 2)) := by
    rw [scaleNk_eq hs hm hN]; exact Nat.floor_le (by positivity)
  have hp1 : 4 * (scaleNk d k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNp).mpr <|
    (mul_le_mul_of_nonneg_left hnk_le (by norm_num)).trans
      ((div_le_self hNp.le (by linarith only [hT32] : 1 ≤ 100 * T ^ ((3 : ℝ) / 2))).trans_eq'
        (by ring))
  let p : unitInterval := ⟨4 * (scaleNk d k : ℝ) / (N : ℝ), ⟨by positivity, hp1⟩⟩
  obtain ⟨Q, hQcard, hQgen, hQsub, hQtri⟩ := exists_pointset_blocks (d := d) (k := k)
    (s := s) (m := m) (n := N) (by omega) (by omega) hs.symm.le hm hN
  have hprob3 := hprob p Q rfl hQcard hQgen fun B' hB' x hxQ y hyQ hxB' hyB' ↦
    card_le_one.mp (hQsub B' hB') x (mem_filter.mpr ⟨hxQ, hxB'⟩) y (mem_filter.mpr ⟨hyQ, hyB'⟩)
  let 𝒯 : Finset (Finset Q) := (univ.powersetCard 3).filter fun t ↦
    ∃ B ∈ blockFamily d s k, ∀ x ∈ t, (x : EuclideanSpace ℝ (Fin d)) ∈ B
  have h𝒯_card : 𝒯.card ≤ 32 * (tupleSumFinset d k).card ^ 3 * N := by
    let mv : Finset Q → Finset (EuclideanSpace ℝ (Fin d)) := fun t ↦ t.image Subtype.val
    have hinj : Set.InjOn mv (𝒯 : Set (Finset Q)) := fun _ _ _ _ heq ↦
      map_injective ⟨Subtype.val, Subtype.val_injective⟩ (by simpa [mv, map_eq_image] using heq)
    refine (card_image_of_injOn hinj).symm.trans_le ((card_le_card fun u hu ↦ ?_).trans hQtri)
    rcases mem_image.mp hu with ⟨t, ht, rfl⟩; rcases mem_filter.mp ht with ⟨ht3, B, hB, htB⟩
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩, B, hB, fun x hx ↦ ?_⟩
    · rcases mem_image.mp hx with ⟨q, _, rfl⟩; exact q.2
    · rw [card_image_of_injective _ Subtype.val_injective, (mem_powersetCard.mp ht3).2]
    · rcases mem_image.mp hx with ⟨q, hq, rfl⟩; exact htB q hq
  let μ := bernoulliHomMeasure Q p
  let α : ℝ := 10 * c₁ * (m : ℝ) ^ (d - 1) / T * (Real.log (Real.log (N : ℝ))) ^ 2
  let E₁ : Set (Q → Bool) := {ω | 2 * (scaleNk d k : ℝ) ≤ ((bernoulliSubset univ ω).card : ℝ)}
  let E₂ : Set (Q → Bool) := {ω | ((𝒯.filter fun t ↦ ∀ x ∈ t, ω x = true).card : ℝ) < scaleNk d k}
  let E₃ : Set (Q → Bool) :=
    {ω | (((blockGraph d s k Q).induce (bernoulliSubset univ ω : Set Q)).indepNum : ℝ) ≤ α}
  have hE₁c : μ.real E₁ᶜ < 1 / 4 := by
    have heq : E₁ᶜ =
        {ω | ((bernoulliSubset univ ω).card : ℝ) < ((p : ℝ) * (univ : Finset Q).card) / 2} := by
      ext ω; simp only [E₁, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, card_univ,
        Fintype.card_coe, hQcard]
      rw [show ((p : ℝ) * N) / 2 = 2 * scaleNk d k by dsimp [p]; field_simp [hNp.ne']; ring]
    rw [heq]; dsimp [μ]
    refine (bernoulliHomMeasure_real_card_bernoulliSubset_lt_half_le_exp p univ).trans_lt ?_
    have hv : -((p : ℝ) * (univ : Finset Q).card) / 8 ≤ -2 := by
      simp only [card_univ, Fintype.card_coe, hQcard]
      rw [show (p : ℝ) * N = 4 * scaleNk d k by dsimp [p]; field_simp [hNp.ne']]
      have : (4 : ℝ) ≤ scaleNk d k := by exact_mod_cast hnk4
      linarith only [this]
    exact (Real.exp_le_exp.mpr hv).trans_lt exp_neg_two_lt_quarter
  have hE₂c : μ.real E₂ᶜ < 1 / 4 := by
    have hnkp : (0 : ℝ) < scaleNk d k := Nat.cast_pos.mpr (by omega)
    have hc3 : ∀ T' ∈ 𝒯, T'.card = 3 :=
      fun T' hT' ↦ (mem_powersetCard.mp (mem_filter.mp hT').1).2
    refine (le_trans (measureReal_mono (μ := μ) fun ω hω ↦ ?_)
      (bernoulliHomMeasure_real_card_filter_ge_le p 𝒯 hc3 hnkp)).trans_lt ?_
    · simp only [E₂, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω ⊢
      exact hω.trans_eq (congrArg Nat.cast (congrArg card (ext fun _ ↦ by simp only [mem_filter])))
    have h𝒯r : (𝒯.card : ℝ) ≤ 32 * T ^ 3 * (N : ℝ) := by dsimp [T]; exact_mod_cast h𝒯_card
    have hpub := bernoulli_p_le_inv_T32 (p := p) hNp (by positivity : 0 < T ^ ((3 : ℝ) / 2))
      (scaleNk_eq hs hm hN) rfl
    have hp3 : (p : ℝ) ^ 3 ≤
        (1 / (100 * T ^ ((3 : ℝ) / 2))) ^ 2 * (4 * (scaleNk d k : ℝ) / (N : ℝ)) :=
      (show (p : ℝ) ^ 3 = (p : ℝ) ^ 2 * (p : ℝ) by ring).trans_le
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.2.1 hpub 2) (by positivity))
    calc ((p : ℝ) ^ 3 * (𝒯.card : ℝ)) / (scaleNk d k : ℝ)
        ≤ ((1 / (100 * T ^ ((3 : ℝ) / 2))) ^ 2 * (4 * (scaleNk d k : ℝ) / (N : ℝ)) *
            (32 * T ^ 3 * (N : ℝ))) / (scaleNk d k : ℝ) := by gcongr
      _ = 128 / 10000 := by
          rw [div_pow, one_pow, mul_pow, rpow_three_halves_sq (by positivity)]
          field_simp [hTp.ne', hNp.ne', hnkp.ne']; norm_num
      _ < 1 / 4 := by norm_num
  have hE₃c : μ.real E₃ᶜ ≤ 1 / 4 := by linarith only [hprob3, bernoulli_real_add_compl Q p E₃]
  obtain ⟨ω, hω1, hω2, hω3⟩ := exists_of_bernoulliHomMeasure_real_compl_sum_lt_one p
    (E₁ := E₁) (E₂ := E₂) (E₃ := E₃) (by linarith only [hE₁c, hE₂c, hE₃c])
  let S₀ := bernoulliSubset univ ω; let 𝒯_ω := 𝒯.filter fun t ↦ ∀ x ∈ t, ω x = true
  have hS₀ : 2 * scaleNk d k ≤ S₀.card := by
    exact_mod_cast (by push_cast; exact hω1 : ((2 * scaleNk d k : ℕ) : ℝ) ≤ S₀.card)
  have h𝒯ω : 𝒯_ω.card ≤ scaleNk d k :=
    (Nat.cast_lt.mp (show (𝒯_ω.card : ℝ) < scaleNk d k from hω2)).le
  have ht_ne : ∀ t ∈ 𝒯_ω, t.Nonempty := fun t ht ↦ card_pos.mp (by
    rw [(mem_powersetCard.mp (mem_filter.mp (mem_filter.mp ht).1).1).2]; norm_num)
  let del : Finset Q := 𝒯_ω.attach.image fun t ↦ (ht_ne t.1 t.2).choose
  have hdel : del.card ≤ scaleNk d k := (card_image_le.trans (by rw [card_attach])).trans h𝒯ω
  have hS₁ : S₀.card - del.card ≤ (S₀ \ del).card := le_card_sdiff del S₀
  obtain ⟨S_k, hSk_sub, hSk_card⟩ :=
    exists_subset_card_eq (by omega : scaleNk d k ≤ (S₀ \ del).card)
  let P_k := S_k.image Subtype.val
  refine ⟨P_k, (card_image_of_injective _ Subtype.val_injective).trans hSk_card,
    fun x hx ↦ let ⟨q, _, hq⟩ := mem_image.mp hx; hq ▸ hQgen q.1 q.2, ?_⟩
  have hPk_blocks : ∀ B ∈ blockFamily d s k, ∀ x ∈ P_k, ∀ y ∈ P_k, ∀ z ∈ P_k,
      x ∈ B → y ∈ B → z ∈ B → x = y ∨ x = z ∨ y = z := by
    intro B hB x hxP y hyP z hzP hxB hyB hzB; by_contra! hne
    rcases mem_image.mp hxP with ⟨qx, hqx, rfl⟩; rcases mem_image.mp hyP with ⟨qy, hqy, rfl⟩
    rcases mem_image.mp hzP with ⟨qz, hqz, rfl⟩; let t : Finset Q := {qx, qy, qz}
    have htc : t.card = 3 := by
      have hxy : qx ≠ qy := fun h ↦ hne.1 (congrArg Subtype.val h)
      have hxz : qx ≠ qz := fun h ↦ hne.2.1 (congrArg Subtype.val h)
      have hyz : qy ≠ qz := fun h ↦ hne.2.2 (congrArg Subtype.val h)
      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; tauto), card_pair hyz]
    have hts : t ⊆ S_k := fun q hq ↦ by
      simp only [t, mem_insert, mem_singleton] at hq; rcases hq with rfl | rfl | rfl <;> assumption
    have htm : t ∈ 𝒯_ω := by
      refine mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ t, htc⟩, B, hB, fun q hq ↦ ?_⟩,
        fun q hq ↦ (mem_filter.mp (mem_sdiff.mp (hSk_sub (hts hq))).1).2⟩
      simp only [t, mem_insert, mem_singleton] at hq; rcases hq with rfl | rfl | rfl <;> assumption
    exact (mem_sdiff.mp (hSk_sub (hts (ht_ne t htm).choose_spec))).2
      (mem_image.mpr ⟨⟨t, htm⟩, mem_attach _ _, rfl⟩)
  exact (Nat.cast_le.mpr ((boxDelaunayGraph_indepNum_le_blockGraph_indepNum hPk_blocks).trans
    (blockGraph_indepNum_le_induce (image_subset_image (hSk_sub.trans sdiff_subset))))).trans hω3

private lemma final_asymptotic_bound {d k s m N n q : ℕ} {c₁ : ℝ}
    (hd : 3 ≤ d) (hc₁ : 0 < c₁) (hk16 : 16 ≤ k) (hs : s = 100 * k ^ (2 * d)) (hm : m = s ^ k)
    (hN : N = m ^ (d - 1) * (tupleSumFinset d k).card) (hnk_n : scaleNk d k ≤ n)
    (hn_lt : (n : ℝ) < (N : ℝ) ^ 4) (hq : q = n / scaleNk d k) :
    let D : ℝ := ((d * (2 * d + 2) : ℕ) : ℝ)
    let c : ℝ := 64000 * c₁ * (8 * D * ((d - 1).factorial : ℝ)) ^ (((d : ℝ) - 1) / 2)
    ((q + 1 : ℕ) : ℝ) * (10 * c₁ * (m : ℝ) ^ (d - 1) / ((tupleSumFinset d k).card : ℝ) *
      (Real.log (Real.log (N : ℝ))) ^ 2) ≤
      c * (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (((d : ℝ) + 3) / 2) /
        (Real.log (n : ℝ)) ^ (((d : ℝ) - 1) / 2) := by
  intro D c
  obtain ⟨hT1, hTu, hMb, hlogN, _, hLLNk, hlogNu, _⟩ := param_log_bounds hd hk16 hs hm hN
  have hd1 : 1 ≤ d := by omega
  have hnk4 : 4 ≤ scaleNk d k := four_le_scaleNk hd hk16 hs hm hN
  let T : ℝ := ((tupleSumFinset d k).card : ℝ); let M : ℝ := (m : ℝ) ^ (d - 1)
  have hTp : 0 < T := by linarith only [hT1]
  have hMp : 0 < M := by
    linarith only [hMb, show (0 : ℝ) < 10 ^ 8 * (k : ℝ) ^ (8 * d) by positivity]
  have hNe : (N : ℝ) = M * T := by rw [hN]; push_cast; rfl
  have hnk1 : (1 : ℝ) ≤ scaleNk d k := Nat.one_le_cast.mpr (by omega)
  have hnk_nr : (scaleNk d k : ℝ) ≤ n := Nat.cast_le.mpr hnk_n
  have hnp : (0 : ℝ) < n := by linarith only [hnk1, hnk_nr]
  have hN_nk : (N : ℝ) < 800 * T ^ ((3 : ℝ) / 2) * scaleNk d k := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) / (400 * T ^ ((3 : ℝ) / 2)))
    rw [← scaleNk_eq hs hm hN] at hlt
    linarith only [(div_lt_iff₀ (by positivity : 0 < 400 * T ^ ((3 : ℝ) / 2))).mp
      (by linarith only [hlt, hnk1] : (N : ℝ) / (400 * T ^ ((3 : ℝ) / 2)) < 2 * scaleNk d k)]
  have hq1 : ((q + 1 : ℕ) : ℝ) ≤ 2 * (n / scaleNk d k) := by
    have hql : (q : ℝ) ≤ n / scaleNk d k := by
      rw [hq, le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self n (scaleNk d k)
    push_cast; linarith only [hql, (one_le_div (by positivity : (0 : ℝ) < scaleNk d k)).mpr hnk_nr]
  have hN_n2 : (N : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h800_sq : (800 * T ^ ((3 : ℝ) / 2)) ^ 2 ≤ N := by
      have hT3 : (T ^ ((3 : ℝ) / 2)) ^ 2 ≤ (k : ℝ) ^ (8 * d) :=
        ((rpow_three_halves_sq hTp.le).trans_le (pow_le_pow_left₀ hTp.le hTu 3)).trans
          ((by rw [← pow_mul]; congr 1; omega : ((k : ℝ) ^ d) ^ 3 = (k : ℝ) ^ (3 * d)).trans_le
            (pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega)) (by omega)))
      have hMN : M ≤ N := by rw [hNe]; exact le_mul_of_one_le_right hMp.le hT1
      linarith only [show (800 * T ^ ((3 : ℝ) / 2)) ^ 2 = 640000 * (T ^ ((3 : ℝ) / 2)) ^ 2 by
        ring, mul_le_mul_of_nonneg_left hT3 (by norm_num : (0 : ℝ) ≤ 640000),
        mul_le_mul_of_nonneg_right (by norm_num : (640000 : ℝ) ≤ 10 ^ 8)
          (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (8 * d)), hMb, hMN]
    have h800_n : 800 * T ^ ((3 : ℝ) / 2) ≤ n := le_of_mul_le_mul_left
      (by
        have htmp := hN_nk.le.trans (mul_le_mul_of_nonneg_left hnk_nr (by positivity))
        nlinarith only [h800_sq, htmp])
      (by positivity : 0 < 800 * T ^ ((3 : ℝ) / 2))
    exact hN_nk.le.trans ((mul_le_mul h800_n hnk_nr (by positivity) hnp.le).trans_eq (sq _).symm)
  have hlogN_q : (1 / 4) * Real.log n ≤ Real.log N := by
    have h1 := Real.log_le_log hnp hn_lt.le; rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hk16r : (16 : ℝ) ≤ k := by exact_mod_cast hk16
  have hlogN8 : 8 ≤ Real.log N := by linarith only [hk16r, hlogN]
  have hlogN2 : Real.log N ≤ 2 * Real.log n :=
    (Real.log_le_log (by rw [hNe]; positivity) hN_n2).trans_eq
      (by rw [Real.log_pow]; push_cast; rfl)
  have hlogn4 : 4 ≤ Real.log n := by linarith only [hlogN8, hlogN2]
  have hLLN_le : Real.log (Real.log N) ≤ 2 * Real.log (Real.log n) :=
    (Real.log_le_log (by linarith only [hlogN8])
      (show Real.log N ≤ (Real.log n) ^ 2 by nlinarith only [hlogN2, hlogn4])).trans_eq
      (by rw [Real.log_pow]; push_cast; rfl)
  have hLLn1 : 1 ≤ Real.log (Real.log n) := (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9, hlogn4]))
  have hDp : 0 < D := by dsimp [D]; positivity
  have hfp : (0 : ℝ) < (d - 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  let L₁ : ℝ := Real.log n; let L₂ : ℝ := Real.log (Real.log n)
  let K : ℝ := 8 * D * (d - 1).factorial
  have hKp : 0 < K := by dsimp [K]; positivity
  have hL₁p : 0 < L₁ := by dsimp [L₁]; linarith only [hlogn4]
  have hL₂p : 0 < L₂ := by dsimp [L₂]; linarith only [hLLn1]
  have hk_lb : L₁ / (8 * D * L₂) ≤ k := by
    have h1 := mul_le_mul_of_nonneg_left (hLLNk.trans hLLN_le) (by positivity : 0 ≤ D * k)
    rw [div_le_iff₀ (by positivity)]
    linarith only [hlogN_q.trans (hlogNu.trans h1),
      show (k : ℝ) * (8 * D * L₂) = 4 * (D * k * (2 * L₂)) by ring]
  have hT_half : L₁ ^ (((d : ℝ) - 1) / 2) / (K ^ (((d : ℝ) - 1) / 2) * L₂ ^ (((d : ℝ) - 1) / 2)) ≤
      T ^ ((1 : ℝ) / 2) := by
    have hbase : L₁ / (K * L₂) ≤ k / (d - 1).factorial := by
      rw [div_le_div_iff₀ (by positivity) hfp]
      rw [show (k : ℝ) * (K * L₂) = ((k : ℝ) * (8 * D * L₂)) * (d - 1).factorial by dsimp [K]; ring]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hk_lb) hfp.le
    have hpow_T : ((k : ℝ) / (d - 1).factorial) ^ ((d : ℝ) - 1) ≤ T := by
      have hf1 : (1 : ℝ) ≤ (d - 1).factorial := Nat.one_le_cast.mpr (Nat.factorial_pos _)
      have h1 : ((k : ℝ) / (d - 1).factorial) ^ (d - 1) ≤
          (k : ℝ) ^ (d - 1) / (d - 1).factorial := by
        rw [div_pow]
        exact div_le_div_of_nonneg_left (by positivity) hfp (le_self_pow₀ hf1 (by omega))
      exact ((show ((k : ℝ) / (d - 1).factorial) ^ ((d : ℝ) - 1) =
        ((k : ℝ) / (d - 1).factorial) ^ (d - 1) by
          rw [← Real.rpow_natCast, Nat.cast_sub hd1, Nat.cast_one]).trans_le h1).trans
        (pow_div_factorial_le_card_tupleSumFinset hd1)
    have hd3r : (3 : ℝ) ≤ d := by exact_mod_cast hd
    rw [← Real.mul_rpow hKp.le hL₂p.le, ← Real.div_rpow hL₁p.le (mul_nonneg hKp.le hL₂p.le)]
    exact ((Real.rpow_le_rpow (by positivity) hbase (by linarith only [hd3r])).trans_eq
      (by rw [← Real.rpow_mul (by positivity)]; congr 1; ring)).trans
      (Real.rpow_le_rpow (by positivity) hpow_T (by norm_num))
  have hMT_ub : M / T ≤ 800 * scaleNk d k / T ^ ((1 : ℝ) / 2) := by
    have hThp : 0 < T ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hTp _
    have hT32s : T ^ ((3 : ℝ) / 2) = T * T ^ ((1 : ℝ) / 2) := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hTp, Real.rpow_one]
    have hMl : M ≤ 800 * T ^ ((1 : ℝ) / 2) * scaleNk d k :=
      le_of_mul_le_mul_right ((hNe ▸ hN_nk.le).trans_eq (by rw [hT32s]; ring)) hTp
    calc M / T = M / (T ^ ((1 : ℝ) / 2) * T ^ ((1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hTp, show ((1 : ℝ) / 2) + 1 / 2 = 1 by norm_num, Real.rpow_one]
      _ ≤ (800 * T ^ ((1 : ℝ) / 2) * scaleNk d k) / (T ^ ((1 : ℝ) / 2) * T ^ ((1 : ℝ) / 2)) :=
          div_le_div_of_nonneg_right hMl (mul_nonneg hThp.le hThp.le)
      _ = 800 * scaleNk d k / T ^ ((1 : ℝ) / 2) := by field_simp [hThp.ne']
  have hα_bd : ((q + 1 : ℕ) : ℝ) * (10 * c₁ * M / T * (Real.log (Real.log N)) ^ 2) ≤
      64000 * c₁ * n * L₂ ^ 2 / T ^ ((1 : ℝ) / 2) := by
    have hllN_nn : 0 ≤ Real.log (Real.log N) := Real.log_nonneg (by linarith only [hlogN8])
    have hα_le : 10 * c₁ * M / T * (Real.log (Real.log N)) ^ 2 ≤
        32000 * c₁ * scaleNk d k * L₂ ^ 2 / T ^ ((1 : ℝ) / 2) :=
      ((show 10 * c₁ * M / T * (Real.log (Real.log N)) ^ 2 =
        10 * c₁ * (M / T) * (Real.log (Real.log N)) ^ 2 by ring).trans_le
        (show 10 * c₁ * (M / T) * (Real.log (Real.log N)) ^ 2 ≤
          10 * c₁ * (800 * scaleNk d k / T ^ ((1 : ℝ) / 2)) * (2 * L₂) ^ 2 by gcongr)).trans_eq
        (by ring)
    exact (mul_le_mul hq1 hα_le (by positivity) (by positivity)).trans_eq
      (by field_simp [show (scaleNk d k : ℝ) ≠ 0 by positivity]; norm_num)
  have hinv : 1 / T ^ ((1 : ℝ) / 2) ≤
      (K ^ (((d : ℝ) - 1) / 2) * L₂ ^ (((d : ℝ) - 1) / 2)) / L₁ ^ (((d : ℝ) - 1) / 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hT_half
      (show (0 : ℝ) ≤ K ^ (((d : ℝ) - 1) / 2) * L₂ ^ (((d : ℝ) - 1) / 2) by positivity)
    have hc : (K ^ (((d : ℝ) - 1) / 2) * L₂ ^ (((d : ℝ) - 1) / 2)) *
        (L₁ ^ (((d : ℝ) - 1) / 2) / (K ^ (((d : ℝ) - 1) / 2) * L₂ ^ (((d : ℝ) - 1) / 2))) =
        L₁ ^ (((d : ℝ) - 1) / 2) := by
      field_simp [show K ^ (((d : ℝ) - 1) / 2) ≠ 0 by positivity,
        show L₂ ^ (((d : ℝ) - 1) / 2) ≠ 0 by positivity]
    exact ((one_mul _).trans hc.symm).trans_le hmul
  have hL₂e : L₂ ^ (2 : ℕ) * L₂ ^ (((d : ℝ) - 1) / 2) = L₂ ^ (((d : ℝ) + 3) / 2) := by
    rw [← Real.rpow_natCast L₂ 2, ← Real.rpow_add hL₂p]; congr 1; push_cast; ring
  refine hα_bd.trans ?_
  calc 64000 * c₁ * n * L₂ ^ 2 / T ^ ((1 : ℝ) / 2)
      = (64000 * c₁ * n * L₂ ^ 2) * (1 / T ^ ((1 : ℝ) / 2)) := by ring
    _ ≤ (64000 * c₁ * n * L₂ ^ 2) *
          ((K ^ (((d : ℝ) - 1) / 2) * L₂ ^ (((d : ℝ) - 1) / 2)) / L₁ ^ (((d : ℝ) - 1) / 2)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = c * n * L₂ ^ (((d : ℝ) + 3) / 2) / L₁ ^ (((d : ℝ) - 1) / 2) := by
        rw [show (64000 * c₁ * n * L₂ ^ 2) *
          ((K ^ (((d : ℝ) - 1) / 2) * L₂ ^ (((d : ℝ) - 1) / 2)) / L₁ ^ (((d : ℝ) - 1) / 2)) =
          (64000 * c₁ * K ^ (((d : ℝ) - 1) / 2)) * n *
          (L₂ ^ (2 : ℕ) * L₂ ^ (((d : ℝ) - 1) / 2)) / L₁ ^ (((d : ℝ) - 1) / 2) by ring, hL₂e]

/-- For every ambient dimension `3 ≤ d`, there exist `c > 0` and `n₀ : ℕ` such that every `n ≥ n₀`
admits an `n`-point configuration `P ⊆ ℝᵈ` whose Delaunay graph with respect to closed
axis-parallel boxes has independence number at most
`c * n * (log (log n)) ^ ((d + 3) / 2) / (log n) ^ ((d - 1) / 2)`. -/
theorem exists_pointSet_boxDelaunayGraph_indepNum_le {d : ℕ} (hd : 3 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ P : Finset (EuclideanSpace ℝ (Fin d)),
        P.card = n ∧
        ((boxDelaunayGraph P).indepNum : ℝ) ≤
          c * (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (((d : ℝ) + 3) / 2) /
            (Real.log (n : ℝ)) ^ (((d : ℝ) - 1) / 2) := by
  classical
  obtain ⟨c₁, hc₁, k₁, hk₁⟩ := prob_indepNum_le_alpha_ge hd
  let k₀ : ℕ := max k₁ (max 16 (2 ^ d)); let D : ℝ := ((d * (2 * d + 2) : ℕ) : ℝ)
  let c : ℝ := 64000 * c₁ * (8 * D * ((d - 1).factorial : ℝ)) ^ (((d : ℝ) - 1) / 2)
  have hc_pos : 0 < c := by
    have : 0 < D := by dsimp [D]; positivity
    have : (0 : ℝ) < ((d - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    dsimp [c]; positivity
  refine ⟨c, hc_pos, scaleNk d k₀, fun n hn ↦ ?_⟩
  have hnk_id : ∀ j, k₀ ≤ j → j - k₀ + 1 ≤ scaleNk d j := fun j hj ↦ by
    induction j, hj using Nat.le_induction with
    | base => simp; have := four_le_scaleNk (k := k₀) hd (by dsimp [k₀]; omega) rfl rfl rfl; omega
    | succ j hj _ =>
      have := (scaleNk_step_bounds (k := j) hd (by dsimp [k₀] at hj; omega)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hj))
        rfl rfl rfl rfl rfl rfl).1
      omega
  let Kset : Finset ℕ := (Icc k₀ (k₀ + n)).filter fun j ↦ scaleNk d j ≤ n
  have hK_ne : Kset.Nonempty :=
    ⟨k₀, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.le_add_right k₀ n⟩, hn⟩⟩
  set k := Kset.max' hK_ne; have hkm := max'_mem Kset hK_ne
  have hk_ge : k₀ ≤ k := (mem_Icc.mp (mem_filter.mp hkm).1).1
  have hk_le : k ≤ k₀ + n := (mem_Icc.mp (mem_filter.mp hkm).1).2
  have hnk_n : scaleNk d k ≤ n := (mem_filter.mp hkm).2
  have hn_nk1 : n < scaleNk d (k + 1) := by
    by_cases hlt : k + 1 ≤ k₀ + n
    · by_contra! hle
      have := le_max' Kset (k + 1) (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hlt⟩, hle⟩); omega
    · have := hnk_id (k + 1) (by omega); omega
  have hkp : k₁ ≤ k := le_trans (le_max_left _ _) hk_ge
  have hk16 : 16 ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk_ge)
  have hk2d : 2 ^ d ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk_ge)
  set s := 100 * k ^ (2 * d); set m := s ^ k; set N := m ^ (d - 1) * (tupleSumFinset d k).card
  obtain ⟨P_k, hPk_card, hPk_gen, hPk_indep⟩ :=
    exists_base_pointSet (s := s) (m := m) (N := N) hd hk16 rfl rfl rfl fun p Q hp hQ hQg hQs ↦
      hk₁ k hkp s m N (scaleNk d k) p Q rfl rfl rfl (scaleNk_eq rfl rfl rfl) hp hQ hQg hQs
  have hnk4 : 4 ≤ scaleNk d k := four_le_scaleNk hd hk16 rfl rfl rfl
  let q := n / scaleNk d k; let r := n % scaleNk d k
  obtain ⟨R_k, hRk_sub, hRk_card⟩ :=
    exists_subset_card_eq (hPk_card.symm ▸ (Nat.mod_lt n (by omega)).le : r ≤ P_k.card)
  let P_fn (j : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
    (if j < q then P_k else R_k).image (· + shiftVec d ((j : ℝ) * ((m : ℝ) + 1)))
  let P : Finset (EuclideanSpace ℝ (Fin d)) := (range (q + 1)).biUnion P_fn
  have hd1 : 1 ≤ d := by omega
  have hslice : ∀ j < q + 1, ∀ x ∈ P_fn j,
      (j : ℝ) * ((m : ℝ) + 1) < x ⟨0, hd1⟩ ∧ x ⟨0, hd1⟩ < (j : ℝ) * ((m : ℝ) + 1) + m := by
    intro j _ x hx; dsimp [P_fn] at hx; rcases mem_image.mp hx with ⟨y, hy, rfl⟩
    have hyP : y ∈ P_k := by split_ifs at hy <;> [exact hy; exact hRk_sub hy]
    have hy0 := (isGenericCubePoint_iff.mp (hPk_gen y hyP)) ⟨0, hd1⟩
    rw [PiLp.add_apply, show shiftVec d ((j : ℝ) * ((m : ℝ) + 1)) ⟨0, hd1⟩ =
      (j : ℝ) * ((m : ℝ) + 1) by simp [shiftVec]]
    exact ⟨by linarith only [hy0.1], by linarith only [hy0.2.1]⟩
  have hP_disj : (range (q + 1) : Set ℕ).PairwiseDisjoint P_fn := by
    intro j₁ hj₁ j₂ hj₂ hne; rw [Function.onFun, disjoint_left]; intro x hx₁ hx₂
    have b1 := hslice j₁ (mem_range.mp hj₁) x hx₁; have b2 := hslice j₂ (mem_range.mp hj₂) x hx₂
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · nlinarith only [b1.2, b2.1, hm0,
        (by exact_mod_cast Nat.succ_le_of_lt hlt : (j₁ : ℝ) + 1 ≤ j₂)]
    · exact hne rfl
    · nlinarith only [b1.1, b2.2, hm0,
        (by exact_mod_cast Nat.succ_le_of_lt hgt : (j₂ : ℝ) + 1 ≤ j₁)]
  have hP_card : P.card = n := by
    rw [card_biUnion hP_disj, sum_range_succ]
    have hsum_q : ∑ j ∈ range q, (P_fn j).card = q * scaleNk d k := calc
      ∑ j ∈ range q, (P_fn j).card = ∑ _j ∈ range q, scaleNk d k :=
          sum_congr rfl fun j hj ↦ by
            dsimp [P_fn]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (mem_range.mp hj) h,
              card_image_of_injective _ (add_left_injective _), hPk_card]
      _ = q * scaleNk d k := by rw [sum_const, card_range, smul_eq_mul]
    have hlast : (P_fn q).card = r := by
      dsimp [P_fn]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl q),
        card_image_of_injective _ (add_left_injective _), hRk_card]
    rw [hsum_q, hlast, mul_comm]; exact Nat.div_add_mod n (scaleNk d k)
  refine ⟨P, hP_card, ?_⟩
  let α : ℝ := 10 * c₁ * (m : ℝ) ^ (d - 1) / ((tupleSumFinset d k).card : ℝ) *
    (Real.log (Real.log (N : ℝ))) ^ 2
  have hRk_indep : ((boxDelaunayGraph R_k).indepNum : ℝ) ≤ α :=
    (Nat.cast_le.mpr (boxDelaunayGraph_indepNum_mono hRk_sub)).trans hPk_indep
  have hP_indep : ((boxDelaunayGraph P).indepNum : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * α := calc
    ((boxDelaunayGraph P).indepNum : ℝ)
        ≤ ∑ j ∈ range (q + 1), ((boxDelaunayGraph (P_fn j)).indepNum : ℝ) := by
          exact_mod_cast boxDelaunayGraph_indepNum_disjoint_slices hd1 P_fn hslice
    _ ≤ ∑ _j ∈ range (q + 1), α := sum_le_sum fun j _ ↦ by
          dsimp [P_fn]
          refine (Nat.cast_le.mpr (boxDelaunayGraph_indepNum_image_add_le _ _)).trans ?_
          by_cases hlt : j < q
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; exact hPk_indep
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]; exact hRk_indep
    _ = ((q + 1 : ℕ) : ℝ) * α := by rw [sum_const, card_range, nsmul_eq_mul]
  have hn_lt_N4 : (n : ℝ) < (N : ℝ) ^ 4 := (Nat.cast_lt.mpr hn_nk1).trans_le
    (scaleNk_step_bounds hd hk16 hk2d rfl rfl rfl rfl rfl rfl).2
  exact hP_indep.trans (final_asymptotic_bound hd hc₁ hk16 rfl rfl rfl hnk_n hn_lt_N4 rfl)

end Papers.arxiv_2301_10129
