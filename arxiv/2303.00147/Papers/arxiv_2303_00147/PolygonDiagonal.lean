module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.ConvexGeometry
public import Papers.arxiv_2303_00147.PolygonGeometry

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.LocalSeparation
import TauCeti.Geometry.Polygon.Basic

/-!
# The Internal Diagonal Theorem for Simple Planar Polygons

Proves that every simple planar polygon with at least `4` vertices (including polygons with
collinear $180^\circ$ vertices) admits an internal diagonal connecting two non-adjacent vertices
whose open segment lies strictly inside `polygonInterior l`.

The proof perturbs lexicographic order into a single linear functional `φ` uniquely minimized at
a strict extreme vertex `v`, uses `TauCeti`'s `LocalSeparation` theorem to place the local wedge
at `v` inside `polygonInterior l`, and either cuts off the ear `u — w` (when triangle `(u, v, w)`
contains no other polygon vertex) or connects `v` to a polygon vertex in `Δ(u, v, w)` maximizing
`baryWeight v w u`.

## Main results

* `exists_internal_diagonal_of_four_le_length`: every simple polygon with `4 ≤ l.length` has an
  internal diagonal.
-/

public section

namespace Papers.arxiv_2303_00147

open Set

private theorem exists_strict_linear_min_vertex {l : List (EuclideanSpace ℝ (Fin 2))}
    (hne : l ≠ []) (hnd : l.Nodup) :
    ∃ (φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (i : Fin l.length),
      ∀ j : Fin l.length, j ≠ i → φ (polyOfList l i) < φ (polyOfList l j) := by
  classical
  let S := l.toFinset
  have hSne : S.Nonempty := by
    rcases List.exists_mem_of_ne_nil l hne with ⟨p, hp⟩
    exact ⟨p, List.mem_toFinset.mpr hp⟩
  obtain ⟨x₀, hx₀S, hx₀min⟩ := S.exists_min_image (fun p ↦ p 0) hSne
  let S₀ := S.filter (fun p ↦ p 0 = x₀ 0)
  have hS₀ne : S₀.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀S, rfl⟩⟩
  obtain ⟨v, hvS₀, hvmin⟩ := S₀.exists_min_image (fun p ↦ p 1) hS₀ne
  have hvS : v ∈ S := (Finset.mem_filter.mp hvS₀).1
  have hv0 : v 0 = x₀ 0 := (Finset.mem_filter.mp hvS₀).2
  have hv_mem : v ∈ l := List.mem_toFinset.mp hvS
  obtain ⟨iv, hiv, hv_eq⟩ := List.getElem_of_mem hv_mem
  let S_gt := S.filter (fun p ↦ v 0 < p 0)
  let M : ℝ := 1 + S.sup' hSne (fun p ↦ |p 1 - v 1|)
  have hM : 0 < M := by
    have : 0 ≤ S.sup' hSne (fun p ↦ |p 1 - v 1|) :=
      le_trans (abs_nonneg _) (Finset.le_sup' (f := fun p ↦ |p 1 - v 1|) hvS)
    linarith
  let δ : ℝ := if hgt : S_gt.Nonempty then
      (S_gt.inf' hgt (fun p ↦ p 0 - v 0)) / (2 * M)
    else 1
  have hδ : 0 < δ := by
    dsimp only [δ]
    split_ifs with hgt
    · have hinf : 0 < S_gt.inf' hgt (fun p ↦ p 0 - v 0) := by
        rw [Finset.lt_inf'_iff]
        intro p hp; linarith [(Finset.mem_filter.mp hp).2]
      positivity
    · positivity
  let φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ p 0 + δ * p 1
      map_add' := fun x y ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun c x ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  refine ⟨φ, ⟨iv, hiv⟩, ?_⟩
  intro j hj
  have hp_ne : polyOfList l j ≠ v := by
    intro heq
    rw [polyOfList_apply] at heq
    exact hj (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (heq.trans hv_eq.symm)))
  have hpS : polyOfList l j ∈ S := by
    rw [polyOfList_apply]; exact List.mem_toFinset.mpr (List.getElem_mem j.isLt)
  have hp0_ge : v 0 ≤ polyOfList l j 0 := by rw [hv0]; exact hx₀min _ hpS
  rw [show polyOfList l ⟨iv, hiv⟩ = v by rw [polyOfList_apply]; exact hv_eq]
  change v 0 + δ * v 1 < polyOfList l j 0 + δ * polyOfList l j 1
  rcases lt_or_eq_of_le hp0_ge with hlt | heq0
  · have hp_gt : polyOfList l j ∈ S_gt := Finset.mem_filter.mpr ⟨hpS, hlt⟩
    have hgt_ne : S_gt.Nonempty := ⟨_, hp_gt⟩
    have hδ_le : δ ≤ (polyOfList l j 0 - v 0) / (2 * M) := by
      simp only [δ, hgt_ne, ↓reduceDIte]
      exact div_le_div_of_nonneg_right (Finset.inf'_le (fun p ↦ p 0 - v 0) hp_gt) (by positivity)
    have habs : |polyOfList l j 1 - v 1| < M := by
      have := Finset.le_sup' (f := fun p ↦ |p 1 - v 1|) hpS
      dsimp only [M]; linarith
    have hbound : δ * |polyOfList l j 1 - v 1| ≤ (polyOfList l j 0 - v 0) / 2 := by
      calc δ * |polyOfList l j 1 - v 1|
          ≤ ((polyOfList l j 0 - v 0) / (2 * M)) * M :=
            mul_le_mul hδ_le habs.le (abs_nonneg _) (by positivity)
        _ = (polyOfList l j 0 - v 0) / 2 := by field_simp [hM.ne']
    have hneg : -(polyOfList l j 1 - v 1) ≤ |polyOfList l j 1 - v 1| := neg_le_abs _
    have := mul_le_mul_of_nonneg_left hneg hδ.le
    linarith
  · have hpS₀ : polyOfList l j ∈ S₀ := Finset.mem_filter.mpr ⟨hpS, heq0.symm.trans hv0⟩
    have hp1_ge : v 1 ≤ polyOfList l j 1 := hvmin _ hpS₀
    have hp1_ne : v 1 ≠ polyOfList l j 1 := fun h1 ↦ hp_ne (eq_of_coord_eq heq0.symm h1.symm)
    have hp1_lt : v 1 < polyOfList l j 1 := lt_of_le_of_ne hp1_ge hp1_ne
    nlinarith

private theorem finRotate_two_ne_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  rw [finRotate_val_eq, finRotate_val_eq, Nat.mod_add_mod] at hv
  have hi := i.isLt
  by_cases h : i.1 + 2 < n
  · rw [Nat.mod_eq_of_lt h] at hv; omega
  · rw [show i.1 + 2 = (i.1 + 2 - n) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hv
    omega

private theorem finRotate_three_ne_self {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    finRotate n (finRotate n (finRotate n i)) ≠ i := by
  intro heq
  have hv := congrArg Fin.val heq
  rw [finRotate_val_eq, finRotate_val_eq, finRotate_val_eq, Nat.mod_add_mod] at hv
  have hmod : (((i.1 + 1) % n + 1) + 1) % n = (i.1 + 3) % n := by
    rw [Nat.add_assoc, Nat.mod_add_mod]
  rw [hmod] at hv
  have hi := i.isLt
  by_cases h : i.1 + 3 < n
  · rw [Nat.mod_eq_of_lt h] at hv; omega
  · rw [show i.1 + 3 = (i.1 + 3 - n) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hv
    omega

private theorem isClosed_segment_planar (a b : EuclideanSpace ℝ (Fin 2)) :
    IsClosed (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact (isCompact_Icc.image (AffineMap.lineMap_continuous (p := a) (q := b))).isClosed

/-- Local interior-wedge lemma at a strict linear-functional minimum vertex `v` of a simple
polygon `l`: there is `ε > 0` such that the open wedge `{p ∈ ball v ε | λ_u > 0 ∧ λ_w > 0}`
between the two incident edges lies entirely inside `polygonInterior l`. -/
theorem exists_wedge_subset_polygonInterior {l : List (EuclideanSpace ℝ (Fin 2))}
    (hl : IsSimplePolygonList l) (hne : l ≠ [])
    (φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (iv : Fin l.length)
    (hφ_conv : ∀ p ∈ convexHull ℝ {q | q ∈ l}, φ (polyOfList l iv) ≤ φ p)
    (hφ_u : φ (polyOfList l iv) < φ (polyOfList l ((finRotate l.length).symm iv)))
    (hφ_w : φ (polyOfList l iv) < φ (polyOfList l (finRotate l.length iv)))
    (huvw : orient2D (polyOfList l ((finRotate l.length).symm iv)) (polyOfList l iv)
      (polyOfList l (finRotate l.length iv)) ≠ 0) :
    ∃ ε > 0, ∀ p ∈ Metric.ball (polyOfList l iv) ε,
      0 < baryWeight (polyOfList l ((finRotate l.length).symm iv)) (polyOfList l iv)
        (polyOfList l (finRotate l.length iv)) p →
      0 < baryWeight (polyOfList l (finRotate l.length iv))
        (polyOfList l ((finRotate l.length).symm iv)) (polyOfList l iv) p →
      p ∈ polygonInterior l := by
  rcases isSimplePolygonList_iff.mp hl with ⟨hlen_l, _, hsimp_l⟩
  let iu : Fin l.length := (finRotate l.length).symm iv
  let iw : Fin l.length := finRotate l.length iv
  let u := polyOfList l iu
  let v := polyOfList l iv
  let w := polyOfList l iw
  have hrot_u : finRotate l.length iu = iv := (finRotate l.length).apply_symm_apply iv
  have hrot_v : finRotate l.length iv = iw := rfl
  have huv_ne : u ≠ v := fun h ↦ hφ_u.ne' (congrArg φ h)
  have hwv_ne : w ≠ v := fun h ↦ hφ_w.ne' (congrArg φ h)
  have hw_uv : orient2D w u v ≠ 0 := by rw [orient2D_cyclic, orient2D_cyclic]; exact huvw
  let F : Set (EuclideanSpace ℝ (Fin 2)) :=
    ⋃ (k : Fin l.length) (_ : k ≠ iu ∧ k ≠ iv), (polyOfList l).edgeSet ℝ k
  have hF_closed : IsClosed F := by
    refine isClosed_iUnion_of_finite fun k ↦ isClosed_iUnion_of_finite fun _ ↦ ?_
    rw [polyOfList_edgeSet_eq_segment]; exact isClosed_segment_planar _ _
  have hv_notF : v ∉ F := by
    simp only [F, Set.mem_iUnion]
    rintro ⟨k, ⟨hku, hkv⟩, hmem⟩
    exact hsimp_l.apply_notMem_edgeSet hkv.symm
      (fun h ↦ hku ((finRotate l.length).injective (hrot_u.trans h).symm)) hmem
  obtain ⟨ε₀, hε₀, hballF⟩ := Metric.isOpen_iff.mp hF_closed.isOpen_compl v hv_notF
  let ε : ℝ := min ε₀ (min (dist u v) (dist w v) / 2)
  have hdu_pos : 0 < dist u v := dist_pos.mpr huv_ne
  have hdw_pos : 0 < dist w v := dist_pos.mpr hwv_ne
  have hε : 0 < ε := lt_min hε₀ (by positivity)
  have hε_u : ε < dist u v :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [min_le_left (dist u v) (dist w v)])
  have hε_w : ε < dist w v :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [min_le_right (dist u v) (dist w v)])
  have hbd_ball : ∀ p ∈ Metric.ball v ε,
      p ∈ (polyOfList l).boundary ℝ ↔
        (baryWeight w u v p = 0 ∧ 0 ≤ baryWeight u v w p) ∨
        (baryWeight u v w p = 0 ∧ 0 ≤ baryWeight w u v p) := by
    intro p hp
    have hp_notF : p ∉ F := hballF (Metric.ball_subset_ball (min_le_left _ _) hp)
    have hseg_eq : p ∈ (polyOfList l).boundary ℝ ↔ p ∈ segment ℝ u v ∨ p ∈ segment ℝ v w := by
      simp only [Polygon.boundary, Set.mem_iUnion]
      constructor
      · rintro ⟨k, hk⟩
        by_cases hku : k = iu
        · subst hku; rw [polyOfList_edgeSet_eq_segment, hrot_u] at hk; exact Or.inl hk
        · by_cases hkv : k = iv
          · subst hkv; rw [polyOfList_edgeSet_eq_segment, hrot_v] at hk; exact Or.inr hk
          · exact False.elim (hp_notF (by simp only [F, Set.mem_iUnion]; exact ⟨k, ⟨hku, hkv⟩, hk⟩))
      · rintro (h | h)
        · exact ⟨iu, by rw [polyOfList_edgeSet_eq_segment, hrot_u]; exact h⟩
        · exact ⟨iv, by rw [polyOfList_edgeSet_eq_segment, hrot_v]; exact h⟩
    rw [hseg_eq]
    have h1 : p ∈ segment ℝ u v ↔ baryWeight w u v p = 0 ∧ 0 ≤ baryWeight u v w p := by
      constructor
      · intro hseg
        rw [segment_eq_image_lineMap] at hseg
        rcases hseg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        rw [baryWeight_lineMap, baryWeight_lineMap, baryWeight_second, baryWeight_third,
          baryWeight_self huvw, baryWeight_second]
        exact ⟨by ring, by linarith⟩
      · rintro ⟨hw0, hu0⟩
        have hrec := baryWeight_reconstruct huvw p
        have hsum := baryWeight_sum huvw p
        rw [hw0, zero_smul, add_zero] at hrec; rw [hw0, add_zero] at hsum
        have hsub : p - v = baryWeight u v w p • (u - v) := by
          have c0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hrec
          have c1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hrec
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at c0 c1
          apply eq_of_coord_eq
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            have hm := congrArg (· * v 0) hsum; linarith
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            have hm := congrArg (· * v 1) hsum; linarith
        have hu_le : baryWeight u v w p ≤ 1 := by
          have hdist : dist p v = baryWeight u v w p * dist u v := by
            rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hu0, ← dist_eq_norm]
          have hp_lt : dist p v < dist u v := lt_trans (Metric.mem_ball.mp hp) hε_u
          rw [hdist] at hp_lt; nlinarith
        exact ⟨baryWeight u v w p, baryWeight v w u p, hu0, by linarith, hsum, hrec⟩
    have h2 : p ∈ segment ℝ v w ↔ baryWeight u v w p = 0 ∧ 0 ≤ baryWeight w u v p := by
      constructor
      · intro hseg
        rw [segment_eq_image_lineMap] at hseg
        rcases hseg with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        rw [baryWeight_lineMap, baryWeight_lineMap, baryWeight_second, baryWeight_third,
          baryWeight_third, baryWeight_self hw_uv]
        exact ⟨by ring, by linarith⟩
      · rintro ⟨hu0, hw0⟩
        have hrec := baryWeight_reconstruct huvw p
        have hsum := baryWeight_sum huvw p
        rw [hu0, zero_smul, zero_add] at hrec; rw [hu0, zero_add] at hsum
        have hsub : p - v = baryWeight w u v p • (w - v) := by
          have c0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hrec
          have c1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hrec
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at c0 c1
          apply eq_of_coord_eq
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            have hm := congrArg (· * v 0) hsum; linarith
          · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            have hm := congrArg (· * v 1) hsum; linarith
        have hw_le : baryWeight w u v p ≤ 1 := by
          have hdist : dist p v = baryWeight w u v p * dist w v := by
            rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hw0, ← dist_eq_norm]
          have hp_lt : dist p v < dist w v := lt_trans (Metric.mem_ball.mp hp) hε_w
          rw [hdist] at hp_lt; nlinarith
        exact ⟨baryWeight v w u p, baryWeight w u v p, by linarith, hw0, hsum, hrec⟩
    rw [h1, h2]
  let W_in : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p ∈ Metric.ball v ε | 0 < baryWeight u v w p ∧ 0 < baryWeight w u v p}
  let W_out : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p ∈ Metric.ball v ε | baryWeight u v w p < 0 ∨ baryWeight w u v p < 0}
  have hWin_disj : Disjoint W_in ((polyOfList l).boundary ℝ) := by
    rw [Set.disjoint_left]; intro p hp hbd
    rw [hbd_ball p hp.1] at hbd
    rcases hbd with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [hp.2.1, hp.2.2]
  have hWout_disj : Disjoint W_out ((polyOfList l).boundary ℝ) := by
    rw [Set.disjoint_left]; intro p hp hbd
    rw [hbd_ball p hp.1] at hbd
    rcases hp.2 with hlt | hlt <;> rcases hbd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hWin_conn : IsPreconnected W_in := by
    have hconv : Convex ℝ W_in := by
      intro x hx y hy s t hs ht hst
      have heq : s • x + t • y = AffineMap.lineMap y x s := by
        rw [AffineMap.lineMap_apply_module, show 1 - s = t by linarith, add_comm]
      have hx1 : 0 < baryWeight u v w x := hx.2.1
      have hx2 : 0 < baryWeight w u v x := hx.2.2
      have hy1 : 0 < baryWeight u v w y := hy.2.1
      have hy2 : 0 < baryWeight w u v y := hy.2.2
      refine ⟨(convex_ball v ε) hx.1 hy.1 hs ht hst, ?_, ?_⟩
      · rw [heq, baryWeight_lineMap]
        rcases eq_or_lt_of_le hs with rfl | hs' <;> nlinarith
      · rw [heq, baryWeight_lineMap]
        rcases eq_or_lt_of_le hs with rfl | hs' <;> nlinarith
    exact hconv.isPreconnected
  let dvec := (u - v) + (w - v)
  have hdvec_pos : 0 < ‖dvec‖ := norm_pos_iff.mpr fun h0 ↦ by
    have := congrArg φ h0; rw [map_add, map_sub, map_sub, map_zero] at this; linarith
  let t_out := ε / (2 * ‖dvec‖)
  have ht_out : 0 < t_out := by positivity
  let p_out := v - t_out • dvec
  have hp_out_ball : p_out ∈ Metric.ball v ε := by
    rw [Metric.mem_ball, dist_eq_norm, show p_out - v = -(t_out • dvec) by dsimp only [p_out]; abel,
      norm_neg, norm_smul, Real.norm_of_nonneg ht_out.le]
    have heq : t_out * ‖dvec‖ = ε / 2 := by dsimp only [t_out]; field_simp [hdvec_pos.ne']
    rw [heq]; linarith
  have hp_out_bw_u : baryWeight u v w p_out = -t_out := by
    have hlin : baryWeight u v w (v - t_out • ((u - v) + (w - v))) =
        baryWeight u v w v - t_out * ((baryWeight u v w u - baryWeight u v w v) +
          (baryWeight u v w w - baryWeight u v w v)) := by
      simp only [baryWeight_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    change baryWeight u v w (v - t_out • ((u - v) + (w - v))) = -t_out
    rw [hlin, baryWeight_self huvw, baryWeight_second, baryWeight_third]; ring
  have hp_out_bw_w : baryWeight w u v p_out = -t_out := by
    have hlin : baryWeight w u v (v - t_out • ((u - v) + (w - v))) =
        baryWeight w u v v - t_out * ((baryWeight w u v u - baryWeight w u v v) +
          (baryWeight w u v w - baryWeight w u v v)) := by
      simp only [baryWeight_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    change baryWeight w u v (v - t_out • ((u - v) + (w - v))) = -t_out
    rw [hlin, baryWeight_self hw_uv, baryWeight_second, baryWeight_third]; ring
  have hp_out_not_filled : p_out ∉ polygonFilledHull l := by
    intro hmem
    have hge := hφ_conv p_out (polygonFilledHull_subset_convexHull_vertices hne hmem)
    have hlt : φ p_out < φ v := by
      simp only [p_out, dvec, map_sub, map_smul, map_add, smul_eq_mul]; nlinarith
    linarith
  have hWout_conn : IsPreconnected W_out := by
    let W₁ : Set (EuclideanSpace ℝ (Fin 2)) := {p ∈ Metric.ball v ε | baryWeight u v w p < 0}
    let W₂ : Set (EuclideanSpace ℝ (Fin 2)) := {p ∈ Metric.ball v ε | baryWeight w u v p < 0}
    have hW₁ : Convex ℝ W₁ := by
      intro x hx y hy s t hs ht hst
      have heq : s • x + t • y = AffineMap.lineMap y x s := by
        rw [AffineMap.lineMap_apply_module, show 1 - s = t by linarith, add_comm]
      have hx' : baryWeight u v w x < 0 := hx.2
      have hy' : baryWeight u v w y < 0 := hy.2
      refine ⟨(convex_ball v ε) hx.1 hy.1 hs ht hst, ?_⟩
      rw [heq, baryWeight_lineMap]
      rcases eq_or_lt_of_le hs with rfl | hs' <;> nlinarith
    have hW₂ : Convex ℝ W₂ := by
      intro x hx y hy s t hs ht hst
      have heq : s • x + t • y = AffineMap.lineMap y x s := by
        rw [AffineMap.lineMap_apply_module, show 1 - s = t by linarith, add_comm]
      have hx' : baryWeight w u v x < 0 := hx.2
      have hy' : baryWeight w u v y < 0 := hy.2
      refine ⟨(convex_ball v ε) hx.1 hy.1 hs ht hst, ?_⟩
      rw [heq, baryWeight_lineMap]
      rcases eq_or_lt_of_le hs with rfl | hs' <;> nlinarith
    have hunion : W_out = W₁ ∪ W₂ := by ext p; simp [W_out, W₁, W₂]
    rw [hunion]
    exact hW₁.isPreconnected.union p_out
      ⟨hp_out_ball, by linarith⟩ ⟨hp_out_ball, by linarith⟩ hW₂.isPreconnected
  have hWout_outside : ∀ p ∈ W_out, p ∉ polygonFilledHull l := by
    intro p hp hmem
    have hsubC := (hWout_conn.image _ toComplex.continuous.continuousOn).subset_filledHull
      (Set.disjoint_image_of_injective toComplex.injective hWout_disj)
      ⟨toComplex p, ⟨p, hp, rfl⟩, mem_polygonFilledHull_iff.mp hmem⟩
    exact hp_out_not_filled
      (mem_polygonFilledHull_iff.mpr (hsubC ⟨p_out, ⟨hp_out_ball, Or.inl (by linarith)⟩, rfl⟩))
  let s_mid := ε / (2 * dist u v)
  have hs_mid : 0 < s_mid := by positivity
  let m := AffineMap.lineMap v u s_mid
  have hm_ball : m ∈ Metric.ball v ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : m - v = s_mid • (u - v) := by
      apply eq_of_coord_eq <;>
      · simp only [m, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsub, norm_smul, Real.norm_of_nonneg hs_mid.le, ← dist_eq_norm]
    have heq : s_mid * dist u v = ε / 2 := by dsimp only [s_mid]; field_simp [hdu_pos.ne']
    rw [heq]; linarith
  have hm_bw_u : baryWeight u v w m = s_mid := by
    rw [baryWeight_lineMap, baryWeight_second, baryWeight_self huvw]; ring
  have hm_bw_w : baryWeight w u v m = 0 := by
    rw [baryWeight_lineMap, baryWeight_third, baryWeight_second]; ring
  have hm_open : IsOpen ({p | p ∈ Metric.ball v ε} ∩ {p | 0 < baryWeight u v w p}) :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_baryWeight u v w))
  obtain ⟨δ, hδ, hball_m⟩ := Metric.isOpen_iff.mp hm_open m
    ⟨hm_ball, by change 0 < baryWeight u v w m; rw [hm_bw_u]; exact hs_mid⟩
  let dirC : ℂ := starRingEnd ℂ (toComplex (u - v))
  have hdirC_im : ∀ p : EuclideanSpace ℝ (Fin 2),
      (dirC * (toComplex p - toComplex m)).im = orient2D v u p := by
    intro p
    have h1 : toComplex p - toComplex m = toComplex (p - m) := (map_sub toComplex p m).symm
    rw [h1]
    simp only [dirC, Complex.mul_im, Complex.conj_re, Complex.conj_im, toComplex_re,
      toComplex_im, PiLp.sub_apply, orient2D_eq, m, AffineMap.lineMap_apply_module,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hlineC : ∀ z ∈ Metric.ball (toComplex m) δ,
      z ∈ toComplex '' (polyOfList l).boundary ℝ ↔ (dirC * (z - toComplex m)).im = 0 := by
    intro z hz
    set p := toComplex.symm z
    have hp_eq : z = toComplex p := (toComplex.apply_symm_apply z).symm
    rw [hp_eq, hdirC_im]
    have hp_ball : p ∈ Metric.ball m δ := by
      rw [Metric.mem_ball] at hz ⊢
      have hd : dist (toComplex p) (toComplex m) = dist p m := toComplex.dist_map p m
      rw [← hd, ← hp_eq]; exact hz
    have hp_in := hball_m hp_ball
    have hp_u_pos : 0 < baryWeight u v w p := hp_in.2
    have hmem_iff : toComplex p ∈ toComplex '' (polyOfList l).boundary ℝ ↔
        p ∈ (polyOfList l).boundary ℝ := toComplex.injective.mem_set_image
    rw [hmem_iff, hbd_ball p hp_in.1]
    have hbw_w_zero : baryWeight w u v p = 0 ↔ orient2D v u p = 0 := by
      rw [baryWeight_eq, div_eq_zero_iff, or_iff_left hw_uv]
      have : orient2D v u p = -((v 0 - u 0) * (p 1 - u 1) - (v 1 - u 1) * (p 0 - u 0)) := by
        rw [orient2D_eq]; ring
      rw [this, neg_eq_zero]
    constructor
    · rintro (⟨hw0, _⟩ | ⟨hu0, _⟩)
      · exact hbw_w_zero.mp hw0
      · linarith
    · intro h0; exact Or.inl ⟨hbw_w_zero.mpr h0, hp_u_pos.le⟩
  let t_step := δ / (2 * ‖w - v‖)
  have hnorm_wv : 0 < ‖w - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwv_ne)
  have ht_step : 0 < t_step := by positivity
  let p_a := m + t_step • (w - v)
  let p_b := m - t_step • (w - v)
  have ha_ball : p_a ∈ Metric.ball m δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_step.le]
    have heq : t_step * ‖w - v‖ = δ / 2 := by dsimp only [t_step]; field_simp [hnorm_wv.ne']
    rw [heq]; linarith
  have hb_ball : p_b ∈ Metric.ball m δ := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg ht_step.le]
    have heq : t_step * ‖w - v‖ = δ / 2 := by dsimp only [t_step]; field_simp [hnorm_wv.ne']
    rw [heq]; linarith
  have hbw_pa : baryWeight w u v p_a = t_step := by
    have hlin : baryWeight w u v (m + t_step • (w - v)) =
        baryWeight w u v m + t_step * (baryWeight w u v w - baryWeight w u v v) := by
      simp only [baryWeight_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    change baryWeight w u v (m + t_step • (w - v)) = t_step
    rw [hlin, hm_bw_w, baryWeight_self hw_uv, baryWeight_third]; ring
  have hbw_pb : baryWeight w u v p_b = -t_step := by
    have hlin : baryWeight w u v (m - t_step • (w - v)) =
        baryWeight w u v m - t_step * (baryWeight w u v w - baryWeight w u v v) := by
      simp only [baryWeight_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    change baryWeight w u v (m - t_step • (w - v)) = -t_step
    rw [hlin, hm_bw_w, baryWeight_self hw_uv, baryWeight_third]; ring
  have ha_Win : p_a ∈ W_in := ⟨(hball_m ha_ball).1, (hball_m ha_ball).2, by linarith⟩
  have hb_Wout : p_b ∈ W_out := ⟨(hball_m hb_ball).1, Or.inr (by linarith)⟩
  have hm_orient : orient2D v u m = 0 := by
    rw [orient2D_lineMap_right, orient2D_self_outer, orient2D_self_right]; ring
  have horient_pa : orient2D v u p_a = t_step * orient2D v u w := by
    have hlin : orient2D v u (m + t_step • (w - v)) =
        orient2D v u m + t_step * orient2D v u w := by
      simp only [orient2D_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    change orient2D v u (m + t_step • (w - v)) = _
    rw [hlin, hm_orient, zero_add]
  have horient_pb : orient2D v u p_b = -t_step * orient2D v u w := by
    have hlin : orient2D v u (m - t_step • (w - v)) =
        orient2D v u m - t_step * orient2D v u w := by
      simp only [orient2D_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    change orient2D v u (m - t_step • (w - v)) = _
    rw [hlin, hm_orient]; ring
  have hvuw_ne : orient2D v u w ≠ 0 := by rw [orient2D_swap_ab]; exact neg_ne_zero.mpr huvw
  have ha_ballC : toComplex p_a ∈ Metric.ball (toComplex m) δ := by
    rw [Metric.mem_ball, toComplex.dist_map]; exact Metric.mem_ball.mp ha_ball
  have hb_ballC : toComplex p_b ∈ Metric.ball (toComplex m) δ := by
    rw [Metric.mem_ball, toComplex.dist_map]; exact Metric.mem_ball.mp hb_ball
  have hpa_filled : p_a ∈ polygonFilledHull l := by
    have hJ := hl.isJordanCurve_boundary
    have hpb_not : toComplex p_b ∉ TauCeti.filledHull (toComplex '' (polyOfList l).boundary ℝ) :=
      fun h ↦ hWout_outside p_b hb_Wout (mem_polygonFilledHull_iff.mpr h)
    rw [mem_polygonFilledHull_iff]
    rcases lt_or_gt_of_ne hvuw_ne with hneg | hpos
    · have hiff := hJ.mem_filledHull_iff_notMem_filledHull_of_locally_eq_line
        (p := toComplex m) (v := -dirC) (r := δ)
        (fun z hz ↦ by rw [neg_mul, Complex.neg_im, neg_eq_zero]; exact hlineC z hz)
        ha_ballC hb_ballC
        (by rw [neg_mul, Complex.neg_im, hdirC_im, horient_pa]; nlinarith)
        (by rw [neg_mul, Complex.neg_im, hdirC_im, horient_pb]; nlinarith)
      exact hiff.mpr hpb_not
    · have hiff := hJ.mem_filledHull_iff_notMem_filledHull_of_locally_eq_line
        (p := toComplex m) (v := dirC) (r := δ) hlineC ha_ballC hb_ballC
        (by rw [hdirC_im, horient_pa]; nlinarith)
        (by rw [hdirC_im, horient_pb]; nlinarith)
      exact hiff.mpr hpb_not
  have hWin_filled : W_in ⊆ polygonFilledHull l := by
    have hsubC := (hWin_conn.image _ toComplex.continuous.continuousOn).subset_filledHull
      (Set.disjoint_image_of_injective toComplex.injective hWin_disj)
      ⟨toComplex p_a, ⟨p_a, ha_Win, rfl⟩, mem_polygonFilledHull_iff.mp hpa_filled⟩
    intro p hp; exact mem_polygonFilledHull_iff.mpr (hsubC ⟨p, hp, rfl⟩)
  refine ⟨ε, hε, fun p hp hbu hbw ↦ mem_polygonInterior_iff.mpr
    ⟨hWin_filled ⟨hp, hbu, hbw⟩, Set.disjoint_left.mp hWin_disj ⟨hp, hbu, hbw⟩⟩⟩

/-- An edge `k` containing a point `q` with strictly positive barycentric weights `λ_u q > 0` and
`λ_w q > 0` cannot be either edge incident to `iv`. -/
private theorem edge_ne_incident_of_baryWeight_pos {l : List (EuclideanSpace ℝ (Fin 2))}
    (iv k : Fin l.length) {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ (polyOfList l).edgeSet ℝ k)
    (hqu : 0 < baryWeight (polyOfList l ((finRotate l.length).symm iv)) (polyOfList l iv)
      (polyOfList l (finRotate l.length iv)) q)
    (hqw : 0 < baryWeight (polyOfList l (finRotate l.length iv))
      (polyOfList l ((finRotate l.length).symm iv)) (polyOfList l iv) q) :
    k ≠ (finRotate l.length).symm iv ∧ k ≠ iv := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h
    rw [polyOfList_edgeSet_eq_segment, (finRotate l.length).apply_symm_apply iv,
      segment_eq_image_lineMap] at hq
    rcases hq with ⟨t, _, rfl⟩
    rw [baryWeight_lineMap, baryWeight_second, baryWeight_third] at hqw; linarith
  · subst h
    rw [polyOfList_edgeSet_eq_segment, segment_eq_image_lineMap] at hq
    rcases hq with ⟨t, _, rfl⟩
    rw [baryWeight_lineMap, baryWeight_second, baryWeight_third] at hqu; linarith

/-- Edge-barrier IVT helper: an edge `k` of `l` passing through a point `q` with `λ_u q > 0`,
`λ_w q > 0`, `λ_v q ≥ 0` cannot have an endpoint `x` outside `Δ(u, v, w)` with `λ_v x > 0`. -/
private theorem not_edge_escape_from_triangle {l : List (EuclideanSpace ℝ (Fin 2))}
    (hl : IsSimplePolygonList l)
    (φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (iv : Fin l.length)
    (hφ_conv : ∀ p ∈ convexHull ℝ {q | q ∈ l}, φ (polyOfList l iv) ≤ φ p)
    (hφ_u : φ (polyOfList l iv) < φ (polyOfList l ((finRotate l.length).symm iv)))
    (hφ_w : φ (polyOfList l iv) < φ (polyOfList l (finRotate l.length iv)))
    (huvw : orient2D (polyOfList l ((finRotate l.length).symm iv)) (polyOfList l iv)
      (polyOfList l (finRotate l.length iv)) ≠ 0)
    (k : Fin l.length) (q : EuclideanSpace ℝ (Fin 2)) (hq : q ∈ (polyOfList l).edgeSet ℝ k)
    (hqu : 0 < baryWeight (polyOfList l ((finRotate l.length).symm iv)) (polyOfList l iv)
      (polyOfList l (finRotate l.length iv)) q)
    (hqw : 0 < baryWeight (polyOfList l (finRotate l.length iv))
      (polyOfList l ((finRotate l.length).symm iv)) (polyOfList l iv) q)
    (hqv : 0 ≤ baryWeight (polyOfList l iv) (polyOfList l (finRotate l.length iv))
      (polyOfList l ((finRotate l.length).symm iv)) q)
    (x : EuclideanSpace ℝ (Fin 2))
    (hx : x ∈ ({polyOfList l k, polyOfList l (finRotate l.length k)} : Set _))
    (hxv : 0 < baryWeight (polyOfList l iv) (polyOfList l (finRotate l.length iv))
      (polyOfList l ((finRotate l.length).symm iv)) x)
    (hxnot : x ∉ convexHull ℝ ({polyOfList l ((finRotate l.length).symm iv),
      polyOfList l iv, polyOfList l (finRotate l.length iv)} : Set _)) : False := by
  rcases isSimplePolygonList_iff.mp hl with ⟨_, _, hsimp_l⟩
  obtain ⟨hku, hkv⟩ := edge_ne_incident_of_baryWeight_pos iv k hq hqu hqw
  let u := polyOfList l ((finRotate l.length).symm iv)
  let v := polyOfList l iv
  let w := polyOfList l (finRotate l.length iv)
  have hrot_u : finRotate l.length ((finRotate l.length).symm iv) = iv :=
    (finRotate l.length).apply_symm_apply iv
  have hxq_sub : openSegment ℝ q x ⊆ (polyOfList l).edgeSet ℝ k := by
    rw [polyOfList_edgeSet_eq_segment] at hq ⊢
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact (openSegment_subset_segment ℝ _ _).trans
        ((convex_segment _ _).segment_subset hq (left_mem_segment ℝ _ _))
    · exact (openSegment_subset_segment ℝ _ _).trans
        ((convex_segment _ _).segment_subset hq (right_mem_segment ℝ _ _))
  have hlt : baryWeight u v w x < 0 ∨ baryWeight w u v x < 0 := by
    by_contra hge; push Not at hge
    exact hxnot ((mem_convexHull_triple_iff huvw).mpr ⟨hge.1, hxv.le, hge.2⟩)
  rcases hlt with hxu | hxw
  · let t := baryWeight u v w q / (baryWeight u v w q - baryWeight u v w x)
    have ht0 : 0 < t := div_pos hqu (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    let r := AffineMap.lineMap q x t
    have hr_edge : r ∈ (polyOfList l).edgeSet ℝ k :=
      hxq_sub (by rw [openSegment_eq_image_lineMap]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩)
    have hr_u : baryWeight u v w r = 0 := by
      rw [baryWeight_lineMap]; dsimp only [t]
      field_simp [show baryWeight u v w q - baryWeight u v w x ≠ 0 by linarith]; ring
    have hr_v : 0 < baryWeight v w u r := by rw [baryWeight_lineMap]; nlinarith
    have hr_conv : r ∈ convexHull ℝ {p | p ∈ l} :=
      boundary_subset_convexHull_vertices
        (by simp only [Polygon.boundary, Set.mem_iUnion]; exact ⟨k, hr_edge⟩)
    have hr_w_ge : 0 ≤ baryWeight w u v r := by
      have hrec := baryWeight_reconstruct huvw r
      have hsum := baryWeight_sum huvw r
      rw [hr_u, zero_smul, zero_add] at hrec; rw [hr_u, zero_add] at hsum
      have hφr := hφ_conv r hr_conv
      have hφ_rec : φ r = baryWeight v w u r * φ v + baryWeight w u v r * φ w := by
        have := congrArg φ hrec
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this; exact this.symm
      have hdiff : φ r - φ v = baryWeight w u v r * (φ w - φ v) := by
        have hm := congrArg (· * φ v) hsum; linarith
      nlinarith
    have hr_seg_vw : r ∈ (polyOfList l).edgeSet ℝ iv := by
      rw [polyOfList_edgeSet_eq_segment]
      have hrec := baryWeight_reconstruct huvw r
      have hsum := baryWeight_sum huvw r
      rw [hr_u, zero_smul, zero_add] at hrec; rw [hr_u, zero_add] at hsum
      exact ⟨baryWeight v w u r, baryWeight w u v r, hr_v.le, hr_w_ge, hsum, hrec⟩
    rcases hsimp_l.eq_vertex_of_mem_edgeSet hkv hr_edge hr_seg_vw with ⟨h1, hr_eq⟩ | ⟨h1, hr_eq⟩
    · exact hku ((finRotate l.length).injective (h1.symm.trans hrot_u.symm))
    · have hr_w : r = w := hr_eq.trans (by rw [h1])
      rw [hr_w, baryWeight_second] at hr_v; exact lt_irrefl 0 hr_v
  · let t := baryWeight w u v q / (baryWeight w u v q - baryWeight w u v x)
    have ht0 : 0 < t := div_pos hqw (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    let r := AffineMap.lineMap q x t
    have hr_edge : r ∈ (polyOfList l).edgeSet ℝ k :=
      hxq_sub (by rw [openSegment_eq_image_lineMap]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩)
    have hr_w : baryWeight w u v r = 0 := by
      rw [baryWeight_lineMap]; dsimp only [t]
      field_simp [show baryWeight w u v q - baryWeight w u v x ≠ 0 by linarith]; ring
    have hr_v : 0 < baryWeight v w u r := by rw [baryWeight_lineMap]; nlinarith
    have hr_conv : r ∈ convexHull ℝ {p | p ∈ l} :=
      boundary_subset_convexHull_vertices
        (by simp only [Polygon.boundary, Set.mem_iUnion]; exact ⟨k, hr_edge⟩)
    have hr_u_ge : 0 ≤ baryWeight u v w r := by
      have hrec := baryWeight_reconstruct huvw r
      have hsum := baryWeight_sum huvw r
      rw [hr_w, zero_smul, add_zero] at hrec; rw [hr_w, add_zero] at hsum
      have hφr := hφ_conv r hr_conv
      have hφ_rec : φ r = baryWeight u v w r * φ u + baryWeight v w u r * φ v := by
        have := congrArg φ hrec
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this; exact this.symm
      have hdiff : φ r - φ v = baryWeight u v w r * (φ u - φ v) := by
        have hm := congrArg (· * φ v) hsum; linarith
      nlinarith
    have hr_seg_uv : r ∈ (polyOfList l).edgeSet ℝ ((finRotate l.length).symm iv) := by
      rw [polyOfList_edgeSet_eq_segment, hrot_u]
      have hrec := baryWeight_reconstruct huvw r
      have hsum := baryWeight_sum huvw r
      rw [hr_w, zero_smul, add_zero] at hrec; rw [hr_w, add_zero] at hsum
      exact ⟨baryWeight u v w r, baryWeight v w u r, hr_u_ge, hr_v.le, hsum, hrec⟩
    rcases hsimp_l.eq_vertex_of_mem_edgeSet hku hr_edge hr_seg_uv with ⟨h1, hr_eq⟩ | ⟨h1, hr_eq⟩
    · have hr_u : r = u := hr_eq
      rw [hr_u, baryWeight_third] at hr_v; exact lt_irrefl 0 hr_v
    · exact hkv (h1.trans hrot_u)

/-- **Internal Diagonal Theorem**: Every simple planar polygon with at least `4` vertices has two
non-adjacent vertices whose open connecting segment lies strictly inside `polygonInterior l`. -/
theorem exists_internal_diagonal_of_four_le_length {l : List (EuclideanSpace ℝ (Fin 2))}
    (hl : IsSimplePolygonList l) (h4 : 4 ≤ l.length) :
    ∃ i j : Fin l.length,
      j ≠ i ∧ j ≠ finRotate l.length i ∧ i ≠ finRotate l.length j ∧
      openSegment ℝ (polyOfList l i) (polyOfList l j) ⊆ polygonInterior l := by
  classical
  rcases isSimplePolygonList_iff.mp hl with ⟨_, hnd_l, hsimp_l⟩
  have hne : l ≠ [] := by intro h; simp [h] at h4
  obtain ⟨φ, iv, hiv_min⟩ := exists_strict_linear_min_vertex hne hnd_l
  let iu : Fin l.length := (finRotate l.length).symm iv
  let iw : Fin l.length := finRotate l.length iv
  let u := polyOfList l iu
  let v := polyOfList l iv
  let w := polyOfList l iw
  have hrot_u : finRotate l.length iu = iv := (finRotate l.length).apply_symm_apply iv
  have hrot_v : finRotate l.length iv = iw := rfl
  have hiu_ne_iv : iu ≠ iv := fun h ↦ finRotate_ne_self (by omega) iu (hrot_u.trans h.symm)
  have hiw_ne_iv : iw ≠ iv := finRotate_ne_self (by omega) iv
  have hiu_ne_iw : iu ≠ iw := fun h ↦
    finRotate_two_ne_self (by omega) iu (by rw [hrot_u, hrot_v, ← h])
  have hiw_not_next_iu : iw ≠ finRotate l.length iu := by rw [hrot_u]; exact hiw_ne_iv
  have hiu_not_next_iw : iu ≠ finRotate l.length iw := fun h ↦
    finRotate_three_ne_self (by omega) iu (by rw [hrot_u, hrot_v, ← h])
  have hφ_u : φ v < φ u := hiv_min iu hiu_ne_iv
  have hφ_w : φ v < φ w := hiv_min iw hiw_ne_iv
  have hφ_conv : ∀ p ∈ convexHull ℝ {q | q ∈ l}, φ v ≤ φ p := by
    have hconv : Convex ℝ {q | φ v ≤ φ q} := by
      intro a ha b hb s t hs ht hst
      have ha' : φ v ≤ φ a := ha
      have hb' : φ v ≤ φ b := hb
      change φ v ≤ φ (s • a + t • b)
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hm := congrArg (· * φ v) hst
      nlinarith
    refine convexHull_min (fun p hp ↦ ?_) hconv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    by_cases hji : (⟨j, hj⟩ : Fin l.length) = iv
    · change φ v ≤ φ l[j]
      rw [show l[j] = v by rw [← polyOfList_apply l ⟨j, hj⟩, hji]]
    · change φ v ≤ φ l[j]
      rw [← polyOfList_apply l ⟨j, hj⟩]; exact (hiv_min ⟨j, hj⟩ hji).le
  have huv_ne : u ≠ v := fun h ↦ hφ_u.ne' (congrArg φ h)
  have hwv_ne : w ≠ v := fun h ↦ hφ_w.ne' (congrArg φ h)
  have huvw : orient2D u v w ≠ 0 := by
    intro h0
    have h0' : orient2D v u w = 0 := by rw [orient2D_swap_ab, h0, neg_zero]
    have hlin : ∃ t : ℝ, w - v = t • (u - v) := by
      by_cases hdx : u 0 - v 0 ≠ 0
      · refine ⟨(w 0 - v 0) / (u 0 - v 0), eq_of_coord_eq ?_ ?_⟩
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hdx]
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          rw [orient2D_eq] at h0'; field_simp [hdx]; linarith
      · push Not at hdx
        have hdy : u 1 - v 1 ≠ 0 := fun hdy ↦ huv_ne (eq_of_coord_eq (by linarith) (by linarith))
        refine ⟨(w 1 - v 1) / (u 1 - v 1), eq_of_coord_eq ?_ ?_⟩
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
          rw [orient2D_eq, hdx, zero_mul, zero_sub, neg_eq_zero] at h0'
          have hw0 : w 0 - v 0 = 0 := (mul_eq_zero.mp h0').resolve_left hdy
          rw [hw0, hdx, mul_zero]
        · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hdy]
    obtain ⟨t, ht⟩ := hlin
    have ht0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) ht
    have ht1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) ht
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at ht0 ht1
    have hφ_eq : φ w - φ v = t * (φ u - φ v) := by
      have := congrArg φ ht; rw [map_sub, map_smul, map_sub, smul_eq_mul] at this; exact this
    have ht_pos : 0 < t := by nlinarith
    have hnc := hl.segmentsNoncrossing hiu_ne_iv
    rw [hrot_u, hrot_v, segmentsNoncrossing_iff] at hnc
    rcases le_or_gt t 1 with ht1_le | ht1_gt
    · have hw_seg : w ∈ segment ℝ u v := by
        rw [segment_symm]
        refine ⟨1 - t, t, by linarith, ht_pos.le, by ring, eq_of_coord_eq ?_ ?_⟩ <;>
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
      have hpair := hnc ⟨hw_seg, right_mem_segment ℝ v w⟩
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
      rcases hpair.1 with hw_u | hw_v
      · dsimp only [w, u] at hw_u
        rw [polyOfList_apply, polyOfList_apply] at hw_u
        exact hiu_ne_iw (Fin.ext ((List.Nodup.getElem_inj_iff hnd_l).mp hw_u.symm))
      · exact hwv_ne hw_v
    · have hu_seg : u ∈ segment ℝ v w := by
        refine ⟨1 - t⁻¹, t⁻¹, by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ ht1_gt.le,
          inv_nonneg.mpr ht_pos.le, by ring, eq_of_coord_eq ?_ ?_⟩ <;>
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [ht_pos.ne']; linarith
      have hpair := hnc ⟨left_mem_segment ℝ u v, hu_seg⟩
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
      rcases hpair.2 with hu_v | hu_w
      · exact huv_ne hu_v
      · dsimp only [u, w] at hu_w
        rw [polyOfList_apply, polyOfList_apply] at hu_w
        exact hiu_ne_iw (Fin.ext ((List.Nodup.getElem_inj_iff hnd_l).mp hu_w))
  have hv_wu : orient2D v w u ≠ 0 := by rwa [orient2D_cyclic]
  have hw_uv : orient2D w u v ≠ 0 := by rw [orient2D_cyclic, orient2D_cyclic]; exact huvw
  obtain ⟨ε, hε, hwedge_in⟩ :=
    exists_wedge_subset_polygonInterior hl hne φ iv hφ_conv hφ_u hφ_w huvw
  let otherInTri : Finset (Fin l.length) :=
    Finset.univ.filter fun j ↦ j ≠ iu ∧ j ≠ iv ∧ j ≠ iw ∧
      polyOfList l j ∈ convexHull ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2)))
  by_cases htri : otherInTri.Nonempty
  · obtain ⟨iz, hiz_mem, hiz_max⟩ :=
      otherInTri.exists_max_image (fun j ↦ baryWeight v w u (polyOfList l j)) htri
    rcases Finset.mem_filter.mp hiz_mem with ⟨_, hiz_u, hiz_v, hiz_w, hiz_tri⟩
    let z := polyOfList l iz
    have hiz_not_next : iz ≠ finRotate l.length iv := by rw [hrot_v]; exact hiz_w
    have hiv_not_next : iv ≠ finRotate l.length iz := fun h ↦
      hiz_u ((finRotate l.length).injective (hrot_u.trans h).symm)
    have hbw_z := (mem_convexHull_triple_iff huvw).mp hiz_tri
    have hz_u_pos : 0 < baryWeight u v w z := by
      refine lt_of_le_of_ne hbw_z.1 fun h0 ↦ ?_
      have hseg : z ∈ (polyOfList l).edgeSet ℝ iv := by
        rw [polyOfList_edgeSet_eq_segment, hrot_v]
        have hrec := baryWeight_reconstruct huvw z
        have hsum := baryWeight_sum huvw z
        rw [← h0, zero_smul, zero_add] at hrec; rw [← h0, zero_add] at hsum
        exact ⟨baryWeight v w u z, baryWeight w u v z, hbw_z.2.1, hbw_z.2.2, hsum, hrec⟩
      exact hsimp_l.apply_notMem_edgeSet hiz_v hiz_not_next hseg
    have hz_w_pos : 0 < baryWeight w u v z := by
      refine lt_of_le_of_ne hbw_z.2.2 fun h0 ↦ ?_
      have hseg : z ∈ (polyOfList l).edgeSet ℝ iu := by
        rw [polyOfList_edgeSet_eq_segment, hrot_u]
        have hrec := baryWeight_reconstruct huvw z
        have hsum := baryWeight_sum huvw z
        rw [← h0, zero_smul, add_zero] at hrec; rw [← h0, add_zero] at hsum
        exact ⟨baryWeight u v w z, baryWeight v w u z, hbw_z.1, hbw_z.2.1, hsum, hrec⟩
      exact hsimp_l.apply_notMem_edgeSet hiz_u (by rw [hrot_u]; exact hiz_v) hseg
    have hz_v_lt : baryWeight v w u z < 1 := by linarith [baryWeight_sum huvw z]
    have hdisj_vz : Disjoint (openSegment ℝ v z) ((polyOfList l).boundary ℝ) := by
      rw [Set.disjoint_left]
      intro q hq hbd
      rw [openSegment_eq_image_lineMap] at hq
      rcases hq with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have hqu : 0 < baryWeight u v w (AffineMap.lineMap v z t) := by
        rw [baryWeight_lineMap, baryWeight_second]; nlinarith
      have hqw : 0 < baryWeight w u v (AffineMap.lineMap v z t) := by
        rw [baryWeight_lineMap, baryWeight_third]; nlinarith
      have hqv : baryWeight v w u z < baryWeight v w u (AffineMap.lineMap v z t) := by
        rw [baryWeight_lineMap, baryWeight_self hv_wu]; nlinarith
      simp only [Polygon.boundary, Set.mem_iUnion] at hbd
      rcases hbd with ⟨k, hk⟩
      have hseg_k := polyOfList_edgeSet_eq_segment l k ▸ hk
      rw [segment_eq_image_lineMap] at hseg_k
      rcases hseg_k with ⟨s, ⟨hs0, hs1⟩, hq_eq⟩
      have hmax_end : baryWeight v w u (AffineMap.lineMap v z t) ≤
          baryWeight v w u (polyOfList l k) ∨
          baryWeight v w u (AffineMap.lineMap v z t) ≤
          baryWeight v w u (polyOfList l (finRotate l.length k)) := by
        rw [← hq_eq, baryWeight_lineMap]
        rcases le_total (baryWeight v w u (polyOfList l k))
            (baryWeight v w u (polyOfList l (finRotate l.length k))) with h | h
        · exact Or.inr (by nlinarith)
        · exact Or.inl (by nlinarith)
      have hcheck_end : ∀ j : Fin l.length,
          polyOfList l j ∈ ({polyOfList l k, polyOfList l (finRotate l.length k)} : Set _) →
          baryWeight v w u (AffineMap.lineMap v z t) ≤ baryWeight v w u (polyOfList l j) →
            False := by
        intro j hj_mem hj_ge
        have hj_u : j ≠ iu := fun h ↦ by
          rw [h, show polyOfList l iu = u from rfl, baryWeight_third] at hj_ge; linarith [hbw_z.2.1]
        have hj_w : j ≠ iw := fun h ↦ by
          rw [h, show polyOfList l iw =
            w from rfl, baryWeight_second] at hj_ge; linarith [hbw_z.2.1]
        have hj_v : j ≠ iv := by
          intro h
          have hj_mem' := hj_mem
          rw [h] at hj_mem'
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj_mem'
          rcases hj_mem' with h1 | h1
          · rw [polyOfList_apply, polyOfList_apply] at h1
            have hk_iv : k = iv := Fin.ext ((List.Nodup.getElem_inj_iff hnd_l).mp h1.symm)
            rw [hk_iv, polyOfList_edgeSet_eq_segment, hrot_v, segment_eq_image_lineMap] at hk
            rcases hk with ⟨r, _, hr⟩
            rw [← hr, baryWeight_lineMap, baryWeight_second, baryWeight_third] at hqu; linarith
          · rw [polyOfList_apply, polyOfList_apply] at h1
            have hk_iu : k = iu := (finRotate l.length).injective
              ((Fin.ext ((List.Nodup.getElem_inj_iff hnd_l).mp h1.symm)).trans hrot_u.symm)
            rw [hk_iu, polyOfList_edgeSet_eq_segment, hrot_u, segment_eq_image_lineMap] at hk
            rcases hk with ⟨r, _, hr⟩
            rw [← hr, baryWeight_lineMap, baryWeight_second, baryWeight_third] at hqw; linarith
        have hj_not_tri : polyOfList l j ∉ convexHull ℝ ({u, v, w} : Set _) := fun hj_tri ↦
          by linarith [hiz_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_u, hj_v, hj_w,
            hj_tri⟩)]
        exact not_edge_escape_from_triangle hl φ iv hφ_conv hφ_u hφ_w huvw k _ hk hqu hqw
          (by linarith [hbw_z.2.1]) (polyOfList l j) hj_mem (by linarith [hbw_z.2.1]) hj_not_tri
      rcases hmax_end with h1 | h2
      · exact hcheck_end k (Or.inl rfl) h1
      · exact hcheck_end (finRotate l.length k) (Or.inr rfl) h2
    have hzv_ne : z ≠ v := fun h ↦ by
      dsimp only [z, v] at h
      rw [polyOfList_apply, polyOfList_apply] at h
      exact hiz_v (Fin.ext ((List.Nodup.getElem_inj_iff hnd_l).mp h))
    have hdz : 0 < dist z v := dist_pos.mpr hzv_ne
    let t₀ := min (1 / 2) (ε / (2 * dist z v))
    have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (by positivity)
    have ht₀_lt1 : t₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let p₀ := AffineMap.lineMap v z t₀
    have hp₀_open : p₀ ∈ openSegment ℝ v z := by
      rw [openSegment_eq_image_lineMap]; exact ⟨t₀, ⟨ht₀_pos, ht₀_lt1⟩, rfl⟩
    have hp₀_ball : p₀ ∈ Metric.ball v ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : p₀ - v = t₀ • (z - v) := by
        apply eq_of_coord_eq <;>
        · simp only [p₀, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.sub_apply,
            PiLp.smul_apply, smul_eq_mul]; ring
      rw [hsub, norm_smul, Real.norm_of_nonneg ht₀_pos.le, ← dist_eq_norm]
      calc t₀ * dist z v ≤ (ε / (2 * dist z v)) * dist z v :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hdz.le
        _ = ε / 2 := by field_simp [hdz.ne']
        _ < ε := half_lt_self hε
    have hp₀_int : p₀ ∈ polygonInterior l := hwedge_in p₀ hp₀_ball
      (by rw [baryWeight_lineMap, baryWeight_second]; nlinarith)
      (by rw [baryWeight_lineMap, baryWeight_third]; nlinarith)
    have hsub_filled : openSegment ℝ v z ⊆ polygonFilledHull l := by
      have hsubC := ((convex_openSegment (𝕜 := ℝ) v z).isPreconnected.image _
        toComplex.continuous.continuousOn).subset_filledHull
        (Set.disjoint_image_of_injective toComplex.injective hdisj_vz)
        ⟨toComplex p₀, ⟨p₀, hp₀_open, rfl⟩,
          mem_polygonFilledHull_iff.mp (mem_polygonInterior_iff.mp hp₀_int).1⟩
      intro p hp; exact mem_polygonFilledHull_iff.mpr (hsubC ⟨p, hp, rfl⟩)
    refine ⟨iv, iz, hiz_v, hiz_not_next, hiv_not_next, fun p hp ↦
      mem_polygonInterior_iff.mpr ⟨hsub_filled hp, Set.disjoint_left.mp hdisj_vz hp⟩⟩
  · have hno_other : ∀ j : Fin l.length, j ≠ iu → j ≠ iv → j ≠ iw →
        polyOfList l j ∉ convexHull ℝ ({u, v, w} : Set (EuclideanSpace ℝ (Fin 2))) :=
      fun j h1 h2 h3 htri' ↦ htri ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1, h2, h3, htri'⟩⟩
    let C : Set (EuclideanSpace ℝ (Fin 2)) :=
      {q | 0 < baryWeight u v w q ∧ 0 < baryWeight w u v q ∧ 0 ≤ baryWeight v w u q}
    have hC_conv : Convex ℝ C := by
      intro x hx y hy s t hs ht hst
      have heq : s • x + t • y = AffineMap.lineMap y x s := by
        rw [AffineMap.lineMap_apply_module, show 1 - s = t by linarith, add_comm]
      have hx1 : 0 < baryWeight u v w x := hx.1
      have hx2 : 0 < baryWeight w u v x := hx.2.1
      have hx3 : 0 ≤ baryWeight v w u x := hx.2.2
      have hy1 : 0 < baryWeight u v w y := hy.1
      have hy2 : 0 < baryWeight w u v y := hy.2.1
      have hy3 : 0 ≤ baryWeight v w u y := hy.2.2
      refine ⟨?_, ?_, ?_⟩
      · rw [heq, baryWeight_lineMap]
        rcases eq_or_lt_of_le hs with rfl | hs' <;> nlinarith
      · rw [heq, baryWeight_lineMap]
        rcases eq_or_lt_of_le hs with rfl | hs' <;> nlinarith
      · rw [heq, baryWeight_lineMap]; nlinarith
    have hC_disj : Disjoint C ((polyOfList l).boundary ℝ) := by
      rw [Set.disjoint_left]
      intro q hq hbd
      simp only [Polygon.boundary, Set.mem_iUnion] at hbd
      rcases hbd with ⟨k, hk⟩
      have hseg_k := polyOfList_edgeSet_eq_segment l k ▸ hk
      let p₁ := polyOfList l k
      let p₂ := polyOfList l (finRotate l.length k)
      have hku : k ≠ iu := by
        intro h; rw [h, polyOfList_edgeSet_eq_segment, hrot_u, segment_eq_image_lineMap] at hk
        rcases hk with ⟨t, _, htk⟩
        have hq' : 0 < baryWeight w u v q := hq.2.1
        rw [← htk, baryWeight_lineMap, baryWeight_second, baryWeight_third] at hq'; linarith
      have hkv : k ≠ iv := by
        intro h; rw [h, polyOfList_edgeSet_eq_segment, hrot_v, segment_eq_image_lineMap] at hk
        rcases hk with ⟨t, _, htk⟩
        have hq' : 0 < baryWeight u v w q := hq.1
        rw [← htk, baryWeight_lineMap, baryWeight_second, baryWeight_third] at hq'; linarith
      by_cases hp1_pos : 0 < baryWeight v w u p₁
      · have hk_w : k ≠ iw := fun h ↦ by
          have : p₁ = w := by dsimp only [p₁, w]; rw [h]
          rw [this, baryWeight_second] at hp1_pos; exact lt_irrefl 0 hp1_pos
        exact not_edge_escape_from_triangle hl φ iv hφ_conv hφ_u hφ_w huvw k q hk hq.1 hq.2.1
          hq.2.2 p₁ (Or.inl rfl) hp1_pos (hno_other k hku hkv hk_w)
      · by_cases hp2_pos : 0 < baryWeight v w u p₂
        · have hk2_u : finRotate l.length k ≠ iu := fun h ↦ by
            have : p₂ = u := by dsimp only [p₂, u]; rw [h]
            rw [this, baryWeight_third] at hp2_pos; exact lt_irrefl 0 hp2_pos
          have hk2_v : finRotate l.length k ≠ iv := fun h ↦
            hku ((finRotate l.length).injective (h.trans hrot_u.symm))
          have hk2_w : finRotate l.length k ≠ iw := fun h ↦ by
            have : p₂ = w := by dsimp only [p₂, w]; rw [h]
            rw [this, baryWeight_second] at hp2_pos; exact lt_irrefl 0 hp2_pos
          exact not_edge_escape_from_triangle hl φ iv hφ_conv hφ_u hφ_w huvw k q hk hq.1 hq.2.1
            hq.2.2 p₂ (Or.inr rfl) hp2_pos (hno_other (finRotate l.length k) hk2_u hk2_v hk2_w)
        · push Not at hp1_pos hp2_pos
          rw [segment_eq_image_lineMap] at hseg_k
          rcases hseg_k with ⟨s, ⟨hs0, hs1⟩, hq_eq⟩
          have hqv0 : baryWeight v w u q = 0 := by
            have hle : (1 - s) * baryWeight v w u p₁ + s * baryWeight v w u p₂ ≤ 0 := by nlinarith
            have hq22 : 0 ≤ baryWeight v w u q := hq.2.2
            rw [← hq_eq, baryWeight_lineMap] at hq22 ⊢
            exact le_antisymm hle hq22
          have hs_pos : 0 < s := by
            refine lt_of_le_of_ne hs0 fun h0 ↦ ?_
            have hqp1 : p₁ = q := by rw [← hq_eq, ← h0, AffineMap.lineMap_apply_zero]
            have hp1_tri : p₁ ∈ convexHull ℝ ({u, v, w} : Set _) :=
              (mem_convexHull_triple_iff huvw).mpr
                ⟨by rw [hqp1]; exact hq.1.le, by rw [hqp1]; exact hq.2.2,
                 by rw [hqp1]; exact hq.2.1.le⟩
            have hk_w : k ≠ iw := fun h ↦ by
              have : q = w := hqp1.symm.trans (by dsimp only [p₁, w]; rw [h])
              have hq1 : 0 < baryWeight u v w q := hq.1
              rw [this, baryWeight_third] at hq1; exact lt_irrefl 0 hq1
            exact hno_other k hku hkv hk_w hp1_tri
          have hs_lt1 : s < 1 := by
            refine lt_of_le_of_ne hs1 fun h1 ↦ ?_
            have hqp2 : p₂ = q := by rw [← hq_eq, h1, AffineMap.lineMap_apply_one]
            have hp2_tri : p₂ ∈ convexHull ℝ ({u, v, w} : Set _) :=
              (mem_convexHull_triple_iff huvw).mpr
                ⟨by rw [hqp2]; exact hq.1.le, by rw [hqp2]; exact hq.2.2,
                 by rw [hqp2]; exact hq.2.1.le⟩
            have hk2_u : finRotate l.length k ≠ iu := fun h ↦ by
              have : q = u := hqp2.symm.trans (by dsimp only [p₂, u]; rw [h])
              have hq2 : 0 < baryWeight w u v q := hq.2.1
              rw [this, baryWeight_second] at hq2; exact lt_irrefl 0 hq2
            have hk2_v : finRotate l.length k ≠ iv := fun h ↦
              hku ((finRotate l.length).injective (h.trans hrot_u.symm))
            have hk2_w : finRotate l.length k ≠ iw := fun h ↦ by
              have : q = w := hqp2.symm.trans (by dsimp only [p₂, w]; rw [h])
              have hq1 : 0 < baryWeight u v w q := hq.1
              rw [this, baryWeight_third] at hq1; exact lt_irrefl 0 hq1
            exact hno_other (finRotate l.length k) hk2_u hk2_v hk2_w hp2_tri
          have hp1_0 : baryWeight v w u p₁ = 0 := by
            rw [← hq_eq, baryWeight_lineMap] at hqv0; nlinarith
          have hp2_0 : baryWeight v w u p₂ = 0 := by
            rw [← hq_eq, baryWeight_lineMap] at hqv0; nlinarith
          have hp1_sum : baryWeight u v w p₁ + baryWeight w u v p₁ = 1 := by
            linarith [baryWeight_sum huvw p₁]
          have hp2_sum : baryWeight u v w p₂ + baryWeight w u v p₂ = 1 := by
            linarith [baryWeight_sum huvw p₂]
          have hp1_out : baryWeight w u v p₁ ≤ 0 ∨ 1 ≤ baryWeight w u v p₁ := by
            by_contra h; push Not at h
            have htri1 : p₁ ∈ convexHull ℝ ({u, v, w} : Set _) :=
              (mem_convexHull_triple_iff huvw).mpr ⟨by linarith, hp1_0.ge, h.1.le⟩
            have hk_w : k ≠ iw := fun heq ↦ by
              have : p₁ = w := by dsimp only [p₁, w]; rw [heq]
              rw [this, baryWeight_self hw_uv] at h; linarith
            exact hno_other k hku hkv hk_w htri1
          have hp2_out : baryWeight w u v p₂ ≤ 0 ∨ 1 ≤ baryWeight w u v p₂ := by
            by_contra h; push Not at h
            have htri2 : p₂ ∈ convexHull ℝ ({u, v, w} : Set _) :=
              (mem_convexHull_triple_iff huvw).mpr ⟨by linarith, hp2_0.ge, h.1.le⟩
            have hk2_u : finRotate l.length k ≠ iu := fun heq ↦ by
              have : p₂ = u := by dsimp only [p₂, u]; rw [heq]
              rw [this, baryWeight_second] at h; linarith
            have hk2_v : finRotate l.length k ≠ iv := fun heq ↦
              hku ((finRotate l.length).injective (heq.trans hrot_u.symm))
            have hk2_w : finRotate l.length k ≠ iw := fun heq ↦ by
              have : p₂ = w := by dsimp only [p₂, w]; rw [heq]
              rw [this, baryWeight_self hw_uv] at h; linarith
            exact hno_other (finRotate l.length k) hk2_u hk2_v hk2_w htri2
          have hqw_lt1 : baryWeight w u v q < 1 := by linarith [baryWeight_sum huvw q, hq.1]
          have hq_bw : baryWeight w u v q =
              (1 - s) * baryWeight w u v p₁ + s * baryWeight w u v p₂ := by
            rw [← hq_eq, baryWeight_lineMap]
          have hboth_in : (baryWeight w u v p₁ ≤ 0 ∧ 1 ≤ baryWeight w u v p₂) ∨
              (1 ≤ baryWeight w u v p₁ ∧ baryWeight w u v p₂ ≤ 0) := by
            have hq21 : 0 < baryWeight w u v q := hq.2.1
            rcases hp1_out with h1 | h1 <;> rcases hp2_out with h2 | h2
            · nlinarith
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩
            · nlinarith
          have hrec1 := baryWeight_reconstruct huvw p₁
          have hrec2 := baryWeight_reconstruct huvw p₂
          rw [hp1_0, zero_smul, add_zero] at hrec1
          rw [hp2_0, zero_smul, add_zero] at hrec2
          have hseg_of_target : ∀ (target : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
              (c = 0 → target = u) → (c = 1 → target = w) → (c = 0 ∨ c = 1) →
              target ∈ (polyOfList l).edgeSet ℝ k := by
            intro target c hc0 hc1 hcor
            rw [polyOfList_edgeSet_eq_segment]
            have htarget_eq : target = (1 - c) • u + c • w := by
              rcases hcor with rfl | rfl
              · simp [hc0 rfl]
              · simp [hc1 rfl]
            have hcomb : ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
                (1 - α) * baryWeight w u v p₁ + α * baryWeight w u v p₂ = c →
                (1 - α) • p₁ + α • p₂ = target := by
              intro α _ _ hα
              have hαu : (1 - α) * baryWeight u v w p₁ + α * baryWeight u v w p₂ = 1 - c := by
                nlinarith
              rw [← hrec1, ← hrec2, htarget_eq]
              simp only [smul_add, smul_smul]
              rw [add_add_add_comm, ← add_smul, ← add_smul, hαu, hα]
            rcases hboth_in with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · let α := (c - baryWeight w u v p₁) / (baryWeight w u v p₂ - baryWeight w u v p₁)
              have hden : 0 < baryWeight w u v p₂ - baryWeight w u v p₁ := by linarith
              have hc_bd : 0 ≤ c ∧ c ≤ 1 := by rcases hcor with rfl | rfl <;> norm_num
              have hα0 : 0 ≤ α := div_nonneg (by linarith) hden.le
              have hα1 : α ≤ 1 := (div_le_one hden).mpr (by linarith)
              exact ⟨1 - α, α, by linarith, hα0, by ring, hcomb α hα0 hα1 (by
                dsimp only [α]; field_simp [hden.ne']; ring)⟩
            · let α := (baryWeight w u v p₁ - c) / (baryWeight w u v p₁ - baryWeight w u v p₂)
              have hden : 0 < baryWeight w u v p₁ - baryWeight w u v p₂ := by linarith
              have hc_bd : 0 ≤ c ∧ c ≤ 1 := by rcases hcor with rfl | rfl <;> norm_num
              have hα0 : 0 ≤ α := div_nonneg (by linarith) hden.le
              have hα1 : α ≤ 1 := (div_le_one hden).mpr (by linarith)
              exact ⟨1 - α, α, by linarith, hα0, by ring, hcomb α hα0 hα1 (by
                dsimp only [α]; field_simp [hden.ne']; ring)⟩
          have hu_in_k : u ∈ (polyOfList l).edgeSet ℝ k :=
            hseg_of_target u 0 (fun _ ↦ rfl) (by norm_num) (Or.inl rfl)
          have hw_in_k : w ∈ (polyOfList l).edgeSet ℝ k :=
            hseg_of_target w 1 (by norm_num) (fun _ ↦ rfl) (Or.inr rfl)
          have hk_inc_u : iu = k ∨ iu = finRotate l.length k := by
            by_contra h; push Not at h; exact hsimp_l.apply_notMem_edgeSet h.1 h.2 hu_in_k
          have hk_inc_w : iw = k ∨ iw = finRotate l.length k := by
            by_contra h; push Not at h; exact hsimp_l.apply_notMem_edgeSet h.1 h.2 hw_in_k
          rcases hk_inc_u with h1 | h1
          · exact hku h1.symm
          · rcases hk_inc_w with h2 | h2
            · exact hiu_not_next_iw (h1.trans (congrArg (finRotate l.length) h2.symm))
            · exact hiu_ne_iw (h1.trans h2.symm)
    let dvec := (u - v) + (w - v)
    have hdvec_pos : 0 < ‖dvec‖ := norm_pos_iff.mpr fun h0 ↦ by
      have := congrArg φ h0; rw [map_add, map_sub, map_sub, map_zero] at this; linarith
    let t₀ := min (1 / 4) (ε / (2 * ‖dvec‖))
    have ht₀ : 0 < t₀ := lt_min (by norm_num) (by positivity)
    let p₀ := v + t₀ • dvec
    have hp₀_ball : p₀ ∈ Metric.ball v ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht₀.le]
      calc t₀ * ‖dvec‖ ≤ (ε / (2 * ‖dvec‖)) * ‖dvec‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hdvec_pos.le
        _ = ε / 2 := by field_simp [hdvec_pos.ne']
        _ < ε := half_lt_self hε
    have hp₀_u : baryWeight u v w p₀ = t₀ := by
      have hlin : baryWeight u v w (v + t₀ • ((u - v) + (w - v))) =
          baryWeight u v w v + t₀ * ((baryWeight u v w u - baryWeight u v w v) +
            (baryWeight u v w w - baryWeight u v w v)) := by
        simp only [baryWeight_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]; ring
      change baryWeight u v w (v + t₀ • ((u - v) + (w - v))) = t₀
      rw [hlin, baryWeight_self huvw, baryWeight_second, baryWeight_third]; ring
    have hp₀_w : baryWeight w u v p₀ = t₀ := by
      have hlin : baryWeight w u v (v + t₀ • ((u - v) + (w - v))) =
          baryWeight w u v v + t₀ * ((baryWeight w u v u - baryWeight w u v v) +
            (baryWeight w u v w - baryWeight w u v v)) := by
        simp only [baryWeight_eq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul]; ring
      change baryWeight w u v (v + t₀ • ((u - v) + (w - v))) = t₀
      rw [hlin, baryWeight_self hw_uv, baryWeight_second, baryWeight_third]; ring
    have hp₀_v : 0 ≤ baryWeight v w u p₀ := by
      have hsum := baryWeight_sum huvw p₀
      have ht_le : t₀ ≤ 1 / 4 := min_le_left _ _
      linarith
    have hp₀_C : p₀ ∈ C := ⟨by rw [hp₀_u]; exact ht₀, by rw [hp₀_w]; exact ht₀, hp₀_v⟩
    have hp₀_int : p₀ ∈ polygonInterior l :=
      hwedge_in p₀ hp₀_ball (by rw [hp₀_u]; exact ht₀) (by rw [hp₀_w]; exact ht₀)
    have hC_filled : C ⊆ polygonFilledHull l := by
      have hsubC := (hC_conv.isPreconnected.image _
        toComplex.continuous.continuousOn).subset_filledHull
        (Set.disjoint_image_of_injective toComplex.injective hC_disj)
        ⟨toComplex p₀, ⟨p₀, hp₀_C, rfl⟩,
          mem_polygonFilledHull_iff.mp (mem_polygonInterior_iff.mp hp₀_int).1⟩
      intro p hp; exact mem_polygonFilledHull_iff.mpr (hsubC ⟨p, hp, rfl⟩)
    have huw_sub_C : openSegment ℝ u w ⊆ C := by
      intro p hp
      rw [openSegment_eq_image_lineMap] at hp
      rcases hp with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [baryWeight_lineMap, baryWeight_self huvw, baryWeight_third]; linarith
      · rw [baryWeight_lineMap, baryWeight_second, baryWeight_self hw_uv]; linarith
      · rw [baryWeight_lineMap, baryWeight_third, baryWeight_second]; linarith
    refine ⟨iu, iw, hiu_ne_iw.symm, hiw_not_next_iu, hiu_not_next_iw, fun p hp ↦
      mem_polygonInterior_iff.mpr ⟨hC_filled (huw_sub_C hp),
        Set.disjoint_left.mp hC_disj (huw_sub_C hp)⟩⟩

end Papers.arxiv_2303_00147
