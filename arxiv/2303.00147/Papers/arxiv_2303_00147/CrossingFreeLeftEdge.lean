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
public import Papers.arxiv_2303_00147.CrossingFreeDefs

import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Left-Halfplane Visibility Edge in a Maximal Crossing-Free Graph

Proves `exists_edge_into_left_halfplane`: in a maximal crossing-free straight-line graph `E` on
`V = P ∪ {A, B, C}`, every directed edge `(u, v)` with a vertex of `V` strictly to its left has
some neighbor `w ∈ V` with `0 < orient2D u v w` and `s(u, w) ∈ E`.

The proof uses elementary finite optimization inside the planar triangle `Δ(u, x, a')` formed by
the first blocking edge hit along a ray from `u`, avoiding any topological visibility-polygon
machinery.

## Main results

* `exists_edge_into_left_halfplane`: existence of an edge of `E` incident to `u` strictly to the
  left of `(u, v)`.
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-- Unordered pairs with equal `Sym2` span identical closed segments. -/
private theorem segment_eq_of_sym2_eq {x y a b : EuclideanSpace ℝ (Fin 2)}
    (h : s(x, y) = s(a, b)) : segment ℝ x y = segment ℝ a b := by
  rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact segment_symm ℝ x y

/-- If `b = AffineMap.lineMap a b t` with `a ≠ b`, then `t = 1`. -/
private theorem lineMap_eq_right_iff {a b : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hab : a ≠ b) (h : b = AffineMap.lineMap a b t) : t = 1 := by
  by_contra hne
  have h0 : (1 - t) • (b - a) = 0 := by
    apply eq_of_coord_eq
    · have hc := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hc ⊢; linarith
    · have hc := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hc ⊢; linarith
  rcases smul_eq_zero.mp h0 with hsc | hvec
  · exact hne (by linarith)
  · exact hab (sub_eq_zero.mp hvec).symm

/-- Affine linearity of `orient2D u v` on a 3-point affine combination centered at `u`. -/
private theorem orient2D_affine_comb {u v x a : EuclideanSpace ℝ (Fin 2)} {α β γ : ℝ}
    (hsum : α + β + γ = 1) :
    orient2D u v (α • u + β • x + γ • a) = β * orient2D u v x + γ * orient2D u v a := by
  simp only [orient2D_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h0 : α * u 0 + β * x 0 + γ * a 0 - u 0 = β * (x 0 - u 0) + γ * (a 0 - u 0) := by
    linear_combination (hsum) * u 0
  have h1 : α * u 1 + β * x 1 + γ * a 1 - u 1 = β * (x 1 - u 1) + γ * (a 1 - u 1) := by
    linear_combination (hsum) * u 1
  rw [h0, h1]; ring

/-- If `x` is the first hit on `M` along a ray from `u` into `{orient2D u v > 0}` and lies in
`openSegment a' b'` of a non-`u`-incident edge `s(a', b') ∈ E`, then `u, x, a'` are not
collinear. -/
private theorem orient2D_ne_zero_of_blocking_edge
    {V : Finset (EuclideanSpace ℝ (Fin 2))}
    {u v x a' b' : EuclideanSpace ℝ (Fin 2)}
    (huV : u ∈ V) (ha'V : a' ∈ V) (hb'V : b' ∈ V)
    (hux_ne : u ≠ x) (ha'b'_ne : a' ≠ b') (hu_not : u ∉ s(a', b'))
    (hx_pos : 0 < orient2D u v x) (ha'_pos : 0 < orient2D u v a')
    (hx_open' : x ∈ openSegment ℝ a' b')
    (hux_disj_V : Disjoint (openSegment ℝ u x) ((V.erase u : Finset _) : Set _))
    (ha'b'_disj_V : Disjoint (openSegment ℝ a' b') (V : Set _)) :
    orient2D u x a' ≠ 0 := by
  intro h0
  have hx_open_copy := hx_open'
  rw [openSegment_eq_image_lineMap] at hx_open_copy
  rcases hx_open_copy with ⟨s, ⟨hs0, hs1⟩, hx_eq⟩
  have hlin : ∃ c : ℝ, a' - u = c • (x - u) := by
    by_cases hdx : x 0 - u 0 ≠ 0
    · refine ⟨(a' 0 - u 0) / (x 0 - u 0), eq_of_coord_eq ?_ ?_⟩
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hdx]
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [orient2D_eq] at h0; field_simp [hdx]; linarith
    · push Not at hdx
      have hdy : x 1 - u 1 ≠ 0 := fun hdy ↦
        hux_ne (eq_of_coord_eq (by linarith) (by linarith)).symm
      refine ⟨(a' 1 - u 1) / (x 1 - u 1), eq_of_coord_eq ?_ ?_⟩
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        rw [orient2D_eq, hdx, zero_mul, zero_sub, neg_eq_zero] at h0
        have : a' 0 - u 0 = 0 := (mul_eq_zero.mp h0).resolve_left hdy
        rw [this, hdx, mul_zero]
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hdy]
  obtain ⟨c, hc⟩ := hlin
  have hc0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hc
  have hc1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hc
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hc0 hc1
  have ha'u_ne : a' ≠ u := fun h ↦ hu_not (h ▸ Sym2.mem_mk_left a' b')
  have hc_ne0 : c ≠ 0 := fun h ↦ ha'u_ne
    (eq_of_coord_eq (by rw [h] at hc0; linarith) (by rw [h] at hc1; linarith))
  have hc_ne1 : c ≠ 1 := fun h ↦ by
    have ha'x : a' = x := eq_of_coord_eq (by rw [h] at hc0; linarith) (by rw [h] at hc1; linarith)
    exact left_notMem_openSegment_of_ne ha'b'_ne (ha'x ▸ hx_open')
  have hc_pos : 0 < c := by
    have h1 : orient2D u v a' = c * orient2D u v x := by
      rw [orient2D_eq, orient2D_eq, hc0, hc1]; ring
    nlinarith
  rcases lt_or_gt_of_ne hc_ne1 with hclt | hcgt
  · have ha'_open : a' ∈ openSegment ℝ u x := by
      rw [openSegment_eq_image_lineMap]
      refine ⟨c, ⟨hc_pos, hclt⟩, eq_of_coord_eq ?_ ?_⟩ <;>
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linarith
    exact Set.disjoint_left.mp hux_disj_V ha'_open
      (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨ha'u_ne, ha'V⟩))
  · have hx0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hx_eq
    have hx1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hx_eq
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hx0 hx1
    let c' := (1 - (1 - s) * c) / s
    have hc'_lt1 : c' < 1 := by dsimp only [c']; rw [div_lt_one hs0]; nlinarith
    have hb'0 : b' 0 - u 0 = c' * (x 0 - u 0) := by
      dsimp only [c']; field_simp [hs0.ne']
      linear_combination hx0 - (1 - s) * hc0
    have hb'1 : b' 1 - u 1 = c' * (x 1 - u 1) := by
      dsimp only [c']; field_simp [hs0.ne']
      linear_combination hx1 - (1 - s) * hc1
    have hb'u_ne : b' ≠ u := fun h ↦ hu_not (h ▸ Sym2.mem_mk_right a' b')
    rcases lt_trichotomy c' 0 with hc'neg | hc'0 | hc'pos
    · let t_u := c / (c - c')
      have htu0 : 0 < t_u := div_pos hc_pos (by linarith)
      have htu1 : t_u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hu_open : u ∈ openSegment ℝ a' b' := by
        rw [openSegment_eq_image_lineMap]
        refine ⟨t_u, ⟨htu0, htu1⟩, eq_of_coord_eq ?_ ?_⟩ <;>
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp only [t_u]; field_simp [show c - c' ≠ 0 by linarith]; nlinarith
      exact Set.disjoint_left.mp ha'b'_disj_V hu_open (Finset.mem_coe.mpr huV)
    · exact hb'u_ne (eq_of_coord_eq (by rw [hc'0] at hb'0; linarith)
        (by rw [hc'0] at hb'1; linarith))
    · have hb'_open : b' ∈ openSegment ℝ u x := by
        rw [openSegment_eq_image_lineMap]
        refine ⟨c', ⟨hc'pos, hc'_lt1⟩, eq_of_coord_eq ?_ ?_⟩ <;>
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linarith
      exact Set.disjoint_left.mp hux_disj_V hb'_open
        (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hb'u_ne, hb'V⟩))

/-- Helper: given `zstar` minimizing `(λ_{a'}/(λ_x + λ_{a'}), λ_x + λ_{a'})` over
`V \ {u}` inside `Δ(u, x, a')`, no non-`u`-incident edge `s(c, d) ∈ E` can meet
`openSegment ℝ u zstar`. -/
private theorem not_mem_edge_of_min_wedge
    {V : Finset (EuclideanSpace ℝ (Fin 2))}
    {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hcf : IsCrossingFreeGraph V E)
    {u x a' b' zstar c d : EuclideanSpace ℝ (Fin 2)}
    (heE' : s(a', b') ∈ E) (ha'b'_ne : a' ≠ b') (hx_open' : x ∈ openSegment ℝ a' b')
    (huxa' : orient2D u x a' ≠ 0)
    (hux_disj_edge : ∀ p q, s(p, q) ∈ E → u ∉ s(p, q) →
      Disjoint (openSegment ℝ u x) (segment ℝ p q))
    (hzstar_bw : 0 ≤ baryWeight u x a' zstar ∧ 0 ≤ baryWeight x a' u zstar ∧
      0 ≤ baryWeight a' u x zstar)
    (hzstar_a'_pos : 0 < baryWeight a' u x zstar)
    (hzstar_den : 0 < baryWeight x a' u zstar + baryWeight a' u x zstar)
    (hmin_rat : ∀ z ∈ V, z ≠ u →
      z ∈ convexHull ℝ ({u, x, a'} : Set (EuclideanSpace ℝ (Fin 2))) →
      baryWeight a' u x zstar / (baryWeight x a' u zstar + baryWeight a' u x zstar) ≤
        baryWeight a' u x z / (baryWeight x a' u z + baryWeight a' u x z))
    (hmin_den : ∀ z ∈ V, z ≠ u →
      z ∈ convexHull ℝ ({u, x, a'} : Set (EuclideanSpace ℝ (Fin 2))) →
      baryWeight a' u x z / (baryWeight x a' u z + baryWeight a' u x z) =
        baryWeight a' u x zstar / (baryWeight x a' u zstar + baryWeight a' u x zstar) →
      baryWeight x a' u zstar + baryWeight a' u x zstar ≤
        baryWeight x a' u z + baryWeight a' u x z)
    (hfE : s(c, d) ∈ E) (huf : u ∉ s(c, d)) (hu_not_seg : u ∉ segment ℝ c d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hq_seg : AffineMap.lineMap u zstar s ∈ segment ℝ c d) : False := by
  have hcf' := isCrossingFreeGraph_iff.mp hcf
  let K := convexHull ℝ ({u, x, a'} : Set (EuclideanSpace ℝ (Fin 2)))
  let ρ := baryWeight a' u x zstar / (baryWeight x a' u zstar + baryWeight a' u x zstar)
  have hρ_pos : 0 < ρ := div_pos hzstar_a'_pos hzstar_den
  have hρ_le1 : ρ ≤ 1 := (div_le_one hzstar_den).mpr (by linarith [hzstar_bw.2.1])
  let y := AffineMap.lineMap x a' ρ
  have huy_orient : orient2D u x y = ρ * orient2D u x a' := by
    rw [orient2D_lineMap_right, orient2D_self_right, mul_zero, zero_add]
  have huxy_ne : orient2D u x y ≠ 0 := by
    rw [huy_orient]; exact mul_ne_zero hρ_pos.ne' huxa'
  have hbw_T1_u : ∀ p, baryWeight u x y p = baryWeight u x a' p := by
    intro p
    have hnum : orient2D x y p = ρ * orient2D x a' p := by
      dsimp only [y]
      rw [orient2D_swap_bc, orient2D_lineMap_right, orient2D_self_outer,
        mul_zero, zero_add, orient2D_swap_bc]; ring
    rw [baryWeight_eq, baryWeight_eq, ← orient2D_eq, ← orient2D_eq, huy_orient, hnum,
      mul_div_mul_left _ _ hρ_pos.ne']
  have hbw_T1_y : ∀ p, baryWeight y u x p = baryWeight a' u x p / ρ := by
    intro p
    have h1 : orient2D y u x = ρ * orient2D a' u x := by
      rw [orient2D_eq, orient2D_eq] at huy_orient ⊢; linear_combination huy_orient
    rw [baryWeight_eq, baryWeight_eq, h1, div_div, mul_comm ρ]
  have hbw_T1_x : ∀ p, baryWeight x y u p =
      baryWeight x a' u p - (1 - ρ) / ρ * baryWeight a' u x p := by
    intro p
    have h1 := baryWeight_sum huxy_ne p
    have h2 := baryWeight_sum huxa' p
    rw [hbw_T1_u p, hbw_T1_y p] at h1
    have h3 : baryWeight x y u p = 1 - baryWeight u x a' p - baryWeight a' u x p / ρ := by
      linarith
    have h4 : 1 - baryWeight u x a' p = baryWeight x a' u p + baryWeight a' u x p := by linarith
    rw [h3, h4]; field_simp [hρ_pos.ne']; ring
  let q := AffineMap.lineMap u zstar s
  have hq_u : baryWeight u x a' q =
      1 - s * (baryWeight x a' u zstar + baryWeight a' u x zstar) := by
    dsimp only [q]; rw [baryWeight_lineMap, baryWeight_self huxa']
    linear_combination s * baryWeight_sum huxa' zstar
  have hq_x : baryWeight x a' u q = s * baryWeight x a' u zstar := by
    dsimp only [q]; rw [baryWeight_lineMap, baryWeight_third]; ring
  have hq_a' : baryWeight a' u x q = s * baryWeight a' u x zstar := by
    dsimp only [q]; rw [baryWeight_lineMap, baryWeight_second]; ring
  have hq_T1_u : 0 < baryWeight u x y q := by
    rw [hbw_T1_u, hq_u]; have := baryWeight_sum huxa' zstar; nlinarith [hzstar_bw.1]
  have hq_T1_x : baryWeight x y u q = 0 := by
    rw [hbw_T1_x, hq_x, hq_a']; dsimp only [ρ]
    field_simp [hzstar_den.ne', hzstar_a'_pos.ne']; ring
  have hq_T1_y : 0 < baryWeight y u x q := by
    rw [hbw_T1_y, hq_a']; exact div_pos (mul_pos hs0 hzstar_a'_pos) hρ_pos
  have hq_not_V : ∀ p ∈ V, p ≠ u → p = q → False := by
    intro p hpV hpu hpeq
    have hp_K : p ∈ K := by
      rw [hpeq]; exact (mem_convexHull_triple_iff huxa').mpr
        ⟨by rw [← hbw_T1_u]; exact hq_T1_u.le,
          by rw [hq_x]; exact mul_nonneg hs0.le hzstar_bw.2.1,
          by rw [hq_a']; exact mul_nonneg hs0.le hzstar_bw.2.2⟩
    have hp_rat : baryWeight a' u x p / (baryWeight x a' u p + baryWeight a' u x p) = ρ := by
      rw [hpeq, hq_x, hq_a', ← mul_add, mul_div_mul_left _ _ hs0.ne']
    have hmin := hmin_den p hpV hpu hp_K hp_rat
    rw [hpeq, hq_x, hq_a'] at hmin; nlinarith
  have hcd_mem := mem_allPairs_iff.mp (hcf'.1 hfE)
  have hcV : c ∈ V := hcd_mem.1; have hdV : d ∈ V := hcd_mem.2.1
  have hcu : c ≠ u := fun h ↦ huf (h ▸ Sym2.mem_mk_left c d)
  have hdu : d ≠ u := fun h ↦ huf (h ▸ Sym2.mem_mk_right c d)
  have hsplit : (baryWeight x y u c = 0 ∧ baryWeight x y u d = 0) ∨
      (∃ c' d', s(c', d') = s(c, d) ∧ 0 < baryWeight x y u c') := by
    by_cases hc_pos : 0 < baryWeight x y u c
    · exact Or.inr ⟨c, d, rfl, hc_pos⟩
    · by_cases hd_pos : 0 < baryWeight x y u d
      · exact Or.inr ⟨d, c, Sym2.eq_swap, hd_pos⟩
      · push Not at hc_pos hd_pos
        rw [segment_eq_image_lineMap] at hq_seg
        rcases hq_seg with ⟨τ, ⟨hτ0, hτ1⟩, hτeq⟩
        have hq0 := hq_T1_x; dsimp only [q] at hq0; rw [← hτeq, baryWeight_lineMap] at hq0
        by_cases hτ0' : τ = 0
        · exact False.elim (hq_not_V c hcV hcu
            (by dsimp only [q]; rw [← hτeq, hτ0', AffineMap.lineMap_apply_zero]))
        · by_cases hτ1' : τ = 1
          · exact False.elim (hq_not_V d hdV hdu
              (by dsimp only [q]; rw [← hτeq, hτ1', AffineMap.lineMap_apply_one]))
          · have hτpos : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτ0')
            have hτlt1 : τ < 1 := lt_of_le_of_ne hτ1 hτ1'
            exact Or.inl ⟨by nlinarith, by nlinarith⟩
  rcases hsplit with ⟨hc0, hd0⟩ | ⟨c', d', heq_cd, hc'_pos⟩
  · -- Both `c, d` lie on line `u y` (`baryWeight x y u = 0`).
    have hrec_line : ∀ p, baryWeight x y u p = 0 →
        p = AffineMap.lineMap u y (baryWeight y u x p) := by
      intro p hp0
      have hrec := baryWeight_reconstruct huxy_ne p
      have hsum := baryWeight_sum huxy_ne p
      rw [hp0, zero_smul, add_zero] at hrec; rw [hp0, add_zero] at hsum
      rw [AffineMap.lineMap_apply_module,
        show 1 - baryWeight y u x p = baryWeight u x y p by linarith, hrec]
    have hq_ly_lt : baryWeight y u x q < baryWeight y u x zstar := by
      rw [hbw_T1_y, hbw_T1_y, hq_a']
      exact div_lt_div_of_pos_right (by nlinarith) hρ_pos
    have hq_seg' := hq_seg
    rw [segment_eq_image_lineMap] at hq_seg'
    rcases hq_seg' with ⟨τ, ⟨hτ0, hτ1⟩, hτeq⟩
    have hly_eq : (1 - τ) * baryWeight y u x c + τ * baryWeight y u x d = baryWeight y u x q := by
      dsimp only [q]; rw [← hτeq, baryWeight_lineMap]
    have hex_p : ∃ p ∈ ({c, d} : Set _), baryWeight x y u p = 0 ∧
        baryWeight y u x p ≤ baryWeight y u x q := by
      rcases le_total (baryWeight y u x c) (baryWeight y u x d) with hle | hle
      · exact ⟨c, Or.inl rfl, hc0, by nlinarith⟩
      · exact ⟨d, Or.inr rfl, hd0, by nlinarith⟩
    obtain ⟨p, hp_cd, hp0, hply_le⟩ := hex_p
    have hpV : p ∈ V := by rcases hp_cd with rfl | rfl <;> assumption
    have hpu : p ≠ u := by rcases hp_cd with rfl | rfl <;> assumption
    rcases le_or_gt (baryWeight y u x p) 0 with hp_le0 | hp_pos
    · have hmax_pos : 0 < baryWeight y u x c ∨ 0 < baryWeight y u x d := by
        by_contra hall; push Not at hall; nlinarith
      have hopp : (baryWeight y u x c ≤ 0 ∧ 0 < baryWeight y u x d) ∨
          (baryWeight y u x d ≤ 0 ∧ 0 < baryWeight y u x c) := by
        rcases hp_cd with rfl | rfl
        · exact Or.inl ⟨hp_le0, hmax_pos.resolve_left (not_lt.mpr hp_le0)⟩
        · exact Or.inr ⟨hp_le0, hmax_pos.resolve_right (not_lt.mpr hp_le0)⟩
      apply hu_not_seg
      rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · let α := -baryWeight y u x c / (baryWeight y u x d - baryWeight y u x c)
        refine ⟨1 - α, α, by rw [sub_nonneg]; exact (div_le_one (by linarith)).mpr (by linarith),
          div_nonneg (by linarith) (by linarith), by ring, ?_⟩
        rw [hrec_line c hc0, hrec_line d hd0]
        apply eq_of_coord_eq <;>
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp only [α]
          field_simp [show baryWeight y u x d - baryWeight y u x c ≠ 0 by linarith]; ring
      · let α := baryWeight y u x c / (baryWeight y u x c - baryWeight y u x d)
        refine ⟨1 - α, α, by rw [sub_nonneg]; exact (div_le_one (by linarith)).mpr (by linarith),
          div_nonneg (by linarith) (by linarith), by ring, ?_⟩
        rw [hrec_line c hc0, hrec_line d hd0]
        apply eq_of_coord_eq <;>
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp only [α]
          field_simp [show baryWeight y u x c - baryWeight y u x d ≠ 0 by linarith]; ring
    · have hp_ly_lt : baryWeight y u x p < baryWeight y u x zstar :=
        lt_of_le_of_lt hply_le hq_ly_lt
      have hp_a' : baryWeight a' u x p = ρ * baryWeight y u x p := by
        rw [hbw_T1_y p, mul_div_cancel₀ _ hρ_pos.ne']
      have hp_x : baryWeight x a' u p = (1 - ρ) * baryWeight y u x p := by
        have h1 := hbw_T1_x p; rw [hp0, hp_a'] at h1
        have : (1 - ρ) / ρ * (ρ * baryWeight y u x p) = (1 - ρ) * baryWeight y u x p := by
          field_simp [hρ_pos.ne']
        linarith
      have hp_den : baryWeight x a' u p + baryWeight a' u x p = baryWeight y u x p := by
        rw [hp_x, hp_a']; ring
      have hzly : baryWeight y u x zstar = baryWeight x a' u zstar + baryWeight a' u x zstar := by
        rw [hbw_T1_y]; dsimp only [ρ]; field_simp [hzstar_den.ne', hzstar_a'_pos.ne']
      have hp_K : p ∈ K := (mem_convexHull_triple_iff huxa').mpr
        ⟨by have := baryWeight_sum huxa' p; have := baryWeight_sum huxa' zstar
            linarith [hzstar_bw.1],
          by rw [hp_x]; exact mul_nonneg (by linarith) hp_pos.le,
          by rw [hp_a']; exact mul_nonneg hρ_pos.le hp_pos.le⟩
      have hp_rat : baryWeight a' u x p / (baryWeight x a' u p + baryWeight a' u x p) = ρ := by
        rw [hp_den, hp_a', mul_div_cancel_right₀ _ hp_pos.ne']
      have hmin := hmin_den p hpV hpu hp_K hp_rat
      linarith
  · -- `0 < baryWeight x y u c'`: `c' ∉ Δ(u, x, y)`, so `openSegment q c'` exits across `x y`/`u x`.
    have hfE' : s(c', d') ∈ E := heq_cd.symm ▸ hfE
    have hc'V : c' ∈ V := (mem_allPairs_iff.mp (hcf'.1 hfE')).1
    have hc'd'_ne : c' ≠ d' := (mem_allPairs_iff.mp (hcf'.1 hfE')).2.2
    have huc' : u ∉ s(c', d') := heq_cd.symm ▸ huf
    have hc'u : c' ≠ u := fun h ↦ huc' (h ▸ Sym2.mem_mk_left c' d')
    have hc'_not_T1 : c' ∉ convexHull ℝ ({u, x, y} : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro hc'_T1
      have hbw1 := (mem_convexHull_triple_iff huxy_ne).mp hc'_T1
      have hc'_u : 0 ≤ baryWeight u x a' c' := by rw [← hbw_T1_u]; exact hbw1.1
      have hc'_a' : 0 ≤ baryWeight a' u x c' := by
        have h1 : baryWeight a' u x c' = ρ * baryWeight y u x c' := by
          rw [hbw_T1_y c', mul_div_cancel₀ _ hρ_pos.ne']
        rw [h1]; exact mul_nonneg hρ_pos.le hbw1.2.2
      have hc'_x : 0 < baryWeight x a' u c' := by
        have h1 := hbw_T1_x c'
        have : 0 ≤ (1 - ρ) / ρ * baryWeight a' u x c' :=
          mul_nonneg (div_nonneg (by linarith) hρ_pos.le) hc'_a'
        linarith
      have hc'_K : c' ∈ K := (mem_convexHull_triple_iff huxa').mpr ⟨hc'_u, hc'_x.le, hc'_a'⟩
      have hmin := hmin_rat c' hc'V hc'u hc'_K
      have hc'_den : 0 < baryWeight x a' u c' + baryWeight a' u x c' := by linarith
      have hlt_rat : baryWeight a' u x c' / (baryWeight x a' u c' + baryWeight a' u x c') < ρ := by
        rw [div_lt_iff₀ hc'_den]
        have h1 := hbw_T1_x c'
        have h2 : 0 < ρ * baryWeight x y u c' := mul_pos hρ_pos hc'_pos
        have h3 : ρ * baryWeight x y u c' =
            ρ * baryWeight x a' u c' - (1 - ρ) * baryWeight a' u x c' := by
          rw [h1]; field_simp [hρ_pos.ne']
        linarith
      linarith
    have hneg_uy : baryWeight u x y c' < 0 ∨ baryWeight y u x c' < 0 := by
      by_contra h; push Not at h
      exact hc'_not_T1 ((mem_convexHull_triple_iff huxy_ne).mpr ⟨h.1, hc'_pos.le, h.2⟩)
    let tu : ℝ :=
      if baryWeight u x y c' < 0 then
        baryWeight u x y q / (baryWeight u x y q - baryWeight u x y c')
      else 1
    let ty : ℝ :=
      if baryWeight y u x c' < 0 then
        baryWeight y u x q / (baryWeight y u x q - baryWeight y u x c')
      else 1
    have htu_pos : 0 < tu := by
      dsimp only [tu]; split_ifs with h
      · exact div_pos hq_T1_u (by linarith)
      · norm_num
    have hty_pos : 0 < ty := by
      dsimp only [ty]; split_ifs with h
      · exact div_pos hq_T1_y (by linarith)
      · norm_num
    let t_ex := min tu ty
    have htex0 : 0 < t_ex := lt_min htu_pos hty_pos
    have htex1 : t_ex < 1 := by
      rcases hneg_uy with h | h
      · refine lt_of_le_of_lt (min_le_left _ _) ?_
        dsimp only [tu]; rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h))]
        exact (div_lt_one (by linarith)).mpr (by linarith)
      · refine lt_of_le_of_lt (min_le_right _ _) ?_
        dsimp only [ty]; rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h))]
        exact (div_lt_one (by linarith)).mpr (by linarith)
    let r := AffineMap.lineMap q c' t_ex
    have hr_open_qc' : r ∈ openSegment ℝ q c' := by
      rw [openSegment_eq_image_lineMap]; exact ⟨t_ex, ⟨htex0, htex1⟩, rfl⟩
    have hq_cd : q ∈ segment ℝ c' d' := (segment_eq_of_sym2_eq heq_cd).symm ▸ hq_seg
    have hr_seg_cd : r ∈ segment ℝ c' d' :=
      (convex_segment c' d').segment_subset hq_cd (left_mem_segment _ _ _)
        (openSegment_subset_segment _ _ _ hr_open_qc')
    have hr_open_cd : r ∈ openSegment ℝ c' d' := by
      rcases mem_segment_iff_open_or_end.mp hr_seg_cd with h | h | h
      · exact h
      · exact False.elim (right_notMem_openSegment_of_ne (fun heq ↦ by
          rw [← heq, hq_T1_x] at hc'_pos; exact lt_irrefl 0 hc'_pos) (h ▸ hr_open_qc'))
      · exfalso
        have hq_cd' := hq_cd
        rw [segment_eq_image_lineMap] at hq_cd'
        rcases hq_cd' with ⟨α, ⟨hα0, hα1⟩, hαeq⟩
        have hlin : d' = AffineMap.lineMap c' d' ((1 - t_ex) * α) := by
          conv_lhs => rw [← h]
          dsimp only [r]; rw [← hαeq]
          apply eq_of_coord_eq <;>
          · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul]; ring
        have hcoeff : (1 - t_ex) * α = 1 := lineMap_eq_right_iff hc'd'_ne hlin
        nlinarith only [hα0, hα1, htex0, htex1, hcoeff]
    have hr_x : 0 < baryWeight x y u r := by
      dsimp only [r]; rw [baryWeight_lineMap, hq_T1_x]; nlinarith
    have hr_u_nn : 0 ≤ baryWeight u x y r := by
      dsimp only [r]; rw [baryWeight_lineMap]
      by_cases h : baryWeight u x y c' < 0
      · have htu_eq : tu = baryWeight u x y q / (baryWeight u x y q - baryWeight u x y c') := by
          dsimp only [tu]; exact ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h))
        have hle := (min_le_left tu ty).trans_eq htu_eq
        have hden : 0 < baryWeight u x y q - baryWeight u x y c' := by linarith
        have hmul := (le_div_iff₀ hden).mp hle
        linarith
      · push Not at h; nlinarith
    have hr_y_nn : 0 ≤ baryWeight y u x r := by
      dsimp only [r]; rw [baryWeight_lineMap]
      by_cases h : baryWeight y u x c' < 0
      · have hty_eq : ty = baryWeight y u x q / (baryWeight y u x q - baryWeight y u x c') := by
          dsimp only [ty]; exact ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h))
        have hle := (min_le_right tu ty).trans_eq hty_eq
        have hden : 0 < baryWeight y u x q - baryWeight y u x c' := by linarith
        have hmul := (le_div_iff₀ hden).mp hle
        linarith
      · push Not at h; nlinarith
    have hr_zero : baryWeight u x y r = 0 ∨ baryWeight y u x r = 0 := by
      rcases le_total tu ty with hle | hle
      · have hteq : t_ex = tu := min_eq_left hle
        have hneg : baryWeight u x y c' < 0 := by
          by_contra hge; have hlt : tu < 1 := hteq ▸ htex1; dsimp only [tu] at hlt
          rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (hge h'))] at hlt; linarith
        refine Or.inl ?_; dsimp only [r]; rw [baryWeight_lineMap, hteq]; dsimp only [tu]
        rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hneg))]
        field_simp [show baryWeight u x y q - baryWeight u x y c' ≠ 0 by linarith]; ring
      · have hteq : t_ex = ty := min_eq_right hle
        have hneg : baryWeight y u x c' < 0 := by
          by_contra hge; have hlt : ty < 1 := hteq ▸ htex1; dsimp only [ty] at hlt
          rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (hge h'))] at hlt; linarith
        refine Or.inr ?_; dsimp only [r]; rw [baryWeight_lineMap, hteq]; dsimp only [ty]
        rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hneg))]
        field_simp [show baryWeight y u x q - baryWeight y u x c' ≠ 0 by linarith]; ring
    have hnot_same : s(c', d') ≠ s(a', b') := by
      intro hsame
      have hq_a'b' : q ∈ segment ℝ a' b' := (segment_eq_of_sym2_eq hsame) ▸ hq_cd
      have hq_u0 : baryWeight u x a' q = 0 := by
        rw [baryWeight_eq, div_eq_zero_iff]; refine Or.inl ?_
        have hx' := hx_open'
        rw [openSegment_eq_image_lineMap] at hx'
        rcases hx' with ⟨β, _, hβeq⟩
        rw [segment_eq_image_lineMap] at hq_a'b'
        rcases hq_a'b' with ⟨γ, _, hγeq⟩
        rw [← hβeq, ← hγeq]; simp only [AffineMap.lineMap_apply_module,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hbw_T1_u, hq_u0] at hq_T1_u; exact lt_irrefl 0 hq_T1_u
    have hr_rec := baryWeight_reconstruct huxy_ne r
    have hr_sum := baryWeight_sum huxy_ne r
    rcases hr_zero with hru0 | hry0
    · have hr_seg_xy : r ∈ segment ℝ x y := by
        rw [hru0, zero_smul, zero_add] at hr_rec; rw [hru0, zero_add] at hr_sum
        exact ⟨baryWeight x y u r, baryWeight y u x r, hr_x.le, hr_y_nn, hr_sum, hr_rec⟩
      have hr_ne_a' : r ≠ a' := fun h ↦ by
        have ha'ux_ne : orient2D a' u x ≠ 0 := fun h0 ↦
          huxa' (by rw [orient2D_eq] at h0 ⊢; linear_combination h0)
        have hx_bw := hr_x
        rw [h, hbw_T1_x, baryWeight_second, baryWeight_self ha'ux_ne] at hx_bw
        have : 0 ≤ (1 - ρ) / ρ := div_nonneg (by linarith) hρ_pos.le
        linarith
      have hr_open_a'b' : r ∈ openSegment ℝ a' b' := by
        have hsub : segment ℝ x y ⊆ segment ℝ x a' :=
          (convex_segment x a').segment_subset (left_mem_segment _ _ _)
            (by rw [segment_eq_image_lineMap]; exact ⟨ρ, ⟨hρ_pos.le, hρ_le1⟩, rfl⟩)
        have hr_xa' := hsub hr_seg_xy
        have hsub2 : segment ℝ x a' ⊆ segment ℝ a' b' :=
          (convex_segment a' b').segment_subset
            (openSegment_subset_segment _ _ _ hx_open') (left_mem_segment _ _ _)
        rcases mem_segment_iff_open_or_end.mp (hsub2 hr_xa') with hopen | hra' | hrb'
        · exact hopen
        · exact False.elim (hr_ne_a' hra')
        · exfalso
          rw [hrb', segment_eq_image_lineMap] at hr_xa'
          rcases hr_xa' with ⟨α, ⟨hα0, hα1⟩, hαeq⟩
          have hx' := hx_open'
          rw [openSegment_eq_image_lineMap] at hx'
          rcases hx' with ⟨β, ⟨hβ0, hβ1⟩, hβeq⟩
          have hlin : b' = AffineMap.lineMap a' b' ((1 - α) * β) := by
            conv_lhs => rw [← hαeq]
            rw [← hβeq]; apply eq_of_coord_eq <;>
            · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
                smul_eq_mul]; ring
          have hcoeff : (1 - α) * β = 1 := lineMap_eq_right_iff ha'b'_ne hlin
          nlinarith only [hα0, hβ0, hβ1, hcoeff]
      exact not_mem_openSegment_inter_of_segmentsNoncrossing hc'd'_ne
        (hcf'.2.2 c' d' a' b' hfE' heE' hnot_same) hr_open_cd hr_open_a'b'
    · by_cases hru0' : baryWeight u x y r = 0
      · have hrx : r = x := by
          rw [hru0', hry0, zero_smul, zero_smul, zero_add, add_zero] at hr_rec
          rw [hru0', hry0, zero_add, add_zero] at hr_sum
          rw [← hr_rec, hr_sum, one_smul]
        exact not_mem_openSegment_inter_of_segmentsNoncrossing hc'd'_ne
          (hcf'.2.2 c' d' a' b' hfE' heE' hnot_same) hr_open_cd (hrx.symm ▸ hx_open')
      · have hru_pos : 0 < baryWeight u x y r := lt_of_le_of_ne hr_u_nn (Ne.symm hru0')
        have hr_open_ux : r ∈ openSegment ℝ u x := by
          rw [hry0, zero_smul, add_zero] at hr_rec; rw [hry0, add_zero] at hr_sum
          exact ⟨baryWeight u x y r, baryWeight x y u r, hru_pos, hr_x, hr_sum, hr_rec⟩
        exact Set.disjoint_left.mp (hux_disj_edge c' d' hfE' huc') hr_open_ux hr_seg_cd

/-- **Left-Halfplane Visibility Edge**: In a maximal crossing-free graph `E` on `V = P ∪ {A, B, C}`,
for every directed edge `(u, v)` with `s(u, v) ∈ E` that has at least one vertex of `V` strictly
to its left (`0 < orient2D u v z`), there exists `w ∈ V` with `0 < orient2D u v w` and
`s(u, w) ∈ E`. -/
theorem exists_edge_into_left_halfplane {A B C : EuclideanSpace ℝ (Fin 2)}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} {E : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hmax : IsMaxCF A B C P E) {u v : EuclideanSpace ℝ (Fin 2)}
    (huv : s(u, v) ∈ E) (hex : ∃ z ∈ enclosedVerts A B C P, 0 < orient2D u v z) :
    ∃ w ∈ enclosedVerts A B C P, 0 < orient2D u v w ∧ s(u, w) ∈ E := by
  classical
  let V := enclosedVerts A B C P
  have hmax' := isMaxCF_iff.mp hmax
  have hcf := isCrossingFreeGraph_iff.mp hmax'.1
  have huv_mem := mem_allPairs_iff.mp (hcf.1 huv)
  have huV : u ∈ V := huv_mem.1; have hvV : v ∈ V := huv_mem.2.1; have huv_ne : u ≠ v := huv_mem.2.2
  by_contra hnone; push Not at hnone
  have hno_left : ∀ w, s(u, w) ∈ E → orient2D u v w ≤ 0 := by
    intro w hwu; by_contra hpos; push Not at hpos
    exact hnone w (mem_allPairs_iff.mp (hcf.1 hwu)).2.1 hpos hwu
  let edgeSetOf : Sym2 (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)) :=
    Sym2.lift ⟨fun x y ↦ segment ℝ x y, fun x y ↦ segment_symm ℝ x y⟩
  let M : Set (EuclideanSpace ℝ (Fin 2)) :=
    ((V.erase u : Finset _) : Set _) ∪ ⋃ e ∈ E, ⋃ (_ : u ∉ e), edgeSetOf e
  have hedgeSetOf_eq : ∀ x y, edgeSetOf s(x, y) = segment ℝ x y := fun _ _ ↦ rfl
  have hM_closed : IsClosed M := by
    refine (V.erase u).finite_toSet.isClosed.union ?_
    refine E.finite_toSet.isClosed_biUnion fun e _ ↦ ?_
    by_cases hue : u ∈ e
    · simp [hue]
    · simp only [hue, not_false_eq_true, Set.iUnion_true]
      induction e using Sym2.ind with
      | _ x y => exact isClosed_segment_cf x y
  have hu_notM : u ∉ M := by
    rintro (hu' | hu')
    · exact (Finset.mem_erase.mp (Finset.mem_coe.mp hu')).1 rfl
    · simp only [Set.mem_iUnion] at hu'
      rcases hu' with ⟨e, heE, hue, hu_seg⟩
      induction e using Sym2.ind with
      | _ x y =>
        rw [hedgeSetOf_eq] at hu_seg
        rcases mem_segment_iff_open_or_end.mp hu_seg with hopen | hux | huy
        · exact Set.disjoint_left.mp (hcf.2.1 x y heE) hopen (Finset.mem_coe.mpr huV)
        · exact hue (hux ▸ Sym2.mem_mk_left x y)
        · exact hue (huy ▸ Sym2.mem_mk_right x y)
  have hcontra_of_vis : ∀ z ∈ V, 0 < orient2D u v z → Disjoint (openSegment ℝ u z) M → False := by
    intro z hzV hpos hdisj
    have huz_ne : u ≠ z := fun h ↦ by rw [h, orient2D_self_outer] at hpos; exact lt_irrefl 0 hpos
    have hdisj_V : Disjoint (openSegment ℝ u z) (V : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [Set.disjoint_left]; intro q hq hqV
      have hqu : q ≠ u := fun h ↦ left_notMem_openSegment_of_ne huz_ne (h ▸ hq)
      exact Set.disjoint_left.mp hdisj hq
        (Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hqu, hqV⟩)))
    have hnc_E : ∀ x y, s(x, y) ∈ E → s(u, z) ≠ s(x, y) → SegmentsNoncrossing u z x y := by
      intro x y hxy hne
      rw [segmentsNoncrossing_iff]
      intro q ⟨hq1, hq2⟩
      by_cases hux : u ∈ s(x, y)
      · have hpair : u = x ∨ u = y := Sym2.mem_iff.mp hux
        have hle_q : orient2D u v q ≤ 0 := by
          rcases hpair with rfl | rfl
          · rw [segment_eq_image_lineMap] at hq2; rcases hq2 with ⟨t, ⟨ht0, _⟩, rfl⟩
            rw [orient2D_lineMap_right, orient2D_self_outer, mul_zero, zero_add]
            exact mul_nonpos_of_nonneg_of_nonpos ht0 (hno_left y hxy)
          · rw [segment_symm, segment_eq_image_lineMap] at hq2
            rcases hq2 with ⟨t, ⟨ht0, _⟩, rfl⟩
            rw [orient2D_lineMap_right, orient2D_self_outer, mul_zero, zero_add]
            exact mul_nonpos_of_nonneg_of_nonpos ht0 (hno_left x (by rwa [Sym2.eq_swap]))
        have hqu : q = u := by
          rw [segment_eq_image_lineMap] at hq1; rcases hq1 with ⟨t, ⟨ht0, _⟩, rfl⟩
          rw [orient2D_lineMap_right, orient2D_self_outer, mul_zero, zero_add] at hle_q
          have ht_zero : t = 0 := by nlinarith
          rw [ht_zero, AffineMap.lineMap_apply_zero]
        subst hqu
        exact ⟨Or.inl rfl, by rcases hpair with rfl | rfl <;> simp⟩
      · have hseg_M : segment ℝ x y ⊆ M := fun p hp ↦ Or.inr (Set.mem_iUnion.mpr
          ⟨s(x, y), Set.mem_iUnion.mpr ⟨hxy, Set.mem_iUnion.mpr ⟨hux, hp⟩⟩⟩)
        rcases mem_segment_iff_open_or_end.mp hq1 with hopen | rfl | rfl
        · exact False.elim (Set.disjoint_left.mp hdisj hopen (hseg_M hq2))
        · exact False.elim (hu_notM (hseg_M hq2))
        · refine ⟨Or.inr rfl, ?_⟩
          rcases mem_segment_iff_open_or_end.mp hq2 with hopen2 | rfl | rfl
          · exact False.elim
              (Set.disjoint_left.mp (hcf.2.1 x y hxy) hopen2 (Finset.mem_coe.mpr hzV))
          · exact Or.inl rfl
          · exact Or.inr rfl
    exact hnone z hzV hpos (hmax'.2.2.2.2 u z huV hzV huz_ne hdisj_V hnc_E)
  obtain ⟨z₀, hz₀V, hz₀_pos⟩ := hex
  have huz₀_ne : u ≠ z₀ := fun h ↦ by
    rw [h, orient2D_self_outer] at hz₀_pos; exact lt_irrefl 0 hz₀_pos
  let T_hit : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | AffineMap.lineMap u z₀ t ∈ M}
  have hT_comp : IsCompact T_hit :=
    isCompact_Icc.inter_right
      (hM_closed.preimage (AffineMap.lineMap_continuous (p := u) (q := z₀)))
  have hT_ne : T_hit.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, by
    rw [AffineMap.lineMap_apply_one]
    exact Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huz₀_ne.symm, hz₀V⟩))⟩
  obtain ⟨t_min, ht_mem, ht_min⟩ := hT_comp.exists_isMinOn hT_ne continuousOn_id
  have ht_pos : 0 < t_min := by
    refine lt_of_le_of_ne ht_mem.1.1 fun h0 ↦ hu_notM ?_
    have hmem := ht_mem.2; rw [← h0, AffineMap.lineMap_apply_zero] at hmem; exact hmem
  let x := AffineMap.lineMap u z₀ t_min
  have hx_pos : 0 < orient2D u v x := by
    dsimp only [x]; rw [orient2D_lineMap_right, orient2D_self_outer, mul_zero, zero_add]
    exact mul_pos ht_pos hz₀_pos
  have hux_disj : Disjoint (openSegment ℝ u x) M := by
    rw [Set.disjoint_left]; intro q hq hqM
    rw [openSegment_eq_image_lineMap] at hq; rcases hq with ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have hlin : AffineMap.lineMap u x s = AffineMap.lineMap u z₀ (s * t_min) := by
      apply eq_of_coord_eq <;>
      · simp only [x, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    rw [hlin] at hqM
    have hle : t_min ≤ s * t_min :=
      ht_min ⟨⟨mul_nonneg hs0.le ht_pos.le, by nlinarith [ht_mem.1.2]⟩, hqM⟩
    nlinarith
  rcases ht_mem.2 with hxV | hxE
  · exact hcontra_of_vis x (Finset.mem_of_mem_erase (Finset.mem_coe.mp hxV)) hx_pos hux_disj
  · simp only [Set.mem_iUnion] at hxE
    rcases hxE with ⟨e, heE, hue, hx_seg⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [hedgeSetOf_eq] at hx_seg
      have hab_mem := mem_allPairs_iff.mp (hcf.1 heE)
      have haV : a ∈ V := hab_mem.1; have hbV : b ∈ V := hab_mem.2.1
      have hux_ne : u ≠ x := fun h ↦ hu_notM (h ▸ Or.inr (Set.mem_iUnion.mpr
        ⟨s(a, b), Set.mem_iUnion.mpr ⟨heE, Set.mem_iUnion.mpr ⟨hue, hx_seg⟩⟩⟩))
      rcases mem_segment_iff_open_or_end.mp hx_seg with hx_open | hxa | hxb
      · have hex_end : ∃ a' b', s(a', b') = s(a, b) ∧ a' ∈ V ∧ 0 < orient2D u v a' ∧
            x ∈ openSegment ℝ a' b' := by
          rw [openSegment_eq_image_lineMap] at hx_open
          rcases hx_open with ⟨s, ⟨hs0, hs1⟩, hx_eq⟩
          have hx_pos' := hx_pos; dsimp only [x] at hx_pos'
          rw [← hx_eq, orient2D_lineMap_right] at hx_pos'
          by_cases ha_pos : 0 < orient2D u v a
          · exact ⟨a, b, rfl, haV, ha_pos, by
              rw [openSegment_eq_image_lineMap]; exact ⟨s, ⟨hs0, hs1⟩, hx_eq⟩⟩
          · have hb_pos : 0 < orient2D u v b := by nlinarith
            exact ⟨b, a, Sym2.eq_swap, hbV, hb_pos, by
              rw [openSegment_symm, openSegment_eq_image_lineMap]; exact ⟨s, ⟨hs0, hs1⟩, hx_eq⟩⟩
        obtain ⟨a', b', heq_ab, ha'V, ha'_pos, hx_open'⟩ := hex_end
        have heE' : s(a', b') ∈ E := heq_ab.symm ▸ heE
        have hb'V : b' ∈ V := (mem_allPairs_iff.mp (hcf.1 heE')).2.1
        have ha'b'_ne : a' ≠ b' := (mem_allPairs_iff.mp (hcf.1 heE')).2.2
        have hu_not_a'b' : u ∉ s(a', b') := heq_ab.symm ▸ hue
        have huxa' : orient2D u x a' ≠ 0 :=
          orient2D_ne_zero_of_blocking_edge huV ha'V hb'V hux_ne ha'b'_ne hu_not_a'b' hx_pos ha'_pos
            hx_open' (hux_disj.mono_right Set.subset_union_left) (hcf.2.1 a' b' heE')
        let K := convexHull ℝ ({u, x, a'} : Set (EuclideanSpace ℝ (Fin 2)))
        let Cand : Finset (EuclideanSpace ℝ (Fin 2)) := (V.erase u).filter (fun z ↦ z ∈ K)
        have hCand_ne : Cand.Nonempty := ⟨a', Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h ↦ hu_not_a'b' (h ▸ Sym2.mem_mk_left a' b'), ha'V⟩,
            subset_convexHull ℝ _ (by simp)⟩⟩
        let ratio : EuclideanSpace ℝ (Fin 2) → ℝ :=
          fun z ↦ baryWeight a' u x z / (baryWeight x a' u z + baryWeight a' u x z)
        obtain ⟨z_r, hz_r_mem, hz_r_min⟩ := Cand.exists_min_image ratio hCand_ne
        let Ties : Finset (EuclideanSpace ℝ (Fin 2)) := Cand.filter (fun z ↦ ratio z = ratio z_r)
        have hTies_ne : Ties.Nonempty := ⟨z_r, Finset.mem_filter.mpr ⟨hz_r_mem, rfl⟩⟩
        obtain ⟨zstar, hzstar_t, hzstar_min⟩ :=
          Ties.exists_min_image (fun z ↦ baryWeight x a' u z + baryWeight a' u x z) hTies_ne
        have hzstar_c : zstar ∈ Cand := (Finset.mem_filter.mp hzstar_t).1
        have hzstar_rat : ratio zstar = ratio z_r := (Finset.mem_filter.mp hzstar_t).2
        have hzstar_V : zstar ∈ V := Finset.mem_of_mem_erase (Finset.mem_filter.mp hzstar_c).1
        have hzstar_ne_u : zstar ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hzstar_c).1).1
        have hzstar_bw := (mem_convexHull_triple_iff huxa').mp (Finset.mem_filter.mp hzstar_c).2
        have hzstar_den : 0 < baryWeight x a' u zstar + baryWeight a' u x zstar := by
          have hsum := baryWeight_sum huxa' zstar
          by_contra hle; push Not at hle
          have hx0 : baryWeight x a' u zstar = 0 := by linarith [hzstar_bw.2.1, hzstar_bw.2.2]
          have ha0 : baryWeight a' u x zstar = 0 := by linarith [hzstar_bw.2.1, hzstar_bw.2.2]
          have hu1 : baryWeight u x a' zstar = 1 := by linarith
          have hrec := baryWeight_reconstruct huxa' zstar
          rw [hu1, hx0, ha0, one_smul, zero_smul, zero_smul, add_zero, add_zero] at hrec
          exact hzstar_ne_u hrec.symm
        have hzstar_pos : 0 < orient2D u v zstar := by
          have hrec := baryWeight_reconstruct huxa' zstar
          have hor : orient2D u v zstar = baryWeight x a' u zstar * orient2D u v x +
              baryWeight a' u x zstar * orient2D u v a' := by
            conv_lhs => rw [← hrec]
            exact orient2D_affine_comb (baryWeight_sum huxa' zstar)
          rw [hor]
          rcases eq_or_lt_of_le hzstar_bw.2.1 with h0 | hpos
          · have : 0 < baryWeight a' u x zstar := by linarith
            nlinarith
          · nlinarith
        have hzstar_a'_pos : 0 < baryWeight a' u x zstar := by
          refine lt_of_le_of_ne hzstar_bw.2.2 fun h0 ↦ ?_
          have hrec := baryWeight_reconstruct huxa' zstar
          have hsum := baryWeight_sum huxa' zstar
          rw [← h0, zero_smul, add_zero] at hrec; rw [← h0, add_zero] at hsum
          have hseg : zstar ∈ segment ℝ u x :=
            ⟨baryWeight u x a' zstar, baryWeight x a' u zstar, hzstar_bw.1, hzstar_bw.2.1,
              hsum, hrec⟩
          rcases mem_segment_iff_open_or_end.mp hseg with hopen | rfl | rfl
          · exact Set.disjoint_left.mp hux_disj hopen
              (Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzstar_ne_u, hzstar_V⟩)))
          · exact hzstar_ne_u rfl
          · exact Set.disjoint_left.mp (hcf.2.1 a' b' heE') hx_open' (Finset.mem_coe.mpr hzstar_V)
        refine hcontra_of_vis zstar hzstar_V hzstar_pos ?_
        rw [Set.disjoint_left]; intro q hq hqM
        rw [openSegment_eq_image_lineMap] at hq
        rcases hq with ⟨s, ⟨hs0, hs1⟩, rfl⟩
        rcases hqM with hqV | hqE
        · have hq_u : baryWeight u x a' (AffineMap.lineMap u zstar s) =
              1 - s * (baryWeight x a' u zstar + baryWeight a' u x zstar) := by
            rw [baryWeight_lineMap, baryWeight_self huxa']
            linear_combination s * baryWeight_sum huxa' zstar
          have hq_x : baryWeight x a' u (AffineMap.lineMap u zstar s) =
              s * baryWeight x a' u zstar := by
            rw [baryWeight_lineMap, baryWeight_third]; ring
          have hq_a' : baryWeight a' u x (AffineMap.lineMap u zstar s) =
              s * baryWeight a' u x zstar := by
            rw [baryWeight_lineMap, baryWeight_second]; ring
          have hq_K : AffineMap.lineMap u zstar s ∈ K := (mem_convexHull_triple_iff huxa').mpr
            ⟨by rw [hq_u]; have := baryWeight_sum huxa' zstar; nlinarith [hzstar_bw.1],
              by rw [hq_x]; exact mul_nonneg hs0.le hzstar_bw.2.1,
              by rw [hq_a']; exact mul_nonneg hs0.le hzstar_bw.2.2⟩
          have hq_cand : AffineMap.lineMap u zstar s ∈ Cand :=
            Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hqV, hq_K⟩
          have hq_rat : ratio (AffineMap.lineMap u zstar s) = ratio z_r := by
            rw [← hzstar_rat]; dsimp only [ratio]
            rw [hq_x, hq_a', ← mul_add, mul_div_mul_left _ _ hs0.ne']
          have hmin := hzstar_min _ (Finset.mem_filter.mpr ⟨hq_cand, hq_rat⟩)
          rw [hq_x, hq_a'] at hmin; nlinarith
        · simp only [Set.mem_iUnion] at hqE
          rcases hqE with ⟨f, hfE, huf, hq_seg⟩
          induction f using Sym2.ind with
          | _ c d =>
            rw [hedgeSetOf_eq] at hq_seg
            have hux_disj_edge : ∀ p q, s(p, q) ∈ E → u ∉ s(p, q) →
                Disjoint (openSegment ℝ u x) (segment ℝ p q) := fun p q hpq hupq ↦
              hux_disj.mono_right (fun w hw ↦ Or.inr (Set.mem_iUnion.mpr
                ⟨s(p, q), Set.mem_iUnion.mpr ⟨hpq, Set.mem_iUnion.mpr ⟨hupq, hw⟩⟩⟩))
            have hu_not_seg : u ∉ segment ℝ c d := fun hu_seg ↦
              hu_notM (Or.inr (Set.mem_iUnion.mpr
                ⟨s(c, d), Set.mem_iUnion.mpr ⟨hfE, Set.mem_iUnion.mpr ⟨huf, hu_seg⟩⟩⟩))
            exact not_mem_edge_of_min_wedge hmax'.1 heE' ha'b'_ne hx_open' huxa' hux_disj_edge
              hzstar_bw hzstar_a'_pos hzstar_den
              (fun z hzV hzu hzK ↦ by
                change ratio zstar ≤ ratio z; rw [hzstar_rat]
                exact hz_r_min z (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzu, hzV⟩, hzK⟩))
              (fun z hzV hzu hzK hrat ↦ hzstar_min z (Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzu, hzV⟩, hzK⟩,
                  hrat.trans hzstar_rat⟩))
              hfE huf hu_not_seg hs0 hs1 hq_seg
      · exact hcontra_of_vis a haV (by rw [← hxa]; exact hx_pos) (by rw [← hxa]; exact hux_disj)
      · exact hcontra_of_vis b hbV (by rw [← hxb]; exact hx_pos) (by rw [← hxb]; exact hux_disj)

end Papers.arxiv_2303_00147
