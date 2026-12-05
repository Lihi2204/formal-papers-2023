module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiu-Yuen Cheng, Zhongzi Wang,
   "Distributions of points on non-extensible closed curves in $\R^3$ realizing maximum
   energies", arXiv:2306.10488, https://arxiv.org/abs/2306.10488, DOI:
   https://doi.org/10.1007/s10711-023-00808-9. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.10488/README.md.
-/

public import Papers.arxiv_2306_10488.CycleLifting
public import Papers.arxiv_2306_10488.PlanarHinge

/-!
# Unpermuted Nondegenerate Planar Lifting of Energy Maximizers

Formalization of the inverse-permutation step completing Proposition `\label{convex2}` (iv) and
Theorem `\label{convex1}` for general non-collinear planar maximizers (`2 ≤ n`,
`StrictMonoOn f (Set.Ioi 0)`) from Shiu-Yuen Cheng and Zhongzi Wang, *Distributions of points on
non-extensible closed curves in $\mathbb{R}^3$ realizing maximum energies* (`arXiv:2306.10488`). All
results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.10488».nondegenerate_lift_of_isMax`: any planar unit-bounded maximizer `q`
  (`2 ≤ n`, `StrictMonoOn f (Set.Ioi 0)`) whose convex hull has nonempty interior satisfies
  `IsPlanarConvexPolygon q ∧ IsUnitEdges q` in its original cyclic vertex order.

## Source correspondence

* Section 3 (`Cheng-Wang_4.tex`, lines 383–403, 520–547): unpermuted Proposition `\label{convex2}`
  (iv) and Theorem `\label{convex1}` in the nondegenerate planar case via Claim (a)
  (`hyperplane_indices_cyclic_arc`) edge-arc decomposition.

-/

public section

open Filter Module Set
open scoped BigOperators Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2306_10488

section NondegenerateLifting

private lemma finRotate_ne_self {m : ℕ} (hm : 2 ≤ m) (e : Fin m) : finRotate m e ≠ e := by
  intro h
  rcases eq_or_lt_of_le (show e.val + 1 ≤ m from e.isLt) with hl | hlt
  · have hrot : finRotate m e = ⟨0, by omega⟩ :=
      Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; simp [hl])
    rw [hrot] at h
    have hv := congrArg Fin.val h
    simp only at hv
    omega
  · have hv := congrArg Fin.val h
    rw [Fin.coe_finRotate_of_add_one_lt hlt] at hv
    omega

private lemma finRotate_two_ne_self {m : ℕ} (hm : 3 ≤ m) (e : Fin m) :
    finRotate m (finRotate m e) ≠ e := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.coe_finRotate_eq_ite, Fin.coe_finRotate_eq_ite] at hv
  split_ifs at hv <;> omega

private lemma eq_of_add_mod_eq {n a s₁ s₂ : ℕ} (ha : a < n) (hs1 : s₁ < n) (hs2 : s₂ < n)
    (h : (a + s₁) % n = (a + s₂) % n) : s₁ = s₂ := by
  rcases lt_or_ge (a + s₁) n with h1 | h1 <;> rcases lt_or_ge (a + s₂) n with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod h2,
      Nat.mod_eq_of_lt (by omega)] at h
    omega

private lemma mem_edgePath_of_mem_hull_of_areaForm_zero {m : ℕ}
    {V : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hV : V.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    (e : Fin m) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ V.hull ℝ)
    (hline : EuclideanGeometry.stdPlaneOrientation.areaForm (V.edgeVec e) (x - V e) = 0) :
    ∃ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ V.edgePath ℝ e a = x := by
  let u : EuclideanSpace ℝ (Fin 2) := V.edgeVec e
  have hu_ne : u ≠ 0 := by
    dsimp only [u]; rw [Polygon.edgeVec_def, vsub_eq_sub]
    exact sub_ne_zero.mpr (hV.isWeaklyPosConvex.hasNondegenerateEdges e).symm
  let w : EuclideanSpace ℝ (Fin 2) := rot90 u
  have hw_orth : ⟪u, w⟫ = 0 := by
    dsimp only [w]; rw [inner_rot90, EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self]
  have hmem_span : x - V e ∈ ℝ ∙ u := by
    by_contra hnot
    have horth : ⟪x - V e, w⟫ = 0 := by dsimp only [w]; rw [inner_rot90, hline]
    have hperp : (ℝ ∙ w)ᗮ = ℝ ∙ u := by
      refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
      · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal_singleton_iff_inner_left,
          hw_orth]
      · have hw_ne : w ≠ 0 := fun h ↦
          hu_ne (norm_eq_zero.mp (by rw [← rot90_norm u]; exact norm_eq_zero.mpr h))
        have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w)
        rw [finrank_span_singleton hw_ne, finrank_euclideanSpace_fin] at h1
        rw [finrank_span_singleton hu_ne]; omega
    exact hnot (hperp ▸ (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr horth))
  obtain ⟨a, ha_eq⟩ := Submodule.mem_span_singleton.mp hmem_span
  have hx_eq : x = V e + a • u := eq_add_of_sub_eq' ha_eq.symm
  have hhp_all := Set.mem_iInter.mp
    (Polygon.hull_subset_iInter_closedEdgeHalfPlane hV.isWeaklyPosConvex hx)
  have h0_le : 0 ≤ a := by
    let ep := (finRotate m).symm e
    have hep := hhp_all ep
    rw [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub, hx_eq] at hep
    have hrot : finRotate m ep = e := (finRotate m).apply_symm_apply e
    have hevec : V e - V ep = V.edgeVec ep := by rw [Polygon.edgeVec_def, vsub_eq_sub, hrot]
    have hsplit : V e + a • u - V ep = V.edgeVec ep + a • u := by rw [← hevec]; abel
    rw [hsplit, map_add, map_smul, EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self,
      zero_add, smul_eq_mul] at hep
    have hpos : 0 < EuclideanGeometry.stdPlaneOrientation.areaForm (V.edgeVec ep) u := by
      simpa [u, hrot] using hV.areaForm_edgeVec_pos ep
    nlinarith
  have ha_le1 : a ≤ 1 := by
    let en := finRotate m e
    have hen := hhp_all en
    rw [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub, hx_eq] at hen
    have he_eq : V e + a • u = V en + (a - 1) • u := by
      dsimp only [u, en]; rw [Polygon.edgeVec_def, vsub_eq_sub]; module
    rw [he_eq, add_sub_cancel_left, map_smul, smul_eq_mul] at hen
    have hpos : 0 < EuclideanGeometry.stdPlaneOrientation.areaForm u (V.edgeVec en) :=
      hV.areaForm_edgeVec_pos e
    have hneg : EuclideanGeometry.stdPlaneOrientation.areaForm (V.edgeVec en) u < 0 := by
      rw [EuclideanGeometry.stdPlaneOrientation.areaForm_swap]; linarith
    nlinarith
  refine ⟨a, ⟨h0_le, ha_le1⟩, ?_⟩
  dsimp only [Polygon.edgePath]
  rw [AffineMap.lineMap_apply_module, hx_eq]
  dsimp only [u]
  rw [Polygon.edgeVec_def, vsub_eq_sub]
  module

private lemma not_isCollinearConvex_of_strictlyPosConvex_range {n m : ℕ}
    {V : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hV : V.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    {Γ : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hV_mem : ∀ e : Fin m, V e ∈ Set.range Γ) :
    ¬ IsCollinearConvex Γ := by
  intro hcol
  rw [isCollinearConvex_iff] at hcol
  obtain ⟨c, u, _, _, _, _, hline, _, _⟩ := hcol
  have hm3 : 3 ≤ m := hV.three_le
  have hcol_pt : ∀ e : Fin m, ∃ t : ℝ, V e = c + t • u := fun e ↦ by
    obtain ⟨j, hj⟩ := hV_mem e
    obtain ⟨t, ht⟩ := hline j
    exact ⟨t, hj ▸ ht⟩
  obtain ⟨t0, ht0⟩ := hcol_pt ⟨0, by omega⟩
  obtain ⟨t1, ht1⟩ := hcol_pt (finRotate m ⟨0, by omega⟩)
  obtain ⟨t2, ht2⟩ := hcol_pt (finRotate m (finRotate m ⟨0, by omega⟩))
  have hpos := hV.areaForm_edgeVec_pos ⟨0, by omega⟩
  rw [Polygon.edgeVec_def, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub, ht0, ht1, ht2,
    show c + t1 • u - (c + t0 • u) = (t1 - t0) • u by module,
    show c + t2 • u - (c + t1 • u) = (t2 - t1) • u by module,
    map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self, mul_zero, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma sum_dist_extremePolygon_eq_card {n m : ℕ} [NeZero m] (hn : 2 ≤ n)
    {V : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hV : V.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    {Γ : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hV_mem : ∀ e : Fin m, V e ∈ Set.range Γ)
    {τ : Fin n → ℝ} (hτ_mem : ∀ i : Fin n, τ i ∈ Set.Ico (0 : ℝ) m)
    (hτ_param : ∀ i : Fin n, V.boundaryParam (τ i) = Γ i)
    (hτ_mono : ∀ p r : Fin n, p ≤ r → τ p ≤ τ r)
    (hΓ_unit : IsUnitEdges Γ) :
    ∑ e : Fin m, dist (V e) (V (finRotate m e)) = (n : ℝ) := by
  have hm3 : 3 ≤ m := hV.three_le
  have hτ_strict : ∀ p r : Fin n, p < r → τ p < τ r := fun p r hpr ↦ by
    refine lt_of_le_of_ne (hτ_mono p r hpr.le) fun heq ↦ ?_
    have hp1 : p.val + 1 < n := by have := r.isLt; exact lt_of_le_of_lt (Fin.lt_def.mp hpr) r.isLt
    have hrot_p : finRotate n p = ⟨p.val + 1, hp1⟩ :=
      Fin.ext (Fin.coe_finRotate_of_add_one_lt hp1)
    have hle1 : τ p ≤ τ (finRotate n p) :=
      hτ_mono p (finRotate n p) (by rw [hrot_p]; exact Nat.le_succ _)
    have hle2 : τ (finRotate n p) ≤ τ r :=
      hτ_mono (finRotate n p) r (by rw [hrot_p]; exact Fin.mk_le_mk.mpr (Fin.lt_def.mp hpr))
    have hpeq : τ (finRotate n p) = τ p := by linarith
    have hΓeq : Γ p = Γ (finRotate n p) := by
      rw [← hτ_param p, ← hτ_param (finRotate n p), hpeq]
    have hed := isUnitEdges_iff.mp hΓ_unit p
    rw [Polygon.edgeLength_def, hΓeq, dist_self] at hed
    norm_num at hed
  have hτ_inj : Function.Injective τ := fun p r heq ↦ by
    rcases lt_trichotomy p r with hlt | rfl | hgt
    · exact absurd heq (hτ_strict p r hlt).ne
    · rfl
    · exact absurd heq.symm (hτ_strict r p hgt).ne
  have hex_corner : ∀ e : Fin m, ∃ j : Fin n, τ j = (e : ℝ) := fun e ↦ by
    obtain ⟨j, hj⟩ := hV_mem e
    have he_mem : (e : ℝ) ∈ Set.Ico (0 : ℝ) m := ⟨Nat.cast_nonneg _, by exact_mod_cast e.isLt⟩
    exact ⟨j, hV.isSimple.injOn_boundaryParam (hτ_mem j) he_mem
      ((hτ_param j).trans (hj.trans (Polygon.boundaryParam_natCast V e).symm))⟩
  have hτ0 : τ ⟨0, by omega⟩ = 0 := by
    obtain ⟨j, hj⟩ := hex_corner ⟨0, by omega⟩
    have h0 := hτ_mono ⟨0, by omega⟩ j (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hnn := (hτ_mem ⟨0, by omega⟩).1
    simp only [Nat.cast_zero] at hj
    linarith
  let cIdx : ℕ → ℕ := fun e ↦ if he : e < m then (hex_corner ⟨e, he⟩).choose.val else n
  let τExt : ℕ → ℝ := fun k ↦ if hk : k < n then τ ⟨k, hk⟩ else (m : ℝ)
  have hcIdx_le_n : ∀ e : ℕ, cIdx e ≤ n := fun e ↦ by
    dsimp only [cIdx]; split_ifs with he
    · exact (hex_corner ⟨e, he⟩).choose.isLt.le
    · exact le_rfl
  have hcIdx_0 : cIdx 0 = 0 := by
    have h0_lt : 0 < m := by omega
    simp only [cIdx, h0_lt, ↓reduceDIte]
    have heq : τ (hex_corner ⟨0, h0_lt⟩).choose = τ ⟨0, by omega⟩ := by
      rw [(hex_corner ⟨0, h0_lt⟩).choose_spec, hτ0]; simp
    exact congrArg Fin.val (hτ_inj heq)
  have hcIdx_m : cIdx m = n := by simp [cIdx]
  have hτExt_cIdx : ∀ e : ℕ, e ≤ m → τExt (cIdx e) = (e : ℝ) := fun e he ↦ by
    rcases eq_or_lt_of_le he with rfl | hlt
    · simp [τExt, hcIdx_m]
    · simp only [cIdx, hlt, ↓reduceDIte, τExt, Fin.isLt, Fin.eta]
      exact (hex_corner ⟨e, hlt⟩).choose_spec
  have hτExt_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ n → τExt a ≤ τExt b := fun {a b} hab hbn ↦ by
    dsimp only [τExt]
    split_ifs with ha hb hb
    · exact hτ_mono _ _ (Fin.mk_le_mk.mpr hab)
    · exact (hτ_mem _).2.le
    · omega
    · exact le_rfl
  have hcIdx_mono : ∀ {e₁ e₂ : ℕ}, e₁ ≤ e₂ → e₂ ≤ m → cIdx e₁ ≤ cIdx e₂ := fun {e₁ e₂} h12 h2m ↦ by
    by_contra hnot; push Not at hnot
    have hle1 : τExt (cIdx e₂) ≤ τExt (cIdx e₁) := hτExt_mono hnot.le (hcIdx_le_n e₁)
    rw [hτExt_cIdx e₁ (h12.trans h2m), hτExt_cIdx e₂ h2m] at hle1
    have : (e₁ : ℝ) ≤ e₂ := by exact_mod_cast h12
    have heq : (e₁ : ℝ) = e₂ := le_antisymm this hle1
    have heq_nat : e₁ = e₂ := by exact_mod_cast heq
    rw [heq_nat] at hnot
    exact lt_irrefl _ hnot
  have hparam_ext : ∀ k ≤ n, V.boundaryParam (τExt k) =
      if hk : k < n then Γ ⟨k, hk⟩ else Γ ⟨0, by omega⟩ := fun k hk ↦ by
    dsimp only [τExt]
    split_ifs with hlt
    · exact hτ_param ⟨k, hlt⟩
    · have hkn : k = n := by omega
      have hm_eq : V.boundaryParam (m : ℝ) = V.boundaryParam 0 := by
        simpa using V.periodic_boundaryParam 0
      rw [hm_eq, ← hτ0, hτ_param ⟨0, by omega⟩]
  have hedge_sum : ∀ (e : Fin m),
      dist (V e) (V (finRotate m e)) = ((cIdx (e.val + 1) - cIdx e.val : ℕ) : ℝ) := fun e ↦ by
    let a := cIdx e.val
    let b := cIdx (e.val + 1)
    have hab : a ≤ b := hcIdx_mono (Nat.le_succ _) e.isLt
    have hbn : b ≤ n := hcIdx_le_n (e.val + 1)
    have hstep : ∀ k ∈ Finset.Ico a b,
        (τExt (k + 1) - τExt k) * dist (V e) (V (finRotate m e)) = 1 := fun k hk ↦ by
      have hkm := Finset.mem_Ico.mp hk
      have hk_lt : k < n := hkm.2.trans_le hbn
      have hle_k : (e.val : ℝ) ≤ τExt k := by
        rw [← hτExt_cIdx e.val e.isLt.le]; exact hτExt_mono hkm.1 (hk_lt.le)
      have hle_k1 : τExt (k + 1) ≤ (e.val : ℝ) + 1 := by
        have h1 := hτExt_mono hkm.2 hbn
        rw [hτExt_cIdx (e.val + 1) e.isLt] at h1
        simpa [Nat.cast_add, Nat.cast_one] using h1
      have hkk1 : τExt k ≤ τExt (k + 1) := hτExt_mono (Nat.le_succ k) (by omega)
      have hp1 : V.boundaryParam (τExt k) = V.edgePath ℝ e (τExt k - e.val) := by
        have hs : τExt k - (e.val : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        conv_lhs => rw [show τExt k = (e.val : ℕ) + (τExt k - e.val) by ring]
        exact Polygon.boundaryParam_natCast_add V e hs
      have hp2 : V.boundaryParam (τExt (k + 1)) = V.edgePath ℝ e (τExt (k + 1) - e.val) := by
        have hs : τExt (k + 1) - (e.val : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by linarith, by linarith⟩
        conv_lhs => rw [show τExt (k + 1) = (e.val : ℕ) + (τExt (k + 1) - e.val) by ring]
        exact Polygon.boundaryParam_natCast_add V e hs
      have hdist_edge : dist (V.boundaryParam (τExt k)) (V.boundaryParam (τExt (k + 1))) =
          (τExt (k + 1) - τExt k) * dist (V e) (V (finRotate m e)) := by
        rw [hp1, hp2]
        dsimp only [Polygon.edgePath]
        rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, dist_eq_norm,
          dist_eq_norm,
          show ((1 - (τExt k - e.val)) • V e + (τExt k - e.val) • V (finRotate m e)) -
              ((1 - (τExt (k + 1) - e.val)) • V e + (τExt (k + 1) - e.val) • V (finRotate m e)) =
            (-(τExt (k + 1) - τExt k)) • (V (finRotate m e) - V e) by module,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sub_nonneg.mpr hkk1), norm_sub_rev]
      have hrot_k : finRotate n ⟨k, hk_lt⟩ =
          if h1 : k + 1 < n then ⟨k + 1, h1⟩ else ⟨0, by omega⟩ := by
        ext; split_ifs with h1
        · exact Fin.coe_finRotate_of_add_one_lt h1
        · rw [Fin.coe_finRotate_eq_ite]; simp [show k + 1 = n by omega]
      have hkp : V.boundaryParam (τExt k) = Γ ⟨k, hk_lt⟩ := by
        simpa [hk_lt] using hparam_ext k hk_lt.le
      have hk1p : V.boundaryParam (τExt (k + 1)) =
          Γ (if h1 : k + 1 < n then ⟨k + 1, h1⟩ else ⟨0, by omega⟩) := by
        rw [hparam_ext (k + 1) (by omega)]
        split_ifs <;> rfl
      have hed := isUnitEdges_iff.mp hΓ_unit ⟨k, hk_lt⟩
      rw [Polygon.edgeLength_def, hrot_k, ← hkp, ← hk1p, hdist_edge] at hed
      exact hed
    have hsum1 : ∑ k ∈ Finset.Ico a b, (τExt (k + 1) - τExt k) * dist (V e) (V (finRotate m e)) =
        ((b - a : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl hstep, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have htel : ∀ d : ℕ, ∑ k ∈ Finset.Ico a (a + d), (τExt (k + 1) - τExt k) =
        τExt (a + d) - τExt a := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [show a + (d + 1) = (a + d) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega : a ≤ a + d), ih]
        ring
    have hsum2 : ∑ k ∈ Finset.Ico a b, (τExt (k + 1) - τExt k) = 1 := by
      rw [show b = a + (b - a) by omega, htel (b - a), show a + (b - a) = b by omega,
        hτExt_cIdx (e.val + 1) e.isLt, hτExt_cIdx e.val e.isLt.le]
      push_cast; ring
    rw [← Finset.sum_mul, hsum2, one_mul] at hsum1
    exact hsum1
  have htel_nat : ∀ k : ℕ, k ≤ m →
      ∑ e ∈ Finset.range k, (cIdx (e + 1) - cIdx e) = cIdx k := fun k hk ↦ by
    induction k with
    | zero => simp [hcIdx_0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hle_c := hcIdx_mono (Nat.le_succ k) hk
      change cIdx k ≤ cIdx (k + 1) at hle_c
      omega
  calc
    ∑ e : Fin m, dist (V e) (V (finRotate m e))
        = ∑ e : Fin m, ((cIdx (e.val + 1) - cIdx e.val : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun e _ ↦ hedge_sum e
    _ = ∑ e ∈ Finset.range m, ((cIdx (e + 1) - cIdx e : ℕ) : ℝ) := by
          rw [Fin.sum_univ_eq_sum_range (fun e ↦ ((cIdx (e + 1) - cIdx e : ℕ) : ℝ))]
    _ = ((∑ e ∈ Finset.range m, (cIdx (e + 1) - cIdx e) : ℕ) : ℝ) := by push_cast; rfl
    _ = (n : ℝ) := by rw [htel_nat m le_rfl, hcIdx_m]

/-- Unpermuted nondegenerate planar lifting: any planar unit-bounded maximizer `q` (`2 ≤ n`,
`StrictMonoOn f (Set.Ioi 0)`) whose convex hull has nonempty interior satisfies
`IsPlanarConvexPolygon q ∧ IsUnitEdges q` in its original cyclic vertex order. -/
theorem nondegenerate_lift_of_isMax {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Ioi 0))
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hq : IsUnitBoundedEdges q)
    (hmax : ∀ r : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f q)
    (hInt : (interior (q.hull ℝ)).Nonempty) :
    IsPlanarConvexPolygon q ∧ IsUnitEdges q := by
  obtain ⟨σ, m, _, V, τ, hV, hV_hull, hV_mem, hτ_mem, hτ_param, hτ_mono, hΓ_edge⟩ :=
    nondegenerate_boundary_order_unitBounded hn hf hq hmax hInt
  let Γ : Polygon (EuclideanSpace ℝ (Fin 2)) n := ⟨q ∘ σ⟩
  have hV_hull_Γ : V.hull ℝ = Γ.hull ℝ := by
    rw [hV_hull, Polygon.hull_def, Polygon.hull_def, Polygon.vertexSet_def, Polygon.vertexSet_def]
    congr 1
    exact (σ.surjective.range_comp q).symm
  have hΓ_max : ∀ r : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f Γ := fun r hr ↦ by
    have he : pairEnergyWithBot f Γ = pairEnergyWithBot f q := pairEnergyWithBot_comp_equiv f q σ
    exact he ▸ hmax r hr
  have ⟨hΓ_unit, hΓ_conv⟩ := nondegenerate_isUnitEdges_of_isMax (Γ := Γ) hn hf hV hV_hull_Γ
    hV_mem hτ_mem hτ_param hτ_mono hΓ_edge hΓ_max
  have hΓ_inj : Function.Injective Γ := by
    rcases isPlanarConvexPolygon_iff.mp hΓ_conv with ⟨_, hinj, _⟩ | hcol
    · exact hinj
    · exact absurd hcol (not_isCollinearConvex_of_strictlyPosConvex_range hV hV_mem)
  have hq_inj : Function.Injective q := fun i j hij ↦ by
    have hσ : Γ (σ.symm i) = Γ (σ.symm j) := by simp [Γ, hij]
    exact σ.symm.injective (hΓ_inj hσ)
  have hm3 : 3 ≤ m := hV.three_le
  have hsum_V : ∑ e : Fin m, dist (V e) (V (finRotate m e)) = (n : ℝ) :=
    sum_dist_extremePolygon_eq_card hn hV hV_mem hτ_mem hτ_param hτ_mono hΓ_unit
  have hV_rng_q : ∀ e : Fin m, ∃ c : Fin n, q c = V e := fun e ↦ by
    obtain ⟨j, hj⟩ := hV_mem e; exact ⟨σ j, hj⟩
  let corner : Fin m → Fin n := fun e ↦ (hV_rng_q e).choose
  have hcorner_eq : ∀ e : Fin m, q (corner e) = V e := fun e ↦ (hV_rng_q e).choose_spec
  have hcorner_inj : Function.Injective corner := fun e₁ e₂ h ↦
    hV.injective (by rw [← hcorner_eq e₁, ← hcorner_eq e₂, h])
  let wVec : Fin m → EuclideanSpace ℝ (Fin 2) := fun e ↦
    (-(‖V.edgeVec e‖⁻¹)) • rot90 (V.edgeVec e)
  have hwVec_norm : ∀ e : Fin m, ‖wVec e‖ = 1 := fun e ↦ by
    have hne : V.edgeVec e ≠ 0 := by
      rw [Polygon.edgeVec_def, vsub_eq_sub]
      exact sub_ne_zero.mpr (hV.isWeaklyPosConvex.hasNondegenerateEdges e).symm
    dsimp only [wVec]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne)),
      rot90_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hinner_eq : ∀ (e : Fin m) (x : EuclideanSpace ℝ (Fin 2)),
      ⟪x - V e, wVec e⟫ =
        -(‖V.edgeVec e‖⁻¹ * EuclideanGeometry.stdPlaneOrientation.areaForm (V.edgeVec e)
          (x - V e)) :=
    fun e x ↦ by dsimp only [wVec]; rw [inner_smul_right, inner_rot90]; ring
  have hle_all : ∀ (e : Fin m) (i : Fin n), ⟪q i - V e, wVec e⟫ ≤ 0 := fun e i ↦ by
    rw [hinner_eq]
    have hmem : q i ∈ V.hull ℝ := by
      rw [hV_hull, Polygon.hull_def, Polygon.vertexSet_def]; exact subset_convexHull ℝ _ ⟨i, rfl⟩
    have hhp := Set.mem_iInter.mp
      (Polygon.hull_subset_iInter_closedEdgeHalfPlane hV.isWeaklyPosConvex hmem) e
    rw [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub] at hhp
    linarith [mul_nonneg (inv_nonneg.mpr (norm_nonneg (V.edgeVec e))) hhp]
  have hzero_self : ∀ e : Fin m, ⟪V e - V e, wVec e⟫ = 0 := fun e ↦ by simp
  have hzero_next : ∀ e : Fin m, ⟪V (finRotate m e) - V e, wVec e⟫ = 0 := fun e ↦ by
    rw [hinner_eq, show V (finRotate m e) - V e = V.edgeVec e by
        rw [Polygon.edgeVec_def, vsub_eq_sub],
      EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self, mul_zero, neg_zero]
  have hneg_off : ∀ {e r : Fin m}, r ≠ e → r ≠ finRotate m e → ⟪V r - V e, wVec e⟫ < 0 :=
    fun {e r} hre hrfe ↦ by
      rw [hinner_eq]
      have hne : V.edgeVec e ≠ 0 := by
        rw [Polygon.edgeVec_def, vsub_eq_sub]
        exact sub_ne_zero.mpr (hV.isWeaklyPosConvex.hasNondegenerateEdges e).symm
      have hopen := (Polygon.isStrictlyPosConvex_iff.mp hV).2 e r hre hrfe
      rw [Polygon.mem_openEdgeHalfPlane_iff, vsub_eq_sub] at hopen
      linarith [mul_pos (inv_pos.mpr (norm_pos_iff.mpr hne)) hopen]
  have hother_m : ∀ e : Fin m, ∃ r : Fin m, r ≠ e ∧ r ≠ finRotate m e := fun e ↦ by
    have hcard : 0 < ((Finset.univ.erase e).erase (finRotate m e)).card := by
      have hne : finRotate m e ≠ e := finRotate_ne_self (by omega) e
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hcard
    rw [Finset.mem_erase, Finset.mem_erase] at hr
    exact ⟨r, hr.2.1, hr.1⟩
  have hcorner_ne : ∀ e : Fin m, corner e ≠ corner (finRotate m e) := fun e heq ↦
    (finRotate_ne_self (by omega) e).symm (hcorner_inj heq)
  have harc_ex : ∀ e : Fin m, ∃ (fwd : Bool) (len : ℕ), 1 ≤ len ∧ len < n ∧
      (if fwd then (finRotate n)^[len] (corner e) = corner (finRotate m e)
        else (finRotate n)^[len] (corner (finRotate m e)) = corner e) ∧
      (∀ s ≤ len, ⟪q (if fwd then (finRotate n)^[s] (corner e)
        else (finRotate n)^[s] (corner (finRotate m e))) - V e, wVec e⟫ = 0) := fun e ↦ by
    obtain ⟨k, hkn, hk_eq, hk0⟩ := exists_finRotate_offset (corner e) (corner (finRotate m e))
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦ (hcorner_ne e) (hk0.mp h)
    have harc := hyperplane_indices_cyclic_arc (by omega : 2 ≤ 2) hn hf hq hmax (hwVec_norm e)
      (hle_all e) hkn (by rw [hcorner_eq, hzero_self]) (by rw [hk_eq, hcorner_eq, hzero_next])
    rcases harc with harc1 | harc2
    · exact ⟨true, k, hk1, hkn, hk_eq, fun s hs ↦ harc1 s hs⟩
    · refine ⟨false, n - k, by omega, by omega, ?_, ?_⟩
      · change (finRotate n)^[n - k] (corner (finRotate m e)) = corner e
        rw [← hk_eq, ← Function.iterate_add_apply, show n - k + k = n by omega]
        ext; rw [finRotate_iterate_val_eq_mod, Nat.add_mod_right,
          Nat.mod_eq_of_lt (corner e).isLt]
      · intro s hs
        change ⟪q ((finRotate n)^[s] (corner (finRotate m e))) - V e, wVec e⟫ = 0
        rw [← hk_eq, ← Function.iterate_add_apply, add_comm s k]
        exact harc2 (k + s) (by omega) (by omega)
  let fwd : Fin m → Bool := fun e ↦ (harc_ex e).choose
  let len : Fin m → ℕ := fun e ↦ (harc_ex e).choose_spec.choose
  have hlen_pos : ∀ e : Fin m, 1 ≤ len e := fun e ↦ (harc_ex e).choose_spec.choose_spec.1
  have hlen_lt : ∀ e : Fin m, len e < n := fun e ↦ (harc_ex e).choose_spec.choose_spec.2.1
  have harc_end : ∀ e : Fin m,
      (if fwd e then (finRotate n)^[len e] (corner e) = corner (finRotate m e)
        else (finRotate n)^[len e] (corner (finRotate m e)) = corner e) :=
    fun e ↦ (harc_ex e).choose_spec.choose_spec.2.2.1
  have harc_zero : ∀ e : Fin m, ∀ s ≤ len e,
      ⟪q (if fwd e then (finRotate n)^[s] (corner e)
        else (finRotate n)^[s] (corner (finRotate m e))) - V e, wVec e⟫ = 0 :=
    fun e ↦ (harc_ex e).choose_spec.choose_spec.2.2.2
  let arcIdx : Fin m → ℕ → Fin n := fun e s ↦
    if fwd e then (finRotate n)^[s] (corner e) else (finRotate n)^[s] (corner (finRotate m e))
  have harcIdx_mem : ∀ e : Fin m, ∀ s ≤ len e, ⟪q (arcIdx e s) - V e, wVec e⟫ = 0 :=
    fun e s hs ↦ harc_zero e s hs
  have harcIdx_inj : ∀ e : Fin m, ∀ {s₁ s₂ : ℕ}, s₁ ≤ len e → s₂ ≤ len e →
      arcIdx e s₁ = arcIdx e s₂ → s₁ = s₂ := fun e {s₁ s₂} hs1 hs2 heq ↦ by
    have hlt1 : s₁ < n := hs1.trans_lt (hlen_lt e)
    have hlt2 : s₂ < n := hs2.trans_lt (hlen_lt e)
    dsimp only [arcIdx] at heq
    split_ifs at heq with hf'
    · exact eq_of_add_mod_eq (corner e).isLt hlt1 hlt2 (by
        have hv := congrArg Fin.val heq
        rwa [finRotate_iterate_val_eq_mod, finRotate_iterate_val_eq_mod] at hv)
    · exact eq_of_add_mod_eq (corner (finRotate m e)).isLt hlt1 hlt2 (by
        have hv := congrArg Fin.val heq
        rwa [finRotate_iterate_val_eq_mod, finRotate_iterate_val_eq_mod] at hv)
  have hzero_coord : ∀ (e : Fin m) {i : Fin n}, ⟪q i - V e, wVec e⟫ = 0 →
      ∃ a ∈ Set.Icc (0 : ℝ) 1, V.edgePath ℝ e a = q i := fun e {i} hzi ↦ by
    have hline : EuclideanGeometry.stdPlaneOrientation.areaForm (V.edgeVec e) (q i - V e) = 0 := by
      rw [hinner_eq] at hzi
      have hne : V.edgeVec e ≠ 0 := by
        rw [Polygon.edgeVec_def, vsub_eq_sub]
        exact sub_ne_zero.mpr (hV.isWeaklyPosConvex.hasNondegenerateEdges e).symm
      exact (mul_eq_zero.mp (neg_eq_zero.mp hzi)).resolve_left
        (inv_ne_zero (norm_ne_zero_iff.mpr hne))
    have hmem : q i ∈ V.hull ℝ := by
      rw [hV_hull, Polygon.hull_def, Polygon.vertexSet_def]; exact subset_convexHull ℝ _ ⟨i, rfl⟩
    exact mem_edgePath_of_mem_hull_of_areaForm_zero hV e hmem hline
  have hinter_corner : ∀ {e₁ e₂ : Fin m} {i : Fin n}, e₁ ≠ e₂ →
      ⟪q i - V e₁, wVec e₁⟫ = 0 → ⟪q i - V e₂, wVec e₂⟫ = 0 →
      (e₂ = finRotate m e₁ ∧ i = corner (finRotate m e₁)) ∨
        (e₁ = finRotate m e₂ ∧ i = corner e₁) := fun {e₁ e₂ i} hne hz1 hz2 ↦ by
    obtain ⟨a₁, ha1, hp1⟩ := hzero_coord e₁ hz1
    have hp1' : q i = (1 - a₁) • V e₁ + a₁ • V (finRotate m e₁) := by
      rw [← hp1]; dsimp only [Polygon.edgePath]; rw [AffineMap.lineMap_apply_module]
    have hcomb : ⟪q i - V e₂, wVec e₂⟫ =
        (1 - a₁) * ⟪V e₁ - V e₂, wVec e₂⟫ + a₁ * ⟪V (finRotate m e₁) - V e₂, wVec e₂⟫ := by
      rw [hp1', show (1 - a₁) • V e₁ + a₁ • V (finRotate m e₁) - V e₂ =
          (1 - a₁) • (V e₁ - V e₂) + a₁ • (V (finRotate m e₁) - V e₂) by module,
        inner_add_left, inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial,
        starRingEnd_apply, star_trivial]
    have hle_e1 : ⟪V e₁ - V e₂, wVec e₂⟫ ≤ 0 := by
      rw [← hcorner_eq e₁]; exact hle_all e₂ (corner e₁)
    have hle_fe1 : ⟪V (finRotate m e₁) - V e₂, wVec e₂⟫ ≤ 0 := by
      rw [← hcorner_eq (finRotate m e₁)]; exact hle_all e₂ (corner (finRotate m e₁))
    have ht1 : (1 - a₁) * ⟪V e₁ - V e₂, wVec e₂⟫ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [ha1.2]) hle_e1
    have ht2 : a₁ * ⟪V (finRotate m e₁) - V e₂, wVec e₂⟫ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ha1.1 hle_fe1
    have ht1_0 : (1 - a₁) * ⟪V e₁ - V e₂, wVec e₂⟫ = 0 := by linarith
    have ht2_0 : a₁ * ⟪V (finRotate m e₁) - V e₂, wVec e₂⟫ = 0 := by linarith
    by_cases h1 : e₁ = finRotate m e₂
    · right
      have hfe1_ne1 : finRotate m e₁ ≠ e₂ := by rw [h1]; exact finRotate_two_ne_self hm3 e₂
      have hfe1_ne2 : finRotate m e₁ ≠ finRotate m e₂ := fun h ↦ hne (finRotate m |>.injective h)
      have hneg := hneg_off hfe1_ne1 hfe1_ne2
      have ha0 : a₁ = 0 := (mul_eq_zero.mp ht2_0).resolve_right hneg.ne
      rw [ha0, sub_zero, one_smul, zero_smul, add_zero, ← hcorner_eq e₁] at hp1'
      exact ⟨h1, hq_inj hp1'⟩
    · have he1_neg : ⟪V e₁ - V e₂, wVec e₂⟫ < 0 := hneg_off hne h1
      have ha1_eq : a₁ = 1 := by linarith [(mul_eq_zero.mp ht1_0).resolve_right he1_neg.ne]
      rw [ha1_eq, sub_self, zero_smul, zero_add, one_smul, ← hcorner_eq (finRotate m e₁)] at hp1'
      have h_fe2 : e₂ = finRotate m e₁ := by
        by_contra h2
        have hfe1_ne2 : finRotate m e₁ ≠ e₂ := Ne.symm h2
        by_cases hfe : finRotate m e₁ = finRotate m e₂
        · exact hne ((finRotate m).injective hfe)
        · have hneg := hneg_off hfe1_ne2 hfe
          rw [ha1_eq, one_mul] at ht2_0; linarith
      exact Or.inl ⟨h_fe2, hq_inj hp1'⟩
  have hfwd_rot : ∀ e : Fin m, fwd (finRotate m e) = fwd e := fun e ↦ by
    let e' := finRotate m e
    have hee' : e ≠ e' := (finRotate_ne_self (by omega) e).symm
    have hrot_ne' : finRotate m e' ≠ e := finRotate_two_ne_self hm3 e
    let p : Fin n := corner e'
    rcases Bool.eq_or_eq_not (fwd e') (fwd e) with h | h
    · exact h
    · exfalso
      cases hfe : fwd e <;> simp only [hfe, Bool.not_false, Bool.not_true] at h
      · have h_in_e : finRotate n p ∈ Finset.image (arcIdx e) (Finset.range (len e + 1)) := by
          refine Finset.mem_image.mpr
            ⟨1, Finset.mem_range.mpr (by have := hlen_pos e; omega), ?_⟩
          dsimp only [arcIdx]; simp [hfe, e', p]
        have h_in_e' : finRotate n p ∈ Finset.image (arcIdx e') (Finset.range (len e' + 1)) := by
          refine Finset.mem_image.mpr
            ⟨1, Finset.mem_range.mpr (by have := hlen_pos e'; omega), ?_⟩
          dsimp only [arcIdx]; simp [h, p]
        obtain ⟨s₁, hs1, hq1⟩ := Finset.mem_image.mp h_in_e
        obtain ⟨s₂, hs2, hq2⟩ := Finset.mem_image.mp h_in_e'
        have hz1 : ⟪q (finRotate n p) - V e, wVec e⟫ = 0 := by
          rw [← hq1]; exact harcIdx_mem e s₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs1))
        have hz2 : ⟪q (finRotate n p) - V e', wVec e'⟫ = 0 := by
          rw [← hq2]; exact harcIdx_mem e' s₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs2))
        have hne_p : finRotate n p ≠ p := finRotate_ne_self hn p
        rcases hinter_corner hee' hz1 hz2 with ⟨_, hp⟩ | ⟨h_bad, _⟩
        · exact hne_p hp
        · exact hrot_ne' h_bad.symm
      · let u : Fin n := (finRotate n).symm p
        have hrot_u : finRotate n u = p := (finRotate n).apply_symm_apply p
        have hne_p : u ≠ p := fun hup ↦ by
          have := hrot_u; rw [hup] at this
          exact finRotate_ne_self hn p this
        have hu_e : u = arcIdx e (len e - 1) := by
          apply (finRotate n).injective
          rw [hrot_u]
          dsimp only [arcIdx]; simp only [hfe, ↓reduceIte]
          rw [← Function.iterate_succ_apply' (finRotate n) (len e - 1) (corner e),
            show (len e - 1).succ = len e by have := hlen_pos e; omega]
          have := harc_end e; simp only [hfe, ↓reduceIte] at this; exact this.symm
        have hu_e' : u = arcIdx e' (len e' - 1) := by
          apply (finRotate n).injective
          rw [hrot_u]
          dsimp only [arcIdx]; simp only [h, Bool.false_eq_true, ↓reduceIte]
          rw [← Function.iterate_succ_apply' (finRotate n) (len e' - 1)
              (corner (finRotate m e')),
            show (len e' - 1).succ = len e' by have := hlen_pos e'; omega]
          have := harc_end e'; simp only [h, Bool.false_eq_true, ↓reduceIte] at this
          exact this.symm
        have hz1 : ⟪q u - V e, wVec e⟫ = 0 := by
          rw [hu_e]; exact harcIdx_mem e (len e - 1) (Nat.sub_le _ _)
        have hz2 : ⟪q u - V e', wVec e'⟫ = 0 := by
          rw [hu_e']; exact harcIdx_mem e' (len e' - 1) (Nat.sub_le _ _)
        rcases hinter_corner hee' hz1 hz2 with ⟨_, hp⟩ | ⟨h_bad, _⟩
        · exact hne_p hp
        · exact hrot_ne' h_bad.symm
  have hfwd_iter : ∀ k : ℕ, fwd ((finRotate m)^[k] ⟨0, by omega⟩) = fwd ⟨0, by omega⟩ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hfwd_rot, ih]
  have hfwd_const : ∀ e : Fin m, fwd e = fwd ⟨0, by omega⟩ := fun e ↦ by
    obtain ⟨k, _, hk, _⟩ := exists_finRotate_offset ⟨0, by omega⟩ e
    rw [← hk]; exact hfwd_iter k
  let bDir : Bool := fwd ⟨0, by omega⟩
  have harcIdx_step_inj : Function.Injective (fun p : Σ e : Fin m, Fin (len e) ↦
      arcIdx p.1 p.2.val) := by
    rintro ⟨e₁, s₁⟩ ⟨e₂, s₂⟩ heq
    dsimp only at heq
    by_cases h12 : e₁ = e₂
    · subst h12
      exact congrArg (Sigma.mk e₁) (Fin.ext (harcIdx_inj e₁ s₁.isLt.le s₂.isLt.le heq))
    · exfalso
      have hz1 : ⟪q (arcIdx e₁ s₁.val) - V e₁, wVec e₁⟫ = 0 := harcIdx_mem e₁ s₁.val s₁.isLt.le
      have hz2 : ⟪q (arcIdx e₁ s₁.val) - V e₂, wVec e₂⟫ = 0 := by
        rw [heq]; exact harcIdx_mem e₂ s₂.val s₂.isLt.le
      have hnot_end : ∀ e : Fin m, ∀ s < len e,
          arcIdx e s ≠ (if fwd e then corner (finRotate m e) else corner e) := fun e s hs h ↦ by
        have hlen := harc_end e
        have hs' : s = len e := harcIdx_inj e hs.le le_rfl (by
          dsimp only [arcIdx] at h ⊢
          cases hfe : fwd e
          · simp only [hfe, Bool.false_eq_true, ↓reduceIte] at h hlen ⊢
            exact h.trans hlen.symm
          · simp only [hfe, ↓reduceIte] at h hlen ⊢
            exact h.trans hlen.symm)
        omega
      rcases hinter_corner h12 hz1 hz2 with ⟨rfl, hcp⟩ | ⟨rfl, hcp⟩
      · cases hb : bDir
        · have h2 : fwd (finRotate m e₁) = false := (hfwd_const (finRotate m e₁)).trans hb
          have := hnot_end (finRotate m e₁) s₂.val s₂.isLt
          simp only [h2, Bool.false_eq_true, ↓reduceIte] at this
          exact this (heq.symm.trans hcp)
        · have h1 : fwd e₁ = true := (hfwd_const e₁).trans hb
          have := hnot_end e₁ s₁.val s₁.isLt
          simp only [h1, ↓reduceIte] at this
          exact this hcp
      · cases hb : bDir
        · have h1 : fwd (finRotate m e₂) = false := (hfwd_const (finRotate m e₂)).trans hb
          have := hnot_end (finRotate m e₂) s₁.val s₁.isLt
          simp only [h1, Bool.false_eq_true, ↓reduceIte] at this
          exact this hcp
        · have h2 : fwd e₂ = true := (hfwd_const e₂).trans hb
          have := hnot_end e₂ s₂.val s₂.isLt
          simp only [h2, ↓reduceIte] at this
          exact this (heq.symm.trans hcp)
  have hsum_len_le : ∑ e : Fin m, len e ≤ n := by
    have hcard := Fintype.card_le_of_injective _ harcIdx_step_inj
    simpa [Fintype.card_sigma, Fintype.card_fin] using hcard
  have hstep_dist : ∀ (e : Fin m) (s : ℕ), s < len e →
      dist (q (arcIdx e s)) (q (arcIdx e (s + 1))) = q.edgeLength (arcIdx e s) := fun e s hs ↦ by
    have hrot_arc : finRotate n (arcIdx e s) = arcIdx e (s + 1) := by
      dsimp only [arcIdx]
      split_ifs <;> rw [← Function.iterate_succ_apply' (finRotate n) s _]
    rw [Polygon.edgeLength_def, hrot_arc]
  have htri_arc : ∀ e : Fin m,
      dist (V e) (V (finRotate m e)) ≤ ∑ s ∈ Finset.range (len e), q.edgeLength (arcIdx e s) :=
    fun e ↦ by
      have hend0 : q (arcIdx e 0) = if fwd e then V e else V (finRotate m e) := by
        dsimp only [arcIdx]; split_ifs <;> simp [Function.iterate_zero_apply, hcorner_eq]
      have hendL : q (arcIdx e (len e)) = if fwd e then V (finRotate m e) else V e := by
        have := harc_end e
        dsimp only [arcIdx]; split_ifs with hfe <;>
          simp only [hfe, ↓reduceIte] at this ⊢ <;> rw [this, hcorner_eq]
      have htel_dist : ∀ k ≤ len e,
          dist (q (arcIdx e 0)) (q (arcIdx e k)) ≤
            ∑ s ∈ Finset.range k, q.edgeLength (arcIdx e s) := fun k hk ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ← hstep_dist e k (by omega)]
          exact (dist_triangle _ (q (arcIdx e k)) _).trans (add_le_add (ih (by omega)) le_rfl)
      have h0L := htel_dist (len e) le_rfl
      rw [hend0, hendL] at h0L
      split_ifs at h0L
      · exact h0L
      · rwa [dist_comm] at h0L
  have harc_sum_le : ∀ e : Fin m,
      ∑ s ∈ Finset.range (len e), q.edgeLength (arcIdx e s) ≤ (len e : ℝ) := fun e ↦ by
    calc
      ∑ s ∈ Finset.range (len e), q.edgeLength (arcIdx e s)
          ≤ ∑ _s ∈ Finset.range (len e), (1 : ℝ) :=
            Finset.sum_le_sum fun s _ ↦ isUnitBoundedEdges_iff.mp hq _
      _ = (len e : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hchain_le1 :
      (n : ℝ) ≤ ∑ e : Fin m, ∑ s ∈ Finset.range (len e), q.edgeLength (arcIdx e s) := by
    rw [← hsum_V]; exact Finset.sum_le_sum fun e _ ↦ htri_arc e
  have hchain_le2 :
      ∑ e : Fin m, ∑ s ∈ Finset.range (len e), q.edgeLength (arcIdx e s) ≤
        ∑ e : Fin m, (len e : ℝ) :=
    Finset.sum_le_sum fun e _ ↦ harc_sum_le e
  have hchain_le3 : ∑ e : Fin m, (len e : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hsum_len_le
  have hlen_sum_eq : ∑ e : Fin m, len e = n := by
    have hr : (∑ e : Fin m, (len e : ℝ)) = (n : ℝ) := by linarith
    exact_mod_cast hr
  have harc_eq_V : ∀ e : Fin m,
      ∑ s ∈ Finset.range (len e), q.edgeLength (arcIdx e s) = dist (V e) (V (finRotate m e)) :=
    fun e ↦ by
      by_contra hne
      have hlt : dist (V e) (V (finRotate m e)) <
          ∑ s ∈ Finset.range (len e), q.edgeLength (arcIdx e s) :=
        lt_of_le_of_ne (htri_arc e) (Ne.symm hne)
      have hsum_lt := Finset.sum_lt_sum (fun e' _ ↦ htri_arc e') ⟨e, Finset.mem_univ e, hlt⟩
      rw [hsum_V] at hsum_lt
      linarith
  have harc_eq_len : ∀ e : Fin m,
      ∑ s ∈ Finset.range (len e), q.edgeLength (arcIdx e s) = (len e : ℝ) := fun e ↦ by
    by_contra hne
    have hlt : ∑ s ∈ Finset.range (len e), q.edgeLength (arcIdx e s) < (len e : ℝ) :=
      lt_of_le_of_ne (harc_sum_le e) hne
    have hsum_lt := Finset.sum_lt_sum (fun e' _ ↦ harc_sum_le e') ⟨e, Finset.mem_univ e, hlt⟩
    linarith
  have hunit_arc : ∀ (e : Fin m) (s : ℕ), s < len e → q.edgeLength (arcIdx e s) = 1 :=
    fun e s hs ↦ by
      by_contra hne
      have hlt : q.edgeLength (arcIdx e s) < 1 :=
        lt_of_le_of_ne (isUnitBoundedEdges_iff.mp hq _) hne
      have hsum_lt : ∑ t ∈ Finset.range (len e), q.edgeLength (arcIdx e t) <
          ∑ _t ∈ Finset.range (len e), (1 : ℝ) :=
        Finset.sum_lt_sum (fun t _ ↦ isUnitBoundedEdges_iff.mp hq _)
          ⟨s, Finset.mem_range.mpr hs, hlt⟩
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum_lt
      linarith [harc_eq_len e]
  have hsurj : Function.Surjective (fun p : Σ e : Fin m, Fin (len e) ↦ arcIdx p.1 p.2.val) := by
    have hcard : Fintype.card (Σ e : Fin m, Fin (len e)) = Fintype.card (Fin n) := by
      simpa [Fintype.card_sigma, Fintype.card_fin] using hlen_sum_eq
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨harcIdx_step_inj, hcard⟩ |>.2
  have hq_unit : IsUnitEdges q := isUnitEdges_iff.mpr fun i ↦ by
    obtain ⟨⟨e, s⟩, rfl⟩ := hsurj i
    exact hunit_arc e s.val s.isLt
  have hstep_coord : ∀ (e : Fin m) (s : ℕ), s < len e →
      ∃ c : ℝ, 0 < c ∧
        q.edgeVec (arcIdx e s) = (if bDir then c else -c) • V.edgeVec e := fun e s hs ↦ by
    let aFun : ℕ → ℝ := fun t ↦ if ht : t ≤ len e then
      (hzero_coord e (harcIdx_mem e t ht)).choose else 0
    have ha_path : ∀ t (ht : t ≤ len e), V.edgePath ℝ e (aFun t) = q (arcIdx e t) := fun t ht ↦ by
      dsimp only [aFun]; simp only [ht, ↓reduceDIte]
      exact (hzero_coord e (harcIdx_mem e t ht)).choose_spec.2
    have hVe_ne : V.edgeVec e ≠ 0 := by
      rw [Polygon.edgeVec_def, vsub_eq_sub]
      exact sub_ne_zero.mpr (hV.isWeaklyPosConvex.hasNondegenerateEdges e).symm
    have hpath_inj : ∀ a₁ a₂ : ℝ, V.edgePath ℝ e a₁ = V.edgePath ℝ e a₂ → a₁ = a₂ :=
      fun a₁ a₂ hp ↦ by
        dsimp only [Polygon.edgePath] at hp
        rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at hp
        have hsub : (a₁ - a₂) • V.edgeVec e = 0 := by
          have := sub_eq_zero.mpr hp
          rwa [show ((1 - a₁) • V e + a₁ • V (finRotate m e)) -
              ((1 - a₂) • V e + a₂ • V (finRotate m e)) = (a₁ - a₂) • V.edgeVec e by
            rw [Polygon.edgeVec_def, vsub_eq_sub]; module] at this
        rcases smul_eq_zero.mp hsub with h0 | h0
        · linarith
        · exact absurd h0 hVe_ne
    have hfwde : fwd e = bDir := hfwd_const e
    have ha0 : aFun 0 = if bDir then 0 else 1 := by
      apply hpath_inj
      rw [ha_path 0 (Nat.zero_le _)]
      dsimp only [arcIdx]; rw [hfwde]
      cases bDir <;> simp [Function.iterate_zero_apply, hcorner_eq, Polygon.edgePath]
    have haL : aFun (len e) = if bDir then 1 else 0 := by
      apply hpath_inj
      rw [ha_path (len e) le_rfl]
      have hend := harc_end e
      dsimp only [arcIdx]; rw [hfwde] at hend ⊢
      cases hb : bDir <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hend ⊢ <;>
        rw [hend, hcorner_eq] <;> simp [Polygon.edgePath]
    have hdist_V_pos : 0 < dist (V e) (V (finRotate m e)) := by
      rw [dist_pos]; exact hV.isWeaklyPosConvex.hasNondegenerateEdges e
    have hdiff_abs : ∀ t < len e,
        |aFun (t + 1) - aFun t| * dist (V e) (V (finRotate m e)) = q.edgeLength (arcIdx e t) :=
      fun t ht ↦ by
        rw [← hstep_dist e t ht, ← ha_path t ht.le, ← ha_path (t + 1) ht]
        dsimp only [Polygon.edgePath]
        rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, dist_eq_norm,
          dist_eq_norm,
          show ((1 - aFun t) • V e + aFun t • V (finRotate m e)) -
              ((1 - aFun (t + 1)) • V e + aFun (t + 1) • V (finRotate m e)) =
            (-(aFun (t + 1) - aFun t)) • (V (finRotate m e) - V e) by module,
          norm_smul, Real.norm_eq_abs, abs_neg, norm_sub_rev]
    have hsum_abs : ∑ t ∈ Finset.range (len e), |aFun (t + 1) - aFun t| = 1 := by
      have hmul : (∑ t ∈ Finset.range (len e), |aFun (t + 1) - aFun t|) *
          dist (V e) (V (finRotate m e)) = dist (V e) (V (finRotate m e)) := by
        rw [Finset.sum_mul, Finset.sum_congr rfl fun t ht ↦
          hdiff_abs t (Finset.mem_range.mp ht), harc_eq_V e]
      nlinarith
    have htel_a : ∀ k : ℕ,
        ∑ t ∈ Finset.range k, (aFun (t + 1) - aFun t) = aFun k - aFun 0 := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    have hdiff_vec : q.edgeVec (arcIdx e s) = (aFun (s + 1) - aFun s) • V.edgeVec e := by
      have hrot_arc : finRotate n (arcIdx e s) = arcIdx e (s + 1) := by
        dsimp only [arcIdx]
        split_ifs <;> rw [← Function.iterate_succ_apply' (finRotate n) s _]
      rw [Polygon.edgeVec_def, vsub_eq_sub, hrot_arc, ← ha_path s hs.le, ← ha_path (s + 1) hs]
      dsimp only [Polygon.edgePath]
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, Polygon.edgeVec_def,
        vsub_eq_sub]
      module
    have hc_pos : 0 < |aFun (s + 1) - aFun s| := by
      have h := hdiff_abs s hs
      rw [hunit_arc e s hs] at h
      by_contra hle
      have h0 : |aFun (s + 1) - aFun s| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
      rw [h0, zero_mul] at h; norm_num at h
    cases hb : bDir
    · have hsum_neg : ∑ t ∈ Finset.range (len e), (-(aFun (t + 1) - aFun t)) = 1 := by
        rw [Finset.sum_neg_distrib, htel_a, haL, ha0, hb]
        simp
      have hs_nonpos : aFun (s + 1) - aFun s ≤ 0 := by
        by_contra hpos; push Not at hpos
        have hlt : -(aFun (s + 1) - aFun s) < |aFun (s + 1) - aFun s| := by
          rw [abs_of_pos hpos]; linarith
        have hsum_lt : ∑ t ∈ Finset.range (len e), -(aFun (t + 1) - aFun t) <
            ∑ t ∈ Finset.range (len e), |aFun (t + 1) - aFun t| :=
          Finset.sum_lt_sum (fun t _ ↦ neg_le_abs _) ⟨s, Finset.mem_range.mpr hs, hlt⟩
        linarith
      refine ⟨|aFun (s + 1) - aFun s|, hc_pos, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, hdiff_vec, abs_of_nonpos hs_nonpos, neg_neg]
    · have hsum_pos : ∑ t ∈ Finset.range (len e), (aFun (t + 1) - aFun t) = 1 := by
        rw [htel_a, haL, ha0, hb]
        simp
      have hs_nonneg : 0 ≤ aFun (s + 1) - aFun s := by
        by_contra hneg; push Not at hneg
        have hlt : aFun (s + 1) - aFun s < |aFun (s + 1) - aFun s| := by
          rw [abs_of_neg hneg]; linarith
        have hsum_lt : ∑ t ∈ Finset.range (len e), (aFun (t + 1) - aFun t) <
            ∑ t ∈ Finset.range (len e), |aFun (t + 1) - aFun t| :=
          Finset.sum_lt_sum (fun t _ ↦ le_abs_self _) ⟨s, Finset.mem_range.mpr hs, hlt⟩
        linarith
      refine ⟨|aFun (s + 1) - aFun s|, hc_pos, ?_⟩
      simp only [↓reduceIte, hdiff_vec, abs_of_nonneg hs_nonneg]
  have hq_weak : q.IsWeaklyPosConvex EuclideanGeometry.stdPlaneOrientation ∨
      q.IsWeaklyPosConvex (-EuclideanGeometry.stdPlaneOrientation) := by
    have hnondeg : q.HasNondegenerateEdges := fun i ↦ by
      have hed := isUnitEdges_iff.mp hq_unit i
      rw [Polygon.edgeLength_def] at hed
      intro h; rw [h, dist_self] at hed; norm_num at hed
    have hhalf_e : ∀ (e : Fin m) (i k : Fin n),
        ⟪q i - V e, wVec e⟫ = 0 →
        0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm (V.edgeVec e) (q k - q i) := by
      intro e i k hzi
      obtain ⟨a, _, ha_eq⟩ := hzero_coord e hzi
      have hqi_eq : q i - V e = a • V.edgeVec e := by
        rw [← ha_eq]; dsimp only [Polygon.edgePath]
        rw [AffineMap.lineMap_apply_module, Polygon.edgeVec_def, vsub_eq_sub]; module
      have hsplit : q k - q i = (q k - V e) - a • V.edgeVec e := by rw [← hqi_eq]; abel
      rw [hsplit, map_sub, map_smul, smul_eq_mul,
        EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self, mul_zero, sub_zero]
      have hmem : q k ∈ V.hull ℝ := by
        rw [hV_hull, Polygon.hull_def, Polygon.vertexSet_def]; exact subset_convexHull ℝ _ ⟨k, rfl⟩
      have hhp := Set.mem_iInter.mp
        (Polygon.hull_subset_iInter_closedEdgeHalfPlane hV.isWeaklyPosConvex hmem) e
      rwa [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub] at hhp
    cases hb : bDir
    · right
      rw [Polygon.isWeaklyPosConvex_iff]
      refine ⟨hnondeg, fun i k ↦ ?_⟩
      obtain ⟨⟨e, s⟩, rfl⟩ := hsurj i
      obtain ⟨c, hc_pos, hvec⟩ := hstep_coord e s.val s.isLt
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hvec
      rw [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub, hvec]
      change 0 ≤ (-EuclideanGeometry.stdPlaneOrientation).areaForm ((-c) • V.edgeVec e)
        (q k - q (arcIdx e s.val))
      rw [Orientation.areaForm_neg_orientation, LinearMap.neg_apply, LinearMap.neg_apply,
        map_smul, LinearMap.smul_apply, smul_eq_mul, neg_mul, neg_neg]
      exact mul_nonneg hc_pos.le (hhalf_e e (arcIdx e s.val) k (harcIdx_mem e s.val s.isLt.le))
    · left
      rw [Polygon.isWeaklyPosConvex_iff]
      refine ⟨hnondeg, fun i k ↦ ?_⟩
      obtain ⟨⟨e, s⟩, rfl⟩ := hsurj i
      obtain ⟨c, hc_pos, hvec⟩ := hstep_coord e s.val s.isLt
      simp only [hb, ↓reduceIte] at hvec
      rw [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub, hvec, map_smul, LinearMap.smul_apply,
        smul_eq_mul]
      exact mul_nonneg hc_pos.le (hhalf_e e (arcIdx e s.val) k (harcIdx_mem e s.val s.isLt.le))
  exact ⟨isPlanarConvexPolygon_iff.mpr (Or.inl ⟨hq_weak, hq_inj, hInt⟩), hq_unit⟩

end NondegenerateLifting

end Papers.arxiv_2306_10488
