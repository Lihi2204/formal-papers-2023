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

public import Papers.arxiv_2306_10488.PlanarBoundaryOrder

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Nondegenerate Planar Hinge-Rotation Rigidity

Formalization of the nondegenerate planar hinge-rotation rigidity step (boundary-sorted
`Proposition 3.2(iv)`) from Shiu-Yuen Cheng and Zhongzi Wang, *Distributions of points on
non-extensible closed curves in $\mathbb{R}^3$ realizing maximum energies* (`arXiv:2306.10488`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.10488».nondegenerate_isUnitEdges_of_isMax`: any boundary-sorted planar
  maximizer `Γ` along a strictly positively convex extreme polygon `V` has all edges of length `1`
  and satisfies `IsPlanarConvexPolygon Γ`.
* `Papers.«arxiv-2306.10488».nondegenerate_convex_unitEdges_of_isMax`: boundary-permuted
  nondegenerate planar hinge theorem producing a permutation `σ : Fin n ≃ Fin n` such that
  `⟨q ∘ σ⟩` is convex with all edges of length `1`.

## Source correspondence

* Section 3 (`Cheng-Wang_4.tex`, lines 535–547): Proposition `\label{convex2}` Part (iv) via
  hinge rotation around an extreme vertex `A_i` opposing an edge `< 1`.

## Formalization notes

None.
-/

public section

open Filter Module Set
open scoped BigOperators Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2306_10488

/-! ### Nondegenerate Planar Hinge Rotation and Convexity -/

section NondegenerateHinge

/-- Nondegenerate planar Proposition 3.2(iv) (hinge-rotation rigidity): any planar maximizer `Γ`
(`2 ≤ n`, `StrictMonoOn f (Set.Ioi 0)`) sorted along a strictly positively convex extreme polygon
`V` has all edges of length `1`, and therefore satisfies `IsPlanarConvexPolygon Γ`. -/
theorem nondegenerate_isUnitEdges_of_isMax {n m : ℕ} [NeZero m] (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Ioi 0))
    {Γ : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {V : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (hV : V.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    (hV_hull : V.hull ℝ = Γ.hull ℝ)
    (hV_mem : ∀ e : Fin m, V e ∈ Set.range Γ)
    {τ : Fin n → ℝ} (hτ_mem : ∀ i : Fin n, τ i ∈ Set.Ico (0 : ℝ) m)
    (hτ_param : ∀ i : Fin n, V.boundaryParam (τ i) = Γ i)
    (hτ_mono : ∀ p r : Fin n, p ≤ r → τ p ≤ τ r)
    (hu : IsUnitBoundedEdges Γ)
    (hmax : ∀ r : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f Γ) :
    IsUnitEdges Γ ∧ IsPlanarConvexPolygon Γ := by
  have hm3 : 3 ≤ m := hV.three_le
  have hΓ_unit : IsUnitEdges Γ := by
    by_contra hnot
    rw [isUnitEdges_iff] at hnot; push Not at hnot
    obtain ⟨r₀, hr₀_ne⟩ := hnot
    have hr₀_lt : Γ.edgeLength r₀ < 1 :=
      lt_of_le_of_ne (isUnitBoundedEdges_iff.mp hu r₀) hr₀_ne
    obtain ⟨i_ne₁, i_ne₂, hne⟩ := exists_ne_of_isMax hn hf hmax
    have hne_bot : pairEnergyWithBot f Γ ≠ ⊥ := pairEnergyWithBot_ne_bot_of_isMax le_rfl hn hmax
    by_cases hall_lt : ∀ r : Fin n, Γ.edgeLength r < 1
    · let huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨r_max, _, hr_max⟩ := Finset.exists_max_image Finset.univ Γ.edgeLength huniv
      let M : ℝ := Γ.edgeLength r_max
      have hM_lt : M < 1 := hall_lt r_max
      have hM_pos : 0 < M := by
        by_contra hle
        have h0 : M = 0 := le_antisymm (not_lt.mp hle) (Γ.edgeLength_nonneg r_max)
        have hzero : ∀ r : Fin n, Γ.edgeLength r = 0 := fun r ↦
          le_antisymm ((hr_max r (Finset.mem_univ _)).trans h0.le) (Γ.edgeLength_nonneg r)
        have hconst : ∀ s : ℕ, Γ ((finRotate n)^[s] i_ne₁) = Γ i_ne₁ := fun s ↦ by
          induction s with
          | zero => rfl
          | succ s ih =>
            rw [Function.iterate_succ_apply', ← ih]
            have hz := hzero ((finRotate n)^[s] i_ne₁)
            rwa [Polygon.edgeLength_def, dist_comm, dist_eq_zero] at hz
        obtain ⟨d, _, hd, _⟩ := exists_finRotate_offset i_ne₁ i_ne₂
        exact hne (hd ▸ hconst d).symm
      let s : ℝ := M⁻¹
      have hs_gt : 1 < s := one_lt_inv₀ hM_pos |>.mpr hM_lt
      let Γ' : Polygon (EuclideanSpace ℝ (Fin 2)) n := ⟨fun i ↦ s • Γ i⟩
      have hΓ'_edge : IsUnitBoundedEdges Γ' := isUnitBoundedEdges_iff.mpr fun r ↦ by
        rw [Polygon.edgeLength_def]
        change dist (s • Γ r) (s • Γ (finRotate n r)) ≤ 1
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
          ← dist_eq_norm, ← Polygon.edgeLength_def]
        calc
          s * Γ.edgeLength r ≤ s * M :=
            mul_le_mul_of_nonneg_left (hr_max r (Finset.mem_univ _)) (by linarith)
          _ = 1 := inv_mul_cancel₀ hM_pos.ne'
      have hdist_eq : ∀ p q : Fin n, dist (Γ' p) (Γ' q) = s * dist (Γ p) (Γ q) := fun p q ↦ by
        change dist (s • Γ p) (s • Γ q) = s * dist (Γ p) (Γ q)
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
          ← dist_eq_norm]
      have hlt_pair : ∃ p q : Fin n, p < q ∧ dist (Γ p) (Γ q) < dist (Γ' p) (Γ' q) := by
        rcases lt_or_gt_of_ne (show i_ne₁ ≠ i_ne₂ from hne ∘ congrArg Γ) with h12 | h21
        · refine ⟨i_ne₁, i_ne₂, h12, ?_⟩
          rw [hdist_eq]; exact lt_mul_of_one_lt_left (dist_pos.mpr hne) hs_gt
        · refine ⟨i_ne₂, i_ne₁, h21, ?_⟩
          rw [hdist_eq]; exact lt_mul_of_one_lt_left (dist_pos.mpr hne.symm) hs_gt
      have hgt := pairEnergyWithBot_lt_of_dist_le_and_lt hf hne_bot
        (fun p q _ ↦ by rw [hdist_eq]; exact le_mul_of_one_le_left dist_nonneg hs_gt.le) hlt_pair
      exact (hmax Γ' hΓ'_edge).not_gt hgt
    · classical
      let Vpts : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.image V
      have hVpts_card : Vpts.card = m :=
        (Finset.card_image_of_injOn (fun x _ y _ h ↦ hV.injective h)).trans (Finset.card_fin m)
      let bad : Finset (EuclideanSpace ℝ (Fin 2)) := {Γ r₀, Γ (finRotate n r₀)}
      have hbad_card : bad.card ≤ 2 := Finset.card_le_two
      have hdiff_ne : (Vpts \ bad).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.card_sdiff_add_card_inter Vpts bad
        have hinter : (Vpts ∩ bad).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans hbad_card
        omega
      obtain ⟨O, hO_mem⟩ := hdiff_ne
      rw [Finset.mem_sdiff, Finset.mem_image] at hO_mem
      obtain ⟨⟨e_piv, _, he_piv⟩, hO_not_bad⟩ := hO_mem
      have hO_ne_r0 : Γ r₀ ≠ O := fun h ↦ hO_not_bad (h ▸ Finset.mem_insert_self _ _)
      have hO_ne_r1 : Γ (finRotate n r₀) ≠ O := fun h ↦
        hO_not_bad (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      let goodIdx : Finset (Fin n) := Finset.univ.filter fun i ↦ Γ i = O
      have hgood_ne : goodIdx.Nonempty := by
        obtain ⟨i, hi⟩ := hV_mem e_piv
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.trans he_piv⟩⟩
      let i_piv : Fin n := goodIdx.min' hgood_ne
      have hi_piv_eq : Γ i_piv = O := (Finset.mem_filter.mp (Finset.min'_mem goodIdx hgood_ne)).2
      have hi_piv_min : ∀ j : Fin n, j < i_piv → Γ j ≠ O := fun j hj hEq ↦ by
        have hj_mem : j ∈ goodIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩
        exact (Finset.min'_le goodIdx j hj_mem).not_gt hj
      let V' : Polygon (EuclideanSpace ℝ (Fin 2)) m := Polygon.rotate^[e_piv.val] V
      have hV' : V'.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
        have hrot : ∀ s : ℕ, (Polygon.rotate^[s] V).IsStrictlyPosConvex
            EuclideanGeometry.stdPlaneOrientation := fun s ↦ by
          induction s with
          | zero => exact hV
          | succ s ih =>
            rw [Function.iterate_succ_apply', Polygon.isStrictlyPosConvex_rotate_iff]
            exact ih
        exact hrot e_piv.val
      have hV'0 : V' ⟨0, by omega⟩ = O := by
        dsimp [V']; rw [polygon_rotate_iterate_apply]
        have h0 : (finRotate m)^[e_piv.val] (0 : Fin m) = e_piv := Fin.ext (by
          rw [finRotate_iterate_val_eq_mod, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add,
            Nat.mod_eq_of_lt e_piv.isLt])
        change V ((finRotate m)^[e_piv.val] (0 : Fin m)) = O
        rw [h0, he_piv]
      have hV'_param : ∀ t : ℝ, V'.boundaryParam t = V.boundaryParam (t + (e_piv.val : ℝ)) :=
        fun t ↦ by
          have hrot : ∀ (s : ℕ) (t : ℝ), (Polygon.rotate^[s] V).boundaryParam t =
              V.boundaryParam (t + s) := fun s ↦ by
            induction s with
            | zero => intro t; simp
            | succ s ih =>
              intro t
              rw [Function.iterate_succ_apply', Polygon.boundaryParam_rotate, ih]
              push_cast; ring_nf
          exact hrot e_piv.val t
      have hτ_ipiv : τ i_piv = (e_piv : ℝ) := by
        have hmem_e : (e_piv.val : ℝ) ∈ Set.Ico (0 : ℝ) m :=
          ⟨Nat.cast_nonneg _, by exact_mod_cast e_piv.isLt⟩
        exact hV.isSimple.injOn_boundaryParam (hτ_mem i_piv) hmem_e
          ((hτ_param i_piv).trans (hi_piv_eq.trans (he_piv.symm.trans
            (Polygon.boundaryParam_natCast V e_piv).symm)))
      let Γ₀ : Polygon (EuclideanSpace ℝ (Fin 2)) n := Polygon.rotate^[i_piv.val] Γ
      have hΓ₀_edge : IsUnitBoundedEdges Γ₀ := isUnitBoundedEdges_rotate_iterate hu i_piv.val
      have hΓ₀_energy : pairEnergyWithBot f Γ₀ = pairEnergyWithBot f Γ :=
        pairEnergyWithBot_rotate_iterate f Γ i_piv.val
      have hΓ₀_max : ∀ r : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsUnitBoundedEdges r →
          pairEnergyWithBot f r ≤ pairEnergyWithBot f Γ₀ := fun r hr ↦ hΓ₀_energy ▸ hmax r hr
      have hidx_Γ₀ : ∀ j : Fin n, Γ₀ j = Γ ((finRotate n)^[j.val] i_piv) := fun j ↦ by
        dsimp only [Γ₀]; rw [polygon_rotate_iterate_apply]; congr 1
        ext; rw [finRotate_iterate_val_eq_mod, finRotate_iterate_val_eq_mod, add_comm]
      have hΓ₀_0 : Γ₀ ⟨0, by omega⟩ = O := by rw [hidx_Γ₀]; simp [hi_piv_eq]
      let τ₀ : Fin n → ℝ := fun j ↦
        if i_piv.val + j.val < n then τ ((finRotate n)^[j.val] i_piv) - e_piv.val
        else τ ((finRotate n)^[j.val] i_piv) + m - e_piv.val
      have hidx_lt : ∀ j : Fin n, i_piv.val + j.val < n →
          ((finRotate n)^[j.val] i_piv).val = i_piv.val + j.val := fun j h ↦ by
        rw [finRotate_iterate_val_eq_mod, Nat.mod_eq_of_lt h]
      have hidx_ge : ∀ j : Fin n, ¬ i_piv.val + j.val < n →
          ((finRotate n)^[j.val] i_piv).val = i_piv.val + j.val - n := fun j h ↦ by
        rw [finRotate_iterate_val_eq_mod, Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)]
      have hτ₀_mem : ∀ j : Fin n, τ₀ j ∈ Set.Ico (0 : ℝ) m := fun j ↦ by
        dsimp only [τ₀]
        split_ifs with h
        · have hj_ge : i_piv ≤ (finRotate n)^[j.val] i_piv :=
            Fin.le_def.mpr ((hidx_lt j h).symm ▸ Nat.le_add_right i_piv.val j.val)
          have h1 : (e_piv.val : ℝ) ≤ τ ((finRotate n)^[j.val] i_piv) :=
            hτ_ipiv ▸ hτ_mono i_piv _ hj_ge
          have h2 : τ ((finRotate n)^[j.val] i_piv) < m := (hτ_mem _).2
          have he0 : (0 : ℝ) ≤ e_piv.val := Nat.cast_nonneg _
          exact ⟨by linarith, by linarith⟩
        · have hj_lt : (finRotate n)^[j.val] i_piv < i_piv := Fin.lt_def.mpr
            ((hidx_ge j h).symm ▸ Nat.sub_lt_left_of_lt_add (not_lt.mp h)
              (Nat.add_comm n i_piv.val ▸ Nat.add_lt_add_left j.isLt i_piv.val))
          have hne_O : Γ ((finRotate n)^[j.val] i_piv) ≠ O := hi_piv_min _ hj_lt
          have hle : τ ((finRotate n)^[j.val] i_piv) ≤ e_piv.val :=
            hτ_ipiv ▸ hτ_mono _ i_piv hj_lt.le
          have hlt_epiv : τ ((finRotate n)^[j.val] i_piv) < e_piv.val :=
            lt_of_le_of_ne hle fun heq ↦ hne_O (by
              rw [← hτ_param, heq, Polygon.boundaryParam_natCast, he_piv])
          have h1 : (0 : ℝ) ≤ τ ((finRotate n)^[j.val] i_piv) := (hτ_mem _).1
          have he_lt : (e_piv.val : ℝ) < m := by exact_mod_cast e_piv.isLt
          exact ⟨by linarith, by linarith⟩
      have hτ₀_param : ∀ j : Fin n, V'.boundaryParam (τ₀ j) = Γ₀ j := fun j ↦ by
        rw [hV'_param, hidx_Γ₀, ← hτ_param ((finRotate n)^[j.val] i_piv)]
        dsimp only [τ₀]; split_ifs with h
        · congr 1; ring
        · rw [show τ ((finRotate n)^[j.val] i_piv) + m - e_piv.val + e_piv.val =
              τ ((finRotate n)^[j.val] i_piv) + m by ring]
          exact V.periodic_boundaryParam _
      have hτ₀_mono : ∀ p q : Fin n, p ≤ q → τ₀ p ≤ τ₀ q := fun p q hpq ↦ by
        have hpq_v : p.val ≤ q.val := hpq
        dsimp only [τ₀]
        split_ifs with hp hq hq
        · have hle := hτ_mono ((finRotate n)^[p.val] i_piv) ((finRotate n)^[q.val] i_piv)
            (Fin.mk_le_mk.mpr (by rw [hidx_lt p hp, hidx_lt q hq]; omega))
          linarith
        · have h1 : τ ((finRotate n)^[p.val] i_piv) < m := (hτ_mem _).2
          have h2 : (0 : ℝ) ≤ τ ((finRotate n)^[q.val] i_piv) := (hτ_mem _).1
          linarith
        · omega
        · have hle := hτ_mono ((finRotate n)^[p.val] i_piv) ((finRotate n)^[q.val] i_piv)
            (Fin.mk_le_mk.mpr (by rw [hidx_ge p hp, hidx_ge q hq]; omega))
          linarith
      obtain ⟨k, hkn, hk_eq, hk0⟩ := exists_finRotate_offset i_piv r₀
      have hne_piv_r0 : i_piv ≠ r₀ := fun h ↦ hO_ne_r0 (h ▸ hi_piv_eq)
      have hne_piv_r1 : i_piv ≠ finRotate n r₀ := fun h ↦ hO_ne_r1 (h ▸ hi_piv_eq)
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦ hne_piv_r0 (hk0.mp h)
      have hk1_lt : k + 1 < n := by
        refine lt_of_le_of_ne (by omega) fun hlast ↦ hne_piv_r1 ?_
        have hrot : finRotate n r₀ = (finRotate n)^[n] i_piv := by
          rw [← hk_eq, ← Function.iterate_succ_apply' (finRotate n) k i_piv,
            show k.succ = n from hlast]
        rw [hrot]; ext; rw [finRotate_iterate_val_eq_mod, Nat.add_mod_right,
          Nat.mod_eq_of_lt i_piv.isLt]
      have hk_ne_O : Γ₀ ⟨k, hkn⟩ ≠ O := by rw [hidx_Γ₀, hk_eq]; exact hO_ne_r0
      have hk1_ne_O : Γ₀ ⟨k + 1, hk1_lt⟩ ≠ O := by
        rw [hidx_Γ₀, show (finRotate n)^[k + 1] i_piv = finRotate n r₀ by
          rw [Function.iterate_succ_apply', hk_eq]]
        exact hO_ne_r1
      let P_pos : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦
        p.1.val ≤ k ∧ k < p.2.val ∧ Γ₀ p.1 ≠ O ∧ Γ₀ p.2 ≠ O ∧
          0 < EuclideanGeometry.stdPlaneOrientation.areaForm (Γ₀ p.1 - O) (Γ₀ p.2 - O)
      let θ_edge : ℝ := (1 - Γ.edgeLength r₀) / (2 * (1 + ‖Γ₀ ⟨k + 1, hk1_lt⟩ - O‖))
      let θ_ang : ℝ := if hP : P_pos.Nonempty then
        P_pos.inf' hP fun p ↦
          EuclideanGeometry.stdPlaneOrientation.areaForm (Γ₀ p.1 - O) (Γ₀ p.2 - O) /
            (2 * (‖Γ₀ p.1 - O‖ * ‖Γ₀ p.2 - O‖ + 1))
        else Real.pi / 4
      let θ : ℝ := min (Real.pi / 4) (min θ_edge θ_ang)
      have hθ_ang_pos : 0 < θ_ang := by
        dsimp only [θ_ang]; split_ifs with hP
        · rw [Finset.lt_inf'_iff]; intro p hp
          have hp_mem := (Finset.mem_filter.mp hp).2.2.2.2.2
          exact div_pos hp_mem (by positivity)
        · positivity
      have hθ_edge_pos : 0 < θ_edge := by
        dsimp only [θ_edge]
        exact div_pos (by linarith) (by positivity)
      have hθ_pos : 0 < θ := lt_min (by positivity) (lt_min hθ_edge_pos hθ_ang_pos)
      have hθ_lt_pi : θ < Real.pi :=
        (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
      let rotO : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun y ↦ O + rotVec θ (y - O)
      have hrotO_iso : Isometry rotO := isometry_rotateAround O θ
      have hrotO_O : rotO O = O := by dsimp [rotO]; simp [rotVec_def, rot90_def]
      let Γ' : Polygon (EuclideanSpace ℝ (Fin 2)) n :=
        ⟨fun i ↦ if i.val ≤ k then Γ₀ i else rotO (Γ₀ i)⟩
      have hΓ'_edge : IsUnitBoundedEdges Γ' := isUnitBoundedEdges_iff.mpr fun r ↦ by
        rw [Polygon.edgeLength_def]
        rcases lt_trichotomy r.val k with hlt | heq | hgt
        · have hrot : (finRotate n r : ℕ) = r.val + 1 :=
            Fin.coe_finRotate_of_add_one_lt (by omega)
          change dist (if r.val ≤ k then Γ₀ r else rotO (Γ₀ r))
            (if (finRotate n r).val ≤ k then Γ₀ (finRotate n r)
              else rotO (Γ₀ (finRotate n r))) ≤ 1
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h,
            ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, ← Polygon.edgeLength_def]
          exact isUnitBoundedEdges_iff.mp hΓ₀_edge r
        · have hr_eq : r = ⟨k, hkn⟩ := Fin.ext heq
          have hrot : finRotate n r = ⟨k + 1, hk1_lt⟩ :=
            Fin.ext (by rw [Fin.coe_finRotate_of_add_one_lt (by omega), heq])
          change dist (if r.val ≤ k then Γ₀ r else rotO (Γ₀ r))
            (if (finRotate n r).val ≤ k then Γ₀ (finRotate n r)
              else rotO (Γ₀ (finRotate n r))) ≤ 1
          rw [ite_eq_left_iff.mpr fun h ↦ absurd heq.le h,
            ite_eq_right_iff.mpr fun h ↦ absurd (by rw [hrot] at h; exact h) (by simp), hrot, hr_eq]
          have htri := dist_triangle (Γ₀ ⟨k, hkn⟩) (Γ₀ ⟨k + 1, hk1_lt⟩)
            (rotO (Γ₀ ⟨k + 1, hk1_lt⟩))
          have hshift : dist (Γ₀ ⟨k + 1, hk1_lt⟩) (rotO (Γ₀ ⟨k + 1, hk1_lt⟩)) ≤
              θ * ‖Γ₀ ⟨k + 1, hk1_lt⟩ - O‖ := by
            rw [dist_comm, dist_eq_norm]
            dsimp only [rotO]
            rw [show O + rotVec θ (Γ₀ ⟨k + 1, hk1_lt⟩ - O) - Γ₀ ⟨k + 1, hk1_lt⟩ =
              rotVec θ (Γ₀ ⟨k + 1, hk1_lt⟩ - O) - (Γ₀ ⟨k + 1, hk1_lt⟩ - O) by abel]
            exact (norm_rotVec_sub θ _).trans_eq (by rw [abs_of_pos hθ_pos])
          have hlen_k : dist (Γ₀ ⟨k, hkn⟩) (Γ₀ ⟨k + 1, hk1_lt⟩) = Γ.edgeLength r₀ := by
            rw [hidx_Γ₀, hidx_Γ₀, hk_eq, Function.iterate_succ_apply', hk_eq,
              ← Polygon.edgeLength_def]
          have hM_pos : 0 < 1 + ‖Γ₀ ⟨k + 1, hk1_lt⟩ - O‖ := by positivity
          have hbound : θ * ‖Γ₀ ⟨k + 1, hk1_lt⟩ - O‖ ≤ (1 - Γ.edgeLength r₀) / 2 := by
            calc
              θ * ‖Γ₀ ⟨k + 1, hk1_lt⟩ - O‖ ≤ θ * (1 + ‖Γ₀ ⟨k + 1, hk1_lt⟩ - O‖) :=
                mul_le_mul_of_nonneg_left (by linarith) hθ_pos.le
              _ ≤ θ_edge * (1 + ‖Γ₀ ⟨k + 1, hk1_lt⟩ - O‖) :=
                mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hM_pos.le
              _ = (1 - Γ.edgeLength r₀) / 2 := by
                dsimp only [θ_edge]; field_simp [hM_pos.ne']
          linarith
        · rcases eq_or_lt_of_le (show r.val + 1 ≤ n from r.isLt) with hlast | hlt
          · have hrot : finRotate n r = ⟨0, by omega⟩ :=
              Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; simp [hlast])
            change dist (if r.val ≤ k then Γ₀ r else rotO (Γ₀ r))
              (if (finRotate n r).val ≤ k then Γ₀ (finRotate n r)
                else rotO (Γ₀ (finRotate n r))) ≤ 1
            rw [ite_eq_right_iff.mpr fun h ↦ by omega, hrot,
              ite_eq_left_iff.mpr fun h ↦ absurd (Nat.zero_le k) h, hΓ₀_0,
              ← hrotO_O, hrotO_iso.dist_eq, ← hΓ₀_0, ← hrot, ← Polygon.edgeLength_def]
            exact isUnitBoundedEdges_iff.mp hΓ₀_edge r
          · have hrot : (finRotate n r : ℕ) = r.val + 1 :=
              Fin.coe_finRotate_of_add_one_lt hlt
            change dist (if r.val ≤ k then Γ₀ r else rotO (Γ₀ r))
              (if (finRotate n r).val ≤ k then Γ₀ (finRotate n r)
                else rotO (Γ₀ (finRotate n r))) ≤ 1
            rw [ite_eq_right_iff.mpr fun h ↦ by omega,
              ite_eq_right_iff.mpr fun h ↦ by omega, hrotO_iso.dist_eq, ← Polygon.edgeLength_def]
            exact isUnitBoundedEdges_iff.mp hΓ₀_edge r
      have hpair_diff : ∀ i j : Fin n, i.val ≤ k → k < j.val →
          dist (Γ₀ i) (Γ₀ j) ≤ dist (Γ' i) (Γ' j) ∧
            (Γ₀ i ≠ O → Γ₀ j ≠ O → dist (Γ₀ i) (Γ₀ j) < dist (Γ' i) (Γ' j)) := fun i j hi hj ↦ by
        have hΓ'i : Γ' i = Γ₀ i := ite_eq_left_iff.mpr fun h ↦ absurd hi h
        have hΓ'j : Γ' j = rotO (Γ₀ j) := ite_eq_right_iff.mpr fun h ↦ absurd hj (not_lt.mpr h)
        rw [hΓ'i, hΓ'j]
        have hlt_dist : Γ₀ i ≠ O → Γ₀ j ≠ O → dist (Γ₀ i) (Γ₀ j) < dist (Γ₀ i) (rotO (Γ₀ j)) :=
          fun hiO hjO ↦ by
            have hτ_i_pos : 0 < τ₀ i := lt_of_le_of_ne (hτ₀_mem i).1 fun h0 ↦ hiO (by
              rw [← hτ₀_param i, ← h0,
                show (0 : ℝ) = ((⟨0, by omega⟩ : Fin m) : ℕ) by simp,
                Polygon.boundaryParam_natCast, hV'0])
            have hray := boundaryParam_ray_pos hV' hτ_i_pos
              (hτ₀_mono i j (Fin.mk_le_mk.mpr (by omega))) (hτ₀_mem j).2
              (by rw [hτ₀_param, hV'0]; exact sub_ne_zero.mpr hiO)
            rw [hτ₀_param i, hτ₀_param j, hV'0] at hray
            let u_vec := Γ₀ i - O; let v_vec := Γ₀ j - O
            have hsq_eq : dist (Γ₀ i) (rotO (Γ₀ j)) ^ 2 - dist (Γ₀ i) (Γ₀ j) ^ 2 =
                4 * Real.sin (θ / 2) * (Real.sin (θ / 2) * ⟪u_vec, v_vec⟫ +
                  Real.cos (θ / 2) *
                    EuclideanGeometry.stdPlaneOrientation.areaForm u_vec v_vec) := by
              rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (Γ₀ i), norm_sub_rev (Γ₀ i)]
              dsimp only [rotO]
              rw [show (O + rotVec θ (Γ₀ j - O)) - Γ₀ i = rotVec θ v_vec - u_vec by
                    dsimp [u_vec, v_vec]; abel,
                  norm_sub_rev (rotVec θ v_vec) u_vec,
                  show Γ₀ j - Γ₀ i = v_vec - u_vec by dsimp [u_vec, v_vec]; abel,
                  norm_sub_rev v_vec u_vec, norm_sub_rotVec_sq_sub]
            have hsin_pos : 0 < Real.sin (θ / 2) :=
              Real.sin_pos_of_pos_of_lt_pi (half_pos hθ_pos) (by linarith)
            have hcos_gt : 1 / 2 < Real.cos (θ / 2) := by
              have hlt_pi3 : θ / 2 < Real.pi / 3 := by
                have := min_le_left (Real.pi / 4) (min θ_edge θ_ang)
                linarith [Real.pi_pos]
              have := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)
                (Set.mem_Icc.mpr ⟨by positivity, by linarith [Real.pi_pos]⟩) hlt_pi3
              simpa [Real.cos_pi_div_three] using this
            have hinc_pos : 0 < Real.sin (θ / 2) * ⟪u_vec, v_vec⟫ +
                Real.cos (θ / 2) * EuclideanGeometry.stdPlaneOrientation.areaForm u_vec v_vec := by
              rcases eq_or_lt_of_le hray.1 with ha0 | ha_pos
              · rw [← ha0, mul_zero, add_zero]
                exact mul_pos hsin_pos (hray.2 ha0.symm)
              · have hp_mem : (i, j) ∈ P_pos := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hi, hj, hiO, hjO, ha_pos⟩
                have hP_ne : P_pos.Nonempty := ⟨(i, j), hp_mem⟩
                have hθ_le : θ ≤ EuclideanGeometry.stdPlaneOrientation.areaForm u_vec v_vec /
                    (2 * (‖u_vec‖ * ‖v_vec‖ + 1)) := by
                  calc
                    θ ≤ θ_ang := (min_le_right _ _).trans (min_le_right _ _)
                    _ ≤ _ := by
                      simp only [θ_ang, hP_ne, ↓reduceDIte]
                      exact Finset.inf'_le _ hp_mem
                have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := by
                  have := Real.abs_sin_le_abs (x := θ / 2)
                  rw [abs_of_pos hsin_pos, abs_of_pos (half_pos hθ_pos)] at this; exact this
                have hcs : |⟪u_vec, v_vec⟫| ≤ ‖u_vec‖ * ‖v_vec‖ := abs_real_inner_le_norm _ _
                have hdenom_pos : 0 < 2 * (‖u_vec‖ * ‖v_vec‖ + 1) := by positivity
                have h1 : |Real.sin (θ / 2) * ⟪u_vec, v_vec⟫| ≤
                    (θ / 2) * (‖u_vec‖ * ‖v_vec‖ + 1) := by
                  rw [abs_mul, abs_of_pos hsin_pos]
                  exact mul_le_mul hsin_le (hcs.trans (by linarith)) (abs_nonneg _) (by positivity)
                have h2 : (θ / 2) * (‖u_vec‖ * ‖v_vec‖ + 1) ≤
                    EuclideanGeometry.stdPlaneOrientation.areaForm u_vec v_vec / 4 := by
                  calc
                    (θ / 2) * (‖u_vec‖ * ‖v_vec‖ + 1)
                        ≤ (EuclideanGeometry.stdPlaneOrientation.areaForm u_vec v_vec /
                            (2 * (‖u_vec‖ * ‖v_vec‖ + 1)) / 2) * (‖u_vec‖ * ‖v_vec‖ + 1) :=
                          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hθ_le zero_le_two)
                            (by positivity)
                    _ = EuclideanGeometry.stdPlaneOrientation.areaForm u_vec v_vec / 4 := by
                      field_simp [hdenom_pos.ne']; ring
                have hneg_bound :
                    -(EuclideanGeometry.stdPlaneOrientation.areaForm u_vec v_vec / 4) ≤
                    Real.sin (θ / 2) * ⟪u_vec, v_vec⟫ := by
                  linarith [(abs_le.mp (h1.trans h2)).1]
                nlinarith
            have hsq_lt : dist (Γ₀ i) (Γ₀ j) ^ 2 < dist (Γ₀ i) (rotO (Γ₀ j)) ^ 2 := by
              have : 0 < 4 * Real.sin (θ / 2) * (Real.sin (θ / 2) * ⟪u_vec, v_vec⟫ +
                  Real.cos (θ / 2) * EuclideanGeometry.stdPlaneOrientation.areaForm u_vec v_vec) :=
                mul_pos (mul_pos (by norm_num) hsin_pos) hinc_pos
              linarith
            simpa only [Real.sqrt_sq dist_nonneg] using Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
        refine ⟨?_, hlt_dist⟩
        by_cases hiO : Γ₀ i = O
        · rw [hiO, ← hrotO_O, hrotO_iso.dist_eq, hrotO_O]
        by_cases hjO : Γ₀ j = O
        · rw [hjO, hrotO_O]
        exact (hlt_dist hiO hjO).le
      have hlt_ener := pairEnergyWithBot_lt_of_dist_le_and_lt hf (hΓ₀_energy.symm ▸ hne_bot)
        (fun p q hpq ↦ by
          by_cases hp : p.val ≤ k <;> by_cases hq' : k < q.val
          · exact (hpair_diff p q hp hq').1
          · have hq_le : q.val ≤ k := not_lt.mp hq'
            have hΓ'p : Γ' p = Γ₀ p := ite_eq_left_iff.mpr fun h ↦ absurd hp h
            have hΓ'q : Γ' q = Γ₀ q := ite_eq_left_iff.mpr fun h ↦ absurd hq_le h
            rw [hΓ'p, hΓ'q]
          · have hp_gt : k < p.val := not_le.mp hp
            have hΓ'p : Γ' p = rotO (Γ₀ p) :=
              ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hp_gt)
            have hΓ'q : Γ' q = rotO (Γ₀ q) :=
              ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hq')
            rw [hΓ'p, hΓ'q, hrotO_iso.dist_eq]
          · exfalso; have := Fin.lt_def.mp hpq; omega)
        ⟨⟨k, hkn⟩, ⟨k + 1, hk1_lt⟩, Fin.mk_lt_mk.mpr (Nat.lt_succ_self k),
          (hpair_diff ⟨k, hkn⟩ ⟨k + 1, hk1_lt⟩ le_rfl (Nat.lt_succ_self k)).2
            hk_ne_O hk1_ne_O⟩
      exact (hΓ₀_max Γ' hΓ'_edge).not_gt hlt_ener
  have hΓ_inj : Function.Injective Γ := by
    intro p q hpq
    wlog hpq_le : p.val ≤ q.val generalizing p q
    · exact (this hpq.symm (le_of_not_ge hpq_le)).symm
    rcases eq_or_lt_of_le hpq_le with hval_eq | hval_lt
    · exact Fin.ext hval_eq
    · exfalso
      have hτ_eq : τ p = τ q := hV.isSimple.injOn_boundaryParam (hτ_mem p) (hτ_mem q)
        ((hτ_param p).trans (hpq.trans (hτ_param q).symm))
      have hp1_lt : p.val + 1 < n := by omega
      have hrot_p : finRotate n p = ⟨p.val + 1, hp1_lt⟩ :=
        Fin.ext (Fin.coe_finRotate_of_add_one_lt hp1_lt)
      have h1 : τ p ≤ τ (finRotate n p) :=
        hτ_mono p (finRotate n p) (by rw [hrot_p]; exact Nat.le_succ _)
      have h2 : τ (finRotate n p) ≤ τ q :=
        hτ_mono (finRotate n p) q (by rw [hrot_p]; exact hval_lt)
      have hτ_p_eq : τ (finRotate n p) = τ p := by linarith
      have hΓ_eq : Γ p = Γ (finRotate n p) := by
        rw [← hτ_param p, ← hτ_param (finRotate n p), hτ_p_eq]
      have hedge1 := isUnitEdges_iff.mp hΓ_unit p
      rw [Polygon.edgeLength_def, hΓ_eq, dist_self] at hedge1
      norm_num at hedge1
  have hΓ_weak : Γ.IsWeaklyPosConvex EuclideanGeometry.stdPlaneOrientation := by
    rw [Polygon.isWeaklyPosConvex_iff]
    refine ⟨fun i ↦ fun h ↦ ?_, fun i k ↦ ?_⟩
    · have hedge1 := isUnitEdges_iff.mp hΓ_unit i
      rw [Polygon.edgeLength_def, h, dist_self] at hedge1; norm_num at hedge1
    · have hne_edge : Γ i ≠ Γ (finRotate n i) := fun h ↦ by
        have hedge1 := isUnitEdges_iff.mp hΓ_unit i
        rw [Polygon.edgeLength_def, h, dist_self] at hedge1; norm_num at hedge1
      obtain ⟨e, s₁, s₂, _, hs12, _, hi_eq, hfi_eq, _⟩ :=
        boundary_sorted_common_edge hn hV hV_mem hτ_mem hτ_param hτ_mono i hne_edge
      rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub]
      have hevec : Γ (finRotate n i) - Γ i = (s₂ - s₁) • V.edgeVec e := by
        rw [hi_eq, hfi_eq]
        simp only [Polygon.edgePath, AffineMap.lineMap_apply_module]
        rw [Polygon.edgeVec_def, vsub_eq_sub]
        module
      have hbase : Γ i - V e = s₁ • V.edgeVec e := by
        rw [hi_eq]
        dsimp only [Polygon.edgePath]
        rw [AffineMap.lineMap_apply_module, Polygon.edgeVec_def, vsub_eq_sub]
        module
      have hsplit : Γ k - Γ i = (Γ k - V e) - s₁ • V.edgeVec e := by
        rw [← hbase]; abel
      have harea : EuclideanGeometry.stdPlaneOrientation.areaForm
            (Γ (finRotate n i) - Γ i) (Γ k - Γ i) =
          (s₂ - s₁) * EuclideanGeometry.stdPlaneOrientation.areaForm (V.edgeVec e) (Γ k - V e) := by
        rw [hevec, hsplit]
        simp only [map_smul, map_sub, LinearMap.smul_apply, smul_eq_mul,
          EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self, mul_zero, sub_zero]
        ring
      rw [harea]
      have hk_mem : Γ k ∈ V.hull ℝ := by
        rw [hV_hull, Polygon.hull_def, Polygon.vertexSet_def]
        exact subset_convexHull ℝ _ ⟨k, rfl⟩
      have hhp := Set.mem_iInter.mp
        (Polygon.hull_subset_iInter_closedEdgeHalfPlane hV.isWeaklyPosConvex hk_mem) e
      rw [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub] at hhp
      exact mul_nonneg (sub_nonneg.mpr hs12.le) hhp
  have hΓ_hull : Γ.hull ℝ = V.hull ℝ := by
    refine le_antisymm ?_ ?_
    · rw [hV_hull]
    · rw [Polygon.hull_def, Polygon.vertexSet_def]
      refine convexHull_mono fun x hx ↦ ?_
      obtain ⟨e, rfl⟩ := hx
      exact hV_mem e
  have hΓ_int : (interior (Γ.hull ℝ)).Nonempty := by
    rw [hΓ_hull]
    exact ⟨_, hV.centroid_mem_interior_hull⟩
  refine ⟨hΓ_unit, ?_⟩
  rw [isPlanarConvexPolygon_iff]
  exact Or.inl ⟨Or.inl hΓ_weak, hΓ_inj, hΓ_int⟩

/-- Boundary-permuted nondegenerate planar hinge theorem: any planar maximizer `q` (`2 ≤ n`,
`StrictMonoOn f (Set.Ioi 0)`) with nonempty interior convex hull admits a permutation
`σ : Fin n ≃ Fin n` such that `⟨q ∘ σ⟩` is a planar convex `n`-gon with all edges of length `1`. -/
theorem nondegenerate_convex_unitEdges_of_isMax {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Ioi 0))
    {q : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hq : IsUnitBoundedEdges q)
    (hmax : ∀ r : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f q)
    (hInt : (interior (q.hull ℝ)).Nonempty) :
    ∃ σ : Fin n ≃ Fin n,
      IsPlanarConvexPolygon (⟨q ∘ σ⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) n) ∧
      IsUnitEdges (⟨q ∘ σ⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) n) := by
  obtain ⟨σ, m, _, V, τ, hV, hV_hull, hV_mem, hτ_mem, hτ_param, hτ_mono, hΓ_edge⟩ :=
    nondegenerate_boundary_order_unitBounded hn hf hq hmax hInt
  let Γ : Polygon (EuclideanSpace ℝ (Fin 2)) n := ⟨q ∘ σ⟩
  have hV_hull_Γ : V.hull ℝ = Γ.hull ℝ := by
    rw [hV_hull, Polygon.hull_def, Polygon.hull_def, Polygon.vertexSet_def, Polygon.vertexSet_def]
    congr 1
    exact (σ.surjective.range_comp q).symm
  have hΓ_max : ∀ r : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f Γ := fun r hr ↦ by
    have he : pairEnergyWithBot f Γ = pairEnergyWithBot f q :=
      pairEnergyWithBot_comp_equiv f q σ
    exact he ▸ hmax r hr
  have ⟨hΓ_unit, hΓ_conv⟩ := nondegenerate_isUnitEdges_of_isMax (Γ := Γ) hn hf hV hV_hull_Γ
    hV_mem hτ_mem hτ_param hτ_mono hΓ_edge hΓ_max
  exact ⟨σ, hΓ_conv, hΓ_unit⟩

end NondegenerateHinge

end Papers.arxiv_2306_10488
