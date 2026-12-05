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

public import Papers.arxiv_2306_10488.CollinearOrder

/-!
# Collinear Hinge-Rotation Edge-Length Rigidity

Formalization of the hinge-rotation edge-length rigidity theorem (`collinear_isUnitEdges_of_isMax`)
in the degenerate collinear case of Proposition `\label{convex2}` Part (iv) from Shiu-Yuen Cheng and
Zhongzi Wang, *Distributions of points on non-extensible closed curves in $\mathbb{R}^3$ realizing
maximum energies* (`arXiv:2306.10488`). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.10488».collinear_isUnitEdges_of_isMax`: any `2 ≤ n` maximizer `Γ`
  satisfying `IsCollinearConvex Γ` and `IsUnitBoundedEdges Γ` has all edges of length `1`.

## Source correspondence

* Section 3 (`Cheng-Wang_4.tex`, lines 535–547): hinge rotation around an extreme endpoint in the
  degenerate collinear case.

-/

public section

open Filter Module Set
open scoped BigOperators Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2306_10488

section CollinearHinge

/-- Hinge-rotation edge-length rigidity in the degenerate collinear case: any maximizer `Γ`
(`2 ≤ n`, `StrictMonoOn f (Set.Ioi 0)`) satisfying `IsCollinearConvex Γ` and `IsUnitBoundedEdges Γ`
must have all edges of length `1`. -/
theorem collinear_isUnitEdges_of_isMax {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Ioi 0))
    {Γ : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hc : IsCollinearConvex Γ)
    (hu : IsUnitBoundedEdges Γ)
    (hmax : ∀ r : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsUnitBoundedEdges r →
      pairEnergyWithBot f r ≤ pairEnergyWithBot f Γ) :
    IsUnitEdges Γ := by
  by_contra hnot
  rw [isUnitEdges_iff] at hnot
  push Not at hnot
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
          rw [Polygon.edgeLength_def, dist_comm, dist_eq_zero] at hz
          exact hz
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
        s * Γ.edgeLength r ≤ s * M := mul_le_mul_of_nonneg_left (hr_max r (Finset.mem_univ _))
          (by linarith)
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
  · push Not at hall_lt
    obtain ⟨r₁, hr₁_ge⟩ := hall_lt
    have hr₁_eq : Γ.edgeLength r₁ = 1 := le_antisymm (isUnitBoundedEdges_iff.mp hu r₁) hr₁_ge
    rw [isCollinearConvex_iff] at hc
    obtain ⟨c, u, a, L, hu_norm, hLn, hline, hinc, hdec⟩ := hc
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    let x : Fin n → ℝ := fun i ↦ ⟪Γ i - c, u⟫
    have hΓ_eq : ∀ i : Fin n, Γ i = c + x i • u := fun i ↦ by
      obtain ⟨t, ht⟩ := hline i
      have hxt : x i = t := by
        dsimp only [x]; rw [ht, add_sub_cancel_left, inner_smul_left, starRingEnd_apply,
          star_trivial, huu, mul_one]
      rw [hxt, ht]
    have hx_dist : ∀ i j : Fin n, dist (Γ i) (Γ j) = |x i - x j| := fun i j ↦ by
      rw [hΓ_eq i, hΓ_eq j, dist_eq_norm,
        show (c + x i • u) - (c + x j • u) = (x i - x j) • u by module,
        norm_smul, hu_norm, mul_one, Real.norm_eq_abs]
    by_cases hboth : ∃ i : Fin n,
        Γ.edgeLength ((finRotate n).symm i) < 1 ∧ Γ.edgeLength i < 1
    · obtain ⟨i₀, hi₀_prev, hi₀_next⟩ := hboth
      let m := max (Γ.edgeLength ((finRotate n).symm i₀)) (Γ.edgeLength i₀)
      have hm_lt : m < 1 := max_lt hi₀_prev hi₀_next
      have hm_nn : 0 ≤ m := le_max_of_le_right (Γ.edgeLength_nonneg i₀)
      let ε : ℝ := Real.sqrt (1 - m ^ 2)
      have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by nlinarith)
      let Γ' : Polygon (EuclideanSpace ℝ (Fin 2)) n :=
        ⟨fun i ↦ if i = i₀ then Γ i₀ + ε • rot90 u else Γ i⟩
      have hΓ'_i₀ : Γ' i₀ = Γ i₀ + ε • rot90 u := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      have hΓ'_ne : ∀ j : Fin n, j ≠ i₀ → Γ' j = Γ j := fun j hj ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h hj
      have hpyth : ∀ j : Fin n, j ≠ i₀ →
          dist (Γ' i₀) (Γ' j) ^ 2 = dist (Γ i₀) (Γ j) ^ 2 + ε ^ 2 := fun j hj ↦ by
        rw [hΓ'_i₀, hΓ'_ne j hj]
        rw [dist_eq_norm, dist_eq_norm,
          show Γ i₀ + ε • rot90 u - Γ j = (Γ i₀ - Γ j) + ε • rot90 u by abel,
          norm_add_sq_real, norm_smul, rot90_norm, hu_norm, mul_one, Real.norm_eq_abs,
          abs_of_pos hε_pos, hΓ_eq i₀, hΓ_eq j,
          show (c + x i₀ • u) - (c + x j • u) = (x i₀ - x j) • u by module,
          inner_smul_left, inner_smul_right, inner_rot90,
          EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self]
        simp [sq]
      have hΓ'_edge : IsUnitBoundedEdges Γ' := isUnitBoundedEdges_iff.mpr fun r ↦ by
        rw [Polygon.edgeLength_def]
        by_cases hri : r = i₀
        · have hfn : finRotate n r ≠ r := fun h ↦ by
            have := congrArg Fin.val h
            rw [Fin.coe_finRotate_eq_ite] at this
            split_ifs at this <;> omega
          have hsq : dist (Γ' r) (Γ' (finRotate n r)) ^ 2 ≤ 1 ^ 2 := by
            rw [hri] at hfn ⊢
            rw [hpyth (finRotate n i₀) hfn, ← Polygon.edgeLength_def,
              show ε ^ 2 = 1 - m ^ 2 from Real.sq_sqrt (by nlinarith)]
            have hm1 : Γ.edgeLength i₀ ≤ m := le_max_right _ _
            nlinarith [Γ.edgeLength_nonneg i₀]
          nlinarith [dist_nonneg (x := Γ' r) (y := Γ' (finRotate n r))]
        · by_cases hrn : finRotate n r = i₀
          · have hsq : dist (Γ' r) (Γ' (finRotate n r)) ^ 2 ≤ 1 ^ 2 := by
              rw [hrn, dist_comm, hpyth r hri, dist_comm, ← hrn, ← Polygon.edgeLength_def,
                show r = (finRotate n).symm i₀ from hrn ▸ ((finRotate n).symm_apply_apply r).symm,
                show ε ^ 2 = 1 - m ^ 2 from Real.sq_sqrt (by nlinarith)]
              have hm1 : Γ.edgeLength ((finRotate n).symm i₀) ≤ m := le_max_left _ _
              nlinarith [Γ.edgeLength_nonneg ((finRotate n).symm i₀)]
            nlinarith [dist_nonneg (x := Γ' r) (y := Γ' (finRotate n r))]
          · rw [hΓ'_ne r hri, hΓ'_ne (finRotate n r) hrn, ← Polygon.edgeLength_def]
            exact isUnitBoundedEdges_iff.mp hu r
      have hlt_pair : ∃ p q : Fin n, p < q ∧ dist (Γ p) (Γ q) < dist (Γ' p) (Γ' q) := by
        let j₀ : Fin n := if i₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hj₀_ne : j₀ ≠ i₀ := by
          dsimp only [j₀]; split_ifs with h
          · simp [Fin.ext_iff, h]
          · simp [Fin.ext_iff, Ne.symm h]
        have hlt_i : dist (Γ i₀) (Γ j₀) < dist (Γ' i₀) (Γ' j₀) := by
          have hsq : dist (Γ i₀) (Γ j₀) ^ 2 < dist (Γ' i₀) (Γ' j₀) ^ 2 := by
            rw [hpyth j₀ hj₀_ne]; nlinarith [sq_pos_of_pos hε_pos]
          nlinarith [dist_nonneg (x := Γ i₀) (y := Γ j₀),
            dist_nonneg (x := Γ' i₀) (y := Γ' j₀)]
        rcases lt_or_gt_of_ne hj₀_ne.symm with h1 | h2
        · exact ⟨i₀, j₀, h1, hlt_i⟩
        · exact ⟨j₀, i₀, h2, by simpa [dist_comm] using hlt_i⟩
      have hgt := pairEnergyWithBot_lt_of_dist_le_and_lt hf hne_bot
        (fun p q hpq ↦ by
          by_cases hpi : p = i₀
          · have hq_ne : q ≠ i₀ := hpi ▸ hpq.ne'
            have hsq : dist (Γ p) (Γ q) ^ 2 ≤ dist (Γ' p) (Γ' q) ^ 2 := by
              rw [hpi, hpyth q hq_ne]; nlinarith [sq_nonneg ε]
            nlinarith [dist_nonneg (x := Γ p) (y := Γ q), dist_nonneg (x := Γ' p) (y := Γ' q)]
          · by_cases hqi : q = i₀
            · have hp_ne : p ≠ i₀ := hqi ▸ hpq.ne
              have hsq : dist (Γ p) (Γ q) ^ 2 ≤ dist (Γ' p) (Γ' q) ^ 2 := by
                rw [hqi, dist_comm (Γ' p), hpyth p hp_ne, dist_comm (Γ p)]; nlinarith [sq_nonneg ε]
              nlinarith [dist_nonneg (x := Γ p) (y := Γ q),
                dist_nonneg (x := Γ' p) (y := Γ' q)]
            · rw [hΓ'_ne p hpi, hΓ'_ne q hqi])
        hlt_pair
      exact (hmax Γ' hΓ'_edge).not_gt hgt
    · push Not at hboth
      have hadj_prev : Γ.edgeLength ((finRotate n).symm r₀) = 1 :=
        le_antisymm (isUnitBoundedEdges_iff.mp hu _)
          (by_contra fun hlt ↦ hr₀_lt.not_ge (hboth r₀ (not_le.mp hlt)))
      have hadj_next : Γ.edgeLength (finRotate n r₀) = 1 :=
        le_antisymm (isUnitBoundedEdges_iff.mp hu _)
          (hboth (finRotate n r₀) (by rwa [(finRotate n).symm_apply_apply]))
      have hn3 : 3 ≤ n := by
        by_contra hlt2
        have hn2 : n = 2 := by omega
        have heq2 : (finRotate n).symm r₀ = finRotate n r₀ := by
          subst hn2
          fin_cases r₀ <;> rfl
        have hlen_sym : Γ.edgeLength ((finRotate n).symm r₀) = Γ.edgeLength r₀ := by
          rw [Polygon.edgeLength_def, Polygon.edgeLength_def, (finRotate n).apply_symm_apply,
            heq2, dist_comm]
        linarith
      let b_end : Fin n := (finRotate n)^[L] a
      have hx_bounds : ∀ i : Fin n, x a ≤ x i ∧ x i ≤ x b_end := fun i ↦ by
        obtain ⟨d, hdn, hd_eq, _⟩ := exists_finRotate_offset a i
        rw [← hd_eq]
        rcases le_or_gt d L with hdL | hdL
        · exact ⟨hinc 0 d (Nat.zero_le d) hdL, hinc d L hdL le_rfl⟩
        · have hrot_n : (finRotate n)^[n] a = a := by
            ext; rw [finRotate_iterate_val_eq_mod, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
          have h1 := hdec d n hdL.le hdn.le le_rfl
          rw [hrot_n] at h1
          exact ⟨h1, hdec L d le_rfl hdL.le hdn.le⟩
      have hx_gap : 1 ≤ x b_end - x a := by
        have h1 := (hx_bounds r₁).1; have h2 := (hx_bounds r₁).2
        have h3 := (hx_bounds (finRotate n r₁)).1; have h4 := (hx_bounds (finRotate n r₁)).2
        rw [Polygon.edgeLength_def, hx_dist] at hr₁_eq
        rcases abs_cases (x r₁ - x (finRotate n r₁)) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> linarith
      have hab_ne_edge : ¬ ({r₀, finRotate n r₀} : Set (Fin n)) = {a, b_end} := by
        intro heq
        have hmem_a : a ∈ ({r₀, finRotate n r₀} : Set (Fin n)) := heq ▸ Set.mem_insert _ _
        have hmem_b : b_end ∈ ({r₀, finRotate n r₀} : Set (Fin n)) :=
          heq ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
        have hd_lt : dist (Γ a) (Γ b_end) < 1 := by
          rcases hmem_a with ha_r0 | ha_r1 <;> rcases hmem_b with hb_r0 | hb_r1
          · rw [ha_r0, hb_r0, dist_self]; exact zero_lt_one
          · rw [ha_r0, hb_r1, ← Polygon.edgeLength_def]; exact hr₀_lt
          · rw [ha_r1, hb_r0, dist_comm, ← Polygon.edgeLength_def]; exact hr₀_lt
          · rw [ha_r1, hb_r1, dist_self]; exact zero_lt_one
        rw [hx_dist, abs_of_neg (by linarith)] at hd_lt
        linarith
      obtain ⟨p_piv, hp_ab, hp_not⟩ :
          ∃ p_piv : Fin n, (p_piv = a ∨ p_piv = b_end) ∧
            p_piv ≠ r₀ ∧ p_piv ≠ finRotate n r₀ := by
        by_cases ha_not : a ≠ r₀ ∧ a ≠ finRotate n r₀
        · exact ⟨a, Or.inl rfl, ha_not.1, ha_not.2⟩
        · by_cases hb_not : b_end ≠ r₀ ∧ b_end ≠ finRotate n r₀
          · exact ⟨b_end, Or.inr rfl, hb_not.1, hb_not.2⟩
          · exfalso; apply hab_ne_edge
            have ha_in : a = r₀ ∨ a = finRotate n r₀ := by tauto
            have hb_in : b_end = r₀ ∨ b_end = finRotate n r₀ := by tauto
            have hab_ne : a ≠ b_end := fun h ↦ by rw [h] at hx_gap; linarith
            rcases ha_in with ha_eq | ha_eq <;> rcases hb_in with hb_eq | hb_eq
            · exact absurd (ha_eq.trans hb_eq.symm) hab_ne
            · rw [ha_eq, hb_eq]
            · ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ha_eq, hb_eq]; tauto
            · exact absurd (ha_eq.trans hb_eq.symm) hab_ne
      let Γ₀ : Polygon (EuclideanSpace ℝ (Fin 2)) n := Polygon.rotate^[p_piv.val] Γ
      have hΓ₀_edge : IsUnitBoundedEdges Γ₀ := isUnitBoundedEdges_rotate_iterate hu p_piv.val
      have hΓ₀_energy : pairEnergyWithBot f Γ₀ = pairEnergyWithBot f Γ :=
        pairEnergyWithBot_rotate_iterate f Γ p_piv.val
      have hΓ₀_max : ∀ r : Polygon (EuclideanSpace ℝ (Fin 2)) n, IsUnitBoundedEdges r →
          pairEnergyWithBot f r ≤ pairEnergyWithBot f Γ₀ := fun r hr ↦ hΓ₀_energy ▸ hmax r hr
      obtain ⟨k, hkn, hk_eq, hk0⟩ := exists_finRotate_offset p_piv r₀
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦ hp_not.1 (hk0.mp h)
      have hk1_lt : k + 1 < n := by
        refine lt_of_le_of_ne (by omega) fun hlast ↦ hp_not.2 ?_
        have hrot : finRotate n r₀ = (finRotate n)^[n] p_piv := by
          rw [← hk_eq, ← Function.iterate_succ_apply' (finRotate n) k p_piv,
            show k.succ = n from hlast]
        rw [hrot]; ext; rw [finRotate_iterate_val_eq_mod, Nat.add_mod_right,
          Nat.mod_eq_of_lt p_piv.isLt]
      have hidx_Γ₀ : ∀ j : Fin n, Γ₀ j = Γ ((finRotate n)^[j.val] p_piv) := fun j ↦ by
        dsimp only [Γ₀]; rw [polygon_rotate_iterate_apply]; congr 1
        ext; rw [finRotate_iterate_val_eq_mod, finRotate_iterate_val_eq_mod, add_comm]
      let O := Γ₀ ⟨0, by omega⟩
      have hO_eq : O = Γ p_piv := by dsimp only [O]; rw [hidx_Γ₀]; simp
      have hx_piv_end : ∀ j : Fin n, Γ j ≠ O →
          if p_piv = a then 0 < x j - x a else 0 < x b_end - x j := fun j hj ↦ by
        rcases hp_ab with hp_a | hp_b
        · have hite : (if p_piv = a then 0 < x j - x a else 0 < x b_end - x j) =
              (0 < x j - x a) := by simp [hp_a]
          rw [hite]
          refine lt_of_le_of_ne (by linarith [(hx_bounds j).1]) fun h0 ↦ hj ?_
          rw [hO_eq, hp_a, hΓ_eq j, hΓ_eq a, show x j = x a by linarith]
        · have hne_ba : b_end ≠ a := fun h ↦ by rw [h] at hx_gap; linarith
          have hite : (if p_piv = a then 0 < x j - x a else 0 < x b_end - x j) =
              (0 < x b_end - x j) := by simp [hp_b, hne_ba]
          rw [hite]
          refine lt_of_le_of_ne (by linarith [(hx_bounds j).2]) fun h0 ↦ hj ?_
          rw [hO_eq, hp_b, hΓ_eq j, hΓ_eq b_end, show x j = x b_end by linarith]
      have hr0_not_O : Γ r₀ ≠ O := fun heq ↦ by
        obtain ⟨d, hdn, hd_eq, _⟩ := exists_finRotate_offset a r₀
        have hx_eq_piv : x r₀ = x p_piv := by
          have := congrArg (fun v ↦ ⟪v - c, u⟫) (heq.trans hO_eq)
          simpa only [x] using this
        have hrot_n : (finRotate n)^[n] a = a := by
          ext; rw [finRotate_iterate_val_eq_mod, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
        have hprev_eq : ∀ {m : ℕ}, 0 < m → (finRotate n)^[m] a = r₀ →
            (finRotate n).symm r₀ = (finRotate n)^[m - 1] a := fun {m} hm hma ↦ by
          rw [← hma]
          conv_lhs => rw [show m = (m - 1).succ by omega, Function.iterate_succ_apply',
            Equiv.symm_apply_apply]
        have hnext_eq : ∀ {m : ℕ}, (finRotate n)^[m] a = r₀ →
            finRotate n r₀ = (finRotate n)^[m + 1] a := fun {m} hma ↦ by
          rw [← hma, ← Function.iterate_succ_apply' (finRotate n) m a]
        rcases hp_ab with hp_a | hp_b
        · rw [hp_a] at hx_eq_piv
          rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
          · exact hp_not.1 (hp_a.trans hd_eq)
          · rcases le_or_gt d L with hdL | hdL
            · have h1 := hinc (d - 1) d (by omega) hdL
              have h2 := (hx_bounds ((finRotate n).symm r₀)).1
              rw [← hprev_eq hd_pos hd_eq, hd_eq] at h1
              have hpx : x ((finRotate n).symm r₀) = x r₀ := by
                change x ((finRotate n).symm r₀) ≤ x r₀ at h1; linarith
              have hlen : Γ.edgeLength ((finRotate n).symm r₀) = 0 := by
                rw [Polygon.edgeLength_def, (finRotate n).apply_symm_apply, hx_dist, hpx,
                  sub_self, abs_zero]
              linarith
            · rcases eq_or_lt_of_le (show d + 1 ≤ n from hdn) with hd1_n | hd1_n
              · exact hp_not.2 (by rw [hp_a, hnext_eq hd_eq, hd1_n, hrot_n])
              · have h1 := hdec d (d + 1) hdL.le (Nat.le_succ _) (by omega)
                have h2 := hdec (d + 1) (d + 2) (by omega) (Nat.le_succ _) (by omega)
                have h3 := (hx_bounds ((finRotate n)^[d + 2] a)).1
                rw [hd_eq] at h1
                change x ((finRotate n)^[d + 1] a) ≤ x r₀ at h1
                change x ((finRotate n)^[d + 2] a) ≤ x ((finRotate n)^[d + 1] a) at h2
                have hlen : Γ.edgeLength (finRotate n r₀) = 0 := by
                  rw [Polygon.edgeLength_def, hnext_eq hd_eq,
                    ← Function.iterate_succ_apply' (finRotate n) (d + 1) a, hx_dist,
                    show x ((finRotate n)^[d + 1] a) = x ((finRotate n)^[d + 2] a) by linarith,
                    sub_self, abs_zero]
                linarith
        · rw [hp_b] at hx_eq_piv
          rcases lt_trichotomy d L with hdL | rfl | hdL
          · rcases eq_or_lt_of_le (show d + 1 ≤ L from hdL) with hd1_L | hd1_L
            · exact hp_not.2 (by rw [hp_b, hnext_eq hd_eq, hd1_L])
            · have h1 := hinc d (d + 1) (Nat.le_succ _) (by omega)
              have h2 := hinc (d + 1) (d + 2) (Nat.le_succ _) (by omega)
              have h3 := (hx_bounds ((finRotate n)^[d + 2] a)).2
              rw [hd_eq] at h1
              change x r₀ ≤ x ((finRotate n)^[d + 1] a) at h1
              change x ((finRotate n)^[d + 1] a) ≤ x ((finRotate n)^[d + 2] a) at h2
              have hlen : Γ.edgeLength (finRotate n r₀) = 0 := by
                rw [Polygon.edgeLength_def, hnext_eq hd_eq,
                  ← Function.iterate_succ_apply' (finRotate n) (d + 1) a, hx_dist,
                  show x ((finRotate n)^[d + 1] a) = x ((finRotate n)^[d + 2] a) by linarith,
                  sub_self, abs_zero]
              linarith
          · exact hp_not.1 (hp_b.trans hd_eq)
          · have h1 := hdec (d - 1) d (by omega) (by omega) hdn.le
            have h2 := (hx_bounds ((finRotate n).symm r₀)).2
            rw [← hprev_eq (by omega) hd_eq, hd_eq] at h1
            change x r₀ ≤ x ((finRotate n).symm r₀) at h1
            have hlen : Γ.edgeLength ((finRotate n).symm r₀) = 0 := by
              rw [Polygon.edgeLength_def, (finRotate n).apply_symm_apply, hx_dist,
                show x ((finRotate n).symm r₀) = x r₀ by linarith, sub_self, abs_zero]
            linarith
      have hr1_not_O : Γ (finRotate n r₀) ≠ O := fun heq ↦ by
        let r₁ := finRotate n r₀
        change Γ r₁ = O at heq
        obtain ⟨d, hdn, hd_eq, _⟩ := exists_finRotate_offset a r₁
        have hx_eq_piv : x r₁ = x p_piv := by
          have := congrArg (fun v ↦ ⟪v - c, u⟫) (heq.trans hO_eq)
          simpa only [x] using this
        have hprev_eq : ∀ {m : ℕ}, 0 < m → (finRotate n)^[m] a = r₁ →
            r₀ = (finRotate n)^[m - 1] a := fun {m} hm hma ↦ by
          have h1 : (finRotate n).symm r₁ = r₀ := (finRotate n).symm_apply_apply r₀
          rw [← h1, ← hma]
          conv_lhs => rw [show m = (m - 1).succ by omega, Function.iterate_succ_apply',
            Equiv.symm_apply_apply]
        have hpprev_eq : ∀ {m : ℕ}, 2 ≤ m → (finRotate n)^[m] a = r₁ →
            (finRotate n).symm r₀ = (finRotate n)^[m - 2] a := fun {m} hm hma ↦ by
          rw [hprev_eq (by omega) hma]
          conv_lhs => rw [show m - 1 = (m - 2).succ by omega, Function.iterate_succ_apply',
            Equiv.symm_apply_apply]
        have hnext_eq : ∀ {m : ℕ}, (finRotate n)^[m] a = r₁ →
            finRotate n r₁ = (finRotate n)^[m + 1] a := fun {m} hma ↦ by
          rw [← hma, ← Function.iterate_succ_apply' (finRotate n) m a]
        rcases hp_ab with hp_a | hp_b
        · rw [hp_a] at hx_eq_piv
          rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
          · exact hp_not.2 (hp_a.trans hd_eq)
          · rcases le_or_gt d L with hdL | hdL
            · rcases eq_or_lt_of_le (show 1 ≤ d from hd_pos) with hd1 | hd2
              · exact hp_not.1 (by rw [hp_a, hprev_eq hd_pos hd_eq, ← hd1]; rfl)
              · have h1 := hinc (d - 2) (d - 1) (by omega) (by omega)
                have h2 := hinc (d - 1) d (by omega) hdL
                have h3 := (hx_bounds ((finRotate n).symm r₀)).1
                rw [← hpprev_eq hd2 hd_eq, ← hprev_eq hd_pos hd_eq] at h1
                rw [← hprev_eq hd_pos hd_eq, hd_eq] at h2
                change x ((finRotate n).symm r₀) ≤ x r₀ at h1
                change x r₀ ≤ x r₁ at h2
                have hlen : Γ.edgeLength ((finRotate n).symm r₀) = 0 := by
                  rw [Polygon.edgeLength_def, (finRotate n).apply_symm_apply, hx_dist,
                    show x ((finRotate n).symm r₀) = x r₀ by linarith, sub_self, abs_zero]
                linarith
            · have h1 := hdec d (d + 1) hdL.le (Nat.le_succ _) hdn
              have h2 := (hx_bounds (finRotate n r₁)).1
              rw [← hnext_eq hd_eq, hd_eq] at h1
              change x (finRotate n r₁) ≤ x r₁ at h1
              have hlen : Γ.edgeLength r₁ = 0 := by
                rw [Polygon.edgeLength_def, hx_dist, show x (finRotate n r₁) = x r₁ by linarith,
                  sub_self, abs_zero]
              linarith
        · rw [hp_b] at hx_eq_piv
          rcases lt_trichotomy d L with hdL | rfl | hdL
          · have h1 := hinc d (d + 1) (Nat.le_succ _) hdL
            have h2 := (hx_bounds (finRotate n r₁)).2
            rw [← hnext_eq hd_eq, hd_eq] at h1
            change x r₁ ≤ x (finRotate n r₁) at h1
            have hlen : Γ.edgeLength r₁ = 0 := by
              rw [Polygon.edgeLength_def, hx_dist, show x (finRotate n r₁) = x r₁ by linarith,
                sub_self, abs_zero]
            linarith
          · exact hp_not.2 (hp_b.trans hd_eq)
          · rcases eq_or_lt_of_le (show L + 1 ≤ d from hdL) with hdL1 | hdL2
            · exact hp_not.1 (by rw [hp_b, hprev_eq (by omega) hd_eq, ← hdL1]; rfl)
            · have h1 := hdec (d - 2) (d - 1) (by omega) (by omega) (by omega)
              have h2 := hdec (d - 1) d (by omega) (by omega) hdn.le
              have h3 := (hx_bounds ((finRotate n).symm r₀)).2
              rw [← hpprev_eq (by omega) hd_eq, ← hprev_eq (by omega) hd_eq] at h1
              rw [← hprev_eq (by omega) hd_eq, hd_eq] at h2
              change x r₀ ≤ x ((finRotate n).symm r₀) at h1
              change x r₁ ≤ x r₀ at h2
              have hlen : Γ.edgeLength ((finRotate n).symm r₀) = 0 := by
                rw [Polygon.edgeLength_def, (finRotate n).apply_symm_apply, hx_dist,
                  show x ((finRotate n).symm r₀) = x r₀ by linarith, sub_self, abs_zero]
              linarith
      have hk_ne_O : Γ₀ ⟨k, hkn⟩ ≠ O := by
        rw [hidx_Γ₀, hk_eq]; exact hr0_not_O
      have hk1_ne_O : Γ₀ ⟨k + 1, hk1_lt⟩ ≠ O := by
        rw [hidx_Γ₀, show (finRotate n)^[k + 1] p_piv = finRotate n r₀ by
          rw [Function.iterate_succ_apply', hk_eq]]
        exact hr1_not_O
      let M_len : ℝ := 1 + ‖Γ₀ ⟨k + 1, hk1_lt⟩ - O‖
      have hM_len_pos : 0 < M_len := by positivity
      let θ : ℝ := min (Real.pi / 2) ((1 - Γ.edgeLength r₀) / (2 * M_len))
      have hθ_pos : 0 < θ :=
        lt_min (by positivity) (div_pos (by linarith) (mul_pos two_pos hM_len_pos))
      have hθ_lt_pi : θ < Real.pi := (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
      let rotO : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun y ↦ O + rotVec θ (y - O)
      have hrotO_iso : Isometry rotO := isometry_rotateAround O θ
      have hrotO_O : rotO O = O := by
        dsimp only [rotO]; simp [rotVec_def, rot90_def]
      let Γ' : Polygon (EuclideanSpace ℝ (Fin 2)) n :=
        ⟨fun i ↦ if i.val ≤ k then Γ₀ i else rotO (Γ₀ i)⟩
      have hΓ'_edge : IsUnitBoundedEdges Γ' := isUnitBoundedEdges_iff.mpr fun r ↦ by
        rw [Polygon.edgeLength_def]
        rcases lt_trichotomy r.val k with hlt | heq | hgt
        · have hrot : (finRotate n r : ℕ) = r.val + 1 :=
            Fin.coe_finRotate_of_add_one_lt (by omega)
          change dist (if r.val ≤ k then Γ₀ r else rotO (Γ₀ r))
            (if (finRotate n r).val ≤ k then Γ₀ (finRotate n r) else rotO (Γ₀ (finRotate n r))) ≤ 1
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h,
            ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h, ← Polygon.edgeLength_def]
          exact isUnitBoundedEdges_iff.mp hΓ₀_edge r
        · have hr_eq : r = ⟨k, hkn⟩ := Fin.ext heq
          have hrot : finRotate n r = ⟨k + 1, hk1_lt⟩ :=
            Fin.ext (by rw [Fin.coe_finRotate_of_add_one_lt (by omega), heq])
          change dist (if r.val ≤ k then Γ₀ r else rotO (Γ₀ r))
            (if (finRotate n r).val ≤ k then Γ₀ (finRotate n r) else rotO (Γ₀ (finRotate n r))) ≤ 1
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
          have hbound : θ * ‖Γ₀ ⟨k + 1, hk1_lt⟩ - O‖ ≤ (1 - Γ.edgeLength r₀) / 2 := by
            calc
              θ * ‖Γ₀ ⟨k + 1, hk1_lt⟩ - O‖ ≤ θ * M_len :=
                mul_le_mul_of_nonneg_left (by dsimp [M_len]; linarith) hθ_pos.le
              _ ≤ ((1 - Γ.edgeLength r₀) / (2 * M_len)) * M_len :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hM_len_pos.le
              _ = (1 - Γ.edgeLength r₀) / 2 := by field_simp [hM_len_pos.ne']
          linarith
        · rcases eq_or_lt_of_le (show r.val + 1 ≤ n from r.isLt) with hlast | hlt
          · have hrot : finRotate n r = ⟨0, by omega⟩ :=
              Fin.ext (by rw [Fin.coe_finRotate_eq_ite]; simp [hlast])
            change dist (if r.val ≤ k then Γ₀ r else rotO (Γ₀ r))
              (if (finRotate n r).val ≤ k then Γ₀ (finRotate n r)
                else rotO (Γ₀ (finRotate n r))) ≤ 1
            rw [ite_eq_right_iff.mpr fun h ↦ by omega, hrot,
              ite_eq_left_iff.mpr fun h ↦ absurd (Nat.zero_le k) h]
            change dist (rotO (Γ₀ r)) O ≤ 1
            rw [← hrotO_O, hrotO_iso.dist_eq, show O = Γ₀ ⟨0, by omega⟩ from rfl, ← hrot,
              ← Polygon.edgeLength_def]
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
        let u_vec := Γ₀ i - O
        let v_vec := Γ₀ j - O
        have harea0 : EuclideanGeometry.stdPlaneOrientation.areaForm u_vec v_vec = 0 := by
          dsimp only [u_vec, v_vec]; rw [hO_eq, hidx_Γ₀, hidx_Γ₀, hΓ_eq, hΓ_eq, hΓ_eq]
          rw [show c + x ((finRotate n)^[i.val] p_piv) • u - (c + x p_piv • u) =
              (x ((finRotate n)^[i.val] p_piv) - x p_piv) • u by module,
            show c + x ((finRotate n)^[j.val] p_piv) • u - (c + x p_piv • u) =
              (x ((finRotate n)^[j.val] p_piv) - x p_piv) • u by module]
          simp [EuclideanGeometry.stdPlaneOrientation.areaForm_apply_self]
        have hin_nn : 0 ≤ ⟪u_vec, v_vec⟫ := by
          dsimp only [u_vec, v_vec]; rw [hO_eq, hidx_Γ₀, hidx_Γ₀, hΓ_eq, hΓ_eq, hΓ_eq]
          rw [show c + x ((finRotate n)^[i.val] p_piv) • u - (c + x p_piv • u) =
              (x ((finRotate n)^[i.val] p_piv) - x p_piv) • u by module,
            show c + x ((finRotate n)^[j.val] p_piv) • u - (c + x p_piv • u) =
              (x ((finRotate n)^[j.val] p_piv) - x p_piv) • u by module,
            inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, huu, mul_one]
          have h1 := hx_bounds ((finRotate n)^[i.val] p_piv)
          have h2 := hx_bounds ((finRotate n)^[j.val] p_piv)
          rcases hp_ab with hp_a | hp_b
          · rw [hp_a] at h1 h2 ⊢; exact mul_nonneg (sub_nonneg.mpr h1.1) (sub_nonneg.mpr h2.1)
          · rw [hp_b] at h1 h2 ⊢
            exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1.2) (sub_nonpos.mpr h2.2)
        have hsq_eq : dist (Γ₀ i) (rotO (Γ₀ j)) ^ 2 - dist (Γ₀ i) (Γ₀ j) ^ 2 =
            4 * Real.sin (θ / 2) ^ 2 * ⟪u_vec, v_vec⟫ := by
          rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (Γ₀ i), norm_sub_rev (Γ₀ i)]
          dsimp only [rotO]
          rw [show (O + rotVec θ (Γ₀ j - O)) - Γ₀ i = rotVec θ v_vec - u_vec by
                dsimp only [u_vec, v_vec]; abel,
              norm_sub_rev (rotVec θ v_vec) u_vec,
              show Γ₀ j - Γ₀ i = v_vec - u_vec by dsimp only [u_vec, v_vec]; abel,
              norm_sub_rev v_vec u_vec, norm_sub_rotVec_sq_sub, harea0, mul_zero, add_zero]
          ring
        have hsin_pos : 0 < Real.sin (θ / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (half_pos hθ_pos) (by linarith)
        refine ⟨?_, fun hiO hjO ↦ ?_⟩
        · have hsq_le : dist (Γ₀ i) (Γ₀ j) ^ 2 ≤ dist (Γ₀ i) (rotO (Γ₀ j)) ^ 2 := by
            have := mul_nonneg
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (Real.sin (θ / 2)))) hin_nn
            linarith
          simpa only [Real.sqrt_sq dist_nonneg] using Real.sqrt_le_sqrt hsq_le
        · have hin_pos : 0 < ⟪u_vec, v_vec⟫ := by
            have hbi := hx_piv_end ((finRotate n)^[i.val] p_piv) (hidx_Γ₀ i ▸ hiO)
            have hbj := hx_piv_end ((finRotate n)^[j.val] p_piv) (hidx_Γ₀ j ▸ hjO)
            dsimp only [u_vec, v_vec]
            rw [hO_eq, hidx_Γ₀, hidx_Γ₀, hΓ_eq, hΓ_eq, hΓ_eq]
            rw [show c + x ((finRotate n)^[i.val] p_piv) • u - (c + x p_piv • u) =
                (x ((finRotate n)^[i.val] p_piv) - x p_piv) • u by module,
              show c + x ((finRotate n)^[j.val] p_piv) • u - (c + x p_piv • u) =
                (x ((finRotate n)^[j.val] p_piv) - x p_piv) • u by module,
              inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, huu, mul_one]
            split_ifs at hbi hbj with hp
            · rw [hp] at hbi hbj ⊢; exact mul_pos hbi hbj
            · have hp_b : p_piv = b_end := hp_ab.resolve_left hp
              rw [hp_b] at hbi hbj ⊢
              exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
          have hsq_lt : dist (Γ₀ i) (Γ₀ j) ^ 2 < dist (Γ₀ i) (rotO (Γ₀ j)) ^ 2 := by
            have : 0 < 4 * Real.sin (θ / 2) ^ 2 * ⟪u_vec, v_vec⟫ :=
              mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hsin_pos)) hin_pos
            linarith
          simpa only [Real.sqrt_sq dist_nonneg] using Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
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

end CollinearHinge

end Papers.arxiv_2306_10488
