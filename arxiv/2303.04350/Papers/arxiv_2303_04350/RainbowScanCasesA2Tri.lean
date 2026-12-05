module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, "Improved Bounds for Covering
   Paths and Trees in the Plane", arXiv:2303.04350, https://arxiv.org/abs/2303.04350. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04350.RainbowScanCasesA2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Covering-Tree Scan Step: Case A2 Triangle Subcases (`arXiv:2303.04350`, Section 4)

This module proves **Case A2-Tri-L** (`scanStep_caseA2_triL`) and **Case A2-Tri-R**
(`scanStep_caseA2_triR`, `main.tex:521`) of the 5-point scan step for **Theorem 4
(`\label{tree-polygon-thr}`, `main.tex:476-542`)** and **Theorem 3 (`\label{polygon-thr}`,
`main.tex:465-468`)**.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace

section CaseA2Tri

private theorem perturb_triL_exists {l d v2 r : EuclideanSpace ℝ (Fin 2)} {x₀ M_Y : ℝ}
    (hx₀_lt_l : x₀ < l 0) (hl_lt_d : l 0 < d 0) (hd_lt_r : d 0 < r 0)
    (hΔ : 0 < orient2 l d r) (hv2_ld : 0 < orient2 l d v2)
    (hint_lo : -M_Y < lineInterceptAt x₀ d l) (hint_hi : lineInterceptAt x₀ d l < M_Y)
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (hS : ∀ z ∈ S, z ≠ l) :
    ∃ t : ℝ, 0 < t ∧
      let v1 := d + t • (d - v2)
      l 0 < v1 0 ∧ v1 0 < r 0 ∧
      0 < orient2 l v1 v2 ∧ 0 < orient2 l v1 r ∧
      -M_Y < lineInterceptAt x₀ v1 l ∧ lineInterceptAt x₀ v1 l < M_Y ∧
      d ∈ openSegment ℝ v1 v2 ∧
      (∀ z ∈ S, orient2 l v1 z ≠ 0) := by
  set dir := d - v2
  have hnd : orient2 l d (d + dir) ≠ 0 := by
    have hEq : orient2 l d (d + dir) = -orient2 l d v2 := by
      simp only [dir, orient2_eq, PiLp.add_apply, PiLp.sub_apply]; ring
    linarith only [hEq, hv2_ld]
  let g0 : ℝ := lineInterceptAt x₀ d l
  let margin : ℝ := min (g0 - (-M_Y)) (M_Y - g0)
  have hmargin_pos : 0 < margin := lt_min (by linarith only [hint_lo]) (by linarith only [hint_hi])
  let δx : ℝ := (d 0 - l 0) / 2
  have hδx_pos : 0 < δx := by dsimp only [δx]; linarith only [hl_lt_d]
  let t1 : ℝ := δx / (|dir 0| + 1)
  let t2 : ℝ := (r 0 - d 0) / (|dir 0| + 1)
  let t3 : ℝ := orient2 l d r / (|cross2 dir (r - l)| + 1)
  let t4 : ℝ := (margin * δx * (d 0 - l 0)) / ((l 0 - x₀) * |cross2 (d - l) dir| + 1)
  let t_hi : ℝ := min (min t1 t2) (min t3 t4)
  have ht_hi_pos : 0 < t_hi :=
    lt_min
      (lt_min (div_pos hδx_pos (by positivity)) (div_pos (sub_pos.mpr hd_lt_r) (by positivity)))
      (lt_min (div_pos hΔ (by positivity))
        (div_pos (mul_pos (mul_pos hmargin_pos hδx_pos) (sub_pos.mpr hl_lt_d)) (by positivity)))
  obtain ⟨t, ht_ioo, ht_avoid⟩ := exists_perturbation_avoiding hnd S hS ht_hi_pos
  have ht_pos : 0 < t := ht_ioo.1
  have ht_lt1 : t < t1 := ht_ioo.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht_lt2 : t < t2 := ht_ioo.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ht_lt3 : t < t3 := ht_ioo.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht_lt4 : t < t4 := ht_ioo.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let v1 := d + t • dir
  have hv10 : v1 0 = d 0 + t * dir 0 := by simp [v1]
  have ht_dir0 : t * |dir 0| < δx := by
    have h1 : t * (|dir 0| + 1) < δx := (lt_div_iff₀ (by positivity)).mp ht_lt1
    have h2 : 0 ≤ t := ht_pos.le
    linarith only [h1, h2]
  have hneg_dir : -(t * |dir 0|) ≤ t * dir 0 := by
    have h1 := neg_abs_le (dir 0)
    nlinarith only [h1, ht_pos]
  have hv1_sub_ge : δx ≤ v1 0 - l 0 := by
    have hδ : δx = (d 0 - l 0) / 2 := rfl
    linarith only [hv10, ht_dir0, hneg_dir, hδ]
  have hl_lt_v1 : l 0 < v1 0 := by linarith only [hv1_sub_ge, hδx_pos]
  have hv1_lt_r : v1 0 < r 0 := by
    have h1 : t * (|dir 0| + 1) < r 0 - d 0 := (lt_div_iff₀ (by positivity)).mp ht_lt2
    have hle : t * dir 0 ≤ t * |dir 0| := mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
    linarith only [hv10, h1, hle, ht_pos]
  have hv1_v2_pos : 0 < orient2 l v1 v2 := by
    have hEq : orient2 l v1 v2 = (1 + t) * orient2 l d v2 := by
      simp only [v1, dir, orient2_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [hEq]; exact mul_pos (by linarith only [ht_pos]) hv2_ld
  have hv1_r_pos : 0 < orient2 l v1 r := by
    have hEq : orient2 l v1 r = orient2 l d r + t * cross2 dir (r - l) := by
      simp only [v1, orient2_eq, cross2_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]; ring
    have h1 : t * (|cross2 dir (r - l)| + 1) < orient2 l d r :=
      (lt_div_iff₀ (by positivity)).mp ht_lt3
    have hle : -(t * |cross2 dir (r - l)|) ≤ t * cross2 dir (r - l) := by
      have h2 := neg_abs_le (cross2 dir (r - l))
      nlinarith only [h2, ht_pos]
    linarith only [hEq, h1, hle, ht_pos]
  have hv1_int : -M_Y < lineInterceptAt x₀ v1 l ∧ lineInterceptAt x₀ v1 l < M_Y := by
    have hdiff : lineInterceptAt x₀ v1 l - g0 =
        -(l 0 - x₀) * (t * cross2 (d - l) dir) / ((v1 0 - l 0) * (d 0 - l 0)) := by
      have hv1_ne : v1 0 - l 0 ≠ 0 := (sub_pos.mpr hl_lt_v1).ne'
      have hd_ne : d 0 - l 0 ≠ 0 := (sub_pos.mpr hl_lt_d).ne'
      simp only [g0, lineInterceptAt_eq, v1, cross2_eq, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul] at hv1_ne ⊢
      field_simp [hv1_ne, hd_ne]; ring
    have habs : |lineInterceptAt x₀ v1 l - g0| < margin := by
      have hden_pos : 0 < (v1 0 - l 0) * (d 0 - l 0) :=
        mul_pos (sub_pos.mpr hl_lt_v1) (sub_pos.mpr hl_lt_d)
      rw [hdiff, abs_div, abs_mul, abs_neg, abs_mul, abs_of_pos (sub_pos.mpr hx₀_lt_l),
        abs_of_pos ht_pos, abs_of_pos hden_pos, div_lt_iff₀ hden_pos]
      have hden_ge : δx * (d 0 - l 0) ≤ (v1 0 - l 0) * (d 0 - l 0) :=
        mul_le_mul_of_nonneg_right hv1_sub_ge (sub_pos.mpr hl_lt_d).le
      have h4 : t * ((l 0 - x₀) * |cross2 (d - l) dir| + 1) < margin * δx * (d 0 - l 0) :=
        (lt_div_iff₀ (by positivity)).mp ht_lt4
      have hmul_le : margin * (δx * (d 0 - l 0)) ≤ margin * ((v1 0 - l 0) * (d 0 - l 0)) :=
        mul_le_mul_of_nonneg_left hden_ge hmargin_pos.le
      have h3 : (l 0 - x₀) * (t * |cross2 (d - l) dir|) + t =
          t * ((l 0 - x₀) * |cross2 (d - l) dir| + 1) := by ring
      linarith only [h3, h4, hmul_le, ht_pos]
    rw [abs_lt] at habs
    have hml : margin ≤ g0 - (-M_Y) := min_le_left _ _
    have hmr : margin ≤ M_Y - g0 := min_le_right _ _
    exact ⟨by linarith only [habs.1, hml], by linarith only [habs.2, hmr]⟩
  have hd_open : d ∈ openSegment ℝ v1 v2 := by
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith only [ht_pos]
    refine ⟨1 / (1 + t), t / (1 + t), div_pos zero_lt_one (by linarith only [ht_pos]),
      div_pos ht_pos (by linarith only [ht_pos]), by field_simp [h1t], ?_⟩
    apply pt_ext <;>
    · simp only [v1, dir, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [h1t]; ring
  exact ⟨t, ht_pos, hl_lt_v1, hv1_lt_r, hv1_v2_pos, hv1_r_pos, hv1_int.1, hv1_int.2, hd_open,
    ht_avoid⟩

private theorem perturb_triR_exists {l d v1 r : EuclideanSpace ℝ (Fin 2)}
    (hl_lt_d : l 0 < d 0) (hd_lt_r : d 0 < r 0)
    (hv1_ld : 0 < orient2 l d v1) (hv1_dr : 0 < orient2 d r v1)
    (F : Finset (EuclideanSpace ℝ (Fin 2))) (hF : ∀ z ∈ F, z ≠ r) :
    ∃ t : ℝ, 0 < t ∧
      let v2 := d + t • (d - v1)
      l 0 < v2 0 ∧ v2 0 < r 0 ∧
      orient2 l v1 v2 < 0 ∧
      d ∈ openSegment ℝ v1 v2 ∧
      (∀ z ∈ F, orient2 r v2 z ≠ 0) := by
  set dir := d - v1
  have hnd : orient2 r d (d + dir) ≠ 0 := by
    have hEq : orient2 r d (d + dir) = orient2 d r v1 := by
      simp only [dir, orient2_eq, PiLp.add_apply, PiLp.sub_apply]; ring
    linarith only [hEq, hv1_dr]
  let t_hi : ℝ := min ((d 0 - l 0) / (|dir 0| + 1)) ((r 0 - d 0) / (|dir 0| + 1))
  have ht_hi_pos : 0 < t_hi :=
    lt_min (div_pos (sub_pos.mpr hl_lt_d) (by positivity))
      (div_pos (sub_pos.mpr hd_lt_r) (by positivity))
  obtain ⟨t, ht_ioo, ht_avoid⟩ := exists_perturbation_avoiding hnd F hF ht_hi_pos
  have ht_pos : 0 < t := ht_ioo.1
  let v2 := d + t • dir
  have hv20 : v2 0 = d 0 + t * dir 0 := by simp [v2]
  have hl_lt_v2 : l 0 < v2 0 := by
    have h1 : t * (|dir 0| + 1) < d 0 - l 0 :=
      (lt_div_iff₀ (by positivity)).mp (ht_ioo.2.trans_le (min_le_left _ _))
    have hneg : -(t * |dir 0|) ≤ t * dir 0 := by
      have h2 := neg_abs_le (dir 0); nlinarith only [h2, ht_pos]
    linarith only [hv20, h1, hneg, ht_pos]
  have hv2_lt_r : v2 0 < r 0 := by
    have h1 : t * (|dir 0| + 1) < r 0 - d 0 :=
      (lt_div_iff₀ (by positivity)).mp (ht_ioo.2.trans_le (min_le_right _ _))
    have hle : t * dir 0 ≤ t * |dir 0| := mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
    linarith only [hv20, h1, hle, ht_pos]
  have hv1_v2_neg : orient2 l v1 v2 < 0 := by
    have hEq : orient2 l v1 v2 = -(1 + t) * orient2 l d v1 := by
      simp only [v2, dir, orient2_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    have hpos : 0 < (1 + t) * orient2 l d v1 := mul_pos (by linarith only [ht_pos]) hv1_ld
    linarith only [hEq, hpos]
  have hd_open : d ∈ openSegment ℝ v1 v2 := by
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith only [ht_pos]
    refine ⟨t / (1 + t), 1 / (1 + t), div_pos ht_pos (by linarith only [ht_pos]),
      div_pos zero_lt_one (by linarith only [ht_pos]), by field_simp [h1t]; ring, ?_⟩
    apply pt_ext <;>
    · simp only [v2, dir, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [h1t]; ring
  exact ⟨t, ht_pos, hl_lt_v2, hv2_lt_r, hv1_v2_neg, hd_open, ht_avoid⟩

/-- **Case A2-Tri-L** (`main.tex:521`): `e₁, e₂` lie strictly inside `△ l d r` and `ℓ(e₁, e₂)`
separates `l` from `{d, r}` (`0 < orient2 e₂ e₁ d` and `0 < orient2 e₂ e₁ r`). Setting
`v₂ = ℓ(d, e₁) ∩ ℓ(r, e₂)` and perturbing `v₁ = d + t • (d - v₂)` around `l`, we shoot
`v₁ → l` leftward to `f` and attach `f—v₁`, `v₁—v₂`, `v₂—r` with `+3` segments, `+≤1` fork
multiplicity, and ZERO new `F` intersections. -/
theorem scanStep_caseA2_triL {k : ℕ} {hk2 : 2 ≤ k}
    {P K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : InGeneralPosition P)
    (hKP : K ⊆ P) (hFP : F ⊆ P) (hKF : Disjoint K F)
    {pts : Fin k → EuclideanSpace ℝ (Fin 2)} (hpts_K : ∀ i, pts i ∈ K)
    (hpts_mono : StrictMono (fun i ↦ (pts i) 0))
    {M_Y : ℝ} (hMY_int : ∀ i j : Fin k, 0 < i.1 → i < j →
      -M_Y < lineInterceptAt ((pts ⟨0, by omega⟩) 0) (pts j) (pts i) ∧
      lineInterceptAt ((pts ⟨0, by omega⟩) 0) (pts j) (pts i) < M_Y)
    {m : ℕ} {hm2 : 2 ≤ m} (hm5 : m + 5 ≤ k)
    (st : RainbowScanState hk2 K F pts M_Y m hm2 (by omega))
    {d_idx e1_idx e2_idx : Fin k}
    (hd_range : m + 1 ≤ d_idx.1 ∧ d_idx.1 ≤ m + 3)
    (he1_range : m + 1 ≤ e1_idx.1 ∧ e1_idx.1 ≤ m + 3)
    (he2_range : m + 1 ≤ e2_idx.1 ∧ e2_idx.1 ≤ m + 3)
    (hd_ne_e1 : d_idx ≠ e1_idx)
    (hall3 : ∀ j : Fin k, m + 1 ≤ j.1 → j.1 ≤ m + 3 → j = d_idx ∨ j = e1_idx ∨ j = e2_idx)
    (hΔ : 0 < orient2 (pts d_idx) (pts ⟨m + 4, by omega⟩) (pts ⟨m, by omega⟩))
    (he1_dr : 0 < orient2 (pts d_idx) (pts ⟨m + 4, by omega⟩) (pts e1_idx))
    (he1_ld : 0 < orient2 (pts ⟨m, by omega⟩) (pts d_idx) (pts e1_idx))
    (he2_dr : 0 < orient2 (pts d_idx) (pts ⟨m + 4, by omega⟩) (pts e2_idx))
    (he2_rl : 0 < orient2 (pts ⟨m + 4, by omega⟩) (pts ⟨m, by omega⟩) (pts e2_idx))
    (hsep_d : 0 < orient2 (pts e2_idx) (pts e1_idx) (pts d_idx))
    (hsep_r : 0 < orient2 (pts e2_idx) (pts e1_idx) (pts ⟨m + 4, by omega⟩)) :
    Nonempty (RainbowScanState hk2 K F pts M_Y (m + 5) (by omega) hm5) := by
  classical
  set l' := pts ⟨m - 1, by omega⟩
  set l := pts ⟨m, by omega⟩
  set d := pts d_idx
  set e1 := pts e1_idx
  set e2 := pts e2_idx
  set r := pts ⟨m + 4, by omega⟩
  set x₀ := (pts ⟨0, by omega⟩) 0
  have hl'_eq : st.T.pos st.vl = l' := st.hvl_pos
  have hl'_lt_l : l' 0 < l 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hl_lt_d : l 0 < d 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hd_lt_r : d 0 < r 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have he2_lt_r : e2 0 < r 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hl_lt_r : l 0 < r 0 := hl_lt_d.trans hd_lt_r
  have hx₀_lt_l : x₀ < l 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hdiv_step : ((m + 5) - 2) / 5 = (m - 2) / 5 + 1 := by omega
  have hΔ_ldr : 0 < orient2 l d r := by
    have : orient2 l d r = orient2 d r l := by simp only [orient2_eq]; ring
    linarith only [this, hΔ]
  obtain ⟨_, hv2_dr, hv2_rl, hv2_ld, he1_open, he2_open⟩ :=
    tri_inner_pair_inter hΔ he1_dr he1_ld he2_dr he2_rl hsep_d hsep_r
  set v2 := lineInter d e1 r e2
  have hv2_x := tri_interior_x_bounds hl_lt_d hd_lt_r hΔ_ldr hv2_ld hv2_dr hv2_rl
  have hd_ne_e1_pt : d ≠ e1 := fun h ↦ hd_ne_e1 (hpts_mono.injective (congrArg (· 0) h))
  have hr_ne_e2_pt : r ≠ e2 := fun h ↦ he2_lt_r.ne' (congrArg (· 0) h)
  have hv2_on_de1 : orient2 d e1 v2 = 0 := by
    have h1 := orient2_eq_zero_of_mem_segment (orient2_self_outer d v2) (orient2_self_right d v2)
      (openSegment_subset_segment ℝ _ _ he1_open)
    have : orient2 d e1 v2 = -orient2 d v2 e1 := by simp only [orient2_eq]; ring
    linarith only [this, h1]
  have hv2_on_re2 : orient2 r e2 v2 = 0 := by
    have h1 := orient2_eq_zero_of_mem_segment (orient2_self_outer r v2) (orient2_self_right r v2)
      (openSegment_subset_segment ℝ _ _ he2_open)
    have : orient2 r e2 v2 = -orient2 r v2 e2 := by simp only [orient2_eq]; ring
    linarith only [this, h1]
  have hint_dl := hMY_int ⟨m, by omega⟩ d_idx (by dsimp only; omega) (Fin.mk_lt_mk.mpr (by omega))
  let S_forb : Finset (EuclideanSpace ℝ (Fin 2)) := F ∪ Finset.univ.image st.T.pos
  have hS_no_l : ∀ z ∈ S_forb, z ≠ l := by
    intro z hz hEq; subst hEq
    rcases Finset.mem_union.mp hz with hF | hT
    · exact Finset.disjoint_left.mp hKF (hpts_K ⟨m, by omega⟩) hF
    · rcases Finset.mem_image.mp hT with ⟨u, _, hu⟩
      have hle : (st.T.pos u) 0 ≤ l' 0 := by
        by_cases huv : u = st.vl
        · rw [huv, hl'_eq]
        · exact (st.hleft u huv).le
      linarith only [hle, hl'_lt_l, congrArg (· 0) hu]
  obtain ⟨t, ht_pos, hl_lt_v1, hv1_lt_r, hv1_v2_pos, hv1_r_pos, hv1_int_lo, hv1_int_hi,
      hd_open_v1v2, ht_avoid⟩ :=
    perturb_triL_exists hx₀_lt_l hl_lt_d hd_lt_r hΔ_ldr hv2_ld hint_dl.1 hint_dl.2 S_forb hS_no_l
  set v1 := d + t • (d - v2)
  have hv1_ne_v2 : v1 ≠ v2 := fun h ↦ hv1_v2_pos.ne' (h ▸ orient2_self_right l v2)
  have hv2_ne_r : v2 ≠ r := fun h ↦ hv2_x.2.ne (congrArg (· 0) h)
  have hT0_le_l' : ∀ z ∈ st.T.pointSet, z 0 ≤ l' 0 := fun z hz ↦
    tree_pointSet_x_le (fun u ↦ by
      by_cases hu : u = st.vl
      · rw [hu, hl'_eq]
      · exact (st.hleft u hu).le) hz
  -- Step 1: shoot `v1 → l` leftward on `st.T` and attach `f—v1` (`+1` seg, `+≤1` fork).
  have hdisj_v1l : segment ℝ v1 l ∩ st.T.pointSet = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz_seg, hz_T⟩
    linarith only [hT0_le_l' z hz_T,
      seg_x_gt_of_endpoints (hl'_lt_l.trans hl_lt_v1) hl'_lt_l hz_seg]
  rw [lineInterceptAt_eq] at hv1_int_lo hv1_int_hi
  obtain ⟨f, hf_T, hl_open, hinter_fv1, hf_lt_l, hor_v1lf⟩ :=
    exists_firstHit_leftRay st.hbar hx₀_lt_l hl_lt_v1 hdisj_v1l hv1_int_lo hv1_int_hi
  have hfv1_ne : f ≠ v1 := fun h ↦ (hf_lt_l.trans hl_lt_v1).ne (congrArg (· 0) h)
  have hf_on_lv1 : orient2 l v1 f = 0 := by
    have : orient2 l v1 f = -orient2 v1 l f := by simp only [orient2_eq]; ring
    linarith only [this, hor_v1lf]
  obtain ⟨e1_n, T1, M1, vv1, vf1, ι1, hnc1, hM1, hpts1, htf1, hvv1_pos, _, hadj_fv1, hdeg_vv1,
    hι1_inj, hι1_pos, hvert1, hleaf1, hnl1, hnbr1⟩ :=
    attachSegAtPoint_full st.hnc st.hM hf_T hfv1_ne hinter_fv1
  have hfv1_no_F : ∀ z ∈ F, z ∉ segment ℝ f v1 := by
    intro z hz hzf
    have hz_fv1 : orient2 f v1 z = 0 :=
      orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hzf
    have hz_lv1 : orient2 l v1 z = 0 :=
      (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hl_lt_v1.ne (congrArg (· 0) h))
        hfv1_ne hf_on_lv1 (orient2_self_right _ _)).mp hz_fv1
    exact ht_avoid z (Finset.mem_union_left _ hz) hz_lv1
  have hray1_no_B : ∀ pb ∈ st.B, st.T.pos pb.2 ≠ f ∧
      (st.T.pos pb.1 = f → orient2 (st.T.pos pb.1) (st.T.pos pb.2) v1 ≠ 0) := by
    intro pb _
    have hno1 : orient2 l v1 (st.T.pos pb.1) ≠ 0 :=
      ht_avoid (st.T.pos pb.1)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hno2 : orient2 l v1 (st.T.pos pb.2) ≠ 0 :=
      ht_avoid (st.T.pos pb.2)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    exact ⟨fun hEq ↦ hno2 (hEq ▸ hf_on_lv1), fun hEq _ ↦ hno1 (hEq ▸ hf_on_lv1)⟩
  have hBF1 := attachFull_preserve_BF hpts1 hι1_inj hι1_pos hvert1 hleaf1 hnl1 hnbr1 hfv1_no_F
    st.hF_no_vert st.hB_struct st.hB_disj st.hB_leafK st.hB_noK st.hB_noncol st.hF_only_B
    hray1_no_B
  let B1 := st.B.image (Prod.map ι1 ι1)
  have hB1_xlt : ∀ pb ∈ B1, (T1.pos pb.1) 0 < l' 0 ∧ (T1.pos pb.2) 0 < l' 0 := by
    intro pb hpb
    rcases Finset.mem_image.mp hpb with ⟨pb0, hpb0, rfl⟩
    simp only [Prod.map_fst, Prod.map_snd, hι1_pos]; exact st.hB_xrange pb0 hpb0
  -- Step 2: attach `v1—v2` at `vv1` → `T2` (`s + 2` segs, `+0` fork).
  have hinter12 : segment ℝ (T1.pos vv1) v2 ∩ T1.pointSet = {T1.pos vv1} := by
    rw [hvv1_pos]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz_v12, hz_T1⟩
      rw [hpts1] at hz_T1
      rcases hz_T1 with h0 | h1
      · linarith only [hT0_le_l' z h0, seg_x_gt_of_endpoints (hl'_lt_l.trans hl_lt_v1)
          (hl'_lt_l.trans hv2_x.1) hz_v12]
      · by_contra hzv1
        have hz_lv1 : orient2 l v1 z = 0 :=
          (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hl_lt_v1.ne (congrArg (· 0) h))
            hfv1_ne hf_on_lv1 (orient2_self_right _ _)).mp
            (orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) h1)
        have hv1_lz : orient2 v1 l z = 0 := by
          have : orient2 v1 l z = -orient2 l v1 z := by simp only [orient2_eq]; ring
          linarith only [this, hz_lv1]
        have hv1_lv2 : orient2 v1 l v2 = 0 := by
          by_contra hne
          exact ((orient2_ne_zero_of_mem_segment_ne_left hz_v12 hzv1).mpr hne) hv1_lz
        have : orient2 l v1 v2 = -orient2 v1 l v2 := by simp only [orient2_eq]; ring
        linarith only [this, hv1_lv2, hv1_v2_pos]
    · rintro rfl; exact ⟨left_mem_segment ℝ _ _, hvv1_pos ▸ T1.pos_mem_pointSet vv1⟩
  have hsp2 := attachNewSegAtVertex_spec hnc1 hM1 (hvv1_pos.symm ▸ hv1_ne_v2) hinter12
  let T2 := T1.addLeaf vv1 v2
  let M2 := attachNewSegPart M1 vv1
  have htf2 : totalForkMultiplicity T2 M2 = totalForkMultiplicity T1 M1 :=
    hsp2.2.2.2.2 (newLeaf_not_in_openSegment hnc1 hM1 hadj_fv1 hdeg_vv1)
  have hv12_no_F : ∀ z ∈ F, z ∉ segment ℝ (T1.pos vv1) v2 := by
    intro z hz hzv
    rw [hvv1_pos] at hzv
    have hz_v12 : orient2 v1 v2 z = 0 :=
      orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hzv
    have hv1_on_de1 : orient2 d e1 v1 = 0 := by
      have h1 : orient2 d e1 (d + t • (d - v2)) = -t * orient2 d e1 v2 := by
        simp only [orient2_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
      rw [show v1 = d + t • (d - v2) from rfl, h1, hv2_on_de1, mul_zero]
    have hz_de1 : orient2 d e1 z = 0 :=
      (orient2_eq_zero_iff_of_collinear4 hd_ne_e1_pt hv1_ne_v2 hv1_on_de1 hv2_on_de1).mp hz_v12
    exact orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K d_idx)) (hKP (hpts_K e1_idx))
      (hFP hz) hd_ne_e1_pt
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K d_idx) (h ▸ hz))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K e1_idx) (h ▸ hz)) hz_de1
  have hBF2 := addLeaf_preserve_BF hv12_no_F hBF1.1 hBF1.2.1 hBF1.2.2.1 hBF1.2.2.2.1
    hBF1.2.2.2.2.1 hBF1.2.2.2.2.2.1 hBF1.2.2.2.2.2.2
    (fun pb hpb hEq ↦ by
      have h1 := (hB1_xlt pb hpb).2
      have h2 := congrArg (· 0) (congrArg T1.pos hEq); rw [hvv1_pos] at h2
      linarith only [h1, h2, hl'_lt_l, hl_lt_v1])
    (fun pb hpb hEq ↦ by
      exfalso; have h1 := (hB1_xlt pb hpb).1
      have h2 := congrArg (· 0) (congrArg T1.pos hEq); rw [hvv1_pos] at h2
      linarith only [h1, h2, hl'_lt_l, hl_lt_v1])
  let B2 := B1.image (Prod.map Fin.castSucc Fin.castSucc)
  let vv2 : Fin (e1_n + 2) := Fin.last (e1_n + 1)
  have hT2_pts : T2.pointSet = st.T.pointSet ∪ segment ℝ f v1 ∪ segment ℝ v1 v2 := by
    rw [hsp2.2.2.1, hpts1, hvv1_pos]
  -- Step 3: attach `v2—r` at `vv2` → `T3` (`s + 3` segs, `+0` fork).
  have hinter23 : segment ℝ (T2.pos vv2) r ∩ T2.pointSet = {T2.pos vv2} := by
    simp only [GeometricTree.addLeaf_pos_last, T2, vv2]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz_v2r, hz_T2⟩
      rw [hT2_pts] at hz_T2
      rcases hz_T2 with (h0 | h1) | h2
      · linarith only [hT0_le_l' z h0, seg_x_gt_of_endpoints (hl'_lt_l.trans hv2_x.1)
          (hl'_lt_l.trans hl_lt_r) hz_v2r]
      · exfalso
        have hz_lv1 : orient2 l v1 z = 0 :=
          (orient2_eq_zero_iff_of_collinear4 (fun h ↦ hl_lt_v1.ne (congrArg (· 0) h))
            hfv1_ne hf_on_lv1 (orient2_self_right _ _)).mp
            (orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) h1)
        rcases hz_v2r with ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩
        have hlin : orient2 l v1 (s₁ • v2 + t₁ • r) =
            s₁ * orient2 l v1 v2 + t₁ * orient2 l v1 r := by
          simp only [orient2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination ((v1 0 - l 0) * l 1 - (v1 1 - l 1) * l 0) * hst₁
        rw [hlin] at hz_lv1
        rcases eq_or_lt_of_le hs₁ with rfl | hs_pos
        · have ht1 : t₁ = 1 := by linarith only [hst₁]
          subst ht1; linarith only [hz_lv1, hv1_r_pos]
        · linarith only [hz_lv1, mul_pos hs_pos hv1_v2_pos, mul_nonneg ht₁ hv1_r_pos.le]
      · by_contra hzv2
        have hz_v12 : orient2 v2 v1 z = 0 := by
          have h := orient2_eq_zero_of_mem_segment (orient2_self_outer _ _)
            (orient2_self_right _ _) h2
          have : orient2 v2 v1 z = -orient2 v1 v2 z := by simp only [orient2_eq]; ring
          linarith only [this, h]
        have hv2_v1r : orient2 v2 v1 r = 0 := by
          by_contra hne
          exact ((orient2_ne_zero_of_mem_segment_ne_left hz_v2r hzv2).mpr hne) hz_v12
        have hEq : orient2 v2 v1 r = (1 + t) * orient2 d r v2 := by
          simp only [v1, orient2_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
            smul_eq_mul]; ring
        have hpos : 0 < orient2 v2 v1 r := hEq ▸ mul_pos (by linarith only [ht_pos]) hv2_dr
        linarith only [hv2_v1r, hpos]
    · rintro rfl; exact ⟨left_mem_segment ℝ _ _, hT2_pts ▸ Or.inr (right_mem_segment ℝ v1 v2)⟩
  have hsp3 := attachNewSegAtVertex_spec hsp2.1 hsp2.2.1
    (by simpa [T2, vv2] using hv2_ne_r) hinter23
  let T3 := T2.addLeaf vv2 r
  let M3 := attachNewSegPart M2 vv2
  have htf3 : totalForkMultiplicity T3 M3 = totalForkMultiplicity T2 M2 :=
    hsp3.2.2.2.2 (newLeaf_not_in_openSegment hsp2.1 hsp2.2.1
      ((GeometricTree.addLeaf_adj_iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (fun u hu ↦ (GeometricTree.addLeaf_adj_last_iff T1 vv1 v2 u).mp hu))
  have hv2r_no_F : ∀ z ∈ F, z ∉ segment ℝ (T2.pos vv2) r := by
    intro z hz hzr
    simp only [GeometricTree.addLeaf_pos_last, T2, vv2] at hzr
    have hz_v2r : orient2 v2 r z = 0 :=
      orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hzr
    have hz_re2 : orient2 r e2 z = 0 :=
      (orient2_eq_zero_iff_of_collinear4 hr_ne_e2_pt hv2_ne_r hv2_on_re2
        (orient2_self_outer _ _)).mp hz_v2r
    exact orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K ⟨m + 4, by omega⟩))
      (hKP (hpts_K e2_idx)) (hFP hz) hr_ne_e2_pt
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K ⟨m + 4, by omega⟩) (h ▸ hz))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K e2_idx) (h ▸ hz)) hz_re2
  have hBF3 := addLeaf_preserve_BF hv2r_no_F hBF2.1 hBF2.2.1 hBF2.2.2.1 hBF2.2.2.2.1
    hBF2.2.2.2.2.1 hBF2.2.2.2.2.2.1 hBF2.2.2.2.2.2.2
    (fun pb hpb hEq ↦ by
      rcases Finset.mem_image.mp hpb with ⟨pb1, _, rfl⟩
      exact (Fin.castSucc_lt_last pb1.2).ne hEq)
    (fun pb hpb hEq ↦ by
      rcases Finset.mem_image.mp hpb with ⟨pb1, _, rfl⟩
      exact ((Fin.castSucc_lt_last pb1.1).ne hEq).elim)
  let B3 := B2.image (Prod.map Fin.castSucc Fin.castSucc)
  have hT3_pts : T3.pointSet =
      st.T.pointSet ∪ segment ℝ f v1 ∪ segment ℝ v1 v2 ∪ segment ℝ v2 r := by
    rw [hsp3.2.2.1, hT2_pts]; simp [vv2]
  have hleft3 : ∀ u : Fin (e1_n + 3), u ≠ Fin.last (e1_n + 2) → (T3.pos u) 0 < r 0 := by
    intro u hu
    refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun i2 _ ↦ ?_) u hu
    simp only [GeometricTree.addLeaf_pos_castSucc, T3]
    refine Fin.lastCases (by simpa [T2] using hv2_x.2) (fun i1 ↦ ?_) i2
    simp only [GeometricTree.addLeaf_pos_castSucc, T2]
    rcases hvert1 i1 with h1 | h2 | ⟨i0, hi0⟩
    · rw [h1]; exact hv1_lt_r
    · rw [h2]; exact hf_lt_l.trans hl_lt_r
    · rw [hi0]; exact (hT0_le_l' _ (st.T.pos_mem_pointSet i0)).trans_lt (hl'_lt_l.trans hl_lt_r)
  exact ⟨{
    e := e1_n + 2
    s := st.s + 3
    T := T3
    M := M3
    hnc := hsp3.1
    hM := hsp3.2.1
    hs := by rw [hdiv_step]; have := st.hs; omega
    ht := by rw [hdiv_step, htf3, htf2]; linarith only [htf1, st.ht]
    hcov := fun i hi ↦ by
      rw [hT3_pts]
      by_cases him : i.1 < m
      · exact Or.inl (Or.inl (Or.inl (st.hcov i him)))
      · by_cases hi_eq : i.1 = m
        · have : i = ⟨m, by omega⟩ := Fin.ext hi_eq; rw [this]
          exact Or.inl (Or.inl (Or.inr (openSegment_subset_segment ℝ _ _ hl_open)))
        · by_cases hir : i.1 = m + 4
          · have : i = ⟨m + 4, by omega⟩ := Fin.ext hir; rw [this]
            exact Or.inr (right_mem_segment ℝ v2 r)
          · rcases hall3 i (by omega) (by omega) with rfl | rfl | rfl
            · exact Or.inl (Or.inr (openSegment_subset_segment ℝ _ _ hd_open_v1v2))
            · exact Or.inl (Or.inr ((convex_segment v1 v2).segment_subset
                (openSegment_subset_segment ℝ _ _ hd_open_v1v2) (right_mem_segment ℝ v1 v2)
                (openSegment_subset_segment ℝ _ _ he1_open)))
            · exact Or.inr (segment_symm ℝ r v2 ▸ openSegment_subset_segment ℝ _ _ he2_open)
    hbar := st.hbar.trans (hT3_pts ▸ Set.subset_union_left.trans
      (Set.subset_union_left.trans Set.subset_union_left))
    vl := Fin.last (e1_n + 2)
    vl' := vv2.castSucc
    hvl_pos := by simp only [GeometricTree.addLeaf_pos_last, T3, r]; congr 1
    hadj := (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    hdeg := fun u hu ↦ (GeometricTree.addLeaf_adj_last_iff T2 vv2 r u).mp hu
    hleft := hleft3
    hlast_no_F := fun z hz hor0 ↦ by
      simp only [GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last, T3, T2, vv2]
        at hor0
      have hz_re2 : orient2 r e2 z = 0 :=
        (orient2_eq_zero_iff_of_collinear4 hr_ne_e2_pt hv2_ne_r hv2_on_re2
          (orient2_self_outer _ _)).mp hor0
      exact orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K ⟨m + 4, by omega⟩))
        (hKP (hpts_K e2_idx)) (hFP hz) hr_ne_e2_pt
        (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K ⟨m + 4, by omega⟩) (h ▸ hz))
        (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K e2_idx) (h ▸ hz)) hz_re2
    hF_no_vert := hBF3.1
    B := B3
    hB_struct := hBF3.2.1
    hB_xrange := fun pb hpb ↦ by
      rcases Finset.mem_image.mp hpb with ⟨pb2, hpb2, rfl⟩
      rcases Finset.mem_image.mp hpb2 with ⟨pb1, hpb1, rfl⟩
      simp only [Prod.map_fst, Prod.map_snd, GeometricTree.addLeaf_pos_castSucc, T3, T2]
      exact ⟨(hB1_xlt pb1 hpb1).1.trans (hl'_lt_l.trans hl_lt_r),
        (hB1_xlt pb1 hpb1).2.trans (hl'_lt_l.trans hl_lt_r)⟩
    hB_disj := hBF3.2.2.1
    hB_leafK := hBF3.2.2.2.1
    hB_noK := hBF3.2.2.2.2.1
    hB_noncol := hBF3.2.2.2.2.2.1
    hF_only_B := hBF3.2.2.2.2.2.2 }⟩

/-- **Case A2-Tri-R** (`main.tex:521`): `e₁, e₂` lie strictly inside `△ l d r` and `ℓ(e₁, e₂)`
separates `r` from `{l, d}` (`0 < orient2 e₂ e₁ l` and `0 < orient2 e₂ e₁ d`). Setting
`v₁ = ℓ(l, e₁) ∩ ℓ(d, e₂)`, shooting `v₁ → l` leftward to `f`, and perturbing
`v₂ = d + t • (d - v₁)` around `r`, we attach `f—v₁`, `v₁—v₂`, `v₂—r` with `+3` segments,
`+≤1` fork multiplicity, and ZERO new `F` intersections. -/
theorem scanStep_caseA2_triR {k : ℕ} {hk2 : 2 ≤ k}
    {P K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : InGeneralPosition P)
    (hKP : K ⊆ P) (hFP : F ⊆ P) (hKF : Disjoint K F)
    {pts : Fin k → EuclideanSpace ℝ (Fin 2)} (hpts_K : ∀ i, pts i ∈ K)
    (hpts_mono : StrictMono (fun i ↦ (pts i) 0))
    {M_Y : ℝ} (hMY_int : ∀ i j : Fin k, 0 < i.1 → i < j →
      -M_Y < lineInterceptAt ((pts ⟨0, by omega⟩) 0) (pts j) (pts i) ∧
      lineInterceptAt ((pts ⟨0, by omega⟩) 0) (pts j) (pts i) < M_Y)
    {m : ℕ} {hm2 : 2 ≤ m} (hm5 : m + 5 ≤ k)
    (st : RainbowScanState hk2 K F pts M_Y m hm2 (by omega))
    {d_idx e1_idx e2_idx : Fin k}
    (hd_range : m + 1 ≤ d_idx.1 ∧ d_idx.1 ≤ m + 3)
    (he1_range : m + 1 ≤ e1_idx.1 ∧ e1_idx.1 ≤ m + 3)
    (he2_range : m + 1 ≤ e2_idx.1 ∧ e2_idx.1 ≤ m + 3)
    (hd_ne_e2 : d_idx ≠ e2_idx)
    (hall3 : ∀ j : Fin k, m + 1 ≤ j.1 → j.1 ≤ m + 3 → j = d_idx ∨ j = e1_idx ∨ j = e2_idx)
    (hΔ : 0 < orient2 (pts ⟨m, by omega⟩) (pts d_idx) (pts ⟨m + 4, by omega⟩))
    (he1_ld : 0 < orient2 (pts ⟨m, by omega⟩) (pts d_idx) (pts e1_idx))
    (he1_rl : 0 < orient2 (pts ⟨m + 4, by omega⟩) (pts ⟨m, by omega⟩) (pts e1_idx))
    (he2_ld : 0 < orient2 (pts ⟨m, by omega⟩) (pts d_idx) (pts e2_idx))
    (he2_dr : 0 < orient2 (pts d_idx) (pts ⟨m + 4, by omega⟩) (pts e2_idx))
    (hsep_l : 0 < orient2 (pts e2_idx) (pts e1_idx) (pts ⟨m, by omega⟩))
    (hsep_d : 0 < orient2 (pts e2_idx) (pts e1_idx) (pts d_idx)) :
    Nonempty (RainbowScanState hk2 K F pts M_Y (m + 5) (by omega) hm5) := by
  classical
  set l' := pts ⟨m - 1, by omega⟩
  set l := pts ⟨m, by omega⟩
  set d := pts d_idx
  set e1 := pts e1_idx
  set e2 := pts e2_idx
  set r := pts ⟨m + 4, by omega⟩
  set x₀ := (pts ⟨0, by omega⟩) 0
  have hl'_eq : st.T.pos st.vl = l' := st.hvl_pos
  have hl'_lt_l : l' 0 < l 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hl_lt_d : l 0 < d 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hd_lt_r : d 0 < r 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hl_lt_e1 : l 0 < e1 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hl_lt_r : l 0 < r 0 := hl_lt_d.trans hd_lt_r
  have hx₀_lt_l : x₀ < l 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hdiv_step : ((m + 5) - 2) / 5 = (m - 2) / 5 + 1 := by omega
  obtain ⟨_, hv1_ld, hv1_dr, hv1_rl, he1_open, he2_open⟩ :=
    tri_inner_pair_inter hΔ he1_ld he1_rl he2_ld he2_dr hsep_l hsep_d
  set v1 := lineInter l e1 d e2
  have hv1_x := tri_interior_x_bounds hl_lt_d hd_lt_r hΔ hv1_ld hv1_dr hv1_rl
  have hl_ne_e1_pt : l ≠ e1 := fun h ↦ hl_lt_e1.ne (congrArg (· 0) h)
  have hd_ne_e2_pt : d ≠ e2 := fun h ↦ hd_ne_e2 (hpts_mono.injective (congrArg (· 0) h))
  have hv1_on_le1 : orient2 l e1 v1 = 0 := by
    have h1 := orient2_eq_zero_of_mem_segment (orient2_self_outer l v1) (orient2_self_right l v1)
      (openSegment_subset_segment ℝ _ _ he1_open)
    have : orient2 l e1 v1 = -orient2 l v1 e1 := by simp only [orient2_eq]; ring
    linarith only [this, h1]
  have hv1_on_de2 : orient2 d e2 v1 = 0 := by
    have h1 := orient2_eq_zero_of_mem_segment (orient2_self_outer d v1) (orient2_self_right d v1)
      (openSegment_subset_segment ℝ _ _ he2_open)
    have : orient2 d e2 v1 = -orient2 d v1 e2 := by simp only [orient2_eq]; ring
    linarith only [this, h1]
  have hT0_le_l' : ∀ z ∈ st.T.pointSet, z 0 ≤ l' 0 := fun z hz ↦
    tree_pointSet_x_le (fun u ↦ by
      by_cases hu : u = st.vl
      · rw [hu, hl'_eq]
      · exact (st.hleft u hu).le) hz
  -- Step 1: shoot `v1 → l` leftward on `st.T` and attach `f—v1` (`+1` seg, `+≤1` fork).
  have hdisj_v1l : segment ℝ v1 l ∩ st.T.pointSet = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz_seg, hz_T⟩
    linarith only [hT0_le_l' z hz_T, seg_x_gt_of_endpoints (hl'_lt_l.trans hv1_x.1) hl'_lt_l hz_seg]
  have hint_v1l : -M_Y < lineInterceptAt x₀ v1 l ∧ lineInterceptAt x₀ v1 l < M_Y := by
    have h0 := hMY_int ⟨m, by omega⟩ e1_idx (by dsimp only; omega) (Fin.mk_lt_mk.mpr (by omega))
    have heq : lineInterceptAt x₀ v1 l = lineInterceptAt x₀ e1 l := by
      rw [lineInterceptAt_symm hv1_x.1.ne', lineInterceptAt_symm hl_lt_e1.ne']
      exact (lineInterceptAt_of_orient2_zero hl_lt_e1.ne hv1_x.1.ne hv1_on_le1).symm
    rwa [heq]
  rw [lineInterceptAt_eq] at hint_v1l
  obtain ⟨f, hf_T, hl_open, hinter_fv1, hf_lt_l, hor_v1lf⟩ :=
    exists_firstHit_leftRay st.hbar hx₀_lt_l hv1_x.1 hdisj_v1l hint_v1l.1 hint_v1l.2
  have hfv1_ne : f ≠ v1 := fun h ↦ (hf_lt_l.trans hv1_x.1).ne (congrArg (· 0) h)
  have hf_on_le1 : orient2 l e1 f = 0 := by
    have h1 : orient2 l v1 f = 0 := by
      have : orient2 l v1 f = -orient2 v1 l f := by simp only [orient2_eq]; ring
      linarith only [this, hor_v1lf]
    exact (orient2_eq_zero_iff_of_collinear hl_ne_e1_pt
      (fun h ↦ hv1_x.1.ne (congrArg (· 0) h)) hv1_on_le1).mp h1
  obtain ⟨e1_n, T1, M1, vv1, vf1, ι1, hnc1, hM1, hpts1, htf1, hvv1_pos, _, hadj_fv1, hdeg_vv1,
    hι1_inj, hι1_pos, hvert1, hleaf1, hnl1, hnbr1⟩ :=
    attachSegAtPoint_full st.hnc st.hM hf_T hfv1_ne hinter_fv1
  have hfv1_no_F : ∀ z ∈ F, z ∉ segment ℝ f v1 := by
    intro z hz hzf
    have hz_fv1 : orient2 f v1 z = 0 :=
      orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hzf
    have hz_le1 : orient2 l e1 z = 0 :=
      (orient2_eq_zero_iff_of_collinear4 hl_ne_e1_pt hfv1_ne hf_on_le1 hv1_on_le1).mp hz_fv1
    exact orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K ⟨m, by omega⟩))
      (hKP (hpts_K e1_idx)) (hFP hz) hl_ne_e1_pt
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K ⟨m, by omega⟩) (h ▸ hz))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K e1_idx) (h ▸ hz)) hz_le1
  have hray1_no_B : ∀ pb ∈ st.B, st.T.pos pb.2 ≠ f ∧
      (st.T.pos pb.1 = f → orient2 (st.T.pos pb.1) (st.T.pos pb.2) v1 ≠ 0) := by
    intro pb hpb
    have hpb_K : st.T.pos pb.2 ∈ K := st.hB_leafK pb hpb
    have hpb_lt : (st.T.pos pb.2) 0 < l 0 := (st.hB_xrange pb hpb).2.trans hl'_lt_l
    have hne_le1_pb : orient2 l e1 (st.T.pos pb.2) ≠ 0 :=
      orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K ⟨m, by omega⟩))
        (hKP (hpts_K e1_idx)) (hKP hpb_K) hl_ne_e1_pt
        (fun h ↦ hpb_lt.ne' (congrArg (· 0) h))
        (fun h ↦ (hpb_lt.trans hl_lt_e1).ne' (congrArg (· 0) h))
    refine ⟨fun hEq ↦ hne_le1_pb (hEq ▸ hf_on_le1), fun hEq hor0 ↦ hne_le1_pb ?_⟩
    rw [hEq] at hor0
    have hor0' : orient2 f v1 (st.T.pos pb.2) = 0 := by
      have : orient2 f v1 (st.T.pos pb.2) = -orient2 f (st.T.pos pb.2) v1 := by
        simp only [orient2_eq]; ring
      linarith only [this, hor0]
    exact (orient2_eq_zero_iff_of_collinear4 hl_ne_e1_pt hfv1_ne hf_on_le1 hv1_on_le1).mp hor0'
  have hBF1 := attachFull_preserve_BF hpts1 hι1_inj hι1_pos hvert1 hleaf1 hnl1 hnbr1 hfv1_no_F
    st.hF_no_vert st.hB_struct st.hB_disj st.hB_leafK st.hB_noK st.hB_noncol st.hF_only_B
    hray1_no_B
  let B1 := st.B.image (Prod.map ι1 ι1)
  have hB1_xlt : ∀ pb ∈ B1, (T1.pos pb.1) 0 < l' 0 ∧ (T1.pos pb.2) 0 < l' 0 := by
    intro pb hpb
    rcases Finset.mem_image.mp hpb with ⟨pb0, hpb0, rfl⟩
    simp only [Prod.map_fst, Prod.map_snd, hι1_pos]; exact st.hB_xrange pb0 hpb0
  -- Perturb `v2(t) = d + t • (d - v1)` around pivot `r` avoiding `F`:
  have hF_no_r : ∀ z ∈ F, z ≠ r := fun z hz hEq ↦
    Finset.disjoint_left.mp hKF (hpts_K ⟨m + 4, by omega⟩) (show r ∈ F from hEq ▸ hz)
  obtain ⟨t, ht_pos, hl_lt_v2, hv2_lt_r, hv1_v2_neg, hd_open_v1v2, ht_avoid⟩ :=
    perturb_triR_exists hl_lt_d hd_lt_r hv1_ld hv1_dr F hF_no_r
  set v2 := d + t • (d - v1)
  have hv1_ne_v2 : v1 ≠ v2 := fun h ↦ hv1_v2_neg.ne (h ▸ orient2_self_right l v1)
  have hv2_ne_r : v2 ≠ r := fun h ↦ hv2_lt_r.ne (congrArg (· 0) h)
  -- Step 2: attach `v1—v2` at `vv1` → `T2` (`s + 2` segs, `+0` fork).
  have hinter12 : segment ℝ (T1.pos vv1) v2 ∩ T1.pointSet = {T1.pos vv1} := by
    rw [hvv1_pos]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz_v12, hz_T1⟩
      rw [hpts1] at hz_T1
      rcases hz_T1 with h0 | h1
      · linarith only [hT0_le_l' z h0, seg_x_gt_of_endpoints (hl'_lt_l.trans hv1_x.1)
          (hl'_lt_l.trans hl_lt_v2) hz_v12]
      · by_contra hzv1
        have hz_lv1 : orient2 l v1 z = 0 := by
          have hz_fv1 := orient2_eq_zero_of_mem_segment (orient2_self_outer _ _)
            (orient2_self_right _ _) h1
          have hz_le1 := (orient2_eq_zero_iff_of_collinear4 hl_ne_e1_pt hfv1_ne hf_on_le1
            hv1_on_le1).mp hz_fv1
          exact (orient2_eq_zero_iff_of_collinear hl_ne_e1_pt
            (fun h ↦ hv1_x.1.ne (congrArg (· 0) h)) hv1_on_le1).mpr hz_le1
        have hv1_lz : orient2 v1 l z = 0 := by
          have : orient2 v1 l z = -orient2 l v1 z := by simp only [orient2_eq]; ring
          linarith only [this, hz_lv1]
        have hv1_lv2 : orient2 v1 l v2 = 0 := by
          by_contra hne
          exact ((orient2_ne_zero_of_mem_segment_ne_left hz_v12 hzv1).mpr hne) hv1_lz
        have : orient2 l v1 v2 = -orient2 v1 l v2 := by simp only [orient2_eq]; ring
        linarith only [this, hv1_lv2, hv1_v2_neg]
    · rintro rfl; exact ⟨left_mem_segment ℝ _ _, hvv1_pos ▸ T1.pos_mem_pointSet vv1⟩
  have hsp2 := attachNewSegAtVertex_spec hnc1 hM1 (hvv1_pos.symm ▸ hv1_ne_v2) hinter12
  let T2 := T1.addLeaf vv1 v2
  let M2 := attachNewSegPart M1 vv1
  have htf2 : totalForkMultiplicity T2 M2 = totalForkMultiplicity T1 M1 :=
    hsp2.2.2.2.2 (newLeaf_not_in_openSegment hnc1 hM1 hadj_fv1 hdeg_vv1)
  have hv12_no_F : ∀ z ∈ F, z ∉ segment ℝ (T1.pos vv1) v2 := by
    intro z hz hzv
    rw [hvv1_pos] at hzv
    have hz_v12 : orient2 v1 v2 z = 0 :=
      orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hzv
    have hv2_on_de2 : orient2 d e2 v2 = 0 := by
      have h1 : orient2 d e2 (d + t • (d - v1)) = -t * orient2 d e2 v1 := by
        simp only [orient2_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
      rw [show v2 = d + t • (d - v1) from rfl, h1, hv1_on_de2, mul_zero]
    have hz_de2 : orient2 d e2 z = 0 :=
      (orient2_eq_zero_iff_of_collinear4 hd_ne_e2_pt hv1_ne_v2 hv1_on_de2 hv2_on_de2).mp hz_v12
    exact orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K d_idx)) (hKP (hpts_K e2_idx))
      (hFP hz) hd_ne_e2_pt
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K d_idx) (h ▸ hz))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K e2_idx) (h ▸ hz)) hz_de2
  have hBF2 := addLeaf_preserve_BF hv12_no_F hBF1.1 hBF1.2.1 hBF1.2.2.1 hBF1.2.2.2.1
    hBF1.2.2.2.2.1 hBF1.2.2.2.2.2.1 hBF1.2.2.2.2.2.2
    (fun pb hpb hEq ↦ by
      have h1 := (hB1_xlt pb hpb).2
      have h2 := congrArg (· 0) (congrArg T1.pos hEq); rw [hvv1_pos] at h2
      linarith only [h1, h2, hl'_lt_l, hv1_x.1])
    (fun pb hpb hEq ↦ by
      exfalso; have h1 := (hB1_xlt pb hpb).1
      have h2 := congrArg (· 0) (congrArg T1.pos hEq); rw [hvv1_pos] at h2
      linarith only [h1, h2, hl'_lt_l, hv1_x.1])
  let B2 := B1.image (Prod.map Fin.castSucc Fin.castSucc)
  let vv2 : Fin (e1_n + 2) := Fin.last (e1_n + 1)
  have hT2_pts : T2.pointSet = st.T.pointSet ∪ segment ℝ f v1 ∪ segment ℝ v1 v2 := by
    rw [hsp2.2.2.1, hpts1, hvv1_pos]
  -- Step 3: attach `v2—r` at `vv2` → `T3` (`s + 3` segs, `+0` fork).
  have hv2_on_dv1 : orient2 d v1 v2 = 0 := by
    simp only [v2, orient2_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have hr_neg_dv1 : orient2 d v1 r < 0 := by
    have : orient2 d v1 r = -orient2 d r v1 := by simp only [orient2_eq]; ring
    linarith only [this, hv1_dr]
  have hinter23 : segment ℝ (T2.pos vv2) r ∩ T2.pointSet = {T2.pos vv2} := by
    simp only [GeometricTree.addLeaf_pos_last, T2, vv2]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz_v2r, hz_T2⟩
      rw [hT2_pts] at hz_T2
      rcases hz_T2 with (h0 | h1) | h2
      · linarith only [hT0_le_l' z h0, seg_x_gt_of_endpoints (hl'_lt_l.trans hl_lt_v2)
          (hl'_lt_l.trans hl_lt_r) hz_v2r]
      · exfalso
        have hz_le : orient2 d v1 z ≤ 0 := by
          rcases hz_v2r with ⟨s₁, t₁, _, ht₁, hst₁, rfl⟩
          have hlin : orient2 d v1 (s₁ • v2 + t₁ • r) =
              s₁ * orient2 d v1 v2 + t₁ * orient2 d v1 r := by
            simp only [orient2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            linear_combination ((v1 0 - d 0) * d 1 - (v1 1 - d 1) * d 0) * hst₁
          rw [hlin, hv2_on_dv1, mul_zero, zero_add]
          exact mul_nonpos_of_nonneg_of_nonpos ht₁ hr_neg_dv1.le
        have hz_lv1 : orient2 l v1 z = 0 := by
          have hz_fv1 := orient2_eq_zero_of_mem_segment (orient2_self_outer _ _)
            (orient2_self_right _ _) h1
          have hz_le1 := (orient2_eq_zero_iff_of_collinear4 hl_ne_e1_pt hfv1_ne hf_on_le1
            hv1_on_le1).mp hz_fv1
          exact (orient2_eq_zero_iff_of_collinear hl_ne_e1_pt
            (fun h ↦ hv1_x.1.ne (congrArg (· 0) h)) hv1_on_le1).mpr hz_le1
        have hz_xle : z 0 ≤ v1 0 := (x_bounds_of_mem_segment (hf_lt_l.trans hv1_x.1).le h1).2
        have hrel : (v1 0 - l 0) * orient2 d v1 z = (v1 0 - z 0) * orient2 l d v1 := by
          rw [orient2_eq] at hz_lv1
          simp only [orient2_eq]
          linear_combination -(d 0 - v1 0) * hz_lv1
        have hz_ge : 0 ≤ orient2 d v1 z := by
          have hprod : 0 ≤ (v1 0 - l 0) * orient2 d v1 z :=
            hrel ▸ mul_nonneg (sub_nonneg.mpr hz_xle) hv1_ld.le
          exact nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hv1_x.1)
        have hz_dv1_0 : orient2 d v1 z = 0 := le_antisymm hz_le hz_ge
        have hz_eq_v1 : z = v1 := by
          rw [hz_dv1_0, mul_zero] at hrel
          have hx_eq : z 0 = v1 0 :=
            sub_eq_zero.mp ((mul_eq_zero.mp hrel.symm).resolve_right hv1_ld.ne') |>.symm
          have hy_eq : z 1 = v1 1 := by
            rw [orient2_eq, hx_eq] at hz_lv1
            have : (v1 0 - l 0) * (z 1 - v1 1) = 0 := by linear_combination hz_lv1
            exact sub_eq_zero.mp
              ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hv1_x.1.ne'))
          exact pt_ext hx_eq hy_eq
        subst hz_eq_v1
        rcases hz_v2r with ⟨s₁, t₁, _, _, hst₁, hEq⟩
        have hlin : orient2 d v1 (s₁ • v2 + t₁ • r) =
            s₁ * orient2 d v1 v2 + t₁ * orient2 d v1 r := by
          simp only [orient2_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination ((v1 0 - d 0) * d 1 - (v1 1 - d 1) * d 0) * hst₁
        rw [hEq, orient2_self_right, hv2_on_dv1, mul_zero, zero_add] at hlin
        have ht1_0 : t₁ = 0 := (mul_eq_zero.mp hlin.symm).resolve_right hr_neg_dv1.ne
        have hs1_1 : s₁ = 1 := by linarith only [hst₁, ht1_0]
        subst ht1_0; subst hs1_1
        exact hv1_ne_v2 (by simpa using hEq.symm)
      · by_contra hzv2
        have hz_dv1 : orient2 v2 d z = 0 := by
          have hz_v12 := orient2_eq_zero_of_mem_segment (orient2_self_outer _ _)
            (orient2_self_right _ _) h2
          have hd_ne_v1 : d ≠ v1 := fun h ↦ hv1_ld.ne' (h ▸ orient2_self_right l d)
          have h1 : orient2 d v1 z = 0 :=
            (orient2_eq_zero_iff_of_collinear4 hd_ne_v1 hv1_ne_v2 (orient2_self_right _ _)
              hv2_on_dv1).mp hz_v12
          have hd_ne_v2 : d ≠ v2 := fun h ↦ by
            have h0 : t • (d - v1) = 0 := by
              have : v2 - d = t • (d - v1) := by simp [v2]
              rw [← h, sub_self] at this; exact this.symm
            have ht0 : t = 0 := (smul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hd_ne_v1)
            linarith only [ht0, ht_pos]
          have h2' := (orient2_eq_zero_iff_of_collinear hd_ne_v1 hd_ne_v2 hv2_on_dv1).mpr h1
          have : orient2 v2 d z = -orient2 d v2 z := by simp only [orient2_eq]; ring
          linarith only [this, h2']
        have hr_dv1 : orient2 v2 d r = 0 := by
          by_contra hne
          exact ((orient2_ne_zero_of_mem_segment_ne_left hz_v2r hzv2).mpr hne) hz_dv1
        have hEq : orient2 v2 d r = -t * orient2 d r v1 := by
          simp only [v2, orient2_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
            smul_eq_mul]; ring
        have hpos : 0 < t * orient2 d r v1 := mul_pos ht_pos hv1_dr
        linarith only [hr_dv1, hEq, hpos]
    · rintro rfl; exact ⟨left_mem_segment ℝ _ _, hT2_pts ▸ Or.inr (right_mem_segment ℝ v1 v2)⟩
  have hsp3 := attachNewSegAtVertex_spec hsp2.1 hsp2.2.1
    (by simpa [T2, vv2] using hv2_ne_r) hinter23
  let T3 := T2.addLeaf vv2 r
  let M3 := attachNewSegPart M2 vv2
  have htf3 : totalForkMultiplicity T3 M3 = totalForkMultiplicity T2 M2 :=
    hsp3.2.2.2.2 (newLeaf_not_in_openSegment hsp2.1 hsp2.2.1
      ((GeometricTree.addLeaf_adj_iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      (fun u hu ↦ (GeometricTree.addLeaf_adj_last_iff T1 vv1 v2 u).mp hu))
  have hv2r_no_F : ∀ z ∈ F, z ∉ segment ℝ (T2.pos vv2) r := by
    intro z hz hzr
    simp only [GeometricTree.addLeaf_pos_last, T2, vv2] at hzr
    have hz_rv2 : orient2 r v2 z = 0 := by
      have h := orient2_eq_zero_of_mem_segment (orient2_self_outer _ _)
        (orient2_self_right _ _) hzr
      have : orient2 r v2 z = -orient2 v2 r z := by simp only [orient2_eq]; ring
      linarith only [this, h]
    exact ht_avoid z hz hz_rv2
  have hBF3 := addLeaf_preserve_BF hv2r_no_F hBF2.1 hBF2.2.1 hBF2.2.2.1 hBF2.2.2.2.1
    hBF2.2.2.2.2.1 hBF2.2.2.2.2.2.1 hBF2.2.2.2.2.2.2
    (fun pb hpb hEq ↦ by
      rcases Finset.mem_image.mp hpb with ⟨pb1, _, rfl⟩
      exact (Fin.castSucc_lt_last pb1.2).ne hEq)
    (fun pb hpb hEq ↦ by
      rcases Finset.mem_image.mp hpb with ⟨pb1, _, rfl⟩
      exact ((Fin.castSucc_lt_last pb1.1).ne hEq).elim)
  let B3 := B2.image (Prod.map Fin.castSucc Fin.castSucc)
  have hT3_pts : T3.pointSet =
      st.T.pointSet ∪ segment ℝ f v1 ∪ segment ℝ v1 v2 ∪ segment ℝ v2 r := by
    rw [hsp3.2.2.1, hT2_pts]; simp [vv2]
  have hleft3 : ∀ u : Fin (e1_n + 3), u ≠ Fin.last (e1_n + 2) → (T3.pos u) 0 < r 0 := by
    intro u hu
    refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun i2 _ ↦ ?_) u hu
    simp only [GeometricTree.addLeaf_pos_castSucc, T3]
    refine Fin.lastCases (by simpa [T2] using hv2_lt_r) (fun i1 ↦ ?_) i2
    simp only [GeometricTree.addLeaf_pos_castSucc, T2]
    rcases hvert1 i1 with h1 | h2 | ⟨i0, hi0⟩
    · rw [h1]; exact hv1_x.2
    · rw [h2]; exact hf_lt_l.trans hl_lt_r
    · rw [hi0]; exact (hT0_le_l' _ (st.T.pos_mem_pointSet i0)).trans_lt (hl'_lt_l.trans hl_lt_r)
  exact ⟨{
    e := e1_n + 2
    s := st.s + 3
    T := T3
    M := M3
    hnc := hsp3.1
    hM := hsp3.2.1
    hs := by rw [hdiv_step]; have := st.hs; omega
    ht := by rw [hdiv_step, htf3, htf2]; linarith only [htf1, st.ht]
    hcov := fun i hi ↦ by
      rw [hT3_pts]
      by_cases him : i.1 < m
      · exact Or.inl (Or.inl (Or.inl (st.hcov i him)))
      · by_cases hi_eq : i.1 = m
        · have : i = ⟨m, by omega⟩ := Fin.ext hi_eq; rw [this]
          exact Or.inl (Or.inl (Or.inr (openSegment_subset_segment ℝ _ _ hl_open)))
        · by_cases hir : i.1 = m + 4
          · have : i = ⟨m + 4, by omega⟩ := Fin.ext hir; rw [this]
            exact Or.inr (right_mem_segment ℝ v2 r)
          · rcases hall3 i (by omega) (by omega) with rfl | rfl | rfl
            · exact Or.inl (Or.inr (openSegment_subset_segment ℝ _ _ hd_open_v1v2))
            · exact Or.inl (Or.inl (Or.inr ((convex_segment f v1).segment_subset
                (openSegment_subset_segment ℝ _ _ hl_open) (right_mem_segment ℝ f v1)
                (openSegment_subset_segment ℝ _ _ he1_open))))
            · exact Or.inl (Or.inr ((convex_segment v1 v2).segment_subset
                (left_mem_segment ℝ v1 v2) (openSegment_subset_segment ℝ _ _ hd_open_v1v2)
                (segment_symm ℝ d v1 ▸ openSegment_subset_segment ℝ _ _ he2_open)))
    hbar := st.hbar.trans (hT3_pts ▸ Set.subset_union_left.trans
      (Set.subset_union_left.trans Set.subset_union_left))
    vl := Fin.last (e1_n + 2)
    vl' := vv2.castSucc
    hvl_pos := by simp only [GeometricTree.addLeaf_pos_last, T3, r]; congr 1
    hadj := (GeometricTree.addLeaf_adj_iff ..).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    hdeg := fun u hu ↦ (GeometricTree.addLeaf_adj_last_iff T2 vv2 r u).mp hu
    hleft := hleft3
    hlast_no_F := fun z hz hor0 ↦ by
      simp only [GeometricTree.addLeaf_pos_castSucc, GeometricTree.addLeaf_pos_last, T3, T2, vv2]
        at hor0
      have hz_rv2 : orient2 r v2 z = 0 := by
        have : orient2 r v2 z = -orient2 v2 r z := by simp only [orient2_eq]; ring
        linarith only [this, hor0]
      exact ht_avoid z hz hz_rv2
    hF_no_vert := hBF3.1
    B := B3
    hB_struct := hBF3.2.1
    hB_xrange := fun pb hpb ↦ by
      rcases Finset.mem_image.mp hpb with ⟨pb2, hpb2, rfl⟩
      rcases Finset.mem_image.mp hpb2 with ⟨pb1, hpb1, rfl⟩
      simp only [Prod.map_fst, Prod.map_snd, GeometricTree.addLeaf_pos_castSucc, T3, T2]
      exact ⟨(hB1_xlt pb1 hpb1).1.trans (hl'_lt_l.trans hl_lt_r),
        (hB1_xlt pb1 hpb1).2.trans (hl'_lt_l.trans hl_lt_r)⟩
    hB_disj := hBF3.2.2.1
    hB_leafK := hBF3.2.2.2.1
    hB_noK := hBF3.2.2.2.2.1
    hB_noncol := hBF3.2.2.2.2.2.1
    hF_only_B := hBF3.2.2.2.2.2.2 }⟩

end CaseA2Tri

end Papers.arxiv_2303_04350
