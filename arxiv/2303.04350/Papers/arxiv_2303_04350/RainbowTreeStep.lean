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

public import Papers.arxiv_2303_04350.RainbowScanCasesA2Tri

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Covering-Tree Scan Assembly (`arXiv:2303.04350`, Section 4)

This module completes the full left-to-right scan for **Theorem 4 (`\label{tree-polygon-thr}`,
`main.tex:476-542`)** and **Theorem 3 (`\label{polygon-thr}`, `main.tex:465-468`)**:

* `scanStep_five`: full 5-case dispatch advancing `RainbowScanState` from `m` to `m + 5` (Cases B,
  A1, A2-4cup, A2-Tri-L, A2-Tri-R, using vertical reflection `scanState_reflectY` for symmetry).
* `better_covering_tree_scan`: complete scan on any `k ≥ 2` subset `K ⊆ P` with
  `InGeneralPosition P` and `DistinctX P`, yielding a noncrossing covering tree `T` with
  `s ≤ ⌈3k/5⌉₊ + 2` segments, `totalForkMultiplicity T M ≤ ⌈k/5⌉₊`, 3 non-collinear points on
  `T.pointSet`, a strictly rightmost vertex `v_right` outside all `B`-legs, and the
  pairwise-disjoint leg set `B` capturing all intersections of `T` with `P \ K`.
-/

public section

namespace Papers.arxiv_2303_04350

open Set
open scoped EuclideanSpace

section ScanAssembly

private theorem inGeneralPosition_image_reflectY {P : Finset (EuclideanSpace ℝ (Fin 2))}
    [DecidableEq (EuclideanSpace ℝ (Fin 2))] (hgen : InGeneralPosition P) :
    InGeneralPosition (P.image reflectY) := by
  rw [inGeneralPosition_iff_orient2_ne_zero] at hgen ⊢
  intro a ha b hb c hc hab hac hbc
  rcases Finset.mem_image.mp ha with ⟨a₀, ha₀, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨b₀, hb₀, rfl⟩
  rcases Finset.mem_image.mp hc with ⟨c₀, hc₀, rfl⟩
  rw [orient2_reflectY, neg_ne_zero]
  exact hgen a₀ ha₀ b₀ hb₀ c₀ hc₀
    (fun h ↦ hab (congrArg reflectY h)) (fun h ↦ hac (congrArg reflectY h))
    (fun h ↦ hbc (congrArg reflectY h))

private noncomputable def scanState_unreflectY {k : ℕ} {hk2 : 2 ≤ k}
    {K F : Finset (EuclideanSpace ℝ (Fin 2))} [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    {pts : Fin k → EuclideanSpace ℝ (Fin 2)} {M_Y : ℝ} {m : ℕ} {hm2 : 2 ≤ m} {hmk : m ≤ k}
    (st : RainbowScanState hk2 (K.image reflectY) (F.image reflectY)
      (reflectY ∘ pts) M_Y m hm2 hmk) :
    RainbowScanState hk2 K F pts M_Y m hm2 hmk := by
  have hK : (K.image reflectY).image reflectY = K := by
    rw [Finset.image_image]
    exact Finset.image_congr (fun p _ ↦ reflectY_reflectY p) |>.trans (Finset.image_id)
  have hF : (F.image reflectY).image reflectY = F := by
    rw [Finset.image_image]
    exact Finset.image_congr (fun p _ ↦ reflectY_reflectY p) |>.trans (Finset.image_id)
  have hpts : reflectY ∘ (reflectY ∘ pts) = pts := by
    funext i; exact reflectY_reflectY (pts i)
  have st' := scanState_reflectY st
  rw [hK, hF, hpts] at st'
  exact st'

/-- **Case A (all four points of `S₄` strictly below `ℓ(l', l)`)**: dispatches cleanly to
`scanStep_caseA1`, `scanStep_caseA2_4cup`, `scanStep_caseA2_triL`, or `scanStep_caseA2_triR`. -/
private theorem scanStep_caseA_below {k : ℕ} {hk2 : 2 ≤ k}
    {P K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : InGeneralPosition P)
    (hKP : K ⊆ P) (hFP : F ⊆ P) (hKF : Disjoint K F)
    {pts : Fin k → EuclideanSpace ℝ (Fin 2)} (hpts_K : ∀ i, pts i ∈ K)
    (hpts_surj : ∀ z ∈ K, ∃ i : Fin k, pts i = z)
    (hpts_mono : StrictMono (fun i ↦ (pts i) 0))
    {M_Y : ℝ} (hMY_int : ∀ i j : Fin k, 0 < i.1 → i < j →
      -M_Y < lineInterceptAt ((pts ⟨0, by omega⟩) 0) (pts j) (pts i) ∧
      lineInterceptAt ((pts ⟨0, by omega⟩) 0) (pts j) (pts i) < M_Y)
    {m : ℕ} {hm2 : 2 ≤ m} (hm5 : m + 5 ≤ k)
    (st : RainbowScanState hk2 K F pts M_Y m hm2 (by omega))
    (hS4_bel : ∀ j : Fin k, m + 1 ≤ j.1 → j.1 ≤ m + 4 →
      orient2 (pts ⟨m - 1, by omega⟩) (pts ⟨m, by omega⟩) (pts j) < 0) :
    Nonempty (RainbowScanState hk2 K F pts M_Y (m + 5) (by omega) hm5) := by
  classical
  set l := pts ⟨m, by omega⟩
  set r := pts ⟨m + 4, by omega⟩
  let i1 : Fin k := ⟨m + 1, by omega⟩
  let i2 : Fin k := ⟨m + 2, by omega⟩
  let i3 : Fin k := ⟨m + 3, by omega⟩
  let S3 : Finset (Fin k) := {i1, i2, i3}
  have hS3_mem : ∀ j : Fin k, j ∈ S3 ↔ m + 1 ≤ j.1 ∧ j.1 ≤ m + 3 := by
    intro j
    simp only [S3, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i1, i2, i3]
    omega
  have hS3_ne : S3.Nonempty := ⟨i1, by simp [S3]⟩
  have hgen_idx : ∀ a b c : Fin k, a ≠ b → a ≠ c → b ≠ c →
      orient2 (pts a) (pts b) (pts c) ≠ 0 := fun a b c hab hac hbc ↦
    orient2_ne_zero_of_inGeneralPosition hgen (hKP (hpts_K a)) (hKP (hpts_K b)) (hKP (hpts_K c))
      (fun h ↦ hab (hpts_mono.injective (congrArg (· 0) h)))
      (fun h ↦ hac (hpts_mono.injective (congrArg (· 0) h)))
      (fun h ↦ hbc (hpts_mono.injective (congrArg (· 0) h)))
  -- Branch 1: `∃ j ∈ S3, 0 < orient2 l r (pts j)` → **Case A1**!
  by_cases hA1 : ∃ j ∈ S3, 0 < orient2 l r (pts j)
  · obtain ⟨j₀, hj₀_mem, hj₀_pos⟩ := hA1
    obtain ⟨c_idx, hc_mem, hc_min⟩ :=
      Finset.exists_min_image S3 (fun j ↦ slope (pts j) r) hS3_ne
    have hc_range := (hS3_mem c_idx).mp hc_mem
    have hj₀_range := (hS3_mem j₀).mp hj₀_mem
    have hl_lt_r : l 0 < r 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
    have hc_lt_r : (pts c_idx) 0 < r 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
    have hj₀_lt_r : (pts j₀) 0 < r 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
    have hslope_eq : ∀ u v : EuclideanSpace ℝ (Fin 2), u 0 < r 0 → v 0 < r 0 →
        orient2 u r v = (r 0 - u 0) * (r 0 - v 0) * (slope u r - slope v r) := by
      intro u v hu hv
      have h1 : r 0 - u 0 ≠ 0 := (sub_pos.mpr hu).ne'
      have h2 : r 0 - v 0 ≠ 0 := (sub_pos.mpr hv).ne'
      simp only [orient2_eq, slope_eq]
      field_simp [h1, h2]; ring
    have hc_above_lr : 0 < orient2 l r (pts c_idx) := by
      have h0 : 0 < (r 0 - l 0) * (r 0 - (pts j₀) 0) * (slope l r - slope (pts j₀) r) :=
        (hslope_eq l (pts j₀) hl_lt_r hj₀_lt_r) ▸ hj₀_pos
      have hsl_j0 : slope (pts j₀) r < slope l r :=
        sub_pos.mp (pos_of_mul_pos_right h0
          (mul_pos (sub_pos.mpr hl_lt_r) (sub_pos.mpr hj₀_lt_r)).le)
      have hsl_c : slope (pts c_idx) r < slope l r := (hc_min j₀ hj₀_mem).trans_lt hsl_j0
      rw [hslope_eq l (pts c_idx) hl_lt_r hc_lt_r]
      exact mul_pos (mul_pos (sub_pos.mpr hl_lt_r) (sub_pos.mpr hc_lt_r)) (sub_pos.mpr hsl_c)
    have hc_min_or : ∀ j : Fin k, m + 1 ≤ j.1 → j.1 ≤ m + 3 → j ≠ c_idx →
        orient2 (pts c_idx) r (pts j) < 0 := by
      intro j hj1 hj2 hne
      have hj_lt_r : (pts j) 0 < r 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
      have hle : slope (pts c_idx) r ≤ slope (pts j) r := hc_min j ((hS3_mem j).mpr ⟨hj1, hj2⟩)
      have hne0 : orient2 (pts c_idx) r (pts j) ≠ 0 :=
        hgen_idx c_idx ⟨m + 4, by omega⟩ j
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          hne.symm (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      rw [hslope_eq (pts c_idx) (pts j) hc_lt_r hj_lt_r] at hne0 ⊢
      have hnonpos : (r 0 - (pts c_idx) 0) * (r 0 - (pts j) 0) *
          (slope (pts c_idx) r - slope (pts j) r) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_pos (sub_pos.mpr hc_lt_r) (sub_pos.mpr hj_lt_r)).le (sub_nonpos.mpr hle)
      exact lt_of_le_of_ne hnonpos hne0
    exact scanStep_caseA1 hgen hKP hFP hKF hpts_K hpts_mono hMY_int hm5 st hS4_bel
      hc_range hc_above_lr hc_min_or
  · -- Branch 2: ALL 3 points of `S3` lie strictly below `ℓ(l, r)`!
    push Not at hA1
    have hS3_bel_lr : ∀ j : Fin k, m + 1 ≤ j.1 → j.1 ≤ m + 3 → orient2 l r (pts j) < 0 := by
      intro j hj1 hj2
      have hle := hA1 j ((hS3_mem j).mpr ⟨hj1, hj2⟩)
      have hne : orient2 l r (pts j) ≠ 0 :=
        hgen_idx ⟨m, by omega⟩ ⟨m + 4, by omega⟩ j
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      exact lt_of_le_of_ne hle hne
    -- Sub-branch 2a: `∃ b < c` in `S3` forming a 4-cup `(l, b, c, r)` → **Case A2-4cup**!
    by_cases hcup : ∃ b c : Fin k, m + 1 ≤ b.1 ∧ b < c ∧ c.1 ≤ m + 3 ∧
        0 < orient2 l (pts b) (pts c) ∧ 0 < orient2 (pts b) (pts c) r
    · obtain ⟨b_idx, c_idx, hb_ge, hbc, hc_le, hcup1, hcup2⟩ := hcup
      -- Pick the third index `a_idx ∈ S3 \ {b_idx, c_idx}`!
      have h3rd : ∃ a_idx : Fin k, (m + 1 ≤ a_idx.1 ∧ a_idx.1 ≤ m + 3) ∧
          a_idx ≠ b_idx ∧ a_idx ≠ c_idx ∧
          (∀ j : Fin k, m + 1 ≤ j.1 → j.1 ≤ m + 3 → j = a_idx ∨ j = b_idx ∨ j = c_idx) := by
        have hbc_cases : (b_idx.1 = m + 1 ∧ c_idx.1 = m + 2) ∨
            (b_idx.1 = m + 1 ∧ c_idx.1 = m + 3) ∨
            (b_idx.1 = m + 2 ∧ c_idx.1 = m + 3) := by
          have : b_idx.1 < c_idx.1 := hbc; omega
        rcases hbc_cases with ⟨hb, hc⟩ | ⟨hb, hc⟩ | ⟨hb, hc⟩
        · refine ⟨i3, ⟨by dsimp [i3]; omega, by dsimp [i3]; omega⟩,
            fun h ↦ by have := congrArg Fin.val h; dsimp [i3] at this; omega,
            fun h ↦ by have := congrArg Fin.val h; dsimp [i3] at this; omega,
            fun j hj1 hj2 ↦ ?_⟩
          by_cases h1 : j.1 = m + 1
          · right; left; exact Fin.ext (by omega)
          · by_cases h2 : j.1 = m + 2
            · right; right; exact Fin.ext (by omega)
            · left; exact Fin.ext (by dsimp [i3]; omega)
        · refine ⟨i2, ⟨by dsimp [i2]; omega, by dsimp [i2]; omega⟩,
            fun h ↦ by have := congrArg Fin.val h; dsimp [i2] at this; omega,
            fun h ↦ by have := congrArg Fin.val h; dsimp [i2] at this; omega,
            fun j hj1 hj2 ↦ ?_⟩
          by_cases h1 : j.1 = m + 1
          · right; left; exact Fin.ext (by omega)
          · by_cases h3 : j.1 = m + 3
            · right; right; exact Fin.ext (by omega)
            · left; exact Fin.ext (by dsimp [i2]; omega)
        · refine ⟨i1, ⟨by dsimp [i1]; omega, by dsimp [i1]; omega⟩,
            fun h ↦ by have := congrArg Fin.val h; dsimp [i1] at this; omega,
            fun h ↦ by have := congrArg Fin.val h; dsimp [i1] at this; omega,
            fun j hj1 hj2 ↦ ?_⟩
          by_cases h2 : j.1 = m + 2
          · right; left; exact Fin.ext (by omega)
          · by_cases h3 : j.1 = m + 3
            · right; right; exact Fin.ext (by omega)
            · left; exact Fin.ext (by dsimp [i1]; omega)
      obtain ⟨a_idx, ha_range, hab_ne, hac_ne, hall3⟩ := h3rd
      exact scanStep_caseA2_4cup hgen hKP hFP hKF hpts_K hpts_surj hpts_mono hMY_int hm5 st
        ha_range hb_ge hbc hc_le hab_ne hac_ne hall3 hcup1 hcup2
    · -- Sub-branch 2b: NO 4-cup `(l, b, c, r)`! Pick `d_idx ∈ S3` minimizing `slope l ·`.
      push Not at hcup
      obtain ⟨d_idx, hd_mem, hd_min⟩ :=
        Finset.exists_min_image S3 (fun j ↦ slope l (pts j)) hS3_ne
      have hd_range := (hS3_mem d_idx).mp hd_mem
      -- Extract the other two indices `e1_idx < e2_idx` in `S3 \ {d_idx}`:
      have h2rem : ∃ e1_idx e2_idx : Fin k,
          (m + 1 ≤ e1_idx.1 ∧ e1_idx.1 ≤ m + 3) ∧ (m + 1 ≤ e2_idx.1 ∧ e2_idx.1 ≤ m + 3) ∧
          e1_idx < e2_idx ∧ d_idx ≠ e1_idx ∧ d_idx ≠ e2_idx ∧
          (∀ j : Fin k, m + 1 ≤ j.1 → j.1 ≤ m + 3 → j = d_idx ∨ j = e1_idx ∨ j = e2_idx) := by
        have hdc : d_idx.1 = m + 1 ∨ d_idx.1 = m + 2 ∨ d_idx.1 = m + 3 := by omega
        rcases hdc with h | h | h
        · refine ⟨i2, i3, ⟨by dsimp [i2]; omega, by dsimp [i2]; omega⟩,
            ⟨by dsimp [i3]; omega, by dsimp [i3]; omega⟩, Fin.mk_lt_mk.mpr (by omega),
            fun e ↦ by have := congrArg Fin.val e; dsimp [i2] at this; omega,
            fun e ↦ by have := congrArg Fin.val e; dsimp [i3] at this; omega,
            fun j hj1 hj2 ↦ ?_⟩
          by_cases h1 : j.1 = m + 1
          · left; exact Fin.ext (by omega)
          · by_cases h2 : j.1 = m + 2
            · right; left; exact Fin.ext (by dsimp [i2]; omega)
            · right; right; exact Fin.ext (by dsimp [i3]; omega)
        · refine ⟨i1, i3, ⟨by dsimp [i1]; omega, by dsimp [i1]; omega⟩,
            ⟨by dsimp [i3]; omega, by dsimp [i3]; omega⟩, Fin.mk_lt_mk.mpr (by omega),
            fun e ↦ by have := congrArg Fin.val e; dsimp [i1] at this; omega,
            fun e ↦ by have := congrArg Fin.val e; dsimp [i3] at this; omega,
            fun j hj1 hj2 ↦ ?_⟩
          by_cases h2 : j.1 = m + 2
          · left; exact Fin.ext (by omega)
          · by_cases h1 : j.1 = m + 1
            · right; left; exact Fin.ext (by dsimp [i1]; omega)
            · right; right; exact Fin.ext (by dsimp [i3]; omega)
        · refine ⟨i1, i2, ⟨by dsimp [i1]; omega, by dsimp [i1]; omega⟩,
            ⟨by dsimp [i2]; omega, by dsimp [i2]; omega⟩, Fin.mk_lt_mk.mpr (by omega),
            fun e ↦ by have := congrArg Fin.val e; dsimp [i1] at this; omega,
            fun e ↦ by have := congrArg Fin.val e; dsimp [i2] at this; omega,
            fun j hj1 hj2 ↦ ?_⟩
          by_cases h3 : j.1 = m + 3
          · left; exact Fin.ext (by omega)
          · by_cases h1 : j.1 = m + 1
            · right; left; exact Fin.ext (by dsimp [i1]; omega)
            · right; right; exact Fin.ext (by dsimp [i2]; omega)
      obtain ⟨e1_idx, e2_idx, he1_range, he2_range, he12, hd_ne_e1, hd_ne_e2, hall3⟩ := h2rem
      set d := pts d_idx
      set e1 := pts e1_idx
      set e2 := pts e2_idx
      have hl_lt_d : l 0 < d 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
      have hd_lt_r : d 0 < r 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
      have he1_lt_e2 : e1 0 < e2 0 := hpts_mono he12
      have hΔ_ldr : 0 < orient2 l d r := by
        have h1 := hS3_bel_lr d_idx hd_range.1 hd_range.2
        have : orient2 l d r = -orient2 l r d := by simp only [orient2_eq]; ring
        linarith
      have hΔ_drl : 0 < orient2 d r l := by
        have : orient2 d r l = orient2 l d r := by simp only [orient2_eq]; ring
        linarith
      -- Prove BOTH `e1` and `e2` lie strictly inside `△ l d r`!
      have hin_tri : ∀ e_idx : Fin k, m + 1 ≤ e_idx.1 → e_idx.1 ≤ m + 3 → e_idx ≠ d_idx →
          0 < orient2 l d (pts e_idx) ∧ 0 < orient2 d r (pts e_idx) ∧
          0 < orient2 r l (pts e_idx) := by
        intro e_idx he1 he2 hne
        have hl_lt_e : l 0 < (pts e_idx) 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
        have he_rl : 0 < orient2 r l (pts e_idx) := by
          have h1 := hS3_bel_lr e_idx he1 he2
          have : orient2 r l (pts e_idx) = -orient2 l r (pts e_idx) := by
            simp only [orient2_eq]; ring
          linarith
        have he_ld : 0 < orient2 l d (pts e_idx) := by
          have hle : slope l d ≤ slope l (pts e_idx) :=
            hd_min e_idx ((hS3_mem e_idx).mpr ⟨he1, he2⟩)
          have hrel : orient2 l d (pts e_idx) =
              (d 0 - l 0) * ((pts e_idx) 0 - l 0) * (slope l (pts e_idx) - slope l d) := by
            have h1 : d 0 - l 0 ≠ 0 := (sub_pos.mpr hl_lt_d).ne'
            have h2 : (pts e_idx) 0 - l 0 ≠ 0 := (sub_pos.mpr hl_lt_e).ne'
            simp only [orient2_eq, slope_eq]; field_simp [h1, h2]
          have hne0 : orient2 l d (pts e_idx) ≠ 0 :=
            hgen_idx ⟨m, by omega⟩ d_idx e_idx
              (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
              (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) hne.symm
          have hnn : 0 ≤ orient2 l d (pts e_idx) :=
            hrel ▸ mul_nonneg (mul_pos (sub_pos.mpr hl_lt_d) (sub_pos.mpr hl_lt_e)).le
              (sub_nonneg.mpr hle)
          exact lt_of_le_of_ne hnn hne0.symm
        have he_dr : 0 < orient2 d r (pts e_idx) := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have he_lt_d : (pts e_idx) 0 < d 0 := hpts_mono hlt
            have hsl_ed_ld : slope (pts e_idx) d < slope l d := by
              have hrel : orient2 l d (pts e_idx) =
                  (d 0 - l 0) * (d 0 - (pts e_idx) 0) * (slope l d - slope (pts e_idx) d) := by
                have h1 : d 0 - l 0 ≠ 0 := (sub_pos.mpr hl_lt_d).ne'
                have h2 : d 0 - (pts e_idx) 0 ≠ 0 := (sub_pos.mpr he_lt_d).ne'
                simp only [orient2_eq, slope_eq]; field_simp [h1, h2]; ring
              have hprod : 0 < (d 0 - l 0) * (d 0 - (pts e_idx) 0) *
                  (slope l d - slope (pts e_idx) d) := hrel ▸ he_ld
              exact sub_pos.mp (pos_of_mul_pos_right hprod
                (mul_pos (sub_pos.mpr hl_lt_d) (sub_pos.mpr he_lt_d)).le)
            have hsl_ld_dr : slope l d < slope d r :=
              (orient2_pos_iff_slope_lt hl_lt_d hd_lt_r).mp hΔ_ldr
            have hrel : orient2 d r (pts e_idx) =
                (r 0 - d 0) * (d 0 - (pts e_idx) 0) * (slope d r - slope (pts e_idx) d) := by
              have h1 : r 0 - d 0 ≠ 0 := (sub_pos.mpr hd_lt_r).ne'
              have h2 : d 0 - (pts e_idx) 0 ≠ 0 := (sub_pos.mpr he_lt_d).ne'
              simp only [orient2_eq, slope_eq]; field_simp [h1, h2]; ring
            rw [hrel]
            exact mul_pos (mul_pos (sub_pos.mpr hd_lt_r) (sub_pos.mpr he_lt_d))
              (sub_pos.mpr (hsl_ed_ld.trans hsl_ld_dr))
          · have hle := hcup d_idx e_idx hd_range.1 hgt he2 he_ld
            have hne0 : orient2 d r (pts e_idx) ≠ 0 :=
              hgen_idx d_idx ⟨m + 4, by omega⟩ e_idx
                (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega) hne.symm
                (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
            have : orient2 d r (pts e_idx) = -orient2 d (pts e_idx) r := by
              simp only [orient2_eq]; ring
            exact lt_of_le_of_ne (by linarith) hne0.symm
        exact ⟨he_ld, he_dr, he_rl⟩
      obtain ⟨he1_ld, he1_dr, he1_rl⟩ := hin_tri e1_idx he1_range.1 he1_range.2 hd_ne_e1.symm
      obtain ⟨he2_ld, he2_dr, he2_rl⟩ := hin_tri e2_idx he2_range.1 he2_range.2 hd_ne_e2.symm
      -- Analyze the signs of `orient2 e1 e2 l`, `orient2 e1 e2 d`, `orient2 e1 e2 r`:
      have ho_l_ne : orient2 e1 e2 l ≠ 0 :=
        hgen_idx e1_idx e2_idx ⟨m, by omega⟩ he12.ne
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      have ho_d_ne : orient2 e1 e2 d ≠ 0 :=
        hgen_idx e1_idx e2_idx d_idx he12.ne hd_ne_e1.symm hd_ne_e2.symm
      have ho_r_ne : orient2 e1 e2 r ≠ 0 :=
        hgen_idx e1_idx e2_idx ⟨m + 4, by omega⟩ he12.ne
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      -- Barycentric identity `w₁ * o_l + w₂ * o_d + w₃ * o_r = 0` rules out `(+,+,+)` and
      -- `(-,-,-)`:
      have hbar_o : orient2 d r e1 * orient2 e1 e2 l + orient2 r l e1 * orient2 e1 e2 d +
          orient2 l d e1 * orient2 e1 e2 r = 0 := by
        simp only [orient2_eq]; ring
      -- Vertical interpolation rules out `(-, +, -)`:
      have hvis_o : (r 0 - l 0) * orient2 e1 e2 d =
          (r 0 - d 0) * orient2 e1 e2 l + (d 0 - l 0) * orient2 e1 e2 r +
          (e2 0 - e1 0) * orient2 l r d := by
        simp only [orient2_eq]; ring
      have hswap : ∀ z : EuclideanSpace ℝ (Fin 2), orient2 e2 e1 z = -orient2 e1 e2 z := fun z ↦ by
        simp only [orient2_eq]; ring
      have hall3_swap : ∀ j : Fin k, m + 1 ≤ j.1 → j.1 ≤ m + 3 →
          j = d_idx ∨ j = e2_idx ∨ j = e1_idx := fun j h1 h2 ↦ by
        rcases hall3 j h1 h2 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      rcases lt_or_gt_of_ne ho_l_ne with hl_neg | hl_pos <;>
        rcases lt_or_gt_of_ne ho_d_ne with hd_neg | hd_pos <;>
        rcases lt_or_gt_of_ne ho_r_ne with hr_neg | hr_pos
      · -- `(-, -, -)`: impossible by `hbar_o`!
        exfalso
        linarith [mul_neg_of_pos_of_neg he1_dr hl_neg, mul_neg_of_pos_of_neg he1_rl hd_neg,
          mul_neg_of_pos_of_neg he1_ld hr_neg]
      · -- `(-, -, +)` → `0 < orient2 e2 e1 l` and `0 < orient2 e2 e1 d` → **Case A2-Tri-R**!
        exact scanStep_caseA2_triR hgen hKP hFP hKF hpts_K hpts_mono hMY_int hm5 st
          hd_range he1_range he2_range hd_ne_e2 hall3 hΔ_ldr he1_ld he1_rl he2_ld he2_dr
          (by rw [hswap]; linarith) (by rw [hswap]; linarith)
      · -- `(-, +, -)`: impossible by `hvis_o`!
        exfalso
        have h1 : orient2 l r d < 0 := hS3_bel_lr d_idx hd_range.1 hd_range.2
        linarith [mul_pos (sub_pos.mpr (hl_lt_d.trans hd_lt_r)) hd_pos,
          mul_neg_of_pos_of_neg (sub_pos.mpr hd_lt_r) hl_neg,
          mul_neg_of_pos_of_neg (sub_pos.mpr hl_lt_d) hr_neg,
          mul_neg_of_pos_of_neg (sub_pos.mpr he1_lt_e2) h1]
      · -- `(-, +, +)` → `0 < orient2 e1 e2 d` and `0 < orient2 e1 e2 r`: **Case A2-Tri-L**.
        exact scanStep_caseA2_triL hgen hKP hFP hKF hpts_K hpts_mono hMY_int hm5 st
          hd_range he2_range he1_range hd_ne_e2 hall3_swap hΔ_drl he2_dr he2_ld he1_dr he1_rl
          hd_pos hr_pos
      · -- `(+, -, -)` → `0 < orient2 e2 e1 d` and `0 < orient2 e2 e1 r`: **Case A2-Tri-L**.
        exact scanStep_caseA2_triL hgen hKP hFP hKF hpts_K hpts_mono hMY_int hm5 st
          hd_range he1_range he2_range hd_ne_e1 hall3 hΔ_drl he1_dr he1_ld he2_dr he2_rl
          (by rw [hswap]; linarith) (by rw [hswap]; linarith)
      · -- `(+, -, +)`: impossible (would make `(l, e1, e2, r)` a 4-cup)!
        exfalso
        have hle12 : 0 < orient2 l e1 e2 := by
          have : orient2 l e1 e2 = orient2 e1 e2 l := by simp only [orient2_eq]; ring
          linarith
        linarith [hcup e1_idx e2_idx he1_range.1 he12 he2_range.2 hle12]
      · -- `(+, +, -)` → `0 < orient2 e1 e2 l` and `0 < orient2 e1 e2 d`: **Case A2-Tri-R**.
        exact scanStep_caseA2_triR hgen hKP hFP hKF hpts_K hpts_mono hMY_int hm5 st
          hd_range he2_range he1_range hd_ne_e1 hall3_swap hΔ_ldr he2_ld he2_rl he1_ld he1_dr
          hl_pos hd_pos
      · -- `(+, +, +)`: impossible by `hbar_o`!
        exfalso
        linarith [mul_pos he1_dr hl_pos, mul_pos he1_rl hd_pos, mul_pos he1_ld hr_pos]

/-- Full 5-point scan step advancing `RainbowScanState` from `m` to `m + 5` under all planar
configurations of the next 5 points (`main.tex:520-532`). -/
theorem scanStep_five {k : ℕ} {hk2 : 2 ≤ k}
    {P K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : InGeneralPosition P)
    (hKP : K ⊆ P) (hFP : F ⊆ P) (hKF : Disjoint K F)
    {pts : Fin k → EuclideanSpace ℝ (Fin 2)} (hpts_K : ∀ i, pts i ∈ K)
    (hpts_surj : ∀ z ∈ K, ∃ i : Fin k, pts i = z)
    (hpts_mono : StrictMono (fun i ↦ (pts i) 0))
    {M_Y : ℝ} (hMY_int : ∀ i j : Fin k, 0 < i.1 → i < j →
      -M_Y < lineInterceptAt ((pts ⟨0, by omega⟩) 0) (pts j) (pts i) ∧
      lineInterceptAt ((pts ⟨0, by omega⟩) 0) (pts j) (pts i) < M_Y)
    {m : ℕ} {hm2 : 2 ≤ m} (hm5 : m + 5 ≤ k)
    (st : RainbowScanState hk2 K F pts M_Y m hm2 (by omega)) :
    Nonempty (RainbowScanState hk2 K F pts M_Y (m + 5) (by omega) hm5) := by
  classical
  set l' := pts ⟨m - 1, by omega⟩
  set l := pts ⟨m, by omega⟩
  let S4 : Finset (Fin k) :=
    {⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩, ⟨m + 3, by omega⟩, ⟨m + 4, by omega⟩}
  have hS4_mem : ∀ j : Fin k, j ∈ S4 ↔ m + 1 ≤ j.1 ∧ j.1 ≤ m + 4 := by
    intro j; simp only [S4, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have hS4_ne : S4.Nonempty := ⟨⟨m + 1, by omega⟩, by simp [S4]⟩
  have hS4_nz : ∀ j : Fin k, m + 1 ≤ j.1 → j.1 ≤ m + 4 → orient2 l' l (pts j) ≠ 0 := by
    intro j hj1 hj2
    exact orient2_ne_zero_of_inGeneralPosition hgen
      (hKP (hpts_K ⟨m - 1, by omega⟩)) (hKP (hpts_K ⟨m, by omega⟩)) (hKP (hpts_K j))
      (fun h ↦ (hpts_mono (Fin.mk_lt_mk.mpr (by omega : m - 1 < m))).ne (congrArg (· 0) h))
      (fun h ↦ (hpts_mono (Fin.mk_lt_mk.mpr (by omega : m - 1 < j.1))).ne (congrArg (· 0) h))
      (fun h ↦ (hpts_mono (Fin.mk_lt_mk.mpr (by omega : m < j.1))).ne (congrArg (· 0) h))
  -- Helper: invoke `scanStep_caseB_upper` whenever `∃ j ∈ S4, 0 < orient2 l' l (pts j)` and
  -- `0 ≤ orient2 (st.T.pos st.vl') (st.T.pos st.vl) l`!
  have hcaseB_direct : ∀ {P' K' F' : Finset (EuclideanSpace ℝ (Fin 2))}
      {pts' : Fin k → EuclideanSpace ℝ (Fin 2)},
      InGeneralPosition P' → K' ⊆ P' → F' ⊆ P' → Disjoint K' F' →
      (∀ i, pts' i ∈ K') → StrictMono (fun i ↦ (pts' i) 0) →
      (∀ i j : Fin k, 0 < i.1 → i < j →
        -M_Y < lineInterceptAt ((pts' ⟨0, by omega⟩) 0) (pts' j) (pts' i) ∧
        lineInterceptAt ((pts' ⟨0, by omega⟩) 0) (pts' j) (pts' i) < M_Y) →
      ∀ (st' : RainbowScanState hk2 K' F' pts' M_Y m hm2 (by omega)),
      (∃ j ∈ S4, 0 < orient2 (pts' ⟨m - 1, by omega⟩) (pts' ⟨m, by omega⟩) (pts' j)) →
      0 ≤ orient2 (st'.T.pos st'.vl') (st'.T.pos st'.vl) (pts' ⟨m, by omega⟩) →
      Nonempty (RainbowScanState hk2 K' F' pts' M_Y (m + 5) (by omega) hm5) := by
    intro P' K' F' pts' hgen' hKP' hFP' hKF' hpts_K' hpts_mono' hMY' st' hex' hup'
    obtain ⟨j₀, hj₀_mem, hj₀_pos⟩ := hex'
    obtain ⟨c_hi, hc_mem, hc_max⟩ :=
      Finset.exists_max_image S4 (fun j ↦ slope (pts' ⟨m, by omega⟩) (pts' j)) hS4_ne
    have hc_range := (hS4_mem c_hi).mp hc_mem
    have hj₀_range := (hS4_mem j₀).mp hj₀_mem
    have hl'_lt_l : (pts' ⟨m - 1, by omega⟩) 0 < (pts' ⟨m, by omega⟩) 0 :=
      hpts_mono' (Fin.mk_lt_mk.mpr (by omega))
    have hl_lt_j0 : (pts' ⟨m, by omega⟩) 0 < (pts' j₀) 0 :=
      hpts_mono' (Fin.mk_lt_mk.mpr (by omega))
    have hl_lt_c : (pts' ⟨m, by omega⟩) 0 < (pts' c_hi) 0 :=
      hpts_mono' (Fin.mk_lt_mk.mpr (by omega))
    have hc_above : 0 < orient2 (pts' ⟨m - 1, by omega⟩) (pts' ⟨m, by omega⟩) (pts' c_hi) := by
      have h1 : slope (pts' ⟨m - 1, by omega⟩) (pts' ⟨m, by omega⟩) <
          slope (pts' ⟨m, by omega⟩) (pts' j₀) :=
        (orient2_pos_iff_slope_lt hl'_lt_l hl_lt_j0).mp hj₀_pos
      have h2 := h1.trans_le (hc_max j₀ hj₀_mem)
      exact (orient2_pos_iff_slope_lt hl'_lt_l hl_lt_c).mpr h2
    have hc_max_or : ∀ j : Fin k, m + 1 ≤ j.1 → j.1 ≤ m + 4 → j ≠ c_hi →
        orient2 (pts' ⟨m, by omega⟩) (pts' c_hi) (pts' j) < 0 := by
      intro j hj1 hj2 hne
      have hl_lt_j : (pts' ⟨m, by omega⟩) 0 < (pts' j) 0 :=
        hpts_mono' (Fin.mk_lt_mk.mpr (by omega))
      have hle : slope (pts' ⟨m, by omega⟩) (pts' j) ≤ slope (pts' ⟨m, by omega⟩) (pts' c_hi) :=
        hc_max j ((hS4_mem j).mpr ⟨hj1, hj2⟩)
      have hrel : orient2 (pts' ⟨m, by omega⟩) (pts' c_hi) (pts' j) =
          ((pts' c_hi) 0 - (pts' ⟨m, by omega⟩) 0) * ((pts' j) 0 - (pts' ⟨m, by omega⟩) 0) *
          (slope (pts' ⟨m, by omega⟩) (pts' j) - slope (pts' ⟨m, by omega⟩) (pts' c_hi)) := by
        have h1 : (pts' c_hi) 0 - (pts' ⟨m, by omega⟩) 0 ≠ 0 := (sub_pos.mpr hl_lt_c).ne'
        have h2 : (pts' j) 0 - (pts' ⟨m, by omega⟩) 0 ≠ 0 := (sub_pos.mpr hl_lt_j).ne'
        simp only [orient2_eq, slope_eq]; field_simp [h1, h2]
      have hne0 : orient2 (pts' ⟨m, by omega⟩) (pts' c_hi) (pts' j) ≠ 0 :=
        orient2_ne_zero_of_inGeneralPosition hgen'
          (hKP' (hpts_K' ⟨m, by omega⟩)) (hKP' (hpts_K' c_hi)) (hKP' (hpts_K' j))
          (fun h ↦ hl_lt_c.ne (congrArg (· 0) h)) (fun h ↦ hl_lt_j.ne (congrArg (· 0) h))
          (fun h ↦ hne.symm (hpts_mono'.injective (congrArg (· 0) h)))
      have hnp : orient2 (pts' ⟨m, by omega⟩) (pts' c_hi) (pts' j) ≤ 0 :=
        hrel ▸ mul_nonpos_of_nonneg_of_nonpos
          (mul_pos (sub_pos.mpr hl_lt_c) (sub_pos.mpr hl_lt_j)).le (sub_nonpos.mpr hle)
      exact lt_of_le_of_ne hnp hne0
    exact scanStep_caseB_upper hgen' hKP' hFP' hKF' hpts_K' hpts_mono' hMY' hm5 st'
      hc_range hc_max_or hc_above hup'
  -- Reflected problem parameters (shared by Case A-above and Case B-lower):
  have hgen_r : InGeneralPosition (P.image reflectY) := inGeneralPosition_image_reflectY hgen
  have hKP_r : K.image reflectY ⊆ P.image reflectY := Finset.image_subset_image hKP
  have hFP_r : F.image reflectY ⊆ P.image reflectY := Finset.image_subset_image hFP
  have hKF_r : Disjoint (K.image reflectY) (F.image reflectY) := by
    rw [Finset.disjoint_left]
    intro z hzK hzF
    rcases Finset.mem_image.mp hzK with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hzF with ⟨b, hb, hEq⟩
    exact Finset.disjoint_left.mp hKF ha (reflectY.injective hEq ▸ hb)
  have hpts_K_r : ∀ i, (reflectY ∘ pts) i ∈ K.image reflectY :=
    fun i ↦ Finset.mem_image_of_mem _ (hpts_K i)
  have hpts_surj_r : ∀ z ∈ K.image reflectY, ∃ i : Fin k, (reflectY ∘ pts) i = z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    obtain ⟨i, rfl⟩ := hpts_surj a ha
    exact ⟨i, rfl⟩
  have hpts_mono_r : StrictMono (fun i ↦ ((reflectY ∘ pts) i) 0) :=
    fun _ _ hij ↦ by simpa only [Function.comp_apply, reflectY_apply_zero] using hpts_mono hij
  have hMY_r : ∀ i j : Fin k, 0 < i.1 → i < j →
      -M_Y < lineInterceptAt (((reflectY ∘ pts) ⟨0, by omega⟩) 0) ((reflectY ∘ pts) j)
        ((reflectY ∘ pts) i) ∧
      lineInterceptAt (((reflectY ∘ pts) ⟨0, by omega⟩) 0) ((reflectY ∘ pts) j)
        ((reflectY ∘ pts) i) < M_Y := by
    intro i j hi hij
    simp only [Function.comp_apply, reflectY_apply_zero, lineInterceptAt_reflectY]
    have h := hMY_int i j hi hij
    exact ⟨by linarith, by linarith⟩
  -- Main dispatch:
  by_cases hpos : ∃ j ∈ S4, 0 < orient2 l' l (pts j)
  · by_cases hneg : ∃ j ∈ S4, orient2 l' l (pts j) < 0
    · -- **Case B**: `S4` has points on BOTH sides of `ℓ(l', l)`!
      by_cases hup : 0 ≤ orient2 (st.T.pos st.vl') (st.T.pos st.vl) l
      · exact hcaseB_direct hgen hKP hFP hKF hpts_K hpts_mono hMY_int st hpos hup
      · push Not at hup
        obtain ⟨j₀, hj₀_mem, hj₀_neg⟩ := hneg
        have hpos_r : ∃ j ∈ S4, 0 < orient2 ((reflectY ∘ pts) ⟨m - 1, by omega⟩)
            ((reflectY ∘ pts) ⟨m, by omega⟩) ((reflectY ∘ pts) j) :=
          ⟨j₀, hj₀_mem, by simp only [Function.comp_apply, orient2_reflectY]; linarith⟩
        have hup_r : 0 ≤ orient2 ((scanState_reflectY st).T.pos (scanState_reflectY st).vl')
            ((scanState_reflectY st).T.pos (scanState_reflectY st).vl)
            ((reflectY ∘ pts) ⟨m, by omega⟩) := by
          rw [scanState_reflectY_pos_vl', scanState_reflectY_pos_vl, Function.comp_apply,
            orient2_reflectY]
          linarith
        obtain ⟨st_next⟩ := hcaseB_direct hgen_r hKP_r hFP_r hKF_r hpts_K_r hpts_mono_r hMY_r
          (scanState_reflectY st) hpos_r hup_r
        exact ⟨scanState_unreflectY st_next⟩
    · -- **Case A (all 4 points strictly above `ℓ(l', l)`)**: reflect via `scanState_reflectY`!
      push Not at hneg
      have hS4_bel_r : ∀ j : Fin k, m + 1 ≤ j.1 → j.1 ≤ m + 4 →
          orient2 ((reflectY ∘ pts) ⟨m - 1, by omega⟩) ((reflectY ∘ pts) ⟨m, by omega⟩)
            ((reflectY ∘ pts) j) < 0 := by
        intro j hj1 hj2
        simp only [Function.comp_apply, orient2_reflectY]
        have hnn := hneg j ((hS4_mem j).mpr ⟨hj1, hj2⟩)
        have hnz := hS4_nz j hj1 hj2
        linarith [lt_of_le_of_ne hnn hnz.symm]
      obtain ⟨st_next⟩ := scanStep_caseA_below hgen_r hKP_r hFP_r hKF_r hpts_K_r hpts_surj_r
        hpts_mono_r hMY_r hm5 (scanState_reflectY st) hS4_bel_r
      exact ⟨scanState_unreflectY st_next⟩
  · -- **Case A (all 4 points strictly below `ℓ(l', l)`)**: direct!
    push Not at hpos
    have hS4_bel : ∀ j : Fin k, m + 1 ≤ j.1 → j.1 ≤ m + 4 → orient2 l' l (pts j) < 0 := by
      intro j hj1 hj2
      exact lt_of_le_of_ne (hpos j ((hS4_mem j).mpr ⟨hj1, hj2⟩)) (hS4_nz j hj1 hj2)
    exact scanStep_caseA_below hgen hKP hFP hKF hpts_K hpts_surj hpts_mono hMY_int hm5 st hS4_bel

/-- Lightweight tail state used to attach the final `w = k - m ≤ 4` points one by one with `+w`
segments and `+0` fork multiplicity. -/
private structure TailScanState {k : ℕ} (hk2 : 2 ≤ k)
    (K F : Finset (EuclideanSpace ℝ (Fin 2)))
    (pts : Fin k → EuclideanSpace ℝ (Fin 2)) (M_Y : ℝ)
    (m s_cap t_cap : ℕ) (hm2 : 2 ≤ m) (hmk : m ≤ k) where
  e : ℕ
  s : ℕ
  T : GeometricTree (Fin (e + 1))
  M : Fin s → TreeSegment (Fin (e + 1))
  hnc : T.IsNoncrossing
  hM : IsSegmentPartition T M
  hs : s ≤ s_cap
  ht : totalForkMultiplicity T M ≤ t_cap
  hcov : ∀ i : Fin k, i.1 < m → pts i ∈ T.pointSet
  hbar : segment ℝ (mkPt ((pts ⟨0, by omega⟩) 0) (-M_Y))
      (mkPt ((pts ⟨0, by omega⟩) 0) M_Y) ⊆ T.pointSet
  vl : Fin (e + 1)
  hvl_pos : T.pos vl = pts ⟨m - 1, by omega⟩
  hleft : ∀ u, u ≠ vl → (T.pos u) 0 < (pts ⟨m - 1, by omega⟩) 0
  hF_no_vert : ∀ q ∈ F, ∀ u : Fin (e + 1), T.pos u ≠ q
  B : Finset (Fin (e + 1) × Fin (e + 1))
  hB_struct : ∀ p ∈ B, p.1 ≠ p.2 ∧
    (∃ w, T.graph.Adj p.2 w ∧ ∀ u, T.graph.Adj p.2 u → u = w) ∧
    (∃ w₁ w₂, T.graph.Adj p.1 w₁ ∧ T.graph.Adj p.1 w₂ ∧ w₁ ≠ w₂) ∧
    segment ℝ (T.pos p.1) (T.pos p.2) ⊆ T.pointSet
  hB_xrange : ∀ p ∈ B, (T.pos p.1) 0 < (pts ⟨m - 1, by omega⟩) 0 ∧
    (T.pos p.2) 0 < (pts ⟨m - 1, by omega⟩) 0
  hB_disj : ∀ p₁ ∈ B, ∀ p₂ ∈ B, p₁ ≠ p₂ →
    Disjoint (segment ℝ (T.pos p₁.1) (T.pos p₁.2)) (segment ℝ (T.pos p₂.1) (T.pos p₂.2))
  hB_leafK : ∀ p ∈ B, T.pos p.2 ∈ K
  hB_noK : ∀ p ∈ B, ∀ z ∈ K, z ∈ segment ℝ (T.pos p.1) (T.pos p.2) → z = T.pos p.2
  hB_noncol : ∀ p ∈ B, ∀ w : Fin (e + 1), T.graph.Adj p.1 w →
    T.pos w ∉ segment ℝ (T.pos p.1) (T.pos p.2) →
    orient2 (T.pos p.1) (T.pos p.2) (T.pos w) ≠ 0
  hF_only_B : ∀ q ∈ F, q ∈ T.pointSet → ∃ p ∈ B, q ∈ openSegment ℝ (T.pos p.1) (T.pos p.2)

private theorem tailStep_one {k : ℕ} {hk2 : 2 ≤ k}
    {P K F : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : InGeneralPosition P) (hKP : K ⊆ P) (hFP : F ⊆ P) (hKF : Disjoint K F)
    {pts : Fin k → EuclideanSpace ℝ (Fin 2)} (hpts_K : ∀ i, pts i ∈ K)
    (hpts_mono : StrictMono (fun i ↦ (pts i) 0)) {M_Y : ℝ}
    {m s_cap t_cap : ℕ} {hm2 : 2 ≤ m} (hm1 : m + 1 ≤ k)
    (st : TailScanState hk2 K F pts M_Y m s_cap t_cap hm2 (by omega)) :
    Nonempty (TailScanState hk2 K F pts M_Y (m + 1) (s_cap + 1) t_cap (by omega) hm1) := by
  classical
  set l' := pts ⟨m - 1, by omega⟩
  set p := pts ⟨m, by omega⟩
  have hl'_eq : st.T.pos st.vl = l' := st.hvl_pos
  have hl'_lt_p : l' 0 < p 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
  have hleft0 : ∀ u, u ≠ st.vl → (st.T.pos u) 0 < (st.T.pos st.vl) 0 := fun u hu ↦
    hl'_eq.symm ▸ st.hleft u hu
  have hinter : segment ℝ (st.T.pos st.vl) p ∩ st.T.pointSet = {st.T.pos st.vl} :=
    seg_right_inter_tree hleft0 (hl'_eq.symm ▸ hl'_lt_p)
  have hsp := attachNewSegAtVertex_spec st.hnc st.hM
    (fun h ↦ hl'_lt_p.ne (hl'_eq ▸ congrArg (· 0) h)) hinter
  let T1 := st.T.addLeaf st.vl p
  let M1 := attachNewSegPart st.M st.vl
  have htf1 : totalForkMultiplicity T1 M1 = totalForkMultiplicity st.T st.M :=
    hsp.2.2.2.2 (rightmost_not_in_openSegment st.hM hleft0)
  have hseg_no_F : ∀ q ∈ F, q ∉ segment ℝ (st.T.pos st.vl) p := by
    intro q hq hqz
    rw [hl'_eq] at hqz
    exact orient2_ne_zero_of_inGeneralPosition hgen
      (hKP (hpts_K ⟨m - 1, by omega⟩)) (hKP (hpts_K ⟨m, by omega⟩)) (hFP hq)
      (fun h ↦ hl'_lt_p.ne (congrArg (· 0) h))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K ⟨m - 1, by omega⟩) (h ▸ hq))
      (fun h ↦ Finset.disjoint_left.mp hKF (hpts_K ⟨m, by omega⟩) (h ▸ hq))
      (orient2_eq_zero_of_mem_segment (orient2_self_outer _ _) (orient2_self_right _ _) hqz)
  have hBF1 := addLeaf_preserve_BF hseg_no_F st.hF_no_vert st.hB_struct st.hB_disj st.hB_leafK
    st.hB_noK st.hB_noncol st.hF_only_B
    (fun pb hpb hEq ↦ (st.hB_xrange pb hpb).2.ne (by rw [hEq]; exact congrArg (· 0) hl'_eq))
    (fun pb hpb hEq ↦ ((st.hB_xrange pb hpb).1.ne (by rw [hEq]; exact congrArg (· 0) hl'_eq)).elim)
  let B1 := st.B.image (Prod.map Fin.castSucc Fin.castSucc)
  exact ⟨{
    e := st.e + 1
    s := st.s + 1
    T := T1
    M := M1
    hnc := hsp.1
    hM := hsp.2.1
    hs := by have := st.hs; omega
    ht := by rw [htf1]; exact st.ht
    hcov := fun i hi ↦ by
      rw [hsp.2.2.1]
      by_cases him : i.1 < m
      · exact Or.inl (st.hcov i him)
      · have hi_eq : i = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hi_eq]; exact Or.inr (right_mem_segment ℝ _ _)
    hbar := st.hbar.trans (hsp.2.2.1 ▸ Set.subset_union_left)
    vl := Fin.last (st.e + 1)
    hvl_pos := by simp only [GeometricTree.addLeaf_pos_last, T1, p]; congr 1
    hleft := fun u hu ↦ Fin.lastCases (fun h ↦ (h rfl).elim) (fun i _ ↦ by
      simp only [GeometricTree.addLeaf_pos_castSucc, T1]
      by_cases hi : i = st.vl
      · rw [hi, hl'_eq]; exact hl'_lt_p
      · exact (st.hleft i hi).trans hl'_lt_p) u hu
    hF_no_vert := hBF1.1
    B := B1
    hB_struct := hBF1.2.1
    hB_xrange := fun pb hpb ↦ by
      rcases Finset.mem_image.mp hpb with ⟨pb0, hpb0, rfl⟩
      simp only [Prod.map_fst, Prod.map_snd, GeometricTree.addLeaf_pos_castSucc, T1]
      exact ⟨(st.hB_xrange pb0 hpb0).1.trans hl'_lt_p, (st.hB_xrange pb0 hpb0).2.trans hl'_lt_p⟩
    hB_disj := hBF1.2.2.1
    hB_leafK := hBF1.2.2.2.1
    hB_noK := hBF1.2.2.2.2.1
    hB_noncol := hBF1.2.2.2.2.2.1
    hF_only_B := hBF1.2.2.2.2.2.2 }⟩

/-- **Master Covering-Tree Scan Theorem (`arXiv:2303.04350`, Section 4)**: given a finite planar set
`P` in general position with distinct `x`-coordinates and any subset `K ⊆ P` with `2 ≤ K.card`,
constructs a noncrossing covering tree `T` for `K` with segment partition `M` of size
`s ≤ ⌈3 * K.card / 5⌉₊ + 2` and `totalForkMultiplicity T M ≤ ⌈K.card / 5⌉₊`, together with
3 non-collinear points in `T.pointSet`, a strictly rightmost vertex `v_right`, and the
pairwise-disjoint set `B` of leaf-ended legs capturing all intersections of `T` with `P \ K`. -/
theorem better_covering_tree_scan {P K : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : InGeneralPosition P) (hdx : DistinctX P) (hKP : K ⊆ P) (hk2 : 2 ≤ K.card) :
    ∃ (e s : ℕ) (T : GeometricTree (Fin (e + 1))) (M : Fin s → TreeSegment (Fin (e + 1)))
      (B : Finset (Fin (e + 1) × Fin (e + 1))) (v_right : Fin (e + 1)),
      T.IsNoncrossing ∧
      IsSegmentPartition T M ∧
      T.Covers K ∧
      s ≤ ⌈(3 * (K.card : ℝ)) / 5⌉₊ + 2 ∧
      totalForkMultiplicity T M ≤ ⌈(K.card : ℝ) / 5⌉₊ ∧
      (∃ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2),
        p₁ ∈ T.pointSet ∧ p₂ ∈ T.pointSet ∧ p₃ ∈ T.pointSet ∧ orient2 p₁ p₂ p₃ ≠ 0) ∧
      (∀ u, u ≠ v_right → (T.pos u) 0 < (T.pos v_right) 0) ∧
      (∀ p ∈ B, p.1 ≠ v_right ∧ p.2 ≠ v_right) ∧
      (∀ q ∈ P \ K, ∀ u, T.pos u ≠ q) ∧
      (∀ p ∈ B, p.1 ≠ p.2 ∧
        (∃ w, T.graph.Adj p.2 w ∧ ∀ u, T.graph.Adj p.2 u → u = w) ∧
        (∃ w₁ w₂, T.graph.Adj p.1 w₁ ∧ T.graph.Adj p.1 w₂ ∧ w₁ ≠ w₂) ∧
        segment ℝ (T.pos p.1) (T.pos p.2) ⊆ T.pointSet) ∧
      (∀ p₁ ∈ B, ∀ p₂ ∈ B, p₁ ≠ p₂ →
        Disjoint (segment ℝ (T.pos p₁.1) (T.pos p₁.2)) (segment ℝ (T.pos p₂.1) (T.pos p₂.2))) ∧
      (∀ p ∈ B, T.pos p.2 ∈ K) ∧
      (∀ p ∈ B, ∀ z ∈ K, z ∈ segment ℝ (T.pos p.1) (T.pos p.2) → z = T.pos p.2) ∧
      (∀ p ∈ B, ∀ w, T.graph.Adj p.1 w →
        T.pos w ∉ segment ℝ (T.pos p.1) (T.pos p.2) →
        orient2 (T.pos p.1) (T.pos p.2) (T.pos w) ≠ 0) ∧
      (∀ q ∈ P \ K, q ∈ T.pointSet → ∃ p ∈ B, q ∈ openSegment ℝ (T.pos p.1) (T.pos p.2)) := by
  classical
  set k := K.card
  set F := P \ K
  have hFP : F ⊆ P := Finset.sdiff_subset
  have hKF : Disjoint K F := Finset.disjoint_sdiff
  have hdx_K : DistinctX K := hdx.subset hKP
  -- Sort `K` strictly by `x`-coordinate:
  let xs : Finset ℝ := K.image (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0)
  have hxs_card : xs.card = k := Finset.card_image_of_injOn (fun a ha b hb h ↦ by
    by_contra hne; exact hdx_K.ne_x ha hb hne h)
  let emb : Fin k ↪o ℝ := xs.orderEmbOfFin hxs_card
  have hemb_mem : ∀ i : Fin k, ∃ p ∈ K, p 0 = emb i := fun i ↦
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem xs hxs_card i)
  let pts : Fin k → EuclideanSpace ℝ (Fin 2) := fun i ↦ Classical.choose (hemb_mem i)
  have hpts_K : ∀ i : Fin k, pts i ∈ K := fun i ↦ (Classical.choose_spec (hemb_mem i)).1
  have hpts_x : ∀ i : Fin k, (pts i) 0 = emb i := fun i ↦ (Classical.choose_spec (hemb_mem i)).2
  have hpts_mono : StrictMono (fun i ↦ (pts i) 0) := fun i j hij ↦ by
    dsimp only; rw [hpts_x i, hpts_x j]; exact emb.strictMono hij
  have hpts_surj : ∀ z ∈ K, ∃ i : Fin k, pts i = z := by
    intro z hz
    have hz_xs : z 0 ∈ xs := Finset.mem_image_of_mem _ hz
    obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin xs hxs_card).symm.subset hz_xs
    refine ⟨i, ?_⟩
    by_contra hne
    exact hdx_K.ne_x (hpts_K i) hz hne ((hpts_x i).trans hi)
  -- Pick `M_Y > 0` bounding `|(pts 0) 1|` and all pairwise `|lineInterceptAt x₀ (pts j) (pts i)|`:
  set x₀ := (pts ⟨0, by omega⟩) 0
  let S_vals : Finset ℝ :=
    {|(pts ⟨0, by omega⟩) 1|} ∪
    (Finset.univ.product Finset.univ).image
      (fun ij : Fin k × Fin k ↦ |lineInterceptAt x₀ (pts ij.2) (pts ij.1)|)
  have hS_ne : S_vals.Nonempty := ⟨|(pts ⟨0, by omega⟩) 1|, by simp [S_vals]⟩
  let M_Y : ℝ := S_vals.max' hS_ne + 1
  have hMY_pos : 0 < M_Y := by
    have h1 : |(pts ⟨0, by omega⟩) 1| ≤ S_vals.max' hS_ne :=
      Finset.le_max' S_vals _ (by simp [S_vals])
    linarith [abs_nonneg ((pts ⟨0, by omega⟩) 1)]
  have hMY_p0 : -M_Y < (pts ⟨0, by omega⟩) 1 ∧ (pts ⟨0, by omega⟩) 1 < M_Y := by
    have h1 : |(pts ⟨0, by omega⟩) 1| < M_Y :=
      lt_of_le_of_lt (Finset.le_max' S_vals _ (by simp [S_vals])) (by dsimp [M_Y]; linarith)
    exact abs_lt.mp h1
  have hMY_int : ∀ i j : Fin k, 0 < i.1 → i < j →
      -M_Y < lineInterceptAt x₀ (pts j) (pts i) ∧ lineInterceptAt x₀ (pts j) (pts i) < M_Y := by
    intro i j _ _
    have hmem : |lineInterceptAt x₀ (pts j) (pts i)| ∈ S_vals :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
    exact abs_lt.mp (lt_of_le_of_lt (Finset.le_max' S_vals _ hmem) (by dsimp [M_Y]; linarith))
  -- Base case `m = 2`:
  obtain ⟨st0⟩ := exists_scanState_base hk2 hgen hdx hKP hFP hKF hpts_K hpts_mono
    hMY_p0.1 hMY_p0.2
  -- Iterate `scanStep_five` for `q = (k - 2) / 5` rounds (`m = 2 + 5 * q`):
  have h5_loop : ∀ q : ℕ, (hq : 2 + 5 * q ≤ k) →
      Nonempty (RainbowScanState hk2 K F pts M_Y (2 + 5 * q) (by omega) hq) := by
    intro q
    induction q with
    | zero => intro _; exact ⟨st0⟩
    | succ q ih =>
      intro hq
      obtain ⟨st_prev⟩ := ih (by omega)
      exact scanStep_five hgen hKP hFP hKF hpts_K hpts_surj hpts_mono hMY_int hq st_prev
  set q := (k - 2) / 5
  have hm0_le : 2 + 5 * q ≤ k := by omega
  obtain ⟨st_mid⟩ := h5_loop q hm0_le
  -- Convert `st_mid` into `TailScanState` and iterate `tailStep_one` for `w = k - (2 + 5 * q) ≤ 4`:
  have htail_init : TailScanState hk2 K F pts M_Y (2 + 5 * q) (3 * q + 2) (q + 1)
      (by omega) hm0_le :=
    { e := st_mid.e
      s := st_mid.s
      T := st_mid.T
      M := st_mid.M
      hnc := st_mid.hnc
      hM := st_mid.hM
      hs := by
        have := st_mid.hs
        have hq_div : (2 + 5 * q - 2) / 5 = q := by omega
        omega
      ht := by
        have := st_mid.ht
        have hq_div : (2 + 5 * q - 2) / 5 = q := by omega
        omega
      hcov := st_mid.hcov
      hbar := st_mid.hbar
      vl := st_mid.vl
      hvl_pos := st_mid.hvl_pos
      hleft := st_mid.hleft
      hF_no_vert := st_mid.hF_no_vert
      B := st_mid.B
      hB_struct := st_mid.hB_struct
      hB_xrange := st_mid.hB_xrange
      hB_disj := st_mid.hB_disj
      hB_leafK := st_mid.hB_leafK
      hB_noK := st_mid.hB_noK
      hB_noncol := st_mid.hB_noncol
      hF_only_B := st_mid.hF_only_B }
  have htail_loop : ∀ w : ℕ, (hw : (2 + 5 * q) + w ≤ k) →
      Nonempty (TailScanState hk2 K F pts M_Y ((2 + 5 * q) + w) (3 * q + 2 + w) (q + 1)
        (by omega) hw) := by
    intro w
    induction w with
    | zero => intro _; exact ⟨htail_init⟩
    | succ w ih =>
      intro hw
      obtain ⟨st_prev⟩ := ih (by omega)
      exact tailStep_one hgen hKP hFP hKF hpts_K hpts_mono hw st_prev
  set w := k - (2 + 5 * q)
  have hw_le4 : w ≤ 4 := by omega
  have hsum_k : (2 + 5 * q) + w = k := by omega
  obtain ⟨st_fin⟩ := htail_loop w (le_of_eq hsum_k)
  -- Verify arithmetic bounds `3 * q + 2 + w ≤ ⌈3 * k / 5⌉₊ + 2` and `q + 1 ≤ ⌈k / 5⌉₊`:
  have hs_ceil : 3 * q + 2 + w ≤ ⌈(3 * (k : ℝ)) / 5⌉₊ + 2 := by
    suffices h : 3 * q + w ≤ ⌈(3 * (k : ℝ)) / 5⌉₊ by omega
    by_cases h0 : 3 * q + w = 0
    · rw [h0]; exact Nat.zero_le _
    · have hlt : (((3 * q + w - 1 : ℕ) : ℝ)) < (3 * (k : ℝ)) / 5 := by
        have hnat : 5 * (3 * q + w - 1) < 3 * k := by omega
        have hreal : (5 : ℝ) * ((3 * q + w - 1 : ℕ) : ℝ) < 3 * (k : ℝ) := by exact_mod_cast hnat
        linarith
      have hceil := Nat.lt_ceil.mpr hlt
      omega
  have ht_ceil : q + 1 ≤ ⌈(k : ℝ) / 5⌉₊ := by
    have hlt : (q : ℝ) < (k : ℝ) / 5 := by
      have hnat : 5 * q < k := by omega
      have hreal : (5 : ℝ) * (q : ℝ) < (k : ℝ) := by exact_mod_cast hnat
      linarith
    have hceil := Nat.lt_ceil.mpr hlt
    omega
  -- Verify 3 non-collinear points on `st_fin.T.pointSet` (barrier endpoints + `pts 1`):
  have hnoncol3 : ∃ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2),
      p₁ ∈ st_fin.T.pointSet ∧ p₂ ∈ st_fin.T.pointSet ∧ p₃ ∈ st_fin.T.pointSet ∧
      orient2 p₁ p₂ p₃ ≠ 0 := by
    refine ⟨mkPt x₀ (-M_Y), mkPt x₀ M_Y, pts ⟨1, by omega⟩,
      st_fin.hbar (left_mem_segment ℝ _ _), st_fin.hbar (right_mem_segment ℝ _ _),
      st_fin.hcov ⟨1, by omega⟩ (by dsimp only; omega), ?_⟩
    have hx₀_lt : x₀ < (pts ⟨1, by omega⟩) 0 := hpts_mono (Fin.mk_lt_mk.mpr (by omega))
    simp only [orient2_eq, mkPt_zero, mkPt_one]
    have hprod : 0 < (2 * M_Y) * ((pts ⟨1, by omega⟩) 0 - x₀) :=
      mul_pos (by linarith) (sub_pos.mpr hx₀_lt)
    linarith
  refine ⟨st_fin.e, st_fin.s, st_fin.T, st_fin.M, st_fin.B, st_fin.vl,
    st_fin.hnc, st_fin.hM, ?_, st_fin.hs.trans hs_ceil, st_fin.ht.trans ht_ceil, hnoncol3,
    fun u hu ↦ st_fin.hvl_pos.symm ▸ st_fin.hleft u hu,
    fun p hp ↦
      ⟨fun h ↦ (st_fin.hB_xrange p hp).1.ne (by rw [h]; exact congrArg (· 0) st_fin.hvl_pos),
       fun h ↦ (st_fin.hB_xrange p hp).2.ne (by rw [h]; exact congrArg (· 0) st_fin.hvl_pos)⟩,
    st_fin.hF_no_vert, st_fin.hB_struct, st_fin.hB_disj, st_fin.hB_leafK, st_fin.hB_noK,
    st_fin.hB_noncol, st_fin.hF_only_B⟩
  rw [GeometricTree.covers_iff]
  intro z hz
  obtain ⟨i, rfl⟩ := hpts_surj z hz
  exact st_fin.hcov i (by omega)

end ScanAssembly

end Papers.arxiv_2303_04350
