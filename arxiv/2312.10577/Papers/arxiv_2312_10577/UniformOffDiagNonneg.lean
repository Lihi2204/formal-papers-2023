module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijie Kong, Hongfei Fu, "A fast fractional
   block-centered finite difference method for two-sided space-fractional diffusion equations on
   general nonuniform grids", arXiv:2312.10577, https://arxiv.org/abs/2312.10577. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10577.UniformGridLaplacian

import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Nonnegativity of Far Off-Diagonal Stiffness Entries

Establishes nonnegativity of the lower off-diagonal entries $B^L_{j, i} \ge 0$ for all
$i + 2 \le j$ in `Papers.arxiv_2312_10577.uniformBL_lower_nonneg`, by representing each entry
as an integral against the piecewise linear hat basis function $\varphi_i$ (using symmetry of the
antisymmetric hat perturbation at $i = 1$ around $a + h / 2$ against a strictly increasing convex
kernel combination $\psi$).

## Main declarations

* `Papers.arxiv_2312_10577.uniformBL_lower_nonneg`: nonnegativity of $B^L_{j, i}$ for all
  $i + 2 \le j$.

## Source correspondence

* Structural positivity analysis for Section 2, Remark 3 in
  `Fast_BCFD.Revision.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_10577

private lemma second_diff_pos_of_strictMono_deriv {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) (hderiv : ∀ u ∈ Set.Ioi 0, HasDerivAt f (f' u) u)
    (hmono : StrictMonoOn f' (Set.Ioi 0)) {u h : ℝ} (hu : 0 < u) (hh : 0 < h) :
    0 < f (u + 2 * h) - 2 * f (u + h) + f u := by
  have h1 : ContinuousOn f (Set.Icc u (u + h)) :=
    hf.mono fun x hx ↦ Set.mem_Ioi.mpr (lt_of_lt_of_le hu hx.1)
  have hd1 : ∀ x ∈ Set.Ioo u (u + h), HasDerivAt f (f' x) x :=
    fun x hx ↦ hderiv x (Set.mem_Ioi.mpr (lt_trans hu hx.1))
  obtain ⟨ξ₁, hξ₁, hslope1⟩ := exists_hasDerivAt_eq_slope f f' (by linarith) h1 hd1
  have h2 : ContinuousOn f (Set.Icc (u + h) (u + 2 * h)) :=
    hf.mono fun x hx ↦ Set.mem_Ioi.mpr (by linarith [hx.1])
  have hd2 : ∀ x ∈ Set.Ioo (u + h) (u + 2 * h), HasDerivAt f (f' x) x :=
    fun x hx ↦ hderiv x (Set.mem_Ioi.mpr (by linarith [hx.1]))
  obtain ⟨ξ₂, hξ₂, hslope2⟩ := exists_hasDerivAt_eq_slope f f' (by linarith) h2 hd2
  have hξ : f' ξ₁ < f' ξ₂ := hmono (Set.mem_Ioi.mpr (lt_trans hu hξ₁.1))
    (Set.mem_Ioi.mpr (by linarith [hξ₂.1])) (lt_trans hξ₁.2 hξ₂.1)
  have hdiv : (f (u + h) - f u) / h < (f (u + 2 * h) - f (u + h)) / h := by
    rw [show u + h - u = h by ring] at hslope1
    rw [show u + 2 * h - (u + h) = h by ring] at hslope2
    linarith
  have hmul := (div_lt_div_iff_of_pos_right hh).mp hdiv
  linarith

private lemma hat_vanishes_on_right {M : ℕ} (G : NonuniformGrid M) {i : Fin M}
    (hi : i.1 + 2 < M) {t : ℝ}
    (ht1 : G.staggeredNode ⟨i.1 + 1, by omega⟩ ≤ t) :
    G.piecewiseLinearInterp (Pi.single i 1) t = 0 := by
  have hM := G.hM
  let v : Fin M → ℝ := Pi.single i 1
  rcases le_or_gt (G.staggeredNode ⟨M - 1, by omega⟩) t with hR | hL
  · rw [G.piecewiseLinearInterp_eq_right v hR]
    have hv1 : v ⟨M - 1, by omega⟩ = 0 := by
      dsimp [v]; rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp; omega))]
    have hv2 : v ⟨M - 2, by omega⟩ = 0 := by
      dsimp [v]; rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp; omega))]
    have hext : G.extrapRight v = 0 := by
      rw [G.extrapRight_def, hv1, hv2]; simp
    rw [hv1, hext]; ring
  · let S : Finset (Fin M) := Finset.univ.filter (fun m : Fin M ↦ G.staggeredNode m ≤ t)
    have hS_ne : S.Nonempty :=
      ⟨⟨i.1 + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1⟩⟩
    let m := S.max' hS_ne
    have hm_mem := Finset.mem_filter.mp (S.max'_mem hS_ne)
    have hm_le : G.staggeredNode m ≤ t := hm_mem.2
    have hm_ge : i.1 + 1 ≤ m.1 := Fin.mk_le_mk.mp (S.le_max' ⟨i.1 + 1, by omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1⟩))
    have hm_lt : m.1 < M - 1 := by
      by_contra hge
      have hm_eq : m = ⟨M - 1, by omega⟩ := Fin.ext (by have := m.isLt; dsimp only; omega)
      rw [hm_eq] at hm_le
      linarith
    have hm1_gt : t < G.staggeredNode ⟨m.1 + 1, by omega⟩ := by
      by_contra hle
      push Not at hle
      have hmem : ⟨m.1 + 1, by omega⟩ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      have := S.le_max' ⟨m.1 + 1, by omega⟩ hmem
      change m.1 + 1 ≤ m.1 at this
      omega
    rw [G.piecewiseLinearInterp_eq_interior v ⟨m.1, by omega⟩ hm_le hm1_gt.le]
    have hv1 : v ⟨m.1, by omega⟩ = 0 := by
      dsimp [v]; rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp; omega))]
    have hv2 : v ⟨m.1 + 1, by omega⟩ = 0 := by
      dsimp [v]; rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp; omega))]
    rw [hv1, hv2]; ring

private lemma piecewiseLinearInterp_nonneg_of_Icc {M : ℕ} (G : NonuniformGrid M) (v : Fin M → ℝ)
    (hext : 0 ≤ G.extrapLeft v) (hv : ∀ k : Fin M, 0 ≤ v k) {t : ℝ} (ht1 : G.a ≤ t)
    (ht2 : t ≤ G.staggeredNode ⟨M - 1, by have := G.hM; omega⟩) :
    0 ≤ G.piecewiseLinearInterp v t := by
  have hM := G.hM
  rcases le_or_gt t (G.staggeredNode ⟨0, by omega⟩) with hL | hR
  · rw [G.piecewiseLinearInterp_eq_left v hL]
    exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hL) hext)
      (mul_nonneg (sub_nonneg.mpr ht1) (hv _))) G.staggeredStepLeft_pos.le
  · let S : Finset (Fin M) := Finset.univ.filter (fun m : Fin M ↦ G.staggeredNode m ≤ t)
    have hS_ne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR.le⟩⟩
    let m := S.max' hS_ne
    have hm_le : G.staggeredNode m ≤ t := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
    by_cases hm_last : m.1 = M - 1
    · have hm_eq : m = ⟨M - 1, by omega⟩ := Fin.ext hm_last
      have ht_eq : t = G.staggeredNode ⟨M - 1, by omega⟩ := le_antisymm ht2 (hm_eq ▸ hm_le)
      rw [ht_eq, G.piecewiseLinearInterp_staggeredNode]
      exact hv _
    · have hm_lt : m.1 < M - 1 := by omega
      have hm1_gt : t < G.staggeredNode ⟨m.1 + 1, by omega⟩ := by
        by_contra hle
        push Not at hle
        have := S.le_max' ⟨m.1 + 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        change m.1 + 1 ≤ m.1 at this
        omega
      rw [G.piecewiseLinearInterp_eq_interior v ⟨m.1, hm_lt⟩ hm_le hm1_gt.le]
      exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hm1_gt.le) (hv _))
        (mul_nonneg (sub_nonneg.mpr hm_le) (hv _)))
        (G.staggeredStepInterior_pos ⟨m.1, hm_lt⟩).le

private lemma hat_nonneg_of_ne_one (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {i : Fin M}
    (hi1 : i.1 ≠ 1) {t : ℝ} (ht1 : a ≤ t)
    (ht2 : t ≤ (NonuniformGrid.uniform a b hab M hM).staggeredNode ⟨M - 1, by omega⟩) :
    0 ≤ (NonuniformGrid.uniform a b hab M hM).piecewiseLinearInterp (Pi.single i 1) t := by
  let G := NonuniformGrid.uniform a b hab M hM
  let h := (b - a) / (M : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (by omega))
  have hext : 0 ≤ G.extrapLeft (Pi.single i 1) := by
    rw [G.extrapLeft_def]
    have hc0 : G.cellSize ⟨0, by omega⟩ = h :=
      NonuniformGrid.cellSize_uniform_eq a b hab M hM _
    have hc1 : G.cellSize ⟨1, by omega⟩ = h :=
      NonuniformGrid.cellSize_uniform_eq a b hab M hM _
    have hv1 : (Pi.single i (1 : ℝ) : Fin M → ℝ) ⟨1, by omega⟩ = 0 :=
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp only; exact Ne.symm hi1)) 1
    have hv0 : 0 ≤ (Pi.single i (1 : ℝ) : Fin M → ℝ) ⟨0, by omega⟩ := by
      by_cases hi0 : i = ⟨0, by omega⟩
      · simp [hi0]
      · simp [Pi.single_eq_of_ne (Ne.symm hi0)]
    rw [hc0, hc1, hv1]
    have : ((2 * h + h) * (Pi.single i (1 : ℝ) : Fin M → ℝ) ⟨0, by omega⟩ - h * 0) / (h + h) =
        (3 / 2 : ℝ) * (Pi.single i (1 : ℝ) : Fin M → ℝ) ⟨0, by omega⟩ := by
      field_simp [hh_pos.ne']; ring
    rw [this]
    positivity
  have hv : ∀ k : Fin M, 0 ≤ (Pi.single i (1 : ℝ) : Fin M → ℝ) k := fun k ↦ by
    by_cases hk : k = i <;> simp [hk]
  exact piecewiseLinearInterp_nonneg_of_Icc G (Pi.single i 1) hext hv ht1 ht2

private lemma hat1_eq_on_left (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 3 ≤ M) {t : ℝ}
    (ht2 : t ≤ a + (b - a) / (M : ℝ)) :
    (NonuniformGrid.uniform a b hab M (by omega)).piecewiseLinearInterp
        (Pi.single ⟨1, by omega⟩ 1) t =
      (t - a) / ((b - a) / (M : ℝ)) - 1 / 2 := by
  let G := NonuniformGrid.uniform a b hab M (by omega)
  let h := (b - a) / (M : ℝ)
  let v : Fin M → ℝ := Pi.single ⟨1, by omega⟩ 1
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (by omega))
  have hh_ne : h ≠ 0 := hh_pos.ne'
  have hx0 : G.staggeredNode ⟨0, by omega⟩ = a + h / 2 := by
    rw [staggeredNode_uniform_eq]; simp only [Nat.cast_zero]; ring
  have hx1 : G.staggeredNode ⟨1, by omega⟩ = a + 3 / 2 * h := by
    rw [staggeredNode_uniform_eq]; simp only [Nat.cast_one]; ring
  have hc0 : G.cellSize ⟨0, by omega⟩ = h :=
    NonuniformGrid.cellSize_uniform_eq a b hab M (by omega) _
  have hc1 : G.cellSize ⟨1, by omega⟩ = h :=
    NonuniformGrid.cellSize_uniform_eq a b hab M (by omega) _
  have hext : G.extrapLeft v = -1 / 2 := by
    rw [G.extrapLeft_def, hc0, hc1]
    have hv0 : v ⟨0, by omega⟩ = 0 :=
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp only; omega)) 1
    have hv1 : v ⟨1, by omega⟩ = 1 := Pi.single_eq_same _ _
    rw [hv0, hv1]; field_simp [hh_ne]; ring
  have hv0 : v ⟨0, by omega⟩ = 0 :=
    Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp only; omega)) 1
  have hv1 : v ⟨1, by omega⟩ = 1 := Pi.single_eq_same _ _
  rcases le_or_gt t (a + h / 2) with hL | hR
  · rw [G.piecewiseLinearInterp_eq_left v (hx0.symm ▸ hL), G.staggeredStepLeft_eq_half,
      hc0, hx0, hext, hv0]
    change ((a + h / 2 - t) * (-1 / 2) + (t - a) * 0) / (h / 2) = (t - a) / h - 1 / 2
    field_simp [hh_ne]; ring
  · have ht_le_x1 : t ≤ G.staggeredNode ⟨1, by omega⟩ := by rw [hx1]; linarith
    rw [G.piecewiseLinearInterp_eq_interior v ⟨0, by omega⟩ (hx0.symm ▸ hR.le) ht_le_x1,
      G.staggeredStepInterior_eq_avg, hc0, hc1, hx0, hx1, hv0, hv1]
    dsimp only [h]
    field_simp [sub_ne_zero.mpr hab.ne', show (M : ℝ) ≠ 0 by positivity]
    ring

private lemma hat1_nonneg_on_right (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 3 ≤ M) {t : ℝ}
    (ht1 : a + (b - a) / (M : ℝ) ≤ t)
    (ht2 : t ≤ (NonuniformGrid.uniform a b hab M (by omega)).staggeredNode ⟨2, by omega⟩) :
    0 ≤ (NonuniformGrid.uniform a b hab M (by omega)).piecewiseLinearInterp
        (Pi.single ⟨1, by omega⟩ 1) t := by
  let G := NonuniformGrid.uniform a b hab M (by omega)
  let h := (b - a) / (M : ℝ)
  let v : Fin M → ℝ := Pi.single ⟨1, by omega⟩ 1
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (by omega))
  have hx1 : G.staggeredNode ⟨1, by omega⟩ = a + 3 / 2 * h := by
    rw [staggeredNode_uniform_eq]; simp only [Nat.cast_one]; ring
  rcases le_or_gt t (a + h) with hL | hR
  · obtain rfl : t = a + h := le_antisymm hL ht1
    rw [hat1_eq_on_left a b hab hM le_rfl]
    rw [add_sub_cancel_left,
      div_self (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (by omega))).ne']
    norm_num
  · rcases le_or_gt t (G.staggeredNode ⟨1, by omega⟩) with h1 | h2
    · by_cases ha_le : t ≤ a + h
      · rw [hat1_eq_on_left a b hab hM ha_le]
        have : 1 ≤ (t - a) / h := (one_le_div hh_pos).mpr (by linarith)
        linarith
      · push Not at ha_le
        have hstep := G.staggeredStepInterior_pos ⟨0, by omega⟩
        have hx0 : G.staggeredNode ⟨0, by omega⟩ = a + h / 2 := by
          rw [staggeredNode_uniform_eq]; simp only [Nat.cast_zero]; ring
        rw [G.piecewiseLinearInterp_eq_interior v ⟨0, by omega⟩ (by rw [hx0]; linarith) h1]
        have hv0 : v ⟨0, by omega⟩ = 0 :=
          Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp only; omega)) 1
        have hv1 : v ⟨1, by omega⟩ = 1 := Pi.single_eq_same _ _
        rw [hv0, hv1]
        refine div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr h1) le_rfl)
          (mul_nonneg (by rw [hx0]; linarith) zero_le_one)) hstep.le
    · rw [G.piecewiseLinearInterp_eq_interior v ⟨1, by omega⟩ h2.le ht2]
      have hv1 : v ⟨1, by omega⟩ = 1 := Pi.single_eq_same _ _
      have hv2 : v ⟨2, by omega⟩ = 0 :=
        Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp only; omega)) 1
      rw [hv1, hv2]
      exact div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ht2) zero_le_one)
        (mul_nonneg (sub_nonneg.mpr h2.le) le_rfl))
        (G.staggeredStepInterior_pos ⟨1, by omega⟩).le

private lemma uniformQL_single_eq_Ioo {M : ℕ} (G : NonuniformGrid M) {α : ℝ}
    (hα2 : α < 2) {i k : Fin M} (hi : i.1 + 2 < M) (hik : i.1 + 1 ≤ k.1) :
    let xNext := G.staggeredNode ⟨i.1 + 1, by omega⟩
    let phi := G.piecewiseLinearInterp (Pi.single i 1)
    qL G α k i = (1 / Real.Gamma (2 - α)) *
        ∫ t in Set.Ioo G.a xNext, (G.staggeredNode k - t) ^ (1 - α) * phi t ∧
      MeasureTheory.IntegrableOn
        (fun t ↦ (G.staggeredNode k - t) ^ (1 - α) * phi t) (Set.Ioo G.a xNext) := by
  intro xNext phi
  have hβ : 0 < 2 - α := sub_pos.mpr hα2
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos hβ
  have hxNext_gt : G.a < xNext := (G.staggeredNode_mem_Ioo ⟨i.1 + 1, by omega⟩).1
  have hxNext_le : xNext ≤ G.staggeredNode k :=
    G.strictMono_staggeredNode.monotone (Fin.mk_le_mk.mpr hik)
  have hq : qL G α k i = directLeftFracApprox G α (Pi.single i 1) k := by
    rw [directLeftFracApprox_def, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hni; exact absurd (Finset.mem_univ i) hni
  have hrl := riemannLiouvilleIntegral_piecewiseLinearInterp_eq G hα2 (Pi.single i 1) k
  rw [← hq, MeasureTheory.riemannLiouvilleIntegral_def] at hrl
  have hint_full : MeasureTheory.IntegrableOn
      (fun t ↦ ((G.staggeredNode k - t) ^ (2 - α - 1) / Real.Gamma (2 - α)) • phi t)
      (Set.Ioo G.a (G.staggeredNode k)) := by
    rw [← MeasureTheory.riemannLiouvilleIntegrable_iff]
    exact MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hβ
      (G.continuous_piecewiseLinearInterp (Pi.single i 1)).continuousOn
  have hint_sub : MeasureTheory.IntegrableOn
      (fun t ↦ ((G.staggeredNode k - t) ^ (1 - α) / Real.Gamma (2 - α)) * phi t)
      (Set.Ioo G.a xNext) := by
    have hsub : Set.Ioo G.a xNext ⊆ Set.Ioo G.a (G.staggeredNode k) :=
      Set.Ioo_subset_Ioo_right hxNext_le
    simpa [show 2 - α - 1 = 1 - α by ring, smul_eq_mul] using hint_full.mono_set hsub
  have hint_tail : MeasureTheory.IntegrableOn
      (fun t ↦ ((G.staggeredNode k - t) ^ (2 - α - 1) / Real.Gamma (2 - α)) • phi t)
      (Set.Ico xNext (G.staggeredNode k)) :=
    hint_full.mono_set (Set.Ico_subset_Ioo_left hxNext_gt)
  have hsplit : (∫ t in Set.Ioo G.a (G.staggeredNode k),
        ((G.staggeredNode k - t) ^ (2 - α - 1) / Real.Gamma (2 - α)) • phi t) =
      (∫ t in Set.Ioo G.a xNext,
        ((G.staggeredNode k - t) ^ (1 - α) / Real.Gamma (2 - α)) * phi t) +
      (∫ t in Set.Ico xNext (G.staggeredNode k),
        ((G.staggeredNode k - t) ^ (2 - α - 1) / Real.Gamma (2 - α)) • phi t) := by
    have hunion : Set.Ioo G.a xNext ∪ Set.Ico xNext (G.staggeredNode k) =
        Set.Ioo G.a (G.staggeredNode k) := Set.Ioo_union_Ico_eq_Ioo hxNext_gt hxNext_le
    have hdisj : Disjoint (Set.Ioo G.a xNext) (Set.Ico xNext (G.staggeredNode k)) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_le_of_gt hx1.2 hx2.1
    rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ico _ hint_tail]
    · simp only [show 2 - α - 1 = 1 - α by ring, smul_eq_mul]
    · simpa [show 2 - α - 1 = 1 - α by ring, smul_eq_mul] using hint_sub
  have htail_zero : (∫ t in Set.Ico xNext (G.staggeredNode k),
      ((G.staggeredNode k - t) ^ (2 - α - 1) / Real.Gamma (2 - α)) • phi t) = 0 := by
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    dsimp only [phi]
    rw [hat_vanishes_on_right G hi ht.1, smul_zero]
  have hpull : (∫ t in Set.Ioo G.a xNext,
        ((G.staggeredNode k - t) ^ (1 - α) / Real.Gamma (2 - α)) * phi t) =
      (1 / Real.Gamma (2 - α)) *
        ∫ t in Set.Ioo G.a xNext, (G.staggeredNode k - t) ^ (1 - α) * phi t := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
  have hint_clean : MeasureTheory.IntegrableOn
      (fun t ↦ (G.staggeredNode k - t) ^ (1 - α) * phi t) (Set.Ioo G.a xNext) := by
    refine MeasureTheory.IntegrableOn.congr_fun (hint_sub.const_mul (Real.Gamma (2 - α)))
      (fun t _ ↦ ?_) measurableSet_Ioo
    field_simp [hG2.ne']
  refine ⟨?_, hint_clean⟩
  rw [← hrl, hsplit, htail_zero, add_zero, hpull]

private lemma psi_pos_and_strictMono_interior {M : ℕ} (G : NonuniformGrid M) {α : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (h : ℝ) (hh : 0 < h)
    (hx_step : ∀ k : Fin M, G.staggeredNode k = G.a + ((k.1 : ℝ) + 1 / 2) * h)
    {j : Fin M} (hj : 1 ≤ j.1) (hjM : j.1 + 1 < M) :
    let psi := fun t ↦ (G.staggeredNode ⟨j.1 + 1, hjM⟩ - t) ^ (1 - α) -
      2 * (G.staggeredNode j - t) ^ (1 - α) + (G.staggeredNode ⟨j.1 - 1, by omega⟩ - t) ^ (1 - α)
    (∀ t < G.staggeredNode ⟨j.1 - 1, by omega⟩, 0 < psi t) ∧
    StrictMonoOn psi (Set.Iio (G.staggeredNode ⟨j.1 - 1, by omega⟩)) := by
  intro psi
  let xjm := G.staggeredNode ⟨j.1 - 1, by omega⟩
  have hxj : G.staggeredNode j = xjm + h := by
    dsimp only [xjm]; rw [hx_step j, hx_step ⟨j.1 - 1, by omega⟩]
    dsimp only; rw [Nat.cast_sub hj]; push_cast; ring
  have hxj1 : G.staggeredNode ⟨j.1 + 1, hjM⟩ = xjm + 2 * h := by
    dsimp only [xjm]; rw [hx_step ⟨j.1 + 1, hjM⟩, hx_step ⟨j.1 - 1, by omega⟩]
    dsimp only; rw [Nat.cast_sub hj]; push_cast; ring
  have hpsi_eq : ∀ t, psi t =
      (xjm - t + 2 * h) ^ (1 - α) - 2 * (xjm - t + h) ^ (1 - α) + (xjm - t) ^ (1 - α) := by
    intro t
    dsimp only [psi]
    rw [hxj1, hxj, show G.staggeredNode ⟨j.1 - 1, by omega⟩ = xjm from rfl]
    ring_nf
  have hf_cont : ContinuousOn (fun s : ℝ ↦ s ^ (1 - α)) (Set.Ioi 0) :=
    ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (Set.mem_Ioi.mp hs).ne'
  have hf_deriv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun s : ℝ ↦ s ^ (1 - α)) ((1 - α) * s ^ (-α)) s := fun s hs ↦ by
    have hd := (hasDerivAt_id' s).rpow_const (p := 1 - α) (Or.inl (Set.mem_Ioi.mp hs).ne')
    simpa [show 1 - α - 1 = -α by ring] using hd
  have hf_mono : StrictMonoOn (fun s : ℝ ↦ (1 - α) * s ^ (-α)) (Set.Ioi 0) := by
    intro s hs t ht hst
    have hlt : t ^ (-α) < s ^ (-α) :=
      Real.rpow_lt_rpow_of_neg (Set.mem_Ioi.mp hs) hst (by linarith)
    nlinarith [show 1 - α < 0 by linarith]
  have hpos : ∀ t < xjm, 0 < psi t := fun t ht ↦ by
    rw [hpsi_eq]
    exact second_diff_pos_of_strictMono_deriv hf_cont hf_deriv hf_mono (sub_pos.mpr ht) hh
  have hxjm_lt_jp : xjm < G.staggeredNode ⟨j.1 + 1, hjM⟩ :=
    G.strictMono_staggeredNode (Fin.mk_lt_mk.mpr (by omega))
  have hpsi_cont : ContinuousOn psi (Set.Iio xjm) := by
    refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
    · exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun t ht ↦
        Or.inl (ne_of_gt (by linarith [Set.mem_Iio.mp ht, hxjm_lt_jp]))
    · exact ContinuousOn.mul continuousOn_const
        (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun t ht ↦ Or.inl (ne_of_gt (by linarith [Set.mem_Iio.mp ht, hxj])))
    · exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun t ht ↦
        Or.inl (sub_pos.mpr (Set.mem_Iio.mp ht)).ne'
  have hpsi_deriv_pos : ∀ t ∈ interior (Set.Iio xjm), 0 < deriv psi t := fun t ht ↦ by
    rw [interior_Iio] at ht
    have hu : 0 < xjm - t := sub_pos.mpr (Set.mem_Iio.mp ht)
    have hsub_deriv : ∀ c : ℝ, HasDerivAt (fun s ↦ c - s) (-1) t := fun c ↦ by
      simpa only [zero_sub] using (hasDerivAt_const t c).fun_sub (hasDerivAt_id' t)
    have h1 : HasDerivAt (fun s ↦ (G.staggeredNode ⟨j.1 + 1, hjM⟩ - s) ^ (1 - α))
        (-(1 - α) * (xjm - t + 2 * h) ^ (-α)) t := by
      have hd := (hsub_deriv (G.staggeredNode ⟨j.1 + 1, hjM⟩)).rpow_const (p := 1 - α)
        (Or.inl (ne_of_gt (by rw [hxj1]; linarith)))
      convert hd using 1
      rw [hxj1, show 1 - α - 1 = -α by ring]; ring
    have h2 : HasDerivAt (fun s ↦ 2 * (G.staggeredNode j - s) ^ (1 - α))
        (2 * (-(1 - α) * (xjm - t + h) ^ (-α))) t := by
      have hd := ((hsub_deriv (G.staggeredNode j)).rpow_const (p := 1 - α)
        (Or.inl (ne_of_gt (by rw [hxj]; linarith)))).const_mul 2
      convert hd using 1
      rw [hxj, show 1 - α - 1 = -α by ring]; ring
    have h3 : HasDerivAt (fun s ↦ (G.staggeredNode ⟨j.1 - 1, by omega⟩ - s) ^ (1 - α))
        (-(1 - α) * (xjm - t) ^ (-α)) t := by
      have hd := (hsub_deriv xjm).rpow_const (p := 1 - α) (Or.inl hu.ne')
      convert hd using 1
      rw [show 1 - α - 1 = -α by ring]; ring
    have htot := (h1.sub h2).add h3
    change HasDerivAt psi _ t at htot
    rw [htot.deriv]
    have hg_cont : ContinuousOn (fun s : ℝ ↦ s ^ (-α)) (Set.Ioi 0) :=
      ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (Set.mem_Ioi.mp hs).ne'
    have hg_deriv : ∀ s ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun s : ℝ ↦ s ^ (-α)) ((-α) * s ^ (-α - 1)) s := fun s hs ↦ by
      convert (hasDerivAt_id' s).rpow_const (p := -α) (Or.inl (Set.mem_Ioi.mp hs).ne') using 1
      ring
    have hg_mono : StrictMonoOn (fun s : ℝ ↦ (-α) * s ^ (-α - 1)) (Set.Ioi 0) := by
      intro s hs t' ht' hst
      have hlt : t' ^ (-α - 1) < s ^ (-α - 1) :=
        Real.rpow_lt_rpow_of_neg (Set.mem_Ioi.mp hs) hst (by linarith)
      nlinarith
    have hd2 := second_diff_pos_of_strictMono_deriv hg_cont hg_deriv hg_mono hu hh
    have hcoeff : 0 < α - 1 := sub_pos.mpr hα1
    have hfac : -(1 - α) * (xjm - t + 2 * h) ^ (-α) -
          2 * (-(1 - α) * (xjm - t + h) ^ (-α)) + -(1 - α) * (xjm - t) ^ (-α) =
        (α - 1) * ((xjm - t + 2 * h) ^ (-α) - 2 * (xjm - t + h) ^ (-α) + (xjm - t) ^ (-α)) := by
      ring
    rw [hfac]
    exact mul_pos hcoeff hd2
  exact ⟨hpos, strictMonoOn_of_deriv_pos (convex_Iio xjm) hpsi_cont hpsi_deriv_pos⟩

private lemma psi_pos_and_strictMono_last {M : ℕ} (G : NonuniformGrid M) {α : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) {j : Fin M} (hj : 1 ≤ j.1) :
    let psi := fun t ↦ (G.staggeredNode ⟨j.1 - 1, by omega⟩ - t) ^ (1 - α) -
      (G.staggeredNode j - t) ^ (1 - α)
    (∀ t < G.staggeredNode ⟨j.1 - 1, by omega⟩, 0 < psi t) ∧
    StrictMonoOn psi (Set.Iio (G.staggeredNode ⟨j.1 - 1, by omega⟩)) := by
  intro psi
  let xjm := G.staggeredNode ⟨j.1 - 1, by omega⟩
  have hlt : xjm < G.staggeredNode j := G.strictMono_staggeredNode (Fin.mk_lt_mk.mpr (by omega))
  have hpos : ∀ t < xjm, 0 < psi t := fun t ht ↦ by
    have h1 : 0 < xjm - t := sub_pos.mpr ht
    have h2 : xjm - t < G.staggeredNode j - t := sub_lt_sub_right hlt t
    exact sub_pos.mpr (Real.rpow_lt_rpow_of_neg h1 h2 (by linarith))
  have hcont : ContinuousOn psi (Set.Iio xjm) := by
    refine ContinuousOn.sub ?_ ?_
    · exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun t ht ↦
        Or.inl (sub_pos.mpr (Set.mem_Iio.mp ht)).ne'
    · exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun t ht ↦
        Or.inl (sub_pos.mpr ((Set.mem_Iio.mp ht).trans hlt)).ne'
  have hderiv : ∀ t ∈ interior (Set.Iio xjm), 0 < deriv psi t := fun t ht ↦ by
    rw [interior_Iio] at ht
    have hsub_deriv : ∀ c : ℝ, HasDerivAt (fun s ↦ c - s) (-1) t := fun c ↦ by
      simpa only [zero_sub] using (hasDerivAt_const t c).fun_sub (hasDerivAt_id' t)
    have h1 := (hsub_deriv xjm).rpow_const (p := 1 - α)
      (Or.inl (sub_pos.mpr (Set.mem_Iio.mp ht)).ne')
    have h2 := (hsub_deriv (G.staggeredNode j)).rpow_const (p := 1 - α)
      (Or.inl (sub_pos.mpr ((Set.mem_Iio.mp ht).trans hlt)).ne')
    have htot := h1.sub h2
    change HasDerivAt psi _ t at htot
    rw [htot.deriv]
    have hlt_r : (G.staggeredNode j - t) ^ (-α) < (xjm - t) ^ (-α) :=
      Real.rpow_lt_rpow_of_neg (sub_pos.mpr (Set.mem_Iio.mp ht))
        (sub_lt_sub_right hlt t) (by linarith)
    have hfac : -1 * (1 - α) * (xjm - t) ^ (1 - α - 1) -
          -1 * (1 - α) * (G.staggeredNode j - t) ^ (1 - α - 1) =
        (α - 1) * ((xjm - t) ^ (-α) - (G.staggeredNode j - t) ^ (-α)) := by
      rw [show 1 - α - 1 = -α by ring]; ring
    rw [hfac]
    exact mul_pos (sub_pos.mpr hα1) (sub_pos.mpr hlt_r)
  exact ⟨hpos, strictMonoOn_of_deriv_pos (convex_Iio xjm) hcont hderiv⟩

/-- Nonnegativity of all far lower off-diagonal entries $B^L_{j, i} \ge 0$ for $i + 2 \le j$. -/
lemma uniformBL_lower_nonneg (a b : ℝ) (hab : a < b) {M : ℕ} (hM : 2 ≤ M) {α γ : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {i j : Fin M}
    (hij : i.1 + 2 ≤ j.1) :
    0 ≤ uniformBL a b hab hM hα1 hα2 hγ0 hγ1 j i := by
  let G := NonuniformGrid.uniform a b hab M hM
  let h := (b - a) / (M : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (by omega))
  have hG2 : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hi_bound : i.1 + 2 < M := by omega
  let xNext := G.staggeredNode ⟨i.1 + 1, by omega⟩
  let phi := G.piecewiseLinearInterp (Pi.single i 1)
  have hxNext_gt : G.a < xNext := (G.staggeredNode_mem_Ioo ⟨i.1 + 1, by omega⟩).1
  have hxNext_le_jm : xNext ≤ G.staggeredNode ⟨j.1 - 1, by omega⟩ :=
    G.strictMono_staggeredNode.monotone (Fin.mk_le_mk.mpr (by omega))
  obtain ⟨hq_jm, hint_jm⟩ :=
    uniformQL_single_eq_Ioo G hα2 hi_bound (i := i) (k := ⟨j.1 - 1, by omega⟩)
      (show i.1 + 1 ≤ j.1 - 1 by omega)
  obtain ⟨hq_j, hint_j⟩ :=
    uniformQL_single_eq_Ioo G hα2 hi_bound (i := i) (k := j) (show i.1 + 1 ≤ j.1 by omega)
  let psi : ℝ → ℝ :=
    if hjM : j.1 + 1 < M then
      fun t ↦ (G.staggeredNode ⟨j.1 + 1, hjM⟩ - t) ^ (1 - α) -
        2 * (G.staggeredNode j - t) ^ (1 - α) +
        (G.staggeredNode ⟨j.1 - 1, by omega⟩ - t) ^ (1 - α)
    else
      fun t ↦ (G.staggeredNode ⟨j.1 - 1, by omega⟩ - t) ^ (1 - α) -
        (G.staggeredNode j - t) ^ (1 - α)
  have hBL_int : uniformBL a b hab hM hα1 hα2 hγ0 hγ1 j i =
      (1 / (h ^ 2 * Real.Gamma (2 - α))) * ∫ t in Set.Ioo G.a xNext, psi t * phi t ∧
      MeasureTheory.IntegrableOn (fun t ↦ psi t * phi t) (Set.Ioo G.a xNext) := by
    rw [uniformBL_apply]
    by_cases hjM : j.1 + 1 < M
    · obtain ⟨hq_jp, hint_jp⟩ :=
        uniformQL_single_eq_Ioo G hα2 hi_bound (i := i) (k := ⟨j.1 + 1, hjM⟩)
          (show i.1 + 1 ≤ j.1 + 1 by omega)
      have hj0 : 0 < j.1 := by omega
      have hBL_q : ((if hi : j.1 + 1 < M then uniformDiffBlockL G α ⟨j.1 + 1, hi⟩ i else 0) -
            uniformDiffBlockL G α j i) / h ^ 2 =
          (qL G α ⟨j.1 + 1, hjM⟩ i - 2 * qL G α j i + qL G α ⟨j.1 - 1, by omega⟩ i) / h ^ 2 := by
        simp only [hjM, ↓reduceDIte, uniformDiffBlockL_eq, hj0]
        have : 0 < (⟨j.1 + 1, hjM⟩ : Fin M).1 := by simp
        simp only [this, ↓reduceDIte]
        have heq : (⟨j.1 + 1 - 1, by omega⟩ : Fin M) = j := Fin.ext (by simp)
        rw [heq]; ring
      rw [hBL_q, hq_jp, hq_j, hq_jm]
      let f1 : ℝ → ℝ := fun t ↦ (G.staggeredNode ⟨j.1 + 1, hjM⟩ - t) ^ (1 - α) * phi t
      let f2 : ℝ → ℝ := fun t ↦ 2 * ((G.staggeredNode j - t) ^ (1 - α) * phi t)
      let f3 : ℝ → ℝ := fun t ↦ (G.staggeredNode ⟨j.1 - 1, by omega⟩ - t) ^ (1 - α) * phi t
      have hint_jp' : MeasureTheory.IntegrableOn f1 (Set.Ioo G.a xNext) := hint_jp
      have hint_jm' : MeasureTheory.IntegrableOn f3 (Set.Ioo G.a xNext) := hint_jm
      have h2j : MeasureTheory.IntegrableOn f2 (Set.Ioo G.a xNext) := hint_j.const_mul (2 : ℝ)
      have hint_psi :
          MeasureTheory.IntegrableOn (fun t ↦ psi t * phi t) (Set.Ioo G.a xNext) := by
        have hlin : (fun t ↦ psi t * phi t) = (f1 - f2) + f3 := by
          ext t; simp only [psi, hjM, ↓reduceDIte, Pi.add_apply, Pi.sub_apply, f1, f2, f3]; ring
        rw [hlin]
        exact (hint_jp'.sub h2j).add hint_jm'
      refine ⟨?_, hint_psi⟩
      have hadd := MeasureTheory.integral_add (hint_jp'.sub h2j) hint_jm'
      have hsub := MeasureTheory.integral_sub hint_jp' h2j
      have hsmul : ∫ t in Set.Ioo G.a xNext, f2 t =
          2 * ∫ t in Set.Ioo G.a xNext, (G.staggeredNode j - t) ^ (1 - α) * phi t :=
        MeasureTheory.integral_const_mul 2 _
      have hlin_int : (∫ t in Set.Ioo G.a xNext, psi t * phi t) =
          (∫ t in Set.Ioo G.a xNext, (G.staggeredNode ⟨j.1 + 1, hjM⟩ - t) ^ (1 - α) * phi t) -
          2 * (∫ t in Set.Ioo G.a xNext, (G.staggeredNode j - t) ^ (1 - α) * phi t) +
          (∫ t in Set.Ioo G.a xNext,
            (G.staggeredNode ⟨j.1 - 1, by omega⟩ - t) ^ (1 - α) * phi t) := by
        have hc : (∫ t in Set.Ioo G.a xNext, psi t * phi t) =
            ∫ t in Set.Ioo G.a xNext, (f1 - f2) t + f3 t :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
            simp only [psi, hjM, ↓reduceDIte, Pi.sub_apply, f1, f2, f3]; ring
        calc ∫ t in Set.Ioo G.a xNext, psi t * phi t
            = ∫ t in Set.Ioo G.a xNext, (f1 - f2) t + f3 t := hc
          _ = (∫ t in Set.Ioo G.a xNext, (f1 - f2) t) + ∫ t in Set.Ioo G.a xNext, f3 t := hadd
          _ = ((∫ t in Set.Ioo G.a xNext, f1 t) - ∫ t in Set.Ioo G.a xNext, f2 t) +
                ∫ t in Set.Ioo G.a xNext, f3 t :=
              congrArg (· + ∫ t in Set.Ioo G.a xNext, f3 t) hsub
          _ = _ := by rw [hsmul]
      rw [hlin_int]; field_simp [hh_pos.ne', hG2.ne']; ring
    · have hj0 : 0 < j.1 := by omega
      have hBL_q : ((if hi : j.1 + 1 < M then uniformDiffBlockL G α ⟨j.1 + 1, hi⟩ i else 0) -
            uniformDiffBlockL G α j i) / h ^ 2 =
          (qL G α ⟨j.1 - 1, by omega⟩ i - qL G α j i) / h ^ 2 := by
        simp only [hjM, ↓reduceDIte, uniformDiffBlockL_eq, hj0]; ring
      rw [hBL_q, hq_jm, hq_j]
      have hint_psi :
          MeasureTheory.IntegrableOn (fun t ↦ psi t * phi t) (Set.Ioo G.a xNext) := by
        have hlin : (fun t ↦ psi t * phi t) =
            (fun t ↦ (G.staggeredNode ⟨j.1 - 1, by omega⟩ - t) ^ (1 - α) * phi t) -
              (fun t ↦ (G.staggeredNode j - t) ^ (1 - α) * phi t) := by
          ext t; simp only [psi, hjM, ↓reduceDIte, Pi.sub_apply]; ring
        rw [hlin]
        exact hint_jm.sub hint_j
      refine ⟨?_, hint_psi⟩
      have hsub := MeasureTheory.integral_sub hint_jm hint_j
      have hlin_int : (∫ t in Set.Ioo G.a xNext, psi t * phi t) =
          (∫ t in Set.Ioo G.a xNext,
            (G.staggeredNode ⟨j.1 - 1, by omega⟩ - t) ^ (1 - α) * phi t) -
          (∫ t in Set.Ioo G.a xNext, (G.staggeredNode j - t) ^ (1 - α) * phi t) := by
        have hc : (∫ t in Set.Ioo G.a xNext, psi t * phi t) =
            ∫ t in Set.Ioo G.a xNext,
              ((G.staggeredNode ⟨j.1 - 1, by omega⟩ - t) ^ (1 - α) * phi t -
                (G.staggeredNode j - t) ^ (1 - α) * phi t) :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
            simp only [psi, hjM, ↓reduceDIte]; ring
        rw [hc, hsub]
      rw [hlin_int]; field_simp [hh_pos.ne', hG2.ne']; ring
  have hpsi_props : (∀ t < G.staggeredNode ⟨j.1 - 1, by omega⟩, 0 < psi t) ∧
      StrictMonoOn psi (Set.Iio (G.staggeredNode ⟨j.1 - 1, by omega⟩)) := by
    by_cases hjM : j.1 + 1 < M
    · simpa [psi, hjM] using psi_pos_and_strictMono_interior G hα1 hα2 h hh_pos
        (staggeredNode_uniform_eq a b hab M hM) (by omega) hjM
    · simpa [psi, hjM] using psi_pos_and_strictMono_last G hα1 hα2 (by omega)
  rw [hBL_int.1]
  refine mul_nonneg (by positivity) ?_
  by_cases hi1 : i.1 = 1
  · have hM3 : 3 ≤ M := by omega
    have hxNext_eq : xNext = G.staggeredNode ⟨2, by omega⟩ := by
      dsimp only [xNext]; congr 1; ext; dsimp only; omega
    have hx2 : xNext = a + 5 / 2 * h := by
      rw [hxNext_eq]; dsimp only [G]
      rw [staggeredNode_uniform_eq]; norm_num; ring
    have hsplit_pt : G.a + h ≤ xNext := by
      change a + h ≤ xNext
      rw [hx2]; linarith
    have ha_lt : G.a < G.a + h := by linarith
    have hdisj : Disjoint (Set.Ioo G.a (G.a + h)) (Set.Ico (G.a + h) xNext) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_le_of_gt hx1.2 hx2.1
    have hunion : Set.Ioo G.a (G.a + h) ∪ Set.Ico (G.a + h) xNext = Set.Ioo G.a xNext :=
      Set.Ioo_union_Ico_eq_Ioo ha_lt hsplit_pt
    have hint1 := hBL_int.2.mono_set (Set.Ioo_subset_Ioo_right hsplit_pt)
    have hint2 := hBL_int.2.mono_set (Set.Ico_subset_Ioo_left ha_lt)
    rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ico hint1 hint2]
    refine add_nonneg ?_ ?_
    · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
      have hcongr_left : (∫ t in Set.Ioo G.a (G.a + h), psi t * phi t) =
          ∫ t in G.a..(G.a + h), psi t * ((t - a) / h - 1 / 2) := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le ha_lt.le]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le ha_lt.le] at ht
        change psi t * (G.piecewiseLinearInterp (Pi.single i 1) t) = _
        rw [hi_eq, hat1_eq_on_left a b hab hM3 ht.2]
      have hx_lt_jm : a + h < G.staggeredNode ⟨j.1 - 1, by omega⟩ := by
        change a + h < G.staggeredNode ⟨j.1 - 1, by omega⟩
        linarith
      have hpsi_cont : ContinuousOn psi (Set.Icc a (a + h)) := by
        have hsub : Set.Icc a (a + h) ⊆ Set.Iio (G.staggeredNode ⟨j.1 - 1, by omega⟩) :=
          fun t ht ↦ lt_of_le_of_lt ht.2 hx_lt_jm
        have hlt_j : G.staggeredNode ⟨j.1 - 1, by omega⟩ < G.staggeredNode j :=
          G.strictMono_staggeredNode (show (⟨j.1 - 1, by omega⟩ : Fin M) < j by
            rw [Fin.lt_def]; dsimp only; omega)
        by_cases hjM : j.1 + 1 < M
        · simp only [psi, hjM, ↓reduceDIte]
          have hlt_jp : G.staggeredNode ⟨j.1 - 1, by omega⟩ < G.staggeredNode ⟨j.1 + 1, hjM⟩ :=
            G.strictMono_staggeredNode (Fin.mk_lt_mk.mpr (by omega))
          refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
          · exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun t ht ↦
              Or.inl (sub_pos.mpr (lt_trans (hsub ht) hlt_jp)).ne'
          · exact ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const
              (continuousOn_const.sub continuousOn_id) fun t ht ↦
              Or.inl (sub_pos.mpr (lt_trans (hsub ht) hlt_j)).ne')
          · exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun t ht ↦
              Or.inl (sub_pos.mpr (Set.mem_Iio.mp (hsub ht))).ne'
        · simp only [psi, hjM, ↓reduceDIte]
          refine ContinuousOn.sub ?_ ?_
          · exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun t ht ↦
              Or.inl (sub_pos.mpr (Set.mem_Iio.mp (hsub ht))).ne'
          · exact ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun t ht ↦
              Or.inl (sub_pos.mpr (lt_trans (hsub ht) hlt_j)).ne'
      have hprod_cont :
          ContinuousOn (fun t ↦ psi t * ((t - a) / h - 1 / 2)) (Set.Icc a (a + h)) :=
        hpsi_cont.mul
          (((continuousOn_id.sub continuousOn_const).div_const h).sub continuousOn_const)
      have hint_iv1 : IntervalIntegrable (fun t ↦ psi t * ((t - a) / h - 1 / 2))
          MeasureTheory.volume a (a + h / 2) :=
        (hprod_cont.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
          (by linarith)
      have hint_iv2 : IntervalIntegrable (fun t ↦ psi t * ((t - a) / h - 1 / 2))
          MeasureTheory.volume (a + h / 2) (a + h) :=
        (hprod_cont.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc
          (by linarith)
      have hmid : (∫ t in a..(a + h), psi t * ((t - a) / h - 1 / 2)) =
          (∫ t in a..(a + h / 2), psi t * ((t - a) / h - 1 / 2)) +
            (∫ t in (a + h / 2)..(a + h), psi t * ((t - a) / h - 1 / 2)) :=
        (intervalIntegral.integral_add_adjacent_intervals hint_iv1 hint_iv2).symm
      have hs1 : (∫ t in a..(a + h / 2), psi t * ((t - a) / h - 1 / 2)) =
          ∫ s in (0 : ℝ)..(h / 2), psi (s + a) * (s / h - 1 / 2) := by
        have hcomp := intervalIntegral.integral_comp_add_right
          (fun t ↦ psi t * ((t - a) / h - 1 / 2)) a (a := 0) (b := h / 2)
        simp only [zero_add, add_sub_cancel_right] at hcomp
        rw [add_comm (h / 2) a] at hcomp
        rw [← hcomp]
      have hs2 : (∫ t in (a + h / 2)..(a + h), psi t * ((t - a) / h - 1 / 2)) =
          ∫ s in (0 : ℝ)..(h / 2), psi (a + h - s) * (1 / 2 - s / h) := by
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun t ↦ psi t * ((t - a) / h - 1 / 2)) (a + h) (a := 0) (b := h / 2)
        rw [show a + h - h / 2 = a + h / 2 by ring, sub_zero] at hcomp
        rw [← hcomp]
        exact intervalIntegral.integral_congr fun s _ ↦ by
          rw [show a + h - s - a = h - s by ring, sub_div, div_self hh_pos.ne']; ring
      have hfold : (∫ s in (0 : ℝ)..(h / 2), psi (s + a) * (s / h - 1 / 2)) +
            (∫ s in (0 : ℝ)..(h / 2), psi (a + h - s) * (1 / 2 - s / h)) =
          ∫ s in (0 : ℝ)..(h / 2), (psi (a + h - s) - psi (a + s)) * (1 / 2 - s / h) := by
        have h1_iv : IntervalIntegrable (fun s ↦ psi (s + a) * (s / h - 1 / 2))
            MeasureTheory.volume 0 (h / 2) := by
          refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
          have hc_add : ContinuousOn (fun s : ℝ ↦ s + a) (Set.Icc 0 (h / 2)) :=
            continuousOn_id.add continuousOn_const
          refine (hpsi_cont.comp hc_add fun s hs ↦
            ⟨by linarith [hs.1], by linarith [hs.2]⟩).mul ?_
          exact (continuousOn_id.div_const h).sub continuousOn_const
        have h2_iv : IntervalIntegrable (fun s ↦ psi (a + h - s) * (1 / 2 - s / h))
            MeasureTheory.volume 0 (h / 2) := by
          refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
          have hc_sub : ContinuousOn (fun s : ℝ ↦ a + h - s) (Set.Icc 0 (h / 2)) :=
            continuousOn_const.sub continuousOn_id
          refine (hpsi_cont.comp hc_sub fun s hs ↦
            ⟨by linarith [hs.2], by linarith [hs.1]⟩).mul ?_
          exact continuousOn_const.sub (continuousOn_id.div_const h)
        rw [← intervalIntegral.integral_add h1_iv h2_iv]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [add_comm s a]; ring
      rw [hcongr_left, show G.a = a from rfl, hmid, hs1, hs2, hfold]
      refine intervalIntegral.integral_nonneg (by linarith) fun s hs ↦ ?_
      have hle_s : a + s ≤ a + h - s := by linarith [hs.2]
      have hpsi_le : psi (a + s) ≤ psi (a + h - s) := hpsi_props.2.monotoneOn
        (Set.mem_Iio.mpr (by linarith [hs.2])) (Set.mem_Iio.mpr (by linarith [hs.1])) hle_s
      have hlin_nn : 0 ≤ 1 / 2 - s / h := by
        have : s / h ≤ 1 / 2 := (div_le_iff₀ hh_pos).mpr (by linarith [hs.2])
        linarith
      exact mul_nonneg (sub_nonneg.mpr hpsi_le) hlin_nn
    · refine MeasureTheory.setIntegral_nonneg measurableSet_Ico fun t ht ↦ ?_
      have hpsi_nn : 0 ≤ psi t := (hpsi_props.1 t (lt_of_lt_of_le ht.2 hxNext_le_jm)).le
      have hphi_nn : 0 ≤ phi t := by
        have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
        dsimp [phi]
        rw [hi_eq]
        have hx_eq :
            xNext = (NonuniformGrid.uniform a b hab M hM).staggeredNode ⟨2, by omega⟩ :=
          congrArg (NonuniformGrid.uniform a b hab M hM).staggeredNode
            (Fin.ext (by dsimp only; omega))
        exact hat1_nonneg_on_right a b hab hM3 ht.1 (hx_eq ▸ ht.2.le)
      exact mul_nonneg hpsi_nn hphi_nn
  · refine MeasureTheory.setIntegral_nonneg measurableSet_Ioo fun t ht ↦ ?_
    have hpsi_nn : 0 ≤ psi t := (hpsi_props.1 t (lt_of_lt_of_le ht.2 hxNext_le_jm)).le
    have hxNext_le_last : xNext ≤ G.staggeredNode ⟨M - 1, by omega⟩ :=
      G.strictMono_staggeredNode.monotone (Fin.mk_le_mk.mpr (by omega))
    have hphi_nn : 0 ≤ phi t :=
      hat_nonneg_of_ne_one a b hab hM hi1 ht.1.le (ht.2.le.trans hxNext_le_last)
    exact mul_nonneg hpsi_nn hphi_nn

end Papers.arxiv_2312_10577
