module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Albouy and Antonio Carlos Fernandes,
   "A limit of nonplanar 5-body central configurations is nonplanar", arXiv:2308.12901 (v2),
   https://arxiv.org/abs/2308.12901 (DOI: https://doi.org/10.1007/s00205-023-01949-7). Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2308_12901.FourPointGeometry

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Five-Point Planar Dziobek Sign Eliminations

Planar five-body Dziobek sign-elimination theorems on `EuclideanSpace ℝ (Fin 2)`: impossibility of
a weakly convex planar quadrilateral with an interior fifth point and `++++-` Dziobek signs, and
impossibility of any non-colliding planar five-body Dziobek configuration whose Dziobek parameters
`δ` match the signs of homogeneous barycentric coordinates `Δ`.

## Main declarations

- `Dynamics.impossible_convex_four_plus_interior_signs_ppppm`: impossibility of a planar five-point
  Dziobek configuration where the first four points form a weakly convex quadrilateral, the fifth
  lies in their convex hull, and the Dziobek parameters have signs `++++-`.
- `Dynamics.impossible_planar_five_dziobek_signs`: impossibility of a non-colliding planar
  five-point Dziobek configuration with nonzero `δ` and homogeneous barycentric coordinates `Δ`
  satisfying `0 < Δ i / δ i` for every `i`.

## Source correspondence

From `AlbouyFernandes_5bodies_v2.tex` (Section 5):
- Proposition 5.4 (signs `++++-` on four convex points with the fifth inside) together
  with the Section 5 collinear-boundary extension remark:
  `Dynamics.impossible_convex_four_plus_interior_signs_ppppm`.
- Impossibility of the 5-body flat Dziobek configurations (covering Tables A and B
  and collinear three-body boundary subconfigurations via `four_points_convex_or_hull` and
  `not_mem_convexHull_of_lt_dist`): `Dynamics.impossible_planar_five_dziobek_signs`.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.«arxiv_2308_12901»

namespace Dynamics

private lemma e2_ext {a b : EuclideanSpace ℝ (Fin 2)} (h0 : a 0 = b 0) (h1 : a 1 = b 1) :
    a = b := by ext i; fin_cases i <;> assumption

private lemma e2_dist_sq (a b : EuclideanSpace ℝ (Fin 2)) :
    ‖a - b‖ ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma e2_sum_apply {ι : Type*} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin 2))
    (j : Fin 2) : (∑ i ∈ s, f i) j = ∑ i ∈ s, (f i) j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]



private lemma ordered_case2_interior_contradiction
    {q' : Fin 5 → EuclideanSpace ℝ (Fin 2)} {z : ℝ} {δ' : Fin 5 → ℝ}
    (hq' : Pairwise (fun i j ↦ q' i ≠ q' j))
    (hD' : ∀ i j, i ≠ j → 1 / ‖q' i - q' j‖ ^ 3 = z - δ' i * δ' j)
    (hδ'0 : 0 < δ' 0) (hδ'3 : 0 < δ' 3) (hδ'4 : δ' 4 < 0)
    (h21 : δ' 2 ≤ δ' 1) (h10 : δ' 1 ≤ δ' 0)
    (hord : IsStrictConvexQuad (q' 0) (q' 2) (q' 1) (q' 3))
    (hmem' : q' 4 ∈ convexHull ℝ ({q' 0, q' 1, q' 2, q' 3} : Set (EuclideanSpace ℝ (Fin 2)))) :
    False := by
  have h01 : q' 0 ≠ q' 1 := hq' (by decide)
  have hL : 0 < ‖q' 0 - q' 1‖ / 2 := by positivity [norm_pos_iff.mpr (sub_ne_zero.mpr h01)]
  let p : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun i ↦ normUpper (q' 0) (q' 1) (q' 2) (q' i)
  have hp0_0 : (p 0) 0 = 1 := normUpper_left_zero h01
  have hp0_1 : (p 0) 1 = 0 := normUpper_left_one h01
  have hp1_0 : (p 1) 0 = -1 := normUpper_right_zero h01
  have hp1_1 : (p 1) 1 = 0 := normUpper_right_one h01
  have hp_le_sq : ∀ {i j k l : Fin 5}, i ≠ j → k ≠ l → δ' i * δ' j ≤ δ' k * δ' l →
      ‖p i - p j‖ ^ 2 ≤ ‖p k - p l‖ ^ 2 := fun {i j k l} hij hkl h ↦ by
    rw [normUpper_dist_sq h01, normUpper_dist_sq h01]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (dziobek_norm_le hD' hij hkl (hq' hij) (hq' hkl) h) 2) (sq_nonneg _)
  have hp_mem : p 4 ∈ convexHull ℝ ({p 0, p 1, p 2, p 3} : Set _) := by
    simpa [p, Set.image_insert_eq, Set.image_singleton] using
      normUpper_mem_convexHull (a := q' 0) (b := q' 1) (c := q' 2) hmem'
  have hp_ord : IsStrictConvexQuad (p 0) (p 2) (p 1) (p 3) := (normUpper_sc_iff h01).mpr hord
  let x3 := (p 2) 0; let y3 := (p 2) 1; let x4 := (p 3) 0; let y4 := (p 3) 1
  let x5 := (p 4) 0; let y5 := (p 4) 1
  have ho_021 : orient2D (p 0) (p 2) (p 1) = 2 * y3 := by
    rw [orient2D_def]; simp only [hp0_0, hp0_1, hp1_0, hp1_1]; ring
  have ho_130 : orient2D (p 1) (p 3) (p 0) = -2 * y4 := by
    rw [orient2D_def]; simp only [hp0_0, hp0_1, hp1_0, hp1_1]; ring
  have hy3_nn : 0 ≤ y3 := normUpper_third_nonneg (q' 0) (q' 1) (q' 2)
  rw [isStrictConvexQuad_iff] at hp_ord
  have hy3 : 0 < y3 := by rcases hp_ord with ⟨o1, _, _, _⟩ | ⟨o1, _, _, _⟩ <;> linarith
  have hy4 : y4 < 0 := by rcases hp_ord with ⟨o1, _, o3, _⟩ | ⟨o1, _, o3, _⟩ <;> linarith
  have hp01_sq : ‖p 0 - p 1‖ ^ 2 = 4 := by
    rw [e2_dist_sq, hp0_0, hp0_1, hp1_0, hp1_1]; norm_num
  have hr13_le_2 : (x3 - 1) ^ 2 + y3 ^ 2 ≤ 4 := by
    have h := hp_le_sq (i := 0) (j := 2) (k := 0) (l := 1) (by decide) (by decide)
      (mul_le_mul_of_nonneg_left h21 hδ'0.le)
    rw [hp01_sq, e2_dist_sq, hp0_0, hp0_1] at h; linarith
  have hx3_gt : -1 < x3 := by nlinarith [sq_pos_of_pos hy3]
  have hx4_le : x4 ≤ 0 := by
    have h := hp_le_sq (i := 1) (j := 3) (k := 0) (l := 3) (by decide) (by decide)
      (mul_le_mul_of_nonneg_right h10 hδ'3.le)
    rw [e2_dist_sq, e2_dist_sq, hp0_0, hp0_1, hp1_0, hp1_1] at h; linarith
  have hx5_ge : 0 ≤ x5 := by
    have h := hp_le_sq (i := 0) (j := 4) (k := 1) (l := 4) (by decide) (by decide)
      (mul_le_mul_of_nonpos_right h10 hδ'4.le)
    rw [e2_dist_sq, e2_dist_sq, hp0_0, hp0_1, hp1_0, hp1_1] at h; linarith
  have hbis5 : 2 * (x3 + 1) * x5 + 2 * y3 * y5 ≤ x3 ^ 2 + y3 ^ 2 - 1 := by
    have h := hp_le_sq (i := 1) (j := 4) (k := 2) (l := 4) (by decide) (by decide)
      (mul_le_mul_of_nonpos_right h21 hδ'4.le)
    rw [e2_dist_sq, e2_dist_sq, hp1_0, hp1_1] at h; linarith
  have hbis4 : x3 ^ 2 + y3 ^ 2 - 1 ≤ 2 * (x3 + 1) * x4 + 2 * y3 * y4 := by
    have h := hp_le_sq (i := 2) (j := 3) (k := 1) (l := 3) (by decide) (by decide)
      (mul_le_mul_of_nonneg_right h21 hδ'3.le)
    rw [e2_dist_sq, e2_dist_sq, hp1_0, hp1_1] at h; linarith
  have hy5_lt : y5 < y4 := by
    by_contra hge; push Not at hge
    have hsum_le : 2 * (x3 + 1) * (x5 - x4) + 2 * y3 * (y5 - y4) ≤ 0 := by linarith
    have hx_nn : 0 ≤ 2 * (x3 + 1) * (x5 - x4) := mul_nonneg (by linarith) (by linarith)
    have hy_nn : 0 ≤ 2 * y3 * (y5 - y4) := mul_nonneg (by linarith) (by linarith)
    have hx0 : 2 * (x3 + 1) * (x5 - x4) = 0 := by linarith
    have hy0 : 2 * y3 * (y5 - y4) = 0 := by linarith
    have hx45 : x5 = x4 := sub_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_left (by linarith))
    have hy45 : y5 = y4 := sub_eq_zero.mp ((mul_eq_zero.mp hy0).resolve_left (by linarith))
    have hp43 : p 4 = p 3 := e2_ext hx45 hy45
    have h0 := normUpper_norm (a := q' 0) (b := q' 1) (c := q' 2) (p := q' 4) (q := q' 3) h01
    rw [show normUpper (q' 0) (q' 1) (q' 2) (q' 4) = p 4 from rfl,
      show normUpper (q' 0) (q' 1) (q' 2) (q' 3) = p 3 from rfl, hp43, sub_self, norm_zero] at h0
    exact hq' (by decide : (4 : Fin 5) ≠ 3)
      (sub_eq_zero.mp (norm_eq_zero.mp ((div_eq_zero_iff.mp h0.symm).resolve_right hL.ne')))
  rw [mem_convexHull_iff_exists_fintype] at hp_mem
  rcases hp_mem with ⟨ι, _, w, zf, hw0, hw1, hzf, hsum⟩
  have hy5_ge : y4 ≤ y5 := by
    have hcoord : y5 = ∑ i : ι, w i * (zf i) 1 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hsum.symm
      rw [e2_sum_apply] at this; simpa [y5, PiLp.smul_apply] using this
    rw [hcoord]
    calc y4 = (∑ i : ι, w i) * y4 := by rw [hw1, one_mul]
      _ = ∑ i : ι, w i * y4 := Finset.sum_mul ..
      _ ≤ ∑ i : ι, w i * (zf i) 1 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (by
            rcases hzf i with h | h | h | h
            · rw [h, hp0_1]; linarith
            · rw [h, hp1_1]; linarith
            · rw [h]; linarith
            · rw [Set.mem_singleton_iff] at h; rw [h]) (hw0 i)
  linarith

private lemma not_mem_convexHull_of_lt_dist {a b : EuclideanSpace ℝ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))} (h : ∀ x ∈ s, ‖a - x‖ < ‖b - x‖) :
    b ∉ convexHull ℝ s := by
  intro hb; rw [mem_convexHull_iff_exists_fintype] at hb
  rcases hb with ⟨ι, _, w, zf, hw0, hw1, hzf, hsum⟩
  have hex : ∃ i : ι, 0 < w i := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hall i]
  have hlt : ∀ i : ι, 2 * inner ℝ (b - a) (zf i) < ‖b‖ ^ 2 - ‖a‖ ^ 2 := fun i ↦ by
    have hsq := pow_lt_pow_left₀ (h (zf i) (hzf i)) (norm_nonneg _) (by norm_num : 2 ≠ 0)
    rw [norm_sub_sq_real, norm_sub_sq_real] at hsq; rw [inner_sub_left]; linarith
  have hsum_lt : ∑ i : ι, w i * (2 * inner ℝ (b - a) (zf i)) <
      ∑ i : ι, w i * (‖b‖ ^ 2 - ‖a‖ ^ 2) :=
    Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hlt i).le (hw0 i))
      (let ⟨i0, hi0⟩ := hex; ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_left (hlt i0) hi0⟩)
  rw [← Finset.sum_mul, hw1, one_mul] at hsum_lt
  have hlhs : ∑ i : ι, w i * (2 * inner ℝ (b - a) (zf i)) = 2 * inner ℝ (b - a) b := by
    rw [← hsum, inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right]; ring
  rw [hlhs, inner_sub_left, real_inner_self_eq_norm_sq] at hsum_lt
  have : ‖b - a‖ ^ 2 < 0 := by rw [norm_sub_sq_real, real_inner_comm]; linarith
  linarith [sq_nonneg ‖b - a‖]

private lemma not_mem_convexHull_of_dist_lt_point {b c : EuclideanSpace ℝ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))} (h : ∀ x ∈ s, ‖x - c‖ < ‖b - c‖) :
    b ∉ convexHull ℝ s := by
  intro hb; rw [mem_convexHull_iff_exists_fintype] at hb
  rcases hb with ⟨ι, _, w, zf, hw0, hw1, hzf, hsum⟩
  have hex : ∃ i : ι, 0 < w i := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hall i]
  have hsub : b - c = ∑ i : ι, w i • (zf i - c) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, hsum]
  have hle : ‖b - c‖ ≤ ∑ i : ι, w i * ‖zf i - c‖ := by
    rw [hsub]
    calc ‖∑ i : ι, w i • (zf i - c)‖ ≤ ∑ i : ι, ‖w i • (zf i - c)‖ := norm_sum_le _ _
      _ = ∑ i : ι, w i * ‖zf i - c‖ := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hw0 i)]
  have hlt : ∑ i : ι, w i * ‖zf i - c‖ < ∑ i : ι, w i * ‖b - c‖ :=
    Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (h (zf i) (hzf i)).le (hw0 i))
      (let ⟨i0, hi0⟩ := hex
       ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_left (h _ (hzf i0)) hi0⟩)
  rw [← Finset.sum_mul, hw1, one_mul] at hlt; linarith

private lemma collinear_triple_mem_segment {a b c : EuclideanSpace ℝ (Fin 2)}
    (hab : a ≠ b) (hcol : orient2D a b c = 0) :
    c ∈ segment ℝ a b ∨ b ∈ segment ℝ a c ∨ a ∈ segment ℝ b c := by
  rw [orient2D_eq_zero_iff_collinear, collinear_iff_of_mem (Set.mem_insert a _)] at hcol
  rcases hcol with ⟨v, hv⟩
  obtain ⟨rb, hrb⟩ := hv b (by simp); obtain ⟨rc, hrc⟩ := hv c (by simp)
  have hrb0 : rb ≠ 0 := fun h0 ↦ by rw [h0, zero_smul, zero_vadd] at hrb; exact hab hrb.symm
  let t := rc / rb
  have hc_eq : c = (1 - t) • a + t • b := by
    have h1 : b - a = rb • v := by rw [hrb]; simp
    have h2 : c - a = rc • v := by rw [hrc]; simp
    have h3 : c - a = t • (b - a) := by rw [h1, h2, smul_smul, div_mul_cancel₀ _ hrb0]
    rw [eq_add_of_sub_eq' h3, sub_smul, one_smul, smul_sub]; abel
  rcases le_total 0 t with ht0 | ht0
  · rcases le_total t 1 with ht1 | ht1
    · exact Or.inl ⟨1 - t, t, by linarith, ht0, by linarith, hc_eq.symm⟩
    · refine Or.inr (Or.inl ⟨1 - 1 / t, 1 / t,
        by rw [sub_nonneg]; exact div_le_one_of_le₀ ht1 (by linarith), by positivity, by ring, ?_⟩)
      have htpos : t ≠ 0 := by linarith
      rw [hc_eq, smul_add, smul_smul, smul_smul]; field_simp [htpos]; module
  · refine Or.inr (Or.inr ⟨-t / (1 - t), 1 / (1 - t),
      div_nonneg (by linarith) (by linarith),
      div_nonneg zero_le_one (by linarith),
      by field_simp [show 1 - t ≠ 0 by linarith]; ring, ?_⟩)
    have h1t : 1 - t ≠ 0 := by linarith
    calc (-t / (1 - t)) • b + (1 / (1 - t)) • c
        = (1 / (1 - t) * (1 - t)) • a + (-t / (1 - t) + 1 / (1 - t) * t) • b := by
            rw [hc_eq, smul_add, smul_smul, smul_smul, add_smul]; abel
      _ = (1 : ℝ) • a + (0 : ℝ) • b := by
            rw [div_mul_cancel₀ _ h1t, show -t / (1 - t) + 1 / (1 - t) * t = 0 by
              field_simp [h1t]; ring]
      _ = a := by simp

private lemma impossible_collinear_triple_pos_neg {q : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    {z : ℝ} {δ : Fin 5 → ℝ} (hq : Pairwise (fun i j ↦ q i ≠ q j))
    (hD : ∀ i j, i ≠ j → 1 / ‖q i - q j‖ ^ 3 = z - δ i * δ j)
    {a b c d : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (hδa : 0 < δ a) (hδb : 0 < δ b) (hδc : 0 < δ c) (hδd : δ d < 0)
    (hcol : orient2D (q a) (q b) (q c) = 0) : False := by
  have hnot : ∀ u v w : Fin 5, u ≠ v → u ≠ w → v ≠ d → w ≠ d →
      0 < δ u → 0 < δ v → 0 < δ w → q u ∉ segment ℝ (q v) (q w) :=
    fun u v w huv huw hvd hwd hδu hδv hδw hmem ↦ by
      rw [← convexHull_pair] at hmem
      refine not_mem_convexHull_of_lt_dist (a := q d) (b := q u) ?_ hmem
      intro x hx; rcases hx with rfl | hx
      · exact dziobek_norm_lt hD hvd.symm huv (hq hvd.symm) (hq huv) (by nlinarith)
      · rw [Set.mem_singleton_iff] at hx; rw [hx]
        exact dziobek_norm_lt hD hwd.symm huw (hq hwd.symm) (hq huw) (by nlinarith)
  rcases collinear_triple_mem_segment (hq hab) hcol with h | h | h
  · exact hnot c a b hac.symm hbc.symm had hbd hδc hδa hδb h
  · exact hnot b a c hab.symm hbc had hcd hδb hδa hδc h
  · exact hnot a b c hab hac hbd hcd hδa hδb hδc h

private lemma strictConvexQuad_of_convexQuad_ppppm {q : Fin 5 → EuclideanSpace ℝ (Fin 2)}
    {z : ℝ} {δ : Fin 5 → ℝ} (hq : Pairwise (fun i j ↦ q i ≠ q j))
    (hD : ∀ i j, i ≠ j → 1 / ‖q i - q j‖ ^ 3 = z - δ i * δ j)
    (hδpos : ∀ i : Fin 4, 0 < δ i.castSucc) (hδ4 : δ 4 < 0)
    {σ : Equiv.Perm (Fin 4)}
    (hconv : IsConvexQuad (q (σ 0).castSucc) (q (σ 1).castSucc)
      (q (σ 2).castSucc) (q (σ 3).castSucc)) :
    IsStrictConvexQuad (q (σ 0).castSucc) (q (σ 1).castSucc)
      (q (σ 2).castSucc) (q (σ 3).castSucc) := by
  have hne : ∀ {i j k : Fin 4}, i ≠ j → i ≠ k → j ≠ k →
      orient2D (q (σ i).castSucc) (q (σ j).castSucc) (q (σ k).castSucc) ≠ 0 :=
    fun {i j k} hij hik hjk h0 ↦
      impossible_collinear_triple_pos_neg hq hD
        (fun h ↦ hij (σ.injective (Fin.castSucc_injective 4 h)))
        (fun h ↦ hik (σ.injective (Fin.castSucc_injective 4 h)))
        (fun h ↦ hjk (σ.injective (Fin.castSucc_injective 4 h)))
        (Fin.castSucc_ne_last _) (Fin.castSucc_ne_last _) (Fin.castSucc_ne_last _)
        (hδpos (σ i)) (hδpos (σ j)) (hδpos (σ k)) hδ4 h0
  have h012 := hne (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have h123 := hne (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide)
  have h230 := hne (i := 2) (j := 3) (k := 0) (by decide) (by decide) (by decide)
  have h301 := hne (i := 3) (j := 0) (k := 1) (by decide) (by decide) (by decide)
  rw [isConvexQuad_iff] at hconv
  rw [isStrictConvexQuad_iff]
  rcases hconv.2.2 with ⟨o1, o2, o3, o4⟩ | ⟨o1, o2, o3, o4⟩
  · exact Or.inl ⟨lt_of_le_of_ne o1 h012.symm, lt_of_le_of_ne o2 h123.symm,
      lt_of_le_of_ne o3 h230.symm, lt_of_le_of_ne o4 h301.symm⟩
  · exact Or.inr ⟨lt_of_le_of_ne o1 h012, lt_of_le_of_ne o2 h123,
      lt_of_le_of_ne o3 h230, lt_of_le_of_ne o4 h301⟩

/-- A planar five-point Dziobek configuration of pairwise distinct points whose first four points
form a weakly convex quadrilateral (in some cyclic order) containing `q 4` in their convex hull
cannot satisfy `0 < δ 0, δ 1, δ 2, δ 3` and `δ 4 < 0`. -/
theorem impossible_convex_four_plus_interior_signs_ppppm
    {q : Fin 5 → EuclideanSpace ℝ (Fin 2)} {z : ℝ} {δ : Fin 5 → ℝ}
    (hq : Pairwise (fun i j ↦ q i ≠ q j))
    (hconv : ∃ σ : Equiv.Perm (Fin 4),
      IsConvexQuad (q (σ 0).castSucc) (q (σ 1).castSucc)
        (q (σ 2).castSucc) (q (σ 3).castSucc))
    (hmem : q 4 ∈ convexHull ℝ ({q 0, q 1, q 2, q 3} : Set (EuclideanSpace ℝ (Fin 2))))
    (hδ0 : 0 < δ 0) (hδ1 : 0 < δ 1) (hδ2 : 0 < δ 2) (hδ3 : 0 < δ 3) (hδ4 : δ 4 < 0)
    (hD : ∀ i j, i ≠ j → 1 / ‖q i - q j‖ ^ 3 = z - δ i * δ j) : False := by
  have hδpos : ∀ i : Fin 4, 0 < δ i.castSucc := fun i ↦ by fin_cases i <;> assumption
  have hsc : ∃ σ : Equiv.Perm (Fin 4),
      IsStrictConvexQuad (q (σ 0).castSucc) (q (σ 1).castSucc)
        (q (σ 2).castSucc) (q (σ 3).castSucc) :=
    let ⟨σ, hc⟩ := hconv
    ⟨σ, strictConvexQuad_of_convexQuad_ppppm hq hD hδpos hδ4 hc⟩
  let τ : Equiv.Perm (Fin 4) := Tuple.sort (fun i : Fin 4 ↦ -δ i.castSucc)
  have hanti : Antitone (fun i : Fin 4 ↦ δ (τ i).castSucc) := fun i j hij ↦ by
    have h := Tuple.monotone_sort (fun k : Fin 4 ↦ -δ k.castSucc) hij
    change -δ (τ i).castSucc ≤ -δ (τ j).castSucc at h; linarith
  let e : Equiv.Perm (Fin 5) :=
    { toFun := fun i ↦ if h : i.val < 4 then (τ ⟨i.val, h⟩).castSucc else 4
      invFun := fun i ↦ if h : i.val < 4 then (τ.symm ⟨i.val, h⟩).castSucc else 4
      left_inv := fun i ↦ by
        by_cases h : i.val < 4
        · simp [h]
        · have : i = 4 := Fin.ext (by omega); simp [this]
      right_inv := fun i ↦ by
        by_cases h : i.val < 4
        · simp [h]
        · have : i = 4 := Fin.ext (by omega); simp [this] }
  let q' := q ∘ e; let δ' := δ ∘ e
  have he4 : e 4 = 4 := by simp [e]
  have he_cast : ∀ i : Fin 4, e i.castSucc = (τ i).castSucc := fun i ↦ by simp [e, i.isLt]
  have hq' : Pairwise (fun i j ↦ q' i ≠ q' j) := fun i j hij ↦ hq (fun h ↦ hij (e.injective h))
  have hD' : ∀ i j, i ≠ j → 1 / ‖q' i - q' j‖ ^ 3 = z - δ' i * δ' j := fun i j hij ↦
    hD (e i) (e j) (fun h ↦ hij (e.injective h))
  have hδ'_pos : ∀ i : Fin 4, 0 < δ' i.castSucc := fun i ↦ by
    dsimp only [δ', Function.comp_apply]; rw [he_cast]; exact hδpos (τ i)
  have hδ'0 : 0 < δ' 0 := hδ'_pos 0; have hδ'3 : 0 < δ' 3 := hδ'_pos 3
  have hδ'4 : δ' 4 < 0 := by simpa [δ', he4] using hδ4
  have h32 : δ' 3 ≤ δ' 2 := by
    change δ (e (3 : Fin 4).castSucc) ≤ δ (e (2 : Fin 4).castSucc)
    rw [he_cast 3, he_cast 2]; exact hanti (by decide : (2 : Fin 4) ≤ 3)
  have h21 : δ' 2 ≤ δ' 1 := by
    change δ (e (2 : Fin 4).castSucc) ≤ δ (e (1 : Fin 4).castSucc)
    rw [he_cast 2, he_cast 1]; exact hanti (by decide : (1 : Fin 4) ≤ 2)
  have h10 : δ' 1 ≤ δ' 0 := by
    change δ (e (1 : Fin 4).castSucc) ≤ δ (e (0 : Fin 4).castSucc)
    rw [he_cast 1, he_cast 0]; exact hanti (by decide : (0 : Fin 4) ≤ 1)
  have hconv' : ∃ σ : Equiv.Perm (Fin 4),
      IsStrictConvexQuad (q' (σ 0).castSucc) (q' (σ 1).castSucc)
        (q' (σ 2).castSucc) (q' (σ 3).castSucc) :=
    let ⟨σ, hsc⟩ := hsc
    ⟨σ.trans τ.symm, by simpa [q', he_cast, Equiv.trans_apply] using hsc⟩
  have hset : ({q' 0, q' 1, q' 2, q' 3} : Set _) = {q 0, q 1, q 2, q 3} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · have hk : ∀ i : Fin 4, q' i.castSucc ∈ ({q 0, q 1, q 2, q 3} : Set _) := fun i ↦ by
        dsimp [q']; rw [he_cast]; generalize τ i = k; fin_cases k <;> simp
      rintro (rfl | rfl | rfl | rfl)
      · exact hk 0
      · exact hk 1
      · exact hk 2
      · exact hk 3
    · have hk : ∀ k : Fin 4, q k.castSucc ∈ ({q' 0, q' 1, q' 2, q' 3} : Set _) := fun k ↦ by
        rw [show q k.castSucc = q' (τ.symm k).castSucc by simp [q', he_cast]]
        generalize τ.symm k = i; fin_cases i <;> simp
      rintro (rfl | rfl | rfl | rfl)
      · exact hk 0
      · exact hk 1
      · exact hk 2
      · exact hk 3
  have hmem' : q' 4 ∈ convexHull ℝ ({q' 0, q' 1, q' 2, q' 3} : Set _) := by
    rw [hset]; simpa [q', he4] using hmem
  have hr15_le_r25 := dziobek_norm_le hD' (i := 0) (j := 4) (k := 1) (l := 4)
    (by decide) (by decide) (hq' (by decide)) (hq' (by decide)) (by nlinarith)
  have hr25_lt_r34 := dziobek_norm_lt hD' (i := 1) (j := 4) (k := 2) (l := 3)
    (by decide) (by decide) (hq' (by decide)) (hq' (by decide)) (by nlinarith)
  have htri : ‖q' 0 - q' 1‖ < 2 * ‖q' 2 - q' 3‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub (q' 0) (q' 4) (q' 1)
    rw [norm_sub_rev (q' 4) (q' 1)] at this; linarith
  have h53 := ordered_convex_four_bounds (q := fun i : Fin 4 ↦ q' i.castSucc)
    (δ := fun i : Fin 4 ↦ δ' i.castSucc) hconv' hδ'3 h32 h21 h10
    (fun i j hij ↦ hD' i.castSucc j.castSucc (fun h ↦ hij (Fin.castSucc_injective 4 h)))
  rcases h53 with ⟨_, _, h2lt⟩ | ⟨hord, _, _⟩
  · change 2 * ‖q' 2 - q' 3‖ < ‖q' 0 - q' 1‖ at h2lt; linarith
  · exact ordered_case2_interior_contradiction hq' hD' hδ'0 hδ'3 hδ'4 h21 h10 hord hmem'

private lemma four_points_convex_or_hull {p : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hp : Pairwise (fun i j ↦ p i ≠ p j)) :
    (∃ τ : Equiv.Perm (Fin 4),
      p (τ 3) ∈ convexHull ℝ ({p (τ 0), p (τ 1), p (τ 2)} : Set (EuclideanSpace ℝ (Fin 2)))) ∨
    (∃ σ : Equiv.Perm (Fin 4),
      IsStrictConvexQuad (p (σ 0)) (p (σ 1)) (p (σ 2)) (p (σ 3))) := by
  by_cases hcol : ∃ τ : Equiv.Perm (Fin 4), orient2D (p (τ 0)) (p (τ 1)) (p (τ 2)) = 0
  · left; rcases hcol with ⟨τ, h0⟩
    have hseg : ∀ a b c d : EuclideanSpace ℝ (Fin 2), a ∈ segment ℝ b c →
        a ∈ convexHull ℝ ({b, c, d} : Set _) := fun a b c d ha ↦ by
      rw [← convexHull_pair] at ha
      exact convexHull_mono (by intro x hx; rcases hx with rfl | rfl <;> simp) ha
    rcases collinear_triple_mem_segment (hp (fun h ↦ absurd (τ.injective h) (by decide))) h0 with
        h | h | h
    · refine ⟨Equiv.swap (2 : Fin 4) 3 |>.trans τ, ?_⟩
      simpa [Equiv.trans_apply, Equiv.swap_apply_def] using hseg _ _ _ (p (τ 3)) h
    · refine ⟨Equiv.swap (1 : Fin 4) 3 |>.trans τ, ?_⟩
      have hset : ({p (τ 0), p (τ 3), p (τ 2)} : Set _) = {p (τ 0), p (τ 2), p (τ 3)} := by
        ext; simp; tauto
      simpa [Equiv.trans_apply, Equiv.swap_apply_def, hset] using hseg _ _ _ _ h
    · refine ⟨Equiv.swap (0 : Fin 4) 3 |>.trans τ, ?_⟩
      have hset : ({p (τ 3), p (τ 1), p (τ 2)} : Set _) = {p (τ 1), p (τ 2), p (τ 3)} := by
        ext; simp; tauto
      simpa [Equiv.trans_apply, Equiv.swap_apply_def, hset] using hseg _ _ _ _ h
  · push Not at hcol
    let sw : Equiv.Perm (Fin 4) := if 0 < orient2D (p 0) (p 1) (p 2) then 1 else Equiv.swap 1 2
    have hD : 0 < orient2D (p (sw 0)) (p (sw 1)) (p (sw 2)) := by
      dsimp only [sw]; split_ifs with h
      · exact h
      · have hne0 := hcol 1
        change orient2D (p 0) (p 1) (p 2) ≠ 0 at hne0
        have hlt : orient2D (p 0) (p 1) (p 2) < 0 := lt_of_le_of_ne (le_of_not_gt h) hne0
        simp only [Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte]
        rw [orient2D_swap_bc]; linarith
    let a := p (sw 0); let b := p (sw 1); let c := p (sw 2); let d := p (sw 3)
    have hs0 : orient2D b c d ≠ 0 := by
      have := hcol ((Equiv.swap (0 : Fin 4) 3).trans sw)
      simp only [Equiv.trans_apply, Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte] at this
      rwa [orient2D_cyclic] at this
    have hs1 : orient2D c a d ≠ 0 := by
      have := hcol ((Equiv.swap (1 : Fin 4) 3).trans sw)
      simp only [Equiv.trans_apply, Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte] at this
      have heq : orient2D (p (sw 0)) (p (sw 3)) (p (sw 2)) = orient2D c a d := by
        dsimp only [a, c, d]; simp only [orient2D_def]; ring
      rwa [heq] at this
    have hs2 : orient2D a b d ≠ 0 := by
      simpa [Equiv.trans_apply, Equiv.swap_apply_def, a, b, d] using
        hcol ((Equiv.swap (2 : Fin 4) 3).trans sw)
    have hsum := orient2D_sum_triangle a b c d
    have ho_cab : orient2D c a b = orient2D a b c := by rw [← orient2D_cyclic c a b]
    have ho_bca : orient2D b c a = orient2D a b c := (orient2D_cyclic a b c).symm
    rcases lt_or_gt_of_ne hs0 with h0 | h0 <;> rcases lt_or_gt_of_ne hs1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne hs2 with h2 | h2
    · exfalso; linarith
    · left; refine ⟨(Equiv.swap (2 : Fin 4) 3).trans sw, ?_⟩
      have hmem : c ∈ convexHull ℝ ({a, b, d} : Set _) :=
        (mem_convexHull_triple_iff_orient2D_nonneg h2).mpr
          ⟨by rw [orient2D_swap_bc]; linarith,
           by rw [show orient2D d a c = -orient2D c a d by
             simp only [orient2D_def]; ring]; linarith,
           hD.le⟩
      simpa [Equiv.trans_apply, Equiv.swap_apply_def, a, b, c, d] using hmem
    · left; refine ⟨(Equiv.swap (1 : Fin 4) 3).trans sw, ?_⟩
      have hmem : b ∈ convexHull ℝ ({c, a, d} : Set _) :=
        (mem_convexHull_triple_iff_orient2D_nonneg h1).mpr
          ⟨by rw [orient2D_swap_bc]; linarith,
           by rw [show orient2D d c b = -orient2D b c d by
             simp only [orient2D_def]; ring]; linarith,
           ho_cab.symm ▸ hD.le⟩
      have hset : ({a, d, c} : Set _) = {c, a, d} := by ext; simp; tauto
      simpa [Equiv.trans_apply, Equiv.swap_apply_def, a, b, c, d, hset] using hmem
    · right; refine ⟨(Equiv.swap (2 : Fin 4) 3).trans sw,
        (isStrictConvexQuad_iff _ _ _ _).mpr (Or.inl ⟨?_, ?_, ?_, ?_⟩)⟩ <;>
        simp only [Equiv.trans_apply, Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte]
      · exact h2
      · rw [show orient2D (p (sw 1)) (p (sw 3)) (p (sw 2)) = -orient2D b c d by
          dsimp only [b, c, d]; simp only [orient2D_def]; ring]; linarith
      · rw [show orient2D (p (sw 3)) (p (sw 2)) (p (sw 0)) = orient2D c a d by
          dsimp only [a, c, d]; simp only [orient2D_def]; ring]; exact h1
      · dsimp only [a, b, c] at ho_cab; exact ho_cab.symm ▸ hD
    · left; refine ⟨(Equiv.swap (0 : Fin 4) 3).trans sw, ?_⟩
      have hmem : a ∈ convexHull ℝ ({b, c, d} : Set _) :=
        (mem_convexHull_triple_iff_orient2D_nonneg h0).mpr
          ⟨by rw [orient2D_swap_bc]; linarith,
           by rw [show orient2D d b a = -orient2D a b d by
             simp only [orient2D_def]; ring]; linarith,
           ho_bca.symm ▸ hD.le⟩
      have hset : ({d, b, c} : Set _) = {b, c, d} := by ext; simp; tauto
      simpa [Equiv.trans_apply, Equiv.swap_apply_def, a, b, c, d, hset] using hmem
    · right; refine ⟨sw, (isStrictConvexQuad_iff _ _ _ _).mpr
        (Or.inl ⟨hD, h0, by rw [orient2D_swap_bc]; linarith, by rw [orient2D_cyclic]; exact h2⟩)⟩
    · right
      refine ⟨(Equiv.swap (2 : Fin 4) 3).trans ((Equiv.swap (1 : Fin 4) 3).trans sw),
        (isStrictConvexQuad_iff _ _ _ _).mpr (Or.inl ⟨?_, ?_, ?_, ?_⟩)⟩ <;>
        simp only [Equiv.trans_apply, Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte]
      · rw [show orient2D (p (sw 0)) (p (sw 3)) (p (sw 1)) = -orient2D a b d by
          dsimp only [a, b, d]; exact orient2D_swap_bc _ _ _]; linarith
      · rw [show orient2D (p (sw 3)) (p (sw 1)) (p (sw 2)) = orient2D b c d by
          dsimp only [b, c, d]; exact orient2D_cyclic _ _ _]; exact h0
      · dsimp only [a, b, c] at ho_bca; exact ho_bca.symm ▸ hD
      · rw [show orient2D (p (sw 2)) (p (sw 0)) (p (sw 3)) = orient2D c a d by rfl]; exact h1
    · left; exact ⟨sw, (mem_convexHull_triple_iff_orient2D_nonneg hD).mpr ⟨h0.le, h1.le, h2.le⟩⟩

private lemma impossible_five_ppppm {q : Fin 5 → EuclideanSpace ℝ (Fin 2)} {z : ℝ} {δ Δ : Fin 5 → ℝ}
    (hq : Pairwise (fun i j ↦ q i ≠ q j))
    (hΔ0 : 0 < Δ 0) (hΔ1 : 0 < Δ 1) (hΔ2 : 0 < Δ 2) (hΔ3 : 0 < Δ 3) (hΔ4 : Δ 4 < 0)
    (hδ0 : 0 < δ 0) (hδ1 : 0 < δ 1) (hδ2 : 0 < δ 2) (hδ3 : 0 < δ 3) (hδ4 : δ 4 < 0)
    (hsum : ∑ i, Δ i = 0) (hmom : ∑ i, Δ i • q i = 0)
    (hD : ∀ i j, i ≠ j → 1 / ‖q i - q j‖ ^ 3 = z - δ i * δ j) : False := by
  have hS : 0 < -Δ 4 := by linarith
  have hsum4 : Δ 0 + Δ 1 + Δ 2 + Δ 3 = -Δ 4 := by rw [Fin.sum_univ_five] at hsum; linarith
  have hmem4 : q 4 ∈ convexHull ℝ ({q 0, q 1, q 2, q 3} : Set _) := by
    refine mem_convexHull_of_exists_fintype (ι := Fin 4)
      (fun i ↦ Δ i.castSucc / (-Δ 4)) (fun i ↦ q i.castSucc)
      (fun i ↦ div_nonneg (by fin_cases i <;>
        [exact hΔ0.le; exact hΔ1.le; exact hΔ2.le; exact hΔ3.le]) hS.le)
      ?_ (fun i ↦ by fin_cases i <;> simp) ?_
    · rw [Fin.sum_univ_four]
      change Δ 0 / -Δ 4 + Δ 1 / -Δ 4 + Δ 2 / -Δ 4 + Δ 3 / -Δ 4 = 1
      rw [← add_div, ← add_div, ← add_div, hsum4, div_self hS.ne']
    · rw [Fin.sum_univ_five] at hmom
      have hvec : Δ 0 • q 0 + Δ 1 • q 1 + Δ 2 • q 2 + Δ 3 • q 3 = (-Δ 4) • q 4 := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hmom
      rw [Fin.sum_univ_four]
      change (Δ 0 / -Δ 4) • q 0 + (Δ 1 / -Δ 4) • q 1 + (Δ 2 / -Δ 4) • q 2 +
        (Δ 3 / -Δ 4) • q 3 = q 4
      calc _ = (-Δ 4)⁻¹ • (Δ 0 • q 0 + Δ 1 • q 1 + Δ 2 • q 2 + Δ 3 • q 3) := by
            simp only [smul_add, smul_smul, div_eq_inv_mul]
        _ = q 4 := by rw [hvec, smul_smul, inv_mul_cancel₀ hS.ne', one_smul]
  rcases four_points_convex_or_hull (p := fun i : Fin 4 ↦ q i.castSucc)
      (fun i j hij ↦ hq (fun h ↦ hij (Fin.castSucc_injective 4 h))) with ⟨τ, hτ⟩ | hconv
  · have hδ_pos : ∀ i : Fin 4, 0 < δ i.castSucc := fun i ↦ by fin_cases i <;> assumption
    refine not_mem_convexHull_of_lt_dist (a := q 4) (b := q (τ 3).castSucc) ?_ hτ
    intro x hx
    have hlt : ∀ k : Fin 3, ‖q 4 - q (τ k.castSucc).castSucc‖ <
        ‖q (τ 3).castSucc - q (τ k.castSucc).castSucc‖ := fun k ↦ by
      have hk3 : (τ k.castSucc).castSucc ≠ (τ 3).castSucc := fun h ↦ by
        have := τ.injective (Fin.castSucc_injective 4 h); fin_cases k <;> simp at this
      have h4k : (4 : Fin 5) ≠ (τ k.castSucc).castSucc := fun h ↦ by
        have hv := congrArg Fin.val h; simp at hv; omega
      have h43 : (τ 3).castSucc ≠ (τ k.castSucc).castSucc := hk3.symm
      exact dziobek_norm_lt hD h4k h43 (hq h4k) (hq h43)
        (by nlinarith [hδ_pos (τ 3), hδ_pos (τ k.castSucc)])
    rcases hx with rfl | rfl | hx
    · exact hlt 0
    · exact hlt 1
    · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hlt 2
  · exact impossible_convex_four_plus_interior_signs_ppppm hq
      (let ⟨σ, hσ⟩ := hconv; ⟨σ, hσ.isConvexQuad⟩) hmem4 hδ0 hδ1 hδ2 hδ3 hδ4 hD

private lemma impossible_five_pppmm_normalized
    {q : Fin 5 → EuclideanSpace ℝ (Fin 2)} {z : ℝ} {δ : Fin 5 → ℝ}
    (hq : Pairwise (fun i j ↦ q i ≠ q j))
    (hδ0 : 0 < δ 0) (hδ1 : 0 < δ 1) (hδ2 : 0 < δ 2) (hδ3 : δ 3 < 0) (hδ4 : δ 4 < 0)
    (hD : ∀ i j, i ≠ j → 1 / ‖q i - q j‖ ^ 3 = z - δ i * δ j)
    (hpos : 0 < orient2D (q 0) (q 1) (q 2)) (he03 : orient2D (q 1) (q 2) (q 3) < 0)
    (he13 : 0 ≤ orient2D (q 2) (q 0) (q 3)) (he23 : 0 ≤ orient2D (q 0) (q 1) (q 3))
    (he04 : 0 < orient2D (q 1) (q 2) (q 4)) (he14 : orient2D (q 2) (q 0) (q 4) < 0) : False := by
  rcases lt_or_ge (orient2D (q 0) (q 1) (q 4)) 0 with he24 | he24
  · have hmem : q 0 ∈ convexHull ℝ ({q 4, q 1, q 2} : Set _) := by
      have hset : ({q 4, q 1, q 2} : Set _) = {q 1, q 2, q 4} := by ext; simp; tauto
      rw [hset, mem_convexHull_triple_iff_orient2D_nonneg he04]
      exact ⟨by rw [orient2D_swap_bc]; linarith,
        by rw [show orient2D (q 4) (q 1) (q 0) = -orient2D (q 0) (q 1) (q 4) by
          simp only [orient2D_def]; ring]; linarith,
        by rw [← orient2D_cyclic (q 0) (q 1) (q 2)]; exact hpos.le⟩
    let f : Fin 4 → Fin 5 := ![4, 1, 2, 0]
    have hf : Function.Injective f := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [f]
    exact impossible_concave_four_signs_mppp (q := q ∘ f) (δ := δ ∘ f)
      (fun i j hij ↦ hq (fun h ↦ hij (hf h))) hmem hδ4 hδ1 hδ2 hδ0
      (fun i j hij ↦ hD (f i) (f j) (fun h ↦ hij (hf h)))
  · have ho340 : 0 < orient2D (q 3) (q 4) (q 0) := by
      by_contra hle; push Not at hle
      have h1 : orient2D (q 2) (q 4) (q 0) = -orient2D (q 2) (q 0) (q 4) := orient2D_swap_bc _ _ _
      have h2 : orient2D (q 4) (q 3) (q 0) = -orient2D (q 3) (q 4) (q 0) := orient2D_swap_ab _ _ _
      have h3 : orient2D (q 3) (q 2) (q 0) = orient2D (q 2) (q 0) (q 3) := orient2D_cyclic _ _ _
      have htri : 0 < orient2D (q 2) (q 4) (q 3) := by
        linarith [orient2D_sum_triangle (q 2) (q 4) (q 3) (q 0)]
      have hmem : q 0 ∈ convexHull ℝ ({q 2, q 4, q 3} : Set _) :=
        (mem_convexHull_triple_iff_orient2D_nonneg htri).mpr
          ⟨by linarith, by linarith, by linarith⟩
      refine not_mem_convexHull_of_dist_lt_point (b := q 0) (c := q 2) ?_ hmem
      intro x hx; rcases hx with rfl | rfl | hx
      · rw [sub_self, norm_zero]; exact norm_pos_iff.mpr (sub_ne_zero.mpr (hq (by decide)))
      · exact dziobek_norm_lt hD (by decide) (by decide)
          (hq (by decide)) (hq (by decide)) (by nlinarith)
      · rw [Set.mem_singleton_iff] at hx; rw [hx]
        exact dziobek_norm_lt hD (by decide) (by decide)
          (hq (by decide)) (hq (by decide)) (by nlinarith)
    have ho341 : 0 ≤ orient2D (q 3) (q 4) (q 1) := by
      have hpl := orient2D_plucker (q 0) (q 1) (q 2) (q 3) (q 4)
      exact nonneg_of_mul_nonneg_right (by rw [hpl]; nlinarith) hpos
    let f : Fin 4 → Fin 5 := ![0, 1, 3, 4]
    have hf : Function.Injective f := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [f]
    have hquad : IsConvexQuad (q 0) (q 1) (q 3) (q 4) :=
      (isConvexQuad_iff _ _ _ _).mpr
        ⟨⟨hq (by decide), hq (by decide), hq (by decide), hq (by decide), hq (by decide),
          hq (by decide)⟩, Or.inr (Or.inr (Or.inl ho340.ne')),
          Or.inl ⟨he23, by rw [orient2D_cyclic (q 1) (q 3) (q 4)]; exact ho341,
            ho340.le, by rw [orient2D_cyclic (q 4) (q 0) (q 1)]; exact he24⟩⟩
    exact impossible_convex_four_signs_ppmm (q := q ∘ f) (δ := δ ∘ f) hquad
      hδ0 hδ1 hδ3 hδ4 (fun i j hij ↦ hD (f i) (f j) (fun h ↦ hij (hf h)))

private lemma impossible_five_pppmm_single_neg
    {q : Fin 5 → EuclideanSpace ℝ (Fin 2)} {z : ℝ} {δ : Fin 5 → ℝ}
    (hq : Pairwise (fun i j ↦ q i ≠ q j))
    (hδ0 : 0 < δ 0) (hδ1 : 0 < δ 1) (hδ2 : 0 < δ 2) (hδ3 : δ 3 < 0) (hδ4 : δ 4 < 0)
    (hD : ∀ i j, i ≠ j → 1 / ‖q i - q j‖ ^ 3 = z - δ i * δ j)
    (hpos : 0 < orient2D (q 0) (q 1) (q 2)) (he03 : orient2D (q 1) (q 2) (q 3) < 0)
    (he13 : 0 ≤ orient2D (q 2) (q 0) (q 3)) (he23 : 0 ≤ orient2D (q 0) (q 1) (q 3))
    (he04 : 0 < orient2D (q 1) (q 2) (q 4))
    (hor : orient2D (q 2) (q 0) (q 4) < 0 ∨ orient2D (q 0) (q 1) (q 4) < 0) : False := by
  rcases hor with h14 | h24
  · exact impossible_five_pppmm_normalized hq hδ0 hδ1 hδ2 hδ3 hδ4 hD hpos he03 he13 he23 he04 h14
  · let sw : Equiv.Perm (Fin 5) := Equiv.swap 1 2
    have hq' : Pairwise (fun a b ↦ reflectX (q (sw a)) ≠ reflectX (q (sw b))) := fun a b hab h ↦
      hq (fun he ↦ hab (sw.injective he)) (by
        have := reflectX_norm (q (sw a)) (q (sw b)); rw [h, sub_self, norm_zero] at this
        exact sub_eq_zero.mp (norm_eq_zero.mp this.symm))
    have hD' : ∀ a b, a ≠ b → 1 / ‖reflectX (q (sw a)) - reflectX (q (sw b))‖ ^ 3 =
        z - δ (sw a) * δ (sw b) := fun a b hab ↦ by
      rw [reflectX_norm]; exact hD (sw a) (sw b) (fun h ↦ hab (sw.injective h))
    have hsw : sw 0 = 0 ∧ sw 1 = 2 ∧ sw 2 = 1 ∧ sw 3 = 3 ∧ sw 4 = 4 := by decide
    refine impossible_five_pppmm_normalized (q := fun a ↦ reflectX (q (sw a))) (δ := δ ∘ sw)
      hq' (by simpa [hsw.1] using hδ0) (by simpa [hsw.2.1] using hδ2)
      (by simpa [hsw.2.2.1] using hδ1) (by simpa [hsw.2.2.2.1] using hδ3)
      (by simpa [hsw.2.2.2.2] using hδ4) hD' ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [hsw.1, hsw.2.1, hsw.2.2.1, hsw.2.2.2.1, hsw.2.2.2.2, reflectX_orient2D]
    · rw [orient2D_swap_bc]; linarith
    · rw [orient2D_swap_ab]; linarith
    · rw [orient2D_swap_ab]; linarith
    · rw [orient2D_swap_ab]; linarith
    · rw [orient2D_swap_ab]; linarith
    · rw [orient2D_swap_ab]; linarith

private lemma impossible_five_pppmm_pos
    {q : Fin 5 → EuclideanSpace ℝ (Fin 2)} {z : ℝ} {δ Δ : Fin 5 → ℝ}
    (hq : Pairwise (fun i j ↦ q i ≠ q j))
    (hΔ0 : 0 < Δ 0) (hΔ1 : 0 < Δ 1) (hΔ2 : 0 < Δ 2) (hΔ3 : Δ 3 < 0) (hΔ4 : Δ 4 < 0)
    (hδ0 : 0 < δ 0) (hδ1 : 0 < δ 1) (hδ2 : 0 < δ 2) (hδ3 : δ 3 < 0) (hδ4 : δ 4 < 0)
    (hsum : ∑ i, Δ i = 0) (hmom : ∑ i, Δ i • q i = 0)
    (hD : ∀ i j, i ≠ j → 1 / ‖q i - q j‖ ^ 3 = z - δ i * δ j)
    (hpos : 0 < orient2D (q 0) (q 1) (q 2)) : False := by
  have hnot_tri : ∀ {a b : Fin 5}, a ≠ b → b ≠ 0 → b ≠ 1 → b ≠ 2 →
      δ a < 0 → δ b < 0 → q a ∉ convexHull ℝ ({q 0, q 1, q 2} : Set _) :=
    fun {a b} hab hb0 hb1 hb2 hδa hδb ↦ by
      refine not_mem_convexHull_of_dist_lt_point (b := q a) (c := q b) ?_
      intro x hx; rcases hx with rfl | rfl | hx
      · exact dziobek_norm_lt hD hb0.symm hab (hq hb0.symm) (hq hab) (by nlinarith)
      · exact dziobek_norm_lt hD hb1.symm hab (hq hb1.symm) (hq hab) (by nlinarith)
      · rw [Set.mem_singleton_iff] at hx; rw [hx]
        exact dziobek_norm_lt hD hb2.symm hab (hq hb2.symm) (hq hab) (by nlinarith)
  have hnot3 : q 3 ∉ convexHull ℝ ({q 0, q 1, q 2} : Set _) :=
    hnot_tri (by decide) (by decide) (by decide) (by decide) hδ3 hδ4
  have hnot4 : q 4 ∉ convexHull ℝ ({q 0, q 1, q 2} : Set _) :=
    hnot_tri (by decide) (by decide) (by decide) (by decide) hδ4 hδ3
  have hS : 0 < Δ 0 + Δ 1 + Δ 2 := by linarith
  have hS34 : -Δ 3 + -Δ 4 = Δ 0 + Δ 1 + Δ 2 := by rw [Fin.sum_univ_five] at hsum; linarith
  have hbar : Δ 0 • q 0 + Δ 1 • q 1 + Δ 2 • q 2 = (-Δ 3) • q 3 + (-Δ 4) • q 4 := by
    rw [Fin.sum_univ_five] at hmom
    have : Δ 0 • q 0 + Δ 1 • q 1 + Δ 2 • q 2 = -(Δ 3 • q 3 + Δ 4 • q 4) :=
      eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact hmom)
    rw [this, neg_add, neg_smul, neg_smul]
  have hcomb_pos : ∀ a b : EuclideanSpace ℝ (Fin 2),
      0 < Δ 0 * orient2D a b (q 0) + Δ 1 * orient2D a b (q 1) + Δ 2 * orient2D a b (q 2) →
      0 < (-Δ 3) * orient2D a b (q 3) + (-Δ 4) * orient2D a b (q 4) := fun a b h ↦ by
    let S := Δ 0 + Δ 1 + Δ 2
    have hw3 : Δ 0 / S + Δ 1 / S + Δ 2 / S = 1 := by
      rw [← add_div, ← add_div]; exact div_self hS.ne'
    have hw2 : (-Δ 3) / S + (-Δ 4) / S = 1 := by
      rw [← add_div, hS34]; exact div_self hS.ne'
    have hpt : (Δ 0 / S) • q 0 + (Δ 1 / S) • q 1 + (Δ 2 / S) • q 2 =
        ((-Δ 3) / S) • q 3 + ((-Δ 4) / S) • q 4 := by
      simp only [div_eq_inv_mul, ← smul_smul, ← smul_add, hbar]
    have h12 : Δ 0 / S * orient2D a b (q 0) + Δ 1 / S * orient2D a b (q 1) +
          Δ 2 / S * orient2D a b (q 2) =
        (-Δ 3) / S * orient2D a b (q 3) + (-Δ 4) / S * orient2D a b (q 4) := by
      rw [← orient2D_comb3 (a := a) (b := b) hw3, hpt, orient2D_comb2 (a := a) (b := b) hw2]
    simp only [div_mul_eq_mul_div, ← add_div] at h12
    exact (div_pos_iff_of_pos_right hS).mp (h12 ▸ div_pos h hS)
  have hstr0 : 0 < (-Δ 3) * orient2D (q 1) (q 2) (q 3) + (-Δ 4) * orient2D (q 1) (q 2) (q 4) :=
    hcomb_pos (q 1) (q 2) (by
      rw [orient2D_self_mid, orient2D_self_right, orient2D_cyclic (q 1) (q 2) (q 0),
        orient2D_cyclic (q 2) (q 0) (q 1)]; nlinarith)
  have hstr1 : 0 < (-Δ 3) * orient2D (q 2) (q 0) (q 3) + (-Δ 4) * orient2D (q 2) (q 0) (q 4) :=
    hcomb_pos (q 2) (q 0) (by
      rw [orient2D_self_right, orient2D_self_mid, orient2D_cyclic (q 2) (q 0) (q 1)]; nlinarith)
  have hstr2 : 0 < (-Δ 3) * orient2D (q 0) (q 1) (q 3) + (-Δ 4) * orient2D (q 0) (q 1) (q 4) :=
    hcomb_pos (q 0) (q 1) (by rw [orient2D_self_mid, orient2D_self_right]; nlinarith)
  have hneg3 : orient2D (q 1) (q 2) (q 3) < 0 ∨ orient2D (q 2) (q 0) (q 3) < 0 ∨
      orient2D (q 0) (q 1) (q 3) < 0 := by
    by_contra h; push Not at h; exact hnot3 ((mem_convexHull_triple_iff_orient2D_nonneg hpos).mpr h)
  have hneg4 : orient2D (q 1) (q 2) (q 4) < 0 ∨ orient2D (q 2) (q 0) (q 4) < 0 ∨
      orient2D (q 0) (q 1) (q 4) < 0 := by
    by_contra h; push Not at h; exact hnot4 ((mem_convexHull_triple_iff_orient2D_nonneg hpos).mpr h)
  have hpos_of_neg : ∀ {w1 w2 u v : ℝ}, w1 < 0 → w2 < 0 →
      0 < (-w1) * u + (-w2) * v → u < 0 → 0 < v := fun {w1 w2 u v} h1 h2 hsum_uv hu ↦ by
    have hneg1 : (-w1) * u < 0 := mul_neg_of_pos_of_neg (by linarith) hu
    have hpos2 : 0 < (-w2) * v := by linarith
    exact pos_of_mul_pos_right hpos2 (by linarith)
  have hc1 : 0 < orient2D (q 1) (q 2) (q 0) := (orient2D_cyclic (q 0) (q 1) (q 2)).symm ▸ hpos
  have hc2 : 0 < orient2D (q 2) (q 0) (q 1) := orient2D_cyclic (q 2) (q 0) (q 1) ▸ hpos
  have hcyc : ∀ (f : Fin 5 → Fin 5), Function.Injective f →
      0 < δ (f 0) → 0 < δ (f 1) → 0 < δ (f 2) → δ (f 3) < 0 → δ (f 4) < 0 →
      0 < orient2D (q (f 0)) (q (f 1)) (q (f 2)) →
      orient2D (q (f 1)) (q (f 2)) (q (f 3)) < 0 →
      0 ≤ orient2D (q (f 2)) (q (f 0)) (q (f 3)) →
      0 ≤ orient2D (q (f 0)) (q (f 1)) (q (f 3)) →
      0 < orient2D (q (f 1)) (q (f 2)) (q (f 4)) →
      orient2D (q (f 2)) (q (f 0)) (q (f 4)) < 0 ∨
        orient2D (q (f 0)) (q (f 1)) (q (f 4)) < 0 → False :=
    fun f hf hd0 hd1 hd2 hd3 hd4 ht h03 h13 h23 h04 hor ↦
      impossible_five_pppmm_single_neg (q := q ∘ f) (δ := δ ∘ f)
        (fun a b hab ↦ hq (fun h ↦ hab (hf h))) hd0 hd1 hd2 hd3 hd4
        (fun a b hab ↦ hD (f a) (f b) (fun h ↦ hab (hf h))) ht h03 h13 h23 h04 hor
  by_cases a0 : orient2D (q 1) (q 2) (q 3) < 0
  · by_cases a1 : orient2D (q 2) (q 0) (q 3) < 0
    · by_cases a2 : orient2D (q 0) (q 1) (q 3) < 0
      · rcases hneg4 with b | b | b
        · exact absurd b (hpos_of_neg hΔ3 hΔ4 hstr0 a0).not_gt
        · exact absurd b (hpos_of_neg hΔ3 hΔ4 hstr1 a1).not_gt
        · exact absurd b (hpos_of_neg hΔ3 hΔ4 hstr2 a2).not_gt
      · have b0 := hpos_of_neg hΔ3 hΔ4 hstr0 a0
        have b1 := hpos_of_neg hΔ3 hΔ4 hstr1 a1
        have b2 : orient2D (q 0) (q 1) (q 4) < 0 := hneg4.elim (fun h ↦ absurd h b0.not_gt)
          (fun h ↦ h.elim (fun h ↦ absurd h b1.not_gt) id)
        have a2p : 0 < orient2D (q 0) (q 1) (q 3) :=
          hpos_of_neg hΔ4 hΔ3 (by rw [add_comm]; exact hstr2) b2
        exact hcyc ![2, 0, 1, 4, 3] (by decide) hδ2 hδ0 hδ1 hδ4 hδ3 hc2 b2 b0.le b1.le
          a2p (Or.inl a0)
    · by_cases a2 : orient2D (q 0) (q 1) (q 3) < 0
      · have b0 := hpos_of_neg hΔ3 hΔ4 hstr0 a0
        have b2 := hpos_of_neg hΔ3 hΔ4 hstr2 a2
        have b1 : orient2D (q 2) (q 0) (q 4) < 0 := hneg4.elim (fun h ↦ absurd h b0.not_gt)
          (fun h ↦ h.elim id (fun h ↦ absurd h b2.not_gt))
        have a1p : 0 < orient2D (q 2) (q 0) (q 3) :=
          hpos_of_neg hΔ4 hΔ3 (by rw [add_comm]; exact hstr1) b1
        exact hcyc ![1, 2, 0, 4, 3] (by decide) hδ1 hδ2 hδ0 hδ4 hδ3 hc1 b1 b2.le b0.le
          a1p (Or.inl a2)
      · have b0 := hpos_of_neg hΔ3 hΔ4 hstr0 a0
        exact hcyc ![0, 1, 2, 3, 4] (by decide) hδ0 hδ1 hδ2 hδ3 hδ4 hpos a0 (le_of_not_gt a1)
          (le_of_not_gt a2) b0 (hneg4.elim (fun h ↦ absurd h b0.not_gt) id)
  · by_cases a1 : orient2D (q 2) (q 0) (q 3) < 0
    · by_cases a2 : orient2D (q 0) (q 1) (q 3) < 0
      · have b1 := hpos_of_neg hΔ3 hΔ4 hstr1 a1
        have b2 := hpos_of_neg hΔ3 hΔ4 hstr2 a2
        have b0 : orient2D (q 1) (q 2) (q 4) < 0 := hneg4.elim id
          (fun h ↦ h.elim (fun h ↦ absurd h b1.not_gt) (fun h ↦ absurd h b2.not_gt))
        have a0p : 0 < orient2D (q 1) (q 2) (q 3) :=
          hpos_of_neg hΔ4 hΔ3 (by rw [add_comm]; exact hstr0) b0
        exact hcyc ![0, 1, 2, 4, 3] (by decide) hδ0 hδ1 hδ2 hδ4 hδ3 hpos b0 b1.le b2.le
          a0p (Or.inl a1)
      · have b1 := hpos_of_neg hΔ3 hΔ4 hstr1 a1
        exact hcyc ![1, 2, 0, 3, 4] (by decide) hδ1 hδ2 hδ0 hδ3 hδ4 hc1 a1 (le_of_not_gt a2)
          (le_of_not_gt a0) b1
          (hneg4.elim (fun h ↦ Or.inr h) (fun h ↦ h.elim (fun h ↦ absurd h b1.not_gt) Or.inl))
    · have a2 : orient2D (q 0) (q 1) (q 3) < 0 :=
        hneg3.elim (fun h ↦ absurd h a0) (fun h ↦ h.elim (fun h ↦ absurd h a1) id)
      have b2 := hpos_of_neg hΔ3 hΔ4 hstr2 a2
      exact hcyc ![2, 0, 1, 3, 4] (by decide) hδ2 hδ0 hδ1 hδ3 hδ4 hc2 a2 (le_of_not_gt a0)
        (le_of_not_gt a1) b2
        (hneg4.elim Or.inl (fun h ↦ h.elim Or.inr (fun h ↦ absurd h b2.not_gt)))

private lemma impossible_five_pppmm {q : Fin 5 → EuclideanSpace ℝ (Fin 2)} {z : ℝ} {δ Δ : Fin 5 → ℝ}
    (hq : Pairwise (fun i j ↦ q i ≠ q j))
    (hΔ0 : 0 < Δ 0) (hΔ1 : 0 < Δ 1) (hΔ2 : 0 < Δ 2) (hΔ3 : Δ 3 < 0) (hΔ4 : Δ 4 < 0)
    (hδ0 : 0 < δ 0) (hδ1 : 0 < δ 1) (hδ2 : 0 < δ 2) (hδ3 : δ 3 < 0) (hδ4 : δ 4 < 0)
    (hsum : ∑ i, Δ i = 0) (hmom : ∑ i, Δ i • q i = 0)
    (hD : ∀ i j, i ≠ j → 1 / ‖q i - q j‖ ^ 3 = z - δ i * δ j) : False := by
  have hne012 : orient2D (q 0) (q 1) (q 2) ≠ 0 :=
    impossible_collinear_triple_pos_neg hq hD (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hδ0 hδ1 hδ2 hδ3
  rcases lt_or_gt_of_ne hne012 with hlt | hgt
  · refine impossible_five_pppmm_pos (q := fun i ↦ reflectX (q i)) (δ := δ) (Δ := Δ)
      ?_ hΔ0 hΔ1 hΔ2 hΔ3 hΔ4 hδ0 hδ1 hδ2 hδ3 hδ4 hsum ?_
      (fun i j hij ↦ by rw [reflectX_norm]; exact hD i j hij)
      (by rw [reflectX_orient2D]; linarith)
    · intro i j hij h
      have := reflectX_norm (q i) (q j); rw [h, sub_self, norm_zero] at this
      exact hq hij (sub_eq_zero.mp (norm_eq_zero.mp this.symm))
    · refine e2_ext ?_ ?_
      · rw [e2_sum_apply]
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hmom
        rw [e2_sum_apply] at h0; simpa [reflectX_zero, PiLp.smul_apply] using h0
      · rw [e2_sum_apply]
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hmom
        rw [e2_sum_apply] at h1
        simpa [reflectX_one, PiLp.smul_apply, Finset.sum_neg_distrib] using h1
  · exact impossible_five_pppmm_pos hq hΔ0 hΔ1 hΔ2 hΔ3 hΔ4 hδ0 hδ1 hδ2 hδ3 hδ4
      hsum hmom hD hgt

private lemma impossible_planar_five_dziobek_signs_of_three_pos
    {q : Fin 5 → EuclideanSpace ℝ (Fin 2)} {z : ℝ} {δ Δ : Fin 5 → ℝ}
    (hq : Pairwise (fun i j ↦ q i ≠ q j))
    (hδ : ∀ i, δ i ≠ 0) (hsign : ∀ i, 0 < Δ i / δ i)
    (hsum : ∑ i, Δ i = 0) (hmom : ∑ i, Δ i • q i = 0)
    (hD : ∀ i j, i ≠ j → 1 / ‖q i - q j‖ ^ 3 = z - δ i * δ j)
    (hcard : 3 ≤ (Finset.univ.filter fun i : Fin 5 ↦ 0 < Δ i).card) : False := by
  have hΔ_ne : ∀ i, Δ i ≠ 0 := fun i h0 ↦ by
    have := hsign i; rw [h0, zero_div] at this; linarith
  have hsame : ∀ i, (0 < Δ i ↔ 0 < δ i) ∧ (Δ i < 0 ↔ δ i < 0) := fun i ↦ by
    have hi := hsign i
    exact ⟨⟨fun h ↦ by
        by_contra hle; push Not at hle
        linarith [div_neg_of_pos_of_neg h (lt_of_le_of_ne hle (hδ i))],
      fun h ↦ by
        by_contra hle; push Not at hle
        linarith [div_neg_of_neg_of_pos (lt_of_le_of_ne hle (hΔ_ne i)) h]⟩,
      ⟨fun h ↦ by
        by_contra hge; push Not at hge
        linarith [div_neg_of_neg_of_pos h (lt_of_le_of_ne hge (hδ i).symm)],
      fun h ↦ by
        by_contra hge; push Not at hge
        linarith [div_neg_of_pos_of_neg (lt_of_le_of_ne hge (hΔ_ne i).symm) h]⟩⟩
  let τ : Equiv.Perm (Fin 5) := Tuple.sort (fun i : Fin 5 ↦ -Δ i)
  have hanti : Antitone (Δ ∘ τ) := fun i j hij ↦ by
    have h := Tuple.monotone_sort (fun k : Fin 5 ↦ -Δ k) hij
    dsimp only [Function.comp_apply] at h ⊢; linarith
  let q' := q ∘ τ; let δ' := δ ∘ τ; let Δ' := Δ ∘ τ
  have hq' : Pairwise (fun i j ↦ q' i ≠ q' j) := fun i j hij ↦ hq (fun h ↦ hij (τ.injective h))
  have hD' : ∀ i j, i ≠ j → 1 / ‖q' i - q' j‖ ^ 3 = z - δ' i * δ' j := fun i j hij ↦
    hD (τ i) (τ j) (fun h ↦ hij (τ.injective h))
  have hsum' : ∑ i, Δ' i = 0 := by simpa [Δ'] using (Equiv.sum_comp τ Δ).trans hsum
  have hmom' : ∑ i, Δ' i • q' i = 0 := by
    simpa [Δ', q'] using (Equiv.sum_comp τ (fun i ↦ Δ i • q i)).trans hmom
  have hcard' : 3 ≤ (Finset.univ.filter fun i : Fin 5 ↦ 0 < Δ' i).card := by
    have heq : (Finset.univ.filter fun i : Fin 5 ↦ 0 < Δ' i).card =
        (Finset.univ.filter fun i : Fin 5 ↦ 0 < Δ i).card :=
      Finset.card_bij (fun i _ ↦ τ i) (fun i hi ↦ by simp_all [Δ'])
        (fun _ _ _ _ h ↦ τ.injective h) (fun j hj ↦ ⟨τ.symm j, by simp_all [Δ'], by simp⟩)
    omega
  have hpos_of_card : ∀ k : Fin 5, k.val < (Finset.univ.filter fun i : Fin 5 ↦ 0 < Δ' i).card →
      0 < Δ' k := fun k hk ↦ by
    by_contra hle; push Not at hle
    have hsub : (Finset.univ.filter fun i : Fin 5 ↦ 0 < Δ' i) ⊆
        Finset.univ.filter fun i : Fin 5 ↦ i.val < k.val := fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hge; push Not at hge; linarith [hanti hge, hi.2]
    have hbound : (Finset.univ.filter fun i : Fin 5 ↦ i.val < k.val).card ≤ k.val := by
      calc (Finset.univ.filter fun i : Fin 5 ↦ i.val < k.val).card
          ≤ (Finset.range k.val).card := Finset.card_le_card_of_injOn Fin.val
            (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
        _ = k.val := Finset.card_range k.val
    linarith [Finset.card_le_card hsub]
  have hΔ'0 : 0 < Δ' 0 := hpos_of_card 0 (by omega)
  have hΔ'1 : 0 < Δ' 1 := hpos_of_card 1 (by omega)
  have hΔ'2 : 0 < Δ' 2 := hpos_of_card 2 (by omega)
  have hΔ'4 : Δ' 4 < 0 := by
    by_contra hge; push Not at hge
    have hall : ∀ i : Fin 5, 0 < Δ' i := fun i ↦
      lt_of_le_of_ne (le_trans hge (hanti (Fin.le_last i))) (hΔ_ne (τ i)).symm
    rw [Fin.sum_univ_five] at hsum'
    linarith [hall 0, hall 1, hall 2, hall 3, hall 4]
  rcases lt_or_gt_of_ne (hΔ_ne (τ 3)) with hΔ'3 | hΔ'3
  · exact impossible_five_pppmm hq' hΔ'0 hΔ'1 hΔ'2 hΔ'3 hΔ'4
      ((hsame (τ 0)).1.mp hΔ'0) ((hsame (τ 1)).1.mp hΔ'1) ((hsame (τ 2)).1.mp hΔ'2)
      ((hsame (τ 3)).2.mp hΔ'3) ((hsame (τ 4)).2.mp hΔ'4) hsum' hmom' hD'
  · exact impossible_five_ppppm hq' hΔ'0 hΔ'1 hΔ'2 hΔ'3 hΔ'4
      ((hsame (τ 0)).1.mp hΔ'0) ((hsame (τ 1)).1.mp hΔ'1) ((hsame (τ 2)).1.mp hΔ'2)
      ((hsame (τ 3)).1.mp hΔ'3) ((hsame (τ 4)).2.mp hΔ'4) hsum' hmom' hD'

/-- No planar configuration of five pairwise distinct points admits a Dziobek inverse-cube
representation `1 / ‖q i - q j‖ ^ 3 = z - δ i * δ j` with nonzero `δ` and homogeneous barycentric
coordinates `Δ` satisfying `0 < Δ i / δ i` for every `i`. -/
theorem impossible_planar_five_dziobek_signs
    {q : Fin 5 → EuclideanSpace ℝ (Fin 2)} {z : ℝ} {δ Δ : Fin 5 → ℝ}
    (hq : Pairwise (fun i j ↦ q i ≠ q j))
    (hδ : ∀ i, δ i ≠ 0) (hsign : ∀ i, 0 < Δ i / δ i)
    (hsum : ∑ i, Δ i = 0) (hmom : ∑ i, Δ i • q i = 0)
    (hD : ∀ i j, i ≠ j → 1 / ‖q i - q j‖ ^ 3 = z - δ i * δ j) : False := by
  have hΔ_ne : ∀ i, Δ i ≠ 0 := fun i h0 ↦ by
    have := hsign i; rw [h0, zero_div] at this; linarith
  by_cases h3 : 3 ≤ (Finset.univ.filter fun i : Fin 5 ↦ 0 < Δ i).card
  · exact impossible_planar_five_dziobek_signs_of_three_pos hq hδ hsign hsum hmom hD h3
  · refine impossible_planar_five_dziobek_signs_of_three_pos (δ := fun i ↦ -δ i)
      (Δ := fun i ↦ -Δ i) hq (fun i ↦ neg_ne_zero.mpr (hδ i))
      (fun i ↦ by simpa [neg_div_neg_eq] using hsign i)
      (by simp [Finset.sum_neg_distrib, hsum]) (by simp [neg_smul, Finset.sum_neg_distrib, hmom])
      (fun i j hij ↦ by simpa [neg_mul_neg] using hD i j hij) ?_
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin 5 ↦ 0 < Δ i)
        (Finset.univ.filter fun i : Fin 5 ↦ 0 < -Δ i) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; linarith
    have hunion : (Finset.univ.filter fun i : Fin 5 ↦ 0 < Δ i) ∪
        (Finset.univ.filter fun i : Fin 5 ↦ 0 < -Δ i) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_or_gt_of_ne (hΔ_ne i) with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl h
    have h5 : (Finset.univ.filter fun i : Fin 5 ↦ 0 < Δ i).card +
        (Finset.univ.filter fun i : Fin 5 ↦ 0 < -Δ i).card = 5 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega

end Dynamics

end Papers.«arxiv_2308_12901»
