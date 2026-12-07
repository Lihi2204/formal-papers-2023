module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pigar Biteng, Mathieu Caguiat, Dipok Deb,
   Mrinal Kanti Roychowdhury, Beatriz Vela Villanueva, "Constrained quantization for a uniform
   distribution", arXiv:2312.16615, https://arxiv.org/abs/2312.16615. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16615.Preliminaries

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Midpoint Quantization and Single-Side Grids on $S_1$ and $S_2$

This module formalizes under standard Lean axioms the exact one-dimensional midpoint quantization
theorem on $[0, d]$ and its lift to single-side uniform midpoint grids on sides $S_1$ and $S_2$ of
the equilateral triangle $\triangle OAB$ with respect to the uniform distribution on
$[0, 2] \times \{0\}$, supporting Section 3 of Biteng, Caguiat, Deb, Roychowdhury, and Villanueva,
*Constrained quantization for a uniform distribution* (`arXiv:2312.16615v2`).

## Main declarations

- `midpointGrid1D`, `midpointGrid1D_nonempty`, `card_midpointGrid1D`,
  `intervalIntegral_inf_sq_ge_and_eq_iff`: exact one-dimensional midpoint quantization lower bound
  and uniqueness on $[0, d]$ for any finite nonempty $A \subseteq \mathbb{R}$ with
  $\mathrm{card}(A) \le \ell$.
- `optStepS1On`, `gridS1Coord`, `gridS2Coord`, `gridS1Set`, `gridS2Set`,
  `image_reflectX1_gridS1Set`, `image_reflectX1_gridS2Set`: uniform midpoint grids on $S_1$ and
  $S_2$ and their horizontal reflection duality.
- `integral_gridS1Set_optStep`, `integral_gridS2Set_optStep`, `integral_sideS1_ge_and_eq_iff`,
  `integral_sideS2_ge_and_eq_iff`, `paperDistortion_sideS1_ge_and_eq_iff`,
  `paperDistortion_sideS2_ge_and_eq_iff`: exact single-side distortion integrals, lower bounds, and
  uniqueness on $[0, d]$, $[d, 2]$, and $[0, 2]$.

## Source correspondence

- Section 3 (`main.tex`, lines 295–450): single-side midpoint
  quantization on $S_1$ and $S_2$ underlying Propositions 3.1–3.3, Lemma 3.5 (`\label{lemmaD1}`),
  and Theorem 3.8 (`\label{theo1}`).

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2312_16615

/-! ### 1. Finset Infimum and Elementary Integral Helpers -/

/-- Continuity of the pointwise `Finset.inf'` of a finite nonempty family of continuous real-valued
functions on $\mathbb{R}$. -/
lemma continuous_finset_inf'_real {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t hat ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using hf a (Finset.mem_cons_self a ∅)
      · rw [show (fun x : ℝ ↦ (Finset.cons a t hat).inf' hs (fun i ↦ f i x)) =
            fun x : ℝ ↦ min (f a x) (t.inf' ht (fun i ↦ f i x)) from
          funext fun x ↦ Finset.inf'_cons ht (fun i ↦ f i x)]
        exact (hf a (Finset.mem_cons_self a t)).min
          (ih ht fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Continuity of $x \mapsto \mathrm{sqDistBase}\,x\,r$ for any fixed $r \in \mathrm{Plane}$. -/
lemma continuous_sqDistBase_left (r : Plane) : Continuous (fun x : ℝ ↦ sqDistBase x r) := by
  rw [show (fun x : ℝ ↦ sqDistBase x r) = fun x : ℝ ↦ (x - r 0) ^ 2 + r 1 ^ 2 from
    funext fun _ ↦ rfl]
  exact ((continuous_id.sub continuous_const).pow 2).add continuous_const

private lemma finset_inf'_const_add_mul {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (c r : ℝ) (hr : 0 ≤ r) (f : ι → ℝ) :
    s.inf' hs (fun i ↦ c + r * f i) = c + r * s.inf' hs f := by
  obtain ⟨i₀, hi₀, hmin⟩ := s.exists_min_image f hs
  rw [show s.inf' hs f = f i₀ from le_antisymm (Finset.inf'_le _ hi₀) (Finset.le_inf' hs _ hmin)]
  exact le_antisymm (Finset.inf'_le _ hi₀) (Finset.le_inf' hs _ fun i hi ↦ by
    linarith [mul_le_mul_of_nonneg_left (hmin i hi) hr])

/-- Pullback of `Finset.inf'` along `Finset.image`. -/
lemma finset_inf'_map_eq {α β : Type*} [DecidableEq β] {s : Finset α} (hs : s.Nonempty)
    (f : α → β) (g : β → ℝ) :
    (s.image f).inf' (hs.image f) g = s.inf' hs (fun a ↦ g (f a)) := by
  refine le_antisymm
    (Finset.le_inf' hs _ fun a ha ↦ Finset.inf'_le g (Finset.mem_image_of_mem f ha))
    (Finset.le_inf' (hs.image f) _ fun b hb ↦ ?_)
  rcases Finset.mem_image.1 hb with ⟨a, ha, rfl⟩; exact Finset.inf'_le (fun x ↦ g (f x)) ha

private lemma intervalIntegral_sub_sq (L R z : ℝ) :
    ∫ x in L..R, (x - z) ^ 2 = (R - L) ^ 3 / 12 + (R - L) * (z - (L + R) / 2) ^ 2 := by
  have hderiv : ∀ x ∈ Set.uIcc L R,
      HasDerivAt (fun t : ℝ ↦ (t - z) ^ 3 / 3) ((x - z) ^ 2) x := fun x _ ↦ by
    have h2 : (3 : ℝ) * (id x - z) ^ (3 - 1) * 1 / 3 = (x - z) ^ 2 := by dsimp; ring
    exact h2 ▸ (((hasDerivAt_id x).sub_const z).pow 3).div_const 3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_id.sub continuous_const).pow 2).intervalIntegrable L R)]; ring

private lemma intervalIntegral_const_mul_sq (c d : ℝ) :
    ∫ x in (0 : ℝ)..d, c * x ^ 2 = c * d ^ 3 / 3 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) d,
      HasDerivAt (fun t : ℝ ↦ c * t ^ 3 / 3) (c * x ^ 2) x := fun x _ ↦ by
    have h2 : c * (↑(3 : ℕ) * x ^ (3 - 1)) / 3 = c * x ^ 2 := by ring
    exact h2 ▸ (((hasDerivAt_pow 3 x).const_mul c).div_const 3)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 d)]; ring

/-! ### 2. One-Dimensional Midpoint Quantization on $[0, d]$ -/

/-- Uniform midpoint grid $z_k = \frac{(2k + 1) d}{2 \ell}$ ($0 \le k < \ell$) on $[0, d]$. -/
def midpointGrid1D (l : ℕ) (d : ℝ) : Finset ℝ :=
  Finset.univ.image (fun k : Fin l ↦ (2 * (k : ℝ) + 1) * d / (2 * (l : ℝ)))

lemma midpointGrid1D_def (l : ℕ) (d : ℝ) :
    midpointGrid1D l d =
      Finset.univ.image (fun k : Fin l ↦ (2 * (k : ℝ) + 1) * d / (2 * (l : ℝ))) := rfl

/-- `midpointGrid1D l d` is nonempty whenever $1 \le \ell$. -/
lemma midpointGrid1D_nonempty {l : ℕ} (hl : 1 ≤ l) (d : ℝ) : (midpointGrid1D l d).Nonempty :=
  (Finset.univ_nonempty_iff.2 ⟨⟨0, hl⟩⟩).image _

/-- `midpointGrid1D l d` has exact cardinality $\ell$ whenever $d \ne 0$. -/
lemma card_midpointGrid1D {l : ℕ} {d : ℝ} (hd : d ≠ 0) : (midpointGrid1D l d).card = l := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [midpointGrid1D]
  · have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
    rw [midpointGrid1D, Finset.card_image_of_injective, Finset.card_fin]
    intro i j hij
    have hmul := congrArg (fun t : ℝ ↦ t * (2 * (l : ℝ))) hij; dsimp at hmul
    rw [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)] at hmul
    have h2 : (2 : ℝ) * i + 1 = 2 * j + 1 := mul_right_cancel₀ hd hmul
    exact Fin.ext (Nat.cast_injective (show (i : ℝ) = (j : ℝ) by linarith))

private lemma intervalIntegral_midpointGrid1D {l : ℕ} (hl : 1 ≤ l) (d : ℝ) (hd : 0 ≤ d) :
    ∫ x in (0 : ℝ)..d, (midpointGrid1D l d).inf' (midpointGrid1D_nonempty hl d)
      (fun z ↦ (x - z) ^ 2) = d ^ 3 / (12 * (l : ℝ) ^ 2) := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  let g : Fin l → ℝ := fun k ↦ (2 * (k : ℝ) + 1) * d / (2 * (l : ℝ))
  let c : ℕ → ℝ := fun k ↦ (k : ℝ) * d / (l : ℝ)
  have hne := midpointGrid1D_nonempty hl d
  have hcont : Continuous (fun x : ℝ ↦ (midpointGrid1D l d).inf' hne (fun z ↦ (x - z) ^ 2)) :=
    continuous_finset_inf'_real hne fun _ _ ↦ (continuous_id.sub continuous_const).pow 2
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := c) (n := l) (f := fun x ↦ (midpointGrid1D l d).inf' hne (fun z ↦ (x - z) ^ 2))
    (fun k _ ↦ hcont.intervalIntegrable (c k) (c (k + 1)))
  rw [show c 0 = 0 by simp [c], show c l = d by dsimp [c]; field_simp [hl0.ne']] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  have hterm : ∀ k : Fin l,
      (∫ x in c k.1..c (k.1 + 1), (midpointGrid1D l d).inf' hne (fun z ↦ (x - z) ^ 2)) =
        d ^ 3 / (12 * (l : ℝ) ^ 3) := fun k ↦ by
    have hck_le : c k.1 ≤ c (k.1 + 1) :=
      div_le_div_of_nonneg_right (by push_cast; linarith) hl0.le
    have hcongr : Set.EqOn (fun x ↦ (midpointGrid1D l d).inf' hne (fun z ↦ (x - z) ^ 2))
        (fun x ↦ (x - g k) ^ 2) (Set.uIcc (c k.1) (c (k.1 + 1))) := fun x hx ↦ by
      rw [Set.uIcc_of_le hck_le] at hx
      refine le_antisymm
        (Finset.inf'_le (fun z ↦ (x - z) ^ 2) (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
        (Finset.le_inf' hne _ fun z hz ↦ ?_)
      rcases Finset.mem_image.1 hz with ⟨j, -, rfl⟩; change (x - g k) ^ 2 ≤ (x - g j) ^ 2
      rcases lt_trichotomy j.1 k.1 with hjk | hjk | hjk
      · have hj1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hjk
        have hmid : (g j + g k) / 2 ≤ x := by
          refine (?_ : (g j + g k) / 2 ≤ c k.1).trans hx.1; dsimp [g, c]
          rw [show ((2 * (j : ℝ) + 1) * d / (2 * (l : ℝ)) +
            (2 * (k : ℝ) + 1) * d / (2 * (l : ℝ))) / 2 =
            ((j : ℝ) + (k : ℝ) + 1) * d / (2 * (l : ℝ)) by ring,
            div_le_div_iff₀ (by positivity) hl0]
          nlinarith [mul_nonneg hd hl0.le]
        have hgj_le : g j ≤ g k := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        nlinarith [show (x - g k) ^ 2 - (x - g j) ^ 2 = (g k - g j) * (g j + g k - 2 * x) by ring]
      · rw [show j = k from Fin.ext hjk]
      · have hk1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjk
        have hmid : x ≤ (g k + g j) / 2 := by
          refine hx.2.trans ?_; dsimp [g, c]
          rw [show ((2 * (k : ℝ) + 1) * d / (2 * (l : ℝ)) +
            (2 * (j : ℝ) + 1) * d / (2 * (l : ℝ))) / 2 =
            ((k : ℝ) + (j : ℝ) + 1) * d / (2 * (l : ℝ)) by ring,
            div_le_div_iff₀ hl0 (by positivity)]
          push_cast; nlinarith [mul_nonneg hd hl0.le]
        have hgk_le : g k ≤ g j := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
        nlinarith [show (x - g k) ^ 2 - (x - g j) ^ 2 = (g j - g k) * (2 * x - (g k + g j)) by ring]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral_sub_sq,
      show c (k.1 + 1) - c k.1 = d / (l : ℝ) by dsimp [c]; push_cast; ring,
      show g k - (c k.1 + c (k.1 + 1)) / 2 = 0 by dsimp [g, c]; push_cast; ring]; ring
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hl0.ne']

/-- Exact one-dimensional midpoint quantization lower bound and uniqueness on $[0, d]$: for any
$d \ge 0$, $\ell \ge 1$, and nonempty $A \subseteq \mathbb{R}$ with $\mathrm{card}(A) \le \ell$,
the distortion integral is at least $d^3 / (12 \ell^2)$, with equality if and only if $d = 0$ or
$A$ is the $\ell$-point uniform midpoint grid on $[0, d]$. -/
theorem intervalIntegral_inf_sq_ge_and_eq_iff {l : ℕ} (hl : 1 ≤ l) {d : ℝ} (hd : 0 ≤ d)
    {A : Finset ℝ} (hA : A.Nonempty) (hcard : A.card ≤ l) :
    d ^ 3 / (12 * (l : ℝ) ^ 2) ≤ ∫ x in (0 : ℝ)..d, A.inf' hA (fun z ↦ (x - z) ^ 2) ∧
      (∫ x in (0 : ℝ)..d, A.inf' hA (fun z ↦ (x - z) ^ 2) = d ^ 3 / (12 * (l : ℝ) ^ 2) ↔
        d = 0 ∨ A = midpointGrid1D l d) := by
  let m : ℕ := A.card
  have hm1 : 1 ≤ m := Finset.card_pos.2 hA
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm1; have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  let z : Fin m ↪o ℝ := A.orderEmbOfFin rfl
  have hz_range : Set.range z = (A : Set ℝ) := Finset.range_orderEmbOfFin A rfl
  let c : ℕ → ℝ := fun k ↦
    if hk0 : k = 0 then 0
    else if hkm : k < m then min d (max 0 ((z ⟨k - 1, by omega⟩ + z ⟨k, hkm⟩) / 2)) else d
  have hc0 : c 0 = 0 := by simp [c]
  have hcm : c m = d := by
    have hm_ne : m ≠ 0 := by omega
    simp only [c, hm_ne, lt_irrefl m, ↓reduceDIte]
  have hc_mono : ∀ k < m, c k ≤ c (k + 1) := fun k hk ↦ by
    by_cases hk0 : k = 0
    · subst hk0; rw [hc0]; dsimp [c]
      split_ifs <;> first | exact le_min hd (le_max_left _ _) | exact hd
    · by_cases hk1 : k + 1 < m
      · have hL : c k = min d (max 0 ((z ⟨k - 1, by omega⟩ + z ⟨k, hk⟩) / 2)) := by
          simp only [c, hk0, hk, ↓reduceDIte]
        have hR : c (k + 1) = min d (max 0 ((z ⟨k, hk⟩ + z ⟨k + 1, hk1⟩) / 2)) := by
          have heq_idx : (⟨k + 1 - 1, by omega⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext (by simp)
          simp only [c, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hk1, heq_idx]
        rw [hL, hR]; refine min_le_min_left d (max_le_max_left 0 ?_)
        linarith [z.strictMono (show (⟨k - 1, by omega⟩ : Fin m) < ⟨k, hk⟩ by simp; omega),
          z.strictMono (show (⟨k, hk⟩ : Fin m) < ⟨k + 1, hk1⟩ by simp)]
      · have hL : c k = min d (max 0 ((z ⟨k - 1, by omega⟩ + z ⟨k, hk⟩) / 2)) := by
          simp only [c, hk0, hk, ↓reduceDIte]
        have hR : c (k + 1) = d := by
          simp only [c, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hk1]
        rw [hL, hR]; exact min_le_left _ _
  have hcont : Continuous (fun x : ℝ ↦ A.inf' hA (fun w ↦ (x - w) ^ 2)) :=
    continuous_finset_inf'_real hA fun _ _ ↦ (continuous_id.sub continuous_const).pow 2
  have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := c) (n := m) (f := fun x ↦ A.inf' hA (fun w ↦ (x - w) ^ 2))
    (fun k _ ↦ hcont.intervalIntegrable (c k) (c (k + 1)))
  rw [hc0, hcm] at hsum_adj
  let δ : Fin m → ℝ := fun k ↦ c (k.1 + 1) - c k.1
  have hδ_nonneg : ∀ k : Fin m, 0 ≤ δ k := fun k ↦ sub_nonneg.2 (hc_mono k.1 k.2)
  have hδ_sum : ∑ k : Fin m, δ k = d := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ c (k + 1) - c k) m, Finset.sum_range_sub, hcm, hc0,
      sub_zero]
  have hpiece : ∀ k : Fin m,
      (∫ x in c k.1..c (k.1 + 1), A.inf' hA (fun w ↦ (x - w) ^ 2)) =
        (δ k) ^ 3 / 12 + δ k * (z k - (c k.1 + c (k.1 + 1)) / 2) ^ 2 := by
    intro k
    rcases (hc_mono k.1 k.2).eq_or_lt with heq | hlt
    · rw [← heq, intervalIntegral.integral_same, show δ k = 0 by dsimp [δ]; linarith]; ring
    · have hcongr : Set.EqOn (fun x ↦ A.inf' hA (fun w ↦ (x - w) ^ 2))
          (fun x ↦ (x - z k) ^ 2) (Set.uIcc (c k.1) (c (k.1 + 1))) := by
        intro x hx
        rw [Set.uIcc_of_le hlt.le] at hx
        have hzk_mem : z k ∈ A := by rw [← Finset.mem_coe, ← hz_range]; exact ⟨k, rfl⟩
        refine le_antisymm (Finset.inf'_le (fun w ↦ (x - w) ^ 2) hzk_mem)
          (Finset.le_inf' hA _ fun w hw ↦ ?_)
        rcases (hz_range ▸ Finset.mem_coe.2 hw : w ∈ Set.range z) with ⟨j, rfl⟩
        rcases lt_trichotomy j.1 k.1 with hjk | hjk | hjk
        · have hk_ne : k.1 ≠ 0 := by omega
          have hck1_le_d : c (k.1 + 1) ≤ d := by
            by_cases hlt1 : k.1 + 1 < m
            · simp only [c, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hlt1]
              exact min_le_left _ _
            · simp only [c, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hlt1]
              exact le_rfl
          have hck_lt_d : c k.1 < d := hlt.trans_le hck1_le_d
          have hck_def : c k.1 = min d (max 0 ((z ⟨k.1 - 1, by omega⟩ + z k) / 2)) := by
            simp only [c, hk_ne, k.2, ↓reduceDIte]
          rw [hck_def] at hck_lt_d
          have hmax_lt_d : max 0 ((z ⟨k.1 - 1, by omega⟩ + z k) / 2) < d := by
            by_contra hge; push Not at hge; rw [min_eq_left hge] at hck_lt_d
            exact lt_irrefl _ hck_lt_d
          have hmid_le_ck : (z ⟨k.1 - 1, by omega⟩ + z k) / 2 ≤ c k.1 := by
            rw [hck_def, min_eq_right hmax_lt_d.le]; exact le_max_right _ _
          have hj_le : z j ≤ z ⟨k.1 - 1, by omega⟩ :=
            z.monotone (by simp [Fin.le_iff_val_le_val]; omega)
          have hjk_val : z j < z k := z.strictMono hjk
          nlinarith [hx.1, show (x - z k) ^ 2 - (x - z j) ^ 2 =
            (z k - z j) * (z j + z k - 2 * x) by ring]
        · rw [show j = k from Fin.ext hjk]
        · have hk1_lt_m : k.1 + 1 < m := by omega
          have h0_le_ck : 0 ≤ c k.1 := by
            dsimp [c]
            split_ifs <;> first | exact le_rfl | exact le_min hd (le_max_left _ _) | exact hd
          have h0_lt_ck1 : 0 < c (k.1 + 1) := h0_le_ck.trans_lt hlt
          have hck1_def : c (k.1 + 1) = min d (max 0 ((z k + z ⟨k.1 + 1, hk1_lt_m⟩) / 2)) := by
            have heq_idx : (⟨k.1 + 1 - 1, by omega⟩ : Fin m) = k := Fin.ext (by simp)
            simp only [c, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hk1_lt_m,
              heq_idx]
          rw [hck1_def] at h0_lt_ck1
          have hmid_pos : 0 < (z k + z ⟨k.1 + 1, hk1_lt_m⟩) / 2 := by
            by_contra hle; push Not at hle; rw [max_eq_left hle, min_eq_right hd] at h0_lt_ck1
            exact lt_irrefl _ h0_lt_ck1
          have hck1_le_mid : c (k.1 + 1) ≤ (z k + z ⟨k.1 + 1, hk1_lt_m⟩) / 2 := by
            rw [hck1_def, max_eq_right hmid_pos.le]; exact min_le_right _ _
          have hj_ge : z ⟨k.1 + 1, hk1_lt_m⟩ ≤ z j :=
            z.monotone (by simp [Fin.le_iff_val_le_val]; omega)
          have hkj_val : z k < z j := z.strictMono hjk
          nlinarith [hx.2, show (x - z k) ^ 2 - (x - z j) ^ 2 =
            (z j - z k) * (2 * x - (z k + z j)) by ring]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral_sub_sq]
  have hint_eq : ∫ x in (0 : ℝ)..d, A.inf' hA (fun w ↦ (x - w) ^ 2) =
      (∑ k : Fin m, (δ k) ^ 3 / 12) +
        ∑ k : Fin m, δ k * (z k - (c k.1 + c (k.1 + 1)) / 2) ^ 2 := by
    rw [← hsum_adj, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hpiece k
  let μ : ℝ := d / (m : ℝ)
  have hμ_nonneg : 0 ≤ μ := div_nonneg hd hm0.le
  have hcube_id : (∑ k : Fin m, (δ k) ^ 3) - d ^ 3 / (m : ℝ) ^ 2 =
      ∑ k : Fin m, (δ k - μ) ^ 2 * (δ k + 2 * μ) := by
    have h1 : ∀ k : Fin m, (δ k - μ) ^ 2 * (δ k + 2 * μ) =
        (δ k) ^ 3 - μ ^ 3 - 3 * μ ^ 2 * (δ k - μ) := fun _ ↦ by ring
    simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, hδ_sum]
    dsimp [μ]; field_simp [hm0.ne']; ring
  have hcube_nonneg : 0 ≤ ∑ k : Fin m, (δ k - μ) ^ 2 * (δ k + 2 * μ) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (by linarith [hδ_nonneg k])
  have hsecond_nonneg : 0 ≤ ∑ k : Fin m, δ k * (z k - (c k.1 + c (k.1 + 1)) / 2) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hδ_nonneg k) (sq_nonneg _)
  have hml_cast : (m : ℝ) ^ 2 ≤ (l : ℝ) ^ 2 := by
    have : (m : ℝ) ≤ (l : ℝ) := Nat.cast_le.2 hcard; nlinarith
  have h_l_le_m : d ^ 3 / (12 * (l : ℝ) ^ 2) ≤ d ^ 3 / (12 * (m : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left (pow_nonneg hd 3) (by positivity) (by linarith)
  have hdiv12 : d ^ 3 / (12 * (m : ℝ) ^ 2) = (d ^ 3 / (m : ℝ) ^ 2) / 12 := by ring
  have hsum_div12 : (∑ k : Fin m, (δ k) ^ 3 / 12) = (∑ k : Fin m, (δ k) ^ 3) / 12 :=
    (Finset.sum_div _ _ 12).symm
  have h_m_le_sum : d ^ 3 / (12 * (m : ℝ) ^ 2) ≤ ∑ k : Fin m, (δ k) ^ 3 / 12 := by
    rw [hdiv12, hsum_div12]; linarith [hcube_id, hcube_nonneg]
  refine ⟨by rw [hint_eq]; linarith, ⟨fun heq ↦ ?_, fun hcases ↦ ?_⟩⟩
  · rcases hd.eq_or_lt with rfl | hd_pos
    · exact Or.inl rfl
    · right
      rw [hint_eq] at heq
      have heq_ml : d ^ 3 / (12 * (l : ℝ) ^ 2) = d ^ 3 / (12 * (m : ℝ) ^ 2) := by linarith
      have heq_cube : ∑ k : Fin m, (δ k - μ) ^ 2 * (δ k + 2 * μ) = 0 := by
        have hsum12 : ∑ k : Fin m, (δ k) ^ 3 / 12 = d ^ 3 / (12 * (m : ℝ) ^ 2) := by linarith
        rw [hsum_div12, hdiv12] at hsum12; linarith [hcube_id]
      have heq_second : ∑ k : Fin m, δ k * (z k - (c k.1 + c (k.1 + 1)) / 2) ^ 2 = 0 := by linarith
      have hd3_pos : 0 < d ^ 3 := pow_pos hd_pos 3
      have hml_eq_sq : (12 : ℝ) * (l : ℝ) ^ 2 = 12 * (m : ℝ) ^ 2 := by
        have hdiv := (div_eq_div_iff (by positivity) (by positivity)).1 heq_ml; nlinarith
      have hm_eq_l_real : (m : ℝ) = (l : ℝ) := by nlinarith
      have hm_eq_l : m = l := Nat.cast_injective hm_eq_l_real
      have hμ_pos : 0 < μ := div_pos hd_pos hm0
      have hδ_eq_μ : ∀ k : Fin m, δ k = μ := by
        intro k
        have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          mul_nonneg (sq_nonneg (δ i - μ)) (by linarith [hδ_nonneg i])).1 heq_cube k
          (Finset.mem_univ k)
        have hpos_f : δ k + 2 * μ ≠ 0 := by linarith [hδ_nonneg k]
        exact sub_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 hk0).resolve_right hpos_f))
      have hc_val : ∀ j ≤ m, c j = (j : ℝ) * μ := by
        intro j; induction j with
        | zero => intro _; simp [hc0]
        | succ j ih =>
            intro hj; have hδj := hδ_eq_μ ⟨j, by omega⟩
            dsimp [δ] at hδj; push_cast; linarith [ih (by omega)]
      have hz_val : ∀ k : Fin m, z k = (2 * (k : ℝ) + 1) * d / (2 * (l : ℝ)) := by
        intro k
        have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          mul_nonneg (hδ_nonneg i) (sq_nonneg _)).1 heq_second k (Finset.mem_univ k)
        rw [hδ_eq_μ k] at hk0
        have hzk : z k = (c k.1 + c (k.1 + 1)) / 2 :=
          sub_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 hk0).resolve_left hμ_pos.ne'))
        rw [hzk, hc_val k.1 k.2.le, hc_val (k.1 + 1) k.2]
        dsimp [μ]; rw [hm_eq_l_real]; push_cast; ring
      ext w
      rw [← Finset.mem_coe, ← hz_range, midpointGrid1D]
      simp only [Set.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨⟨k.1, hm_eq_l ▸ k.2⟩, hk ▸ by simpa using (hz_val k).symm⟩,
        fun ⟨k, hk⟩ ↦ ⟨⟨k.1, hm_eq_l.symm ▸ k.2⟩,
          hk ▸ by simpa using hz_val ⟨k.1, hm_eq_l.symm ▸ k.2⟩⟩⟩
  · rcases hcases with rfl | rfl
    · simp
    · exact intervalIntegral_midpointGrid1D hl d hd

/-! ### 3. Single-Side Optimal Quantization on $S_1$ and $S_2$ -/

/-- Optimal step size $u = d / (4 \ell)$ on $S_1$ when quantizing $[0, d]$ with $\ell$ points. -/
def optStepS1On (l : ℕ) (d : ℝ) : ℝ := d / (4 * (l : ℝ))

lemma optStepS1On_def (l : ℕ) (d : ℝ) : optStepS1On l d = d / (4 * (l : ℝ)) := rfl

/-- Coordinate $(2 k + 1) u / 2$ of the $k$-th grid point (`k : Fin l`) on $S_1$. -/
def gridS1Coord (l : ℕ) (u : ℝ) (k : Fin l) : ℝ := (2 * (k : ℝ) + 1) * u / 2

/-- Coordinate $2 - (2 k + 1) v / 2$ of the $k$-th grid point (`k : Fin m`) on $S_2$. -/
def gridS2Coord (m : ℕ) (v : ℝ) (k : Fin m) : ℝ := 2 - (2 * (k : ℝ) + 1) * v / 2

@[simp, grind =]
lemma gridS1Coord_apply (l : ℕ) (u : ℝ) (k : Fin l) :
    gridS1Coord l u k = (2 * (k : ℝ) + 1) * u / 2 := rfl

@[simp, grind =]
lemma gridS2Coord_apply (m : ℕ) (v : ℝ) (k : Fin m) :
    gridS2Coord m v k = 2 - (2 * (k : ℝ) + 1) * v / 2 := rfl

/-- Uniform $\ell$-point grid $\{(a_i, a_i \sqrt{3}) : 1 \le i \le \ell\}$ on $S_1$ with
$a_i = \frac{(2i - 1) u}{2}$. -/
def gridS1Set (l : ℕ) (u : ℝ) : Finset Plane :=
  (Finset.Icc 1 l).image (fun i : ℕ ↦ sideS1Pt ((2 * (i : ℝ) - 1) * u / 2))

/-- Uniform $m$-point grid $\{(b_j, -(b_j - 2)\sqrt{3}) : 1 \le j \le m\}$ on $S_2$ with
$b_j = 2 - \frac{(2j - 1) v}{2}$. -/
def gridS2Set (m : ℕ) (v : ℝ) : Finset Plane :=
  (Finset.Icc 1 m).image (fun j : ℕ ↦ sideS2Pt (2 - (2 * (j : ℝ) - 1) * v / 2))

lemma gridS1Set_def (l : ℕ) (u : ℝ) :
    gridS1Set l u =
      (Finset.Icc 1 l).image (fun i : ℕ ↦ sideS1Pt ((2 * (i : ℝ) - 1) * u / 2)) := rfl

lemma gridS2Set_def (m : ℕ) (v : ℝ) :
    gridS2Set m v =
      (Finset.Icc 1 m).image (fun j : ℕ ↦ sideS2Pt (2 - (2 * (j : ℝ) - 1) * v / 2)) := rfl

/-- Horizontal reflection `reflectX1` maps `gridS1Set l u` onto `gridS2Set l u`. -/
@[simp]
theorem image_reflectX1_gridS1Set (l : ℕ) (u : ℝ) :
    (gridS1Set l u).image reflectX1 = gridS2Set l u := by
  rw [gridS1Set, gridS2Set, Finset.image_image]
  exact Finset.image_congr fun _ _ ↦ by simp [Function.comp_apply]

/-- Horizontal reflection `reflectX1` maps `gridS2Set m v` onto `gridS1Set m v`. -/
@[simp]
theorem image_reflectX1_gridS2Set (m : ℕ) (v : ℝ) :
    (gridS2Set m v).image reflectX1 = gridS1Set m v := by
  rw [gridS2Set, gridS1Set, Finset.image_image]
  refine Finset.image_congr fun j _ ↦ ?_
  simp only [Function.comp_apply, reflectX1_sideS2Pt]; congr 1; ring

/-- Re-indexing of `gridS1Set l u` over `Fin l`. -/
theorem gridS1Set_eq_univ_image (l : ℕ) (u : ℝ) :
    gridS1Set l u = Finset.univ.image (fun k : Fin l ↦ sideS1Pt (gridS1Coord l u k)) := by
  ext p; simp only [gridS1Set, Finset.mem_image, Finset.mem_Icc, Finset.mem_univ, true_and,
    gridS1Coord_apply]
  constructor
  · rintro ⟨i, ⟨hi1, hil⟩, rfl⟩
    exact ⟨⟨i - 1, by omega⟩, by congr 1; simp only [Nat.cast_sub hi1, Nat.cast_one]; ring⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k.1 + 1, ⟨by omega, by omega⟩, by congr 1; push_cast; ring⟩

/-- Re-indexing of `gridS2Set m v` over `Fin m`. -/
theorem gridS2Set_eq_univ_image (m : ℕ) (v : ℝ) :
    gridS2Set m v = Finset.univ.image (fun k : Fin m ↦ sideS2Pt (gridS2Coord m v k)) := by
  rw [← image_reflectX1_gridS1Set, gridS1Set_eq_univ_image, Finset.image_image]
  exact Finset.image_congr fun _ _ ↦ by simp [Function.comp_apply]

/-- `gridS1Set l u` is nonempty whenever $1 \le \ell$. -/
lemma gridS1Set_nonempty {l : ℕ} (hl : 1 ≤ l) (u : ℝ) : (gridS1Set l u).Nonempty :=
  (Finset.nonempty_Icc.2 hl).image _

/-- `gridS2Set m v` is nonempty whenever $1 \le m$. -/
lemma gridS2Set_nonempty {m : ℕ} (hm : 1 ≤ m) (v : ℝ) : (gridS2Set m v).Nonempty :=
  (Finset.nonempty_Icc.2 hm).image _

/-- `gridS1Set l u` has exact cardinality $\ell$ whenever $u \ne 0$. -/
lemma card_gridS1Set {l : ℕ} {u : ℝ} (hu : u ≠ 0) : (gridS1Set l u).card = l := by
  rw [gridS1Set_eq_univ_image, Finset.card_image_of_injective, Finset.card_fin]
  intro i j hij
  have h0 := congrArg (fun p : Plane ↦ p 0) hij; simp only [sideS1Pt_zero, gridS1Coord_apply] at h0
  have h2 : 2 * (i : ℝ) + 1 = 2 * (j : ℝ) + 1 := mul_right_cancel₀ hu (by linarith)
  exact Fin.ext (Nat.cast_injective (show (i : ℝ) = (j : ℝ) by linarith))

/-- `gridS2Set m v` has exact cardinality $m$ whenever $v \ne 0$. -/
lemma card_gridS2Set {m : ℕ} {v : ℝ} (hv : v ≠ 0) : (gridS2Set m v).card = m := by
  have himg : (gridS1Set m v).image reflectX1 = gridS2Set m v := image_reflectX1_gridS1Set m v
  rw [← himg, Finset.card_image_of_injective _ (Function.Involutive.injective reflectX1_involutive)]
  exact card_gridS1Set hv

/-- `gridS1Set l u` lies in `sideS1` whenever $0 \le u$ and $(2\ell - 1)u / 2 \le 1$. -/
lemma gridS1Set_subset_sideS1 {l : ℕ} {u : ℝ} (hu0 : 0 ≤ u)
    (hul : (2 * (l : ℝ) - 1) * u / 2 ≤ 1) : (gridS1Set l u : Set Plane) ⊆ sideS1 := fun _ hp ↦ by
  rw [Finset.mem_coe, gridS1Set, Finset.mem_image] at hp; rcases hp with ⟨i, hi, rfl⟩
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hi).1
  have hil : (i : ℝ) ≤ (l : ℝ) := Nat.cast_le.2 (Finset.mem_Icc.1 hi).2
  rw [mem_sideS1_iff, sideS1Pt_zero, sideS1Pt_one]
  exact ⟨by nlinarith,
    (show (2 * (i : ℝ) - 1) * u / 2 ≤ (2 * (l : ℝ) - 1) * u / 2 by nlinarith).trans hul, rfl⟩

/-- `gridS2Set m v` lies in `sideS2` whenever $0 \le v$ and $(2m - 1)v / 2 \le 1$. -/
lemma gridS2Set_subset_sideS2 {m : ℕ} {v : ℝ} (hv0 : 0 ≤ v)
    (hvm : (2 * (m : ℝ) - 1) * v / 2 ≤ 1) : (gridS2Set m v : Set Plane) ⊆ sideS2 := by
  rw [← image_reflectX1_gridS1Set, Finset.coe_image, ← image_reflectX1_sideS1]
  exact Set.image_mono (gridS1Set_subset_sideS1 hv0 hvm)

/-- The optimal single-side $S_1$ grid for $d \in [0, 2]$ lies in `sideS1`. -/
lemma gridS1Set_optStep_subset_sideS1 {l : ℕ} (hl : 1 ≤ l) {d : ℝ} (hd0 : 0 ≤ d) (hd2 : d ≤ 2) :
    (gridS1Set l (d / (4 * (l : ℝ))) : Set Plane) ⊆ sideS1 := by
  have hl0 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  refine gridS1Set_subset_sideS1 (div_nonneg hd0 (by positivity)) ?_
  rw [show (2 * (l : ℝ) - 1) * (d / (4 * (l : ℝ))) / 2 =
    (2 * (l : ℝ) - 1) * d / (8 * (l : ℝ)) by ring, div_le_one (by positivity)]; nlinarith

/-- The optimal single-side $S_2$ grid for $d \in [0, 2]$ lies in `sideS2`. -/
lemma gridS2Set_optStep_subset_sideS2 {m : ℕ} (hm : 1 ≤ m) {d : ℝ} (hd0 : 0 ≤ d) (hd2 : d ≤ 2) :
    (gridS2Set m ((2 - d) / (4 * (m : ℝ))) : Set Plane) ⊆ sideS2 := by
  have hm0 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine gridS2Set_subset_sideS2 (div_nonneg (by linarith) (by positivity)) ?_
  rw [show (2 * (m : ℝ) - 1) * ((2 - d) / (4 * (m : ℝ))) / 2 =
    (2 * (m : ℝ) - 1) * (2 - d) / (8 * (m : ℝ)) by ring, div_le_one (by positivity)]; nlinarith

/-- Single-side distortion integral of the optimal $\ell$-point grid on $S_1$ over $[0, d]$. -/
theorem integral_gridS1Set_optStep {l : ℕ} (hl : 1 ≤ l) {d : ℝ} (hd : 0 ≤ d) :
    (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..d,
      (gridS1Set l (d / (4 * (l : ℝ)))).inf' (gridS1Set_nonempty hl _)
        (fun p ↦ sqDistBase x p) =
      d ^ 3 * (12 * (l : ℝ) ^ 2 + 1) / (96 * (l : ℝ) ^ 2) := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  let A := gridS1Set l (d / (4 * (l : ℝ)))
  have hA := gridS1Set_nonempty hl (d / (4 * (l : ℝ)))
  have himg : A.image (fun p : Plane ↦ 4 * p 0) = midpointGrid1D l d := by
    rw [show A = Finset.univ.image (fun k : Fin l ↦
      sideS1Pt (gridS1Coord l (d / (4 * (l : ℝ))) k)) from gridS1Set_eq_univ_image _ _,
      Finset.image_image, midpointGrid1D]
    refine Finset.image_congr fun k _ ↦ ?_
    simp only [Function.comp_apply, sideS1Pt_zero, gridS1Coord_apply]; ring
  have hpoint : ∀ x : ℝ, A.inf' hA (fun p ↦ sqDistBase x p) =
      3 / 4 * x ^ 2 + 1 / 4 * (midpointGrid1D l d).inf' (midpointGrid1D_nonempty hl d)
        (fun z ↦ (x - z) ^ 2) := by
    intro x
    have h1 : A.inf' hA (fun p ↦ sqDistBase x p) =
        A.inf' hA (fun p ↦ 3 / 4 * x ^ 2 + 1 / 4 * (x - 4 * p 0) ^ 2) := by
      refine Finset.inf'_congr hA rfl fun p hp ↦ ?_
      rcases Finset.mem_image.1 hp with ⟨i, _, rfl⟩
      exact sqDistBase_sideS1Pt_decomp x _
    rw [h1, finset_inf'_const_add_mul hA _ _ (by norm_num)]
    congr 2
    rw [← finset_inf'_map_eq hA (fun p : Plane ↦ 4 * p 0) (fun z : ℝ ↦ (x - z) ^ 2)]
    exact Finset.inf'_congr _ himg fun _ _ ↦ rfl
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ (3 / 4 : ℝ) * x ^ 2) volume 0 d :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 d
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ (1 / 4 : ℝ) *
      (midpointGrid1D l d).inf' (midpointGrid1D_nonempty hl d) (fun z ↦ (x - z) ^ 2))
      volume 0 d :=
    (continuous_const.mul (continuous_finset_inf'_real _ fun _ _ ↦
      (continuous_id.sub continuous_const).pow 2)).intervalIntegrable 0 d
  have hsplit : (∫ x in (0 : ℝ)..d, A.inf' hA (fun p ↦ sqDistBase x p)) =
      (∫ x in (0 : ℝ)..d, (3 / 4 : ℝ) * x ^ 2) +
        (1 / 4 : ℝ) * ∫ x in (0 : ℝ)..d,
          (midpointGrid1D l d).inf' (midpointGrid1D_nonempty hl d) (fun z ↦ (x - z) ^ 2) := by
    rw [intervalIntegral.integral_congr (fun x _ ↦ hpoint x),
      intervalIntegral.integral_add hint1 hint2]
    congr 1
    exact intervalIntegral.integral_const_mul (1 / 4 : ℝ) _
  rw [hsplit, intervalIntegral_const_mul_sq, intervalIntegral_midpointGrid1D hl d hd]
  field_simp [hl0.ne']; ring

/-- Single-side $S_1$ lower bound and uniqueness on $[0, d]$ ($d \ge 0$, $\ell \ge 1$): for any
nonempty $A \subseteq S_1$ with $\mathrm{card}(A) \le \ell$, the half-integral over $[0, d]$ is at
least $d^3 (12 \ell^2 + 1) / (96 \ell^2)$, with equality (when $d > 0$) if and only if
$A = \mathrm{gridS1Set}\,\ell\,(d / (4 \ell))$. -/
theorem integral_sideS1_ge_and_eq_iff {l : ℕ} (hl : 1 ≤ l) {d : ℝ} (hd : 0 ≤ d)
    {A : Finset Plane} (hA : A.Nonempty) (hAS1 : (A : Set Plane) ⊆ sideS1) (hcard : A.card ≤ l) :
    d ^ 3 * (12 * (l : ℝ) ^ 2 + 1) / (96 * (l : ℝ) ^ 2) ≤
        (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..d, A.inf' hA (fun p ↦ sqDistBase x p) ∧
      (0 < d →
        ((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..d, A.inf' hA (fun p ↦ sqDistBase x p) =
            d ^ 3 * (12 * (l : ℝ) ^ 2 + 1) / (96 * (l : ℝ) ^ 2) ↔
          A = gridS1Set l (d / (4 * (l : ℝ))))) := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 hl
  let Z : Finset ℝ := A.image (fun p : Plane ↦ 4 * p 0)
  have hZ : Z.Nonempty := hA.image _
  have hZcard : Z.card ≤ l := Finset.card_image_le.trans hcard
  have hp_eta : ∀ p ∈ A, p = sideS1Pt (p 0) := fun p hp ↦ by
    rw [← pt_eta p, (mem_sideS1_iff.1 (hAS1 hp)).2.2]; rfl
  have hpoint : ∀ x : ℝ, A.inf' hA (fun p ↦ sqDistBase x p) =
      3 / 4 * x ^ 2 + 1 / 4 * Z.inf' hZ (fun z ↦ (x - z) ^ 2) := fun x ↦ by
    have h1 : A.inf' hA (fun p ↦ sqDistBase x p) =
        A.inf' hA (fun p ↦ 3 / 4 * x ^ 2 + 1 / 4 * (x - 4 * p 0) ^ 2) :=
      Finset.inf'_congr hA rfl fun p hp ↦ by
        rw [← sqDistBase_sideS1Pt_decomp x (p 0), ← hp_eta p hp]
    rw [h1, finset_inf'_const_add_mul hA _ _ (by norm_num)]
    congr 2
    exact (finset_inf'_map_eq hA (fun p : Plane ↦ 4 * p 0) (fun z : ℝ ↦ (x - z) ^ 2)).symm
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ (3 / 4 : ℝ) * x ^ 2) volume 0 d :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 d
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ (1 / 4 : ℝ) * Z.inf' hZ (fun z ↦ (x - z) ^ 2))
      volume 0 d :=
    (continuous_const.mul (continuous_finset_inf'_real hZ fun _ _ ↦
      (continuous_id.sub continuous_const).pow 2)).intervalIntegrable 0 d
  have hsplit : (∫ x in (0 : ℝ)..d, A.inf' hA (fun p ↦ sqDistBase x p)) =
      (∫ x in (0 : ℝ)..d, (3 / 4 : ℝ) * x ^ 2) +
        (1 / 4 : ℝ) * ∫ x in (0 : ℝ)..d, Z.inf' hZ (fun z ↦ (x - z) ^ 2) := by
    rw [intervalIntegral.integral_congr (fun x _ ↦ hpoint x),
      intervalIntegral.integral_add hint1 hint2]
    congr 1
    exact intervalIntegral.integral_const_mul (1 / 4 : ℝ) _
  have hint_decomp : (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..d, A.inf' hA (fun p ↦ sqDistBase x p) =
      d ^ 3 / 8 + (1 / 8 : ℝ) * ∫ x in (0 : ℝ)..d, Z.inf' hZ (fun z ↦ (x - z) ^ 2) := by
    rw [hsplit, intervalIntegral_const_mul_sq]; ring
  have htarget_decomp : d ^ 3 * (12 * (l : ℝ) ^ 2 + 1) / (96 * (l : ℝ) ^ 2) =
      d ^ 3 / 8 + (1 / 8 : ℝ) * (d ^ 3 / (12 * (l : ℝ) ^ 2)) := by field_simp [hl0.ne']; ring
  obtain ⟨hZ_ge, hZ_eq_iff⟩ := intervalIntegral_inf_sq_ge_and_eq_iff hl hd hZ hZcard
  refine ⟨by linarith [hint_decomp, htarget_decomp], fun hd_pos ↦ ?_⟩
  constructor
  · intro heq
    rw [hint_decomp, htarget_decomp] at heq
    have hZ_grid : Z = midpointGrid1D l d := (hZ_eq_iff.1 (by linarith)).resolve_left hd_pos.ne'
    have hA_from_Z : A = Z.image (fun z : ℝ ↦ sideS1Pt (z / 4)) := by
      ext p; simp only [Z, Finset.mem_image]
      exact ⟨fun hp ↦ ⟨4 * p 0, ⟨p, hp, rfl⟩,
        by rw [mul_div_cancel_left₀ _ (by norm_num), ← hp_eta p hp]⟩,
        fun ⟨_, ⟨q, hq, rfl⟩, hpq⟩ ↦ by
          rwa [← hpq, mul_div_cancel_left₀ _ (by norm_num), ← hp_eta q hq]⟩
    rw [hA_from_Z, hZ_grid, midpointGrid1D, Finset.image_image, gridS1Set_eq_univ_image]
    refine Finset.image_congr fun k _ ↦ ?_
    simp only [Function.comp_apply, gridS1Coord_apply]; congr 1; ring
  · rintro rfl; exact integral_gridS1Set_optStep hl hd

private lemma sqDistBase_reflectX1 (x : ℝ) (q : Plane) :
    sqDistBase x q = sqDistBase (2 - x) (reflectX1 q) := by
  rw [sqDistBase_eq_dist_sq, sqDistBase_eq_dist_sq]
  have hemb : embedBase (2 - x) = reflectX1 (embedBase x) := by
    ext i; rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> simp
  rw [hemb, isometry_reflectX1.dist_eq]

/-- Single-side distortion integral of the optimal $m$-point grid on $S_2$ over $[d, 2]$. -/
theorem integral_gridS2Set_optStep {m : ℕ} (hm : 1 ≤ m) {d : ℝ} (hd : d ≤ 2) :
    (1 / 2 : ℝ) * ∫ x in d..2,
      (gridS2Set m ((2 - d) / (4 * (m : ℝ)))).inf' (gridS2Set_nonempty hm _)
        (fun q ↦ sqDistBase x q) =
      (2 - d) ^ 3 * (12 * (m : ℝ) ^ 2 + 1) / (96 * (m : ℝ) ^ 2) := by
  let u := (2 - d) / (4 * (m : ℝ))
  have hpoint : ∀ x : ℝ,
      (gridS2Set m u).inf' (gridS2Set_nonempty hm u) (fun q ↦ sqDistBase x q) =
        (gridS1Set m u).inf' (gridS1Set_nonempty hm u) (fun p ↦ sqDistBase (2 - x) p) := fun x ↦ by
    rw [Finset.inf'_congr (gridS2Set_nonempty hm u) rfl fun q _ ↦ sqDistBase_reflectX1 x q,
      ← finset_inf'_map_eq (gridS2Set_nonempty hm u) reflectX1 (fun p ↦ sqDistBase (2 - x) p)]
    exact Finset.inf'_congr _ (image_reflectX1_gridS2Set m u) fun _ _ ↦ rfl
  rw [intervalIntegral.integral_congr (fun x _ ↦ hpoint x),
    intervalIntegral.integral_comp_sub_left
      (fun y ↦ (gridS1Set m u).inf' (gridS1Set_nonempty hm u) (fun p ↦ sqDistBase y p)) 2,
    sub_self]
  exact integral_gridS1Set_optStep hm (by linarith)

/-- Single-side $S_2$ lower bound and uniqueness on $[d, 2]$ ($d \le 2$, $m \ge 1$): for any
nonempty $B \subseteq S_2$ with $\mathrm{card}(B) \le m$, the half-integral over $[d, 2]$ is at
least $(2 - d)^3 (12 m^2 + 1) / (96 m^2)$, with equality (when $d < 2$) if and only if
$B = \mathrm{gridS2Set}\,m\,((2 - d) / (4 m))$. -/
theorem integral_sideS2_ge_and_eq_iff {m : ℕ} (hm : 1 ≤ m) {d : ℝ} (hd : d ≤ 2)
    {B : Finset Plane} (hB : B.Nonempty) (hBS2 : (B : Set Plane) ⊆ sideS2) (hcard : B.card ≤ m) :
    (2 - d) ^ 3 * (12 * (m : ℝ) ^ 2 + 1) / (96 * (m : ℝ) ^ 2) ≤
        (1 / 2 : ℝ) * ∫ x in d..2, B.inf' hB (fun q ↦ sqDistBase x q) ∧
      (d < 2 →
        ((1 / 2 : ℝ) * ∫ x in d..2, B.inf' hB (fun q ↦ sqDistBase x q) =
            (2 - d) ^ 3 * (12 * (m : ℝ) ^ 2 + 1) / (96 * (m : ℝ) ^ 2) ↔
          B = gridS2Set m ((2 - d) / (4 * (m : ℝ))))) := by
  let A : Finset Plane := B.image reflectX1
  have hA : A.Nonempty := hB.image _
  have hAS1 : (A : Set Plane) ⊆ sideS1 := by
    rw [Finset.coe_image, ← image_reflectX1_sideS2]; exact Set.image_mono hBS2
  have hpoint : ∀ x : ℝ, B.inf' hB (fun q ↦ sqDistBase x q) =
      A.inf' hA (fun p ↦ sqDistBase (2 - x) p) := fun x ↦ by
    rw [Finset.inf'_congr hB rfl fun q _ ↦ sqDistBase_reflectX1 x q]
    exact (finset_inf'_map_eq hB reflectX1 (fun p ↦ sqDistBase (2 - x) p)).symm
  rw [intervalIntegral.integral_congr (fun x _ ↦ hpoint x),
    intervalIntegral.integral_comp_sub_left (fun y ↦ A.inf' hA (fun p ↦ sqDistBase y p)) 2,
    sub_self]
  obtain ⟨hge, heq_iff⟩ := integral_sideS1_ge_and_eq_iff (d := 2 - d) hm (by linarith) hA hAS1
    (Finset.card_image_le.trans hcard)
  refine ⟨hge, fun hd_lt ↦ (heq_iff (by linarith)).trans ?_⟩
  exact ⟨fun hA_eq ↦ by rw [show B = A.image reflectX1 by ext q; simp [A], hA_eq,
    image_reflectX1_gridS1Set],
    fun hB_eq ↦ by dsimp [A]; rw [hB_eq]; exact image_reflectX1_gridS2Set m _⟩

/-- Exact all-on-$S_1$ distortion lower bound and uniqueness over $[0, 2]$ for any $n \ge 1$. -/
theorem paperDistortion_sideS1_ge_and_eq_iff {n : ℕ} (hn : 1 ≤ n) {A : Finset Plane}
    (hA : A.Nonempty) (hAS1 : (A : Set Plane) ⊆ sideS1) (hcard : A.card ≤ n) :
    1 + 1 / (12 * (n : ℝ) ^ 2) ≤ paperDistortion (A : Set Plane) ∧
      (paperDistortion (A : Set Plane) = 1 + 1 / (12 * (n : ℝ) ^ 2) ↔
        A = gridS1Set n (1 / (2 * (n : ℝ)))) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  change 1 + 1 / (12 * (n : ℝ) ^ 2) ≤ distortionError baseUniformMeasure (A : Set Plane) ∧
    (distortionError baseUniformMeasure (A : Set Plane) = 1 + 1 / (12 * (n : ℝ) ^ 2) ↔ _)
  rw [distortionError_baseUniformMeasure_finset hA]
  obtain ⟨hge, heq⟩ := integral_sideS1_ge_and_eq_iff hn (by norm_num : (0 : ℝ) ≤ 2) hA hAS1 hcard
  have hval : (2 : ℝ) ^ 3 * (12 * (n : ℝ) ^ 2 + 1) / (96 * (n : ℝ) ^ 2) =
      1 + 1 / (12 * (n : ℝ) ^ 2) := by field_simp [hn0.ne']; ring
  rw [hval] at hge heq
  rw [show (2 : ℝ) / (4 * (n : ℝ)) = 1 / (2 * (n : ℝ)) by ring] at heq
  exact ⟨hge, heq (by norm_num)⟩

/-- Exact all-on-$S_2$ distortion lower bound and uniqueness over $[0, 2]$ for any $n \ge 1$. -/
theorem paperDistortion_sideS2_ge_and_eq_iff {n : ℕ} (hn : 1 ≤ n) {B : Finset Plane}
    (hB : B.Nonempty) (hBS2 : (B : Set Plane) ⊆ sideS2) (hcard : B.card ≤ n) :
    1 + 1 / (12 * (n : ℝ) ^ 2) ≤ paperDistortion (B : Set Plane) ∧
      (paperDistortion (B : Set Plane) = 1 + 1 / (12 * (n : ℝ) ^ 2) ↔
        B = gridS2Set n (1 / (2 * (n : ℝ)))) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  change 1 + 1 / (12 * (n : ℝ) ^ 2) ≤ distortionError baseUniformMeasure (B : Set Plane) ∧
    (distortionError baseUniformMeasure (B : Set Plane) = 1 + 1 / (12 * (n : ℝ) ^ 2) ↔ _)
  rw [distortionError_baseUniformMeasure_finset hB]
  obtain ⟨hge, heq⟩ :=
    integral_sideS2_ge_and_eq_iff (d := 0) hn (by norm_num : (0 : ℝ) ≤ 2) hB hBS2 hcard
  have hval : (2 - (0 : ℝ)) ^ 3 * (12 * (n : ℝ) ^ 2 + 1) / (96 * (n : ℝ) ^ 2) =
      1 + 1 / (12 * (n : ℝ) ^ 2) := by field_simp [hn0.ne']; ring
  rw [hval] at hge heq
  rw [show (2 - (0 : ℝ)) / (4 * (n : ℝ)) = 1 / (2 * (n : ℝ)) by ring] at heq
  exact ⟨hge, heq (by norm_num)⟩

end Papers.arxiv_2312_16615
