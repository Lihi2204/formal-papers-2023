/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdul Basit, Alexander Clifton, Paul Horn,
   "Covering triangular grids with multiplicity", arXiv:2307.13257v1,
   https://arxiv.org/abs/2307.13257v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13257.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2307_13257.Geometry
import Papers.arxiv_2307_13257.HigherDimSmallK
import Papers.arxiv_2307_13257.HigherDimUpper
import Papers.arxiv_2307_13257.Integer2D
import Papers.arxiv_2307_13257.Symmetry

/-!
# Higher-Dimensional Lower Bounds and Asymptotic Covering Theorems

Lower bounds and matching asymptotic formulas for higher-dimensional triangular-grid covers in
Section 3 of `arXiv:2307.13257v1` ("Covering triangular grids with multiplicity"):

- Theorem `prop:1ce2ce`(c) for standard covers (`thm_prop_1ce2ce_c_std_lower`,
  `thm_prop_1ce2ce_c_std`) and the strict fractional gap at $(d, k) = (3, 3)$
  (`stdCoverNum_3_3_strictly_beats_fractional`, line 700).
- Theorem `3below`(a) for standard covers (`thm_3below_a_std_lower`, `thm_3below_a_std`):
  $f_{\mathrm{std}}(n, d, k) = (1 + \frac{k - 1}{d - k + 2}) n + O_{d,k}(1)$ for
  $k \ge 2$, $d \ge 2k - 3$.
- Theorem `3below`(b) for standard covers (`thm_3below_b_std_lower`, `thm_3below_b_std`):
  $f_{\mathrm{std}}(n, d, k) = (2 + \frac{2k - 3 - d}{2d + 3 - k}) n + O_{d,k}(1)$ for
  $k \ge 3$, $k - 2 \le d \le 2k - 3$.
- Remark at line 841 for standard covers (`stdCoverNum_ge_three_of_lt`) and general covers
  (`coverNum_ge_three_of_base`).
- Unconditional general-cover lower bound $f(n, 3, 3) \ge \frac{11}{6} n$
  (`coverNum_3_3_lower_11_6`), plus exact conditional reductions of Theorem `prop:1ce2ce`(c) and
  Theorem `3below`(a)–(b) for `coverNum` to the base cases $d = 2j - 3$ and $d = j - 2$
  (`thm_prop_1ce2ce_c_of_base`, `thm_3below_a_of_base`, `thm_3below_b_of_base`).

## Source correspondence & errata

- `arXiv:2307.13257v1` Section 3 (Theorem `prop:1ce2ce`(c), lines 599, 647–685, 700;
  Theorem `3below`, lines 768–841).
- In general covers ($d \ge 3$), the paper's face-interior double-counting base cases ($d = 2k - 3$
  and $d = k - 2$) rely on the refuted face-intersection claim (see
  `Papers/arxiv_2307_13257/Errata.lean` and `README.md#formalization-notes`). Those base
  cases hold unconditionally for standard covers (`stdCoverNum`), yielding full unconditional
  theorems for `stdCoverNum` and exact conditional reductions for `coverNum`, alongside the
  unconditional bound $f(n, 3, 3) \ge \frac{11}{6} n$.
-/

namespace Papers.arxiv_2307_13257

open HyperplaneArrangement

public section

/-! ### 1. Private Algebraic, Slicing, and Upper-Bound Helpers -/

private lemma abs_sub_le_of_bounds {F : ℕ → ℕ} {α c₁ c₂ : ℝ}
    (hlo : ∀ n : ℕ, α * (n : ℝ) - c₁ ≤ (F n : ℝ))
    (hhi : ∀ n : ℕ, (F n : ℝ) ≤ α * (n : ℝ) + c₂) :
    ∃ C : ℝ, ∀ n : ℕ, |(F n : ℝ) - α * (n : ℝ)| ≤ C :=
  ⟨max c₁ c₂, fun n ↦
    abs_le.mpr ⟨by linarith [hlo n, le_max_left c₁ c₂],
      by linarith [hhi n, le_max_right c₁ c₂]⟩⟩

private lemma coverNum_two_linear_lower {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (1 + 1 / (d : ℝ)) * (n : ℝ) - 0 ≤ (coverNum n d 2 : ℝ) := by
  rw [thm_prop_1ce2ce_b hd, Nat.cast_add]
  have hceil : (n : ℝ) / (d : ℝ) ≤ (⌈(n : ℝ) / (d : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hrew : (1 + 1 / (d : ℝ)) * (n : ℝ) = (n : ℝ) + (n : ℝ) / (d : ℝ) := by ring
  linarith

private lemma stdCoverNum_two_linear_lower {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (1 + 1 / (d : ℝ)) * (n : ℝ) - 0 ≤ (stdCoverNum n d 2 : ℝ) :=
  (coverNum_two_linear_lower hd n).trans
    (Nat.cast_le.mpr (coverNum_le_stdCoverNum n hd 2))

private lemma stdCoverNum_three_upper_linear {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ, ∀ n : ℕ, (stdCoverNum n d 3 : ℝ) ≤ (1 + 2 / ((d : ℝ) - 1)) * (n : ℝ) + C := by
  refine ⟨(d : ℝ) + 1, fun n ↦ ?_⟩
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd1R : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hnat : (stdCoverNum n d 3 : ℝ) ≤
      ((d : ℝ) + 1) * (⌈(n : ℝ) / ((d - 1 : ℕ) : ℝ)⌉₊ : ℝ) := by
    exact_mod_cast stdCoverNum_three_upper n hd
  have hceil : (⌈(n : ℝ) / ((d - 1 : ℕ) : ℝ)⌉₊ : ℝ) ≤ (n : ℝ) / ((d - 1 : ℕ) : ℝ) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hmul := mul_le_mul_of_nonneg_left hceil (show (0 : ℝ) ≤ (d : ℝ) + 1 by positivity)
  have halg : ((d : ℝ) + 1) * ((n : ℝ) / ((d : ℝ) - 1) + 1) =
      (1 + 2 / ((d : ℝ) - 1)) * (n : ℝ) + ((d : ℝ) + 1) := by
    field_simp [hd1_pos.ne']; ring
  rw [hd1R] at hmul hnat
  linarith

private lemma nat_sub_cast_ge (n s : ℕ) : (n : ℝ) - (s : ℝ) ≤ ((n - s : ℕ) : ℝ) := by
  by_cases h : s ≤ n
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    have : (n : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show n ≤ s by omega)
    linarith

private lemma exists_min_zero_coord {d : ℕ} (i : Fin d)
    (C : Multiset (AffineHyperplane ℝ (Fin d → ℝ))) :
    ∃ s : ℕ, (by classical exact C.count (coordHyperplane i (s : ℝ))) = 0 ∧
      s ≤ (by classical exact (C.filter fun H ↦ H.Parallel (coordHyperplane i 0)).card) := by
  classical
  let Cpar := C.filter fun H ↦ H.Parallel (coordHyperplane i 0)
  have hinj : Function.Injective (fun r : ℕ ↦ coordHyperplane i (r : ℝ)) := fun _ _ h ↦
    Nat.cast_injective (coordHyperplane_eq_iff.mp h).2
  have hbound : ∀ t : ℕ, (∀ r < t, coordHyperplane i (r : ℝ) ∈ C) → t ≤ Cpar.card := by
    intro t ht
    have hsub : (Finset.range t).image (fun r : ℕ ↦ coordHyperplane i (r : ℝ)) ⊆ Cpar.toFinset := by
      intro H hH
      rcases Finset.mem_image.mp hH with ⟨r, hr, rfl⟩
      exact Multiset.mem_toFinset.mpr
        (Multiset.mem_filter.mpr ⟨ht r (Finset.mem_range.mp hr),
          parallel_coordHyperplane_iff.mpr rfl⟩)
    calc
      t = (Finset.range t).card := (Finset.card_range t).symm
      _ = ((Finset.range t).image (fun r : ℕ ↦ coordHyperplane i (r : ℝ))).card :=
            (Finset.card_image_of_injective _ hinj).symm
      _ ≤ Cpar.toFinset.card := Finset.card_le_card hsub
      _ ≤ Cpar.card := Multiset.toFinset_card_le Cpar
  have hex : ∃ s : ℕ, coordHyperplane i (s : ℝ) ∉ C := by
    by_contra hall
    push Not at hall
    have := hbound (Cpar.card + 1) fun r _ ↦ hall r
    omega
  refine ⟨Nat.find hex, Multiset.count_eq_zero.mpr (Nat.find_spec hex), ?_⟩
  exact hbound (Nat.find hex) fun r hr ↦ by
    by_contra hnot
    exact Nat.find_min hex hr hnot

private lemma slope_3below_a_diag {k : ℕ} (hk : 2 ≤ k) :
    1 + ((k : ℝ) - 1) / (((2 * k - 3 : ℕ) : ℝ) - (k : ℝ) + 2) = 2 := by
  have hdk : ((2 * k - 3 : ℕ) : ℝ) = 2 * (k : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 2 * k)]; push_cast; ring
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [hdk, show 2 * (k : ℝ) - 3 - (k : ℝ) + 2 = (k : ℝ) - 1 by ring, div_self hk1]
  ring

private lemma slope_3below_b_top {k : ℕ} (hk : 3 ≤ k) :
    2 + (2 * (k : ℝ) - 3 - ((2 * k - 3 : ℕ) : ℝ)) /
      (2 * ((2 * k - 3 : ℕ) : ℝ) + 3 - (k : ℝ)) = 2 := by
  have hdk : ((2 * k - 3 : ℕ) : ℝ) = 2 * (k : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ 2 * k)]; push_cast; ring
  rw [hdk, sub_self, zero_div, add_zero]

private lemma slope_3below_b_bot {k : ℕ} (hk : 3 ≤ k) :
    2 + (2 * (k : ℝ) - 3 - ((k - 2 : ℕ) : ℝ)) /
      (2 * ((k - 2 : ℕ) : ℝ) + 3 - (k : ℝ)) = 3 := by
  have hdk : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k)]; push_cast; ring
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [hdk, show 2 * (k : ℝ) - 3 - ((k : ℝ) - 2) = (k : ℝ) - 1 by ring,
    show 2 * ((k : ℝ) - 2) + 3 - (k : ℝ) = (k : ℝ) - 1 by ring, div_self hk1]
  ring

private lemma coverNum_antitone_dim_le {n d₁ d₂ k : ℕ} (hd₁ : 1 ≤ d₁) (hle : d₁ ≤ d₂) :
    coverNum n d₂ k ≤ coverNum n d₁ k :=
  Nat.le_induction le_rfl (fun _ hm ih ↦ (coverNum_antitone_dim (by omega)).trans ih) d₂ hle

/-! ### 2. Theorem `prop:1ce2ce`(c) for Standard Covers and Fractional Gap at $(3, 3)$ -/

/-- Lower bound for Theorem `prop:1ce2ce`(c) on standard covers (`arXiv:2307.13257v1`, lines
599, 647–671): for every $d \ge 3$ and $n \ge 0$,
$f_{\mathrm{std}}(n, d, 3) \ge (1 + \frac{2}{d - 1}) n - 6$. -/
theorem thm_prop_1ce2ce_c_std_lower {d : ℕ} (hd : 3 ≤ d) :
    ∀ n : ℕ, (1 + 2 / ((d : ℝ) - 1)) * (n : ℝ) - 6 ≤ (stdCoverNum n d 3 : ℝ) := by
  refine Nat.le_induction ?_ ?_ d hd
  · intro n
    have hstep := std_double_count_linear_step (d := 3) (k := 3) (m := 1) (by omega)
      (α := 3 / 2) (c := 0) (by norm_num) (by norm_num) le_rfl
      (fun m ↦ by
        have h := stdCoverNum_two_linear_lower (d := 2) (by omega) m
        convert h using 3; norm_num) n
    have hrew : (1 + 2 / ((3 : ℝ) - 1)) * (n : ℝ) - 6 =
        (((3 : ℝ) + 1) / (3 : ℝ) * (3 / 2)) * (n : ℝ) -
          (((3 : ℝ) + 1) / (3 : ℝ)) * (3 / 2 * (3 : ℝ) + 0) := by ring
    simpa [hrew] using hstep
  · intro d hd ih n
    have hstep := thm_3below_a_dim_step_std (d := d + 1) (k := 3) (by omega) (by omega)
      (c₁ := 6) (c₂ := 0)
      (fun m ↦ by
        have h := ih m
        simp only [Nat.add_sub_cancel]
        convert h using 3; ring)
      (fun m ↦ by
        have h := stdCoverNum_two_linear_lower (d := d) (by omega) m
        simp only [Nat.add_sub_cancel]
        convert h using 3; norm_num) n
    have hmax : max (6 : ℝ) 0 = 6 := by norm_num
    rw [hmax] at hstep
    convert hstep using 3
    push_cast; ring

/-- Theorem `prop:1ce2ce`(c) for standard covers (`arXiv:2307.13257v1`, line 599): for every
$d \ge 3$, $f_{\mathrm{std}}(n, d, 3) = (1 + \frac{2}{d - 1}) n + O_d(1)$. -/
theorem thm_prop_1ce2ce_c_std {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ, ∀ n : ℕ, |(stdCoverNum n d 3 : ℝ) - (1 + 2 / ((d : ℝ) - 1)) * (n : ℝ)| ≤ C := by
  obtain ⟨C₂, hhi⟩ := stdCoverNum_three_upper_linear hd
  exact abs_sub_le_of_bounds (thm_prop_1ce2ce_c_std_lower hd) hhi

/-- Strict asymptotic separation between $f_{\mathrm{std}}(n, 3, 3)$ and $f^*(3, 3) n$
(`arXiv:2307.13257v1`, line 700): combining $f_{\mathrm{std}}(n, 3, 3) \ge 2n - 6$ with
$f^*(3, 3) \le 11/6$ (`prop_conjfails`) yields
$f_{\mathrm{std}}(n, 3, 3) - f^*(3, 3) n \ge \frac{1}{6} n - C$. -/
theorem stdCoverNum_3_3_strictly_beats_fractional :
    ∃ C : ℝ, ∀ n : ℕ,
      (1 / 6 : ℝ) * (n : ℝ) - C ≤ (stdCoverNum n 3 3 : ℝ) - fractionalCoverNum 3 3 * (n : ℝ) := by
  refine ⟨6, fun n ↦ ?_⟩
  have hlo := thm_prop_1ce2ce_c_std_lower (d := 3) (by omega) n
  have hfrac := prop_conjfails
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hslope : (1 + 2 / (((3 : ℕ) : ℝ) - 1)) = 2 := by norm_num
  rw [hslope] at hlo
  nlinarith

/-! ### 3. Theorem `3below`(a) for Standard Covers -/

/-- Lower bound for Theorem `3below`(a) on standard covers (`arXiv:2307.13257v1`, lines 770,
779–817): for $k \ge 2$ and $d \ge 2k - 3$,
$f_{\mathrm{std}}(n, d, k) \ge (1 + \frac{k - 1}{d - k + 2}) n - c$. -/
theorem thm_3below_a_std_lower {d k : ℕ} (hk : 2 ≤ k) (hd : 2 * k - 3 ≤ d) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ,
      (1 + ((k : ℝ) - 1) / ((d : ℝ) - (k : ℝ) + 2)) * (n : ℝ) - c ≤
        (stdCoverNum n d k : ℝ) := by
  induction k, hk using Nat.le_induction generalizing d with
  | base =>
    refine ⟨0, le_rfl, fun n ↦ ?_⟩
    have h := stdCoverNum_two_linear_lower (d := d) (by omega) n
    convert h using 3; norm_num
  | succ k hk ihk =>
    refine Nat.le_induction ?_ ?_ d hd
    · obtain ⟨c, hc, hprev⟩ := ihk (d := 2 * k - 2) (by omega)
      set d₀ : ℕ := 2 * (k + 1) - 3
      have hd₀_eq : d₀ = 2 * k - 1 := by omega
      have hd₀_sub : d₀ - 1 = 2 * k - 2 := by omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (show 0 < d₀ by omega)
      have hd₀R : (d₀ : ℝ) = 2 * (k : ℝ) - 1 := by
        rw [hd₀_eq, Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring
      have hd₀m1R : ((2 * k - 2 : ℕ) : ℝ) = 2 * (k : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ 2 * k)]; push_cast; ring
      set α : ℝ := (2 * (k : ℝ) - 1) / (k : ℝ)
      have hα_pos : 0 < α := by
        dsimp only [α]
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        exact div_pos (by linarith) hk_pos
      have hα_eq : 1 + ((k : ℝ) - 1) / (((2 * k - 2 : ℕ) : ℝ) - (k : ℝ) + 2) = α := by
        rw [hd₀m1R, show 2 * (k : ℝ) - 2 - (k : ℝ) + 2 = (k : ℝ) by ring]
        dsimp only [α]; field_simp [hk_pos.ne']; ring
      have hα_mul : ((d₀ : ℝ) + 1) / (d₀ : ℝ) * α = 2 := by
        rw [hd₀R]; dsimp only [α]
        have h2k1 : 2 * (k : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        field_simp [h2k1, hk_pos.ne']; ring
      have hstep := std_double_count_linear_step (d := d₀) (k := k + 1) (m := 1) (by omega)
        hα_pos (by rw [hα_mul]; norm_num) hc
        (fun n ↦ by
          rw [hd₀_sub, Nat.add_sub_cancel]
          exact hα_eq ▸ hprev n)
      refine ⟨(((d₀ : ℝ) + 1) / (d₀ : ℝ)) * (α * (d₀ : ℝ) + c), by positivity, fun n ↦ ?_⟩
      have hslope := slope_3below_a_diag (k := k + 1) (by omega)
      rw [hslope]
      simpa [hα_mul] using hstep n
    · intro d hd ihd
      obtain ⟨c₁, hc₁, hprev_k⟩ := ihd
      obtain ⟨c₂, hc₂, hprev_km1⟩ := ihk (d := d) (by omega)
      refine ⟨max c₁ c₂, le_trans hc₁ (le_max_left c₁ c₂), fun n ↦ ?_⟩
      exact thm_3below_a_dim_step_std (d := d + 1) (k := k + 1) (by omega) (by omega)
        (by simpa [Nat.add_sub_cancel] using hprev_k)
        (by simpa [Nat.add_sub_cancel] using hprev_km1) n

/-- Theorem `3below`(a) for standard covers (`arXiv:2307.13257v1`, line 770): for $k \ge 2$ and
$d \ge 2k - 3$,
$f_{\mathrm{std}}(n, d, k) = (1 + \frac{k - 1}{d - k + 2}) n + O_{d,k}(1)$. -/
theorem thm_3below_a_std {d k : ℕ} (hk : 2 ≤ k) (hd : 2 * k - 3 ≤ d) :
    ∃ C : ℝ, ∀ n : ℕ,
      |(stdCoverNum n d k : ℝ) -
        (1 + ((k : ℝ) - 1) / ((d : ℝ) - (k : ℝ) + 2)) * (n : ℝ)| ≤ C := by
  obtain ⟨c₁, -, hlo⟩ := thm_3below_a_std_lower hk hd
  obtain ⟨c₂, hhi⟩ := thm_3below_a_upper hk hd
  exact abs_sub_le_of_bounds hlo hhi

/-! ### 4. Theorem `3below`(b) and Remark (Line 841) for Standard Covers -/

/-- Lower bound for Theorem `3below`(b) on standard covers (`arXiv:2307.13257v1`, lines 771–774,
820–839): for $k \ge 3$ and $k - 2 \le d \le 2k - 3$,
$f_{\mathrm{std}}(n, d, k) \ge (2 + \frac{2k - 3 - d}{2d + 3 - k}) n - c$. -/
theorem thm_3below_b_std_lower {d k : ℕ} (hk : 3 ≤ k) (hd1 : k - 2 ≤ d) (hd2 : d ≤ 2 * k - 3) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ,
      (2 + (2 * (k : ℝ) - 3 - (d : ℝ)) / (2 * (d : ℝ) + 3 - (k : ℝ))) * (n : ℝ) - c ≤
        (stdCoverNum n d k : ℝ) := by
  induction k using Nat.strongRecOn generalizing d with
  | ind k ihk =>
    by_cases htop : d = 2 * k - 3
    · subst htop
      obtain ⟨c, hc, hlo⟩ := thm_3below_a_std_lower (d := 2 * k - 3) (k := k) (by omega) le_rfl
      refine ⟨c, hc, fun n ↦ ?_⟩
      have h1 := slope_3below_a_diag (k := k) (by omega)
      have h2 := slope_3below_b_top hk
      rw [h1] at hlo
      rw [h2]
      exact hlo n
    · have hdbot : ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ,
          (2 + (2 * (k : ℝ) - 3 - ((k - 2 : ℕ) : ℝ)) /
            (2 * ((k - 2 : ℕ) : ℝ) + 3 - (k : ℝ))) * (n : ℝ) - c ≤
            (stdCoverNum n (k - 2) k : ℝ) := by
        rw [slope_3below_b_bot hk]
        by_cases hk3 : k = 3
        · subst hk3
          refine ⟨0, le_rfl, fun n ↦ ?_⟩
          rw [show (3 - 2 : ℕ) = 1 by rfl, stdCoverNum_dim_one]
          push_cast; linarith
        · by_cases hk4 : k = 4
          · subst hk4
            have hstep := std_double_count_linear_step (d := 2) (k := 4) (m := 2) (by omega)
              (α := 2) (c := 0) (by norm_num) (by norm_num) le_rfl
              (fun n ↦ by
                rw [show (2 - 1 : ℕ) = 1 by rfl, show (4 - 2 : ℕ) = 2 by rfl, stdCoverNum_dim_one]
                push_cast; linarith)
            refine ⟨(((2 : ℝ) + 1) / (2 : ℝ)) * (2 * (2 : ℝ) + 0), by norm_num, fun n ↦ ?_⟩
            have h3 : ((2 : ℝ) + 1) / (2 : ℝ) * 2 = 3 := by norm_num
            rw [show (4 - 2 : ℕ) = 2 by rfl]
            simpa [h3] using hstep n
          · have hk5 : 5 ≤ k := by omega
            obtain ⟨c, hc, hprev⟩ := ihk (k - 2) (by omega) (d := k - 3) (by omega)
              (by omega) (by omega)
            set d₀ : ℕ := k - 2
            have hd₀_ge : 2 ≤ d₀ := by omega
            have hd₀_sub : d₀ - 1 = k - 3 := by omega
            have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (show 0 < d₀ by omega)
            have hd₀1_pos : (0 : ℝ) < (d₀ : ℝ) + 1 := by positivity
            have hd₀R : (d₀ : ℝ) = (k : ℝ) - 2 := by
              dsimp only [d₀]; rw [Nat.cast_sub (by omega : 2 ≤ k)]; push_cast; ring
            have hkm3R : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := by
              rw [Nat.cast_sub (by omega : 3 ≤ k)]; push_cast; ring
            have hkm2R : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := hd₀R
            set α : ℝ := 3 * (d₀ : ℝ) / ((d₀ : ℝ) + 1)
            have hα_pos : 0 < α := by positivity
            have hα_eq : 2 + (2 * ((k - 2 : ℕ) : ℝ) - 3 - ((k - 3 : ℕ) : ℝ)) /
                (2 * ((k - 3 : ℕ) : ℝ) + 3 - ((k - 2 : ℕ) : ℝ)) = α := by
              rw [hkm3R, hkm2R]; dsimp only [α]; rw [hd₀R]
              have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
              rw [show 2 * ((k : ℝ) - 3) + 3 - ((k : ℝ) - 2) = (k : ℝ) - 1 by ring,
                show (k : ℝ) - 2 + 1 = (k : ℝ) - 1 by ring]
              field_simp [hk1]; ring
            have hα_mul : ((d₀ : ℝ) + 1) / (d₀ : ℝ) * α = 3 := by
              dsimp only [α]; field_simp [hd₀_pos.ne', hd₀1_pos.ne']
            have hstep := std_double_count_linear_step (d := d₀) (k := k) (m := 2) hd₀_ge
              hα_pos (by rw [hα_mul]; norm_num) hc
              (fun n ↦ by
                rw [hd₀_sub]
                exact hα_eq ▸ hprev n)
            refine ⟨(((d₀ : ℝ) + 1) / (d₀ : ℝ)) * (α * (d₀ : ℝ) + c), by positivity, fun n ↦ ?_⟩
            simpa [hα_mul] using hstep n
      have hd2' : d ≤ 2 * k - 4 := by omega
      revert hd2'
      refine Nat.le_induction (fun _ ↦ hdbot) ?_ d hd1
      intro d hd1_d ihd hd2_succ
      obtain ⟨c₂, hc₂, hprev_k⟩ := ihd (by omega)
      have hprev_km1_ex : ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∀ m : ℕ,
          (2 + (2 * ((k - 1 : ℕ) : ℝ) - 3 - (d : ℝ)) /
            (2 * (d : ℝ) + 3 - ((k - 1 : ℕ) : ℝ))) * (m : ℝ) - c₁ ≤
            (stdCoverNum m d (k - 1) : ℝ) := by
        by_cases hk3 : k = 3
        · subst hk3
          have hd_eq : d = 1 := by omega
          subst hd_eq
          refine ⟨0, le_rfl, fun m ↦ ?_⟩
          rw [show (3 - 1 : ℕ) = 2 by rfl, stdCoverNum_dim_one]
          push_cast; norm_num
        · exact ihk (k - 1) (by omega) (d := d) (by omega) (by omega) (by omega)
      obtain ⟨c₁, hc₁, hprev_km1⟩ := hprev_km1_ex
      have hstep := thm_3below_b_st_step_std (d := d + 1) (k := k) hk (by omega) hd2_succ
        (by simpa [Nat.add_sub_cancel] using hprev_km1)
        (by simpa [Nat.add_sub_cancel] using hprev_k)
      have hdk1 : (0 : ℝ) ≤ 2 * (((d + 1 : ℕ) : ℝ)) + 1 - (k : ℝ) := by
        have : (k : ℝ) ≤ 2 * (((d + 1 : ℕ) : ℝ)) + 1 := by
          exact_mod_cast (show k ≤ 2 * (d + 1) + 1 by omega)
        linarith
      have hdk2 : (0 : ℝ) ≤ 2 * (((d + 1 : ℕ) : ℝ)) + 2 - (k : ℝ) := by linarith
      have hdk3 : (0 : ℝ) < 2 * (((d + 1 : ℕ) : ℝ)) + 3 - (k : ℝ) := by linarith
      refine ⟨(((d + 1 : ℕ) : ℝ) + 1) *
          (c₁ * (2 * ((d + 1 : ℕ) : ℝ) + 2 - (k : ℝ)) +
            c₂ * (2 * ((d + 1 : ℕ) : ℝ) + 1 - (k : ℝ))) /
          (2 * ((d + 1 : ℕ) : ℝ) * (2 * ((d + 1 : ℕ) : ℝ) + 3 - (k : ℝ))),
        by positivity, hstep⟩

/-- Theorem `3below`(b) for standard covers (`arXiv:2307.13257v1`, lines 771–774): for $k \ge 3$
and $k - 2 \le d \le 2k - 3$,
$f_{\mathrm{std}}(n, d, k) = (2 + \frac{2k - 3 - d}{2d + 3 - k}) n + O_{d,k}(1)$. -/
theorem thm_3below_b_std {d k : ℕ} (hk : 3 ≤ k) (hd1 : k - 2 ≤ d) (hd2 : d ≤ 2 * k - 3) :
    ∃ C : ℝ, ∀ n : ℕ,
      |(stdCoverNum n d k : ℝ) -
        (2 + (2 * (k : ℝ) - 3 - (d : ℝ)) / (2 * (d : ℝ) + 3 - (k : ℝ))) * (n : ℝ)| ≤ C := by
  obtain ⟨c₁, -, hlo⟩ := thm_3below_b_std_lower hk hd1 hd2
  obtain ⟨c₂, hhi⟩ := thm_3below_b_upper hk hd1 hd2
  exact abs_sub_le_of_bounds hlo hhi

/-- Remark (`arXiv:2307.13257v1`, line 841) for standard covers: whenever $1 \le d < k - 2$,
monotonicity in $k$ (`stdCoverNum_mono_right`) combined with Theorem `3below`(b) at $(d, d + 2)$
gives $f_{\mathrm{std}}(n, d, k) \ge 3n - c$. -/
theorem stdCoverNum_ge_three_of_lt {d k : ℕ} (hd : 1 ≤ d) (hdk : d < k - 2) :
    ∃ c : ℝ, ∀ n : ℕ, 3 * (n : ℝ) - c ≤ (stdCoverNum n d k : ℝ) := by
  obtain ⟨c, -, hlo⟩ := thm_3below_b_std_lower (d := d) (k := d + 2)
    (by omega) (by omega) (by omega)
  refine ⟨c, fun n ↦ ?_⟩
  have hslope := slope_3below_b_bot (k := d + 2) (by omega)
  simp only [Nat.add_sub_cancel] at hslope
  have hbase : 3 * (n : ℝ) - c ≤ (stdCoverNum n d (d + 2) : ℝ) := by
    rw [← hslope]; exact hlo n
  exact hbase.trans (Nat.cast_le.mpr (stdCoverNum_mono_right hd (by omega : d + 2 ≤ k)))

/-! ### 5. Unconditional $f(n, 3, 3) \ge \frac{11}{6} n$ and Conditional General-Cover Reductions -/

/-- Unconditional lower bound for general $3$-covers in dimension $3$:
$f(n, 3, 3) \ge \frac{11}{6} n$ for all $n \ge 0$ (matching the fractional upper bound
$f^*(3, 3) \le 11/6$ of Proposition `conjfails`). -/
theorem coverNum_3_3_lower_11_6 (n : ℕ) : (11 / 6 : ℝ) * (n : ℝ) ≤ (coverNum n 3 3 : ℝ) := by
  have h23 : ∀ m : ℕ, (9 / 4 : ℝ) * (m : ℝ) ≤ (coverNum m 2 3 : ℝ) := fun m ↦ by
    have hstep := thm_st_step_general (d := 2) (k := 3) (by omega)
      (A := 2) (B := 3) (cA := 0) (cB := 0) (by norm_num) (by norm_num) (by norm_num)
      (fun r ↦ by
        rw [show (2 - 1 : ℕ) = 1 by rfl, show (3 - 1 : ℕ) = 2 by rfl, coverNum_dim_one]
        push_cast; linarith)
      (fun r ↦ by
        rw [show (2 - 1 : ℕ) = 1 by rfl, coverNum_dim_one]
        push_cast; linarith) m
    have hrew : (2 * ((2 : ℝ) + 1) * (m : ℝ) - ((2 : ℝ) + 1) * (0 / 2 + 0 / 3)) /
        (1 + (2 : ℝ) * (1 / 2 + 1 / 3)) = (9 / 4 : ℝ) * (m : ℝ) := by ring
    linarith
  have h22 : ∀ m : ℕ, (3 / 2 : ℝ) * (m : ℝ) ≤ (coverNum m 2 2 : ℝ) := fun m ↦ by
    have h := coverNum_two_linear_lower (d := 2) (by omega) m
    have hrew : (1 + 1 / (2 : ℝ)) * (m : ℝ) - 0 = (3 / 2 : ℝ) * (m : ℝ) := by ring
    linarith
  induction n with
  | zero => simp
  | succ n' ihn =>
    classical
    obtain ⟨C, hC, hcard⟩ := exists_isKCover_card_eq (n' + 1) (d := 3) (by omega) 3
    rw [← hcard]
    let i0 : Fin 3 := ⟨0, by omega⟩
    let H₀ : AffineHyperplane ℝ (Fin 3 → ℝ) := coordHyperplane i0 0
    have hH₀ : IsBoundingHyperplane 3 (n' + 1) H₀ :=
      isBoundingHyperplane_iff.mpr ⟨Nat.succ_pos n', Or.inl ⟨i0, rfl⟩⟩
    by_cases hm2 : 2 ≤ C.count H₀
    · have hmul : (11 / 6 : ℝ) ≤ (C.count H₀ : ℝ) := by
        have : (2 : ℝ) ≤ (C.count H₀ : ℝ) := by exact_mod_cast hm2
        linarith
      simpa using obs_boundary (hn := Nat.succ_pos n') (α := 11 / 6) (β := 0)
        (by simpa using ihn) hH₀ hC hmul
    · by_cases hm0 : C.count H₀ = 0
      · have hle : (coverNum (n' + 1) 2 3 : ℝ) ≤ (C.card : ℝ) := by
          exact_mod_cast obs_d_sub_two hH₀ hC (Multiset.count_eq_zero.mp hm0)
        have h94 := h23 (n' + 1)
        have hnn : (0 : ℝ) ≤ ((n' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      · have hm1 : C.count H₀ = 1 := by omega
        obtain ⟨s, hs0, hs_le⟩ := exists_min_zero_coord i0 C
        have hpart : ((C.filter fun H ↦ H.Parallel H₀).card : ℝ) +
            ((C.filter fun H ↦ ¬ H.Parallel H₀).card : ℝ) = (C.card : ℝ) := by
          have h := congrArg Multiset.card (Multiset.filter_add_not (fun H ↦ H.Parallel H₀) C)
          rw [Multiset.card_add] at h
          exact_mod_cast h
        have hsR : (s : ℝ) ≤ ((C.filter fun H ↦ H.Parallel H₀).card : ℝ) := by
          exact_mod_cast hs_le
        have hslice0 : (coverNum (n' + 1) 2 2 : ℝ) ≤
            ((C.filter fun H ↦ ¬ H.Parallel H₀).card : ℝ) := by
          have h := obs_slice_coord (s := 0) i0 hC
          simp only [Nat.sub_zero, Nat.cast_zero] at h
          rw [show coordHyperplane i0 0 = H₀ from rfl, hm1] at h
          exact_mod_cast h
        have hslice_s : (coverNum (n' + 1 - s) 2 3 : ℝ) ≤
            ((C.filter fun H ↦ ¬ H.Parallel H₀).card : ℝ) := by
          have h := obs_slice_coord (s := s) i0 hC
          rw [hs0, Nat.sub_zero] at h
          exact_mod_cast h
        have hineq1 : (s : ℝ) + (3 / 2 : ℝ) * ((n' + 1 : ℕ) : ℝ) ≤ (C.card : ℝ) := by
          linarith [h22 (n' + 1)]
        have hineq2 : (s : ℝ) + (9 / 4 : ℝ) * (((n' + 1 : ℕ) : ℝ) - (s : ℝ)) ≤ (C.card : ℝ) := by
          have h94 := h23 (n' + 1 - s)
          have hsub := nat_sub_cast_ge (n' + 1) s
          nlinarith
        linarith

/-- Conditional reduction of Theorem `prop:1ce2ce`(c) for general covers (`coverNum`): any linear
lower bound $f(n, 3, 3) \ge 2n - c_0$ propagates unconditionally to
$f(n, d, 3) = (1 + \frac{2}{d - 1}) n + O_d(1)$ for all $d \ge 3$. -/
theorem thm_prop_1ce2ce_c_of_base {c₀ : ℝ}
    (hbase : ∀ n : ℕ, 2 * (n : ℝ) - c₀ ≤ (coverNum n 3 3 : ℝ))
    {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ, ∀ n : ℕ, |(coverNum n d 3 : ℝ) - (1 + 2 / ((d : ℝ) - 1)) * (n : ℝ)| ≤ C := by
  have hc₀ : 0 ≤ c₀ := by
    have h := hbase 0
    simp [coverNum_zero_left] at h
    linarith
  have hlo : ∀ n : ℕ, (1 + 2 / ((d : ℝ) - 1)) * (n : ℝ) - c₀ ≤ (coverNum n d 3 : ℝ) := by
    refine Nat.le_induction ?_ ?_ d hd
    · intro n
      have hslope : (1 + 2 / (((3 : ℕ) : ℝ) - 1)) = 2 := by norm_num
      rw [hslope]
      exact hbase n
    · intro d hd ih n
      have hstep := thm_3below_a_dim_step (d := d + 1) (k := 3) (by omega) (by omega)
        (c₁ := c₀) (c₂ := 0)
        (fun m ↦ by
          have h := ih m
          simp only [Nat.add_sub_cancel]
          convert h using 3; ring)
        (fun m ↦ by
          have h := coverNum_two_linear_lower (d := d) (by omega) m
          simp only [Nat.add_sub_cancel]
          convert h using 3; norm_num) n
      rw [max_eq_left hc₀] at hstep
      convert hstep using 3
      push_cast; ring
  obtain ⟨C₂, hhi_std⟩ := stdCoverNum_three_upper_linear hd
  exact abs_sub_le_of_bounds hlo fun n ↦
    (Nat.cast_le.mpr (coverNum_le_stdCoverNum n (by omega) 3)).trans (hhi_std n)

private lemma thm_3below_a_lower_of_base {k : ℕ} (hk : 2 ≤ k)
    (hbase : ∀ j, 3 ≤ j → j ≤ k →
      ∃ c : ℝ, ∀ n : ℕ, 2 * (n : ℝ) - c ≤ (coverNum n (2 * j - 3) j : ℝ))
    {d : ℕ} (hd : 2 * k - 3 ≤ d) :
    ∃ c : ℝ, ∀ n : ℕ,
      (1 + ((k : ℝ) - 1) / ((d : ℝ) - (k : ℝ) + 2)) * (n : ℝ) - c ≤ (coverNum n d k : ℝ) := by
  induction k, hk using Nat.le_induction generalizing d with
  | base =>
    refine ⟨0, fun n ↦ ?_⟩
    have h := coverNum_two_linear_lower (d := d) (by omega) n
    convert h using 3; norm_num
  | succ k hk ihk =>
    have hbase' : ∀ j, 3 ≤ j → j ≤ k →
        ∃ c : ℝ, ∀ n : ℕ, 2 * (n : ℝ) - c ≤ (coverNum n (2 * j - 3) j : ℝ) :=
      fun j hj1 hj2 ↦ hbase j hj1 (by omega)
    refine Nat.le_induction ?_ ?_ d hd
    · obtain ⟨c, hc⟩ := hbase (k + 1) (by omega) le_rfl
      refine ⟨c, fun n ↦ ?_⟩
      rw [slope_3below_a_diag (k := k + 1) (by omega)]
      exact hc n
    · intro d hd ihd
      obtain ⟨c₁, hprev_k⟩ := ihd
      obtain ⟨c₂, hprev_km1⟩ := ihk hbase' (d := d) (by omega)
      refine ⟨max c₁ c₂, fun n ↦ ?_⟩
      exact thm_3below_a_dim_step (d := d + 1) (k := k + 1) (by omega) (by omega)
        (by simpa [Nat.add_sub_cancel] using hprev_k)
        (by simpa [Nat.add_sub_cancel] using hprev_km1) n

/-- Conditional reduction of Theorem `3below`(a) for general covers (`coverNum`): given the
diagonal base bounds $f(n, 2j - 3, j) \ge 2n - c_j$ for $3 \le j \le k$, we unconditionally obtain
$f(n, d, k) = (1 + \frac{k - 1}{d - k + 2}) n + O_{d,k}(1)$ for all $d \ge 2k - 3$. -/
theorem thm_3below_a_of_base {k : ℕ} (hk : 2 ≤ k)
    (hbase : ∀ j, 3 ≤ j → j ≤ k →
      ∃ c : ℝ, ∀ n : ℕ, 2 * (n : ℝ) - c ≤ (coverNum n (2 * j - 3) j : ℝ))
    {d : ℕ} (hd : 2 * k - 3 ≤ d) :
    ∃ C : ℝ, ∀ n : ℕ,
      |(coverNum n d k : ℝ) -
        (1 + ((k : ℝ) - 1) / ((d : ℝ) - (k : ℝ) + 2)) * (n : ℝ)| ≤ C := by
  obtain ⟨c₁, hlo⟩ := thm_3below_a_lower_of_base hk hbase hd
  obtain ⟨c₂, hhi_std⟩ := thm_3below_a_upper hk hd
  exact abs_sub_le_of_bounds hlo fun n ↦
    (Nat.cast_le.mpr (coverNum_le_stdCoverNum n (by omega) k)).trans (hhi_std n)

private lemma coverNum_2_4_lower (n : ℕ) : 3 * (n : ℝ) ≤ (coverNum n 2 4 : ℝ) := by
  match n with
  | 0 => simp
  | 1 =>
    rw [coverNum_one_left (by omega : 1 ≤ 2)]
    norm_num
  | n + 2 =>
    rw [thm_2int_k4 (by omega : 2 ≤ n + 2)]
    push_cast
    linarith

private lemma thm_3below_b_lower_of_base {k : ℕ} (hk : 3 ≤ k)
    (hbase_top : ∀ j, 3 ≤ j → j ≤ k →
      ∃ c : ℝ, ∀ n : ℕ, 2 * (n : ℝ) - c ≤ (coverNum n (2 * j - 3) j : ℝ))
    (hbase_bot : ∀ j, 5 ≤ j → j ≤ k →
      ∃ c : ℝ, ∀ n : ℕ, 3 * (n : ℝ) - c ≤ (coverNum n (j - 2) j : ℝ))
    {d : ℕ} (hd1 : k - 2 ≤ d) (hd2 : d ≤ 2 * k - 3) :
    ∃ c : ℝ, ∀ n : ℕ,
      (2 + (2 * (k : ℝ) - 3 - (d : ℝ)) / (2 * (d : ℝ) + 3 - (k : ℝ))) * (n : ℝ) - c ≤
        (coverNum n d k : ℝ) := by
  induction k, hk using Nat.le_induction generalizing d with
  | base =>
    by_cases htop : d = 3
    · subst htop
      obtain ⟨c, hc⟩ := hbase_top 3 le_rfl le_rfl
      refine ⟨c, fun n ↦ ?_⟩
      rw [show (3 : ℕ) = 2 * 3 - 3 by rfl, slope_3below_b_top (k := 3) le_rfl]
      exact hc n
    · have h1 : ∃ c : ℝ, ∀ n : ℕ,
          (2 + (2 * ((3 : ℕ) : ℝ) - 3 - ((3 - 2 : ℕ) : ℝ)) /
            (2 * ((3 - 2 : ℕ) : ℝ) + 3 - ((3 : ℕ) : ℝ))) * (n : ℝ) - c ≤
            (coverNum n (3 - 2) 3 : ℝ) := by
        refine ⟨0, fun n ↦ ?_⟩
        rw [show (3 - 2 : ℕ) = 1 by rfl, coverNum_dim_one]
        push_cast; norm_num
      have hd2' : d ≤ 2 := by omega
      revert hd2'
      refine Nat.le_induction (fun _ ↦ h1) ?_ d hd1
      intro d hd1_d ihd hd2_succ
      have hd_eq : d = 1 := by omega
      subst hd_eq
      obtain ⟨c₂, hprev_k⟩ := ihd (by omega)
      have hprev_km1 : ∀ m : ℕ,
          (2 + (2 * ((3 - 1 : ℕ) : ℝ) - 3 - ((2 - 1 : ℕ) : ℝ)) /
            (2 * ((2 - 1 : ℕ) : ℝ) + 3 - ((3 - 1 : ℕ) : ℝ))) * (m : ℝ) - 0 ≤
            (coverNum m (2 - 1) (3 - 1) : ℝ) := fun m ↦ by
        rw [show (2 - 1 : ℕ) = 1 by rfl, show (3 - 1 : ℕ) = 2 by rfl, coverNum_dim_one]
        push_cast; norm_num
      exact ⟨_, thm_3below_b_st_step (d := 2) (k := 3) le_rfl (by omega) (by omega)
        hprev_km1 (by simpa using hprev_k)⟩
  | succ k hk ihk =>
    by_cases htop : d = 2 * (k + 1) - 3
    · subst htop
      obtain ⟨c, hc⟩ := hbase_top (k + 1) (by omega) le_rfl
      refine ⟨c, fun n ↦ ?_⟩
      rw [slope_3below_b_top (k := k + 1) (by omega)]
      exact hc n
    · have hbot : ∃ c : ℝ, ∀ n : ℕ,
          (2 + (2 * ((k + 1 : ℕ) : ℝ) - 3 - ((k + 1 - 2 : ℕ) : ℝ)) /
            (2 * ((k + 1 - 2 : ℕ) : ℝ) + 3 - ((k + 1 : ℕ) : ℝ))) * (n : ℝ) - c ≤
            (coverNum n (k + 1 - 2) (k + 1) : ℝ) := by
        by_cases hk4 : k + 1 = 4
        · refine ⟨0, fun n ↦ ?_⟩
          rw [slope_3below_b_bot (k := k + 1) (by omega), sub_zero, hk4]
          exact coverNum_2_4_lower n
        · obtain ⟨c, hc⟩ := hbase_bot (k + 1) (by omega) le_rfl
          refine ⟨c, fun n ↦ ?_⟩
          rw [slope_3below_b_bot (k := k + 1) (by omega)]
          exact hc n
      have hbase_top' : ∀ j, 3 ≤ j → j ≤ k →
          ∃ c : ℝ, ∀ n : ℕ, 2 * (n : ℝ) - c ≤ (coverNum n (2 * j - 3) j : ℝ) :=
        fun j hj1 hj2 ↦ hbase_top j hj1 (by omega)
      have hbase_bot' : ∀ j, 5 ≤ j → j ≤ k →
          ∃ c : ℝ, ∀ n : ℕ, 3 * (n : ℝ) - c ≤ (coverNum n (j - 2) j : ℝ) :=
        fun j hj1 hj2 ↦ hbase_bot j hj1 (by omega)
      have hd2' : d ≤ 2 * (k + 1) - 4 := by omega
      revert hd2'
      refine Nat.le_induction (fun _ ↦ hbot) ?_ d hd1
      intro d hd1_d ihd hd2_succ
      obtain ⟨c₂, hprev_k⟩ := ihd (by omega)
      obtain ⟨c₁, hprev_km1⟩ := ihk hbase_top' hbase_bot' (d := d) (by omega) (by omega)
      exact ⟨_, thm_3below_b_st_step (d := d + 1) (k := k + 1) (by omega) (by omega) hd2_succ
        (by simpa [Nat.add_sub_cancel] using hprev_km1)
        (by simpa [Nat.add_sub_cancel] using hprev_k)⟩

/-- Unconditional general-cover asymptotic for $(d, k) = (3, 4)$ in Theorem `3below`(b):
combining `thm_2int_k3` ($f(n, 2, 3) \ge \frac{9}{4} n$) and `thm_2int_k4`
($f(n, 2, 4) \ge 3 n$) via the $(s, t)$-step `thm_3below_b_st_step` yields
$f(n, 3, 4) = \frac{12}{5} n + O(1)$ for unrestricted hyperplane covers. -/
theorem thm_3below_b_3_4 :
    ∃ C : ℝ, ∀ n : ℕ, |(coverNum n 3 4 : ℝ) - (12 / 5 : ℝ) * (n : ℝ)| ≤ C := by
  have h23 : ∀ m : ℕ,
      (2 + (2 * ((4 - 1 : ℕ) : ℝ) - 3 - ((3 - 1 : ℕ) : ℝ)) /
        (2 * ((3 - 1 : ℕ) : ℝ) + 3 - ((4 - 1 : ℕ) : ℝ))) * (m : ℝ) - 0 ≤
        (coverNum m (3 - 1) (4 - 1) : ℝ) := by
    intro m
    norm_num
    match m with
    | 0 => simp
    | 1 =>
      rw [coverNum_one_left (by omega : 1 ≤ 2)]
      norm_num
    | m + 2 =>
      rw [thm_2int_k3 (by omega : 2 ≤ m + 2)]
      have hceil : 9 * ((m + 2 : ℕ) : ℝ) / 4 ≤ (⌈9 * ((m + 2 : ℕ) : ℝ) / 4⌉₊ : ℝ) :=
        Nat.le_ceil _
      linarith
  have h24 : ∀ m : ℕ,
      (2 + (2 * ((4 : ℕ) : ℝ) - 3 - ((3 - 1 : ℕ) : ℝ)) /
        (2 * ((3 - 1 : ℕ) : ℝ) + 3 - ((4 : ℕ) : ℝ))) * (m : ℝ) - 0 ≤
        (coverNum m (3 - 1) 4 : ℝ) := fun m ↦ by
    have h := coverNum_2_4_lower m
    norm_num at h ⊢
    exact h
  have hlo : ∀ n : ℕ, (12 / 5 : ℝ) * (n : ℝ) - 0 ≤ (coverNum n 3 4 : ℝ) := fun n ↦ by
    have h := thm_3below_b_st_step (d := 3) (k := 4) (by omega) (by omega) (by omega) h23 h24 n
    norm_num at h ⊢
    exact h
  obtain ⟨c₂, hhi_std⟩ := thm_3below_b_upper (d := 3) (k := 4) (by omega) (by omega) (by omega)
  exact abs_sub_le_of_bounds hlo fun n ↦ by
    have hhi := (Nat.cast_le.mpr (coverNum_le_stdCoverNum n (by omega) 4)).trans (hhi_std n)
    norm_num at hhi ⊢
    exact hhi

/-- Conditional reduction of Theorem `3below`(b) for general covers (`coverNum`): given the
boundary lower bounds $f(n, 2j - 3, j) \ge 2n - c_j$ ($3 \le j \le k$) and
$f(n, j - 2, j) \ge 3n - c'_j$ ($5 \le j \le k$), we unconditionally obtain
$f(n, d, k) = (2 + \frac{2k - 3 - d}{2d + 3 - k}) n + O_{d,k}(1)$ for all
$k - 2 \le d \le 2k - 3$. -/
theorem thm_3below_b_of_base {k : ℕ} (hk : 3 ≤ k)
    (hbase_top : ∀ j, 3 ≤ j → j ≤ k →
      ∃ c : ℝ, ∀ n : ℕ, 2 * (n : ℝ) - c ≤ (coverNum n (2 * j - 3) j : ℝ))
    (hbase_bot : ∀ j, 5 ≤ j → j ≤ k →
      ∃ c : ℝ, ∀ n : ℕ, 3 * (n : ℝ) - c ≤ (coverNum n (j - 2) j : ℝ))
    {d : ℕ} (hd1 : k - 2 ≤ d) (hd2 : d ≤ 2 * k - 3) :
    ∃ C : ℝ, ∀ n : ℕ,
      |(coverNum n d k : ℝ) -
        (2 + (2 * (k : ℝ) - 3 - (d : ℝ)) / (2 * (d : ℝ) + 3 - (k : ℝ))) * (n : ℝ)| ≤ C := by
  obtain ⟨c₁, hlo⟩ := thm_3below_b_lower_of_base hk hbase_top hbase_bot hd1 hd2
  obtain ⟨c₂, hhi_std⟩ := thm_3below_b_upper hk hd1 hd2
  exact abs_sub_le_of_bounds hlo fun n ↦
    (Nat.cast_le.mpr (coverNum_le_stdCoverNum n (by omega) k)).trans (hhi_std n)

/-- Remark (`arXiv:2307.13257v1`, line 841) for general covers: by dimension antitonicity
(`coverNum_antitone_dim`), any lower bound $f(n, k - 2, k) \ge 3n - c$ yields
$f(n, d, k) \ge 3n - c$ for every $1 \le d < k - 2$. -/
theorem coverNum_ge_three_of_base {d k : ℕ} (hd : 1 ≤ d) (hdk : d < k - 2) {c : ℝ}
    (hbase : ∀ n : ℕ, 3 * (n : ℝ) - c ≤ (coverNum n (k - 2) k : ℝ)) :
    ∀ n : ℕ, 3 * (n : ℝ) - c ≤ (coverNum n d k : ℝ) := fun n ↦
  (hbase n).trans (Nat.cast_le.mpr (coverNum_antitone_dim_le hd (by omega : d ≤ k - 2)))

end

end Papers.arxiv_2307_13257
