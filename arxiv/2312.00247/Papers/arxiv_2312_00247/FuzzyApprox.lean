module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ecem Acar, Sevilay Kirci Serenbay, Saleem
   Yaseen Majeed Al Khalidy, "Note on approximation of truncated Baskakov operators by Fuzzy
   numbers", arXiv:2312.00247 (v1), https://arxiv.org/abs/2312.00247v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00247.Approximation
public import Papers.arxiv_2312_00247.ShapePreserving
public import Papers.arxiv_2312_00247.FuzzyBasic

/-!
# Approximation of Fuzzy Numbers by Truncated Max-Product Baskakov Operators

Formalization of Section 4 (`Theorem 14`) of Ecem Acar, Sevilay
K\i rc\i\ Serenbay, and Saleem Yaseen Majeed Al Khalidy, *Note on approximation of truncated
Baskakov operators by Fuzzy numbers* (`arXiv:2312.00247v1`), proved under standard Lean axioms:

- `extendedTruncatedBaskakovMaxProd_isFuzzyNumber`: for a fuzzy number `u` with
  `supp(u) = [a, b]` and `core(u) = [c, d]` (`a ≤ c < d ≤ b`) and `n ≠ 0` satisfying
  `(b - a) / n < d - c`, the zero-extended operator `\widetilde{U}_n^{(M)}(u; [a, b])` is a
  fuzzy number.
- `fuzzySupp_extendedTruncatedBaskakovMaxProd` (`Theorem 14 (i)`): support preservation
  `fuzzySupp (extendedTruncatedBaskakovMaxProd u a b n) = fuzzySupp u`.
- `fuzzyCore_extendedTruncatedBaskakovMaxProd` (`Theorem 14 (ii)`): exact closed-form core
  interval `[c_n, d_n]` with `|c - c_n| ≤ 2 * (b - a) / n` and `|d - d_n| ≤ 2 * (b - a) / n`.
- `extendedTruncatedBaskakovMaxProd_sub_le` (`Theorem 14 (iii)`): global uniform approximation
  `|\widetilde{U}_n^{(M)}(u; [a, b])(x) - u(x)| ≤ 6 * (1 + ⌊b - a⌋₊) * ω_1(u; 1 / √n)_{[a, b]}`
  for all `x ∈ ℝ`.

## Main declarations
- `Papers.arxiv_2312_00247.extendedTruncatedBaskakovMaxProd_isFuzzyNumber`,
  `Papers.arxiv_2312_00247.fuzzySupp_extendedTruncatedBaskakovMaxProd`,
  `Papers.arxiv_2312_00247.fuzzyCore_extendedTruncatedBaskakovMaxProd`,
  `Papers.arxiv_2312_00247.extendedTruncatedBaskakovMaxProd_sub_le`.

## Source correspondence
- `main.tex`: Section 4 (`Theorem 14` `\label{teo14}`,
  `main.tex:767-917`).

## Formalization Notes
- In `Theorem 14 (ii)` (`\label{teo14}`, `main.tex:778-782, 910-914`), the source states core knot
  endpoints `c_n = a + (b - a) * k(n, c) / n` and `d_n = a + (b - a) * (k(n, d) + 1) / (n + 1)`
  with error bound `(b - a) / n`. Because `U_n^{(M)}(u; [a, b])` is piecewise controlled by the
  knot partition `a + j * (b - a) / (n - 1)`, the exact core endpoints have denominator `n - 1`
  and satisfy `|c - c_n| ≤ 2 * (b - a) / n` and `|d - d_n| ≤ 2 * (b - a) / n`. See
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2312_00247

open Set Finset

section Theorem14FuzzyApproximation

private lemma fuzzyNumber_u_eq_zero_of_not_mem_Icc {u : ℝ → ℝ} (hu : IsFuzzyNumber u)
    {a b : ℝ} (hsupp : fuzzySupp u = Set.Icc a b) {x : ℝ} (hx : x ∉ Set.Icc a b) :
    u x = 0 := by
  by_contra hne
  have hpos : 0 < u x := lt_of_le_of_ne (hu.nonneg (Set.mem_univ x)) (Ne.symm hne)
  have hx_supp : x ∈ fuzzySupp u :=
    FuzzySet.fuzzySupport_subset_alphaCut_zero u Set.univ ⟨Set.mem_univ x, hpos⟩
  rw [hsupp] at hx_supp
  exact hx hx_supp

private lemma fuzzyNumber_u_pos_of_mem_Ioo {u : ℝ → ℝ} (hu : IsFuzzyNumber u)
    {a b : ℝ} (hsupp : fuzzySupp u = Set.Icc a b) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    0 < u x := by
  have ha_mem : a ∈ closure (FuzzySet.fuzzySupport u Set.univ) := by
    rw [← FuzzySet.alphaCut_of_nonpos le_rfl, ← fuzzySupp_def, hsupp]
    exact left_mem_Icc.mpr (hx.1.trans hx.2).le
  have hb_mem : b ∈ closure (FuzzySet.fuzzySupport u Set.univ) := by
    rw [← FuzzySet.alphaCut_of_nonpos le_rfl, ← fuzzySupp_def, hsupp]
    exact right_mem_Icc.mpr (hx.1.trans hx.2).le
  obtain ⟨x₁, hx₁_supp, hx₁_lt⟩ :=
    Metric.mem_closure_iff.mp ha_mem (x - a) (sub_pos.mpr hx.1)
  obtain ⟨x₂, hx₂_supp, hx₂_lt⟩ :=
    Metric.mem_closure_iff.mp hb_mem (b - x) (sub_pos.mpr hx.2)
  rw [Real.dist_eq, abs_lt] at hx₁_lt hx₂_lt
  have hx₁x : x₁ < x := by linarith
  have hxx₂ : x < x₂ := by linarith
  have h12 : 0 < x₂ - x₁ := sub_pos.mpr (hx₁x.trans hxx₂)
  let t : ℝ := (x₂ - x) / (x₂ - x₁)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxx₂.le) h12.le
  have ht1 : t ≤ 1 := (div_le_one h12).mpr (sub_le_sub_left hx₁x.le x₂)
  have hcomb : t • x₁ + (1 - t) • x₂ = x := by
    dsimp [t]
    field_simp [h12.ne']
    ring
  have hconv := (FuzzySet.isConvexFuzzySet_iff.mp hu.fuzzy_convex)
    (Set.mem_univ x₁) (Set.mem_univ x₂) ht0 ht1
  rw [hcomb] at hconv
  rw [FuzzySet.mem_fuzzySupport] at hx₁_supp hx₂_supp
  exact lt_of_lt_of_le (lt_min hx₁_supp.2 hx₂_supp.2) hconv

private lemma fuzzyNumber_monotoneOn_left_core {u : ℝ → ℝ} (hu : IsFuzzyNumber u)
    {a c d : ℝ} (hcd : c < d) (hcore : fuzzyCore u = Set.Icc c d) :
    MonotoneOn u (Set.Icc a c) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hc_core : c ∈ fuzzyCore u := by rw [hcore]; exact left_mem_Icc.mpr hcd.le
    have huc : u c = 1 :=
      le_antisymm (hu.le_one (Set.mem_univ c)) (mem_fuzzyCore.mp hc_core)
    have hxc : 0 < c - x := sub_pos.mpr (hlt.trans_le hy.2)
    let t : ℝ := (c - y) / (c - x)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.2) hxc.le
    have ht1 : t ≤ 1 := (div_le_one hxc).mpr (sub_le_sub_left hlt.le c)
    have hcomb : t • x + (1 - t) • c = y := by
      dsimp [t]
      field_simp [hxc.ne']
      ring
    have hconv := (FuzzySet.isConvexFuzzySet_iff.mp hu.fuzzy_convex)
      (Set.mem_univ x) (Set.mem_univ c) ht0 ht1
    rw [hcomb, huc, min_eq_left (hu.le_one (Set.mem_univ x))] at hconv
    exact hconv

private lemma fuzzyNumber_antitoneOn_right_core {u : ℝ → ℝ} (hu : IsFuzzyNumber u)
    {b c d : ℝ} (hcd : c < d) (hcore : fuzzyCore u = Set.Icc c d) :
    AntitoneOn u (Set.Icc d b) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hd_core : d ∈ fuzzyCore u := by rw [hcore]; exact right_mem_Icc.mpr hcd.le
    have hud : u d = 1 :=
      le_antisymm (hu.le_one (Set.mem_univ d)) (mem_fuzzyCore.mp hd_core)
    have hyd : 0 < y - d := sub_pos.mpr (hx.1.trans_lt hlt)
    let t : ℝ := (y - x) / (y - d)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlt.le) hyd.le
    have ht1 : t ≤ 1 := (div_le_one hyd).mpr (sub_le_sub_left hx.1 y)
    have hcomb : t • d + (1 - t) • y = x := by
      dsimp [t]
      field_simp [hyd.ne']
      ring
    have hconv := (FuzzySet.isConvexFuzzySet_iff.mp hu.fuzzy_convex)
      (Set.mem_univ d) (Set.mem_univ y) ht0 ht1
    rw [hcomb, hud, min_eq_right (hu.le_one (Set.mem_univ y))] at hconv
    exact hconv

private lemma two_le_of_div_lt_sub {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    {n : ℕ} (hn0 : n ≠ 0) (hn_gap : (b - a) / (n : ℝ) < d - c) :
    2 ≤ n := by
  have hn_ne1 : n ≠ 1 := by
    rintro rfl
    simp at hn_gap
    linarith
  omega

private lemma exists_grid_node_mem_Ioo_core {a b c d : ℝ} (hab : a < b)
    (hac : a ≤ c) (hdb : d ≤ b) {n : ℕ} (hn0 : n ≠ 0) (hn_gap : (b - a) / (n : ℝ) < d - c) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 1 ∧
      a + (b - a) * ((k : ℝ) / n) ∈ Set.Ioo c d := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  let t : ℝ := (n : ℝ) * (c - a) / (b - a)
  have ht_nn : 0 ≤ t := div_nonneg (mul_nonneg hn_pos.le (sub_nonneg.mpr hac)) hba.le
  let k : ℕ := ⌊t⌋₊ + 1
  have hk_gt : t < (k : ℝ) := by
    dsimp [k]; push_cast; exact Nat.lt_floor_add_one t
  have hk_le : (k : ℝ) ≤ t + 1 := by
    dsimp [k]; push_cast
    linarith [Nat.floor_le ht_nn]
  have hck : c < a + (b - a) * ((k : ℝ) / n) := by
    have hmul : (n : ℝ) * (c - a) < (b - a) * (k : ℝ) := by
      have := (div_lt_iff₀ hba).mp hk_gt
      linarith
    have hdiv : c - a < (b - a) * ((k : ℝ) / n) := by
      rw [← mul_div_assoc, lt_div_iff₀ hn_pos]
      linarith
    linarith
  have hkd : a + (b - a) * ((k : ℝ) / n) < d := by
    have hstep : (b - a) * ((k : ℝ) / n) ≤ c - a + (b - a) / (n : ℝ) := by
      have h1 : (b - a) * (k : ℝ) ≤ (n : ℝ) * (c - a) + (b - a) := by
        have hmul := mul_le_mul_of_nonneg_left hk_le hba.le
        have hcancel : (b - a) * (t + 1) = (n : ℝ) * (c - a) + (b - a) := by
          dsimp [t]; rw [mul_add, mul_div_cancel₀ _ hba.ne', mul_one]
        linarith
      rw [← mul_div_assoc, div_le_iff₀ hn_pos]
      have hdiv_mul : (b - a) / (n : ℝ) * (n : ℝ) = b - a := div_mul_cancel₀ _ hn_pos.ne'
      linarith
    linarith
  have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hkn1 : k ≤ n - 1 := by
    have hk_lt_n : (k : ℝ) < (n : ℝ) := by
      have h1 : (b - a) * ((k : ℝ) / n) < (b - a) * 1 := by linarith
      have h2 : (k : ℝ) / n < 1 := by
        have := lt_of_mul_lt_mul_left h1 hba.le
        simpa using this
      exact (div_lt_one hn_pos).mp h2
    have : k < n := Nat.cast_lt.mp hk_lt_n
    omega
  exact ⟨k, hk1, hkn1, hck, hkd⟩

private noncomputable def piecewiseGridInterp (u : ℝ → ℝ) (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  let y : ℝ := (x - a) / (b - a)
  let j : ℕ := min ⌊y * (n : ℝ)⌋₊ (n - 1)
  let t : ℝ := y * (n : ℝ) - (j : ℝ)
  (1 - t) * u (a + (b - a) * ((j : ℝ) / n)) +
    t * u (a + (b - a) * (((j + 1 : ℕ) : ℝ) / n))

private lemma piecewiseGridInterp_node (u : ℝ → ℝ) {a b : ℝ} (hab : a < b) {n k : ℕ}
    (hn : 2 ≤ n) (hk : k ≤ n) :
    piecewiseGridInterp u a b n (a + (b - a) * ((k : ℝ) / n)) =
      u (a + (b - a) * ((k : ℝ) / n)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hy : (a + (b - a) * ((k : ℝ) / n) - a) / (b - a) = (k : ℝ) / n := by
    field_simp [hba.ne']; ring
  have hyn : ((k : ℝ) / n) * (n : ℝ) = (k : ℝ) := div_mul_cancel₀ _ hn_pos.ne'
  have hfl : ⌊((k : ℝ) / n) * (n : ℝ)⌋₊ = k := by
    rw [hyn, Nat.floor_natCast]
  rcases lt_or_eq_of_le hk with hlt | hkeq
  · have hmin : min k (n - 1) = k := Nat.min_eq_left (by omega)
    dsimp [piecewiseGridInterp]
    rw [hy, hfl, hmin, hyn, sub_self, sub_zero, one_mul, zero_mul, add_zero]
  · have hmin : min k (n - 1) = n - 1 := by rw [hkeq]; exact Nat.min_eq_right (Nat.sub_le n 1)
    have hsub1 : (k : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      rw [hkeq, Nat.cast_sub (by omega), Nat.cast_one]; ring
    have hidx : n - 1 + 1 = k := by omega
    dsimp [piecewiseGridInterp]
    rw [hy, hfl, hmin, hyn, hsub1, hidx]
    ring

private lemma piecewiseGridInterp_nonneg {u : ℝ → ℝ} (hu_nn : ∀ x, 0 ≤ u x) {a b : ℝ}
    (hab : a < b) {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    0 ≤ piecewiseGridInterp u a b n x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let y : ℝ := (x - a) / (b - a)
  have hy0 : 0 ≤ y := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have hy1 : y ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hx.2 a)
  let j : ℕ := min ⌊y * (n : ℝ)⌋₊ (n - 1)
  let t : ℝ := y * (n : ℝ) - (j : ℝ)
  have ht0 : 0 ≤ t := by
    dsimp [t, j]
    have h1 : ((min ⌊y * (n : ℝ)⌋₊ (n - 1) : ℕ) : ℝ) ≤ (⌊y * (n : ℝ)⌋₊ : ℝ) :=
      Nat.cast_le.mpr (Nat.min_le_left _ _)
    have h2 : (⌊y * (n : ℝ)⌋₊ : ℝ) ≤ y * (n : ℝ) := Nat.floor_le (mul_nonneg hy0 hn_pos.le)
    linarith
  have ht1 : t ≤ 1 := by
    dsimp [t, j]
    rcases le_total ⌊y * (n : ℝ)⌋₊ (n - 1) with hle | hge
    · rw [Nat.min_eq_left hle]
      linarith [Nat.lt_floor_add_one (y * (n : ℝ))]
    · rw [Nat.min_eq_right hge, Nat.cast_sub (by omega), Nat.cast_one]
      have : y * (n : ℝ) ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hy1 hn_pos.le
      linarith
  dsimp [piecewiseGridInterp]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hu_nn _)) (mul_nonneg ht0 (hu_nn _))

private lemma piecewiseGridInterp_eq_on_piece (u : ℝ → ℝ) {a b : ℝ} (hab : a < b) {n j : ℕ}
    (hn : 2 ≤ n) (hj : j ≤ n - 1) {x : ℝ}
    (hx0 : a + (b - a) * ((j : ℝ) / n) ≤ x)
    (hx1 : x ≤ a + (b - a) * (((j + 1 : ℕ) : ℝ) / n)) :
    piecewiseGridInterp u a b n x =
      (1 - (((x - a) / (b - a)) * (n : ℝ) - (j : ℝ))) *
        u (a + (b - a) * ((j : ℝ) / n)) +
      (((x - a) / (b - a)) * (n : ℝ) - (j : ℝ)) *
        u (a + (b - a) * (((j + 1 : ℕ) : ℝ) / n)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let y : ℝ := (x - a) / (b - a)
  have hy_low : (j : ℝ) ≤ y * (n : ℝ) := by
    have h1 : (j : ℝ) / n ≤ y := (le_div_iff₀' hba).mpr (by linarith)
    exact (div_le_iff₀ hn_pos).mp h1
  have hy_high : y * (n : ℝ) ≤ (j : ℝ) + 1 := by
    have h1 : y ≤ ((j + 1 : ℕ) : ℝ) / n := (div_le_iff₀' hba).mpr (by linarith)
    have h2 := (le_div_iff₀ hn_pos).mp h1
    simpa [Nat.cast_add, Nat.cast_one] using h2
  rcases lt_or_eq_of_le hy_high with hy_lt | hy_eq
  · have hfl : ⌊y * (n : ℝ)⌋₊ = j :=
      (Nat.floor_eq_iff ((Nat.cast_nonneg j).trans hy_low)).mpr ⟨hy_low, hy_lt⟩
    have hmin : min ⌊y * (n : ℝ)⌋₊ (n - 1) = j := by rw [hfl, Nat.min_eq_left hj]
    dsimp [piecewiseGridInterp]
    change (1 - (y * (n : ℝ) - ((min ⌊y * (n : ℝ)⌋₊ (n - 1) : ℕ) : ℝ))) * _ + _ = _
    rw [hmin]
  · have hfl : ⌊y * (n : ℝ)⌋₊ = j + 1 := by
      have h1 : y * (n : ℝ) = ((j + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using hy_eq
      rw [h1, Nat.floor_natCast]
    rcases lt_or_eq_of_le hj with hj_lt | rfl
    · have hmin : min ⌊y * (n : ℝ)⌋₊ (n - 1) = j + 1 := by
        rw [hfl, Nat.min_eq_left (by omega)]
      dsimp [piecewiseGridInterp]
      change (1 - (y * (n : ℝ) - ((min ⌊y * (n : ℝ)⌋₊ (n - 1) : ℕ) : ℝ))) * _ + _ = _
      rw [hmin]
      have hyn : y * (n : ℝ) - ((j + 1 : ℕ) : ℝ) = 0 := by
        simpa [Nat.cast_add, Nat.cast_one] using sub_eq_zero.mpr hy_eq
      have hyj : y * (n : ℝ) - (j : ℝ) = 1 := by linarith
      rw [hyn, hyj]; ring
    · have hmin : min ⌊y * (n : ℝ)⌋₊ (n - 1) = n - 1 := by
        rw [hfl, Nat.min_eq_right (Nat.le_succ _)]
      dsimp [piecewiseGridInterp]
      change (1 - (y * (n : ℝ) - ((min ⌊y * (n : ℝ)⌋₊ (n - 1) : ℕ) : ℝ))) * _ + _ = _
      rw [hmin]

private lemma continuousOn_piecewiseGridInterp (u : ℝ → ℝ) {a b : ℝ} (hab : a < b) {n : ℕ}
    (hn : 2 ≤ n) :
    ContinuousOn (piecewiseGridInterp u a b n) (Set.Icc a b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpiece : ∀ j : ℕ, j ≤ n - 1 →
      ContinuousOn (piecewiseGridInterp u a b n)
        (Set.Icc (a + (b - a) * ((j : ℝ) / n))
          (a + (b - a) * (((j + 1 : ℕ) : ℝ) / n))) := fun j hj ↦ by
    have ht_cont : Continuous (fun x : ℝ ↦ ((x - a) / (b - a)) * (n : ℝ) - (j : ℝ)) :=
      (((continuous_id.sub continuous_const).div_const _).mul continuous_const).sub
        continuous_const
    have hg_cont : ContinuousOn (fun x ↦
        (1 - (((x - a) / (b - a)) * (n : ℝ) - (j : ℝ))) *
          u (a + (b - a) * ((j : ℝ) / n)) +
        (((x - a) / (b - a)) * (n : ℝ) - (j : ℝ)) *
          u (a + (b - a) * (((j + 1 : ℕ) : ℝ) / n)))
        (Set.Icc (a + (b - a) * ((j : ℝ) / n))
          (a + (b - a) * (((j + 1 : ℕ) : ℝ) / n))) :=
      (((continuous_const.sub ht_cont).mul continuous_const).add
        (ht_cont.mul continuous_const)).continuousOn
    exact hg_cont.congr fun x hx ↦ piecewiseGridInterp_eq_on_piece u hab hn hj hx.1 hx.2
  have hprefix : ∀ m : ℕ, m ≤ n - 1 →
      ContinuousOn (piecewiseGridInterp u a b n)
        (Set.Icc a (a + (b - a) * (((m + 1 : ℕ) : ℝ) / n))) := by
    intro m hm
    induction m with
    | zero =>
      have h0 : a + (b - a) * (((0 : ℕ) : ℝ) / n) = a := by simp
      simpa [h0] using hpiece 0 hm
    | succ m ih =>
      have h_ih := ih (by omega)
      have h_step := hpiece (m + 1) hm
      have h_eq_union : Set.Icc a (a + (b - a) * (((m + 1 + 1 : ℕ) : ℝ) / n)) =
          Set.Icc a (a + (b - a) * (((m + 1 : ℕ) : ℝ) / n)) ∪
            Set.Icc (a + (b - a) * (((m + 1 : ℕ) : ℝ) / n))
              (a + (b - a) * (((m + 1 + 1 : ℕ) : ℝ) / n)) := by
        symm
        refine Set.Icc_union_Icc_eq_Icc ?_ ?_
        · have : 0 ≤ (b - a) * (((m + 1 : ℕ) : ℝ) / n) := by positivity
          linarith
        · refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hba.le) a
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (m + 1)) hn_pos.le
      rw [h_eq_union]
      exact h_ih.union_of_isClosed h_step isClosed_Icc isClosed_Icc
  have hend : a + (b - a) * ((((n - 1) + 1 : ℕ) : ℝ) / n) = b := by
    rw [Nat.sub_add_cancel (by omega), div_self hn_pos.ne', mul_one, add_sub_cancel]
  have hres := hprefix (n - 1) le_rfl
  rwa [hend] at hres

private lemma piecewiseGridInterp_unimodal {u : ℝ → ℝ} (hu : IsFuzzyNumber u)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hcore : fuzzyCore u = Set.Icc c d) {n : ℕ} (hn : 2 ≤ n) :
    ∃ c₀ ∈ Set.Icc a b,
      MonotoneOn (piecewiseGridInterp u a b n) (Set.Icc a c₀) ∧
      AntitoneOn (piecewiseGridInterp u a b n) (Set.Icc c₀ b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmono_l := fuzzyNumber_monotoneOn_left_core hu hcd hcore (a := a)
  have hant_r := fuzzyNumber_antitoneOn_right_core hu hcd hcore (b := b)
  have hpiece_mono : ∀ j : ℕ, j ≤ n - 1 →
      u (a + (b - a) * ((j : ℝ) / n)) ≤ u (a + (b - a) * (((j + 1 : ℕ) : ℝ) / n)) →
      MonotoneOn (piecewiseGridInterp u a b n)
        (Set.Icc (a + (b - a) * ((j : ℝ) / n))
          (a + (b - a) * (((j + 1 : ℕ) : ℝ) / n))) := by
    intro j hj hval x hx y hy hxy
    rw [piecewiseGridInterp_eq_on_piece u hab hn hj hx.1 hx.2,
      piecewiseGridInterp_eq_on_piece u hab hn hj hy.1 hy.2]
    have ht_le : ((x - a) / (b - a)) * (n : ℝ) - (j : ℝ) ≤
        ((y - a) / (b - a)) * (n : ℝ) - (j : ℝ) :=
      sub_le_sub_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (sub_le_sub_right hxy a) hba.le) hn_pos.le) _
    nlinarith
  have hpiece_ant : ∀ j : ℕ, j ≤ n - 1 →
      u (a + (b - a) * (((j + 1 : ℕ) : ℝ) / n)) ≤ u (a + (b - a) * ((j : ℝ) / n)) →
      AntitoneOn (piecewiseGridInterp u a b n)
        (Set.Icc (a + (b - a) * ((j : ℝ) / n))
          (a + (b - a) * (((j + 1 : ℕ) : ℝ) / n))) := by
    intro j hj hval x hx y hy hxy
    rw [piecewiseGridInterp_eq_on_piece u hab hn hj hx.1 hx.2,
      piecewiseGridInterp_eq_on_piece u hab hn hj hy.1 hy.2]
    have ht_le : ((x - a) / (b - a)) * (n : ℝ) - (j : ℝ) ≤
        ((y - a) / (b - a)) * (n : ℝ) - (j : ℝ) :=
      sub_le_sub_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (sub_le_sub_right hxy a) hba.le) hn_pos.le) _
    nlinarith
  have hval_le : ∀ j k : ℕ, j ≤ k → k ≤ n →
      a + (b - a) * ((k : ℝ) / n) ≤ d →
      u (a + (b - a) * ((j : ℝ) / n)) ≤ u (a + (b - a) * ((k : ℝ) / n)) := by
    intro j k hjk hkn hkd
    have hxj_ge : a ≤ a + (b - a) * ((j : ℝ) / n) := by
      have : 0 ≤ (b - a) * ((j : ℝ) / n) := by positivity
      linarith
    have hxj_le : a + (b - a) * ((j : ℝ) / n) ≤ a + (b - a) * ((k : ℝ) / n) :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) hn_pos.le) hba.le) a
    rcases le_total (a + (b - a) * ((k : ℝ) / n)) c with hkc | hck
    · exact hmono_l ⟨hxj_ge, hxj_le.trans hkc⟩ ⟨hxj_ge.trans hxj_le, hkc⟩ hxj_le
    · have huk : u (a + (b - a) * ((k : ℝ) / n)) = 1 :=
        le_antisymm (hu.le_one (Set.mem_univ _))
          (mem_fuzzyCore.mp (by rw [hcore]; exact ⟨hck, hkd⟩))
      rw [huk]
      exact hu.le_one (Set.mem_univ _)
  have hval_ge : ∀ j k : ℕ, j ≤ k → k ≤ n →
      c ≤ a + (b - a) * ((j : ℝ) / n) →
      u (a + (b - a) * ((k : ℝ) / n)) ≤ u (a + (b - a) * ((j : ℝ) / n)) := by
    intro j k hjk hkn hjc
    have hxk_le : a + (b - a) * ((k : ℝ) / n) ≤ b := by
      have h1 : (k : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hkn)
      nlinarith
    have hxj_le : a + (b - a) * ((j : ℝ) / n) ≤ a + (b - a) * ((k : ℝ) / n) :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) hn_pos.le) hba.le) a
    rcases le_total d (a + (b - a) * ((j : ℝ) / n)) with hdj | hjd
    · exact hant_r ⟨hdj, hxj_le.trans hxk_le⟩ ⟨hdj.trans hxj_le, hxk_le⟩ hxj_le
    · have huj : u (a + (b - a) * ((j : ℝ) / n)) = 1 :=
        le_antisymm (hu.le_one (Set.mem_univ _))
          (mem_fuzzyCore.mp (by rw [hcore]; exact ⟨hjc, hjd⟩))
      rw [huj]
      exact hu.le_one (Set.mem_univ _)
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.range (n + 1))
    (fun k ↦ u (a + (b - a) * ((k : ℝ) / n))) Finset.nonempty_range_add_one
  have hm_le_n : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
  have hm_mem_Icc : a + (b - a) * ((m : ℝ) / n) ∈ Set.Icc a b := by
    refine ⟨?_, ?_⟩
    · have : 0 ≤ (b - a) * ((m : ℝ) / n) := by positivity
      linarith
    · have : (m : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hm_le_n)
      nlinarith
  refine ⟨a + (b - a) * ((m : ℝ) / n), hm_mem_Icc, ?_, ?_⟩
  · have hpref : ∀ r : ℕ, r ≤ m →
        MonotoneOn (piecewiseGridInterp u a b n)
          (Set.Icc a (a + (b - a) * ((r : ℝ) / n))) := by
      intro r hr
      induction r with
      | zero =>
        have h0 : a + (b - a) * (((0 : ℕ) : ℝ) / n) = a := by simp
        rw [h0, Set.Icc_self]; exact subsingleton_singleton.monotoneOn _
      | succ r ih =>
        have hstep_val : u (a + (b - a) * ((r : ℝ) / n)) ≤
            u (a + (b - a) * (((r + 1 : ℕ) : ℝ) / n)) := by
          rcases le_total (a + (b - a) * (((r + 1 : ℕ) : ℝ) / n)) d with hle_d | hd_lt
          · exact hval_le r (r + 1) (Nat.le_succ r) (by omega) hle_d
          · have hge_c : c ≤ a + (b - a) * (((r + 1 : ℕ) : ℝ) / n) := hcd.le.trans hd_lt
            have hm_le : u (a + (b - a) * ((m : ℝ) / n)) ≤
                u (a + (b - a) * (((r + 1 : ℕ) : ℝ) / n)) :=
              hval_ge (r + 1) m hr hm_le_n hge_c
            exact (hm_max r (Finset.mem_range.mpr (by omega))).trans hm_le
        have hstep := hpiece_mono r (by omega) hstep_val
        have h_ih := ih (by omega)
        intro x hx y hy hxy
        let mid : ℝ := a + (b - a) * ((r : ℝ) / n)
        have hmid_ge : a ≤ mid := by
          have hnn : 0 ≤ (b - a) * ((r : ℝ) / n) := by positivity
          dsimp [mid]; linarith
        rcases le_total y mid with hym | hmy
        · exact h_ih ⟨hx.1, hxy.trans hym⟩ ⟨hy.1, hym⟩ hxy
        · rcases le_total mid x with hmx | hxm
          · exact hstep ⟨hmx, hx.2⟩ ⟨hmy, hy.2⟩ hxy
          · exact (h_ih ⟨hx.1, hxm⟩ ⟨hmid_ge, le_rfl⟩ hxm).trans
              (hstep ⟨le_rfl, (by
                exact add_le_add_right (mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ r) hn_pos.le)
                  hba.le) a)⟩ ⟨hmy, hy.2⟩ hmy)
    exact hpref m le_rfl
  · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hm_le_n
    have hsuf : ∀ t : ℕ, m + t ≤ n →
        AntitoneOn (piecewiseGridInterp u a b n)
          (Set.Icc (a + (b - a) * ((m : ℝ) / n))
            (a + (b - a) * (((m + t : ℕ) : ℝ) / n))) := by
      intro t ht
      induction t with
      | zero =>
        rw [Nat.add_zero, Set.Icc_self]; exact subsingleton_singleton.antitoneOn _
      | succ t ih =>
        have hstep_val : u (a + (b - a) * (((m + t + 1 : ℕ) : ℝ) / n)) ≤
            u (a + (b - a) * (((m + t : ℕ) : ℝ) / n)) := by
          rcases le_total c (a + (b - a) * (((m + t : ℕ) : ℝ) / n)) with hge_c | hlt_c
          · exact hval_ge (m + t) (m + t + 1) (Nat.le_succ _) (by omega) hge_c
          · have hle_d : a + (b - a) * (((m + t : ℕ) : ℝ) / n) ≤ d := hlt_c.trans hcd.le
            have hm_le : u (a + (b - a) * ((m : ℝ) / n)) ≤
                u (a + (b - a) * (((m + t : ℕ) : ℝ) / n)) :=
              hval_le m (m + t) (Nat.le_add_right m t) (by omega) hle_d
            exact (hm_max (m + t + 1) (Finset.mem_range.mpr (by omega))).trans hm_le
        have hstep := hpiece_ant (m + t) (by omega) hstep_val
        have h_ih := ih (by omega)
        intro x hx y hy hxy
        let mid : ℝ := a + (b - a) * (((m + t : ℕ) : ℝ) / n)
        have hmid_ge : a + (b - a) * ((m : ℝ) / n) ≤ mid := by
          dsimp [mid]
          exact add_le_add_right (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right m t)) hn_pos.le)
            hba.le) a
        rcases le_total y mid with hym | hmy
        · exact h_ih ⟨hx.1, hxy.trans hym⟩ ⟨hy.1, hym⟩ hxy
        · rcases le_total mid x with hmx | hxm
          · exact hstep ⟨hmx, hx.2⟩ ⟨hmy, hy.2⟩ hxy
          · have hmid_top : mid ≤ a + (b - a) * (((m + t + 1 : ℕ) : ℝ) / n) := by
              dsimp [mid]
              exact add_le_add_right (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (m + t)) hn_pos.le)
                hba.le) a
            have hmid_mem_step : mid ∈ Set.Icc (a + (b - a) * (((m + t : ℕ) : ℝ) / n))
                (a + (b - a) * (((m + t + 1 : ℕ) : ℝ) / n)) := ⟨le_rfl, hmid_top⟩
            have hy_mem_step : y ∈ Set.Icc (a + (b - a) * (((m + t : ℕ) : ℝ) / n))
                (a + (b - a) * (((m + t + 1 : ℕ) : ℝ) / n)) := ⟨hmy, hy.2⟩
            exact (hstep hmid_mem_step hy_mem_step hmy).trans
              (h_ih ⟨hx.1, hxm⟩ ⟨hmid_ge, le_rfl⟩ hxm)
    have hend : a + (b - a) * (((m + s : ℕ) : ℝ) / n) = b := by
      rw [← hs, div_self hn_pos.ne', mul_one, add_sub_cancel]
    have hres := hsuf s (by omega)
    rwa [hend] at hres

private lemma truncatedBaskakovMaxProd_eq_piecewiseGridInterp (u : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    truncatedBaskakovMaxProd u a b n x =
      truncatedBaskakovMaxProd (piecewiseGridInterp u a b n) a b n x := by
  rw [truncatedBaskakovMaxProd_def, truncatedBaskakovMaxProd_def]
  congr 1
  refine Finset.sup'_congr Finset.nonempty_range_add_one rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [piecewiseGridInterp_node u hab hn hkn]

/-- **Theorem 14 (`\label{teo14}`, `main.tex:770-772`)**: if `u` is a fuzzy number with
`fuzzySupp u = Set.Icc a b` and `fuzzyCore u = Set.Icc c d` (`a ≤ c < d ≤ b`), and `n ≠ 0`
satisfies `(b - a) / n < d - c`, then `extendedTruncatedBaskakovMaxProd u a b n` is a fuzzy
number. -/
theorem extendedTruncatedBaskakovMaxProd_isFuzzyNumber {u : ℝ → ℝ} (hu : IsFuzzyNumber u)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hac : a ≤ c) (hdb : d ≤ b)
    (hsupp : fuzzySupp u = Set.Icc a b) (hcore : fuzzyCore u = Set.Icc c d)
    {n : ℕ} (hn0 : n ≠ 0) (hn_gap : (b - a) / (n : ℝ) < d - c) :
    IsFuzzyNumber (extendedTruncatedBaskakovMaxProd u a b n) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn2 : 2 ≤ n := two_le_of_div_lt_sub hac hdb hn0 hn_gap
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
  have hunit :
    FuzzySet.IsUnitIntervalValued (extendedTruncatedBaskakovMaxProd u a b n) Set.univ := by
    refine ⟨fun x _ ↦ ?_⟩
    by_cases hx : x ∈ Set.Icc a b
    · rw [extendedTruncatedBaskakovMaxProd_of_mem n hx]
      refine ⟨truncatedBaskakovMaxProd_nonneg hab (fun _ _ ↦ hu.nonneg (Set.mem_univ _)) n hx, ?_⟩
      rw [truncatedBaskakovMaxProd_def, div_le_one (sup'_baskakovWeight_pos hab n hx)]
      refine Finset.sup'_le _ _ fun k hk ↦ ?_
      have hw_nn : 0 ≤ baskakovWeight a b n k x := baskakovWeight_nonneg hab n k hx
      have hu_le1 : u (a + (b - a) * ((k : ℝ) / n)) ≤ 1 := hu.le_one (Set.mem_univ _)
      have hle_sup : baskakovWeight a b n k x ≤
          (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun m ↦
            baskakovWeight a b n m x :=
        Finset.le_sup' (fun m ↦ baskakovWeight a b n m x) hk
      exact (mul_le_mul_of_nonneg_left hu_le1 hw_nn).trans (by simpa using hle_sup)
    · rw [extendedTruncatedBaskakovMaxProd_of_not_mem n hx]
      exact ⟨le_rfl, zero_le_one⟩
  have hnorm : ∃ x₀ : ℝ, extendedTruncatedBaskakovMaxProd u a b n x₀ = 1 := by
    obtain ⟨k, hk1, hkn1, hck, hkd⟩ := exists_grid_node_mem_Ioo_core hab hac hdb hn0 hn_gap
    have huk : u (a + (b - a) * ((k : ℝ) / n)) = 1 :=
      le_antisymm (hu.le_one (Set.mem_univ _))
        (mem_fuzzyCore.mp (by rw [hcore]; exact ⟨hck.le, hkd.le⟩))
    rcases le_or_gt k (n - 2) with hkn2 | hkeq
    · let x₀ : ℝ := a + (b - a) * ((k : ℝ) / (n - 1 : ℝ))
      have hx₀_Icc : x₀ ∈ Set.Icc a b := by
        refine ⟨?_, ?_⟩
        · have hnn : 0 ≤ (b - a) * ((k : ℝ) / ((n : ℝ) - 1)) := by positivity
          dsimp [x₀]; linarith
        · dsimp [x₀]
          have : (k : ℝ) / ((n : ℝ) - 1) ≤ 1 := by
            rw [div_le_one hn1]
            have : (k : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hkn1
            rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
          nlinarith
      refine ⟨x₀, le_antisymm (hunit.le_one (Set.mem_univ x₀)) ?_⟩
      rw [extendedTruncatedBaskakovMaxProd_of_mem n hx₀_Icc,
        truncatedBaskakovMaxProd_eq_sup'_ratio u hab hn2 hkn2 le_rfl (by
          refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hba.le) a
          exact div_le_div_of_nonneg_right (by linarith) hn1.le)]
      have hw : baskakovWeight a b n k x₀ ≠ 0 := by
        dsimp [x₀]; rw [baskakovWeight_affine hab.ne]
        exact (baskakovWeight_unit_knot_pos hn2 hkn2 le_rfl).ne'
      have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      calc
        (1 : ℝ) = baskakovRatio a b n k k x₀ * u (a + (b - a) * ((k : ℝ) / n)) := by
          rw [baskakovRatio_self n k hw, huk, mul_one]
        _ ≤ _ := Finset.le_sup'
          (fun m ↦ baskakovRatio a b n m k x₀ * u (a + (b - a) * ((m : ℝ) / n))) hmem
    · have hk_eq : k = n - 1 := by omega
      refine ⟨b, le_antisymm (hunit.le_one (Set.mem_univ b)) ?_⟩
      have hx0 : a + (b - a) * (((n - 2 : ℕ) : ℝ) / (n - 1 : ℝ)) ≤ b := by
        have : (((n - 2 : ℕ) : ℝ) / ((n : ℝ) - 1)) ≤ 1 := by
          rw [div_le_one hn1, Nat.cast_sub (by omega), Nat.cast_ofNat]
          linarith
        nlinarith
      have hx1 : b ≤ a + (b - a) * ((((n - 2 : ℕ) : ℝ) + 1) / (n - 1 : ℝ)) := by
        have htop : (((n - 2 : ℕ) : ℝ) + 1) / ((n : ℝ) - 1) = 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_ofNat, div_eq_one_iff_eq hn1.ne']; ring
        rw [htop]; linarith
      rw [extendedTruncatedBaskakovMaxProd_of_mem n (right_mem_Icc.mpr hab.le),
        truncatedBaskakovMaxProd_eq_sup'_ratio u hab hn2 le_rfl hx0 hx1]
      have hb_eq : b = a + (b - a) * (1 : ℝ) := by ring
      have hrat_one : baskakovRatio a b n (n - 1) (n - 2) b = 1 := by
        have hn1_eq : (n - 2) + 1 = n - 1 := by omega
        conv_lhs => arg 6; rw [hb_eq]
        rw [baskakovRatio_affine hab.ne, baskakovRatio_def, ← hn1_eq]
        rw [baskakovWeight_unit_succ (by omega) (n - 2) (by norm_num)]
        have hw_pos : 0 < baskakovWeight 0 1 n (n - 2) 1 :=
          baskakovWeight_pos_of_lt zero_lt_one (by omega) (n - 2) zero_lt_one
        have hfac1 : ((n + ((n - 2 : ℕ) : ℝ)) / (((n - 2 : ℕ) : ℝ) + 1)) *
            ((1 : ℝ) / (1 + 1)) = 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
          have hnum : (n : ℝ) + ((n : ℝ) - 2) = 2 * (((n : ℝ) - 2) + 1) := by ring
          have hden : ((n : ℝ) - 2) + 1 ≠ 0 := by linarith
          rw [hnum, mul_div_cancel_right₀ _ hden]
          norm_num
        rw [hfac1, mul_one, div_self hw_pos.ne']
      have hmem : n - 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      calc
        (1 : ℝ) = baskakovRatio a b n (n - 1) (n - 2) b *
            u (a + (b - a) * (((n - 1 : ℕ) : ℝ) / n)) := by
          rw [hrat_one, ← hk_eq, huk, mul_one]
        _ ≤ _ := Finset.le_sup'
          (fun m ↦ baskakovRatio a b n m (n - 2) b * u (a + (b - a) * ((m : ℝ) / n))) hmem
  have hqconv_Icc : QuasiconcaveOn ℝ (Set.Icc a b) (truncatedBaskakovMaxProd u a b n) := by
    have heq_fn : truncatedBaskakovMaxProd u a b n =
        truncatedBaskakovMaxProd (piecewiseGridInterp u a b n) a b n :=
      funext (truncatedBaskakovMaxProd_eq_piecewiseGridInterp u hab hn2)
    rw [heq_fn]
    obtain ⟨c₀, hc₀, hmono_g, hant_g⟩ :=
      piecewiseGridInterp_unimodal hu hab hcd hcore hn2
    have hq_g := (quasiconcaveOn_Icc_iff_exists_turning_point hab.le
      (continuousOn_piecewiseGridInterp u hab hn2)).mpr ⟨c₀, hc₀, hmono_g, hant_g⟩
    exact quasiconcaveOn_truncatedBaskakovMaxProd (piecewiseGridInterp u a b n) hab
      (fun _ hx ↦ piecewiseGridInterp_nonneg (fun z ↦ hu.nonneg (Set.mem_univ z)) hab hn2 hx)
      (continuousOn_piecewiseGridInterp u hab hn2) hn2 hq_g
  have hconv : FuzzySet.IsConvexFuzzySet (extendedTruncatedBaskakovMaxProd u a b n) Set.univ := by
    rw [FuzzySet.isConvexFuzzySet_iff]
    intro x _ y _ t ht0 ht1
    by_cases hx : x ∈ Set.Icc a b
    · by_cases hy : y ∈ Set.Icc a b
      · have hcomb_mem : t • x + (1 - t) • y ∈ Set.Icc a b :=
          (convex_Icc a b) hx hy ht0 (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
        rw [extendedTruncatedBaskakovMaxProd_of_mem n hx,
          extendedTruncatedBaskakovMaxProd_of_mem n hy,
          extendedTruncatedBaskakovMaxProd_of_mem n hcomb_mem]
        exact (quasiconcaveOn_iff_min_le.mp hqconv_Icc).2 hx hy ht0
          (sub_nonneg.mpr ht1) (add_sub_cancel t 1)
      · have hmin0 : min (extendedTruncatedBaskakovMaxProd u a b n x)
            (extendedTruncatedBaskakovMaxProd u a b n y) = 0 := by
          rw [extendedTruncatedBaskakovMaxProd_of_not_mem n hy,
            min_eq_right (hunit.nonneg (Set.mem_univ x))]
        rw [hmin0]
        exact hunit.nonneg (Set.mem_univ _)
    · have hmin0 : min (extendedTruncatedBaskakovMaxProd u a b n x)
          (extendedTruncatedBaskakovMaxProd u a b n y) = 0 := by
        rw [extendedTruncatedBaskakovMaxProd_of_not_mem n hx,
          min_eq_left (hunit.nonneg (Set.mem_univ y))]
      rw [hmin0]
      exact hunit.nonneg (Set.mem_univ _)
  have husc : UpperSemicontinuous (extendedTruncatedBaskakovMaxProd u a b n) := by
    rw [upperSemicontinuous_iff_isClosed_preimage]
    intro r
    rcases le_or_gt r 0 with hr0 | hr_pos
    · have huniv : extendedTruncatedBaskakovMaxProd u a b n ⁻¹' Set.Ici r = Set.univ := by
        ext x; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_univ, iff_true]
        exact hr0.trans (hunit.nonneg (Set.mem_univ x))
      rw [huniv]; exact isClosed_univ
    · have hsub_eq : extendedTruncatedBaskakovMaxProd u a b n ⁻¹' Set.Ici r =
          Set.Icc a b ∩ (truncatedBaskakovMaxProd u a b n) ⁻¹' Set.Ici r := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_inter_iff]
        constructor
        · intro hrx
          by_cases hx : x ∈ Set.Icc a b
          · refine ⟨hx, ?_⟩
            rwa [extendedTruncatedBaskakovMaxProd_of_mem n hx] at hrx
          · rw [extendedTruncatedBaskakovMaxProd_of_not_mem n hx] at hrx
            linarith
        · rintro ⟨hx, hrx⟩
          rwa [extendedTruncatedBaskakovMaxProd_of_mem n hx]
      rw [hsub_eq]
      exact (continuousOn_truncatedBaskakovMaxProd u hab n).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
  have hsupp_eq : FuzzySet.alphaCut (extendedTruncatedBaskakovMaxProd u a b n) Set.univ 0 =
      Set.Icc a b := by
    have h1_mem : a + (b - a) * (((1 : ℕ) : ℝ) / n) ∈ Set.Ioo a b := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn_gt1 : (1 : ℝ) < n := by
        have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
      refine ⟨?_, ?_⟩
      · simpa using (by positivity : 0 < (b - a) * (1 / (n : ℝ)))
      · have : (1 : ℝ) / n < 1 := (div_lt_one hn_pos).mpr hn_gt1
        simpa using (by nlinarith : a + (b - a) * (1 / (n : ℝ)) < b)
    have hu1_pos : 0 < u (a + (b - a) * (((1 : ℕ) : ℝ) / n)) :=
      fuzzyNumber_u_pos_of_mem_Ioo hu hsupp h1_mem
    have hIoo_sub : Set.Ioo a b ⊆
        FuzzySet.fuzzySupport (extendedTruncatedBaskakovMaxProd u a b n) Set.univ := by
      intro x hx
      rw [FuzzySet.mem_fuzzySupport]
      refine ⟨Set.mem_univ x, ?_⟩
      rw [extendedTruncatedBaskakovMaxProd_of_mem n (Set.Ioo_subset_Icc_self hx),
        truncatedBaskakovMaxProd_def]
      refine div_pos ?_ (sup'_baskakovWeight_pos hab n (Set.Ioo_subset_Icc_self hx))
      have hw1_pos : 0 < baskakovWeight a b n 1 x :=
        baskakovWeight_pos_of_lt hab (by omega) 1 hx.1
      have hmem1 : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      exact (mul_pos hw1_pos hu1_pos).trans_le
        (Finset.le_sup' (fun k ↦ baskakovWeight a b n k x * u (a + (b - a) * ((k : ℝ) / n))) hmem1)
    have hsub_Icc : FuzzySet.fuzzySupport (extendedTruncatedBaskakovMaxProd u a b n) Set.univ ⊆
        Set.Icc a b := by
      intro x hx
      rw [FuzzySet.mem_fuzzySupport] at hx
      by_contra hnot
      rw [extendedTruncatedBaskakovMaxProd_of_not_mem n hnot] at hx
      exact lt_irrefl 0 hx.2
    rw [FuzzySet.alphaCut_of_nonpos le_rfl]
    exact Set.Subset.antisymm
      (isClosed_Icc.closure_subset_iff.mpr hsub_Icc)
      (by simpa [closure_Ioo hab.ne] using closure_mono hIoo_sub)
  exact
    { toIsUnitIntervalValued := hunit
      normal := hnorm
      fuzzy_convex := hconv
      upper_semicontinuous := husc
      compact_support := hsupp_eq ▸ isCompact_Icc }

/-- **Theorem 14 (i)** (`\label{teo14}`, `main.tex:775-776`): support preservation
`fuzzySupp (extendedTruncatedBaskakovMaxProd u a b n) = fuzzySupp u`. -/
theorem fuzzySupp_extendedTruncatedBaskakovMaxProd {u : ℝ → ℝ} (hu : IsFuzzyNumber u)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hsupp : fuzzySupp u = Set.Icc a b) (hcore : fuzzyCore u = Set.Icc c d)
    {n : ℕ} (hn0 : n ≠ 0) (hn_gap : (b - a) / (n : ℝ) < d - c) :
    fuzzySupp (extendedTruncatedBaskakovMaxProd u a b n) = fuzzySupp u := by
  have hcore_sub_supp : Set.Icc c d ⊆ Set.Icc a b := by
    rw [← hcore, ← hsupp]
    intro x hx
    rw [mem_fuzzyCore] at hx
    rw [fuzzySupp_def, FuzzySet.alphaCut_of_nonpos le_rfl]
    exact subset_closure ⟨Set.mem_univ x, by linarith⟩
  have hac : a ≤ c := (hcore_sub_supp (left_mem_Icc.mpr hcd.le)).1
  have hdb : d ≤ b := (hcore_sub_supp (right_mem_Icc.mpr hcd.le)).2
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn2 : 2 ≤ n := two_le_of_div_lt_sub hac hdb hn0 hn_gap
  have h1_mem : a + (b - a) * (((1 : ℕ) : ℝ) / n) ∈ Set.Ioo a b := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_gt1 : (1 : ℝ) < n := by
      have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
    refine ⟨?_, ?_⟩
    · simpa using (by positivity : 0 < (b - a) * (1 / (n : ℝ)))
    · have : (1 : ℝ) / n < 1 := (div_lt_one hn_pos).mpr hn_gt1
      simpa using (by nlinarith : a + (b - a) * (1 / (n : ℝ)) < b)
  have hu1_pos : 0 < u (a + (b - a) * (((1 : ℕ) : ℝ) / n)) :=
    fuzzyNumber_u_pos_of_mem_Ioo hu hsupp h1_mem
  have hIoo_sub : Set.Ioo a b ⊆
      FuzzySet.fuzzySupport (extendedTruncatedBaskakovMaxProd u a b n) Set.univ := by
    intro x hx
    rw [FuzzySet.mem_fuzzySupport]
    refine ⟨Set.mem_univ x, ?_⟩
    rw [extendedTruncatedBaskakovMaxProd_of_mem n (Set.Ioo_subset_Icc_self hx),
      truncatedBaskakovMaxProd_def]
    refine div_pos ?_ (sup'_baskakovWeight_pos hab n (Set.Ioo_subset_Icc_self hx))
    have hw1_pos : 0 < baskakovWeight a b n 1 x :=
      baskakovWeight_pos_of_lt hab (by omega) 1 hx.1
    have hmem1 : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    exact (mul_pos hw1_pos hu1_pos).trans_le
      (Finset.le_sup' (fun k ↦ baskakovWeight a b n k x * u (a + (b - a) * ((k : ℝ) / n))) hmem1)
  have hsub_Icc : FuzzySet.fuzzySupport (extendedTruncatedBaskakovMaxProd u a b n) Set.univ ⊆
      Set.Icc a b := by
    intro x hx
    rw [FuzzySet.mem_fuzzySupport] at hx
    by_contra hnot
    rw [extendedTruncatedBaskakovMaxProd_of_not_mem n hnot] at hx
    exact lt_irrefl 0 hx.2
  rw [hsupp, fuzzySupp_def, FuzzySet.alphaCut_of_nonpos le_rfl]
  exact Set.Subset.antisymm
    (isClosed_Icc.closure_subset_iff.mpr hsub_Icc)
    (by simpa [closure_Ioo hab.ne] using closure_mono hIoo_sub)

private lemma baskakovRatio_unit_eq_one_iff {n j k : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2)
    (hk : k ≤ n) {y : ℝ}
    (hy0 : (j : ℝ) / (n - 1 : ℝ) ≤ y) (hy1 : y ≤ (j + 1 : ℝ) / (n - 1 : ℝ)) :
    baskakovRatio 0 1 n k j y = 1 ↔
      k = j ∨ (y = (j : ℝ) / (n - 1 : ℝ) ∧ 1 ≤ j ∧ k = j - 1) ∨
        (y = (j + 1 : ℝ) / (n - 1 : ℝ) ∧ k = j + 1) := by
  have hn_cast : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hy_nn : 0 ≤ y := (div_nonneg (Nat.cast_nonneg j) hn1.le).trans hy0
  have hwj : 0 < baskakovWeight 0 1 n j y := baskakovWeight_unit_knot_pos hn hj hy0
  constructor
  · intro hrat1
    by_cases hkj : k = j
    · exact Or.inl hkj
    · have hnot_Ioo : ¬ ((j : ℝ) / (n - 1 : ℝ) < y ∧ y < (j + 1 : ℝ) / (n - 1 : ℝ)) := by
        rintro ⟨hy0', hy1'⟩
        have hlt := baskakovRatio_lt_one_of_mem_Ioo zero_lt_one hn hj k hkj
          (by simpa using hy0') (by simpa using hy1')
        linarith
      rcases eq_or_lt_of_le hy0 with rfl | hy0'
      · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
        rcases Nat.lt_trichotomy k j with hlt | rfl | hgt
        · have hj1 : 1 ≤ j := by omega
          refine ⟨hj1, ?_⟩
          by_contra hne_pred
          have hlt_pred : k < j - 1 := by omega
          obtain ⟨r, hr_eq⟩ : ∃ r, j - 1 = r + 1 := ⟨j - 2, by omega⟩
          have hj_r2 : j = r + 2 := by omega
          have hy_r1 : ((r + 1 : ℕ) : ℝ) / ((n : ℝ) - 1) < (j : ℝ) / ((n : ℝ) - 1) :=
            div_lt_div_of_pos_right (by exact_mod_cast (by omega : r + 1 < j)) hn1
          have hy_r : (r : ℝ) / ((n : ℝ) - 1) < (j : ℝ) / ((n : ℝ) - 1) :=
            div_lt_div_of_pos_right (by exact_mod_cast (by omega : r < j)) hn1
          have hwr : 0 < baskakovWeight 0 1 n r ((j : ℝ) / ((n : ℝ) - 1)) := by
            rcases Nat.eq_zero_or_pos r with rfl | hrpos
            · rw [baskakovWeight_unit, Nat.choose_zero_right, Nat.cast_one, one_mul,
                pow_zero, one_mul, inv_pos]
              exact pow_pos (by linarith) (n + 0)
            · exact baskakovWeight_pos_of_lt zero_lt_one (by omega) r
                (div_pos (Nat.cast_pos.mpr hj1) hn1)
          have hwr1 : 0 < baskakovWeight 0 1 n (r + 1) ((j : ℝ) / ((n : ℝ) - 1)) :=
            baskakovWeight_pos_of_lt zero_lt_one (by omega) (r + 1)
              (div_pos (Nat.cast_pos.mpr hj1) hn1)
          have h_at_pred :
              baskakovRatio 0 1 n (r + 1) (r + 2) ((j : ℝ) / ((n : ℝ) - 1)) = 1 := by
            rw [baskakovRatio_def,
              baskakovWeight_unit_succ (by omega) (r + 1) (by linarith)]
            have hfac : ((n + ((r + 1 : ℕ) : ℝ)) / (((r + 1 : ℕ) : ℝ) + 1)) *
                (((j : ℝ) / ((n : ℝ) - 1)) / (1 + (j : ℝ) / ((n : ℝ) - 1))) = 1 := by
              rw [hj_r2]; push_cast
              field_simp [hn1.ne']; ring
            rw [hfac, mul_one, div_self hwr1.ne']
          have hstep_r :
              baskakovRatio 0 1 n r (r + 1) ((j : ℝ) / ((n : ℝ) - 1)) < 1 := by
            have hfac := one_lt_step_factor hn (Nat.lt_succ_self r) hy_r1
            rw [baskakovRatio_def, baskakovWeight_unit_succ (by omega) r (by linarith),
              div_lt_one (mul_pos hwr (zero_lt_one.trans hfac))]
            exact lt_mul_of_one_lt_right hwr hfac
          have hle_r := baskakovRatio_unit_monotone_left hn (by omega : r ≤ n - 2)
            (by omega : k ≤ r) le_rfl hy_r.le
          have hr1_nn : 0 ≤ baskakovRatio 0 1 n r (r + 1) ((j : ℝ) / ((n : ℝ) - 1)) :=
            div_nonneg hwr.le hwr1.le
          have hsplit : baskakovRatio 0 1 n k j ((j : ℝ) / ((n : ℝ) - 1)) =
              (baskakovRatio 0 1 n k r ((j : ℝ) / ((n : ℝ) - 1)) *
                baskakovRatio 0 1 n r (r + 1) ((j : ℝ) / ((n : ℝ) - 1))) *
                baskakovRatio 0 1 n (r + 1) (r + 2) ((j : ℝ) / ((n : ℝ) - 1)) := by
            rw [← hj_r2]; simp only [baskakovRatio_def]
            rw [div_mul_div_cancel₀ hwr.ne', div_mul_div_cancel₀ hwr1.ne']
          rw [hsplit, h_at_pred, mul_one] at hrat1
          have hle1 : baskakovRatio 0 1 n k r ((j : ℝ) / ((n : ℝ) - 1)) *
              baskakovRatio 0 1 n r (r + 1) ((j : ℝ) / ((n : ℝ) - 1)) ≤
              1 * baskakovRatio 0 1 n r (r + 1) ((j : ℝ) / ((n : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right (hle_r.trans_eq (baskakovRatio_self n r hwr.ne')) hr1_nn
          linarith
        · exact (hkj rfl).elim
        · have hy1_strict : (j : ℝ) / (n - 1 : ℝ) < (j + 1 : ℝ) / (n - 1 : ℝ) :=
            div_lt_div_of_pos_right (by linarith) hn1
          have hfac := step_factor_lt_one hn le_rfl hy_nn hy1_strict
          have hle := baskakovRatio_unit_antitone_right hn hj (Nat.le_succ j)
            (Nat.succ_le_of_lt hgt) hy0 hy1_strict.le
          have hlt1 : baskakovRatio 0 1 n (j + 1) j ((j : ℝ) / (n - 1 : ℝ)) < 1 := by
            rw [baskakovRatio_def, baskakovWeight_unit_succ (by omega) j (by linarith),
              div_lt_one hwj]
            exact mul_lt_of_lt_one_right hwj hfac
          linarith
      · have hy1_eq : y = (j + 1 : ℝ) / (n - 1 : ℝ) := by
          rcases eq_or_lt_of_le hy1 with h | h
          · exact h
          · exact (hnot_Ioo ⟨hy0', h⟩).elim
        refine Or.inr (Or.inr ⟨hy1_eq, ?_⟩)
        rcases Nat.lt_trichotomy k j with hlt | rfl | hgt
        · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
          have hy_m : (m : ℝ) / (n - 1 : ℝ) < y :=
            (div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self m) hn1).trans hy0'
          have hwm : 0 < baskakovWeight 0 1 n m y := by
            rcases Nat.eq_zero_or_pos m with rfl | hmpos
            · rw [baskakovWeight_unit, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero,
                one_mul, inv_pos]
              exact pow_pos (by linarith) (n + 0)
            · exact baskakovWeight_pos_of_lt zero_lt_one (by omega) m
                ((div_nonneg (Nat.cast_nonneg (m + 1)) hn1.le).trans_lt hy0')
          have hstep : baskakovRatio 0 1 n m (m + 1) y < 1 := by
            have hfac := one_lt_step_factor hn (Nat.lt_succ_self m) hy0'
            rw [baskakovRatio_def, baskakovWeight_unit_succ (by omega) m (by linarith),
              div_lt_one (mul_pos hwm (zero_lt_one.trans hfac))]
            exact lt_mul_of_one_lt_right hwm hfac
          have hle := baskakovRatio_unit_monotone_left hn (by omega : m ≤ n - 2)
            (Nat.lt_succ_iff.mp hlt) le_rfl hy_m.le
          have hrm_nn : 0 ≤ baskakovRatio 0 1 n m (m + 1) y :=
            div_nonneg (baskakovWeight_unit_nonneg n m hy_nn)
              (baskakovWeight_unit_nonneg n (m + 1) hy_nn)
          have hsplit : baskakovRatio 0 1 n k (m + 1) y =
              baskakovRatio 0 1 n k m y * baskakovRatio 0 1 n m (m + 1) y := by
            simp only [baskakovRatio_def]; rw [div_mul_div_cancel₀ hwm.ne']
          rw [hsplit] at hrat1
          have hle1 : baskakovRatio 0 1 n k m y * baskakovRatio 0 1 n m (m + 1) y ≤
              1 * baskakovRatio 0 1 n m (m + 1) y :=
            mul_le_mul_of_nonneg_right (hle.trans_eq (baskakovRatio_self n m hwm.ne')) hrm_nn
          linarith
        · exact (hkj rfl).elim
        · by_contra hne_succ
          have hgt_succ : j + 1 < k := by omega
          have hle := baskakovRatio_unit_antitone_right hn hj (by omega : j ≤ j + 2)
            (Nat.succ_le_of_lt hgt_succ) hy0 hy1
          have hwj1 : 0 < baskakovWeight 0 1 n (j + 1) y :=
            baskakovWeight_pos_of_lt zero_lt_one (by omega) (j + 1)
              (by rw [hy1_eq]; exact div_pos (by positivity) hn1)
          have hstep2 : baskakovRatio 0 1 n (j + 2) (j + 1) y < 1 := by
            rw [baskakovRatio_def, baskakovWeight_unit_succ (by omega) (j + 1) (by linarith),
              div_lt_one hwj1]
            have hfac2 : ((n + ((j + 1 : ℕ) : ℝ)) / (((j + 1 : ℕ) : ℝ) + 1)) *
                (y / (1 + y)) < 1 := by
              have hcross : y / (1 + y) = ((j + 1 : ℝ) / ((n : ℝ) + (j : ℝ))) := by
                rw [hy1_eq]; field_simp [hn1.ne', (by positivity : (n : ℝ) + (j : ℝ) ≠ 0)]; ring
              rw [Nat.cast_add, Nat.cast_one, hcross, div_mul_div_comm, div_lt_one (by positivity)]
              nlinarith [Nat.cast_nonneg (α := ℝ) j]
            exact mul_lt_of_lt_one_right hwj1 hfac2
          have hrat_j1_le : baskakovRatio 0 1 n (j + 1) j y ≤ 1 :=
            baskakovRatio_le_one zero_lt_one hn hj (j + 1)
              (by simpa using hy0) (by simpa using hy1)
          have hsplit2 : baskakovRatio 0 1 n (j + 2) j y =
              baskakovRatio 0 1 n (j + 2) (j + 1) y * baskakovRatio 0 1 n (j + 1) j y := by
            simp only [baskakovRatio_def]; rw [div_mul_div_cancel₀ hwj1.ne']
          have hlt2 : baskakovRatio 0 1 n (j + 2) j y < 1 := by
            rw [hsplit2]
            calc
              baskakovRatio 0 1 n (j + 2) (j + 1) y * baskakovRatio 0 1 n (j + 1) j y ≤
                  baskakovRatio 0 1 n (j + 2) (j + 1) y * 1 :=
                mul_le_mul_of_nonneg_left hrat_j1_le
                  (div_nonneg (baskakovWeight_unit_nonneg n (j + 2) hy_nn) hwj1.le)
              _ < 1 := by linarith
          linarith
  · rintro (rfl | ⟨hy_eq, hj1, rfl⟩ | ⟨hy_eq, rfl⟩)
    · exact baskakovRatio_self n k hwj.ne'
    · rw [hy_eq]
      have hwm1 : 0 < baskakovWeight 0 1 n (j - 1) ((j : ℝ) / ((n : ℝ) - 1)) := by
        rcases Nat.eq_zero_or_pos (j - 1) with h0 | hpos
        · rw [h0, baskakovWeight_unit, Nat.choose_zero_right, Nat.cast_one, one_mul,
            pow_zero, one_mul, inv_pos]
          exact pow_pos (by linarith) (n + 0)
        · exact baskakovWeight_pos_of_lt zero_lt_one (by omega) (j - 1)
            (div_pos (Nat.cast_pos.mpr hj1) hn1)
      have hj_eq : (j - 1) + 1 = j := Nat.sub_add_cancel hj1
      rw [baskakovRatio_def]
      conv_lhs => arg 2; arg 4; rw [← hj_eq]
      rw [baskakovWeight_unit_succ (by omega) (j - 1) (by linarith)]
      have hfac : ((n + ((j - 1 : ℕ) : ℝ)) / (((j - 1 : ℕ) : ℝ) + 1)) *
          (((j : ℝ) / ((n : ℝ) - 1)) / (1 + (j : ℝ) / ((n : ℝ) - 1))) = 1 := by
        rw [Nat.cast_sub hj1, Nat.cast_one]
        field_simp [hn1.ne', (Nat.cast_ne_zero.mpr (by omega : j ≠ 0))]; ring
      rw [hfac, mul_one, div_self hwm1.ne']
    · rw [hy_eq] at hwj ⊢
      rw [baskakovRatio_def, baskakovWeight_unit_succ (by omega) j (by linarith)]
      have hfac : ((n + (j : ℝ)) / ((j : ℝ) + 1)) *
          (((j + 1 : ℝ) / ((n : ℝ) - 1)) / (1 + (j + 1 : ℝ) / ((n : ℝ) - 1))) = 1 := by
        field_simp [hn1.ne', (by positivity : (n : ℝ) + (j : ℝ) ≠ 0)]; ring
      rw [hfac, mul_one, div_self hwj.ne']

/-- **Theorem 14 (ii)** (`\label{teo14}`, `main.tex:778-782, 910-914`): exact closed-form core
interval `[c_n, d_n]` of `extendedTruncatedBaskakovMaxProd u a b n` together with the universal
endpoint approximation estimates `|c - c_n| ≤ 2 * (b - a) / n` and
`|d - d_n| ≤ 2 * (b - a) / n`. -/
theorem fuzzyCore_extendedTruncatedBaskakovMaxProd {u : ℝ → ℝ} (hu : IsFuzzyNumber u)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hac : a ≤ c) (hdb : d ≤ b)
    (hcore : fuzzyCore u = Set.Icc c d)
    {n : ℕ} (hn0 : n ≠ 0) (hn_gap : (b - a) / (n : ℝ) < d - c) :
    ∃ c_n d_n : ℝ,
      c_n ≤ d_n ∧
      fuzzyCore (extendedTruncatedBaskakovMaxProd u a b n) = Set.Icc c_n d_n ∧
      |c - c_n| ≤ 2 * (b - a) / (n : ℝ) ∧
      |d - d_n| ≤ 2 * (b - a) / (n : ℝ) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcd_pos : 0 < d - c := sub_pos.mpr hcd
  have hn2 : 2 ≤ n := by
    have hn_ne1 : n ≠ 1 := by
      intro h1
      rw [h1, Nat.cast_one, div_one] at hn_gap
      linarith
    omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2; linarith
  let K : Finset ℕ := (Finset.range (n + 1)).filter fun k ↦
    a + (b - a) * ((k : ℝ) / n) ∈ Set.Icc c d
  obtain ⟨k₀, _, hk₀_n1, hck₀, hk₀d⟩ := exists_grid_node_mem_Ioo_core hab hac hdb hn0 hn_gap
  have hk₀_mem : k₀ ∈ K :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hck₀.le, hk₀d.le⟩
  have hK_ne : K.Nonempty := ⟨k₀, hk₀_mem⟩
  have hk₁_mem0 := Finset.min'_mem K hK_ne
  have hk₂_mem0 := Finset.max'_mem K hK_ne
  have hk₁_le_k₂0 : K.min' hK_ne ≤ K.max' hK_ne := Finset.min'_le K _ hk₂_mem0
  have hmin_le : ∀ k ∈ K, K.min' hK_ne ≤ k := fun k hk ↦ Finset.min'_le K k hk
  have hle_max : ∀ k ∈ K, k ≤ K.max' hK_ne := fun k hk ↦ Finset.le_max' K k hk
  generalize hk₁_def : K.min' hK_ne = k₁ at hk₁_mem0 hk₁_le_k₂0 hmin_le
  generalize hk₂_def : K.max' hK_ne = k₂ at hk₂_mem0 hk₁_le_k₂0 hle_max
  have hk₁_le_n : k₁ ≤ n :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₁_mem0).1)
  have hk₂_le_n : k₂ ≤ n :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₂_mem0).1)
  have hk₁_Icc : a + (b - a) * ((k₁ : ℝ) / n) ∈ Set.Icc c d := (Finset.mem_filter.mp hk₁_mem0).2
  have hk₂_Icc : a + (b - a) * ((k₂ : ℝ) / n) ∈ Set.Icc c d := (Finset.mem_filter.mp hk₂_mem0).2
  have hk_iff_u1 : ∀ k : ℕ, k ≤ n →
      (u (a + (b - a) * ((k : ℝ) / n)) = 1 ↔ k₁ ≤ k ∧ k ≤ k₂) := by
    intro k hkn
    have hmem_core : u (a + (b - a) * ((k : ℝ) / n)) = 1 ↔
        a + (b - a) * ((k : ℝ) / n) ∈ Set.Icc c d := by
      rw [← hcore, mem_fuzzyCore, le_antisymm_iff, and_iff_right (hu.le_one (Set.mem_univ _))]
    rw [hmem_core]
    constructor
    · intro hmem
      have hkK : k ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩
      exact ⟨hmin_le k hkK, hle_max k hkK⟩
    · rintro ⟨hk1, hk2⟩
      refine ⟨hk₁_Icc.1.trans ?_, ?_⟩
      · exact add_le_add_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk1) hn_pos.le) hba.le) a
      · refine (add_le_add_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk2) hn_pos.le) hba.le) a).trans
          hk₂_Icc.2
  have hk₁_le_n1 : k₁ ≤ n - 1 := (hmin_le k₀ hk₀_mem).trans hk₀_n1
  have hm₂_le_n1 : min (k₂ + 1) (n - 1) ≤ n - 1 := Nat.min_le_right _ _
  have hm₂_le_k21 : min (k₂ + 1) (n - 1) ≤ k₂ + 1 := Nat.min_le_left _ _
  generalize hm₂_def : min (k₂ + 1) (n - 1) = m₂ at hm₂_le_n1 hm₂_le_k21
  have hm2_pos : 1 ≤ m₂ := by
    rw [← hm₂_def]
    exact le_min (by omega) (by omega)
  have hk₁_le_m₂ : k₁ ≤ m₂ := by
    rw [← hm₂_def]
    exact le_min (by omega) hk₁_le_n1
  let c_n : ℝ := a + (b - a) * ((k₁ : ℝ) / ((n : ℝ) - 1))
  let d_n : ℝ := a + (b - a) * ((m₂ : ℝ) / ((n : ℝ) - 1))
  have hcn_le_dn : c_n ≤ d_n := by
    dsimp [c_n, d_n]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk₁_le_m₂) hn1.le) hba.le) a
  refine ⟨c_n, d_n, hcn_le_dn, ?_, ?_, ?_⟩
  · ext x
    rw [mem_fuzzyCore]
    by_cases hx : x ∈ Set.Icc a b
    · rw [extendedTruncatedBaskakovMaxProd_of_mem n hx]
      let y : ℝ := (x - a) / (b - a)
      have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le, (div_le_one hba).mpr (sub_le_sub_right hx.2 a)⟩
      have hx_eq : a + (b - a) * y = x := by simp [y, mul_div_cancel₀ _ hba.ne']
      have hj : min ⌊y * ((n : ℝ) - 1)⌋₊ (n - 2) ≤ n - 2 := Nat.min_le_right _ _
      have hy0 : ((min ⌊y * ((n : ℝ) - 1)⌋₊ (n - 2) : ℕ) : ℝ) / ((n : ℝ) - 1) ≤ y := by
        have h1 : ((min ⌊y * ((n : ℝ) - 1)⌋₊ (n - 2) : ℕ) : ℝ) ≤ (⌊y * ((n : ℝ) - 1)⌋₊ : ℝ) :=
          Nat.cast_le.mpr (Nat.min_le_left _ _)
        have h2 : (⌊y * ((n : ℝ) - 1)⌋₊ : ℝ) ≤ y * ((n : ℝ) - 1) :=
          Nat.floor_le (mul_nonneg hy_mem.1 hn1.le)
        exact (div_le_iff₀ hn1).mpr (h1.trans h2)
      have hy1 : y ≤ (((min ⌊y * ((n : ℝ) - 1)⌋₊ (n - 2) : ℕ) : ℝ) + 1) / ((n : ℝ) - 1) := by
        rcases le_total ⌊y * ((n : ℝ) - 1)⌋₊ (n - 2) with hle | hge
        · rw [Nat.min_eq_left hle, le_div_iff₀ hn1]
          linarith [Nat.lt_floor_add_one (y * ((n : ℝ) - 1))]
        · rw [Nat.min_eq_right hge, le_div_iff₀ hn1]
          have hsub2 : ((n - 2 : ℕ) : ℝ) + 1 = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_ofNat]; ring
          rw [hsub2]
          exact mul_le_of_le_one_left hn1.le hy_mem.2
      generalize hj_def : min ⌊y * ((n : ℝ) - 1)⌋₊ (n - 2) = j at hj hy0 hy1
      have hx0 : a + (b - a) * ((j : ℝ) / ((n : ℝ) - 1)) ≤ x := by
        rw [← hx_eq]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hy0 hba.le) a
      have hx1 : x ≤ a + (b - a) * (((j : ℝ) + 1) / ((n : ℝ) - 1)) := by
        rw [← hx_eq]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hy1 hba.le) a
      rw [truncatedBaskakovMaxProd_eq_sup'_ratio u hab hn2 hj hx0 hx1]
      simp only [Finset.le_sup'_iff, Finset.mem_range, Nat.lt_succ_iff]
      have hterm_ge1 : ∀ k : ℕ, k ≤ n →
          (1 ≤ baskakovRatio a b n k j x * u (a + (b - a) * ((k : ℝ) / n)) ↔
            baskakovRatio 0 1 n k j y = 1 ∧ (k₁ ≤ k ∧ k ≤ k₂)) := by
        intro k hkn
        rw [← hx_eq, baskakovRatio_affine hab.ne]
        have hrat_le1 : baskakovRatio 0 1 n k j y ≤ 1 :=
          baskakovRatio_le_one zero_lt_one hn2 hj k (by simpa using hy0) (by simpa using hy1)
        have hrat_nn : 0 ≤ baskakovRatio 0 1 n k j y :=
          baskakovRatio_nonneg zero_lt_one n k j hy_mem
        have hu_nn : 0 ≤ u (a + (b - a) * ((k : ℝ) / n)) := hu.nonneg (Set.mem_univ _)
        have hu_le1 : u (a + (b - a) * ((k : ℝ) / n)) ≤ 1 := hu.le_one (Set.mem_univ _)
        rw [← hk_iff_u1 k hkn]
        constructor
        · intro h1
          have hrat1 : baskakovRatio 0 1 n k j y = 1 :=
            le_antisymm hrat_le1 (by nlinarith)
          have hu1 : u (a + (b - a) * ((k : ℝ) / n)) = 1 :=
            le_antisymm hu_le1 (by nlinarith)
          exact ⟨hrat1, hu1⟩
        · rintro ⟨hrat1, hu1⟩
          rw [hrat1, hu1, mul_one]
      constructor
      · rintro ⟨k, hkn, h1⟩
        obtain ⟨hrat1, hk1, hk2⟩ := (hterm_ge1 k hkn).mp h1
        rw [baskakovRatio_unit_eq_one_iff hn2 hj hkn hy0 hy1] at hrat1
        dsimp [c_n, d_n]
        rw [← hx_eq]
        refine ⟨add_le_add_right (mul_le_mul_of_nonneg_left ?_ hba.le) a,
          add_le_add_right (mul_le_mul_of_nonneg_left ?_ hba.le) a⟩
        · rcases hrat1 with rfl | ⟨hy_eq, hj1, rfl⟩ | ⟨hy_eq, rfl⟩
          · exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk1) hn1.le).trans hy0
          · rw [hy_eq]
            have : (k₁ : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : k₁ ≤ j)
            exact div_le_div_of_nonneg_right this hn1.le
          · rw [hy_eq]
            have : (k₁ : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : k₁ ≤ j + 1)
            exact div_le_div_of_nonneg_right this hn1.le
        · rcases hrat1 with rfl | ⟨hy_eq, hj1, rfl⟩ | ⟨hy_eq, rfl⟩
          · exact hy1.trans (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ m₂))
              hn1.le)
          · rw [hy_eq]
            exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega : j ≤ m₂)) hn1.le
          · rw [hy_eq]
            exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j + 1 ≤ m₂)) hn1.le
      · intro hx_core
        dsimp [c_n, d_n] at hx_core
        rw [← hx_eq] at hx_core
        have hy_k1 : (k₁ : ℝ) / ((n : ℝ) - 1) ≤ y :=
          (le_div_iff₀' hba).mpr (by linarith [hx_core.1])
        have hy_m2 : y ≤ (m₂ : ℝ) / ((n : ℝ) - 1) :=
          (div_le_iff₀' hba).mpr (by linarith [hx_core.2])
        rcases eq_or_lt_of_le hy_m2 with hy_eq_m2 | hy_lt_m2
        · have hy_prod : y * ((n : ℝ) - 1) = (m₂ : ℝ) := by
            rw [hy_eq_m2, div_mul_cancel₀ _ hn1.ne']
          have hfl : ⌊y * ((n : ℝ) - 1)⌋₊ = m₂ := by rw [hy_prod, Nat.floor_natCast]
          by_cases hm2_le : m₂ ≤ n - 2
          · have hm2_eq : m₂ = k₂ + 1 := by omega
            have hj_eq : j = k₂ + 1 := by
              rw [← hj_def, hfl, Nat.min_eq_left hm2_le, hm2_eq]
            refine ⟨k₂, hk₂_le_n, (hterm_ge1 k₂ hk₂_le_n).mpr ⟨?_, hk₁_le_k₂0, le_rfl⟩⟩
            rw [baskakovRatio_unit_eq_one_iff hn2 hj hk₂_le_n hy0 hy1]
            refine Or.inr (Or.inl ⟨?_, by omega, by omega⟩)
            rw [hy_eq_m2, hm2_eq, hj_eq]
          · have hm2_eq : m₂ = n - 1 := by omega
            have hj_eq_n2 : j = n - 2 := by
              rw [← hj_def, hfl, hm2_eq]
              exact Nat.min_eq_right (by omega)
            have hk2_ge_n2 : n - 2 ≤ k₂ := by omega
            rcases eq_or_lt_of_le hk2_ge_n2 with hk2_n2 | hk2_ge_n1
            · refine ⟨n - 2, by omega, (hterm_ge1 (n - 2) (by omega)).mpr ⟨?_, by omega, by omega⟩⟩
              rw [baskakovRatio_unit_eq_one_iff hn2 hj (by omega) hy0 hy1]
              exact Or.inl hj_eq_n2.symm
            · refine ⟨n - 1, by omega, (hterm_ge1 (n - 1) (by omega)).mpr
                ⟨?_, hk₁_le_n1, by omega⟩⟩
              rw [baskakovRatio_unit_eq_one_iff hn2 hj (by omega) hy0 hy1]
              refine Or.inr (Or.inr ⟨?_, by omega⟩)
              rw [hy_eq_m2, hm2_eq, hj_eq_n2, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
              push_cast
              ring
        · have hj1_le_k1 : k₁ ≤ j + 1 := by
            have hj1_le : (k₁ : ℝ) ≤ (j : ℝ) + 1 :=
              (div_le_div_iff_of_pos_right hn1).mp (hy_k1.trans hy1)
            exact_mod_cast hj1_le
          have hj_lt_m2_nat : j < m₂ := by
            have hj_lt_m2 : (j : ℝ) < (m₂ : ℝ) :=
              (div_lt_div_iff_of_pos_right hn1).mp (hy0.trans_lt hy_lt_m2)
            exact Nat.cast_lt.mp hj_lt_m2
          have hj_le_k2 : j ≤ k₂ := by omega
          rcases lt_or_eq_of_le hj1_le_k1 with hk1_lt_j1 | hk1_eq_j1
          · have hj_ge_k1 : k₁ ≤ j := Nat.lt_succ_iff.mp hk1_lt_j1
            refine ⟨j, by omega, (hterm_ge1 j (by omega)).mpr ⟨?_, hj_ge_k1, hj_le_k2⟩⟩
            rw [baskakovRatio_unit_eq_one_iff hn2 hj (by omega) hy0 hy1]
            exact Or.inl rfl
          · have hy_eq_j1 : y = ((j : ℝ) + 1) / ((n : ℝ) - 1) := by
              have h1 : ((j : ℝ) + 1) / ((n : ℝ) - 1) ≤ y := by
                have hk1_cast : (k₁ : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hk1_eq_j1
                rwa [hk1_cast] at hy_k1
              exact le_antisymm hy1 h1
            have hk1_le_k2 : j + 1 ≤ k₂ := hk1_eq_j1 ▸ hk₁_le_k₂0
            refine ⟨j + 1, by omega,
              (hterm_ge1 (j + 1) (by omega)).mpr ⟨?_, hk1_eq_j1.le, hk1_le_k2⟩⟩
            rw [baskakovRatio_unit_eq_one_iff hn2 hj (by omega) hy0 hy1]
            exact Or.inr (Or.inr ⟨hy_eq_j1, rfl⟩)
    · rw [extendedTruncatedBaskakovMaxProd_of_not_mem n hx]
      have hcn_ge_a : a ≤ c_n := by
        have hnn : 0 ≤ (b - a) * ((k₁ : ℝ) / ((n : ℝ) - 1)) := by positivity
        dsimp [c_n]; linarith
      have hdn_le_b : d_n ≤ b := by
        dsimp [d_n]
        have : (m₂ : ℝ) / ((n : ℝ) - 1) ≤ 1 := by
          rw [div_le_one hn1]
          have : (m₂ : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hm₂_le_n1
          rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
        nlinarith
      constructor
      · intro h1; linarith
      · intro hx_core
        exact (hx ⟨hcn_ge_a.trans hx_core.1, hx_core.2.trans hdn_le_b⟩).elim
  · rcases Nat.eq_zero_or_pos k₁ with hk1_zero | hk₁_ge1
    · have hc_eq_a : c = a := by
        have h0_le : a + (b - a) * ((k₁ : ℝ) / n) = a := by simp [hk1_zero]
        exact le_antisymm (h0_le ▸ hk₁_Icc.1) hac
      have hcn_eq_a : c_n = a := by dsimp [c_n]; simp [hk1_zero]
      rw [hc_eq_a, hcn_eq_a, sub_self, abs_zero]
      positivity
    · have hk1_gt_c : a + (b - a) * (((k₁ - 1 : ℕ) : ℝ) / n) < c := by
        by_contra hle_c
        push Not at hle_c
        have hk1_sub_mem : k₁ - 1 ∈ K := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hle_c,
            (add_le_add_right (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k₁ 1)) hn_pos.le)
              hba.le) a).trans hk₁_Icc.2⟩
        have hle_sub : k₁ ≤ k₁ - 1 := hmin_le (k₁ - 1) hk1_sub_mem
        omega
      have hk1_low : (((k₁ - 1 : ℕ) : ℝ) / n) ≤ (k₁ : ℝ) / ((n : ℝ) - 1) := by
        rw [Nat.cast_sub hk₁_ge1, Nat.cast_one, div_le_div_iff₀ hn_pos hn1]
        nlinarith [Nat.cast_nonneg (α := ℝ) k₁]
      have hk1_diff : (k₁ : ℝ) / ((n : ℝ) - 1) - (((k₁ - 1 : ℕ) : ℝ) / n) ≤ 2 / (n : ℝ) := by
        rw [Nat.cast_sub hk₁_ge1, Nat.cast_one, div_sub_div _ _ hn1.ne' hn_pos.ne',
          div_le_div_iff₀ (mul_pos hn1 hn_pos) hn_pos]
        have hk1_le : (k₁ : ℝ) ≤ (n : ℝ) - 1 := by
          have := Nat.cast_le (α := ℝ).mpr hk₁_le_n1
          rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
        nlinarith
      have hc_low : a + (b - a) * (((k₁ - 1 : ℕ) : ℝ) / n) ≤ c_n := by
        dsimp [c_n]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hk1_low hba.le) a
      have hc_up : c ≤ c_n := hk₁_Icc.1.trans (by
        dsimp [c_n]
        exact add_le_add_right (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (Nat.cast_nonneg k₁) hn1 (by linarith)) hba.le) a)
      rw [abs_of_nonpos (sub_nonpos.mpr hc_up), neg_sub]
      calc
        c_n - c ≤ c_n - (a + (b - a) * (((k₁ - 1 : ℕ) : ℝ) / n)) := by linarith
        _ = (b - a) * ((k₁ : ℝ) / ((n : ℝ) - 1) - (((k₁ - 1 : ℕ) : ℝ) / n)) := by
          dsimp [c_n]; ring
        _ ≤ (b - a) * (2 / (n : ℝ)) := mul_le_mul_of_nonneg_left hk1_diff hba.le
        _ = 2 * (b - a) / (n : ℝ) := by ring
  · rcases eq_or_lt_of_le hk₂_le_n with hk2_n | hk2_lt_n
    · have hd_eq_b : d = b := by
        have hbn : a + (b - a) * ((k₂ : ℝ) / n) = b := by
          rw [hk2_n, div_self hn_pos.ne', mul_one, add_sub_cancel]
        exact le_antisymm hdb (hbn ▸ hk₂_Icc.2)
      have hm2_eq : m₂ = n - 1 := by rw [← hm₂_def, hk2_n]; exact Nat.min_eq_right (by omega)
      have hdn_eq_b : d_n = b := by
        dsimp [d_n]
        rw [hm2_eq, Nat.cast_sub (by omega), Nat.cast_one, div_self hn1.ne', mul_one,
          add_sub_cancel]
      rw [hd_eq_b, hdn_eq_b, sub_self, abs_zero]
      positivity
    · have hk₂_le_n1 : k₂ ≤ n - 1 := by omega
      have hk2_lt_d : d < a + (b - a) * (((k₂ + 1 : ℕ) : ℝ) / n) := by
        by_contra hge_d
        push Not at hge_d
        have hk2_succ_mem : k₂ + 1 ∈ K := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega),
            hk₂_Icc.1.trans (add_le_add_right (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k₂) hn_pos.le)
              hba.le) a), hge_d⟩
        have hle_succ : k₂ + 1 ≤ k₂ := hle_max (k₂ + 1) hk2_succ_mem
        omega
      have hk2_le : (k₂ : ℝ) ≤ (n : ℝ) - 1 := by
        have := Nat.cast_le (α := ℝ).mpr hk₂_le_n1
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
      have hm2_low : (k₂ : ℝ) / n ≤ (m₂ : ℝ) / ((n : ℝ) - 1) := by
        rcases le_or_gt (k₂ + 1) (n - 1) with hle | hgt
        · have hm2_eq : m₂ = k₂ + 1 := by rw [← hm₂_def, Nat.min_eq_left hle]
          rw [hm2_eq, Nat.cast_add, Nat.cast_one, div_le_div_iff₀ hn_pos hn1]
          nlinarith [Nat.cast_nonneg (α := ℝ) k₂]
        · have hm2_eq : m₂ = n - 1 := by rw [← hm₂_def, Nat.min_eq_right hgt.le]
          rw [hm2_eq, Nat.cast_sub (by omega), Nat.cast_one, div_self hn1.ne',
            div_le_one hn_pos]
          linarith
      have hm2_up : ((k₂ + 1 : ℕ) : ℝ) / n ≤ (m₂ : ℝ) / ((n : ℝ) - 1) := by
        rcases le_or_gt (k₂ + 1) (n - 1) with hle | hgt
        · have hm2_eq : m₂ = k₂ + 1 := by rw [← hm₂_def, Nat.min_eq_left hle]
          rw [hm2_eq]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg (k₂ + 1)) hn1 (by linarith)
        · have hm2_eq : m₂ = n - 1 := by rw [← hm₂_def, Nat.min_eq_right hgt.le]
          rw [hm2_eq, Nat.cast_sub (by omega), Nat.cast_one, div_self hn1.ne',
            div_le_one hn_pos]
          have : k₂ + 1 ≤ n := by omega
          exact_mod_cast this
      have hm2_diff : (m₂ : ℝ) / ((n : ℝ) - 1) - (k₂ : ℝ) / n ≤ 2 / (n : ℝ) := by
        rcases le_or_gt (k₂ + 1) (n - 1) with hle | hgt
        · have hm2_eq : m₂ = k₂ + 1 := by rw [← hm₂_def, Nat.min_eq_left hle]
          rw [hm2_eq, Nat.cast_add, Nat.cast_one,
            div_sub_div _ _ hn1.ne' hn_pos.ne', div_le_div_iff₀ (mul_pos hn1 hn_pos) hn_pos]
          have hk2_le2 : (k₂ : ℝ) ≤ (n : ℝ) - 2 := by
            have := Nat.cast_le (α := ℝ).mpr (by omega : k₂ ≤ n - 2)
            rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at this
          nlinarith [Nat.cast_nonneg (α := ℝ) k₂]
        · have hm2_eq : m₂ = n - 1 := by rw [← hm₂_def, Nat.min_eq_right hgt.le]
          rw [hm2_eq, Nat.cast_sub (by omega), Nat.cast_one, div_self hn1.ne']
          have hk2_eq_nat : k₂ = n - 1 := by omega
          have hk2_eq : (k₂ : ℝ) = (n : ℝ) - 1 := by
            rw [hk2_eq_nat, Nat.cast_sub (by omega), Nat.cast_one]
          rw [hk2_eq, one_sub_div hn_pos.ne']
          exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
      have hd_low : a + (b - a) * ((k₂ : ℝ) / n) ≤ d_n := by
        dsimp [d_n]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hm2_low hba.le) a
      have hd_up : d ≤ d_n := hk2_lt_d.le.trans (by
        dsimp [d_n]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hm2_up hba.le) a)
      rw [abs_of_nonpos (sub_nonpos.mpr hd_up), neg_sub]
      calc
        d_n - d ≤ d_n - (a + (b - a) * ((k₂ : ℝ) / n)) := sub_le_sub_left hk₂_Icc.2 d_n
        _ = (b - a) * ((m₂ : ℝ) / ((n : ℝ) - 1) - (k₂ : ℝ) / n) := by
          dsimp [d_n]; ring
        _ ≤ (b - a) * (2 / (n : ℝ)) := mul_le_mul_of_nonneg_left hm2_diff hba.le
        _ = 2 * (b - a) / (n : ℝ) := by ring

/-- **Theorem 14 (iii)** (`\label{teo14}`, `main.tex:783-791`): global uniform approximation of a
continuous fuzzy number `u` (`fuzzySupp u = Set.Icc a b`) by
`extendedTruncatedBaskakovMaxProd u a b n` on all of `ℝ`:
`|\widetilde{U}_n^{(M)}(u; [a, b])(x) - u(x)| ≤ 6 * (1 + ⌊b - a⌋₊) * ω_1(u; 1 / √n)_{[a, b]}`
for all `n ≥ 2` and `x ∈ ℝ`. -/
theorem extendedTruncatedBaskakovMaxProd_sub_le {u : ℝ → ℝ} (hu : IsFuzzyNumber u)
    {a b : ℝ} (hab : a < b) (hsupp : fuzzySupp u = Set.Icc a b)
    (hu_cont : ContinuousOn u (Set.Icc a b)) {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    |extendedTruncatedBaskakovMaxProd u a b n x - u x| ≤
      6 * (1 + (⌊b - a⌋₊ : ℝ)) *
        Metric.modulusOfContinuityOn u (Set.Icc a b) (1 / Real.sqrt (n : ℝ)) := by
  have hn_cast : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hmod_nn : 0 ≤ Metric.modulusOfContinuityOn u (Set.Icc a b) (1 / Real.sqrt (n : ℝ)) :=
    Metric.modulusOfContinuityOn_nonneg _ _ _
  by_cases hx : x ∈ Set.Icc a b
  · rw [extendedTruncatedBaskakovMaxProd_of_mem n hx]
    have hsharp := truncatedBaskakovMaxProd_sub_le_sharp u hab
      (fun z _ ↦ hu.nonneg (Set.mem_univ z)) hu_cont hn hx
    have hu_bdd : Bornology.IsBounded (u '' Set.Icc a b) :=
      (isCompact_Icc.image_of_continuousOn hu_cont).isBounded
    have hδ_le : 1 / Real.sqrt ((n : ℝ) + 1) ≤ 1 / Real.sqrt (n : ℝ) := by
      refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) ?_
      exact Real.sqrt_le_sqrt (by linarith)
    have hmod_le := Metric.modulusOfContinuityOn_mono hu_bdd hδ_le
    calc
      |truncatedBaskakovMaxProd u a b n x - u x| ≤
          5 * ((1 + (⌊b - a⌋₊ : ℝ)) *
            Metric.modulusOfContinuityOn u (Set.Icc a b) (1 / Real.sqrt ((n : ℝ) + 1))) := by
        simpa [mul_assoc] using hsharp
      _ ≤ 6 * ((1 + (⌊b - a⌋₊ : ℝ)) *
            Metric.modulusOfContinuityOn u (Set.Icc a b) (1 / Real.sqrt (n : ℝ))) :=
        mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left hmod_le (by positivity))
          (mul_nonneg (by positivity) (Metric.modulusOfContinuityOn_nonneg _ _ _)) (by norm_num)
      _ = 6 * (1 + (⌊b - a⌋₊ : ℝ)) *
            Metric.modulusOfContinuityOn u (Set.Icc a b) (1 / Real.sqrt (n : ℝ)) := by ring
  · rw [extendedTruncatedBaskakovMaxProd_of_not_mem n hx,
      fuzzyNumber_u_eq_zero_of_not_mem_Icc hu hsupp hx, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hmod_nn

end Theorem14FuzzyApproximation

end Papers.arxiv_2312_00247
