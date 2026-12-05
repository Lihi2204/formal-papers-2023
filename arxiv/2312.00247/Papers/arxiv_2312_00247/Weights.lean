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

public import Papers.arxiv_2312_00247.Defs

/-!
# Baskakov Basis Weight Ratios, Piecewise Representation, and Pointwise Bounds

Properties of the truncated Baskakov basis weights `baskakovWeight` and their ratios
`baskakovRatio a b n k j x = baskakovWeight a b n k x / baskakovWeight a b n j x` on compact
intervals `[a, b]`:

- Affine invariance `baskakovWeight_affine` and `truncatedBaskakovMaxProd_affine` reducing
  `[a, b]` to `[0, 1]`.
- Positivity of denominators and continuity of `truncatedBaskakovMaxProd f a b n` on `[a, b]`.
- Monotonicity and upper bound `baskakovRatio_le_one` (`Lemma 12`), active-index
  maximum identity `sup'_baskakovWeight_eq`, and simplified piecewise formula
  `truncatedBaskakovMaxProd_eq_sup'_ratio`.
- Node evaluation bounds `truncatedBaskakovMaxProd_node_zero_ge` and
  `truncatedBaskakovMaxProd_node_ge_prev` (repaired `Lemma 13`).
- First-moment ratio bound `baskakovRatio_unit_mul_abs_sub_le` used in uniform error estimates.

## Main declarations
- `Papers.arxiv_2312_00247.baskakovRatio`,
  `Papers.arxiv_2312_00247.baskakovRatio_le_one`,
  `Papers.arxiv_2312_00247.sup'_baskakovWeight_eq`,
  `Papers.arxiv_2312_00247.truncatedBaskakovMaxProd_eq_sup'_ratio`,
  `Papers.arxiv_2312_00247.truncatedBaskakovMaxProd_node_ge_prev`,
  `Papers.arxiv_2312_00247.baskakovRatio_unit_mul_abs_sub_le`.

## Source correspondence
- `main.tex`: Section 3 (`\label{yıldız}`, affine reduction in
  `\label{t6}`/`\label{t7}`), Section 4 (`Lemma 12` `\label{12}`,
  `Lemma 13` `\label{lemma13}`).

## Formalization Notes
- `Lemma 13` (`\label{lemma13}`, `main.tex:735-765`) states
  `U_n^{(M)}(f; [a, b])(a + j(b - a)/(n - 1)) ≥ f(a + j(b - a)/(n - 1))` while its proof
  evaluates at `a + j(b - a)/n` using `b_{n, j}` instead of `b_{n, j - 1}` as the active weight.
  Here we prove the sharp node inequality `f (a + (b - a) * ((j - 1) / n)) ≤
  truncatedBaskakovMaxProd f a b n (a + (b - a) * (j / n))` for `1 ≤ j ≤ n - 1` (and `f a ≤
  truncatedBaskakovMaxProd f a b n a` for `j = 0`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2312_00247

open Set Finset

section BasicWeightProperties

/-- Formula for `baskakovWeight` on the unit interval `[0, 1]`. -/
lemma baskakovWeight_unit (n k : ℕ) (y : ℝ) :
    baskakovWeight 0 1 n k y =
      (Nat.choose (n + k - 1) k : ℝ) * y ^ k * ((1 + y) ^ (n + k))⁻¹ := by
  simp [baskakovWeight_def]

/-- Affine invariance of `baskakovWeight` under `y ↦ a + (b - a) * y` for `a ≠ b`. -/
theorem baskakovWeight_affine {a b : ℝ} (hab : a ≠ b) (n k : ℕ) (y : ℝ) :
    baskakovWeight a b n k (a + (b - a) * y) = baskakovWeight 0 1 n k y := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h1 : (a + (b - a) * y - a) / (b - a) = y := by field_simp; ring
  have h2 : (b - 2 * a + (a + (b - a) * y)) / (b - a) = 1 + y := by field_simp; ring
  rw [baskakovWeight_def, baskakovWeight_unit, h1, h2]

/-- Affine invariance of `truncatedBaskakovMaxProd` under `y ↦ a + (b - a) * y` for `a ≠ b`. -/
theorem truncatedBaskakovMaxProd_affine {f : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b) (n : ℕ) (y : ℝ) :
    truncatedBaskakovMaxProd f a b n (a + (b - a) * y) =
      truncatedBaskakovMaxProd (fun t ↦ f (a + (b - a) * t)) 0 1 n y := by
  simp only [truncatedBaskakovMaxProd_def, baskakovWeight_affine hab, zero_add, sub_zero, one_mul]

/-- Nonnegativity of `baskakovWeight a b n k x` for `a < b` and `x ∈ Set.Icc a b`. -/
theorem baskakovWeight_nonneg {a b : ℝ} (hab : a < b) (n k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    0 ≤ baskakovWeight a b n k x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [baskakovWeight_def]
  have hy : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hx.1) hba.le
  have h1y : 0 ≤ (b - 2 * a + x) / (b - a) := div_nonneg (by linarith [hx.1]) hba.le
  positivity

/-- Positivity of the `k = 0` Baskakov weight `baskakovWeight a b n 0 x` on `Set.Icc a b`. -/
theorem baskakovWeight_zero_pos {a b : ℝ} (hab : a < b) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    0 < baskakovWeight a b n 0 x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1y : 0 < (b - 2 * a + x) / (b - a) := div_pos (by linarith [hx.1]) hba
  rw [baskakovWeight_def, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, one_mul,
    inv_pos]
  exact pow_pos h1y (n + 0)

/-- Positivity of `baskakovWeight a b n k x` for `x ∈ Set.Ioc a b` when `1 ≤ n`. -/
theorem baskakovWeight_pos_of_lt {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {x : ℝ}
    (hxa : a < x) : 0 < baskakovWeight a b n k x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hy : 0 < (x - a) / (b - a) := div_pos (sub_pos.mpr hxa) hba
  have h1y : 0 < (b - 2 * a + x) / (b - a) := div_pos (by linarith) hba
  have hch : 0 < Nat.choose (n + k - 1) k := Nat.choose_pos (by omega)
  rw [baskakovWeight_def]
  positivity

/-- The denominator `sup' (range (n + 1)) (fun k ↦ baskakovWeight a b n k x)` is strictly positive
on `Set.Icc a b`. -/
theorem sup'_baskakovWeight_pos {a b : ℝ} (hab : a < b) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    0 < (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦
      baskakovWeight a b n k x :=
  (baskakovWeight_zero_pos hab n hx).trans_le
    (Finset.le_sup' (fun k ↦ baskakovWeight a b n k x) (Finset.mem_range.mpr (Nat.zero_lt_succ n)))

private lemma continuousOn_finset_sup' {s : Finset ℕ} (hs : s.Nonempty) (f : ℕ → ℝ → ℝ)
    (t : Set ℝ) (hf : ∀ k ∈ s, ContinuousOn (f k) t) :
    ContinuousOn (fun x ↦ s.sup' hs fun k ↦ f k x) t := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hcons : (fun x ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) fun k ↦ f k x) =
        fun x ↦ max (f a x) (s.sup' hs fun k ↦ f k x) := by
      ext x; rw [Finset.sup'_cons]
    rw [hcons]
    exact (hf a (Finset.mem_cons_self a s)).sup
      (ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk))

/-- Continuity of `truncatedBaskakovMaxProd f a b n` on `Set.Icc a b` for any function `f`. -/
theorem continuousOn_truncatedBaskakovMaxProd (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) (n : ℕ) :
    ContinuousOn (truncatedBaskakovMaxProd f a b n) (Set.Icc a b) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hw : ∀ k : ℕ, ContinuousOn (baskakovWeight a b n k) (Set.Icc a b) := fun k ↦ by
    have hfn : baskakovWeight a b n k = fun x ↦
        (Nat.choose (n + k - 1) k : ℝ) * ((x - a) / (b - a)) ^ k *
          (((b - 2 * a + x) / (b - a)) ^ (n + k))⁻¹ := by
      ext x; exact baskakovWeight_def a b n k x
    rw [hfn]
    refine (continuousOn_const.mul
      (((continuousOn_id.sub continuousOn_const).div_const _).pow k)).mul ?_
    refine ContinuousOn.inv₀
      ((((continuousOn_const.sub continuousOn_const).add continuousOn_id).div_const _).pow (n + k))
      fun x hx ↦ pow_ne_zero _ (div_ne_zero (by linarith [hx.1]) hba)
  have hnum : ContinuousOn (fun x ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun k ↦ baskakovWeight a b n k x * f (a + (b - a) * ((k : ℝ) / n))) (Set.Icc a b) :=
    continuousOn_finset_sup' Finset.nonempty_range_add_one _ (Set.Icc a b) fun k _ ↦
      (hw k).mul continuousOn_const
  have hden : ContinuousOn (fun x ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun k ↦ baskakovWeight a b n k x) (Set.Icc a b) :=
    continuousOn_finset_sup' Finset.nonempty_range_add_one _ (Set.Icc a b) fun k _ ↦ hw k
  exact hnum.div hden fun x hx ↦ (sup'_baskakovWeight_pos hab n hx).ne'

/-- Nonnegativity of `truncatedBaskakovMaxProd f a b n x` when `f` is nonnegative at the grid
nodes on `Set.Icc a b`. -/
theorem truncatedBaskakovMaxProd_nonneg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ x ∈ Set.Icc a b, 0 ≤ f x) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    0 ≤ truncatedBaskakovMaxProd f a b n x := by
  rw [truncatedBaskakovMaxProd_def]
  refine div_nonneg ?_ (sup'_baskakovWeight_pos hab n hx).le
  have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ n)
  have hnode0 : a + (b - a) * (((0 : ℕ) : ℝ) / n) ∈ Set.Icc a b := by
    simp [hab.le]
  exact (mul_nonneg (baskakovWeight_nonneg hab n 0 hx) (hf _ hnode0)).trans
    (Finset.le_sup' (fun k ↦ baskakovWeight a b n k x * f (a + (b - a) * ((k : ℝ) / n))) h0_mem)

end BasicWeightProperties

section RatioAndPiecewise

/-- The Baskakov weight ratio `m_{k,n,j}(x) = b_{n,k}(x) / b_{n,j}(x)`. -/
noncomputable def baskakovRatio (a b : ℝ) (n k j : ℕ) (x : ℝ) : ℝ :=
  baskakovWeight a b n k x / baskakovWeight a b n j x

/-- Definitional equation for `baskakovRatio`. -/
lemma baskakovRatio_def (a b : ℝ) (n k j : ℕ) (x : ℝ) :
    baskakovRatio a b n k j x = baskakovWeight a b n k x / baskakovWeight a b n j x := rfl

/-- Affine invariance of `baskakovRatio` under `y ↦ a + (b - a) * y` for `a ≠ b`. -/
theorem baskakovRatio_affine {a b : ℝ} (hab : a ≠ b) (n k j : ℕ) (y : ℝ) :
    baskakovRatio a b n k j (a + (b - a) * y) = baskakovRatio 0 1 n k j y := by
  simp only [baskakovRatio_def, baskakovWeight_affine hab]

/-- Diagonal identity `m_{j,n,j}(x) = 1` whenever `baskakovWeight a b n j x ≠ 0`. -/
lemma baskakovRatio_self {a b : ℝ} (n j : ℕ) {x : ℝ} (hw : baskakovWeight a b n j x ≠ 0) :
    baskakovRatio a b n j j x = 1 :=
  div_self hw

/-- Nonnegativity of `baskakovRatio a b n k j x` on `Set.Icc a b` for `a < b`. -/
theorem baskakovRatio_nonneg {a b : ℝ} (hab : a < b) (n k j : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    0 ≤ baskakovRatio a b n k j x :=
  div_nonneg (baskakovWeight_nonneg hab n k hx) (baskakovWeight_nonneg hab n j hx)

/-- Nonnegativity of `baskakovWeight 0 1 n k y` for all `0 ≤ y`. -/
theorem baskakovWeight_unit_nonneg (n k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ baskakovWeight 0 1 n k y := by
  rw [baskakovWeight_unit]
  positivity

/-- Adjacent weight recurrence `b_{n, r+1}(y) = b_{n, r}(y) * ((n + r) / (r + 1)) * (y / (1 + y))`
on `[0, 1]` for `1 ≤ n`. -/
lemma baskakovWeight_unit_succ {n : ℕ} (hn : 1 ≤ n) (r : ℕ) {y : ℝ} (hy : -1 < y) :
    baskakovWeight 0 1 n (r + 1) y =
      baskakovWeight 0 1 n r y * (((n + r : ℝ) / (r + 1 : ℝ)) * (y / (1 + y))) := by
  have h1y : 1 + y ≠ 0 := by linarith
  have hr1 : (r + 1 : ℝ) ≠ 0 := by positivity
  have hch_nat : (r + 1) * Nat.choose (n + r) (r + 1) = (n + r) * Nat.choose (n + r - 1) r := by
    have hidx : n + r - 1 + 1 = n + r := by omega
    have h1 := Nat.choose_succ_right_eq (n + r) r
    have h2 := Nat.choose_mul_succ_eq (n + r - 1) r
    rw [hidx] at h2
    have h3 : Nat.choose (n + r) (r + 1) * (r + 1) = Nat.choose (n + r - 1) r * (n + r) :=
      h1.trans h2.symm
    linarith [mul_comm (r + 1) (Nat.choose (n + r) (r + 1)),
      mul_comm (n + r) (Nat.choose (n + r - 1) r)]
  have hch : (Nat.choose (n + (r + 1) - 1) (r + 1) : ℝ) * (r + 1 : ℝ) =
      (Nat.choose (n + r - 1) r : ℝ) * (n + r : ℝ) := by
    have heq : n + (r + 1) - 1 = n + r := by omega
    rw [heq]
    exact_mod_cast mul_comm (r + 1) (Nat.choose (n + r) (r + 1)) ▸
      hch_nat.trans (mul_comm (n + r) (Nat.choose (n + r - 1) r))
  rw [baskakovWeight_unit, baskakovWeight_unit, pow_succ, show n + (r + 1) = (n + r) + 1 by omega,
    pow_succ, mul_inv]
  calc
    (Nat.choose (n + (r + 1) - 1) (r + 1) : ℝ) * (y ^ r * y) *
        (((1 + y) ^ (n + r))⁻¹ * (1 + y)⁻¹) =
      ((Nat.choose (n + (r + 1) - 1) (r + 1) : ℝ) * (r + 1 : ℝ)) * (r + 1 : ℝ)⁻¹ *
        y ^ r * ((1 + y) ^ (n + r))⁻¹ * (y * (1 + y)⁻¹) := by
      field_simp
    _ = ((Nat.choose (n + r - 1) r : ℝ) * (n + r : ℝ)) * (r + 1 : ℝ)⁻¹ *
        y ^ r * ((1 + y) ^ (n + r))⁻¹ * (y * (1 + y)⁻¹) := by
      rw [hch]
    _ = (Nat.choose (n + r - 1) r : ℝ) * y ^ r * ((1 + y) ^ (n + r))⁻¹ *
        (((n + r : ℝ) / (r + 1 : ℝ)) * (y / (1 + y))) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; ring

/-- On the knot interval `[j/(n-1), (j+1)/(n-1)]` (`0 ≤ j ≤ n - 2`), the active weight
`baskakovWeight 0 1 n j y` is strictly positive. -/
theorem baskakovWeight_unit_knot_pos {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2) {y : ℝ}
    (hy0 : (j : ℝ) / (n - 1 : ℝ) ≤ y) : 0 < baskakovWeight 0 1 n j y := by
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · have hy_nn : 0 ≤ y := by simpa using hy0
    rw [baskakovWeight_unit, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, one_mul,
      inv_pos]
    positivity
  · have hypos : 0 < y := lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hjpos) hn1) hy0
    exact baskakovWeight_pos_of_lt zero_lt_one (by omega) j hypos

/-- Upper step factor bound on `[j/(n-1), (j+1)/(n-1)]` for `j ≤ r`. -/
lemma step_factor_le_one {n j r : ℕ} (hn : 2 ≤ n) (hjr : j ≤ r) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ (j + 1 : ℝ) / (n - 1 : ℝ)) :
    ((n + r : ℝ) / (r + 1 : ℝ)) * (y / (1 + y)) ≤ 1 := by
  have hn_cast : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hr1 : 0 < (r : ℝ) + 1 := by positivity
  have h1y : 0 < 1 + y := by linarith
  have hjr_cast : (j : ℝ) ≤ r := Nat.cast_le.mpr hjr
  have hy_cross : y * ((n : ℝ) - 1) ≤ (j : ℝ) + 1 := (le_div_iff₀ hn1).mp hy1
  rw [div_mul_div_comm, div_le_one (mul_pos hr1 h1y)]
  nlinarith

/-- Strict upper step factor bound when `y < (j + 1) / (n - 1)` and `j ≤ r`. -/
lemma step_factor_lt_one {n j r : ℕ} (hn : 2 ≤ n) (hjr : j ≤ r) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y < (j + 1 : ℝ) / (n - 1 : ℝ)) :
    ((n + r : ℝ) / (r + 1 : ℝ)) * (y / (1 + y)) < 1 := by
  have hn_cast : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hr1 : 0 < (r : ℝ) + 1 := by positivity
  have h1y : 0 < 1 + y := by linarith
  have hjr_cast : (j : ℝ) ≤ r := Nat.cast_le.mpr hjr
  have hy_cross : y * ((n : ℝ) - 1) < (j : ℝ) + 1 := (lt_div_iff₀ hn1).mp hy1
  rw [div_mul_div_comm, div_lt_one (mul_pos hr1 h1y)]
  nlinarith

/-- Lower step factor bound on `[j/(n-1), (j+1)/(n-1)]` for `r < j`. -/
lemma one_le_step_factor {n j r : ℕ} (hn : 2 ≤ n) (hrj : r < j) {y : ℝ}
    (hy0 : (j : ℝ) / (n - 1 : ℝ) ≤ y) :
    1 ≤ ((n + r : ℝ) / (r + 1 : ℝ)) * (y / (1 + y)) := by
  have hn_cast : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hr1 : 0 < (r : ℝ) + 1 := by positivity
  have hy_nn : 0 ≤ y := (div_nonneg (Nat.cast_nonneg j) hn1.le).trans hy0
  have h1y : 0 < 1 + y := by linarith
  have hrj_cast : (r : ℝ) + 1 ≤ j := by exact_mod_cast hrj
  have hy_cross : (j : ℝ) ≤ y * ((n : ℝ) - 1) := (div_le_iff₀ hn1).mp hy0
  rw [div_mul_div_comm, one_le_div (mul_pos hr1 h1y)]
  nlinarith

/-- Strict lower step factor bound when `j / (n - 1) < y` and `r < j`. -/
lemma one_lt_step_factor {n j r : ℕ} (hn : 2 ≤ n) (hrj : r < j) {y : ℝ}
    (hy0 : (j : ℝ) / (n - 1 : ℝ) < y) :
    1 < ((n + r : ℝ) / (r + 1 : ℝ)) * (y / (1 + y)) := by
  have hn_cast : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hr1 : 0 < (r : ℝ) + 1 := by positivity
  have hy_pos : 0 < y := (div_nonneg (Nat.cast_nonneg j) hn1.le).trans_lt hy0
  have h1y : 0 < 1 + y := by linarith
  have hrj_cast : (r : ℝ) + 1 ≤ j := by exact_mod_cast hrj
  have hy_cross : (j : ℝ) < y * ((n : ℝ) - 1) := (div_lt_iff₀ hn1).mp hy0
  rw [div_mul_div_comm, one_lt_div (mul_pos hr1 h1y)]
  nlinarith

/-- Monotone decrease of `baskakovRatio 0 1 n k j y` for `j ≤ k₁ ≤ k₂` on
`[j/(n-1), (j+1)/(n-1)]` (`\label{yıldız}`, first chain). -/
theorem baskakovRatio_unit_antitone_right {n j k₁ k₂ : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2)
    (hjk : j ≤ k₁) (hk : k₁ ≤ k₂) {y : ℝ}
    (hy0 : (j : ℝ) / (n - 1 : ℝ) ≤ y) (hy1 : y ≤ (j + 1 : ℝ) / (n - 1 : ℝ)) :
    baskakovRatio 0 1 n k₂ j y ≤ baskakovRatio 0 1 n k₁ j y := by
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hy_nn : 0 ≤ y := (div_nonneg (Nat.cast_nonneg j) hn1.le).trans hy0
  have hwj : 0 < baskakovWeight 0 1 n j y := baskakovWeight_unit_knot_pos hn hj hy0
  induction hk with
  | refl => exact le_rfl
  | @step m hm ih =>
    refine le_trans ?_ ih
    rw [baskakovRatio_def, baskakovRatio_def, baskakovWeight_unit_succ (by omega) m (by linarith)]
    have hwm : 0 ≤ baskakovWeight 0 1 n m y :=
      baskakovWeight_nonneg zero_lt_one n m ⟨hy_nn, by
        have hj1 : (j : ℝ) + 1 ≤ (n : ℝ) - 1 := by
          have : (j : ℝ) ≤ (n : ℝ) - 2 := by
            have := Nat.cast_le (α := ℝ).mpr hj
            rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at this
          linarith
        exact hy1.trans ((div_le_one hn1).mpr hj1)⟩
    have hfac := step_factor_le_one hn (hjk.trans hm) hy_nn hy1
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hwm hfac) hwj.le

/-- Monotone increase of `baskakovRatio 0 1 n k j y` for `k₁ ≤ k₂ ≤ j` on
`[j/(n-1), (j+1)/(n-1)]` (`\label{yıldız}`, second chain). -/
theorem baskakovRatio_unit_monotone_left {n j k₁ k₂ : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2)
    (hk : k₁ ≤ k₂) (hkj : k₂ ≤ j) {y : ℝ}
    (hy0 : (j : ℝ) / (n - 1 : ℝ) ≤ y) :
    baskakovRatio 0 1 n k₁ j y ≤ baskakovRatio 0 1 n k₂ j y := by
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hy_nn : 0 ≤ y := (div_nonneg (Nat.cast_nonneg j) hn1.le).trans hy0
  have hwj : 0 < baskakovWeight 0 1 n j y := baskakovWeight_unit_knot_pos hn hj hy0
  induction hk with
  | refl => exact le_rfl
  | @step m hm ih =>
    refine (ih (Nat.le_of_succ_le hkj)).trans ?_
    rw [baskakovRatio_def, baskakovRatio_def, baskakovWeight_unit_succ (by omega) m (by linarith)]
    have hwm : 0 ≤ baskakovWeight 0 1 n m y := baskakovWeight_unit_nonneg n m hy_nn
    have hfac := one_le_step_factor hn (Nat.lt_of_succ_le hkj) hy0
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hwm hfac) hwj.le

/-- **Lemma 12** (`\label{12}`, open interval strict bound): for `a < b`, `n ≥ 2`, `0 ≤ j ≤ n - 2`,
`k ≠ j`, and `x ∈ (a + j*(b-a)/(n-1), a + (j+1)*(b-a)/(n-1))`, we have `m_{k,n,j}(x) < 1`. -/
theorem baskakovRatio_lt_one_of_mem_Ioo {a b : ℝ} (hab : a < b) {n j : ℕ} (hn : 2 ≤ n)
    (hj : j ≤ n - 2) (k : ℕ) (hkj : k ≠ j) {x : ℝ}
    (hx0 : a + (b - a) * ((j : ℝ) / (n - 1 : ℝ)) < x)
    (hx1 : x < a + (b - a) * ((j + 1 : ℝ) / (n - 1 : ℝ))) :
    baskakovRatio a b n k j x < 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let y : ℝ := (x - a) / (b - a)
  have hx_eq : x = a + (b - a) * y := by simp [y, mul_div_cancel₀ _ hba.ne']
  have hy0 : (j : ℝ) / (n - 1 : ℝ) < y := (lt_div_iff₀' hba).mpr (by linarith)
  have hy1 : y < (j + 1 : ℝ) / (n - 1 : ℝ) := (div_lt_iff₀' hba).mpr (by linarith)
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hy_nn : 0 ≤ y := (div_nonneg (Nat.cast_nonneg j) hn1.le).trans hy0.le
  have hwj : 0 < baskakovWeight 0 1 n j y := baskakovWeight_unit_knot_pos hn hj hy0.le
  rw [hx_eq, baskakovRatio_affine hab.ne]
  rcases Nat.lt_trichotomy k j with hlt | rfl | hgt
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have hym : (m : ℝ) / (n - 1 : ℝ) ≤ y :=
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hn1.le).trans hy0.le
    have hle : baskakovRatio 0 1 n k m y ≤ baskakovRatio 0 1 n m m y :=
      baskakovRatio_unit_monotone_left hn (by omega : m ≤ n - 2)
        (Nat.lt_succ_iff.mp hlt) le_rfl hym
    have hwm : 0 < baskakovWeight 0 1 n m y := by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · rw [baskakovWeight_unit, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, one_mul,
          inv_pos]
        positivity
      · exact baskakovWeight_pos_of_lt zero_lt_one (by omega) m
          ((div_nonneg (Nat.cast_nonneg (m + 1)) hn1.le).trans_lt hy0)
    have hstep : baskakovRatio 0 1 n m (m + 1) y < 1 := by
      have hfac := one_lt_step_factor hn (Nat.lt_succ_self m) hy0
      rw [baskakovRatio_def, baskakovWeight_unit_succ (by omega) m (by linarith),
        div_lt_one (mul_pos hwm (zero_lt_one.trans hfac))]
      exact lt_mul_of_one_lt_right hwm hfac
    have hrm_nn : 0 ≤ baskakovRatio 0 1 n m (m + 1) y :=
      div_nonneg (baskakovWeight_unit_nonneg n m hy_nn) (baskakovWeight_unit_nonneg n (m + 1) hy_nn)
    calc
      baskakovRatio 0 1 n k (m + 1) y =
          baskakovRatio 0 1 n k m y * baskakovRatio 0 1 n m (m + 1) y := by
        simp only [baskakovRatio_def]; rw [div_mul_div_cancel₀ hwm.ne']
      _ ≤ 1 * baskakovRatio 0 1 n m (m + 1) y :=
        mul_le_mul_of_nonneg_right (hle.trans_eq (baskakovRatio_self n m hwm.ne')) hrm_nn
      _ < 1 := by rw [one_mul]; exact hstep
  · exact (hkj rfl).elim
  · have hle : baskakovRatio 0 1 n k j y ≤ baskakovRatio 0 1 n (j + 1) j y :=
      baskakovRatio_unit_antitone_right hn hj (Nat.le_succ j) (Nat.succ_le_of_lt hgt) hy0.le hy1.le
    refine hle.trans_lt ?_
    rw [baskakovRatio_def, baskakovWeight_unit_succ (by omega) j (by linarith), div_lt_one hwj]
    exact mul_lt_of_lt_one_right hwj (step_factor_lt_one hn le_rfl hy_nn hy1)

/-- **Lemma 12** (`\label{12}`, closed interval bound): for `a < b`, `n ≥ 2`, `0 ≤ j ≤ n - 2`,
`k : ℕ`, and `x ∈ [a + j*(b-a)/(n-1), a + (j+1)*(b-a)/(n-1)]`, we have `m_{k,n,j}(x) ≤ 1`. -/
theorem baskakovRatio_le_one {a b : ℝ} (hab : a < b) {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2)
    (k : ℕ) {x : ℝ}
    (hx0 : a + (b - a) * ((j : ℝ) / (n - 1 : ℝ)) ≤ x)
    (hx1 : x ≤ a + (b - a) * ((j + 1 : ℝ) / (n - 1 : ℝ))) :
    baskakovRatio a b n k j x ≤ 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let y : ℝ := (x - a) / (b - a)
  have hx_eq : x = a + (b - a) * y := by simp [y, mul_div_cancel₀ _ hba.ne']
  have hy0 : (j : ℝ) / (n - 1 : ℝ) ≤ y := (le_div_iff₀' hba).mpr (by linarith)
  have hy1 : y ≤ (j + 1 : ℝ) / (n - 1 : ℝ) := (div_le_iff₀' hba).mpr (by linarith)
  have hwj : 0 < baskakovWeight 0 1 n j y := baskakovWeight_unit_knot_pos hn hj hy0
  rw [hx_eq, baskakovRatio_affine hab.ne]
  rcases le_total j k with hjk | hkj
  · exact (baskakovRatio_unit_antitone_right hn hj le_rfl hjk hy0 hy1).trans_eq
      (baskakovRatio_self n j hwj.ne')
  · exact (baskakovRatio_unit_monotone_left hn hj hkj le_rfl hy0).trans_eq
      (baskakovRatio_self n j hwj.ne')

/-- Active weight supremum identity: on
`[a + j*(b-a)/(n-1), a + (j+1)*(b-a)/(n-1)]`, `sup' (range (n + 1)) (b_{n,k}(x)) = b_{n,j}(x)`. -/
theorem sup'_baskakovWeight_eq {a b : ℝ} (hab : a < b) {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2)
    {x : ℝ}
    (hx0 : a + (b - a) * ((j : ℝ) / (n - 1 : ℝ)) ≤ x)
    (hx1 : x ≤ a + (b - a) * ((j + 1 : ℝ) / (n - 1 : ℝ))) :
    ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦ baskakovWeight a b n k x) =
      baskakovWeight a b n j x := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let y : ℝ := (x - a) / (b - a)
  have hx_eq : x = a + (b - a) * y := by simp [y, mul_div_cancel₀ _ hba.ne']
  have hy0 : (j : ℝ) / (n - 1 : ℝ) ≤ y := (le_div_iff₀' hba).mpr (by linarith)
  have hwj : 0 < baskakovWeight a b n j x := by
    rw [hx_eq, baskakovWeight_affine hab.ne]; exact baskakovWeight_unit_knot_pos hn hj hy0
  refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_)
    (Finset.le_sup' (fun k ↦ baskakovWeight a b n k x) (Finset.mem_range.mpr (by omega)))
  have hrat := baskakovRatio_le_one hab hn hj k hx0 hx1
  rw [baskakovRatio_def, div_le_one hwj] at hrat
  exact hrat

/-- Simplified piecewise representation: on
`[a + j*(b-a)/(n-1), a + (j+1)*(b-a)/(n-1)]`,
`U_n^{(M)}(f; [a, b])(x) = sup'_{0 ≤ k ≤ n} (m_{k,n,j}(x) * f(a + (b - a) * k / n))`. -/
theorem truncatedBaskakovMaxProd_eq_sup'_ratio (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) {n j : ℕ}
    (hn : 2 ≤ n) (hj : j ≤ n - 2) {x : ℝ}
    (hx0 : a + (b - a) * ((j : ℝ) / (n - 1 : ℝ)) ≤ x)
    (hx1 : x ≤ a + (b - a) * ((j + 1 : ℝ) / (n - 1 : ℝ))) :
    truncatedBaskakovMaxProd f a b n x =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦
        baskakovRatio a b n k j x * f (a + (b - a) * ((k : ℝ) / n)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let y : ℝ := (x - a) / (b - a)
  have hx_eq : x = a + (b - a) * y := by simp [y, mul_div_cancel₀ _ hba.ne']
  have hy0 : (j : ℝ) / (n - 1 : ℝ) ≤ y := (le_div_iff₀' hba).mpr (by linarith)
  have hwj : 0 < baskakovWeight a b n j x := by
    rw [hx_eq, baskakovWeight_affine hab.ne]; exact baskakovWeight_unit_knot_pos hn hj hy0
  rw [truncatedBaskakovMaxProd_def, sup'_baskakovWeight_eq hab hn hj hx0 hx1]
  refine le_antisymm (div_le_iff₀ hwj |>.mpr (Finset.sup'_le _ _ fun k hk ↦ ?_))
    (Finset.sup'_le _ _ fun k hk ↦ ?_)
  · have hle := Finset.le_sup'
      (fun m ↦ baskakovRatio a b n m j x * f (a + (b - a) * ((m : ℝ) / n))) hk
    calc
      baskakovWeight a b n k x * f (a + (b - a) * ((k : ℝ) / n)) =
          (baskakovRatio a b n k j x * f (a + (b - a) * ((k : ℝ) / n))) *
            baskakovWeight a b n j x := by
        rw [baskakovRatio_def, div_mul_eq_mul_div, div_mul_cancel₀ _ hwj.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hle hwj.le
  · rw [baskakovRatio_def, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (Finset.le_sup' (fun m ↦ baskakovWeight a b n m x * f (a + (b - a) * ((m : ℝ) / n))) hk)
      hwj.le

end RatioAndPiecewise

section NodeBoundsAndMoments

/-- **Lemma 13** (`\label{lemma13}`, `j = 0` case): `f a ≤ U_n^{(M)}(f; [a, b])(a)` for `a < b`
and `n ≥ 2`. -/
theorem truncatedBaskakovMaxProd_node_zero_ge (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) {n : ℕ}
    (hn : 2 ≤ n) :
    f a ≤ truncatedBaskakovMaxProd f a b n a := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hx0 : a + (b - a) * (((0 : ℕ) : ℝ) / (n - 1 : ℝ)) ≤ a := by simp
  have hx1 : a ≤ a + (b - a) * (((0 : ℕ) + 1 : ℝ) / (n - 1 : ℝ)) := by
    have : 0 ≤ (b - a) * (1 / ((n : ℝ) - 1)) := by positivity
    linarith
  rw [truncatedBaskakovMaxProd_eq_sup'_ratio f hab hn (Nat.zero_le _) hx0 hx1]
  have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hw0 : baskakovWeight a b n 0 a ≠ 0 :=
    (baskakovWeight_zero_pos hab n ⟨le_rfl, hab.le⟩).ne'
  calc
    f a = baskakovRatio a b n 0 0 a * f (a + (b - a) * (((0 : ℕ) : ℝ) / n)) := by
      simp [baskakovRatio_self n 0 hw0]
    _ ≤ _ := Finset.le_sup'
      (fun k ↦ baskakovRatio a b n k 0 a * f (a + (b - a) * ((k : ℝ) / n))) h0_mem

/-- **Lemma 13** (`\label{lemma13}`, repaired interior node bound): for `a < b`, `n ≥ 2`, and
`1 ≤ j ≤ n - 1`, `f (a + (b - a) * ((j - 1) / n)) ≤ U_n^{(M)}(f; [a, b])(a + (b - a) * (j / n))`. -/
theorem truncatedBaskakovMaxProd_node_ge_prev (f : ℝ → ℝ) {a b : ℝ} (hab : a < b) {n j : ℕ}
    (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) :
    f (a + (b - a) * (((j - 1 : ℕ) : ℝ) / n)) ≤
      truncatedBaskakovMaxProd f a b n (a + (b - a) * ((j : ℝ) / n)) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hj_sub : (((j - 1 : ℕ) : ℝ)) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
  have hj_le : (j : ℝ) ≤ (n : ℝ) - 1 := by
    have := Nat.cast_le (α := ℝ).mpr hjn
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have hx0 : a + (b - a) * (((j - 1 : ℕ) : ℝ) / (n - 1 : ℝ)) ≤
      a + (b - a) * ((j : ℝ) / n) := by
    refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hba.le) a
    rw [hj_sub, div_le_div_iff₀ hn1 hn_pos]
    nlinarith
  have hx1 : a + (b - a) * ((j : ℝ) / n) ≤
      a + (b - a) * ((((j - 1 : ℕ) : ℝ) + 1) / (n - 1 : ℝ)) := by
    refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hba.le) a
    rw [hj_sub, sub_add_cancel, div_le_div_iff₀ hn_pos hn1]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  rw [truncatedBaskakovMaxProd_eq_sup'_ratio f hab hn (by omega : j - 1 ≤ n - 2) hx0 hx1]
  have hmem : j - 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hy_knot : (((j - 1 : ℕ) : ℝ) / (n - 1 : ℝ)) ≤ (j : ℝ) / n := by
    rw [hj_sub, div_le_div_iff₀ hn1 hn_pos]
    nlinarith
  have hw : baskakovWeight a b n (j - 1) (a + (b - a) * ((j : ℝ) / n)) ≠ 0 := by
    rw [baskakovWeight_affine hab.ne]
    exact (baskakovWeight_unit_knot_pos hn (by omega : j - 1 ≤ n - 2) hy_knot).ne'
  calc
    f (a + (b - a) * (((j - 1 : ℕ) : ℝ) / n)) =
        baskakovRatio a b n (j - 1) (j - 1) (a + (b - a) * ((j : ℝ) / n)) *
          f (a + (b - a) * (((j - 1 : ℕ) : ℝ) / n)) := by
      rw [baskakovRatio_self n (j - 1) hw, one_mul]
    _ ≤ _ := Finset.le_sup'
      (fun k ↦ baskakovRatio a b n k (j - 1) (a + (b - a) * ((j : ℝ) / n)) *
        f (a + (b - a) * ((k : ℝ) / n))) hmem

/-- Corollary of `truncatedBaskakovMaxProd_node_ge_prev` when `f` is nonincreasing between
nodes `j - 1` and `j`. -/
theorem truncatedBaskakovMaxProd_node_ge_of_le {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) {n j : ℕ}
    (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
    (hstep : f (a + (b - a) * ((j : ℝ) / n)) ≤ f (a + (b - a) * (((j - 1 : ℕ) : ℝ) / n))) :
    f (a + (b - a) * ((j : ℝ) / n)) ≤
      truncatedBaskakovMaxProd f a b n (a + (b - a) * ((j : ℝ) / n)) :=
  hstep.trans (truncatedBaskakovMaxProd_node_ge_prev f hab hn hj1 hjn)

private lemma prod_one_add_ge_one_add_sum (s : ℕ) (a : ℕ → ℝ) (ha : ∀ t < s, 0 ≤ a t) :
    1 + ∑ t ∈ Finset.range s, a t ≤ ∏ t ∈ Finset.range s, (1 + a t) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have has : 0 ≤ a s := ha s (Nat.lt_succ_self s)
    have hsum_nn : 0 ≤ ∑ t ∈ Finset.range s, a t :=
      Finset.sum_nonneg fun t ht ↦ ha t (Nat.lt_trans (Finset.mem_range.mp ht) (Nat.lt_succ_self s))
    have ih' := ih fun t ht ↦ ha t (Nat.lt_trans ht (Nat.lt_succ_self s))
    nlinarith

private lemma prod_one_sub_le_inv_prod_one_add {n s : ℕ} (hn : 2 ≤ n) (hs : s ≤ n) :
    (∏ t ∈ Finset.range s, (1 - (t : ℝ) / (2 * (n : ℝ)))) ≤
      (∏ t ∈ Finset.range s, (1 + (t : ℝ) / (2 * (n : ℝ))))⁻¹ := by
  have hn_cast : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_inv]
    have hs_le : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : s ≤ n)
    have hpos : 0 < 1 + (s : ℝ) / (2 * (n : ℝ)) := by positivity
    have h2n : (0 : ℝ) < 2 * n := by positivity
    have hdiv1 : (s : ℝ) / (2 * (n : ℝ)) < 1 := (div_lt_one h2n).mpr (by linarith)
    have h1 : 1 - (s : ℝ) / (2 * (n : ℝ)) ≤ (1 + (s : ℝ) / (2 * (n : ℝ)))⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hpos]
      nlinarith [sq_nonneg ((s : ℝ) / (2 * (n : ℝ)))]
    exact mul_le_mul (ih (by omega)) h1 (by linarith) (by positivity)

private lemma baskakovRatio_unit_right_decay {n j s : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2)
    (hjs : j + s ≤ n) {y : ℝ}
    (hy0 : (j : ℝ) / (n - 1 : ℝ) ≤ y) (hy1 : y ≤ (j + 1 : ℝ) / (n - 1 : ℝ)) :
    baskakovRatio 0 1 n (j + s) j y ≤ (4 * (n : ℝ)) / (4 * (n : ℝ) + (s : ℝ) * ((s : ℝ) - 1)) := by
  have hn_cast : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hy_nn : 0 ≤ y := (div_nonneg (Nat.cast_nonneg j) hn1.le).trans hy0
  have h1y : 0 < 1 + y := by linarith
  have hwj : 0 < baskakovWeight 0 1 n j y := baskakovWeight_unit_knot_pos hn hj hy0
  have hprod_le : baskakovRatio 0 1 n (j + s) j y ≤
      ∏ t ∈ Finset.range s, (1 - (t : ℝ) / (2 * (n : ℝ))) := by
    induction s with
    | zero => simp [baskakovRatio_self n j hwj.ne']
    | succ s ih =>
      rw [Finset.prod_range_succ, show j + (s + 1) = (j + s) + 1 by omega,
        baskakovRatio_def, baskakovWeight_unit_succ (by omega) (j + s) (by linarith),
        mul_div_right_comm, ← baskakovRatio_def]
      have hfac_le : (((n + (j + s : ℕ) : ℝ) / ((j + s : ℕ) + 1 : ℝ)) * (y / (1 + y))) ≤
          1 - (s : ℝ) / (2 * (n : ℝ)) := by
        have hy_cross : y * ((n : ℝ) - 1) ≤ (j : ℝ) + 1 := (le_div_iff₀ hn1).mp hy1
        have hrs_pos : 0 < ((j + s : ℕ) : ℝ) + 1 := by positivity
        have hj_le : (j : ℝ) ≤ (n : ℝ) - 2 := by
          have := Nat.cast_le (α := ℝ).mpr hj
          rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at this
        have hnum_le : ((n + (j + s : ℕ) : ℝ) / ((j + s : ℕ) + 1 : ℝ)) * (y / (1 + y)) ≤
            ((n + (j + s : ℕ) : ℝ) * ((j : ℝ) + 1)) /
              ((((j + s : ℕ) : ℝ) + 1) * ((n : ℝ) + (j : ℝ))) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hrs_pos h1y) (by positivity)]
          have hcore : y * ((n : ℝ) + (j : ℝ)) ≤ ((j : ℝ) + 1) * (1 + y) := by linarith
          have hmul := mul_le_mul_of_nonneg_left hcore
            (by positivity : 0 ≤ ((n : ℝ) + ((j + s : ℕ) : ℝ)) * (((j + s : ℕ) : ℝ) + 1))
          linarith
        refine hnum_le.trans ?_
        rw [div_le_iff₀ (by positivity)]
        have hcast : ((j + s : ℕ) : ℝ) = (j : ℝ) + (s : ℝ) := Nat.cast_add j s
        rw [hcast]
        have hjs_le : (j : ℝ) + (s : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hjs
        have hdenom_le : ((j : ℝ) + (s : ℝ) + 1) * ((n : ℝ) + (j : ℝ)) ≤
            2 * (n : ℝ) * ((n : ℝ) - 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
        have hcross : (s : ℝ) / (2 * (n : ℝ)) * (((j : ℝ) + (s : ℝ) + 1) * ((n : ℝ) + (j : ℝ))) ≤
            ((n : ℝ) - 1) * (s : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) s]
        linarith
      have hfac_nn : 0 ≤ (((n + (j + s : ℕ) : ℝ) / ((j + s : ℕ) + 1 : ℝ)) * (y / (1 + y))) := by
        positivity
      exact mul_le_mul (ih (by omega)) hfac_le hfac_nn
        (Finset.prod_nonneg fun t ht ↦ by
          have ht_le : (t : ℝ) ≤ (n : ℝ) := by
            have := Finset.mem_range.mp ht
            exact_mod_cast (by omega : t ≤ n)
          have h2n : (0 : ℝ) < 2 * n := by positivity
          have : (t : ℝ) / (2 * (n : ℝ)) ≤ 1 := (div_le_one h2n).mpr (by linarith)
          linarith)
  have hprod_inv := prod_one_sub_le_inv_prod_one_add hn (by omega : s ≤ n)
  have hsum : ∑ t ∈ Finset.range s, (t : ℝ) / (2 * (n : ℝ)) =
      (s : ℝ) * ((s : ℝ) - 1) / (4 * (n : ℝ)) := by
    rw [← Finset.sum_div]
    have hnat : (∑ t ∈ Finset.range s, t) * 2 = s * (s - 1) := Finset.sum_range_id_mul_two s
    rcases Nat.eq_zero_or_pos s with rfl | hspos
    · simp
    · have hcast : (∑ t ∈ Finset.range s, (t : ℝ)) * 2 = (s : ℝ) * ((s : ℝ) - 1) := by
        have hcast0 : ((∑ t ∈ Finset.range s, t) * 2 : ℝ) = ((s * (s - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_sub hspos, Nat.cast_one] at hcast0
        simpa using hcast0
      have hdiv2 : (∑ t ∈ Finset.range s, (t : ℝ)) / (2 * (n : ℝ)) =
          ((∑ t ∈ Finset.range s, (t : ℝ)) * 2) / (4 * (n : ℝ)) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        ring
      rw [hdiv2, hcast]
  have hdenom_lb := prod_one_add_ge_one_add_sum s (fun t ↦ (t : ℝ) / (2 * (n : ℝ)))
    (fun _ _ ↦ by positivity)
  rw [hsum] at hdenom_lb
  have hden_pos : 0 < 4 * (n : ℝ) + (s : ℝ) * ((s : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos s with rfl | hspos
    · simp; linarith
    · have : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hspos
      positivity
  have hprod_pos : 0 < ∏ t ∈ Finset.range s, (1 + (t : ℝ) / (2 * (n : ℝ))) :=
    Finset.prod_pos fun _ _ ↦ by positivity
  refine hprod_le.trans (hprod_inv.trans ?_)
  rw [inv_eq_one_div, div_le_div_iff₀ hprod_pos hden_pos]
  have hmul4 : 4 * (n : ℝ) + (s : ℝ) * ((s : ℝ) - 1) =
      4 * (n : ℝ) * (1 + (s : ℝ) * ((s : ℝ) - 1) / (4 * (n : ℝ))) := by
    rw [mul_add, mul_div_cancel₀ _ (by positivity)]; ring
  linarith [mul_le_mul_of_nonneg_left hdenom_lb (by positivity : 0 ≤ 4 * (n : ℝ))]

private lemma baskakovRatio_unit_left_decay {n j s : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2)
    (hsj : s ≤ j) {y : ℝ} (hy0 : (j : ℝ) / (n - 1 : ℝ) ≤ y) :
    baskakovRatio 0 1 n (j - s) j y ≤ (4 * (n : ℝ)) / (4 * (n : ℝ) + (s : ℝ) * ((s : ℝ) - 1)) := by
  have hn_cast : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hy_nn : 0 ≤ y := (div_nonneg (Nat.cast_nonneg j) hn1.le).trans hy0
  have h1y : 0 < 1 + y := by linarith
  have hwj : 0 < baskakovWeight 0 1 n j y := baskakovWeight_unit_knot_pos hn hj hy0
  have hprod_le : baskakovRatio 0 1 n (j - s) j y ≤
      (∏ t ∈ Finset.range s, (1 + (t : ℝ) / (2 * (n : ℝ))))⁻¹ := by
    induction s with
    | zero => simp [baskakovRatio_self n j hwj.ne']
    | succ s ih =>
      rw [Finset.prod_range_succ, mul_inv, mul_comm _ (_⁻¹)]
      obtain ⟨r, hr⟩ : ∃ r, j - s = r + 1 := ⟨j - (s + 1), by omega⟩
      have hj_succ : j - (s + 1) = r := by omega
      rw [hj_succ]
      have hwr1 : 0 < baskakovWeight 0 1 n (r + 1) y :=
        baskakovWeight_pos_of_lt zero_lt_one (by omega) (r + 1)
          ((div_pos (Nat.cast_pos.mpr (by omega : 0 < j)) hn1).trans_le hy0)
      have hsplit : baskakovRatio 0 1 n r j y =
          baskakovRatio 0 1 n r (r + 1) y * baskakovRatio 0 1 n (r + 1) j y := by
        simp only [baskakovRatio_def]; rw [div_mul_div_cancel₀ hwr1.ne']
      rw [hsplit]
      have hfac_le : baskakovRatio 0 1 n r (r + 1) y ≤ (1 + (s : ℝ) / (2 * (n : ℝ)))⁻¹ := by
        have hwr : 0 < baskakovWeight 0 1 n r y := by
          rcases Nat.eq_zero_or_pos r with rfl | hrpos
          · rw [baskakovWeight_unit, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero,
              one_mul, inv_pos]
            positivity
          · exact baskakovWeight_pos_of_lt zero_lt_one (by omega) r
              ((div_pos (Nat.cast_pos.mpr (by omega : 0 < j)) hn1).trans_le hy0)
        rw [baskakovRatio_def, div_le_iff₀ hwr1,
          baskakovWeight_unit_succ (by omega) r (by linarith)]
        have hy_cross : (j : ℝ) ≤ y * ((n : ℝ) - 1) := (div_le_iff₀ hn1).mp hy0
        have hr_eq : (r : ℝ) + 1 = (j : ℝ) - (s : ℝ) := by
          have : (r + 1 : ℝ) = ((j - s : ℕ) : ℝ) := by exact_mod_cast hr.symm
          rw [this, Nat.cast_sub (by omega)]
        have hj_le : (j : ℝ) ≤ (n : ℝ) - 2 := by
          have := Nat.cast_le (α := ℝ).mpr hj
          rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at this
        have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
        have hnj_pos : 0 < (n : ℝ) + (j : ℝ) - 1 := by linarith
        have hstep1 : 1 + (s : ℝ) / (2 * (n : ℝ)) ≤
            ((n + r : ℝ) / (r + 1 : ℝ)) * (y / (1 + y)) := by
          have hsub : (((n + r : ℝ) / (r + 1 : ℝ)) * ((j : ℝ) / ((n : ℝ) + (j : ℝ) - 1))) ≤
              ((n + r : ℝ) / (r + 1 : ℝ)) * (y / (1 + y)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ hnj_pos h1y]
            nlinarith
          refine le_trans ?_ hsub
          rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
          have hid : ((n + r : ℝ) * (j : ℝ)) =
              ((r : ℝ) + 1) * ((n : ℝ) + (j : ℝ) - 1) + ((n : ℝ) - 1) * (s : ℝ) := by nlinarith
          rw [hid]
          have hdenom : ((r : ℝ) + 1) * ((n : ℝ) + (j : ℝ) - 1) ≤
              2 * (n : ℝ) * ((n : ℝ) - 1) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) r]
          have hcross : (s : ℝ) / (2 * (n : ℝ)) * (((r : ℝ) + 1) * ((n : ℝ) + (j : ℝ) - 1)) ≤
              ((n : ℝ) - 1) * (s : ℝ) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [Nat.cast_nonneg (α := ℝ) s]
          linarith
        have hmul_step := mul_le_mul_of_nonneg_left hstep1
          (by positivity : 0 ≤ (1 + (s : ℝ) / (2 * (n : ℝ)))⁻¹ * baskakovWeight 0 1 n r y)
        have hcancel : (1 + (s : ℝ) / (2 * (n : ℝ)))⁻¹ * baskakovWeight 0 1 n r y *
            (1 + (s : ℝ) / (2 * (n : ℝ))) = baskakovWeight 0 1 n r y := by
          rw [mul_right_comm, inv_mul_cancel₀ (by positivity), one_mul]
        linarith [show (1 + (s : ℝ) / (2 * (n : ℝ)))⁻¹ * baskakovWeight 0 1 n r y *
            (((n + r : ℝ) / (r + 1 : ℝ)) * (y / (1 + y))) =
          (1 + (s : ℝ) / (2 * (n : ℝ)))⁻¹ *
            (baskakovWeight 0 1 n r y * (((n + r : ℝ) / (r + 1 : ℝ)) * (y / (1 + y)))) by ring]
      have hr1_nn : 0 ≤ baskakovRatio 0 1 n (r + 1) j y :=
        div_nonneg (baskakovWeight_unit_nonneg n (r + 1) hy_nn)
          (baskakovWeight_unit_nonneg n j hy_nn)
      have hih : baskakovRatio 0 1 n (r + 1) j y ≤
          (∏ t ∈ Finset.range s, (1 + (t : ℝ) / (2 * (n : ℝ))))⁻¹ := by
        simpa [hr] using ih (Nat.le_of_succ_le hsj)
      exact mul_le_mul hfac_le hih hr1_nn (by positivity)
  have hsum : ∑ t ∈ Finset.range s, (t : ℝ) / (2 * (n : ℝ)) =
      (s : ℝ) * ((s : ℝ) - 1) / (4 * (n : ℝ)) := by
    rw [← Finset.sum_div]
    have hnat : (∑ t ∈ Finset.range s, t) * 2 = s * (s - 1) := Finset.sum_range_id_mul_two s
    rcases Nat.eq_zero_or_pos s with rfl | hspos
    · simp
    · have hcast : (∑ t ∈ Finset.range s, (t : ℝ)) * 2 = (s : ℝ) * ((s : ℝ) - 1) := by
        have hcast0 : ((∑ t ∈ Finset.range s, t) * 2 : ℝ) = ((s * (s - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_sub hspos, Nat.cast_one] at hcast0
        simpa using hcast0
      have hdiv2 : (∑ t ∈ Finset.range s, (t : ℝ)) / (2 * (n : ℝ)) =
          ((∑ t ∈ Finset.range s, (t : ℝ)) * 2) / (4 * (n : ℝ)) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        ring
      rw [hdiv2, hcast]
  have hdenom_lb := prod_one_add_ge_one_add_sum s (fun t ↦ (t : ℝ) / (2 * (n : ℝ)))
    (fun _ _ ↦ by positivity)
  rw [hsum] at hdenom_lb
  have hden_pos : 0 < 4 * (n : ℝ) + (s : ℝ) * ((s : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos s with rfl | hspos
    · simp; linarith
    · have : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hspos
      positivity
  have hprod_pos : 0 < ∏ t ∈ Finset.range s, (1 + (t : ℝ) / (2 * (n : ℝ))) :=
    Finset.prod_pos fun _ _ ↦ by positivity
  refine hprod_le.trans ?_
  rw [inv_eq_one_div, div_le_div_iff₀ hprod_pos hden_pos]
  have hmul4 : 4 * (n : ℝ) + (s : ℝ) * ((s : ℝ) - 1) =
      4 * (n : ℝ) * (1 + (s : ℝ) * ((s : ℝ) - 1) / (4 * (n : ℝ))) := by
    rw [mul_add, mul_div_cancel₀ _ (by positivity)]; ring
  linarith [mul_le_mul_of_nonneg_left hdenom_lb (by positivity : 0 ≤ 4 * (n : ℝ))]

private lemma four_mul_div_quad_le_two_div_sqrt {n s : ℕ} (hn : 2 ≤ n) (hs : s ≤ n) :
    (4 * (s : ℝ)) / (4 * (n : ℝ) + (s : ℝ) * ((s : ℝ) - 1)) ≤ 2 / Real.sqrt ((n : ℝ) + 1) := by
  have hn_cast : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hs_le : (s : ℝ) ≤ n := Nat.cast_le.mpr hs
  have hs_nn : 0 ≤ (s : ℝ) := Nat.cast_nonneg s
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
  have hden_pos : 0 < 4 * (n : ℝ) + (s : ℝ) * ((s : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos s with rfl | hspos
    · simp; linarith
    · have : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hspos
      positivity
  rw [div_le_div_iff₀ hden_pos hsqrt_pos]
  have hsq : (2 * (s : ℝ) * Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤
      (4 * (n : ℝ) + (s : ℝ) * ((s : ℝ) - 1)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
    have h1 : 4 * (s : ℝ) ^ 2 * ((n : ℝ) + 1) ≤ (3 * (n : ℝ) + (s : ℝ) ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ((s : ℝ) - Real.sqrt (3 * (n : ℝ))),
        sq_nonneg (3 * (n : ℝ) - (s : ℝ) ^ 2)]
    have h2 : 3 * (n : ℝ) + (s : ℝ) ^ 2 ≤ 4 * (n : ℝ) + (s : ℝ) * ((s : ℝ) - 1) := by linarith
    nlinarith [sq_nonneg (3 * (n : ℝ) + (s : ℝ) ^ 2)]
  nlinarith [abs_of_nonneg (by positivity : 0 ≤ 2 * (s : ℝ) * Real.sqrt ((n : ℝ) + 1)),
    abs_of_nonneg hden_pos.le, sq_abs (2 * (s : ℝ) * Real.sqrt ((n : ℝ) + 1)),
    sq_abs (4 * (n : ℝ) + (s : ℝ) * ((s : ℝ) - 1))]

/-- Quantitative first-moment ratio bound `m_{k,n,j}(y) * |k / n - y| ≤ 4 / sqrt (n + 1)` on
`[j/(n-1), (j+1)/(n-1)]` for `n ≥ 2` and `0 ≤ k ≤ n`. -/
theorem baskakovRatio_unit_mul_abs_sub_le {n j k : ℕ} (hn : 2 ≤ n) (hj : j ≤ n - 2)
    (hk : k ≤ n) {y : ℝ}
    (hy0 : (j : ℝ) / (n - 1 : ℝ) ≤ y) (hy1 : y ≤ (j + 1 : ℝ) / (n - 1 : ℝ)) :
    baskakovRatio 0 1 n k j y * |(k : ℝ) / n - y| ≤ 4 / Real.sqrt ((n : ℝ) + 1) := by
  have hn_cast : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hy_nn : 0 ≤ y := (div_nonneg (Nat.cast_nonneg j) hn1.le).trans hy0
  have hy_le1 : y ≤ 1 := by
    have hj1 : (j : ℝ) + 1 ≤ (n : ℝ) - 1 := by
      have := Nat.cast_le (α := ℝ).mpr hj
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at this
      linarith
    exact hy1.trans ((div_le_one hn1).mpr hj1)
  have hrat_le1 : baskakovRatio 0 1 n k j y ≤ 1 :=
    baskakovRatio_le_one zero_lt_one hn hj k (by simpa using hy0) (by simpa using hy1)
  have hrat_nn : 0 ≤ baskakovRatio 0 1 n k j y :=
    baskakovRatio_nonneg zero_lt_one n k j ⟨hy_nn, hy_le1⟩
  have hjy : |(j : ℝ) / n - y| ≤ 2 / Real.sqrt ((n : ℝ) + 1) := by
    have hlow : (j : ℝ) / n ≤ y :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg j) hn1 (by linarith)).trans hy0
    have hhigh : y - (j : ℝ) / n ≤ 2 / (n : ℝ) := by
      have hj_le : (j : ℝ) ≤ (n : ℝ) - 2 := by
        have := Nat.cast_le (α := ℝ).mpr hj
        rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at this
      have hdiff : ((j : ℝ) + 1) / ((n : ℝ) - 1) - (j : ℝ) / n ≤ 2 / (n : ℝ) := by
        rw [div_sub_div _ _ hn1.ne' hn_pos.ne', div_le_div_iff₀ (mul_pos hn1 hn_pos) hn_pos]
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hlow), neg_sub]
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    have h2 : 2 / (n : ℝ) ≤ 2 / Real.sqrt ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ hn_pos hsqrt_pos]
      have hsq : Real.sqrt ((n : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; nlinarith
      nlinarith
    linarith
  have hstep1 : baskakovRatio 0 1 n k j y * |(k : ℝ) / n - (j : ℝ) / n| ≤
      2 / Real.sqrt ((n : ℝ) + 1) := by
    rcases le_total j k with hjk | hkj
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hjk
      have hs : s ≤ n := by omega
      have hdiff : |((j + s : ℕ) : ℝ) / n - (j : ℝ) / n| = (s : ℝ) / n := by
        rw [Nat.cast_add, add_div, add_sub_cancel_left,
          abs_of_nonneg (div_nonneg (Nat.cast_nonneg s) hn_pos.le)]
      rw [hdiff]
      have hdec := baskakovRatio_unit_right_decay hn hj (by omega) hy0 hy1
      calc
        baskakovRatio 0 1 n (j + s) j y * ((s : ℝ) / n) ≤
            ((4 * (n : ℝ)) / (4 * (n : ℝ) + (s : ℝ) * ((s : ℝ) - 1))) * ((s : ℝ) / n) :=
          mul_le_mul_of_nonneg_right hdec (div_nonneg (Nat.cast_nonneg s) hn_pos.le)
        _ = (4 * (s : ℝ)) / (4 * (n : ℝ) + (s : ℝ) * ((s : ℝ) - 1)) := by
          field_simp [hn_pos.ne']
        _ ≤ 2 / Real.sqrt ((n : ℝ) + 1) := four_mul_div_quad_le_two_div_sqrt hn hs
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hkj
      have hs : s ≤ k + s := Nat.le_add_left s k
      have hs_n : s ≤ n := by omega
      have hsub_eq : k + s - s = k := Nat.add_sub_cancel k s
      have hdiff : |(k : ℝ) / n - ((k + s : ℕ) : ℝ) / n| = (s : ℝ) / n := by
        rw [Nat.cast_add, add_div, sub_add_cancel_left, abs_neg,
          abs_of_nonneg (div_nonneg (Nat.cast_nonneg s) hn_pos.le)]
      rw [hdiff]
      have hdec : baskakovRatio 0 1 n k (k + s) y ≤
          (4 * (n : ℝ)) / (4 * (n : ℝ) + (s : ℝ) * ((s : ℝ) - 1)) := by
        simpa [hsub_eq] using baskakovRatio_unit_left_decay hn hj hs hy0
      calc
        baskakovRatio 0 1 n k (k + s) y * ((s : ℝ) / n) ≤
            ((4 * (n : ℝ)) / (4 * (n : ℝ) + (s : ℝ) * ((s : ℝ) - 1))) * ((s : ℝ) / n) :=
          mul_le_mul_of_nonneg_right hdec (div_nonneg (Nat.cast_nonneg s) hn_pos.le)
        _ = (4 * (s : ℝ)) / (4 * (n : ℝ) + (s : ℝ) * ((s : ℝ) - 1)) := by
          field_simp [hn_pos.ne']
        _ ≤ 2 / Real.sqrt ((n : ℝ) + 1) := four_mul_div_quad_le_two_div_sqrt hn hs_n
  have htri : |(k : ℝ) / n - y| ≤ |(k : ℝ) / n - (j : ℝ) / n| + |(j : ℝ) / n - y| :=
    abs_sub_le ((k : ℝ) / n) ((j : ℝ) / n) y
  calc
    baskakovRatio 0 1 n k j y * |(k : ℝ) / n - y| ≤
        baskakovRatio 0 1 n k j y * |(k : ℝ) / n - (j : ℝ) / n| +
          baskakovRatio 0 1 n k j y * |(j : ℝ) / n - y| := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left htri hrat_nn
    _ ≤ 2 / Real.sqrt ((n : ℝ) + 1) + 1 * (2 / Real.sqrt ((n : ℝ) + 1)) :=
      add_le_add hstep1 (mul_le_mul hrat_le1 hjy (abs_nonneg _) zero_le_one)
    _ = 4 / Real.sqrt ((n : ℝ) + 1) := by ring

end NodeBoundsAndMoments

end Papers.arxiv_2312_00247
