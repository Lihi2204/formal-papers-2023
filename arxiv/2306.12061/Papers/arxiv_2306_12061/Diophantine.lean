module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Linero Bas, Víctor Mañosa, Daniel
   Nieves Roldán, "On the accumulation points of non-periodic orbits of a difference equation of
   fourth order", arXiv:2306.12061, https://arxiv.org/abs/2306.12061v1, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127895. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.Dynamics.Torus.KroneckerApprox
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Diophantine Approximation, Kronecker Orbit Density, and Interval Accumulation

This module establishes the Diophantine approximation and one-dimensional Kronecker orbit-density
foundations used to analyze non-periodic solutions of fourth-order max-type difference equations,
together with topological bridges from range density on non-degenerate compact intervals `[a, b]`
to sequence accumulation sets (`MapClusterPt · Filter.atTop f`).

## Main declarations

- `Papers.arxiv_2306_12061.exists_int_abs_mul_sub_lt_one_div`: Dirichlet's Diophantine
  approximation theorem with a real cutoff `1 < N`.
- `Papers.arxiv_2306_12061.infinite_rat_abs_sub_lt_one_div_den_sq`: infinitude of reduced
  rational approximations `|α - q| < 1 / q.den ^ 2` to an irrational real number `α`.
- `Papers.arxiv_2306_12061.exists_coprime_nat_gt_abs_sub_div_lt`: existence of arbitrarily
  large coprime natural numbers `n < m` with `|α - m / n| < ε` for irrational `α > 1`.
- `Papers.arxiv_2306_12061.exists_nat_fract_mul_mem_Ioo`,
  `Papers.arxiv_2306_12061.exists_pos_nat_fract_mul_mem_Ioo`: one-dimensional Kronecker
  approximation in open subintervals `(a, b) ⊆ [0, 1]`.
- `Papers.arxiv_2306_12061.fractShiftSet`, `Papers.arxiv_2306_12061.fractShiftSet_def`,
  `Papers.arxiv_2306_12061.mem_fractShiftSet_iff`: shifted fractional-part forward orbit
  `{Int.fract (s * δ₁ + δ₂) | s : ℕ}` and its membership API.
- `Papers.arxiv_2306_12061.exists_nat_ge_fract_mul_add_mem_Ioo`,
  `Papers.arxiv_2306_12061.exists_nat_ge_fract_sub_mul_mem_Ioo`: shifted Kronecker
  approximation with arbitrarily large natural-number indices `s ≥ N`.
- `Papers.arxiv_2306_12061.closure_fractShiftSet_eq_Icc`,
  `Papers.arxiv_2306_12061.closure_range_fract_sub_mul_eq_Icc`: density of shifted
  fractional-part sequences in `[0, 1]`.
- `Papers.arxiv_2306_12061.dense_in_Icc_pos_of_fract`,
  `Papers.arxiv_2306_12061.dense_in_Icc_neg_of_fract`: density in `[0, x]` and `[-x, 0]` of
  bounded affine-lattice combinations `t_s x + y - s δ`.
- `Papers.arxiv_2306_12061.Icc_subset_mapClusterPt_of_Icc_subset_closure_range`,
  `Papers.arxiv_2306_12061.mapClusterPt_eq_Icc_of_mem_of_dense`: identification of the
  `Filter.atTop` cluster-point set and range closure of `[a, b]`-valued dense sequences when
  `a < b`.

## Source correspondence

Corresponds to `LinManNiev-2023.tex`:

- `\label{Sec_prelim}` (lines 204–213, Dirichlet approximation footnote and reduced-fraction step):
  `exists_int_abs_mul_sub_lt_one_div`, `infinite_rat_abs_sub_lt_one_div_den_sq`,
  `exists_coprime_nat_gt_abs_sub_div_lt`.
- `\label{Kro_Th}` (lines 218–220): `exists_nat_fract_mul_mem_Ioo`,
  `exists_pos_nat_fract_mul_mem_Ioo`.
- `\label{Cor_kro}` (lines 224–226): `fractShiftSet`, `fractShiftSet_def`, `mem_fractShiftSet_iff`,
  `exists_nat_ge_fract_mul_add_mem_Ioo`, `exists_nat_ge_fract_sub_mul_mem_Ioo`,
  `closure_fractShiftSet_eq_Icc`, `closure_range_fract_sub_mul_eq_Icc`.
- `\label{S:mainproof}`,
  `\label{Sec_main}` (interval density and accumulation-set identification):
  `dense_in_Icc_pos_of_fract`, `dense_in_Icc_neg_of_fract`,
  `Icc_subset_mapClusterPt_of_Icc_subset_closure_range`, `mapClusterPt_eq_Icc_of_mem_of_dense`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_12061

section Dirichlet

/-- **Dirichlet's Diophantine approximation theorem** (real parameter form): for every `α : ℝ` and
`N : ℝ` with `1 < N`, there exist integers `x` and `y` with `1 ≤ y ≤ N` and
`|α * y - x| < 1 / N`. -/
theorem exists_int_abs_mul_sub_lt_one_div (α : ℝ) {N : ℝ} (hN : 1 < N) :
    ∃ x y : ℤ, 1 ≤ y ∧ (y : ℝ) ≤ N ∧ |α * (y : ℝ) - (x : ℝ)| < 1 / N := by
  let M : ℕ := ⌊N⌋₊
  have hN_pos : 0 < N := zero_lt_one.trans hN
  have hM_pos : 0 < M := Nat.floor_pos.mpr hN.le
  obtain ⟨x, y, hy_pos, hy_le, habs⟩ := Real.exists_int_int_abs_mul_sub_le α hM_pos
  have hy_le_N : (y : ℝ) ≤ N := by
    calc (y : ℝ) ≤ ((M : ℤ) : ℝ) := Int.cast_le.mpr hy_le
      _ = (M : ℝ) := Int.cast_natCast M
      _ ≤ N := Nat.floor_le hN_pos.le
  have hlt_inv : 1 / ((M : ℝ) + 1) < 1 / N :=
    one_div_lt_one_div_of_lt hN_pos (Nat.lt_floor_add_one N)
  refine ⟨x, y, hy_pos, hy_le_N, ?_⟩
  rw [mul_comm α (y : ℝ)]
  exact habs.trans_lt hlt_inv

/-- **Dirichlet's rational approximation theorem**: for every irrational real number `α`, there are
infinitely many reduced rational numbers `q : ℚ` satisfying `|α - q| < 1 / q.den ^ 2`. -/
theorem infinite_rat_abs_sub_lt_one_div_den_sq {α : ℝ} (hα : Irrational α) :
    {q : ℚ | |α - (q : ℝ)| < 1 / (q.den : ℝ) ^ 2}.Infinite :=
  Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hα

private lemma finite_rat_den_le_and_abs_sub_lt_one (α : ℝ) (B : ℕ) :
    {q : ℚ | q.den ≤ B ∧ |α - (q : ℝ)| < 1}.Finite := by
  let M : ℤ := ⌈(|α| + 1) * (B : ℝ)⌉
  let f : ℚ → ℤ × ℕ := fun q ↦ (q.num, q.den)
  have hf_inj : Function.Injective f := fun q₁ q₂ h ↦
    Rat.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  have hsub : f '' {q : ℚ | q.den ≤ B ∧ |α - (q : ℝ)| < 1} ⊆
      Set.Icc (-M) M ×ˢ Set.Icc 0 B := by
    rintro _ ⟨q, ⟨hden, habs⟩, rfl⟩
    have hq_abs : |(q : ℝ)| ≤ |α| + 1 := by
      have htri : |(q : ℝ)| - |α| ≤ |(q : ℝ) - α| := abs_sub_abs_le_abs_sub (q : ℝ) α
      rw [abs_sub_comm] at htri
      linarith
    have hnum_abs : |(q.num : ℝ)| ≤ (M : ℝ) := by
      have hmul : (q.num : ℝ) = (q : ℝ) * (q.den : ℝ) := by
        rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)]
      calc |(q.num : ℝ)| = |(q : ℝ)| * (q.den : ℝ) := by rw [hmul, abs_mul, Nat.abs_cast]
        _ ≤ (|α| + 1) * (B : ℝ) :=
            mul_le_mul hq_abs (Nat.cast_le.mpr hden) (Nat.cast_nonneg q.den) (by positivity)
        _ ≤ (M : ℝ) := Int.le_ceil _
    have hnum_Icc : q.num ∈ Set.Icc (-M) M := abs_le.mp (by exact_mod_cast hnum_abs)
    exact ⟨hnum_Icc, ⟨Nat.zero_le q.den, hden⟩⟩
  exact ((Set.finite_Icc (-M) M).prod (Set.finite_Icc 0 B)).subset hsub |>.of_finite_image
    hf_inj.injOn

/-- For every irrational real number `α > 1`, cutoff `N : ℕ`, and tolerance `ε > 0`, there exist
coprime natural numbers `m` and `n` with `1 ≤ n`, `N ≤ n`, `n < m`, and `|α - m / n| < ε`. -/
theorem exists_coprime_nat_gt_abs_sub_div_lt {α : ℝ} (hα : Irrational α) (hgt : 1 < α) (N : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m n : ℕ, 1 ≤ n ∧ N ≤ n ∧ n < m ∧ Nat.Coprime m n ∧ |α - (m : ℝ) / (n : ℝ)| < ε := by
  have hδ : 0 < min ε (α - 1) := lt_min hε (sub_pos.mpr hgt)
  obtain ⟨B, hB⟩ := exists_nat_gt (max (N : ℝ) (1 / min ε (α - 1)))
  have hNB : N ≤ B := Nat.cast_le.mp ((le_max_left _ _).trans hB.le)
  have hinv_B : 1 / min ε (α - 1) < (B : ℝ) := (le_max_right _ _).trans_lt hB
  have hB_pos : (0 : ℝ) < B := (one_div_pos.mpr hδ).trans hinv_B
  have hinf := (infinite_rat_abs_sub_lt_one_div_den_sq hα).sdiff
    (finite_rat_den_le_and_abs_sub_lt_one α B)
  obtain ⟨q, hq_sq, hq_not_small⟩ := hinf.nonempty
  have hden_ge_one : (1 : ℝ) ≤ q.den := Nat.one_le_cast.mpr q.pos
  have hq_lt_one : |α - (q : ℝ)| < 1 := by
    have hsq_ge : (1 : ℝ) ≤ (q.den : ℝ) ^ 2 := by nlinarith
    exact hq_sq.trans_le (div_le_one_of_le₀ hsq_ge (by positivity))
  have hB_lt_den : B < q.den := by
    by_contra! hle
    exact hq_not_small ⟨hle, hq_lt_one⟩
  have hden_pos : (0 : ℝ) < q.den := Nat.cast_pos.mpr q.pos
  have hq_close : |α - (q : ℝ)| < min ε (α - 1) := by
    have h1 : 1 / (q.den : ℝ) ^ 2 ≤ 1 / (q.den : ℝ) :=
      one_div_le_one_div_of_le hden_pos (by nlinarith)
    have h2 : 1 / (q.den : ℝ) < 1 / (B : ℝ) :=
      one_div_lt_one_div_of_lt hB_pos (Nat.cast_lt.mpr hB_lt_den)
    have h3 : 1 / (B : ℝ) < min ε (α - 1) := (one_div_lt hB_pos hδ).mpr hinv_B
    exact hq_sq.trans_le h1 |>.trans h2 |>.trans h3
  have hq_gt_one : 1 < (q : ℝ) := by
    have hsub := (abs_lt.mp (hq_close.trans_le (min_le_right _ _))).2
    linarith
  have hq_pos : (0 : ℚ) < q := by exact_mod_cast zero_lt_one.trans hq_gt_one
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  let m : ℕ := q.num.natAbs
  have hm_cast : (m : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
  have hq_eq : (q : ℝ) = (m : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, ← hm_cast, Int.cast_natCast]
  have hn_lt_m : q.den < m := by
    rw [hq_eq, one_lt_div hden_pos] at hq_gt_one
    exact Nat.cast_lt.mp hq_gt_one
  refine ⟨m, q.den, q.pos, hNB.trans hB_lt_den.le, hn_lt_m, q.reduced, ?_⟩
  rw [← hq_eq]
  exact hq_close.trans_le (min_le_left _ _)

end Dirichlet

section Kronecker

private lemma isNonResonantModZ_const_fin_one {δ : ℝ} (hδ : Irrational δ) :
    UnitAddTorus.IsNonResonantModZ (fun _ : Fin 1 ↦ δ) := by
  rw [UnitAddTorus.isNonResonantModZ_iff]
  intro γ hγ m hm
  simp only [Fin.sum_univ_one] at hm
  have hγ0 : γ 0 ≠ 0 := fun h0 ↦ hγ (by ext i; rw [Fin.eq_zero i, h0]; rfl)
  exact hδ.ne_rational m (γ 0) (eq_div_of_mul_eq (Int.cast_ne_zero.mpr hγ0) (by linarith))

private lemma exists_nat_ge_fract_mul_add_mem_Ioo_aux {δ₁ : ℝ} (hδ₁ : Irrational δ₁) (δ₂ : ℝ)
    (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ s : ℕ, N ≤ s ∧ Int.fract ((s : ℝ) * δ₁ + δ₂) ∈ Set.Ioo a b := by
  have hε : 0 < (b - a) / 2 := by linarith
  obtain ⟨r, p, hrp⟩ := UnitAddTorus.exists_nat_abs_add_mul_sub_sub_lt_of_isNonResonantModZ
    (isNonResonantModZ_const_fin_one hδ₁)
    (fun _ : Fin 1 ↦ (N : ℝ) * δ₁ + δ₂) (fun _ : Fin 1 ↦ (a + b) / 2) hε
  have h0 := hrp 0
  let s : ℕ := N + r
  let u : ℝ := (s : ℝ) * δ₁ + δ₂ - (p 0 : ℝ)
  have hu_eq : ((N : ℝ) * δ₁ + δ₂) + (r : ℝ) * δ₁ - (p 0 : ℝ) - (a + b) / 2 = u - (a + b) / 2 := by
    dsimp [u, s]
    push_cast
    ring
  rw [hu_eq, abs_lt] at h0
  have ha_lt_u : a < u := by linarith [h0.1]
  have hu_lt_b : u < b := by linarith [h0.2]
  have hfract : Int.fract ((s : ℝ) * δ₁ + δ₂) = u := by
    have hsub : Int.fract u = Int.fract ((s : ℝ) * δ₁ + δ₂) :=
      Int.fract_sub_intCast ((s : ℝ) * δ₁ + δ₂) (p 0)
    rw [← hsub]
    exact Int.fract_eq_self.mpr ⟨ha.trans ha_lt_u.le, hu_lt_b.trans_le hb⟩
  exact ⟨s, Nat.le_add_right N r, by rw [hfract]; exact ⟨ha_lt_u, hu_lt_b⟩⟩

/-- **Kronecker's one-dimensional approximation theorem** (`ℕ` form): if `δ` is irrational, then for
every open subinterval `(a, b) ⊆ [0, 1]` with `0 ≤ a < b ≤ 1`, there exists `m : ℕ` such that
`Int.fract (m * δ) ∈ Set.Ioo a b`. -/
theorem exists_nat_fract_mul_mem_Ioo {δ a b : ℝ} (hδ : Irrational δ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : ∃ m : ℕ, Int.fract ((m : ℝ) * δ) ∈ Set.Ioo a b := by
  obtain ⟨m, -, hm⟩ := exists_nat_ge_fract_mul_add_mem_Ioo_aux hδ 0 0 ha hab hb
  exact ⟨m, by simpa using hm⟩

/-- **Kronecker's one-dimensional approximation theorem** (positive-multiplier form): if `δ` is
irrational, then for every open subinterval `(a, b) ⊆ [0, 1]` with `0 ≤ a < b ≤ 1`, there exists
`m : ℕ` with `0 < m` and `Int.fract (m * δ) ∈ Set.Ioo a b`. -/
theorem exists_pos_nat_fract_mul_mem_Ioo {δ a b : ℝ} (hδ : Irrational δ) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) : ∃ m : ℕ, 0 < m ∧ Int.fract ((m : ℝ) * δ) ∈ Set.Ioo a b := by
  obtain ⟨m, hm_ge, hm⟩ := exists_nat_ge_fract_mul_add_mem_Ioo_aux hδ 0 1 ha hab hb
  exact ⟨m, hm_ge, by simpa using hm⟩

/-- Shifted fractional-part orbit `{Int.fract (s * δ₁ + δ₂) | s : ℕ}` associated with step `δ₁ : ℝ`
and shift `δ₂ : ℝ`. -/
noncomputable def fractShiftSet (δ₁ δ₂ : ℝ) : Set ℝ :=
  Set.range fun s : ℕ ↦ Int.fract ((s : ℝ) * δ₁ + δ₂)

/-- Definitional formula for `Papers.arxiv_2306_12061.fractShiftSet`. -/
lemma fractShiftSet_def (δ₁ δ₂ : ℝ) :
    fractShiftSet δ₁ δ₂ = Set.range fun s : ℕ ↦ Int.fract ((s : ℝ) * δ₁ + δ₂) :=
  rfl

/-- Membership characterization for `Papers.arxiv_2306_12061.fractShiftSet δ₁ δ₂`. -/
@[simp, grind =]
lemma mem_fractShiftSet_iff {δ₁ δ₂ x : ℝ} :
    x ∈ fractShiftSet δ₁ δ₂ ↔ ∃ s : ℕ, Int.fract ((s : ℝ) * δ₁ + δ₂) = x :=
  Iff.rfl

/-- Shifted Kronecker approximation with arbitrarily large index: if `δ₁` is irrational, then for
every `δ₂ : ℝ`, cutoff `N : ℕ`, and open subinterval `(a, b) ⊆ [0, 1]` with `0 ≤ a < b ≤ 1`, there
exists `s : ℕ` with `N ≤ s` and `Int.fract (s * δ₁ + δ₂) ∈ Set.Ioo a b`. -/
theorem exists_nat_ge_fract_mul_add_mem_Ioo {δ₁ : ℝ} (hδ₁ : Irrational δ₁) (δ₂ : ℝ) (N : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ s : ℕ, N ≤ s ∧ Int.fract ((s : ℝ) * δ₁ + δ₂) ∈ Set.Ioo a b :=
  exists_nat_ge_fract_mul_add_mem_Ioo_aux hδ₁ δ₂ N ha hab hb

/-- Sign-flipped shifted Kronecker approximation with arbitrarily large index: if `δ₁` is
irrational, then for every `δ₂ : ℝ`, cutoff `N : ℕ`, and open subinterval `(a, b) ⊆ [0, 1]` with
`0 ≤ a < b ≤ 1`, there exists `s : ℕ` with `N ≤ s` and `Int.fract (δ₂ - s * δ₁) ∈ Set.Ioo a b`. -/
theorem exists_nat_ge_fract_sub_mul_mem_Ioo {δ₁ : ℝ} (hδ₁ : Irrational δ₁) (δ₂ : ℝ) (N : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ s : ℕ, N ≤ s ∧ Int.fract (δ₂ - (s : ℝ) * δ₁) ∈ Set.Ioo a b := by
  obtain ⟨s, hs_ge, hs_mem⟩ := exists_nat_ge_fract_mul_add_mem_Ioo hδ₁.neg δ₂ N ha hab hb
  refine ⟨s, hs_ge, ?_⟩
  rwa [show δ₂ - (s : ℝ) * δ₁ = (s : ℝ) * (-δ₁) + δ₂ by ring]

/-- Shifted Kronecker density in `[0, 1]`: for irrational `δ₁` and arbitrary `δ₂ : ℝ`, the closure
of `Papers.arxiv_2306_12061.fractShiftSet δ₁ δ₂` equals `Set.Icc 0 1`. -/
theorem closure_fractShiftSet_eq_Icc {δ₁ : ℝ} (hδ₁ : Irrational δ₁) (δ₂ : ℝ) :
    closure (fractShiftSet δ₁ δ₂) = Set.Icc 0 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ isClosed_Icc
    rintro x ⟨s, rfl⟩
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  · rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    refine closure_minimal ?_ isClosed_closure
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let a : ℝ := max 0 (x - ε)
    let b : ℝ := min 1 (x + ε)
    have ha : 0 ≤ a := le_max_left 0 (x - ε)
    have hb : b ≤ 1 := min_le_left 1 (x + ε)
    have hab : a < b :=
      (max_lt hx.1 (sub_lt_self x hε)).trans (lt_min hx.2 (lt_add_of_pos_right x hε))
    obtain ⟨s, -, hs⟩ := exists_nat_ge_fract_mul_add_mem_Ioo hδ₁ δ₂ 0 ha hab hb
    refine ⟨Int.fract ((s : ℝ) * δ₁ + δ₂), ⟨s, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [le_max_right 0 (x - ε), hs.1], by linarith [min_le_right 1 (x + ε), hs.2]⟩

/-- Sign-flipped shifted Kronecker density in `[0, 1]`: for irrational `δ₁` and arbitrary `δ₂ : ℝ`,
the closure of `{Int.fract (δ₂ - s * δ₁) | s : ℕ}` equals `Set.Icc 0 1`. -/
theorem closure_range_fract_sub_mul_eq_Icc {δ₁ : ℝ} (hδ₁ : Irrational δ₁) (δ₂ : ℝ) :
    closure (Set.range fun s : ℕ ↦ Int.fract (δ₂ - (s : ℝ) * δ₁)) = Set.Icc 0 1 := by
  have heq : (Set.range fun s : ℕ ↦ Int.fract (δ₂ - (s : ℝ) * δ₁)) = fractShiftSet (-δ₁) δ₂ := by
    rw [fractShiftSet_def]
    congr 1 with s
    congr 1
    ring
  rw [heq]
  exact closure_fractShiftSet_eq_Icc hδ₁.neg δ₂

end Kronecker

section IntervalDensity

private lemma dense_in_Icc_pos_of_fract_int {x y δ : ℝ} {t : ℕ → ℤ} (hx : 0 < x)
    (hδ : Irrational (δ / x))
    (hbdd : ∀ s : ℕ, 0 ≤ (t s : ℝ) * x + y - (s : ℝ) * δ ∧
      (t s : ℝ) * x + y - (s : ℝ) * δ ≤ x) :
    Set.Icc 0 x ⊆ closure (Set.range fun s : ℕ ↦ (t s : ℝ) * x + y - (s : ℝ) * δ) := by
  rw [← closure_Ioo hx.ne]
  refine closure_minimal ?_ isClosed_closure
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hz0 : 0 < z / x := div_pos hz.1 hx
  have hz1 : z / x < 1 := (div_lt_one hx).mpr hz.2
  have hεx : 0 < ε / x := div_pos hε hx
  let a : ℝ := max 0 (z / x - ε / x)
  let b : ℝ := min 1 (z / x + ε / x)
  have ha : 0 ≤ a := le_max_left 0 _
  have hb : b ≤ 1 := min_le_left 1 _
  have hab : a < b :=
    (max_lt hz0 (sub_lt_self _ hεx)).trans (lt_min hz1 (lt_add_of_pos_right _ hεx))
  obtain ⟨s, -, hs⟩ := exists_nat_ge_fract_sub_mul_mem_Ioo hδ (y / x) 0 ha hab hb
  let u : ℝ := (t s : ℝ) * x + y - (s : ℝ) * δ
  have hu_div : u / x = (t s : ℝ) + (y / x - (s : ℝ) * (δ / x)) := by
    dsimp [u]
    field_simp [hx.ne']
    ring
  have hfract_u : Int.fract (u / x) = Int.fract (y / x - (s : ℝ) * (δ / x)) := by
    rw [hu_div, Int.fract_intCast_add]
  have hfract_pos : 0 < Int.fract (u / x) := by
    rw [hfract_u]
    exact ha.trans_lt hs.1
  have hu_nonneg : 0 ≤ u / x := div_nonneg (hbdd s).1 hx.le
  have hu_le_one : u / x ≤ 1 := (div_le_one hx).mpr (hbdd s).2
  have hu_ne_one : u / x ≠ 1 := by
    intro h1
    rw [h1, Int.fract_one] at hfract_pos
    exact lt_irrefl 0 hfract_pos
  have hu_eq_fract : u / x = Int.fract (y / x - (s : ℝ) * (δ / x)) := by
    rw [← hfract_u]
    exact (Int.fract_eq_self.mpr ⟨hu_nonneg, lt_of_le_of_ne hu_le_one hu_ne_one⟩).symm
  have hu_Ioo : z / x - ε / x < u / x ∧ u / x < z / x + ε / x := by
    rw [hu_eq_fract]
    exact ⟨(le_max_right 0 _).trans_lt hs.1, hs.2.trans_le (min_le_right 1 _)⟩
  have hlt1 : z - ε < u := by
    have hm := mul_lt_mul_of_pos_right hu_Ioo.1 hx
    rwa [sub_mul, div_mul_cancel₀ _ hx.ne', div_mul_cancel₀ _ hx.ne', div_mul_cancel₀ _ hx.ne']
      at hm
  have hlt2 : u < z + ε := by
    have hm := mul_lt_mul_of_pos_right hu_Ioo.2 hx
    rwa [add_mul, div_mul_cancel₀ _ hx.ne', div_mul_cancel₀ _ hx.ne', div_mul_cancel₀ _ hx.ne']
      at hm
  refine ⟨u, ⟨s, rfl⟩, ?_⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- If `x > 0`, `δ / x` is irrational, and `t : ℕ → ℕ` keeps `(t s) * x + y - s * δ` inside
`[0, x]` for every `s : ℕ`, then `Set.Icc 0 x` is contained in the closure of the range of
`s ↦ (t s) * x + y - s * δ`. -/
theorem dense_in_Icc_pos_of_fract {x y δ : ℝ} {t : ℕ → ℕ} (hx : 0 < x)
    (hδ : Irrational (δ / x))
    (hbdd : ∀ s : ℕ, 0 ≤ (t s : ℝ) * x + y - (s : ℝ) * δ ∧
      (t s : ℝ) * x + y - (s : ℝ) * δ ≤ x) :
    Set.Icc 0 x ⊆ closure (Set.range fun s : ℕ ↦ (t s : ℝ) * x + y - (s : ℝ) * δ) := by
  simpa only [Int.cast_natCast] using
    dense_in_Icc_pos_of_fract_int (t := fun s ↦ (t s : ℤ)) hx hδ
      (fun s ↦ by simpa only [Int.cast_natCast] using hbdd s)

/-- If `x > 0`, `δ / x` is irrational, and `t : ℕ → ℤ` keeps `(t n) * x + c - n * δ` inside
`[-x, 0]` for every `n : ℕ`, then `Set.Icc (-x) 0` is contained in the closure of the range of
`n ↦ (t n) * x + c - n * δ`. -/
theorem dense_in_Icc_neg_of_fract {x c δ : ℝ} {t : ℕ → ℤ} (hx : 0 < x)
    (hδ : Irrational (δ / x))
    (hbdd : ∀ n : ℕ, -x ≤ (t n : ℝ) * x + c - (n : ℝ) * δ ∧
      (t n : ℝ) * x + c - (n : ℝ) * δ ≤ 0) :
    Set.Icc (-x) 0 ⊆ closure (Set.range fun n : ℕ ↦ (t n : ℝ) * x + c - (n : ℝ) * δ) := by
  have hpos : Set.Icc 0 x ⊆
      closure (Set.range fun n : ℕ ↦ ((t n + 1 : ℤ) : ℝ) * x + c - (n : ℝ) * δ) := by
    refine dense_in_Icc_pos_of_fract_int hx hδ fun n ↦ ?_
    have hn := hbdd n
    push_cast
    exact ⟨by linarith [hn.1], by linarith [hn.2]⟩
  intro z hz
  have hzx : z + x ∈ Set.Icc 0 x := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hcl := hpos hzx
  rw [Metric.mem_closure_iff] at hcl ⊢
  intro ε hε
  obtain ⟨w, ⟨n, rfl⟩, hw⟩ := hcl ε hε
  refine ⟨(t n : ℝ) * x + c - (n : ℝ) * δ, ⟨n, rfl⟩, ?_⟩
  rw [Real.dist_eq] at hw ⊢
  convert hw using 2
  push_cast
  ring

/-- Every point of a non-degenerate compact interval `[a, b]` (`a < b`) contained in the range
closure of a sequence `f : ℕ → ℝ` is an accumulation point (`MapClusterPt · Filter.atTop f`) of
`f`. -/
theorem Icc_subset_mapClusterPt_of_Icc_subset_closure_range {f : ℕ → ℝ} {a b : ℝ} (hab : a < b)
    (hdense : Set.Icc a b ⊆ closure (Set.range f)) :
    Set.Icc a b ⊆ {x : ℝ | MapClusterPt x Filter.atTop f} := by
  intro x hx
  rw [Set.mem_ofPred_eq, mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨ε, hε, hball_sub⟩ := Metric.mem_nhds_iff.mp hs
  rw [Filter.frequently_atTop]
  intro N
  let c : ℝ := max a (x - ε / 2)
  let d : ℝ := min b (x + ε / 2)
  have hc_lt_d : c < d :=
    max_lt (lt_min hab (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))
  let F : Set ℝ := f '' Set.Iio N
  have hF_fin : F.Finite := (Set.finite_Iio N).image f
  obtain ⟨y, hy_Ioo, hy_notF⟩ := ((Set.Ioo_infinite hc_lt_d).sdiff hF_fin).nonempty
  have hy_Icc : y ∈ Set.Icc a b :=
    ⟨(le_max_left a _).trans hy_Ioo.1.le, hy_Ioo.2.le.trans (min_le_left b _)⟩
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right a _).trans_lt hy_Ioo.1],
      by linarith [hy_Ioo.2.trans_le (min_le_right b _)]⟩
  have hU_open : IsOpen (Metric.ball x ε ∩ Fᶜ) :=
    Metric.isOpen_ball.inter hF_fin.isClosed.isOpen_compl
  obtain ⟨_, ⟨hfn_ball, hfn_notF⟩, n, rfl⟩ :=
    mem_closure_iff.mp (hdense hy_Icc) (Metric.ball x ε ∩ Fᶜ) hU_open ⟨hy_ball, hy_notF⟩
  have hN_le : N ≤ n := by
    by_contra! hlt
    exact hfn_notF ⟨n, hlt, rfl⟩
  exact ⟨n, hN_le, hball_sub hfn_ball⟩

/-- If `a < b`, every term of `f : ℕ → ℝ` lies in `Set.Icc a b`, and `Set.Icc a b` is contained in
`closure (Set.range f)`, then both `{x : ℝ | MapClusterPt x Filter.atTop f}` and
`closure (Set.range f)` equal `Set.Icc a b`. -/
theorem mapClusterPt_eq_Icc_of_mem_of_dense {f : ℕ → ℝ} {a b : ℝ} (hab : a < b)
    (hmem : ∀ n : ℕ, f n ∈ Set.Icc a b) (hdense : Set.Icc a b ⊆ closure (Set.range f)) :
    {x : ℝ | MapClusterPt x Filter.atTop f} = Set.Icc a b ∧
      closure (Set.range f) = Set.Icc a b := by
  have hcl : closure (Set.range f) = Set.Icc a b :=
    Set.Subset.antisymm (closure_minimal (Set.range_subset_iff.mpr hmem) isClosed_Icc) hdense
  refine ⟨Set.Subset.antisymm ?_ (Icc_subset_mapClusterPt_of_Icc_subset_closure_range hab hdense),
    hcl⟩
  intro x hx
  rw [← hcl, mem_closure_iff]
  intro U hU hxU
  obtain ⟨n, hn⟩ := (mapClusterPt_iff_frequently.mp hx U (hU.mem_nhds hxU)).exists
  exact ⟨f n, hn, n, rfl⟩

end IntervalDensity

end Papers.arxiv_2306_12061
