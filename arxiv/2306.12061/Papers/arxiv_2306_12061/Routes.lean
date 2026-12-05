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

public import Papers.arxiv_2306_12061.Cases

/-!
# Route Evolution, Affine-Lattice Orbit Terms, and Negative-Branch Bounds

This module formalizes the single-route and multi-route evolution `C_4 → C_4` for non-degenerate
canonical configurations `IsCaseC4 q` (`q 2 < q 3`), the cumulative step-count and
subtraction-count streams `(c4RouteTime, c4RouteCumSub)`, the rational-parameter periodicity formula
`10 * p + 11 * q`, the positive affine-lattice orbit lemma and global non-positive orbit lower
bound for arbitrary `IsCaseC4` tuples, and the negative-branch affine-lattice partition theorems for
$$x_{n+4} = \max\{x_{n+3}, x_{n+2}, x_{n+1}, 0\} - x_n$$
from Antonio Linero Bas, Víctor Mañosa, and Daniel Nieves Roldán, *On the accumulation points of
non-periodic orbits of a difference equation of fourth order*
(`LinManNiev-2023.tex`, Sections 2–4).

## Main declarations

- **Single-route evolution `C_4 → C_4` (`q 2 < q 3`)**: `IsCaseC4.iterate_twenty_two`,
  `c4RouteC3Visits`, `c4RouteC3Visits_le_iff`, `c4RouteC3Visits_eq_zero_iff`,
  `c4RouteC3Visits_pos_iff`, `lt_c4RouteC3Visits_iff`, `IsCaseC4.iterate_twenty_two_add_eleven_mul`,
  `IsCaseC4.c3_loop_step_spec`, `IsCaseC4.c2_entry_spec`, `IsCaseC4.c3_nonneg_mem_orbit`,
  `IsCaseC4.post_c2_step_spec`, `c4RouteC1Visits`, `c4RouteC1Visits_le_iff`,
  `c4RouteC1Visits_eq_zero_iff`, `c4RouteC1Visits_pos_iff`, `lt_c4RouteC1Visits_iff`,
  `IsCaseC4.iterate_thirty_two_add_eleven_mul`, `IsCaseC4.c1_loop_step_spec`,
  `IsCaseC4.c1_nonneg_mem_orbit`, `c4RouteSub`, `c4RouteLen`, `c4RouteNext`, `c4RouteNext_eq`,
  `IsCaseC4.isCaseC4_c4RouteNext`, `IsCaseC4.nonpos_orbit_mem_Icc_lt_c4RouteLen`.
- **Iterated route stream (`r : ℕ`)**: `c4RouteIter`, `c4RouteTime`, `c4RouteCumSub`,
  `c4RouteTime_eq_ten_mul_add_eleven_mul`, `strictMono_c4RouteTime`,
  `twenty_one_mul_le_c4RouteTime`, `thirty_two_mul_le_c4RouteTime`, `strictMono_c4RouteCumSub`,
  `le_c4RouteCumSub`, `maxDiff4Homeomorph_iterate_c4RouteTime`, `IsCaseC4.isCaseC4_c4RouteIter`,
  `IsCaseC4.c4RouteIter_eq`, `IsCaseC4.isCaseC5_c4RouteTime_add_eleven`,
  `IsCaseC4.isCaseC2_c4RouteTime_add_c2`,
  `IsCaseC4.c4RouteCumSub_bounds_of_c4RouteC1Visits_eq_zero`,
  `IsCaseC4.exists_isCaseC1_and_c2_pos_of_c4RouteC1Visits_pos`,
  `IsCaseC4.c4RouteCumSub_bounds_of_c4RouteC3Visits_eq_zero`,
  `IsCaseC4.isCaseC3_c4RouteTime_add_twenty_two_of_c4RouteC3Visits_pos`.
- **Affine-lattice orbit membership, non-positive orbit bounds, and `10p + 11q` periodicity**:
  `exists_nat_le_linear_comb_mem_orbit_of_isCaseC4`, `nonpos_orbit_mem_Icc_of_isCaseC4`,
  `nonpos_orbit_mem_Icc_min_sub_of_isCaseC4`,
  `periodic_maxDiff4Orbit_ten_mul_add_eleven_mul_of_le_of_isCaseC4`,
  `periodic_maxDiff4Orbit_ten_mul_add_eleven_mul_of_isCaseC4`,
  `isPeriodicMaxDiff4_of_ten_mul_add_eleven_mul_of_le_of_isCaseC4`,
  `isPeriodicMaxDiff4_of_ten_mul_add_eleven_mul_of_isCaseC4`.
- **Negative-branch affine-lattice partitions**: `exists_neg_c1_partition_of_isCaseC4`,
  `exists_neg_c3_partition_of_isCaseC4`.

## Source correspondence

Corresponds to `LinManNiev-2023.tex`:
- Section 2 (`lines 212–214`, `[Lin, Prop. 3.7]` period `10p + 11q` for rational `C_4` tuples):
  `periodic_maxDiff4Orbit_ten_mul_add_eleven_mul_of_le_of_isCaseC4`,
  `periodic_maxDiff4Orbit_ten_mul_add_eleven_mul_of_isCaseC4`,
  `isPeriodicMaxDiff4_of_ten_mul_add_eleven_mul_of_le_of_isCaseC4`,
  `isPeriodicMaxDiff4_of_ten_mul_add_eleven_mul_of_isCaseC4`.
- Section 3, `\label{Remark2}` (`lines 228–306`, routes `R_1`–`R_4`,
  intermediate `C_3` and `C_1` states and non-positive / non-negative terms, and cumulative route
  evolution): `IsCaseC4.iterate_twenty_two`, `c4RouteC3Visits`, `IsCaseC4.c3_loop_step_spec`,
  `IsCaseC4.c2_entry_spec`, `IsCaseC4.c3_nonneg_mem_orbit`, `IsCaseC4.post_c2_step_spec`,
  `c4RouteC1Visits`, `IsCaseC4.c1_loop_step_spec`, `IsCaseC4.c1_nonneg_mem_orbit`, `c4RouteSub`,
  `c4RouteLen`, `c4RouteNext`, `c4RouteNext_eq`, `IsCaseC4.isCaseC4_c4RouteNext`, `c4RouteIter`,
  `c4RouteTime`, `c4RouteCumSub`, `IsCaseC4.c4RouteIter_eq`.
- Section 4.1, `\label{Claim}` (`lines 314–318`, existence of `t ≤ s` with
  `t x + y - s (w - z) ∈ [0, x]` in the orbit): `exists_nat_le_linear_comb_mem_orbit_of_isCaseC4`.
- Section 4.2, `\label{Table_negative}` and `\label{L:claim2}` (`lines 332–356`, non-positive route
  terms and `[\min\{-z, w - x\}, 0]` bound): `IsCaseC4.nonpos_orbit_mem_Icc_lt_c4RouteLen`,
  `nonpos_orbit_mem_Icc_of_isCaseC4`, `nonpos_orbit_mem_Icc_min_sub_of_isCaseC4`.
- Section 4.2.1 (`lines 383–446`, zero-visit and positive-visit route characterizations for `C_1`
  and `C_3`): `IsCaseC4.c4RouteCumSub_bounds_of_c4RouteC1Visits_eq_zero`,
  `IsCaseC4.exists_isCaseC1_and_c2_pos_of_c4RouteC1Visits_pos`,
  `IsCaseC4.c4RouteCumSub_bounds_of_c4RouteC3Visits_eq_zero`,
  `IsCaseC4.isCaseC3_c4RouteTime_add_twenty_two_of_c4RouteC3Visits_pos`.
- Sections 4.2.2–4.2.3, `\label{ss:negativosA}` and `\label{ss:negativosB}` (`lines 450–541`,
  affine-lattice embeddings into `[-x, 0]` for `C_1` and `C_3` negative branches):
  `exists_neg_c1_partition_of_isCaseC4`, `exists_neg_c3_partition_of_isCaseC4`.

## Formalization Notes

None for the results formalized in this module (note that the prose remarks `\label{Remark1}` and
`\label{Remark2}` state `y - j(w - z) ≥ 0` from the `R_4` display where `c4RouteC1Visits = 0`; when
`c4RouteC1Visits > 0`, the remaining intermediate non-negative terms carry coefficient `t + 1` on
`x`, as formalized in `IsCaseC4.c3_nonneg_mem_orbit` and `IsCaseC4.c1_nonneg_mem_orbit` and used to
prove `\label{Claim}` in `exists_nat_le_linear_comb_mem_orbit_of_isCaseC4`).
-/

@[expose] public section

namespace Papers.arxiv_2306_12061

/-! ### Single-route evolution `C_4 → C_4` for `IsCaseC4 q` with `q 2 < q 3` -/
section SingleRoute
private lemma vec_eq_of_one {x y₁ y₂ z w : ℝ} (h : y₁ = y₂) :
    (!₂[x, y₁, z, w] : EuclideanSpace ℝ (Fin 4)) = !₂[x, y₂, z, w] := h ▸ rfl
private lemma vec_eq_of_three {x y z w₁ w₂ : ℝ} (h : w₁ = w₂) :
    (!₂[x, y, z, w₁] : EuclideanSpace ℝ (Fin 4)) = !₂[x, y, z, w₂] := h ▸ rfl
private lemma orbit_coord_one_mem_range (p : EuclideanSpace ℝ (Fin 4)) (n : ℕ) :
    (maxDiff4Homeomorph^[n] p) 1 ∈ Set.range (maxDiff4Orbit p) :=
  ⟨n + 1, by rw [maxDiff4Homeomorph_iterate_eq_vec p n, euclidean_fin4_vec_one]⟩
private lemma orbit_coord_three_mem_range (p : EuclideanSpace ℝ (Fin 4)) (n : ℕ) :
    (maxDiff4Homeomorph^[n] p) 3 ∈ Set.range (maxDiff4Orbit p) :=
  ⟨n + 3, by rw [maxDiff4Homeomorph_iterate_eq_vec p n, euclidean_fin4_vec_three]⟩
/-- After `22` iterations (`C_4 → C_5` followed by `11` steps from `C_5`), any tuple `q` in
`IsCaseC4` evolves to `!₂[q 0, q 2, q 3, q 1]`. -/
theorem IsCaseC4.iterate_twenty_two {q : EuclideanSpace ℝ (Fin 4)} (hq : IsCaseC4 q) :
    maxDiff4Homeomorph^[22] q = !₂[q 0, q 2, q 3, q 1] := by
  rw [show (22 : ℕ) = 11 + 11 by rfl, Function.iterate_add_apply,
    hq.isCaseC5_iterate_eleven.iterate_eleven, hq.iterate_eleven,
    euclidean_fin4_vec_zero, euclidean_fin4_vec_one, euclidean_fin4_vec_two,
    euclidean_fin4_vec_three]
  exact vec_eq_of_three (by ring)
/-- Number of `IsCaseC3` visits along the single `C_4 → C_4` route starting at `q`, equal to `0`
when `q 1 ≤ q 3 - q 2` and to the least `k ≥ 1` with `q 1 - k * (q 3 - q 2) ≤ q 3 - q 2` when
`q 1 > q 3 - q 2` (for `q 2 < q 3`). -/
noncomputable def c4RouteC3Visits (q : EuclideanSpace ℝ (Fin 4)) : ℕ :=
  ⌈(q 1 - (q 3 - q 2)) / (q 3 - q 2)⌉₊
lemma c4RouteC3Visits_def (q : EuclideanSpace ℝ (Fin 4)) :
    c4RouteC3Visits q = ⌈(q 1 - (q 3 - q 2)) / (q 3 - q 2)⌉₊ := rfl
/-- Order characterization of `c4RouteC3Visits q` when `q 2 < q 3`. -/
theorem c4RouteC3Visits_le_iff {q : EuclideanSpace ℝ (Fin 4)} (hlt : q 2 < q 3) {m : ℕ} :
    c4RouteC3Visits q ≤ m ↔ q 1 - (m : ℝ) * (q 3 - q 2) ≤ q 3 - q 2 := by
  rw [c4RouteC3Visits_def, Nat.ceil_le, div_le_iff₀ (sub_pos.mpr hlt)]
  constructor <;> intro h <;> linarith
/-- Zero-visit characterization for `c4RouteC3Visits q` when `q 2 < q 3`. -/
theorem c4RouteC3Visits_eq_zero_iff {q : EuclideanSpace ℝ (Fin 4)} (hlt : q 2 < q 3) :
    c4RouteC3Visits q = 0 ↔ q 1 ≤ q 3 - q 2 := by
  simpa using c4RouteC3Visits_le_iff hlt (m := 0)
/-- Positive-visit characterization for `c4RouteC3Visits q` when `q 2 < q 3`. -/
theorem c4RouteC3Visits_pos_iff {q : EuclideanSpace ℝ (Fin 4)} (hlt : q 2 < q 3) :
    0 < c4RouteC3Visits q ↔ q 3 - q 2 < q 1 := by
  rw [Nat.pos_iff_ne_zero, not_iff_comm, c4RouteC3Visits_eq_zero_iff hlt, not_lt]
/-- Strict-index characterization `j < c4RouteC3Visits q` when `q 2 < q 3`. -/
theorem lt_c4RouteC3Visits_iff {q : EuclideanSpace ℝ (Fin 4)} (hlt : q 2 < q 3) {j : ℕ} :
    j < c4RouteC3Visits q ↔ q 3 - q 2 < q 1 - (j : ℝ) * (q 3 - q 2) := by
  rw [← not_le, c4RouteC3Visits_le_iff hlt, not_le]
/-- Along the `C_3`-loop phase (`m ≤ c4RouteC3Visits q`), step `22 + 11 * m` equals
`!₂[q 0, q 2, q 3, q 1 - m * (q 3 - q 2)]`. -/
theorem IsCaseC4.iterate_twenty_two_add_eleven_mul {q : EuclideanSpace ℝ (Fin 4)}
    (hq : IsCaseC4 q) (hlt : q 2 < q 3) {m : ℕ} (hm : m ≤ c4RouteC3Visits q) :
    maxDiff4Homeomorph^[22 + 11 * m] q = !₂[q 0, q 2, q 3, q 1 - (m : ℝ) * (q 3 - q 2)] := by
  rcases m.eq_zero_or_pos with rfl | hm_pos
  · simpa using hq.iterate_twenty_two
  · rcases isCaseC4_iff.mp hq with ⟨h03, h31, _, h2⟩
    have hu_gt : q 3 - q 2 < q 1 := (c4RouteC3Visits_pos_iff hlt).mp (lt_of_lt_of_le hm_pos hm)
    have hc3_22 : IsCaseC3 !₂[q 0, q 2, q 3, q 1] := by
      rw [isCaseC3_vec]; exact ⟨h03, max_le hlt.le h31, h2, by linarith, by linarith⟩
    have hlt_pred := (lt_c4RouteC3Visits_iff hlt).mp (by omega : m - 1 < c4RouteC3Visits q)
    rw [Nat.cast_sub hm_pos, Nat.cast_one] at hlt_pred
    have hm_bound : (m : ℝ) * (q 3 - q 2) ≤ q 1 := by linarith
    rw [Nat.add_comm 22 (11 * m), Function.iterate_add_apply, hq.iterate_twenty_two]
    simpa using hc3_22.iterate_eleven_mul hm_bound
/-- Each `C_3` visit `j < c4RouteC3Visits q` places `maxDiff4Homeomorph^[22 + 11 * j] q` in
`IsCaseC3`, emits non-positive orbit values `(q 1 - j * (q 3 - q 2)) - q 3` and
`q 3 - q 2 - (q 1 - j * (q 3 - q 2))` in `Set.Icc (-q 2) 0`, and keeps the next coordinate
`q 1 - (j + 1) * (q 3 - q 2)` non-negative. -/
theorem IsCaseC4.c3_loop_step_spec {q : EuclideanSpace ℝ (Fin 4)} (hq : IsCaseC4 q)
    (hlt : q 2 < q 3) {j : ℕ} (hj : j < c4RouteC3Visits q) :
    let r := maxDiff4Homeomorph^[22 + 11 * j] q
    r = !₂[q 0, q 2, q 3, q 1 - (j : ℝ) * (q 3 - q 2)] ∧ IsCaseC3 r ∧
      maxDiff4Orbit q (22 + 11 * j + 6) = (q 1 - (j : ℝ) * (q 3 - q 2)) - q 3 ∧
      (q 1 - (j : ℝ) * (q 3 - q 2)) - q 3 ∈ Set.Icc (-q 2) 0 ∧
      maxDiff4Orbit q (22 + 11 * j + 7) = q 3 - q 2 - (q 1 - (j : ℝ) * (q 3 - q 2)) ∧
      q 3 - q 2 - (q 1 - (j : ℝ) * (q 3 - q 2)) ∈ Set.Icc (-q 2) 0 ∧
      0 ≤ q 1 - ((j + 1 : ℕ) : ℝ) * (q 3 - q 2) := by
  rcases isCaseC4_iff.mp hq with ⟨h03, h31, _, h2⟩
  have hgt : q 3 - q 2 < q 1 - (j : ℝ) * (q 3 - q 2) := (lt_c4RouteC3Visits_iff hlt).mp hj
  have hj_nonneg := mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr hlt.le)
  have hr_eq := hq.iterate_twenty_two_add_eleven_mul hlt hj.le
  have hc3 : IsCaseC3 (maxDiff4Homeomorph^[22 + 11 * j] q) := by
    rw [hr_eq, isCaseC3_vec]
    exact ⟨h03, max_le hlt.le (by linarith), h2, by linarith, by linarith⟩
  rcases hc3.orbit_four_to_ten with ⟨_, _, o6, o7, _, _, _⟩
  have ho6 : maxDiff4Orbit q (22 + 11 * j + 6) = (q 1 - (j : ℝ) * (q 3 - q 2)) - q 3 := by
    rw [Nat.add_comm _ 6, ← maxDiff4Orbit_iterate, o6, hr_eq, euclidean_fin4_vec_three,
      euclidean_fin4_vec_two]
  have ho7 : maxDiff4Orbit q (22 + 11 * j + 7) = q 3 - q 2 - (q 1 - (j : ℝ) * (q 3 - q 2)) := by
    rw [Nat.add_comm _ 7, ← maxDiff4Orbit_iterate, o7, hr_eq, euclidean_fin4_vec_two,
      euclidean_fin4_vec_one, euclidean_fin4_vec_three]
  exact ⟨hr_eq, hc3, ho6, ⟨by linarith, by linarith⟩, ho7, ⟨by linarith, by linarith⟩,
    by push_cast; linarith⟩
/-- At the end of the `C_3` loop (`j = c4RouteC3Visits q`), the iterate
`maxDiff4Homeomorph^[22 + 11 * c4RouteC3Visits q] q` enters `IsCaseC2` with last coordinate in
`[0, q 3 - q 2]`. -/
theorem IsCaseC4.c2_entry_spec {q : EuclideanSpace ℝ (Fin 4)} (hq : IsCaseC4 q)
    (hlt : q 2 < q 3) :
    let k₃ := c4RouteC3Visits q
    let q₂' := maxDiff4Homeomorph^[22 + 11 * k₃] q
    q₂' = !₂[q 0, q 2, q 3, q 1 - (k₃ : ℝ) * (q 3 - q 2)] ∧ IsCaseC2 q₂' ∧
      0 ≤ q 1 - (k₃ : ℝ) * (q 3 - q 2) ∧ q 1 - (k₃ : ℝ) * (q 3 - q 2) ≤ q 3 - q 2 := by
  rcases isCaseC4_iff.mp hq with ⟨h03, _, h12, h2⟩
  have hiter := hq.iterate_twenty_two_add_eleven_mul hlt le_rfl
  have hle := (c4RouteC3Visits_le_iff hlt).mp (le_rfl : c4RouteC3Visits q ≤ c4RouteC3Visits q)
  have hnonneg : 0 ≤ q 1 - (c4RouteC3Visits q : ℝ) * (q 3 - q 2) := by
    rcases (c4RouteC3Visits q).eq_zero_or_pos with hk0 | hk_pos
    · rw [hk0]; simp only [Nat.cast_zero, zero_mul, sub_zero]; linarith
    · have hgt := (lt_c4RouteC3Visits_iff hlt).mp (by omega : c4RouteC3Visits q - 1 < _)
      rw [Nat.cast_sub hk_pos, Nat.cast_one] at hgt; linarith
  have hc2 : IsCaseC2 (maxDiff4Homeomorph^[22 + 11 * c4RouteC3Visits q] q) := by
    rw [hiter, isCaseC2_vec]
    exact ⟨h03, max_le hlt.le (by linarith), h2, hnonneg, by linarith⟩
  exact ⟨hiter, hc2, hnonneg, hle⟩
/-- Every intermediate value `q 1 - j * (q 3 - q 2)` with `j ≤ c4RouteC3Visits q` lies in
`[0, q 3]` and belongs to `Set.range (maxDiff4Orbit q)`. -/
theorem IsCaseC4.c3_nonneg_mem_orbit {q : EuclideanSpace ℝ (Fin 4)} (hq : IsCaseC4 q)
    (hlt : q 2 < q 3) {j : ℕ} (hj : j ≤ c4RouteC3Visits q) :
    0 ≤ q 1 - (j : ℝ) * (q 3 - q 2) ∧ q 1 - (j : ℝ) * (q 3 - q 2) ≤ q 3 ∧
      q 1 - (j : ℝ) * (q 3 - q 2) ∈ Set.range (maxDiff4Orbit q) := by
  rcases isCaseC4_iff.mp hq with ⟨_, h31, _, _⟩
  rcases hq.c2_entry_spec hlt with ⟨_, _, hnonneg_k, _⟩
  have hle_mul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (sub_nonneg.mpr hlt.le)
  have hj_nonneg := mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr hlt.le)
  have h3 := orbit_coord_three_mem_range q (22 + 11 * j)
  rw [hq.iterate_twenty_two_add_eleven_mul hlt hj, euclidean_fin4_vec_three] at h3
  exact ⟨by linarith, by linarith, h3⟩
/-- Ten steps after `IsCaseC2` entry (`32 + 11 * c4RouteC3Visits q`), the state equals
`!₂[q 0, q 0 + q 1 - (c4RouteC3Visits q + 1) * (q 3 - q 2), q 2, q 3]` with second coordinate in
`[q 2, q 0]`. -/
theorem IsCaseC4.post_c2_step_spec {q : EuclideanSpace ℝ (Fin 4)} (hq : IsCaseC4 q)
    (hlt : q 2 < q 3) :
    let k₃ := c4RouteC3Visits q
    let q₃ := maxDiff4Homeomorph^[32 + 11 * k₃] q
    q₃ = !₂[q 0, q 0 + q 1 - ((k₃ + 1 : ℕ) : ℝ) * (q 3 - q 2), q 2, q 3] ∧
      q 2 ≤ q 0 + q 1 - ((k₃ + 1 : ℕ) : ℝ) * (q 3 - q 2) ∧
      q 0 + q 1 - ((k₃ + 1 : ℕ) : ℝ) * (q 3 - q 2) ≤ q 0 := by
  rcases isCaseC4_iff.mp hq with ⟨h03, _, _, _⟩
  rcases hq.c2_entry_spec hlt with ⟨hq2_eq, hc2, hnonneg, hle⟩
  have hstep : maxDiff4Homeomorph^[32 + 11 * c4RouteC3Visits q] q =
      !₂[q 0, q 0 + q 1 - ((c4RouteC3Visits q + 1 : ℕ) : ℝ) * (q 3 - q 2), q 2, q 3] := by
    rw [show 32 + 11 * c4RouteC3Visits q = 10 + (22 + 11 * c4RouteC3Visits q) by omega,
      Function.iterate_add_apply, hc2.iterate_ten, hq2_eq, euclidean_fin4_vec_zero,
      euclidean_fin4_vec_one, euclidean_fin4_vec_two, euclidean_fin4_vec_three]
    exact vec_eq_of_one (by push_cast; ring)
  exact ⟨hstep, by push_cast; linarith, by push_cast; linarith⟩
/-- Number of `IsCaseC1` visits along the single `C_4 → C_4` route starting at `q`, equal to `0`
when `q₃ 1 ≤ q 3` and to the least `k ≥ 1` with `q₃ 1 - k * (q 3 - q 2) ≤ q 3` when `q₃ 1 > q 3`
(where `q₃ 1 = q 0 + q 1 - (c4RouteC3Visits q + 1) * (q 3 - q 2)` and `q 2 < q 3`). -/
noncomputable def c4RouteC1Visits (q : EuclideanSpace ℝ (Fin 4)) : ℕ :=
  ⌈(q 0 + q 1 - ((c4RouteC3Visits q + 1 : ℕ) : ℝ) * (q 3 - q 2) - q 3) / (q 3 - q 2)⌉₊
lemma c4RouteC1Visits_def (q : EuclideanSpace ℝ (Fin 4)) :
    c4RouteC1Visits q =
      ⌈(q 0 + q 1 - ((c4RouteC3Visits q + 1 : ℕ) : ℝ) * (q 3 - q 2) - q 3) / (q 3 - q 2)⌉₊ := rfl
/-- Order characterization of `c4RouteC1Visits q` when `q 2 < q 3`. -/
theorem c4RouteC1Visits_le_iff {q : EuclideanSpace ℝ (Fin 4)} (hlt : q 2 < q 3) {m : ℕ} :
    c4RouteC1Visits q ≤ m ↔
      q 0 + q 1 - ((c4RouteC3Visits q + 1 : ℕ) : ℝ) * (q 3 - q 2) - (m : ℝ) * (q 3 - q 2) ≤
        q 3 := by
  rw [c4RouteC1Visits_def, Nat.ceil_le, div_le_iff₀ (sub_pos.mpr hlt)]
  constructor <;> intro h <;> linarith
/-- Zero-visit characterization for `c4RouteC1Visits q` when `q 2 < q 3`. -/
theorem c4RouteC1Visits_eq_zero_iff {q : EuclideanSpace ℝ (Fin 4)} (hlt : q 2 < q 3) :
    c4RouteC1Visits q = 0 ↔
      q 0 + q 1 - ((c4RouteC3Visits q + 1 : ℕ) : ℝ) * (q 3 - q 2) ≤ q 3 := by
  simpa using c4RouteC1Visits_le_iff hlt (m := 0)
/-- Positive-visit characterization for `c4RouteC1Visits q` when `q 2 < q 3`. -/
theorem c4RouteC1Visits_pos_iff {q : EuclideanSpace ℝ (Fin 4)} (hlt : q 2 < q 3) :
    0 < c4RouteC1Visits q ↔
      q 3 < q 0 + q 1 - ((c4RouteC3Visits q + 1 : ℕ) : ℝ) * (q 3 - q 2) := by
  rw [Nat.pos_iff_ne_zero, not_iff_comm, c4RouteC1Visits_eq_zero_iff hlt, not_lt]
/-- Strict-index characterization `i < c4RouteC1Visits q` when `q 2 < q 3`. -/
theorem lt_c4RouteC1Visits_iff {q : EuclideanSpace ℝ (Fin 4)} (hlt : q 2 < q 3) {i : ℕ} :
    i < c4RouteC1Visits q ↔
      q 3 < q 0 + q 1 - ((c4RouteC3Visits q + (i + 1) : ℕ) : ℝ) * (q 3 - q 2) := by
  rw [← not_le, c4RouteC1Visits_le_iff hlt, not_le]
  have heq : q 0 + q 1 - ((c4RouteC3Visits q + 1 : ℕ) : ℝ) * (q 3 - q 2) - (i : ℝ) * (q 3 - q 2) =
      q 0 + q 1 - ((c4RouteC3Visits q + (i + 1) : ℕ) : ℝ) * (q 3 - q 2) := by push_cast; ring
  rw [heq]
/-- Along the `C_1`-loop phase (`m ≤ c4RouteC1Visits q`), step
`32 + 11 * (c4RouteC3Visits q + m)` equals
`!₂[q 0, q 0 + q 1 - (c4RouteC3Visits q + m + 1) * (q 3 - q 2), q 2, q 3]`. -/
theorem IsCaseC4.iterate_thirty_two_add_eleven_mul {q : EuclideanSpace ℝ (Fin 4)}
    (hq : IsCaseC4 q) (hlt : q 2 < q 3) {m : ℕ} (hm : m ≤ c4RouteC1Visits q) :
    maxDiff4Homeomorph^[32 + 11 * (c4RouteC3Visits q + m)] q =
      !₂[q 0, q 0 + q 1 - ((c4RouteC3Visits q + m + 1 : ℕ) : ℝ) * (q 3 - q 2), q 2, q 3] := by
  rcases hq.post_c2_step_spec hlt with ⟨hq3_eq, _, hy3_le_x⟩
  rcases m.eq_zero_or_pos with rfl | hm_pos
  · simpa using hq3_eq
  · rcases isCaseC4_iff.mp hq with ⟨_, _, _, h2⟩
    have hy3_gt := (c4RouteC1Visits_pos_iff hlt).mp (lt_of_lt_of_le hm_pos hm)
    have hc1_q3 : IsCaseC1
        !₂[q 0, q 0 + q 1 - ((c4RouteC3Visits q + 1 : ℕ) : ℝ) * (q 3 - q 2), q 2, q 3] := by
      rw [isCaseC1_vec]; exact ⟨hy3_le_x, hy3_gt.le, hlt.le, h2⟩
    have hlt_pred := (lt_c4RouteC1Visits_iff hlt).mp (by omega : m - 1 < c4RouteC1Visits q)
    have hcast : ((c4RouteC3Visits q + (m - 1 + 1) : ℕ) : ℝ) =
        ((c4RouteC3Visits q + 1 : ℕ) : ℝ) + ((m : ℝ) - 1) := by
      rw [Nat.sub_add_cancel hm_pos]; push_cast; ring
    rw [hcast] at hlt_pred
    have hm_bound : (m : ℝ) * (q 3 - q 2) ≤
        q 0 + q 1 - ((c4RouteC3Visits q + 1 : ℕ) : ℝ) * (q 3 - q 2) - q 2 := by linarith
    rw [show 32 + 11 * (c4RouteC3Visits q + m) = 11 * m + (32 + 11 * c4RouteC3Visits q) by omega,
      Function.iterate_add_apply, hq3_eq, hc1_q3.iterate_eleven_mul hm_bound,
      euclidean_fin4_vec_zero, euclidean_fin4_vec_one, euclidean_fin4_vec_two,
      euclidean_fin4_vec_three]
    exact vec_eq_of_one (by push_cast; ring)
/-- Each `C_1` visit `i < c4RouteC1Visits q` (`j = i + 1`) places
`maxDiff4Homeomorph^[32 + 11 * (c4RouteC3Visits q + i)] q` in `IsCaseC1` with second coordinate
strictly above `q 3`, and emits non-positive orbit values
`q 1 - (c4RouteC3Visits q + j) * (q 3 - q 2)` and
`q 3 - q 0 - q 1 + (c4RouteC3Visits q + j) * (q 3 - q 2)` in `Set.Icc (q 3 - q 0) 0`. -/
theorem IsCaseC4.c1_loop_step_spec {q : EuclideanSpace ℝ (Fin 4)} (hq : IsCaseC4 q)
    (hlt : q 2 < q 3) {i : ℕ} (hi : i < c4RouteC1Visits q) :
    let k₃ := c4RouteC3Visits q
    let j := i + 1
    let s := maxDiff4Homeomorph^[32 + 11 * (k₃ + i)] q
    s = !₂[q 0, q 0 + q 1 - ((k₃ + j : ℕ) : ℝ) * (q 3 - q 2), q 2, q 3] ∧
      IsCaseC1 s ∧ q 3 < s 1 ∧
      maxDiff4Orbit q (32 + 11 * (k₃ + i) + 4) = q 1 - ((k₃ + j : ℕ) : ℝ) * (q 3 - q 2) ∧
      q 1 - ((k₃ + j : ℕ) : ℝ) * (q 3 - q 2) ∈ Set.Icc (q 3 - q 0) 0 ∧
      maxDiff4Orbit q (32 + 11 * (k₃ + i) + 5) =
        q 3 - q 0 - q 1 + ((k₃ + j : ℕ) : ℝ) * (q 3 - q 2) ∧
      q 3 - q 0 - q 1 + ((k₃ + j : ℕ) : ℝ) * (q 3 - q 2) ∈ Set.Icc (q 3 - q 0) 0 := by
  rcases isCaseC4_iff.mp hq with ⟨_, _, _, h2⟩
  rcases hq.post_c2_step_spec hlt with ⟨_, _, hy3_le_x⟩
  have hgt := (lt_c4RouteC1Visits_iff hlt).mp hi
  have hi_nonneg := mul_nonneg (Nat.cast_nonneg i) (sub_nonneg.mpr hlt.le)
  have hle_x : q 0 + q 1 - ((c4RouteC3Visits q + (i + 1) : ℕ) : ℝ) * (q 3 - q 2) ≤ q 0 := by
    have heq : q 0 + q 1 - ((c4RouteC3Visits q + (i + 1) : ℕ) : ℝ) * (q 3 - q 2) =
        q 0 + q 1 - ((c4RouteC3Visits q + 1 : ℕ) : ℝ) * (q 3 - q 2) - (i : ℝ) * (q 3 - q 2) := by
      push_cast; ring
    linarith
  have hs_eq : maxDiff4Homeomorph^[32 + 11 * (c4RouteC3Visits q + i)] q =
      !₂[q 0, q 0 + q 1 - ((c4RouteC3Visits q + (i + 1) : ℕ) : ℝ) * (q 3 - q 2), q 2, q 3] := by
    simpa [Nat.add_assoc] using hq.iterate_thirty_two_add_eleven_mul hlt hi.le
  have hc1 : IsCaseC1 (maxDiff4Homeomorph^[32 + 11 * (c4RouteC3Visits q + i)] q) := by
    rw [hs_eq, isCaseC1_vec]; exact ⟨hle_x, hgt.le, hlt.le, h2⟩
  have hs1_gt : q 3 < (maxDiff4Homeomorph^[32 + 11 * (c4RouteC3Visits q + i)] q) 1 := by
    rw [hs_eq, euclidean_fin4_vec_one]; exact hgt
  rcases hc1.orbit_four_to_ten with ⟨o4, o5, _, _, _, _, _⟩
  have ho4 : maxDiff4Orbit q (32 + 11 * (c4RouteC3Visits q + i) + 4) =
      q 1 - ((c4RouteC3Visits q + (i + 1) : ℕ) : ℝ) * (q 3 - q 2) := by
    rw [Nat.add_comm _ 4, ← maxDiff4Orbit_iterate, o4, hs_eq, euclidean_fin4_vec_one,
      euclidean_fin4_vec_zero]; ring
  have ho5 : maxDiff4Orbit q (32 + 11 * (c4RouteC3Visits q + i) + 5) =
      q 3 - q 0 - q 1 + ((c4RouteC3Visits q + (i + 1) : ℕ) : ℝ) * (q 3 - q 2) := by
    rw [Nat.add_comm _ 5, ← maxDiff4Orbit_iterate, o5, hs_eq, euclidean_fin4_vec_three,
      euclidean_fin4_vec_one]; ring
  exact ⟨hs_eq, hc1, hs1_gt, ho4, ⟨by linarith, by linarith⟩, ho5, ⟨by linarith, by linarith⟩⟩
/-- Total number of `(q 3 - q 2)` subtractions along one `C_4 → C_4` route from `q`. -/
noncomputable def c4RouteSub (q : EuclideanSpace ℝ (Fin 4)) : ℕ :=
  c4RouteC3Visits q + c4RouteC1Visits q + 1
lemma c4RouteSub_def (q : EuclideanSpace ℝ (Fin 4)) :
    c4RouteSub q = c4RouteC3Visits q + c4RouteC1Visits q + 1 := rfl
/-- Every route performs at least one `(q 3 - q 2)` subtraction (`1 ≤ c4RouteSub q`). -/
theorem one_le_c4RouteSub (q : EuclideanSpace ℝ (Fin 4)) : 1 ≤ c4RouteSub q := by
  rw [c4RouteSub_def]; omega
/-- Strict positivity `0 < c4RouteSub q` for every `q`. -/
theorem c4RouteSub_pos (q : EuclideanSpace ℝ (Fin 4)) : 0 < c4RouteSub q := one_le_c4RouteSub q
/-- Number of iterations `10 + 11 * (c4RouteSub q + 1)` in one `C_4 → C_4` route from `q`. -/
noncomputable def c4RouteLen (q : EuclideanSpace ℝ (Fin 4)) : ℕ := 10 + 11 * (c4RouteSub q + 1)
lemma c4RouteLen_def (q : EuclideanSpace ℝ (Fin 4)) :
    c4RouteLen q = 10 + 11 * (c4RouteSub q + 1) := rfl
/-- Expanded formula `c4RouteLen q = 32 + 11 * (c4RouteC3Visits q + c4RouteC1Visits q)`. -/
theorem c4RouteLen_eq_thirty_two_add (q : EuclideanSpace ℝ (Fin 4)) :
    c4RouteLen q = 32 + 11 * (c4RouteC3Visits q + c4RouteC1Visits q) := by
  rw [c4RouteLen_def, c4RouteSub_def]; omega
/-- Every `C_4 → C_4` route takes at least `32` steps. -/
theorem thirty_two_le_c4RouteLen (q : EuclideanSpace ℝ (Fin 4)) : 32 ≤ c4RouteLen q := by
  rw [c4RouteLen_eq_thirty_two_add]; omega
/-- Next `IsCaseC4` tuple reached after one complete route of length `c4RouteLen q` from `q`. -/
noncomputable def c4RouteNext (q : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  maxDiff4Homeomorph^[c4RouteLen q] q
lemma c4RouteNext_def (q : EuclideanSpace ℝ (Fin 4)) :
    c4RouteNext q = maxDiff4Homeomorph^[c4RouteLen q] q := rfl
/-- Explicit coordinate formula for `c4RouteNext q` when `IsCaseC4 q` and `q 2 < q 3`. -/
theorem c4RouteNext_eq {q : EuclideanSpace ℝ (Fin 4)} (hq : IsCaseC4 q) (hlt : q 2 < q 3) :
    c4RouteNext q = !₂[q 0, q 0 + q 1 - (c4RouteSub q : ℝ) * (q 3 - q 2), q 2, q 3] := by
  rw [c4RouteNext_def, c4RouteLen_eq_thirty_two_add, c4RouteSub_def]
  exact hq.iterate_thirty_two_add_eleven_mul hlt le_rfl
/-- Every route from `IsCaseC4 q` with `q 2 < q 3` returns to `IsCaseC4` at `c4RouteNext q`. -/
theorem IsCaseC4.isCaseC4_c4RouteNext {q : EuclideanSpace ℝ (Fin 4)} (hq : IsCaseC4 q)
    (hlt : q 2 < q 3) : IsCaseC4 (c4RouteNext q) := by
  rcases isCaseC4_iff.mp hq with ⟨h03, _, _, h2⟩
  rcases hq.post_c2_step_spec hlt with ⟨_, hy3_ge_z, _⟩
  rw [c4RouteNext_eq hq hlt, isCaseC4_vec]
  have hle_w : q 0 + q 1 - (c4RouteSub q : ℝ) * (q 3 - q 2) ≤ q 3 := by
    have h := (c4RouteC1Visits_le_iff hlt).mp (le_rfl : c4RouteC1Visits q ≤ c4RouteC1Visits q)
    rw [c4RouteSub_def]; push_cast at h ⊢; linarith
  have hge_z : q 2 ≤ q 0 + q 1 - (c4RouteSub q : ℝ) * (q 3 - q 2) := by
    rcases (c4RouteC1Visits q).eq_zero_or_pos with hk0 | hk_pos
    · rw [c4RouteSub_def, hk0, Nat.add_zero]; exact hy3_ge_z
    · have hgt := (lt_c4RouteC1Visits_iff hlt).mp (by omega : c4RouteC1Visits q - 1 < _)
      have hcast : c4RouteSub q = c4RouteC3Visits q + (c4RouteC1Visits q - 1 + 1) + 1 := by
        rw [c4RouteSub_def]; omega
      rw [hcast]; push_cast at hgt ⊢; linarith
  exact ⟨h03, hle_w, hge_z, h2⟩
/-- Every intermediate value `q 0 + q 1 - (c4RouteC3Visits q + i + 1) * (q 3 - q 2)` with
`i ≤ c4RouteC1Visits q` lies in `[0, q 0]` and belongs to `Set.range (maxDiff4Orbit q)`. -/
theorem IsCaseC4.c1_nonneg_mem_orbit {q : EuclideanSpace ℝ (Fin 4)} (hq : IsCaseC4 q)
    (hlt : q 2 < q 3) {i : ℕ} (hi : i ≤ c4RouteC1Visits q) :
    0 ≤ q 0 + q 1 - ((c4RouteC3Visits q + i + 1 : ℕ) : ℝ) * (q 3 - q 2) ∧
      q 0 + q 1 - ((c4RouteC3Visits q + i + 1 : ℕ) : ℝ) * (q 3 - q 2) ≤ q 0 ∧
      q 0 + q 1 - ((c4RouteC3Visits q + i + 1 : ℕ) : ℝ) * (q 3 - q 2) ∈
        Set.range (maxDiff4Orbit q) := by
  rcases isCaseC4_iff.mp hq with ⟨_, _, _, h2⟩
  rcases isCaseC4_iff.mp (hq.isCaseC4_c4RouteNext hlt) with ⟨_, _, h12_next, _⟩
  rcases hq.post_c2_step_spec hlt with ⟨_, _, hy3_le_x⟩
  rw [c4RouteNext_eq hq hlt, euclidean_fin4_vec_one, euclidean_fin4_vec_two] at h12_next
  have hi_le : ((c4RouteC3Visits q + i + 1 : ℕ) : ℝ) * (q 3 - q 2) ≤
      (c4RouteSub q : ℝ) * (q 3 - q 2) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by rw [c4RouteSub_def]; omega))
      (sub_nonneg.mpr hlt.le)
  have h1_le : ((c4RouteC3Visits q + 1 : ℕ) : ℝ) * (q 3 - q 2) ≤
      ((c4RouteC3Visits q + i + 1 : ℕ) : ℝ) * (q 3 - q 2) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (sub_nonneg.mpr hlt.le)
  have h1 := orbit_coord_one_mem_range q (32 + 11 * (c4RouteC3Visits q + i))
  rw [hq.iterate_thirty_two_add_eleven_mul hlt hi, euclidean_fin4_vec_one] at h1
  exact ⟨by linarith, by linarith, h1⟩
private lemma mem_Icc_min_of_eq {z w x v : ℝ} (hz : 0 ≤ z) (hv0 : v ≤ 0)
    (hcases : 0 ≤ v ∨ v = w - x ∨ v = -z) : v ∈ Set.Icc (min (-z) (w - x)) 0 := by
  refine ⟨?_, hv0⟩
  rcases hcases with hv | rfl | rfl
  · exact (min_le_of_left_le (neg_nonpos.mpr hz)).trans hv
  · exact min_le_right (-z) (w - x)
  · exact min_le_left (-z) (w - x)
/-- Every non-positive orbit term `maxDiff4Orbit q m` strictly before `c4RouteLen q` (when
`IsCaseC4 q` and `q 2 < q 3`) belongs to `Set.Icc (min (-q 2) (q 3 - q 0)) 0`. -/
theorem IsCaseC4.nonpos_orbit_mem_Icc_lt_c4RouteLen {q : EuclideanSpace ℝ (Fin 4)}
    (hq : IsCaseC4 q) (hlt : q 2 < q 3) {m : ℕ} (hm : m < c4RouteLen q)
    (hnonpos : maxDiff4Orbit q m ≤ 0) :
    maxDiff4Orbit q m ∈ Set.Icc (min (-q 2) (q 3 - q 0)) 0 := by
  rcases isCaseC4_iff.mp hq with ⟨_, _, _, h2⟩
  rw [c4RouteLen_eq_thirty_two_add] at hm
  rcases lt_or_ge m 11 with hm11 | hm11
  · exact mem_Icc_min_of_eq h2 hnonpos (hq.orbit_lt_eleven_nonneg_or_eq hm11)
  · rcases lt_or_ge m 22 with hm22 | hm22
    · have hshift : maxDiff4Orbit q m = maxDiff4Orbit (maxDiff4Homeomorph^[11] q) (m - 11) := by
        rw [maxDiff4Orbit_iterate, Nat.sub_add_cancel hm11]
      have hcases := hq.isCaseC5_iterate_eleven.orbit_lt_eleven_nonneg_or_eq (by omega : m - 11 < _)
      rw [← hshift, hq.iterate_eleven, euclidean_fin4_vec_three, euclidean_fin4_vec_zero,
        euclidean_fin4_vec_one] at hcases
      exact mem_Icc_min_of_eq h2 hnonpos hcases
    · rcases lt_or_ge m (22 + 11 * c4RouteC3Visits q) with hm_c3 | hm_c3
      · let j := (m - 22) / 11
        let k := (m - 22) % 11
        have hj : j < c4RouteC3Visits q := Nat.div_lt_of_lt_mul (by omega)
        have hk : k < 11 := Nat.mod_lt _ (by omega)
        rcases hq.c3_loop_step_spec hlt hj with ⟨hr_eq, hc3, _, hb6, _, hb7, _⟩
        have hshift : maxDiff4Orbit q m = maxDiff4Orbit (maxDiff4Homeomorph^[22 + 11 * j] q) k := by
          rw [maxDiff4Orbit_iterate, show k + (22 + 11 * j) = m by omega]
        rcases hc3.orbit_lt_eleven_nonneg_or_eq hk with hk0 | hk4 | hk6 | hk7
        · exact mem_Icc_min_of_eq h2 hnonpos (Or.inl (hshift ▸ hk0))
        · rw [← hshift, hr_eq, euclidean_fin4_vec_two, euclidean_fin4_vec_zero] at hk4
          exact mem_Icc_min_of_eq h2 hnonpos (Or.inr (Or.inl hk4))
        · rw [← hshift, hr_eq, euclidean_fin4_vec_three, euclidean_fin4_vec_two] at hk6
          exact ⟨(min_le_left _ _).trans (hk6.symm ▸ hb6.1), hnonpos⟩
        · rw [← hshift, hr_eq, euclidean_fin4_vec_two, euclidean_fin4_vec_one,
            euclidean_fin4_vec_three] at hk7
          exact ⟨(min_le_left _ _).trans (hk7.symm ▸ hb7.1), hnonpos⟩
      · rcases lt_or_ge m (32 + 11 * c4RouteC3Visits q) with hm_c2 | hm_c2
        · rcases hq.c2_entry_spec hlt with ⟨hq2_eq, hc2, _, _⟩
          have hshift : maxDiff4Orbit q m = maxDiff4Orbit
              (maxDiff4Homeomorph^[22 + 11 * c4RouteC3Visits q] q)
              (m - (22 + 11 * c4RouteC3Visits q)) := by
            rw [maxDiff4Orbit_iterate, Nat.sub_add_cancel hm_c3]
          have hcases := hc2.orbit_lt_ten_nonneg_or_eq
            (by omega : m - (22 + 11 * c4RouteC3Visits q) < 10)
          rw [← hshift, hq2_eq, euclidean_fin4_vec_two, euclidean_fin4_vec_zero,
            euclidean_fin4_vec_one] at hcases
          exact mem_Icc_min_of_eq h2 hnonpos hcases
        · let i := (m - (32 + 11 * c4RouteC3Visits q)) / 11
          let k := (m - (32 + 11 * c4RouteC3Visits q)) % 11
          have hi : i < c4RouteC1Visits q := Nat.div_lt_of_lt_mul (by omega)
          have hk : k < 11 := Nat.mod_lt _ (by omega)
          rcases hq.c1_loop_step_spec hlt hi with ⟨hs_eq, hc1, _, _, hb4, _, hb5⟩
          have hshift : maxDiff4Orbit q m =
              maxDiff4Orbit (maxDiff4Homeomorph^[32 + 11 * (c4RouteC3Visits q + i)] q) k := by
            rw [maxDiff4Orbit_iterate, show k + (32 + 11 * (c4RouteC3Visits q + i)) = m by omega]
          rcases hc1.orbit_lt_eleven_nonneg_or_eq hk with hk0 | hk4 | hk5 | hk7
          · exact mem_Icc_min_of_eq h2 hnonpos (Or.inl (hshift ▸ hk0))
          · rw [← hshift, hs_eq, euclidean_fin4_vec_one, euclidean_fin4_vec_zero] at hk4
            exact ⟨(min_le_right _ _).trans (by linarith [hb4.1]), hnonpos⟩
          · rw [← hshift, hs_eq, euclidean_fin4_vec_three, euclidean_fin4_vec_one] at hk5
            exact ⟨(min_le_right _ _).trans (by linarith [hb5.1]), hnonpos⟩
          · rw [← hshift, hs_eq, euclidean_fin4_vec_two] at hk7
            exact mem_Icc_min_of_eq h2 hnonpos (Or.inr (Or.inr hk7))
end SingleRoute

/-! ### Iterated route stream (`r : ℕ`) -/
section RouteStream
/-- `r`-fold route iterate `c4RouteNext^[r] p` starting from `p`. -/
noncomputable def c4RouteIter (p : EuclideanSpace ℝ (Fin 4)) (r : ℕ) : EuclideanSpace ℝ (Fin 4) :=
  c4RouteNext^[r] p
lemma c4RouteIter_def (p : EuclideanSpace ℝ (Fin 4)) (r : ℕ) :
    c4RouteIter p r = c4RouteNext^[r] p := rfl
@[simp, grind =] lemma c4RouteIter_zero (p : EuclideanSpace ℝ (Fin 4)) : c4RouteIter p 0 = p := rfl
@[simp, grind =] lemma c4RouteIter_succ (p : EuclideanSpace ℝ (Fin 4)) (r : ℕ) :
    c4RouteIter p (r + 1) = c4RouteNext (c4RouteIter p r) :=
  Function.iterate_succ_apply' c4RouteNext r p
/-- Cumulative step count `∑ i < r, c4RouteLen (c4RouteIter p i)` after `r` routes from `p`. -/
noncomputable def c4RouteTime (p : EuclideanSpace ℝ (Fin 4)) (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, c4RouteLen (c4RouteIter p i)
lemma c4RouteTime_def (p : EuclideanSpace ℝ (Fin 4)) (r : ℕ) :
    c4RouteTime p r = ∑ i ∈ Finset.range r, c4RouteLen (c4RouteIter p i) := rfl
@[simp, grind =] lemma c4RouteTime_zero (p : EuclideanSpace ℝ (Fin 4)) : c4RouteTime p 0 = 0 :=
  Finset.sum_range_zero _
@[simp, grind =] lemma c4RouteTime_succ (p : EuclideanSpace ℝ (Fin 4)) (r : ℕ) :
    c4RouteTime p (r + 1) = c4RouteTime p r + c4RouteLen (c4RouteIter p r) :=
  Finset.sum_range_succ _ r
/-- Cumulative `(p 3 - p 2)` subtraction count `s_r = ∑ i < r, c4RouteSub (c4RouteIter p i)` after
`r` routes from `p`. -/
noncomputable def c4RouteCumSub (p : EuclideanSpace ℝ (Fin 4)) (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, c4RouteSub (c4RouteIter p i)
lemma c4RouteCumSub_def (p : EuclideanSpace ℝ (Fin 4)) (r : ℕ) :
    c4RouteCumSub p r = ∑ i ∈ Finset.range r, c4RouteSub (c4RouteIter p i) := rfl
@[simp, grind =] lemma c4RouteCumSub_zero (p : EuclideanSpace ℝ (Fin 4)) : c4RouteCumSub p 0 = 0 :=
  Finset.sum_range_zero _
@[simp, grind =] lemma c4RouteCumSub_succ (p : EuclideanSpace ℝ (Fin 4)) (r : ℕ) :
    c4RouteCumSub p (r + 1) = c4RouteCumSub p r + c4RouteSub (c4RouteIter p r) :=
  Finset.sum_range_succ _ r
/-- Exact algebraic relation `c4RouteTime p r = 10 * r + 11 * (r + c4RouteCumSub p r)`. -/
theorem c4RouteTime_eq_ten_mul_add_eleven_mul (p : EuclideanSpace ℝ (Fin 4)) (r : ℕ) :
    c4RouteTime p r = 10 * r + 11 * (r + c4RouteCumSub p r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [c4RouteTime_succ, c4RouteCumSub_succ, ih, c4RouteLen_def]; omega
/-- Strict monotonicity of the cumulative step-count stream `c4RouteTime p`. -/
theorem strictMono_c4RouteTime (p : EuclideanSpace ℝ (Fin 4)) : StrictMono (c4RouteTime p) :=
  strictMono_nat_of_lt_succ fun r ↦ by
    rw [c4RouteTime_succ]; have := thirty_two_le_c4RouteLen (c4RouteIter p r); omega
/-- Linear lower bound `32 * r ≤ c4RouteTime p r` on cumulative route steps. -/
theorem thirty_two_mul_le_c4RouteTime (p : EuclideanSpace ℝ (Fin 4)) (r : ℕ) :
    32 * r ≤ c4RouteTime p r := by
  induction r with
  | zero => simp
  | succ r ih => rw [c4RouteTime_succ]; have := thirty_two_le_c4RouteLen (c4RouteIter p r); omega
/-- Linear lower bound `21 * r ≤ c4RouteTime p r` on cumulative route steps. -/
theorem twenty_one_mul_le_c4RouteTime (p : EuclideanSpace ℝ (Fin 4)) (r : ℕ) :
    21 * r ≤ c4RouteTime p r :=
  (Nat.mul_le_mul_right r (by omega : 21 ≤ 32)).trans (thirty_two_mul_le_c4RouteTime p r)
/-- Strict monotonicity of the cumulative subtraction-count stream `c4RouteCumSub p`. -/
theorem strictMono_c4RouteCumSub (p : EuclideanSpace ℝ (Fin 4)) : StrictMono (c4RouteCumSub p) :=
  strictMono_nat_of_lt_succ fun r ↦ by
    rw [c4RouteCumSub_succ]; have := one_le_c4RouteSub (c4RouteIter p r); omega
/-- Linear lower bound `r ≤ c4RouteCumSub p r` on cumulative `(p 3 - p 2)` subtractions. -/
theorem le_c4RouteCumSub (p : EuclideanSpace ℝ (Fin 4)) (r : ℕ) : r ≤ c4RouteCumSub p r := by
  induction r with
  | zero => simp
  | succ r ih => rw [c4RouteCumSub_succ]; have := one_le_c4RouteSub (c4RouteIter p r); omega
/-- At cumulative step `c4RouteTime p r`, `maxDiff4Homeomorph` reaches `c4RouteIter p r`. -/
theorem maxDiff4Homeomorph_iterate_c4RouteTime (p : EuclideanSpace ℝ (Fin 4)) (r : ℕ) :
    maxDiff4Homeomorph^[c4RouteTime p r] p = c4RouteIter p r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [c4RouteTime_succ, Nat.add_comm, Function.iterate_add_apply, ih, ← c4RouteNext_def,
      c4RouteIter_succ]
private lemma c4RouteIter_spec {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p) (hlt : p 2 < p 3)
    (r : ℕ) :
    IsCaseC4 (c4RouteIter p r) ∧
      c4RouteIter p r =
        !₂[p 0, (r : ℝ) * p 0 + p 1 - (c4RouteCumSub p r : ℝ) * (p 3 - p 2), p 2, p 3] := by
  induction r with
  | zero =>
    refine ⟨hp, ?_⟩
    simp only [c4RouteIter_zero, c4RouteCumSub_zero, Nat.cast_zero, zero_mul, zero_add, sub_zero]
    exact euclidean_fin4_ext rfl rfl rfl rfl
  | succ r ih =>
    rcases ih with ⟨hc4_r, heq_r⟩
    have hlt_r : (c4RouteIter p r) 2 < (c4RouteIter p r) 3 := by
      rw [heq_r, euclidean_fin4_vec_two, euclidean_fin4_vec_three]; exact hlt
    rw [c4RouteIter_succ]
    refine ⟨hc4_r.isCaseC4_c4RouteNext hlt_r, ?_⟩
    rw [c4RouteNext_eq hc4_r hlt_r, c4RouteCumSub_succ, heq_r, euclidean_fin4_vec_zero,
      euclidean_fin4_vec_one, euclidean_fin4_vec_two, euclidean_fin4_vec_three]
    exact vec_eq_of_one (by push_cast; ring)
/-- Every route iterate `c4RouteIter p r` stays in `IsCaseC4` when `IsCaseC4 p` and `p 2 < p 3`. -/
theorem IsCaseC4.isCaseC4_c4RouteIter {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p)
    (hlt : p 2 < p 3) (r : ℕ) : IsCaseC4 (c4RouteIter p r) :=
  (c4RouteIter_spec hp hlt r).1
/-- Explicit vector formula for `c4RouteIter p r` when `IsCaseC4 p` and `p 2 < p 3`. -/
theorem IsCaseC4.c4RouteIter_eq {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p)
    (hlt : p 2 < p 3) (r : ℕ) :
    c4RouteIter p r =
      !₂[p 0, (r : ℝ) * p 0 + p 1 - (c4RouteCumSub p r : ℝ) * (p 3 - p 2), p 2, p 3] :=
  (c4RouteIter_spec hp hlt r).2
private lemma c4RouteIter_coords {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p)
    (hlt : p 2 < p 3) (r : ℕ) :
    (c4RouteIter p r) 0 = p 0 ∧
      (c4RouteIter p r) 1 = (r : ℝ) * p 0 + p 1 - (c4RouteCumSub p r : ℝ) * (p 3 - p 2) ∧
      (c4RouteIter p r) 2 = p 2 ∧ (c4RouteIter p r) 3 = p 3 ∧
      (c4RouteIter p r) 2 < (c4RouteIter p r) 3 := by
  have heq := hp.c4RouteIter_eq hlt r
  exact ⟨by rw [heq, euclidean_fin4_vec_zero], by rw [heq, euclidean_fin4_vec_one],
    by rw [heq, euclidean_fin4_vec_two], by rw [heq, euclidean_fin4_vec_three],
    by rw [heq, euclidean_fin4_vec_two, euclidean_fin4_vec_three]; exact hlt⟩
/-- In route `r`, step `c4RouteTime p r + 11` lies strictly before `c4RouteTime p (r + 1)` and
visits `IsCaseC5`. -/
theorem IsCaseC4.isCaseC5_c4RouteTime_add_eleven {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p)
    (hlt : p 2 < p 3) (r : ℕ) :
    c4RouteTime p r + 11 < c4RouteTime p (r + 1) ∧
      IsCaseC5 (maxDiff4Homeomorph^[c4RouteTime p r + 11] p) := by
  refine ⟨by rw [c4RouteTime_succ]; linarith [thirty_two_le_c4RouteLen (c4RouteIter p r)], ?_⟩
  rw [Nat.add_comm _ 11, Function.iterate_add_apply, maxDiff4Homeomorph_iterate_c4RouteTime]
  exact (hp.isCaseC4_c4RouteIter hlt r).isCaseC5_iterate_eleven
/-- In route `r`, step `c4RouteTime p r + 22 + 11 * c4RouteC3Visits (c4RouteIter p r)` lies strictly
before `c4RouteTime p (r + 1)` and visits `IsCaseC2`. -/
theorem IsCaseC4.isCaseC2_c4RouteTime_add_c2 {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p)
    (hlt : p 2 < p 3) (r : ℕ) :
    let n₂ := c4RouteTime p r + 22 + 11 * c4RouteC3Visits (c4RouteIter p r)
    n₂ < c4RouteTime p (r + 1) ∧ IsCaseC2 (maxDiff4Homeomorph^[n₂] p) := by
  rcases c4RouteIter_coords hp hlt r with ⟨_, _, _, _, hlt_r⟩
  rcases (hp.isCaseC4_c4RouteIter hlt r).c2_entry_spec hlt_r with ⟨_, hc2, _, _⟩
  refine ⟨by rw [c4RouteTime_succ, c4RouteLen_eq_thirty_two_add]; omega, ?_⟩
  rw [show c4RouteTime p r + 22 + 11 * c4RouteC3Visits (c4RouteIter p r) =
      (22 + 11 * c4RouteC3Visits (c4RouteIter p r)) + c4RouteTime p r by omega,
    Function.iterate_add_apply, maxDiff4Homeomorph_iterate_c4RouteTime]
  exact hc2
/-- Zero-`C_1`-visit characterization at route `r`: if `c4RouteC1Visits (c4RouteIter p r) = 0`,
then `s = c4RouteCumSub p (r + 1)` satisfies `1 ≤ s`,
`(r + 1) * p 0 + p 1 - s * (p 3 - p 2) ≤ p 3`, and
`0 ≤ r * p 0 + p 1 - (s - 1) * (p 3 - p 2)`. -/
theorem IsCaseC4.c4RouteCumSub_bounds_of_c4RouteC1Visits_eq_zero {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hlt : p 2 < p 3) {r : ℕ} (h0 : c4RouteC1Visits (c4RouteIter p r) = 0) :
    let s := c4RouteCumSub p (r + 1)
    1 ≤ s ∧ ((r + 1 : ℕ) : ℝ) * p 0 + p 1 - (s : ℝ) * (p 3 - p 2) ≤ p 3 ∧
      0 ≤ (r : ℝ) * p 0 + p 1 - ((s - 1 : ℕ) : ℝ) * (p 3 - p 2) := by
  have hs_ge : 1 ≤ c4RouteCumSub p (r + 1) := by have := le_c4RouteCumSub p (r + 1); omega
  rcases isCaseC4_iff.mp (hp.isCaseC4_c4RouteIter hlt (r + 1)) with ⟨_, h31_next, _, _⟩
  rcases c4RouteIter_coords hp hlt (r + 1) with ⟨_, hq1_next, _, hq3_next, _⟩
  rw [hq1_next, hq3_next] at h31_next
  rcases c4RouteIter_coords hp hlt r with ⟨_, hq1, hq2, hq3, hlt_r⟩
  rcases (hp.isCaseC4_c4RouteIter hlt r).c2_entry_spec hlt_r with ⟨_, _, hnonneg, _⟩
  rw [hq1, hq2, hq3] at hnonneg
  have hs_sub : c4RouteCumSub p (r + 1) - 1 =
      c4RouteCumSub p r + c4RouteC3Visits (c4RouteIter p r) := by
    rw [c4RouteCumSub_succ, c4RouteSub_def, h0]; omega
  refine ⟨hs_ge, h31_next, ?_⟩
  rw [hs_sub]; push_cast; linarith
/-- Positive-`C_1`-visit characterization at route `r`: if `c4RouteC1Visits (c4RouteIter p r) > 0`,
then the preceding `C_2` step `n₂ = c4RouteTime p r + 22 + 11 * c4RouteC3Visits (c4RouteIter p r)`
satisfies `IsCaseC2` with `q₂ 0 - 2 * q₂ 2 + q₂ 1 + q₂ 3 > 0` (hence `≥ 0`), and `n₁ = n₂ + 10`
lies in `[c4RouteTime p r, c4RouteTime p (r + 1))` with `IsCaseC1 (maxDiff4Homeomorph^[n₁] p)` and
`p 3 < (maxDiff4Homeomorph^[n₁] p) 1`. -/
theorem IsCaseC4.exists_isCaseC1_and_c2_pos_of_c4RouteC1Visits_pos {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hlt : p 2 < p 3) {r : ℕ} (hpos : 0 < c4RouteC1Visits (c4RouteIter p r)) :
    let n₂ := c4RouteTime p r + 22 + 11 * c4RouteC3Visits (c4RouteIter p r)
    n₂ < c4RouteTime p (r + 1) ∧ IsCaseC2 (maxDiff4Homeomorph^[n₂] p) ∧
      0 < (maxDiff4Homeomorph^[n₂] p) 0 - 2 * (maxDiff4Homeomorph^[n₂] p) 2 +
        (maxDiff4Homeomorph^[n₂] p) 1 + (maxDiff4Homeomorph^[n₂] p) 3 ∧
      0 ≤ (maxDiff4Homeomorph^[n₂] p) 0 - 2 * (maxDiff4Homeomorph^[n₂] p) 2 +
        (maxDiff4Homeomorph^[n₂] p) 1 + (maxDiff4Homeomorph^[n₂] p) 3 ∧
      ∃ n, c4RouteTime p r ≤ n ∧ n < c4RouteTime p (r + 1) ∧
        IsCaseC1 (maxDiff4Homeomorph^[n] p) ∧ p 3 < (maxDiff4Homeomorph^[n] p) 1 := by
  rcases c4RouteIter_coords hp hlt r with ⟨_, _, _, hq3, hlt_r⟩
  rcases (hp.isCaseC4_c4RouteIter hlt r).c2_entry_spec hlt_r with ⟨hq2_eq, hc2, _, _⟩
  rcases (hp.isCaseC4_c4RouteIter hlt r).c1_loop_step_spec hlt_r hpos with
    ⟨hs0_eq, hc1, hs0_gt, _, _, _, _⟩
  have hn2_eq : maxDiff4Homeomorph^[c4RouteTime p r + 22 +
      11 * c4RouteC3Visits (c4RouteIter p r)] p =
      maxDiff4Homeomorph^[22 + 11 * c4RouteC3Visits (c4RouteIter p r)] (c4RouteIter p r) := by
    rw [show c4RouteTime p r + 22 + 11 * c4RouteC3Visits (c4RouteIter p r) =
      (22 + 11 * c4RouteC3Visits (c4RouteIter p r)) + c4RouteTime p r by omega,
      Function.iterate_add_apply, maxDiff4Homeomorph_iterate_c4RouteTime]
  have hn1_eq : maxDiff4Homeomorph^[c4RouteTime p r + 22 +
      11 * c4RouteC3Visits (c4RouteIter p r) + 10] p =
      maxDiff4Homeomorph^[32 + 11 * (c4RouteC3Visits (c4RouteIter p r) + 0)] (c4RouteIter p r) := by
    rw [show c4RouteTime p r + 22 + 11 * c4RouteC3Visits (c4RouteIter p r) + 10 =
      (32 + 11 * (c4RouteC3Visits (c4RouteIter p r) + 0)) + c4RouteTime p r by omega,
      Function.iterate_add_apply, maxDiff4Homeomorph_iterate_c4RouteTime]
  have hn1_lt : c4RouteTime p r + 22 + 11 * c4RouteC3Visits (c4RouteIter p r) + 10 <
      c4RouteTime p (r + 1) := by rw [c4RouteTime_succ, c4RouteLen_eq_thirty_two_add]; omega
  have hs0_gt' := hs0_gt
  rw [hs0_eq, euclidean_fin4_vec_one] at hs0_gt'
  have hlin_pos : 0 <
      (maxDiff4Homeomorph^[c4RouteTime p r + 22 + 11 * c4RouteC3Visits (c4RouteIter p r)] p) 0 -
      2 * (maxDiff4Homeomorph^[c4RouteTime p r + 22 + 11 * c4RouteC3Visits (c4RouteIter p r)] p) 2 +
      (maxDiff4Homeomorph^[c4RouteTime p r + 22 + 11 * c4RouteC3Visits (c4RouteIter p r)] p) 1 +
      (maxDiff4Homeomorph^[c4RouteTime p r + 22 + 11 * c4RouteC3Visits (c4RouteIter p r)] p) 3 := by
    rw [hn2_eq, hq2_eq, euclidean_fin4_vec_zero, euclidean_fin4_vec_two, euclidean_fin4_vec_one,
      euclidean_fin4_vec_three]
    push_cast at hs0_gt'; linarith
  exact ⟨by omega, hn2_eq ▸ hc2, hlin_pos, hlin_pos.le,
    ⟨_, by omega, hn1_lt, hn1_eq ▸ hc1, by rw [hn1_eq, ← hq3]; exact hs0_gt⟩⟩
/-- Zero-`C_3`-visit characterization at route `r`: if `c4RouteC3Visits (c4RouteIter p r) = 0`,
then `s = c4RouteCumSub p r` satisfies `p 2 ≤ r * p 0 + p 1 - s * (p 3 - p 2) ≤ p 3 - p 2`. -/
theorem IsCaseC4.c4RouteCumSub_bounds_of_c4RouteC3Visits_eq_zero {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hlt : p 2 < p 3) {r : ℕ} (h0 : c4RouteC3Visits (c4RouteIter p r) = 0) :
    let s := c4RouteCumSub p r
    p 2 ≤ (r : ℝ) * p 0 + p 1 - (s : ℝ) * (p 3 - p 2) ∧
      (r : ℝ) * p 0 + p 1 - (s : ℝ) * (p 3 - p 2) ≤ p 3 - p 2 := by
  rcases c4RouteIter_coords hp hlt r with ⟨_, hq1, hq2, hq3, hlt_r⟩
  rcases isCaseC4_iff.mp (hp.isCaseC4_c4RouteIter hlt r) with ⟨_, _, h12_r, _⟩
  have hle_diff := (c4RouteC3Visits_eq_zero_iff hlt_r).mp h0
  rw [hq1, hq2] at h12_r; rw [hq1, hq2, hq3] at hle_diff
  exact ⟨h12_r, hle_diff⟩
/-- Positive-`C_3`-visit characterization at route `r`: if `c4RouteC3Visits (c4RouteIter p r) > 0`,
then `n₃ = c4RouteTime p r + 22` satisfies `n₃ < c4RouteTime p (r + 1)` and
`IsCaseC3 (maxDiff4Homeomorph^[n₃] p)` with first three coordinates `(p 0, p 2, p 3)` and
`p 3 < p 2 + (maxDiff4Homeomorph^[n₃] p) 3`. -/
theorem IsCaseC4.isCaseC3_c4RouteTime_add_twenty_two_of_c4RouteC3Visits_pos
    {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p) (hlt : p 2 < p 3) {r : ℕ}
    (hpos : 0 < c4RouteC3Visits (c4RouteIter p r)) :
    let n₃ := c4RouteTime p r + 22
    n₃ < c4RouteTime p (r + 1) ∧ IsCaseC3 (maxDiff4Homeomorph^[n₃] p) ∧
      (maxDiff4Homeomorph^[n₃] p) 0 = p 0 ∧ (maxDiff4Homeomorph^[n₃] p) 1 = p 2 ∧
      (maxDiff4Homeomorph^[n₃] p) 2 = p 3 ∧ p 3 < p 2 + (maxDiff4Homeomorph^[n₃] p) 3 := by
  rcases c4RouteIter_coords hp hlt r with ⟨hq0, _, hq2, hq3, hlt_r⟩
  rcases (hp.isCaseC4_c4RouteIter hlt r).c3_loop_step_spec hlt_r hpos with
    ⟨hr0_eq, hc3, _, _, _, _, _⟩
  have hgt_r := (c4RouteC3Visits_pos_iff hlt_r).mp hpos
  have hn3_eq : maxDiff4Homeomorph^[c4RouteTime p r + 22] p =
      maxDiff4Homeomorph^[22 + 11 * 0] (c4RouteIter p r) := by
    rw [Nat.mul_zero, Nat.add_zero, Nat.add_comm _ 22, Function.iterate_add_apply,
      maxDiff4Homeomorph_iterate_c4RouteTime]
  have hn3_vec : maxDiff4Homeomorph^[c4RouteTime p r + 22] p =
      !₂[p 0, p 2, p 3, (c4RouteIter p r) 1] := by
    rw [hn3_eq, hr0_eq, Nat.cast_zero, zero_mul, sub_zero, hq0, hq2, hq3]
  rw [hq2, hq3] at hgt_r
  refine ⟨by rw [c4RouteTime_succ]; linarith [thirty_two_le_c4RouteLen (c4RouteIter p r)],
    hn3_eq ▸ hc3, ?_, ?_, ?_, ?_⟩
  · rw [hn3_vec, euclidean_fin4_vec_zero]
  · rw [hn3_vec, euclidean_fin4_vec_one]
  · rw [hn3_vec, euclidean_fin4_vec_two]
  · rw [hn3_vec, euclidean_fin4_vec_three]; linarith
private lemma exists_nat_mem_half_open_of_strictMono {f : ℕ → ℕ} (hf0 : f 0 = 0)
    (hmono : StrictMono f) (n : ℕ) :
    ∃ r : ℕ, f r ≤ n ∧ n < f (r + 1) := by
  classical
  have hex : ∃ r : ℕ, n < f (r + 1) := ⟨n, (Nat.lt_succ_self n).trans_le (hmono.id_le (n + 1))⟩
  let r := Nat.find hex
  refine ⟨r, ?_, Nat.find_spec hex⟩
  rcases r.eq_zero_or_pos with hr0 | hr_pos
  · rw [hr0, hf0]; exact Nat.zero_le n
  · have hmin := Nat.find_min hex (Nat.sub_lt hr_pos Nat.one_pos)
    rw [Nat.sub_add_cancel hr_pos] at hmin; exact not_lt.mp hmin
end RouteStream

/-! ### Affine-lattice orbit membership, non-positive orbit bounds, and `10p + 11q` periodicity -/
section PaperLemmasAndPeriodic
private lemma subset_range_maxDiff4Orbit_c4RouteIter (p : EuclideanSpace ℝ (Fin 4)) (r : ℕ) :
    Set.range (maxDiff4Orbit (c4RouteIter p r)) ⊆ Set.range (maxDiff4Orbit p) := by
  rintro _ ⟨m, rfl⟩
  exact ⟨m + c4RouteTime p r,
    by rw [← maxDiff4Homeomorph_iterate_c4RouteTime, maxDiff4Orbit_iterate]⟩
/-- For every tuple `p` in `IsCaseC4` and every `s : ℕ`, there exists `t ≤ s` such that the affine
combination `t * p 0 + p 1 - s * (p 3 - p 2)` lies in `[0, p 0]` and appears in
`Set.range (maxDiff4Orbit p)`. -/
theorem exists_nat_le_linear_comb_mem_orbit_of_isCaseC4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (s : ℕ) :
    ∃ t ≤ s, 0 ≤ (t : ℝ) * p 0 + p 1 - (s : ℝ) * (p 3 - p 2) ∧
      (t : ℝ) * p 0 + p 1 - (s : ℝ) * (p 3 - p 2) ≤ p 0 ∧
      (t : ℝ) * p 0 + p 1 - (s : ℝ) * (p 3 - p 2) ∈ Set.range (maxDiff4Orbit p) := by
  rcases isCaseC4_iff.mp hp with ⟨h03, h31, h12, _⟩
  rcases eq_or_lt_of_le (h12.trans h31) with heq | hlt
  · refine ⟨0, Nat.zero_le s, ?_, ?_, ⟨1, by rw [heq, maxDiff4Orbit_one]; ring⟩⟩ <;>
      · rw [heq]; simp only [Nat.cast_zero, zero_mul, zero_add, sub_self, mul_zero, sub_zero]
        linarith
  · obtain ⟨r, hsr_le, hs_lt⟩ :=
      exists_nat_mem_half_open_of_strictMono (c4RouteCumSub_zero p) (strictMono_c4RouteCumSub p) s
    rcases c4RouteIter_coords hp hlt r with ⟨hq0, hq1, hq2, hq3, hlt_r⟩
    have hc4_r := hp.isCaseC4_c4RouteIter hlt r
    have hr_le_sr : r ≤ c4RouteCumSub p r := le_c4RouteCumSub p r
    rw [c4RouteCumSub_succ, c4RouteSub_def] at hs_lt
    have hs_eq : s = c4RouteCumSub p r + (s - c4RouteCumSub p r) := (Nat.add_sub_of_le hsr_le).symm
    rcases le_or_gt (s - c4RouteCumSub p r) (c4RouteC3Visits (c4RouteIter p r)) with hj_le | hj_gt
    · rcases hc4_r.c3_nonneg_mem_orbit hlt_r hj_le with ⟨h0, hle3, hmem_r⟩
      have hval : (r : ℝ) * p 0 + p 1 - (s : ℝ) * (p 3 - p 2) =
          (c4RouteIter p r) 1 - ((s - c4RouteCumSub p r : ℕ) : ℝ) *
            ((c4RouteIter p r) 3 - (c4RouteIter p r) 2) := by
        rw [hq1, hq2, hq3]; conv_lhs => rw [hs_eq]
        push_cast; ring
      exact ⟨r, hr_le_sr.trans hsr_le, hval.symm ▸ h0,
        hval.symm ▸ (hle3.trans (hq3.trans_le h03)),
        subset_range_maxDiff4Orbit_c4RouteIter p r (hval.symm ▸ hmem_r)⟩
    · have hi_le : s - c4RouteCumSub p r - (c4RouteC3Visits (c4RouteIter p r) + 1) ≤
          c4RouteC1Visits (c4RouteIter p r) := by omega
      have hj_eq : s - c4RouteCumSub p r = c4RouteC3Visits (c4RouteIter p r) +
          (s - c4RouteCumSub p r - (c4RouteC3Visits (c4RouteIter p r) + 1)) + 1 := by omega
      rcases hc4_r.c1_nonneg_mem_orbit hlt_r hi_le with ⟨h0, hle0, hmem_r⟩
      have hval : ((r + 1 : ℕ) : ℝ) * p 0 + p 1 - (s : ℝ) * (p 3 - p 2) =
          (c4RouteIter p r) 0 + (c4RouteIter p r) 1 -
            ((c4RouteC3Visits (c4RouteIter p r) +
              (s - c4RouteCumSub p r - (c4RouteC3Visits (c4RouteIter p r) + 1)) + 1 : ℕ) : ℝ) *
            ((c4RouteIter p r) 3 - (c4RouteIter p r) 2) := by
        rw [hq0, hq1, hq2, hq3]; conv_lhs => rw [hs_eq, hj_eq]
        push_cast; ring
      exact ⟨r + 1, by omega, hval.symm ▸ h0, hval.symm ▸ (hle0.trans_eq hq0),
        subset_range_maxDiff4Orbit_c4RouteIter p r (hval.symm ▸ hmem_r)⟩
/-- Every non-positive term `maxDiff4Orbit p n ≤ 0` in the forward orbit of a tuple `p` in
`IsCaseC4` belongs to `Set.Icc (min (-p 2) (p 3 - p 0)) 0`. -/
theorem nonpos_orbit_mem_Icc_of_isCaseC4 {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p)
    {n : ℕ} (hn : maxDiff4Orbit p n ≤ 0) :
    maxDiff4Orbit p n ∈ Set.Icc (min (-p 2) (p 3 - p 0)) 0 := by
  rcases isCaseC4_iff.mp hp with ⟨_, h31, h12, h2⟩
  rcases eq_or_lt_of_le (h12.trans h31) with heq | hlt
  · have hper :=
      periodic_maxDiff4Orbit_eleven_of_isMonotonicMaxDiff4 (hp.isMonotonicMaxDiff4_of_eq heq)
    have hmod : maxDiff4Orbit p n = maxDiff4Orbit p (n % 11) := by
      conv_lhs => rw [← Nat.mod_add_div n 11, Nat.mul_comm 11 (n / 11)]
      exact hper.nat_mul (n / 11) (n % 11)
    rw [hmod] at hn ⊢
    exact mem_Icc_min_of_eq h2 hn (hp.orbit_lt_eleven_nonneg_or_eq (Nat.mod_lt n (by omega)))
  · obtain ⟨r, htr_le, hn_lt⟩ :=
      exists_nat_mem_half_open_of_strictMono (c4RouteTime_zero p) (strictMono_c4RouteTime p) n
    have hm_lt : n - c4RouteTime p r < c4RouteLen (c4RouteIter p r) := by
      rw [c4RouteTime_succ] at hn_lt; omega
    have hshift : maxDiff4Orbit p n = maxDiff4Orbit (c4RouteIter p r) (n - c4RouteTime p r) := by
      rw [← maxDiff4Homeomorph_iterate_c4RouteTime, maxDiff4Orbit_iterate,
        Nat.sub_add_cancel htr_le]
    rcases c4RouteIter_coords hp hlt r with ⟨hq0, _, hq2, hq3, hlt_r⟩
    rw [hshift] at hn ⊢
    have hmem := (hp.isCaseC4_c4RouteIter hlt r).nonpos_orbit_mem_Icc_lt_c4RouteLen hlt_r hm_lt hn
    rwa [hq0, hq2, hq3] at hmem
/-- Commuted-minimum form of `nonpos_orbit_mem_Icc_of_isCaseC4`: every non-positive orbit term for
`IsCaseC4 p` belongs to `Set.Icc (min (p 3 - p 0) (-p 2)) 0`. -/
theorem nonpos_orbit_mem_Icc_min_sub_of_isCaseC4 {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p)
    {n : ℕ} (hn : maxDiff4Orbit p n ≤ 0) :
    maxDiff4Orbit p n ∈ Set.Icc (min (p 3 - p 0) (-p 2)) 0 := by
  simpa only [min_comm (-p 2) (p 3 - p 0)] using nonpos_orbit_mem_Icc_of_isCaseC4 hp hn
private lemma iterate_zero_vec (m : ℕ) :
    maxDiff4Homeomorph^[m] (!₂[(0 : ℝ), 0, 0, 0] : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, 0, 0] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, maxDiff4Homeomorph_vec]
    exact vec_eq_of_three (by simp)
/-- Rational-ratio periodicity in `IsCaseC4`: if `IsCaseC4 y`, `1 ≤ p ≤ q`, and
`y 0 = ((q - p) / p) * (y 3 - y 2)`, then `maxDiff4Orbit y` is periodic with period
`10 * p + 11 * q`. -/
theorem periodic_maxDiff4Orbit_ten_mul_add_eleven_mul_of_le_of_isCaseC4
    {y : EuclideanSpace ℝ (Fin 4)} (hy : IsCaseC4 y) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hy0 : y 0 = ((q - p : ℕ) : ℝ) / (p : ℝ) * (y 3 - y 2)) :
    Function.Periodic (maxDiff4Orbit y) (10 * p + 11 * q) := by
  rw [periodic_maxDiff4Orbit_iff_iterate_eq]
  rcases isCaseC4_iff.mp hy with ⟨h03, h31, h12, h2⟩
  rcases eq_or_lt_of_le (h12.trans h31) with heq | hlt
  · have hy0_zero : y 0 = 0 := by rw [hy0, heq, sub_self, mul_zero]
    have hy_zero : y = !₂[0, 0, 0, 0] := euclidean_fin4_ext
      (by linarith : y 0 = 0) (by linarith : y 1 = 0)
      (by linarith : y 2 = 0) (by linarith : y 3 = 0)
    rw [hy_zero]; exact iterate_zero_vec (10 * p + 11 * q)
  · let v : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ !₂[y 0, t, y 2, y 3]
    have hv_cont : Continuous v := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      fin_cases i <;>
        [exact continuous_const; exact continuous_id; exact continuous_const;
         exact continuous_const]
    have hclosed : IsClosed {t : ℝ | maxDiff4Homeomorph^[10 * p + 11 * q] (v t) = v t} :=
      isClosed_eq ((maxDiff4Homeomorph.continuous.iterate (10 * p + 11 * q)).comp hv_cont) hv_cont
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hpy0 : (p : ℝ) * y 0 = ((q - p : ℕ) : ℝ) * (y 3 - y 2) := by
      rw [hy0, ← mul_assoc, mul_div_cancel₀ _ hp_pos.ne']
    have hIoo : Set.Ioo (y 2) (y 3) ⊆
        {t : ℝ | maxDiff4Homeomorph^[10 * p + 11 * q] (v t) = v t} := by
      intro t ht
      have hc4_vt : IsCaseC4 (v t) := by
        rw [isCaseC4_vec]; exact ⟨h03, ht.2.le, ht.1.le, h2⟩
      have hlt_vt : (v t) 2 < (v t) 3 := hlt
      let s := c4RouteCumSub (v t) p
      rcases c4RouteIter_coords hc4_vt hlt_vt p with ⟨_, hq1_p, hq2_p, hq3_p, _⟩
      rcases isCaseC4_iff.mp (hc4_vt.isCaseC4_c4RouteIter hlt_vt p) with ⟨_, h31_p, h12_p, _⟩
      rw [hq1_p, hq3_p] at h31_p; rw [hq1_p, hq2_p] at h12_p
      have hv0 : (v t) 0 = y 0 := rfl
      have hv1 : (v t) 1 = t := rfl
      have hv2 : (v t) 2 = y 2 := rfl
      have hv3 : (v t) 3 = y 3 := rfl
      rw [hv0, hv1, hv2, hv3, hpy0] at h31_p h12_p
      have hδ : 0 < y 3 - y 2 := sub_pos.mpr hlt
      have hdiff_lt_one : (((q - p : ℕ) : ℤ) - (s : ℤ) : ℝ) < 1 := by
        refine lt_of_mul_lt_mul_right ?_ hδ.le; push_cast; linarith [ht.1]
      have hneg_one_lt : (-1 : ℝ) < (((q - p : ℕ) : ℤ) - (s : ℤ) : ℝ) := by
        refine lt_of_mul_lt_mul_right ?_ hδ.le; push_cast; linarith [ht.2]
      have hint_lt1 : ((q - p : ℕ) : ℤ) - (s : ℤ) < 1 := by exact_mod_cast hdiff_lt_one
      have hint_gt1 : (-1 : ℤ) < ((q - p : ℕ) : ℤ) - (s : ℤ) := by exact_mod_cast hneg_one_lt
      have hs_eq : s = q - p := by omega
      have htime : c4RouteTime (v t) p = 10 * p + 11 * q := by
        rw [c4RouteTime_eq_ten_mul_add_eleven_mul,
          show c4RouteCumSub (v t) p = q - p from hs_eq, Nat.add_sub_of_le hpq]
      change maxDiff4Homeomorph^[10 * p + 11 * q] (v t) = v t
      rw [← htime, maxDiff4Homeomorph_iterate_c4RouteTime, hc4_vt.c4RouteIter_eq hlt_vt p,
        hv0, hv1, hv2, hv3, hpy0, show c4RouteCumSub (v t) p = q - p from hs_eq]
      exact vec_eq_of_one (by ring)
    have hIcc : Set.Icc (y 2) (y 3) ⊆
        {t : ℝ | maxDiff4Homeomorph^[10 * p + 11 * q] (v t) = v t} := by
      rw [← closure_Ioo hlt.ne]; exact closure_minimal hIoo hclosed
    have hy_eq : v (y 1) = y := euclidean_fin4_ext rfl rfl rfl rfl
    simpa only [Set.mem_ofPred_eq, hy_eq] using hIcc ⟨h12, h31⟩
/-- If `IsCaseC4 y`, `1 ≤ p`, `2 * p + 1 ≤ q`, and `y 0 = ((q - p) / p) * (y 3 - y 2)`, then
`maxDiff4Orbit y` is periodic with period `10 * p + 11 * q`. -/
theorem periodic_maxDiff4Orbit_ten_mul_add_eleven_mul_of_isCaseC4
    {y : EuclideanSpace ℝ (Fin 4)} (hy : IsCaseC4 y) {p q : ℕ} (hp : 1 ≤ p) (hq : 2 * p + 1 ≤ q)
    (hy0 : y 0 = ((q - p : ℕ) : ℝ) / (p : ℝ) * (y 3 - y 2)) :
    Function.Periodic (maxDiff4Orbit y) (10 * p + 11 * q) :=
  periodic_maxDiff4Orbit_ten_mul_add_eleven_mul_of_le_of_isCaseC4 hy hp (by omega) hy0
/-- Under `IsCaseC4 y`, `1 ≤ p ≤ q`, and `y 0 = ((q - p) / p) * (y 3 - y 2)`, the tuple `y`
satisfies `IsPeriodicMaxDiff4 y`. -/
theorem isPeriodicMaxDiff4_of_ten_mul_add_eleven_mul_of_le_of_isCaseC4
    {y : EuclideanSpace ℝ (Fin 4)} (hy : IsCaseC4 y) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hy0 : y 0 = ((q - p : ℕ) : ℝ) / (p : ℝ) * (y 3 - y 2)) :
    IsPeriodicMaxDiff4 y :=
  isPeriodicMaxDiff4_iff.mpr
    ⟨10 * p + 11 * q, by omega,
      periodic_maxDiff4Orbit_ten_mul_add_eleven_mul_of_le_of_isCaseC4 hy hp hpq hy0⟩
/-- Under `IsCaseC4 y`, `1 ≤ p`, `2 * p + 1 ≤ q`, and `y 0 = ((q - p) / p) * (y 3 - y 2)`, the
tuple `y` satisfies `IsPeriodicMaxDiff4 y`. -/
theorem isPeriodicMaxDiff4_of_ten_mul_add_eleven_mul_of_isCaseC4
    {y : EuclideanSpace ℝ (Fin 4)} (hy : IsCaseC4 y) {p q : ℕ} (hp : 1 ≤ p) (hq : 2 * p + 1 ≤ q)
    (hy0 : y 0 = ((q - p : ℕ) : ℝ) / (p : ℝ) * (y 3 - y 2)) :
    IsPeriodicMaxDiff4 y :=
  isPeriodicMaxDiff4_of_ten_mul_add_eleven_mul_of_le_of_isCaseC4 hy hp (by omega) hy0
end PaperLemmasAndPeriodic

/-! ### Negative-branch affine-lattice partition theorems -/
section NegativePartitions
private noncomputable def c4RouteIdx (p : EuclideanSpace ℝ (Fin 4)) (n : ℕ) : ℕ :=
  Classical.choose <|
    exists_nat_mem_half_open_of_strictMono (c4RouteCumSub_zero p) (strictMono_c4RouteCumSub p) n
private lemma c4RouteIdx_spec (p : EuclideanSpace ℝ (Fin 4)) (n : ℕ) :
    c4RouteCumSub p (c4RouteIdx p n) ≤ n ∧ n < c4RouteCumSub p (c4RouteIdx p n + 1) :=
  Classical.choose_spec <|
    exists_nat_mem_half_open_of_strictMono (c4RouteCumSub_zero p) (strictMono_c4RouteCumSub p) n
/-- `C_1` negative-branch affine-lattice partition: for every `p` in `IsCaseC4` with `p 2 < p 3`,
there exists `t : ℕ → ℤ` such that for every `n : ℕ`, the term
`u = t n * p 0 + p 1 - n * (p 3 - p 2)` lies in `[-p 0, 0]` and either satisfies `u ≤ p 3 - p 0`
or belongs to `Set.range (maxDiff4Orbit p)`. -/
theorem exists_neg_c1_partition_of_isCaseC4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hlt : p 2 < p 3) :
    ∃ t : ℕ → ℤ, ∀ n : ℕ,
      let u := (t n : ℝ) * p 0 + p 1 - (n : ℝ) * (p 3 - p 2)
      (-p 0 ≤ u ∧ u ≤ 0) ∧ (u ≤ p 3 - p 0 ∨ u ∈ Set.range (maxDiff4Orbit p)) := by
  classical
  refine ⟨fun n ↦
    let r := c4RouteIdx p n
    if n - c4RouteCumSub p r ≤ c4RouteC3Visits (c4RouteIter p r) then (r : ℤ) - 1 else (r : ℤ),
    fun n ↦ ?_⟩
  rcases isCaseC4_iff.mp hp with ⟨h03, _, _, _⟩
  dsimp only
  rcases c4RouteIdx_spec p n with ⟨hsr_le, hn_lt⟩
  set r := c4RouteIdx p n
  rcases c4RouteIter_coords hp hlt r with ⟨hq0, hq1, hq2, hq3, hlt_r⟩
  have hc4_r := hp.isCaseC4_c4RouteIter hlt r
  rw [c4RouteCumSub_succ, c4RouteSub_def] at hn_lt
  have hn_cast : (n : ℝ) = (c4RouteCumSub p r : ℝ) + ((n - c4RouteCumSub p r : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le hsr_le).symm
  split_ifs with hj_le
  · rcases hc4_r.c3_nonneg_mem_orbit hlt_r hj_le with ⟨h0_v, hle3_v, _⟩
    rw [hq2, hq3] at h0_v hle3_v
    have hu_eq : (((r : ℤ) - 1 : ℤ) : ℝ) * p 0 + p 1 - (n : ℝ) * (p 3 - p 2) =
        ((c4RouteIter p r) 1 - ((n - c4RouteCumSub p r : ℕ) : ℝ) * (p 3 - p 2)) - p 0 := by
      rw [hq1, hn_cast]; push_cast; ring
    rw [hu_eq]
    exact ⟨⟨by linarith, by linarith⟩, Or.inl (by linarith)⟩
  · set i := n - c4RouteCumSub p r - (c4RouteC3Visits (c4RouteIter p r) + 1)
    have hi : i < c4RouteC1Visits (c4RouteIter p r) := by omega
    have hj_cast : ((n - c4RouteCumSub p r : ℕ) : ℝ) =
        ((c4RouteC3Visits (c4RouteIter p r) + (i + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
    rcases hc4_r.c1_loop_step_spec hlt_r hi with ⟨_, _, _, ho4, hb4, _, _⟩
    rw [hq0, hq2, hq3] at hb4; rw [hq2, hq3] at ho4
    have hu_eq : ((r : ℤ) : ℝ) * p 0 + p 1 - (n : ℝ) * (p 3 - p 2) =
        (c4RouteIter p r) 1 -
          ((c4RouteC3Visits (c4RouteIter p r) + (i + 1) : ℕ) : ℝ) * (p 3 - p 2) := by
      rw [hq1, hn_cast, hj_cast]; push_cast; ring
    rw [hu_eq]
    exact ⟨⟨by linarith [hb4.1], hb4.2⟩,
      Or.inr (subset_range_maxDiff4Orbit_c4RouteIter p r ⟨_, ho4⟩)⟩
/-- `C_3` negative-branch affine-lattice partition: for every `p` in `IsCaseC4` with `p 2 < p 3`,
there exists `t : ℕ → ℤ` such that for every `n : ℕ`, the term
`u = t n * p 0 + (p 1 - p 3) - n * (p 3 - p 2)` lies in `[-p 0, 0]` and either satisfies
`u ≤ -p 2` or belongs to `Set.range (maxDiff4Orbit p)`. -/
theorem exists_neg_c3_partition_of_isCaseC4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hlt : p 2 < p 3) :
    ∃ t : ℕ → ℤ, ∀ n : ℕ,
      let u := (t n : ℝ) * p 0 + (p 1 - p 3) - (n : ℝ) * (p 3 - p 2)
      (-p 0 ≤ u ∧ u ≤ 0) ∧ (u ≤ -p 2 ∨ u ∈ Set.range (maxDiff4Orbit p)) := by
  refine ⟨fun n ↦ (c4RouteIdx p n : ℤ), fun n ↦ ?_⟩
  rcases isCaseC4_iff.mp hp with ⟨h03, _, _, h2⟩
  rcases c4RouteIdx_spec p n with ⟨hsr_le, hn_lt⟩
  set r := c4RouteIdx p n
  rcases c4RouteIter_coords hp hlt r with ⟨hq0, hq1, hq2, hq3, hlt_r⟩
  have hc4_r := hp.isCaseC4_c4RouteIter hlt r
  rw [c4RouteCumSub_succ, c4RouteSub_def] at hn_lt
  have hn_cast : (n : ℝ) = (c4RouteCumSub p r : ℝ) + ((n - c4RouteCumSub p r : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le hsr_le).symm
  dsimp only
  have hu_eq : ((r : ℤ) : ℝ) * p 0 + (p 1 - p 3) - (n : ℝ) * (p 3 - p 2) =
      ((c4RouteIter p r) 1 - ((n - c4RouteCumSub p r : ℕ) : ℝ) * (p 3 - p 2)) - p 3 := by
    rw [hq1, hn_cast]; push_cast; ring
  rw [hu_eq]
  rcases lt_trichotomy (n - c4RouteCumSub p r) (c4RouteC3Visits (c4RouteIter p r)) with
    hj_lt | hj_eq | hj_gt
  · rcases hc4_r.c3_loop_step_spec hlt_r hj_lt with ⟨_, _, ho6, hb6, _, _, _⟩
    rw [hq2, hq3] at ho6 hb6
    exact ⟨⟨by linarith [hb6.1], hb6.2⟩,
      Or.inr (subset_range_maxDiff4Orbit_c4RouteIter p r ⟨_, ho6⟩)⟩
  · rcases hc4_r.c2_entry_spec hlt_r with ⟨_, _, h0_v, hle_diff⟩
    rw [hq2, hq3] at h0_v hle_diff; rw [hj_eq]
    exact ⟨⟨by linarith, by linarith⟩, Or.inl (by linarith)⟩
  · set i := n - c4RouteCumSub p r - (c4RouteC3Visits (c4RouteIter p r) + 1)
    have hi : i < c4RouteC1Visits (c4RouteIter p r) := by omega
    have hj_eq : n - c4RouteCumSub p r = c4RouteC3Visits (c4RouteIter p r) + (i + 1) := by omega
    rcases hc4_r.c1_loop_step_spec hlt_r hi with ⟨_, _, _, _, hb4, _, _⟩
    rw [hq0, hq2, hq3] at hb4; rw [hj_eq]
    exact ⟨⟨by linarith [hb4.1], by linarith [hb4.2]⟩, Or.inl (by linarith [hb4.2])⟩
end NegativePartitions

end Papers.arxiv_2306_12061
