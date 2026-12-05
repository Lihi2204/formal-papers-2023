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

public import Papers.arxiv_2306_12061.Periodicity

import Papers.arxiv_2306_12061.Diophantine

/-!
# Compact-Interval Accumulation Sets of Non-Periodic Fourth-Order Max-Type Orbits

This module completes the determination of the accumulation point sets of non-periodic solutions of
the fourth-order max-type difference equation
$$x_{n+4} = \max\{x_{n+3}, x_{n+2}, x_{n+1}, 0\} - x_n$$
from Antonio Linero Bas, Víctor Mañosa, and Daniel Nieves Roldán, *On the accumulation points of
non-periodic orbits of a difference equation of fourth order*
(`LinManNiev-2023.tex`, Sections 1, 4, and 5).

Starting from a non-periodic initial condition `p` in canonical configuration `IsCaseC4`, we prove
that the non-negative orbit terms are dense in `[0, p 0]`, the non-positive orbit terms are dense in
`[min (p 3 - p 0) (-p 2), 0]`, and both `maxDiff4AccPts p` and
`closure (Set.range (maxDiff4Orbit p))` coincide with the non-degenerate compact interval
`[min (p 3 - p 0) (-p 2), p 0]`. Combining this with shift-equivalence reduction yields the main
theorem for arbitrary real initial conditions generating non-periodic orbits, its `ω`-limit
coordinate-projection reformulation, and complete verifications of both numerical benchmark
trajectories `(2√2, 2, 0, 1)` and `(√2 + 10√3, 1, 2, 0)`.

## Main declarations

- **Density of non-negative orbit terms**:
  `Icc_zero_first_subset_closure_nonneg_orbit_of_isCaseC4`,
  `closure_nonneg_orbit_eq_Icc_of_isCaseC4`,
  `Icc_zero_first_subset_closure_orbit_of_isCaseC4`.
- **Density of non-positive orbit terms**:
  `Icc_sub_zero_subset_closure_nonpos_orbit_of_isCaseC4`,
  `Icc_neg_zero_subset_closure_nonpos_orbit_of_isCaseC4`,
  `min_sub_neg_lt_zero_of_isCaseC4_of_isNonPeriodicMaxDiff4`,
  `closure_nonpos_orbit_eq_Icc_of_isCaseC4`.
- **Main accumulation-interval theorem and `ω`-limit projection**:
  `maxDiff4AccPts_eq_Icc_of_isCaseC4`,
  `closure_range_maxDiff4Orbit_eq_Icc_of_isCaseC4`,
  `exists_equiv_isCaseC4_and_maxDiff4AccPts_eq_Icc`,
  `exists_lt_maxDiff4AccPts_eq_Icc`,
  `image_first_omegaLimit_eq_Icc_of_isCaseC4`,
  `exists_equiv_isCaseC4_image_first_omegaLimit_eq_Icc`.
- **Concrete trajectories and joint intended-domain non-vacuity**:
  `maxDiff4Homeomorph_iterate_eleven_example1`, `maxDiff4Equiv_example1`,
  `isCaseC4_example1_reduced`, `isNonPeriodicMaxDiff4_example1_reduced`,
  `isNonPeriodicMaxDiff4_example1`, `maxDiff4AccPts_example1`,
  `irrational_sqrt_two_add_ten_mul_sqrt_three`,
  `maxDiff4Homeomorph_iterate_186_example2`, `maxDiff4Equiv_example2`,
  `mem_strictCaseC4Open_example2_reduced`, `isCaseC4_example2_reduced`,
  `isNonPeriodicMaxDiff4_example2_reduced`, `isNonPeriodicMaxDiff4_example2`,
  `maxDiff4AccPts_example2`, `joint_nonvacuity_example2_reduced`.

## Source correspondence

Corresponds to `LinManNiev-2023.tex`:
- Section 1, `\label{t:teoprincipal}` (`lines 144–146`) and Section 4.2.4, `\label{Sec_main}`
  (`lines 542–547`): `maxDiff4AccPts_eq_Icc_of_isCaseC4`,
  `closure_range_maxDiff4Orbit_eq_Icc_of_isCaseC4`,
  `exists_equiv_isCaseC4_and_maxDiff4AccPts_eq_Icc`, `exists_lt_maxDiff4AccPts_eq_Icc`.
- Section 4.1, `\label{Sec_positive}` (`lines 310–327`, density of non-negative orbit terms in
  `[0, x]`): `Icc_zero_first_subset_closure_nonneg_orbit_of_isCaseC4`,
  `closure_nonneg_orbit_eq_Icc_of_isCaseC4`, `Icc_zero_first_subset_closure_orbit_of_isCaseC4`.
- Sections 4.2.2–4.2.3, `\label{ss:negativosA}` and `\label{ss:negativosB}` (`lines 450–540`,
  density of non-positive orbit terms in `[w - x, 0]`, `[-z, 0]`, and `[\min\{w - x, -z\}, 0]`):
  `Icc_sub_zero_subset_closure_nonpos_orbit_of_isCaseC4`,
  `Icc_neg_zero_subset_closure_nonpos_orbit_of_isCaseC4`,
  `min_sub_neg_lt_zero_of_isCaseC4_of_isNonPeriodicMaxDiff4`,
  `closure_nonpos_orbit_eq_Icc_of_isCaseC4`.
- Section 5, and `\label{f:2}` (`lines 555–572`,
  `ω`-limit projection and concrete orbits `(2√2, 2, 0, 1)` and `(√2 + 10√3, 1, 2, 0)`):
  `image_first_omegaLimit_eq_Icc_of_isCaseC4`,
  `exists_equiv_isCaseC4_image_first_omegaLimit_eq_Icc`,
  `maxDiff4Homeomorph_iterate_eleven_example1`, `maxDiff4Equiv_example1`,
  `isCaseC4_example1_reduced`, `isNonPeriodicMaxDiff4_example1_reduced`,
  `isNonPeriodicMaxDiff4_example1`, `maxDiff4AccPts_example1`,
  `irrational_sqrt_two_add_ten_mul_sqrt_three`,
  `maxDiff4Homeomorph_iterate_186_example2`, `maxDiff4Equiv_example2`,
  `mem_strictCaseC4Open_example2_reduced`, `isCaseC4_example2_reduced`,
  `isNonPeriodicMaxDiff4_example2_reduced`, `isNonPeriodicMaxDiff4_example2`,
  `maxDiff4AccPts_example2`, `joint_nonvacuity_example2_reduced`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_12061

/-! ### Density of non-negative orbit terms (`[0, p 0]`) -/

section NonNegativeDensity

/-- For every non-periodic tuple `p` in `IsCaseC4`, the interval `Set.Icc 0 (p 0)` is contained in
the closure of the non-negative terms of `Set.range (maxDiff4Orbit p)`. -/
theorem Icc_zero_first_subset_closure_nonneg_orbit_of_isCaseC4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) :
    Set.Icc 0 (p 0) ⊆ closure {u ∈ Set.range (maxDiff4Orbit p) | 0 ≤ u} := by
  have hx_pos : 0 < p 0 := hp.first_pos_of_isNonPeriodicMaxDiff4 hnp
  have hirr : Irrational ((p 3 - p 2) / p 0) :=
    (isNonPeriodicMaxDiff4_iff_irrational_of_isCaseC4 hp).mp hnp
  let t : ℕ → ℕ := fun s ↦
    Classical.choose (exists_nat_le_linear_comb_mem_orbit_of_isCaseC4 hp s)
  have ht_spec : ∀ s : ℕ,
      (0 ≤ (t s : ℝ) * p 0 + p 1 - (s : ℝ) * (p 3 - p 2) ∧
        (t s : ℝ) * p 0 + p 1 - (s : ℝ) * (p 3 - p 2) ≤ p 0) ∧
        (t s : ℝ) * p 0 + p 1 - (s : ℝ) * (p 3 - p 2) ∈ Set.range (maxDiff4Orbit p) := fun s ↦ by
    rcases Classical.choose_spec (exists_nat_le_linear_comb_mem_orbit_of_isCaseC4 hp s) with
      ⟨_, h0, hle, hmem⟩
    exact ⟨⟨h0, hle⟩, hmem⟩
  have hdense := dense_in_Icc_pos_of_fract hx_pos hirr (fun s ↦ (ht_spec s).1)
  refine hdense.trans (closure_mono ?_)
  rintro _ ⟨s, rfl⟩
  exact ⟨(ht_spec s).2, (ht_spec s).1.1⟩

/-- For every non-periodic tuple `p` in `IsCaseC4`, the closure of the non-negative terms of
`Set.range (maxDiff4Orbit p)` equals `Set.Icc 0 (p 0)`. -/
theorem closure_nonneg_orbit_eq_Icc_of_isCaseC4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) :
    closure {u ∈ Set.range (maxDiff4Orbit p) | 0 ≤ u} = Set.Icc 0 (p 0) :=
  Set.Subset.antisymm
    (closure_minimal
      (fun _ ⟨hu_mem, hu_nonneg⟩ ↦ ⟨hu_nonneg, hp.isGreatest_range_maxDiff4Orbit.2 hu_mem⟩)
      isClosed_Icc)
    (Icc_zero_first_subset_closure_nonneg_orbit_of_isCaseC4 hp hnp)

/-- For every non-periodic tuple `p` in `IsCaseC4`, `Set.Icc 0 (p 0)` is contained in
`closure (Set.range (maxDiff4Orbit p))`. -/
theorem Icc_zero_first_subset_closure_orbit_of_isCaseC4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) :
    Set.Icc 0 (p 0) ⊆ closure (Set.range (maxDiff4Orbit p)) :=
  (Icc_zero_first_subset_closure_nonneg_orbit_of_isCaseC4 hp hnp).trans
    (closure_mono fun _ h ↦ h.1)

end NonNegativeDensity

/-! ### Density of non-positive orbit terms (`[min (p 3 - p 0) (-p 2), 0]`) -/

section NonPositiveDensity

private lemma Icc_subset_closure_of_neg_partition {x c δ a : ℝ} {S : Set ℝ} {t : ℕ → ℤ}
    (hx : 0 < x) (hδ : Irrational (δ / x)) (ha_ge : -x ≤ a) (ha_lt : a < 0)
    (ht : ∀ n : ℕ,
      let u := (t n : ℝ) * x + c - (n : ℝ) * δ
      (-x ≤ u ∧ u ≤ 0) ∧ (u ≤ a ∨ u ∈ S)) :
    Set.Icc a 0 ⊆ closure S := by
  have hdense := dense_in_Icc_neg_of_fract hx hδ (fun n ↦ (ht n).1)
  rw [← closure_Ioo ha_lt.ne]
  refine closure_minimal ?_ isClosed_closure
  intro z hz
  have hz_cl := hdense ⟨ha_ge.trans hz.1.le, hz.2.le⟩
  rw [mem_closure_iff]
  intro V hV hzV
  obtain ⟨_, ⟨huV, ha_lt_u⟩, n, rfl⟩ :=
    mem_closure_iff.mp hz_cl (V ∩ Set.Ioi a) (hV.inter isOpen_Ioi) ⟨hzV, hz.1⟩
  rcases (ht n).2 with hu_le | hu_mem
  · exact absurd hu_le (not_le_of_gt ha_lt_u)
  · exact ⟨_, huV, hu_mem⟩

/-- For every non-periodic tuple `p` in `IsCaseC4`, the interval `Set.Icc (p 3 - p 0) 0` is
contained in the closure of the non-positive terms of `Set.range (maxDiff4Orbit p)`. -/
theorem Icc_sub_zero_subset_closure_nonpos_orbit_of_isCaseC4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) :
    Set.Icc (p 3 - p 0) 0 ⊆ closure {u ∈ Set.range (maxDiff4Orbit p) | u ≤ 0} := by
  rcases isCaseC4_iff.mp hp with ⟨h03, h31, h12, h2⟩
  rcases eq_or_lt_of_le (sub_nonpos.mpr h03) with heq | hlt_sub
  · rw [heq, Set.Icc_self]
    refine Set.singleton_subset_iff.mpr (subset_closure ⟨⟨4, ?_⟩, le_rfl⟩)
    rw [hp.orbit_four_to_ten.1, heq]
  · have hx_pos : 0 < p 0 := hp.first_pos_of_isNonPeriodicMaxDiff4 hnp
    have hlt : p 2 < p 3 := hp.lt_of_isNonPeriodicMaxDiff4 hnp
    have hirr : Irrational ((p 3 - p 2) / p 0) :=
      (isNonPeriodicMaxDiff4_iff_irrational_of_isCaseC4 hp).mp hnp
    obtain ⟨t, ht⟩ := exists_neg_c1_partition_of_isCaseC4 hp hlt
    refine Icc_subset_closure_of_neg_partition (c := p 1) (t := t) hx_pos hirr (by linarith)
      hlt_sub fun n ↦ ?_
    rcases ht n with ⟨hbdd, hor⟩
    exact ⟨hbdd, hor.imp id fun hmem ↦ ⟨hmem, hbdd.2⟩⟩

/-- For every non-periodic tuple `p` in `IsCaseC4`, the interval `Set.Icc (-p 2) 0` is contained in
the closure of the non-positive terms of `Set.range (maxDiff4Orbit p)`. -/
theorem Icc_neg_zero_subset_closure_nonpos_orbit_of_isCaseC4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) :
    Set.Icc (-p 2) 0 ⊆ closure {u ∈ Set.range (maxDiff4Orbit p) | u ≤ 0} := by
  rcases isCaseC4_iff.mp hp with ⟨h03, h31, h12, h2⟩
  rcases eq_or_lt_of_le (neg_nonpos.mpr h2) with heq | hlt_neg
  · rw [heq, Set.Icc_self]
    refine Set.singleton_subset_iff.mpr (subset_closure ⟨⟨7, ?_⟩, le_rfl⟩)
    rw [hp.orbit_four_to_ten.2.2.2.1, heq]
  · have hx_pos : 0 < p 0 := hp.first_pos_of_isNonPeriodicMaxDiff4 hnp
    have hlt : p 2 < p 3 := hp.lt_of_isNonPeriodicMaxDiff4 hnp
    have hirr : Irrational ((p 3 - p 2) / p 0) :=
      (isNonPeriodicMaxDiff4_iff_irrational_of_isCaseC4 hp).mp hnp
    obtain ⟨t, ht⟩ := exists_neg_c3_partition_of_isCaseC4 hp hlt
    refine Icc_subset_closure_of_neg_partition (c := p 1 - p 3) (t := t) hx_pos hirr (by linarith)
      hlt_neg fun n ↦ ?_
    rcases ht n with ⟨hbdd, hor⟩
    exact ⟨hbdd, hor.imp id fun hmem ↦ ⟨hmem, hbdd.2⟩⟩

/-- For every non-periodic tuple `p` in `IsCaseC4`, the lower endpoint `min (p 3 - p 0) (-p 2)` is
strictly negative. -/
theorem min_sub_neg_lt_zero_of_isCaseC4_of_isNonPeriodicMaxDiff4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) :
    min (p 3 - p 0) (-p 2) < 0 := by
  rw [min_lt_iff]
  by_contra! hge
  rcases isCaseC4_iff.mp hp with ⟨h03, _, _, h2⟩
  have heq03 : p 3 = p 0 := by linarith [hge.1]
  have hp2_zero : p 2 = 0 := by linarith [hge.2]
  have hx_pos : 0 < p 0 := hp.first_pos_of_isNonPeriodicMaxDiff4 hnp
  have hirr := (isNonPeriodicMaxDiff4_iff_irrational_of_isCaseC4 hp).mp hnp
  have hrat : (p 3 - p 2) / p 0 = ((1 : ℚ) : ℝ) := by
    rw [heq03, hp2_zero, sub_zero, div_self hx_pos.ne', Rat.cast_one]
  exact hirr ⟨1, hrat.symm⟩

/-- For every non-periodic tuple `p` in `IsCaseC4`, the closure of the non-positive terms of
`Set.range (maxDiff4Orbit p)` equals `Set.Icc (min (p 3 - p 0) (-p 2)) 0`. -/
theorem closure_nonpos_orbit_eq_Icc_of_isCaseC4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) :
    closure {u ∈ Set.range (maxDiff4Orbit p) | u ≤ 0} =
      Set.Icc (min (p 3 - p 0) (-p 2)) 0 := by
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ isClosed_Icc
    rintro _ ⟨⟨n, rfl⟩, hn⟩
    exact nonpos_orbit_mem_Icc_min_sub_of_isCaseC4 hp hn
  · rcases min_choice (p 3 - p 0) (-p 2) with hmin | hmin <;> rw [hmin]
    · exact Icc_sub_zero_subset_closure_nonpos_orbit_of_isCaseC4 hp hnp
    · exact Icc_neg_zero_subset_closure_nonpos_orbit_of_isCaseC4 hp hnp

end NonPositiveDensity

/-! ### Main accumulation-interval theorem and `ω`-limit projection -/

section MainTheoremAndOmegaLimit

private lemma accPts_and_closure_eq_Icc_of_isCaseC4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) :
    maxDiff4AccPts p = Set.Icc (min (p 3 - p 0) (-p 2)) (p 0) ∧
      closure (Set.range (maxDiff4Orbit p)) = Set.Icc (min (p 3 - p 0) (-p 2)) (p 0) := by
  have hmin_lt : min (p 3 - p 0) (-p 2) < 0 :=
    min_sub_neg_lt_zero_of_isCaseC4_of_isNonPeriodicMaxDiff4 hp hnp
  have hx_pos : 0 < p 0 := hp.first_pos_of_isNonPeriodicMaxDiff4 hnp
  have hmem : ∀ n : ℕ, maxDiff4Orbit p n ∈ Set.Icc (min (p 3 - p 0) (-p 2)) (p 0) := fun n ↦ by
    refine ⟨?_, hp.isGreatest_range_maxDiff4Orbit.2 ⟨n, rfl⟩⟩
    rcases le_or_gt (maxDiff4Orbit p n) 0 with hn | hn
    · exact (nonpos_orbit_mem_Icc_min_sub_of_isCaseC4 hp hn).1
    · exact hmin_lt.le.trans hn.le
  have hdense : Set.Icc (min (p 3 - p 0) (-p 2)) (p 0) ⊆
      closure (Set.range (maxDiff4Orbit p)) := by
    intro x hx
    rcases le_total x 0 with hx0 | hx0
    · have hx_nonpos : x ∈ closure {u ∈ Set.range (maxDiff4Orbit p) | u ≤ 0} := by
        rw [closure_nonpos_orbit_eq_Icc_of_isCaseC4 hp hnp]
        exact ⟨hx.1, hx0⟩
      exact closure_mono (Set.sep_subset _ _) hx_nonpos
    · exact Icc_zero_first_subset_closure_orbit_of_isCaseC4 hp hnp ⟨hx0, hx.2⟩
  rw [maxDiff4AccPts_def]
  exact mapClusterPt_eq_Icc_of_mem_of_dense (hmin_lt.trans hx_pos) hmem hdense

/-- For every non-periodic tuple `p` in `IsCaseC4`, the scalar accumulation point set
`maxDiff4AccPts p` equals the compact interval `Set.Icc (min (p 3 - p 0) (-p 2)) (p 0)`. -/
theorem maxDiff4AccPts_eq_Icc_of_isCaseC4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) :
    maxDiff4AccPts p = Set.Icc (min (p 3 - p 0) (-p 2)) (p 0) :=
  (accPts_and_closure_eq_Icc_of_isCaseC4 hp hnp).1

/-- For every non-periodic tuple `p` in `IsCaseC4`, the closure of `Set.range (maxDiff4Orbit p)`
equals `Set.Icc (min (p 3 - p 0) (-p 2)) (p 0)`. -/
theorem closure_range_maxDiff4Orbit_eq_Icc_of_isCaseC4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) :
    closure (Set.range (maxDiff4Orbit p)) = Set.Icc (min (p 3 - p 0) (-p 2)) (p 0) :=
  (accPts_and_closure_eq_Icc_of_isCaseC4 hp hnp).2

/-- Every initial condition `p : EuclideanSpace ℝ (Fin 4)` generating a non-periodic orbit is
shift-equivalent (`MaxDiff4Equiv`) to a tuple `q` in `IsCaseC4` with `q 0 > 0` greatest in
`Set.range (maxDiff4Orbit p)` and `(q 3 - q 2) / q 0` irrational, and its accumulation point set
`maxDiff4AccPts p` is the proper compact interval `Set.Icc (min (q 3 - q 0) (-q 2)) (q 0)`. -/
theorem exists_equiv_isCaseC4_and_maxDiff4AccPts_eq_Icc {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsNonPeriodicMaxDiff4 p) :
    ∃ q : EuclideanSpace ℝ (Fin 4),
      MaxDiff4Equiv p q ∧
        IsGreatest (Set.range (maxDiff4Orbit p)) (q 0) ∧
        IsCaseC4 q ∧
        0 < q 0 ∧
        Irrational ((q 3 - q 2) / q 0) ∧
        min (q 3 - q 0) (-q 2) < q 0 ∧
        IsCompact (maxDiff4AccPts p) ∧
        maxDiff4AccPts p = Set.Icc (min (q 3 - q 0) (-q 2)) (q 0) := by
  obtain ⟨q, heq, hq_c4, hgreat, -⟩ := hp.exists_equiv_isCaseC4
  have hnp_q : IsNonPeriodicMaxDiff4 q := heq.isNonPeriodicMaxDiff4_iff.mp hp
  have hq0_pos : 0 < q 0 := hq_c4.first_pos_of_isNonPeriodicMaxDiff4 hnp_q
  have hirr : Irrational ((q 3 - q 2) / q 0) :=
    (isNonPeriodicMaxDiff4_iff_irrational_of_isCaseC4 hq_c4).mp hnp_q
  have hmin_lt : min (q 3 - q 0) (-q 2) < q 0 :=
    (min_sub_neg_lt_zero_of_isCaseC4_of_isNonPeriodicMaxDiff4 hq_c4 hnp_q).trans hq0_pos
  have hacc : maxDiff4AccPts p = Set.Icc (min (q 3 - q 0) (-q 2)) (q 0) :=
    heq.maxDiff4AccPts_eq.trans (maxDiff4AccPts_eq_Icc_of_isCaseC4 hq_c4 hnp_q)
  exact ⟨q, heq, hgreat, hq_c4, hq0_pos, hirr, hmin_lt, isCompact_maxDiff4AccPts p, hacc⟩

/-- For every non-periodic initial condition `p : EuclideanSpace ℝ (Fin 4)`, the accumulation point
set `maxDiff4AccPts p` is a non-degenerate compact interval `Set.Icc a b` with `a < b`. -/
theorem exists_lt_maxDiff4AccPts_eq_Icc {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsNonPeriodicMaxDiff4 p) :
    ∃ a b : ℝ, a < b ∧ IsCompact (Set.Icc a b) ∧ maxDiff4AccPts p = Set.Icc a b := by
  obtain ⟨q, -, -, -, -, -, hlt, -, hacc⟩ := exists_equiv_isCaseC4_and_maxDiff4AccPts_eq_Icc hp
  exact ⟨min (q 3 - q 0) (-q 2), q 0, hlt, isCompact_Icc, hacc⟩

/-- For every non-periodic tuple `p` in `IsCaseC4`, the coordinate-`0` projection of the `ω`-limit
set `{q | MapClusterPt q Filter.atTop (fun n ↦ maxDiff4Homeomorph^[n] p)}` equals
`Set.Icc (min (p 3 - p 0) (-p 2)) (p 0)`. -/
theorem image_first_omegaLimit_eq_Icc_of_isCaseC4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) :
    (fun q : EuclideanSpace ℝ (Fin 4) ↦ q 0) ''
      {q | MapClusterPt q Filter.atTop (fun n ↦ maxDiff4Homeomorph^[n] p)} =
      Set.Icc (min (p 3 - p 0) (-p 2)) (p 0) :=
  (maxDiff4AccPts_eq_image_omegaLimit p).symm.trans (maxDiff4AccPts_eq_Icc_of_isCaseC4 hp hnp)

/-- For every non-periodic initial condition `p`, there exists a shift-equivalent tuple `q` in
`IsCaseC4` such that the coordinate-`0` projection of the `ω`-limit set of `p` equals
`Set.Icc (min (q 3 - q 0) (-q 2)) (q 0)`. -/
theorem exists_equiv_isCaseC4_image_first_omegaLimit_eq_Icc {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsNonPeriodicMaxDiff4 p) :
    ∃ q : EuclideanSpace ℝ (Fin 4),
      MaxDiff4Equiv p q ∧
        IsGreatest (Set.range (maxDiff4Orbit p)) (q 0) ∧
        IsCaseC4 q ∧
        0 < q 0 ∧
        Irrational ((q 3 - q 2) / q 0) ∧
        (fun r : EuclideanSpace ℝ (Fin 4) ↦ r 0) ''
          {r | MapClusterPt r Filter.atTop (fun n ↦ maxDiff4Homeomorph^[n] p)} =
          Set.Icc (min (q 3 - q 0) (-q 2)) (q 0) := by
  obtain ⟨q, heq, hgreat, hq_c4, hq0_pos, hirr, -, -, hacc⟩ :=
    exists_equiv_isCaseC4_and_maxDiff4AccPts_eq_Icc hp
  exact ⟨q, heq, hgreat, hq_c4, hq0_pos, hirr,
    (maxDiff4AccPts_eq_image_omegaLimit p).symm.trans hacc⟩

end MainTheoremAndOmegaLimit

/-! ### Concrete benchmark trajectories and joint intended-domain non-vacuity -/

section ConcreteExamplesAndNonVacuity

private lemma one_lt_sqrt_two : (1 : ℝ) < √(2 : ℝ) := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_two_add_ten_mul_sqrt_three_bounds :
    18 < √(2 : ℝ) + 10 * √(3 : ℝ) ∧ √(2 : ℝ) + 10 * √(3 : ℝ) < 19 := by
  have h2_gt : (7 / 5 : ℝ) < √(2 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2_lt : √(2 : ℝ) < (3 / 2 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h3_gt : (17 / 10 : ℝ) < √(3 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h3_lt : √(3 : ℝ) < (7 / 4 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact ⟨by linarith, by linarith⟩

/-- After `11` iterations of `maxDiff4Homeomorph`, `!₂[2 * √2, 2, 0, 1]` evolves to
`!₂[2 * √2, 1, 0, 1]`. -/
theorem maxDiff4Homeomorph_iterate_eleven_example1 :
    maxDiff4Homeomorph^[11] !₂[2 * √(2 : ℝ), 2, 0, 1] = !₂[2 * √(2 : ℝ), 1, 0, 1] := by
  have hc1 : IsCaseC1 !₂[2 * √(2 : ℝ), 2, 0, 1] := by
    rw [isCaseC1_vec]
    exact ⟨by linarith [one_lt_sqrt_two], by norm_num, by norm_num, by norm_num⟩
  rw [hc1.iterate_eleven]
  exact euclidean_fin4_ext rfl (by norm_num) rfl rfl

/-- Shift equivalence between `!₂[2 * √2, 2, 0, 1]` and its `IsCaseC4` representative
`!₂[2 * √2, 1, 0, 1]`. -/
theorem maxDiff4Equiv_example1 :
    MaxDiff4Equiv !₂[2 * √(2 : ℝ), 2, 0, 1] !₂[2 * √(2 : ℝ), 1, 0, 1] :=
  maxDiff4Homeomorph_iterate_eleven_example1 ▸
    maxDiff4Equiv_iterate !₂[2 * √(2 : ℝ), 2, 0, 1] 11

/-- The reduced representative `!₂[2 * √2, 1, 0, 1]` belongs to `IsCaseC4`. -/
theorem isCaseC4_example1_reduced : IsCaseC4 !₂[2 * √(2 : ℝ), 1, 0, 1] := by
  rw [isCaseC4_vec]
  exact ⟨by linarith [one_lt_sqrt_two], by norm_num, by norm_num, by norm_num⟩

/-- The reduced representative `!₂[2 * √2, 1, 0, 1]` generates a non-periodic orbit. -/
theorem isNonPeriodicMaxDiff4_example1_reduced :
    IsNonPeriodicMaxDiff4 !₂[2 * √(2 : ℝ), 1, 0, 1] := by
  rw [isNonPeriodicMaxDiff4_iff_irrational_of_isCaseC4 isCaseC4_example1_reduced]
  have hratio : ((1 : ℝ) - 0) / (2 * √(2 : ℝ)) = ((1 / 2 : ℚ) : ℝ) * (√(2 : ℝ))⁻¹ := by
    push_cast
    ring
  change Irrational (((1 : ℝ) - 0) / (2 * √(2 : ℝ)))
  rw [hratio]
  exact irrational_sqrt_two.inv.ratCast_mul (by norm_num)

/-- The initial condition `!₂[2 * √2, 2, 0, 1]` generates a non-periodic orbit. -/
theorem isNonPeriodicMaxDiff4_example1 :
    IsNonPeriodicMaxDiff4 !₂[2 * √(2 : ℝ), 2, 0, 1] :=
  maxDiff4Equiv_example1.isNonPeriodicMaxDiff4_iff.mpr isNonPeriodicMaxDiff4_example1_reduced

/-- Exact accumulation interval `Set.Icc (1 - 2 * √2) (2 * √2)` for the orbit generated by
`!₂[2 * √2, 2, 0, 1]`. -/
theorem maxDiff4AccPts_example1 :
    maxDiff4AccPts !₂[2 * √(2 : ℝ), 2, 0, 1] = Set.Icc (1 - 2 * √(2 : ℝ)) (2 * √(2 : ℝ)) := by
  rw [maxDiff4Equiv_example1.maxDiff4AccPts_eq,
    maxDiff4AccPts_eq_Icc_of_isCaseC4 isCaseC4_example1_reduced
      isNonPeriodicMaxDiff4_example1_reduced]
  have hmin : min ((1 : ℝ) - 2 * √(2 : ℝ)) (-(0 : ℝ)) = 1 - 2 * √(2 : ℝ) :=
    min_eq_left (by linarith [one_lt_sqrt_two])
  exact congrArg (fun a ↦ Set.Icc a (2 * √(2 : ℝ))) hmin

/-- Irrationality of `√2 + 10 * √3`. -/
theorem irrational_sqrt_two_add_ten_mul_sqrt_three : Irrational (√(2 : ℝ) + 10 * √(3 : ℝ)) := by
  rintro ⟨q, hq⟩
  have hgt : 18 < (q : ℝ) := hq.symm ▸ sqrt_two_add_ten_mul_sqrt_three_bounds.1
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, Rat.cast_zero] at hgt
    linarith
  have hsub : (q : ℝ) - √(2 : ℝ) = 10 * √(3 : ℝ) := by linarith
  have hsq : ((q : ℝ) - √(2 : ℝ)) ^ 2 = (10 * √(3 : ℝ)) ^ 2 := congrArg (· ^ 2) hsub
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlin : 2 * (q : ℝ) * √(2 : ℝ) = (q : ℝ) ^ 2 - 298 := by
    calc 2 * (q : ℝ) * √(2 : ℝ)
        = (q : ℝ) ^ 2 + √(2 : ℝ) ^ 2 - ((q : ℝ) - √(2 : ℝ)) ^ 2 := by ring
      _ = (q : ℝ) ^ 2 + 2 - (100 * √(3 : ℝ) ^ 2) := by rw [h2, hsq]; ring
      _ = (q : ℝ) ^ 2 - 298 := by rw [h3]; ring
  have h2q_ne : 2 * (q : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (Rat.cast_ne_zero.mpr hq_ne)
  have hsqrt2_eq : √(2 : ℝ) = (((q ^ 2 - 298) / (2 * q) : ℚ) : ℝ) := by
    push_cast
    rw [eq_div_iff h2q_ne]
    linarith
  exact irrational_sqrt_two ⟨(q ^ 2 - 298) / (2 * q), hsqrt2_eq.symm⟩

/-- After `186` iterations of `maxDiff4Homeomorph`, `!₂[√2 + 10 * √3, 1, 2, 0]` evolves to
`!₂[√2 + 10 * √3, √2 + 10 * √3 - 17, 1, 2]`. -/
theorem maxDiff4Homeomorph_iterate_186_example2 :
    maxDiff4Homeomorph^[186] !₂[√(2 : ℝ) + 10 * √(3 : ℝ), 1, 2, 0] =
      !₂[√(2 : ℝ) + 10 * √(3 : ℝ), √(2 : ℝ) + 10 * √(3 : ℝ) - 17, 1, 2] := by
  set s := √(2 : ℝ) + 10 * √(3 : ℝ)
  rcases sqrt_two_add_ten_mul_sqrt_three_bounds with ⟨hs_gt, _⟩
  have hc2 : IsCaseC2 !₂[s, 1, 2, 0] := by
    rw [isCaseC2_vec]
    exact ⟨by linarith, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have h10 : maxDiff4Homeomorph^[10] !₂[s, 1, 2, 0] = !₂[s, s - 1, 1, 2] := by
    rw [hc2.iterate_ten]
    exact euclidean_fin4_ext rfl (by dsimp; ring) rfl rfl
  have hc1 : IsCaseC1 !₂[s, s - 1, 1, 2] := by
    rw [isCaseC1_vec]
    exact ⟨by linarith, by linarith, by norm_num, by norm_num⟩
  have h176 : maxDiff4Homeomorph^[11 * 16] !₂[s, s - 1, 1, 2] = !₂[s, s - 17, 1, 2] := by
    rw [hc1.iterate_eleven_mul (by dsimp; linarith)]
    exact euclidean_fin4_ext rfl (by dsimp; ring) rfl rfl
  rw [show (186 : ℕ) = 11 * 16 + 10 by rfl, Function.iterate_add_apply, h10, h176]

/-- Shift equivalence between `!₂[√2 + 10 * √3, 1, 2, 0]` and
`!₂[√2 + 10 * √3, √2 + 10 * √3 - 17, 1, 2]`. -/
theorem maxDiff4Equiv_example2 :
    MaxDiff4Equiv !₂[√(2 : ℝ) + 10 * √(3 : ℝ), 1, 2, 0]
      !₂[√(2 : ℝ) + 10 * √(3 : ℝ), √(2 : ℝ) + 10 * √(3 : ℝ) - 17, 1, 2] :=
  maxDiff4Homeomorph_iterate_186_example2 ▸
    maxDiff4Equiv_iterate !₂[√(2 : ℝ) + 10 * √(3 : ℝ), 1, 2, 0] 186

/-- The reduced representative `!₂[√2 + 10 * √3, √2 + 10 * √3 - 17, 1, 2]` belongs to the strict
Case `C_4` open cone `strictCaseC4Open`. -/
theorem mem_strictCaseC4Open_example2_reduced :
    !₂[√(2 : ℝ) + 10 * √(3 : ℝ), √(2 : ℝ) + 10 * √(3 : ℝ) - 17, 1, 2] ∈
      strictCaseC4Open := by
  rcases sqrt_two_add_ten_mul_sqrt_three_bounds with ⟨hs_gt, hs_lt⟩
  rw [mem_strictCaseC4Open_iff]
  change √(2 : ℝ) + 10 * √(3 : ℝ) > 2 ∧ 2 > √(2 : ℝ) + 10 * √(3 : ℝ) - 17 ∧
    √(2 : ℝ) + 10 * √(3 : ℝ) - 17 > 1 ∧ (1 : ℝ) > 0
  exact ⟨by linarith, by linarith, by linarith, by norm_num⟩

/-- The reduced representative `!₂[√2 + 10 * √3, √2 + 10 * √3 - 17, 1, 2]` belongs to `IsCaseC4`. -/
theorem isCaseC4_example2_reduced :
    IsCaseC4 !₂[√(2 : ℝ) + 10 * √(3 : ℝ), √(2 : ℝ) + 10 * √(3 : ℝ) - 17, 1, 2] := by
  rcases mem_strictCaseC4Open_iff.mp mem_strictCaseC4Open_example2_reduced with
    ⟨h03, h31, h12, h20⟩
  exact isCaseC4_iff.mpr ⟨h03.le, h31.le, h12.le, h20.le⟩

/-- The reduced representative `!₂[√2 + 10 * √3, √2 + 10 * √3 - 17, 1, 2]` generates a non-periodic
orbit. -/
theorem isNonPeriodicMaxDiff4_example2_reduced :
    IsNonPeriodicMaxDiff4
      !₂[√(2 : ℝ) + 10 * √(3 : ℝ), √(2 : ℝ) + 10 * √(3 : ℝ) - 17, 1, 2] := by
  rw [isNonPeriodicMaxDiff4_iff_irrational_of_isCaseC4 isCaseC4_example2_reduced]
  change Irrational (((2 : ℝ) - 1) / (√(2 : ℝ) + 10 * √(3 : ℝ)))
  rw [show ((2 : ℝ) - 1) / (√(2 : ℝ) + 10 * √(3 : ℝ)) = (√(2 : ℝ) + 10 * √(3 : ℝ))⁻¹ by ring]
  exact irrational_sqrt_two_add_ten_mul_sqrt_three.inv

/-- The initial condition `!₂[√2 + 10 * √3, 1, 2, 0]` generates a non-periodic orbit. -/
theorem isNonPeriodicMaxDiff4_example2 :
    IsNonPeriodicMaxDiff4 !₂[√(2 : ℝ) + 10 * √(3 : ℝ), 1, 2, 0] :=
  maxDiff4Equiv_example2.isNonPeriodicMaxDiff4_iff.mpr isNonPeriodicMaxDiff4_example2_reduced

/-- Exact accumulation interval `Set.Icc (2 - √2 - 10 * √3) (√2 + 10 * √3)` for the orbit
generated by `!₂[√2 + 10 * √3, 1, 2, 0]`. -/
theorem maxDiff4AccPts_example2 :
    maxDiff4AccPts !₂[√(2 : ℝ) + 10 * √(3 : ℝ), 1, 2, 0] =
      Set.Icc (2 - √(2 : ℝ) - 10 * √(3 : ℝ)) (√(2 : ℝ) + 10 * √(3 : ℝ)) := by
  rcases sqrt_two_add_ten_mul_sqrt_three_bounds with ⟨hs_gt, _⟩
  rw [maxDiff4Equiv_example2.maxDiff4AccPts_eq,
    maxDiff4AccPts_eq_Icc_of_isCaseC4 isCaseC4_example2_reduced
      isNonPeriodicMaxDiff4_example2_reduced]
  have hmin : min ((2 : ℝ) - (√(2 : ℝ) + 10 * √(3 : ℝ))) (-(1 : ℝ)) =
      2 - √(2 : ℝ) - 10 * √(3 : ℝ) := by
    rw [min_eq_left (by linarith)]
    ring
  exact congrArg (fun a ↦ Set.Icc a (√(2 : ℝ) + 10 * √(3 : ℝ))) hmin

/-- Joint intended-domain non-vacuity certificate on the concrete `strictCaseC4Open` state
`q₂ = !₂[√2 + 10 * √3, √2 + 10 * √3 - 17, 1, 2]`, simultaneously witnessing `strictCaseC4Open`,
`IsCaseC4`, `IsNonPeriodicMaxDiff4`, positivity and strict coordinate gap, irrationality of
`(q₂ 3 - q₂ 2) / q₂ 0`, infinite recurrence to `IsCaseC1` and `IsCaseC3`, and the exact proper
compact accumulation interval `Set.Icc (2 - √2 - 10 * √3) (√2 + 10 * √3)`. -/
theorem joint_nonvacuity_example2_reduced :
    let q₂ : EuclideanSpace ℝ (Fin 4) :=
      !₂[√(2 : ℝ) + 10 * √(3 : ℝ), √(2 : ℝ) + 10 * √(3 : ℝ) - 17, 1, 2]
    q₂ ∈ strictCaseC4Open ∧
      IsCaseC4 q₂ ∧
      IsNonPeriodicMaxDiff4 q₂ ∧
      0 < q₂ 0 ∧
      q₂ 2 < q₂ 3 ∧
      Irrational ((q₂ 3 - q₂ 2) / q₂ 0) ∧
      ((∃ᶠ n in Filter.atTop, IsCaseC1 (maxDiff4Homeomorph^[n] q₂)) ∧
        (∃ᶠ n in Filter.atTop, IsCaseC3 (maxDiff4Homeomorph^[n] q₂))) ∧
      maxDiff4AccPts q₂ = Set.Icc (2 - √(2 : ℝ) - 10 * √(3 : ℝ)) (√(2 : ℝ) + 10 * √(3 : ℝ)) := by
  dsimp only
  have hc4 := isCaseC4_example2_reduced
  have hnp := isNonPeriodicMaxDiff4_example2_reduced
  rcases (isNonPeriodicMaxDiff4_iff_pos_and_irrational_of_isCaseC4 hc4).mp hnp with
    ⟨hq0_pos, hlt, hirr⟩
  exact ⟨mem_strictCaseC4Open_example2_reduced, hc4, hnp, hq0_pos, hlt, hirr,
    frequently_isCaseC1_and_isCaseC3_of_isCaseC4_of_isNonPeriodicMaxDiff4 hc4 hnp,
    maxDiff4Equiv_example2.maxDiff4AccPts_eq.symm.trans maxDiff4AccPts_example2⟩

end ConcreteExamplesAndNonVacuity

end Papers.arxiv_2306_12061
