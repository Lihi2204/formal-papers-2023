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
public import Papers.arxiv_2306_12061.FirstIntegrals
public import Papers.arxiv_2306_12061.Routes

import Papers.arxiv_2306_12061.Diophantine

/-!
# Irrationality Criterion, Large-Period Periodic Approximations, and Case Recurrence

This module formalizes the irrationality characterization of non-periodic orbits in canonical
configuration `IsCaseC4`, the density of periodic orbits of arbitrarily large least positive period
around every non-periodic initial condition, explicit `strictCaseC4Open` counterexamples and
disproofs for the two source discrepancies, and the sharp repaired infinite-recurrence theorems
across all
five canonical configurations `IsCaseC1`–`IsCaseC5` for
$$x_{n+4} = \max\{x_{n+3}, x_{n+2}, x_{n+1}, 0\} - x_n$$
from Antonio Linero Bas, Víctor Mañosa, and Daniel Nieves Roldán, *On the accumulation points of
non-periodic orbits of a difference equation of fourth order*
(`LinManNiev-2023.tex`, Sections 2, 3, and 4.2.1).

## Main declarations

- **Irrationality criterion for non-periodicity in `IsCaseC4`**:
  `isNonPeriodicMaxDiff4_iff_irrational_of_isCaseC4`,
  `isNonPeriodicMaxDiff4_iff_pos_and_irrational_of_isCaseC4`,
  `irrational_first_div_sub_of_isCaseC4_of_isNonPeriodicMaxDiff4`,
  `one_lt_first_div_sub_of_isCaseC4_of_isNonPeriodicMaxDiff4`,
  `exists_strictCaseC4Open_isNonPeriodicMaxDiff4`.
- **Periodic orbits of arbitrarily large least period in every neighborhood**:
  `exists_mem_nhds_hasLeastPeriod_ge`, `exists_mem_open_hasLeastPeriod_ge`.
- **Source discrepancy counterexamples and disproofs**:
  `exists_strictCaseC4Open_forall_not_isCaseC1`,
  `exists_strictCaseC4Open_forall_not_isCaseC3`,
  `not_forall_isCaseC4_frequently_isCaseC1_and_isCaseC3`,
  `exists_strictCaseC4Open_nonPeriodic_c4RouteSub_term_neg`,
  `exists_strictCaseC4Open_c4RouteSub_term_neg`.
- **Route oscillation and infinite recurrence across `IsCaseC1`–`IsCaseC5`**:
  `frequently_c4RouteC1Visits_pos_of_lt`, `frequently_c4RouteC3Visits_pos_of_pos`,
  `frequently_c4RouteC1Visits_pos_or_c4RouteC3Visits_pos`,
  `frequently_isCaseC1_of_isCaseC4_of_isNonPeriodicMaxDiff4`,
  `frequently_isCaseC2_of_isCaseC4_of_isNonPeriodicMaxDiff4`,
  `frequently_isCaseC3_of_isCaseC4_of_isNonPeriodicMaxDiff4`,
  `frequently_isCaseC5_of_isCaseC4_of_isNonPeriodicMaxDiff4`,
  `frequently_isCaseC1_and_isCaseC3_of_isCaseC4_of_isNonPeriodicMaxDiff4`,
  `frequently_all_cases_of_isCaseC4_of_isNonPeriodicMaxDiff4`,
  `IsNonPeriodicMaxDiff4.frequently_all_cases`.

## Source correspondence

Corresponds to `LinManNiev-2023.tex`:
- Section 2, `\label{P:noper}` (`lines 182–184`, `line 196`, and Section 4.1 `\label{Eq:sigma}`,
  `lines 321–324`): `isNonPeriodicMaxDiff4_iff_irrational_of_isCaseC4`,
  `isNonPeriodicMaxDiff4_iff_pos_and_irrational_of_isCaseC4`,
  `irrational_first_div_sub_of_isCaseC4_of_isNonPeriodicMaxDiff4`,
  `one_lt_first_div_sub_of_isCaseC4_of_isNonPeriodicMaxDiff4`.
- Section 2, unlabelled proposition (`lines 189–214`, periodic approximations of arbitrarily large
  period in any neighborhood of a non-periodic tuple): `exists_mem_nhds_hasLeastPeriod_ge`,
  `exists_mem_open_hasLeastPeriod_ge`.
- Section 4.2.1 (`lines 370–374`, impossibility of an eventual concatenation of `R_2` routes for
  non-periodic orbits): `frequently_c4RouteC1Visits_pos_or_c4RouteC3Visits_pos`.
- Section 4.2.1, `\label{P:claimC3C1}` (`lines 376–448`, infinite recurrence to `C_1`, `C_3`, and
  all five cases `C_1`–`C_5` for non-periodic orbits): `frequently_c4RouteC1Visits_pos_of_lt`,
  `frequently_c4RouteC3Visits_pos_of_pos`,
  `frequently_isCaseC1_of_isCaseC4_of_isNonPeriodicMaxDiff4`,
  `frequently_isCaseC2_of_isCaseC4_of_isNonPeriodicMaxDiff4`,
  `frequently_isCaseC3_of_isCaseC4_of_isNonPeriodicMaxDiff4`,
  `frequently_isCaseC5_of_isCaseC4_of_isNonPeriodicMaxDiff4`,
  `frequently_isCaseC1_and_isCaseC3_of_isCaseC4_of_isNonPeriodicMaxDiff4`,
  `frequently_all_cases_of_isCaseC4_of_isNonPeriodicMaxDiff4`,
  `IsNonPeriodicMaxDiff4.frequently_all_cases`.

## Formalization Notes

1. `\label{P:claimC3C1}` (`lines 376–378`) states for arbitrary `(x, y, z, w)` in Case `C_4` that
   the orbit visits `C_1` and `C_3` infinitely many times, omitting the standing non-periodicity
   assumption used explicitly in its proof (`lines 404, 442`) and summary (`line 448`). Even inside
   the strict interior cone `strictCaseC4Open`, `!₂[12, 7, 2, 8]` has period `43` and never visits
   `IsCaseC1` (`exists_strictCaseC4Open_forall_not_isCaseC1`), while `!₂[12, 5, 2, 8]` has period
   `43` and never visits `IsCaseC3` (`exists_strictCaseC4Open_forall_not_isCaseC3`), refuting the
   unrestricted statement (`not_forall_isCaseC4_frequently_isCaseC1_and_isCaseC3`). Adding
   `IsNonPeriodicMaxDiff4 p` yields the sharp repaired theorems
   `frequently_isCaseC1_and_isCaseC3_of_isCaseC4_of_isNonPeriodicMaxDiff4` and
   `frequently_all_cases_of_isCaseC4_of_isNonPeriodicMaxDiff4`.
2. `\label{Remark1}` (`lines 269–271`) and `\label{Remark2}` (`lines 304–306`) assert that along
   any single route of subtraction count `n = c4RouteSub p`, all intermediate values
   `t x + y - (s + j) (w - z)` for `1 ≤ j ≤ n - 1` are non-negative. That holds only when
   `c4RouteC1Visits = 0` (`R_4`); when `c4RouteC1Visits > 0`, the `C_1`-phase non-negative orbit
   terms carry coefficient `t + 1` on `x`. Witnessed on `strictCaseC4Open` even by the
   non-periodic tuple `!₂[10 * √2, 5, 2, 8]`, where `c4RouteSub p ≥ 2` and the `j = 1` expression
   `5 - 1 * (8 - 2) = -1 < 0` (`exists_strictCaseC4Open_nonPeriodic_c4RouteSub_term_neg`), as well
   as by `!₂[12, 5, 2, 8]` (`exists_strictCaseC4Open_c4RouteSub_term_neg`).
-/

@[expose] public section

namespace Papers.arxiv_2306_12061

/-! ### Irrationality criterion for non-periodicity in `IsCaseC4` -/

section IrrationalityCriterion

private lemma finite_range_maxDiff4Orbit_of_isPeriodicMaxDiff4 {p : EuclideanSpace ℝ (Fin 4)}
    (hper : IsPeriodicMaxDiff4 p) :
    (Set.range (maxDiff4Orbit p)).Finite := by
  rcases isPeriodicMaxDiff4_iff.mp hper with ⟨m, hm_pos, hm_per⟩
  refine ((Set.finite_Iio m).image (maxDiff4Orbit p)).subset ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨n % m, Nat.mod_lt n hm_pos, ?_⟩
  conv_rhs => rw [← Nat.mod_add_div n m, Nat.mul_comm m (n / m)]
  exact (hm_per.nat_mul (n / m) (n % m)).symm

/-- For a tuple `p` in canonical configuration `IsCaseC4`, the forward orbit of `p` is non-periodic
if and only if the ratio `(p 3 - p 2) / p 0` is irrational. -/
theorem isNonPeriodicMaxDiff4_iff_irrational_of_isCaseC4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) :
    IsNonPeriodicMaxDiff4 p ↔ Irrational ((p 3 - p 2) / p 0) := by
  constructor
  · intro hnp
    have hx_pos : 0 < p 0 := hp.first_pos_of_isNonPeriodicMaxDiff4 hnp
    have hsub_pos : 0 < p 3 - p 2 := sub_pos.mpr (hp.lt_of_isNonPeriodicMaxDiff4 hnp)
    rintro ⟨q, hq⟩
    have hq_real_pos : (0 : ℝ) < (q : ℝ) := hq.symm ▸ div_pos hsub_pos hx_pos
    have hq_pos : (0 : ℚ) < q := Rat.cast_pos.mp hq_real_pos
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    let a : ℕ := q.num.natAbs
    let b : ℕ := q.den
    have ha_pos : 1 ≤ a := Int.natAbs_pos.mpr hnum_pos.ne'
    have ha_cast : (a : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
    have hq_eq : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
      dsimp [b]
      rw [Rat.cast_def, ← ha_cast, Int.cast_natCast]
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hdiv_eq : (a : ℝ) / (b : ℝ) = (p 3 - p 2) / p 0 := hq_eq.symm.trans hq
    have hp0_eq : p 0 = ((a + b - a : ℕ) : ℝ) / (a : ℝ) * (p 3 - p 2) := by
      rw [Nat.add_sub_cancel_left]
      have hmul : (a : ℝ) * p 0 = (p 3 - p 2) * (b : ℝ) :=
        (div_eq_div_iff hb_ne hx_pos.ne').mp hdiv_eq
      rw [div_mul_eq_mul_div, eq_div_iff ha_ne]
      linarith
    exact isNonPeriodicMaxDiff4_iff.mp hnp
      (isPeriodicMaxDiff4_of_ten_mul_add_eleven_mul_of_le_of_isCaseC4 hp ha_pos
        (Nat.le_add_right a b) hp0_eq)
  · intro hirr
    rw [isNonPeriodicMaxDiff4_iff]
    intro hper
    have hdiv_ne : (p 3 - p 2) / p 0 ≠ 0 := hirr.ne_zero
    have hp0_ne : p 0 ≠ 0 := fun h0 ↦ hdiv_ne (by rw [h0, div_zero])
    let t : ℕ → ℕ := fun s ↦
      Classical.choose (exists_nat_le_linear_comb_mem_orbit_of_isCaseC4 hp s)
    have ht_mem : ∀ s : ℕ,
        (t s : ℝ) * p 0 + p 1 - (s : ℝ) * (p 3 - p 2) ∈ Set.range (maxDiff4Orbit p) :=
      fun s ↦ (Classical.choose_spec
        (exists_nat_le_linear_comb_mem_orbit_of_isCaseC4 hp s)).2.2.2
    let g : ℕ → ℝ := fun s ↦ (t s : ℝ) * p 0 + p 1 - (s : ℝ) * (p 3 - p 2)
    have hg_inj : Function.Injective g := by
      intro s₁ s₂ hs
      by_contra hne
      have hlin : ((t s₁ : ℤ) - (t s₂ : ℤ) : ℝ) * p 0 =
          ((s₁ : ℤ) - (s₂ : ℤ) : ℝ) * (p 3 - p 2) := by
        dsimp [g] at hs
        push_cast
        linarith
      have hs_int_ne : (s₁ : ℤ) - (s₂ : ℤ) ≠ 0 := sub_ne_zero.mpr (Int.ofNat_inj.not.mpr hne)
      have hs_real_ne : (((s₁ : ℤ) - (s₂ : ℤ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hs_int_ne
      have hrat : (p 3 - p 2) / p 0 =
          (((t s₁ : ℤ) - (t s₂ : ℤ) : ℤ) : ℝ) / (((s₁ : ℤ) - (s₂ : ℤ) : ℤ) : ℝ) := by
        rw [div_eq_div_iff hp0_ne hs_real_ne]
        push_cast at hlin ⊢
        linarith
      exact hirr.ne_rational ((t s₁ : ℤ) - (t s₂ : ℤ)) ((s₁ : ℤ) - (s₂ : ℤ)) hrat
    have hinf : (Set.range (maxDiff4Orbit p)).Infinite :=
      (Set.infinite_range_of_injective hg_inj).mono (Set.range_subset_iff.mpr ht_mem)
    exact hinf (finite_range_maxDiff4Orbit_of_isPeriodicMaxDiff4 hper)

/-- Totalized-division guard form of `isNonPeriodicMaxDiff4_iff_irrational_of_isCaseC4`, certifying
that both `0 < p 0` and `p 2 < p 3` hold whenever a tuple `p` in `IsCaseC4` is non-periodic. -/
theorem isNonPeriodicMaxDiff4_iff_pos_and_irrational_of_isCaseC4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) :
    IsNonPeriodicMaxDiff4 p ↔ 0 < p 0 ∧ p 2 < p 3 ∧ Irrational ((p 3 - p 2) / p 0) :=
  ⟨fun hnp ↦ ⟨hp.first_pos_of_isNonPeriodicMaxDiff4 hnp, hp.lt_of_isNonPeriodicMaxDiff4 hnp,
    (isNonPeriodicMaxDiff4_iff_irrational_of_isCaseC4 hp).mp hnp⟩,
    fun h ↦ (isNonPeriodicMaxDiff4_iff_irrational_of_isCaseC4 hp).mpr h.2.2⟩

/-- For every non-periodic tuple `p` in `IsCaseC4`, the reciprocal ratio `p 0 / (p 3 - p 2)` is
irrational. -/
theorem irrational_first_div_sub_of_isCaseC4_of_isNonPeriodicMaxDiff4
    {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) :
    Irrational (p 0 / (p 3 - p 2)) := by
  rw [← inv_div]
  exact ((isNonPeriodicMaxDiff4_iff_irrational_of_isCaseC4 hp).mp hnp).inv

/-- For every non-periodic tuple `p` in `IsCaseC4`, the ratio `p 0 / (p 3 - p 2)` strictly exceeds
`1`. -/
theorem one_lt_first_div_sub_of_isCaseC4_of_isNonPeriodicMaxDiff4
    {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) :
    1 < p 0 / (p 3 - p 2) := by
  rcases isCaseC4_iff.mp hp with ⟨h03, _, _, h2⟩
  have hsub_pos : 0 < p 3 - p 2 := sub_pos.mpr (hp.lt_of_isNonPeriodicMaxDiff4 hnp)
  have hle : 1 ≤ p 0 / (p 3 - p 2) := (one_le_div hsub_pos).mpr (by linarith)
  have hne : p 0 / (p 3 - p 2) ≠ 1 := by
    intro heq
    have hirr := irrational_first_div_sub_of_isCaseC4_of_isNonPeriodicMaxDiff4 hp hnp
    exact hirr ⟨1, by simpa using heq.symm⟩
  exact lt_of_le_of_ne hle hne.symm

/-- Non-vacuity witness in `strictCaseC4Open`: the tuple `!₂[3 * √2, 2, 1, 3]` belongs to
`strictCaseC4Open` (hence `IsCaseC4`) and generates a non-periodic orbit. -/
theorem exists_strictCaseC4Open_isNonPeriodicMaxDiff4 :
    ∃ p : EuclideanSpace ℝ (Fin 4),
      p ∈ strictCaseC4Open ∧ IsCaseC4 p ∧ IsNonPeriodicMaxDiff4 p := by
  let p : EuclideanSpace ℝ (Fin 4) := !₂[3 * √(2 : ℝ), 2, 1, 3]
  have hsqrt_gt : (1 : ℝ) < √(2 : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp_open : p ∈ strictCaseC4Open := by
    rw [mem_strictCaseC4Open_iff]
    dsimp [p]
    exact ⟨by linarith, by norm_num, by norm_num, by norm_num⟩
  have hp_c4 : IsCaseC4 p := by
    rcases mem_strictCaseC4Open_iff.mp hp_open with ⟨h03, h31, h12, h20⟩
    exact isCaseC4_iff.mpr ⟨h03.le, h31.le, h12.le, h20.le⟩
  refine ⟨p, hp_open, hp_c4, (isNonPeriodicMaxDiff4_iff_irrational_of_isCaseC4 hp_c4).mpr ?_⟩
  have hratio : (p 3 - p 2) / p 0 = ((2 / 3 : ℚ) : ℝ) * (√(2 : ℝ))⁻¹ := by
    dsimp [p]
    push_cast
    ring
  rw [hratio]
  exact irrational_sqrt_two.inv.ratCast_mul (by norm_num)

end IrrationalityCriterion

/-! ### Periodic orbits of arbitrarily large least period in every neighborhood -/

section LargePeriodApproximation

/-- Every neighborhood `U ∈ nhds p` of a non-periodic initial condition `p` contains a periodic
initial condition `q ∈ U` whose forward orbit has an exact least positive period `T ≥ M`. -/
theorem exists_mem_nhds_hasLeastPeriod_ge {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsNonPeriodicMaxDiff4 p) {U : Set (EuclideanSpace ℝ (Fin 4))} (hU : U ∈ nhds p)
    (M : ℕ) :
    ∃ q ∈ U, IsPeriodicMaxDiff4 q ∧
      ∃ T ≥ M, Dynamics.HasLeastPeriod (maxDiff4Orbit q) T := by
  let V : Set (EuclideanSpace ℝ (Fin 4)) :=
    U ∩ ⋂ k ∈ Finset.Ico 1 M, {q | maxDiff4Homeomorph^[k] q ≠ q}
  have hV : V ∈ nhds p := by
    refine Filter.inter_mem hU ((Filter.biInter_finset_mem (Finset.Ico 1 M)).mpr fun k hk ↦ ?_)
    rcases Finset.mem_Ico.mp hk with ⟨hk1, _⟩
    have hp_ne : maxDiff4Homeomorph^[k] p ≠ p := fun heq ↦
      isNonPeriodicMaxDiff4_iff.mp hp
        (isPeriodicMaxDiff4_iff_exists_iterate_eq.mpr ⟨k, hk1, heq⟩)
    exact (isOpen_ne_fun (maxDiff4Homeomorph.continuous.iterate k) continuous_id).mem_nhds hp_ne
  obtain ⟨n, -, hc4⟩ := hp.exists_iterate_isCaseC4_ge 0
  set p' := maxDiff4Homeomorph^[n] p
  have hsymm_p' : (maxDiff4Homeomorph.symm)^[n] p' = p :=
    maxDiff4Homeomorph.left_inv.iterate n p
  have hW : ((maxDiff4Homeomorph.symm)^[n]) ⁻¹' V ∈ nhds p' := by
    have hcont : Continuous ((maxDiff4Homeomorph.symm)^[n]) :=
      maxDiff4Homeomorph.symm.continuous.iterate n
    exact hcont.continuousAt (hsymm_p'.symm ▸ hV)
  obtain ⟨ε, hε, hball_sub⟩ := Metric.mem_nhds_iff.mp hW
  have hnp' : IsNonPeriodicMaxDiff4 p' := (isNonPeriodicMaxDiff4_iterate p n).mpr hp
  have hlt' : p' 2 < p' 3 := hc4.lt_of_isNonPeriodicMaxDiff4 hnp'
  have hδ_pos : 0 < p' 3 - p' 2 := sub_pos.mpr hlt'
  have hirr' : Irrational (p' 0 / (p' 3 - p' 2)) :=
    irrational_first_div_sub_of_isCaseC4_of_isNonPeriodicMaxDiff4 hc4 hnp'
  have hgt' : 1 < p' 0 / (p' 3 - p' 2) :=
    one_lt_first_div_sub_of_isCaseC4_of_isNonPeriodicMaxDiff4 hc4 hnp'
  obtain ⟨K, hK⟩ := exists_nat_gt ((p' 3 - p' 2) / (ε / 2))
  let r₀ : ℚ := 1 / (K + 1 : ℚ)
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by
    dsimp [r₀]
    positivity
  have hr₀_small : (r₀ : ℝ) * (p' 3 - p' 2) < ε / 2 := by
    have hK1 : (p' 3 - p' 2) / (ε / 2) < (K + 1 : ℝ) :=
      hK.trans (by linarith : (K : ℝ) < (K : ℝ) + 1)
    have hdiv : (p' 3 - p' 2) / (K + 1 : ℝ) < ε / 2 :=
      (div_lt_comm₀ (half_pos hε) (by positivity)).mp hK1
    dsimp [r₀]
    simpa [div_eq_inv_mul, mul_comm] using hdiv
  let x_tilde : ℝ := p' 0 + (r₀ : ℝ) * (p' 3 - p' 2)
  have hx_tilde_gt_w : p' 3 < x_tilde := by
    have h03 := (isCaseC4_iff.mp hc4).1
    have hprod_pos : 0 < (r₀ : ℝ) * (p' 3 - p' 2) := mul_pos hr₀_pos hδ_pos
    dsimp [x_tilde]
    linarith
  have hx_tilde_div : x_tilde / (p' 3 - p' 2) = p' 0 / (p' 3 - p' 2) + (r₀ : ℝ) := by
    dsimp [x_tilde]
    rw [add_div, mul_div_cancel_right₀ _ hδ_pos.ne']
  have hirr_tilde : Irrational (x_tilde / (p' 3 - p' 2)) := by
    rw [hx_tilde_div]
    exact hirr'.add_ratCast r₀
  have hgt_tilde : 1 < x_tilde / (p' 3 - p' 2) := by
    rw [hx_tilde_div]
    linarith
  let η : ℝ := min (ε / 2) (x_tilde - p' 3)
  have hη_pos : 0 < η := lt_min (half_pos hε) (sub_pos.mpr hx_tilde_gt_w)
  obtain ⟨m, b, hb_pos, -, hb_lt_m, -, habs⟩ :=
    exists_coprime_nat_gt_abs_sub_div_lt hirr_tilde hgt_tilde 1 (div_pos hη_pos hδ_pos)
  let x_q : ℝ := (m : ℝ) / (b : ℝ) * (p' 3 - p' 2)
  have hx_q_close : |x_tilde - x_q| < η := by
    have heq : x_tilde - x_q =
        (x_tilde / (p' 3 - p' 2) - (m : ℝ) / (b : ℝ)) * (p' 3 - p' 2) := by
      dsimp [x_q]
      rw [sub_mul, div_mul_cancel₀ _ hδ_pos.ne']
    rw [heq, abs_mul, abs_of_pos hδ_pos]
    exact (lt_div_iff₀ hδ_pos).mp habs
  have hx_q_gt_w : p' 3 < x_q := by
    have hlt_sub : |x_tilde - x_q| < x_tilde - p' 3 := hx_q_close.trans_le (min_le_right _ _)
    linarith [(abs_lt.mp hlt_sub).2]
  have hx_q_dist : |x_q - p' 0| < ε := by
    have hlt_half : |x_tilde - x_q| < ε / 2 := hx_q_close.trans_le (min_le_left _ _)
    have h1 := (abs_lt.mp hlt_half).1
    have h2 := (abs_lt.mp hlt_half).2
    have hprod_pos : 0 < (r₀ : ℝ) * (p' 3 - p' 2) := mul_pos hr₀_pos hδ_pos
    rw [abs_lt]
    dsimp [x_tilde] at h1 h2
    exact ⟨by linarith, by linarith⟩
  let q' : EuclideanSpace ℝ (Fin 4) := !₂[x_q, p' 1, p' 2, p' 3]
  have hq'_eq_add : q' = p' + EuclideanSpace.single 0 (x_q - p' 0) := by
    refine euclidean_fin4_ext ?_ ?_ ?_ ?_ <;> simp [q', PiLp.add_apply]
  have hq'_ball : q' ∈ Metric.ball p' ε := by
    rw [hq'_eq_add, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
      Real.norm_eq_abs]
    exact hx_q_dist
  have hq'_c4 : IsCaseC4 q' := by
    rcases isCaseC4_iff.mp hc4 with ⟨_, h31, h12, h2⟩
    exact isCaseC4_vec x_q (p' 1) (p' 2) (p' 3) |>.mpr ⟨hx_q_gt_w.le, h31, h12, h2⟩
  have hq'_per : IsPeriodicMaxDiff4 q' := by
    refine isPeriodicMaxDiff4_of_ten_mul_add_eleven_mul_of_isCaseC4 hq'_c4 hb_pos
      (q := m + b) (by omega) ?_
    dsimp [q', x_q]
    rw [Nat.add_sub_cancel]
  let q : EuclideanSpace ℝ (Fin 4) := (maxDiff4Homeomorph.symm)^[n] q'
  have hq_mem_V : q ∈ V := hball_sub hq'_ball
  have hiter_q : maxDiff4Homeomorph^[n] q = q' :=
    maxDiff4Homeomorph.right_inv.iterate n q'
  have hq_per : IsPeriodicMaxDiff4 q :=
    (isPeriodicMaxDiff4_iterate q n).mp (hiter_q.symm ▸ hq'_per)
  let T : ℕ := Dynamics.seqMinimalPeriod (maxDiff4Orbit q)
  have hT_pos : 0 < T := Dynamics.seqMinimalPeriod_pos_iff.mpr hq_per
  have hT_least : Dynamics.HasLeastPeriod (maxDiff4Orbit q) T :=
    Dynamics.hasLeastPeriod_seqMinimalPeriod_of_pos hT_pos
  have hT_ge : M ≤ T := by
    by_contra! hlt_M
    have hmem_Ico : T ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨hT_pos, hlt_M⟩
    have hne : maxDiff4Homeomorph^[T] q ≠ q := (Set.mem_iInter₂.mp hq_mem_V.2) T hmem_Ico
    exact hne (periodic_maxDiff4Orbit_iff_iterate_eq.mp hT_least.periodic)
  exact ⟨q, hq_mem_V.1, hq_per, T, hT_ge, hT_least⟩

/-- Open-set form of `exists_mem_nhds_hasLeastPeriod_ge`: every open neighborhood `U` of a
non-periodic tuple `p` contains a periodic tuple `q ∈ U` whose forward orbit has an exact least
positive period `T ≥ M`. -/
theorem exists_mem_open_hasLeastPeriod_ge {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsNonPeriodicMaxDiff4 p) {U : Set (EuclideanSpace ℝ (Fin 4))} (hopen : IsOpen U)
    (hpU : p ∈ U) (M : ℕ) :
    ∃ q ∈ U, IsPeriodicMaxDiff4 q ∧
      ∃ T ≥ M, Dynamics.HasLeastPeriod (maxDiff4Orbit q) T :=
  exists_mem_nhds_hasLeastPeriod_ge hp (hopen.mem_nhds hpU) M

end LargePeriodApproximation

/-! ### Source discrepancy counterexamples and disproofs -/

section SourceErrataDisproofs

private lemma iterate_mod_eq_of_iterate_eq {p : EuclideanSpace ℝ (Fin 4)} {m : ℕ}
    (hm : maxDiff4Homeomorph^[m] p = p) (n : ℕ) :
    maxDiff4Homeomorph^[n] p = maxDiff4Homeomorph^[n % m] p := by
  have hmul : ∀ k : ℕ, maxDiff4Homeomorph^[m * k] p = p := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, hm, ih]
  conv_lhs => rw [← Nat.mod_add_div n m, Function.iterate_add_apply, hmul (n / m)]

private lemma orbit_one_two_three (q : EuclideanSpace ℝ (Fin 4)) :
    maxDiff4Orbit q 1 = q 1 ∧ maxDiff4Orbit q 2 = q 2 ∧ maxDiff4Orbit q 3 = q 3 :=
  ⟨maxDiff4Orbit_one q, maxDiff4Orbit_two q, maxDiff4Orbit_three q⟩

private lemma orbit_lt_first_of_isCaseC1 {q : EuclideanSpace ℝ (Fin 4)} (hq : IsCaseC1 q)
    (h10 : q 1 < q 0) (h2 : 0 < q 2) {k : ℕ} (hk1 : 1 ≤ k) (hk11 : k < 11) :
    maxDiff4Orbit q k < q 0 := by
  rcases isCaseC1_iff.mp hq with ⟨_, h13, h32, _⟩
  rcases orbit_one_two_three q with ⟨o1, o2, o3⟩
  rcases hq.orbit_four_to_ten with ⟨o4, o5, o6, o7, o8, o9, o10⟩
  interval_cases k <;> linarith

private lemma orbit_lt_first_of_isCaseC2 {q : EuclideanSpace ℝ (Fin 4)} (hq : IsCaseC2 q)
    (h20 : q 2 < q 0) (h1 : 0 < q 1) {k : ℕ} (hk1 : 1 ≤ k) (hk10 : k < 10) :
    maxDiff4Orbit q k < q 0 := by
  rcases isCaseC2_iff.mp hq with ⟨_, h2m, _, h3, _⟩
  have h12 : q 1 ≤ q 2 := (le_max_left _ _).trans h2m
  have h32 : q 3 ≤ q 2 := (le_max_right _ _).trans h2m
  rcases orbit_one_two_three q with ⟨o1, o2, o3⟩
  rcases hq.orbit_four_to_nine with ⟨o4, o5, o6, o7, o8, o9⟩
  interval_cases k <;> linarith

private lemma orbit_lt_first_of_isCaseC3 {q : EuclideanSpace ℝ (Fin 4)} (hq : IsCaseC3 q)
    (h20 : q 2 < q 0) (h1 : 0 < q 1) (hsum : q 2 < q 1 + q 3) {k : ℕ} (hk1 : 1 ≤ k)
    (hk11 : k < 11) :
    maxDiff4Orbit q k < q 0 := by
  rcases isCaseC3_iff.mp hq with ⟨_, h2m, _, _, _⟩
  have h12 : q 1 ≤ q 2 := (le_max_left _ _).trans h2m
  have h32 : q 3 ≤ q 2 := (le_max_right _ _).trans h2m
  rcases orbit_one_two_three q with ⟨o1, o2, o3⟩
  rcases hq.orbit_four_to_ten with ⟨o4, o5, o6, o7, o8, o9, o10⟩
  interval_cases k <;> linarith

private lemma orbit_lt_first_of_isCaseC4 {q : EuclideanSpace ℝ (Fin 4)} (hq : IsCaseC4 q)
    (h30 : q 3 < q 0) (h2 : 0 < q 2) {k : ℕ} (hk1 : 1 ≤ k) (hk11 : k < 11) :
    maxDiff4Orbit q k < q 0 := by
  rcases isCaseC4_iff.mp hq with ⟨_, h31, h12, _⟩
  rcases orbit_one_two_three q with ⟨o1, o2, o3⟩
  rcases hq.orbit_four_to_ten with ⟨o4, o5, o6, o7, o8, o9, o10⟩
  interval_cases k <;> linarith

private lemma orbit_lt_first_of_isCaseC5 {q : EuclideanSpace ℝ (Fin 4)} (hq : IsCaseC5 q)
    (h30 : q 3 < q 0) (h1 : 0 < q 1) {k : ℕ} (hk1 : 1 ≤ k) (hk11 : k < 11) :
    maxDiff4Orbit q k < q 0 := by
  rcases isCaseC5_iff.mp hq with ⟨_, h32, h21, _⟩
  rcases orbit_one_two_three q with ⟨o1, o2, o3⟩
  rcases hq.orbit_four_to_ten with ⟨o4, o5, o6, o7, o8, o9, o10⟩
  interval_cases k <;> linarith

/-- Counterexample in `strictCaseC4Open` never visiting `IsCaseC1`: the tuple `!₂[12, 7, 2, 8]`
satisfies `IsCaseC4` with `p 0` greatest in its orbit, has period `43`, and never visits
`IsCaseC1` at any forward iterate `n : ℕ`. -/
theorem exists_strictCaseC4Open_forall_not_isCaseC1 :
    ∃ p : EuclideanSpace ℝ (Fin 4),
      p ∈ strictCaseC4Open ∧ IsCaseC4 p ∧
        IsGreatest (Set.range (maxDiff4Orbit p)) (p 0) ∧
        Function.Periodic (maxDiff4Orbit p) 43 ∧
        ∀ n : ℕ, ¬ IsCaseC1 (maxDiff4Homeomorph^[n] p) := by
  let p : EuclideanSpace ℝ (Fin 4) := !₂[12, 7, 2, 8]
  have hp_open : p ∈ strictCaseC4Open := by
    rw [mem_strictCaseC4Open_iff]; dsimp [p]; norm_num
  have hp_c4 : IsCaseC4 p := by
    rw [isCaseC4_vec]; norm_num
  let p11 : EuclideanSpace ℝ (Fin 4) := !₂[12, 2, 3, 8]
  let p22 : EuclideanSpace ℝ (Fin 4) := !₂[12, 2, 8, 7]
  let p33 : EuclideanSpace ℝ (Fin 4) := !₂[12, 2, 8, 1]
  have h11 : maxDiff4Homeomorph^[11] p = p11 := by
    rw [hp_c4.iterate_eleven]
    exact euclidean_fin4_ext rfl rfl (by dsimp [p, p11]; norm_num) rfl
  have hp11_c5 : IsCaseC5 p11 := by rw [isCaseC5_vec]; norm_num
  have h22 : maxDiff4Homeomorph^[22] p = p22 := by
    rw [show (22 : ℕ) = 11 + 11 by rfl, Function.iterate_add_apply, h11, hp11_c5.iterate_eleven]
    exact euclidean_fin4_ext rfl rfl rfl (by dsimp [p11, p22]; norm_num)
  have hp22_c3 : IsCaseC3 p22 := by rw [isCaseC3_vec]; norm_num
  have h33 : maxDiff4Homeomorph^[33] p = p33 := by
    rw [show (33 : ℕ) = 11 + 22 by rfl, Function.iterate_add_apply, h22, hp22_c3.iterate_eleven]
    exact euclidean_fin4_ext rfl rfl rfl (by dsimp [p22, p33]; norm_num)
  have hp33_c2 : IsCaseC2 p33 := by rw [isCaseC2_vec]; norm_num
  have h43 : maxDiff4Homeomorph^[43] p = p := by
    rw [show (43 : ℕ) = 10 + 33 by rfl, Function.iterate_add_apply, h33, hp33_c2.iterate_ten]
    exact euclidean_fin4_ext rfl (by dsimp [p33, p]; norm_num) rfl rfl
  refine ⟨p, hp_open, hp_c4, hp_c4.isGreatest_range_maxDiff4Orbit,
    periodic_maxDiff4Orbit_iff_iterate_eq.mpr h43, fun n hc1 ↦ ?_⟩
  rw [iterate_mod_eq_of_iterate_eq h43 n] at hc1
  set m := n % 43
  have hm_lt : m < 43 := Nat.mod_lt n (by omega)
  have horb_eq : maxDiff4Orbit p m = 12 := by
    rw [maxDiff4Orbit_def, ← hc1.maxDiff4V1_eq, maxDiff4V1_iterate, hp_c4.maxDiff4V1_eq]; rfl
  rcases eq_or_ne m 0 with hm0 | hm0
  · rw [hm0, Function.iterate_zero, id_eq, isCaseC1_vec] at hc1; norm_num at hc1
  · rcases lt_or_ge m 11 with hm11 | hm11
    · have hlt := orbit_lt_first_of_isCaseC4 hp_c4 (by dsimp [p]; norm_num)
        (by dsimp [p]; norm_num) (by omega : 1 ≤ m) hm11
      change maxDiff4Orbit p m < 12 at hlt
      linarith
    · rcases eq_or_lt_of_le hm11 with h11_eq | hm11_gt
      · rw [← h11_eq, h11, isCaseC1_vec] at hc1; norm_num at hc1
      · rcases lt_or_ge m 22 with hm22 | hm22
        · have hlt := orbit_lt_first_of_isCaseC5 hp11_c5 (by dsimp [p11]; norm_num)
            (by dsimp [p11]; norm_num) (k := m - 11) (by omega) (by omega)
          change maxDiff4Orbit p11 (m - 11) < 12 at hlt
          rw [← h11, maxDiff4Orbit_iterate, Nat.sub_add_cancel hm11] at hlt
          linarith
        · rcases eq_or_lt_of_le hm22 with h22_eq | hm22_gt
          · rw [← h22_eq, h22, isCaseC1_vec] at hc1; norm_num at hc1
          · rcases lt_or_ge m 33 with hm33 | hm33
            · have hlt := orbit_lt_first_of_isCaseC3 hp22_c3 (by dsimp [p22]; norm_num)
                (by dsimp [p22]; norm_num) (by dsimp [p22]; norm_num) (k := m - 22) (by omega)
                (by omega)
              change maxDiff4Orbit p22 (m - 22) < 12 at hlt
              rw [← h22, maxDiff4Orbit_iterate, Nat.sub_add_cancel hm22] at hlt
              linarith
            · rcases eq_or_lt_of_le hm33 with h33_eq | hm33_gt
              · rw [← h33_eq, h33, isCaseC1_vec] at hc1; norm_num at hc1
              · have hlt := orbit_lt_first_of_isCaseC2 hp33_c2 (by dsimp [p33]; norm_num)
                  (by dsimp [p33]; norm_num) (k := m - 33) (by omega) (by omega)
                change maxDiff4Orbit p33 (m - 33) < 12 at hlt
                rw [← h33, maxDiff4Orbit_iterate, Nat.sub_add_cancel hm33] at hlt
                linarith

/-- Counterexample in `strictCaseC4Open` never visiting `IsCaseC3`: the tuple `!₂[12, 5, 2, 8]`
satisfies `IsCaseC4` with `p 0` greatest in its orbit, has period `43`, and never visits
`IsCaseC3` at any forward iterate `n : ℕ`. -/
theorem exists_strictCaseC4Open_forall_not_isCaseC3 :
    ∃ p : EuclideanSpace ℝ (Fin 4),
      p ∈ strictCaseC4Open ∧ IsCaseC4 p ∧
        IsGreatest (Set.range (maxDiff4Orbit p)) (p 0) ∧
        Function.Periodic (maxDiff4Orbit p) 43 ∧
        ∀ n : ℕ, ¬ IsCaseC3 (maxDiff4Homeomorph^[n] p) := by
  let p : EuclideanSpace ℝ (Fin 4) := !₂[12, 5, 2, 8]
  have hp_open : p ∈ strictCaseC4Open := by
    rw [mem_strictCaseC4Open_iff]; dsimp [p]; norm_num
  have hp_c4 : IsCaseC4 p := by
    rw [isCaseC4_vec]; norm_num
  let p11 : EuclideanSpace ℝ (Fin 4) := !₂[12, 2, 5, 8]
  let p22 : EuclideanSpace ℝ (Fin 4) := !₂[12, 2, 8, 5]
  let p32 : EuclideanSpace ℝ (Fin 4) := !₂[12, 11, 2, 8]
  have h11 : maxDiff4Homeomorph^[11] p = p11 := by
    rw [hp_c4.iterate_eleven]
    exact euclidean_fin4_ext rfl rfl (by dsimp [p, p11]; norm_num) rfl
  have hp11_c5 : IsCaseC5 p11 := by rw [isCaseC5_vec]; norm_num
  have h22 : maxDiff4Homeomorph^[22] p = p22 := by
    rw [show (22 : ℕ) = 11 + 11 by rfl, Function.iterate_add_apply, h11, hp11_c5.iterate_eleven]
    exact euclidean_fin4_ext rfl rfl rfl (by dsimp [p11, p22]; norm_num)
  have hp22_c2 : IsCaseC2 p22 := by rw [isCaseC2_vec]; norm_num
  have h32 : maxDiff4Homeomorph^[32] p = p32 := by
    rw [show (32 : ℕ) = 10 + 22 by rfl, Function.iterate_add_apply, h22, hp22_c2.iterate_ten]
    exact euclidean_fin4_ext rfl (by dsimp [p22, p32]; norm_num) rfl rfl
  have hp32_c1 : IsCaseC1 p32 := by rw [isCaseC1_vec]; norm_num
  have h43 : maxDiff4Homeomorph^[43] p = p := by
    rw [show (43 : ℕ) = 11 + 32 by rfl, Function.iterate_add_apply, h32, hp32_c1.iterate_eleven]
    exact euclidean_fin4_ext rfl (by dsimp [p32, p]; norm_num) rfl rfl
  refine ⟨p, hp_open, hp_c4, hp_c4.isGreatest_range_maxDiff4Orbit,
    periodic_maxDiff4Orbit_iff_iterate_eq.mpr h43, fun n hc3 ↦ ?_⟩
  rw [iterate_mod_eq_of_iterate_eq h43 n] at hc3
  set m := n % 43
  have hm_lt : m < 43 := Nat.mod_lt n (by omega)
  have horb_eq : maxDiff4Orbit p m = 12 := by
    rw [maxDiff4Orbit_def, ← hc3.maxDiff4V1_eq, maxDiff4V1_iterate, hp_c4.maxDiff4V1_eq]; rfl
  rcases eq_or_ne m 0 with hm0 | hm0
  · rw [hm0, Function.iterate_zero, id_eq, isCaseC3_vec] at hc3; norm_num at hc3
  · rcases lt_or_ge m 11 with hm11 | hm11
    · have hlt := orbit_lt_first_of_isCaseC4 hp_c4 (by dsimp [p]; norm_num)
        (by dsimp [p]; norm_num) (by omega : 1 ≤ m) hm11
      change maxDiff4Orbit p m < 12 at hlt
      linarith
    · rcases eq_or_lt_of_le hm11 with h11_eq | hm11_gt
      · rw [← h11_eq, h11, isCaseC3_vec] at hc3; norm_num at hc3
      · rcases lt_or_ge m 22 with hm22 | hm22
        · have hlt := orbit_lt_first_of_isCaseC5 hp11_c5 (by dsimp [p11]; norm_num)
            (by dsimp [p11]; norm_num) (k := m - 11) (by omega) (by omega)
          change maxDiff4Orbit p11 (m - 11) < 12 at hlt
          rw [← h11, maxDiff4Orbit_iterate, Nat.sub_add_cancel hm11] at hlt
          linarith
        · rcases eq_or_lt_of_le hm22 with h22_eq | hm22_gt
          · rw [← h22_eq, h22, isCaseC3_vec] at hc3; norm_num at hc3
          · rcases lt_or_ge m 32 with hm32 | hm32
            · have hlt := orbit_lt_first_of_isCaseC2 hp22_c2 (by dsimp [p22]; norm_num)
                (by dsimp [p22]; norm_num) (k := m - 22) (by omega) (by omega)
              change maxDiff4Orbit p22 (m - 22) < 12 at hlt
              rw [← h22, maxDiff4Orbit_iterate, Nat.sub_add_cancel hm22] at hlt
              linarith
            · rcases eq_or_lt_of_le hm32 with h32_eq | hm32_gt
              · rw [← h32_eq, h32, isCaseC3_vec] at hc3; norm_num at hc3
              · have hlt := orbit_lt_first_of_isCaseC1 hp32_c1 (by dsimp [p32]; norm_num)
                  (by dsimp [p32]; norm_num) (k := m - 32) (by omega) (by omega)
                change maxDiff4Orbit p32 (m - 32) < 12 at hlt
                rw [← h32, maxDiff4Orbit_iterate, Nat.sub_add_cancel hm32] at hlt
                linarith

/-- Explicit negation of the unrestricted `IsCaseC4` infinite-recurrence claim without the
`IsNonPeriodicMaxDiff4` hypothesis. -/
theorem not_forall_isCaseC4_frequently_isCaseC1_and_isCaseC3 :
    ¬ (∀ p : EuclideanSpace ℝ (Fin 4), IsCaseC4 p →
      (∃ᶠ n in Filter.atTop, IsCaseC1 (maxDiff4Homeomorph^[n] p)) ∧
        (∃ᶠ n in Filter.atTop, IsCaseC3 (maxDiff4Homeomorph^[n] p))) := by
  intro hall
  obtain ⟨p, -, hp_c4, -, -, hnot_c1⟩ := exists_strictCaseC4Open_forall_not_isCaseC1
  obtain ⟨n, hn⟩ := (hall p hp_c4).1.exists
  exact hnot_c1 n hn

/-- Non-periodic counterexample in `strictCaseC4Open` to the intermediate-term sign prose in the
route remarks: for `p = !₂[10 * √2, 5, 2, 8]`, we have `IsNonPeriodicMaxDiff4 p`,
`2 ≤ c4RouteSub p`, and the `j = 1` expression `p 1 - 1 * (p 3 - p 2) = -1 < 0`. -/
theorem exists_strictCaseC4Open_nonPeriodic_c4RouteSub_term_neg :
    ∃ p : EuclideanSpace ℝ (Fin 4),
      p ∈ strictCaseC4Open ∧ IsCaseC4 p ∧ IsNonPeriodicMaxDiff4 p ∧
        2 ≤ c4RouteSub p ∧ p 1 - (1 : ℝ) * (p 3 - p 2) < 0 := by
  let p : EuclideanSpace ℝ (Fin 4) := !₂[10 * √(2 : ℝ), 5, 2, 8]
  have hsqrt_gt : (1 : ℝ) < √(2 : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hp_open : p ∈ strictCaseC4Open := by
    rw [mem_strictCaseC4Open_iff]
    dsimp [p]
    exact ⟨by linarith, by norm_num, by norm_num, by norm_num⟩
  have hp_c4 : IsCaseC4 p := by
    rcases mem_strictCaseC4Open_iff.mp hp_open with ⟨h03, h31, h12, h20⟩
    exact isCaseC4_iff.mpr ⟨h03.le, h31.le, h12.le, h20.le⟩
  have hnp : IsNonPeriodicMaxDiff4 p := by
    rw [isNonPeriodicMaxDiff4_iff_irrational_of_isCaseC4 hp_c4]
    have hratio : (p 3 - p 2) / p 0 = ((3 / 5 : ℚ) : ℝ) * (√(2 : ℝ))⁻¹ := by
      dsimp [p]
      push_cast
      ring
    rw [hratio]
    exact irrational_sqrt_two.inv.ratCast_mul (by norm_num)
  have hlt : p 2 < p 3 := by dsimp [p]; norm_num
  have hc3_zero : c4RouteC3Visits p = 0 := by
    rw [c4RouteC3Visits_eq_zero_iff hlt]
    dsimp [p]
    norm_num
  have hc1_pos : 0 < c4RouteC1Visits p := by
    rw [c4RouteC1Visits_pos_iff hlt, hc3_zero]
    dsimp [p]
    change (8 : ℝ) < 10 * √(2 : ℝ) + 5 - ((0 + 1 : ℕ) : ℝ) * (8 - 2)
    push_cast
    linarith
  have hsub : 2 ≤ c4RouteSub p := by
    rw [c4RouteSub_def]
    omega
  refine ⟨p, hp_open, hp_c4, hnp, hsub, ?_⟩
  dsimp [p]
  norm_num

/-- Counterexample in `strictCaseC4Open` to the intermediate-term sign prose in the route remarks:
witnessed directly via `exists_strictCaseC4Open_nonPeriodic_c4RouteSub_term_neg` (and already by
the periodic tuple `!₂[12, 5, 2, 8]`, where `2 ≤ c4RouteSub p` and
`p 1 - 1 * (p 3 - p 2) = -1 < 0`). -/
theorem exists_strictCaseC4Open_c4RouteSub_term_neg :
    ∃ p : EuclideanSpace ℝ (Fin 4),
      p ∈ strictCaseC4Open ∧ IsCaseC4 p ∧ 2 ≤ c4RouteSub p ∧
        p 1 - (1 : ℝ) * (p 3 - p 2) < 0 := by
  obtain ⟨p, hp_open, hp_c4, -, hsub, hneg⟩ :=
    exists_strictCaseC4Open_nonPeriodic_c4RouteSub_term_neg
  exact ⟨p, hp_open, hp_c4, hsub, hneg⟩

end SourceErrataDisproofs

/-! ### Route oscillation and infinite recurrence across `IsCaseC1`–`IsCaseC5` -/

section RepairedCaseRecurrence

private lemma not_forall_ge_exists_int_le_and_sub_le {δ₁ : ℝ} (hδ₁ : Irrational δ₁) (δ₂ c : ℝ)
    (hc : c < 1) (N : ℕ) :
    ¬ ∀ r ≥ N, ∃ m : ℤ, (m : ℝ) ≤ (r : ℝ) * δ₁ + δ₂ ∧ (r : ℝ) * δ₁ + δ₂ - (m : ℝ) ≤ c := by
  intro hall
  let a : ℝ := max 0 c
  have ha : 0 ≤ a := le_max_left 0 c
  have hab : a < 1 := max_lt zero_lt_one hc
  obtain ⟨r, hrN, hr_mem⟩ := exists_nat_ge_fract_mul_add_mem_Ioo hδ₁ δ₂ N ha hab le_rfl
  obtain ⟨m, hm_le, hm_sub⟩ := hall r hrN
  have hm_floor : (m : ℝ) ≤ (⌊(r : ℝ) * δ₁ + δ₂⌋ : ℝ) := by
    exact_mod_cast Int.le_floor.mpr hm_le
  have hfract_le : Int.fract ((r : ℝ) * δ₁ + δ₂) ≤ c := by
    rw [Int.fract]
    linarith
  linarith [le_max_right 0 c, hr_mem.1]

/-- For every non-periodic tuple `p` in `IsCaseC4` satisfying `p 3 < p 0`, infinitely many routes
`r` have `0 < c4RouteC1Visits (c4RouteIter p r)`. -/
theorem frequently_c4RouteC1Visits_pos_of_lt {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) (hlt03 : p 3 < p 0) :
    ∃ᶠ r in Filter.atTop, 0 < c4RouteC1Visits (c4RouteIter p r) := by
  rw [Filter.frequently_atTop]
  intro N
  by_contra! hzero
  have hlt : p 2 < p 3 := hp.lt_of_isNonPeriodicMaxDiff4 hnp
  have hδ : 0 < p 3 - p 2 := sub_pos.mpr hlt
  have hirr : Irrational (p 0 / (p 3 - p 2)) :=
    irrational_first_div_sub_of_isCaseC4_of_isNonPeriodicMaxDiff4 hp hnp
  have hc_lt : 1 - (p 0 - p 3) / (p 3 - p 2) < 1 := by
    linarith [div_pos (sub_pos.mpr hlt03) hδ]
  refine not_forall_ge_exists_int_le_and_sub_le hirr (p 1 / (p 3 - p 2))
    (1 - (p 0 - p 3) / (p 3 - p 2)) hc_lt N fun r hrN ↦ ?_
  have hr0 : c4RouteC1Visits (c4RouteIter p r) = 0 := Nat.eq_zero_of_le_zero (hzero r hrN)
  rcases hp.c4RouteCumSub_bounds_of_c4RouteC1Visits_eq_zero hlt hr0 with ⟨hs1, hle_w, hnonneg⟩
  let k : ℕ := c4RouteCumSub p (r + 1) - 1
  have hs_eq : (c4RouteCumSub p (r + 1) : ℝ) = (k : ℝ) + 1 := by
    dsimp [k]; rw [Nat.cast_sub hs1, Nat.cast_one]; ring
  refine ⟨(k : ℤ), ?_, ?_⟩
  · have hmul : (k : ℝ) * (p 3 - p 2) ≤ (r : ℝ) * p 0 + p 1 := by dsimp [k]; linarith
    have hdiv := (le_div_iff₀ hδ).mpr hmul
    rw [add_div, mul_div_assoc] at hdiv
    rwa [Int.cast_natCast]
  · rw [hs_eq] at hle_w
    have hmul : ((r : ℝ) * p 0 + p 1 - (k : ℝ) * (p 3 - p 2)) ≤
        (p 3 - p 2) - (p 0 - p 3) := by
      push_cast at hle_w
      linarith
    have hdiv := (div_le_div_iff_of_pos_right hδ).mpr hmul
    rw [Int.cast_natCast]
    have hrew1 : ((r : ℝ) * p 0 + p 1 - (k : ℝ) * (p 3 - p 2)) / (p 3 - p 2) =
        (r : ℝ) * (p 0 / (p 3 - p 2)) + p 1 / (p 3 - p 2) - (k : ℝ) := by
      field_simp [hδ.ne']
    have hrew2 : ((p 3 - p 2) - (p 0 - p 3)) / (p 3 - p 2) =
        1 - (p 0 - p 3) / (p 3 - p 2) := by
      rw [sub_div, div_self hδ.ne']
    rwa [hrew1, hrew2] at hdiv

/-- For every non-periodic tuple `p` in `IsCaseC4` satisfying `0 < p 2`, infinitely many routes `r`
have `0 < c4RouteC3Visits (c4RouteIter p r)`. -/
theorem frequently_c4RouteC3Visits_pos_of_pos {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) (hp2 : 0 < p 2) :
    ∃ᶠ r in Filter.atTop, 0 < c4RouteC3Visits (c4RouteIter p r) := by
  rw [Filter.frequently_atTop]
  intro N
  by_contra! hzero
  have hlt : p 2 < p 3 := hp.lt_of_isNonPeriodicMaxDiff4 hnp
  have hδ : 0 < p 3 - p 2 := sub_pos.mpr hlt
  have hirr : Irrational (-(p 0 / (p 3 - p 2))) :=
    (irrational_first_div_sub_of_isCaseC4_of_isNonPeriodicMaxDiff4 hp hnp).neg
  have hc_lt : 1 - p 2 / (p 3 - p 2) < 1 := by
    linarith [div_pos hp2 hδ]
  refine not_forall_ge_exists_int_le_and_sub_le hirr (-(p 1 / (p 3 - p 2)))
    (1 - p 2 / (p 3 - p 2)) hc_lt N fun r hrN ↦ ?_
  have hr0 : c4RouteC3Visits (c4RouteIter p r) = 0 := Nat.eq_zero_of_le_zero (hzero r hrN)
  rcases hp.c4RouteCumSub_bounds_of_c4RouteC3Visits_eq_zero hlt hr0 with ⟨hge_z, hle_δ⟩
  let s : ℕ := c4RouteCumSub p r
  refine ⟨-(s : ℤ) - 1, ?_, ?_⟩
  · have hmul : (-(s : ℝ) - 1) * (p 3 - p 2) ≤ -((r : ℝ) * p 0 + p 1) := by
      dsimp [s] at hle_δ ⊢; linarith
    have hdiv := (le_div_iff₀ hδ).mpr hmul
    have hrew : -((r : ℝ) * p 0 + p 1) / (p 3 - p 2) =
        (r : ℝ) * -(p 0 / (p 3 - p 2)) + -(p 1 / (p 3 - p 2)) := by
      field_simp [hδ.ne']; ring
    rw [hrew] at hdiv
    push_cast
    exact hdiv
  · have hmul : ((s : ℝ) + 1) * (p 3 - p 2) - ((r : ℝ) * p 0 + p 1) ≤ (p 3 - p 2) - p 2 := by
      dsimp [s] at hge_z ⊢; linarith
    have hdiv := (div_le_div_iff_of_pos_right hδ).mpr hmul
    have hrew1 : (((s : ℝ) + 1) * (p 3 - p 2) - ((r : ℝ) * p 0 + p 1)) / (p 3 - p 2) =
        (r : ℝ) * -(p 0 / (p 3 - p 2)) + -(p 1 / (p 3 - p 2)) - (-(s : ℝ) - 1) := by
      field_simp [hδ.ne']; ring
    have hrew2 : ((p 3 - p 2) - p 2) / (p 3 - p 2) = 1 - p 2 / (p 3 - p 2) := by
      rw [sub_div, div_self hδ.ne']
    rw [hrew1, hrew2] at hdiv
    push_cast
    exact hdiv

private lemma pos_second_or_lt_first_of_isCaseC4_of_isNonPeriodicMaxDiff4
    {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) :
    p 3 < p 0 ∨ (p 3 = p 0 ∧ 0 < p 2) := by
  rcases isCaseC4_iff.mp hp with ⟨h03, _, _, h2⟩
  rcases lt_or_eq_of_le h03 with hlt03 | heq03
  · exact Or.inl hlt03
  · refine Or.inr ⟨heq03, lt_of_le_of_ne h2 fun h20 ↦ ?_⟩
    have hx_pos : 0 < p 0 := hp.first_pos_of_isNonPeriodicMaxDiff4 hnp
    have hirr := (isNonPeriodicMaxDiff4_iff_irrational_of_isCaseC4 hp).mp hnp
    have hrat : (p 3 - p 2) / p 0 = ((1 : ℚ) : ℝ) := by
      rw [heq03, ← h20, sub_zero, div_self hx_pos.ne', Rat.cast_one]
    exact hirr ⟨1, hrat.symm⟩

/-- No non-periodic `IsCaseC4` orbit is eventually a concatenation of `R_2` routes: infinitely many
routes `r` satisfy `0 < c4RouteC1Visits (c4RouteIter p r) ∨ 0 < c4RouteC3Visits (c4RouteIter p r)`.
-/
theorem frequently_c4RouteC1Visits_pos_or_c4RouteC3Visits_pos {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) :
    ∃ᶠ r in Filter.atTop,
      0 < c4RouteC1Visits (c4RouteIter p r) ∨ 0 < c4RouteC3Visits (c4RouteIter p r) := by
  rcases pos_second_or_lt_first_of_isCaseC4_of_isNonPeriodicMaxDiff4 hp hnp with
    hlt03 | ⟨_, hp2_pos⟩
  · exact (frequently_c4RouteC1Visits_pos_of_lt hp hnp hlt03).mono fun _ ↦ Or.inl
  · exact (frequently_c4RouteC3Visits_pos_of_pos hp hnp hp2_pos).mono fun _ ↦ Or.inr

/-- Every non-periodic tuple `p` in `IsCaseC4` visits `IsCaseC1` infinitely many times along its
forward trajectory. -/
theorem frequently_isCaseC1_of_isCaseC4_of_isNonPeriodicMaxDiff4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) :
    ∃ᶠ n in Filter.atTop, IsCaseC1 (maxDiff4Homeomorph^[n] p) := by
  have hlt : p 2 < p 3 := hp.lt_of_isNonPeriodicMaxDiff4 hnp
  have hr_le : ∀ r : ℕ, r ≤ c4RouteTime p r := (strictMono_c4RouteTime p).id_le
  rw [Filter.frequently_atTop]
  intro N
  rcases pos_second_or_lt_first_of_isCaseC4_of_isNonPeriodicMaxDiff4 hp hnp with
    hlt03 | ⟨heq03, hp2_pos⟩
  · obtain ⟨r, hrN, hr_pos⟩ :=
      Filter.frequently_atTop.mp (frequently_c4RouteC1Visits_pos_of_lt hp hnp hlt03) N
    obtain ⟨_, _, _, _, n, hn_ge, _, hc1, _⟩ :=
      hp.exists_isCaseC1_and_c2_pos_of_c4RouteC1Visits_pos hlt hr_pos
    exact ⟨n, (hrN.trans (hr_le r)).trans hn_ge, hc1⟩
  · obtain ⟨r, hrN, hr_pos⟩ :=
      Filter.frequently_atTop.mp (frequently_c4RouteC3Visits_pos_of_pos hp hnp hp2_pos) N
    rcases hp.isCaseC3_c4RouteTime_add_twenty_two_of_c4RouteC3Visits_pos hlt hr_pos with
      ⟨_, hc3, c0, c1, c2, hsum⟩
    let n₃ := c4RouteTime p r + 22
    refine ⟨n₃ + 2, by have := hr_le r; omega, ?_⟩
    rw [Nat.add_comm n₃ 2, Function.iterate_add_apply, hc3.iterate_two, c0, c1, c2, heq03,
      sub_self, isCaseC1_vec]
    have hq3_le : (maxDiff4Homeomorph^[n₃] p) 3 ≤ p 0 := by
      have h32 := (le_max_right _ _).trans (isCaseC3_iff.mp hc3).2.1
      rwa [c2, heq03] at h32
    have hlt0 : p 2 < p 0 := heq03 ▸ hlt
    rw [heq03] at hsum
    exact ⟨hq3_le, by linarith, by linarith, le_rfl⟩

/-- Every non-periodic tuple `p` in `IsCaseC4` visits `IsCaseC2` infinitely many times along its
forward trajectory. -/
theorem frequently_isCaseC2_of_isCaseC4_of_isNonPeriodicMaxDiff4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) :
    ∃ᶠ n in Filter.atTop, IsCaseC2 (maxDiff4Homeomorph^[n] p) := by
  have hlt : p 2 < p 3 := hp.lt_of_isNonPeriodicMaxDiff4 hnp
  rw [Filter.frequently_atTop]
  intro N
  have hN : N ≤ c4RouteTime p N := (strictMono_c4RouteTime p).id_le N
  exact ⟨c4RouteTime p N + 22 + 11 * c4RouteC3Visits (c4RouteIter p N), by omega,
    (hp.isCaseC2_c4RouteTime_add_c2 hlt N).2⟩

/-- Every non-periodic tuple `p` in `IsCaseC4` visits `IsCaseC3` infinitely many times along its
forward trajectory. -/
theorem frequently_isCaseC3_of_isCaseC4_of_isNonPeriodicMaxDiff4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) :
    ∃ᶠ n in Filter.atTop, IsCaseC3 (maxDiff4Homeomorph^[n] p) := by
  have hlt : p 2 < p 3 := hp.lt_of_isNonPeriodicMaxDiff4 hnp
  have hr_le : ∀ r : ℕ, r ≤ c4RouteTime p r := (strictMono_c4RouteTime p).id_le
  rw [Filter.frequently_atTop]
  intro N
  rcases lt_or_eq_of_le (isCaseC4_iff.mp hp).2.2.2 with hp2_pos | hp2_zero
  · obtain ⟨r, hrN, hr_pos⟩ :=
      Filter.frequently_atTop.mp (frequently_c4RouteC3Visits_pos_of_pos hp hnp hp2_pos) N
    rcases hp.isCaseC3_c4RouteTime_add_twenty_two_of_c4RouteC3Visits_pos hlt hr_pos with
      ⟨_, hc3, _, _, _, _⟩
    exact ⟨c4RouteTime p r + 22, by have := hr_le r; omega, hc3⟩
  · have hp2_eq : p 2 = 0 := hp2_zero.symm
    have hlt03 : p 3 < p 0 := by
      rcases pos_second_or_lt_first_of_isCaseC4_of_isNonPeriodicMaxDiff4 hp hnp with
        hlt03 | ⟨_, hpos⟩
      · exact hlt03
      · linarith
    obtain ⟨r, hrN, hr_pos⟩ :=
      Filter.frequently_atTop.mp (frequently_c4RouteC1Visits_pos_of_lt hp hnp hlt03) N
    obtain ⟨_, hc2, _, hlin_ge, _⟩ :=
      hp.exists_isCaseC1_and_c2_pos_of_c4RouteC1Visits_pos hlt hr_pos
    let n₂ := c4RouteTime p r + 22 + 11 * c4RouteC3Visits (c4RouteIter p r)
    have hlt_r : (c4RouteIter p r) 2 < (c4RouteIter p r) 3 := by
      rw [hp.c4RouteIter_eq hlt r, euclidean_fin4_vec_two, euclidean_fin4_vec_three]; exact hlt
    have hq2_one : (maxDiff4Homeomorph^[n₂] p) 1 = 0 := by
      have hn2_eq : maxDiff4Homeomorph^[n₂] p =
          maxDiff4Homeomorph^[22 + 11 * c4RouteC3Visits (c4RouteIter p r)] (c4RouteIter p r) := by
        rw [show n₂ = (22 + 11 * c4RouteC3Visits (c4RouteIter p r)) + c4RouteTime p r by omega,
          Function.iterate_add_apply, maxDiff4Homeomorph_iterate_c4RouteTime]
      rcases (hp.isCaseC4_c4RouteIter hlt r).c2_entry_spec hlt_r with ⟨hq2_vec, _, _, _⟩
      rw [hn2_eq, hq2_vec, euclidean_fin4_vec_one, hp.c4RouteIter_eq hlt r,
        euclidean_fin4_vec_two, hp2_eq]
    refine ⟨n₂ + 8, by have := hr_le r; omega, ?_⟩
    rw [Nat.add_comm n₂ 8, Function.iterate_add_apply, hc2.iterate_eight, isCaseC3_vec]
    rcases isCaseC2_iff.mp hc2 with ⟨h02, h2m, _, h3, hsum_c2⟩
    have h2_nonneg : 0 ≤ (maxDiff4Homeomorph^[n₂] p) 2 :=
      h3.trans ((le_max_right _ _).trans h2m)
    exact ⟨by linarith, max_le (by linarith) (by linarith), by linarith, by linarith, by linarith⟩

/-- Every non-periodic tuple `p` in `IsCaseC4` visits `IsCaseC5` infinitely many times along its
forward trajectory. -/
theorem frequently_isCaseC5_of_isCaseC4_of_isNonPeriodicMaxDiff4 {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) :
    ∃ᶠ n in Filter.atTop, IsCaseC5 (maxDiff4Homeomorph^[n] p) := by
  have hlt : p 2 < p 3 := hp.lt_of_isNonPeriodicMaxDiff4 hnp
  rw [Filter.frequently_atTop]
  intro N
  have hN : N ≤ c4RouteTime p N := (strictMono_c4RouteTime p).id_le N
  exact ⟨c4RouteTime p N + 11, by omega, (hp.isCaseC5_c4RouteTime_add_eleven hlt N).2⟩

/-- Repaired infinite-recurrence theorem for `IsCaseC1` and `IsCaseC3`: every non-periodic tuple
`p` in `IsCaseC4` visits both `IsCaseC1` and `IsCaseC3` infinitely many times. -/
theorem frequently_isCaseC1_and_isCaseC3_of_isCaseC4_of_isNonPeriodicMaxDiff4
    {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) :
    (∃ᶠ n in Filter.atTop, IsCaseC1 (maxDiff4Homeomorph^[n] p)) ∧
      (∃ᶠ n in Filter.atTop, IsCaseC3 (maxDiff4Homeomorph^[n] p)) :=
  ⟨frequently_isCaseC1_of_isCaseC4_of_isNonPeriodicMaxDiff4 hp hnp,
    frequently_isCaseC3_of_isCaseC4_of_isNonPeriodicMaxDiff4 hp hnp⟩

/-- Every non-periodic tuple `p` in `IsCaseC4` visits all five canonical configurations
`IsCaseC1`–`IsCaseC5` infinitely many times along its forward trajectory. -/
theorem frequently_all_cases_of_isCaseC4_of_isNonPeriodicMaxDiff4
    {p : EuclideanSpace ℝ (Fin 4)} (hp : IsCaseC4 p) (hnp : IsNonPeriodicMaxDiff4 p) :
    (∃ᶠ n in Filter.atTop, IsCaseC1 (maxDiff4Homeomorph^[n] p)) ∧
      (∃ᶠ n in Filter.atTop, IsCaseC2 (maxDiff4Homeomorph^[n] p)) ∧
      (∃ᶠ n in Filter.atTop, IsCaseC3 (maxDiff4Homeomorph^[n] p)) ∧
      (∃ᶠ n in Filter.atTop, IsCaseC4 (maxDiff4Homeomorph^[n] p)) ∧
      (∃ᶠ n in Filter.atTop, IsCaseC5 (maxDiff4Homeomorph^[n] p)) :=
  ⟨frequently_isCaseC1_of_isCaseC4_of_isNonPeriodicMaxDiff4 hp hnp,
    frequently_isCaseC2_of_isCaseC4_of_isNonPeriodicMaxDiff4 hp hnp,
    frequently_isCaseC3_of_isCaseC4_of_isNonPeriodicMaxDiff4 hp hnp,
    hnp.frequently_isCaseC4,
    frequently_isCaseC5_of_isCaseC4_of_isNonPeriodicMaxDiff4 hp hnp⟩

private lemma frequently_iterate_of_shift {P : EuclideanSpace ℝ (Fin 4) → Prop}
    {p : EuclideanSpace ℝ (Fin 4)} {k : ℕ}
    (h : ∃ᶠ m in Filter.atTop, P (maxDiff4Homeomorph^[m] (maxDiff4Homeomorph^[k] p))) :
    ∃ᶠ n in Filter.atTop, P (maxDiff4Homeomorph^[n] p) := by
  rw [Filter.frequently_atTop] at h ⊢
  intro N
  obtain ⟨m, hmN, hm⟩ := h N
  refine ⟨m + k, by omega, ?_⟩
  rwa [Function.iterate_add_apply]

/-- Every non-periodic initial condition `p : EuclideanSpace ℝ (Fin 4)` visits all five canonical
configurations `IsCaseC1`–`IsCaseC5` infinitely many times along its forward trajectory. -/
theorem IsNonPeriodicMaxDiff4.frequently_all_cases {p : EuclideanSpace ℝ (Fin 4)}
    (hp : IsNonPeriodicMaxDiff4 p) :
    (∃ᶠ n in Filter.atTop, IsCaseC1 (maxDiff4Homeomorph^[n] p)) ∧
      (∃ᶠ n in Filter.atTop, IsCaseC2 (maxDiff4Homeomorph^[n] p)) ∧
      (∃ᶠ n in Filter.atTop, IsCaseC3 (maxDiff4Homeomorph^[n] p)) ∧
      (∃ᶠ n in Filter.atTop, IsCaseC4 (maxDiff4Homeomorph^[n] p)) ∧
      (∃ᶠ n in Filter.atTop, IsCaseC5 (maxDiff4Homeomorph^[n] p)) := by
  obtain ⟨k, -, hc4⟩ := hp.exists_iterate_isCaseC4_ge 0
  have hnp_k : IsNonPeriodicMaxDiff4 (maxDiff4Homeomorph^[k] p) :=
    (isNonPeriodicMaxDiff4_iterate p k).mpr hp
  rcases frequently_all_cases_of_isCaseC4_of_isNonPeriodicMaxDiff4 hc4 hnp_k with
    ⟨h1, h2, h3, h4, h5⟩
  exact ⟨frequently_iterate_of_shift h1, frequently_iterate_of_shift h2,
    frequently_iterate_of_shift h3, frequently_iterate_of_shift h4,
    frequently_iterate_of_shift h5⟩

end RepairedCaseRecurrence

end Papers.arxiv_2306_12061
