module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Toan Nguyen, "A short proof of
   Lagrange-Good formula using Dirac delta function", arXiv:2311.05654v1,
   https://arxiv.org/abs/2311.05654v1. Original paper copyright (c) 2023 Minh-Toan Nguyen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.MvPowerSeries.Trunc
public import Papers.arxiv_2311_05654.DiracFourier
public import TauCeti.RingTheory.MvPowerSeries.Derivative

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.IteratedFDeriv.Flat
import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Formal Taylor Series Bridge on `ℝⁿ`

This module builds the bridge between germs of `C^∞` functions at `0 : CoordinateSpace n` and
multivariate formal power series in `MvPowerSeries (Fin n) ℝ`, used in Section 1 (`\mathcal{C}`)
and Section 3 of Minh-Toan Nguyen's *A short proof of Lagrange-Good formula using Dirac delta
function* (`arXiv:2311.05654v1`).

## Main declarations

- `Papers.arxiv_2311_05654.taylorMvPowerSeries`: formal Taylor power series at `0` defined via
  iterated coordinate derivatives along `wordOfFinsupp k`.
- `Papers.arxiv_2311_05654.exists_contDiff_eventuallyEq`: extending a `ContDiffAt ℝ m h 0` germ
  to a globally `C^m` function agreeing near `0` via `ContDiffBump`.
- `Papers.arxiv_2311_05654.coordinateDeriv_perm_eq_zero`: permutation invariance of iterated
  coordinate derivatives at `0`.
- `Papers.arxiv_2311_05654.norm_sub_truncTotal_taylorMvPowerSeries_le` and
  `Papers.arxiv_2311_05654.truncTotal_taylorMvPowerSeries_eq_of_norm_sub_le`: multivariate
  Taylor approximation bound and uniqueness of Taylor truncations.
- `Papers.arxiv_2311_05654.taylorMvPowerSeries_add`,
  `Papers.arxiv_2311_05654.taylorMvPowerSeries_mul`,
  `Papers.arxiv_2311_05654.taylorMvPowerSeries_comp`,
  `Papers.arxiv_2311_05654.taylorMvPowerSeries_pderiv`,
  `Papers.arxiv_2311_05654.taylorMvPowerSeries_det`,
  `Papers.arxiv_2311_05654.taylorMvPowerSeries_div`: ring, composition, derivative,
  determinant, and reciprocal compatibility of the formal Taylor map.

## Source correspondence

- `lagrange-good.tex` (`arXiv:2311.05654v1`):
  - Section 1 & Section 3: formal Taylor expansions of `ClassCFun` and `C^∞` germs at `0`.
-/

@[expose] public section

namespace Papers.arxiv_2311_05654

open Filter Metric MvPowerSeries Set TauCeti TopologicalSpace
open scoped ContDiff Topology

/-! ### Formal Taylor power series and smooth local extensions -/

section TaylorDef

/-- The formal Taylor power series at `0` of `h : CoordinateSpace n → ℝ`, with `k`-th coefficient
`(∏ j, (k j)!)⁻¹ * coordinateDeriv (wordOfFinsupp k) h 0`. -/
noncomputable def taylorMvPowerSeries {n : ℕ} (h : CoordinateSpace n → ℝ) :
    MvPowerSeries (Fin n) ℝ :=
  fun k ↦ (∏ j : Fin n, ((k j).factorial : ℝ))⁻¹ * coordinateDeriv (wordOfFinsupp k) h 0

/-- Definitional formula for `taylorMvPowerSeries`. -/
theorem taylorMvPowerSeries_def {n : ℕ} (h : CoordinateSpace n → ℝ) :
    taylorMvPowerSeries h = fun k ↦
      (∏ j : Fin n, ((k j).factorial : ℝ))⁻¹ * coordinateDeriv (wordOfFinsupp k) h 0 :=
  rfl

/-- Extracting the `k`-th coefficient of `taylorMvPowerSeries h`. -/
@[simp, grind =]
theorem coeff_taylorMvPowerSeries {n : ℕ} (h : CoordinateSpace n → ℝ) (k : Fin n →₀ ℕ) :
    MvPowerSeries.coeff k (taylorMvPowerSeries h) =
      (∏ j : Fin n, ((k j).factorial : ℝ))⁻¹ * coordinateDeriv (wordOfFinsupp k) h 0 :=
  rfl

private theorem wordOfFinsupp_zero (n : ℕ) :
    wordOfFinsupp (0 : Fin n →₀ ℕ) = [] := by
  rw [← List.length_eq_zero_iff, length_wordOfFinsupp]
  simp

/-- The constant coefficient of `taylorMvPowerSeries h` is `h 0`. -/
@[simp]
theorem constantCoeff_taylorMvPowerSeries {n : ℕ} (h : CoordinateSpace n → ℝ) :
    MvPowerSeries.constantCoeff (taylorMvPowerSeries h) = h 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylorMvPowerSeries,
    wordOfFinsupp_zero, coordinateDeriv_nil]
  simp

/-- Local germs at `0` have identical formal Taylor series. -/
theorem taylorMvPowerSeries_congr {n : ℕ} {f g : CoordinateSpace n → ℝ} (hfg : f =ᶠ[𝓝 0] g) :
    taylorMvPowerSeries f = taylorMvPowerSeries g := by
  ext k
  rw [coeff_taylorMvPowerSeries, coeff_taylorMvPowerSeries,
    (hfg.coordinateDeriv (wordOfFinsupp k)).eq_of_nhds]

/-- Extending a function `C^m` at `0` (`m : ℕ`) to a globally `C^m` function agreeing with `h`
on a neighborhood of `0`, using a smooth radial bump function. -/
theorem exists_contDiff_eventuallyEq {n : ℕ} (m : ℕ) {h : CoordinateSpace n → ℝ}
    (hh : ContDiffAt ℝ m h 0) :
    ∃ h_ext : CoordinateSpace n → ℝ, ContDiff ℝ m h_ext ∧ h_ext =ᶠ[𝓝 0] h := by
  obtain ⟨u, hu, hon⟩ := hh.contDiffOn le_rfl (fun h_inf ↦ by simp at h_inf)
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hu
  let b : ContDiffBump (0 : CoordinateSpace n) :=
    ⟨r / 3, 2 * r / 3, by linarith, by linarith⟩
  let h_ext : CoordinateSpace n → ℝ := fun x ↦ b x * h x
  refine ⟨h_ext, contDiff_iff_contDiffAt.mpr fun y ↦ ?_, ?_⟩
  · by_cases hy : y ∈ ball (0 : CoordinateSpace n) r
    · have hcont_on : ContDiffOn ℝ m h_ext (ball 0 r) :=
        (b.contDiff (n := (m : ℕ∞))).contDiffOn.mul (hon.mono hball)
      exact hcont_on.contDiffAt (isOpen_ball.mem_nhds hy)
    · have hy_out : y ∈ (closedBall (0 : CoordinateSpace n) b.rOut)ᶜ := by
        simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
        have hr_le : r ≤ ‖y‖ := by simpa [mem_ball, dist_zero_right] using hy
        have hlt : b.rOut < r := by dsimp [b]; linarith
        exact hlt.trans_le hr_le
      have h_eq : h_ext =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_closedBall.isOpen_compl).mem_nhds hy_out] with z hz
        simp only [mem_compl_iff, mem_closedBall, not_le] at hz
        dsimp [h_ext]
        rw [b.zero_of_le_dist hz.le, zero_mul]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h_eq
  · filter_upwards [b.eventuallyEq_one] with x hx
    dsimp [h_ext]
    rw [hx, Pi.one_apply, one_mul]

/-- If `h` is `C^|α|` at `0` and `α.Perm β`, then
`coordinateDeriv α h 0 = coordinateDeriv β h 0`. -/
theorem coordinateDeriv_perm_eq_zero {n : ℕ} {α β : List (Fin n)} (hperm : α.Perm β)
    {h : CoordinateSpace n → ℝ} (hh : ContDiffAt ℝ α.length h 0) :
    coordinateDeriv α h 0 = coordinateDeriv β h 0 := by
  obtain ⟨h_ext, hh_ext, heq⟩ := exists_contDiff_eventuallyEq α.length hh
  rw [(heq.coordinateDeriv α).symm.eq_of_nhds, (heq.coordinateDeriv β).symm.eq_of_nhds]
  rw [coordinateDeriv_eq_iteratedFDerivAlong, coordinateDeriv_eq_iteratedFDerivAlong]
  have hperm_map : (α.map fun j ↦ EuclideanSpace.single j (1 : ℝ)).Perm
      (β.map fun j ↦ EuclideanSpace.single j (1 : ℝ)) :=
    hperm.map _
  have hlen :
      (α.map fun j ↦ EuclideanSpace.single j (1 : ℝ)).length ≤ (α.length : ℕ∞ω) := by
    simp
  exact congrFun (hperm_map.iteratedFDerivAlong_eq hh_ext hlen) 0

/-- Any coordinate derivative along a word `α` at `0` equals the canonical word derivative along
`wordOfFinsupp (multiIndexOfList α)` when `h` is `C^|α|` at `0`. -/
theorem coordinateDeriv_eq_wordOfFinsupp_zero {n : ℕ} (α : List (Fin n))
    {h : CoordinateSpace n → ℝ} (hh : ContDiffAt ℝ α.length h 0) :
    coordinateDeriv α h 0 = coordinateDeriv (wordOfFinsupp (multiIndexOfList α)) h 0 := by
  refine coordinateDeriv_perm_eq_zero ?_ hh
  rw [List.perm_iff_count]
  intro j
  rw [count_wordOfFinsupp, multiIndexOfList_apply]

end TaylorDef

/-! ### Taylor approximation bound and uniqueness -/

section TaylorApprox

/-- Multivariate Taylor remainder bound at `0`: if `h` is `C^(m + 1)` at `0`, then near `0`,
`|h x - eval x ((taylorMvPowerSeries h).truncTotal (m + 1))| ≤ C * ‖x‖ ^ (m + 1)`. -/
theorem norm_sub_truncTotal_taylorMvPowerSeries_le {n : ℕ} (m : ℕ) {h : CoordinateSpace n → ℝ}
    (hh : ContDiffAt ℝ (m + 1 : ℕ) h 0) :
    ∃ C r : ℝ, 0 < r ∧ ∀ x ∈ ball (0 : CoordinateSpace n) r,
      |h x - MvPolynomial.eval (fun j ↦ x j) ((taylorMvPowerSeries h).truncTotal (m + 1))| ≤
        C * ‖x‖ ^ (m + 1) := by
  obtain ⟨h_ext, hh_ext, heq⟩ := exists_contDiff_eventuallyEq (m + 1) hh
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp heq
  set P : MvPolynomial (Fin n) ℝ := (taylorMvPowerSeries h).truncTotal (m + 1)
  set P_fun : CoordinateSpace n → ℝ := fun x ↦ MvPolynomial.eval (fun j ↦ x j) P
  set diff : CoordinateSpace n → ℝ := fun x ↦ h_ext x - P_fun x
  have hP_smooth : ContDiff ℝ ∞ P_fun := ClassCFun.contDiff_mvPolynomial_eval P
  have hdiff_smooth : ContDiff ℝ (m + 1 : ℕ) diff :=
    hh_ext.sub (hP_smooth.of_le (by simp))
  have hcoord_zero : ∀ α : List (Fin n), α.length ≤ m → coordinateDeriv α diff 0 = 0 := by
    intro α hα
    have hh_sub : ContDiff ℝ α.length h_ext :=
      hh_ext.of_le (mod_cast Nat.le_trans hα (Nat.le_succ m))
    have hP_sub : ContDiff ℝ α.length P_fun := hP_smooth.of_le (by simp)
    have hsub_eq : coordinateDeriv α diff 0 =
        coordinateDeriv α h_ext 0 - coordinateDeriv α P_fun 0 := by
      have heq_sub : diff = h_ext + fun x ↦ -P_fun x := rfl
      rw [heq_sub, coordinateDeriv_add α hh_sub hP_sub.neg, Pi.add_apply,
        show (fun x ↦ -P_fun x) = -P_fun from rfl, coordinateDeriv_neg, Pi.neg_apply,
        sub_eq_add_neg]
    rw [hsub_eq]
    set d : Fin n →₀ ℕ := multiIndexOfList α
    have hd_deg : d.degree = α.length := by
      rw [← length_wordOfFinsupp d]
      have hperm : (wordOfFinsupp d).Perm α := by
        rw [List.perm_iff_count]
        intro j
        rw [count_wordOfFinsupp, multiIndexOfList_apply]
      exact hperm.length_eq
    have hd_lt : d.degree < m + 1 := hd_deg ▸ Nat.lt_succ_of_le hα
    have h1 : coordinateDeriv α h_ext 0 = coordinateDeriv (wordOfFinsupp d) h 0 := by
      rw [coordinateDeriv_eq_wordOfFinsupp_zero α hh_sub.contDiffAt,
        (heq.coordinateDeriv (wordOfFinsupp d)).symm.eq_of_nhds]
    have h2 : coordinateDeriv α P_fun 0 =
        (∏ j : Fin n, ((d j).factorial : ℝ)) * P.coeff d := by
      rw [coordinateDeriv_eq_wordOfFinsupp_zero α hP_sub.contDiffAt]
      have hcut := coordinateDeriv_cutoffOfMvPolynomial_zero d P
      have hcut_eq := ((ClassCFun.cutoffOfMvPolynomial_eventuallyEq P).coordinateDeriv
        (wordOfFinsupp d)).eq_of_nhds
      exact hcut_eq ▸ hcut
    rw [h1, h2]
    dsimp [P]
    rw [coeff_truncTotal _ hd_lt, coeff_taylorMvPowerSeries]
    have hprod_ne : (∏ j : Fin n, ((d j).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d j))
    field_simp [hprod_ne]
    ring
  have hzero : ∀ i, 1 ≤ i → i ≤ m → iteratedFDeriv ℝ i diff 0 = 0 := by
    intro i _ him
    have hdiff_i : ContDiff ℝ i diff :=
      hdiff_smooth.of_le (mod_cast Nat.le_trans him (Nat.le_succ m))
    rw [← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    calc ‖iteratedFDeriv ℝ i diff 0‖
        ≤ ∑ r : Fin i → Fin n, ‖coordinateDeriv (List.ofFn r) diff 0‖ :=
          TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv hdiff_i 0
      _ = ∑ _ : Fin i → Fin n, (0 : ℝ) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hcoord_zero (List.ofFn r) (by simp [him]), norm_zero]
      _ = 0 := Finset.sum_const_zero
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : CoordinateSpace n) r₀).exists_bound_of_continuousOn
    (hdiff_smooth.continuous_iteratedFDeriv le_rfl).continuousOn
  have hdiff0 : diff 0 = 0 := by
    simpa [diff, List.length_nil] using hcoord_zero [] (Nat.zero_le m)
  refine ⟨M, r₀, hr₀_pos, fun x hx ↦ ?_⟩
  have hx_dist : dist x 0 < r₀ := mem_ball.mp hx
  have hx_eq : h_ext x = h x := hr₀ hx_dist
  have hflat := TauCeti.norm_sub_le_pow_of_iteratedFDeriv_eq_zero (k := m)
    (s := closedBall (0 : CoordinateSpace n) r₀)
    (fun z _ ↦ hdiff_smooth.contDiffAt) (convex_closedBall 0 r₀)
    (mem_closedBall_self hr₀_pos.le) (ball_subset_closedBall hx) (fun z hz ↦ hM z hz) hzero
  rw [hdiff0, sub_zero, sub_zero, Real.norm_eq_abs] at hflat
  simpa [diff, hx_eq, P_fun] using hflat

private theorem mvPolynomial_eq_zero_of_abs_eval_le {n m : ℕ} (D : MvPolynomial (Fin n) ℝ)
    (hD_deg : D.totalDegree ≤ m) {C r : ℝ} (hr : 0 < r)
    (hle : ∀ x ∈ ball (0 : CoordinateSpace n) r,
      |MvPolynomial.eval (fun j ↦ x j) D| ≤ C * ‖x‖ ^ (m + 1)) :
    D = 0 := by
  refine MvPolynomial.funext fun v ↦ ?_
  set vVec : CoordinateSpace n := (EuclideanSpace.equiv (Fin n) ℝ).symm v
  let p : Polynomial ℝ := ∑ d ∈ D.support,
    Polynomial.C (D.coeff d * ∏ j : Fin n, v j ^ d j) * Polynomial.X ^ d.degree
  have hp_eval : ∀ t : ℝ, p.eval t = MvPolynomial.eval (fun j ↦ t * v j) D := by
    intro t
    change Polynomial.evalRingHom t p = _
    rw [map_sum]
    conv_rhs => rw [D.as_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, MvPolynomial.eval_monomial]
    have hprod_t : (d.prod fun j e ↦ (t * v j) ^ e) =
        t ^ d.degree * ∏ j : Fin n, v j ^ d j := by
      have hsub : (d.prod fun j e ↦ (t * v j) ^ e) = ∏ j : Fin n, (t * v j) ^ d j :=
        Finsupp.prod_fintype d (fun j e ↦ (t * v j) ^ e) (fun _ ↦ pow_zero _)
      rw [hsub]
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        ← Finsupp.degree_eq_sum]
    change (D.coeff d * ∏ j : Fin n, v j ^ d j) * t ^ d.degree =
      D.coeff d * (d.prod fun j e ↦ (t * v j) ^ e)
    rw [hprod_t]
    ring
  have hp_deg : p.natDegree ≤ m := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le m, fun d hd ↦ ?_⟩
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have hd_deg : d.degree ≤ D.totalDegree := by
      have hle := MvPolynomial.le_totalDegree hd
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), ← Finsupp.degree_eq_sum] at hle
    exact hd_deg.trans hD_deg
  have hp0 : p = 0 := by
    by_contra hp_ne
    set k := p.rootMultiplicity 0
    have hk_dvd : (Polynomial.X - Polynomial.C (0 : ℝ)) ^ k ∣ p :=
      Polynomial.pow_rootMultiplicity_dvd p 0
    have hk_le : k ≤ m := by
      have hle_deg := Polynomial.natDegree_le_of_dvd hk_dvd hp_ne
      rw [map_zero, sub_zero, Polynomial.natDegree_X_pow] at hle_deg
      exact hle_deg.trans hp_deg
    obtain ⟨q, hpq, hq0⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp_ne 0
    change p = (Polynomial.X - Polynomial.C (0 : ℝ)) ^ k * q at hpq
    rw [map_zero, sub_zero] at hpq
    have hq_eval0 : q.eval 0 ≠ 0 := by
      intro h0
      exact hq0 (Polynomial.dvd_iff_isRoot.mpr h0)
    set δ : ℝ := r / (‖vVec‖ + 1)
    have hδ_pos : 0 < δ := div_pos hr (by positivity)
    have h_small : ∀ t : ℝ, t ≠ 0 → |t| < δ →
        |q.eval t| ≤ |C| * ‖vVec‖ ^ (m + 1) * |t| ^ (m + 1 - k) := by
      intro t ht_ne ht_lt
      have htv : t • vVec ∈ ball (0 : CoordinateSpace n) r := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
        rcases eq_or_lt_of_le (norm_nonneg vVec) with h0 | hpos
        · rw [← h0, mul_zero]; exact hr
        · calc |t| * ‖vVec‖ < δ * ‖vVec‖ := mul_lt_mul_of_pos_right ht_lt hpos
            _ ≤ r := by
                dsimp [δ]
                rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < ‖vVec‖ + 1)]
                nlinarith [hr]
      have h_ev := hle (t • vVec) htv
      have hpt : MvPolynomial.eval (fun j ↦ (t • vVec) j) D = p.eval t := by
        rw [hp_eval]
        congr 1 with j
      rw [hpt, hpq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, abs_mul, abs_pow,
        norm_smul, Real.norm_eq_abs, mul_pow] at h_ev
      have h_ev' : |t| ^ k * |q.eval t| ≤ |C| * ‖vVec‖ ^ (m + 1) * |t| ^ (m + 1) := by
        have hC_mul : C * (|t| ^ (m + 1) * ‖vVec‖ ^ (m + 1)) ≤
            |C| * ‖vVec‖ ^ (m + 1) * |t| ^ (m + 1) := by
          rw [mul_right_comm |C|, mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        exact h_ev.trans hC_mul
      have htk_pos : 0 < |t| ^ k := pow_pos (abs_pos.mpr ht_ne) k
      have hpow_sub : |t| ^ (m + 1) = |t| ^ k * |t| ^ (m + 1 - k) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow_sub, mul_left_comm (|C| * ‖vVec‖ ^ (m + 1))] at h_ev'
      exact le_of_mul_le_mul_left h_ev' htk_pos
    have h_small' : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
        |q.eval t| ≤ |C| * ‖vVec‖ ^ (m + 1) * |t| ^ (m + 1 - k) := by
      have hmem : Metric.ball (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ_pos
      filter_upwards [inter_mem (nhdsWithin_le_nhds hmem) self_mem_nhdsWithin] with t ht
      exact h_small t ht.2 (by simpa [Real.dist_eq] using ht.1)
    have h_lim_lhs : Tendsto (fun t : ℝ ↦ |q.eval t|) (𝓝[≠] 0) (𝓝 |q.eval 0|) :=
      (q.continuous.continuousAt.abs).tendsto.mono_left nhdsWithin_le_nhds
    have h_lim_rhs : Tendsto (fun t : ℝ ↦ |C| * ‖vVec‖ ^ (m + 1) * |t| ^ (m + 1 - k)) (𝓝[≠] 0)
        (𝓝 0) := by
      have hpow : Tendsto (fun t : ℝ ↦ |t| ^ (m + 1 - k)) (𝓝 0) (𝓝 (|0| ^ (m + 1 - k))) :=
        ContinuousAt.tendsto ((continuous_abs.pow (m + 1 - k)).continuousAt (x := (0 : ℝ)))
      rw [abs_zero, zero_pow (by omega : m + 1 - k ≠ 0)] at hpow
      have hmul := (tendsto_const_nhds (x := |C| * ‖vVec‖ ^ (m + 1))).mul hpow
      rw [mul_zero] at hmul
      exact hmul.mono_left nhdsWithin_le_nhds
    have h_le0 : |q.eval 0| ≤ 0 := le_of_tendsto_of_tendsto h_lim_lhs h_lim_rhs h_small'
    exact hq_eval0 (abs_nonpos_iff.mp h_le0)
  have hp1 : MvPolynomial.eval v D = 0 := by
    have h := hp_eval 1
    simp only [one_mul, hp0, Polynomial.eval_zero] at h
    exact h.symm
  exact hp1

/-- **Uniqueness of the truncated Taylor polynomial**: if `h` is `C^(m + 1)` at `0` and a
polynomial `Q` of total degree `≤ m` satisfies `|h x - Q x| ≤ C * ‖x‖ ^ (m + 1)` near `0`, then
`(taylorMvPowerSeries h).truncTotal (m + 1) = Q`. -/
theorem truncTotal_taylorMvPowerSeries_eq_of_norm_sub_le {n : ℕ} (m : ℕ)
    {h : CoordinateSpace n → ℝ} (hh : ContDiffAt ℝ (m + 1 : ℕ) h 0)
    (Q : MvPolynomial (Fin n) ℝ) (hQ_deg : Q.totalDegree ≤ m) {C r : ℝ} (hr : 0 < r)
    (hle : ∀ x ∈ ball (0 : CoordinateSpace n) r,
      |h x - MvPolynomial.eval (fun j ↦ x j) Q| ≤ C * ‖x‖ ^ (m + 1)) :
    (taylorMvPowerSeries h).truncTotal (m + 1) = Q := by
  obtain ⟨C₁, r₁, hr₁, hle₁⟩ := norm_sub_truncTotal_taylorMvPowerSeries_le m hh
  set P : MvPolynomial (Fin n) ℝ := (taylorMvPowerSeries h).truncTotal (m + 1)
  have hPQ_deg : (P - Q).totalDegree ≤ m := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ hQ_deg)
    exact Nat.lt_succ_iff.mp (totalDegree_truncTotal_lt _ (Nat.succ_ne_zero m))
  have hPQ_le : ∀ x ∈ ball (0 : CoordinateSpace n) (min r r₁),
      |MvPolynomial.eval (fun j ↦ x j) (P - Q)| ≤ (C + C₁) * ‖x‖ ^ (m + 1) := by
    intro x hx
    have hx_r : x ∈ ball 0 r := ball_subset_ball (min_le_left _ _) hx
    have hx_r1 : x ∈ ball 0 r₁ := ball_subset_ball (min_le_right _ _) hx
    rw [map_sub]
    calc |MvPolynomial.eval (fun j ↦ x j) P - MvPolynomial.eval (fun j ↦ x j) Q|
        = |(h x - MvPolynomial.eval (fun j ↦ x j) Q) -
            (h x - MvPolynomial.eval (fun j ↦ x j) P)| := by ring_nf
      _ ≤ |h x - MvPolynomial.eval (fun j ↦ x j) Q| +
            |h x - MvPolynomial.eval (fun j ↦ x j) P| := abs_sub _ _
      _ ≤ C * ‖x‖ ^ (m + 1) + C₁ * ‖x‖ ^ (m + 1) := add_le_add (hle x hx_r) (hle₁ x hx_r1)
      _ = (C + C₁) * ‖x‖ ^ (m + 1) := by ring
  exact sub_eq_zero.mp (mvPolynomial_eq_zero_of_abs_eval_le (P - Q) hPQ_deg
    (lt_min hr hr₁) hPQ_le)

end TaylorApprox

/-! ### Algebraic, compositional, and differential properties of `taylorMvPowerSeries` -/

section HomomorphismLaws

private theorem abs_eval_sub_truncTotal_le {n : ℕ} (m : ℕ) (S : MvPolynomial (Fin n) ℝ) :
    ∃ C : ℝ, ∀ x ∈ ball (0 : CoordinateSpace n) 1,
      |MvPolynomial.eval (fun j ↦ x j) S -
        MvPolynomial.eval (fun j ↦ x j) ((S : MvPowerSeries (Fin n) ℝ).truncTotal (m + 1))| ≤
          C * ‖x‖ ^ (m + 1) := by
  let R_rem : MvPolynomial (Fin n) ℝ := S - (S : MvPowerSeries (Fin n) ℝ).truncTotal (m + 1)
  have hR_deg : ∀ d ∈ R_rem.support, m + 1 ≤ d.degree := by
    intro d hd
    by_contra hlt
    push Not at hlt
    have hmem : R_rem.coeff d = 0 := by
      simp only [R_rem, MvPolynomial.coeff_sub, coeff_truncTotal _ hlt, MvPolynomial.coeff_coe,
        sub_self]
    exact (MvPolynomial.mem_support_iff.mp hd) hmem
  refine ⟨∑ d ∈ R_rem.support, |R_rem.coeff d|, fun x hx ↦ ?_⟩
  have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hx).le
  rw [← map_sub]
  change |MvPolynomial.eval (fun j ↦ x j) R_rem| ≤ _
  conv_lhs => rw [R_rem.as_sum, map_sum]
  calc |∑ d ∈ R_rem.support,
          MvPolynomial.eval (fun j ↦ x j) (MvPolynomial.monomial d (R_rem.coeff d))|
      ≤ ∑ d ∈ R_rem.support, |MvPolynomial.eval (fun j ↦ x j)
          (MvPolynomial.monomial d (R_rem.coeff d))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ R_rem.support, |R_rem.coeff d| * ‖x‖ ^ (m + 1) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [MvPolynomial.eval_monomial, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        change |d.prod fun j e ↦ x j ^ e| ≤ ‖x‖ ^ (m + 1)
        have hsub : (d.prod fun j e ↦ x j ^ e) = ∏ j : Fin n, x j ^ d j :=
          Finsupp.prod_fintype d (fun j e ↦ x j ^ e) (fun _ ↦ pow_zero _)
        rw [hsub, Finset.abs_prod]
        have hprod_le : (∏ j : Fin n, |x j ^ d j|) ≤ ‖x‖ ^ d.degree := by
          calc (∏ j : Fin n, |x j ^ d j|)
              = ∏ j : Fin n, |x j| ^ d j := by
                  refine Finset.prod_congr rfl fun j _ ↦ abs_pow (x j) (d j)
            _ ≤ ∏ j : Fin n, ‖x‖ ^ d j := by
                  gcongr with j
                  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
            _ = ‖x‖ ^ d.degree := by
                  rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
        exact hprod_le.trans (pow_le_pow_of_le_one (norm_nonneg x) hx1 (hR_deg d hd))
    _ = (∑ d ∈ R_rem.support, |R_rem.coeff d|) * ‖x‖ ^ (m + 1) := (Finset.sum_mul _ _ _).symm

/-- `taylorMvPowerSeries` sends constant functions to `MvPowerSeries.C`. -/
@[simp]
theorem taylorMvPowerSeries_const {n : ℕ} (c : ℝ) :
    taylorMvPowerSeries (fun _ : CoordinateSpace n ↦ c) = MvPowerSeries.C c := by
  ext k
  by_cases hk : k = 0
  · subst hk
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_taylorMvPowerSeries,
      MvPowerSeries.constantCoeff_C]
  · have hne : wordOfFinsupp k ≠ [] := by
      intro hnil
      apply hk
      ext j
      rw [← count_wordOfFinsupp, hnil]
      simp
    rw [coeff_taylorMvPowerSeries, coordinateDeriv_const c hne, Pi.zero_apply, mul_zero,
      MvPowerSeries.coeff_C, ite_eq_right (fun h ↦ hk h)]

/-- `taylorMvPowerSeries` sends the `j`-th coordinate projection to `MvPowerSeries.X j`. -/
@[simp]
theorem taylorMvPowerSeries_proj {n : ℕ} (j : Fin n) :
    taylorMvPowerSeries (fun x : CoordinateSpace n ↦ x j) = MvPowerSeries.X j := by
  rw [taylorMvPowerSeries_congr (by
    filter_upwards [ClassCFun.cutoffOfMvPolynomial_eventuallyEq (MvPolynomial.X j)] with x hx
    exact (by simp : x j = MvPolynomial.eval (fun l ↦ x l) (MvPolynomial.X j)).trans hx.symm)]
  ext k
  rw [coeff_taylorMvPowerSeries, coordinateDeriv_cutoffOfMvPolynomial_zero]
  have hprod_ne : (∏ l : Fin n, ((k l).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k l))
  rw [← mul_assoc, inv_mul_cancel₀ hprod_ne, one_mul, ← MvPolynomial.coeff_coe,
    MvPolynomial.coe_X]

/-- `taylorMvPowerSeries` of `cutoffOfMvPolynomial P` recovers `P` as a formal power series. -/
@[simp]
theorem taylorMvPowerSeries_cutoffOfMvPolynomial {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    taylorMvPowerSeries (ClassCFun.cutoffOfMvPolynomial P) = (P : MvPowerSeries (Fin n) ℝ) := by
  ext k
  rw [coeff_taylorMvPowerSeries, coordinateDeriv_cutoffOfMvPolynomial_zero]
  have hprod_ne : (∏ j : Fin n, ((k j).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k j))
  rw [← mul_assoc, inv_mul_cancel₀ hprod_ne, one_mul, MvPolynomial.coeff_coe]

/-- `taylorMvPowerSeries` of a polynomial evaluation recovers `(P : MvPowerSeries (Fin n) ℝ)`. -/
@[simp]
theorem taylorMvPowerSeries_mvPolynomial_eval {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    taylorMvPowerSeries (fun x : CoordinateSpace n ↦ MvPolynomial.eval (fun j ↦ x j) P) =
      (P : MvPowerSeries (Fin n) ℝ) := by
  rw [taylorMvPowerSeries_congr (ClassCFun.cutoffOfMvPolynomial_eventuallyEq P).symm,
    taylorMvPowerSeries_cutoffOfMvPolynomial]

/-- `taylorMvPowerSeries` preserves sums of functions smooth at `0`. -/
theorem taylorMvPowerSeries_add {n : ℕ} {f g : CoordinateSpace n → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    taylorMvPowerSeries (fun x ↦ f x + g x) = taylorMvPowerSeries f + taylorMvPowerSeries g := by
  ext k
  obtain ⟨f_ext, hf_ext, hfeq⟩ := exists_contDiff_eventuallyEq k.degree (hf.of_le (by simp))
  obtain ⟨g_ext, hg_ext, hgeq⟩ := exists_contDiff_eventuallyEq k.degree (hg.of_le (by simp))
  have hsum_eq : (fun x ↦ f x + g x) =ᶠ[𝓝 0] (fun x ↦ f_ext x + g_ext x) := by
    filter_upwards [hfeq, hgeq] with x hfx hgx
    rw [hfx, hgx]
  rw [taylorMvPowerSeries_congr hsum_eq, taylorMvPowerSeries_congr hfeq.symm,
    taylorMvPowerSeries_congr hgeq.symm]
  simp only [map_add, coeff_taylorMvPowerSeries]
  have hadd := congrFun (coordinateDeriv_add (wordOfFinsupp k)
    (by simpa [length_wordOfFinsupp] using hf_ext)
    (by simpa [length_wordOfFinsupp] using hg_ext)) 0
  change coordinateDeriv (wordOfFinsupp k) (fun x ↦ f_ext x + g_ext x) 0 = _ at hadd
  rw [hadd, Pi.add_apply, mul_add]

/-- `taylorMvPowerSeries` preserves negation. -/
theorem taylorMvPowerSeries_neg {n : ℕ} (f : CoordinateSpace n → ℝ) :
    taylorMvPowerSeries (fun x ↦ -f x) = -taylorMvPowerSeries f := by
  ext k
  rw [map_neg, coeff_taylorMvPowerSeries, coeff_taylorMvPowerSeries]
  have hneg := congrFun (coordinateDeriv_neg (wordOfFinsupp k) f) 0
  change coordinateDeriv (wordOfFinsupp k) (fun x ↦ -f x) 0 = -coordinateDeriv (wordOfFinsupp k) f 0
    at hneg
  rw [hneg, mul_neg]

/-- `taylorMvPowerSeries` preserves differences of functions smooth at `0`. -/
theorem taylorMvPowerSeries_sub {n : ℕ} {f g : CoordinateSpace n → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    taylorMvPowerSeries (fun x ↦ f x - g x) = taylorMvPowerSeries f - taylorMvPowerSeries g := by
  simp_rw [sub_eq_add_neg]
  rw [taylorMvPowerSeries_add hf hg.neg, taylorMvPowerSeries_neg]

/-- `taylorMvPowerSeries` preserves real scalar multiplication. -/
theorem taylorMvPowerSeries_smul {n : ℕ} (c : ℝ) (f : CoordinateSpace n → ℝ) :
    taylorMvPowerSeries (fun x ↦ c * f x) = c • taylorMvPowerSeries f := by
  ext k
  simp only [coeff_smul, coeff_taylorMvPowerSeries]
  have hsmul := congrFun (coordinateDeriv_const_smul (wordOfFinsupp k) f c) 0
  change coordinateDeriv (wordOfFinsupp k) (fun x ↦ c * f x) 0 =
    c * coordinateDeriv (wordOfFinsupp k) f 0 at hsmul
  rw [hsmul]
  ring

private theorem contDiffAt_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → CoordinateSpace n → ℝ} (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) 0) :
    ContDiffAt ℝ ∞ (fun x ↦ ∑ i ∈ s, f i x) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contDiffAt_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem contDiffAt_finset_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → CoordinateSpace n → ℝ} (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) 0) :
    ContDiffAt ℝ ∞ (fun x ↦ ∏ i ∈ s, f i x) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contDiffAt_const]
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- `taylorMvPowerSeries` preserves finite sums of functions smooth at `0`. -/
theorem taylorMvPowerSeries_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → CoordinateSpace n → ℝ) (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) 0) :
    taylorMvPowerSeries (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, taylorMvPowerSeries (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hf_i : ContDiffAt ℝ ∞ (f i) 0 := hf i (Finset.mem_insert_self i s)
    have hf_s : ∀ j ∈ s, ContDiffAt ℝ ∞ (f j) 0 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_cont : ContDiffAt ℝ ∞ (fun x ↦ ∑ j ∈ s, f j x) 0 := contDiffAt_finset_sum s hf_s
    simp_rw [Finset.sum_insert hi]
    rw [taylorMvPowerSeries_add hf_i hsum_cont, ih hf_s]

private theorem exists_ball_abs_le_of_continuousAt {n : ℕ} {u : CoordinateSpace n → ℝ}
    (hu : ContinuousAt u 0) :
    ∃ r M : ℝ, 0 < r ∧ ∀ x ∈ ball (0 : CoordinateSpace n) r, |u x| ≤ M := by
  obtain ⟨r, hr, hmem⟩ := Metric.mem_nhds_iff.mp
    (hu.preimage_mem_nhds (Metric.ball_mem_nhds (u 0) one_pos))
  refine ⟨r, |u 0| + 1, hr, fun x hx ↦ ?_⟩
  have h1 : |u x - u 0| < 1 := by simpa [Real.dist_eq] using hmem hx
  linarith [abs_sub_abs_le_abs_sub (u x) (u 0)]

/-- `taylorMvPowerSeries` preserves products of functions smooth at `0`. -/
theorem taylorMvPowerSeries_mul {n : ℕ} {f g : CoordinateSpace n → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    taylorMvPowerSeries (fun x ↦ f x * g x) = taylorMvPowerSeries f * taylorMvPowerSeries g := by
  ext k
  set m := k.degree
  set P := (taylorMvPowerSeries f).truncTotal (m + 1)
  set Q := (taylorMvPowerSeries g).truncTotal (m + 1)
  set R : MvPolynomial (Fin n) ℝ :=
    ((P * Q : MvPolynomial (Fin n) ℝ) : MvPowerSeries (Fin n) ℝ).truncTotal (m + 1)
  obtain ⟨C₁, r₁, hr₁, hle₁⟩ := norm_sub_truncTotal_taylorMvPowerSeries_le m (hf.of_le (by simp))
  obtain ⟨C₂, r₂, hr₂, hle₂⟩ := norm_sub_truncTotal_taylorMvPowerSeries_le m (hg.of_le (by simp))
  obtain ⟨C₃, hle₃⟩ := abs_eval_sub_truncTotal_le m (P * Q)
  obtain ⟨r₃, Mf, hr₃, hfbdd⟩ := exists_ball_abs_le_of_continuousAt hf.continuousAt
  obtain ⟨r₄, MQ, hr₄, hQbdd⟩ := exists_ball_abs_le_of_continuousAt
    (ClassCFun.contDiff_mvPolynomial_eval Q).continuous.continuousAt
  set r := min (min r₁ r₂) (min (min r₃ r₄) 1)
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (lt_min (lt_min hr₃ hr₄) one_pos)
  have hR_deg : R.totalDegree ≤ m :=
    Nat.lt_succ_iff.mp (totalDegree_truncTotal_lt _ (Nat.succ_ne_zero m))
  have happrox : ∀ x ∈ ball (0 : CoordinateSpace n) r,
      |f x * g x - MvPolynomial.eval (fun j ↦ x j) R| ≤
        (Mf * C₂ + MQ * C₁ + C₃) * ‖x‖ ^ (m + 1) := by
    intro x hx
    have hx1 : x ∈ ball 0 r₁ :=
      ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx
    have hx2 : x ∈ ball 0 r₂ :=
      ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx
    have hx3 : x ∈ ball 0 r₃ :=
      ball_subset_ball ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) hx
    have hx4 : x ∈ ball 0 r₄ :=
      ball_subset_ball ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) hx
    have hx_one : x ∈ ball 0 1 :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx
    set Px := MvPolynomial.eval (fun j ↦ x j) P
    set Qx := MvPolynomial.eval (fun j ↦ x j) Q
    set Rx := MvPolynomial.eval (fun j ↦ x j) R
    have hsplit : f x * g x - Rx =
        f x * (g x - Qx) + (f x - Px) * Qx + (Px * Qx - Rx) := by ring
    rw [hsplit]
    have h_mul1 : |f x * (g x - Qx)| ≤ Mf * C₂ * ‖x‖ ^ (m + 1) := by
      rw [abs_mul]
      calc |f x| * |g x - Qx|
          ≤ Mf * (C₂ * ‖x‖ ^ (m + 1)) := by
              refine mul_le_mul (hfbdd x hx3) (hle₂ x hx2) (abs_nonneg _) ?_
              exact (abs_nonneg (f x)).trans (hfbdd x hx3)
        _ = Mf * C₂ * ‖x‖ ^ (m + 1) := by ring
    have h_mul2 : |(f x - Px) * Qx| ≤ MQ * C₁ * ‖x‖ ^ (m + 1) := by
      rw [abs_mul, mul_comm |f x - Px|]
      calc |Qx| * |f x - Px|
          ≤ MQ * (C₁ * ‖x‖ ^ (m + 1)) := by
              refine mul_le_mul (hQbdd x hx4) (hle₁ x hx1) (abs_nonneg _) ?_
              exact (abs_nonneg Qx).trans (hQbdd x hx4)
        _ = MQ * C₁ * ‖x‖ ^ (m + 1) := by ring
    have h_rem : |Px * Qx - Rx| ≤ C₃ * ‖x‖ ^ (m + 1) := by
      have hPQx : Px * Qx = MvPolynomial.eval (fun j ↦ x j) (P * Q) := (map_mul _ P Q).symm
      rw [hPQx]
      exact hle₃ x hx_one
    have h_abs : |f x * (g x - Qx) + (f x - Px) * Qx + (Px * Qx - Rx)| ≤
        |f x * (g x - Qx)| + |(f x - Px) * Qx| + |Px * Qx - Rx| :=
      by linarith [abs_add_le (f x * (g x - Qx)) ((f x - Px) * Qx),
        abs_add_le (f x * (g x - Qx) + (f x - Px) * Qx) (Px * Qx - Rx)]
    linarith [h_abs, h_mul1, h_mul2, h_rem]
  have htrunc_eq : (taylorMvPowerSeries (fun x ↦ f x * g x)).truncTotal (m + 1) = R :=
    truncTotal_taylorMvPowerSeries_eq_of_norm_sub_le m
      ((hf.mul hg).of_le (by simp)) R hR_deg hr happrox
  have hk_lt : k.degree < m + 1 := Nat.lt_succ_self m
  calc MvPowerSeries.coeff k (taylorMvPowerSeries (fun x ↦ f x * g x))
      = ((taylorMvPowerSeries (fun x ↦ f x * g x)).truncTotal (m + 1)).coeff k :=
        (coeff_truncTotal _ hk_lt).symm
    _ = R.coeff k := by rw [htrunc_eq]
    _ = ((P * Q : MvPolynomial (Fin n) ℝ) : MvPowerSeries (Fin n) ℝ).coeff k :=
        coeff_truncTotal _ hk_lt
    _ = (P * Q).coeff k := MvPolynomial.coeff_coe _ _
    _ = MvPowerSeries.coeff k (taylorMvPowerSeries f * taylorMvPowerSeries g) :=
        coeff_truncTotal_mul_truncTotal_eq_coeff_mul _ _ hk_lt

/-- `taylorMvPowerSeries` preserves natural powers of functions smooth at `0`. -/
theorem taylorMvPowerSeries_pow {n : ℕ} {f : CoordinateSpace n → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (p : ℕ) :
    taylorMvPowerSeries (fun x ↦ f x ^ p) = taylorMvPowerSeries f ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    simp_rw [pow_succ]
    rw [taylorMvPowerSeries_mul (hf.pow p) hf, ih]

/-- `taylorMvPowerSeries` preserves finite products of functions smooth at `0`. -/
theorem taylorMvPowerSeries_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → CoordinateSpace n → ℝ) (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) 0) :
    taylorMvPowerSeries (fun x ↦ ∏ i ∈ s, f i x) = ∏ i ∈ s, taylorMvPowerSeries (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hf_i : ContDiffAt ℝ ∞ (f i) 0 := hf i (Finset.mem_insert_self i s)
    have hf_s : ∀ j ∈ s, ContDiffAt ℝ ∞ (f j) 0 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hprod_cont : ContDiffAt ℝ ∞ (fun x ↦ ∏ j ∈ s, f j x) 0 := contDiffAt_finset_prod s hf_s
    simp_rw [Finset.prod_insert hi]
    rw [taylorMvPowerSeries_mul hf_i hprod_cont, ih hf_s]

private theorem norm_symm_euclidean_le_sum {n : ℕ} (w : Fin n → ℝ) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm w‖ ≤ ∑ i : Fin n, |w i| := by
  set z := (EuclideanSpace.equiv (Fin n) ℝ).symm w
  have hz : z = ∑ i : Fin n, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    have hsum : (EuclideanSpace.equiv (Fin n) ℝ)
        (∑ i : Fin n, w i • EuclideanSpace.single i (1 : ℝ)) j = w j := by
      rw [map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      change (∑ i : Fin n, w i * EuclideanSpace.single i (1 : ℝ) j) = w j
      simp [PiLp.single_apply]
    exact hsum.symm
  rw [hz]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]

private theorem eval_aeval_mvPolynomial {n : ℕ} (x : Fin n → ℝ) (Q : Fin n → MvPolynomial (Fin n) ℝ)
    (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval Q P) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (Q i)) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- `taylorMvPowerSeries` turns composition `u ∘ v` (when `v 0 = 0`) into formal power series
substitution `MvPowerSeries.subst`. -/
theorem taylorMvPowerSeries_comp {n : ℕ} {u : CoordinateSpace n → ℝ}
    {v : Fin n → CoordinateSpace n → ℝ}
    (hu : ContDiffAt ℝ ∞ u 0) (hv : ∀ i, ContDiffAt ℝ ∞ (v i) 0)
    (hv0 : ∀ i, v i 0 = 0) :
    taylorMvPowerSeries (fun x ↦ u ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ v i x)) =
      MvPowerSeries.subst (fun i ↦ taylorMvPowerSeries (v i)) (taylorMvPowerSeries u) := by
  let V : CoordinateSpace n → CoordinateSpace n :=
    fun x ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ v i x
  have hV_contDiff : ContDiffAt ℝ ∞ V 0 :=
    ((EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contDiffAt).comp 0 (contDiffAt_pi.mpr hv)
  have hV0 : V 0 = 0 := by
    ext i
    simp [V, hv0 i]
  have hV_diff : HasFDerivAt V (fderiv ℝ V 0) 0 :=
    (hV_contDiff.differentiableAt (by simp)).hasFDerivAt
  have hV_bound : ∃ rV MV : ℝ, 0 < rV ∧
      ∀ x ∈ ball (0 : CoordinateSpace n) rV, ‖V x‖ ≤ MV * ‖x‖ := by
    have hbig := hV_diff.isLittleO.bound one_pos
    obtain ⟨rV, hrV, hrV_ball⟩ := Metric.eventually_nhds_iff.mp hbig
    refine ⟨rV, ‖fderiv ℝ V 0‖ + 1, hrV, fun x hx ↦ ?_⟩
    have hx' : ‖V x - V 0 - fderiv ℝ V 0 (x - 0)‖ ≤ 1 * ‖x - 0‖ := hrV_ball (mem_ball.mp hx)
    rw [hV0, sub_zero, sub_zero, one_mul] at hx'
    calc ‖V x‖
        = ‖(V x - fderiv ℝ V 0 x) + fderiv ℝ V 0 x‖ := by simp only [sub_add_cancel]
      _ ≤ ‖V x - fderiv ℝ V 0 x‖ + ‖fderiv ℝ V 0 x‖ := norm_add_le _ _
      _ ≤ ‖x‖ + ‖fderiv ℝ V 0‖ * ‖x‖ := add_le_add hx' ((fderiv ℝ V 0).le_opNorm x)
      _ = (‖fderiv ℝ V 0‖ + 1) * ‖x‖ := by ring
  obtain ⟨rV, MV, hrV, hV_le⟩ := hV_bound
  ext k
  set m := k.degree
  set P := (taylorMvPowerSeries u).truncTotal (m + 1)
  set Q : Fin n → MvPolynomial (Fin n) ℝ := fun i ↦ (taylorMvPowerSeries (v i)).truncTotal (m + 1)
  set S : MvPolynomial (Fin n) ℝ := MvPolynomial.aeval Q P
  set R : MvPolynomial (Fin n) ℝ := (S : MvPowerSeries (Fin n) ℝ).truncTotal (m + 1)
  have hR_deg : R.totalDegree ≤ m :=
    Nat.lt_succ_iff.mp (totalDegree_truncTotal_lt _ (Nat.succ_ne_zero m))
  obtain ⟨Cu, ru, hru, hle_u⟩ := norm_sub_truncTotal_taylorMvPowerSeries_le m (hu.of_le (by simp))
  have hv_approx : ∀ i : Fin n, ∃ C r : ℝ, 0 < r ∧ ∀ x ∈ ball (0 : CoordinateSpace n) r,
      |v i x - MvPolynomial.eval (fun j ↦ x j) (Q i)| ≤ C * ‖x‖ ^ (m + 1) :=
    fun i ↦ norm_sub_truncTotal_taylorMvPowerSeries_le m ((hv i).of_le (by simp))
  choose Cv rv hrv hle_v using hv_approx
  obtain ⟨CS, hle_S⟩ := abs_eval_sub_truncTotal_le m S
  set P_fun : CoordinateSpace n → ℝ := fun y ↦ MvPolynomial.eval (fun i ↦ y i) P
  have hP_smooth : ContDiff ℝ ∞ P_fun := ClassCFun.contDiff_mvPolynomial_eval P
  obtain ⟨LP, hLP⟩ := (isCompact_closedBall (0 : CoordinateSpace n) 1).exists_bound_of_continuousOn
    (hP_smooth.continuous_fderiv (by simp)).continuousOn
  have hP_lip : ∀ y₁ ∈ closedBall (0 : CoordinateSpace n) 1,
      ∀ y₂ ∈ closedBall (0 : CoordinateSpace n) 1, |P_fun y₁ - P_fun y₂| ≤ LP * ‖y₁ - y₂‖ := by
    intro y₁ hy₁ y₂ hy₂
    have h := (convex_closedBall (0 : CoordinateSpace n) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hP_smooth.differentiable (by simp) z)) (fun z hz ↦ hLP z hz) hy₂ hy₁
    simpa [Real.norm_eq_abs] using h
  let Q_vec : CoordinateSpace n → CoordinateSpace n :=
    fun x ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ MvPolynomial.eval (fun j ↦ x j) (Q i)
  have hQ0 : Q_vec 0 = 0 := by
    ext i
    have hQi0 : MvPolynomial.eval (fun _ : Fin n ↦ (0 : ℝ)) (Q i) = 0 := by
      have hev := DFunLike.congr_fun MvPolynomial.eval_zero' (Q i)
      rw [hev, MvPolynomial.constantCoeff_eq,
        coeff_truncTotal _ (Nat.zero_lt_succ m), MvPowerSeries.coeff_zero_eq_constantCoeff,
        constantCoeff_taylorMvPowerSeries, hv0 i]
    simpa [Q_vec] using hQi0
  have hQ_cont : Continuous Q_vec :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ (ClassCFun.contDiff_mvPolynomial_eval (Q i)).continuous)
  have hV_ball_1 : ∀ᶠ x in 𝓝 (0 : CoordinateSpace n), V x ∈ closedBall (0 : CoordinateSpace n) 1 :=
    (hV_contDiff.continuousAt).preimage_mem_nhds (by rw [hV0]; exact closedBall_mem_nhds 0 one_pos)
  have hQ_ball_1 : ∀ᶠ x in 𝓝 (0 : CoordinateSpace n),
      Q_vec x ∈ closedBall (0 : CoordinateSpace n) 1 :=
    hQ_cont.continuousAt.preimage_mem_nhds (by rw [hQ0]; exact closedBall_mem_nhds 0 one_pos)
  have hV_ball_u : ∀ᶠ x in 𝓝 (0 : CoordinateSpace n), V x ∈ ball (0 : CoordinateSpace n) ru :=
    (hV_contDiff.continuousAt).preimage_mem_nhds (by rw [hV0]; exact ball_mem_nhds 0 hru)
  have hv_balls : ∀ᶠ x in 𝓝 (0 : CoordinateSpace n),
      ∀ i : Fin n, x ∈ ball (0 : CoordinateSpace n) (rv i) :=
    Filter.eventually_all.mpr fun i ↦ ball_mem_nhds 0 (hrv i)
  have h_nhds : ∀ᶠ x in 𝓝 (0 : CoordinateSpace n),
      x ∈ ball (0 : CoordinateSpace n) rV ∧ x ∈ ball (0 : CoordinateSpace n) 1 ∧
      V x ∈ closedBall (0 : CoordinateSpace n) 1 ∧
      Q_vec x ∈ closedBall (0 : CoordinateSpace n) 1 ∧
      V x ∈ ball (0 : CoordinateSpace n) ru ∧
      ∀ i : Fin n, x ∈ ball (0 : CoordinateSpace n) (rv i) :=
    Filter.inter_mem (ball_mem_nhds 0 hrV) (Filter.inter_mem (ball_mem_nhds 0 one_pos)
      (Filter.inter_mem hV_ball_1 (Filter.inter_mem hQ_ball_1
        (Filter.inter_mem hV_ball_u hv_balls))))
  obtain ⟨r_fin, hr_fin, hr_fin_ball⟩ := Metric.eventually_nhds_iff.mp h_nhds
  have happrox : ∀ x ∈ ball (0 : CoordinateSpace n) r_fin,
      |u (V x) - MvPolynomial.eval (fun j ↦ x j) R| ≤
        (|Cu| * (max MV 0) ^ (m + 1) + max LP 0 * (∑ i : Fin n, Cv i) + CS) * ‖x‖ ^ (m + 1) := by
    intro x hx
    obtain ⟨hxV, hx1, hVx_cb, hQx_cb, hVx_u, hxv⟩ := hr_fin_ball (mem_ball.mp hx)
    have h1 : |u (V x) - P_fun (V x)| ≤ |Cu| * (max MV 0) ^ (m + 1) * ‖x‖ ^ (m + 1) := by
      have hu_ev := hle_u (V x) hVx_u
      have hVx_norm : ‖V x‖ ≤ max MV 0 * ‖x‖ :=
        (hV_le x hxV).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      calc |u (V x) - P_fun (V x)|
          ≤ Cu * ‖V x‖ ^ (m + 1) := hu_ev
        _ ≤ |Cu| * ‖V x‖ ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (le_abs_self Cu) (pow_nonneg (norm_nonneg _) _)
        _ ≤ |Cu| * (max MV 0 * ‖x‖) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hVx_norm _) (abs_nonneg _)
        _ = |Cu| * (max MV 0) ^ (m + 1) * ‖x‖ ^ (m + 1) := by rw [mul_pow]; ring
    have h2 : |P_fun (V x) - P_fun (Q_vec x)| ≤ max LP 0 * (∑ i : Fin n, Cv i) * ‖x‖ ^ (m + 1) := by
      have hPQ_diff : |P_fun (V x) - P_fun (Q_vec x)| ≤ LP * ‖V x - Q_vec x‖ :=
        hP_lip (V x) hVx_cb (Q_vec x) hQx_cb
      have hVQ_norm : ‖V x - Q_vec x‖ ≤
          ∑ i : Fin n, |v i x - MvPolynomial.eval (fun j ↦ x j) (Q i)| := by
        have hdiff_eq : V x - Q_vec x = (EuclideanSpace.equiv (Fin n) ℝ).symm
            fun i ↦ v i x - MvPolynomial.eval (fun j ↦ x j) (Q i) := by
          ext i
          simp [V, Q_vec]
        rw [hdiff_eq]
        exact norm_symm_euclidean_le_sum _
      have hsum_v : (∑ i : Fin n, |v i x - MvPolynomial.eval (fun j ↦ x j) (Q i)|) ≤
          (∑ i : Fin n, Cv i) * ‖x‖ ^ (m + 1) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦ hle_v i x (hxv i)
      calc |P_fun (V x) - P_fun (Q_vec x)|
          ≤ LP * ‖V x - Q_vec x‖ := hPQ_diff
        _ ≤ max LP 0 * ‖V x - Q_vec x‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ ≤ max LP 0 * ∑ i : Fin n, |v i x - MvPolynomial.eval (fun j ↦ x j) (Q i)| :=
            mul_le_mul_of_nonneg_left hVQ_norm (le_max_right _ _)
        _ ≤ max LP 0 * ((∑ i : Fin n, Cv i) * ‖x‖ ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left hsum_v (le_max_right _ _)
        _ = max LP 0 * (∑ i : Fin n, Cv i) * ‖x‖ ^ (m + 1) := by ring
    have hPQ_eq : P_fun (Q_vec x) = MvPolynomial.eval (fun j ↦ x j) S := by
      dsimp [P_fun, Q_vec, S]
      rw [eval_aeval_mvPolynomial]
      simp
    have h3 : |P_fun (Q_vec x) - MvPolynomial.eval (fun j ↦ x j) R| ≤ CS * ‖x‖ ^ (m + 1) := by
      rw [hPQ_eq]
      exact hle_S x hx1
    calc |u (V x) - MvPolynomial.eval (fun j ↦ x j) R|
        = |(u (V x) - P_fun (V x)) + (P_fun (V x) - P_fun (Q_vec x)) +
            (P_fun (Q_vec x) - MvPolynomial.eval (fun j ↦ x j) R)| := by ring_nf
      _ ≤ |u (V x) - P_fun (V x)| + |P_fun (V x) - P_fun (Q_vec x)| +
            |P_fun (Q_vec x) - MvPolynomial.eval (fun j ↦ x j) R| := by
          linarith [abs_add_le (u (V x) - P_fun (V x)) (P_fun (V x) - P_fun (Q_vec x)),
            abs_add_le ((u (V x) - P_fun (V x)) + (P_fun (V x) - P_fun (Q_vec x)))
              (P_fun (Q_vec x) - MvPolynomial.eval (fun j ↦ x j) R)]
      _ ≤ _ := by
          linarith
  have huV_cont : ContDiffAt ℝ ∞ (fun x ↦ u (V x)) 0 := by
    have h0 : ContDiffAt ℝ ∞ u (V 0) := by rw [hV0]; exact hu
    exact h0.comp 0 hV_contDiff
  have htrunc_eq : (taylorMvPowerSeries (fun x ↦ u (V x))).truncTotal (m + 1) = R :=
    truncTotal_taylorMvPowerSeries_eq_of_norm_sub_le m
      (huV_cont.of_le (by simp)) R hR_deg hr_fin happrox
  have hk_lt : k.degree < m + 1 := Nat.lt_succ_self m
  have hsubst_trunc :
      ((taylorMvPowerSeries u).subst (fun i ↦ taylorMvPowerSeries (v i))).truncTotal (m + 1) =
        R := by
    rw [MvPowerSeries.truncTotal_subst (fun i ↦ by rw [constantCoeff_taylorMvPowerSeries, hv0 i])]
    congr 1
    exact MvPowerSeries.subst_coe_eq_coe_aeval P Q
  calc MvPowerSeries.coeff k (taylorMvPowerSeries (fun x ↦ u (V x)))
      = ((taylorMvPowerSeries (fun x ↦ u (V x))).truncTotal (m + 1)).coeff k :=
        (coeff_truncTotal _ hk_lt).symm
    _ = R.coeff k := by rw [htrunc_eq]
    _ = (((taylorMvPowerSeries u).subst (fun i ↦ taylorMvPowerSeries (v i))).truncTotal
          (m + 1)).coeff k := by rw [hsubst_trunc]
    _ = MvPowerSeries.coeff k ((taylorMvPowerSeries u).subst fun i ↦ taylorMvPowerSeries (v i)) :=
        coeff_truncTotal _ hk_lt

/-- `taylorMvPowerSeries` sends partial derivatives `coordinateDeriv [j] h` to `pderiv j`. -/
theorem taylorMvPowerSeries_pderiv {n : ℕ} (j : Fin n) {h : CoordinateSpace n → ℝ}
    (hh : ContDiffAt ℝ ∞ h 0) :
    taylorMvPowerSeries (coordinateDeriv [j] h) =
      MvPowerSeries.pderiv j (taylorMvPowerSeries h) := by
  ext k
  rw [MvPowerSeries.coeff_pderiv, coeff_taylorMvPowerSeries, coeff_taylorMvPowerSeries]
  have hperm : (wordOfFinsupp (k + Finsupp.single j 1)).Perm (wordOfFinsupp k ++ [j]) := by
    rw [List.perm_iff_count]
    intro l
    rw [List.count_append, count_wordOfFinsupp, count_wordOfFinsupp, Finsupp.add_apply,
      Finsupp.single_apply, List.count_singleton]
    by_cases hjl : j = l
    · subst hjl; simp
    · simp [hjl]
  have hlen : (wordOfFinsupp (k + Finsupp.single j 1)).length ≤ (∞ : ℕ∞ω) := by simp
  have hderiv : coordinateDeriv (wordOfFinsupp (k + Finsupp.single j 1)) h 0 =
      coordinateDeriv (wordOfFinsupp k) (coordinateDeriv [j] h) 0 := by
    rw [coordinateDeriv_perm_eq_zero hperm (hh.of_le hlen), coordinateDeriv_append]
  rw [hderiv]
  have hfac_prod : (∏ l : Fin n, (((k + Finsupp.single j 1 : Fin n →₀ ℕ) l).factorial : ℝ)) =
      ((k j + 1 : ℕ) : ℝ) * ∏ l : Fin n, ((k l).factorial : ℝ) := by
    have hsplit1 := (Finset.mul_prod_erase Finset.univ
      (fun l : Fin n ↦ (((k + Finsupp.single j 1 : Fin n →₀ ℕ) l).factorial : ℝ))
      (Finset.mem_univ j)).symm
    have hsplit2 := (Finset.mul_prod_erase Finset.univ
      (fun l : Fin n ↦ ((k l).factorial : ℝ)) (Finset.mem_univ j)).symm
    rw [hsplit1, hsplit2]
    have hhead : (((k + Finsupp.single j 1 : Fin n →₀ ℕ) j).factorial : ℝ) =
        ((k j + 1 : ℕ) : ℝ) * ((k j).factorial : ℝ) := by
      simp [Nat.factorial_succ]
    have htail :
        (∏ l ∈ Finset.univ.erase j,
          (((k + Finsupp.single j 1 : Fin n →₀ ℕ) l).factorial : ℝ)) =
        ∏ l ∈ Finset.univ.erase j, ((k l).factorial : ℝ) := by
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hlj : j ≠ l := (Finset.mem_erase.mp hl).1.symm
      simp [hlj]
    rw [hhead, htail, mul_assoc]
  rw [hfac_prod]
  have h1 : ((k j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have h2 : (∏ l : Fin n, ((k l).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp [h1, h2]

/-- `taylorMvPowerSeries` commutes with `Matrix.det` entrywise for matrices smooth at `0`. -/
theorem taylorMvPowerSeries_det {n : ℕ} (A : Fin n → Fin n → CoordinateSpace n → ℝ)
    (hA : ∀ i j, ContDiffAt ℝ ∞ (A i j) 0) :
    taylorMvPowerSeries (fun x ↦ (Matrix.of fun i j ↦ A i j x).det) =
      (Matrix.of fun i j ↦ taylorMvPowerSeries (A i j)).det := by
  classical
  have hdet_fn : (fun x : CoordinateSpace n ↦ (Matrix.of fun i j ↦ A i j x).det) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, A (σ i) i x := by
    ext x
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp
  rw [hdet_fn, Matrix.det_apply']
  rw [taylorMvPowerSeries_sum Finset.univ _ fun σ _ ↦
    contDiffAt_const.mul (contDiffAt_finset_prod Finset.univ fun i _ ↦ hA (σ i) i)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [taylorMvPowerSeries_smul,
    taylorMvPowerSeries_prod Finset.univ _ fun i _ ↦ hA (σ i) i,
    Int.cast_smul_eq_zsmul, zsmul_eq_mul]
  rfl

/-- `taylorMvPowerSeries` turns quotients `u / v` (with `v 0 ≠ 0`) into
`taylorMvPowerSeries u * Ring.inverse (taylorMvPowerSeries v)`. -/
theorem taylorMvPowerSeries_div {n : ℕ} {u v : CoordinateSpace n → ℝ}
    (hu : ContDiffAt ℝ ∞ u 0) (hv : ContDiffAt ℝ ∞ v 0) (hv0 : v 0 ≠ 0) :
    taylorMvPowerSeries (fun x ↦ u x / v x) =
      taylorMvPowerSeries u * Ring.inverse (taylorMvPowerSeries v) := by
  have hunit : IsUnit (taylorMvPowerSeries v) :=
    MvPowerSeries.isUnit_iff_constantCoeff.mpr
      (by rw [constantCoeff_taylorMvPowerSeries]; exact isUnit_iff_ne_zero.mpr hv0)
  have hv_ne : ∀ᶠ x in 𝓝 (0 : CoordinateSpace n), v x ≠ 0 :=
    hv.continuousAt.ne_iff_eventually_ne continuousAt_const |>.mp hv0
  have hmul_eq : (fun x ↦ (u x / v x) * v x) =ᶠ[𝓝 0] u := by
    filter_upwards [hv_ne] with x hx
    exact div_mul_cancel₀ (u x) hx
  have hdiv_cont : ContDiffAt ℝ ∞ (fun x ↦ u x / v x) 0 := hu.div hv hv0
  have hmul_ps : taylorMvPowerSeries (fun x ↦ u x / v x) * taylorMvPowerSeries v =
      taylorMvPowerSeries u := by
    rw [← taylorMvPowerSeries_mul hdiv_cont hv, taylorMvPowerSeries_congr hmul_eq]
  calc taylorMvPowerSeries (fun x ↦ u x / v x)
      = taylorMvPowerSeries (fun x ↦ u x / v x) *
          (taylorMvPowerSeries v * Ring.inverse (taylorMvPowerSeries v)) := by
        rw [Ring.mul_inverse_cancel _ hunit, mul_one]
    _ = (taylorMvPowerSeries (fun x ↦ u x / v x) * taylorMvPowerSeries v) *
          Ring.inverse (taylorMvPowerSeries v) := by rw [mul_assoc]
    _ = taylorMvPowerSeries u * Ring.inverse (taylorMvPowerSeries v) := by rw [hmul_ps]

end HomomorphismLaws

end Papers.arxiv_2311_05654
