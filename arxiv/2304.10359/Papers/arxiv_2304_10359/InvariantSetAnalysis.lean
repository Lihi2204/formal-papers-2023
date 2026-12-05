module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yankai Lin, Michelle S. Chong, Carlos
   Murguia, "Secondary Controller Design for the Safety of Nonlinear Systems via Sum-of-Squares
   Programming", arXiv:2304.10359 (v1), https://arxiv.org/abs/2304.10359v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2304_10359.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Invariant Set Based Safety Analysis via Sum-of-Squares Programming

Formalization of Section IV of Yankai Lin, Michelle S. Chong, and Carlos
Murguia, *Secondary Controller Design for the Safety of Nonlinear Systems via Sum-of-Squares
Programming* (`arXiv:2304.10359v1`), under standard Lean axioms:

1. **Proposition 1 (`\label{Prop1}`, Eq. `(12)`)**: 1D polynomial and 2D non-degenerate-gradient
   counterexamples to non-strict boundary decrease `∂V/∂x · f(x, a) ≤ 0` on `{V = 1}`, and two
   repaired invariance theorems (`invariant_sublevelOne_of_strict_boundary_deriv` and
   `invariant_polySublevelOne_of_gronwall_margin`).
2. **Theorem 1 (`\label{T1}`, Eq. `(13)`)**: `IsPrimarySafetySOSCert` and
   `primary_safety_of_sosCert` certifying `R_a ⊆ S` and `IsSafeDrivenSystem` for `E_u = 0`.
3. **Ellipsoid volume and Corollary 1 (`\label{C1}`, Eq. `(14)`)**: exact Lebesgue volume of
   `ellipsoidSet P` (`P ≻ 0`), monotone correspondence with `-log det(P)`, counterexample to
   the printed sign in Eq. `(14)`, and repaired Corollary 1 (`repaired_cor1_safety_and_volume`,
   `repaired_cor1_minimal_volume`).
4. **Slack-relaxed feasibility (`\label{sosT1-mod}`, Eq. `(15)`), alternating search, and
   Remarks 3–4**: `IsSlackPrimarySOSCert`, safety recovery for `ε ≤ 0`, block convexity,
   alternating search monotonicity, a non-convergent alternating search witness
   (`alternating_search_nonconvergent_witness`), and warm-start extension to repaired `(14)`.
5. **Non-vacuity witness**: explicit 2-state cubic polynomial system certified by
   `P = diag(1, 1/2)`.

## Main declarations

- `Papers.arxiv_2304_10359.counterexample_prop1_polynomial_1d`,
  `Papers.arxiv_2304_10359.counterexample_prop1_nondegenerate_grad_2d`,
  `Papers.arxiv_2304_10359.invariant_sublevelOne_of_strict_boundary_deriv`,
  `Papers.arxiv_2304_10359.invariant_polySublevelOne_of_gronwall_margin`.
- `Papers.arxiv_2304_10359.IsPrimarySafetySOSCert`,
  `Papers.arxiv_2304_10359.reachableSet_subset_polySuperlevelSet_of_sosCert`,
  `Papers.arxiv_2304_10359.primary_safety_of_sosCert`.
- `Papers.arxiv_2304_10359.volume_ellipsoidSet`,
  `Papers.arxiv_2304_10359.volume_ellipsoidSet_le_iff_neg_log_det_le`,
  `Papers.arxiv_2304_10359.counterexample_cor1_printed_constraint`,
  `Papers.arxiv_2304_10359.IsEllipsoidSafetySOSCert`,
  `Papers.arxiv_2304_10359.repaired_cor1_safety_and_volume`,
  `Papers.arxiv_2304_10359.repaired_cor1_minimal_volume`,
  `Papers.arxiv_2304_10359.primary_ellipsoid_safety_of_sosCert`.
- `Papers.arxiv_2304_10359.IsSlackPrimarySOSCert`,
  `Papers.arxiv_2304_10359.convex_slackMultiplierFeasibleSet`,
  `Papers.arxiv_2304_10359.convex_slackLyapunovFeasibleSet`,
  `Papers.arxiv_2304_10359.alternating_search_step_monotone`,
  `Papers.arxiv_2304_10359.alternating_search_sequence_antitone`,
  `Papers.arxiv_2304_10359.alternating_search_nonconvergent_witness`.
- `Papers.arxiv_2304_10359.witness_isEllipsoidSafetySOSCert`.

## Source correspondence

Corresponds to `arXiv:2304.10359v1` (`root.tex`, Section IV,
lines 206–299): Proposition 1 (`\label{Prop1}`, Eq. `(12)`), Theorem 1 (`\label{T1}`, Eq. `(13)`),
Corollary 1 (`\label{C1}`, Eq. `(14)`), Eq. `(15)`, alternating search,
Remark 3, and Remark 4.

## Formalization Notes

1. **Proposition 1 (`\label{Prop1}`, Eq. `(12)`)**: Non-strict `∂V/∂x · f(x, a) ≤ 0` on `{V = 1}`
   does not imply forward invariance. Repaired via strict boundary decrease (`< 0` on `{V = 1}`)
   and via the global Grönwall margin `L_f V(x, a) ≤ -λ₃(x, a)(V(x) - 1)`.
2. **Corollary 1 (`\label{C1}`, Eq. `(14)`)**: Printed `xᵀ P x - λ₅(1 - V(x)) ∈ Σ[x]` has
   reversed sign; repaired to `(1 - xᵀ P x) - λ₅(1 - V(x)) ∈ Σ[x]`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2304_10359

/-! ### Proposition 1: Counterexamples and repaired invariance theorems -/

section PropositionOne

/-- **Erratum counterexample 1 to printed Proposition 1**: in `n = 1`, for
`f(x, a) = 1` and `V(x) = (x₀ - 1)³ + 1`, `{0} ⊆ {V ≤ 1}` and `∂V/∂x · f(x, a) = 0 ≤ 0` whenever
`V(x) = 1`, yet `φ(t) = t` leaves `{V ≤ 1}` at `t = 2` (`V(2) = 2 > 1`). -/
theorem counterexample_prop1_polynomial_1d :
    let Vpoly : MvPolynomial (Fin 1) ℝ := (MvPolynomial.X 0 - 1) ^ 3 + 1
    let fPoly : Fin 1 → MvPolynomial (Fin 1 ⊕ Fin 1) ℝ := fun _ ↦ 1
    let TSet : Set (Fin 1 → ℝ) := {0}
    TSet ⊆ polySublevelOne Vpoly ∧
      (∀ (x : Fin 1 → ℝ) (a : Fin 1 → ℝ), MvPolynomial.eval x Vpoly = 1 →
        evalStateAttack x a (polyLieDeriv Vpoly fPoly) ≤ 0) ∧
      ¬ (reachableSet (evalPolyField fPoly) TSet Set.univ ⊆ polySublevelOne Vpoly) := by
  intro Vpoly fPoly TSet
  have hevalV : ∀ x : Fin 1 → ℝ, MvPolynomial.eval x Vpoly = (x 0 - 1) ^ 3 + 1 :=
    fun x ↦ by simp [Vpoly]
  have hpderiv : MvPolynomial.pderiv (0 : Fin 1) Vpoly = 3 * (MvPolynomial.X 0 - 1) ^ 2 := by
    simp only [Vpoly, map_add, MvPolynomial.pderiv_one, add_zero, MvPolynomial.pderiv_pow,
      Nat.cast_ofNat, Nat.add_one_sub_one, map_sub, MvPolynomial.pderiv_X_self, sub_zero, mul_one]
  refine ⟨fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; simp [Vpoly]; norm_num,
    fun x a hxV ↦ ?_, ?_⟩
  · rw [hevalV] at hxV
    have hx0 : x 0 = 1 := by
      have hzero : x 0 - 1 = 0 := (pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (by linarith)
      linarith
    simp [evalStateAttack_polyLieDeriv, hpderiv, hx0]
  · intro hsub
    have hadm : IsAdmissibleDrivenTrajectory (evalPolyField fPoly) TSet Set.univ
        (fun t _ ↦ t) (fun _ ↦ 0) := by
      refine ⟨Set.mem_singleton 0, fun _ _ ↦ Set.mem_univ _, fun _ _ ↦ ?_, fun t _ ↦ ?_⟩
      · exact (Bornology.isBounded_singleton (x := (0 : Fin 1 → ℝ))).subset
          (fun _ hy ↦ by obtain ⟨_, _, rfl⟩ := hy; rfl)
      · rw [hasDerivWithinAt_pi]
        intro i; fin_cases i
        have hf1 : ∀ j, evalPolyField fPoly (fun _ ↦ t) 0 j = 1 := fun _ ↦ by simp [fPoly]
        rw [hf1]
        exact hasDerivWithinAt_id t (Set.Ici 0)
    have hv2 := hsub ⟨fun t _ ↦ t, fun _ ↦ 0, hadm, 2, by norm_num, rfl⟩
    rw [mem_polySublevelOne_iff, hevalV] at hv2
    norm_num at hv2

/-- **Erratum counterexample 2 to printed Proposition 1**: in `n = 2`, for
continuous `f(x, a) = (0, √|x₁|)` and `V(x) = 1 + x₁` with non-vanishing gradient `∇V = (0, 1)`,
`∂V/∂x · f(x, a) = 0 ≤ 0` on `{V = 1}`, yet `φ(t) = (0, t² / 4)` leaves `{V ≤ 1}` at `t = 2`. -/
theorem counterexample_prop1_nondegenerate_grad_2d :
    let V : (Fin 2 → ℝ) → ℝ := fun x ↦ 1 + x 1
    let F : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun x _ ↦ ![0, Real.sqrt |x 1|]
    let TSet : Set (Fin 2 → ℝ) := {0}
    Continuous (fun xa : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ F xa.1 xa.2) ∧
      TSet ⊆ {x | V x ≤ 1} ∧
      (∀ (x : Fin 2 → ℝ) (a : Fin 1 → ℝ), V x = 1 →
        dotProduct (![0, 1] : Fin 2 → ℝ) (F x a) ≤ 0) ∧
      ¬ (reachableSet F TSet Set.univ ⊆ {x | V x ≤ 1}) := by
  intro V F TSet
  refine ⟨continuous_pi fun i ↦ ?_, fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; simp [V],
    fun x a hxV ↦ ?_, fun hsub ↦ ?_⟩
  · fin_cases i
    · exact continuous_const
    · exact Real.continuous_sqrt.comp
        (continuous_abs.comp ((continuous_apply 1).comp continuous_fst))
  · have hx1 : x 1 = 0 := by dsimp [V] at hxV; linarith
    simp [F, dotProduct, Fin.sum_univ_two, hx1]
  · let φ : ℝ → Fin 2 → ℝ := fun t ↦ ![0, t ^ 2 / 4]
    have hadm : IsAdmissibleDrivenTrajectory F TSet Set.univ φ (fun _ ↦ 0) := by
      refine ⟨?_, fun _ _ ↦ Set.mem_univ _, fun _ _ ↦ ?_, fun t ht ↦ ?_⟩
      · ext i; fin_cases i <;> simp [φ]
      · exact (Bornology.isBounded_singleton (x := (0 : Fin 1 → ℝ))).subset
          (fun _ hy ↦ by obtain ⟨_, _, rfl⟩ := hy; rfl)
      · rw [hasDerivWithinAt_pi]
        intro i; fin_cases i
        · simpa [φ, F] using hasDerivWithinAt_const t (Set.Ici 0) (0 : ℝ)
        · have hderiv : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / 4) ((2 * t ^ (2 - 1)) / 4) t :=
            (hasDerivAt_pow 2 t).div_const 4
          have hval : F (φ t) 0 1 = (2 * t ^ (2 - 1)) / 4 := by
            have habs : |(t ^ 2 / 4 : ℝ)| = (t / 2) ^ 2 := by
              rw [abs_of_nonneg (by positivity)]; ring
            simp only [F, φ, Matrix.cons_val_one, Matrix.cons_val_zero, habs,
              Real.sqrt_sq (by positivity : 0 ≤ t / 2)]
            ring
          have hφ1 : (fun τ ↦ φ τ 1) = fun τ : ℝ ↦ τ ^ 2 / 4 := rfl
          simpa [hφ1, hval] using hderiv.hasDerivWithinAt
    have hv2 : V (φ 2) ≤ 1 := hsub ⟨φ, fun _ ↦ 0, hadm, 2, by norm_num, rfl⟩
    dsimp [V, φ] at hv2; norm_num at hv2

/-- **Repaired Proposition 1A (Strict boundary decrease)**: if `V` is continuous and along every
admissible trajectory `(φ, a)` from `TSet ⊆ {V ≤ 1}`, `t ↦ V(φ(t))` has within-domain derivative
`dV(t)` on `[0, ∞)` with `dV(t) < 0` whenever `V(φ(t)) = 1`, then `reachableSet ⊆ {V ≤ 1}`. -/
theorem invariant_sublevelOne_of_strict_boundary_deriv {n m : ℕ}
    (F : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (TSet : Set (Fin n → ℝ)) (ARel : Set ((Fin n → ℝ) × (Fin m → ℝ)))
    (V : (Fin n → ℝ) → ℝ) (hV_cont : Continuous V) (hT : TSet ⊆ {x | V x ≤ 1})
    (hstrict : ∀ φ a, IsAdmissibleDrivenTrajectory F TSet ARel φ a →
      ∃ dV : ℝ → ℝ,
        (∀ t, 0 ≤ t → HasDerivWithinAt (fun τ ↦ V (φ τ)) (dV t) (Set.Ici 0) t) ∧
        (∀ t, 0 ≤ t → V (φ t) = 1 → dV t < 0)) :
    reachableSet F TSet ARel ⊆ {x | V x ≤ 1} := by
  rintro y ⟨φ, a, hadm, T, hT0, rfl⟩
  by_contra hnot
  rw [Set.mem_ofPred_eq, not_le] at hnot
  have hg_cont : ContinuousOn (fun t ↦ V (φ t)) (Set.Ici 0) :=
    hV_cont.comp_continuousOn fun t ht ↦ (hadm.2.2.2 t ht).continuousWithinAt
  let S : Set ℝ := {s ∈ Set.Icc 0 T | V (φ s) ≤ 1}
  have hS_closed : IsClosed S :=
    (hg_cont.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed fun _ hs ↦ hs.1
  obtain ⟨ht_mem, hVt_le⟩ := hS_compact.sSup_mem ⟨0, ⟨le_rfl, hT0⟩, hT hadm.1⟩
  set tStar : ℝ := sSup S
  have ht_lt_T : tStar < T := lt_of_le_of_ne ht_mem.2 fun hEq ↦ by linarith [hEq ▸ hVt_le]
  have hVt_eq : V (φ tStar) = 1 := by
    refine le_antisymm hVt_le (le_of_not_gt fun hlt ↦ ?_)
    have hnhds_le : nhdsWithin tStar (Set.Ioi tStar) ≤ nhdsWithin tStar (Set.Ici 0) :=
      nhdsWithin_mono tStar fun s hs ↦ le_trans ht_mem.1 (le_of_lt hs)
    have hev1 : ∀ᶠ z in nhdsWithin tStar (Set.Ioi tStar), V (φ z) < 1 :=
      hnhds_le ((hg_cont tStar ht_mem.1).eventually (Iio_mem_nhds hlt))
    obtain ⟨z, hz_lt, hz_oo⟩ := (hev1.and (Ioo_mem_nhdsGT ht_lt_T)).exists
    have hzS : z ∈ S := ⟨⟨le_trans ht_mem.1 (le_of_lt hz_oo.1), le_of_lt hz_oo.2⟩, le_of_lt hz_lt⟩
    exact not_lt_of_ge (le_csSup hS_compact.bddAbove hzS) hz_oo.1
  obtain ⟨dV, hdV_deriv, hdV_neg⟩ := hstrict φ a hadm
  have hdV_Ici : HasDerivWithinAt (fun τ ↦ V (φ τ)) (dV tStar) (Set.Ici tStar) tStar :=
    (hdV_deriv tStar ht_mem.1).mono fun s hs ↦ le_trans ht_mem.1 hs
  have hfreq : ∃ᶠ z in nhdsWithin tStar (Set.Ioi tStar), slope (fun τ ↦ V (φ τ)) tStar z < 0 :=
    hdV_Ici.liminf_right_slope_le (hdV_neg tStar ht_mem.1 hVt_eq)
  obtain ⟨z, hslope, hz_oo⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT ht_lt_T)).exists
  rw [slope_def_field, hVt_eq] at hslope
  have hVz_lt : V (φ z) - 1 < 0 := (div_neg_iff.mp hslope).resolve_left
    (fun h ↦ not_lt_of_gt (sub_pos.mpr hz_oo.1) h.2) |>.1
  have hzS : z ∈ S := ⟨⟨le_trans ht_mem.1 (le_of_lt hz_oo.1), le_of_lt hz_oo.2⟩, by linarith⟩
  exact not_lt_of_ge (le_csSup hS_compact.bddAbove hzS) hz_oo.1

/-- **Repaired Proposition 1B (S-procedure / Grönwall margin invariance)**: if
`TSet ⊆ polySublevelOne V` and `L_f V(x, a) ≤ -lam3(x, a) · (V(x) - 1)` for all
`(x, a) ∈ polyAttackRelation A`, then
`reachableSet (evalPolyField fPoly) TSet (polyAttackRelation A) ⊆ polySublevelOne V`. -/
theorem invariant_polySublevelOne_of_gronwall_margin {n m : ℕ}
    (V : MvPolynomial (Fin n) ℝ) (fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (A lam3 : MvPolynomial (Fin n ⊕ Fin m) ℝ) (TSet : Set (Fin n → ℝ))
    (hT : TSet ⊆ polySublevelOne V)
    (hmargin : ∀ x a, (x, a) ∈ polyAttackRelation A →
      evalStateAttack x a (polyLieDeriv V fPoly) ≤
        -evalStateAttack x a lam3 * (MvPolynomial.eval x V - 1)) :
    reachableSet (evalPolyField fPoly) TSet (polyAttackRelation A) ⊆ polySublevelOne V := by
  rintro y ⟨φ, a, hadm, T, hT0, rfl⟩
  by_contra hnot
  rw [mem_polySublevelOne_iff, not_le] at hnot
  let w : ℝ → ℝ := fun t ↦ MvPolynomial.eval (φ t) V - 1
  have hw_deriv : ∀ t, 0 ≤ t →
      HasDerivWithinAt w (evalStateAttack (φ t) (a t) (polyLieDeriv V fPoly)) (Set.Ici 0) t :=
    fun t ht ↦ (hasDerivWithinAt_eval_along_polyField V fPoly (hadm.2.2.2 t ht)).sub_const 1
  have hw_cont : ContinuousOn w (Set.Ici 0) := fun t ht ↦ (hw_deriv t ht).continuousWithinAt
  let S : Set ℝ := {s ∈ Set.Icc 0 T | w s ≤ 0}
  have hS_closed : IsClosed S :=
    (hw_cont.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed fun _ hs ↦ hs.1
  obtain ⟨ht_mem, hwt_le⟩ := hS_compact.sSup_mem ⟨0, ⟨le_rfl, hT0⟩, sub_nonpos.mpr (hT hadm.1)⟩
  set tStar : ℝ := sSup S
  have ht_lt_T : tStar < T :=
    lt_of_le_of_ne ht_mem.2 fun hEq ↦ by dsimp [w] at hwt_le; linarith [hEq ▸ hwt_le]
  have hw_pos_oo : ∀ s ∈ Set.Ioo tStar T, 0 < w s := by
    intro s hs; by_contra hle; push Not at hle
    exact not_lt_of_ge (le_csSup hS_compact.bddAbove
      ⟨⟨le_trans ht_mem.1 (le_of_lt hs.1), le_of_lt hs.2⟩, hle⟩) hs.1
  have hwt_eq : w tStar = 0 := by
    refine le_antisymm hwt_le (ge_of_tendsto ((hw_cont tStar ht_mem.1).tendsto.mono_left
      (nhdsWithin_mono tStar fun s hs ↦ le_trans ht_mem.1 (le_of_lt hs)))
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht_lt_T) fun s hs ↦ le_of_lt (hw_pos_oo s hs)))
  have hw_nonneg_Icc : ∀ s ∈ Set.Icc tStar T, 0 ≤ w s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · exact le_of_eq hwt_eq.symm
    · rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · dsimp [w]; linarith
      · exact le_of_lt (hw_pos_oo s ⟨hgt, hlt⟩)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) :=
    fun t ht ↦ (hadm.2.2.2 t ht.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hK_bdd : Bornology.IsBounded ((φ '' Set.Icc 0 T) ×ˢ (a '' Set.Icc 0 T)) :=
    (isCompact_Icc.image_of_continuousOn hφ_cont).isBounded.prod (hadm.2.2.1 T hT0)
  have hK_compact : IsCompact (closure ((φ '' Set.Icc 0 T) ×ˢ (a '' Set.Icc 0 T))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hK_bdd.closure
  have hex_bound := hK_compact.exists_bound_of_continuousOn
    (continuous_abs.comp (continuous_evalStateAttack lam3)).continuousOn
  set K : ℝ := max 0 (Classical.choose hex_bound)
  have hK_bound : ∀ t ∈ Set.Icc tStar T, |evalStateAttack (φ t) (a t) lam3| ≤ K := by
    intro t ht
    have ht0T : t ∈ Set.Icc 0 T := ⟨le_trans ht_mem.1 ht.1, ht.2⟩
    have hb := Classical.choose_spec hex_bound (φ t, a t)
      (subset_closure ⟨⟨t, ht0T, rfl⟩, ⟨t, ht0T, rfl⟩⟩)
    change ‖|evalStateAttack (φ t) (a t) lam3|‖ ≤ Classical.choose hex_bound at hb
    rw [Real.norm_eq_abs, abs_abs] at hb
    exact le_trans hb (le_max_right _ _)
  have hgron : ∀ x ∈ Set.Icc tStar T, w x ≤ gronwallBound 0 K 0 (x - tStar) := by
    refine le_gronwallBound_of_liminf_deriv_right_le
      (f' := fun t ↦ evalStateAttack (φ t) (a t) (polyLieDeriv V fPoly))
      (hw_cont.mono fun s hs ↦ le_trans ht_mem.1 hs.1) ?_ (le_of_eq hwt_eq) ?_
    · intro x hx r hr
      have hx0 : 0 ≤ x := le_trans ht_mem.1 hx.1
      have hd_Ici : HasDerivWithinAt w (evalStateAttack (φ x) (a x) (polyLieDeriv V fPoly))
          (Set.Ici x) x := (hw_deriv x hx0).mono fun s hs ↦ le_trans hx0 hs
      refine (hd_Ici.liminf_right_slope_le hr).mono fun z hz ↦ ?_
      rw [slope_def_field, div_eq_inv_mul] at hz; exact hz
    · intro x hx
      have hx0 : 0 ≤ x := le_trans ht_mem.1 hx.1
      have hxIcc : x ∈ Set.Icc tStar T := ⟨hx.1, le_of_lt hx.2⟩
      have hm := hmargin (φ x) (a x) (hadm.2.1 x hx0)
      have hmul := mul_le_mul_of_nonneg_right
        (le_trans (neg_le_abs _) (hK_bound x hxIcc)) (hw_nonneg_Icc x hxIcc)
      dsimp [w] at hmul ⊢; linarith
  have hwT_le : w T ≤ 0 := by
    have h := hgron T ⟨le_of_lt ht_lt_T, le_rfl⟩
    rwa [gronwallBound_ε0_δ0] at h
  dsimp [w] at hwT_le; linarith

end PropositionOne

/-! ### Theorem 1: Primary-controller SOS safety certificate -/

section TheoremOne

/-- Sum-of-squares safety certificate `(13)` for `ẋ = f(x, a)` (`E_u = 0`). -/
@[expose] def IsPrimarySafetySOSCert {n m : ℕ} (s T V : MvPolynomial (Fin n) ℝ)
    (A : MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (lam1 lam2 : MvPolynomial (Fin n) ℝ)
    (lam3 lam4 : MvPolynomial (Fin n ⊕ Fin m) ℝ) : Prop :=
  IsSumSq lam1 ∧ IsSumSq lam2 ∧ IsSumSq lam4 ∧
    IsSumSq (s - lam1 * (1 - V)) ∧
    IsSumSq (1 - V - lam2 * T) ∧
    IsSumSq (-polyLieDeriv V fPoly - lam3 * (liftStatePoly V - 1) - lam4 * A)

theorem isPrimarySafetySOSCert_def {n m : ℕ} (s T V : MvPolynomial (Fin n) ℝ)
    (A : MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (lam1 lam2 : MvPolynomial (Fin n) ℝ)
    (lam3 lam4 : MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    IsPrimarySafetySOSCert s T V A fPoly lam1 lam2 lam3 lam4 =
      (IsSumSq lam1 ∧ IsSumSq lam2 ∧ IsSumSq lam4 ∧
        IsSumSq (s - lam1 * (1 - V)) ∧
        IsSumSq (1 - V - lam2 * T) ∧
        IsSumSq (-polyLieDeriv V fPoly - lam3 * (liftStatePoly V - 1) - lam4 * A)) := rfl

@[simp, grind =] theorem isPrimarySafetySOSCert_iff {n m : ℕ} {s T V : MvPolynomial (Fin n) ℝ}
    {A : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {lam1 lam2 : MvPolynomial (Fin n) ℝ}
    {lam3 lam4 : MvPolynomial (Fin n ⊕ Fin m) ℝ} :
    IsPrimarySafetySOSCert s T V A fPoly lam1 lam2 lam3 lam4 ↔
      IsSumSq lam1 ∧ IsSumSq lam2 ∧ IsSumSq lam4 ∧
        IsSumSq (s - lam1 * (1 - V)) ∧
        IsSumSq (1 - V - lam2 * T) ∧
        IsSumSq (-polyLieDeriv V fPoly - lam3 * (liftStatePoly V - 1) - lam4 * A) := Iff.rfl

theorem IsPrimarySafetySOSCert.polySublevelOne_subset_safe {n m : ℕ}
    {s T V : MvPolynomial (Fin n) ℝ} {A : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {lam1 lam2 : MvPolynomial (Fin n) ℝ} {lam3 lam4 : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    (hcert : IsPrimarySafetySOSCert s T V A fPoly lam1 lam2 lam3 lam4) :
    polySublevelOne V ⊆ polySuperlevelSet s :=
  s_procedure_sublevelOne hcert.1 hcert.2.2.2.1

theorem IsPrimarySafetySOSCert.init_subset_polySublevelOne {n m : ℕ}
    {s T V : MvPolynomial (Fin n) ℝ} {A : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {lam1 lam2 : MvPolynomial (Fin n) ℝ} {lam3 lam4 : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    (hcert : IsPrimarySafetySOSCert s T V A fPoly lam1 lam2 lam3 lam4) :
    polySuperlevelSet T ⊆ polySublevelOne V :=
  polySublevelOne_eq_polySuperlevelSet_one_sub V ▸
    s_procedure_single hcert.2.1 hcert.2.2.2.2.1

theorem IsPrimarySafetySOSCert.lieDeriv_le_margin {n m : ℕ}
    {s T V : MvPolynomial (Fin n) ℝ} {A : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {lam1 lam2 : MvPolynomial (Fin n) ℝ} {lam3 lam4 : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    (hcert : IsPrimarySafetySOSCert s T V A fPoly lam1 lam2 lam3 lam4) :
    ∀ x a, (x, a) ∈ polyAttackRelation A →
      evalStateAttack x a (polyLieDeriv V fPoly) ≤
        -evalStateAttack x a lam3 * (MvPolynomial.eval x V - 1) := by
  intro x a hA
  have hsos := isSumSq_evalStateAttack_nonneg hcert.2.2.2.2.2 x a
  simp only [evalStateAttack_sub, evalStateAttack_neg, evalStateAttack_mul,
    evalStateAttack_liftStatePoly, evalStateAttack_one] at hsos
  have hlam4A := mul_nonneg (isSumSq_evalStateAttack_nonneg hcert.2.2.1 x a) hA
  linarith

/-- Any polynomial vector field `fPoly` admitting an `IsPrimarySafetySOSCert` has forward
reachable set contained in `polySublevelOne V` and in `polySuperlevelSet s`. -/
theorem reachableSet_subset_polySuperlevelSet_of_sosCert {n m : ℕ}
    {s T V : MvPolynomial (Fin n) ℝ} {A : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {lam1 lam2 : MvPolynomial (Fin n) ℝ} {lam3 lam4 : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    (hcert : IsPrimarySafetySOSCert s T V A fPoly lam1 lam2 lam3 lam4) :
    reachableSet (evalPolyField fPoly) (polySuperlevelSet T) (polyAttackRelation A) ⊆
        polySublevelOne V ∧
      reachableSet (evalPolyField fPoly) (polySuperlevelSet T) (polyAttackRelation A) ⊆
        polySuperlevelSet s := by
  have hinv := invariant_polySublevelOne_of_gronwall_margin V fPoly A lam3 (polySuperlevelSet T)
    hcert.init_subset_polySublevelOne hcert.lieDeriv_le_margin
  exact ⟨hinv, hinv.trans hcert.polySublevelOne_subset_safe⟩

/-- **Theorem 1 (`\label{T1}`, Eq. `(13)`)**: for the interconnected plant and primary controller
(`E_u = 0`, `C_s = 0`), an `IsPrimarySafetySOSCert` guarantees `R_a ⊆ S` and
`IsSafeDrivenSystem`. -/
theorem primary_safety_of_sosCert {np nc ny nu : ℕ}
    (P : ControlPlant np ny nu) (C : DynamicPrimaryController nc ny nu)
    (s T V : MvPolynomial (Fin (np + nc)) ℝ)
    (A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (lam1 lam2 : MvPolynomial (Fin (np + nc)) ℝ)
    (lam3 lam4 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (hf : ∀ x a, interconnectedDrift P C x a = evalPolyField fPoly x a)
    (hcert : IsPrimarySafetySOSCert s T V A fPoly lam1 lam2 lam3 lam4) :
    reachableSet (interconnectedDrift P C) (polySuperlevelSet T) (polyAttackRelation A) ⊆
        polySuperlevelSet s ∧
      IsSafeDrivenSystem (interconnectedDrift P C) (polySuperlevelSet T)
        (polyAttackRelation A) (polySuperlevelSet s) := by
  have hfeq : interconnectedDrift P C = evalPolyField fPoly := funext fun x ↦ funext (hf x)
  have hsub :
      reachableSet (interconnectedDrift P C) (polySuperlevelSet T) (polyAttackRelation A) ⊆
        polySuperlevelSet s := by
    rw [hfeq]; exact (reachableSet_subset_polySuperlevelSet_of_sosCert hcert).2
  exact ⟨hsub, isSafeDrivenSystem_iff_reachableSet_subset.mpr hsub⟩

end TheoremOne

/-! ### Ellipsoid volume and Corollary 1: Counterexample and repair -/

section CorollaryOne

/-- **Exact Lebesgue volume of `ellipsoidSet P`**: for any `P.PosDef`,
`volume {x | xᵀ P x ≤ 1} = ENNReal.ofReal ((√det(P))⁻¹) * volume (closedBall 0 1)`. -/
theorem volume_ellipsoidSet {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    MeasureTheory.volume (ellipsoidSet P) =
      ENNReal.ofReal ((Real.sqrt P.det)⁻¹) *
        MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  classical
  open scoped MatrixOrder in
  let R := CFC.sqrt P
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P)
  have hR_symm : Rᵀ = R := by
    ext i j
    simpa only [Matrix.transpose_apply, Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun hR_psd.isHermitian i) j
  have hRR : R * R = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hR_det_sq : R.det ^ 2 = P.det := by rw [sq, ← Matrix.det_mul, hRR]
  have hR_det_pos : 0 < R.det := by nlinarith [hR_psd.det_nonneg, hP.det_pos]
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    Matrix.toLin'OfInv (Matrix.nonsing_inv_mul R (Ne.isUnit hR_det_pos.ne'))
      (Matrix.mul_nonsing_inv R (Ne.isUnit hR_det_pos.ne'))
  have he_eq : (e : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = Matrix.toLin' R := rfl
  let B : Set (Fin n → ℝ) :=
    (WithLp.toLp 2) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  have hpre : ellipsoidSet P = e ⁻¹' B := by
    ext x
    simp only [mem_ellipsoidSet_iff, Set.mem_preimage, B, Metric.mem_closedBall, dist_zero_right]
    have hex : e x = R.mulVec x := rfl
    rw [hex]
    have hnorm_iff : ‖WithLp.toLp 2 (R.mulVec x)‖ ≤ 1 ↔ ‖WithLp.toLp 2 (R.mulVec x)‖ ^ 2 ≤ 1 :=
      ⟨fun h ↦ by nlinarith [norm_nonneg (WithLp.toLp 2 (R.mulVec x))],
       fun h ↦ by nlinarith [norm_nonneg (WithLp.toLp 2 (R.mulVec x))]⟩
    rw [hnorm_iff, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hdot : ∑ i : Fin n, R.mulVec x i ^ 2 = dotProduct x (P.mulVec x) := by
      calc ∑ i : Fin n, R.mulVec x i ^ 2
          = dotProduct (R.mulVec x) (R.mulVec x) := by simp [dotProduct, sq]
        _ = dotProduct (Matrix.vecMul x Rᵀ) (R.mulVec x) := by rw [← Matrix.vecMul_transpose]
        _ = dotProduct x (Rᵀ.mulVec (R.mulVec x)) :=
            (Matrix.dotProduct_mulVec x Rᵀ (R.mulVec x)).symm
        _ = dotProduct x (P.mulVec x) := by rw [hR_symm, Matrix.mulVec_mulVec, hRR]
    rw [hdot]
  rw [hpre, MeasureTheory.Measure.addHaar_preimage_linearEquiv, LinearEquiv.det_coe_symm,
    he_eq, LinearMap.det_toLin', abs_of_pos (inv_pos.mpr hR_det_pos), ← hR_det_sq,
    Real.sqrt_sq hR_det_pos.le,
    (PiLp.volume_preserving_toLp (ι := Fin n)).measure_preimage
      measurableSet_closedBall.nullMeasurableSet]

/-- Volume comparison for positive-definite ellipsoids: `volume (ellipsoidSet P₁) ≤
volume (ellipsoidSet P₂)` if and only if `-log det(P₁) ≤ -log det(P₂)`. -/
theorem volume_ellipsoidSet_le_iff_neg_log_det_le {n : ℕ}
    {P₁ P₂ : Matrix (Fin n) (Fin n) ℝ} (hP₁ : P₁.PosDef) (hP₂ : P₂.PosDef) :
    MeasureTheory.volume (ellipsoidSet P₁) ≤ MeasureTheory.volume (ellipsoidSet P₂) ↔
      -Real.log P₁.det ≤ -Real.log P₂.det := by
  have hc_pos : 0 < MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    Metric.measure_closedBall_pos MeasureTheory.volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one
  have hc_lt_top :
      MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) < ⊤ :=
    MeasureTheory.measure_closedBall_lt_top
  rw [volume_ellipsoidSet hP₁, volume_ellipsoidSet hP₂,
    ENNReal.mul_le_mul_iff_left hc_pos.ne' hc_lt_top.ne,
    ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    inv_le_inv₀ (Real.sqrt_pos.mpr hP₁.det_pos) (Real.sqrt_pos.mpr hP₂.det_pos),
    Real.sqrt_le_sqrt_iff hP₁.det_pos.le, neg_le_neg_iff,
    Real.log_le_log_iff hP₂.det_pos hP₁.det_pos]

/-- **Erratum counterexample to printed Eq. `(14)`**: in `n = 1`, for
`V(x) = x₀²`, `λ₅ = 0`, and `P_c = !![c]` (`c > 0`), printed `xᵀ P_c x - λ₅(1 - V(x)) ∈ Σ[x]`
holds for all `c > 0`, yet `![1] ∈ polySublevelOne V \ ellipsoidSet !![2]` and
`-log det(P_c) = -log c → -∞`. -/
theorem counterexample_cor1_printed_constraint :
    let V : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0 ^ 2
    let lam5 : MvPolynomial (Fin 1) ℝ := 0
    let Pmat : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun c ↦ Matrix.of fun _ _ ↦ c
    (∀ c : ℝ, 0 < c → (Pmat c).PosDef ∧ IsSumSq (quadFormPoly (Pmat c) - lam5 * (1 - V)) ∧
      -Real.log (Pmat c).det = -Real.log c) ∧
      ¬ (polySublevelOne V ⊆ ellipsoidSet (Pmat 2)) := by
  intro V lam5 Pmat
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · have hPpos : (Pmat c).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x hx ↦ ?_⟩
      · ext; simp [Pmat]
      · have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; rw [Fin.eq_zero i, h]; rfl)
        simp only [Pmat, Matrix.of_apply, star_trivial, dotProduct, Matrix.mulVec,
          Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
        calc 0 < c * (x 0 * x 0) := mul_pos hc hsq
          _ = x 0 * (c * x 0) := by ring
    have hdet : (Pmat c).det = c := by simp [Pmat]
    refine ⟨hPpos, ?_, by rw [hdet]⟩
    simpa [lam5] using isSumSq_quadFormPoly_of_posSemidef hPpos.posSemidef
  · intro hsub
    have hell := hsub (by simp [V] : (![1] : Fin 1 → ℝ) ∈ polySublevelOne V)
    simp [mem_ellipsoidSet_iff, Pmat, dotProduct, Matrix.mulVec] at hell

/-- Repaired ellipsoidal outer-approximation SOS certificate `(14)`, using
`(1 - xᵀ P x) - λ₅(1 - V(x)) ∈ Σ[x]`. -/
@[expose] def IsEllipsoidSafetySOSCert {n m : ℕ} (s T V : MvPolynomial (Fin n) ℝ)
    (A : MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (lam1 lam2 lam5 : MvPolynomial (Fin n) ℝ)
    (lam3 lam4 : MvPolynomial (Fin n ⊕ Fin m) ℝ) : Prop :=
  P.PosDef ∧ IsPrimarySafetySOSCert s T V A fPoly lam1 lam2 lam3 lam4 ∧
    IsSumSq lam5 ∧ IsSumSq ((1 - quadFormPoly P) - lam5 * (1 - V))

theorem isEllipsoidSafetySOSCert_def {n m : ℕ} (s T V : MvPolynomial (Fin n) ℝ)
    (A : MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (lam1 lam2 lam5 : MvPolynomial (Fin n) ℝ)
    (lam3 lam4 : MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    IsEllipsoidSafetySOSCert s T V A fPoly P lam1 lam2 lam5 lam3 lam4 =
      (P.PosDef ∧ IsPrimarySafetySOSCert s T V A fPoly lam1 lam2 lam3 lam4 ∧
        IsSumSq lam5 ∧ IsSumSq ((1 - quadFormPoly P) - lam5 * (1 - V))) := rfl

@[simp, grind =] theorem isEllipsoidSafetySOSCert_iff {n m : ℕ}
    {s T V : MvPolynomial (Fin n) ℝ} {A : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    {lam1 lam2 lam5 : MvPolynomial (Fin n) ℝ}
    {lam3 lam4 : MvPolynomial (Fin n ⊕ Fin m) ℝ} :
    IsEllipsoidSafetySOSCert s T V A fPoly P lam1 lam2 lam5 lam3 lam4 ↔
      P.PosDef ∧ IsPrimarySafetySOSCert s T V A fPoly lam1 lam2 lam3 lam4 ∧
        IsSumSq lam5 ∧ IsSumSq ((1 - quadFormPoly P) - lam5 * (1 - V)) := Iff.rfl

/-- **Repaired Corollary 1**: `IsEllipsoidSafetySOSCert` implies
`polySublevelOne V ⊆ ellipsoidSet P`, `R_a ⊆ ellipsoidSet P`, `R_a ⊆ S`, and minimal volume among
all positive-definite `P'` with `-log det(P) ≤ -log det(P')`. -/
theorem repaired_cor1_safety_and_volume {n m : ℕ}
    {s T V : MvPolynomial (Fin n) ℝ} {A : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    {lam1 lam2 lam5 : MvPolynomial (Fin n) ℝ}
    {lam3 lam4 : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    (hcert : IsEllipsoidSafetySOSCert s T V A fPoly P lam1 lam2 lam5 lam3 lam4) :
    polySublevelOne V ⊆ ellipsoidSet P ∧
      reachableSet (evalPolyField fPoly) (polySuperlevelSet T) (polyAttackRelation A) ⊆
        ellipsoidSet P ∧
      reachableSet (evalPolyField fPoly) (polySuperlevelSet T) (polyAttackRelation A) ⊆
        polySuperlevelSet s ∧
      (∀ {P' : Matrix (Fin n) (Fin n) ℝ}, P'.PosDef → -Real.log P.det ≤ -Real.log P'.det →
        MeasureTheory.volume (ellipsoidSet P) ≤ MeasureTheory.volume (ellipsoidSet P')) := by
  have hell : polySublevelOne V ⊆ ellipsoidSet P := by
    rw [ellipsoidSet_eq_polySublevelOne,
      polySublevelOne_eq_polySuperlevelSet_one_sub (quadFormPoly P)]
    exact s_procedure_sublevelOne hcert.2.2.1 hcert.2.2.2
  obtain ⟨hreachV, hreachS⟩ := reachableSet_subset_polySuperlevelSet_of_sosCert hcert.2.1
  exact ⟨hell, hreachV.trans hell, hreachS, fun hP' hlog ↦
    (volume_ellipsoidSet_le_iff_neg_log_det_le hcert.1 hP').mpr hlog⟩

/-- **Repaired Corollary 1 (`\label{C1}`, Eq. `(14)`) — Minimal-Volume Optimality**: if
`(P, V, λ₁..₅)` attains the minimum `-log det(P)` among all feasible `IsEllipsoidSafetySOSCert`
certificates, then `R_a ⊆ ellipsoidSet P`, `R_a ⊆ S`, and `ellipsoidSet P` has minimal Lebesgue
volume among all ellipsoids `ellipsoidSet P'` coming from feasible certificates. -/
theorem repaired_cor1_minimal_volume {n m : ℕ}
    {s T V : MvPolynomial (Fin n) ℝ} {A : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    {lam1 lam2 lam5 : MvPolynomial (Fin n) ℝ}
    {lam3 lam4 : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    (hcert : IsEllipsoidSafetySOSCert s T V A fPoly P lam1 lam2 lam5 lam3 lam4)
    (hmin : IsLeast {val : ℝ | ∃ (P' : Matrix (Fin n) (Fin n) ℝ)
        (V' lam1' lam2' lam5' : MvPolynomial (Fin n) ℝ)
        (lam3' lam4' : MvPolynomial (Fin n ⊕ Fin m) ℝ),
      IsEllipsoidSafetySOSCert s T V' A fPoly P' lam1' lam2' lam5' lam3' lam4' ∧
        val = -Real.log P'.det} (-Real.log P.det)) :
    reachableSet (evalPolyField fPoly) (polySuperlevelSet T) (polyAttackRelation A) ⊆
        ellipsoidSet P ∧
      reachableSet (evalPolyField fPoly) (polySuperlevelSet T) (polyAttackRelation A) ⊆
        polySuperlevelSet s ∧
      (∀ {P' : Matrix (Fin n) (Fin n) ℝ}
          {V' lam1' lam2' lam5' : MvPolynomial (Fin n) ℝ}
          {lam3' lam4' : MvPolynomial (Fin n ⊕ Fin m) ℝ},
        IsEllipsoidSafetySOSCert s T V' A fPoly P' lam1' lam2' lam5' lam3' lam4' →
          MeasureTheory.volume (ellipsoidSet P) ≤ MeasureTheory.volume (ellipsoidSet P')) := by
  obtain ⟨_, hreachEll, hreachS, hvol⟩ := repaired_cor1_safety_and_volume hcert
  refine ⟨hreachEll, hreachS, fun {P' V' lam1' lam2' lam5' lam3' lam4'} hcert' ↦ ?_⟩
  exact hvol hcert'.1 (hmin.2 ⟨P', V', lam1', lam2', lam5', lam3', lam4', hcert', rfl⟩)

/-- Closed-loop specialization of repaired Corollary 1 for `E_u = 0`. -/
theorem primary_ellipsoid_safety_of_sosCert {np nc ny nu : ℕ}
    (P : ControlPlant np ny nu) (C : DynamicPrimaryController nc ny nu)
    (s T V : MvPolynomial (Fin (np + nc)) ℝ)
    (A : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (fPoly : Fin (np + nc) → MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (Pmat : Matrix (Fin (np + nc)) (Fin (np + nc)) ℝ)
    (lam1 lam2 lam5 : MvPolynomial (Fin (np + nc)) ℝ)
    (lam3 lam4 : MvPolynomial (Fin (np + nc) ⊕ Fin (nu + ny)) ℝ)
    (hf : ∀ x a, interconnectedDrift P C x a = evalPolyField fPoly x a)
    (hcert : IsEllipsoidSafetySOSCert s T V A fPoly Pmat lam1 lam2 lam5 lam3 lam4) :
    reachableSet (interconnectedDrift P C) (polySuperlevelSet T) (polyAttackRelation A) ⊆
        ellipsoidSet Pmat ∧
      IsSafeDrivenSystem (interconnectedDrift P C) (polySuperlevelSet T)
        (polyAttackRelation A) (polySuperlevelSet s) := by
  have hfeq : interconnectedDrift P C = evalPolyField fPoly := funext fun x ↦ funext (hf x)
  obtain ⟨_, hreachEll, hreachS, _⟩ := repaired_cor1_safety_and_volume hcert
  rw [← hfeq] at hreachEll hreachS
  exact ⟨hreachEll, isSafeDrivenSystem_iff_reachableSet_subset.mpr hreachS⟩

end CorollaryOne

/-! ### Slack-relaxed feasibility (15), alternating search, and Remark 4 -/

section AlternatingSearch

/-- Slack-relaxed primary SOS feasibility certificate `(15)`. -/
@[expose] def IsSlackPrimarySOSCert {n m : ℕ} (s T V : MvPolynomial (Fin n) ℝ)
    (A : MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (lam1 lam2 : MvPolynomial (Fin n) ℝ)
    (lam3 lam4 : MvPolynomial (Fin n ⊕ Fin m) ℝ) (eps : ℝ) : Prop :=
  IsSumSq lam1 ∧ IsSumSq lam2 ∧ IsSumSq lam4 ∧
    IsSumSq (s - lam1 * (1 - V)) ∧
    IsSumSq (1 - V - lam2 * T) ∧
    IsSumSq (-polyLieDeriv V fPoly + MvPolynomial.C eps - lam3 * (liftStatePoly V - 1) - lam4 * A)

theorem isSlackPrimarySOSCert_def {n m : ℕ} (s T V : MvPolynomial (Fin n) ℝ)
    (A : MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (lam1 lam2 : MvPolynomial (Fin n) ℝ)
    (lam3 lam4 : MvPolynomial (Fin n ⊕ Fin m) ℝ) (eps : ℝ) :
    IsSlackPrimarySOSCert s T V A fPoly lam1 lam2 lam3 lam4 eps =
      (IsSumSq lam1 ∧ IsSumSq lam2 ∧ IsSumSq lam4 ∧
        IsSumSq (s - lam1 * (1 - V)) ∧
        IsSumSq (1 - V - lam2 * T) ∧
        IsSumSq (-polyLieDeriv V fPoly + MvPolynomial.C eps -
          lam3 * (liftStatePoly V - 1) - lam4 * A)) := rfl

@[simp, grind =] theorem isSlackPrimarySOSCert_iff {n m : ℕ} {s T V : MvPolynomial (Fin n) ℝ}
    {A : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {lam1 lam2 : MvPolynomial (Fin n) ℝ}
    {lam3 lam4 : MvPolynomial (Fin n ⊕ Fin m) ℝ} {eps : ℝ} :
    IsSlackPrimarySOSCert s T V A fPoly lam1 lam2 lam3 lam4 eps ↔
      IsSumSq lam1 ∧ IsSumSq lam2 ∧ IsSumSq lam4 ∧
        IsSumSq (s - lam1 * (1 - V)) ∧
        IsSumSq (1 - V - lam2 * T) ∧
        IsSumSq (-polyLieDeriv V fPoly + MvPolynomial.C eps -
          lam3 * (liftStatePoly V - 1) - lam4 * A) := Iff.rfl

/-- When `eps ≤ 0`, any slack-relaxed certificate `(15)` yields an exact certificate `(13)`. -/
theorem IsSlackPrimarySOSCert.toPrimarySafetySOSCert {n m : ℕ}
    {s T V : MvPolynomial (Fin n) ℝ} {A : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {lam1 lam2 : MvPolynomial (Fin n) ℝ}
    {lam3 lam4 : MvPolynomial (Fin n ⊕ Fin m) ℝ} {eps : ℝ}
    (hcert : IsSlackPrimarySOSCert s T V A fPoly lam1 lam2 lam3 lam4 eps) (heps : eps ≤ 0) :
    IsPrimarySafetySOSCert s T V A fPoly lam1 lam2 lam3 lam4 := by
  refine ⟨hcert.1, hcert.2.1, hcert.2.2.1, hcert.2.2.2.1, hcert.2.2.2.2.1, ?_⟩
  have hsq : IsSumSq (MvPolynomial.C (-eps) : MvPolynomial (Fin n ⊕ Fin m) ℝ) := by
    have hC : (MvPolynomial.C (-eps) : MvPolynomial (Fin n ⊕ Fin m) ℝ) =
        MvPolynomial.C (Real.sqrt (-eps)) * MvPolynomial.C (Real.sqrt (-eps)) := by
      rw [← map_mul, Real.mul_self_sqrt (neg_nonneg.mpr heps)]
    rw [hC]; exact IsSumSq.mul_self _
  have hid : -polyLieDeriv V fPoly - lam3 * (liftStatePoly V - 1) - lam4 * A =
      (-polyLieDeriv V fPoly + MvPolynomial.C eps - lam3 * (liftStatePoly V - 1) - lam4 * A) +
        MvPolynomial.C (-eps) := by rw [map_neg]; ring
  rw [hid]; exact hcert.2.2.2.2.2.add hsq

/-- Feasible set of `(λ₁, λ₂, λ₃, λ₄, ε)` in `(15)` for fixed `V`. -/
@[expose] def slackMultiplierFeasibleSet {n m : ℕ} (s T V : MvPolynomial (Fin n) ℝ)
    (A : MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    Set (MvPolynomial (Fin n) ℝ × MvPolynomial (Fin n) ℝ ×
      MvPolynomial (Fin n ⊕ Fin m) ℝ × MvPolynomial (Fin n ⊕ Fin m) ℝ × ℝ) :=
  {w | IsSlackPrimarySOSCert s T V A fPoly w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2}

theorem slackMultiplierFeasibleSet_def {n m : ℕ} (s T V : MvPolynomial (Fin n) ℝ)
    (A : MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    slackMultiplierFeasibleSet s T V A fPoly =
      {w | IsSlackPrimarySOSCert s T V A fPoly w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2} := rfl

@[simp, grind =] theorem mem_slackMultiplierFeasibleSet_iff {n m : ℕ}
    {s T V : MvPolynomial (Fin n) ℝ} {A : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {w : MvPolynomial (Fin n) ℝ × MvPolynomial (Fin n) ℝ ×
      MvPolynomial (Fin n ⊕ Fin m) ℝ × MvPolynomial (Fin n ⊕ Fin m) ℝ × ℝ} :
    w ∈ slackMultiplierFeasibleSet s T V A fPoly ↔
      IsSlackPrimarySOSCert s T V A fPoly w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 := Iff.rfl

/-- **Block 1 convexity**: for fixed `V`, `slackMultiplierFeasibleSet` is convex over `ℝ`. -/
theorem convex_slackMultiplierFeasibleSet {n m : ℕ} (s T V : MvPolynomial (Fin n) ℝ)
    (A : MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    Convex ℝ (slackMultiplierFeasibleSet s T V A fPoly) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  have hc_n := Optimization.SumOfSquares.convex_setOf_isSumSq (Fin n)
  have hc_nm := Optimization.SumOfSquares.convex_setOf_isSumSq (Fin n ⊕ Fin m)
  simp only [mem_slackMultiplierFeasibleSet_iff, isSlackPrimarySOSCert_iff,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  refine ⟨hc_n hw₁.1 hw₂.1 ha hb hab, hc_n hw₁.2.1 hw₂.2.1 ha hb hab,
    hc_nm hw₁.2.2.1 hw₂.2.2.1 ha hb hab, ?_, ?_, ?_⟩
  · have hid : s - (a • w₁.1 + b • w₂.1) * (1 - V) =
        a • (s - w₁.1 * (1 - V)) + b • (s - w₂.1 * (1 - V)) := by
      simp only [MvPolynomial.smul_eq_C_mul]
      have hs : MvPolynomial.C (a + b) * s = s := by rw [hab, map_one, one_mul]
      calc s - (MvPolynomial.C a * w₁.1 + MvPolynomial.C b * w₂.1) * (1 - V)
          = MvPolynomial.C (a + b) * s -
              (MvPolynomial.C a * w₁.1 + MvPolynomial.C b * w₂.1) * (1 - V) := by rw [hs]
        _ = _ := by rw [map_add]; ring
    rw [hid]; exact hc_n hw₁.2.2.2.1 hw₂.2.2.2.1 ha hb hab
  · have hid : 1 - V - (a • w₁.2.1 + b • w₂.2.1) * T =
        a • (1 - V - w₁.2.1 * T) + b • (1 - V - w₂.2.1 * T) := by
      simp only [MvPolynomial.smul_eq_C_mul]
      have h1V : MvPolynomial.C (a + b) * (1 - V) = 1 - V := by rw [hab, map_one, one_mul]
      calc 1 - V - (MvPolynomial.C a * w₁.2.1 + MvPolynomial.C b * w₂.2.1) * T
          = MvPolynomial.C (a + b) * (1 - V) -
              (MvPolynomial.C a * w₁.2.1 + MvPolynomial.C b * w₂.2.1) * T := by rw [h1V]
        _ = _ := by rw [map_add]; ring
    rw [hid]; exact hc_n hw₁.2.2.2.2.1 hw₂.2.2.2.2.1 ha hb hab
  · have hid : -polyLieDeriv V fPoly + MvPolynomial.C (a • w₁.2.2.2.2 + b • w₂.2.2.2.2) -
        (a • w₁.2.2.1 + b • w₂.2.2.1) * (liftStatePoly V - 1) -
        (a • w₁.2.2.2.1 + b • w₂.2.2.2.1) * A =
        a • (-polyLieDeriv V fPoly + MvPolynomial.C w₁.2.2.2.2 -
          w₁.2.2.1 * (liftStatePoly V - 1) - w₁.2.2.2.1 * A) +
        b • (-polyLieDeriv V fPoly + MvPolynomial.C w₂.2.2.2.2 -
          w₂.2.2.1 * (liftStatePoly V - 1) - w₂.2.2.2.1 * A) := by
      simp only [smul_eq_mul, MvPolynomial.smul_eq_C_mul, map_add, map_mul]
      have hL : MvPolynomial.C (a + b) * polyLieDeriv V fPoly = polyLieDeriv V fPoly := by
        rw [hab, map_one, one_mul]
      calc -polyLieDeriv V fPoly +
            (MvPolynomial.C a * MvPolynomial.C w₁.2.2.2.2 +
              MvPolynomial.C b * MvPolynomial.C w₂.2.2.2.2) -
            (MvPolynomial.C a * w₁.2.2.1 + MvPolynomial.C b * w₂.2.2.1) *
              (liftStatePoly V - 1) -
            (MvPolynomial.C a * w₁.2.2.2.1 + MvPolynomial.C b * w₂.2.2.2.1) * A
          = -(MvPolynomial.C (a + b) * polyLieDeriv V fPoly) +
              (MvPolynomial.C a * MvPolynomial.C w₁.2.2.2.2 +
                MvPolynomial.C b * MvPolynomial.C w₂.2.2.2.2) -
              (MvPolynomial.C a * w₁.2.2.1 + MvPolynomial.C b * w₂.2.2.1) *
                (liftStatePoly V - 1) -
              (MvPolynomial.C a * w₁.2.2.2.1 + MvPolynomial.C b * w₂.2.2.2.1) * A := by rw [hL]
        _ = _ := by rw [map_add]; ring
    rw [hid]; exact hc_nm hw₁.2.2.2.2.2 hw₂.2.2.2.2.2 ha hb hab

/-- Feasible set of `(V, λ₂, λ₄, ε)` in `(15)` for fixed `(λ₁, λ₃)`. -/
@[expose] def slackLyapunovFeasibleSet {n m : ℕ} (s T lam1 : MvPolynomial (Fin n) ℝ)
    (lam3 A : MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    Set (MvPolynomial (Fin n) ℝ × MvPolynomial (Fin n) ℝ ×
      MvPolynomial (Fin n ⊕ Fin m) ℝ × ℝ) :=
  {w | IsSlackPrimarySOSCert s T w.1 A fPoly lam1 w.2.1 lam3 w.2.2.1 w.2.2.2}

theorem slackLyapunovFeasibleSet_def {n m : ℕ} (s T lam1 : MvPolynomial (Fin n) ℝ)
    (lam3 A : MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    slackLyapunovFeasibleSet s T lam1 lam3 A fPoly =
      {w | IsSlackPrimarySOSCert s T w.1 A fPoly lam1 w.2.1 lam3 w.2.2.1 w.2.2.2} := rfl

@[simp, grind =] theorem mem_slackLyapunovFeasibleSet_iff {n m : ℕ}
    {s T lam1 : MvPolynomial (Fin n) ℝ} {lam3 A : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {w : MvPolynomial (Fin n) ℝ × MvPolynomial (Fin n) ℝ ×
      MvPolynomial (Fin n ⊕ Fin m) ℝ × ℝ} :
    w ∈ slackLyapunovFeasibleSet s T lam1 lam3 A fPoly ↔
      IsSlackPrimarySOSCert s T w.1 A fPoly lam1 w.2.1 lam3 w.2.2.1 w.2.2.2 := Iff.rfl

/-- **Block 2 convexity**: for fixed `(λ₁, λ₃)`, `slackLyapunovFeasibleSet` is convex over `ℝ`. -/
theorem convex_slackLyapunovFeasibleSet {n m : ℕ} (s T lam1 : MvPolynomial (Fin n) ℝ)
    (lam3 A : MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    Convex ℝ (slackLyapunovFeasibleSet s T lam1 lam3 A fPoly) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  have hc_n := Optimization.SumOfSquares.convex_setOf_isSumSq (Fin n)
  have hc_nm := Optimization.SumOfSquares.convex_setOf_isSumSq (Fin n ⊕ Fin m)
  simp only [mem_slackLyapunovFeasibleSet_iff, isSlackPrimarySOSCert_iff,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  refine ⟨hw₁.1, hc_n hw₁.2.1 hw₂.2.1 ha hb hab, hc_nm hw₁.2.2.1 hw₂.2.2.1 ha hb hab, ?_, ?_, ?_⟩
  · have hid : s - lam1 * (1 - (a • w₁.1 + b • w₂.1)) =
        a • (s - lam1 * (1 - w₁.1)) + b • (s - lam1 * (1 - w₂.1)) := by
      simp only [MvPolynomial.smul_eq_C_mul]
      have hs : MvPolynomial.C (a + b) * s = s := by rw [hab, map_one, one_mul]
      have h1 : MvPolynomial.C (a + b) * (1 : MvPolynomial (Fin n) ℝ) = 1 := by
        rw [hab, map_one, one_mul]
      calc s - lam1 * (1 - (MvPolynomial.C a * w₁.1 + MvPolynomial.C b * w₂.1))
          = MvPolynomial.C (a + b) * s - lam1 *
              (MvPolynomial.C (a + b) * 1 -
                (MvPolynomial.C a * w₁.1 + MvPolynomial.C b * w₂.1)) := by
            rw [hs, h1]
        _ = _ := by rw [map_add]; ring
    rw [hid]; exact hc_n hw₁.2.2.2.1 hw₂.2.2.2.1 ha hb hab
  · have hid : 1 - (a • w₁.1 + b • w₂.1) - (a • w₁.2.1 + b • w₂.2.1) * T =
        a • (1 - w₁.1 - w₁.2.1 * T) + b • (1 - w₂.1 - w₂.2.1 * T) := by
      simp only [MvPolynomial.smul_eq_C_mul]
      have h1 : MvPolynomial.C (a + b) * (1 : MvPolynomial (Fin n) ℝ) = 1 := by
        rw [hab, map_one, one_mul]
      calc 1 - (MvPolynomial.C a * w₁.1 + MvPolynomial.C b * w₂.1) -
            (MvPolynomial.C a * w₁.2.1 + MvPolynomial.C b * w₂.2.1) * T
          = MvPolynomial.C (a + b) * 1 - (MvPolynomial.C a * w₁.1 + MvPolynomial.C b * w₂.1) -
              (MvPolynomial.C a * w₁.2.1 + MvPolynomial.C b * w₂.2.1) * T := by rw [h1]
        _ = _ := by rw [map_add]; ring
    rw [hid]; exact hc_n hw₁.2.2.2.2.1 hw₂.2.2.2.2.1 ha hb hab
  · rw [polyLieDeriv_add_left, polyLieDeriv_smul_left, polyLieDeriv_smul_left,
      liftStatePoly_add, liftStatePoly_smul, liftStatePoly_smul]
    have hid : -(a • polyLieDeriv w₁.1 fPoly + b • polyLieDeriv w₂.1 fPoly) +
        MvPolynomial.C (a • w₁.2.2.2 + b • w₂.2.2.2) -
        lam3 * (a • liftStatePoly w₁.1 + b • liftStatePoly w₂.1 - 1) -
        (a • w₁.2.2.1 + b • w₂.2.2.1) * A =
        a • (-polyLieDeriv w₁.1 fPoly + MvPolynomial.C w₁.2.2.2 -
          lam3 * (liftStatePoly w₁.1 - 1) - w₁.2.2.1 * A) +
        b • (-polyLieDeriv w₂.1 fPoly + MvPolynomial.C w₂.2.2.2 -
          lam3 * (liftStatePoly w₂.1 - 1) - w₂.2.2.1 * A) := by
      simp only [smul_eq_mul, MvPolynomial.smul_eq_C_mul, map_add, map_mul]
      have h1 : MvPolynomial.C (a + b) * (1 : MvPolynomial (Fin n ⊕ Fin m) ℝ) = 1 := by
        rw [hab, map_one, one_mul]
      have hsub : MvPolynomial.C a * liftStatePoly (m := m) w₁.1 +
          MvPolynomial.C b * liftStatePoly (m := m) w₂.1 -
          (1 : MvPolynomial (Fin n ⊕ Fin m) ℝ) =
          MvPolynomial.C a * liftStatePoly (m := m) w₁.1 +
          MvPolynomial.C b * liftStatePoly (m := m) w₂.1 - MvPolynomial.C (a + b) * 1 := by
        rw [h1]
      calc -(MvPolynomial.C a * polyLieDeriv w₁.1 fPoly +
              MvPolynomial.C b * polyLieDeriv w₂.1 fPoly) +
            (MvPolynomial.C a * MvPolynomial.C w₁.2.2.2 +
              MvPolynomial.C b * MvPolynomial.C w₂.2.2.2) -
            lam3 * (MvPolynomial.C a * liftStatePoly w₁.1 +
              MvPolynomial.C b * liftStatePoly w₂.1 - 1) -
            (MvPolynomial.C a * w₁.2.2.1 + MvPolynomial.C b * w₂.2.2.1) * A
          = -(MvPolynomial.C a * polyLieDeriv w₁.1 fPoly +
                MvPolynomial.C b * polyLieDeriv w₂.1 fPoly) +
              (MvPolynomial.C a * MvPolynomial.C w₁.2.2.2 +
                MvPolynomial.C b * MvPolynomial.C w₂.2.2.2) -
              lam3 * (MvPolynomial.C a * liftStatePoly w₁.1 +
                MvPolynomial.C b * liftStatePoly w₂.1 - MvPolynomial.C (a + b) * 1) -
              (MvPolynomial.C a * w₁.2.2.1 + MvPolynomial.C b * w₂.2.2.1) * A := by
            rw [hsub]
        _ = MvPolynomial.C a * (-polyLieDeriv w₁.1 fPoly + MvPolynomial.C w₁.2.2.2 -
                lam3 * (liftStatePoly w₁.1 - 1) - w₁.2.2.1 * A) +
              MvPolynomial.C b * (-polyLieDeriv w₂.1 fPoly + MvPolynomial.C w₂.2.2.2 -
                lam3 * (liftStatePoly w₂.1 - 1) - w₂.2.2.1 * A) := by
            rw [map_add]; ring
    rw [hid]; exact hc_nm hw₁.2.2.2.2.2 hw₂.2.2.2.2.2 ha hb hab

/-- Achievable slack values `{ε | ∃ λ₁..₄, IsSlackPrimarySOSCert ... ε}` for fixed `V`. -/
@[expose] def slackValuesForV {n m : ℕ} (s T V : MvPolynomial (Fin n) ℝ)
    (A : MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) : Set ℝ :=
  {eps | ∃ lam1 lam2 lam3 lam4, IsSlackPrimarySOSCert s T V A fPoly lam1 lam2 lam3 lam4 eps}

theorem slackValuesForV_def {n m : ℕ} (s T V : MvPolynomial (Fin n) ℝ)
    (A : MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    slackValuesForV s T V A fPoly =
      {eps | ∃ lam1 lam2 lam3 lam4,
        IsSlackPrimarySOSCert s T V A fPoly lam1 lam2 lam3 lam4 eps} :=
  rfl

@[simp, grind =] theorem mem_slackValuesForV_iff {n m : ℕ} {s T V : MvPolynomial (Fin n) ℝ}
    {A : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ} {eps : ℝ} :
    eps ∈ slackValuesForV s T V A fPoly ↔
      ∃ lam1 lam2 lam3 lam4,
        IsSlackPrimarySOSCert s T V A fPoly lam1 lam2 lam3 lam4 eps := Iff.rfl

/-- Achievable slack values `{ε | ∃ V λ₂ λ₄, IsSlackPrimarySOSCert ... ε}` for fixed
`(λ₁, λ₃)`. -/
@[expose] def slackValuesForMultipliers {n m : ℕ} (s T lam1 : MvPolynomial (Fin n) ℝ)
    (lam3 A : MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) : Set ℝ :=
  {eps | ∃ V lam2 lam4, IsSlackPrimarySOSCert s T V A fPoly lam1 lam2 lam3 lam4 eps}

theorem slackValuesForMultipliers_def {n m : ℕ} (s T lam1 : MvPolynomial (Fin n) ℝ)
    (lam3 A : MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ) :
    slackValuesForMultipliers s T lam1 lam3 A fPoly =
      {eps | ∃ V lam2 lam4, IsSlackPrimarySOSCert s T V A fPoly lam1 lam2 lam3 lam4 eps} := rfl

@[simp, grind =] theorem mem_slackValuesForMultipliers_iff {n m : ℕ}
    {s T lam1 : MvPolynomial (Fin n) ℝ} {lam3 A : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ} {eps : ℝ} :
    eps ∈ slackValuesForMultipliers s T lam1 lam3 A fPoly ↔
      ∃ V lam2 lam4, IsSlackPrimarySOSCert s T V A fPoly lam1 lam2 lam3 lam4 eps := Iff.rfl

/-- **Single-step alternating search monotonicity**: minimizing `ε` over multipliers for fixed
`V₀` gives `ε₁ ≤ ε₀`, and subsequently minimizing `ε` over `(V, λ₂, λ₄)` for fixed `(λ₁₁, λ₃₁)`
gives `ε₂ ≤ ε₁ ≤ ε₀`. -/
theorem alternating_search_step_monotone {n m : ℕ}
    {s T V₀ : MvPolynomial (Fin n) ℝ} {A : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {lam1₀ lam2₀ lam1₁ lam2₁ : MvPolynomial (Fin n) ℝ}
    {lam3₀ lam4₀ lam3₁ lam4₁ : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {eps₀ eps₁ eps₂ : ℝ}
    (hinit : IsSlackPrimarySOSCert s T V₀ A fPoly lam1₀ lam2₀ lam3₀ lam4₀ eps₀)
    (hstep1 : IsLeast (slackValuesForV s T V₀ A fPoly) eps₁)
    (hstep1_cert : IsSlackPrimarySOSCert s T V₀ A fPoly lam1₁ lam2₁ lam3₁ lam4₁ eps₁)
    (hstep2 : IsLeast (slackValuesForMultipliers s T lam1₁ lam3₁ A fPoly) eps₂) :
    eps₁ ≤ eps₀ ∧ eps₂ ≤ eps₁ :=
  ⟨hstep1.2 ⟨lam1₀, lam2₀, lam3₀, lam4₀, hinit⟩, hstep2.2 ⟨V₀, lam2₁, lam4₁, hstep1_cert⟩⟩

/-- **Multi-iteration alternating search monotonicity**: alternating minimization generates an
antitone slack sequence `eps l ≤ eps k` for `k ≤ l`. -/
theorem alternating_search_sequence_antitone {n m : ℕ}
    {s T : MvPolynomial (Fin n) ℝ} {A : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ}
    (V lam1 : ℕ → MvPolynomial (Fin n) ℝ)
    (lam3 : ℕ → MvPolynomial (Fin n ⊕ Fin m) ℝ)
    (eps : ℕ → ℝ)
    (hstep : ∀ k : ℕ, ∃ (lam2Mid : MvPolynomial (Fin n) ℝ)
        (lam4Mid : MvPolynomial (Fin n ⊕ Fin m) ℝ) (epsMid : ℝ),
      IsSlackPrimarySOSCert s T (V k) A fPoly (lam1 (k + 1)) lam2Mid
        (lam3 (k + 1)) lam4Mid epsMid ∧
      epsMid ≤ eps k ∧ eps (k + 1) ≤ epsMid) :
    Antitone eps := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  obtain ⟨_, _, epsMid, _, h1, h2⟩ := hstep k
  exact le_trans h2 h1

/-- **Remark 3 witness**: for `s(x) = 1 - x₀²`, `T(x) = 1 - x₀²`, `A(x, a) = 1`, and
`f(x, a) = ![1]`, the alternating search sequence `V_k = x₀²`, `λ₁_k = 1`, `λ₃_k = -1`,
`ε_k = 2` solves both `IsLeast` alternating subproblems at every step, stays antitone, and
satisfies `0 < ε_k` for all `k` (moreover, no `ε' ≤ 0` certificate exists at any degree). -/
theorem alternating_search_nonconvergent_witness :
    let s : MvPolynomial (Fin 1) ℝ := 1 - MvPolynomial.X 0 ^ 2
    let T : MvPolynomial (Fin 1) ℝ := 1 - MvPolynomial.X 0 ^ 2
    let A : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ := 1
    let fPoly : Fin 1 → MvPolynomial (Fin 1 ⊕ Fin 1) ℝ := ![1]
    ∃ (V lam1 : ℕ → MvPolynomial (Fin 1) ℝ)
      (lam3 : ℕ → MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) (eps : ℕ → ℝ),
      (∀ k : ℕ, ∃ (lam2 lam2Mid : MvPolynomial (Fin 1) ℝ)
          (lam4 lam4Mid : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) (epsMid : ℝ),
        IsSlackPrimarySOSCert s T (V k) A fPoly
          (lam1 (k + 1)) lam2Mid (lam3 (k + 1)) lam4Mid epsMid ∧
        IsLeast (slackValuesForV s T (V k) A fPoly) epsMid ∧
        epsMid ≤ eps k ∧
        IsSlackPrimarySOSCert s T (V (k + 1)) A fPoly
          (lam1 (k + 1)) lam2 (lam3 (k + 1)) lam4 (eps (k + 1)) ∧
        IsLeast (slackValuesForMultipliers s T (lam1 (k + 1)) (lam3 (k + 1)) A fPoly)
          (eps (k + 1)) ∧
        eps (k + 1) ≤ epsMid) ∧
      Antitone eps ∧ (∀ k : ℕ, 0 < eps k) ∧
      (∀ (V' lam1' lam2' : MvPolynomial (Fin 1) ℝ)
          (lam3' lam4' : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) (eps' : ℝ),
        IsSlackPrimarySOSCert s T V' A fPoly lam1' lam2' lam3' lam4' eps' → 0 < eps') := by
  intro s T A fPoly
  let V₀ : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0 ^ 2
  have hp0 : MvPolynomial.pderiv (0 : Fin 1) V₀ = 2 * MvPolynomial.X 0 := by
    dsimp [V₀]; rw [sq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self]; ring
  have hcert0 : IsSlackPrimarySOSCert s T V₀ A fPoly 1 1 (-1) 0 2 := by
    refine ⟨IsSumSq.one, IsSumSq.one, IsSumSq.zero, ?_, ?_, ?_⟩
    · have h1 : s - 1 * (1 - V₀) = 0 := by dsimp [s, V₀]; ring
      rw [h1]; exact IsSumSq.zero
    · have h2 : 1 - V₀ - 1 * T = 0 := by dsimp [V₀, T]; ring
      rw [h2]; exact IsSumSq.zero
    · have h3 : -polyLieDeriv V₀ fPoly + MvPolynomial.C 2 -
          (-1) * (liftStatePoly V₀ - 1) - 0 * A =
          (MvPolynomial.X (Sum.inl 0) - 1) * (MvPolynomial.X (Sum.inl 0) - 1) := by
        rw [polyLieDeriv_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hp0]
        dsimp [V₀, fPoly]
        simp only [liftStatePoly_def, map_mul, map_pow, map_ofNat, MvPolynomial.rename_X]
        ring
      rw [h3]; exact IsSumSq.mul_self _
  have hleastV : IsLeast (slackValuesForV s T V₀ A fPoly) 2 := by
    refine ⟨⟨1, 1, -1, 0, hcert0⟩, ?_⟩
    rintro eps' ⟨l1', l2', l3', l4', hcert'⟩
    have hsos := isSumSq_evalStateAttack_nonneg hcert'.2.2.2.2.2 (fun _ ↦ 1) 0
    have hl4 := isSumSq_evalStateAttack_nonneg hcert'.2.2.1 (fun _ ↦ 1) 0
    simp only [evalStateAttack_sub, evalStateAttack_add, evalStateAttack_neg, evalStateAttack_mul,
      evalStateAttack_C, evalStateAttack_liftStatePoly, evalStateAttack_one,
      evalStateAttack_polyLieDeriv, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hp0, map_mul, map_ofNat, map_pow, MvPolynomial.eval_X,
      V₀, fPoly, A, Matrix.cons_val_fin_one] at hsos
    linarith
  have hleastM : IsLeast (slackValuesForMultipliers s T 1 (-1) A fPoly) 2 := by
    refine ⟨⟨V₀, 1, 0, hcert0⟩, ?_⟩
    rintro eps' ⟨V', l2', l4', hcert'⟩
    let g : ℝ → ℝ := fun r ↦ MvPolynomial.eval (fun _ ↦ r) (V' - MvPolynomial.X 0 ^ 2)
    have hg_nonneg : ∀ r : ℝ, 0 ≤ g r := fun r ↦ by
      have h := MvPolynomial.isSumSq_eval_nonneg hcert'.2.2.2.1 (fun _ ↦ r)
      have hid : s - 1 * (1 - V') = V' - MvPolynomial.X 0 ^ 2 := by dsimp [s]; ring
      rwa [hid] at h
    have hV1_le : MvPolynomial.eval (fun _ ↦ (1 : ℝ)) V' ≤ 1 := by
      have h := MvPolynomial.isSumSq_eval_nonneg hcert'.2.2.2.2.1 (fun _ ↦ (1 : ℝ))
      simp only [map_sub, map_one, map_mul, map_pow, MvPolynomial.eval_X, T] at h
      linarith
    have hg1 : g 1 = 0 := by
      have hge := hg_nonneg 1
      simp only [g, map_sub, map_pow, MvPolynomial.eval_X] at hge ⊢
      linarith
    have hmin : IsLocalMin g 1 :=
      Filter.Eventually.of_forall fun r ↦ by rw [hg1]; exact hg_nonneg r
    have hcurve : HasDerivAt (fun r : ℝ ↦ fun _ : Fin 1 ↦ r) (fun _ ↦ 1) 1 :=
      hasDerivAt_pi.mpr fun i ↦ by fin_cases i; exact hasDerivAt_id (1 : ℝ)
    have hVderiv : HasDerivAt (fun r : ℝ ↦ MvPolynomial.eval (fun _ ↦ r) V')
        (MvPolynomial.eval (fun _ ↦ (1 : ℝ)) (MvPolynomial.pderiv 0 V')) 1 := by
      have hd := hasDerivWithinAt_eval_mvPolynomial V' (hcurve.hasDerivWithinAt (s := Set.univ))
      rw [hasDerivWithinAt_univ, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton] at hd
      simpa using hd
    have hgderiv : HasDerivAt g
        (MvPolynomial.eval (fun _ ↦ (1 : ℝ)) (MvPolynomial.pderiv 0 V') - 2) 1 := by
      refine ((hVderiv.sub (hasDerivAt_pow 2 1)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
      · simp [g]
      · norm_num
    have hpV : MvPolynomial.eval (fun _ ↦ (1 : ℝ)) (MvPolynomial.pderiv 0 V') = 2 := by
      linarith [IsLocalMin.hasDerivAt_eq_zero hmin hgderiv]
    have hsos := isSumSq_evalStateAttack_nonneg hcert'.2.2.2.2.2 (fun _ ↦ 1) 0
    have hl4 := isSumSq_evalStateAttack_nonneg hcert'.2.2.1 (fun _ ↦ 1) 0
    simp only [evalStateAttack_sub, evalStateAttack_add, evalStateAttack_neg, evalStateAttack_mul,
      evalStateAttack_C, evalStateAttack_liftStatePoly, evalStateAttack_one,
      evalStateAttack_polyLieDeriv, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, fPoly, A, Matrix.cons_val_fin_one] at hsos
    rw [hpV] at hsos
    have hV1 : MvPolynomial.eval (fun _ ↦ (1 : ℝ)) V' = 1 := by
      simp only [g, map_sub, map_pow, MvPolynomial.eval_X] at hg1
      linarith
    rw [hV1] at hsos
    linarith
  refine ⟨fun _ ↦ V₀, fun _ ↦ 1, fun _ ↦ -1, fun _ ↦ 2,
    fun _ ↦ ⟨1, 1, 0, 0, 2, hcert0, hleastV, le_rfl, hcert0, hleastM, le_rfl⟩,
    antitone_const, fun _ ↦ by norm_num, fun V' l1' l2' l3' l4' eps' hcert' ↦ ?_⟩
  by_contra hle; push Not at hle
  have hsub := (reachableSet_subset_polySuperlevelSet_of_sosCert
    (hcert'.toPrimarySafetySOSCert hle)).2
  have hadm : IsAdmissibleDrivenTrajectory (evalPolyField fPoly) (polySuperlevelSet T)
      (polyAttackRelation A) (fun t _ ↦ t) (fun _ ↦ 0) := by
    refine ⟨?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun t _ ↦ ?_⟩
    · simp [T]
    · simp [A]
    · exact (Bornology.isBounded_singleton (x := (0 : Fin 1 → ℝ))).subset
        (fun _ hy ↦ by obtain ⟨_, _, rfl⟩ := hy; rfl)
    · rw [hasDerivWithinAt_pi]; intro i; fin_cases i
      have hf1 : ∀ j, evalPolyField fPoly (fun _ ↦ t) 0 j = 1 := fun _ ↦ by simp [fPoly]
      rw [hf1]; exact hasDerivWithinAt_id t (Set.Ici 0)
  have h2 := hsub ⟨fun t _ ↦ t, fun _ ↦ 0, hadm, 2, by norm_num, rfl⟩
  simp only [mem_polySuperlevelSet_iff, map_sub, map_one, map_pow, MvPolynomial.eval_X, s] at h2
  norm_num at h2

/-- **Remark 4**: any safety certificate `(V, λ₁..₄)` of `(13)` extends to
repaired `(14)` whenever `P ≻ 0` and `λ₅ ∈ Σ[x]` certify `(1 - xᵀ P x) - λ₅(1 - V(x)) ∈ Σ[x]`. -/
theorem IsPrimarySafetySOSCert.toEllipsoidSafetySOSCert {n m : ℕ}
    {s T V : MvPolynomial (Fin n) ℝ} {A : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {fPoly : Fin n → MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {lam1 lam2 lam5 : MvPolynomial (Fin n) ℝ}
    {lam3 lam4 : MvPolynomial (Fin n ⊕ Fin m) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    (hcert : IsPrimarySafetySOSCert s T V A fPoly lam1 lam2 lam3 lam4)
    (hP : P.PosDef) (hlam5 : IsSumSq lam5)
    (hsos5 : IsSumSq ((1 - quadFormPoly P) - lam5 * (1 - V))) :
    IsEllipsoidSafetySOSCert s T V A fPoly P lam1 lam2 lam5 lam3 lam4 :=
  ⟨hP, hcert, hlam5, hsos5⟩

end AlternatingSearch

/-! ### Non-vacuity witness on a 2-state cubic nonlinear system -/

section NonVacuityWitness

private lemma isSumSq_const_nonneg {σ : Type*} {r : ℝ} (hr : 0 ≤ r) :
    IsSumSq (MvPolynomial.C r : MvPolynomial σ ℝ) := by
  have hC : (MvPolynomial.C r : MvPolynomial σ ℝ) =
      MvPolynomial.C (Real.sqrt r) * MvPolynomial.C (Real.sqrt r) := by
    rw [← map_mul, Real.mul_self_sqrt hr]
  rw [hC]; exact IsSumSq.mul_self _

/-- **Non-vacuity witness**: on the 2-state cubic nonlinear system
`ẋ₀ = -x₀ + x₁ - x₀ x₁²`, `ẋ₁ = -x₀ - x₁ + a₀` with `1 - a₀² ≥ 0`, `T = {x₀² + x₁² ≤ 1/2}`,
`S = {x₀² + x₁² ≤ 2}`, `V(x) = x₀² + x₁²`, and `P = diag(1, 1/2) ≻ 0`,
`IsEllipsoidSafetySOSCert` holds and certifies `R_a ⊆ {V ≤ 1} ⊆ {xᵀ P x ≤ 1}` and `R_a ⊆ S`. -/
theorem witness_isEllipsoidSafetySOSCert :
    let driftPoly : Fin 2 → MvPolynomial (Fin 2 ⊕ Fin 1) ℝ :=
      ![-MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inl 1) -
          MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 1) ^ 2,
        -MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inl 1) + MvPolynomial.X (Sum.inr 0)]
    let lyapPoly : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
    let safePoly : MvPolynomial (Fin 2) ℝ := 2 - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)
    let initPoly : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C (1 / 2) - (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)
    let attackPoly : MvPolynomial (Fin 2 ⊕ Fin 1) ℝ := 1 - MvPolynomial.X (Sum.inr 0) ^ 2
    let Pmat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1 / 2]
    IsEllipsoidSafetySOSCert safePoly initPoly lyapPoly attackPoly driftPoly Pmat 1 1 1 1 1 ∧
      reachableSet (evalPolyField driftPoly) (polySuperlevelSet initPoly)
        (polyAttackRelation attackPoly) ⊆ polySublevelOne lyapPoly ∧
      reachableSet (evalPolyField driftPoly) (polySuperlevelSet initPoly)
        (polyAttackRelation attackPoly) ⊆ ellipsoidSet Pmat ∧
      reachableSet (evalPolyField driftPoly) (polySuperlevelSet initPoly)
        (polyAttackRelation attackPoly) ⊆ polySuperlevelSet safePoly := by
  intro driftPoly lyapPoly safePoly initPoly attackPoly Pmat
  have hP_posDef : Pmat.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Pmat]
    · have hquad : star x ⬝ᵥ Pmat *ᵥ x = x 0 ^ 2 + (1 / 2) * x 1 ^ 2 := by
        simp only [star_trivial, Pmat, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
        ring
      rw [hquad]
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra hzero; push Not at hzero
        exact hx (by ext i; fin_cases i <;> simp [hzero])
      rcases hne with h0 | h1
      · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (x 1)]
      · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg (x 0)]
  have hp0 : MvPolynomial.pderiv (0 : Fin 2) lyapPoly = 2 * MvPolynomial.X 0 := by
    simp [lyapPoly, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hp1 : MvPolynomial.pderiv (1 : Fin 2) lyapPoly = 2 * MvPolynomial.X 1 := by
    simp [lyapPoly, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have hcert : IsEllipsoidSafetySOSCert safePoly initPoly lyapPoly attackPoly
      driftPoly Pmat 1 1 1 1 1 := by
    refine ⟨hP_posDef, ⟨IsSumSq.one, IsSumSq.one, IsSumSq.one, ?_, ?_, ?_⟩, IsSumSq.one, ?_⟩
    · have hid : safePoly - 1 * (1 - lyapPoly) = 1 := by dsimp [safePoly, lyapPoly]; ring
      rw [hid]; exact IsSumSq.one
    · have hid : 1 - lyapPoly - 1 * initPoly = MvPolynomial.C (1 / 2) := by
        calc 1 - lyapPoly - 1 * initPoly
            = (1 : MvPolynomial (Fin 2) ℝ) - MvPolynomial.C (1 / 2) := by
              dsimp [lyapPoly, initPoly]; ring
          _ = MvPolynomial.C (1 - 1 / 2) := by simp
          _ = MvPolynomial.C (1 / 2) := by norm_num
      rw [hid]; exact isSumSq_const_nonneg (by norm_num)
    · rw [polyLieDeriv_def, Fin.sum_univ_two, hp0, hp1]
      have hsqrt2 : (MvPolynomial.C (Real.sqrt 2) * MvPolynomial.C (Real.sqrt 2) :
          MvPolynomial (Fin 2 ⊕ Fin 1) ℝ) = MvPolynomial.C (2 : ℝ) := by
        rw [← map_mul, Real.mul_self_sqrt (by norm_num)]
      have hid : -(liftStatePoly (2 * MvPolynomial.X 0) * driftPoly 0 +
            liftStatePoly (2 * MvPolynomial.X 1) * driftPoly 1) -
          1 * (liftStatePoly lyapPoly - 1) - 1 * attackPoly =
          MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 0) +
            ((MvPolynomial.X (Sum.inl 1) - MvPolynomial.X (Sum.inr 0)) *
              (MvPolynomial.X (Sum.inl 1) - MvPolynomial.X (Sum.inr 0)) +
              (MvPolynomial.C (Real.sqrt 2) * MvPolynomial.X (Sum.inl 0) *
                MvPolynomial.X (Sum.inl 1)) *
                (MvPolynomial.C (Real.sqrt 2) * MvPolynomial.X (Sum.inl 0) *
                  MvPolynomial.X (Sum.inl 1))) := by
        dsimp [driftPoly, lyapPoly, attackPoly]
        simp only [liftStatePoly_def, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.rename_X]
        have hmul : (MvPolynomial.C (Real.sqrt 2) * MvPolynomial.X (Sum.inl 0) *
              MvPolynomial.X (Sum.inl 1) : MvPolynomial (Fin 2 ⊕ Fin 1) ℝ) *
            (MvPolynomial.C (Real.sqrt 2) * MvPolynomial.X (Sum.inl 0) *
              MvPolynomial.X (Sum.inl 1)) =
            MvPolynomial.C (2 : ℝ) * MvPolynomial.X (Sum.inl 0) ^ 2 *
              MvPolynomial.X (Sum.inl 1) ^ 2 := by
          rw [← hsqrt2]; ring
        rw [hmul, map_ofNat]; ring
      rw [hid]
      exact (IsSumSq.mul_self _).add ((IsSumSq.mul_self _).add (IsSumSq.mul_self _))
    · rw [quadFormPoly_def, Fin.sum_univ_two]
      have hsqrt : (MvPolynomial.C (Real.sqrt (1 / 2)) * MvPolynomial.C (Real.sqrt (1 / 2)) :
          MvPolynomial (Fin 2) ℝ) = MvPolynomial.C (1 / 2 : ℝ) := by
        rw [← map_mul, Real.mul_self_sqrt (by norm_num)]
      have hid : (1 - (∑ j : Fin 2, MvPolynomial.C (Pmat 0 j) *
            MvPolynomial.X 0 * MvPolynomial.X j +
            ∑ j : Fin 2, MvPolynomial.C (Pmat 1 j) *
              MvPolynomial.X 1 * MvPolynomial.X j)) - 1 * (1 - lyapPoly) =
          (MvPolynomial.C (Real.sqrt (1 / 2)) * MvPolynomial.X 1) *
            (MvPolynomial.C (Real.sqrt (1 / 2)) * MvPolynomial.X 1) := by
        dsimp [Pmat, lyapPoly]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero]
        have hmul : (MvPolynomial.C (Real.sqrt (1 / 2)) * MvPolynomial.X (1 : Fin 2)) *
            (MvPolynomial.C (Real.sqrt (1 / 2)) * MvPolynomial.X 1) =
            MvPolynomial.C (1 / 2 : ℝ) * MvPolynomial.X 1 ^ 2 := by
          rw [mul_mul_mul_comm, hsqrt, ← sq]
        have h12 : (1 : MvPolynomial (Fin 2) ℝ) - MvPolynomial.C (1 / 2) =
            MvPolynomial.C (1 / 2) := by
          rw [← map_one MvPolynomial.C, ← map_sub]; norm_num
        rw [hmul]; conv_lhs => rw [← h12]
        ring
      rw [hid]; exact IsSumSq.mul_self _
  obtain ⟨_, hreachEll, hreachS, _⟩ := repaired_cor1_safety_and_volume hcert
  exact ⟨hcert, (reachableSet_subset_polySuperlevelSet_of_sosCert hcert.2.1).1,
    hreachEll, hreachS⟩

end NonVacuityWitness

end Papers.arxiv_2304_10359
