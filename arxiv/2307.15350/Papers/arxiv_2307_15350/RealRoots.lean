module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philip Kennerberg and Ernst C. Wit, "Optimal worst-risk minimization in structural equation models
with random coefficients", arXiv:2307.15350 (v1), https://arxiv.org/abs/2307.15350. Original paper
copyright (c) 2023 Philip Kennerberg and Ernst C. Wit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_15350/README.md. -/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.List.GetD
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.Topology.Algebra.Polynomial.Basic
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Real Polynomial Root Perturbation and Generic Measure-Zero Loci

Real-algebraic and measure-theoretic root lemmas for `arXiv:2307.15350v1`
(`arXiv_version.tex`, Appendix A, Lemmas 1–4):

## Main declarations

- **Simple real root persistence**: `exists_pos_lt_existsUnique_simple_real_root`,
  `exists_simple_real_root_in_ball`, `existsUnique_simple_real_root_in_ball`.
- **Sorted real roots and continuity**: `sortedRealRoots`, `sortedRealRoots_def`,
  `sortedRealRoots_zero`, `sortedRealRoots_C`, `mem_sortedRealRoots_iff_mem_roots`,
  `mem_sortedRealRoots`, `sortedRealRoots_sortedLT`, `sortedRealRoots_nodup`,
  `length_sortedRealRoots`, `length_sortedRealRoots_le_natDegree`,
  `sortedRealRoots_getElem_strictMono`, `sortedRealRoots_getElem_lt`,
  `sortedRealRoots_eq_iff_sortedLT_and_mem`, `eventually_natDegree_eq_of_tendsto_coeff`,
  `eventually_length_sortedRealRoots_eq`, `eventually_forall_sortedRealRoots_getElem_dist_lt`,
  `eventually_sortedRealRoots_getElem_dist_lt`, `tendsto_sortedRealRoots_getElem`.
- **Multivariate polynomial zero loci**: `mvPolynomial_eq_zero_or_volume_zero`,
  `mvPolynomial_eq_zero_or_volume_zero_fin`.
- **Discriminant locus and resultant coprimality**:
  `volume_nonSeparable_locus_eq_zero_of_discr_ne_zero`, `volume_nonSeparable_locus_eq_zero`,
  `volume_not_separable_eq_zero`, `exists_nonzero_mvPoly_all_double_root`,
  `resultant_ne_zero_of_no_common_complex_root`, `volume_common_root_locus_eq_zero`.

## Source correspondence

- Appendix A, `\label{realsimple}` (lines 720–722):
  `exists_simple_real_root_in_ball`, `existsUnique_simple_real_root_in_ball`.
- Appendix A, `\label{simpleroots}` (lines 724–729):
  `sortedRealRoots`, `eventually_natDegree_eq_of_tendsto_coeff`,
  `eventually_length_sortedRealRoots_eq`, `eventually_forall_sortedRealRoots_getElem_dist_lt`,
  `tendsto_sortedRealRoots_getElem`.
- Appendix A, `\label{PolyLemma}` (lines 731–733):
  `mvPolynomial_eq_zero_or_volume_zero`, `mvPolynomial_eq_zero_or_volume_zero_fin`.
- Appendix A, `\label{discriminantLemma}` (lines 735–740) and resultant coprimality:
  `volume_nonSeparable_locus_eq_zero`, `exists_nonzero_mvPoly_all_double_root`,
  `resultant_ne_zero_of_no_common_complex_root`, `volume_common_root_locus_eq_zero`.

## Formalization Notes

1. **Appendix A, `\label{discriminantLemma}` (lines 735–740)**: the literal statement fails
   without a separability hypothesis, witnessed by `(X - C (MvPolynomial.X 0)) ^ 2`
   (`exists_nonzero_mvPoly_all_double_root`); repaired in
   `volume_nonSeparable_locus_eq_zero`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_15350

open Filter MeasureTheory Metric Topology
open Polynomial

/-! ### Section 1: Perturbation of a Simple Real Root -/

section SimpleRootPerturbation

private lemma eval_sub_eval_abs_lt {P Q : ℝ[X]} {m : ℕ} (hP : P.natDegree ≤ m)
    (hQ : Q.natDegree ≤ m) {δ M x : ℝ} (hM : 1 ≤ M) (hx : |x| ≤ M)
    (hcoeff : ∀ u ≤ m, |P.coeff u - Q.coeff u| < δ) :
    |P.eval x - Q.eval x| < ((m : ℝ) + 1) * M ^ m * δ := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP), eval_eq_sum_range' (Nat.lt_succ_of_le hQ),
    ← Finset.sum_sub_distrib]
  calc
    |∑ u ∈ Finset.range (m + 1), (P.coeff u * x ^ u - Q.coeff u * x ^ u)|
      ≤ ∑ u ∈ Finset.range (m + 1), |(P.coeff u - Q.coeff u) * x ^ u| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun u _ ↦ by rw [sub_mul])
    _ < ∑ _u ∈ Finset.range (m + 1), δ * M ^ m := by
        refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
          fun u hu ↦ ?_
        have hu_le : u ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        rw [abs_mul, abs_pow]
        have hpow := (pow_le_pow_left₀ (abs_nonneg x) hx u).trans (pow_le_pow_right₀ hM hu_le)
        exact (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_right (hcoeff u hu_le) (pow_pos (by linarith) m))
    _ = ((m : ℝ) + 1) * M ^ m * δ := by simp [Nat.cast_add]; ring

private lemma derivative_coeff_sub_abs_lt {P Q : ℝ[X]} {m : ℕ} (hP : P.natDegree ≤ m)
    (hQ : Q.natDegree ≤ m) {δ : ℝ} (hδ : 0 < δ)
    (hcoeff : ∀ u ≤ m, |P.coeff u - Q.coeff u| < δ) (u : ℕ) (hu : u ≤ m) :
    |P.derivative.coeff u - Q.derivative.coeff u| < ((m : ℝ) + 1) * δ := by
  simp only [coeff_derivative]
  by_cases hum : u < m
  · rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (u : ℝ) + 1)]
    have hmul : (u : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hum.le
    calc |P.coeff (u + 1) - Q.coeff (u + 1)| * ((u : ℝ) + 1)
        < δ * ((u : ℝ) + 1) := mul_lt_mul_of_pos_right (hcoeff (u + 1) hum) (by positivity)
      _ ≤ ((m : ℝ) + 1) * δ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hmul hδ.le
  · have hueq : u = m := le_antisymm hu (Nat.le_of_not_lt hum)
    rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (hQ.trans_lt (by omega)), zero_mul, sub_self, abs_zero]
    positivity

private lemma abs_le_max_endpoints {a b M x : ℝ} (hM : max |a| |b| ≤ M) (hx : x ∈ Set.Icc a b) :
    |x| ≤ M := by
  have ha := abs_le.mp ((le_max_left _ _).trans hM)
  have hb := abs_le.mp ((le_max_right _ _).trans hM)
  exact abs_le.mpr ⟨by linarith [hx.1, ha.1], by linarith [hx.2, hb.2]⟩

private lemma exists_pos_lt_existsUnique_simple_real_root_aux {P : ℝ[X]} {m : ℕ}
    (hm : P.natDegree ≤ m) {r : ℝ} (hr : P.IsRoot r) (hs : 0 < P.derivative.eval r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η ∈ Set.Ioo 0 ε, ∃ δ > 0, ∀ Q : ℝ[X], Q.natDegree ≤ m →
      (∀ u ≤ m, |P.coeff u - Q.coeff u| < δ) →
      ∃ r' ∈ Set.Ioo (r - η) (r + η),
        Q.IsRoot r' ∧ Q.derivative.eval r' ≠ 0 ∧ ∀ y ∈ Set.Ioo (r - η) (r + η), Q.IsRoot y →
          y = r' := by
  set s := P.derivative.eval r
  obtain ⟨δ₀, hδ₀, hcont⟩ := Metric.continuousAt_iff.mp
    (P.derivative.continuous.continuousAt (x := r)) (s / 2) (half_pos hs)
  let η : ℝ := min (ε / 2) (δ₀ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos hδ₀)
  have hη_lt_ε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hη_lt_δ₀ : η < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀)
  have hP'_Icc : ∀ x ∈ Set.Icc (r - η) (r + η), s / 2 < P.derivative.eval x := fun x hx ↦ by
    have hsub := hcont (x := x)
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    rw [Real.dist_eq, abs_lt] at hsub
    linarith [hsub.1]
  have hP_mono : StrictMonoOn P.eval (Set.Icc (r - η) (r + η)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) P.continuous.continuousOn fun x hx ↦ by
      rw [Polynomial.deriv]; exact lt_trans (half_pos hs) (hP'_Icc x (interior_subset hx))
  have hP_left : P.eval (r - η) < 0 := hr.eq_zero ▸
    hP_mono ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hP_right : 0 < P.eval (r + η) := hr.eq_zero ▸
    hP_mono ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  let M : ℝ := max 1 (max |r - η| |r + η|)
  let c₁ : ℝ := min (-P.eval (r - η)) (P.eval (r + η))
  let K : ℝ := ((m : ℝ) + 1) * M ^ m
  have hc₁ : 0 < c₁ := lt_min (neg_pos.mpr hP_left) hP_right
  have hK : 0 < K := by positivity
  let δ : ℝ := min (c₁ / K) (s / (2 * (((m : ℝ) + 1) * K)))
  have hδ_pos : 0 < δ := lt_min (div_pos hc₁ hK) (div_pos hs (by positivity))
  refine ⟨η, ⟨hη_pos, hη_lt_ε⟩, δ, hδ_pos, fun Q hQ hcoeff ↦ ?_⟩
  have hQ_eval : ∀ x ∈ Set.Icc (r - η) (r + η), |P.eval x - Q.eval x| < c₁ := fun x hx ↦
    (eval_sub_eval_abs_lt hm hQ (le_max_left 1 _)
      (abs_le_max_endpoints (le_max_right 1 _) hx) hcoeff).trans_le
      (by calc K * δ ≤ K * (c₁ / K) := mul_le_mul_of_nonneg_left (min_le_left _ _) hK.le
        _ = c₁ := mul_div_cancel₀ _ hK.ne')
  have hQ_deriv : ∀ x ∈ Set.Icc (r - η) (r + η), 0 < Q.derivative.eval x := fun x hx ↦ by
    have hder := eval_sub_eval_abs_lt
      ((natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans hm))
      ((natDegree_derivative_le Q).trans ((Nat.sub_le _ _).trans hQ))
      (le_max_left 1 _) (abs_le_max_endpoints (le_max_right 1 _) hx)
      (derivative_coeff_sub_abs_lt hm hQ hδ_pos hcoeff)
    have hlt : K * (((m : ℝ) + 1) * δ) ≤ s / 2 := by
      calc K * (((m : ℝ) + 1) * δ) = (((m : ℝ) + 1) * K) * δ := by ring
        _ ≤ (((m : ℝ) + 1) * K) * (s / (2 * (((m : ℝ) + 1) * K))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = s / 2 := by field_simp
    linarith [hP'_Icc x hx, (abs_lt.mp (hder.trans_le hlt)).2]
  have hQ_left : Q.eval (r - η) < 0 := by
    have h := (abs_lt.mp (hQ_eval (r - η) ⟨le_rfl, by linarith⟩)).1
    linarith [min_le_left (-P.eval (r - η)) (P.eval (r + η))]
  have hQ_right : 0 < Q.eval (r + η) := by
    have h := (abs_lt.mp (hQ_eval (r + η) ⟨by linarith, le_rfl⟩)).2
    linarith [min_le_right (-P.eval (r - η)) (P.eval (r + η))]
  have hQ_mono : StrictMonoOn Q.eval (Set.Icc (r - η) (r + η)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) Q.continuous.continuousOn fun x hx ↦ by
      rw [Polynomial.deriv]; exact hQ_deriv x (interior_subset hx)
  obtain ⟨r', hr'_mem, hr'_eq⟩ := intermediate_value_Icc (by linarith : r - η ≤ r + η)
    Q.continuous.continuousOn ⟨hQ_left.le, hQ_right.le⟩
  dsimp only at hr'_eq
  have hr'_Ioo : r' ∈ Set.Ioo (r - η) (r + η) :=
    ⟨lt_of_le_of_ne hr'_mem.1 fun h ↦ by rw [h, hr'_eq] at hQ_left; exact lt_irrefl _ hQ_left,
     lt_of_le_of_ne hr'_mem.2 fun h ↦ by rw [← h, hr'_eq] at hQ_right; exact lt_irrefl _ hQ_right⟩
  exact ⟨r', hr'_Ioo, hr'_eq, (hQ_deriv r' hr'_mem).ne', fun y hy_Ioo hy_root ↦
    hQ_mono.injOn (Set.Ioo_subset_Icc_self hy_Ioo) (Set.Ioo_subset_Icc_self hr'_Ioo)
      (hy_root.eq_zero.trans hr'_eq.symm)⟩

/-- **Local persistence and uniqueness of a simple real root**: if `r` is a simple real root of
`P` with `P.natDegree ≤ m`, then for every `ε > 0` there exist `0 < η < ε` and `δ > 0` such that
every `Q : ℝ[X]` of degree at most `m` whose coefficients up to `m` are within `δ` of those of `P`
has a unique root in `(r - η, r + η)`, and this root is simple. -/
theorem exists_pos_lt_existsUnique_simple_real_root {P : ℝ[X]} {m : ℕ} (hm : P.natDegree ≤ m)
    {r : ℝ} (hr : P.IsRoot r) (hderiv : P.derivative.eval r ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η ∈ Set.Ioo 0 ε, ∃ δ > 0, ∀ Q : ℝ[X], Q.natDegree ≤ m →
      (∀ u ≤ m, |P.coeff u - Q.coeff u| < δ) →
      ∃ r' ∈ Set.Ioo (r - η) (r + η),
        Q.IsRoot r' ∧ Q.derivative.eval r' ≠ 0 ∧ ∀ y ∈ Set.Ioo (r - η) (r + η), Q.IsRoot y →
          y = r' := by
  wlog hs : 0 < P.derivative.eval r generalizing P
  · have hs_neg : 0 < (-P).derivative.eval r := by
      simp only [derivative_neg, eval_neg, neg_pos]
      exact lt_of_le_of_ne (not_lt.mp hs) hderiv
    obtain ⟨η, hη, δ, hδ, h⟩ :=
      this (by simpa using hm) (by simpa using hr) (by simpa using hderiv) hs_neg
    refine ⟨η, hη, δ, hδ, fun Q hQ hcoeff ↦ ?_⟩
    obtain ⟨r', hr'_mem, hr'_root, hr'_der, huniq⟩ := h (-Q) (by simpa using hQ) fun u hu ↦ by
      rw [coeff_neg, coeff_neg, neg_sub_neg, abs_sub_comm]; exact hcoeff u hu
    exact ⟨r', hr'_mem, by simpa using hr'_root, by simpa using hr'_der,
      fun y hy hy_root ↦ huniq y hy (by simpa using hy_root)⟩
  exact exists_pos_lt_existsUnique_simple_real_root_aux hm hr hs hε

/-- **Persistence of a simple real root**: if `r` is a simple real root of `P` with
`P.natDegree ≤ m`, then for every `ε > 0` there exists `δ > 0` such that every `Q : ℝ[X]` of
degree at most `m` whose coefficients up to `m` lie within `δ` of those of `P` has a simple real
root in `(r - ε, r + ε)`. -/
theorem exists_simple_real_root_in_ball {P : ℝ[X]} {m : ℕ} (hm : P.natDegree ≤ m)
    {r : ℝ} (hr : P.IsRoot r) (hderiv : P.derivative.eval r ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ Q : ℝ[X], Q.natDegree ≤ m → (∀ u ≤ m, |P.coeff u - Q.coeff u| < δ) →
      ∃ r' ∈ Set.Ioo (r - ε) (r + ε), Q.IsRoot r' ∧ Q.derivative.eval r' ≠ 0 := by
  obtain ⟨η, hη, δ, hδ, h⟩ := exists_pos_lt_existsUnique_simple_real_root hm hr hderiv hε
  refine ⟨δ, hδ, fun Q hQ hcoeff ↦ ?_⟩
  obtain ⟨r', hr'_mem, hr'_root, hr'_der, -⟩ := h Q hQ hcoeff
  exact ⟨r', ⟨by linarith [hr'_mem.1, hη.2], by linarith [hr'_mem.2, hη.2]⟩, hr'_root, hr'_der⟩

/-- **Uniqueness of a perturbed simple real root on an isolating ball**: if in addition `r` is the
only real root of `P` in `[r - ε, r + ε]`, then for sufficiently small `δ > 0`, every nearby
polynomial `Q` of degree at most `m` has a unique root in `(r - ε, r + ε)`, and it is simple. -/
theorem existsUnique_simple_real_root_in_ball {P : ℝ[X]} {m : ℕ} (hm : P.natDegree ≤ m)
    {r : ℝ} (hr : P.IsRoot r) (hderiv : P.derivative.eval r ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ s : ℝ, P.IsRoot s → s ∈ Set.Icc (r - ε) (r + ε) → s = r) :
    ∃ δ > 0, ∀ Q : ℝ[X], Q.natDegree ≤ m → (∀ u ≤ m, |P.coeff u - Q.coeff u| < δ) →
      ∃ r' ∈ Set.Ioo (r - ε) (r + ε),
        Q.IsRoot r' ∧ Q.derivative.eval r' ≠ 0 ∧ ∀ y ∈ Set.Ioo (r - ε) (r + ε), Q.IsRoot y →
          y = r' := by
  obtain ⟨η, hη, δ₁, hδ₁, h₁⟩ := exists_pos_lt_existsUnique_simple_real_root hm hr hderiv hε
  let K : Set ℝ := Set.Icc (r - ε) (r - η) ∪ Set.Icc (r + η) (r + ε)
  have hK_comp : IsCompact K := isCompact_Icc.union isCompact_Icc
  obtain ⟨x₀, hx₀, hx₀_min⟩ := hK_comp.exists_isMinOn
    ⟨r - ε, Or.inl ⟨le_rfl, by linarith [hη.2]⟩⟩ P.continuous.abs.continuousOn
  have hc₂ : 0 < |P.eval x₀| := abs_pos.mpr fun hzero ↦ by
    have hx₀_Icc : x₀ ∈ Set.Icc (r - ε) (r + ε) := by
      rcases hx₀ with h | h <;> exact ⟨by linarith [h.1, hη.1], by linarith [h.2, hη.1]⟩
    have hx₀_eq := hsep x₀ hzero hx₀_Icc
    rcases hx₀ with h | h <;> linarith [h.1, h.2, hx₀_eq, hη.1]
  let M : ℝ := max 1 (max |r - ε| |r + ε|)
  let D : ℝ := ((m : ℝ) + 1) * M ^ m
  have hD : 0 < D := by positivity
  let δ : ℝ := min δ₁ (|P.eval x₀| / D)
  refine ⟨δ, lt_min hδ₁ (div_pos hc₂ hD), fun Q hQ hcoeff ↦ ?_⟩
  obtain ⟨r', hr'_mem, hr'_root, hr'_der, huniq⟩ :=
    h₁ Q hQ fun u hu ↦ (hcoeff u hu).trans_le (min_le_left _ _)
  refine ⟨r', ⟨by linarith [hr'_mem.1, hη.2], by linarith [hr'_mem.2, hη.2]⟩,
    hr'_root, hr'_der, fun y hy_Ioo hy_root ↦ huniq y ?_ hy_root⟩
  have hy_notK : y ∉ K := fun hyK ↦ by
    have hdiff := eval_sub_eval_abs_lt hm hQ (le_max_left 1 _)
      (abs_le_max_endpoints (le_max_right 1 _) (Set.Ioo_subset_Icc_self hy_Ioo)) hcoeff
    have hbound : D * δ ≤ |P.eval x₀| :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hD.le).trans_eq (mul_div_cancel₀ _ hD.ne')
    rw [hy_root.eq_zero, sub_zero] at hdiff
    have hmin : |P.eval x₀| ≤ |P.eval y| := hx₀_min hyK
    change |P.eval y| < D * δ at hdiff
    linarith
  by_contra hy_not
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hy_not
  rcases hy_not with h | h
  · exact hy_notK (Or.inl ⟨hy_Ioo.1.le, h⟩)
  · exact hy_notK (Or.inr ⟨h, hy_Ioo.2.le⟩)

end SimpleRootPerturbation

/-! ### Section 2: Sorted Real Roots and Continuity of Simple Real Roots -/

section SortedRealRoots

/-- The strictly increasing list of distinct real roots of a real polynomial `P`. -/
def sortedRealRoots (P : ℝ[X]) : List ℝ :=
  P.roots.toFinset.sort (· ≤ ·)

/-- Unfolding equation for `sortedRealRoots`. -/
theorem sortedRealRoots_def (P : ℝ[X]) :
    sortedRealRoots P = P.roots.toFinset.sort (· ≤ ·) := rfl

/-- The zero polynomial has empty sorted real root list. -/
@[simp, grind =]
theorem sortedRealRoots_zero : sortedRealRoots (0 : ℝ[X]) = [] := by
  simp [sortedRealRoots_def]

/-- A constant polynomial has empty sorted real root list. -/
@[simp, grind =]
theorem sortedRealRoots_C (c : ℝ) : sortedRealRoots (C c) = [] := by
  simp [sortedRealRoots_def]

/-- Membership in `sortedRealRoots P` coincides with membership in `P.roots`. -/
@[simp, grind =]
theorem mem_sortedRealRoots_iff_mem_roots {P : ℝ[X]} {r : ℝ} :
    r ∈ sortedRealRoots P ↔ r ∈ P.roots := by simp [sortedRealRoots_def]

/-- For nonzero `P : ℝ[X]`, membership in `sortedRealRoots P` coincides with `P.IsRoot`. -/
theorem mem_sortedRealRoots {P : ℝ[X]} (hP : P ≠ 0) {r : ℝ} :
    r ∈ sortedRealRoots P ↔ P.IsRoot r := by
  rw [mem_sortedRealRoots_iff_mem_roots, mem_roots hP]

/-- `sortedRealRoots P` is strictly increasing (`SortedLT`). -/
theorem sortedRealRoots_sortedLT (P : ℝ[X]) : (sortedRealRoots P).SortedLT :=
  P.roots.toFinset.sortedLT_sort

/-- `sortedRealRoots P` has no duplicate elements. -/
theorem sortedRealRoots_nodup (P : ℝ[X]) : (sortedRealRoots P).Nodup :=
  (sortedRealRoots_sortedLT P).nodup

/-- The length of `sortedRealRoots P` equals the number of distinct real roots of `P`. -/
theorem length_sortedRealRoots (P : ℝ[X]) :
    (sortedRealRoots P).length = P.roots.toFinset.card := by simp [sortedRealRoots_def]

/-- The number of distinct real roots of `P` is at most `P.natDegree`. -/
theorem length_sortedRealRoots_le_natDegree (P : ℝ[X]) :
    (sortedRealRoots P).length ≤ P.natDegree := by
  rw [length_sortedRealRoots]
  exact (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)

/-- Indexing into `sortedRealRoots P` is strictly increasing. -/
theorem sortedRealRoots_getElem_strictMono (P : ℝ[X]) :
    StrictMono (fun i : Fin (sortedRealRoots P).length ↦ (sortedRealRoots P)[i]) :=
  (sortedRealRoots_sortedLT P).strictMono_get

/-- Entries of `sortedRealRoots P` strictly increase with index. -/
theorem sortedRealRoots_getElem_lt {P : ℝ[X]} {i j : ℕ} (hi : i < (sortedRealRoots P).length)
    (hj : j < (sortedRealRoots P).length) (hij : i < j) :
    (sortedRealRoots P)[i] < (sortedRealRoots P)[j] :=
  ((sortedRealRoots_sortedLT P).getElem_lt_getElem_iff (hi := hi) (hj := hj)).mpr hij

/-- Any strictly increasing list with the same elements as `P.roots` equals
`sortedRealRoots P`. -/
theorem sortedRealRoots_eq_iff_sortedLT_and_mem {P : ℝ[X]} {l : List ℝ} (hl : l.SortedLT)
    (hmem : ∀ x, x ∈ l ↔ x ∈ P.roots) : l = sortedRealRoots P :=
  hl.eq_of_mem_iff (sortedRealRoots_sortedLT P) fun x ↦
    (hmem x).trans mem_sortedRealRoots_iff_mem_roots.symm

/-- If `P_n` has degree at most `m` and converges coefficientwise up to `m` to a nonzero
polynomial `P` of degree `m` along filter `l`, then eventually `(P_n n).natDegree = m` and
`P_n n ≠ 0`. -/
theorem eventually_natDegree_eq_of_tendsto_coeff {ι : Type*} {l : Filter ι} {P : ℝ[X]} {m : ℕ}
    (hm : P.natDegree = m) (hP : P ≠ 0) {P_n : ι → ℝ[X]} (hdeg : ∀ n, (P_n n).natDegree ≤ m)
    (htend : ∀ u ≤ m, Tendsto (fun n ↦ (P_n n).coeff u) l (𝓝 (P.coeff u))) :
    ∀ᶠ n in l, (P_n n).natDegree = m ∧ P_n n ≠ 0 := by
  have hpm : P.coeff m ≠ 0 := hm ▸ leadingCoeff_ne_zero.mpr hP
  filter_upwards [(htend m le_rfl).eventually_ne hpm] with n hn
  exact ⟨le_antisymm (hdeg n) (le_natDegree_of_ne_zero hn), fun h ↦ hn (by simp [h])⟩

private lemma rootMultiplicity_eq_one_of_isRoot_of_derivative_ne_zero {P : ℝ[X]} {r : ℝ}
    (hr : P.IsRoot r) (hderiv : P.derivative.eval r ≠ 0) : P.rootMultiplicity r = 1 := by
  have hP : P ≠ 0 := fun h ↦ hderiv (by simp [h])
  have hd : P.derivative ≠ 0 := fun h ↦ hderiv (by simp [h])
  have hm_pos : 0 < P.rootMultiplicity r := (rootMultiplicity_pos hP).mpr hr
  have hm_le := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero P r hd
  rw [rootMultiplicity_eq_zero hderiv] at hm_le
  omega

private lemma real_isRoot_iff_complex_map_isRoot (P : ℝ[X]) (x : ℝ) :
    (P.map (algebraMap ℝ ℂ)).IsRoot (x : ℂ) ↔ P.IsRoot x := by
  rw [IsRoot.def, IsRoot.def, ← Complex.coe_algebraMap, Polynomial.eval_map]
  have h := Polynomial.hom_eval₂ P (RingHom.id ℝ) (algebraMap ℝ ℂ) x
  simp only [RingHom.comp_id, Polynomial.eval₂_id] at h
  rw [← h, Complex.coe_algebraMap, Complex.ofReal_eq_zero]

private lemma eventually_real_roots_close_of_tendsto_coeff {ι : Type*} {l : Filter ι}
    {P : ℝ[X]} {m : ℕ} (hm : P.natDegree = m) (hP : P ≠ 0)
    (hsimple : ∀ r : ℝ, P.IsRoot r → P.derivative.eval r ≠ 0) {P_n : ι → ℝ[X]}
    (hdeg : ∀ n, (P_n n).natDegree ≤ m)
    (htend : ∀ u ≤ m, Tendsto (fun n ↦ (P_n n).coeff u) l (𝓝 (P.coeff u)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l,
      (∀ r : ℝ, (P_n n).IsRoot r → (P_n n).derivative.eval r ≠ 0) ∧
        ∃ hlen : (sortedRealRoots (P_n n)).length = (sortedRealRoots P).length,
          ∀ (u : ℕ) (hu : u < (sortedRealRoots P).length),
            |(sortedRealRoots (P_n n))[u]'(hlen ▸ hu) - (sortedRealRoots P)[u]| < ε := by
  classical
  let Pℂ : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hPℂ : Pℂ ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hP
  let c₀ : ℂ := Pℂ.leadingCoeff⁻¹
  have hc₀ : c₀ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hPℂ)
  let f : ℂ[X] := C c₀ * Pℂ
  have hf_monic : f.Monic := by dsimp [f]; rw [mul_comm]; exact monic_mul_leadingCoeff_inv hPℂ
  have hf_deg : f.natDegree = m := by rw [natDegree_C_mul hc₀, natDegree_map, hm]
  have hf_roots : f.roots = Pℂ.roots := roots_C_mul Pℂ hc₀
  obtain ⟨r₀, hr₀, hU, hsep⟩ := TauCeti.exists_pos_closedBall_subset_and_lt_dist
    (T := f.roots.toFinset)
    (U := fun z : ℂ ↦ if z.im = 0 then Set.univ else {w : ℂ | w.im ≠ 0})
    fun z _ ↦ by
      split_ifs with hz
      · exact Filter.univ_mem
      · exact (isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hz
  let ρ : ℝ := min ε r₀
  have hρ_pos : 0 < ρ := lt_min hε hr₀
  have hsep_ball : ∀ z ∈ f.roots, ∀ w ∈ f.roots, z ≠ w → 2 * ρ ≤ ‖z - w‖ := fun z hz w hw hzw ↦ by
    have hlt := hsep z (Multiset.mem_toFinset.mpr hz) w (Multiset.mem_toFinset.mpr hw) hzw
    rw [dist_eq_norm] at hlt
    linarith [min_le_right ε r₀]
  obtain ⟨δc, hδc, hball⟩ :=
    hf_monic.exists_countP_roots_mem_ball_eq_rootMultiplicity hρ_pos hsep_ball
  have hP_lead : P.coeff m ≠ 0 := hm ▸ leadingCoeff_ne_zero.mpr hP
  have h_complex_close : ∀ᶠ n in l,
      ∀ i < m, ‖((P_n n).coeff m : ℂ)⁻¹ * ((P_n n).coeff i : ℂ) - f.coeff i‖ < δc := by
    have h_tend : ∀ i < m,
        Tendsto (fun n ↦ ((P_n n).coeff m : ℂ)⁻¹ * ((P_n n).coeff i : ℂ)) l
          (𝓝 (f.coeff i)) := fun i hi ↦ by
      have hf_coeff : f.coeff i = (P.coeff m : ℂ)⁻¹ * (P.coeff i : ℂ) := by
        simp [f, c₀, Pℂ, coeff_C_mul, Complex.coe_algebraMap, hm, leadingCoeff]
      rw [hf_coeff]
      exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp (htend m le_rfl)).inv₀
        (Complex.ofReal_ne_zero.mpr hP_lead)).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (htend i hi.le))
    have hall : ∀ᶠ n in l, ∀ i ∈ Finset.range m,
        ‖((P_n n).coeff m : ℂ)⁻¹ * ((P_n n).coeff i : ℂ) - f.coeff i‖ < δc :=
      (eventually_all_finset (Finset.range m)).mpr fun i hi ↦
        (Metric.tendsto_nhds.mp (h_tend i (Finset.mem_range.mp hi)) δc hδc).mono
          fun _ h ↦ by simpa only [dist_eq_norm] using h
    exact hall.mono fun n hn i hi ↦ hn i (Finset.mem_range.mpr hi)
  have h_real_roots : ∀ᶠ n in l, ∀ r ∈ P.roots.toFinset,
      ∃ y ∈ Set.Ioo (r - ρ) (r + ρ), (P_n n).IsRoot y ∧ (P_n n).derivative.eval y ≠ 0 := by
    refine (eventually_all_finset P.roots.toFinset).mpr fun r hr ↦ ?_
    have hr_root : P.IsRoot r := (mem_roots hP).mp (Multiset.mem_toFinset.mp hr)
    obtain ⟨δr, hδr, hQr⟩ :=
      exists_simple_real_root_in_ball hm.le hr_root (hsimple r hr_root) hρ_pos
    have hall := (eventually_all_finset (Finset.range (m + 1))).mpr fun u hu ↦
      Metric.tendsto_nhds.mp (htend u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))) δr hδr
    exact hall.mono fun n hn ↦ hQr (P_n n) (hdeg n) fun u hu ↦ by
      rw [abs_sub_comm, ← Real.dist_eq]
      exact hn u (Finset.mem_range.mpr (Nat.lt_succ_of_le hu))
  filter_upwards [eventually_natDegree_eq_of_tendsto_coeff hm hP hdeg htend,
    h_complex_close, h_real_roots] with n ⟨hn_deg, hn_ne⟩ hn_c hn_r
  let g_n : ℂ[X] := C (((P_n n).coeff m : ℂ)⁻¹) * (P_n n).map (algebraMap ℝ ℂ)
  have hg_inv_ne : (((P_n n).coeff m : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (hn_deg ▸ leadingCoeff_ne_zero.mpr hn_ne))
  have hg_monic : g_n.Monic := by
    have hlc : ((P_n n).map (algebraMap ℝ ℂ)).leadingCoeff = ((P_n n).coeff m : ℂ) := by
      rw [leadingCoeff_map, Complex.coe_algebraMap, leadingCoeff, hn_deg]
    simpa [g_n, hlc, mul_comm] using
      monic_mul_leadingCoeff_inv
        ((Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hn_ne)
  obtain ⟨hg_count, hg_in_balls⟩ := hball g_n hg_monic
    (by rw [hf_deg, natDegree_C_mul hg_inv_ne, natDegree_map, hn_deg]) fun i hi ↦ by
      rw [hf_deg] at hi
      simpa [g_n, coeff_C_mul, coeff_map, Complex.coe_algebraMap] using hn_c i hi
  have hg_roots : g_n.roots = ((P_n n).map (algebraMap ℝ ℂ)).roots := roots_C_mul _ hg_inv_ne
  let y : ℝ → ℝ := fun r ↦ if hr : r ∈ P.roots.toFinset then (hn_r r hr).choose else 0
  have hy_spec : ∀ {r : ℝ}, r ∈ P.roots.toFinset →
      y r ∈ Set.Ioo (r - ρ) (r + ρ) ∧ (P_n n).IsRoot (y r) ∧
        (P_n n).derivative.eval (y r) ≠ 0 := fun {r} hr ↦ by
    dsimp only [y]; rw [dite_eq_left hr]; exact (hn_r r hr).choose_spec
  let rootList : List ℝ := (sortedRealRoots P).map y
  have hl_sorted : rootList.SortedLT := by
    refine List.sortedLT_iff_pairwise.mpr (List.pairwise_map.mpr ?_)
    refine ((sortedRealRoots_sortedLT P).pairwise).imp_of_mem fun {r₁ r₂} hr₁ hr₂ hlt ↦ ?_
    have hr₁_fin := Multiset.mem_toFinset.mpr (mem_sortedRealRoots_iff_mem_roots.mp hr₁)
    have hr₂_fin := Multiset.mem_toFinset.mpr (mem_sortedRealRoots_iff_mem_roots.mp hr₂)
    have hr₁_root := (mem_roots hP).mp (Multiset.mem_toFinset.mp hr₁_fin)
    have hr₂_root := (mem_roots hP).mp (Multiset.mem_toFinset.mp hr₂_fin)
    have hsep12 := hsep_ball (r₁ : ℂ)
      (hf_roots ▸ (mem_roots hPℂ).mpr ((real_isRoot_iff_complex_map_isRoot P r₁).mpr hr₁_root))
      (r₂ : ℂ)
      (hf_roots ▸ (mem_roots hPℂ).mpr ((real_isRoot_iff_complex_map_isRoot P r₂).mpr hr₂_root))
      (Complex.ofReal_injective.ne hlt.ne)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr hlt), neg_sub] at hsep12
    linarith [(hy_spec hr₁_fin).1.2, (hy_spec hr₂_fin).1.1]
  have hx_mem_l : ∀ x : ℝ, (P_n n).IsRoot x → ∃ r ∈ P.roots.toFinset, x = y r := by
    intro x hx
    have hPnℂ : (P_n n).map (algebraMap ℝ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hn_ne
    have hxc : (x : ℂ) ∈ g_n.roots :=
      hg_roots ▸ (mem_roots hPnℂ).mpr ((real_isRoot_iff_complex_map_isRoot (P_n n) x).mpr hx)
    obtain ⟨z, hz, hzx⟩ := hg_in_balls (x : ℂ) hxc
    have hzim : z.im = 0 := by
      by_contra hne
      have him := hU z (Multiset.mem_toFinset.mpr hz) (mem_closedBall.mpr
        (by rw [dist_eq_norm]; exact hzx.le.trans (min_le_right ε r₀)))
      simp [hne] at him
    let r : ℝ := z.re
    have hrz : (r : ℂ) = z := Complex.ext rfl (by simp [hzim])
    have hr_root : P.IsRoot r := (real_isRoot_iff_complex_map_isRoot P r).mp
      (hrz.symm ▸ (mem_roots hPℂ).mp (hf_roots ▸ hz))
    have hr_fin : r ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hr_root)
    have hf_mult : f.rootMultiplicity z = 1 := by
      rw [rootMultiplicity_C_mul hc₀, ← hrz]
      dsimp only [Pℂ]
      rw [← Complex.coe_algebraMap, ← eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective r]
      exact rootMultiplicity_eq_one_of_isRoot_of_derivative_ne_zero hr_root (hsimple r hr_root)
    obtain ⟨w, hw⟩ := Multiset.card_eq_one.mp
      ((Multiset.countP_eq_card_filter _ _).symm.trans ((hg_count z hz).trans hf_mult))
    have hy_spec_r := hy_spec hr_fin
    have hyc : (y r : ℂ) ∈ g_n.roots := hg_roots ▸ (mem_roots hPnℂ).mpr
      ((real_isRoot_iff_complex_map_isRoot (P_n n) (y r)).mpr hy_spec_r.2.1)
    have hy_ball : (y r : ℂ) ∈ Metric.ball z ρ := by
      rw [mem_ball, dist_eq_norm, ← hrz, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_lt]
      exact ⟨by linarith [hy_spec_r.1.1], by linarith [hy_spec_r.1.2]⟩
    have hxm := Multiset.mem_filter.mpr ⟨hxc, mem_ball.mpr (by rw [dist_eq_norm]; exact hzx)⟩
    have hym := Multiset.mem_filter.mpr ⟨hyc, hy_ball⟩
    rw [hw, Multiset.mem_singleton] at hxm hym
    exact ⟨r, hr_fin, Complex.ofReal_injective (hxm.trans hym.symm)⟩
  have hl_eq : rootList = sortedRealRoots (P_n n) := by
    refine sortedRealRoots_eq_iff_sortedLT_and_mem hl_sorted fun x ↦ ?_
    rw [mem_roots hn_ne]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨r, hr, hrx, rfl⟩ := List.mem_map.mp hx
      exact (hy_spec (Multiset.mem_toFinset.mpr
        (mem_sortedRealRoots_iff_mem_roots.mp hr))).2.1
    · obtain ⟨r, hr_fin, rfl⟩ := hx_mem_l x hx
      exact List.mem_map.mpr ⟨r, mem_sortedRealRoots_iff_mem_roots.mpr
        (Multiset.mem_toFinset.mp hr_fin), rfl⟩
  have hlen : (sortedRealRoots (P_n n)).length = (sortedRealRoots P).length := by
    rw [← hl_eq, List.length_map]
  refine ⟨fun x hx ↦ ?_, hlen, fun u hu ↦ ?_⟩
  · obtain ⟨r, hr_fin, rfl⟩ := hx_mem_l x hx
    exact (hy_spec hr_fin).2.2
  · have hget : (sortedRealRoots (P_n n))[u]'(hlen ▸ hu) = y ((sortedRealRoots P)[u]) := by
      rw [List.getElem_of_eq hl_eq.symm]
      simp only [rootList, List.getElem_map]
    rw [hget]
    have hyu := (hy_spec (Multiset.mem_toFinset.mpr
      (mem_sortedRealRoots_iff_mem_roots.mp (List.getElem_mem hu)))).1
    exact abs_lt.mpr ⟨by linarith [hyu.1, min_le_left ε r₀], by linarith [hyu.2, min_le_left ε r₀]⟩

/-- **Persistence of real-root count and simplicity**: if `P ≠ 0` of degree `m` has only simple
real roots, and `P_n` has degree at most `m` and converges coefficientwise to `P` along filter `l`,
then eventually `P_n` has the same number of distinct real roots as `P`, and all real roots of `P_n`
are simple. -/
theorem eventually_length_sortedRealRoots_eq {ι : Type*} {l : Filter ι} {P : ℝ[X]} {m : ℕ}
    (hm : P.natDegree = m) (hP : P ≠ 0) (hsimple : ∀ r : ℝ, P.IsRoot r → P.derivative.eval r ≠ 0)
    {P_n : ι → ℝ[X]} (hdeg : ∀ n, (P_n n).natDegree ≤ m)
    (htend : ∀ u ≤ m, Tendsto (fun n ↦ (P_n n).coeff u) l (𝓝 (P.coeff u))) :
    ∀ᶠ n in l,
      (sortedRealRoots (P_n n)).length = (sortedRealRoots P).length ∧
        ∀ r : ℝ, (P_n n).IsRoot r → (P_n n).derivative.eval r ≠ 0 :=
  (eventually_real_roots_close_of_tendsto_coeff hm hP hsimple hdeg htend one_pos).mono
    fun _ ⟨hsimp, hlen, _⟩ ↦ ⟨hlen, hsimp⟩

/-- **Uniform convergence of ordered real roots (indexed form)**: under the hypotheses of
`eventually_length_sortedRealRoots_eq`, for every `ε > 0` eventually
`(sortedRealRoots (P_n n)).length = (sortedRealRoots P).length` and every `u`-th real root of
`P_n n` is within `ε` of the `u`-th real root of `P`. -/
theorem eventually_forall_sortedRealRoots_getElem_dist_lt {ι : Type*} {l : Filter ι} {P : ℝ[X]}
    {m : ℕ} (hm : P.natDegree = m) (hP : P ≠ 0)
    (hsimple : ∀ r : ℝ, P.IsRoot r → P.derivative.eval r ≠ 0) {P_n : ι → ℝ[X]}
    (hdeg : ∀ n, (P_n n).natDegree ≤ m)
    (htend : ∀ u ≤ m, Tendsto (fun n ↦ (P_n n).coeff u) l (𝓝 (P.coeff u)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∃ hlen : (sortedRealRoots (P_n n)).length = (sortedRealRoots P).length,
      ∀ (u : ℕ) (hu : u < (sortedRealRoots P).length),
        |(sortedRealRoots (P_n n))[u]'(hlen ▸ hu) - (sortedRealRoots P)[u]| < ε :=
  (eventually_real_roots_close_of_tendsto_coeff hm hP hsimple hdeg htend hε).mono
    fun _ ⟨_, hlen, hdist⟩ ↦ ⟨hlen, hdist⟩

/-- **Single-index convergence of ordered real roots with exact bounds**: for each valid index
`u < (sortedRealRoots P).length` and `ε > 0`, eventually
`u < (sortedRealRoots (P_n n)).length` and
`|(sortedRealRoots (P_n n))[u] - (sortedRealRoots P)[u]| < ε`. -/
theorem eventually_sortedRealRoots_getElem_dist_lt {ι : Type*} {l : Filter ι} {P : ℝ[X]} {m : ℕ}
    (hm : P.natDegree = m) (hP : P ≠ 0) (hsimple : ∀ r : ℝ, P.IsRoot r → P.derivative.eval r ≠ 0)
    {P_n : ι → ℝ[X]} (hdeg : ∀ n, (P_n n).natDegree ≤ m)
    (htend : ∀ u ≤ m, Tendsto (fun n ↦ (P_n n).coeff u) l (𝓝 (P.coeff u)))
    {u : ℕ} (hu : u < (sortedRealRoots P).length) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∃ hu_n : u < (sortedRealRoots (P_n n)).length,
      |(sortedRealRoots (P_n n))[u]'hu_n - (sortedRealRoots P)[u]| < ε :=
  (eventually_forall_sortedRealRoots_getElem_dist_lt hm hP hsimple hdeg htend hε).mono
    fun _ ⟨hlen, hdist⟩ ↦ ⟨hlen ▸ hu, hdist u hu⟩

/-- **Convergence of ordered real roots**: for each `u < (sortedRealRoots P).length`, the
`u`-th smallest real root of `P_n n` converges along filter `l` to the `u`-th smallest real root
of `P`. -/
theorem tendsto_sortedRealRoots_getElem {ι : Type*} {l : Filter ι} {P : ℝ[X]} {m : ℕ}
    (hm : P.natDegree = m) (hP : P ≠ 0) (hsimple : ∀ r : ℝ, P.IsRoot r → P.derivative.eval r ≠ 0)
    {P_n : ι → ℝ[X]} (hdeg : ∀ n, (P_n n).natDegree ≤ m)
    (htend : ∀ u ≤ m, Tendsto (fun n ↦ (P_n n).coeff u) l (𝓝 (P.coeff u)))
    {u : ℕ} (hu : u < (sortedRealRoots P).length) :
    Tendsto (fun n ↦ (sortedRealRoots (P_n n)).getD u 0) l (𝓝 ((sortedRealRoots P)[u])) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  refine (eventually_sortedRealRoots_getElem_dist_lt hm hP hsimple hdeg htend hu hε).mono
    fun n ⟨hu_n, hdist⟩ ↦ ?_
  rwa [Real.dist_eq, List.getD_eq_getElem _ _ hu_n]

end SortedRealRoots

/-! ### Section 3: Zero Locus of Multivariate Polynomials -/

section MvPolynomialZeroLocus

/-- Any real multivariate polynomial in finitely many variables is either identically zero or
vanishes on a set of Lebesgue measure zero. -/
theorem mvPolynomial_eq_zero_or_volume_zero {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℝ) :
    P = 0 ∨ MeasureTheory.volume {x : ι → ℝ | MvPolynomial.eval x P = 0} = 0 :=
  (em (P = 0)).imp_right (MvPolynomial.volume_setOfPred_eval_eq_zero P)

/-- Specialization of `mvPolynomial_eq_zero_or_volume_zero` to `ℝ^n`. -/
theorem mvPolynomial_eq_zero_or_volume_zero_fin (n : ℕ) (P : MvPolynomial (Fin n) ℝ) :
    P = 0 ∨ MeasureTheory.volume {x : Fin n → ℝ | MvPolynomial.eval x P = 0} = 0 :=
  mvPolynomial_eq_zero_or_volume_zero P

end MvPolynomialZeroLocus

/-! ### Section 4: Discriminant Locus, Counterexample, and Resultant Coprimality -/

section DiscriminantAndResultant

/-- If `P` is a univariate polynomial over `MvPolynomial ι ℝ` with `P ≠ 0` and `P.discr ≠ 0`,
then the non-separable or degree-drop locus where `P.leadingCoeff` or `P.discr` vanishes has
Lebesgue measure zero, and outside this null set the specialization preserves `natDegree`, is
separable, and has only simple real roots. -/
theorem volume_nonSeparable_locus_eq_zero_of_discr_ne_zero {ι : Type*} [Fintype ι]
    {P : (MvPolynomial ι ℝ)[X]} (hP : P ≠ 0) (hdiscr : P.discr ≠ 0) :
    let N : Set (ι → ℝ) :=
      {θ : ι → ℝ | MvPolynomial.eval θ P.leadingCoeff = 0 ∨ MvPolynomial.eval θ P.discr = 0}
    MeasureTheory.volume N = 0 ∧ ∀ θ ∉ N,
      (P.map (MvPolynomial.eval θ)).natDegree = P.natDegree ∧
        (P.map (MvPolynomial.eval θ)).Separable ∧
        ∀ r : ℝ, (P.map (MvPolynomial.eval θ)).IsRoot r →
          (P.map (MvPolynomial.eval θ)).derivative.eval r ≠ 0 := by
  intro N
  have hN_vol : MeasureTheory.volume N = 0 := by
    change MeasureTheory.volume
      ({θ : ι → ℝ | MvPolynomial.eval θ P.leadingCoeff = 0} ∪
        {θ : ι → ℝ | MvPolynomial.eval θ P.discr = 0}) = 0
    exact measure_union_null
      (MvPolynomial.volume_setOfPred_eval_eq_zero P.leadingCoeff (leadingCoeff_ne_zero.mpr hP))
      (MvPolynomial.volume_setOfPred_eval_eq_zero P.discr hdiscr)
  refine ⟨hN_vol, fun θ hθ ↦ ?_⟩
  rw [Set.mem_ofPred_eq, not_or] at hθ
  have hsep := (P.separable_map_iff_map_discr_ne_zero _ hθ.1).mpr hθ.2
  refine ⟨natDegree_map_of_leadingCoeff_ne_zero _ hθ.1, hsep, fun r hr ↦ ?_⟩
  simpa using hsep.eval₂_derivative_ne_zero (RingHom.id ℝ) (by simpa [IsRoot.def] using hr)

/-- **Repaired generic simple-root theorem**: if a univariate polynomial `P` over
`MvPolynomial ι ℝ` admits a parameter `θ₀` whose specialization preserves `natDegree` and is
separable, then the locus `N` where `P.leadingCoeff` or `P.discr` vanishes has Lebesgue measure
zero, and for every `θ ∉ N`, `P.map (MvPolynomial.eval θ)` has degree `P.natDegree`, is separable,
and has only simple real roots. -/
theorem volume_nonSeparable_locus_eq_zero {ι : Type*} [Fintype ι]
    {P : (MvPolynomial ι ℝ)[X]} (θ₀ : ι → ℝ)
    (hdeg₀ : (P.map (MvPolynomial.eval θ₀)).natDegree = P.natDegree)
    (hsep₀ : (P.map (MvPolynomial.eval θ₀)).Separable) :
    let N : Set (ι → ℝ) :=
      {θ : ι → ℝ | MvPolynomial.eval θ P.leadingCoeff = 0 ∨ MvPolynomial.eval θ P.discr = 0}
    MeasureTheory.volume N = 0 ∧ ∀ θ ∉ N,
      (P.map (MvPolynomial.eval θ)).natDegree = P.natDegree ∧
        (P.map (MvPolynomial.eval θ)).Separable ∧
        ∀ r : ℝ, (P.map (MvPolynomial.eval θ)).IsRoot r →
          (P.map (MvPolynomial.eval θ)).derivative.eval r ≠ 0 := by
  have hmap_ne : P.map (MvPolynomial.eval θ₀) ≠ 0 := hsep₀.ne_zero
  have hP : P ≠ 0 := fun h ↦ hmap_ne (by simp [h])
  have hlc₀ : MvPolynomial.eval θ₀ P.leadingCoeff ≠ 0 := by
    rw [leadingCoeff, ← coeff_map, ← hdeg₀, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hmap_ne
  have hd₀ : MvPolynomial.eval θ₀ P.discr ≠ 0 :=
    (P.separable_map_iff_map_discr_ne_zero _ hlc₀).mp hsep₀
  exact volume_nonSeparable_locus_eq_zero_of_discr_ne_zero hP fun h ↦ hd₀ (by simp [h])

/-- Under the existence of a degree-preserving separable specialization `θ₀`, the set of
parameters `θ` where `P.map (MvPolynomial.eval θ)` fails to be separable has measure zero. -/
theorem volume_not_separable_eq_zero {ι : Type*} [Fintype ι] {P : (MvPolynomial ι ℝ)[X]}
    (θ₀ : ι → ℝ) (hdeg₀ : (P.map (MvPolynomial.eval θ₀)).natDegree = P.natDegree)
    (hsep₀ : (P.map (MvPolynomial.eval θ₀)).Separable) :
    MeasureTheory.volume {θ : ι → ℝ | ¬ (P.map (MvPolynomial.eval θ)).Separable} = 0 := by
  obtain ⟨hN, hgood⟩ := volume_nonSeparable_locus_eq_zero θ₀ hdeg₀ hsep₀
  exact measure_mono_null (fun θ hθ ↦ by by_contra hnot; exact hθ (hgood θ hnot).2.1) hN

/-- **Counterexample to an unconditional discriminant simple-root lemma**: for any `n ≥ 1`, the
nonzero polynomial `(X - C (MvPolynomial.X 0)) ^ 2` over `MvPolynomial (Fin n) ℝ` has zero
discriminant, and for every `θ : Fin n → ℝ`, its specialization has the double real root `θ 0`
(hence is nowhere separable, on a set of infinite Lebesgue measure). -/
theorem exists_nonzero_mvPoly_all_double_root {n : ℕ} (hn : 1 ≤ n) :
    let i₀ : Fin n := ⟨0, hn⟩
    let P : (MvPolynomial (Fin n) ℝ)[X] := (X - C (MvPolynomial.X i₀)) ^ 2
    P ≠ 0 ∧ P.discr = 0 ∧
      (∀ θ : Fin n → ℝ, (P.map (MvPolynomial.eval θ)).IsRoot (θ i₀) ∧
        (P.map (MvPolynomial.eval θ)).derivative.eval (θ i₀) = 0 ∧
        ¬ (P.map (MvPolynomial.eval θ)).Separable) ∧
      MeasureTheory.volume {θ : Fin n → ℝ | ¬ (P.map (MvPolynomial.eval θ)).Separable} = ⊤ := by
  intro i₀ P
  have hP : P ≠ 0 := ((monic_X_sub_C _).pow 2).ne_zero
  have hdeg : P.degree = 2 := by rw [degree_pow, degree_X_sub_C]; norm_num
  have hdiscr : P.discr = 0 := by
    rw [discr_of_degree_eq_two hdeg]
    have hP_exp : P = X ^ 2 - C (2 * MvPolynomial.X i₀) * X + C (MvPolynomial.X i₀ ^ 2) := by
      dsimp only [P]; rw [sub_sq, C_pow, C_mul, C_ofNat]; ring
    rw [hP_exp]
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    simp; ring
  have hforall : ∀ θ : Fin n → ℝ,
      (P.map (MvPolynomial.eval θ)).IsRoot (θ i₀) ∧
        (P.map (MvPolynomial.eval θ)).derivative.eval (θ i₀) = 0 ∧
        ¬ (P.map (MvPolynomial.eval θ)).Separable := fun θ ↦ by
    have hmap : P.map (MvPolynomial.eval θ) = (X - C (θ i₀)) ^ 2 := by simp [P]
    have hroot : (P.map (MvPolynomial.eval θ)).IsRoot (θ i₀) := by rw [hmap, IsRoot.def]; simp
    have hder : (P.map (MvPolynomial.eval θ)).derivative.eval (θ i₀) = 0 := by
      rw [hmap, derivative_pow]; simp
    exact ⟨hroot, hder, fun hsep ↦
      hsep.eval₂_derivative_ne_zero (RingHom.id ℝ) (by simpa [IsRoot.def] using hroot) hder⟩
  refine ⟨hP, hdiscr, hforall, ?_⟩
  have huniv : {θ : Fin n → ℝ | ¬ (P.map (MvPolynomial.eval θ)).Separable} = Set.univ := by
    ext θ; simp [(hforall θ).2.2]
  rw [huniv]
  change Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)) Set.univ = ⊤
  rw [Measure.pi_univ]
  simp only [Real.volume_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.top_pow (Nat.ne_of_gt hn)

private lemma natDegree_eq_zero_of_no_complex_root {f : ℝ[X]}
    (hno : ∀ z : ℂ, aeval z f ≠ 0) : f.natDegree = 0 := by
  by_contra hpos
  have hdegℂ : 0 < (f.map (algebraMap ℝ ℂ)).degree :=
    natDegree_pos_iff_degree_pos.mp (by rw [natDegree_map]; exact Nat.pos_of_ne_zero hpos)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (f.map (algebraMap ℝ ℂ)) hdegℂ.ne'
  exact hno z (by rwa [aeval_def, eval₂_eq_eval_map])

/-- If two real polynomials `f` and `g` have degrees `d₁` and `d₂` and share no common complex
root, then their resultant `f.resultant g d₁ d₂` is nonzero. -/
theorem resultant_ne_zero_of_no_common_complex_root {f g : ℝ[X]} {d₁ d₂ : ℕ}
    (hd₁ : f.natDegree = d₁) (hd₂ : g.natDegree = d₂)
    (hno : ∀ z : ℂ, aeval z f = 0 → aeval z g ≠ 0) :
    f.resultant g d₁ d₂ ≠ 0 := by
  rw [← hd₁, ← hd₂]
  by_cases hf : f = 0
  · have hg_ne : g ≠ 0 := fun h ↦ hno 0 (by simp [hf]) (by simp [h])
    have hg_deg := natDegree_eq_zero_of_no_complex_root fun z ↦ hno z (by simp [hf])
    rw [hf, hg_deg, resultant_zero_left, pow_zero, one_mul]
    exact pow_ne_zero _ (by rw [← hg_deg]; exact leadingCoeff_ne_zero.mpr hg_ne)
  · by_cases hg : g = 0
    · have hf_deg := natDegree_eq_zero_of_no_complex_root fun z hz ↦ hno z hz (by simp [hg])
      rw [hg, hf_deg, resultant_zero_right, pow_zero, one_mul]
      exact pow_ne_zero _ (by rw [← hf_deg]; exact leadingCoeff_ne_zero.mpr hf)
    · let fℂ : ℂ[X] := f.map (algebraMap ℝ ℂ)
      let gℂ : ℂ[X] := g.map (algebraMap ℝ ℂ)
      have hfℂ : fℂ ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hf
      have hcop : IsCoprime fℂ gℂ := by
        by_contra hncop
        let d := EuclideanDomain.gcd fℂ gℂ
        have hd0 : d ≠ 0 := fun h ↦ hfℂ (EuclideanDomain.gcd_eq_zero_iff.mp h).1
        have hnu : ¬ IsUnit d := fun hu ↦ by
          obtain ⟨u, hu⟩ := hu
          have hab := EuclideanDomain.gcd_eq_gcd_ab fℂ gℂ
          refine hncop ⟨EuclideanDomain.gcdA fℂ gℂ * ↑u⁻¹,
            EuclideanDomain.gcdB fℂ gℂ * ↑u⁻¹, ?_⟩
          calc EuclideanDomain.gcdA fℂ gℂ * ↑u⁻¹ * fℂ +
                EuclideanDomain.gcdB fℂ gℂ * ↑u⁻¹ * gℂ
              = (fℂ * EuclideanDomain.gcdA fℂ gℂ + gℂ * EuclideanDomain.gcdB fℂ gℂ) *
                  ↑u⁻¹ := by ring
            _ = (u : ℂ[X]) * (u⁻¹ : ℂ[X]ˣ) := by
                have hd_eq : EuclideanDomain.gcd fℂ gℂ = (u : ℂ[X]) := hu.symm
                rw [← hab, hd_eq]
            _ = 1 := u.mul_inv
        have hdeg_pos : 0 < d.degree := by
          by_contra hle
          have hdC := eq_C_of_degree_le_zero (not_lt.mp hle)
          have hc : d.coeff 0 ≠ 0 := fun h ↦ hd0 (by rw [hdC, h, C_0])
          exact hnu (hdC ▸ isUnit_C.mpr (Ne.isUnit hc))
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_root d hdeg_pos.ne'
        exact hno z
          (by rw [aeval_def, eval₂_eq_eval_map]
              exact eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_left fℂ gℂ) hz)
          (by rw [aeval_def, eval₂_eq_eval_map]
              exact eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_right fℂ gℂ) hz)
      have hresℂ := Polynomial.resultant_ne_zero fℂ gℂ hcop
      rw [resultant_map_of_natDegree_eq (algebraMap ℝ ℂ) (natDegree_map _) (natDegree_map _)]
        at hresℂ
      exact fun h ↦ hresℂ (by simp [h])

/-- **Generic resultant coprimality**: if `P Q : (MvPolynomial ι ℝ)[X]` satisfy `P.natDegree ≤ d₁`,
`Q.natDegree ≤ d₂`, `d₁ ≠ 0 ∨ d₂ ≠ 0`, and there exists `θ₀ : ι → ℝ` where the resultant at
bounds `(d₁, d₂)` is nonzero, then the resultant vanishes on a set `N` of Lebesgue measure zero,
and for every `θ ∉ N`, `P_θ` and `Q_θ` are coprime and share no common root in `ℂ` or `ℝ`. -/
theorem volume_common_root_locus_eq_zero {ι : Type*} [Fintype ι]
    {P Q : (MvPolynomial ι ℝ)[X]} {d₁ d₂ : ℕ} (hdP : P.natDegree ≤ d₁) (hdQ : Q.natDegree ≤ d₂)
    (hd : d₁ ≠ 0 ∨ d₂ ≠ 0) (θ₀ : ι → ℝ)
    (hres₀ : (P.map (MvPolynomial.eval θ₀)).resultant
      (Q.map (MvPolynomial.eval θ₀)) d₁ d₂ ≠ 0) :
    let N : Set (ι → ℝ) := {θ : ι → ℝ | MvPolynomial.eval θ (P.resultant Q d₁ d₂) = 0}
    MeasureTheory.volume N = 0 ∧ ∀ θ ∉ N,
      IsCoprime (P.map (MvPolynomial.eval θ)) (Q.map (MvPolynomial.eval θ)) ∧
        (∀ z : ℂ, aeval z (P.map (MvPolynomial.eval θ)) = 0 →
          aeval z (Q.map (MvPolynomial.eval θ)) ≠ 0) ∧
        (∀ x : ℝ, (P.map (MvPolynomial.eval θ)).IsRoot x →
          ¬ (Q.map (MvPolynomial.eval θ)).IsRoot x) := by
  intro N
  have hres_poly : P.resultant Q d₁ d₂ ≠ 0 := fun hzero ↦
    hres₀ (by rw [resultant_map_map, hzero, map_zero])
  refine ⟨MvPolynomial.volume_setOfPred_eval_eq_zero (P.resultant Q d₁ d₂) hres_poly,
    fun θ hθ ↦ ?_⟩
  have hres_ne : (P.map (MvPolynomial.eval θ)).resultant
      (Q.map (MvPolynomial.eval θ)) d₁ d₂ ≠ 0 := by
    rw [resultant_map_map]; simpa [N] using hθ
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant
    (P.map (MvPolynomial.eval θ)) (Q.map (MvPolynomial.eval θ))
    ((natDegree_map_le).trans hdP) ((natDegree_map_le).trans hdQ) hd
  set r := (P.map (MvPolynomial.eval θ)).resultant (Q.map (MvPolynomial.eval θ)) d₁ d₂
  have hcop : IsCoprime (P.map (MvPolynomial.eval θ)) (Q.map (MvPolynomial.eval θ)) :=
    ⟨C r⁻¹ * p, C r⁻¹ * q, by
      calc C r⁻¹ * p * P.map (MvPolynomial.eval θ) + C r⁻¹ * q * Q.map (MvPolynomial.eval θ)
          = C r⁻¹ * (P.map (MvPolynomial.eval θ) * p + Q.map (MvPolynomial.eval θ) * q) := by ring
        _ = C r⁻¹ * C r := by rw [hpq]
        _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hres_ne, C_1]⟩
  refine ⟨hcop, fun z hzP hzQ ↦ ?_, fun x hxP hxQ ↦ ?_⟩
  · obtain ⟨a, b, hab⟩ := hcop; have hev := congrArg (aeval z) hab; simp [hzP, hzQ] at hev
  · obtain ⟨a, b, hab⟩ := hcop; have hev := congrArg (eval x) hab
    simp [hxP.eq_zero, hxQ.eq_zero] at hev

end DiscriminantAndResultant

end Papers.arxiv_2307_15350
