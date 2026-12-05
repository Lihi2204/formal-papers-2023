module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori,
"Self-exciting negative binomial distribution process and critical properties of intensity
distribution", arXiv:2301.06726v2 (20230501.v2.2.tex), https://arxiv.org/abs/2301.06726.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2301_06726.TrajectorySDE

/-!
# Time-Rescaling Compensator and Inter-Jump Root Equation

This module formalizes the cumulative time-rescaling compensator `\eqref{eq:time-rescaling}` and
the inter-jump root-finding equation `\eqref{eq:solve}` from Section 4 ("Numerical verification")
of Sakuraba, Kurebayashi, Hisakado, and Mori (`arXiv:2301.06726v2`, `20230501.v2.2.tex`), using
standard Lean axioms.

## Main declarations

- **Time-rescaling compensator (`\eqref{eq:time-rescaling}`)**:
  `HawkesNBD.markedArrivalRatePath`, `HawkesNBD.markedArrivalRatePath_pos`,
  `HawkesNBD.markedCompensator`, `HawkesNBD.markedCompensator_zero`,
  `HawkesNBD.integral_Ioc_markedArrivalRatePath_before_first`,
  `HawkesNBD.integral_Ioc_exp_relaxation`,
  `HawkesNBD.integral_Ioc_markedArrivalRatePath_interjump`,
  `HawkesNBD.integrableOn_markedArrivalRatePath_Ioc_of_le`,
  `HawkesNBD.markedCompensator_sub_eq_interjump`.
- **Inter-jump root-finding equation (`\eqref{eq:solve}`)**:
  `HawkesNBD.hawkesInterarrivalTarget`, `HawkesNBD.hawkesInterarrivalTarget_zero`,
  `HawkesNBD.hawkesInterarrivalTarget_zero_state`,
  `HawkesNBD.continuous_hawkesInterarrivalTarget`,
  `HawkesNBD.hasDerivAt_hawkesInterarrivalTarget`,
  `HawkesNBD.strictMono_hawkesInterarrivalTarget`,
  `HawkesNBD.tendsto_hawkesInterarrivalTarget_atTop`,
  `HawkesNBD.existsUnique_hawkesInterarrivalTarget_eq_zero`,
  `HawkesNBD.hawkesInterarrivalStep`, `HawkesNBD.hawkesInterarrivalStep_spec`,
  `HawkesNBD.hawkesInterarrivalStep_zero_state`,
  `HawkesNBD.measurable_hawkesInterarrivalStep`.

## Source correspondence

- `20230501.v2.2.tex` (`\label{sec:Numerical}`, lines 757--790):
  - `\eqref{eq:time-rescaling}`: `markedArrivalRatePath`, `markedCompensator`,
    `integral_Ioc_markedArrivalRatePath_before_first`,
    `integral_Ioc_markedArrivalRatePath_interjump`, `markedCompensator_sub_eq_interjump`.
  - `\eqref{eq:solve}`: `hawkesInterarrivalTarget`,
    `existsUnique_hawkesInterarrivalTarget_eq_zero`, `hawkesInterarrivalStep`,
    `hawkesInterarrivalStep_spec`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_06726.HawkesNBD

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators MeasureTheory

/-! ### Time-rescaling compensator and inter-jump root equation -/

section TimeRescalingCompensator

/-- Continuous-time marked Hawkes jump arrival-rate path
$\hat{\nu}(s) = \frac{\ln(\omega + 1)}{\omega} \hat{\lambda}(s)$. -/
def markedArrivalRatePath {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ) (t : ℕ → ℝ) (m : ℕ → ℕ)
    (s : ℝ) : ℝ :=
  nbdArrivalRate ω (markedIntensityPath ν₀ nVec τVec t m s)

/-- Definitional unfolding of `HawkesNBD.markedArrivalRatePath`. -/
theorem markedArrivalRatePath_def {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ) (t : ℕ → ℝ)
    (m : ℕ → ℕ) (s : ℝ) :
    markedArrivalRatePath ν₀ ω nVec τVec t m s =
      nbdArrivalRate ω (markedIntensityPath ν₀ nVec τVec t m s) := rfl

/-- Positivity of `markedArrivalRatePath` for positive baseline `ν₀ > 0`, `ω > 0`, and nonnegative
weights and memory lengths. -/
theorem markedArrivalRatePath_pos {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 < ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k)
    (t : ℕ → ℝ) (m : ℕ → ℕ) (s : ℝ) :
    0 < markedArrivalRatePath ν₀ ω nVec τVec t m s := by
  rw [markedArrivalRatePath_def, markedIntensityPath_def]
  exact nbdArrivalRate_pos hω (add_pos_of_pos_of_nonneg hν₀
    (Finset.sum_nonneg fun k _ ↦ markedExcessPath_nonneg hn hτ t m s k))

/-- Cumulative time-rescaling compensator `\eqref{eq:time-rescaling}`:
$\Lambda(T) = \int_{(0, T]} \hat{\nu}(u)\,\mathrm{d}u$. -/
def markedCompensator {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ) (t : ℕ → ℝ) (m : ℕ → ℕ)
    (T : ℝ) : ℝ :=
  ∫ u in Ioc 0 T, markedArrivalRatePath ν₀ ω nVec τVec t m u

/-- Definitional unfolding of `HawkesNBD.markedCompensator`. -/
theorem markedCompensator_def {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ) (t : ℕ → ℝ)
    (m : ℕ → ℕ) (T : ℝ) :
    markedCompensator ν₀ ω nVec τVec t m T =
      ∫ u in Ioc 0 T, markedArrivalRatePath ν₀ ω nVec τVec t m u := rfl

@[simp, grind =]
theorem markedCompensator_zero {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ) (t : ℕ → ℝ)
    (m : ℕ → ℕ) :
    markedCompensator ν₀ ω nVec τVec t m 0 = 0 := by
  simp [markedCompensator_def]

/-- Closed-form cumulative arrival integral on `(0, s]` prior to the first jump (`0 ≤ s ≤ t 0`). -/
theorem integral_Ioc_markedArrivalRatePath_before_first {K : ℕ} (ν₀ ω : ℝ)
    (nVec τVec : Fin K → ℝ) {t : ℕ → ℝ} (ht_mono : Monotone t) (m : ℕ → ℕ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ t 0) :
    ∫ u in Ioc 0 s, markedArrivalRatePath ν₀ ω nVec τVec t m u =
      (Real.log (ω + 1) / ω) * (ν₀ * s) := by
  rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hcongr : ∫ u in Ioo 0 s, markedArrivalRatePath ν₀ ω nVec τVec t m u =
      ∫ _ in Ioo 0 s, (Real.log (ω + 1) / ω) * ν₀ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [markedArrivalRatePath_def, markedIntensityPath_def, nbdArrivalRate_def,
      Finset.sum_eq_zero fun k _ ↦
        markedExcessPath_eq_zero_of_lt nVec τVec ht_mono m (hu.2.trans_le hs) k, add_zero]
  rw [hcongr, setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc, sub_zero, max_eq_left hs0]
  ring

/-- Exact integral of the exponential relaxation kernel `exp (-(u - a) / τ)` on `(a, b]`. -/
theorem integral_Ioc_exp_relaxation {τ a b : ℝ} (hτ : τ ≠ 0) (hab : a ≤ b) :
    ∫ u in Ioc a b, Real.exp (-(u - a) / τ) = τ * (1 - Real.exp (-(b - a) / τ)) := by
  let F : ℝ → ℝ := fun u ↦ -τ * Real.exp (-(u - a) / τ)
  have hderiv : ∀ u ∈ Set.uIcc a b, HasDerivAt F (Real.exp (-(u - a) / τ)) u := fun u _ ↦ by
    have harg : HasDerivAt (fun x : ℝ ↦ -(x - a) / τ) (-1 / τ) u :=
      (((hasDerivAt_id u).sub_const a).neg.div_const τ).congr_deriv (by ring)
    exact ((harg.exp).const_mul (-τ)).congr_deriv (by field_simp [hτ])
  rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-(u - a) / τ)).intervalIntegrable a b)]
  simp only [F, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
  ring

/-- Exact inter-jump relaxation integral of `markedArrivalRatePath` on `(t i, s]` for
`t i ≤ s ≤ t (i + 1)` when `StrictMono t` and `∀ k, τVec k ≠ 0`. -/
theorem integral_Ioc_markedArrivalRatePath_interjump {K : ℕ} (ν₀ ω : ℝ)
    (nVec : Fin K → ℝ) {τVec : Fin K → ℝ} (hτ : ∀ k, τVec k ≠ 0) {t : ℕ → ℝ}
    (ht_mono : StrictMono t) (m : ℕ → ℕ) {i : ℕ} {s : ℝ} (hs_ge : t i ≤ s)
    (hs_le : s ≤ t (i + 1)) :
    ∫ u in Ioc (t i) s, markedArrivalRatePath ν₀ ω nVec τVec t m u =
      (Real.log (ω + 1) / ω) * (ν₀ * (s - t i) +
        ∑ k : Fin K, markedExcessPath nVec τVec t m (t i) k * τVec k *
          (1 - Real.exp (-(s - t i) / τVec k))) := by
  let g : ℝ → ℝ := fun u ↦ (Real.log (ω + 1) / ω) * (ν₀ +
    ∑ k : Fin K, markedExcessPath nVec τVec t m (t i) k * Real.exp (-(u - t i) / τVec k))
  have hcongr : ∫ u in Ioc (t i) s, markedArrivalRatePath ν₀ ω nVec τVec t m u =
      ∫ u in Ioc (t i) s, g u := by
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [markedArrivalRatePath_def, markedIntensityPath_def, nbdArrivalRate_def]
    dsimp only [g]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦
      markedExcessPath_interjump_eq nVec τVec ht_mono m hu.1.le (hu.2.trans_le hs_le) k
  rw [hcongr]
  dsimp only [g]
  have hint_exp (k : Fin K) :
      IntegrableOn (fun u : ℝ ↦ markedExcessPath nVec τVec t m (t i) k *
        Real.exp (-(u - t i) / τVec k)) (Ioc (t i) s) :=
    ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [integral_const_mul,
    integral_add (integrableOn_const measure_Ioc_lt_top.ne)
      (integrable_finsetSum Finset.univ fun k _ ↦ hint_exp k),
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hs_ge),
    mul_comm (s - t i) ν₀, integral_finsetSum Finset.univ fun k _ ↦ hint_exp k]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_Ioc_exp_relaxation (hτ k) hs_ge, mul_assoc]

/-- Local integrability of `markedArrivalRatePath` on `(0, b]` whenever `b ≤ t N` for a strictly
monotone jump-time sequence `t`. -/
theorem integrableOn_markedArrivalRatePath_Ioc_of_le {K : ℕ} (ν₀ ω : ℝ)
    (nVec τVec : Fin K → ℝ) {t : ℕ → ℝ} (ht_mono : StrictMono t) (m : ℕ → ℕ)
    {N : ℕ} {b : ℝ} (hb : b ≤ t N) :
    IntegrableOn (markedArrivalRatePath ν₀ ω nVec τVec t m) (Ioc 0 b) := by
  let f : ℝ → ℝ := fun u ↦ nbdArrivalRate ω (ν₀ +
    ∑ k : Fin K, ∑ j ∈ Finset.range (N + 1), if t j ≤ u then
      (nVec k / τVec k) * Real.exp (-(u - t j) / τVec k) * (m j : ℝ) else 0)
  have hf_int : IntegrableOn f (Ioc 0 b) := by
    have hsum : IntegrableOn (fun u : ℝ ↦ ∑ k : Fin K, ∑ j ∈ Finset.range (N + 1),
        if t j ≤ u then (nVec k / τVec k) * Real.exp (-(u - t j) / τVec k) * (m j : ℝ)
        else 0) (Ioc 0 b) :=
      integrable_finsetSum Finset.univ fun k _ ↦ integrable_finsetSum (Finset.range (N + 1))
        fun j _ ↦ ((((by fun_prop : Continuous fun u : ℝ ↦
            (nVec k / τVec k) * Real.exp (-(u - t j) / τVec k) *
              (m j : ℝ)).continuousOn.integrableOn_Icc).mono_set
          Ioc_subset_Icc_self).indicator (measurableSet_Ici (a := t j))).congr_fun
      (fun u _ ↦ by by_cases h : t j ≤ u <;> simp [h]) measurableSet_Ioc
    exact (((integrableOn_const (C := ν₀) measure_Ioc_lt_top.ne).add hsum).const_mul
      (Real.log (ω + 1) / ω)).congr
      (ae_of_all _ fun u ↦ by dsimp only [f]; rw [nbdArrivalRate_def]; rfl)
  refine hf_int.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
  dsimp only [f]; rw [markedArrivalRatePath_def, markedIntensityPath_def]; congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [markedExcessPath_def, tsum_eq_sum (s := Finset.range (N + 1))]
  intro j hj
  have hgt : u < t j := (hu.2.trans hb).trans_lt (ht_mono (Nat.lt_of_lt_of_le (Nat.lt_succ_self N)
    (not_lt.mp (Finset.mem_range.not.mp hj))))
  simp [hgt.not_ge]

/-- Compensator increment `Λ(s) - Λ(t_i)` on `[t_i, t_{i+1}]` in closed form. -/
theorem markedCompensator_sub_eq_interjump {K : ℕ} (ν₀ ω : ℝ) (nVec : Fin K → ℝ)
    {τVec : Fin K → ℝ} (hτ : ∀ k, τVec k ≠ 0) {t : ℕ → ℝ} (ht0 : 0 ≤ t 0)
    (ht_mono : StrictMono t) (m : ℕ → ℕ) {i : ℕ} {s : ℝ} (hs_ge : t i ≤ s)
    (hs_le : s ≤ t (i + 1)) :
    markedCompensator ν₀ ω nVec τVec t m s - markedCompensator ν₀ ω nVec τVec t m (t i) =
      (Real.log (ω + 1) / ω) * (ν₀ * (s - t i) +
        ∑ k : Fin K, markedExcessPath nVec τVec t m (t i) k * τVec k *
          (1 - Real.exp (-(s - t i) / τVec k))) := by
  have hti0 : 0 ≤ t i := ht0.trans (ht_mono.monotone (Nat.zero_le i))
  have hint_path :=
    integrableOn_markedArrivalRatePath_Ioc_of_le ν₀ ω nVec τVec ht_mono m hs_le
  rw [markedCompensator_def, markedCompensator_def, ← Ioc_union_Ioc_eq_Ioc hti0 hs_ge,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_path.mono_set (Ioc_subset_Ioc_right hs_ge))
      (hint_path.mono_set (Ioc_subset_Ioc_left hti0)),
    add_sub_cancel_left, integral_Ioc_markedArrivalRatePath_interjump ν₀ ω nVec hτ ht_mono m
      hs_ge hs_le]

/-- Root-finding objective `\eqref{eq:solve}` for the inter-arrival time `Δ = t_i - t_{i-1}`:
$\nu_0 \Delta + \sum_{k=1}^K z_{k, i-1} \tau_k (1 - \mathrm{e}^{-\Delta/\tau_k}) -
\frac{\omega \Lambda'}{\ln(\omega + 1)}$. -/
def hawkesInterarrivalTarget {K : ℕ} (ν₀ : ℝ) (τVec zPrev : Fin K → ℝ) (ω Λ' Δ : ℝ) : ℝ :=
  ν₀ * Δ + (∑ k : Fin K, zPrev k * τVec k * (1 - Real.exp (-Δ / τVec k))) -
    ω * Λ' / Real.log (ω + 1)

/-- Definitional unfolding of `HawkesNBD.hawkesInterarrivalTarget`. -/
theorem hawkesInterarrivalTarget_def {K : ℕ} (ν₀ : ℝ) (τVec zPrev : Fin K → ℝ) (ω Λ' Δ : ℝ) :
    hawkesInterarrivalTarget ν₀ τVec zPrev ω Λ' Δ =
      ν₀ * Δ + (∑ k : Fin K, zPrev k * τVec k * (1 - Real.exp (-Δ / τVec k))) -
        ω * Λ' / Real.log (ω + 1) := rfl

@[simp, grind =]
theorem hawkesInterarrivalTarget_zero {K : ℕ} (ν₀ : ℝ) (τVec zPrev : Fin K → ℝ) (ω Λ' : ℝ) :
    hawkesInterarrivalTarget ν₀ τVec zPrev ω Λ' 0 = -(ω * Λ' / Real.log (ω + 1)) := by
  simp [hawkesInterarrivalTarget_def]

@[simp, grind =]
theorem hawkesInterarrivalTarget_zero_state {K : ℕ} (ν₀ : ℝ) (τVec : Fin K → ℝ) (ω Λ' Δ : ℝ) :
    hawkesInterarrivalTarget ν₀ τVec 0 ω Λ' Δ = ν₀ * Δ - ω * Λ' / Real.log (ω + 1) := by
  simp [hawkesInterarrivalTarget_def]

/-- Continuity of `hawkesInterarrivalTarget` in `Δ`. -/
theorem continuous_hawkesInterarrivalTarget {K : ℕ} (ν₀ : ℝ) (τVec zPrev : Fin K → ℝ)
    (ω Λ' : ℝ) :
    Continuous (hawkesInterarrivalTarget ν₀ τVec zPrev ω Λ') := by
  rw [show hawkesInterarrivalTarget ν₀ τVec zPrev ω Λ' = fun Δ ↦
      ν₀ * Δ + (∑ k : Fin K, zPrev k * τVec k * (1 - Real.exp (-Δ / τVec k))) -
        ω * Λ' / Real.log (ω + 1) from funext (hawkesInterarrivalTarget_def ν₀ τVec zPrev ω Λ')]
  fun_prop

/-- Exact derivative of `hawkesInterarrivalTarget` with respect to `Δ` when `∀ k, τVec k ≠ 0`. -/
theorem hasDerivAt_hawkesInterarrivalTarget {K : ℕ} (ν₀ : ℝ) {τVec : Fin K → ℝ}
    (hτ : ∀ k, τVec k ≠ 0) (zPrev : Fin K → ℝ) (ω Λ' Δ : ℝ) :
    HasDerivAt (hawkesInterarrivalTarget ν₀ τVec zPrev ω Λ')
      (ν₀ + ∑ k : Fin K, zPrev k * Real.exp (-Δ / τVec k)) Δ := by
  have hlin : HasDerivAt (fun x : ℝ ↦ ν₀ * x) ν₀ Δ := by
    simpa using (hasDerivAt_id Δ).const_mul ν₀
  have hterm (k : Fin K) :
      HasDerivAt (fun x : ℝ ↦ zPrev k * τVec k * (1 - Real.exp (-x / τVec k)))
        (zPrev k * Real.exp (-Δ / τVec k)) Δ := by
    have harg : HasDerivAt (fun x : ℝ ↦ -x / τVec k) (-1 / τVec k) Δ :=
      ((hasDerivAt_neg Δ).div_const (τVec k)).congr_deriv (by ring)
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x / τVec k))
        ((1 / τVec k) * Real.exp (-Δ / τVec k)) Δ :=
      ((hasDerivAt_const Δ (1 : ℝ)).sub harg.exp).congr_deriv (by ring)
    exact (hsub.const_mul (zPrev k * τVec k)).congr_deriv (by field_simp [hτ k])
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
  exact ((hlin.add hsum).sub_const (ω * Λ' / Real.log (ω + 1))).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ (hawkesInterarrivalTarget_def ν₀ τVec zPrev ω Λ' x).symm)

/-- Strict monotonicity of `hawkesInterarrivalTarget` on `ℝ` for `0 < ν₀`, `0 < τVec k`,
and `0 ≤ zPrev k`. -/
theorem strictMono_hawkesInterarrivalTarget {K : ℕ} {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {τVec zPrev : Fin K → ℝ} (hτ : ∀ k, 0 < τVec k) (hz : ∀ k, 0 ≤ zPrev k) (ω Λ' : ℝ) :
    StrictMono (hawkesInterarrivalTarget ν₀ τVec zPrev ω Λ') := by
  refine strictMono_of_deriv_pos fun Δ ↦ ?_
  rw [(hasDerivAt_hawkesInterarrivalTarget ν₀ (fun k ↦ (hτ k).ne') zPrev ω Λ' Δ).deriv]
  exact add_pos_of_pos_of_nonneg hν₀
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hz k) (Real.exp_pos _).le)

private lemma hawkesInterarrivalTarget_ge_linear {K : ℕ} (ν₀ : ℝ) {τVec zPrev : Fin K → ℝ}
    (hτ : ∀ k, 0 < τVec k) (hz : ∀ k, 0 ≤ zPrev k) (ω Λ' : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ν₀ * Δ - ω * Λ' / Real.log (ω + 1) ≤ hawkesInterarrivalTarget ν₀ τVec zPrev ω Λ' Δ := by
  rw [hawkesInterarrivalTarget_def]
  have hsum : 0 ≤ ∑ k : Fin K, zPrev k * τVec k * (1 - Real.exp (-Δ / τVec k)) := by
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (hz k) (hτ k).le) ?_
    have hexp : Real.exp (-Δ / τVec k) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hΔ) (hτ k).le)
    linarith
  linarith

/-- Divergence `hawkesInterarrivalTarget ν₀ τVec zPrev ω Λ' Δ → +∞` as `Δ → +∞`. -/
theorem tendsto_hawkesInterarrivalTarget_atTop {K : ℕ} {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {τVec zPrev : Fin K → ℝ} (hτ : ∀ k, 0 < τVec k) (hz : ∀ k, 0 ≤ zPrev k) (ω Λ' : ℝ) :
    Tendsto (hawkesInterarrivalTarget ν₀ τVec zPrev ω Λ') atTop atTop := by
  have hlin : Tendsto (fun Δ : ℝ ↦ ν₀ * Δ - ω * Λ' / Real.log (ω + 1)) atTop atTop :=
    (tendsto_id.const_mul_atTop hν₀).atTop_add tendsto_const_nhds
  exact tendsto_atTop_mono' atTop (Filter.Eventually.mono (eventually_ge_atTop (0 : ℝ))
    fun Δ hΔ ↦ hawkesInterarrivalTarget_ge_linear ν₀ hτ hz ω Λ' hΔ) hlin

/-- Existence and uniqueness of a nonnegative root `Δ ≥ 0` solving `\eqref{eq:solve}` for
`0 < ν₀`, `0 < ω`, `0 < τVec k`, `0 ≤ zPrev k`, and `0 ≤ Λ'`. -/
theorem existsUnique_hawkesInterarrivalTarget_eq_zero {K : ℕ} {ν₀ ω Λ' : ℝ}
    {τVec zPrev : Fin K → ℝ} (hν₀ : 0 < ν₀) (hω : 0 < ω) (hτ : ∀ k, 0 < τVec k)
    (hz : ∀ k, 0 ≤ zPrev k) (hΛ : 0 ≤ Λ') :
    ∃! Δ : ℝ, 0 ≤ Δ ∧ hawkesInterarrivalTarget ν₀ τVec zPrev ω Λ' Δ = 0 := by
  have hlog : 0 < Real.log (ω + 1) := Real.log_pos (by linarith)
  let B : ℝ := ω * Λ' / (ν₀ * Real.log (ω + 1))
  have hB_nn : 0 ≤ B := div_nonneg (mul_nonneg hω.le hΛ) (mul_pos hν₀ hlog).le
  have hf0 : hawkesInterarrivalTarget ν₀ τVec zPrev ω Λ' 0 ≤ 0 := by
    rw [hawkesInterarrivalTarget_zero]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg hω.le hΛ) hlog.le)
  have hfB : 0 ≤ hawkesInterarrivalTarget ν₀ τVec zPrev ω Λ' B := by
    have hge := hawkesInterarrivalTarget_ge_linear ν₀ hτ hz ω Λ' hB_nn
    have hlin0 : ν₀ * B - ω * Λ' / Real.log (ω + 1) = 0 := by
      dsimp only [B]; field_simp [hν₀.ne', hlog.ne']; ring
    linarith
  obtain ⟨Δ₀, hΔ₀_mem, hΔ₀_eq⟩ := intermediate_value_Icc hB_nn
    (continuous_hawkesInterarrivalTarget ν₀ τVec zPrev ω Λ').continuousOn ⟨hf0, hfB⟩
  refine ⟨Δ₀, ⟨hΔ₀_mem.1, hΔ₀_eq⟩, fun Δ ⟨_, hΔ_eq⟩ ↦ ?_⟩
  exact (strictMono_hawkesInterarrivalTarget hν₀ hτ hz ω Λ').injective (hΔ_eq.trans hΔ₀_eq.symm)

/-- Canonical nonnegative inter-arrival root `Δ ≥ 0` solving `\eqref{eq:solve}`, defined via
`sInf` on `{Δ ≥ 0 | 0 ≤ hawkesInterarrivalTarget ... Δ}` in the valid parameter domain and
totalized to `0` outside it. -/
def hawkesInterarrivalStep {K : ℕ} (ν₀ : ℝ) (τVec zPrev : Fin K → ℝ) (ω Λ' : ℝ) : ℝ :=
  if 0 < ν₀ ∧ 0 < ω ∧ (∀ k, 0 < τVec k) ∧ (∀ k, 0 ≤ zPrev k) ∧ 0 ≤ Λ' then
    sInf {Δ : ℝ | 0 ≤ Δ ∧ 0 ≤ hawkesInterarrivalTarget ν₀ τVec zPrev ω Λ' Δ}
  else 0

/-- Definitional unfolding of `HawkesNBD.hawkesInterarrivalStep`. -/
theorem hawkesInterarrivalStep_def {K : ℕ} (ν₀ : ℝ) (τVec zPrev : Fin K → ℝ) (ω Λ' : ℝ) :
    hawkesInterarrivalStep ν₀ τVec zPrev ω Λ' =
      if 0 < ν₀ ∧ 0 < ω ∧ (∀ k, 0 < τVec k) ∧ (∀ k, 0 ≤ zPrev k) ∧ 0 ≤ Λ' then
        sInf {Δ : ℝ | 0 ≤ Δ ∧ 0 ≤ hawkesInterarrivalTarget ν₀ τVec zPrev ω Λ' Δ}
      else 0 := rfl

/-- Complete root characterization, upper bound, strict positivity criterion, and uniqueness for
`hawkesInterarrivalStep`. -/
theorem hawkesInterarrivalStep_spec {K : ℕ} {ν₀ ω Λ' : ℝ} {τVec zPrev : Fin K → ℝ}
    (hν₀ : 0 < ν₀) (hω : 0 < ω) (hτ : ∀ k, 0 < τVec k) (hz : ∀ k, 0 ≤ zPrev k) (hΛ : 0 ≤ Λ') :
    let Δ₀ := hawkesInterarrivalStep ν₀ τVec zPrev ω Λ'
    0 ≤ Δ₀ ∧
      hawkesInterarrivalTarget ν₀ τVec zPrev ω Λ' Δ₀ = 0 ∧
      Δ₀ ≤ ω * Λ' / (ν₀ * Real.log (ω + 1)) ∧
      (0 < Δ₀ ↔ 0 < Λ') ∧
      ∀ Δ : ℝ, 0 ≤ Δ → (hawkesInterarrivalTarget ν₀ τVec zPrev ω Λ' Δ = 0 ↔ Δ = Δ₀) := by
  intro Δ₀
  have hlog : 0 < Real.log (ω + 1) := Real.log_pos (by linarith)
  have hmono := strictMono_hawkesInterarrivalTarget hν₀ hτ hz ω Λ'
  obtain ⟨r, ⟨hr0, hreq⟩, hruniq⟩ :=
    existsUnique_hawkesInterarrivalTarget_eq_zero hν₀ hω hτ hz hΛ
  have hset : {Δ : ℝ | 0 ≤ Δ ∧ 0 ≤ hawkesInterarrivalTarget ν₀ τVec zPrev ω Λ' Δ} = Ici r := by
    ext Δ; simp only [mem_ofPred_eq, mem_Ici]
    exact ⟨fun ⟨_, hfΔ⟩ ↦ hmono.le_iff_le.mp (hreq.symm ▸ hfΔ),
      fun hle ↦ ⟨hr0.trans hle, hreq ▸ hmono.monotone hle⟩⟩
  have hΔ₀_eq : Δ₀ = r := by
    dsimp only [Δ₀]
    rw [hawkesInterarrivalStep_def, ite_eq_left ⟨hν₀, hω, hτ, hz, hΛ⟩, hset, csInf_Ici]
  have hupper : Δ₀ ≤ ω * Λ' / (ν₀ * Real.log (ω + 1)) := by
    have hge := hawkesInterarrivalTarget_ge_linear ν₀ hτ hz ω Λ' (hΔ₀_eq ▸ hr0)
    rw [hΔ₀_eq, hreq] at hge
    rw [le_div_iff₀ (mul_pos hν₀ hlog)]
    have hmul : ν₀ * r ≤ ω * Λ' / Real.log (ω + 1) := by linarith
    have := mul_le_mul_of_nonneg_right hmul hlog.le
    rw [div_mul_cancel₀ _ hlog.ne'] at this
    rw [hΔ₀_eq]; linarith
  have hpos_iff : 0 < Δ₀ ↔ 0 < Λ' := by
    refine ⟨fun hpos ↦ ?_, fun hΛ_pos ↦ lt_of_le_of_ne (hΔ₀_eq ▸ hr0) fun h0 ↦ ?_⟩
    · by_contra hle
      have hΛ0 : Λ' = 0 := le_antisymm (not_lt.mp hle) hΛ
      have : Δ₀ ≤ 0 := by simpa [hΛ0] using hupper
      linarith
    · have hf0 := hΔ₀_eq ▸ hreq
      rw [← h0, hawkesInterarrivalTarget_zero] at hf0
      linarith [div_pos (mul_pos hω hΛ_pos) hlog]
  exact ⟨hΔ₀_eq ▸ hr0, hΔ₀_eq ▸ hreq, hupper, hpos_iff, fun Δ hΔ ↦
    ⟨fun hf ↦ (hruniq Δ ⟨hΔ, hf⟩).trans hΔ₀_eq.symm, fun h ↦ h ▸ hΔ₀_eq ▸ hreq⟩⟩

@[simp, grind =]
theorem hawkesInterarrivalStep_zero_state {K : ℕ} {ν₀ ω Λ' : ℝ} {τVec : Fin K → ℝ}
    (hν₀ : 0 < ν₀) (hω : 0 < ω) (hτ : ∀ k, 0 < τVec k) (hΛ : 0 ≤ Λ') :
    hawkesInterarrivalStep ν₀ τVec 0 ω Λ' = ω * Λ' / (ν₀ * Real.log (ω + 1)) := by
  have hlog : 0 < Real.log (ω + 1) := Real.log_pos (by linarith)
  have hspec := (hawkesInterarrivalStep_spec hν₀ hω hτ (fun _ : Fin K ↦ le_rfl) hΛ).2.2.2.2
  symm
  refine (hspec (ω * Λ' / (ν₀ * Real.log (ω + 1)))
    (div_nonneg (mul_nonneg hω.le hΛ) (mul_pos hν₀ hlog).le)).mp ?_
  rw [hawkesInterarrivalTarget_def]
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  field_simp [hν₀.ne', hlog.ne']; ring

/-- Joint measurability of `hawkesInterarrivalStep` in `(zPrev, Λ')`. -/
@[fun_prop]
theorem measurable_hawkesInterarrivalStep {K : ℕ} (ν₀ : ℝ) (τVec : Fin K → ℝ) (ω : ℝ) :
    Measurable (fun q : (Fin K → ℝ) × ℝ ↦ hawkesInterarrivalStep ν₀ τVec q.1 ω q.2) := by
  by_cases hp : 0 < ν₀ ∧ 0 < ω ∧ ∀ k, 0 < τVec k
  · rcases hp with ⟨hν₀, hω, hτ⟩
    have hV : MeasurableSet {q : (Fin K → ℝ) × ℝ | (∀ k, 0 ≤ q.1 k) ∧ 0 ≤ q.2} := by
      simpa [Set.ofPred_and, Set.ofPred_forall] using
        (MeasurableSet.iInter fun k ↦ measurableSet_le measurable_const
          ((measurable_pi_apply k).comp
            (measurable_fst : Measurable fun q : (Fin K → ℝ) × ℝ ↦ q.1))).inter
          (measurableSet_le measurable_const measurable_snd)
    refine measurable_of_Iic fun c ↦ ?_
    have hpre : (fun q : (Fin K → ℝ) × ℝ ↦ hawkesInterarrivalStep ν₀ τVec q.1 ω q.2) ⁻¹' Iic c =
        ({q | (∀ k, 0 ≤ q.1 k) ∧ 0 ≤ q.2} ∩
          {q | 0 ≤ c ∧ 0 ≤ hawkesInterarrivalTarget ν₀ τVec q.1 ω q.2 c}) ∪
        ({q | (∀ k, 0 ≤ q.1 k) ∧ 0 ≤ q.2}ᶜ ∩ {_q | 0 ≤ c}) := by
      ext ⟨z, Λ'⟩
      simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
      by_cases hzΛ : (∀ k, 0 ≤ z k) ∧ 0 ≤ Λ'
      · obtain ⟨h0, hreq, _, _, _⟩ := hawkesInterarrivalStep_spec hν₀ hω hτ hzΛ.1 hzΛ.2
        have hmono := strictMono_hawkesInterarrivalTarget hν₀ hτ hzΛ.1 ω Λ'
        have hiff : hawkesInterarrivalStep ν₀ τVec z ω Λ' ≤ c ↔
            0 ≤ c ∧ 0 ≤ hawkesInterarrivalTarget ν₀ τVec z ω Λ' c :=
          ⟨fun hle ↦ ⟨h0.trans hle, hreq ▸ hmono.monotone hle⟩,
            fun ⟨_, hfc⟩ ↦ hmono.le_iff_le.mp (hreq.symm ▸ hfc)⟩
        rw [hiff]; tauto
      · rw [hawkesInterarrivalStep_def,
          ite_eq_right fun h ↦ hzΛ ⟨h.2.2.2.1, h.2.2.2.2⟩]; tauto
    rw [hpre]
    have hcont : Continuous (fun q : (Fin K → ℝ) × ℝ ↦
        hawkesInterarrivalTarget ν₀ τVec q.1 ω q.2 c) := by
      simp_rw [hawkesInterarrivalTarget_def]; fun_prop
    exact (hV.inter ((MeasurableSet.const _).inter
      (measurableSet_le measurable_const hcont.measurable))).union
      (hV.compl.inter (MeasurableSet.const _))
  · suffices (fun q : (Fin K → ℝ) × ℝ ↦ hawkesInterarrivalStep ν₀ τVec q.1 ω q.2) = fun _ ↦ 0 by
      rw [this]; exact measurable_const
    ext ⟨z, Λ'⟩; rw [hawkesInterarrivalStep_def, ite_eq_right fun h ↦ hp ⟨h.1, h.2.1, h.2.2.1⟩]

end TimeRescalingCompensator

end

end Papers.arxiv_2301_06726.HawkesNBD
