module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Herdegen, Cosimo Munari, "An
   elementary proof of the dual representation of Expected Shortfall", arXiv:2306.14506 (v1),
   https://arxiv.org/abs/2306.14506. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14506.Properties
public import Papers.arxiv_2306_14506.DualMeasures
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dual Representation of Expected Shortfall (Proposition 2, Theorem 3, Remark 4)

Formalization of Steps 2 and 3 of Proposition 2 (`\label{prop: key inequality}`), Theorem 3
(`\label{theo: dual representation}`), subadditivity of Expected Shortfall, and Remark 4 from
Martin Herdegen and Cosimo Munari, *An elementary proof of the dual representation of Expected
Shortfall* (`arXiv:2306.14506v1`).

## Main statements

- `Papers.«arxiv-2306.14506».key_inequality_bounded_nonpos` and
  `Papers.«arxiv-2306.14506».key_inequality_bounded_pos`: Proposition 2, Step 2 (acceptance-set
  sign equivalence for bounded measurable random variables).
- `Papers.«arxiv-2306.14506».truncX`: doubly truncated random variable `max (min (Y ω) m) (-n)`.
- `Papers.«arxiv-2306.14506».key_inequality_nonpos`, `Papers.«arxiv-2306.14506».key_inequality_pos`,
  and `Papers.«arxiv-2306.14506».key_inequality`: Proposition 2 (`\label{prop: key inequality}`,
  Step 3 for general `L¹(P)` random variables).
- `Papers.«arxiv-2306.14506».dual_representation`: Theorem 3 (`ES_α(X) = sup_{Q ∈ 𝒫_α} E_Q[-X]`).
- `Papers.«arxiv-2306.14506».es_subadditive`: subadditivity `ES_α(X + Y) ≤ ES_α(X) + ES_α(Y)`.
- `Papers.«arxiv-2306.14506».dual_representation_bounded`: Remark 4 (direct dual representation
  for bounded measurable random variables).
- `Papers.«arxiv-2306.14506».dual_representation_bernoulli_example`: concrete two-point example
  verifying `ES_{1/2}(X) = sup_{Q ∈ 𝒫_{1/2}} E_Q[-X] = 1/2`.

## Source correspondence

- Section 2, Proposition 2, Step 2 (p. 4): bounded acceptance-set equivalence.
- Section 2, Proposition 2, Step 3 (pp. 4–5, `\label{prop: key inequality}`): integrable
  acceptance-set equivalence via two-sided truncation.
- Section 2, Theorem 3 (p. 5, `\label{theo: dual representation}`): dual representation and
  subadditivity of Expected Shortfall.
- Section 2, Remark 4 (p. 5): bounded-case specialization.
-/

namespace Papers.arxiv_2306_14506

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal BigOperators

public section

section BoundedKeyInequality

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_of_bounded_measurable {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {a b : ℝ} (hab : ∀ ω, a ≤ X ω ∧ X ω ≤ b) :
    Integrable X P := by
  refine Integrable.of_bound hX.aestronglyMeasurable (max |a| |b|) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have h1 : -max |a| |b| ≤ a := by
    have : -|a| ≤ a := neg_abs_le a
    linarith [le_max_left |a| |b|]
  have h2 : b ≤ max |a| |b| := le_trans (le_abs_self b) (le_max_right |a| |b|)
  exact ⟨le_trans h1 (hab ω).1, le_trans (hab ω).2 h2⟩

/-- Proposition 2, Step 2(a): if `X` is a bounded measurable random variable with `ES_α(X) ≤ 0`,
then `E_Q[X] ≥ 0` for every dual probability measure `Q ∈ 𝒫_α`. -/
theorem key_inequality_bounded_nonpos {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Measurable X)
    (hbdd : ∃ a b : ℝ, ∀ ω, a ≤ X ω ∧ X ω ≤ b) (hes : es P α X ≤ 0) :
    ∀ (Q : Measure Ω) [IsProbabilityMeasure Q], IsDualProbMeasure P α Q → 0 ≤ ∫ ω, X ω ∂Q := by
  intro Q _ hQ
  obtain ⟨a, b, hab⟩ := hbdd
  have hX_int : Integrable X P := integrable_of_bounded_measurable hX hab
  have hXQ : Integrable X Q := integrable_of_isDualProbMeasure hQ hX_int
  by_contra hlt
  push Not at hlt
  let ε : ℝ := -(∫ ω, X ω ∂Q) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨X', hX'_disc, hX_le, hX'_le⟩ :=
    exists_discrete_approx_above (P := P) hX (fun ω ↦ (hab ω).1) (fun ω ↦ (hab ω).2) hε
  obtain ⟨_, _, _, hX'_meas, _, _, _⟩ := isDiscreteRV_iff.mp hX'_disc
  have hX'_int : Integrable X' P :=
    integrable_of_bounded_measurable hX'_meas fun ω ↦
      ⟨le_trans (hab ω).1 (hX_le ω),
        le_trans (hX'_le ω) (add_le_add_left (hab ω).2 ε)⟩
  have hX'Q : Integrable X' Q := integrable_of_isDualProbMeasure hQ hX'_int
  have hes' : es P α X' ≤ 0 :=
    le_trans (es_mono_ae hX'_int hX_int (Eventually.of_forall hX_le) hα) hes
  have hEQ'_nonneg : 0 ≤ ∫ ω, X' ω ∂Q :=
    key_inequality_discrete_nonpos hα hX'_disc hes' hQ
  have hEQ'_le : ∫ ω, X' ω ∂Q ≤ (∫ ω, X ω ∂Q) + ε := by
    calc ∫ ω, X' ω ∂Q ≤ ∫ ω, (X ω + ε) ∂Q :=
          integral_mono hX'Q (hXQ.add (integrable_const ε)) hX'_le
      _ = (∫ ω, X ω ∂Q) + ∫ _, ε ∂Q := integral_add hXQ (integrable_const ε)
      _ = (∫ ω, X ω ∂Q) + ε := by simp
  dsimp only [ε] at hEQ'_le
  linarith

/-- Proposition 2, Step 2(b): if `X` is a bounded measurable random variable with `ES_α(X) > 0`,
then there exists a dual probability measure `Q ∈ 𝒫_α` such that `E_Q[X] < 0`. -/
theorem key_inequality_bounded_pos {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Measurable X)
    (hbdd : ∃ a b : ℝ, ∀ ω, a ≤ X ω ∧ X ω ≤ b) (hes : 0 < es P α X) :
    ∃ (Q : Measure Ω), IsProbabilityMeasure Q ∧ IsDualProbMeasure P α Q ∧
      ∫ ω, X ω ∂Q < 0 := by
  obtain ⟨a, b, hab⟩ := hbdd
  have hX_int : Integrable X P := integrable_of_bounded_measurable hX hab
  let ε : ℝ := es P α X / 2
  have hε : 0 < ε := half_pos hes
  obtain ⟨X', hX'_disc, hX_le, hX'_le⟩ :=
    exists_discrete_approx_above (P := P) hX (fun ω ↦ (hab ω).1) (fun ω ↦ (hab ω).2) hε
  obtain ⟨_, _, _, hX'_meas, _, _, _⟩ := isDiscreteRV_iff.mp hX'_disc
  have hX'_int : Integrable X' P :=
    integrable_of_bounded_measurable hX'_meas fun ω ↦
      ⟨le_trans (hab ω).1 (hX_le ω),
        le_trans (hX'_le ω) (add_le_add_left (hab ω).2 ε)⟩
  have hes_shift : es P α (fun ω ↦ X ω + ε) ≤ es P α X' :=
    es_mono_ae (hX_int.add (integrable_const ε)) hX'_int (Eventually.of_forall hX'_le) hα
  have hes_shift_eq : es P α (fun ω ↦ X ω + ε) = es P α X / 2 := by
    rw [es_add_const hX_int hα ε]
    dsimp only [ε]
    ring
  have hes' : 0 < es P α X' := by linarith
  obtain ⟨Q, hQprob, hQ, hEQ'⟩ := key_inequality_discrete_pos hα hX'_disc hes'
  have _ : IsProbabilityMeasure Q := hQprob
  have hXQ : Integrable X Q := integrable_of_isDualProbMeasure hQ hX_int
  have hX'Q : Integrable X' Q := integrable_of_isDualProbMeasure hQ hX'_int
  refine ⟨Q, hQprob, hQ, ?_⟩
  exact lt_of_le_of_lt (integral_mono hXQ hX'Q hX_le) hEQ'

end BoundedKeyInequality

section IntegrableKeyInequality

section TruncXPure

variable {Ω : Type*}

/-- Two-sided truncation `X_{m,n}(ω) := max (min (Y ω) m) (-n)` for `m, n : ℕ`. -/
@[expose] def truncX (Y : Ω → ℝ) (m n : ℕ) (ω : Ω) : ℝ :=
  max (min (Y ω) (m : ℝ)) (-(n : ℝ))

/-- Definitional equality for `truncX`. -/
lemma truncX_def (Y : Ω → ℝ) (m n : ℕ) :
    truncX Y m n = fun ω ↦ max (min (Y ω) (m : ℝ)) (-(n : ℝ)) := rfl

/-- Pointwise evaluation of `truncX`. -/
@[simp, grind =] lemma truncX_apply (Y : Ω → ℝ) (m n : ℕ) (ω : Ω) :
    truncX Y m n ω = max (min (Y ω) (m : ℝ)) (-(n : ℝ)) := rfl

private lemma truncX_bounds (Y : Ω → ℝ) (m n : ℕ) (ω : Ω) :
    -(n : ℝ) ≤ truncX Y m n ω ∧ truncX Y m n ω ≤ (m : ℝ) := by
  rw [truncX_apply]
  refine ⟨le_max_right _ _, max_le (min_le_right _ _) ?_⟩
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

private lemma abs_truncX_le (Y : Ω → ℝ) (m n : ℕ) (ω : Ω) :
    |truncX Y m n ω| ≤ |Y ω| := by
  rw [truncX_apply]
  have hn : -(n : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rcases le_or_gt 0 (max (min (Y ω) (m : ℝ)) (-(n : ℝ))) with hnn | hneg
  · rw [abs_of_nonneg hnn]
    rcases le_or_gt (min (Y ω) (m : ℝ)) (-(n : ℝ)) with hle | hgt
    · rw [max_eq_right hle]
      exact le_trans hn (abs_nonneg _)
    · rw [max_eq_left hgt.le]
      exact le_trans (min_le_left _ _) (le_abs_self _)
  · rw [abs_of_neg hneg]
    have hmin_lt : min (Y ω) (m : ℝ) < 0 := lt_of_le_of_lt (le_max_left _ _) hneg
    have hY_lt : Y ω < 0 := by
      rcases lt_or_ge (Y ω) (m : ℝ) with hYm | hmY
      · rwa [min_eq_left hYm.le] at hmin_lt
      · exfalso
        rw [min_eq_right hmY] at hmin_lt
        linarith
    have hmin_eq : min (Y ω) (m : ℝ) = Y ω := min_eq_left (by linarith)
    have hle : Y ω ≤ max (min (Y ω) (m : ℝ)) (-(n : ℝ)) := by
      rw [hmin_eq]
      exact le_max_left _ _
    rw [abs_of_neg hY_lt]
    linarith

private lemma truncX_antitone_nat (Y : Ω → ℝ) (m : ℕ) :
    ∀ n : ℕ, truncX Y m (n + 1) ≤ truncX Y m n := by
  intro n ω
  simp only [truncX_apply]
  refine max_le_max_left _ ?_
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ n)
  linarith

private lemma tendsto_truncX_nat (Y : Ω → ℝ) (m : ℕ) (ω : Ω) :
    Tendsto (fun n ↦ truncX Y m n ω) atTop (nhds (min (Y ω) (m : ℝ))) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (-min (Y ω) (m : ℝ))
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [truncX_apply, max_eq_left]
  have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  linarith

private lemma tendsto_truncX_diag (Y : Ω → ℝ) (ω : Ω) :
    Tendsto (fun n ↦ truncX Y n n ω) atTop (nhds (Y ω)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |Y ω|
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have habs := abs_le.mp (le_trans hN hNn)
  rw [truncX_apply, min_eq_left habs.2, max_eq_left habs.1]

end TruncXPure

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measurable_truncX {Y : Ω → ℝ} (hY : Measurable Y) (m n : ℕ) :
    Measurable (truncX Y m n) :=
  (hY.min measurable_const).max measurable_const

private lemma integrable_truncX {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) (m n : ℕ) :
    Integrable (truncX Y m n) P :=
  integrable_of_bounded_measurable (measurable_truncX hY m n) (truncX_bounds Y m n)

/-- Proposition 2(a) (`\label{prop: key inequality}`): if `X ∈ L¹(P)` satisfies `ES_α(X) ≤ 0`,
then `E_Q[X] ≥ 0` for every dual probability measure `Q ∈ 𝒫_α`. -/
theorem key_inequality_nonpos {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P) (hes : es P α X ≤ 0) :
    ∀ (Q : Measure Ω) [IsProbabilityMeasure Q], IsDualProbMeasure P α Q → 0 ≤ ∫ ω, X ω ∂Q := by
  intro Q _ hQ
  let Y : Ω → ℝ := hX.1.mk X
  have hY_meas : Measurable Y := hX.1.measurable_mk
  have hXY : X =ᵐ[P] Y := hX.1.ae_eq_mk
  have hY_int : Integrable Y P := hX.congr hXY
  have hesY : es P α Y ≤ 0 := by rwa [es_congr_ae hXY.symm α]
  have hXY_Q : X =ᵐ[Q] Y := (isDualProbMeasure_iff.mp hQ).1.ae_eq hXY
  rw [integral_congr_ae hXY_Q]
  obtain ⟨k, hk⟩ := exists_nat_es_min_eq hY_int hα
  have h_ev_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ ∫ ω, truncX Y n n ω ∂Q := by
    rw [eventually_atTop]
    refine ⟨k, fun n hn ↦ ?_⟩
    have hmin_le : (fun ω ↦ min (Y ω) (n : ℝ)) ≤ truncX Y n n := fun ω ↦ by
      dsimp only
      rw [truncX_apply]
      exact le_max_left _ _
    have hmin_int : Integrable (fun ω ↦ min (Y ω) (n : ℝ)) P :=
      hY_int.inf (integrable_const (n : ℝ))
    have hes_nn : es P α (truncX Y n n) ≤ 0 := by
      calc es P α (truncX Y n n) ≤ es P α (fun ω ↦ min (Y ω) (n : ℝ)) :=
            es_mono_ae (integrable_truncX hY_meas n n) hmin_int
              (Eventually.of_forall fun ω ↦ hmin_le ω) hα
        _ = es P α Y := (hk (n : ℝ) (Nat.cast_le.mpr hn)).symm
        _ ≤ 0 := hesY
    exact key_inequality_bounded_nonpos hα (measurable_truncX hY_meas n n)
      ⟨-(n : ℝ), (n : ℝ), truncX_bounds Y n n⟩ hes_nn Q hQ
  have hYQ_abs : Integrable (fun ω ↦ |Y ω|) Q := integrable_of_isDualProbMeasure hQ hY_int.abs
  have htend_Q : Tendsto (fun n ↦ ∫ ω, truncX Y n n ω ∂Q) atTop (nhds (∫ ω, Y ω ∂Q)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ |Y ω|)
      (fun n ↦ (measurable_truncX hY_meas n n).aestronglyMeasurable) hYQ_abs
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_truncX_le Y n n ω)
      (Eventually.of_forall fun ω ↦ tendsto_truncX_diag Y ω)
  exact ge_of_tendsto htend_Q h_ev_nonneg

/-- Proposition 2(b) (`\label{prop: key inequality}`): if `X ∈ L¹(P)` satisfies `ES_α(X) > 0`,
then there exists a dual probability measure `Q ∈ 𝒫_α` such that `E_Q[X] < 0`. -/
theorem key_inequality_pos {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P) (hes : 0 < es P α X) :
    ∃ (Q : Measure Ω), IsProbabilityMeasure Q ∧ IsDualProbMeasure P α Q ∧
      ∫ ω, X ω ∂Q < 0 := by
  let Y : Ω → ℝ := hX.1.mk X
  have hY_meas : Measurable Y := hX.1.measurable_mk
  have hXY : X =ᵐ[P] Y := hX.1.ae_eq_mk
  have hY_int : Integrable Y P := hX.congr hXY
  have hesY : 0 < es P α Y := by rwa [es_congr_ae hXY.symm α]
  let ε : ℝ := es P α Y / 2
  have hε : 0 < ε := half_pos hesY
  have hαε_half : 0 < α * ε / 2 := by positivity [hα.1]
  have htend_min_err :
      Tendsto (fun m : ℕ ↦ ∫ ω, |Y ω - min (Y ω) (m : ℝ)| ∂P) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ ω, |Y ω - Y ω| ∂P := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * |Y ω|)
      (fun m ↦ (hY_meas.sub (hY_meas.min measurable_const)).norm.aestronglyMeasurable)
      (hY_int.abs.const_mul 2)
      (fun m ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun ω ↦ ?_)
    · rw [Real.norm_eq_abs, abs_abs]
      have hmin_abs : |min (Y ω) (m : ℝ)| ≤ |Y ω| := by
        rcases le_total (Y ω) (m : ℝ) with hle | hge
        · rw [min_eq_left hle]
        · rw [min_eq_right hge, abs_of_nonneg (Nat.cast_nonneg m),
            abs_of_nonneg (le_trans (Nat.cast_nonneg m) hge)]
          exact hge
      calc |Y ω - min (Y ω) (m : ℝ)| ≤ |Y ω| + |min (Y ω) (m : ℝ)| := abs_sub _ _
        _ ≤ |Y ω| + |Y ω| := add_le_add_right hmin_abs |Y ω|
        _ = 2 * |Y ω| := by ring
    · obtain ⟨N, hN⟩ := exists_nat_ge |Y ω|
      refine tendsto_const_nhds.congr' ?_
      rw [Filter.EventuallyEq, eventually_atTop]
      refine ⟨N, fun m hm ↦ ?_⟩
      have hNn : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      have hle : Y ω ≤ (m : ℝ) := le_trans (le_abs_self _) (le_trans hN hNn)
      rw [min_eq_left hle]
  obtain ⟨k, hk⟩ := exists_nat_es_min_eq hY_int hα
  have hm_ev : ∀ᶠ m : ℕ in atTop, ∫ ω, |Y ω - min (Y ω) (m : ℝ)| ∂P < α * ε / 2 :=
    (tendsto_order.mp htend_min_err).2 (α * ε / 2) hαε_half
  obtain ⟨m, hm_err, hmk⟩ := (hm_ev.and (eventually_ge_atTop k)).exists
  have hmin_int : Integrable (fun ω ↦ min (Y ω) (m : ℝ)) P :=
    hY_int.inf (integrable_const (m : ℝ))
  have hes_min_shift : es P α (fun ω ↦ min (Y ω) (m : ℝ) + ε) = es P α Y / 2 := by
    rw [es_add_const hmin_int hα ε, ← hk (m : ℝ) (Nat.cast_le.mpr hmk)]
    dsimp only [ε]
    ring
  have htend_es_n :
      Tendsto (fun n : ℕ ↦ es P α (fun ω ↦ truncX Y m n ω + ε)) atTop
        (nhds (es P α (fun ω ↦ min (Y ω) (m : ℝ) + ε))) :=
    tendsto_es_of_tendsto_ae
      (fun n ↦ (integrable_truncX hY_meas m n).add (integrable_const ε))
      (hmin_int.add (integrable_const ε))
      (fun n ω ↦ by
        dsimp only
        exact add_le_add_left (truncX_antitone_nat Y m n ω) ε)
      (Eventually.of_forall fun ω ↦ (tendsto_truncX_nat Y m ω).add tendsto_const_nhds)
      hα
  have htend_err_n :
      Tendsto (fun n : ℕ ↦ ∫ ω, |Y ω - truncX Y m n ω| ∂P) atTop
        (nhds (∫ ω, |Y ω - min (Y ω) (m : ℝ)| ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * |Y ω|)
      (fun n ↦ (hY_meas.sub (measurable_truncX hY_meas m n)).norm.aestronglyMeasurable)
      (hY_int.abs.const_mul 2)
      (fun n ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun ω ↦ ?_)
    · rw [Real.norm_eq_abs, abs_abs]
      calc |Y ω - truncX Y m n ω| ≤ |Y ω| + |truncX Y m n ω| := abs_sub _ _
        _ ≤ |Y ω| + |Y ω| := add_le_add_right (abs_truncX_le Y m n ω) |Y ω|
        _ = 2 * |Y ω| := by ring
    · exact (tendsto_const_nhds.sub (tendsto_truncX_nat Y m ω)).abs
  have hn_ev1 : ∀ᶠ n : ℕ in atTop, 0 < es P α (fun ω ↦ truncX Y m n ω + ε) := by
    rw [hes_min_shift] at htend_es_n
    exact (tendsto_order.mp htend_es_n).1 0 hε
  have hn_ev2 : ∀ᶠ n : ℕ in atTop, ∫ ω, |Y ω - truncX Y m n ω| ∂P < α * ε :=
    (tendsto_order.mp htend_err_n).2 (α * ε) (by linarith)
  obtain ⟨n, hes_n, herr_n⟩ := (hn_ev1.and hn_ev2).exists
  obtain ⟨a, b, hab⟩ := (⟨-(n : ℝ), (m : ℝ), truncX_bounds Y m n⟩ :
    ∃ a b : ℝ, ∀ ω, a ≤ truncX Y m n ω ∧ truncX Y m n ω ≤ b)
  obtain ⟨Q, hQprob, hQ, hEQ_shift⟩ :=
    key_inequality_bounded_pos hα ((measurable_truncX hY_meas m n).add measurable_const)
      ⟨a + ε, b + ε, fun ω ↦ ⟨by change a + ε ≤ truncX Y m n ω + ε; linarith [(hab ω).1],
        by change truncX Y m n ω + ε ≤ b + ε; linarith [(hab ω).2]⟩⟩
      hes_n
  have hEQ_shift' : ∫ ω, (truncX Y m n ω + ε) ∂Q < 0 := hEQ_shift
  have _ : IsProbabilityMeasure Q := hQprob
  have hXY_Q : X =ᵐ[Q] Y := (isDualProbMeasure_iff.mp hQ).1.ae_eq hXY
  have hYQ : Integrable Y Q := integrable_of_isDualProbMeasure hQ hY_int
  have htruncQ : Integrable (truncX Y m n) Q :=
    integrable_of_isDualProbMeasure hQ (integrable_truncX hY_meas m n)
  have hEQ_trunc : ∫ ω, truncX Y m n ω ∂Q < -ε := by
    have hsplit : ∫ ω, (truncX Y m n ω + ε) ∂Q = (∫ ω, truncX Y m n ω ∂Q) + ε := by
      rw [integral_add htruncQ (integrable_const ε)]
      simp
    linarith
  have hdiff_int_P : Integrable (fun ω ↦ Y ω - truncX Y m n ω) P :=
    hY_int.sub (integrable_truncX hY_meas m n)
  have hdiff_le : ∫ ω, (Y ω - truncX Y m n ω) ∂Q < ε := by
    calc ∫ ω, (Y ω - truncX Y m n ω) ∂Q ≤ ∫ ω, |Y ω - truncX Y m n ω| ∂Q :=
          integral_mono (hYQ.sub htruncQ) (hYQ.sub htruncQ).abs (fun ω ↦ le_abs_self _)
      _ ≤ α⁻¹ * ∫ ω, |Y ω - truncX Y m n ω| ∂P :=
          integral_abs_le_of_isDualProbMeasure hQ hα.1 hdiff_int_P
      _ < α⁻¹ * (α * ε) := mul_lt_mul_of_pos_left herr_n (inv_pos.mpr hα.1)
      _ = ε := inv_mul_cancel_left₀ hα.1.ne' ε
  refine ⟨Q, hQprob, hQ, ?_⟩
  rw [integral_congr_ae hXY_Q]
  have hdecomp : ∫ ω, Y ω ∂Q =
      (∫ ω, (Y ω - truncX Y m n ω) ∂Q) + ∫ ω, truncX Y m n ω ∂Q := by
    have hadd := integral_add (hYQ.sub htruncQ) htruncQ
    have hfun : (fun ω ↦ (Y ω - truncX Y m n ω) + truncX Y m n ω) = Y :=
      funext fun ω ↦ sub_add_cancel _ _
    have hsum : (∫ ω, (Y ω - truncX Y m n ω) + truncX Y m n ω ∂Q) = ∫ ω, Y ω ∂Q := by
      rw [hfun]
    rw [← hsum]
    exact hadd
  linarith

/-- **Proposition 2** (`\label{prop: key inequality}`): sign equivalence between Expected Shortfall
and dual expectations for `X ∈ L¹(P)` and `α ∈ (0, 1)`. -/
theorem key_inequality {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P) :
    (es P α X ≤ 0 →
      ∀ (Q : Measure Ω) [IsProbabilityMeasure Q], IsDualProbMeasure P α Q → 0 ≤ ∫ ω, X ω ∂Q) ∧
    (0 < es P α X →
      ∃ (Q : Measure Ω), IsProbabilityMeasure Q ∧ IsDualProbMeasure P α Q ∧
        ∫ ω, X ω ∂Q < 0) :=
  ⟨key_inequality_nonpos hα hX, key_inequality_pos hα hX⟩

end IntegrableKeyInequality

section DualRepresentation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Theorem 3** (`\label{theo: dual representation}`): dual representation of Expected Shortfall
`ES_α(X) = sup_{Q ∈ 𝒫_α} E_Q[-X]` for `X ∈ L¹(P)` and `α ∈ (0, 1)`. -/
theorem dual_representation {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Integrable X P) :
    es P α X = sSup (dualExpectationSet P α X) := by
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    set m : ℝ := sSup (dualExpectationSet P α X)
    have hes_pos : 0 < es P α (fun ω ↦ X ω + m) := by
      rw [es_add_const hX hα m]
      linarith
    obtain ⟨Q, hQprob, hQ, hEQ⟩ :=
      key_inequality_pos hα (hX.add (integrable_const m)) hes_pos
    change ∫ ω, (X ω + m) ∂Q < 0 at hEQ
    have _ : IsProbabilityMeasure Q := hQprob
    have hXQ : Integrable X Q := integrable_of_isDualProbMeasure hQ hX
    have hEQ_neg : m < ∫ ω, -X ω ∂Q := by
      have hsplit : ∫ ω, (X ω + m) ∂Q = (∫ ω, X ω ∂Q) + m := by
        rw [integral_add hXQ (integrable_const m)]
        simp
      rw [integral_neg]
      change m < -(∫ ω, X ω ∂Q)
      linarith
    have hmem : (∫ ω, -X ω ∂Q) ∈ dualExpectationSet P α X :=
      mem_dualExpectationSet_iff.mpr ⟨Q, hQprob, hQ, rfl⟩
    exact not_lt_of_ge (le_csSup (dualExpectationSet_bddAbove hα hX) hmem) hEQ_neg
  · refine csSup_le (dualExpectationSet_nonempty hα X) ?_
    intro r hr
    rcases mem_dualExpectationSet_iff.mp hr with ⟨Q, hQprob, hQ, rfl⟩
    have _ : IsProbabilityMeasure Q := hQprob
    have hXQ : Integrable X Q := integrable_of_isDualProbMeasure hQ hX
    have hes_nonpos : es P α (fun ω ↦ X ω + es P α X) ≤ 0 := by
      rw [es_add_const hX hα (es P α X)]
      exact sub_self _ |>.le
    have hEQ := key_inequality_nonpos hα (hX.add (integrable_const (es P α X))) hes_nonpos Q hQ
    change 0 ≤ ∫ ω, (X ω + es P α X) ∂Q at hEQ
    have hsplit : ∫ ω, (X ω + es P α X) ∂Q = (∫ ω, X ω ∂Q) + es P α X := by
      rw [integral_add hXQ (integrable_const (es P α X))]
      simp
    rw [integral_neg]
    change -(∫ ω, X ω ∂Q) ≤ es P α X
    linarith

/-- Subadditivity of Expected Shortfall (`ES_α(X + Y) ≤ ES_α(X) + ES_α(Y)`) deduced from
Theorem 3 (`dual_representation`). -/
theorem es_subadditive {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    es P α (fun ω ↦ X ω + Y ω) ≤ es P α X + es P α Y := by
  have hXY : Integrable (fun ω ↦ X ω + Y ω) P := hX.add hY
  rw [dual_representation hα hXY, dual_representation hα hX, dual_representation hα hY]
  refine csSup_le (dualExpectationSet_nonempty hα _) ?_
  intro r hr
  rcases mem_dualExpectationSet_iff.mp hr with ⟨Q, hQprob, hQ, rfl⟩
  have _ : IsProbabilityMeasure Q := hQprob
  have hXQ : Integrable X Q := integrable_of_isDualProbMeasure hQ hX
  have hYQ : Integrable Y Q := integrable_of_isDualProbMeasure hQ hY
  have hsplit : ∫ ω, -(X ω + Y ω) ∂Q = (∫ ω, -X ω ∂Q) + ∫ ω, -Y ω ∂Q := by
    have hfun : (fun ω ↦ -(X ω + Y ω)) = fun ω ↦ -X ω + -Y ω := funext fun ω ↦ neg_add _ _
    rw [hfun]
    exact integral_add hXQ.neg hYQ.neg
  rw [hsplit]
  exact add_le_add
    (le_csSup (dualExpectationSet_bddAbove hα hX)
      (mem_dualExpectationSet_iff.mpr ⟨Q, hQprob, hQ, rfl⟩))
    (le_csSup (dualExpectationSet_bddAbove hα hY)
      (mem_dualExpectationSet_iff.mpr ⟨Q, hQprob, hQ, rfl⟩))

/-- **Remark 4**: direct dual representation `ES_α(X) = sup_{Q ∈ 𝒫_α} E_Q[-X]` for bounded
measurable random variables deduced from `key_inequality_bounded_nonpos` and
`key_inequality_bounded_pos` without Step 3 truncation. -/
theorem dual_representation_bounded {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ∈ Set.Ioo 0 1) {X : Ω → ℝ} (hX : Measurable X)
    (hbdd : ∃ a b : ℝ, ∀ ω, a ≤ X ω ∧ X ω ≤ b) :
    es P α X = sSup (dualExpectationSet P α X) := by
  obtain ⟨a, b, hab⟩ := hbdd
  have hX_int : Integrable X P := integrable_of_bounded_measurable hX hab
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    set m : ℝ := sSup (dualExpectationSet P α X)
    have hes_pos : 0 < es P α (fun ω ↦ X ω + m) := by
      rw [es_add_const hX_int hα m]
      linarith
    obtain ⟨Q, hQprob, hQ, hEQ⟩ :=
      key_inequality_bounded_pos hα (hX.add measurable_const)
        ⟨a + m, b + m, fun ω ↦ ⟨by dsimp only [Pi.add_apply]; linarith [(hab ω).1],
          by dsimp only [Pi.add_apply]; linarith [(hab ω).2]⟩⟩
        hes_pos
    change ∫ ω, (X ω + m) ∂Q < 0 at hEQ
    have _ : IsProbabilityMeasure Q := hQprob
    have hXQ : Integrable X Q := integrable_of_isDualProbMeasure hQ hX_int
    have hEQ_neg : m < ∫ ω, -X ω ∂Q := by
      have hsplit : ∫ ω, (X ω + m) ∂Q = (∫ ω, X ω ∂Q) + m := by
        rw [integral_add hXQ (integrable_const m)]
        simp
      rw [integral_neg]
      change m < -(∫ ω, X ω ∂Q)
      linarith
    have hmem : (∫ ω, -X ω ∂Q) ∈ dualExpectationSet P α X :=
      mem_dualExpectationSet_iff.mpr ⟨Q, hQprob, hQ, rfl⟩
    exact not_lt_of_ge (le_csSup (dualExpectationSet_bddAbove hα hX_int) hmem) hEQ_neg
  · refine csSup_le (dualExpectationSet_nonempty hα X) ?_
    intro r hr
    rcases mem_dualExpectationSet_iff.mp hr with ⟨Q, hQprob, hQ, rfl⟩
    have _ : IsProbabilityMeasure Q := hQprob
    have hXQ : Integrable X Q := integrable_of_isDualProbMeasure hQ hX_int
    set m : ℝ := es P α X
    have hes_nonpos : es P α (fun ω ↦ X ω + m) ≤ 0 := by
      rw [es_add_const hX_int hα m]
      exact sub_self _ |>.le
    have hEQ :=
      key_inequality_bounded_nonpos hα (hX.add measurable_const)
        ⟨a + m, b + m, fun ω ↦ ⟨by dsimp only [Pi.add_apply]; linarith [(hab ω).1],
          by dsimp only [Pi.add_apply]; linarith [(hab ω).2]⟩⟩
        hes_nonpos Q hQ
    change 0 ≤ ∫ ω, (X ω + m) ∂Q at hEQ
    have hsplit : ∫ ω, (X ω + m) ∂Q = (∫ ω, X ω ∂Q) + m := by
      rw [integral_add hXQ (integrable_const m)]
      simp
    rw [integral_neg]
    change -(∫ ω, X ω ∂Q) ≤ m
    linarith

end DualRepresentation

section Example

/-- Concrete non-vacuity example: for `P = (1/4) δ_{-2} + (3/4) δ_1` on `ℝ`, `X = id`, and
`α = 1/2`, both `ES_{1/2}(X)` and `sup_{Q ∈ 𝒫_{1/2}} E_Q[-X]` equal `1/2`. -/
theorem dual_representation_bernoulli_example :
    let P : Measure ℝ :=
      ENNReal.ofReal (1 / 4) • Measure.dirac (-2) +
        ENNReal.ofReal (3 / 4) • Measure.dirac 1
    let X : ℝ → ℝ := id
    IsProbabilityMeasure P ∧
      Integrable X P ∧
      es P (1 / 2) X = 1 / 2 ∧
      sSup (dualExpectationSet P (1 / 2) X) = 1 / 2 := by
  intro P X
  have hP : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hX : Integrable X P := by
    have h1 : Integrable X (Measure.dirac (-2 : ℝ)) := integrable_dirac (by norm_num)
    have h2 : Integrable X (Measure.dirac (1 : ℝ)) := integrable_dirac (by norm_num)
    exact (h1.smul_measure (by simp)).add_measure (h2.smul_measure (by simp))
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  let x : Fin 2 → ℝ := ![(-2 : ℝ), 1]
  have hx : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x]; norm_num
  have hp0 : P.real {ω | X ω = x 0} = 1 / 4 := by
    have hset : {ω : ℝ | X ω = x 0} = {-2} := by ext ω; simp [X, x]
    rw [hset]
    simp [P, Measure.real]
    norm_num
  have hp1 : P.real {ω | X ω = x 1} = 3 / 4 := by
    have hset : {ω : ℝ | X ω = x 1} = {1} := by ext ω; simp [X, x]
    rw [hset]
    simp [P, Measure.real]
    norm_num
  have hp_pos : ∀ k : Fin 2, 0 < P.real {ω | X ω = x k} := by
    intro k
    fin_cases k
    · change 0 < P.real {ω | X ω = x 0}; rw [hp0]; norm_num
    · change 0 < P.real {ω | X ω = x 1}; rw [hp1]; norm_num
  have h_supp : ∀ᵐ ω ∂P, ∃ k : Fin 2, X ω = x k := by
    rw [ae_iff]
    have hsub : {ω : ℝ | ¬∃ k : Fin 2, X ω = x k} ⊆ ({-2, 1} : Set ℝ)ᶜ := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨fun h ↦ hω ⟨0, by simp [X, x, h]⟩, fun h ↦ hω ⟨1, by simp [X, x, h]⟩⟩
    refine measure_mono_null hsub ?_
    simp [P]
  have hes_eq := es_discrete_eq hα measurable_id hx hp_pos h_supp (K := 1)
    (by
      have hIic1 : (Finset.Iic (1 : Fin 2)) = Finset.univ := by
        ext k; fin_cases k <;> simp
      rw [hIic1, Fin.sum_univ_two, hp0, hp1]
      norm_num)
    (fun j hj ↦ by
      fin_cases j
      · change ∑ k ∈ Finset.Iic (0 : Fin 2), P.real {ω | X ω = x k} < 1 / 2
        have hIic0 : (Finset.Iic (0 : Fin 2)) = {0} := by
          ext k; fin_cases k <;> simp
        rw [hIic0, Finset.sum_singleton, hp0]
        norm_num
      · dsimp only at hj
        exact absurd hj (lt_irrefl _))
  have hes : es P (1 / 2) X = 1 / 2 := by
    rw [hes_eq]
    have hIio1 : (Finset.Iio (1 : Fin 2)) = {0} := by
      ext k; fin_cases k <;> simp
    rw [hIio1, Finset.sum_singleton, hp0]
    simp [x]
    norm_num
  exact ⟨hP, hX, hes, (dual_representation hα hX).symm.trans hes⟩

end Example

end

end Papers.arxiv_2306_14506
