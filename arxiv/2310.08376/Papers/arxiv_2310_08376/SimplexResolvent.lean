module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Etl, Mauro Ballicchia, Mihail
   Nedjalkov, Josef Weinbub, "Wigner transport in linear electromagnetic fields",
   arXiv:2310.08376 (v1), https://arxiv.org/abs/2310.08376, DOI:
   https://doi.org/10.1088/1751-8121/ad29a8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08376.Defs
public import Papers.arxiv_2310_08376.FredholmEquation
public import Papers.arxiv_2310_08376.ScatteredTrajectories
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Weak Formulation, Simplex Integrals, and Backward Wigner Resolvent Series

This module formalizes Section 2.3.1, Eq. (15), and Appendix C of Clemens Etl, Mauro Ballicchia,
Mihail Nedjalkov, and Josef Weinbub,
*Wigner transport in linear electromagnetic fields* (`arXiv:2310.08376v1`):

* Weak observable expectation `wignerObservableExpectation` and its Liouville–Neumann series
  expansion `wignerObservableExpectation_eq_tsum`.
* Open strict backward and forward time simplices `bwSimplex`, `fwSimplex`, recursive iterated
  time integrals `iteratedBwTimeIntegralFrom`, `iteratedBwTimeIntegral`,
  `iteratedFwTimeIntegralFrom`, `iteratedFwTimeIntegral`, Tonelli and Bochner simplex–integral
  bridges, and Fubini simplex time-reversal `iteratedBwTimeIntegral_eq_iteratedFwTimeIntegral`.
* Full simplex-integrated backward Wigner resolvent terms `bwWignerResolventTerm`,
  exponential factorial bound `abs_bwWignerResolventTerm_le`, one-step Fredholm kernel recursion
  `bwWignerResolventTerm_succ_eq_integral`, and the Appendix C series solution theorem
  `tsum_bwWignerResolventTerm_solves_fredholm`.

## Main declarations

* `Papers.arxiv_2310_08376.wignerObservableExpectation`,
  `Papers.arxiv_2310_08376.wignerObservableTerm`,
  `Papers.arxiv_2310_08376.wignerObservableExpectation_eq_tsum`
* `Papers.arxiv_2310_08376.bwSimplex`, `Papers.arxiv_2310_08376.fwSimplex`,
  `Papers.arxiv_2310_08376.iteratedBwTimeIntegral`,
  `Papers.arxiv_2310_08376.iteratedFwTimeIntegralFrom`,
  `Papers.arxiv_2310_08376.iteratedFwTimeIntegral`,
  `Papers.arxiv_2310_08376.setLIntegral_bwSimplex_eq`,
  `Papers.arxiv_2310_08376.setIntegral_bwSimplex_eq_iteratedBwTimeIntegralFrom`,
  `Papers.arxiv_2310_08376.setIntegral_bwSimplex_eq_fwSimplex_rev`,
  `Papers.arxiv_2310_08376.iteratedBwTimeIntegral_eq_iteratedFwTimeIntegral`
* `Papers.arxiv_2310_08376.bwWignerResolventPathTerm`,
  `Papers.arxiv_2310_08376.bwWignerResolventTimeIntegrand`,
  `Papers.arxiv_2310_08376.bwWignerResolventTerm`,
  `Papers.arxiv_2310_08376.abs_bwWignerResolventTerm_le`,
  `Papers.arxiv_2310_08376.bwWignerResolventTerm_succ_eq_integral`,
  `Papers.arxiv_2310_08376.tsum_bwWignerResolventTerm_solves_fredholm`

## Source correspondence

* Section 2.3.1 (`\label{eq:genSolution}`, lines 459–473).
* Section 2.3.2 & Appendix C (`\label{eq:fn}`, lines 508–514, 1048–1102).

## Formalization notes

None — see `Papers/arxiv_2310_08376/README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2310_08376

/-! ### Weak formulation and Liouville–Neumann expectation series (Section 2.3.1) -/

section WeakFormulation

/-- Phase-space expectation value `⟨A⟩(T) = ∫ dp ∫ dx f_w(p, x, T) A(p, x, T)` of `A` at time `T`
after integrating out `δ(T - t)` in `\label{eq:genSolution}` (line 462). -/
noncomputable def wignerObservableExpectation
    (fw A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ z : (Fin 2 → ℝ) × (Fin 2 → ℝ), fw z T * A z T

theorem wignerObservableExpectation_def
    (fw A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ) (T : ℝ) :
    wignerObservableExpectation fw A T = ∫ z : (Fin 2 → ℝ) × (Fin 2 → ℝ), fw z T * A z T := by
  rfl

/-- `n`-th Liouville–Neumann series contribution `⟨A⟩_n(T) = ∫ dp ∫ dx f_n(p, x, T) A(p, x, T)`
in `\label{eq:LiouvilleSeries}` (lines 468–472). -/
noncomputable def wignerObservableTerm
    (fn : ℕ → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ) (n : ℕ) (T : ℝ) : ℝ :=
  ∫ z : (Fin 2 → ℝ) × (Fin 2 → ℝ), fn n z T * A z T

@[simp, grind =]
theorem wignerObservableTerm_eq_wignerObservableExpectation
    (fn : ℕ → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ) (n : ℕ) (T : ℝ) :
    wignerObservableTerm fn A n T = wignerObservableExpectation (fn n) A T := by rfl

/-- Summability of `⟨A⟩_n(T)` under summable `L¹` norms `∑_n ∫ ‖f_n(z, T) A(z, T)‖ dz < ∞`. -/
theorem summable_wignerObservableTerm {fn : ℕ → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ} {T : ℝ}
    (hnorm : Summable (fun n ↦ ∫ z, ‖fn n z T * A z T‖)) :
    Summable (fun n ↦ wignerObservableTerm fn A n T) :=
  Summable.of_norm_bounded hnorm fun _ ↦ norm_integral_le_integral_norm _

/-- Liouville–Neumann series expansion `\label{eq:LiouvilleSeries}`: if
`f_w(z, T) = ∑' n, f_n(z, T)` pointwise and `z ↦ f_n(z, T) A(z, T)` is integrable with summable
`L¹` norms, then `⟨A⟩(T) = ∑' n, ⟨A⟩_n(T)`. -/
theorem wignerObservableExpectation_eq_tsum
    {fw : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {fn : ℕ → ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ} {T : ℝ}
    (hfw : ∀ z, fw z T = ∑' n : ℕ, fn n z T)
    (hint : ∀ n : ℕ, Integrable (fun z ↦ fn n z T * A z T) volume)
    (hnorm : Summable (fun n ↦ ∫ z, ‖fn n z T * A z T‖)) :
    wignerObservableExpectation fw A T = ∑' n : ℕ, wignerObservableTerm fn A n T := by
  have hpoint : (fun z ↦ fw z T * A z T) = fun z ↦ ∑' n : ℕ, fn n z T * A z T := by
    ext z; rw [hfw z, tsum_mul_right]
  rw [wignerObservableExpectation_def, hpoint, ← integral_tsum_of_summable_integral_norm hint hnorm]
  rfl

end WeakFormulation

/-! ### Simplex sets, recursive iterated integrals, and Fubini simplex reversal -/

section SimplexIntegrals

/-- Open strict backward time simplex `{t : Fin n → ℝ | a < t_{n-1} < … < t_0 < b}`. -/
def bwSimplex (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) :=
  {t | (∀ k : Fin n, a < t k ∧ t k < b) ∧ StrictAnti t}

theorem bwSimplex_def (n : ℕ) (a b : ℝ) :
    bwSimplex n a b = {t | (∀ k : Fin n, a < t k ∧ t k < b) ∧ StrictAnti t} := by rfl

@[simp, grind =]
theorem mem_bwSimplex_iff {n : ℕ} {a b : ℝ} {t : Fin n → ℝ} :
    t ∈ bwSimplex n a b ↔ (∀ k : Fin n, a < t k ∧ t k < b) ∧ StrictAnti t := by rfl

/-- Open strict forward time simplex `{s : Fin n → ℝ | a < s_0 < … < s_{n-1} < b}`. -/
def fwSimplex (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) :=
  {s | (∀ k : Fin n, a < s k ∧ s k < b) ∧ StrictMono s}

theorem fwSimplex_def (n : ℕ) (a b : ℝ) :
    fwSimplex n a b = {s | (∀ k : Fin n, a < s k ∧ s k < b) ∧ StrictMono s} := by rfl

@[simp, grind =]
theorem mem_fwSimplex_iff {n : ℕ} {a b : ℝ} {s : Fin n → ℝ} :
    s ∈ fwSimplex n a b ↔ (∀ k : Fin n, a < s k ∧ s k < b) ∧ StrictMono s := by rfl

/-- `bwSimplex n a b` is measurable in `Fin n → ℝ`. -/
theorem measurableSet_bwSimplex (n : ℕ) (a b : ℝ) : MeasurableSet (bwSimplex n a b) := by
  have heq : bwSimplex n a b =
      (⋂ k : Fin n, {t : Fin n → ℝ | a < t k} ∩ {t : Fin n → ℝ | t k < b}) ∩
        ⋂ (i : Fin n) (j : Fin n), {t : Fin n → ℝ | i < j → t j < t i} := by
    ext t; simp [StrictAnti]
  rw [heq]
  refine (MeasurableSet.iInter fun k ↦ (measurableSet_lt measurable_const (measurable_pi_apply k)
    ).inter (measurableSet_lt (measurable_pi_apply k) measurable_const)).inter ?_
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  by_cases hij : i < j
  · have hlt : MeasurableSet {t : Fin n → ℝ | t j < t i} :=
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
    simpa [hij] using hlt
  · simp [hij]

/-- `fwSimplex n a b` is measurable in `Fin n → ℝ`. -/
theorem measurableSet_fwSimplex (n : ℕ) (a b : ℝ) : MeasurableSet (fwSimplex n a b) := by
  have heq : fwSimplex n a b =
      (⋂ k : Fin n, {s : Fin n → ℝ | a < s k} ∩ {s : Fin n → ℝ | s k < b}) ∩
        ⋂ (i : Fin n) (j : Fin n), {s : Fin n → ℝ | i < j → s i < s j} := by
    ext s; simp [StrictMono]
  rw [heq]
  refine (MeasurableSet.iInter fun k ↦ (measurableSet_lt measurable_const (measurable_pi_apply k)
    ).inter (measurableSet_lt (measurable_pi_apply k) measurable_const)).inter ?_
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  by_cases hij : i < j
  · have hlt : MeasurableSet {s : Fin n → ℝ | s i < s j} :=
      measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
    simpa [hij] using hlt
  · simp [hij]

private lemma bwSimplex_subset_pi_Ioo (n : ℕ) (a b : ℝ) :
    bwSimplex n a b ⊆ Set.univ.pi (fun _ : Fin n ↦ Set.Ioo a b) :=
  fun _ ht k _ ↦ ht.1 k

private lemma fwSimplex_subset_pi_Ioo (n : ℕ) (a b : ℝ) :
    fwSimplex n a b ⊆ Set.univ.pi (fun _ : Fin n ↦ Set.Ioo a b) :=
  fun _ hs k _ ↦ hs.1 k

/-- Volume of `bwSimplex n a b` is finite for all `n, a, b`. -/
theorem volume_bwSimplex_lt_top (n : ℕ) (a b : ℝ) :
    volume (bwSimplex n a b) < ⊤ := by
  refine (measure_mono (bwSimplex_subset_pi_Ioo n a b)).trans_lt ?_
  rw [Real.volume_pi_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

/-- Volume of `fwSimplex n a b` is finite for all `n, a, b`. -/
theorem volume_fwSimplex_lt_top (n : ℕ) (a b : ℝ) :
    volume (fwSimplex n a b) < ⊤ := by
  refine (measure_mono (fwSimplex_subset_pi_Ioo n a b)).trans_lt ?_
  rw [Real.volume_pi_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

private lemma mem_bwSimplex_cons_iff {n : ℕ} {a b t₁ : ℝ} {τ : Fin n → ℝ} :
    Fin.cons t₁ τ ∈ bwSimplex (n + 1) a b ↔ t₁ ∈ Set.Ioo a b ∧ τ ∈ bwSimplex n a t₁ := by
  simp only [mem_bwSimplex_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨hbd, hanti⟩
    refine ⟨hbd 0, ⟨fun k ↦ ⟨(hbd k.succ).1, ?_⟩, fun i j hij ↦ ?_⟩⟩
    · simpa using hanti (Fin.lt_def.mpr (by simp : (0 : Fin (n + 1)).1 < k.succ.1))
    · simpa using hanti (Fin.succ_lt_succ_iff.mpr hij)
  · rintro ⟨⟨hat, htb⟩, ⟨hτbd, hτanti⟩⟩
    refine ⟨fun k ↦ Fin.cases ⟨hat, htb⟩ (fun j ↦ ⟨(hτbd j).1, (hτbd j).2.trans htb⟩) k, ?_⟩
    intro i j hij
    refine Fin.cases (fun j' h ↦ ?_) (fun i' j' h ↦ ?_) i j hij
    · cases j' using Fin.cases with
      | zero => exact (lt_irrefl 0 h).elim
      | succ k => simpa using (hτbd k).2
    · cases j' using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ h).elim
      | succ k => simpa using hτanti (Fin.succ_lt_succ_iff.mp h)

private lemma mem_fwSimplex_cons_iff {n : ℕ} {a b s₁ : ℝ} {σ : Fin n → ℝ} :
    Fin.cons s₁ σ ∈ fwSimplex (n + 1) a b ↔ s₁ ∈ Set.Ioo a b ∧ σ ∈ fwSimplex n s₁ b := by
  simp only [mem_fwSimplex_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨hbd, hmono⟩
    refine ⟨hbd 0, ⟨fun k ↦ ⟨?_, (hbd k.succ).2⟩, fun i j hij ↦ ?_⟩⟩
    · simpa using hmono (Fin.lt_def.mpr (by simp : (0 : Fin (n + 1)).1 < k.succ.1))
    · simpa using hmono (Fin.succ_lt_succ_iff.mpr hij)
  · rintro ⟨⟨has, hsb⟩, ⟨hσbd, hσmono⟩⟩
    refine ⟨fun k ↦ Fin.cases ⟨has, hsb⟩ (fun j ↦ ⟨has.trans (hσbd j).1, (hσbd j).2⟩) k, ?_⟩
    intro i j hij
    refine Fin.cases (fun j' h ↦ ?_) (fun i' j' h ↦ ?_) i j hij
    · cases j' using Fin.cases with
      | zero => exact (lt_irrefl 0 h).elim
      | succ k => simpa using (hσbd k).1
    · cases j' using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ h).elim
      | succ k => simpa using hσmono (Fin.succ_lt_succ_iff.mp h)

private lemma mem_bwSimplex_comp_rev_iff {n : ℕ} {a b : ℝ} {s : Fin n → ℝ} :
    (fun k : Fin n ↦ s (Fin.rev k)) ∈ bwSimplex n a b ↔ s ∈ fwSimplex n a b := by
  simp only [mem_bwSimplex_iff, mem_fwSimplex_iff]
  constructor
  · rintro ⟨hbd, hanti⟩
    refine ⟨fun k ↦ by simpa using hbd (Fin.rev k), fun i j hij ↦ ?_⟩
    simpa using hanti (Fin.rev_lt_rev.mpr hij)
  · rintro ⟨hbd, hmono⟩
    exact ⟨fun k ↦ hbd (Fin.rev k), fun i j hij ↦ hmono (Fin.rev_lt_rev.mpr hij)⟩

/-- Recursive iterated time integral `∫_a^b dt_1 ∫_a^{t_1} dt_2 … ∫_a^{t_{n-1}} dt_n f(t)`. -/
noncomputable def iteratedBwTimeIntegralFrom : (n : ℕ) → ℝ → ℝ → ((Fin n → ℝ) → ℝ) → ℝ
  | 0, _, _, f => f Fin.elim0
  | n + 1, a, b, f => ∫ t₁ in a..b, iteratedBwTimeIntegralFrom n a t₁ (fun τ ↦ f (Fin.cons t₁ τ))

/-- Unfolding equation for `iteratedBwTimeIntegralFrom` at `n = 0`. -/
@[simp, grind =]
theorem iteratedBwTimeIntegralFrom_zero (a b : ℝ) (f : (Fin 0 → ℝ) → ℝ) :
    iteratedBwTimeIntegralFrom 0 a b f = f Fin.elim0 := by rfl

/-- Unfolding equation for `iteratedBwTimeIntegralFrom` at `n + 1`. -/
@[simp, grind =]
theorem iteratedBwTimeIntegralFrom_succ (n : ℕ) (a b : ℝ) (f : (Fin (n + 1) → ℝ) → ℝ) :
    iteratedBwTimeIntegralFrom (n + 1) a b f =
      ∫ t₁ in a..b, iteratedBwTimeIntegralFrom n a t₁ (fun τ ↦ f (Fin.cons t₁ τ)) := by rfl

/-- Backward simplex iterated time integral `∫_0^T dt_1 ∫_0^{t_1} dt_2 … ∫_0^{t_{n-1}} dt_n f(t)`
appearing in `\label{eq:fn}` and `\label{An}`. -/
noncomputable def iteratedBwTimeIntegral (n : ℕ) (T : ℝ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  iteratedBwTimeIntegralFrom n 0 T f

theorem iteratedBwTimeIntegral_def (n : ℕ) (T : ℝ) (f : (Fin n → ℝ) → ℝ) :
    iteratedBwTimeIntegral n T f = iteratedBwTimeIntegralFrom n 0 T f := by rfl

@[simp, grind =]
theorem iteratedBwTimeIntegral_zero (T : ℝ) (f : (Fin 0 → ℝ) → ℝ) :
    iteratedBwTimeIntegral 0 T f = f Fin.elim0 := by rfl

@[simp, grind =]
theorem iteratedBwTimeIntegral_succ (n : ℕ) (T : ℝ) (f : (Fin (n + 1) → ℝ) → ℝ) :
    iteratedBwTimeIntegral (n + 1) T f =
      ∫ t₁ in (0 : ℝ)..T, iteratedBwTimeIntegral n t₁ (fun τ ↦ f (Fin.cons t₁ τ)) := by rfl

/-- Recursive forward iterated time integral
`∫_{a}^b ds_1 ∫_{s_1}^b ds_2 … ∫_{s_{n-1}}^b ds_n f(s)` appearing in `\label{eq:gn}` and
`\label{Anfw}`. -/
noncomputable def iteratedFwTimeIntegralFrom : (n : ℕ) → ℝ → ℝ → ((Fin n → ℝ) → ℝ) → ℝ
  | 0, _, _, f => f Fin.elim0
  | n + 1, a, b, f => ∫ s₁ in a..b, iteratedFwTimeIntegralFrom n s₁ b (fun σ ↦ f (Fin.cons s₁ σ))

@[simp, grind =]
theorem iteratedFwTimeIntegralFrom_zero (a b : ℝ) (f : (Fin 0 → ℝ) → ℝ) :
    iteratedFwTimeIntegralFrom 0 a b f = f Fin.elim0 := by rfl

@[simp, grind =]
theorem iteratedFwTimeIntegralFrom_succ (n : ℕ) (a b : ℝ) (f : (Fin (n + 1) → ℝ) → ℝ) :
    iteratedFwTimeIntegralFrom (n + 1) a b f =
      ∫ s₁ in a..b, iteratedFwTimeIntegralFrom n s₁ b (fun σ ↦ f (Fin.cons s₁ σ)) := by rfl

/-- Forward simplex iterated time integral from `0` to `T`. -/
noncomputable def iteratedFwTimeIntegral (n : ℕ) (T : ℝ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  iteratedFwTimeIntegralFrom n 0 T f

theorem iteratedFwTimeIntegral_def (n : ℕ) (T : ℝ) (f : (Fin n → ℝ) → ℝ) :
    iteratedFwTimeIntegral n T f = iteratedFwTimeIntegralFrom n 0 T f := by rfl

@[simp, grind =]
theorem iteratedFwTimeIntegral_zero (T : ℝ) (f : (Fin 0 → ℝ) → ℝ) :
    iteratedFwTimeIntegral 0 T f = f Fin.elim0 := by rfl

@[simp, grind =]
theorem iteratedFwTimeIntegral_succ (n : ℕ) (T : ℝ) (f : (Fin (n + 1) → ℝ) → ℝ) :
    iteratedFwTimeIntegral (n + 1) T f =
      ∫ s₁ in (0 : ℝ)..T, iteratedFwTimeIntegralFrom n s₁ T (fun σ ↦ f (Fin.cons s₁ σ)) := by rfl

/-- Constant simplex volume identity
`iteratedBwTimeIntegralFrom n a b (fun _ ↦ c) = (b - a)^n / n! * c` when `a ≤ b`. -/
theorem iteratedBwTimeIntegralFrom_const (n : ℕ) {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    iteratedBwTimeIntegralFrom n a b (fun _ ↦ c) = (b - a) ^ n / (n.factorial : ℝ) * c := by
  induction n generalizing b with
  | zero => simp
  | succ k ih =>
    rw [iteratedBwTimeIntegralFrom_succ]
    have hcongr : ∀ t₁ ∈ uIcc a b,
        iteratedBwTimeIntegralFrom k a t₁ (fun _ ↦ c) =
          (t₁ - a) ^ k / (k.factorial : ℝ) * c := fun t₁ ht₁ ↦ by
      rw [uIcc_of_le hab] at ht₁; exact ih ht₁.1
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ t₁ ∈ uIcc a b,
        HasDerivAt (fun u : ℝ ↦ (u - a) ^ (k + 1) / ((k + 1).factorial : ℝ) * c)
          ((t₁ - a) ^ k / (k.factorial : ℝ) * c) t₁ := fun t₁ _ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ u - a) 1 t₁ := (hasDerivAt_id t₁).sub_const a
      have hp : HasDerivAt (fun u : ℝ ↦ (u - a) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * (t₁ - a) ^ k * 1) t₁ := HasDerivAt.pow hlin (k + 1)
      refine ((hp.div_const ((k + 1).factorial : ℝ)).mul_const c).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk, hfac]
    have hcont : Continuous (fun t₁ : ℝ ↦ (t₁ - a) ^ k / (k.factorial : ℝ) * c) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
    simp

/-- Constant forward simplex volume
`iteratedFwTimeIntegralFrom n a b (fun _ ↦ c) = (b - a)^n / n! * c` when `a ≤ b`. -/
theorem iteratedFwTimeIntegralFrom_const (n : ℕ) {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    iteratedFwTimeIntegralFrom n a b (fun _ ↦ c) = (b - a) ^ n / (n.factorial : ℝ) * c := by
  induction n generalizing a with
  | zero => simp
  | succ k ih =>
    rw [iteratedFwTimeIntegralFrom_succ]
    have hcongr : ∀ s₁ ∈ uIcc a b,
        iteratedFwTimeIntegralFrom k s₁ b (fun _ ↦ c) =
          (b - s₁) ^ k / (k.factorial : ℝ) * c := fun s₁ hs₁ ↦ by
      rw [uIcc_of_le hab] at hs₁; exact ih hs₁.2
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ s₁ ∈ uIcc a b,
        HasDerivAt (fun u : ℝ ↦ -((b - u) ^ (k + 1) / ((k + 1).factorial : ℝ) * c))
          ((b - s₁) ^ k / (k.factorial : ℝ) * c) s₁ := fun s₁ _ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ b - u) (-1) s₁ :=
        (hasDerivAt_const s₁ b).sub (hasDerivAt_id s₁) |>.congr_deriv (by ring)
      have hp : HasDerivAt (fun u : ℝ ↦ (b - u) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * (b - s₁) ^ k * (-1)) s₁ := HasDerivAt.pow hlin (k + 1)
      refine (((hp.div_const ((k + 1).factorial : ℝ)).mul_const c).neg).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk, hfac]
    have hcont : Continuous (fun s₁ : ℝ ↦ (b - s₁) ^ k / (k.factorial : ℝ) * c) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
    simp

/-- Constant backward simplex integral over `[0, T]` equals `T^n / n! * c` for `0 ≤ T`. -/
theorem iteratedBwTimeIntegral_const (n : ℕ) {T : ℝ} (hT : 0 ≤ T) (c : ℝ) :
    iteratedBwTimeIntegral n T (fun _ ↦ c) = T ^ n / (n.factorial : ℝ) * c := by
  simpa [iteratedBwTimeIntegral_def] using iteratedBwTimeIntegralFrom_const n hT c

/-- Uniform absolute bound on `iteratedBwTimeIntegralFrom n a b f` for bounded continuous `f`. -/
theorem abs_iteratedBwTimeIntegralFrom_le (n : ℕ) {a b M : ℝ} (hab : a ≤ b) (_hM : 0 ≤ M)
    {f : (Fin n → ℝ) → ℝ} (hf_cont : Continuous f) (hf_le : ∀ t ∈ bwSimplex n a b, |f t| ≤ M) :
    |iteratedBwTimeIntegralFrom n a b f| ≤ (b - a) ^ n / (n.factorial : ℝ) * M := by
  induction n generalizing b with
  | zero =>
    rw [iteratedBwTimeIntegralFrom_zero]
    simpa using hf_le Fin.elim0 ⟨fun k ↦ Fin.elim0 k, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    rw [iteratedBwTimeIntegralFrom_succ]
    have hbound : ∀ t₁ ∈ Ioc a b,
        ‖iteratedBwTimeIntegralFrom k a t₁ (fun τ ↦ f (Fin.cons t₁ τ))‖ ≤
          (t₁ - a) ^ k / (k.factorial : ℝ) * M := fun t₁ ht₁ ↦ by
      rw [Real.norm_eq_abs]
      refine ih ht₁.1.le (hf_cont.comp (continuous_pi fun j ↦ by
        cases j using Fin.cases with
        | zero => exact continuous_const
        | succ m => exact continuous_apply m)) fun τ hτ ↦ ?_
      by_cases hlt : t₁ < b
      · exact hf_le _ (mem_bwSimplex_cons_iff.mpr ⟨⟨ht₁.1, hlt⟩, hτ⟩)
      · have htb : t₁ = b := le_antisymm ht₁.2 (not_lt.mp hlt)
        subst htb
        have hlim : Filter.Tendsto (fun s : ℝ ↦ |f (Fin.cons s τ)|)
            (nhdsWithin t₁ (Iio t₁)) (nhds |f (Fin.cons t₁ τ)|) :=
          ((hf_cont.comp (continuous_pi fun j ↦ by
            cases j using Fin.cases with
            | zero => exact continuous_id
            | succ m => exact continuous_const)).abs.continuousAt).continuousWithinAt
        have hev : ∀ᶠ s in nhdsWithin t₁ (Iio t₁), |f (Fin.cons s τ)| ≤ M := by
          by_cases hk : k = 0
          · subst hk
            filter_upwards [Ioo_mem_nhdsLT ht₁.1] with s hs
            exact hf_le _ (mem_bwSimplex_cons_iff.mpr ⟨hs,
              ⟨fun m ↦ Fin.elim0 m, fun i ↦ Fin.elim0 i⟩⟩)
          · have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
              ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩
            let l : ℝ := Finset.univ.sup' hne τ
            have hl_lt : l < t₁ := Finset.sup'_lt_iff hne |>.mpr fun m _ ↦ (hτ.1 m).2
            filter_upwards [Ioo_mem_nhdsLT hl_lt] with s hs
            have h_as : a < s := (hτ.1 ⟨0, Nat.pos_of_ne_zero hk⟩).1.trans_le
              ((Finset.le_sup' τ (Finset.mem_univ _)).trans hs.1.le)
            have hm_s : ∀ m : Fin k, τ m < s := fun m ↦
              lt_of_le_of_lt (Finset.le_sup' τ (Finset.mem_univ m)) hs.1
            exact hf_le _ (mem_bwSimplex_cons_iff.mpr ⟨⟨h_as, hs.2⟩,
              ⟨fun m ↦ ⟨(hτ.1 m).1, hm_s m⟩, hτ.2⟩⟩)
        exact le_of_tendsto hlim hev
    have hconst_int : IntervalIntegrable
        (fun t₁ ↦ (t₁ - a) ^ k / (k.factorial : ℝ) * M) volume a b :=
      (by fun_prop : Continuous fun t₁ ↦
        (t₁ - a) ^ k / (k.factorial : ℝ) * M).intervalIntegrable a b
    calc
      ‖∫ t₁ in a..b, iteratedBwTimeIntegralFrom k a t₁ (fun τ ↦ f (Fin.cons t₁ τ))‖
        ≤ ∫ t₁ in a..b, (t₁ - a) ^ k / (k.factorial : ℝ) * M :=
          intervalIntegral.norm_integral_le_of_norm_le hab
            (ae_of_all _ fun t₁ ht₁ ↦ hbound t₁ ht₁) hconst_int
      _ = (b - a) ^ (k + 1) / ((k + 1).factorial : ℝ) * M := by
          have h_ind := iteratedBwTimeIntegralFrom_const (k + 1) hab M
          rw [iteratedBwTimeIntegralFrom_succ] at h_ind
          have hcongr : ∀ t₁ ∈ uIcc a b,
              iteratedBwTimeIntegralFrom k a t₁ (fun _ ↦ M) =
                (t₁ - a) ^ k / (k.factorial : ℝ) * M := fun t₁ ht₁ ↦ by
            rw [uIcc_of_le hab] at ht₁
            exact iteratedBwTimeIntegralFrom_const k ht₁.1 M
          rwa [intervalIntegral.integral_congr hcongr] at h_ind

/-- Uniform absolute bound on `iteratedBwTimeIntegral n T f` for `0 ≤ T` and continuous `f`. -/
theorem abs_iteratedBwTimeIntegral_le (n : ℕ) {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    {f : (Fin n → ℝ) → ℝ} (hf_cont : Continuous f) (hf_le : ∀ t ∈ bwSimplex n 0 T, |f t| ≤ M) :
    |iteratedBwTimeIntegral n T f| ≤ T ^ n / (n.factorial : ℝ) * M := by
  simpa [iteratedBwTimeIntegral_def] using abs_iteratedBwTimeIntegralFrom_le n hT hM hf_cont hf_le

/-- Tonelli bridge between the `ℝ≥0∞`-valued Lebesgue integral over `bwSimplex n a b` and the
nested interval `lintegral` for any `Measurable` function `f : (Fin n → ℝ) → ℝ≥0∞` when `a ≤ b`. -/
theorem setLIntegral_bwSimplex_eq :
    ∀ (n : ℕ) {a b : ℝ}, a ≤ b → ∀ (f : (Fin n → ℝ) → ℝ≥0∞), Measurable f →
      (∫⁻ t in bwSimplex n a b, f t) =
        match n with
        | 0 => f Fin.elim0
        | k + 1 => ∫⁻ t₁ in Set.Ioo a b,
            ∫⁻ τ in bwSimplex k a t₁, f (Fin.cons t₁ τ)
  | 0, a, b, _, f, _ => by
    have huni : bwSimplex 0 a b = Set.univ := by
      ext t; simp [Subsingleton.elim t Fin.elim0, StrictAnti]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [MeasureTheory.volume_pi, Measure.pi_empty_univ]
    rw [huni, Measure.restrict_univ, lintegral_unique, hvol, mul_one]
    exact congrArg f (Subsingleton.elim _ _)
  | k + 1, a, b, hab, f, hf => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
    have he_mp : MeasurePreserving e (volume.prod volume) volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
    have hpre : e ⁻¹' bwSimplex (k + 1) a b =
        (Set.Ioo a b ×ˢ Set.univ) ∩ {p : ℝ × (Fin k → ℝ) | p.2 ∈ bwSimplex k a p.1} := by
      ext ⟨t₁, τ⟩
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
        Set.mem_ofPred_eq, e, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
        mem_bwSimplex_cons_iff]
    let B : Set (ℝ × (Fin k → ℝ)) := {p : ℝ × (Fin k → ℝ) | p.2 ∈ bwSimplex k a p.1}
    have hB : MeasurableSet B := by
      have hBeq : B = (⋂ m : Fin k, ({p : ℝ × (Fin k → ℝ) | a < p.2 m} ∩
          {p : ℝ × (Fin k → ℝ) | p.2 m < p.1})) ∩
          ⋂ (i : Fin k) (j : Fin k), {p : ℝ × (Fin k → ℝ) | i < j → p.2 j < p.2 i} := by
        ext ⟨t₁, τ⟩; simp [B, StrictAnti]
      rw [hBeq]
      refine (MeasurableSet.iInter fun m ↦ (measurableSet_lt measurable_const
        ((measurable_pi_apply m).comp measurable_snd)).inter (measurableSet_lt
        ((measurable_pi_apply m).comp measurable_snd) measurable_fst)).inter ?_
      refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
      by_cases hij : i < j
      · have hlt : MeasurableSet {p : ℝ × (Fin k → ℝ) | p.2 j < p.2 i} :=
          measurableSet_lt ((measurable_pi_apply j).comp measurable_snd)
            ((measurable_pi_apply i).comp measurable_snd)
        simpa [hij] using hlt
      · simp [hij]
    rw [← he_mp.setLIntegral_comp_preimage_emb e.measurableEmbedding f (bwSimplex (k + 1) a b),
      hpre, Set.inter_comm, ← setLIntegral_indicator hB]
    rw [setLIntegral_prod (B.indicator (fun p ↦ f (e p)))
      (Measurable.indicator (hf.comp e.measurable) hB).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t₁ _ ↦ ?_
    have hslice : (fun τ : Fin k → ℝ ↦ B.indicator (fun p ↦ f (e p)) (t₁, τ)) =
        (bwSimplex k a t₁).indicator (fun τ ↦ f (Fin.cons t₁ τ)) := by
      ext τ
      by_cases hτ : τ ∈ bwSimplex k a t₁
      · have hpB : ((t₁, τ) : ℝ × (Fin k → ℝ)) ∈ B := hτ
        rw [Set.indicator_of_mem hpB, Set.indicator_of_mem hτ]
        dsimp only [e]
        rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
      · have hpB : ((t₁, τ) : ℝ × (Fin k → ℝ)) ∉ B := hτ
        rw [Set.indicator_of_notMem hpB, Set.indicator_of_notMem hτ]
    rw [hslice, setLIntegral_indicator (measurableSet_bwSimplex k a t₁), Set.inter_univ]

/-- Bochner simplex–iterated-integral bridge: for `a ≤ b` and continuous `f : (Fin n → ℝ) → ℝ`,
the Lebesgue set integral `∫ t in bwSimplex n a b, f t` equals
`iteratedBwTimeIntegralFrom n a b f`. -/
theorem setIntegral_bwSimplex_eq_iteratedBwTimeIntegralFrom :
    ∀ (n : ℕ) {a b : ℝ}, a ≤ b → ∀ (f : (Fin n → ℝ) → ℝ), Continuous f →
      (∫ t in bwSimplex n a b, f t) = iteratedBwTimeIntegralFrom n a b f
  | 0, a, b, _, f, _ => by
    have huni : bwSimplex 0 a b = Set.univ := by
      ext t; simp [Subsingleton.elim t Fin.elim0, StrictAnti]
    have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      rw [Measure.real_def, MeasureTheory.volume_pi, Measure.pi_empty_univ, ENNReal.toReal_one]
    rw [huni, Measure.restrict_univ, integral_unique, hvol, one_smul,
      iteratedBwTimeIntegralFrom_zero]
    exact congrArg f (Subsingleton.elim _ _)
  | k + 1, a, b, hab, f, hf => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
    have he_mp : MeasurePreserving e (volume.prod volume) volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
    have hpre : e ⁻¹' bwSimplex (k + 1) a b =
        (Set.Ioo a b ×ˢ Set.univ) ∩ {p : ℝ × (Fin k → ℝ) | p.2 ∈ bwSimplex k a p.1} := by
      ext ⟨t₁, τ⟩
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
        Set.mem_ofPred_eq, e, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
        mem_bwSimplex_cons_iff]
    let B : Set (ℝ × (Fin k → ℝ)) := {p : ℝ × (Fin k → ℝ) | p.2 ∈ bwSimplex k a p.1}
    have hB : MeasurableSet B := by
      have hBeq : B = (⋂ m : Fin k, ({p : ℝ × (Fin k → ℝ) | a < p.2 m} ∩
          {p : ℝ × (Fin k → ℝ) | p.2 m < p.1})) ∩
          ⋂ (i : Fin k) (j : Fin k), {p : ℝ × (Fin k → ℝ) | i < j → p.2 j < p.2 i} := by
        ext ⟨t₁, τ⟩; simp [B, StrictAnti]
      rw [hBeq]
      refine (MeasurableSet.iInter fun m ↦ (measurableSet_lt measurable_const
        ((measurable_pi_apply m).comp measurable_snd)).inter (measurableSet_lt
        ((measurable_pi_apply m).comp measurable_snd) measurable_fst)).inter ?_
      refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
      by_cases hij : i < j
      · have hlt : MeasurableSet {p : ℝ × (Fin k → ℝ) | p.2 j < p.2 i} :=
          measurableSet_lt ((measurable_pi_apply j).comp measurable_snd)
            ((measurable_pi_apply i).comp measurable_snd)
        simpa [hij] using hlt
      · simp [hij]
    have hK_int : IntegrableOn f (bwSimplex (k + 1) a b) volume := by
      have hcomp : IsCompact (Set.univ.pi (fun _ : Fin (k + 1) ↦ Set.Icc a b)) :=
        isCompact_univ_pi fun _ ↦ isCompact_Icc
      exact (hf.continuousOn.integrableOn_compact hcomp).mono_set
        fun _ ht m _ ↦ ⟨(ht.1 m).1.le, (ht.1 m).2.le⟩
    have hint_pre : IntegrableOn (fun p ↦ f (e p)) (e ⁻¹' bwSimplex (k + 1) a b)
        (volume.prod volume) :=
      (he_mp.integrableOn_comp_preimage e.measurableEmbedding).mpr hK_int
    have hint_prod : IntegrableOn (B.indicator (fun p ↦ f (e p)))
        (Set.Ioo a b ×ˢ Set.univ) (volume.prod volume) := by
      have heq : (Set.Ioo a b ×ˢ Set.univ).indicator (B.indicator (fun p ↦ f (e p))) =
          (e ⁻¹' bwSimplex (k + 1) a b).indicator (fun p ↦ f (e p)) := by
        rw [Set.indicator_indicator, hpre]
      have hint_ind : Integrable ((Set.Ioo a b ×ˢ Set.univ).indicator
          (B.indicator (fun p ↦ f (e p)))) (volume.prod volume) := by
        rw [heq]
        exact (integrable_indicator_iff
          ((measurableSet_bwSimplex (k + 1) a b).preimage e.measurable)).mpr hint_pre
      exact (integrable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ)).mp hint_ind
    rw [← he_mp.setIntegral_preimage_emb e.measurableEmbedding f (bwSimplex (k + 1) a b),
      hpre, ← setIntegral_indicator hB, setIntegral_prod _ hint_prod]
    rw [iteratedBwTimeIntegralFrom_succ, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t₁ ht₁ ↦ ?_
    have hslice : (fun τ : Fin k → ℝ ↦ B.indicator (fun p ↦ f (e p)) (t₁, τ)) =
        (bwSimplex k a t₁).indicator (fun τ ↦ f (Fin.cons t₁ τ)) := by
      ext τ
      by_cases hτ : τ ∈ bwSimplex k a t₁
      · have hpB : ((t₁, τ) : ℝ × (Fin k → ℝ)) ∈ B := hτ
        rw [Set.indicator_of_mem hpB, Set.indicator_of_mem hτ]
        dsimp only [e]
        rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
      · have hpB : ((t₁, τ) : ℝ × (Fin k → ℝ)) ∉ B := hτ
        rw [Set.indicator_of_notMem hpB, Set.indicator_of_notMem hτ]
    rw [hslice, setIntegral_indicator (measurableSet_bwSimplex k a t₁), Set.univ_inter]
    exact setIntegral_bwSimplex_eq_iteratedBwTimeIntegralFrom k ht₁.1.le
      (fun τ ↦ f (Fin.cons t₁ τ)) (hf.comp (continuous_pi fun j ↦ by
        cases j using Fin.cases with
        | zero => exact continuous_const
        | succ m => exact continuous_apply m))

/-- Bochner simplex–iterated-integral bridge for `fwSimplex n a b` and continuous `f`. -/
theorem setIntegral_fwSimplex_eq_iteratedFwTimeIntegralFrom :
    ∀ (n : ℕ) {a b : ℝ}, a ≤ b → ∀ (f : (Fin n → ℝ) → ℝ), Continuous f →
      (∫ s in fwSimplex n a b, f s) = iteratedFwTimeIntegralFrom n a b f
  | 0, a, b, _, f, _ => by
    have huni : fwSimplex 0 a b = Set.univ := by
      ext s; simp [Subsingleton.elim s Fin.elim0, StrictMono]
    have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      rw [Measure.real_def, MeasureTheory.volume_pi, Measure.pi_empty_univ, ENNReal.toReal_one]
    rw [huni, Measure.restrict_univ, integral_unique, hvol, one_smul,
      iteratedFwTimeIntegralFrom_zero]
    exact congrArg f (Subsingleton.elim _ _)
  | k + 1, a, b, hab, f, hf => by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
    have he_mp : MeasurePreserving e (volume.prod volume) volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm
    have hpre : e ⁻¹' fwSimplex (k + 1) a b =
        (Set.Ioo a b ×ˢ Set.univ) ∩ {p : ℝ × (Fin k → ℝ) | p.2 ∈ fwSimplex k p.1 b} := by
      ext ⟨s₁, σ⟩
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
        Set.mem_ofPred_eq, e, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
        mem_fwSimplex_cons_iff]
    let B : Set (ℝ × (Fin k → ℝ)) := {p : ℝ × (Fin k → ℝ) | p.2 ∈ fwSimplex k p.1 b}
    have hB : MeasurableSet B := by
      have hBeq : B = (⋂ m : Fin k, ({p : ℝ × (Fin k → ℝ) | p.1 < p.2 m} ∩
          {p : ℝ × (Fin k → ℝ) | p.2 m < b})) ∩
          ⋂ (i : Fin k) (j : Fin k), {p : ℝ × (Fin k → ℝ) | i < j → p.2 i < p.2 j} := by
        ext ⟨s₁, σ⟩; simp [B, StrictMono]
      rw [hBeq]
      refine (MeasurableSet.iInter fun m ↦ (measurableSet_lt measurable_fst
        ((measurable_pi_apply m).comp measurable_snd)).inter (measurableSet_lt
        ((measurable_pi_apply m).comp measurable_snd) measurable_const)).inter ?_
      refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
      by_cases hij : i < j
      · have hlt : MeasurableSet {p : ℝ × (Fin k → ℝ) | p.2 i < p.2 j} :=
          measurableSet_lt ((measurable_pi_apply i).comp measurable_snd)
            ((measurable_pi_apply j).comp measurable_snd)
        simpa [hij] using hlt
      · simp [hij]
    have hK_int : IntegrableOn f (fwSimplex (k + 1) a b) volume := by
      have hcomp : IsCompact (Set.univ.pi (fun _ : Fin (k + 1) ↦ Set.Icc a b)) :=
        isCompact_univ_pi fun _ ↦ isCompact_Icc
      exact (hf.continuousOn.integrableOn_compact hcomp).mono_set
        fun _ hs m _ ↦ ⟨(hs.1 m).1.le, (hs.1 m).2.le⟩
    have hint_pre : IntegrableOn (fun p ↦ f (e p)) (e ⁻¹' fwSimplex (k + 1) a b)
        (volume.prod volume) :=
      (he_mp.integrableOn_comp_preimage e.measurableEmbedding).mpr hK_int
    have hint_prod : IntegrableOn (B.indicator (fun p ↦ f (e p)))
        (Set.Ioo a b ×ˢ Set.univ) (volume.prod volume) := by
      have heq : (Set.Ioo a b ×ˢ Set.univ).indicator (B.indicator (fun p ↦ f (e p))) =
          (e ⁻¹' fwSimplex (k + 1) a b).indicator (fun p ↦ f (e p)) := by
        rw [Set.indicator_indicator, hpre]
      have hint_ind : Integrable ((Set.Ioo a b ×ˢ Set.univ).indicator
          (B.indicator (fun p ↦ f (e p)))) (volume.prod volume) := by
        rw [heq]
        exact (integrable_indicator_iff
          ((measurableSet_fwSimplex (k + 1) a b).preimage e.measurable)).mpr hint_pre
      exact (integrable_indicator_iff (measurableSet_Ioo.prod MeasurableSet.univ)).mp hint_ind
    rw [← he_mp.setIntegral_preimage_emb e.measurableEmbedding f (fwSimplex (k + 1) a b),
      hpre, ← setIntegral_indicator hB, setIntegral_prod _ hint_prod]
    rw [iteratedFwTimeIntegralFrom_succ, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s₁ hs₁ ↦ ?_
    have hslice : (fun σ : Fin k → ℝ ↦ B.indicator (fun p ↦ f (e p)) (s₁, σ)) =
        (fwSimplex k s₁ b).indicator (fun σ ↦ f (Fin.cons s₁ σ)) := by
      ext σ
      by_cases hσ : σ ∈ fwSimplex k s₁ b
      · have hpB : ((s₁, σ) : ℝ × (Fin k → ℝ)) ∈ B := hσ
        rw [Set.indicator_of_mem hpB, Set.indicator_of_mem hσ]
        dsimp only [e]
        rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
      · have hpB : ((s₁, σ) : ℝ × (Fin k → ℝ)) ∉ B := hσ
        rw [Set.indicator_of_notMem hpB, Set.indicator_of_notMem hσ]
    rw [hslice, setIntegral_indicator (measurableSet_fwSimplex k s₁ b), Set.univ_inter]
    exact setIntegral_fwSimplex_eq_iteratedFwTimeIntegralFrom k hs₁.2.le
      (fun σ ↦ f (Fin.cons s₁ σ)) (hf.comp (continuous_pi fun j ↦ by
        cases j using Fin.cases with
        | zero => exact continuous_const
        | succ m => exact continuous_apply m))

/-- Simplex reversal equivalence: integrating over `bwSimplex n a b` equals integrating
`s ↦ f (fun k ↦ s (Fin.rev k))` over `fwSimplex n a b`. -/
theorem setIntegral_bwSimplex_eq_fwSimplex_rev (n : ℕ) (a b : ℝ) (f : (Fin n → ℝ) → ℝ) :
    (∫ t in bwSimplex n a b, f t) = ∫ s in fwSimplex n a b, f (fun k ↦ s (Fin.rev k)) := by
  let revE := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) Fin.revPerm
  have hmp : MeasurePreserving revE volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) Fin.revPerm
  have hrev_apply : ∀ s : Fin n → ℝ, revE s = fun k ↦ s (Fin.rev k) := fun s ↦ by
    ext k
    change (Equiv.piCongrLeft (fun _ : Fin n ↦ ℝ) Fin.revPerm s) k = _
    have happ := Equiv.piCongrLeft_apply_apply (fun _ : Fin n ↦ ℝ) Fin.revPerm s (Fin.rev k)
    simpa [Fin.revPerm] using happ
  have hpre : revE ⁻¹' bwSimplex n a b = fwSimplex n a b := by
    ext s; simp only [Set.mem_preimage, hrev_apply, mem_bwSimplex_comp_rev_iff]
  rw [← hmp.setIntegral_preimage_emb revE.measurableEmbedding f (bwSimplex n a b), hpre]
  exact setIntegral_congr_fun (measurableSet_fwSimplex n a b) fun s _ ↦ by rw [hrev_apply]

/-- Fubini simplex reversal for continuous integrands: for `0 ≤ T`,
`iteratedBwTimeIntegral n T f = iteratedFwTimeIntegral n T (fun s ↦ f (fun k ↦ s (Fin.rev k)))`. -/
theorem iteratedBwTimeIntegral_eq_iteratedFwTimeIntegral (n : ℕ) {T : ℝ} (hT : 0 ≤ T)
    {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) :
    iteratedBwTimeIntegral n T f =
      iteratedFwTimeIntegral n T (fun s ↦ f (fun k ↦ s (Fin.rev k))) := by
  rw [iteratedBwTimeIntegral_def, iteratedFwTimeIntegral_def]
  have hrev_cont : Continuous (fun s : Fin n → ℝ ↦ f (fun k ↦ s (Fin.rev k))) :=
    hf.comp (continuous_pi fun k ↦ continuous_apply (Fin.rev k))
  rw [← setIntegral_bwSimplex_eq_iteratedBwTimeIntegralFrom n hT f hf,
    ← setIntegral_fwSimplex_eq_iteratedFwTimeIntegralFrom n hT _ hrev_cont]
  exact setIntegral_bwSimplex_eq_fwSimplex_rev n 0 T f

end SimplexIntegrals

/-! ### Backward Wigner resolvent expansion and Appendix C solution theorem -/

section WignerResolventSeries

variable {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}

/-- Single-path integrand `γ^n e^{-γ t} (∏_{k=1}^n α_{i_k, j_k}) f_{w_0}(p_n(0), x_n(0))` of the
`n`-th Wigner resolvent term `f_n(p, x, t)` (`\label{eq:fn}`, line 510). -/
noncomputable def bwWignerResolventPathTerm (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ : ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : ℝ)
    (τ : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) : ℝ :=
  γ ^ n * Real.exp (-γ * t) *
    (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
    fw₀ (bwScatteredTrajectory Φ ΔP ΔX t z τ ij 0)

theorem bwWignerResolventPathTerm_def (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ : ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : ℝ)
    (τ : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    bwWignerResolventPathTerm Φ ΔP ΔX γ fw₀ n z t τ ij =
      γ ^ n * Real.exp (-γ * t) *
        (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
        fw₀ (bwScatteredTrajectory Φ ΔP ΔX t z τ ij 0) := by rfl

/-- Stencil-summed time integrand of the `n`-th Wigner resolvent term `f_n(p, x, t)` in Eq. (15). -/
noncomputable def bwWignerResolventTimeIntegrand (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ : ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : ℝ) (τ : Fin n → ℝ) : ℝ :=
  γ ^ n * Real.exp (-γ * t) *
    ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
      (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
        fw₀ (bwScatteredTrajectory Φ ΔP ΔX t z τ ij 0)

theorem bwWignerResolventTimeIntegrand_def (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ : ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : ℝ) (τ : Fin n → ℝ) :
    bwWignerResolventTimeIntegrand Φ ΔP ΔX γ fw₀ n z t τ =
      γ ^ n * Real.exp (-γ * t) *
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            fw₀ (bwScatteredTrajectory Φ ΔP ΔX t z τ ij 0) := by rfl

@[simp, grind =]
theorem bwWignerResolventTimeIntegrand_zero (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ : ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : ℝ) (τ : Fin 0 → ℝ) :
    bwWignerResolventTimeIntegrand Φ ΔP ΔX γ fw₀ 0 z t τ =
      Real.exp (-γ * t) * fw₀ (bwFlow Φ 0 z.1 z.2 t) := by
  simp [bwWignerResolventTimeIntegrand_def]

/-- Full simplex-integrated `n`-th Wigner resolvent term `f_n(p, x, t)` of Eq. (15) and Appendix
C. -/
noncomputable def bwWignerResolventTerm (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ : ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : ℝ) : ℝ :=
  iteratedBwTimeIntegral n t (fun τ ↦ bwWignerResolventTimeIntegrand Φ ΔP ΔX γ fw₀ n z t τ)

theorem bwWignerResolventTerm_def (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ : ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : ℝ) :
    bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z t =
      iteratedBwTimeIntegral n t (fun τ ↦ bwWignerResolventTimeIntegrand Φ ΔP ΔX γ fw₀ n z t τ) :=
  by rfl

@[simp, grind =]
theorem bwWignerResolventTerm_zero (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ : ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : ℝ) :
    bwWignerResolventTerm Φ ΔP ΔX γ fw₀ 0 z t =
      Real.exp (-γ * t) * fw₀ (bwFlow Φ 0 z.1 z.2 t) := by
  simp [bwWignerResolventTerm_def]

private lemma sum_abs_prod_wignerStencilAlpha (n : ℕ) :
    ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        |∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2| = (41 : ℝ) ^ n := by
  have h : (∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
      ∏ k : Fin n, |wignerStencilAlpha (ij k).1 (ij k).2|) =
      ∏ _ : Fin n, ∑ pq ∈ stencilPairs, |wignerStencilAlpha pq.1 pq.2| :=
    (Finset.prod_univ_sum (fun _ : Fin n ↦ stencilPairs)
      (fun (_ : Fin n) (pq : (Fin 2 → ℤ) × (Fin 2 → ℤ)) ↦
        |wignerStencilAlpha pq.1 pq.2|)).symm
  simp only [Finset.abs_prod, h, sum_abs_wignerStencilAlpha, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private lemma continuous_singleScatterEquiv {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) (i j : Fin 2 → ℤ) :
    Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      singleScatterEquiv Φ ΔP ΔX q.1 i j q.2) := by
  have hback : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow q.1 0 q.2) :=
    hflow.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hshift : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      phaseShiftEquiv ΔP ΔX i j (Φ.flow q.1 0 q.2)) := by
    refine Continuous.prodMk (continuous_pi fun a ↦ ?_) (continuous_pi fun a ↦ ?_)
    · have ha : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          (Φ.flow q.1 0 q.2).1 a) := (continuous_apply a).comp (continuous_fst.comp hback)
      refine (continuous_add.comp (ha.prodMk
        (continuous_const (y := (i a : ℝ) * ΔP)))).congr fun q ↦ ?_
      simp [phaseShiftEquiv_apply, phaseShift1D_apply]
    · have ha : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          (Φ.flow q.1 0 q.2).2 a) := (continuous_apply a).comp (continuous_snd.comp hback)
      refine (continuous_add.comp (ha.prodMk
        (continuous_const (y := (j a : ℝ) * ΔX)))).congr fun q ↦ ?_
      simp [phaseShiftEquiv_apply, phaseShift1D_apply]
  have hfin : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      Φ.flow 0 q.1 (phaseShiftEquiv ΔP ΔX i j (Φ.flow q.1 0 q.2))) :=
    hflow.comp (continuous_const.prodMk (continuous_fst.prodMk hshift))
  refine hfin.congr fun q ↦ ?_
  exact (singleScatterEquiv_apply Φ ΔP ΔX q.1 i j q.2).symm

private lemma continuous_bwScatterChainEquiv {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) :
    ∀ (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)),
      Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        bwScatterChainEquiv Φ ΔP ΔX q.2 ij q.1)
  | 0, ij => by
    refine continuous_fst.congr fun q ↦ ?_
    simp [bwScatterChainEquiv_zero]
  | k + 1, ij => by
    have hprev := continuous_bwScatterChainEquiv hflow ΔP ΔX k (fun j ↦ ij (Fin.castSucc j))
    have hprev' : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
        bwScatterChainEquiv Φ ΔP ΔX (fun j : Fin k ↦ q.2 (Fin.castSucc j))
          (fun j : Fin k ↦ ij (Fin.castSucc j)) q.1) :=
      hprev.comp (continuous_fst.prodMk (continuous_pi fun j ↦
        (continuous_apply (Fin.castSucc j)).comp continuous_snd))
    have htime : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
        q.2 (Fin.last k)) :=
      (continuous_apply (Fin.last k)).comp continuous_snd
    have hcomp := (continuous_singleScatterEquiv hflow ΔP ΔX
      (ij (Fin.last k)).1 (ij (Fin.last k)).2).comp (htime.prodMk hprev')
    refine hcomp.congr fun q ↦ ?_
    simp [bwScatterChainEquiv_succ]

private lemma continuous_scatteredFlowEquiv {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ × (Fin n → ℝ) ↦
      scatteredFlowEquiv Φ ΔP ΔX q.2.1 q.2.2 ij q.1) := by
  have hinit : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ × (Fin n → ℝ) ↦
      Φ.flow 0 q.2.1 q.1) :=
    hflow.comp (continuous_const.prodMk
      ((continuous_fst.comp continuous_snd).prodMk continuous_fst))
  have hcomp := (continuous_bwScatterChainEquiv hflow ΔP ΔX n ij).comp
    (hinit.prodMk (continuous_snd.comp continuous_snd))
  refine hcomp.congr fun q ↦ ?_
  dsimp only [Function.comp_def]
  rw [scatteredFlowEquiv_def, Equiv.trans_apply, Φ.flowEquiv_apply]

private lemma iteratedBwTimeIntegralFrom_eq_of_strictAnti :
    ∀ (k : ℕ) {f g : (Fin k → ℝ) → ℝ} {a b : ℝ}, a ≤ b →
      (∀ t ∈ bwSimplex k a b, f t = g t) →
      iteratedBwTimeIntegralFrom k a b f = iteratedBwTimeIntegralFrom k a b g
  | 0, _, _, _, _, _, h => by
    rw [iteratedBwTimeIntegralFrom_zero, iteratedBwTimeIntegralFrom_zero]
    exact h Fin.elim0 ⟨fun k ↦ Fin.elim0 k, fun i ↦ Fin.elim0 i⟩
  | m + 1, f, g, a, b, hab, h => by
    rw [iteratedBwTimeIntegralFrom_succ, iteratedBwTimeIntegralFrom_succ,
      intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t₁ ht₁ ↦ ?_
    refine iteratedBwTimeIntegralFrom_eq_of_strictAnti m (f := fun τ ↦ f (Fin.cons t₁ τ))
      (g := fun τ ↦ g (Fin.cons t₁ τ)) ht₁.1.le fun τ hτ ↦ ?_
    exact h (Fin.cons t₁ τ) (mem_bwSimplex_cons_iff.mpr ⟨ht₁, hτ⟩)

private noncomputable def bwWignerResolventTimeSurrogate (Φ : NewtonianPhaseFlow m F)
    (ΔP ΔX γ : ℝ) (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : ℝ) (τ : Fin n → ℝ) : ℝ :=
  γ ^ n * Real.exp (-γ * t) *
    ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
      (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
        fw₀ (scatteredFlowEquiv Φ ΔP ΔX t τ ij z)

private lemma continuous_bwWignerResolventTimeSurrogate {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX γ : ℝ) {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} (hfw₀ : Continuous fw₀)
    (n : ℕ) :
    Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ × (Fin n → ℝ) ↦
      bwWignerResolventTimeSurrogate Φ ΔP ΔX γ fw₀ n q.1 q.2.1 q.2.2) := by
  refine (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_fst.comp continuous_snd)))).mul ?_
  refine continuous_finsetSum (Fintype.piFinset (fun _ : Fin n ↦ stencilPairs)) fun ij _ ↦
    continuous_const.mul ?_
  exact hfw₀.comp (continuous_scatteredFlowEquiv hflow ΔP ΔX n ij)

private lemma bwWignerResolventTimeIntegrand_eq_surrogate {Φ : NewtonianPhaseFlow m F}
    (ΔP ΔX γ : ℝ) (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {t : ℝ} {τ : Fin n → ℝ} (hτ : τ ∈ bwSimplex n 0 t) :
    bwWignerResolventTimeIntegrand Φ ΔP ΔX γ fw₀ n z t τ =
      bwWignerResolventTimeSurrogate Φ ΔP ΔX γ fw₀ n z t τ := by
  rw [bwWignerResolventTimeIntegrand_def, bwWignerResolventTimeSurrogate]
  congr 1
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [bwScatteredTrajectory_zero_eq_scatteredFlowEquiv Φ ΔP ΔX t z hτ.2
    (fun k ↦ (hτ.1 k).1.le) ij]

private lemma bwWignerResolventTerm_eq_surrogate (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ : ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z t =
      iteratedBwTimeIntegral n t
        (fun τ ↦ bwWignerResolventTimeSurrogate Φ ΔP ΔX γ fw₀ n z t τ) := by
  rw [bwWignerResolventTerm_def, iteratedBwTimeIntegral_def, iteratedBwTimeIntegral_def]
  exact iteratedBwTimeIntegralFrom_eq_of_strictAnti n
    (f := fun τ ↦ bwWignerResolventTimeIntegrand Φ ΔP ΔX γ fw₀ n z t τ)
    (g := fun τ ↦ bwWignerResolventTimeSurrogate Φ ΔP ΔX γ fw₀ n z t τ) ht fun τ hτ ↦
    bwWignerResolventTimeIntegrand_eq_surrogate ΔP ΔX γ fw₀ n z hτ

/-- Uniform exponential–factorial bound on `bwWignerResolventTerm`: for `0 ≤ t`, `0 ≤ γ`,
continuous `fw₀` bounded by `|fw₀| ≤ M` (`0 ≤ M`), and jointly continuous `Φ.flow`,
`|f_n(p, x, t)| ≤ (41 * γ * t)^n / n! * e^{-γ t} M`. -/
theorem abs_bwWignerResolventTerm_le (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) {γ t M : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) (hM : 0 ≤ M)
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} (hfw₀ : Continuous fw₀) (hbd : ∀ z, |fw₀ z| ≤ M)
    (n : ℕ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    |bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z t| ≤
      t ^ n / (n.factorial : ℝ) * (γ ^ n * Real.exp (-γ * t) * (41 : ℝ) ^ n * M) := by
  rw [bwWignerResolventTerm_eq_surrogate Φ ΔP ΔX γ fw₀ n z ht]
  have hB : 0 ≤ γ ^ n * Real.exp (-γ * t) * (41 : ℝ) ^ n * M := by positivity
  refine abs_iteratedBwTimeIntegral_le n ht hB ?_ fun τ _ ↦ ?_
  · exact (continuous_bwWignerResolventTimeSurrogate hflow ΔP ΔX γ hfw₀ n).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  · rw [bwWignerResolventTimeSurrogate, abs_mul, abs_of_nonneg (by positivity)]
    have hsum :
        |∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            fw₀ (scatteredFlowEquiv Φ ΔP ΔX t τ ij z)| ≤ (41 : ℝ) ^ n * M := by
      calc
        |∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
            (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
              fw₀ (scatteredFlowEquiv Φ ΔP ΔX t τ ij z)|
          ≤ ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
              |(∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
                fw₀ (scatteredFlowEquiv Φ ΔP ΔX t τ ij z)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
              |∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2| * M := by
            refine Finset.sum_le_sum fun ij _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hbd _) (abs_nonneg _)
        _ = (41 : ℝ) ^ n * M := by
            rw [← Finset.sum_mul, sum_abs_prod_wignerStencilAlpha]
    calc
      γ ^ n * Real.exp (-γ * t) *
          |∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
            (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
              fw₀ (scatteredFlowEquiv Φ ΔP ΔX t τ ij z)|
        ≤ γ ^ n * Real.exp (-γ * t) * ((41 : ℝ) ^ n * M) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = γ ^ n * Real.exp (-γ * t) * (41 : ℝ) ^ n * M := by ring

/-- Pointwise summability of the backward Wigner resolvent series `∑' n, f_n(p, x, t)` for
`0 ≤ t`, `0 ≤ γ`, continuous bounded `fw₀`, and jointly continuous `Φ.flow`. -/
theorem summable_bwWignerResolventTerm (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) {γ t M : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) (hM : 0 ≤ M)
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} (hfw₀ : Continuous fw₀) (hbd : ∀ z, |fw₀ z| ≤ M)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    Summable (fun n ↦ bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z t) := by
  have hpow : Summable (fun n : ℕ ↦ ((41 * γ * t) ^ n / (n.factorial : ℝ)) *
      (Real.exp (-γ * t) * M)) :=
    (Real.summable_pow_div_factorial (41 * γ * t)).mul_right _
  refine Summable.of_norm_bounded hpow fun n ↦ ?_
  rw [Real.norm_eq_abs]
  refine (abs_bwWignerResolventTerm_le Φ hflow ΔP ΔX hγ ht hM hfw₀ hbd n z).trans_eq ?_
  rw [mul_pow, mul_pow]
  ring

/-- Joint parametric continuity of `(p, b) ↦ iteratedBwTimeIntegralFrom n a b (f p)` for any
jointly continuous `f : X × (Fin n → ℝ) → ℝ`. -/
private lemma continuous_parametric_iteratedBwTimeIntegralFrom {X : Type*} [TopologicalSpace X]
    (a : ℝ) :
    ∀ (n : ℕ) {f : X → (Fin n → ℝ) → ℝ}, Continuous (Function.uncurry f) →
      Continuous (fun q : X × ℝ ↦ iteratedBwTimeIntegralFrom n a q.2 (f q.1))
  | 0, f, hf => by
    have heq : (fun q : X × ℝ ↦ iteratedBwTimeIntegralFrom 0 a q.2 (f q.1)) =
        fun q ↦ Function.uncurry f (q.1, Fin.elim0) := funext fun q ↦ rfl
    rw [heq]
    exact hf.comp (continuous_fst.prodMk continuous_const)
  | k + 1, f, hf => by
    let g : X → ℝ → ℝ := fun x t₁ ↦
      iteratedBwTimeIntegralFrom k a t₁ (fun τ ↦ f x (Fin.cons t₁ τ))
    let h : (X × ℝ) → (Fin k → ℝ) → ℝ := fun q τ ↦ f q.1 (Fin.cons q.2 τ)
    have hh : Continuous (Function.uncurry h) := by
      refine hf.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_pi fun j ↦ ?_))
      cases j using Fin.cases with
      | zero => exact continuous_snd.comp continuous_fst
      | succ m => exact (continuous_apply m).comp continuous_snd
    have hg : Continuous (Function.uncurry g) := by
      have hrec := continuous_parametric_iteratedBwTimeIntegralFrom a k hh
      exact hrec.comp ((continuous_fst.prodMk continuous_snd).prodMk continuous_snd)
    simpa [iteratedBwTimeIntegralFrom_succ, g] using
      intervalIntegral.continuous_parametric_primitive_of_continuous (a₀ := a) hg

/-- Continuity of `bwWignerResolventTerm` in `(z, t)` for `0 ≤ t`, continuous `fw₀`, and
jointly continuous `Φ.flow`. -/
theorem continuousOn_bwWignerResolventTerm (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX γ : ℝ) {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} (hfw₀ : Continuous fw₀) (n : ℕ) :
    ContinuousOn (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦
      bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n q.1 q.2) (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
  let g : (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) → (Fin n → ℝ) → ℝ :=
    fun q τ ↦ bwWignerResolventTimeSurrogate Φ ΔP ΔX γ fw₀ n q.1 q.2 τ
  have hg : Continuous (Function.uncurry g) := by
    change Continuous (fun p : (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) × (Fin n → ℝ) ↦
      bwWignerResolventTimeSurrogate Φ ΔP ΔX γ fw₀ n p.1.1 p.1.2 p.2)
    exact (continuous_bwWignerResolventTimeSurrogate hflow ΔP ΔX γ hfw₀ n).comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hcont : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦
      iteratedBwTimeIntegralFrom n 0 q.2 (g q)) :=
    (continuous_parametric_iteratedBwTimeIntegralFrom 0 n hg).comp
      (continuous_id.prodMk continuous_snd)
  refine hcont.continuousOn.congr fun q hq ↦ ?_
  simpa [g, iteratedBwTimeIntegral_def] using
    bwWignerResolventTerm_eq_surrogate Φ ΔP ΔX γ fw₀ n q.1 hq.2

private lemma iteratedBwTimeIntegralFrom_const_mul :
    ∀ (k : ℕ) (a b c : ℝ) (g : (Fin k → ℝ) → ℝ),
      iteratedBwTimeIntegralFrom k a b (fun τ ↦ c * g τ) = c * iteratedBwTimeIntegralFrom k a b g
  | 0, _, _, _, _ => by simp
  | m + 1, a, b, c, g => by
    rw [iteratedBwTimeIntegralFrom_succ, iteratedBwTimeIntegralFrom_succ,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    exact iteratedBwTimeIntegralFrom_const_mul m a u c (fun τ ↦ g (Fin.cons u τ))

private lemma iteratedBwTimeIntegralFrom_finset_sum {ι : Type*} :
    ∀ (k : ℕ) (a b : ℝ) (s : Finset ι) (g : ι → (Fin k → ℝ) → ℝ),
      (∀ i ∈ s, Continuous (g i)) →
      iteratedBwTimeIntegralFrom k a b (fun τ ↦ ∑ i ∈ s, g i τ) =
        ∑ i ∈ s, iteratedBwTimeIntegralFrom k a b (g i)
  | 0, _, _, _, _, _ => by simp
  | m + 1, a, b, s, g, hg_cont => by
    rw [iteratedBwTimeIntegralFrom_succ]
    have hcongr : ∀ u ∈ uIcc a b,
        iteratedBwTimeIntegralFrom m a u (fun τ ↦ ∑ i ∈ s, g i (Fin.cons u τ)) =
          ∑ i ∈ s, iteratedBwTimeIntegralFrom m a u (fun τ ↦ g i (Fin.cons u τ)) := fun u _ ↦
      iteratedBwTimeIntegralFrom_finset_sum m a u s (fun i τ ↦ g i (Fin.cons u τ)) fun i hi ↦
        (hg_cont i hi).comp (continuous_pi fun j ↦ by
          cases j using Fin.cases with
          | zero => exact continuous_const
          | succ l => exact continuous_apply l)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_finsetSum]
    · simp_rw [iteratedBwTimeIntegralFrom_succ]
    · intro i hi
      let h : ℝ → (Fin m → ℝ) → ℝ := fun u τ ↦ g i (Fin.cons u τ)
      have hh : Continuous (Function.uncurry h) := by
        refine (hg_cont i hi).comp (continuous_pi fun j ↦ ?_)
        cases j using Fin.cases with
        | zero => exact continuous_fst
        | succ l => exact (continuous_apply l).comp continuous_snd
      have hcont : Continuous (fun u : ℝ ↦ iteratedBwTimeIntegralFrom m a u (h u)) :=
        (continuous_parametric_iteratedBwTimeIntegralFrom a m hh).comp
          (continuous_id.prodMk continuous_id)
      exact hcont.intervalIntegrable a b

private lemma finCons_stencil_sum {n : ℕ} (g : (Fin (n + 1) → (Fin 2 → ℤ) × (Fin 2 → ℤ)) → ℝ) :
    (∑ ij ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ stencilPairs), g ij) =
      ∑ ij₁ ∈ stencilPairs, ∑ ij' ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        g (Fin.cons ij₁ ij') := by
  let S_n := Fintype.piFinset (fun _ : Fin n ↦ stencilPairs)
  let e : ((Fin 2 → ℤ) × (Fin 2 → ℤ)) × (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) ≃
      (Fin (n + 1) → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
    (Fin.consEquiv (fun _ : Fin (n + 1) ↦ (Fin 2 → ℤ) × (Fin 2 → ℤ)))
  have hmap : Fintype.piFinset (fun _ : Fin (n + 1) ↦ stencilPairs) =
      (stencilPairs ×ˢ S_n).map e.toEmbedding := by
    ext ij
    simp only [Finset.mem_map, Finset.mem_product, Equiv.coe_toEmbedding, Fintype.mem_piFinset,
      S_n]
    constructor
    · intro h
      refine ⟨(ij 0, Fin.tail ij), ⟨h 0, fun k ↦ h k.succ⟩, ?_⟩
      funext k
      cases k using Fin.cases with
      | zero => rfl
      | succ j => rfl
    · rintro ⟨⟨ij₁, ij'⟩, ⟨h₁, h'⟩, rfl⟩ k
      cases k using Fin.cases with
      | zero => exact h₁
      | succ j => exact h' j
  rw [hmap, Finset.sum_map, Finset.sum_product]
  rfl

/-- Appendix C one-step recursion (`\label{prooff_w}`, lines 1074–1101): for all `n`, `0 ≤ t`,
continuous `fw₀`, and jointly continuous `Φ.flow`, `f_{n+1}(z, t) = ∫ t' in 0..t,
γ e^{-γ (t - t')} ∑_{(i, j)} α_{i, j} f_n(shift(bwFlow(t', z, t)), t')`. -/
theorem bwWignerResolventTerm_succ_eq_integral (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX γ : ℝ) {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} (hfw₀ : Continuous fw₀)
    (n : ℕ) (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    bwWignerResolventTerm Φ ΔP ΔX γ fw₀ (n + 1) z t =
      ∫ t₁ in (0 : ℝ)..t,
        γ * Real.exp (-γ * (t - t₁)) *
          ∑ ij₁ ∈ stencilPairs,
            wignerStencilAlpha ij₁.1 ij₁.2 *
              bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n
                (phaseShift1D ΔP (bwFlow Φ t₁ z.1 z.2 t).1 ij₁.1,
                 phaseShift1D ΔX (bwFlow Φ t₁ z.1 z.2 t).2 ij₁.2) t₁ := by
  rw [bwWignerResolventTerm_def, iteratedBwTimeIntegral_succ, intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t₁ ht₁ ↦ ?_
  let z₁ : (Fin 2 → ℤ) × (Fin 2 → ℤ) → (Fin 2 → ℝ) × (Fin 2 → ℝ) := fun ij₁ ↦
    (phaseShift1D ΔP (bwFlow Φ t₁ z.1 z.2 t).1 ij₁.1,
     phaseShift1D ΔX (bwFlow Φ t₁ z.1 z.2 t).2 ij₁.2)
  have hfactor :
      iteratedBwTimeIntegral n t₁
          (fun τ ↦ bwWignerResolventTimeIntegrand Φ ΔP ΔX γ fw₀ (n + 1) z t (Fin.cons t₁ τ)) =
        iteratedBwTimeIntegral n t₁
          (fun τ ↦ γ * Real.exp (-γ * (t - t₁)) *
            ∑ ij₁ ∈ stencilPairs, wignerStencilAlpha ij₁.1 ij₁.2 *
              bwWignerResolventTimeSurrogate Φ ΔP ΔX γ fw₀ n (z₁ ij₁) t₁ τ) := by
    rw [iteratedBwTimeIntegral_def, iteratedBwTimeIntegral_def]
    refine iteratedBwTimeIntegralFrom_eq_of_strictAnti n
      (f := fun τ ↦ bwWignerResolventTimeIntegrand Φ ΔP ΔX γ fw₀ (n + 1) z t (Fin.cons t₁ τ))
      (g := fun τ ↦ γ * Real.exp (-γ * (t - t₁)) *
        ∑ ij₁ ∈ stencilPairs, wignerStencilAlpha ij₁.1 ij₁.2 *
          bwWignerResolventTimeSurrogate Φ ΔP ΔX γ fw₀ n (z₁ ij₁) t₁ τ)
      ht₁.1.le fun τ hτ ↦ ?_
    rw [bwWignerResolventTimeIntegrand_def, finCons_stencil_sum]
    have htr : ∀ ij₁ : (Fin 2 → ℤ) × (Fin 2 → ℤ),
        ∀ ij' : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ),
          bwScatteredTrajectory Φ ΔP ΔX t z (Fin.cons t₁ τ) (Fin.cons ij₁ ij') 0 =
            bwScatteredTrajectory Φ ΔP ΔX t₁ (z₁ ij₁) τ ij' 0 := fun ij₁ ij' ↦
      bwScatteredTrajectory_cons_eq Φ ΔP ΔX t z t₁ τ ij₁ ij' ht₁.1.le fun k ↦ (hτ.1 k).2.le
    have hexp : γ ^ (n + 1) * Real.exp (-γ * t) =
        γ * Real.exp (-γ * (t - t₁)) * (γ ^ n * Real.exp (-γ * t₁)) := by
      rw [pow_succ, show -γ * t = -γ * (t - t₁) + -γ * t₁ by ring, Real.exp_add]; ring
    simp_rw [htr, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [hexp, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsur : bwWignerResolventTimeIntegrand Φ ΔP ΔX γ fw₀ n (z₁ x) t₁ τ =
        bwWignerResolventTimeSurrogate Φ ΔP ΔX γ fw₀ n (z₁ x) t₁ τ :=
      bwWignerResolventTimeIntegrand_eq_surrogate ΔP ΔX γ fw₀ n (z₁ x) hτ
    rw [← hsur, bwWignerResolventTimeIntegrand_def, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [hfactor, iteratedBwTimeIntegral_def, iteratedBwTimeIntegralFrom_const_mul]
  congr 1
  have hcont_term : ∀ ij₁ ∈ stencilPairs, Continuous (fun τ : Fin n → ℝ ↦
      wignerStencilAlpha ij₁.1 ij₁.2 *
        bwWignerResolventTimeSurrogate Φ ΔP ΔX γ fw₀ n (z₁ ij₁) t₁ τ) := fun ij₁ _ ↦
    continuous_const.mul ((continuous_bwWignerResolventTimeSurrogate hflow ΔP ΔX γ hfw₀ n).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  rw [iteratedBwTimeIntegralFrom_finset_sum n 0 t₁ stencilPairs _ hcont_term]
  refine Finset.sum_congr rfl fun ij₁ _ ↦ ?_
  rw [iteratedBwTimeIntegralFrom_const_mul, ← iteratedBwTimeIntegral_def,
    bwWignerResolventTerm_eq_surrogate Φ ΔP ΔX γ fw₀ n (z₁ ij₁) ht₁.1.le]

/-- **Appendix C Series Solution Theorem** (`\label{prooff_w}`, Eq. (15) `\label{eq:fn}`):
for `0 ≤ t`, `0 ≤ γ`, jointly continuous `Φ.flow`, and continuous bounded `fw₀`, the full
simplex-integrated resolvent series `fw(z, t) := ∑' n, bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z t`
satisfies the damped stencil integral equation. -/
theorem tsum_bwWignerResolventTerm_solves_fredholm (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} (hfw₀ : Continuous fw₀) (hbd : ∀ z, |fw₀ z| ≤ M)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    (∑' n : ℕ, bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z t) =
      Real.exp (-γ * t) * fw₀ (bwFlow Φ 0 z.1 z.2 t) +
        ∫ t₁ in (0 : ℝ)..t,
          γ * Real.exp (-γ * (t - t₁)) *
            ∑ ij₁ ∈ stencilPairs,
              wignerStencilAlpha ij₁.1 ij₁.2 *
                ∑' n : ℕ, bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n
                  (phaseShift1D ΔP (bwFlow Φ t₁ z.1 z.2 t).1 ij₁.1,
                   phaseShift1D ΔX (bwFlow Φ t₁ z.1 z.2 t).2 ij₁.2) t₁ := by
  have hsum_z := summable_bwWignerResolventTerm Φ hflow ΔP ΔX hγ ht hM hfw₀ hbd z
  rw [hsum_z.tsum_eq_zero_add, bwWignerResolventTerm_zero]
  congr 1
  let F_term : ℕ → ℝ → ℝ := fun n t₁ ↦
    γ * Real.exp (-γ * (t - t₁)) *
      ∑ ij₁ ∈ stencilPairs,
        wignerStencilAlpha ij₁.1 ij₁.2 *
          bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n
            (phaseShift1D ΔP (bwFlow Φ t₁ z.1 z.2 t).1 ij₁.1,
             phaseShift1D ΔX (bwFlow Φ t₁ z.1 z.2 t).2 ij₁.2) t₁
  have hstep : ∀ n, bwWignerResolventTerm Φ ΔP ΔX γ fw₀ (n + 1) z t =
      ∫ t₁ in (0 : ℝ)..t, F_term n t₁ := fun n ↦
    bwWignerResolventTerm_succ_eq_integral Φ hflow ΔP ΔX γ hfw₀ n z ht
  simp_rw [hstep]
  have hbw : Continuous (fun t₁ : ℝ ↦ Φ.flow t₁ t z) :=
    hflow.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hshift_cont : ∀ ij₁ : (Fin 2 → ℤ) × (Fin 2 → ℤ),
      Continuous (fun t₁ : ℝ ↦
        (phaseShift1D ΔP (bwFlow Φ t₁ z.1 z.2 t).1 ij₁.1,
         phaseShift1D ΔX (bwFlow Φ t₁ z.1 z.2 t).2 ij₁.2)) := fun ij₁ ↦ by
    simp_rw [bwFlow_def]
    refine Continuous.prodMk (continuous_pi fun a ↦ ?_) (continuous_pi fun a ↦ ?_)
    · have ha : Continuous (fun t₁ : ℝ ↦ (Φ.flow t₁ t z).1 a) :=
        (continuous_apply a).comp (continuous_fst.comp hbw)
      simp only [phaseShift1D_apply]
      change Continuous (fun t₁ ↦ (Φ.flow t₁ t z).1 a + (ij₁.1 a : ℝ) * ΔP)
      exact continuous_add.comp (ha.prodMk continuous_const)
    · have ha : Continuous (fun t₁ : ℝ ↦ (Φ.flow t₁ t z).2 a) :=
        (continuous_apply a).comp (continuous_snd.comp hbw)
      simp only [phaseShift1D_apply]
      change Continuous (fun t₁ ↦ (Φ.flow t₁ t z).2 a + (ij₁.2 a : ℝ) * ΔX)
      exact continuous_add.comp (ha.prodMk continuous_const)
  have hterm_cont : ∀ n : ℕ, ∀ ij₁ : (Fin 2 → ℤ) × (Fin 2 → ℤ), ContinuousOn (fun t₁ : ℝ ↦
      bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n
        (phaseShift1D ΔP (bwFlow Φ t₁ z.1 z.2 t).1 ij₁.1,
         phaseShift1D ΔX (bwFlow Φ t₁ z.1 z.2 t).2 ij₁.2) t₁) (Set.Icc 0 t) := fun n ij₁ ↦ by
    refine (continuousOn_bwWignerResolventTerm Φ hflow ΔP ΔX γ hfw₀ n).comp
      ((hshift_cont ij₁).prodMk continuous_id).continuousOn ?_
    intro t₁ ht₁
    exact ⟨Set.mem_univ _, ht₁.1⟩
  have hF_int : ∀ n : ℕ, IntegrableOn (F_term n) (Set.Ioc 0 t) volume := by
    intro n
    have hF_contOn : ContinuousOn (F_term n) (Set.Icc 0 t) := by
      refine ((continuous_const.mul (Real.continuous_exp.comp
        (by fun_prop : Continuous fun t₁ ↦ -γ * (t - t₁)))).continuousOn).mul ?_
      refine continuousOn_finsetSum stencilPairs fun ij₁ _ ↦
        continuousOn_const.mul (hterm_cont n ij₁)
    exact (hF_contOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hF_bound : ∀ n : ℕ, ∀ t₁ ∈ Set.Ioc 0 t,
      ‖F_term n t₁‖ ≤ γ * (41 : ℝ) * (((41 * γ * t) ^ n / (n.factorial : ℝ)) * M) := by
    intro n t₁ ht₁
    rw [Real.norm_eq_abs]
    dsimp only [F_term]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hsum_le :
        |∑ ij₁ ∈ stencilPairs,
            wignerStencilAlpha ij₁.1 ij₁.2 *
              bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n
                (phaseShift1D ΔP (bwFlow Φ t₁ z.1 z.2 t).1 ij₁.1,
                 phaseShift1D ΔX (bwFlow Φ t₁ z.1 z.2 t).2 ij₁.2) t₁| ≤
          (41 : ℝ) * (t₁ ^ n / (n.factorial : ℝ) *
            (γ ^ n * Real.exp (-γ * t₁) * (41 : ℝ) ^ n * M)) := by
      calc
        |∑ ij₁ ∈ stencilPairs,
            wignerStencilAlpha ij₁.1 ij₁.2 *
              bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n
                (phaseShift1D ΔP (bwFlow Φ t₁ z.1 z.2 t).1 ij₁.1,
                 phaseShift1D ΔX (bwFlow Φ t₁ z.1 z.2 t).2 ij₁.2) t₁|
          ≤ ∑ ij₁ ∈ stencilPairs,
              |wignerStencilAlpha ij₁.1 ij₁.2 *
                bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n
                  (phaseShift1D ΔP (bwFlow Φ t₁ z.1 z.2 t).1 ij₁.1,
                   phaseShift1D ΔX (bwFlow Φ t₁ z.1 z.2 t).2 ij₁.2) t₁| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ij₁ ∈ stencilPairs,
              |wignerStencilAlpha ij₁.1 ij₁.2| *
                (t₁ ^ n / (n.factorial : ℝ) *
                  (γ ^ n * Real.exp (-γ * t₁) * (41 : ℝ) ^ n * M)) := by
            refine Finset.sum_le_sum fun ij₁ _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (abs_bwWignerResolventTerm_le Φ hflow ΔP ΔX hγ ht₁.1.le hM hfw₀ hbd n _)
              (abs_nonneg _)
        _ = (41 : ℝ) * (t₁ ^ n / (n.factorial : ℝ) *
              (γ ^ n * Real.exp (-γ * t₁) * (41 : ℝ) ^ n * M)) := by
            rw [← Finset.sum_mul, sum_abs_wignerStencilAlpha]
    have hexp_eq :
        γ * Real.exp (-γ * (t - t₁)) *
            ((41 : ℝ) * (t₁ ^ n / (n.factorial : ℝ) *
              (γ ^ n * Real.exp (-γ * t₁) * (41 : ℝ) ^ n * M))) =
          γ * (41 : ℝ) * (((41 * γ * t₁) ^ n / (n.factorial : ℝ)) *
            (Real.exp (-γ * t) * M)) := by
      have hexp : Real.exp (-γ * (t - t₁)) * Real.exp (-γ * t₁) = Real.exp (-γ * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        γ * Real.exp (-γ * (t - t₁)) *
            ((41 : ℝ) * (t₁ ^ n / (n.factorial : ℝ) *
              (γ ^ n * Real.exp (-γ * t₁) * (41 : ℝ) ^ n * M)))
          = γ * (41 : ℝ) * (Real.exp (-γ * (t - t₁)) * Real.exp (-γ * t₁)) *
              ((41 : ℝ) ^ n * γ ^ n * t₁ ^ n / (n.factorial : ℝ) * M) := by ring
        _ = γ * (41 : ℝ) * (((41 * γ * t₁) ^ n / (n.factorial : ℝ)) *
              (Real.exp (-γ * t) * M)) := by rw [hexp, mul_pow, mul_pow]; ring
    have hexp_le : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hpow_le : (41 * γ * t₁) ^ n ≤ (41 * γ * t) ^ n :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by positivity) hγ) ht₁.1.le)
        (mul_le_mul_of_nonneg_left ht₁.2 (mul_nonneg (by positivity) hγ)) n
    calc
      γ * Real.exp (-γ * (t - t₁)) *
          |∑ ij₁ ∈ stencilPairs,
              wignerStencilAlpha ij₁.1 ij₁.2 *
                bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n
                  (phaseShift1D ΔP (bwFlow Φ t₁ z.1 z.2 t).1 ij₁.1,
                   phaseShift1D ΔX (bwFlow Φ t₁ z.1 z.2 t).2 ij₁.2) t₁|
        ≤ γ * Real.exp (-γ * (t - t₁)) *
            ((41 : ℝ) * (t₁ ^ n / (n.factorial : ℝ) *
              (γ ^ n * Real.exp (-γ * t₁) * (41 : ℝ) ^ n * M))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = γ * (41 : ℝ) * (((41 * γ * t₁) ^ n / (n.factorial : ℝ)) *
            (Real.exp (-γ * t) * M)) := hexp_eq
      _ ≤ γ * (41 : ℝ) * (((41 * γ * t) ^ n / (n.factorial : ℝ)) * (1 * M)) := by
          gcongr
      _ = γ * (41 : ℝ) * (((41 * γ * t) ^ n / (n.factorial : ℝ)) * M) := by rw [one_mul]
  have hnorm_sum : Summable (fun n : ℕ ↦ ∫ t₁ in Set.Ioc 0 t, ‖F_term n t₁‖) := by
    let C := γ * (41 : ℝ) * M
    have hpow : Summable (fun n : ℕ ↦ ((41 * γ * t) ^ n / (n.factorial : ℝ)) * (C * t)) :=
      (Real.summable_pow_div_factorial (41 * γ * t)).mul_right _
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hpow
    have hconst_int : IntegrableOn (fun _ : ℝ ↦
        γ * (41 : ℝ) * (((41 * γ * t) ^ n / (n.factorial : ℝ)) * M)) (Set.Ioc 0 t) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    calc
      ∫ t₁ in Set.Ioc 0 t, ‖F_term n t₁‖
        ≤ ∫ _ in Set.Ioc 0 t,
            γ * (41 : ℝ) * (((41 * γ * t) ^ n / (n.factorial : ℝ)) * M) :=
          setIntegral_mono_on (hF_int n).norm hconst_int measurableSet_Ioc (hF_bound n)
      _ = ((41 * γ * t) ^ n / (n.factorial : ℝ)) * (C * t) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht, sub_zero]
          simp only [C]; ring
  simp_rw [intervalIntegral.integral_of_le ht]
  rw [integral_tsum_of_summable_integral_norm hF_int hnorm_sum]
  refine setIntegral_congr_fun measurableSet_Ioc fun t₁ ht₁ ↦ ?_
  have hsum_shift : ∀ ij₁ : (Fin 2 → ℤ) × (Fin 2 → ℤ),
      Summable (fun n : ℕ ↦ bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n
        (phaseShift1D ΔP (bwFlow Φ t₁ z.1 z.2 t).1 ij₁.1,
         phaseShift1D ΔX (bwFlow Φ t₁ z.1 z.2 t).2 ij₁.2) t₁) := fun ij₁ ↦
    summable_bwWignerResolventTerm Φ hflow ΔP ΔX hγ ht₁.1.le hM hfw₀ hbd _
  have hterm_eq : ∀ n : ℕ, F_term n t₁ =
      ∑ ij₁ ∈ stencilPairs,
        (γ * Real.exp (-γ * (t - t₁)) * wignerStencilAlpha ij₁.1 ij₁.2) *
          bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n
            (phaseShift1D ΔP (bwFlow Φ t₁ z.1 z.2 t).1 ij₁.1,
             phaseShift1D ΔX (bwFlow Φ t₁ z.1 z.2 t).2 ij₁.2) t₁ := fun n ↦ by
    dsimp only [F_term]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij₁ _ ↦ by ring
  simp_rw [hterm_eq, Summable.tsum_finsetSum fun ij₁ _ ↦ (hsum_shift ij₁).mul_left _,
    tsum_mul_left]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij₁ _ ↦ by ring

end WignerResolventSeries

end Papers.arxiv_2310_08376
