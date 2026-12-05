module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Remy, Maria Suwińska, "On Gevrey
   regularity of solutions for inhomogeneous nonlinear moment partial differential equations",
   arXiv:2309.01702, https://arxiv.org/abs/2309.01702. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2309_01702.FussCatalan
public import Papers.arxiv_2309_01702.GevreySeries
public import Papers.arxiv_2309_01702.MomentDeriv
public import Papers.arxiv_2309_01702.MomentFunctions
public import Papers.arxiv_2309_01702.NagumoNorms
public import Papers.arxiv_2309_01702.NewtonPolygon
public import Papers.arxiv_2309_01702.Polydisc
public import Papers.arxiv_2309_01702.SpacetimeDeriv

import PaperLib.Analysis.SpecialFunctions.ShiftedGammaRatio
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Data.Fintype.BigOperators
import Papers.arxiv_2309_01702.NagumoDeriv
import Papers.arxiv_2309_01702.RegularMoments

/-!
# Upper Gevrey Regularity Bound: Forward Direction and Steps 1–2 (`σ ≥ σ_c`)

This module formalizes the forward implication `u ∈ 𝒪(D_ρ)[[t]]_σ → f ∈ 𝒪(D_ρ)[[t]]_σ` and
Section 6.1 Steps 1–2 (modified Nagumo norm recurrence `\label{eq:MNNuj}`) of Remy–Suwińska
(`arXiv:2309.01702`, `nonlinear_moment_PDE_V11.tex`, lines 1002–1151). Step 3 (majorant series),
Step 4, Theorem 5.7, and Corollary 5.8 are completed in `MainTheorem.lean`.

## Main declarations

* `isGevreyOrder_X_pow`, `isGevreyOrder_pdePolyOp`, `isGevreyOrder_rhs_of_solution`: forward
  implication `u ∈ 𝒪(D_ρ)[[t]]_σ → f ∈ 𝒪(D_ρ)[[t]]_σ` for any `σ ≥ 0` (`L1007–1008`).
* `maxTotalOrder`, `maxTermVal`, `varsigma`, `alphaSigma`, `alphaPrimeSigma`: Section 6.1 Nagumo
  multi-index parameters (`L1026–1047`), with the `+ maxTotalOrder eq` shift repairing the
  `h + i_ℓ = 0` boundary case.
* `stepTwo_recurrence_ineq`: combined Steps 1–2 modified Nagumo norm recurrence (`L1016–1150`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2309_01702

/-! ### Forward Implication (`L1007–1008`) -/

section EasyDirection

/-- Any monomial `PowerSeries.X ^ v` is `σ`-Gevrey for every `σ ≥ 0`. -/
theorem isGevreyOrder_X_pow {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d)
    {σ : ℝ} (hσ : 0 ≤ σ) (v : ℕ) :
    IsGevreyOrder σ ((PowerSeries.X : PowerSeries (HolomorphicPolydisc ρ)) ^ v) := by
  let r : ℝ := minRadius ρ / 2
  have hr_pos : 0 < r := half_pos (minRadius_pos hρ)
  have hr_min : r < minRadius ρ := half_lt_self (minRadius_pos hρ)
  have hGv : 0 < Real.Gamma (1 + σ * (v : ℝ)) :=
    Real.Gamma_pos_of_pos (by linarith [mul_nonneg hσ (Nat.cast_nonneg v)])
  rw [isGevreyOrder_def]
  refine ⟨hσ, r, hr_pos, hr_min, (Real.Gamma (1 + σ * (v : ℝ)))⁻¹, inv_pos.mpr hGv,
    1, zero_lt_one, fun j x hx ↦ ?_⟩
  have hGj : 0 < Real.Gamma (1 + σ * (j : ℝ)) :=
    Real.Gamma_pos_of_pos (by linarith [mul_nonneg hσ (Nat.cast_nonneg j)])
  rw [PowerSeries.coeff_X_pow]
  split_ifs with hj
  · subst hj
    rw [HolomorphicOn.extend_one (uniformPolydisc_le_polydisc hr_min.le hx), norm_one, one_pow,
      mul_one, inv_mul_cancel₀ hGv.ne']
  · rw [HolomorphicOn.extend_zero, norm_zero]
    positivity

/-- Membership of `PowerSeries.X ^ v` in `gevreySubalgebra hρ σ hσ`. -/
theorem X_pow_mem_gevreySubalgebra {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d)
    {σ : ℝ} (hσ : 0 ≤ σ) (v : ℕ) :
    ((PowerSeries.X : PowerSeries (HolomorphicPolydisc ρ)) ^ v) ∈ gevreySubalgebra hρ σ hσ :=
  (mem_gevreySubalgebra_iff hρ σ hσ _).mpr (isGevreyOrder_X_pow hρ hσ v)

/-- If `u` is `σ`-Gevrey, then `pdePolyOp eq u` is `σ`-Gevrey (`L1007–1008`). -/
theorem isGevreyOrder_pdePolyOp {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    {σ : ℝ} {u : PowerSeries (HolomorphicPolydisc eq.ρ)} (hu : IsGevreyOrder σ u) :
    IsGevreyOrder σ (pdePolyOp eq u) := by
  have hσ : 0 ≤ σ := isGevreyOrder_nonneg hu
  let A := gevreySubalgebra eq.hρ σ hσ
  have huA : u ∈ A := (mem_gevreySubalgebra_iff eq.hρ σ hσ u).mpr hu
  have hterm : ∀ k : Fin eq.numTerms, pdePolyTermVal eq (eq.terms k) u ∈ A := fun k ↦ by
    rw [pdePolyTermVal_def]
    refine A.mul_mem (A.mul_mem (X_pow_mem_gevreySubalgebra eq.hρ hσ (eq.terms k).v) ?_) ?_
    · exact (mem_gevreySubalgebra_iff eq.hρ σ hσ _).mpr
        ((isGevreyOrder_zero_of_analytic eq.hρ₀ eq.hρ (eq.terms k).coeff).mono hσ)
    · refine A.prod_mem fun ℓ _ ↦ A.pow_mem ?_ _
      exact iterate_momentDerivT_powerSeriesMomentDerivMulti_mem_gevreySubalgebra
        eq.hm₀.isMoment eq.hm eq.hρ _ _ hσ huA
  rw [← mem_gevreySubalgebra_iff eq.hρ σ hσ, pdePolyOp_def]
  exact A.sum_mem fun k _ ↦ hterm k

/-- **Theorem 5.7(1), easy direction (`L1007–1008`)**: if `u` is a `σ`-Gevrey formal solution of
`(EQ1)` with right-hand side `f`, then `f` is `σ`-Gevrey (for any `σ ≥ 0`). -/
theorem isGevreyOrder_rhs_of_solution {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    {φ : Fin eq.κ → HolomorphicPolydisc eq.ρ} {f u : PowerSeries (HolomorphicPolydisc eq.ρ)}
    (hsol : IsFormalSolution eq φ f u) {σ : ℝ} (hu : IsGevreyOrder σ u) :
    IsGevreyOrder σ f := by
  rw [← ((isFormalSolution_def eq φ f u).mp hsol).1]
  exact (hu.iterate_momentDerivT eq.hm₀.isMoment eq.κ).sub (isGevreyOrder_pdePolyOp eq hu)

end EasyDirection

section Section61Setup

/-- Maximal nonlinearity degree `r̃ = max_k termTotalOrder (eq.terms k)` (`L1182`). -/
def maxTotalOrder {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) : ℕ :=
  Finset.univ.sup' ⟨⟨0, eq.hnumTerms⟩, Finset.mem_univ _⟩ fun k ↦ termTotalOrder (eq.terms k)

/-- Definitional unfolding of `maxTotalOrder`. -/
theorem maxTotalOrder_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) :
    maxTotalOrder eq = Finset.univ.sup' ⟨⟨0, eq.hnumTerms⟩, Finset.mem_univ _⟩
      fun k ↦ termTotalOrder (eq.terms k) := by rw [maxTotalOrder]

/-- Upper bound `termTotalOrder (eq.terms k) ≤ maxTotalOrder eq`. -/
theorem termTotalOrder_le_maxTotalOrder {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (k : Fin eq.numTerms) : termTotalOrder (eq.terms k) ≤ maxTotalOrder eq := by
  rw [maxTotalOrder_def]
  exact Finset.le_sup' (fun j ↦ termTotalOrder (eq.terms j)) (Finset.mem_univ k)

/-- Strict positivity `1 ≤ maxTotalOrder eq`. -/
theorem one_le_maxTotalOrder {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) :
    1 ≤ maxTotalOrder eq :=
  (termTotalOrder_pos (eq.terms ⟨0, eq.hnumTerms⟩)).trans_le
    (termTotalOrder_le_maxTotalOrder eq ⟨0, eq.hnumTerms⟩)

/-- Maximal valuation `max_k (eq.terms k).v` (`L1026`). -/
def maxTermVal {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) : ℕ :=
  Finset.univ.sup' ⟨⟨0, eq.hnumTerms⟩, Finset.mem_univ _⟩ fun k ↦ (eq.terms k).v

/-- Definitional unfolding of `maxTermVal`. -/
theorem maxTermVal_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) :
    maxTermVal eq =
      Finset.univ.sup' ⟨⟨0, eq.hnumTerms⟩, Finset.mem_univ _⟩ fun k ↦ (eq.terms k).v := by
  rw [maxTermVal]

/-- Upper bound `(eq.terms k).v ≤ maxTermVal eq`. -/
theorem term_v_le_maxTermVal {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (k : Fin eq.numTerms) : (eq.terms k).v ≤ maxTermVal eq := by
  rw [maxTermVal_def]; exact Finset.le_sup' (fun j ↦ (eq.terms j).v) (Finset.mem_univ k)

/-- Auxiliary shift `ς` (`L1027`), enlarged by `+ maxTotalOrder eq` to accommodate `h_a = 0`. -/
noncomputable def varsigma {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (σ : ℝ) : ℝ :=
  max ((1 - (σ + eq.s₀) * ((eq.κ : ℝ) + (maxTermVal eq : ℝ))) / (σ + eq.s₀))
    (Finset.univ.sup' ⟨⟨0, eq.hnumTerms⟩, Finset.mem_univ _⟩ fun k ↦
      (1 + (maxTotalOrder eq : ℝ)) / ((σ + eq.s₀) * ((eq.κ : ℝ) + termY (eq.terms k))))

/-- Definitional unfolding of `varsigma`. -/
theorem varsigma_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (σ : ℝ) :
    varsigma eq σ =
      max ((1 - (σ + eq.s₀) * ((eq.κ : ℝ) + (maxTermVal eq : ℝ))) / (σ + eq.s₀))
        (Finset.univ.sup' ⟨⟨0, eq.hnumTerms⟩, Finset.mem_univ _⟩ fun k ↦
          (1 + (maxTotalOrder eq : ℝ)) /
            ((σ + eq.s₀) * ((eq.κ : ℝ) + termY (eq.terms k)))) := by rw [varsigma]

/-- Strict positivity `0 < varsigma eq σ` under `SatisfiesAss1 eq` and `0 ≤ σ` (`L1028`). -/
theorem varsigma_pos {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hAss1 : SatisfiesAss1 eq) {σ : ℝ} (hσ : 0 ≤ σ) : 0 < varsigma eq σ := by
  let k₀ : Fin eq.numTerms := ⟨0, eq.hnumTerms⟩
  have hden : 0 < (σ + eq.s₀) * ((eq.κ : ℝ) + termY (eq.terms k₀)) :=
    mul_pos (by linarith [eq.hs₀]) (hAss1.add_termY_pos k₀)
  have hsup : (1 + (maxTotalOrder eq : ℝ)) / ((σ + eq.s₀) * ((eq.κ : ℝ) + termY (eq.terms k₀))) ≤
      varsigma eq σ := by
    rw [varsigma_def]
    exact (Finset.le_sup' (fun k ↦ (1 + (maxTotalOrder eq : ℝ)) /
      ((σ + eq.s₀) * ((eq.κ : ℝ) + termY (eq.terms k)))) (Finset.mem_univ k₀)).trans
        (le_max_right _ _)
  exact (div_pos (by positivity) hden).trans_le hsup

/-- Constant Nagumo multi-index `α_σ` with coordinates `(σ + s₀)(κ + ς + max v_k)` (`L1026`). -/
noncomputable def alphaSigma {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (σ : ℝ) :
    Fin N → ℝ :=
  fun _ ↦ (σ + eq.s₀) * ((eq.κ : ℝ) + (varsigma eq σ + (maxTermVal eq : ℝ)))

/-- Definitional unfolding of `alphaSigma`. -/
theorem alphaSigma_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (σ : ℝ) (d : Fin N) :
    alphaSigma eq σ d =
      (σ + eq.s₀) * ((eq.κ : ℝ) + (varsigma eq σ + (maxTermVal eq : ℝ))) := by rw [alphaSigma]

/-- Every coordinate of `alphaSigma eq σ` satisfies `1 ≤ alphaSigma eq σ d` (`L1028`). -/
theorem one_le_alphaSigma {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N} {σ : ℝ}
    (hσ : 0 ≤ σ) (d : Fin N) : 1 ≤ alphaSigma eq σ d := by
  have hς : (1 - (σ + eq.s₀) * ((eq.κ : ℝ) + (maxTermVal eq : ℝ))) / (σ + eq.s₀) ≤
      varsigma eq σ := by rw [varsigma_def]; exact le_max_left _ _
  have hmul := (div_le_iff₀ (by linarith [eq.hs₀] : 0 < σ + eq.s₀)).mp hς
  rw [alphaSigma_def]; nlinarith

/-- Remainder Nagumo index `α'_σ(k, j₀)` (`L1039`). -/
noncomputable def alphaPrimeSigma {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (σ : ℝ)
    (k : Fin eq.numTerms) (j₀ : ℕ) : Fin N → ℝ :=
  fun d ↦ ((j₀ : ℝ) + (eq.κ : ℝ) + termY (eq.terms k)) * alphaSigma eq σ d -
    ∑ ℓ : Fin (eq.terms k).n, ((eq.terms k).r ℓ : ℝ) * ((eq.terms k).q ℓ d : ℝ)

/-- Definitional unfolding of `alphaPrimeSigma`. -/
theorem alphaPrimeSigma_def {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) (σ : ℝ)
    (k : Fin eq.numTerms) (j₀ : ℕ) (d : Fin N) :
    alphaPrimeSigma eq σ k j₀ d =
      ((j₀ : ℝ) + (eq.κ : ℝ) + termY (eq.terms k)) * alphaSigma eq σ d -
        ∑ ℓ : Fin (eq.terms k).n, ((eq.terms k).r ℓ : ℝ) * ((eq.terms k).q ℓ d : ℝ) := by
  rw [alphaPrimeSigma]

/-- Key shift lower bound (`L1044–1047`): for any `c ≤ termTotalOrder (eq.terms k)`,
`1 + c ≤ alphaPrimeSigma eq σ k j₀ d - j₀ * alphaSigma eq σ d`. -/
theorem alphaPrimeSigma_sub_ge {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hAss1 : SatisfiesAss1 eq) {σ : ℝ} (hσc : criticalValue eq ≤ σ)
    (k : Fin eq.numTerms) (j₀ : ℕ) {c : ℕ} (hc : c ≤ termTotalOrder (eq.terms k))
    (d : Fin N) :
    1 + (c : ℝ) ≤ alphaPrimeSigma eq σ k j₀ d - (j₀ : ℝ) * alphaSigma eq σ d := by
  have hσ : 0 ≤ σ := (criticalValue_nonneg hAss1).trans hσc
  have hsσ : 0 < σ + eq.s₀ := by linarith [eq.hs₀]
  have hY : 0 < (eq.κ : ℝ) + termY (eq.terms k) := hAss1.add_termY_pos k
  have hς_mul : 1 + (maxTotalOrder eq : ℝ) ≤
      ((eq.κ : ℝ) + termY (eq.terms k)) * ((σ + eq.s₀) * varsigma eq σ) := by
    have hς : (1 + (maxTotalOrder eq : ℝ)) / ((σ + eq.s₀) * ((eq.κ : ℝ) + termY (eq.terms k))) ≤
        varsigma eq σ := by
      rw [varsigma_def]
      exact (Finset.le_sup' (fun j ↦ (1 + (maxTotalOrder eq : ℝ)) /
        ((σ + eq.s₀) * ((eq.κ : ℝ) + termY (eq.terms j)))) (Finset.mem_univ k)).trans
          (le_max_right _ _)
    linarith [(div_le_iff₀ (mul_pos hsσ hY)).mp hς]
  have hq_le : ∑ ℓ : Fin (eq.terms k).n, ((eq.terms k).r ℓ : ℝ) * ((eq.terms k).q ℓ d : ℝ) ≤
      ∑ ℓ : Fin (eq.terms k).n,
        ((eq.terms k).r ℓ : ℝ) * ∑ i : Fin N, eq.s i * ((eq.terms k).q ℓ i : ℝ) :=
    Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left (Nat.cast_nonneg _) (eq.hs d)).trans (Finset.single_le_sum
        (fun i _ ↦ mul_nonneg (by linarith [eq.hs i]) (Nat.cast_nonneg _)) (Finset.mem_univ d)))
      (Nat.cast_nonneg _)
  have hkappa1 : (1 : ℝ) ≤ (eq.κ : ℝ) + (maxTermVal eq : ℝ) := by
    have h1 : (1 : ℝ) ≤ (eq.κ : ℝ) := by exact_mod_cast eq.hκ
    linarith [Nat.cast_nonneg (α := ℝ) (maxTermVal eq)]
  have hc_le : (c : ℝ) ≤ (maxTotalOrder eq : ℝ) := by
    exact_mod_cast hc.trans (termTotalOrder_le_maxTotalOrder eq k)
  have hbase : ∑ ℓ : Fin (eq.terms k).n, ((eq.terms k).r ℓ : ℝ) * ((eq.terms k).q ℓ d : ℝ) ≤
      ((eq.κ : ℝ) + termY (eq.terms k)) *
        ((σ + eq.s₀) * ((eq.κ : ℝ) + (maxTermVal eq : ℝ))) := by
    have hineq := ineq_of_ge_criticalValue hAss1 hσc k
    have h0 : 0 ≤ eq.s₀ * ((eq.terms k).v : ℝ) := mul_nonneg eq.hs₀.le (Nat.cast_nonneg _)
    have hmain : ∑ ℓ : Fin (eq.terms k).n, ((eq.terms k).r ℓ : ℝ) * ((eq.terms k).q ℓ d : ℝ) ≤
        (σ + eq.s₀) * ((eq.κ : ℝ) + termY (eq.terms k)) := by rw [termY_def]; linarith
    exact hmain.trans (by
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkappa1 hsσ.le) hY.le])
  have heq : alphaPrimeSigma eq σ k j₀ d - (j₀ : ℝ) * alphaSigma eq σ d =
      ((eq.κ : ℝ) + termY (eq.terms k)) * ((σ + eq.s₀) * varsigma eq σ) +
        (((eq.κ : ℝ) + termY (eq.terms k)) *
          ((σ + eq.s₀) * ((eq.κ : ℝ) + (maxTermVal eq : ℝ))) -
          ∑ ℓ : Fin (eq.terms k).n, ((eq.terms k).r ℓ : ℝ) * ((eq.terms k).q ℓ d : ℝ)) := by
    rw [alphaPrimeSigma_def, alphaSigma_def]; ring
  rw [heq]; linarith

/-- Lower bound `1 + c ≤ alphaPrimeSigma eq σ k j₀ d` for `c ≤ termTotalOrder (eq.terms k)`. -/
theorem one_add_le_alphaPrimeSigma {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hAss1 : SatisfiesAss1 eq) {σ : ℝ} (hσc : criticalValue eq ≤ σ)
    (k : Fin eq.numTerms) (j₀ : ℕ) {c : ℕ} (hc : c ≤ termTotalOrder (eq.terms k))
    (d : Fin N) :
    1 + (c : ℝ) ≤ alphaPrimeSigma eq σ k j₀ d := by
  have hσ : 0 ≤ σ := (criticalValue_nonneg hAss1).trans hσc
  have h1 := alphaPrimeSigma_sub_ge hAss1 hσc k j₀ hc d
  have h2 : 0 ≤ (j₀ : ℝ) * alphaSigma eq σ d :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (one_le_alphaSigma hσ d))
  linarith

end Section61Setup

/-! ### Steps 1 and 2: Preliminary Inequalities and Recurrence (`L1016–1150`) -/

section Steps1And2

private lemma prod_rpow_eq_rpow_sum {ι : Type*} (s : Finset ι) {x : ℝ} (hx : 0 < x)
    (f : ι → ℝ) : (∏ i ∈ s, x ^ f i) = x ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, ih, Real.rpow_add hx]

private lemma gamma_one_add_mul_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.Gamma (1 + x) * Real.Gamma (1 + y) ≤ Real.Gamma (1 + x + y) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos; · simp
  rcases eq_or_lt_of_le hy with rfl | hy_pos; · simp
  have hxy : 0 < x + y := add_pos hx_pos hy_pos
  have hconv1 := Real.convexOn_log_Gamma.2 (mem_Ioi.mpr zero_lt_one)
    (mem_Ioi.mpr (by linarith : 0 < 1 + x + y)) (div_nonneg hy_pos.le hxy.le)
    (div_nonneg hx_pos.le hxy.le) (by rw [← add_div, add_comm, div_self hxy.ne'])
  have hconv2 := Real.convexOn_log_Gamma.2 (mem_Ioi.mpr zero_lt_one)
    (mem_Ioi.mpr (by linarith : 0 < 1 + x + y)) (div_nonneg hx_pos.le hxy.le)
    (div_nonneg hy_pos.le hxy.le) (by rw [← add_div, div_self hxy.ne'])
  simp only [Function.comp_apply, Real.Gamma_one, Real.log_one, smul_eq_mul, mul_zero,
    zero_add] at hconv1 hconv2
  rw [show y / (x + y) * 1 + x / (x + y) * (1 + x + y) = 1 + x by field_simp [hxy.ne']; ring]
    at hconv1
  rw [show x / (x + y) * 1 + y / (x + y) * (1 + x + y) = 1 + y by field_simp [hxy.ne']; ring]
    at hconv2
  have hxG : 0 < Real.Gamma (1 + x) := Real.Gamma_pos_of_pos (by linarith)
  have hyG : 0 < Real.Gamma (1 + y) := Real.Gamma_pos_of_pos (by linarith)
  refine (Real.log_le_log_iff (mul_pos hxG hyG) (Real.Gamma_pos_of_pos (by linarith))).mp ?_
  rw [Real.log_mul hxG.ne' hyG.ne']
  have hab : x / (x + y) + y / (x + y) = 1 := by rw [← add_div, div_self hxy.ne']
  calc Real.log (Real.Gamma (1 + x)) + Real.log (Real.Gamma (1 + y))
      ≤ (x / (x + y) + y / (x + y)) * Real.log (Real.Gamma (1 + x + y)) := by linarith
    _ = Real.log (Real.Gamma (1 + x + y)) := by rw [hab, one_mul]

private lemma prod_gamma_one_add_le {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, Real.Gamma (1 + f i)) ≤ Real.Gamma (1 + ∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    have ha := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ((mul_le_mul_of_nonneg_left (ih ht)
      (Real.Gamma_pos_of_pos (by linarith)).le).trans (gamma_one_add_mul_le ha
      (Finset.sum_nonneg ht))).trans_eq (by ring_nf)

private lemma sum_termFactor {N κ : ℕ} {ρ₀ : ℝ} {ρ : Fin N → ℝ}
    {M : Type*} [AddCommMonoid M] (t : MomentPdeTerm N κ ρ₀ ρ) (f : Fin t.n → M) :
    (∑ ℓ : Fin t.n, t.r ℓ • f ℓ) = ∑ a : Fin (termTotalOrder t), f (termFactorIndex t a) := by
  have h1 : (∑ ℓ : Fin t.n, t.r ℓ • f ℓ) = ∑ p : (ℓ : Fin t.n) × Fin (t.r ℓ), f p.1 := by
    rw [Fintype.sum_sigma (fun p : (ℓ : Fin t.n) × Fin (t.r ℓ) ↦ f p.1)]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by
      dsimp only; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h2 := Fintype.sum_equiv finSigmaFinEquiv (fun p : (ℓ : Fin t.n) × Fin (t.r ℓ) ↦ f p.1)
    (fun a ↦ f (finSigmaFinEquiv.symm a).1) fun p ↦ by rw [Equiv.symm_apply_apply]
  exact h1.trans (h2.trans (Fintype.sum_equiv (finCongr (termTotalOrder_def t).symm) _ _
    fun a ↦ by rw [termFactorIndex_def]; rfl))

private lemma exists_gamma_ratio_term_bound {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hAss1 : SatisfiesAss1 eq) {σ : ℝ} (hσ : 0 ≤ σ) (k : Fin eq.numTerms) :
    ∃ C₃ > 0, ∀ j : ℕ, (eq.terms k).v ≤ j →
      ∀ idx ∈ Finset.finsuppAntidiag Finset.univ (j - (eq.terms k).v),
        (∏ a : Fin (termTotalOrder (eq.terms k)),
            Real.Gamma (1 + σ * ((idx a.succ +
              (eq.terms k).i (termFactorIndex (eq.terms k) a) : ℕ) : ℝ))) /
          Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ)) ≤
          C₃ * ((j : ℝ) + 1) ^ (-(σ * ((eq.κ : ℝ) + termY (eq.terms k)))) /
            Real.Gamma (1 + σ * (idx 0 : ℝ)) := by
  let t := eq.terms k
  let S_ri : ℕ := ∑ ℓ : Fin t.n, t.r ℓ * t.i ℓ
  have hS_lt : S_ri < eq.κ + t.v := (satisfiesAss1_def eq).mp hAss1 k
  let d_k : ℕ := eq.κ + t.v - S_ri
  have hd_pos : 1 ≤ d_k := by omega
  have hsum_ri : (S_ri : ℝ) = ∑ ℓ : Fin t.n, (t.r ℓ : ℝ) * (t.i ℓ : ℝ) := by
    dsimp only [S_ri]; push_cast; rfl
  have hd_real : (d_k : ℝ) = (eq.κ : ℝ) + termY t := by
    rw [termY_def, ← hsum_ri, Nat.cast_sub hS_lt.le, Nat.cast_add]; ring
  have hG_ratio : ∃ C₃ > 0, ∀ M : ℕ,
      Real.Gamma (1 + σ * (M : ℝ)) / Real.Gamma (1 + σ * ((M + d_k : ℕ) : ℝ)) ≤
        C₃ * ((M : ℝ) + (t.v : ℝ) + 1) ^ (-(σ * (d_k : ℝ))) := by
    rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · exact ⟨1, zero_lt_one, fun M ↦ by simp⟩
    · obtain ⟨c, hc_pos, hc⟩ := Real.exists_mul_rpow_le_shiftedGammaRatio
        (a := 1 + σ * (d_k : ℝ)) (b := 1) zero_lt_one
        (by linarith [mul_pos hσ_pos (by exact_mod_cast hd_pos : (0 : ℝ) < d_k)])
      let δ : ℝ := min σ 1 / ((t.v : ℝ) + 1)
      have hδ_pos : 0 < δ := div_pos (lt_min hσ_pos zero_lt_one) (by positivity)
      refine ⟨c⁻¹ * δ ^ (-(σ * (d_k : ℝ))),
        mul_pos (inv_pos.mpr hc_pos) (Real.rpow_pos_of_pos hδ_pos _), fun M ↦ ?_⟩
      have hshift : Real.Gamma (1 + σ * ((M + d_k : ℕ) : ℝ)) / Real.Gamma (1 + σ * (M : ℝ)) =
          Real.shiftedGammaRatio (1 + σ * (d_k : ℝ)) 1 (σ * (M : ℝ)) := by
        rw [Real.shiftedGammaRatio_def]; congr 2; push_cast; ring
      have hcM : c * (σ * (M : ℝ) + 1) ^ (σ * (d_k : ℝ)) ≤
          Real.Gamma (1 + σ * ((M + d_k : ℕ) : ℝ)) / Real.Gamma (1 + σ * (M : ℝ)) := by
        rw [hshift]; simpa only [add_sub_cancel_left] using hc (σ * (M : ℝ)) (by positivity)
      have hcM_inv := inv_anti₀ (by positivity : 0 < c * (σ * (M : ℝ) + 1) ^ (σ * (d_k : ℝ))) hcM
      rw [inv_div, mul_inv, ← Real.rpow_neg (by positivity)] at hcM_inv
      have hbase_le : δ * ((M : ℝ) + (t.v : ℝ) + 1) ≤ σ * (M : ℝ) + 1 := by
        have h1 : (M : ℝ) + (t.v : ℝ) + 1 ≤ ((t.v : ℝ) + 1) * ((M : ℝ) + 1) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) t.v]
        have h2 : δ * ((M : ℝ) + (t.v : ℝ) + 1) ≤ min σ 1 * ((M : ℝ) + 1) := by
          dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < t.v + 1)]
          linarith [mul_le_mul_of_nonneg_left h1 (le_min hσ_pos.le zero_le_one)]
        have := min_le_left σ 1; have := min_le_right σ 1
        exact h2.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) M])
      have hrpow_le : (σ * (M : ℝ) + 1) ^ (-(σ * (d_k : ℝ))) ≤
          δ ^ (-(σ * (d_k : ℝ))) * ((M : ℝ) + (t.v : ℝ) + 1) ^ (-(σ * (d_k : ℝ))) := by
        rw [← Real.mul_rpow hδ_pos.le (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos (mul_pos hδ_pos (by positivity)) hbase_le
          (neg_nonpos.mpr (by positivity))
      exact hcM_inv.trans ((mul_le_mul_of_nonneg_left hrpow_le (inv_pos.mpr hc_pos).le).trans_eq
        (by ring))
  obtain ⟨C₃, hC₃_pos, hC₃_bd⟩ := hG_ratio
  refine ⟨C₃, hC₃_pos, fun j hj idx hidx ↦ ?_⟩
  change t.v ≤ j at hj
  have hsum_idx : ∑ b : Fin (termTotalOrder t + 1), idx b = j - t.v :=
    (Finset.mem_finsuppAntidiag.mp hidx).1
  let w : Fin (termTotalOrder t + 1) → ℝ := Fin.cons (σ * (idx 0 : ℝ))
    (fun a : Fin (termTotalOrder t) ↦ σ * ((idx a.succ + t.i (termFactorIndex t a) : ℕ) : ℝ))
  let M : ℕ := j - t.v + S_ri
  have hsum_w : ∑ b : Fin (termTotalOrder t + 1), w b = σ * (M : ℝ) := by
    rw [Fin.sum_univ_succ]; simp only [w, Fin.cons_zero, Fin.cons_succ]
    have hsum_i := sum_termFactor t (fun ℓ ↦ (t.i ℓ : ℝ))
    simp only [nsmul_eq_mul] at hsum_i
    have hidx2 := congrArg (Nat.cast (R := ℝ)) hsum_idx
    rw [Fin.sum_univ_succ] at hidx2; simp only [Nat.cast_add, Nat.cast_sum] at hidx2
    simp only [Nat.cast_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← hsum_i, ← hsum_ri]
    dsimp only [M]; rw [Nat.cast_add, ← hidx2]; ring
  have hsuper : Real.Gamma (1 + σ * (idx 0 : ℝ)) * (∏ a : Fin (termTotalOrder t),
      Real.Gamma (1 + σ * ((idx a.succ + t.i (termFactorIndex t a) : ℕ) : ℝ))) ≤
      Real.Gamma (1 + σ * (M : ℝ)) := by
    rw [show Real.Gamma (1 + σ * (idx 0 : ℝ)) * (∏ a : Fin (termTotalOrder t),
        Real.Gamma (1 + σ * ((idx a.succ + t.i (termFactorIndex t a) : ℕ) : ℝ))) =
        ∏ b, Real.Gamma (1 + w b) from by
      rw [Fin.prod_univ_succ]; simp only [w, Fin.cons_zero, Fin.cons_succ], ← hsum_w]
    exact prod_gamma_one_add_le Finset.univ fun b _ ↦
      Fin.cases (mul_nonneg hσ (Nat.cast_nonneg _)) (fun _ ↦ mul_nonneg hσ (Nat.cast_nonneg _)) b
  have hM_add : M + d_k = j + eq.κ := by dsimp only [M, d_k]; omega
  have hrpow_M : ((M : ℝ) + (t.v : ℝ) + 1) ^ (-(σ * (d_k : ℝ))) ≤
      ((j : ℝ) + 1) ^ (-(σ * (d_k : ℝ))) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.succ_le_succ (show j ≤ M + t.v by dsimp only [M]; omega))
      (neg_nonpos.mpr (by positivity))
  have hG0_pos : 0 < Real.Gamma (1 + σ * (idx 0 : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
  have hGjk_pos : 0 < Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ)) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hC3 := hC₃_bd M; rw [hM_add] at hC3
  rw [le_div_iff₀ hG0_pos, div_mul_eq_mul_div, mul_comm _ (Real.Gamma (1 + σ * (idx 0 : ℝ)))]
  exact (div_le_div_of_nonneg_right hsuper hGjk_pos.le).trans
    (hC3.trans ((mul_le_mul_of_nonneg_left hrpow_M hC₃_pos.le).trans_eq (by rw [hd_real])))

private lemma exists_m0_div_add_kappa_bound {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N) :
    ∃ C₁ > 0, ∀ j : ℕ, momentSeq eq.m₀ j / momentSeq eq.m₀ (j + eq.κ) ≤
      C₁ * ((j : ℝ) + 1) ^ (-(eq.s₀ * (eq.κ : ℝ))) := by
  obtain ⟨a₀, ha₀_pos, ha₀_le⟩ := eq.hm₀.exists_lower_ratio
  refine ⟨(a₀⁻¹) ^ eq.κ, pow_pos (inv_pos.mpr ha₀_pos) _, fun j ↦ ?_⟩
  have hprod : ((j : ℝ) + 1) ^ (eq.s₀ * (eq.κ : ℝ)) ≤
      ∏ m ∈ Finset.range eq.κ, ((j : ℝ) + (m : ℝ) + 1) ^ eq.s₀ := by
    rw [show ((j : ℝ) + 1) ^ (eq.s₀ * (eq.κ : ℝ)) =
        ∏ _m ∈ Finset.range eq.κ, ((j : ℝ) + 1) ^ eq.s₀
      by rw [Finset.prod_const, Finset.card_range, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun m _ ↦
      Real.rpow_le_rpow (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m]) eq.hs₀.le
  refine (momentSeq_div_add_le eq.hm₀.isMoment ha₀_pos ha₀_le j eq.κ).trans
    ((div_le_div_of_nonneg_left (pow_nonneg (inv_pos.mpr ha₀_pos).le eq.κ) (by positivity)
      hprod).trans_eq ?_)
  rw [div_eq_mul_inv, Real.rpow_neg (by positivity)]

private lemma exists_m0_add_div_prod_bound {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (k : Fin eq.numTerms) :
    ∃ C₂ > 0, ∀ j : ℕ, (eq.terms k).v ≤ j →
      ∀ idx ∈ Finset.finsuppAntidiag Finset.univ (j - (eq.terms k).v),
        (∏ a : Fin (termTotalOrder (eq.terms k)),
            momentSeq eq.m₀ (idx a.succ + (eq.terms k).i (termFactorIndex (eq.terms k) a)) /
              momentSeq eq.m₀ (idx a.succ)) ≤
          C₂ * ((j : ℝ) + 1) ^
            (eq.s₀ * ∑ ℓ : Fin (eq.terms k).n,
              ((eq.terms k).r ℓ : ℝ) * ((eq.terms k).i ℓ : ℝ)) := by
  let t := eq.terms k
  obtain ⟨A₀, hA₀_pos, hA₀_le⟩ := eq.hm₀.exists_upper_ratio
  let C_fac : Fin t.n → ℝ := fun ℓ ↦ A₀ ^ (t.i ℓ) * ((t.i ℓ : ℝ) + 1) ^ (eq.s₀ * (t.i ℓ : ℝ))
  let C₂ : ℝ := ∏ a : Fin (termTotalOrder t), C_fac (termFactorIndex t a)
  refine ⟨C₂, Finset.prod_pos fun a _ ↦
    mul_pos (pow_pos hA₀_pos _) (Real.rpow_pos_of_pos (by positivity) _), fun j hj idx hidx ↦ ?_⟩
  change t.v ≤ j at hj
  have hsum_idx : ∑ b : Fin (termTotalOrder t + 1), idx b = j - t.v :=
    (Finset.mem_finsuppAntidiag.mp hidx).1
  have hfac : ∀ a : Fin (termTotalOrder t),
      momentSeq eq.m₀ (idx a.succ + t.i (termFactorIndex t a)) / momentSeq eq.m₀ (idx a.succ) ≤
        C_fac (termFactorIndex t a) * ((j : ℝ) + 1) ^ (eq.s₀ * (t.i (termFactorIndex t a) : ℝ)) :=
    fun a ↦ by
      have h1 : idx a.succ ≤ ∑ b : Fin (termTotalOrder t + 1), idx b :=
        Finset.single_le_sum (f := fun b ↦ idx b) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      have hle_j : idx a.succ ≤ j := by omega
      have hprod : (∏ m ∈ Finset.range (t.i (termFactorIndex t a)),
          ((idx a.succ : ℝ) + (m : ℝ) + 1) ^ eq.s₀) ≤
          ((t.i (termFactorIndex t a) : ℝ) + 1) ^ (eq.s₀ * (t.i (termFactorIndex t a) : ℝ)) *
            ((j : ℝ) + 1) ^ (eq.s₀ * (t.i (termFactorIndex t a) : ℝ)) := by
        rw [← Real.mul_rpow (by positivity) (by positivity), show
          (((t.i (termFactorIndex t a) : ℝ) + 1) * ((j : ℝ) + 1)) ^
            (eq.s₀ * (t.i (termFactorIndex t a) : ℝ)) =
          ∏ _m ∈ Finset.range (t.i (termFactorIndex t a)),
            (((t.i (termFactorIndex t a) : ℝ) + 1) * ((j : ℝ) + 1)) ^ eq.s₀ by
          rw [Finset.prod_const, Finset.card_range, ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity)]]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun m hm ↦
          Real.rpow_le_rpow (by positivity) ?_ eq.hs₀.le
        have hm_le : (m : ℝ) ≤ (t.i (termFactorIndex t a) : ℝ) := by
          exact_mod_cast (Finset.mem_range.mp hm).le
        have hj_le : (idx a.succ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hle_j
        nlinarith [Nat.cast_nonneg (α := ℝ) (t.i (termFactorIndex t a)), Nat.cast_nonneg (α := ℝ) j]
      exact (momentSeq_add_div_le eq.hm₀.isMoment hA₀_le _ _).trans
        ((mul_le_mul_of_nonneg_left hprod (pow_nonneg hA₀_pos.le _)).trans_eq
          (by dsimp only [C_fac]; ring))
  calc _ ≤ ∏ a : Fin (termTotalOrder t), (C_fac (termFactorIndex t a) *
          ((j : ℝ) + 1) ^ (eq.s₀ * (t.i (termFactorIndex t a) : ℝ))) :=
        Finset.prod_le_prod₀ (fun a _ ↦ div_nonneg (eq.hm₀.isMoment.momentSeq_pos _).le
          (eq.hm₀.isMoment.momentSeq_pos _).le) fun a _ ↦ hfac a
    _ = C₂ * ((j : ℝ) + 1) ^ (eq.s₀ * ∑ ℓ : Fin t.n, (t.r ℓ : ℝ) * (t.i ℓ : ℝ)) := by
        rw [Finset.prod_mul_distrib, prod_rpow_eq_rpow_sum _ (by positivity), ← Finset.mul_sum]
        have hs := sum_termFactor t (fun ℓ ↦ (t.i ℓ : ℝ)); simp only [nsmul_eq_mul] at hs; rw [hs]

private lemma coord_q_le_alphaSigma {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hAss1 : SatisfiesAss1 eq) {σ : ℝ} (hσc : criticalValue eq ≤ σ)
    (k : Fin eq.numTerms) (a : Fin (termTotalOrder (eq.terms k))) (d : Fin N) :
    ((eq.terms k).q (termFactorIndex (eq.terms k) a) d : ℝ) ≤ alphaSigma eq σ d := by
  let t := eq.terms k; let ℓ := termFactorIndex t a
  have hσ : 0 ≤ σ := (criticalValue_nonneg hAss1).trans hσc
  have h1 : (t.q ℓ d : ℝ) ≤ ∑ i : Fin N, eq.s i * (t.q ℓ i : ℝ) :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (eq.hs d)).trans (Finset.single_le_sum
      (f := fun i : Fin N ↦ eq.s i * (t.q ℓ i : ℝ))
      (fun i _ ↦ mul_nonneg (by linarith [eq.hs i]) (Nat.cast_nonneg _)) (Finset.mem_univ d))
  have h2 := h1.trans (le_mul_of_one_le_left (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (by linarith [eq.hs i]) (Nat.cast_nonneg _))
    (by exact_mod_cast t.hr ℓ : (1 : ℝ) ≤ t.r ℓ))
  have h3 := Finset.single_le_sum (f := fun ℓ' : Fin t.n ↦
      (t.r ℓ' : ℝ) * ∑ i : Fin N, eq.s i * (t.q ℓ' i : ℝ)) (fun ℓ' _ ↦ mul_nonneg
    (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (by linarith [eq.hs i])
      (Nat.cast_nonneg _))) (Finset.mem_univ ℓ)
  dsimp only [t, ℓ] at h2 h3
  have hineq := ineq_of_ge_criticalValue hAss1 hσc k
  have h0 : 0 ≤ eq.s₀ * ((eq.terms k).v : ℝ) := mul_nonneg eq.hs₀.le (Nat.cast_nonneg _)
  have hY : (eq.κ : ℝ) + termY (eq.terms k) ≤
      (eq.κ : ℝ) + (varsigma eq σ + (maxTermVal eq : ℝ)) := by
    rw [termY_def]
    have hri : 0 ≤ ∑ ℓ' : Fin (eq.terms k).n,
        ((eq.terms k).r ℓ' : ℝ) * ((eq.terms k).i ℓ' : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hv : ((eq.terms k).v : ℝ) ≤ (maxTermVal eq : ℝ) :=
      by exact_mod_cast term_v_le_maxTermVal eq k
    linarith [varsigma_pos hAss1 hσ]
  rw [alphaSigma_def]
  calc ((eq.terms k).q (termFactorIndex (eq.terms k) a) d : ℝ) ≤
        (σ + eq.s₀) * ((eq.κ : ℝ) + termY (eq.terms k)) := by rw [termY_def]; linarith
    _ ≤ (σ + eq.s₀) * ((eq.κ : ℝ) + (varsigma eq σ + (maxTermVal eq : ℝ))) :=
        mul_le_mul_of_nonneg_left hY (by linarith [eq.hs₀])

private lemma momentTimeCoeff_ofAnalyticSpacetime {N : ℕ} [NeZero N]
    (eq : NonlinearMomentPDE N) (a : HolomorphicPolydisc (Fin.cons eq.ρ₀ eq.ρ)) (j : ℕ) :
    momentTimeCoeff eq.m₀ (ofAnalyticSpacetime eq.hρ₀ eq.hρ a) j =
      ((momentSeq eq.m₀ j : ℝ) : ℂ) • timeTaylorCoeff eq.hρ₀ a j := by
  rw [momentTimeCoeff_def, coeff_ofAnalyticSpacetime]

private lemma exists_factor_deriv_bound {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hAss1 : SatisfiesAss1 eq) {σ : ℝ} (hσc : criticalValue eq ≤ σ)
    {r : ℝ} (hr₀ : 0 < r) (hrρ : r < minRadius eq.ρ) (k : Fin eq.numTerms)
    (w : ℕ → HolomorphicPolydisc eq.ρ) :
    ∃ K_fac : Fin (termTotalOrder (eq.terms k)) → ℝ, (∀ a, 0 < K_fac a) ∧
      ∀ (j h : ℕ) (a : Fin (termTotalOrder (eq.terms k))),
        let t := eq.terms k; let q_a := t.q (termFactorIndex t a)
        let α_a : Fin N → ℝ :=
          (if h = 0 then (fun _ ↦ 1) else (h : ℝ) • alphaSigma eq σ) + fun d ↦ (q_a d : ℝ)
        h ≤ j + t.i (termFactorIndex t a) →
          modifiedNagumoNorm α_a r eq.s (momentDerivMultiPolydisc eq.hm eq.hρ q_a (w h)) ≤
            K_fac a * ((j : ℝ) + 1) ^ (∑ d : Fin N, eq.s d * (q_a d : ℝ)) *
              modifiedNagumoNorm ((h : ℝ) • alphaSigma eq σ) r eq.s (w h) := by
  classical
  let t := eq.terms k
  have hσ : 0 ≤ σ := (criticalValue_nonneg hAss1).trans hσc
  have hs0 : ∀ d, 0 < eq.s d := fun d ↦ by linarith [eq.hs d]
  obtain ⟨C_d, hC_d_pos, hC_d_bd⟩ :=
    modifiedNagumoNorm_momentDerivMultiPolydisc_le eq.hm eq.hρ hs0 hr₀ hrρ
  let K₀ : Fin (termTotalOrder t) → ℝ := fun a ↦ let q_a := t.q (termFactorIndex t a)
    if w 0 = 0 then 1
    else max 1 (modifiedNagumoNorm ((fun _ ↦ 1) + fun d ↦ (q_a d : ℝ)) r eq.s
      (momentDerivMultiPolydisc eq.hm eq.hρ q_a (w 0)) / modifiedNagumoNorm 0 r eq.s (w 0))
  let K₁ : Fin (termTotalOrder t) → ℝ := fun a ↦
    let ℓ := termFactorIndex t a; let q_a := t.q ℓ
    C_d ^ (∑ d, q_a d) *
      ∏ d : Fin N, (alphaSigma eq σ d * ((t.i ℓ : ℝ) + 1)) ^ (eq.s d * (q_a d : ℝ))
  have hK₀_pos : ∀ a, 0 < K₀ a := fun a ↦ by dsimp only [K₀]; split_ifs <;> positivity
  refine ⟨fun a ↦ max (K₀ a) (K₁ a), fun a ↦ (hK₀_pos a).trans_le (le_max_left _ _),
    fun j h a hh_le ↦ ?_⟩
  let ℓ := termFactorIndex t a; let q_a := t.q ℓ
  by_cases hh0 : h = 0
  · subst hh0; simp only [↓reduceIte, Nat.cast_zero, zero_smul]
    have hw0_nn := modifiedNagumoNorm_nonneg isNagumoAlpha_zero hr₀ hrρ hs0 (w 0)
    have hK0_bd : modifiedNagumoNorm ((fun _ ↦ 1) + fun d ↦ (q_a d : ℝ)) r eq.s
        (momentDerivMultiPolydisc eq.hm eq.hρ q_a (w 0)) ≤
        K₀ a * modifiedNagumoNorm 0 r eq.s (w 0) := by
      dsimp only [K₀]; split_ifs with hw0
      · simp [hw0, map_zero]
      · have hp : 0 < modifiedNagumoNorm 0 r eq.s (w 0) := lt_of_le_of_ne hw0_nn
          (Ne.symm ((modifiedNagumoNorm_eq_zero_iff isNagumoAlpha_zero hr₀ hrρ hs0).not.mpr hw0))
        calc _ = (_ / modifiedNagumoNorm 0 r eq.s (w 0)) * modifiedNagumoNorm 0 r eq.s (w 0) :=
              (div_mul_cancel₀ _ hp.ne').symm
          _ ≤ max 1 (_ / _) * modifiedNagumoNorm 0 r eq.s (w 0) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hw0_nn
    have hpow : 1 ≤ ((j : ℝ) + 1) ^ (∑ d : Fin N, eq.s d * (q_a d : ℝ)) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) j])
        (Finset.sum_nonneg fun d _ ↦ mul_nonneg (hs0 d).le (Nat.cast_nonneg _))
    exact hK0_bd.trans (mul_le_mul_of_nonneg_right ((le_max_left (K₀ a) (K₁ a)).trans
      (le_mul_of_one_le_right (lt_of_lt_of_le (hK₀_pos a) (le_max_left _ _)).le hpow)) hw0_nn)
  · simp only [hh0, ↓reduceIte]
    let α_h : Fin N → ℝ := (h : ℝ) • alphaSigma eq σ
    have hα_h : ∀ d, 1 ≤ α_h d := fun d ↦ by
      simpa only [α_h, Pi.smul_apply, smul_eq_mul] using one_le_mul_of_one_le_of_one_le
        (by exact_mod_cast Nat.pos_of_ne_zero hh0) (one_le_alphaSigma hσ d)
    have hcoord (d : Fin N) : ((q_a d).factorial : ℝ) ^ (eq.s d) *
        (binomCoeff (α_h d) (q_a d)) ^ (eq.s d) ≤
        (alphaSigma eq σ d * ((t.i ℓ : ℝ) + 1)) ^ (eq.s d * (q_a d : ℝ)) *
          ((j : ℝ) + 1) ^ (eq.s d * (q_a d : ℝ)) := by
      have hα_nn : 0 ≤ α_h d := zero_le_one.trans (hα_h d)
      have hbase_nn : 0 ≤ alphaSigma eq σ d * ((t.i ℓ : ℝ) + 1) :=
        mul_nonneg (zero_le_one.trans (one_le_alphaSigma hσ d)) (by positivity)
      have hprod_le : (∏ m ∈ Finset.range (q_a d), (α_h d + (m : ℝ))) ≤
          (alphaSigma eq σ d * ((t.i ℓ : ℝ) + 1) * ((j : ℝ) + 1)) ^ (q_a d) := by
        conv_rhs => rw [← Finset.card_range (q_a d), ← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun m hm ↦ ?_
        have hm_le : (m : ℝ) ≤ alphaSigma eq σ d :=
          ((by exact_mod_cast (Finset.mem_range.mp hm).le : (m : ℝ) ≤ (q_a d : ℝ))).trans
            (coord_q_le_alphaSigma hAss1 hσc k a d)
        have hj_hi : (h : ℝ) + 1 ≤ ((t.i ℓ : ℝ) + 1) * ((j : ℝ) + 1) := by
          have hh_r : (h : ℝ) ≤ (j : ℝ) + (t.i ℓ : ℝ) := by exact_mod_cast hh_le
          nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) (t.i ℓ)]
        have h1 : α_h d + (m : ℝ) ≤ alphaSigma eq σ d * ((h : ℝ) + 1) := by
          change (h : ℝ) * alphaSigma eq σ d + (m : ℝ) ≤ _; linarith
        exact h1.trans ((mul_le_mul_of_nonneg_left hj_hi
          (zero_le_one.trans (one_le_alphaSigma hσ d))).trans_eq (by ring))
      rw [← Real.mul_rpow (Nat.cast_nonneg _) (binomCoeff_nonneg hα_nn _),
        factorial_mul_binomCoeff_eq_prod]
      refine (Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ by positivity)
        hprod_le (hs0 d).le).trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hbase_nn (by positivity)),
        mul_comm (q_a d : ℝ) (eq.s d), Real.mul_rpow hbase_nn (by positivity)]
    have hprod_d : (∏ d : Fin N, ((q_a d).factorial : ℝ) ^ (eq.s d) *
          (binomCoeff (α_h d) (q_a d)) ^ (eq.s d)) ≤
        (∏ d : Fin N, (alphaSigma eq σ d * ((t.i ℓ : ℝ) + 1)) ^ (eq.s d * (q_a d : ℝ))) *
          ((j : ℝ) + 1) ^ (∑ d : Fin N, eq.s d * (q_a d : ℝ)) := by
      refine (Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin N)))
        (fun d _ ↦ mul_nonneg (by positivity)
          (Real.rpow_nonneg (binomCoeff_nonneg (zero_le_one.trans (hα_h d)) _) _))
        fun d _ ↦ hcoord d).trans_eq ?_
      rw [Finset.prod_mul_distrib, prod_rpow_eq_rpow_sum Finset.univ (by positivity)]
    have hwh_nn := modifiedNagumoNorm_nonneg (isNagumoAlpha_of_one_le hα_h) hr₀ hrρ hs0 (w h)
    refine (hC_d_bd α_h hα_h q_a (w h)).trans (mul_le_mul_of_nonneg_right ?_ hwh_nn)
    refine ((mul_le_mul_of_nonneg_left hprod_d (pow_nonneg hC_d_pos.le _)).trans_eq
      (by dsimp only [K₁, ℓ, q_a]; ring)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (by positivity) _))

private lemma exists_alphaRem_bound {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hAss1 : SatisfiesAss1 eq) {σ : ℝ} (hσc : criticalValue eq ≤ σ)
    {r : ℝ} (hr₀ : 0 < r) (hrρ : r < minRadius eq.ρ) (k : Fin eq.numTerms) :
    ∃ C_r > 0, ∀ (j₀ c : ℕ), c ≤ termTotalOrder (eq.terms k) →
      ∀ a : HolomorphicPolydisc eq.ρ,
        modifiedNagumoNorm (alphaPrimeSigma eq σ k j₀ - (c : ℝ) • (fun _ ↦ 1)) r eq.s a ≤
          C_r * modifiedNagumoNorm ((j₀ : ℝ) • alphaSigma eq σ) r eq.s a := by
  have hσ : 0 ≤ σ := (criticalValue_nonneg hAss1).trans hσc
  have hs0 : ∀ d, 0 < eq.s d := fun d ↦ by linarith [eq.hs d]
  let C_r : ℝ := r ^ coordSum (alphaPrimeSigma eq σ k 0) *
    (max 1 r⁻¹) ^ (N * termTotalOrder (eq.terms k))
  refine ⟨C_r, mul_pos (Real.rpow_pos_of_pos hr₀ _)
    (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _), fun j₀ c hc a ↦ ?_⟩
  let β : Fin N → ℝ := fun d ↦ alphaPrimeSigma eq σ k j₀ d - (c : ℝ) - (j₀ : ℝ) * alphaSigma eq σ d
  have hβ1 : ∀ d, 1 ≤ β d := fun d ↦ by
    have := alphaPrimeSigma_sub_ge hAss1 hσc k j₀ hc d; dsimp only [β]; linarith
  have hα_j0 : IsNagumoAlpha ((j₀ : ℝ) • alphaSigma eq σ) :=
    (isNagumoAlpha_of_one_le (one_le_alphaSigma hσ)).natCast_smul j₀
  have hshift := modifiedNagumoNorm_add_le_rpow_mul hα_j0 hβ1 hr₀ hrρ hs0 a
  rw [show (j₀ : ℝ) • alphaSigma eq σ + β = alphaPrimeSigma eq σ k j₀ - (c : ℝ) • (fun _ ↦ 1) from
    by ext d; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mul_one, β]; ring]
    at hshift
  have hcoord_β : coordSum β = coordSum (alphaPrimeSigma eq σ k 0) - ((N * c : ℕ) : ℝ) := by
    rw [coordSum_def, coordSum_def]
    have hβ_eq : ∀ d, β d = alphaPrimeSigma eq σ k 0 d - (c : ℝ) := fun d ↦ by
      dsimp only [β]; rw [alphaPrimeSigma_def, alphaPrimeSigma_def]; simp; ring
    simp_rw [hβ_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
  have hr_pow : r ^ coordSum β ≤ C_r := by
    rw [hcoord_β, sub_eq_add_neg, Real.rpow_add hr₀, Real.rpow_neg hr₀.le, Real.rpow_natCast,
      ← inv_pow]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (inv_nonneg.mpr hr₀.le) (le_max_right _ _)
      _).trans (pow_le_pow_right₀ (le_max_left _ _) (Nat.mul_le_mul_left N hc)))
      (Real.rpow_pos_of_pos hr₀ _).le
  exact hshift.trans
    (mul_le_mul_of_nonneg_right hr_pow (modifiedNagumoNorm_nonneg hα_j0 hr₀ hrρ hs0 a))

/-- **Steps 1–2 recurrence inequality (`L1016–1150`)**: uniform modified
Nagumo norm recurrence for the moment coefficients `momentTimeCoeff eq.m₀ u (j + eq.κ)`. -/
theorem stepTwo_recurrence_ineq {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hAss1 : SatisfiesAss1 eq) {φ : Fin eq.κ → HolomorphicPolydisc eq.ρ}
    {f u : PowerSeries (HolomorphicPolydisc eq.ρ)} (hsol : IsFormalSolution eq φ f u)
    {σ : ℝ} (hσc : criticalValue eq ≤ σ) {r : ℝ} (hr₀ : 0 < r) (hrρ : r < minRadius eq.ρ) :
    ∃ C₅ > 0, ∀ j : ℕ,
      modifiedNagumoNorm (((j + eq.κ : ℕ) : ℝ) • alphaSigma eq σ) r eq.s
          (momentTimeCoeff eq.m₀ u (j + eq.κ)) /
        (momentSeq eq.m₀ (j + eq.κ) * Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ))) ≤
        modifiedNagumoNorm (((j + eq.κ : ℕ) : ℝ) • alphaSigma eq σ) r eq.s
            (momentTimeCoeff eq.m₀ f j) /
          (momentSeq eq.m₀ (j + eq.κ) * Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ))) +
          ∑ k : Fin eq.numTerms, if (eq.terms k).v ≤ j then
            ∑ idx ∈ Finset.finsuppAntidiag Finset.univ (j - (eq.terms k).v),
              (C₅ * modifiedNagumoNorm ((idx 0 : ℝ) • alphaSigma eq σ) r eq.s
                  (timeTaylorCoeff eq.hρ₀ (eq.terms k).coeff (idx 0)) /
                Real.Gamma (1 + σ * (idx 0 : ℝ))) *
              ∏ a : Fin (termTotalOrder (eq.terms k)),
                let h := idx a.succ + (eq.terms k).i (termFactorIndex (eq.terms k) a)
                modifiedNagumoNorm ((h : ℝ) • alphaSigma eq σ) r eq.s
                    (momentTimeCoeff eq.m₀ u h) /
                  (momentSeq eq.m₀ h * Real.Gamma (1 + σ * (h : ℝ)))
          else 0 := by
  classical
  have hσ : 0 ≤ σ := (criticalValue_nonneg hAss1).trans hσc
  have hs0 : ∀ d, 0 < eq.s d := fun d ↦ by linarith [eq.hs d]
  let u_c := momentTimeCoeff eq.m₀ u
  obtain ⟨C₁, hC₁_pos, hC₁_bd⟩ := exists_m0_div_add_kappa_bound eq
  choose C₂ hC₂_pos hC₂_bd using fun k ↦ exists_m0_add_div_prod_bound eq k
  choose C₃ hC₃_pos hC₃_bd using fun k ↦ exists_gamma_ratio_term_bound hAss1 hσ k
  choose C_r hC_r_pos hC_r_bd using fun k ↦ exists_alphaRem_bound hAss1 hσc hr₀ hrρ k
  choose K_fac hK_fac_pos hK_fac_bd using fun k ↦
    exists_factor_deriv_bound hAss1 hσc hr₀ hrρ k u_c
  let C_term : Fin eq.numTerms → ℝ := fun k ↦
    C₁ * C₂ k * C₃ k * C_r k * ∏ a : Fin (termTotalOrder (eq.terms k)), K_fac k a
  have hC_term_pos : ∀ k, 0 < C_term k := fun k ↦
    mul_pos (mul_pos (mul_pos (mul_pos hC₁_pos (hC₂_pos k)) (hC₃_pos k)) (hC_r_pos k))
      (Finset.prod_pos fun a _ ↦ hK_fac_pos k a)
  let C₅ : ℝ := Finset.univ.sup' ⟨⟨0, eq.hnumTerms⟩, Finset.mem_univ _⟩ C_term
  refine ⟨C₅, (hC_term_pos ⟨0, eq.hnumTerms⟩).trans_le
    (Finset.le_sup' C_term (Finset.mem_univ _)), fun j ↦ ?_⟩
  let α_jk : Fin N → ℝ := ((j + eq.κ : ℕ) : ℝ) • alphaSigma eq σ
  have hα_jk : IsNagumoAlpha α_jk :=
    (isNagumoAlpha_of_one_le (one_le_alphaSigma hσ)).natCast_smul (j + eq.κ)
  have hden_pos : 0 < momentSeq eq.m₀ (j + eq.κ) * Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ)) :=
    mul_pos (eq.hm₀.isMoment.momentSeq_pos _) (Real.Gamma_pos_of_pos (by positivity))
  have hnorm_rec : modifiedNagumoNorm α_jk r eq.s (u_c (j + eq.κ)) ≤
      modifiedNagumoNorm α_jk r eq.s (momentTimeCoeff eq.m₀ f j) +
        ∑ k : Fin eq.numTerms,
          modifiedNagumoNorm α_jk r eq.s (pdeRecursionTermSum eq (eq.terms k) j u_c) := by
    rw [show u_c (j + eq.κ) = momentTimeCoeff eq.m₀ f j + ∑ k : Fin eq.numTerms,
        pdeRecursionTermSum eq (eq.terms k) j u_c from eq_recursion hsol j]
    exact (modifiedNagumoNorm_add_le hα_jk hr₀ hrρ hs0 _ _).trans
      (add_le_add le_rfl (modifiedNagumoNorm_sum_le hα_jk hr₀ hrρ hs0 Finset.univ
        (fun k ↦ pdeRecursionTermSum eq (eq.terms k) j u_c)))
  refine (div_le_div_of_nonneg_right hnorm_rec hden_pos.le).trans ?_
  rw [add_div, Finset.sum_div]; gcongr with k _
  split_ifs with hj
  · rw [pdeRecursionTermSum_of_le eq (eq.terms k) hj]
    refine (div_le_div_of_nonneg_right
      (modifiedNagumoNorm_sum_le hα_jk hr₀ hrρ hs0 _ _) hden_pos.le).trans ?_
    rw [Finset.sum_div]; refine Finset.sum_le_sum fun idx hidx ↦ ?_
    let t := eq.terms k
    have hsum_idx : ∑ b : Fin (termTotalOrder t + 1), idx b = j - t.v :=
      (Finset.mem_finsuppAntidiag.mp hidx).1
    let h_a : Fin (termTotalOrder t) → ℕ := fun a ↦ idx a.succ + t.i (termFactorIndex t a)
    let q_a : Fin (termTotalOrder t) → Fin N → ℕ := fun a ↦ t.q (termFactorIndex t a)
    let c : ℕ := (Finset.univ.filter fun a : Fin (termTotalOrder t) ↦ h_a a = 0).card
    have hc_le : c ≤ termTotalOrder t := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
    let α_rem : Fin N → ℝ := alphaPrimeSigma eq σ k (idx 0) - (c : ℝ) • (fun _ ↦ 1)
    let α_fac : Fin (termTotalOrder t) → Fin N → ℝ := fun a ↦
      (if h_a a = 0 then (fun _ ↦ 1) else (h_a a : ℝ) • alphaSigma eq σ) + fun d ↦ (q_a a d : ℝ)
    have hα_rem1 : ∀ d, 1 ≤ α_rem d := fun d ↦ by
      have := one_add_le_alphaPrimeSigma hAss1 hσc k (idx 0) hc_le d
      dsimp only [α_rem, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
    have hα_fac1 : ∀ a d, 1 ≤ α_fac a d := fun a d ↦ by
      dsimp only [α_fac, Pi.add_apply]; split_ifs with ha0
      · linarith [Nat.cast_nonneg (α := ℝ) (q_a a d)]
      · have h1 := one_le_mul_of_one_le_of_one_le
          (by exact_mod_cast Nat.pos_of_ne_zero ha0 : (1 : ℝ) ≤ h_a a)
          (one_le_alphaSigma (eq := eq) hσ d)
        simp only [Pi.smul_apply, smul_eq_mul]; linarith [Nat.cast_nonneg (α := ℝ) (q_a a d)]
    have hα_split : α_rem + ∑ a : Fin (termTotalOrder t), α_fac a = α_jk := by
      ext d
      have hq := sum_termFactor t (fun ℓ ↦ (t.q ℓ d : ℝ))
      have hi := sum_termFactor t (fun ℓ ↦ (t.i ℓ : ℝ))
      simp only [nsmul_eq_mul] at hq hi
      have h1 := congrArg (Nat.cast (R := ℝ)) hsum_idx
      rw [Fin.sum_univ_succ, Nat.cast_add, Nat.cast_sub hj] at h1; simp only [Nat.cast_sum] at h1
      have hha_sum :
          ∑ a : Fin (termTotalOrder t), (h_a a : ℝ) = (j : ℝ) - (idx 0 : ℝ) - termY t := by
        simp_rw [h_a, Nat.cast_add, Finset.sum_add_distrib, ← hi, termY_def]; linarith
      have hfac_sum : (∑ a : Fin (termTotalOrder t), α_fac a) d = ∑ a : Fin (termTotalOrder t),
          ((h_a a : ℝ) * alphaSigma eq σ d +
            (if h_a a = 0 then (1 : ℝ) else 0) + (q_a a d : ℝ)) := by
        rw [Finset.sum_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp only [α_fac, Pi.add_apply]; split_ifs with ha0
        · simp [ha0]
        · simp only [Pi.smul_apply, smul_eq_mul]; ring
      have hc_sum :
          ∑ a : Fin (termTotalOrder t), (if h_a a = 0 then (1 : ℝ) else 0) = (c : ℝ) := by
        simp [c, Finset.sum_boole]
      have hq' : ∑ ℓ : Fin (eq.terms k).n, ((eq.terms k).r ℓ : ℝ) * ((eq.terms k).q ℓ d : ℝ) =
          ∑ a : Fin (termTotalOrder t), (q_a a d : ℝ) := hq
      simp only [Pi.add_apply, hfac_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hha_sum, hc_sum]
      dsimp only [α_rem, α_jk]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      rw [alphaPrimeSigma_def, hq', show termY (eq.terms k) = termY t from rfl, Nat.cast_add]; ring
    have hnorm_sumd : modifiedNagumoNorm α_jk r eq.s (pdeRecursionSummand eq t j u_c idx) ≤
        (momentMultinomial eq.m₀ j idx * momentSeq eq.m₀ (idx 0)) *
          (modifiedNagumoNorm α_rem r eq.s (timeTaylorCoeff eq.hρ₀ t.coeff (idx 0)) *
            ∏ a : Fin (termTotalOrder t), modifiedNagumoNorm (α_fac a) r eq.s
              (momentDerivMultiPolydisc eq.hm eq.hρ (q_a a) (u_c (h_a a)))) := by
      have hm_nn : 0 ≤ momentMultinomial eq.m₀ j idx * momentSeq eq.m₀ (idx 0) :=
        mul_nonneg (momentMultinomial_pos eq.hm₀.isMoment j idx).le
          (eq.hm₀.isMoment.momentSeq_pos _).le
      rw [pdeRecursionSummand_def, momentTimeCoeff_ofAnalyticSpacetime, smul_mul_assoc, smul_smul,
        ← Complex.ofReal_mul, modifiedNagumoNorm_smul hα_jk hr₀ hrρ hs0, Complex.norm_real,
        Real.norm_of_nonneg hm_nn]
      refine mul_le_mul_of_nonneg_left ?_ hm_nn
      rw [← hα_split]
      have hα_sum : ∀ s : Finset (Fin (termTotalOrder t)),
          IsNagumoAlpha (∑ a ∈ s, α_fac a) := fun s ↦ by
        induction s using Finset.induction with
        | empty => simpa using isNagumoAlpha_zero
        | @insert a s has ihs =>
          rw [Finset.sum_insert has]
          exact (isNagumoAlpha_of_one_le (hα_fac1 a)).add ihs
      exact (modifiedNagumoNorm_mul_le (isNagumoAlpha_of_one_le hα_rem1)
        (hα_sum Finset.univ) hr₀ hrρ eq.hs _ _).trans
        (mul_le_mul_of_nonneg_left (modifiedNagumoNorm_prod_le hr₀ hrρ eq.hs
          Finset.univ α_fac (fun a _ ↦ isNagumoAlpha_of_one_le (hα_fac1 a)) _)
          (modifiedNagumoNorm_nonneg (isNagumoAlpha_of_one_le hα_rem1) hr₀ hrρ hs0 _))
    have hfac_prod_bd : (∏ a : Fin (termTotalOrder t), modifiedNagumoNorm (α_fac a) r eq.s
          (momentDerivMultiPolydisc eq.hm eq.hρ (q_a a) (u_c (h_a a)))) ≤
        (∏ a : Fin (termTotalOrder t), K_fac k a) *
          ((j : ℝ) + 1) ^ (∑ ℓ : Fin t.n, (t.r ℓ : ℝ) * ∑ d : Fin N, eq.s d * (t.q ℓ d : ℝ)) *
          ∏ a : Fin (termTotalOrder t),
            modifiedNagumoNorm ((h_a a : ℝ) • alphaSigma eq σ) r eq.s (u_c (h_a a)) := by
      have hle := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin (termTotalOrder t))))
        (fun a _ ↦ modifiedNagumoNorm_nonneg
          (isNagumoAlpha_of_one_le (hα_fac1 a)) hr₀ hrρ hs0 _) fun a _ ↦ hK_fac_bd k j (h_a a) a
        (by have h1 : idx a.succ ≤ ∑ b : Fin (termTotalOrder t + 1), idx b :=
              Finset.single_le_sum (f := fun b ↦ idx b) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ _)
            dsimp only [h_a, t]; omega)
      refine hle.trans_eq ?_; simp only [Finset.prod_mul_distrib]
      have hsq := sum_termFactor t (fun ℓ ↦ ∑ d : Fin N, eq.s d * (t.q ℓ d : ℝ))
      simp only [nsmul_eq_mul] at hsq
      rw [prod_rpow_eq_rpow_sum _ (by positivity), ← hsq]
    have hj_rpow_le : ((j : ℝ) + 1) ^ (-(eq.s₀ * (eq.κ : ℝ))) *
        ((j : ℝ) + 1) ^ (eq.s₀ * ∑ ℓ : Fin t.n, (t.r ℓ : ℝ) * (t.i ℓ : ℝ)) *
        ((j : ℝ) + 1) ^ (-(σ * ((eq.κ : ℝ) + termY t))) *
        ((j : ℝ) + 1) ^ (∑ ℓ : Fin t.n, (t.r ℓ : ℝ) * ∑ d : Fin N, eq.s d * (t.q ℓ d : ℝ)) ≤ 1 := by
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      rw [← Real.rpow_add hj1, ← Real.rpow_add hj1, ← Real.rpow_add hj1]
      have hexp := ineq_of_ge_criticalValue hAss1 hσc k
      have hv0 : 0 ≤ eq.s₀ * (t.v : ℝ) := mul_nonneg eq.hs₀.le (Nat.cast_nonneg _)
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) j])
        (by rw [termY_def]; linarith)).trans_eq (Real.rpow_zero _)
    have hm0_j0 : 0 < momentSeq eq.m₀ (idx 0) := eq.hm₀.isMoment.momentSeq_pos _
    have hm0_h : ∀ a, 0 < momentSeq eq.m₀ (h_a a) := fun _ ↦ eq.hm₀.isMoment.momentSeq_pos _
    have hm0_s : ∀ a : Fin (termTotalOrder t), 0 < momentSeq eq.m₀ (idx a.succ) := fun _ ↦
      eq.hm₀.isMoment.momentSeq_pos _
    have hG_j0 : 0 < Real.Gamma (1 + σ * (idx 0 : ℝ)) := Real.Gamma_pos_of_pos (by positivity)
    have hG_h : ∀ a, 0 < Real.Gamma (1 + σ * (h_a a : ℝ)) := fun _ ↦
      Real.Gamma_pos_of_pos (by positivity)
    have hG_jk : 0 < Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ)) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hm0_jk : 0 < momentSeq eq.m₀ (j + eq.κ) := eq.hm₀.isMoment.momentSeq_pos _
    let aNorm := modifiedNagumoNorm ((idx 0 : ℝ) • alphaSigma eq σ) r eq.s
      (timeTaylorCoeff eq.hρ₀ t.coeff (idx 0))
    let uNorm : Fin (termTotalOrder t) → ℝ := fun a ↦
      modifiedNagumoNorm ((h_a a : ℝ) • alphaSigma eq σ) r eq.s (u_c (h_a a))
    have haNorm_nn := modifiedNagumoNorm_nonneg
      ((isNagumoAlpha_of_one_le (one_le_alphaSigma (eq := eq) hσ)).natCast_smul (idx 0)) hr₀ hrρ hs0
      (timeTaylorCoeff eq.hρ₀ t.coeff (idx 0))
    have huNorm_nn : ∀ a, 0 ≤ uNorm a := fun a ↦ modifiedNagumoNorm_nonneg
      ((isNagumoAlpha_of_one_le (one_le_alphaSigma (eq := eq) hσ)).natCast_smul (h_a a))
      hr₀ hrρ hs0 _
    have hgamma_bd := hC₃_bd k j hj idx hidx; rw [le_div_iff₀ hG_j0] at hgamma_bd
    have hsub1 : (momentSeq eq.m₀ j / momentSeq eq.m₀ (j + eq.κ)) *
        (∏ a, momentSeq eq.m₀ (h_a a) / momentSeq eq.m₀ (idx a.succ)) *
        ((∏ a, Real.Gamma (1 + σ * (h_a a : ℝ))) /
          Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ)) * Real.Gamma (1 + σ * (idx 0 : ℝ))) ≤
        (C₁ * ((j : ℝ) + 1) ^ (-(eq.s₀ * (eq.κ : ℝ)))) *
          (C₂ k * ((j : ℝ) + 1) ^ (eq.s₀ * ∑ ℓ : Fin t.n, (t.r ℓ : ℝ) * (t.i ℓ : ℝ))) *
          (C₃ k * ((j : ℝ) + 1) ^ (-(σ * ((eq.κ : ℝ) + termY t)))) :=
      mul_le_mul (mul_le_mul (hC₁_bd j) (hC₂_bd k j hj idx hidx)
          (Finset.prod_nonneg fun a _ ↦ div_nonneg (hm0_h a).le (hm0_s a).le)
          (mul_nonneg hC₁_pos.le (by positivity)))
        hgamma_bd (mul_nonneg (div_nonneg (Finset.prod_nonneg fun a _ ↦ (hG_h a).le) hG_jk.le)
          hG_j0.le) (mul_nonneg (mul_nonneg hC₁_pos.le (by positivity))
          (mul_nonneg (hC₂_pos k).le (by positivity)))
    have hcoeff_bd :
        ((C_r k * ∏ a, K_fac k a) *
          ((j : ℝ) + 1) ^ (∑ ℓ : Fin t.n, (t.r ℓ : ℝ) * ∑ d : Fin N, eq.s d * (t.q ℓ d : ℝ))) *
        ((momentSeq eq.m₀ j / momentSeq eq.m₀ (j + eq.κ)) *
          (∏ a, momentSeq eq.m₀ (h_a a) / momentSeq eq.m₀ (idx a.succ)) *
          ((∏ a, Real.Gamma (1 + σ * (h_a a : ℝ))) /
            Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ)) * Real.Gamma (1 + σ * (idx 0 : ℝ)))) ≤
          C₅ := by
      calc _ ≤ ((C_r k * ∏ a, K_fac k a) *
            ((j : ℝ) + 1) ^ (∑ ℓ : Fin t.n, (t.r ℓ : ℝ) * ∑ d : Fin N, eq.s d * (t.q ℓ d : ℝ))) *
            ((C₁ * ((j : ℝ) + 1) ^ (-(eq.s₀ * (eq.κ : ℝ)))) *
              (C₂ k * ((j : ℝ) + 1) ^ (eq.s₀ * ∑ ℓ : Fin t.n, (t.r ℓ : ℝ) * (t.i ℓ : ℝ))) *
              (C₃ k * ((j : ℝ) + 1) ^ (-(σ * ((eq.κ : ℝ) + termY t))))) :=
            mul_le_mul_of_nonneg_left hsub1 (mul_nonneg (mul_nonneg (hC_r_pos k).le
              (Finset.prod_nonneg fun a _ ↦ (hK_fac_pos k a).le)) (by positivity))
        _ = C_term k * (((j : ℝ) + 1) ^ (-(eq.s₀ * (eq.κ : ℝ))) *
              ((j : ℝ) + 1) ^ (eq.s₀ * ∑ ℓ : Fin t.n, (t.r ℓ : ℝ) * (t.i ℓ : ℝ)) *
              ((j : ℝ) + 1) ^ (-(σ * ((eq.κ : ℝ) + termY t))) *
              ((j : ℝ) + 1) ^
                (∑ ℓ : Fin t.n, (t.r ℓ : ℝ) * ∑ d : Fin N, eq.s d * (t.q ℓ d : ℝ))) := by
            dsimp only [C_term]; ring
        _ ≤ C_term k * 1 := mul_le_mul_of_nonneg_left hj_rpow_le (hC_term_pos k).le
        _ ≤ C₅ := by rw [mul_one]; exact Finset.le_sup' C_term (Finset.mem_univ k)
    have hnorm_bd : modifiedNagumoNorm α_jk r eq.s (pdeRecursionSummand eq t j u_c idx) /
          (momentSeq eq.m₀ (j + eq.κ) * Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ))) ≤
        (momentMultinomial eq.m₀ j idx * momentSeq eq.m₀ (idx 0)) * (C_r k * aNorm *
          ((∏ a, K_fac k a) * ((j : ℝ) + 1) ^
            (∑ ℓ : Fin t.n, (t.r ℓ : ℝ) * ∑ d : Fin N, eq.s d * (t.q ℓ d : ℝ)) * ∏ a, uNorm a)) /
          (momentSeq eq.m₀ (j + eq.κ) * Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ))) :=
      div_le_div_of_nonneg_right (hnorm_sumd.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (hC_r_bd k (idx 0) c hc_le _) hfac_prod_bd (Finset.prod_nonneg fun a _ ↦
          modifiedNagumoNorm_nonneg (isNagumoAlpha_of_one_le (hα_fac1 a)) hr₀ hrρ hs0 _)
          (mul_nonneg (hC_r_pos k).le haNorm_nn))
        (mul_nonneg (momentMultinomial_pos eq.hm₀.isMoment j idx).le hm0_j0.le))) hden_pos.le
    have hbig : (momentMultinomial eq.m₀ j idx * momentSeq eq.m₀ (idx 0)) * (C_r k * aNorm *
          ((∏ a : Fin (termTotalOrder t), K_fac k a) *
            ((j : ℝ) + 1) ^ (∑ ℓ : Fin t.n, (t.r ℓ : ℝ) * ∑ d : Fin N, eq.s d * (t.q ℓ d : ℝ)) *
            ∏ a : Fin (termTotalOrder t), uNorm a)) /
        (momentSeq eq.m₀ (j + eq.κ) * Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ))) =
        (((C_r k * ∏ a : Fin (termTotalOrder t), K_fac k a) *
            ((j : ℝ) + 1) ^ (∑ ℓ : Fin t.n, (t.r ℓ : ℝ) * ∑ d : Fin N, eq.s d * (t.q ℓ d : ℝ))) *
          ((momentSeq eq.m₀ j / momentSeq eq.m₀ (j + eq.κ)) *
            (∏ a : Fin (termTotalOrder t),
              momentSeq eq.m₀ (h_a a) / momentSeq eq.m₀ (idx a.succ)) *
            ((∏ a : Fin (termTotalOrder t), Real.Gamma (1 + σ * (h_a a : ℝ))) /
              Real.Gamma (1 + σ * ((j + eq.κ : ℕ) : ℝ)) * Real.Gamma (1 + σ * (idx 0 : ℝ))))) *
          ((aNorm / Real.Gamma (1 + σ * (idx 0 : ℝ))) * ∏ a : Fin (termTotalOrder t),
            (uNorm a / (momentSeq eq.m₀ (h_a a) * Real.Gamma (1 + σ * (h_a a : ℝ))))) := by
      rw [momentMultinomial_def, Fin.prod_univ_succ, Finset.prod_div_distrib,
        Finset.prod_div_distrib]
      have hp1 : (∏ a : Fin (termTotalOrder t), momentSeq eq.m₀ (idx a.succ)) ≠ 0 :=
        (Finset.prod_pos fun a _ ↦ hm0_s a).ne'
      have hp2 : (∏ a : Fin (termTotalOrder t), momentSeq eq.m₀ (h_a a)) ≠ 0 :=
        (Finset.prod_pos fun a _ ↦ hm0_h a).ne'
      have hp3 : (∏ a : Fin (termTotalOrder t), Real.Gamma (1 + σ * (h_a a : ℝ))) ≠ 0 :=
        (Finset.prod_pos fun a _ ↦ hG_h a).ne'
      simp only [Finset.prod_mul_distrib]
      field_simp [hm0_j0.ne', hp1, hG_j0.ne', hm0_jk.ne', hG_jk.ne', hp2, hp3]
      exact mul_div_cancel_right₀ _ hp1
    have htail_nn : 0 ≤ (aNorm / Real.Gamma (1 + σ * (idx 0 : ℝ))) *
        ∏ a, (uNorm a / (momentSeq eq.m₀ (h_a a) * Real.Gamma (1 + σ * (h_a a : ℝ)))) :=
      mul_nonneg (div_nonneg haNorm_nn hG_j0.le)
        (Finset.prod_nonneg fun a _ ↦
          div_nonneg (huNorm_nn a) (mul_nonneg (hm0_h a).le (hG_h a).le))
    exact (hnorm_bd.trans_eq hbig).trans
      ((mul_le_mul_of_nonneg_right hcoeff_bd htail_nn).trans_eq
        (by dsimp only [aNorm, uNorm, h_a]; ring))
  · rw [pdeRecursionTermSum_of_lt eq (eq.terms k) (not_le.mp hj), modifiedNagumoNorm_zero, zero_div]

end Steps1And2

end Papers.arxiv_2309_01702
