module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "On the exact survival
   probability by setting discrete random variables in E. Sparre Andersen's model",
   arXiv:2306.16897, https://arxiv.org/abs/2306.16897, DOI:
   https://doi.org/10.3934/puqr.2023020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16897.ConfluentSystem
public import Papers.arxiv_2306_16897.GeneratingEquations
public import Papers.arxiv_2306_16897.SurvivalRecurrence

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Exact Ultimate Survival Probabilities, Confluent Systems, and Zero-Column Degeneracy

Probabilistic linear systems, exact walk-maximum masses, and ultimate survival probabilities in
the discrete-time renewal risk model under simple and multiple generating-function roots, together
with a canonical product-measure counterexample to the printed product factor and probabilistic
characterizations of zero-column degeneracy and strict net-profit violation, proved under standard
Lean axioms.

## Main declarations

- `stepCdf_complex_rel`, `survivalSystemMatrix_mulVec_walkMaxPmf_of_clearedStepGenFun`,
  `survivalSystemMatrix_mulVec_walkMaxPmf`: simple-root linear system for `walkMaxPmf`.
- `thm_exact_walkMaxPmf`, `thm_exact_cramer`, `thm_exact_walkMaxPmf_zero`,
  `thm_exact_walkMaxPmf_one`, `thm_exact_walkMaxPmf_two`, `thm_exact_walkMaxPmf_last`,
  `thm_exact_intSurvProb`, `thm_exact_intSurvProb_zero`, `thm_exact_intSurvProb_one`,
  `thm_exact_intSurvProb_two`, `thm_exact_intSurvProb_three`, `thm_exact_intSurvProb_succ_last`,
  `thm_exact_intSurvProb_recurrence`, `thm_exact`: exact solutions and forward recurrence.
- `thm_exact_product_factor_counterexample`: `Measure.infinitePi` counterexample (`81 / 4 ≠ 1`) to
  the printed multi-factor product in `sn-article.tex` lines 384, 386, 393–394.
- `confluentSystemMatrix_mulVec_walkMaxPmf`, `thm_confluent_walkMaxPmf`,
  `thm_confluent_intSurvProb`, `prob_survivalSystemMatrix_col_eq_zero`,
  `prob_ae_ge_violates_net_profit`: confluent multiple-root system and zero-column degeneracy.

## Source correspondence

References to `sn-article.tex`:
- `\eqref{eq:system}`, `\ref{thm:exact}`, `\eqref{eq:reccurence}` (lines 322–404, 622–637).
- Multiple-root modification and zero-column / net-profit remarks (lines 406–409).

## Formalization Notes

In `sn-article.tex` (`arXiv:2306.16897`, `\ref{thm:exact}`, lines
384, 386, 393–394), $\prod_{j=1}^{m-1} \frac{1/f(-m)}{\alpha_j - 1}$ places $1/f(-m)$ inside the
product instead of $\frac{1}{f(-m)} \prod_{j=1}^{m-1} \frac{1}{\alpha_j - 1}$, witnessed by
`thm_exact_product_factor_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16897

open Filter MeasureTheory Metric ProbabilityTheory Topology
open scoped BigOperators ENNReal Matrix MeasureTheory

/-! ### 1. Simple-Root Probabilistic Linear System and Exact Survival Probabilities -/

section ExactSurvival

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Complex cumulative step relation expressing `stepCdf` at `-(n + 1) + j` as the partial sum of
`stepPmf` over `0 ≤ t ≤ j` when `Y ≤ n + 1` almost surely. -/
theorem stepCdf_complex_rel {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℕ} {n : ℕ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hm : ∀ᵐ ω ∂P, Y ω ≤ n + 1) :
    ∀ j ≤ n, (stepCdf P X Y (-(n + 1 : ℤ) + j) : ℂ) =
      ∑ t ∈ Finset.range (j + 1), (stepPmf P X Y (-(n + 1 : ℤ) + t) : ℂ) := fun j _ ↦ by
  rw [stepCdf_eq_sum_stepPmf hX hY hm (-(n + 1 : ℤ) + j),
    show (-((n + 1 : ℕ) : ℤ)) = -(n + 1 : ℤ) by push_cast; ring, Complex.ofReal_sum]
  exact Finset.sum_bij (fun (k : ℤ) _ ↦ (k + (n + 1 : ℤ)).toNat)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
    (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
    (fun t ht ↦ ⟨-(n + 1 : ℤ) + t, by rw [Finset.mem_range] at ht; rw [Finset.mem_Icc]; omega,
      by omega⟩)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk; congr 2; omega)

section SimpleRootSystem

variable {P : Measure Ω} {X Y : ℕ → Ω → ℕ} {n : ℕ}

/-- Probabilistic linear system `A π = (0, …, 0, E[Y_0 - X_0])ᵀ` for the initial walk-maximum
masses at roots `α` of `clearedStepGenFun P (X 0) (Y 0) (n + 1) (α i) = (α i) ^ (n + 1)`. -/
theorem survivalSystemMatrix_mulVec_walkMaxPmf_of_clearedStepGenFun (hX : iIndepFun X P)
    (hY : iIndepFun Y P) (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P) (hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ n + 1) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P)
    {α : Fin n → ℂ} (hnorm : ∀ i, ‖α i‖ ≤ 1) (h1 : ∀ i, α i ≠ 1)
    (hroot : ∀ i, clearedStepGenFun P (X 0) (Y 0) (n + 1) (α i) = (α i) ^ (n + 1)) :
    survivalSystemMatrix (fun k : ℤ ↦ (stepPmf P (X 0) (Y 0) k : ℂ))
        (fun k : ℤ ↦ (stepCdf P (X 0) (Y 0) k : ℂ)) α *ᵥ
      (fun c : Fin (n + 1) ↦ (walkMaxPmf P X Y c : ℂ)) =
      Pi.single (Fin.last n) ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ) := by
  ext r; rw [Matrix.mulVec, dotProduct]
  cases r using Fin.lastCases with
  | last =>
    rw [Pi.single_eq_same, ← thm_main_eq2 hX hY hXY hidX hidY hm hintX hnet,
      Complex.ofReal_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [survivalSystemMatrix_last, Complex.ofReal_mul, Complex.ofReal_sum, mul_comm]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl
  | cast i =>
    rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i),
      ← cor_one_root_of_clearedStepGenFun hX hY hXY hidX hidY hm hintX hnet (hnorm i) (h1 i)
        (hroot i), ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [survivalSystemMatrix_castSucc, mul_comm]; congr 1
    rw [show n - (c : ℕ) + 1 = n + 1 - (c : ℕ) by omega]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl

/-- Probabilistic linear system `A π = (0, …, 0, E[Y_0 - X_0])ᵀ` at roots `α` of
`natPgf P (X 0) (α i) * natPgf P (Y 0) (α i)⁻¹ = 1` in `{s : ℂ | ‖s‖ ≤ 1 ∧ s ≠ 0 ∧ s ≠ 1}`. -/
theorem survivalSystemMatrix_mulVec_walkMaxPmf (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P) (hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ n + 1) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P)
    {α : Fin n → ℂ} (hnorm : ∀ i, ‖α i‖ ≤ 1) (h0 : ∀ i, α i ≠ 0) (h1 : ∀ i, α i ≠ 1)
    (hroot : ∀ i, natPgf P (X 0) (α i) * natPgf P (Y 0) (α i)⁻¹ = 1) :
    survivalSystemMatrix (fun k : ℤ ↦ (stepPmf P (X 0) (Y 0) k : ℂ))
        (fun k : ℤ ↦ (stepCdf P (X 0) (Y 0) k : ℂ)) α *ᵥ
      (fun c : Fin (n + 1) ↦ (walkMaxPmf P X Y c : ℂ)) =
      Pi.single (Fin.last n) ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ) :=
  survivalSystemMatrix_mulVec_walkMaxPmf_of_clearedStepGenFun hX hY hXY hidX hidY hm hintX hnet
    hnorm h1 fun i ↦ (mul_natPgf_inv_eq_one_iff hm (h0 i)).1 (hroot i)

/-- Exact recursive expression for `walkMaxPmf P X Y c` (`0 ≤ c ≤ n`) in terms of `n` distinct
simple roots `α` in `{s : ℂ | ‖s‖ ≤ 1 ∧ s ≠ 0 ∧ s ≠ 1}`. -/
theorem thm_exact_walkMaxPmf (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P) (hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ n + 1) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P)
    {α : Fin n → ℂ} (hnorm : ∀ i, ‖α i‖ ≤ 1) (h0 : ∀ i, α i ≠ 0) (h1 : ∀ i, α i ≠ 1)
    (hroot : ∀ i, natPgf P (X 0) (α i) * natPgf P (Y 0) (α i)⁻¹ = 1)
    (hpair : Pairwise fun i j ↦ α i ≠ α j) (hf : stepPmf P (X 0) (Y 0) (-(n + 1 : ℤ)) ≠ 0)
    (c : Fin (n + 1)) :
    (walkMaxPmf P X Y c : ℂ) = ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ) *
      exactPiRec (fun k : ℤ ↦ (stepPmf P (X 0) (Y 0) k : ℂ))
        (fun k : ℤ ↦ (stepCdf P (X 0) (Y 0) k : ℂ)) α c := by
  have := hX.isProbabilityMeasure
  have hF := stepCdf_complex_rel (hidX 0).aemeasurable_fst (hidY 0).aemeasurable_fst hm
  have hsys := survivalSystemMatrix_mulVec_walkMaxPmf hX hY hXY hidX hidY hm hintX hnet hnorm h0
    h1 hroot
  exact congr_fun ((survivalSystemMatrix_mulVec_eq_single_iff α hF (Complex.ofReal_ne_zero.2 hf)
    h1 hpair _ _).1 hsys) c

/-- Cramer's-rule determinantal expression for `walkMaxPmf P X Y c` via `lastRowMinor`. -/
theorem thm_exact_cramer (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P) (hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ n + 1) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P)
    {α : Fin n → ℂ} (hnorm : ∀ i, ‖α i‖ ≤ 1) (h0 : ∀ i, α i ≠ 0) (h1 : ∀ i, α i ≠ 1)
    (hroot : ∀ i, natPgf P (X 0) (α i) * natPgf P (Y 0) (α i)⁻¹ = 1)
    (hpair : Pairwise fun i j ↦ α i ≠ α j) (hf : stepPmf P (X 0) (Y 0) (-(n + 1 : ℤ)) ≠ 0)
    (c : Fin (n + 1)) :
    let fC : ℤ → ℂ := fun k ↦ (stepPmf P (X 0) (Y 0) k : ℂ)
    let FC : ℤ → ℂ := fun k ↦ (stepCdf P (X 0) (Y 0) k : ℂ)
    (walkMaxPmf P X Y c : ℂ) =
      (-1 : ℂ) ^ ((n + 1) + (c : ℕ) + 1) * lastRowMinor (survivalSystemMatrix fC FC α) c /
        (survivalSystemMatrix fC FC α).det *
        ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ) := by
  have := hX.isProbabilityMeasure; intro fC FC
  rw [thm_exact_walkMaxPmf hX hY hXY hidX hidY hm hintX hnet hnorm h0 h1 hroot hpair hf c,
    ← cramer_last_eq_exactPiRec α
      (stepCdf_complex_rel (hidX 0).aemeasurable_fst (hidY 0).aemeasurable_fst hm)
      (Complex.ofReal_ne_zero.2 hf) h1 hpair c]

/-- Closed-form product formula for `walkMaxPmf P X Y 0`. -/
theorem thm_exact_walkMaxPmf_zero (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P) (hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ n + 1) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P)
    {α : Fin n → ℂ} (hnorm : ∀ i, ‖α i‖ ≤ 1) (h0 : ∀ i, α i ≠ 0) (h1 : ∀ i, α i ≠ 1)
    (hroot : ∀ i, natPgf P (X 0) (α i) * natPgf P (Y 0) (α i)⁻¹ = 1)
    (hpair : Pairwise fun i j ↦ α i ≠ α j) (hf : stepPmf P (X 0) (Y 0) (-(n + 1 : ℤ)) ≠ 0) :
    (walkMaxPmf P X Y 0 : ℂ) = ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ) *
      ((1 / (stepPmf P (X 0) (Y 0) (-(n + 1 : ℤ)) : ℂ)) * ∏ j : Fin n, (α j / (α j - 1))) := by
  simpa only [Fin.val_zero, exactPiRec_zero] using
    thm_exact_walkMaxPmf hX hY hXY hidX hidY hm hintX hnet hnorm h0 h1 hroot hpair hf 0

/-- Explicit formula for `walkMaxPmf P X Y 1` when `1 ≤ n`. -/
theorem thm_exact_walkMaxPmf_one (hn : 1 ≤ n) (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P) (hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ n + 1) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P)
    {α : Fin n → ℂ} (hnorm : ∀ i, ‖α i‖ ≤ 1) (h0 : ∀ i, α i ≠ 0) (h1 : ∀ i, α i ≠ 1)
    (hroot : ∀ i, natPgf P (X 0) (α i) * natPgf P (Y 0) (α i)⁻¹ = 1)
    (hpair : Pairwise fun i j ↦ α i ≠ α j) (hf : stepPmf P (X 0) (Y 0) (-(n + 1 : ℤ)) ≠ 0) :
    let fC : ℤ → ℂ := fun k ↦ (stepPmf P (X 0) (Y 0) k : ℂ)
    let FC : ℤ → ℂ := fun k ↦ (stepCdf P (X 0) (Y 0) k : ℂ)
    (walkMaxPmf P X Y 1 : ℂ) = ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ) *
      (-((Finset.univ.val.map α).esymm (n - 1)) / (fC (-(n + 1 : ℤ)) * ∏ j : Fin n, (α j - 1)) -
        (FC (-(n + 1 : ℤ) + 1) / fC (-(n + 1 : ℤ))) * exactPiRec fC FC α 0) := by
  intro fC FC
  have h := thm_exact_walkMaxPmf hX hY hXY hidX hidY hm hintX hnet hnorm h0 h1 hroot hpair hf
    (1 : Fin (n + 1))
  have hv : ((1 : Fin (n + 1)) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
  rwa [hv, exactPiRec_one hn] at h

/-- Explicit formula for `walkMaxPmf P X Y 2` when `2 ≤ n`. -/
theorem thm_exact_walkMaxPmf_two (hn : 2 ≤ n) (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P) (hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ n + 1) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P)
    {α : Fin n → ℂ} (hnorm : ∀ i, ‖α i‖ ≤ 1) (h0 : ∀ i, α i ≠ 0) (h1 : ∀ i, α i ≠ 1)
    (hroot : ∀ i, natPgf P (X 0) (α i) * natPgf P (Y 0) (α i)⁻¹ = 1)
    (hpair : Pairwise fun i j ↦ α i ≠ α j) (hf : stepPmf P (X 0) (Y 0) (-(n + 1 : ℤ)) ≠ 0) :
    let fC : ℤ → ℂ := fun k ↦ (stepPmf P (X 0) (Y 0) k : ℂ)
    let FC : ℤ → ℂ := fun k ↦ (stepCdf P (X 0) (Y 0) k : ℂ)
    (walkMaxPmf P X Y 2 : ℂ) = ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ) *
      (((Finset.univ.val.map α).esymm (n - 2)) / (fC (-(n + 1 : ℤ)) * ∏ j : Fin n, (α j - 1)) -
        (FC (-(n + 1 : ℤ) + 2) / fC (-(n + 1 : ℤ))) * exactPiRec fC FC α 0 -
        (FC (-(n + 1 : ℤ) + 1) / fC (-(n + 1 : ℤ))) * exactPiRec fC FC α (1 : Fin (n + 1))) := by
  intro fC FC
  have h := thm_exact_walkMaxPmf hX hY hXY hidX hidY hm hintX hnet hnorm h0 h1 hroot hpair hf
    (2 : Fin (n + 1))
  have hv : ((2 : Fin (n + 1)) : ℕ) = 2 := by simp [Nat.mod_eq_of_lt (by omega : 2 < n + 1)]
  rwa [hv, exactPiRec_two hn] at h

/-- Explicit formula for `walkMaxPmf P X Y n` ($\tilde{\pi}_{m - 1}$). -/
theorem thm_exact_walkMaxPmf_last (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P) (hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ n + 1) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P)
    {α : Fin n → ℂ} (hnorm : ∀ i, ‖α i‖ ≤ 1) (h0 : ∀ i, α i ≠ 0) (h1 : ∀ i, α i ≠ 1)
    (hroot : ∀ i, natPgf P (X 0) (α i) * natPgf P (Y 0) (α i)⁻¹ = 1)
    (hpair : Pairwise fun i j ↦ α i ≠ α j) (hf : stepPmf P (X 0) (Y 0) (-(n + 1 : ℤ)) ≠ 0) :
    let fC : ℤ → ℂ := fun k ↦ (stepPmf P (X 0) (Y 0) k : ℂ)
    let FC : ℤ → ℂ := fun k ↦ (stepCdf P (X 0) (Y 0) k : ℂ)
    (walkMaxPmf P X Y n : ℂ) = ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ) *
      (((-1 : ℂ) ^ (n + 2) / fC (-(n + 1 : ℤ))) * (∏ j : Fin n, (1 / (α j - 1))) -
        (1 / fC (-(n + 1 : ℤ))) * ∑ i : Fin n, exactPiRec fC FC α i.castSucc * FC (-1 - (i : ℤ))) :=
  by intro fC FC; simpa only [Fin.val_last, exactPiRec_last] using thm_exact_walkMaxPmf hX hY hXY
       hidX hidY hm hintX hnet hnorm h0 h1 hroot hpair hf (Fin.last n)

private lemma intSurvProb_zero_eq_sum_walkMaxPmf_mul_stepCdf (hX : iIndepFun X P)
    (hY : iIndepFun Y P) (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P) (hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ n + 1) :
    intSurvProb P X Y 0 =
      ∑ c : Fin (n + 1), walkMaxPmf P X Y c * stepCdf P (X 0) (Y 0) (-1 - (c : ℤ)) := by
  have := hX.isProbabilityMeasure
  have hmX : ∀ k, AEMeasurable (X k) P := fun k ↦ (hidX k).aemeasurable_fst
  have hmY : ∀ k, AEMeasurable (Y k) P := fun k ↦ (hidY k).aemeasurable_fst
  rw [intSurvProb_eq_sum_stepPmf P hX hY hXY hidX hidY hm 0, zero_add]
  have hterm : ∀ i ∈ Finset.Icc 1 (n + 1),
      intSurvProb P X Y i * stepPmf P (X 0) (Y 0) (((0 : ℕ) : ℤ) - (i : ℤ)) = ∑ c : Fin (n + 1),
        if (c : ℕ) < i then walkMaxPmf P X Y c * stepPmf P (X 0) (Y 0) (-(i : ℤ)) else 0 := by
    intro i hi; rw [Finset.mem_Icc] at hi
    rw [show i = (i - 1) + 1 by omega, intSurvProb_succ_eq_sum_walkMaxPmf P hmX hmY (i - 1),
      show (i - 1) + 1 = i by omega, Nat.cast_zero, zero_sub, Finset.sum_mul, ← Finset.sum_filter]
    exact Finset.sum_bij
      (fun (c : ℕ) hc ↦ (⟨c, by rw [Finset.mem_range] at hc; omega⟩ : Fin (n + 1)))
      (fun _ hc ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hc⟩)
      (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun c hc ↦ ⟨c, Finset.mem_range.2 (Finset.mem_filter.1 hc).2, Fin.eta c c.isLt⟩)
      (fun _ _ ↦ rfl)
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_filter, show (Finset.Icc 1 (n + 1)).filter (fun i ↦ (c : ℕ) < i) =
    Finset.Icc ((c : ℕ) + 1) (n + 1) by ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega,
    ← Finset.mul_sum]; congr 1
  rw [stepCdf_eq_sum_stepPmf (hmX 0) (hmY 0) hm (-1 - (c : ℤ))]
  exact Finset.sum_bij (fun (i : ℕ) _ ↦ -(i : ℤ))
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega) (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨(-k).toNat, by rw [Finset.mem_Icc] at hk ⊢; omega,
      by rw [Finset.mem_Icc] at hk; omega⟩) (fun _ _ ↦ rfl)

private lemma sum_range_eq_sum_filter_fin {M : Type*} [AddCommMonoid M] {m k : ℕ} (hk : k ≤ m)
    (g : ℕ → M) (h : Fin (m + 1) → M) (heq : ∀ c : Fin (m + 1), (c : ℕ) ≤ k → g c = h c) :
    ∑ i ∈ Finset.range (k + 1), g i =
      ∑ c ∈ Finset.univ.filter (fun c : Fin (m + 1) ↦ (c : ℕ) ≤ k), h c :=
  Finset.sum_bij
    (fun (i : ℕ) hi ↦ (⟨i, by rw [Finset.mem_range] at hi; omega⟩ : Fin (m + 1)))
    (fun _ hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)⟩)
    (fun _ _ _ _ h' ↦ congrArg Fin.val h')
    (fun c hc ↦ ⟨c, Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hc).2),
      Fin.eta c c.isLt⟩)
    (fun i hi ↦ heq ⟨i, by rw [Finset.mem_range] at hi; omega⟩
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

/-- Exact formula for the initial ultimate survival probabilities `intSurvProb P X Y u` for all
`0 ≤ u ≤ n + 1` in terms of `exactPhiRec`. -/
theorem thm_exact_intSurvProb (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P) (hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ n + 1) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P)
    {α : Fin n → ℂ} (hnorm : ∀ i, ‖α i‖ ≤ 1) (h0 : ∀ i, α i ≠ 0) (h1 : ∀ i, α i ≠ 1)
    (hroot : ∀ i, natPgf P (X 0) (α i) * natPgf P (Y 0) (α i)⁻¹ = 1)
    (hpair : Pairwise fun i j ↦ α i ≠ α j)
    (hf : stepPmf P (X 0) (Y 0) (-(n + 1 : ℤ)) ≠ 0) {u : ℕ} (hu : u ≤ n + 1) :
    (intSurvProb P X Y u : ℂ) = ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ) *
      exactPhiRec (fun k : ℤ ↦ (stepPmf P (X 0) (Y 0) k : ℂ))
        (fun k : ℤ ↦ (stepCdf P (X 0) (Y 0) k : ℂ)) α u := by
  have := hX.isProbabilityMeasure
  have hmX : ∀ k, AEMeasurable (X k) P := fun k ↦ (hidX k).aemeasurable_fst
  have hmY : ∀ k, AEMeasurable (Y k) P := fun k ↦ (hidY k).aemeasurable_fst
  have hpi := thm_exact_walkMaxPmf hX hY hXY hidX hidY hm hintX hnet hnorm h0 h1 hroot hpair hf
  cases u with
  | zero =>
    have hF0 : (stepCdf P (X 0) (Y 0) (-(n + 1 : ℤ)) : ℂ) =
        (stepPmf P (X 0) (Y 0) (-(n + 1 : ℤ)) : ℂ) := by
      simpa using stepCdf_complex_rel (hmX 0) (hmY 0) hm 0 (Nat.zero_le n)
    rw [intSurvProb_zero_eq_sum_walkMaxPmf_mul_stepCdf hX hY hXY hidX hidY hm,
      Complex.ofReal_sum, exactPhiRec_zero_eq_sum α hF0 (Complex.ofReal_ne_zero.2 hf),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [Complex.ofReal_mul, hpi c, mul_assoc]
  | succ k =>
    rw [intSurvProb_succ_eq_sum_walkMaxPmf P hmX hmY k, Complex.ofReal_sum, exactPhiRec_succ,
      Finset.mul_sum]
    exact sum_range_eq_sum_filter_fin (Nat.le_of_succ_le_succ hu) _ _ fun c _ ↦ hpi c

/-- Closed-form formula for `intSurvProb P X Y 0` ($\varphi(0)$). -/
theorem thm_exact_intSurvProb_zero (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P) (hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ n + 1) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P)
    {α : Fin n → ℂ} (hnorm : ∀ i, ‖α i‖ ≤ 1) (h0 : ∀ i, α i ≠ 0) (h1 : ∀ i, α i ≠ 1)
    (hroot : ∀ i, natPgf P (X 0) (α i) * natPgf P (Y 0) (α i)⁻¹ = 1)
    (hpair : Pairwise fun i j ↦ α i ≠ α j) (hf : stepPmf P (X 0) (Y 0) (-(n + 1 : ℤ)) ≠ 0) :
    (intSurvProb P X Y 0 : ℂ) =
      ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ) * ((-1 : ℂ) ^ n / ∏ j : Fin n, (α j - 1)) :=
  by simpa only [exactPhiRec_zero] using thm_exact_intSurvProb hX hY hXY hidX hidY hm hintX hnet
       hnorm h0 h1 hroot hpair hf (Nat.zero_le (n + 1))

/-- Closed-form formula for `intSurvProb P X Y 1` ($\varphi(1)$). -/
theorem thm_exact_intSurvProb_one (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P) (hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ n + 1) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P)
    {α : Fin n → ℂ} (hnorm : ∀ i, ‖α i‖ ≤ 1) (h0 : ∀ i, α i ≠ 0) (h1 : ∀ i, α i ≠ 1)
    (hroot : ∀ i, natPgf P (X 0) (α i) * natPgf P (Y 0) (α i)⁻¹ = 1)
    (hpair : Pairwise fun i j ↦ α i ≠ α j) (hf : stepPmf P (X 0) (Y 0) (-(n + 1 : ℤ)) ≠ 0) :
    (intSurvProb P X Y 1 : ℂ) = ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ) *
      ((1 / (stepPmf P (X 0) (Y 0) (-(n + 1 : ℤ)) : ℂ)) * ∏ j : Fin n, (α j / (α j - 1))) := by
  simpa only [exactPhiRec_one] using thm_exact_intSurvProb hX hY hXY hidX hidY hm hintX hnet
    hnorm h0 h1 hroot hpair hf (Nat.le_add_left 1 n)

/-- Explicit single-factor formula for `intSurvProb P X Y 2` ($\varphi(2)$) when `1 ≤ n`. -/
theorem thm_exact_intSurvProb_two (hn : 1 ≤ n) (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P) (hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ n + 1) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P)
    {α : Fin n → ℂ} (hnorm : ∀ i, ‖α i‖ ≤ 1) (h0 : ∀ i, α i ≠ 0) (h1 : ∀ i, α i ≠ 1)
    (hroot : ∀ i, natPgf P (X 0) (α i) * natPgf P (Y 0) (α i)⁻¹ = 1)
    (hpair : Pairwise fun i j ↦ α i ≠ α j) (hf : stepPmf P (X 0) (Y 0) (-(n + 1 : ℤ)) ≠ 0) :
    let fC : ℤ → ℂ := fun k ↦ (stepPmf P (X 0) (Y 0) k : ℂ)
    let FC : ℤ → ℂ := fun k ↦ (stepCdf P (X 0) (Y 0) k : ℂ)
    (intSurvProb P X Y 2 : ℂ) = ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ) *
      (-(FC (-(n + 1 : ℤ) + 1) / fC (-(n + 1 : ℤ))) * exactPhiRec fC FC α 1 +
        (1 / (fC (-(n + 1 : ℤ)) * ∏ j : Fin n, (α j - 1))) *
          (∏ j : Fin n, α j - (Finset.univ.val.map α).esymm (n - 1))) := by
  intro fC FC
  have h := thm_exact_intSurvProb hX hY hXY hidX hidY hm hintX hnet hnorm h0 h1 hroot hpair hf
    (Nat.succ_le_succ hn)
  rwa [exactPhiRec_two hn] at h

/-- Explicit single-factor formula for `intSurvProb P X Y 3` ($\varphi(3)$) when `2 ≤ n`. -/
theorem thm_exact_intSurvProb_three (hn : 2 ≤ n) (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P) (hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ n + 1) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P)
    {α : Fin n → ℂ} (hnorm : ∀ i, ‖α i‖ ≤ 1) (h0 : ∀ i, α i ≠ 0) (h1 : ∀ i, α i ≠ 1)
    (hroot : ∀ i, natPgf P (X 0) (α i) * natPgf P (Y 0) (α i)⁻¹ = 1)
    (hpair : Pairwise fun i j ↦ α i ≠ α j) (hf : stepPmf P (X 0) (Y 0) (-(n + 1 : ℤ)) ≠ 0) :
    let fC : ℤ → ℂ := fun k ↦ (stepPmf P (X 0) (Y 0) k : ℂ)
    let FC : ℤ → ℂ := fun k ↦ (stepCdf P (X 0) (Y 0) k : ℂ)
    (intSurvProb P X Y 3 : ℂ) = ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ) *
      (-(FC (-(n + 1 : ℤ) + 1) / fC (-(n + 1 : ℤ))) * exactPhiRec fC FC α 2 -
        (FC (-(n + 1 : ℤ) + 2) / fC (-(n + 1 : ℤ))) * exactPhiRec fC FC α 1 +
        (1 / (fC (-(n + 1 : ℤ)) * ∏ j : Fin n, (α j - 1))) *
          (∏ j : Fin n, α j - (Finset.univ.val.map α).esymm (n - 1) +
            (Finset.univ.val.map α).esymm (n - 2))) := by
  intro fC FC
  have h := thm_exact_intSurvProb hX hY hXY hidX hidY hm hintX hnet hnorm h0 h1 hroot hpair hf
    (Nat.succ_le_succ hn)
  rwa [exactPhiRec_three hn] at h

/-- Explicit single-factor formula for `intSurvProb P X Y (n + 1)` ($\varphi(m)$). -/
theorem thm_exact_intSurvProb_succ_last (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P) (hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ n + 1) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P)
    {α : Fin n → ℂ} (hnorm : ∀ i, ‖α i‖ ≤ 1) (h0 : ∀ i, α i ≠ 0) (h1 : ∀ i, α i ≠ 1)
    (hroot : ∀ i, natPgf P (X 0) (α i) * natPgf P (Y 0) (α i)⁻¹ = 1)
    (hpair : Pairwise fun i j ↦ α i ≠ α j) (hf : stepPmf P (X 0) (Y 0) (-(n + 1 : ℤ)) ≠ 0) :
    let fC : ℤ → ℂ := fun k ↦ (stepPmf P (X 0) (Y 0) k : ℂ)
    let FC : ℤ → ℂ := fun k ↦ (stepCdf P (X 0) (Y 0) k : ℂ)
    (intSurvProb P X Y (n + 1) : ℂ) = ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ) *
      (-(1 / fC (-(n + 1 : ℤ))) * ∑ i ∈ Finset.Icc 1 n, FC (-(i : ℤ)) * exactPhiRec fC FC α i +
        (1 / (fC (-(n + 1 : ℤ)) * ∏ j : Fin n, (α j - 1))) * ∑ c : Fin (n + 1),
          (-1 : ℂ) ^ (c : ℕ) * (Finset.univ.val.map α).esymm (n - (c : ℕ))) := by
  intro fC FC
  have h := thm_exact_intSurvProb hX hY hXY hidX hidY hm hintX hnet hnorm h0 h1 hroot hpair hf
    le_rfl
  rwa [exactPhiRec_succ_last] at h

/-- Forward recurrence for `intSurvProb P X Y u` for all `n + 1 ≤ u`. -/
theorem thm_exact_intSurvProb_recurrence (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P) (hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ n + 1)
    (hf : stepPmf P (X 0) (Y 0) (-(n + 1 : ℤ)) ≠ 0) {u : ℕ} (hu : n + 1 ≤ u) :
    intSurvProb P X Y u = (1 / stepPmf P (X 0) (Y 0) (-(n + 1 : ℤ))) *
      (intSurvProb P X Y (u - (n + 1)) - ∑ i ∈ Finset.Icc 1 (u - 1),
        intSurvProb P X Y i * stepPmf P (X 0) (Y 0) ((u : ℤ) - (n + 1 : ℤ) - (i : ℤ))) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    intSurvProb_recurrence_eq P hX hY hXY hidX hidY hm hu (by omega)
      (by simpa only [Nat.cast_add, Nat.cast_one] using hf)

/-- Complete statement of the exact ultimate survival probability theorem for `n` distinct simple
roots in the punctured closed unit disk, uniting the walk-maximum solution, initial survival values
for `0 ≤ u ≤ n + 1`, and the forward recurrence for `n + 1 ≤ u`. -/
theorem thm_exact (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P) (hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ n + 1) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P)
    {α : Fin n → ℂ} (hnorm : ∀ i, ‖α i‖ ≤ 1) (h0 : ∀ i, α i ≠ 0) (h1 : ∀ i, α i ≠ 1)
    (hroot : ∀ i, natPgf P (X 0) (α i) * natPgf P (Y 0) (α i)⁻¹ = 1)
    (hpair : Pairwise fun i j ↦ α i ≠ α j) (hf : stepPmf P (X 0) (Y 0) (-(n + 1 : ℤ)) ≠ 0) :
    let fC : ℤ → ℂ := fun k ↦ (stepPmf P (X 0) (Y 0) k : ℂ)
    let FC : ℤ → ℂ := fun k ↦ (stepCdf P (X 0) (Y 0) k : ℂ)
    let dC : ℂ := ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ)
    (∀ c : Fin (n + 1), (walkMaxPmf P X Y c : ℂ) = dC * exactPiRec fC FC α c) ∧
    (∀ u ≤ n + 1, (intSurvProb P X Y u : ℂ) = dC * exactPhiRec fC FC α u) ∧
    (∀ u, n + 1 ≤ u → intSurvProb P X Y u = (1 / stepPmf P (X 0) (Y 0) (-(n + 1 : ℤ))) *
      (intSurvProb P X Y (u - (n + 1)) - ∑ i ∈ Finset.Icc 1 (u - 1),
        intSurvProb P X Y i * stepPmf P (X 0) (Y 0) ((u : ℤ) - (n + 1 : ℤ) - (i : ℤ)))) :=
  ⟨thm_exact_walkMaxPmf hX hY hXY hidX hidY hm hintX hnet hnorm h0 h1 hroot hpair hf,
    fun _ hu ↦ thm_exact_intSurvProb hX hY hXY hidX hidY hm hintX hnet hnorm h0 h1 hroot hpair
      hf hu,
    fun _ hu ↦ thm_exact_intSurvProb_recurrence hX hY hXY hidX hidY hm hf hu⟩

end SimpleRootSystem

end ExactSurvival

/-! ### 2. Counterexample to the Printed Product Factor -/

section ProductFactorCounterexample

private lemma twoNinths_add_sevenNinths : (2 / 9 : ℝ≥0∞) + 7 / 9 = 1 := by
  rw [← ENNReal.add_div]; norm_num; exact ENNReal.div_self (by norm_num) (by norm_num)

/-- Rational `Measure.infinitePi` counterexample (`n = 2`, so `m = 3`, `Y_k ≡ 3`, `X_k ∈ {0, 1}`
with weights `2 / 9` and `7 / 9`, simple distinct roots `α = ![-1 / 3, -2 / 3]`) showing that
`intSurvProb P X Y 2 = 1` agrees with `thm_exact_intSurvProb_two`, whereas the printed product
factor `∏ j, (1 / f(-m)) / (α_j - 1)` evaluates to `81 / 4 ≠ 1`. -/
theorem thm_exact_product_factor_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : ℕ → Ω → ℕ) (α : Fin 2 → ℂ),
      iIndepFun X P ∧ iIndepFun Y P ∧ IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P ∧
      (∀ k, IdentDistrib (X k) (X 0) P P) ∧ (∀ k, IdentDistrib (Y k) (Y 0) P P) ∧
      (∀ᵐ ω ∂P, Y 0 ω ≤ 3) ∧ Integrable (fun ω ↦ (X 0 ω : ℝ)) P ∧
      0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P ∧
      (∀ i, ‖α i‖ < 1 ∧ α i ≠ 0 ∧ α i ≠ 1) ∧
      (∀ i, natPgf P (X 0) (α i) * natPgf P (Y 0) (α i)⁻¹ = 1) ∧
      (Pairwise fun i j ↦ α i ≠ α j) ∧ 0 < stepPmf P (X 0) (Y 0) (-3) ∧ intSurvProb P X Y 2 = 1 ∧
      (let fC : ℤ → ℂ := fun k ↦ (stepPmf P (X 0) (Y 0) k : ℂ)
       let FC : ℤ → ℂ := fun k ↦ (stepCdf P (X 0) (Y 0) k : ℂ)
       let dC : ℂ := ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ)
       dC * exactPhiRec fC FC α 2 = 1 ∧
       dC * (-(FC (-2) / fC (-3)) * exactPhiRec fC FC α 1 +
         (∏ j : Fin 2, ((1 / fC (-3)) / (α j - 1))) *
           (∏ j : Fin 2, α j - (Finset.univ.val.map α).esymm 1)) = 81 / 4 ∧
       dC * (-(FC (-2) / fC (-3)) * exactPhiRec fC FC α 1 +
         (∏ j : Fin 2, ((1 / fC (-3)) / (α j - 1))) *
           (∏ j : Fin 2, α j - (Finset.univ.val.map α).esymm 1)) ≠ (intSurvProb P X Y 2 : ℂ)) := by
  let pmfX := twoPointNatPmf 0 1 (by decide) (2 / 9) (7 / 9) twoNinths_add_sevenNinths
  let pmfY : PMF ℕ := PMF.pure 3
  let PX : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ pmfX.toMeasure
  let PY : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ pmfY.toMeasure
  let P : Measure ((ℕ → ℕ) × (ℕ → ℕ)) := PX.prod PY
  let X : ℕ → (ℕ → ℕ) × (ℕ → ℕ) → ℕ := fun k ω ↦ ω.1 k
  let Y : ℕ → (ℕ → ℕ) × (ℕ → ℕ) → ℕ := fun k ω ↦ ω.2 k
  let α : Fin 2 → ℂ := ![(-1 / 3 : ℂ), (-2 / 3 : ℂ)]
  have hmX (k : ℕ) : Measurable (X k) := (measurable_pi_apply k).comp measurable_fst
  have hmY (k : ℕ) : Measurable (Y k) := (measurable_pi_apply k).comp measurable_snd
  have hmapX (k : ℕ) : P.map (X k) = pmfX.toMeasure := by
    change P.map ((fun x : ℕ → ℕ ↦ x k) ∘ Prod.fst) = pmfX.toMeasure
    rw [← Measure.map_map (measurable_pi_apply k) measurable_fst,
      measurePreserving_fst.map_eq, Measure.infinitePi_map_eval]
  have hmapY (k : ℕ) : P.map (Y k) = pmfY.toMeasure := by
    change P.map ((fun y : ℕ → ℕ ↦ y k) ∘ Prod.snd) = pmfY.toMeasure
    rw [← Measure.map_map (measurable_pi_apply k) measurable_snd,
      measurePreserving_snd.map_eq, Measure.infinitePi_map_eval]
  have hX : iIndepFun X P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun k ↦ (hmX k).aemeasurable,
      measurePreserving_fst.map_eq,
      show (fun k ↦ P.map (X k)) = fun _ ↦ pmfX.toMeasure from funext hmapX]
  have hY : iIndepFun Y P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun k ↦ (hmY k).aemeasurable,
      measurePreserving_snd.map_eq,
      show (fun k ↦ P.map (Y k)) = fun _ ↦ pmfY.toMeasure from funext hmapY]
  have hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P :=
    indepFun_prod measurable_id measurable_id
  have hidX (k : ℕ) : IdentDistrib (X k) (X 0) P P :=
    ⟨(hmX k).aemeasurable, (hmX 0).aemeasurable, by rw [hmapX k, hmapX 0]⟩
  have hidY (k : ℕ) : IdentDistrib (Y k) (Y 0) P P :=
    ⟨(hmY k).aemeasurable, (hmY 0).aemeasurable, by rw [hmapY k, hmapY 0]⟩
  have hsuppX (k : ℕ) : ∀ᵐ ω ∂P, X k ω = 0 ∨ X k ω = 1 :=
    (measurePreserving_fst (μ := PX) (ν := PY)).quasiMeasurePreserving.ae
      (ae_mem_twoPoint_infinitePi (by decide) twoNinths_add_sevenNinths k)
  have hsuppY (k : ℕ) : ∀ᵐ ω ∂P, Y k ω = 3 := by
    rw [ae_iff]; change P (Y k ⁻¹' {3}ᶜ) = 0
    rw [← Measure.map_apply (hmY k) (measurableSet_singleton 3).compl, hmapY k]; simp [pmfY]
  have hm3 : ∀ᵐ ω ∂P, Y 0 ω ≤ 3 := (hsuppY 0).mono fun _ h ↦ h.le
  have hXle1 : ∀ᵐ ω ∂P, X 0 ω ≤ 1 := (hsuppX 0).mono fun _ h ↦ by rcases h with h | h <;> omega
  have hm_cast0 : Measurable (fun x : ℕ → ℕ ↦ (x 0 : ℝ)) :=
    (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp (measurable_pi_apply 0)
  obtain ⟨_, hEPX⟩ := twoPointNatPmf_integral_cast (a := 0) (b := 1) (by decide)
    twoNinths_add_sevenNinths
  have hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P :=
    (integrable_map_measure hm_cast0.aestronglyMeasurable measurable_fst.aemeasurable).1
      (by rwa [measurePreserving_fst.map_eq])
  have hintY : Integrable (fun ω ↦ (Y 0 ω : ℝ)) P :=
    (integrable_const (3 : ℝ)).congr ((hsuppY 0).mono fun _ h ↦ by simp [h])
  have hEX : ∫ ω, (X 0 ω : ℝ) ∂P = 7 / 9 := by
    have h := integral_map (μ := P) measurable_fst.aemeasurable hm_cast0.aestronglyMeasurable
    rw [measurePreserving_fst.map_eq, hEPX] at h
    exact h.symm.trans (by norm_num [ENNReal.toReal_div])
  have hEY : ∫ ω, (Y 0 ω : ℝ) ∂P = 3 := by
    rw [integral_congr_ae ((hsuppY 0).mono fun _ h ↦ by simp [h] :
      (fun ω ↦ (Y 0 ω : ℝ)) =ᵐ[P] fun _ ↦ (3 : ℝ)), integral_const, probReal_univ, one_smul]
  have hd_val : ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P = 20 / 9 := by
    rw [integral_sub hintY hintX, hEY, hEX]; norm_num
  have hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P := by rw [hd_val]; norm_num
  have hpX (k : ℕ) : P.real {ω | X 0 ω = k} = (pmfX k).toReal := by
    rw [measureReal_def]; change (P (X 0 ⁻¹' {k})).toReal = _
    rw [← Measure.map_apply (hmX 0) (measurableSet_singleton k), hmapX 0,
      pmfX.toMeasure_apply_singleton k (measurableSet_singleton k)]
  have hpY (k : ℕ) : P.real {ω | Y 0 ω = k} = (pmfY k).toReal := by
    rw [measureReal_def]; change (P (Y 0 ⁻¹' {k})).toReal = _
    rw [← Measure.map_apply (hmY 0) (measurableSet_singleton k), hmapY 0,
      pmfY.toMeasure_apply_singleton k (measurableSet_singleton k)]
  have hα_props : ∀ i : Fin 2, ‖α i‖ < 1 ∧ α i ≠ 0 ∧ α i ≠ 1 := fun i ↦ by
    fin_cases i <;> simp [α] <;> norm_num
  have hpair : Pairwise fun i j : Fin 2 ↦ α i ≠ α j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [α]
  have hcl_poly : ∀ z : ℂ, clearedStepGenFun P (X 0) (Y 0) 3 z - z ^ 3 =
      -(z - 1) * (z + 1 / 3) * (z + 2 / 3) := fun z ↦ by
    rw [clearedStepGenFun_def, natPgf_eq_sum_of_ae_le hXle1 z]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hpX, hpY,
      pmfX, pmfY, twoPointNatPmf_apply, PMF.pure_apply]; norm_num [ENNReal.toReal_div]; ring
  have hroot : ∀ i : Fin 2, natPgf P (X 0) (α i) * natPgf P (Y 0) (α i)⁻¹ = 1 := fun i ↦
    (mul_natPgf_inv_eq_one_iff hm3 (hα_props i).2.1).2 <| sub_eq_zero.1 <| by
      rw [hcl_poly]; fin_cases i <;> simp [α] <;> norm_num
  have hf3 : stepPmf P (X 0) (Y 0) (-3) = 2 / 9 := by
    have hset : ({ω | (X 0 ω : ℤ) - (Y 0 ω : ℤ) = -3} : Set _) =ᵐ[P] {ω | X 0 ω = 0} :=
      eventuallyEqSet_iff.2 (((hsuppX 0).and (hsuppY 0)).mono fun ω ⟨hx, hy⟩ ↦ by
        change ((X 0 ω : ℤ) - (Y 0 ω : ℤ) = -3) ↔ X 0 ω = 0; rcases hx with hx | hx <;> omega)
    rw [stepPmf_def, measureReal_congr hset, hpX 0]; simp [pmfX, ENNReal.toReal_div]
  have hf2 : stepPmf P (X 0) (Y 0) (-2) = 7 / 9 := by
    have hset : ({ω | (X 0 ω : ℤ) - (Y 0 ω : ℤ) = -2} : Set _) =ᵐ[P] {ω | X 0 ω = 1} :=
      eventuallyEqSet_iff.2 (((hsuppX 0).and (hsuppY 0)).mono fun ω ⟨hx, hy⟩ ↦ by
        change ((X 0 ω : ℤ) - (Y 0 ω : ℤ) = -2) ↔ X 0 ω = 1; rcases hx with hx | hx <;> omega)
    rw [stepPmf_def, measureReal_congr hset, hpX 1]; simp [pmfX, ENNReal.toReal_div]
  have hF2 : stepCdf P (X 0) (Y 0) (-2) = 1 := by
    rw [stepCdf_eq_sum_stepPmf (hmX 0).aemeasurable (hmY 0).aemeasurable hm3]
    simp only [Nat.cast_ofNat]
    rw [show Finset.Icc (-3 : ℤ) (-2) = {-3, -2} by decide, Finset.sum_pair (by decide), hf3, hf2]
    norm_num
  have hphi2 : intSurvProb P X Y 2 = 1 := by
    rw [intSurvProb_def, ← probReal_univ (μ := P)]
    refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [ae_all_iff.2 hsuppX, ae_all_iff.2 hsuppY] with ω hωX hωY
    simp only [Set.mem_univ, iff_true]; intro k
    exact (Finset.sum_nonpos fun i _ ↦ by
      rcases hωX i with hx | hx <;> have hy := hωY i <;> omega).trans_lt (by norm_num)
  have hcorr : ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ) *
      exactPhiRec (fun k : ℤ ↦ (stepPmf P (X 0) (Y 0) k : ℂ))
        (fun k : ℤ ↦ (stepCdf P (X 0) (Y 0) k : ℂ)) α 2 = 1 := by
    have h := thm_exact_intSurvProb (n := 2) hX hY hXY hidX hidY hm3 hintX hnet
      (fun i ↦ (hα_props i).1.le) (fun i ↦ (hα_props i).2.1) (fun i ↦ (hα_props i).2.2)
      hroot hpair (by simp [hf3]) (by decide : 2 ≤ 2 + 1)
    rw [hphi2, Complex.ofReal_one] at h; exact h.symm
  have hesymm1 : (Finset.univ.val.map α).esymm 1 = -1 := by
    rw [Multiset.esymm_one]; change ((Finset.univ : Finset (Fin 2)).sum α) = -1
    rw [Fin.sum_univ_two]; simp; norm_num
  have hprod_eval : ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ) *
      (-((stepCdf P (X 0) (Y 0) (-2) : ℂ) / (stepPmf P (X 0) (Y 0) (-3) : ℂ)) *
        exactPhiRec (fun k : ℤ ↦ (stepPmf P (X 0) (Y 0) k : ℂ))
          (fun k : ℤ ↦ (stepCdf P (X 0) (Y 0) k : ℂ)) α 1 +
        (∏ j : Fin 2, ((1 / (stepPmf P (X 0) (Y 0) (-3) : ℂ)) / (α j - 1))) *
          (∏ j : Fin 2, α j - (Finset.univ.val.map α).esymm 1)) = 81 / 4 := by
    rw [exactPhiRec_one, show (-(((2 : ℕ) : ℤ) + 1)) = (-3 : ℤ) by norm_num, hd_val, hf3, hF2,
      hesymm1, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  refine ⟨(ℕ → ℕ) × (ℕ → ℕ), inferInstance, P, inferInstance, X, Y, α, hX, hY, hXY, hidX, hidY,
    hm3, hintX, hnet, hα_props, hroot, hpair, by rw [hf3]; norm_num, hphi2,
    ⟨hcorr, hprod_eval, by rw [hprod_eval, hphi2]; norm_num⟩⟩

end ProductFactorCounterexample

/-! ### 3. Probabilistic Confluent Multiple-Root System and Zero-Column Degeneracy -/

section ConfluentAndDegeneracy

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Probabilistic confluent linear system replacing repeated-root rows with iterated polynomial
derivatives while preserving the net-profit terminal row. -/
theorem confluentSystemMatrix_mulVec_walkMaxPmf {P : Measure Ω} {X Y : ℕ → Ω → ℕ} {g n : ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P) (hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ n + 1) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P)
    {β : Fin g → ℂ} {mult : Fin g → ℕ} (hβ : ∀ r, ‖β r‖ ≤ 1 ∧ β r ≠ 0 ∧ β r ≠ 1)
    (hroot : ∀ r, natPgf P (X 0) (β r) * natPgf P (Y 0) (β r)⁻¹ = 1)
    (hana : ∀ r, AnalyticAt ℂ (fun z ↦ clearedStepGenFun P (X 0) (Y 0) (n + 1) z - z ^ (n + 1))
      (β r))
    (hmult : ∀ r, mult r ≤
      analyticOrderNatAt (fun z ↦ clearedStepGenFun P (X 0) (Y 0) (n + 1) z - z ^ (n + 1))
        (β r)) :
    confluentSystemMatrix (n := n) (fun k : ℤ ↦ (stepPmf P (X 0) (Y 0) k : ℂ))
        (fun k : ℤ ↦ (stepCdf P (X 0) (Y 0) k : ℂ)) β mult *ᵥ
      (fun c : Fin (n + 1) ↦ (walkMaxPmf P X Y c : ℂ)) =
      Pi.single (Sum.inr ()) ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ) := by
  ext row; rw [Matrix.mulVec, dotProduct]
  rcases row with ⟨r, d⟩ | ⟨⟩
  · rw [Pi.single_eq_of_ne (by simp)]
    have h0 := cor_one_poly_iterate_derivative_root hX hY hXY hidX hidY hm hintX hnet (hβ r).1
      (hβ r).2.1 (hβ r).2.2 (hroot r) (hana r) (d.2.trans_le (hmult r))
    rw [← h0, ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [confluentSystemMatrix_inl_eq_eval_iterate_derivative, mul_comm]; congr 3
    rw [show n - (c : ℕ) + 1 = n + 1 - (c : ℕ) by omega, Nat.cast_add, Nat.cast_one]
  · rw [Pi.single_eq_same, ← thm_main_eq2 hX hY hXY hidX hidY hm hintX hnet,
      Complex.ofReal_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [confluentSystemMatrix_inr, Complex.ofReal_mul, Complex.ofReal_sum, mul_comm]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl

/-- Exact recursive walk-maximum solution `confluentPiRec` for the multiple-root system when the
distinct roots `β` have positive multiplicities summing to `n` and `f(-(n + 1)) ≠ 0`. -/
theorem thm_confluent_walkMaxPmf {P : Measure Ω} {X Y : ℕ → Ω → ℕ} {g n : ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P) (hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ n + 1) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) {β : Fin g → ℂ} {mult : Fin g → ℕ}
    (hsum : ∑ r, mult r = n) (hpos : ∀ r, 1 ≤ mult r) (hpair : Pairwise fun i j ↦ β i ≠ β j)
    (hβ : ∀ r, ‖β r‖ ≤ 1 ∧ β r ≠ 0 ∧ β r ≠ 1)
    (hroot : ∀ r, natPgf P (X 0) (β r) * natPgf P (Y 0) (β r)⁻¹ = 1)
    (hana : ∀ r, AnalyticAt ℂ (fun z ↦ clearedStepGenFun P (X 0) (Y 0) (n + 1) z - z ^ (n + 1))
      (β r))
    (hmult : ∀ r, mult r ≤
      analyticOrderNatAt (fun z ↦ clearedStepGenFun P (X 0) (Y 0) (n + 1) z - z ^ (n + 1))
        (β r))
    (hf : stepPmf P (X 0) (Y 0) (-(n + 1 : ℤ)) ≠ 0) (c : Fin (n + 1)) :
    (walkMaxPmf P X Y c : ℂ) = ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ) *
      confluentPiRec (fun k : ℤ ↦ (stepPmf P (X 0) (Y 0) k : ℂ))
        (fun k : ℤ ↦ (stepCdf P (X 0) (Y 0) k : ℂ)) β mult c := by
  have := hX.isProbabilityMeasure
  have hsys := confluentSystemMatrix_mulVec_walkMaxPmf hX hY hXY hidX hidY hm hintX hnet hβ
    hroot hana hmult
  exact congr_fun ((confluentSystemMatrix_mulVec_eq_single_iff β mult hsum hpos hpair
    (fun r ↦ (hβ r).2.2) (stepCdf_complex_rel (hidX 0).aemeasurable_fst (hidY 0).aemeasurable_fst
      hm) (Complex.ofReal_ne_zero.2 hf) _ _).1 hsys) c

/-- Exact initial ultimate survival probabilities `intSurvProb P X Y u` (`0 ≤ u ≤ n + 1`) in terms
of `confluentPiRec` under multiple generating-function roots. -/
theorem thm_confluent_intSurvProb {P : Measure Ω} {X Y : ℕ → Ω → ℕ} {g n : ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P) (hidY : ∀ k, IdentDistrib (Y k) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ n + 1) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) {β : Fin g → ℂ} {mult : Fin g → ℕ}
    (hsum : ∑ r, mult r = n) (hpos : ∀ r, 1 ≤ mult r) (hpair : Pairwise fun i j ↦ β i ≠ β j)
    (hβ : ∀ r, ‖β r‖ ≤ 1 ∧ β r ≠ 0 ∧ β r ≠ 1)
    (hroot : ∀ r, natPgf P (X 0) (β r) * natPgf P (Y 0) (β r)⁻¹ = 1)
    (hana : ∀ r, AnalyticAt ℂ (fun z ↦ clearedStepGenFun P (X 0) (Y 0) (n + 1) z - z ^ (n + 1))
      (β r))
    (hmult : ∀ r, mult r ≤
      analyticOrderNatAt (fun z ↦ clearedStepGenFun P (X 0) (Y 0) (n + 1) z - z ^ (n + 1))
        (β r))
    (hf : stepPmf P (X 0) (Y 0) (-(n + 1 : ℤ)) ≠ 0) :
    let fC : ℤ → ℂ := fun k ↦ (stepPmf P (X 0) (Y 0) k : ℂ)
    let FC : ℤ → ℂ := fun k ↦ (stepCdf P (X 0) (Y 0) k : ℂ)
    let dC : ℂ := ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ)
    (intSurvProb P X Y 0 : ℂ) =
        dC * ∑ c : Fin (n + 1), confluentPiRec fC FC β mult c * FC (-1 - (c : ℤ)) ∧
      ∀ k ≤ n, (intSurvProb P X Y (k + 1) : ℂ) =
        dC * ∑ c ∈ Finset.univ.filter (fun c : Fin (n + 1) ↦ (c : ℕ) ≤ k),
          confluentPiRec fC FC β mult c := by
  have := hX.isProbabilityMeasure
  have hmX : ∀ k, AEMeasurable (X k) P := fun k ↦ (hidX k).aemeasurable_fst
  have hmY : ∀ k, AEMeasurable (Y k) P := fun k ↦ (hidY k).aemeasurable_fst
  have hpi := thm_confluent_walkMaxPmf hX hY hXY hidX hidY hm hintX hnet hsum hpos hpair hβ hroot
    hana hmult hf
  intro fC FC dC; refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [intSurvProb_zero_eq_sum_walkMaxPmf_mul_stepCdf hX hY hXY hidX hidY hm,
      Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [Complex.ofReal_mul, hpi c, mul_assoc]
  · rw [intSurvProb_succ_eq_sum_walkMaxPmf P hmX hmY k, Complex.ofReal_sum, Finset.mul_sum]
    exact sum_range_eq_sum_filter_fin hk _ _ fun c _ ↦ hpi c

/-- Probabilistic zero-column degeneracy: if `i ≤ X` and `Y ≤ n + 1` almost surely, then every
column `c` of `survivalSystemMatrix` with `n + 1 - i ≤ c` vanishes identically, and when `1 ≤ i`
the determinant vanishes. -/
theorem prob_survivalSystemMatrix_col_eq_zero {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → ℕ} {n i : ℕ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXi : ∀ᵐ ω ∂P, i ≤ X ω) (hm : ∀ᵐ ω ∂P, Y ω ≤ n + 1) (α : Fin n → ℂ) :
    let fC : ℤ → ℂ := fun k ↦ (stepPmf P X Y k : ℂ)
    let FC : ℤ → ℂ := fun k ↦ (stepCdf P X Y k : ℂ)
    (∀ c : Fin (n + 1), n + 1 - i ≤ (c : ℕ) → ∀ r : Fin (n + 1),
      survivalSystemMatrix fC FC α r c = 0) ∧
    (1 ≤ i → (survivalSystemMatrix fC FC α).det = 0) := by
  have hf_zero : ∀ k < -(n + 1 : ℤ) + i, (stepPmf P X Y k : ℂ) = 0 := fun k hk ↦ by
    have h0 : P {ω | (X ω : ℤ) - (Y ω : ℤ) = k} = 0 :=
      measure_mono_null (s := {ω | (X ω : ℤ) - (Y ω : ℤ) = k})
        (t := {ω | ¬ (i ≤ X ω ∧ Y ω ≤ n + 1)})
        (fun ω (hω : (X ω : ℤ) - (Y ω : ℤ) = k) ⟨hx, hy⟩ ↦ by omega) (ae_iff.1 (hXi.and hm))
    simp [stepPmf_def, measureReal_def, h0]
  have hF := stepCdf_complex_rel hX hY hm
  exact ⟨fun _ hc r ↦ survivalSystemMatrix_col_eq_zero_of_forall_lt α hf_zero hF hc r,
    fun hi ↦ det_survivalSystemMatrix_eq_zero_of_forall_lt α hi hf_zero hF⟩

/-- If `m ≤ X_0` and `Y_0 ≤ m` almost surely (`X_0` integrable), then `E[Y_0 - X_0] ≤ 0` (violating
strict net profit); moreover, for mutually independent i.i.d. sequences `(X, Y)` that are not
almost surely equal, ultimate survival vanishes at every initial surplus `u`. -/
theorem prob_ae_ge_violates_net_profit {P : Measure Ω} {X Y : ℕ → Ω → ℕ} {m : ℕ}
    (hXm : ∀ᵐ ω ∂P, m ≤ X 0 ω) (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ m)
    (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) :
    ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P ≤ 0 ∧
      (iIndepFun X P → iIndepFun Y P →
        IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P →
        (∀ k, IdentDistrib (X k) (X 0) P P) → (∀ k, IdentDistrib (Y k) (Y 0) P P) →
        (¬ ∀ᵐ ω ∂P, X 0 ω = Y 0 ω) → ∀ u : ℕ, intSurvProb P X Y u = 0) := by
  have hae_np : ∀ᵐ ω ∂P, (Y 0 ω : ℝ) - (X 0 ω : ℝ) ≤ 0 :=
    (hXm.and hm).mono fun _ ⟨hx, hy⟩ ↦ sub_nonpos.2 (Nat.cast_le.2 (hy.trans hx))
  refine ⟨integral_nonpos_of_ae hae_np, fun hX hY hXY hidX hidY hnondeg u ↦ ?_⟩
  have := hX.isProbabilityMeasure
  have hm_cast : Measurable (fun k : ℕ ↦ (k : ℝ)) := measurable_of_countable _
  have hintY : Integrable (fun ω ↦ (Y 0 ω : ℝ)) P :=
    (integrable_const (m : ℝ)).mono'
      (hm_cast.comp_aemeasurable (hidY 0).aemeasurable_fst).aestronglyMeasurable
      (hm.mono fun _ hω ↦ by rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hω)
  have hdrift : 0 ≤ ∫ ω, ((X 0 ω : ℝ) - (Y 0 ω : ℝ)) ∂P :=
    integral_nonneg_of_ae ((hXm.and hm).mono fun _ ⟨hx, hy⟩ ↦
      sub_nonneg.2 (Nat.cast_le.2 (hy.trans hx)))
  have hnondegZ : ¬ ∀ᵐ ω ∂P, (X 0 ω : ℤ) = (Y 0 ω : ℤ) := fun hz ↦
    hnondeg (hz.mono fun _ h ↦ Int.ofNat.inj h)
  exact intSurvProb_eq_zero_of_nonneg_drift hX hY hXY hidX hidY hintX hintY hdrift hnondegZ u

end ConfluentAndDegeneracy

end Papers.arxiv_2306_16897
