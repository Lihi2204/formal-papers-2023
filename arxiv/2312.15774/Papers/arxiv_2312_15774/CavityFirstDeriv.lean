module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v2),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.InterpolationBase

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# First-Order Cavity Interpolation Derivative

This module defines the cavity interpolation derivative operator `nuTDerivGen` (and its $t = 0$
specialization `nuTZeroDeriv`) and proves differentiability of $\nu_t(f)$ on $(0, 1)$ via Gaussian
integration by parts (`hasDerivAt_nuT_gen`, `deriv_nuT_gen`, `lem_derivative_gen`).

## Main declarations

- **First-order cavity derivative**: `nuTDerivGen`, `nuTZeroDeriv`, `continuous_nuTDerivGen`,
  `nuTDerivGen_add`, `nuTDerivGen_const_mul`, `nuTDerivGen_neg`, `nuTDerivGen_sub`,
  `nuTDerivGen_finset_sum`, `hasDerivAt_nuT_gen`, `deriv_nuT_gen`, `lem_derivative_gen`.

## Source correspondence

- `main.tex` (`arXiv:2312.15774v2`):
  - Section 3 (`\label{lem:derivative}`, lines 568–575).
-/

public section

open Finset Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2312_15774

open ProbabilityTheory
open scoped Spin

/-! ### 1. Cavity Derivative Operator and Differentiability of `nuT` -/

/-- Explicit cavity interpolation derivative operator $\nu'_t(f)$ for an $n$-replica observable $f$
at general overlap parameters $(p, q)$, defined continuously for all $t \in \mathbb{R}$. -/
noncomputable def nuTDerivGen {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (f : (Fin n → Config N S) → ℝ) : ℝ :=
  (β ^ 2 / 2) * ∑ k : Fin n, ∑ l : Fin n, nuT hN β D h p q t (fun σ : Fin n → Config N S ↦
      lastSpinProd hN k l σ * (overlapMinus hN k l σ - targetOverlapGen p q k l) * f σ) -
    β ^ 2 * ∑ k : Fin n, ∑ l : Fin n, nuT hN β D h p q t (fun σ : Fin (n + n) → Config N S ↦
      lastSpinProd hN (Fin.castAdd n k) (Fin.natAdd n l) σ *
        (overlapMinus hN (Fin.castAdd n k) (Fin.natAdd n l) σ - q) * f (σ ∘ Fin.castAdd n)) +
    (β ^ 2 / 2) * (n : ℝ) * ((n : ℝ) + 1) * nuT hN β D h p q t (fun σ : Fin (n + 2) → Config N S ↦
      lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ *
        (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ - q) * f (σ ∘ Fin.castAdd 2)) -
    (β ^ 2 / 2) * (n : ℝ) * nuT hN β D h p q t (fun σ : Fin (n + 2) → Config N S ↦
      lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ *
        (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ - p) * f (σ ∘ Fin.castAdd 2))

theorem nuTDerivGen_def {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ) (f : (Fin n → Config N S) → ℝ) :
    nuTDerivGen hN β D h p q t f =
      (β ^ 2 / 2) * ∑ k : Fin n, ∑ l : Fin n, nuT hN β D h p q t (fun σ : Fin n → Config N S ↦
          lastSpinProd hN k l σ * (overlapMinus hN k l σ - targetOverlapGen p q k l) * f σ) -
        β ^ 2 * ∑ k : Fin n, ∑ l : Fin n, nuT hN β D h p q t (fun σ : Fin (n + n) → Config N S ↦
          lastSpinProd hN (Fin.castAdd n k) (Fin.natAdd n l) σ *
            (overlapMinus hN (Fin.castAdd n k) (Fin.natAdd n l) σ - q) * f (σ ∘ Fin.castAdd n)) +
        (β ^ 2 / 2) * (n : ℝ) * ((n : ℝ) + 1) * nuT hN β D h p q t
          (fun σ : Fin (n + 2) → Config N S ↦ lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ *
            (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ - q) * f (σ ∘ Fin.castAdd 2)) -
        (β ^ 2 / 2) * (n : ℝ) * nuT hN β D h p q t (fun σ : Fin (n + 2) → Config N S ↦
          lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ *
            (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ - p) * f (σ ∘ Fin.castAdd 2)) := by
  rfl

/-- Decoupled cavity derivative $\nu'_0(f) := \mathrm{nuTDerivGen}\;0\;f$ evaluated at $t = 0$. -/
noncomputable def nuTZeroDeriv {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ)
    (f : (Fin n → Config N S) → ℝ) : ℝ := nuTDerivGen hN β D h p q 0 f

theorem nuTZeroDeriv_def {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ) (f : (Fin n → Config N S) → ℝ) :
    nuTZeroDeriv hN β D h p q f = nuTDerivGen hN β D h p q 0 f := by rfl

/-- Continuity of $t \mapsto \mathrm{nuTDerivGen}\;t\;f$ on all of $\mathbb{R}$. -/
theorem continuous_nuTDerivGen {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ)
    (f : (Fin n → Config N S) → ℝ) : Continuous (fun t : ℝ ↦ nuTDerivGen hN β D h p q t f) := by
  unfold nuTDerivGen; have hc := @continuous_nuT N S; fun_prop

theorem nuTDerivGen_add {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (f₁ f₂ : (Fin n → Config N S) → ℝ) : nuTDerivGen hN β D h p q t (fun σ ↦ f₁ σ + f₂ σ) =
      nuTDerivGen hN β D h p q t f₁ + nuTDerivGen hN β D h p q t f₂ := by
  simp only [nuTDerivGen_def, mul_add, nuT_add, Finset.sum_add_distrib]; ring

theorem nuTDerivGen_const_mul {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t c : ℝ)
    (f : (Fin n → Config N S) → ℝ) :
    nuTDerivGen hN β D h p q t (fun σ ↦ c * f σ) = c * nuTDerivGen hN β D h p q t f := by
  have hm : ∀ {m : ℕ} (A : (Fin m → Config N S) → ℝ) (e : Fin n → Fin m),
      nuT hN β D h p q t (fun σ ↦ A σ * (c * f (σ ∘ e))) =
        c * nuT hN β D h p q t (fun σ ↦ A σ * f (σ ∘ e)) := fun A e ↦ by
    have : (fun σ : Fin _ → Config N S ↦ A σ * (c * f (σ ∘ e))) =
        fun σ ↦ c * (A σ * f (σ ∘ e)) := by ext σ; ring
    rw [this, nuT_const_mul]
  rw [nuTDerivGen_def, nuTDerivGen_def]
  have h1 := fun k l : Fin n ↦ hm (fun σ ↦
    lastSpinProd hN k l σ * (overlapMinus hN k l σ - targetOverlapGen p q k l)) id
  simp only [Function.comp_id] at h1; simp_rw [h1, hm, ← Finset.mul_sum]; ring

theorem nuTDerivGen_neg {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ) (f : (Fin n → Config N S) → ℝ) :
    nuTDerivGen hN β D h p q t (fun σ ↦ -f σ) = -nuTDerivGen hN β D h p q t f := by
  have : (fun σ : Fin n → Config N S ↦ -f σ) = fun σ ↦ (-1 : ℝ) * f σ := by ext σ; ring
  rw [this, nuTDerivGen_const_mul, neg_one_mul]

theorem nuTDerivGen_sub {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (f₁ f₂ : (Fin n → Config N S) → ℝ) : nuTDerivGen hN β D h p q t (fun σ ↦ f₁ σ - f₂ σ) =
      nuTDerivGen hN β D h p q t f₁ - nuTDerivGen hN β D h p q t f₂ := by
  simp only [sub_eq_add_neg, nuTDerivGen_add, nuTDerivGen_neg]

theorem nuTDerivGen_finset_sum {ι : Type*} {N S n : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (s : Finset ι) (f : ι → (Fin n → Config N S) → ℝ) :
    nuTDerivGen hN β D h p q t (fun σ ↦ ∑ i ∈ s, f i σ) =
      ∑ i ∈ s, nuTDerivGen hN β D h p q t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : (fun _ : Fin n → Config N S ↦ (0 : ℝ)) = fun σ ↦ (0 : ℝ) * (fun _ ↦ 0) σ := by
      ext; ring
    simp only [Finset.sum_empty]; rw [hz, nuTDerivGen_const_mul, zero_mul]
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [nuTDerivGen_add, ih]
private noncomputable def rawGibbs {N S m : ℕ} (H : Config N S → ℝ)
    (f : (Fin m → Config N S) → ℝ) : ℝ :=
  (∑ σ : Fin m → Config N S, f σ * ∏ k : Fin m, Real.exp (H (σ k))) /
    (∑ τ : Config N S, Real.exp (H τ)) ^ m
private lemma abs_rawGibbs_le_sum {N S m : ℕ} (H : Config N S → ℝ)
    (f : (Fin m → Config N S) → ℝ) : |rawGibbs H f| ≤ ∑ σ : Fin m → Config N S, |f σ| := by
  let Z := ∑ τ : Config N S, Real.exp (H τ)
  have hZ : 0 < Z := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hZpow : (∑ σ : Fin m → Config N S, ∏ k : Fin m, Real.exp (H (σ k))) = Z ^ m := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) (τ : Config N S) ↦ Real.exp (H τ))]; simp [Z]
  rw [rawGibbs, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
  have hw0 : 0 ≤ (∏ k : Fin m, Real.exp (H (σ k))) / Z ^ m :=
    div_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) (pow_nonneg hZ.le m)
  have htot : (∑ τ : Fin m → Config N S, (∏ k : Fin m, Real.exp (H (τ k))) / Z ^ m) = 1 := by
    rw [← Finset.sum_div, hZpow, div_self (pow_ne_zero m hZ.ne')]
  have hw1 : (∏ k : Fin m, Real.exp (H (σ k))) / Z ^ m ≤ 1 := htot ▸
    Finset.single_le_sum (f := fun τ : Fin m → Config N S ↦
        (∏ k : Fin m, Real.exp (H (τ k))) / Z ^ m)
      (fun τ _ ↦ div_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
        (pow_nonneg hZ.le m)) (Finset.mem_univ σ)
  rw [mul_div_assoc, abs_mul, abs_of_nonneg hw0]
  exact mul_le_of_le_one_right (abs_nonneg (f σ)) hw1
private lemma hasDerivAt_rawGibbs {N S m : ℕ} {H : ℝ → Config N S → ℝ}
    {H' : Config N S → ℝ} {x₀ : ℝ} (hH : ∀ τ : Config N S, HasDerivAt (fun x ↦ H x τ) (H' τ) x₀)
    (f : (Fin m → Config N S) → ℝ) : HasDerivAt (fun x ↦ rawGibbs (H x) f)
      ((∑ k : Fin m, rawGibbs (H x₀) (fun σ ↦ f σ * H' (σ k))) -
        (m : ℝ) * rawGibbs (H x₀) (fun σ : Fin (m + 1) → Config N S ↦
          f (σ ∘ Fin.castAdd 1) * H' (σ (Fin.natAdd m 0)))) x₀ := by
  let w : ℝ → Config N S → ℝ := fun x τ ↦ Real.exp (H x τ)
  let Z : ℝ → ℝ := fun x ↦ ∑ τ : Config N S, w x τ
  have hZ_ne : Z x₀ ≠ 0 := (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  have hprod : ∀ σ : Fin m → Config N S, HasDerivAt (fun x ↦ ∏ k : Fin m, w x (σ k))
      (∑ k : Fin m, H' (σ k) * ∏ j : Fin m, w x₀ (σ j)) x₀ := fun σ ↦ by
    have : (fun x ↦ ∏ k : Fin m, w x (σ k)) = fun x ↦ Real.exp (∑ k : Fin m, H x (σ k)) :=
      funext fun x ↦ (Real.exp_sum Finset.univ fun k ↦ H x (σ k)).symm
    rw [this]; refine (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hH (σ k)).exp.congr_deriv ?_
    rw [Real.exp_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hU := HasDerivAt.fun_sum fun σ (_ : σ ∈ Finset.univ) ↦ (hprod σ).const_mul (f σ)
  have hV : HasDerivAt (fun x ↦ Z x ^ m)
      ((m : ℝ) * Z x₀ ^ (m - 1) * ∑ τ : Config N S, w x₀ τ * H' τ) x₀ :=
    (hasDerivAt_pow m (Z x₀)).comp x₀ (HasDerivAt.fun_sum fun τ (_ : τ ∈ Finset.univ) ↦ (hH τ).exp)
  refine (hU.div hV (pow_ne_zero m hZ_ne)).congr_deriv ?_
  have hsplit : rawGibbs (H x₀) f * ((∑ τ, w x₀ τ * H' τ) / Z x₀) =
      rawGibbs (H x₀) (fun σ : Fin (m + 1) → Config N S ↦
        f (σ ∘ Fin.castAdd 1) * H' (σ (Fin.natAdd m 0))) := by
    rw [rawGibbs, rawGibbs, div_mul_div_comm, ← pow_succ]; congr 1
    let E : (Fin m → Config N S) × (Fin 1 → Config N S) ≃ (Fin (m + 1) → Config N S) :=
      (Equiv.sumArrowEquivProdArrow (Fin m) (Fin 1) (Config N S)).symm.trans
        (Equiv.arrowCongr finSumFinEquiv (Equiv.refl (Config N S)))
    have hu : (∑ τ : Config N S, w x₀ τ * H' τ) =
        ∑ σ₂ : Fin 1 → Config N S, H' (σ₂ 0) * ∏ j : Fin 1, w x₀ (σ₂ j) := by
      rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Config N S))]
      exact Finset.sum_congr rfl fun σ₂ _ ↦ by simp [mul_comm]
    rw [hu, ← Equiv.sum_comp E, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦ ?_
    have h1 : E (σ₁, σ₂) ∘ Fin.castAdd 1 = σ₁ := by
      ext i; simp [E, Equiv.arrowCongr_apply, finSumFinEquiv_symm_apply_castAdd]
    have h2 : E (σ₁, σ₂) (Fin.natAdd m 0) = σ₂ 0 := by
      simp [E, Equiv.arrowCongr_apply, finSumFinEquiv_symm_apply_natAdd]
    have hp : (∏ k : Fin (m + 1), w x₀ (E (σ₁, σ₂) k)) =
        (∏ i : Fin m, w x₀ (σ₁ i)) * (∏ j : Fin 1, w x₀ (σ₂ j)) := by
      rw [← Equiv.prod_comp finSumFinEquiv (fun k ↦ w x₀ (E (σ₁, σ₂) k)), Fintype.prod_sum_type]
      exact congrArg₂ _ (Finset.prod_congr rfl fun i _ ↦ by
          simp [E, Equiv.arrowCongr_apply, finSumFinEquiv_symm_apply_castAdd])
        (Finset.prod_congr rfl fun j _ ↦ by
          simp [E, Equiv.arrowCongr_apply, finSumFinEquiv_symm_apply_natAdd])
    rw [h1, h2, hp]; ring
  have hsum1 : (∑ σ : Fin m → Config N S,
        f σ * (∑ k : Fin m, H' (σ k) * ∏ j : Fin m, w x₀ (σ j))) / Z x₀ ^ m =
      ∑ k : Fin m, rawGibbs (H x₀) (fun σ ↦ f σ * H' (σ k)) := by
    simp_rw [rawGibbs, Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm, Finset.sum_div]
  rw [← hsplit, ← hsum1]; dsimp only [rawGibbs, w, Z]
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel]; field_simp [hZ_ne]; rw [pow_succ _ m]; ring
private lemma gaussian_ibp_rawGibbs {N S m : ℕ} (h₀ u : Config N S → ℝ)
    (ψ : (Fin m → Config N S) → ℝ) :
    ∫ y : ℝ, y * rawGibbs (fun τ ↦ h₀ τ + y * u τ) ψ ∂(gaussianReal 0 1) =
      ∫ y : ℝ, ((∑ l : Fin m, rawGibbs (fun τ ↦ h₀ τ + y * u τ) (fun σ ↦ ψ σ * u (σ l))) -
        (m : ℝ) * rawGibbs (fun τ ↦ h₀ τ + y * u τ) (fun σ : Fin (m + 1) → Config N S ↦
            ψ (σ ∘ Fin.castAdd 1) * u (σ (Fin.natAdd m 0)))) ∂(gaussianReal 0 1) := by
  let H : ℝ → Config N S → ℝ := fun y τ ↦ h₀ τ + y * u τ
  have hc : ∀ {k : ℕ} (g : (Fin k → Config N S) → ℝ), Continuous (fun y : ℝ ↦ rawGibbs (H y) g) :=
    fun g ↦ by
      unfold rawGibbs H
      exact Continuous.div (by fun_prop) (by fun_prop) fun _ ↦
        pow_ne_zero _ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ rawGibbs (H y) ψ)
      ((∑ l : Fin m, rawGibbs (H x) (fun σ ↦ ψ σ * u (σ l))) -
        (m : ℝ) * rawGibbs (H x) (fun σ : Fin (m + 1) → Config N S ↦
          ψ (σ ∘ Fin.castAdd 1) * u (σ (Fin.natAdd m 0)))) x := fun x ↦ hasDerivAt_rawGibbs
      (fun τ ↦ by simpa [H] using ((hasDerivAt_id x).mul_const (u τ)).const_add (h₀ τ)) ψ
  have hdeq := funext fun x ↦ (hd x).deriv
  have habs := TauCeti.Probability.integrable_abs_gaussianReal 0 1
  rw [TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun y ↦ rawGibbs (H y) ψ) (fun x ↦ (hd x).differentiableAt)
    ((habs.const_mul (∑ σ, |ψ σ|)).mono' (continuous_id.mul (hc ψ)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_rawGibbs_le_sum (H y) ψ) (abs_nonneg y))) (by
      rw [hdeq]; refine Integrable.of_bound ((continuous_finsetSum _ fun l _ ↦ hc _).sub
        (continuous_const.mul (hc _))).aestronglyMeasurable ((∑ l : Fin m, ∑ σ, |ψ σ * u (σ l)|) +
          (m : ℝ) * ∑ σ, |ψ (σ ∘ Fin.castAdd 1) * u (σ (Fin.natAdd m 0))|)
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ abs_rawGibbs_le_sum (H y) _)) ?_)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      exact mul_le_mul_of_nonneg_left (abs_rawGibbs_le_sum (H y) _) (Nat.cast_nonneg m)), hdeq]
private noncomputable def derivHamiltonianT {N S : ℕ} (hN : 1 ≤ N) (β p q t : ℝ)
    (g : Disorder N) (η : ℝ) (σ : Config N S) : ℝ :=
  Spin.toReal (σ (lastSiteIdx hN)) * ((1 / (2 * Real.sqrt t)) * (β / Real.sqrt (N : ℝ)) *
          (∑ b : BondIdx N with b.1.2 = lastSiteIdx hN, g b * Spin.toReal (σ b.1.1)) -
        (1 / (2 * Real.sqrt (1 - t))) * β * η * Real.sqrt q) -
    (β ^ 2 / 2) * (p - q) * (Spin.toReal (σ (lastSiteIdx hN))) ^ 2
private lemma hasDerivAt_quenchedExpectT_t {N S m : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (g : Disorder N) (η : ℝ) (f : (Fin m → Config N S) → ℝ) :
    HasDerivAt (fun s ↦ quenchedExpectT hN β D h p q s g η f)
      ((∑ k : Fin m, quenchedExpectT hN β D h p q t g η
          (fun σ ↦ f σ * derivHamiltonianT hN β p q t g η (σ k))) -
        (m : ℝ) * quenchedExpectT hN β D h p q t g η (fun σ : Fin (m + 1) → Config N S ↦
            f (σ ∘ Fin.castAdd 1) * derivHamiltonianT hN β p q t g η (σ (Fin.natAdd m 0)))) t := by
  have hq : ∀ {k : ℕ} (s : ℝ) (φ : (Fin k → Config N S) → ℝ),
      quenchedExpectT hN β D h p q s g η φ = rawGibbs (hamiltonianT hN β D h p q s g η) φ :=
    fun s φ ↦ by rw [quenchedExpectT_def, partitionFunT_def]; simp_rw [gibbsWeightT_def]; rfl
  simp_rw [hq]; refine hasDerivAt_rawGibbs (fun σ ↦ ?_) f
  have h1 := Real.hasDerivAt_sqrt ht.1.ne'
  have h2 := (Real.hasDerivAt_sqrt (sub_pos.mpr ht.2).ne').comp t ((hasDerivAt_id t).const_sub 1)
  have h3 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
  simp_rw [hamiltonianT_def]; exact (((((((h1.mul_const (β / Real.sqrt (N : ℝ))).mul_const _).add
    (((h2.mul_const β).mul_const η).mul_const (Real.sqrt q))).const_mul _).const_add
      (hamiltonianMinus hN β D h g σ)).add
        (((h3.mul_const (β ^ 2 / 2)).mul_const (p - q)).mul_const _)).add_const _).add_const _
      |>.congr_deriv (by dsimp only [derivHamiltonianT]; ring)
private lemma abs_derivHamiltonianT_le {N S : ℕ} (hN : 1 ≤ N) (β p q : ℝ)
    {a b s : ℝ} (ha : 0 < a) (hb : b < 1) (hs : s ∈ Ioo a b)
    (g : Disorder N) (η : ℝ) (σ : Config N S) : |derivHamiltonianT hN β p q s g η σ| ≤
      ((S : ℝ) ^ 2 * (1 / (2 * Real.sqrt a)) * |β| +
        (S : ℝ) * (1 / (2 * Real.sqrt (1 - b))) * |β| * Real.sqrt |q| +
        (S : ℝ) ^ 2 * (β ^ 2 / 2) * |p - q|) * (1 + |η| + ∑ u : BondIdx N, |g u|) := by
  have h1b : 0 < 1 - b := sub_pos.mpr hb
  have hia : 1 / (2 * Real.sqrt s) ≤ 1 / (2 * Real.sqrt a) := one_div_le_one_div_of_le
    (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.1.le) zero_le_two)
  have hib : 1 / (2 * Real.sqrt (1 - s)) ≤ 1 / (2 * Real.sqrt (1 - b)) := one_div_le_one_div_of_le
    (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_lt_sub_left hs.2 1).le)
      zero_le_two)
  have hβN : |β / Real.sqrt (N : ℝ)| ≤ |β| := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]; exact div_le_self (abs_nonneg β)
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hN))
  have hbd : |∑ u : BondIdx N with u.1.2 = lastSiteIdx hN, g u * Spin.toReal (σ u.1.1)| ≤
      (S : ℝ) * ∑ u : BondIdx N, |g u| := by
    calc
      _ ≤ ∑ u : BondIdx N with u.1.2 = lastSiteIdx hN, |g u| * (S : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Spin.abs_toReal_le _) (abs_nonneg _))
      _ ≤ ∑ u : BondIdx N, |g u| * (S : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun u ↦ mul_nonneg (abs_nonneg _) (Nat.cast_nonneg S)
      _ = (S : ℝ) * ∑ u : BondIdx N, |g u| := by rw [← Finset.sum_mul, mul_comm]
  let W : ℝ := 1 + |η| + ∑ u : BondIdx N, |g u|
  have hsum0 : 0 ≤ ∑ u : BondIdx N, |g u| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hW1 : 1 ≤ W := by dsimp [W]; linarith [abs_nonneg η]
  have hWη : |η| ≤ W := by dsimp [W]; linarith
  have hWg : (∑ u : BondIdx N, |g u|) ≤ W := by dsimp [W]; linarith [abs_nonneg η]
  have hq : |Real.sqrt q| ≤ Real.sqrt |q| :=
    (abs_of_nonneg (Real.sqrt_nonneg q)).symm ▸ Real.sqrt_le_sqrt (le_abs_self q)
  have h1 : |Spin.toReal (σ (lastSiteIdx hN)) *
      ((1 / (2 * Real.sqrt s)) * (β / Real.sqrt (N : ℝ)) *
          (∑ u : BondIdx N with u.1.2 = lastSiteIdx hN, g u * Spin.toReal (σ u.1.1)) -
        (1 / (2 * Real.sqrt (1 - s))) * β * η * Real.sqrt q)| ≤
      ((S : ℝ) ^ 2 * (1 / (2 * Real.sqrt a)) * |β| +
        (S : ℝ) * (1 / (2 * Real.sqrt (1 - b))) * |β| * Real.sqrt |q|) * W := by
    rw [abs_mul]
    have ha1 : |(1 / (2 * Real.sqrt s)) * (β / Real.sqrt (N : ℝ)) *
        (∑ u : BondIdx N with u.1.2 = lastSiteIdx hN, g u * Spin.toReal (σ u.1.1))| ≤
        (1 / (2 * Real.sqrt a)) * |β| * ((S : ℝ) * W) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.sqrt s))]
      exact mul_le_mul (mul_le_mul hia hβN (abs_nonneg _) (by positivity))
        (hbd.trans (mul_le_mul_of_nonneg_left hWg (Nat.cast_nonneg S)))
        (abs_nonneg _) (by positivity)
    have hb1 : |(1 / (2 * Real.sqrt (1 - s))) * β * η * Real.sqrt q| ≤
        (1 / (2 * Real.sqrt (1 - b))) * |β| * Real.sqrt |q| * W := by
      rw [abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.sqrt (1 - s)))]
      calc
        _ = (1 / (2 * Real.sqrt (1 - s)) * |β| * |Real.sqrt q|) * |η| := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hib (abs_nonneg β)) hq
              (abs_nonneg _) (by positivity)) hWη (abs_nonneg _) (by positivity)
    exact (mul_le_mul (Spin.abs_toReal_le _) ((abs_sub _ _).trans (add_le_add ha1 hb1))
      (abs_nonneg _) (Nat.cast_nonneg S)).trans_eq (by ring)
  have h2 : |(β ^ 2 / 2) * (p - q) * (Spin.toReal (σ (lastSiteIdx hN))) ^ 2| ≤
      (S : ℝ) ^ 2 * (β ^ 2 / 2) * |p - q| * W := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 2)]
    have hε2 : |(Spin.toReal (σ (lastSiteIdx hN))) ^ 2| ≤ (S : ℝ) ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _)]; exact Spin.toReal_sq_le _
    exact (mul_le_mul_of_nonneg_left (hε2.trans (le_mul_of_one_le_right (sq_nonneg _) hW1))
      (by positivity)).trans_eq (by ring)
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [W]; ring))
private lemma integrable_disorder_eta_linear_bound (N : ℕ) :
    Integrable (fun x : Disorder N × ℝ ↦ 1 + |x.2| + ∑ u : BondIdx N, |x.1 u|)
      ((disorderMeasure N).prod (gaussianReal 0 1)) := by
  let μ := (disorderMeasure N).prod (gaussianReal 0 1)
  have habs := TauCeti.Probability.integrable_abs_gaussianReal 0 1
  have hint2 : Integrable (fun x : Disorder N × ℝ ↦ |x.2|) μ :=
    ((measurePreserving_snd (μ := disorderMeasure N) (ν := gaussianReal 0 1)).integrable_comp
      habs.aestronglyMeasurable).mpr habs
  have hint3 : Integrable (fun x : Disorder N × ℝ ↦ ∑ u : BondIdx N, |x.1 u|) μ := by
    refine integrable_finsetSum Finset.univ fun u _ ↦ ?_
    have hmp : MeasurePreserving (Function.eval u) (disorderMeasure N) (gaussianReal 0 1) := by
      rw [disorderMeasure_def]
      exact MeasureTheory.measurePreserving_eval (fun _ : BondIdx N ↦ gaussianReal 0 1) u
    exact ((hmp.comp (measurePreserving_fst (μ := disorderMeasure N)
      (ν := gaussianReal 0 1))).integrable_comp habs.aestronglyMeasurable).mpr habs
  exact ((integrable_const (1 : ℝ)).add hint2).add hint3
private lemma abs_quenchedExpectT_mul_derivHamiltonianT_le {N S m : ℕ} (hN : 1 ≤ N)
    (β D h p q : ℝ) {a b s : ℝ} (ha : 0 < a) (hb : b < 1) (hs : s ∈ Ioo a b) (r : Fin m)
    {Φ : (Fin m → Config N S) → ℝ} {K : ℝ} (hK : ∀ σ, |Φ σ| ≤ K) (x : Disorder N × ℝ) :
    |quenchedExpectT hN β D h p q s x.1 x.2
        (fun σ ↦ Φ σ * derivHamiltonianT hN β p q s x.1 x.2 (σ r))| ≤
      (K * ((S : ℝ) ^ 2 * (1 / (2 * Real.sqrt a)) * |β| +
          (S : ℝ) * (1 / (2 * Real.sqrt (1 - b))) * |β| * Real.sqrt |q| +
          (S : ℝ) ^ 2 * (β ^ 2 / 2) * |p - q|)) * (1 + |x.2| + ∑ u : BondIdx N, |x.1 u|) := by
  rw [mul_assoc]; refine abs_quenchedExpectT_le_of_bdd hN β D h p q s x.1 x.2 fun σ ↦ ?_
  rw [abs_mul]; exact mul_le_mul (hK σ) (abs_derivHamiltonianT_le hN β p q ha hb hs x.1 x.2 (σ r))
    (abs_nonneg _) ((abs_nonneg (Φ σ)).trans (hK σ))
private lemma integrable_quenchedExpectT_mul_derivHamiltonianT {N S m : ℕ} (hN : 1 ≤ N)
    (β D h p q : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (r : Fin m) (Φ : (Fin m → Config N S) → ℝ) :
    Integrable (fun x : Disorder N × ℝ ↦ quenchedExpectT hN β D h p q t x.1 x.2
      (fun σ ↦ Φ σ * derivHamiltonianT hN β p q t x.1 x.2 (σ r)))
      ((disorderMeasure N).prod (gaussianReal 0 1)) := by
  have hcont : Continuous (fun x : Disorder N × ℝ ↦ quenchedExpectT hN β D h p q t x.1 x.2
      (fun σ ↦ Φ σ * derivHamiltonianT hN β p q t x.1 x.2 (σ r))) := by
    simp_rw [quenchedExpectT_def]
    refine Continuous.div ?_ ((continuous_partitionFunT (S := S) hN β D h p q t).pow m)
      (fun x ↦ pow_ne_zero m (partitionFunT_ne_zero (S := S) hN β D h p q t x.1 x.2))
    exact continuous_finsetSum _ fun σ _ ↦
      (continuous_const.mul (by unfold derivHamiltonianT; fun_prop)).mul
        (continuous_finsetProd _ fun j _ ↦ continuous_gibbsWeightT hN β D h p q t (σ j))
  exact ((integrable_disorder_eta_linear_bound N).const_mul _).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_quenchedExpectT_mul_derivHamiltonianT_le hN β D h p q
        (a := t / 2) (b := (1 + t) / 2) (by linarith [ht.1]) (by linarith [ht.2])
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ r
        (fun σ ↦ Finset.single_le_sum (fun τ _ ↦ abs_nonneg (Φ τ)) (Finset.mem_univ σ)) x)
private lemma hasDerivAt_nuT_raw {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (f : (Fin n → Config N S) → ℝ) :
    HasDerivAt (fun s ↦ nuT hN β D h p q s f)
      ((∑ k : Fin n, ∫ x : Disorder N × ℝ, quenchedExpectT hN β D h p q t x.1 x.2
            (fun σ ↦ f σ * derivHamiltonianT hN β p q t x.1 x.2 (σ k))
            ∂((disorderMeasure N).prod (gaussianReal 0 1))) -
        (n : ℝ) * ∫ x : Disorder N × ℝ, quenchedExpectT hN β D h p q t x.1 x.2
            (fun σ : Fin (n + 1) → Config N S ↦
              f (σ ∘ Fin.castAdd 1) * derivHamiltonianT hN β p q t x.1 x.2 (σ (Fin.natAdd n 0)))
            ∂((disorderMeasure N).prod (gaussianReal 0 1))) t := by
  let μ := (disorderMeasure N).prod (gaussianReal 0 1)
  let a : ℝ := t / 2; let b : ℝ := (1 + t) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith [ht.1]
  have hb1 : b < 1 := by dsimp [b]; linarith [ht.2]
  let F' : ℝ → Disorder N × ℝ → ℝ := fun s x ↦ (∑ k : Fin n, quenchedExpectT hN β D h p q s x.1 x.2
        (fun σ ↦ f σ * derivHamiltonianT hN β p q s x.1 x.2 (σ k))) -
      (n : ℝ) * quenchedExpectT hN β D h p q s x.1 x.2 (fun σ : Fin (n + 1) → Config N S ↦
        f (σ ∘ Fin.castAdd 1) * derivHamiltonianT hN β p q s x.1 x.2 (σ (Fin.natAdd n 0)))
  let Kf : ℝ := ∑ σ : Fin n → Config N S, |f σ|
  let C0 : ℝ := (S : ℝ) ^ 2 * (1 / (2 * Real.sqrt a)) * |β| +
    (S : ℝ) * (1 / (2 * Real.sqrt (1 - b))) * |β| * Real.sqrt |q| +
    (S : ℝ) ^ 2 * (β ^ 2 / 2) * |p - q|
  have hf_le : ∀ σ : Fin n → Config N S, |f σ| ≤ Kf := fun σ ↦
    Finset.single_le_sum (fun τ _ ↦ abs_nonneg (f τ)) (Finset.mem_univ σ)
  have hint1 : ∀ k : Fin n, Integrable (fun x : Disorder N × ℝ ↦ quenchedExpectT hN β D h p q t
      x.1 x.2 (fun σ ↦ f σ * derivHamiltonianT hN β p q t x.1 x.2 (σ k))) μ :=
    fun k ↦ integrable_quenchedExpectT_mul_derivHamiltonianT hN β D h p q ht k f
  have hint2 : Integrable (fun x : Disorder N × ℝ ↦ quenchedExpectT hN β D h p q t x.1 x.2
      (fun σ : Fin (n + 1) → Config N S ↦
        f (σ ∘ Fin.castAdd 1) * derivHamiltonianT hN β p q t x.1 x.2 (σ (Fin.natAdd n 0)))) μ :=
    integrable_quenchedExpectT_mul_derivHamiltonianT hN β D h p q ht (Fin.natAdd n 0) _
  have hbd : ∀ (x : Disorder N × ℝ) (s : ℝ), s ∈ Ioo a b →
      ‖F' s x‖ ≤ (2 * (n : ℝ) * Kf * C0) * (1 + |x.2| + ∑ u : BondIdx N, |x.1 u|) := by
    intro x s hs; rw [Real.norm_eq_abs]
    have h1 : |∑ k : Fin n, quenchedExpectT hN β D h p q s x.1 x.2
        (fun σ ↦ f σ * derivHamiltonianT hN β p q s x.1 x.2 (σ k))| ≤
        (n : ℝ) * (Kf * C0 * (1 + |x.2| + ∑ u : BondIdx N, |x.1 u|)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _k : Fin n, Kf * C0 * (1 + |x.2| + ∑ u : BondIdx N, |x.1 u|) :=
            Finset.sum_le_sum fun k _ ↦
              abs_quenchedExpectT_mul_derivHamiltonianT_le hN β D h p q ha0 hb1 hs k hf_le x
        _ = _ := by simp
    have h2 : |(n : ℝ) * quenchedExpectT hN β D h p q s x.1 x.2
        (fun σ : Fin (n + 1) → Config N S ↦ f (σ ∘ Fin.castAdd 1) *
          derivHamiltonianT hN β p q s x.1 x.2 (σ (Fin.natAdd n 0)))| ≤
        (n : ℝ) * (Kf * C0 * (1 + |x.2| + ∑ u : BondIdx N, |x.1 u|)) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]; exact mul_le_mul_of_nonneg_left
        (abs_quenchedExpectT_mul_derivHamiltonianT_le hN β D h p q ha0 hb1 hs (Fin.natAdd n 0)
          (fun σ ↦ hf_le (σ ∘ Fin.castAdd 1)) x) (Nat.cast_nonneg n)
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s x ↦ quenchedExpectT hN β D h p q s x.1 x.2 f) (F' := F')
    (bound := fun x ↦ (2 * (n : ℝ) * Kf * C0) * (1 + |x.2| + ∑ u : BondIdx N, |x.1 u|))
    (Ioo_mem_nhds (by dsimp [a]; linarith [ht.1]) (by dsimp [b]; linarith [ht.2]))
    (Eventually.of_forall fun s ↦
      (continuous_quenchedExpectT hN β D h p q s f).aestronglyMeasurable)
    (integrable_quenchedExpectT hN β D h p q t f)
    ((integrable_finsetSum Finset.univ fun k _ ↦ hint1 k).sub
      (hint2.const_mul (n : ℝ))).aestronglyMeasurable (Eventually.of_forall hbd)
    ((integrable_disorder_eta_linear_bound N).const_mul (2 * (n : ℝ) * Kf * C0))
    (Eventually.of_forall fun x s hs ↦
      hasDerivAt_quenchedExpectT_t hN β D h p q ⟨ha0.trans hs.1, hs.2.trans hb1⟩ x.1 x.2 f)
  simp_rw [nuT_def]; refine hmain.2.congr_deriv ?_; dsimp only [F', μ]
  rw [integral_sub (integrable_finsetSum Finset.univ fun k _ ↦ hint1 k) (hint2.const_mul (n : ℝ)),
    integral_finsetSum Finset.univ fun k _ ↦ hint1 k, integral_const_mul]
private lemma integrable_coord_mul_of_bdd {N : ℕ} {coord : Disorder N × ℝ → ℝ}
    (hmp : MeasurePreserving coord ((disorderMeasure N).prod (gaussianReal 0 1)) (gaussianReal 0 1))
    (hcoord : Continuous coord) {G : Disorder N × ℝ → ℝ} (hG_cont : Continuous G)
    {C : ℝ} (hG_bdd : ∀ x, |G x| ≤ C) : Integrable (fun x : Disorder N × ℝ ↦ coord x * G x)
      ((disorderMeasure N).prod (gaussianReal 0 1)) := by
  have habs := TauCeti.Probability.integrable_abs_gaussianReal 0 1
  refine (((hmp.integrable_comp habs.aestronglyMeasurable).mpr habs).const_mul C).mono'
    (hcoord.mul hG_cont).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hG_bdd x) (abs_nonneg _)
private lemma integral_gibbsDerivSum_eq {N S m : ℕ} (hN : 1 ≤ N) (β D h p q t c : ℝ)
    (ψ : (Fin m → Config N S) → ℝ) (v : Config N S → ℝ) : ∫ x : Disorder N × ℝ,
        ((∑ l : Fin m, quenchedExpectT hN β D h p q t x.1 x.2 (fun σ ↦ ψ σ * (c * v (σ l)))) -
          (m : ℝ) * quenchedExpectT hN β D h p q t x.1 x.2 (fun σ : Fin (m + 1) → Config N S ↦
            ψ (σ ∘ Fin.castAdd 1) * (c * v (σ (Fin.natAdd m 0)))))
        ∂((disorderMeasure N).prod (gaussianReal 0 1)) =
      c * ((∑ l : Fin m, nuT hN β D h p q t (fun σ ↦ ψ σ * v (σ l))) -
          (m : ℝ) * nuT hN β D h p q t (fun σ : Fin (m + 1) → Config N S ↦
            ψ (σ ∘ Fin.castAdd 1) * v (σ (Fin.natAdd m 0)))) := by
  rw [integral_sub (integrable_finsetSum Finset.univ fun l _ ↦
      integrable_quenchedExpectT hN β D h p q t (fun σ ↦ ψ σ * (c * v (σ l))))
    ((integrable_quenchedExpectT hN β D h p q t _).const_mul (m : ℝ)),
    integral_finsetSum Finset.univ fun l _ ↦
      integrable_quenchedExpectT hN β D h p q t (fun σ ↦ ψ σ * (c * v (σ l))), integral_const_mul]
  simp_rw [← nuT_def]
  have hp1 : ∀ l : Fin m, nuT hN β D h p q t (fun σ ↦ ψ σ * (c * v (σ l))) =
      c * nuT hN β D h p q t (fun σ ↦ ψ σ * v (σ l)) := fun l ↦ by
    rw [← nuT_const_mul]; exact congrArg (nuT hN β D h p q t) (by ext σ; ring)
  have hp2 : nuT hN β D h p q t (fun σ : Fin (m + 1) → Config N S ↦
        ψ (σ ∘ Fin.castAdd 1) * (c * v (σ (Fin.natAdd m 0)))) =
      c * nuT hN β D h p q t (fun σ : Fin (m + 1) → Config N S ↦
        ψ (σ ∘ Fin.castAdd 1) * v (σ (Fin.natAdd m 0))) := by
    rw [← nuT_const_mul]; exact congrArg (nuT hN β D h p q t) (by ext σ; ring)
  simp_rw [hp1, hp2, ← Finset.mul_sum]; ring
private lemma integrable_gibbsDerivSum {N S m : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (ψ : (Fin m → Config N S) → ℝ) (u : Config N S → ℝ) : Integrable (fun x : Disorder N × ℝ ↦
      (∑ l : Fin m, quenchedExpectT hN β D h p q t x.1 x.2 (fun σ ↦ ψ σ * u (σ l))) -
        (m : ℝ) * quenchedExpectT hN β D h p q t x.1 x.2
          (fun σ : Fin (m + 1) → Config N S ↦ ψ (σ ∘ Fin.castAdd 1) * u (σ (Fin.natAdd m 0))))
      ((disorderMeasure N).prod (gaussianReal 0 1)) :=
  (integrable_finsetSum Finset.univ fun l _ ↦
    integrable_quenchedExpectT hN β D h p q t (fun σ ↦ ψ σ * u (σ l))).sub
    ((integrable_quenchedExpectT hN β D h p q t _).const_mul (m : ℝ))
private lemma measurePreserving_bond {N : ℕ} (b : BondIdx N) :
    MeasurePreserving (fun x : Disorder N × ℝ ↦ x.1 b)
      ((disorderMeasure N).prod (gaussianReal 0 1)) (gaussianReal 0 1) := by
  have h1 : MeasurePreserving (Function.eval b) (disorderMeasure N) (gaussianReal 0 1) := by
    rw [disorderMeasure_def]
    exact MeasureTheory.measurePreserving_eval (fun _ : BondIdx N ↦ gaussianReal 0 1) b
  exact h1.comp (measurePreserving_fst (μ := disorderMeasure N) (ν := gaussianReal 0 1))
private lemma integral_bond_quenchedExpectT {N S m : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    {b₀ : BondIdx N} (hb₀ : b₀.1.2 = lastSiteIdx hN) (ψ : (Fin m → Config N S) → ℝ) :
    ∫ x : Disorder N × ℝ, x.1 b₀ * quenchedExpectT hN β D h p q t x.1 x.2 ψ
        ∂((disorderMeasure N).prod (gaussianReal 0 1)) = Real.sqrt t * (β / Real.sqrt (N : ℝ)) *
        ((∑ l : Fin m, nuT hN β D h p q t (fun σ ↦
            ψ σ * (Spin.toReal (σ l (lastSiteIdx hN)) * Spin.toReal (σ l b₀.1.1)))) -
          (m : ℝ) * nuT hN β D h p q t (fun σ : Fin (m + 1) → Config N S ↦
            ψ (σ ∘ Fin.castAdd 1) * (Spin.toReal (σ (Fin.natAdd m 0) (lastSiteIdx hN)) *
              Spin.toReal (σ (Fin.natAdd m 0) b₀.1.1)))) := by
  classical
  let c_t : ℝ := Real.sqrt t * (β / Real.sqrt (N : ℝ))
  let v_b : Config N S → ℝ := fun τ ↦ Spin.toReal (τ (lastSiteIdx hN)) * Spin.toReal (τ b₀.1.1)
  let u_b : Config N S → ℝ := fun τ ↦ c_t * v_b τ
  let G' : Disorder N × ℝ → ℝ := fun x ↦
    (∑ l : Fin m, quenchedExpectT hN β D h p q t x.1 x.2 (fun σ ↦ ψ σ * u_b (σ l))) -
      (m : ℝ) * quenchedExpectT hN β D h p q t x.1 x.2
        (fun σ : Fin (m + 1) → Config N S ↦ ψ (σ ∘ Fin.castAdd 1) * u_b (σ (Fin.natAdd m 0)))
  let m0 : ℕ := Fintype.card (BondIdx N) - 1
  have hcard : Fintype.card (BondIdx N) = m0 + 1 := by
    have hpos : 0 < Fintype.card (BondIdx N) := Fintype.card_pos_iff.mpr ⟨b₀⟩; omega
  let eIdx : BondIdx N ≃ Fin (m0 + 1) := (Fintype.equivFin (BondIdx N)).trans (finCongr hcard)
  let i₀ : Fin (m0 + 1) := eIdx b₀
  let e1 : Disorder N ≃ᵐ (Fin (m0 + 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (m0 + 1) ↦ ℝ) eIdx
  let e2 : (Fin (m0 + 1) → ℝ) ≃ᵐ ℝ × (Fin m0 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m0 + 1) ↦ ℝ) i₀
  let e : Disorder N ≃ᵐ ℝ × (Fin m0 → ℝ) := e1.trans e2
  let ν' : Measure (Fin m0 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have : IsProbabilityMeasure ν' := inferInstance
  have hmp : MeasurePreserving e.symm ((gaussianReal 0 1).prod ν') (disorderMeasure N) := by
    have hmp1 : MeasurePreserving e1.symm (Measure.pi fun _ : Fin (m0 + 1) ↦ gaussianReal 0 1)
        (disorderMeasure N) := by
      rw [disorderMeasure_def]
      exact (measurePreserving_piCongrLeft (fun _ : Fin (m0 + 1) ↦ gaussianReal 0 1) eIdx).symm
    exact hmp1.comp (measurePreserving_piFinSuccAbove
      (fun _ : Fin (m0 + 1) ↦ gaussianReal 0 1) i₀).symm
  have he_apply : ∀ (z : ℝ × (Fin m0 → ℝ)) (b : BondIdx N),
      e.symm z b = Fin.insertNth (α := fun _ : Fin (m0 + 1) ↦ ℝ) i₀ z.1 z.2 (eIdx b) := by
    intro ⟨y, g'⟩ b
    change (Equiv.piCongrLeft (fun _ : Fin (m0 + 1) ↦ ℝ) eIdx).symm (e2.symm (y, g')) b = _
    rw [Equiv.piCongrLeft_symm_apply]
    simp only [e2, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  have he_coord : ∀ z : ℝ × (Fin m0 → ℝ), e.symm z b₀ = z.1 := fun z ↦ by
    rw [he_apply]; exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i₀ z.1 z.2
  have he_ne : ∀ {b : BondIdx N} (y : ℝ) (g' : Fin m0 → ℝ),
      b ≠ b₀ → e.symm (y, g') b = e.symm (0, g') b := fun {b} y g' hb ↦ by
    rw [he_apply, he_apply]
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (fun h ↦ hb (eIdx.injective h))
    rw [← hj, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  let sLast : Finset (BondIdx N) := Finset.univ.filter fun b : BondIdx N ↦ b.1.2 = lastSiteIdx hN
  have hb₀_mem : b₀ ∈ sLast := Finset.mem_filter.mpr ⟨Finset.mem_univ b₀, hb₀⟩
  have hstep : ∀ η : ℝ,
      ∫ g : Disorder N, g b₀ * quenchedExpectT hN β D h p q t g η ψ ∂(disorderMeasure N) =
        ∫ g : Disorder N, G' (g, η) ∂(disorderMeasure N) := fun η ↦ by
    have habs := TauCeti.Probability.integrable_abs_gaussianReal 0 1
    have hp1 : Integrable (fun z : ℝ × (Fin m0 → ℝ) ↦
        z.1 * quenchedExpectT hN β D h p q t (e.symm z) η ψ) ((gaussianReal 0 1).prod ν') := by
      refine ((((measurePreserving_fst (μ := gaussianReal 0 1) (ν := ν')).integrable_comp
        habs.aestronglyMeasurable).mpr habs).const_mul (∑ σ, |ψ σ|)).mono'
        (measurable_fst.mul ((continuous_quenchedExpectT hN β D h p q t ψ).measurable.comp
          (e.symm.measurable.prodMk measurable_const))).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right
        (abs_quenchedExpectT_le_sum hN β D h p q t (e.symm z) η ψ) (abs_nonneg z.1)
    have hG'_cont_η : Continuous (fun g : Disorder N ↦ G' (g, η)) :=
      ((continuous_finsetSum _ fun l _ ↦
        continuous_quenchedExpectT hN β D h p q t (fun σ ↦ ψ σ * u_b (σ l))).sub
        (continuous_const.mul (continuous_quenchedExpectT hN β D h p q t _))).comp
        (Continuous.prodMk_left η)
    have hp2 : Integrable (fun z : ℝ × (Fin m0 → ℝ) ↦ G' (e.symm z, η))
        ((gaussianReal 0 1).prod ν') :=
      Integrable.of_bound (hG'_cont_η.measurable.comp e.symm.measurable).aestronglyMeasurable
        ((∑ l : Fin m, ∑ σ, |ψ σ * u_b (σ l)|) + (m : ℝ) * ∑ σ,
          |ψ (σ ∘ Fin.castAdd 1) * u_b (σ (Fin.natAdd m 0))|) (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs]
          refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ abs_quenchedExpectT_le_sum hN β D h p q t (e.symm z) η _))
            ?_)
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]; exact mul_le_mul_of_nonneg_left
            (abs_quenchedExpectT_le_sum hN β D h p q t (e.symm z) η _) (Nat.cast_nonneg m))
    rw [← hmp.integral_comp' (fun g ↦ g b₀ * quenchedExpectT hN β D h p q t g η ψ),
      ← hmp.integral_comp' (fun g ↦ G' (g, η))]
    simp_rw [he_coord]; rw [integral_prod_symm _ hp1, integral_prod_symm _ hp2]
    refine integral_congr_ae (Eventually.of_forall fun g' ↦ ?_)
    let h₀ : Config N S → ℝ := fun τ ↦ hamiltonianMinus hN β D h (e.symm (0, g')) τ +
      Spin.toReal (τ (lastSiteIdx hN)) * (Real.sqrt t * (β / Real.sqrt (N : ℝ)) *
          (∑ b ∈ sLast.erase b₀, e.symm (0, g') b * Spin.toReal (τ b.1.1)) +
        Real.sqrt (1 - t) * β * η * Real.sqrt q) +
      (1 - t) * (β ^ 2 / 2) * (p - q) * (Spin.toReal (τ (lastSiteIdx hN))) ^ 2 +
      D * (Spin.toReal (τ (lastSiteIdx hN))) ^ 2 + h * Spin.toReal (τ (lastSiteIdx hN))
    have hH_eq : ∀ y : ℝ, hamiltonianT hN β D h p q t (e.symm (y, g')) η =
        fun τ ↦ h₀ τ + y * u_b τ := fun y ↦ by
      ext τ
      have hm : hamiltonianMinus hN β D h (e.symm (y, g')) τ =
          hamiltonianMinus hN β D h (e.symm (0, g')) τ := by
        rw [hamiltonianMinus_def, hamiltonianMinus_def]; congr 3
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb; rw [he_ne y g' (by
          intro heq; subst heq; have hv := congrArg Fin.val hb₀; rw [val_lastSiteIdx hN] at hv
          omega)]
      have hb_sum : (∑ b ∈ sLast, e.symm (y, g') b * Spin.toReal (τ b.1.1)) =
          y * Spin.toReal (τ b₀.1.1) +
            ∑ b ∈ sLast.erase b₀, e.symm (0, g') b * Spin.toReal (τ b.1.1) := by
        rw [← Finset.add_sum_erase sLast _ hb₀_mem, he_coord (y, g')]; congr 1
        exact Finset.sum_congr rfl fun b hb ↦ by rw [he_ne y g' (Finset.ne_of_mem_erase hb)]
      rw [hamiltonianT_def, hm]
      change hamiltonianMinus hN β D h (e.symm (0, g')) τ + Spin.toReal (τ (lastSiteIdx hN)) *
          (Real.sqrt t * (β / Real.sqrt (N : ℝ)) *
              (∑ b ∈ sLast, e.symm (y, g') b * Spin.toReal (τ b.1.1)) +
            Real.sqrt (1 - t) * β * η * Real.sqrt q) + _ + _ + _ = _
      rw [hb_sum]; dsimp only [h₀, u_b, v_b, c_t]; ring
    have hq_raw : ∀ {k : ℕ} (y : ℝ) (φ : (Fin k → Config N S) → ℝ),
        quenchedExpectT hN β D h p q t (e.symm (y, g')) η φ =
          rawGibbs (fun τ ↦ h₀ τ + y * u_b τ) φ := fun y φ ↦ by
      rw [quenchedExpectT_def, partitionFunT_def]; simp_rw [gibbsWeightT_def, hH_eq y]; rfl
    dsimp only [G']; simp_rw [hq_raw]; exact gaussian_ibp_rawGibbs h₀ u_b ψ
  rw [integral_prod_symm _ (integrable_coord_mul_of_bdd (measurePreserving_bond b₀)
    ((continuous_apply b₀).comp continuous_fst) (continuous_quenchedExpectT hN β D h p q t ψ)
    (fun x ↦ abs_quenchedExpectT_le_sum hN β D h p q t x.1 x.2 ψ))]
  simp_rw [hstep]; rw [← integral_prod_symm _ (integrable_gibbsDerivSum hN β D h p q t ψ u_b)]
  exact integral_gibbsDerivSum_eq hN β D h p q t c_t ψ v_b
private lemma integral_eta_quenchedExpectT {N S m : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (ψ : (Fin m → Config N S) → ℝ) :
    ∫ x : Disorder N × ℝ, x.2 * quenchedExpectT hN β D h p q t x.1 x.2 ψ
        ∂((disorderMeasure N).prod (gaussianReal 0 1)) = (Real.sqrt (1 - t) * β * Real.sqrt q) *
        ((∑ l : Fin m, nuT hN β D h p q t (fun σ ↦ ψ σ * Spin.toReal (σ l (lastSiteIdx hN)))) -
          (m : ℝ) * nuT hN β D h p q t (fun σ : Fin (m + 1) → Config N S ↦
            ψ (σ ∘ Fin.castAdd 1) * Spin.toReal (σ (Fin.natAdd m 0) (lastSiteIdx hN)))) := by
  let c_η : ℝ := Real.sqrt (1 - t) * β * Real.sqrt q
  let v_η : Config N S → ℝ := fun τ ↦ Spin.toReal (τ (lastSiteIdx hN))
  let u_η : Config N S → ℝ := fun τ ↦ c_η * v_η τ
  let Ψ' : Disorder N × ℝ → ℝ := fun x ↦
    (∑ l : Fin m, quenchedExpectT hN β D h p q t x.1 x.2 (fun σ ↦ ψ σ * u_η (σ l))) -
      (m : ℝ) * quenchedExpectT hN β D h p q t x.1 x.2
        (fun σ : Fin (m + 1) → Config N S ↦ ψ (σ ∘ Fin.castAdd 1) * u_η (σ (Fin.natAdd m 0)))
  have hstep : ∫ x : Disorder N × ℝ, x.2 * quenchedExpectT hN β D h p q t x.1 x.2 ψ
      ∂((disorderMeasure N).prod (gaussianReal 0 1)) =
      ∫ x : Disorder N × ℝ, Ψ' x ∂((disorderMeasure N).prod (gaussianReal 0 1)) := by
    rw [integral_prod _ (integrable_coord_mul_of_bdd
        (measurePreserving_snd (μ := disorderMeasure N) (ν := gaussianReal 0 1)) continuous_snd
        (continuous_quenchedExpectT hN β D h p q t ψ)
        (fun x ↦ abs_quenchedExpectT_le_sum hN β D h p q t x.1 x.2 ψ)),
      integral_prod _ (integrable_gibbsDerivSum hN β D h p q t ψ u_η)]
    refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
    let h₀ : Config N S → ℝ := fun τ ↦ hamiltonianT hN β D h p q t g 0 τ
    have hH_eq : ∀ y : ℝ, hamiltonianT hN β D h p q t g y = fun τ ↦ h₀ τ + y * u_η τ := fun y ↦ by
      ext τ; dsimp only [h₀, u_η, v_η, c_η]; rw [hamiltonianT_def, hamiltonianT_def]; ring
    have hq_raw : ∀ {k : ℕ} (y : ℝ) (φ : (Fin k → Config N S) → ℝ),
        quenchedExpectT hN β D h p q t g y φ = rawGibbs (fun τ ↦ h₀ τ + y * u_η τ) φ := fun y φ ↦ by
      rw [quenchedExpectT_def, partitionFunT_def]; simp_rw [gibbsWeightT_def, hH_eq y]; rfl
    change ∫ y : ℝ, y * quenchedExpectT hN β D h p q t g y ψ ∂(gaussianReal 0 1) =
      ∫ y : ℝ, Ψ' (g, y) ∂(gaussianReal 0 1)
    dsimp only [Ψ']; simp_rw [hq_raw]; exact gaussian_ibp_rawGibbs h₀ u_η ψ
  rw [hstep]; exact integral_gibbsDerivSum_eq hN β D h p q t c_η ψ v_η
private lemma sum_lastSite_bonds_eq_sum_init {N : ℕ} (hN : 1 ≤ N) (u : Fin N → ℝ) :
    (∑ b : BondIdx N with b.1.2 = lastSiteIdx hN, u b.1.1) =
      ∑ i : Fin (N - 1), u (Fin.castLT i (by omega)) := by
  let mkBond : Fin (N - 1) → BondIdx N := fun i ↦
    ⟨(Fin.castLT i (by omega), lastSiteIdx hN), by rw [Fin.lt_def]; simp⟩
  refine (Finset.sum_bij (fun i _ ↦ mkBond i) (fun i _ ↦ by simp [mkBond])
    (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (fun b : BondIdx N ↦ b.1.1.1) h)) (fun b hb ↦ ?_)
    (fun _ _ ↦ rfl)).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  have hlt : b.1.1.1 < N - 1 := by
    have h2 : b.1.1.1 < b.1.2.1 := b.2; rw [hb, val_lastSiteIdx hN] at h2; exact h2
  exact ⟨⟨b.1.1.1, hlt⟩, Finset.mem_univ _, Subtype.ext (Prod.ext rfl (by simp [mkBond, hb]))⟩
private lemma sum_sLast_nuT_mul {N S k : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (a b : Fin k) (Ψ : (Fin k → Config N S) → ℝ) :
    (∑ u : BondIdx N with u.1.2 = lastSiteIdx hN, nuT hN β D h p q t (fun σ ↦
        lastSpinProd hN a b σ * (Spin.toReal (σ a u.1.1) * Spin.toReal (σ b u.1.1)) * Ψ σ)) =
      (N : ℝ) * nuT hN β D h p q t (fun σ ↦
        lastSpinProd hN a b σ * overlapMinus hN a b σ * Ψ σ) := by
  have hN_ne : (N : ℝ) ≠ 0 := by positivity
  rw [← nuT_finset_sum, ← nuT_const_mul]; refine congrArg (nuT hN β D h p q t) ?_; ext σ
  have hs : (∑ u : BondIdx N with u.1.2 = lastSiteIdx hN, lastSpinProd hN a b σ *
        (Spin.toReal (σ a u.1.1) * Spin.toReal (σ b u.1.1)) * Ψ σ) =
      lastSpinProd hN a b σ * Ψ σ * ∑ u : BondIdx N with u.1.2 = lastSiteIdx hN,
        Spin.toReal (σ a u.1.1) * Spin.toReal (σ b u.1.1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs, sum_lastSite_bonds_eq_sum_init hN (fun i ↦ Spin.toReal (σ a i) * Spin.toReal (σ b i)),
    overlapMinus_eq_sum_init hN a b σ]; field_simp [hN_ne]
private lemma sum_targetOverlapGen_sub {N S m : ℕ} (hN : 1 ≤ N) (β D h p q t : ℝ)
    (r : Fin m) (Φ : (Fin m → Config N S) → ℝ) : (∑ l : Fin m, nuT hN β D h p q t
        (fun σ ↦ lastSpinProd hN r l σ * overlapMinus hN r l σ * Φ σ)) -
      q * (∑ l : Fin m, nuT hN β D h p q t (fun σ ↦ lastSpinProd hN r l σ * Φ σ)) -
      (p - q) * nuT hN β D h p q t (fun σ ↦ lastSpinProd hN r r σ * Φ σ) =
    ∑ l : Fin m, nuT hN β D h p q t (fun σ ↦ lastSpinProd hN r l σ *
      (overlapMinus hN r l σ - targetOverlapGen p q r l) * Φ σ) := by
  have hq_sum : q * (∑ l : Fin m, nuT hN β D h p q t (fun σ ↦ lastSpinProd hN r l σ * Φ σ)) +
      (p - q) * nuT hN β D h p q t (fun σ ↦ lastSpinProd hN r r σ * Φ σ) =
      ∑ l : Fin m, targetOverlapGen p q r l *
        nuT hN β D h p q t (fun σ ↦ lastSpinProd hN r l σ * Φ σ) := by
    rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.add_sum_erase Finset.univ (fun l ↦ targetOverlapGen p q r l *
        nuT hN β D h p q t (fun σ ↦ lastSpinProd hN r l σ * Φ σ)) (Finset.mem_univ r),
      targetOverlapGen_self]
    have he : (∑ l ∈ Finset.univ.erase r,
        q * nuT hN β D h p q t (fun σ ↦ lastSpinProd hN r l σ * Φ σ)) =
        ∑ l ∈ Finset.univ.erase r, targetOverlapGen p q r l *
          nuT hN β D h p q t (fun σ ↦ lastSpinProd hN r l σ * Φ σ) :=
      Finset.sum_congr rfl fun l hl ↦ by
        rw [targetOverlapGen_of_ne p q (Finset.ne_of_mem_erase hl).symm]
    rw [he]; ring
  rw [sub_sub, hq_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← nuT_const_mul, ← nuT_sub]; exact congrArg (nuT hN β D h p q t) (by ext σ; ring)
private lemma integral_quenchedExpectT_mul_derivHamiltonianT {N S m : ℕ} (hN : 1 ≤ N)
    (β D h p q : ℝ) (hq : 0 ≤ q) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (r : Fin m) (Φ : (Fin m → Config N S) → ℝ) :
    ∫ x : Disorder N × ℝ, quenchedExpectT hN β D h p q t x.1 x.2
        (fun σ ↦ Φ σ * derivHamiltonianT hN β p q t x.1 x.2 (σ r))
        ∂((disorderMeasure N).prod (gaussianReal 0 1)) =
      (β ^ 2 / 2) * ∑ l : Fin m, nuT hN β D h p q t (fun σ ↦
          lastSpinProd hN r l σ * (overlapMinus hN r l σ - targetOverlapGen p q r l) * Φ σ) -
        (β ^ 2 / 2) * (m : ℝ) * nuT hN β D h p q t (fun σ : Fin (m + 1) → Config N S ↦
          lastSpinProd hN (Fin.castAdd 1 r) (Fin.natAdd m 0) σ *
            (overlapMinus hN (Fin.castAdd 1 r) (Fin.natAdd m 0) σ - q) *
            Φ (σ ∘ Fin.castAdd 1)) := by
  let μ := (disorderMeasure N).prod (gaussianReal 0 1)
  have hsq_t_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'
  have hsq_1t_ne : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)).ne'
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let sLast : Finset (BondIdx N) := Finset.univ.filter fun b : BondIdx N ↦ b.1.2 = lastSiteIdx hN
  let A_fn : Disorder N × ℝ → ℝ := fun x ↦ ((1 / (2 * Real.sqrt t)) * (β / Real.sqrt (N : ℝ))) *
    ∑ b ∈ sLast, x.1 b * quenchedExpectT hN β D h p q t x.1 x.2
      (fun σ ↦ Φ σ * lastSpin hN r σ * Spin.toReal (σ r b.1.1))
  let B_fn : Disorder N × ℝ → ℝ := fun x ↦ ((1 / (2 * Real.sqrt (1 - t))) * β * Real.sqrt q) *
    (x.2 * quenchedExpectT hN β D h p q t x.1 x.2 (fun σ ↦ Φ σ * lastSpin hN r σ))
  let C_fn : Disorder N × ℝ → ℝ := fun x ↦ ((β ^ 2 / 2) * (p - q)) *
    quenchedExpectT hN β D h p q t x.1 x.2 (fun σ ↦ lastSpinProd hN r r σ * Φ σ)
  have hsplit : (fun x : Disorder N × ℝ ↦ quenchedExpectT hN β D h p q t x.1 x.2
      (fun σ ↦ Φ σ * derivHamiltonianT hN β p q t x.1 x.2 (σ r))) =
      fun x ↦ (A_fn x - B_fn x) - C_fn x := funext fun x ↦ by
    have hfun : (fun σ : Fin m → Config N S ↦ Φ σ * derivHamiltonianT hN β p q t x.1 x.2 (σ r)) =
        fun σ ↦ ((1 / (2 * Real.sqrt t)) * (β / Real.sqrt (N : ℝ))) *
            (∑ b ∈ sLast, x.1 b * (Φ σ * lastSpin hN r σ * Spin.toReal (σ r b.1.1))) -
          ((1 / (2 * Real.sqrt (1 - t))) * β * Real.sqrt q * x.2) * (Φ σ * lastSpin hN r σ) -
          ((β ^ 2 / 2) * (p - q)) * (lastSpinProd hN r r σ * Φ σ) := by
      ext σ; change Φ σ * (Spin.toReal (σ r (lastSiteIdx hN)) *
          ((1 / (2 * Real.sqrt t)) * (β / Real.sqrt (N : ℝ)) *
              (∑ b ∈ sLast, x.1 b * Spin.toReal (σ r b.1.1)) -
            (1 / (2 * Real.sqrt (1 - t))) * β * x.2 * Real.sqrt q) -
          (β ^ 2 / 2) * (p - q) * (Spin.toReal (σ r (lastSiteIdx hN))) ^ 2) = _
      have heps : lastSpin hN r σ = Spin.toReal (σ r (lastSiteIdx hN)) := by
        rw [lastSpin_def, lastSiteIdx_def]
      have heps2 : lastSpinProd hN r r σ = (Spin.toReal (σ r (lastSiteIdx hN))) ^ 2 := by
        rw [lastSpinProd_def, heps, sq]
      simp_rw [heps, heps2]
      have hms : (Φ σ * Spin.toReal (σ r (lastSiteIdx hN))) *
          (∑ b ∈ sLast, x.1 b * Spin.toReal (σ r b.1.1)) =
          ∑ b ∈ sLast, x.1 b * (Φ σ * Spin.toReal (σ r (lastSiteIdx hN)) *
            Spin.toReal (σ r b.1.1)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [← hms]; ring
    rw [hfun, quenchedExpectT_sub, quenchedExpectT_sub, quenchedExpectT_const_mul,
      quenchedExpectT_const_mul, quenchedExpectT_const_mul, quenchedExpectT_finset_sum]
    have hpull := fun b (_ : b ∈ sLast) ↦ quenchedExpectT_const_mul hN β D h p q t x.1 x.2 (x.1 b)
      (fun σ ↦ Φ σ * lastSpin hN r σ * Spin.toReal (σ r b.1.1))
    change _ - _ - _ = _; rw [Finset.sum_congr rfl hpull]; dsimp only [A_fn, B_fn, C_fn]; ring
  have hint_bond : ∀ b ∈ sLast, Integrable (fun x : Disorder N × ℝ ↦ x.1 b *
      quenchedExpectT hN β D h p q t x.1 x.2
        (fun σ ↦ Φ σ * lastSpin hN r σ * Spin.toReal (σ r b.1.1))) μ :=
    fun b _ ↦ integrable_coord_mul_of_bdd (measurePreserving_bond b)
      ((continuous_apply b).comp continuous_fst) (continuous_quenchedExpectT hN β D h p q t _)
      (fun x ↦ abs_quenchedExpectT_le_sum hN β D h p q t x.1 x.2 _)
  have hintB : Integrable B_fn μ := (integrable_coord_mul_of_bdd
      (measurePreserving_snd (μ := disorderMeasure N) (ν := gaussianReal 0 1)) continuous_snd
      (continuous_quenchedExpectT hN β D h p q t _)
      (fun x ↦ abs_quenchedExpectT_le_sum hN β D h p q t x.1 x.2 _)).const_mul _
  rw [hsplit, integral_sub (f := fun x ↦ A_fn x - B_fn x) (g := C_fn)
    ((integrable_finsetSum sLast hint_bond).const_mul _ |>.sub hintB)
    ((integrable_quenchedExpectT hN β D h p q t _).const_mul _),
    integral_sub ((integrable_finsetSum sLast hint_bond).const_mul _) hintB]
  dsimp only [A_fn, B_fn, C_fn, μ]; rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum sLast hint_bond, integral_eta_quenchedExpectT, ← nuT_def]
  have hbond_each : ∀ b ∈ sLast,
      ∫ x : Disorder N × ℝ, x.1 b * quenchedExpectT hN β D h p q t x.1 x.2
          (fun σ ↦ Φ σ * lastSpin hN r σ * Spin.toReal (σ r b.1.1))
          ∂((disorderMeasure N).prod (gaussianReal 0 1)) = Real.sqrt t * (β / Real.sqrt (N : ℝ)) *
          ((∑ l : Fin m, nuT hN β D h p q t (fun σ ↦
              lastSpinProd hN r l σ * (Spin.toReal (σ r b.1.1) * Spin.toReal (σ l b.1.1)) * Φ σ)) -
            (m : ℝ) * nuT hN β D h p q t (fun σ : Fin (m + 1) → Config N S ↦
              lastSpinProd hN (Fin.castAdd 1 r) (Fin.natAdd m 0) σ *
                (Spin.toReal (σ (Fin.castAdd 1 r) b.1.1) *
                  Spin.toReal (σ (Fin.natAdd m 0) b.1.1)) * Φ (σ ∘ Fin.castAdd 1))) := fun b hb ↦ by
    rw [integral_bond_quenchedExpectT hN β D h p q t (Finset.mem_filter.mp hb).2]; congr 1; congr 1
    · refine Finset.sum_congr rfl fun l _ ↦ congrArg (nuT hN β D h p q t) ?_
      ext σ; simp only [lastSpinProd_def, lastSpin_def, lastSiteIdx_def]; ring
    · congr 1; refine congrArg (nuT hN β D h p q t) ?_
      ext σ; simp only [Function.comp_apply, lastSpinProd_def, lastSpin_def, lastSiteIdx_def]; ring
  rw [Finset.sum_congr rfl hbond_each, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_comm, ← Finset.mul_sum]
  have heta1 : ∀ l : Fin m, nuT hN β D h p q t (fun σ ↦
      (Φ σ * lastSpin hN r σ) * Spin.toReal (σ l (lastSiteIdx hN))) =
      nuT hN β D h p q t (fun σ ↦ lastSpinProd hN r l σ * Φ σ) := fun l ↦
    congrArg (nuT hN β D h p q t) (by
      ext σ; simp only [lastSpinProd_def, lastSpin_def, lastSiteIdx_def]; ring)
  have heta2 : nuT hN β D h p q t (fun σ : Fin (m + 1) → Config N S ↦
      (Φ (σ ∘ Fin.castAdd 1) * lastSpin hN r (σ ∘ Fin.castAdd 1)) *
        Spin.toReal (σ (Fin.natAdd m 0) (lastSiteIdx hN))) =
      nuT hN β D h p q t (fun σ : Fin (m + 1) → Config N S ↦
        lastSpinProd hN (Fin.castAdd 1 r) (Fin.natAdd m 0) σ * Φ (σ ∘ Fin.castAdd 1)) :=
    congrArg (nuT hN β D h p q t) (by
      ext σ; simp only [Function.comp_apply, lastSpinProd_def, lastSpin_def, lastSiteIdx_def]; ring)
  dsimp only [sLast]; simp_rw [sum_sLast_nuT_mul hN β D h p q t, heta1, heta2, ← Finset.mul_sum]
  have hsc1 : (1 / (2 * Real.sqrt t) * (β / Real.sqrt (N : ℝ))) *
      (Real.sqrt t * (β / Real.sqrt (N : ℝ))) * (N : ℝ) = β ^ 2 / 2 := by
    field_simp [hsq_t_ne, hN_ne]; rw [sq (Real.sqrt (N : ℝ)), Real.mul_self_sqrt hN_pos.le]
  have hsc2 : (1 / (2 * Real.sqrt (1 - t)) * β * Real.sqrt q) *
      (Real.sqrt (1 - t) * β * Real.sqrt q) = (β ^ 2 / 2) * q := by
    field_simp [hsq_1t_ne]; rw [sq (Real.sqrt q), Real.mul_self_sqrt hq]
  have hfresh : nuT hN β D h p q t (fun σ : Fin (m + 1) → Config N S ↦
          lastSpinProd hN (Fin.castAdd 1 r) (Fin.natAdd m 0) σ *
            overlapMinus hN (Fin.castAdd 1 r) (Fin.natAdd m 0) σ * Φ (σ ∘ Fin.castAdd 1)) -
        q * nuT hN β D h p q t (fun σ : Fin (m + 1) → Config N S ↦
          lastSpinProd hN (Fin.castAdd 1 r) (Fin.natAdd m 0) σ * Φ (σ ∘ Fin.castAdd 1)) =
      nuT hN β D h p q t (fun σ : Fin (m + 1) → Config N S ↦
        lastSpinProd hN (Fin.castAdd 1 r) (Fin.natAdd m 0) σ *
          (overlapMinus hN (Fin.castAdd 1 r) (Fin.natAdd m 0) σ - q) * Φ (σ ∘ Fin.castAdd 1)) := by
    rw [← nuT_const_mul, ← nuT_sub]; exact congrArg (nuT hN β D h p q t) (by ext σ; ring)
  rw [← sum_targetOverlapGen_sub, ← hfresh]
  have hlin : ∀ s1 s2 e1 e2 d0 : ℝ,
      (1 / (2 * Real.sqrt t) * (β / Real.sqrt (N : ℝ))) *
          (Real.sqrt t * (β / Real.sqrt (N : ℝ)) * ((N : ℝ) * s1 - (m : ℝ) * ((N : ℝ) * s2))) -
        (1 / (2 * Real.sqrt (1 - t)) * β * Real.sqrt q) *
          (Real.sqrt (1 - t) * β * Real.sqrt q * (e1 - (m : ℝ) * e2)) - (β ^ 2 / 2) * (p - q) * d0 =
      (β ^ 2 / 2) * (s1 - q * e1 - (p - q) * d0) - (β ^ 2 / 2) * (m : ℝ) * (s2 - q * e2) :=
    fun s1 s2 e1 e2 d0 ↦ by
      linear_combination (s1 - (m : ℝ) * s2) * hsc1 - (e1 - (m : ℝ) * e2) * hsc2
  exact hlin _ _ _ _ _
private lemma lastSpinProd_comp {N S m₁ m₂ : ℕ} (hN : 1 ≤ N) (e : Fin m₁ → Fin m₂)
    (k l : Fin m₁) (σ : Fin m₂ → Config N S) :
    lastSpinProd hN k l (σ ∘ e) = lastSpinProd hN (e k) (e l) σ := by
  simp only [lastSpinProd_def, lastSpin_def, Function.comp_apply]
private lemma overlapMinus_comp {N S m₁ m₂ : ℕ} (hN : 1 ≤ N) (e : Fin m₁ → Fin m₂)
    (k l : Fin m₁) (σ : Fin m₂ → Config N S) :
    overlapMinus hN k l (σ ∘ e) = overlapMinus hN (e k) (e l) σ := by
  simp only [overlapMinus_def, overlap_def, lastSpinProd_def, lastSpin_def, Function.comp_apply]

/-- Differentiability of $s \mapsto \nu_s(f)$ at any $t \in (0, 1)$ when $1 \le N$ and $0 \le q$,
with derivative given by `nuTDerivGen hN β D h p q t f`. -/
theorem hasDerivAt_nuT_gen {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ) (hq : 0 ≤ q)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (f : (Fin n → Config N S) → ℝ) :
    HasDerivAt (fun s ↦ nuT hN β D h p q s f) (nuTDerivGen hN β D h p q t f) t := by
  refine (hasDerivAt_nuT_raw hN β D h p q ht f).congr_deriv ?_
  have h1 := fun k : Fin n ↦ integral_quenchedExpectT_mul_derivHamiltonianT hN β D h p q hq ht k f
  have h2 := integral_quenchedExpectT_mul_derivHamiltonianT hN β D h p q hq ht
    (Fin.natAdd n 0) (fun σ : Fin (n + 1) → Config N S ↦ f (σ ∘ Fin.castAdd 1))
  simp_rw [h1, h2]
  have hsplit_n1 : (∑ l : Fin (n + 1), nuT hN β D h p q t (fun σ : Fin (n + 1) → Config N S ↦
          lastSpinProd hN (Fin.natAdd n 0) l σ *
            (overlapMinus hN (Fin.natAdd n 0) l σ - targetOverlapGen p q (Fin.natAdd n 0) l) *
            f (σ ∘ Fin.castAdd 1))) =
        (∑ k : Fin n, nuT hN β D h p q t (fun σ : Fin (n + 1) → Config N S ↦
            lastSpinProd hN (Fin.castAdd 1 k) (Fin.natAdd n 0) σ *
              (overlapMinus hN (Fin.castAdd 1 k) (Fin.natAdd n 0) σ - q) *
              f (σ ∘ Fin.castAdd 1))) + nuT hN β D h p q t (fun σ : Fin (n + 2) → Config N S ↦
            lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ *
              (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ - p) *
              f (σ ∘ Fin.castAdd 2)) := by
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]; congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [finSumFinEquiv_apply_left]
      have hne : Fin.natAdd n (0 : Fin 1) ≠ Fin.castAdd 1 k := by
        intro heq; have hv : n + 0 = k.1 := congrArg Fin.val heq; omega
      rw [targetOverlapGen_of_ne p q hne]; exact congrArg (nuT hN β D h p q t)
        (funext fun σ ↦ by rw [lastSpinProd_comm, overlapMinus_comm])
    · rw [Fin.sum_univ_one]; simp only [finSumFinEquiv_apply_right, targetOverlapGen_self]
      let emb : Fin (n + 1) ↪ Fin (n + 2) := Fin.castLEEmb (by omega)
      rw [← nuT_reindex hN β D h p q t emb]; exact congrArg (nuT hN β D h p q t) (funext fun σ ↦ by
        rw [lastSpinProd_comp, overlapMinus_comp,
          show emb (Fin.natAdd n 0) = Fin.natAdd n 0 by ext; simp [emb],
          show (σ ∘ emb) ∘ Fin.castAdd 1 = σ ∘ Fin.castAdd 2 by ext; rfl])
  have hfresh_n2 : nuT hN β D h p q t (fun σ : Fin ((n + 1) + 1) → Config N S ↦
          lastSpinProd hN (Fin.castAdd 1 (Fin.natAdd n 0)) (Fin.natAdd (n + 1) 0) σ *
            (overlapMinus hN (Fin.castAdd 1 (Fin.natAdd n 0)) (Fin.natAdd (n + 1) 0) σ - q) *
            f ((σ ∘ Fin.castAdd 1) ∘ Fin.castAdd 1)) =
        nuT hN β D h p q t (fun σ : Fin (n + 2) → Config N S ↦
          lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ *
            (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ - q) * f (σ ∘ Fin.castAdd 2)) := by
    let eqv : Fin ((n + 1) + 1) ≃ Fin (n + 2) := finCongr (by omega)
    rw [← nuT_comp_equiv hN β D h p q t eqv]; exact congrArg (nuT hN β D h p q t) (funext fun σ ↦ by
      rw [lastSpinProd_comp, overlapMinus_comp,
        show eqv (Fin.castAdd 1 (Fin.natAdd n 0)) = Fin.natAdd n 0 by ext; simp [eqv],
        show eqv (Fin.natAdd (n + 1) 0) = Fin.natAdd n 1 by ext; simp [eqv],
        show ((σ ∘ eqv) ∘ Fin.castAdd 1) ∘ Fin.castAdd 1 = σ ∘ Fin.castAdd 2 by ext; rfl])
  have hcross : ∀ k : Fin n, (n : ℝ) * nuT hN β D h p q t (fun σ : Fin (n + 1) → Config N S ↦
          lastSpinProd hN (Fin.castAdd 1 k) (Fin.natAdd n 0) σ *
            (overlapMinus hN (Fin.castAdd 1 k) (Fin.natAdd n 0) σ - q) * f (σ ∘ Fin.castAdd 1)) =
        ∑ l : Fin n, nuT hN β D h p q t (fun σ : Fin (n + n) → Config N S ↦
          lastSpinProd hN (Fin.castAdd n k) (Fin.natAdd n l) σ *
            (overlapMinus hN (Fin.castAdd n k) (Fin.natAdd n l) σ - q) *
            f (σ ∘ Fin.castAdd n)) := fun k ↦ by
    have hl_eq : ∀ l : Fin n, nuT hN β D h p q t (fun σ : Fin (n + n) → Config N S ↦
          lastSpinProd hN (Fin.castAdd n k) (Fin.natAdd n l) σ *
            (overlapMinus hN (Fin.castAdd n k) (Fin.natAdd n l) σ - q) * f (σ ∘ Fin.castAdd n)) =
        nuT hN β D h p q t (fun σ : Fin (n + 1) → Config N S ↦
          lastSpinProd hN (Fin.castAdd 1 k) (Fin.natAdd n 0) σ *
            (overlapMinus hN (Fin.castAdd 1 k) (Fin.natAdd n 0) σ - q) *
            f (σ ∘ Fin.castAdd 1)) := fun l ↦ by
      let embFun : Fin (n + 1) → Fin (n + n) :=
        fun i ↦ if hi : i.1 < n then Fin.castAdd n ⟨i.1, hi⟩ else Fin.natAdd n l
      let emb : Fin (n + 1) ↪ Fin (n + n) := ⟨embFun, fun i j hij ↦ by
        have hv : (embFun i).1 = (embFun j).1 := congrArg Fin.val hij; dsimp only [embFun] at hv
        by_cases hi : i.1 < n <;> by_cases hj : j.1 < n <;>
          simp only [hi, hj, ↓reduceDIte, Fin.val_castAdd, Fin.val_natAdd] at hv <;> omega⟩
      rw [← nuT_reindex hN β D h p q t emb]; exact congrArg (nuT hN β D h p q t) (funext fun σ ↦ by
        rw [lastSpinProd_comp, overlapMinus_comp,
          show emb (Fin.castAdd 1 k) = Fin.castAdd n k by ext; simp [emb, embFun, k.isLt],
          show emb (Fin.natAdd n 0) = Fin.natAdd n l by ext; simp [emb, embFun],
          show (σ ∘ emb) ∘ Fin.castAdd 1 = σ ∘ Fin.castAdd n from funext fun i ↦
            congrArg σ (Fin.ext (by simp [emb, embFun, i.isLt]))])
    simp_rw [hl_eq]; simp
  rw [hsplit_n1, hfresh_n2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    nuTDerivGen_def]; simp_rw [← hcross, ← Finset.mul_sum]; push_cast; ring

/-- Derivative of $s \mapsto \nu_s(f)$ at $t \in (0, 1)$ when $1 \le N$ and $0 \le q$. -/
theorem deriv_nuT_gen {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ) (hq : 0 ≤ q)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (f : (Fin n → Config N S) → ℝ) :
    deriv (fun s ↦ nuT hN β D h p q s f) t = nuTDerivGen hN β D h p q t f :=
  (hasDerivAt_nuT_gen hN β D h p q hq ht f).deriv

/-- Cavity differentiation formula for $2 \frac{d}{dt} \nu_t(f)$ on $t \in (0, 1)$ for any
$n$-replica observable $f$ at general overlap parameters $(p, q)$ with $0 \le q$. -/
theorem lem_derivative_gen {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ) (hq : 0 ≤ q)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (f : (Fin n → Config N S) → ℝ) :
    2 * deriv (fun s ↦ nuT hN β D h p q s f) t =
      β ^ 2 * ∑ k : Fin n, ∑ l : Fin n, nuT hN β D h p q t (fun σ : Fin n → Config N S ↦
          lastSpinProd hN k l σ * (overlapMinus hN k l σ - targetOverlapGen p q k l) * f σ) -
        2 * β ^ 2 * ∑ k : Fin n, ∑ l : Fin n, nuT hN β D h p q t (fun σ : Fin (n + n) → Config N S ↦
          lastSpinProd hN (Fin.castAdd n k) (Fin.natAdd n l) σ *
            (overlapMinus hN (Fin.castAdd n k) (Fin.natAdd n l) σ - q) * f (σ ∘ Fin.castAdd n)) +
        β ^ 2 * (n : ℝ) * ((n : ℝ) + 1) * nuT hN β D h p q t (fun σ : Fin (n + 2) → Config N S ↦
          lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ *
            (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 1) σ - q) * f (σ ∘ Fin.castAdd 2)) -
        β ^ 2 * (n : ℝ) * nuT hN β D h p q t (fun σ : Fin (n + 2) → Config N S ↦
          lastSpinProd hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ *
            (overlapMinus hN (Fin.natAdd n 0) (Fin.natAdd n 0) σ - p) *
            f (σ ∘ Fin.castAdd 2)) := by
  rw [deriv_nuT_gen hN β D h p q hq ht f, nuTDerivGen_def]; ring


end Papers.arxiv_2312_15774
