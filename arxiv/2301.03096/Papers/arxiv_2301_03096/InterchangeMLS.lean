module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Polaczyk,
   "Concentration bounds for sampling without replacement and Hoeffding statistics",
   arXiv:2301.03096 (v1), https://arxiv.org/abs/2301.03096. Original paper copyright (c) 2023
   Bartłomiej Polaczyk, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import PaperLib.Probability.LogSobolev.Interchange

import PaperLib.Probability.LogSobolev.Entropy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.GroupTheory.Perm.Fin

/-!
# Interchange Process Dirichlet Form and Modified Logarithmic Sobolev Inequality

This module formalizes the preliminaries of Section 1.2 of Bartłomiej Polaczyk,
*Concentration bounds for sampling without replacement and Hoeffding statistics*
(`arXiv:2301.03096v1`, https://arxiv.org/abs/2301.03096), under standard Lean axioms.
The interchange generator, symmetric Dirichlet form, and modified logarithmic Sobolev inequality
are imported from `PaperLib.Probability.LogSobolev.Interchange` and instantiated in
`namespace Papers.arxiv_2301_03096`, alongside a sharpened one-sided Bregman modified
logarithmic Sobolev inequality on `Equiv.Perm (Fin n)`:

1. **Interchange process generator and Dirichlet form**: `interchangeGenerator` and
   `interchangeDirichletForm` on `Equiv.Perm (Fin n)` equipped with
   `Equiv.Perm.uniformMeasure (Fin n)`, together with the positive-part reversibility identity for
   monotone transformations.
2. **Modified logarithmic Sobolev inequality (Gao–Quastel / Bobkov–Tetali)**:
   `((n : ℝ) - 1)⁻¹ * (Equiv.Perm.uniformMeasure (Fin n)).entropy f ≤
     interchangeDirichletForm f (fun σ ↦ Real.log (f σ))`
   for `2 ≤ n` and every strictly positive observable `f : Equiv.Perm (Fin n) → ℝ`.
3. **Exponential-tilt mLS inequality**:
   `(Equiv.Perm.uniformMeasure (Fin n)).entropy (fun σ ↦ Real.exp (l * g σ)) ≤
     (l / (n : ℝ)) * ∫ σ, Real.exp (l * g σ) * ∑ i, ∑ j,
       max (1 - Real.exp (-l * (g σ - g (σ * Equiv.swap i j)))) 0 *
         max (g σ - g (σ * Equiv.swap i j)) 0 ∂Equiv.Perm.uniformMeasure (Fin n)`
   for all `1 ≤ n`, `g : Equiv.Perm (Fin n) → ℝ`, and `0 ≤ l`.
4. **One-sided Bregman interchange mLS inequality**:
   for `1 ≤ n` and `f > 0`,
   `(Equiv.Perm.uniformMeasure (Fin n)).entropy f ≤
     (n : ℝ)⁻¹ * ∫ σ, ∑ i, ∑ j, oneSidedEntropyDefect (f σ) (f (σ * Equiv.swap i j)) ∂π_n`,
   specializing for `f = exp (l * g)` (`0 ≤ l`) to the Bregman form
   `entropy_exp_le_interchange_bregman` and the sharp quadratic form
   `entropy_exp_le_half_interchange_sq` with factor `l ^ 2 / (2 * n)`.

## Main declarations

* `Papers.arxiv_2301_03096.interchangeGenerator`,
  `Papers.arxiv_2301_03096.interchangeDirichletForm`: generator and symmetric Dirichlet form of
  the discrete interchange process on `Equiv.Perm (Fin n)`.
* `Papers.arxiv_2301_03096.inv_sub_one_mul_entropy_le_interchangeDirichletForm`: modified
  logarithmic Sobolev inequality with constant `ρ₀ = 1 / (n - 1)` for `2 ≤ n`.
* `Papers.arxiv_2301_03096.entropy_exp_le_interchange_posPart`: exponential-tilt modified
  log-Sobolev inequality for all `1 ≤ n` and `0 ≤ l`.
* `Papers.arxiv_2301_03096.oneSidedEntropyDefect`,
  `Papers.arxiv_2301_03096.entropy_le_interchange_oneSidedEntropyDefect`,
  `Papers.arxiv_2301_03096.entropy_exp_le_interchange_bregman`,
  `Papers.arxiv_2301_03096.entropy_exp_le_half_interchange_sq`: one-sided Bregman and sharp
  quadratic exponential-tilt modified log-Sobolev inequalities on `Equiv.Perm (Fin n)`.

## Source correspondence

* `sampling.tex`, Section 1.2 (lines 93–145) and Section 2
  (lines 179–187):
  - Interchange generator $L$ (lines 96–104) ↔ `Papers.arxiv_2301_03096.interchangeGenerator`.
  - Dirichlet form $\mathcal{E}(f, g)$ and positive-part formula (lines 110–134) ↔
    `Papers.arxiv_2301_03096.interchangeDirichletForm`,
    `Papers.arxiv_2301_03096.interchangeDirichletForm_eq_posPart_of_antitone`.
  - Modified log-Sobolev inequality (Eq. (1.1), lines 136–144) ↔
    `Papers.arxiv_2301_03096.inv_sub_one_mul_entropy_le_interchangeDirichletForm`.
  - Exponential-tilt mLS specialization (lines 180–187) ↔
    `Papers.arxiv_2301_03096.entropy_exp_le_interchange_posPart`.
-/

public section

open MeasureTheory Equiv

namespace Papers.arxiv_2301_03096

/-- Generator of the discrete interchange process on `Perm (Fin n)`:
`(L f)(σ) = (n * (n - 1))⁻¹ * ∑ i, ∑ j, (f (σ * swap i j) - f σ)`. -/
@[expose] noncomputable def interchangeGenerator {n : ℕ} (f : Perm (Fin n) → ℝ)
    (σ : Perm (Fin n)) : ℝ :=
  Equiv.Perm.interchangeGenerator f σ

/-- Definitional unfolding of `interchangeGenerator`. -/
theorem interchangeGenerator_def {n : ℕ} (f : Perm (Fin n) → ℝ) (σ : Perm (Fin n)) :
    interchangeGenerator f σ =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (f (σ * Equiv.swap i j) - f σ) :=
  Equiv.Perm.interchangeGenerator_def f σ

/-- Symmetric Dirichlet form of the discrete interchange process on `Perm (Fin n)` with respect to
`Equiv.Perm.uniformMeasure (Fin n)`. -/
@[expose] noncomputable def interchangeDirichletForm {n : ℕ} [MeasurableSpace (Perm (Fin n))]
    (f g : Perm (Fin n) → ℝ) : ℝ :=
  Equiv.Perm.interchangeDirichletForm f g

/-- Definitional unfolding of `interchangeDirichletForm`. -/
theorem interchangeDirichletForm_def {n : ℕ} [MeasurableSpace (Perm (Fin n))]
    (f g : Perm (Fin n) → ℝ) :
    interchangeDirichletForm f g =
      (2 * ((n : ℝ) * ((n : ℝ) - 1)))⁻¹ *
        ∫ σ : Perm (Fin n),
          ∑ i : Fin n, ∑ j : Fin n,
            (f (σ * Equiv.swap i j) - f σ) * (g (σ * Equiv.swap i j) - g σ)
          ∂Perm.uniformMeasure (Fin n) :=
  Equiv.Perm.interchangeDirichletForm_def f g

/-- Positive-part reversibility identity for `interchangeDirichletForm` when `f` and `g` share the
same monotonicity (`g σ ≤ g τ → f σ ≤ f τ`). -/
theorem interchangeDirichletForm_eq_posPart_of_antitone {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (f g : Perm (Fin n) → ℝ) (hmono : ∀ σ τ, g σ ≤ g τ → f σ ≤ f τ) :
    interchangeDirichletForm f g =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∫ σ : Perm (Fin n),
          ∑ i : Fin n, ∑ j : Fin n,
            max (g (σ * Equiv.swap i j) - g σ) 0 * max (f (σ * Equiv.swap i j) - f σ) 0
          ∂Perm.uniformMeasure (Fin n) :=
  Equiv.Perm.interchangeDirichletForm_eq_posPart_of_antitone f g hmono

/-- **Modified logarithmic Sobolev inequality for the interchange process** (`2 ≤ n`):
for every strictly positive observable `f : Perm (Fin n) → ℝ`,
`((n : ℝ) - 1)⁻¹ * (uniformMeasure (Fin n)).entropy f ≤
  interchangeDirichletForm f (fun σ ↦ Real.log (f σ))`. -/
theorem inv_sub_one_mul_entropy_le_interchangeDirichletForm {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (hn : 2 ≤ n) (f : Perm (Fin n) → ℝ) (hf : ∀ σ : Perm (Fin n), 0 < f σ) :
    ((n : ℝ) - 1)⁻¹ * (Perm.uniformMeasure (Fin n)).entropy f ≤
      interchangeDirichletForm f (fun σ ↦ Real.log (f σ)) :=
  Equiv.Perm.inv_sub_one_mul_entropy_le_interchangeDirichletForm hn f hf

/-- **Exponential-tilt modified log-Sobolev inequality** for the interchange process (`1 ≤ n`,
`0 ≤ l`):
`(uniformMeasure (Fin n)).entropy (fun σ ↦ Real.exp (l * g σ)) ≤
  (l / (n : ℝ)) * ∫ σ, Real.exp (l * g σ) * ∑ i, ∑ j,
    max (1 - Real.exp (-l * (g σ - g (σ * Equiv.swap i j)))) 0 *
      max (g σ - g (σ * Equiv.swap i j)) 0 ∂uniformMeasure (Fin n)`. -/
theorem entropy_exp_le_interchange_posPart {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (hn : 1 ≤ n) (g : Perm (Fin n) → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    (Perm.uniformMeasure (Fin n)).entropy (fun σ ↦ Real.exp (l * g σ)) ≤
      (l / (n : ℝ)) *
        ∫ σ : Perm (Fin n),
          Real.exp (l * g σ) *
            ∑ i : Fin n, ∑ j : Fin n,
              max (1 - Real.exp (-l * (g σ - g (σ * Equiv.swap i j)))) 0 *
                max (g σ - g (σ * Equiv.swap i j)) 0
          ∂Perm.uniformMeasure (Fin n) :=
  Equiv.Perm.entropy_exp_le_interchange_posPart hn g hl

/-! ### One-sided Bregman interchange modified log-Sobolev inequality -/

section OneSidedBregmanMLS

open Finset

/-- One-sided relative-entropy Bregman defect:
`oneSidedEntropyDefect u v = u * Real.log (u / v) - (u - v)` when `v < u`, and `0` otherwise. -/
@[expose] noncomputable def oneSidedEntropyDefect (u v : ℝ) : ℝ :=
  if v < u then u * Real.log (u / v) - (u - v) else 0

/-- Definitional unfolding of `oneSidedEntropyDefect`. -/
theorem oneSidedEntropyDefect_def (u v : ℝ) :
    oneSidedEntropyDefect u v = if v < u then u * Real.log (u / v) - (u - v) else 0 :=
  rfl

private lemma oneSidedEntropyDefect_self (u : ℝ) : oneSidedEntropyDefect u u = 0 := by
  simp [oneSidedEntropyDefect]

private lemma oneSidedEntropyDefect_of_le {u v : ℝ} (huv : u ≤ v) :
    oneSidedEntropyDefect u v = 0 := by
  simp [oneSidedEntropyDefect, not_lt.mpr huv]

private lemma oneSidedEntropyDefect_of_ge {u v : ℝ} (hv : 0 < v) (hvu : v ≤ u) :
    oneSidedEntropyDefect u v = u * Real.log (u / v) - (u - v) := by
  rcases hvu.eq_or_lt with rfl | hlt
  · simp [oneSidedEntropyDefect, div_self hv.ne']
  · simp [oneSidedEntropyDefect, hlt]

private lemma linear_le_oneSidedEntropyDefect {u v t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht : 0 ≤ t) : u * t - v * (Real.exp t - 1) ≤ oneSidedEntropyDefect u v := by
  by_cases hlt : v < u
  · simp only [oneSidedEntropyDefect, hlt, ↓reduceIte]
    have hexp := Real.add_one_le_exp (t - Real.log (u / v))
    have hre : v * Real.exp t = u * Real.exp (t - Real.log (u / v)) := by
      rw [Real.exp_sub, Real.exp_log (div_pos hu hv)]
      field_simp [hu.ne', hv.ne']
    have h1 := mul_le_mul_of_nonneg_left hexp hu.le
    linarith
  · simp only [oneSidedEntropyDefect, hlt, ↓reduceIte]
    have hle : u ≤ v := not_lt.mp hlt
    have hexp : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    nlinarith

private lemma oneSidedEntropyDefect_nonneg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    0 ≤ oneSidedEntropyDefect u v := by
  simpa using linear_le_oneSidedEntropyDefect hu hv le_rfl

/-- **Joint convexity of `oneSidedEntropyDefect`** on `(0, ∞) × (0, ∞)` for normalized nonnegative
weights. -/
theorem oneSidedEntropyDefect_weighted_sum_le {ι : Type*} (s : Finset ι) (w u v : ι → ℝ)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hu_pos : ∀ i ∈ s, 0 < u i) (hv_pos : ∀ i ∈ s, 0 < v i) :
    oneSidedEntropyDefect (∑ i ∈ s, w i * u i) (∑ i ∈ s, w i * v i) ≤
      ∑ i ∈ s, w i * oneSidedEntropyDefect (u i) (v i) := by
  let U : ℝ := ∑ i ∈ s, w i * u i
  let V : ℝ := ∑ i ∈ s, w i * v i
  have hw_ex : ∃ i ∈ s, 0 < w i := by
    by_contra h
    push Not at h
    have : ∑ i ∈ s, w i = 0 := Finset.sum_eq_zero fun i hi ↦ le_antisymm (h i hi) (hw_nn i hi)
    linarith
  obtain ⟨i₀, hi₀, hw₀⟩ := hw_ex
  have hU_pos : 0 < U :=
    Finset.sum_pos' (fun i hi ↦ mul_nonneg (hw_nn i hi) (hu_pos i hi).le)
      ⟨i₀, hi₀, mul_pos hw₀ (hu_pos i₀ hi₀)⟩
  have hV_pos : 0 < V :=
    Finset.sum_pos' (fun i hi ↦ mul_nonneg (hw_nn i hi) (hv_pos i hi).le)
      ⟨i₀, hi₀, mul_pos hw₀ (hv_pos i₀ hi₀)⟩
  by_cases hlt : V < U
  · let t : ℝ := Real.log (U / V)
    have ht_nn : 0 ≤ t := Real.log_nonneg ((one_le_div hV_pos).mpr hlt.le)
    have hEq : oneSidedEntropyDefect U V = U * t - V * (Real.exp t - 1) := by
      simp only [oneSidedEntropyDefect, hlt, ↓reduceIte, t]
      rw [Real.exp_log (div_pos hU_pos hV_pos), mul_sub, mul_div_cancel₀ U hV_pos.ne', mul_one]
    rw [hEq]
    have hlin : U * t - V * (Real.exp t - 1) =
        ∑ i ∈ s, w i * (u i * t - v i * (Real.exp t - 1)) := by
      simp only [U, V, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc]
    rw [hlin]
    exact Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left
        (linear_le_oneSidedEntropyDefect (hu_pos i hi) (hv_pos i hi) ht_nn) (hw_nn i hi)
  · rw [oneSidedEntropyDefect_of_le (not_lt.mp hlt)]
    exact Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hw_nn i hi) (oneSidedEntropyDefect_nonneg (hu_pos i hi) (hv_pos i hi))

private lemma weighted_entropy_le_oneSidedEntropyDefect_aux :
    ∀ k : ℕ, ∀ {ι : Type*} (s : Finset ι), #s = k → s.Nonempty →
      ∀ (w g : ι → ℝ), (∀ i ∈ s, 0 ≤ w i) → (∑ i ∈ s, w i = 1) → (∀ i ∈ s, 0 < g i) →
        (∑ i ∈ s, w i * (g i * Real.log (g i))) -
            (∑ i ∈ s, w i * g i) * Real.log (∑ i ∈ s, w i * g i) ≤
          ∑ i ∈ s, ∑ j ∈ s, w i * w j * oneSidedEntropyDefect (g i) (g j)
  | 0, _, s, hk, hs_ne, _, _, _, _, _ => by
      exfalso; exact hs_ne.ne_empty (Finset.card_eq_zero.mp hk)
  | 1, _, s, hk, _, w, g, _, hw_sum, _ => by
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hk
      simp only [Finset.sum_singleton] at hw_sum ⊢
      simp [hw_sum, oneSidedEntropyDefect_self]
  | m + 2, ι, s, hk, hs_ne, w, g, hw_nn, hw_sum, hg_pos => by
      classical
      obtain ⟨a, ha_mem, ha_max⟩ := s.exists_max_image g hs_ne
      let s' : Finset ι := s.erase a
      have hs'_card : #s' = m + 1 := by
        rw [Finset.card_erase_of_mem ha_mem, hk]; omega
      have hs'_ne : s'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨b, hb_mem, hb_max⟩ := s'.exists_max_image g hs'_ne
      have hb_in_s : b ∈ s := Finset.mem_of_mem_erase hb_mem
      have hba : g b ≤ g a := ha_max b hb_in_s
      have hgb_pos : 0 < g b := hg_pos b hb_in_s
      have hw_s'_sum : ∑ j ∈ s', w j = 1 - w a := by
        have h := Finset.add_sum_erase s w ha_mem
        linarith
      let M : ℝ → ℝ := fun x ↦ w a * x + ∑ j ∈ s', w j * g j
      have hM_pos : ∀ x : ℝ, 0 < x → 0 < M x := fun x hx ↦ by
        have hsum_ge : 0 < ∑ i ∈ s, w i * (if i = a then x else g i) := by
          obtain ⟨i₀, hi₀, hw₀⟩ : ∃ i ∈ s, 0 < w i := by
            by_contra h
            push Not at h
            have : ∑ i ∈ s, w i = 0 :=
              Finset.sum_eq_zero fun i hi ↦ le_antisymm (h i hi) (hw_nn i hi)
            linarith
          refine Finset.sum_pos' (fun i hi ↦ ?_) ⟨i₀, hi₀, ?_⟩
          · split_ifs
            · exact mul_nonneg (hw_nn i hi) hx.le
            · exact mul_nonneg (hw_nn i hi) (hg_pos i hi).le
          · split_ifs
            · exact mul_pos hw₀ hx
            · exact mul_pos hw₀ (hg_pos i₀ hi₀)
        have hMeq : M x = ∑ i ∈ s, w i * (if i = a then x else g i) := by
          rw [← Finset.add_sum_erase s (fun i ↦ w i * (if i = a then x else g i)) ha_mem]
          simp only [↓reduceIte, M]
          congr 1
          exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
        rw [hMeq]
        exact hsum_ge
      let D : ℝ → ℝ := fun x ↦
        w a * (∑ j ∈ s', w j * (x * Real.log (x / g j) - (x - g j))) +
          (∑ i ∈ s', ∑ j ∈ s', w i * w j * oneSidedEntropyDefect (g i) (g j)) -
          (w a * (x * Real.log x) + (∑ j ∈ s', w j * (g j * Real.log (g j))) -
            M x * Real.log (M x))
      have hD_deriv : ∀ x : ℝ, 0 < x →
          HasDerivAt D
            (w a * (Real.log (M x) - (w a * Real.log x + ∑ j ∈ s', w j * Real.log (g j)))) x := by
        intro x hx
        have hMx : 0 < M x := hM_pos x hx
        have hyl : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (Real.log x + 1) x := by
          have h0 : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
            (hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')
          exact h0.congr_deriv (by field_simp [hx.ne'])
        have hterm : ∀ j ∈ s',
            HasDerivAt (fun y : ℝ ↦ w j * (y * Real.log (y / g j) - (y - g j)))
              (w j * (Real.log x - Real.log (g j))) x := fun j hj ↦ by
          have hgj : 0 < g j := hg_pos j (Finset.mem_of_mem_erase hj)
          have h1 : HasDerivAt (fun y : ℝ ↦ y * Real.log y - y * Real.log (g j) - y + g j)
              (Real.log x - Real.log (g j)) x := by
            have h2 := ((hyl.fun_sub ((hasDerivAt_id x).mul_const (Real.log (g j)))).fun_sub
              (hasDerivAt_id x)).add_const (g j)
            exact h2.congr_deriv (by ring)
          have hcongr : (fun y : ℝ ↦ y * Real.log (y / g j) - (y - g j)) =ᶠ[nhds x]
              fun y : ℝ ↦ y * Real.log y - y * Real.log (g j) - y + g j := by
            filter_upwards [eventually_gt_nhds hx] with y hy
            rw [Real.log_div hy.ne' hgj.ne']; ring
          exact (h1.congr_of_eventuallyEq hcongr).const_mul (w j)
        have hsum_d :
            HasDerivAt (fun y : ℝ ↦ w a * ∑ j ∈ s', w j * (y * Real.log (y / g j) - (y - g j)))
              (w a * ∑ j ∈ s', w j * (Real.log x - Real.log (g j))) x :=
          (HasDerivAt.fun_sum hterm).const_mul (w a)
        have hxlog : HasDerivAt (fun y : ℝ ↦ w a * (y * Real.log y))
            (w a * (Real.log x + 1)) x := hyl.const_mul (w a)
        have hMd : HasDerivAt M (w a) x := by
          simpa [M] using ((hasDerivAt_id x).const_mul (w a)).add_const (∑ j ∈ s', w j * g j)
        have hMlog : HasDerivAt (fun y : ℝ ↦ M y * Real.log (M y))
            (w a * (Real.log (M x) + 1)) x := by
          have h1 := hMd.mul (hMd.log hMx.ne')
          exact h1.congr_deriv (by field_simp [hMx.ne'])
        have hall := (hsum_d.add_const
          (∑ i ∈ s', ∑ j ∈ s', w i * w j * oneSidedEntropyDefect (g i) (g j))).fun_sub
          ((hxlog.add_const (∑ j ∈ s', w j * (g j * Real.log (g j)))).fun_sub hMlog)
        refine hall.congr_deriv ?_
        have hsum_split :
            ∑ j ∈ s', w j * (Real.log x - Real.log (g j)) =
              (1 - w a) * Real.log x - ∑ j ∈ s', w j * Real.log (g j) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_s'_sum]
        rw [hsum_split]
        ring
      have hD_deriv_nn : ∀ x ∈ Set.Icc (g b) (g a),
          0 ≤ w a * (Real.log (M x) - (w a * Real.log x + ∑ j ∈ s', w j * Real.log (g j))) := by
        intro x hx
        have hx_pos : 0 < x := lt_of_lt_of_le hgb_pos hx.1
        have hMx_pos : 0 < M x := hM_pos x hx_pos
        have hterm : ∀ i ∈ s,
            w i * (Real.log (if i = a then x else g i) - Real.log (M x)) ≤
              w i * ((if i = a then x else g i) / M x - 1) := fun i hi ↦ by
          have hp : 0 < (if i = a then x else g i) := by
            split_ifs
            · exact hx_pos
            · exact hg_pos i hi
          have hlog : Real.log (if i = a then x else g i) - Real.log (M x) ≤
              (if i = a then x else g i) / M x - 1 := by
            rw [← Real.log_div hp.ne' hMx_pos.ne']
            exact Real.log_le_sub_one_of_pos (div_pos hp hMx_pos)
          exact mul_le_mul_of_nonneg_left hlog (hw_nn i hi)
        have hsum_le := Finset.sum_le_sum hterm
        have hLHS : ∑ i ∈ s, w i * (Real.log (if i = a then x else g i) - Real.log (M x)) =
            (w a * Real.log x + ∑ j ∈ s', w j * Real.log (g j)) - Real.log (M x) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
          congr 1
          rw [← Finset.add_sum_erase s (fun i ↦ w i * Real.log (if i = a then x else g i)) ha_mem]
          simp only [↓reduceIte]
          congr 1
          exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
        have hRHS : ∑ i ∈ s, w i * ((if i = a then x else g i) / M x - 1) = 0 := by
          have hMeq : ∑ i ∈ s, w i * (if i = a then x else g i) = M x := by
            rw [← Finset.add_sum_erase s (fun i ↦ w i * (if i = a then x else g i)) ha_mem]
            simp only [↓reduceIte, M]
            congr 1
            exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div,
            hMeq, hw_sum, div_self hMx_pos.ne', sub_self]
        rw [hLHS, hRHS] at hsum_le
        exact mul_nonneg (hw_nn a ha_mem) (by linarith)
      have hD_mono : MonotoneOn D (Set.Icc (g b) (g a)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
        · intro x hx
          exact (hD_deriv x (lt_of_lt_of_le hgb_pos hx.1)).continuousAt.continuousWithinAt
        · rw [interior_Icc]
          intro x hx
          exact (hD_deriv x (lt_trans hgb_pos hx.1)).differentiableAt.differentiableWithinAt
        · rw [interior_Icc]
          intro x hx
          rw [(hD_deriv x (lt_trans hgb_pos hx.1)).deriv]
          exact hD_deriv_nn x ⟨hx.1.le, hx.2.le⟩
      have hD_le : D (g b) ≤ D (g a) := hD_mono ⟨le_rfl, hba⟩ ⟨hba, le_rfl⟩ hba
      let w' : ι → ℝ := fun i ↦ if i = b then w b + w a else w i
      have hw'_nn : ∀ i ∈ s', 0 ≤ w' i := fun i hi ↦ by
        dsimp only [w']
        split_ifs
        · exact add_nonneg (hw_nn b hb_in_s) (hw_nn a ha_mem)
        · exact hw_nn i (Finset.mem_of_mem_erase hi)
      have hw'_sum : ∑ i ∈ s', w' i = 1 := by
        have hsplit : ∀ i ∈ s', w' i = w i + (if i = b then w a else 0) := fun i _ ↦ by
          dsimp only [w']
          by_cases h : i = b
          · subst h; simp
          · simp [h]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' s' b]
        simp only [hb_mem, ↓reduceIte, hw_s'_sum]
        ring
      have hIH := weighted_entropy_le_oneSidedEntropyDefect_aux (m + 1) s' hs'_card hs'_ne w' g
        hw'_nn hw'_sum (fun i hi ↦ hg_pos i (Finset.mem_of_mem_erase hi))
      have hDb_eq :
          D (g b) =
            (∑ i ∈ s', ∑ j ∈ s', w' i * w' j * oneSidedEntropyDefect (g i) (g j)) -
              ((∑ i ∈ s', w' i * (g i * Real.log (g i))) -
                (∑ i ∈ s', w' i * g i) * Real.log (∑ i ∈ s', w' i * g i)) := by
        have hM_gb : ∑ i ∈ s', w' i * g i = M (g b) := by
          have hsplit : ∀ i ∈ s', w' i * g i = w i * g i + (if i = b then w a * g b else 0) :=
            fun i _ ↦ by
              dsimp only [w']
              by_cases h : i = b
              · subst h; simp; ring
              · simp [h]
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' s' b]
          simp only [hb_mem, ↓reduceIte, M]
          ring
        have hEnt_gb : ∑ i ∈ s', w' i * (g i * Real.log (g i)) =
            w a * (g b * Real.log (g b)) + ∑ j ∈ s', w j * (g j * Real.log (g j)) := by
          have hsplit : ∀ i ∈ s', w' i * (g i * Real.log (g i)) =
              w i * (g i * Real.log (g i)) +
                (if i = b then w a * (g b * Real.log (g b)) else 0) := fun i _ ↦ by
            dsimp only [w']
            by_cases h : i = b
            · subst h; simp; ring
            · simp [h]
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' s' b]
          simp only [hb_mem, ↓reduceIte]
          ring
        have hRHS_gb :
            ∑ i ∈ s', ∑ j ∈ s', w' i * w' j * oneSidedEntropyDefect (g i) (g j) =
              w a * (∑ j ∈ s', w j * (g b * Real.log (g b / g j) - (g b - g j))) +
                ∑ i ∈ s', ∑ j ∈ s', w i * w j * oneSidedEntropyDefect (g i) (g j) := by
          have hinner : ∀ i ∈ s',
              ∑ j ∈ s', w' i * w' j * oneSidedEntropyDefect (g i) (g j) =
                ∑ j ∈ s', w' i * w j * oneSidedEntropyDefect (g i) (g j) := fun i hi ↦ by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            dsimp only [w']
            by_cases hjb : j = b
            · subst hjb
              rw [oneSidedEntropyDefect_of_le (hb_max i hi), mul_zero, mul_zero]
            · simp [hjb]
          rw [Finset.sum_congr rfl hinner]
          have houter : ∀ i ∈ s',
              (∑ j ∈ s', w' i * w j * oneSidedEntropyDefect (g i) (g j)) =
                (∑ j ∈ s', w i * w j * oneSidedEntropyDefect (g i) (g j)) +
                  if i = b then
                    w a * ∑ j ∈ s', w j * (g b * Real.log (g b / g j) - (g b - g j))
                  else 0 := fun i _ ↦ by
            dsimp only [w']
            by_cases hib : i = b
            · subst hib
              simp only [↓reduceIte, Finset.mul_sum]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [oneSidedEntropyDefect_of_ge (hg_pos j (Finset.mem_of_mem_erase hj)) (hb_max j hj)]
              ring
            · simp [hib]
          rw [Finset.sum_congr rfl houter, Finset.sum_add_distrib, Finset.sum_ite_eq' s' b]
          simp only [hb_mem, ↓reduceIte]
          ring
        rw [hM_gb, hEnt_gb, hRHS_gb]
      have hDa_eq :
          D (g a) =
            (∑ i ∈ s, ∑ j ∈ s, w i * w j * oneSidedEntropyDefect (g i) (g j)) -
              ((∑ i ∈ s, w i * (g i * Real.log (g i))) -
                (∑ i ∈ s, w i * g i) * Real.log (∑ i ∈ s, w i * g i)) := by
        have hM_ga : ∑ i ∈ s, w i * g i = M (g a) :=
          (Finset.add_sum_erase s (fun i ↦ w i * g i) ha_mem).symm
        have hEnt_ga : ∑ i ∈ s, w i * (g i * Real.log (g i)) =
            w a * (g a * Real.log (g a)) + ∑ j ∈ s', w j * (g j * Real.log (g j)) :=
          (Finset.add_sum_erase s (fun i ↦ w i * (g i * Real.log (g i))) ha_mem).symm
        have hRHS_ga :
            ∑ i ∈ s, ∑ j ∈ s, w i * w j * oneSidedEntropyDefect (g i) (g j) =
              w a * (∑ j ∈ s', w j * (g a * Real.log (g a / g j) - (g a - g j))) +
                ∑ i ∈ s', ∑ j ∈ s', w i * w j * oneSidedEntropyDefect (g i) (g j) := by
          rw [← Finset.add_sum_erase s
            (fun i ↦ ∑ j ∈ s, w i * w j * oneSidedEntropyDefect (g i) (g j)) ha_mem]
          congr 1
          · rw [← Finset.add_sum_erase s
              (fun j ↦ w a * w j * oneSidedEntropyDefect (g a) (g j)) ha_mem,
              oneSidedEntropyDefect_self, mul_zero, zero_add, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjs : j ∈ s := Finset.mem_of_mem_erase hj
            rw [oneSidedEntropyDefect_of_ge (hg_pos j hjs) (ha_max j hjs)]
            ring
          · refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [← Finset.add_sum_erase s
              (fun j ↦ w i * w j * oneSidedEntropyDefect (g i) (g j)) ha_mem,
              oneSidedEntropyDefect_of_le (ha_max i (Finset.mem_of_mem_erase hi)),
              mul_zero, zero_add]
        rw [hM_ga, hEnt_ga, hRHS_ga]
      linarith

private noncomputable def unifAvg {ι : Type*} [Fintype ι] (g : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, g i

private noncomputable def discEnt {ι : Type*} [Fintype ι] (g : ι → ℝ) : ℝ :=
  unifAvg (fun i ↦ g i * Real.log (g i)) - unifAvg g * Real.log (unifAvg g)

private lemma unifAvg_pos {ι : Type*} [Fintype ι] [Nonempty ι] {g : ι → ℝ}
    (hg : ∀ i : ι, 0 < g i) : 0 < unifAvg g :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (Finset.sum_pos (fun i _ ↦ hg i) Finset.univ_nonempty)

private lemma discEnt_le_oneSidedEntropyDefect_complete {ι : Type*} [Fintype ι] [Nonempty ι]
    (g : ι → ℝ) (hg : ∀ i : ι, 0 < g i) :
    discEnt g ≤
      ((Fintype.card ι : ℝ) ^ 2)⁻¹ * ∑ k : ι, ∑ l : ι, oneSidedEntropyDefect (g k) (g l) := by
  let N : ℝ := (Fintype.card ι : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have h := weighted_entropy_le_oneSidedEntropyDefect_aux (Fintype.card ι) Finset.univ rfl
    Finset.univ_nonempty (fun _ : ι ↦ N⁻¹) g (fun _ _ ↦ inv_nonneg.mpr hN_pos.le)
    (by simp [N, Finset.card_univ]) (fun i _ ↦ hg i)
  refine (le_of_eq ?_).trans (h.trans_eq ?_)
  · simp only [discEnt, unifAvg, N, ← Finset.mul_sum]
  · simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [sq, mul_inv]

private noncomputable def fiberPerm {m : ℕ} (r k : Fin (m + 1)) (τ : Perm (Fin m)) :
    Perm (Fin (m + 1)) :=
  swap 0 k * Perm.decomposeFin.symm (0, τ) * swap 0 r

private lemma fiberPerm_apply_r {m : ℕ} (r k : Fin (m + 1)) (τ : Perm (Fin m)) :
    fiberPerm r k τ r = k := by
  simp [fiberPerm, Perm.mul_apply]

private lemma fiberPerm_mul_swap {m : ℕ} (r k : Fin (m + 1)) (τ : Perm (Fin m)) (x y : Fin m) :
    fiberPerm r k τ * swap ((swap 0 r) x.succ) ((swap 0 r) y.succ) =
      fiberPerm r k (τ * swap x y) := by
  ext z
  simp only [fiberPerm, Perm.mul_apply]
  have hswap : ∀ u : Fin (m + 1),
      (swap 0 r) ((swap ((swap 0 r) x.succ) ((swap 0 r) y.succ)) u) =
        swap x.succ y.succ (swap 0 r u) := by
    intro u
    by_cases hux : u = swap 0 r x.succ
    · rw [hux, swap_apply_left, swap_apply_self, swap_apply_self, swap_apply_left]
    · by_cases huy : u = swap 0 r y.succ
      · rw [huy, swap_apply_right, swap_apply_self, swap_apply_self, swap_apply_right]
      · have h1 : swap 0 r u ≠ x.succ := fun h ↦
          hux ((swap 0 r).injective (by rw [h, swap_apply_self]))
        have h2 : swap 0 r u ≠ y.succ := fun h ↦
          huy ((swap 0 r).injective (by rw [h, swap_apply_self]))
        rw [swap_apply_of_ne_of_ne hux huy, swap_apply_of_ne_of_ne h1 h2]
  rw [hswap z]
  refine Fin.cases ?_ ?_ (swap 0 r z)
  · rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero x).symm (Fin.succ_ne_zero y).symm,
      Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_zero]
  · intro w
    have hsucc : swap x.succ y.succ w.succ = (swap x y w).succ := by
      by_cases hwx : w = x
      · subst hwx; simp
      · by_cases hwy : w = y
        · subst hwy; simp
        · rw [swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hwx)
              (Fin.succ_injective _ |>.ne hwy),
            swap_apply_of_ne_of_ne hwx hwy]
    rw [hsucc, Perm.decomposeFin_symm_apply_succ, Perm.decomposeFin_symm_apply_succ]
    simp [Perm.mul_apply]

private noncomputable def fiberDecomposeEquiv {m : ℕ} (r : Fin (m + 1)) :
    Fin (m + 1) × Perm (Fin m) ≃ Perm (Fin (m + 1)) where
  toFun p := fiberPerm r p.1 p.2
  invFun σ := (σ r, (Perm.decomposeFin (swap 0 (σ r) * σ * swap 0 r)).2)
  left_inv p := by
    rcases p with ⟨k, τ⟩
    have hk : fiberPerm r k τ r = k := fiberPerm_apply_r r k τ
    ext1
    · exact hk
    · dsimp only
      rw [hk, fiberPerm]
      have hconj : swap 0 k * (swap 0 k * Perm.decomposeFin.symm (0, τ) * swap 0 r) * swap 0 r =
          Perm.decomposeFin.symm (0, τ) := by
        ext z; simp [Perm.mul_apply]
      rw [hconj, Equiv.apply_symm_apply]
  right_inv σ := by
    dsimp only [fiberPerm]
    let ρ : Perm (Fin (m + 1)) := swap 0 (σ r) * σ * swap 0 r
    have hρ0 : ρ 0 = 0 := by simp [ρ, Perm.mul_apply]
    have hdec : (Perm.decomposeFin ρ).1 = 0 := by
      have happ :=
        congrArg (fun η : Perm (Fin (m + 1)) ↦ η 0) (Perm.decomposeFin.symm_apply_apply ρ)
      have h0 : Perm.decomposeFin.symm (Perm.decomposeFin ρ) 0 = (Perm.decomposeFin ρ).1 :=
        Perm.decomposeFin_symm_apply_zero _ _
      exact h0.symm.trans (happ.trans hρ0)
    have hre : Perm.decomposeFin.symm (0, (Perm.decomposeFin ρ).2) = ρ := by
      nth_rw 1 [← hdec]
      exact Perm.decomposeFin.symm_apply_apply ρ
    rw [hre]; ext z; simp [ρ, Perm.mul_apply]

private noncomputable def fixedFiberEquiv {m : ℕ} (r k : Fin (m + 1)) :
    Perm (Fin m) ≃ {σ : Perm (Fin (m + 1)) // σ r = k} where
  toFun τ := ⟨fiberPerm r k τ, fiberPerm_apply_r r k τ⟩
  invFun σ := (Perm.decomposeFin (swap 0 k * σ.1 * swap 0 r)).2
  left_inv τ := by
    dsimp only
    have hconj : swap 0 k * fiberPerm r k τ * swap 0 r = Perm.decomposeFin.symm (0, τ) := by
      ext z; simp [fiberPerm, Perm.mul_apply]
    rw [hconj, Equiv.apply_symm_apply]
  right_inv σ := by
    ext1; dsimp only [fiberPerm]
    let ρ : Perm (Fin (m + 1)) := swap 0 k * σ.1 * swap 0 r
    have hρ0 : ρ 0 = 0 := by simp [ρ, Perm.mul_apply, σ.2]
    have hdec : (Perm.decomposeFin ρ).1 = 0 := by
      have happ :=
        congrArg (fun η : Perm (Fin (m + 1)) ↦ η 0) (Perm.decomposeFin.symm_apply_apply ρ)
      have h0 : Perm.decomposeFin.symm (Perm.decomposeFin ρ) 0 = (Perm.decomposeFin ρ).1 :=
        Perm.decomposeFin_symm_apply_zero _ _
      exact h0.symm.trans (happ.trans hρ0)
    have hre : Perm.decomposeFin.symm (0, (Perm.decomposeFin ρ).2) = ρ := by
      nth_rw 1 [← hdec]
      exact Perm.decomposeFin.symm_apply_apply ρ
    rw [hre]; ext z; simp [ρ, Perm.mul_apply]

private def swapFiberEquiv {m : ℕ} (r k l : Fin (m + 1)) :
    {σ : Perm (Fin (m + 1)) // σ r = k} ≃ {η : Perm (Fin (m + 1)) // η r = l} where
  toFun σ := ⟨σ.1 * swap r (σ.1⁻¹ l), by simp [Perm.mul_apply]⟩
  invFun η := ⟨η.1 * swap r (η.1⁻¹ k), by simp [Perm.mul_apply]⟩
  left_inv σ := by
    ext1; dsimp only
    have hsr : σ.1⁻¹ k = r := σ.1.inv_eq_iff_eq.mpr σ.2.symm
    have hinv : (σ.1 * swap r (σ.1⁻¹ l))⁻¹ k = σ.1⁻¹ l := by
      rw [mul_inv_rev, Perm.inv_def, symm_swap, Perm.mul_apply, hsr, swap_apply_left]
    rw [hinv, mul_assoc, swap_mul_self, mul_one]
  right_inv η := by
    ext1; dsimp only
    have hsr : η.1⁻¹ l = r := η.1.inv_eq_iff_eq.mpr η.2.symm
    have hinv : (η.1 * swap r (η.1⁻¹ k))⁻¹ l = η.1⁻¹ k := by
      rw [mul_inv_rev, Perm.inv_def, symm_swap, Perm.mul_apply, hsr, swap_apply_left]
    rw [hinv, mul_assoc, swap_mul_self, mul_one]

private lemma sum_fiberPerm_swap_ne {m : ℕ} (r k : Fin (m + 1)) (f : Perm (Fin (m + 1)) → ℝ) :
    ∑ τ : Perm (Fin m), ∑ x : Fin m, ∑ y : Fin m,
        oneSidedEntropyDefect (f (fiberPerm r k τ)) (f (fiberPerm r k (τ * swap x y))) =
      ∑ τ : Perm (Fin m),
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≠ r),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≠ r),
          oneSidedEntropyDefect (f (fiberPerm r k τ)) (f (fiberPerm r k τ * swap i j)) := by
  let g : Fin m → Fin (m + 1) := fun x ↦ swap 0 r x.succ
  have hg_inj : Function.Injective g := fun x y h ↦ Fin.succ_injective _ ((swap 0 r).injective h)
  have hg_bij : Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≠ r) = Finset.univ.image g := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      have hne0 : swap 0 r i ≠ 0 := fun h ↦
        hi ((swap 0 r).injective (h.trans (swap_apply_right 0 r).symm))
      obtain ⟨x, hx⟩ := Fin.exists_succ_eq.mpr hne0
      exact ⟨x, (swap 0 r).injective (by simp [g, hx])⟩
    · rintro ⟨x, rfl⟩ h
      exact Fin.succ_ne_zero x ((swap 0 r).injective (h.trans (swap_apply_left 0 r).symm))
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [hg_bij, Finset.sum_image (fun x _ y _ h ↦ hg_inj h)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_image (fun x _ y _ h ↦ hg_inj h)]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [fiberPerm_mul_swap]

private lemma discEnt_chain_rule {m : ℕ} (r : Fin (m + 1)) (f : Perm (Fin (m + 1)) → ℝ) :
    let fm : Fin (m + 1) → ℝ := fun k ↦ unifAvg (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ))
    discEnt f =
      ((m + 1 : ℝ))⁻¹ * ∑ k : Fin (m + 1), discEnt (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) +
        discEnt fm := by
  intro fm
  have hcard_p : (Fintype.card (Perm (Fin (m + 1))) : ℝ) =
      (m + 1 : ℝ) * (Nat.factorial m : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ]; push_cast; ring
  have hsum_eq : ∀ g : Perm (Fin (m + 1)) → ℝ,
      unifAvg g = ((m + 1 : ℝ))⁻¹ * ∑ k : Fin (m + 1),
        unifAvg (fun τ : Perm (Fin m) ↦ g (fiberPerm r k τ)) := by
    intro g
    rw [unifAvg, hcard_p]
    have hcomp := (Equiv.sum_comp (fiberDecomposeEquiv r) g).symm
    rw [Fintype.sum_prod_type] at hcomp
    rw [hcomp]
    simp only [fiberDecomposeEquiv, Equiv.coe_fn_mk, unifAvg, Fintype.card_perm, Fintype.card_fin]
    rw [← Finset.mul_sum, mul_inv]; ring
  have hmean_fm : unifAvg fm = unifAvg f := by
    rw [hsum_eq f]; simp only [unifAvg, Fintype.card_fin, Nat.cast_add, Nat.cast_one, fm]
  rw [discEnt, discEnt, hmean_fm, hsum_eq (fun σ ↦ f σ * Real.log (f σ))]
  simp only [discEnt, fm]
  have hfm_avg :
      unifAvg (fun k : Fin (m + 1) ↦
        unifAvg (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) *
          Real.log (unifAvg (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)))) =
      ((m + 1 : ℝ))⁻¹ * ∑ k : Fin (m + 1),
        unifAvg (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) *
          Real.log (unifAvg (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ))) := by
    simp only [unifAvg, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  rw [hfm_avg, Finset.sum_sub_distrib, mul_sub]; ring

private lemma discEnt_le_oneSidedEntropyDefect_inductive :
    ∀ n : ℕ, 2 ≤ n → ∀ f : Perm (Fin n) → ℝ, (∀ σ, 0 < f σ) →
      discEnt f ≤
        ((n : ℝ) * (Nat.factorial n : ℝ))⁻¹ *
          ∑ σ : Perm (Fin n), ∑ i : Fin n, ∑ j : Fin n,
            oneSidedEntropyDefect (f σ) (f (σ * swap i j))
  | 0, hn, _, _ => by omega
  | 1, hn, _, _ => by omega
  | m + 1, hn, f, hf => by
      have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have hm1_ne : (m + 1 : ℝ) ≠ 0 := hm1_pos.ne'
      have hm_fac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hm_fac_ne : (Nat.factorial m : ℝ) ≠ 0 := hm_fac_pos.ne'
      have hm1_fac_ne : (Nat.factorial (m + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
      let fm : Fin (m + 1) → Fin (m + 1) → ℝ :=
        fun r k ↦ unifAvg (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ))
      have hfm_pos : ∀ r k, 0 < fm r k := fun r k ↦ unifAvg_pos fun τ ↦ hf _
      have hmarginal : ∀ r : Fin (m + 1),
          discEnt (fm r) ≤
            ((m + 1 : ℝ) * (Nat.factorial (m + 1) : ℝ))⁻¹ *
              ∑ σ : Perm (Fin (m + 1)), ∑ i : Fin (m + 1),
                oneSidedEntropyDefect (f σ) (f (σ * swap r i)) := by
        intro r
        have hj1 := discEnt_le_oneSidedEntropyDefect_complete (fm r) (hfm_pos r)
        rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hj1
        have hfm_sub : ∀ k : Fin (m + 1),
            fm r k = ∑ σ : {σ : Perm (Fin (m + 1)) // σ r = k},
              (Nat.factorial m : ℝ)⁻¹ * f σ.1 := fun k ↦ by
          rw [← Equiv.sum_comp (fixedFiberEquiv r k)]
          simp only [fm, unifAvg, Fintype.card_perm, Fintype.card_fin, fixedFiberEquiv,
            Equiv.coe_fn_mk, Finset.mul_sum]
        have hfm_sub2 : ∀ k l : Fin (m + 1),
            fm r l = ∑ σ : {σ : Perm (Fin (m + 1)) // σ r = k},
              (Nat.factorial m : ℝ)⁻¹ * f (σ.1 * swap r (σ.1⁻¹ l)) := fun k l ↦ by
          rw [hfm_sub l, ← Equiv.sum_comp (swapFiberEquiv r k l)]; rfl
        have hw_sum : ∀ k : Fin (m + 1),
            ∑ _σ : {σ : Perm (Fin (m + 1)) // σ r = k}, (Nat.factorial m : ℝ)⁻¹ = 1 := fun k ↦ by
          rw [Finset.sum_const, Finset.card_univ, ← Fintype.card_congr (fixedFiberEquiv r k),
            Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm_fac_ne]
        have hpair : ∀ k l : Fin (m + 1),
            oneSidedEntropyDefect (fm r k) (fm r l) ≤
              (Nat.factorial m : ℝ)⁻¹ * ∑ σ : {σ : Perm (Fin (m + 1)) // σ r = k},
                oneSidedEntropyDefect (f σ.1) (f (σ.1 * swap r (σ.1⁻¹ l))) := fun k l ↦ by
          rw [hfm_sub k, hfm_sub2 k l]
          have hc := oneSidedEntropyDefect_weighted_sum_le Finset.univ
            (fun _ : {σ : Perm (Fin (m + 1)) // σ r = k} ↦ (Nat.factorial m : ℝ)⁻¹)
            (fun σ ↦ f σ.1) (fun σ ↦ f (σ.1 * swap r (σ.1⁻¹ l)))
            (fun _ _ ↦ inv_nonneg.mpr hm_fac_pos.le) (hw_sum k)
            (fun σ _ ↦ hf σ.1) (fun σ _ ↦ hf _)
          exact hc.trans_eq (by rw [← Finset.mul_sum])
        have hsum_kl :
            ∑ k : Fin (m + 1), ∑ l : Fin (m + 1), oneSidedEntropyDefect (fm r k) (fm r l) ≤
              (Nat.factorial m : ℝ)⁻¹ * ∑ σ : Perm (Fin (m + 1)), ∑ i : Fin (m + 1),
                oneSidedEntropyDefect (f σ) (f (σ * swap r i)) := by
          have h1 :
              ∑ k : Fin (m + 1), ∑ l : Fin (m + 1), oneSidedEntropyDefect (fm r k) (fm r l) ≤
                (Nat.factorial m : ℝ)⁻¹ * ∑ k : Fin (m + 1),
                  ∑ σ : {σ : Perm (Fin (m + 1)) // σ r = k}, ∑ l : Fin (m + 1),
                    oneSidedEntropyDefect (f σ.1) (f (σ.1 * swap r (σ.1⁻¹ l))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            exact Finset.sum_le_sum fun l _ ↦ hpair k l
          refine h1.trans_eq ?_
          congr 1
          have hreidx : ∀ k (σ : {σ : Perm (Fin (m + 1)) // σ r = k}),
              ∑ l : Fin (m + 1), oneSidedEntropyDefect (f σ.1) (f (σ.1 * swap r (σ.1⁻¹ l))) =
                ∑ i : Fin (m + 1), oneSidedEntropyDefect (f σ.1) (f (σ.1 * swap r i)) :=
            fun _ σ ↦ Equiv.sum_comp (σ.1⁻¹ : Equiv (Fin (m + 1)) (Fin (m + 1)))
              (fun i ↦ oneSidedEntropyDefect (f σ.1) (f (σ.1 * swap r i)))
          simp_rw [hreidx]
          let ePart : (Σ k : Fin (m + 1), {σ : Perm (Fin (m + 1)) // σ r = k}) ≃
              Perm (Fin (m + 1)) :=
            { toFun := fun p ↦ p.2.1
              invFun := fun σ ↦ ⟨σ r, ⟨σ, rfl⟩⟩
              left_inv := fun ⟨k, ⟨σ, hσ⟩⟩ ↦ by subst hσ; rfl
              right_inv := fun _ ↦ rfl }
          rw [← Fintype.sum_sigma
            (fun p : Σ k : Fin (m + 1), {σ : Perm (Fin (m + 1)) // σ r = k} ↦
              ∑ i : Fin (m + 1), oneSidedEntropyDefect (f p.2.1) (f (p.2.1 * swap r i)))]
          exact Equiv.sum_comp ePart
            (fun σ ↦ ∑ i : Fin (m + 1), oneSidedEntropyDefect (f σ) (f (σ * swap r i)))
        have hfac_rel :
            ((m + 1 : ℝ) ^ 2)⁻¹ * (Nat.factorial m : ℝ)⁻¹ =
              ((m + 1 : ℝ) * (Nat.factorial (m + 1) : ℝ))⁻¹ := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          field_simp [hm1_ne, hm_fac_ne]
        refine hj1.trans ((mul_le_mul_of_nonneg_left hsum_kl (by positivity)).trans_eq ?_)
        rw [← mul_assoc, hfac_rel]
      have hchain_avg :
          discEnt f =
            ((m + 1 : ℝ))⁻¹ * ∑ r : Fin (m + 1),
              (((m + 1 : ℝ))⁻¹ *
                ∑ k : Fin (m + 1), discEnt (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) +
                discEnt (fm r)) := by
        calc
          discEnt f = ((m + 1 : ℝ))⁻¹ * ∑ _r : Fin (m + 1), discEnt f := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one, inv_mul_cancel_left₀ hm1_ne]
          _ = ((m + 1 : ℝ))⁻¹ * ∑ r : Fin (m + 1),
                (((m + 1 : ℝ))⁻¹ *
                  ∑ k : Fin (m + 1), discEnt (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) +
                  discEnt (fm r)) := by
              congr 1; exact Finset.sum_congr rfl fun r _ ↦ discEnt_chain_rule r f
      rw [hchain_avg, Finset.sum_add_distrib, mul_add]
      let T : ℝ := ∑ σ : Perm (Fin (m + 1)), ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        oneSidedEntropyDefect (f σ) (f (σ * swap i j))
      have hT_nn : 0 ≤ T := Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ oneSidedEntropyDefect_nonneg (hf σ) (hf _)
      have hm_bound_avg :
          ((m + 1 : ℝ))⁻¹ * ∑ r : Fin (m + 1), discEnt (fm r) ≤
            ((m + 1 : ℝ) ^ 2 * (Nat.factorial (m + 1) : ℝ))⁻¹ * T := by
        have hsum_le :
            ∑ r : Fin (m + 1), discEnt (fm r) ≤
              ∑ r : Fin (m + 1), ((m + 1 : ℝ) * (Nat.factorial (m + 1) : ℝ))⁻¹ *
                ∑ σ : Perm (Fin (m + 1)), ∑ i : Fin (m + 1),
                  oneSidedEntropyDefect (f σ) (f (σ * swap r i)) :=
          Finset.sum_le_sum fun r _ ↦ hmarginal r
        have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ ((m + 1 : ℝ))⁻¹)
        refine h1.trans_eq ?_
        rw [← Finset.mul_sum]
        have hswap :
            ∑ r : Fin (m + 1), ∑ σ : Perm (Fin (m + 1)), ∑ i : Fin (m + 1),
                oneSidedEntropyDefect (f σ) (f (σ * swap r i)) = T := Finset.sum_comm
        rw [hswap, ← mul_assoc]
        congr 1; field_simp [hm1_ne, hm1_fac_ne]
      by_cases hm_ge : 2 ≤ m
      · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        have hfib_r : ∀ r : Fin (m + 1),
            ((m + 1 : ℝ))⁻¹ *
                ∑ k : Fin (m + 1), discEnt (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) ≤
              ((m : ℝ) * (Nat.factorial (m + 1) : ℝ))⁻¹ *
                ∑ σ : Perm (Fin (m + 1)),
                ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≠ r),
                ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≠ r),
                  oneSidedEntropyDefect (f σ) (f (σ * swap i j)) := by
          intro r
          have hIH : ∀ k : Fin (m + 1),
              discEnt (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) ≤
                ((m : ℝ) * (Nat.factorial m : ℝ))⁻¹ *
                  ∑ τ : Perm (Fin m), ∑ x : Fin m, ∑ y : Fin m,
                    oneSidedEntropyDefect (f (fiberPerm r k τ))
                      (f (fiberPerm r k (τ * swap x y))) :=
            fun k ↦ discEnt_le_oneSidedEntropyDefect_inductive m hm_ge
              (fun τ ↦ f (fiberPerm r k τ)) (fun τ ↦ hf _)
          have hstep :
              ((m + 1 : ℝ))⁻¹ * ∑ k : Fin (m + 1),
                  discEnt (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) ≤
                ((m + 1 : ℝ))⁻¹ * (((m : ℝ) * (Nat.factorial m : ℝ))⁻¹ *
                  ∑ k : Fin (m + 1), ∑ τ : Perm (Fin m),
                    ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≠ r),
                    ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≠ r),
                      oneSidedEntropyDefect (f (fiberPerm r k τ))
                        (f (fiberPerm r k τ * swap i j))) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm1_pos.le)
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [← sum_fiberPerm_swap_ne r k f]
            exact hIH k
          refine hstep.trans_eq ?_
          have hcomp := Equiv.sum_comp (fiberDecomposeEquiv r)
            (fun σ ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≠ r),
              ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≠ r),
                oneSidedEntropyDefect (f σ) (f (σ * swap i j)))
          rw [Fintype.sum_prod_type] at hcomp
          simp only [fiberDecomposeEquiv, Equiv.coe_fn_mk] at hcomp
          rw [hcomp, ← mul_assoc]
          congr 1; rw [Nat.factorial_succ]; push_cast; field_simp [hm_ne, hm1_ne, hm_fac_ne]
        have hf_bound_avg :
            ((m + 1 : ℝ))⁻¹ * ∑ r : Fin (m + 1),
                ((m + 1 : ℝ))⁻¹ *
                  ∑ k : Fin (m + 1), discEnt (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) ≤
              ((m : ℝ) - 1) / ((m : ℝ) * (m + 1 : ℝ) * (Nat.factorial (m + 1) : ℝ)) * T := by
          have hsum_fib :
              ∑ r : Fin (m + 1),
                  ((m + 1 : ℝ))⁻¹ *
                    ∑ k : Fin (m + 1), discEnt (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) ≤
                ∑ r : Fin (m + 1),
                  ((m : ℝ) * (Nat.factorial (m + 1) : ℝ))⁻¹ *
                    ∑ σ : Perm (Fin (m + 1)),
                    ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≠ r),
                    ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≠ r),
                      oneSidedEntropyDefect (f σ) (f (σ * swap i j)) :=
            Finset.sum_le_sum fun r _ ↦ hfib_r r
          have h1 := mul_le_mul_of_nonneg_left hsum_fib (by positivity : 0 ≤ ((m + 1 : ℝ))⁻¹)
          refine h1.trans_eq ?_
          rw [← Finset.mul_sum]
          have hcount_r : ∀ σ : Perm (Fin (m + 1)),
              ∑ r : Fin (m + 1),
                ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i ≠ r),
                ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j ≠ r),
                  oneSidedEntropyDefect (f σ) (f (σ * swap i j)) =
              ((m : ℝ) - 1) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                oneSidedEntropyDefect (f σ) (f (σ * swap i j)) := by
            intro σ
            simp_rw [Finset.sum_filter]
            have hpush : ∀ r i : Fin (m + 1),
                (if i ≠ r then
                  ∑ j : Fin (m + 1),
                    if j ≠ r then oneSidedEntropyDefect (f σ) (f (σ * swap i j)) else 0
                else 0) =
                ∑ j : Fin (m + 1),
                  if r ≠ i ∧ r ≠ j then oneSidedEntropyDefect (f σ) (f (σ * swap i j)) else 0 := by
              intro r i
              by_cases hri : i = r
              · subst hri
                simp only [ne_eq, not_true_eq_false, ↓reduceIte, false_and]
                exact (Finset.sum_const_zero).symm
              · simp only [ne_eq, hri, not_false_eq_true, ↓reduceIte]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                by_cases hrj : j = r
                · subst hrj; simp
                · simp [Ne.symm hri, Ne.symm hrj, hrj]
            simp_rw [hpush]
            calc
              ∑ r : Fin (m + 1), ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                  (if r ≠ i ∧ r ≠ j then oneSidedEntropyDefect (f σ) (f (σ * swap i j)) else 0)
                  = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ r : Fin (m + 1),
                      (if r ≠ i ∧ r ≠ j then oneSidedEntropyDefect (f σ) (f (σ * swap i j))
                        else 0) := by
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
              _ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                    ((m : ℝ) - 1) * oneSidedEntropyDefect (f σ) (f (σ * swap i j)) := by
                  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                  by_cases hij : i = j
                  · subst hij
                    have hswap : σ * swap i i = σ := by
                      rw [Equiv.swap_self]; exact mul_one σ
                    rw [hswap, oneSidedEntropyDefect_self]
                    simp
                  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                    have hcard_f :
                        #(Finset.univ.filter (fun r : Fin (m + 1) ↦ r ≠ i ∧ r ≠ j)) = m - 1 := by
                      have hcomp_eq :
                          Finset.univ.filter (fun r : Fin (m + 1) ↦ r ≠ i ∧ r ≠ j) =
                            ({i, j} : Finset (Fin (m + 1)))ᶜ := by ext r; simp
                      rw [hcomp_eq, Finset.card_compl, Fintype.card_fin, Finset.card_pair hij]
                      omega
                    rw [hcard_f, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
              _ = ((m : ℝ) - 1) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                    oneSidedEntropyDefect (f σ) (f (σ * swap i j)) := by
                  simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          simp_rw [hcount_r, ← Finset.mul_sum]
          change ((m + 1 : ℝ))⁻¹ * (((m : ℝ) * (Nat.factorial (m + 1) : ℝ))⁻¹ *
            (((m : ℝ) - 1) * T)) = _
          field_simp [hm_ne, hm1_ne, hm1_fac_ne]
        have hcoeff :
            ((m : ℝ) - 1) / ((m : ℝ) * (m + 1 : ℝ) * (Nat.factorial (m + 1) : ℝ)) +
                ((m + 1 : ℝ) ^ 2 * (Nat.factorial (m + 1) : ℝ))⁻¹ ≤
              (((m + 1 : ℕ) : ℝ) * (Nat.factorial (m + 1) : ℝ))⁻¹ := by
          have hden : 0 < (m : ℝ) * (m + 1 : ℝ) ^ 2 * (Nat.factorial (m + 1) : ℝ) := by positivity
          rw [Nat.cast_add, Nat.cast_one, ← sub_nonneg]
          have hrew :
              ((m + 1 : ℝ) * (Nat.factorial (m + 1) : ℝ))⁻¹ -
                  (((m : ℝ) - 1) / ((m : ℝ) * (m + 1 : ℝ) * (Nat.factorial (m + 1) : ℝ)) +
                    ((m + 1 : ℝ) ^ 2 * (Nat.factorial (m + 1) : ℝ))⁻¹) =
                1 / ((m : ℝ) * (m + 1 : ℝ) ^ 2 * (Nat.factorial (m + 1) : ℝ)) := by
            field_simp [hm_ne, hm1_ne, hm1_fac_ne]; ring
          rw [hrew]; positivity
        calc
          ((m + 1 : ℝ))⁻¹ * ∑ r : Fin (m + 1),
                ((m + 1 : ℝ))⁻¹ *
                  ∑ k : Fin (m + 1), discEnt (fun τ : Perm (Fin m) ↦ f (fiberPerm r k τ)) +
              ((m + 1 : ℝ))⁻¹ * ∑ r : Fin (m + 1), discEnt (fm r)
              ≤ (((m : ℝ) - 1) / ((m : ℝ) * (m + 1 : ℝ) * (Nat.factorial (m + 1) : ℝ)) +
                  ((m + 1 : ℝ) ^ 2 * (Nat.factorial (m + 1) : ℝ))⁻¹) * T := by
                linarith [hf_bound_avg, hm_bound_avg]
          _ ≤ (((m + 1 : ℕ) : ℝ) * (Nat.factorial (m + 1) : ℝ))⁻¹ * T :=
                mul_le_mul_of_nonneg_right hcoeff hT_nn
      · have hm_eq : m = 1 := by omega
        subst hm_eq
        have hzero : ∀ r : Fin 2, ∀ k : Fin 2,
            discEnt (fun τ : Perm (Fin 1) ↦ f (fiberPerm r k τ)) = 0 := fun r k ↦ by
          have : Subsingleton (Perm (Fin 1)) := inferInstance
          simp [discEnt, unifAvg]
        simp only [hzero, Finset.sum_const_zero, mul_zero, zero_add]
        refine hm_bound_avg.trans (mul_le_mul_of_nonneg_right ?_ hT_nn)
        norm_num [Nat.factorial]

/-- **One-sided Bregman modified logarithmic Sobolev inequality for the interchange process**
(`1 ≤ n`): for every strictly positive observable `f : Perm (Fin n) → ℝ`,
`(uniformMeasure (Fin n)).entropy f ≤
  (n : ℝ)⁻¹ * ∫ σ, ∑ i, ∑ j, oneSidedEntropyDefect (f σ) (f (σ * Equiv.swap i j))
    ∂uniformMeasure (Fin n)`. -/
theorem entropy_le_interchange_oneSidedEntropyDefect {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (hn : 1 ≤ n) (f : Perm (Fin n) → ℝ) (hf : ∀ σ : Perm (Fin n), 0 < f σ) :
    (Perm.uniformMeasure (Fin n)).entropy f ≤
      (n : ℝ)⁻¹ *
        ∫ σ : Perm (Fin n),
          ∑ i : Fin n, ∑ j : Fin n,
            oneSidedEntropyDefect (f σ) (f (σ * Equiv.swap i j))
          ∂Perm.uniformMeasure (Fin n) := by
  by_cases hn2 : 2 ≤ n
  · have h := discEnt_le_oneSidedEntropyDefect_inductive n hn2 f hf
    have hEnt : (Perm.uniformMeasure (Fin n)).entropy f = discEnt f := by
      rw [Measure.entropy_def, discEnt, unifAvg, unifAvg, Perm.integral_uniformMeasure,
        Perm.integral_uniformMeasure, smul_eq_mul, smul_eq_mul, Fintype.card_perm, Fintype.card_fin]
    rw [hEnt, Perm.integral_uniformMeasure, smul_eq_mul, Fintype.card_fin,
      ← mul_assoc, ← mul_inv]
    exact h
  · have hn1 : n = 1 := by omega
    subst hn1
    have hEnt0 : (Perm.uniformMeasure (Fin 1)).entropy f = 0 := by
      rw [Measure.entropy_def, Perm.integral_uniformMeasure, Perm.integral_uniformMeasure]
      simp
    rw [hEnt0, Perm.integral_uniformMeasure]
    simp only [Nat.cast_one, inv_one, one_mul, Fintype.card_fin, Nat.factorial_one,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Equiv.swap_self, smul_eq_mul]
    exact oneSidedEntropyDefect_nonneg (hf _) (hf _)

/-- **One-sided Bregman exponential-tilt modified log-Sobolev inequality** (`1 ≤ n`, `0 ≤ l`):
`(uniformMeasure (Fin n)).entropy (fun σ ↦ Real.exp (l * g σ)) ≤
  (n : ℝ)⁻¹ * ∫ σ, Real.exp (l * g σ) * ∑ i, ∑ j,
    (Real.exp (-l * max (g σ - g (σ * Equiv.swap i j)) 0) +
      l * max (g σ - g (σ * Equiv.swap i j)) 0 - 1) ∂uniformMeasure (Fin n)`. -/
theorem entropy_exp_le_interchange_bregman {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (hn : 1 ≤ n) (g : Perm (Fin n) → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    (Perm.uniformMeasure (Fin n)).entropy (fun σ ↦ Real.exp (l * g σ)) ≤
      (n : ℝ)⁻¹ *
        ∫ σ : Perm (Fin n),
          Real.exp (l * g σ) *
            ∑ i : Fin n, ∑ j : Fin n,
              (Real.exp (-l * max (g σ - g (σ * Equiv.swap i j)) 0) +
                l * max (g σ - g (σ * Equiv.swap i j)) 0 - 1)
          ∂Perm.uniformMeasure (Fin n) := by
  have h := entropy_le_interchange_oneSidedEntropyDefect hn (fun σ ↦ Real.exp (l * g σ))
    (fun _ ↦ Real.exp_pos _)
  refine h.trans_eq ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hlt : Real.exp (l * g (σ * Equiv.swap i j)) < Real.exp (l * g σ)
  · have hdiff_pos : 0 < g σ - g (σ * Equiv.swap i j) := by
      have hmul := Real.exp_lt_exp.mp hlt
      by_contra hle
      push Not at hle
      have : l * g σ ≤ l * g (σ * Equiv.swap i j) := mul_le_mul_of_nonneg_left (by linarith) hl
      linarith
    simp only [oneSidedEntropyDefect, hlt, ↓reduceIte]
    rw [max_eq_left hdiff_pos.le, ← Real.exp_sub, Real.log_exp]
    have hexp_mul :
        Real.exp (l * g σ) * Real.exp (-l * (g σ - g (σ * Equiv.swap i j))) =
          Real.exp (l * g (σ * Equiv.swap i j)) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [hexp_mul]
  · simp only [oneSidedEntropyDefect, hlt, ↓reduceIte]
    have hle : l * g σ ≤ l * g (σ * Equiv.swap i j) := Real.exp_le_exp.mp (not_lt.mp hlt)
    rcases hl.eq_or_lt with rfl | hl_pos
    · simp
    · have hdiff_np : g σ - g (σ * Equiv.swap i j) ≤ 0 := by nlinarith
      rw [max_eq_right hdiff_np]
      simp

private lemma exp_neg_add_sub_one_le_half_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) + x - 1 ≤ x ^ 2 / 2 := by
  let h : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (Real.exp (-t) + t - 1)
  have hderiv : ∀ t : ℝ, HasDerivAt h (t + Real.exp (-t) - 1) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
      convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)) using 1; ring
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h3 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u) + u - 1) (-Real.exp (-t) + 1) t :=
      (h2.add (hasDerivAt_id t)).sub_const 1
    convert h1.sub h3 using 1; ring
  have hmono : Monotone h := monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt)
    fun t ↦ by
      rw [(hderiv t).deriv]
      linarith [Real.add_one_le_exp (-t)]
  have h0 : h 0 ≤ h x := hmono hx
  simp only [h, neg_zero, Real.exp_zero] at h0
  linarith

/-- **Sharp quadratic exponential-tilt modified log-Sobolev inequality** (`1 ≤ n`, `0 ≤ l`):
`(uniformMeasure (Fin n)).entropy (fun σ ↦ Real.exp (l * g σ)) ≤
  (l ^ 2 / (2 * (n : ℝ))) * ∫ σ, Real.exp (l * g σ) *
    ∑ i, ∑ j, (max (g σ - g (σ * Equiv.swap i j)) 0) ^ 2 ∂uniformMeasure (Fin n)`. -/
theorem entropy_exp_le_half_interchange_sq {n : ℕ}
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (hn : 1 ≤ n) (g : Perm (Fin n) → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    (Perm.uniformMeasure (Fin n)).entropy (fun σ ↦ Real.exp (l * g σ)) ≤
      (l ^ 2 / (2 * (n : ℝ))) *
        ∫ σ : Perm (Fin n),
          Real.exp (l * g σ) *
            ∑ i : Fin n, ∑ j : Fin n,
              (max (g σ - g (σ * Equiv.swap i j)) 0) ^ 2
          ∂Perm.uniformMeasure (Fin n) := by
  have hb := entropy_exp_le_interchange_bregman hn g hl
  have hpt :
      (∫ σ : Perm (Fin n),
        Real.exp (l * g σ) *
          ∑ i : Fin n, ∑ j : Fin n,
            (Real.exp (-l * max (g σ - g (σ * Equiv.swap i j)) 0) +
              l * max (g σ - g (σ * Equiv.swap i j)) 0 - 1)
        ∂Perm.uniformMeasure (Fin n)) ≤
      (l ^ 2 / 2) *
        ∫ σ : Perm (Fin n),
          Real.exp (l * g σ) *
            ∑ i : Fin n, ∑ j : Fin n,
              (max (g σ - g (σ * Equiv.swap i j)) 0) ^ 2
        ∂Perm.uniformMeasure (Fin n) := by
    rw [← integral_const_mul]
    refine integral_mono (Perm.integrable_uniformMeasure _) (Perm.integrable_uniformMeasure _)
      fun σ ↦ ?_
    have hsum :
        (∑ i : Fin n, ∑ j : Fin n,
          (Real.exp (-l * max (g σ - g (σ * Equiv.swap i j)) 0) +
            l * max (g σ - g (σ * Equiv.swap i j)) 0 - 1)) ≤
        (l ^ 2 / 2) *
          ∑ i : Fin n, ∑ j : Fin n, (max (g σ - g (σ * Equiv.swap i j)) 0) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      set d : ℝ := max (g σ - g (σ * Equiv.swap i j)) 0
      have hd : 0 ≤ d := le_max_right _ _
      have h1 := exp_neg_add_sub_one_le_half_sq (mul_nonneg hl hd)
      have heq1 : -(l * d) = -l * d := by ring
      have heq2 : (l * d) ^ 2 / 2 = l ^ 2 / 2 * d ^ 2 := by ring
      rw [heq1, heq2] at h1
      exact h1
    calc
      Real.exp (l * g σ) *
          ∑ i : Fin n, ∑ j : Fin n,
            (Real.exp (-l * max (g σ - g (σ * Equiv.swap i j)) 0) +
              l * max (g σ - g (σ * Equiv.swap i j)) 0 - 1)
          ≤ Real.exp (l * g σ) *
              ((l ^ 2 / 2) * ∑ i : Fin n, ∑ j : Fin n,
                (max (g σ - g (σ * Equiv.swap i j)) 0) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ = l ^ 2 / 2 * (Real.exp (l * g σ) *
            ∑ i : Fin n, ∑ j : Fin n, (max (g σ - g (σ * Equiv.swap i j)) 0) ^ 2) := by ring
  refine hb.trans ((mul_le_mul_of_nonneg_left hpt (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq ?_)
  ring

end OneSidedBregmanMLS

end Papers.arxiv_2301_03096
