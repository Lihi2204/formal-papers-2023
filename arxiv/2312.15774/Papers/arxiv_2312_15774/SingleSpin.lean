module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueqi Sheng, Qiang Wu, "Central limit
   theorem of overlap for the mean field Ghatak–Sherrington model", arXiv:2312.15774 (v1),
   https://arxiv.org/abs/2312.15774, DOI: https://doi.org/10.1063/5.0213436. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15774.InterpolationBase

import Mathlib.Tactic

/-!
# High-Temperature Thresholds and Single-Spin Cavity Gibbs Measure

This module defines the high-temperature thresholds `betaTilde` and `betaPrime`, the single-spin
cavity Gibbs expectation `singleSpinQuenched` and its standard-Gaussian average `nu0Single`, and
their $t = 0$ decoupling bridges to `nuT`.

## Main declarations

- **High-temperature thresholds**: `betaTilde`, `betaPrime`.
- **Single-spin cavity Gibbs measure**: `singleSpinWeight`, `singleSpinPart`,
  `singleSpinQuenched`, `nu0Single`, `nuT_zero_lastSpin_mul_eq`, `nuT_zero_lastSpin_eq`.

## Source correspondence

- `main.tex` (`arXiv:2312.15774v1`):
  - Section 1 (`\label{prop:ac21}`, lines 164–179) and Section 3 (lines 460–475):
    `betaTilde`, `betaPrime`, `singleSpinQuenched`, `nu0Single`, `nuT_zero_lastSpin_mul_eq`,
    `nuT_zero_lastSpin_eq`.

## Formalization notes

None.
-/

@[expose] public section

open Finset Filter MeasureTheory Matrix
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2312_15774

open ProbabilityTheory
open scoped Spin

/-! ### 1. High-Temperature Thresholds -/

/-- Explicit high-temperature threshold $\tilde{\beta}(\mathcal{S}) = \frac{1}{16(\mathcal{S}+1)^2}$
ensuring contraction of the replica-symmetric fixed-point map and positivity of `constM1`,
`constM2`, `constM3`, and `constM`. -/
noncomputable def betaTilde (S : ℕ) : ℝ :=
  1 / (16 * ((S : ℝ) + 1) ^ 2)

theorem betaTilde_def (S : ℕ) : betaTilde S = 1 / (16 * ((S : ℝ) + 1) ^ 2) := rfl

theorem betaTilde_pos (S : ℕ) : 0 < betaTilde S := by
  rw [betaTilde_def]; positivity

/-- High-temperature threshold $\beta'(\mathcal{S}) := \tilde{\beta}(\mathcal{S})$ used in the
variance and CLT bounds. -/
noncomputable def betaPrime (S : ℕ) : ℝ :=
  betaTilde S

theorem betaPrime_def (S : ℕ) : betaPrime S = betaTilde S := rfl

theorem betaPrime_pos (S : ℕ) : 0 < betaPrime S := by
  rw [betaPrime_def]; exact betaTilde_pos S

theorem betaPrime_le_betaTilde (S : ℕ) : betaPrime S ≤ betaTilde S := by
  rw [betaPrime_def]

/-! ### 2. Single-Spin Cavity Gibbs Expectations and `nuT` Bridges -/

/-- Unnormalized single-spin cavity weight
$\exp\!\left(s(\beta\sqrt{q}\,\eta + h) + s^2(D + \tfrac{\beta^2}{2}(p - q))\right)$. -/
noncomputable def singleSpinWeight {S : ℕ} (β D h p q η : ℝ) (s : Spin S) : ℝ :=
  Real.exp (Spin.toReal s * (β * Real.sqrt q * η + h) +
    (Spin.toReal s) ^ 2 * (D + β ^ 2 / 2 * (p - q)))

theorem singleSpinWeight_def {S : ℕ} (β D h p q η : ℝ) (s : Spin S) :
    singleSpinWeight β D h p q η s =
      Real.exp (Spin.toReal s * (β * Real.sqrt q * η + h) +
        (Spin.toReal s) ^ 2 * (D + β ^ 2 / 2 * (p - q))) := rfl

/-- Single-spin cavity partition function $Z_0(\eta) = \sum_{s \in \mathrm{Spin}(S)} w(s, \eta)$. -/
noncomputable def singleSpinPart (S : ℕ) (β D h p q η : ℝ) : ℝ :=
  ∑ s : Spin S, singleSpinWeight β D h p q η s

theorem singleSpinPart_def (S : ℕ) (β D h p q η : ℝ) :
    singleSpinPart S β D h p q η = ∑ s : Spin S, singleSpinWeight β D h p q η s := rfl

theorem singleSpinWeight_pos {S : ℕ} (β D h p q η : ℝ) (s : Spin S) :
    0 < singleSpinWeight β D h p q η s :=
  Real.exp_pos _

theorem singleSpinWeight_nonneg {S : ℕ} (β D h p q η : ℝ) (s : Spin S) :
    0 ≤ singleSpinWeight β D h p q η s :=
  (singleSpinWeight_pos β D h p q η s).le

theorem singleSpinPart_pos (S : ℕ) (β D h p q η : ℝ) :
    0 < singleSpinPart S β D h p q η :=
  Finset.sum_pos (fun s _ ↦ singleSpinWeight_pos β D h p q η s) Finset.univ_nonempty

theorem singleSpinPart_nonneg (S : ℕ) (β D h p q η : ℝ) :
    0 ≤ singleSpinPart S β D h p q η :=
  (singleSpinPart_pos S β D h p q η).le

theorem singleSpinPart_ne_zero (S : ℕ) (β D h p q η : ℝ) :
    singleSpinPart S β D h p q η ≠ 0 :=
  (singleSpinPart_pos S β D h p q η).ne'

/-- Quenched single-spin cavity expectation $\langle F \rangle_0(\eta)$ over `n` replicas. -/
noncomputable def singleSpinQuenched {S n : ℕ} (β D h p q η : ℝ)
    (F : (Fin n → Spin S) → ℝ) : ℝ :=
  (∑ s : Fin n → Spin S, F s * ∏ r : Fin n, singleSpinWeight β D h p q η (s r)) /
    (singleSpinPart S β D h p q η) ^ n

theorem singleSpinQuenched_def {S n : ℕ} (β D h p q η : ℝ) (F : (Fin n → Spin S) → ℝ) :
    singleSpinQuenched β D h p q η F =
      (∑ s : Fin n → Spin S, F s * ∏ r : Fin n, singleSpinWeight β D h p q η (s r)) /
        (singleSpinPart S β D h p q η) ^ n := rfl

/-- Annealed single-spin cavity expectation $\nu_0^{\mathrm{single}}(F) =
\int \langle F \rangle_0(\eta) \, d\gamma_{0, 1}(\eta)$. -/
noncomputable def nu0Single {S n : ℕ} (β D h p q : ℝ) (F : (Fin n → Spin S) → ℝ) : ℝ :=
  ∫ η : ℝ, singleSpinQuenched β D h p q η F ∂(gaussianReal 0 1)

theorem nu0Single_def {S n : ℕ} (β D h p q : ℝ) (F : (Fin n → Spin S) → ℝ) :
    nu0Single β D h p q F = ∫ η : ℝ, singleSpinQuenched β D h p q η F ∂(gaussianReal 0 1) := rfl

private lemma sum_prod_singleSpinWeight {S n : ℕ} (β D h p q η : ℝ) :
    (∑ s : Fin n → Spin S, ∏ r : Fin n, singleSpinWeight β D h p q η (s r)) =
      (singleSpinPart S β D h p q η) ^ n := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (s : Spin S) ↦ singleSpinWeight β D h p q η s)]
  simp [singleSpinPart_def]

private lemma singleSpinProbWeight_nonneg {S n : ℕ} (β D h p q η : ℝ)
    (s : Fin n → Spin S) :
    0 ≤ (∏ r : Fin n, singleSpinWeight β D h p q η (s r)) /
      (singleSpinPart S β D h p q η) ^ n :=
  div_nonneg (Finset.prod_nonneg fun r _ ↦ singleSpinWeight_nonneg β D h p q η (s r))
    (pow_nonneg (singleSpinPart_nonneg S β D h p q η) n)

private lemma sum_singleSpinProbWeight {S n : ℕ} (β D h p q η : ℝ) :
    (∑ s : Fin n → Spin S,
        (∏ r : Fin n, singleSpinWeight β D h p q η (s r)) /
          (singleSpinPart S β D h p q η) ^ n) = 1 := by
  rw [← Finset.sum_div, sum_prod_singleSpinWeight,
    div_self (pow_ne_zero n (singleSpinPart_ne_zero S β D h p q η))]

private lemma singleSpinProbWeight_le_one {S n : ℕ} (β D h p q η : ℝ)
    (s : Fin n → Spin S) :
    (∏ r : Fin n, singleSpinWeight β D h p q η (s r)) /
      (singleSpinPart S β D h p q η) ^ n ≤ 1 := by
  rw [← sum_singleSpinProbWeight (S := S) (n := n) β D h p q η]
  exact Finset.single_le_sum (fun τ _ ↦ singleSpinProbWeight_nonneg β D h p q η τ)
    (Finset.mem_univ s)

theorem abs_singleSpinQuenched_le_sum {S n : ℕ} (β D h p q η : ℝ)
    (F : (Fin n → Spin S) → ℝ) :
    |singleSpinQuenched β D h p q η F| ≤ ∑ s : Fin n → Spin S, |F s| := by
  rw [singleSpinQuenched_def, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  rw [mul_div_assoc, abs_mul, abs_of_nonneg (singleSpinProbWeight_nonneg β D h p q η s)]
  exact mul_le_of_le_one_right (abs_nonneg (F s)) (singleSpinProbWeight_le_one β D h p q η s)

theorem abs_singleSpinQuenched_le_of_bdd {S n : ℕ} (β D h p q η : ℝ)
    {F : (Fin n → Spin S) → ℝ} {C : ℝ} (hF : ∀ s, |F s| ≤ C) :
    |singleSpinQuenched β D h p q η F| ≤ C := by
  rw [singleSpinQuenched_def, Finset.sum_div]
  calc
    |∑ s : Fin n → Spin S,
        F s * (∏ r : Fin n, singleSpinWeight β D h p q η (s r)) /
          (singleSpinPart S β D h p q η) ^ n|
      ≤ ∑ s : Fin n → Spin S,
          |F s| * ((∏ r : Fin n, singleSpinWeight β D h p q η (s r)) /
            (singleSpinPart S β D h p q η) ^ n) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun s _ ↦ ?_))
        rw [mul_div_assoc, abs_mul, abs_of_nonneg (singleSpinProbWeight_nonneg β D h p q η s)]
    _ ≤ ∑ s : Fin n → Spin S,
          C * ((∏ r : Fin n, singleSpinWeight β D h p q η (s r)) /
            (singleSpinPart S β D h p q η) ^ n) :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_right (hF s) (singleSpinProbWeight_nonneg β D h p q η s)
    _ = C := by rw [← Finset.mul_sum, sum_singleSpinProbWeight, mul_one]

theorem continuous_singleSpinWeight {S : ℕ} (β D h p q : ℝ) (s : Spin S) :
    Continuous (fun η : ℝ ↦ singleSpinWeight β D h p q η s) := by
  unfold singleSpinWeight; fun_prop

theorem continuous_singleSpinPart (S : ℕ) (β D h p q : ℝ) :
    Continuous (fun η : ℝ ↦ singleSpinPart S β D h p q η) :=
  continuous_finsetSum _ fun s _ ↦ continuous_singleSpinWeight β D h p q s

theorem continuous_singleSpinQuenched {S n : ℕ} (β D h p q : ℝ)
    (F : (Fin n → Spin S) → ℝ) :
    Continuous (fun η : ℝ ↦ singleSpinQuenched β D h p q η F) := by
  unfold singleSpinQuenched
  refine Continuous.div ?_ ((continuous_singleSpinPart S β D h p q).pow n)
    (fun η ↦ pow_ne_zero n (singleSpinPart_ne_zero S β D h p q η))
  exact continuous_finsetSum _ fun s _ ↦
    continuous_const.mul
      (continuous_finsetProd _ fun r _ ↦ continuous_singleSpinWeight β D h p q (s r))

theorem integrable_singleSpinQuenched {S n : ℕ} (β D h p q : ℝ)
    (F : (Fin n → Spin S) → ℝ) :
    Integrable (fun η : ℝ ↦ singleSpinQuenched β D h p q η F) (gaussianReal 0 1) :=
  Integrable.of_bound (continuous_singleSpinQuenched β D h p q F).aestronglyMeasurable
    (∑ s : Fin n → Spin S, |F s|)
    (Eventually.of_forall fun η ↦ by
      rw [Real.norm_eq_abs]; exact abs_singleSpinQuenched_le_sum β D h p q η F)

@[simp]
theorem singleSpinQuenched_const {S n : ℕ} (β D h p q η c : ℝ) :
    singleSpinQuenched (S := S) (n := n) β D h p q η (fun _ ↦ c) = c := by
  rw [singleSpinQuenched_def, ← Finset.mul_sum, sum_prod_singleSpinWeight,
    mul_div_cancel_right₀ c (pow_ne_zero n (singleSpinPart_ne_zero S β D h p q η))]

@[simp]
theorem singleSpinQuenched_zero {S n : ℕ} (β D h p q η : ℝ) :
    singleSpinQuenched (S := S) (n := n) β D h p q η (0 : (Fin n → Spin S) → ℝ) = 0 :=
  singleSpinQuenched_const β D h p q η 0

@[simp]
theorem nu0Single_const {S n : ℕ} (β D h p q c : ℝ) :
    nu0Single (S := S) (n := n) β D h p q (fun _ ↦ c) = c := by
  simp [nu0Single_def]

@[simp]
theorem nu0Single_zero {S n : ℕ} (β D h p q : ℝ) :
    nu0Single (S := S) (n := n) β D h p q (0 : (Fin n → Spin S) → ℝ) = 0 :=
  nu0Single_const β D h p q 0

theorem singleSpinQuenched_add {S n : ℕ} (β D h p q η : ℝ)
    (F₁ F₂ : (Fin n → Spin S) → ℝ) :
    singleSpinQuenched β D h p q η (fun s ↦ F₁ s + F₂ s) =
      singleSpinQuenched β D h p q η F₁ + singleSpinQuenched β D h p q η F₂ := by
  rw [singleSpinQuenched_def, singleSpinQuenched_def, singleSpinQuenched_def, ← add_div,
    ← Finset.sum_add_distrib]
  refine congrArg (· / (singleSpinPart S β D h p q η) ^ n)
    (Finset.sum_congr rfl fun s _ ↦ ?_)
  ring

theorem singleSpinQuenched_neg {S n : ℕ} (β D h p q η : ℝ)
    (F : (Fin n → Spin S) → ℝ) :
    singleSpinQuenched β D h p q η (fun s ↦ -F s) = -singleSpinQuenched β D h p q η F := by
  rw [singleSpinQuenched_def, singleSpinQuenched_def, ← neg_div, ← Finset.sum_neg_distrib]
  refine congrArg (· / (singleSpinPart S β D h p q η) ^ n)
    (Finset.sum_congr rfl fun s _ ↦ ?_)
  ring

theorem singleSpinQuenched_sub {S n : ℕ} (β D h p q η : ℝ)
    (F₁ F₂ : (Fin n → Spin S) → ℝ) :
    singleSpinQuenched β D h p q η (fun s ↦ F₁ s - F₂ s) =
      singleSpinQuenched β D h p q η F₁ - singleSpinQuenched β D h p q η F₂ := by
  simp only [sub_eq_add_neg, singleSpinQuenched_add, singleSpinQuenched_neg]

theorem singleSpinQuenched_const_mul {S n : ℕ} (β D h p q η c : ℝ)
    (F : (Fin n → Spin S) → ℝ) :
    singleSpinQuenched β D h p q η (fun s ↦ c * F s) =
      c * singleSpinQuenched β D h p q η F := by
  rw [singleSpinQuenched_def, singleSpinQuenched_def, mul_div_assoc']
  simp_rw [mul_assoc, ← Finset.mul_sum]

theorem singleSpinQuenched_finset_sum {ι : Type*} {S n : ℕ} (β D h p q η : ℝ)
    (s : Finset ι) (F : ι → (Fin n → Spin S) → ℝ) :
    singleSpinQuenched β D h p q η (fun τ ↦ ∑ i ∈ s, F i τ) =
      ∑ i ∈ s, singleSpinQuenched β D h p q η (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, singleSpinQuenched_const]
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [singleSpinQuenched_add, ih]

theorem singleSpinQuenched_nonneg {S n : ℕ} (β D h p q η : ℝ)
    {F : (Fin n → Spin S) → ℝ} (hF : ∀ s, 0 ≤ F s) :
    0 ≤ singleSpinQuenched β D h p q η F := by
  rw [singleSpinQuenched_def]
  exact div_nonneg
    (Finset.sum_nonneg fun s _ ↦
      mul_nonneg (hF s) (Finset.prod_nonneg fun r _ ↦ singleSpinWeight_nonneg β D h p q η (s r)))
    (pow_nonneg (singleSpinPart_nonneg S β D h p q η) n)

theorem singleSpinQuenched_mono {S n : ℕ} (β D h p q η : ℝ)
    {F₁ F₂ : (Fin n → Spin S) → ℝ} (hle : ∀ s, F₁ s ≤ F₂ s) :
    singleSpinQuenched β D h p q η F₁ ≤ singleSpinQuenched β D h p q η F₂ := by
  rw [← sub_nonneg, ← singleSpinQuenched_sub]
  exact singleSpinQuenched_nonneg β D h p q η fun s ↦ sub_nonneg.mpr (hle s)

theorem nu0Single_add {S n : ℕ} (β D h p q : ℝ)
    (F₁ F₂ : (Fin n → Spin S) → ℝ) :
    nu0Single β D h p q (fun s ↦ F₁ s + F₂ s) =
      nu0Single β D h p q F₁ + nu0Single β D h p q F₂ := by
  rw [nu0Single_def, nu0Single_def, nu0Single_def]; simp_rw [singleSpinQuenched_add]
  exact integral_add (integrable_singleSpinQuenched β D h p q F₁)
    (integrable_singleSpinQuenched β D h p q F₂)

theorem nu0Single_neg {S n : ℕ} (β D h p q : ℝ) (F : (Fin n → Spin S) → ℝ) :
    nu0Single β D h p q (fun s ↦ -F s) = -nu0Single β D h p q F := by
  rw [nu0Single_def, nu0Single_def]; simp_rw [singleSpinQuenched_neg]; exact integral_neg _

theorem nu0Single_sub {S n : ℕ} (β D h p q : ℝ)
    (F₁ F₂ : (Fin n → Spin S) → ℝ) :
    nu0Single β D h p q (fun s ↦ F₁ s - F₂ s) =
      nu0Single β D h p q F₁ - nu0Single β D h p q F₂ := by
  simp only [sub_eq_add_neg, nu0Single_add, nu0Single_neg]

theorem nu0Single_const_mul {S n : ℕ} (β D h p q c : ℝ)
    (F : (Fin n → Spin S) → ℝ) :
    nu0Single β D h p q (fun s ↦ c * F s) = c * nu0Single β D h p q F := by
  rw [nu0Single_def, nu0Single_def]; simp_rw [singleSpinQuenched_const_mul]
  exact integral_const_mul c _

theorem nu0Single_finset_sum {ι : Type*} {S n : ℕ} (β D h p q : ℝ)
    (s : Finset ι) (F : ι → (Fin n → Spin S) → ℝ) :
    nu0Single β D h p q (fun τ ↦ ∑ i ∈ s, F i τ) = ∑ i ∈ s, nu0Single β D h p q (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, nu0Single_const]
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [nu0Single_add, ih]

theorem nu0Single_nonneg {S n : ℕ} (β D h p q : ℝ)
    {F : (Fin n → Spin S) → ℝ} (hF : ∀ s, 0 ≤ F s) :
    0 ≤ nu0Single β D h p q F := by
  rw [nu0Single_def]; exact integral_nonneg fun η ↦ singleSpinQuenched_nonneg β D h p q η hF

theorem nu0Single_mono {S n : ℕ} (β D h p q : ℝ)
    {F₁ F₂ : (Fin n → Spin S) → ℝ} (hle : ∀ s, F₁ s ≤ F₂ s) :
    nu0Single β D h p q F₁ ≤ nu0Single β D h p q F₂ := by
  rw [← sub_nonneg, ← nu0Single_sub]
  exact nu0Single_nonneg β D h p q fun s ↦ sub_nonneg.mpr (hle s)

theorem abs_nu0Single_le_of_bdd {S n : ℕ} (β D h p q : ℝ)
    {F : (Fin n → Spin S) → ℝ} {C : ℝ} (hF : ∀ s, |F s| ≤ C) :
    |nu0Single β D h p q F| ≤ C := by
  rw [abs_le]; refine ⟨?_, ?_⟩
  · rw [← nu0Single_const (S := S) (n := n) β D h p q (-C)]
    exact nu0Single_mono β D h p q fun s ↦ (abs_le.mp (hF s)).1
  · rw [← nu0Single_const (S := S) (n := n) β D h p q C]
    exact nu0Single_mono β D h p q fun s ↦ (abs_le.mp (hF s)).2

/-- Reindexing replicas by an equivalence $e : \mathrm{Fin}(m) \simeq \mathrm{Fin}(n)$ leaves
`singleSpinQuenched` invariant. -/
theorem singleSpinQuenched_comp_equiv {S m n : ℕ} (β D h p q η : ℝ)
    (e : Fin m ≃ Fin n) (F : (Fin m → Spin S) → ℝ) :
    singleSpinQuenched β D h p q η (fun s ↦ F (s ∘ e)) =
      singleSpinQuenched β D h p q η F := by
  have hmn : m = n := by simpa using Fintype.card_congr e
  subst hmn; rw [singleSpinQuenched_def, singleSpinQuenched_def]; congr 1
  let E : (Fin m → Spin S) ≃ (Fin m → Spin S) := Equiv.arrowCongr e (Equiv.refl (Spin S))
  rw [← Equiv.sum_comp E]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hE : ∀ r, E s r = s (e.symm r) := fun _ ↦ rfl
  have hcomp' : (fun s : Fin m → Spin S ↦ F (s ∘ e)) (E s) = F s :=
    congrArg F (funext fun r ↦ congrArg s (e.symm_apply_apply r))
  change (fun s ↦ F (s ∘ e)) (E s) * ∏ r, singleSpinWeight β D h p q η (E s r) =
    F s * ∏ r, singleSpinWeight β D h p q η (s r)
  rw [hcomp']; congr 1; simp_rw [hE]
  exact Equiv.prod_comp e.symm (fun r ↦ singleSpinWeight β D h p q η (s r))

/-- Reindexing replicas by an equivalence $e : \mathrm{Fin}(m) \simeq \mathrm{Fin}(n)$ leaves
`nu0Single` invariant. -/
theorem nu0Single_comp_equiv {S m n : ℕ} (β D h p q : ℝ)
    (e : Fin m ≃ Fin n) (F : (Fin m → Spin S) → ℝ) :
    nu0Single β D h p q (fun s ↦ F (s ∘ e)) = nu0Single β D h p q F := by
  simp_rw [nu0Single_def, singleSpinQuenched_comp_equiv β D h p q _ e F]

private lemma singleSpinQuenched_mul_split {S m₁ m₂ : ℕ} (β D h p q η : ℝ)
    (F₁ : (Fin m₁ → Spin S) → ℝ) (F₂ : (Fin m₂ → Spin S) → ℝ) :
    singleSpinQuenched β D h p q η
        (fun s : Fin (m₁ + m₂) → Spin S ↦
          F₁ (fun i ↦ s (Fin.castAdd m₂ i)) * F₂ (fun j ↦ s (Fin.natAdd m₁ j))) =
      singleSpinQuenched β D h p q η F₁ * singleSpinQuenched β D h p q η F₂ := by
  rw [singleSpinQuenched_def, singleSpinQuenched_def, singleSpinQuenched_def, div_mul_div_comm,
    ← pow_add]
  congr 1
  let E : (Fin m₁ → Spin S) × (Fin m₂ → Spin S) ≃ (Fin (m₁ + m₂) → Spin S) :=
    (Equiv.sumArrowEquivProdArrow (Fin m₁) (Fin m₂) (Spin S)).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl (Spin S)))
  rw [← Equiv.sum_comp E, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
  have h1 : (fun i ↦ E (s₁, s₂) (Fin.castAdd m₂ i)) = s₁ := by
    ext i; simp [E, Equiv.arrowCongr_apply, finSumFinEquiv_symm_apply_castAdd]
  have h2 : (fun j ↦ E (s₁, s₂) (Fin.natAdd m₁ j)) = s₂ := by
    ext j; simp [E, Equiv.arrowCongr_apply, finSumFinEquiv_symm_apply_natAdd]
  have hprod : (∏ r : Fin (m₁ + m₂), singleSpinWeight β D h p q η (E (s₁, s₂) r)) =
      (∏ i : Fin m₁, singleSpinWeight β D h p q η (s₁ i)) *
        (∏ j : Fin m₂, singleSpinWeight β D h p q η (s₂ j)) := by
    rw [← Equiv.prod_comp finSumFinEquiv
        (fun r ↦ singleSpinWeight β D h p q η (E (s₁, s₂) r)),
      Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [E, Equiv.arrowCongr_apply, finSumFinEquiv_symm_apply_castAdd]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [E, Equiv.arrowCongr_apply, finSumFinEquiv_symm_apply_natAdd]
  rw [h1, h2, hprod]; ring

/-- Marginalization / fresh-replica extension for `singleSpinQuenched` along any replica injection
$e : \mathrm{Fin}(m) \hookrightarrow \mathrm{Fin}(n)$. -/
theorem singleSpinQuenched_reindex {S m n : ℕ} (β D h p q η : ℝ)
    (e : Fin m ↪ Fin n) (F : (Fin m → Spin S) → ℝ) :
    singleSpinQuenched β D h p q η (fun s ↦ F (s ∘ e)) =
      singleSpinQuenched β D h p q η F := by
  classical
  let k := Fintype.card ↥((Set.range e)ᶜ)
  let ec : Fin k ≃ ↥((Set.range e)ᶜ) := (Fintype.equivFin ↥((Set.range e)ᶜ)).symm
  let er : Fin m ≃ ↥(Set.range e) := Equiv.ofInjective e e.injective
  let E : Fin (m + k) ≃ Fin n :=
    finSumFinEquiv.symm.trans ((er.sumCongr ec).trans (Equiv.Set.sumCompl (Set.range e)))
  have hE : ∀ i : Fin m, E (Fin.castAdd k i) = e i := fun i ↦ by simp [E, er]
  have hrew := singleSpinQuenched_comp_equiv β D h p q η E.symm
    (fun s : Fin n → Spin S ↦ F (s ∘ e))
  have hfun : (fun s : Fin (m + k) → Spin S ↦ F ((s ∘ E.symm) ∘ e)) =
      fun s : Fin (m + k) → Spin S ↦
        F (fun i ↦ s (Fin.castAdd k i)) * (fun _ : Fin k → Spin S ↦ (1 : ℝ))
          (fun j ↦ s (Fin.natAdd m j)) := by
    ext s; rw [mul_one]; congr 1; ext i; simp [Function.comp_apply, ← hE i]
  rw [← hrew, hfun]
  have hsplit := singleSpinQuenched_mul_split (S := S) (m₁ := m) (m₂ := k) β D h p q η F
    (fun _ : Fin k → Spin S ↦ (1 : ℝ))
  rw [hsplit, singleSpinQuenched_const, mul_one]

/-- Marginalization / fresh-replica extension for `nu0Single` along any replica injection
$e : \mathrm{Fin}(m) \hookrightarrow \mathrm{Fin}(n)$. -/
theorem nu0Single_reindex {S m n : ℕ} (β D h p q : ℝ)
    (e : Fin m ↪ Fin n) (F : (Fin m → Spin S) → ℝ) :
    nu0Single β D h p q (fun s ↦ F (s ∘ e)) = nu0Single β D h p q F := by
  simp_rw [nu0Single_def, singleSpinQuenched_reindex β D h p q _ e F]

/-- Quenched product factorization for observables supported on disjoint replica subsets under
`singleSpinQuenched`. -/
theorem singleSpinQuenched_mul_of_disjoint {S m₁ m₂ n : ℕ} (β D h p q η : ℝ)
    (e₁ : Fin m₁ ↪ Fin n) (e₂ : Fin m₂ ↪ Fin n) (hdisj : ∀ i j, e₁ i ≠ e₂ j)
    (F₁ : (Fin m₁ → Spin S) → ℝ) (F₂ : (Fin m₂ → Spin S) → ℝ) :
    singleSpinQuenched β D h p q η (fun s ↦ F₁ (s ∘ e₁) * F₂ (s ∘ e₂)) =
      singleSpinQuenched β D h p q η F₁ * singleSpinQuenched β D h p q η F₂ := by
  have hinj : Function.Injective (Sum.elim e₁ e₂ ∘ finSumFinEquiv.symm) := by
    refine Function.Injective.comp ?_ finSumFinEquiv.symm.injective
    intro x y hxy
    rcases x with i | j <;> rcases y with i' | j'
    · exact congrArg Sum.inl (e₁.injective hxy)
    · exact False.elim (hdisj i j' hxy)
    · exact False.elim (hdisj i' j hxy.symm)
    · exact congrArg Sum.inr (e₂.injective hxy)
  let e₁₂ : Fin (m₁ + m₂) ↪ Fin n := ⟨Sum.elim e₁ e₂ ∘ finSumFinEquiv.symm, hinj⟩
  have h1 : ∀ (s : Fin n → Spin S), (fun i ↦ (s ∘ e₁₂) (Fin.castAdd m₂ i)) = s ∘ e₁ := by
    intro s; ext i; simp [e₁₂, finSumFinEquiv_symm_apply_castAdd]
  have h2 : ∀ (s : Fin n → Spin S), (fun j ↦ (s ∘ e₁₂) (Fin.natAdd m₁ j)) = s ∘ e₂ := by
    intro s; ext j; simp [e₁₂, finSumFinEquiv_symm_apply_natAdd]
  have hrew := singleSpinQuenched_reindex β D h p q η e₁₂
    (fun τ : Fin (m₁ + m₂) → Spin S ↦
      F₁ (fun i ↦ τ (Fin.castAdd m₂ i)) * F₂ (fun j ↦ τ (Fin.natAdd m₁ j)))
  simp_rw [h1, h2] at hrew
  rw [hrew, singleSpinQuenched_mul_split]

/-- Bridge from `nuT` at $t = 0$ on a product $F(\epsilon_1,\dots,\epsilon_n) G(\bm{\rho})$ to
`nu0Single F * nuT ... 0 G`. -/
theorem nuT_zero_lastSpin_mul_eq {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ)
    (F : (Fin n → Spin S) → ℝ) (G : (Fin n → Config N S) → ℝ)
    (hG : ∀ σ τ : Fin n → Config N S,
      (∀ r : Fin n, ∀ i : Fin N, i.1 < N - 1 → σ r i = τ r i) → G σ = G τ) :
    nuT hN β D h p q 0 (fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN)) * G σ) =
      nu0Single β D h p q F * nuT hN β D h p q 0 G := by
  rw [nuT_zero_mul_eq hN β D h p q F G hG, nu0Single_def]
  rfl

/-- Bridge from `nuT` at $t = 0$ on a pure last-spin observable $F(\epsilon_1,\dots,\epsilon_n)$ to
`nu0Single F`. -/
theorem nuT_zero_lastSpin_eq {N S n : ℕ} (hN : 1 ≤ N) (β D h p q : ℝ)
    (F : (Fin n → Spin S) → ℝ) :
    nuT hN β D h p q 0 (fun σ ↦ F (fun r ↦ σ r (lastSiteIdx hN))) =
      nu0Single β D h p q F := by
  have h := nuT_zero_lastSpin_mul_eq hN β D h p q F (fun _ ↦ (1 : ℝ)) fun _ _ _ ↦ rfl
  simpa only [mul_one, nuT_const] using h


end Papers.arxiv_2312_15774
