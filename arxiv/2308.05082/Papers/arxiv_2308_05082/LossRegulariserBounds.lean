module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Approximation.BarronRidge
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Data Consistency Loss, Untamed Regulariser, and Tamed Regulariser Bounds

This module formalizes the training objectives and regularisation bounds from Section 4
(`LossFunctions.tex`), including exact non-vacuity and errata counterexamples for the untamed
and tamed averaged regularisers.

## Main declarations

* `Papers.arxiv_2308_05082.dataConsistencyLoss`,
  `Papers.arxiv_2308_05082.totalTrainingLoss`: data consistency and weighted total training
  losses (`eq:elldata`).
* `Papers.arxiv_2308_05082.untamedRegLoss`,
  `Papers.arxiv_2308_05082.le_sqrt_card_mul_untamedRegLoss_avg`,
  `Papers.arxiv_2308_05082.untamedRegLoss_avg_strict_bound_false_singleton`,
  `Papers.arxiv_2308_05082.untamedRegLoss_avg_bound_false_pair`: sharp untamed regulariser
  bounds and counterexamples (`eq:regLd3pt`, `eq:regLdxdt`).
* `Papers.arxiv_2308_05082.tamedRegTerm`, `Papers.arxiv_2308_05082.tamedRegLoss`,
  `Papers.arxiv_2308_05082.relu_tamed_eq_zero_iff`,
  `Papers.arxiv_2308_05082.le_sqrt_tamedRegLoss_scaled_bound`,
  `Papers.arxiv_2308_05082.tamedRegTerm_at_one_tenth_pos`,
  `Papers.arxiv_2308_05082.tamedRegLoss_unscaled_bound_false_pair`: tamed regulariser bounds on
  `Real.relu`, exact `1 / √10` threshold, and counterexamples (`eq:regLdxdtTamed`).

## Source correspondence

* `LossFunctions.tex`: lines 16–25 (`eq:elldata`), 45, and Section 4.2 (`eq:regLd3pt`,
  `eq:regLdxdt`, line 55, `eq:regLdxdtTamed`, lines 72–77).

## Formalization Notes

* `LossFunctions.tex` line 55 omits the sample-count scaling `√|s|` (and strictness fails at
  `|s| = 1`).
* `LossFunctions.tex` line 77 prints `0.1` instead of `1 / √10` for the vanishing threshold and
  omits sample-count scaling `|s|` in the multi-sample upper bound.
-/


@[expose] public section

namespace Papers.arxiv_2308_05082

/-! ### 1. Data Consistency Loss -/

section DataConsistencyLoss

variable {ι κ E : Type*} [SeminormedAddCommGroup E]

/-- The data consistency loss $\ell_{\mathrm{data}} = \sum_{k \in s} \sum_{v \in t} \|r(k, v)\|^2$
summing squared residual norms over training trajectories `s` and interior stencil vertices `t`. -/
def dataConsistencyLoss (s : Finset ι) (t : Finset κ) (r : ι → κ → E) : ℝ :=
  ∑ k ∈ s, ∑ v ∈ t, ‖r k v‖ ^ 2

theorem dataConsistencyLoss_def (s : Finset ι) (t : Finset κ) (r : ι → κ → E) :
    dataConsistencyLoss s t r = ∑ k ∈ s, ∑ v ∈ t, ‖r k v‖ ^ 2 :=
  rfl

/-- The data consistency loss is always nonnegative. -/
theorem dataConsistencyLoss_nonneg (s : Finset ι) (t : Finset κ) (r : ι → κ → E) :
    0 ≤ dataConsistencyLoss s t r :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The data consistency loss vanishes if and only if every residual norm on `s × t` is zero. -/
theorem dataConsistencyLoss_eq_zero_iff_norm {s : Finset ι} {t : Finset κ} {r : ι → κ → E} :
    dataConsistencyLoss s t r = 0 ↔ ∀ k ∈ s, ∀ v ∈ t, ‖r k v‖ = 0 := by
  rw [dataConsistencyLoss_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine forall₂_congr fun k _ ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact forall₂_congr fun v _ ↦ sq_eq_zero_iff

end DataConsistencyLoss

section DataConsistencyLossNormed

variable {ι κ E : Type*} [NormedAddCommGroup E]

/-- On a normed space, the data consistency loss vanishes if and only if every residual
vanishes on `s × t`. -/
theorem dataConsistencyLoss_eq_zero_iff {s : Finset ι} {t : Finset κ} {r : ι → κ → E} :
    dataConsistencyLoss s t r = 0 ↔ ∀ k ∈ s, ∀ v ∈ t, r k v = 0 := by
  rw [dataConsistencyLoss_eq_zero_iff_norm]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ norm_eq_zero

/-- For any constant discrete Lagrangian density `L_d ≡ c`, the Fréchet derivative of every
stencil action sum vanishes identically, so the resulting data consistency loss is zero. -/
theorem dataConsistencyLoss_const_lagrangian {α ι κ V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (s : Finset ι) (t : Finset κ)
    (c : ℝ) (stencil : ι → κ → Finset α) (u : ι → κ → V) :
    dataConsistencyLoss s t
      (fun k v ↦ fderiv ℝ (fun x : V ↦ ∑ _j ∈ stencil k v, (fun _ : V ↦ c) x) (u k v)) = 0 := by
  rw [dataConsistencyLoss_eq_zero_iff]
  intro k _ v _
  have hconst : (fun x : V ↦ ∑ _j ∈ stencil k v, (fun _ : V ↦ c) x) =
      fun _ : V ↦ ((stencil k v).card : ℝ) * c := by
    ext x
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hconst, fderiv_const_apply]

/-- Total weighted training loss $\ell = \ell_{\mathrm{data}} + w \ell_{\mathrm{reg}}$
(`LossFunctions.tex`, line 16). -/
def totalTrainingLoss (w ℓdata ℓreg : ℝ) : ℝ :=
  ℓdata + w * ℓreg

theorem totalTrainingLoss_def (w ℓdata ℓreg : ℝ) :
    totalTrainingLoss w ℓdata ℓreg = ℓdata + w * ℓreg := rfl

/-- For nonnegative weight $w \ge 0$ and nonnegative terms, the total training loss is
nonnegative. -/
theorem totalTrainingLoss_nonneg {w ℓdata ℓreg : ℝ} (hw : 0 ≤ w) (hd : 0 ≤ ℓdata)
    (hr : 0 ≤ ℓreg) : 0 ≤ totalTrainingLoss w ℓdata ℓreg :=
  add_nonneg hd (mul_nonneg hw hr)

end DataConsistencyLossNormed

/-! ### 2. Untamed Regulariser -/

section UntamedRegLoss

variable {ι : Type*}

/-- The untamed regulariser $\ell_{\mathrm{reg}}(\alpha, \rho) = \alpha \sum_{j \in s} \rho_j^2$.
Setting $\alpha = 1 / |s|$ gives the averaged regulariser of `eq:regLd3pt` and `eq:regLdxdt`,
while $\alpha = 1$ gives the unnormalized sum. -/
def untamedRegLoss (α : ℝ) (s : Finset ι) (ρ : ι → ℝ) : ℝ :=
  α * ∑ j ∈ s, (ρ j) ^ 2

theorem untamedRegLoss_def (α : ℝ) (s : Finset ι) (ρ : ι → ℝ) :
    untamedRegLoss α s ρ = α * ∑ j ∈ s, (ρ j) ^ 2 :=
  rfl

/-- For $\alpha \ge 0$, the untamed regulariser is nonnegative. -/
theorem untamedRegLoss_nonneg {α : ℝ} (hα : 0 ≤ α) (s : Finset ι) (ρ : ι → ℝ) :
    0 ≤ untamedRegLoss α s ρ :=
  mul_nonneg hα (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact sharp per-sample bound for the untamed regulariser: for $\alpha > 0$ and $j \in s$,
$|\rho_j| \le \sqrt{\ell_{\mathrm{reg}} / \alpha}$ (in particular $\rho_j \le
\sqrt{\ell_{\mathrm{reg}} / \alpha}$). -/
theorem abs_le_sqrt_untamedRegLoss_div {α : ℝ} (hα : 0 < α) {s : Finset ι} {ρ : ι → ℝ}
    {j : ι} (hj : j ∈ s) :
    |ρ j| ≤ Real.sqrt (untamedRegLoss α s ρ / α) := by
  rw [untamedRegLoss_def, mul_div_cancel_left₀ _ hα.ne']
  have hle : (ρ j) ^ 2 ≤ ∑ i ∈ s, (ρ i) ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hj
  calc
    |ρ j| = Real.sqrt ((ρ j) ^ 2) := (Real.sqrt_sq_eq_abs (ρ j)).symm
    _ ≤ Real.sqrt (∑ i ∈ s, (ρ i) ^ 2) := Real.sqrt_le_sqrt hle

/-- Sharp per-sample upper bound $\rho_j \le \sqrt{\ell_{\mathrm{reg}} / \alpha}$ for $\alpha > 0$
and $j \in s$. -/
theorem le_sqrt_untamedRegLoss_div {α : ℝ} (hα : 0 < α) {s : Finset ι} {ρ : ι → ℝ}
    {j : ι} (hj : j ∈ s) :
    ρ j ≤ Real.sqrt (untamedRegLoss α s ρ / α) :=
  (le_abs_self (ρ j)).trans (abs_le_sqrt_untamedRegLoss_div hα hj)

/-- For the averaged untamed regulariser ($\alpha = |s|^{-1}$), every sample $j \in s$ satisfies
$\rho_j \le \sqrt{|s| \cdot \ell_{\mathrm{reg}}}$. -/
theorem le_sqrt_card_mul_untamedRegLoss_avg {s : Finset ι} {ρ : ι → ℝ}
    {j : ι} (hj : j ∈ s) :
    ρ j ≤ Real.sqrt ((s.card : ℝ) * untamedRegLoss (s.card : ℝ)⁻¹ s ρ) := by
  have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, hj⟩)
  have hα : (0 : ℝ) < (s.card : ℝ)⁻¹ := inv_pos.mpr hpos
  have h := le_sqrt_untamedRegLoss_div (ρ := ρ) hα hj
  rwa [div_inv_eq_mul, mul_comm] at h

/-- For the unnormalized untamed regulariser ($\alpha = 1$), every sample $j \in s$ satisfies
$\rho_j \le \sqrt{\ell_{\mathrm{reg}}}$. -/
theorem le_sqrt_untamedRegLoss_one {s : Finset ι} {ρ : ι → ℝ} {j : ι} (hj : j ∈ s) :
    ρ j ≤ Real.sqrt (untamedRegLoss 1 s ρ) := by
  simpa using le_sqrt_untamedRegLoss_div one_pos hj

/-- Counterexample (source erratum, `LossFunctions.tex` line 55, $M = 1$): for a single positive
sample $\rho_0 = 1$ with $\alpha = 1 / 1$, $\ell_{\mathrm{reg}} = 1$ and equality
$\rho_0 = \sqrt{\ell_{\mathrm{reg}}}$ holds, so the strict inequality
$\rho^\ast < \sqrt{\ell_{\mathrm{reg}}}$ fails. -/
theorem untamedRegLoss_avg_strict_bound_false_singleton :
    let s : Finset (Fin 1) := Finset.univ
    let ρ : Fin 1 → ℝ := fun _ ↦ 1
    (∀ j ∈ s, 0 < ρ j) ∧
      ¬ (ρ 0 < Real.sqrt (untamedRegLoss (s.card : ℝ)⁻¹ s ρ)) := by
  refine ⟨fun _ _ ↦ one_pos, ?_⟩
  simp [untamedRegLoss_def]

/-- Counterexample (source erratum, `LossFunctions.tex` line 55, $M = 2$): with $\alpha = 1/2$ and
strictly positive inverse-Hessian norms $\rho_0 = 2$, $\rho_1 = 1$, we have $\ell_{\mathrm{reg}} =
5 / 2$, so $\rho_0 = 2 > \sqrt{5 / 2} = \sqrt{\ell_{\mathrm{reg}}}$, refuting even the non-strict
unscaled bound $\rho^\ast \le \sqrt{\ell_{\mathrm{reg}}}$. -/
theorem untamedRegLoss_avg_bound_false_pair :
    let s : Finset (Fin 2) := Finset.univ
    let ρ : Fin 2 → ℝ := ![2, 1]
    (∀ j ∈ s, 0 < ρ j) ∧
      Real.sqrt (untamedRegLoss (s.card : ℝ)⁻¹ s ρ) < ρ 0 := by
  refine ⟨?_, ?_⟩
  · intro j _
    fin_cases j <;> norm_num
  · have hval : untamedRegLoss ((Finset.univ : Finset (Fin 2)).card : ℝ)⁻¹ Finset.univ
        (![2, 1] : Fin 2 → ℝ) = 5 / 2 := by
      simp [untamedRegLoss_def, Fin.sum_univ_two]
      norm_num
    rw [hval]
    have hlt : Real.sqrt (5 / 2) < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4] at hlt
    exact hlt

end UntamedRegLoss

/-! ### 3. Tamed Regulariser -/

section TamedRegLoss

variable {ι : Type*}

private theorem relu_eq_zero_iff {x : ℝ} : Real.relu x = 0 ↔ x ≤ 0 := by
  simp [Real.relu_def]

/-- Single summand $\mathrm{relu}(-10 \rho^{-2} + 1)$ of the tamed regulariser `eq:regLdxdtTamed`
expressed as a function of $\rho = \|\Lambda^{-1}\|$. -/
noncomputable def tamedRegTerm (ρ : ℝ) : ℝ :=
  Real.relu (-10 * ρ⁻¹ ^ 2 + 1)

theorem tamedRegTerm_def (ρ : ℝ) : tamedRegTerm ρ = Real.relu (-10 * ρ⁻¹ ^ 2 + 1) :=
  rfl

/-- The averaged tamed regulariser `eq:regLdxdtTamed`:
$\ell_{\mathrm{reg}} = |s|^{-1} \sum_{j \in s} \mathrm{relu}(-10 \rho_j^{-2} + 1)$. -/
noncomputable def tamedRegLoss (s : Finset ι) (ρ : ι → ℝ) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ j ∈ s, tamedRegTerm (ρ j)

theorem tamedRegLoss_def (s : Finset ι) (ρ : ι → ℝ) :
    tamedRegLoss s ρ = (s.card : ℝ)⁻¹ * ∑ j ∈ s, tamedRegTerm (ρ j) :=
  rfl

/-- Every tamed regulariser summand is nonnegative. -/
theorem tamedRegTerm_nonneg (ρ : ℝ) : 0 ≤ tamedRegTerm ρ :=
  Real.relu_nonneg _

/-- For every $\rho > 0$, the tamed regulariser summand satisfies
$\mathrm{tamedRegTerm}(\rho) < 1$. -/
theorem tamedRegTerm_lt_one {ρ : ℝ} (hρ : 0 < ρ) : tamedRegTerm ρ < 1 := by
  rw [tamedRegTerm_def, Real.relu_def, max_lt_iff]
  refine ⟨one_pos, ?_⟩
  have hpos : 0 < 10 * ρ⁻¹ ^ 2 := by positivity
  linarith

/-- The averaged tamed regulariser is always nonnegative. -/
theorem tamedRegLoss_nonneg (s : Finset ι) (ρ : ι → ℝ) : 0 ≤ tamedRegLoss s ρ := by
  rw [tamedRegLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ tamedRegTerm_nonneg _)

/-- On a nonempty sample set with $\rho_j > 0$ for all $j \in s$, the averaged tamed regulariser
takes values in $[0, 1)$. -/
theorem tamedRegLoss_lt_one {s : Finset ι} (hs : s.Nonempty) {ρ : ι → ℝ}
    (hρ : ∀ j ∈ s, 0 < ρ j) :
    tamedRegLoss s ρ < 1 := by
  rw [tamedRegLoss_def]
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  rw [inv_mul_lt_iff₀ hcard, mul_one]
  calc
    ∑ j ∈ s, tamedRegTerm (ρ j) < ∑ _j ∈ s, (1 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hs fun j hj ↦ tamedRegTerm_lt_one (hρ j hj)
    _ = (s.card : ℝ) := by simp

/-- On a nonempty sample set with $\rho_j > 0$, the averaged tamed regulariser satisfies
$\ell_{\mathrm{reg}} \le 1$. -/
theorem tamedRegLoss_le_one {s : Finset ι} (hs : s.Nonempty) {ρ : ι → ℝ}
    (hρ : ∀ j ∈ s, 0 < ρ j) :
    tamedRegLoss s ρ ≤ 1 :=
  (tamedRegLoss_lt_one hs hρ).le

/-- Exact vanishing threshold in terms of $\sigma^2$:
$\mathrm{relu}(-10 \sigma^2 + 1) = 0 \iff 1 / 10 \le \sigma^2$. -/
theorem relu_tamed_eq_zero_iff_sq (σ : ℝ) :
    Real.relu (-10 * σ ^ 2 + 1) = 0 ↔ (1 / 10 : ℝ) ≤ σ ^ 2 := by
  rw [relu_eq_zero_iff]
  constructor <;> intro h <;> linarith

/-- Exact vanishing threshold in terms of $\sigma \ge 0$:
$\mathrm{relu}(-10 \sigma^2 + 1) = 0 \iff 1 / \sqrt{10} \le \sigma$. -/
theorem relu_tamed_eq_zero_iff {σ : ℝ} (hσ : 0 ≤ σ) :
    Real.relu (-10 * σ ^ 2 + 1) = 0 ↔ 1 / Real.sqrt 10 ≤ σ := by
  rw [relu_tamed_eq_zero_iff_sq]
  have h10 : (0 : ℝ) ≤ 10 := by norm_num
  have hsq : (1 / Real.sqrt 10) ^ 2 = (1 / 10 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt h10]
  rw [← hsq]
  exact ⟨fun h ↦ (sq_le_sq₀ (by positivity) hσ).mp h,
    fun h ↦ (sq_le_sq₀ (by positivity) hσ).mpr h⟩

/-- Counterexample (source erratum, `LossFunctions.tex` line 77): at $\sigma = 1 / 10$, the tamed
summand equals $9 / 10 > 0$, refuting the claim that summands vanish whenever $\sigma \ge 0.1$. -/
theorem tamedRegTerm_at_one_tenth_pos :
    Real.relu (-10 * ((1 / 10 : ℝ)) ^ 2 + 1) = 9 / 10 ∧
      0 < Real.relu (-10 * ((1 / 10 : ℝ)) ^ 2 + 1) := by
  have h : -10 * ((1 / 10 : ℝ)) ^ 2 + 1 = 9 / 10 := by norm_num
  rw [Real.relu_def, h]
  norm_num

/-- Sharp single-sample bound for the tamed regulariser: for $\rho > 0$, we have
$\rho \le \sqrt{10 (1 - \mathrm{tamedRegTerm}(\rho))^{-1}}$. -/
theorem le_sqrt_tamedRegTerm_bound {ρ : ℝ} (hρ : 0 < ρ) :
    ρ ≤ Real.sqrt (10 * (1 - tamedRegTerm ρ)⁻¹) := by
  have hlt : tamedRegTerm ρ < 1 := tamedRegTerm_lt_one hρ
  have hsub : 0 < 1 - tamedRegTerm ρ := sub_pos.mpr hlt
  have hineq : -10 * ρ⁻¹ ^ 2 + 1 ≤ tamedRegTerm ρ := Real.le_relu _
  have hinv : 1 - tamedRegTerm ρ ≤ 10 * ρ⁻¹ ^ 2 := by linarith
  have hρsq : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  have hsq : ρ ^ 2 ≤ 10 * (1 - tamedRegTerm ρ)⁻¹ := by
    have hmul : (1 - tamedRegTerm ρ) * ρ ^ 2 ≤ 10 := by
      have h1 : 10 * ρ⁻¹ ^ 2 * ρ ^ 2 = 10 := by
        rw [inv_pow]
        field_simp [hρ.ne']
      calc
        (1 - tamedRegTerm ρ) * ρ ^ 2 ≤ 10 * ρ⁻¹ ^ 2 * ρ ^ 2 :=
          mul_le_mul_of_nonneg_right hinv hρsq.le
        _ = 10 := h1
    rw [← div_eq_mul_inv, le_div_iff₀ hsub, mul_comm]
    exact hmul
  calc
    ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq hρ.le).symm
    _ ≤ Real.sqrt (10 * (1 - tamedRegTerm ρ)⁻¹) := Real.sqrt_le_sqrt hsq

/-- Sharp multi-sample bound for the averaged tamed regulariser: if $|s| \cdot \ell_{\mathrm{reg}}
< 1$ and $j \in s$ with $\rho_j > 0$, then
$\rho_j \le \sqrt{10 (1 - |s| \cdot \ell_{\mathrm{reg}})^{-1}}$. -/
theorem le_sqrt_tamedRegLoss_scaled_bound {s : Finset ι} {ρ : ι → ℝ} {j : ι}
    (hj : j ∈ s) (hρ : 0 < ρ j) (hlt : (s.card : ℝ) * tamedRegLoss s ρ < 1) :
    ρ j ≤ Real.sqrt (10 * (1 - (s.card : ℝ) * tamedRegLoss s ρ)⁻¹) := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨j, hj⟩).ne'
  have hsum : (s.card : ℝ) * tamedRegLoss s ρ = ∑ i ∈ s, tamedRegTerm (ρ i) := by
    rw [tamedRegLoss_def, mul_inv_cancel_left₀ hcard]
  have hterm_le : tamedRegTerm (ρ j) ≤ (s.card : ℝ) * tamedRegLoss s ρ := by
    rw [hsum]
    exact Finset.single_le_sum (fun _ _ ↦ tamedRegTerm_nonneg _) hj
  have h1 : 0 < 1 - (s.card : ℝ) * tamedRegLoss s ρ := sub_pos.mpr hlt
  have h2 : 1 - (s.card : ℝ) * tamedRegLoss s ρ ≤ 1 - tamedRegTerm (ρ j) := by linarith
  have h3 : (1 - tamedRegTerm (ρ j))⁻¹ ≤ (1 - (s.card : ℝ) * tamedRegLoss s ρ)⁻¹ :=
    inv_anti₀ h1 h2
  exact (le_sqrt_tamedRegTerm_bound hρ).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h3 (by norm_num)))

/-- Average inverse-square bound for the tamed regulariser on any nonempty sample set:
$(1 - \ell_{\mathrm{reg}}) / 10 \le |s|^{-1} \sum_{j \in s} \rho_j^{-2}$. -/
theorem one_sub_tamedRegLoss_div_ten_le_avg_inv_sq {s : Finset ι} (hs : s.Nonempty)
    (ρ : ι → ℝ) :
    (1 - tamedRegLoss s ρ) / 10 ≤ (s.card : ℝ)⁻¹ * ∑ j ∈ s, (ρ j)⁻¹ ^ 2 := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hsum : ∑ j ∈ s, (-10 * (ρ j)⁻¹ ^ 2 + 1) ≤ ∑ j ∈ s, tamedRegTerm (ρ j) :=
    Finset.sum_le_sum fun j _ ↦ Real.le_relu _
  have hexpand : ∑ j ∈ s, (-10 * (ρ j)⁻¹ ^ 2 + 1) =
      -10 * (∑ j ∈ s, (ρ j)⁻¹ ^ 2) + (s.card : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hexpand] at hsum
  have havg : (s.card : ℝ)⁻¹ * (-10 * (∑ j ∈ s, (ρ j)⁻¹ ^ 2) + (s.card : ℝ)) ≤
      tamedRegLoss s ρ := by
    rw [tamedRegLoss_def]
    exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
  have hsimp : (s.card : ℝ)⁻¹ * (-10 * (∑ j ∈ s, (ρ j)⁻¹ ^ 2) + (s.card : ℝ)) =
      -10 * ((s.card : ℝ)⁻¹ * ∑ j ∈ s, (ρ j)⁻¹ ^ 2) + 1 := by
    field_simp [hcard_pos.ne']
  rw [hsimp] at havg
  linarith

/-- Counterexample (source erratum, `LossFunctions.tex` line 77, $M = 2$): for $\rho_0 = 100$ and
$\rho_1 = 1$, we have $\mathrm{tamedRegTerm}(\rho_1) = 0$ and
$\ell_{\mathrm{reg}} = \frac{1}{2}(1 - 10^{-3}) < 1/2$, so
$\sqrt{10 (1 - \ell_{\mathrm{reg}})^{-1}} < \sqrt{20} < 5 < 100 = \rho_0$, refuting the
unscaled dataset-wide bound $\rho^\ast \le \sqrt{10(1 - \ell_{\mathrm{reg}})^{-1}}$. -/
theorem tamedRegLoss_unscaled_bound_false_pair :
    let s : Finset (Fin 2) := Finset.univ
    let ρ : Fin 2 → ℝ := ![100, 1]
    (∀ j ∈ s, 0 < ρ j) ∧
      Real.sqrt (10 * (1 - tamedRegLoss s ρ)⁻¹) < ρ 0 := by
  refine ⟨?_, ?_⟩
  · intro j _
    fin_cases j <;> norm_num
  · have hterm1 : tamedRegTerm 1 = 0 := by
      rw [tamedRegTerm_def, relu_eq_zero_iff]
      norm_num
    have hterm0 : tamedRegTerm 100 = 999 / 1000 := by
      rw [tamedRegTerm_def, Real.relu_def]
      norm_num
    have hloss : tamedRegLoss (Finset.univ : Finset (Fin 2)) (![100, 1] : Fin 2 → ℝ) =
        999 / 2000 := by
      simp [tamedRegLoss_def, Fin.sum_univ_two, hterm0, hterm1]
      norm_num
    rw [hloss]
    have hval : (10 : ℝ) * (1 - 999 / 2000)⁻¹ = 20000 / 1001 := by norm_num
    rw [hval]
    have hlt : (20000 / 1001 : ℝ) < 100 ^ 2 := by norm_num
    calc
      Real.sqrt (20000 / 1001) < Real.sqrt (100 ^ 2) :=
        Real.sqrt_lt_sqrt (by norm_num) hlt
      _ = 100 := Real.sqrt_sq (by norm_num)
      _ = (![100, 1] : Fin 2 → ℝ) 0 := rfl

end TamedRegLoss

end Papers.arxiv_2308_05082
