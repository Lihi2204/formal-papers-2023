module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slawomir Klimek, Matt McBride, Kaoru Sakai,
   "Implementations of Derivations on the Quantum Annulus", arXiv:2301.08655v1,
   https://arxiv.org/abs/2301.08655v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2301_08655.KernelEstimates
public import Papers.arxiv_2301_08655.WeightedGNS

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mode Parametrices `Q_n`, Algebraic Inversion, and Exponential Domain Closure

Formalizes Section 3.5 (`Q_n` and Proposition `D_n Q_n f = f`, `Q_n D_n f = f`, together with the
repaired `Q_n g ∈ dom(\bar{D}_n)` statement) and the exponential weight / `modeQOp` setup of
Section 4 of *Implementations of Derivations on the Quantum Annulus* (`arXiv:2301.08655`).

## Main declarations

* `Papers.«arxiv-2301.08655».modeQKernel`, `modeQSeq`, `modeDDiff`, `modeDDiff_modeQSeq`,
  `modeQSeq_modeDDiff`
* `Papers.«arxiv-2301.08655».expWeight`, `expMu`, `betaStdC`, `alphaExp`, `modeQWeighted`,
  `modeQOp`
* `Papers.«arxiv-2301.08655».isCompactOperator_modeQOp`, `norm_modeQOp_eq`, `modeQOp_apply`,
  `modeQOp_apply_c00`
* `Papers.«arxiv-2301.08655».isClosable_of_modeDDiff`, `modeQOp_mem_closure_of_c00`,
  `modeQOp_mem_closure`, `modeQOp_closure_right_inv`, `modeQOp_closure_left_inv`

## Source correspondence

* `Implem_Der_Annulus.tex`:
  * Section 3.5 (lines 404–423): formal inverse `modeQKernel`, `modeQSeq`, and Proposition on
    `c₀₀(ℤ)` (`modeDDiff_modeQSeq`, `modeQSeq_modeDDiff`).
  * Section 3.5 (line 413, repaired): for the exponential weights of Section 4 (`0 < b < a < γ`),
    left-truncation shows `modeQOp ... n g ∈ D₀.closure.domain` for every `g ∈ c₀₀(ℤ)` and, by
    closedness and density, for all `g ∈ ℓ²_{w_b}(ℤ)`, together with the two-sided inverse
    identities `modeQOp_closure_right_inv` and `modeQOp_closure_left_inv`.
  * Section 4 (lines 461–465): `expWeight`, `expMu`, `betaStdC`, `alphaExp`.

## Formalization notes

* On line 413 of `Implem_Der_Annulus.tex`, the paper asserts `Q_n : c₀₀(ℤ) → dom(D)` (claiming the
  outputs are eventually constant), whereas for `γ > 0` (`μ(j)/μ(l) = e^{-(γ/2)(j-l)}`),
  `Q_n g(l)` typically decays exponentially as `l → -∞` rather than stabilizing; the true
  containment holds for the operator closure `dom(\bar{D}_n)` (`modeQOp_mem_closure_of_c00`,
  `modeQOp_mem_closure`).
-/

public section

open Complex ContinuousLinearMap Filter Finset Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2301_08655

section FormalModeInverse

/-- Formal kernel matrix entry `(l, j)` of the `n`-th mode inverse `Q_n` associated to coefficient
sequences `β, μ : ℤ → ℂ`. -/
noncomputable def modeQKernel (β μ : ℤ → ℂ) (n l j : ℤ) : ℂ :=
  if j < l then 0
  else if 0 ≤ n then
    ((∏ k ∈ Ico l (l + n), β k) / (∏ k ∈ Ico j (j + n + 1), β k)) * (μ j / μ l)
  else
    ((∏ k ∈ Ico (j + n + 1) j, β k) / (∏ k ∈ Ico (l + n) l, β k)) * (μ j / μ l)

/-- Definitional formula for `modeQKernel`. -/
theorem modeQKernel_def (β μ : ℤ → ℂ) (n l j : ℤ) :
    modeQKernel β μ n l j = if j < l then 0
      else if 0 ≤ n then
        ((∏ k ∈ Ico l (l + n), β k) / (∏ k ∈ Ico j (j + n + 1), β k)) * (μ j / μ l)
      else ((∏ k ∈ Ico (j + n + 1) j, β k) / (∏ k ∈ Ico (l + n) l, β k)) * (μ j / μ l) := by rfl

/-- Lower-triangular entries (`j < l`) of `modeQKernel` vanish. -/
@[simp] theorem modeQKernel_of_lt (β μ : ℤ → ℂ) (n : ℤ) {l j : ℤ} (h : j < l) :
    modeQKernel β μ n l j = 0 := by
  rw [modeQKernel_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

/-- Formula for `modeQKernel` when `0 ≤ n` and `l ≤ j`. -/
theorem modeQKernel_of_nonneg (β μ : ℤ → ℂ) {n l j : ℤ} (hn : 0 ≤ n) (hlj : l ≤ j) :
    modeQKernel β μ n l j =
      ((∏ k ∈ Ico l (l + n), β k) / (∏ k ∈ Ico j (j + n + 1), β k)) * (μ j / μ l) := by
  rw [modeQKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd hlj (not_le.mpr h),
    ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- Formula for `modeQKernel` when `n < 0` and `l ≤ j`. -/
theorem modeQKernel_of_neg (β μ : ℤ → ℂ) {n l j : ℤ} (hn : n < 0) (hlj : l ≤ j) :
    modeQKernel β μ n l j =
      ((∏ k ∈ Ico (j + n + 1) j, β k) / (∏ k ∈ Ico (l + n) l, β k)) * (μ j / μ l) := by
  rw [modeQKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd hlj (not_le.mpr h),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hn)]

private theorem prod_ico_ne_zero {β : ℤ → ℂ} (hβ : ∀ k, β k ≠ 0) (a b : ℤ) :
    ∏ k ∈ Ico a b, β k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hβ k

private theorem prod_ico_insert_top {a b : ℤ} (h : a ≤ b) (β : ℤ → ℂ) :
    ∏ k ∈ Ico a (b + 1), β k = β b * ∏ k ∈ Ico a b, β k := by
  rw [show Ico a (b + 1) = insert b (Ico a b) from by
    ext k; simp only [mem_insert, mem_Ico]; omega, prod_insert (by simp)]

private theorem prod_ico_insert_bot {a b : ℤ} (h : a ≤ b) (β : ℤ → ℂ) :
    ∏ k ∈ Ico a (b + 1), β k = β a * ∏ k ∈ Ico (a + 1) (b + 1), β k := by
  rw [show Ico a (b + 1) = insert a (Ico (a + 1) (b + 1)) from by
    ext k; simp only [mem_insert, mem_Ico]; omega, prod_insert (by simp)]

/-- Diagonal identity `β(l + n) * Q_n(l, l) = 1` for `modeQKernel`. -/
theorem modeQKernel_self {β μ : ℤ → ℂ} (hβ : ∀ k, β k ≠ 0) (hμ : ∀ k, μ k ≠ 0) (n l : ℤ) :
    β (l + n) * modeQKernel β μ n l l = 1 := by
  rcases le_or_gt (0 : ℤ) n with hn | hn
  · rw [modeQKernel_of_nonneg β μ hn le_rfl, div_self (hμ l), mul_one,
      prod_ico_insert_top (by omega : l ≤ l + n)]
    field_simp [hβ (l + n), prod_ico_ne_zero hβ l (l + n)]
  · rw [modeQKernel_of_neg β μ hn le_rfl, div_self (hμ l), mul_one,
      show Ico (l + n) l = insert (l + n) (Ico (l + n + 1) l) from by
        ext k; simp only [mem_insert, mem_Ico]; omega, prod_insert (by simp)]
    field_simp [hβ (l + n), prod_ico_ne_zero hβ (l + n + 1) l]

/-- Left row-recurrence identity for `modeQKernel` when `l < j`. -/
theorem modeQKernel_succ_left {β μ : ℤ → ℂ} (hβ : ∀ k, β k ≠ 0) (hμ : ∀ k, μ k ≠ 0) (n : ℤ)
    {l j : ℤ} (hlj : l < j) :
    β (l + n) * modeQKernel β μ n l j =
      β l * (μ (l + 1) / μ l) * modeQKernel β μ n (l + 1) j := by
  rcases le_or_gt (0 : ℤ) n with hn | hn
  · rw [modeQKernel_of_nonneg β μ hn hlj.le, modeQKernel_of_nonneg β μ hn (by omega)]
    have hid : β (l + n) * ∏ k ∈ Ico l (l + n), β k =
        β l * ∏ k ∈ Ico (l + 1) (l + 1 + n), β k := by
      rw [← prod_ico_insert_top (by omega : l ≤ l + n),
        show l + 1 + n = l + n + 1 by ring, prod_ico_insert_bot (by omega : l ≤ l + n)]
    field_simp [prod_ico_ne_zero hβ j (j + n + 1), hμ l, hμ (l + 1)]; rw [hid]; ring
  · rw [modeQKernel_of_neg β μ hn hlj.le, modeQKernel_of_neg β μ hn (by omega)]
    have hid : β l * ∏ k ∈ Ico (l + n) l, β k =
        β (l + n) * ∏ k ∈ Ico (l + 1 + n) (l + 1), β k := by
      rw [← prod_ico_insert_top (by omega : l + n ≤ l),
        show l + 1 + n = l + n + 1 by ring, prod_ico_insert_bot (by omega : l + n ≤ l)]
    field_simp [prod_ico_ne_zero hβ (l + n) l, prod_ico_ne_zero hβ (l + 1 + n) (l + 1),
      hμ l, hμ (l + 1)]
    linear_combination -((∏ k ∈ Ico (j + n + 1) j, β k) * μ j) * hid

/-- Right column-recurrence identity for `modeQKernel` when `l ≤ j`. -/
theorem modeQKernel_succ_right {β μ : ℤ → ℂ} (hβ : ∀ k, β k ≠ 0) (hμ : ∀ k, μ k ≠ 0) (n : ℤ)
    {l j : ℤ} (hlj : l ≤ j) :
    modeQKernel β μ n l j * β j * (μ (j + 1) / μ j) =
      modeQKernel β μ n l (j + 1) * β (j + 1 + n) := by
  rcases le_or_gt (0 : ℤ) n with hn | hn
  · rw [modeQKernel_of_nonneg β μ hn hlj, modeQKernel_of_nonneg β μ hn (by omega)]
    have hid : β (j + 1 + n) * ∏ k ∈ Ico j (j + n + 1), β k =
        β j * ∏ k ∈ Ico (j + 1) (j + 1 + n + 1), β k := by
      rw [show j + n + 1 = j + 1 + n by ring, ← prod_ico_insert_top (by omega : j ≤ j + 1 + n),
        prod_ico_insert_bot (by omega : j ≤ j + 1 + n)]
    field_simp [prod_ico_ne_zero hβ j (j + n + 1), prod_ico_ne_zero hβ (j + 1) (j + 1 + n + 1),
      hμ j, hμ l]
    linear_combination -((∏ k ∈ Ico l (l + n), β k) * μ (j + 1)) * hid
  · rw [modeQKernel_of_neg β μ hn hlj, modeQKernel_of_neg β μ hn (by omega)]
    have hid : β j * ∏ k ∈ Ico (j + n + 1) j, β k =
        β (j + 1 + n) * ∏ k ∈ Ico (j + 1 + n + 1) (j + 1), β k := by
      rw [← prod_ico_insert_top (by omega : j + n + 1 ≤ j),
        show j + 1 + n = j + n + 1 by ring, prod_ico_insert_bot (by omega : j + n + 1 ≤ j)]
    field_simp [prod_ico_ne_zero hβ (l + n) l, hμ j, hμ l]; linear_combination μ (j + 1) * hid

/-- Formal inverse sequence operator `(Q_n g)(l) = ∑' j, modeQKernel β μ n l j * g j`. -/
noncomputable def modeQSeq (β μ : ℤ → ℂ) (n : ℤ) (g : ℤ → ℂ) (l : ℤ) : ℂ :=
  ∑' j : ℤ, modeQKernel β μ n l j * g j
/-- Definitional formula for `modeQSeq`. -/
theorem modeQSeq_def (β μ : ℤ → ℂ) (n : ℤ) (g : ℤ → ℂ) (l : ℤ) :
    modeQSeq β μ n g l = ∑' j : ℤ, modeQKernel β μ n l j * g j := by rfl
/-- Evaluation formula for `modeQSeq`. -/
@[simp] theorem modeQSeq_apply (β μ : ℤ → ℂ) (n : ℤ) (g : ℤ → ℂ) (l : ℤ) :
    modeQSeq β μ n g l = ∑' j : ℤ, modeQKernel β μ n l j * g j := by rfl

/-- When `g` vanishes for `|j| ≥ J₀`, `modeQSeq β μ n g l` reduces to a finite sum over
`Finset.Ico l J` for any `J ≥ J₀`. -/
theorem modeQSeq_eq_sum_Ico (β μ : ℤ → ℂ) (n : ℤ) {g : ℤ → ℂ} {J₀ : ℕ}
    (hJ₀ : ∀ j : ℤ, (J₀ : ℤ) ≤ |j| → g j = 0) (l J : ℤ) (hJ : (J₀ : ℤ) ≤ J) :
    modeQSeq β μ n g l = ∑ j ∈ Ico l J, modeQKernel β μ n l j * g j := by
  rw [modeQSeq_apply]; exact tsum_eq_sum fun j hj ↦ by
    rw [mem_Ico, not_and_or, not_le, not_lt] at hj
    rcases hj with hlt | hge
    · rw [modeQKernel_of_lt β μ n hlt, zero_mul]
    · rw [hJ₀ j (hJ.trans (hge.trans (le_abs_self j))), mul_zero]

/-- For `g` vanishing on `|j| ≥ J₀`, `modeQSeq β μ n g l = 0` for all `l ≥ J₀`. -/
theorem modeQSeq_zero_of_lt (β μ : ℤ → ℂ) (n : ℤ) {g : ℤ → ℂ} {J₀ : ℕ}
    (hJ₀ : ∀ j : ℤ, (J₀ : ℤ) ≤ |j| → g j = 0) {l : ℤ} (hl : (J₀ : ℤ) ≤ l) :
    modeQSeq β μ n g l = 0 := by
  rw [modeQSeq_eq_sum_Ico β μ n hJ₀ l l hl, Ico_self, sum_empty]

private theorem modeQSeq_eq_sum_symm (β μ : ℤ → ℂ) (n : ℤ) {g : ℤ → ℂ} {J₀ : ℕ}
    (hJ₀ : ∀ j : ℤ, (J₀ : ℤ) ≤ |j| → g j = 0) (l : ℤ) :
    modeQSeq β μ n g l = ∑ j ∈ Ico (-(J₀ : ℤ)) (J₀ : ℤ), modeQKernel β μ n l j * g j := by
  rw [modeQSeq_apply]; refine tsum_eq_sum fun j hj ↦ ?_
  rw [mem_Ico, not_and_or, not_le, not_lt] at hj
  rw [hJ₀ j (by cases abs_cases j <;> omega), mul_zero]

private theorem summable_modeQKernel_mul_of_eventuallyZero (β μ : ℤ → ℂ) (n : ℤ) {g : ℤ → ℂ}
    (hg : IsEventuallyZero g) (l : ℤ) : Summable fun j : ℤ ↦ modeQKernel β μ n l j * g j := by
  rw [isEventuallyZero_def] at hg; obtain ⟨J₀, hJ₀⟩ := hg
  refine summable_of_ne_finset_zero (s := Ico (-(J₀ : ℤ)) (J₀ : ℤ)) fun j hj ↦ ?_
  rw [mem_Ico, not_and_or, not_le, not_lt] at hj
  rw [hJ₀ j (by cases abs_cases j <;> omega), mul_zero]

/-- Additivity of `modeQSeq` on finitely supported sequences. -/
theorem modeQSeq_add (β μ : ℤ → ℂ) (n : ℤ) {g₁ g₂ : ℤ → ℂ}
    (hg₁ : IsEventuallyZero g₁) (hg₂ : IsEventuallyZero g₂) (l : ℤ) :
    modeQSeq β μ n (fun j ↦ g₁ j + g₂ j) l = modeQSeq β μ n g₁ l + modeQSeq β μ n g₂ l := by
  simp_rw [modeQSeq_apply, mul_add]
  exact (summable_modeQKernel_mul_of_eventuallyZero β μ n hg₁ l).tsum_add
    (summable_modeQKernel_mul_of_eventuallyZero β μ n hg₂ l)

/-- Scalar linearity of `modeQSeq`. -/
theorem modeQSeq_smul (β μ : ℤ → ℂ) (n : ℤ) (c : ℂ) (g : ℤ → ℂ) (l : ℤ) :
    modeQSeq β μ n (fun j ↦ c * g j) l = c * modeQSeq β μ n g l := by
  simp_rw [modeQSeq_apply, mul_left_comm, tsum_mul_left]

/-- Formal mode difference operator
`(D_n h)(l) = β(l + n) h(l) - β(l) (μ(l + 1) / μ(l)) h(l + 1)`. -/
noncomputable def modeDDiff (β μ : ℤ → ℂ) (n : ℤ) (h : ℤ → ℂ) (l : ℤ) : ℂ :=
  β (l + n) * h l - β l * (μ (l + 1) / μ l) * h (l + 1)
/-- Definitional formula for `modeDDiff`. -/
theorem modeDDiff_def (β μ : ℤ → ℂ) (n : ℤ) (h : ℤ → ℂ) (l : ℤ) :
    modeDDiff β μ n h l = β (l + n) * h l - β l * (μ (l + 1) / μ l) * h (l + 1) := by rfl
/-- Evaluation formula for `modeDDiff`. -/
@[simp] theorem modeDDiff_apply (β μ : ℤ → ℂ) (n : ℤ) (h : ℤ → ℂ) (l : ℤ) :
    modeDDiff β μ n h l = β (l + n) * h l - β l * (μ (l + 1) / μ l) * h (l + 1) := by rfl

/-- `modeDDiff` preserves `c₀₀(ℤ)`. -/
theorem IsEventuallyZero.modeDDiff (β μ : ℤ → ℂ) (n : ℤ) {h : ℤ → ℂ} (hh : IsEventuallyZero h) :
    IsEventuallyZero (modeDDiff β μ n h) := by
  rw [isEventuallyZero_def] at hh ⊢; obtain ⟨L₀, hL₀⟩ := hh
  refine ⟨L₀ + 1, fun l hl ↦ ?_⟩
  rw [modeDDiff_apply, hL₀ l (by omega),
    hL₀ (l + 1) (by cases abs_cases l <;> cases abs_cases (l + 1) <;> omega),
    mul_zero, mul_zero, sub_zero]

/-- Right-inverse identity `D_n Q_n g = g` for every `g ∈ c₀₀(ℤ)`. -/
theorem modeDDiff_modeQSeq {β μ : ℤ → ℂ} (hβ : ∀ k, β k ≠ 0) (hμ : ∀ k, μ k ≠ 0) (n : ℤ)
    {g : ℤ → ℂ} (hg : IsEventuallyZero g) (l : ℤ) :
    modeDDiff β μ n (modeQSeq β μ n g) l = g l := by
  rw [isEventuallyZero_def] at hg; obtain ⟨J₀, hJ₀⟩ := hg
  let J : ℤ := max (l + 1) (J₀ : ℤ)
  rw [modeDDiff_apply, modeQSeq_eq_sum_Ico β μ n hJ₀ l J (le_max_right _ _),
    modeQSeq_eq_sum_Ico β μ n hJ₀ (l + 1) J (le_max_right _ _),
    show Ico l J = insert l (Ico (l + 1) J) from by
      ext k; simp only [mem_insert, mem_Ico]; omega,
    sum_insert (by simp : l ∉ Ico (l + 1) J), mul_add, mul_sum, mul_sum, add_sub_assoc,
    ← mul_assoc, modeQKernel_self hβ hμ n l, one_mul]
  rw [← sum_sub_distrib, sum_eq_zero fun j hj ↦ ?_, add_zero]
  rw [← mul_assoc, ← mul_assoc, modeQKernel_succ_left hβ hμ n (mem_Ico.mp hj).1]; ring

/-- Left-inverse identity `Q_n D_n f = f` for every `f ∈ c₀₀(ℤ)`. -/
theorem modeQSeq_modeDDiff {β μ : ℤ → ℂ} (hβ : ∀ k, β k ≠ 0) (hμ : ∀ k, μ k ≠ 0) (n : ℤ)
    {f : ℤ → ℂ} (hf : IsEventuallyZero f) (l : ℤ) :
    modeQSeq β μ n (modeDDiff β μ n f) l = f l := by
  have hD := hf.modeDDiff β μ n; rw [isEventuallyZero_def] at hf hD
  obtain ⟨J₀, hJ₀⟩ := hf; obtain ⟨K₀, hK₀⟩ := hD
  let J : ℤ := max l (max (J₀ : ℤ) (K₀ : ℤ))
  rw [modeQSeq_eq_sum_Ico β μ n hK₀ l J ((le_max_right _ _).trans (le_max_right _ _))]
  let F : ℤ → ℂ := fun j ↦ modeQKernel β μ n l j * β (j + n) * f j
  have hcongr : ∑ j ∈ Ico l J, modeQKernel β μ n l j * modeDDiff β μ n f j =
      ∑ j ∈ Ico l J, (F j - F (j + 1)) := sum_congr rfl fun j hj ↦ by
    rw [modeDDiff_apply]; dsimp [F]
    linear_combination -(f (j + 1)) * modeQKernel_succ_right hβ hμ n (mem_Ico.mp hj).1
  have htele : ∀ m : ℕ, ∑ k ∈ range m, (F (l + (k : ℤ)) - F (l + (k : ℤ) + 1)) =
      F l - F (l + (m : ℤ)) := fun m ↦ by
    induction m with | zero => simp | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  have hbij : ∑ j ∈ Ico l J, (F j - F (j + 1)) =
      ∑ k ∈ range (J - l).toNat, (F (l + (k : ℤ)) - F (l + (k : ℤ) + 1)) := by
    symm; refine sum_bij (fun k _ ↦ l + (k : ℤ))
      (fun _ hk ↦ mem_Ico.mpr (by have := mem_range.mp hk; omega)) (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨(j - l).toNat, mem_range.mpr (by have := mem_Ico.mp hj; omega),
        by have := mem_Ico.mp hj; omega⟩) (fun _ _ ↦ rfl)
  rw [hcongr, hbij, htele, Int.toNat_of_nonneg (sub_nonneg.mpr (le_max_left _ _)), add_sub_cancel]
  dsimp [F]
  rw [mul_comm (modeQKernel β μ n l l) (β (l + n)), modeQKernel_self hβ hμ n l, one_mul,
    hJ₀ J (((le_max_left _ _).trans (le_max_right _ _)).trans (le_abs_self J)),
    mul_zero, sub_zero]

end FormalModeInverse

section ExponentialWeights

/-- Canonical exponential weight `w_a(l) = e^{-a|l|}`. -/
noncomputable def expWeight (a : ℝ) (l : ℤ) : ℝ := Real.exp (-a * |(l : ℝ)|)
/-- Definitional formula for `expWeight`. -/
theorem expWeight_def (a : ℝ) (l : ℤ) : expWeight a l = Real.exp (-a * |(l : ℝ)|) := by rfl
/-- Evaluation formula for `expWeight`. -/
@[simp] theorem expWeight_apply (a : ℝ) (l : ℤ) :
    expWeight a l = Real.exp (-a * |(l : ℝ)|) := by rfl
/-- Positivity of `expWeight a l` for all `a : ℝ` and `l : ℤ`. -/
theorem expWeight_pos (a : ℝ) (l : ℤ) : 0 < expWeight a l := Real.exp_pos _

/-- Summability of `expWeight a` on `ℤ` whenever `0 < a`. -/
theorem isSummablePosWeight_expWeight {a : ℝ} (ha : 0 < a) :
    IsSummablePosWeight (expWeight a) := by
  rw [isSummablePosWeight_def]
  have hnat : Summable fun n : ℕ ↦ Real.exp (-a * (n : ℝ)) := by
    simpa only [mul_comm (-a), Real.exp_nat_mul] using
      summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨expWeight_pos a, summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩⟩
  · simpa [expWeight_apply, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hnat
  · simpa [expWeight_apply, Int.cast_neg, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hnat

/-- Exponential scaling sequence `μ_γ(l) = e^{-γ l / 2}` in `ℂ`. -/
noncomputable def expMu (γ : ℝ) (l : ℤ) : ℂ := (Real.exp (-(γ / 2) * (l : ℝ)) : ℂ)
/-- Definitional formula for `expMu`. -/
theorem expMu_def (γ : ℝ) (l : ℤ) : expMu γ l = (Real.exp (-(γ / 2) * (l : ℝ)) : ℂ) := by rfl
/-- Evaluation formula for `expMu`. -/
@[simp] theorem expMu_apply (γ : ℝ) (l : ℤ) :
    expMu γ l = (Real.exp (-(γ / 2) * (l : ℝ)) : ℂ) := by rfl
/-- Normalization `expMu γ 0 = 1`. -/
theorem expMu_zero (γ : ℝ) : expMu γ 0 = 1 := by rw [expMu_apply]; simp
/-- Nonvanishing of `expMu γ l`. -/
theorem expMu_ne_zero (γ : ℝ) (l : ℤ) : expMu γ l ≠ 0 := by
  rw [expMu_apply]; exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)

/-- Successor ratio `expMu γ (l + 1) / expMu γ l = e^{-γ / 2}`. -/
theorem expMu_succ_div (γ : ℝ) (l : ℤ) :
    expMu γ (l + 1) / expMu γ l = (Real.exp (-(γ / 2)) : ℂ) := by
  rw [expMu_apply, expMu_apply, ← Complex.ofReal_div, ← Real.exp_sub]; congr 2; push_cast; ring

/-- General ratio `expMu γ j / expMu γ l = e^{-(γ / 2)(j - l)}`. -/
theorem expMu_div (γ : ℝ) (l j : ℤ) :
    expMu γ j / expMu γ l = (Real.exp (-(γ / 2) * ((j - l : ℤ) : ℝ)) : ℂ) := by
  rw [expMu_apply, expMu_apply, ← Complex.ofReal_div, ← Real.exp_sub]; congr 2; push_cast; ring

/-- Standard linear coefficient sequence `β(k) = k + 1/2` coerced to `ℂ`. -/
noncomputable def betaStdC (k : ℤ) : ℂ := ((betaStd k : ℝ) : ℂ)
/-- Definitional formula for `betaStdC`. -/
theorem betaStdC_def (k : ℤ) : betaStdC k = ((betaStd k : ℝ) : ℂ) := by rfl
/-- Evaluation formula for `betaStdC`. -/
@[simp] theorem betaStdC_apply (k : ℤ) : betaStdC k = ((betaStd k : ℝ) : ℂ) := by rfl
/-- Nonvanishing of `betaStdC k` for every `k : ℤ`. -/
theorem betaStdC_ne_zero (k : ℤ) : betaStdC k ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (betaStd_ne_zero k)

/-- Exponentially scaled coefficient `α(k) = e^{-γ / 2} β(k)`. -/
noncomputable def alphaExp (γ : ℝ) (k : ℤ) : ℂ := (Real.exp (-(γ / 2)) : ℂ) * betaStdC k
/-- Definitional formula for `alphaExp`. -/
theorem alphaExp_def (γ : ℝ) (k : ℤ) :
    alphaExp γ k = (Real.exp (-(γ / 2)) : ℂ) * betaStdC k := by rfl
/-- Evaluation formula for `alphaExp`. -/
@[simp] theorem alphaExp_apply (γ : ℝ) (k : ℤ) :
    alphaExp γ k = (Real.exp (-(γ / 2)) : ℂ) * betaStdC k := by rfl
/-- Relationship `α(k) = β(k) (μ_γ(k + 1) / μ_γ(k))`. -/
theorem alphaExp_eq_betaStdC_mul_expMu (γ : ℝ) (k : ℤ) :
    alphaExp γ k = betaStdC k * (expMu γ (k + 1) / expMu γ k) := by
  rw [alphaExp_apply, expMu_succ_div, mul_comm]

private theorem sqrt_expWeight (a : ℝ) (l : ℤ) :
    √(expWeight a l) = Real.exp (-(a / 2) * |(l : ℝ)|) := by
  rw [expWeight_apply]
  exact Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _) |>.mpr
    (by rw [← Real.exp_add]; congr 1; ring)

private theorem prod_ico_betaStd_nat_add (x : ℤ) (m : ℕ) :
    (∏ k ∈ Ico x (x + (m : ℤ)), betaStd k) = ∏ r ∈ range m, ((x : ℝ) + (r : ℝ) + 1 / 2) := by
  symm; refine prod_bij (fun r _ ↦ x + (r : ℤ))
    (fun _ hr ↦ mem_Ico.mpr (by have := mem_range.mp hr; omega)) (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨(k - x).toNat, mem_range.mpr (by have := mem_Ico.mp hk; omega),
      by have := mem_Ico.mp hk; omega⟩) (fun r _ ↦ by rw [betaStd_apply]; push_cast; ring)

/-- Exact identity relating `qKernelEntry` (on `ℓ²(ℤ)`) to `modeQKernel` conjugated by the
square roots of `expWeight a` and `expWeight b`. -/
theorem qKernelEntry_eq_modeQKernel (a b γ : ℝ) (n l j : ℤ) :
    (qKernelEntry a b γ n l j : ℂ) =
      (√(expWeight a l) : ℂ) * modeQKernel betaStdC (expMu γ) n l j *
        ((√(expWeight b j) : ℝ)⁻¹ : ℂ) := by
  by_cases hjl : j < l
  · rw [qKernelEntry_of_lt a b γ n hjl, modeQKernel_of_lt betaStdC (expMu γ) n hjl]; simp
  have hlj : l ≤ j := not_lt.mp hjl
  have hexp : Real.exp (-(γ / 2) * ((j - l : ℤ) : ℝ) - (a / 2) * |(l : ℝ)| +
      (b / 2) * |(j : ℝ)|) =
      √(expWeight a l) * Real.exp (-(γ / 2) * ((j - l : ℤ) : ℝ)) * (√(expWeight b j))⁻¹ := by
    rw [sqrt_expWeight, sqrt_expWeight, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rcases le_or_gt (0 : ℤ) n with hn | hn
  · lift n to ℕ using hn
    rw [qKernelEntry_natCast, qKernelPosEntry_of_le a b γ n hlj,
      modeQKernel_of_nonneg betaStdC (expMu γ) (Int.natCast_nonneg n) hlj, expMu_div,
      show j + (n : ℤ) + 1 = j + ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      ← prod_ico_betaStd_nat_add l n, ← prod_ico_betaStd_nat_add j (n + 1), hexp]
    simp only [betaStdC_apply, Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_inv]; ring
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
    rw [qKernelEntry_neg_succ a b γ m hlj, modeQKernel_of_neg betaStdC (expMu γ) (by omega) hlj,
      expMu_div, show j + (-(m : ℤ) - 1) + 1 = j - (m : ℤ) by ring,
      show l + (-(m : ℤ) - 1) = l - (m : ℤ) - 1 by ring, hexp]
    simp only [betaStdC_apply, Complex.ofReal_prod, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_inv]; ring

/-- Weighted square-summability of `modeQSeq betaStdC (expMu γ) n g` whenever `0 < a + γ` and
`g ∈ c₀₀(ℤ)`. -/
theorem summable_expWeight_modeQSeq {a γ : ℝ} (hγa : 0 < a + γ) (n : ℤ) {g : ℤ → ℂ}
    (hg : IsEventuallyZero g) :
    Summable fun l : ℤ ↦ expWeight a l * ‖modeQSeq betaStdC (expMu γ) n g l‖ ^ 2 := by
  rw [isEventuallyZero_def] at hg; obtain ⟨J₀, hJ₀⟩ := hg
  let s : Finset ℤ := Ico (-(J₀ : ℤ)) (J₀ : ℤ)
  have hcol (j : ℤ) : Summable fun l : ℤ ↦
      expWeight a l * ‖modeQKernel betaStdC (expMu γ) n l j‖ ^ 2 := by
    let b' : ℝ := min a γ - 1
    have hs := (summable_qKernelEntry_sq (a := a) (b := b') (γ := γ)
      (by linarith [min_le_left a γ]) (by linarith) (by linarith [min_le_right a γ]) n
      ).prod_symm.prod_factor j
    refine (hs.mul_left (expWeight b' j)).of_norm_bounded fun l ↦ ?_
    have hnorm : ‖(qKernelEntry a b' γ n l j : ℂ)‖ ^ 2 =
        expWeight a l * ‖modeQKernel betaStdC (expMu γ) n l j‖ ^ 2 * (expWeight b' j)⁻¹ := by
      rw [qKernelEntry_eq_modeQKernel a b' γ n l j, norm_mul, norm_mul, norm_inv,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
        Real.sq_sqrt (expWeight_pos a l).le, inv_pow, Real.sq_sqrt (expWeight_pos b' j).le]
    rw [Complex.norm_real, Real.norm_eq_abs, ← sq_abs, abs_abs, sq_abs] at hnorm
    change ‖expWeight a l * ‖modeQKernel betaStdC (expMu γ) n l j‖ ^ 2‖ ≤
      expWeight b' j * qKernelEntry a b' γ n l j ^ 2
    rw [Real.norm_of_nonneg (mul_nonneg (expWeight_pos a l).le (sq_nonneg _)), hnorm,
      mul_comm _ (expWeight b' j)⁻¹, ← mul_assoc, mul_inv_cancel₀ (expWeight_pos b' j).ne',
      one_mul]
  have hsum : Summable fun l : ℤ ↦ expWeight a l *
      ((s.card : ℝ) * ∑ j ∈ s, ‖g j‖ ^ 2 * ‖modeQKernel betaStdC (expMu γ) n l j‖ ^ 2) := by
    refine ((summable_sum (s := s) fun j _ ↦ (hcol j).mul_left (‖g j‖ ^ 2)).mul_left
      (s.card : ℝ)).congr fun l ↦ ?_
    rw [← mul_assoc (expWeight a l), mul_sum, mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  refine hsum.of_nonneg_of_le (fun l ↦ mul_nonneg (expWeight_pos a l).le (sq_nonneg _)) fun l ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (expWeight_pos a l).le
  rw [modeQSeq_eq_sum_symm betaStdC (expMu γ) n hJ₀ l]
  refine ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    sq_sum_le_card_mul_sum_sq).trans_eq ?_
  congr 1; exact sum_congr rfl fun j _ ↦ by rw [norm_mul, mul_pow, mul_comm]

/-- Action of `Q_n` from `c₀₀(ℤ) ⊆ ℓ²_{w_b}(ℤ)` into `ℓ²_{w_a}(ℤ)` when `0 < a + γ`. -/
noncomputable def modeQWeighted (a b γ : ℝ) (hγa : 0 < a + γ) (n : ℤ)
    (g : WeightedSeqSpace (expWeight b) (expWeight_pos b))
    (hg : g ∈ c00WeightedSubmodule (expWeight b) (expWeight_pos b)) :
    WeightedSeqSpace (expWeight a) (expWeight_pos a) :=
  WeightedSeqSpace.ofSummable (expWeight a) (expWeight_pos a)
    (modeQSeq betaStdC (expMu γ) n fun j ↦ g j)
    (summable_expWeight_modeQSeq hγa n ((mem_c00WeightedSubmodule_iff _ _ _).mp hg))
/-- Definitional formula for `modeQWeighted`. -/
theorem modeQWeighted_def (a b γ : ℝ) (hγa : 0 < a + γ) (n : ℤ)
    (g : WeightedSeqSpace (expWeight b) (expWeight_pos b))
    (hg : g ∈ c00WeightedSubmodule (expWeight b) (expWeight_pos b)) :
    modeQWeighted a b γ hγa n g hg =
      WeightedSeqSpace.ofSummable (expWeight a) (expWeight_pos a)
        (modeQSeq betaStdC (expMu γ) n fun j ↦ g j)
        (summable_expWeight_modeQSeq hγa n ((mem_c00WeightedSubmodule_iff _ _ _).mp hg)) := by rfl
/-- Coordinate evaluation of `modeQWeighted`. -/
@[simp] theorem modeQWeighted_apply (a b γ : ℝ) (hγa : 0 < a + γ) (n : ℤ)
    (g : WeightedSeqSpace (expWeight b) (expWeight_pos b))
    (hg : g ∈ c00WeightedSubmodule (expWeight b) (expWeight_pos b)) (l : ℤ) :
    modeQWeighted a b γ hγa n g hg l = modeQSeq betaStdC (expMu γ) n (fun j ↦ g j) l := by
  rw [modeQWeighted_def, WeightedSeqSpace.ofSummable_apply]

/-- Bounded operator `Q_n : ℓ²_{w_b}(ℤ) →L[ℂ] ℓ²_{w_a}(ℤ)` obtained by conjugating `qKernelOp`
with the canonical isometric equivalences `weightedSeqToL2Z`. -/
noncomputable def modeQOp (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n : ℤ) :
    WeightedSeqSpace (expWeight b) (expWeight_pos b) →L[ℂ]
      WeightedSeqSpace (expWeight a) (expWeight_pos a) :=
  (weightedSeqToL2Z (expWeight a)
    (expWeight_pos a)).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
  qKernelOp a b γ hγ hab hb n ∘L
  (weightedSeqToL2Z (expWeight b)
    (expWeight_pos b)).toContinuousLinearEquiv.toContinuousLinearMap
/-- Definitional formula for `modeQOp`. -/
theorem modeQOp_def (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n : ℤ) :
    modeQOp a b γ hγ hab hb n =
      (weightedSeqToL2Z (expWeight a)
        (expWeight_pos a)).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
      qKernelOp a b γ hγ hab hb n ∘L
      (weightedSeqToL2Z (expWeight b)
        (expWeight_pos b)).toContinuousLinearEquiv.toContinuousLinearMap := by rfl

/-- Every mode operator `modeQOp a b γ hγ hab hb n` is compact. -/
theorem isCompactOperator_modeQOp (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n : ℤ) :
    IsCompactOperator (modeQOp a b γ hγ hab hb n) := by
  rw [modeQOp_def]
  exact ((isCompactOperator_qKernelOp a b γ hγ hab hb n).comp_clm
    ((weightedSeqToL2Z (expWeight b)
      (expWeight_pos b)).toContinuousLinearEquiv.toContinuousLinearMap)).clm_comp
    ((weightedSeqToL2Z (expWeight a)
      (expWeight_pos a)).symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Operator norm of `modeQOp a b γ hγ hab hb n` equals `‖qKernelOp a b γ hγ hab hb n‖`. -/
theorem norm_modeQOp_eq (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n : ℤ) :
    ‖modeQOp a b γ hγ hab hb n‖ = ‖qKernelOp a b γ hγ hab hb n‖ := by
  let Ua := weightedSeqToL2Z (expWeight a) (expWeight_pos a)
  let Ub := weightedSeqToL2Z (expWeight b) (expWeight_pos b)
  let T := qKernelOp a b γ hγ hab hb n
  refine le_antisymm
    (opNorm_le_bound _ (norm_nonneg _) fun g ↦ by
      change ‖Ua.symm (T (Ub g))‖ ≤ ‖T‖ * ‖g‖
      rw [Ua.symm.norm_map, ← Ub.norm_map g]; exact T.le_opNorm (Ub g))
    (opNorm_le_bound _ (norm_nonneg _) fun ψ ↦ by
      rw [← Ua.symm.norm_map (T ψ), ← Ub.symm.norm_map ψ]
      have hcomp : Ua.symm (T ψ) = modeQOp a b γ hγ hab hb n (Ub.symm ψ) := by
        simp [modeQOp_def, Ua, Ub, T]
      rw [hcomp]; exact (modeQOp a b γ hγ hab hb n).le_opNorm (Ub.symm ψ))

/-- Coordinate evaluation of `modeQOp` agrees with `modeQSeq` on all of `ℓ²_{w_b}(ℤ)`. -/
theorem modeQOp_apply (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n : ℤ)
    (g : WeightedSeqSpace (expWeight b) (expWeight_pos b)) (l : ℤ) :
    modeQOp a b γ hγ hab hb n g l = modeQSeq betaStdC (expMu γ) n (fun j ↦ g j) l := by
  let Ua := weightedSeqToL2Z (expWeight a) (expWeight_pos a)
  let Ub := weightedSeqToL2Z (expWeight b) (expWeight_pos b)
  let T := qKernelOp a b γ hγ hab hb n; let ψ : L2Z := Ub g
  let φ : L2Z →L[ℂ] ℂ := ((√(expWeight a l) : ℝ)⁻¹ : ℂ) • ((innerSL ℂ (basisE l)).comp T)
  have hsum_ψ : HasSum (fun j : ℤ ↦ hilbertBasisL2Z.repr ψ j • basisE j) ψ := by
    simpa [hilbertBasisL2Z_apply] using hilbertBasisL2Z.hasSum_repr ψ
  have hφ_ψ : φ ψ = modeQOp a b γ hγ hab hb n g l := by
    change ((√(expWeight a l) : ℝ)⁻¹ : ℂ) * ⟪basisE l, T ψ⟫_ℂ = Ua.symm (T ψ) l
    rw [weightedSeqToL2Z_symm_apply, basisE_def, lp.inner_single_left, RCLike.inner_apply,
      map_one, mul_one]
  have hterm (j : ℤ) : φ (hilbertBasisL2Z.repr ψ j • basisE j) =
      modeQKernel betaStdC (expMu γ) n l j * g j := by
    have hinner : φ (basisE j) =
        ((√(expWeight a l) : ℝ)⁻¹ : ℂ) * (qKernelEntry a b γ n l j : ℂ) := by
      change ((√(expWeight a l) : ℝ)⁻¹ : ℂ) * ⟪basisE l, T (basisE j)⟫_ℂ = _
      rw [inner_basisE_qKernelOp a b γ hγ hab hb n l j]
    rw [map_smul, smul_eq_mul, hinner, hilbertBasisL2Z.repr_apply_apply, hilbertBasisL2Z_apply,
      basisE_def, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one,
      weightedSeqToL2Z_apply (expWeight b) (expWeight_pos b) g j,
      qKernelEntry_eq_modeQKernel a b γ n l j]
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (expWeight_pos a l)).ne',
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (expWeight_pos b j)).ne']
  rw [← hφ_ψ, modeQSeq_apply, ((hsum_ψ.mapL φ).congr_fun fun j ↦ (hterm j).symm).tsum_eq]

/-- On `c₀₀(ℤ)`, `modeQOp` coincides with `modeQWeighted`. -/
theorem modeQOp_apply_c00 (a b γ : ℝ) (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n : ℤ)
    (g : WeightedSeqSpace (expWeight b) (expWeight_pos b))
    (hg : g ∈ c00WeightedSubmodule (expWeight b) (expWeight_pos b)) :
    modeQOp a b γ hγ hab hb n g = modeQWeighted a b γ (by linarith) n g hg := by
  ext l; rw [modeQOp_apply, modeQWeighted_apply]

end ExponentialWeights

section DomainClosure

private noncomputable def weightedCoordCLM (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (l : ℤ) :
    WeightedSeqSpace w hw →L[ℂ] ℂ :=
  ({ toFun := fun u : WeightedSeqSpace w hw ↦ u l,
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      WeightedSeqSpace w hw →ₗ[ℂ] ℂ).mkContinuous (√(w l))⁻¹ fun u ↦ by
    change ‖u l‖ ≤ (√(w l))⁻¹ * ‖u‖
    rw [inv_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr (hw l)), mul_comm]
    exact WeightedSeqSpace.norm_mul_apply_le_norm u l

private theorem weightedCoordCLM_apply (w : ℤ → ℝ) (hw : ∀ l : ℤ, 0 < w l) (l : ℤ)
    (u : WeightedSeqSpace w hw) : weightedCoordCLM w hw l u = u l := rfl

private noncomputable def modeDDiffResidualCLM (a b γ : ℝ) (n l : ℤ) :
    WeightedSeqSpace (expWeight a) (expWeight_pos a) ×
      WeightedSeqSpace (expWeight b) (expWeight_pos b) →L[ℂ] ℂ :=
  (weightedCoordCLM (expWeight b) (expWeight_pos b) l).comp (snd ℂ _ _) -
    (betaStdC (l + n) • (weightedCoordCLM (expWeight a) (expWeight_pos a) l).comp (fst ℂ _ _) -
      (betaStdC l * (expMu γ (l + 1) / expMu γ l)) •
        (weightedCoordCLM (expWeight a) (expWeight_pos a) (l + 1)).comp (fst ℂ _ _))

private theorem modeDDiffResidualCLM_apply (a b γ : ℝ) (n l : ℤ)
    (p : WeightedSeqSpace (expWeight a) (expWeight_pos a) ×
      WeightedSeqSpace (expWeight b) (expWeight_pos b)) :
    modeDDiffResidualCLM a b γ n l p =
      p.2 l - modeDDiff betaStdC (expMu γ) n (fun k ↦ p.1 k) l := by
  simp [modeDDiffResidualCLM, weightedCoordCLM_apply, modeDDiff_apply, mul_assoc]

/-- Any partial linear operator `D₀ : ℓ²_{w_a} →ₗ.[ℂ] ℓ²_{w_b}` given coordinatewise by
`modeDDiff betaStdC (expMu γ) n` is closable. -/
theorem isClosable_of_modeDDiff {a b γ : ℝ} {n : ℤ}
    {D₀ : WeightedSeqSpace (expWeight a) (expWeight_pos a) →ₗ.[ℂ]
      WeightedSeqSpace (expWeight b) (expWeight_pos b)}
    (happly : ∀ (h : D₀.domain) (l : ℤ),
      D₀ h l = modeDDiff betaStdC (expMu γ) n
        (fun k ↦ (h : WeightedSeqSpace (expWeight a) (expWeight_pos a)) k) l) :
    D₀.IsClosable := by
  have hclosed_ker (l : ℤ) :
      (D₀.graph.topologicalClosure : Set _) ⊆ (modeDDiffResidualCLM a b γ n l) ⁻¹' {0} := by
    rw [Submodule.topologicalClosure_coe]
    refine (isClosed_singleton.preimage (modeDDiffResidualCLM a b γ n l).continuous
      ).closure_subset_iff.mpr fun p hp ↦ ?_
    obtain ⟨u, hu1, hu2⟩ := (D₀.mem_graph_iff).mp hp
    rw [Set.mem_preimage, Set.mem_singleton_iff, modeDDiffResidualCLM_apply, ← hu2, ← hu1]
    exact sub_eq_zero.mpr (happly u l)
  have hsingle : ∀ p ∈ D₀.graph.topologicalClosure, p.1 = 0 → p.2 = 0 := fun p hp hp0 ↦ by
    ext l; have h0 := hclosed_ker l hp
    rw [Set.mem_preimage, Set.mem_singleton_iff, modeDDiffResidualCLM_apply, hp0] at h0
    have hm0 : modeDDiff betaStdC (expMu γ) n (fun _ ↦ 0) l = 0 := by simp [modeDDiff_apply]
    simpa [WeightedSeqSpace.zero_apply, hm0] using h0
  exact ⟨D₀.graph.topologicalClosure.toLinearPMap,
    (Submodule.toLinearPMap_graph_eq D₀.graph.topologicalClosure hsingle).symm⟩

private theorem bound_modeQKernel_neg_nat (γ : ℝ) (n j : ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, -(M : ℤ) ≤ j →
      ‖alphaExp γ (-(M : ℤ) - 1)‖ * ‖modeQKernel betaStdC (expMu γ) n (-(M : ℤ)) j‖ ≤
        C * ((M : ℝ) + 1) ^ (n.natAbs + 1) * Real.exp (-(γ / 2) * (M : ℝ)) := by
  have hbeta_lb (k : ℤ) : (1 / 2 : ℝ) ≤ ‖betaStdC k‖ := by
    rw [betaStdC_apply, Complex.norm_real, Real.norm_eq_abs, betaStd_apply]
    calc (1 / 2 : ℝ) = |(2 : ℝ)|⁻¹ * 1 := by norm_num
      _ ≤ |(2 : ℝ)|⁻¹ * |(2 : ℝ) * (k : ℝ) + 1| := by
          gcongr
          exact_mod_cast (by cases abs_cases (2 * k + 1) <;> omega : (1 : ℤ) ≤ |2 * k + 1|)
      _ = |((k : ℝ) + 1 / 2)| := by rw [← abs_inv, ← abs_mul]; congr 1; ring
  have halpha (M : ℕ) :
      ‖alphaExp γ (-(M : ℤ) - 1)‖ ≤ Real.exp (-(γ / 2)) * ((M : ℝ) + 1) := by
    rw [alphaExp_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      betaStdC_apply, Complex.norm_real, Real.norm_eq_abs, betaStd_apply]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩)
      (Real.exp_pos _).le
  rcases le_or_gt (0 : ℤ) n with hn | hn
  · lift n to ℕ using hn
    let D : ℝ := ‖∏ k ∈ Ico j (j + (n : ℤ) + 1), betaStdC k‖
    have hD : 0 < D := norm_pos_iff.mpr (prod_ico_ne_zero betaStdC_ne_zero j (j + (n : ℤ) + 1))
    let C : ℝ := Real.exp (-(γ / 2)) * ((n : ℝ) + 1) ^ n / D * Real.exp (-(γ / 2) * (j : ℝ))
    refine ⟨C, by positivity, fun M hMj ↦ ?_⟩
    rw [modeQKernel_of_nonneg betaStdC (expMu γ) (Int.natCast_nonneg n) hMj, expMu_div, norm_mul,
      norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show (j - -(M : ℤ) : ℤ) = j + (M : ℤ) by ring,
      show -(γ / 2) * ((j + (M : ℤ) : ℤ) : ℝ) = -(γ / 2) * (j : ℝ) + -(γ / 2) * (M : ℝ) by
        push_cast; ring, Real.exp_add]
    have hnum : ‖∏ k ∈ Ico (-(M : ℤ)) (-(M : ℤ) + (n : ℤ)), betaStdC k‖ ≤
        (((n : ℝ) + 1) * ((M : ℝ) + 1)) ^ n := by
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k hk ↦ ?_).trans_eq (by
        rw [prod_const, show (Ico (-(M : ℤ)) (-(M : ℤ) + (n : ℤ))).card = n by simp])
      have hk1 : -(M : ℝ) ≤ k := by exact_mod_cast (mem_Ico.mp hk).1
      have hk2 : (k : ℝ) ≤ -(M : ℝ) + n := by exact_mod_cast (mem_Ico.mp hk).2.le
      rw [betaStdC_apply, Complex.norm_real, Real.norm_eq_abs, betaStd_apply]
      exact (abs_le.mpr ⟨by linarith, by linarith⟩ :
        |((k : ℝ) + 1 / 2)| ≤ (M : ℝ) + (n : ℝ) + 1).trans
        (by nlinarith [Nat.cast_nonneg (α := ℝ) M, Nat.cast_nonneg (α := ℝ) n])
    calc ‖alphaExp γ (-(M : ℤ) - 1)‖ *
          ((‖∏ k ∈ Ico (-(M : ℤ)) (-(M : ℤ) + (n : ℤ)), betaStdC k‖ / D) *
            (Real.exp (-(γ / 2) * (j : ℝ)) * Real.exp (-(γ / 2) * (M : ℝ))))
        ≤ (Real.exp (-(γ / 2)) * ((M : ℝ) + 1)) * ((((n : ℝ) + 1) * ((M : ℝ) + 1)) ^ n / D *
            (Real.exp (-(γ / 2) * (j : ℝ)) * Real.exp (-(γ / 2) * (M : ℝ)))) :=
          mul_le_mul (halpha M) (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hnum hD.le) (by positivity))
            (by positivity) (by positivity)
      _ = C * ((M : ℝ) + 1) ^ ((n : ℤ).natAbs + 1) * Real.exp (-(γ / 2) * (M : ℝ)) := by
          dsimp [C]; rw [pow_succ', mul_pow]; ring
  · let N : ℝ := ‖∏ k ∈ Ico (j + n + 1) j, betaStdC k‖
    let C : ℝ := Real.exp (-(γ / 2)) * (N * 2 ^ n.natAbs) * Real.exp (-(γ / 2) * (j : ℝ))
    refine ⟨C, by positivity, fun M hMj ↦ ?_⟩
    rw [modeQKernel_of_neg betaStdC (expMu γ) hn hMj, expMu_div, norm_mul, norm_div,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show (j - -(M : ℤ) : ℤ) = j + (M : ℤ) by ring,
      show -(γ / 2) * ((j + (M : ℤ) : ℤ) : ℝ) = -(γ / 2) * (j : ℝ) + -(γ / 2) * (M : ℝ) by
        push_cast; ring, Real.exp_add]
    have hden : (1 / 2 : ℝ) ^ n.natAbs ≤
        ‖∏ k ∈ Ico (-(M : ℤ) + n) (-(M : ℤ)), betaStdC k‖ := by
      rw [norm_prod]
      refine Eq.trans_le ?_ (Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun k _ ↦ hbeta_lb k)
      rw [prod_const, show (Ico (-(M : ℤ) + n) (-(M : ℤ))).card = n.natAbs by simp; omega]
    have hdiv : N / ‖∏ k ∈ Ico (-(M : ℤ) + n) (-(M : ℤ)), betaStdC k‖ ≤ N * 2 ^ n.natAbs := by
      rw [div_le_iff₀ (norm_pos_iff.mpr (prod_ico_ne_zero betaStdC_ne_zero _ _))]
      calc N = (N * 2 ^ n.natAbs) * (1 / 2 : ℝ) ^ n.natAbs := by
            rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ _ := by gcongr
    calc ‖alphaExp γ (-(M : ℤ) - 1)‖ *
          ((N / ‖∏ k ∈ Ico (-(M : ℤ) + n) (-(M : ℤ)), betaStdC k‖) *
            (Real.exp (-(γ / 2) * (j : ℝ)) * Real.exp (-(γ / 2) * (M : ℝ))))
        ≤ (Real.exp (-(γ / 2)) * ((M : ℝ) + 1)) * ((N * 2 ^ n.natAbs) *
            (Real.exp (-(γ / 2) * (j : ℝ)) * Real.exp (-(γ / 2) * (M : ℝ)))) :=
          mul_le_mul (halpha M) (mul_le_mul_of_nonneg_right hdiv (by positivity))
            (by positivity) (by positivity)
      _ = C * (((M : ℝ) + 1) * 1) * Real.exp (-(γ / 2) * (M : ℝ)) := by dsimp [C]; ring
      _ ≤ C * (((M : ℝ) + 1) * ((M : ℝ) + 1) ^ n.natAbs) * Real.exp (-(γ / 2) * (M : ℝ)) := by
          gcongr; exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) M])
      _ = C * ((M : ℝ) + 1) ^ (n.natAbs + 1) * Real.exp (-(γ / 2) * (M : ℝ)) := by rw [pow_succ']

private theorem tendsto_left_boundary_c00 {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (n : ℤ) (g : WeightedSeqSpace (expWeight b) (expWeight_pos b))
    (hg : g ∈ c00WeightedSubmodule (expWeight b) (expWeight_pos b)) :
    Tendsto (fun M : ℕ ↦ √(expWeight b (-(M : ℤ) - 1)) *
      ‖-alphaExp γ (-(M : ℤ) - 1) * modeQOp a b γ hγ hab hb n g (-(M : ℤ))‖) atTop (𝓝 0) := by
  have hge := (mem_c00WeightedSubmodule_iff _ _ _).mp hg
  rw [isEventuallyZero_def] at hge; obtain ⟨J₀, hJ₀⟩ := hge
  let s : Finset ℤ := Ico (-(J₀ : ℤ)) (J₀ : ℤ)
  choose C _ hC using fun j : ℤ ↦ bound_modeQKernel_neg_nat γ n j
  let Ctot : ℝ := ∑ j ∈ s, C j * ‖g j‖; let r : ℝ := Real.exp (-((b + γ) / 2))
  have ht_pow : Tendsto (fun M : ℕ ↦
      (Ctot * r⁻¹) * (((M + 1 : ℕ) : ℝ) ^ (n.natAbs + 1) * r ^ (M + 1))) atTop (𝓝 0) := by
    have hr_norm : ‖r‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith
    simpa using tendsto_const_nhds.mul
      ((summable_pow_mul_geometric_of_norm_lt_one (n.natAbs + 1) hr_norm).tendsto_atTop_zero.comp
        (tendsto_add_atTop_nat 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_pow
    (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (eventually_atTop.mpr ⟨J₀, fun M hMJ ↦ ?_⟩)
  have hsqrt : √(expWeight b (-(M : ℤ) - 1)) ≤ Real.exp (-(b / 2) * (M : ℝ)) := by
    rw [sqrt_expWeight, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
    have hpos : (M : ℝ) ≤ |-(M : ℝ) - 1| := by
      rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) M])]; linarith
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hmul : ‖-alphaExp γ (-(M : ℤ) - 1) * modeQOp a b γ hγ hab hb n g (-(M : ℤ))‖ ≤
      Ctot * ((M : ℝ) + 1) ^ (n.natAbs + 1) * Real.exp (-(γ / 2) * (M : ℝ)) := by
    rw [norm_mul, norm_neg, modeQOp_apply, modeQSeq_eq_sum_symm betaStdC (expMu γ) n hJ₀]
    calc ‖alphaExp γ (-(M : ℤ) - 1)‖ *
          ‖∑ j ∈ s, modeQKernel betaStdC (expMu γ) n (-(M : ℤ)) j * g j‖
        ≤ ‖alphaExp γ (-(M : ℤ) - 1)‖ *
            ∑ j ∈ s, ‖modeQKernel betaStdC (expMu γ) n (-(M : ℤ)) j * g j‖ := by
          gcongr; exact norm_sum_le _ _
      _ = ∑ j ∈ s, (‖alphaExp γ (-(M : ℤ) - 1)‖ *
            ‖modeQKernel betaStdC (expMu γ) n (-(M : ℤ)) j‖) * ‖g j‖ := by
          rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by rw [norm_mul]; ring
      _ ≤ ∑ j ∈ s, (C j * ((M : ℝ) + 1) ^ (n.natAbs + 1) *
            Real.exp (-(γ / 2) * (M : ℝ))) * ‖g j‖ :=
          sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
            (hC j M (by have := (mem_Ico.mp hj).1; omega)) (norm_nonneg _)
      _ = _ := by dsimp [Ctot]; rw [sum_mul, sum_mul]; exact sum_congr rfl fun j _ ↦ by ring
  calc √(expWeight b (-(M : ℤ) - 1)) *
        ‖-alphaExp γ (-(M : ℤ) - 1) * modeQOp a b γ hγ hab hb n g (-(M : ℤ))‖
      ≤ Real.exp (-(b / 2) * (M : ℝ)) *
          (Ctot * ((M : ℝ) + 1) ^ (n.natAbs + 1) * Real.exp (-(γ / 2) * (M : ℝ))) :=
        mul_le_mul hsqrt hmul (norm_nonneg _) (Real.exp_pos _).le
    _ = (Ctot * r⁻¹) * (((M + 1 : ℕ) : ℝ) ^ (n.natAbs + 1) * r ^ (M + 1)) := by
        have hpow : r ^ (M + 1) =
            r * (Real.exp (-(b / 2) * (M : ℝ)) * Real.exp (-(γ / 2) * (M : ℝ))) := by
          dsimp [r]; rw [pow_succ', ← Real.exp_nat_mul]; simp_rw [← Real.exp_add]; congr 1; ring
        rw [hpow]; dsimp [r]; push_cast; field_simp [(Real.exp_pos _).ne']

/-- Graph-closure membership on `c₀₀(ℤ)`: for `0 < b < a < γ` and `g ∈ c₀₀(ℤ)`,
`(modeQOp ... n g, g)` lies in `D₀.closure.graph`. -/
theorem modeQOp_mem_closure_graph_of_c00 {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b)
    (n : ℤ) (D₀ : WeightedSeqSpace (expWeight a) (expWeight_pos a) →ₗ.[ℂ]
      WeightedSeqSpace (expWeight b) (expWeight_pos b))
    (hdom : D₀.domain = c00WeightedSubmodule (expWeight a) (expWeight_pos a))
    (happly : ∀ (h : D₀.domain) (l : ℤ),
      D₀ h l = modeDDiff betaStdC (expMu γ) n
        (fun k ↦ (h : WeightedSeqSpace (expWeight a) (expWeight_pos a)) k) l)
    (g : WeightedSeqSpace (expWeight b) (expWeight_pos b))
    (hg : g ∈ c00WeightedSubmodule (expWeight b) (expWeight_pos b)) :
    (modeQOp a b γ hγ hab hb n g, g) ∈ D₀.closure.graph := by
  let h := modeQOp a b γ hγ hab hb n g
  have hge := (mem_c00WeightedSubmodule_iff _ _ _).mp hg
  have hge' := hge; rw [isEventuallyZero_def] at hge'; obtain ⟨J₀, hJ₀⟩ := hge'
  let hTrunc : ℕ → WeightedSeqSpace (expWeight a) (expWeight_pos a) := fun M ↦
    WeightedSeqSpace.ofSummable (expWeight a) (expWeight_pos a)
      (fun l ↦ if -(M : ℤ) ≤ l then h l else 0)
      (summable_of_ne_finset_zero (s := Ico (-(M : ℤ)) (J₀ : ℤ)) fun l hl ↦ by
        rw [mem_Ico, not_and_or, not_le, not_lt] at hl
        rcases hl with hlt | hge_J
        · simp [not_le.mpr hlt]
        · split_ifs
          · dsimp [h]; rw [modeQOp_apply, modeQSeq_zero_of_lt betaStdC (expMu γ) n hJ₀ hge_J]
            simp
          · simp)
  have hTrunc_apply (M : ℕ) (l : ℤ) : hTrunc M l = if -(M : ℤ) ≤ l then h l else 0 :=
    WeightedSeqSpace.ofSummable_apply _ _ _ _ l
  have hTrunc_mem (M : ℕ) : hTrunc M ∈ D₀.domain := by
    rw [hdom, mem_c00WeightedSubmodule_iff, isEventuallyZero_def]
    refine ⟨max J₀ (M + 1), fun l hl ↦ ?_⟩
    rw [hTrunc_apply]; split_ifs with hM
    · rw [modeQOp_apply]
      exact modeQSeq_zero_of_lt betaStdC (expMu γ) n hJ₀ (by cases abs_cases l <;> omega)
    · rfl
  have hTrunc_tendsto : Tendsto hTrunc atTop (𝓝 h) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun M : ℕ ↦ ‖hTrunc M - h‖ ^ 2) atTop (𝓝 0) := by
      simp_rw [WeightedSeqSpace.norm_sq_eq_tsum]
      refine (tendsto_tsum_of_dominated_convergence (WeightedSeqSpace.hasSum_norm_sq h).summable
        (g := fun _ : ℤ ↦ (0 : ℝ)) (fun l ↦ ?_) (Eventually.of_forall fun M l ↦ ?_)).trans
        (by simp)
      · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨l.natAbs + 1, fun M hM ↦ ?_⟩)
        dsimp only; rw [WeightedSeqSpace.sub_apply, hTrunc_apply,
          ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega : -(M : ℤ) ≤ l) hnot,
          sub_self, norm_zero]; ring
      · rw [Real.norm_of_nonneg (mul_nonneg (expWeight_pos a l).le (sq_nonneg _))]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
          (expWeight_pos a l).le
        rw [WeightedSeqSpace.sub_apply, hTrunc_apply]; split_ifs <;> simp
    simpa [Real.sqrt_zero] using Tendsto.congr (fun M ↦ Real.sqrt_sq (norm_nonneg _)) hsq.sqrt
  have hD_eq (M : ℕ) (hM : J₀ ≤ M) : D₀ ⟨hTrunc M, hTrunc_mem M⟩ - g =
      WeightedSeqSpace.single (expWeight b) (expWeight_pos b) (-(M : ℤ) - 1)
        (-alphaExp γ (-(M : ℤ) - 1) * h (-(M : ℤ))) := by
    ext l
    rw [WeightedSeqSpace.sub_apply, happly ⟨hTrunc M, hTrunc_mem M⟩ l,
      WeightedSeqSpace.single_apply, modeDDiff_apply]
    dsimp only; simp_rw [hTrunc_apply]
    rcases lt_trichotomy l (-(M : ℤ) - 1) with hlt | rfl | hgt
    · split_ifs <;> try omega
      rw [hJ₀ l (by cases abs_cases l <;> omega)]; ring
    · split_ifs <;> try omega
      rw [expMu_succ_div, show -(M : ℤ) - 1 + 1 = -(M : ℤ) by ring,
        hJ₀ _ (by cases abs_cases (-(M : ℤ) - 1) <;> omega), alphaExp_apply]; ring
    · split_ifs <;> try omega
      rw [← modeDDiff_apply betaStdC (expMu γ) n (fun k ↦ h k) l,
        show modeDDiff betaStdC (expMu γ) n (fun k ↦ h k) l = g l by
          dsimp only [h]; simp_rw [modeQOp_apply]
          exact modeDDiff_modeQSeq betaStdC_ne_zero (expMu_ne_zero γ) n hge l, sub_self]
  have hD_tendsto : Tendsto (fun M : ℕ ↦ D₀ ⟨hTrunc M, hTrunc_mem M⟩) atTop (𝓝 g) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact (tendsto_left_boundary_c00 hγ hab hb n g hg).congr'
      (eventually_atTop.mpr ⟨J₀, fun M hM ↦ by
        dsimp only; rw [hD_eq M hM, WeightedSeqSpace.norm_single]⟩)
  rw [← (isClosable_of_modeDDiff happly).graph_closure_eq_closure_graph]
  change (h, g) ∈ (D₀.graph.topologicalClosure : Set _)
  rw [Submodule.topologicalClosure_coe]
  exact mem_closure_of_tendsto (hTrunc_tendsto.prodMk_nhds hD_tendsto)
    (Eventually.of_forall fun M ↦ D₀.mem_graph ⟨hTrunc M, hTrunc_mem M⟩)

/-- Membership of `modeQOp ... n g` in `D₀.closure.domain` for `g ∈ c₀₀(ℤ)`. -/
theorem modeQOp_mem_closure_of_c00 {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n : ℤ)
    (D₀ : WeightedSeqSpace (expWeight a) (expWeight_pos a) →ₗ.[ℂ]
      WeightedSeqSpace (expWeight b) (expWeight_pos b))
    (hdom : D₀.domain = c00WeightedSubmodule (expWeight a) (expWeight_pos a))
    (happly : ∀ (h : D₀.domain) (l : ℤ),
      D₀ h l = modeDDiff betaStdC (expMu γ) n
        (fun k ↦ (h : WeightedSeqSpace (expWeight a) (expWeight_pos a)) k) l)
    (g : WeightedSeqSpace (expWeight b) (expWeight_pos b))
    (hg : g ∈ c00WeightedSubmodule (expWeight b) (expWeight_pos b)) :
    modeQOp a b γ hγ hab hb n g ∈ D₀.closure.domain :=
  D₀.closure.mem_domain_of_mem_graph
    (modeQOp_mem_closure_graph_of_c00 hγ hab hb n D₀ hdom happly g hg)

/-- Graph-closure membership on `ℓ²_{w_b}(ℤ)`: `(modeQOp ... n g, g) ∈ D₀.closure.graph`. -/
theorem modeQOp_mem_closure_graph {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n : ℤ)
    (D₀ : WeightedSeqSpace (expWeight a) (expWeight_pos a) →ₗ.[ℂ]
      WeightedSeqSpace (expWeight b) (expWeight_pos b))
    (hdom : D₀.domain = c00WeightedSubmodule (expWeight a) (expWeight_pos a))
    (happly : ∀ (h : D₀.domain) (l : ℤ),
      D₀ h l = modeDDiff betaStdC (expMu γ) n
        (fun k ↦ (h : WeightedSeqSpace (expWeight a) (expWeight_pos a)) k) l)
    (g : WeightedSeqSpace (expWeight b) (expWeight_pos b)) :
    (modeQOp a b γ hγ hab hb n g, g) ∈ D₀.closure.graph := by
  have huniv : Set.univ ⊆ (fun x ↦ (modeQOp a b γ hγ hab hb n x, x)) ⁻¹'
      (D₀.closure.graph : Set _) := by
    rw [← (dense_c00WeightedSubmodule (expWeight b) (expWeight_pos b)).closure_eq]
    exact closure_minimal (fun x hx ↦
        modeQOp_mem_closure_graph_of_c00 hγ hab hb n D₀ hdom happly x hx)
      ((isClosable_of_modeDDiff happly).closure_isClosed.preimage
        ((modeQOp a b γ hγ hab hb n).continuous.prodMk continuous_id))
  exact huniv (Set.mem_univ g)

/-- For every `g : ℓ²_{w_b}(ℤ)`, `modeQOp a b γ hγ hab hb n g` belongs to `D₀.closure.domain`. -/
theorem modeQOp_mem_closure {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n : ℤ)
    (D₀ : WeightedSeqSpace (expWeight a) (expWeight_pos a) →ₗ.[ℂ]
      WeightedSeqSpace (expWeight b) (expWeight_pos b))
    (hdom : D₀.domain = c00WeightedSubmodule (expWeight a) (expWeight_pos a))
    (happly : ∀ (h : D₀.domain) (l : ℤ),
      D₀ h l = modeDDiff betaStdC (expMu γ) n
        (fun k ↦ (h : WeightedSeqSpace (expWeight a) (expWeight_pos a)) k) l)
    (g : WeightedSeqSpace (expWeight b) (expWeight_pos b)) :
    modeQOp a b γ hγ hab hb n g ∈ D₀.closure.domain :=
  D₀.closure.mem_domain_of_mem_graph (modeQOp_mem_closure_graph hγ hab hb n D₀ hdom happly g)

/-- Right-inverse property on `D₀.closure`: `D₀.closure ⟨modeQOp ... n g, hmem⟩ = g` for all
`g : ℓ²_{w_b}(ℤ)`. -/
theorem modeQOp_closure_right_inv {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n : ℤ)
    (D₀ : WeightedSeqSpace (expWeight a) (expWeight_pos a) →ₗ.[ℂ]
      WeightedSeqSpace (expWeight b) (expWeight_pos b))
    (hdom : D₀.domain = c00WeightedSubmodule (expWeight a) (expWeight_pos a))
    (happly : ∀ (h : D₀.domain) (l : ℤ),
      D₀ h l = modeDDiff betaStdC (expMu γ) n
        (fun k ↦ (h : WeightedSeqSpace (expWeight a) (expWeight_pos a)) k) l)
    (g : WeightedSeqSpace (expWeight b) (expWeight_pos b))
    (hmem : modeQOp a b γ hγ hab hb n g ∈ D₀.closure.domain :=
      modeQOp_mem_closure hγ hab hb n D₀ hdom happly g) :
    D₀.closure ⟨modeQOp a b γ hγ hab hb n g, hmem⟩ = g :=
  ((D₀.closure.image_iff hmem).mpr (modeQOp_mem_closure_graph hγ hab hb n D₀ hdom happly g)).symm

/-- Left-inverse property on `D₀.closure`: `modeQOp ... n (D₀.closure f) = f` for all
`f ∈ D₀.closure.domain`. -/
theorem modeQOp_closure_left_inv {a b γ : ℝ} (hγ : a < γ) (hab : b < a) (hb : 0 < b) (n : ℤ)
    (D₀ : WeightedSeqSpace (expWeight a) (expWeight_pos a) →ₗ.[ℂ]
      WeightedSeqSpace (expWeight b) (expWeight_pos b))
    (hdom : D₀.domain = c00WeightedSubmodule (expWeight a) (expWeight_pos a))
    (happly : ∀ (h : D₀.domain) (l : ℤ),
      D₀ h l = modeDDiff betaStdC (expMu γ) n
        (fun k ↦ (h : WeightedSeqSpace (expWeight a) (expWeight_pos a)) k) l)
    (f : D₀.closure.domain) :
    modeQOp a b γ hγ hab hb n (D₀.closure f) =
      (f : WeightedSeqSpace (expWeight a) (expWeight_pos a)) := by
  let Ψ := fun p : WeightedSeqSpace (expWeight a) (expWeight_pos a) ×
      WeightedSeqSpace (expWeight b) (expWeight_pos b) ↦ modeQOp a b γ hγ hab hb n p.2 - p.1
  have hsub : (D₀.graph : Set _) ⊆ Ψ ⁻¹' {0} := fun p hp ↦ by
    obtain ⟨u, hu1, hu2⟩ := (D₀.mem_graph_iff).mp hp
    rw [Set.mem_preimage, Set.mem_singleton_iff]; dsimp [Ψ]; rw [sub_eq_zero, ← hu2, ← hu1]
    ext l; rw [modeQOp_apply]; simp_rw [fun k ↦ happly u k]
    exact modeQSeq_modeDDiff betaStdC_ne_zero (expMu_ne_zero γ) n
      ((mem_c00WeightedSubmodule_iff _ _ _).mp (hdom ▸ u.2)) l
  have hclos : (D₀.closure.graph : Set _) ⊆ Ψ ⁻¹' {0} := by
    rw [← (isClosable_of_modeDDiff happly).graph_closure_eq_closure_graph,
      Submodule.topologicalClosure_coe]
    exact closure_minimal hsub (isClosed_singleton.preimage
      (((modeQOp a b γ hγ hab hb n).continuous.comp continuous_snd).sub continuous_fst))
  exact sub_eq_zero.mp (by simpa [Ψ] using hclos (D₀.closure.mem_graph f))

end DomainClosure

end Papers.arxiv_2301_08655
