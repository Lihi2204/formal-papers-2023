module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Derumigny, Johannes Schmidt-Hieber,
   "Lower bounds for the trade-off between bias and mean absolute deviation", arXiv:2303.11706,
   https://arxiv.org/abs/2303.11706, DOI: https://doi.org/10.1016/j.spl.2024.110182. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Holder.Iterated

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.MetricSpace.Holder

/-!
# $\beta$-Hölder Smoothness Spaces and Balls (`arXiv:2303.11706`)

This module formalizes the $\beta$-Hölder smoothness spaces $\mathscr{C}^\beta(D)$, the Hölder
balls $\mathscr{C}^\beta(R)$ on $[0, 1]$, their regularity and $L^2([0, 1])$ embedding, positive
and negative membership benchmarks, and the isometric bridge to `TauCeti.CkHolderSpace`.

## Main declarations

- **Hölder order floor & fractional remainder**: `holderFloor`, `holderFloor_def`,
  `holderFloor_one`, `holderFloor_lt`, `le_holderFloor_iff_lt`, `holderFloor_add_one_eq_ceil`,
  `beta_sub_holderFloor_pos`, `beta_sub_holderFloor_nonneg`, `beta_sub_holderFloor_le_one`,
  `toNNReal_beta_sub_holderFloor`.
- **$\beta$-Hölder derivatives, norm, class, and ball**: `HasHolderDerivsOn`,
  `hasHolderDerivsOn_iff`, `eholderNormOn`, `eholderNormOn_def`, `eholderNormOn_eq_iSup_dist`,
  `holderNormOn`, `holderNormOn_def`, `holderClass`, `mem_holderClass_iff`, `holderBall`,
  `mem_holderBall_iff`.
- **Congruence, scaling, monotonicity, benchmarks & $L^2([0, 1])$ embedding**:
  `hasHolderDerivsOn_congr`, `eholderNormOn_congr`, `zero_mem_holderBall`, `const_mem_holderBall`,
  `const_not_mem_holderBall_of_gt`, `id_mem_holderBall_one_two`, `eholderNormOn_smul`,
  `eholderNormOn_mono_subset`, `eholderNormOn_Icc_le_univ`, `continuousOn_of_mem_holderBall`,
  `integrableOn_of_mem_holderBall`, `memLp_two_of_mem_holderBall`.
- **Bridge to `TauCeti.CkHolderSpace`**: `eholderNormOn_ckHolderSpace_of_eq`,
  `eholderNormOn_ckHolderSpace`, `ckHolderSpace_mem_holderClass_of_eq`,
  `ckHolderSpace_mem_holderClass`, `holderNormOn_ckHolderSpace_of_eq`,
  `holderNormOn_ckHolderSpace`.

## Source correspondence

Corresponds to Section 4 of `main_StatsAndProbLetters.tex`
(`arXiv:2303.11706`, lines 580–582):
- Strict integer floor $\lfloor \beta \rfloor_-$, $\beta$-Hölder norm
  $\|f\|_{\mathscr{C}^\beta(D)}$, Hölder ball $\mathscr{C}^\beta(R)$ on $[0, 1]$, and ambient space
  $\mathscr{C}^\beta(\mathbb{R})$: `holderFloor`, `HasHolderDerivsOn`, `eholderNormOn`,
  `holderNormOn`, `holderClass`, `holderBall`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_11706

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Topology

/-! ### Hölder floor and fractional exponent -/

/-- The largest integer strictly smaller than `β` (for `β > 0`), defined as `⌈β⌉₊ - 1`. -/
@[nolint defsWithUnderscore]
def holderFloor (β : ℝ) : ℕ :=
  Nat.ceil β - 1

/-- Definitional formula for `holderFloor`. -/
theorem holderFloor_def (β : ℝ) : holderFloor β = Nat.ceil β - 1 := by rfl

@[simp]
theorem holderFloor_one : holderFloor 1 = 0 := by
  norm_num [holderFloor_def]

/-- When `0 < β`, `holderFloor β` is strictly smaller than `β`. -/
theorem holderFloor_lt {β : ℝ} (hβ : 0 < β) : (holderFloor β : ℝ) < β := by
  have hpos : 0 < Nat.ceil β := Nat.ceil_pos.mpr hβ
  exact Nat.lt_ceil.mp (Nat.sub_lt hpos one_pos)

/-- For `0 < β` and `l : ℕ`, `l ≤ holderFloor β` holds if and only if `(l : ℝ) < β`. -/
theorem le_holderFloor_iff_lt {β : ℝ} (hβ : 0 < β) {l : ℕ} :
    l ≤ holderFloor β ↔ (l : ℝ) < β := by
  have hpos : 0 < Nat.ceil β := Nat.ceil_pos.mpr hβ
  rw [holderFloor_def, Nat.le_sub_iff_add_le hpos, Nat.add_one_le_iff, Nat.lt_ceil]

/-- When `0 < β`, `holderFloor β + 1 = ⌈β⌉₊`. -/
theorem holderFloor_add_one_eq_ceil {β : ℝ} (hβ : 0 < β) : holderFloor β + 1 = Nat.ceil β := by
  exact Nat.sub_add_cancel (Nat.ceil_pos.mpr hβ)

/-- When `0 < β`, the fractional Hölder remainder `β - holderFloor β` is strictly positive. -/
theorem beta_sub_holderFloor_pos {β : ℝ} (hβ : 0 < β) : 0 < β - holderFloor β :=
  sub_pos.mpr (holderFloor_lt hβ)

/-- When `0 < β`, the fractional Hölder remainder `β - holderFloor β` is nonnegative. -/
theorem beta_sub_holderFloor_nonneg {β : ℝ} (hβ : 0 < β) : 0 ≤ β - holderFloor β :=
  (beta_sub_holderFloor_pos hβ).le

/-- When `0 < β`, the fractional Hölder remainder `β - holderFloor β` is at most `1`. -/
theorem beta_sub_holderFloor_le_one {β : ℝ} (hβ : 0 < β) : β - holderFloor β ≤ 1 := by
  have hceil : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
  have heq : (Nat.ceil β : ℝ) = (holderFloor β : ℝ) + 1 := by
    exact_mod_cast (holderFloor_add_one_eq_ceil hβ).symm
  linarith

@[simp]
theorem toNNReal_beta_sub_holderFloor {β : ℝ} (hβ : 0 < β) :
    (β - holderFloor β).toNNReal = ⟨β - holderFloor β, beta_sub_holderFloor_nonneg hβ⟩ :=
  Subtype.ext (Real.coe_toNNReal _ (beta_sub_holderFloor_nonneg hβ))

/-! ### Hölder smoothness classes, norms, and balls -/

/-- Differentiability requirement for `f : ℝ → ℝ` to lie in the `β`-Hölder space on `D`:
`0 < β` and every iterated derivative of order strictly below `holderFloor β` is differentiable on
`D`. -/
@[nolint defsWithUnderscore]
def HasHolderDerivsOn (β : ℝ) (D : Set ℝ) (f : ℝ → ℝ) : Prop :=
  0 < β ∧ ∀ l < holderFloor β, DifferentiableOn ℝ (iteratedDerivWithin l f D) D

/-- Characterization of `HasHolderDerivsOn`. -/
@[simp, grind =]
theorem hasHolderDerivsOn_iff {β : ℝ} {D : Set ℝ} {f : ℝ → ℝ} :
    HasHolderDerivsOn β D f ↔
      0 < β ∧ ∀ l < holderFloor β, DifferentiableOn ℝ (iteratedDerivWithin l f D) D := by
  rfl

/-- Positivity of `β` extracted from `HasHolderDerivsOn β D f`. -/
theorem HasHolderDerivsOn.pos {β : ℝ} {D : Set ℝ} {f : ℝ → ℝ} (hf : HasHolderDerivsOn β D f) :
    0 < β := by
  exact hf.1

/-- Differentiability of lower-order iterated derivatives from `HasHolderDerivsOn`. -/
theorem HasHolderDerivsOn.differentiableOn {β : ℝ} {D : Set ℝ} {f : ℝ → ℝ}
    (hf : HasHolderDerivsOn β D f) {l : ℕ} (hl : l < holderFloor β) :
    DifferentiableOn ℝ (iteratedDerivWithin l f D) D := by
  exact hf.2 l hl

/-- Extended real-valued `β`-Hölder norm `‖f‖_{\mathscr{C}^\beta(D)}` on a domain `D ⊆ ℝ`:
the sum of supremum norms of iterated derivatives through order `holderFloor β`, plus the
`(β - holderFloor β)`-Hölder seminorm of the `holderFloor β`-th derivative on `D`. -/
@[nolint defsWithUnderscore]
def eholderNormOn (β : ℝ) (D : Set ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  (∑ l ∈ Finset.range (holderFloor β + 1),
      ⨆ x ∈ D, ENNReal.ofReal |iteratedDerivWithin l f D x|) +
    eHolderNorm (β - holderFloor β).toNNReal
      (D.domRestrict (iteratedDerivWithin (holderFloor β) f D))

/-- Definitional formula for `eholderNormOn`. -/
theorem eholderNormOn_def (β : ℝ) (D : Set ℝ) (f : ℝ → ℝ) :
    eholderNormOn β D f =
      (∑ l ∈ Finset.range (holderFloor β + 1),
          ⨆ x ∈ D, ENNReal.ofReal |iteratedDerivWithin l f D x|) +
        eHolderNorm (β - holderFloor β).toNNReal
          (D.domRestrict (iteratedDerivWithin (holderFloor β) f D)) := by
  rfl

/-- Formula for `eholderNormOn` when `0 < β` using the explicit `ℝ≥0` subtype remainder. -/
theorem eholderNormOn_eq_of_pos {β : ℝ} (hβ : 0 < β) (D : Set ℝ) (f : ℝ → ℝ) :
    eholderNormOn β D f =
      (∑ l ∈ Finset.range (holderFloor β + 1),
          ⨆ x ∈ D, ENNReal.ofReal |iteratedDerivWithin l f D x|) +
        eHolderNorm ⟨β - holderFloor β, beta_sub_holderFloor_nonneg hβ⟩
          (D.domRestrict (iteratedDerivWithin (holderFloor β) f D)) := by
  rw [eholderNormOn_def, toNNReal_beta_sub_holderFloor hβ]

/-- Explicit difference-quotient characterization of `eholderNormOn` for `0 < β` via
`eHolderNorm_eq_iSup_dist`. -/
theorem eholderNormOn_eq_iSup_dist {β : ℝ} (hβ : 0 < β) (D : Set ℝ) (f : ℝ → ℝ) :
    eholderNormOn β D f =
      (∑ l ∈ Finset.range (holderFloor β + 1),
          ⨆ x ∈ D, ENNReal.ofReal |iteratedDerivWithin l f D x|) +
        ⨆ (x : D) (y : D) (_ : x ≠ y),
          ENNReal.ofReal
            (|iteratedDerivWithin (holderFloor β) f D x -
                iteratedDerivWithin (holderFloor β) f D y| /
              |x.1 - y.1| ^ (β - holderFloor β)) := by
  rw [eholderNormOn_def, eHolderNorm_eq_iSup_dist,
    Real.coe_toNNReal _ (beta_sub_holderFloor_nonneg hβ)]
  rfl

/-- Real-valued `β`-Hölder norm `‖f‖_{\mathscr{C}^\beta(D)}` on a domain `D ⊆ ℝ`. -/
@[nolint defsWithUnderscore]
def holderNormOn (β : ℝ) (D : Set ℝ) (f : ℝ → ℝ) : ℝ :=
  (eholderNormOn β D f).toReal

/-- Definitional formula for `holderNormOn`. -/
theorem holderNormOn_def (β : ℝ) (D : Set ℝ) (f : ℝ → ℝ) :
    holderNormOn β D f = (eholderNormOn β D f).toReal := by
  rfl

/-- `holderNormOn` is always nonnegative. -/
theorem holderNormOn_nonneg (β : ℝ) (D : Set ℝ) (f : ℝ → ℝ) : 0 ≤ holderNormOn β D f := by
  exact ENNReal.toReal_nonneg

/-- The class `\mathscr{C}^\beta(D)` of functions `f : ℝ → ℝ` with differentiable derivatives
below order `holderFloor β` on `D` and finite `β`-Hölder norm on `D`. -/
@[nolint defsWithUnderscore]
def holderClass (β : ℝ) (D : Set ℝ) : Set (ℝ → ℝ) :=
  {f | HasHolderDerivsOn β D f ∧ eholderNormOn β D f < ⊤}

@[simp, grind =]
theorem mem_holderClass_iff {β : ℝ} {D : Set ℝ} {f : ℝ → ℝ} :
    f ∈ holderClass β D ↔ HasHolderDerivsOn β D f ∧ eholderNormOn β D f < ⊤ := by
  rfl

/-- The `β`-Hölder ball `\mathscr{C}^\beta(R)` on `[0, 1]` of radius `R`. -/
@[nolint defsWithUnderscore]
def holderBall (β R : ℝ) : Set (ℝ → ℝ) :=
  {f | HasHolderDerivsOn β (Set.Icc (0 : ℝ) 1) f ∧
    eholderNormOn β (Set.Icc (0 : ℝ) 1) f ≤ ENNReal.ofReal R}

@[simp, grind =]
theorem mem_holderBall_iff {β R : ℝ} {f : ℝ → ℝ} :
    f ∈ holderBall β R ↔
      HasHolderDerivsOn β (Set.Icc (0 : ℝ) 1) f ∧
        eholderNormOn β (Set.Icc (0 : ℝ) 1) f ≤ ENNReal.ofReal R := by
  rfl

/-- Every function in `holderBall β R` belongs to `holderClass β (Set.Icc 0 1)`. -/
theorem holderBall_subset_holderClass (β R : ℝ) :
    holderBall β R ⊆ holderClass β (Set.Icc (0 : ℝ) 1) := by
  intro f hf
  rw [mem_holderBall_iff] at hf
  rw [mem_holderClass_iff]
  exact ⟨hf.1, lt_of_le_of_lt hf.2 ENNReal.ofReal_lt_top⟩

/-! ### Congruence, benchmarks, scalar homogeneity, and domain monotonicity -/

/-- Congruence of `HasHolderDerivsOn` under pointwise agreement on `D`. -/
theorem hasHolderDerivsOn_congr {β : ℝ} {D : Set ℝ} {f₁ f₂ : ℝ → ℝ} (h : EqOn f₁ f₂ D) :
    HasHolderDerivsOn β D f₁ ↔ HasHolderDerivsOn β D f₂ := by
  simp only [hasHolderDerivsOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun l _ ↦ ?_
  exact differentiableOn_congr (iteratedDerivWithin_congr h)

/-- Congruence of `eholderNormOn` under pointwise agreement on `D`. -/
theorem eholderNormOn_congr {β : ℝ} {D : Set ℝ} {f₁ f₂ : ℝ → ℝ} (h : EqOn f₁ f₂ D) :
    eholderNormOn β D f₁ = eholderNormOn β D f₂ := by
  simp only [eholderNormOn_def]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    refine iSup_congr fun x ↦ iSup_congr fun hx ↦ ?_
    rw [iteratedDerivWithin_congr h hx]
  · congr 1
    exact Set.domRestrict_eq_domRestrict_iff.mpr (iteratedDerivWithin_congr h)

/-- Congruence of `holderBall` membership under pointwise agreement on `[0, 1]`. -/
theorem mem_holderBall_congr {β R : ℝ} {f₁ f₂ : ℝ → ℝ} (h : EqOn f₁ f₂ (Set.Icc (0 : ℝ) 1)) :
    f₁ ∈ holderBall β R ↔ f₂ ∈ holderBall β R := by
  simp only [mem_holderBall_iff, hasHolderDerivsOn_congr h, eholderNormOn_congr h]

/-- The zero function satisfies `HasHolderDerivsOn β D 0` whenever `0 < β`. -/
theorem hasHolderDerivsOn_zero {β : ℝ} (hβ : 0 < β) (D : Set ℝ) :
    HasHolderDerivsOn β D 0 := by
  refine ⟨hβ, fun l _ ↦ ?_⟩
  have hzero : iteratedDerivWithin l (0 : ℝ → ℝ) D = 0 := by
    ext x; simp
  rw [hzero]
  exact differentiableOn_const 0

@[simp]
theorem eholderNormOn_zero (β : ℝ) (D : Set ℝ) : eholderNormOn β D 0 = 0 := by
  have hzero : ∀ l, D.domRestrict (iteratedDerivWithin l (0 : ℝ → ℝ) D) = 0 := fun l ↦ by
    ext x; simp
  simp [eholderNormOn_def, hzero]

@[simp]
theorem holderNormOn_zero (β : ℝ) (D : Set ℝ) : holderNormOn β D 0 = 0 := by
  simp [holderNormOn_def]

/-- The zero function lies in `holderClass β D` for every `0 < β` and domain `D`. -/
theorem zero_mem_holderClass {β : ℝ} (hβ : 0 < β) (D : Set ℝ) :
    (0 : ℝ → ℝ) ∈ holderClass β D := by
  exact ⟨hasHolderDerivsOn_zero hβ D, by simp⟩

/-- The zero function lies in `holderBall β R` for every `0 < β` and `R : ℝ`. -/
theorem zero_mem_holderBall {β : ℝ} (hβ : 0 < β) (R : ℝ) :
    (0 : ℝ → ℝ) ∈ holderBall β R := by
  exact ⟨hasHolderDerivsOn_zero hβ (Set.Icc 0 1), by simp⟩

/-- A constant function `fun _ ↦ c` belongs to `holderBall β R` whenever `0 < β` and `|c| ≤ R`. -/
theorem const_mem_holderBall {β R c : ℝ} (hβ : 0 < β) (hc : |c| ≤ R) :
    (fun _ : ℝ ↦ c) ∈ holderBall β R := by
  rw [mem_holderBall_iff]
  refine ⟨⟨hβ, fun l _ ↦ ?_⟩, ?_⟩
  · rcases l with _ | l
    · simp [differentiableOn_const]
    · have h0 : EqOn (iteratedDerivWithin (l + 1) (fun _ : ℝ ↦ c) (Set.Icc (0 : ℝ) 1))
          0 (Set.Icc (0 : ℝ) 1) := fun x hx ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
          (contDiff_const.contDiffAt) hx]
        simp [iteratedDeriv_succ']
      exact (differentiableOn_const (0 : ℝ)).congr fun x hx ↦ h0 hx
  · rw [eholderNormOn_def]
    have hsem : eHolderNorm (β - holderFloor β).toNNReal
        ((Set.Icc (0 : ℝ) 1).domRestrict
          (iteratedDerivWithin (holderFloor β) (fun _ : ℝ ↦ c) (Set.Icc (0 : ℝ) 1))) = 0 := by
      refine le_antisymm (eHolderNorm_le_iff.2 fun x y ↦ ?_) zero_le
      rcases eq_or_ne (holderFloor β) 0 with hk | hk
      · simp [hk]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk
        have hx0 : iteratedDerivWithin (m + 1) (fun _ : ℝ ↦ c) (Set.Icc (0 : ℝ) 1) x.1 = 0 := by
          rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
            (contDiff_const.contDiffAt) x.2]
          simp [iteratedDeriv_succ']
        have hy0 : iteratedDerivWithin (m + 1) (fun _ : ℝ ↦ c) (Set.Icc (0 : ℝ) 1) y.1 = 0 := by
          rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
            (contDiff_const.contDiffAt) y.2]
          simp [iteratedDeriv_succ']
        simp [hm, hx0, hy0]
    rw [hsem, add_zero, Finset.sum_range_succ']
    have htail : ∑ k ∈ Finset.range (holderFloor β),
        ⨆ x ∈ Set.Icc (0 : ℝ) 1,
          ENNReal.ofReal |iteratedDerivWithin (k + 1) (fun _ : ℝ ↦ c) (Set.Icc (0 : ℝ) 1) x| =
        0 := by
      refine Finset.sum_eq_zero fun k _ ↦ le_antisymm (iSup_le fun x ↦ iSup_le fun hx ↦ ?_) zero_le
      rw [iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one
        (contDiff_const.contDiffAt) hx]
      simp [iteratedDeriv_succ']
    rw [htail, zero_add]
    refine iSup_le fun x ↦ iSup_le fun _ ↦ ?_
    simpa using ENNReal.ofReal_le_ofReal hc

/-- Negative benchmark: a constant function `fun _ ↦ c` with `max 0 R < |c|` does not belong to
`holderBall β R`. -/
theorem const_not_mem_holderBall_of_gt {β R c : ℝ} (hc : max 0 R < |c|) :
    (fun _ : ℝ ↦ c) ∉ holderBall β R := by
  intro hf
  rw [mem_holderBall_iff] at hf
  have hle : ENNReal.ofReal |c| ≤ eholderNormOn β (Set.Icc (0 : ℝ) 1) (fun _ : ℝ ↦ c) := by
    rw [eholderNormOn_def]
    refine le_trans ?_ le_self_add
    have h0mem : (0 : ℕ) ∈ Finset.range (holderFloor β + 1) :=
      Finset.mem_range.mpr (Nat.succ_pos _)
    refine le_trans ?_ (Finset.single_le_sum (f := fun l ↦
      ⨆ x ∈ Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal |iteratedDerivWithin l (fun _ : ℝ ↦ c) (Set.Icc (0 : ℝ) 1) x|)
      (fun _ _ ↦ zero_le) h0mem)
    exact le_iSup₂_of_le (0 : ℝ) ⟨le_rfl, zero_le_one⟩ (by simp)
  have hcr : ENNReal.ofReal |c| ≤ ENNReal.ofReal R := hle.trans hf.2
  have habs_pos : 0 < |c| := lt_of_le_of_lt (le_max_left 0 R) hc
  have hR_ge : |c| ≤ max 0 R := by
    rcases le_total 0 R with hR0 | hR0
    · rw [max_eq_right hR0]
      exact (ENNReal.ofReal_le_ofReal_iff hR0).mp hcr
    · rw [ENNReal.ofReal_of_nonpos hR0] at hcr
      exact absurd hcr (not_le_of_gt (ENNReal.ofReal_pos.mpr habs_pos))
  exact not_lt_of_ge hR_ge hc

/-- Non-constant benchmark: the identity function `fun x ↦ x` belongs to `holderBall 1 2` on
`[0, 1]` (`sup_{[0, 1]} |x| = 1` and Lipschitz constant `1`, giving norm `2`). -/
theorem id_mem_holderBall_one_two : (fun x : ℝ ↦ x) ∈ holderBall 1 2 := by
  rw [mem_holderBall_iff]
  refine ⟨⟨one_pos, fun l hl ↦ by simp at hl⟩, ?_⟩
  rw [eholderNormOn_def, holderFloor_one]
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, iteratedDerivWithin_zero,
    CharP.cast_eq_zero, sub_zero, Real.toNNReal_one]
  have hsup : (⨆ x ∈ Set.Icc (0 : ℝ) 1, ENNReal.ofReal |x|) ≤ 1 := by
    refine iSup_le fun x ↦ iSup_le fun hx ↦ ENNReal.ofReal_le_one.mpr ?_
    rw [abs_of_nonneg hx.1]
    exact hx.2
  have hsem : eHolderNorm 1 ((Set.Icc (0 : ℝ) 1).domRestrict (fun x : ℝ ↦ x)) ≤ 1 :=
    eHolderNorm_le_iff.2 fun x y ↦ by simp [Subtype.edist_eq]
  calc
    (⨆ x ∈ Set.Icc (0 : ℝ) 1, ENNReal.ofReal |x|) +
        eHolderNorm 1 ((Set.Icc (0 : ℝ) 1).domRestrict (fun x : ℝ ↦ x))
        ≤ 1 + 1 := add_le_add hsup hsem
    _ = ENNReal.ofReal 2 := by norm_num

/-- Scalar multiplication preserves `HasHolderDerivsOn`. -/
theorem hasHolderDerivsOn_smul {β c : ℝ} {D : Set ℝ} {f : ℝ → ℝ}
    (hf : HasHolderDerivsOn β D f) : HasHolderDerivsOn β D (c • f) := by
  refine ⟨hf.1, fun l hl ↦ ?_⟩
  have heq : iteratedDerivWithin l (c • f) D = c • iteratedDerivWithin l f D := by
    ext x; exact iteratedDerivWithin_const_smul_field c f
  rw [heq]
  exact (hf.2 l hl).const_smul c

/-- Scalar homogeneity of `eholderNormOn`. -/
theorem eholderNormOn_smul (c β : ℝ) (D : Set ℝ) (f : ℝ → ℝ) :
    eholderNormOn β D (c • f) = ENNReal.ofReal |c| * eholderNormOn β D f := by
  rw [eholderNormOn_def, eholderNormOn_def, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [ENNReal.mul_iSup]
    refine iSup_congr fun x ↦ iSup_congr fun _ ↦ ?_
    rw [iteratedDerivWithin_const_smul_field, smul_eq_mul, abs_mul,
      ENNReal.ofReal_mul (abs_nonneg c)]
  · have hres : D.domRestrict (iteratedDerivWithin (holderFloor β) (c • f) D) =
        c • D.domRestrict (iteratedDerivWithin (holderFloor β) f D) := by
      ext x; simp [iteratedDerivWithin_const_smul_field]
    rw [hres, eHolderNorm_smul, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs]

/-- Scalar homogeneity of `holderNormOn`. -/
theorem holderNormOn_smul (c β : ℝ) (D : Set ℝ) (f : ℝ → ℝ) :
    holderNormOn β D (c • f) = |c| * holderNormOn β D f := by
  rw [holderNormOn_def, eholderNormOn_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), holderNormOn_def]

private theorem iteratedDerivWithin_eq_of_subset_of_hasHolderDerivsOn {β : ℝ} {D₁ D₂ : Set ℝ}
    {f : ℝ → ℝ} (hsub : D₁ ⊆ D₂) (hD₁ : UniqueDiffOn ℝ D₁) (hf : HasHolderDerivsOn β D₂ f) :
    ∀ l ≤ holderFloor β, EqOn (iteratedDerivWithin l f D₁) (iteratedDerivWithin l f D₂) D₁ := by
  intro l hl
  induction l with
  | zero =>
    intro x _
    simp
  | succ l ih =>
    intro x hx
    have hlt : l < holderFloor β := Nat.lt_of_succ_le hl
    have ih' : EqOn (iteratedDerivWithin l f D₁) (iteratedDerivWithin l f D₂) D₁ := ih hlt.le
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ, derivWithin_congr ih' (ih' hx)]
    exact derivWithin_subset hsub (hD₁ x hx) ((hf.2 l hlt) x (hsub hx))

/-- Domain monotonicity of `eholderNormOn` under `D₁ ⊆ D₂` when both domains have unique
differentiability and `f` is `C^{holderFloor β}` on `D₂`. -/
theorem eholderNormOn_mono_subset {β : ℝ} {D₁ D₂ : Set ℝ} {f : ℝ → ℝ}
    (hsub : D₁ ⊆ D₂) (hD₁ : UniqueDiffOn ℝ D₁) (hD₂ : UniqueDiffOn ℝ D₂)
    (hf : ContDiffOn ℝ (holderFloor β) f D₂) :
    eholderNormOn β D₁ f ≤ eholderNormOn β D₂ f := by
  have heq : ∀ l ≤ holderFloor β, EqOn (iteratedDerivWithin l f D₁)
      (iteratedDerivWithin l f D₂) D₁ := fun l hl x hx ↦ by
    have h := congrArg (fun M : ℝ [×l]→L[ℝ] ℝ ↦ M fun _ ↦ 1)
      (iteratedFDerivWithin_subset hsub hD₁ hD₂ (hf.of_le (by exact_mod_cast hl)) hx)
    simpa [iteratedDerivWithin_eq_iteratedFDerivWithin] using h
  rw [eholderNormOn_def, eholderNormOn_def]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun l hl ↦ ?_
    have hl' : l ≤ holderFloor β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    refine iSup_le fun x ↦ iSup_le fun hx ↦ ?_
    rw [heq l hl' hx]
    exact le_iSup₂_of_le x (hsub hx) le_rfl
  · refine eHolderNorm_le_iff.2 fun x y ↦ ?_
    have hxy := edist_le_eHolderNorm_mul (β - holderFloor β).toNNReal
      (D₂.domRestrict (iteratedDerivWithin (holderFloor β) f D₂))
      ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩
    simpa [heq (holderFloor β) le_rfl x.2, heq (holderFloor β) le_rfl y.2,
      Subtype.edist_eq] using hxy

/-- Domain monotonicity of `eholderNormOn` under `D₁ ⊆ D₂` when `D₁` has unique
differentiability and `HasHolderDerivsOn β D₂ f` holds. -/
theorem eholderNormOn_mono_of_hasHolderDerivsOn {β : ℝ} {D₁ D₂ : Set ℝ} {f : ℝ → ℝ}
    (hsub : D₁ ⊆ D₂) (hD₁ : UniqueDiffOn ℝ D₁) (hf : HasHolderDerivsOn β D₂ f) :
    eholderNormOn β D₁ f ≤ eholderNormOn β D₂ f := by
  have heq := iteratedDerivWithin_eq_of_subset_of_hasHolderDerivsOn hsub hD₁ hf
  rw [eholderNormOn_def, eholderNormOn_def]
  refine add_le_add ?_ ?_
  · refine Finset.sum_le_sum fun l hl ↦ ?_
    have hl' : l ≤ holderFloor β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    refine iSup_le fun x ↦ iSup_le fun hx ↦ ?_
    rw [heq l hl' hx]
    exact le_iSup₂_of_le x (hsub hx) le_rfl
  · refine eHolderNorm_le_iff.2 fun x y ↦ ?_
    have hxy := edist_le_eHolderNorm_mul (β - holderFloor β).toNNReal
      (D₂.domRestrict (iteratedDerivWithin (holderFloor β) f D₂))
      ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩
    simpa [heq (holderFloor β) le_rfl x.2, heq (holderFloor β) le_rfl y.2,
      Subtype.edist_eq] using hxy

/-- Specialization of `eholderNormOn_mono_subset` to `Set.Icc 0 1 ⊆ Set.univ`. -/
theorem eholderNormOn_Icc_le_univ {β : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (holderFloor β) f Set.univ) :
    eholderNormOn β (Set.Icc (0 : ℝ) 1) f ≤ eholderNormOn β Set.univ f :=
  eholderNormOn_mono_subset (Set.subset_univ _) uniqueDiffOn_Icc_zero_one uniqueDiffOn_univ hf

/-- A function in `holderClass β Set.univ` with `eholderNormOn β Set.univ f ≤ ENNReal.ofReal R`
belongs to `holderBall β R`. -/
theorem mem_holderBall_of_holderClass_univ {β R : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ holderClass β Set.univ) (hR : eholderNormOn β Set.univ f ≤ ENNReal.ofReal R) :
    f ∈ holderBall β R := by
  rw [mem_holderClass_iff] at hf
  rw [mem_holderBall_iff]
  refine ⟨⟨hf.1.1, fun l hl ↦ ?_⟩, ?_⟩
  · have heq := iteratedDerivWithin_eq_of_subset_of_hasHolderDerivsOn (Set.subset_univ _)
      uniqueDiffOn_Icc_zero_one hf.1 l hl.le
    exact ((hf.1.2 l hl).mono (Set.subset_univ _)).congr (fun x hx ↦ heq hx)
  · exact (eholderNormOn_mono_of_hasHolderDerivsOn (Set.subset_univ _)
      uniqueDiffOn_Icc_zero_one hf.1).trans hR

/-- Lipschitz bound on `[0, 1]` for functions in `holderBall 1 1`. -/
theorem abs_sub_le_of_mem_holderBall_one_one {f : ℝ → ℝ} (hf : f ∈ holderBall 1 1)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |f u - f v| ≤ |u - v| := by
  have hnorm_le : eholderNormOn 1 (Set.Icc (0 : ℝ) 1) f ≤ 1 := by
    simpa [mem_holderBall_iff] using hf.2
  have hpow0 : ((1 : ℝ) - ((0 : ℕ) : ℝ)).toNNReal = 1 := by norm_num
  have hsem_le :
      eHolderNorm (1 : ℝ≥0) ((Set.Icc (0 : ℝ) 1).domRestrict f) ≤ 1 := by
    have h1 := hnorm_le
    rw [eholderNormOn_def, holderFloor_one, hpow0, iteratedDerivWithin_zero] at h1
    exact le_trans le_add_self h1
  have hed := edist_le_eHolderNorm_mul (1 : ℝ≥0) ((Set.Icc (0 : ℝ) 1).domRestrict f)
    ⟨u, hu⟩ ⟨v, hv⟩
  have hed1 : edist (f u) (f v) ≤ edist u v := by
    refine hed.trans ?_
    calc
      eHolderNorm (1 : ℝ≥0) ((Set.Icc (0 : ℝ) 1).domRestrict f) *
          edist (⟨u, hu⟩ : Set.Icc (0 : ℝ) 1) ⟨v, hv⟩ ^ ((1 : ℝ≥0) : ℝ)
          ≤ 1 * edist (⟨u, hu⟩ : Set.Icc (0 : ℝ) 1) ⟨v, hv⟩ ^ (1 : ℝ) :=
            mul_le_mul' hsem_le le_rfl
      _ = edist u v := by simp [Subtype.edist_eq]
  rw [edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg,
    Real.dist_eq, Real.dist_eq] at hed1
  exact hed1

/-! ### Regularity and $L^2([0, 1])$ embedding -/

/-- Every function in `holderClass β D` is `ContDiffOn ℝ (holderFloor β) f D`. -/
theorem contDiffOn_of_mem_holderClass {β : ℝ} {D : Set ℝ} {f : ℝ → ℝ}
    (hf : f ∈ holderClass β D) : ContDiffOn ℝ (holderFloor β) f D := by
  rw [mem_holderClass_iff] at hf
  have hβ : 0 < β := hf.1.1
  have htop_lt : eHolderNorm (β - holderFloor β).toNNReal
      (D.domRestrict (iteratedDerivWithin (holderFloor β) f D)) < ⊤ := by
    have h := hf.2
    rw [eholderNormOn_def, ENNReal.add_lt_top] at h
    exact h.2
  have hmem : MemHolder (β - holderFloor β).toNNReal
      (D.domRestrict (iteratedDerivWithin (holderFloor β) f D)) :=
    eHolderNorm_lt_top.mp htop_lt
  obtain ⟨C, hC⟩ := hmem
  have hC_on : HolderOnWith C (β - holderFloor β).toNNReal
      (iteratedDerivWithin (holderFloor β) f D) D :=
    HolderWith.restrict_iff.mp hC
  have hrpos : 0 < (β - holderFloor β).toNNReal :=
    Real.toNNReal_pos.mpr (beta_sub_holderFloor_pos hβ)
  have hcont_top : ContinuousOn (iteratedDerivWithin (holderFloor β) f D) D :=
    hC_on.continuousOn hrpos
  refine contDiffOn_of_continuousOn_differentiableOn_deriv (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · have hm' : m ≤ holderFloor β := by exact_mod_cast hm
    rcases hm'.eq_or_lt with rfl | hlt
    · exact hcont_top
    · exact (hf.1.2 m hlt).continuousOn
  · have hm' : m < holderFloor β := by exact_mod_cast hm
    exact hf.1.2 m hm'

/-- Every function in `holderClass β D` is continuous on `D`. -/
theorem continuousOn_of_mem_holderClass {β : ℝ} {D : Set ℝ} {f : ℝ → ℝ}
    (hf : f ∈ holderClass β D) : ContinuousOn f D :=
  (contDiffOn_of_mem_holderClass hf).continuousOn

/-- Every function in `holderBall β R` is continuous on `[0, 1]`. -/
theorem continuousOn_of_mem_holderBall {β R : ℝ} {f : ℝ → ℝ} (hf : f ∈ holderBall β R) :
    ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
  continuousOn_of_mem_holderClass (holderBall_subset_holderClass β R hf)

/-- Every function in `holderBall β R` is Lebesgue integrable on `[0, 1]`. -/
theorem integrableOn_of_mem_holderBall {β R : ℝ} {f : ℝ → ℝ} (hf : f ∈ holderBall β R) :
    IntegrableOn f (Set.Icc (0 : ℝ) 1) volume :=
  (continuousOn_of_mem_holderBall hf).integrableOn_Icc

/-- Every function in `holderBall β R` lies in $L^2([0, 1])$. -/
theorem memLp_two_of_mem_holderBall {β R : ℝ} {f : ℝ → ℝ} (hf : f ∈ holderBall β R) :
    MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hcont := continuousOn_of_mem_holderBall hf
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  exact MemLp.of_bound (hcont.aestronglyMeasurable measurableSet_Icc) C
    (ae_restrict_of_forall_mem measurableSet_Icc hC)

/-! ### Bridge to `TauCeti.CkHolderSpace` -/

private theorem ofReal_bcf_norm_eq_iSup {G : Type*} [NormedAddCommGroup G] (g : ℝ →ᵇ G) :
    ENNReal.ofReal ‖g‖ = ⨆ x ∈ (Set.univ : Set ℝ), ENNReal.ofReal ‖g x‖ := by
  refine le_antisymm ?_ ?_
  · set S := ⨆ x ∈ (Set.univ : Set ℝ), ENNReal.ofReal ‖g x‖
    have hSle : S ≤ ENNReal.ofReal ‖g‖ := iSup_le fun x ↦ iSup_le fun _ ↦
      ENNReal.ofReal_le_ofReal (g.norm_coe_le_norm x)
    have hSne : S ≠ ⊤ := (lt_of_le_of_lt hSle ENNReal.ofReal_lt_top).ne
    have hgn : ‖g‖ ≤ S.toReal := by
      refine (BoundedContinuousFunction.norm_le ENNReal.toReal_nonneg).mpr fun x ↦ ?_
      have hx : ENNReal.ofReal ‖g x‖ ≤ S := le_iSup₂_of_le x (Set.mem_univ x) le_rfl
      simpa using (ENNReal.toReal_mono hSne hx)
    exact (ENNReal.ofReal_le_ofReal hgn).trans_eq (ENNReal.ofReal_toReal hSne)
  · exact iSup_le fun x ↦ iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal (g.norm_coe_le_norm x)

private theorem eHolderNorm_iteratedFDeriv_eq {k : ℕ} {α : ℝ≥0} (K : ℝ → ℝ) :
    eHolderNorm α (_root_.iteratedFDeriv ℝ k K) =
      eHolderNorm α (Set.univ.domRestrict (iteratedDerivWithin k K Set.univ)) := by
  have he : _root_.iteratedFDeriv ℝ k K =
      ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ ∘
        (iteratedDerivWithin k K Set.univ) := by
    rw [iteratedDerivWithin_univ, iteratedFDeriv_eq_equiv_comp]
  have h1 : eHolderNorm α (_root_.iteratedFDeriv ℝ k K) =
      eHolderNorm α (iteratedDerivWithin k K Set.univ) := by
    simp only [eHolderNorm, he]
    refine iInf_congr fun C ↦ iInf_congr_Prop ?_ fun _ ↦ rfl
    simp only [HolderWith, Function.comp_apply, LinearIsometryEquiv.edist_map]
  have h2 : eHolderNorm α (iteratedDerivWithin k K Set.univ) =
      eHolderNorm α (Set.univ.domRestrict (iteratedDerivWithin k K Set.univ)) := by
    simp only [eHolderNorm]
    refine iInf_congr fun C ↦ iInf_congr_Prop ?_ fun _ ↦ rfl
    rw [HolderWith.restrict_iff, holderOnWith_univ]
  exact h1.trans h2

/-- The extended Hölder norm of an element of `TauCeti.CkHolderSpace` with fractional exponent
`α` matching `β - holderFloor β` coincides with its `CkHolderSpace` norm. -/
theorem eholderNormOn_ckHolderSpace_of_eq {β : ℝ} (hβ : 0 < β) {α : ℝ≥0}
    (hα : (α : ℝ) = β - holderFloor β)
    (K : TauCeti.CkHolderSpace (holderFloor β) α ℝ ℝ) :
    eholderNormOn β Set.univ ⇑K = ENNReal.ofReal ‖K‖ := by
  have hα_eq : (β - holderFloor β).toNNReal = α :=
    Subtype.ext ((Real.coe_toNNReal _ (beta_sub_holderFloor_nonneg hβ)).trans hα.symm)
  rw [eholderNormOn_def, hα_eq, K.norm_eq]
  have hbcf_nn : ∀ i : Fin (holderFloor β + 1), 0 ≤ ‖K.iteratedFDeriv i‖ := fun i ↦ by
    rw [BoundedContinuousFunction.norm_def]
    exact dist_nonneg
  have hnn : 0 ≤ ∑ i : Fin (holderFloor β + 1), ‖K.iteratedFDeriv i‖ :=
    Finset.sum_nonneg fun i _ ↦ hbcf_nn i
  rw [ENNReal.ofReal_add hnn (NNReal.coe_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hbcf_nn i)]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range (fun l ↦
      ⨆ x ∈ (Set.univ : Set ℝ), ENNReal.ofReal |iteratedDerivWithin l (⇑K) Set.univ x|)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ofReal_bcf_norm_eq_iSup]
    refine iSup_congr fun x ↦ iSup_congr fun _ ↦ ?_
    rw [← TauCeti.CkHolderSpace.iteratedFDeriv_eq K i x,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDerivWithin_univ, Real.norm_eq_abs]
  · rw [ENNReal.ofReal_coe_nnreal, K.memHolder_iteratedFDeriv.coe_nnHolderNorm_eq_eHolderNorm,
      eHolderNorm_iteratedFDeriv_eq]

/-- The extended Hölder norm of an element of `TauCeti.CkHolderSpace` at order `holderFloor β`
and fractional exponent `(β - holderFloor β).toNNReal` equals `ENNReal.ofReal ‖K‖`. -/
theorem eholderNormOn_ckHolderSpace {β : ℝ} (hβ : 0 < β)
    (K : TauCeti.CkHolderSpace (holderFloor β) (β - holderFloor β).toNNReal ℝ ℝ) :
    eholderNormOn β Set.univ ⇑K = ENNReal.ofReal ‖K‖ :=
  eholderNormOn_ckHolderSpace_of_eq hβ
    (Real.coe_toNNReal _ (beta_sub_holderFloor_nonneg hβ)) K

/-- Any element of `TauCeti.CkHolderSpace` at order `holderFloor β` and exponent `α` matching
`β - holderFloor β` belongs to `holderClass β Set.univ`. -/
theorem ckHolderSpace_mem_holderClass_of_eq {β : ℝ} (hβ : 0 < β) {α : ℝ≥0}
    (hα : (α : ℝ) = β - holderFloor β)
    (K : TauCeti.CkHolderSpace (holderFloor β) α ℝ ℝ) :
    (K : ℝ → ℝ) ∈ holderClass β Set.univ := by
  rw [mem_holderClass_iff]
  refine ⟨⟨hβ, fun l hl ↦ ?_⟩, ?_⟩
  · rw [iteratedDerivWithin_univ, differentiableOn_univ]
    exact K.contDiff.differentiable_iteratedDeriv l (by exact_mod_cast hl)
  · rw [eholderNormOn_ckHolderSpace_of_eq hβ hα K]
    exact ENNReal.ofReal_lt_top

/-- Any element of `TauCeti.CkHolderSpace` at order `holderFloor β` and exponent
`(β - holderFloor β).toNNReal` belongs to `holderClass β Set.univ`. -/
theorem ckHolderSpace_mem_holderClass {β : ℝ} (hβ : 0 < β)
    (K : TauCeti.CkHolderSpace (holderFloor β) (β - holderFloor β).toNNReal ℝ ℝ) :
    (K : ℝ → ℝ) ∈ holderClass β Set.univ :=
  ckHolderSpace_mem_holderClass_of_eq hβ
    (Real.coe_toNNReal _ (beta_sub_holderFloor_nonneg hβ)) K

/-- On `Set.univ`, `holderNormOn` agrees identically with the norm on `TauCeti.CkHolderSpace` for
any fractional exponent `α` satisfying `(α : ℝ) = β - holderFloor β`. -/
theorem holderNormOn_ckHolderSpace_of_eq {β : ℝ} (hβ : 0 < β) {α : ℝ≥0}
    (hα : (α : ℝ) = β - holderFloor β)
    (K : TauCeti.CkHolderSpace (holderFloor β) α ℝ ℝ) :
    holderNormOn β Set.univ ⇑K = ‖K‖ := by
  rw [holderNormOn_def, eholderNormOn_ckHolderSpace_of_eq hβ hα K,
    ENNReal.toReal_ofReal (norm_nonneg K)]

/-- On `Set.univ`, `holderNormOn` agrees identically with the norm on `TauCeti.CkHolderSpace`. -/
theorem holderNormOn_ckHolderSpace {β : ℝ} (hβ : 0 < β)
    (K : TauCeti.CkHolderSpace (holderFloor β) (β - holderFloor β).toNNReal ℝ ℝ) :
    holderNormOn β Set.univ ⇑K = ‖K‖ :=
  holderNormOn_ckHolderSpace_of_eq hβ
    (Real.coe_toNNReal _ (beta_sub_holderFloor_nonneg hβ)) K

end Papers.arxiv_2303_11706
