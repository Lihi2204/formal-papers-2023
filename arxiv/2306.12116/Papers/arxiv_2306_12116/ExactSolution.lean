module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqiang Lan, Qi Liu, "Mean square
   exponential stability of numerical methods for stochastic differential delay equations",
   arXiv:2306.12116v1, https://arxiv.org/abs/2306.12116. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_12116/README.md.
-/

public import Papers.arxiv_2306_12116.Defs
public import PaperLib.Probability.StochasticCalculus.DelaySDE.Basic
public import PaperLib.Probability.StochasticCalculus.DelaySDE.KhasminskiiBound
public import PaperLib.Probability.StochasticCalculus.DelaySDE.LocalLipschitz

import PaperLib.Probability.StochasticCalculus.DelayPath
import PaperLib.Probability.StochasticCalculus.DelaySDE.Khasminskii
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultiIto
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.LocalVectorIto
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Process.Patching
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.StochasticInterval

/-!
# Exact Solution Existence, Uniqueness, and Mean Square Exponential Stability (`arXiv:2306.12116v1`)

This module formalizes Section 2's linear-growth consequence, diagonal negativity
remark (`main.tex:197`), exponential perturbation lemma, and Theorem 1
(`\label{Theorem1}`, `main.tex:189-207`) from Guangqiang Lan and Qi Liu, *"Mean square exponential
stability of numerical methods for stochastic differential delay equations"* (`arXiv:2306.12116v1`).

## Main declarations

* `khasminskiiLinearGrowthConst`, `componentwiseKhasminskiiMatrix_khasminskiiLinearGrowth`,
  `assumption22_khasminskiiLinearGrowth`
* `Assumption21.isLocallyLipschitzDelaySDECoeff`,
  `KhasminskiiLinearGrowth.hasKhasminskiiDelayGrowth`
* `ComponentwiseKhasminskiiMatrix.diag_neg`
* `exists_beta_of_conditionChangshu`, `exists_beta_nh_of_conditionChangshu`
* `theorem1_exists_unique`, `theorem1_mses`, `theorem1`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2306_12116

/-! ### 1. Equation (3.1) and Coefficient Bridges -/

section Equation31AndBridges

/-- Explicit non-explosion growth constant
`K = max_j (max (∑ i, |a i j|) (∑ i, b i j)) ∨ 1` (`K = 1` when `d = 0`) from equation `(3.1)`. -/
def khasminskiiLinearGrowthConst {d : ℕ} (a b : Fin d → Fin d → ℝ) : ℝ :=
  if h : 0 < d then
    max (Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
      fun j : Fin d ↦ max (∑ i : Fin d, |a i j|) (∑ i : Fin d, b i j)) 1
  else 1

/-- Definitional unfolding of `khasminskiiLinearGrowthConst`. -/
theorem khasminskiiLinearGrowthConst_def {d : ℕ} (a b : Fin d → Fin d → ℝ) :
    khasminskiiLinearGrowthConst a b =
      if h : 0 < d then
        max (Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
          fun j : Fin d ↦ max (∑ i : Fin d, |a i j|) (∑ i : Fin d, b i j)) 1
      else 1 := by rfl

/-- Evaluation of `khasminskiiLinearGrowthConst` when `0 < d`. -/
@[simp]
theorem khasminskiiLinearGrowthConst_of_pos {d : ℕ} [NeZero d] (a b : Fin d → Fin d → ℝ) :
    khasminskiiLinearGrowthConst a b =
      max (Finset.univ.sup' Finset.univ_nonempty
        fun j : Fin d ↦ max (∑ i : Fin d, |a i j|) (∑ i : Fin d, b i j)) 1 := by
  rw [khasminskiiLinearGrowthConst_def, dite_eq_left (NeZero.pos d)]

/-- Evaluation of `khasminskiiLinearGrowthConst` when `d = 0`. -/
@[simp]
theorem khasminskiiLinearGrowthConst_zero (a b : Fin 0 → Fin 0 → ℝ) :
    khasminskiiLinearGrowthConst a b = 1 := by
  rw [khasminskiiLinearGrowthConst_def, dite_eq_right (lt_irrefl 0)]

/-- `khasminskiiLinearGrowthConst a b` is always at least `1`. -/
theorem one_le_khasminskiiLinearGrowthConst {d : ℕ} (a b : Fin d → Fin d → ℝ) :
    1 ≤ khasminskiiLinearGrowthConst a b := by
  rw [khasminskiiLinearGrowthConst_def]; split_ifs <;> [exact le_max_right _ _; exact le_rfl]

/-- `khasminskiiLinearGrowthConst a b` is strictly positive. -/
theorem khasminskiiLinearGrowthConst_pos {d : ℕ} (a b : Fin d → Fin d → ℝ) :
    0 < khasminskiiLinearGrowthConst a b :=
  zero_lt_one.trans_le (one_le_khasminskiiLinearGrowthConst a b)

private lemma sum_abs_le_khasminskiiLinearGrowthConst {d : ℕ} (a b : Fin d → Fin d → ℝ)
    (j : Fin d) : ∑ i : Fin d, |a i j| ≤ khasminskiiLinearGrowthConst a b := by
  rw [khasminskiiLinearGrowthConst_def, dite_eq_left j.pos]
  exact (le_max_left _ _).trans ((Finset.le_sup'
    (f := fun k : Fin d ↦ max (∑ i : Fin d, |a i k|) (∑ i : Fin d, b i k))
    (Finset.mem_univ j)).trans (le_max_left _ _))

private lemma sum_b_le_khasminskiiLinearGrowthConst {d : ℕ} (a b : Fin d → Fin d → ℝ)
    (j : Fin d) : ∑ i : Fin d, b i j ≤ khasminskiiLinearGrowthConst a b := by
  rw [khasminskiiLinearGrowthConst_def, dite_eq_left j.pos]
  exact (le_max_right _ _).trans ((Finset.le_sup'
    (f := fun k : Fin d ↦ max (∑ i : Fin d, |a i k|) (∑ i : Fin d, b i k))
    (Finset.mem_univ j)).trans (le_max_left _ _))

/-- **Equation `(3.1)` (`main.tex:179-183`)**: `ComponentwiseKhasminskiiMatrix f g a b` implies
`KhasminskiiLinearGrowth K f g` with `K = khasminskiiLinearGrowthConst a b`. -/
theorem componentwiseKhasminskiiMatrix_khasminskiiLinearGrowth {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    {a b : Fin d → Fin d → ℝ} (h : ComponentwiseKhasminskiiMatrix f g a b) :
    KhasminskiiLinearGrowth (khasminskiiLinearGrowthConst a b) f g := by
  rw [componentwiseKhasminskiiMatrix_iff] at h
  rw [khasminskiiLinearGrowth_iff]
  let K := khasminskiiLinearGrowthConst a b
  refine ⟨khasminskiiLinearGrowthConst_pos a b, fun x y ↦ ?_⟩
  have hinner : 2 * ⟪x, f x y⟫_ℝ = ∑ i : Fin d, 2 * x.ofLp i * (f x y).ofLp i := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (by simp only [Real.inner_apply]; ring)
  have hgsq : ∑ l : Fin m, ‖g x y l‖ ^ 2 = ∑ i : Fin d, ∑ l : Fin m, ((g x y l).ofLp i) ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]; exact Finset.sum_comm
  have hnorm_sq (z : EuclideanSpace ℝ (Fin d)) : ‖z‖ ^ 2 = ∑ j : Fin d, (z.ofLp j) ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hsum_le : ∑ i : Fin d, (2 * x.ofLp i * (f x y).ofLp i +
      ∑ l : Fin m, ((g x y l).ofLp i) ^ 2) ≤
      ∑ i : Fin d, (∑ j : Fin d, a i j * (x.ofLp j) ^ 2 +
        ∑ j : Fin d, b i j * (y.ofLp j) ^ 2) :=
    Finset.sum_le_sum fun i _ ↦ h.2.2 x y i
  have hswap : ∑ i : Fin d, (∑ j : Fin d, a i j * (x.ofLp j) ^ 2 +
      ∑ j : Fin d, b i j * (y.ofLp j) ^ 2) =
      (∑ j : Fin d, (∑ i : Fin d, a i j) * (x.ofLp j) ^ 2) +
        (∑ j : Fin d, (∑ i : Fin d, b i j) * (y.ofLp j) ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    conv_lhs => rhs; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
  have hax : ∑ j : Fin d, (∑ i : Fin d, a i j) * (x.ofLp j) ^ 2 ≤ K * ‖x‖ ^ 2 := by
    rw [hnorm_sq x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (Finset.sum_le_sum fun i _ ↦ le_abs_self (a i j)).trans
      (sum_abs_le_khasminskiiLinearGrowthConst a b j)
  have hby : ∑ j : Fin d, (∑ i : Fin d, b i j) * (y.ofLp j) ^ 2 ≤ K * ‖y‖ ^ 2 := by
    rw [hnorm_sq y, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (sum_b_le_khasminskiiLinearGrowthConst a b j) (sq_nonneg _)
  have hK_nn : 0 ≤ K := (khasminskiiLinearGrowthConst_pos a b).le
  have hcalc : 2 * ⟪x, f x y⟫_ℝ + ∑ l : Fin m, ‖g x y l‖ ^ 2 ≤ K * ‖x‖ ^ 2 + K * ‖y‖ ^ 2 := by
    rw [hinner, hgsq, ← Finset.sum_add_distrib]; exact hsum_le.trans (hswap ▸ add_le_add hax hby)
  linarith

/-- **Assumption 2.2** implies the Khasminskii linear growth condition `(3.1)`. -/
theorem assumption22_khasminskiiLinearGrowth {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h : Assumption22 f g) : ∃ K : ℝ, KhasminskiiLinearGrowth K f g := by
  obtain ⟨a, b, hab⟩ := assumption22_iff.mp h
  exact ⟨khasminskiiLinearGrowthConst a b,
    componentwiseKhasminskiiMatrix_khasminskiiLinearGrowth hab⟩

/-- Bridge from paper `Assumption21` (`L > 0`) to `IsLocallyLipschitzDelaySDECoeff` (`L ≥ 0`). -/
theorem Assumption21.isLocallyLipschitzDelaySDECoeff {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h : Assumption21 f g) : IsLocallyLipschitzDelaySDECoeff f g :=
  isLocallyLipschitzDelaySDECoeff_iff.mpr fun R hR ↦ by
    obtain ⟨L, hL0, hL⟩ := (assumption21_iff.mp h) R hR
    exact ⟨L, hL0.le, hL⟩

/-- Bridge from paper `KhasminskiiLinearGrowth` (`K > 0`) to
`HasKhasminskiiDelayGrowth` (`K ≥ 0`). -/
theorem KhasminskiiLinearGrowth.hasKhasminskiiDelayGrowth {d m : ℕ} {K : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h : KhasminskiiLinearGrowth K f g) : HasKhasminskiiDelayGrowth K f g :=
  hasKhasminskiiDelayGrowth_iff.mpr
    ⟨(khasminskiiLinearGrowth_iff.mp h).1.le, (khasminskiiLinearGrowth_iff.mp h).2⟩

end Equation31AndBridges

/-! ### 2. Diagonal Negativity and Exponential Perturbation Lemma -/

section MatrixStabilityHelpers

/-- Diagonal negativity remark (`main.tex:197`): `ComponentwiseKhasminskiiMatrix f g a b` and
`ConditionChangshu a b p` imply `a i i < 0` for all `i`. -/
theorem ComponentwiseKhasminskiiMatrix.diag_neg {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    {a b : Fin d → Fin d → ℝ} {p : Fin d → ℝ}
    (hmat : ComponentwiseKhasminskiiMatrix f g a b) (hcs : ConditionChangshu a b p)
    (i : Fin d) : a i i < 0 := by
  rw [componentwiseKhasminskiiMatrix_iff] at hmat
  rw [conditionChangshu_iff] at hcs
  have hsum := hcs.2 i
  have hsplit : ∑ j : Fin d, (a i j + b i j) * p j =
      a i i * p i + (∑ j ∈ Finset.univ.erase i, a i j * p j) + ∑ j : Fin d, b i j * p j := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_assoc]
  have hnonneg1 : 0 ≤ ∑ j ∈ Finset.univ.erase i, a i j * p j := Finset.sum_nonneg fun j hj ↦
    mul_nonneg (hmat.1 i j (Finset.ne_of_mem_erase hj).symm) (hcs.1 j).le
  have hnonneg2 : 0 ≤ ∑ j : Fin d, b i j * p j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hmat.2.1 i j) (hcs.1 j).le
  have hneg : a i i * p i < 0 := by linarith
  exact (mul_neg_iff.mp hneg).resolve_left (fun h ↦ (hcs.1 i).not_ge h.2.le) |>.1

/-- **Continuity perturbation `(9)` (`main.tex:201-205`)** with strict factor `2`:
for `d > 0`, `b ≥ 0`, `ConditionChangshu a b p`, and `τ : ℝ≥0`, there exists `β > 0` such that
`∑ j, (a i j + exp (β * τ) * b i j) * p j ≤ -2 * β * p i` for all `i`. -/
theorem exists_beta_of_conditionChangshu {d : ℕ} [NeZero d] {a b : Fin d → Fin d → ℝ}
    {p : Fin d → ℝ} (hb : ∀ i j, 0 ≤ b i j) (hcs : ConditionChangshu a b p) (τ : ℝ≥0) :
    ∃ β : ℝ, 0 < β ∧
      ∀ i : Fin d, ∑ j : Fin d, (a i j + Real.exp (β * (τ : ℝ)) * b i j) * p j ≤ -2 * β * p i := by
  rw [conditionChangshu_iff] at hcs
  let δi (i : Fin d) : ℝ := -(∑ j : Fin d, (a i j + b i j) * p j)
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δi
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ neg_pos.mpr (hcs.2 i)
  let Bi (i : Fin d) : ℝ := ∑ j : Fin d, b i j * p j
  let Bmax : ℝ := Finset.univ.sup' Finset.univ_nonempty Bi
  have hBmax_nn : 0 ≤ Bmax :=
    let ⟨i₀, hi₀⟩ := Finset.univ_nonempty (α := Fin d)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hb i₀ j) (hcs.1 j).le).trans (Finset.le_sup' Bi hi₀)
  let Pmax : ℝ := Finset.univ.sup' Finset.univ_nonempty p
  have hPmax_pos : 0 < Pmax :=
    let ⟨i₀, hi₀⟩ := Finset.univ_nonempty (α := Fin d); (hcs.1 i₀).trans_le (Finset.le_sup' p hi₀)
  let A : ℝ := (τ : ℝ) * Bmax + Pmax
  have hA_pos : 0 < A := add_pos_of_nonneg_of_pos (mul_nonneg τ.coe_nonneg hBmax_nn) hPmax_pos
  let β : ℝ := min (δ / (4 * A + 1)) (1 / (2 * ((τ : ℝ) + 1)))
  have hβ_pos : 0 < β :=
    lt_min (div_pos hδ_pos (by linarith)) (div_pos zero_lt_one (by linarith [τ.coe_nonneg]))
  have hβτ_le : β * (τ : ℝ) ≤ 1 / 2 := by
    have h1 : β * (τ : ℝ) ≤ (τ : ℝ) / (2 * ((τ : ℝ) + 1)) :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) τ.coe_nonneg).trans_eq (by ring)
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by linarith [τ.coe_nonneg]) zero_lt_two]; linarith [τ.coe_nonneg]
  have hexp_bound : Real.exp (β * (τ : ℝ)) - 1 ≤ 2 * (β * (τ : ℝ)) := by
    have h0 : 0 ≤ β * (τ : ℝ) := mul_nonneg hβ_pos.le τ.coe_nonneg
    have h1m : 1 - β * (τ : ℝ) ≤ Real.exp (-(β * (τ : ℝ))) := by
      linarith [Real.add_one_le_exp (-(β * (τ : ℝ)))]
    have hpos_m : 0 < 1 - β * (τ : ℝ) := by linarith
    have hexp_le : Real.exp (β * (τ : ℝ)) ≤ (1 - β * (τ : ℝ))⁻¹ := by
      rw [← inv_inv (Real.exp (β * (τ : ℝ))), ← Real.exp_neg]; exact inv_anti₀ hpos_m h1m
    have hfrac : (1 - β * (τ : ℝ))⁻¹ - 1 ≤ 2 * (β * (τ : ℝ)) := by
      rw [sub_le_iff_le_add]
      have hmul : 1 ≤ (1 + 2 * (β * (τ : ℝ))) * (1 - β * (τ : ℝ)) := by
        nlinarith [sq_nonneg (β * (τ : ℝ))]
      exact (inv_le_iff_one_le_mul₀' hpos_m).mpr (by linarith)
    linarith
  refine ⟨β, hβ_pos, fun i ↦ ?_⟩
  have hδi : δ ≤ δi i := Finset.inf'_le δi (Finset.mem_univ i)
  have hBi : Bi i ≤ Bmax := Finset.le_sup' Bi (Finset.mem_univ i)
  have hpi : p i ≤ Pmax := Finset.le_sup' p (Finset.mem_univ i)
  have hexp_nn : 0 ≤ Real.exp (β * (τ : ℝ)) - 1 := by
    linarith [Real.one_le_exp (mul_nonneg hβ_pos.le τ.coe_nonneg)]
  have hBi_nn : 0 ≤ Bi i := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hb i j) (hcs.1 j).le
  have hsplit : ∑ j : Fin d, (a i j + Real.exp (β * (τ : ℝ)) * b i j) * p j =
      (∑ j : Fin d, (a i j + b i j) * p j) + (Real.exp (β * (τ : ℝ)) - 1) * Bi i := by
    simp_rw [show ∀ j, (a i j + Real.exp (β * (τ : ℝ)) * b i j) * p j = (a i j + b i j) * p j +
      (Real.exp (β * (τ : ℝ)) - 1) * (b i j * p j) from fun _ ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  have hterm1 : (Real.exp (β * (τ : ℝ)) - 1) * Bi i ≤ 2 * (β * (τ : ℝ)) * Bmax :=
    mul_le_mul hexp_bound hBi hBi_nn (by positivity)
  have hβA : 2 * β * A ≤ δ := by
    refine (show 2 * β * A ≤ 2 * (δ / (4 * A + 1)) * A by
      nlinarith [min_le_left (δ / (4 * A + 1)) (1 / (2 * ((τ : ℝ) + 1)))]).trans ?_
    rw [mul_assoc, mul_comm (δ / (4 * A + 1)) A, ← mul_assoc, ← mul_div_assoc,
      div_le_iff₀ (by linarith)]
    nlinarith [hδ_pos.le]
  have hlin : ∑ j : Fin d, (a i j + b i j) * p j ≤ -δ := by dsimp only [δi] at hδi; linarith
  nlinarith

/-- Ngoc–Hieu form `(9)` (`main.tex:203`): `∑ j, (a i j + exp (β * τ) * b i j) * p j ≤ -β * p i`
for all `i`. -/
theorem exists_beta_nh_of_conditionChangshu {d : ℕ} [NeZero d] {a b : Fin d → Fin d → ℝ}
    {p : Fin d → ℝ} (hb : ∀ i j, 0 ≤ b i j) (hcs : ConditionChangshu a b p) (τ : ℝ≥0) :
    ∃ β : ℝ, 0 < β ∧
      ∀ i : Fin d, ∑ j : Fin d, (a i j + Real.exp (β * (τ : ℝ)) * b i j) * p j ≤ -β * p i := by
  obtain ⟨β, hβ_pos, hβ⟩ := exists_beta_of_conditionChangshu hb hcs τ
  rw [conditionChangshu_iff] at hcs
  exact ⟨β, hβ_pos, fun i ↦ (hβ i).trans (by linarith [mul_pos hβ_pos (hcs.1 i)])⟩

end MatrixStabilityHelpers

/-! ### 3. Theorem 1: Global Existence and Pathwise Uniqueness -/

section ExistenceAndUniqueness

/-- **Theorem 1 (Existence and Uniqueness, `main.tex:189-195`)**: under Assumptions 2.1 and 2.2,
bounded measurable delay `τf`, and bounded `ℱ 0`-measurable initial history `ξ`, there exists a
strongly `ℱ`-predictable global strong solution `X`, and any two strong solutions are
`P`-indistinguishable. -/
theorem theorem1_exists_unique {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ B l t ω))
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h21 : Assumption21 f g) (h22 : Assumption22 f g) :
    (∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsStronglyPredictable ℱ X ∧ IsMultiBrownianDelaySDESolution hB τf ξ f g X) ∧
    (∀ X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsMultiBrownianDelaySDESolution hB τf ξ f g X →
      IsMultiBrownianDelaySDESolution hB τf ξ f g Y →
      X ≡ᵐ[P] Y) := by
  have := hB.isProbabilityMeasure
  have hξ_lp : MemLp ξ 2 P := hξ.memLp
  rw [boundedDelay_iff] at hτf
  rw [boundedInitialHistory_iff] at hξ
  obtain ⟨K, hkh⟩ := assumption22_khasminskiiLinearGrowth h22
  have hloc := h21.isLocallyLipschitzDelaySDECoeff
  refine ⟨exists_isMultiBrownianDelaySDESolution_of_khasminskii hcB hτf.1
    (fun s ↦ (hτf.2 s).1) ξ hξ.1 hξ_lp hloc hkh.hasKhasminskiiDelayGrowth,
    fun X Y hX hY ↦ isMultiBrownianDelaySDESolution_indist_of_locallyLipschitz hcB hτf.1
      (fun s ↦ (hτf.2 s).1) hξ.1 hloc hX hY⟩

end ExistenceAndUniqueness

/-! ### 4. Theorem 1: Mean Square Exponential Stability -/

section MSESHelpers

private lemma coordSq_contDiff {d : ℕ} (i : Fin d) :
    ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin d) ↦ (z.ofLp i) ^ 2) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
  exact (L.contDiff (n := 2)).pow 2

private lemma fderiv_coordSq {d : ℕ} (i : Fin d) (z v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (y.ofLp i) ^ 2) z v =
      2 * z.ofLp i * v.ofLp i := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
  have hL : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y.ofLp i) ^ 2)
      (((2 : ℝ) * z.ofLp i) • L) z := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have heq : (fun h : EuclideanSpace ℝ (Fin d) ↦
        ((z + h).ofLp i) ^ 2 - (z.ofLp i) ^ 2 - (((2 : ℝ) * z.ofLp i) • L) h) =
        fun h ↦ (h.ofLp i) ^ 2 := by
      ext h; change (z.ofLp i + h.ofLp i) ^ 2 - (z.ofLp i) ^ 2 - (2 * z.ofLp i) * h.ofLp i =
        (h.ofLp i) ^ 2; ring
    rw [heq, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    have h1 : |h.ofLp i| ≤ ‖h‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le h i
    calc h.ofLp i * h.ofLp i ≤ |h.ofLp i| * |h.ofLp i| := by
          simpa only [← abs_mul] using le_abs_self (h.ofLp i * h.ofLp i)
      _ ≤ c * ‖h‖ := mul_le_mul (h1.trans hh.le) h1 (abs_nonneg _) hc.le
  rw [hL.fderiv, smul_apply, smul_eq_mul]
  change (2 * z.ofLp i) * v.ofLp i = 2 * z.ofLp i * v.ofLp i; ring

private lemma fderiv_fderiv_coordSq {d : ℕ} (i : Fin d) (z v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (y.ofLp i) ^ 2)) z v v =
      2 * (v.ofLp i) ^ 2 := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
  let B0 : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    { toFun := fun y ↦ (2 * y.ofLp i) • L
      map_add' := fun _ _ ↦ by ext w; simp; ring
      map_smul' := fun _ _ ↦ by ext w; simp; ring }
  let B : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    B0.mkContinuous 2 fun y ↦ by
      dsimp only [B0, LinearMap.coe_mk, AddHom.coe_mk]
      have hLn : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        rw [one_mul]; exact PiLp.norm_apply_le w i
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (mul_le_mul_of_nonneg_left hLn (by positivity)).trans (by
        simpa [mul_one, Real.norm_eq_abs] using
          mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y i) (by norm_num : (0 : ℝ) ≤ 2))
  have heq : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (y.ofLp i) ^ 2) = fun y ↦ B y := by
    ext y w; exact fderiv_coordSq i y w
  rw [heq, B.hasFDerivAt.fderiv]
  change (2 * v.ofLp i) * v.ofLp i = 2 * (v.ofLp i) ^ 2; ring

private lemma coord_sq_le_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (x.ofLp i) ^ 2 ≤ ‖x‖ ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using
    pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le x i) 2

private lemma isStronglyPredictable_exp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒢 : Filtration ℝ≥0 mΩ) (β : ℝ) :
    IsStronglyPredictable 𝒢 (fun (s : ℝ≥0) (_ : Ω) ↦ Real.exp (β * (s : ℝ))) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
  exact (Real.continuous_exp.comp
    (continuous_const.mul NNReal.continuous_coe)).stronglyMeasurable.comp_measurable
    𝒢.measurable_fst_predictable

private lemma coord_sq_le_R_sq_of_le_stopping {d : ℕ} {Ω : Type*} {τ : ℝ≥0}
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    {X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {R M : ℝ} (hMR : M ≤ R) (hξ_bd : ∀ ω, ‖ξ ω‖ ≤ M)
    {τR : Ω → WithTop ℝ≥0}
    (hτR_bd : ∀ ω (s : ℝ≥0), (0 : WithTop ℝ≥0) < s → (s : WithTop ℝ≥0) ≤ τR ω → ‖X' s ω‖ ≤ R)
    {ω : Ω} (h0 : X' 0 ω = ξ ω (clampDelayTime τ 0)) {s : ℝ≥0} (hle : (s : WithTop ℝ≥0) ≤ τR ω)
    (i : Fin d) : ((X' s ω).ofLp i) ^ 2 ≤ R ^ 2 := by
  refine (coord_sq_le_norm_sq _ i).trans ?_
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hs0
  · rw [h0]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (((ξ ω).norm_coe_le_norm _).trans ((hξ_bd ω).trans hMR)) 2
  · exact pow_le_pow_left₀ (norm_nonneg _) (hτR_bd ω s (WithTop.coe_lt_coe.mpr hs0) hle) 2

private lemma gated_state_delay_norm_le {d : ℕ} {Ω : Type*} {τ : ℝ≥0} {τf : ℝ≥0 → ℝ}
    (hτf_nn : ∀ s, 0 ≤ τf s) {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    {X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX'_cont : ∀ ω, Continuous (fun t ↦ X' t ω))
    {R : ℝ} {τR : Ω → WithTop ℝ≥0}
    (hτR_zero : ∀ ω, (0 : WithTop ℝ≥0) < τR ω → ‖ξ ω‖ < R ∧ X' 0 ω = ξ ω (clampDelayTime τ 0))
    (hτR_bd : ∀ ω (s : ℝ≥0), (0 : WithTop ℝ≥0) < s → (s : WithTop ℝ≥0) ≤ τR ω → ‖X' s ω‖ ≤ R)
    (s : ℝ≥0) (ω : Ω) (hs0 : 0 < s) (hsτ : (s : WithTop ℝ≥0) ≤ τR ω) :
    ‖X' s ω‖ ≤ R ∧ ‖delayPredictableSample τf ξ X' s ω‖ ≤ R := by
  have hτpos : (0 : WithTop ℝ≥0) < τR ω := (WithTop.coe_lt_coe.mpr hs0).trans_le hsτ
  have hX_bd : ∀ u ≤ s, ‖X' u ω‖ ≤ R := fun u hu ↦ by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ u) with rfl | hu0
    · rw [(hτR_zero ω hτpos).2]; exact ((ξ ω).norm_coe_le_norm _).trans (hτR_zero ω hτpos).1.le
    · exact hτR_bd ω u (WithTop.coe_lt_coe.mpr hu0) ((WithTop.coe_le_coe.mpr hu).trans hsτ)
  refine ⟨hX_bd s le_rfl, ?_⟩
  rw [delayPredictableSample_eq_of_continuous (hX'_cont ω) s]
  exact norm_extendedDelayPath_le (hτR_zero ω hτpos).1.le hX_bd (sub_le_self _ (hτf_nn s))

private lemma coe_untopA (x : ℝ≥0) : (x : WithTop ℝ≥0).untopA = x := WithTop.untopD_coe _ _

private lemma norm_stoppedProcess_le_of_bd {d : ℕ} {Ω : Type*} {τ : ℝ≥0}
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    {X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {R M : ℝ} (hMR : M ≤ R) (hξ_bd : ∀ ω, ‖ξ ω‖ ≤ M)
    {τR : Ω → WithTop ℝ≥0}
    (hτR_bd : ∀ ω (s : ℝ≥0), (0 : WithTop ℝ≥0) < s → (s : WithTop ℝ≥0) ≤ τR ω → ‖X' s ω‖ ≤ R)
    {ω : Ω} (h0 : X' 0 ω = ξ ω (clampDelayTime τ 0)) (u : ℝ≥0) :
    ‖MeasureTheory.stoppedProcess X' τR u ω‖ ≤ R := by
  have hAt (v : ℝ≥0) (hv : (v : WithTop ℝ≥0) ≤ τR ω) : ‖X' v ω‖ ≤ R := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ v) with rfl | hv0
    · rw [h0]; exact ((ξ ω).norm_coe_le_norm _).trans ((hξ_bd ω).trans hMR)
    · exact hτR_bd ω v (WithTop.coe_lt_coe.mpr hv0) hv
  rcases le_total (u : WithTop ℝ≥0) (τR ω) with hle | hge
  · rw [stoppedProcess_eq_of_le hle]; exact hAt u hle
  · cases hτ : τR ω with
    | top => exact absurd hτ (ne_top_of_le_ne_top WithTop.coe_ne_top hge)
    | coe v => rw [stoppedProcess_eq_of_ge hge, hτ, coe_untopA]; exact hAt v (hτ ▸ le_rfl)

private lemma integrable_prod_Ioc_of_predictable_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} {r t : ℝ≥0}
    {F : ℝ≥0 → Ω → ℝ} (hF : IsStronglyPredictable 𝒢 F) {C : ℝ} (hC_nn : 0 ≤ C)
    (hbd : ∀ u ∈ Set.Ioc r t, ∀ ω, ‖F u ω‖ ≤ C) :
    Integrable (Function.uncurry F) ((nnvolume.restrict (Set.Ioc r t)).prod P) := by
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc r t)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  refine (integrable_const C).mono (hF.mono 𝒢.predictable_le_prod).aestronglyMeasurable ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := P)).ae
    (ae_restrict_mem measurableSet_Ioc)] with ⟨u, ω⟩ hu
  rw [Real.norm_of_nonneg hC_nn]; exact hbd u hu ω

private def wTrunc {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τR : Ω → WithTop ℝ≥0) (X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (β : ℝ) (i : Fin d) (t : ℝ≥0) : ℝ :=
  ∫ ω, (if (t : WithTop ℝ≥0) ≤ τR ω then
    Real.exp (β * (t : ℝ)) * ((X' t ω).ofLp i) ^ 2 else 0) ∂P

private lemma wTrunc_nonneg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (τR : Ω → WithTop ℝ≥0) (X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (β : ℝ) (i : Fin d) (t : ℝ≥0) : 0 ≤ wTrunc P τR X' β i t :=
  integral_nonneg fun _ ↦ by split_ifs <;> positivity

private lemma isStronglyPredictable_X'_of_continuous {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ}
    {X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX'_ad : Adapted 𝒢 X') (hX'_cont : ∀ ω, Continuous (fun t ↦ X' t ω)) :
    IsStronglyPredictable 𝒢 X' := by
  have heq : X' = predictableLeftSample X' := by
    funext s ω; exact (predictableLeftSample_eq_of_continuous (hX'_cont ω) s).symm
  rw [heq]
  exact isStronglyPredictable_predictableLeftSample fun t ↦ (hX'_ad t).stronglyMeasurable

private lemma wTrunc_integrand_integrable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} {τ : ℝ≥0}
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    {X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX'_ad : Adapted 𝒢 X')
    (hX'_cont : ∀ ω, Continuous (fun t ↦ X' t ω))
    (hX'0_ae : ∀ᵐ ω ∂P, X' 0 ω = ξ ω (clampDelayTime τ 0)) {R M : ℝ} (hMR : M ≤ R)
    (hξ_bd : ∀ ω, ‖ξ ω‖ ≤ M) {τR : Ω → WithTop ℝ≥0} (hτR_st : IsStoppingTime 𝒢 τR)
    (hτR_bd : ∀ ω (s : ℝ≥0), (0 : WithTop ℝ≥0) < s → (s : WithTop ℝ≥0) ≤ τR ω → ‖X' s ω‖ ≤ R)
    (β : ℝ) (i : Fin d) (t : ℝ≥0) :
    Integrable (fun ω ↦ if (t : WithTop ℝ≥0) ≤ τR ω then
      Real.exp (β * (t : ℝ)) * ((X' t ω).ofLp i) ^ 2 else 0) P := by
  have hX'_pred := isStronglyPredictable_X'_of_continuous hX'_ad hX'_cont
  let F : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.exp (β * (s : ℝ)) * ((X' s ω).ofLp i) ^ 2
  have hF_pred : IsStronglyPredictable 𝒢 F := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
    exact (isStronglyPredictable_exp 𝒢 β).mul
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable hX'_pred).pow 2)
  have hsm : StronglyMeasurable (fun ω ↦ if (t : WithTop ℝ≥0) ≤ τR ω then F t ω else 0) :=
    ((hF_pred.ite_le hτR_st).stronglyAdapted t).mono (𝒢.le t)
  refine (integrable_const (Real.exp (β * (t : ℝ)) * R ^ 2)).mono hsm.aestronglyMeasurable ?_
  filter_upwards [hX'0_ae] with ω h0
  rw [Real.norm_of_nonneg (by split_ifs <;> positivity), Real.norm_of_nonneg (by positivity)]
  split_ifs with hle
  · exact mul_le_mul_of_nonneg_left
      (coord_sq_le_R_sq_of_le_stopping hMR hξ_bd hτR_bd h0 hle i) (Real.exp_pos _).le
  · positivity

private lemma wTrunc_continuousWithinAt_Iic {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} {τ : ℝ≥0}
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    {X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX'_ad : Adapted 𝒢 X')
    (hX'_cont : ∀ ω, Continuous (fun t ↦ X' t ω))
    (hX'0_ae : ∀ᵐ ω ∂P, X' 0 ω = ξ ω (clampDelayTime τ 0)) {R M : ℝ} (hMR : M ≤ R)
    (hξ_bd : ∀ ω, ‖ξ ω‖ ≤ M) {τR : Ω → WithTop ℝ≥0} (hτR_st : IsStoppingTime 𝒢 τR)
    (hτR_bd : ∀ ω (s : ℝ≥0), (0 : WithTop ℝ≥0) < s → (s : WithTop ℝ≥0) ≤ τR ω → ‖X' s ω‖ ≤ R)
    {β : ℝ} (hβ : 0 < β) (i : Fin d) (t : ℝ≥0) :
    ContinuousWithinAt (wTrunc P τR X' β i) (Set.Iic t) t := by
  let F : ℝ≥0 → Ω → ℝ := fun s ω ↦
    if (s : WithTop ℝ≥0) ≤ τR ω then Real.exp (β * (s : ℝ)) * ((X' s ω).ofLp i) ^ 2 else 0
  have hmeas : ∀ᶠ s in 𝓝[Set.Iic t] t, AEStronglyMeasurable (F s) P :=
    Eventually.of_forall fun s ↦
      (wTrunc_integrand_integrable hX'_ad hX'_cont hX'0_ae hMR hξ_bd hτR_st hτR_bd β i s).1
  have hbd : ∀ᶠ s in 𝓝[Set.Iic t] t, ∀ᵐ ω ∂P, ‖F s ω‖ ≤ Real.exp (β * (t : ℝ)) * R ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [hX'0_ae] with ω h0
    rw [Real.norm_of_nonneg (by dsimp [F]; split_ifs <;> positivity)]
    dsimp only [F]
    split_ifs with hle
    · exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (NNReal.coe_le_coe.mpr hs) hβ.le))
        (coord_sq_le_R_sq_of_le_stopping hMR hξ_bd hτR_bd h0 hle i) (sq_nonneg _)
        (Real.exp_pos _).le
    · positivity
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun s ↦ F s ω) (𝓝[Set.Iic t] t) (𝓝 (F t ω)) := by
    filter_upwards with ω
    by_cases hle : (t : WithTop ℝ≥0) ≤ τR ω
    · have hcont_g : Continuous (fun s : ℝ≥0 ↦
          Real.exp (β * (s : ℝ)) * ((X' s ω).ofLp i) ^ 2) :=
        (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
          (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp (hX'_cont ω)).pow 2)
      exact (hcont_g.continuousWithinAt (s := Set.Iic t) (x := t)).congr
        (fun s hs ↦ by
          have hs' : (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hs
          dsimp only [F]; exact ite_eq_left (hs'.trans hle))
        (by dsimp only [F]; exact ite_eq_left hle)
    · have hlt : τR ω < (t : WithTop ℝ≥0) := lt_of_not_ge hle
      obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
      have hev : ∀ᶠ s in 𝓝[Set.Iic t] t, F s ω = 0 := by
        filter_upwards [nhdsWithin_le_nhds
          (isOpen_Ioi.mem_nhds (WithTop.coe_lt_coe.mp (hu ▸ hlt)))] with s hs
        exact ite_eq_right (by rw [← hu, not_le, WithTop.coe_lt_coe]; exact hs)
      rw [show F t ω = 0 from ite_eq_right hle]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Real.exp (β * (t : ℝ)) * R ^ 2)
    hmeas hbd (integrable_const _) hlim

private lemma wTrunc_eventually_lt_of_right {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} {τ : ℝ≥0}
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    {X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX'_ad : Adapted 𝒢 X')
    (hX'_cont : ∀ ω, Continuous (fun t ↦ X' t ω))
    (hX'0_ae : ∀ᵐ ω ∂P, X' 0 ω = ξ ω (clampDelayTime τ 0)) {R M : ℝ} (hMR : M ≤ R)
    (hξ_bd : ∀ ω, ‖ξ ω‖ ≤ M) {τR : Ω → WithTop ℝ≥0} (hτR_st : IsStoppingTime 𝒢 τR)
    (hτR_bd : ∀ ω (s : ℝ≥0), (0 : WithTop ℝ≥0) < s → (s : WithTop ℝ≥0) ≤ τR ω → ‖X' s ω‖ ≤ R)
    {β : ℝ} (hβ : 0 < β) (i : Fin d) (t : ℝ≥0) {B : ℝ} (hB_lt : wTrunc P τR X' β i t < B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ≥0, t ≤ s → (s : ℝ) < (t : ℝ) + δ → wTrunc P τR X' β i s < B := by
  have hX'_pred := isStronglyPredictable_X'_of_continuous hX'_ad hX'_cont
  let U : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (t : WithTop ℝ≥0) ≤ τR ω then
    Real.exp (β * (s : ℝ)) * min (R ^ 2) (((X' s ω).ofLp i) ^ 2) else 0
  have hU_nn (s : ℝ≥0) (ω : Ω) : 0 ≤ U s ω := by dsimp only [U]; split_ifs <;> positivity
  have hU_int (s : ℝ≥0) : Integrable (U s) P := by
    have hF_pred : IsStronglyPredictable 𝒢
        (fun s ω ↦ Real.exp (β * (s : ℝ)) * min (R ^ 2) (((X' s ω).ofLp i) ^ 2)) := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
      exact (isStronglyPredictable_exp 𝒢 β).mul ((continuous_const.min continuous_id
        ).comp_stronglyMeasurable
          (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable hX'_pred).pow
            2))
    have hsm : StronglyMeasurable (U s) := by
      have hset : MeasurableSet[𝒢 t] {ω | (t : WithTop ℝ≥0) ≤ τR ω} := by
        simpa only [Set.compl_ofPred, not_lt] using (hτR_st.measurableSet_lt t).compl
      exact (StronglyMeasurable.ite (𝒢.mono (le_max_left t s) _ hset)
        (((hF_pred.stronglyAdapted s).mono le_rfl).mono (𝒢.mono (le_max_right t s)))
        stronglyMeasurable_const).mono (𝒢.le (max t s))
    refine (integrable_const (Real.exp (β * (s : ℝ)) * R ^ 2)).mono hsm.aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hU_nn s ω), Real.norm_of_nonneg (by positivity)]
    dsimp only [U]; split_ifs
    · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le
    · positivity
  have hU_t : ∫ ω, U t ω ∂P = wTrunc P τR X' β i t := integral_congr_ae (hX'0_ae.mono fun ω h0 ↦ by
    dsimp only [U]; split_ifs with hle
    · rw [min_eq_right (coord_sq_le_R_sq_of_le_stopping hMR hξ_bd hτR_bd h0 hle i)]
    · rfl)
  have htend : Tendsto (fun s : ℝ≥0 ↦ ∫ ω, U s ω ∂P) (𝓝[Set.Icc t (t + 1)] t)
      (𝓝 (wTrunc P τR X' β i t)) := by
    rw [← hU_t]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ Real.exp (β * ((t + 1 : ℝ≥0) : ℝ)) * R ^ 2)
      (Eventually.of_forall fun s ↦ (hU_int s).1) ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      refine .of_forall fun ω ↦ ?_
      rw [Real.norm_of_nonneg (hU_nn s ω)]
      dsimp only [U]; split_ifs
      · exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (NNReal.coe_le_coe.mpr hs.2) hβ.le)) (min_le_left _ _)
          (le_min (sq_nonneg R) (sq_nonneg _)) (Real.exp_pos _).le
      · positivity
    · filter_upwards with ω
      by_cases hle : (t : WithTop ℝ≥0) ≤ τR ω
      · have hcont : Continuous (fun s : ℝ≥0 ↦
            Real.exp (β * (s : ℝ)) * min (R ^ 2) (((X' s ω).ofLp i) ^ 2)) :=
          (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
            (continuous_const.min (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
              (hX'_cont ω)).pow 2))
        exact hcont.continuousWithinAt.congr (fun _ _ ↦ ite_eq_left hle) (ite_eq_left hle)
      · rw [show U t ω = 0 from ite_eq_right hle,
          show (fun s : ℝ≥0 ↦ U s ω) = fun _ ↦ 0 from funext fun _ ↦ ite_eq_right hle]
        exact tendsto_const_nhds
  obtain ⟨δ₀, hδ₀, hball⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp htend (B - wTrunc P τR X' β i t) (sub_pos.mpr hB_lt)
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun s hts hsu ↦ ?_⟩
  have hs_le1 : s ≤ t + 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one]; linarith [min_le_right δ₀ 1]
  have hdist : dist s t < δ₀ := by
    rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))]
    linarith [min_le_left δ₀ 1]
  have hUs_lt : ∫ ω, U s ω ∂P < B := by
    have hd := hball ⟨hts, hs_le1⟩ hdist; rw [Real.dist_eq, abs_lt] at hd; linarith
  have hw_le : wTrunc P τR X' β i s ≤ ∫ ω, U s ω ∂P :=
    integral_mono_ae (wTrunc_integrand_integrable hX'_ad hX'_cont hX'0_ae hMR hξ_bd hτR_st
      hτR_bd β i s) (hU_int s) (hX'0_ae.mono fun ω h0 ↦ by
      dsimp only [U]; split_ifs with hsτ htτ
      · rw [min_eq_right (coord_sq_le_R_sq_of_le_stopping hMR hξ_bd hτR_bd h0 hsτ i)]
      · exact absurd ((WithTop.coe_le_coe.mpr hts).trans hsτ) htτ
      · positivity
      · exact le_rfl)
  exact hw_le.trans_lt hUs_lt

private lemma delay_sq_integrand_integrable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} {τ : ℝ≥0} {τf : ℝ≥0 → ℝ}
    (hτf : BoundedDelay τ τf) {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ_meas : StronglyMeasurable[𝒢 0] ξ) {X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX'_ad : Adapted 𝒢 X') (hX'_cont : ∀ ω, Continuous (fun t ↦ X' t ω)) {R : ℝ}
    {τR : Ω → WithTop ℝ≥0} (hτR_st : IsStoppingTime 𝒢 τR)
    (hτR_zero : ∀ ω, (0 : WithTop ℝ≥0) < τR ω → ‖ξ ω‖ < R ∧ X' 0 ω = ξ ω (clampDelayTime τ 0))
    (hτR_bd : ∀ ω (s : ℝ≥0), (0 : WithTop ℝ≥0) < s → (s : WithTop ℝ≥0) ≤ τR ω → ‖X' s ω‖ ≤ R)
    (β : ℝ) (s : ℝ≥0) (hs0 : 0 < s) (j : Fin d) :
    Integrable (fun ω ↦ if (s : WithTop ℝ≥0) ≤ τR ω then
      Real.exp (β * (s : ℝ)) * ((delayPredictableSample τf ξ X' s ω).ofLp j) ^ 2 else 0) P := by
  have hτf_bd := (boundedDelay_iff.mp hτf).2
  have hD_pred := isStronglyPredictable_delayPredictableSample
    (boundedDelay_iff.mp hτf).1 (fun u ↦ (hτf_bd u).1) hξ_meas hX'_ad
  let H_un : ℝ≥0 → Ω → ℝ := fun u ω ↦
    Real.exp (β * (u : ℝ)) * ((delayPredictableSample τf ξ X' u ω).ofLp j) ^ 2
  have hH_pred : IsStronglyPredictable 𝒢 H_un := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
    exact (isStronglyPredictable_exp 𝒢 β).mul
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_stronglyMeasurable hD_pred).pow 2)
  have hsm : StronglyMeasurable (fun ω ↦ if (s : WithTop ℝ≥0) ≤ τR ω then H_un s ω else 0) :=
    ((hH_pred.ite_le hτR_st).stronglyAdapted s).mono (𝒢.le s)
  refine (integrable_const (Real.exp (β * (s : ℝ)) * R ^ 2)).mono hsm.aestronglyMeasurable
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by split_ifs <;> positivity), Real.norm_of_nonneg (by positivity)]
  split_ifs with hsτ
  · exact mul_le_mul_of_nonneg_left ((coord_sq_le_norm_sq _ j).trans (pow_le_pow_left₀
      (norm_nonneg _) (gated_state_delay_norm_le (fun u ↦ (hτf_bd u).1) hX'_cont hτR_zero
        hτR_bd s ω hs0 hsτ).2 2)) (Real.exp_pos _).le
  · positivity

private lemma delay_sq_integral_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} {τ : ℝ≥0} {τf : ℝ≥0 → ℝ}
    (hτf : BoundedDelay τ τf) {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ_meas : StronglyMeasurable[𝒢 0] ξ) {X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX'_ad : Adapted 𝒢 X') (hX'_cont : ∀ ω, Continuous (fun t ↦ X' t ω))
    (hX'0_ae : ∀ᵐ ω ∂P, X' 0 ω = ξ ω (clampDelayTime τ 0)) {R M : ℝ} (hMR : M ≤ R)
    (hξ_bd : ∀ ω, ‖ξ ω‖ ≤ M) {τR : Ω → WithTop ℝ≥0} (hτR_st : IsStoppingTime 𝒢 τR)
    (hτR_zero : ∀ ω, (0 : WithTop ℝ≥0) < τR ω → ‖ξ ω‖ < R ∧ X' 0 ω = ξ ω (clampDelayTime τ 0))
    (hτR_bd : ∀ ω (s : ℝ≥0), (0 : WithTop ℝ≥0) < s → (s : WithTop ℝ≥0) ≤ τR ω → ‖X' s ω‖ ≤ R)
    {β : ℝ} (hβ : 0 < β) {C' : ℝ} {p : Fin d → ℝ} (hM_lt : ∀ j, M ^ 2 < C' * p j)
    (s : ℝ≥0) (hs0 : 0 < s) (j : Fin d) :
    ∫ ω, (if (s : WithTop ℝ≥0) ≤ τR ω then
      Real.exp (β * (s : ℝ)) * ((delayPredictableSample τf ξ X' s ω).ofLp j) ^ 2 else 0) ∂P ≤
      Real.exp (β * (τ : ℝ)) *
        (if (s : ℝ) - τf s ≤ 0 then C' * p j
         else wTrunc P τR X' β j (((s : ℝ) - τf s).toNNReal)) := by
  have hτf_bd := (boundedDelay_iff.mp hτf).2
  have hLHS_int := delay_sq_integrand_integrable (P := P) hτf hξ_meas hX'_ad hX'_cont hτR_st
    hτR_zero hτR_bd β s hs0 j
  by_cases hs_del : (s : ℝ) - τf s ≤ 0
  · rw [ite_eq_left hs_del]
    have hexp_le : Real.exp (β * (s : ℝ)) ≤ Real.exp (β * (τ : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [(hτf_bd s).2]) hβ.le)
    have h_rhs : ∫ _ : Ω, Real.exp (β * (τ : ℝ)) * (C' * p j) ∂P =
        Real.exp (β * (τ : ℝ)) * (C' * p j) := by simp [integral_const]
    refine (integral_mono hLHS_int
      (integrable_const (Real.exp (β * (τ : ℝ)) * (C' * p j))) fun ω ↦ ?_).trans_eq h_rhs
    have h1 : ‖delayPredictableSample τf ξ X' s ω‖ ≤ M := by
      rw [delayPredictableSample_apply, ite_eq_left hs_del]
      exact ((ξ ω).norm_coe_le_norm _).trans (hξ_bd ω)
    have hns : ((delayPredictableSample τf ξ X' s ω).ofLp j) ^ 2 ≤ C' * p j :=
      ((coord_sq_le_norm_sq _ j).trans (pow_le_pow_left₀ (norm_nonneg _) h1 2)).trans (hM_lt j).le
    split_ifs
    · exact mul_le_mul hexp_le hns (sq_nonneg _) (Real.exp_pos _).le
    · exact mul_nonneg (Real.exp_pos _).le ((sq_nonneg M).trans (hM_lt j).le)
  · rw [ite_eq_right hs_del]
    let u : ℝ≥0 := ((s : ℝ) - τf s).toNNReal
    have hu_coe : (u : ℝ) = (s : ℝ) - τf s := Real.coe_toNNReal _ (le_of_not_ge hs_del)
    have hu_le : u ≤ s := Real.toNNReal_le_iff_le_coe.mpr (by linarith [(hτf_bd s).1])
    have hexp_le : Real.exp (β * (s : ℝ)) ≤ Real.exp (β * (u : ℝ)) * Real.exp (β * (τ : ℝ)) := by
      rw [← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [(hτf_bd s).2]) hβ.le)
    have hRHS_int := (wTrunc_integrand_integrable hX'_ad hX'_cont hX'0_ae hMR hξ_bd hτR_st
      hτR_bd β j u).const_mul (Real.exp (β * (τ : ℝ)))
    refine (integral_mono hLHS_int hRHS_int fun ω ↦ ?_).trans_eq (integral_const_mul _ _)
    rw [delayPredictableSample_eq_of_continuous (hX'_cont ω) s,
      extendedDelayPath_of_pos _ _ (lt_of_not_ge hs_del)]
    split_ifs with hsτ huτ
    · rw [← mul_assoc, mul_comm (Real.exp (β * (τ : ℝ))) (Real.exp (β * (u : ℝ)))]
      exact mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
    · exact absurd ((WithTop.coe_le_coe.mpr hu_le).trans hsτ) huτ
    · positivity
    · exact mul_nonneg (Real.exp_pos _).le le_rfl

private lemma stopped_wTrunc_sub_le {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ B l t ω)) {τ : ℝ≥0} {τf : ℝ≥0 → ℝ}
    (hτf : BoundedDelay τ τf) {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ_meas : StronglyMeasurable[ℱ 0] ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (hloc : IsLocallyLipschitzDelaySDECoeff f g) {a b : Fin d → Fin d → ℝ}
    (hmat : ComponentwiseKhasminskiiMatrix f g a b) {p : Fin d → ℝ}
    {X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX'_ad : Adapted (ℱ.ambientNullAugmentation P) X')
    (hX'_cont : ∀ ω, Continuous (fun t ↦ X' t ω))
    (hX'_sol : IsMultiBrownianDelaySDESolution hB.ambientNullAugmentation τf ξ f g X')
    {R M : ℝ} (hR : 0 < R) (hMR : M ≤ R) (hξ_bd : ∀ ω, ‖ξ ω‖ ≤ M) (τR : Ω → WithTop ℝ≥0)
    (hτR_st : IsStoppingTime (ℱ.ambientNullAugmentation P) τR)
    (hτR_zero : ∀ ω, (0 : WithTop ℝ≥0) < τR ω → ‖ξ ω‖ < R ∧ X' 0 ω = ξ ω (clampDelayTime τ 0))
    (hτR_bd : ∀ ω (s : ℝ≥0), (0 : WithTop ℝ≥0) < s → (s : WithTop ℝ≥0) ≤ τR ω → ‖X' s ω‖ ≤ R)
    {β : ℝ} (hβ : 0 < β) {C' : ℝ} (hM_lt : ∀ j, M ^ 2 < C' * p j)
    (i : Fin d) {r t : ℝ≥0} (hrt : r ≤ t) :
    ∃ φ : ℝ≥0 → ℝ, IntegrableOn φ (Set.Ioc r t) nnvolume ∧
      wTrunc P τR X' β i t - wTrunc P τR X' β i r ≤ ∫ u in Set.Ioc r t, φ u ∂nnvolume ∧
      ∀ u ∈ Set.Ioc r t, φ u ≤ β * wTrunc P τR X' β i u +
        ∑ j : Fin d, a i j * wTrunc P τR X' β j u +
        ∑ j : Fin d, b i j * (Real.exp (β * (τ : ℝ)) *
          (if (u : ℝ) - τf u ≤ 0 then C' * p j
           else wTrunc P τR X' β j (((u : ℝ) - τf u).toNNReal))) := by
  classical
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB' : IsFilteredIndepPreBrownian 𝒢 B P := hB.ambientNullAugmentation
  have hξ_meas' : StronglyMeasurable[𝒢 0] ξ := hξ_meas.mono (ℱ.le_ambientNullAugmentation P 0)
  have hX'0_ae := hX'_sol.zero_ae_eq
  have hτf_meas : Measurable τf := (boundedDelay_iff.mp hτf).1
  have hτf_nonneg : ∀ s, 0 ≤ τf s := fun s ↦ ((boundedDelay_iff.mp hτf).2 s).1
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (z.ofLp i) ^ 2
  have hF : ContDiff ℝ 2 F := coordSq_contDiff i
  let σ_c : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun l s ω ↦
    g (predictableLeftSample X' s ω) (delayPredictableSample τf ξ X' s ω) l
  let b_c : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦
    f (X' s ω) (extendedDelayPath (ξ ω) (fun v ↦ X' v ω) ((s : ℝ) - τf s))
  let U : ℝ≥0 → Ω → ℝ := fun s ω ↦ ((X' s ω).ofLp i) ^ 2
  let η : Fin m → ℝ≥0 → Ω → ℝ := fun l s ω ↦ fderiv ℝ F (predictableLeftSample X' s ω) (σ_c l s ω)
  let b_U : ℝ≥0 → Ω → ℝ := fun s ω ↦ fderiv ℝ F (X' s ω) (b_c s ω) +
    (1 / 2) * ∑ l : Fin m, fderiv ℝ (fderiv ℝ F) (X' s ω) (σ_c l s ω) (σ_c l s ω)
  have hito1 := hB'.ito_formula_contDiff_vector hcB hF (T := t) hX'_ad (.of_forall hX'_cont)
    hX'_sol.locallyBrownianIntegrable (fun j ↦ hX'_sol.ae_integrableOn j t) fun j ↦ by
      filter_upwards [hX'0_ae, hX'_sol.ae_eq_decomp j] with ω h0 hdec s _
      rw [h0]; exact hdec s
  have hA_pred : IsStronglyPredictable 𝒢 (fun (s : ℝ≥0) (_ : Ω) ↦ β * (s : ℝ)) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
    exact (continuous_const.mul NNReal.continuous_coe).stronglyMeasurable.comp_measurable
      𝒢.measurable_fst_predictable
  have hη_loc (l : Fin m) : LocallyBrownianIntegrable 𝒢 P (η l) :=
    locallyBrownianIntegrable_fderiv_comp hF hX'_ad (.of_forall hX'_cont)
      (hX'_sol.locallyBrownianIntegrable l)
  have hbU_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b_U s ω) (Set.Iic t) nnvolume := by
    filter_upwards [ae_all_iff.mpr fun j ↦ hX'_sol.ae_integrableOn j t,
      ae_all_iff.mpr fun l ↦ ae_all_iff.mpr fun j ↦
        (hX'_sol.locallyBrownianIntegrable l j).ae_memLp] with ω hbω hσlp
    exact integrableOn_vector_ito_drift hF (hX'_cont ω) hbω fun l j ↦ by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hσlp l j t
  have hito2 := hB'.ito_formula_exp_drift_mul_multiSemimartingale_predictable hcB (T := t)
    (a := fun _ _ ↦ β) (U := U) (b := b_U)
    hA_pred (.of_forall fun _ ↦ continuous_const.mul NNReal.continuous_coe)
    (fun s ↦ ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).pow 2).measurable.comp (hX'_ad s))
    (.of_forall fun ω ↦ ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp (hX'_cont ω)).pow 2)
    hη_loc (.of_forall fun _ ↦ integrableOn_const (hs := by
      rw [nnvolume_Iic]; exact ENNReal.coe_ne_top))
    hbU_int (.of_forall fun _ s _ ↦ by
      simp [Measure.real_def, nnvolume_Iic, ENNReal.coe_toReal, mul_comm])
    (hito1.mono fun _ h s hs ↦ by
      have hs' := h s hs; dsimp only [U, b_U, η, σ_c, b_c, F] at hs' ⊢; linarith)
  let η_exp : Fin m → ℝ≥0 → Ω → ℝ := fun l s ω ↦ Real.exp (β * (s : ℝ)) * η l s ω
  let η_stop : Fin m → ℝ≥0 → Ω → ℝ :=
    fun l s ω ↦ if (s : WithTop ℝ≥0) ≤ τR ω then η_exp l s ω else 0
  have hE_pred := isStronglyPredictable_exp 𝒢 β
  have hη_exp_loc (l : Fin m) : LocallyBrownianIntegrable 𝒢 P (η_exp l) :=
    (hη_loc l).mul_continuous_predictable hE_pred
      (.of_forall fun _ ↦ Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))
  have hK_c : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
    (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R)
  have hgate_bd := gated_state_delay_norm_le hτf_nonneg hX'_cont hτR_zero hτR_bd
  choose Mg hMg using fun l : Fin m ↦
    hK_c.exists_bound_of_continuousOn (hloc.continuous_diffusion l).continuousOn
  have hη_stop_bi (l : Fin m) : BrownianIntegrable 𝒢 P (η_stop l) := by
    have hsp := (hη_exp_loc l).isStronglyPredictable.ite_le hτR_st
    refine ⟨hsp, fun S ↦ ?_⟩
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 S)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    refine MemLp.of_bound (hsp.mono 𝒢.predictable_le_prod).aestronglyMeasurable
      (Real.exp (β * (S : ℝ)) * (2 * R * max (Mg l) 0)) ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := P)).ae
      (ae_restrict_mem measurableSet_Ioc)] with ⟨s, ω⟩ hs
    dsimp only [Function.uncurry, η_stop]
    split_ifs with hsτ
    · obtain ⟨hx_bd, hd_bd⟩ := hgate_bd s ω hs.1 hsτ
      have hmem : (X' s ω, delayPredictableSample τf ξ X' s ω) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Metric.closedBall 0 R :=
        ⟨by simpa [dist_zero_right] using hx_bd, by simpa [dist_zero_right] using hd_bd⟩
      have h1 : |(X' s ω).ofLp i| ≤ R :=
        ((Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le (X' s ω) i)).trans hx_bd
      have h2 : |(g (X' s ω) (delayPredictableSample τf ξ X' s ω) l).ofLp i| ≤ max (Mg l) 0 :=
        (((Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le _ i)).trans (hMg l _ hmem)).trans
          (le_max_left _ _)
      have hη_bd : |η l s ω| ≤ 2 * R * max (Mg l) 0 := by
        dsimp only [η, σ_c, F]
        rw [predictableLeftSample_eq_of_continuous (hX'_cont ω) s, fderiv_coordSq, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (abs_nonneg _)
          (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (NNReal.coe_le_coe.mpr hs.2) hβ.le)) hη_bd (abs_nonneg _) (Real.exp_pos _).le
    · rw [norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (le_max_right _ _))
  have hM_int (u : ℝ≥0) :
      Integrable (fun ω ↦ MeasureTheory.stoppedProcess
        (multiLocalItoIntegral hB' η_exp) τR u ω) P ∧
      ∫ ω, MeasureTheory.stoppedProcess (multiLocalItoIntegral hB' η_exp) τR u ω ∂P = 0 := by
    have heq := ((hB'.stoppedProcess_multiLocalItoIntegral_indist hcB hη_exp_loc hτR_st).trans
      (hB'.multiLocalItoIntegral_eq_indepMultiIto_indist hcB hη_stop_bi)).ae_eq_eval u
    exact ⟨((hB'.memLp_indepMultiIto hcB hη_stop_bi u).integrable (by norm_num)).congr heq.symm,
      (integral_congr_ae heq).trans (hB'.integral_indepMultiIto_eq_zero hcB hη_stop_bi u)⟩
  let σ_s (u : ℝ≥0) (ω : Ω) : ℝ≥0 := (min (u : WithTop ℝ≥0) (τR ω)).untopA
  have hσ_le (u : ℝ≥0) (ω : Ω) : σ_s u ω ≤ u := by
    cases hτ : τR ω with
    | top => dsimp only [σ_s]; rw [hτ, min_eq_left le_top, coe_untopA]
    | coe v => dsimp only [σ_s]; rw [hτ, ← WithTop.coe_min, coe_untopA]; exact min_le_left _ _
  have hσ_mono (ω : Ω) : σ_s r ω ≤ σ_s t ω := by
    cases hτ : τR ω with
    | top =>
      dsimp only [σ_s]; rw [hτ, min_eq_left le_top, min_eq_left le_top, coe_untopA, coe_untopA]
      exact hrt
    | coe v =>
      dsimp only [σ_s]; rw [hτ, ← WithTop.coe_min, ← WithTop.coe_min, coe_untopA, coe_untopA]
      exact min_le_min_right v hrt
  let Z_exp (s : ℝ≥0) (ω : Ω) : ℝ := Real.exp (β * (s : ℝ)) * ((X' s ω).ofLp i) ^ 2
  have hZ_int (u : ℝ≥0) : Integrable (fun ω ↦ Z_exp (σ_s u ω) ω) P := by
    have hE_sa : StronglyAdapted 𝒢 (fun (s : ℝ≥0) (_ : Ω) ↦ Real.exp (β * (s : ℝ))) :=
      fun _ ↦ stronglyMeasurable_const
    have hU_sa : StronglyAdapted 𝒢 U := fun s ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).pow 2).comp_stronglyMeasurable
        (hX'_ad s).stronglyMeasurable
    have hsm : StronglyMeasurable (fun ω ↦ Z_exp (σ_s u ω) ω) :=
      ((hE_sa.stoppedProcess (fun _ ↦ Real.continuous_exp.comp (continuous_const.mul
        NNReal.continuous_coe)) hτR_st u).mono (𝒢.le u)).mul
        ((hU_sa.stoppedProcess (fun ω ↦ ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
          (hX'_cont ω)).pow 2) hτR_st u).mono (𝒢.le u))
    refine (integrable_const (Real.exp (β * (u : ℝ)) * R ^ 2)).mono hsm.aestronglyMeasurable ?_
    filter_upwards [hX'0_ae] with ω h0
    have hst_bd := norm_stoppedProcess_le_of_bd hMR hξ_bd hτR_bd h0 u
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (NNReal.coe_le_coe.mpr (hσ_le u ω)) hβ.le))
      ((coord_sq_le_norm_sq _ i).trans (pow_le_pow_left₀ (norm_nonneg _) hst_bd 2))
      (sq_nonneg _) (Real.exp_pos _).le
  let W (u : ℝ≥0) (ω : Ω) : ℝ :=
    if (u : WithTop ℝ≥0) ≤ τR ω then Real.exp (β * (u : ℝ)) * ((X' u ω).ofLp i) ^ 2 else 0
  let B_tm (u : ℝ≥0) (ω : Ω) : ℝ :=
    if τR ω < (u : WithTop ℝ≥0) then Z_exp (σ_s u ω) ω else 0
  have hWB (u : ℝ≥0) (ω : Ω) : W u ω + B_tm u ω = Z_exp (σ_s u ω) ω := by
    dsimp only [W, B_tm, Z_exp, σ_s]; by_cases hle' : (u : WithTop ℝ≥0) ≤ τR ω
    · rw [ite_eq_left hle', ite_eq_right (not_lt.mpr hle'), add_zero, min_eq_left hle']; rfl
    · rw [ite_eq_right hle', ite_eq_left (lt_of_not_ge hle'), zero_add]
  have hB_mono (ω : Ω) : B_tm r ω ≤ B_tm t ω := by
    dsimp only [B_tm]; by_cases hlt' : τR ω < (r : WithTop ℝ≥0)
    · have hlt_t := hlt'.trans_le (WithTop.coe_le_coe.mpr hrt)
      rw [ite_eq_left hlt', ite_eq_left hlt_t]; dsimp only [σ_s]
      rw [min_eq_right hlt'.le, min_eq_right hlt_t.le]
    · rw [ite_eq_right hlt']; split_ifs <;> positivity
  let Φ : ℝ≥0 → Ω → ℝ := fun u ω ↦ Real.exp (β * (u : ℝ)) *
    (β * ((X' u ω).ofLp i) ^ 2 + (2 * (X' u ω).ofLp i *
      (f (X' u ω) (delayPredictableSample τf ξ X' u ω)).ofLp i +
      ∑ l : Fin m, ((g (X' u ω) (delayPredictableSample τf ξ X' u ω) l).ofLp i) ^ 2))
  let Φ_g : ℝ≥0 → Ω → ℝ := fun u ω ↦ if (u : WithTop ℝ≥0) ≤ τR ω then Φ u ω else 0
  let Ψ : ℝ≥0 → Ω → ℝ := fun u ω ↦ if (u : WithTop ℝ≥0) ≤ τR ω then
    Real.exp (β * (u : ℝ)) * (β * ((X' u ω).ofLp i) ^ 2 +
      ∑ j : Fin d, a i j * ((X' u ω).ofLp j) ^ 2 +
      ∑ j : Fin d, b i j * ((delayPredictableSample τf ξ X' u ω).ofLp j) ^ 2) else 0
  have hX'_pred := isStronglyPredictable_X'_of_continuous hX'_ad hX'_cont
  have hD_pred := isStronglyPredictable_delayPredictableSample hτf_meas hτf_nonneg hξ_meas' hX'_ad
  let μ_rt := (nnvolume.restrict (Set.Ioc r t)).prod P
  obtain ⟨Mf, hMf⟩ := hK_c.exists_bound_of_continuousOn hloc.continuous_drift.continuousOn
  have hΦ_prod : Integrable (Function.uncurry Φ_g) μ_rt := by
    have hΦ_sm : IsStronglyPredictable 𝒢 Φ := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
      have hf_sm : StronglyMeasurable[𝒢.predictable] (fun q : ℝ≥0 × Ω ↦
          (f (X' q.1 q.2) (delayPredictableSample τf ξ X' q.1 q.2)).ofLp i) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
          hloc.continuous_drift).stronglyMeasurable.comp_measurable
          (hX'_pred.measurable.prodMk hD_pred.measurable)
      have hg_sm (l : Fin m) : StronglyMeasurable[𝒢.predictable] (fun q : ℝ≥0 × Ω ↦
          ((g (X' q.1 q.2) (delayPredictableSample τf ξ X' q.1 q.2) l).ofLp i) ^ 2) :=
        ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
          (hloc.continuous_diffusion l)).pow 2).stronglyMeasurable).comp_measurable
          (hX'_pred.measurable.prodMk hD_pred.measurable)
      have hx_sm : StronglyMeasurable[𝒢.predictable] (fun q : ℝ≥0 × Ω ↦ (X' q.1 q.2).ofLp i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable hX'_pred
      exact hE_pred.mul ((stronglyMeasurable_const.mul (hx_sm.pow 2)).add
        (((stronglyMeasurable_const.mul hx_sm).mul hf_sm).add
          (Finset.stronglyMeasurable_fun_sum Finset.univ fun l _ ↦ hg_sm l)))
    let C_Φ := Real.exp (β * (t : ℝ)) *
      (β * R ^ 2 + 2 * R * max Mf 0 + ∑ l : Fin m, (max (Mg l) 0) ^ 2)
    have hC_nn : 0 ≤ C_Φ := mul_nonneg (Real.exp_pos _).le (add_nonneg (add_nonneg
      (mul_nonneg hβ.le (sq_nonneg _)) (mul_nonneg (by positivity) (le_max_right _ _)))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    refine integrable_prod_Ioc_of_predictable_bound (hΦ_sm.ite_le hτR_st) hC_nn fun u hu ω ↦ ?_
    dsimp only [Φ_g]; split_ifs with huτ
    · obtain ⟨hx_bd, hd_bd⟩ := hgate_bd u ω ((zero_le : 0 ≤ r).trans_lt hu.1) huτ
      have hmem : (X' u ω, delayPredictableSample τf ξ X' u ω) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Metric.closedBall 0 R :=
        ⟨by simpa [dist_zero_right] using hx_bd, by simpa [dist_zero_right] using hd_bd⟩
      have hx_i : |(X' u ω).ofLp i| ≤ R :=
        ((Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le (X' u ω) i)).trans hx_bd
      have hf_i : |(f (X' u ω) (delayPredictableSample τf ξ X' u ω)).ofLp i| ≤ max Mf 0 :=
        (((Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le _ i)).trans (hMf _ hmem)).trans
          (le_max_left _ _)
      have hg_sum : ∑ l : Fin m, ((g (X' u ω) (delayPredictableSample τf ξ X' u ω) l).ofLp i) ^ 2 ≤
          ∑ l : Fin m, (max (Mg l) 0) ^ 2 := Finset.sum_le_sum fun l _ ↦ by
        have hgi : |(g (X' u ω) (delayPredictableSample τf ξ X' u ω) l).ofLp i| ≤ max (Mg l) 0 :=
          (((Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le _ i)).trans (hMg l _ hmem)).trans
            (le_max_left _ _)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hgi 2
      have h2f : |2 * (X' u ω).ofLp i *
          (f (X' u ω) (delayPredictableSample τf ξ X' u ω)).ofLp i| ≤ 2 * R * max Mf 0 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hx_i (by positivity)) hf_i (abs_nonneg _)
          (by positivity)
      have h_abs1 : |β * ((X' u ω).ofLp i) ^ 2| ≤ β * R ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg hβ.le (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left
          ((coord_sq_le_norm_sq _ i).trans (pow_le_pow_left₀ (norm_nonneg _) hx_bd 2)) hβ.le
      have h_abs2 :
          |∑ l : Fin m, ((g (X' u ω) (delayPredictableSample τf ξ X' u ω) l).ofLp i) ^ 2| ≤
          ∑ l : Fin m, (max (Mg l) 0) ^ 2 := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hg_sum
      dsimp only [Φ]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (NNReal.coe_le_coe.mpr hu.2) hβ.le)) ?_ (abs_nonneg _) (Real.exp_pos _).le
      linarith [abs_add_le (β * ((X' u ω).ofLp i) ^ 2)
        (2 * (X' u ω).ofLp i * (f (X' u ω) (delayPredictableSample τf ξ X' u ω)).ofLp i +
          ∑ l : Fin m, ((g (X' u ω) (delayPredictableSample τf ξ X' u ω) l).ofLp i) ^ 2),
        abs_add_le (2 * (X' u ω).ofLp i * (f (X' u ω) (delayPredictableSample τf ξ X' u ω)).ofLp i)
          (∑ l : Fin m, ((g (X' u ω) (delayPredictableSample τf ξ X' u ω) l).ofLp i) ^ 2),
        h_abs1, h2f, h_abs2]
    · rw [norm_zero]; exact hC_nn
  have hΨ_prod : Integrable (Function.uncurry Ψ) μ_rt := by
    have hΨ_sm : IsStronglyPredictable 𝒢 (fun u ω ↦ Real.exp (β * (u : ℝ)) *
        (β * ((X' u ω).ofLp i) ^ 2 + ∑ j : Fin d, a i j * ((X' u ω).ofLp j) ^ 2 +
          ∑ j : Fin d, b i j * ((delayPredictableSample τf ξ X' u ω).ofLp j) ^ 2)) := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
      have hx_sm (j : Fin d) :
          StronglyMeasurable[𝒢.predictable] (fun q : ℝ≥0 × Ω ↦ ((X' q.1 q.2).ofLp j) ^ 2) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_stronglyMeasurable hX'_pred).pow 2
      have hd_sm (j : Fin d) : StronglyMeasurable[𝒢.predictable]
          (fun q : ℝ≥0 × Ω ↦ ((delayPredictableSample τf ξ X' q.1 q.2).ofLp j) ^ 2) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_stronglyMeasurable hD_pred).pow 2
      exact hE_pred.mul (((stronglyMeasurable_const.mul (hx_sm i)).add
        (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          stronglyMeasurable_const.mul (hx_sm j))).add
        (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          stronglyMeasurable_const.mul (hd_sm j)))
    let C_Ψ := Real.exp (β * (t : ℝ)) *
      (β * R ^ 2 + (∑ j : Fin d, |a i j| * R ^ 2) + ∑ j : Fin d, |b i j| * R ^ 2)
    have hC_nn : 0 ≤ C_Ψ := mul_nonneg (Real.exp_pos _).le (add_nonneg (add_nonneg
      (mul_nonneg hβ.le (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _)
        (sq_nonneg _))) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)))
    refine integrable_prod_Ioc_of_predictable_bound (hΨ_sm.ite_le hτR_st) hC_nn fun u hu ω ↦ ?_
    dsimp only [Ψ]; split_ifs with huτ
    · obtain ⟨hx_bd, hd_bd⟩ := hgate_bd u ω ((zero_le : 0 ≤ r).trans_lt hu.1) huτ
      have hsum_bd (c : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ ≤ R) :
          |∑ j : Fin d, c j * (v.ofLp j) ^ 2| ≤ ∑ j : Fin d, |c j| * R ^ 2 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (v.ofLp j))]
          exact mul_le_mul_of_nonneg_left ((coord_sq_le_norm_sq _ j).trans
            (pow_le_pow_left₀ (norm_nonneg _) hv 2)) (abs_nonneg _))
      have h_abs1 : |β * ((X' u ω).ofLp i) ^ 2| ≤ β * R ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg hβ.le (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left
          ((coord_sq_le_norm_sq _ i).trans (pow_le_pow_left₀ (norm_nonneg _) hx_bd 2)) hβ.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (NNReal.coe_le_coe.mpr hu.2) hβ.le)) ?_ (abs_nonneg _) (Real.exp_pos _).le
      linarith [abs_add_le
        (β * ((X' u ω).ofLp i) ^ 2 + ∑ j : Fin d, a i j * ((X' u ω).ofLp j) ^ 2)
        (∑ j : Fin d, b i j * ((delayPredictableSample τf ξ X' u ω).ofLp j) ^ 2),
        abs_add_le (β * ((X' u ω).ofLp i) ^ 2) (∑ j : Fin d, a i j * ((X' u ω).ofLp j) ^ 2),
        h_abs1, hsum_bd (a i) _ hx_bd, hsum_bd (b i) _ hd_bd]
    · rw [norm_zero]; exact hC_nn
  have hdiff_ae : (fun ω ↦ Z_exp (σ_s t ω) ω - Z_exp (σ_s r ω) ω) =ᵐ[P] fun ω ↦
      (MeasureTheory.stoppedProcess (multiLocalItoIntegral hB' η_exp) τR t ω -
        MeasureTheory.stoppedProcess (multiLocalItoIntegral hB' η_exp) τR r ω) +
      ∫ u in Set.Ioc r t, Φ_g u ω ∂nnvolume := by
    filter_upwards [hito2, hbU_int] with ω h2 hbω
    have hΦ_eq_u (u : ℝ≥0) : Real.exp (β * (u : ℝ)) * (β * U u ω + b_U u ω) = Φ u ω := by
      dsimp only [Φ, U, b_U, σ_c, b_c, F]
      rw [fderiv_coordSq, predictableLeftSample_eq_of_continuous (hX'_cont ω) u,
        delayPredictableSample_eq_of_continuous (hX'_cont ω) u]
      simp_rw [fderiv_fderiv_coordSq, ← Finset.mul_sum]; ring
    have hΦ_int_t : IntegrableOn (fun u ↦ Φ u ω) (Set.Iic t) nnvolume := by
      simp_rw [← hΦ_eq_u, mul_add]
      have hc_eU : ContinuousOn (fun u : ℝ≥0 ↦ Real.exp (β * (u : ℝ)) * (β * U u ω))
          (Set.Icc 0 t) :=
        ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
          (continuous_const.mul (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
            (hX'_cont ω)).pow 2))).continuousOn
      have h_bU : IntegrableOn (fun u : ℝ≥0 ↦ Real.exp (β * (u : ℝ)) * b_U u ω)
          (Set.Iic t) nnvolume :=
        (hbω.norm.const_mul (Real.exp (β * (t : ℝ)))).mono'
          ((show Continuous (fun u : ℝ≥0 ↦ Real.exp (β * (u : ℝ))) from
            Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
            ).aestronglyMeasurable.mul hbω.aestronglyMeasurable)
          ((ae_restrict_mem measurableSet_Iic).mono fun u hu ↦ by
            rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hu) hβ.le)) (norm_nonneg _))
      exact (hc_eU.integrableOn_Icc.mono_set fun _ hx ↦ ⟨zero_le, hx⟩).add h_bU
    have hiic_eq (v : ℝ≥0) :
        ∫ u in Set.Iic v, Real.exp (β * (u : ℝ)) * (β * U u ω + b_U u ω) ∂nnvolume =
        ∫ u in Set.Ioc 0 v, Φ u ω ∂nnvolume := by
      rw [show nnvolume.restrict (Set.Iic v) = nnvolume.restrict (Set.Ioc 0 v) by
        rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl]
      exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ hΦ_eq_u u
    have hI_sub : (∫ u in Set.Ioc 0 (σ_s t ω), Φ u ω ∂nnvolume) -
        (∫ u in Set.Ioc 0 (σ_s r ω), Φ u ω ∂nnvolume) =
        ∫ u in Set.Ioc (σ_s r ω) (σ_s t ω), Φ u ω ∂nnvolume := by
      have hsub1 : Set.Ioc 0 (σ_s r ω) ⊆ Set.Iic t :=
        Set.Ioc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr ((hσ_mono ω).trans (hσ_le t ω)))
      have hsub2 : Set.Ioc (σ_s r ω) (σ_s t ω) ⊆ Set.Iic t :=
        Set.Ioc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr (hσ_le t ω))
      rw [(Set.Ioc_union_Ioc_eq_Ioc zero_le (hσ_mono ω)).symm, setIntegral_union
        (by rw [Set.disjoint_left]; exact fun _ h1 h2 ↦ h2.1.not_ge h1.2) measurableSet_Ioc
        (hΦ_int_t.mono_set hsub1) (hΦ_int_t.mono_set hsub2)]
      ring
    have hI_mem (u : ℝ≥0) :
        u ∈ Set.Ioc (σ_s r ω) (σ_s t ω) ↔ u ∈ Set.Ioc r t ∧ (u : WithTop ℝ≥0) ≤ τR ω := by
      cases hτ : τR ω with
      | top =>
        dsimp only [σ_s]; rw [hτ, min_eq_left le_top, min_eq_left le_top, coe_untopA, coe_untopA]
        exact ⟨fun h ↦ ⟨h, le_top⟩, fun h ↦ h.1⟩
      | coe v =>
        dsimp only [σ_s]; rw [hτ, ← WithTop.coe_min, ← WithTop.coe_min, coe_untopA, coe_untopA]
        simp only [Set.mem_Ioc, WithTop.coe_le_coe, min_lt_iff, le_min_iff]
        exact ⟨fun ⟨hlu, hut, huv⟩ ↦ ⟨⟨hlu.elim id (fun h ↦ absurd (h.trans_le huv) (lt_irrefl _)),
          hut⟩, huv⟩, fun ⟨⟨hru, hut⟩, huv⟩ ↦ ⟨Or.inl hru, hut, huv⟩⟩
    have hI_gate : ∫ u in Set.Ioc (σ_s r ω) (σ_s t ω), Φ u ω ∂nnvolume =
        ∫ u in Set.Ioc r t, Φ_g u ω ∂nnvolume := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1; ext u; dsimp only [Φ_g]
      simp only [Set.indicator_apply, hI_mem u]
      by_cases hu : u ∈ Set.Ioc r t
      · simp only [hu, true_and, ite_true]
      · simp [hu]
    have hst := h2 (σ_s t ω) (hσ_le t ω)
    have hsr := h2 (σ_s r ω) ((hσ_le r ω).trans hrt)
    rw [hiic_eq] at hst hsr
    have hZ_sub : Z_exp (σ_s t ω) ω - Z_exp (σ_s r ω) ω =
        (Z_exp (σ_s t ω) ω - Real.exp (β * ((0 : ℝ≥0) : ℝ)) * U 0 ω) -
        (Z_exp (σ_s r ω) ω - Real.exp (β * ((0 : ℝ≥0) : ℝ)) * U 0 ω) := by ring
    change _ = (multiLocalItoIntegral hB' η_exp (σ_s t ω) ω -
      multiLocalItoIntegral hB' η_exp (σ_s r ω) ω) + _
    rw [hZ_sub, hst, hsr, ← hI_gate, ← hI_sub]; ring
  have hW_sub_Z : wTrunc P τR X' β i t - wTrunc P τR X' β i r ≤
      ∫ ω, (Z_exp (σ_s t ω) ω - Z_exp (σ_s r ω) ω) ∂P := by
    have hWt := wTrunc_integrand_integrable hX'_ad hX'_cont hX'0_ae hMR hξ_bd hτR_st hτR_bd β i t
    have hWr := wTrunc_integrand_integrable hX'_ad hX'_cont hX'0_ae hMR hξ_bd hτR_st hτR_bd β i r
    rw [show wTrunc P τR X' β i t - wTrunc P τR X' β i r = ∫ ω, (W t ω - W r ω) ∂P from
      (integral_sub hWt hWr).symm]
    exact integral_mono (hWt.sub hWr) ((hZ_int t).sub (hZ_int r)) fun ω ↦ by
      linarith [hWB t ω, hWB r ω, hB_mono ω]
  have hΦ_int_R : Integrable (fun ω ↦ ∫ u in Set.Ioc r t, Φ_g u ω ∂nnvolume) P :=
    hΦ_prod.integral_prod_right
  refine ⟨fun u ↦ ∫ ω, Ψ u ω ∂P, hΨ_prod.integral_prod_left, ?_, fun u hu ↦ ?_⟩
  · calc wTrunc P τR X' β i t - wTrunc P τR X' β i r
        ≤ ∫ ω, (Z_exp (σ_s t ω) ω - Z_exp (σ_s r ω) ω) ∂P := hW_sub_Z
      _ = ∫ ω, ((MeasureTheory.stoppedProcess (multiLocalItoIntegral hB' η_exp) τR t ω -
            MeasureTheory.stoppedProcess (multiLocalItoIntegral hB' η_exp) τR r ω) +
          ∫ u in Set.Ioc r t, Φ_g u ω ∂nnvolume) ∂P := integral_congr_ae hdiff_ae
      _ = ∫ ω, ∫ u in Set.Ioc r t, Φ_g u ω ∂nnvolume ∂P := by
          have hM_sub : Integrable (fun ω ↦
              MeasureTheory.stoppedProcess (multiLocalItoIntegral hB' η_exp) τR t ω -
              MeasureTheory.stoppedProcess (multiLocalItoIntegral hB' η_exp) τR r ω) P :=
            (hM_int t).1.sub (hM_int r).1
          rw [integral_add hM_sub hΦ_int_R, integral_sub (hM_int t).1 (hM_int r).1,
            (hM_int t).2, (hM_int r).2, sub_zero, zero_add]
      _ = ∫ p, Function.uncurry Φ_g p ∂μ_rt := (integral_prod_symm _ hΦ_prod).symm
      _ ≤ ∫ p, Function.uncurry Ψ p ∂μ_rt := integral_mono hΦ_prod hΨ_prod fun ⟨u, ω⟩ ↦ by
          dsimp only [Function.uncurry, Φ_g, Ψ]; split_ifs
          · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            linarith [(componentwiseKhasminskiiMatrix_iff.mp hmat).2.2 (X' u ω)
              (delayPredictableSample τf ξ X' u ω) i]
          · exact le_rfl
      _ = ∫ u in Set.Ioc r t, ∫ ω, Ψ u ω ∂P ∂nnvolume := integral_prod _ hΨ_prod
  · have hu0 : 0 < u := (zero_le : 0 ≤ r).trans_lt hu.1
    have hI_i := wTrunc_integrand_integrable hX'_ad hX'_cont hX'0_ae hMR hξ_bd hτR_st hτR_bd β i u
    have hI_j (j : Fin d) :=
      wTrunc_integrand_integrable hX'_ad hX'_cont hX'0_ae hMR hξ_bd hτR_st hτR_bd β j u
    have hI_d (j : Fin d) := delay_sq_integrand_integrable (P := P) hτf hξ_meas' hX'_ad hX'_cont
      hτR_st hτR_zero hτR_bd β u hu0 j
    have hint_a := integrable_finsetSum Finset.univ fun j _ ↦ (hI_j j).const_mul (a i j)
    have hint_b := integrable_finsetSum Finset.univ fun j _ ↦ (hI_d j).const_mul (b i j)
    have hint_12 : Integrable (fun ω ↦
        (β * if (u : WithTop ℝ≥0) ≤ τR ω then
          Real.exp (β * (u : ℝ)) * ((X' u ω).ofLp i) ^ 2 else 0) +
        ∑ j : Fin d, a i j * if (u : WithTop ℝ≥0) ≤ τR ω then
          Real.exp (β * (u : ℝ)) * ((X' u ω).ofLp j) ^ 2 else 0) P :=
      (hI_i.const_mul β).add hint_a
    have hΨ_eq : (fun ω ↦ Ψ u ω) = fun ω ↦
        β * (if (u : WithTop ℝ≥0) ≤ τR ω then
          Real.exp (β * (u : ℝ)) * ((X' u ω).ofLp i) ^ 2 else 0) +
        (∑ j : Fin d, a i j * (if (u : WithTop ℝ≥0) ≤ τR ω then
          Real.exp (β * (u : ℝ)) * ((X' u ω).ofLp j) ^ 2 else 0)) +
        ∑ j : Fin d, b i j * (if (u : WithTop ℝ≥0) ≤ τR ω then
          Real.exp (β * (u : ℝ)) * ((delayPredictableSample τf ξ X' u ω).ofLp j) ^ 2 else 0) := by
      ext ω; dsimp only [Ψ]; split_ifs
      · simp_rw [mul_add, Finset.mul_sum, mul_left_comm (Real.exp (β * (u : ℝ)))]
      · simp
    dsimp only; rw [hΨ_eq, integral_add hint_12 hint_b,
      integral_add (hI_i.const_mul β) hint_a, integral_const_mul,
      integral_finsetSum Finset.univ fun j _ ↦ (hI_j j).const_mul (a i j),
      integral_finsetSum Finset.univ fun j _ ↦ (hI_d j).const_mul (b i j)]
    simp_rw [integral_const_mul]; dsimp only [wTrunc]
    exact add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (delay_sq_integral_le hτf hξ_meas' hX'_ad hX'_cont hX'0_ae hMR hξ_bd hτR_st
        hτR_zero hτR_bd hβ hM_lt u hu0 j)
      ((componentwiseKhasminskiiMatrix_iff.mp hmat).2.1 i j))

private lemma barrier_le_of_conditionChangshu {d m : ℕ} [NeZero d] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ B l t ω)) {τ : ℝ≥0} {τf : ℝ≥0 → ℝ}
    (hτf : BoundedDelay τ τf) {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ_meas : StronglyMeasurable[ℱ 0] ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (hloc : IsLocallyLipschitzDelaySDECoeff f g) {a b : Fin d → Fin d → ℝ}
    (hmat : ComponentwiseKhasminskiiMatrix f g a b) {p : Fin d → ℝ} (hcs : ConditionChangshu a b p)
    {X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX'_ad : Adapted (ℱ.ambientNullAugmentation P) X')
    (hX'_cont : ∀ ω, Continuous (fun t ↦ X' t ω))
    (hX'_sol : IsMultiBrownianDelaySDESolution hB.ambientNullAugmentation τf ξ f g X')
    {R M : ℝ} (hR : 0 < R) (hMR : M ≤ R) (hξ_bd : ∀ ω, ‖ξ ω‖ ≤ M) (τR : Ω → WithTop ℝ≥0)
    (hτR_st : IsStoppingTime (ℱ.ambientNullAugmentation P) τR)
    (hτR_zero : ∀ ω, (0 : WithTop ℝ≥0) < τR ω → ‖ξ ω‖ < R ∧ X' 0 ω = ξ ω (clampDelayTime τ 0))
    (hτR_bd : ∀ ω (s : ℝ≥0), (0 : WithTop ℝ≥0) < s → (s : WithTop ℝ≥0) ≤ τR ω → ‖X' s ω‖ ≤ R)
    {β : ℝ} (hβ : 0 < β)
    (hβ_ineq : ∀ i : Fin d, ∑ j : Fin d, (a i j + Real.exp (β * (τ : ℝ)) * b i j) * p j ≤
      -2 * β * p i)
    {C' : ℝ} (hC'_pos : 0 < C') (hM_lt : ∀ j, M ^ 2 < C' * p j) :
    ∀ (t : ℝ≥0) (i : Fin d), wTrunc P τR X' β i t ≤ C' * p i := by
  have hX'0_ae := hX'_sol.zero_ae_eq
  have hp_pos : ∀ j, 0 < p j := (conditionChangshu_iff.mp hcs).1
  by_contra hnot; push Not at hnot
  obtain ⟨t_bad, i_bad, ht_bad⟩ := hnot
  let S_bad : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∃ i : Fin d, C' * p i < wTrunc P τR X' β i t.toNNReal}
  have hS_ne : S_bad.Nonempty := ⟨(t_bad : ℝ), t_bad.coe_nonneg, i_bad, by simpa using ht_bad⟩
  let t₀ : ℝ := sInf S_bad
  have ht₀_nn : 0 ≤ t₀ := Real.sInf_nonneg fun _ ht ↦ ht.1
  let t₀_nn : ℝ≥0 := t₀.toNNReal
  have ht₀_coe : (t₀_nn : ℝ) = t₀ := Real.coe_toNNReal _ ht₀_nn
  have h_rhs0 : ∫ _ : Ω, M ^ 2 ∂P = M ^ 2 := by simp [integral_const]
  have hw0 (j : Fin d) : wTrunc P τR X' β j 0 ≤ M ^ 2 := by
    refine (integral_mono_ae (wTrunc_integrand_integrable hX'_ad hX'_cont hX'0_ae hMR hξ_bd
        hτR_st hτR_bd β j 0) (integrable_const (M ^ 2)) (hX'0_ae.mono fun ω h0 ↦ by
      dsimp only; split_ifs
      · rw [NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul, h0]
        exact (coord_sq_le_norm_sq _ j).trans (pow_le_pow_left₀ (norm_nonneg _)
          (((ξ ω).norm_coe_le_norm _).trans (hξ_bd ω)) 2)
      · positivity)).trans_eq h_rhs0
  have hS_bdd : BddBelow S_bad := ⟨0, fun _ ht ↦ ht.1⟩
  have hw_lt_bad {u : ℝ} (hu0 : 0 ≤ u) (hut : u < t₀) (j : Fin d) :
      wTrunc P τR X' β j u.toNNReal ≤ C' * p j := by
    by_contra hgt; push Not at hgt
    exact absurd (csInf_le hS_bdd ⟨hu0, j, hgt⟩) hut.not_ge
  have hw_t₀_le (j : Fin d) : wTrunc P τR X' β j t₀_nn ≤ C' * p j := by
    rcases eq_or_lt_of_le ht₀_nn with ht0 | ht_pos
    · rw [show t₀_nn = 0 by ext; simp [ht₀_coe, ← ht0]]; exact (hw0 j).trans (hM_lt j).le
    · have hcont := wTrunc_continuousWithinAt_Iic hX'_ad hX'_cont hX'0_ae hMR hξ_bd hτR_st hτR_bd
        hβ j t₀_nn
      let seq (n : ℕ) : ℝ≥0 := (((n : ℝ) + 1) / ((n : ℝ) + 2) * t₀).toNNReal
      have hseq_coe (n : ℕ) : (seq n : ℝ) = ((n : ℝ) + 1) / ((n : ℝ) + 2) * t₀ :=
        Real.coe_toNNReal _ (by positivity)
      have hseq_lt (n : ℕ) : (seq n : ℝ) < t₀ :=
        hseq_coe n ▸ mul_lt_of_lt_one_left ht_pos ((div_lt_one (by positivity)).mpr (by linarith))
      have hseq_tend : Tendsto seq atTop (𝓝[Set.Iic t₀_nn] t₀_nn) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
        · rw [← NNReal.tendsto_coe, ht₀_coe]; simp_rw [hseq_coe]
          have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
            rw [show (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) =
              fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) by ext n; push_cast; ring]
            exact (tendsto_natCast_div_add_atTop (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
          simpa only [one_mul] using h1.mul_const t₀
        · rw [Set.mem_Iic, ← NNReal.coe_le_coe, ht₀_coe]; exact (hseq_lt n).le
      exact le_of_tendsto (hcont.tendsto.comp hseq_tend) (Eventually.of_forall fun n ↦ by
        simpa only [Function.comp_apply, Real.toNNReal_coe] using
          hw_lt_bad (seq n).coe_nonneg (hseq_lt n) j)
  have hex_eq : ∃ i : Fin d, wTrunc P τR X' β i t₀_nn = C' * p i := by
    by_contra hall; push Not at hall
    choose δ hδ_pos hδ_bd using fun j : Fin d ↦ wTrunc_eventually_lt_of_right hX'_ad hX'_cont
      hX'0_ae hMR hξ_bd hτR_st hτR_bd hβ j t₀_nn (lt_of_le_of_ne (hw_t₀_le j) (hall j))
    let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hδ_pos j
    have hex_bad : ∃ u ∈ S_bad, u < t₀ + δ₀ := by
      by_contra hno; push Not at hno; linarith [le_csInf hS_ne hno]
    obtain ⟨u, ⟨hu0, j, hj_lt⟩, hu_lt⟩ := hex_bad
    have htu_nn : t₀_nn ≤ u.toNNReal := by
      rw [← NNReal.coe_le_coe, ht₀_coe, Real.coe_toNNReal _ hu0]
      exact csInf_le hS_bdd ⟨hu0, j, hj_lt⟩
    have hu_δj : (u.toNNReal : ℝ) < (t₀_nn : ℝ) + δ j := by
      rw [ht₀_coe, Real.coe_toNNReal _ hu0]; linarith [Finset.inf'_le δ (Finset.mem_univ j)]
    exact (hδ_bd j u.toNNReal htu_nn hu_δj).not_gt hj_lt
  obtain ⟨i, hi_eq⟩ := hex_eq
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀_nn with ht0 | hpos
    · rw [show t₀_nn = 0 by ext; simp [ht₀_coe, ← ht0]] at hi_eq; linarith [hw0 i, hM_lt i]
    · exact hpos
  have ha_mat := componentwiseKhasminskiiMatrix_iff.mp hmat
  have hβ_aii : β + a i i ≤ -β := by
    have hsplit : ∑ j : Fin d, (a i j + Real.exp (β * (τ : ℝ)) * b i j) * p j = a i i * p i +
        (∑ j ∈ Finset.univ.erase i, a i j * p j) +
        ∑ j : Fin d, Real.exp (β * (τ : ℝ)) * b i j * p j := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_assoc]
    have hnn1 : 0 ≤ ∑ j ∈ Finset.univ.erase i, a i j * p j := Finset.sum_nonneg fun j hj ↦
      mul_nonneg (ha_mat.1 i j (Finset.ne_of_mem_erase hj).symm) (hp_pos j).le
    have hnn2 : 0 ≤ ∑ j : Fin d, Real.exp (β * (τ : ℝ)) * b i j * p j := Finset.sum_nonneg
      fun j _ ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (ha_mat.2.1 i j)) (hp_pos j).le
    nlinarith [hp_pos i, hβ_ineq i]
  let δ_i : ℝ := -(β + a i i); have hδi_pos : 0 < δ_i := by dsimp only [δ_i]; linarith
  let η_i : ℝ := (β * C' * p i) / (2 * δ_i)
  have hcont_i := wTrunc_continuousWithinAt_Iic hX'_ad hX'_cont hX'0_ae hMR hξ_bd hτR_st hτR_bd
    hβ i t₀_nn
  obtain ⟨γ, hγ_pos, hγ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcont_i η_i
    (div_pos (mul_pos (mul_pos hβ hC'_pos) (hp_pos i)) (by positivity))
  let r : ℝ≥0 := (max (t₀ / 2) (t₀ - γ / 2)).toNNReal
  have hr_coe : (r : ℝ) = max (t₀ / 2) (t₀ - γ / 2) :=
    Real.coe_toNNReal _ (le_max_of_le_left (by positivity))
  have hr_lt : r < t₀_nn := by
    rw [← NNReal.coe_lt_coe, hr_coe, ht₀_coe, max_lt_iff]; exact ⟨by linarith, by linarith⟩
  obtain ⟨φ, hφ_int, hw_sub, hφ_bd⟩ := stopped_wTrunc_sub_le hB hcB hτf hξ_meas hloc hmat hX'_ad
    hX'_cont hX'_sol hR hMR hξ_bd τR hτR_st hτR_zero hτR_bd hβ hM_lt i hr_lt.le
  have hφ_neg : ∀ u ∈ Set.Ioc r t₀_nn, φ u ≤ -(1 / 2) * β * C' * p i := fun u hu ↦ by
    have hut : u ≤ t₀_nn := hu.2
    have hw_u (j : Fin d) (v : ℝ≥0) (hv : v ≤ t₀_nn) : wTrunc P τR X' β j v ≤ C' * p j := by
      rcases eq_or_lt_of_le hv with rfl | hv_lt
      · exact hw_t₀_le j
      · simpa only [Real.toNNReal_coe] using hw_lt_bad v.coe_nonneg
          (by rw [← ht₀_coe]; exact NNReal.coe_lt_coe.mpr hv_lt) j
    have hdist : dist u t₀_nn < γ := by
      rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hut)), neg_sub]
      have hur : max (t₀ / 2) (t₀ - γ / 2) < (u : ℝ) := hr_coe ▸ NNReal.coe_lt_coe.mpr hu.1
      linarith [ht₀_coe, show t₀ - γ / 2 < (u : ℝ) from (le_max_right _ _).trans_lt hur]
    have hball_u := hγ_ball hut hdist; rw [hi_eq, Real.dist_eq, abs_lt] at hball_u
    have hmul : δ_i * η_i = (1 / 2) * β * C' * p i := by
      dsimp only [η_i]; have hne : δ_i ≠ 0 := hδi_pos.ne'; field_simp
    have hterm1 : (β + a i i) * wTrunc P τR X' β i u ≤
        (β + a i i) * (C' * p i) + (1 / 2) * β * C' * p i := by
      have h1 := mul_le_mul_of_nonpos_left (by linarith [hball_u.1] : C' * p i - η_i ≤ _)
        (by linarith : -δ_i ≤ 0)
      dsimp only [δ_i] at hmul h1 ⊢; linarith
    have hterm2 : ∑ j ∈ Finset.univ.erase i, a i j * wTrunc P τR X' β j u ≤
        ∑ j ∈ Finset.univ.erase i, a i j * (C' * p j) := Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (hw_u j u hut) (ha_mat.1 i j (Finset.ne_of_mem_erase hj).symm)
    let del_term (j : Fin d) : ℝ := Real.exp (β * (τ : ℝ)) *
      (if (u : ℝ) - τf u ≤ 0 then C' * p j else wTrunc P τR X' β j (((u : ℝ) - τf u).toNNReal))
    have hterm3 : ∑ j : Fin d, b i j * del_term j ≤
        ∑ j : Fin d, Real.exp (β * (τ : ℝ)) * b i j * (C' * p j) :=
      Finset.sum_le_sum fun j _ ↦ by
        have hdel : (if (u : ℝ) - τf u ≤ 0 then C' * p j
            else wTrunc P τR X' β j (((u : ℝ) - τf u).toNNReal)) ≤ C' * p j := by
          split_ifs
          · exact le_rfl
          · exact hw_u j _ ((Real.toNNReal_le_iff_le_coe.mpr
              (by linarith [((boundedDelay_iff.mp hτf).2 u).1])).trans hut)
        simpa only [del_term, mul_assoc, mul_left_comm (b i j)] using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdel (Real.exp_pos _).le) (ha_mat.2.1 i j)
    have hsplit_a : ∑ j : Fin d, a i j * wTrunc P τR X' β j u = a i i * wTrunc P τR X' β i u +
        ∑ j ∈ Finset.univ.erase i, a i j * wTrunc P τR X' β j u :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hsplit_C : ∑ j : Fin d, (a i j + Real.exp (β * (τ : ℝ)) * b i j) * (C' * p j) =
        a i i * (C' * p i) + (∑ j ∈ Finset.univ.erase i, a i j * (C' * p j)) +
        ∑ j : Fin d, Real.exp (β * (τ : ℝ)) * b i j * (C' * p j) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_assoc]
    have hC_ineq : ∑ j : Fin d, (a i j + Real.exp (β * (τ : ℝ)) * b i j) * (C' * p j) ≤
        -2 * β * C' * p i := by
      rw [show ∑ j : Fin d, (a i j + Real.exp (β * (τ : ℝ)) * b i j) * (C' * p j) =
          C' * ∑ j : Fin d, (a i j + Real.exp (β * (τ : ℝ)) * b i j) * p j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
      nlinarith [hβ_ineq i]
    have hbd_u : φ u ≤ (β + a i i) * wTrunc P τR X' β i u +
        ∑ j ∈ Finset.univ.erase i, a i j * wTrunc P τR X' β j u +
        ∑ j : Fin d, b i j * del_term j := by
      have h1 := hφ_bd u hu; rw [hsplit_a] at h1; rw [add_mul]; linarith
    linarith
  have hint_neg : ∫ u in Set.Ioc r t₀_nn, φ u ∂nnvolume < 0 := by
    have hle' := setIntegral_mono_on hφ_int (integrableOn_const (hs := by
      rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)) measurableSet_Ioc hφ_neg
    simp only [setIntegral_const, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal,
      smul_eq_mul] at hle'
    exact hle'.trans_lt (mul_neg_of_pos_of_neg (NNReal.coe_pos.mpr (tsub_pos_of_lt hr_lt))
      (by nlinarith [mul_pos (mul_pos hβ hC'_pos) (hp_pos i)]))
  have hw_r_le : wTrunc P τR X' β i r ≤ C' * p i := by
    simpa only [Real.toNNReal_coe] using hw_lt_bad r.coe_nonneg
      (by rw [← ht₀_coe]; exact NNReal.coe_lt_coe.mpr hr_lt) i
  linarith

/-- **Theorem 1 (Mean Square Exponential Stability, `main.tex:189-207`)**: under Assumptions 2.1
and 2.2 with `ConditionChangshu a b p`, there exists `β > 0` such that every strong solution `X`
satisfies `IsContinuousMSES P β X`. -/
theorem theorem1_mses {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ B l t ω))
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h21 : Assumption21 f g)
    {a b : Fin d → Fin d → ℝ} (hmat : ComponentwiseKhasminskiiMatrix f g a b)
    {p : Fin d → ℝ} (hcs : ConditionChangshu a b p) :
    ∃ β : ℝ, 0 < β ∧
      ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
        IsMultiBrownianDelaySDESolution hB τf ξ f g X → IsContinuousMSES P β X := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨1, zero_lt_one, fun _ _ ↦ isContinuousMSES_iff.mpr
      ⟨zero_lt_one, fun _ ↦ by simp [EuclideanSpace.norm_sq_eq], 1, zero_lt_one, fun _ ↦ by
        simp only [EuclideanSpace.norm_sq_eq, Finset.univ_eq_empty, Finset.sum_empty,
          MeasureTheory.integral_zero]
        positivity⟩⟩
  · have : NeZero d := ⟨hd0⟩
    have := hB.isProbabilityMeasure
    have hloc := h21.isLocallyLipschitzDelaySDECoeff
    have hτf_meas : Measurable τf := (boundedDelay_iff.mp hτf).1
    have hτf_nonneg : ∀ s, 0 ≤ τf s := fun s ↦ ((boundedDelay_iff.mp hτf).2 s).1
    obtain ⟨hξ_meas, M, hξ_bd⟩ := boundedInitialHistory_iff.mp hξ
    obtain ⟨β, hβ_pos, hβ_ineq⟩ :=
      exists_beta_of_conditionChangshu (componentwiseKhasminskiiMatrix_iff.mp hmat).2.1 hcs τ
    have hp_pos : ∀ j : Fin d, 0 < p j := (conditionChangshu_iff.mp hcs).1
    let Pmin : ℝ := Finset.univ.inf' Finset.univ_nonempty p
    have hPmin_pos : 0 < Pmin := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hp_pos j
    let C' : ℝ := (M ^ 2 + 1) / Pmin
    have hC'_pos : 0 < C' := div_pos (by positivity) hPmin_pos
    have hM_lt (j : Fin d) : M ^ 2 < C' * p j := by
      have h1 : M ^ 2 + 1 ≤ C' * p j := by
        dsimp only [C']; rw [div_mul_eq_mul_div, le_div_iff₀ hPmin_pos]
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le p (Finset.mem_univ j)) (by positivity)
      linarith
    refine ⟨β, hβ_pos, fun X hX ↦ ?_⟩
    obtain ⟨X', hX'_ad, hX'_cont, hX'_ind, hX'_sol⟩ := hX.ambientNullAugmentation hcB hτf_meas
      hτf_nonneg hξ_meas hloc.continuous_drift hloc.continuous_diffusion
    let 𝒢 := ℱ.ambientNullAugmentation P
    have hξ_meas' : StronglyMeasurable[𝒢 0] ξ :=
      hξ_meas.mono (ℱ.le_ambientNullAugmentation P 0)
    let k₀ : ℕ := Nat.ceil (max M 1)
    let r_n (n : ℕ) : ℝ := ((n + k₀ : ℕ) : ℝ) + 1
    have hr_gt (n : ℕ) : max M 1 < r_n n := by
      dsimp only [r_n]; push_cast; linarith [Nat.le_ceil (max M 1)]
    have h_bd_w (n : ℕ) (t : ℝ≥0) (i : Fin d) :
        wTrunc P (gatedBallExitTime ξ X' (r_n n)) X' β i t ≤ C' * p i :=
      barrier_le_of_conditionChangshu hB hcB hτf hξ_meas hloc hmat hcs hX'_ad hX'_cont hX'_sol
        (by dsimp only [r_n]; positivity) ((le_max_left M 1).trans (hr_gt n).le) hξ_bd
        (gatedBallExitTime ξ X' (r_n n))
        (isStoppingTime_gatedBallExitTime hξ_meas' hX'_ad hX'_cont (r_n n))
        (fun _ hpos ↦ gatedBallExitTime_pos_props hpos)
        (fun _ _ hs0 hsle ↦ norm_le_of_le_gatedBallExitTime hX'_cont hs0 hsle)
        hβ_pos hβ_ineq hC'_pos hM_lt t i
    have hcoord (t : ℝ≥0) (i : Fin d) :
        Integrable (fun ω ↦ ((X' t ω).ofLp i) ^ 2) P ∧
        ∫ ω, ((X' t ω).ofLp i) ^ 2 ∂P ≤ (C' * p i) * Real.exp (-β * (t : ℝ)) := by
      let F_n (n : ℕ) (ω : Ω) : ℝ :=
        if (t : WithTop ℝ≥0) ≤ gatedBallExitTime ξ X' (r_n n) ω then
          Real.exp (β * (t : ℝ)) * ((X' t ω).ofLp i) ^ 2 else 0
      have hFn_int (n : ℕ) : Integrable (F_n n) P :=
        wTrunc_integrand_integrable hX'_ad hX'_cont hX'_sol.zero_ae_eq
          ((le_max_left M 1).trans (hr_gt n).le) hξ_bd
          (isStoppingTime_gatedBallExitTime hξ_meas' hX'_ad hX'_cont (r_n n))
          (fun _ _ hs0 hsle ↦ norm_le_of_le_gatedBallExitTime hX'_cont hs0 hsle) β i t
      have hae_lim : ∀ᵐ ω ∂P, Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (F_n n ω)) atTop =
          ENNReal.ofReal (Real.exp (β * (t : ℝ)) * ((X' t ω).ofLp i) ^ 2) := by
        filter_upwards [hX'_sol.zero_ae_eq] with ω h0
        refine Filter.Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
        filter_upwards [(tendsto_add_atTop_nat k₀).eventually
          (eventually_lt_gatedBallExitTime hX'_cont h0 t)] with n hn
        dsimp only [F_n, r_n]; rw [ite_eq_left hn.le]
      have hfatou : ∫⁻ ω, ENNReal.ofReal (Real.exp (β * (t : ℝ)) * ((X' t ω).ofLp i) ^ 2) ∂P ≤
          ENNReal.ofReal (C' * p i) := by
        rw [← lintegral_congr_ae hae_lim]
        refine (lintegral_liminf_le' fun n ↦
          (hFn_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal).trans
          (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n ↦ by
            rw [← ofReal_integral_eq_lintegral_ofReal (hFn_int n)
              (.of_forall fun _ ↦ by dsimp only [F_n]; split_ifs <;> positivity)]
            exact ENNReal.ofReal_le_ofReal (h_bd_w n t i)))
      have hsm_e : StronglyMeasurable (fun ω ↦ Real.exp (β * (t : ℝ)) * ((X' t ω).ofLp i) ^ 2) :=
        stronglyMeasurable_const.mul
          (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).pow 2).comp_stronglyMeasurable
            ((hX'_ad t).mono (𝒢.le t) le_rfl).stronglyMeasurable)
      have hInt_e : Integrable (fun ω ↦ Real.exp (β * (t : ℝ)) * ((X' t ω).ofLp i) ^ 2) P :=
        ⟨hsm_e.aestronglyMeasurable, by
          change ∫⁻ ω, ‖Real.exp (β * (t : ℝ)) * ((X' t ω).ofLp i) ^ 2‖ₑ ∂P < ⊤
          simpa only [Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))] using
            hfatou.trans_lt ENNReal.ofReal_lt_top⟩
      refine ⟨(hInt_e.const_mul (Real.exp (-(β * (t : ℝ))))).congr (.of_forall fun ω ↦ by
        dsimp only; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]), ?_⟩
      have hc : ∫ ω, Real.exp (β * (t : ℝ)) * ((X' t ω).ofLp i) ^ 2 ∂P ≤ C' * p i := by
        rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ by positivity)
          hsm_e.aestronglyMeasurable]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou).trans_eq
          (ENNReal.toReal_ofReal (mul_pos hC'_pos (hp_pos i)).le)
      rw [integral_const_mul] at hc
      rw [show Real.exp (-β * (t : ℝ)) = (Real.exp (β * (t : ℝ)))⁻¹ by rw [← Real.exp_neg, neg_mul]]
      exact (le_mul_inv_iff₀ (Real.exp_pos _)).mpr (by linarith)
    have hnorm_sq (t : ℝ≥0) :
        (fun ω ↦ ‖X' t ω‖ ^ 2) = fun ω ↦ ∑ i : Fin d, ((X' t ω).ofLp i) ^ 2 :=
      funext fun ω ↦ by simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hX'_int (t : ℝ≥0) : Integrable (fun ω ↦ ‖X' t ω‖ ^ 2) P := by
      rw [hnorm_sq t]; exact integrable_finsetSum Finset.univ fun i _ ↦ (hcoord t i).1
    refine (isContinuousMSES_iff).mpr ⟨hβ_pos, fun t ↦
      (hX'_int t).congr (hX'_ind.mono fun ω hω ↦ congrArg (fun v ↦ ‖v‖ ^ 2) (hω t)),
      C' * ∑ i : Fin d, p i,
      mul_pos hC'_pos (Finset.sum_pos (fun i _ ↦ hp_pos i) Finset.univ_nonempty), fun t ↦ ?_⟩
    rw [← integral_congr_ae (hX'_ind.mono fun ω hω ↦ congrArg (fun v ↦ ‖v‖ ^ 2) (hω t)),
      hnorm_sq t, integral_finsetSum Finset.univ fun i _ ↦ (hcoord t i).1]
    exact (Finset.sum_le_sum fun i _ ↦ (hcoord t i).2).trans_eq
      (by rw [← Finset.sum_mul, Finset.mul_sum])

/-- **Theorem 1 (`\label{Theorem1}`, `main.tex:189-207`)**: under Assumptions 2.1 and 2.2 together
with `ConditionChangshu a b p`, the SDDE has a unique global strong solution (which is strongly
`ℱ`-predictable), and there exists `β > 0` such that every strong solution is mean square
exponentially stable at rate `β`. -/
theorem theorem1 {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ l, ∀ᵐ ω ∂P, Continuous (fun t ↦ B l t ω))
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h21 : Assumption21 f g)
    {a b : Fin d → Fin d → ℝ} (hmat : ComponentwiseKhasminskiiMatrix f g a b)
    {p : Fin d → ℝ} (hcs : ConditionChangshu a b p) :
    (∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsStronglyPredictable ℱ X ∧ IsMultiBrownianDelaySDESolution hB τf ξ f g X) ∧
    (∀ X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      IsMultiBrownianDelaySDESolution hB τf ξ f g X →
      IsMultiBrownianDelaySDESolution hB τf ξ f g Y →
      X ≡ᵐ[P] Y) ∧
    (∃ β : ℝ, 0 < β ∧
      ∀ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
        IsMultiBrownianDelaySDESolution hB τf ξ f g X → IsContinuousMSES P β X) :=
  have heu := theorem1_exists_unique hB hcB hτf hξ h21 (assumption22_iff.mpr ⟨a, b, hmat⟩)
  ⟨heu.1, heu.2, theorem1_mses hB hcB hτf hξ h21 hmat hcs⟩

end MSESHelpers

end Papers.arxiv_2306_12116

end
end
