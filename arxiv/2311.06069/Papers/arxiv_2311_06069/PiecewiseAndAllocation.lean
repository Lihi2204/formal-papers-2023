module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Briant, Paul Mycek, Mayeul
   Destouches, Olivier Goux, Serge Gratton, Selime Gürol, Ehouarn Simon, Anthony T. Weaver, "A
   filtered multilevel Monte Carlo method for estimating the expectation of cell-centered
   discretized random fields", arXiv:2311.06069, https://arxiv.org/abs/2311.06069, DOI:
   https://doi.org/10.1615/Int.J.UncertaintyQuantification.2025057754. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.Multilevel.Allocation
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piecewise-Constant Discretization and Optimal MLMC Sample Allocation

Formalization of Section 2.5 (`\label{sec:pract-cons}`, discrete $\mathbb{P}^0$ representation
and optimal sample allocation) of Briant et al. (`arXiv:2311.06069`): piecewise-constant cell
interpolation, canonical nested prolongation, budget-constrained optimal sample counts via
Cauchy--Schwarz, strict improvement over single-level Monte Carlo, and an explicit 2-level
improvement witness.

## Source correspondence

- `body-final.tex`, Section 2.5:
  - Discrete $\mathbb{P}^0$ setting: `piecewiseConstInterp`, `piecewiseConstInterp_zero`,
    `piecewiseConstInterp_add`, `piecewiseConstInterp_smul`, `piecewiseConstInterp_eq_of_mem`,
    `piecewiseConstInterp_injective`, `canonicalNestedProlongation`,
    `piecewiseConstInterp_canonicalNestedProlongation`.
  - Optimal sample allocation: `pairCost`, `budgetSumS`,
    `totalPairCost`, `totalMLMCVariance`, `optimalSampleReal`, `optimalSampleCount`,
    `totalPairCost_optimalSampleReal_eq`, `totalMLMCVariance_optimalSampleReal_eq`,
    `sq_budgetSumS_le_totalMLMCVariance_mul_totalPairCost`,
    `totalMLMCVariance_optimalSampleReal_le`,
    `totalMLMCVariance_optimalSampleReal_lt_singleLevel_iff`,
    `optimal_allocation_strict_improvement_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_06069

open Finset ProbabilityTheory

/-! ### Discrete $\mathbb{P}^0$ setting and nested prolongation -/

section PiecewiseConstant

/-- Piecewise-constant functional representation $u = \sum_i u_i \mathbf{1}_{T_i}$ on a
tessellation `T : Fin n → Set (EuclideanSpace ℝ (Fin d))`. -/
noncomputable def piecewiseConstInterp {d n : ℕ} (T : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (u : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin n, u i * (T i).indicator (fun _ ↦ (1 : ℝ)) x

/-- Definitional expansion of `piecewiseConstInterp`. -/
lemma piecewiseConstInterp_def {d n : ℕ} (T : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (u : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    piecewiseConstInterp T u x = ∑ i : Fin n, u i * (T i).indicator (fun _ ↦ (1 : ℝ)) x := rfl

/-- Zero coefficient vector produces the zero piecewise-constant function. -/
@[simp] theorem piecewiseConstInterp_zero {d n : ℕ} (T : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : piecewiseConstInterp T 0 x = 0 := by
  simp [piecewiseConstInterp_def]

/-- Additivity of `piecewiseConstInterp` in the discrete coefficient vector. -/
theorem piecewiseConstInterp_add {d n : ℕ} (T : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (u v : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    piecewiseConstInterp T (u + v) x = piecewiseConstInterp T u x + piecewiseConstInterp T v x := by
  simp [piecewiseConstInterp_def, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `piecewiseConstInterp` in the discrete coefficient vector. -/
theorem piecewiseConstInterp_smul {d n : ℕ} (T : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (c : ℝ) (u : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    piecewiseConstInterp T (c • u) x = c * piecewiseConstInterp T u x := by
  simp [piecewiseConstInterp_def, Finset.mul_sum, mul_assoc]

/-- Evaluation of a piecewise-constant field inside cell `T j` equals `u j` on pairwise disjoint
cells. -/
theorem piecewiseConstInterp_eq_of_mem {d n : ℕ}
    {T : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hT : Pairwise (fun i j ↦ Disjoint (T i) (T j)))
    (u : Fin n → ℝ) {j : Fin n} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ T j) :
    piecewiseConstInterp T u x = u j := by
  rw [piecewiseConstInterp_def, Finset.sum_eq_single j]
  · simp [hx]
  · intro i _ hij; simp [(hT hij).notMem_of_mem_right hx]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Injectivity of `piecewiseConstInterp T` on pairwise disjoint nonempty cells. -/
theorem piecewiseConstInterp_injective {d n : ℕ}
    {T : Fin n → Set (EuclideanSpace ℝ (Fin d))} (hT : Pairwise (fun i j ↦ Disjoint (T i) (T j)))
    (hne : ∀ j, (T j).Nonempty) : Function.Injective (piecewiseConstInterp T) := by
  intro u v huv; ext j; obtain ⟨x, hx⟩ := hne j
  simpa only [piecewiseConstInterp_eq_of_mem hT _ hx] using congrFun huv x

/-- Canonical nested $\mathbb{P}^0$ prolongation copying coarse cell values onto fine child
cells. -/
def canonicalNestedProlongation {n_c n_f : ℕ} (parent : Fin n_f → Fin n_c)
    (u : Fin n_c → ℝ) : Fin n_f → ℝ := fun j ↦ u (parent j)

/-- Definitional expansion of `canonicalNestedProlongation`. -/
lemma canonicalNestedProlongation_def {n_c n_f : ℕ} (parent : Fin n_f → Fin n_c)
    (u : Fin n_c → ℝ) (j : Fin n_f) :
    canonicalNestedProlongation parent u j = u (parent j) := rfl

/-- Canonical nested prolongation induces the exact identity injection on $\mathbb{P}^0$ fields
over nested tessellations `T_f j ⊆ T_c (parent j)`. -/
theorem piecewiseConstInterp_canonicalNestedProlongation {d n_c n_f : ℕ}
    {T_c : Fin n_c → Set (EuclideanSpace ℝ (Fin d))}
    {T_f : Fin n_f → Set (EuclideanSpace ℝ (Fin d))}
    (hTc : Pairwise (fun i j ↦ Disjoint (T_c i) (T_c j)))
    (hTf : Pairwise (fun i j ↦ Disjoint (T_f i) (T_f j))) (parent : Fin n_f → Fin n_c)
    (hsub : ∀ j, T_f j ⊆ T_c (parent j)) (u : Fin n_c → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ ⋃ j, T_f j) :
    piecewiseConstInterp T_f (canonicalNestedProlongation parent u) x =
      piecewiseConstInterp T_c u x := by
  obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
  rw [piecewiseConstInterp_eq_of_mem hTf _ hxj,
    piecewiseConstInterp_eq_of_mem hTc _ (hsub j hxj), canonicalNestedProlongation_def]

end PiecewiseConstant

/-! ### Optimal sample allocation -/

section OptimalAllocation

/-- Combined pair evaluation cost $\mathcal{C}_\ell + \mathcal{C}_{\ell-1}$ with convention
$\mathcal{C}_{-1} = 0$. -/
def pairCost (C : ℕ → ℝ) (ℓ : ℕ) : ℝ := if ℓ = 0 then C 0 else C ℓ + C (ℓ - 1)

/-- Definitional expansion of `pairCost`. -/
lemma pairCost_def (C : ℕ → ℝ) (ℓ : ℕ) :
    pairCost C ℓ = if ℓ = 0 then C 0 else C ℓ + C (ℓ - 1) := rfl

/-- Cost-variance sum $\mathcal{S}_L = \sum_{\ell=0}^L \sqrt{\mathcal{V}_\ell
(\mathcal{C}_\ell + \mathcal{C}_{\ell-1})}$. -/
noncomputable def budgetSumS (L : ℕ) (V C : ℕ → ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.range (L + 1), Real.sqrt (V ℓ * pairCost C ℓ)

/-- Definitional expansion of `budgetSumS`. -/
lemma budgetSumS_def (L : ℕ) (V C : ℕ → ℝ) :
    budgetSumS L V C = ∑ ℓ ∈ Finset.range (L + 1), Real.sqrt (V ℓ * pairCost C ℓ) := rfl

/-- Total multilevel cost $\sum_{\ell=0}^L M_\ell (\mathcal{C}_\ell + \mathcal{C}_{\ell-1})$. -/
noncomputable def totalPairCost (L : ℕ) (M C : ℕ → ℝ) : ℝ := mlmcTotalCost (L + 1) M (pairCost C)

/-- Definitional expansion of `totalPairCost`. -/
lemma totalPairCost_def (L : ℕ) (M C : ℕ → ℝ) :
    totalPairCost L M C = mlmcTotalCost (L + 1) M (pairCost C) := rfl

/-- Total multilevel variance $\sum_{\ell=0}^L \mathcal{V}_\ell / M_\ell$. -/
noncomputable def totalMLMCVariance (L : ℕ) (M V : ℕ → ℝ) : ℝ := mlmcTotalVariance (L + 1) M V

/-- Definitional expansion of `totalMLMCVariance`. -/
lemma totalMLMCVariance_def (L : ℕ) (M V : ℕ → ℝ) :
    totalMLMCVariance L M V = mlmcTotalVariance (L + 1) M V := rfl

/-- Continuous optimal sample allocation $M_\ell^* = \frac{\mathcal{C}}{\mathcal{S}_L}
\sqrt{\mathcal{V}_\ell / (\mathcal{C}_\ell + \mathcal{C}_{\ell-1})}$. -/
noncomputable def optimalSampleReal (L : ℕ) (budget : ℝ) (V C : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  (budget / budgetSumS L V C) * Real.sqrt (V ℓ / pairCost C ℓ)

/-- Definitional expansion of `optimalSampleReal`. -/
lemma optimalSampleReal_def (L : ℕ) (budget : ℝ) (V C : ℕ → ℝ) (ℓ : ℕ) :
    optimalSampleReal L budget V C ℓ =
      (budget / budgetSumS L V C) * Real.sqrt (V ℓ / pairCost C ℓ) := rfl

/-- Integer optimal sample count $M_\ell = \max(1, \lfloor M_\ell^* \rfloor)$. -/
noncomputable def optimalSampleCount (L : ℕ) (budget : ℝ) (V C : ℕ → ℝ) (ℓ : ℕ) : ℕ :=
  max 1 (Nat.floor (optimalSampleReal L budget V C ℓ))

/-- Definitional expansion of `optimalSampleCount`. -/
lemma optimalSampleCount_def (L : ℕ) (budget : ℝ) (V C : ℕ → ℝ) (ℓ : ℕ) :
    optimalSampleCount L budget V C ℓ =
      max 1 (Nat.floor (optimalSampleReal L budget V C ℓ)) := rfl

/-- `optimalSampleCount` is strictly positive at every level. -/
theorem optimalSampleCount_pos (L : ℕ) (budget : ℝ) (V C : ℕ → ℝ) (ℓ : ℕ) :
    0 < optimalSampleCount L budget V C ℓ := by simp [optimalSampleCount_def]

/-- Exact budget attainment of the continuous optimal allocation `optimalSampleReal`. -/
theorem totalPairCost_optimalSampleReal_eq {L : ℕ} {budget : ℝ} {V C : ℕ → ℝ}
    (hS : 0 < budgetSumS L V C) (hV : ∀ ℓ ≤ L, 0 ≤ V ℓ) (hC : ∀ ℓ ≤ L, 0 ≤ pairCost C ℓ) :
    totalPairCost L (optimalSampleReal L budget V C) C = budget := by
  rw [totalPairCost_def, mlmcTotalCost_apply]
  have hterm : ∑ ℓ ∈ Finset.range (L + 1), optimalSampleReal L budget V C ℓ * pairCost C ℓ =
      (budget / budgetSumS L V C) * budgetSumS L V C := by
    rw [budgetSumS_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    rw [optimalSampleReal_def, mul_assoc]; congr 1
    by_cases hC0 : pairCost C ℓ = 0
    · simp [hC0]
    · have hCpos : 0 < pairCost C ℓ := lt_of_le_of_ne (hC ℓ hℓ_le) (Ne.symm hC0)
      calc Real.sqrt (V ℓ / pairCost C ℓ) * pairCost C ℓ
          = Real.sqrt (V ℓ / pairCost C ℓ) * Real.sqrt (pairCost C ℓ * pairCost C ℓ) := by
              rw [Real.sqrt_mul_self hCpos.le]
        _ = Real.sqrt ((V ℓ / pairCost C ℓ) * (pairCost C ℓ * pairCost C ℓ)) := by
              rw [← Real.sqrt_mul (div_nonneg (hV ℓ hℓ_le) hCpos.le)]
        _ = Real.sqrt (V ℓ * pairCost C ℓ) := by congr 1; field_simp [hCpos.ne']
  rw [hterm, div_mul_cancel₀ _ hS.ne']

/-- Total MLMC variance under `optimalSampleReal` equals $\mathcal{S}_L^2 / \mathcal{C}$. -/
theorem totalMLMCVariance_optimalSampleReal_eq {L : ℕ} {budget : ℝ} {V C : ℕ → ℝ}
    (hb : 0 < budget) (hV : ∀ ℓ ≤ L, 0 < V ℓ) (hC : ∀ ℓ ≤ L, 0 < pairCost C ℓ) :
    totalMLMCVariance L (optimalSampleReal L budget V C) V = budgetSumS L V C ^ 2 / budget := by
  have hSpos : 0 < budgetSumS L V C := Finset.sum_pos (fun ℓ hℓ ↦ Real.sqrt_pos.mpr (mul_pos
    (hV ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)))
    (hC ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)))))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos L)⟩
  rw [totalMLMCVariance_def, mlmcTotalVariance_apply]
  have hterm : ∑ ℓ ∈ Finset.range (L + 1), V ℓ / optimalSampleReal L budget V C ℓ =
      (budgetSumS L V C / budget) * budgetSumS L V C := by
    rw [budgetSumS_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    have hVpos := hV ℓ hℓ_le; have hCpos := hC ℓ hℓ_le
    have hsqpos : 0 < Real.sqrt (V ℓ / pairCost C ℓ) := Real.sqrt_pos.mpr (div_pos hVpos hCpos)
    have hmul : Real.sqrt (V ℓ / pairCost C ℓ) * Real.sqrt (V ℓ * pairCost C ℓ) = V ℓ := by
      rw [← Real.sqrt_mul (div_nonneg hVpos.le hCpos.le)]
      have heq : (V ℓ / pairCost C ℓ) * (V ℓ * pairCost C ℓ) = V ℓ * V ℓ := by
        field_simp [hCpos.ne']
      rw [heq, Real.sqrt_mul_self hVpos.le]
    calc V ℓ / optimalSampleReal L budget V C ℓ
        = (Real.sqrt (V ℓ / pairCost C ℓ) * Real.sqrt (V ℓ * pairCost C ℓ)) /
            ((budget / budgetSumS L V C) * Real.sqrt (V ℓ / pairCost C ℓ)) := by
              rw [hmul, optimalSampleReal_def]
      _ = (budgetSumS L V C / budget) * Real.sqrt (V ℓ * pairCost C ℓ) := by
            field_simp [hb.ne', hSpos.ne', hsqpos.ne']
  rw [hterm, sq]; ring

/-- Cauchy--Schwarz inequality $\mathcal{S}_L^2 \le \mathcal{V}_{\mathrm{MLMC}}
\cdot \mathcal{C}_{\mathrm{pair}}$. -/
theorem sq_budgetSumS_le_totalMLMCVariance_mul_totalPairCost {L : ℕ} {M V C : ℕ → ℝ}
    (hV : ∀ ℓ ≤ L, 0 ≤ V ℓ) (hC : ∀ ℓ ≤ L, 0 ≤ pairCost C ℓ) (hM : ∀ ℓ ≤ L, 0 < M ℓ) :
    budgetSumS L V C ^ 2 ≤ totalMLMCVariance L M V * totalPairCost L M C :=
  sq_sum_sqrt_mul_le_mlmcTotalVariance_mul_mlmcTotalCost
    (fun ℓ hℓ ↦ hV ℓ (Nat.lt_succ_iff.mp hℓ)) (fun ℓ hℓ ↦ hC ℓ (Nat.lt_succ_iff.mp hℓ))
    (fun ℓ hℓ ↦ hM ℓ (Nat.lt_succ_iff.mp hℓ))

/-- Optimality of `optimalSampleReal` among all strictly positive sample allocations within the
budget `budget`. -/
theorem totalMLMCVariance_optimalSampleReal_le {L : ℕ} {budget : ℝ} {M V C : ℕ → ℝ}
    (hb : 0 < budget) (hV : ∀ ℓ ≤ L, 0 < V ℓ) (hC : ∀ ℓ ≤ L, 0 < pairCost C ℓ)
    (hM : ∀ ℓ ≤ L, 0 < M ℓ) (hcost : totalPairCost L M C ≤ budget) :
    totalMLMCVariance L (optimalSampleReal L budget V C) V ≤ totalMLMCVariance L M V := by
  rw [totalMLMCVariance_optimalSampleReal_eq hb hV hC]
  have hcs := sq_budgetSumS_le_totalMLMCVariance_mul_totalPairCost
    (fun ℓ hℓ ↦ (hV ℓ hℓ).le) (fun ℓ hℓ ↦ (hC ℓ hℓ).le) hM
  have hpos : 0 < totalPairCost L M C := by
    rw [totalPairCost_def, mlmcTotalCost_apply]
    exact Finset.sum_pos (fun ℓ hℓ ↦ mul_pos
      (hM ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)))
      (hC ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))))
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos L)⟩
  exact (div_le_div_of_nonneg_left (sq_nonneg _) hpos hcost).trans ((div_le_iff₀ hpos).mpr hcs)

/-- Necessary and sufficient criterion $\mathcal{S}_L^2 < \mathcal{C}_L \mathcal{V}_{\mathrm{fin}}$
for optimal MLMC to strictly outperform single-level MC at the same budget. -/
theorem totalMLMCVariance_optimalSampleReal_lt_singleLevel_iff {L : ℕ}
    {budget V_finest : ℝ} {V C : ℕ → ℝ} (hb : 0 < budget) (hCL : 0 < C L)
    (hV : ∀ ℓ ≤ L, 0 < V ℓ) (hC : ∀ ℓ ≤ L, 0 < pairCost C ℓ) :
    budgetSumS L V C ^ 2 < C L * V_finest ↔
      totalMLMCVariance L (optimalSampleReal L budget V C) V < V_finest / (budget / C L) := by
  rw [totalMLMCVariance_optimalSampleReal_eq hb hV hC]
  have hsingle : V_finest / (budget / C L) = (C L * V_finest) / budget := by
    field_simp [hb.ne', hCL.ne']
  rw [hsingle]; exact (div_lt_div_iff_of_pos_right hb).symm

/-- Non-degenerate 2-level example demonstrating strict variance reduction of optimal MLMC
over single-level Monte Carlo at equal budget. -/
theorem optimal_allocation_strict_improvement_witness :
    let V_w : ℕ → ℝ := fun ℓ ↦ if ℓ = 0 then 4 else 1
    let C_w : ℕ → ℝ := fun ℓ ↦ if ℓ = 0 then 1 else 10
    totalMLMCVariance 1 (optimalSampleReal 1 100 V_w C_w) V_w < 4 / (100 / C_w 1) := by
  intro V_w C_w
  rw [← totalMLMCVariance_optimalSampleReal_lt_singleLevel_iff (L := 1) (budget := 100)
    (V_finest := 4) (by norm_num) (by norm_num [C_w])
    (fun ℓ hℓ ↦ by interval_cases ℓ <;> norm_num [V_w])
    (fun ℓ hℓ ↦ by interval_cases ℓ <;> norm_num [pairCost_def, C_w])]
  have hp0 : pairCost C_w 0 = 1 := rfl
  have hp1 : pairCost C_w 1 = 11 := by simp [pairCost_def, C_w]; norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
  have hS : budgetSumS 1 V_w C_w = 2 + Real.sqrt 11 := by
    rw [budgetSumS_def, Finset.sum_range_succ, Finset.sum_range_one, hp0, hp1]
    simp only [V_w, ↓reduceIte, Nat.one_ne_zero, one_mul, mul_one]; rw [hsqrt4]
  have hsqrt11 : Real.sqrt 11 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hSnonneg : 0 ≤ budgetSumS 1 V_w C_w := by rw [hS]; positivity
  have hsq : budgetSumS 1 V_w C_w ^ 2 < 36 := by
    nlinarith [show budgetSumS 1 V_w C_w < 6 by linarith]
  linarith [show C_w 1 * 4 = 40 by norm_num [C_w]]

end OptimalAllocation

end Papers.arxiv_2311_06069
