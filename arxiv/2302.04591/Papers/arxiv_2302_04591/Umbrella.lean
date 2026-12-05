module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zacharie Ales, Sourour Elloumi, "Compact
   MILP formulations for the $p$-center problem", arXiv:2302.04591,
   https://arxiv.org/abs/2302.04591, DOI: https://doi.org/10.1007/978-3-319-96151-4_2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04591.Defs
public import Papers.arxiv_2302_04591.FormulationCP1
public import Papers.arxiv_2302_04591.FormulationCP2
public import Papers.arxiv_2302_04591.TwoStepAlgorithm

/-!
# Compact MILP Formulations for the $p$-Center Problem

Complete Lean 4 formalization of Zacharie Ales and Sourour Elloumi,
*"Compact MILP formulations for the $p$-center problem"* (`arXiv:2302.04591`).

## Main declarations

* `Papers.arxiv_2302_04591.Defs`: combinatorial $p$-center problem (`PCenterInstance`,
  `optRadius`), distinct distance sequence (`sortedDist`), and classical MILP formulations
  $(P_1)$, $(P_2)$, $(P_3)$, $(P_4)$.
* `Papers.arxiv_2302_04591.FormulationCP1`: $z$-ordering inequalities (`IsZOrdered`), augmented
  formulation $(P_2')$, client jump sets $S_i$ (`jumpIndices`, `card_jumpIndices_le_min`),
  compact formulation $(CP_1)$, MILP validity (`optValCP1_eq_optRadius`), and LP relaxation
  equivalence $v(\overline{CP_1}) = v(\overline{P_2})$ (`optValCP1LP_eq_optValP2LP`).
* `Papers.arxiv_2302_04591.FormulationCP2`: compact formulation $(CP_2)$, MILP validity
  (`optRadiusFromCP2_eq_optRadius`, `exists_optValCP2_eq_cast`), unit-step rank distance
  assumption (`IsRankDistances`), and LP relaxation comparison
  $v(\overline{CP_2}) \le v(\overline{CP_1})$ (`optValCP2LP_le_optValCP1LP`).
* `Papers.arxiv_2302_04591.TwoStepAlgorithm`: initial bounds $LB_0, UB_0$, distance clamping,
  dominated facility and client reductions, two-step exact algorithm (`twoStepAlgorithm_exact`),
  and equivalence of Step 1's fixed point with Elloumi–Labbé–Pochet's $LB^*$
  (`step1FixedPoint_eq_elloumiLBStar`).
* `step1IterCP1`, `step1BoundCP1`: Step 1 lower-bound lifting instantiated with $(CP_1)$,
  matching Step 1 over $(P_2)$ and converging to $LB^*$.

## Source correspondence

* Section 1 (`pcenters_isco.tex:109-222`): `PCenterInstance`, `optRadius`, `sortedDist`,
  `IsFeasibleP1`, `optValP1_eq_optRadius`, `IsFeasibleP2`, `optValP2_eq_optRadius`,
  `IsFeasibleP3`, `IsFeasibleP4`, `optValP3LP_le_optValP4LP`.
* Section 2.1 (`pcenters_isco.tex:226-374`): `IsZOrdered`, `IsFeasibleP2Prime`,
  `optValP2PrimeLP_eq_optValP2LP`, `nearFacilities`, `jumpIndices`, `card_jumpIndices_le_min`,
  `activeIndices`, `card_activeIndices_sum_le`, `IsFeasibleCP1`, `optValCP1_eq_optRadius`,
  `optValCP1LP_eq_optValP2LP`.
* Section 2.2 (`pcenters_isco.tex:376-511`): `CP2Point`, `IsFeasibleCP2`,
  `exists_feasibleCP2_of_feasibleCP1`, `exists_feasibleCP1_of_feasibleCP2`,
  `optRadiusFromCP2_eq_optRadius`, `IsRankDistances`, `optValCP2LP_le_optValCP1LP`.
* Section 3 (`pcenters_isco.tex:519-622`, Figure 1): `lb0`, `ub0`, `lb0_le_optRadius`,
  `optRadius_le_ub0`, `clampDistances`, `optRadius_clampDistances_eq`,
  `card_distinctDistances_clampDistances_le`, `IsDominatedFacility`, `optRadius_removeFacility_eq`,
  `IsDominatedClient`, `optRadius_removeClient_eq`, `roundUpToDist`, `step1Iter`, `step1Bound`,
  `twoStepAlgorithm`, `twoStepAlgorithm_exact`, `elloumiLBStar`,
  `step1FixedPoint_eq_elloumiLBStar`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2302_04591

@[expose] public section

section MainSummary

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- One outer Step 1 lower-bound lifting iteration instantiated with compact formulation
$(CP_1)$. -/
noncomputable def step1IterCP1 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (ub lb : ℝ) : ℝ :=
  roundUpToDist I (optValCP1LP (clampDistances I lb ub))

/-- `n` outer iterations of Step 1 lower-bound lifting instantiated with $(CP_1)$. -/
noncomputable def step1BoundCP1 (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (ub lb_init : ℝ) (n : ℕ) : ℝ :=
  (step1IterCP1 I ub)^[n] lb_init

lemma step1IterCP1_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ] (ub lb : ℝ) :
    step1IterCP1 I ub lb = roundUpToDist I (optValCP1LP (clampDistances I lb ub)) :=
  rfl

lemma step1BoundCP1_def (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (ub lb_init : ℝ) (n : ℕ) :
    step1BoundCP1 I ub lb_init n = (step1IterCP1 I ub)^[n] lb_init :=
  rfl

/-- Applying Step 1 with $(CP_1)$ yields the exact same iterate as applying Step 1 with $(P_2)$,
and hence converges to Elloumi–Labbé–Pochet's lower bound $LB^*$. -/
theorem step1IterCP1_eq_step1Iter (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) (ub lb : ℝ) :
    step1IterCP1 I ub lb = step1Iter I ub lb := by
  rw [step1IterCP1_def, step1Iter_def, optValCP1LP_eq_optValP2LP (clampDistances I lb ub) hp]

theorem step1BoundCP1_eq_elloumiLBStar (I : PCenterInstance ι κ) [Nonempty ι] [Nonempty κ]
    (hp : 1 ≤ I.p) {ub : ℝ} (hub : optRadius I ≤ ub) :
    step1BoundCP1 I ub (lb0 I) (numDistinctSteps I + 1) = elloumiLBStar I := by
  have hiter : step1IterCP1 I ub = step1Iter I ub :=
    funext fun lb ↦ step1IterCP1_eq_step1Iter I hp ub lb
  rw [step1BoundCP1_def, hiter]
  exact step1FixedPoint_eq_elloumiLBStar I hp hub

end MainSummary

end

end Papers.arxiv_2302_04591
