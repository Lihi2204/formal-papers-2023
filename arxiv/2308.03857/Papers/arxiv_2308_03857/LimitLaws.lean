module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran R. Bhutani, Ravi Kalpathy, Hosam
   Mahmoud, "Degrees in random $m$-ary hooking networks", arXiv:2308.03857 (v1),
   https://arxiv.org/abs/2308.03857v1, DOI: https://doi.org/10.32408/compositionality-5-6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.PolyaUrn.Basic
public import PaperLib.Probability.MarkovChain.PolyaUrn.Lyapunov
public import PaperLib.Probability.MarkovChain.PolyaUrn.StrongLaw
public import PaperLib.Probability.MarkovChain.PolyaUrn.CentralLimitTheorem
public import Papers.arxiv_2308_03857.NetworkProcess
public import Papers.arxiv_2308_03857.Seeds
public import Papers.arxiv_2308_03857.Spectrum
import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Strong Laws and Joint Gaussian Central Limit Theorems for $m$-ary Hooking Networks

This module formalizes the asymptotic limit laws for random $m$-ary hooking networks from
Bhutani, Kalpathy, and Mahmoud (`arXiv:2308.03857v1`, Sections 2, 4, and 5.3--5.4) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Urn--network process bridge and zero-sum spectrum**: certifies that the canonical trajectory
   process `(hookingNetworkMeasure S htau hm, Filtration.piLE, virtualVec, chosenColor)` satisfies
   `ProbabilityTheory.IsBalancedPolyaUrnProcess` whenever `0 < m`, `2 ≤ S.tau0`, and
   `¬ (m = 1 ∧ S.tau0 = 2)`, and transfers the zero-sum hyperplane characteristic polynomial from
   `Papers.arxiv_2308_03857.charpoly_conj_zeroSumSubmodule` to establish the Hurwitz and
   small-index spectral bounds `z.re ≤ -1 < 0 < θ / 2`.
2. **Degree--virtual--draw affine bridge**: constructs the deterministic `(m+1)k × mk` linear map
   `degreeMapMatrix S m` and offset `degreeMapOffset S m`, proving the pathwise affine relation
   `Dₙ = M_D Xₙ + c_D`, the eigenvector image identity `M_D (θ v₁) = D*`, and total limit sum
   `∑ D* = τ₀ - 1`.
3. **Strong laws and statement discrepancies**: proves the Athreya--Karlin strong laws for `Xₙ`,
   `Yₙ`, and the repaired degree vector `Dₙ`, together with a concrete disproof of the unscaled
   active-block limit formula in `Thm:strong` and Section 5.4 on `loopedK4Seed` (`m = 2`).
4. **Remark 4.1 and Example 4.1 (`pathTwoSeed`, `m = 1`)**: derives exact pathwise formulas for
   the non-invertible `P₂` unary network (`A = 0`, `D_{n,1} = 2`, `D_{n,2} = Y_{n,1} = n`) and
   refutes the literal formula `D_{n,2} = n Y_{n,1}`.
5. **Multivariate Gaussian CLTs and statement discrepancies**: proves the `mk`-dimensional
   virtual-node CLT and the repaired `(m+1)k`-dimensional degree-vector CLT (valid even in
   degenerate seeds where `S.mult S.hookIdx = 1`), and refutes the `mk`-dimension and unscaled
   centering in `Thm:CLT`.
6. **Corollary 5.1**: specializes the strong law and CLT to unary
   networks (`m = 1`, `3 ≤ S.tau0`) and characterizes nondegeneracy (`1 < S.mult S.hookIdx`).

## Main declarations

* `Papers.arxiv_2308_03857.isBalancedPolyaUrnProcess_hookingNetworkMeasure`,
  `Papers.arxiv_2308_03857.charpoly_urnZeroSumCLM`: Pólya urn bridge and zero-sum spectrum.
* `Papers.arxiv_2308_03857.limitDegreeVec`, `degreeMapMatrix`, `degreeMapOffset`,
  `degreeVec_eq_degreeMapMatrix_mulVec_add`, `sum_limitDegreeVec_eq`: degree affine bridge.
* `Papers.arxiv_2308_03857.ae_tendsto_inv_smul_virtualVec`, `ae_tendsto_inv_smul_drawVec`,
  `ae_tendsto_inv_smul_degreeVec`, `thm_strong_unscaled_formula_disproof`: SLLNs and disproof.
* `Papers.arxiv_2308_03857.pathTwoSeed_unary_state_eq`, `pathTwoSeed_unary_ae_tendsto`,
  `example41_linear_relation_disproof`: Remark 4.1 and Example 4.1.
* `Papers.arxiv_2308_03857.asymptoticVirtualCov`, `asymptoticDegreeCov`,
  `tendstoInDistribution_inv_sqrt_sub_virtualVec`, `tendstoInDistribution_inv_sqrt_sub_degreeVec`,
  `thm_clt_dimension_and_centering_disproof`: Gaussian CLTs and disproofs.
* `Papers.arxiv_2308_03857.limitDegreeVec_unary_active`, `limitDegreeVec_unary_inactive`,
  `corollary_unary_slln`, `corollary_unary_clt`, `unary_nondegenerate_iff`,
  `unary_degenerate_limit_eq_zero`, `pawSeed_unary_slln_and_clt`: Corollary 5.1.

## Source correspondence

Source file: `main.tex` (`arXiv:2308.03857v1`):

* Section 2 (`\label{Sec:Polya}`, lines 722--834) and Section 4 (`\label{Sec:Gaussian}`, lines
  1246--1413).
* Section 5.1 (`\label{Cor:unarynondegen}`, lines 1417--1453) and Section 5.3--5.4
  (`\label{Subsec:unarydegen}`, lines 1563--1895).

## Formalization notes

Statement discrepancies in `main.tex` (`arXiv:2308.03857v1`), each formally refuted and repaired:
1. `\label{Thm:strong}` (lines 1281--1288) and Section 5.4 (lines 1851--1858) omit the factor
   `1 / (m - s)` on active blocks `0 ≤ s < m` (`thm_strong_unscaled_formula_disproof`).
2. Example 4.1 (line 1370) states `D_{n,2} = n Y_{n,1}` instead of `D_{n,2} = Y_{n,1} = n`
   (`example41_linear_relation_disproof`).
3. `\label{Thm:CLT}` (lines 1391--1402) writes `N(0_{mk}, Σ_{mk})` and "`mk` components of
   `\vecD_n`" for the `(m + 1)k`-dimensional degree vector, and Section 5.4 (lines 1864--1877)
   omits the factor `n` in the centering mean (`thm_clt_dimension_and_centering_disproof`).
-/

public section

namespace Papers.arxiv_2308_03857

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

universe u v

/-! ### 1. Urn--Network Process Bridge and Zero-Sum Spectrum -/

section ProcessBridge

/-- The canonical `m`-ary hooking trajectory measure `hookingNetworkMeasure S htau hm` satisfies
`ProbabilityTheory.IsBalancedPolyaUrnProcess` whenever `0 < m`, `2 ≤ S.tau0`, and
`¬ (m = 1 ∧ S.tau0 = 2)`. -/
theorem isBalancedPolyaUrnProcess_hookingNetworkMeasure {V : Type u} {E : Type v}
    (S : HookingSeed V E) [Fintype V] [DecidableEq V]
    (htau : 2 ≤ S.tau0) {m : ℕ} (hm : 0 < m) (hne : ¬ (m = 1 ∧ S.tau0 = 2)) :
    ProbabilityTheory.IsBalancedPolyaUrnProcess
      (replacementMatrix (R := ℝ) S.mult S.hookIdx m)
      (balanceFactor (R := ℝ) S.mult m)
      (Filtration.piLE (X := fun n ↦ NetworkHistory S m n))
      (hookingNetworkMeasure S htau hm)
      (fun n ω ↦ (ω n).hookingState.virtualVec)
      (fun n ω ↦ (ω (n + 1)).chosenColor) where
  row_sum c := replacementMatrix_rowSum S.mult S.hookIdx hm c
  balance_pos :=
    balanceFactor_pos_of_ne S.mult hm (S.tau0_def ▸ htau) (S.tau0_def ▸ hne)
  init_exists := by
    refine ⟨(initialState S.mult m).virtualVec, ?_, ?_, ?_⟩
    · intro c
      rw [initialState_virtualVec]
      split_ifs <;> positivity
    · have hsum := NetworkHistory.sum_virtualVec_eq (NetworkHistory.init S m) hm
      rw [NetworkHistory.hookingState_init S hm, Nat.cast_zero, mul_zero, zero_add] at hsum
      rw [hsum]
      have htau_pos : 0 < S.tau0 := lt_of_lt_of_le (by decide : 0 < 2) htau
      positivity
    · filter_upwards [ae_zero_eq_init S htau hm] with ω hω
      rw [hω, NetworkHistory.hookingState_init S hm]
  adapted_X n :=
    measurable_piLE_of_le (S := S) (m := m) le_rfl
      (fun h : NetworkHistory S m n ↦ h.hookingState.virtualVec)
  measurable_ξ n :=
    @measurable_piLE_of_le V E m S (n + 1) (n + 1) le_rfl (Fin m × Fin S.numDistinctDegrees) ⊤
      (fun h ↦ h.chosenColor)
  nonneg_X n := Filter.Eventually.of_forall fun ω c ↦ by
    rw [HookingState.virtualVec_apply]
    positivity
  step_X n := ae_virtualVec_succ S htau hm n
  condProb_ξ n c := condExp_chosenColor_indicator S htau hm n c

/-- Characteristic polynomial of the restricted urn operator `urnZeroSumCLM` on the zero-sum
hyperplane: `χ_{A_W}(X) = (X + 1)^{k-1} ∏_{r=2}^m (X + r)^k`. -/
theorem charpoly_urnZeroSumCLM {V : Type u} {E : Type v} (S : HookingSeed V E) {m : ℕ}
    (hm : 0 < m)
    (hrow : ∀ c, ∑ j : Fin m × Fin S.numDistinctDegrees,
      replacementMatrix (R := ℝ) S.mult S.hookIdx m c j = balanceFactor (R := ℝ) S.mult m) :
    (ProbabilityTheory.urnZeroSumCLM (replacementMatrix (R := ℝ) S.mult S.hookIdx m)
      (balanceFactor (R := ℝ) S.mult m) hrow).toLinearMap.charpoly =
      (Polynomial.X + 1) ^ (S.numDistinctDegrees - 1) *
        ∏ r ∈ Finset.Icc 2 m,
          (Polynomial.X + Polynomial.C (r : ℝ)) ^ S.numDistinctDegrees := by
  let e : ProbabilityTheory.zeroSumSubmodule (Fin m × Fin S.numDistinctDegrees) ≃ₗ[ℝ]
      zeroSumSubmodule m S.numDistinctDegrees :=
    { toFun := fun w ↦ ⟨(w : EuclideanSpace ℝ (Fin m × Fin S.numDistinctDegrees)).ofLp,
        mem_zeroSumSubmodule_iff.mpr (ProbabilityTheory.mem_zeroSumSubmodule_iff.mp w.2)⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl
      invFun := fun u ↦ ⟨WithLp.toLp 2 u.1,
        ProbabilityTheory.mem_zeroSumSubmodule_iff.mpr (mem_zeroSumSubmodule_iff.mp u.2)⟩
      left_inv := fun _ ↦ Subtype.ext (by ext p; rfl)
      right_inv := fun _ ↦ Subtype.ext (by ext p; rfl) }
  exact charpoly_conj_zeroSumSubmodule S.mult S.hookIdx hm S.numDistinctDegrees_pos
    (ProbabilityTheory.urnZeroSumCLM (replacementMatrix (R := ℝ) S.mult S.hookIdx m)
      (balanceFactor (R := ℝ) S.mult m) hrow).toLinearMap
    e fun x ↦ by
      ext p
      exact ProbabilityTheory.coe_urnZeroSumCLM_apply _ _ hrow x p

/-- Hurwitz bound: every complex root `z : ℂ` of `χ_{urnZeroSumCLM}` satisfies `z.re ≤ -1`. -/
theorem re_le_neg_one_of_aeval_urnZeroSumCLM {V : Type u} {E : Type v} (S : HookingSeed V E)
    {m : ℕ} (hm : 0 < m)
    (hrow : ∀ c, ∑ j : Fin m × Fin S.numDistinctDegrees,
      replacementMatrix (R := ℝ) S.mult S.hookIdx m c j = balanceFactor (R := ℝ) S.mult m)
    {z : ℂ}
    (hz : Polynomial.aeval z
      (ProbabilityTheory.urnZeroSumCLM (replacementMatrix (R := ℝ) S.mult S.hookIdx m)
        (balanceFactor (R := ℝ) S.mult m) hrow).toLinearMap.charpoly = 0) :
    z.re ≤ -1 := by
  rw [charpoly_urnZeroSumCLM S hm hrow] at hz
  exact re_le_neg_one_of_aeval_zeroSumPoly_eq_zero hz

/-- Small-index CLT spectral gap `z.re < θ / 2` for every complex root of `χ_{urnZeroSumCLM}`. -/
theorem re_lt_half_balanceFactor_of_aeval_urnZeroSumCLM {V : Type u} {E : Type v}
    (S : HookingSeed V E) (htau : 2 ≤ S.tau0) {m : ℕ} (hm : 0 < m)
    (hne : ¬ (m = 1 ∧ S.tau0 = 2))
    (hrow : ∀ c, ∑ j : Fin m × Fin S.numDistinctDegrees,
      replacementMatrix (R := ℝ) S.mult S.hookIdx m c j = balanceFactor (R := ℝ) S.mult m)
    {z : ℂ}
    (hz : Polynomial.aeval z
      (ProbabilityTheory.urnZeroSumCLM (replacementMatrix (R := ℝ) S.mult S.hookIdx m)
        (balanceFactor (R := ℝ) S.mult m) hrow).toLinearMap.charpoly = 0) :
    z.re < balanceFactor (R := ℝ) S.mult m / 2 := by
  have hle := re_le_neg_one_of_aeval_urnZeroSumCLM S hm hrow hz
  have hpos := balanceFactor_pos_of_ne S.mult hm (S.tau0_def ▸ htau) (S.tau0_def ▸ hne)
  linarith

/-- Athreya--Karlin SLLN spectral gap `z.re < θ` for every complex root of `χ_{urnZeroSumCLM}`. -/
theorem re_lt_balanceFactor_of_aeval_urnZeroSumCLM {V : Type u} {E : Type v}
    (S : HookingSeed V E) (htau : 2 ≤ S.tau0) {m : ℕ} (hm : 0 < m)
    (hne : ¬ (m = 1 ∧ S.tau0 = 2))
    (hrow : ∀ c, ∑ j : Fin m × Fin S.numDistinctDegrees,
      replacementMatrix (R := ℝ) S.mult S.hookIdx m c j = balanceFactor (R := ℝ) S.mult m)
    {z : ℂ}
    (hz : Polynomial.aeval z
      (ProbabilityTheory.urnZeroSumCLM (replacementMatrix (R := ℝ) S.mult S.hookIdx m)
        (balanceFactor (R := ℝ) S.mult m) hrow).toLinearMap.charpoly = 0) :
    z.re < balanceFactor (R := ℝ) S.mult m := by
  have hle := re_le_neg_one_of_aeval_urnZeroSumCLM S hm hrow hz
  have hpos := balanceFactor_pos_of_ne S.mult hm (S.tau0_def ▸ htau) (S.tau0_def ▸ hne)
  linarith

end ProcessBridge

/-! ### 2. Degree--Virtual--Draw Affine Bridge -/

section DegreeAffineBridge

/-- Corrected limiting `(m + 1)k`-dimensional degree proportion vector `D*`:
`(θ * v₁(s, j)) / (m - s)` on active blocks `0 ≤ s < m`, and `v₁(m - 1, j)` on inactive block
`s = m`. -/
noncomputable def limitDegreeVec {V : Type u} {E : Type v} (S : HookingSeed V E) (m : ℕ) :
    Fin (m + 1) × Fin S.numDistinctDegrees → ℝ :=
  fun p ↦
    if h : p.1.val < m then
      (balanceFactor (R := ℝ) S.mult m *
        principalEigenvector S.mult S.hookIdx m (⟨p.1.val, h⟩, p.2)) /
        ((m - p.1.val : ℕ) : ℝ)
    else if hm : 0 < m then
      principalEigenvector S.mult S.hookIdx m (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, p.2)
    else 0

/-- Unfolding lemma for `limitDegreeVec`. -/
theorem limitDegreeVec_def {V : Type u} {E : Type v} (S : HookingSeed V E) (m : ℕ) :
    limitDegreeVec S m = fun p ↦
      if h : p.1.val < m then
        (balanceFactor (R := ℝ) S.mult m *
          principalEigenvector S.mult S.hookIdx m (⟨p.1.val, h⟩, p.2)) /
          ((m - p.1.val : ℕ) : ℝ)
      else if hm : 0 < m then
        principalEigenvector S.mult S.hookIdx m (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, p.2)
      else 0 := by rfl

/-- Evaluation of `limitDegreeVec` on active blocks `0 ≤ s < m`. -/
@[simp]
theorem limitDegreeVec_active {V : Type u} {E : Type v} (S : HookingSeed V E) (m : ℕ)
    (s : Fin m) (j : Fin S.numDistinctDegrees) :
    limitDegreeVec S m (s.castSucc, j) =
      (balanceFactor (R := ℝ) S.mult m * principalEigenvector S.mult S.hookIdx m (s, j)) /
        ((m - s.val : ℕ) : ℝ) := by
  simp [limitDegreeVec, s.isLt]

/-- Evaluation of `limitDegreeVec` on the inactive block `s = m`. -/
theorem limitDegreeVec_inactive {V : Type u} {E : Type v} (S : HookingSeed V E) {m : ℕ}
    (hm : 0 < m) (j : Fin S.numDistinctDegrees) :
    limitDegreeVec S m (Fin.last m, j) =
      principalEigenvector S.mult S.hookIdx m (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, j) := by
  simp [limitDegreeVec, hm]

/-- Deterministic `(m + 1)k × mk` linear transformation `M_D` sending `Xₙ` to the linear part of
`Dₙ`: scaling block `s < m` by `1 / (m - s)` and extracting row `(m - 1, j)` of `(Aᵀ)⁻¹` for
the inactive block `s = m`. -/
noncomputable def degreeMapMatrix {V : Type u} {E : Type v} (S : HookingSeed V E) (m : ℕ) :
    Matrix (Fin (m + 1) × Fin S.numDistinctDegrees) (Fin m × Fin S.numDistinctDegrees) ℝ :=
  Matrix.of fun p q ↦
    if h : p.1.val < m then
      if (⟨p.1.val, h⟩, p.2) = q then 1 / ((m - p.1.val : ℕ) : ℝ) else 0
    else if hm : 0 < m then
      replacementMatrixTransposeInv (F := ℝ) S.mult S.hookIdx m
        (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, p.2) q
    else 0

/-- Unfolding lemma for `degreeMapMatrix`. -/
theorem degreeMapMatrix_def {V : Type u} {E : Type v} (S : HookingSeed V E) (m : ℕ) :
    degreeMapMatrix S m = Matrix.of fun p q ↦
      if h : p.1.val < m then
        if (⟨p.1.val, h⟩, p.2) = q then 1 / ((m - p.1.val : ℕ) : ℝ) else 0
      else if hm : 0 < m then
        replacementMatrixTransposeInv (F := ℝ) S.mult S.hookIdx m
          (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, p.2) q
      else 0 := by rfl

/-- Action of `degreeMapMatrix` on active blocks `0 ≤ s < m`. -/
theorem degreeMapMatrix_mulVec_active {V : Type u} {E : Type v} (S : HookingSeed V E) (m : ℕ)
    (x : Fin m × Fin S.numDistinctDegrees → ℝ) (s : Fin m) (j : Fin S.numDistinctDegrees) :
    (degreeMapMatrix S m *ᵥ x) (s.castSucc, j) = x (s, j) / ((m - s.val : ℕ) : ℝ) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ q : Fin m × Fin S.numDistinctDegrees,
      degreeMapMatrix S m (s.castSucc, j) q * x q =
        if (s, j) = q then x q / ((m - s.val : ℕ) : ℝ) else 0 := fun q ↦ by
    simp only [degreeMapMatrix_def, Matrix.of_apply, Fin.val_castSucc, s.isLt, ↓reduceDIte,
      Fin.eta]
    split_ifs <;> ring
  simp_rw [hterm]
  simp

/-- Action of `degreeMapMatrix` on the inactive block `s = m`. -/
theorem degreeMapMatrix_mulVec_inactive {V : Type u} {E : Type v} (S : HookingSeed V E)
    {m : ℕ} (hm : 0 < m) (x : Fin m × Fin S.numDistinctDegrees → ℝ)
    (j : Fin S.numDistinctDegrees) :
    (degreeMapMatrix S m *ᵥ x) (Fin.last m, j) =
      (replacementMatrixTransposeInv (F := ℝ) S.mult S.hookIdx m *ᵥ x)
        (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, j) := by
  simp only [Matrix.mulVec, dotProduct, degreeMapMatrix_def, Matrix.of_apply, Fin.val_last,
    lt_irrefl, ↓reduceDIte, hm]

/-- Constant affine offset `c_D ∈ ℝ^{(m + 1)k}` (`0` on active blocks, `-(Aᵀ)⁻¹ X₀` on the
inactive block) satisfying `Dₙ = M_D Xₙ + c_D`. -/
noncomputable def degreeMapOffset {V : Type u} {E : Type v} (S : HookingSeed V E) (m : ℕ) :
    Fin (m + 1) × Fin S.numDistinctDegrees → ℝ :=
  fun p ↦
    if p.1.val < m then 0
    else if hm : 0 < m then
      -((replacementMatrixTransposeInv (F := ℝ) S.mult S.hookIdx m *ᵥ
          (initialState S.mult m).virtualVec)
        (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, p.2))
    else 0

/-- Unfolding lemma for `degreeMapOffset`. -/
theorem degreeMapOffset_def {V : Type u} {E : Type v} (S : HookingSeed V E) (m : ℕ) :
    degreeMapOffset S m = fun p ↦
      if p.1.val < m then 0
      else if hm : 0 < m then
        -((replacementMatrixTransposeInv (F := ℝ) S.mult S.hookIdx m *ᵥ
            (initialState S.mult m).virtualVec)
          (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, p.2))
      else 0 := by rfl

/-- Evaluation of `degreeMapOffset` on active blocks `0 ≤ s < m`. -/
@[simp]
theorem degreeMapOffset_active {V : Type u} {E : Type v} (S : HookingSeed V E) (m : ℕ)
    (s : Fin m) (j : Fin S.numDistinctDegrees) :
    degreeMapOffset S m (s.castSucc, j) = 0 := by
  simp [degreeMapOffset_def, s.isLt]

/-- Evaluation of `degreeMapOffset` on the inactive block `s = m`. -/
theorem degreeMapOffset_inactive {V : Type u} {E : Type v} (S : HookingSeed V E) {m : ℕ}
    (hm : 0 < m) (j : Fin S.numDistinctDegrees) :
    degreeMapOffset S m (Fin.last m, j) =
      -((replacementMatrixTransposeInv (F := ℝ) S.mult S.hookIdx m *ᵥ
          (initialState S.mult m).virtualVec)
        (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, j)) := by
  simp [degreeMapOffset_def, hm]

/-- Pathwise draw-count inversion `Yₙ = (Aᵀ)⁻¹ (Xₙ - X₀)` along every network history `h` when
`0 < m` and `θ ≠ 0`. -/
theorem drawVec_eq_inv_mulVec_virtualVec_sub {V : Type u} {E : Type v} {S : HookingSeed V E}
    [Fintype V] [DecidableEq V] {m n : ℕ} (h : NetworkHistory S m n) (hm : 0 < m)
    (hlam : balanceFactor (R := ℝ) S.mult m ≠ 0) :
    h.hookingState.drawVec =
      replacementMatrixTransposeInv (F := ℝ) S.mult S.hookIdx m *ᵥ
        (h.hookingState.virtualVec - (initialState S.mult m).virtualVec) := by
  have hsub : h.hookingState.virtualVec - (initialState S.mult m).virtualVec =
      (replacementMatrix (R := ℝ) S.mult S.hookIdx m)ᵀ *ᵥ h.hookingState.drawVec := by
    rw [h.virtualVec_eq_transpose_mulVec_drawVec_add hm, add_sub_cancel_right]
  rw [hsub, Matrix.mulVec_mulVec,
    inv_mul_replacementMatrix_transpose S.mult S.hookIdx hlam hm, Matrix.one_mulVec]

/-- Pathwise affine relation `Dₙ = M_D Xₙ + c_D` relating the `(m + 1)k`-dimensional degree vector
to the `mk`-dimensional virtual-node vector whenever `0 < m` and `θ ≠ 0`. -/
theorem degreeVec_eq_degreeMapMatrix_mulVec_add {V : Type u} {E : Type v} {S : HookingSeed V E}
    [Fintype V] [DecidableEq V] {m n : ℕ} (h : NetworkHistory S m n) (hm : 0 < m)
    (hlam : balanceFactor (R := ℝ) S.mult m ≠ 0) :
    h.hookingState.degreeVec =
      degreeMapMatrix S m *ᵥ h.hookingState.virtualVec + degreeMapOffset S m := by
  ext ⟨s, j⟩
  refine Fin.lastCases ?_ ?_ s
  · rw [Pi.add_apply, degreeMapMatrix_mulVec_inactive S hm, degreeMapOffset_inactive S hm,
      ← sub_eq_add_neg, ← Pi.sub_apply, ← Matrix.mulVec_sub,
      ← drawVec_eq_inv_mulVec_virtualVec_sub h hm hlam,
      HookingState.degreeVec_inactive, h.inactiveCount_eq_drawCount hm j,
      HookingState.drawVec_apply]
  · intro s
    rw [Pi.add_apply, degreeMapMatrix_mulVec_active, degreeMapOffset_active, add_zero,
      HookingState.degreeVec_active, HookingState.virtualVec_apply]
    have hne : ((m - s.val : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel_left₀ _ hne]

/-- Deterministic eigenvector image `M_D *ᵥ (θ • v₁) = D*` whenever `2 ≤ S.tau0`, `0 < m`, and
`¬ (m = 1 ∧ S.tau0 = 2)`. -/
theorem degreeMapMatrix_mulVec_principalEigenvector {V : Type u} {E : Type v}
    (S : HookingSeed V E) (htau : 2 ≤ S.tau0) {m : ℕ} (hm : 0 < m)
    (hne : ¬ (m = 1 ∧ S.tau0 = 2)) :
    degreeMapMatrix S m *ᵥ
        (balanceFactor (R := ℝ) S.mult m • principalEigenvector S.mult S.hookIdx m) =
      limitDegreeVec S m := by
  have hlam : balanceFactor (R := ℝ) S.mult m ≠ 0 :=
    (balanceFactor_pos_of_ne S.mult hm (S.tau0_def ▸ htau) (S.tau0_def ▸ hne)).ne'
  ext ⟨s, j⟩
  refine Fin.lastCases ?_ ?_ s
  · rw [degreeMapMatrix_mulVec_inactive S hm, limitDegreeVec_inactive S hm,
      ← replacementMatrix_transpose_mulVec_principalEigenvector S.mult S.hookIdx hm
        (S.tau0_def ▸ htau),
      Matrix.mulVec_mulVec, inv_mul_replacementMatrix_transpose S.mult S.hookIdx hlam hm,
      Matrix.one_mulVec]
  · intro s
    rw [degreeMapMatrix_mulVec_active, limitDegreeVec_active, Pi.smul_apply, smul_eq_mul]

/-- Total limiting vertex density `∑ p, D* p = τ₀ - 1` for every seed with `2 ≤ S.tau0` and `0 < m`
(matching the per-step vertex addition `τ₀ - 1`, including the non-invertible case `m = 1, τ₀ = 2`).
-/
theorem sum_limitDegreeVec_eq {V : Type u} {E : Type v} (S : HookingSeed V E)
    (htau : 2 ≤ S.tau0) {m : ℕ} (hm : 0 < m) :
    ∑ p : Fin (m + 1) × Fin S.numDistinctDegrees, limitDegreeVec S m p = (S.tau0 : ℝ) - 1 := by
  let k := S.numDistinctDegrees
  let i := S.hookIdx
  let θ := balanceFactor (R := ℝ) S.mult m
  let v₁ := principalEigenvector S.mult i m
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc, Finset.sum_comm, ← Finset.sum_add_distrib]
  have hcol : ∀ j : Fin k,
      (∑ s : Fin m, (θ * v₁ (s, j)) / ((m - s.val : ℕ) : ℝ)) +
        v₁ (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, j) =
      (θ / (m : ℝ) + 1) * topSegment S.mult i m j := fun j ↦ by
    let f : ℕ → ℝ := fun r ↦ if hr : r < m then v₁ (⟨r, hr⟩, j) else 0
    let g : ℕ → ℝ := fun r ↦
      if hr : r < m then (θ * v₁ (⟨r, hr⟩, j)) / ((m - r : ℕ) : ℝ) else 0
    have hsum_g : ∑ s : Fin m, (θ * v₁ (s, j)) / ((m - s.val : ℕ) : ℝ) =
        ∑ r ∈ Finset.range m, g r := by
      rw [← Fin.sum_univ_eq_sum_range g m]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [g, s.isLt]
    have hsum_split : ∑ r ∈ Finset.range m, g r =
        (∑ r ∈ Finset.range (m - 1), g (r + 1)) + g 0 := by
      rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ', Nat.add_sub_cancel]
    rw [hsum_g, hsum_split]
    have htele : ∑ r ∈ Finset.range (m - 1), g (r + 1) = f 0 - f (m - 1) := by
      rw [← Finset.sum_range_sub' f (m - 1)]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_lt : r < m - 1 := Finset.mem_range.mp hr
      have hr1_lt : r + 1 < m := by omega
      have hrec := principalEigenvector_block_recurrence S.mult i (S.tau0_def ▸ htau)
        ⟨r + 1, hr1_lt⟩ (Nat.succ_pos r) j
      have hmk : (⟨(⟨r + 1, hr1_lt⟩ : Fin m).val - 1, by omega⟩ : Fin m) =
          ⟨r, lt_trans (Nat.lt_succ_self r) hr1_lt⟩ := Fin.ext (Nat.add_sub_cancel r 1)
      rw [hmk] at hrec
      have hden : ((m - (r + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [g, f, hr1_lt, lt_trans (Nat.lt_succ_self r) hr1_lt, ↓reduceDIte]
      dsimp only [v₁, θ]
      have hrec' : balanceFactor (R := ℝ) S.mult m *
          principalEigenvector S.mult i m (⟨r + 1, hr1_lt⟩, j) =
          ((m - (r + 1) : ℕ) : ℝ) *
            (principalEigenvector S.mult i m (⟨r, lt_trans (Nat.lt_succ_self r) hr1_lt⟩, j) -
              principalEigenvector S.mult i m (⟨r + 1, hr1_lt⟩, j)) := by
        rw [← hrec]
        ring
      rw [hrec', mul_div_cancel_left₀ _ hden]
    have hlast : v₁ (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, j) = f (m - 1) := by
      simp [f, Nat.sub_lt hm zero_lt_one]
    have hg0 : g 0 = (θ / (m : ℝ)) * topSegment S.mult i m j := by
      simp only [g, hm, ↓reduceDIte, Nat.sub_zero, v₁, principalEigenvector_apply,
        fallingFactorial_zero, div_one, one_mul]
      ring
    have hf0 : f 0 = topSegment S.mult i m j := by
      simp [f, hm, v₁, principalEigenvector_apply, fallingFactorial_zero]
    rw [htele, hlast, hg0, hf0]
    ring
  have hrewrite :
      (∑ j : Fin k, ((∑ s : Fin m, limitDegreeVec S m (s.castSucc, j)) +
        limitDegreeVec S m (Fin.last m, j))) =
      (θ / (m : ℝ) + 1) * ∑ j : Fin k, topSegment S.mult i m j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [limitDegreeVec_active, limitDegreeVec_inactive S hm]
    exact hcol j
  rw [hrewrite]
  have htop : ∑ j : Fin k, topSegment S.mult i m j =
      ((m : ℝ) / ((m : ℝ) * (S.tau0 : ℝ) - 1)) * ((S.tau0 : ℝ) - 1) := by
    simp only [topSegment_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [← Nat.cast_sum, ← S.tau0_def]
  have hfac : θ / (m : ℝ) + 1 = ((m : ℝ) * (S.tau0 : ℝ) - 1) / (m : ℝ) := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [θ]
    rw [balanceFactor_def, ← Nat.cast_sum, ← S.tau0_def]
    field_simp [hm_ne]
    ring
  rw [htop, hfac]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_ne : (m : ℝ) * (S.tau0 : ℝ) - 1 ≠ 0 := by
    rw [S.tau0_def, Nat.cast_sum]
    exact ne_of_gt (mul_sum_mult_sub_one_pos S.mult hm (S.tau0_def ▸ htau))
  field_simp [hm_ne, hden_ne]

end DegreeAffineBridge

/-! ### 3. Strong Laws & Errata -/

section StrongLaws

/-- Almost-sure Athreya--Karlin strong law for virtual nodes: `n⁻¹ • Xₙ → θ • v₁` almost surely
under `hookingNetworkMeasure S htau hm`. -/
theorem ae_tendsto_inv_smul_virtualVec {V : Type u} {E : Type v} (S : HookingSeed V E)
    [Fintype V] [DecidableEq V] (htau : 2 ≤ S.tau0) {m : ℕ} (hm : 0 < m)
    (hne : ¬ (m = 1 ∧ S.tau0 = 2)) :
    ∀ᵐ ω ∂hookingNetworkMeasure S htau hm,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (ω n).hookingState.virtualVec) atTop
        (𝓝 (balanceFactor (R := ℝ) S.mult m • principalEigenvector S.mult S.hookIdx m)) :=
  (isBalancedPolyaUrnProcess_hookingNetworkMeasure S htau hm hne).tendsto_inv_smul_ae
    (sum_principalEigenvector S.mult S.hookIdx hm (S.tau0_def ▸ htau))
    (replacementMatrix_transpose_mulVec_principalEigenvector S.mult S.hookIdx hm
      (S.tau0_def ▸ htau))
    (fun _ hz ↦ re_lt_balanceFactor_of_aeval_urnZeroSumCLM S htau hm hne _ hz)

/-- Almost-sure strong law for cumulative urn draws: `n⁻¹ • Yₙ → v₁` almost surely under
`hookingNetworkMeasure S htau hm`. -/
theorem ae_tendsto_inv_smul_drawVec {V : Type u} {E : Type v} (S : HookingSeed V E)
    [Fintype V] [DecidableEq V] (htau : 2 ≤ S.tau0) {m : ℕ} (hm : 0 < m)
    (hne : ¬ (m = 1 ∧ S.tau0 = 2)) :
    ∀ᵐ ω ∂hookingNetworkMeasure S htau hm,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (ω n).hookingState.drawVec) atTop
        (𝓝 (principalEigenvector S.mult S.hookIdx m)) := by
  let M_inv := replacementMatrixTransposeInv (F := ℝ) S.mult S.hookIdx m
  have hlam : balanceFactor (R := ℝ) S.mult m ≠ 0 :=
    (balanceFactor_pos_of_ne S.mult hm (S.tau0_def ▸ htau) (S.tau0_def ▸ hne)).ne'
  have hcont : Continuous (fun v : Fin m × Fin S.numDistinctDegrees → ℝ ↦ M_inv *ᵥ v) :=
    continuous_pi fun _ ↦ continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_apply _)
  have hlim_eig :
      M_inv *ᵥ (balanceFactor (R := ℝ) S.mult m • principalEigenvector S.mult S.hookIdx m - 0) =
        principalEigenvector S.mult S.hookIdx m := by
    rw [sub_zero,
      ← replacementMatrix_transpose_mulVec_principalEigenvector S.mult S.hookIdx hm
        (S.tau0_def ▸ htau),
      Matrix.mulVec_mulVec, inv_mul_replacementMatrix_transpose S.mult S.hookIdx hlam hm,
      Matrix.one_mulVec]
  filter_upwards [ae_tendsto_inv_smul_virtualVec S htau hm hne] with ω hω
  have heq : (fun n : ℕ ↦ (n : ℝ)⁻¹ • (ω n).hookingState.drawVec) =
      fun n : ℕ ↦ M_inv *ᵥ
        ((n : ℝ)⁻¹ • (ω n).hookingState.virtualVec -
          (n : ℝ)⁻¹ • (initialState S.mult m).virtualVec) := by
    ext n p
    rw [drawVec_eq_inv_mulVec_virtualVec_sub (ω n) hm hlam, ← Matrix.mulVec_smul, smul_sub]
  rw [heq, ← hlim_eig]
  have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (initialState S.mult m).virtualVec) atTop (𝓝 0) := by
    rw [← zero_smul ℝ (initialState S.mult m).virtualVec]
    exact tendsto_natCast_atTop_atTop.inv_tendsto_atTop.smul_const _
  exact hcont.continuousAt.tendsto.comp (hω.sub h0)

/-- Strong law for degree proportions in any invertible `m`-ary hooking network (`2 ≤ S.tau0`,
`0 < m`, `(m, τ₀) ≠ (1, 2)`): `n⁻¹ • Dₙ → limitDegreeVec S m` almost surely under
`hookingNetworkMeasure S htau hm`, with the `1 / (m - s)` scaling on active blocks `0 ≤ s < m`. -/
theorem ae_tendsto_inv_smul_degreeVec {V : Type u} {E : Type v} (S : HookingSeed V E)
    [Fintype V] [DecidableEq V] (htau : 2 ≤ S.tau0) {m : ℕ} (hm : 0 < m)
    (hne : ¬ (m = 1 ∧ S.tau0 = 2)) :
    ∀ᵐ ω ∂hookingNetworkMeasure S htau hm,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (ω n).hookingState.degreeVec) atTop
        (𝓝 (limitDegreeVec S m)) := by
  have hlam : balanceFactor (R := ℝ) S.mult m ≠ 0 :=
    (balanceFactor_pos_of_ne S.mult hm (S.tau0_def ▸ htau) (S.tau0_def ▸ hne)).ne'
  have hcont : Continuous
      (fun v : Fin m × Fin S.numDistinctDegrees → ℝ ↦ degreeMapMatrix S m *ᵥ v) :=
    continuous_pi fun _ ↦ continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_apply _)
  filter_upwards [ae_tendsto_inv_smul_virtualVec S htau hm hne] with ω hω
  have heq : (fun n : ℕ ↦ (n : ℝ)⁻¹ • (ω n).hookingState.degreeVec) =
      fun n : ℕ ↦ degreeMapMatrix S m *ᵥ ((n : ℝ)⁻¹ • (ω n).hookingState.virtualVec) +
        (n : ℝ)⁻¹ • degreeMapOffset S m := by
    ext n p
    rw [degreeVec_eq_degreeMapMatrix_mulVec_add (ω n) hm hlam, smul_add, Matrix.mulVec_smul]
  rw [heq]
  have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • degreeMapOffset S m) atTop (𝓝 0) := by
    rw [← zero_smul ℝ (degreeMapOffset S m)]
    exact tendsto_natCast_atTop_atTop.inv_tendsto_atTop.smul_const _
  have hlin : Tendsto
      (fun n : ℕ ↦ degreeMapMatrix S m *ᵥ ((n : ℝ)⁻¹ • (ω n).hookingState.virtualVec))
      atTop (𝓝 (limitDegreeVec S m)) := by
    rw [← degreeMapMatrix_mulVec_principalEigenvector S htau hm hne]
    exact hcont.continuousAt.tendsto.comp hω
  simpa only [add_zero] using hlin.add h0

/-- Unscaled degree-proportion limit vector omitting the factor `1 / (m - s)` on active blocks
`s < m`. -/
noncomputable def unscaledStrongLimitVec {V : Type u} {E : Type v} (S : HookingSeed V E)
    (m : ℕ) : Fin (m + 1) × Fin S.numDistinctDegrees → ℝ :=
  fun p ↦
    if h : p.1.val < m then
      balanceFactor (R := ℝ) S.mult m *
        principalEigenvector S.mult S.hookIdx m (⟨p.1.val, h⟩, p.2)
    else if hm : 0 < m then
      principalEigenvector S.mult S.hookIdx m (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, p.2)
    else 0

/-- Unfolding lemma for `unscaledStrongLimitVec`. -/
theorem unscaledStrongLimitVec_def {V : Type u} {E : Type v} (S : HookingSeed V E) (m : ℕ) :
    unscaledStrongLimitVec S m = fun p ↦
      if h : p.1.val < m then
        balanceFactor (R := ℝ) S.mult m *
          principalEigenvector S.mult S.hookIdx m (⟨p.1.val, h⟩, p.2)
      else if hm : 0 < m then
        principalEigenvector S.mult S.hookIdx m (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, p.2)
      else 0 := by rfl

/-- Refutation of the unscaled active-block degree limit formula on the binary `loopedK4Seed`
network (`m = 2`): `unscaledStrongLimitVec loopedK4Seed 2` equals
`(1 / 21) • (60, 30, 10, 5, 2, 1)ᵀ`, sums to `36 / 7 ≠ 3 = τ₀ - 1`, differs from
`limitDegreeVec loopedK4Seed 2`, and is not the almost-sure limit of `n⁻¹ • Dₙ`. -/
theorem thm_strong_unscaled_formula_disproof :
    (∀ p : Fin 3 × Fin 2,
      unscaledStrongLimitVec loopedK4Seed 2 p =
        ((1 / 21 : ℝ) • ![60, 30, 10, 5, 2, 1]) (finProdFinEquiv p)) ∧
      ∑ p : Fin 3 × Fin 2, unscaledStrongLimitVec loopedK4Seed 2 p = 36 / 7 ∧
      (36 / 7 : ℝ) ≠ (loopedK4Seed.tau0 : ℝ) - 1 ∧
      unscaledStrongLimitVec loopedK4Seed 2 ≠ limitDegreeVec loopedK4Seed 2 ∧
      ¬ (∀ᵐ ω ∂hookingNetworkMeasure loopedK4Seed (by rw [loopedK4Seed_tau0]; decide)
          (by decide : 0 < 2),
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (ω n).hookingState.degreeVec) atTop
          (𝓝 (unscaledStrongLimitVec loopedK4Seed 2))) := by
  have hpe : ∀ (s j : Fin 2),
      principalEigenvector (![3, 1] : Fin 2 → ℕ) 0 2 (s, j) =
        if s = 0 then (if j = 0 then 4 / 7 else 2 / 7)
        else (if j = 0 then 2 / 21 else 1 / 21) := by
    intro s j
    fin_cases s <;> fin_cases j <;>
      · rw [principalEigenvector_apply, topSegment_apply, fallingFactorial_def]
        simp [Fin.sum_univ_two]
        norm_num
  have hbal : balanceFactor (R := ℝ) (![3, 1] : Fin 2 → ℕ) 2 = 5 := by
    rw [balanceFactor_def]
    simp [Fin.sum_univ_two]
    norm_num
  let g : Fin (3 * 2) → ℝ := (1 / 21 : ℝ) • ![60, 30, 10, 5, 2, 1]
  have hvec : ∀ p : Fin 3 × Fin 2,
      unscaledStrongLimitVec loopedK4Seed 2 p =
        ((1 / 21 : ℝ) • ![60, 30, 10, 5, 2, 1]) (finProdFinEquiv p) := by
    rintro ⟨s, j⟩
    fin_cases s <;> fin_cases j
    · change balanceFactor (R := ℝ) (![3, 1] : Fin 2 → ℕ) 2 *
        principalEigenvector (![3, 1] : Fin 2 → ℕ) 0 2 (0, 0) =
        g (finProdFinEquiv ((0 : Fin 3), (0 : Fin 2)))
      rw [hbal, hpe 0 0, show finProdFinEquiv ((0 : Fin 3), (0 : Fin 2)) = 0 from by decide]
      simp [g]; norm_num
    · change balanceFactor (R := ℝ) (![3, 1] : Fin 2 → ℕ) 2 *
        principalEigenvector (![3, 1] : Fin 2 → ℕ) 0 2 (0, 1) =
        g (finProdFinEquiv ((0 : Fin 3), (1 : Fin 2)))
      rw [hbal, hpe 0 1, show finProdFinEquiv ((0 : Fin 3), (1 : Fin 2)) = 1 from by decide]
      simp [g]; norm_num
    · change balanceFactor (R := ℝ) (![3, 1] : Fin 2 → ℕ) 2 *
        principalEigenvector (![3, 1] : Fin 2 → ℕ) 0 2 (1, 0) =
        g (finProdFinEquiv ((1 : Fin 3), (0 : Fin 2)))
      rw [hbal, hpe 1 0, show finProdFinEquiv ((1 : Fin 3), (0 : Fin 2)) = 2 from by decide]
      simp [g]; norm_num
    · change balanceFactor (R := ℝ) (![3, 1] : Fin 2 → ℕ) 2 *
        principalEigenvector (![3, 1] : Fin 2 → ℕ) 0 2 (1, 1) =
        g (finProdFinEquiv ((1 : Fin 3), (1 : Fin 2)))
      rw [hbal, hpe 1 1, show finProdFinEquiv ((1 : Fin 3), (1 : Fin 2)) = 3 from by decide]
      simp [g]; norm_num
    · change principalEigenvector (![3, 1] : Fin 2 → ℕ) 0 2 (1, 0) =
        g (finProdFinEquiv ((2 : Fin 3), (0 : Fin 2)))
      rw [hpe 1 0, show finProdFinEquiv ((2 : Fin 3), (0 : Fin 2)) = 4 from by decide]
      simp [g]; norm_num
    · change principalEigenvector (![3, 1] : Fin 2 → ℕ) 0 2 (1, 1) =
        g (finProdFinEquiv ((2 : Fin 3), (1 : Fin 2)))
      rw [hpe 1 1, show finProdFinEquiv ((2 : Fin 3), (1 : Fin 2)) = 5 from by decide]
      simp [g]
  have hsum : ∑ p : Fin 3 × Fin 2, unscaledStrongLimitVec loopedK4Seed 2 p = 36 / 7 := by
    have hvec' : ∀ p : Fin 3 × Fin 2,
        unscaledStrongLimitVec loopedK4Seed 2 p = g (finProdFinEquiv p) := hvec
    simp_rw [hvec']
    rw [Fintype.sum_equiv (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin (3 * 2)) _ g (fun _ ↦ rfl)]
    simp [g, Fin.sum_univ_succ]
    norm_num
  have hne_tau : (36 / 7 : ℝ) ≠ (loopedK4Seed.tau0 : ℝ) - 1 := by
    simp only [loopedK4Seed_tau0]
    norm_num
  have hne_lim : unscaledStrongLimitVec loopedK4Seed 2 ≠ limitDegreeVec loopedK4Seed 2 := by
    intro heq
    have h0 := congrFun heq (0, 0)
    have hval : unscaledStrongLimitVec loopedK4Seed 2 (0, 0) = 20 / 7 := by
      have hv : unscaledStrongLimitVec loopedK4Seed 2 (0, 0) =
          g (finProdFinEquiv ((0 : Fin 3), (0 : Fin 2))) := hvec ((0 : Fin 3), (0 : Fin 2))
      rw [hv, show finProdFinEquiv ((0 : Fin 3), (0 : Fin 2)) = 0 from by decide]
      simp [g]
      norm_num
    have htru : limitDegreeVec loopedK4Seed 2 (0, 0) = 10 / 7 := by
      rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, limitDegreeVec_active]
      change (balanceFactor (R := ℝ) (![3, 1] : Fin 2 → ℕ) 2 *
          principalEigenvector (![3, 1] : Fin 2 → ℕ) 0 2 (0, 0)) / ((2 - 0 : ℕ) : ℝ) = 10 / 7
      rw [hbal, hpe 0 0]
      norm_num
    rw [hval, htru] at h0
    norm_num at h0
  have hnot_ae : ¬ (∀ᵐ ω ∂hookingNetworkMeasure loopedK4Seed (by rw [loopedK4Seed_tau0]; decide)
        (by decide : 0 < 2),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (ω n).hookingState.degreeVec) atTop
        (𝓝 (unscaledStrongLimitVec loopedK4Seed 2))) := by
    intro hbad
    have hgood := ae_tendsto_inv_smul_degreeVec loopedK4Seed (by rw [loopedK4Seed_tau0]; decide)
      (by decide : 0 < 2) (by decide)
    obtain ⟨ω, hω1, hω2⟩ := (hgood.and hbad).exists
    exact hne_lim (tendsto_nhds_unique hω2 hω1)
  exact ⟨hvec, hsum, hne_tau, hne_lim, hnot_ae⟩

end StrongLaws

/-! ### 4. Remark 4.1 and Example 4.1 (`pathTwoSeed`, `m = 1`) -/

section Example41

/-- In the unary `P₂` network (`pathTwoSeed`, `m = 1`), the `1 × 1` replacement matrix vanishes
(`A = [0]`), so `Aᵀ` is non-invertible. -/
theorem pathTwoSeed_replacementMatrix_eq_zero :
    replacementMatrix (R := ℝ) pathTwoSeed.mult pathTwoSeed.hookIdx 1 = 0 := by
  change replacementMatrix (R := ℝ) (![2] : Fin 1 → ℕ) 0 1 = 0
  ext ⟨s, j⟩ ⟨t, l⟩
  fin_cases s; fin_cases j; fin_cases t; fin_cases l
  simp [blockH_apply]
  norm_num

/-- Exact pathwise counts for every valid `n`-step unary `P₂` history (`m = 1`): `totalVertices =
n + 2`, `activeCount 0 0 = 2`, `virtualVec (0, 0) = 2`, `drawCount 0 0 = n`, `inactiveCount 0 = n`,
`degreeVec (0, 0) = 2`, and `degreeVec (Fin.last 1, 0) = n`. -/
theorem pathTwoSeed_unary_state_eq {n : ℕ} (h : NetworkHistory pathTwoSeed 1 n) :
    h.hookingState.totalVertices = n + 2 ∧
      h.hookingState.activeCount 0 0 = 2 ∧
      h.hookingState.virtualVec (0, 0) = 2 ∧
      h.hookingState.drawCount 0 0 = n ∧
      h.hookingState.inactiveCount 0 = n ∧
      h.hookingState.degreeVec ((0 : Fin 1).castSucc, 0) = 2 ∧
      h.hookingState.degreeVec (Fin.last 1, 0) = (n : ℝ) := by
  have hj0 : ∀ j : Fin pathTwoSeed.numDistinctDegrees, j = 0 := fun j ↦ by
    have hlt : j.val < 1 := j.isLt
    exact Fin.ext (Nat.lt_one_iff.mp hlt)
  have htot : h.hookingState.totalVertices = n + 2 := by
    have ht := (h.toValidHookingTrajectory (by decide)).totalVertices_eq
      pathTwoSeed.mult_pos (by decide) (Fin.last n)
    rw [NetworkHistory.toValidHookingTrajectory_state_last] at ht
    have hsum : ∑ j : Fin pathTwoSeed.numDistinctDegrees, pathTwoSeed.mult j = 2 := by
      rw [← pathTwoSeed.tau0_def, pathTwoSeed_tau0]
    rw [hsum] at ht
    simpa using ht
  have hvirt : h.hookingState.virtualVec (0, 0) = 2 := by
    have hs := h.sum_virtualVec_eq (by decide : 0 < 1)
    have huniq : ∑ p : Fin 1 × Fin pathTwoSeed.numDistinctDegrees,
        h.hookingState.virtualVec p = h.hookingState.virtualVec (0, 0) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_one]
      exact Finset.sum_eq_single 0 (fun j _ hj ↦ absurd (hj0 j) hj)
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
    have hbal : balanceFactor (R := ℝ) pathTwoSeed.mult 1 = 0 := by
      rw [balanceFactor_def, ← Nat.cast_sum, ← pathTwoSeed.tau0_def, pathTwoSeed_tau0]
      norm_num
    rw [huniq, hbal, pathTwoSeed_tau0] at hs
    have h2 : (0 : ℝ) * (n : ℝ) + ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 2 := by norm_num
    exact hs.trans h2
  have hact : h.hookingState.activeCount 0 0 = 2 := by
    have hcast : (h.hookingState.activeCount 0 0 : ℝ) = ((2 : ℕ) : ℝ) := by
      have hv := hvirt
      rw [HookingState.virtualVec_apply] at hv
      simpa using hv
    exact Nat.cast_injective hcast
  have hdraw : h.hookingState.drawCount 0 0 = n := by
    clear htot hvirt hact
    induction n with
    | zero =>
      rw [h.eq_init, NetworkHistory.hookingState_drawCount, NetworkHistory.drawCount_init]
    | succ n ih =>
      have hp := ih h.prev
      rw [← h.step_prev_chosenLatch, NetworkHistory.hookingState_drawCount,
        NetworkHistory.drawCount_step, ← NetworkHistory.hookingState_drawCount, hp]
      have hs0 : (0 : Fin 1) =
          ⟨h.prev.recCount h.chosenLatch, h.chosenLatch_recCount_lt⟩ := Subsingleton.elim _ _
      have hj_eq : (0 : Fin pathTwoSeed.numDistinctDegrees) =
          origClass pathTwoSeed h.chosenLatch := (hj0 (origClass pathTwoSeed h.chosenLatch)).symm
      simp [hs0, hj_eq]
  have hinact : h.hookingState.inactiveCount 0 = n := by
    rw [h.inactiveCount_eq_drawCount (by decide : 0 < 1) 0]
    exact hdraw
  have hdeg0 : h.hookingState.degreeVec ((0 : Fin 1).castSucc, 0) = 2 := by
    rw [HookingState.degreeVec_active, hact]
    norm_num
  have hdeg1 : h.hookingState.degreeVec (Fin.last 1, 0) = (n : ℝ) := by
    rw [HookingState.degreeVec_inactive, hinact]
  exact ⟨htot, hact, hvirt, hdraw, hinact, hdeg0, hdeg1⟩

/-- Almost-sure (in fact deterministic) degree limits `D_{n,1} / n → 0` and `D_{n,2} / n → 1`
in the unary `P₂` network (`pathTwoSeed`, `m = 1`). -/
theorem pathTwoSeed_unary_ae_tendsto :
    ∀ᵐ ω ∂hookingNetworkMeasure pathTwoSeed (by rw [pathTwoSeed_tau0]) (by decide : 0 < 1),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (ω n).hookingState.degreeVec ((0 : Fin 1).castSucc, 0))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (ω n).hookingState.degreeVec (Fin.last 1, 0))
        atTop (𝓝 1) := by
  refine Filter.Eventually.of_forall fun ω ↦ ⟨?_, ?_⟩
  · have heq : (fun n : ℕ ↦ (n : ℝ)⁻¹ * (ω n).hookingState.degreeVec ((0 : Fin 1).castSucc, 0)) =
        fun n : ℕ ↦ (n : ℝ)⁻¹ * 2 := by
      ext n
      rw [(pathTwoSeed_unary_state_eq (ω n)).2.2.2.2.2.1]
    rw [heq]
    have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * 2) atTop (𝓝 ((0 : ℝ) * 2)) :=
      tendsto_natCast_atTop_atTop.inv_tendsto_atTop.mul_const (2 : ℝ)
    simpa only [zero_mul] using hmul
  · have hev : ∀ᶠ n : ℕ in atTop,
        (n : ℝ)⁻¹ * (ω n).hookingState.degreeVec (Fin.last 1, 0) = 1 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [(pathTwoSeed_unary_state_eq (ω n)).2.2.2.2.2.2]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Refutation of the linear scaling relation `D_{2,2} = 2 * Y_{2,1}` in the unary `P₂` network
(`pathTwoSeed`, `m = 1`): `NetworkHistory pathTwoSeed 1 2` is nonempty, and every valid 2-step
history satisfies `D_{2,2} = 2 ≠ 4 = 2 * Y_{2,1}`. -/
theorem example41_linear_relation_disproof :
    Nonempty (NetworkHistory pathTwoSeed 1 2) ∧
      ∀ h : NetworkHistory pathTwoSeed 1 2,
        h.hookingState.degreeVec (Fin.last 1, 0) ≠ (2 : ℝ) * h.hookingState.drawVec (0, 0) := by
  have htau2 : 2 ≤ pathTwoSeed.tau0 := by rw [pathTwoSeed_tau0]
  have hne : Nonempty (NetworkHistory pathTwoSeed 1 2) := by
    let h0 : NetworkHistory pathTwoSeed 1 0 := NetworkHistory.init pathTwoSeed 1
    obtain ⟨p0⟩ := nonempty_activeVirtualPos (S := pathTwoSeed) htau2 (by decide : 0 < 1) h0
    let h1 : NetworkHistory pathTwoSeed 1 1 := h0.step p0.1 p0.recCount_lt
    obtain ⟨p1⟩ := nonempty_activeVirtualPos (S := pathTwoSeed) htau2 (by decide : 0 < 1) h1
    exact ⟨h1.step p1.1 p1.recCount_lt⟩
  refine ⟨hne, fun h ↦ ?_⟩
  have hst := pathTwoSeed_unary_state_eq h
  rw [hst.2.2.2.2.2.2, HookingState.drawVec_apply, hst.2.2.2.1]
  norm_num

end Example41

/-! ### 5. Multivariate Gaussian Central Limit Theorems and Disproofs -/

section CentralLimitTheorems

/-- Asymptotic covariance matrix `Σ_X` (`mk × mk`) of the virtual-node vector `Xₙ`, given by
Mahmoud's Lyapunov solution `ProbabilityTheory.urnAsymptoticCov`. -/
noncomputable def asymptoticVirtualCov {V : Type u} {E : Type v} (S : HookingSeed V E)
    (m : ℕ) (hm : 0 < m) :
    Matrix (Fin m × Fin S.numDistinctDegrees) (Fin m × Fin S.numDistinctDegrees) ℝ :=
  ProbabilityTheory.urnAsymptoticCov
    (replacementMatrix (R := ℝ) S.mult S.hookIdx m)
    (balanceFactor (R := ℝ) S.mult m)
    (principalEigenvector S.mult S.hookIdx m)
    (replacementMatrix_rowSum S.mult S.hookIdx hm)

/-- Unfolding lemma for `asymptoticVirtualCov`. -/
theorem asymptoticVirtualCov_def {V : Type u} {E : Type v} (S : HookingSeed V E)
    (m : ℕ) (hm : 0 < m) :
    asymptoticVirtualCov S m hm = ProbabilityTheory.urnAsymptoticCov
      (replacementMatrix (R := ℝ) S.mult S.hookIdx m)
      (balanceFactor (R := ℝ) S.mult m)
      (principalEigenvector S.mult S.hookIdx m)
      (replacementMatrix_rowSum S.mult S.hookIdx hm) := by rfl

/-- Asymptotic covariance matrix `Σ_D = M_D Σ_X M_Dᵀ` (`(m + 1)k × (m + 1)k`) of the full degree
vector `Dₙ`. -/
noncomputable def asymptoticDegreeCov {V : Type u} {E : Type v} (S : HookingSeed V E)
    (m : ℕ) (hm : 0 < m) :
    Matrix (Fin (m + 1) × Fin S.numDistinctDegrees)
      (Fin (m + 1) × Fin S.numDistinctDegrees) ℝ :=
  degreeMapMatrix S m * asymptoticVirtualCov S m hm * (degreeMapMatrix S m)ᵀ

/-- Unfolding lemma for `asymptoticDegreeCov`. -/
theorem asymptoticDegreeCov_def {V : Type u} {E : Type v} (S : HookingSeed V E)
    (m : ℕ) (hm : 0 < m) :
    asymptoticDegreeCov S m hm =
      degreeMapMatrix S m * asymptoticVirtualCov S m hm * (degreeMapMatrix S m)ᵀ := by rfl

/-- Symmetric positive semidefiniteness of `asymptoticVirtualCov S m hm`. -/
theorem posSemidef_asymptoticVirtualCov {V : Type u} {E : Type v} (S : HookingSeed V E)
    (htau : 2 ≤ S.tau0) {m : ℕ} (hm : 0 < m) (hne : ¬ (m = 1 ∧ S.tau0 = 2)) :
    (asymptoticVirtualCov S m hm).PosSemidef :=
  ProbabilityTheory.posSemidef_urnAsymptoticCov
    (replacementMatrix (R := ℝ) S.mult S.hookIdx m)
    (replacementMatrix_rowSum S.mult S.hookIdx hm)
    (balanceFactor_pos_of_ne S.mult hm (S.tau0_def ▸ htau) (S.tau0_def ▸ hne))
    (principalEigenvector_nonneg S.mult S.hookIdx hm S.mult_pos (S.tau0_def ▸ htau))
    (sum_principalEigenvector S.mult S.hookIdx hm (S.tau0_def ▸ htau))
    (fun _ hz ↦ re_lt_half_balanceFactor_of_aeval_urnZeroSumCLM S htau hm hne _ hz)

/-- Symmetric positive semidefiniteness of `asymptoticDegreeCov S m hm`. -/
theorem posSemidef_asymptoticDegreeCov {V : Type u} {E : Type v} (S : HookingSeed V E)
    (htau : 2 ≤ S.tau0) {m : ℕ} (hm : 0 < m) (hne : ¬ (m = 1 ∧ S.tau0 = 2)) :
    (asymptoticDegreeCov S m hm).PosSemidef :=
  ProbabilityTheory.posSemidef_mul_mul_transpose
    (posSemidef_asymptoticVirtualCov S htau hm hne) (degreeMapMatrix S m)

/-- Virtual-node Gaussian Central Limit Theorem: `n⁻¹/² (Xₙ - n θ v₁) → N(0, Σ_X)` in
distribution in `EuclideanSpace ℝ (Fin m × Fin S.numDistinctDegrees)`. -/
theorem tendstoInDistribution_inv_sqrt_sub_virtualVec {V : Type u} {E : Type v}
    (S : HookingSeed V E) [Fintype V] [DecidableEq V]
    (htau : 2 ≤ S.tau0) {m : ℕ} (hm : 0 < m) (hne : ¬ (m = 1 ∧ S.tau0 = 2)) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : NetworkSampleSpace S m) ↦
        (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun p ↦
          (ω n).hookingState.virtualVec p -
            (n : ℝ) * balanceFactor (R := ℝ) S.mult m *
              principalEigenvector S.mult S.hookIdx m p))
      atTop (id : EuclideanSpace ℝ (Fin m × Fin S.numDistinctDegrees) → _)
      (fun _ ↦ hookingNetworkMeasure S htau hm)
      (multivariateGaussian 0 (asymptoticVirtualCov S m hm)) := by
  have hproc := isBalancedPolyaUrnProcess_hookingNetworkMeasure S htau hm hne
  exact hproc.tendstoInDistribution_inv_sqrt_sub_gaussian
    (principalEigenvector_nonneg S.mult S.hookIdx hm S.mult_pos (S.tau0_def ▸ htau))
    (sum_principalEigenvector S.mult S.hookIdx hm (S.tau0_def ▸ htau))
    (replacementMatrix_transpose_mulVec_principalEigenvector S.mult S.hookIdx hm
      (S.tau0_def ▸ htau))
    (fun _ hz ↦ re_lt_half_balanceFactor_of_aeval_urnZeroSumCLM S htau hm hne _ hz)
    ⟨aemeasurable_id, Measure.map_id⟩

/-- Multivariate Gaussian Central Limit Theorem for the full `(m + 1)k`-dimensional degree vector
in any invertible `m`-ary hooking network (`2 ≤ S.tau0`, `0 < m`, `(m, τ₀) ≠ (1, 2)`):
`n⁻¹/² (Dₙ - n D*) → N(0_{(m+1)k}, M_D Σ_X M_Dᵀ)` in distribution (including degenerate seeds
where `S.mult S.hookIdx = 1`). -/
theorem tendstoInDistribution_inv_sqrt_sub_degreeVec {V : Type u} {E : Type v}
    (S : HookingSeed V E) [Fintype V] [DecidableEq V]
    (htau : 2 ≤ S.tau0) {m : ℕ} (hm : 0 < m) (hne : ¬ (m = 1 ∧ S.tau0 = 2)) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : NetworkSampleSpace S m) ↦
        (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun p ↦
          (ω n).hookingState.degreeVec p - (n : ℝ) * limitDegreeVec S m p))
      atTop (id : EuclideanSpace ℝ (Fin (m + 1) × Fin S.numDistinctDegrees) → _)
      (fun _ ↦ hookingNetworkMeasure S htau hm)
      (multivariateGaussian 0 (asymptoticDegreeCov S m hm)) := by
  let P := hookingNetworkMeasure S htau hm
  let θ := balanceFactor (R := ℝ) S.mult m
  let v₁ := principalEigenvector S.mult S.hookIdx m
  have hlam : θ ≠ 0 :=
    (balanceFactor_pos_of_ne S.mult hm (S.tau0_def ▸ htau) (S.tau0_def ▸ hne)).ne'
  have hv_clt := tendstoInDistribution_inv_sqrt_sub_virtualVec S htau hm hne
  have hlin_clt : TendstoInDistribution
      (fun (n : ℕ) (ω : NetworkSampleSpace S m) ↦
        (degreeMapMatrix S m).toEuclideanLin
          ((Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun p ↦
            (ω n).hookingState.virtualVec p - (n : ℝ) * θ * v₁ p)))
      atTop (id : EuclideanSpace ℝ (Fin (m + 1) × Fin S.numDistinctDegrees) → _)
      (fun _ ↦ P) (multivariateGaussian 0 (asymptoticDegreeCov S m hm)) :=
    ProbabilityTheory.tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae
      (posSemidef_asymptoticVirtualCov S htau hm hne) hv_clt ⟨aemeasurable_id, Measure.map_id⟩
      (fun _ ↦ aemeasurable_const) (ae_of_all _ fun _ ↦ tendsto_const_nhds)
      ⟨aemeasurable_id, Measure.map_id⟩
  let Y : ℕ → NetworkSampleSpace S m →
      EuclideanSpace ℝ (Fin (m + 1) × Fin S.numDistinctDegrees) :=
    fun n ω ↦ (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun p ↦
      (ω n).hookingState.degreeVec p - (n : ℝ) * limitDegreeVec S m p)
  have hY_meas : ∀ n : ℕ, AEMeasurable (Y n) P := fun n ↦
    ((Measurable.of_discrete (f := fun h : NetworkHistory S m n ↦
      (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun p ↦
        h.hookingState.degreeVec p - (n : ℝ) * limitDegreeVec S m p))).comp
      (measurable_pi_apply n)).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hlin_clt hY_meas fun ε hε ↦ ?_
  have hdiff_const : ∀ (n : ℕ) (ω : NetworkSampleSpace S m),
      Y n ω - (degreeMapMatrix S m).toEuclideanLin
        ((Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun q ↦
          (ω n).hookingState.virtualVec q - (n : ℝ) * θ * v₁ q)) =
      (Real.sqrt n)⁻¹ • WithLp.toLp 2 (degreeMapOffset S m) := fun n ω ↦ by
    ext p
    have hdeg := congrFun (degreeVec_eq_degreeMapMatrix_mulVec_add (ω n) hm hlam) p
    have hlim := congrFun (degreeMapMatrix_mulVec_principalEigenvector S htau hm hne) p
    have hmul_sub :
        (degreeMapMatrix S m *ᵥ fun q ↦ (ω n).hookingState.virtualVec q - (n : ℝ) * θ * v₁ q) p =
        (degreeMapMatrix S m *ᵥ (ω n).hookingState.virtualVec) p -
          (n : ℝ) * (degreeMapMatrix S m *ᵥ (θ • v₁)) p := by
      have heq : (fun q ↦ (ω n).hookingState.virtualVec q - (n : ℝ) * θ * v₁ q) =
          (ω n).hookingState.virtualVec - (n : ℝ) • (θ • v₁) := by
        ext q
        simp [mul_assoc]
      rw [heq, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hlin_p :
        ((degreeMapMatrix S m).toEuclideanLin
          ((Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun q ↦
            (ω n).hookingState.virtualVec q - (n : ℝ) * θ * v₁ q))) p =
        (Real.sqrt n)⁻¹ *
          ((degreeMapMatrix S m *ᵥ
            fun q ↦ (ω n).hookingState.virtualVec q - (n : ℝ) * θ * v₁ q) p) := by
      rw [map_smul, PiLp.smul_apply, smul_eq_mul]
      rfl
    simp only [Y, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hlin_p]
    rw [hdeg, Pi.add_apply, ← hlim, hmul_sub]
    ring
  have hlim0 : Tendsto
      (fun n : ℕ ↦ (Real.sqrt n)⁻¹ • WithLp.toLp 2 (degreeMapOffset S m)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa using hinv.smul_const (WithLp.toLp 2 (degreeMapOffset S m))
  have hdiff_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      Y n ω - (degreeMapMatrix S m).toEuclideanLin
        ((Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun q ↦
          (ω n).hookingState.virtualVec q - (n : ℝ) * θ * v₁ q))) atTop (𝓝 0) :=
    Filter.Eventually.of_forall fun ω ↦ by simpa only [hdiff_const] using hlim0
  have hdiff_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦
      Y n ω - (degreeMapMatrix S m).toEuclideanLin
        ((Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun q ↦
          (ω n).hookingState.virtualVec q - (n : ℝ) * θ * v₁ q))) P :=
    fun n ↦ (hY_meas n).sub (hlin_clt.forall_aemeasurable n)
  simpa only [dist_eq_norm, sub_zero] using
    tendsto_measureReal_dist_ge_of_tendsto_ae hdiff_meas hdiff_ae hε

/-- Refutation of `mk`-dimensional degree-vector CLT dimensioning and unscaled centering without
`n`: (i) `Dₙ` has `(m + 1)k` coordinates, never `mk`, and (ii) on `loopedK4Seed` (`m = 2`), for any
constant centering vector `c` (missing the factor `n`), `n⁻¹/² (Dₙ - c)` cannot converge in
distribution to any probability distribution. -/
theorem thm_clt_dimension_and_centering_disproof :
    (∀ {V : Type u} {E : Type v} (S : HookingSeed V E) (m : ℕ),
      Fintype.card (Fin (m + 1) × Fin S.numDistinctDegrees) ≠
        Fintype.card (Fin m × Fin S.numDistinctDegrees)) ∧
      Fintype.card (Fin 3 × Fin loopedK4Seed.numDistinctDegrees) = 6 ∧
      Fintype.card (Fin 2 × Fin loopedK4Seed.numDistinctDegrees) = 4 ∧
      ∀ (c : EuclideanSpace ℝ (Fin 3 × Fin loopedK4Seed.numDistinctDegrees))
        {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Z : Ω' → EuclideanSpace ℝ (Fin 3 × Fin loopedK4Seed.numDistinctDegrees)},
        ¬ TendstoInDistribution
            (fun (n : ℕ) (ω : NetworkSampleSpace loopedK4Seed 2) ↦
              (Real.sqrt n)⁻¹ • (WithLp.toLp 2 (ω n).hookingState.degreeVec - c))
            atTop Z (fun _ ↦ hookingNetworkMeasure loopedK4Seed (by rw [loopedK4Seed_tau0]; decide)
              (by decide : 0 < 2))
            P' := by
  refine ⟨fun S m ↦ ?_, by decide, by decide, fun c Ω' _ P' _ Z hclt ↦ ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    have hk := S.numDistinctDegrees_pos
    nlinarith
  · let P := hookingNetworkMeasure loopedK4Seed (by rw [loopedK4Seed_tau0]; decide)
      (by decide : 0 < 2)
    let Y : ℕ → NetworkSampleSpace loopedK4Seed 2 →
        EuclideanSpace ℝ (Fin 3 × Fin loopedK4Seed.numDistinctDegrees) :=
      fun n ω ↦ (n : ℝ)⁻¹ • (WithLp.toLp 2 (ω n).hookingState.degreeVec - c)
    have hclt' : TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt n • (Y n ω - 0)) atTop Z (fun _ ↦ P) P' := by
      have hev : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
          Real.sqrt n • (Y n ω - 0) =
            (Real.sqrt n)⁻¹ • (WithLp.toLp 2 (ω n).hookingState.degreeVec - c) := by
        refine Filter.Eventually.of_forall fun ω ↦ ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hsq : Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
          have hs_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          calc Real.sqrt n * (n : ℝ)⁻¹ = Real.sqrt n * (Real.sqrt n * Real.sqrt n)⁻¹ := by
                rw [Real.mul_self_sqrt hn_pos.le]
            _ = (Real.sqrt n)⁻¹ := by field_simp [hs_ne]
        dsimp only [Y]
        rw [sub_zero, smul_smul, hsq]
      have hm : ∀ n : ℕ, AEMeasurable (fun ω ↦ Real.sqrt n • (Y n ω - 0)) P := fun n ↦
        ((Measurable.of_discrete (f := fun h : NetworkHistory loopedK4Seed 2 n ↦
          Real.sqrt n • ((n : ℝ)⁻¹ • (WithLp.toLp 2 h.hookingState.degreeVec - c) - 0))).comp
          (measurable_pi_apply n)).aemeasurable
      exact hclt.congr_ae_eventually_eq hm hev
    let L : EuclideanSpace ℝ (Fin 3 × Fin loopedK4Seed.numDistinctDegrees) :=
      WithLp.toLp 2 (limitDegreeVec loopedK4Seed 2)
    have hL_ne : L ≠ 0 := by
      intro h0
      have h00 : L.ofLp (0, 0) = 0 := congrArg
        (fun v : EuclideanSpace ℝ (Fin 3 × Fin loopedK4Seed.numDistinctDegrees) ↦ v.ofLp (0, 0))
        h0
      have hval : L.ofLp (0, 0) = 10 / 7 := by
        change limitDegreeVec loopedK4Seed 2 ((0 : Fin 2).castSucc, 0) = 10 / 7
        rw [limitDegreeVec_active]
        change (balanceFactor (R := ℝ) (![3, 1] : Fin 2 → ℕ) 2 *
            principalEigenvector (![3, 1] : Fin 2 → ℕ) 0 2 (0, 0)) / ((2 - 0 : ℕ) : ℝ) = 10 / 7
        rw [principalEigenvector_apply, topSegment_apply, balanceFactor_def]
        simp [Fin.sum_univ_two]
        norm_num
      rw [hval] at h00
      norm_num at h00
    let ε : ℝ := ‖L‖ / 2
    have hε : 0 < ε := half_pos (norm_pos_iff.mpr hL_ne)
    have hp0 := tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hclt' hε
    simp only [sub_zero] at hp0
    have hY_meas : ∀ n : ℕ, AEMeasurable (Y n) P := fun n ↦
      ((Measurable.of_discrete (f := fun h : NetworkHistory loopedK4Seed 2 n ↦
        (n : ℝ)⁻¹ • (WithLp.toLp 2 h.hookingState.degreeVec - c))).comp
        (measurable_pi_apply n)).aemeasurable
    have hY_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Y n ω) atTop (𝓝 L) := by
      filter_upwards [ae_tendsto_inv_smul_degreeVec loopedK4Seed
        (by rw [loopedK4Seed_tau0]; decide) (by decide : 0 < 2) (by decide)] with ω hω
      have hto : Tendsto (fun n : ℕ ↦ WithLp.toLp 2 ((n : ℝ)⁻¹ • (ω n).hookingState.degreeVec))
          atTop (𝓝 L) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 3 × Fin 2 ↦ ℝ)).continuousAt.tendsto.comp hω
      have hc0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • c) atTop (𝓝 0) := by
        rw [← zero_smul ℝ c]
        exact tendsto_natCast_atTop_atTop.inv_tendsto_atTop.smul_const c
      have heq : (fun n : ℕ ↦ Y n ω) = fun n : ℕ ↦
          WithLp.toLp 2 ((n : ℝ)⁻¹ • (ω n).hookingState.degreeVec) - (n : ℝ)⁻¹ • c := by
        ext n p
        simp [Y]
        ring
      rw [heq]
      simpa only [sub_zero] using hto.sub hc0
    have hpL := tendsto_measureReal_dist_ge_of_tendsto_ae hY_meas hY_ae hε
    simp only [dist_eq_norm] at hpL
    have hsum : Tendsto (fun n : ℕ ↦
        P.real {ω | ε ≤ ‖Y n ω‖} + P.real {ω | ε ≤ ‖Y n ω - L‖}) atTop (𝓝 0) := by
      simpa only [add_zero] using hp0.add hpL
    have hge1 : ∀ n : ℕ,
        (1 : ℝ) ≤ P.real {ω | ε ≤ ‖Y n ω‖} + P.real {ω | ε ≤ ‖Y n ω - L‖} := fun n ↦ by
      have huniv : (Set.univ : Set (NetworkSampleSpace loopedK4Seed 2)) ⊆
          {ω | ε ≤ ‖Y n ω‖} ∪ {ω | ε ≤ ‖Y n ω - L‖} := fun ω _ ↦ by
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
        dsimp only [ε] at hnot
        have htri : ‖L‖ ≤ ‖Y n ω‖ + ‖Y n ω - L‖ := by
          simpa only [norm_sub_rev (Y n ω) L] using norm_le_norm_add_norm_sub' L (Y n ω)
        linarith [hnot.1, hnot.2]
      calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
        _ ≤ P.real ({ω | ε ≤ ‖Y n ω‖} ∪ {ω | ε ≤ ‖Y n ω - L‖}) := measureReal_mono huniv
        _ ≤ P.real {ω | ε ≤ ‖Y n ω‖} + P.real {ω | ε ≤ ‖Y n ω - L‖} := measureReal_union_le _ _
    have hge_lim : (1 : ℝ) ≤ 0 := ge_of_tendsto hsum (Filter.Eventually.of_forall hge1)
    norm_num at hge_lim

end CentralLimitTheorems

/-! ### 6. Corollary 5.1 and Unary Degeneracy -/

section UnaryCorollary

/-- For unary networks (`m = 1`), `balanceFactor = τ₀ - 2`, strictly positive whenever `3 ≤ τ₀`.
-/
theorem balanceFactor_unary {V : Type u} {E : Type v} (S : HookingSeed V E) :
    balanceFactor (R := ℝ) S.mult 1 = (S.tau0 : ℝ) - 2 := by
  rw [balanceFactor_def, ← Nat.cast_sum, ← S.tau0_def]
  ring

/-- Active unary limiting proportions `(τ₀ - 2)/(τ₀ - 1) · (n_j - δ_{j,i})`. -/
theorem limitDegreeVec_unary_active {V : Type u} {E : Type v} (S : HookingSeed V E)
    (j : Fin S.numDistinctDegrees) :
    limitDegreeVec S 1 ((0 : Fin 1).castSucc, j) =
      (((S.tau0 : ℝ) - 2) / ((S.tau0 : ℝ) - 1)) *
        ((S.mult j : ℝ) - if j = S.hookIdx then 1 else 0) := by
  rw [limitDegreeVec_active, balanceFactor_unary, principalEigenvector_apply]
  dsimp only [Fin.castSucc_zero]
  rw [Fin.val_zero, fallingFactorial_zero, fallingFactorial_zero, div_one, one_mul,
    topSegment_apply, ← Nat.cast_sum, ← S.tau0_def]
  simp only [Nat.sub_zero, Nat.cast_one, div_one, one_mul]
  ring

/-- Inactive unary limiting proportions `(n_j - δ_{j,i}) / (τ₀ - 1)`. -/
theorem limitDegreeVec_unary_inactive {V : Type u} {E : Type v} (S : HookingSeed V E)
    (j : Fin S.numDistinctDegrees) :
    limitDegreeVec S 1 (Fin.last 1, j) =
      ((S.mult j : ℝ) - if j = S.hookIdx then 1 else 0) / ((S.tau0 : ℝ) - 1) := by
  rw [limitDegreeVec_inactive S (by decide : 0 < 1), principalEigenvector_apply]
  dsimp only
  rw [Nat.sub_self, fallingFactorial_zero, fallingFactorial_zero, div_one, one_mul,
    topSegment_apply, ← Nat.cast_sum, ← S.tau0_def]
  simp only [Nat.cast_one, one_mul, div_mul_eq_mul_div]

/-- Unary strong law: for `m = 1` and `3 ≤ S.tau0`, `n⁻¹ • Dₙ → limitDegreeVec S 1` almost
surely (including degenerate seeds with `S.mult S.hookIdx = 1`). -/
theorem corollary_unary_slln {V : Type u} {E : Type v} (S : HookingSeed V E)
    [Fintype V] [DecidableEq V] (htau3 : 3 ≤ S.tau0) :
    ∀ᵐ ω ∂hookingNetworkMeasure S (by omega) (by decide : 0 < 1),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (ω n).hookingState.degreeVec) atTop
        (𝓝 (limitDegreeVec S 1)) :=
  ae_tendsto_inv_smul_degreeVec S (by omega) (by decide : 0 < 1) (by omega)

/-- Unary Gaussian Central Limit Theorem: for `m = 1` and `3 ≤ S.tau0`,
`n⁻¹/² (Dₙ - n D*) → N(0, asymptoticDegreeCov S 1 _)` in distribution (including degenerate seeds
with `S.mult S.hookIdx = 1`). -/
theorem corollary_unary_clt {V : Type u} {E : Type v} (S : HookingSeed V E)
    [Fintype V] [DecidableEq V] (htau3 : 3 ≤ S.tau0) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : NetworkSampleSpace S 1) ↦
        (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun p ↦
          (ω n).hookingState.degreeVec p - (n : ℝ) * limitDegreeVec S 1 p))
      atTop (id : EuclideanSpace ℝ (Fin 2 × Fin S.numDistinctDegrees) → _)
      (fun _ ↦ hookingNetworkMeasure S (by omega) (by decide : 0 < 1))
      (multivariateGaussian 0 (asymptoticDegreeCov S 1 (by decide))) :=
  tendstoInDistribution_inv_sqrt_sub_degreeVec S (by omega) (by decide : 0 < 1) (by omega)

/-- Nondegeneracy characterization: all components of `v₁` are strictly positive in a unary
network (`3 ≤ S.tau0`) if and only if `1 < S.mult S.hookIdx`. -/
theorem unary_nondegenerate_iff {V : Type u} {E : Type v} (S : HookingSeed V E)
    (htau3 : 3 ≤ S.tau0) :
    1 < S.mult S.hookIdx ↔
      ∀ p : Fin 1 × Fin S.numDistinctDegrees, 0 < principalEigenvector S.mult S.hookIdx 1 p :=
  (forall_principalEigenvector_pos_iff S.mult S.hookIdx (by decide : 0 < 1) S.mult_pos
    (by rw [← S.tau0_def]; omega)).symm

/-- Degenerate unary hook limit: when `3 ≤ S.tau0` and `S.mult S.hookIdx = 1`, the balance factor
is strictly positive while both the active and inactive limiting hook proportions vanish (`0`). -/
theorem unary_degenerate_limit_eq_zero {V : Type u} {E : Type v} (S : HookingSeed V E)
    (htau3 : 3 ≤ S.tau0) (hdeg : S.mult S.hookIdx = 1) :
    0 < balanceFactor (R := ℝ) S.mult 1 ∧
      principalEigenvector S.mult S.hookIdx 1 (0, S.hookIdx) = 0 ∧
      limitDegreeVec S 1 ((0 : Fin 1).castSucc, S.hookIdx) = 0 ∧
      limitDegreeVec S 1 (Fin.last 1, S.hookIdx) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [balanceFactor_unary]
    have h3 : (3 : ℝ) ≤ (S.tau0 : ℝ) := Nat.cast_le.mpr htau3
    linarith
  · simp [principalEigenvector_apply, topSegment_apply, hdeg]
  · rw [limitDegreeVec_unary_active S, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hdeg]
    norm_num
  · rw [limitDegreeVec_unary_inactive S, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hdeg]
    norm_num

/-- Non-vacuous degenerate unary witness on `pawSeed` (`m = 1`, `τ₀ = 4`, `n_hook = 1`): hook
coordinates vanish in `v₁` and `D*`, yet both the strong law and multivariate Gaussian CLT hold. -/
theorem pawSeed_unary_slln_and_clt :
    pawSeed.mult pawSeed.hookIdx = 1 ∧
      principalEigenvector pawSeed.mult pawSeed.hookIdx 1 (0, pawSeed.hookIdx) = 0 ∧
      limitDegreeVec pawSeed 1 ((0 : Fin 1).castSucc, pawSeed.hookIdx) = 0 ∧
      limitDegreeVec pawSeed 1 (Fin.last 1, pawSeed.hookIdx) = 0 ∧
      (∀ᵐ ω ∂hookingNetworkMeasure pawSeed (by rw [pawSeed_tau0]; decide) (by decide : 0 < 1),
        Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (ω n).hookingState.degreeVec) atTop
          (𝓝 (limitDegreeVec pawSeed 1))) ∧
      TendstoInDistribution
        (fun (n : ℕ) (ω : NetworkSampleSpace pawSeed 1) ↦
          (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun p ↦
            (ω n).hookingState.degreeVec p - (n : ℝ) * limitDegreeVec pawSeed 1 p))
        atTop (id : EuclideanSpace ℝ (Fin 2 × Fin pawSeed.numDistinctDegrees) → _)
        (fun _ ↦ hookingNetworkMeasure pawSeed (by rw [pawSeed_tau0]; decide) (by decide : 0 < 1))
        (multivariateGaussian 0 (asymptoticDegreeCov pawSeed 1 (by decide))) := by
  have hdeg : pawSeed.mult pawSeed.hookIdx = 1 := rfl
  have htau3 : 3 ≤ pawSeed.tau0 := by rw [pawSeed_tau0]; decide
  have hzero := unary_degenerate_limit_eq_zero pawSeed htau3 hdeg
  exact ⟨hdeg, hzero.2.1, hzero.2.2.1, hzero.2.2.2,
    corollary_unary_slln pawSeed htau3, corollary_unary_clt pawSeed htau3⟩

end UnaryCorollary

end Papers.arxiv_2308_03857
