module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Das, Ankur Sinha, Sachin Jayaswal, "An
   Exact Algorithm for Optimization Problems with Inverse S-shaped Function", arXiv:2307.13781,
   https://arxiv.org/abs/2307.13781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13781.CompactAttainment
public import Papers.arxiv_2307_13781.FacilityAndExample

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# Inductive Construction and Unconditional Global Convergence of the IOA Algorithm

Inductively constructs valid Inner-Outer Approximation (IOA) sequences for Algorithm 1 (`IOAalgo`)
and establishes unconditional global convergence and finite stopping guarantees for both general
`InverseSProblem` instances and the `FacilityLocationProblem` specialization from Arka Das, Ankur
Sinha, and Sachin Jayaswal, *An Exact Algorithm for Optimization Problems with Inverse S-shaped
Function* (`arXiv:2307.13781`), under standard Lean axioms:

1. **Inductive construction of `IsIOASequence`**: `InverseSProblem.ioaStep`,
   `InverseSProblem.ioaStep_spec`, `InverseSProblem.ioaConstructSeq`,
   `InverseSProblem.ioaConstructSeq_isIOASequence`, `InverseSProblem.exists_isIOASequence`, and
   `InverseSProblem.exists_isIOASequence_of_convex`.
2. **Quantitative inner-approximation error bound and global IOA convergence**:
   `innerApproxVal_sub_le_of_mem`, `InverseSProblem.ioa_gap_le_sum_innerApprox_diff`,
   `InverseSProblem.ioa_gap_tendsto_zero`, `InverseSProblem.ioa_lb_tendsto_opt`,
   `InverseSProblem.ioa_ub_tendsto_opt`, `InverseSProblem.ioa_terminates_eps`, and
   `InverseSProblem.ioa_terminates_rel_eps`.
3. **Unconditional Theorems 2–3 and Facility Location convergence**:
   `InverseSProblem.theorem_2_unconditional`, `InverseSProblem.theorem_3_unconditional`,
   `InverseSProblem.algorithm_1_unconditional_convergence`,
   `InverseSProblem.algorithm_1_unconditional_convergence_of_convex`,
   `FacilityLocationProblem.isCompact_origFeasible`, `FacilityLocationProblem.exists_isFLPOptimal`,
   `FacilityLocationProblem.exists_isIOASequence`, and
   `FacilityLocationProblem.algorithm_1_unconditional_convergence`.
-/

public section

namespace Papers.arxiv_2307_13781

open scoped Matrix

variable {ιI ιJ ιM ιN : Type*}

/-! ### 1. Inductive construction of `IsIOASequence` for Algorithm 1 (`IOAalgo`) -/

section IOAConstruction

/-- Single outer-approximation iteration step of Algorithm 1 (`IOAalgo`): given an admissible
grid `S`, selects a global minimizer of `Mod-S^c` under tight Big-$M$ constants `P.bigM0` and
`P.bigM1`. -/
noncomputable def InverseSProblem.ioaStep
    [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hf : Continuous P.f) (hCompact : IsCompact P.origFeasible)
    (hne : P.origFeasible.Nonempty)
    (S : ιJ → Finset ℝ) : ModSCPoint ιI ιJ ιN :=
  let _ := Classical.propDecidable (P.CoversBounds S)
  if hS : P.CoversBounds S then
    (P.exists_isModSCOptimal hφ hf hCompact hne hS (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)).choose
  else
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Specification of `InverseSProblem.ioaStep`: whenever `S` covers `[e_j, K_j]`,
`P.ioaStep hφ hf hCompact hne S` is globally optimal for `Mod-S^c`. -/
theorem InverseSProblem.ioaStep_spec
    [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hf : Continuous P.f) (hCompact : IsCompact P.origFeasible)
    (hne : P.origFeasible.Nonempty)
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S) :
    P.IsModSCOptimal S P.bigM0 P.bigM1 (P.ioaStep hφ hf hCompact hne S) := by
  simp only [InverseSProblem.ioaStep, hS, ↓reduceDIte]
  exact (P.exists_isModSCOptimal hφ hf hCompact hne hS
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)).choose_spec

private noncomputable def ioaState
    [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hf : Continuous P.f) (hCompact : IsCompact P.origFeasible)
    (hne : P.origFeasible.Nonempty)
    (S₀ : ιJ → Finset ℝ) : ℕ → (ιJ → Finset ℝ) × ModSCPoint ιI ιJ ιN :=
  let _ := Classical.decEq ℝ
  Nat.rec (S₀, P.ioaStep hφ hf hCompact hne S₀) fun _ st ↦
    let S' : ιJ → Finset ℝ := fun j ↦ insert (st.2.z j) (st.1 j)
    (S', P.ioaStep hφ hf hCompact hne S')

/-- Inductively constructed iterate sequence of Algorithm 1 (`IOAalgo`) starting from initial grid
`S₀`: at each iteration `c`, solves `Mod-S^c` via `ioaStep` and inserts the optimal `z`-vector
into the grid for iteration `c + 1`. -/
noncomputable def InverseSProblem.ioaConstructSeq
    [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hf : Continuous P.f) (hCompact : IsCompact P.origFeasible)
    (hne : P.origFeasible.Nonempty)
    (S₀ : ιJ → Finset ℝ) : ℕ → ModSCPoint ιI ιJ ιN :=
  fun c ↦ (ioaState P hφ hf hCompact hne S₀ c).2

/-- The inductively constructed sequence `P.ioaConstructSeq hφ hf hCompact hne S₀` is a valid IOA
sequence whenever `S₀` covers `[e_j, K_j]`. -/
theorem InverseSProblem.ioaConstructSeq_isIOASequence
    [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hf : Continuous P.f) (hCompact : IsCompact P.origFeasible)
    (hne : P.origFeasible.Nonempty)
    {S₀ : ιJ → Finset ℝ} (hS₀ : P.CoversBounds S₀) :
    P.IsIOASequence S₀ (P.ioaConstructSeq hφ hf hCompact hne S₀) := by
  classical
  let st := ioaState P hφ hf hCompact hne S₀
  have hinv : ∀ c : ℕ,
      P.CoversBounds (st c).1 ∧ P.IsModSCOptimal (st c).1 P.bigM0 P.bigM1 (st c).2 := by
    intro c
    induction c with
    | zero =>
      exact ⟨hS₀, P.ioaStep_spec hφ hf hCompact hne hS₀⟩
    | succ c ih =>
      have hfeas := ((P.isModSCOptimal_iff _ _ _ _).mp ih.2).1
      have horig : ∀ j, (st c).2.z j ∈ Set.Icc (P.e j) (P.K j) := by
        simpa only [ModSCPoint.toOrig_snd_snd] using
          (P.mem_origFeasible_iff.mp (P.toOrig_mem_origFeasible_of_modSC hfeas)).2
      have hS' : P.CoversBounds (st (c + 1)).1 := by
        change P.CoversBounds (fun j ↦ insert ((st c).2.z j) ((st c).1 j))
        exact ih.1.insert_point horig
      exact ⟨hS', P.ioaStep_spec hφ hf hCompact hne hS'⟩
  have hgrid : ∀ c : ℕ,
      ioaGridSeq S₀ (P.ioaConstructSeq hφ hf hCompact hne S₀) c = (st c).1 := by
    intro c
    induction c with
    | zero =>
      rw [ioaGridSeq_zero]
      rfl
    | succ c ih =>
      funext j
      rw [ioaGridSeq_succ_eq_insert, ih]
      rfl
  refine (P.isIOASequence_iff _ _).mpr ⟨hS₀, fun c ↦ ?_⟩
  rw [hgrid c]
  exact (hinv c).2

/-- Unconditional existence of an IOA sequence starting from any admissible initial grid `S₀`
whenever `P.f` is continuous and `P.origFeasible` is compact and nonempty. -/
theorem InverseSProblem.exists_isIOASequence
    [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hf : Continuous P.f) (hCompact : IsCompact P.origFeasible)
    (hne : P.origFeasible.Nonempty)
    {S₀ : ιJ → Finset ℝ} (hS₀ : P.CoversBounds S₀) :
    ∃ q : ℕ → ModSCPoint ιI ιJ ιN, P.IsIOASequence S₀ q :=
  ⟨P.ioaConstructSeq hφ hf hCompact hne S₀,
    P.ioaConstructSeq_isIOASequence hφ hf hCompact hne hS₀⟩

/-- Unconditional existence of an IOA sequence starting from any admissible initial grid `S₀` under
global convexity of `P.f` and `P.g m` and a uniform `(x, y)` bound. -/
theorem InverseSProblem.exists_isIOASequence_of_convex
    [Finite ιI] [Fintype ιJ] [Finite ιN]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hf : ConvexOn ℝ Set.univ P.f)
    (hg : ∀ m, ConvexOn ℝ Set.univ (P.g m))
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hBound : ∃ B : ℝ, ∀ p ∈ P.origFeasible,
      (∀ i j, |p.1 i j| ≤ B) ∧ (∀ n, |(p.2.1 n : ℝ)| ≤ B))
    (hne : P.origFeasible.Nonempty)
    {S₀ : ιJ → Finset ℝ} (hS₀ : P.CoversBounds S₀) :
    ∃ q : ℕ → ModSCPoint ιI ιJ ιN, P.IsIOASequence S₀ q :=
  P.exists_isIOASequence hφ (convexOn_univ_continuous_prod2 hf)
    (P.isCompact_origFeasible_of_convex hg hBound) hne hS₀

end IOAConstruction

/-! ### 2. Quantitative inner-approximation error bound and global IOA convergence -/

section GlobalConvergence

private noncomputable def twoPointWeights [DecidableEq ℝ] (a b z : ℝ) : ℝ → ℝ :=
  fun q ↦ if q = a then (b - z) / (b - a) else if q = b then (z - a) / (b - a) else 0

private lemma twoPointWeights_le_innerApproxVal {ψ : ℝ → ℝ} {a b z : ℝ} {S : Finset ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) (hz : z ∈ Set.Icc a b) :
    ((b - z) / (b - a)) * ψ a + ((z - a) / (b - a)) * ψ b ≤ innerApproxVal ψ S z := by
  classical
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hne : b - a ≠ 0 := ne_of_gt hpos
  have hsub : ({a, b} : Finset ℝ) ⊆ S := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have hsum : ∀ f : ℝ → ℝ, (∑ q ∈ S, twoPointWeights a b z q * f q) =
      ((b - z) / (b - a)) * f a + ((z - a) / (b - a)) * f b := by
    intro f
    have hs : (∑ q ∈ S, twoPointWeights a b z q * f q) =
        ∑ q ∈ ({a, b} : Finset ℝ), twoPointWeights a b z q * f q := by
      symm
      refine Finset.sum_subset hsub fun q _ hq ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      simp [twoPointWeights, hq.1, hq.2]
    rw [hs, Finset.sum_pair (ne_of_lt hab)]
    simp [twoPointWeights, (ne_of_lt hab).symm]
  have hfeas : innerApproxFeasible S z (twoPointWeights a b z) := by
    refine (innerApproxFeasible_iff _ _ _).mpr ⟨fun q _ ↦ ?_, ?_, ?_⟩
    · dsimp only [twoPointWeights]
      split_ifs
      · exact div_nonneg (sub_nonneg.mpr hz.2) (le_of_lt hpos)
      · exact div_nonneg (sub_nonneg.mpr hz.1) (le_of_lt hpos)
      · exact le_rfl
    · simpa only [mul_one] using
        (hsum (fun _ ↦ (1 : ℝ))).trans (by field_simp [hne]; ring)
    · simpa only [id_eq] using
        (hsum id).trans (by simp only [id_eq]; field_simp [hne]; ring)
  calc
    ((b - z) / (b - a)) * ψ a + ((z - a) / (b - a)) * ψ b
        = innerApproxObj ψ S (twoPointWeights a b z) := by
      rw [innerApproxObj_def]
      exact (hsum ψ).symm
    _ ≤ innerApproxVal ψ S z := innerApproxObj_le_innerApproxVal hfeas

/-- Pointwise error bound when `z₀ ≤ z₁` for a grid point `z₀ ∈ S`: monotonicity of `ψ` gives
`ψ z₀ ≤ innerApproxVal ψ S z₁`, hence `ψ z₁ - innerApproxVal ψ S z₁ ≤ |ψ z₁ - ψ z₀|`. -/
theorem innerApproxVal_sub_le_of_le {ψ : ℝ → ℝ} {e K z₀ z₁ : ℝ} {S : Finset ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc e K) ψ) (hmono : MonotoneOn ψ (Set.Icc e K))
    (hK : K ∈ S) (hS : (S : Set ℝ) ⊆ Set.Icc e K)
    (hz₀ : z₀ ∈ S) (hz₁ : z₁ ∈ Set.Icc e K) (hle : z₀ ≤ z₁) :
    ψ z₁ - innerApproxVal ψ S z₁ ≤ |ψ z₁ - ψ z₀| := by
  have hK_mem : K ∈ Set.Icc e K := hS hK
  have hz₀_mem : z₀ ∈ Set.Icc e K := hS hz₀
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [innerApproxVal_eq_of_mem hconc hS hz₀, sub_self, abs_zero]
  · have hle_val :=
      twoPointWeights_le_innerApproxVal (ψ := ψ) hz₀ hK (hlt.trans_le hz₁.2) ⟨le_of_lt hlt, hz₁.2⟩
    have hKz₀_ne : K - z₀ ≠ 0 := ne_of_gt (sub_pos.mpr (hlt.trans_le hz₁.2))
    have hid : ((K - z₁) / (K - z₀)) * ψ z₀ + ((z₁ - z₀) / (K - z₀)) * ψ K =
        ψ z₀ + ((z₁ - z₀) / (K - z₀)) * (ψ K - ψ z₀) := by
      field_simp [hKz₀_ne]
      ring
    have hterm_nn : 0 ≤ ((z₁ - z₀) / (K - z₀)) * (ψ K - ψ z₀) :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr (le_of_lt hlt)) (sub_nonneg.mpr hz₀_mem.2))
        (sub_nonneg.mpr (hmono hz₀_mem hK_mem hz₀_mem.2))
    have hψz₀_le : ψ z₀ ≤ innerApproxVal ψ S z₁ := by linarith
    exact (sub_le_sub_left hψz₀_le (ψ z₁)).trans (le_abs_self _)

/-- Quantitative pointwise error bound for the piecewise-linear inner approximation: for a concave,
monotone function `ψ` on `[e, K]` (`e < K`), the approximation error at any `z₁ ∈ [e, K]` is
controlled by the distance to any interior/right grid point `z₀ ∈ S` with `e < z₀`. -/
theorem innerApproxVal_sub_le_of_mem {ψ : ℝ → ℝ} {e K z₀ z₁ : ℝ} {S : Finset ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc e K) ψ) (hmono : MonotoneOn ψ (Set.Icc e K))
    (heK : e < K) (he : e ∈ S) (hK : K ∈ S) (hS : (S : Set ℝ) ⊆ Set.Icc e K)
    (hz₀ : z₀ ∈ S) (hz₀_gt : e < z₀) (hz₁ : z₁ ∈ Set.Icc e K) :
    ψ z₁ - innerApproxVal ψ S z₁ ≤
      |ψ z₁ - ψ z₀| + ((ψ K - ψ e) / (z₀ - e)) * |z₁ - z₀| := by
  have he_mem : e ∈ Set.Icc e K := ⟨le_rfl, le_of_lt heK⟩
  have hK_mem : K ∈ Set.Icc e K := ⟨le_of_lt heK, le_rfl⟩
  have hz₀_mem : z₀ ∈ Set.Icc e K := hS hz₀
  have hψKe_nn : 0 ≤ ψ K - ψ e := sub_nonneg.mpr (hmono he_mem hK_mem (le_of_lt heK))
  have hslope_nn : 0 ≤ (ψ K - ψ e) / (z₀ - e) :=
    div_nonneg hψKe_nn (le_of_lt (sub_pos.mpr hz₀_gt))
  rcases lt_trichotomy z₀ z₁ with hlt | rfl | hgt
  · have hle_val :=
      twoPointWeights_le_innerApproxVal (ψ := ψ) hz₀ hK (hlt.trans_le hz₁.2) ⟨le_of_lt hlt, hz₁.2⟩
    have hKz₀_ne : K - z₀ ≠ 0 := ne_of_gt (sub_pos.mpr (hlt.trans_le hz₁.2))
    have hid : ((K - z₁) / (K - z₀)) * ψ z₀ + ((z₁ - z₀) / (K - z₀)) * ψ K =
        ψ z₀ + ((z₁ - z₀) / (K - z₀)) * (ψ K - ψ z₀) := by
      field_simp [hKz₀_ne]
      ring
    have hterm_nn : 0 ≤ ((z₁ - z₀) / (K - z₀)) * (ψ K - ψ z₀) :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr (le_of_lt hlt)) (sub_nonneg.mpr hz₀_mem.2))
        (sub_nonneg.mpr (hmono hz₀_mem hK_mem hz₀_mem.2))
    have hψz₀_le : ψ z₀ ≤ innerApproxVal ψ S z₁ := by linarith
    have h1 : ψ z₁ - innerApproxVal ψ S z₁ ≤ |ψ z₁ - ψ z₀| :=
      (sub_le_sub_left hψz₀_le (ψ z₁)).trans (le_abs_self _)
    have h2 : 0 ≤ ((ψ K - ψ e) / (z₀ - e)) * |z₁ - z₀| :=
      mul_nonneg hslope_nn (abs_nonneg _)
    linarith
  · rw [innerApproxVal_eq_of_mem hconc hS hz₀, sub_self]
    positivity
  · have hle_val :=
      twoPointWeights_le_innerApproxVal (ψ := ψ) he hz₀ (hz₁.1.trans_lt hgt) ⟨hz₁.1, le_of_lt hgt⟩
    have hz₀e_pos : 0 < z₀ - e := sub_pos.mpr (hz₁.1.trans_lt hgt)
    have hz₀e_ne : z₀ - e ≠ 0 := ne_of_gt hz₀e_pos
    have hid : ((z₀ - z₁) / (z₀ - e)) * ψ e + ((z₁ - e) / (z₀ - e)) * ψ z₀ =
        ψ z₀ - ((z₀ - z₁) / (z₀ - e)) * (ψ z₀ - ψ e) := by
      field_simp [hz₀e_ne]
      ring
    have hψz₀_le : ψ z₀ - ψ e ≤ ψ K - ψ e :=
      sub_le_sub_right (hmono hz₀_mem hK_mem hz₀_mem.2) (ψ e)
    have habs_eq : z₀ - z₁ = |z₁ - z₀| := by
      rw [abs_of_neg (sub_neg.mpr hgt)]
      ring
    have hprod_le : ((z₀ - z₁) / (z₀ - e)) * (ψ z₀ - ψ e) ≤
        ((ψ K - ψ e) / (z₀ - e)) * |z₁ - z₀| := by
      rw [show ((z₀ - z₁) / (z₀ - e)) * (ψ z₀ - ψ e) =
        ((ψ z₀ - ψ e) / (z₀ - e)) * (z₀ - z₁) by ring, habs_eq]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hψz₀_le (le_of_lt hz₀e_pos)) (abs_nonneg _)
    have hdiff_le : ψ z₁ - innerApproxVal ψ S z₁ ≤
        (ψ z₁ - ψ z₀) + ((z₀ - z₁) / (z₀ - e)) * (ψ z₀ - ψ e) := by linarith
    have habs_le : ψ z₁ - ψ z₀ ≤ |ψ z₁ - ψ z₀| := le_abs_self _
    linarith

/-- Pointwise upper bound on the IOA optimality gap `UB_c - LB_c` in terms of the concave
inner-approximation errors at `(q c).z`. -/
theorem InverseSProblem.ioa_gap_le_sum_innerApprox_diff [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S₀ : ιJ → Finset ℝ} {q : ℕ → ModSCPoint ιI ιJ ιN} (hseq : P.IsIOASequence S₀ q)
    (c : ℕ) :
    P.ioaUB q c - P.ioaLB q c ≤
      ∑ j : ιJ, (P.phiCap j ((q c).z j) -
        innerApproxVal (P.phiCap j) (ioaGridSeq S₀ q c j) ((q c).z j)) := by
  have hfeas := ((P.isModSCOptimal_iff _ _ _ _).mp (((P.isIOASequence_iff _ _).mp hseq).2 c)).1
  have hmem := (P.mem_modSCFeasible_iff _ _ _).mp hfeas
  have hbin := P.mem_binaryFeasible_iff.mp hmem.1
  have horig := (P.mem_origFeasible_iff.mp hbin.1).2
  have hS := (P.coversBounds_iff _).mp (hseq.coversBounds c)
  have hub_eq : P.ioaUB q c = P.binaryObj (q c).toBinary := by
    rw [P.ioaUB_def, ← ModSCPoint.toBinary_toOrig (q c), P.binaryObj_eq_origObj hφ hmem.1]
  rw [hub_eq, P.ioaLB_def, P.binaryObj_def, P.modSCObj_def,
    ModSCPoint.toBinary_x, ModSCPoint.toBinary_y, ModSCPoint.toBinary_z,
    ModSCPoint.toBinary_l₀, ModSCPoint.toBinary_l₁]
  have hdiff : P.f ((q c).x, intVecCast (q c).y) +
      ∑ j : ιJ, (q c).l₀ j * P.phiCap j ((q c).z j) +
      ∑ j : ιJ, (q c).l₁ j * P.phiCup j ((q c).z j) -
      (P.f ((q c).x, intVecCast (q c).y) + ∑ j : ιJ, (q c).w j + ∑ j : ιJ, (q c).p j) =
      ∑ j : ιJ, (((q c).l₀ j * P.phiCap j ((q c).z j) - (q c).w j) +
        ((q c).l₁ j * P.phiCup j ((q c).z j) - (q c).p j)) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hepi := P.modSC_epigraph_lower_bounds hfeas j
  have hz_mem : (q c).z j ∈ Set.Icc (P.e j) (P.K j) := by
    simpa only [ModSCPoint.toBinary_toOrig, ModSCPoint.toOrig_snd_snd] using horig j
  have hconc : ConcaveOn ℝ (Set.Icc (P.e j) (P.K j)) (P.phiCap j) := by
    have heq : P.phiCap j = concaveExt (P.φ j) (P.z₀ j) (P.dMinus j) := funext (P.phiCap_def j)
    rw [heq]
    exact (hφ j).concaveOn_concaveExt
  have hia_le : innerApproxVal (P.phiCap j) (ioaGridSeq S₀ q c j) ((q c).z j) ≤
      P.phiCap j ((q c).z j) :=
    innerApproxVal_le hconc (hS j).1 (hS j).2.1 (hS j).2.2 hz_mem
  have hl0 : Optimization.IsBinary ((q c).l₀ j) := by
    simpa only [ModSCPoint.toBinary_l₀] using (hbin.2.1 j).1
  have hw_le : (q c).l₀ j * P.phiCap j ((q c).z j) - (q c).w j ≤
      P.phiCap j ((q c).z j) -
        innerApproxVal (P.phiCap j) (ioaGridSeq S₀ q c j) ((q c).z j) := by
    have hmul : (q c).l₀ j * (P.phiCap j ((q c).z j) -
        innerApproxVal (P.phiCap j) (ioaGridSeq S₀ q c j) ((q c).z j)) ≤
        1 * (P.phiCap j ((q c).z j) -
          innerApproxVal (P.phiCap j) (ioaGridSeq S₀ q c j) ((q c).z j)) :=
      mul_le_mul_of_nonneg_right hl0.le_one (sub_nonneg.mpr hia_le)
    linarith [hepi.1]
  linarith [hepi.2]

private lemma ioaGridSeq_mono (S₀ : ιJ → Finset ℝ) (q : ℕ → ModSCPoint ιI ιJ ιN)
    {a b : ℕ} (hab : a ≤ b) (j : ιJ) :
    ioaGridSeq S₀ q a j ⊆ ioaGridSeq S₀ q b j := by
  induction hab with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (ioaGridSeq_subset_succ S₀ q _ j)

private lemma tendsto_finset_sum_real {β : Type*} (s : Finset β) {f : β → ℕ → ℝ}
    (hf : ∀ b ∈ s, Filter.Tendsto (f b) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ ∑ b ∈ s, f b k) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | @insert b s hbs ih =>
    have heq : (fun k ↦ ∑ c ∈ insert b s, f c k) = fun k ↦ f b k + ∑ c ∈ s, f c k := by
      funext k
      exact Finset.sum_insert hbs
    rw [heq, ← add_zero (0 : ℝ)]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

/-- Global asymptotic convergence of the IOA optimality gap `UB_c - LB_c → 0` as `c → ∞`. -/
theorem InverseSProblem.ioa_gap_tendsto_zero [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S₀ : ιJ → Finset ℝ} {q : ℕ → ModSCPoint ιI ιJ ιN} (hseq : P.IsIOASequence S₀ q) :
    Filter.Tendsto (fun c ↦ P.ioaUB q c - P.ioaLB q c) Filter.atTop (nhds 0) := by
  let gap : ℕ → ℝ := fun c ↦ P.ioaUB q c - P.ioaLB q c
  have hgap_nn : ∀ c, 0 ≤ gap c := fun c ↦ sub_nonneg.mpr (hseq.lb_le_ub hφ c)
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex : ∀ N : ℕ, ∃ c ≥ N, ε ≤ gap c := by
    intro N
    obtain ⟨c, hcN, hdist⟩ := hfreq N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hgap_nn c)] at hdist
    exact ⟨c, hcN, hdist⟩
  let φ : ℕ → ℕ := Nat.rec (hex 0).choose (fun _ k ↦ (hex (k + 1)).choose)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hex (φ k + 1)).choose_spec.1
  have hφ_ge : ∀ k, ε ≤ gap (φ k) := fun k ↦ by
    cases k with
    | zero => exact (hex 0).choose_spec.2
    | succ k => exact (hex (φ k + 1)).choose_spec.2
  let Zbox : Set (ιJ → ℝ) := Set.univ.pi fun j ↦ Set.Icc (P.e j) (P.K j)
  have hZbox : IsCompact Zbox := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hz_mem : ∀ c : ℕ, (q c).z ∈ Zbox := by
    intro c j _
    have hfeas := ((P.isModSCOptimal_iff _ _ _ _).mp (((P.isIOASequence_iff _ _).mp hseq).2 c)).1
    simpa only [ModSCPoint.toOrig_snd_snd] using
      (P.mem_origFeasible_iff.mp (P.toOrig_mem_origFeasible_of_modSC hfeas)).2 j
  obtain ⟨zStar, hzStar_mem, ψ, hψ_mono, hlim⟩ := hZbox.tendsto_subseq fun k ↦ hz_mem (φ k)
  let η : ℕ → ℕ := φ ∘ ψ
  have hη_mono : StrictMono η := hφ_mono.comp hψ_mono
  have hz_lim : ∀ j, Filter.Tendsto (fun k ↦ (q (η k)).z j)
      Filter.atTop (nhds (zStar j)) := fun j ↦
    (continuous_apply j).continuousAt.tendsto.comp hlim
  have herr_lim : ∀ j : ιJ, Filter.Tendsto
      (fun k ↦ P.phiCap j ((q (η (k + 1))).z j) -
        innerApproxVal (P.phiCap j) (ioaGridSeq S₀ q (η (k + 1)) j) ((q (η (k + 1))).z j))
      Filter.atTop (nhds 0) := by
    intro j
    have hconc : ConcaveOn ℝ (Set.Icc (P.e j) (P.K j)) (P.phiCap j) := by
      have heq : P.phiCap j = concaveExt (P.φ j) (P.z₀ j) (P.dMinus j) :=
        funext (P.phiCap_def j)
      rw [heq]
      exact (hφ j).concaveOn_concaveExt
    have hmono : MonotoneOn (P.phiCap j) (Set.Icc (P.e j) (P.K j)) := by
      have heq : P.phiCap j = concaveExt (P.φ j) (P.z₀ j) (P.dMinus j) :=
        funext (P.phiCap_def j)
      rw [heq]
      exact (hφ j).monotoneOn_concaveExt
    rcases eq_or_lt_of_le (hφ j).e_le_K with heK | heK
    · have hzero : (fun k ↦ P.phiCap j ((q (η (k + 1))).z j) -
          innerApproxVal (P.phiCap j) (ioaGridSeq S₀ q (η (k + 1)) j)
            ((q (η (k + 1))).z j)) = fun _ ↦ 0 := by
        ext k
        have hz_icc := hz_mem (η (k + 1)) j trivial
        have hS := ((P.coversBounds_iff _).mp (hseq.coversBounds (η (k + 1)))) j
        have hz_eq : (q (η (k + 1))).z j = P.e j :=
          le_antisymm (heK ▸ hz_icc.2) hz_icc.1
        rw [innerApproxVal_eq_of_mem hconc hS.2.2 (hz_eq ▸ hS.1), sub_self]
      rw [hzero]
      exact tendsto_const_nhds
    · have hcap_cont : ContinuousOn (P.phiCap j) (Set.Icc (P.e j) (P.K j)) := by
        have heq : P.phiCap j = concaveExt (P.φ j) (P.z₀ j) (P.dMinus j) :=
          funext (P.phiCap_def j)
        rw [heq]
        exact (hφ j).continuousOn_concaveExt
      have hz_within : Filter.Tendsto (fun k ↦ (q (η k)).z j)
          Filter.atTop (nhdsWithin (zStar j) (Set.Icc (P.e j) (P.K j))) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨hz_lim j, Filter.Eventually.of_forall fun k ↦ hz_mem (η k) j trivial⟩
      have hcap_lim : Filter.Tendsto (fun k ↦ P.phiCap j ((q (η k)).z j))
          Filter.atTop (nhds (P.phiCap j (zStar j))) :=
        (hcap_cont (zStar j) (hzStar_mem j trivial)).tendsto.comp hz_within
      rcases eq_or_lt_of_le (hzStar_mem j trivial).1 with hez | hez
      · have hcap_next : Filter.Tendsto
            (fun k ↦ |P.phiCap j ((q (η (k + 1))).z j) - P.phiCap j (P.e j)|)
            Filter.atTop (nhds 0) := by
          have h := ((hcap_lim.comp (Filter.tendsto_add_atTop_nat 1)).sub
            (tendsto_const_nhds (x := P.phiCap j (P.e j)))).abs
          simpa only [Function.comp_def, hez, sub_self, abs_zero] using h
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcap_next
          (fun k ↦ ?_) (fun k ↦ ?_)
        · have hS := ((P.coversBounds_iff _).mp (hseq.coversBounds (η (k + 1)))) j
          exact sub_nonneg.mpr
            (innerApproxVal_le hconc hS.1 hS.2.1 hS.2.2 (hz_mem (η (k + 1)) j trivial))
        · have hS := ((P.coversBounds_iff _).mp (hseq.coversBounds (η (k + 1)))) j
          have hz_icc := hz_mem (η (k + 1)) j trivial
          exact innerApproxVal_sub_le_of_le hconc hmono hS.2.1 hS.2.2 hS.1 hz_icc hz_icc.1
      · have hdiff_phi : Filter.Tendsto
            (fun k ↦ |P.phiCap j ((q (η (k + 1))).z j) - P.phiCap j ((q (η k)).z j)|)
            Filter.atTop (nhds 0) := by
          have h := ((hcap_lim.comp (Filter.tendsto_add_atTop_nat 1)).sub hcap_lim).abs
          simpa only [Function.comp_def, sub_self, abs_zero] using h
        have hdiff_z : Filter.Tendsto
            (fun k ↦ |(q (η (k + 1))).z j - (q (η k)).z j|)
            Filter.atTop (nhds 0) := by
          have h := (((hz_lim j).comp (Filter.tendsto_add_atTop_nat 1)).sub (hz_lim j)).abs
          simpa only [Function.comp_def, sub_self, abs_zero] using h
        let δ : ℝ := (zStar j - P.e j) / 2
        have hδ : 0 < δ := half_pos (sub_pos.mpr hez)
        let L : ℝ := (P.phiCap j (P.K j) - P.phiCap j (P.e j)) / δ
        have hub_lim : Filter.Tendsto
            (fun k ↦ |P.phiCap j ((q (η (k + 1))).z j) - P.phiCap j ((q (η k)).z j)| +
              L * |(q (η (k + 1))).z j - (q (η k)).z j|)
            Filter.atTop (nhds 0) := by
          simpa only [mul_zero, add_zero] using hdiff_phi.add (hdiff_z.const_mul L)
        have hψKe_nn : 0 ≤ P.phiCap j (P.K j) - P.phiCap j (P.e j) :=
          sub_nonneg.mpr (hmono ⟨le_rfl, le_of_lt heK⟩ ⟨le_of_lt heK, le_rfl⟩ (le_of_lt heK))
        have hlt_z : zStar j - δ < zStar j := by dsimp only [δ]; linarith
        have hev : ∀ᶠ k in Filter.atTop, δ ≤ (q (η k)).z j - P.e j :=
          ((hz_lim j).eventually (Ioi_mem_nhds (a := zStar j - δ) hlt_z)).mono
            fun k hk ↦ by dsimp only [δ] at hk ⊢; linarith
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim
          (Filter.Eventually.of_forall fun k ↦ ?_) (hev.mono fun k hdk ↦ ?_)
        · have hS := ((P.coversBounds_iff _).mp (hseq.coversBounds (η (k + 1)))) j
          exact sub_nonneg.mpr
            (innerApproxVal_le hconc hS.1 hS.2.1 hS.2.2 (hz_mem (η (k + 1)) j trivial))
        · have hS := ((P.coversBounds_iff _).mp (hseq.coversBounds (η (k + 1)))) j
          have hgrid_mem : (q (η k)).z j ∈ ioaGridSeq S₀ q (η (k + 1)) j :=
            ioaGridSeq_mono S₀ q (Nat.succ_le_of_lt (hη_mono (Nat.lt_succ_self k))) j
              (mem_ioaGridSeq_succ_self S₀ q (η k) j)
          have hbound := innerApproxVal_sub_le_of_mem hconc hmono heK hS.1 hS.2.1 hS.2.2
            hgrid_mem (by linarith) (hz_mem (η (k + 1)) j trivial)
          have hslope_le :
              (P.phiCap j (P.K j) - P.phiCap j (P.e j)) / ((q (η k)).z j - P.e j) ≤ L :=
            div_le_div_of_nonneg_left hψKe_nn hδ hdk
          have hmul_le := mul_le_mul_of_nonneg_right hslope_le
            (abs_nonneg ((q (η (k + 1))).z j - (q (η k)).z j))
          linarith
  have hsum_lim : Filter.Tendsto
      (fun k ↦ ∑ j : ιJ, (P.phiCap j ((q (η (k + 1))).z j) -
        innerApproxVal (P.phiCap j) (ioaGridSeq S₀ q (η (k + 1)) j) ((q (η (k + 1))).z j)))
      Filter.atTop (nhds 0) :=
    tendsto_finset_sum_real Finset.univ fun j _ ↦ herr_lim j
  have hε_le : ε ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hsum_lim fun k ↦
    (hφ_ge (ψ (k + 1))).trans (P.ioa_gap_le_sum_innerApprox_diff hφ hseq (η (k + 1)))
  linarith

private lemma ioa_lb_ub_tendsto_of_isOrigOptimal [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S₀ : ιJ → Finset ℝ} {q : ℕ → ModSCPoint ιI ιJ ιN} (hseq : P.IsIOASequence S₀ q)
    {rStar : Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ)} (hrStar : P.IsOrigOptimal rStar) :
    Filter.Tendsto (P.ioaLB q) Filter.atTop (nhds (P.origObj rStar)) ∧
      Filter.Tendsto (P.ioaUB q) Filter.atTop (nhds (P.origObj rStar)) := by
  have hGap := P.ioa_gap_tendsto_zero hφ hseq
  have hdiff_lb : Filter.Tendsto (fun c ↦ P.origObj rStar - P.ioaLB q c)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGap
      (fun c ↦ sub_nonneg.mpr (hseq.lb_le_origObj hφ c ((P.isOrigOptimal_iff _).mp hrStar).1))
      (fun c ↦ ?_)
    have hc_orig := P.toOrig_mem_origFeasible_of_modSC
      ((P.isModSCOptimal_iff _ _ _ _).mp (((P.isIOASequence_iff _ _).mp hseq).2 c)).1
    rw [P.ioaUB_def]
    exact sub_le_sub_right (((P.isOrigOptimal_iff _).mp hrStar).2 (q c).toOrig hc_orig)
      (P.ioaLB q c)
  have hLB : Filter.Tendsto (P.ioaLB q) Filter.atTop (nhds (P.origObj rStar)) := by
    have heq : P.ioaLB q = fun c ↦ P.origObj rStar - (P.origObj rStar - P.ioaLB q c) := by
      ext c
      ring
    rw [heq]
    simpa only [sub_zero] using tendsto_const_nhds.sub hdiff_lb
  have hUB : Filter.Tendsto (P.ioaUB q) Filter.atTop (nhds (P.origObj rStar)) := by
    have heq : P.ioaUB q = fun c ↦ (P.ioaUB q c - P.ioaLB q c) + P.ioaLB q c := by
      ext c
      ring
    rw [heq]
    simpa only [zero_add] using hGap.add hLB
  exact ⟨hLB, hUB⟩

/-- Convergence of the IOA lower-bound sequence `ioaLB q` to the global optimal value. -/
theorem InverseSProblem.ioa_lb_tendsto_opt [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hf : Continuous P.f) (hCompact : IsCompact P.origFeasible)
    {S₀ : ιJ → Finset ℝ} {q : ℕ → ModSCPoint ιI ιJ ιN} (hseq : P.IsIOASequence S₀ q) :
    ∃ rStar, P.IsOrigOptimal rStar ∧
      Filter.Tendsto (P.ioaLB q) Filter.atTop (nhds (P.origObj rStar)) := by
  have hne : P.origFeasible.Nonempty := ⟨(q 0).toOrig,
    P.toOrig_mem_origFeasible_of_modSC
      ((P.isModSCOptimal_iff _ _ _ _).mp (((P.isIOASequence_iff _ _).mp hseq).2 0)).1⟩
  obtain ⟨rStar, hrStar⟩ := P.exists_isOrigOptimal hφ hf hCompact hne
  exact ⟨rStar, hrStar, (ioa_lb_ub_tendsto_of_isOrigOptimal P hφ hseq hrStar).1⟩

/-- Convergence of the IOA upper-bound sequence `ioaUB q` to the global optimal value. -/
theorem InverseSProblem.ioa_ub_tendsto_opt [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hf : Continuous P.f) (hCompact : IsCompact P.origFeasible)
    {S₀ : ιJ → Finset ℝ} {q : ℕ → ModSCPoint ιI ιJ ιN} (hseq : P.IsIOASequence S₀ q) :
    ∃ rStar, P.IsOrigOptimal rStar ∧
      Filter.Tendsto (P.ioaUB q) Filter.atTop (nhds (P.origObj rStar)) := by
  have hne : P.origFeasible.Nonempty := ⟨(q 0).toOrig,
    P.toOrig_mem_origFeasible_of_modSC
      ((P.isModSCOptimal_iff _ _ _ _).mp (((P.isIOASequence_iff _ _).mp hseq).2 0)).1⟩
  obtain ⟨rStar, hrStar⟩ := P.exists_isOrigOptimal hφ hf hCompact hne
  exact ⟨rStar, hrStar, (ioa_lb_ub_tendsto_of_isOrigOptimal P hφ hseq hrStar).2⟩

/-- Finite `ε`-termination of Algorithm 1: for every `ε > 0`, there exists `c` with
`UB_c - LB_c ≤ ε`. -/
theorem InverseSProblem.ioa_terminates_eps [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S₀ : ιJ → Finset ℝ} {q : ℕ → ModSCPoint ιI ιJ ιN} (hseq : P.IsIOASequence S₀ q) :
    ∀ ε > 0, ∃ c : ℕ, P.ioaUB q c - P.ioaLB q c ≤ ε := fun _ hε ↦
  ((P.ioa_gap_tendsto_zero hφ hseq).eventually (Iic_mem_nhds hε)).exists

/-- Finite relative `ε`-termination of Algorithm 1 when the global optimum is strictly positive:
for every `ε > 0`, there exists `c` with `0 < LB_c` and `(UB_c - LB_c) / LB_c ≤ ε`. -/
theorem InverseSProblem.ioa_terminates_rel_eps [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S₀ : ιJ → Finset ℝ} {q : ℕ → ModSCPoint ιI ιJ ιN} (hseq : P.IsIOASequence S₀ q)
    (hpos : ∃ rStar, P.IsOrigOptimal rStar ∧ 0 < P.origObj rStar) :
    ∀ ε > 0, ∃ c : ℕ, 0 < P.ioaLB q c ∧ (P.ioaUB q c - P.ioaLB q c) / P.ioaLB q c ≤ ε := by
  obtain ⟨rStar, hrStar, hOptPos⟩ := hpos
  have hLB := (ioa_lb_ub_tendsto_of_isOrigOptimal P hφ hseq hrStar).1
  have hGap := P.ioa_gap_tendsto_zero hφ hseq
  have hDiv : Filter.Tendsto (fun c ↦ (P.ioaUB q c - P.ioaLB q c) / P.ioaLB q c)
      Filter.atTop (nhds (0 / P.origObj rStar)) :=
    hGap.div hLB (ne_of_gt hOptPos)
  rw [zero_div] at hDiv
  intro ε hε
  exact ((hLB.eventually (Ioi_mem_nhds hOptPos)).and
    (hDiv.eventually (Iic_mem_nhds hε))).exists

end GlobalConvergence

/-! ### 3. Unconditional Theorems 2–3 and Facility Location instantiation -/

section UnconditionalTheorems

/-- Unconditional Theorem 2 (`th:equal`): for the inductively constructed IOA sequence
`q = P.ioaConstructSeq hφ hf hCompact hne S₀`, whenever `(q (c + 1)).z = (q c).z` (and in
particular whenever `(x, y, z, w, p)` repeats), the optimality gap vanishes and `(q c).toOrig`
and `(q (c + 1)).toOrig` are globally optimal for the original problem. -/
theorem InverseSProblem.theorem_2_unconditional
    [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hf : Continuous P.f) (hCompact : IsCompact P.origFeasible)
    (hne : P.origFeasible.Nonempty)
    {S₀ : ιJ → Finset ℝ} (hS₀ : P.CoversBounds S₀) :
    let q := P.ioaConstructSeq hφ hf hCompact hne S₀
    P.IsIOASequence S₀ q ∧
      (∀ c : ℕ, (q (c + 1)).z = (q c).z →
        P.ioaLB q (c + 1) = P.ioaUB q (c + 1) ∧
        P.IsOrigOptimal (q (c + 1)).toOrig ∧
        P.IsOrigOptimal (q c).toOrig) ∧
      (∀ c : ℕ, (q (c + 1)).x = (q c).x ∧ (q (c + 1)).y = (q c).y ∧
        (q (c + 1)).z = (q c).z ∧ (q (c + 1)).w = (q c).w ∧ (q (c + 1)).p = (q c).p →
        P.ioaLB q (c + 1) = P.ioaUB q (c + 1) ∧ P.ioaLB q c = P.ioaUB q c ∧
        P.IsOrigOptimal (q c).toOrig) := by
  intro q
  have hseq : P.IsIOASequence S₀ q :=
    P.ioaConstructSeq_isIOASequence hφ hf hCompact hne hS₀
  exact ⟨hseq, fun c hz ↦ ⟨(P.theorem_2_optimal_of_same_z hφ hseq hz).1,
    (P.theorem_2_optimal_of_same_z hφ hseq hz).2,
    P.theorem_2_prev_optimal_of_same_z hφ hseq hz⟩,
    fun c heq ↦ P.theorem_2_equal_consecutive_solutions hφ hseq heq⟩

/-- Unconditional Theorem 3: for the inductively constructed IOA sequence
`q = P.ioaConstructSeq hφ hf hCompact hne S₀`, `ioaLB q` is monotonically nondecreasing, and at
every non-optimal iterate `q c` whose `z`-projection (or `(x, y, z)`-projection) is unique among
optimal solutions of `Mod-S^c`, `ioaLB q c < ioaLB q (c + 1)`. -/
theorem InverseSProblem.theorem_3_unconditional
    [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hf : Continuous P.f) (hCompact : IsCompact P.origFeasible)
    (hne : P.origFeasible.Nonempty)
    {S₀ : ιJ → Finset ℝ} (hS₀ : P.CoversBounds S₀) :
    let q := P.ioaConstructSeq hφ hf hCompact hne S₀
    P.IsIOASequence S₀ q ∧
      Monotone (P.ioaLB q) ∧
      (∀ c : ℕ, ¬ P.IsOrigOptimal (q c).toOrig →
        (∀ q' ∈ P.modSCFeasible (ioaGridSeq S₀ q c) P.bigM0 P.bigM1,
          P.modSCObj q' ≤ P.modSCObj (q c) → q'.z = (q c).z) →
        P.ioaLB q c < P.ioaLB q (c + 1)) ∧
      (∀ c : ℕ, ¬ P.IsOrigOptimal (q c).toOrig →
        (∀ q' ∈ P.modSCFeasible (ioaGridSeq S₀ q c) P.bigM0 P.bigM1,
          P.modSCObj q' ≤ P.modSCObj (q c) → q'.toOrig = (q c).toOrig) →
        P.ioaLB q c < P.ioaLB q (c + 1)) := by
  intro q
  have hseq : P.IsIOASequence S₀ q :=
    P.ioaConstructSeq_isIOASequence hφ hf hCompact hne hS₀
  exact ⟨hseq, P.theorem_3_lower_bound_monotone hφ hseq,
    fun c hnot huniq ↦ P.theorem_3_lower_bound_strict_of_unique_opt hφ hseq hnot huniq,
    fun c hnot huniq ↦ P.theorem_3_lower_bound_strict_of_unique_orig hφ hseq hnot huniq⟩

/-- Unconditional global convergence and finite-stopping theorem for Algorithm 1 (`IOAalgo`) on
continuous compact inverse S-shaped optimization problems. -/
theorem InverseSProblem.algorithm_1_unconditional_convergence
    [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hf : Continuous P.f) (hCompact : IsCompact P.origFeasible)
    (hne : P.origFeasible.Nonempty)
    {S₀ : ιJ → Finset ℝ} (hS₀ : P.CoversBounds S₀) :
    ∃ q rStar,
      P.IsIOASequence S₀ q ∧
      P.IsOrigOptimal rStar ∧
      (∀ c, P.ioaLB q c ≤ P.origObj rStar) ∧
      Monotone (P.ioaLB q) ∧
      (∀ c, ¬ P.IsOrigOptimal (q c).toOrig →
        (∀ q' ∈ P.modSCFeasible (ioaGridSeq S₀ q c) P.bigM0 P.bigM1,
          P.modSCObj q' ≤ P.modSCObj (q c) → q'.z = (q c).z) →
        P.ioaLB q c < P.ioaLB q (c + 1)) ∧
      (∀ c, (q (c + 1)).z = (q c).z →
        P.ioaLB q (c + 1) = P.ioaUB q (c + 1) ∧ P.IsOrigOptimal (q (c + 1)).toOrig) ∧
      Filter.Tendsto (P.ioaLB q) Filter.atTop (nhds (P.origObj rStar)) ∧
      Filter.Tendsto (P.ioaUB q) Filter.atTop (nhds (P.origObj rStar)) ∧
      Filter.Tendsto (fun c ↦ P.ioaUB q c - P.ioaLB q c) Filter.atTop (nhds 0) ∧
      ∀ ε > 0, ∃ c, P.ioaUB q c - P.ioaLB q c ≤ ε := by
  let q := P.ioaConstructSeq hφ hf hCompact hne S₀
  have hseq : P.IsIOASequence S₀ q :=
    P.ioaConstructSeq_isIOASequence hφ hf hCompact hne hS₀
  obtain ⟨rStar, hrStar⟩ := P.exists_isOrigOptimal hφ hf hCompact hne
  obtain ⟨hlb_lim, hub_lim⟩ := ioa_lb_ub_tendsto_of_isOrigOptimal P hφ hseq hrStar
  exact ⟨q, rStar, hseq, hrStar,
    fun c ↦ hseq.lb_le_origObj hφ c ((P.isOrigOptimal_iff _).mp hrStar).1,
    P.theorem_3_lower_bound_monotone hφ hseq,
    fun c hnot huniq ↦ P.theorem_3_lower_bound_strict_of_unique_opt hφ hseq hnot huniq,
    fun c hz ↦ P.theorem_2_optimal_of_same_z hφ hseq hz,
    hlb_lim, hub_lim, P.ioa_gap_tendsto_zero hφ hseq, P.ioa_terminates_eps hφ hseq⟩

/-- Unconditional global convergence and finite-stopping theorem for Algorithm 1 (`IOAalgo`) under
global convexity of `P.f` and `P.g m` and a uniform `(x, y)` bound. -/
theorem InverseSProblem.algorithm_1_unconditional_convergence_of_convex
    [Finite ιI] [Fintype ιJ] [Finite ιN]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hf : ConvexOn ℝ Set.univ P.f)
    (hg : ∀ m, ConvexOn ℝ Set.univ (P.g m))
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hBound : ∃ B : ℝ, ∀ p ∈ P.origFeasible,
      (∀ i j, |p.1 i j| ≤ B) ∧ (∀ n, |(p.2.1 n : ℝ)| ≤ B))
    (hne : P.origFeasible.Nonempty)
    {S₀ : ιJ → Finset ℝ} (hS₀ : P.CoversBounds S₀) :
    ∃ q rStar,
      P.IsIOASequence S₀ q ∧
      P.IsOrigOptimal rStar ∧
      (∀ c, P.ioaLB q c ≤ P.origObj rStar) ∧
      Monotone (P.ioaLB q) ∧
      (∀ c, ¬ P.IsOrigOptimal (q c).toOrig →
        (∀ q' ∈ P.modSCFeasible (ioaGridSeq S₀ q c) P.bigM0 P.bigM1,
          P.modSCObj q' ≤ P.modSCObj (q c) → q'.z = (q c).z) →
        P.ioaLB q c < P.ioaLB q (c + 1)) ∧
      (∀ c, (q (c + 1)).z = (q c).z →
        P.ioaLB q (c + 1) = P.ioaUB q (c + 1) ∧ P.IsOrigOptimal (q (c + 1)).toOrig) ∧
      Filter.Tendsto (P.ioaLB q) Filter.atTop (nhds (P.origObj rStar)) ∧
      Filter.Tendsto (P.ioaUB q) Filter.atTop (nhds (P.origObj rStar)) ∧
      Filter.Tendsto (fun c ↦ P.ioaUB q c - P.ioaLB q c) Filter.atTop (nhds 0) ∧
      ∀ ε > 0, ∃ c, P.ioaUB q c - P.ioaLB q c ≤ ε :=
  P.algorithm_1_unconditional_convergence hφ (convexOn_univ_continuous_prod2 hf)
    (P.isCompact_origFeasible_of_convex hg hBound) hne hS₀

/-- Compactness of the embedded feasible set of any `FacilityLocationProblem`. -/
theorem FacilityLocationProblem.isCompact_origFeasible
    [Fintype ιM] [Fintype ιN] (P : FacilityLocationProblem ιM ιN) :
    IsCompact P.toInverseSProblem.origFeasible := by
  refine P.toInverseSProblem.isCompact_origFeasible_of_convex (flp_g_convexOn P)
    ⟨1 + ∑ j : ιN, |P.K j|, fun p hp ↦ ?_⟩
  have hflp : origToFlp p ∈ P.flpFeasible := origToFlp_mem P hp
  have hflp' := P.mem_flpFeasible_iff.mp hflp
  rw [origToFlp_def] at hflp'
  refine ⟨fun i j ↦ ?_, fun s ↦ ?_⟩
  · have hz := (P.toInverseSProblem.mem_origFeasible_iff.mp hp).2 j
    have hx_nn : 0 ≤ p.1 i j := hflp'.2.2.2.2.2.2 i j
    have hflow : (∑ i' : ιM, p.1 i' j) ≤ p.2.2 j := hflp'.2.2.2.2.1 j
    have hx_le_sum : p.1 i j ≤ ∑ i' : ιM, p.1 i' j :=
      Finset.single_le_sum (f := fun i' ↦ p.1 i' j)
        (fun i' _ ↦ hflp'.2.2.2.2.2.2 i' j) (Finset.mem_univ i)
    have hKj_le : P.K j ≤ ∑ j' : ιN, |P.K j'| :=
      (le_abs_self (P.K j)).trans
        (Finset.single_le_sum (f := fun j' ↦ |P.K j'|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ j))
    have hz_le : p.2.2 j ≤ P.K j := FacilityLocationProblem.toInverseSProblem_K P j ▸ hz.2
    rw [abs_of_nonneg hx_nn]
    linarith
  · have hsum_nn : 0 ≤ ∑ j' : ιN, |P.K j'| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    cases s with
    | inl j =>
      rcases (Optimization.isBinary_iff _).mp (hflp'.2.2.2.2.2.1 j).1 with h0 | h1
      · dsimp only at h0
        rw [h0, abs_zero]
        linarith
      · dsimp only at h1
        rw [h1, abs_one]
        linarith
    | inr j =>
      rcases (Optimization.isBinary_iff _).mp (hflp'.2.2.2.2.2.1 j).2 with h0 | h1
      · dsimp only at h0
        rw [h0, abs_zero]
        linarith
      · dsimp only at h1
        rw [h1, abs_one]
        linarith

private lemma flp_isInverseSShaped
    [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) 0 (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j)) :
    ∀ j, IsInverseSShaped (P.toInverseSProblem.φ j) (P.toInverseSProblem.e j)
      (P.toInverseSProblem.z₀ j) (P.toInverseSProblem.K j)
      (P.toInverseSProblem.dMinus j) (P.toInverseSProblem.dPlus j) := fun j ↦ by
  simp only [FacilityLocationProblem.toInverseSProblem_φ,
    FacilityLocationProblem.toInverseSProblem_e, FacilityLocationProblem.toInverseSProblem_z₀,
    FacilityLocationProblem.toInverseSProblem_K, FacilityLocationProblem.toInverseSProblem_dMinus,
    FacilityLocationProblem.toInverseSProblem_dPlus]
  exact hφ j

/-- Compact-domain global minimizer attainment for any feasible `FacilityLocationProblem` with
inverse S-shaped facility production costs. -/
theorem FacilityLocationProblem.exists_isFLPOptimal
    [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) 0 (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hne : P.flpFeasible.Nonempty) :
    ∃ q, P.IsFLPOptimal q := by
  have hdom : ∀ j, 0 ≤ P.z₀ j ∧ P.z₀ j ≤ P.K j := fun j ↦ ⟨(hφ j).e_le_z₀, (hφ j).z₀_le_K⟩
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨pStar, hpStar⟩ := P.toInverseSProblem.exists_isOrigOptimal (flp_isInverseSShaped P hφ)
    (convexOn_univ_continuous_prod2 (flp_f_convexOn P)) P.isCompact_origFeasible
    ⟨flpToOrig q₀, flpToOrig_mem P hdom hq₀⟩
  have hpStar_mem := ((P.toInverseSProblem.isOrigOptimal_iff _).mp hpStar).1
  have hqStar : origToFlp pStar ∈ P.flpFeasible := origToFlp_mem P hpStar_mem
  refine ⟨origToFlp pStar, (flp_isFLPOptimal_iff P hdom hqStar).mpr ?_⟩
  rw [flpToOrig_origToFlp P hpStar_mem]
  exact hpStar

/-- Unconditional existence of an IOA sequence for any feasible `FacilityLocationProblem` with
inverse S-shaped facility production costs. -/
theorem FacilityLocationProblem.exists_isIOASequence
    [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) 0 (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hne : P.flpFeasible.Nonempty)
    {S₀ : ιN → Finset ℝ} (hS₀ : P.toInverseSProblem.CoversBounds S₀) :
    ∃ q : ℕ → ModSCPoint ιM ιN (ιN ⊕ ιN), P.toInverseSProblem.IsIOASequence S₀ q := by
  have hdom : ∀ j, 0 ≤ P.z₀ j ∧ P.z₀ j ≤ P.K j := fun j ↦ ⟨(hφ j).e_le_z₀, (hφ j).z₀_le_K⟩
  obtain ⟨q₀, hq₀⟩ := hne
  exact P.toInverseSProblem.exists_isIOASequence (flp_isInverseSShaped P hφ)
    (convexOn_univ_continuous_prod2 (flp_f_convexOn P)) P.isCompact_origFeasible
    ⟨flpToOrig q₀, flpToOrig_mem P hdom hq₀⟩ hS₀

/-- Unconditional global convergence and finite-stopping theorem for Algorithm 1 (`IOAalgo`) on
any feasible `FacilityLocationProblem` with inverse S-shaped facility production costs. -/
theorem FacilityLocationProblem.algorithm_1_unconditional_convergence
    [Fintype ιM] [Fintype ιN]
    (P : FacilityLocationProblem ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) 0 (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hne : P.flpFeasible.Nonempty)
    {S₀ : ιN → Finset ℝ} (hS₀ : P.toInverseSProblem.CoversBounds S₀) :
    ∃ (q : ℕ → ModSCPoint ιM ιN (ιN ⊕ ιN)) (qStar : FLPPoint ιM ιN),
      P.toInverseSProblem.IsIOASequence S₀ q ∧
      P.IsFLPOptimal qStar ∧
      (∀ c, P.toInverseSProblem.ioaLB q c ≤ P.flpObj qStar) ∧
      Monotone (P.toInverseSProblem.ioaLB q) ∧
      (∀ c, ¬ P.IsFLPOptimal (origToFlp (q c).toOrig) →
        (∀ q' ∈ P.toInverseSProblem.modSCFeasible (ioaGridSeq S₀ q c)
            P.toInverseSProblem.bigM0 P.toInverseSProblem.bigM1,
          P.toInverseSProblem.modSCObj q' ≤ P.toInverseSProblem.modSCObj (q c) →
          q'.z = (q c).z) →
        P.toInverseSProblem.ioaLB q c < P.toInverseSProblem.ioaLB q (c + 1)) ∧
      (∀ c, (q (c + 1)).z = (q c).z →
        P.toInverseSProblem.ioaLB q (c + 1) = P.toInverseSProblem.ioaUB q (c + 1) ∧
        P.IsFLPOptimal (origToFlp (q (c + 1)).toOrig)) ∧
      Filter.Tendsto (P.toInverseSProblem.ioaLB q) Filter.atTop (nhds (P.flpObj qStar)) ∧
      Filter.Tendsto (P.toInverseSProblem.ioaUB q) Filter.atTop (nhds (P.flpObj qStar)) ∧
      Filter.Tendsto (fun c ↦ P.toInverseSProblem.ioaUB q c - P.toInverseSProblem.ioaLB q c)
        Filter.atTop (nhds 0) ∧
      ∀ ε > 0, ∃ c, P.toInverseSProblem.ioaUB q c - P.toInverseSProblem.ioaLB q c ≤ ε := by
  have hdom : ∀ j, 0 ≤ P.z₀ j ∧ P.z₀ j ≤ P.K j := fun j ↦ ⟨(hφ j).e_le_z₀, (hφ j).z₀_le_K⟩
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨q, rStar, hseq, hrStar, hlb_le, hmono, hstrict, hsame, hlb_lim, hub_lim, hgap_lim,
    heps⟩ := P.toInverseSProblem.algorithm_1_unconditional_convergence (flp_isInverseSShaped P hφ)
      (convexOn_univ_continuous_prod2 (flp_f_convexOn P)) P.isCompact_origFeasible
      ⟨flpToOrig q₀, flpToOrig_mem P hdom hq₀⟩ hS₀
  let qStar := origToFlp rStar
  have hrStar_mem := ((P.toInverseSProblem.isOrigOptimal_iff _).mp hrStar).1
  have hqStar_mem : qStar ∈ P.flpFeasible := origToFlp_mem P hrStar_mem
  have hrt_star : flpToOrig qStar = rStar := flpToOrig_origToFlp P hrStar_mem
  have hqStar_opt : P.IsFLPOptimal qStar := by
    rw [flp_isFLPOptimal_iff P hdom hqStar_mem, hrt_star]
    exact hrStar
  have hobj_star : P.flpObj qStar = P.toInverseSProblem.origObj rStar := by
    rw [← origObj_flpToOrig P hqStar_mem, hrt_star]
  have hflp_opt_iff : ∀ c,
      P.IsFLPOptimal (origToFlp (q c).toOrig) ↔ P.toInverseSProblem.IsOrigOptimal (q c).toOrig :=
    fun c ↦ by
      have hc_orig := P.toInverseSProblem.toOrig_mem_origFeasible_of_modSC
        ((P.toInverseSProblem.isModSCOptimal_iff _ _ _ _).mp
          (((P.toInverseSProblem.isIOASequence_iff _ _).mp hseq).2 c)).1
      have hc_flp := origToFlp_mem P hc_orig
      rw [flp_isFLPOptimal_iff P hdom hc_flp, flpToOrig_origToFlp P hc_orig]
  refine ⟨q, qStar, hseq, hqStar_opt, fun c ↦ hobj_star ▸ hlb_le c, hmono,
    fun c hnot huniq ↦ hstrict c ((hflp_opt_iff c).not.mp hnot) huniq,
    fun c hz ↦ ⟨(hsame c hz).1, (hflp_opt_iff (c + 1)).mpr (hsame c hz).2⟩,
    hobj_star ▸ hlb_lim, hobj_star ▸ hub_lim, hgap_lim, heps⟩

end UnconditionalTheorems

end Papers.arxiv_2307_13781

end
