module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matti Richter, "Positive Harmonic Functions
   on Graphs with Nilpotent Group Actions", arXiv:2305.01354, https://arxiv.org/abs/2305.01354.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Nilpotent
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
public import «Papers».arxiv_2305_01354.Eigenfunctions
public import «Papers».arxiv_2305_01354.LatticeReduction
public import «Papers».arxiv_2305_01354.PerronParam

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Heisenberg Intended-Domain Witness and Errata Counterexamples

This module provides a joint non-degenerate non-abelian nilpotent non-Cayley witness and five
errata counterexamples for Matti Richter, *Positive Harmonic Functions on Graphs with Nilpotent
Group Actions*, `arXiv:2305.01354v1`, under standard Lean axioms.

## Main declarations

* `heisenbergTwoLayerGraph`, `isNilpotent_heisenbergInt`, `heisenbergInt_not_commutative`,
  `heisenbergTwoLayer_isCocompactAction`, `heisenbergTwoLayer_not_isPretransitive`,
  `heisenbergTwoLayer_joint_theorems`: joint non-abelian nilpotent non-Cayley witness on
  `TauCeti.HeisenbergGroup ℤ × Bool`.
* `schrodingerDom_typo_counterexample`: `Dom(H_{b, c})` `|f(x)|` typo (`main.tex` line 138).
* `hgInv_nonzero_diag_counterexample`: `Lemma HGinv` converse failure with nonzero non-invariant
  diagonal `b x x` (`main.tex` lines 165–190).
* `factorsDef_nonfree_sum_counterexample`: `Definition factorsDef` divergence of
  `∑' r, b u (r • v)` under infinite stabilizers (`main.tex` line 411).
* `intCycleGraph`, `intLatticeAction`, `intCycle_lambdaZero_zero`, `intCycle_lambdaZero_neg_one`:
  `Theorem thm3` `λ₀ > 0` failure on `ℤ` at `c = 0` (`λ₀ = 0`) and `c = -1` (`λ₀ = -1 < 0`)
  (`main.tex` line 630).
* `intCycle_oscillating_four_harmonic`: Remark 3.8 oscillating sign-changing `4`-harmonic function
  `(-1) ^ n` on `ℤ` with `c = 0` for `λ = 4 > λ₀ = 0` (`main.tex` lines 807–808).

## Source correspondence

* Part 1 (`thm1`, `CorChoq`, `MKisexK`, `lemZd`, Corollary 3.2):
  `heisenbergTwoLayerGraph`, `heisenbergTwoLayer_joint_theorems`.
* Erratum 1 (`main.tex` line 138): `schrodingerDom_typo_counterexample`.
* Erratum 2 (`main.tex` lines 165–190): `hgInv_nonzero_diag_counterexample`.
* Erratum 3 (`main.tex` line 411): `factorsDef_nonfree_sum_counterexample`.
* Erratum 4 (`main.tex` line 630): `intCycle_lambdaZero_zero`, `intCycle_lambdaZero_neg_one`.
* Erratum 5 (`main.tex` lines 807–808): `intCycle_oscillating_four_harmonic`.
-/

public section

namespace Papers.arxiv_2305_01354

open Function MeasureTheory Set
open scoped Topology commutatorElement

/-! ### Part 1: Joint Intended-Domain Witness on `TauCeti.HeisenbergGroup ℤ × Bool` -/

section HeisenbergWitness

/-- Vertex space `HeisenbergGroup ℤ × Bool` for a non-abelian nilpotent non-Cayley two-layer
graph. -/
abbrev HeisenbergVertex : Type := TauCeti.HeisenbergGroup ℤ × Bool

/-- Left-multiplication action of `TauCeti.HeisenbergGroup ℤ` on the first coordinate of
`HeisenbergGroup ℤ × Bool`, fixing the `Bool` layer tag. -/
scoped instance instMulActionHeisenbergVertex :
    MulAction (TauCeti.HeisenbergGroup ℤ) HeisenbergVertex where
  smul g p := (g * p.1, p.2)
  one_smul p := Prod.ext (one_mul p.1) rfl
  mul_smul g₁ g₂ p := Prod.ext (mul_assoc g₁ g₂ p.1) rfl

@[simp]
theorem heisenbergVertex_smul (g : TauCeti.HeisenbergGroup ℤ) (p : HeisenbergVertex) :
    g • p = (g * p.1, p.2) := rfl

/-- The integer Heisenberg group `TauCeti.HeisenbergGroup ℤ` is nilpotent (class `2`). -/
theorem isNilpotent_heisenbergInt : Group.IsNilpotent (TauCeti.HeisenbergGroup ℤ) := by
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  refine ⟨2, Subgroup.lowerCentralSeries_succ_eq_bot (H := ⊤) ?_⟩
  rw [Subgroup.top_lowerCentralSeries_one, TauCeti.HeisenbergGroup.commutator_eq_zAxis]
  exact TauCeti.HeisenbergGroup.zAxis_le_center

/-- The integer Heisenberg group is genuinely non-abelian: `[⟨1,0,0⟩, ⟨0,1,0⟩] = ⟨0,0,1⟩ ≠ 1`. -/
theorem heisenbergInt_not_commutative :
    ¬ Std.Commutative (HMul.hMul :
      TauCeti.HeisenbergGroup ℤ → TauCeti.HeisenbergGroup ℤ → TauCeti.HeisenbergGroup ℤ) := by
  intro hcomm
  have hmul := hcomm.comm (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ) ⟨0, 1, 0⟩
  have hne : (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ) * ⟨0, 1, 0⟩ ≠
      (⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup ℤ) * ⟨1, 0, 0⟩ := by
    intro heq
    have hz := congrArg TauCeti.HeisenbergGroup.z heq
    norm_num [TauCeti.HeisenbergGroup.mul_z] at hz
  exact hne hmul

private def heisGenX : TauCeti.HeisenbergGroup ℤ := ⟨1, 0, 0⟩
private def heisGenY : TauCeti.HeisenbergGroup ℤ := ⟨0, 1, 0⟩
private def heisGenZ : TauCeti.HeisenbergGroup ℤ := ⟨0, 0, 1⟩

private def heisStepList : List (TauCeti.HeisenbergGroup ℤ) :=
  [heisGenX, heisGenX⁻¹, heisGenY, heisGenY⁻¹, heisGenZ, heisGenZ⁻¹]

private noncomputable def heisOutFinset (p : HeisenbergVertex) : Finset HeisenbergVertex := by
  classical
  exact
    match p.2 with
    | false => insert (p.1, true) (heisStepList.toFinset.image fun a ↦ (p.1 * a, false))
    | true => {(p.1, false)}

private noncomputable def heisenbergWeight (p q : HeisenbergVertex) : ℝ := by
  classical
  exact
    match p.2 with
    | false => (if q = (p.1, true) then 2 else 0) +
        (if q.2 = false ∧ ∃ a ∈ heisStepList, q.1 = p.1 * a then 1 else 0)
    | true => if q = (p.1, false) then 1 else 0

private lemma heisenbergWeight_nonneg (p q : HeisenbergVertex) : 0 ≤ heisenbergWeight p q := by
  classical
  rcases p with ⟨h, _ | _⟩ <;> simp only [heisenbergWeight] <;> split_ifs <;> norm_num

private lemma heisenbergWeight_zero_of_not_mem {p q : HeisenbergVertex}
    (hq : q ∉ heisOutFinset p) : heisenbergWeight p q = 0 := by
  classical
  rcases p with ⟨h, _ | _⟩
  · simp only [heisOutFinset, Finset.mem_insert, Finset.mem_image, List.mem_toFinset, not_or,
      not_exists, not_and] at hq
    simp only [heisenbergWeight]
    rw [ite_eq_right hq.1, zero_add, ite_eq_right]
    rintro ⟨hq2, a, ha, hqa⟩
    exact hq.2 a ha (Prod.ext hqa.symm hq2.symm)
  · simp only [heisOutFinset, Finset.mem_singleton] at hq
    simp only [heisenbergWeight]
    exact ite_eq_right hq

private lemma heisenbergWeight_smul (g : TauCeti.HeisenbergGroup ℤ) (p q : HeisenbergVertex) :
    heisenbergWeight (g • p) (g • q) = heisenbergWeight p q := by
  classical
  rcases p with ⟨h, _ | _⟩ <;> rcases q with ⟨k, b⟩
  · simp only [heisenbergWeight, heisenbergVertex_smul, Prod.mk.injEq]
    have h1 : (g * k = g * h ∧ b = true) ↔ (k = h ∧ b = true) := by simp
    have h2 : (b = false ∧ ∃ a ∈ heisStepList, g * k = g * h * a) ↔
        (b = false ∧ ∃ a ∈ heisStepList, k = h * a) := by simp [mul_assoc]
    rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  · simp only [heisenbergWeight, heisenbergVertex_smul, Prod.mk.injEq]
    have h1 : (g * k = g * h ∧ b = false) ↔ (k = h ∧ b = false) := by simp
    rw [if_congr h1 rfl rfl]

/-- Locally finite connected `HeisenbergGroup ℤ`-invariant asymmetric two-layer graph on
`HeisenbergGroup ℤ × Bool` with zero potential (`c = 0`). On the `false` layer it carries
right-Cayley edges of weight `1` for `{x^{±1}, y^{±1}, z^{±1}}` plus an interlayer edge of weight
`2` to `(h, true)`, while `(h, true)` has a single return edge of weight `1` to `(h, false)`. -/
noncomputable def heisenbergTwoLayerGraph : WeightedDigraph HeisenbergVertex where
  b := heisenbergWeight
  c _ := 0
  b_nonneg := heisenbergWeight_nonneg
  b_summable p := summable_of_ne_finset_zero (s := heisOutFinset p) fun _ hq ↦
    heisenbergWeight_zero_of_not_mem hq

theorem heisenbergTwoLayerGraph_isLocallyFinite : heisenbergTwoLayerGraph.IsLocallyFinite := by
  rw [heisenbergTwoLayerGraph.isLocallyFinite_def]
  intro p
  refine (heisOutFinset p).finite_toSet.subset fun q hq ↦ ?_
  by_contra hnot
  exact (heisenbergWeight_zero_of_not_mem hnot).not_gt hq

theorem heisenbergTwoLayerGraph_isGraphInvariant :
    heisenbergTwoLayerGraph.IsGraphInvariant (⊤ : Subgroup (TauCeti.HeisenbergGroup ℤ)) := by
  rw [heisenbergTwoLayerGraph.isGraphInvariant_def]
  exact fun g _ p q ↦ ⟨heisenbergWeight_smul g p q, rfl⟩

theorem heisenbergTwoLayerGraph_isOpInvariant :
    heisenbergTwoLayerGraph.IsOpInvariant (⊤ : Subgroup (TauCeti.HeisenbergGroup ℤ)) :=
  heisenbergTwoLayerGraph.isOpInvariant_of_isGraphInvariant
    heisenbergTwoLayerGraph_isGraphInvariant

private lemma heisenberg_step_pos {h a : TauCeti.HeisenbergGroup ℤ} (ha : a ∈ heisStepList) :
    0 < heisenbergTwoLayerGraph.b (h, false) (h * a, false) := by
  classical
  change 0 < heisenbergWeight (h, false) (h * a, false)
  simp only [heisenbergWeight, Prod.mk.injEq, Bool.false_eq_true, and_false, ite_false, zero_add]
  have hcond : True ∧ ∃ a₁ ∈ heisStepList, h * a = h * a₁ := ⟨trivial, a, ha, rfl⟩
  rw [ite_eq_left hcond]
  exact zero_lt_one

private lemma heisenberg_flip_up (h : TauCeti.HeisenbergGroup ℤ) :
    0 < heisenbergTwoLayerGraph.b (h, false) (h, true) := by
  classical
  change 0 < heisenbergWeight (h, false) (h, true)
  simp only [heisenbergWeight, ite_true, Bool.true_eq_false, false_and, ite_false, add_zero]
  norm_num

private lemma heisenberg_flip_down (h : TauCeti.HeisenbergGroup ℤ) :
    0 < heisenbergTwoLayerGraph.b (h, true) (h, false) := by
  classical
  change 0 < heisenbergWeight (h, true) (h, false)
  simp [heisenbergWeight]

private lemma heisenberg_path_step_zpow (h a : TauCeti.HeisenbergGroup ℤ)
    (ha : a ∈ heisStepList) (ha_inv : a⁻¹ ∈ heisStepList) (k : ℤ) :
    Relation.ReflTransGen (fun u v ↦ 0 < heisenbergTwoLayerGraph.b u v)
      (h, false) (h * a ^ k, false) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · induction m generalizing h with
    | zero => simp [Relation.ReflTransGen.refl]
    | succ m ih =>
      have hm := ih (h * a)
      have heq : (h * a) * a ^ (m : ℤ) = h * a ^ ((m + 1 : ℕ) : ℤ) := by
        rw [mul_assoc, ← zpow_one_add, Nat.cast_add, Nat.cast_one, add_comm]
      rw [heq] at hm
      exact Relation.ReflTransGen.head (heisenberg_step_pos ha) hm
  · induction m generalizing h with
    | zero => simp [Relation.ReflTransGen.refl]
    | succ m ih =>
      have hm := ih (h * a⁻¹)
      have heq : (h * a⁻¹) * a ^ (-(m : ℤ)) = h * a ^ (-((m + 1 : ℕ) : ℤ)) := by
        have h1 : (h * a⁻¹) * a ^ (-(m : ℤ)) = h * (a ^ (-1 : ℤ) * a ^ (-(m : ℤ))) := by
          rw [zpow_neg_one, mul_assoc]
        rw [h1, ← zpow_add]
        congr 2
        omega
      rw [heq] at hm
      exact Relation.ReflTransGen.head (heisenberg_step_pos ha_inv) hm

private lemma heisenberg_eq_gen_prod (g : TauCeti.HeisenbergGroup ℤ) :
    g = heisGenX ^ g.x * heisGenY ^ g.y * heisGenZ ^ (g.z - g.x * g.y) := by
  have pow_x (k : ℤ) : heisGenX ^ k = ⟨k, 0, 0⟩ := by
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · rw [zpow_natCast, TauCeti.HeisenbergGroup.pow_eq]; ext <;> simp [heisGenX]
    · rw [zpow_neg, zpow_natCast, TauCeti.HeisenbergGroup.pow_eq]; ext <;> simp [heisGenX]
  have pow_y (k : ℤ) : heisGenY ^ k = ⟨0, k, 0⟩ := by
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · rw [zpow_natCast, TauCeti.HeisenbergGroup.pow_eq]; ext <;> simp [heisGenY]
    · rw [zpow_neg, zpow_natCast, TauCeti.HeisenbergGroup.pow_eq]; ext <;> simp [heisGenY]
  have pow_z (k : ℤ) : heisGenZ ^ k = ⟨0, 0, k⟩ := by
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · rw [zpow_natCast, TauCeti.HeisenbergGroup.pow_eq]; ext <;> simp [heisGenZ]
    · rw [zpow_neg, zpow_natCast, TauCeti.HeisenbergGroup.pow_eq]; ext <;> simp [heisGenZ]
  rw [pow_x, pow_y, pow_z]
  ext <;> simp

theorem heisenbergTwoLayerGraph_isConnected : heisenbergTwoLayerGraph.IsConnected := by
  have hfalse : ∀ h₁ h₂ : TauCeti.HeisenbergGroup ℤ,
      Relation.ReflTransGen (fun u v ↦ 0 < heisenbergTwoLayerGraph.b u v)
        (h₁, false) (h₂, false) := by
    intro h₁ h₂
    let d := h₁⁻¹ * h₂
    have p1 := heisenberg_path_step_zpow h₁ heisGenX (by simp [heisStepList])
      (by simp [heisStepList]) d.x
    have p2 := heisenberg_path_step_zpow (h₁ * heisGenX ^ d.x) heisGenY
      (by simp [heisStepList]) (by simp [heisStepList]) d.y
    have p3 := heisenberg_path_step_zpow
      (h₁ * heisGenX ^ d.x * heisGenY ^ d.y) heisGenZ (by simp [heisStepList])
      (by simp [heisStepList]) (d.z - d.x * d.y)
    have hprod : h₁ * heisGenX ^ d.x * heisGenY ^ d.y * heisGenZ ^ (d.z - d.x * d.y) = h₂ := by
      rw [mul_assoc h₁, mul_assoc h₁, ← heisenberg_eq_gen_prod d]
      simp [d]
    rw [hprod] at p3
    exact (p1.trans p2).trans p3
  rw [heisenbergTwoLayerGraph.isConnected_def]
  intro p q
  have p_to_false : Relation.ReflTransGen (fun u v ↦ 0 < heisenbergTwoLayerGraph.b u v)
      p (p.1, false) := by
    rcases p with ⟨h, _ | _⟩
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (heisenberg_flip_down h)
  have false_to_q : Relation.ReflTransGen (fun u v ↦ 0 < heisenbergTwoLayerGraph.b u v)
      (q.1, false) q := by
    rcases q with ⟨h, _ | _⟩
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (heisenberg_flip_up h)
  exact (p_to_false.trans (hfalse p.1 q.1)).trans false_to_q

theorem heisenbergTwoLayer_isCocompactAction :
    IsCocompactAction (TauCeti.HeisenbergGroup ℤ) HeisenbergVertex := by
  rw [isCocompactAction_def]
  refine ⟨{(1, false), (1, true)}, Set.toFinite _, fun p ↦ ?_⟩
  rcases hp : p.2 with _ | _
  · refine ⟨p.1, (1, false), by simp, Prod.ext (by simp [heisenbergVertex_smul]) hp.symm⟩
  · refine ⟨p.1, (1, true), by simp, Prod.ext (by simp [heisenbergVertex_smul]) hp.symm⟩

theorem heisenbergTwoLayer_not_isPretransitive :
    ¬ MulAction.IsPretransitive (TauCeti.HeisenbergGroup ℤ) HeisenbergVertex := by
  intro htr
  let a : HeisenbergVertex := (1, false)
  let b : HeisenbergVertex := (1, true)
  obtain ⟨g, hg⟩ := htr.exists_smul_eq a b
  have hbool : false = true := congrArg Prod.snd hg
  cases hbool

/-- Joint instantiation of `margulis_group_action`, `choquet_posHarmonic_representation`,
`multNormPosHarmonicClosure_eq_extremePoints`, `liouville_of_potential_zero`,
`exists_normal_subgroup_quotient_zpow`, and `multiplicative_eigenfunction_structure` on
`heisenbergTwoLayerGraph`. -/
theorem heisenbergTwoLayer_joint_theorems :
    let x₀ : HeisenbergVertex := (1, false)
    let f₁ : HeisenbergVertex → ℝ := fun _ ↦ 1
    ((∀ f ∈ heisenbergTwoLayerGraph.normPosHarmonicClosure x₀,
        IsSubgroupInvariant (commutator (TauCeti.HeisenbergGroup ℤ)) f) ∧
      ∀ k ∈ (heisenbergTwoLayerGraph.normPosHarmonicClosure x₀).extremePoints ℝ,
        k ∈ heisenbergTwoLayerGraph.harmonicSet →
          ∃ γ : TauCeti.HeisenbergGroup ℤ →* ℝ, IsMultiplicative k γ) ∧
    (∃ μ : Measure (heisenbergTwoLayerGraph.normPosHarmonicClosure x₀),
      IsProbabilityMeasure μ ∧
      μ {k : heisenbergTwoLayerGraph.normPosHarmonicClosure x₀ |
        k.1 ∈ (heisenbergTwoLayerGraph.normPosHarmonicClosure x₀).extremePoints ℝ ∧
        k.1 ∈ heisenbergTwoLayerGraph.harmonicSet ∧
        ∃ γ : TauCeti.HeisenbergGroup ℤ →* ℝ, IsMultiplicative k.1 γ} = 1 ∧
      ∀ x : HeisenbergVertex,
        Integrable (fun k : heisenbergTwoLayerGraph.normPosHarmonicClosure x₀ ↦ k.1 x) μ ∧
          f₁ x = f₁ x₀ * ∫ k, k.1 x ∂μ) ∧
    (heisenbergTwoLayerGraph.multNormPosHarmonicClosure (TauCeti.HeisenbergGroup ℤ) x₀ =
      (heisenbergTwoLayerGraph.normPosHarmonicClosure x₀).extremePoints ℝ) ∧
    (∀ f ∈ heisenbergTwoLayerGraph.harmonicSet,
      (∃ M : ℝ, ∀ x : HeisenbergVertex, |f x| ≤ M) →
      ∀ x : HeisenbergVertex, f x = f x₀) ∧
    (∃ (R : Subgroup (TauCeti.HeisenbergGroup ℤ)) (_ : R.Normal) (d : ℕ),
      (∀ f ∈ heisenbergTwoLayerGraph.posHarmonicSetUnion Set.univ, IsSubgroupInvariant R f) ∧
      (∀ x : HeisenbergVertex, MulAction.stabilizer (TauCeti.HeisenbergGroup ℤ) x ≤ R) ∧
      Nonempty ((TauCeti.HeisenbergGroup ℤ ⧸ R) ≃* Multiplicative (Fin d → ℤ))) ∧
    (∃ (l₀ : ℝ) (d : ℕ),
      (∀ l > l₀,
        heisenbergTwoLayerGraph.multNormPosHarmonicClosureLambda
          (TauCeti.HeisenbergGroup ℤ) x₀ l = ∅) ∧
      (∃! f : HeisenbergVertex → ℝ,
        f ∈ heisenbergTwoLayerGraph.multNormPosHarmonicClosureLambda
          (TauCeti.HeisenbergGroup ℤ) x₀ l₀) ∧
      (∀ l < l₀,
        (d = 0 → heisenbergTwoLayerGraph.multNormPosHarmonicClosureLambda
          (TauCeti.HeisenbergGroup ℤ) x₀ l = ∅) ∧
        (1 ≤ d → Nonempty ((heisenbergTwoLayerGraph.multNormPosHarmonicClosureLambda
          (TauCeti.HeisenbergGroup ℤ) x₀ l) ≃ₜ
            Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))) ∧
      (∀ l < l₀,
        Nonempty ((heisenbergTwoLayerGraph.multNormPosHarmonicClosureUnion
          (TauCeti.HeisenbergGroup ℤ) x₀ (Set.Ioc l l₀)) ≃ₜ
            Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ∧
      Nonempty ((heisenbergTwoLayerGraph.multNormPosHarmonicClosureUnion
        (TauCeti.HeisenbergGroup ℤ) x₀ (Set.Iic l₀)) ≃ₜ
          Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
  have : Countable (TauCeti.HeisenbergGroup ℤ) :=
    TauCeti.HeisenbergGroup.equivProd.countable_iff.mpr inferInstance
  have : Countable HeisenbergVertex := inferInstance
  have : Group.IsNilpotent (TauCeti.HeisenbergGroup ℤ) := isNilpotent_heisenbergInt
  have hLF := heisenbergTwoLayerGraph_isLocallyFinite
  have hconn := heisenbergTwoLayerGraph_isConnected
  have hcoc := heisenbergTwoLayer_isCocompactAction
  have hOp := heisenbergTwoLayerGraph_isOpInvariant
  intro x₀ f₁
  have hf₁_harm : f₁ ∈ heisenbergTwoLayerGraph.harmonicSet := by
    rw [heisenbergTwoLayerGraph.mem_harmonicSet_iff]
    refine ⟨heisenbergTwoLayerGraph.const_mem_schrodingerDom 1, fun x ↦ ?_⟩
    change heisenbergTwoLayerGraph.schrodingerOp (fun _ ↦ 1) x = 0
    rw [heisenbergTwoLayerGraph.schrodingerOp_const]
    simp [heisenbergTwoLayerGraph]
  have hf₁_pos : f₁ ∈ heisenbergTwoLayerGraph.posHarmonicSet :=
    (heisenbergTwoLayerGraph.mem_posHarmonicSet_iff).mpr
      ⟨hf₁_harm, fun _ ↦ zero_le_one, ⟨x₀, zero_lt_one⟩⟩
  obtain ⟨μ, hμ_prob, hμ_supp, _, hbary⟩ :=
    heisenbergTwoLayerGraph.choquet_posHarmonic_representation hconn hcoc hOp x₀ hf₁_pos
  refine ⟨heisenbergTwoLayerGraph.margulis_group_action hconn hcoc hOp x₀,
    ⟨μ, hμ_prob, hμ_supp, hbary⟩,
    heisenbergTwoLayerGraph.multNormPosHarmonicClosure_eq_extremePoints hLF hconn hcoc hOp x₀,
    fun f hf hbdd x ↦ heisenbergTwoLayerGraph.liouville_of_potential_zero
      hLF hconn hcoc hOp (fun _ ↦ rfl) hf hbdd x₀ x,
    heisenbergTwoLayerGraph.exists_normal_subgroup_quotient_zpow hLF hconn hcoc hOp x₀,
    heisenbergTwoLayerGraph.multiplicative_eigenfunction_structure hLF hconn hcoc hOp x₀⟩

end HeisenbergWitness

/-! ### Part 2: Five Errata Counterexamples (`arXiv:2305.01354v1`) -/

section ErrataCounterexamples

/-- **Erratum 1 (`main.tex` line 138)**: the display formula for `Dom(H_{b, c})` writes `|f(x)|`
instead of `|f(y)|`. On `ℕ` with `b 0 n = (1/2)^(n+1)` and `f n = 2^(n+1)`, `∑' y, b x y * |f x|`
converges at every `x : ℕ`, yet `f ∉ W.schrodingerDom` because `b 0 n * |f n| = 1` fails to be
summable. -/
theorem schrodingerDom_typo_counterexample :
    ∃ (W : WeightedDigraph ℕ) (f : ℕ → ℝ),
      (∀ x, Summable (fun y ↦ W.b x y * |f x|)) ∧ f ∉ W.schrodingerDom := by
  let W : WeightedDigraph ℕ :=
    { b := fun x y ↦ if x = 0 then (1 / 2 : ℝ) ^ (y + 1) else 0
      c := fun _ ↦ 0
      b_nonneg := fun x y ↦ by split_ifs <;> positivity
      b_summable := fun x ↦ by
        by_cases hx : x = 0
        · subst hx
          have hs : Summable (fun y : ℕ ↦ (1 / 2 : ℝ) ^ (y + 1)) :=
            (summable_geometric_two.mul_left (1 / 2)).congr fun y ↦ by simp [pow_succ']
          simpa using hs
        · simp [hx] }
  let f : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (n + 1)
  refine ⟨W, f, fun x ↦ (W.b_summable x).mul_right |f x|, fun hdom ↦ ?_⟩
  have hs0 : Summable (fun y : ℕ ↦ W.b 0 y * |f y|) := (W.mem_schrodingerDom_iff.mp hdom) 0
  have hconst : (fun y : ℕ ↦ W.b 0 y * |f y|) = fun _ ↦ (1 : ℝ) := by
    ext y
    change (if (0 : ℕ) = 0 then (1 / 2 : ℝ) ^ (y + 1) else 0) * |(2 : ℝ) ^ (y + 1)| = 1
    rw [ite_eq_left rfl, abs_of_pos (by positivity), ← mul_pow]; norm_num
  rw [hconst] at hs0
  have hfin : Finite ℕ := Finite.of_summable_const zero_lt_one hs0
  exact not_finite ℕ

/-- **Erratum 2 (`main.tex` lines 165–190, `Lemma HGinv`)**: when nonzero diagonal weights `b x x`
are permitted, `H_{b, c}` can be `G`-invariant while `(b, c)` fails `G`-invariance and vertex
degrees fail `G`-invariance (`deg (swap • false) ≠ deg false`). -/
theorem hgInv_nonzero_diag_counterexample :
    ∃ (W : WeightedDigraph Bool),
      W.IsOpInvariant (⊤ : Subgroup (Equiv.Perm Bool)) ∧
      ¬ W.IsGraphInvariant (⊤ : Subgroup (Equiv.Perm Bool)) ∧
      W.deg (Equiv.swap false true • false) ≠ W.deg false := by
  let W : WeightedDigraph Bool :=
    { b := fun x y ↦ if x = y then (if x then 1 else 0) else 1
      c := fun _ ↦ 0
      b_nonneg := fun x y ↦ by split_ifs <;> norm_num
      b_summable := fun x ↦ summable_of_ne_finset_zero (s := Finset.univ) fun y hy ↦
        (hy (Finset.mem_univ y)).elim }
  refine ⟨W, ?_, ?_, ?_⟩
  · rw [W.isOpInvariant_offDiag_iff, W.offDiag.isGraphInvariant_def]
    intro g _ x y
    refine ⟨?_, by simp [W]⟩
    by_cases hxy : x = y
    · subst hxy; simp
    · have hgxy : g • x ≠ g • y := fun h ↦ hxy (MulAction.injective g h)
      rw [W.offDiag_b_of_ne hgxy, W.offDiag_b_of_ne hxy]
      simp [W, hxy]
  · intro hinv
    have hdiag := ((W.isGraphInvariant_def ⊤).mp hinv (Equiv.swap false true)
      (Subgroup.mem_top _) false false).1
    have hlhs : Equiv.swap false true • false = true := Equiv.swap_apply_left false true
    change W.b (Equiv.swap false true • false) (Equiv.swap false true • false) = W.b false false
      at hdiag
    rw [hlhs] at hdiag
    norm_num [W] at hdiag
  · have hlhs : Equiv.swap false true • false = true := Equiv.swap_apply_left false true
    rw [hlhs, W.deg_def, W.deg_def, tsum_fintype, tsum_fintype, Fintype.sum_bool,
      Fintype.sum_bool]
    norm_num [W]

/-- **Erratum 3 (`main.tex` line 411, `Definition factorsDef`)**: when `R` does not act freely,
the `R`-indexed sum `∑' r : R, W.b x ((r : G) • y)` can diverge while `W` is `G`-invariant and
`W.factoredDigraph` (defined via orbit-fiber sums) remains valid and preserves vertex degrees. -/
theorem factorsDef_nonfree_sum_counterexample :
    let G := Multiplicative ℤ
    let _ : MulAction G Unit :=
      { smul := fun _ _ ↦ ()
        one_smul := fun _ ↦ rfl
        mul_smul := fun _ _ _ ↦ rfl }
    ∃ (W : WeightedDigraph Unit) (hW : W.IsGraphInvariant (⊤ : Subgroup G)),
      (W.factoredDigraph (⊤ : Subgroup G) hW).deg
        (Quotient.mk (MulAction.orbitRel (⊤ : Subgroup G) Unit) ()) = 1 ∧
      ¬ Summable (fun r : (⊤ : Subgroup G) ↦ W.b () ((r : G) • ())) := by
  let G := Multiplicative ℤ
  let _ : MulAction G Unit :=
    { smul := fun _ _ ↦ ()
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  let W : WeightedDigraph Unit :=
    { b := fun _ _ ↦ 1
      c := fun _ ↦ 0
      b_nonneg := fun _ _ ↦ zero_le_one
      b_summable := fun _ ↦ summable_of_ne_finset_zero (s := Finset.univ) fun y hy ↦
        (hy (Finset.mem_univ y)).elim }
  have hW : W.IsGraphInvariant (⊤ : Subgroup G) := by
    rw [W.isGraphInvariant_def]
    exact fun _ _ _ _ ↦ ⟨rfl, rfl⟩
  refine ⟨W, hW, ?_, ?_⟩
  · rw [W.factoredDigraph_deg_mk (⊤ : Subgroup G) hW (), W.deg_def, tsum_fintype]
    norm_num [W]
  · intro hsum
    have hfin : Finite (⊤ : Subgroup G) := Finite.of_summable_const zero_lt_one hsum
    have hinf : Infinite (⊤ : Subgroup G) :=
      Infinite.of_surjective (fun r : (⊤ : Subgroup G) ↦ (r : G).toAdd) fun z ↦
        ⟨⟨Multiplicative.ofAdd z, Subgroup.mem_top _⟩, rfl⟩
    exact hinf.false

/-- Standard `ℤ`-invariant unweighted nearest-neighbor graph on `ℤ` with potential `c₀`. -/
def intCycleGraph (c₀ : ℝ) : WeightedDigraph ℤ where
  b m n := if n = m + 1 ∨ n = m - 1 then 1 else 0
  c _ := c₀
  b_nonneg _ _ := by split_ifs <;> norm_num
  b_summable m := summable_of_ne_finset_zero (s := {m + 1, m - 1}) fun n hn ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact ite_eq_right (not_or.mpr hn)

/-- Canonical free cocompact `ℤ`-translation action of `Multiplicative (Fin 1 → ℤ)` on `ℤ`. -/
@[instance_reducible]
def intLatticeAction : MulAction (Multiplicative (Fin 1 → ℤ)) ℤ where
  smul z x := Multiplicative.toAdd z 0 + x
  one_smul x := by
    change Multiplicative.toAdd (1 : Multiplicative (Fin 1 → ℤ)) 0 + x = x
    simp
  mul_smul z₁ z₂ x := by
    change Multiplicative.toAdd (z₁ * z₂) 0 + x =
      Multiplicative.toAdd z₁ 0 + (Multiplicative.toAdd z₂ 0 + x)
    simp only [toAdd_mul, Pi.add_apply]
    omega

private lemma intCycleGraph_b_succ (c₀ : ℝ) (m : ℤ) : (intCycleGraph c₀).b m (m + 1) = 1 := by
  change (if m + 1 = m + 1 ∨ m + 1 = m - 1 then (1 : ℝ) else 0) = 1
  exact ite_eq_left (Or.inl rfl)

private lemma intCycleGraph_b_pred (c₀ : ℝ) (m : ℤ) : (intCycleGraph c₀).b m (m - 1) = 1 := by
  change (if m - 1 = m + 1 ∨ m - 1 = m - 1 then (1 : ℝ) else 0) = 1
  exact ite_eq_left (Or.inr rfl)

private lemma intCycleGraph_b_of_ne (c₀ : ℝ) {m n : ℤ} (h1 : n ≠ m + 1) (h2 : n ≠ m - 1) :
    (intCycleGraph c₀).b m n = 0 := by
  change (if n = m + 1 ∨ n = m - 1 then (1 : ℝ) else 0) = 0
  exact ite_eq_right (not_or.mpr ⟨h1, h2⟩)

private lemma intCycleGraph_isLocallyFinite (c₀ : ℝ) : (intCycleGraph c₀).IsLocallyFinite := by
  rw [(intCycleGraph c₀).isLocallyFinite_def]
  intro m
  refine ({m + 1, m - 1} : Finset ℤ).finite_toSet.subset fun n hn ↦ ?_
  by_contra hnot
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  have h0 : (intCycleGraph c₀).b m n = 0 := intCycleGraph_b_of_ne c₀ hnot.1 hnot.2
  have hpos : 0 < (intCycleGraph c₀).b m n := hn
  linarith

private lemma intCycleGraph_isConnected (c₀ : ℝ) : (intCycleGraph c₀).IsConnected := by
  have hzero : ∀ k : ℤ, Relation.ReflTransGen (fun u v ↦ 0 < (intCycleGraph c₀).b u v) 0 k := by
    intro k
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · induction m with
      | zero => exact Relation.ReflTransGen.refl
      | succ m ih =>
        refine ih.tail ?_
        have h' : 0 < (intCycleGraph c₀).b (m : ℤ) ((m : ℤ) + 1) := by
          rw [intCycleGraph_b_succ]; exact zero_lt_one
        simpa [Nat.cast_add, Nat.cast_one] using h'
    · induction m with
      | zero => exact Relation.ReflTransGen.refl
      | succ m ih =>
        refine ih.tail ?_
        have h' : 0 < (intCycleGraph c₀).b (-(m : ℤ)) (-(m : ℤ) - 1) := by
          rw [intCycleGraph_b_pred]; exact zero_lt_one
        have heq : -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) := by omega
        rwa [heq] at h'
  have hto_zero : ∀ k : ℤ,
      Relation.ReflTransGen (fun u v ↦ 0 < (intCycleGraph c₀).b u v) k 0 := by
    intro k
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · induction m with
      | zero => exact Relation.ReflTransGen.refl
      | succ m ih =>
        refine Relation.ReflTransGen.head ?_ ih
        have h' : 0 < (intCycleGraph c₀).b ((m + 1 : ℕ) : ℤ) (((m + 1 : ℕ) : ℤ) - 1) := by
          rw [intCycleGraph_b_pred]; exact zero_lt_one
        have heq : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
        rwa [heq] at h'
    · induction m with
      | zero => exact Relation.ReflTransGen.refl
      | succ m ih =>
        refine Relation.ReflTransGen.head ?_ ih
        have h' : 0 < (intCycleGraph c₀).b (-((m + 1 : ℕ) : ℤ)) (-((m + 1 : ℕ) : ℤ) + 1) := by
          rw [intCycleGraph_b_succ]; exact zero_lt_one
        have heq : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
        rwa [heq] at h'
  rw [(intCycleGraph c₀).isConnected_def]; exact fun x y ↦ (hto_zero x).trans (hzero y)

private lemma intCycleGraph_isCocompact :
    let _ := intLatticeAction
    IsCocompactAction (Multiplicative (Fin 1 → ℤ)) ℤ := by
  let _ := intLatticeAction
  rw [isCocompactAction_def]
  exact ⟨{(0 : ℤ)}, Set.finite_singleton 0, fun x ↦
    ⟨Multiplicative.ofAdd (fun _ ↦ x), 0, rfl, by change x + 0 = x; omega⟩⟩

private lemma intCycleGraph_isFundamentalDomain :
    let _ := intLatticeAction
    IsFundamentalDomain (Multiplicative (Fin 1 → ℤ)) (({(0 : ℤ)} : Finset ℤ) : Set ℤ) := by
  let _ := intLatticeAction
  rw [isFundamentalDomain_def]
  refine ⟨Finset.finite_toSet _,
    fun x ↦ ⟨Multiplicative.ofAdd (fun _ ↦ x), 0, by simp, by change x + 0 = x; omega⟩, ?_⟩
  intro u hu v hv hne
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
  exact (hne (hu.trans hv.symm)).elim

private lemma intCycleGraph_isGraphInvariant (c₀ : ℝ) :
    let _ := intLatticeAction
    (intCycleGraph c₀).IsGraphInvariant (⊤ : Subgroup (Multiplicative (Fin 1 → ℤ))) := by
  let _ := intLatticeAction
  rw [(intCycleGraph c₀).isGraphInvariant_def]
  intro z _ m n
  refine ⟨?_, rfl⟩
  change (if Multiplicative.toAdd z 0 + n = Multiplicative.toAdd z 0 + m + 1 ∨
      Multiplicative.toAdd z 0 + n = Multiplicative.toAdd z 0 + m - 1 then (1 : ℝ) else 0) =
    if n = m + 1 ∨ n = m - 1 then 1 else 0
  have heq : (Multiplicative.toAdd z 0 + n = Multiplicative.toAdd z 0 + m + 1 ∨
      Multiplicative.toAdd z 0 + n = Multiplicative.toAdd z 0 + m - 1) ↔
      (n = m + 1 ∨ n = m - 1) := by omega
  rw [if_congr heq rfl rfl]

private lemma intCycleGraph_free :
    let _ := intLatticeAction
    ∀ (z : Multiplicative (Fin 1 → ℤ)) (x : ℤ), z • x = x → z = 1 := by
  intro _ z x hx
  change Multiplicative.toAdd z 0 + x = x at hx
  apply Multiplicative.ext; ext i; rw [Fin.eq_zero i]
  change Multiplicative.toAdd z 0 = 0; omega

private lemma intCycleGraph_deg (c₀ : ℝ) (m : ℤ) : (intCycleGraph c₀).deg m = 2 + c₀ := by
  rw [(intCycleGraph c₀).deg_def]
  have hsum : (∑' n : ℤ, (intCycleGraph c₀).b m n) = 2 := by
    rw [tsum_eq_sum (s := {m + 1, m - 1})]
    · rw [Finset.sum_pair (by omega : m + 1 ≠ m - 1), intCycleGraph_b_succ, intCycleGraph_b_pred]
      norm_num
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact intCycleGraph_b_of_ne c₀ hn.1 hn.2
  rw [hsum]; rfl

private lemma intCycleGraph_lambdaMap_formula (c₀ : ℝ) (α : EuclideanSpace ℝ (Fin 1)) :
    let _ := intLatticeAction
    ∃ t : ℝ, (intCycleGraph c₀).lambdaMap 1 0 α = 2 + c₀ - (Real.exp t + Real.exp (-t)) ∧
      (α = 0 → t = 0) := by
  let _ := intLatticeAction
  let V : Finset ℤ := {0}
  have hV := intCycleGraph_isFundamentalDomain
  have hx₀V : (0 : ℤ) ∈ V := Finset.mem_singleton_self 0
  have hLF := intCycleGraph_isLocallyFinite c₀; have hconn := intCycleGraph_isConnected c₀
  have hcoc := intCycleGraph_isCocompact; have hW := intCycleGraph_isGraphInvariant c₀
  have hfree := intCycleGraph_free
  obtain ⟨φ, f, -, hφ0, -, hρ, hfl, hform⟩ :=
    (intCycleGraph c₀).exists_inv_rhoMap_formula hLF hconn hW hfree hV hx₀V α
  let l := V.sup' ⟨0, hx₀V⟩ (intCycleGraph c₀).deg -
    Matrix.perronRoot ((intCycleGraph c₀).perronMatrix 1 V ⟨0, hx₀V⟩ α)
  let z₁ : Multiplicative (Fin 1 → ℤ) := Multiplicative.ofAdd (fun _ ↦ (1 : ℤ))
  refine ⟨latticeInner α z₁, ?_, fun h0 ↦ ?_⟩
  · have hf_harm : f.1 ∈ ((intCycleGraph c₀).subPotential l).harmonicSet := by
      have hml := hfl
      rw [(intCycleGraph c₀).multNormPosHarmonicClosureLambda_def (Multiplicative (Fin 1 → ℤ)),
        ((intCycleGraph c₀).subPotential l).mem_multNormPosHarmonicClosure_iff
          (Multiplicative (Fin 1 → ℤ)) 0] at hml
      exact WeightedDigraph.mem_harmonicSet_of_mem_normPosHarmonicClosure_of_isLocallyFinite _
        (((intCycleGraph c₀).isLocallyFinite_subPotential l).mpr hLF) hml.1
    have hf0 : f.1 0 = 1 := by
      have h := hform 1 ⟨0, hx₀V⟩
      rwa [one_smul, latticeInner_one, Real.exp_zero, one_mul, hφ0] at h
    have hf1 : f.1 1 = Real.exp (latticeInner α z₁) := by
      have hz1 : z₁ • (0 : ℤ) = 1 := by change (1 : ℤ) + 0 = 1; omega
      have h := hform z₁ ⟨0, hx₀V⟩
      rwa [hz1, hφ0, mul_one] at h
    have hfm1 : f.1 (-1) = Real.exp (-latticeInner α z₁) := by
      have hzm1 : z₁⁻¹ • (0 : ℤ) = -1 := by
        change Multiplicative.toAdd z₁⁻¹ 0 + 0 = -1
        rw [toAdd_inv]; change -(1 : ℤ) + 0 = -1; omega
      have h := hform z₁⁻¹ ⟨0, hx₀V⟩
      rwa [hzm1, latticeInner_inv, hφ0, mul_one] at h
    have hfdom := (intCycleGraph c₀).mem_schrodingerDom_of_isLocallyFinite hLF f.1
    have hop0 : (intCycleGraph c₀).schrodingerOp f.1 0 - l * f.1 0 = 0 := by
      have h := (((intCycleGraph c₀).subPotential l).mem_harmonicSet_iff.mp hf_harm).2 0
      rwa [(intCycleGraph c₀).schrodingerOp_subPotential, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at h
    have htsum : (∑' m : ℤ, (intCycleGraph c₀).b 0 m * f.1 m) =
        Real.exp (latticeInner α z₁) + Real.exp (-latticeInner α z₁) := by
      rw [tsum_eq_sum (s := {(1 : ℤ), -1})]
      · have h1 : (intCycleGraph c₀).b 0 1 = 1 := intCycleGraph_b_succ c₀ 0
        have h2 : (intCycleGraph c₀).b 0 (-1) = 1 := intCycleGraph_b_pred c₀ 0
        rw [Finset.sum_pair (by omega : (1 : ℤ) ≠ -1), h1, h2, one_mul, one_mul, hf1, hfm1]
      · intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        rw [intCycleGraph_b_of_ne c₀ hm.1 hm.2, zero_mul]
    rw [(intCycleGraph c₀).schrodingerOp_eq_deg_mul_sub_tsum hfdom 0, intCycleGraph_deg, htsum,
      hf0, mul_one, mul_one] at hop0
    have hmem : α ∈ (intCycleGraph c₀).charParamSetLambda 1 0 l :=
      ((intCycleGraph c₀).mem_charParamSetLambda_iff 1 0 l).mpr ⟨f, hfl, hρ⟩
    have hΛ := ((intCycleGraph c₀).mem_charParamSetLambda_iff_lambdaMap_eq
      hLF hconn hcoc hW hfree 0 l α).mp hmem
    rw [hΛ]; linarith
  · subst h0
    have hz : (0 : EuclideanSpace ℝ (Fin 1)) = (0 : ℝ) • 0 := (zero_smul ℝ _).symm
    rw [hz, latticeInner_smul_left, zero_mul]

private lemma intCycleGraph_lambdaZero_eq (c₀ : ℝ) :
    let _ := intLatticeAction
    (intCycleGraph c₀).lambdaZero 1 0 = c₀ := by
  let _ := intLatticeAction
  have hLF := intCycleGraph_isLocallyFinite c₀; have hconn := intCycleGraph_isConnected c₀
  have hcoc := intCycleGraph_isCocompact; have hW := intCycleGraph_isGraphInvariant c₀
  have hfree := intCycleGraph_free
  have h_upper : ∀ α : EuclideanSpace ℝ (Fin 1), (intCycleGraph c₀).lambdaMap 1 0 α ≤ c₀ := by
    intro α
    obtain ⟨t, ht, _⟩ := intCycleGraph_lambdaMap_formula c₀ α
    have hpos : 0 < Real.exp t := Real.exp_pos t
    have hexp_ge : (2 : ℝ) ≤ Real.exp t + Real.exp (-t) := by
      rw [Real.exp_neg]
      have hsq : 0 ≤ (Real.exp t - 1) ^ 2 := sq_nonneg _
      have hmul : 2 * Real.exp t ≤ Real.exp t * Real.exp t + 1 := by linarith
      calc
        (2 : ℝ) = (2 * Real.exp t) / Real.exp t := by field_simp [hpos.ne']
        _ ≤ (Real.exp t * Real.exp t + 1) / Real.exp t :=
            div_le_div_of_nonneg_right hmul hpos.le
        _ = Real.exp t + (Real.exp t)⁻¹ := by field_simp [hpos.ne']
    linarith
  have h0 : (intCycleGraph c₀).lambdaMap 1 0 0 = c₀ := by
    obtain ⟨t, ht, ht0⟩ := intCycleGraph_lambdaMap_formula c₀ 0; rw [ht, ht0 rfl]; norm_num
  have h_lower : c₀ ≤ (intCycleGraph c₀).lambdaZero 1 0 := by
    have hle := (intCycleGraph c₀).lambdaMap_le_lambdaZero hLF hconn hcoc hW hfree 0 0
    rwa [h0] at hle
  refine le_antisymm ?_ h_lower
  rw [((intCycleGraph c₀).lambdaZero_eq_sSup_nonempty hLF hconn hcoc hW hfree 0).1]
  have hmem0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ (intCycleGraph c₀).charParamSetLambda 1 0 c₀ :=
    ((intCycleGraph c₀).mem_charParamSetLambda_iff_lambdaMap_eq
      hLF hconn hcoc hW hfree 0 c₀ 0).mpr h0
  refine csSup_le ⟨c₀, 0, hmem0⟩ ?_
  rintro l ⟨α, hα⟩
  exact (((intCycleGraph c₀).mem_charParamSetLambda_iff_lambdaMap_eq
    hLF hconn hcoc hW hfree 0 l α).mp hα) ▸ h_upper α

/-- **Erratum 4a (`main.tex` line 630, `Theorem thm3`)**: for the simple `ℤ`-invariant graph on
`ℤ` with `c = 0`, `λ₀ = 0`, contradicting the conclusion `λ₀ > 0` of `Theorem thm3`. -/
theorem intCycle_lambdaZero_zero :
    let _ := intLatticeAction
    (intCycleGraph 0).IsLocallyFinite ∧
    (intCycleGraph 0).IsConnected ∧
    IsCocompactAction (Multiplicative (Fin 1 → ℤ)) ℤ ∧
    (intCycleGraph 0).IsOpInvariant (⊤ : Subgroup (Multiplicative (Fin 1 → ℤ))) ∧
    (intCycleGraph 0).lambdaZero 1 0 = 0 := by
  let _ := intLatticeAction
  exact ⟨intCycleGraph_isLocallyFinite 0, intCycleGraph_isConnected 0, intCycleGraph_isCocompact,
    (intCycleGraph 0).isOpInvariant_of_isGraphInvariant (intCycleGraph_isGraphInvariant 0),
    intCycleGraph_lambdaZero_eq 0⟩

/-- **Erratum 4b (`main.tex` line 630, `Theorem thm3`)**: for the simple `ℤ`-invariant graph on
`ℤ` with constant negative potential `c = -1`, `λ₀ = -1 < 0`. -/
theorem intCycle_lambdaZero_neg_one :
    let _ := intLatticeAction
    (intCycleGraph (-1)).IsLocallyFinite ∧
    (intCycleGraph (-1)).IsConnected ∧
    IsCocompactAction (Multiplicative (Fin 1 → ℤ)) ℤ ∧
    (intCycleGraph (-1)).IsOpInvariant (⊤ : Subgroup (Multiplicative (Fin 1 → ℤ))) ∧
    (intCycleGraph (-1)).lambdaZero 1 0 = -1 := by
  let _ := intLatticeAction
  exact ⟨intCycleGraph_isLocallyFinite (-1), intCycleGraph_isConnected (-1),
    intCycleGraph_isCocompact,
    (intCycleGraph (-1)).isOpInvariant_of_isGraphInvariant (intCycleGraph_isGraphInvariant (-1)),
    intCycleGraph_lambdaZero_eq (-1)⟩

/-- **Erratum 5 (`main.tex` lines 807–808, Remark 3.8)**: on `intCycleGraph 0` (where `λ₀ = 0` and
`(intCycleGraph 0).posHarmonicSetLambda 4 = ∅`), the oscillating sign-changing function
`f n = (-1) ^ n` is `4`-harmonic (`H f = 4 • f`), disproving the literal wording without
"positive". -/
theorem intCycle_oscillating_four_harmonic :
    let _ := intLatticeAction
    let W := intCycleGraph 0
    let f : ℤ → ℝ := fun n ↦ (-1 : ℝ) ^ n
    W.posHarmonicSetLambda 4 = ∅ ∧
    f ∈ (W.subPotential 4).harmonicSet ∧
    (∀ n : ℤ, W.schrodingerOp f n = 4 * f n) ∧
    (0 < f 0 ∧ f 1 < 0) := by
  let _ := intLatticeAction
  let W := intCycleGraph 0
  let f : ℤ → ℝ := fun n ↦ (-1 : ℝ) ^ n
  have hLF := intCycleGraph_isLocallyFinite 0
  have hconn := intCycleGraph_isConnected 0
  have hcoc := intCycleGraph_isCocompact
  have hW := intCycleGraph_isGraphInvariant 0
  have hfree := intCycleGraph_free
  have hl4 : W.lambdaZero 1 0 < 4 := by rw [intCycleGraph_lambdaZero_eq 0]; norm_num
  have hM_empty :
      W.multNormPosHarmonicClosureLambda (Multiplicative (Fin 1 → ℤ)) 0 4 = ∅ :=
    W.multNormPosHarmonicClosureLambda_eq_empty_of_gt hLF hconn hcoc hW hfree 0 hl4
  have hH_empty : W.posHarmonicSetLambda 4 = ∅ := by
    have heqv := W.multNormPosHarmonicClosureLambda_nonempty_iff hLF hconn hcoc
      (W.isOpInvariant_of_isGraphInvariant hW) 0 4
    have hnot : ¬ (W.posHarmonicSetLambda 4).Nonempty := by
      intro hne
      exact Set.not_nonempty_empty (hM_empty ▸ (heqv.1.trans heqv.2).mpr hne)
    exact Set.not_nonempty_iff_eq_empty.mp hnot
  have hsch : ∀ n : ℤ, W.schrodingerOp f n = 4 * f n := by
    intro n
    have hfdom : f ∈ W.schrodingerDom := W.mem_schrodingerDom_of_isLocallyFinite hLF f
    rw [W.schrodingerOp_eq_deg_mul_sub_tsum hfdom n, intCycleGraph_deg]
    have hsum : (∑' m : ℤ, W.b n m * f m) = 2 * (-f n) := by
      rw [tsum_eq_sum (s := {n + 1, n - 1})]
      · rw [Finset.sum_pair (by omega : n + 1 ≠ n - 1), intCycleGraph_b_succ, intCycleGraph_b_pred]
        have hf1 : f (n + 1) = -f n := by
          simp [f, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        have hf2 : f (n - 1) = -f n := by
          have : (-1 : ℝ) ^ (n - 1) = (-1 : ℝ) ^ n * (-1 : ℝ)⁻¹ := by
            rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_neg_one]
          simp only [f, this]; norm_num
        rw [one_mul, one_mul, hf1, hf2]; ring
      · intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        rw [intCycleGraph_b_of_ne 0 hm.1 hm.2, zero_mul]
    rw [hsum]; ring
  have hharm : f ∈ (W.subPotential 4).harmonicSet := by
    rw [(W.subPotential 4).mem_harmonicSet_iff]
    refine ⟨(W.subPotential 4).mem_schrodingerDom_of_isLocallyFinite
      ((W.isLocallyFinite_subPotential 4).mpr hLF) f, fun n ↦ ?_⟩
    rw [W.schrodingerOp_subPotential 4 f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hsch n, sub_self]
  exact ⟨hH_empty, hharm, hsch, by simp, by simp⟩

end ErrataCounterexamples

end Papers.arxiv_2305_01354
