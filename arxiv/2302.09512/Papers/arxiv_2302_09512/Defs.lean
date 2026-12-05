module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Xu, Guangyan Zhou, "SAT Requires
   Exhaustive Search", arXiv:2302.09512 (v9), https://arxiv.org/abs/2302.09512, DOI:
   https://doi.org/10.1007/s11704-025-50231-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Standing Parameters for Model RB (`arXiv:2302.09512v9`)

This module defines the CSP and Model RB carriers, the standard Model RB probability distribution,
self-unsatisfiable constraints/variables/formulas (Section 2, Definition at
`Hard-examples-exist.tex:179-181`), binary constraint symmetry mappings (Section 2, Definition at
`Hard-examples-exist.tex:230-232`), and the standing parameter assumptions (`de:alpha`,
`Hard-examples-exist.tex:119-132`) for the formalization of Ke Xu and Guangyan Zhou,
"SAT Requires Exhaustive Search" (`arXiv:2302.09512v9`).

## Main definitions

* `RBConstraint`, `RBInstance`: $k$-ary CSP constraints and instances on `n` variables with domain
  size `d`.
* `RBInstance.IsSolution`, `RBInstance.IsSatisfiable`, `RBInstance.solCount`: assignment
  satisfaction, satisfiability, and solution count.
* `RBInstance.IsSelfUnsatConstraint`, `RBInstance.IsSelfUnsatVar`,
  `RBInstance.IsSelfUnsatFormula`: self-unsatisfiability notions.
* `modelRBPMF`: the standard Model RB distribution over `m`-constraint instances.
* `RBConstraint.swapDomain1`, `RBInstance.applySymmetryMapping`: the binary constraint symmetry
  mapping exchanging two values in the first variable's domain.
* `ModelRBParams`: the standing parameter tuple `(k, p, α)` from Section 2 (`de:alpha`).

## Main results

* `pk_add_log_pos`: $pk + \ln(1-p) > 0$ for $0 < p < 1$ and $k \ge 1/(1-p)$.
* `exists_alpha_omega_neg`: $\omega < 0$ for sufficiently large $\alpha$.
* `ModelRBParams.omega_lt_neg_36`: every parameter tuple satisfying `de:alpha` satisfies
  $\omega < -36$.
* `modelRBParams_nonvacuous`: unconditional non-vacuity witness for `ModelRBParams`.
* `RBConstraint.swapDomain1_involutive`, `RBInstance.applySymmetryMapping_involutive`: the
  symmetry mapping is an involution preserving permitted-set cardinality and regularity.
-/

public section

namespace Papers.arxiv_2302_09512

open scoped BigOperators

/-! ### CSP Constraints and Instances -/

/-- A `k`-ary CSP constraint on `n` variables with domain size `d`, consisting of an injective
scope of `k` distinct variables and a set of permitted value tuples. -/
@[ext]
structure RBConstraint (n d k : ℕ) where
  /-- Ordered sequence of `k` distinct variables from `Fin n`. -/
  scope : Fin k ↪ Fin n
  /-- Set of permitted `k`-tuples of domain values from `Fin d`. -/
  permitted : Finset (Fin k → Fin d)
  deriving DecidableEq

/-- Equivalence between `RBConstraint n d k` and `(Fin k ↪ Fin n) × Finset (Fin k → Fin d)`. -/
def RBConstraint.equivProd (n d k : ℕ) :
    RBConstraint n d k ≃ (Fin k ↪ Fin n) × Finset (Fin k → Fin d) where
  toFun c := (c.scope, c.permitted)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance RBConstraint.instFintype (n d k : ℕ) : Fintype (RBConstraint n d k) :=
  Fintype.ofEquiv _ (RBConstraint.equivProd n d k).symm

/-- An `m`-constraint `k`-ary CSP instance on `n` variables with domain size `d`. -/
@[ext]
structure RBInstance (n d k m : ℕ) where
  /-- Indexed family of `m` constraints. -/
  constraints : Fin m → RBConstraint n d k
  deriving DecidableEq

/-- Equivalence between `RBInstance n d k m` and `Fin m → RBConstraint n d k`. -/
def RBInstance.equivFun (n d k m : ℕ) :
    RBInstance n d k m ≃ (Fin m → RBConstraint n d k) where
  toFun I := I.constraints
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem RBInstance.equivFun_apply {n d k m : ℕ} (I : RBInstance n d k m) :
    RBInstance.equivFun n d k m I = I.constraints := by
  rfl

theorem RBInstance.equivFun_symm_apply {n d k m : ℕ} (f : Fin m → RBConstraint n d k) :
    (RBInstance.equivFun n d k m).symm f = ⟨f⟩ := by
  rfl

noncomputable instance RBInstance.instFintype (n d k m : ℕ) : Fintype (RBInstance n d k m) :=
  Fintype.ofEquiv _ (RBInstance.equivFun n d k m).symm

/-- An assignment `σ` satisfies constraint `c` if the restricted tuple lies in `c.permitted`. -/
@[expose] def RBConstraint.Satisfies {n d k : ℕ} (c : RBConstraint n d k) (σ : Fin n → Fin d) :
    Prop :=
  (σ ∘ c.scope) ∈ c.permitted

/-- Semantic characterization of `RBConstraint.Satisfies`. -/
theorem RBConstraint.satisfies_iff {n d k : ℕ} (c : RBConstraint n d k) (σ : Fin n → Fin d) :
    c.Satisfies σ ↔ (σ ∘ c.scope) ∈ c.permitted :=
  Iff.rfl

instance RBConstraint.instDecidableSatisfies {n d k : ℕ} (c : RBConstraint n d k)
    (σ : Fin n → Fin d) : Decidable (c.Satisfies σ) :=
  inferInstanceAs (Decidable ((σ ∘ c.scope) ∈ c.permitted))

/-- An assignment `σ` is a solution of `I` if it satisfies every constraint of `I`. -/
@[expose] def RBInstance.IsSolution {n d k m : ℕ} (I : RBInstance n d k m) (σ : Fin n → Fin d) :
    Prop :=
  ∀ i : Fin m, (I.constraints i).Satisfies σ

/-- Semantic characterization of `RBInstance.IsSolution`. -/
theorem RBInstance.isSolution_iff {n d k m : ℕ} (I : RBInstance n d k m) (σ : Fin n → Fin d) :
    I.IsSolution σ ↔ ∀ i : Fin m, (I.constraints i).Satisfies σ :=
  Iff.rfl

instance RBInstance.instDecidableIsSolution {n d k m : ℕ} (I : RBInstance n d k m)
    (σ : Fin n → Fin d) : Decidable (I.IsSolution σ) :=
  inferInstanceAs (Decidable (∀ i : Fin m, (I.constraints i).Satisfies σ))

/-- A CSP instance is satisfiable if it admits at least one solution. -/
@[expose] def RBInstance.IsSatisfiable {n d k m : ℕ} (I : RBInstance n d k m) : Prop :=
  ∃ σ : Fin n → Fin d, I.IsSolution σ

instance RBInstance.instDecidableIsSatisfiable {n d k m : ℕ} (I : RBInstance n d k m) :
    Decidable I.IsSatisfiable :=
  inferInstanceAs (Decidable (∃ σ : Fin n → Fin d, I.IsSolution σ))

/-- The number of solutions of a CSP instance `I`. -/
def RBInstance.solCount {n d k m : ℕ} (I : RBInstance n d k m) : ℕ :=
  (Finset.univ.filter fun σ : Fin n → Fin d => I.IsSolution σ).card

/-- Card formula for `RBInstance.solCount`. -/
theorem RBInstance.solCount_eq_card {n d k m : ℕ} (I : RBInstance n d k m) :
    I.solCount = (Finset.univ.filter fun σ : Fin n → Fin d => I.IsSolution σ).card := by
  rfl

/-- `I.IsSatisfiable` holds if and only if `I.solCount > 0`. -/
theorem RBInstance.isSatisfiable_iff_solCount_pos {n d k m : ℕ} (I : RBInstance n d k m) :
    I.IsSatisfiable ↔ 0 < I.solCount := by
  simp only [IsSatisfiable, solCount, Finset.card_pos, Finset.filter_nonempty_iff,
    Finset.mem_univ, true_and]

/-- `I` has a unique solution if and only if `I.solCount = 1`. -/
theorem RBInstance.solCount_eq_one_iff {n d k m : ℕ} (I : RBInstance n d k m) :
    I.solCount = 1 ↔ ∃! σ : Fin n → Fin d, I.IsSolution σ := by
  simp only [solCount, Finset.card_eq_one]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_, ?_⟩
    · have : σ ∈ Finset.univ.filter fun τ : Fin n → Fin d => I.IsSolution τ := by
        rw [hσ]; exact Finset.mem_singleton_self σ
      exact (Finset.mem_filter.mp this).2
    · intro τ hτ
      have : τ ∈ ({σ} : Finset (Fin n → Fin d)) := by
        rw [← hσ]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ⟩
      exact Finset.mem_singleton.mp this
  · rintro ⟨σ, hσ, huniq⟩
    refine ⟨σ, ?_⟩
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => huniq τ h, fun h => h ▸ hσ⟩

/-- Number of constraints in `I` that contain variable `x` in their scope. -/
def RBInstance.varDegree {n d k m : ℕ} (I : RBInstance n d k m) (x : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin m => x ∈ Set.range (I.constraints i).scope).card

/-- Card formula for `RBInstance.varDegree`. -/
theorem RBInstance.varDegree_eq_card {n d k m : ℕ} (I : RBInstance n d k m) (x : Fin n) :
    I.varDegree x =
      (Finset.univ.filter fun i : Fin m => x ∈ Set.range (I.constraints i).scope).card := by
  rfl

/-! ### Self-Unsatisfiability (Definition, `Hard-examples-exist.tex:179-181`) -/

/-- Constraint `i` is a self-unsatisfiable constraint in `I` if some assignment fails on `i` and
satisfies every other constraint of `I`. -/
@[expose] def RBInstance.IsSelfUnsatConstraint {n d k m : ℕ} (I : RBInstance n d k m)
    (i : Fin m) : Prop :=
  ∃ σ : Fin n → Fin d,
    ¬(I.constraints i).Satisfies σ ∧ ∀ j : Fin m, j ≠ i → (I.constraints j).Satisfies σ

/-- Variable `x` is a self-unsatisfiable variable in `I` if it appears in some self-unsatisfiable
constraint of `I`. -/
@[expose] def RBInstance.IsSelfUnsatVar {n d k m : ℕ} (I : RBInstance n d k m) (x : Fin n) : Prop :=
  ∃ i : Fin m, x ∈ Set.range (I.constraints i).scope ∧ I.IsSelfUnsatConstraint i

/-- `I` is a self-unsatisfiable formula if `I` is unsatisfiable and every variable of `I` is a
self-unsatisfiable variable. -/
@[expose] def RBInstance.IsSelfUnsatFormula {n d k m : ℕ} (I : RBInstance n d k m) : Prop :=
  ¬I.IsSatisfiable ∧ ∀ x : Fin n, I.IsSelfUnsatVar x

/-- Number of assignments satisfying all constraints of `I` except constraint `i`. -/
def RBInstance.exceptSolCount {n d k m : ℕ} (I : RBInstance n d k m) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun σ : Fin n → Fin d =>
    ¬(I.constraints i).Satisfies σ ∧ ∀ j : Fin m, j ≠ i → (I.constraints j).Satisfies σ).card

/-- Card formula for `RBInstance.exceptSolCount`. -/
theorem RBInstance.exceptSolCount_eq_card {n d k m : ℕ} (I : RBInstance n d k m) (i : Fin m) :
    I.exceptSolCount i =
      (Finset.univ.filter fun σ : Fin n → Fin d =>
        ¬(I.constraints i).Satisfies σ ∧
          ∀ j : Fin m, j ≠ i → (I.constraints j).Satisfies σ).card := by
  rfl

/-- Constraint `i` is self-unsatisfiable if and only if `I.exceptSolCount i > 0`. -/
theorem RBInstance.isSelfUnsatConstraint_iff_exceptSolCount_pos {n d k m : ℕ}
    (I : RBInstance n d k m) (i : Fin m) :
    I.IsSelfUnsatConstraint i ↔ 0 < I.exceptSolCount i := by
  simp only [IsSelfUnsatConstraint, exceptSolCount, Finset.card_pos, Finset.filter_nonempty_iff,
    Finset.mem_univ, true_and]

/-! ### Standard Model RB Distribution -/

/-- Uniform distribution over `k`-ary constraints on `n` variables with domain size `d` and
permitted-set cardinality `t`. -/
noncomputable def singleConstraintPMF (n d k t : ℕ) (hk : k ≤ n) (ht : t ≤ d ^ k) :
    PMF (RBConstraint n d k) :=
  have hscope : Nonempty (Fin k ↪ Fin n) :=
    ⟨⟨Fin.castLE hk, Fin.castLE_injective hk⟩⟩
  have hperm : (Finset.powersetCard t (Finset.univ : Finset (Fin k → Fin d))).Nonempty := by
    refine Finset.powersetCard_nonempty.mpr ?_
    simpa [Fintype.card_fin] using ht
  (Cslib.Probability.PMF.uniformOfFintype (Fin k ↪ Fin n)).bind fun s =>
    (Cslib.Probability.PMF.uniformOfFinset
      (Finset.powersetCard t (Finset.univ : Finset (Fin k → Fin d))) hperm).map
      fun R => ⟨s, R⟩

/-- Standard Model RB probability distribution on `m`-constraint `k`-ary CSP instances with `n`
variables, domain size `d`, and permitted-set size `t` per constraint. -/
noncomputable def modelRBPMF (n d k m t : ℕ) (hk : k ≤ n) (ht : t ≤ d ^ k) :
    PMF (RBInstance n d k m) :=
  (Cslib.Probability.PMF.pi fun _ : Fin m => singleConstraintPMF n d k t hk ht).map RBInstance.mk

/-- `modelRBPMF` is the pushforward of the `m`-fold product `PMF.pi` by `RBInstance.mk`. -/
theorem modelRBPMF_eq_map_pi (n d k m t : ℕ) (hk : k ≤ n) (ht : t ≤ d ^ k) :
    modelRBPMF n d k m t hk ht =
      (Cslib.Probability.PMF.pi fun _ : Fin m => singleConstraintPMF n d k t hk ht).map
        RBInstance.mk := by
  rfl

/-- `RBInstance.mk` is injective, so `modelRBPMF` assigns the exact product weight to every
instance. -/
theorem modelRBPMF_apply {n d k m t : ℕ} (hk : k ≤ n) (ht : t ≤ d ^ k) (I : RBInstance n d k m) :
    modelRBPMF n d k m t hk ht I =
      ∏ i : Fin m, singleConstraintPMF n d k t hk ht (I.constraints i) := by
  classical
  have hinj : Function.Injective (RBInstance.mk (n := n) (d := d) (k := k) (m := m)) := by
    intro f g h
    cases h
    rfl
  rw [modelRBPMF, PMF.map_apply, tsum_eq_single I.constraints]
  · simp [Cslib.Probability.PMF.pi_apply]
  · intro g hg
    have hne : I ≠ RBInstance.mk g := by
      intro heq
      apply hg
      exact hinj (heq.symm.trans (by cases I; rfl))
    simp [hne]

/-- Exact probability of a fixed constraint under `singleConstraintPMF`. -/
theorem singleConstraintPMF_apply {n d k t : ℕ} (hk : k ≤ n) (ht : t ≤ d ^ k)
    (c : RBConstraint n d k) :
    singleConstraintPMF n d k t hk ht c =
      if c.permitted.card = t then
        ((Fintype.card (Fin k ↪ Fin n) : ENNReal) * (Nat.choose (d ^ k) t : ENNReal))⁻¹
      else 0 := by
  classical
  have hscope : Nonempty (Fin k ↪ Fin n) :=
    ⟨⟨Fin.castLE hk, Fin.castLE_injective hk⟩⟩
  have hperm : (Finset.powersetCard t (Finset.univ : Finset (Fin k → Fin d))).Nonempty := by
    refine Finset.powersetCard_nonempty.mpr ?_
    simpa [Fintype.card_fin] using ht
  have hcard_pow :
      (Finset.powersetCard t (Finset.univ : Finset (Fin k → Fin d))).card =
        Nat.choose (d ^ k) t := by
    simp [Finset.card_powersetCard, Fintype.card_fin]
  rw [singleConstraintPMF, PMF.bind_apply, tsum_eq_single c.scope]
  · simp only [Cslib.Probability.PMF.uniformOfFintype_apply, PMF.map_apply]
    rw [tsum_eq_single c.permitted]
    · simp only [Cslib.Probability.PMF.uniformOfFinset_apply, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, hcard_pow]
      by_cases hct : c.permitted.card = t
      · simp [hct, ENNReal.mul_inv]
      · simp [hct]
    · intro R hR
      have hne : c ≠ (⟨c.scope, R⟩ : RBConstraint n d k) := by
        intro heq
        apply hR
        exact (congrArg RBConstraint.permitted heq).symm
      simp [hne]
  · intro s hs
    have hzero :
        ((Cslib.Probability.PMF.uniformOfFinset
          (Finset.powersetCard t (Finset.univ : Finset (Fin k → Fin d)))
          hperm).map fun R => (⟨s, R⟩ : RBConstraint n d k)) c = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun R => ?_
      have hne : c ≠ ⟨s, R⟩ := by
        intro heq
        apply hs
        exact (congrArg RBConstraint.scope heq).symm
      simp [hne]
    simp [hzero]

/-! ### Binary Constraint Symmetry Mapping (Definition, `Hard-examples-exist.tex:230-232`) -/

/-- A binary constraint `c` is `deg`-regular if every value in `Fin d` appears in exactly `deg`
permitted pairs in both the first and second coordinates. -/
@[expose] def RBConstraint.IsRegular {n d : ℕ} (c : RBConstraint n d 2) (deg : ℕ) : Prop :=
  (∀ u : Fin d, (Finset.univ.filter fun v : Fin d => ![u, v] ∈ c.permitted).card = deg) ∧
  (∀ v : Fin d, (Finset.univ.filter fun u : Fin d => ![u, v] ∈ c.permitted).card = deg)

/-- Helper permutation of a 2-tuple that swaps `u₁` and `u₂` in coordinate `0` and fixes
coordinate `1`. -/
def swapFirstCoord {d : ℕ} (u₁ u₂ : Fin d) : (Fin 2 → Fin d) ≃ (Fin 2 → Fin d) where
  toFun f j := if j = 0 then Equiv.swap u₁ u₂ (f 0) else f j
  invFun f j := if j = 0 then Equiv.swap u₁ u₂ (f 0) else f j
  left_inv f := by
    ext j
    by_cases hj : j = 0 <;> simp [hj]
  right_inv f := by
    ext j
    by_cases hj : j = 0 <;> simp [hj]

@[simp]
theorem swapFirstCoord_apply_zero {d : ℕ} (u₁ u₂ : Fin d) (f : Fin 2 → Fin d) :
    swapFirstCoord u₁ u₂ f 0 = Equiv.swap u₁ u₂ (f 0) := by
  simp [swapFirstCoord]

@[simp]
theorem swapFirstCoord_apply_one {d : ℕ} (u₁ u₂ : Fin d) (f : Fin 2 → Fin d) :
    swapFirstCoord u₁ u₂ f 1 = f 1 := by
  simp [swapFirstCoord]

@[simp]
theorem swapFirstCoord_vec2 {d : ℕ} (u₁ u₂ u v : Fin d) :
    swapFirstCoord u₁ u₂ ![u, v] = ![Equiv.swap u₁ u₂ u, v] := by
  ext j
  fin_cases j <;> simp [swapFirstCoord]

@[simp]
theorem swapFirstCoord_self {d : ℕ} (u₁ u₂ : Fin d) (f : Fin 2 → Fin d) :
    swapFirstCoord u₁ u₂ (swapFirstCoord u₁ u₂ f) = f := by
  ext j
  by_cases hj : j = 0 <;> simp [swapFirstCoord, hj]

@[simp]
theorem swapFirstCoord_symm {d : ℕ} (u₁ u₂ : Fin d) :
    (swapFirstCoord u₁ u₂).symm = swapFirstCoord u₁ u₂ := by
  ext f j
  rfl

/-- The symmetry mapping on a binary constraint `c` obtained by exchanging domain values `u₁`
and `u₂` in the first variable's domain (`Hard-examples-exist.tex:230-232`, Figure 1). -/
def RBConstraint.swapDomain1 {n d : ℕ} (u₁ u₂ : Fin d) (c : RBConstraint n d 2) :
    RBConstraint n d 2 where
  scope := c.scope
  permitted := c.permitted.map (swapFirstCoord u₁ u₂).toEmbedding

/-- The symmetry mapping preserves the constraint scope. -/
@[simp]
theorem RBConstraint.swapDomain1_scope {n d : ℕ} (u₁ u₂ : Fin d) (c : RBConstraint n d 2) :
    (c.swapDomain1 u₁ u₂).scope = c.scope := by
  rfl

/-- Explicit permitted-set formula for `RBConstraint.swapDomain1`. -/
theorem RBConstraint.swapDomain1_permitted {n d : ℕ} (u₁ u₂ : Fin d) (c : RBConstraint n d 2) :
    (c.swapDomain1 u₁ u₂).permitted = c.permitted.map (swapFirstCoord u₁ u₂).toEmbedding := by
  rfl

/-- Membership in `(c.swapDomain1 u₁ u₂).permitted` exchanges `u₁` and `u₂` in coordinate `0`. -/
theorem RBConstraint.mem_swapDomain1_permitted {n d : ℕ} (u₁ u₂ : Fin d)
    (c : RBConstraint n d 2) (f : Fin 2 → Fin d) :
    f ∈ (c.swapDomain1 u₁ u₂).permitted ↔ swapFirstCoord u₁ u₂ f ∈ c.permitted := by
  simp only [swapDomain1, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨g, hg, rfl⟩
    simpa [swapFirstCoord_self] using hg
  · intro hf
    exact ⟨swapFirstCoord u₁ u₂ f, hf, swapFirstCoord_self u₁ u₂ f⟩

/-- The symmetry mapping on a binary constraint is an involution. -/
theorem RBConstraint.swapDomain1_involutive {n d : ℕ} (u₁ u₂ : Fin d) (c : RBConstraint n d 2) :
    (c.swapDomain1 u₁ u₂).swapDomain1 u₁ u₂ = c := by
  ext f
  · rfl
  · simp [mem_swapDomain1_permitted, swapFirstCoord_self]

/-- The symmetry mapping preserves the cardinality of the permitted set. -/
theorem RBConstraint.card_swapDomain1 {n d : ℕ} (u₁ u₂ : Fin d) (c : RBConstraint n d 2) :
    (c.swapDomain1 u₁ u₂).permitted.card = c.permitted.card := by
  simp [swapDomain1]

/-- The symmetry mapping preserves regularity of a binary constraint. -/
theorem RBConstraint.isRegular_swapDomain1 {n d deg : ℕ} (u₁ u₂ : Fin d)
    (c : RBConstraint n d 2) (hreg : c.IsRegular deg) :
    (c.swapDomain1 u₁ u₂).IsRegular deg := by
  constructor
  · intro u
    simpa [mem_swapDomain1_permitted] using hreg.1 (Equiv.swap u₁ u₂ u)
  · intro v
    have hbij :
        (Finset.univ.filter fun u : Fin d => ![u, v] ∈ (c.swapDomain1 u₁ u₂).permitted).card =
          (Finset.univ.filter fun u : Fin d => ![u, v] ∈ c.permitted).card := by
      refine Finset.card_bij (fun u _ => Equiv.swap u₁ u₂ u) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_swapDomain1_permitted,
          swapFirstCoord_vec2] at hu ⊢
        exact hu
      · intro a _ b _ hab
        exact (Equiv.swap u₁ u₂).injective hab
      · intro u hu
        refine ⟨Equiv.swap u₁ u₂ u, ?_, Equiv.swap_apply_self u₁ u₂ u⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_swapDomain1_permitted,
          swapFirstCoord_vec2, Equiv.swap_apply_self] at hu ⊢
        exact hu
    exact hbij.trans (hreg.2 v)

/-- The four-point condition for a symmetry mapping on binary constraint `c`
(`Hard-examples-exist.tex:231-232`): `u₁ ≠ u₂`, `v₁ ≠ v₂`, `(u₁, v₁), (u₂, v₂) ∈ R`, and
`(u₁, v₂), (u₂, v₁) ∉ R`. -/
@[expose] def RBConstraint.IsSymmetryMappingPair {n d : ℕ} (c : RBConstraint n d 2)
    (u₁ u₂ v₁ v₂ : Fin d) : Prop :=
  u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
    ![u₁, v₁] ∈ c.permitted ∧ ![u₂, v₂] ∈ c.permitted ∧
    ![u₁, v₂] ∉ c.permitted ∧ ![u₂, v₁] ∉ c.permitted

/-- Under `IsSymmetryMappingPair`, swapping `u₁` and `u₂` converts `(u₁, v₁)` and `(u₂, v₂)`
into unpermitted tuples and `(u₁, v₂)` and `(u₂, v₁)` into permitted tuples. -/
theorem RBConstraint.swapDomain1_flips_pair {n d : ℕ} {c : RBConstraint n d 2}
    {u₁ u₂ v₁ v₂ : Fin d} (h : c.IsSymmetryMappingPair u₁ u₂ v₁ v₂) :
    ![u₁, v₁] ∉ (c.swapDomain1 u₁ u₂).permitted ∧
    ![u₂, v₂] ∉ (c.swapDomain1 u₁ u₂).permitted ∧
    ![u₁, v₂] ∈ (c.swapDomain1 u₁ u₂).permitted ∧
    ![u₂, v₁] ∈ (c.swapDomain1 u₁ u₂).permitted := by
  rcases h with ⟨_, _, h11, h22, h12, h21⟩
  simp [mem_swapDomain1_permitted, h11, h22, h12, h21]

/-- Applying a symmetry mapping to constraint `i` of a binary CSP instance `I`. -/
def RBInstance.applySymmetryMapping {n d m : ℕ} (I : RBInstance n d 2 m) (i : Fin m)
    (u₁ u₂ : Fin d) : RBInstance n d 2 m where
  constraints j := if j = i then (I.constraints i).swapDomain1 u₁ u₂ else I.constraints j

/-- Constraint projection of `RBInstance.applySymmetryMapping`. -/
@[simp]
theorem RBInstance.applySymmetryMapping_constraints {n d m : ℕ} (I : RBInstance n d 2 m)
    (i j : Fin m) (u₁ u₂ : Fin d) :
    (I.applySymmetryMapping i u₁ u₂).constraints j =
      if j = i then (I.constraints i).swapDomain1 u₁ u₂ else I.constraints j := by
  rfl

/-- Applying the same symmetry mapping twice to constraint `i` recovers `I`. -/
theorem RBInstance.applySymmetryMapping_involutive {n d m : ℕ} (I : RBInstance n d 2 m)
    (i : Fin m) (u₁ u₂ : Fin d) :
    (I.applySymmetryMapping i u₁ u₂).applySymmetryMapping i u₁ u₂ = I := by
  ext j
  · by_cases hj : j = i
    · subst hj; simp [applySymmetryMapping, RBConstraint.swapDomain1_involutive]
    · simp [applySymmetryMapping, hj]
  · by_cases hj : j = i
    · subst hj; simp [applySymmetryMapping, RBConstraint.swapDomain1_involutive]
    · simp [applySymmetryMapping, hj]

/-! ### Standing Model RB Parameters (`Hard-examples-exist.tex:119-132`) -/

/-- Critical constraint-density threshold $r_{cr} = \frac{1}{-\ln(1 - p)}$
(`Hard-examples-exist.tex:120`). -/
noncomputable def rCr (p : ℝ) : ℝ := 1 / (-Real.log (1 - p))

/-- Explicit formula for `rCr`. -/
theorem rCr_eq (p : ℝ) : rCr p = 1 / (-Real.log (1 - p)) := by
  rfl

/-- Critical shift $\delta = \frac{\ln 2}{-\ln(1 - p)}$ (`Hard-examples-exist.tex:128`). -/
noncomputable def delta (p : ℝ) : ℝ := Real.log 2 / (-Real.log (1 - p))

/-- Exponent $\omega = 1 + \alpha(1 - r_{cr} p k)$ (`Hard-examples-exist.tex:132`). -/
noncomputable def omega (α p : ℝ) (k : ℕ) : ℝ := 1 + α * (1 - rCr p * p * k)

/-- Explicit formula for `omega`. -/
theorem omega_eq (α p : ℝ) (k : ℕ) : omega α p k = 1 + α * (1 - rCr p * p * k) := by
  rfl

/-- For $0 < p < 1$ and $k \ge 1/(1-p)$, we have $pk + \ln(1-p) > 0$
(`Hard-examples-exist.tex:132`). -/
theorem pk_add_log_pos {p : ℝ} {k : ℕ} (hp0 : 0 < p) (hp1 : p < 1)
    (hkp : 1 / (1 - p) ≤ (k : ℝ)) : 0 < p * k + Real.log (1 - p) := by
  have h1mp : 0 < 1 - p := by linarith
  have hlog : Real.log (1 - p) > 1 - 1 / (1 - p) := by
    have hinv : (1 - p)⁻¹ ≠ 1 := by
      intro heq
      have : 1 - p = 1 := inv_eq_one.mp heq
      linarith
    have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr h1mp) hinv
    rw [Real.log_inv] at hlt
    have : 1 - (1 - p)⁻¹ < Real.log (1 - p) := by linarith
    simpa [one_div] using this
  have hpk : p / (1 - p) ≤ p * k := by
    have h := mul_le_mul_of_nonneg_left hkp hp0.le
    have hrew : p * (1 / (1 - p)) = p / (1 - p) := by ring
    linarith
  have hEq : p / (1 - p) = 1 / (1 - p) - 1 := by
    field_simp [h1mp.ne']
    ring
  linarith

/-- Under $0 < p < 1$ and $k \ge 1/(1-p)$, we have $1 - r_{cr} p k < 0$. -/
theorem one_sub_rCr_mul_p_mul_k_neg {p : ℝ} {k : ℕ} (hp0 : 0 < p) (hp1 : p < 1)
    (hkp : 1 / (1 - p) ≤ (k : ℝ)) : 1 - rCr p * p * k < 0 := by
  have h1mp : 0 < 1 - p := by linarith
  have hlog_neg : Real.log (1 - p) < 0 := Real.log_neg h1mp (by linarith)
  have hden : 0 < -Real.log (1 - p) := by linarith
  have hnum := pk_add_log_pos hp0 hp1 hkp
  rw [rCr]
  have hrew : 1 - 1 / (-Real.log (1 - p)) * p * k =
      -(p * k + Real.log (1 - p)) / (-Real.log (1 - p)) := by
    have hne : Real.log (1 - p) ≠ 0 := hlog_neg.ne
    field_simp
    ring
  rw [hrew]
  exact div_neg_of_neg_of_pos (by linarith) hden

/-- It is always possible to choose $\alpha > 0$ large enough that $\omega < 0$
(`Hard-examples-exist.tex:132`). -/
theorem exists_alpha_omega_neg {p : ℝ} {k : ℕ} (hp0 : 0 < p) (hp1 : p < 1)
    (hkp : 1 / (1 - p) ≤ (k : ℝ)) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α : ℝ, α₀ < α → omega α p k < 0 := by
  have hneg := one_sub_rCr_mul_p_mul_k_neg hp0 hp1 hkp
  have hpos : 0 < rCr p * p * k - 1 := by linarith
  refine ⟨1 / (rCr p * p * k - 1), div_pos zero_lt_one hpos, fun α hα => ?_⟩
  have hmul : 1 < α * (rCr p * p * k - 1) := by
    have h := mul_lt_mul_of_pos_right hα hpos
    have hcancel : 1 / (rCr p * p * k - 1) * (rCr p * p * k - 1) = 1 :=
      one_div_mul_cancel hpos.ne'
    linarith
  unfold omega
  linarith

/-- Standing Section 2 parameter bundle of Model RB (`Hard-examples-exist.tex:119-132`,
Eq. `de:alpha`). -/
structure ModelRBParams where
  /-- Constraint arity $k \ge 2$. -/
  k : ℕ
  /-- Constraint tightness $p \in (0, 1)$. -/
  p : ℝ
  /-- Domain growth exponent $\alpha > 0$. -/
  α : ℝ
  /-- Arity lower bound $k \ge 2$. -/
  hk : 2 ≤ k
  /-- Positivity of $p$. -/
  hp0 : 0 < p
  /-- Upper bound $p < 1$. -/
  hp1 : p < 1
  /-- Xu–Li phase-transition condition $k \ge 1/(1-p)$. -/
  hkp : 1 / (1 - p) ≤ (k : ℝ)
  /-- First bound in `de:alpha`: $\alpha > 1$. -/
  hα1 : 1 < α
  /-- Second bound in `de:alpha`: $\omega = 1 + \alpha(1 - r_{cr} p k) < 0$. -/
  hω : omega α p k < 0
  /-- Third bound in `de:alpha`: $\alpha > -2(100/99)^2 \ln(1-p)/k$. -/
  hα_deg : -2 * (100 / 99 : ℝ) ^ 2 * Real.log (1 - p) / (k : ℝ) < α
  /-- Fourth bound in `de:alpha`: $\alpha > 100 \ln(1-p) / (k \ln(1 - p/3))$. -/
  hα_self : 100 * Real.log (1 - p) / ((k : ℝ) * Real.log (1 - p / 3)) < α

namespace ModelRBParams

/-- Positive denominator $-\ln(1-p) > 0$. -/
theorem neg_log_one_sub_p_pos (P : ModelRBParams) : 0 < -Real.log (1 - P.p) := by
  have := Real.log_neg (by linarith [P.hp1] : 0 < 1 - P.p) (by linarith [P.hp0])
  linarith

/-- Positivity of $r_{cr} = 1 / (-\ln(1-p))$. -/
theorem rCr_pos (P : ModelRBParams) : 0 < rCr P.p :=
  div_pos zero_lt_one P.neg_log_one_sub_p_pos

/-- Positivity of $\alpha > 0$. -/
theorem alpha_pos (P : ModelRBParams) : 0 < P.α := by linarith [P.hα1]

/-- Positivity of arity `(P.k : ℝ)`. -/
theorem k_pos (P : ModelRBParams) : (0 : ℝ) < P.k := by
  exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) P.hk)

/-- Elementary convexity bound: $-\ln(1 - p) \ge 3(-\ln(1 - p/3))$ for $0 < p < 1$. -/
private theorem neg_log_ge_three_mul (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    3 * (-Real.log (1 - p / 3)) ≤ -Real.log (1 - p) := by
  have h1 : 0 < 1 - p := by linarith
  have h3 : 0 < 1 - p / 3 := by linarith
  have hpow : 1 - p ≤ (1 - p / 3) ^ 3 := by
    have hdiff : (1 - p / 3) ^ 3 - (1 - p) = p ^ 2 / 3 - p ^ 3 / 27 := by ring
    nlinarith [sq_nonneg p]
  have hlog : Real.log (1 - p) ≤ Real.log ((1 - p / 3) ^ 3) :=
    Real.log_le_log h1 hpow
  rw [Real.log_pow] at hlog
  linarith

/-- Consequence of the fourth bound of `de:alpha`: $\alpha k > 300$. -/
theorem alpha_mul_k_gt (P : ModelRBParams) : 300 < P.α * P.k := by
  have hlog3 : 0 < -Real.log (1 - P.p / 3) := by
    have := Real.log_neg (by linarith [P.hp1] : 0 < 1 - P.p / 3) (by linarith [P.hp0])
    linarith
  have hconv := neg_log_ge_three_mul P.p P.hp0 P.hp1
  have hden : 0 < (P.k : ℝ) * (-Real.log (1 - P.p / 3)) := mul_pos P.k_pos hlog3
  have hself : 100 * (-Real.log (1 - P.p)) / ((P.k : ℝ) * (-Real.log (1 - P.p / 3))) < P.α := by
    have hrew :
        100 * Real.log (1 - P.p) / ((P.k : ℝ) * Real.log (1 - P.p / 3)) =
          100 * (-Real.log (1 - P.p)) / ((P.k : ℝ) * (-Real.log (1 - P.p / 3))) := by
      have h1 : Real.log (1 - P.p / 3) ≠ 0 := by linarith
      have h2 : (P.k : ℝ) ≠ 0 := P.k_pos.ne'
      field_simp
    linarith [P.hα_self]
  have h300 : 300 / (P.k : ℝ) ≤ 100 * (-Real.log (1 - P.p)) /
      ((P.k : ℝ) * (-Real.log (1 - P.p / 3))) := by
    rw [div_le_div_iff₀ P.k_pos hden]
    nlinarith [P.k_pos]
  have hlt : 300 / (P.k : ℝ) < P.α := lt_of_le_of_lt h300 hself
  have := mul_lt_mul_of_pos_right hlt P.k_pos
  rwa [div_mul_cancel₀ _ P.k_pos.ne'] at this

/-- Consequence of the fourth bound of `de:alpha`: $\alpha r_{cr} k > 200 / p$. -/
theorem alpha_mul_rCr_mul_k_gt (P : ModelRBParams) : 200 / P.p < P.α * rCr P.p * P.k := by
  have h1mp3 : 0 < 1 - P.p / 3 := by linarith [P.hp1]
  have hlog3_pos : 0 < -Real.log (1 - P.p / 3) := by
    have := Real.log_neg h1mp3 (by linarith [P.hp0])
    linarith
  have hlog3_le : -Real.log (1 - P.p / 3) ≤ P.p / 2 := by
    have hinv_pos : 0 < (1 - P.p / 3)⁻¹ := inv_pos.mpr h1mp3
    have hle := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at hle
    have hfrac : (1 - P.p / 3)⁻¹ - 1 ≤ P.p / 2 := by
      rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ h1mp3]
      nlinarith [P.hp0, P.hp1]
    linarith
  have hden_pos : 0 < (P.k : ℝ) * (-Real.log (1 - P.p / 3)) := mul_pos P.k_pos hlog3_pos
  have hself :
      100 * (-Real.log (1 - P.p)) / ((P.k : ℝ) * (-Real.log (1 - P.p / 3))) < P.α := by
    have hrew :
        100 * Real.log (1 - P.p) / ((P.k : ℝ) * Real.log (1 - P.p / 3)) =
          100 * (-Real.log (1 - P.p)) / ((P.k : ℝ) * (-Real.log (1 - P.p / 3))) := by
      have h1 : Real.log (1 - P.p / 3) ≠ 0 := by linarith
      have h2 : (P.k : ℝ) ≠ 0 := P.k_pos.ne'
      field_simp
    linarith [P.hα_self]
  have hmul_self :
      100 * (-Real.log (1 - P.p)) < P.α * ((P.k : ℝ) * (-Real.log (1 - P.p / 3))) :=
    (div_lt_iff₀ hden_pos).mp hself
  have hbound : 100 * (-Real.log (1 - P.p)) < P.α * ((P.k : ℝ) * (P.p / 2)) := by
    refine lt_of_lt_of_le hmul_self ?_
    have hkp_nonneg : 0 ≤ P.α * (P.k : ℝ) := mul_nonneg P.alpha_pos.le P.k_pos.le
    nlinarith
  have hdiv := div_lt_div_of_pos_right hbound (mul_pos P.neg_log_one_sub_p_pos P.hp0)
  have hlog_ne : Real.log (1 - P.p) ≠ 0 := by linarith [P.neg_log_one_sub_p_pos]
  have hp_ne : P.p ≠ 0 := P.hp0.ne'
  have hL : 100 * (-Real.log (1 - P.p)) / (-Real.log (1 - P.p) * P.p) = 100 / P.p := by
    field_simp
  have hR : P.α * ((P.k : ℝ) * (P.p / 2)) / (-Real.log (1 - P.p) * P.p) =
      P.α * rCr P.p * P.k / 2 := by
    rw [rCr]
    field_simp
  rw [hL, hR] at hdiv
  have h200 : 2 * (100 / P.p) = 200 / P.p := by ring
  linarith

/-- Helper lower bound: `p + (1 - p) * log(1 - p) ≥ 0.153` for `1/2 ≤ p < 1`. -/
private theorem p_add_one_sub_p_mul_log_ge {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p < 1) :
    (153 : ℝ) / 1000 ≤ p + (1 - p) * Real.log (1 - p) := by
  have h1mp : 0 < 1 - p := by linarith
  have hconv : (1 - p) * Real.log (1 - p) ≥
      (1 / 2 : ℝ) * Real.log (1 / 2) + ((1 - p) - 1 / 2) * (Real.log (1 / 2) + 1) := by
    have hpos : 0 < (1 / 2 : ℝ) / (1 - p) := div_pos (by norm_num) h1mp
    have hle := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (by norm_num) h1mp.ne'] at hle
    have hmul := mul_le_mul_of_nonneg_left hle h1mp.le
    have hcancel : (1 - p) * ((1 / 2 : ℝ) / (1 - p) - 1) = 1 / 2 - (1 - p) := by
      field_simp [h1mp.ne']
    linarith
  have hlog2 : Real.log 2 < (694 : ℝ) / 1000 := by
    linarith [Real.log_two_lt_d9]
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [hlog_half] at hconv
  nlinarith

/-- Helper upper bound: `-log(1 - p/3) ≤ 41/100` for `0 < p < 1`. -/
private theorem neg_log_one_sub_third_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    -Real.log (1 - p / 3) ≤ (41 : ℝ) / 100 := by
  have h1 : (2 : ℝ) / 3 < 1 - p / 3 := by linarith
  have hle : Real.log (2 / 3 : ℝ) ≤ Real.log (1 - p / 3) :=
    Real.log_le_log (by norm_num) h1.le
  have hexp : (3 : ℝ) / 2 ≤ Real.exp ((41 : ℝ) / 100) := by
    have h4 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 41 / 100 by norm_num) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h4
    linarith
  have hlog32 : Real.log (3 / 2 : ℝ) ≤ (41 : ℝ) / 100 := by
    rw [← Real.log_exp ((41 : ℝ) / 100)]
    exact Real.log_le_log (by norm_num) hexp
  have hinv : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2 : ℝ) := by
    rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  linarith

/-- Key sharp bound: every `ModelRBParams` satisfying Eq. `de:alpha` has $\omega < -36$. -/
theorem omega_lt_neg_36 (P : ModelRBParams) : omega P.α P.p P.k < -36 := by
  have hlog3_pos : 0 < -Real.log (1 - P.p / 3) := by
    have := Real.log_neg (by linarith [P.hp1] : 0 < 1 - P.p / 3) (by linarith [P.hp0])
    linarith
  have hlog_ne : Real.log (1 - P.p) ≠ 0 := by linarith [P.neg_log_one_sub_p_pos]
  have hlog3_ne : Real.log (1 - P.p / 3) ≠ 0 := by linarith
  have hden_pos : 0 < (P.k : ℝ) * (-Real.log (1 - P.p / 3)) := mul_pos P.k_pos hlog3_pos
  have hself :
      100 * (-Real.log (1 - P.p)) / ((P.k : ℝ) * (-Real.log (1 - P.p / 3))) < P.α := by
    have hrew :
        100 * Real.log (1 - P.p) / ((P.k : ℝ) * Real.log (1 - P.p / 3)) =
          100 * (-Real.log (1 - P.p)) / ((P.k : ℝ) * (-Real.log (1 - P.p / 3))) := by
      have h2 : (P.k : ℝ) ≠ 0 := P.k_pos.ne'
      field_simp
    linarith [P.hα_self]
  have hpk_pos : 0 < P.p * P.k + Real.log (1 - P.p) := pk_add_log_pos P.hp0 P.hp1 P.hkp
  have hratio_gt :
      100 * (P.p * P.k + Real.log (1 - P.p)) / ((P.k : ℝ) * (-Real.log (1 - P.p / 3))) <
        P.α * (rCr P.p * P.p * P.k - 1) := by
    have hrew : rCr P.p * P.p * P.k - 1 =
        (P.p * P.k + Real.log (1 - P.p)) / (-Real.log (1 - P.p)) := by
      rw [rCr]
      field_simp
      ring
    rw [hrew]
    have hmul := mul_lt_mul_of_pos_right hself (div_pos hpk_pos P.neg_log_one_sub_p_pos)
    have hsimp :
        100 * (-Real.log (1 - P.p)) / ((P.k : ℝ) * (-Real.log (1 - P.p / 3))) *
            ((P.p * P.k + Real.log (1 - P.p)) / (-Real.log (1 - P.p))) =
          100 * (P.p * P.k + Real.log (1 - P.p)) / ((P.k : ℝ) * (-Real.log (1 - P.p / 3))) := by
      have hk_ne : (P.k : ℝ) ≠ 0 := P.k_pos.ne'
      field_simp
    linarith [hmul, hsimp]
  have h37 : (37 : ℝ) ≤
      100 * (P.p * P.k + Real.log (1 - P.p)) / ((P.k : ℝ) * (-Real.log (1 - P.p / 3))) := by
    rw [le_div_iff₀ hden_pos]
    by_cases hp : P.p ≤ 1 / 2
    · have hconc : (-2 * Real.log 2) * P.p ≤ Real.log (1 - P.p) := by
        have hge := strictConcaveOn_log_Ioi.concaveOn.2
          (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
          (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1 / 2))
          (show 0 ≤ 1 - 2 * P.p by linarith) (show 0 ≤ 2 * P.p by linarith [P.hp0])
          (by ring)
        simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add,
          show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hge
        have hrew : (1 - 2 * P.p) * 1 + 2 * P.p * (2 : ℝ)⁻¹ = 1 - P.p := by ring
        rw [hrew] at hge
        linarith
      have hlog2 : Real.log 2 < (694 : ℝ) / 1000 := by linarith [Real.log_two_lt_d9]
      have hlog3_ub : -Real.log (1 - P.p / 3) ≤ (2 : ℝ) / 5 * P.p := by
        have h1mp3 : (5 : ℝ) / 6 ≤ 1 - P.p / 3 := by linarith
        have hpos : 0 < (1 - P.p / 3)⁻¹ := inv_pos.mpr (by linarith)
        have hle := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_inv] at hle
        have hfrac : (1 - P.p / 3)⁻¹ - 1 ≤ (2 : ℝ) / 5 * P.p := by
          rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ (by linarith : 0 < 1 - P.p / 3)]
          nlinarith [P.hp0]
        linarith
      have hk2 : (2 : ℝ) ≤ P.k := by exact_mod_cast P.hk
      have hmain : (306 : ℝ) / 10 * (P.p * P.k) ≤ 100 * (P.p * P.k + Real.log (1 - P.p)) := by
        nlinarith [P.hp0, hk2]
      have hbound : 37 * ((P.k : ℝ) * (-Real.log (1 - P.p / 3))) ≤
          37 * ((P.k : ℝ) * ((2 : ℝ) / 5 * P.p)) := by
        nlinarith [P.k_pos]
      linarith
    · push Not at hp
      have h153 := p_add_one_sub_p_mul_log_ge hp.le P.hp1
      have h41 := neg_log_one_sub_third_le P.hp0 P.hp1
      have hlog_neg : Real.log (1 - P.p) < 0 :=
        Real.log_neg (by linarith [P.hp1]) (by linarith [P.hp0])
      have h1k : 1 / (P.k : ℝ) ≤ 1 - P.p := by
        have := (div_le_iff₀ (show (0 : ℝ) < 1 - P.p by linarith [P.hp1])).mp P.hkp
        rw [div_le_iff₀ P.k_pos]
        linarith
      have hdiv_ge : (1 - P.p) * Real.log (1 - P.p) ≤ Real.log (1 - P.p) / (P.k : ℝ) := by
        have hmul' := mul_le_mul_of_nonpos_right h1k hlog_neg.le
        have hrew : 1 / (P.k : ℝ) * Real.log (1 - P.p) = Real.log (1 - P.p) / (P.k : ℝ) := by
          ring
        linarith
      have hpk_ge : (153 : ℝ) / 1000 * (P.k : ℝ) ≤ P.p * P.k + Real.log (1 - P.p) := by
        have hsum : (153 : ℝ) / 1000 ≤ P.p + Real.log (1 - P.p) / (P.k : ℝ) := by linarith
        have := mul_le_mul_of_nonneg_right hsum P.k_pos.le
        have hrew : (P.p + Real.log (1 - P.p) / (P.k : ℝ)) * (P.k : ℝ) =
            P.p * P.k + Real.log (1 - P.p) := by
          field_simp [P.k_pos.ne']
        linarith
      nlinarith [P.k_pos]
  unfold omega
  linarith

end ModelRBParams

/-- Concrete unconditional non-vacuity witness for `ModelRBParams`: `k = 2`, `p = 1/2`, `α = 200`
satisfies all standing Section 2 assumptions (`de:alpha`). -/
theorem modelRBParams_nonvacuous :
    ∃ P : ModelRBParams, P.k = 2 ∧ P.p = 1 / 2 ∧ P.α = 200 := by
  have hlog2_lb : (69 : ℝ) / 100 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_ub : Real.log 2 < (7 : ℝ) / 10 := by linarith [Real.log_two_lt_d9]
  have hlog_half : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
  have hlog65 : (182 : ℝ) / 1000 < Real.log (6 / 5 : ℝ) := by
    have hexp_lt : Real.exp ((182 : ℝ) / 1000) < (6 : ℝ) / 5 := by
      have h := Real.exp_bound (x := (182 : ℝ) / 1000) (by norm_num) (n := 4) (by decide)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      have h1 := (abs_le.mp h).2
      norm_num at h1
      linarith
    rw [← Real.log_exp ((182 : ℝ) / 1000)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hlog56 : Real.log (1 - (1 / 2 : ℝ) / 3) = -Real.log (6 / 5 : ℝ) := by
    rw [show (1 : ℝ) - (1 / 2 : ℝ) / 3 = (6 / 5 : ℝ)⁻¹ by norm_num, Real.log_inv]
  refine ⟨{
    k := 2
    p := 1 / 2
    α := 200
    hk := le_rfl
    hp0 := by norm_num
    hp1 := by norm_num
    hkp := by norm_num
    hα1 := by norm_num
    hω := by
      unfold omega rCr
      rw [hlog_half]
      have hneg : -(-Real.log 2) = Real.log 2 := by ring
      rw [hneg]
      have hdiv : 1 / Real.log 2 * (1 / 2) * (2 : ℕ) = 1 / Real.log 2 := by push_cast; ring
      rw [hdiv]
      have h1 : (1 : ℝ) / Real.log 2 > 10 / 7 := by
        rw [gt_iff_lt, div_lt_div_iff₀ (by norm_num) (by linarith)]
        linarith
      linarith
    hα_deg := by
      rw [hlog_half]
      norm_num
      linarith
    hα_self := by
      rw [hlog_half, hlog56]
      have hrew : 100 * -Real.log 2 / ((2 : ℕ) * -Real.log (6 / 5 : ℝ)) =
          50 * Real.log 2 / Real.log (6 / 5 : ℝ) := by
        have hne : Real.log (6 / 5 : ℝ) ≠ 0 := by linarith
        push_cast
        field_simp
        ring
      rw [hrew, div_lt_iff₀ (by linarith)]
      linarith
  }, rfl, rfl, rfl⟩

end Papers.arxiv_2302_09512
