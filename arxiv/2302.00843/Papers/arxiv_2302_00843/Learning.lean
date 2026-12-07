module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Timothy Bennett, "Computational Dualism and Objective Superintelligence",
arXiv:2302.00843 (v7), https://arxiv.org/abs/2302.00843 (DOI: 10.1007/978-3-031-65572-2_3).
Original paper copyright (c) 2023 Michael Timothy Bennett, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2302_00843.Tasks

/-!
# Weakness Proxy, Generalisation, and Sample Efficiency (`arXiv:2302.00843`)

Formalization of proxies, generalisation, learning, uniform generalisation probability over
tasks, sample efficiency, and the combinatorial characterization of optimal proxies from Section 2
of Michael Timothy Bennett, *Computational Dualism and Objective Superintelligence*
(`arXiv:2302.00843v7`, <https://arxiv.org/abs/2302.00843>).

Given an abstraction-layer vocabulary `v : Set (Set Φ)`, the weakness proxy
`weaknessProxy v l₁ l₂` compares the cardinality of statement extensions
`(stmtExt v l₁).encard < (stmtExt v l₂).encard`, while `dualWeaknessProxy v l₁ l₂` reverses the
comparison (`weaknessProxy v l₂ l₁`). A statement `l` generalises to a task `α`
(`Generalises v l α`) iff `l ∈ correctPolicies v α`, and `LearnsFrom v lt α ω π` holds when `π`
is maximal in `correctPolicies v α` under `lt` (`IsMaximalUnder`) and `π ∈ correctPolicies v ω`.

Under a finite vocabulary `v`, a statement `l ∈ language v` generalises to `α ∈ taskSet v` iff
`α.inputs ⊂ language v`, `¬ (α.inputs ⊆ stmtExt v l)`, and
`α.correctOutputs = setExt v α.inputs ∩ stmtExt v l`. Consequently, `(generalisingTasks v l).ncard`
equals `0` when `stmtExt v l = language v` and
`(2 ^ (language v).ncard - 1) - 2 ^ (stmtExt v l).ncard` when `stmtExt v l ⊂ language v`. Thus
`genProbOrder v` agrees on `language v` with `dualWeaknessProxy v`, giving
`sampleEfficiencyError v (dualWeaknessProxy v) = 0` and optimality of `dualWeaknessProxy v`,
whereas `weaknessProxy v` has strictly larger sample-efficiency error on `Φ = Bool` with
`v = Set.univ`. Moreover, for any `α ∈ taskSet v`, any two correct policies
`π₁, π₂ ∈ correctPolicies v α` generalise to the same number of parent tasks `ω ∈ taskSet v` with
`IsChild α ω`.

## Main declarations

* `Papers.arxiv_2302_00843.weaknessProxy`, `Papers.arxiv_2302_00843.dualWeaknessProxy`,
  `Papers.arxiv_2302_00843.instIsStrictOrderWeaknessProxy`,
  `Papers.arxiv_2302_00843.weaknessProxy_of_isCompletion`:
  the weakness and dual weakness proxies and their strict-order properties.
* `Papers.arxiv_2302_00843.Generalises`, `Papers.arxiv_2302_00843.IsMaximalUnder`,
  `Papers.arxiv_2302_00843.LearnsFrom`,
  `Papers.arxiv_2302_00843.exists_maximal_weaknessProxy`:
  generalisation, proxy maximality, learning from a task, and existence of weakness-maximal
  correct policies under finite vocabularies.
* `Papers.arxiv_2302_00843.generalisingTasks`, `Papers.arxiv_2302_00843.genProbOrder`,
  `Papers.arxiv_2302_00843.genProb`, `Papers.arxiv_2302_00843.genUniformPMF`,
  `Papers.arxiv_2302_00843.genProbOrder_iff_genProb_lt`,
  `Papers.arxiv_2302_00843.genProbOrder_iff_pmf_lt`:
  generalising task sets, uniform distribution over `taskSet v`, and the generalisation-probability
  order.
* `Papers.arxiv_2302_00843.proxyInd`, `Papers.arxiv_2302_00843.sampleEfficiencyError`,
  `Papers.arxiv_2302_00843.MoreSampleEfficient`,
  `Papers.arxiv_2302_00843.moreSampleEfficient_iff_sum_sub_lt_zero`:
  proxy indicator, sample-efficiency error, and the sample-efficiency comparison.
* `Papers.arxiv_2302_00843.ncard_generalisingTasks_eq_zero_of_eq`,
  `Papers.arxiv_2302_00843.ncard_generalisingTasks_eq_of_ssubset`,
  `Papers.arxiv_2302_00843.genProbOrder_iff_dualWeaknessProxy`,
  `Papers.arxiv_2302_00843.sampleEfficiencyError_dualWeaknessProxy`,
  `Papers.arxiv_2302_00843.not_exists_moreSampleEfficient_than_dualWeakness`,
  `Papers.arxiv_2302_00843.exists_moreSampleEfficient_than_weaknessProxy`,
  `Papers.arxiv_2302_00843.ncard_parent_tasks_generalising_eq`,
  `Papers.arxiv_2302_00843.exampleLearning_witness`:
  exact combinatorial counts, coincidence of `genProbOrder v` with `dualWeaknessProxy v`,
  optimality of `dualWeaknessProxy v`, counterexample for `weaknessProxy v`, parent-task
  invariance, and concrete witness on `Fin 3`.

## Source correspondence

* Section 2, Definition 5 (`\label{learning}`, `main.tex` lines 234–248):
  `Papers.arxiv_2302_00843.weaknessProxy`, `Papers.arxiv_2302_00843.dualWeaknessProxy`,
  `Papers.arxiv_2302_00843.Generalises`, `Papers.arxiv_2302_00843.IsMaximalUnder`,
  `Papers.arxiv_2302_00843.LearnsFrom`, `Papers.arxiv_2302_00843.generalisingTasks`,
  `Papers.arxiv_2302_00843.genProbOrder`, `Papers.arxiv_2302_00843.genProb`,
  `Papers.arxiv_2302_00843.genUniformPMF`, `Papers.arxiv_2302_00843.proxyInd`,
  `Papers.arxiv_2302_00843.sampleEfficiencyError`,
  `Papers.arxiv_2302_00843.MoreSampleEfficient`,
  `Papers.arxiv_2302_00843.ncard_generalisingTasks_eq_zero_of_eq`,
  `Papers.arxiv_2302_00843.ncard_generalisingTasks_eq_of_ssubset`,
  `Papers.arxiv_2302_00843.genProbOrder_iff_dualWeaknessProxy`,
  `Papers.arxiv_2302_00843.sampleEfficiencyError_dualWeaknessProxy`,
  `Papers.arxiv_2302_00843.not_exists_moreSampleEfficient_than_dualWeakness`,
  `Papers.arxiv_2302_00843.exists_moreSampleEfficient_than_weaknessProxy`,
  `Papers.arxiv_2302_00843.ncard_parent_tasks_generalising_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2302_00843

universe u

section WeaknessProxy

variable {Φ : Type u}

/-- The *weakness proxy* `<_w` on statements in vocabulary `v`: `weaknessProxy v l₁ l₂` holds iff
`(stmtExt v l₁).encard < (stmtExt v l₂).encard`. -/
def weaknessProxy (v : Set (Set Φ)) (l₁ l₂ : Set (Set Φ)) : Prop :=
  (stmtExt v l₁).encard < (stmtExt v l₂).encard

/-- Definitional unfolding of `weaknessProxy`. -/
theorem weaknessProxy_def (v : Set (Set Φ)) (l₁ l₂ : Set (Set Φ)) :
    weaknessProxy v l₁ l₂ = ((stmtExt v l₁).encard < (stmtExt v l₂).encard) := rfl

/-- Characterization of `weaknessProxy v l₁ l₂`. -/
@[simp, grind =]
theorem weaknessProxy_iff {v : Set (Set Φ)} {l₁ l₂ : Set (Set Φ)} :
    weaknessProxy v l₁ l₂ ↔ (stmtExt v l₁).encard < (stmtExt v l₂).encard := Iff.rfl

/-- Under a finite vocabulary `v`, `weaknessProxy v l₁ l₂` is equivalent to strict inequality of
natural-number cardinalities `(stmtExt v l₁).ncard < (stmtExt v l₂).ncard`. -/
theorem weaknessProxy_iff_ncard {v : Set (Set Φ)} (hv : v.Finite)
    {l₁ l₂ : Set (Set Φ)} :
    weaknessProxy v l₁ l₂ ↔ (stmtExt v l₁).ncard < (stmtExt v l₂).ncard := by
  rw [weaknessProxy_iff, ← (stmtExt_finite hv l₁).cast_ncard_eq,
    ← (stmtExt_finite hv l₂).cast_ncard_eq, Nat.cast_lt]

/-- The weakness proxy is irreflexive. -/
theorem weaknessProxy_irrefl (v : Set (Set Φ)) (l : Set (Set Φ)) :
    ¬ weaknessProxy v l l :=
  lt_irrefl _

/-- The weakness proxy is transitive. -/
theorem weaknessProxy_trans {v : Set (Set Φ)} {l₁ l₂ l₃ : Set (Set Φ)}
    (h₁₂ : weaknessProxy v l₁ l₂) (h₂₃ : weaknessProxy v l₂ l₃) :
    weaknessProxy v l₁ l₃ :=
  lt_trans h₁₂ h₂₃

/-- The weakness proxy is asymmetric. -/
theorem weaknessProxy_asymm {v : Set (Set Φ)} {l₁ l₂ : Set (Set Φ)}
    (h : weaknessProxy v l₁ l₂) : ¬ weaknessProxy v l₂ l₁ :=
  lt_asymm h

/-- `weaknessProxy v` is a strict partial order on `Set (Set Φ)`. -/
instance instIsStrictOrderWeaknessProxy (v : Set (Set Φ)) :
    IsStrictOrder (Set (Set Φ)) (weaknessProxy v) where
  irrefl := weaknessProxy_irrefl v
  trans _ _ _ := weaknessProxy_trans

/-- Under a finite vocabulary `v`, if `y` is a strict completion of `x`, then `x` is strictly
weaker than `y` (`weaknessProxy v y x`). -/
theorem weaknessProxy_of_isCompletion {v : Set (Set Φ)} (hv : v.Finite)
    {x y : Set (Set Φ)} (hcomp : IsCompletion v x y) (hne : x ≠ y) :
    weaknessProxy v y x :=
  (weaknessProxy_iff_ncard hv).mpr (ncard_stmtExt_lt_of_isCompletion hv hcomp hne)

/-- The *dual weakness proxy* on statements in vocabulary `v`: `dualWeaknessProxy v l₁ l₂` holds
iff `weaknessProxy v l₂ l₁`, i.e., `(stmtExt v l₂).encard < (stmtExt v l₁).encard`. -/
def dualWeaknessProxy (v : Set (Set Φ)) (l₁ l₂ : Set (Set Φ)) : Prop :=
  weaknessProxy v l₂ l₁

/-- Definitional unfolding of `dualWeaknessProxy`. -/
theorem dualWeaknessProxy_def (v : Set (Set Φ)) (l₁ l₂ : Set (Set Φ)) :
    dualWeaknessProxy v l₁ l₂ = weaknessProxy v l₂ l₁ := rfl

/-- Characterization of `dualWeaknessProxy v l₁ l₂`. -/
@[simp, grind =]
theorem dualWeaknessProxy_iff {v : Set (Set Φ)} {l₁ l₂ : Set (Set Φ)} :
    dualWeaknessProxy v l₁ l₂ ↔ (stmtExt v l₂).encard < (stmtExt v l₁).encard := Iff.rfl

/-- Under a finite vocabulary `v`, `dualWeaknessProxy v l₁ l₂` is equivalent to
`(stmtExt v l₂).ncard < (stmtExt v l₁).ncard`. -/
theorem dualWeaknessProxy_iff_ncard {v : Set (Set Φ)} (hv : v.Finite)
    {l₁ l₂ : Set (Set Φ)} :
    dualWeaknessProxy v l₁ l₂ ↔ (stmtExt v l₂).ncard < (stmtExt v l₁).ncard :=
  weaknessProxy_iff_ncard hv

/-- The dual weakness proxy is irreflexive. -/
theorem dualWeaknessProxy_irrefl (v : Set (Set Φ)) (l : Set (Set Φ)) :
    ¬ dualWeaknessProxy v l l :=
  weaknessProxy_irrefl v l

/-- The dual weakness proxy is transitive. -/
theorem dualWeaknessProxy_trans {v : Set (Set Φ)} {l₁ l₂ l₃ : Set (Set Φ)}
    (h₁₂ : dualWeaknessProxy v l₁ l₂) (h₂₃ : dualWeaknessProxy v l₂ l₃) :
    dualWeaknessProxy v l₁ l₃ :=
  weaknessProxy_trans h₂₃ h₁₂

/-- The dual weakness proxy is asymmetric. -/
theorem dualWeaknessProxy_asymm {v : Set (Set Φ)} {l₁ l₂ : Set (Set Φ)}
    (h : dualWeaknessProxy v l₁ l₂) : ¬ dualWeaknessProxy v l₂ l₁ :=
  weaknessProxy_asymm h

/-- `dualWeaknessProxy v` is a strict partial order on `Set (Set Φ)`. -/
instance instIsStrictOrderDualWeaknessProxy (v : Set (Set Φ)) :
    IsStrictOrder (Set (Set Φ)) (dualWeaknessProxy v) where
  irrefl := dualWeaknessProxy_irrefl v
  trans _ _ _ := dualWeaknessProxy_trans

end WeaknessProxy

section Learning

variable {Φ : Type u}

/-- A statement `l` *generalises* to a `v`-task `α` iff `l ∈ correctPolicies v α`. -/
def Generalises (v : Set (Set Φ)) (l : Set (Set Φ)) (α : Task Φ) : Prop :=
  l ∈ correctPolicies v α

/-- Definitional unfolding of `Generalises`. -/
theorem generalises_def (v : Set (Set Φ)) (l : Set (Set Φ)) (α : Task Φ) :
    Generalises v l α = (l ∈ correctPolicies v α) := rfl

/-- Characterization of `Generalises v l α`. -/
@[simp, grind =]
theorem generalises_iff {v : Set (Set Φ)} {l : Set (Set Φ)} {α : Task Φ} :
    Generalises v l α ↔ l ∈ correctPolicies v α := Iff.rfl

/-- A statement `π` *maximises* a binary relation `lt` on a set `S` of statements iff `π ∈ S` and
there is no `π' ∈ S` with `lt π π'`. -/
def IsMaximalUnder (lt : Set (Set Φ) → Set (Set Φ) → Prop)
    (S : Set (Set (Set Φ))) (π : Set (Set Φ)) : Prop :=
  π ∈ S ∧ ∀ π' ∈ S, ¬ lt π π'

/-- Definitional unfolding of `IsMaximalUnder`. -/
theorem isMaximalUnder_def (lt : Set (Set Φ) → Set (Set Φ) → Prop)
    (S : Set (Set (Set Φ))) (π : Set (Set Φ)) :
    IsMaximalUnder lt S π = (π ∈ S ∧ ∀ π' ∈ S, ¬ lt π π') := rfl

/-- Characterization of `IsMaximalUnder lt S π`. -/
@[simp, grind =]
theorem isMaximalUnder_iff {lt : Set (Set Φ) → Set (Set Φ) → Prop}
    {S : Set (Set (Set Φ))} {π : Set (Set Φ)} :
    IsMaximalUnder lt S π ↔ π ∈ S ∧ ∀ π' ∈ S, ¬ lt π π' := Iff.rfl

/-- Policy `π` *learns* task `ω` from task `α` under proxy `lt` in vocabulary `v` iff `π` maximises
`lt` among `correctPolicies v α` and `π ∈ correctPolicies v ω`. -/
def LearnsFrom (v : Set (Set Φ)) (lt : Set (Set Φ) → Set (Set Φ) → Prop)
    (α ω : Task Φ) (π : Set (Set Φ)) : Prop :=
  IsMaximalUnder lt (correctPolicies v α) π ∧ π ∈ correctPolicies v ω

/-- Definitional unfolding of `LearnsFrom`. -/
theorem learnsFrom_def (v : Set (Set Φ)) (lt : Set (Set Φ) → Set (Set Φ) → Prop)
    (α ω : Task Φ) (π : Set (Set Φ)) :
    LearnsFrom v lt α ω π =
      (IsMaximalUnder lt (correctPolicies v α) π ∧ π ∈ correctPolicies v ω) := rfl

/-- Characterization of `LearnsFrom v lt α ω π`. -/
@[simp, grind =]
theorem learnsFrom_iff {v : Set (Set Φ)} {lt : Set (Set Φ) → Set (Set Φ) → Prop}
    {α ω : Task Φ} {π : Set (Set Φ)} :
    LearnsFrom v lt α ω π ↔
      IsMaximalUnder lt (correctPolicies v α) π ∧ π ∈ correctPolicies v ω := Iff.rfl

/-- Under a finite vocabulary `v`, every task `α` with a nonempty set of correct policies admits a
policy maximising `weaknessProxy v` in `correctPolicies v α`. -/
theorem exists_maximal_weaknessProxy {v : Set (Set Φ)} (hv : v.Finite) {α : Task Φ}
    (hne : (correctPolicies v α).Nonempty) :
    ∃ π, IsMaximalUnder (weaknessProxy v) (correctPolicies v α) π := by
  classical
  have hfin := correctPolicies_finite hv α
  obtain ⟨π, hπ_mem, hπ_max⟩ :=
    hfin.toFinset.exists_max_image (fun p ↦ (stmtExt v p).ncard)
      (hfin.toFinset_nonempty.mpr hne)
  refine ⟨π, hfin.mem_toFinset.mp hπ_mem, fun π' hπ' hlt ↦ ?_⟩
  have hle : (stmtExt v π').ncard ≤ (stmtExt v π).ncard :=
    hπ_max π' (hfin.mem_toFinset.mpr hπ')
  exact absurd ((weaknessProxy_iff_ncard hv).mp hlt) (not_lt.mpr hle)

/-- Under a finite vocabulary `v`, every task `α` with a nonempty set of correct policies admits a
policy maximising `dualWeaknessProxy v` in `correctPolicies v α`. -/
theorem exists_maximal_dualWeaknessProxy {v : Set (Set Φ)} (hv : v.Finite) {α : Task Φ}
    (hne : (correctPolicies v α).Nonempty) :
    ∃ π, IsMaximalUnder (dualWeaknessProxy v) (correctPolicies v α) π := by
  classical
  have hfin := correctPolicies_finite hv α
  obtain ⟨π, hπ_mem, hπ_min⟩ :=
    hfin.toFinset.exists_min_image (fun p ↦ (stmtExt v p).ncard)
      (hfin.toFinset_nonempty.mpr hne)
  refine ⟨π, hfin.mem_toFinset.mp hπ_mem, fun π' hπ' hlt ↦ ?_⟩
  have hle : (stmtExt v π).ncard ≤ (stmtExt v π').ncard :=
    hπ_min π' (hfin.mem_toFinset.mpr hπ')
  exact absurd ((dualWeaknessProxy_iff_ncard hv).mp hlt) (not_lt.mpr hle)

end Learning

section GeneralisationProbability

variable {Φ : Type u}

/-- The set of all valid `v`-tasks in `taskSet v` to which statement `l` generalises. -/
def generalisingTasks (v : Set (Set Φ)) (l : Set (Set Φ)) : Set (Task Φ) :=
  {α ∈ taskSet v | Generalises v l α}

/-- Definitional unfolding of `generalisingTasks`. -/
theorem generalisingTasks_def (v : Set (Set Φ)) (l : Set (Set Φ)) :
    generalisingTasks v l = {α ∈ taskSet v | Generalises v l α} := rfl

/-- Membership characterization for `generalisingTasks v l`. -/
@[simp, grind =]
theorem mem_generalisingTasks_iff {v : Set (Set Φ)} {l : Set (Set Φ)} {α : Task Φ} :
    α ∈ generalisingTasks v l ↔ α ∈ taskSet v ∧ Generalises v l α := Iff.rfl

/-- Every task in `generalisingTasks v l` belongs to `taskSet v`. -/
theorem generalisingTasks_subset_taskSet (v : Set (Set Φ)) (l : Set (Set Φ)) :
    generalisingTasks v l ⊆ taskSet v :=
  fun _ h ↦ h.1

/-- Under a finite vocabulary `v`, `generalisingTasks v l` is finite. -/
theorem generalisingTasks_finite {v : Set (Set Φ)} (hv : v.Finite) (l : Set (Set Φ)) :
    (generalisingTasks v l).Finite :=
  (taskSet_finite hv).subset (generalisingTasks_subset_taskSet v l)

/-- The *generalisation-probability order* `<_g` on statements in vocabulary `v`:
`genProbOrder v l₁ l₂` holds iff `(generalisingTasks v l₁).ncard < (generalisingTasks v l₂).ncard`.
-/
noncomputable def genProbOrder (v : Set (Set Φ)) (l₁ l₂ : Set (Set Φ)) : Prop :=
  (generalisingTasks v l₁).ncard < (generalisingTasks v l₂).ncard

/-- Definitional unfolding of `genProbOrder`. -/
theorem genProbOrder_def (v : Set (Set Φ)) (l₁ l₂ : Set (Set Φ)) :
    genProbOrder v l₁ l₂ =
      ((generalisingTasks v l₁).ncard < (generalisingTasks v l₂).ncard) := rfl

/-- Characterization of `genProbOrder v l₁ l₂`. -/
@[simp, grind =]
theorem genProbOrder_iff {v : Set (Set Φ)} {l₁ l₂ : Set (Set Φ)} :
    genProbOrder v l₁ l₂ ↔
      (generalisingTasks v l₁).ncard < (generalisingTasks v l₂).ncard := Iff.rfl

/-- The empirical generalisation probability of statement `l` over `taskSet v` as a rational
ratio `(generalisingTasks v l).ncard / (taskSet v).ncard`. -/
noncomputable def genProb (v : Set (Set Φ)) (l : Set (Set Φ)) : ℚ :=
  ((generalisingTasks v l).ncard : ℚ) / ((taskSet v).ncard : ℚ)

/-- Definitional unfolding of `genProb`. -/
theorem genProb_def (v : Set (Set Φ)) (l : Set (Set Φ)) :
    genProb v l = ((generalisingTasks v l).ncard : ℚ) / ((taskSet v).ncard : ℚ) := rfl

/-- Under a finite vocabulary `v` with `(taskSet v).Nonempty`, `genProbOrder v l₁ l₂` holds iff
`genProb v l₁ < genProb v l₂`. -/
theorem genProbOrder_iff_genProb_lt {v : Set (Set Φ)} (hv : v.Finite)
    (hne : (taskSet v).Nonempty) {l₁ l₂ : Set (Set Φ)} :
    genProbOrder v l₁ l₂ ↔ genProb v l₁ < genProb v l₂ := by
  have hpos : (0 : ℚ) < ((taskSet v).ncard : ℚ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos (taskSet_finite hv)).mpr hne)
  rw [genProbOrder_iff, genProb, genProb, div_lt_div_iff_of_pos_right hpos, Nat.cast_lt]

/-- The uniform probability mass function over `taskSet v` for a finite vocabulary `v` with
`(taskSet v).Nonempty`. -/
noncomputable def genUniformPMF {v : Set (Set Φ)} (hv : v.Finite)
    (hne : (taskSet v).Nonempty) : PMF (Task Φ) :=
  let s := (taskSet_finite hv).toFinset
  have hs_ne : s.Nonempty := (taskSet_finite hv).toFinset_nonempty.mpr hne
  PMF.ofFinset
    (fun α ↦ @ite ENNReal (α ∈ s) (Classical.propDecidable _) (s.card : ENNReal)⁻¹ 0)
    s
    (by
      have hsum : (∑ α ∈ s, @ite ENNReal (α ∈ s) (Classical.propDecidable _)
          (s.card : ENNReal)⁻¹ 0) = ∑ _ ∈ s, (s.card : ENNReal)⁻¹ := by
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        exact (@ite_eq_left_iff ENNReal (α ∈ s) (Classical.propDecidable _)
          (s.card : ENNReal)⁻¹ 0).mpr fun hnot ↦ False.elim (hnot hα)
      rw [hsum, Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs_ne.card_pos.ne')
          (ENNReal.natCast_ne_top s.card)])
    (fun α hα ↦ (@ite_eq_right_iff ENNReal (α ∈ s) (Classical.propDecidable _)
      (s.card : ENNReal)⁻¹ 0).mpr fun hmem ↦ False.elim (hα hmem))

/-- Pointwise evaluation of `genUniformPMF hv hne`. -/
@[simp]
theorem genUniformPMF_apply {v : Set (Set Φ)} (hv : v.Finite)
    (hne : (taskSet v).Nonempty) (α : Task Φ) :
    genUniformPMF hv hne α =
      @ite ENNReal (α ∈ taskSet v) (Classical.propDecidable _)
        ((taskSet v).ncard : ENNReal)⁻¹ 0 := by
  have hmem : α ∈ (taskSet_finite hv).toFinset ↔ α ∈ taskSet v :=
    (taskSet_finite hv).mem_toFinset
  have hcard : (taskSet_finite hv).toFinset.card = (taskSet v).ncard :=
    (Set.ncard_eq_toFinset_card (taskSet v) (taskSet_finite hv)).symm
  change @ite ENNReal (α ∈ (taskSet_finite hv).toFinset) (Classical.propDecidable _)
      ((taskSet_finite hv).toFinset.card : ENNReal)⁻¹ 0 =
    @ite ENNReal (α ∈ taskSet v) (Classical.propDecidable _)
      ((taskSet v).ncard : ENNReal)⁻¹ 0
  rw [hcard]
  by_cases hα : α ∈ taskSet v
  · rw [(@ite_eq_left_iff ENNReal _ (Classical.propDecidable _) _ _).mpr
        (fun h ↦ False.elim (h (hmem.mpr hα))),
      (@ite_eq_left_iff ENNReal _ (Classical.propDecidable _) _ _).mpr
        (fun h ↦ False.elim (h hα))]
  · rw [(@ite_eq_right_iff ENNReal _ (Classical.propDecidable _) _ _).mpr
        (fun h ↦ False.elim (hα (hmem.mp h))),
      (@ite_eq_right_iff ENNReal _ (Classical.propDecidable _) _ _).mpr
        (fun h ↦ False.elim (hα h))]

/-- The support of `genUniformPMF hv hne` is `taskSet v`. -/
@[simp]
theorem support_genUniformPMF {v : Set (Set Φ)} (hv : v.Finite)
    (hne : (taskSet v).Nonempty) :
    (genUniformPMF hv hne).support = taskSet v := by
  ext α
  rw [PMF.mem_support_iff, genUniformPMF_apply hv hne α]
  by_cases hα : α ∈ taskSet v
  · rw [(@ite_eq_left_iff ENNReal _ (Classical.propDecidable _) _ _).mpr
      (fun h ↦ False.elim (h hα))]
    simp [hα, ENNReal.natCast_ne_top]
  · rw [(@ite_eq_right_iff ENNReal _ (Classical.propDecidable _) _ _).mpr
      (fun h ↦ False.elim (hα h))]
    simp [hα]

/-- Under `genUniformPMF hv hne`, the outer measure of `generalisingTasks v l` equals the ratio
`(generalisingTasks v l).ncard / (taskSet v).ncard`. -/
theorem toOuterMeasure_genUniformPMF_generalisingTasks {v : Set (Set Φ)}
    (hv : v.Finite) (hne : (taskSet v).Nonempty) (l : Set (Set Φ)) :
    (genUniformPMF hv hne).toOuterMeasure (generalisingTasks v l) =
      ((generalisingTasks v l).ncard : ENNReal) / ((taskSet v).ncard : ENNReal) := by
  classical
  have hfin := generalisingTasks_finite hv l
  have hcard : (generalisingTasks v l).ncard = hfin.toFinset.card :=
    Set.ncard_eq_toFinset_card (generalisingTasks v l) hfin
  rw [hcard]
  conv_lhs => rw [← hfin.coe_toFinset, PMF.toOuterMeasure_apply_finset]
  have hsum : ∑ α ∈ hfin.toFinset, genUniformPMF hv hne α =
      ∑ _ ∈ hfin.toFinset, ((taskSet v).ncard : ENNReal)⁻¹ := by
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have htask : α ∈ taskSet v :=
      generalisingTasks_subset_taskSet v l (hfin.mem_toFinset.mp hα)
    rw [genUniformPMF_apply hv hne α]
    exact (@ite_eq_left_iff ENNReal _ (Classical.propDecidable _) _ _).mpr
      (fun h ↦ False.elim (h htask))
  rw [hsum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Under a finite vocabulary `v` with `(taskSet v).Nonempty`, `genProbOrder v l₁ l₂` holds iff
`generalisingTasks v l₁` has strictly smaller probability mass than `generalisingTasks v l₂` under
`genUniformPMF hv hne`. -/
theorem genProbOrder_iff_pmf_lt {v : Set (Set Φ)} (hv : v.Finite)
    (hne : (taskSet v).Nonempty) {l₁ l₂ : Set (Set Φ)} :
    genProbOrder v l₁ l₂ ↔
      (genUniformPMF hv hne).toOuterMeasure (generalisingTasks v l₁) <
        (genUniformPMF hv hne).toOuterMeasure (generalisingTasks v l₂) := by
  have hpos : 0 < (taskSet v).ncard := (Set.ncard_pos (taskSet_finite hv)).mpr hne
  have hne0 : (((taskSet v).ncard : ENNReal)⁻¹) ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hnetop : (((taskSet v).ncard : ENNReal)⁻¹) ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hpos.ne')
  rw [toOuterMeasure_genUniformPMF_generalisingTasks hv hne l₁,
    toOuterMeasure_genUniformPMF_generalisingTasks hv hne l₂,
    div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_lt_mul_iff_left hne0 hnetop,
    Nat.cast_lt, genProbOrder_iff]

end GeneralisationProbability

section SampleEfficiency

variable {Φ : Type u}

/-- Integer indicator of a binary relation `lt` on pairs of statements (`1` if `lt l₁ l₂`,
else `0`). -/
noncomputable def proxyInd (lt : Set (Set Φ) → Set (Set Φ) → Prop)
    (l₁ l₂ : Set (Set Φ)) : ℤ :=
  @ite ℤ (lt l₁ l₂) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `proxyInd`. -/
theorem proxyInd_def (lt : Set (Set Φ) → Set (Set Φ) → Prop)
    (l₁ l₂ : Set (Set Φ)) :
    proxyInd lt l₁ l₂ = @ite ℤ (lt l₁ l₂) (Classical.propDecidable _) 1 0 := rfl

/-- `proxyInd lt l₁ l₂` equals `1` when `lt l₁ l₂` holds. -/
@[simp]
theorem proxyInd_eq_one {lt : Set (Set Φ) → Set (Set Φ) → Prop}
    {l₁ l₂ : Set (Set Φ)} (h : lt l₁ l₂) :
    proxyInd lt l₁ l₂ = 1 :=
  (@ite_eq_left_iff ℤ (lt l₁ l₂) (Classical.propDecidable _) 1 0).mpr
    fun hnot ↦ False.elim (hnot h)

/-- `proxyInd lt l₁ l₂` equals `0` when `¬ lt l₁ l₂`. -/
@[simp]
theorem proxyInd_eq_zero {lt : Set (Set Φ) → Set (Set Φ) → Prop}
    {l₁ l₂ : Set (Set Φ)} (h : ¬ lt l₁ l₂) :
    proxyInd lt l₁ l₂ = 0 :=
  (@ite_eq_right_iff ℤ (lt l₁ l₂) (Classical.propDecidable _) 1 0).mpr
    fun hmem ↦ False.elim (h hmem)

private lemma proxyInd_congr {R₁ R₂ : Set (Set Φ) → Set (Set Φ) → Prop}
    {l₁ l₂ : Set (Set Φ)} (h : R₁ l₁ l₂ ↔ R₂ l₁ l₂) :
    proxyInd R₁ l₁ l₂ = proxyInd R₂ l₁ l₂ := by
  by_cases h1 : R₁ l₁ l₂
  · rw [proxyInd_eq_one h1, proxyInd_eq_one (h.mp h1)]
  · rw [proxyInd_eq_zero h1, proxyInd_eq_zero (mt h.mpr h1)]

/-- The sample-efficiency error of a proxy `lt` relative to `genProbOrder v`, defined as the sum
over all pairs `(l₁, l₂) ∈ language v ×ˢ language v` of
`|proxyInd (genProbOrder v) l₁ l₂ - proxyInd lt l₁ l₂|` (defaulting to `0` when `language v` is
infinite). -/
noncomputable def sampleEfficiencyError (v : Set (Set Φ))
    (lt : Set (Set Φ) → Set (Set Φ) → Prop) : ℤ :=
  @dite ℤ ((language v).Finite) (Classical.propDecidable _)
    (fun hL ↦ ∑ p ∈ hL.toFinset ×ˢ hL.toFinset,
      |proxyInd (genProbOrder v) p.1 p.2 - proxyInd lt p.1 p.2|)
    (fun _ ↦ 0)

/-- Definitional unfolding of `sampleEfficiencyError`. -/
theorem sampleEfficiencyError_def (v : Set (Set Φ))
    (lt : Set (Set Φ) → Set (Set Φ) → Prop) :
    sampleEfficiencyError v lt =
      @dite ℤ ((language v).Finite) (Classical.propDecidable _)
        (fun hL ↦ ∑ p ∈ hL.toFinset ×ˢ hL.toFinset,
          |proxyInd (genProbOrder v) p.1 p.2 - proxyInd lt p.1 p.2|)
        (fun _ ↦ 0) := rfl

/-- Under a finite vocabulary `v`, `sampleEfficiencyError v lt` equals the finite product sum over
`(language_finite hv).toFinset ×ˢ (language_finite hv).toFinset`. -/
theorem sampleEfficiencyError_eq_sum {v : Set (Set Φ)} (hv : v.Finite)
    (lt : Set (Set Φ) → Set (Set Φ) → Prop) :
    sampleEfficiencyError v lt =
      ∑ p ∈ (language_finite hv).toFinset ×ˢ (language_finite hv).toFinset,
        |proxyInd (genProbOrder v) p.1 p.2 - proxyInd lt p.1 p.2| := by
  rw [sampleEfficiencyError_def]
  split_ifs with hL
  · rfl
  · exact False.elim (hL (language_finite hv))

/-- Sample-efficiency error is always nonnegative. -/
theorem sampleEfficiencyError_nonneg (v : Set (Set Φ))
    (lt : Set (Set Φ) → Set (Set Φ) → Prop) :
    0 ≤ sampleEfficiencyError v lt := by
  rw [sampleEfficiencyError_def]
  split_ifs with hL
  · exact Finset.sum_nonneg fun p _ ↦ abs_nonneg _
  · exact le_rfl

/-- The generalisation-probability order `genProbOrder v` has zero sample-efficiency error. -/
@[simp]
theorem sampleEfficiencyError_genProbOrder (v : Set (Set Φ)) :
    sampleEfficiencyError v (genProbOrder v) = 0 := by
  rw [sampleEfficiencyError_def]
  split_ifs with hL
  · exact Finset.sum_eq_zero fun p _ ↦ by simp
  · rfl

/-- Proxy `lt_a` is *more sample efficient* than proxy `lt_b` in vocabulary `v` iff
`sampleEfficiencyError v lt_a < sampleEfficiencyError v lt_b`. -/
def MoreSampleEfficient (v : Set (Set Φ))
    (lt_a lt_b : Set (Set Φ) → Set (Set Φ) → Prop) : Prop :=
  sampleEfficiencyError v lt_a < sampleEfficiencyError v lt_b

/-- Definitional unfolding of `MoreSampleEfficient`. -/
theorem moreSampleEfficient_def (v : Set (Set Φ))
    (lt_a lt_b : Set (Set Φ) → Set (Set Φ) → Prop) :
    MoreSampleEfficient v lt_a lt_b =
      (sampleEfficiencyError v lt_a < sampleEfficiencyError v lt_b) := rfl

/-- Characterization of `MoreSampleEfficient v lt_a lt_b`. -/
@[simp, grind =]
theorem moreSampleEfficient_iff {v : Set (Set Φ)}
    {lt_a lt_b : Set (Set Φ) → Set (Set Φ) → Prop} :
    MoreSampleEfficient v lt_a lt_b ↔
      sampleEfficiencyError v lt_a < sampleEfficiencyError v lt_b := Iff.rfl

/-- Under a finite vocabulary `v`, `MoreSampleEfficient v lt_a lt_b` is equivalent to negativity
of the summed pairwise error difference over `(language_finite hv).toFinset ×ˢ
(language_finite hv).toFinset`. -/
theorem moreSampleEfficient_iff_sum_sub_lt_zero {v : Set (Set Φ)} (hv : v.Finite)
    (lt_a lt_b : Set (Set Φ) → Set (Set Φ) → Prop) :
    MoreSampleEfficient v lt_a lt_b ↔
      (∑ p ∈ (language_finite hv).toFinset ×ˢ (language_finite hv).toFinset,
        (|proxyInd (genProbOrder v) p.1 p.2 - proxyInd lt_a p.1 p.2| -
          |proxyInd (genProbOrder v) p.1 p.2 - proxyInd lt_b p.1 p.2|)) < 0 := by
  rw [moreSampleEfficient_iff, sampleEfficiencyError_eq_sum hv lt_a,
    sampleEfficiencyError_eq_sum hv lt_b, ← sub_lt_zero, ← Finset.sum_sub_distrib]

end SampleEfficiency

section CombinatorialAnalysis

variable {Φ : Type u}

private lemma setExt_subset_stmtExt_iff {v : Set (Set Φ)} {I : Set (Set (Set Φ))}
    {l : Set (Set Φ)} (hI : I ⊆ language v) :
    setExt v I ⊆ stmtExt v l ↔ I ⊆ stmtExt v l := by
  constructor
  · intro h x hx
    exact h (stmtExt_subset_setExt hx (self_mem_stmtExt (hI hx)))
  · intro h y hy
    rcases mem_setExt_iff.mp hy with ⟨x, hx, hyx⟩
    obtain ⟨_, hlx⟩ := mem_stmtExt_iff.mp (h hx)
    obtain ⟨hy_lang, hxy⟩ := mem_stmtExt_iff.mp hyx
    exact mem_stmtExt_iff.mpr ⟨hy_lang, hlx.trans hxy⟩

private lemma mem_generalisingTasks_iff_of_mem_language {v : Set (Set Φ)} {l : Set (Set Φ)}
    (hl : l ∈ language v) {α : Task Φ} :
    α ∈ generalisingTasks v l ↔
      α.inputs ⊂ language v ∧ ¬ (α.inputs ⊆ stmtExt v l) ∧
        α.correctOutputs = setExt v α.inputs ∩ stmtExt v l := by
  rw [mem_generalisingTasks_iff, mem_taskSet_iff, isTask_iff, generalises_iff,
    mem_correctPolicies_iff]
  constructor
  · rintro ⟨⟨hIn, hOut⟩, _, hEq⟩
    refine ⟨hIn, fun hsub ↦ ?_, hEq.symm⟩
    have hExt : setExt v α.inputs ⊆ stmtExt v l :=
      (setExt_subset_stmtExt_iff hIn.subset).mpr hsub
    have hInter : setExt v α.inputs ∩ stmtExt v l = setExt v α.inputs :=
      Set.inter_eq_left.mpr hExt
    rw [← hEq, hInter] at hOut
    exact ssubset_irrefl _ hOut
  · rintro ⟨hIn, hNotSub, hEq⟩
    refine ⟨⟨hIn, ?_⟩, hl, hEq.symm⟩
    rw [hEq, ssubset_iff_subset_ne]
    refine ⟨Set.inter_subset_left, fun hInter ↦ hNotSub ?_⟩
    exact (setExt_subset_stmtExt_iff hIn.subset).mp (Set.inter_eq_left.mp hInter)

/-- If `l ∈ language v` satisfies `stmtExt v l = language v`, then `l` generalises to no valid
`v`-task (`(generalisingTasks v l).ncard = 0`). -/
theorem ncard_generalisingTasks_eq_zero_of_eq {v : Set (Set Φ)} (hv : v.Finite)
    {l : Set (Set Φ)} (hl : l ∈ language v) (heq : stmtExt v l = language v) :
    (generalisingTasks v l).ncard = 0 := by
  have hfin := generalisingTasks_finite hv l
  have hempty : hfin.toFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro α hα
    have hmem := (mem_generalisingTasks_iff_of_mem_language hl).mp (hfin.mem_toFinset.mp hα)
    exact hmem.2.1 (heq ▸ hmem.1.subset)
  rw [Set.ncard_eq_toFinset_card _ hfin, hempty, Finset.card_empty]

/-- If `l ∈ language v` satisfies `stmtExt v l ⊂ language v` under a finite vocabulary `v`, then
`(generalisingTasks v l).ncard = (2 ^ (language v).ncard - 1) - 2 ^ (stmtExt v l).ncard`. -/
theorem ncard_generalisingTasks_eq_of_ssubset {v : Set (Set Φ)} (hv : v.Finite)
    {l : Set (Set Φ)} (hl : l ∈ language v) (hss : stmtExt v l ⊂ language v) :
    (generalisingTasks v l).ncard =
      (2 ^ (language v).ncard - 1) - 2 ^ (stmtExt v l).ncard := by
  classical
  let L : Set (Set (Set Φ)) := language v
  let E : Set (Set (Set Φ)) := stmtExt v l
  let S : Set (Set (Set (Set Φ))) := {I | I ⊂ L ∧ ¬ (I ⊆ E)}
  let φ : Set (Set (Set Φ)) → Task Φ := fun I ↦ ⟨I, setExt v I ∩ E⟩
  have hφ_inj : Function.Injective φ := fun I₁ I₂ h ↦ congrArg Task.inputs h
  have himg : φ '' S = generalisingTasks v l := by
    ext α
    rw [mem_generalisingTasks_iff_of_mem_language hl, Set.mem_image]
    constructor
    · rintro ⟨I, ⟨hIL, hIE⟩, rfl⟩
      exact ⟨hIL, hIE, rfl⟩
    · rintro ⟨hIL, hIE, hEq⟩
      exact ⟨α.inputs, ⟨hIL, hIE⟩, Task.ext rfl hEq.symm⟩
  have hL_fin : L.Finite := language_finite hv
  have hE_fin : E.Finite := hL_fin.subset hss.subset
  let LF := hL_fin.toFinset
  let EF := hE_fin.toFinset
  let SF : Finset (Finset (Set (Set Φ))) := (LF.powerset.erase LF) \ EF.powerset
  let coeSet : Finset (Set (Set Φ)) → Set (Set (Set Φ)) := fun IF ↦ (IF : Set _)
  have hcoe_inj : Function.Injective coeSet := Finset.coe_injective
  have hcoe_img : coeSet '' (SF : Set _) = S := by
    ext I
    simp only [Set.mem_image, Finset.mem_coe, SF, Finset.mem_sdiff, Finset.mem_erase,
      Finset.mem_powerset, S, Set.mem_ofPred_eq, coeSet]
    constructor
    · rintro ⟨IF, ⟨⟨hne, hsubL⟩, hnsubE⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact hL_fin.coe_toFinset ▸ Finset.coe_subset.mpr hsubL
      · intro hLsub
        apply hne
        rw [← Finset.coe_inj, hL_fin.coe_toFinset]
        exact Set.Subset.antisymm (hL_fin.coe_toFinset ▸ Finset.coe_subset.mpr hsubL) hLsub
      · intro hsubE
        apply hnsubE
        rw [← Finset.coe_subset, hE_fin.coe_toFinset]
        exact hsubE
    · rintro ⟨hIL, hnsubE⟩
      have hI_fin : I.Finite := hL_fin.subset hIL.subset
      refine ⟨hI_fin.toFinset, ⟨⟨?_, ?_⟩, ?_⟩, hI_fin.coe_toFinset⟩
      · intro hEq
        apply hIL.ne
        rw [← hI_fin.coe_toFinset, hEq, hL_fin.coe_toFinset]
      · rw [← Finset.coe_subset, hI_fin.coe_toFinset, hL_fin.coe_toFinset]
        exact hIL.subset
      · rw [← Finset.coe_subset, hI_fin.coe_toFinset, hE_fin.coe_toFinset]
        exact hnsubE
  have hsub_pow : EF.powerset ⊆ LF.powerset.erase LF := by
    intro IF hIF
    rw [Finset.mem_powerset] at hIF
    have hEF_ss_LF : EF ⊂ LF := Set.Finite.toFinset_ssubset_toFinset.mpr hss
    rw [Finset.mem_erase, Finset.mem_powerset]
    refine ⟨?_, hIF.trans hEF_ss_LF.subset⟩
    intro hEq
    rw [hEq] at hIF
    exact hEF_ss_LF.not_subset hIF
  rw [← himg, Set.InjOn.ncard_image hφ_inj.injOn, ← hcoe_img,
    Set.InjOn.ncard_image hcoe_inj.injOn, Set.ncard_coe_finset,
    Finset.card_sdiff_of_subset hsub_pow,
    Finset.card_erase_of_mem (Finset.mem_powerset_self LF),
    Finset.card_powerset, Finset.card_powerset,
    ← Set.ncard_eq_toFinset_card L hL_fin, ← Set.ncard_eq_toFinset_card E hE_fin]

private lemma pow_two_le_pow_two_sub_one {a N : ℕ} (ha : 1 ≤ a) (haN : a < N) :
    2 ^ a + 1 ≤ 2 ^ N - 1 := by
  have h1 : 2 ^ a ≤ 2 ^ (N - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ≤ 2 ^ (N - 1) := by
    calc
      2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (N - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ N = 2 * 2 ^ (N - 1) := by
    have hN : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hN, pow_succ']
  omega

/-- Under a finite vocabulary `v`, for any two statements `l₁, l₂ ∈ language v`,
`genProbOrder v l₁ l₂` holds iff `dualWeaknessProxy v l₁ l₂`. -/
theorem genProbOrder_iff_dualWeaknessProxy {v : Set (Set Φ)} (hv : v.Finite)
    {l₁ l₂ : Set (Set Φ)} (hl₁ : l₁ ∈ language v) (hl₂ : l₂ ∈ language v) :
    genProbOrder v l₁ l₂ ↔ dualWeaknessProxy v l₁ l₂ := by
  rw [genProbOrder_iff, dualWeaknessProxy_iff_ncard hv]
  have hL_fin := language_finite hv
  have h1_pos : 1 ≤ (stmtExt v l₁).ncard :=
    (Set.ncard_pos (stmtExt_finite hv l₁)).mpr ⟨l₁, self_mem_stmtExt hl₁⟩
  have h2_pos : 1 ≤ (stmtExt v l₂).ncard :=
    (Set.ncard_pos (stmtExt_finite hv l₂)).mpr ⟨l₂, self_mem_stmtExt hl₂⟩
  rcases ssubset_or_eq_of_subset (stmtExt_subset_language v l₁) with hss₁ | heq₁ <;>
    rcases ssubset_or_eq_of_subset (stmtExt_subset_language v l₂) with hss₂ | heq₂
  · have hlt₁ : (stmtExt v l₁).ncard < (language v).ncard := Set.ncard_lt_ncard hss₁ hL_fin
    have hlt₂ : (stmtExt v l₂).ncard < (language v).ncard := Set.ncard_lt_ncard hss₂ hL_fin
    have hb₁ : 2 ^ (stmtExt v l₁).ncard + 1 ≤ 2 ^ (language v).ncard - 1 :=
      pow_two_le_pow_two_sub_one h1_pos hlt₁
    have hb₂ : 2 ^ (stmtExt v l₂).ncard + 1 ≤ 2 ^ (language v).ncard - 1 :=
      pow_two_le_pow_two_sub_one h2_pos hlt₂
    rw [ncard_generalisingTasks_eq_of_ssubset hv hl₁ hss₁,
      ncard_generalisingTasks_eq_of_ssubset hv hl₂ hss₂]
    have hsub_iff : (2 ^ (language v).ncard - 1) - 2 ^ (stmtExt v l₁).ncard <
        (2 ^ (language v).ncard - 1) - 2 ^ (stmtExt v l₂).ncard ↔
        2 ^ (stmtExt v l₂).ncard < 2 ^ (stmtExt v l₁).ncard := by
      generalize 2 ^ (language v).ncard = pN at hb₁ hb₂ ⊢
      generalize 2 ^ (stmtExt v l₁).ncard = p1 at hb₁ ⊢
      generalize 2 ^ (stmtExt v l₂).ncard = p2 at hb₂ ⊢
      omega
    rw [hsub_iff, Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)]
  · have hlt₁ : (stmtExt v l₁).ncard < (language v).ncard := Set.ncard_lt_ncard hss₁ hL_fin
    rw [ncard_generalisingTasks_eq_zero_of_eq hv hl₂ heq₂, heq₂]
    omega
  · have hlt₂ : (stmtExt v l₂).ncard < (language v).ncard := Set.ncard_lt_ncard hss₂ hL_fin
    have hb₂ : 2 ^ (stmtExt v l₂).ncard + 1 ≤ 2 ^ (language v).ncard - 1 :=
      pow_two_le_pow_two_sub_one h2_pos hlt₂
    rw [ncard_generalisingTasks_eq_zero_of_eq hv hl₁ heq₁,
      ncard_generalisingTasks_eq_of_ssubset hv hl₂ hss₂, heq₁]
    generalize 2 ^ (language v).ncard = pN at hb₂ ⊢
    generalize 2 ^ (stmtExt v l₂).ncard = p2 at hb₂ ⊢
    omega
  · rw [ncard_generalisingTasks_eq_zero_of_eq hv hl₁ heq₁,
      ncard_generalisingTasks_eq_zero_of_eq hv hl₂ heq₂, heq₁, heq₂]
    simp

/-- Under a finite vocabulary `v`, the dual weakness proxy `dualWeaknessProxy v` attains zero
sample-efficiency error. -/
theorem sampleEfficiencyError_dualWeaknessProxy {v : Set (Set Φ)} (hv : v.Finite) :
    sampleEfficiencyError v (dualWeaknessProxy v) = 0 := by
  rw [sampleEfficiencyError_eq_sum hv (dualWeaknessProxy v)]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_product] at hp
  have hp₁ : p.1 ∈ language v := (language_finite hv).mem_toFinset.mp hp.1
  have hp₂ : p.2 ∈ language v := (language_finite hv).mem_toFinset.mp hp.2
  rw [proxyInd_congr (genProbOrder_iff_dualWeaknessProxy hv hp₁ hp₂), sub_self, abs_zero]

/-- Repaired optimality theorem: under a finite vocabulary `v`, no proxy `lt` is more sample
efficient than `dualWeaknessProxy v`. -/
theorem not_exists_moreSampleEfficient_than_dualWeakness {v : Set (Set Φ)} (hv : v.Finite) :
    ∀ lt, ¬ MoreSampleEfficient v lt (dualWeaknessProxy v) := by
  intro lt h
  rw [moreSampleEfficient_iff, sampleEfficiencyError_dualWeaknessProxy hv] at h
  have hnonneg := sampleEfficiencyError_nonneg v lt
  omega

/-- Concrete counterexample on `Φ = Bool` with `v = Set.univ` showing that `weaknessProxy v` is
not optimal: both `genProbOrder v` and `dualWeaknessProxy v` are strictly more sample efficient
than `weaknessProxy v`. -/
theorem exists_moreSampleEfficient_than_weaknessProxy :
    ∃ v : Set (Set Bool),
      v = Set.univ ∧
      MoreSampleEfficient v (genProbOrder v) (weaknessProxy v) ∧
      MoreSampleEfficient v (dualWeaknessProxy v) (weaknessProxy v) := by
  let v : Set (Set Bool) := Set.univ
  have hv : v.Finite := Set.finite_univ
  let l₁ : Set (Set Bool) := ∅
  let l₂ : Set (Set Bool) := {{true}}
  have hl₁ : l₁ ∈ language v := empty_mem_language v
  have hl₂ : l₂ ∈ language v :=
    mem_language_iff.mpr ⟨Set.subset_univ _, ⟨true, by simp [l₂]⟩⟩
  have hss : stmtExt v l₂ ⊂ stmtExt v l₁ := by
    rw [stmtExt_empty, ssubset_iff_subset_ne]
    refine ⟨stmtExt_subset_language v l₂, fun heq ↦ ?_⟩
    have hmem : l₁ ∈ stmtExt v l₂ := heq ▸ hl₁
    have hsub : l₂ ⊆ l₁ := (mem_stmtExt_iff.mp hmem).2
    have hfalse : ({true} : Set Bool) ∈ (∅ : Set (Set Bool)) := hsub (Set.mem_singleton _)
    exact Set.notMem_empty _ hfalse
  have hlt_ncard : (stmtExt v l₂).ncard < (stmtExt v l₁).ncard :=
    Set.ncard_lt_ncard hss (stmtExt_finite hv l₁)
  have hw_symm : weaknessProxy v l₂ l₁ := (weaknessProxy_iff_ncard hv).mpr hlt_ncard
  have hnot_w : ¬ weaknessProxy v l₁ l₂ := weaknessProxy_asymm hw_symm
  have hdual : dualWeaknessProxy v l₁ l₂ := (dualWeaknessProxy_iff_ncard hv).mpr hlt_ncard
  have hgen : genProbOrder v l₁ l₂ :=
    (genProbOrder_iff_dualWeaknessProxy hv hl₁ hl₂).mpr hdual
  have hmem_prod : (l₁, l₂) ∈ (language_finite hv).toFinset ×ˢ (language_finite hv).toFinset :=
    Finset.mem_product.mpr
      ⟨(language_finite hv).mem_toFinset.mpr hl₁, (language_finite hv).mem_toFinset.mpr hl₂⟩
  have hterm : |proxyInd (genProbOrder v) l₁ l₂ - proxyInd (weaknessProxy v) l₁ l₂| = 1 := by
    rw [proxyInd_eq_one hgen, proxyInd_eq_zero hnot_w]
    norm_num
  have hle_sum : (1 : ℤ) ≤ sampleEfficiencyError v (weaknessProxy v) := by
    rw [sampleEfficiencyError_eq_sum hv (weaknessProxy v)]
    have hle := Finset.single_le_sum
      (f := fun p : Set (Set Bool) × Set (Set Bool) ↦
        |proxyInd (genProbOrder v) p.1 p.2 - proxyInd (weaknessProxy v) p.1 p.2|)
      (fun _ _ ↦ abs_nonneg _) hmem_prod
    rw [hterm] at hle
    exact hle
  have herr_gen : sampleEfficiencyError v (genProbOrder v) = 0 :=
    sampleEfficiencyError_genProbOrder v
  have herr_dual : sampleEfficiencyError v (dualWeaknessProxy v) = 0 :=
    sampleEfficiencyError_dualWeaknessProxy hv
  refine ⟨v, rfl, ?_, ?_⟩
  · rw [moreSampleEfficient_iff, herr_gen]
    omega
  · rw [moreSampleEfficient_iff, herr_dual]
    omega

/-- Under a finite vocabulary `v` and for any valid `v`-task `α ∈ taskSet v`, any two correct
policies `π₁, π₂ ∈ correctPolicies v α` generalise to the same number of parent tasks
`ω ∈ taskSet v` with `IsChild α ω`. -/
theorem ncard_parent_tasks_generalising_eq {v : Set (Set Φ)} (hv : v.Finite)
    {α : Task Φ} (hα : α ∈ taskSet v) {π₁ π₂ : Set (Set Φ)}
    (hπ₁ : π₁ ∈ correctPolicies v α) (hπ₂ : π₂ ∈ correctPolicies v α) :
    ({ω ∈ taskSet v | IsChild α ω ∧ Generalises v π₁ ω}).ncard =
      ({ω ∈ taskSet v | IsChild α ω ∧ Generalises v π₂ ω}).ncard := by
  classical
  let M : Set (Set (Set (Set Φ))) := {I | α.inputs ⊂ I ∧ I ⊂ language v}
  have hM_fin : M.Finite :=
    (language_finite hv).powerset.subset fun I hI ↦ Set.mem_powerset hI.2.subset
  have hcount : ∀ π ∈ correctPolicies v α,
      ({ω ∈ taskSet v | IsChild α ω ∧ Generalises v π ω}).ncard = hM_fin.toFinset.card := by
    intro π hπ
    have hnot_sub : ¬ (setExt v α.inputs ⊆ stmtExt v π) := by
      intro hsub
      have hOut : α.correctOutputs ⊂ setExt v α.inputs := (isTask_iff.mp (mem_taskSet_iff.mp hα)).2
      have hEq : setExt v α.inputs ∩ stmtExt v π = α.correctOutputs :=
        (mem_correctPolicies_iff.mp hπ).2
      rw [Set.inter_eq_left.mpr hsub] at hEq
      rw [hEq] at hOut
      exact ssubset_irrefl _ hOut
    let φ : Set (Set (Set Φ)) → Task Φ := fun I ↦ ⟨I, setExt v I ∩ stmtExt v π⟩
    have hφ_inj : Function.Injective φ := fun I₁ I₂ h ↦ congrArg Task.inputs h
    have himg : φ '' M = {ω ∈ taskSet v | IsChild α ω ∧ Generalises v π ω} := by
      ext ω
      simp only [Set.mem_image, Set.mem_ofPred_eq, mem_taskSet_iff, isTask_iff, isChild_iff,
        generalises_iff, mem_correctPolicies_iff, M]
      constructor
      · rintro ⟨I, ⟨hαI, hIL⟩, rfl⟩
        refine ⟨⟨hIL, ?_⟩, ⟨hαI, ?_⟩, (mem_correctPolicies_iff.mp hπ).1, rfl⟩
        · rw [ssubset_iff_subset_ne]
          refine ⟨Set.inter_subset_left, fun hInter ↦ hnot_sub ?_⟩
          exact (setExt_mono hαI.subset).trans (Set.inter_eq_left.mp hInter)
        · exact Set.subset_inter
            ((correctOutputs_subset_setExt_of_mem_correctPolicies hπ).trans
              (setExt_mono hαI.subset))
            (correctOutputs_subset_stmtExt_of_mem_correctPolicies hπ)
      · rintro ⟨⟨hωL, _⟩, ⟨hαω, _⟩, _, hEq⟩
        exact ⟨ω.inputs, ⟨hαω, hωL⟩, Task.ext rfl hEq⟩
    have himg_fin : (φ '' M).Finite := hM_fin.image φ
    rw [← himg, Set.ncard_eq_toFinset_card _ himg_fin,
      hM_fin.toFinset_image φ, Finset.card_image_of_injective _ hφ_inj]
  rw [hcount π₁ hπ₁, hcount π₂ hπ₂]

end CombinatorialAnalysis

section Witness

private lemma fin3_witness_eq_e0 {y : Set (Set (Fin 3))}
    (hy_lang : y ∈ language ({{0, 1}, {1, 2}, {0, 2}} : Set (Set (Fin 3))))
    (h0 : ({0, 1} : Set (Fin 3)) ∈ y) (h1 : ({1, 2} : Set (Fin 3)) ∈ y) :
    y = ({{0, 1}, {1, 2}} : Set (Set (Fin 3))) := by
  obtain ⟨hsub_v, φ, hφ⟩ := mem_language_iff.mp hy_lang
  have hφ0 : φ ∈ ({0, 1} : Set (Fin 3)) := Set.mem_sInter.mp hφ _ h0
  have hφ1 : φ ∈ ({1, 2} : Set (Fin 3)) := Set.mem_sInter.mp hφ _ h1
  have h2_not : ({0, 2} : Set (Fin 3)) ∉ y := by
    intro h2
    have hφ2 : φ ∈ ({0, 2} : Set (Fin 3)) := Set.mem_sInter.mp hφ _ h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφ0 hφ1 hφ2
    omega
  ext f
  constructor
  · intro hf
    have hfv := hsub_v hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfv
    rcases hfv with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (h2_not hf)
  · rintro (rfl | rfl)
    · exact h0
    · exact h1

private lemma fin3_witness_eq_e1 {y : Set (Set (Fin 3))}
    (hy_lang : y ∈ language ({{0, 1}, {1, 2}, {0, 2}} : Set (Set (Fin 3))))
    (h1 : ({1, 2} : Set (Fin 3)) ∈ y) (h2 : ({0, 2} : Set (Fin 3)) ∈ y) :
    y = ({{1, 2}, {0, 2}} : Set (Set (Fin 3))) := by
  obtain ⟨hsub_v, φ, hφ⟩ := mem_language_iff.mp hy_lang
  have hφ1 : φ ∈ ({1, 2} : Set (Fin 3)) := Set.mem_sInter.mp hφ _ h1
  have hφ2 : φ ∈ ({0, 2} : Set (Fin 3)) := Set.mem_sInter.mp hφ _ h2
  have h0_not : ({0, 1} : Set (Fin 3)) ∉ y := by
    intro h0
    have hφ0 : φ ∈ ({0, 1} : Set (Fin 3)) := Set.mem_sInter.mp hφ _ h0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hφ0 hφ1 hφ2
    omega
  ext f
  constructor
  · intro hf
    have hfv := hsub_v hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfv
    rcases hfv with rfl | rfl | rfl
    · exact False.elim (h0_not hf)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact h1
    · exact h2

/-- Non-degenerate concrete witness on `Φ = Fin 3` instantiating a proper finite abstraction layer
(`¬ HasNoAbstraction v`, `v.Finite`), child-parent tasks `IsChild α ω`, weakness comparison
`weaknessProxy v π₂ π₁`, generalisation `Generalises`, learning `LearnsFrom`, generalisation
probability order `genProbOrder v π₁ π₂`, and sample-efficiency comparison `MoreSampleEfficient`. -/
theorem exampleLearning_witness :
    ∃ (v : Set (Set (Fin 3))) (α ω : Task (Fin 3)) (π₁ π₂ : Set (Set (Fin 3))),
      ¬ HasNoAbstraction v ∧
      v.Finite ∧
      IsTask v α ∧
      IsTask v ω ∧
      IsChild α ω ∧
      π₁ ∈ correctPolicies v α ∧
      π₂ ∈ correctPolicies v α ∧
      weaknessProxy v π₂ π₁ ∧
      Generalises v π₁ α ∧
      Generalises v π₁ ω ∧
      LearnsFrom v (weaknessProxy v) α ω π₁ ∧
      genProbOrder v π₁ π₂ ∧
      MoreSampleEfficient v (genProbOrder v) (weaknessProxy v) ∧
      MoreSampleEfficient v (dualWeaknessProxy v) (weaknessProxy v) := by
  let f₀ : Set (Fin 3) := {0, 1}
  let f₁ : Set (Fin 3) := {1, 2}
  let f₂ : Set (Fin 3) := {0, 2}
  let v : Set (Set (Fin 3)) := {f₀, f₁, f₂}
  let i₀ : Set (Set (Fin 3)) := {f₀}
  let i₁ : Set (Set (Fin 3)) := {f₂}
  let e₀ : Set (Set (Fin 3)) := {f₀, f₁}
  let e₁ : Set (Set (Fin 3)) := {f₁, f₂}
  let α : Task (Fin 3) := ⟨{i₀}, {e₀}⟩
  let ω : Task (Fin 3) := ⟨{i₀, i₁}, {e₀, e₁}⟩
  let π₁ : Set (Set (Fin 3)) := {f₁}
  let π₂ : Set (Set (Fin 3)) := {f₀, f₁}
  have hf₀_mem : f₀ ∈ v := Set.mem_insert f₀ _
  have hf₁_mem : f₁ ∈ v := Set.mem_insert_of_mem f₀ (Set.mem_insert f₁ _)
  have hf₂_mem : f₂ ∈ v :=
    Set.mem_insert_of_mem f₀ (Set.mem_insert_of_mem f₁ (Set.mem_singleton f₂))
  have hv_ne : ¬ HasNoAbstraction v := by
    rw [hasNoAbstraction_iff]
    intro h
    have hmem : ({0} : Set (Fin 3)) ∈ v := h ▸ Set.mem_univ _
    simp only [v, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h0 | h1 | h2
    · have h1_mem : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h0 ▸ by simp [f₀]
      simp at h1_mem
    · have h1_mem : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h1 ▸ by simp [f₁]
      simp at h1_mem
    · have h2_mem : (2 : Fin 3) ∈ ({0} : Set (Fin 3)) := h2 ▸ by simp [f₂]
      simp at h2_mem
  have hv_fin : v.Finite := ((Set.finite_singleton f₂).insert f₁).insert f₀
  have hi₀_lang : i₀ ∈ language v :=
    mem_language_iff.mpr ⟨Set.singleton_subset_iff.mpr hf₀_mem, ⟨0, by simp [i₀, f₀]⟩⟩
  have hi₁_lang : i₁ ∈ language v :=
    mem_language_iff.mpr ⟨Set.singleton_subset_iff.mpr hf₂_mem, ⟨0, by simp [i₁, f₂]⟩⟩
  have he₀_lang : e₀ ∈ language v := by
    refine mem_language_iff.mpr ⟨?_, ⟨1, by simp [e₀, f₀, f₁]⟩⟩
    rintro f (rfl | rfl) <;> assumption
  have he₁_lang : e₁ ∈ language v := by
    refine mem_language_iff.mpr ⟨?_, ⟨2, by simp [e₁, f₁, f₂]⟩⟩
    rintro f (rfl | rfl) <;> assumption
  have hπ₁_lang : π₁ ∈ language v :=
    mem_language_iff.mpr ⟨Set.singleton_subset_iff.mpr hf₁_mem, ⟨1, by simp [π₁, f₁]⟩⟩
  have hπ₂_lang : π₂ ∈ language v := he₀_lang
  have hi₀_ne_i₁ : i₀ ≠ i₁ := by
    intro h
    have hmem : f₀ ∈ i₁ := h ▸ Set.mem_singleton f₀
    rw [Set.mem_singleton_iff] at hmem
    have h1 : (1 : Fin 3) ∈ f₀ := by simp [f₀]
    rw [hmem] at h1
    simp [f₂] at h1
  have hi₀_ne_e₀ : i₀ ≠ e₀ := by
    intro h
    have hmem : f₁ ∈ i₀ := h.symm ▸ by simp [e₀]
    rw [Set.mem_singleton_iff] at hmem
    have h2 : (2 : Fin 3) ∈ f₁ := by simp [f₁]
    rw [hmem] at h2
    simp [f₀] at h2
  have hi₀_ne_e₁ : i₀ ≠ e₁ := by
    intro h
    have hmem : f₁ ∈ i₀ := h.symm ▸ by simp [e₁]
    rw [Set.mem_singleton_iff] at hmem
    have h2 : (2 : Fin 3) ∈ f₁ := by simp [f₁]
    rw [hmem] at h2
    simp [f₀] at h2
  have he₀_ext_i₀ : e₀ ∈ stmtExt v i₀ :=
    mem_stmtExt_iff.mpr ⟨he₀_lang, Set.singleton_subset_iff.mpr (by simp [e₀])⟩
  have he₀_ext_π₁ : e₀ ∈ stmtExt v π₁ :=
    mem_stmtExt_iff.mpr ⟨he₀_lang, Set.singleton_subset_iff.mpr (by simp [e₀])⟩
  have he₀_ext_π₂ : e₀ ∈ stmtExt v π₂ := self_mem_stmtExt hπ₂_lang
  have he₁_ext_i₁ : e₁ ∈ stmtExt v i₁ :=
    mem_stmtExt_iff.mpr ⟨he₁_lang, Set.singleton_subset_iff.mpr (by simp [e₁])⟩
  have he₁_ext_π₁ : e₁ ∈ stmtExt v π₁ :=
    mem_stmtExt_iff.mpr ⟨he₁_lang, Set.singleton_subset_iff.mpr (by simp [e₁])⟩
  have hα : IsTask v α := by
    refine isTask_iff.mpr ⟨?_, ?_⟩
    · rw [Set.ssubset_iff_of_subset (Set.singleton_subset_iff.mpr hi₀_lang)]
      exact ⟨i₁, hi₁_lang, fun hmem ↦ hi₀_ne_i₁ (Set.mem_singleton_iff.mp hmem).symm⟩
    · have he₀_set : e₀ ∈ setExt v α.inputs :=
        stmtExt_subset_setExt (Set.mem_singleton i₀) he₀_ext_i₀
      rw [Set.ssubset_iff_of_subset (Set.singleton_subset_iff.mpr he₀_set)]
      exact ⟨i₀, stmtExt_subset_setExt (Set.mem_singleton i₀) (self_mem_stmtExt hi₀_lang),
        fun hmem ↦ hi₀_ne_e₀ (Set.mem_singleton_iff.mp hmem)⟩
  have hω : IsTask v ω := by
    refine isTask_iff.mpr ⟨?_, ?_⟩
    · have hsub : ω.inputs ⊆ language v := by
        rintro x (rfl | rfl) <;> assumption
      rw [Set.ssubset_iff_of_subset hsub]
      refine ⟨∅, empty_mem_language v, fun hmem ↦ ?_⟩
      simp only [ω, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h0 | h1
      · exact Set.singleton_ne_empty f₀ h0.symm
      · exact Set.singleton_ne_empty f₂ h1.symm
    · have hsub : ω.correctOutputs ⊆ setExt v ω.inputs := by
        rintro x (rfl | rfl)
        · exact stmtExt_subset_setExt (Set.mem_insert i₀ {i₁}) he₀_ext_i₀
        · exact stmtExt_subset_setExt (Set.mem_insert_of_mem i₀ (Set.mem_singleton i₁)) he₁_ext_i₁
      rw [Set.ssubset_iff_of_subset hsub]
      refine ⟨i₀, stmtExt_subset_setExt (Set.mem_insert i₀ {i₁}) (self_mem_stmtExt hi₀_lang),
        fun hmem ↦ ?_⟩
      simp only [ω, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h0 | h1
      · exact hi₀_ne_e₀ h0
      · exact hi₀_ne_e₁ h1
  have hchild : IsChild α ω := by
    refine isChild_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr (Set.mem_insert e₀ {e₁})⟩
    rw [Set.ssubset_iff_of_subset (Set.singleton_subset_iff.mpr (Set.mem_insert i₀ {i₁}))]
    exact ⟨i₁, Set.mem_insert_of_mem i₀ (Set.mem_singleton i₁),
      fun hmem ↦ hi₀_ne_i₁ (Set.mem_singleton_iff.mp hmem).symm⟩
  have hπ₁_α : π₁ ∈ correctPolicies v α := by
    refine mem_correctPolicies_iff.mpr ⟨hπ₁_lang, Set.Subset.antisymm ?_ ?_⟩
    · rintro y ⟨hy_in, hy_π₁⟩
      obtain ⟨hy_lang, hπ₁_sub⟩ := mem_stmtExt_iff.mp hy_π₁
      rcases mem_setExt_iff.mp hy_in with ⟨x, hx_in, hy_x⟩
      obtain ⟨_, hx_sub⟩ := mem_stmtExt_iff.mp hy_x
      rw [Set.mem_singleton_iff] at hx_in
      rw [hx_in] at hx_sub
      exact Set.mem_singleton_iff.mpr
        (fin3_witness_eq_e0 hy_lang (hx_sub (Set.mem_singleton f₀))
          (hπ₁_sub (Set.mem_singleton f₁)))
    · intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact ⟨stmtExt_subset_setExt (Set.mem_singleton i₀) he₀_ext_i₀, he₀_ext_π₁⟩
  have hπ₂_α : π₂ ∈ correctPolicies v α := by
    refine mem_correctPolicies_iff.mpr ⟨hπ₂_lang, Set.Subset.antisymm ?_ ?_⟩
    · rintro y ⟨_, hy_π₂⟩
      obtain ⟨hy_lang, hπ₂_sub⟩ := mem_stmtExt_iff.mp hy_π₂
      exact Set.mem_singleton_iff.mpr
        (fin3_witness_eq_e0 hy_lang (hπ₂_sub (Set.mem_insert f₀ {f₁}))
          (hπ₂_sub (Set.mem_insert_of_mem f₀ (Set.mem_singleton f₁))))
    · intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact ⟨stmtExt_subset_setExt (Set.mem_singleton i₀) he₀_ext_i₀, he₀_ext_π₂⟩
  have hπ₁_ω : π₁ ∈ correctPolicies v ω := by
    refine mem_correctPolicies_iff.mpr ⟨hπ₁_lang, Set.Subset.antisymm ?_ ?_⟩
    · rintro y ⟨hy_in, hy_π₁⟩
      obtain ⟨hy_lang, hπ₁_sub⟩ := mem_stmtExt_iff.mp hy_π₁
      have hf₁_y : f₁ ∈ y := hπ₁_sub (Set.mem_singleton f₁)
      rcases mem_setExt_iff.mp hy_in with ⟨x, hx_in, hy_x⟩
      obtain ⟨_, hx_sub⟩ := mem_stmtExt_iff.mp hy_x
      simp only [ω, Set.mem_insert_iff, Set.mem_singleton_iff] at hx_in
      rcases hx_in with rfl | rfl
      · rw [fin3_witness_eq_e0 hy_lang (hx_sub (Set.mem_singleton f₀)) hf₁_y]
        exact Set.mem_insert e₀ {e₁}
      · rw [fin3_witness_eq_e1 hy_lang hf₁_y (hx_sub (Set.mem_singleton f₂))]
        exact Set.mem_insert_of_mem e₀ (Set.mem_singleton e₁)
    · rintro y (rfl | rfl)
      · exact ⟨stmtExt_subset_setExt (Set.mem_insert i₀ {i₁}) he₀_ext_i₀, he₀_ext_π₁⟩
      · exact ⟨stmtExt_subset_setExt (Set.mem_insert_of_mem i₀ (Set.mem_singleton i₁)) he₁_ext_i₁,
          he₁_ext_π₁⟩
  have hcomp : IsCompletion v π₁ π₂ :=
    ⟨hπ₁_lang, hπ₂_lang, Set.singleton_subset_iff.mpr (by simp [π₂])⟩
  have hne_π : π₁ ≠ π₂ := by
    intro h
    have hf₀_π₁ : f₀ ∈ π₁ := h.symm ▸ by simp [π₂]
    rw [Set.mem_singleton_iff] at hf₀_π₁
    have h0 : (0 : Fin 3) ∈ f₀ := by simp [f₀]
    rw [hf₀_π₁] at h0
    simp [f₁] at h0
  have hw : weaknessProxy v π₂ π₁ := weaknessProxy_of_isCompletion hv_fin hcomp hne_π
  have hmax : IsMaximalUnder (weaknessProxy v) (correctPolicies v α) π₁ := by
    refine isMaximalUnder_iff.mpr ⟨hπ₁_α, fun π' hπ' hlt ↦ ?_⟩
    obtain ⟨_, hπ'_eq⟩ := mem_correctPolicies_iff.mp hπ'
    have he₀_inter : e₀ ∈ setExt v α.inputs ∩ stmtExt v π' := by
      rw [hπ'_eq]
      exact Set.mem_singleton e₀
    have hπ'_sub_e₀ : π' ⊆ e₀ := (mem_stmtExt_iff.mp he₀_inter.2).2
    have hf₁_π' : f₁ ∈ π' := by
      by_contra hf₁_not_π'
      have hπ'_sub_i₀ : π' ⊆ i₀ := by
        intro f hf
        rcases hπ'_sub_e₀ hf with rfl | rfl
        · exact Set.mem_singleton f₀
        · exact False.elim (hf₁_not_π' hf)
      have hi₀_π' : i₀ ∈ stmtExt v π' :=
        mem_stmtExt_iff.mpr ⟨hi₀_lang, hπ'_sub_i₀⟩
      have hi₀_in : i₀ ∈ setExt v α.inputs :=
        stmtExt_subset_setExt (Set.mem_singleton i₀) (self_mem_stmtExt hi₀_lang)
      have hi₀_corr : i₀ ∈ α.correctOutputs := by
        rw [← hπ'_eq]
        exact ⟨hi₀_in, hi₀_π'⟩
      exact hi₀_ne_e₀ (Set.mem_singleton_iff.mp hi₀_corr)
    have hπ₁_sub_π' : π₁ ⊆ π' := Set.singleton_subset_iff.mpr hf₁_π'
    have hle := ncard_stmtExt_le_of_subset hv_fin hπ₁_sub_π'
    exact absurd ((weaknessProxy_iff_ncard hv_fin).mp hlt) (not_lt.mpr hle)
  have hlearns : LearnsFrom v (weaknessProxy v) α ω π₁ := ⟨hmax, hπ₁_ω⟩
  have hgen : genProbOrder v π₁ π₂ :=
    (genProbOrder_iff_dualWeaknessProxy hv_fin hπ₁_lang hπ₂_lang).mpr hw
  have hmem_prod : (π₁, π₂) ∈
      (language_finite hv_fin).toFinset ×ˢ (language_finite hv_fin).toFinset :=
    Finset.mem_product.mpr
      ⟨(language_finite hv_fin).mem_toFinset.mpr hπ₁_lang,
        (language_finite hv_fin).mem_toFinset.mpr hπ₂_lang⟩
  have hterm : |proxyInd (genProbOrder v) π₁ π₂ - proxyInd (weaknessProxy v) π₁ π₂| = 1 := by
    rw [proxyInd_eq_one hgen, proxyInd_eq_zero (weaknessProxy_asymm hw)]
    norm_num
  have hle_sum : (1 : ℤ) ≤ sampleEfficiencyError v (weaknessProxy v) := by
    rw [sampleEfficiencyError_eq_sum hv_fin (weaknessProxy v)]
    have hle := Finset.single_le_sum
      (f := fun p : Set (Set (Fin 3)) × Set (Set (Fin 3)) ↦
        |proxyInd (genProbOrder v) p.1 p.2 - proxyInd (weaknessProxy v) p.1 p.2|)
      (fun _ _ ↦ abs_nonneg _) hmem_prod
    rw [hterm] at hle
    exact hle
  have hmse_gen : MoreSampleEfficient v (genProbOrder v) (weaknessProxy v) := by
    rw [moreSampleEfficient_iff, sampleEfficiencyError_genProbOrder v]
    omega
  have hmse_dual : MoreSampleEfficient v (dualWeaknessProxy v) (weaknessProxy v) := by
    rw [moreSampleEfficient_iff, sampleEfficiencyError_dualWeaknessProxy hv_fin]
    omega
  exact ⟨v, α, ω, π₁, π₂, hv_ne, hv_fin, hα, hω, hchild, hπ₁_α, hπ₂_α, hw,
    generalises_iff.mpr hπ₁_α, generalises_iff.mpr hπ₁_ω, hlearns, hgen, hmse_gen, hmse_dual⟩

end Witness

end Papers.arxiv_2302_00843

end
