module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Lopuhaä-Zwakenberg, Mariëlle
   Stoelinga, "Cost-damage analysis of attack trees", arXiv:2304.05812 (v1),
   https://arxiv.org/abs/2304.05812. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05812.Deterministic
public import Mathlib.Order.CompleteLattice.Finset
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Probabilistic Cost-Damage Attack Trees and Optimization Problems

Formalizes the theory of Sections 8–9 (*Probabilistic cost-damage Pareto front* and *Treelike ATs,
probabilistic setting*) of Lopuhaä-Zwakenberg and Stoelinga (*Cost-damage analysis of attack
trees*, `arXiv:2304.05812v1`):

- **Probabilistic cost-damage attack trees (`CdpAttackTree`)**: a cd-AT `(T, c, d)` extended with
  a success probability map `prob : T.Bas → Set.Icc (0 : ℝ) 1`, together with sub-attack tree
  restriction `CdpAttackTree.subtree`.
- **Actualized attack random variable `actualizedPMF` and expected damage `expectedDamage`**:
  independent Bernoulli realization of each attempted BAS `b` (`x b = true` succeeds with
  probability `prob b`), with `expectedDamage x = ∑ y, P(Y_x = y) * totalDamage y`, together with
  the probabilistic structure function `probStructureFun x v = P(S(Y_x, v) = 1)` and the
  linearity identity `expectedDamage_eq_sum_probStructureFun`:
  `d̂_E(x) = ∑ v, PS(x, v) * d(v)`.
- **Independence and tree-recurrence laws**: `probStructureFun_bas`,
  `probStructureFun_and_eq_mul_of_disjoint`, `probStructureFun_or_of_isTreelike`,
  `probStructureFun_and_of_isTreelike`, `probStructureFun_subtree_eq`,
  `expectedDamage_subtree_eq`, and `expectedDamage_eq_add_of_isTreelike`.
- **Problems CEDPF, EDgC, and CgED**: `cedpf`, `edgc`, `cged`, `exists_attack_edgc`,
  `edgc_eq_sup_cedpf`, and `cged_eq_inf_cedpf`.

## Main declarations

- `Papers.arxiv_2304_05812.CdpAttackTree`, `CdpAttackTree.subtree`,
  `CdpAttackTree.actualizedProb`, `CdpAttackTree.actualizedPMF`, `CdpAttackTree.expectedDamage`,
  `CdpAttackTree.probStructureFun`
- `Papers.arxiv_2304_05812.CdpAttackTree.expectedDamage_eq_sum_probStructureFun`,
  `CdpAttackTree.probStructureFun_bas`
- `Papers.arxiv_2304_05812.CdpAttackTree.probStructureFun_and_eq_mul_of_disjoint`,
  `CdpAttackTree.probStructureFun_or_of_isTreelike`,
  `CdpAttackTree.probStructureFun_and_of_isTreelike`,
  `CdpAttackTree.probStructureFun_subtree_eq`,
  `CdpAttackTree.expectedDamage_subtree_eq`,
  `CdpAttackTree.expectedDamage_eq_add_of_isTreelike`
- `Papers.arxiv_2304_05812.CdpAttackTree.cedpf`, `CdpAttackTree.edgc`, `CdpAttackTree.cged`,
  `CdpAttackTree.exists_attack_edgc`, `CdpAttackTree.edgc_eq_sup_cedpf`,
  `CdpAttackTree.cged_eq_inf_cedpf`

## Source correspondence

- `camready_heavy.tex` (`arXiv:2304.05812v1`, Sections 8–9):
  - Definition 5 (`camready_heavy.tex:726`): `CdpAttackTree`
  - Definition 6 (`camready_heavy.tex:732`): `CdpAttackTree.actualizedProb`,
    `CdpAttackTree.actualizedPMF`, `CdpAttackTree.expectedDamage`
  - Section 8 (CEDPF/EDgC/CgED box, `camready_heavy.tex:753–760`):
    `CdpAttackTree.cedpf`, `CdpAttackTree.edgc`, `CdpAttackTree.cged`,
    `CdpAttackTree.exists_attack_edgc`, `CdpAttackTree.edgc_eq_sup_cedpf`,
    `CdpAttackTree.cged_eq_inf_cedpf`
  - Section 9 (`PS` and Eq. (10), `camready_heavy.tex:775–789`):
    `CdpAttackTree.probStructureFun`, `expectedDamage_eq_sum_probStructureFun`,
    `probStructureFun_or_of_isTreelike`, `probStructureFun_and_of_isTreelike`,
    `expectedDamage_eq_add_of_isTreelike`

## Formalization Notes

None in this module; see `ProbabilisticExamples.lean` for the Example 9 arithmetic note.
-/

public section

namespace Papers.arxiv_2304_05812

open Finset Function Relation

/-- A probabilistic cost-damage attack tree (`cdp-AT`): a deterministic cd-AT extended with a
success probability `prob b ∈ [0, 1]` for each basic attack step `b`. -/
@[ext]
structure CdpAttackTree (V : Type*) extends CdAttackTree V where
  /-- Success probability `p(b) ∈ [0, 1]` of basic attack step `b`. -/
  prob : tree.Bas → Set.Icc (0 : ℝ) 1

namespace CdpAttackTree

section Subtree
variable {V : Type*}

/-- Restriction of a cdp-AT `P` to the sub-attack tree `P.tree.subtree v`. -/
@[expose] def subtree (P : CdpAttackTree V) (v : V) : CdpAttackTree (P.tree.subtreeNodes v) where
  toCdAttackTree := P.toCdAttackTree.subtree v
  prob b := P.prob ⟨b.1.1, b.2⟩

/-- Underlying cd-AT of a restricted cdp-AT. -/
lemma subtree_toCdAttackTree (P : CdpAttackTree V) (v : V) :
    (P.subtree v).toCdAttackTree = P.toCdAttackTree.subtree v := by rfl

/-- Success probability on a restricted cdp-AT. -/
@[simp]
theorem subtree_prob (P : CdpAttackTree V) (v : V) (b : (P.subtree v).tree.Bas) :
    (P.subtree v).prob b = P.prob ⟨b.1.1, b.2⟩ := by rfl

end Subtree

section Helpers

private lemma prod_bernoulli_factor_nonneg {V : Type*} (P : CdpAttackTree V) (b : P.tree.Bas)
    (u : Bool) : 0 ≤ (if u then (P.prob b : ℝ) else 1 - (P.prob b : ℝ)) := by
  have hb := (P.prob b).2
  cases u <;> simp only [↓reduceIte, Bool.false_eq_true]
  · linarith [hb.2]
  · exact hb.1

/-- Product-Bernoulli distribution identity: over any finite type `B`, summing independent
coordinate weights `if y b then p b else 1 - p b` over `y : B → Bool` supported on `S` equals `1`.
-/
private lemma sum_prod_bern_subset {B : Type*} [Fintype B] [DecidableEq B]
    (p : B → ℝ) (S : Finset B) :
    ∑ y : B → Bool, (if ∀ b, (y b = true → b ∈ S) then
      ∏ b ∈ S, (if y b then p b else 1 - p b) else 0) = 1 := by
  induction S using Finset.induction_on with
  | empty =>
    have huniq : ∀ y : B → Bool, (∀ b, y b = true → b ∈ (∅ : Finset B)) ↔ y = fun _ ↦ false := by
      intro y
      refine ⟨fun h ↦ funext fun b ↦ ?_, fun h b hb ↦ by rw [h] at hb; cases hb⟩
      cases hy : y b
      · rfl
      · exact False.elim (Finset.notMem_empty b (h b hy))
    simp only [Finset.prod_empty]
    rw [Finset.sum_eq_single (fun _ ↦ false)]
    · simp
    · intro y _ hy
      rw [ite_eq_right]
      rwa [huniq]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | @insert a S ha ih =>
    let f0 (y : B → Bool) : B → Bool := fun b ↦ if b = a then false else y b
    let f1 (y : B → Bool) : B → Bool := fun b ↦ if b = a then true else y b
    let T0 : Finset (B → Bool) := Finset.univ.filter fun y ↦ y a = false
    let T1 : Finset (B → Bool) := Finset.univ.filter fun y ↦ y a = true
    have hpart : (Finset.univ : Finset (B → Bool)) = T0 ∪ T1 := by
      ext y; simp only [T0, T1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases y a <;> simp
    have hdisj : Disjoint T0 T1 := Finset.disjoint_left.mpr fun y h0 h1 ↦ by
      simp only [T0, T1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
      rw [h0] at h1; exact Bool.false_ne_true h1
    have hbij : Finset.sum T1 (fun y ↦ if ∀ b, y b = true → b ∈ insert a S then
        ∏ b ∈ insert a S, (if y b then p b else 1 - p b) else 0) =
        p a * ∑ y ∈ T0, if ∀ b, y b = true → b ∈ S then
          ∏ b ∈ S, (if y b then p b else 1 - p b) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun y _ ↦ f0 y) (fun _ _ ↦ by simp [T0, f0]) ?_ ?_ ?_
      · intro y₁ hy₁ y₂ hy₂ heq
        simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
        ext b
        by_cases hba : b = a
        · subst hba; rw [hy₁, hy₂]
        · exact by simpa [f0, hba] using congrFun heq b
      · intro y hy
        simp only [T0, T1, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        refine ⟨f1 y, by simp [f1], funext fun b ↦ ?_⟩
        by_cases hba : b = a
        · subst hba; simpa [f0, f1] using hy.symm
        · simp [f0, f1, hba]
      · intro y hy
        simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hcond : (∀ b, y b = true → b ∈ insert a S) ↔ (∀ b, f0 y b = true → b ∈ S) := by
          refine ⟨fun h b hb ↦ ?_, fun h b hb ↦ ?_⟩
          · by_cases hba : b = a
            · subst hba; simp [f0] at hb
            · exact (Finset.mem_insert.mp (h b (by simpa [f0, hba] using hb))).resolve_left hba
          · by_cases hba : b = a
            · subst hba; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (h b (by simpa [f0, hba] using hb))
        have hprod : ∏ b ∈ insert a S, (if y b then p b else 1 - p b) =
            p a * ∏ b ∈ S, (if f0 y b then p b else 1 - p b) := by
          rw [Finset.prod_insert ha, hy, ite_eq_left rfl]
          congr 1
          refine Finset.prod_congr rfl fun b hb ↦ ?_
          have hba : b ≠ a := fun h ↦ ha (h ▸ hb)
          simp [f0, hba]
        simp only [hcond]; split_ifs <;> [exact hprod; ring]
    have h0term : Finset.sum T0 (fun y ↦ if ∀ b, y b = true → b ∈ insert a S then
        ∏ b ∈ insert a S, (if y b then p b else 1 - p b) else 0) =
        (1 - p a) * ∑ y ∈ T0, if ∀ b, y b = true → b ∈ S then
          ∏ b ∈ S, (if y b then p b else 1 - p b) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hcond : (∀ b, y b = true → b ∈ insert a S) ↔ (∀ b, y b = true → b ∈ S) := by
        refine ⟨fun h b hb ↦ ?_, fun h b hb ↦ Finset.mem_insert_of_mem (h b hb)⟩
        have hba : b ≠ a := fun h' ↦ by rw [h', hy] at hb; cases hb
        exact (Finset.mem_insert.mp (h b hb)).resolve_left hba
      have hprod : ∏ b ∈ insert a S, (if y b then p b else 1 - p b) =
          (1 - p a) * ∏ b ∈ S, (if y b then p b else 1 - p b) := by
        rw [Finset.prod_insert ha, hy, ite_eq_right Bool.false_ne_true]
      simp only [hcond]; split_ifs <;> [exact hprod; ring]
    have hT0eq : ∑ y ∈ T0, (if ∀ b, y b = true → b ∈ S then
        ∏ b ∈ S, (if y b then p b else 1 - p b) else 0) = 1 := by
      have hzero : ∑ y ∈ T1, (if ∀ b, y b = true → b ∈ S then
          ∏ b ∈ S, (if y b then p b else 1 - p b) else 0) = 0 := by
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rw [ite_eq_right]; exact fun h ↦ ha (h a hy)
      have hsum : (∑ y ∈ T0, if ∀ b, y b = true → b ∈ S then
          ∏ b ∈ S, (if y b then p b else 1 - p b) else 0) +
          (∑ y ∈ T1, if ∀ b, y b = true → b ∈ S then
            ∏ b ∈ S, (if y b then p b else 1 - p b) else 0) = 1 := by
        rw [← Finset.sum_union hdisj, ← hpart]; exact ih
      linarith
    rw [hpart, Finset.sum_union hdisj, h0term, hbij, hT0eq]; ring

private lemma structureFun_eq_of_eqOn_subtreeNodes {V : Type*} [Finite V] {T : AttackTree V}
    {x y : T.Attack} {w : V} (hxy : ∀ b : T.Bas, b.1 ∈ T.subtreeNodes w → x b = y b) :
    T.structureFun x w = T.structureFun y w := by
  induction w using (AttackTree.wellFounded_revTransGen T).induction with
  | h w ih =>
    cases hw : T.nodeType w with
    | bas =>
      rw [AttackTree.structureFun_bas x hw, AttackTree.structureFun_bas y hw]
      exact hxy ⟨w, hw⟩ (T.self_mem_subtreeNodes w)
    | or =>
      apply Bool.eq_iff_iff.mpr
      rw [AttackTree.structureFun_or_eq_true x hw, AttackTree.structureFun_or_eq_true y hw]
      constructor
      · rintro ⟨u, hwu, hxu⟩
        refine ⟨u, hwu, ?_⟩
        rw [← ih u (TransGen.single hwu) fun b hb ↦ hxy b (ReflTransGen.head hwu hb)]
        exact hxu
      · rintro ⟨u, hwu, hyu⟩
        refine ⟨u, hwu, ?_⟩
        rw [ih u (TransGen.single hwu) fun b hb ↦ hxy b (ReflTransGen.head hwu hb)]
        exact hyu
    | and =>
      apply Bool.eq_iff_iff.mpr
      rw [AttackTree.structureFun_and_eq_true x hw, AttackTree.structureFun_and_eq_true y hw]
      constructor
      · intro hall u hwu
        rw [← ih u (TransGen.single hwu) fun b hb ↦ hxy b (ReflTransGen.head hwu hb)]
        exact hall u hwu
      · intro hall u hwu
        rw [ih u (TransGen.single hwu) fun b hb ↦ hxy b (ReflTransGen.head hwu hb)]
        exact hall u hwu

end Helpers

section ActualizedProb
variable {V : Type*} [Fintype V]

/-- Product-Bernoulli probability `P(Y_x = y)` that attack `x` actualizes as `y`: equal to
`∏_{b : x b = true} p(b)^{y b} (1 - p(b))^{1 - y b}` when `y ≤ x`, and `0` otherwise. -/
noncomputable def actualizedProb (P : CdpAttackTree V) (x y : P.tree.Attack) : ℝ :=
  if y ≤ x then
    ∏ b ∈ Finset.univ.filter (fun b ↦ x b = true),
      if y b then (P.prob b : ℝ) else 1 - (P.prob b : ℝ)
  else 0

/-- Definitional unfolding of `CdpAttackTree.actualizedProb`. -/
lemma actualizedProb_def (P : CdpAttackTree V) (x y : P.tree.Attack) :
    P.actualizedProb x y =
      if y ≤ x then
        ∏ b ∈ Finset.univ.filter (fun b ↦ x b = true),
          if y b then (P.prob b : ℝ) else 1 - (P.prob b : ℝ)
      else 0 := by rfl

/-- `P.actualizedProb x y` is nonnegative for all attacks `x, y`. -/
theorem actualizedProb_nonneg (P : CdpAttackTree V) (x y : P.tree.Attack) :
    0 ≤ P.actualizedProb x y := by
  rw [actualizedProb_def]
  split_ifs
  · exact Finset.prod_nonneg fun b _ ↦ prod_bernoulli_factor_nonneg P b (y b)
  · exact le_rfl

end ActualizedProb

section General
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The probabilities `P.actualizedProb x y` sum to `1` over all `y : P.tree.Attack`. -/
theorem sum_actualizedProb (P : CdpAttackTree V) (x : P.tree.Attack) :
    ∑ y : P.tree.Attack, P.actualizedProb x y = 1 := by
  have hle : ∀ y : P.tree.Attack,
      (y ≤ x) ↔ ∀ b, y b = true → b ∈ Finset.univ.filter (fun b ↦ x b = true) := by
    intro y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.le_def]
    refine ⟨fun h b hb ↦ Bool.eq_true_of_true_le (hb ▸ h b), fun h b ↦ ?_⟩
    cases hy : y b
    · exact Bool.false_le _
    · rw [h b hy]
  have hrewrite : ∀ y : P.tree.Attack, P.actualizedProb x y =
      if ∀ b, y b = true → b ∈ Finset.univ.filter (fun b ↦ x b = true) then
        ∏ b ∈ Finset.univ.filter (fun b ↦ x b = true),
          if y b then (P.prob b : ℝ) else 1 - (P.prob b : ℝ)
      else 0 := fun y ↦ by rw [actualizedProb_def]; simp only [hle y]
  simp_rw [hrewrite]
  exact sum_prod_bern_subset (fun b ↦ (P.prob b : ℝ)) (Finset.univ.filter fun b ↦ x b = true)

omit [DecidableEq V] in
/-- `P.actualizedProb x y ≤ 1` for all attacks `x, y`. -/
theorem actualizedProb_le_one (P : CdpAttackTree V) (x y : P.tree.Attack) :
    P.actualizedProb x y ≤ 1 := by
  classical
  rw [← P.sum_actualizedProb x]
  exact Finset.single_le_sum (fun z _ ↦ P.actualizedProb_nonneg x z) (Finset.mem_univ y)

/-- The actualized attack distribution `Y_x` as a `PMF P.tree.Attack`. -/
noncomputable def actualizedPMF (P : CdpAttackTree V) (x : P.tree.Attack) : PMF P.tree.Attack :=
  PMF.ofFintype (fun y ↦ ENNReal.ofReal (P.actualizedProb x y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ P.actualizedProb_nonneg x y),
      P.sum_actualizedProb, ENNReal.ofReal_one])

/-- Pointwise evaluation of `CdpAttackTree.actualizedPMF`. -/
@[simp]
theorem actualizedPMF_apply (P : CdpAttackTree V) (x y : P.tree.Attack) :
    P.actualizedPMF x y = ENNReal.ofReal (P.actualizedProb x y) := by rfl

/-- Expected damage `d̂_E(x) = E[d̂(Y_x)]` of an attack `x` in `ℝ≥0`. -/
noncomputable def expectedDamage (P : CdpAttackTree V) (x : P.tree.Attack) : NNReal :=
  ⟨∑ y : P.tree.Attack, P.actualizedProb x y * (P.toCdAttackTree.totalDamage y : ℝ),
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (P.actualizedProb_nonneg x y) (NNReal.coe_nonneg _)⟩

/-- Definitional unfolding of `CdpAttackTree.expectedDamage`. -/
lemma expectedDamage_def (P : CdpAttackTree V) (x : P.tree.Attack) :
    (P.expectedDamage x : ℝ) =
      ∑ y : P.tree.Attack, P.actualizedProb x y * (P.toCdAttackTree.totalDamage y : ℝ) := by rfl

/-- The probabilistic structure function `PS(x, v) = P(S(Y_x, v) = 1)` as a point in `[0, 1]`. -/
noncomputable def probStructureFun (P : CdpAttackTree V) (x : P.tree.Attack) (v : V) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨∑ y : P.tree.Attack, if P.tree.structureFun y v = true then P.actualizedProb x y else 0,
    ⟨Finset.sum_nonneg fun y _ ↦ by split_ifs; exacts [P.actualizedProb_nonneg x y, le_rfl],
     (Finset.sum_le_sum fun y _ ↦ by
       split_ifs
       · exact le_rfl
       · exact P.actualizedProb_nonneg x y).trans (P.sum_actualizedProb x).le⟩⟩

/-- Real value of `CdpAttackTree.probStructureFun`. -/
lemma probStructureFun_coe (P : CdpAttackTree V) (x : P.tree.Attack) (v : V) :
    (P.probStructureFun x v : ℝ) =
      ∑ y : P.tree.Attack, if P.tree.structureFun y v = true then P.actualizedProb x y else 0 :=
  by rfl

/-- Linearity of expectation for expected damage: `d̂_E(x) = ∑ v, PS(x, v) * d(v)`. -/
theorem expectedDamage_eq_sum_probStructureFun (P : CdpAttackTree V) (x : P.tree.Attack) :
    (P.expectedDamage x : ℝ) =
      ∑ v : V, (P.probStructureFun x v : ℝ) * (P.damage v : ℝ) := by
  rw [expectedDamage_def]
  simp_rw [CdAttackTree.totalDamage_def, NNReal.coe_sum]
  have h1 : ∀ y : P.tree.Attack,
      P.actualizedProb x y *
        ∑ v : V, ((if P.tree.structureFun y v then P.damage v else 0 : NNReal) : ℝ) =
      ∑ v : V, (if P.tree.structureFun y v = true then P.actualizedProb x y else 0) *
        (P.damage v : ℝ) := by
    intro y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    cases P.tree.structureFun y v <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [probStructureFun_coe, Finset.sum_mul]

/-- Evaluation of `probStructureFun` at a basic attack step `v`. -/
theorem probStructureFun_bas (P : CdpAttackTree V) (x : P.tree.Attack) {v : V}
    (hv : P.tree.nodeType v = .bas) :
    (P.probStructureFun x v : ℝ) = if x ⟨v, hv⟩ then (P.prob ⟨v, hv⟩ : ℝ) else 0 := by
  let b₀ : P.tree.Bas := ⟨v, hv⟩
  have hsum : (P.probStructureFun x v : ℝ) =
      ∑ y : P.tree.Attack, if y b₀ = true then P.actualizedProb x y else 0 := by
    rw [probStructureFun_coe]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [AttackTree.structureFun_bas y hv]
  rw [hsum]
  by_cases hxb : x b₀ = true
  · rw [ite_eq_left hxb]
    let S₀ : Finset P.tree.Bas := Finset.univ.filter fun b ↦ x b = true
    let S : Finset P.tree.Bas := S₀.erase b₀
    have hS_ins : insert b₀ S = S₀ := Finset.insert_erase (by simp [S₀, hxb])
    have hb₀_not : b₀ ∉ S := Finset.notMem_erase _ _
    let T1 : Finset P.tree.Attack := Finset.univ.filter fun y ↦ y b₀ = true
    let T0 : Finset P.tree.Attack := Finset.univ.filter fun y ↦ y b₀ = false
    have hpart : (Finset.univ : Finset P.tree.Attack) = T1 ∪ T0 := by
      ext y; simp only [T1, T0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases y b₀ <;> simp
    have hdisj : Disjoint T1 T0 := Finset.disjoint_left.mpr fun y h1 h0 ↦ by
      simp only [T1, T0, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h0
      rw [h1] at h0; exact Bool.false_ne_true h0.symm
    let swap (y : P.tree.Attack) : P.tree.Attack := fun b ↦ if b = b₀ then false else y b
    let unswap (z : P.tree.Attack) : P.tree.Attack := fun b ↦ if b = b₀ then true else z b
    let g (y : P.tree.Attack) : ℝ :=
      if ∀ b, y b = true → b ∈ S then
        ∏ b ∈ S, (if y b then (P.prob b : ℝ) else 1 - (P.prob b : ℝ))
      else 0
    have hsplit : ∑ y : P.tree.Attack, (if y b₀ = true then P.actualizedProb x y else 0) =
        ∑ y ∈ T1, P.actualizedProb x y := by
      rw [hpart, Finset.sum_union hdisj]
      have h1 : ∑ y ∈ T1, (if y b₀ = true then P.actualizedProb x y else 0) =
          ∑ y ∈ T1, P.actualizedProb x y :=
        Finset.sum_congr rfl fun y hy ↦ ite_eq_left (Finset.mem_filter.mp hy).2
      have h0 : ∑ y ∈ T0, (if y b₀ = true then P.actualizedProb x y else 0) = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          rw [(Finset.mem_filter.mp hy).2]; exact ite_eq_right Bool.false_ne_true
      rw [h1, h0, add_zero]
    have hbij : ∑ y ∈ T1, P.actualizedProb x y = (P.prob b₀ : ℝ) * ∑ z ∈ T0, g z := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun y _ ↦ swap y) (fun _ _ ↦ by simp [T0, swap]) ?_ ?_ ?_
      · intro y₁ hy₁ y₂ hy₂ heq
        simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
        ext b
        by_cases hbb : b = b₀
        · subst hbb; rw [hy₁, hy₂]
        · exact by simpa [swap, hbb] using congrFun heq b
      · intro z hz
        simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨unswap z, by simp [T1, unswap], funext fun b ↦ ?_⟩
        by_cases hbb : b = b₀
        · subst hbb; simpa [swap, unswap] using hz.symm
        · simp [swap, unswap, hbb]
      · intro y hy
        simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hcond : y ≤ x ↔ ∀ b, swap y b = true → b ∈ S := by
          refine ⟨fun hle b hb ↦ ?_, fun hsup b ↦ ?_⟩
          · by_cases hbb : b = b₀
            · subst hbb; simp [swap] at hb
            · have hyb : y b = true := by simpa [swap, hbb] using hb
              have hxb' : x b = true := Bool.eq_true_of_true_le (hyb ▸ hle b)
              exact Finset.mem_erase.mpr ⟨hbb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb'⟩⟩
          · by_cases hbb : b = b₀
            · subst hbb; rw [hxb]; exact Bool.le_true _
            · cases hyb : y b
              · exact Bool.false_le _
              · have hxmem := Finset.mem_filter.mp
                  (Finset.erase_subset _ _ (hsup b (by simpa [swap, hbb] using hyb)))
                rw [hxmem.2]
        have hprod : ∏ b ∈ S₀, (if y b then (P.prob b : ℝ) else 1 - (P.prob b : ℝ)) =
            (P.prob b₀ : ℝ) *
              ∏ b ∈ S, (if swap y b then (P.prob b : ℝ) else 1 - (P.prob b : ℝ)) := by
          rw [← hS_ins, Finset.prod_insert hb₀_not, hy, ite_eq_left rfl]
          congr 1
          refine Finset.prod_congr rfl fun b hb ↦ ?_
          have hbb : b ≠ b₀ := fun h ↦ hb₀_not (h ▸ hb)
          simp [swap, hbb]
        rw [actualizedProb_def]
        dsimp only [g]
        change (if y ≤ x then ∏ b ∈ S₀, (if y b then (P.prob b : ℝ) else 1 - (P.prob b : ℝ))
          else 0) = (P.prob b₀ : ℝ) * if ∀ b, swap y b = true → b ∈ S then
            ∏ b ∈ S, (if swap y b then (P.prob b : ℝ) else 1 - (P.prob b : ℝ)) else 0
        simp only [hcond]; split_ifs <;> [exact hprod; ring]
    have hT0 : ∑ z ∈ T0, g z = 1 := by
      have hT1 : ∑ z ∈ T1, g z = 0 := Finset.sum_eq_zero fun z hz ↦ by
        simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        dsimp only [g]; rw [ite_eq_right]; exact fun h ↦ hb₀_not (h b₀ hz)
      have htot : ∑ z : P.tree.Attack, g z = 1 :=
        sum_prod_bern_subset (fun b ↦ (P.prob b : ℝ)) S
      have hsum' : (∑ z ∈ T1, g z) + ∑ z ∈ T0, g z = 1 := by
        rw [← Finset.sum_union hdisj, ← hpart]; exact htot
      linarith
    rw [hsplit, hbij, hT0, mul_one]
  · rw [ite_eq_right hxb]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    split_ifs with hyb
    · rw [actualizedProb_def, ite_eq_right]
      exact fun hle ↦ hxb (Bool.eq_true_of_true_le (hyb ▸ hle b₀))
    · rfl

/-- All-zero attack has expected damage `0`. -/
@[simp]
theorem expectedDamage_bot (P : CdpAttackTree V) :
    P.expectedDamage (fun _ ↦ false) = 0 := by
  ext
  rw [expectedDamage_def, NNReal.coe_zero]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hy : y ≤ fun _ ↦ false
  · have hy0 : y = fun _ ↦ false := funext fun b ↦ Bool.eq_false_iff.mpr fun h ↦ by
      have hle := hy b
      rw [h] at hle
      exact Bool.false_ne_true (hle rfl)
    subst hy0; simp
  · simp [actualizedProb_def, hy]

section TreelikeRecurrence

/-- Independence of `structureFun` on disjoint descendant subtrees under `actualizedProb`: if
`subtreeNodes v₁` and `subtreeNodes v₂` are disjoint, then `S(Y_x, v₁)` and `S(Y_x, v₂)` are
independent under `Y_x`. -/
theorem probStructureFun_and_eq_mul_of_disjoint (P : CdpAttackTree V) (x : P.tree.Attack)
    {v₁ v₂ : V} (hdisj : Disjoint (P.tree.subtreeNodes v₁) (P.tree.subtreeNodes v₂)) :
    ∑ y : P.tree.Attack,
      (if P.tree.structureFun y v₁ = true ∧ P.tree.structureFun y v₂ = true
        then P.actualizedProb x y else 0) =
      (P.probStructureFun x v₁ : ℝ) * (P.probStructureFun x v₂ : ℝ) := by
  classical
  let S₁ : Finset P.tree.Bas := Finset.univ.filter fun b ↦ b.1 ∈ P.tree.subtreeNodes v₁
  let S₂ : Finset P.tree.Bas := Finset.univ.filter fun b ↦ b.1 ∈ P.tree.subtreeNodes v₂
  let R : Finset P.tree.Bas := (S₁ ∪ S₂)ᶜ
  have hdisjS : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦
    Set.disjoint_left.mp hdisj (Finset.mem_filter.mp hb₁).2 (Finset.mem_filter.mp hb₂).2
  let e : P.tree.Bas ≃ ↥S₁ ⊕ ↥S₂ ⊕ ↥R :=
    { toFun := fun b ↦
        if h1 : b ∈ S₁ then .inl ⟨b, h1⟩
        else if h2 : b ∈ S₂ then .inr (.inl ⟨b, h2⟩)
        else .inr (.inr ⟨b, by simp [R, h1, h2]⟩)
      invFun := fun s ↦ match s with
        | .inl b => b.1 | .inr (.inl b) => b.1 | .inr (.inr b) => b.1
      left_inv := fun b ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, hb⟩
        · simp [hb]
        · simp [Finset.disjoint_right.mp hdisjS hb, hb]
        · simp only [R, Finset.mem_compl, Finset.mem_union, not_or] at hb; simp [hb.1, hb.2] }
  let eFun : P.tree.Attack ≃ ((↥S₁ → Bool) × (↥S₂ → Bool) × (↥R → Bool)) :=
    { toFun := fun y ↦ (fun b ↦ y b.1, fun b ↦ y b.1, fun b ↦ y b.1)
      invFun := fun t b ↦ match e b with
        | .inl b₁ => t.1 b₁ | .inr (.inl b₂) => t.2.1 b₂ | .inr (.inr b₀) => t.2.2 b₀
      left_inv := fun y ↦ by
        ext b; dsimp only
        rcases he : e b with b₁ | b₂ | b₀
        · have hb : e.symm (e b) = b₁.1 := by rw [he]; rfl
          rw [e.symm_apply_apply] at hb; rw [hb]
        · have hb : e.symm (e b) = b₂.1 := by rw [he]; rfl
          rw [e.symm_apply_apply] at hb; rw [hb]
        · have hb : e.symm (e b) = b₀.1 := by rw [he]; rfl
          rw [e.symm_apply_apply] at hb; rw [hb]
      right_inv := fun ⟨y₁, y₂, y₀⟩ ↦ by
        ext b
        · have he : e b.1 = .inl b := by simp [e, b.2]
          simp [he]
        · have he : e b.1 = .inr (.inl b) := by
            simp [e, Finset.disjoint_right.mp hdisjS b.2, b.2]
          simp [he]
        · have h12 : b.1 ∉ S₁ ∧ b.1 ∉ S₂ := by simpa [R] using b.2
          have he : e b.1 = .inr (.inr b) := by simp [e, h12.1, h12.2]
          simp [he] }
  let f₁ : (↥S₁ → Bool) → Bool := fun y₁ ↦
    P.tree.structureFun (fun b ↦ if h : b ∈ S₁ then y₁ ⟨b, h⟩ else false) v₁
  let f₂ : (↥S₂ → Bool) → Bool := fun y₂ ↦
    P.tree.structureFun (fun b ↦ if h : b ∈ S₂ then y₂ ⟨b, h⟩ else false) v₂
  have hf₁ : ∀ y : P.tree.Attack, P.tree.structureFun y v₁ = f₁ (eFun y).1 := fun y ↦
    structureFun_eq_of_eqOn_subtreeNodes fun b hb ↦ by
      have hmem : b ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      simp [hmem, eFun]
  have hf₂ : ∀ y : P.tree.Attack, P.tree.structureFun y v₂ = f₂ (eFun y).2.1 := fun y ↦
    structureFun_eq_of_eqOn_subtreeNodes fun b hb ↦ by
      have hmem : b ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      simp [hmem, eFun]
  let A₁ : Finset ↥S₁ := Finset.univ.filter fun b ↦ x b.1 = true
  let A₂ : Finset ↥S₂ := Finset.univ.filter fun b ↦ x b.1 = true
  let A₀ : Finset ↥R := Finset.univ.filter fun b ↦ x b.1 = true
  let w (b : P.tree.Bas) (u : Bool) : ℝ := if u then (P.prob b : ℝ) else 1 - (P.prob b : ℝ)
  let P₁ (y₁ : ↥S₁ → Bool) : ℝ :=
    if ∀ b, y₁ b = true → b ∈ A₁ then ∏ b ∈ A₁, w b.1 (y₁ b) else 0
  let P₂ (y₂ : ↥S₂ → Bool) : ℝ :=
    if ∀ b, y₂ b = true → b ∈ A₂ then ∏ b ∈ A₂, w b.1 (y₂ b) else 0
  let P₀ (y₀ : ↥R → Bool) : ℝ :=
    if ∀ b, y₀ b = true → b ∈ A₀ then ∏ b ∈ A₀, w b.1 (y₀ b) else 0
  have hact : ∀ y : P.tree.Attack,
      P.actualizedProb x y = P₁ (eFun y).1 * P₂ (eFun y).2.1 * P₀ (eFun y).2.2 := by
    intro y
    have hcond : y ≤ x ↔ (∀ b, (eFun y).1 b = true → b ∈ A₁) ∧
        (∀ b, (eFun y).2.1 b = true → b ∈ A₂) ∧
        (∀ b, (eFun y).2.2 b = true → b ∈ A₀) := by
      refine ⟨fun hle ↦ ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_⟩, fun ⟨h1, h2, h0⟩ b ↦ ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_true_le (hb ▸ hle b.1)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_true_le (hb ▸ hle b.1)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_true_le (hb ▸ hle b.1)⟩
      · cases hyb : y b
        · exact Bool.false_le _
        · by_cases hb1 : b ∈ S₁
          · rw [(Finset.mem_filter.mp (h1 ⟨b, hb1⟩ hyb)).2]
          · by_cases hb2 : b ∈ S₂
            · rw [(Finset.mem_filter.mp (h2 ⟨b, hb2⟩ hyb)).2]
            · rw [(Finset.mem_filter.mp (h0 ⟨b, by simp [R, hb1, hb2]⟩ hyb)).2]
    have hprod : ∏ b ∈ Finset.univ.filter (fun b ↦ x b = true), w b (y b) =
        (∏ b ∈ A₁, w b.1 ((eFun y).1 b)) * (∏ b ∈ A₂, w b.1 ((eFun y).2.1 b)) *
          (∏ b ∈ A₀, w b.1 ((eFun y).2.2 b)) := by
      rw [Finset.prod_filter]
      let g : ↥S₁ ⊕ ↥S₂ ⊕ ↥R → ℝ := fun s ↦ match s with
        | .inl b => if x b.1 = true then w b.1 (y b.1) else 1
        | .inr (.inl b) => if x b.1 = true then w b.1 (y b.1) else 1
        | .inr (.inr b) => if x b.1 = true then w b.1 (y b.1) else 1
      have heq : ∏ b : P.tree.Bas, (if x b = true then w b (y b) else 1) = ∏ s, g s := by
        refine Fintype.prod_equiv e _ g fun b ↦ ?_
        by_cases h1 : b ∈ S₁
        · have he : e b = .inl ⟨b, h1⟩ := by simp [e, h1]
          simp [he, g]
        · by_cases h2 : b ∈ S₂
          · have he : e b = .inr (.inl ⟨b, h2⟩) := by simp [e, h1, h2]
            simp [he, g]
          · have he : e b = .inr (.inr ⟨b, by simp [R, h1, h2]⟩) := by simp [e, h1, h2]
            simp [he, g]
      rw [heq, Fintype.prod_sum_type, Fintype.prod_sum_type, ← mul_assoc]
      simp only [g, A₁, A₂, A₀, Finset.prod_filter]
      rfl
    rw [actualizedProb_def]
    dsimp only [P₁, P₂, P₀]
    by_cases hyx : y ≤ x
    · have h120 := hcond.mp hyx
      rw [ite_eq_left hyx, ite_eq_left h120.1, ite_eq_left h120.2.1, ite_eq_left h120.2.2, hprod]
    · rw [ite_eq_right hyx]
      by_cases h1 : ∀ b, (eFun y).1 b = true → b ∈ A₁
      · by_cases h2 : ∀ b, (eFun y).2.1 b = true → b ∈ A₂
        · have h0 : ¬ ∀ b, (eFun y).2.2 b = true → b ∈ A₀ :=
            fun h0 ↦ hyx (hcond.mpr ⟨h1, h2, h0⟩)
          rw [ite_eq_right h0]; ring
        · rw [ite_eq_right h2]; ring
      · rw [ite_eq_right h1]; ring
  have hsum1 : ∑ y₁ : ↥S₁ → Bool, P₁ y₁ = 1 :=
    sum_prod_bern_subset (fun b : ↥S₁ ↦ (P.prob b.1 : ℝ)) A₁
  have hsum2 : ∑ y₂ : ↥S₂ → Bool, P₂ y₂ = 1 :=
    sum_prod_bern_subset (fun b : ↥S₂ ↦ (P.prob b.1 : ℝ)) A₂
  have hsum0 : ∑ y₀ : ↥R → Bool, P₀ y₀ = 1 :=
    sum_prod_bern_subset (fun b : ↥R ↦ (P.prob b.1 : ℝ)) A₀
  have hLHS : ∑ y : P.tree.Attack,
      (if P.tree.structureFun y v₁ = true ∧ P.tree.structureFun y v₂ = true
        then P.actualizedProb x y else 0) =
      (∑ y₁ : ↥S₁ → Bool, if f₁ y₁ = true then P₁ y₁ else 0) *
        (∑ y₂ : ↥S₂ → Bool, if f₂ y₂ = true then P₂ y₂ else 0) := by
    have hstep : ∀ y : P.tree.Attack,
        (if P.tree.structureFun y v₁ = true ∧ P.tree.structureFun y v₂ = true
          then P.actualizedProb x y else 0) =
        (if f₁ (eFun y).1 = true then P₁ (eFun y).1 else 0) *
          (if f₂ (eFun y).2.1 = true then P₂ (eFun y).2.1 else 0) * P₀ (eFun y).2.2 := fun y ↦ by
      rw [hf₁ y, hf₂ y, hact y]
      by_cases h1 : f₁ (eFun y).1 = true <;> by_cases h2 : f₂ (eFun y).2.1 = true <;> simp [h1, h2]
    simp_rw [hstep]
    rw [Fintype.sum_equiv eFun _ (fun t ↦
      (if f₁ t.1 = true then P₁ t.1 else 0) *
        (if f₂ t.2.1 = true then P₂ t.2.1 else 0) * P₀ t.2.2) (fun _ ↦ rfl)]
    simp_rw [Fintype.sum_prod_type]
    have hpull0 : ∀ y₁ y₂, ∑ y₀, ((if f₁ y₁ = true then P₁ y₁ else 0) *
        (if f₂ y₂ = true then P₂ y₂ else 0) * P₀ y₀) =
        (if f₁ y₁ = true then P₁ y₁ else 0) * (if f₂ y₂ = true then P₂ y₂ else 0) :=
      fun y₁ y₂ ↦ by rw [← Finset.mul_sum, hsum0, mul_one]
    simp_rw [hpull0, ← Finset.mul_sum, ← Finset.sum_mul]
  have hRHS1 : (P.probStructureFun x v₁ : ℝ) =
      ∑ y₁ : ↥S₁ → Bool, if f₁ y₁ = true then P₁ y₁ else 0 := by
    rw [probStructureFun_coe]
    have hstep : ∀ y : P.tree.Attack,
        (if P.tree.structureFun y v₁ = true then P.actualizedProb x y else 0) =
        (if f₁ (eFun y).1 = true then P₁ (eFun y).1 else 0) *
          P₂ (eFun y).2.1 * P₀ (eFun y).2.2 := fun y ↦ by
      rw [hf₁ y, hact y]; by_cases h1 : f₁ (eFun y).1 = true <;> simp [h1]
    simp_rw [hstep]
    rw [Fintype.sum_equiv eFun _ (fun t ↦
      (if f₁ t.1 = true then P₁ t.1 else 0) * P₂ t.2.1 * P₀ t.2.2) (fun _ ↦ rfl)]
    simp_rw [Fintype.sum_prod_type]
    have hpull0 : ∀ y₁ y₂, ∑ y₀, ((if f₁ y₁ = true then P₁ y₁ else 0) * P₂ y₂ * P₀ y₀) =
        (if f₁ y₁ = true then P₁ y₁ else 0) * P₂ y₂ :=
      fun y₁ y₂ ↦ by rw [← Finset.mul_sum, hsum0, mul_one]
    simp_rw [hpull0, ← Finset.mul_sum, hsum2, mul_one]
  have hRHS2 : (P.probStructureFun x v₂ : ℝ) =
      ∑ y₂ : ↥S₂ → Bool, if f₂ y₂ = true then P₂ y₂ else 0 := by
    rw [probStructureFun_coe]
    have hstep : ∀ y : P.tree.Attack,
        (if P.tree.structureFun y v₂ = true then P.actualizedProb x y else 0) =
        P₁ (eFun y).1 * (if f₂ (eFun y).2.1 = true then P₂ (eFun y).2.1 else 0) *
          P₀ (eFun y).2.2 := fun y ↦ by
      rw [hf₂ y, hact y]; by_cases h2 : f₂ (eFun y).2.1 = true <;> simp [h2]
    simp_rw [hstep]
    rw [Fintype.sum_equiv eFun _ (fun t ↦
      P₁ t.1 * (if f₂ t.2.1 = true then P₂ t.2.1 else 0) * P₀ t.2.2) (fun _ ↦ rfl)]
    simp_rw [Fintype.sum_prod_type]
    have hpull0 : ∀ y₁ y₂, ∑ y₀, (P₁ y₁ * (if f₂ y₂ = true then P₂ y₂ else 0) * P₀ y₀) =
        P₁ y₁ * (if f₂ y₂ = true then P₂ y₂ else 0) :=
      fun y₁ y₂ ↦ by rw [← Finset.mul_sum, hsum0, mul_one]
    simp_rw [hpull0, ← Finset.mul_sum, ← Finset.sum_mul, hsum1, one_mul]
  rw [hLHS, hRHS1, hRHS2]

/-- In a treelike attack tree, the probabilistic structure function at an `AND`-gate `v` with two
distinct children `v₁, v₂` equals the product `PS(x, v₁) * PS(x, v₂)`. -/
theorem probStructureFun_and_of_isTreelike (P : CdpAttackTree V) (htree : P.tree.IsTreelike)
    (x : P.tree.Attack) {v v₁ v₂ : V} (hv : P.tree.nodeType v = .and)
    (hch : P.tree.children v = {v₁, v₂}) (hne : v₁ ≠ v₂) :
    (P.probStructureFun x v : ℝ) =
      (P.probStructureFun x v₁ : ℝ) * (P.probStructureFun x v₂ : ℝ) := by
  have hv₁ : P.tree.graph.Adj v v₁ := AttackTree.mem_children_iff.mp (by rw [hch]; simp)
  have hv₂ : P.tree.graph.Adj v v₂ := AttackTree.mem_children_iff.mp (by rw [hch]; simp)
  have hdisj := (AttackTree.disjoint_subtreeNodes_of_isTreelike htree hv₁ hv₂ hne).1
  rw [probStructureFun_coe, ← P.probStructureFun_and_eq_mul_of_disjoint x hdisj]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hiff : P.tree.structureFun y v = true ↔
      P.tree.structureFun y v₁ = true ∧ P.tree.structureFun y v₂ = true := by
    rw [AttackTree.structureFun_and_eq_true y hv]
    simp_rw [← AttackTree.mem_children_iff, hch, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h ↦ ⟨h v₁ (.inl rfl), h v₂ (.inr rfl)⟩,
      fun ⟨h1, h2⟩ w hw ↦ hw.elim (fun h ↦ h ▸ h1) (fun h ↦ h ▸ h2)⟩
  simp only [hiff]

/-- In a treelike attack tree, the probabilistic structure function at an `OR`-gate `v` with two
distinct children `v₁, v₂` equals `PS(x, v₁) + PS(x, v₂) - PS(x, v₁) * PS(x, v₂)`. -/
theorem probStructureFun_or_of_isTreelike (P : CdpAttackTree V) (htree : P.tree.IsTreelike)
    (x : P.tree.Attack) {v v₁ v₂ : V} (hv : P.tree.nodeType v = .or)
    (hch : P.tree.children v = {v₁, v₂}) (hne : v₁ ≠ v₂) :
    (P.probStructureFun x v : ℝ) =
      (P.probStructureFun x v₁ : ℝ) + (P.probStructureFun x v₂ : ℝ) -
        (P.probStructureFun x v₁ : ℝ) * (P.probStructureFun x v₂ : ℝ) := by
  have hv₁ : P.tree.graph.Adj v v₁ := AttackTree.mem_children_iff.mp (by rw [hch]; simp)
  have hv₂ : P.tree.graph.Adj v v₂ := AttackTree.mem_children_iff.mp (by rw [hch]; simp)
  have hdisj := (AttackTree.disjoint_subtreeNodes_of_isTreelike htree hv₁ hv₂ hne).1
  have hind := P.probStructureFun_and_eq_mul_of_disjoint x hdisj
  rw [probStructureFun_coe]
  have hsum : ∑ y : P.tree.Attack,
      (if P.tree.structureFun y v = true then P.actualizedProb x y else 0) =
      ∑ y : P.tree.Attack,
        ((if P.tree.structureFun y v₁ = true then P.actualizedProb x y else 0) +
         (if P.tree.structureFun y v₂ = true then P.actualizedProb x y else 0) -
         (if P.tree.structureFun y v₁ = true ∧ P.tree.structureFun y v₂ = true
           then P.actualizedProb x y else 0)) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hiff : P.tree.structureFun y v = true ↔
        P.tree.structureFun y v₁ = true ∨ P.tree.structureFun y v₂ = true := by
      rw [AttackTree.structureFun_or_eq_true y hv]
      simp_rw [← AttackTree.mem_children_iff, hch, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨w, hw, htrue⟩ ↦ hw.elim (fun h ↦ .inl (h ▸ htrue)) (fun h ↦ .inr (h ▸ htrue)),
        fun h ↦ h.elim (fun h1 ↦ ⟨v₁, .inl rfl, h1⟩) (fun h2 ↦ ⟨v₂, .inr rfl, h2⟩)⟩
    simp only [hiff]
    by_cases h1 : P.tree.structureFun y v₁ = true <;>
      by_cases h2 : P.tree.structureFun y v₂ = true <;> simp [h1, h2]
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← probStructureFun_coe,
    ← probStructureFun_coe, hind]

/-- Restriction invariance of `probStructureFun` on a sub-attack tree `P.subtree v`: if `x_v`
agrees with `x` on the BASs of `P.subtree v`, then `PS_v(x_v, w) = PS(x, w)` for all
`w ∈ N_v`. -/
theorem probStructureFun_subtree_eq (P : CdpAttackTree V) (v : V)
    [Fintype (P.tree.subtreeNodes v)] (x : P.tree.Attack)
    (x_v : (P.subtree v).tree.Attack)
    (hx : ∀ b : (P.subtree v).tree.Bas, x_v b = x ⟨b.1.1, b.2⟩)
    (w : P.tree.subtreeNodes v) :
    ((P.subtree v).probStructureFun x_v w : ℝ) = (P.probStructureFun x w.1 : ℝ) := by
  classical
  let S : Finset P.tree.Bas := Finset.univ.filter fun b ↦ b.1 ∈ P.tree.subtreeNodes v
  let Bv := (P.subtree v).tree.Bas
  let e : P.tree.Bas ≃ Bv ⊕ ↥Sᶜ :=
    { toFun := fun b ↦
        if h : b ∈ S then .inl ⟨⟨b.1, (Finset.mem_filter.mp h).2⟩, b.2⟩
        else .inr ⟨b, Finset.mem_compl.mpr h⟩
      invFun := fun s ↦ match s with | .inl b => ⟨b.1.1, b.2⟩ | .inr b => b.1
      left_inv := fun b ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨⟨b, hb⟩, hbt⟩ | ⟨b, hb⟩
        · have hmem : (⟨b, hbt⟩ : P.tree.Bas) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
          simp [hmem]
        · have hnot : b ∉ S := Finset.mem_compl.mp hb
          simp [hnot] }
  let eFun : P.tree.Attack ≃ (Bv → Bool) × (↥Sᶜ → Bool) :=
    { toFun := fun y ↦ (fun b ↦ y ⟨b.1.1, b.2⟩, fun b ↦ y b.1)
      invFun := fun t b ↦ match e b with | .inl bv => t.1 bv | .inr bc => t.2 bc
      left_inv := fun y ↦ by
        ext b; dsimp only
        rcases he : e b with bv | bc
        · have hb : e.symm (e b) = ⟨bv.1.1, bv.2⟩ := by rw [he]; rfl
          rw [e.symm_apply_apply] at hb; rw [hb]
        · have hb : e.symm (e b) = bc.1 := by rw [he]; rfl
          rw [e.symm_apply_apply] at hb; rw [hb]
      right_inv := fun ⟨yv, yc⟩ ↦ by
        ext b
        · have hmem : (⟨b.1.1, b.2⟩ : P.tree.Bas) ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.1.2⟩
          have he : e ⟨b.1.1, b.2⟩ = .inl b := by simp [e, hmem]
          simp [he]
        · have hnot : b.1 ∉ S := Finset.mem_compl.mp b.2
          have he : e b.1 = .inr b := by simp [e, hnot]
          simp [he] }
  let A_out : Finset ↥Sᶜ := Finset.univ.filter fun b ↦ x b.1 = true
  let wgt (b : P.tree.Bas) (u : Bool) : ℝ := if u then (P.prob b : ℝ) else 1 - (P.prob b : ℝ)
  let P_out (yc : ↥Sᶜ → Bool) : ℝ :=
    if ∀ b, yc b = true → b ∈ A_out then ∏ b ∈ A_out, wgt b.1 (yc b) else 0
  have hact : ∀ y : P.tree.Attack,
      P.actualizedProb x y = (P.subtree v).actualizedProb x_v (eFun y).1 * P_out (eFun y).2 := by
    intro y
    have hcond : y ≤ x ↔ (eFun y).1 ≤ x_v ∧ ∀ b, (eFun y).2 b = true → b ∈ A_out := by
      refine ⟨fun hle ↦ ⟨fun b ↦ ?_, fun b hb ↦ ?_⟩, fun ⟨h1, h2⟩ b ↦ ?_⟩
      · rw [hx b]; exact hle ⟨b.1.1, b.2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_true_le (hb ▸ hle b.1)⟩
      · cases hyb : y b
        · exact Bool.false_le _
        · by_cases hbS : b ∈ S
          · have hbv : (eFun y).1 ⟨⟨b.1, (Finset.mem_filter.mp hbS).2⟩, b.2⟩ = true := hyb
            have hle' := h1 ⟨⟨b.1, (Finset.mem_filter.mp hbS).2⟩, b.2⟩
            rw [hbv, hx] at hle'; exact hle'
          · rw [(Finset.mem_filter.mp (h2 ⟨b, Finset.mem_compl.mpr hbS⟩ hyb)).2]
    have hprod : ∏ b ∈ Finset.univ.filter (fun b ↦ x b = true), wgt b (y b) =
        (∏ b ∈ Finset.univ.filter (fun b : Bv ↦ x_v b = true),
          if (eFun y).1 b then ((P.subtree v).prob b : ℝ)
          else 1 - ((P.subtree v).prob b : ℝ)) *
        (∏ b ∈ A_out, wgt b.1 ((eFun y).2 b)) := by
      rw [Finset.prod_filter, Finset.prod_filter]
      let g : Bv ⊕ ↥Sᶜ → ℝ := fun s ↦ match s with
        | .inl b => if x_v b = true then
            (if (eFun y).1 b then ((P.subtree v).prob b : ℝ)
              else 1 - ((P.subtree v).prob b : ℝ))
          else 1
        | .inr b => if x b.1 = true then wgt b.1 ((eFun y).2 b) else 1
      have heq : ∏ b : P.tree.Bas, (if x b = true then wgt b (y b) else 1) = ∏ s, g s := by
        refine Fintype.prod_equiv e _ g fun b ↦ ?_
        by_cases hb : b ∈ S
        · have he : e b = .inl ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, b.2⟩ := by simp [e, hb]
          simp [he, g, hx, wgt, eFun]
        · have he : e b = .inr ⟨b, Finset.mem_compl.mpr hb⟩ := by simp [e, hb]
          simp [he, g, wgt, eFun]
      rw [heq, Fintype.prod_sum_type]
      simp only [g, A_out, Finset.prod_filter]
    rw [actualizedProb_def, actualizedProb_def]
    dsimp only [P_out]
    by_cases hyx : y ≤ x
    · have h12 := hcond.mp hyx
      rw [ite_eq_left hyx, ite_eq_left h12.1, ite_eq_left h12.2, hprod]
    · rw [ite_eq_right hyx]
      by_cases h1 : (eFun y).1 ≤ x_v
      · have h2 : ¬ ∀ b, (eFun y).2 b = true → b ∈ A_out := fun h2 ↦ hyx (hcond.mpr ⟨h1, h2⟩)
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  have hsum_out : ∑ yc : ↥Sᶜ → Bool, P_out yc = 1 :=
    sum_prod_bern_subset (fun b : ↥Sᶜ ↦ (P.prob b.1 : ℝ)) A_out
  rw [probStructureFun_coe, probStructureFun_coe]
  have hstep : ∀ y : P.tree.Attack,
      (if P.tree.structureFun y w.1 = true then P.actualizedProb x y else 0) =
      (if (P.subtree v).tree.structureFun (eFun y).1 w = true then
        (P.subtree v).actualizedProb x_v (eFun y).1 else 0) * P_out (eFun y).2 := fun y ↦ by
    have hsf : P.tree.structureFun y w.1 = (P.subtree v).tree.structureFun (eFun y).1 w :=
      (AttackTree.structureFun_subtree_eq v y w).symm
    rw [hsf, hact y]
    by_cases h : (P.subtree v).tree.structureFun (eFun y).1 w = true <;> simp [h]
  simp_rw [hstep]
  rw [Fintype.sum_equiv eFun _ (fun t ↦
    (if (P.subtree v).tree.structureFun t.1 w = true then
      (P.subtree v).actualizedProb x_v t.1 else 0) * P_out t.2) (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hsum_out, mul_one]
  exact Finset.sum_congr (congrArg (@Finset.univ (Bv → Bool)) (Subsingleton.elim _ _))
    fun _ _ ↦ rfl

/-- Expected damage on a sub-attack tree `P.subtree v` equals the sum of `PS(x, w) * d(w)` over
nodes `w ∈ N_v`. -/
theorem expectedDamage_subtree_eq (P : CdpAttackTree V) (v : V)
    [Fintype (P.tree.subtreeNodes v)] (x : P.tree.Attack)
    (x_v : (P.subtree v).tree.Attack)
    (hx : ∀ b : (P.subtree v).tree.Bas, x_v b = x ⟨b.1.1, b.2⟩) :
    ((P.subtree v).expectedDamage x_v : ℝ) =
      ∑ w : P.tree.subtreeNodes v, (P.probStructureFun x w.1 : ℝ) * (P.damage w.1 : ℝ) := by
  rw [expectedDamage_eq_sum_probStructureFun]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [probStructureFun_subtree_eq P v x x_v hx w]
  rfl

/-- Bottom-up expected damage recurrence on a treelike attack tree: for an internal node `v` with
distinct children `v₁ ≠ v₂`, `d̂_E(x_v) = d̂_E(x₁) + d̂_E(x₂) + PS(x, v) * d(v)`. -/
theorem expectedDamage_eq_add_of_isTreelike (P : CdpAttackTree V) (htree : P.tree.IsTreelike)
    {v v₁ v₂ : V} (hch : P.tree.children v = {v₁, v₂}) (hne : v₁ ≠ v₂)
    [Fintype (P.tree.subtreeNodes v)]
    [Fintype (P.tree.subtreeNodes v₁)]
    [Fintype (P.tree.subtreeNodes v₂)]
    (x : P.tree.Attack)
    (x_v : (P.subtree v).tree.Attack)
    (x₁ : (P.subtree v₁).tree.Attack)
    (x₂ : (P.subtree v₂).tree.Attack)
    (hxv : ∀ b : (P.subtree v).tree.Bas, x_v b = x ⟨b.1.1, b.2⟩)
    (hx₁ : ∀ b : (P.subtree v₁).tree.Bas, x₁ b = x ⟨b.1.1, b.2⟩)
    (hx₂ : ∀ b : (P.subtree v₂).tree.Bas, x₂ b = x ⟨b.1.1, b.2⟩) :
    ((P.subtree v).expectedDamage x_v : ℝ) =
      ((P.subtree v₁).expectedDamage x₁ : ℝ) + ((P.subtree v₂).expectedDamage x₂ : ℝ) +
        (P.probStructureFun x v : ℝ) * (P.damage v : ℝ) := by
  classical
  have hv₁ : P.tree.graph.Adj v v₁ := AttackTree.mem_children_iff.mp (by rw [hch]; simp)
  have hv₂ : P.tree.graph.Adj v v₂ := AttackTree.mem_children_iff.mp (by rw [hch]; simp)
  obtain ⟨hdisj, hnot1, hnot2⟩ :=
    AttackTree.disjoint_subtreeNodes_of_isTreelike htree hv₁ hv₂ hne
  rw [expectedDamage_subtree_eq P v x x_v hxv,
    expectedDamage_subtree_eq P v₁ x x₁ hx₁,
    expectedDamage_subtree_eq P v₂ x x₂ hx₂]
  let f (w : V) : ℝ := (P.probStructureFun x w : ℝ) * (P.damage w : ℝ)
  let S₀ : Finset V := Finset.univ.filter fun w ↦ w ∈ P.tree.subtreeNodes v
  let S₁ : Finset V := Finset.univ.filter fun w ↦ w ∈ P.tree.subtreeNodes v₁
  let S₂ : Finset V := Finset.univ.filter fun w ↦ w ∈ P.tree.subtreeNodes v₂
  have hmap : ∀ (u : V) [Fintype (P.tree.subtreeNodes u)],
      ∑ w : P.tree.subtreeNodes u, f w.1 =
        ∑ w ∈ Finset.univ.filter (fun w : V ↦ w ∈ P.tree.subtreeNodes u), f w := by
    intro u _
    have hcoe : (Finset.univ : Finset (P.tree.subtreeNodes u)).map
        ⟨Subtype.val, Subtype.coe_injective⟩ =
        Finset.univ.filter (fun w : V ↦ w ∈ P.tree.subtreeNodes u) := by ext w; simp
    rw [← hcoe, Finset.sum_map]; rfl
  rw [hmap v, hmap v₁, hmap v₂]
  have hS₀ : S₀ = insert v (S₁ ∪ S₂) := by
    ext w
    simp only [S₀, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_union]
    rw [AttackTree.subtreeNodes_eq_of_isBinary hch]; rfl
  have hdisjS : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
    Set.disjoint_left.mp hdisj (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
  have hv_not : v ∉ S₁ ∪ S₂ := by
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    exact ⟨hnot1, hnot2⟩
  change ∑ w ∈ S₀, f w = (∑ w ∈ S₁, f w) + (∑ w ∈ S₂, f w) + f v
  rw [hS₀, Finset.sum_insert hv_not, Finset.sum_union hdisjS]; ring

end TreelikeRecurrence

section Optimization

/-- Extended expected-damage evaluation map `x ↦ (ĉ(x), d̂_E(x))`. -/
noncomputable def evalExpAttr (P : CdpAttackTree V) (x : P.tree.Attack) : AttrPair :=
  ⟨P.toCdAttackTree.totalCost x, P.expectedDamage x⟩

/-- Definitional unfolding of `CdpAttackTree.evalExpAttr`. -/
lemma evalExpAttr_def (P : CdpAttackTree V) (x : P.tree.Attack) :
    P.evalExpAttr x = ⟨P.toCdAttackTree.totalCost x, P.expectedDamage x⟩ := by rfl

/-- Cost coordinate of `evalExpAttr`. -/
@[simp]
theorem evalExpAttr_cost (P : CdpAttackTree V) (x : P.tree.Attack) :
    (P.evalExpAttr x).cost = P.toCdAttackTree.totalCost x := by rfl

/-- Damage coordinate of `evalExpAttr`. -/
@[simp]
theorem evalExpAttr_damage (P : CdpAttackTree V) (x : P.tree.Attack) :
    (P.evalExpAttr x).damage = P.expectedDamage x := by rfl

/-- Cost-expected damage Pareto front `EPF(T) = umin_⊑ evalExpAttr(A)`. -/
noncomputable def cedpf (P : CdpAttackTree V) : Set AttrPair :=
  paretoMin (Set.range P.evalExpAttr)

/-- Definitional unfolding of `CdpAttackTree.cedpf`. -/
lemma cedpf_def (P : CdpAttackTree V) : P.cedpf = paretoMin (Set.range P.evalExpAttr) := by rfl

/-- Maximal expected damage given cost constraint `U` (EDgC). -/
noncomputable def edgc (P : CdpAttackTree V) (U : NNReal) : NNReal :=
  sSup {d : NNReal | ∃ x : P.tree.Attack, P.toCdAttackTree.totalCost x ≤ U ∧
    P.expectedDamage x = d}

/-- Definitional unfolding of `CdpAttackTree.edgc`. -/
lemma edgc_def (P : CdpAttackTree V) (U : NNReal) :
    P.edgc U = sSup {d : NNReal | ∃ x : P.tree.Attack, P.toCdAttackTree.totalCost x ≤ U ∧
      P.expectedDamage x = d} := by rfl

/-- Minimal cost given expected damage constraint `L` (CgED). -/
noncomputable def cged (P : CdpAttackTree V) (L : NNReal) : WithTop NNReal :=
  sInf ((fun x : P.tree.Attack ↦ (P.toCdAttackTree.totalCost x : WithTop NNReal)) ''
    {x : P.tree.Attack | L ≤ P.expectedDamage x})

/-- Definitional unfolding of `CdpAttackTree.cged`. -/
lemma cged_def (P : CdpAttackTree V) (L : NNReal) :
    P.cged L = sInf ((fun x : P.tree.Attack ↦ (P.toCdAttackTree.totalCost x : WithTop NNReal)) ''
      {x : P.tree.Attack | L ≤ P.expectedDamage x}) := by rfl

/-- There exists an attack achieving `P.edgc U` within budget `U`. -/
theorem exists_attack_edgc (P : CdpAttackTree V) (U : NNReal) :
    ∃ x : P.tree.Attack, P.toCdAttackTree.totalCost x ≤ U ∧ P.expectedDamage x = P.edgc U := by
  let A : Finset P.tree.Attack := Finset.univ.filter fun x ↦ P.toCdAttackTree.totalCost x ≤ U
  have hAne : A.Nonempty := ⟨fun _ ↦ false, by simp [A]⟩
  obtain ⟨x₀, hx₀, hmax⟩ := A.exists_max_image P.expectedDamage hAne
  have hx₀U : P.toCdAttackTree.totalCost x₀ ≤ U := (Finset.mem_filter.mp hx₀).2
  refine ⟨x₀, hx₀U, le_antisymm ?_ ?_⟩
  · have hbdd : BddAbove {d : NNReal | ∃ x : P.tree.Attack,
        P.toCdAttackTree.totalCost x ≤ U ∧ P.expectedDamage x = d} :=
      (Set.finite_range P.expectedDamage).bddAbove.mono fun d hdx ↦ by
        rcases hdx with ⟨x, _, hx⟩; exact ⟨x, hx⟩
    exact le_csSup hbdd ⟨x₀, hx₀U, rfl⟩
  · refine csSup_le ⟨0, fun _ ↦ false, by simp, P.expectedDamage_bot⟩ ?_
    rintro d ⟨x, hxU, hxd⟩
    exact hxd ▸ hmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxU⟩)

/-- `EDgC` is solved from the cost-expected damage Pareto front `CEDPF` by
`max {d | ∃ c ≤ U, (c, d) ∈ EPF(T)}`. -/
theorem edgc_eq_sup_cedpf (P : CdpAttackTree V) (U : NNReal) :
    P.edgc U = sSup {d : NNReal | ∃ c ≤ U, AttrPair.mk c d ∈ P.cedpf} := by
  let S₁ : Set NNReal := {d : NNReal | ∃ x : P.tree.Attack,
    P.toCdAttackTree.totalCost x ≤ U ∧ P.expectedDamage x = d}
  let S₂ : Set NNReal := {d : NNReal | ∃ c ≤ U, AttrPair.mk c d ∈ P.cedpf}
  have hfin₁ : S₁.Finite := (Set.finite_range P.expectedDamage).subset fun d ⟨x, _, hx⟩ ↦ ⟨x, hx⟩
  have hfin₂ : S₂.Finite := (Set.finite_range P.expectedDamage).subset fun d ⟨c, _, hc⟩ ↦ by
    rcases paretoMin_subset _ hc with ⟨x, hx⟩
    exact ⟨x, congrArg AttrPair.damage hx⟩
  have hbdd₁ : BddAbove S₁ := hfin₁.bddAbove
  have hbdd₂ : BddAbove S₂ := hfin₂.bddAbove
  have hne₂ : S₂.Nonempty := by
    obtain ⟨p, hp, hple⟩ := exists_mem_paretoMin_le (Set.finite_range P.evalExpAttr)
      ⟨fun _ ↦ false, rfl⟩
    have hpc0 : p.cost ≤ 0 := by
      have := ((AttrPair.le_iff p _).mp hple).1
      simpa [evalExpAttr_cost] using this
    exact ⟨p.damage, p.cost, (le_antisymm hpc0 bot_le) ▸ bot_le, by cases p; exact hp⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hxU, hxd⟩ := P.exists_attack_edgc U
    obtain ⟨p, hp, hple⟩ := exists_mem_paretoMin_le (Set.finite_range P.evalExpAttr) ⟨x, rfl⟩
    have hle := (AttrPair.le_iff p (P.evalExpAttr x)).mp hple
    have hpS₂ : p.damage ∈ S₂ := ⟨p.cost, hle.1.trans hxU, by cases p; exact hp⟩
    rw [← hxd]
    exact hle.2.trans (le_csSup hbdd₂ hpS₂)
  · refine csSup_le hne₂ ?_
    rintro d ⟨c, hcU, hcd⟩
    rcases paretoMin_subset _ hcd with ⟨x, hx⟩
    have hxU : P.toCdAttackTree.totalCost x ≤ U := by
      have := congrArg AttrPair.cost hx
      simp only [evalExpAttr_cost] at this
      exact this.trans_le hcU
    have hxd : P.expectedDamage x = d := by
      have := congrArg AttrPair.damage hx
      simpa [evalExpAttr_damage] using this
    exact le_csSup hbdd₁ ⟨x, hxU, hxd⟩

/-- `CgED` is solved from the cost-expected damage Pareto front `CEDPF` by
`min {c | ∃ d ≥ L, (c, d) ∈ EPF(T)}` in `WithTop ℝ≥0`. -/
theorem cged_eq_inf_cedpf (P : CdpAttackTree V) (L : NNReal) :
    P.cged L = sInf ((fun c : NNReal ↦ (c : WithTop NNReal)) ''
      {c : NNReal | ∃ d, L ≤ d ∧ AttrPair.mk c d ∈ P.cedpf}) := by
  rw [cged_def]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨c, ⟨d, hdL, hcd⟩, rfl⟩
    rcases paretoMin_subset _ hcd with ⟨x, hx⟩
    have hxc : P.toCdAttackTree.totalCost x = c := by
      simpa [evalExpAttr_cost] using congrArg AttrPair.cost hx
    have hxd : P.expectedDamage x = d := by
      simpa [evalExpAttr_damage] using congrArg AttrPair.damage hx
    refine sInf_le ⟨x, ?_, ?_⟩
    · change L ≤ P.expectedDamage x; rw [hxd]; exact hdL
    · change ((P.toCdAttackTree.totalCost x : NNReal) : WithTop NNReal) = (c : WithTop NNReal)
      rw [hxc]
  · refine le_sInf ?_
    rintro _ ⟨x, hxL, rfl⟩
    obtain ⟨p, hp, hple⟩ := exists_mem_paretoMin_le (Set.finite_range P.evalExpAttr) ⟨x, rfl⟩
    have hle := (AttrPair.le_iff p (P.evalExpAttr x)).mp hple
    have hxL' : L ≤ P.expectedDamage x := hxL
    have hp_mem : p.cost ∈ {c : NNReal | ∃ d, L ≤ d ∧ AttrPair.mk c d ∈ P.cedpf} :=
      ⟨p.damage, hxL'.trans hle.2, by cases p; exact hp⟩
    exact le_trans (sInf_le ⟨p.cost, hp_mem, rfl⟩) (WithTop.coe_le_coe.mpr hle.1)

end Optimization

end General

end CdpAttackTree

end Papers.arxiv_2304_05812
