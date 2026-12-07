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
public import PaperLib.Optimization.IntegerProgramming.BlockFixing

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# DAG-Like Deterministic Attack Trees via Binary Integer Linear Programming

Formalizes Section 7 (*DAG-like ATs, deterministic setting*) and Appendix D of
Lopuhaä-Zwakenberg and Stoelinga (*Cost-damage analysis of attack trees*, `arXiv:2304.05812v1`):

- **Binary integer linear program formulation (`detDagBILP`, Equations (6)–(7) and (16))**: builds
  the BILP constraints on `Optimization.MixedBinaryProgram` (`IsBinaryVec y` and linear gate
  inequalities `y v ≤ y w` for `AND`-gates and `y v ≤ ∑ w ∈ children v, y w` for `OR`-gates).
- **Exact structure-function soundness (`structureFun_ge_of_bilpConstraints`)**: every feasible
  binary vector `y` satisfies `y v ≤ (if T.structureFun x v then 1 else 0)` where `x b = (y b = 1)`.
- **Biobjective Pareto equivalence (Theorem 6, `camready_heavy.tex:666`)**: exact equivalence
  `detDagBILP_eq_cdpf` between negated-damage/cost pairs `(-d, c)` from `C.cdpf` and the Pareto
  minima over feasible BILP vectors `y ∈ {0, 1}^V`.
- **Single-objective ILP reductions for DgC and CgD (Theorem 7, `camready_heavy.tex:704`)**:
  `dgc_eq_ilp` (`minimize -∑ d(v) y_v` subject to gate constraints and `∑ c(v) y_v ≤ U`) and
  `cgd_eq_ilp` (`minimize ∑ c(v) y_v` subject to gate constraints and `-∑ d(v) y_v ≤ -L`).
- **Concrete factory BILP verification**: explicit instantiation of Theorem 6 on `factoryCD`.

## Main declarations

- `Papers.arxiv_2304_05812.BilpObjPair`
- `Papers.arxiv_2304_05812.CdAttackTree.detDagConstraints`,
  `Papers.arxiv_2304_05812.CdAttackTree.detDagCostProgram`,
  `Papers.arxiv_2304_05812.CdAttackTree.detDagNegDamageProgram`
- `Papers.arxiv_2304_05812.CdAttackTree.detDagBILP_eq_cdpf`
- `Papers.arxiv_2304_05812.CdAttackTree.dgc_eq_ilp`,
  `Papers.arxiv_2304_05812.CdAttackTree.cgd_eq_ilp`
- `Papers.arxiv_2304_05812.CdAttackTree.factoryCD_bilp_minima`

## Source correspondence

- `camready_heavy.tex` (`arXiv:2304.05812v1`, Section 7, Appendix D):
  - Eqs. (6)–(7) (`camready_heavy.tex:652–678`): `CdAttackTree.detDagConstraints`,
    `CdAttackTree.detDagCostProgram`, `CdAttackTree.detDagNegDamageProgram`, `CdAttackTree.bilpObj`
  - Theorem 6 & Eq. (16) (`camready_heavy.tex:666, 1316`): `CdAttackTree.detDagBILP_eq_cdpf`
  - Section 7.1 factory example (Example 7, L680–688): `CdAttackTree.factoryCD_bilp_minima`
  - Theorem 7 (`camready_heavy.tex:704`): `CdAttackTree.dgc_eq_ilp`, `CdAttackTree.cgd_eq_ilp`

## Formalization Notes

In Section 7.1 Example 7 (L683–686), the paper prints `-10 y_{fd - 100 y_{dr} - 200 y_{ps}}` with a
misplaced brace/minus and writes `y_{fb}` instead of `y_{pb}`. In Equations (7) / (16), the two
objective coordinates are ordered `(-damage, cost)` whereas Example 7 (L683) swaps their order;
the formalization matches Theorem 6 and verifies the factory example
accordingly.
-/

public section

namespace Papers.arxiv_2304_05812

open Finset Function Relation

section BilpFormulation

/-- Standard biobjective vector `(obj₁, obj₂) ∈ ℝ × ℝ` ordered coordinatewise
(`p ≤ q ↔ p.1 ≤ q.1 ∧ p.2 ≤ q.2`). -/
@[ext]
structure BilpObjPair : Type where
  /-- First linear objective (e.g., negated damage `-∑ d(v) y_v`). -/
  fst : ℝ
  /-- Second linear objective (e.g., cost `∑ c(v) y_v`). -/
  snd : ℝ

namespace BilpObjPair

/-- Coordinatewise partial order `p ≤ q ↔ p.1 ≤ q.1 ∧ p.2 ≤ q.2` on `BilpObjPair`. -/
instance instPartialOrder : PartialOrder BilpObjPair where
  le p q := p.fst ≤ q.fst ∧ p.snd ≤ q.snd
  le_refl p := ⟨le_rfl, le_rfl⟩
  le_trans p q r hpq hqr := ⟨hpq.1.trans hqr.1, hpq.2.trans hqr.2⟩
  le_antisymm p q hpq hqp := BilpObjPair.ext (le_antisymm hpq.1 hqp.1) (le_antisymm hpq.2 hqp.2)

/-- Characterization of coordinatewise `≤` on `BilpObjPair`. -/
@[simp, grind =]
theorem le_iff (p q : BilpObjPair) : p ≤ q ↔ p.fst ≤ q.fst ∧ p.snd ≤ q.snd := by rfl

/-- Characterization of `<` on `BilpObjPair`. -/
theorem lt_iff (p q : BilpObjPair) :
    p < q ↔ p.fst ≤ q.fst ∧ p.snd ≤ q.snd ∧ (p.fst < q.fst ∨ p.snd < q.snd) := by
  rw [lt_iff_le_not_ge, le_iff, le_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, hnot⟩
    refine ⟨h1, h2, ?_⟩
    by_contra hcon
    push Not at hcon
    exact hnot ⟨le_antisymm h1 hcon.1 ▸ le_rfl, le_antisymm h2 hcon.2 ▸ le_rfl⟩
  · rintro ⟨h1, h2, hlt | hlt⟩
    · exact ⟨⟨h1, h2⟩, fun h ↦ hlt.not_ge h.1⟩
    · exact ⟨⟨h1, h2⟩, fun h ↦ hlt.not_ge h.2⟩

/-- Embed an `AttrPair` `(c, d)` into `BilpObjPair` via `(c, d) ↦ (-d, c)`. -/
def ofAttrPair (p : AttrPair) : BilpObjPair :=
  ⟨-(p.damage : ℝ), (p.cost : ℝ)⟩

/-- `ofAttrPair` is an order embedding between `AttrPair` and `BilpObjPair`. -/
theorem ofAttrPair_le_iff (p q : AttrPair) :
    ofAttrPair p ≤ ofAttrPair q ↔ p ≤ q := by
  simp only [ofAttrPair, BilpObjPair.le_iff, AttrPair.le_iff, neg_le_neg_iff, NNReal.coe_le_coe]
  exact and_comm

/-- `ofAttrPair` strictly reflects and preserves `<`. -/
theorem ofAttrPair_lt_iff (p q : AttrPair) :
    ofAttrPair p < ofAttrPair q ↔ p < q := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, ofAttrPair_le_iff, ofAttrPair_le_iff]

/-- Injectivity of `ofAttrPair`. -/
theorem ofAttrPair_injective : Function.Injective ofAttrPair := by
  intro p q h
  have h1 : (p.damage : ℝ) = (q.damage : ℝ) := neg_inj.mp (congrArg BilpObjPair.fst h)
  have h2 : (p.cost : ℝ) = (q.cost : ℝ) := congrArg BilpObjPair.snd h
  exact AttrPair.ext (NNReal.coe_inj.mp h2) (NNReal.coe_inj.mp h1)

end BilpObjPair

end BilpFormulation

namespace CdAttackTree

section General
variable {V : Type*} [Fintype V]

/-- Linear gate inequalities for the deterministic DAG BILP:
- for each `AND`-node `v` and child `w ∈ T.children v`, `y v ≤ y w`;
- for each `OR`-node `v`, `y v ≤ ∑ w ∈ T.children v, y w`. -/
def detDagConstraints (C : CdAttackTree V) : Set (V → ℝ) :=
  {y : V → ℝ |
    (∀ v : V, C.tree.nodeType v = .and → ∀ w ∈ C.tree.children v, y v ≤ y w) ∧
    (∀ v : V, C.tree.nodeType v = .or → y v ≤ ∑ w ∈ C.tree.children v, y w)}

/-- Definitional unfolding of `CdAttackTree.detDagConstraints`. -/
lemma detDagConstraints_def (C : CdAttackTree V) :
    C.detDagConstraints =
      {y : V → ℝ |
        (∀ v : V, C.tree.nodeType v = .and → ∀ w ∈ C.tree.children v, y v ≤ y w) ∧
        (∀ v : V, C.tree.nodeType v = .or → y v ≤ ∑ w ∈ C.tree.children v, y w)} := by rfl

/-- Cost-minimizing mixed-binary program backing the BILP / CgD formulation on canonical
`Optimization.MixedBinaryProgram V Unit`. -/
noncomputable def detDagCostProgram (C : CdAttackTree V) :
    Optimization.MixedBinaryProgram V Unit where
  obj y _ := ∑ b : C.tree.Bas, (C.cost b : ℝ) * y b.1
  constraintSet := {p | p.1 ∈ C.detDagConstraints}

/-- Damage-maximizing (negated damage) mixed-binary program backing the BILP / DgC formulation on
canonical `Optimization.MixedBinaryProgram V Unit`. -/
noncomputable def detDagNegDamageProgram (C : CdAttackTree V) :
    Optimization.MixedBinaryProgram V Unit where
  obj y _ := -∑ v : V, (C.damage v : ℝ) * y v
  constraintSet := {p | p.1 ∈ C.detDagConstraints}

/-- Linear cost objective `f(y) = ∑_{v ∈ B} c(v) y_v` on real node vectors `y : V → ℝ`. -/
noncomputable def bilpCostObj (C : CdAttackTree V) (y : V → ℝ) : ℝ :=
  C.detDagCostProgram.obj y ()

/-- Negated linear damage objective `g(y) = -∑_{v ∈ N} d(v) y_v`. -/
noncomputable def bilpNegDamageObj (C : CdAttackTree V) (y : V → ℝ) : ℝ :=
  C.detDagNegDamageProgram.obj y ()

/-- Canonical biobjective BILP vector `(-∑ d(v) y_v, ∑ c(v) y_v)` for a cost-damage attack tree
`C`. -/
noncomputable def bilpObj (C : CdAttackTree V) (y : V → ℝ) : BilpObjPair :=
  ⟨C.bilpNegDamageObj y, C.bilpCostObj y⟩

/-- Binary feasible set `F = {y : V → ℝ | IsMIPFeasible y ()}` of the DAG BILP. -/
def detDagFeasibleSet (C : CdAttackTree V) : Set (V → ℝ) :=
  {y : V → ℝ | C.detDagCostProgram.IsMIPFeasible y ()}

/-- Characterization of `detDagFeasibleSet`. -/
@[simp, grind =]
theorem mem_detDagFeasibleSet_iff {C : CdAttackTree V} {y : V → ℝ} :
    y ∈ C.detDagFeasibleSet ↔ Optimization.IsBinaryVec y ∧ y ∈ C.detDagConstraints :=
  by rfl

/-- Real indicator vector `y_v = 1` iff `S(x, v) = true` associated with attack `x`. -/
noncomputable def attackToNodeVec (T : AttackTree V) (x : T.Attack) : V → ℝ :=
  fun v ↦ if T.structureFun x v then 1 else 0

/-- Extract the BAS attack `x_b = (y_b == 1)` from a vector `y : V → ℝ`. -/
noncomputable def nodeVecToAttack (T : AttackTree V) (y : V → ℝ) : T.Attack :=
  fun b ↦ @decide (y b.1 = 1) (Classical.propDecidable _)

/-- Every attack vector induces a binary node vector `attackToNodeVec`. -/
theorem isBinaryVec_attackToNodeVec (T : AttackTree V) (x : T.Attack) :
    Optimization.IsBinaryVec (attackToNodeVec T x) := by
  intro v
  unfold attackToNodeVec
  cases T.structureFun x v <;> [exact .inl rfl; exact .inr rfl]

/-- `attackToNodeVec` satisfies the BILP gate constraints `detDagConstraints`. -/
theorem attackToNodeVec_mem_detDagConstraints (C : CdAttackTree V) (x : C.tree.Attack) :
    attackToNodeVec C.tree x ∈ C.detDagConstraints := by
  refine ⟨fun v hv w hw ↦ ?_, fun v hv ↦ ?_⟩
  · unfold attackToNodeVec
    by_cases hsv : C.tree.structureFun x v = true
    · have hsw : C.tree.structureFun x w = true := by
        rw [AttackTree.structureFun_and_eq_true x hv] at hsv
        exact hsv w (AttackTree.mem_children_iff.mp hw)
      simp [hsv, hsw]
    · simp only [Bool.eq_false_iff.mpr hsv, Bool.false_eq_true, ↓reduceIte]
      cases C.tree.structureFun x w <;> norm_num
  · unfold attackToNodeVec
    by_cases hsv : C.tree.structureFun x v = true
    · simp only [hsv, ↓reduceIte]
      have hch := (AttackTree.structureFun_or_eq_true x hv).mp hsv
      rcases hch with ⟨w₀, hw₀, hsw₀⟩
      have hw₀_mem : w₀ ∈ C.tree.children v := AttackTree.mem_children_iff.mpr hw₀
      let f : V → ℝ := fun w ↦ if C.tree.structureFun x w = true then 1 else 0
      calc (1 : ℝ)
          = f w₀ := by simp [f, hsw₀]
        _ ≤ ∑ w ∈ C.tree.children v, f w :=
          Finset.single_le_sum (fun w _ ↦ by dsimp only [f]; split_ifs <;> norm_num) hw₀_mem
    · simp only [hsv]
      exact Finset.sum_nonneg fun w _ ↦ by cases C.tree.structureFun x w <;> norm_num

/-- `attackToNodeVec` belongs to `detDagFeasibleSet`. -/
theorem attackToNodeVec_mem_detDagFeasibleSet (C : CdAttackTree V) (x : C.tree.Attack) :
    attackToNodeVec C.tree x ∈ C.detDagFeasibleSet :=
  ⟨isBinaryVec_attackToNodeVec C.tree x, attackToNodeVec_mem_detDagConstraints C x⟩

/-- Cost objective on `attackToNodeVec C.tree x` equals `C.totalCost x`. -/
theorem bilpCostObj_attackToNodeVec (C : CdAttackTree V) (x : C.tree.Attack) :
    C.bilpCostObj (attackToNodeVec C.tree x) = (C.totalCost x : ℝ) := by
  rw [bilpCostObj, detDagCostProgram]
  dsimp only
  rw [C.totalCost_def, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  unfold attackToNodeVec
  rw [AttackTree.structureFun_bas x b.2]
  cases x b <;> simp

/-- Negated damage objective on `attackToNodeVec C.tree x` equals `-(C.totalDamage x : ℝ)`. -/
theorem bilpNegDamageObj_attackToNodeVec (C : CdAttackTree V) (x : C.tree.Attack) :
    C.bilpNegDamageObj (attackToNodeVec C.tree x) = -(C.totalDamage x : ℝ) := by
  rw [bilpNegDamageObj, detDagNegDamageProgram]
  dsimp only
  rw [CdAttackTree.totalDamage_def, NNReal.coe_sum, neg_inj]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  unfold attackToNodeVec
  cases C.tree.structureFun x v <;> simp

/-- Combined equivalence `bilpObj (attackToNodeVec x) = BilpObjPair.ofAttrPair (evalAttr x)`. -/
theorem bilpObj_attackToNodeVec (C : CdAttackTree V) (x : C.tree.Attack) :
    C.bilpObj (attackToNodeVec C.tree x) = BilpObjPair.ofAttrPair (C.evalAttr x) := by
  rw [bilpObj, BilpObjPair.ofAttrPair, CdAttackTree.evalAttr_def]
  ext
  · exact bilpNegDamageObj_attackToNodeVec C x
  · exact bilpCostObj_attackToNodeVec C x

/-- Every binary vector `y ∈ C.detDagFeasibleSet` satisfies `y v ≤ attackToNodeVec x v` for all
`v : V`, where `x = nodeVecToAttack C.tree y`, with equality on all BAS nodes `v ∈ B`. -/
theorem le_attackToNodeVec_of_feasible {C : CdAttackTree V} {y : V → ℝ}
    (hy : y ∈ C.detDagFeasibleSet) :
    ∀ v : V, y v ≤ attackToNodeVec C.tree (nodeVecToAttack C.tree y) v := by
  intro v
  induction v using (AttackTree.wellFounded_revTransGen C.tree).induction with
  | h v ih =>
    cases hvt : C.tree.nodeType v with
    | bas =>
      have hx : nodeVecToAttack C.tree y ⟨v, hvt⟩ = @decide (y v = 1) (Classical.propDecidable _) :=
        by rfl
      unfold attackToNodeVec
      rw [AttackTree.structureFun_bas _ hvt, hx]
      rcases hy.1 v with hv0 | hv1
      · simp [hv0]
      · simp [hv1]
    | and =>
      have hnot : C.tree.nodeType v ≠ .bas := by simp [hvt]
      obtain ⟨w₀, hw₀⟩ := C.tree.nonempty_children_of_ne_bas hnot
      rcases hy.1 v with hv0 | hv1
      · rw [hv0]
        unfold attackToNodeVec
        cases C.tree.structureFun (nodeVecToAttack C.tree y) v <;> norm_num
      · have hch_one : ∀ w ∈ C.tree.children v, y w = 1 := by
          intro w hw
          have hle := hy.2.1 v hvt w hw
          change y v ≤ y w at hle
          rw [hv1] at hle
          rcases hy.1 w with hwz | hwo
          · rw [hwz] at hle; linarith
          · exact hwo
        have hch_true : ∀ w : V, C.tree.graph.Adj v w →
            C.tree.structureFun (nodeVecToAttack C.tree y) w = true := by
          intro w hw
          have hmem : w ∈ C.tree.children v := AttackTree.mem_children_iff.mpr hw
          have hw1 : y w = 1 := hch_one w hmem
          have hih := ih w (TransGen.single hw)
          rw [hw1] at hih
          unfold attackToNodeVec at hih
          by_contra hfalse
          have hf : C.tree.structureFun (nodeVecToAttack C.tree y) w = false :=
            Bool.eq_false_iff.mpr hfalse
          rw [hf] at hih
          norm_num at hih
        have hsv : C.tree.structureFun (nodeVecToAttack C.tree y) v = true :=
          (AttackTree.structureFun_and_eq_true _ hvt).mpr hch_true
        rw [hv1]
        unfold attackToNodeVec
        simp [hsv]
    | or =>
      rcases hy.1 v with hv0 | hv1
      · rw [hv0]
        unfold attackToNodeVec
        cases C.tree.structureFun (nodeVecToAttack C.tree y) v <;> norm_num
      · have hor_le : 1 ≤ ∑ w ∈ C.tree.children v, y w := by
          have := hy.2.2 v hvt
          linarith
        have hex : ∃ w ∈ C.tree.children v, y w = 1 := by
          by_contra hnone
          push Not at hnone
          have hall0 : ∀ w ∈ C.tree.children v, y w = 0 := fun w hw ↦ by
            rcases hy.1 w with h0 | h1
            · exact h0
            · exact absurd h1 (hnone w hw)
          have hsum0 : ∑ w ∈ C.tree.children v, y w = 0 := Finset.sum_eq_zero hall0
          linarith
        rcases hex with ⟨w, hw, hyw1⟩
        have hadj : C.tree.graph.Adj v w := AttackTree.mem_children_iff.mp hw
        have hih := ih w (TransGen.single hadj)
        rw [hyw1] at hih
        have hsw : C.tree.structureFun (nodeVecToAttack C.tree y) w = true := by
          unfold attackToNodeVec at hih
          by_contra hfalse
          have hf : C.tree.structureFun (nodeVecToAttack C.tree y) w = false :=
            Bool.eq_false_iff.mpr hfalse
          rw [hf] at hih
          norm_num at hih
        have hsv : C.tree.structureFun (nodeVecToAttack C.tree y) v = true :=
          (AttackTree.structureFun_or_eq_true _ hvt).mpr ⟨w, hadj, hsw⟩
        rw [hv1]
        unfold attackToNodeVec
        simp [hsv]

/-- For `y ∈ detDagFeasibleSet` and `x = nodeVecToAttack C.tree y`, cost agrees identically and
negated damage of `attackToNodeVec x` is `≤` negated damage of `y`. -/
theorem bilpObj_attackToNodeVec_le {C : CdAttackTree V} {y : V → ℝ}
    (hy : y ∈ C.detDagFeasibleSet) :
    C.bilpCostObj (attackToNodeVec C.tree (nodeVecToAttack C.tree y)) = C.bilpCostObj y ∧
    C.bilpObj (attackToNodeVec C.tree (nodeVecToAttack C.tree y)) ≤ C.bilpObj y := by
  have hle := le_attackToNodeVec_of_feasible hy
  have hcost :
      C.bilpCostObj (attackToNodeVec C.tree (nodeVecToAttack C.tree y)) = C.bilpCostObj y := by
    rw [bilpCostObj, bilpCostObj, detDagCostProgram]
    dsimp only
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    unfold attackToNodeVec nodeVecToAttack
    rw [AttackTree.structureFun_bas _ b.2]
    rcases hy.1 b.1 with hb0 | hb1
    · simp [hb0]
    · simp [hb1]
  have hneg : C.bilpNegDamageObj (attackToNodeVec C.tree (nodeVecToAttack C.tree y)) ≤
      C.bilpNegDamageObj y := by
    rw [bilpNegDamageObj, bilpNegDamageObj, detDagNegDamageProgram]
    dsimp only
    rw [neg_le_neg_iff]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hle v) (NNReal.coe_nonneg _)
  exact ⟨hcost, (BilpObjPair.le_iff _ _).mpr ⟨hneg, hcost.le⟩⟩

/-- The Pareto front of the BILP problem equals the embedding `(c, d) ↦ (-d, c)` of `C.cdpf`. -/
theorem detDagBILP_eq_cdpf (C : CdAttackTree V) :
    paretoMin (C.bilpObj '' C.detDagFeasibleSet) = BilpObjPair.ofAttrPair '' C.cdpf := by
  ext q
  constructor
  · intro hq
    rw [mem_paretoMin_iff] at hq
    rcases hq with ⟨⟨y, hy, rfl⟩, hmin⟩
    let x := nodeVecToAttack C.tree y
    let y' := attackToNodeVec C.tree x
    have hy' : y' ∈ C.detDagFeasibleSet := attackToNodeVec_mem_detDagFeasibleSet C x
    have hle : C.bilpObj y' ≤ C.bilpObj y := (bilpObj_attackToNodeVec_le hy).2
    have hnotlt : ¬ C.bilpObj y' < C.bilpObj y := hmin ⟨y', hy', rfl⟩
    have heq : C.bilpObj y' = C.bilpObj y := eq_of_le_of_not_lt hle hnotlt
    refine ⟨C.evalAttr x, ?_, ?_⟩
    · rw [CdAttackTree.cdpf_def, mem_paretoMin_iff]
      refine ⟨⟨x, rfl⟩, ?_⟩
      rintro _ ⟨x', rfl⟩ hlt
      have hy'' := attackToNodeVec_mem_detDagFeasibleSet C x'
      have hlt' : C.bilpObj (attackToNodeVec C.tree x') < C.bilpObj y := by
        rw [← heq, bilpObj_attackToNodeVec, bilpObj_attackToNodeVec]
        exact (BilpObjPair.ofAttrPair_lt_iff _ _).mpr hlt
      exact hmin ⟨_, hy'', rfl⟩ hlt'
    · rw [← heq]
      exact (bilpObj_attackToNodeVec C x).symm
  · rintro ⟨p, hp, rfl⟩
    rw [CdAttackTree.cdpf_def, mem_paretoMin_iff] at hp
    rcases hp with ⟨⟨x, rfl⟩, hmin⟩
    rw [mem_paretoMin_iff]
    refine ⟨⟨attackToNodeVec C.tree x, attackToNodeVec_mem_detDagFeasibleSet C x,
        bilpObj_attackToNodeVec C x⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ hlt
    let x' := nodeVecToAttack C.tree y
    have hle := (bilpObj_attackToNodeVec_le hy).2
    have hlt' : C.bilpObj (attackToNodeVec C.tree x') < BilpObjPair.ofAttrPair (C.evalAttr x) :=
      lt_of_le_of_lt hle hlt
    rw [bilpObj_attackToNodeVec C x', BilpObjPair.ofAttrPair_lt_iff] at hlt'
    exact hmin ⟨x', rfl⟩ hlt'

/-- Solving `DgC` via a constrained single-objective integer linear program maximizing
`∑ d(v) y_v` (equivalently minimizing `-∑ d(v) y_v`) subject to gate constraints and
`∑ c(v) y_v ≤ U`. -/
theorem dgc_eq_ilp (C : CdAttackTree V) (U : NNReal) :
    -(C.dgc U : ℝ) =
      sInf (C.bilpNegDamageObj '' {y ∈ C.detDagFeasibleSet | C.bilpCostObj y ≤ (U : ℝ)}) := by
  let S : Set ℝ := C.bilpNegDamageObj '' {y ∈ C.detDagFeasibleSet | C.bilpCostObj y ≤ (U : ℝ)}
  have hS_bdd : BddBelow S := by
    let bound : ℝ := -∑ v : V, (C.damage v : ℝ)
    refine ⟨bound, ?_⟩
    rintro _ ⟨y, ⟨hy, _⟩, rfl⟩
    rw [bilpNegDamageObj, detDagNegDamageProgram]
    dsimp only
    rw [neg_le_neg_iff]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hy1 : y v ≤ 1 := (hy.1.isUnitIntervalVec v).2
    calc (C.damage v : ℝ) * y v
        ≤ (C.damage v : ℝ) * 1 := mul_le_mul_of_nonneg_left hy1 (NNReal.coe_nonneg _)
      _ = (C.damage v : ℝ) := mul_one _
  obtain ⟨x₀, hx₀U, hx₀d⟩ := C.exists_attack_dgc U
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨C.bilpNegDamageObj (attackToNodeVec C.tree (fun _ ↦ false)),
        ⟨attackToNodeVec C.tree (fun _ ↦ false),
          ⟨attackToNodeVec_mem_detDagFeasibleSet C _, by
            rw [bilpCostObj_attackToNodeVec, totalCost_bot, NNReal.coe_zero]
            exact NNReal.coe_nonneg U⟩, rfl⟩⟩ ?_
    rintro _ ⟨y, ⟨hy, hyU⟩, rfl⟩
    let x := nodeVecToAttack C.tree y
    have hxU : C.totalCost x ≤ U := by
      have hc := (bilpObj_attackToNodeVec_le hy).1
      rw [bilpCostObj_attackToNodeVec] at hc
      exact NNReal.coe_le_coe.mp (hc ▸ hyU)
    have hle_neg : C.bilpNegDamageObj (attackToNodeVec C.tree x) ≤ C.bilpNegDamageObj y :=
      ((BilpObjPair.le_iff _ _).mp (bilpObj_attackToNodeVec_le hy).2).1
    rw [bilpNegDamageObj_attackToNodeVec] at hle_neg
    have hbdd_dmg : BddAbove {d : NNReal | ∃ a : C.tree.Attack,
        C.totalCost a ≤ U ∧ C.totalDamage a = d} :=
      (Set.finite_range C.totalDamage).bddAbove.mono fun d hda ↦ by
        rcases hda with ⟨a, _, ha⟩
        exact ⟨a, ha⟩
    have hd_le : C.totalDamage x ≤ C.dgc U := by
      rw [CdAttackTree.dgc_def]
      exact le_csSup hbdd_dmg ⟨x, hxU, rfl⟩
    have hd_le' : -(C.dgc U : ℝ) ≤ -(C.totalDamage x : ℝ) :=
      neg_le_neg (NNReal.coe_le_coe.mpr hd_le)
    exact hd_le'.trans hle_neg
  · have hmem : -(C.totalDamage x₀ : ℝ) ∈ S :=
      ⟨attackToNodeVec C.tree x₀,
        ⟨attackToNodeVec_mem_detDagFeasibleSet C x₀, by
          rw [bilpCostObj_attackToNodeVec]
          exact NNReal.coe_le_coe.mpr hx₀U⟩,
        bilpNegDamageObj_attackToNodeVec C x₀⟩
    rw [← hx₀d]
    exact csInf_le hS_bdd hmem

/-- Every vector `y ∈ detDagFeasibleSet` has nonnegative cost objective `bilpCostObj y ≥ 0`. -/
theorem bilpCostObj_nonneg_of_feasible {C : CdAttackTree V} {y : V → ℝ}
    (hy : y ∈ C.detDagFeasibleSet) : 0 ≤ C.bilpCostObj y := by
  rw [bilpCostObj, detDagCostProgram]
  dsimp only
  refine Finset.sum_nonneg fun b _ ↦ ?_
  exact mul_nonneg (NNReal.coe_nonneg _) (hy.1.isUnitIntervalVec b.1).1

/-- Helper converting a feasible BILP cost to `WithTop NNReal`. -/
noncomputable def bilpCostNNReal (C : CdAttackTree V) (y : V → ℝ) : WithTop NNReal :=
  ((Real.toNNReal (C.bilpCostObj y) : NNReal) : WithTop NNReal)

/-- Solving `CgD` via a constrained single-objective integer linear program minimizing
`∑ c(v) y_v` subject to gate constraints and `-∑ d(v) y_v ≤ -L` (stated in `WithTop ℝ≥0`,
where `⊤` witnesses infeasibility `d̂(1) < L`). -/
theorem cgd_eq_ilp (C : CdAttackTree V) (L : NNReal) :
    C.cgd L =
      sInf (C.bilpCostNNReal ''
        {y ∈ C.detDagFeasibleSet | C.bilpNegDamageObj y ≤ -(L : ℝ)}) := by
  classical
  let A : Set C.tree.Attack := {x : C.tree.Attack | L ≤ C.totalDamage x}
  let F : Set (V → ℝ) := {y ∈ C.detDagFeasibleSet | C.bilpNegDamageObj y ≤ -(L : ℝ)}
  by_cases hAne : A.Nonempty
  · have hAfin : A.Finite := Set.toFinite A
    have hfin_ne : hAfin.toFinset.Nonempty := by
      rcases hAne with ⟨x, hx⟩
      exact ⟨x, hAfin.mem_toFinset.mpr hx⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hAfin.toFinset.exists_min_image C.totalCost hfin_ne
    have hx₀A : L ≤ C.totalDamage x₀ := hAfin.mem_toFinset.mp hx₀
    have hcgd_eq : C.cgd L = (C.totalCost x₀ : WithTop NNReal) := by
      rw [CdAttackTree.cgd_def]
      refine le_antisymm ?_ ?_
      · exact sInf_le ⟨x₀, hx₀A, rfl⟩
      · refine le_sInf ?_
        rintro _ ⟨x, hxL, rfl⟩
        exact WithTop.coe_le_coe.mpr (hmin x (hAfin.mem_toFinset.mpr hxL))
    rw [hcgd_eq]
    refine le_antisymm ?_ ?_
    · refine le_sInf ?_
      rintro _ ⟨y, hyF, rfl⟩
      have hy : y ∈ C.detDagFeasibleSet := hyF.1
      have hyL : C.bilpNegDamageObj y ≤ -(L : ℝ) := hyF.2
      let x := nodeVecToAttack C.tree y
      have hle := bilpObj_attackToNodeVec_le hy
      have hneg_le : C.bilpNegDamageObj (attackToNodeVec C.tree x) ≤ C.bilpNegDamageObj y :=
        ((BilpObjPair.le_iff _ _).mp hle.2).1
      have hxL : L ≤ C.totalDamage x := by
        have hneg : -(C.totalDamage x : ℝ) ≤ -(L : ℝ) := by
          rw [← bilpNegDamageObj_attackToNodeVec C x]
          exact hneg_le.trans hyL
        exact NNReal.coe_le_coe.mp (neg_le_neg_iff.mp hneg)
      have hcost : C.totalCost x₀ ≤ Real.toNNReal (C.bilpCostObj y) := by
        rw [← NNReal.coe_le_coe]
        have hmin' : (C.totalCost x₀ : ℝ) ≤ C.bilpCostObj y := by
          rw [← hle.1, bilpCostObj_attackToNodeVec]
          exact NNReal.coe_le_coe.mpr (hmin x (hAfin.mem_toFinset.mpr hxL))
        exact hmin'.trans (Real.le_coe_toNNReal _)
      exact WithTop.coe_le_coe.mpr hcost
    · refine sInf_le ⟨attackToNodeVec C.tree x₀, ?_, ?_⟩
      · refine ⟨attackToNodeVec_mem_detDagFeasibleSet C x₀, ?_⟩
        rw [bilpNegDamageObj_attackToNodeVec, neg_le_neg_iff, NNReal.coe_le_coe]
        exact hx₀A
      · unfold bilpCostNNReal
        rw [bilpCostObj_attackToNodeVec, Real.toNNReal_coe]
  · have hAempty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hAne
    have hFempty : F = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro y ⟨hy, hyL⟩
      let x := nodeVecToAttack C.tree y
      have hle := bilpObj_attackToNodeVec_le hy
      have hneg_le : C.bilpNegDamageObj (attackToNodeVec C.tree x) ≤ C.bilpNegDamageObj y :=
        ((BilpObjPair.le_iff _ _).mp hle.2).1
      have hneg : -(C.totalDamage x : ℝ) ≤ -(L : ℝ) := by
        rw [← bilpNegDamageObj_attackToNodeVec C x]
        exact hneg_le.trans hyL
      have hxA : x ∈ A := NNReal.coe_le_coe.mp (neg_le_neg_iff.mp hneg)
      rw [hAempty] at hxA
      exact hxA
    have hcgd_top : C.cgd L = ⊤ := by
      rw [CdAttackTree.cgd_def, show {x : C.tree.Attack | L ≤ C.totalDamage x} = ∅ from hAempty]
      simp
    have hF_top : sInf (C.bilpCostNNReal '' F) = ⊤ := by
      rw [hFempty]
      simp
    rw [hcgd_top, hF_top]

/-- The BILP Pareto minima of `factoryCD` equal `{(-0, 0), (-200, 1), (-210, 3), (-310, 5)}`. -/
theorem factoryCD_bilp_minima :
    paretoMin (factoryCD.bilpObj '' factoryCD.detDagFeasibleSet) =
      {⟨0, 0⟩, ⟨-200, 1⟩, ⟨-210, 3⟩, ⟨-310, 5⟩} := by
  rw [factoryCD.detDagBILP_eq_cdpf, factory_cdpf]
  ext q
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, rfl | rfl | rfl | rfl, rfl⟩
    · exact .inl (by simp [BilpObjPair.ofAttrPair])
    · exact .inr (.inl (by simp [BilpObjPair.ofAttrPair]))
    · exact .inr (.inr (.inl (by simp [BilpObjPair.ofAttrPair])))
    · exact .inr (.inr (.inr (by simp [BilpObjPair.ofAttrPair])))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨0, 0⟩, .inl rfl, by simp [BilpObjPair.ofAttrPair]⟩
    · exact ⟨⟨1, 200⟩, .inr (.inl rfl), by simp [BilpObjPair.ofAttrPair]⟩
    · exact ⟨⟨3, 210⟩, .inr (.inr (.inl rfl)), by simp [BilpObjPair.ofAttrPair]⟩
    · exact ⟨⟨5, 310⟩, .inr (.inr (.inr rfl)), by simp [BilpObjPair.ofAttrPair]⟩

end General

end CdAttackTree

end Papers.arxiv_2304_05812
