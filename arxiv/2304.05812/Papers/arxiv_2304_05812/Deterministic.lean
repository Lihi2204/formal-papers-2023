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

public import Papers.arxiv_2304_05812.AttackTree
public import Mathlib.Order.Minimal

/-!
# Deterministic Cost-Damage Attack Trees and Optimization Problems

Formalizes Section 4 (*Deterministic cost-damage problems for ATs*) of Lopuhaä-Zwakenberg and
Stoelinga (*Cost-damage analysis of attack trees*, `arXiv:2304.05812v1`):

- **Cost-damage attack trees (`CdAttackTree`)**: attack tree `T` equipped with BAS costs
  `cost : T.Bas → ℝ≥0` and node damages `damage : V → ℝ≥0`, total cost `totalCost`, total damage
  `totalDamage`, monotonicity (`totalCost_mono`, `totalDamage_mono`), and sub-AT restriction
  `CdAttackTree.subtree`.
- **Attribute pairs and Pareto minimality**: `AttrPair` (`ℝ≥0 × ℝ≥0` equipped with the Pareto
  partial order `(c, d) ≤ (c', d') ↔ c ≤ c' ∧ d' ≤ d`), generic poset minima `paretoMin` via
  Mathlib's `Minimal`, evaluation map `CdAttackTree.evalAttr`, and problems `cdpf` (CDPF),
  `dgc` (DgC), and `cgd` (CgD), together with Equations (1) and (2) reducing DgC and CgD to CDPF.
- **Concrete examples & Figure 2**: the factory attack tree (`factoryAT`, Examples 1–2, Eq. (3))
  and the internal cost/damage expressivity examples of Figure 2 (`higherUpLeft`, `higherUpMid`,
  `higherUpRight`), proving equivalence for internal cost elimination and non-equivalence for
  internal damage relocation.

## Main declarations

- `Papers.arxiv_2304_05812.CdAttackTree`, `CdAttackTree.totalCost`, `CdAttackTree.totalDamage`,
  `CdAttackTree.evalAttr`, `CdAttackTree.subtree`
- `Papers.arxiv_2304_05812.AttrPair`, `Papers.arxiv_2304_05812.paretoMin`
- `Papers.arxiv_2304_05812.CdAttackTree.cdpf`, `CdAttackTree.dgc`, `CdAttackTree.cgd`
- `Papers.arxiv_2304_05812.CdAttackTree.dgc_eq_sup_cdpf`,
  `Papers.arxiv_2304_05812.CdAttackTree.cgd_eq_inf_cdpf`
- `Papers.arxiv_2304_05812.factoryCD`, `Papers.arxiv_2304_05812.factory_cdpf`
- `Papers.arxiv_2304_05812.higherUpLeft_minCost_damageOne`,
  `Papers.arxiv_2304_05812.higherUpMid_minCost_damageOne`,
  `Papers.arxiv_2304_05812.higherUpRight_minCost_damageOne`

## Source correspondence

- `camready_heavy.tex` (`arXiv:2304.05812v1`, Section 4):
  - Definition 4 (`camready_heavy.tex:359`): `CdAttackTree`, `CdAttackTree.totalCost`,
    `CdAttackTree.totalDamage`
  - Example 1 & Figure 1 (`camready_heavy.tex:153, 369`): `FactoryNode`, `factoryAT`, `factoryCD`
  - Figure 2 (`camready_heavy.tex:391`): `HigherUpLeftNode`, `higherUpLeftCD`, `higherUpMidCD`,
    `higherUpRightCD`
  - Section 4.1: `paretoMin`, `AttrPair`, `CdAttackTree.evalAttr`,
    `CdAttackTree.cdpf`, `CdAttackTree.dgc`, `CdAttackTree.cgd`
  - Equations (1)–(2) (`camready_heavy.tex:437–440`): `CdAttackTree.dgc_eq_sup_cdpf`,
    `CdAttackTree.cgd_eq_inf_cdpf`
  - Example 2 & Eq. (3) (`camready_heavy.tex:447–454`): `factory_cdpf`, `factory_dgc_two`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2304_05812

open Finset Function Relation

section ParetoOrder

/-- The set `umin_≤ X` of minimal elements of a subset `X` in a preorder `(α, ≤)`. -/
def paretoMin {α : Type*} [Preorder α] (X : Set α) : Set α :=
  {x | Minimal (· ∈ X) x}

/-- Definitional unfolding of `paretoMin`. -/
lemma paretoMin_def {α : Type*} [Preorder α] (X : Set α) :
    paretoMin X = {x | Minimal (· ∈ X) x} := by rfl

/-- Membership characterization for `paretoMin`. -/
@[simp, grind =]
theorem mem_paretoMin_iff {α : Type*} [Preorder α] {X : Set α} {x : α} :
    x ∈ paretoMin X ↔ x ∈ X ∧ ∀ ⦃y⦄, y ∈ X → ¬ y < x := by
  simp only [paretoMin_def, Set.mem_ofPred_eq, minimal_iff_forall_lt]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun y hy hlt ↦ h hlt hy⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx, fun y hlt hy ↦ h hy hlt⟩⟩

/-- Every element of `paretoMin X` belongs to `X`. -/
theorem paretoMin_subset {α : Type*} [Preorder α] (X : Set α) :
    paretoMin X ⊆ X := fun _ hx ↦ hx.prop

/-- Idempotence of `paretoMin` on preorders. -/
@[simp]
theorem paretoMin_paretoMin {α : Type*} [Preorder α] (X : Set α) :
    paretoMin (paretoMin X) = paretoMin X := by
  ext x
  simp only [paretoMin_def, Set.mem_ofPred_eq, minimal_minimal]

/-- In a finite nonempty set `X` of a preorder (or partial order), every element is above some
minimal element of `X`. -/
theorem exists_mem_paretoMin_le {α : Type*} [PartialOrder α] {X : Set α} (hfin : X.Finite)
    {x : α} (hx : x ∈ X) : ∃ y ∈ paretoMin X, y ≤ x := by
  let _ : Finite (↥X) := hfin.to_subtype
  let _ : WellFoundedLT (↥X) := Finite.to_wellFoundedLT
  obtain ⟨⟨y, hy⟩, hle, hymin⟩ := exists_minimal_le_of_wellFoundedLT (P := fun _ : ↥X ↦ True)
    ⟨x, hx⟩ trivial
  refine ⟨y, ?_, hle⟩
  rw [mem_paretoMin_iff]
  refine ⟨hy, fun z hz hlt ↦ ?_⟩
  have hzle : (⟨z, hz⟩ : ↥X) ≤ ⟨y, hy⟩ := hlt.le
  have hle' := hymin.le_of_le trivial hzle
  exact hlt.not_ge hle'

/-- The attribute-pair domain `ℝ≥0 × ℝ≥0` ordered by `(c, d) ⊑ (c', d') ↔ c ≤ c' ∧ d ≥ d'`. -/
@[ext]
structure AttrPair : Type where
  /-- Cost coordinate `c ≥ 0`. -/
  cost : NNReal
  /-- Damage coordinate `d ≥ 0`. -/
  damage : NNReal

namespace AttrPair

/-- Pareto partial order `(c, d) ⊑ (c', d') ↔ c ≤ c' ∧ d' ≤ d` on `AttrPair`. -/
instance instPartialOrder : PartialOrder AttrPair where
  le p q := p.cost ≤ q.cost ∧ q.damage ≤ p.damage
  le_refl p := ⟨le_rfl, le_rfl⟩
  le_trans p q r hpq hqr := ⟨hpq.1.trans hqr.1, hqr.2.trans hpq.2⟩
  le_antisymm p q hpq hqp := AttrPair.ext (le_antisymm hpq.1 hqp.1) (le_antisymm hqp.2 hpq.2)

/-- Characterization of `≤` on `AttrPair`. -/
@[simp, grind =]
theorem le_iff (p q : AttrPair) : p ≤ q ↔ p.cost ≤ q.cost ∧ q.damage ≤ p.damage := by rfl

/-- Characterization of `<` on `AttrPair`. -/
theorem lt_iff (p q : AttrPair) :
    p < q ↔ p.cost ≤ q.cost ∧ q.damage ≤ p.damage ∧ (p.cost < q.cost ∨ q.damage < p.damage) := by
  rw [lt_iff_le_not_ge, le_iff, le_iff]
  constructor
  · rintro ⟨⟨hc, hd⟩, hnot⟩
    refine ⟨hc, hd, ?_⟩
    by_contra hcon
    push Not at hcon
    exact hnot ⟨le_antisymm hc hcon.1 ▸ le_rfl, le_antisymm hd hcon.2 ▸ le_rfl⟩
  · rintro ⟨hc, hd, hlt | hlt⟩
    · exact ⟨⟨hc, hd⟩, fun h ↦ hlt.not_ge h.1⟩
    · exact ⟨⟨hc, hd⟩, fun h ↦ hlt.not_ge h.2⟩

end AttrPair

end ParetoOrder

-- Cost-damage attack trees (cd-AT)

/-- A cost-damage attack tree (cd-AT): an attack tree `T` equipped with BAS costs `c : Bas → ℝ≥0`
and node damages `d : V → ℝ≥0`. -/
@[ext]
structure CdAttackTree (V : Type*) where
  /-- Underlying attack tree `T`. -/
  tree : AttackTree V
  /-- Cost function `c : B → ℝ≥0` on basic attack steps. -/
  cost : tree.Bas → NNReal
  /-- Damage function `d : V → ℝ≥0` on all nodes. -/
  damage : V → NNReal

namespace CdAttackTree

section General
variable {V : Type*} [Fintype V]

/-- Total cost `ĉ(x) = ∑_{v ∈ B} x_v c(v)` of an attack `x` on `C`. -/
noncomputable def totalCost (C : CdAttackTree V) (x : C.tree.Attack) : NNReal :=
  ∑ v : C.tree.Bas, if x v then C.cost v else 0

/-- Definitional unfolding of `CdAttackTree.totalCost`. -/
lemma totalCost_def (C : CdAttackTree V) (x : C.tree.Attack) :
    C.totalCost x = ∑ v : C.tree.Bas, if x v then C.cost v else 0 := by rfl

/-- Total damage `d̂(x) = ∑_{v ∈ N} S(x, v) d(v)` of an attack `x` on `C`. -/
noncomputable def totalDamage (C : CdAttackTree V) (x : C.tree.Attack) : NNReal :=
  ∑ v : V, if C.tree.structureFun x v then C.damage v else 0

/-- Definitional unfolding of `CdAttackTree.totalDamage`. -/
lemma totalDamage_def (C : CdAttackTree V) (x : C.tree.Attack) :
    C.totalDamage x = ∑ v : V, if C.tree.structureFun x v then C.damage v else 0 := by rfl

/-- Total cost of the empty attack is zero. -/
@[simp]
theorem totalCost_bot (C : CdAttackTree V) : C.totalCost (fun _ ↦ false) = 0 := by
  simp [C.totalCost_def]

/-- Total damage of the empty attack is zero. -/
@[simp]
theorem totalDamage_bot (C : CdAttackTree V) : C.totalDamage (fun _ ↦ false) = 0 := by
  simp [C.totalDamage_def]

/-- Total cost is monotone in the attack vector `x`. -/
theorem totalCost_mono (C : CdAttackTree V) {x y : C.tree.Attack} (hxy : x ≤ y) :
    C.totalCost x ≤ C.totalCost y := by
  rw [C.totalCost_def, C.totalCost_def]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases hxv : x v = true
  · have hyv : y v = true := Bool.eq_true_of_true_le (hxv ▸ hxy v)
    simp [hxv, hyv]
  · simp [Bool.eq_false_iff.mpr hxv]

/-- Total damage is monotone in the attack vector `x`. -/
theorem totalDamage_mono (C : CdAttackTree V) {x y : C.tree.Attack} (hxy : x ≤ y) :
    C.totalDamage x ≤ C.totalDamage y := by
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases hxv : C.tree.structureFun x v = true
  · have hyv : C.tree.structureFun y v = true :=
      Bool.eq_true_of_true_le (hxv ▸ C.tree.structureFun_mono hxy v)
    simp [hxv, hyv]
  · simp [Bool.eq_false_iff.mpr hxv]

/-- Attribute-pair evaluation map `x ↦ (ĉ(x), d̂(x))`. -/
noncomputable def evalAttr (C : CdAttackTree V) (x : C.tree.Attack) : AttrPair :=
  ⟨C.totalCost x, C.totalDamage x⟩

/-- Definitional unfolding of `CdAttackTree.evalAttr`. -/
lemma evalAttr_def (C : CdAttackTree V) (x : C.tree.Attack) :
    C.evalAttr x = ⟨C.totalCost x, C.totalDamage x⟩ := by rfl

/-- Cost coordinate of `evalAttr`. -/
@[simp]
theorem evalAttr_cost (C : CdAttackTree V) (x : C.tree.Attack) :
    (C.evalAttr x).cost = C.totalCost x := by rfl

/-- Damage coordinate of `evalAttr`. -/
@[simp]
theorem evalAttr_damage (C : CdAttackTree V) (x : C.tree.Attack) :
    (C.evalAttr x).damage = C.totalDamage x := by rfl

/-- Restriction of a cd-AT `C` to the sub-attack tree `C.tree.subtree v`. -/
@[expose] def subtree (C : CdAttackTree V) (v : V) : CdAttackTree (C.tree.subtreeNodes v) where
  tree := C.tree.subtree v
  cost b := C.cost ⟨b.1.1, b.2⟩
  damage w := C.damage w.1

/-- The cost-damage Pareto front `PF(T) = umin_⊑ evalAttr(A)`. -/
noncomputable def cdpf (C : CdAttackTree V) : Set AttrPair :=
  paretoMin (Set.range C.evalAttr)

/-- Definitional unfolding of `CdAttackTree.cdpf`. -/
lemma cdpf_def (C : CdAttackTree V) : C.cdpf = paretoMin (Set.range C.evalAttr) := by rfl

/-- Maximum damage given cost constraint `U` (DgC): `sup {d̂(x) | ĉ(x) ≤ U}`.
Using `sSup` on `ℝ≥0` is exact since the feasible set is finite and contains `fun _ ↦ false`. -/
noncomputable def dgc (C : CdAttackTree V) (U : NNReal) : NNReal :=
  sSup {d : NNReal | ∃ x : C.tree.Attack, C.totalCost x ≤ U ∧ C.totalDamage x = d}

/-- Definitional unfolding of `CdAttackTree.dgc`. -/
lemma dgc_def (C : CdAttackTree V) (U : NNReal) :
    C.dgc U = sSup {d : NNReal | ∃ x : C.tree.Attack, C.totalCost x ≤ U ∧ C.totalDamage x = d} :=
  by rfl

/-- Minimal cost given damage constraint `L` (CgD): `inf {ĉ(x) | d̂(x) ≥ L}` as an element of
`WithTop ℝ≥0` (`⊤` when infeasible, i.e., `L > d̂(1)`). -/
noncomputable def cgd (C : CdAttackTree V) (L : NNReal) : WithTop NNReal :=
  sInf ((fun x : C.tree.Attack ↦ (C.totalCost x : WithTop NNReal)) ''
    {x : C.tree.Attack | L ≤ C.totalDamage x})

/-- Definitional unfolding of `CdAttackTree.cgd`. -/
lemma cgd_def (C : CdAttackTree V) (L : NNReal) :
    C.cgd L = sInf ((fun x : C.tree.Attack ↦ (C.totalCost x : WithTop NNReal)) ''
      {x : C.tree.Attack | L ≤ C.totalDamage x}) := by rfl

/-- For any cost budget `U`, there exists an attack maximizing `totalDamage` within `U`. -/
theorem exists_attack_dgc (C : CdAttackTree V) (U : NNReal) :
    ∃ x : C.tree.Attack, C.totalCost x ≤ U ∧ C.totalDamage x = C.dgc U := by
  classical
  let A : Finset C.tree.Attack := Finset.univ.filter fun x ↦ C.totalCost x ≤ U
  have hAne : A.Nonempty := ⟨fun _ ↦ false, by simp [A]⟩
  obtain ⟨x₀, hx₀, hmax⟩ := A.exists_max_image C.totalDamage hAne
  have hx₀U : C.totalCost x₀ ≤ U := (Finset.mem_filter.mp hx₀).2
  refine ⟨x₀, hx₀U, le_antisymm ?_ ?_⟩
  · have hbdd : BddAbove {d : NNReal | ∃ x : C.tree.Attack,
        C.totalCost x ≤ U ∧ C.totalDamage x = d} :=
      (Set.finite_range C.totalDamage).bddAbove.mono fun d hdx ↦ by
        rcases hdx with ⟨x, _, hx⟩
        exact ⟨x, hx⟩
    exact le_csSup hbdd ⟨x₀, hx₀U, rfl⟩
  · refine csSup_le ⟨0, fun _ ↦ false, by simp, C.totalDamage_bot⟩ ?_
    rintro d ⟨x, hxU, hxd⟩
    exact hxd ▸ hmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxU⟩)

/-- Reduction of `DgC` to the cost-damage Pareto front `CDPF`:
`DgC(U) = max {d | ∃ c ≤ U, (c, d) ∈ PF(T)}`. -/
theorem dgc_eq_sup_cdpf (C : CdAttackTree V) (U : NNReal) :
    C.dgc U = sSup {d : NNReal | ∃ c ≤ U, AttrPair.mk c d ∈ C.cdpf} := by
  let S₁ : Set NNReal := {d : NNReal | ∃ x : C.tree.Attack, C.totalCost x ≤ U ∧ C.totalDamage x = d}
  let S₂ : Set NNReal := {d : NNReal | ∃ c ≤ U, AttrPair.mk c d ∈ C.cdpf}
  have hfin₁ : S₁.Finite := (Set.finite_range C.totalDamage).subset fun d ⟨x, _, hx⟩ ↦ ⟨x, hx⟩
  have hfin₂ : S₂.Finite := (Set.finite_range C.totalDamage).subset fun d ⟨c, _, hc⟩ ↦ by
    rcases paretoMin_subset _ hc with ⟨x, hx⟩
    exact ⟨x, congrArg AttrPair.damage hx⟩
  have hbdd₁ : BddAbove S₁ := hfin₁.bddAbove
  have hbdd₂ : BddAbove S₂ := hfin₂.bddAbove
  have hne₂ : S₂.Nonempty := by
    have hmem0 : C.evalAttr (fun _ ↦ false) ∈ Set.range C.evalAttr := ⟨_, rfl⟩
    obtain ⟨p, hp, hple⟩ := exists_mem_paretoMin_le (Set.finite_range C.evalAttr) hmem0
    have hpc0 : p.cost ≤ 0 := by
      have := ((AttrPair.le_iff p _).mp hple).1
      simpa [evalAttr_cost] using this
    have hpc : p.cost = 0 := le_antisymm hpc0 bot_le
    exact ⟨p.damage, p.cost, hpc ▸ bot_le, by cases p; exact hp⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hxU, hxd⟩ := C.exists_attack_dgc U
    obtain ⟨p, hp, hple⟩ := exists_mem_paretoMin_le (Set.finite_range C.evalAttr) ⟨x, rfl⟩
    have hle := (AttrPair.le_iff p (C.evalAttr x)).mp hple
    have hpS₂ : p.damage ∈ S₂ := ⟨p.cost, hle.1.trans hxU, by cases p; exact hp⟩
    rw [← hxd]
    exact hle.2.trans (le_csSup hbdd₂ hpS₂)
  · refine csSup_le hne₂ ?_
    rintro d ⟨c, hcU, hcd⟩
    rcases paretoMin_subset _ hcd with ⟨x, hx⟩
    have hxU : C.totalCost x ≤ U := by
      have := congrArg AttrPair.cost hx
      simp only [evalAttr_cost] at this
      exact this.trans_le hcU
    have hxd : C.totalDamage x = d := by
      have := congrArg AttrPair.damage hx
      simpa [evalAttr_damage] using this
    exact le_csSup hbdd₁ ⟨x, hxU, hxd⟩

/-- Reduction of `CgD` to the cost-damage Pareto front `CDPF`:
`CgD(L) = min {c | ∃ d ≥ L, (c, d) ∈ PF(T)}` (in `WithTop ℝ≥0`, using `⊤` when infeasible). -/
theorem cgd_eq_inf_cdpf (C : CdAttackTree V) (L : NNReal) :
    C.cgd L = sInf ((fun c : NNReal ↦ (c : WithTop NNReal)) ''
      {c : NNReal | ∃ d, L ≤ d ∧ AttrPair.mk c d ∈ C.cdpf}) := by
  rw [cgd_def]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨c, ⟨d, hdL, hcd⟩, rfl⟩
    rcases paretoMin_subset _ hcd with ⟨x, hx⟩
    have hxc : C.totalCost x = c := by simpa [evalAttr_cost] using congrArg AttrPair.cost hx
    have hxd : C.totalDamage x = d := by simpa [evalAttr_damage] using congrArg AttrPair.damage hx
    refine sInf_le ⟨x, ?_, ?_⟩
    · change L ≤ C.totalDamage x
      rw [hxd]
      exact hdL
    · change ((C.totalCost x : NNReal) : WithTop NNReal) = (c : WithTop NNReal)
      rw [hxc]
  · refine le_sInf ?_
    rintro _ ⟨x, hxL, rfl⟩
    obtain ⟨p, hp, hple⟩ := exists_mem_paretoMin_le (Set.finite_range C.evalAttr) ⟨x, rfl⟩
    have hle := (AttrPair.le_iff p (C.evalAttr x)).mp hple
    have hxL' : L ≤ C.totalDamage x := hxL
    have hp_mem : p.cost ∈ {c : NNReal | ∃ d, L ≤ d ∧ AttrPair.mk c d ∈ C.cdpf} :=
      ⟨p.damage, hxL'.trans hle.2, by cases p; exact hp⟩
    exact le_trans (sInf_le ⟨p.cost, hp_mem, rfl⟩) (WithTop.coe_le_coe.mpr hle.1)

end General

section Examples

/-- Five-node alphabet of the concrete factory OR/AND attack tree. -/
inductive FactoryNode : Type
  | ps
  | ca
  | dr
  | pb
  | fd
  deriving DecidableEq, Repr

/-- Equivalence between `FactoryNode` and `Fin 5`. -/
def factoryNodeEquivFin : FactoryNode ≃ Fin 5 where
  toFun
    | .ps => 0
    | .ca => 1
    | .dr => 2
    | .pb => 3
    | .fd => 4
  invFun
    | ⟨0, _⟩ => .ps
    | ⟨1, _⟩ => .ca
    | ⟨2, _⟩ => .dr
    | ⟨3, _⟩ => .pb
    | ⟨4, _⟩ => .fd
  left_inv v := by cases v <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance for `FactoryNode`. -/
instance instFintypeFactoryNode : Fintype FactoryNode :=
  Fintype.ofEquiv (Fin 5) factoryNodeEquivFin.symm

/-- Adjacency relation for `factoryAT`. -/
@[expose] def factoryAdj : FactoryNode → FactoryNode → Prop
  | .ps, .ca => True
  | .ps, .dr => True
  | .dr, .pb => True
  | .dr, .fd => True
  | _, _ => False

/-- Acyclicity of `factoryAdj`. -/
lemma factory_acyclic : (Digraph.mk factoryAdj).IsAcyclic := by
  intro v hvv
  have hrank : ∀ u w : FactoryNode, factoryAdj u w →
      factoryNodeEquivFin u < factoryNodeEquivFin w := by
    intro u w huw
    cases u <;> cases w <;> simp [factoryAdj] at huw <;> decide
  have htr : ∀ {u w : FactoryNode}, TransGen factoryAdj u w →
      factoryNodeEquivFin u < factoryNodeEquivFin w := by
    intro u w h
    induction h with
    | single huv => exact hrank _ _ huv
    | tail _ hbc ih => exact ih.trans (hrank _ _ hbc)
  exact lt_irrefl _ (htr hvv)

/-- Concrete five-node factory attack tree (`ps = OR(ca, dr)`, `dr = AND(pb, fd)`). -/
@[expose] def factoryAT : AttackTree FactoryNode where
  graph := ⟨factoryAdj⟩
  root := .ps
  nodeType
    | .ps => .or
    | .ca => .bas
    | .dr => .and
    | .pb => .bas
    | .fd => .bas
  acyclic := factory_acyclic
  reachable_from_root v := by
    cases v
    · exact .refl
    · exact .single trivial
    · exact .single trivial
    · exact ReflTransGen.tail (.single (b := .dr) (show factoryAdj .ps .dr from trivial))
        (show factoryAdj .dr .pb from trivial)
    · exact ReflTransGen.tail (.single (b := .dr) (show factoryAdj .ps .dr from trivial))
        (show factoryAdj .dr .fd from trivial)
  bas_iff_isSink v := by
    cases v
    · constructor
      · intro h; cases h
      · intro h; exact False.elim (Digraph.IsSink.not_adj h FactoryNode.ca trivial)
    · exact ⟨fun _ w hw ↦ by cases w <;> simp [factoryAdj] at hw, fun _ ↦ rfl⟩
    · constructor
      · intro h; cases h
      · intro h; exact False.elim (Digraph.IsSink.not_adj h FactoryNode.pb trivial)
    · exact ⟨fun _ w hw ↦ by cases w <;> simp [factoryAdj] at hw, fun _ ↦ rfl⟩
    · exact ⟨fun _ w hw ↦ by cases w <;> simp [factoryAdj] at hw, fun _ ↦ rfl⟩

/-- Cost and damage decoration on `factoryAT` with BAS costs `(1, 3, 2)` and node damages
`(200, 0, 100, 0, 10)`. -/
@[expose] noncomputable def factoryCD : CdAttackTree FactoryNode where
  tree := factoryAT
  cost b := match b.1 with
    | .ca => 1
    | .pb => 3
    | .fd => 2
    | .ps | .dr => 0
  damage
    | .ps => 200
    | .ca => 0
    | .dr => 100
    | .pb => 0
    | .fd => 10

private lemma factory_children_ps :
    factoryAT.children .ps = {.ca, .dr} := by
  ext v
  simp only [AttackTree.mem_children_iff, Finset.mem_insert, Finset.mem_singleton]
  change factoryAdj .ps v ↔ v = .ca ∨ v = .dr
  cases v <;> simp [factoryAdj]

private lemma factory_children_dr :
    factoryAT.children .dr = {.pb, .fd} := by
  ext v
  simp only [AttackTree.mem_children_iff, Finset.mem_insert, Finset.mem_singleton]
  change factoryAdj .dr v ↔ v = .pb ∨ v = .fd
  cases v <;> simp [factoryAdj]

private lemma factory_totalCost (x : factoryCD.tree.Attack) :
    factoryCD.totalCost x =
      (if x ⟨.ca, rfl⟩ then 1 else 0) +
      (if x ⟨.pb, rfl⟩ then 3 else 0) +
      (if x ⟨.fd, rfl⟩ then 2 else 0) := by
  have hbas : (Finset.univ : Finset factoryAT.Bas) =
      {⟨.ca, rfl⟩, ⟨.pb, rfl⟩, ⟨.fd, rfl⟩} := by
    ext ⟨v, hv⟩
    cases v
    · exact absurd hv (by decide)
    · simp
    · exact absurd hv (by decide)
    · simp
    · simp
  change ∑ v : factoryAT.Bas, (if x v then factoryCD.cost v else 0) = _
  rw [hbas, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; decide),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; decide), Finset.sum_singleton]
  dsimp only [factoryCD]
  rw [add_assoc]
  rfl

private lemma factory_totalDamage (x : factoryCD.tree.Attack) :
    factoryCD.totalDamage x =
      (if x ⟨.ca, rfl⟩ || (x ⟨.pb, rfl⟩ && x ⟨.fd, rfl⟩) then 200 else 0) +
      (if x ⟨.pb, rfl⟩ && x ⟨.fd, rfl⟩ then 100 else 0) +
      (if x ⟨.fd, rfl⟩ then 10 else 0) := by
  have hfun : (Finset.univ : Finset FactoryNode) = {.ps, .ca, .dr, .pb, .fd} := by
    ext v; cases v <;> simp
  have hca : factoryAT.structureFun x .ca = x ⟨.ca, rfl⟩ :=
    AttackTree.structureFun_bas (x : factoryAT.Attack) (v := .ca) rfl
  have hpb : factoryAT.structureFun x .pb = x ⟨.pb, rfl⟩ :=
    AttackTree.structureFun_bas (x : factoryAT.Attack) (v := .pb) rfl
  have hfd : factoryAT.structureFun x .fd = x ⟨.fd, rfl⟩ :=
    AttackTree.structureFun_bas (x : factoryAT.Attack) (v := .fd) rfl
  have hdr : factoryAT.structureFun x .dr = (x ⟨.pb, rfl⟩ && x ⟨.fd, rfl⟩) := by
    have h' : factoryAT.structureFun x .dr =
        @decide (∀ w ∈ factoryAT.children .dr, factoryAT.structureFun x w = true)
          (Classical.propDecidable _) :=
      AttackTree.structureFun_and (x : factoryAT.Attack) (v := .dr) rfl
    rw [h', factory_children_dr]
    simp [hpb, hfd]
  have hps : factoryAT.structureFun x .ps =
      (x ⟨.ca, rfl⟩ || (x ⟨.pb, rfl⟩ && x ⟨.fd, rfl⟩)) := by
    have h' : factoryAT.structureFun x .ps =
        @decide (∃ w ∈ factoryAT.children .ps, factoryAT.structureFun x w = true)
          (Classical.propDecidable _) :=
      AttackTree.structureFun_or (x : factoryAT.Attack) (v := .ps) rfl
    rw [h', factory_children_ps]
    simp [hca, hdr]
  change ∑ v : FactoryNode,
    (if factoryAT.structureFun x v then factoryCD.damage v else 0) = _
  rw [hfun, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton]
  simp only [factoryCD, hps, hca, hdr, hpb, hfd, ite_self, zero_add]
  rw [add_assoc]
  rfl

/-- The cost-damage Pareto front of `factoryCD` equals `{(0,0), (1,200), (3,210), (5,310)}`. -/
theorem factory_cdpf :
    factoryCD.cdpf = {⟨0, 0⟩, ⟨1, 200⟩, ⟨3, 210⟩, ⟨5, 310⟩} := by
  have hrange : Set.range factoryCD.evalAttr =
      {⟨0, 0⟩, ⟨2, 10⟩, ⟨3, 0⟩, ⟨5, 310⟩, ⟨1, 200⟩, ⟨3, 210⟩, ⟨4, 200⟩, ⟨6, 310⟩} := by
    ext p
    simp only [Set.mem_range, CdAttackTree.evalAttr_def, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl⟩
      rw [factory_totalCost x, factory_totalDamage x]
      cases h1 : x ⟨.ca, rfl⟩ <;> cases h2 : x ⟨.pb, rfl⟩ <;> cases h3 : x ⟨.fd, rfl⟩ <;>
        norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · refine ⟨fun b ↦ match b.1 with | .ca => false | .pb => false | .fd => false | _ => false,
          ?_⟩
        rw [factory_totalCost, factory_totalDamage]; norm_num
      · refine ⟨fun b ↦ match b.1 with | .ca => false | .pb => false | .fd => true | _ => false,
          ?_⟩
        rw [factory_totalCost, factory_totalDamage]; norm_num
      · refine ⟨fun b ↦ match b.1 with | .ca => false | .pb => true | .fd => false | _ => false,
          ?_⟩
        rw [factory_totalCost, factory_totalDamage]; norm_num
      · refine ⟨fun b ↦ match b.1 with | .ca => false | .pb => true | .fd => true | _ => false,
          ?_⟩
        rw [factory_totalCost, factory_totalDamage]; norm_num
      · refine ⟨fun b ↦ match b.1 with | .ca => true | .pb => false | .fd => false | _ => false,
          ?_⟩
        rw [factory_totalCost, factory_totalDamage]; norm_num
      · refine ⟨fun b ↦ match b.1 with | .ca => true | .pb => false | .fd => true | _ => false,
          ?_⟩
        rw [factory_totalCost, factory_totalDamage]; norm_num
      · refine ⟨fun b ↦ match b.1 with | .ca => true | .pb => true | .fd => false | _ => false,
          ?_⟩
        rw [factory_totalCost, factory_totalDamage]; norm_num
      · refine ⟨fun b ↦ match b.1 with | .ca => true | .pb => true | .fd => true | _ => false,
          ?_⟩
        rw [factory_totalCost, factory_totalDamage]; norm_num
  rw [CdAttackTree.cdpf_def, hrange]
  ext ⟨c, d⟩
  rw [mem_paretoMin_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, AttrPair.lt_iff]
  constructor
  · rintro ⟨(h | h | h | h | h | h | h | h), hmin⟩ <;>
      obtain ⟨rfl, rfl⟩ := AttrPair.mk.inj h
    · exact Or.inl rfl
    · exact absurd (hmin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (by norm_num)
    · exact absurd (hmin (Or.inl rfl)) (by norm_num)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd (hmin (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (by norm_num)
    · exact absurd (hmin (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by norm_num)
  · rintro (h | h | h | h) <;>
      obtain ⟨rfl, rfl⟩ := AttrPair.mk.inj h
    · refine ⟨Or.inl rfl, ?_⟩
      rintro y (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_⟩
      rintro y (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), ?_⟩
      rintro y (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
      rintro y (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

/-- Under cost budget `U = 2`, the maximum damage of `factoryCD` equals `200`. -/
theorem factory_dgc_two : factoryCD.dgc 2 = 200 := by
  rw [factoryCD.dgc_eq_sup_cdpf 2, factory_cdpf]
  have hset : {d : NNReal | ∃ c ≤ (2 : NNReal),
      AttrPair.mk c d ∈ ({⟨0, 0⟩, ⟨1, 200⟩, ⟨3, 210⟩, ⟨5, 310⟩} : Set AttrPair)} =
      {0, 200} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, AttrPair.mk.injEq]
    constructor
    · rintro ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact .inl rfl
      · exact .inr rfl
      · norm_num at hc
      · norm_num at hc
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨1, by norm_num, .inr (.inl ⟨rfl, rfl⟩)⟩
  rw [hset]
  apply le_antisymm
  · exact csSup_le ⟨0, .inl rfl⟩ (by rintro d (rfl | rfl) <;> norm_num)
  · exact le_csSup (Set.Finite.bddAbove (by simp)) (.inr rfl)

/-- Nodes of the three-node OR attack tree (`top = OR(left, right)`). -/
inductive DummyLeftNode : Type
  | top
  | left
  | right
  deriving DecidableEq, Repr

/-- Equivalence between `DummyLeftNode` and `Fin 3`. -/
def dummyLeftNodeEquivFin : DummyLeftNode ≃ Fin 3 where
  toFun | .top => 0 | .left => 1 | .right => 2
  invFun | ⟨0, _⟩ => .top | ⟨1, _⟩ => .left | ⟨2, _⟩ => .right
  left_inv v := by cases v <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance for `DummyLeftNode`. -/
instance instFintypeDummyLeftNode : Fintype DummyLeftNode :=
  Fintype.ofEquiv (Fin 3) dummyLeftNodeEquivFin.symm

/-- Adjacency relation for `higherUpLeftAT`. -/
@[expose] def dummyLeftAdj : DummyLeftNode → DummyLeftNode → Prop
  | .top, .left => True
  | .top, .right => True
  | _, _ => False

/-- Three-node OR attack tree with root `top` over two BAS leaves `left` and `right`. -/
@[expose] def higherUpLeftAT : AttackTree DummyLeftNode where
  graph := ⟨dummyLeftAdj⟩
  root := .top
  nodeType | .top => .or | .left => .bas | .right => .bas
  acyclic v hvv := by
    have hstep : ∀ {a b : DummyLeftNode}, dummyLeftAdj a b → a = .top ∧ b ≠ .top := by
      intro a b hab
      cases a <;> cases b <;> simp [dummyLeftAdj] at hab <;> exact ⟨rfl, by decide⟩
    have htr : ∀ {u w : DummyLeftNode}, TransGen dummyLeftAdj u w → u = .top ∧ w ≠ .top := by
      intro u w h
      induction h with
      | single huv => exact hstep huv
      | tail _ hbc ih => exact absurd (hstep hbc).1 ih.2
    exact (htr hvv).2 (htr hvv).1
  reachable_from_root v := by
    cases v
    · exact .refl
    · exact .single trivial
    · exact .single trivial
  bas_iff_isSink v := by
    cases v
    · constructor
      · intro h; cases h
      · intro h; exact False.elim (Digraph.IsSink.not_adj h DummyLeftNode.left trivial)
    · exact ⟨fun _ w hw ↦ by cases w <;> simp [dummyLeftAdj] at hw, fun _ ↦ rfl⟩
    · exact ⟨fun _ w hw ↦ by cases w <;> simp [dummyLeftAdj] at hw, fun _ ↦ rfl⟩

/-- Nodes of the five-node split attack tree (`top = AND(dummy, OR(left, right))`). -/
inductive DummySplitNode : Type
  | top
  | dummy
  | midOr
  | left
  | right
  deriving DecidableEq, Repr

/-- Equivalence between `DummySplitNode` and `Fin 5`. -/
def dummySplitNodeEquivFin : DummySplitNode ≃ Fin 5 where
  toFun | .top => 0 | .dummy => 1 | .midOr => 2 | .left => 3 | .right => 4
  invFun
    | ⟨0, _⟩ => .top | ⟨1, _⟩ => .dummy | ⟨2, _⟩ => .midOr
    | ⟨3, _⟩ => .left | ⟨4, _⟩ => .right
  left_inv v := by cases v <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance for `DummySplitNode`. -/
instance instFintypeDummySplitNode : Fintype DummySplitNode :=
  Fintype.ofEquiv (Fin 5) dummySplitNodeEquivFin.symm

/-- Adjacency relation for `higherUpSplitAT`. -/
def dummySplitAdj : DummySplitNode → DummySplitNode → Prop
  | .top, .dummy => True
  | .top, .midOr => True
  | .midOr, .left => True
  | .midOr, .right => True
  | _, _ => False

/-- Five-node split attack tree `AND(dummy, OR(left, right))`. -/
def higherUpSplitAT : AttackTree DummySplitNode where
  graph := ⟨dummySplitAdj⟩
  root := .top
  nodeType
    | .top => .and
    | .dummy => .bas
    | .midOr => .or
    | .left => .bas
    | .right => .bas
  acyclic v hvv := by
    let rk : DummySplitNode → Nat
      | .top => 0 | .dummy => 1 | .midOr => 1 | .left => 2 | .right => 2
    have hstep : ∀ {a b : DummySplitNode}, dummySplitAdj a b → rk a < rk b := by
      intro a b hab
      cases a <;> cases b <;> simp [dummySplitAdj] at hab <;> decide
    have htr : ∀ {u w : DummySplitNode}, TransGen dummySplitAdj u w → rk u < rk w := by
      intro u w h
      induction h with
      | single huv => exact hstep huv
      | tail _ hbc ih => exact ih.trans (hstep hbc)
    exact lt_irrefl _ (htr hvv)
  reachable_from_root v := by
    cases v
    · exact .refl
    · exact .single trivial
    · exact .single trivial
    · exact ReflTransGen.tail (.single (b := .midOr) (show dummySplitAdj .top .midOr from trivial))
        (show dummySplitAdj .midOr .left from trivial)
    · exact ReflTransGen.tail (.single (b := .midOr) (show dummySplitAdj .top .midOr from trivial))
        (show dummySplitAdj .midOr .right from trivial)
  bas_iff_isSink v := by
    cases v
    · constructor
      · intro h; cases h
      · intro h; exact False.elim (Digraph.IsSink.not_adj h DummySplitNode.dummy trivial)
    · exact ⟨fun _ w hw ↦ by cases w <;> simp [dummySplitAdj] at hw, fun _ ↦ rfl⟩
    · constructor
      · intro h; cases h
      · intro h; exact False.elim (Digraph.IsSink.not_adj h DummySplitNode.left trivial)
    · exact ⟨fun _ w hw ↦ by cases w <;> simp [dummySplitAdj] at hw, fun _ ↦ rfl⟩
    · exact ⟨fun _ w hw ↦ by cases w <;> simp [dummySplitAdj] at hw, fun _ ↦ rfl⟩

/-- Cost-damage decoration on `higherUpSplitAT` with leaf costs `1` and internal damage `1` at
`top`. -/
noncomputable def higherUpMidCD : CdAttackTree DummySplitNode where
  tree := higherUpSplitAT
  cost b := match b.1 with
    | .dummy | .left | .right => 1
    | .top | .midOr => 0
  damage
    | .top => 1
    | .dummy | .midOr | .left | .right => 0

/-- Cost-damage decoration on `higherUpSplitAT` with leaf costs `1` and both cost `1` and
damage `1` placed on `dummy`. -/
noncomputable def higherUpRightCD : CdAttackTree DummySplitNode where
  tree := higherUpSplitAT
  cost b := match b.1 with
    | .dummy | .left | .right => 1
    | .top | .midOr => 0
  damage
    | .dummy => 1
    | .top | .midOr | .left | .right => 0

private lemma higherUpSplit_children_top :
    higherUpSplitAT.children .top = {.dummy, .midOr} := by
  ext v; simp [AttackTree.mem_children_iff, higherUpSplitAT, dummySplitAdj]; cases v <;> simp

private lemma higherUpSplit_children_midOr :
    higherUpSplitAT.children .midOr = {.left, .right} := by
  ext v; simp [AttackTree.mem_children_iff, higherUpSplitAT, dummySplitAdj]; cases v <;> simp

private lemma higherUpSplit_bas_univ :
    (Finset.univ : Finset higherUpSplitAT.Bas) =
      {⟨.dummy, rfl⟩, ⟨.left, rfl⟩, ⟨.right, rfl⟩} := by
  ext ⟨v, hv⟩
  cases v
  · exact absurd hv (by decide)
  · simp
  · exact absurd hv (by decide)
  · simp
  · simp

private lemma higherUpSplit_totalCost_mid (x : higherUpMidCD.tree.Attack) :
    higherUpMidCD.totalCost x =
      (if x ⟨.dummy, rfl⟩ then 1 else 0) +
      (if x ⟨.left, rfl⟩ then 1 else 0) +
      (if x ⟨.right, rfl⟩ then 1 else 0) := by
  change ∑ b : higherUpSplitAT.Bas, (if x b then higherUpMidCD.cost b else 0) = _
  rw [higherUpSplit_bas_univ,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; decide),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; decide),
    Finset.sum_singleton]
  dsimp only [higherUpMidCD]
  rw [add_assoc]
  rfl

private lemma higherUpSplit_totalCost_right (x : higherUpRightCD.tree.Attack) :
    higherUpRightCD.totalCost x =
      (if x ⟨.dummy, rfl⟩ then 1 else 0) +
      (if x ⟨.left, rfl⟩ then 1 else 0) +
      (if x ⟨.right, rfl⟩ then 1 else 0) := by
  change ∑ b : higherUpSplitAT.Bas, (if x b then higherUpRightCD.cost b else 0) = _
  rw [higherUpSplit_bas_univ,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; decide),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; decide),
    Finset.sum_singleton]
  dsimp only [higherUpRightCD]
  rw [add_assoc]
  rfl

/-- When internal node `top` of `higherUpLeftAT` carries cost `1` and damage `1` alongside unit
leaf costs, achieving `damage ≥ 1` has minimum cost `2`. -/
theorem higherUpLeft_minCost_damageOne :
    sInf {c : NNReal | ∃ x : higherUpLeftAT.Attack,
      (if higherUpLeftAT.structureFun x .top then (1 : NNReal) else 0) ≥ 1 ∧
      (∑ b : higherUpLeftAT.Bas, if x b then (1 : NNReal) else 0) +
        (if higherUpLeftAT.structureFun x .top then 1 else 0) = c} = 2 := by
  have hch : higherUpLeftAT.children .top = {.left, .right} := by
    ext v; simp [AttackTree.mem_children_iff, higherUpLeftAT, dummyLeftAdj]; cases v <;> simp
  have hbas : (Finset.univ : Finset higherUpLeftAT.Bas) = {⟨.left, rfl⟩, ⟨.right, rfl⟩} := by
    ext ⟨v, hv⟩
    cases v
    · exact absurd hv (by decide)
    · simp
    · simp
  have hsum : ∀ x : higherUpLeftAT.Attack,
      (∑ b : higherUpLeftAT.Bas, if x b then (1 : NNReal) else 0) =
        (if x ⟨.left, rfl⟩ then (1 : NNReal) else 0) + (if x ⟨.right, rfl⟩ then 1 else 0) := by
    intro x
    rw [hbas, Finset.sum_insert (by simp only [Finset.mem_singleton]; decide),
      Finset.sum_singleton]
  have htop : ∀ x : higherUpLeftAT.Attack,
      higherUpLeftAT.structureFun x .top = (x ⟨.left, rfl⟩ || x ⟨.right, rfl⟩) := by
    intro x
    have hl : higherUpLeftAT.structureFun x .left = x ⟨.left, rfl⟩ :=
      AttackTree.structureFun_bas x (v := DummyLeftNode.left) rfl
    have hr : higherUpLeftAT.structureFun x .right = x ⟨.right, rfl⟩ :=
      AttackTree.structureFun_bas x (v := DummyLeftNode.right) rfl
    rw [AttackTree.structureFun_or x (v := DummyLeftNode.top) rfl, hch]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
    rw [hl, hr]
    cases x ⟨.left, rfl⟩ <;> cases x ⟨.right, rfl⟩ <;> decide
  have hS : {c : NNReal | ∃ x : higherUpLeftAT.Attack,
      (if higherUpLeftAT.structureFun x .top then (1 : NNReal) else 0) ≥ 1 ∧
      (∑ b : higherUpLeftAT.Bas, if x b then (1 : NNReal) else 0) +
        (if higherUpLeftAT.structureFun x .top then 1 else 0) = c} = {2, 3} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hd, rfl⟩
      rw [htop x] at hd
      rw [hsum x, htop x]
      cases h1 : x ⟨.left, rfl⟩ <;> cases h2 : x ⟨.right, rfl⟩ <;> simp_all <;> norm_num
    · rintro (rfl | rfl)
      · refine ⟨fun b ↦ match b.1 with | .left => true | .right => false | .top => false, ?_⟩
        rw [hsum _, htop _]
        norm_num
      · refine ⟨fun b ↦ match b.1 with | .left => true | .right => true | .top => false, ?_⟩
        rw [hsum _, htop _]
        norm_num
  rw [hS]
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _) (.inl rfl)
  · exact le_csInf ⟨2, .inl rfl⟩ (by rintro c (rfl | rfl) <;> norm_num)

/-- Moving the internal cost of `top` to the dummy BAS leaf in `higherUpMidCD` preserves the
minimum cost `2` to achieve damage `1` (`higherUpMidCD.cgd 1 = 2`). -/
theorem higherUpMid_minCost_damageOne : higherUpMidCD.cgd 1 = (2 : NNReal) := by
  have htot : ∀ x : higherUpMidCD.tree.Attack,
      higherUpMidCD.totalDamage x =
        if (x ⟨.dummy, rfl⟩ && (x ⟨.left, rfl⟩ || x ⟨.right, rfl⟩)) then 1 else 0 := by
    intro x
    change ∑ v : DummySplitNode,
      (if higherUpSplitAT.structureFun x v then higherUpMidCD.damage v else 0) = _
    have hfun : (Finset.univ : Finset DummySplitNode) = {.top, .dummy, .midOr, .left, .right} := by
      ext v; cases v <;> simp
    have hd : higherUpSplitAT.structureFun x .dummy = x ⟨.dummy, rfl⟩ :=
      AttackTree.structureFun_bas x (v := .dummy) rfl
    have hl : higherUpSplitAT.structureFun x .left = x ⟨.left, rfl⟩ :=
      AttackTree.structureFun_bas x (v := .left) rfl
    have hr : higherUpSplitAT.structureFun x .right = x ⟨.right, rfl⟩ :=
      AttackTree.structureFun_bas x (v := .right) rfl
    have hm : higherUpSplitAT.structureFun x .midOr = (x ⟨.left, rfl⟩ || x ⟨.right, rfl⟩) := by
      have h' : higherUpSplitAT.structureFun x .midOr =
          @decide (∃ w ∈ higherUpSplitAT.children .midOr, higherUpSplitAT.structureFun x w = true)
            (Classical.propDecidable _) :=
        AttackTree.structureFun_or (x : higherUpSplitAT.Attack) (v := .midOr) rfl
      rw [h', higherUpSplit_children_midOr]
      simp [hl, hr]
    have ht : higherUpSplitAT.structureFun x .top =
        (x ⟨.dummy, rfl⟩ && (x ⟨.left, rfl⟩ || x ⟨.right, rfl⟩)) := by
      have h' : higherUpSplitAT.structureFun x .top =
          @decide (∀ w ∈ higherUpSplitAT.children .top, higherUpSplitAT.structureFun x w = true)
            (Classical.propDecidable _) :=
        AttackTree.structureFun_and (x : higherUpSplitAT.Attack) (v := .top) rfl
      rw [h', higherUpSplit_children_top]
      simp [hd, hm]
    rw [hfun, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp [higherUpMidCD, ht]
  rw [CdAttackTree.cgd_def]
  apply le_antisymm
  · refine sInf_le ⟨fun b ↦ match b.1 with | .dummy => true | .left => true | _ => false, ?_, ?_⟩
    · change 1 ≤ higherUpMidCD.totalDamage _
      rw [htot]
      norm_num
    · rw [WithTop.coe_eq_coe, higherUpSplit_totalCost_mid]
      norm_num
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    change 1 ≤ higherUpMidCD.totalDamage x at hx
    rw [htot] at hx
    rw [WithTop.coe_le_coe, higherUpSplit_totalCost_mid]
    cases hd : x ⟨.dummy, rfl⟩ <;> cases hl : x ⟨.left, rfl⟩ <;> cases hr : x ⟨.right, rfl⟩ <;>
      simp_all <;> norm_num

/-- Moving internal damage to the dummy BAS leaf in `higherUpRightCD` lowers the minimum cost
for damage `1` from `2` to `1` (`higherUpRightCD.cgd 1 = 1`), showing non-equivalence. -/
theorem higherUpRight_minCost_damageOne : higherUpRightCD.cgd 1 = (1 : NNReal) := by
  have htot : ∀ x : higherUpRightCD.tree.Attack,
      higherUpRightCD.totalDamage x = if x ⟨.dummy, rfl⟩ then 1 else 0 := by
    intro x
    change ∑ v : DummySplitNode,
      (if higherUpSplitAT.structureFun x v then higherUpRightCD.damage v else 0) = _
    have hfun : (Finset.univ : Finset DummySplitNode) = {.top, .dummy, .midOr, .left, .right} := by
      ext v; cases v <;> simp
    have hd : higherUpSplitAT.structureFun x .dummy = x ⟨.dummy, rfl⟩ :=
      AttackTree.structureFun_bas x (v := .dummy) rfl
    rw [hfun, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [higherUpRightCD, ite_self, zero_add, add_zero]
    rw [hd]
    rfl
  rw [CdAttackTree.cgd_def]
  apply le_antisymm
  · refine sInf_le ⟨fun b ↦ match b.1 with | .dummy => true | _ => false, ?_, ?_⟩
    · change 1 ≤ higherUpRightCD.totalDamage _
      rw [htot]
      norm_num
    · rw [WithTop.coe_eq_coe, higherUpSplit_totalCost_right]
      norm_num
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    change 1 ≤ higherUpRightCD.totalDamage x at hx
    rw [htot] at hx
    rw [WithTop.coe_le_coe, higherUpSplit_totalCost_right]
    cases hd : x ⟨.dummy, rfl⟩ <;> cases hl : x ⟨.left, rfl⟩ <;> cases hr : x ⟨.right, rfl⟩ <;>
      simp_all

end Examples

end CdAttackTree

end Papers.arxiv_2304_05812
