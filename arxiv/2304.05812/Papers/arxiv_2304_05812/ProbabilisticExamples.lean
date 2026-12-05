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

public import Papers.arxiv_2304_05812.Probabilistic

import Mathlib.Tactic.FinCases

/-!
# Probabilistic Cost-Damage Examples

Formalizes the concrete probabilistic examples of Sections 8–9 of Lopuhaä-Zwakenberg and Stoelinga
(*Cost-damage analysis of attack trees*, `arXiv:2304.05812v1`):

- **Example 8 & Example 9**: `factoryCDP` extending `CdAttackTree.factoryCD`
  with success probabilities `(0.2, 0.4, 0.9)`, verifying the four nonzero probabilities of
  `Y_{(0,1,1)}` (`0.06`, `0.54`, `0.04`, `0.36`) and computing `d̂_E(0,1,1) = 117`.
- **Example 10 (`\label{ex:double}`, `CDP_example.drawio.pdf`)**: `doubleOrCDP` (two-BAS OR-tree on
  `CdAttackTree.higherUpLeftAT` with `c = 1, d = 0, p = 0.5` on leaves and `d = 1` on root),
  showing `d̂_E(1,0) = 0.5`, `d̂_E(1,1) = 0.75`, and why `cedpf` equals `{(0,0), (1,1/2), (2,3/4)}`
  whereas deterministic `cdpf` equals `{(0,0), (1,1)}`.

## Main declarations

- `Papers.arxiv_2304_05812.factoryCDP`, `Papers.arxiv_2304_05812.factoryAttack`,
  `Papers.arxiv_2304_05812.factoryCDP_actualizedProb_000`,
  `Papers.arxiv_2304_05812.factoryCDP_actualizedProb_001`,
  `Papers.arxiv_2304_05812.factoryCDP_actualizedProb_010`,
  `Papers.arxiv_2304_05812.factoryCDP_actualizedProb_011`,
  `Papers.arxiv_2304_05812.factoryCDP_expectedDamage_011`,
  `Papers.arxiv_2304_05812.factoryCDP_expectedDamage_011_ne_112`
- `Papers.arxiv_2304_05812.doubleOrCDP`, `Papers.arxiv_2304_05812.doubleOrAttack`,
  `Papers.arxiv_2304_05812.higherUpLeftAT_isTreelike`,
  `Papers.arxiv_2304_05812.doubleOrCDP_probStructureFun_10`,
  `Papers.arxiv_2304_05812.doubleOrCDP_probStructureFun_11`,
  `Papers.arxiv_2304_05812.doubleOrCDP_expectedDamage_10`,
  `Papers.arxiv_2304_05812.doubleOrCDP_expectedDamage_11`,
  `Papers.arxiv_2304_05812.doubleOrCDP_toCdAttackTree_cdpf`,
  `Papers.arxiv_2304_05812.doubleOrCDP_cedpf`

## Source correspondence

- `camready_heavy.tex` (`arXiv:2304.05812v1`, Sections 8–9):
  - `\label{ex:bank4}` (Examples 8–9, L743–768): `factoryCDP`, `factoryCDP_actualizedProb_000`,
    `factoryCDP_actualizedProb_001`, `factoryCDP_actualizedProb_010`,
    `factoryCDP_actualizedProb_011`, `factoryCDP_expectedDamage_011`
  - `\label{ex:double}` (Example 10, L821–837, `CDP_example.drawio.pdf`): `doubleOrCDP`,
    `doubleOrCDP_probStructureFun_10`, `doubleOrCDP_probStructureFun_11`,
    `doubleOrCDP_expectedDamage_10`, `doubleOrCDP_expectedDamage_11`,
    `doubleOrCDP_toCdAttackTree_cdpf`, `doubleOrCDP_cedpf`

## Formalization Notes

In `camready_heavy.tex` (`arXiv:2304.05812v1`, Section 8, Example 9 at L767 continuing
`\label{ex:bank4}`), the expected damage evaluation states
`d̂_E(0,1,1) = 0.06 * 0 + 0.54 * 0 + 0.04 * 10 + 0.36 * 310 = 112`,
pairing `0.54` (`Y = (0,0,1)`) with `0` and `0.04` (`Y = (0,1,0)`) with `10`. Using the actual
damages `d̂(0,0,1) = 10` and `d̂(0,1,0) = 0` from Example 1 gives
`d̂_E(0,1,1) = 0.06 * 0 + 0.54 * 10 + 0.04 * 0 + 0.36 * 310 = 117`
(`factoryCDP_expectedDamage_011`, `factoryCDP_expectedDamage_011_ne_112`).
-/

@[expose] public section

namespace Papers.arxiv_2304_05812

open Finset Function CdAttackTree

/-- The factory cdp-AT extending `factoryCD` with probabilities
`p(ca) = 0.2`, `p(pb) = 0.4`, `p(fd) = 0.9`. -/
noncomputable def factoryCDP : CdpAttackTree FactoryNode where
  toCdAttackTree := factoryCD
  prob b := match b.1 with
    | .ca => ⟨0.2, by norm_num⟩
    | .pb => ⟨0.4, by norm_num⟩
    | .fd => ⟨0.9, by norm_num⟩
    | .ps | .dr => ⟨0, by norm_num⟩

/-- Attack constructor `(x_ca, x_pb, x_fd)` on `factoryCDP`. -/
def factoryAttack (ca pb fd : Bool) : factoryCDP.tree.Attack :=
  fun b ↦ match b.1 with
    | .ca => ca
    | .pb => pb
    | .fd => fd
    | .ps | .dr => false

private lemma factory_actualizedProb_011_eval (ca pb fd : Bool) :
    factoryCDP.actualizedProb (factoryAttack false true true) (factoryAttack ca pb fd) =
      if ca then 0 else
        (if pb then (0.4 : ℝ) else 0.6) * (if fd then (0.9 : ℝ) else 0.1) := by
  have hact : Finset.univ.filter
      (fun b : factoryCDP.tree.Bas ↦ factoryAttack false true true b = true) =
      {⟨.pb, rfl⟩, ⟨.fd, rfl⟩} := by
    ext ⟨v, hv⟩
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    cases v
    · change NodeType.or = NodeType.bas at hv; cases hv
    · simp only [factoryAttack, Finset.mem_univ, true_and, Bool.false_eq_true, false_iff, not_or]
      exact ⟨fun h ↦ FactoryNode.noConfusion (congrArg Subtype.val h),
        fun h ↦ FactoryNode.noConfusion (congrArg Subtype.val h)⟩
    · change NodeType.and = NodeType.bas at hv; cases hv
    · simp [factoryAttack]
    · simp [factoryAttack]
  have hle : factoryAttack ca pb fd ≤ factoryAttack false true true ↔ ca = false := by
    constructor
    · intro h
      have hca : factoryAttack ca pb fd ⟨.ca, rfl⟩ ≤
          factoryAttack false true true ⟨.ca, rfl⟩ := h ⟨.ca, rfl⟩
      cases ca
      · rfl
      · change true ≤ false at hca
        exact absurd hca (by decide)
    · rintro rfl ⟨v, hv⟩
      cases v <;> simp only [factoryAttack]
      · change NodeType.or = NodeType.bas at hv; cases hv
      · exact le_rfl
      · change NodeType.and = NodeType.bas at hv; cases hv
      · exact Bool.le_true _
      · exact Bool.le_true _
  rw [CdpAttackTree.actualizedProb_def, hact]
  cases ca
  · have htrue : factoryAttack false pb fd ≤ factoryAttack false true true := hle.mpr rfl
    rw [ite_eq_left htrue, ite_eq_right Bool.false_ne_true]
    have hne : (⟨.pb, rfl⟩ : factoryCDP.tree.Bas) ≠ ⟨.fd, rfl⟩ := fun h' ↦
      FactoryNode.noConfusion (congrArg Subtype.val h')
    rw [Finset.prod_insert (by simp [hne]), Finset.prod_singleton]
    dsimp only [factoryCDP, factoryCD, factoryAttack]
    cases pb <;> cases fd <;> norm_num
  · have hfalse : ¬ factoryAttack true pb fd ≤ factoryAttack false true true :=
      fun h ↦ Bool.false_ne_true (hle.mp h).symm
    rw [ite_eq_right hfalse, ite_eq_left rfl]

/-- In `factoryCDP`, `P(Y_{(0,1,1)} = (0,0,0)) = 0.06`. -/
theorem factoryCDP_actualizedProb_000 :
    factoryCDP.actualizedProb (factoryAttack false true true) (factoryAttack false false false) =
      0.06 := by
  rw [factory_actualizedProb_011_eval]; norm_num

/-- In `factoryCDP`, `P(Y_{(0,1,1)} = (0,0,1)) = 0.54`. -/
theorem factoryCDP_actualizedProb_001 :
    factoryCDP.actualizedProb (factoryAttack false true true) (factoryAttack false false true) =
      0.54 := by
  rw [factory_actualizedProb_011_eval]; norm_num

/-- In `factoryCDP`, `P(Y_{(0,1,1)} = (0,1,0)) = 0.04`. -/
theorem factoryCDP_actualizedProb_010 :
    factoryCDP.actualizedProb (factoryAttack false true true) (factoryAttack false true false) =
      0.04 := by
  rw [factory_actualizedProb_011_eval]; norm_num

/-- In `factoryCDP`, `P(Y_{(0,1,1)} = (0,1,1)) = 0.36`. -/
theorem factoryCDP_actualizedProb_011 :
    factoryCDP.actualizedProb (factoryAttack false true true) (factoryAttack false true true) =
      0.36 := by
  rw [factory_actualizedProb_011_eval]; norm_num

private lemma factory_totalDamage_eval (ca pb fd : Bool) :
    factoryCDP.toCdAttackTree.totalDamage (factoryAttack ca pb fd) =
      (if ca || (pb && fd) then 200 else 0) +
      (if pb && fd then 100 else 0) +
      (if fd then 10 else 0) := by
  have hch_ps : factoryCDP.tree.children .ps = {.ca, .dr} := by
    ext v
    simp only [AttackTree.mem_children_iff, Finset.mem_insert, Finset.mem_singleton]
    change factoryAdj .ps v ↔ v = .ca ∨ v = .dr
    cases v <;> simp [factoryAdj]
  have hch_dr : factoryCDP.tree.children .dr = {.pb, .fd} := by
    ext v
    simp only [AttackTree.mem_children_iff, Finset.mem_insert, Finset.mem_singleton]
    change factoryAdj .dr v ↔ v = .pb ∨ v = .fd
    cases v <;> simp [factoryAdj]
  have hfun : (Finset.univ : Finset FactoryNode) = {.ps, .ca, .dr, .pb, .fd} := by
    ext v; cases v <;> simp
  have hca : factoryCDP.tree.structureFun (factoryAttack ca pb fd) .ca = ca :=
    AttackTree.structureFun_bas _ (v := FactoryNode.ca) rfl
  have hpb : factoryCDP.tree.structureFun (factoryAttack ca pb fd) .pb = pb :=
    AttackTree.structureFun_bas _ (v := FactoryNode.pb) rfl
  have hfd : factoryCDP.tree.structureFun (factoryAttack ca pb fd) .fd = fd :=
    AttackTree.structureFun_bas _ (v := FactoryNode.fd) rfl
  have hdr : factoryCDP.tree.structureFun (factoryAttack ca pb fd) .dr = (pb && fd) := by
    have h' := AttackTree.structureFun_and (factoryAttack ca pb fd) (v := FactoryNode.dr) rfl
    rw [h', hch_dr]; simp [hpb, hfd]
  have hps : factoryCDP.tree.structureFun (factoryAttack ca pb fd) .ps = (ca || (pb && fd)) := by
    have h' := AttackTree.structureFun_or (factoryAttack ca pb fd) (v := FactoryNode.ps) rfl
    rw [h', hch_ps]; simp [hca, hdr]
  rw [CdAttackTree.totalDamage_def]
  change ∑ v : FactoryNode,
    (if factoryCDP.tree.structureFun (factoryAttack ca pb fd) v then
      factoryCDP.toCdAttackTree.damage v else 0) = _
  rw [hfun, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  rw [hps, hca, hdr, hpb, hfd]
  dsimp only [factoryCDP, factoryCD]
  simp only [ite_self, zero_add, add_assoc]

private def factoryAttackEquiv : factoryCDP.tree.Attack ≃ Bool × Bool × Bool where
  toFun y := (y ⟨.ca, rfl⟩, y ⟨.pb, rfl⟩, y ⟨.fd, rfl⟩)
  invFun t := factoryAttack t.1 t.2.1 t.2.2
  left_inv y := by
    ext ⟨v, hv⟩
    cases v
    · change NodeType.or = NodeType.bas at hv; cases hv
    · rfl
    · change NodeType.and = NodeType.bas at hv; cases hv
    · rfl
    · rfl
  right_inv := by rintro ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> rfl

/-- In `factoryCDP`, the expected damage of attack `(0, 1, 1)` equals `117`. -/
theorem factoryCDP_expectedDamage_011 :
    factoryCDP.expectedDamage (factoryAttack false true true) = 117 := by
  apply NNReal.coe_inj.mp
  rw [CdpAttackTree.expectedDamage_def, NNReal.coe_ofNat]
  rw [Fintype.sum_equiv factoryAttackEquiv _ (fun t ↦
    factoryCDP.actualizedProb (factoryAttack false true true) (factoryAttack t.1 t.2.1 t.2.2) *
      (factoryCDP.toCdAttackTree.totalDamage (factoryAttack t.1 t.2.1 t.2.2) : ℝ)) (fun y ↦ by
    have heq : factoryAttack (y ⟨.ca, rfl⟩) (y ⟨.pb, rfl⟩) (y ⟨.fd, rfl⟩) = y :=
      factoryAttackEquiv.left_inv y
    change factoryCDP.actualizedProb (factoryAttack false true true) y *
        (factoryCDP.toCdAttackTree.totalDamage y : ℝ) =
      factoryCDP.actualizedProb (factoryAttack false true true)
        (factoryAttack (y ⟨.ca, rfl⟩) (y ⟨.pb, rfl⟩) (y ⟨.fd, rfl⟩)) *
        (factoryCDP.toCdAttackTree.totalDamage
          (factoryAttack (y ⟨.ca, rfl⟩) (y ⟨.pb, rfl⟩) (y ⟨.fd, rfl⟩)) : ℝ)
    rw [heq])]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, factory_actualizedProb_011_eval,
    factory_totalDamage_eval]
  norm_num

/-- Witness showing `d̂_E(0, 1, 1) ≠ 112` on `factoryCDP`. -/
theorem factoryCDP_expectedDamage_011_ne_112 :
    factoryCDP.expectedDamage (factoryAttack false true true) ≠ 112 := by
  rw [factoryCDP_expectedDamage_011]; norm_num

/-- Two-BAS OR-tree reusing `higherUpLeftAT` with `c(left) = c(right) = 1`,
`d(left) = d(right) = 0`, `d(top) = 1`, and `p(left) = p(right) = 0.5`. -/
noncomputable def doubleOrCDP : CdpAttackTree DummyLeftNode where
  tree := higherUpLeftAT
  cost b := match b.1 with
    | .left | .right => 1
    | .top => 0
  damage
    | .top => 1
    | .left | .right => 0
  prob b := match b.1 with
    | .left | .right => ⟨0.5, by norm_num⟩
    | .top => ⟨0, by norm_num⟩

/-- Attack constructor `(x_left, x_right)` on `doubleOrCDP`. -/
def doubleOrAttack (l r : Bool) : doubleOrCDP.tree.Attack :=
  fun b ↦ match b.1 with
    | .left => l
    | .right => r
    | .top => false

/-- `higherUpLeftAT` is treelike. -/
theorem higherUpLeftAT_isTreelike : higherUpLeftAT.IsTreelike := by
  refine ⟨higherUpLeftAT.acyclic, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
  change dummyLeftAdj u₁ v at h₁
  change dummyLeftAdj u₂ v at h₂
  cases u₁ <;> cases u₂ <;> cases v <;>
    simp only [dummyLeftAdj] at h₁ h₂ <;> cases h₁ <;> cases h₂ <;> rfl

private lemma doubleOr_children_top :
    doubleOrCDP.tree.children .top = {.left, .right} := by
  ext v
  simp only [AttackTree.mem_children_iff, Finset.mem_insert, Finset.mem_singleton]
  change dummyLeftAdj .top v ↔ v = .left ∨ v = .right
  cases v <;> simp [dummyLeftAdj]

private lemma doubleOr_bas_univ :
    (Finset.univ : Finset doubleOrCDP.tree.Bas) = {⟨.left, rfl⟩, ⟨.right, rfl⟩} := by
  ext ⟨v, hv⟩
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  cases v
  · change NodeType.or = NodeType.bas at hv; cases hv
  · exact .inl rfl
  · exact .inr rfl

private def doubleOrAttackEquiv : doubleOrCDP.tree.Attack ≃ Bool × Bool where
  toFun y := (y ⟨.left, rfl⟩, y ⟨.right, rfl⟩)
  invFun t := doubleOrAttack t.1 t.2
  left_inv y := by
    ext ⟨v, hv⟩
    cases v
    · change NodeType.or = NodeType.bas at hv; cases hv
    · rfl
    · rfl
  right_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl

private lemma doubleOr_totalCost (l r : Bool) :
    doubleOrCDP.toCdAttackTree.totalCost (doubleOrAttack l r) =
      (if l then 1 else 0) + (if r then 1 else 0) := by
  rw [CdAttackTree.totalCost_def]
  change ∑ b : doubleOrCDP.tree.Bas,
    (if doubleOrAttack l r b then doubleOrCDP.cost b else 0) = _
  have hne : (⟨.left, rfl⟩ : doubleOrCDP.tree.Bas) ≠ ⟨.right, rfl⟩ := fun h ↦
    DummyLeftNode.noConfusion (congrArg Subtype.val h)
  rw [doubleOr_bas_univ, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
  rfl

private lemma doubleOr_totalDamage (l r : Bool) :
    doubleOrCDP.toCdAttackTree.totalDamage (doubleOrAttack l r) =
      if l || r then 1 else 0 := by
  have hfun : (Finset.univ : Finset DummyLeftNode) = {.top, .left, .right} := by
    ext v; cases v <;> simp
  have hl : doubleOrCDP.tree.structureFun (doubleOrAttack l r) .left = l :=
    AttackTree.structureFun_bas _ (v := DummyLeftNode.left) rfl
  have hr : doubleOrCDP.tree.structureFun (doubleOrAttack l r) .right = r :=
    AttackTree.structureFun_bas _ (v := DummyLeftNode.right) rfl
  have htop : doubleOrCDP.tree.structureFun (doubleOrAttack l r) .top = (l || r) := by
    have h' := AttackTree.structureFun_or (doubleOrAttack l r) (v := DummyLeftNode.top) rfl
    rw [h', doubleOr_children_top]; simp [hl, hr]
  rw [CdAttackTree.totalDamage_def]
  change ∑ v : DummyLeftNode,
    (if doubleOrCDP.tree.structureFun (doubleOrAttack l r) v then doubleOrCDP.damage v else 0) = _
  rw [hfun, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  rw [htop, hl, hr]
  dsimp only [doubleOrCDP]
  simp only [ite_self, add_zero]

private lemma doubleOr_probStructureFun_top (l r : Bool) :
    (doubleOrCDP.probStructureFun (doubleOrAttack l r) .top : ℝ) =
      (if l then (0.5 : ℝ) else 0) + (if r then (0.5 : ℝ) else 0) -
        (if l then (0.5 : ℝ) else 0) * (if r then (0.5 : ℝ) else 0) := by
  have hne : (DummyLeftNode.left : DummyLeftNode) ≠ .right := fun h ↦
    DummyLeftNode.noConfusion h
  rw [doubleOrCDP.probStructureFun_or_of_isTreelike higherUpLeftAT_isTreelike
    (doubleOrAttack l r) rfl doubleOr_children_top hne]
  have hl : (doubleOrCDP.probStructureFun (doubleOrAttack l r) .left : ℝ) =
      if l then 0.5 else 0 := by
    rw [doubleOrCDP.probStructureFun_bas (doubleOrAttack l r) (v := DummyLeftNode.left) rfl]
    rfl
  have hr : (doubleOrCDP.probStructureFun (doubleOrAttack l r) .right : ℝ) =
      if r then 0.5 else 0 := by
    rw [doubleOrCDP.probStructureFun_bas (doubleOrAttack l r) (v := DummyLeftNode.right) rfl]
    rfl
  rw [hl, hr]

private lemma doubleOr_expectedDamage_eval (l r : Bool) :
    (doubleOrCDP.expectedDamage (doubleOrAttack l r) : ℝ) =
      (if l then (0.5 : ℝ) else 0) + (if r then (0.5 : ℝ) else 0) -
        (if l then (0.5 : ℝ) else 0) * (if r then (0.5 : ℝ) else 0) := by
  rw [doubleOrCDP.expectedDamage_eq_sum_probStructureFun]
  have hfun : (Finset.univ : Finset DummyLeftNode) = {.top, .left, .right} := by
    ext v; cases v <;> simp
  rw [hfun, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  change (doubleOrCDP.probStructureFun (doubleOrAttack l r) .top : ℝ) * ((1 : NNReal) : ℝ) +
    ((doubleOrCDP.probStructureFun (doubleOrAttack l r) .left : ℝ) * ((0 : NNReal) : ℝ) +
     (doubleOrCDP.probStructureFun (doubleOrAttack l r) .right : ℝ) * ((0 : NNReal) : ℝ)) = _
  rw [doubleOr_probStructureFun_top]
  simp

/-- In `doubleOrCDP`, attempting one BAS gives root activation probability `0.5`. -/
theorem doubleOrCDP_probStructureFun_10 :
    (doubleOrCDP.probStructureFun (doubleOrAttack true false) .top : ℝ) = 0.5 := by
  rw [doubleOr_probStructureFun_top]; norm_num

/-- In `doubleOrCDP`, attempting both BASs increases root activation probability to `0.75`. -/
theorem doubleOrCDP_probStructureFun_11 :
    (doubleOrCDP.probStructureFun (doubleOrAttack true true) .top : ℝ) = 0.75 := by
  rw [doubleOr_probStructureFun_top]; norm_num

/-- In `doubleOrCDP`, attempting one BAS yields expected damage `0.5`. -/
theorem doubleOrCDP_expectedDamage_10 :
    (doubleOrCDP.expectedDamage (doubleOrAttack true false) : ℝ) = 0.5 := by
  rw [doubleOr_expectedDamage_eval]; norm_num

/-- In `doubleOrCDP`, attempting both BASs yields expected damage `0.75`. -/
theorem doubleOrCDP_expectedDamage_11 :
    (doubleOrCDP.expectedDamage (doubleOrAttack true true) : ℝ) = 0.75 := by
  rw [doubleOr_expectedDamage_eval]; norm_num

/-- In the deterministic model for `doubleOrCDP`, `(2, 1)` is dominated by `(1, 1)`, so the
deterministic Pareto front is `{(0, 0), (1, 1)}`. -/
theorem doubleOrCDP_toCdAttackTree_cdpf :
    doubleOrCDP.toCdAttackTree.cdpf = {⟨0, 0⟩, ⟨1, 1⟩} := by
  have hrange : Set.range doubleOrCDP.toCdAttackTree.evalAttr =
      {⟨0, 0⟩, ⟨1, 1⟩, ⟨2, 1⟩} := by
    ext p
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl⟩
      have hx : x = doubleOrAttack (x ⟨.left, rfl⟩) (x ⟨.right, rfl⟩) :=
        doubleOrAttackEquiv.left_inv x |>.symm
      rw [hx, CdAttackTree.evalAttr_def, doubleOr_totalCost, doubleOr_totalDamage]
      cases x ⟨.left, rfl⟩ <;> cases x ⟨.right, rfl⟩ <;> norm_num
    · rintro (rfl | rfl | rfl)
      · refine ⟨doubleOrAttack false false, ?_⟩
        rw [CdAttackTree.evalAttr_def, doubleOr_totalCost, doubleOr_totalDamage]; norm_num
      · refine ⟨doubleOrAttack true false, ?_⟩
        rw [CdAttackTree.evalAttr_def, doubleOr_totalCost, doubleOr_totalDamage]; norm_num
      · refine ⟨doubleOrAttack true true, ?_⟩
        rw [CdAttackTree.evalAttr_def, doubleOr_totalCost, doubleOr_totalDamage]; norm_num
  rw [CdAttackTree.cdpf_def, hrange]
  ext ⟨c, d⟩
  rw [mem_paretoMin_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, AttrPair.lt_iff]
  constructor
  · rintro ⟨(h | h | h), hmin⟩ <;> obtain ⟨rfl, rfl⟩ := AttrPair.mk.inj h
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd (hmin (.inr (.inl rfl))) (by norm_num)
  · rintro (h | h) <;> obtain ⟨rfl, rfl⟩ := AttrPair.mk.inj h
    · refine ⟨.inl rfl, ?_⟩; rintro y (rfl | rfl | rfl) <;> norm_num
    · refine ⟨.inr (.inl rfl), ?_⟩; rintro y (rfl | rfl | rfl) <;> norm_num

/-- In the probabilistic model for `doubleOrCDP`, attempting both BASs increases expected damage
from `1/2` to `3/4`, so all three pairs `{(0, 0), (1, 1/2), (2, 3/4)}` belong to `cedpf`. -/
theorem doubleOrCDP_cedpf :
    doubleOrCDP.cedpf = {⟨0, 0⟩, ⟨1, 1 / 2⟩, ⟨2, 3 / 4⟩} := by
  have hed : ∀ l r : Bool,
      doubleOrCDP.expectedDamage (doubleOrAttack l r) =
        if l then (if r then (3 / 4 : NNReal) else (1 / 2 : NNReal))
        else (if r then (1 / 2 : NNReal) else 0) := by
    intro l r
    apply NNReal.coe_inj.mp
    rw [doubleOr_expectedDamage_eval]
    cases l <;> cases r <;> norm_num
  have hrange : Set.range doubleOrCDP.evalExpAttr =
      {⟨0, 0⟩, ⟨1, 1 / 2⟩, ⟨2, 3 / 4⟩} := by
    ext p
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl⟩
      have hx : x = doubleOrAttack (x ⟨.left, rfl⟩) (x ⟨.right, rfl⟩) :=
        doubleOrAttackEquiv.left_inv x |>.symm
      rw [hx, CdpAttackTree.evalExpAttr_def, doubleOr_totalCost, hed]
      cases x ⟨.left, rfl⟩ <;> cases x ⟨.right, rfl⟩ <;> norm_num
    · rintro (rfl | rfl | rfl)
      · refine ⟨doubleOrAttack false false, ?_⟩
        rw [CdpAttackTree.evalExpAttr_def, doubleOr_totalCost, hed]; norm_num
      · refine ⟨doubleOrAttack true false, ?_⟩
        rw [CdpAttackTree.evalExpAttr_def, doubleOr_totalCost, hed]; norm_num
      · refine ⟨doubleOrAttack true true, ?_⟩
        rw [CdpAttackTree.evalExpAttr_def, doubleOr_totalCost, hed]; norm_num
  rw [CdpAttackTree.cedpf_def, hrange]
  ext ⟨c, d⟩
  rw [mem_paretoMin_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, AttrPair.lt_iff]
  constructor
  · rintro ⟨h, -⟩; exact h
  · rintro (h | h | h) <;> obtain ⟨rfl, rfl⟩ := AttrPair.mk.inj h
    · refine ⟨.inl rfl, ?_⟩; rintro y (rfl | rfl | rfl) <;> norm_num
    · refine ⟨.inr (.inl rfl), ?_⟩; rintro y (rfl | rfl | rfl) <;> norm_num
    · refine ⟨.inr (.inr rfl), ?_⟩; rintro y (rfl | rfl | rfl) <;> norm_num

end Papers.arxiv_2304_05812
