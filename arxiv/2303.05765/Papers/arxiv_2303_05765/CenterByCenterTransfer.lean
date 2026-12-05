module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Araghi Rostami, M. Parvizi, P.
   Niroomand, "Subgroup Theorems for the $\tilde{B_0}$-invariant of groups", arXiv:2303.05765,
   https://arxiv.org/abs/2303.05765. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.05765/README.md.
-/

public import Papers.arxiv_2303_05765.BurnsideLeviGroup
public import Papers.arxiv_2303_05765.Preliminaries

import Mathlib.GroupTheory.Transfer
import Mathlib.Tactic.Group

/-!
# Marginal Commutator Calculus, Turner-Smith's Power Identity, and Center-by-Center Transfer

This module develops the varietal commutator calculus and transfer theorem for the center-by-center
by $\mathcal{W}$ variety defined by `centerByCenterWord r w = [[w, x_r], x_{r+1}]` for an outer
commutator word `w` in variables `< r`, proved under standard Lean axioms for Z. Araghi Rostami,
M. Parvizi, and P. Niroomand, *Subgroup Theorems for the $\tilde{B_0}$-invariant of groups*
(`arXiv:2303.05765`):

1. **Marginal commutator calculus for `centerByCenterWord r w`**: For `u ∈ Group.verbalSubgroup E
   {w}` and `x ∈ marginalSubgroup E {centerByCenterWord r w}`, `commElem u x` lies in
   `Subgroup.center E`, coincides with `⁅u, x⁆`, vanishes when `u` is replaced by `commElem u a`,
   is multiplicative in both arguments (bundled on the right as `marginalCommHom`), and is
   invariant under right conjugation of `x` (`commElem u (conjElem x t) = commElem u x`).
2. **Subgroup `n`-th powers, coprime-order subgroups, and Turner-Smith's power identity**: We
   define `subgroupPow M n` and `subgroupCoprimeOrder M n` for arbitrary subgroups `M ≤ G`, relate
   them under homomorphisms out of commutative groups to `powSubgroup` and `coprimeOrderSubgroup`,
   and establish Turner-Smith's identity `⁅Group.verbalSubgroup B {w}, subgroupPow L n⁆ =
   subgroupPow ⁅Group.verbalSubgroup B {w}, L⁆ n` whenever `L ≤ marginalSubgroup B
   {centerByCenterWord r w}`.
3. **Center-by-center transfer theorem**: Using `MonoidHom.transfer` into the center of
   `B ⧸ Group.verbalSubgroup B {centerByCenterWord r w}`, we prove that for every finite-index
   subgroup `B ≤ E`, every `x ∈ marginalSubgroup E {centerByCenterWord r w} ⊓ Group.verbalSubgroup
   E {centerByCenterWord r w}`, and every tuple `y : ℕ → E` with `y i ∈ B` for `i < r`,
   `commElem (FreeGroup.evalWord w y) (x ^ B.index)` lies in
   `(Group.verbalSubgroup B {centerByCenterWord r w}).map B.subtype`, and hence
   `⁅(Group.verbalSubgroup B {w}).map B.subtype, subgroupPow L B.index⁆ ≤
   (Group.verbalSubgroup B {centerByCenterWord r w}).map B.subtype`.

## Main declarations

* `Papers.«arxiv-2303.05765».commElem_mem_center_of_mem_marginalSubgroup_centerByCenterWord`,
  `Papers.«arxiv-2303.05765».commElem_commElem_eq_one_of_mem_marginalSubgroup_centerByCenterWord`,
  `Papers.«arxiv-2303.05765».marginalCommHom`,
  `Papers.«arxiv-2303.05765».commElem_conjElem_right_of_mem_marginalSubgroup_centerByCenterWord`
* `Papers.«arxiv-2303.05765».subgroupPow`, `Papers.«arxiv-2303.05765».subgroupCoprimeOrder`,
  `Papers.«arxiv-2303.05765».map_powSubgroup_eq_subgroupPow_range`,
  `Papers.«arxiv-2303.05765».subgroupCoprimeOrder_le_subgroupPow_of_commGroup_hom`,
  `Papers.«arxiv-2303.05765».commutator_verbalSubgroup_subgroupPow_eq`,
  `Papers.«arxiv-2303.05765».commutator_map_verbalSubgroup_subgroupPow_eq`
* `Papers.«arxiv-2303.05765».commElem_evalWord_pow_index_mem_map_verbalSubgroup`,
  `Papers.«arxiv-2303.05765».commutator_map_verbalSubgroup_subgroupPow_index_le`,
  `Papers.«arxiv-2303.05765».commutator_verbalSubgroup_subgroupOf_subgroupPow_index_le`,
  `Papers.«arxiv-2303.05765».commutator_verbalSubgroup_subgroupPow_subgroupOf_index_le`

## Source correspondence

* `main.tex` lines 143–146 (`\label{l3.3}`) and lines 173–179.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2303_05765

/-! ### 1. Marginal Commutator Calculus for `centerByCenterWord r w` -/

section MarginalCommutatorCalculus

private theorem conjElem_eq_self_of_mem_center {G : Type*} [Group G] {c : G}
    (hc : c ∈ Subgroup.center G) (y : G) : conjElem c y = c := by
  rw [conjElem_def, mul_assoc, (Subgroup.mem_center_iff.mp hc y).symm, inv_mul_cancel_left]

private theorem conjElem_eq_one_iff {G : Type*} [Group G] {x : G} (y : G) :
    conjElem x y = 1 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  calc
    x = conjElem (conjElem x y) y⁻¹ := by simp
    _ = 1 := by simp [h]

private theorem commElem_evalWord_mem_center_of_mem_marginalSubgroup_centerByCenterWord
    {E : Type*} [Group E] {r : ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w) (g : ℕ → E)
    {x : E} (hx : x ∈ marginalSubgroup E {centerByCenterWord r w}) :
    commElem (FreeGroup.evalWord w g) x ∈ Subgroup.center E := by
  rw [Subgroup.mem_center_iff]
  intro z
  let g₀ : ℕ → E := Function.update (Function.update g r 1) (r + 1) z
  have hmarg := (mem_marginalSubgroup_iff.mp hx) (centerByCenterWord r w) (Set.mem_singleton _)
    r g₀
  have hgr : g₀ r = 1 := by simp [g₀]
  have hgr1 : g₀ (r + 1) = z := by simp [g₀]
  have hupd_r1 : Function.update g₀ r (g₀ r * x) (r + 1) = z := by
    rw [Function.update_of_ne (by omega : r + 1 ≠ r), hgr1]
  have hw₀ : FreeGroup.evalWord w g₀ = FreeGroup.evalWord w g :=
    hw.evalWord_congr_lt fun i hi ↦ by
      simp [g₀, show i ≠ r + 1 by omega, show i ≠ r by omega]
  have hw₁ : FreeGroup.evalWord w (Function.update g₀ r (g₀ r * x)) = FreeGroup.evalWord w g :=
    hw.evalWord_congr_lt fun i hi ↦ by
      simp [g₀, show i ≠ r + 1 by omega, show i ≠ r by omega]
  rw [evalWord_centerByCenterWord, evalWord_centerByCenterWord, hw₁, hw₀, hupd_r1,
    Function.update_self, hgr, one_mul, hgr1, commElem_one_right, commElem_one_left] at hmarg
  exact (commElem_eq_one_iff_mul_comm.mp hmarg).symm

private theorem commElem_commElem_evalWord_eq_one_of_mem_marginalSubgroup_centerByCenterWord
    {E : Type*} [Group E] {r : ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w) (g : ℕ → E)
    (a : E) {x : E} (hx : x ∈ marginalSubgroup E {centerByCenterWord r w}) :
    commElem (commElem (FreeGroup.evalWord w g) a) x = 1 := by
  let g₁ : ℕ → E := Function.update (Function.update g r a) (r + 1) 1
  have hmarg := (mem_marginalSubgroup_iff.mp hx) (centerByCenterWord r w) (Set.mem_singleton _)
    (r + 1) g₁
  have hgr : g₁ r = a := by simp [g₁]
  have hgr1 : g₁ (r + 1) = 1 := by simp [g₁]
  have hupd_r : Function.update g₁ (r + 1) (g₁ (r + 1) * x) r = a := by
    rw [Function.update_of_ne (by omega : r ≠ r + 1), hgr]
  have hw₀ : FreeGroup.evalWord w g₁ = FreeGroup.evalWord w g :=
    hw.evalWord_congr_lt fun i hi ↦ by
      simp [g₁, show i ≠ r + 1 by omega, show i ≠ r by omega]
  have hw₁ : FreeGroup.evalWord w (Function.update g₁ (r + 1) (g₁ (r + 1) * x)) =
      FreeGroup.evalWord w g :=
    hw.evalWord_congr_lt fun i hi ↦ by
      simp [g₁, show i ≠ r + 1 by omega, show i ≠ r by omega]
  rw [evalWord_centerByCenterWord, evalWord_centerByCenterWord, hw₁, hw₀, hupd_r,
    Function.update_self, hgr1, one_mul, hgr, commElem_one_right] at hmarg
  exact hmarg

/-- For an outer commutator word `w` in `< r`, every `u ∈ Group.verbalSubgroup E {w}` and
`x ∈ marginalSubgroup E {centerByCenterWord r w}` satisfy `commElem u x ∈ Subgroup.center E`. -/
theorem commElem_mem_center_of_mem_marginalSubgroup_centerByCenterWord {E : Type*} [Group E]
    {r : ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w) {u : E}
    (hu : u ∈ Group.verbalSubgroup E {w}) {x : E}
    (hx : x ∈ marginalSubgroup E {centerByCenterWord r w}) :
    commElem u x ∈ Subgroup.center E := by
  rw [Group.verbalSubgroup_singleton_eq_closure_wordValues] at hu
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨g, rfl⟩
    exact commElem_evalWord_mem_center_of_mem_marginalSubgroup_centerByCenterWord hw g hx
  · simp
  · intro u₁ u₂ _ _ ih₁ ih₂
    rw [commElem_mul_left, conjElem_eq_self_of_mem_center ih₁ u₂]
    exact (Subgroup.center E).mul_mem ih₁ ih₂
  · intro u₀ _ ih
    have hmul : conjElem (commElem u₀⁻¹ x) u₀ * commElem u₀ x = 1 := by
      rw [← commElem_mul_left, inv_mul_cancel, commElem_one_left]
    have hconj : conjElem (commElem u₀⁻¹ x) u₀ = (commElem u₀ x)⁻¹ :=
      eq_inv_of_mul_eq_one_left hmul
    have hinv_eq : commElem u₀⁻¹ x = (commElem u₀ x)⁻¹ := by
      calc
        commElem u₀⁻¹ x = conjElem (conjElem (commElem u₀⁻¹ x) u₀) u₀⁻¹ := by simp
        _ = conjElem (commElem u₀ x)⁻¹ u₀⁻¹ := by rw [hconj]
        _ = (commElem u₀ x)⁻¹ := conjElem_eq_self_of_mem_center ((Subgroup.center E).inv_mem ih) _
    exact hinv_eq ▸ (Subgroup.center E).inv_mem ih

/-- Left multiplicativity of `commElem` on `Group.verbalSubgroup E {w}` against
`marginalSubgroup E {centerByCenterWord r w}`. -/
theorem commElem_mul_left_of_mem_marginalSubgroup_centerByCenterWord {E : Type*} [Group E] {r : ℕ}
    {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w) {u₁ u₂ : E}
    (hu₁ : u₁ ∈ Group.verbalSubgroup E {w}) {x : E}
    (hx : x ∈ marginalSubgroup E {centerByCenterWord r w}) :
    commElem (u₁ * u₂) x = commElem u₁ x * commElem u₂ x := by
  rw [commElem_mul_left,
    conjElem_eq_self_of_mem_center
      (commElem_mem_center_of_mem_marginalSubgroup_centerByCenterWord hw hu₁ hx) u₂]

/-- Left inversion law for `commElem` on `Group.verbalSubgroup E {w}` against
`marginalSubgroup E {centerByCenterWord r w}`. -/
theorem commElem_inv_left_of_mem_marginalSubgroup_centerByCenterWord {E : Type*} [Group E] {r : ℕ}
    {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w) {u : E} (hu : u ∈ Group.verbalSubgroup E {w})
    {x : E} (hx : x ∈ marginalSubgroup E {centerByCenterWord r w}) :
    commElem u⁻¹ x = (commElem u x)⁻¹ := by
  apply mul_right_cancel (b := commElem u x)
  rw [← commElem_mul_left_of_mem_marginalSubgroup_centerByCenterWord hw
    ((Group.verbalSubgroup E {w}).inv_mem hu) hx, inv_mul_cancel, commElem_one_left,
    inv_mul_cancel]

/-- For `u ∈ Group.verbalSubgroup E {w}`, arbitrary `a : E`, and
`x ∈ marginalSubgroup E {centerByCenterWord r w}`, `commElem (commElem u a) x = 1`. -/
theorem commElem_commElem_eq_one_of_mem_marginalSubgroup_centerByCenterWord {E : Type*} [Group E]
    {r : ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w) {u : E}
    (hu : u ∈ Group.verbalSubgroup E {w}) (a : E) {x : E}
    (hx : x ∈ marginalSubgroup E {centerByCenterWord r w}) :
    commElem (commElem u a) x = 1 := by
  rw [Group.verbalSubgroup_singleton_eq_closure_wordValues] at hu
  revert a x
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨g, rfl⟩ a x hx
    exact commElem_commElem_evalWord_eq_one_of_mem_marginalSubgroup_centerByCenterWord hw g a hx
  · intro a x _
    simp
  · intro u₁ u₂ _ _ ih₁ ih₂ a x hx
    rw [commElem_mul_left u₁ u₂ a, commElem_mul_left, ih₂ a hx, mul_one]
    have h1 : commElem (commElem u₁ a) (conjElem x u₂⁻¹) = 1 :=
      ih₁ a (conjElem_mem_of_normal hx u₂⁻¹)
    have h2 : commElem (conjElem (commElem u₁ a) u₂) x = 1 := by
      calc
        commElem (conjElem (commElem u₁ a) u₂) x =
            commElem (conjElem (commElem u₁ a) u₂) (conjElem (conjElem x u₂⁻¹) u₂) := by simp
        _ = conjElem (commElem (commElem u₁ a) (conjElem x u₂⁻¹)) u₂ :=
            (conjElem_commElem _ _ _).symm
        _ = 1 := by rw [h1, conjElem_one_left]
    rw [h2, conjElem_one_left]
  · intro u₀ _ ih a x hx
    have h1 : commElem (commElem u₀ a) (conjElem x u₀) = 1 :=
      ih a (conjElem_mem_of_normal hx u₀)
    have h2 : commElem (commElem u₀ a)⁻¹ (conjElem x u₀) = 1 :=
      commElem_eq_one_iff_commute.mpr (commElem_eq_one_iff_commute.mp h1).inv_left
    rw [inv_commElem_eq_conjElem, ← conjElem_commElem] at h2
    exact (conjElem_eq_one_iff u₀).mp h2

/-- Right multiplicativity of `commElem` on `marginalSubgroup E {centerByCenterWord r w}` against
`u ∈ Group.verbalSubgroup E {w}`. -/
theorem commElem_mul_right_of_mem_marginalSubgroup_centerByCenterWord {E : Type*} [Group E] {r : ℕ}
    {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w) {u : E} (hu : u ∈ Group.verbalSubgroup E {w})
    {x₁ x₂ : E} (hx₁ : x₁ ∈ marginalSubgroup E {centerByCenterWord r w}) :
    commElem u (x₁ * x₂) = commElem u x₁ * commElem u x₂ := by
  have hc₁ := commElem_mem_center_of_mem_marginalSubgroup_centerByCenterWord hw hu hx₁
  rw [commElem_mul_right, conjElem_eq_self_of_mem_center hc₁ x₂,
    Subgroup.mem_center_iff.mp hc₁ (commElem u x₂)]

/-- Bundled homomorphism `marginalSubgroup E {centerByCenterWord r w} →* Subgroup.center E` given
by `x ↦ commElem u x` for a fixed `u ∈ Group.verbalSubgroup E {w}`. -/
def marginalCommHom {E : Type*} [Group E] {r : ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w)
    {u : E} (hu : u ∈ Group.verbalSubgroup E {w}) :
    marginalSubgroup E {centerByCenterWord r w} →* Subgroup.center E where
  toFun x := ⟨commElem u x.1,
    commElem_mem_center_of_mem_marginalSubgroup_centerByCenterWord hw hu x.2⟩
  map_one' := Subtype.ext (commElem_one_right u)
  map_mul' x₁ x₂ := Subtype.ext
    (commElem_mul_right_of_mem_marginalSubgroup_centerByCenterWord (x₂ := x₂.1) hw hu x₁.2)

/-- Definitional characterization of `marginalCommHom`. -/
theorem marginalCommHom_def {E : Type*} [Group E] {r : ℕ} {w : FreeGroup ℕ}
    (hw : IsOuterCommWordIn r w) {u : E} (hu : u ∈ Group.verbalSubgroup E {w})
    (x : marginalSubgroup E {centerByCenterWord r w}) :
    marginalCommHom hw hu x =
      ⟨commElem u x.1,
        commElem_mem_center_of_mem_marginalSubgroup_centerByCenterWord hw hu x.2⟩ := by
  rfl

/-- Coercion to `E` of `marginalCommHom hw hu x` equals `commElem u x.1`. -/
@[simp, grind =]
theorem coe_marginalCommHom_apply {E : Type*} [Group E] {r : ℕ} {w : FreeGroup ℕ}
    (hw : IsOuterCommWordIn r w) {u : E} (hu : u ∈ Group.verbalSubgroup E {w})
    (x : marginalSubgroup E {centerByCenterWord r w}) :
    (marginalCommHom hw hu x : E) = commElem u x.1 := by
  rfl

/-- Right power law `commElem u (x ^ m) = (commElem u x) ^ m` for `u ∈ Group.verbalSubgroup E {w}`
and `x ∈ marginalSubgroup E {centerByCenterWord r w}`. -/
theorem commElem_pow_right_of_mem_marginalSubgroup_centerByCenterWord {E : Type*} [Group E] {r : ℕ}
    {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w) {u : E} (hu : u ∈ Group.verbalSubgroup E {w})
    {x : E} (hx : x ∈ marginalSubgroup E {centerByCenterWord r w}) (m : ℕ) :
    commElem u (x ^ m) = (commElem u x) ^ m := by
  simpa using congr_arg Subtype.val ((marginalCommHom hw hu).map_pow ⟨x, hx⟩ m)

/-- Right inversion law `commElem u x⁻¹ = (commElem u x)⁻¹` for `u ∈ Group.verbalSubgroup E {w}`
and `x ∈ marginalSubgroup E {centerByCenterWord r w}`. -/
theorem commElem_inv_right_of_mem_marginalSubgroup_centerByCenterWord {E : Type*} [Group E] {r : ℕ}
    {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w) {u : E} (hu : u ∈ Group.verbalSubgroup E {w})
    {x : E} (hx : x ∈ marginalSubgroup E {centerByCenterWord r w}) :
    commElem u x⁻¹ = (commElem u x)⁻¹ := by
  apply mul_right_cancel (b := commElem u x)
  rw [← commElem_mul_right_of_mem_marginalSubgroup_centerByCenterWord hw hu
    ((marginalSubgroup E {centerByCenterWord r w}).inv_mem hx), inv_mul_cancel, commElem_one_right,
    inv_mul_cancel]

/-- For `u ∈ Group.verbalSubgroup E {w}` and `x ∈ marginalSubgroup E {centerByCenterWord r w}`,
the commutator `⁅u, x⁆` coincides with `commElem u x`. -/
theorem commutatorElement_eq_commElem_of_mem_marginalSubgroup_centerByCenterWord {E : Type*}
    [Group E] {r : ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w) {u : E}
    (hu : u ∈ Group.verbalSubgroup E {w}) {x : E}
    (hx : x ∈ marginalSubgroup E {centerByCenterWord r w}) :
    ⁅u, x⁆ = commElem u x := by
  rw [commutatorElement_eq_commElem_inv,
    commElem_inv_left_of_mem_marginalSubgroup_centerByCenterWord hw hu
      ((marginalSubgroup E {centerByCenterWord r w}).inv_mem hx),
    commElem_inv_right_of_mem_marginalSubgroup_centerByCenterWord hw hu hx, inv_inv]

/-- For `u ∈ Group.verbalSubgroup E {w}` and `x ∈ marginalSubgroup E {centerByCenterWord r w}`,
`⁅u, x⁆` lies in `Subgroup.center E`. -/
theorem commutatorElement_mem_center_of_mem_marginalSubgroup_centerByCenterWord {E : Type*}
    [Group E] {r : ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w) {u : E}
    (hu : u ∈ Group.verbalSubgroup E {w}) {x : E}
    (hx : x ∈ marginalSubgroup E {centerByCenterWord r w}) :
    ⁅u, x⁆ ∈ Subgroup.center E := by
  rw [commutatorElement_eq_commElem_of_mem_marginalSubgroup_centerByCenterWord hw hu hx]
  exact commElem_mem_center_of_mem_marginalSubgroup_centerByCenterWord hw hu hx

/-- The subgroup commutator `⁅Group.verbalSubgroup E {w}, marginalSubgroup E {centerByCenterWord r
w}⁆` is contained in `Subgroup.center E`. -/
theorem commutator_verbalSubgroup_marginalSubgroup_centerByCenterWord_le_center {E : Type*}
    [Group E] {r : ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w) :
    ⁅Group.verbalSubgroup E {w}, marginalSubgroup E {centerByCenterWord r w}⁆ ≤
      Subgroup.center E :=
  Subgroup.commutator_le.mpr fun _ hu _ hx ↦
    commutatorElement_mem_center_of_mem_marginalSubgroup_centerByCenterWord hw hu hx

/-- Right conjugation invariance `commElem u (conjElem x t) = commElem u x` for
`u ∈ Group.verbalSubgroup E {w}`, `x ∈ marginalSubgroup E {centerByCenterWord r w}`, and `t : E`. -/
theorem commElem_conjElem_right_of_mem_marginalSubgroup_centerByCenterWord {E : Type*} [Group E]
    {r : ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w) {u : E}
    (hu : u ∈ Group.verbalSubgroup E {w}) {x : E}
    (hx : x ∈ marginalSubgroup E {centerByCenterWord r w}) (t : E) :
    commElem u (conjElem x t) = commElem u x := by
  have hut : conjElem u t⁻¹ ∈ Group.verbalSubgroup E {w} := conjElem_mem_of_normal hu t⁻¹
  have hcent : commElem (conjElem u t⁻¹) x ∈ Subgroup.center E :=
    commElem_mem_center_of_mem_marginalSubgroup_centerByCenterWord hw hut hx
  have hdecomp : conjElem u t⁻¹ = u * commElem u t⁻¹ := by
    simp only [conjElem_def, commElem_def]
    group
  calc
    commElem u (conjElem x t) = commElem (conjElem (conjElem u t⁻¹) t) (conjElem x t) := by simp
    _ = conjElem (commElem (conjElem u t⁻¹) x) t := (conjElem_commElem _ _ _).symm
    _ = commElem (conjElem u t⁻¹) x := conjElem_eq_self_of_mem_center hcent t
    _ = commElem (u * commElem u t⁻¹) x := by rw [hdecomp]
    _ = conjElem (commElem u x) (commElem u t⁻¹) * commElem (commElem u t⁻¹) x :=
        commElem_mul_left _ _ _
    _ = commElem u x := by
        rw [commElem_commElem_eq_one_of_mem_marginalSubgroup_centerByCenterWord hw hu t⁻¹ hx,
          mul_one, conjElem_eq_self_of_mem_center
            (commElem_mem_center_of_mem_marginalSubgroup_centerByCenterWord hw hu hx)]

end MarginalCommutatorCalculus

/-! ### 2. Subgroup `n`-th Powers, Coprime-Order Subgroups, and Turner-Smith's Power Identity -/

section SubgroupPowersAndTurnerSmith

/-- The subgroup `M^n` of `G` generated by all `n`-th powers `x ^ n` with `x ∈ M`. -/
def subgroupPow {G : Type*} [Group G] (M : Subgroup G) (n : ℕ) : Subgroup G :=
  Subgroup.closure ((· ^ n) '' (M : Set G))

/-- Definitional unfolding of `subgroupPow`. -/
theorem subgroupPow_def {G : Type*} [Group G] (M : Subgroup G) (n : ℕ) :
    subgroupPow M n = Subgroup.closure ((· ^ n) '' (M : Set G)) := by
  rfl

/-- For every `x ∈ M`, `x ^ n` belongs to `subgroupPow M n`. -/
theorem pow_mem_subgroupPow {G : Type*} [Group G] {M : Subgroup G} {x : G} (hx : x ∈ M) (n : ℕ) :
    x ^ n ∈ subgroupPow M n :=
  Subgroup.subset_closure ⟨x, hx, rfl⟩

/-- The `n`-th power subgroup `subgroupPow M n` is contained in `M`. -/
theorem subgroupPow_le {G : Type*} [Group G] (M : Subgroup G) (n : ℕ) : subgroupPow M n ≤ M := by
  rw [subgroupPow_def, Subgroup.closure_le]
  rintro _ ⟨x, hx, rfl⟩
  exact M.pow_mem hx n

/-- `subgroupPow` is monotone in the subgroup argument. -/
theorem subgroupPow_mono {G : Type*} [Group G] {M₁ M₂ : Subgroup G} (h : M₁ ≤ M₂) (n : ℕ) :
    subgroupPow M₁ n ≤ subgroupPow M₂ n :=
  Subgroup.closure_mono (Set.image_mono h)

/-- If `M` is normal in `G`, then `subgroupPow M n` is normal in `G`. -/
instance instNormalSubgroupPow {G : Type*} [Group G] (M : Subgroup G) [hM : M.Normal] (n : ℕ) :
    (subgroupPow M n).Normal := by
  have heq : subgroupPow M n = Subgroup.normalClosure ((· ^ n) '' (M : Set G)) := by
    rw [Subgroup.normalClosure, subgroupPow_def]
    congr 1
    refine Set.Subset.antisymm Group.subset_conjugatesOfSet fun y hy ↦ ?_
    rcases Group.mem_conjugatesOfSet_iff.mp hy with ⟨_, ⟨x, hx, rfl⟩, hconj⟩
    rcases isConj_iff.mp hconj with ⟨c, rfl⟩
    exact ⟨c * x * c⁻¹, hM.conj_mem x hx c, (map_pow (MulAut.conj c) x n).symm⟩
  rw [heq]
  infer_instance

/-- Group homomorphisms commute with `subgroupPow`. -/
theorem map_subgroupPow {G₁ G₂ : Type*} [Group G₁] [Group G₂] (φ : G₁ →* G₂) (M : Subgroup G₁)
    (n : ℕ) : (subgroupPow M n).map φ = subgroupPow (M.map φ) n := by
  rw [subgroupPow_def, subgroupPow_def, MonoidHom.map_closure]
  congr 1
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, Subgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨φ x, ⟨x, hx, rfl⟩, (map_pow φ x n).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x ^ n, ⟨x, hx, rfl⟩, map_pow φ x n⟩

/-- When `L ≤ B`, `subgroupPow (L.subgroupOf B) n` coincides with `(subgroupPow L n).subgroupOf B`.
-/
theorem subgroupPow_subgroupOf_eq_of_le {G : Type*} [Group G] {L B : Subgroup G} (hLB : L ≤ B)
    (n : ℕ) : subgroupPow (L.subgroupOf B) n = (subgroupPow L n).subgroupOf B := by
  apply Subgroup.map_injective B.subtype_injective
  rw [map_subgroupPow, Subgroup.map_subgroupOf_eq_of_le hLB,
    Subgroup.map_subgroupOf_eq_of_le ((subgroupPow_le L n).trans hLB)]

/-- In a commutative group `A`, `powSubgroup A n` equals `subgroupPow (⊤ : Subgroup A) n`. -/
theorem powSubgroup_eq_subgroupPow_top (A : Type*) [CommGroup A] (n : ℕ) :
    powSubgroup A n = subgroupPow (⊤ : Subgroup A) n := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, rfl⟩
    exact pow_mem_subgroupPow (Subgroup.mem_top a) n
  · rw [subgroupPow_def, Subgroup.closure_le]
    rintro _ ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩

/-- Mapping `powSubgroup A n` along `φ : A →* G` yields `subgroupPow φ.range n`. -/
theorem map_powSubgroup_eq_subgroupPow_range {A G : Type*} [CommGroup A] [Group G] (φ : A →* G)
    (n : ℕ) : (powSubgroup A n).map φ = subgroupPow φ.range n := by
  rw [powSubgroup_eq_subgroupPow_top, map_subgroupPow, MonoidHom.range_eq_map]

/-- The exponent of any subgroup `K ≤ G` divides `n * Monoid.exponent (subgroupPow K n)`. -/
theorem exponent_dvd_mul_exponent_subgroupPow {G : Type*} [Group G] (K : Subgroup G) (n : ℕ) :
    Monoid.exponent K ∣ n * Monoid.exponent (subgroupPow K n) := by
  refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ Subtype.ext ?_
  let y : subgroupPow K n := ⟨x.1 ^ n, pow_mem_subgroupPow x.2 n⟩
  have hy : y ^ Monoid.exponent (subgroupPow K n) = 1 := Monoid.pow_exponent_eq_one y
  simpa [y, ← pow_mul] using congr_arg Subtype.val hy

/-- The subgroup of `G` generated by all elements of `M : Subgroup G` whose order is coprime to `n`.
-/
def subgroupCoprimeOrder {G : Type*} [Group G] (M : Subgroup G) (n : ℕ) : Subgroup G :=
  Subgroup.closure {x : G | x ∈ M ∧ (orderOf x).Coprime n}

/-- Definitional unfolding of `subgroupCoprimeOrder`. -/
theorem subgroupCoprimeOrder_def {G : Type*} [Group G] (M : Subgroup G) (n : ℕ) :
    subgroupCoprimeOrder M n = Subgroup.closure {x : G | x ∈ M ∧ (orderOf x).Coprime n} := by
  rfl

/-- Every element `x ∈ M` with `(orderOf x).Coprime n` belongs to `subgroupCoprimeOrder M n`. -/
theorem mem_subgroupCoprimeOrder_of_coprime {G : Type*} [Group G] {M : Subgroup G} {x : G}
    (hx : x ∈ M) {n : ℕ} (hcop : (orderOf x).Coprime n) : x ∈ subgroupCoprimeOrder M n :=
  Subgroup.subset_closure ⟨hx, hcop⟩

/-- `subgroupCoprimeOrder M n` is contained in `M`. -/
theorem subgroupCoprimeOrder_le {G : Type*} [Group G] (M : Subgroup G) (n : ℕ) :
    subgroupCoprimeOrder M n ≤ M := by
  rw [subgroupCoprimeOrder_def, Subgroup.closure_le]
  exact fun _ hx ↦ hx.1

/-- `subgroupCoprimeOrder` is monotone in the subgroup argument. -/
theorem subgroupCoprimeOrder_mono {G : Type*} [Group G] {M₁ M₂ : Subgroup G} (h : M₁ ≤ M₂)
    (n : ℕ) : subgroupCoprimeOrder M₁ n ≤ subgroupCoprimeOrder M₂ n :=
  Subgroup.closure_mono fun _ hx ↦ ⟨h hx.1, hx.2⟩

/-- Injective group homomorphisms commute with `subgroupCoprimeOrder`. -/
theorem map_subgroupCoprimeOrder_of_injective {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) (hφ : Function.Injective φ) (M : Subgroup G₁) (n : ℕ) :
    (subgroupCoprimeOrder M n).map φ = subgroupCoprimeOrder (M.map φ) n := by
  rw [subgroupCoprimeOrder_def, subgroupCoprimeOrder_def, MonoidHom.map_closure]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subgroup.mem_map]
  constructor
  · rintro ⟨x, ⟨hx, hcop⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, by rwa [orderOf_injective φ hφ x]⟩
  · rintro ⟨⟨x, hx, rfl⟩, hcop⟩
    exact ⟨x, ⟨hx, by rwa [orderOf_injective φ hφ x] at hcop⟩, rfl⟩

/-- In a commutative group `A`, `coprimeOrderSubgroup A n` equals
`subgroupCoprimeOrder (⊤ : Subgroup A) n`. -/
theorem coprimeOrderSubgroup_eq_subgroupCoprimeOrder_top (A : Type*) [CommGroup A] (n : ℕ) :
    coprimeOrderSubgroup A n = subgroupCoprimeOrder (⊤ : Subgroup A) n := by
  refine le_antisymm ?_ ?_
  · intro a ha
    exact mem_subgroupCoprimeOrder_of_coprime (Subgroup.mem_top a) ha
  · rw [subgroupCoprimeOrder_def, Subgroup.closure_le]
    exact fun _ ha ↦ ha.2

/-- For an injective homomorphism `φ : A →* G` from a commutative group `A`, `(coprimeOrderSubgroup
A n).map φ` equals `subgroupCoprimeOrder φ.range n` and is contained in `subgroupPow φ.range n`. -/
theorem subgroupCoprimeOrder_le_subgroupPow_of_commGroup_hom {A G : Type*} [CommGroup A] [Group G]
    (φ : A →* G) (hφ : Function.Injective φ) (n : ℕ) :
    (coprimeOrderSubgroup A n).map φ = subgroupCoprimeOrder φ.range n ∧
      subgroupCoprimeOrder φ.range n ≤ subgroupPow φ.range n := by
  have hmap : (coprimeOrderSubgroup A n).map φ = subgroupCoprimeOrder φ.range n := by
    rw [coprimeOrderSubgroup_eq_subgroupCoprimeOrder_top,
      map_subgroupCoprimeOrder_of_injective φ hφ, MonoidHom.range_eq_map]
  refine ⟨hmap, ?_⟩
  rw [← hmap, ← map_powSubgroup_eq_subgroupPow_range]
  exact Subgroup.map_mono (coprimeOrderSubgroup_le_powSubgroup n)

private theorem commutator_closure_le_of_le_verbal_marginal {E : Type*} [Group E] {r : ℕ}
    {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w) {S T : Set E}
    (hS : S ⊆ (Group.verbalSubgroup E {w} : Set E))
    (hT : T ⊆ (marginalSubgroup E {centerByCenterWord r w} : Set E)) {K : Subgroup E}
    (hgen : ∀ u ∈ S, ∀ z ∈ T, commElem u z ∈ K) :
    ⁅Subgroup.closure S, Subgroup.closure T⁆ ≤ K := by
  have hS_step : ∀ {z : E}, z ∈ T → ∀ {u : E}, u ∈ Subgroup.closure S →
      u ∈ Group.verbalSubgroup E {w} ∧ commElem u z ∈ K := by
    intro z hz u hu
    have hzM := hT hz
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hu
    · intro u₀ hu₀
      exact ⟨hS hu₀, hgen u₀ hu₀ z hz⟩
    · exact ⟨(Group.verbalSubgroup E {w}).one_mem, by simp⟩
    · intro u₁ u₂ _ _ ih₁ ih₂
      refine ⟨(Group.verbalSubgroup E {w}).mul_mem ih₁.1 ih₂.1, ?_⟩
      rw [commElem_mul_left_of_mem_marginalSubgroup_centerByCenterWord hw ih₁.1 hzM]
      exact K.mul_mem ih₁.2 ih₂.2
    · intro u₀ _ ih
      refine ⟨(Group.verbalSubgroup E {w}).inv_mem ih.1, ?_⟩
      rw [commElem_inv_left_of_mem_marginalSubgroup_centerByCenterWord hw ih.1 hzM]
      exact K.inv_mem ih.2
  rw [Subgroup.commutator_le]
  intro u hu z hz
  have huW : u ∈ Group.verbalSubgroup E {w} := (Subgroup.closure_le _).mpr hS hu
  refine (Subgroup.closure_induction (p := fun z _ ↦
    z ∈ marginalSubgroup E {centerByCenterWord r w} ∧ ⁅u, z⁆ ∈ K) ?_ ?_ ?_ ?_ hz).2
  · intro z₀ hz₀
    refine ⟨hT hz₀, ?_⟩
    rw [commutatorElement_eq_commElem_of_mem_marginalSubgroup_centerByCenterWord hw huW (hT hz₀)]
    exact (hS_step hz₀ hu).2
  · exact ⟨(marginalSubgroup E {centerByCenterWord r w}).one_mem, by simp⟩
  · intro z₁ z₂ _ _ ih₁ ih₂
    have hz₁₂ := (marginalSubgroup E {centerByCenterWord r w}).mul_mem ih₁.1 ih₂.1
    refine ⟨hz₁₂, ?_⟩
    rw [commutatorElement_eq_commElem_of_mem_marginalSubgroup_centerByCenterWord hw huW hz₁₂,
      commElem_mul_right_of_mem_marginalSubgroup_centerByCenterWord hw huW ih₁.1,
      ← commutatorElement_eq_commElem_of_mem_marginalSubgroup_centerByCenterWord hw huW ih₁.1,
      ← commutatorElement_eq_commElem_of_mem_marginalSubgroup_centerByCenterWord hw huW ih₂.1]
    exact K.mul_mem ih₁.2 ih₂.2
  · intro z₀ _ ih
    have hz₀inv := (marginalSubgroup E {centerByCenterWord r w}).inv_mem ih.1
    refine ⟨hz₀inv, ?_⟩
    rw [commutatorElement_eq_commElem_of_mem_marginalSubgroup_centerByCenterWord hw huW hz₀inv,
      commElem_inv_right_of_mem_marginalSubgroup_centerByCenterWord hw huW ih.1,
      ← commutatorElement_eq_commElem_of_mem_marginalSubgroup_centerByCenterWord hw huW ih.1]
    exact K.inv_mem ih.2

/-- General Turner-Smith power identity for arbitrary subgroups `U ≤ Group.verbalSubgroup E {w}`
and `L ≤ marginalSubgroup E {centerByCenterWord r w}`:
`⁅U, subgroupPow L n⁆ = subgroupPow ⁅U, L⁆ n`. -/
theorem commutator_subgroupPow_eq_of_le_verbalSubgroup_of_le_marginalSubgroup {E : Type*}
    [Group E] {r : ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w) {U L : Subgroup E}
    (hU : U ≤ Group.verbalSubgroup E {w}) (hL : L ≤ marginalSubgroup E {centerByCenterWord r w})
    (n : ℕ) : ⁅U, subgroupPow L n⁆ = subgroupPow ⁅U, L⁆ n := by
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [← Subgroup.closure_eq U, subgroupPow_def L n]
    refine commutator_closure_le_of_le_verbal_marginal hw hU ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (marginalSubgroup E {centerByCenterWord r w}).pow_mem (hL hx) n
    · rintro u hu _ ⟨x, hx, rfl⟩
      rw [commElem_pow_right_of_mem_marginalSubgroup_centerByCenterWord hw (hU hu) (hL hx) n,
        ← commutatorElement_eq_commElem_of_mem_marginalSubgroup_centerByCenterWord hw (hU hu)
          (hL hx)]
      exact pow_mem_subgroupPow (Subgroup.commutator_mem_commutator hu hx) n
  · rw [subgroupPow_def, Subgroup.closure_le]
    rintro _ ⟨z, hz, rfl⟩
    rw [Subgroup.commutator_def] at hz
    refine (Subgroup.closure_induction (p := fun z _ ↦
      z ∈ Subgroup.center E ∧ z ^ n ∈ ⁅U, subgroupPow L n⁆) ?_ ?_ ?_ ?_ hz).2
    · rintro _ ⟨u, hu, x, hx, rfl⟩
      refine ⟨commutatorElement_mem_center_of_mem_marginalSubgroup_centerByCenterWord hw
        (hU hu) (hL hx), ?_⟩
      have hxn : x ^ n ∈ marginalSubgroup E {centerByCenterWord r w} :=
        (marginalSubgroup E {centerByCenterWord r w}).pow_mem (hL hx) n
      rw [commutatorElement_eq_commElem_of_mem_marginalSubgroup_centerByCenterWord hw (hU hu)
          (hL hx),
        ← commElem_pow_right_of_mem_marginalSubgroup_centerByCenterWord hw (hU hu) (hL hx) n,
        ← commutatorElement_eq_commElem_of_mem_marginalSubgroup_centerByCenterWord hw (hU hu) hxn]
      exact Subgroup.commutator_mem_commutator hu (pow_mem_subgroupPow hx n)
    · exact ⟨(Subgroup.center E).one_mem, by simp⟩
    · intro z₁ z₂ _ _ ih₁ ih₂
      refine ⟨(Subgroup.center E).mul_mem ih₁.1 ih₂.1, ?_⟩
      have hcomm : Commute z₁ z₂ := (Subgroup.mem_center_iff.mp ih₁.1 z₂).symm
      rw [hcomm.mul_pow]
      exact ⁅U, subgroupPow L n⁆.mul_mem ih₁.2 ih₂.2
    · intro z₀ _ ih
      refine ⟨(Subgroup.center E).inv_mem ih.1, ?_⟩
      rw [inv_pow]
      exact ⁅U, subgroupPow L n⁆.inv_mem ih.2

/-- **Turner-Smith Power Identity**: for an outer commutator word `w` in `< r` and a subgroup
`L ≤ marginalSubgroup B {centerByCenterWord r w}`,
`⁅Group.verbalSubgroup B {w}, subgroupPow L n⁆ = subgroupPow ⁅Group.verbalSubgroup B {w}, L⁆ n`. -/
theorem commutator_verbalSubgroup_subgroupPow_eq {B : Type*} [Group B] {r : ℕ} {w : FreeGroup ℕ}
    (hw : IsOuterCommWordIn r w) {L : Subgroup B}
    (hL : L ≤ marginalSubgroup B {centerByCenterWord r w}) (n : ℕ) :
    ⁅Group.verbalSubgroup B {w}, subgroupPow L n⁆ =
      subgroupPow ⁅Group.verbalSubgroup B {w}, L⁆ n :=
  commutator_subgroupPow_eq_of_le_verbalSubgroup_of_le_marginalSubgroup hw le_rfl hL n

/-- Overgroup form of Turner-Smith's power identity for `B L : Subgroup GStar` with
`L ≤ marginalSubgroup GStar {centerByCenterWord r w}`:
`⁅(Group.verbalSubgroup B {w}).map B.subtype, subgroupPow L n⁆ =
subgroupPow ⁅(Group.verbalSubgroup B {w}).map B.subtype, L⁆ n`. -/
theorem commutator_map_verbalSubgroup_subgroupPow_eq {GStar : Type*} [Group GStar] {r : ℕ}
    {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w) (B : Subgroup GStar) {L : Subgroup GStar}
    (hL : L ≤ marginalSubgroup GStar {centerByCenterWord r w}) (n : ℕ) :
    ⁅(Group.verbalSubgroup B {w}).map B.subtype, subgroupPow L n⁆ =
      subgroupPow ⁅(Group.verbalSubgroup B {w}).map B.subtype, L⁆ n :=
  commutator_subgroupPow_eq_of_le_verbalSubgroup_of_le_marginalSubgroup hw
    (Group.map_verbalSubgroup_le B.subtype {w}) hL n

end SubgroupPowersAndTurnerSmith

/-! ### 3. Center-by-Center Transfer Theorem -/

section CenterByCenterTransfer

open scoped IsMulCommutative

/-- Let `B` be a finite-index subgroup of `E` and `w` an outer commutator word supported in `< r`.
If `x ∈ marginalSubgroup E {centerByCenterWord r w} ⊓ Group.verbalSubgroup E {centerByCenterWord r
w}` and `y : ℕ → E` satisfies `∀ i < r, y i ∈ B`, then `commElem (FreeGroup.evalWord w y)
(x ^ B.index)` lies in `(Group.verbalSubgroup B {centerByCenterWord r w}).map B.subtype`. -/
theorem commElem_evalWord_pow_index_mem_map_verbalSubgroup {E : Type*} [Group E] (B : Subgroup E)
    [B.FiniteIndex] {r : ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w) {x : E}
    (hx : x ∈ marginalSubgroup E {centerByCenterWord r w} ⊓
      Group.verbalSubgroup E {centerByCenterWord r w})
    {y : ℕ → E} (hy : ∀ i < r, y i ∈ B) :
    commElem (FreeGroup.evalWord w y) (x ^ B.index) ∈
      (Group.verbalSubgroup B {centerByCenterWord r w}).map B.subtype := by
  classical
  let yB : ℕ → B := fun i ↦ if hi : i < r then ⟨y i, hy i hi⟩ else 1
  let uB : B := FreeGroup.evalWord w yB
  let u : E := FreeGroup.evalWord w y
  have huB : uB ∈ Group.verbalSubgroup B {w} :=
    Group.evalWord_mem_verbalSubgroup (Set.mem_singleton w) yB
  have hu : u ∈ Group.verbalSubgroup E {w} :=
    Group.evalWord_mem_verbalSubgroup (Set.mem_singleton w) y
  have huB_coe : B.subtype uB = u := by
    rw [FreeGroup.map_evalWord]
    exact hw.evalWord_congr_lt fun i hi ↦ by simp [yB, hi]
  let VB : Subgroup B := Group.verbalSubgroup B {centerByCenterWord r w}
  let πB : B →* B ⧸ VB := QuotientGroup.mk' VB
  let ZB : Subgroup (B ⧸ VB) := Subgroup.center (B ⧸ VB)
  have hVB_eq : VB = ⁅⁅Group.verbalSubgroup B {w}, (⊤ : Subgroup B)⁆, (⊤ : Subgroup B)⁆ :=
    hw.verbalSubgroup_centerByCenterWord B
  have hπB_center : ∀ b : B, πB (commElem uB b) ∈ ZB := by
    intro b
    rw [Subgroup.mem_center_iff]
    intro q
    obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective VB q
    have hmem : commElem (commElem uB b) d ∈ VB := by
      rw [hVB_eq]
      exact commElem_mem_commutator (commElem_mem_commutator huB (Subgroup.mem_top b))
        (Subgroup.mem_top d)
    have h1 : πB (commElem (commElem uB b) d) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
    rw [map_commElem πB (commElem uB b) d, commElem_eq_one_iff_mul_comm] at h1
    exact h1.symm
  let ϕ : B →* ZB :=
    { toFun := fun b ↦ ⟨πB (commElem uB b), hπB_center b⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun b₁ b₂ ↦ Subtype.ext <| by
        change πB (commElem uB (b₁ * b₂)) = πB (commElem uB b₁) * πB (commElem uB b₂)
        rw [commElem_mul_right, map_mul, map_conjElem,
          conjElem_eq_self_of_mem_center (hπB_center b₁) (πB b₂),
          Subgroup.mem_center_iff.mp (hπB_center b₁) (πB (commElem uB b₂))] }
  have htransfer_ker : Group.verbalSubgroup E {centerByCenterWord r w} ≤
      (MonoidHom.transfer ϕ).ker := by
    rw [hw.verbalSubgroup_centerByCenterWord E, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  have htransfer_x : MonoidHom.transfer ϕ x = 1 := htransfer_ker hx.2
  let _ : Fintype (E ⧸ B) := B.fintypeQuotientOfFiniteIndex
  let bFactor : Quotient (MulAction.orbitRel (Subgroup.zpowers x) (E ⧸ B)) → B := fun q ↦
    ⟨q.out.out⁻¹ * x ^ Function.minimalPeriod (x • ·) q.out * q.out.out,
      QuotientGroup.out_conj_pow_minimalPeriod_mem B x q.out⟩
  let qList := (Finset.univ : Finset
    (Quotient (MulAction.orbitRel (Subgroup.zpowers x) (E ⧸ B)))).toList
  let bProd : B := (qList.map bFactor).prod
  have hϕ_bProd : ϕ bProd = 1 := by
    rw [← htransfer_x, MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot ϕ x,
      ← Finset.prod_map_toList, ← Function.comp_def ϕ, List.prod_map_hom]
  have hcomm_mem_VB : commElem uB bProd ∈ VB :=
    (QuotientGroup.eq_one_iff _).mp (congr_arg Subtype.val hϕ_bProd)
  have hcoe_mem : B.subtype (commElem uB bProd) ∈ VB.map B.subtype :=
    Subgroup.mem_map_of_mem B.subtype hcomm_mem_VB
  let ME := marginalSubgroup E {centerByCenterWord r w}
  let mFactor : Quotient (MulAction.orbitRel (Subgroup.zpowers x) (E ⧸ B)) → ME := fun q ↦
    ⟨conjElem (x ^ Function.minimalPeriod (x • ·) q.out) q.out.out,
      conjElem_mem_of_normal (ME.pow_mem hx.1 _) _⟩
  let mProd : ME := (qList.map mFactor).prod
  have hbProd_coe : B.subtype bProd = ME.subtype mProd := by
    dsimp only [bProd, mProd]
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
    congr 2
    ext q
    simp [bFactor, mFactor, conjElem_def]
  let φM : ME →* Subgroup.center E := marginalCommHom hw hu
  have hφM_eq : φM mProd = φM (⟨x, hx.1⟩ ^ B.index) := by
    calc
      φM mProd = ((qList.map mFactor).map φM).prod := map_list_prod φM _
      _ = (qList.map (φM ∘ mFactor)).prod := by rw [List.map_map]
      _ = ∏ q : Quotient (MulAction.orbitRel (Subgroup.zpowers x) (E ⧸ B)), φM (mFactor q) :=
        Finset.prod_map_toList _ _
      _ = ∏ q : Quotient (MulAction.orbitRel (Subgroup.zpowers x) (E ⧸ B)),
            φM ⟨x, hx.1⟩ ^ Function.minimalPeriod (x • ·) q.out := by
        refine Finset.prod_congr rfl fun q _ ↦ Subtype.ext ?_
        rw [Subgroup.coe_pow, coe_marginalCommHom_apply, coe_marginalCommHom_apply]
        change commElem u (conjElem (x ^ Function.minimalPeriod (x • ·) q.out) q.out.out) =
          (commElem u x) ^ Function.minimalPeriod (x • ·) q.out
        rw [commElem_conjElem_right_of_mem_marginalSubgroup_centerByCenterWord hw hu
            (ME.pow_mem hx.1 _),
          commElem_pow_right_of_mem_marginalSubgroup_centerByCenterWord hw hu hx.1]
      _ = φM ⟨x, hx.1⟩ ^
            (∑ q : Quotient (MulAction.orbitRel (Subgroup.zpowers x) (E ⧸ B)),
              Function.minimalPeriod (x • ·) q.out) :=
        Finset.prod_pow_eq_pow_sum _ _ _
      _ = φM ⟨x, hx.1⟩ ^ B.index := by rw [← Subgroup.index_eq_sum_minimalPeriod B x]
      _ = φM (⟨x, hx.1⟩ ^ B.index) := (map_pow φM ⟨x, hx.1⟩ B.index).symm
  have hcomm_eq : B.subtype (commElem uB bProd) = commElem u (x ^ B.index) := by
    have hval : (marginalCommHom hw hu mProd : E) =
        (marginalCommHom hw hu (⟨x, hx.1⟩ ^ B.index) : E) :=
      congr_arg Subtype.val hφM_eq
    rw [coe_marginalCommHom_apply, coe_marginalCommHom_apply, Subgroup.coe_pow] at hval
    rw [map_commElem, huB_coe, hbProd_coe]
    exact hval
  rwa [hcomm_eq] at hcoe_mem

/-- Subgroup commutator form of the center-by-center transfer theorem: if `B` has finite index in
`E` and `L ≤ marginalSubgroup E {centerByCenterWord r w} ⊓ Group.verbalSubgroup E
{centerByCenterWord r w}`, then `⁅(Group.verbalSubgroup B {w}).map B.subtype, subgroupPow L
B.index⁆ ≤ (Group.verbalSubgroup B {centerByCenterWord r w}).map B.subtype`. -/
theorem commutator_map_verbalSubgroup_subgroupPow_index_le {E : Type*} [Group E] (B : Subgroup E)
    [B.FiniteIndex] {r : ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w) {L : Subgroup E}
    (hL : L ≤ marginalSubgroup E {centerByCenterWord r w} ⊓
      Group.verbalSubgroup E {centerByCenterWord r w}) :
    ⁅(Group.verbalSubgroup B {w}).map B.subtype, subgroupPow L B.index⁆ ≤
      (Group.verbalSubgroup B {centerByCenterWord r w}).map B.subtype := by
  rw [Group.verbalSubgroup_singleton_eq_closure_wordValues B w, MonoidHom.map_closure,
    subgroupPow_def L B.index]
  refine commutator_closure_le_of_le_verbal_marginal hw ?_ ?_ ?_
  · rintro _ ⟨uB, huB, rfl⟩
    exact Group.map_verbalSubgroup_le B.subtype {w}
      (Subgroup.mem_map_of_mem B.subtype
        (Group.verbalSubgroup_singleton_eq_closure_wordValues B w ▸ Subgroup.subset_closure huB))
  · rintro _ ⟨x, hx, rfl⟩
    exact (marginalSubgroup E {centerByCenterWord r w}).pow_mem (hL hx).1 B.index
  · rintro _ ⟨_, ⟨gB, rfl⟩, rfl⟩ _ ⟨x, hx, rfl⟩
    rw [FreeGroup.map_evalWord]
    exact commElem_evalWord_pow_index_mem_map_verbalSubgroup B hw (hL hx)
      fun i _ ↦ (gB i).2

/-- Internal `B`-form of the center-by-center transfer inclusion for `(subgroupPow L
B.index).subgroupOf B`. -/
theorem commutator_verbalSubgroup_subgroupOf_subgroupPow_index_le {E : Type*} [Group E]
    (B : Subgroup E) [B.FiniteIndex] {r : ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w)
    {L : Subgroup E}
    (hL : L ≤ marginalSubgroup E {centerByCenterWord r w} ⊓
      Group.verbalSubgroup E {centerByCenterWord r w}) :
    ⁅Group.verbalSubgroup B {w}, (subgroupPow L B.index).subgroupOf B⁆ ≤
      Group.verbalSubgroup B {centerByCenterWord r w} := by
  rw [← Subgroup.map_le_map_iff_of_injective B.subtype_injective, Subgroup.map_commutator]
  refine (Subgroup.commutator_mono le_rfl
    ((Subgroup.subgroupOf_map_subtype _ _).trans_le inf_le_left)).trans ?_
  exact commutator_map_verbalSubgroup_subgroupPow_index_le B hw hL

/-- Internal `B`-form of the center-by-center transfer inclusion for
`subgroupPow (L.subgroupOf B) B.index`. -/
theorem commutator_verbalSubgroup_subgroupPow_subgroupOf_index_le {E : Type*} [Group E]
    (B : Subgroup E) [B.FiniteIndex] {r : ℕ} {w : FreeGroup ℕ} (hw : IsOuterCommWordIn r w)
    {L : Subgroup E}
    (hL : L ≤ marginalSubgroup E {centerByCenterWord r w} ⊓
      Group.verbalSubgroup E {centerByCenterWord r w}) :
    ⁅Group.verbalSubgroup B {w}, subgroupPow (L.subgroupOf B) B.index⁆ ≤
      Group.verbalSubgroup B {centerByCenterWord r w} := by
  rw [← Subgroup.map_le_map_iff_of_injective B.subtype_injective, Subgroup.map_commutator,
    map_subgroupPow]
  refine (Subgroup.commutator_mono le_rfl
    (subgroupPow_mono ((Subgroup.subgroupOf_map_subtype L B).trans_le inf_le_left)
      B.index)).trans ?_
  exact commutator_map_verbalSubgroup_subgroupPow_index_le B hw hL

end CenterByCenterTransfer

end Papers.arxiv_2303_05765
