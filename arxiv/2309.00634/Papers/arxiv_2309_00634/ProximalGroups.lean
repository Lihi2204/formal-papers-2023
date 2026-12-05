module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melih İs, "Topological Group Construction
   In Proximity And Descriptive Proximity Spaces", arXiv:2309.00634,
   https://arxiv.org/abs/2309.00634. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2309.00634/README.md.
-/

public import PaperLib.Topology.Proximity.Group
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.ZMod.Basic

/-!
# Proximal Groups in Proximity Spaces

This module formalizes Section 3 (`\label{sec:2}`, *Proximal Groups*) of Melih İs,
*"Topological Group Construction In Proximity And Descriptive Proximity Spaces"*
(`arXiv:2309.00634`), building on `PaperLib.Topology.Proximity.Group` under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2309.00634».IsProximalGroup`,
  `Papers.«arxiv-2309.00634».IsAddProximalGroup`,
  `Papers.«arxiv-2309.00634».IsRectProximalGroup`,
  `Papers.«arxiv-2309.00634».IsRectAddProximalGroup`,
  `Papers.«arxiv-2309.00634».isRectProximalGroup_of_isProximalGroup`: Definition 3.1, contrasting
  Leader binary-product proximal groups (`CechProximity.IsProximalGroup`) with the Cartesian
  rectangle product-continuity condition (`IsRectProximalGroup`).
- `Papers.«arxiv-2309.00634».unitsReal_discrete_isRectProximalGroup`,
  `Papers.«arxiv-2309.00634».real_discrete_isRectAddProximalGroup`: Example 3.2 on
  $(\mathbb{R} \setminus \{0\}, \cdot)$ and $(\mathbb{R}, +)$ with discrete proximity.
- `Papers.«arxiv-2309.00634».finOrderDiffRel`,
  `Papers.«arxiv-2309.00634».example3_3_fails_L3_and_L4`: Example 3.3 counterexample on
  $\mathbb{Z}/2\mathbb{Z}$ showing that the finite-order difference relation fails proximity
  axioms L3 and L4.
- `Papers.«arxiv-2309.00634».leftMulProximalEquiv`,
  `Papers.«arxiv-2309.00634».rightMulProximalEquiv`,
  `Papers.«arxiv-2309.00634».leftMulRectProximalEquiv`,
  `Papers.«arxiv-2309.00634».rightMulRectProximalEquiv`: Theorem 3.4 on left and right
  translations as proximal equivalences.
- `Papers.«arxiv-2309.00634».HasInvertibleSubset`,
  `Papers.«arxiv-2309.00634».singleton_hasInvertibleSubset`,
  `Papers.«arxiv-2309.00634».lemma3_5_inv_pcont`,
  `Papers.«arxiv-2309.00634».theorem3_6_transitive_proximalGroup`,
  `Papers.«arxiv-2309.00634».corollary3_7_lodato_proximalGroup`: the invertible subset property,
  Lemma 3.5, Theorem 3.6, and Corollary 3.7.
- `Papers.«arxiv-2309.00634».proposition3_8_subgroup`,
  `Papers.«arxiv-2309.00634».posUnitsReal`,
  `Papers.«arxiv-2309.00634».posUnitsReal_subgroup_isRectProximalGroup`: Proposition 3.8 on
  proximal subgroups and the positive real units $\mathbb{R}_{>0} \le \mathbb{R}^\times$.
- `Papers.«arxiv-2309.00634».proposition3_9_prod`: Proposition 3.9 on Cartesian products of
  proximal groups.
- `Papers.«arxiv-2309.00634».IsProximalGroupHom`,
  `Papers.«arxiv-2309.00634».ProximalGroupEquiv`,
  `Papers.«arxiv-2309.00634».AddProximalGroupEquiv`,
  `Papers.«arxiv-2309.00634».antipodalProximalGroupEquiv`,
  `Papers.«arxiv-2309.00634».theorem3_12_hom_of_rel_one`: Definition 3.10, Example 3.11, and
  Theorem 3.12.
- `Papers.«arxiv-2309.00634».proposition3_13_i_first_iso_fails`,
  `Papers.«arxiv-2309.00634».proposition3_13_ii_literal_set_not_subgroup`,
  `Papers.«arxiv-2309.00634».proposition3_13_ii_second_iso_fails`,
  `Papers.«arxiv-2309.00634».proposition3_13_iii_third_iso`: Proposition 3.13 on the First,
  Second, and Third Isomorphism Theorems for proximal groups.
- `Papers.«arxiv-2309.00634».theorem3_14_t2_iff`,
  `Papers.«arxiv-2309.00634».theorem3_14_t0_t1_t2_iff`,
  `Papers.«arxiv-2309.00634».theorem3_14_arbitrary_subset_counterexample`: Theorem 3.14 on the
  Hausdorff ($T_2$/$T_1$/$T_0$) characterization of Efremovič proximal groups.
-/

public section

open Set Filter
open scoped Topology Pointwise

namespace Papers.arxiv_2309_00634

/-! ### Definition 3.1: Proximal Groups -/

section Definition3_1

/-- A Čech proximity $\zeta$ on a group $G$ defines a **proximal group** when multiplication
$G \times G \to G$ (with respect to the Leader binary product proximity $\zeta \times \zeta$)
and inversion $G \to G$ are proximally continuous (`CechProximity.IsProximalGroup`). -/
@[expose, to_additive IsAddProximalGroup
/-- A Čech proximity $\zeta$ on an additive group $G$ defines an **additive proximal group** when
addition $G \times G \to G$ (with respect to the Leader binary product proximity
$\zeta \times \zeta$) and negation $G \to G$ are proximally continuous
(`CechProximity.IsAddProximalGroup`). -/]
def IsProximalGroup {G : Type*} [Group G] (ζ : CechProximity G) : Prop :=
  ζ.IsProximalGroup

/-- Definitional unfolding of `IsProximalGroup`. -/
@[to_additive isAddProximalGroup_def
/-- Definitional unfolding of `IsAddProximalGroup`. -/]
lemma isProximalGroup_def {G : Type*} [Group G] (ζ : CechProximity G) :
    IsProximalGroup ζ = ζ.IsProximalGroup := rfl

/-- Characterization of `IsProximalGroup`. -/
@[to_additive (attr := simp, grind =) isAddProximalGroup_iff
/-- Characterization of `IsAddProximalGroup`. -/]
lemma isProximalGroup_iff {G : Type*} [Group G] {ζ : CechProximity G} :
    IsProximalGroup ζ ↔ ζ.IsProximalGroup := Iff.rfl

/-- A Čech proximity $\zeta$ on a group $G$ defines a **rectangular proximal group** when
pointwise set multiplication preserves nearness on Cartesian rectangles $B_1 \times C_1$,
$B_2 \times C_2$ (matching the paper's rectangular product condition on infinite discrete and
metric groups) and group inversion is proximally continuous. -/
@[expose, to_additive IsRectAddProximalGroup
/-- A Čech proximity $\zeta$ on an additive group $G$ defines a **rectangular additive proximal
group** when pointwise set addition preserves nearness on Cartesian rectangles and negation is
proximally continuous. -/]
def IsRectProximalGroup {G : Type*} [Group G] (ζ : CechProximity G) : Prop :=
  (∀ ⦃B₁ B₂ C₁ C₂ : Set G⦄, ζ.Rel B₁ C₁ → ζ.Rel B₂ C₂ → ζ.Rel (B₁ * B₂) (C₁ * C₂)) ∧
    ζ.IsProximalContinuous ζ Inv.inv

/-- Definitional unfolding of `IsRectProximalGroup`. -/
@[to_additive isRectAddProximalGroup_def
/-- Definitional unfolding of `IsRectAddProximalGroup`. -/]
lemma isRectProximalGroup_def {G : Type*} [Group G] (ζ : CechProximity G) :
    IsRectProximalGroup ζ =
      ((∀ ⦃B₁ B₂ C₁ C₂ : Set G⦄, ζ.Rel B₁ C₁ → ζ.Rel B₂ C₂ → ζ.Rel (B₁ * B₂) (C₁ * C₂)) ∧
        ζ.IsProximalContinuous ζ Inv.inv) := rfl

/-- Characterization of `IsRectProximalGroup`. -/
@[to_additive (attr := simp, grind =) isRectAddProximalGroup_iff
/-- Characterization of `IsRectAddProximalGroup`. -/]
lemma isRectProximalGroup_iff {G : Type*} [Group G] {ζ : CechProximity G} :
    IsRectProximalGroup ζ ↔
      (∀ ⦃B₁ B₂ C₁ C₂ : Set G⦄, ζ.Rel B₁ C₁ → ζ.Rel B₂ C₂ → ζ.Rel (B₁ * B₂) (C₁ * C₂)) ∧
        ζ.IsProximalContinuous ζ Inv.inv := Iff.rfl

/-- Pointwise set multiplication preserves nearness in a rectangular proximal group. -/
@[to_additive
/-- Pointwise set addition preserves nearness in a rectangular additive proximal group. -/]
lemma IsRectProximalGroup.rel_mul {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : IsRectProximalGroup ζ) {B₁ B₂ C₁ C₂ : Set G}
    (h₁ : ζ.Rel B₁ C₁) (h₂ : ζ.Rel B₂ C₂) : ζ.Rel (B₁ * B₂) (C₁ * C₂) :=
  hG.1 h₁ h₂

/-- Group inversion is proximally continuous in a rectangular proximal group. -/
@[to_additive
/-- Additive negation is proximally continuous in a rectangular additive proximal group. -/]
lemma IsRectProximalGroup.isProximalContinuous_inv {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : IsRectProximalGroup ζ) : ζ.IsProximalContinuous ζ Inv.inv :=
  hG.2

/-- Pointwise set inversion preserves nearness in a rectangular proximal group. -/
@[to_additive
/-- Pointwise set negation preserves nearness in a rectangular additive proximal group. -/]
lemma IsRectProximalGroup.rel_inv {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : IsRectProximalGroup ζ) {B₁ B₂ : Set G} (h : ζ.Rel B₁ B₂) : ζ.Rel B₁⁻¹ B₂⁻¹ := by
  have h1 : Inv.inv '' B₁ = B₁⁻¹ := by
    ext x
    simp [Set.mem_inv]
  have h2 : Inv.inv '' B₂ = B₂⁻¹ := by
    ext x
    simp [Set.mem_inv]
  rw [← h1, ← h2]
  exact hG.isProximalContinuous_inv h

/-- Every Leader-product proximal group (`CechProximity.IsProximalGroup`) is a rectangular
proximal group (`IsRectProximalGroup`). -/
@[to_additive
/-- Every Leader-product additive proximal group (`CechProximity.IsAddProximalGroup`) is a
rectangular additive proximal group (`IsRectAddProximalGroup`). -/]
theorem isRectProximalGroup_of_isProximalGroup {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : ζ.IsProximalGroup) : IsRectProximalGroup ζ :=
  ⟨fun _ _ _ _ h₁ h₂ ↦ hG.rel_mul h₁ h₂, hG.isProximalContinuous_inv⟩

end Definition3_1

/-! ### Example 3.2: Discrete Proximity on `ℝˣ` and `(ℝ, +)` -/

section Example3_2

/-- **Example 3.2 (multiplicative)**: $\mathbb{R} \setminus \{0\}$ (`ℝˣ`) equipped with
multiplication and the discrete proximity is a rectangular proximal group. -/
theorem unitsReal_discrete_isRectProximalGroup :
    IsRectProximalGroup (CechProximity.discrete ℝˣ) := by
  refine ⟨fun B₁ B₂ C₁ C₂ h₁ h₂ ↦ ?_, fun B₁ B₂ hB ↦ ?_⟩
  · rw [CechProximity.rel_discrete_iff] at h₁ h₂ ⊢
    obtain ⟨x₁, hx₁B, hx₁C⟩ := h₁
    obtain ⟨x₂, hx₂B, hx₂C⟩ := h₂
    exact ⟨x₁ * x₂, Set.mul_mem_mul hx₁B hx₂B, Set.mul_mem_mul hx₁C hx₂C⟩
  · rw [CechProximity.rel_discrete_iff] at hB ⊢
    obtain ⟨x, hxB₁, hxB₂⟩ := hB
    exact ⟨x⁻¹, ⟨x, hxB₁, rfl⟩, ⟨x, hxB₂, rfl⟩⟩

/-- **Example 3.2 (additive)**: $(\mathbb{R}, +)$ equipped with the discrete proximity is a
rectangular additive proximal group. -/
theorem real_discrete_isRectAddProximalGroup :
    IsRectAddProximalGroup (CechProximity.discrete ℝ) := by
  refine ⟨fun B₁ B₂ C₁ C₂ h₁ h₂ ↦ ?_, fun B₁ B₂ hB ↦ ?_⟩
  · rw [CechProximity.rel_discrete_iff] at h₁ h₂ ⊢
    obtain ⟨x₁, hx₁B, hx₁C⟩ := h₁
    obtain ⟨x₂, hx₂B, hx₂C⟩ := h₂
    exact ⟨x₁ + x₂, Set.add_mem_add hx₁B hx₂B, Set.add_mem_add hx₁C hx₂C⟩
  · rw [CechProximity.rel_discrete_iff] at hB ⊢
    obtain ⟨x, hxB₁, hxB₂⟩ := hB
    exact ⟨-x, ⟨x, hxB₁, rfl⟩, ⟨x, hxB₂, rfl⟩⟩

end Example3_2

/-! ### Example 3.3: Finite-Order Difference Relation Counterexample -/

section Example3_3

/-- The binary set relation $B_1\,\delta\,B_2$ from Example 3.3 declaring two subsets $B_1, B_2$
of an abelian group $G$ related when there exists $n > 0$ such that the $n$-fold sumset
$n \cdot (-B_1 + B_2)$ equals $\{0\}$. -/
@[expose]
def finOrderDiffRel {G : Type*} [AddCommGroup G] (B₁ B₂ : Set G) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n • (-B₁ + B₂) = {0}

/-- Definitional unfolding of `finOrderDiffRel`. -/
lemma finOrderDiffRel_def {G : Type*} [AddCommGroup G] (B₁ B₂ : Set G) :
    finOrderDiffRel B₁ B₂ = (∃ n : ℕ, 0 < n ∧ n • (-B₁ + B₂) = {0}) := rfl

/-- Characterization of `finOrderDiffRel`. -/
@[simp, grind =]
lemma finOrderDiffRel_iff {G : Type*} [AddCommGroup G] {B₁ B₂ : Set G} :
    finOrderDiffRel B₁ B₂ ↔ ∃ n : ℕ, 0 < n ∧ n • (-B₁ + B₂) = {0} := Iff.rfl

private lemma zero_and_one_mem_nsmul_zmod2 (n : ℕ) (hn : 0 < n) :
    (0 : ZMod 2) ∈ n • ({0, 1} : Set (ZMod 2)) ∧
      (1 : ZMod 2) ∈ n • ({0, 1} : Set (ZMod 2)) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp
    | succ m =>
      obtain ⟨h0, _⟩ := ih (Nat.succ_pos m)
      rw [succ_nsmul]
      refine ⟨?_, ?_⟩
      · exact ⟨0, h0, 0, by simp, add_zero 0⟩
      · exact ⟨0, h0, 1, by simp, zero_add 1⟩

/-- **Example 3.3 counterexample**: on $G = \mathbb{Z}/2\mathbb{Z}$, with $B_1 = \{0, 1\}$ and
$B_2 = \{0\}$, we have $B_1 \cap B_2 \neq \emptyset$, `finOrderDiffRel {0} {0}`, and
`finOrderDiffRel {1} {0}`, yet `¬ finOrderDiffRel B₁ B₂`. Hence `finOrderDiffRel` fails both
proximity axiom L3 (nonempty intersection implies nearness) and proximity axiom L4 (union
additivity). -/
theorem example3_3_fails_L3_and_L4 :
    let B₁ : Set (ZMod 2) := {0, 1}
    let B₂ : Set (ZMod 2) := {0}
    (B₁ ∩ B₂).Nonempty ∧
      finOrderDiffRel ({0} : Set (ZMod 2)) B₂ ∧
      finOrderDiffRel ({1} : Set (ZMod 2)) B₂ ∧
      ¬ finOrderDiffRel B₁ B₂ := by
  dsimp only
  refine ⟨⟨0, by simp, by simp⟩, ⟨1, Nat.one_pos, ?_⟩, ⟨2, by decide, ?_⟩, ?_⟩
  · ext x
    simp
  · ext x
    simp only [two_nsmul, Set.mem_add, Set.mem_neg, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ⟨u, hu, v, rfl, rfl⟩, b, ⟨w, hw, z, rfl, rfl⟩, rfl⟩
      fin_cases u <;> fin_cases w <;>
        first | exact absurd hu (by decide) | exact absurd hw (by decide) | decide
    · rintro rfl
      exact ⟨-1 + 0, ⟨1, rfl, 0, rfl, rfl⟩, -1 + 0, ⟨1, rfl, 0, rfl, rfl⟩, by decide⟩
  · rintro ⟨n, hn, hEq⟩
    have hdiff : -({0, 1} : Set (ZMod 2)) + ({0} : Set (ZMod 2)) = ({0, 1} : Set (ZMod 2)) := by
      ext x
      fin_cases x <;> simp
    rw [hdiff] at hEq
    have h1mem : (1 : ZMod 2) ∈ n • ({0, 1} : Set (ZMod 2)) :=
      (zero_and_one_mem_nsmul_zmod2 n hn).2
    rw [hEq, Set.mem_singleton_iff] at h1mem
    exact one_ne_zero h1mem

end Example3_3

/-! ### Theorem 3.4: Left and Right Translations as Proximal Equivalences -/

section Theorem3_4

/-- **Theorem 3.4 (left translation, Leader product)**: in a proximal group $(G, \zeta)$,
left multiplication $L_x(y) = x y$ is a proximal self-equivalence (`ProximalEquiv`). -/
@[expose, to_additive
/-- **Theorem 3.4 (left translation, Leader product, additive)**: in an additive proximal group
$(G, \zeta)$, left addition $y \mapsto x + y$ is a proximal self-equivalence. -/]
def leftMulProximalEquiv {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : ζ.IsProximalGroup) (x : G) : ProximalEquiv ζ ζ :=
  hG.proximalEquivMulLeft x

/-- Pointwise evaluation of `leftMulProximalEquiv`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise evaluation of `leftAddProximalEquiv`. -/]
lemma leftMulProximalEquiv_apply {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : ζ.IsProximalGroup) (x y : G) : leftMulProximalEquiv hG x y = x * y := rfl

/-- Pointwise inverse evaluation of `leftMulProximalEquiv`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise inverse evaluation of `leftAddProximalEquiv`. -/]
lemma leftMulProximalEquiv_symm_apply {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : ζ.IsProximalGroup) (x y : G) : (leftMulProximalEquiv hG x).symm y = x⁻¹ * y := rfl

/-- **Theorem 3.4 (right translation, Leader product)**: in a proximal group $(G, \zeta)$,
right multiplication $R_x(y) = y x$ is a proximal self-equivalence (`ProximalEquiv`). -/
@[expose, to_additive
/-- **Theorem 3.4 (right translation, Leader product, additive)**: in an additive proximal group
$(G, \zeta)$, right addition $y \mapsto y + x$ is a proximal self-equivalence. -/]
def rightMulProximalEquiv {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : ζ.IsProximalGroup) (x : G) : ProximalEquiv ζ ζ :=
  hG.proximalEquivMulRight x

/-- Pointwise evaluation of `rightMulProximalEquiv`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise evaluation of `rightAddProximalEquiv`. -/]
lemma rightMulProximalEquiv_apply {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : ζ.IsProximalGroup) (x y : G) : rightMulProximalEquiv hG x y = y * x := rfl

/-- Pointwise inverse evaluation of `rightMulProximalEquiv`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise inverse evaluation of `rightAddProximalEquiv`. -/]
lemma rightMulProximalEquiv_symm_apply {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : ζ.IsProximalGroup) (x y : G) : (rightMulProximalEquiv hG x).symm y = y * x⁻¹ := rfl

/-- Left multiplication $y \mapsto x y$ is proximally continuous in a rectangular proximal
group $(G, \zeta)$. -/
@[to_additive
/-- Left addition $y \mapsto x + y$ is proximally continuous in a rectangular additive proximal
group $(G, \zeta)$. -/]
lemma IsRectProximalGroup.isProximalContinuous_mul_left {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : IsRectProximalGroup ζ) (x : G) :
    ζ.IsProximalContinuous ζ (fun y ↦ x * y) := by
  intro B₁ B₂ hB
  have hmul := hG.rel_mul (ζ.rel_singleton_self x) hB
  simpa only [Set.singleton_mul] using hmul

/-- Right multiplication $y \mapsto y x$ is proximally continuous in a rectangular proximal
group $(G, \zeta)$. -/
@[to_additive
/-- Right addition $y \mapsto y + x$ is proximally continuous in a rectangular additive proximal
group $(G, \zeta)$. -/]
lemma IsRectProximalGroup.isProximalContinuous_mul_right {G : Type*} [Group G]
    {ζ : CechProximity G} (hG : IsRectProximalGroup ζ) (x : G) :
    ζ.IsProximalContinuous ζ (fun y ↦ y * x) := by
  intro B₁ B₂ hB
  have hmul := hG.rel_mul hB (ζ.rel_singleton_self x)
  simpa only [Set.mul_singleton] using hmul

/-- **Theorem 3.4 (left translation, rectangular)**: in a rectangular proximal group
$(G, \zeta)$, left multiplication $L_x(y) = x y$ is a proximal self-equivalence. -/
@[expose, to_additive
/-- **Theorem 3.4 (left translation, rectangular, additive)**: in a rectangular additive
proximal group $(G, \zeta)$, left addition $y \mapsto x + y$ is a proximal self-equivalence. -/]
def leftMulRectProximalEquiv {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : IsRectProximalGroup ζ) (x : G) : ProximalEquiv ζ ζ where
  toEquiv := Equiv.mulLeft x
  proximalContinuous_toFun := hG.isProximalContinuous_mul_left x
  proximalContinuous_invFun := hG.isProximalContinuous_mul_left x⁻¹

/-- Pointwise evaluation of `leftMulRectProximalEquiv`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise evaluation of `leftAddRectProximalEquiv`. -/]
lemma leftMulRectProximalEquiv_apply {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : IsRectProximalGroup ζ) (x y : G) : leftMulRectProximalEquiv hG x y = x * y := rfl

/-- Pointwise inverse evaluation of `leftMulRectProximalEquiv`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise inverse evaluation of `leftAddRectProximalEquiv`. -/]
lemma leftMulRectProximalEquiv_symm_apply {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : IsRectProximalGroup ζ) (x y : G) :
    (leftMulRectProximalEquiv hG x).symm y = x⁻¹ * y := rfl

/-- **Theorem 3.4 (right translation, rectangular)**: in a rectangular proximal group
$(G, \zeta)$, right multiplication $R_x(y) = y x$ is a proximal self-equivalence. -/
@[expose, to_additive
/-- **Theorem 3.4 (right translation, rectangular, additive)**: in a rectangular additive
proximal group $(G, \zeta)$, right addition $y \mapsto y + x$ is a proximal self-equivalence. -/]
def rightMulRectProximalEquiv {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : IsRectProximalGroup ζ) (x : G) : ProximalEquiv ζ ζ where
  toEquiv := Equiv.mulRight x
  proximalContinuous_toFun := hG.isProximalContinuous_mul_right x
  proximalContinuous_invFun := hG.isProximalContinuous_mul_right x⁻¹

/-- Pointwise evaluation of `rightMulRectProximalEquiv`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise evaluation of `rightAddRectProximalEquiv`. -/]
lemma rightMulRectProximalEquiv_apply {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : IsRectProximalGroup ζ) (x y : G) : rightMulRectProximalEquiv hG x y = y * x := rfl

/-- Pointwise inverse evaluation of `rightMulRectProximalEquiv`. -/
@[to_additive (attr := simp, grind =)
/-- Pointwise inverse evaluation of `rightAddRectProximalEquiv`. -/]
lemma rightMulRectProximalEquiv_symm_apply {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : IsRectProximalGroup ζ) (x y : G) :
    (rightMulRectProximalEquiv hG x).symm y = y * x⁻¹ := rfl

end Theorem3_4

/-! ### Invertible Subset Property, Lemma 3.5, Theorem 3.6, and Corollary 3.7 -/

section InvertibleSubsets

/-- A subset $B \subseteq G$ of a group $G$ satisfies the **invertible subset property** when
$B \cdot B^{-1} = \{1\}$ and $B^{-1} \cdot B = \{1\}$. -/
@[expose, to_additive HasAddInvertibleSubset
/-- A subset $B \subseteq G$ of an additive group $G$ satisfies the **invertible subset property**
when $B + (-B) = \{0\}$ and $(-B) + B = \{0\}$. -/]
def HasInvertibleSubset {G : Type*} [Group G] (B : Set G) : Prop :=
  B * B⁻¹ = {1} ∧ B⁻¹ * B = {1}

/-- Definitional unfolding of `HasInvertibleSubset`. -/
@[to_additive hasAddInvertibleSubset_def
/-- Definitional unfolding of `HasAddInvertibleSubset`. -/]
lemma hasInvertibleSubset_def {G : Type*} [Group G] (B : Set G) :
    HasInvertibleSubset B = (B * B⁻¹ = {1} ∧ B⁻¹ * B = {1}) := rfl

/-- Characterization of `HasInvertibleSubset`. -/
@[to_additive (attr := simp, grind =) hasAddInvertibleSubset_iff
/-- Characterization of `HasAddInvertibleSubset`. -/]
lemma hasInvertibleSubset_iff {G : Type*} [Group G] {B : Set G} :
    HasInvertibleSubset B ↔ B * B⁻¹ = {1} ∧ B⁻¹ * B = {1} := Iff.rfl

/-- Every singleton subset $\{x\} \subseteq G$ satisfies the invertible subset property. -/
@[to_additive singleton_hasAddInvertibleSubset
/-- Every singleton subset $\{x\} \subseteq G$ satisfies the additive invertible subset
property. -/]
lemma singleton_hasInvertibleSubset {G : Type*} [Group G] (x : G) :
    HasInvertibleSubset ({x} : Set G) := by
  simp [HasInvertibleSubset]

private lemma subsingleton_of_forall_nonempty_hasInvertibleSubset {G : Type*} [Group G]
    (hinv : ∀ B : Set G, B.Nonempty → HasInvertibleSubset B) : Subsingleton G := by
  refine ⟨fun x y ↦ ?_⟩
  have hB : ({x, y} : Set G).Nonempty := ⟨x, by simp⟩
  have hmul : ({x, y} : Set G) * ({x, y} : Set G)⁻¹ = {1} := (hinv {x, y} hB).1
  have hxy : x * y⁻¹ ∈ ({x, y} : Set G) * ({x, y} : Set G)⁻¹ :=
    Set.mul_mem_mul (by simp) (Set.inv_mem_inv.mpr (by simp))
  rw [hmul, Set.mem_singleton_iff] at hxy
  exact mul_inv_eq_one.mp hxy

private lemma isProximalGroup_of_subsingleton {G : Type*} [Group G] [Subsingleton G]
    (ζ : CechProximity G) : ζ.IsProximalGroup := by
  refine ⟨fun A B hAB ↦ ?_, fun A B hAB ↦ ?_⟩
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (ζ.prod ζ).nonempty_of_rel hAB
    have heq : a.1 * a.2 = b.1 * b.2 := Subsingleton.elim _ _
    exact ζ.rel_of_inter_nonempty ⟨a.1 * a.2, ⟨a, ha, rfl⟩, ⟨b, hb, heq.symm⟩⟩
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ζ.nonempty_of_rel hAB
    have heq : a⁻¹ = b⁻¹ := Subsingleton.elim _ _
    exact ζ.rel_of_inter_nonempty ⟨a⁻¹, ⟨a, ha, rfl⟩, ⟨b, hb, heq.symm⟩⟩

/-- **Lemma 3.5**: if rectangular multiplication preserves proximity and every nonempty subset
of $G$ has the invertible subset property, then inversion is proximally continuous, so
$(G, \zeta)$ is both a rectangular proximal group and a proximal group. -/
theorem lemma3_5_inv_pcont {G : Type*} [Group G] {ζ : CechProximity G}
    (hmul : ∀ ⦃B₁ B₂ C₁ C₂ : Set G⦄, ζ.Rel B₁ C₁ → ζ.Rel B₂ C₂ → ζ.Rel (B₁ * B₂) (C₁ * C₂))
    (hinv : ∀ B : Set G, B.Nonempty → HasInvertibleSubset B) :
    ζ.IsProximalContinuous ζ Inv.inv ∧ IsRectProximalGroup ζ ∧ ζ.IsProximalGroup := by
  have hpcont : ζ.IsProximalContinuous ζ Inv.inv := by
    intro B₁ B₂ hB
    obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := ζ.nonempty_of_rel hB
    have hrel₁ : ζ.Rel B₁⁻¹ B₁⁻¹ :=
      (ζ.rel_singleton_self x₁⁻¹).mono
        (Set.singleton_subset_iff.mpr (Set.inv_mem_inv.mpr hx₁))
        (Set.singleton_subset_iff.mpr (Set.inv_mem_inv.mpr hx₁))
    have hrel₂ : ζ.Rel B₂⁻¹ B₂⁻¹ :=
      (ζ.rel_singleton_self x₂⁻¹).mono
        (Set.singleton_subset_iff.mpr (Set.inv_mem_inv.mpr hx₂))
        (Set.singleton_subset_iff.mpr (Set.inv_mem_inv.mpr hx₂))
    have hstep₁ : ζ.Rel {1} (B₁⁻¹ * B₂) := by
      have h := hmul hrel₁ hB
      rwa [(hinv B₁ ⟨x₁, hx₁⟩).2] at h
    have hstep₂ : ζ.Rel B₂⁻¹ B₁⁻¹ := by
      have h := hmul hstep₁ hrel₂
      rw [Set.singleton_mul, mul_assoc, (hinv B₂ ⟨x₂, hx₂⟩).1, Set.mul_singleton] at h
      simpa only [one_mul, mul_one, Set.image_id'] using h
    have h1 : Inv.inv '' B₁ = B₁⁻¹ := by
      ext x
      simp [Set.mem_inv]
    have h2 : Inv.inv '' B₂ = B₂⁻¹ := by
      ext x
      simp [Set.mem_inv]
    rw [h1, h2]
    exact ζ.symm hstep₂
  have _ : Subsingleton G := subsingleton_of_forall_nonempty_hasInvertibleSubset hinv
  exact ⟨hpcont, ⟨hmul, hpcont⟩, isProximalGroup_of_subsingleton ζ⟩

/-- **Theorem 3.6**: if left and right translations are proximally continuous, every nonempty
subset of $G$ has the invertible subset property, and $\zeta$ is transitive on near subsets,
then $(G, \zeta)$ is a proximal group. -/
theorem theorem3_6_transitive_proximalGroup {G : Type*} [Group G] {ζ : CechProximity G}
    (hL : ∀ x : G, ζ.IsProximalContinuous ζ (fun y ↦ x * y))
    (hR : ∀ x : G, ζ.IsProximalContinuous ζ (fun y ↦ y * x))
    (hinv : ∀ B : Set G, B.Nonempty → HasInvertibleSubset B)
    (htrans : ∀ ⦃B₁ B₂ B₃ : Set G⦄, ζ.Rel B₁ B₂ → ζ.Rel B₂ B₃ → ζ.Rel B₁ B₃) :
    IsRectProximalGroup ζ ∧ ζ.IsProximalGroup := by
  have hmul :
      ∀ ⦃B₁ B₂ C₁ C₂ : Set G⦄, ζ.Rel B₁ C₁ → ζ.Rel B₂ C₂ → ζ.Rel (B₁ * B₂) (C₁ * C₂) := by
    intro B₁ B₂ C₁ C₂ h₁ h₂
    obtain ⟨_, hC₁⟩ := ζ.nonempty_of_rel h₁
    obtain ⟨hB₂, _⟩ := ζ.nonempty_of_rel h₂
    obtain ⟨c₁, hc₁⟩ := hC₁
    obtain ⟨b₂, hb₂⟩ := hB₂
    have hleft : ζ.Rel (B₁ * B₂) (C₁ * B₂) := by
      have h := hR b₂ h₁
      refine h.mono ?_ ?_
      · rintro _ ⟨b₁, hb₁, rfl⟩
        exact Set.mul_mem_mul hb₁ hb₂
      · rintro _ ⟨c, hc, rfl⟩
        exact Set.mul_mem_mul hc hb₂
    have hright : ζ.Rel (C₁ * B₂) (C₁ * C₂) := by
      have h := hL c₁ h₂
      refine h.mono ?_ ?_
      · rintro _ ⟨b, hb, rfl⟩
        exact Set.mul_mem_mul hc₁ hb
      · rintro _ ⟨c₂, hc₂, rfl⟩
        exact Set.mul_mem_mul hc₁ hc₂
    exact htrans hleft hright
  exact (lemma3_5_inv_pcont hmul hinv).2

/-- **Corollary 3.7**: for a Lodato proximity $\zeta$ on $G$, if left and right translations are
proximally continuous, every nonempty subset has the invertible subset property, and
$B_1\,\zeta\,B_2 \implies \forall x \in B_1,\; \{x\}\,\zeta\,B_2$, then $(G, \zeta)$ is a
proximal group. -/
theorem corollary3_7_lodato_proximalGroup {G : Type*} [Group G] {ζ : CechProximity G}
    (hlodato : ∀ ⦃B₁ B₂ B₃ : Set G⦄, ζ.Rel B₁ B₂ → (∀ b₂ ∈ B₂, ζ.Rel {b₂} B₃) → ζ.Rel B₁ B₃)
    (hL : ∀ x : G, ζ.IsProximalContinuous ζ (fun y ↦ x * y))
    (hR : ∀ x : G, ζ.IsProximalContinuous ζ (fun y ↦ y * x))
    (hinv : ∀ B : Set G, B.Nonempty → HasInvertibleSubset B)
    (hpt : ∀ ⦃B₁ B₂ : Set G⦄, ζ.Rel B₁ B₂ → ∀ x ∈ B₁, ζ.Rel {x} B₂) :
    IsRectProximalGroup ζ ∧ ζ.IsProximalGroup := by
  have hmul :
      ∀ ⦃B₁ B₂ C₁ C₂ : Set G⦄, ζ.Rel B₁ C₁ → ζ.Rel B₂ C₂ → ζ.Rel (B₁ * B₂) (C₁ * C₂) := by
    intro B₁ B₂ C₁ C₂ h₁ h₂
    obtain ⟨_, hC₁⟩ := ζ.nonempty_of_rel h₁
    obtain ⟨hB₂, _⟩ := ζ.nonempty_of_rel h₂
    obtain ⟨c₁, hc₁⟩ := hC₁
    obtain ⟨b₂, hb₂⟩ := hB₂
    have hleft : ζ.Rel (B₁ * B₂) (C₁ * B₂) := by
      have h := hR b₂ h₁
      refine h.mono ?_ ?_
      · rintro _ ⟨b₁, hb₁, rfl⟩
        exact Set.mul_mem_mul hb₁ hb₂
      · rintro _ ⟨c, hc, rfl⟩
        exact Set.mul_mem_mul hc hb₂
    have hright : ζ.Rel (C₁ * B₂) (C₁ * C₂) := by
      have h := hL c₁ h₂
      refine h.mono ?_ ?_
      · rintro _ ⟨b, hb, rfl⟩
        exact Set.mul_mem_mul hc₁ hb
      · rintro _ ⟨c₂, hc₂, rfl⟩
        exact Set.mul_mem_mul hc₁ hc₂
    exact hlodato hleft (hpt hright)
  exact (lemma3_5_inv_pcont hmul hinv).2

end InvertibleSubsets

/-! ### Proposition 3.8: Proximal Subgroups -/

section Proposition3_8

/-- **Proposition 3.8 (rectangular)**: any subgroup $H \le G$ of a rectangular proximal group
$(G, \zeta)$ inherits a rectangular proximal group structure under the subspace proximity
$\zeta|_H = \iota^*\zeta$. -/
@[to_additive
/-- **Proposition 3.8 (rectangular, additive)**: any additive subgroup $H \le G$ of a rectangular
additive proximal group $(G, \zeta)$ inherits a rectangular additive proximal group structure
under the subspace proximity $\zeta|_H = \iota^*\zeta$. -/]
theorem isRectProximalGroup_subgroup {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : IsRectProximalGroup ζ) (H : Subgroup G) :
    IsRectProximalGroup (ζ.comap (Subtype.val : H → G)) := by
  refine ⟨fun B₁ B₂ C₁ C₂ h₁ h₂ ↦ ?_, ?_⟩
  · rw [CechProximity.rel_comap_iff] at h₁ h₂ ⊢
    have hmul := hG.rel_mul h₁ h₂
    have himg₁ : (Subtype.val : H → G) '' (B₁ * B₂) =
        ((Subtype.val : H → G) '' B₁) * ((Subtype.val : H → G) '' B₂) :=
      Set.image_mul H.subtype
    have himg₂ : (Subtype.val : H → G) '' (C₁ * C₂) =
        ((Subtype.val : H → G) '' C₁) * ((Subtype.val : H → G) '' C₂) :=
      Set.image_mul H.subtype
    rwa [himg₁, himg₂]
  · rw [CechProximity.isProximalContinuous_comap_iff]
    exact hG.isProximalContinuous_inv.comp (CechProximity.isProximalContinuous_comap Subtype.val ζ)

/-- **Proposition 3.8**: any subgroup $H \le G$ of a proximal group $(G, \zeta)$ inherits a
proximal group structure under the subspace proximity $\zeta|_H = \iota^*\zeta$. -/
@[to_additive
/-- **Proposition 3.8 (additive)**: any additive subgroup $H \le G$ of an additive proximal group
$(G, \zeta)$ inherits an additive proximal group structure under the subspace proximity
$\zeta|_H = \iota^*\zeta$. -/]
theorem proposition3_8_subgroup {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : ζ.IsProximalGroup) (H : Subgroup G) :
    (ζ.comap (Subtype.val : H → G)).IsProximalGroup :=
  hG.subgroup H

/-- The subgroup $\mathbb{R}_{>0} = \{u \in \mathbb{R}^\times \mid 0 < u\}$ of positive real
units inside $\mathbb{R} \setminus \{0\}$. -/
@[expose]
def posUnitsReal : Subgroup ℝˣ where
  carrier := {u : ℝˣ | (0 : ℝ) < u.val}
  one_mem' := by
    change (0 : ℝ) < (1 : ℝˣ).val
    simp
  mul_mem' {a b} ha hb := by
    change (0 : ℝ) < (a * b).val
    rw [Units.val_mul]
    exact mul_pos ha hb
  inv_mem' {u} hu := by
    change (0 : ℝ) < (u⁻¹).val
    rw [Units.val_inv_eq_inv_val]
    exact inv_pos.mpr hu

/-- Membership characterization for `posUnitsReal`. -/
@[simp, grind =]
lemma mem_posUnitsReal_iff (u : ℝˣ) : u ∈ posUnitsReal ↔ (0 : ℝ) < u.val := Iff.rfl

/-- **Example following Proposition 3.8**: $\mathbb{R}_{>0}$ equipped with the subspace discrete
proximity inherited from $\mathbb{R} \setminus \{0\}$ (`ℝˣ`) is a rectangular proximal
subgroup. -/
theorem posUnitsReal_subgroup_isRectProximalGroup :
    IsRectProximalGroup ((CechProximity.discrete ℝˣ).comap (Subtype.val : posUnitsReal → ℝˣ)) :=
  isRectProximalGroup_subgroup unitsReal_discrete_isRectProximalGroup posUnitsReal

end Proposition3_8

/-! ### Proposition 3.9: Cartesian Product of Proximal Groups -/

section Proposition3_9

/-- **Proposition 3.9**: the Leader binary product $\zeta_1 \times \zeta_2$ of two proximal
groups $(G_1, \zeta_1)$ and $(G_2, \zeta_2)$ is a proximal group (and hence also a rectangular
proximal group) on $G_1 \times G_2$. -/
@[to_additive
/-- **Proposition 3.9 (additive)**: the Leader binary product $\zeta_1 \times \zeta_2$ of two
additive proximal groups $(G_1, \zeta_1)$ and $(G_2, \zeta_2)$ is an additive proximal group
(and hence also a rectangular additive proximal group) on $G_1 \times G_2$. -/]
theorem proposition3_9_prod {G₁ : Type*} {G₂ : Type*} [Group G₁] [Group G₂]
    {ζ₁ : CechProximity G₁} {ζ₂ : CechProximity G₂}
    (h₁ : ζ₁.IsProximalGroup) (h₂ : ζ₂.IsProximalGroup) :
    (ζ₁.prod ζ₂).IsProximalGroup ∧ IsRectProximalGroup (ζ₁.prod ζ₂) :=
  ⟨h₁.prod h₂, isRectProximalGroup_of_isProximalGroup (h₁.prod h₂)⟩

end Proposition3_9

/-! ### Definition 3.10, Example 3.11, and Theorem 3.12 -/

section Morphisms

/-- **Definition 3.10 (homomorphism)**: a group homomorphism $\eta : G_1 \to^* G_2$ is a
**homomorphism of proximal groups** from $(G_1, \zeta_1)$ to $(G_2, \zeta_2)$ when $\eta$ is
proximally continuous. -/
@[expose, to_additive IsAddProximalGroupHom
/-- **Definition 3.10 (additive homomorphism)**: an additive group homomorphism
$\eta : G_1 \to+ G_2$ is a **homomorphism of additive proximal groups** from $(G_1, \zeta_1)$ to
$(G_2, \zeta_2)$ when $\eta$ is proximally continuous. -/]
def IsProximalGroupHom {G₁ : Type*} {G₂ : Type*} [Group G₁] [Group G₂]
    (ζ₁ : CechProximity G₁) (ζ₂ : CechProximity G₂) (η : G₁ →* G₂) : Prop :=
  ζ₁.IsProximalContinuous ζ₂ η

/-- Definitional unfolding of `IsProximalGroupHom`. -/
@[to_additive isAddProximalGroupHom_def
/-- Definitional unfolding of `IsAddProximalGroupHom`. -/]
lemma isProximalGroupHom_def {G₁ : Type*} {G₂ : Type*} [Group G₁] [Group G₂]
    (ζ₁ : CechProximity G₁) (ζ₂ : CechProximity G₂) (η : G₁ →* G₂) :
    IsProximalGroupHom ζ₁ ζ₂ η = ζ₁.IsProximalContinuous ζ₂ η := rfl

/-- Characterization of `IsProximalGroupHom`. -/
@[to_additive (attr := simp, grind =) isAddProximalGroupHom_iff
/-- Characterization of `IsAddProximalGroupHom`. -/]
lemma isProximalGroupHom_iff {G₁ : Type*} {G₂ : Type*} [Group G₁] [Group G₂]
    {ζ₁ : CechProximity G₁} {ζ₂ : CechProximity G₂} {η : G₁ →* G₂} :
    IsProximalGroupHom ζ₁ ζ₂ η ↔ ζ₁.IsProximalContinuous ζ₂ η := Iff.rfl

/-- **Definition 3.10 (isomorphism)**: an **isomorphism of proximal groups** between
$(G_1, \zeta_1)$ and $(G_2, \zeta_2)$ is a group isomorphism $G_1 \simeq^* G_2$ whose forward and
inverse maps are proximally continuous. -/
structure ProximalGroupEquiv {G₁ : Type*} {G₂ : Type*} [Group G₁] [Group G₂]
    (ζ₁ : CechProximity G₁) (ζ₂ : CechProximity G₂) extends G₁ ≃* G₂ where
  /-- The forward group isomorphism is proximally continuous. -/
  proximalContinuous_toFun : ζ₁.IsProximalContinuous ζ₂ toFun
  /-- The inverse group isomorphism is proximally continuous. -/
  proximalContinuous_invFun : ζ₂.IsProximalContinuous ζ₁ invFun

/-- **Definition 3.10 (additive isomorphism)**: an **isomorphism of additive proximal groups**
between $(G_1, \zeta_1)$ and $(G_2, \zeta_2)$ is an additive group isomorphism $G_1 \simeq+ G_2$
whose forward and inverse maps are proximally continuous. -/
structure AddProximalGroupEquiv {G₁ : Type*} {G₂ : Type*} [AddGroup G₁] [AddGroup G₂]
    (ζ₁ : CechProximity G₁) (ζ₂ : CechProximity G₂) extends G₁ ≃+ G₂ where
  /-- The forward additive group isomorphism is proximally continuous. -/
  proximalContinuous_toFun : ζ₁.IsProximalContinuous ζ₂ toFun
  /-- The inverse additive group isomorphism is proximally continuous. -/
  proximalContinuous_invFun : ζ₂.IsProximalContinuous ζ₁ invFun

/-- Forget the group structure of `ProximalGroupEquiv` to obtain a `ProximalEquiv`. -/
def ProximalGroupEquiv.toProximalEquiv {G₁ : Type*} {G₂ : Type*} [Group G₁] [Group G₂]
    {ζ₁ : CechProximity G₁} {ζ₂ : CechProximity G₂}
    (e : ProximalGroupEquiv ζ₁ ζ₂) : ProximalEquiv ζ₁ ζ₂ where
  toEquiv := e.toMulEquiv.toEquiv
  proximalContinuous_toFun := e.proximalContinuous_toFun
  proximalContinuous_invFun := e.proximalContinuous_invFun

/-- Forget the additive group structure of `AddProximalGroupEquiv` to obtain a `ProximalEquiv`. -/
def AddProximalGroupEquiv.toProximalEquiv {G₁ : Type*} {G₂ : Type*} [AddGroup G₁] [AddGroup G₂]
    {ζ₁ : CechProximity G₁} {ζ₂ : CechProximity G₂}
    (e : AddProximalGroupEquiv ζ₁ ζ₂) : ProximalEquiv ζ₁ ζ₂ where
  toEquiv := e.toAddEquiv.toEquiv
  proximalContinuous_toFun := e.proximalContinuous_toFun
  proximalContinuous_invFun := e.proximalContinuous_invFun

/-- Pointwise evaluation of `ProximalGroupEquiv`. -/
@[simp, grind =]
lemma ProximalGroupEquiv.apply_eq {G₁ : Type*} {G₂ : Type*} [Group G₁] [Group G₂]
    {ζ₁ : CechProximity G₁} {ζ₂ : CechProximity G₂}
    (e : ProximalGroupEquiv ζ₁ ζ₂) (x : G₁) :
    e.toFun x = e.toMulEquiv x := rfl

/-- Pointwise inverse evaluation of `ProximalGroupEquiv`. -/
@[simp, grind =]
lemma ProximalGroupEquiv.invFun_eq {G₁ : Type*} {G₂ : Type*} [Group G₁] [Group G₂]
    {ζ₁ : CechProximity G₁} {ζ₂ : CechProximity G₂}
    (e : ProximalGroupEquiv ζ₁ ζ₂) (y : G₂) :
    e.invFun y = e.toMulEquiv.symm y := rfl

/-- Pointwise evaluation of `AddProximalGroupEquiv`. -/
@[simp, grind =]
lemma AddProximalGroupEquiv.apply_eq {G₁ : Type*} {G₂ : Type*} [AddGroup G₁] [AddGroup G₂]
    {ζ₁ : CechProximity G₁} {ζ₂ : CechProximity G₂}
    (e : AddProximalGroupEquiv ζ₁ ζ₂) (x : G₁) :
    e.toFun x = e.toAddEquiv x := rfl

/-- Pointwise inverse evaluation of `AddProximalGroupEquiv`. -/
@[simp, grind =]
lemma AddProximalGroupEquiv.invFun_eq {G₁ : Type*} {G₂ : Type*} [AddGroup G₁] [AddGroup G₂]
    {ζ₁ : CechProximity G₁} {ζ₂ : CechProximity G₂}
    (e : AddProximalGroupEquiv ζ₁ ζ₂) (y : G₂) :
    e.invFun y = e.toAddEquiv.symm y := rfl

/-- **Example 3.11**: the antipodal map $\eta(x) = -x$ on $(\mathbb{R}, \delta_{\mathrm{disc}}, +)$
is an isomorphism of additive proximal groups. -/
@[expose]
def antipodalProximalGroupEquiv :
    AddProximalGroupEquiv (CechProximity.discrete ℝ) (CechProximity.discrete ℝ) where
  toAddEquiv := AddEquiv.neg ℝ
  proximalContinuous_toFun B₁ B₂ hB := by
    rw [CechProximity.rel_discrete_iff] at hB ⊢
    obtain ⟨r, hr₁, hr₂⟩ := hB
    exact ⟨-r, ⟨r, hr₁, rfl⟩, ⟨r, hr₂, rfl⟩⟩
  proximalContinuous_invFun B₁ B₂ hB := by
    rw [CechProximity.rel_discrete_iff] at hB ⊢
    obtain ⟨r, hr₁, hr₂⟩ := hB
    exact ⟨-r, ⟨r, hr₁, rfl⟩, ⟨r, hr₂, rfl⟩⟩

/-- Pointwise evaluation of `antipodalProximalGroupEquiv`. -/
@[simp, grind =]
lemma antipodalProximalGroupEquiv_apply (x : ℝ) :
    antipodalProximalGroupEquiv.toAddEquiv x = -x := rfl

/-- Pointwise inverse evaluation of `antipodalProximalGroupEquiv`. -/
@[simp, grind =]
lemma antipodalProximalGroupEquiv_invFun (x : ℝ) :
    antipodalProximalGroupEquiv.symm x = -x := rfl

/-- **Theorem 3.12**: let $\eta : G_1 \to^* G_2$ be a group homomorphism between two proximal
groups $(G_1, \zeta_1)$ and $(G_2, \zeta_2)$ whose nonempty subsets satisfy the invertible
subset property. If $B_1\,\zeta_1\,\{1\} \implies \eta(B_1)\,\zeta_2\,\{1\}$ for all
$B_1 \subseteq G_1$, then $\eta$ is a homomorphism of proximal groups. -/
theorem theorem3_12_hom_of_rel_one {G₁ : Type*} {G₂ : Type*} [Group G₁] [Group G₂]
    {ζ₁ : CechProximity G₁} {ζ₂ : CechProximity G₂}
    (hG₁ : ζ₁.IsProximalGroup) (hG₂ : ζ₂.IsProximalGroup)
    (hinv₁ : ∀ B : Set G₁, B.Nonempty → HasInvertibleSubset B)
    (hinv₂ : ∀ B : Set G₂, B.Nonempty → HasInvertibleSubset B)
    (η : G₁ →* G₂)
    (h1 : ∀ B₁ : Set G₁, ζ₁.Rel B₁ {1} → ζ₂.Rel (η '' B₁) {1}) :
    IsProximalGroupHom ζ₁ ζ₂ η := by
  intro B₁ B₂ hB
  obtain ⟨_, ⟨x₂, hx₂⟩⟩ := ζ₁.nonempty_of_rel hB
  have hB₂_inv : ζ₁.Rel B₂⁻¹ B₂⁻¹ :=
    (ζ₁.rel_singleton_self x₂⁻¹).mono
      (Set.singleton_subset_iff.mpr (Set.inv_mem_inv.mpr hx₂))
      (Set.singleton_subset_iff.mpr (Set.inv_mem_inv.mpr hx₂))
  have hrel₁ : ζ₁.Rel (B₁ * B₂⁻¹) {1} := by
    have h := hG₁.rel_mul hB hB₂_inv
    rwa [(hinv₁ B₂ ⟨x₂, hx₂⟩).1] at h
  have hrel₂ : ζ₂.Rel ((η '' B₁) * (η '' B₂)⁻¹) {1} := by
    have h := h1 (B₁ * B₂⁻¹) hrel₁
    have himg : η '' (B₁ * B₂⁻¹) = (η '' B₁) * (η '' B₂)⁻¹ := by
      rw [Set.image_mul η, Set.image_inv η]
    rwa [himg] at h
  have hself : ζ₂.Rel (η '' B₂) (η '' B₂) :=
    (ζ₂.rel_singleton_self (η x₂)).mono
      (Set.singleton_subset_iff.mpr ⟨x₂, hx₂, rfl⟩)
      (Set.singleton_subset_iff.mpr ⟨x₂, hx₂, rfl⟩)
  have hmul := hG₂.rel_mul hrel₂ hself
  rw [mul_assoc, (hinv₂ (η '' B₂) ⟨η x₂, ⟨x₂, hx₂, rfl⟩⟩).2,
    Set.mul_singleton, Set.singleton_mul] at hmul
  simpa only [mul_one, one_mul, Set.image_id'] using hmul

end Morphisms

/-! ### Proposition 3.13: Isomorphism Theorems for Proximal Groups -/

section Proposition3_13

/-- The Euclidean metric proximity on $\mathbb{R}$ viewed as a Čech proximity. -/
@[expose]
def realMetricProximity : CechProximity ℝ :=
  (EfremovicProximity.ofPseudoEMetricSpace ℝ).toCechProximity

private lemma realMetricProximity_rel_iff {A B : Set ℝ} :
    realMetricProximity.Rel A B ↔ (⨅ x ∈ A, ⨅ y ∈ B, edist x y) = 0 := by
  rw [realMetricProximity, EfremovicProximity.rel_toCechProximity_iff,
    EfremovicProximity.rel_ofPseudoEMetricSpace_iff]

/-- **Proposition 3.13 (i)**: the First Isomorphism Theorem fails for proximal groups. The
identity homomorphism $\mathrm{id} : (\mathbb{R}, \delta_{\mathrm{disc}}, +) \to
(\mathbb{R}, \delta_{\mathrm{metric}}, +)$ is a surjective proximal group homomorphism with
trivial kernel, yet no proximal group isomorphism exists between
$(\mathbb{R}, \delta_{\mathrm{disc}})$ and $(\mathbb{R}, \delta_{\mathrm{metric}})$. -/
theorem proposition3_13_i_first_iso_fails :
    IsAddProximalGroupHom (CechProximity.discrete ℝ) realMetricProximity (AddMonoidHom.id ℝ) ∧
      Function.Surjective (AddMonoidHom.id ℝ) ∧
      (AddMonoidHom.id ℝ).ker = ⊥ ∧
      IsEmpty (AddProximalGroupEquiv (CechProximity.discrete ℝ) realMetricProximity) := by
  refine ⟨fun A B hAB ↦ ?_, Function.surjective_id, AddMonoidHom.ker_id, ⟨fun e ↦ ?_⟩⟩
  · rw [CechProximity.rel_discrete_iff] at hAB
    obtain ⟨x, hxA, hxB⟩ := hAB
    exact realMetricProximity.rel_of_inter_nonempty ⟨x, ⟨x, hxA, rfl⟩, ⟨x, hxB, rfl⟩⟩
  · let A : Set ℝ := Set.range fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)
    let B : Set ℝ := {0}
    have hAB : realMetricProximity.Rel A B := by
      rw [realMetricProximity_rel_iff]
      apply le_antisymm _ zero_le
      have hbound : ∀ n : ℕ,
          (⨅ x ∈ A, ⨅ y ∈ B, edist x y) ≤ ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1)) := by
        intro n
        have hn_mem : (1 : ℝ) / ((n : ℝ) + 1) ∈ A := ⟨n, rfl⟩
        calc (⨅ x ∈ A, ⨅ y ∈ B, edist x y)
            ≤ ⨅ y ∈ B, edist ((1 : ℝ) / ((n : ℝ) + 1)) y := iInf₂_le _ hn_mem
          _ ≤ edist ((1 : ℝ) / ((n : ℝ) + 1)) 0 := iInf₂_le (0 : ℝ) (by simp [B])
          _ = ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1)) := by
              rw [edist_dist, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      have hne_top : (⨅ x ∈ A, ⨅ y ∈ B, edist x y) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound 0)
      have hle0 : (⨅ x ∈ A, ⨅ y ∈ B, edist x y).toReal ≤ 0 := by
        by_contra hpos
        push Not at hpos
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (⨅ x ∈ A, ⨅ y ∈ B, edist x y).toReal)
        have hle : (⨅ x ∈ A, ⨅ y ∈ B, edist x y).toReal ≤ (1 : ℝ) / ((n : ℝ) + 1) := by
          have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound n)
          rwa [ENNReal.toReal_ofReal (by positivity)] at h
        have hlt : (1 : ℝ) / ((n : ℝ) + 1) < (⨅ x ∈ A, ⨅ y ∈ B, edist x y).toReal := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : 1 < (n : ℝ) * (⨅ x ∈ A, ⨅ y ∈ B, edist x y).toReal :=
            (div_lt_iff₀ hpos).mp hn
          nlinarith
        linarith
      rw [← ENNReal.ofReal_toReal hne_top]
      exact le_of_eq (ENNReal.ofReal_eq_zero.mpr hle0)
    have hdisc := e.proximalContinuous_invFun hAB
    rw [CechProximity.rel_discrete_iff] at hdisc
    obtain ⟨z, ⟨_, ⟨n, rfl⟩, hzn⟩, ⟨_, rfl, hz0⟩⟩ := hdisc
    have heq : (1 : ℝ) / ((n : ℝ) + 1) = 0 := e.toAddEquiv.symm.injective (hzn.trans hz0.symm)
    have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    linarith

/-- **Proposition 3.13 (ii) literal-set remark**: in the paper's proof of Proposition 3.13 (ii),
the set $\{2 s \mid s \in \mathbb{R} \setminus \mathbb{Q}\}$ does not contain $0$, so it is not
an additive subgroup of $\mathbb{R}$. -/
theorem proposition3_13_ii_literal_set_not_subgroup :
    (0 : ℝ) ∉ {x : ℝ | ∃ s : ℝ, Irrational s ∧ x = 2 * s} ∧
      ¬ ∃ H : AddSubgroup ℝ, (H : Set ℝ) = {x : ℝ | ∃ s : ℝ, Irrational s ∧ x = 2 * s} := by
  have h0 : (0 : ℝ) ∉ {x : ℝ | ∃ s : ℝ, Irrational s ∧ x = 2 * s} := by
    rintro ⟨s, hs, h2s⟩
    have hs0 : s = 0 := by linarith
    subst hs0
    exact not_irrational_zero hs
  refine ⟨h0, ?_⟩
  rintro ⟨H, hH⟩
  have hmem : (0 : ℝ) ∈ (H : Set ℝ) := H.zero_mem
  rw [hH] at hmem
  exact h0 hmem

private lemma irrational_sqrt_two_mul_int_ne_int {a b : ℤ} (ha : a ≠ 0) :
    (a : ℝ) * Real.sqrt 2 ≠ (b : ℝ) := by
  intro heq
  apply irrational_sqrt_two
  refine ⟨(b : ℚ) / (a : ℚ), ?_⟩
  push_cast
  have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  rw [div_eq_iff haR, mul_comm]
  exact heq.symm

private lemma exists_small_zmultiples_sqrt_two {ε : ℝ} (hε : 0 < ε) :
    ∃ d ∈ AddSubgroup.zmultiples (Real.sqrt 2) ⊔ AddSubgroup.zmultiples (1 : ℝ),
      0 < d ∧ d < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    simp only [Nat.cast_zero] at hN
    linarith [show (0 : ℝ) < 1 / ε by positivity]
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let f : Fin (N + 1) → Fin N := fun k ↦
    ⟨⌊Int.fract ((k : ℝ) * Real.sqrt 2) * (N : ℝ)⌋₊, by
      rw [Nat.floor_lt' (by positivity)]
      nlinarith [Int.fract_lt_one ((k : ℝ) * Real.sqrt 2)]⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by
    simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hfl_eq :
      ⌊Int.fract ((i : ℝ) * Real.sqrt 2) * (N : ℝ)⌋₊ =
        ⌊Int.fract ((j : ℝ) * Real.sqrt 2) * (N : ℝ)⌋₊ :=
    congrArg Fin.val hfeq
  set αi : ℝ := Int.fract ((i : ℝ) * Real.sqrt 2)
  set αj : ℝ := Int.fract ((j : ℝ) * Real.sqrt 2)
  have hαi_nn : 0 ≤ αi * (N : ℝ) := mul_nonneg (Int.fract_nonneg _) hNR_pos.le
  have hαj_nn : 0 ≤ αj * (N : ℝ) := mul_nonneg (Int.fract_nonneg _) hNR_pos.le
  have hi_ge : (⌊αi * (N : ℝ)⌋₊ : ℝ) ≤ αi * (N : ℝ) := Nat.floor_le hαi_nn
  have hi_lt : αi * (N : ℝ) < (⌊αi * (N : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj_ge : (⌊αj * (N : ℝ)⌋₊ : ℝ) ≤ αj * (N : ℝ) := Nat.floor_le hαj_nn
  have hj_lt : αj * (N : ℝ) < (⌊αj * (N : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [← hfl_eq] at hj_ge hj_lt
  have hdiff_ne : αi - αj ≠ 0 := by
    intro h0
    have hαeq : αi = αj := sub_eq_zero.mp h0
    simp only [αi, αj, Int.fract] at hαeq
    have hijZ : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := by
      intro hsub
      exact hij (Fin.ext (Nat.cast_injective (sub_eq_zero.mp hsub)))
    apply irrational_sqrt_two_mul_int_ne_int (a := ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ))
      (b := ⌊(i : ℝ) * Real.sqrt 2⌋ - ⌊(j : ℝ) * Real.sqrt 2⌋) hijZ
    push_cast
    linarith
  have hmem_sup :
      αi - αj ∈ AddSubgroup.zmultiples (Real.sqrt 2) ⊔ AddSubgroup.zmultiples (1 : ℝ) := by
    have heq :
        αi - αj =
          (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) • Real.sqrt 2 +
            (⌊(j : ℝ) * Real.sqrt 2⌋ - ⌊(i : ℝ) * Real.sqrt 2⌋) • (1 : ℝ) := by
      simp only [αi, αj, Int.fract, zsmul_eq_mul, Int.cast_sub, Int.cast_natCast, mul_one]
      ring
    rw [heq]
    exact AddSubgroup.add_mem_sup
      (AddSubgroup.zsmul_mem_zmultiples _ _)
      (AddSubgroup.zsmul_mem_zmultiples _ _)
  have hlt_eps : |αi - αj| < ε := by
    have hmul_lt : |αi - αj| * (N : ℝ) < 1 := by
      rw [← abs_of_pos hNR_pos, ← abs_mul, abs_lt]
      constructor <;> nlinarith
    have h1 : |αi - αj| < 1 / (N : ℝ) := (lt_div_iff₀ hNR_pos).mpr hmul_lt
    have h2 : 1 / (N : ℝ) < ε := (div_lt_comm₀ hε hNR_pos).mp hN
    linarith
  rcases lt_or_gt_of_ne hdiff_ne with hneg | hpos
  · refine ⟨-(αi - αj), AddSubgroup.neg_mem _ hmem_sup, neg_pos.mpr hneg, ?_⟩
    rwa [abs_of_neg hneg] at hlt_eps
  · refine ⟨αi - αj, hmem_sup, hpos, ?_⟩
    rwa [abs_of_pos hpos] at hlt_eps

/-- **Proposition 3.13 (ii)**: the Second Isomorphism Theorem fails for proximal groups. Taking
$H_1 = \mathbb{Z}\sqrt{2}$ and $N_1 = \mathbb{Z}$ inside
$(\mathbb{R}, \delta_{\mathrm{metric}}, +)$,
we have $H_1 \cap N_1 = \{0\}$ and $H_1 / (H_1 \cap N_1)$ carries the discrete proximity,
whereas $(H_1 + N_1) / N_1$ is non-discrete, so no proximal equivalence exists between them. -/
theorem proposition3_13_ii_second_iso_fails :
    let H₁ : AddSubgroup ℝ := AddSubgroup.zmultiples (Real.sqrt 2)
    let N₁ : AddSubgroup ℝ := AddSubgroup.zmultiples (1 : ℝ)
    let HN : AddSubgroup ℝ := H₁ ⊔ N₁
    let ζH : CechProximity H₁ := realMetricProximity.comap (Subtype.val : H₁ → ℝ)
    let ζHN : CechProximity HN := realMetricProximity.comap (Subtype.val : HN → ℝ)
    H₁ ⊓ N₁ = ⊥ ∧
      ζH.quotient (QuotientAddGroup.mk_surjective (s := N₁.addSubgroupOf H₁)) =
        CechProximity.discrete (H₁ ⧸ (N₁.addSubgroupOf H₁)) ∧
      IsEmpty
        (ProximalEquiv
          (ζHN.quotient (QuotientAddGroup.mk_surjective (s := N₁.addSubgroupOf HN)))
          (ζH.quotient (QuotientAddGroup.mk_surjective (s := N₁.addSubgroupOf H₁)))) := by
  intro H₁ N₁ HN ζH ζHN
  have hdisj : H₁ ⊓ N₁ = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    rw [AddSubgroup.mem_bot]
    simp only [zsmul_eq_mul, mul_one] at ha hb
    by_cases ha0 : a = 0
    · subst ha0
      simpa using ha.symm
    · exfalso
      exact irrational_sqrt_two_mul_int_ne_int ha0 (ha.trans hb.symm)
  have hζH_disc : ζH = CechProximity.discrete H₁ := by
    ext A B
    rw [CechProximity.rel_discrete_iff]
    refine ⟨fun hAB ↦ ?_, fun ⟨x, hxA, hxB⟩ ↦ ?_⟩
    · rw [CechProximity.rel_comap_iff, realMetricProximity_rel_iff] at hAB
      by_contra hnot
      rw [Set.not_nonempty_iff_eq_empty] at hnot
      have hge : ENNReal.ofReal (Real.sqrt 2) ≤
          ⨅ x ∈ (Subtype.val : H₁ → ℝ) '' A, ⨅ y ∈ (Subtype.val : H₁ → ℝ) '' B, edist x y := by
        refine le_iInf fun x ↦ le_iInf fun ⟨a, haA, hax⟩ ↦
          le_iInf fun y ↦ le_iInf fun ⟨b, hbB, hby⟩ ↦ ?_
        subst hax hby
        have hab : a ≠ b := by
          intro heq
          subst heq
          have hmem : a ∈ A ∩ B := ⟨haA, hbB⟩
          rw [hnot] at hmem
          exact hmem
        have hsub_mem : (a : ℝ) - (b : ℝ) ∈ H₁ := H₁.sub_mem a.2 b.2
        obtain ⟨k, hk⟩ := hsub_mem
        simp only [zsmul_eq_mul] at hk
        have hk0 : k ≠ 0 := by
          intro hk0
          subst hk0
          simp only [Int.cast_zero, zero_mul] at hk
          exact hab (Subtype.ext (sub_eq_zero.mp hk.symm))
        have hk_ge : (1 : ℝ) ≤ |(k : ℝ)| := by
          have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
          exact_mod_cast this
        rw [edist_dist, Real.dist_eq, ← hk, abs_mul, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.sqrt_pos.mpr zero_lt_two])
      rw [hAB] at hge
      have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      have hle0 : Real.sqrt 2 ≤ 0 := by
        have h := ENNReal.toReal_mono ENNReal.zero_ne_top hge
        simpa [ENNReal.toReal_ofReal hpos.le] using h
      linarith
    · exact realMetricProximity.rel_of_inter_nonempty ⟨(x : ℝ), ⟨x, hxA, rfl⟩, ⟨x, hxB, rfl⟩⟩
  have hquot_disc :
      ζH.quotient (QuotientAddGroup.mk_surjective (s := N₁.addSubgroupOf H₁)) =
        CechProximity.discrete (H₁ ⧸ (N₁.addSubgroupOf H₁)) := by
    rw [hζH_disc]
    ext U V
    rw [CechProximity.rel_quotient_iff, CechProximity.rel_discrete_iff,
      CechProximity.rel_discrete_iff]
    refine ⟨fun ⟨x, hxU, hxV⟩ ↦ ⟨QuotientAddGroup.mk x, hxU, hxV⟩, fun ⟨q, hqU, hqV⟩ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective (s := N₁.addSubgroupOf H₁) q
    exact ⟨x, hqU, hqV⟩
  refine ⟨hdisj, hquot_disc, ⟨fun e ↦ ?_⟩⟩
  let Q := HN ⧸ (N₁.addSubgroupOf HN)
  let U : Set Q := {q : Q | q ≠ 0}
  let V : Set Q := {0}
  have hUV :
      (ζHN.quotient (QuotientAddGroup.mk_surjective (s := N₁.addSubgroupOf HN))).Rel U V := by
    rw [CechProximity.rel_quotient_iff, CechProximity.rel_comap_iff, realMetricProximity_rel_iff]
    apply le_antisymm _ zero_le
    have hbound : ∀ ε : ℝ, 0 < ε →
        (⨅ x ∈ (Subtype.val : HN → ℝ) '' (QuotientAddGroup.mk ⁻¹' U),
          ⨅ y ∈ (Subtype.val : HN → ℝ) '' (QuotientAddGroup.mk ⁻¹' V), edist x y) ≤
          ENNReal.ofReal ε := by
      intro ε hε
      obtain ⟨d, hd_mem, hd_pos, hd_lt⟩ :=
        exists_small_zmultiples_sqrt_two (lt_min hε zero_lt_one)
      have hd_lt_eps : d < ε := lt_of_lt_of_le hd_lt (min_le_left _ _)
      have hd_lt_one : d < 1 := lt_of_lt_of_le hd_lt (min_le_right _ _)
      have hd_not_N₁ : d ∉ N₁ := by
        rintro ⟨k, hk⟩
        simp only [zsmul_eq_mul, mul_one] at hk
        rcases le_or_gt k 0 with hk_le | hk_ge
        · have : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk_le
          linarith
        · have : (1 : ℤ) ≤ k := hk_ge
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
          linarith
      have hdU : d ∈ (Subtype.val : HN → ℝ) '' (QuotientAddGroup.mk ⁻¹' U) := by
        refine ⟨⟨d, hd_mem⟩, ?_, rfl⟩
        intro h0
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
        exact hd_not_N₁ h0
      have h0V : (0 : ℝ) ∈ (Subtype.val : HN → ℝ) '' (QuotientAddGroup.mk ⁻¹' V) := by
        refine ⟨0, ?_, rfl⟩
        simp [V]
      calc
        (⨅ x ∈ (Subtype.val : HN → ℝ) '' (QuotientAddGroup.mk ⁻¹' U),
          ⨅ y ∈ (Subtype.val : HN → ℝ) '' (QuotientAddGroup.mk ⁻¹' V), edist x y)
            ≤ ⨅ y ∈ (Subtype.val : HN → ℝ) '' (QuotientAddGroup.mk ⁻¹' V), edist d y :=
              iInf₂_le d hdU
        _ ≤ edist d (0 : ℝ) := iInf₂_le (0 : ℝ) h0V
        _ = ENNReal.ofReal d := by
              rw [edist_dist, Real.dist_eq, sub_zero, abs_of_pos hd_pos]
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hd_lt_eps.le
    have hne_top :
        (⨅ x ∈ (Subtype.val : HN → ℝ) '' (QuotientAddGroup.mk ⁻¹' U),
          ⨅ y ∈ (Subtype.val : HN → ℝ) '' (QuotientAddGroup.mk ⁻¹' V), edist x y) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound 1 zero_lt_one)
    have hle0 :
        (⨅ x ∈ (Subtype.val : HN → ℝ) '' (QuotientAddGroup.mk ⁻¹' U),
          ⨅ y ∈ (Subtype.val : HN → ℝ) '' (QuotientAddGroup.mk ⁻¹' V), edist x y).toReal ≤ 0 := by
      by_contra hpos
      push Not at hpos
      set r := (⨅ x ∈ (Subtype.val : HN → ℝ) '' (QuotientAddGroup.mk ⁻¹' U),
        ⨅ y ∈ (Subtype.val : HN → ℝ) '' (QuotientAddGroup.mk ⁻¹' V), edist x y).toReal
      have hr_le : r ≤ r / 2 := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound (r / 2) (half_pos hpos))
        rwa [ENNReal.toReal_ofReal (half_pos hpos).le] at h
      linarith
    rw [← ENNReal.ofReal_toReal hne_top]
    exact le_of_eq (ENNReal.ofReal_eq_zero.mpr hle0)
  have heU : (CechProximity.discrete (H₁ ⧸ (N₁.addSubgroupOf H₁))).Rel (e '' U) (e '' V) := by
    simpa only [hquot_disc] using e.isProximalContinuous hUV
  rw [CechProximity.rel_discrete_iff] at heU
  obtain ⟨z, ⟨u, huU, hzu⟩, ⟨v, hvV, hzv⟩⟩ := heU
  have huv : u = v := e.injective (hzu.trans hzv.symm)
  subst huv
  rw [Set.mem_singleton_iff] at hvV
  exact huU hvV

/-- **Proposition 3.13 (iii)**: the Third Isomorphism Theorem holds for proximal groups. For
normal subgroups $N \le K$ of a proximal group $(G, \zeta)$, the canonical group isomorphism
$(G / N) / (K / N) \simeq^* G / K$ is an isomorphism of proximal groups. -/
@[expose]
def proposition3_13_iii_third_iso {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : ζ.IsProximalGroup) (N K : Subgroup G) [N.Normal] [K.Normal] (hNK : N ≤ K) :
    ProximalGroupEquiv
      ((ζ.quotient (QuotientGroup.mk_surjective (s := N))).quotient
        (QuotientGroup.mk_surjective (s := K.map (QuotientGroup.mk' N))))
      (ζ.quotient (QuotientGroup.mk_surjective (s := K))) where
  toMulEquiv := QuotientGroup.quotientQuotientEquivQuotient N K hNK
  proximalContinuous_toFun :=
    (hG.quotientQuotientProximalEquiv N K hNK).proximalContinuous_toFun
  proximalContinuous_invFun :=
    (hG.quotientQuotientProximalEquiv N K hNK).proximalContinuous_invFun

/-- Pointwise evaluation of `proposition3_13_iii_third_iso`. -/
@[simp, grind =]
lemma proposition3_13_iii_third_iso_apply {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : ζ.IsProximalGroup) (N K : Subgroup G) [N.Normal] [K.Normal] (hNK : N ≤ K)
    (x : (G ⧸ N) ⧸ K.map (QuotientGroup.mk' N)) :
    (proposition3_13_iii_third_iso hG N K hNK).toMulEquiv x =
      QuotientGroup.quotientQuotientEquivQuotient N K hNK x := rfl

/-- Pointwise inverse evaluation of `proposition3_13_iii_third_iso`. -/
@[simp, grind =]
lemma proposition3_13_iii_third_iso_symm_apply {G : Type*} [Group G] {ζ : CechProximity G}
    (hG : ζ.IsProximalGroup) (N K : Subgroup G) [N.Normal] [K.Normal] (hNK : N ≤ K)
    (y : G ⧸ K) :
    (proposition3_13_iii_third_iso hG N K hNK).symm y =
      (QuotientGroup.quotientQuotientEquivQuotient N K hNK).symm y := rfl

end Proposition3_13

/-! ### Theorem 3.14: Hausdorff Topological Group Characterization -/

section Theorem3_14

/-- **Theorem 3.14**: in an Efremovič proximal group $(G, \delta)$, the induced topological
group $(G, \tau_\delta)$ is Hausdorff ($T_2$) if and only if $\{1\}\,\delta\,\{y\} \implies
y = 1$ (equivalently $\{y\} = \{1\}$) for all $y \in G$. -/
@[to_additive theorem3_14_add_t2_iff
/-- **Theorem 3.14 (additive)**: in an additive Efremovič proximal group $(G, \delta)$, the
induced additive topological group $(G, \tau_\delta)$ is Hausdorff ($T_2$) if and only if
$\{0\}\,\delta\,\{y\} \implies y = 0$ for all $y \in G$. -/]
theorem theorem3_14_t2_iff {G : Type*} [Group G] {δ : EfremovicProximity G}
    (hG : δ.toCechProximity.IsProximalGroup) :
    @T2Space G δ.toTopologicalSpace ↔ ∀ y : G, δ.Rel {1} {y} → y = 1 :=
  hG.t2Space_iff_rel_singleton_one

/-- **Remark following Theorem 3.14**: in the topological group $(G, \tau_\delta)$ induced by
an Efremovič proximal group $(G, \delta)$, the separation axioms $T_0$, $T_1$, and $T_2$
coincide and are each equivalent to $\{1\}\,\delta\,\{y\} \implies y = 1$. -/
@[to_additive theorem3_14_add_t0_t1_t2_iff
/-- **Remark following Theorem 3.14 (additive)**: in the additive topological group
$(G, \tau_\delta)$ induced by an additive Efremovič proximal group $(G, \delta)$, the
separation axioms $T_0$, $T_1$, and $T_2$ coincide and are each equivalent to
$\{0\}\,\delta\,\{y\} \implies y = 0$. -/]
theorem theorem3_14_t0_t1_t2_iff {G : Type*} [Group G] {δ : EfremovicProximity G}
    (hG : δ.toCechProximity.IsProximalGroup) :
    (@T0Space G δ.toTopologicalSpace ↔ @T1Space G δ.toTopologicalSpace) ∧
      (@T1Space G δ.toTopologicalSpace ↔ @T2Space G δ.toTopologicalSpace) ∧
      (@T2Space G δ.toTopologicalSpace ↔ ∀ y : G, δ.Rel {1} {y} → y = 1) := by
  let _ : TopologicalSpace G := δ.toTopologicalSpace
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  refine ⟨⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩,
    ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩,
    hG.t2Space_iff_rel_singleton_one⟩

/-- **Clarification for Theorem 3.14**: the paper states Theorem 3.14 for arbitrary subsets
$B_1 \subseteq G$ (`\{e\} \delta B_1 \implies B_1 = \{e\}`), which fails in every nontrivial
proximal group (including the discrete Hausdorff group $\mathbb{Z}/2\mathbb{Z}$, where
$\{0\}\,\delta\,\{0, 1\}$ holds by intersection while $\{0, 1\} \neq \{0\}$) and requires
restricting $B_1$ to singletons $\{y\}$. -/
theorem theorem3_14_arbitrary_subset_counterexample :
    let δ : EfremovicProximity (ZMod 2) := EfremovicProximity.discrete (ZMod 2)
    δ.toCechProximity.IsAddProximalGroup ∧
      @T2Space (ZMod 2) δ.toTopologicalSpace ∧
      δ.Rel ({0} : Set (ZMod 2)) ({0, 1} : Set (ZMod 2)) ∧
      ({0, 1} : Set (ZMod 2)) ≠ ({0} : Set (ZMod 2)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [EfremovicProximity.toCechProximity_discrete]
    exact CechProximity.IsAddProximalGroup.discrete (ZMod 2)
  · rw [EfremovicProximity.toTopologicalSpace_discrete]
    exact @DiscreteTopology.toT2Space (ZMod 2) ⊥ (@DiscreteTopology.mk (ZMod 2) ⊥ rfl)
  · rw [EfremovicProximity.rel_discrete_iff]
    exact ⟨0, by simp, by simp⟩
  · intro h
    have h1 : (1 : ZMod 2) ∈ ({0, 1} : Set (ZMod 2)) := by simp
    rw [h, Set.mem_singleton_iff] at h1
    exact one_ne_zero h1

end Theorem3_14

end Papers.arxiv_2309_00634
