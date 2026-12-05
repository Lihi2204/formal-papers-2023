module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Estevan Muguerza, "A new approach on
   distributed systems: orderings and representability", arXiv:2306.16888 (v1),
   https://arxiv.org/abs/2306.16888. Original paper copyright (c) 2023 Asier Estevan Muguerza,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Order.Interval.BiorderDensity
public import Papers.arxiv_2306_16888.ProcessDefs

/-!
# Lower and Upper Communication Operators (`arXiv:2306.16888v1`)

This module develops the lower and upper inter-process communication operators
$\underline{\mathrm{op}}$ and $\overline{\mathrm{op}}$ of Section 4 of Asier
Estevan Muguerza, *A new approach on distributed systems: orderings and representability*
(`arXiv:2306.16888v1`), proved under standard Lean axioms:

1. **Operator definitions and min/max attainment**: the infimum and supremum transfer operators
   `lowerCommOp` ($\inf \emptyset = 1$) and `upperCommOp` ($\sup \emptyset = 0$), together with
   least/greatest contour attainment on linearly ordered processes under `IsCommunication`
   (`exists_isLeast_commClosure_of_isCommunication`,
   `exists_isGreatest_commClosure_of_isCommunication`,
   `exists_commClosure_and_lowerCommOp_eq`, `exists_commClosure_and_upperCommOp_eq`).
2. **Monotonicity, $\le$-biorder representations, and trace invariance**: `[0, 1]`-range
   preservation, monotonicity (`monotone_lowerCommOp`, `monotone_upperCommOp`), forward weak
   inequalities for all `[0, 1]`-valued scales (`lowerCommOp_le_of_commClosure`,
   `le_upperCommOp_of_commClosure`), constant-map counterexamples refuting the converse
   $\le$-representation under weak monotonicity (`not_representsBiorderLe_lowerCommOp_const`,
   `not_representsBiorderLe_upperCommOp_const`), sharp repaired $\le$-biorder representations under
   strict monotonicity (`representsBiorderLe_lowerCommOp`, `representsBiorderLe_upperCommOp`), and
   trace-indifference invariance (`lowerCommOp_eq_of_leftTraceEquiv`,
   `upperCommOp_eq_of_rightTraceEquiv`).
3. **Iterated step operators and non-preservation of strict monotonicity**: process-indexed step
   operators `lineLowerStep` and `lineUpperStep`, iterated `[0, 1]`-range, monotonicity, and
   forward $\le$-bounds (`iterate_lineLowerStep_mem_Icc`, `monotone_iterate_lineLowerStep`,
   `iterate_lineLowerStep_le_of_commClosure`, `iterate_lineUpperStep_mem_Icc`,
   `monotone_iterate_lineUpperStep`, `le_iterate_lineUpperStep_of_commClosure`), counterexample for
   the converse $\le$-representation after two iterations
   (`not_representsBiorderLe_iterate_two_lowerCommOp`), and witnesses that neither
   `lowerCommOp` nor `upperCommOp` preserves `StrictMono`
   (`exists_strictMono_not_strictMono_lowerCommOp`,
   `exists_strictMono_not_strictMono_upperCommOp`).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2306_16888`:
- `lowerCommOp`, `upperCommOp`, `exists_isLeast_commClosure_of_isCommunication`,
  `exists_isGreatest_commClosure_of_isCommunication`, `exists_commClosure_and_lowerCommOp_eq`,
  `exists_commClosure_and_upperCommOp_eq`.
- `lowerCommOp_mem_Icc`, `upperCommOp_mem_Icc`, `monotone_lowerCommOp`, `monotone_upperCommOp`,
  `lowerCommOp_le_of_commClosure`, `le_upperCommOp_of_commClosure`,
  `not_representsBiorderLe_lowerCommOp_const`, `not_representsBiorderLe_upperCommOp_const`,
  `representsBiorderLe_lowerCommOp`, `representsBiorderLe_upperCommOp`,
  `lowerCommOp_eq_of_leftTraceEquiv`, `upperCommOp_eq_of_rightTraceEquiv`.
- `lineLowerStep`, `lineUpperStep`, `monotone_iterate_lineLowerStep`,
  `monotone_iterate_lineUpperStep`, `iterate_lineLowerStep_le_of_commClosure`,
  `le_iterate_lineUpperStep_of_commClosure`,
  `not_representsBiorderLe_iterate_two_lowerCommOp`,
  `exists_strictMono_not_strictMono_lowerCommOp`,
  `exists_strictMono_not_strictMono_upperCommOp`.

## Source correspondence

Makes explicit the communication-operator definitions, remarks, and proposition of Section 4 of
`arxiv.tex` (`arXiv:2306.16888v1`):
- Definition 21 & Remark 22(1)--(2) (`\label{defoperator}`, lines 1400--1421):
  `lowerCommOp`, `upperCommOp`, `exists_isLeast_commClosure_of_isCommunication`,
  `exists_isGreatest_commClosure_of_isCommunication`, `exists_commClosure_and_lowerCommOp_eq`,
  `exists_commClosure_and_upperCommOp_eq`.
- Proposition 21(i)--(iii) (`\label{Poppro}`, lines 1424--1452): `monotone_lowerCommOp`,
  `monotone_upperCommOp`, `lowerCommOp_le_of_commClosure`, `le_upperCommOp_of_commClosure`,
  `not_representsBiorderLe_lowerCommOp_const`, `not_representsBiorderLe_upperCommOp_const`,
  `representsBiorderLe_lowerCommOp`, `representsBiorderLe_upperCommOp`,
  `lowerCommOp_eq_of_leftTraceEquiv`, `upperCommOp_eq_of_rightTraceEquiv`.
- Remark 22(1)--(2) (`\label{Rop}`, lines 1457--1473): `lineLowerStep`, `lineUpperStep`,
  `iterate_lineLowerStep_mem_Icc`, `monotone_iterate_lineLowerStep`,
  `iterate_lineLowerStep_le_of_commClosure`, `iterate_lineUpperStep_mem_Icc`,
  `monotone_iterate_lineUpperStep`, `le_iterate_lineUpperStep_of_commClosure`,
  `not_representsBiorderLe_iterate_two_lowerCommOp`,
  `exists_strictMono_not_strictMono_lowerCommOp`,
  `exists_strictMono_not_strictMono_upperCommOp`.

## Formalization Notes

Statement discrepancies in `arXiv:2306.16888v1` Section 4 are
recorded with concrete finite counterexamples satisfying all standing assumptions and sharp
repaired theorems:
- **Proposition 21(ii) (`\label{Poppro}`, lines 1424--1452) and Remark 22(1) (`\label{Rop}`, lines
  1461--1467)**:
  - Proposition 21(ii) asserts that for weakly increasing $(0, 1)$-valued maps $u, v$,
    $(\underline{\mathrm{op}}(v), v)$ and $(u, \overline{\mathrm{op}}(u))$ represent
    $\overline{\mathcal{P}}$ with respect to $\le$. While the forward weak inequalities hold for
    all $[0, 1]$-valued functions (`lowerCommOp_le_of_commClosure`,
    `le_upperCommOp_of_commClosure`) and suffice for the line-aggregation sum in Theorem 22, the
    reverse implications fail for constant $(0, 1)$-valued maps
    (`not_representsBiorderLe_lowerCommOp_const`, `not_representsBiorderLe_upperCommOp_const`) and
    hold sharply when $v$ (respectively $u$) is strictly monotone
    (`representsBiorderLe_lowerCommOp`, `representsBiorderLe_upperCommOp`).
  - Likewise, in Remark 22(1), monotonicity and the forward $\le$-inequality iterate to all powers
    $\underline{\mathrm{op}}^k$ and $\overline{\mathrm{op}}^k$, whereas the reverse
    $\le$-implication need not persist to $\underline{\mathrm{op}}^2(v)$ even when $v$ is strictly
    monotone into $(0, 1)$, since $\underline{\mathrm{op}}(v)$ can attain the empty-contour value
    $1$ or lose strict monotonicity (`not_representsBiorderLe_iterate_two_lowerCommOp`).
-/

public section

namespace Papers.arxiv_2306_16888

open Order

section LowerAndUpperOperators

/-- The *lower operator* $\underline{\mathrm{op}}_Q(v) : X_1 \to \mathbb{R}$ associated to a
relation $Q : X_1 \to X_2 \to \mathrm{Prop}$ and a scale $v : X_2 \to \mathbb{R}$, taking the
infimum $\inf \{v(y) \mid x \mathrel{\overline{Q}} y\}$ when nonempty and $1$ when empty. -/
noncomputable def lowerCommOp {X₁ X₂ : Type*} [Preorder X₁] [Preorder X₂]
    (Q : X₁ → X₂ → Prop) (v : X₂ → ℝ) (x : X₁) : ℝ := by
  classical
  exact if {y : X₂ | commClosure Q x y}.Nonempty then
    sInf (v '' {y : X₂ | commClosure Q x y})
  else 1

theorem lowerCommOp_def {X₁ X₂ : Type*} [Preorder X₁] [Preorder X₂]
    (Q : X₁ → X₂ → Prop) (v : X₂ → ℝ) (x : X₁) :
    lowerCommOp Q v x = @ite ℝ {y : X₂ | commClosure Q x y}.Nonempty (Classical.propDecidable _)
      (sInf (v '' {y : X₂ | commClosure Q x y})) 1 := by rfl

/-- Evaluation of `lowerCommOp` when $\{y \mid x \mathrel{\overline{Q}} y\}$ is nonempty. -/
theorem lowerCommOp_of_nonempty {X₁ X₂ : Type*} [Preorder X₁] [Preorder X₂]
    {Q : X₁ → X₂ → Prop} {v : X₂ → ℝ} {x : X₁}
    (h : {y : X₂ | commClosure Q x y}.Nonempty) :
    lowerCommOp Q v x = sInf (v '' {y : X₂ | commClosure Q x y}) := by
  simp only [lowerCommOp_def, h, ↓reduceIte]

/-- Evaluation of `lowerCommOp` when $\{y \mid x \mathrel{\overline{Q}} y\}$ is empty. -/
theorem lowerCommOp_of_not_nonempty {X₁ X₂ : Type*} [Preorder X₁] [Preorder X₂]
    {Q : X₁ → X₂ → Prop} {v : X₂ → ℝ} {x : X₁}
    (h : ¬ {y : X₂ | commClosure Q x y}.Nonempty) :
    lowerCommOp Q v x = 1 := by
  simp only [lowerCommOp_def, h, ↓reduceIte]

/-- On the empty relation, `lowerCommOp` evaluates identically to $1$. -/
@[simp] theorem lowerCommOp_empty {X₁ X₂ : Type*} [Preorder X₁] [Preorder X₂]
    (v : X₂ → ℝ) (x : X₁) :
    lowerCommOp (fun _ _ ↦ False) v x = 1 := by
  refine lowerCommOp_of_not_nonempty fun ⟨_, hy⟩ ↦ ?_
  obtain ⟨_, _, _, hQ, _⟩ := commClosure_iff.mp hy
  exact hQ

/-- The *upper operator* $\overline{\mathrm{op}}_Q(u) : X_2 \to \mathbb{R}$ associated to a
relation $Q : X_1 \to X_2 \to \mathrm{Prop}$ and a scale $u : X_1 \to \mathbb{R}$, taking the
supremum $\sup \{u(y) \mid y \mathrel{\overline{Q}} x\}$ when nonempty and $0$ when empty. -/
noncomputable def upperCommOp {X₁ X₂ : Type*} [Preorder X₁] [Preorder X₂]
    (Q : X₁ → X₂ → Prop) (u : X₁ → ℝ) (x : X₂) : ℝ := by
  classical
  exact if {y : X₁ | commClosure Q y x}.Nonempty then
    sSup (u '' {y : X₁ | commClosure Q y x})
  else 0

theorem upperCommOp_def {X₁ X₂ : Type*} [Preorder X₁] [Preorder X₂]
    (Q : X₁ → X₂ → Prop) (u : X₁ → ℝ) (x : X₂) :
    upperCommOp Q u x = @ite ℝ {y : X₁ | commClosure Q y x}.Nonempty (Classical.propDecidable _)
      (sSup (u '' {y : X₁ | commClosure Q y x})) 0 := by rfl

/-- Evaluation of `upperCommOp` when $\{y \mid y \mathrel{\overline{Q}} x\}$ is nonempty. -/
theorem upperCommOp_of_nonempty {X₁ X₂ : Type*} [Preorder X₁] [Preorder X₂]
    {Q : X₁ → X₂ → Prop} {u : X₁ → ℝ} {x : X₂}
    (h : {y : X₁ | commClosure Q y x}.Nonempty) :
    upperCommOp Q u x = sSup (u '' {y : X₁ | commClosure Q y x}) := by
  simp only [upperCommOp_def, h, ↓reduceIte]

/-- Evaluation of `upperCommOp` when $\{y \mid y \mathrel{\overline{Q}} x\}$ is empty. -/
theorem upperCommOp_of_not_nonempty {X₁ X₂ : Type*} [Preorder X₁] [Preorder X₂]
    {Q : X₁ → X₂ → Prop} {u : X₁ → ℝ} {x : X₂}
    (h : ¬ {y : X₁ | commClosure Q y x}.Nonempty) :
    upperCommOp Q u x = 0 := by
  simp only [upperCommOp_def, h, ↓reduceIte]

/-- On the empty relation, `upperCommOp` evaluates identically to $0$. -/
@[simp] theorem upperCommOp_empty {X₁ X₂ : Type*} [Preorder X₁] [Preorder X₂]
    (u : X₁ → ℝ) (y : X₂) :
    upperCommOp (fun _ _ ↦ False) u y = 0 := by
  refine upperCommOp_of_not_nonempty fun ⟨_, hx⟩ ↦ ?_
  obtain ⟨_, _, _, hQ, _⟩ := commClosure_iff.mp hx
  exact hQ

/-- When $X_2$ is linearly ordered and $Q$ is a communication, every nonempty upper contour
$\{y \in X_2 \mid x \mathrel{\overline{Q}} y\}$ admits a least element in $X_2$. -/
theorem exists_isLeast_commClosure_of_isCommunication {X₁ X₂ : Type*}
    [Preorder X₁] [LinearOrder X₂] {Q : X₁ → X₂ → Prop} (hQ : IsCommunication Q) {x : X₁}
    (hne : {y : X₂ | commClosure Q x y}.Nonempty) :
    ∃ z : X₂, IsLeast {y : X₂ | commClosure Q x y} z := by
  let R : Set X₂ := {b' : X₂ | ∃ a' : X₁, x ≤ a' ∧ Q a' b'}
  have hR_fin : R.Finite := hQ.finite_commReceivers.subset fun b' ⟨a', _, hQb⟩ ↦
    mem_commReceivers_iff.mpr ⟨a', hQb⟩
  have hR_ne : R.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hne
    obtain ⟨a₀, b₀, hxa₀, hQ₀, _⟩ := commClosure_iff.mp hy₀
    exact ⟨b₀, a₀, hxa₀, hQ₀⟩
  let z : X₂ := hR_fin.toFinset.min' (hR_fin.toFinset_nonempty.mpr hR_ne)
  obtain ⟨a', hxa', hQa'z⟩ := hR_fin.mem_toFinset.mp (Finset.min'_mem _ _)
  refine ⟨z, commClosure_iff.mpr ⟨a', z, hxa', hQa'z, le_rfl⟩, fun y hy ↦ ?_⟩
  obtain ⟨a'', b'', hxa'', hQ'', hb''y⟩ := commClosure_iff.mp hy
  exact (Finset.min'_le _ b'' (hR_fin.mem_toFinset.mpr ⟨a'', hxa'', hQ''⟩)).trans hb''y

/-- When $X_1$ is linearly ordered and $Q$ is a communication, every nonempty lower contour
$\{y \in X_1 \mid y \mathrel{\overline{Q}} x\}$ admits a greatest element in $X_1$. -/
theorem exists_isGreatest_commClosure_of_isCommunication {X₁ X₂ : Type*}
    [LinearOrder X₁] [Preorder X₂] {Q : X₁ → X₂ → Prop} (hQ : IsCommunication Q) {x : X₂}
    (hne : {y : X₁ | commClosure Q y x}.Nonempty) :
    ∃ z : X₁, IsGreatest {y : X₁ | commClosure Q y x} z := by
  let S : Set X₁ := {a' : X₁ | ∃ b' : X₂, Q a' b' ∧ b' ≤ x}
  have hS_fin : S.Finite := hQ.finite_commSenders.subset fun a' ⟨b', hQa, _⟩ ↦
    mem_commSenders_iff.mpr ⟨b', hQa⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hne
    obtain ⟨a₀, b₀, _, hQ₀, hb₀x⟩ := commClosure_iff.mp hy₀
    exact ⟨a₀, b₀, hQ₀, hb₀x⟩
  let z : X₁ := hS_fin.toFinset.max' (hS_fin.toFinset_nonempty.mpr hS_ne)
  obtain ⟨b', hQzb', hb'x⟩ := hS_fin.mem_toFinset.mp (Finset.max'_mem _ _)
  refine ⟨z, commClosure_iff.mpr ⟨z, b', le_rfl, hQzb', hb'x⟩, fun y hy ↦ ?_⟩
  obtain ⟨a'', b'', hya'', hQ'', hb''x⟩ := commClosure_iff.mp hy
  exact hya''.trans (Finset.le_max' _ a'' (hS_fin.mem_toFinset.mpr ⟨b'', hQ'', hb''x⟩))

/-- Minimum attainment for `lowerCommOp`: under `IsCommunication Q` and `Monotone v` on a linearly
ordered codomain $X_2$, any nonempty contour at $x$ achieves `lowerCommOp Q v x = v z`. -/
theorem exists_commClosure_and_lowerCommOp_eq {X₁ X₂ : Type*}
    [Preorder X₁] [LinearOrder X₂] {Q : X₁ → X₂ → Prop} (hQ : IsCommunication Q)
    {v : X₂ → ℝ} (hv : Monotone v) {x : X₁} (hne : {y : X₂ | commClosure Q x y}.Nonempty) :
    ∃ z : X₂, commClosure Q x z ∧ lowerCommOp Q v x = v z := by
  obtain ⟨z, hz, hz_le⟩ := exists_isLeast_commClosure_of_isCommunication hQ hne
  refine ⟨z, hz, ?_⟩
  rw [lowerCommOp_of_nonempty hne]
  exact IsLeast.csInf_eq ⟨⟨z, hz, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hv (hz_le hy)⟩

/-- Maximum attainment for `upperCommOp`: under `IsCommunication Q` and `Monotone u` on a linearly
ordered domain $X_1$, any nonempty contour at $x$ achieves `upperCommOp Q u x = u z`. -/
theorem exists_commClosure_and_upperCommOp_eq {X₁ X₂ : Type*}
    [LinearOrder X₁] [Preorder X₂] {Q : X₁ → X₂ → Prop} (hQ : IsCommunication Q)
    {u : X₁ → ℝ} (hu : Monotone u) {x : X₂} (hne : {y : X₁ | commClosure Q y x}.Nonempty) :
    ∃ z : X₁, commClosure Q z x ∧ upperCommOp Q u x = u z := by
  obtain ⟨z, hz, hle_z⟩ := exists_isGreatest_commClosure_of_isCommunication hQ hne
  refine ⟨z, hz, ?_⟩
  rw [upperCommOp_of_nonempty hne]
  exact IsGreatest.csSup_eq ⟨⟨z, hz, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hu (hle_z hy)⟩

/-- Range preservation of `[0, 1]` under `lowerCommOp`. -/
theorem lowerCommOp_mem_Icc {X₁ X₂ : Type*} [Preorder X₁] [Preorder X₂]
    (Q : X₁ → X₂ → Prop) {v : X₂ → ℝ} (hv : ∀ y : X₂, v y ∈ Set.Icc (0 : ℝ) 1) (x : X₁) :
    lowerCommOp Q v x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hne : {y : X₂ | commClosure Q x y}.Nonempty
  · rw [lowerCommOp_of_nonempty hne]
    obtain ⟨y₀, hy₀⟩ := hne
    have hbdd : BddBelow (v '' {y : X₂ | commClosure Q x y}) :=
      ⟨0, by rintro _ ⟨y, _, rfl⟩; exact (hv y).1⟩
    exact ⟨le_csInf ⟨v y₀, y₀, hy₀, rfl⟩ (by rintro _ ⟨y, _, rfl⟩; exact (hv y).1),
      (csInf_le hbdd ⟨y₀, hy₀, rfl⟩).trans (hv y₀).2⟩
  · rw [lowerCommOp_of_not_nonempty hne]; exact ⟨zero_le_one, le_rfl⟩

/-- Range preservation of `[0, 1]` under `upperCommOp`. -/
theorem upperCommOp_mem_Icc {X₁ X₂ : Type*} [Preorder X₁] [Preorder X₂]
    (Q : X₁ → X₂ → Prop) {u : X₁ → ℝ} (hu : ∀ x : X₁, u x ∈ Set.Icc (0 : ℝ) 1) (y : X₂) :
    upperCommOp Q u y ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hne : {x : X₁ | commClosure Q x y}.Nonempty
  · rw [upperCommOp_of_nonempty hne]
    obtain ⟨x₀, hx₀⟩ := hne
    have hbdd : BddAbove (u '' {x : X₁ | commClosure Q x y}) :=
      ⟨1, by rintro _ ⟨x, _, rfl⟩; exact (hu x).2⟩
    exact ⟨(hu x₀).1.trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩),
      csSup_le ⟨u x₀, x₀, hx₀, rfl⟩ (by rintro _ ⟨x, _, rfl⟩; exact (hu x).2)⟩
  · rw [upperCommOp_of_not_nonempty hne]; exact ⟨le_rfl, zero_le_one⟩

/-- Monotonicity of `lowerCommOp Q v` whenever $v$ takes values in $[0, 1]$. -/
theorem monotone_lowerCommOp {X₁ X₂ : Type*} [Preorder X₁] [Preorder X₂]
    (Q : X₁ → X₂ → Prop) {v : X₂ → ℝ} (hv : ∀ y : X₂, v y ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (lowerCommOp Q v) := by
  intro x₁ x₂ hx
  have hsub : {y : X₂ | commClosure Q x₂ y} ⊆ {y : X₂ | commClosure Q x₁ y} :=
    fun _ hy ↦ commClosure_of_le_left hx hy
  by_cases hne₂ : {y : X₂ | commClosure Q x₂ y}.Nonempty
  · rw [lowerCommOp_of_nonempty (hne₂.mono hsub), lowerCommOp_of_nonempty hne₂]
    obtain ⟨y₀, hy₀⟩ := hne₂
    exact csInf_le_csInf ⟨0, by rintro _ ⟨y, _, rfl⟩; exact (hv y).1⟩
      ⟨v y₀, y₀, hy₀, rfl⟩ (Set.image_mono hsub)
  · rw [lowerCommOp_of_not_nonempty hne₂]; exact (lowerCommOp_mem_Icc Q hv x₁).2

/-- Monotonicity of `upperCommOp Q u` whenever $u$ takes values in $[0, 1]$. -/
theorem monotone_upperCommOp {X₁ X₂ : Type*} [Preorder X₁] [Preorder X₂]
    (Q : X₁ → X₂ → Prop) {u : X₁ → ℝ} (hu : ∀ x : X₁, u x ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (upperCommOp Q u) := by
  intro y₁ y₂ hy
  have hsub : {x : X₁ | commClosure Q x y₁} ⊆ {x : X₁ | commClosure Q x y₂} :=
    fun _ hx ↦ commClosure_of_le_right hx hy
  by_cases hne₁ : {x : X₁ | commClosure Q x y₁}.Nonempty
  · rw [upperCommOp_of_nonempty hne₁, upperCommOp_of_nonempty (hne₁.mono hsub)]
    obtain ⟨x₀, hx₀⟩ := hne₁
    exact csSup_le_csSup ⟨1, by rintro _ ⟨x, _, rfl⟩; exact (hu x).2⟩
      ⟨u x₀, x₀, hx₀, rfl⟩ (Set.image_mono hsub)
  · rw [upperCommOp_of_not_nonempty hne₁]; exact (upperCommOp_mem_Icc Q hu y₂).1

/-- Forward weak-inequality bound: if $v$ takes values in $[0, 1]$ and
$x \mathrel{\overline{Q}} y$ holds, then `lowerCommOp Q v x ≤ v y`. -/
theorem lowerCommOp_le_of_commClosure {X₁ X₂ : Type*} [Preorder X₁] [Preorder X₂]
    {Q : X₁ → X₂ → Prop} {v : X₂ → ℝ} (hv : ∀ z : X₂, v z ∈ Set.Icc (0 : ℝ) 1)
    {x : X₁} {y : X₂} (hxy : commClosure Q x y) :
    lowerCommOp Q v x ≤ v y := by
  rw [lowerCommOp_of_nonempty ⟨y, hxy⟩]
  exact csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact (hv z).1⟩ ⟨y, hxy, rfl⟩

/-- Forward weak-inequality bound: if $u$ takes values in $[0, 1]$ and
$x \mathrel{\overline{Q}} y$ holds, then `u x ≤ upperCommOp Q u y`. -/
theorem le_upperCommOp_of_commClosure {X₁ X₂ : Type*} [Preorder X₁] [Preorder X₂]
    {Q : X₁ → X₂ → Prop} {u : X₁ → ℝ} (hu : ∀ z : X₁, u z ∈ Set.Icc (0 : ℝ) 1)
    {x : X₁} {y : X₂} (hxy : commClosure Q x y) :
    u x ≤ upperCommOp Q u y := by
  rw [upperCommOp_of_nonempty ⟨x, hxy⟩]
  exact le_csSup ⟨1, by rintro _ ⟨z, _, rfl⟩; exact (hu z).2⟩ ⟨x, hxy, rfl⟩

/-- Counterexample showing that non-strict `Monotone v` into $(0, 1)$ does not suffice for
$(\underline{\mathrm{op}}_Q(v), v)$ to represent $\overline{Q}$ with respect to $\le$: on `Fin 1`
and `Fin 2` with message $(0, 1)$ and constant $v \equiv 1/2$, all standing distributed-system
assumptions hold and $\underline{\mathrm{op}}_Q(v)(0) = 1/2 \le v(0)$ while
$\neg \overline{Q}(0, 0)$. -/
theorem not_representsBiorderLe_lowerCommOp_const :
    let Q : Fin 1 → Fin 2 → Prop := fun _ y ↦ y = 1
    let v : Fin 2 → ℝ := fun _ ↦ 1 / 2
    IsCommunication Q ∧ IsCausalMessageOrder Q ∧ Std.Irrefl (twoCausalPrecedence Q) ∧
      Monotone v ∧ (∀ y : Fin 2, v y ∈ Set.Ioo (0 : ℝ) 1) ∧
      ¬ RepresentsBiorderLe (commClosure Q) (lowerCommOp Q v) v := by
  dsimp only
  let Q : Fin 1 → Fin 2 → Prop := fun _ y ↦ y = 1
  let v : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hQ : IsCommunication Q := IsCommunication.of_finite
    (fun _ _ _ _ _ ↦ Subsingleton.elim _ _) (fun _ _ _ h₁ h₂ ↦ h₁.trans h₂.symm)
  have hcQ : IsCausalMessageOrder Q := isCausalMessageOrder_iff.mpr fun a₁ a₂ _ _ _ _ hlt ↦
    False.elim (lt_irrefl a₁ (Subsingleton.elim a₂ a₁ ▸ hlt))
  have hirr : Std.Irrefl (twoCausalPrecedence Q) := inferInstance
  refine ⟨hQ, hcQ, hirr, monotone_const, fun _ ↦ by norm_num [v], fun hrep ↦ ?_⟩
  have hQ01 : Q 0 1 := rfl
  obtain ⟨z, _, heq⟩ := exists_commClosure_and_lowerCommOp_eq hQ monotone_const
    ⟨1, commClosure_of_rel hQ01⟩
  have hle : lowerCommOp Q v 0 ≤ v 0 := by rw [heq]
  obtain ⟨_, b', _, hQb', hb'⟩ := commClosure_iff.mp ((representsBiorderLe_iff.mp hrep 0 0).mpr hle)
  have hb'1 : b' = 1 := hQb'
  subst hb'1; exact absurd hb' (by decide)

/-- Dual counterexample showing that non-strict `Monotone u` into $(0, 1)$ does not suffice for
$(u, \overline{\mathrm{op}}_Q(u))$ to represent $\overline{Q}$ with respect to $\le$. -/
theorem not_representsBiorderLe_upperCommOp_const :
    let Q : Fin 2 → Fin 1 → Prop := fun x _ ↦ x = 0
    let u : Fin 2 → ℝ := fun _ ↦ 1 / 2
    IsCommunication Q ∧ IsCausalMessageOrder Q ∧ Std.Irrefl (twoCausalPrecedence Q) ∧
      Monotone u ∧ (∀ x : Fin 2, u x ∈ Set.Ioo (0 : ℝ) 1) ∧
      ¬ RepresentsBiorderLe (commClosure Q) u (upperCommOp Q u) := by
  dsimp only
  let Q : Fin 2 → Fin 1 → Prop := fun x _ ↦ x = 0
  let u : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hQ : IsCommunication Q := IsCommunication.of_finite
    (fun _ _ _ h₁ h₂ ↦ h₁.trans h₂.symm) (fun _ _ _ _ _ ↦ Subsingleton.elim _ _)
  have hcQ : IsCausalMessageOrder Q := isCausalMessageOrder_iff.mpr fun _ _ _ _ h₁ h₂ hlt ↦
    False.elim (lt_irrefl _ ((h₁.trans h₂.symm) ▸ hlt))
  have hirr : Std.Irrefl (twoCausalPrecedence Q) := inferInstance
  refine ⟨hQ, hcQ, hirr, monotone_const, fun _ ↦ by norm_num [u], fun hrep ↦ ?_⟩
  have hQ00 : Q 0 0 := rfl
  obtain ⟨z, _, heq⟩ := exists_commClosure_and_upperCommOp_eq hQ monotone_const
    ⟨0, commClosure_of_rel hQ00⟩
  have hle : u 1 ≤ upperCommOp Q u 0 := by rw [heq]
  obtain ⟨a', _, ha', hQa', _⟩ := commClosure_iff.mp ((representsBiorderLe_iff.mp hrep 1 0).mpr hle)
  have ha'0 : a' = 0 := hQa'
  subst ha'0; exact absurd ha' (by decide)

/-- **Weak-inequality biorder representation via the lower operator**: when $X_2$ is linearly
ordered, $Q$ is a communication, and $v : X_2 \to \mathbb{R}$ is strictly monotone with values in
$(0, 1)$, $(\underline{\mathrm{op}}_Q(v), v)$ represents `commClosure Q` with respect to $\le$. -/
theorem representsBiorderLe_lowerCommOp {X₁ X₂ : Type*} [Preorder X₁] [LinearOrder X₂]
    {Q : X₁ → X₂ → Prop} (hQ : IsCommunication Q) {v : X₂ → ℝ} (hv_mono : StrictMono v)
    (hv_mem : ∀ y : X₂, v y ∈ Set.Ioo (0 : ℝ) 1) :
    RepresentsBiorderLe (commClosure Q) (lowerCommOp Q v) v := by
  have hv_icc : ∀ y : X₂, v y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ ⟨(hv_mem y).1.le, (hv_mem y).2.le⟩
  refine representsBiorderLe_iff.mpr fun x y ↦ ⟨lowerCommOp_le_of_commClosure hv_icc, fun hle ↦ ?_⟩
  have hne : {y' : X₂ | commClosure Q x y'}.Nonempty := by
    by_contra hno; rw [lowerCommOp_of_not_nonempty hno] at hle; exact not_lt_of_ge hle (hv_mem y).2
  obtain ⟨z, hxz, heq⟩ := exists_commClosure_and_lowerCommOp_eq hQ hv_mono.monotone hne
  rw [heq] at hle; exact commClosure_of_le_right hxz (hv_mono.le_iff_le.mp hle)

/-- **Weak-inequality biorder representation via the upper operator**: when $X_1$ is linearly
ordered, $Q$ is a communication, and $u : X_1 \to \mathbb{R}$ is strictly monotone with values in
$(0, 1)$, $(u, \overline{\mathrm{op}}_Q(u))$ represents `commClosure Q` with respect to $\le$. -/
theorem representsBiorderLe_upperCommOp {X₁ X₂ : Type*} [LinearOrder X₁] [Preorder X₂]
    {Q : X₁ → X₂ → Prop} (hQ : IsCommunication Q) {u : X₁ → ℝ} (hu_mono : StrictMono u)
    (hu_mem : ∀ x : X₁, u x ∈ Set.Ioo (0 : ℝ) 1) :
    RepresentsBiorderLe (commClosure Q) u (upperCommOp Q u) := by
  have hu_icc : ∀ x : X₁, u x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ ⟨(hu_mem x).1.le, (hu_mem x).2.le⟩
  refine representsBiorderLe_iff.mpr fun x y ↦ ⟨le_upperCommOp_of_commClosure hu_icc, fun hle ↦ ?_⟩
  have hne : {x' : X₁ | commClosure Q x' y}.Nonempty := by
    by_contra hno; rw [upperCommOp_of_not_nonempty hno] at hle; exact not_lt_of_ge hle (hu_mem x).1
  obtain ⟨z, hzy, heq⟩ := exists_commClosure_and_upperCommOp_eq hQ hu_mono.monotone hne
  rw [heq] at hle; exact commClosure_of_le_left (hu_mono.le_iff_le.mp hle) hzy

/-- Invariance of `lowerCommOp Q v` under left trace equivalence of `commClosure Q`. -/
theorem lowerCommOp_eq_of_leftTraceEquiv {X₁ X₂ : Type*} [Preorder X₁] [Preorder X₂]
    {Q : X₁ → X₂ → Prop} (v : X₂ → ℝ) {x₁ y₁ : X₁} (h : leftTraceEquiv (commClosure Q) x₁ y₁) :
    lowerCommOp Q v x₁ = lowerCommOp Q v y₁ := by
  have hset : {y : X₂ | commClosure Q x₁ y} = {y : X₂ | commClosure Q y₁ y} :=
    Set.ext fun y ↦ leftTraceEquiv_iff_forall.mp h y
  rw [lowerCommOp_def, lowerCommOp_def, hset]

/-- Invariance of `upperCommOp Q u` under right trace equivalence of `commClosure Q`. -/
theorem upperCommOp_eq_of_rightTraceEquiv {X₁ X₂ : Type*} [Preorder X₁] [Preorder X₂]
    {Q : X₁ → X₂ → Prop} (u : X₁ → ℝ) {x₂ y₂ : X₂} (h : rightTraceEquiv (commClosure Q) x₂ y₂) :
    upperCommOp Q u x₂ = upperCommOp Q u y₂ := by
  have hset : {y : X₁ | commClosure Q y x₂} = {y : X₁ | commClosure Q y y₂} :=
    Set.ext fun y ↦ rightTraceEquiv_iff_forall.mp h y
  rw [upperCommOp_def, upperCommOp_def, hset]

end LowerAndUpperOperators

section IteratedOperatorsAndSharpness

private lemma finTwo_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

/-- One-step downward operator on process-indexed scales applying `lowerCommOp` from process
$j + 1$ to process $j$. -/
noncomputable def lineLowerStep {n : ℕ} (X : Fin n → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop) (f : ∀ j : Fin n, X j → ℝ) (j : Fin n) : X j → ℝ :=
  if h : j.1 + 1 < n then lowerCommOp (P j ⟨j.1 + 1, h⟩) (f ⟨j.1 + 1, h⟩) else f j

theorem lineLowerStep_def {n : ℕ} (X : Fin n → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop) (f : ∀ j : Fin n, X j → ℝ) (j : Fin n) :
    lineLowerStep X P f j =
      if h : j.1 + 1 < n then lowerCommOp (P j ⟨j.1 + 1, h⟩) (f ⟨j.1 + 1, h⟩) else f j := by rfl

/-- One-step upward operator on process-indexed scales applying `upperCommOp` from process
$j - 1$ to process $j$. -/
noncomputable def lineUpperStep {n : ℕ} (X : Fin n → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop) (f : ∀ j : Fin n, X j → ℝ) (j : Fin n) : X j → ℝ :=
  if h : 0 < j.1 then upperCommOp (P ⟨j.1 - 1, by omega⟩ j) (f ⟨j.1 - 1, by omega⟩) else f j

theorem lineUpperStep_def {n : ℕ} (X : Fin n → Type*) [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop) (f : ∀ j : Fin n, X j → ℝ) (j : Fin n) :
    lineUpperStep X P f j =
      if h : 0 < j.1 then upperCommOp (P ⟨j.1 - 1, by omega⟩ j) (f ⟨j.1 - 1, by omega⟩) else f j :=
  by rfl

/-- Range preservation of `[0, 1]` under arbitrary iterations of `lineLowerStep`. -/
theorem iterate_lineLowerStep_mem_Icc {n : ℕ} {X : Fin n → Type*} [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop) {f : ∀ j : Fin n, X j → ℝ}
    (hf : ∀ j (x : X j), f j x ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) (j : Fin n) (x : X j) :
    (lineLowerStep X P)^[d] f j x ∈ Set.Icc (0 : ℝ) 1 := by
  induction d generalizing j with
  | zero => exact hf j x
  | succ d ih =>
    rw [Function.iterate_succ_apply', lineLowerStep_def]
    split_ifs with hj
    · exact lowerCommOp_mem_Icc _ (ih ⟨j.1 + 1, hj⟩) x
    · exact ih j x

/-- Monotonicity of arbitrary iterations of `lineLowerStep` on `[0, 1]`-valued monotone families. -/
theorem monotone_iterate_lineLowerStep {n : ℕ} {X : Fin n → Type*} [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop) {f : ∀ j : Fin n, X j → ℝ}
    (hf_mem : ∀ j (x : X j), f j x ∈ Set.Icc (0 : ℝ) 1)
    (hf_mono : ∀ j, Monotone (f j)) (d : ℕ) (j : Fin n) :
    Monotone ((lineLowerStep X P)^[d] f j) := by
  induction d generalizing j with
  | zero => exact hf_mono j
  | succ d ih =>
    rw [Function.iterate_succ_apply', lineLowerStep_def]
    split_ifs with hj
    · exact monotone_lowerCommOp _ (iterate_lineLowerStep_mem_Icc P hf_mem d ⟨j.1 + 1, hj⟩)
    · exact ih j

/-- Forward $\le$-bound across adjacent steps for arbitrary iterations of `lineLowerStep`. -/
theorem iterate_lineLowerStep_le_of_commClosure {n : ℕ} {X : Fin n → Type*} [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop) {f : ∀ j : Fin n, X j → ℝ}
    (hf_mem : ∀ j (x : X j), f j x ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) {i j : Fin n}
    (hij : i.1 + 1 = j.1) {x : X i} {y : X j} (hxy : commClosure (P i j) x y) :
    (lineLowerStep X P)^[d + 1] f i x ≤ (lineLowerStep X P)^[d] f j y := by
  have hin : i.1 + 1 < n := by omega
  have hj_eq : j = ⟨i.1 + 1, hin⟩ := Fin.ext hij.symm
  subst hj_eq
  simp only [Function.iterate_succ_apply', lineLowerStep_def, hin, ↓reduceDIte]
  exact lowerCommOp_le_of_commClosure (iterate_lineLowerStep_mem_Icc P hf_mem d _) hxy

/-- Range preservation of `[0, 1]` under arbitrary iterations of `lineUpperStep`. -/
theorem iterate_lineUpperStep_mem_Icc {n : ℕ} {X : Fin n → Type*} [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop) {f : ∀ j : Fin n, X j → ℝ}
    (hf : ∀ j (x : X j), f j x ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) (j : Fin n) (x : X j) :
    (lineUpperStep X P)^[d] f j x ∈ Set.Icc (0 : ℝ) 1 := by
  induction d generalizing j with
  | zero => exact hf j x
  | succ d ih =>
    rw [Function.iterate_succ_apply', lineUpperStep_def]
    split_ifs with hj
    · exact upperCommOp_mem_Icc _ (ih ⟨j.1 - 1, by omega⟩) x
    · exact ih j x

/-- Monotonicity of arbitrary iterations of `lineUpperStep` on `[0, 1]`-valued monotone families. -/
theorem monotone_iterate_lineUpperStep {n : ℕ} {X : Fin n → Type*} [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop) {f : ∀ j : Fin n, X j → ℝ}
    (hf_mem : ∀ j (x : X j), f j x ∈ Set.Icc (0 : ℝ) 1)
    (hf_mono : ∀ j, Monotone (f j)) (d : ℕ) (j : Fin n) :
    Monotone ((lineUpperStep X P)^[d] f j) := by
  induction d generalizing j with
  | zero => exact hf_mono j
  | succ d ih =>
    rw [Function.iterate_succ_apply', lineUpperStep_def]
    split_ifs with hj
    · exact monotone_upperCommOp _ (iterate_lineUpperStep_mem_Icc P hf_mem d ⟨j.1 - 1, by omega⟩)
    · exact ih j

/-- Forward $\le$-bound across adjacent steps for arbitrary iterations of `lineUpperStep`. -/
theorem le_iterate_lineUpperStep_of_commClosure {n : ℕ} {X : Fin n → Type*} [∀ i, Preorder (X i)]
    (P : ∀ i j : Fin n, X i → X j → Prop) {f : ∀ j : Fin n, X j → ℝ}
    (hf_mem : ∀ j (x : X j), f j x ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) {i j : Fin n}
    (hij : i.1 + 1 = j.1) {x : X i} {y : X j} (hxy : commClosure (P i j) x y) :
    (lineUpperStep X P)^[d] f i x ≤ (lineUpperStep X P)^[d + 1] f j y := by
  have hj0 : 0 < j.1 := by omega
  have hi_lt : j.1 - 1 < n := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2
  have hi_eq : i = ⟨j.1 - 1, hi_lt⟩ := Fin.ext (by dsimp; omega)
  subst hi_eq
  simp only [Function.iterate_succ_apply', lineUpperStep_def, hj0, ↓reduceDIte]
  exact le_upperCommOp_of_commClosure (iterate_lineUpperStep_mem_Icc P hf_mem d _) hxy

/-- Counterexample showing that even when $v : X_2 \to (0, 1)$ is strictly monotone on a
three-process acyclic line-communication system with causal message ordering, the second iterate
$\underline{\mathrm{op}}_{P_{01}}(\underline{\mathrm{op}}_{P_{12}}(v))$ need not represent
$\overline{P}_{01}$ with $\underline{\mathrm{op}}_{P_{12}}(v)$ under $\le$, because empty contours
yield $\underline{\mathrm{op}}_{P_{12}}(v) \equiv 1$ and
$\underline{\mathrm{op}}^2(v) \equiv 1$. -/
theorem not_representsBiorderLe_iterate_two_lowerCommOp :
    let P : ∀ _ _ : Fin 3, Unit → Unit → Prop := fun _ _ _ _ ↦ False
    let v : Unit → ℝ := fun _ ↦ 1 / 2
    IsProcessComm (X := fun _ : Fin 3 ↦ Unit) P ∧
      IsLineComm (X := fun _ : Fin 3 ↦ Unit) P ∧
      IsCausalMessageFamily (X := fun _ : Fin 3 ↦ Unit) P ∧
      Std.Irrefl (causalPrecedence (fun _ : Fin 3 ↦ Unit) P) ∧
      StrictMono v ∧ (∀ z : Unit, v z ∈ Set.Ioo (0 : ℝ) 1) ∧
      ¬ RepresentsBiorderLe (commClosure (P 0 1))
          (lowerCommOp (P 0 1) (lowerCommOp (P 1 2) v)) (lowerCommOp (P 1 2) v) := by
  dsimp only
  let P : ∀ _ _ : Fin 3, Unit → Unit → Prop := fun _ _ _ _ ↦ False
  let v : Unit → ℝ := fun _ ↦ 1 / 2
  have hP : IsProcessComm (X := fun _ : Fin 3 ↦ Unit) P :=
    isProcessComm_iff.mpr ⟨fun _ _ _ h ↦ h, fun _ _ _ ↦ IsCommunication.of_finite
      (fun _ _ _ h ↦ False.elim h) (fun _ _ _ h ↦ False.elim h)⟩
  have hL : IsLineComm (X := fun _ : Fin 3 ↦ Unit) P :=
    isLineComm_iff_forall_imp_succ.mpr fun _ _ _ _ h ↦ False.elim h
  have hC : IsCausalMessageFamily (X := fun _ : Fin 3 ↦ Unit) P :=
    isCausalMessageFamily_iff.mpr fun _ _ _ ↦ isCausalMessageOrder_empty
  refine ⟨hP, hL, hC, hL.irrefl_causalPrecedence, fun _ _ h ↦ False.elim (lt_irrefl _ h),
    fun _ ↦ by norm_num [v], fun hrep ↦ ?_⟩
  have hle : lowerCommOp (P 0 1) (lowerCommOp (P 1 2) v) () ≤ lowerCommOp (P 1 2) v () := by
    simp [P]
  obtain ⟨_, _, _, hQ, _⟩ := commClosure_iff.mp ((representsBiorderLe_iff.mp hrep () ()).mpr hle)
  exact hQ

/-- Witness showing that strict monotonicity of $v : X_2 \to (0, 1)$ does not imply strict
monotonicity of `lowerCommOp Q v` on $X_1$. -/
theorem exists_strictMono_not_strictMono_lowerCommOp :
    ∃ (Q : Fin 2 → Fin 2 → Prop) (v : Fin 2 → ℝ),
      IsCommunication Q ∧ IsCausalMessageOrder Q ∧ StrictMono v ∧
        (∀ y : Fin 2, v y ∈ Set.Ioo (0 : ℝ) 1) ∧ ¬ StrictMono (lowerCommOp Q v) := by
  let Q : Fin 2 → Fin 2 → Prop := fun x y ↦ x = 1 ∧ y = 0
  let v : Fin 2 → ℝ := fun y ↦ ((y : ℕ) + 1 : ℝ) / 3
  have hQ : IsCommunication Q := IsCommunication.of_finite
    (fun _ _ _ h₁ h₂ ↦ h₁.1.trans h₂.1.symm) (fun _ _ _ h₁ h₂ ↦ h₁.2.trans h₂.2.symm)
  have hcQ : IsCausalMessageOrder Q := isCausalMessageOrder_iff.mpr fun _ _ _ _ h₁ h₂ hlt ↦
    False.elim (lt_irrefl _ ((h₁.1.trans h₂.1.symm) ▸ hlt))
  have hv_mono : StrictMono v := fun a b hab ↦ by
    have hcast : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := Nat.cast_lt.mpr hab; dsimp [v]; linarith
  have hv_mem : ∀ y : Fin 2, v y ∈ Set.Ioo (0 : ℝ) 1 := fun y ↦ by
    rcases finTwo_cases y with rfl | rfl <;> norm_num [v]
  refine ⟨Q, v, hQ, hcQ, hv_mono, hv_mem, fun hsm ↦ ?_⟩
  have heq : lowerCommOp Q v 0 = lowerCommOp Q v 1 :=
    lowerCommOp_eq_of_leftTraceEquiv v (leftTraceEquiv_iff_forall.mpr fun y ↦
      ⟨fun _ ↦ commClosure_iff.mpr ⟨1, 0, le_rfl, ⟨rfl, rfl⟩, Fin.zero_le y⟩,
        fun _ ↦ commClosure_iff.mpr ⟨1, 0, Fin.zero_le 1, ⟨rfl, rfl⟩, Fin.zero_le y⟩⟩)
  exact ne_of_lt (hsm (by decide : (0 : Fin 2) < 1)) heq

/-- Dual witness showing that strict monotonicity of $u : X_1 \to (0, 1)$ does not imply strict
monotonicity of `upperCommOp Q u` on $X_2$. -/
theorem exists_strictMono_not_strictMono_upperCommOp :
    ∃ (Q : Fin 2 → Fin 2 → Prop) (u : Fin 2 → ℝ),
      IsCommunication Q ∧ IsCausalMessageOrder Q ∧ StrictMono u ∧
        (∀ x : Fin 2, u x ∈ Set.Ioo (0 : ℝ) 1) ∧ ¬ StrictMono (upperCommOp Q u) := by
  let Q : Fin 2 → Fin 2 → Prop := fun x y ↦ x = 1 ∧ y = 0
  let u : Fin 2 → ℝ := fun x ↦ ((x : ℕ) + 1 : ℝ) / 3
  have hQ : IsCommunication Q := IsCommunication.of_finite
    (fun _ _ _ h₁ h₂ ↦ h₁.1.trans h₂.1.symm) (fun _ _ _ h₁ h₂ ↦ h₁.2.trans h₂.2.symm)
  have hcQ : IsCausalMessageOrder Q := isCausalMessageOrder_iff.mpr fun _ _ _ _ h₁ h₂ hlt ↦
    False.elim (lt_irrefl _ ((h₁.1.trans h₂.1.symm) ▸ hlt))
  have hu_mono : StrictMono u := fun a b hab ↦ by
    have hcast : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := Nat.cast_lt.mpr hab; dsimp [u]; linarith
  have hu_mem : ∀ x : Fin 2, u x ∈ Set.Ioo (0 : ℝ) 1 := fun x ↦ by
    rcases finTwo_cases x with rfl | rfl <;> norm_num [u]
  refine ⟨Q, u, hQ, hcQ, hu_mono, hu_mem, fun hsm ↦ ?_⟩
  have heq : upperCommOp Q u 0 = upperCommOp Q u 1 :=
    upperCommOp_eq_of_rightTraceEquiv u (rightTraceEquiv_iff_forall.mpr fun x ↦
      ⟨fun _ ↦ commClosure_iff.mpr ⟨1, 0, Fin.le_last x, ⟨rfl, rfl⟩, Fin.zero_le 1⟩,
        fun _ ↦ commClosure_iff.mpr ⟨1, 0, Fin.le_last x, ⟨rfl, rfl⟩, le_rfl⟩⟩)
  exact ne_of_lt (hsm (by decide : (0 : Fin 2) < 1)) heq

end IteratedOperatorsAndSharpness

end Papers.arxiv_2306_16888
