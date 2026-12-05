module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asier Estevan Muguerza, "A new approach on
   distributed systems: orderings and representability", arXiv:2306.16888 (v1),
   https://arxiv.org/abs/2306.16888. Original paper copyright (c) 2023 Asier Estevan Muguerza,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_16888.LineAggregation

/-!
# Three-Process Partial Representability (`arXiv:2306.16888v1`)

This module formalizes Section 6 (`\label{sfur}`, *Further comments*) of Asier Estevan Muguerza,
*A new approach on distributed systems: orderings and representability* (`arXiv:2306.16888v1`),
proved under standard Lean axioms:

1. **Ferrers biorder property of composed closures**: for preorders $X_0, X_1, X_2$ with $X_1$
   linearly ordered, the relational composition $\overline{P}_{01} \circ \overline{P}_{12}$ is a
   Ferrers biorder from $X_0$ to $X_2$ (`isBiorder_comp_commClosure`).
2. **Three-process partial-function representation**: the `Option ℝ`-valued three-map family
   `partialLineRep` ($\{\sigma_0, \sigma_1, \sigma_2\}$) characterizing causal precedence across
   three linearly ordered processes with line communication (`causalPrecedence_iff_partialLineRep`,
   plus arbitrary-$\mathbb{R}$ rescaled corollary `exists_partialLineRep_iff_of_isLineComm`),
   together with concrete joint inhabitation on the three-process system `ex20Comm`
   (`exists_partialLineRep_ex20Comm`).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2306_16888`:
- `isBiorder_comp_commClosure`, `partialLineRep`, `causalPrecedence_iff_partialLineRep`,
  `exists_partialLineRep_iff_of_isLineComm`, `exists_partialLineRep_ex20Comm`.

## Source correspondence

Makes explicit the partial-representation proposition of Section 6 (`\label{sfur}`, lines
1850--1891) of `arxiv.tex` (`arXiv:2306.16888v1`):
- Composed biorder $\overline{\mathcal{P}}_{13} = \overline{\mathcal{P}}_{12} \circ
  \overline{\mathcal{P}}_{23}$ (line 1857): `isBiorder_comp_commClosure`.
- Section 6 Proposition (lines 1850--1891): `partialLineRep`,
  `causalPrecedence_iff_partialLineRep`, `exists_partialLineRep_iff_of_isLineComm`,
  `exists_partialLineRep_ex20Comm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_16888

open Order

private lemma finTwo_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma finThree_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

section PartialThreeProcessRepresentability

/-- Relational composition $\overline{P}_{01} \circ \overline{P}_{12}$ across a linearly ordered
middle process $X_1$ is a Ferrers biorder from $X_0$ to $X_2$. -/
theorem isBiorder_comp_commClosure {X₀ X₁ X₂ : Type*} [Preorder X₀] [LinearOrder X₁] [Preorder X₂]
    (P₀₁ : X₀ → X₁ → Prop) (P₁₂ : X₁ → X₂ → Prop) :
    IsBiorder (fun x z ↦ ∃ y : X₁, commClosure P₀₁ x y ∧ commClosure P₁₂ y z) := by
  refine isBiorder_iff.mpr fun a b x y ⟨y₁, hay₁, hy₁x⟩ ⟨y₂, hby₂, hy₂y⟩ ↦ ?_
  rcases le_total y₁ y₂ with h12 | h21
  · exact Or.inl ⟨y₂, commClosure_of_le_right hay₁ h12, hy₂y⟩
  · exact Or.inr ⟨y₁, commClosure_of_le_right hby₂ h21, hy₁x⟩

/-- Three-component `Option ℝ`-valued partial representation $\{\sigma_0, \sigma_1, \sigma_2\}$ on
a three-process system: $\sigma_0$ glue-shifts $(u_1, v_1, w_1 + 1)$, $\sigma_1$ glue-shifts
$(u_1, v_2 + 1, w_1 + 1)$, and $\sigma_2$ is partially defined on processes $0$ and $2$ as
$(u_2, \mathrm{none}, w_2)$. -/
def partialLineRep {X : Fin 3 → Type*}
    (u₁ u₂ : X 0 → ℝ) (v₁ v₂ : X 1 → ℝ) (w₁ w₂ : X 2 → ℝ) :
    Fin 3 → (Σ i : Fin 3, X i) → Option ℝ
  | ⟨0, _⟩, ⟨⟨0, _⟩, x⟩ => some (u₁ x)
  | ⟨0, _⟩, ⟨⟨1, _⟩, y⟩ => some (v₁ y)
  | ⟨0, _⟩, ⟨⟨2, _⟩, z⟩ => some (w₁ z + 1)
  | ⟨1, _⟩, ⟨⟨0, _⟩, x⟩ => some (u₁ x)
  | ⟨1, _⟩, ⟨⟨1, _⟩, y⟩ => some (v₂ y + 1)
  | ⟨1, _⟩, ⟨⟨2, _⟩, z⟩ => some (w₁ z + 1)
  | ⟨2, _⟩, ⟨⟨0, _⟩, x⟩ => some (u₂ x)
  | ⟨2, _⟩, ⟨⟨1, _⟩, _⟩ => none
  | ⟨2, _⟩, ⟨⟨2, _⟩, z⟩ => some (w₂ z)

theorem partialLineRep_def {X : Fin 3 → Type*}
    (u₁ u₂ : X 0 → ℝ) (v₁ v₂ : X 1 → ℝ) (w₁ w₂ : X 2 → ℝ)
    (k : Fin 3) (p : Σ i : Fin 3, X i) :
    partialLineRep u₁ u₂ v₁ v₂ w₁ w₂ k p = match k, p with
      | ⟨0, _⟩, ⟨⟨0, _⟩, x⟩ => some (u₁ x)
      | ⟨0, _⟩, ⟨⟨1, _⟩, y⟩ => some (v₁ y)
      | ⟨0, _⟩, ⟨⟨2, _⟩, z⟩ => some (w₁ z + 1)
      | ⟨1, _⟩, ⟨⟨0, _⟩, x⟩ => some (u₁ x)
      | ⟨1, _⟩, ⟨⟨1, _⟩, y⟩ => some (v₂ y + 1)
      | ⟨1, _⟩, ⟨⟨2, _⟩, z⟩ => some (w₁ z + 1)
      | ⟨2, _⟩, ⟨⟨0, _⟩, x⟩ => some (u₂ x)
      | ⟨2, _⟩, ⟨⟨1, _⟩, _⟩ => none
      | ⟨2, _⟩, ⟨⟨2, _⟩, z⟩ => some (w₂ z) := by rfl

@[simp] theorem partialLineRep_zero_zero {X : Fin 3 → Type*}
    (u₁ u₂ : X 0 → ℝ) (v₁ v₂ : X 1 → ℝ) (w₁ w₂ : X 2 → ℝ) (x : X 0) :
    partialLineRep u₁ u₂ v₁ v₂ w₁ w₂ 0 ⟨0, x⟩ = some (u₁ x) := by rfl

@[simp] theorem partialLineRep_zero_one {X : Fin 3 → Type*}
    (u₁ u₂ : X 0 → ℝ) (v₁ v₂ : X 1 → ℝ) (w₁ w₂ : X 2 → ℝ) (y : X 1) :
    partialLineRep u₁ u₂ v₁ v₂ w₁ w₂ 0 ⟨1, y⟩ = some (v₁ y) := by rfl

@[simp] theorem partialLineRep_zero_two {X : Fin 3 → Type*}
    (u₁ u₂ : X 0 → ℝ) (v₁ v₂ : X 1 → ℝ) (w₁ w₂ : X 2 → ℝ) (z : X 2) :
    partialLineRep u₁ u₂ v₁ v₂ w₁ w₂ 0 ⟨2, z⟩ = some (w₁ z + 1) := by rfl

@[simp] theorem partialLineRep_one_zero {X : Fin 3 → Type*}
    (u₁ u₂ : X 0 → ℝ) (v₁ v₂ : X 1 → ℝ) (w₁ w₂ : X 2 → ℝ) (x : X 0) :
    partialLineRep u₁ u₂ v₁ v₂ w₁ w₂ 1 ⟨0, x⟩ = some (u₁ x) := by rfl

@[simp] theorem partialLineRep_one_one {X : Fin 3 → Type*}
    (u₁ u₂ : X 0 → ℝ) (v₁ v₂ : X 1 → ℝ) (w₁ w₂ : X 2 → ℝ) (y : X 1) :
    partialLineRep u₁ u₂ v₁ v₂ w₁ w₂ 1 ⟨1, y⟩ = some (v₂ y + 1) := by rfl

@[simp] theorem partialLineRep_one_two {X : Fin 3 → Type*}
    (u₁ u₂ : X 0 → ℝ) (v₁ v₂ : X 1 → ℝ) (w₁ w₂ : X 2 → ℝ) (z : X 2) :
    partialLineRep u₁ u₂ v₁ v₂ w₁ w₂ 1 ⟨2, z⟩ = some (w₁ z + 1) := by rfl

@[simp] theorem partialLineRep_two_zero {X : Fin 3 → Type*}
    (u₁ u₂ : X 0 → ℝ) (v₁ v₂ : X 1 → ℝ) (w₁ w₂ : X 2 → ℝ) (x : X 0) :
    partialLineRep u₁ u₂ v₁ v₂ w₁ w₂ 2 ⟨0, x⟩ = some (u₂ x) := by rfl

@[simp] theorem partialLineRep_two_one {X : Fin 3 → Type*}
    (u₁ u₂ : X 0 → ℝ) (v₁ v₂ : X 1 → ℝ) (w₁ w₂ : X 2 → ℝ) (y : X 1) :
    partialLineRep u₁ u₂ v₁ v₂ w₁ w₂ 2 ⟨1, y⟩ = none := by rfl

@[simp] theorem partialLineRep_two_two {X : Fin 3 → Type*}
    (u₁ u₂ : X 0 → ℝ) (v₁ v₂ : X 1 → ℝ) (w₁ w₂ : X 2 → ℝ) (z : X 2) :
    partialLineRep u₁ u₂ v₁ v₂ w₁ w₂ 2 ⟨2, z⟩ = some (w₂ z) := by rfl

/-- **Three-process partial representability**: for three linearly ordered processes $X_0, X_1,
X_2$ with line communication $P$, chain utilities $u_1, u_2, v_1, v_2, w_1, w_2$ with
$u_1, v_1, v_2, w_1$ valued in $(0, 1)$, where $(u_1, v_1)$ represents $\overline{P}_{01}$,
$(v_2, w_1)$ represents $\overline{P}_{12}$, and $(u_2, w_2)$ represents
$\overline{P}_{01} \circ \overline{P}_{12}$, causal precedence $p \rightarrow q$ holds if and only
if some $\sigma_k$ strictly increases from $p$ to $q$ and every $\sigma_k$ defined on both $p$ and
$q$ strictly increases from $p$ to $q$. -/
theorem causalPrecedence_iff_partialLineRep
    {X : Fin 3 → Type*} [∀ i, LinearOrder (X i)]
    {P : ∀ i j : Fin 3, X i → X j → Prop} (hL : IsLineComm P)
    {u₁ u₂ : X 0 → ℝ} {v₁ v₂ : X 1 → ℝ} {w₁ w₂ : X 2 → ℝ}
    (hu₁_mem : ∀ x, u₁ x ∈ Set.Ioo (0 : ℝ) 1)
    (hv₁_mem : ∀ y, v₁ y ∈ Set.Ioo (0 : ℝ) 1)
    (hv₂_mem : ∀ y, v₂ y ∈ Set.Ioo (0 : ℝ) 1)
    (hw₁_mem : ∀ z, w₁ z ∈ Set.Ioo (0 : ℝ) 1)
    (hu₁_rep : RepresentsTotalPreorder (· ≤ ·) u₁)
    (hu₂_rep : RepresentsTotalPreorder (· ≤ ·) u₂)
    (hv₁_rep : RepresentsTotalPreorder (· ≤ ·) v₁)
    (hv₂_rep : RepresentsTotalPreorder (· ≤ ·) v₂)
    (hw₁_rep : RepresentsTotalPreorder (· ≤ ·) w₁)
    (hw₂_rep : RepresentsTotalPreorder (· ≤ ·) w₂)
    (h01 : RepresentsBiorder (commClosure (P 0 1)) u₁ v₁)
    (h12 : RepresentsBiorder (commClosure (P 1 2)) v₂ w₁)
    (h02 : RepresentsBiorder
      (fun x z ↦ ∃ y : X 1, commClosure (P 0 1) x y ∧ commClosure (P 1 2) y z) u₂ w₂)
    (p q : Σ i : Fin 3, X i) :
    let σ := partialLineRep u₁ u₂ v₁ v₂ w₁ w₂
    causalPrecedence X P p q ↔
      (∃ k : Fin 3, ∃ a b : ℝ, σ k p = some a ∧ σ k q = some b ∧ a < b) ∧
        ∀ k : Fin 3, ∀ a b : ℝ, σ k p = some a → σ k q = some b → a < b := by
  intro σ
  have hu₁_sm := representsTotalPreorder_le_iff_strictMono.mp hu₁_rep
  have hu₂_sm := representsTotalPreorder_le_iff_strictMono.mp hu₂_rep
  have hv₁_sm := representsTotalPreorder_le_iff_strictMono.mp hv₁_rep
  have hv₂_sm := representsTotalPreorder_le_iff_strictMono.mp hv₂_rep
  have hw₁_sm := representsTotalPreorder_le_iff_strictMono.mp hw₁_rep
  have hw₂_sm := representsTotalPreorder_le_iff_strictMono.mp hw₂_rep
  rcases p with ⟨i, x⟩
  rcases q with ⟨j, y⟩
  rcases finThree_cases i with rfl | rfl | rfl <;>
    rcases finThree_cases j with rfl | rfl | rfl
  · rw [hL.causalPrecedence_same_iff]
    refine ⟨fun hxy ↦ ⟨⟨0, u₁ x, u₁ y, rfl, rfl, hu₁_sm hxy⟩, fun k a b ha hb ↦ ?_⟩,
      fun ⟨_, hall⟩ ↦ hu₁_sm.lt_iff_lt.mp (hall 0 _ _ rfl rfl)⟩
    rcases finThree_cases k with rfl | rfl | rfl
    · cases ha; cases hb; exact hu₁_sm hxy
    · cases ha; cases hb; exact hu₁_sm hxy
    · cases ha; cases hb; exact hu₂_sm hxy
  · rw [hL.causalPrecedence_succ_iff rfl]
    refine ⟨fun hcl ↦ ⟨⟨0, u₁ x, v₁ y, rfl, rfl, (representsBiorder_iff.mp h01 x y).mp hcl⟩,
      fun k a b ha hb ↦ ?_⟩,
      fun ⟨_, hall⟩ ↦ (representsBiorder_iff.mp h01 x y).mpr (hall 0 _ _ rfl rfl)⟩
    rcases finThree_cases k with rfl | rfl | rfl
    · cases ha; cases hb; exact (representsBiorder_iff.mp h01 x y).mp hcl
    · cases ha; cases hb; linarith [(hu₁_mem x).2, (hv₂_mem y).1]
    · cases hb
  · rw [hL.causalPrecedence_add_two_iff (j := 1) rfl rfl]
    refine ⟨fun hcl ↦ ⟨⟨2, u₂ x, w₂ y, rfl, rfl, (representsBiorder_iff.mp h02 x y).mp hcl⟩,
      fun k a b ha hb ↦ ?_⟩,
      fun ⟨_, hall⟩ ↦ (representsBiorder_iff.mp h02 x y).mpr (hall 2 _ _ rfl rfl)⟩
    rcases finThree_cases k with rfl | rfl | rfl
    · cases ha; cases hb; linarith [(hu₁_mem x).2, (hw₁_mem y).1]
    · cases ha; cases hb; linarith [(hu₁_mem x).2, (hw₁_mem y).1]
    · cases ha; cases hb; exact (representsBiorder_iff.mp h02 x y).mp hcl
  · refine ⟨fun h ↦ ?_, fun ⟨_, hall⟩ ↦ ?_⟩
    · have hidx : (1 : Fin 3) ≤ 0 := hL.le_index_of_causalPrecedence h
      exact absurd hidx (by decide)
    · have hlt := hall 1 (v₂ x + 1) (u₁ y) rfl rfl
      linarith [(hv₂_mem x).1, (hu₁_mem y).2]
  · rw [hL.causalPrecedence_same_iff]
    refine ⟨fun hxy ↦ ⟨⟨0, v₁ x, v₁ y, rfl, rfl, hv₁_sm hxy⟩, fun k a b ha hb ↦ ?_⟩,
      fun ⟨_, hall⟩ ↦ hv₁_sm.lt_iff_lt.mp (hall 0 _ _ rfl rfl)⟩
    rcases finThree_cases k with rfl | rfl | rfl
    · cases ha; cases hb; exact hv₁_sm hxy
    · cases ha; cases hb; linarith [hv₂_sm hxy]
    · cases ha
  · rw [hL.causalPrecedence_succ_iff rfl]
    refine ⟨fun hcl ↦ ⟨⟨1, v₂ x + 1, w₁ y + 1, rfl, rfl,
        by linarith [(representsBiorder_iff.mp h12 x y).mp hcl]⟩,
      fun k a b ha hb ↦ ?_⟩, fun ⟨_, hall⟩ ↦ ?_⟩
    · rcases finThree_cases k with rfl | rfl | rfl
      · cases ha; cases hb; linarith [(hv₁_mem x).2, (hw₁_mem y).1]
      · cases ha; cases hb; linarith [(representsBiorder_iff.mp h12 x y).mp hcl]
      · cases ha
    · have hlt := hall 1 (v₂ x + 1) (w₁ y + 1) rfl rfl
      exact (representsBiorder_iff.mp h12 x y).mpr (by linarith)
  · refine ⟨fun h ↦ by
        have hidx : (2 : Fin 3) ≤ 0 := hL.le_index_of_causalPrecedence h
        exact absurd hidx (by decide), fun ⟨_, hall⟩ ↦ ?_⟩
    have hlt := hall 0 (w₁ x + 1) (u₁ y) rfl rfl; linarith [(hw₁_mem x).1, (hu₁_mem y).2]
  · refine ⟨fun h ↦ by
        have hidx : (2 : Fin 3) ≤ 1 := hL.le_index_of_causalPrecedence h
        exact absurd hidx (by decide), fun ⟨_, hall⟩ ↦ ?_⟩
    have hlt := hall 0 (w₁ x + 1) (v₁ y) rfl rfl; linarith [(hw₁_mem x).1, (hv₁_mem y).2]
  · rw [hL.causalPrecedence_same_iff]
    refine ⟨fun hxy ↦ ⟨⟨0, w₁ x + 1, w₁ y + 1, rfl, rfl, by linarith [hw₁_sm hxy]⟩,
      fun k a b ha hb ↦ ?_⟩,
      fun ⟨_, hall⟩ ↦ hw₂_sm.lt_iff_lt.mp (hall 2 _ _ rfl rfl)⟩
    rcases finThree_cases k with rfl | rfl | rfl
    · cases ha; cases hb; linarith [hw₁_sm hxy]
    · cases ha; cases hb; linarith [hw₁_sm hxy]
    · cases ha; cases hb; exact hw₂_sm hxy

/-- Rescaled three-process partial representability for arbitrary $\mathbb{R}$-valued chain and
biorder representations (without requiring $(0, 1)$-bounded codomains in advance). -/
theorem exists_partialLineRep_iff_of_isLineComm
    {X : Fin 3 → Type*} [∀ i, LinearOrder (X i)]
    {P : ∀ i j : Fin 3, X i → X j → Prop} (hL : IsLineComm P)
    {u₁ u₂ : X 0 → ℝ} {v₁ v₂ : X 1 → ℝ} {w₁ w₂ : X 2 → ℝ}
    (hu₁_rep : RepresentsTotalPreorder (· ≤ ·) u₁)
    (hu₂_rep : RepresentsTotalPreorder (· ≤ ·) u₂)
    (hv₁_rep : RepresentsTotalPreorder (· ≤ ·) v₁)
    (hv₂_rep : RepresentsTotalPreorder (· ≤ ·) v₂)
    (hw₁_rep : RepresentsTotalPreorder (· ≤ ·) w₁)
    (hw₂_rep : RepresentsTotalPreorder (· ≤ ·) w₂)
    (h01 : RepresentsBiorder (commClosure (P 0 1)) u₁ v₁)
    (h12 : RepresentsBiorder (commClosure (P 1 2)) v₂ w₁)
    (h02 : RepresentsBiorder
      (fun x z ↦ ∃ y : X 1, commClosure (P 0 1) x y ∧ commClosure (P 1 2) y z) u₂ w₂) :
    ∃ σ : Fin 3 → (Σ i : Fin 3, X i) → Option ℝ, ∀ p q : Σ i : Fin 3, X i,
      causalPrecedence X P p q ↔
        (∃ k : Fin 3, ∃ a b : ℝ, σ k p = some a ∧ σ k q = some b ∧ a < b) ∧
          ∀ k : Fin 3, ∀ a b : ℝ, σ k p = some a → σ k q = some b → a < b :=
  ⟨partialLineRep (unitOpenScale ∘ u₁) u₂ (unitOpenScale ∘ v₁)
      (unitOpenScale ∘ v₂) (unitOpenScale ∘ w₁) w₂,
    causalPrecedence_iff_partialLineRep hL
      (fun x ↦ unitOpenScale_mem_Ioo (u₁ x)) (fun y ↦ unitOpenScale_mem_Ioo (v₁ y))
      (fun y ↦ unitOpenScale_mem_Ioo (v₂ y)) (fun z ↦ unitOpenScale_mem_Ioo (w₁ z))
      hu₁_rep.unitOpenScale_comp hu₂_rep hv₁_rep.unitOpenScale_comp hv₂_rep.unitOpenScale_comp
      hw₁_rep.unitOpenScale_comp hw₂_rep h01.unitOpenScale_comp h12.unitOpenScale_comp h02⟩

/-- Joint non-vacuity instantiation of `exists_partialLineRep_iff_of_isLineComm` on the
three-process line-communication system `ex20Comm`. -/
theorem exists_partialLineRep_ex20Comm :
    ∃ σ : Fin 3 → (Σ _ : Fin 3, Fin 2) → Option ℝ, ∀ p q : Σ _ : Fin 3, Fin 2,
      causalPrecedence (fun _ : Fin 3 ↦ Fin 2) ex20Comm p q ↔
        (∃ k : Fin 3, ∃ a b : ℝ, σ k p = some a ∧ σ k q = some b ∧ a < b) ∧
          ∀ k : Fin 3, ∀ a b : ℝ, σ k p = some a → σ k q = some b → a < b := by
  have hrep0 : RepresentsTotalPreorder (· ≤ · : Fin 2 → Fin 2 → Prop) (ex20Tuple 0) :=
    (isWeakProcessRep_iff.mp isWeakProcessRep_ex20Tuple).1 0
  have hrep1 : RepresentsTotalPreorder (· ≤ · : Fin 2 → Fin 2 → Prop) (ex20Tuple 1) :=
    (isWeakProcessRep_iff.mp isWeakProcessRep_ex20Tuple).1 1
  have hrep2 : RepresentsTotalPreorder (· ≤ · : Fin 2 → Fin 2 → Prop) (ex20Tuple 2) :=
    (isWeakProcessRep_iff.mp isWeakProcessRep_ex20Tuple).1 2
  have h02 : RepresentsBiorder
      (fun x z ↦ ∃ y : Fin 2,
        commClosure (ex20Comm 0 1) x y ∧ commClosure (ex20Comm 1 2) y z)
      (ex20Tuple 1) (ex20Tuple 2) := by
    rw [representsBiorder_iff]
    intro x z
    rcases finTwo_cases x with rfl | rfl <;> rcases finTwo_cases z with rfl | rfl
    · refine ⟨fun ⟨y, _, hyz⟩ ↦ False.elim ?_, fun h ↦ by simp at h⟩
      obtain ⟨_, _, _, hP, _⟩ := commClosure_iff.mp hyz
      simp only [ex20Comm_iff] at hP; omega
    · exact ⟨fun _ ↦ by simp, fun _ ↦ ⟨0, by simp,
        commClosure_of_rel (ex20Comm_iff.mpr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))⟩⟩
    · refine ⟨fun ⟨y, _, hyz⟩ ↦ False.elim ?_, fun h ↦ by simp at h; linarith⟩
      obtain ⟨_, _, _, hP, _⟩ := commClosure_iff.mp hyz
      simp only [ex20Comm_iff] at hP; omega
    · refine ⟨fun ⟨y, hxy, hyz⟩ ↦ False.elim ?_, fun h ↦ by simp at h⟩
      have hy1 : y = 1 := by
        rcases commClosure_ex20Comm_zero_one_iff.mp hxy with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨_, hy⟩
        · exact absurd hx (by decide)
        · exact absurd hx (by decide)
        · exact hy
      subst hy1
      obtain ⟨_, _, hy', hP, _⟩ := commClosure_iff.mp hyz
      simp only [ex20Comm_iff] at hP; omega
  exact exists_partialLineRep_iff_of_isLineComm isLineComm_ex20Comm
    hrep0 hrep1 hrep1 hrep1 hrep2 hrep2
    representsBiorder_ex20_first representsBiorder_ex20_second h02

end PartialThreeProcessRepresentability

end Papers.arxiv_2306_16888
