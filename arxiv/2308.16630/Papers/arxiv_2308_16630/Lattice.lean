module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquin Diaz Boils, Orlando Galdames Bravo,
   "A lattice-ordered monoid on multilayer networks", arXiv:2308.16630,
   https://arxiv.org/abs/2308.16630. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16630.Poset
public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.Ideal

import Mathlib.Tactic.FinCases

/-!
# Lattice Structure, Modalities, Complements, and Ideals

This module formalizes Section 4 of Díaz-Boils and Galdames-Bravo,
*A lattice-ordered monoid on multilayer networks* (`arXiv:2308.16630`).

## Main declarations

- `Papers.arxiv_2308_16630.MultilayerConcat.instBooleanAlgebra`: distributive, bounded,
  complemented lattice (`BooleanAlgebra`) structure on $\bigcirc G(k)$ with coordinatewise meet,
  join, and complement, yielding absorption, distributivity, and orthocomplement / De Morgan laws.
- `Papers.arxiv_2308_16630.MultilayerConcat.diamond_sup_eq`,
  `Papers.arxiv_2308_16630.MultilayerConcat.diamond_inf_le_diamond_sup`,
  `Papers.arxiv_2308_16630.MultilayerConcat.diamond_sup_eq_self_sup_diamond`: join preservation
  and Modality Axiom (2) ($\diamondsuit_\alpha (x \vee y) = x \vee \diamondsuit_\alpha y$)
  together with the strength inequality
  $\diamondsuit_\alpha x \wedge y \le \diamondsuit_\alpha (x \vee y)$.
- `Papers.arxiv_2308_16630.MultilayerConcat.mergeAtLatticeHom`: bundled `LatticeHom`
  showing each merging operator $f_j$ preserves meets and joins (Proposition `prop2`).
- `Papers.arxiv_2308_16630.tupleReplace_inf_iff`,
  `Papers.arxiv_2308_16630.tupleReplace_sup_iff`: repaired characterization of when a
  tuple-replacement map $f_{\vec{a},\vec{b}}$ with bottom (resp. top) target preserves meets
  (resp. joins) (Proposition `prop1`).
- `Papers.arxiv_2308_16630.IsSemiOrthocomplemented`: semi-orthocomplemented upper-bounded
  lattice property, witnessed on $\bigcirc G(k)$ (`MultilayerConcat.isSemiOrthocomplemented`).
- `Papers.arxiv_2308_16630.MultilayerConcat.isIdeal_univ`,
  `Papers.arxiv_2308_16630.PermConcat.ex_ideal_pair`,
  `Papers.arxiv_2308_16630.PermConcat.ex_five_subgraph_is_lower_set`,
  `Papers.arxiv_2308_16630.PermConcat.isIdeal_univ`: Section 4.2 ideals in $\bigcirc G(k)$
  and $MG^{\otimes C}$ ($k = 3$), bridged to Mathlib's `Order.IsIdeal`.

## Source correspondence

- Section 2.2, Modality Axiom (2) & Strength: `MultilayerConcat.diamond_sup_eq`,
  `MultilayerConcat.diamond_sup_eq_self_sup_diamond`, `MultilayerConcat.diamond_inf_le_diamond_sup`.
- Section 4 (`lattice`), Meet, join, absorption, bounds, distributivity:
  `MultilayerConcat.instBooleanAlgebra`, `MultilayerConcat.inf_ops`, `MultilayerConcat.sup_ops`,
  `MultilayerConcat.opsOrderIso`, `MultilayerConcat.absorption_laws`,
  `MultilayerConcat.minimal_botConcat`, `MultilayerConcat.top_le_eq_top`.
- Section 4, Proposition `prop2`: `MultilayerConcat.mergeAt_inf`, `MultilayerConcat.mergeAt_sup`,
  `MultilayerConcat.mergeAtLatticeHom`.
- Section 4, Proposition `prop1` (repaired): `tupleReplace_inf_iff`, `tupleReplace_sup_iff`,
  `ex_tuple_replace_inf_witness`.
- Section 4.1 (`Complements`): `IsSemiOrthocomplemented`, `MultilayerConcat.compl_ops`,
  `MultilayerConcat.isSemiOrthocomplemented`, `MultilayerConcat.compl_orthocomplement`.
- Section 4.2 (`Ideals into \bigcirc G(k)`): `MultilayerConcat.isIdeal_univ`,
  `MultilayerConcat.isIdeal_Iic`, `PermConcat.ex_ideal_pair`,
  `PermConcat.ex_five_subgraph_is_lower_set`, `PermConcat.isIdeal_univ`.

## Formalization Notes

In Section 4 of `arXiv:2308.16630`: (i) lines 728–736 describe the $k!$ minimal elements
$m_\pi$ of $MG^{\otimes C}$ as elements of $\bigcirc G(k)$, whereas $\bigcirc G(k)$ has unique
bottom $m_{\mathrm{id}}$ and $MG^{\otimes C}$ is not a lattice for $k \ge 3$; (ii) Proposition
`prop1` (lines 782–792) assumes disjointness $\{\vec{a}\} \cap \{\vec{b}\} = \emptyset$,
strict non-absorption for $\wedge$ (resp. $\vee$), and that $\vec{b}$ is bottom (resp. top),
which is jointly inconsistent when $n \ge 1$; moreover the stated implication fails unless the
elements of $\vec{a}$ meet (resp. join) any other element to $\bot$ (resp. $\top$) or stay off
$\mathrm{range}\,\vec{a}$; (iii) the first ideal definition at line 842 omits downward closure;
(iv) Example 4.2's second diagram (lines 868–870) is downward closed in $MG^{\otimes C}$
(`PermConcat.ex_five_subgraph_is_lower_set`) but lacks a common upper bound inside the 5-element
set, so it is not an `Order.IsIdeal`. Counterexamples are in `Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2308_16630

/-! ### Boolean / distributive lattice structure on $\bigcirc G(k)$ -/

namespace MultilayerConcat

section Lattice

variable {V C : Type*} {k : ℕ} {G : Fin k → ColoredLayer V C}

/-- Coordinatewise meet on $\bigcirc G(k)$: position $j$ is $\otimes$ iff either input is
$\otimes$. -/
def infOp (x y : MultilayerConcat G) : MultilayerConcat G :=
  ⟨fun i ↦ x.ops i ⊓ y.ops i⟩

/-- Coordinatewise join on $\bigcirc G(k)$: position $j$ is $\odot$ iff either input is
$\odot$. -/
def supOp (x y : MultilayerConcat G) : MultilayerConcat G :=
  ⟨fun i ↦ x.ops i ⊔ y.ops i⟩

/-- Coordinatewise complement $\hat{x}$ swapping $\otimes$ and $\odot$ at every position. -/
def complOp (x : MultilayerConcat G) : MultilayerConcat G :=
  ⟨fun i ↦ (x.ops i)ᶜ⟩

/-- Coordinatewise relative difference $x \setminus y$ ($\odot$ where $x$ is $\odot$ and $y$
is $\otimes$). -/
def sdiffOp (x y : MultilayerConcat G) : MultilayerConcat G :=
  ⟨fun i ↦ x.ops i \ y.ops i⟩

instance : BooleanAlgebra (MultilayerConcat G) where
  inf := infOp
  sup := supOp
  compl := complOp
  sdiff := sdiffOp
  top := topConcat G
  bot := botConcat G
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ i := le_inf (h₁ i) (h₂ i)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ i := sup_le (h₁ i) (h₂ i)
  le_sup_inf _ _ _ _ := le_sup_inf
  inf_compl_le_bot _ _ := BooleanAlgebra.inf_compl_le_bot _
  top_le_sup_compl _ _ := BooleanAlgebra.top_le_sup_compl _
  sdiff_eq _ _ := by ext i; exact sdiff_eq
  le_top := le_topConcat
  bot_le := botConcat_le

@[simp, grind =]
theorem inf_ops (x y : MultilayerConcat G) (i : Fin (k - 1)) :
    (x ⊓ y).ops i = x.ops i ⊓ y.ops i := rfl

@[simp, grind =]
theorem sup_ops (x y : MultilayerConcat G) (i : Fin (k - 1)) :
    (x ⊔ y).ops i = x.ops i ⊔ y.ops i := rfl

@[simp, grind =]
theorem compl_ops (x : MultilayerConcat G) (i : Fin (k - 1)) :
    xᶜ.ops i = (x.ops i)ᶜ := rfl

@[simp, grind =]
theorem sdiff_ops (x y : MultilayerConcat G) (i : Fin (k - 1)) :
    (x \ y).ops i = x.ops i \ y.ops i := rfl

/-- Order isomorphism between $\bigcirc G(k)$ and the product Boolean algebra
`Fin (k - 1) → LayerOp`. -/
def opsOrderIso (G : Fin k → ColoredLayer V C) :
    MultilayerConcat G ≃o (Fin (k - 1) → LayerOp) where
  toEquiv := opsEquiv G
  map_rel_iff' := Iff.rfl

/-- Section 4 absorption laws on $\bigcirc G(k)$: $x \sqcup (x \sqcap y) = x$ and
$x \sqcap (x \sqcup y) = x$. -/
theorem absorption_laws (x y : MultilayerConcat G) :
    x ⊔ (x ⊓ y) = x ∧ x ⊓ (x ⊔ y) = x :=
  ⟨sup_inf_self, inf_sup_self⟩

/-- In $\bigcirc G(k)$, the unique minimal element is `botConcat G` ($m_{\mathrm{id}}$),
satisfying `x ⊓ botConcat G = botConcat G` and `x ⊔ botConcat G = x`. -/
theorem minimal_botConcat (x : MultilayerConcat G) :
    IsMin (botConcat G) ∧ x ⊓ botConcat G = botConcat G ∧ x ⊔ botConcat G = x :=
  ⟨isMin_bot, inf_bot_eq _, sup_bot_eq _⟩

/-- In $\bigcirc G(k)$, `topConcat G` ($1_\odot$) satisfies $x \sqcap 1_\odot = x$ and
$x \sqcup 1_\odot = 1_\odot$. -/
theorem top_le_eq_top (x : MultilayerConcat G) :
    x ⊓ topConcat G = x ∧ x ⊔ topConcat G = topConcat G :=
  ⟨inf_top_eq _, sup_top_eq _⟩

/-- Merging operators $f_j$ preserve meets. -/
theorem mergeAt_inf (j : Fin (k - 1)) (x y : MultilayerConcat G) :
    mergeAt j (x ⊓ y) = mergeAt j x ⊓ mergeAt j y := by
  ext i
  simp only [mergeAt_ops, inf_ops]
  split_ifs
  · exact (inf_idem LayerOp.odot).symm
  · rfl

/-- Merging operators $f_j$ preserve joins. -/
theorem mergeAt_sup (j : Fin (k - 1)) (x y : MultilayerConcat G) :
    mergeAt j (x ⊔ y) = mergeAt j x ⊔ mergeAt j y := by
  ext i
  simp only [mergeAt_ops, sup_ops]
  split_ifs
  · exact (sup_idem LayerOp.odot).symm
  · rfl

/-- Proposition `prop2`: each merging operator $f_j$ is a lattice homomorphism on
$\bigcirc G(k)$. -/
def mergeAtLatticeHom (j : Fin (k - 1)) :
    LatticeHom (MultilayerConcat G) (MultilayerConcat G) where
  toFun := mergeAt j
  map_sup' := mergeAt_sup j
  map_inf' := mergeAt_inf j

/-- Simultaneous merging modalities $\diamondsuit_\alpha$ preserve joins:
$\diamondsuit_\alpha (x \vee y) = \diamondsuit_\alpha x \vee \diamondsuit_\alpha y$. -/
theorem diamond_sup_eq (α : Finset (Fin (k - 1))) (x y : MultilayerConcat G) :
    diamond α (x ⊔ y) = diamond α x ⊔ diamond α y := by
  ext i
  simp only [multiMergeAt_ops, sup_ops]
  split_ifs
  · exact (sup_idem LayerOp.odot).symm
  · rfl

/-- Section 2.2 strength inequality on $\bigcirc G(k)$:
$\diamondsuit_\alpha x \wedge y \le \diamondsuit_\alpha (x \vee y)$. -/
theorem diamond_inf_le_diamond_sup (α : Finset (Fin (k - 1))) (x y : MultilayerConcat G) :
    diamond α x ⊓ y ≤ diamond α (x ⊔ y) := by
  rw [diamond_sup_eq]
  exact inf_le_left.trans le_sup_left

/-- Section 2.2 Modality Axiom (2) holds unconditionally on $\bigcirc G(k)$:
$\diamondsuit_\alpha (x \vee y) = x \vee \diamondsuit_\alpha y$. -/
theorem diamond_sup_eq_self_sup_diamond (α : Finset (Fin (k - 1))) (x y : MultilayerConcat G) :
    diamond α (x ⊔ y) = x ⊔ diamond α y := by
  ext i
  simp only [multiMergeAt_ops, sup_ops]
  split_ifs <;> simp

end Lattice

end MultilayerConcat

/-! ### Repaired Proposition `prop1`: tuple replacements preserving meets and joins -/

section TupleReplaceLattice

variable {L : Type*}

/-- Repaired Proposition `prop1` (1): on a lower-bounded lattice $L$, replacing a tuple
$\vec{a}$ by $\bot$ preserves meets everywhere iff for all $x, y \in L$, replacing $x \sqcap y$
equals replacing $x$ and $y$ individually; equivalently, `(x ∉ Set.range a → y ∉ Set.range a →
x ⊓ y ∉ Set.range a ∨ x ⊓ y = ⊥) ∧ (∀ x ∈ Set.range a, ∀ y, x ⊓ y ∈ Set.range a ∨ x ⊓ y = ⊥)`. -/
theorem tupleReplace_inf_iff [Lattice L] [OrderBot L] {n : ℕ} (a : Fin n → L) :
    (∀ x y : L, tupleReplace a (fun _ ↦ (⊥ : L)) (x ⊓ y) =
        tupleReplace a (fun _ ↦ (⊥ : L)) x ⊓ tupleReplace a (fun _ ↦ (⊥ : L)) y) ↔
      (∀ x y : L, x ∉ Set.range a → y ∉ Set.range a →
          x ⊓ y ∉ Set.range a ∨ x ⊓ y = ⊥) ∧
        (∀ x ∈ Set.range a, ∀ y : L, x ⊓ y ∈ Set.range a ∨ x ⊓ y = ⊥) := by
  classical
  let f := tupleReplace a (fun _ ↦ (⊥ : L))
  have hf_eq : ∀ z : L, f z = if z ∈ Set.range a then ⊥ else z := by
    intro z
    rcases tupleReplace_cases a (fun _ ↦ (⊥ : L)) z with ⟨hz, hfz⟩ | ⟨i, hzi, hfz⟩
    · simp [f, hfz, hz]
    · have hzmem : z ∈ Set.range a := ⟨i, hzi.symm⟩
      simp [f, hfz, hzmem]
  constructor
  · intro h
    refine ⟨fun x y hx hy ↦ ?_, fun x hx y ↦ ?_⟩
    · have hxy := h x y
      change f (x ⊓ y) = f x ⊓ f y at hxy
      rw [hf_eq (x ⊓ y), hf_eq x, hf_eq y] at hxy
      simp only [hx, hy, ↓reduceIte] at hxy
      by_cases hmem : x ⊓ y ∈ Set.range a
      · simp only [hmem, ↓reduceIte] at hxy
        exact Or.inr hxy.symm
      · exact Or.inl hmem
    · have hxy := h x y
      change f (x ⊓ y) = f x ⊓ f y at hxy
      rw [hf_eq (x ⊓ y), hf_eq x] at hxy
      simp only [hx, ↓reduceIte, bot_inf_eq] at hxy
      by_cases hmem : x ⊓ y ∈ Set.range a
      · exact Or.inl hmem
      · simp only [hmem, ↓reduceIte] at hxy
        exact Or.inr hxy
  · rintro ⟨h1, h2⟩ x y
    change f (x ⊓ y) = f x ⊓ f y
    rw [hf_eq (x ⊓ y), hf_eq x, hf_eq y]
    by_cases hx : x ∈ Set.range a <;> by_cases hy : y ∈ Set.range a
    · simp only [hx, hy, ↓reduceIte, inf_idem]
      by_cases hxy : x ⊓ y ∈ Set.range a
      · simp [hxy]
      · rcases h2 x hx y with hmem | hbot
        · exact absurd hmem hxy
        · simp [hbot]
    · simp only [hx, hy, ↓reduceIte, bot_inf_eq]
      by_cases hxy : x ⊓ y ∈ Set.range a
      · simp [hxy]
      · rcases h2 x hx y with hmem | hbot
        · exact absurd hmem hxy
        · simp [hbot]
    · simp only [hx, hy, ↓reduceIte, inf_bot_eq]
      by_cases hxy : x ⊓ y ∈ Set.range a
      · simp [hxy]
      · rw [inf_comm] at hxy ⊢
        rcases h2 y hy x with hmem | hbot
        · exact absurd hmem hxy
        · simp [hbot]
    · simp only [hx, hy, ↓reduceIte]
      by_cases hxy : x ⊓ y ∈ Set.range a
      · rcases h1 x y hx hy with hnot | hbot
        · exact absurd hxy hnot
        · simp [hbot]
      · simp [hxy]

/-- Repaired Proposition `prop1` (2): dual criterion for join preservation when targeting
$\top$. -/
theorem tupleReplace_sup_iff [Lattice L] [OrderTop L] {n : ℕ} (a : Fin n → L) :
    (∀ x y : L, tupleReplace a (fun _ ↦ (⊤ : L)) (x ⊔ y) =
        tupleReplace a (fun _ ↦ (⊤ : L)) x ⊔ tupleReplace a (fun _ ↦ (⊤ : L)) y) ↔
      (∀ x y : L, x ∉ Set.range a → y ∉ Set.range a →
          x ⊔ y ∉ Set.range a ∨ x ⊔ y = ⊤) ∧
        (∀ x ∈ Set.range a, ∀ y : L, x ⊔ y ∈ Set.range a ∨ x ⊔ y = ⊤) := by
  classical
  let f := tupleReplace a (fun _ ↦ (⊤ : L))
  have hf_eq : ∀ z : L, f z = if z ∈ Set.range a then ⊤ else z := by
    intro z
    rcases tupleReplace_cases a (fun _ ↦ (⊤ : L)) z with ⟨hz, hfz⟩ | ⟨i, hzi, hfz⟩
    · simp [f, hfz, hz]
    · have hzmem : z ∈ Set.range a := ⟨i, hzi.symm⟩
      simp [f, hfz, hzmem]
  constructor
  · intro h
    refine ⟨fun x y hx hy ↦ ?_, fun x hx y ↦ ?_⟩
    · have hxy := h x y
      change f (x ⊔ y) = f x ⊔ f y at hxy
      rw [hf_eq (x ⊔ y), hf_eq x, hf_eq y] at hxy
      simp only [hx, hy, ↓reduceIte] at hxy
      by_cases hmem : x ⊔ y ∈ Set.range a
      · simp only [hmem, ↓reduceIte] at hxy
        exact Or.inr hxy.symm
      · exact Or.inl hmem
    · have hxy := h x y
      change f (x ⊔ y) = f x ⊔ f y at hxy
      rw [hf_eq (x ⊔ y), hf_eq x] at hxy
      simp only [hx, ↓reduceIte, top_sup_eq] at hxy
      by_cases hmem : x ⊔ y ∈ Set.range a
      · exact Or.inl hmem
      · simp only [hmem, ↓reduceIte] at hxy
        exact Or.inr hxy
  · rintro ⟨h1, h2⟩ x y
    change f (x ⊔ y) = f x ⊔ f y
    rw [hf_eq (x ⊔ y), hf_eq x, hf_eq y]
    by_cases hx : x ∈ Set.range a <;> by_cases hy : y ∈ Set.range a
    · simp only [hx, hy, ↓reduceIte, sup_idem]
      by_cases hxy : x ⊔ y ∈ Set.range a
      · simp [hxy]
      · rcases h2 x hx y with hmem | htop
        · exact absurd hmem hxy
        · simp [htop]
    · simp only [hx, hy, ↓reduceIte, top_sup_eq]
      by_cases hxy : x ⊔ y ∈ Set.range a
      · simp [hxy]
      · rcases h2 x hx y with hmem | htop
        · exact absurd hmem hxy
        · simp [htop]
    · simp only [hx, hy, ↓reduceIte, sup_top_eq]
      by_cases hxy : x ⊔ y ∈ Set.range a
      · simp [hxy]
      · rw [sup_comm] at hxy ⊢
        rcases h2 y hy x with hmem | htop
        · exact absurd hmem hxy
        · simp [htop]
    · simp only [hx, hy, ↓reduceIte]
      by_cases hxy : x ⊔ y ∈ Set.range a
      · rcases h1 x y hx hy with hnot | htop
        · exact absurd hxy hnot
        · simp [htop]
      · simp [hxy]

/-- Non-vacuous intended-domain witness for `tupleReplace_inf_iff` on `Bool × Bool`:
mapping the two lower elements `{⊥, (true, false)}` to `⊥` preserves all meets
(`f(x ⊓ y) = f x ⊓ f y`) even though `(true, false)` lies strictly between `⊥` and `⊤`. -/
theorem ex_tuple_replace_inf_witness :
    ∀ x y : Bool × Bool,
      tupleReplace (fun i : Fin 2 ↦ match i with | 0 => (false, false) | 1 => (true, false))
          (fun _ ↦ ⊥) (x ⊓ y) =
        tupleReplace (fun i : Fin 2 ↦ match i with | 0 => (false, false) | 1 => (true, false))
          (fun _ ↦ ⊥) x ⊓
        tupleReplace (fun i : Fin 2 ↦ match i with | 0 => (false, false) | 1 => (true, false))
          (fun _ ↦ ⊥) y := by
  let a : Fin 2 → Bool × Bool :=
    fun i ↦ match i with | 0 => (false, false) | 1 => (true, false)
  change ∀ x y, tupleReplace a (fun _ ↦ ⊥) (x ⊓ y) =
    tupleReplace a (fun _ ↦ ⊥) x ⊓ tupleReplace a (fun _ ↦ ⊥) y
  rw [tupleReplace_inf_iff a]
  constructor
  · intro x y hx hy
    have hnot : ∀ z : Bool × Bool, z ∉ Set.range a ↔ z.2 = true := by
      intro z
      rcases z with ⟨z₁, z₂⟩
      constructor
      · intro hz
        cases z₁ <;> cases z₂
        · exact absurd ⟨0, rfl⟩ hz
        · rfl
        · exact absurd ⟨1, rfl⟩ hz
        · rfl
      · intro hz ⟨i, hi⟩
        fin_cases i <;> simp [a] at hi <;> simp [hi] at hz
    have hx2 := (hnot x).mp hx
    have hy2 := (hnot y).mp hy
    left
    rw [hnot]
    simp [Prod.inf_def, hx2, hy2]
  · intro x hx y
    rcases hx with ⟨i, rfl⟩
    left
    fin_cases i
    · refine ⟨0, ?_⟩
      change (false, false) ⊓ y = (false, false)
      exact bot_inf_eq y
    · rcases y with ⟨y₁, y₂⟩
      cases y₁ <;> cases y₂
      · exact ⟨0, by simp [a]⟩
      · exact ⟨0, by simp [a]⟩
      · exact ⟨1, by simp [a]⟩
      · exact ⟨1, by simp [a]⟩

end TupleReplaceLattice

/-! ### Subsection 4.1: Semi-orthocomplements -/

section Complements

/-- A lattice with top `⊤` and a distinguished family of minimal elements `M` is
*semi-orthocomplemented* if every `x : L` admits `y : L` with `x ⊔ y = ⊤` and `x ⊓ y ∈ M`. -/
def IsSemiOrthocomplemented (L : Type*) [Lattice L] [OrderTop L] (M : Set L) : Prop :=
  (∀ m ∈ M, IsMin m) ∧ ∀ x : L, ∃ y : L, x ⊔ y = ⊤ ∧ x ⊓ y ∈ M

/-- Definitional characterization of `IsSemiOrthocomplemented`. -/
theorem isSemiOrthocomplemented_def (L : Type*) [Lattice L] [OrderTop L] (M : Set L) :
    IsSemiOrthocomplemented L M ↔
      (∀ m ∈ M, IsMin m) ∧ ∀ x : L, ∃ y : L, x ⊔ y = ⊤ ∧ x ⊓ y ∈ M := Iff.rfl

/-- Section 4.1 proposition: $\bigcirc G(k)$ is semi-orthocomplemented with minimal set
`{botConcat G}` using the coordinatewise complement `xᶜ`. -/
theorem MultilayerConcat.isSemiOrthocomplemented {V C : Type*} {k : ℕ}
    (G : Fin k → ColoredLayer V C) :
    IsSemiOrthocomplemented (MultilayerConcat G) {botConcat G} := by
  refine ⟨fun m hm ↦ ?_, fun x ↦ ⟨xᶜ, sup_compl_eq_top, ?_⟩⟩
  · rw [Set.mem_singleton_iff.mp hm]
    exact isMin_bot
  · simp

/-- Furthermore, the coordinatewise complement `xᶜ` on $\bigcirc G(k)$ is an actual
orthocomplement: `x ⊔ xᶜ = ⊤`, `x ⊓ xᶜ = ⊥`, `xᶜᶜ = x`, and `x ≤ y → yᶜ ≤ xᶜ`. -/
theorem MultilayerConcat.compl_orthocomplement {V C : Type*} {k : ℕ}
    (G : Fin k → ColoredLayer V C) (x y : MultilayerConcat G) :
    (x ⊔ xᶜ = ⊤ ∧ x ⊓ xᶜ = ⊥) ∧ xᶜᶜ = x ∧ (x ≤ y → yᶜ ≤ xᶜ) :=
  ⟨⟨sup_compl_eq_top, inf_compl_eq_bot⟩, compl_compl x, fun h ↦ compl_le_compl h⟩

end Complements

/-! ### Subsection 4.2: Ideals in $\bigcirc G(k)$ and $MG^{\otimes C}$ -/

section Ideals

/-- Every lattice ideal in a finite lattice `L` is downward closed and closed under binary
joins; in particular, `Set.univ` is an order ideal in $\bigcirc G(k)$. -/
theorem MultilayerConcat.isIdeal_univ {V C : Type*} {k : ℕ} (G : Fin k → ColoredLayer V C) :
    Order.IsIdeal (Set.univ : Set (MultilayerConcat G)) :=
  ⟨fun _ _ _ _ ↦ trivial, ⟨⊥, trivial⟩, fun a _ b _ ↦ ⟨a ⊔ b, trivial, le_sup_left, le_sup_right⟩⟩

/-- Every principal subset in $\bigcirc G(k)$ formed by all concatenations below a fixed `u`
is an `Order.IsIdeal`. -/
theorem MultilayerConcat.isIdeal_Iic {V C : Type*} {k : ℕ} {G : Fin k → ColoredLayer V C}
    (u : MultilayerConcat G) : Order.IsIdeal (Set.Iic u) :=
  (Order.Ideal.principal u).isIdeal

private theorem isIdeal_of_top {P : Type*} [PartialOrder P] {I : Set P} (t : P)
    (ht : t ∈ I) (hmax : ∀ x ∈ I, x ≤ t) (hlow : IsLowerSet I) :
    Order.IsIdeal I :=
  ⟨hlow, ⟨t, ht⟩, fun x hx y hy ↦ ⟨t, ht, hmax x hx, hmax y hy⟩⟩

private def decListBlockRel {n : ℕ} (L₁ L₂ : List (Finset (Fin n))) : Prop :=
  ∃ (f : Fin L₁.length → Fin L₂.length),
    Monotone f ∧ Function.Surjective f ∧
      ∀ q : Fin L₂.length,
        L₂[q] = (Finset.univ.filter (fun p ↦ f p = q)).biUnion (fun p ↦ L₁[p])

private instance {n : ℕ} (L₁ L₂ : List (Finset (Fin n))) :
    Decidable (decListBlockRel L₁ L₂) :=
  inferInstanceAs <| Decidable
    (∃ (f : Fin L₁.length → Fin L₂.length),
      Monotone f ∧ Function.Surjective f ∧
        ∀ q : Fin L₂.length,
          L₂[q] = (Finset.univ.filter (fun p ↦ f p = q)).biUnion (fun p ↦ L₁[p]))

private theorem perm3Blocks_le_kgh_iff :
    ∀ l ∈ perm3Blocks,
      decListBlockRel l [({2} : Finset (Fin 3)), {0}, {1}] ↔ l = [{2}, {0}, {1}] := by
  decide

private theorem perm3Blocks_le_khg_iff :
    ∀ l ∈ perm3Blocks,
      decListBlockRel l [({2} : Finset (Fin 3)), {1}, {0}] ↔ l = [{2}, {1}, {0}] := by
  decide

private theorem perm3Blocks_le_hkg_iff :
    ∀ l ∈ perm3Blocks,
      decListBlockRel l [({1} : Finset (Fin 3)), {2}, {0}] ↔ l = [{1}, {2}, {0}] := by
  decide

private theorem perm3Blocks_le_k_gh_iff :
    ∀ l ∈ perm3Blocks,
      decListBlockRel l [({2} : Finset (Fin 3)), {0, 1}] ↔
        l ∈ ([ [({2} : Finset (Fin 3)), {0}, {1}],
               [({2} : Finset (Fin 3)), {1}, {0}],
               [({2} : Finset (Fin 3)), {0, 1}] ] : List (List (Finset (Fin 3)))) := by
  decide

private theorem perm3Blocks_le_kh_g_iff :
    ∀ l ∈ perm3Blocks,
      decListBlockRel l [({2, 1} : Finset (Fin 3)), {0}] ↔
        l ∈ ([ [({2} : Finset (Fin 3)), {1}, {0}],
               [({1} : Finset (Fin 3)), {2}, {0}],
               [({2, 1} : Finset (Fin 3)), {0}] ] : List (List (Finset (Fin 3)))) := by
  decide

private theorem perm3_le_pair_le_k_gh :
    decListBlockRel [({2} : Finset (Fin 3)), {0}, {1}] [{2}, {0, 1}] ∧
      decListBlockRel [({2} : Finset (Fin 3)), {1}, {0}] [{2}, {0, 1}] := by
  decide

private theorem mem_iff_blocks_mem {V C : Type*} {G : Fin 3 → ColoredLayer V C}
    {x y : PermConcat G} (h : y ≤ x) : decListBlockRel y.blocks x.blocks := by
  rcases h with ⟨f, hfm, hfs, hfb⟩
  exact ⟨f, hfm, hfs, hfb⟩

/-- In $MG^{\otimes C}$ ($k = 3$), the entire poset `Set.univ` is an `Order.IsIdeal` with
unique greatest element $G \odot H \odot K$. -/
theorem PermConcat.isIdeal_univ {V C : Type*} (G : Fin 3 → ColoredLayer V C) :
    Order.IsIdeal (Set.univ : Set (PermConcat G)) := by
  let top3 : PermConcat G := ⟨[{0, 1, 2}], by decide, by decide, by decide⟩
  have htop : ∀ x : PermConcat G, decListBlockRel x.blocks [{0, 1, 2}] := by
    intro x
    have hmem := mem_perm3Blocks_of_blocks x
    have hall : ∀ l ∈ perm3Blocks, decListBlockRel l [({0, 1, 2} : Finset (Fin 3))] := by
      decide
    exact hall x.blocks hmem
  refine isIdeal_of_top top3 trivial (fun x _ ↦ ?_) (fun _ _ _ _ ↦ trivial)
  rcases htop x with ⟨f, hfm, hfs, hfb⟩
  exact ⟨f, hfm, hfs, hfb⟩

/-- Section 4.2 first nontrivial diagram ideal in $MG^{\otimes C}$ ($k = 3$):
$\{K \otimes G \otimes H,\, K \otimes H \otimes G,\, K \otimes G \odot H\}$ is an order ideal
(downward closed and upward directed with top $K \otimes G \odot H$). -/
theorem PermConcat.ex_ideal_pair {V C : Type*} (G : Fin 3 → ColoredLayer V C) :
    let kgh : PermConcat G := ⟨[{2}, {0}, {1}], by decide, by decide, by decide⟩
    let khg : PermConcat G := ⟨[{2}, {1}, {0}], by decide, by decide, by decide⟩
    let k_gh : PermConcat G := ⟨[{2}, {0, 1}], by decide, by decide, by decide⟩
    Order.IsIdeal ({kgh, khg, k_gh} : Set (PermConcat G)) := by
  intro kgh khg k_gh
  refine isIdeal_of_top k_gh (Or.inr (Or.inr rfl)) ?_ ?_
  · rintro x (rfl | rfl | rfl)
    · rcases perm3_le_pair_le_k_gh.1 with ⟨f, hfm, hfs, hfb⟩
      exact ⟨f, hfm, hfs, hfb⟩
    · rcases perm3_le_pair_le_k_gh.2 with ⟨f, hfm, hfs, hfb⟩
      exact ⟨f, hfm, hfs, hfb⟩
    · exact le_rfl
  · intro x y hyx hxmem
    have hyb : decListBlockRel y.blocks x.blocks := mem_iff_blocks_mem hyx
    have hymem := mem_perm3Blocks_of_blocks y
    rcases hxmem with rfl | rfl | rfl
    · have hbl : y.blocks = [{2}, {0}, {1}] :=
        (perm3Blocks_le_kgh_iff y.blocks hymem).mp hyb
      exact Or.inl (PermConcat.ext hbl)
    · have hbl : y.blocks = [{2}, {1}, {0}] :=
        (perm3Blocks_le_khg_iff y.blocks hymem).mp hyb
      exact Or.inr (Or.inl (PermConcat.ext hbl))
    · have hbl := (perm3Blocks_le_k_gh_iff y.blocks hymem).mp hyb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbl
      rcases hbl with h | h | h
      · exact Or.inl (PermConcat.ext h)
      · exact Or.inr (Or.inl (PermConcat.ext h))
      · exact Or.inr (Or.inr (PermConcat.ext h))

/-- In $MG^{\otimes C}$ ($k = 3$), the 5-element subgraph from Section 4.2 Example 4.2's
second diagram $\{K \otimes G \otimes H,\, K \otimes H \otimes G,\, H \otimes K \otimes G,\,
K \otimes G \odot H,\, K \odot H \otimes G\}$ is a lower set (`IsLowerSet`). Note that
`{2, 1} = {1, 2}` since $\odot$ is commutative; closing it to an order ideal with the common
upper bound $K \odot G \odot H$ expands by downward closure to all of $MG^{\otimes C}$
(`isIdeal_univ`). -/
theorem PermConcat.ex_five_subgraph_is_lower_set {V C : Type*} (G : Fin 3 → ColoredLayer V C) :
    let kgh : PermConcat G := ⟨[{2}, {0}, {1}], by decide, by decide, by decide⟩
    let khg : PermConcat G := ⟨[{2}, {1}, {0}], by decide, by decide, by decide⟩
    let hkg : PermConcat G := ⟨[{1}, {2}, {0}], by decide, by decide, by decide⟩
    let k_gh : PermConcat G := ⟨[{2}, {0, 1}], by decide, by decide, by decide⟩
    let kh_g : PermConcat G := ⟨[{2, 1}, {0}], by decide, by decide, by decide⟩
    IsLowerSet ({kgh, khg, hkg, k_gh, kh_g} : Set (PermConcat G)) := by
  intro kgh khg hkg k_gh kh_g x y hyx hxmem
  have hyb : decListBlockRel y.blocks x.blocks := mem_iff_blocks_mem hyx
  have hymem := mem_perm3Blocks_of_blocks y
  rcases hxmem with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (PermConcat.ext ((perm3Blocks_le_kgh_iff y.blocks hymem).mp hyb))
  · exact Or.inr (Or.inl (PermConcat.ext ((perm3Blocks_le_khg_iff y.blocks hymem).mp hyb)))
  · exact Or.inr (Or.inr (Or.inl (PermConcat.ext ((perm3Blocks_le_hkg_iff y.blocks hymem).mp hyb))))
  · have hbl := (perm3Blocks_le_k_gh_iff y.blocks hymem).mp hyb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbl
    rcases hbl with h | h | h
    · exact Or.inl (PermConcat.ext h)
    · exact Or.inr (Or.inl (PermConcat.ext h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (PermConcat.ext h))))
  · have hbl := (perm3Blocks_le_kh_g_iff y.blocks hymem).mp hyb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbl
    rcases hbl with h | h | h
    · exact Or.inr (Or.inl (PermConcat.ext h))
    · exact Or.inr (Or.inr (Or.inl (PermConcat.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (PermConcat.ext h))))

end Ideals

end Papers.arxiv_2308_16630
