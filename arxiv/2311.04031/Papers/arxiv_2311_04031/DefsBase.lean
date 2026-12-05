module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Moses Ganardi, Anthony
   W. Lin, Georg Zetzsche, "Ramsey Quantifiers in Linear Arithmetics", arXiv:2311.04031,
   https://arxiv.org/abs/2311.04031. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Combinatorics.InfiniteGraphRamsey
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith

/-!
# Ramsey Quantifier and Boolean Formula Foundations (`arXiv:2311.04031`)

This module defines the directed Ramsey quantifier `HasInfiniteClique`, infinite Ramsey subsequence
helpers, and propositional Boolean formulas `BoolFormula` with their semantic API lemmas.

## Main definitions

* `HasInfiniteClique`: the directed Ramsey quantifier `∃^ram x, y : R x y`.
* `BoolFormula`: propositional Boolean combinations over an arbitrary atom type.

## Main results

* `infinite_graph_ramsey`: direct invocation of `Cslib.infinite_graph_ramsey` (Ramsey's theorem,
  `main.tex:825-827`).
* `ramsey_subseq` and `pigeonhole_subseq`: monochromatic subsequence extraction.
* `hasInfiniteClique_or_iff`: disjunction splitting under the Ramsey quantifier
  (`main.tex:828-829`).
* `hasInfiniteClique_prod_iff`: splitting a product-domain Ramsey quantifier into coordinate cases.
-/

public section

namespace Papers.arxiv_2311_04031

/-! ### Ramsey Quantifier and Infinite Ramsey Helpers -/

/-- The directed Ramsey quantifier `∃^ram x, y : R x y`: there exists an infinite sequence of
pairwise distinct elements `a : ℕ → α` such that `R (a i) (a j)` holds for all `i < j`. -/
@[expose] def HasInfiniteClique {α : Type*} (R : α → α → Prop) : Prop :=
  ∃ a : ℕ → α, Function.Injective a ∧ ∀ ⦃i j : ℕ⦄, i < j → R (a i) (a j)

/-- Characterization of `HasInfiniteClique`. -/
theorem hasInfiniteClique_iff {α : Type*} (R : α → α → Prop) :
    HasInfiniteClique R ↔ ∃ a : ℕ → α, Function.Injective a ∧ ∀ ⦃i j : ℕ⦄, i < j → R (a i) (a j) :=
  Iff.rfl

/-- Infinite graph Ramsey's theorem (`main.tex:825-827`, citing Ramsey 1930), recalling
`Cslib.infinite_graph_ramsey`. -/
theorem infinite_graph_ramsey {Vertex Color : Type*} [Infinite Vertex] [Finite Color]
    (color : Finset Vertex → Color) :
    ∃ c : Color, ∃ s : Set Vertex, s.Infinite ∧
      ∀ e : Finset Vertex, e.card = 2 → ↑e ⊆ s → color e = c :=
  Cslib.infinite_graph_ramsey color

/-- Given a finite coloring of pairs `(i, j)` with `i < j` in `ℕ`, there is a strictly increasing
subsequence `f : ℕ → ℕ` and a color `c` such that `color (f i) (f j) = c` for all `i < j`. -/
theorem ramsey_subseq {C : Type*} [Finite C] (color : ℕ → ℕ → C) :
    ∃ (c : C) (f : ℕ → ℕ), StrictMono f ∧ ∀ ⦃i j : ℕ⦄, i < j → color (f i) (f j) = c := by
  classical
  let eColor : Finset ℕ → Option C := fun e =>
    if h : e.card = 2 then
      some (color (e.min' (Finset.card_pos.mp (by omega)))
        (e.max' (Finset.card_pos.mp (by omega))))
    else none
  obtain ⟨oc, s, hs_inf, hs_col⟩ := Cslib.infinite_graph_ramsey eColor
  let f : ℕ → ℕ := Nat.nth (· ∈ s)
  have hf_mono : StrictMono f := Nat.nth_strictMono hs_inf
  have hf_mem : ∀ n, f n ∈ s := fun n => Nat.nth_mem_of_infinite hs_inf n
  have h01 : f 0 < f 1 := hf_mono (by omega)
  have hpair01 : ({f 0, f 1} : Finset ℕ).card = 2 := Finset.card_pair h01.ne
  have hsub01 : (({f 0, f 1} : Finset ℕ) : Set ℕ) ⊆ s := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> exact hf_mem _
  have hoc01 : eColor {f 0, f 1} = oc := hs_col {f 0, f 1} hpair01 hsub01
  have hmin01 : ({f 0, f 1} : Finset ℕ).min' (Finset.card_pos.mp (by omega)) = f 0 := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (by simp)
    · apply Finset.le_min'
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> omega
  have hmax01 : ({f 0, f 1} : Finset ℕ).max' (Finset.card_pos.mp (by omega)) = f 1 := by
    apply le_antisymm
    · apply Finset.max'_le
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> omega
    · exact Finset.le_max' _ _ (by simp)
  have hoc_eq : oc = some (color (f 0) (f 1)) := by
    rw [← hoc01]
    simp only [eColor, hpair01, ↓reduceDIte, hmin01, hmax01]
  refine ⟨color (f 0) (f 1), f, hf_mono, fun i j hij => ?_⟩
  have hlt : f i < f j := hf_mono hij
  have hcard : ({f i, f j} : Finset ℕ).card = 2 := Finset.card_pair hlt.ne
  have hsub : (({f i, f j} : Finset ℕ) : Set ℕ) ⊆ s := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> exact hf_mem _
  have hcol := hs_col {f i, f j} hcard hsub
  have hmin : ({f i, f j} : Finset ℕ).min' (Finset.card_pos.mp (by omega)) = f i := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (by simp)
    · apply Finset.le_min'
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> omega
  have hmax : ({f i, f j} : Finset ℕ).max' (Finset.card_pos.mp (by omega)) = f j := by
    apply le_antisymm
    · apply Finset.max'_le
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> omega
    · exact Finset.le_max' _ _ (by simp)
  rw [hoc_eq] at hcol
  simp only [eColor, hcard, ↓reduceDIte, hmin, hmax, Option.some.injEq] at hcol
  exact hcol

/-- Infinite pigeonhole principle for sequences: any finitely colored sequence `ℕ → C` has a
constant strictly increasing subsequence. -/
theorem pigeonhole_subseq {C : Type*} [Finite C] (color : ℕ → C) :
    ∃ (c : C) (f : ℕ → ℕ), StrictMono f ∧ ∀ i, color (f i) = c := by
  obtain ⟨c, s, hs_inf, -, hs_col⟩ :=
    Cslib.infinite_pigeonhole_principle color Set.infinite_univ
  refine ⟨c, Nat.nth (· ∈ s), Nat.nth_strictMono hs_inf, fun i => ?_⟩
  exact hs_col _ (Nat.nth_mem_of_infinite hs_inf i)

/-- Monotonicity of `HasInfiniteClique` in the relation. -/
theorem HasInfiniteClique.mono {α : Type*} {R S : α → α → Prop}
    (h : HasInfiniteClique R) (hRS : ∀ x y, R x y → S x y) : HasInfiniteClique S := by
  obtain ⟨a, ha_inj, ha_rel⟩ := h
  exact ⟨a, ha_inj, fun i j hij => hRS _ _ (ha_rel hij)⟩

/-- Passing to a strictly increasing subsequence preserves an infinite clique. -/
theorem HasInfiniteClique.comp_strictMono {α : Type*} {R : α → α → Prop} {a : ℕ → α}
    (ha_inj : Function.Injective a) (ha_rel : ∀ ⦃i j : ℕ⦄, i < j → R (a i) (a j))
    {f : ℕ → ℕ} (hf : StrictMono f) :
    Function.Injective (a ∘ f) ∧ ∀ ⦃i j : ℕ⦄, i < j → R (a (f i)) (a (f j)) :=
  ⟨ha_inj.comp hf.injective, fun _ _ hij => ha_rel (hf hij)⟩

/-- Ramsey quantifier commutes with finite existential disjunctions (`main.tex:828-829`). -/
theorem hasInfiniteClique_exists_iff {α ι : Type*} [Finite ι] (R : ι → α → α → Prop) :
    HasInfiniteClique (fun x y => ∃ i : ι, R i x y) ↔ ∃ i : ι, HasInfiniteClique (R i) := by
  classical
  constructor
  · rintro ⟨a, ha_inj, ha_rel⟩
    by_cases hne : Nonempty ι
    · have := hne
      let col : ℕ → ℕ → ι := fun i j =>
        if hij : i < j then Classical.choose (ha_rel hij) else Classical.arbitrary ι
      obtain ⟨c, f, hf_mono, hf_col⟩ := ramsey_subseq col
      refine ⟨c, a ∘ f, ha_inj.comp hf_mono.injective, fun i j hij => ?_⟩
      have hlt : f i < f j := hf_mono hij
      have hspec := Classical.choose_spec (ha_rel hlt)
      have hceq : col (f i) (f j) = c := hf_col hij
      simp only [col, hlt, ↓reduceDIte] at hceq
      rwa [← hceq]
    · exfalso
      obtain ⟨i, -⟩ := ha_rel (show (0 : ℕ) < 1 by omega)
      exact hne ⟨i⟩
  · rintro ⟨i, h⟩
    exact h.mono fun x y hxy => ⟨i, hxy⟩

/-- Ramsey quantifier distributes over binary disjunction (`main.tex:828-829`). -/
theorem hasInfiniteClique_or_iff {α : Type*} (R S : α → α → Prop) :
    HasInfiniteClique (fun x y => R x y ∨ S x y) ↔
      HasInfiniteClique R ∨ HasInfiniteClique S := by
  have h := hasInfiniteClique_exists_iff (ι := Bool) (fun b x y => if b then R x y else S x y)
  simp only [Bool.exists_bool, Bool.false_eq_true, ite_true, ite_false] at h
  rw [show (fun x y => R x y ∨ S x y) = (fun x y => S x y ∨ R x y) by
    funext x y; exact propext or_comm]
  rw [h, or_comm]

/-- Splitting a Ramsey quantifier over a product domain (`main.tex:1039-1049, 1772-1781`). -/
theorem hasInfiniteClique_prod_iff {α β : Type*} (R : α → α → Prop) (S : β → β → Prop) :
    HasInfiniteClique (fun p q : α × β => R p.1 q.1 ∧ S p.2 q.2) ↔
      (HasInfiniteClique R ∧ HasInfiniteClique S) ∨
      (HasInfiniteClique R ∧ ∃ b : β, S b b) ∨
      ((∃ a : α, R a a) ∧ HasInfiniteClique S) := by
  classical
  constructor
  · rintro ⟨p, hp_inj, hp_rel⟩
    let col : ℕ → ℕ → Bool × Bool := fun i j =>
      (decide ((p i).1 = (p j).1), decide ((p i).2 = (p j).2))
    obtain ⟨⟨b1, b2⟩, f, hf_mono, hf_col⟩ := ramsey_subseq col
    cases b1 <;> cases b2
    · left
      refine ⟨⟨fun i => (p (f i)).1, ?_, fun i j hij => (hp_rel (hf_mono hij)).1⟩,
              ⟨fun i => (p (f i)).2, ?_, fun i j hij => (hp_rel (hf_mono hij)).2⟩⟩
      · intro i j hij
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exfalso
          have hc := hf_col hlt
          simp only [col, Prod.mk.injEq, decide_eq_false_iff_not] at hc
          exact hc.1 hij
        · rfl
        · exfalso
          have hc := hf_col hgt
          simp only [col, Prod.mk.injEq, decide_eq_false_iff_not] at hc
          exact hc.1 hij.symm
      · intro i j hij
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exfalso
          have hc := hf_col hlt
          simp only [col, Prod.mk.injEq, decide_eq_false_iff_not] at hc
          exact hc.2 hij
        · rfl
        · exfalso
          have hc := hf_col hgt
          simp only [col, Prod.mk.injEq, decide_eq_false_iff_not] at hc
          exact hc.2 hij.symm
    · right; left
      refine ⟨⟨fun i => (p (f i)).1, ?_, fun i j hij => (hp_rel (hf_mono hij)).1⟩,
              ⟨(p (f 0)).2, ?_⟩⟩
      · intro i j hij
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exfalso
          have hc := hf_col hlt
          simp only [col, Prod.mk.injEq, decide_eq_false_iff_not] at hc
          exact hc.1 hij
        · rfl
        · exfalso
          have hc := hf_col hgt
          simp only [col, Prod.mk.injEq, decide_eq_false_iff_not] at hc
          exact hc.1 hij.symm
      · have h01 := hf_col (show (0 : ℕ) < 1 by omega)
        simp only [col, Prod.mk.injEq, decide_eq_true_eq] at h01
        have hrel := (hp_rel (hf_mono (show (0 : ℕ) < 1 by omega))).2
        rwa [← h01.2] at hrel
    · right; right
      refine ⟨⟨(p (f 0)).1, ?_⟩,
              ⟨fun i => (p (f i)).2, ?_, fun i j hij => (hp_rel (hf_mono hij)).2⟩⟩
      · have h01 := hf_col (show (0 : ℕ) < 1 by omega)
        simp only [col, Prod.mk.injEq, decide_eq_true_eq] at h01
        have hrel := (hp_rel (hf_mono (show (0 : ℕ) < 1 by omega))).1
        rwa [← h01.1] at hrel
      · intro i j hij
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exfalso
          have hc := hf_col hlt
          simp only [col, Prod.mk.injEq, decide_eq_false_iff_not] at hc
          exact hc.2 hij
        · rfl
        · exfalso
          have hc := hf_col hgt
          simp only [col, Prod.mk.injEq, decide_eq_false_iff_not] at hc
          exact hc.2 hij.symm
    · exfalso
      have h01 := hf_col (show (0 : ℕ) < 1 by omega)
      simp only [col, Prod.mk.injEq, decide_eq_true_eq] at h01
      have heq : p (f 0) = p (f 1) := Prod.ext h01.1 h01.2
      exact (hf_mono (show (0 : ℕ) < 1 by omega)).ne (hp_inj heq)
  · rintro (⟨⟨a, ha_inj, ha_rel⟩, ⟨b, _, hb_rel⟩⟩ |
            ⟨⟨a, ha_inj, ha_rel⟩, ⟨b, hb⟩⟩ |
            ⟨⟨a, ha⟩, ⟨b, hb_inj, hb_rel⟩⟩)
    · refine ⟨fun i => (a i, b i), fun i j hij => ha_inj (congrArg Prod.fst hij),
        fun i j hij => ⟨ha_rel hij, hb_rel hij⟩⟩
    · refine ⟨fun i => (a i, b), fun i j hij => ha_inj (congrArg Prod.fst hij),
        fun i j hij => ⟨ha_rel hij, hb⟩⟩
    · refine ⟨fun i => (a, b i), fun i j hij => hb_inj (congrArg Prod.snd hij),
        fun i j hij => ⟨ha, hb_rel hij⟩⟩

/-! ### Boolean Formulas -/

/-- Quantifier-free Boolean combinations over an arbitrary atom type `α`. -/
inductive BoolFormula (α : Type) where
  /-- An atomic formula. -/
  | atom (a : α)
  /-- Logical truth `⊤`. -/
  | tt
  /-- Logical falsity `⊥`. -/
  | ff
  /-- Negation `¬φ`. -/
  | not (φ : BoolFormula α)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : BoolFormula α)
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : BoolFormula α)
  deriving DecidableEq, Repr

namespace BoolFormula

/-- Implication `φ → ψ` encoded as `¬φ ∨ ψ`. -/
@[expose] def imp {α : Type} (φ ψ : BoolFormula α) : BoolFormula α :=
  .or (.not φ) ψ

/-- Biconditional `φ ↔ ψ`. -/
@[expose] def iff {α : Type} (φ ψ : BoolFormula α) : BoolFormula α :=
  .and (imp φ ψ) (imp ψ φ)

/-- Conjunction of a list of Boolean formulas. -/
@[expose] def conjList {α : Type} : List (BoolFormula α) → BoolFormula α
  | [] => .tt
  | [φ] => φ
  | φ :: rest => .and φ (conjList rest)

/-- Disjunction of a list of Boolean formulas. -/
@[expose] def disjList {α : Type} : List (BoolFormula α) → BoolFormula α
  | [] => .ff
  | [φ] => φ
  | φ :: rest => .or φ (disjList rest)

/-- Propositional semantics of a Boolean formula relative to an atom interpretation `v`. -/
@[expose] def eval {α : Type} (v : α → Prop) : BoolFormula α → Prop
  | .atom a => v a
  | .tt => True
  | .ff => False
  | .not φ => ¬ eval v φ
  | .and φ ψ => eval v φ ∧ eval v ψ
  | .or φ ψ => eval v φ ∨ eval v ψ

/-- Computable Boolean evaluation of a Boolean formula. -/
@[expose] def evalBool {α : Type} (v : α → Bool) : BoolFormula α → Bool
  | .atom a => v a
  | .tt => true
  | .ff => false
  | .not φ => !evalBool v φ
  | .and φ ψ => evalBool v φ && evalBool v ψ
  | .or φ ψ => evalBool v φ || evalBool v ψ

/-- Equivalence between `evalBool` and `eval`. -/
theorem evalBool_eq_true_iff {α : Type} (v : α → Bool) (φ : BoolFormula α) :
    φ.evalBool v = true ↔ φ.eval (fun a => v a = true) := by
  induction φ with
  | atom a => simp [evalBool, eval]
  | tt => simp [evalBool, eval]
  | ff => simp [evalBool, eval]
  | not φ ih => simp [evalBool, eval, ← ih]
  | and φ ψ ih₁ ih₂ => simp [evalBool, eval, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [evalBool, eval, ih₁, ih₂]

/-- Functorial action on atoms of a Boolean formula. -/
@[expose] def map {α β : Type} (f : α → β) : BoolFormula α → BoolFormula β
  | .atom a => .atom (f a)
  | .tt => .tt
  | .ff => .ff
  | .not φ => .not (φ.map f)
  | .and φ ψ => .and (φ.map f) (ψ.map f)
  | .or φ ψ => .or (φ.map f) (ψ.map f)

/-- Semantics of `BoolFormula.map`. -/
@[simp]
theorem eval_map {α β : Type} (f : α → β) (v : β → Prop) (φ : BoolFormula α) :
    (φ.map f).eval v ↔ φ.eval (v ∘ f) := by
  induction φ with
  | atom a => rfl
  | tt => rfl
  | ff => rfl
  | not φ ih => simp [map, eval, ih]
  | and φ ψ ih₁ ih₂ => simp [map, eval, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [map, eval, ih₁, ih₂]

/-- Semantics of `imp`. -/
@[simp]
theorem eval_imp {α : Type} (v : α → Prop) (φ ψ : BoolFormula α) :
    (φ.imp ψ).eval v ↔ (φ.eval v → ψ.eval v) := by
  simp only [imp, eval]
  tauto

/-- Semantics of `iff`. -/
@[simp]
theorem eval_iff {α : Type} (v : α → Prop) (φ ψ : BoolFormula α) :
    (φ.iff ψ).eval v ↔ (φ.eval v ↔ ψ.eval v) := by
  simp only [BoolFormula.iff, eval, eval_imp]
  tauto

/-- Semantics of `conjList`. -/
@[simp]
theorem eval_conjList {α : Type} (v : α → Prop) (l : List (BoolFormula α)) :
    (conjList l).eval v ↔ ∀ φ ∈ l, φ.eval v := by
  induction l with
  | nil => simp [conjList, eval]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [conjList]
    | cons ψ rest' =>
      simp only [conjList, eval, List.mem_cons, forall_eq_or_imp] at ih ⊢
      exact and_congr_right fun _ => ih

/-- Semantics of `disjList`. -/
@[simp]
theorem eval_disjList {α : Type} (v : α → Prop) (l : List (BoolFormula α)) :
    (disjList l).eval v ↔ ∃ φ ∈ l, φ.eval v := by
  induction l with
  | nil => simp [disjList, eval]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [disjList]
    | cons ψ rest' =>
      simp only [disjList, eval, List.mem_cons, exists_eq_or_imp] at ih ⊢
      exact or_congr_right ih

/-- Formula size parameterized by an atom size function. -/
@[expose] def size {α : Type} (atomSize : α → ℕ) : BoolFormula α → ℕ
  | .atom a => atomSize a + 1
  | .tt => 1
  | .ff => 1
  | .not φ => φ.size atomSize + 1
  | .and φ ψ => φ.size atomSize + ψ.size atomSize + 1
  | .or φ ψ => φ.size atomSize + ψ.size atomSize + 1

/-- Every Boolean formula has size at least `1`. -/
theorem one_le_size {α : Type} (atomSize : α → ℕ) (φ : BoolFormula α) :
    1 ≤ φ.size atomSize := by
  cases φ <;> simp [size]

/-- Size of `conjList`. -/
theorem size_conjList_le {α : Type} (atomSize : α → ℕ) (l : List (BoolFormula α)) :
    (conjList l).size atomSize ≤ (l.map (size atomSize)).sum + l.length + 1 := by
  induction l with
  | nil => simp [conjList, size]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [conjList]; omega
    | cons ψ rest' =>
      simp only [conjList, size, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega

/-- Size of `disjList`. -/
theorem size_disjList_le {α : Type} (atomSize : α → ℕ) (l : List (BoolFormula α)) :
    (disjList l).size atomSize ≤ (l.map (size atomSize)).sum + l.length + 1 := by
  induction l with
  | nil => simp [disjList, size]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [disjList]; omega
    | cons ψ rest' =>
      simp only [disjList, size, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega

/-- List of all atom occurrences in preorder. -/
@[expose] def atoms {α : Type} : BoolFormula α → List α
  | .atom a => [a]
  | .tt => []
  | .ff => []
  | .not φ => φ.atoms
  | .and φ ψ => φ.atoms ++ ψ.atoms
  | .or φ ψ => φ.atoms ++ ψ.atoms

/-- Pushing negations inward to atoms (negation normal form with polarity tags `true` = positive,
`false` = negated). -/
@[expose] def toNNF {α : Type} (pol : Bool) : BoolFormula α → BoolFormula (Bool × α)
  | .atom a => .atom (pol, a)
  | .tt => if pol then .tt else .ff
  | .ff => if pol then .ff else .tt
  | .not φ => φ.toNNF (!pol)
  | .and φ ψ => if pol then .and (φ.toNNF true) (ψ.toNNF true)
                else .or (φ.toNNF false) (ψ.toNNF false)
  | .or φ ψ => if pol then .or (φ.toNNF true) (ψ.toNNF true)
               else .and (φ.toNNF false) (ψ.toNNF false)

/-- Semantics of `toNNF`. -/
theorem eval_toNNF {α : Type} (v : α → Prop) (pol : Bool) (φ : BoolFormula α) :
    (φ.toNNF pol).eval (fun p => if p.1 then v p.2 else ¬ v p.2) ↔
      if pol then φ.eval v else ¬ φ.eval v := by
  induction φ generalizing pol with
  | atom a => cases pol <;> simp [toNNF, eval]
  | tt => cases pol <;> simp [toNNF, eval]
  | ff => cases pol <;> simp [toNNF, eval]
  | not φ ih =>
    cases pol <;> simp [toNNF, eval, ih]
  | and φ ψ ih₁ ih₂ =>
    cases pol
    · simp only [toNNF, Bool.false_eq_true, ↓reduceIte, eval, ih₁ false, ih₂ false]
      tauto
    · simp only [toNNF, ↓reduceIte, eval, ih₁ true, ih₂ true]
  | or φ ψ ih₁ ih₂ =>
    cases pol
    · simp only [toNNF, Bool.false_eq_true, ↓reduceIte, eval, ih₁ false, ih₂ false]
      tauto
    · simp only [toNNF, ↓reduceIte, eval, ih₁ true, ih₂ true]

/-- A Boolean formula is positive (negation-free). -/
@[expose] def IsPositive {α : Type} : BoolFormula α → Prop
  | .atom _ => True
  | .tt => True
  | .ff => True
  | .not _ => False
  | .and φ ψ => φ.IsPositive ∧ ψ.IsPositive
  | .or φ ψ => φ.IsPositive ∧ ψ.IsPositive

/-- `toNNF` always produces a positive Boolean formula. -/
theorem isPositive_toNNF {α : Type} (pol : Bool) (φ : BoolFormula α) :
    (φ.toNNF pol).IsPositive := by
  induction φ generalizing pol with
  | atom _ => trivial
  | tt => cases pol <;> trivial
  | ff => cases pol <;> trivial
  | not φ ih => exact ih (!pol)
  | and φ ψ ih₁ ih₂ =>
    cases pol <;> exact ⟨ih₁ _, ih₂ _⟩
  | or φ ψ ih₁ ih₂ =>
    cases pol <;> exact ⟨ih₁ _, ih₂ _⟩

/-- Monotonicity of positive Boolean formulas in the atom valuation. -/
theorem IsPositive.eval_mono {α : Type} {φ : BoolFormula α} (hpos : φ.IsPositive)
    {v w : α → Prop} (hvw : ∀ a, v a → w a) (hφ : φ.eval v) : φ.eval w := by
  induction φ with
  | atom a => exact hvw a hφ
  | tt => trivial
  | ff => exact hφ
  | not _ => exact False.elim hpos
  | and φ ψ ih₁ ih₂ => exact ⟨ih₁ hpos.1 hφ.1, ih₂ hpos.2 hφ.2⟩
  | or φ ψ ih₁ ih₂ =>
    exact hφ.elim (fun h => Or.inl (ih₁ hpos.1 h)) (fun h => Or.inr (ih₂ hpos.2 h))

/-- `toNNF` does not increase formula size when signed atoms have the same size. -/
theorem size_toNNF_le {α : Type} (atomSize : α → ℕ) (pol : Bool) (φ : BoolFormula α) :
    (φ.toNNF pol).size (fun p => atomSize p.2) ≤ φ.size atomSize := by
  induction φ generalizing pol with
  | atom _ => simp [toNNF, size]
  | tt => cases pol <;> simp [toNNF, size]
  | ff => cases pol <;> simp [toNNF, size]
  | not φ ih =>
    have := ih (!pol)
    simp only [toNNF, size]
    omega
  | and φ ψ ih₁ ih₂ =>
    have h1 := ih₁ pol
    have h2 := ih₂ pol
    cases pol <;> simp only [toNNF, Bool.false_eq_true, ↓reduceIte, size] <;> omega
  | or φ ψ ih₁ ih₂ =>
    have h1 := ih₁ pol
    have h2 := ih₂ pol
    cases pol <;> simp only [toNNF, Bool.false_eq_true, ↓reduceIte, size] <;> omega

/-- Positive Boolean formula evaluation depends only on atom occurrences in `φ.atoms`. -/
theorem eval_congr_atoms {α : Type} {φ : BoolFormula α} {v w : α → Prop}
    (h : ∀ a ∈ φ.atoms, v a ↔ w a) : φ.eval v ↔ φ.eval w := by
  induction φ with
  | atom a => exact h a (by simp [atoms])
  | tt => rfl
  | ff => rfl
  | not φ ih => exact not_congr (ih fun a ha => h a ha)
  | and φ ψ ih₁ ih₂ =>
    exact and_congr (ih₁ fun a ha => h a (by simp [atoms, ha]))
      (ih₂ fun a ha => h a (by simp [atoms, ha]))
  | or φ ψ ih₁ ih₂ =>
    exact or_congr (ih₁ fun a ha => h a (by simp [atoms, ha]))
      (ih₂ fun a ha => h a (by simp [atoms, ha]))

/-- Indexed replacement of atom occurrences in preorder, returning the next index and rewritten
formula. Used to replace the `i`-th atom occurrence by an indicator constraint `q_i = 1`. -/
@[expose] def mapAtomsIdxAux {α β : Type} (f : ℕ → α → β) :
    ℕ → BoolFormula α → ℕ × BoolFormula β
  | idx, .atom a => (idx + 1, .atom (f idx a))
  | idx, .tt => (idx, .tt)
  | idx, .ff => (idx, .ff)
  | idx, .not φ =>
    let (idx', φ') := mapAtomsIdxAux f idx φ
    (idx', .not φ')
  | idx, .and φ ψ =>
    let (idx₁, φ') := mapAtomsIdxAux f idx φ
    let (idx₂, ψ') := mapAtomsIdxAux f idx₁ ψ
    (idx₂, .and φ' ψ')
  | idx, .or φ ψ =>
    let (idx₁, φ') := mapAtomsIdxAux f idx φ
    let (idx₂, ψ') := mapAtomsIdxAux f idx₁ ψ
    (idx₂, .or φ' ψ')

/-- The index advance of `mapAtomsIdxAux` equals the number of atom occurrences. -/
theorem mapAtomsIdxAux_fst {α β : Type} (f : ℕ → α → β) (idx : ℕ) (φ : BoolFormula α) :
    (mapAtomsIdxAux f idx φ).1 = idx + φ.atoms.length := by
  induction φ generalizing idx with
  | atom _ => simp [mapAtomsIdxAux, atoms]
  | tt => simp [mapAtomsIdxAux, atoms]
  | ff => simp [mapAtomsIdxAux, atoms]
  | not φ ih => simp [mapAtomsIdxAux, atoms, ih]
  | and φ ψ ih₁ ih₂ =>
    simp only [mapAtomsIdxAux, atoms, List.length_append]
    rw [ih₂, ih₁, Nat.add_assoc]
  | or φ ψ ih₁ ih₂ =>
    simp only [mapAtomsIdxAux, atoms, List.length_append]
    rw [ih₂, ih₁, Nat.add_assoc]

/-- Semantics of `mapAtomsIdxAux` when every atom occurrence `k` with `idx ≤ k < idx + |atoms|`
agrees under `v` and `w`. -/
theorem eval_mapAtomsIdxAux {α β : Type} (f : ℕ → α → β) (v : α → Prop) (w : β → Prop)
    (idx : ℕ) (φ : BoolFormula α)
    (h : ∀ (k : ℕ) (hk : k < φ.atoms.length), w (f (idx + k) φ.atoms[k]) ↔ v φ.atoms[k]) :
    (mapAtomsIdxAux f idx φ).2.eval w ↔ φ.eval v := by
  induction φ generalizing idx with
  | atom a =>
    simpa [mapAtomsIdxAux, eval, atoms] using h 0 (by simp [atoms])
  | tt => rfl
  | ff => rfl
  | not φ ih =>
    simp only [mapAtomsIdxAux, eval]
    exact not_congr (ih idx h)
  | and φ ψ ih₁ ih₂ =>
    simp only [mapAtomsIdxAux, eval]
    apply and_congr
    · apply ih₁ idx
      intro k hk
      have hk' : k < (φ.atoms ++ ψ.atoms).length := by simp [hk, Nat.lt_add_right]
      simpa [atoms, List.getElem_append_left hk] using h k hk'
    · rw [mapAtomsIdxAux_fst]
      apply ih₂ (idx + φ.atoms.length)
      intro k hk
      have hk' : φ.atoms.length + k < (φ.atoms ++ ψ.atoms).length := by
        simp only [List.length_append]; omega
      have hget : (φ.atoms ++ ψ.atoms)[φ.atoms.length + k]'hk' = ψ.atoms[k]'hk := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      have hspec := h (φ.atoms.length + k) hk'
      simp only [atoms] at hspec
      rw [hget, ← Nat.add_assoc] at hspec
      exact hspec
  | or φ ψ ih₁ ih₂ =>
    simp only [mapAtomsIdxAux, eval]
    apply or_congr
    · apply ih₁ idx
      intro k hk
      have hk' : k < (φ.atoms ++ ψ.atoms).length := by simp [hk, Nat.lt_add_right]
      simpa [atoms, List.getElem_append_left hk] using h k hk'
    · rw [mapAtomsIdxAux_fst]
      apply ih₂ (idx + φ.atoms.length)
      intro k hk
      have hk' : φ.atoms.length + k < (φ.atoms ++ ψ.atoms).length := by
        simp only [List.length_append]; omega
      have hget : (φ.atoms ++ ψ.atoms)[φ.atoms.length + k]'hk' = ψ.atoms[k]'hk := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      have hspec := h (φ.atoms.length + k) hk'
      simp only [atoms] at hspec
      rw [hget, ← Nat.add_assoc] at hspec
      exact hspec

/-- Replace atom occurrences by index starting at `0`. -/
@[expose] def mapAtomsIdx {α β : Type} (f : ℕ → α → β) (φ : BoolFormula α) : BoolFormula β :=
  (mapAtomsIdxAux f 0 φ).2

/-- Semantics of `mapAtomsIdx`. -/
theorem eval_mapAtomsIdx {α β : Type} (f : ℕ → α → β) (v : α → Prop) (w : β → Prop)
    (φ : BoolFormula α)
    (h : ∀ (k : ℕ) (hk : k < φ.atoms.length), w (f k φ.atoms[k]) ↔ v φ.atoms[k]) :
    (φ.mapAtomsIdx f).eval w ↔ φ.eval v := by
  simpa [mapAtomsIdx] using eval_mapAtomsIdxAux f v w 0 φ (by simpa using h)

/-- `mapAtomsIdxAux` preserves positivity. -/
theorem isPositive_mapAtomsIdxAux {α β : Type} (f : ℕ → α → β) (idx : ℕ)
    {φ : BoolFormula α} (hpos : φ.IsPositive) : (mapAtomsIdxAux f idx φ).2.IsPositive := by
  induction φ generalizing idx with
  | atom _ => trivial
  | tt => trivial
  | ff => trivial
  | not _ => exact False.elim hpos
  | and φ ψ ih₁ ih₂ => exact ⟨ih₁ idx hpos.1, ih₂ _ hpos.2⟩
  | or φ ψ ih₁ ih₂ => exact ⟨ih₁ idx hpos.1, ih₂ _ hpos.2⟩

/-- Monotonicity of `mapAtomsIdx` on positive formulas: if `φ` is positive and `w (f k a_k)`
implies `v a_k` whenever `w (f k a_k)` holds, then `(φ.mapAtomsIdx f).eval w → φ.eval v`. -/
theorem IsPositive.eval_of_mapAtomsIdx {α β : Type} {φ : BoolFormula α} (hpos : φ.IsPositive)
    (f : ℕ → α → β) (v : α → Prop) (w : β → Prop)
    (h : ∀ (k : ℕ) (hk : k < φ.atoms.length), w (f k φ.atoms[k]) → v φ.atoms[k])
    (hw : (φ.mapAtomsIdx f).eval w) : φ.eval v := by
  have aux : ∀ (idx : ℕ) (ψ : BoolFormula α), ψ.IsPositive →
      (∀ (k : ℕ) (hk : k < ψ.atoms.length), w (f (idx + k) ψ.atoms[k]) → v ψ.atoms[k]) →
      (mapAtomsIdxAux f idx ψ).2.eval w → ψ.eval v := by
    intro idx ψ hψ
    induction ψ generalizing idx with
    | atom a =>
      intro hk hw'
      exact hk 0 (by simp [atoms]) (by simpa [mapAtomsIdxAux, eval, atoms] using hw')
    | tt => intro _ _; trivial
    | ff => intro _ hw'; exact hw'
    | not _ => exact False.elim hψ
    | and ψ₁ ψ₂ ih₁ ih₂ =>
      intro hk hw'
      simp only [mapAtomsIdxAux, eval] at hw'
      constructor
      · apply ih₁ idx hψ.1
        · intro k hk₁
          have hk' : k < (ψ₁.atoms ++ ψ₂.atoms).length := by simp [hk₁, Nat.lt_add_right]
          simpa [atoms, List.getElem_append_left hk₁] using hk k hk'
        · exact hw'.1
      · apply ih₂ (idx + ψ₁.atoms.length) hψ.2
        · intro k hk₂
          have hk' : ψ₁.atoms.length + k < (ψ₁.atoms ++ ψ₂.atoms).length := by
            simp only [List.length_append]; omega
          have hget : (ψ₁.atoms ++ ψ₂.atoms)[ψ₁.atoms.length + k]'hk' = ψ₂.atoms[k]'hk₂ := by
            rw [List.getElem_append_right (Nat.le_add_right _ _)]
            simp
          have hspec := hk (ψ₁.atoms.length + k) hk'
          simp only [atoms] at hspec
          rw [hget, ← Nat.add_assoc] at hspec
          exact hspec
        · rw [← mapAtomsIdxAux_fst f idx ψ₁]
          exact hw'.2
    | or ψ₁ ψ₂ ih₁ ih₂ =>
      intro hk hw'
      simp only [mapAtomsIdxAux, eval] at hw'
      rcases hw' with h1 | h2
      · left
        apply ih₁ idx hψ.1
        · intro k hk₁
          have hk' : k < (ψ₁.atoms ++ ψ₂.atoms).length := by simp [hk₁, Nat.lt_add_right]
          simpa [atoms, List.getElem_append_left hk₁] using hk k hk'
        · exact h1
      · right
        apply ih₂ (idx + ψ₁.atoms.length) hψ.2
        · intro k hk₂
          have hk' : ψ₁.atoms.length + k < (ψ₁.atoms ++ ψ₂.atoms).length := by
            simp only [List.length_append]; omega
          have hget : (ψ₁.atoms ++ ψ₂.atoms)[ψ₁.atoms.length + k]'hk' = ψ₂.atoms[k]'hk₂ := by
            rw [List.getElem_append_right (Nat.le_add_right _ _)]
            simp
          have hspec := hk (ψ₁.atoms.length + k) hk'
          simp only [atoms] at hspec
          rw [hget, ← Nat.add_assoc] at hspec
          exact hspec
        · rw [← mapAtomsIdxAux_fst f idx ψ₁]
          exact h2
  exact aux 0 φ hpos (by simpa using h) hw

/-- Size bound for `mapAtomsIdxAux`. -/
theorem size_mapAtomsIdxAux_le {α β : Type} (f : ℕ → α → β) (sA : α → ℕ) (sB : β → ℕ)
    (C : ℕ) (hC : ∀ k a, sB (f k a) ≤ C * sA a + C) (idx : ℕ) (φ : BoolFormula α) :
    (mapAtomsIdxAux f idx φ).2.size sB ≤ (C + 1) * φ.size sA := by
  induction φ generalizing idx with
  | atom a =>
    have := hC idx a
    simp only [mapAtomsIdxAux, size]
    nlinarith
  | tt => simp [mapAtomsIdxAux, size]
  | ff => simp [mapAtomsIdxAux, size]
  | not φ ih =>
    have := ih idx
    simp only [mapAtomsIdxAux, size]
    nlinarith
  | and φ ψ ih₁ ih₂ =>
    have h1 := ih₁ idx
    have h2 := ih₂ (mapAtomsIdxAux f idx φ).1
    simp only [mapAtomsIdxAux, size]
    nlinarith
  | or φ ψ ih₁ ih₂ =>
    have h1 := ih₁ idx
    have h2 := ih₂ (mapAtomsIdxAux f idx φ).1
    simp only [mapAtomsIdxAux, size]
    nlinarith

/-! #### Constructor Equation & Semantic API Lemmas for `BoolFormula` -/

@[simp] theorem eval_atom {α : Type} (v : α → Prop) (a : α) :
    (atom a).eval v ↔ v a := Iff.rfl
@[simp] theorem eval_tt {α : Type} (v : α → Prop) : (tt : BoolFormula α).eval v := trivial
@[simp] theorem eval_ff {α : Type} (v : α → Prop) : ¬(ff : BoolFormula α).eval v := id
@[simp] theorem eval_not {α : Type} (v : α → Prop) (φ : BoolFormula α) :
    (not φ).eval v ↔ ¬φ.eval v := Iff.rfl
@[simp] theorem eval_and {α : Type} (v : α → Prop) (φ ψ : BoolFormula α) :
    (and φ ψ).eval v ↔ φ.eval v ∧ ψ.eval v := Iff.rfl
@[simp] theorem eval_or {α : Type} (v : α → Prop) (φ ψ : BoolFormula α) :
    (or φ ψ).eval v ↔ φ.eval v ∨ ψ.eval v := Iff.rfl

@[simp] theorem evalBool_atom {α : Type} (v : α → Bool) (a : α) :
    (atom a).evalBool v = v a := rfl
@[simp] theorem evalBool_tt {α : Type} (v : α → Bool) :
    (tt : BoolFormula α).evalBool v = true := rfl
@[simp] theorem evalBool_ff {α : Type} (v : α → Bool) :
    (ff : BoolFormula α).evalBool v = false := rfl
@[simp] theorem evalBool_not {α : Type} (v : α → Bool) (φ : BoolFormula α) :
    (not φ).evalBool v = !φ.evalBool v := rfl
@[simp] theorem evalBool_and {α : Type} (v : α → Bool) (φ ψ : BoolFormula α) :
    (and φ ψ).evalBool v = (φ.evalBool v && ψ.evalBool v) := rfl
@[simp] theorem evalBool_or {α : Type} (v : α → Bool) (φ ψ : BoolFormula α) :
    (or φ ψ).evalBool v = (φ.evalBool v || ψ.evalBool v) := rfl

@[simp] theorem map_atom {α β : Type} (f : α → β) (a : α) :
    (atom a).map f = atom (f a) := rfl
@[simp] theorem map_tt {α β : Type} (f : α → β) : (tt : BoolFormula α).map f = tt := rfl
@[simp] theorem map_ff {α β : Type} (f : α → β) : (ff : BoolFormula α).map f = ff := rfl
@[simp] theorem map_not {α β : Type} (f : α → β) (φ : BoolFormula α) :
    (not φ).map f = not (φ.map f) := rfl
@[simp] theorem map_and {α β : Type} (f : α → β) (φ ψ : BoolFormula α) :
    (and φ ψ).map f = and (φ.map f) (ψ.map f) := rfl
@[simp] theorem map_or {α β : Type} (f : α → β) (φ ψ : BoolFormula α) :
    (or φ ψ).map f = or (φ.map f) (ψ.map f) := rfl
@[simp] theorem map_imp {α β : Type} (f : α → β) (φ ψ : BoolFormula α) :
    (imp φ ψ).map f = imp (φ.map f) (ψ.map f) := rfl

@[simp] theorem size_atom {α : Type} (s : α → ℕ) (a : α) : (atom a).size s = s a + 1 := rfl
@[simp] theorem size_tt {α : Type} (s : α → ℕ) : (tt : BoolFormula α).size s = 1 := rfl
@[simp] theorem size_ff {α : Type} (s : α → ℕ) : (ff : BoolFormula α).size s = 1 := rfl
@[simp] theorem size_not {α : Type} (s : α → ℕ) (φ : BoolFormula α) :
    (not φ).size s = φ.size s + 1 := rfl
@[simp] theorem size_and {α : Type} (s : α → ℕ) (φ ψ : BoolFormula α) :
    (and φ ψ).size s = φ.size s + ψ.size s + 1 := rfl
@[simp] theorem size_or {α : Type} (s : α → ℕ) (φ ψ : BoolFormula α) :
    (or φ ψ).size s = φ.size s + ψ.size s + 1 := rfl
@[simp] theorem size_imp {α : Type} (s : α → ℕ) (φ ψ : BoolFormula α) :
    (imp φ ψ).size s = φ.size s + 1 + ψ.size s + 1 := rfl

@[simp] theorem atoms_atom {α : Type} (a : α) : (atom a).atoms = [a] := rfl
@[simp] theorem atoms_tt {α : Type} : (tt : BoolFormula α).atoms = [] := rfl
@[simp] theorem atoms_ff {α : Type} : (ff : BoolFormula α).atoms = [] := rfl
@[simp] theorem atoms_not {α : Type} (φ : BoolFormula α) : (not φ).atoms = φ.atoms := rfl
@[simp] theorem atoms_and {α : Type} (φ ψ : BoolFormula α) :
    (and φ ψ).atoms = φ.atoms ++ ψ.atoms := rfl
@[simp] theorem atoms_or {α : Type} (φ ψ : BoolFormula α) :
    (or φ ψ).atoms = φ.atoms ++ ψ.atoms := rfl
@[simp] theorem atoms_imp {α : Type} (φ ψ : BoolFormula α) :
    (imp φ ψ).atoms = φ.atoms ++ ψ.atoms := rfl

@[simp] theorem conjList_nil {α : Type} : conjList ([] : List (BoolFormula α)) = tt := rfl
@[simp] theorem conjList_singleton {α : Type} (φ : BoolFormula α) : conjList [φ] = φ := rfl
@[simp] theorem conjList_cons_cons {α : Type} (φ ψ : BoolFormula α) (rest : List (BoolFormula α)) :
    conjList (φ :: ψ :: rest) = and φ (conjList (ψ :: rest)) := rfl

@[simp] theorem disjList_nil {α : Type} : disjList ([] : List (BoolFormula α)) = ff := rfl
@[simp] theorem disjList_singleton {α : Type} (φ : BoolFormula α) : disjList [φ] = φ := rfl
@[simp] theorem disjList_cons_cons {α : Type} (φ ψ : BoolFormula α) (rest : List (BoolFormula α)) :
    disjList (φ :: ψ :: rest) = or φ (disjList (ψ :: rest)) := rfl

@[simp] theorem toNNF_atom {α : Type} (pol : Bool) (a : α) :
    (atom a).toNNF pol = atom (pol, a) := rfl
@[simp] theorem toNNF_tt {α : Type} (pol : Bool) :
    (tt : BoolFormula α).toNNF pol = if pol then tt else ff := rfl
@[simp] theorem toNNF_ff {α : Type} (pol : Bool) :
    (ff : BoolFormula α).toNNF pol = if pol then ff else tt := rfl
@[simp] theorem toNNF_not {α : Type} (pol : Bool) (φ : BoolFormula α) :
    (not φ).toNNF pol = φ.toNNF (!pol) := rfl
@[simp] theorem toNNF_and {α : Type} (pol : Bool) (φ ψ : BoolFormula α) :
    (and φ ψ).toNNF pol = if pol then and (φ.toNNF true) (ψ.toNNF true)
      else or (φ.toNNF false) (ψ.toNNF false) := rfl
@[simp] theorem toNNF_or {α : Type} (pol : Bool) (φ ψ : BoolFormula α) :
    (or φ ψ).toNNF pol = if pol then or (φ.toNNF true) (ψ.toNNF true)
      else and (φ.toNNF false) (ψ.toNNF false) := rfl

@[simp] theorem isPositive_atom {α : Type} (a : α) : (atom a).IsPositive := trivial
@[simp] theorem isPositive_tt {α : Type} : (tt : BoolFormula α).IsPositive := trivial
@[simp] theorem isPositive_ff {α : Type} : (ff : BoolFormula α).IsPositive := trivial
@[simp] theorem isPositive_not {α : Type} (φ : BoolFormula α) : ¬(not φ).IsPositive := id
@[simp] theorem isPositive_and {α : Type} (φ ψ : BoolFormula α) :
    (and φ ψ).IsPositive ↔ φ.IsPositive ∧ ψ.IsPositive := Iff.rfl
@[simp] theorem isPositive_or {α : Type} (φ ψ : BoolFormula α) :
    (or φ ψ).IsPositive ↔ φ.IsPositive ∧ ψ.IsPositive := Iff.rfl

@[simp] theorem mapAtomsIdxAux_atom {α β : Type} (f : ℕ → α → β) (idx : ℕ) (a : α) :
    mapAtomsIdxAux f idx (atom a) = (idx + 1, atom (f idx a)) := rfl
@[simp] theorem mapAtomsIdxAux_tt {α β : Type} (f : ℕ → α → β) (idx : ℕ) :
    mapAtomsIdxAux f idx tt = (idx, tt) := rfl
@[simp] theorem mapAtomsIdxAux_ff {α β : Type} (f : ℕ → α → β) (idx : ℕ) :
    mapAtomsIdxAux f idx ff = (idx, ff) := rfl
@[simp] theorem mapAtomsIdxAux_not {α β : Type} (f : ℕ → α → β) (idx : ℕ) (φ : BoolFormula α) :
    mapAtomsIdxAux f idx (not φ) =
      let r := mapAtomsIdxAux f idx φ
      (r.1, not r.2) := rfl
@[simp] theorem mapAtomsIdxAux_and {α β : Type} (f : ℕ → α → β) (idx : ℕ)
    (φ ψ : BoolFormula α) :
    mapAtomsIdxAux f idx (and φ ψ) =
      let r₁ := mapAtomsIdxAux f idx φ
      let r₂ := mapAtomsIdxAux f r₁.1 ψ
      (r₂.1, and r₁.2 r₂.2) := rfl
@[simp] theorem mapAtomsIdxAux_or {α β : Type} (f : ℕ → α → β) (idx : ℕ)
    (φ ψ : BoolFormula α) :
    mapAtomsIdxAux f idx (or φ ψ) =
      let r₁ := mapAtomsIdxAux f idx φ
      let r₂ := mapAtomsIdxAux f r₁.1 ψ
      (r₂.1, or r₁.2 r₂.2) := rfl

/-- Explicit expansion of `imp` as `¬φ ∨ ψ`. -/
theorem imp_eq_or_not {α : Type} (φ ψ : BoolFormula α) : imp φ ψ = or (not φ) ψ := rfl

end BoolFormula

end Papers.arxiv_2311_04031
