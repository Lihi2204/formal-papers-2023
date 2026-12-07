module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Bašić, Paul Ellis, Dana C. Ernst,
   Danijela Popović, Nándor Sieben, "Categories of impartial rulegraphs and gamegraphs",
   arXiv:2312.00650, https://arxiv.org/abs/2312.00650v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00650.Basic

/-!
# Congruence Relations, Quotients, and First Isomorphism Theorems for Rulegraphs

This module formalizes the quotient theory of impartial rulegraphs and gamegraphs from
`arXiv:2312.00650`, building directly on `Papers.arxiv-2312.00650.Basic`:

1. **Congruence relations and extremal examples**:
   - `Con`, `Con.toSetoid`, `Con.of_forall_adj`, `Con.mk'`, `Con.adj_iff`, and the partial order
     `PartialOrder (Con R)` with bottom element `Con.diag` ($\Delta$).
   - Characterization `nabla_isCongruence_iff` of when the all-pairs relation $\nabla$ is a
     congruence (precisely when every position is terminal), plus `Con.ker` for the kernel of any
     out-neighborhood-preserving map.
2. **Quotient rulegraphs and no vertical collapse**:
   - `Rulegraph.quotientDigraph`, `quotient_compatible`, `Rulegraph.quotient`, `quotient_opt_eq`,
     and `quotient_isLoopless`.
   - Single-class option equality `opt_eq_of_nontrivial_disjoint` and
     `opt_eq_of_unique_nontrivial_class`.
   - Absence of vertical collapse `eq_of_isSubposition_of_con` and `con_start_iff_eq`.
3. **Quotient gamegraphs, valuations, and First Isomorphism Theorems**:
   - `Gamegraph.quotient`, `quotient_mk_optionPreserving`, `quotient_mk_surjective`, and
     `quotient_mk_start`.
   - Valuation invariance `valuation_eq_of_con` and specializations to `Rulegraph.nimNumber`,
     `Rulegraph.normalOutcome`, `Rulegraph.misereOutcome`, and `Rulegraph.fbd`.
   - `firstIsoTheorem` and `gamegraphFirstIsoTheorem`, together with nontrivial finite diamond
     witnesses.

## Main declarations

- `Con`, `Con.toSetoid`, `Con.of_forall_adj`, `Con.mk'`, `Con.adj_iff`, `Con.diag`,
  `nabla_isCongruence_iff`, `Con.ker`
- `Rulegraph.quotientDigraph`, `quotient_compatible`, `Rulegraph.quotient`, `quotient_opt_eq`,
  `quotient_isLoopless`
- `opt_eq_of_nontrivial_disjoint`, `opt_eq_of_unique_nontrivial_class`,
  `eq_of_isSubposition_of_con`, `con_start_iff_eq`
- `Gamegraph.quotient`, `quotient_mk_optionPreserving`, `quotient_mk_surjective`,
  `quotient_mk_start`
- `valuation_eq_of_con`, `Rulegraph.nimNumber_eq_of_con`, `Rulegraph.normalOutcome_eq_of_con`,
  `Rulegraph.misereOutcome_eq_of_con`, `Rulegraph.fbd_eq_of_con`
- `firstIsoTheorem`, `gamegraphFirstIsoTheorem`

## Source correspondence

- `main.tex`:
  - Congruence definition, $\Delta$, and $\nabla$: `Con`, `Con.diag`, `nabla_isCongruence_iff`,
    `Con.nabla`.
  - `\label{prop:kernel is congruence relation}`: `Con.ker`.
  - `\label{lem:compatible}` and `\label{prop:quotient is ruleset}`: `Rulegraph.quotientDigraph`,
    `quotient_compatible`, `Rulegraph.quotient`, `quotient_opt_eq`, `quotient_isLoopless`.
  - `\label{rem:mustEqual}`: `opt_eq_of_nontrivial_disjoint`, `opt_eq_of_unique_nontrivial_class`.
  - `\label{prop:noVerticalCollapse}` and quotient gamegraphs: `eq_of_isSubposition_of_con`,
    `con_start_iff_eq`, `Gamegraph.quotient`.
  - `\label{prop:quotientPreserves}` and `\label{prop:CongPreservesValuation}`:
    `quotient_mk_optionPreserving`, `quotient_mk_surjective`, `quotient_mk_start`,
    `valuation_eq_of_con`.
  - `\label{prop:fundamental homomorphism theorem}` and gamegraph isomorphism theorem:
    `firstIsoTheorem`, `gamegraphFirstIsoTheorem`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Relation Set

namespace Papers.arxiv_2312_00650

universe u v

/-! ### 1. Congruence relations on a rulegraph -/

section Congruence

/-- A *congruence relation* on a rulegraph `R` is an equivalence relation on `R` compatible with
passing to option sets in the quotient. -/
structure Con (R : Rulegraph.{u}) where
  /-- The underlying binary relation. -/
  rel : R → R → Prop
  /-- Proof that `rel` is an equivalence relation. -/
  iseqv : Equivalence rel
  /-- Compatibility with option sets in the quotient. -/
  compat : ∀ {p q : R}, rel p q →
    (Quotient.mk ⟨rel, iseqv⟩ '' R.opt p) = (Quotient.mk ⟨rel, iseqv⟩ '' R.opt q)

namespace Con

/-- The underlying `Setoid` of a congruence relation on `R`. -/
def toSetoid {R : Rulegraph.{u}} (c : Con R) : Setoid R := ⟨c.rel, c.iseqv⟩

instance {R : Rulegraph.{u}} : FunLike (Con R) R (R → Prop) where
  coe c := c.rel
  coe_injective c₁ c₂ h := by
    cases c₁ with
    | mk r₁ e₁ hc₁ =>
      cases c₂ with
      | mk r₂ e₂ hc₂ =>
        dsimp only at h
        subst h
        rfl

/-- Unfolding of the `FunLike` coercion of `Con R` to its underlying binary relation. -/
@[simp] theorem rel_eq_coe {R : Rulegraph.{u}} (c : Con R) : c.rel = c := rfl

/-- The map sending a congruence relation to its underlying binary relation is injective. -/
theorem ext' {R : Rulegraph.{u}} {c₁ c₂ : Con R} (h : (c₁ : R → R → Prop) = c₂) : c₁ = c₂ :=
  DFunLike.coe_injective h

/-- Extensionality for congruence relations on `R`. -/
@[ext] theorem ext {R : Rulegraph.{u}} {c₁ c₂ : Con R} (h : ∀ p q : R, c₁ p q ↔ c₂ p q) :
    c₁ = c₂ :=
  ext' (funext₂ fun p q ↦ propext (h p q))

/-- Two congruence relations are equal iff their coercions to functions are equal. -/
theorem coe_inj {R : Rulegraph.{u}} {c₁ c₂ : Con R} :
    (c₁ : R → R → Prop) = c₂ ↔ c₁ = c₂ :=
  DFunLike.coe_injective.eq_iff

/-- `Con.toSetoid` is injective. -/
theorem toSetoid_injective {R : Rulegraph.{u}} : Function.Injective (Con.toSetoid (R := R)) :=
  fun _ _ h ↦ ext fun p q ↦ iff_of_eq (congrArg (fun s : Setoid R ↦ s.r p q) h)

/-- Two congruence relations are equal iff their underlying `Setoid`s are equal. -/
@[simp] theorem toSetoid_inj {R : Rulegraph.{u}} {c₁ c₂ : Con R} :
    c₁.toSetoid = c₂.toSetoid ↔ c₁ = c₂ :=
  toSetoid_injective.eq_iff

/-- Relation evaluation on `c.toSetoid` coincides with `c`. -/
@[simp] theorem toSetoid_r {R : Rulegraph.{u}} (c : Con R) (p q : R) :
    c.toSetoid.r p q ↔ c p q := .rfl

/-- Quotient classes coincide iff the representatives are related by `c`. -/
theorem quotient_mk_eq_iff {R : Rulegraph.{u}} {c : Con R} {p q : R} :
    Quotient.mk c.toSetoid p = Quotient.mk c.toSetoid q ↔ c p q :=
  Quotient.eq

/-- Reflexivity of a congruence relation. -/
protected theorem refl {R : Rulegraph.{u}} (c : Con R) (p : R) : c p p := c.iseqv.refl p

/-- Symmetry of a congruence relation. -/
protected theorem symm {R : Rulegraph.{u}} (c : Con R) {p q : R} (hpq : c p q) : c q p :=
  c.iseqv.symm hpq

/-- Transitivity of a congruence relation. -/
protected theorem trans {R : Rulegraph.{u}} (c : Con R) {p q r : R}
    (hpq : c p q) (hqr : c q r) : c p r :=
  c.iseqv.trans hpq hqr

/-- Option-set compatibility expressed with `c.toSetoid` and `c p q`. -/
theorem compat' {R : Rulegraph.{u}} (c : Con R) {p q : R} (hpq : c p q) :
    Quotient.mk c.toSetoid '' R.opt p = Quotient.mk c.toSetoid '' R.opt q :=
  c.compat hpq

/-- Elementwise characterization of quotient option-set equality for any `Setoid R`. -/
theorem quotient_image_eq_iff_adj {R : Rulegraph.{u}} (s : Setoid R) (p q : R) :
    (Quotient.mk s '' R.opt p = Quotient.mk s '' R.opt q) ↔
      (∀ x : R, R.digraph.Adj p x → ∃ y : R, R.digraph.Adj q y ∧ s x y) ∧
        (∀ y : R, R.digraph.Adj q y → ∃ x : R, R.digraph.Adj p x ∧ s x y) := by
  constructor
  · intro heq
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have hmem : Quotient.mk s x ∈ Quotient.mk s '' R.opt q := by
        rw [← heq]; exact ⟨x, hx, rfl⟩
      rcases hmem with ⟨y, hy, hyx⟩
      exact ⟨y, hy, s.iseqv.symm (Quotient.eq.mp hyx)⟩
    · have hmem : Quotient.mk s y ∈ Quotient.mk s '' R.opt p := by
        rw [heq]; exact ⟨y, hy, rfl⟩
      rcases hmem with ⟨x, hx, hxy⟩
      exact ⟨x, hx, Quotient.eq.mp hxy⟩
  · rintro ⟨hpq, hqp⟩
    ext z
    obtain ⟨w, rfl⟩ := Quotient.exists_rep z
    constructor
    · rintro ⟨x, hx, hxw⟩
      obtain ⟨y, hy, hxy⟩ := hpq x hx
      exact ⟨y, hy, (Quotient.eq.mpr (s.iseqv.symm hxy)).trans hxw⟩
    · rintro ⟨y, hy, hyw⟩
      obtain ⟨x, hx, hxy⟩ := hqp y hy
      exact ⟨x, hx, (Quotient.eq.mpr hxy).trans hyw⟩

/-- Elementwise characterization of option-set compatibility for a congruence relation `c`. -/
theorem adj_iff {R : Rulegraph.{u}} {c : Con R} {p q : R} :
    (Quotient.mk c.toSetoid '' R.opt p = Quotient.mk c.toSetoid '' R.opt q) ↔
      (∀ x : R, R.digraph.Adj p x → ∃ y : R, R.digraph.Adj q y ∧ c x y) ∧
        (∀ y : R, R.digraph.Adj q y → ∃ x : R, R.digraph.Adj p x ∧ c x y) :=
  quotient_image_eq_iff_adj c.toSetoid p q

/-- If `c p q` and `x` is an option of `p`, then `q` has an option `y` congruent to `x`. -/
theorem exists_adj_of_con {R : Rulegraph.{u}} (c : Con R) {p q x : R}
    (hpq : c p q) (hpx : R.digraph.Adj p x) : ∃ y : R, R.digraph.Adj q y ∧ c x y :=
  (adj_iff.mp (c.compat' hpq)).1 x hpx

/-- Construct a congruence relation from an equivalence relation satisfying the two-sided
option-matching property. -/
def of_forall_adj {R : Rulegraph.{u}} (r : R → R → Prop) (hr : Equivalence r)
    (h : ∀ {p q : R}, r p q →
      (∀ x : R, R.digraph.Adj p x → ∃ y : R, R.digraph.Adj q y ∧ r x y) ∧
        (∀ y : R, R.digraph.Adj q y → ∃ x : R, R.digraph.Adj p x ∧ r x y)) : Con R where
  rel := r
  iseqv := hr
  compat hpq := (quotient_image_eq_iff_adj ⟨r, hr⟩ _ _).mpr (h hpq)

/-- Construct a congruence relation from a `Setoid R` satisfying one-sided option matching. -/
def mk' {R : Rulegraph.{u}} (s : Setoid R)
    (h : ∀ {p q : R}, s p q → ∀ x : R, R.digraph.Adj p x → ∃ y : R, R.digraph.Adj q y ∧ s x y) :
    Con R :=
  of_forall_adj s.r s.iseqv fun hpq ↦
    ⟨h hpq, fun y hy ↦ let ⟨x, hx, hyx⟩ := h (s.iseqv.symm hpq) y hy; ⟨x, hx, s.iseqv.symm hyx⟩⟩

instance {R : Rulegraph.{u}} : PartialOrder (Con R) where
  le c₁ c₂ := ∀ p q : R, c₁ p q → c₂ p q
  le_refl _ _ _ := id
  le_trans _ _ _ h₁₂ h₂₃ p q hpq := h₂₃ p q (h₁₂ p q hpq)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun p q ↦ ⟨h₁₂ p q, h₂₁ p q⟩

/-- Characterization of the partial order on `Con R`. -/
theorem le_def {R : Rulegraph.{u}} {c₁ c₂ : Con R} :
    c₁ ≤ c₂ ↔ ∀ p q : R, c₁ p q → c₂ p q := .rfl

end Con

end Congruence

/-! ### 2. Diagonal, trivial, and kernel congruence relations -/

section ExamplesAndKernel

/-- The diagonal congruence relation $\Delta$ on a rulegraph `R`, relating only equal positions. -/
def Con.diag (R : Rulegraph.{u}) : Con R where
  rel := Eq
  iseqv := eq_equivalence
  compat h := h ▸ rfl

/-- Membership characterization for `Con.diag`. -/
@[simp] theorem Con.diag_apply {R : Rulegraph.{u}} (p q : R) : Con.diag R p q ↔ p = q := .rfl

/-- The diagonal congruence is below every congruence relation on `R`. -/
theorem Con.diag_le {R : Rulegraph.{u}} (c : Con R) : Con.diag R ≤ c := by
  rintro p _ rfl
  exact c.refl p

instance {R : Rulegraph.{u}} : OrderBot (Con R) where
  bot := Con.diag R
  bot_le := Con.diag_le

/-- The bottom congruence relation on `R` is `Con.diag R`. -/
theorem Con.bot_eq_diag (R : Rulegraph.{u}) : (⊥ : Con R) = Con.diag R := rfl

/-- The all-pairs relation $\nabla$ on a rulegraph `R` satisfies congruence compatibility if and
only if every position of `R` is terminal. -/
theorem nabla_isCongruence_iff (R : Rulegraph.{u}) :
    (∀ {p q : R}, (fun _ _ ↦ True) p q →
      (Quotient.mk ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩ ''
          R.opt p) =
        (Quotient.mk ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩ ''
          R.opt q)) ↔
      ∀ p : R, R.IsTerminal p := by
  constructor
  · intro h p
    by_contra hp
    obtain ⟨q, -, hmin⟩ := R.wellFounded_flip.has_min Set.univ ⟨p, trivial⟩
    have hq : R.opt q = ∅ := by
      rw [← R.isTerminal_iff_opt_eq_empty]
      intro r hr
      exact hmin r trivial hr
    have heq :
        Quotient.mk ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩ ''
          R.opt p = ∅ := by
      rw [h (p := p) (q := q) trivial, hq, Set.image_empty]
    rw [Set.image_eq_empty, ← R.isTerminal_iff_opt_eq_empty] at heq
    exact hp heq
  · intro h p q _
    have hp : R.opt p = ∅ := R.isTerminal_iff_opt_eq_empty.mp (h p)
    have hq : R.opt q = ∅ := R.isTerminal_iff_opt_eq_empty.mp (h q)
    rw [hp, hq]

/-- There exists a congruence relation relating all pairs of positions on `R` iff every position
of `R` is terminal. -/
theorem exists_nabla_con_iff (R : Rulegraph.{u}) :
    (∃ c : Con R, ∀ p q : R, c p q) ↔ ∀ p : R, R.IsTerminal p := by
  constructor
  · rintro ⟨c, hc⟩ p
    by_contra hp
    obtain ⟨q, -, hmin⟩ := R.wellFounded_flip.has_min Set.univ ⟨p, trivial⟩
    have hq : R.opt q = ∅ := by
      rw [← R.isTerminal_iff_opt_eq_empty]
      intro r hr
      exact hmin r trivial hr
    have heq : Quotient.mk c.toSetoid '' R.opt p = ∅ := by
      rw [c.compat' (hc p q), hq, Set.image_empty]
    rw [Set.image_eq_empty, ← R.isTerminal_iff_opt_eq_empty] at heq
    exact hp heq
  · intro h
    exact ⟨{
      rel := fun _ _ ↦ True
      iseqv := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
      compat := (nabla_isCongruence_iff R).mpr h
    }, fun _ _ ↦ trivial⟩

/-- When every position of `R` is terminal, the all-pairs relation $\nabla$ forms a congruence
relation on `R`. -/
def Con.nabla (R : Rulegraph.{u}) (h : ∀ p : R, R.IsTerminal p) : Con R where
  rel := fun _ _ ↦ True
  iseqv := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
  compat := (nabla_isCongruence_iff R).mpr h

/-- Every congruence relation on an all-terminal rulegraph is bounded above by `Con.nabla`. -/
theorem Con.le_nabla (R : Rulegraph.{u}) (h : ∀ p : R, R.IsTerminal p) (c : Con R) :
    c ≤ Con.nabla R h :=
  fun _ _ _ ↦ trivial

/-- The kernel of an out-neighborhood-preserving map from a rulegraph `R` to a digraph `D` is a
congruence relation on `R`. -/
def Con.ker {R : Rulegraph.{u}} {W : Type*} {D : Digraph W} (α : R → W)
    (hα : ∀ p : R, D.outNeighborSet (α p) = α '' R.opt p) : Con R where
  rel p q := α p = α q
  iseqv := eq_equivalence.comap α
  compat {p q} hpq := by
    ext z
    obtain ⟨r, rfl⟩ := Quotient.exists_rep z
    simp only [Set.mem_image, Quotient.eq]
    change (∃ s ∈ R.opt p, α s = α r) ↔ ∃ t ∈ R.opt q, α t = α r
    have hmem_p : (∃ s ∈ R.opt p, α s = α r) ↔ α r ∈ D.outNeighborSet (α p) := by
      rw [hα p]; rfl
    have hmem_q : (∃ t ∈ R.opt q, α t = α r) ↔ α r ∈ D.outNeighborSet (α q) := by
      rw [hα q]; rfl
    rw [hmem_p, hmem_q, hpq]

/-- Relation characterization for `Con.ker`. -/
@[simp] theorem Con.ker_apply {R : Rulegraph.{u}} {W : Type*} {D : Digraph W} (α : R → W)
    (hα : ∀ p : R, D.outNeighborSet (α p) = α '' R.opt p) (p q : R) :
    Con.ker α hα p q ↔ α p = α q := .rfl

end ExamplesAndKernel

/-! ### 3. Quotient digraph and quotient rulegraph -/

section QuotientRulegraph

/-- The quotient digraph `R.quotientDigraph c` on `Quotient c.toSetoid`, with an arc from `x` to
`y` iff some representative of `x` has an option in `R` representing `y`. -/
def Rulegraph.quotientDigraph (R : Rulegraph.{u}) (c : Con R) :
    Digraph (Quotient c.toSetoid) where
  Adj x y := ∃ p q : R,
    Quotient.mk c.toSetoid p = x ∧ Quotient.mk c.toSetoid q = y ∧ R.digraph.Adj p q

/-- Definitional unfolding of `Rulegraph.quotientDigraph`. -/
lemma Rulegraph.quotientDigraph_def (R : Rulegraph.{u}) (c : Con R) :
    R.quotientDigraph c =
      ⟨fun x y ↦ ∃ p q : R,
        Quotient.mk c.toSetoid p = x ∧ Quotient.mk c.toSetoid q = y ∧ R.digraph.Adj p q⟩ := rfl

/-- Adjacency characterization for `Rulegraph.quotientDigraph`. -/
theorem Rulegraph.quotientDigraph_adj_iff (R : Rulegraph.{u}) (c : Con R)
    (x y : Quotient c.toSetoid) :
    (R.quotientDigraph c).Adj x y ↔
      ∃ p q : R, Quotient.mk c.toSetoid p = x ∧ Quotient.mk c.toSetoid q = y ∧ R.digraph.Adj p q :=
  .rfl

/-- If the class of `q` is an option of the class of `p` in `R.quotientDigraph c`, then `p` has an
option `r` congruent to `q`. -/
lemma quotient_compatible {R : Rulegraph.{u}} {c : Con R} {p q : R}
    (hadj : (R.quotientDigraph c).Adj (Quotient.mk c.toSetoid p) (Quotient.mk c.toSetoid q)) :
    ∃ r : R, R.digraph.Adj p r ∧ c r q := by
  rcases hadj with ⟨p', q', hp', hq', hpq'⟩
  have hcompat := c.compat' (Quotient.eq.mp hp')
  have hmem : Quotient.mk c.toSetoid q' ∈ Quotient.mk c.toSetoid '' R.opt p := by
    rw [← hcompat]
    exact ⟨q', hpq', rfl⟩
  rcases hmem with ⟨r, hpr, hrq'⟩
  exact ⟨r, hpr, Quotient.eq.mp (hrq'.trans hq')⟩

/-- Adjacency between equivalence classes in `R.quotientDigraph c`. -/
@[simp] theorem Rulegraph.quotientDigraph_adj_mk (R : Rulegraph.{u}) (c : Con R) (p q : R) :
    (R.quotientDigraph c).Adj (Quotient.mk c.toSetoid p) (Quotient.mk c.toSetoid q) ↔
      ∃ r : R, R.digraph.Adj p r ∧ c r q :=
  ⟨quotient_compatible, fun ⟨r, hpr, hrq⟩ ↦ ⟨p, r, rfl, Quotient.eq.mpr hrq, hpr⟩⟩

/-- The quotient digraph of a rulegraph has well-founded reverse adjacency. -/
theorem Rulegraph.quotientDigraph_wellFounded_flip (R : Rulegraph.{u}) (c : Con R) :
    WellFounded (flip (R.quotientDigraph c).Adj) := by
  have hmk : ∀ p : R, Acc (flip (R.quotientDigraph c).Adj) (Quotient.mk c.toSetoid p) := by
    intro p
    induction p using R.wellFounded_flip.induction with
    | h p ih =>
      refine Acc.intro (Quotient.mk c.toSetoid p) fun y hy ↦ ?_
      obtain ⟨q, rfl⟩ := Quotient.exists_rep y
      obtain ⟨r, hpr, hrq⟩ := quotient_compatible hy
      rw [← Quotient.eq.mpr hrq]
      exact ih r hpr
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨p, rfl⟩ := Quotient.exists_rep x
  exact hmk p

/-- The quotient rulegraph `R / c` associated to a congruence relation `c` on `R`. -/
def Rulegraph.quotient (R : Rulegraph.{u}) (c : Con R) : Rulegraph.{u} where
  carrier := Quotient c.toSetoid
  digraph := R.quotientDigraph c
  wellFounded_flip := R.quotientDigraph_wellFounded_flip c

/-- The underlying digraph of `R.quotient c` is `R.quotientDigraph c`. -/
theorem Rulegraph.quotient_digraph (R : Rulegraph.{u}) (c : Con R) :
    (R.quotient c).digraph = R.quotientDigraph c := rfl

/-- Adjacency between equivalence classes in `R.quotient c`. -/
@[simp] theorem Rulegraph.quotient_adj_mk (R : Rulegraph.{u}) (c : Con R) (p q : R) :
    (R.quotient c).digraph.Adj (Quotient.mk c.toSetoid p) (Quotient.mk c.toSetoid q) ↔
      ∃ r : R, R.digraph.Adj p r ∧ c r q :=
  R.quotientDigraph_adj_mk c p q

/-- Arcs of `R` descend to arcs in `R.quotient c`. -/
theorem Rulegraph.quotient_adj_of_adj {R : Rulegraph.{u}} (c : Con R) {p q : R}
    (hpq : R.digraph.Adj p q) :
    (R.quotient c).digraph.Adj (Quotient.mk c.toSetoid p) (Quotient.mk c.toSetoid q) :=
  ⟨p, q, rfl, rfl, hpq⟩

/-- Subposition relations in `R` descend to `R.quotient c`. -/
theorem Rulegraph.quotient_isSubposition_of_isSubposition {R : Rulegraph.{u}} (c : Con R)
    {p q : R} (hpq : IsSubposition R.digraph p q) :
    IsSubposition (R.quotient c).digraph
      (Quotient.mk c.toSetoid p) (Quotient.mk c.toSetoid q) := by
  induction hpq with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (Rulegraph.quotient_adj_of_adj c hstep)

/-- Positive-length reachability in `R` descends to `R.quotient c`. -/
theorem Rulegraph.quotient_transGen_of_transGen {R : Rulegraph.{u}} (c : Con R)
    {p q : R} (hpq : Relation.TransGen R.digraph.Adj p q) :
    Relation.TransGen (R.quotient c).digraph.Adj
      (Quotient.mk c.toSetoid p) (Quotient.mk c.toSetoid q) := by
  induction hpq with
  | single h => exact .single (Rulegraph.quotient_adj_of_adj c h)
  | tail _ h ih => exact ih.tail (Rulegraph.quotient_adj_of_adj c h)

/-- Options of `Quotient.mk c.toSetoid p` in `R.quotient c` are images of `R.opt p`. -/
theorem quotient_opt_eq (R : Rulegraph.{u}) (c : Con R) (p : R) :
    (R.quotient c).opt (Quotient.mk c.toSetoid p) = Quotient.mk c.toSetoid '' R.opt p := by
  ext y
  obtain ⟨q, rfl⟩ := Quotient.exists_rep y
  change (R.quotient c).digraph.Adj
    (Quotient.mk c.toSetoid p) (Quotient.mk c.toSetoid q) ↔
      Quotient.mk c.toSetoid q ∈ Quotient.mk c.toSetoid '' R.opt p
  rw [Rulegraph.quotient_adj_mk]
  simp only [Set.mem_image, Rulegraph.mem_opt_iff, Quotient.eq]
  exact ⟨fun ⟨r, hpr, hrq⟩ ↦ ⟨r, hpr, hrq⟩, fun ⟨r, hpr, hrq⟩ ↦ ⟨r, hpr, hrq⟩⟩

/-- Every quotient rulegraph `R.quotient c` is loopless. -/
theorem quotient_isLoopless (R : Rulegraph.{u}) (c : Con R) :
    (R.quotient c).digraph.IsLoopless :=
  (R.quotient c).isAcyclic.isLoopless

end QuotientRulegraph

/-! ### 4. Option equality and absence of vertical collapse -/

section NoVerticalCollapse

/-- If every option of `p` has a singleton `c`-class and `c p q`, then `R.opt p = R.opt q`. -/
theorem opt_eq_of_nontrivial_disjoint {R : Rulegraph.{u}} (c : Con R) {p q : R}
    (hdisj : ∀ r ∈ R.opt p, ∀ s : R, c r s → r = s) (hpq : c p q) :
    R.opt p = R.opt q := by
  ext r
  constructor
  · intro hr
    obtain ⟨s, hs, hrs⟩ := c.exists_adj_of_con hpq hr
    rwa [hdisj r hr s hrs]
  · intro hr
    obtain ⟨s, hs, hrs⟩ := c.exists_adj_of_con (c.symm hpq) hr
    rwa [← hdisj s hs r (c.symm hrs)]

/-- In a rulegraph, a position and a subposition cannot be congruent unless they are equal. -/
theorem eq_of_isSubposition_of_con {R : Rulegraph.{u}} (c : Con R) {p q : R}
    (hpq : IsSubposition R.digraph p q) (hc : c p q) : p = q := by
  rcases reflTransGen_iff_eq_or_transGen.mp hpq with rfl | htrans
  · rfl
  · exfalso
    have hcycle := Rulegraph.quotient_transGen_of_transGen c htrans
    rw [Quotient.eq.mpr hc] at hcycle
    exact (R.quotient c).isAcyclic _ hcycle

/-- If a congruence relation `c` has `A` as its sole possibly nontrivial class and leaves every
position outside `A` in a singleton class, then any two positions in `A` have identical option
sets. -/
theorem opt_eq_of_unique_nontrivial_class {R : Rulegraph.{u}} (c : Con R) (A : Set R)
    (hA : ∀ x y : R, c x y ↔ x = y ∨ (x ∈ A ∧ y ∈ A)) :
    ∀ p ∈ A, ∀ q ∈ A, R.opt p = R.opt q := by
  intro p hp q hq
  refine opt_eq_of_nontrivial_disjoint c ?_ ((hA p q).mpr (.inr ⟨hp, hq⟩))
  intro r hr s hrs
  rcases (hA r s).mp hrs with rfl | ⟨hrA, _⟩
  · rfl
  · exfalso
    have hpr : p = r :=
      eq_of_isSubposition_of_con c (isSubposition_of_adj hr) ((hA p r).mpr (.inr ⟨hp, hrA⟩))
    exact R.isAcyclic.isLoopless.not_adj_self p (hpr ▸ hr)

/-- In a gamegraph `G`, the congruence class of `G.start` is the singleton `{G.start}`. -/
theorem con_start_iff_eq {G : Gamegraph.{u}} (c : Con G.toRulegraph) {p : G} :
    c G.start p ↔ p = G.start :=
  ⟨fun h ↦ (eq_of_isSubposition_of_con c (G.reachable p) h).symm,
    fun h ↦ h ▸ c.refl G.start⟩

/-- A position in `G` maps to the same congruence class as `G.start` iff it equals `G.start`. -/
theorem quotient_mk_start_eq_iff {G : Gamegraph.{u}} (c : Con G.toRulegraph) {p : G} :
    Quotient.mk c.toSetoid p = Quotient.mk c.toSetoid G.start ↔ p = G.start :=
  Quotient.eq.trans ⟨fun h ↦ (con_start_iff_eq c).mp (c.symm h), fun h ↦ h ▸ c.refl G.start⟩

end NoVerticalCollapse

/-! ### 5. Quotient gamegraphs and option-preserving quotient maps -/

section QuotientGamegraph

/-- The quotient gamegraph `G / c` associated to a congruence relation `c` on `G.toRulegraph`,
with starting position `Quotient.mk c.toSetoid G.start`. -/
def Gamegraph.quotient (G : Gamegraph.{u}) (c : Con G.toRulegraph) : Gamegraph.{u} where
  toRulegraph := G.toRulegraph.quotient c
  start := Quotient.mk c.toSetoid G.start
  isSource_start x hx := by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    obtain ⟨q, hpq, hqs⟩ := quotient_compatible hx
    have hq : q = G.start := (con_start_iff_eq c).mp (c.symm hqs)
    exact G.isSource_start p (hq ▸ hpq)
  unique_source x hx := by
    obtain ⟨r, rfl⟩ := Quotient.exists_rep x
    by_contra hne
    have hr : r ≠ G.start := fun h ↦ hne (congrArg (Quotient.mk c.toSetoid) h)
    rcases (G.reachable r).cases_tail with h | ⟨p, _, hpr⟩
    · exact hr h
    · exact hx (Quotient.mk c.toSetoid p) (Rulegraph.quotient_adj_of_adj c hpr)
  reachable x := by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    exact Rulegraph.quotient_isSubposition_of_isSubposition c (G.reachable p)

/-- The starting position of `G.quotient c` is the equivalence class of `G.start`. -/
@[simp] theorem Gamegraph.quotient_start (G : Gamegraph.{u}) (c : Con G.toRulegraph) :
    (G.quotient c).start = Quotient.mk c.toSetoid G.start := rfl

/-- The underlying rulegraph of `G.quotient c` is `G.toRulegraph.quotient c`. -/
theorem Gamegraph.quotient_toRulegraph (G : Gamegraph.{u}) (c : Con G.toRulegraph) :
    (G.quotient c).toRulegraph = G.toRulegraph.quotient c := rfl

/-- The quotient digraph of a gamegraph satisfies `IsGamegraph`. -/
theorem isGamegraph_quotient (G : Gamegraph.{u}) (c : Con G.toRulegraph) :
    IsGamegraph (G.quotient c).digraph :=
  (G.quotient c).isGamegraph

/-- The quotient map `Quotient.mk c.toSetoid` from `R` to `R.quotient c` is option preserving. -/
theorem quotient_mk_optionPreserving (R : Rulegraph.{u}) (c : Con R) :
    ∀ p : R,
      (R.quotient c).digraph.outNeighborSet (Quotient.mk c.toSetoid p) =
        Quotient.mk c.toSetoid '' R.digraph.outNeighborSet p :=
  quotient_opt_eq R c

/-- The quotient map `Quotient.mk c.toSetoid` is surjective. -/
theorem quotient_mk_surjective (R : Rulegraph.{u}) (c : Con R) :
    Function.Surjective (Quotient.mk c.toSetoid) :=
  Quotient.mk_surjective

/-- The quotient map preserves the starting position of a gamegraph. -/
theorem quotient_mk_start (G : Gamegraph.{u}) (c : Con G.toRulegraph) :
    Quotient.mk c.toSetoid G.start = (G.quotient c).start := rfl

end QuotientGamegraph

/-! ### 6. Preservation of valuations under congruences -/

section Valuations

private theorem valuation_eq_of_outNeighborSet_map {Y : Type v} (μ : Set Y → Y)
    (f : ∀ S : Rulegraph.{u}, S → Y)
    (hf : ∀ (S : Rulegraph.{u}) (p : S), f S p = μ (f S '' S.opt p))
    {R S : Rulegraph.{u}} (α : R → S) (hα : ∀ p : R, S.opt (α p) = α '' R.opt p)
    (p : R) : f S (α p) = f R p := by
  induction p using R.wellFounded_flip.induction with
  | h p ih =>
    rw [hf S (α p), hα p, Set.image_image]
    have himg : (fun x : R ↦ f S (α x)) '' R.opt p = f R '' R.opt p := by
      ext y
      simp only [Set.mem_image, Rulegraph.mem_opt_iff]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, (ih x hx).symm.trans hxy⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, (ih x hx).trans hxy⟩⟩
    rw [himg, ← hf R p]

/-- Any valuation takes equal values on congruent positions of a rulegraph. -/
theorem valuation_eq_of_con {Y : Type v} (μ : Set Y → Y)
    (f : ∀ S : Rulegraph.{u}, S → Y)
    (hf : ∀ (S : Rulegraph.{u}) (p : S), f S p = μ (f S '' S.opt p))
    {R : Rulegraph.{u}} (c : Con R) {p q : R} (hpq : c p q) :
    f R p = f R q := by
  have hmk := valuation_eq_of_outNeighborSet_map μ f hf (S := R.quotient c)
    (Quotient.mk c.toSetoid) (quotient_opt_eq R c)
  rw [← hmk p, ← hmk q, Quotient.eq.mpr hpq]

/-- Every valuation takes the same value at `p` in `R` and at `[p]` in `R.quotient c`. -/
theorem valuation_quotient_mk {Y : Type v} (μ : Set Y → Y)
    (f : ∀ S : Rulegraph.{u}, S → Y)
    (hf : ∀ (S : Rulegraph.{u}) (p : S), f S p = μ (f S '' S.opt p))
    (R : Rulegraph.{u}) (c : Con R) (p : R) :
    f (R.quotient c) (Quotient.mk c.toSetoid p) = f R p :=
  valuation_eq_of_outNeighborSet_map μ f hf (S := R.quotient c)
    (Quotient.mk c.toSetoid) (quotient_opt_eq R c) p

private noncomputable def mexValuation : Set Ordinal.{u} → Ordinal.{u} := fun A ↦ by
  classical exact if h : Small.{u} A then @Ordinal.mex A h else 0

private theorem nimNumber_isValuation (S : Rulegraph.{u}) (p : S) :
    S.nimNumber p = mexValuation (S.nimNumber '' S.opt p) := by
  classical
  have hsmall : Small.{u} (S.nimNumber '' S.opt p) := inferInstance
  rw [mexValuation, dite_eq_left hsmall]
  exact S.nimNumber_def p

/-- Nim-numbers agree on congruent positions of a rulegraph. -/
theorem Rulegraph.nimNumber_eq_of_con {R : Rulegraph.{u}} (c : Con R) {p q : R} (hpq : c p q) :
    R.nimNumber p = R.nimNumber q :=
  valuation_eq_of_con mexValuation (fun S ↦ S.nimNumber) nimNumber_isValuation c hpq

/-- The nim-number of `[p]` in `R.quotient c` equals the nim-number of `p` in `R`. -/
theorem Rulegraph.quotient_nimNumber (R : Rulegraph.{u}) (c : Con R) (p : R) :
    (R.quotient c).nimNumber (Quotient.mk c.toSetoid p) = R.nimNumber p :=
  valuation_quotient_mk mexValuation (fun S ↦ S.nimNumber) nimNumber_isValuation R c p

/-- The nim-number of a quotient gamegraph `G.quotient c` equals `G.nimNumber`. -/
@[simp] theorem Gamegraph.quotient_nimNumber (G : Gamegraph.{u}) (c : Con G.toRulegraph) :
    (G.quotient c).nimNumber = G.nimNumber :=
  Rulegraph.quotient_nimNumber G.toRulegraph c G.start

private noncomputable def normalOutcomeValuation : Set Outcome → Outcome := fun A ↦ by
  classical exact if Outcome.P ∈ A then .N else .P

private theorem normalOutcome_isValuation (S : Rulegraph.{u}) (p : S) :
    S.normalOutcome p = normalOutcomeValuation (S.normalOutcome '' S.opt p) := by
  classical
  rw [normalOutcomeValuation]
  by_cases h : Outcome.P ∈ S.normalOutcome '' S.opt p
  · rw [ite_eq_left h]
    rcases h with ⟨q, hq, hqP⟩
    exact normalOutcome_eq_N_iff.mpr ⟨q, hq, hqP⟩
  · rw [ite_eq_right h]
    refine normalOutcome_eq_P_iff.mpr fun q hq ↦ ?_
    exact Outcome.ne_P_iff.mp fun hqP ↦ h ⟨q, hq, hqP⟩

/-- Normal-play outcomes agree on congruent positions of a rulegraph. -/
theorem Rulegraph.normalOutcome_eq_of_con {R : Rulegraph.{u}} (c : Con R) {p q : R}
    (hpq : c p q) :
    R.normalOutcome p = R.normalOutcome q :=
  valuation_eq_of_con normalOutcomeValuation (fun S ↦ S.normalOutcome)
    normalOutcome_isValuation c hpq

/-- The normal-play outcome of `[p]` in `R.quotient c` equals that of `p` in `R`. -/
theorem Rulegraph.quotient_normalOutcome (R : Rulegraph.{u}) (c : Con R) (p : R) :
    (R.quotient c).normalOutcome (Quotient.mk c.toSetoid p) = R.normalOutcome p :=
  valuation_quotient_mk normalOutcomeValuation (fun S ↦ S.normalOutcome)
    normalOutcome_isValuation R c p

/-- The normal-play outcome of a quotient gamegraph `G.quotient c` equals `G.normalOutcome`. -/
@[simp] theorem Gamegraph.quotient_normalOutcome (G : Gamegraph.{u}) (c : Con G.toRulegraph) :
    (G.quotient c).normalOutcome = G.normalOutcome :=
  Rulegraph.quotient_normalOutcome G.toRulegraph c G.start

private noncomputable def misereOutcomeValuation : Set Outcome → Outcome := fun A ↦ by
  classical exact if Outcome.P ∈ A ∨ A = ∅ then .N else .P

private theorem misereOutcome_isValuation (S : Rulegraph.{u}) (p : S) :
    S.misereOutcome p = misereOutcomeValuation (S.misereOutcome '' S.opt p) := by
  classical
  rw [misereOutcomeValuation]
  by_cases hsink : S.digraph.IsSink p
  · have hopt : S.opt p = ∅ := S.isTerminal_iff_opt_eq_empty.mp hsink
    have hmem : Outcome.P ∈ S.misereOutcome '' S.opt p ∨ S.misereOutcome '' S.opt p = ∅ :=
      .inr (by rw [hopt, Set.image_empty])
    rw [ite_eq_left hmem]
    exact misereOutcome_eq_N_of_isSink hsink
  · have hne_opt : (S.opt p).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hopt
      exact hsink (S.isTerminal_iff_opt_eq_empty.mpr hopt)
    have hne_img : S.misereOutcome '' S.opt p ≠ ∅ :=
      (hne_opt.image S.misereOutcome).ne_empty
    by_cases hP : Outcome.P ∈ S.misereOutcome '' S.opt p
    · rw [ite_eq_left (.inl hP)]
      rcases hP with ⟨q, hq, hqP⟩
      exact (misereOutcome_eq_N_iff_of_not_isSink hsink).mpr ⟨q, hq, hqP⟩
    · rw [ite_eq_right (not_or.mpr ⟨hP, hne_img⟩)]
      refine (misereOutcome_eq_P_iff_of_not_isSink hsink).mpr fun q hq ↦ ?_
      exact Outcome.ne_P_iff.mp fun hqP ↦ hP ⟨q, hq, hqP⟩

/-- Misère-play outcomes agree on congruent positions of a rulegraph. -/
theorem Rulegraph.misereOutcome_eq_of_con {R : Rulegraph.{u}} (c : Con R) {p q : R}
    (hpq : c p q) :
    R.misereOutcome p = R.misereOutcome q :=
  valuation_eq_of_con misereOutcomeValuation (fun S ↦ S.misereOutcome)
    misereOutcome_isValuation c hpq

/-- The misère-play outcome of `[p]` in `R.quotient c` equals that of `p` in `R`. -/
theorem Rulegraph.quotient_misereOutcome (R : Rulegraph.{u}) (c : Con R) (p : R) :
    (R.quotient c).misereOutcome (Quotient.mk c.toSetoid p) = R.misereOutcome p :=
  valuation_quotient_mk misereOutcomeValuation (fun S ↦ S.misereOutcome)
    misereOutcome_isValuation R c p

/-- The misère-play outcome of a quotient gamegraph `G.quotient c` equals `G.misereOutcome`. -/
@[simp] theorem Gamegraph.quotient_misereOutcome (G : Gamegraph.{u}) (c : Con G.toRulegraph) :
    (G.quotient c).misereOutcome = G.misereOutcome :=
  Rulegraph.quotient_misereOutcome G.toRulegraph c G.start

private noncomputable def fbdValuation : Set Ordinal.{u} → Ordinal.{u} := fun A ↦ by
  classical exact if Small.{u} A then ⨆ x : A, x.1 + 1 else 0

private theorem fbd_isValuation (S : Rulegraph.{u}) (p : S) :
    S.fbd p = fbdValuation (S.fbd '' S.opt p) := by
  classical
  have hsmall : Small.{u} (S.fbd '' S.opt p) := inferInstance
  rw [fbdValuation, ite_eq_left hsmall, S.fbd_def p]
  refine le_antisymm (Ordinal.iSup_le fun q ↦ ?_) (Ordinal.iSup_le fun x ↦ ?_)
  · exact Ordinal.le_iSup (fun y : S.fbd '' S.opt p ↦ y.1 + 1) ⟨S.fbd q.1, ⟨q.1, q.2, rfl⟩⟩
  · rcases x.2 with ⟨q, hq, hqx⟩
    rw [← hqx]
    exact Ordinal.le_iSup (fun r : S.digraph.outNeighborSet p ↦ S.fbd r.1 + 1) ⟨q, hq⟩

/-- Formal birthdays agree on congruent positions of a rulegraph. -/
theorem Rulegraph.fbd_eq_of_con {R : Rulegraph.{u}} (c : Con R) {p q : R} (hpq : c p q) :
    R.fbd p = R.fbd q :=
  valuation_eq_of_con fbdValuation (fun S ↦ S.fbd) fbd_isValuation c hpq

/-- The formal birthday of `[p]` in `R.quotient c` equals that of `p` in `R`. -/
theorem Rulegraph.quotient_fbd (R : Rulegraph.{u}) (c : Con R) (p : R) :
    (R.quotient c).fbd (Quotient.mk c.toSetoid p) = R.fbd p :=
  valuation_quotient_mk fbdValuation (fun S ↦ S.fbd) fbd_isValuation R c p

/-- The formal birthday of a quotient gamegraph `G.quotient c` equals `G.fbd`. -/
@[simp] theorem Gamegraph.quotient_fbd (G : Gamegraph.{u}) (c : Con G.toRulegraph) :
    (G.quotient c).fbd = G.fbd :=
  Rulegraph.quotient_fbd G.toRulegraph c G.start

end Valuations

/-! ### 7. First Isomorphism Theorems for rulegraphs and gamegraphs -/

section FirstIsomorphism

/-- **First Isomorphism Theorem for rulegraphs**: if `α : R → W` preserves out-neighborhoods into
a digraph `D` on `W`, then `R.quotient (Con.ker α hα)` is digraph-isomorphic to the subdigraph of
`D` induced on `Set.range α`. -/
noncomputable def firstIsoTheorem {R : Rulegraph.{u}} {W : Type v} {D : Digraph W} (α : R → W)
    (hα : ∀ p : R, D.outNeighborSet (α p) = α '' R.opt p) :
    (R.quotient (Con.ker α hα)).digraph.Iso (D.induce (Set.range α)) where
  toFun := Quotient.lift (fun p ↦ ⟨α p, p, rfl⟩) fun _ _ h ↦ Subtype.ext h
  invFun w := Quotient.mk (Con.ker α hα).toSetoid (Classical.choose w.2)
  left_inv x := by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    exact Quotient.eq.mpr (Classical.choose_spec (⟨p, rfl⟩ : ∃ q, α q = α p))
  right_inv w := by
    rcases w with ⟨y, p, rfl⟩
    exact Subtype.ext (Classical.choose_spec (⟨p, rfl⟩ : ∃ q, α q = α p))
  map_rel_iff' := @fun x y ↦ by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    obtain ⟨q, rfl⟩ := Quotient.exists_rep y
    change (D.induce (Set.range α)).Adj ⟨α p, p, rfl⟩ ⟨α q, q, rfl⟩ ↔
      (R.quotient (Con.ker α hα)).digraph.Adj
        (Quotient.mk (Con.ker α hα).toSetoid p) (Quotient.mk (Con.ker α hα).toSetoid q)
    rw [Digraph.induce_adj, Rulegraph.quotient_adj_mk]
    have hmem : D.Adj (α p) (α q) ↔ α q ∈ D.outNeighborSet (α p) := .rfl
    rw [hmem, hα p]
    exact ⟨fun ⟨r, hpr, hrq⟩ ↦ ⟨r, hpr, hrq⟩, fun ⟨r, hpr, hrq⟩ ↦ ⟨r, hpr, hrq⟩⟩

/-- Evaluation of `firstIsoTheorem` on a congruence class `[p]`. -/
@[simp] theorem firstIsoTheorem_mk {R : Rulegraph.{u}} {W : Type v} {D : Digraph W} (α : R → W)
    (hα : ∀ p : R, D.outNeighborSet (α p) = α '' R.opt p) (p : R) :
    firstIsoTheorem α hα (Quotient.mk (Con.ker α hα).toSetoid p) = ⟨α p, p, rfl⟩ := rfl

/-- Evaluation of `(firstIsoTheorem α hα).symm` on `⟨α p, p, rfl⟩`. -/
@[simp] theorem firstIsoTheorem_symm_mk {R : Rulegraph.{u}} {W : Type v} {D : Digraph W}
    (α : R → W) (hα : ∀ p : R, D.outNeighborSet (α p) = α '' R.opt p) (p : R) :
    (firstIsoTheorem α hα).symm ⟨α p, p, rfl⟩ = Quotient.mk (Con.ker α hα).toSetoid p :=
  (firstIsoTheorem α hα).symm_apply_apply (Quotient.mk (Con.ker α hα).toSetoid p)

/-- The subdigraph of `D` induced on the range of an out-neighborhood-preserving map from a
rulegraph is a rulegraph (via `firstIsoTheorem`). -/
theorem firstIsoTheorem_isRulegraph_induce_range {R : Rulegraph.{u}} {W : Type v} {D : Digraph W}
    (α : R → W) (hα : ∀ p : R, D.outNeighborSet (α p) = α '' R.opt p) :
    IsRulegraph (D.induce (Set.range α)) :=
  (R.quotient (Con.ker α hα)).isRulegraph.iso (firstIsoTheorem α hα)

/-- **First Isomorphism Theorem for gamegraphs**: if `α : G → H` preserves out-neighborhoods and
maps `G.start` to `H.start`, then `G.quotient (Con.ker α hα)` is digraph-isomorphic to `H` via
`[p] ↦ α p`. -/
noncomputable def gamegraphFirstIsoTheorem {G : Gamegraph.{u}} {H : Gamegraph.{v}} (α : G → H)
    (hα : ∀ p : G, H.digraph.outNeighborSet (α p) = α '' G.toRulegraph.opt p)
    (hsrc : α G.start = H.start) :
    (G.quotient (Con.ker α hα)).digraph.Iso H.digraph where
  toFun := Quotient.lift α fun _ _ h ↦ h
  invFun w := Quotient.mk (Con.ker α hα).toSetoid (Classical.choose (show ∃ p : G, α p = w by
    induction H.reachable w with
    | refl => exact ⟨G.start, hsrc⟩
    | @tail y z _ hyz ih =>
      rcases ih with ⟨p, rfl⟩
      have hmem : z ∈ H.digraph.outNeighborSet (α p) := hyz
      rw [hα p] at hmem
      rcases hmem with ⟨q, _, hqz⟩
      exact ⟨q, hqz⟩))
  left_inv x := by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    exact Quotient.eq.mpr (Classical.choose_spec (show ∃ q : G, α q = α p by exact ⟨p, rfl⟩))
  right_inv w :=
    Classical.choose_spec (show ∃ p : G, α p = w by
      induction H.reachable w with
      | refl => exact ⟨G.start, hsrc⟩
      | @tail y z _ hyz ih =>
        rcases ih with ⟨p, rfl⟩
        have hmem : z ∈ H.digraph.outNeighborSet (α p) := hyz
        rw [hα p] at hmem
        rcases hmem with ⟨q, _, hqz⟩
        exact ⟨q, hqz⟩)
  map_rel_iff' := @fun x y ↦ by
    obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    obtain ⟨q, rfl⟩ := Quotient.exists_rep y
    change H.digraph.Adj (α p) (α q) ↔
      (G.toRulegraph.quotient (Con.ker α hα)).digraph.Adj
        (Quotient.mk (Con.ker α hα).toSetoid p) (Quotient.mk (Con.ker α hα).toSetoid q)
    rw [Rulegraph.quotient_adj_mk]
    have hmem : H.digraph.Adj (α p) (α q) ↔ α q ∈ H.digraph.outNeighborSet (α p) := .rfl
    rw [hmem, hα p]
    exact ⟨fun ⟨r, hpr, hrq⟩ ↦ ⟨r, hpr, hrq⟩, fun ⟨r, hpr, hrq⟩ ↦ ⟨r, hpr, hrq⟩⟩

/-- Evaluation of `gamegraphFirstIsoTheorem` on a congruence class `[p]`. -/
@[simp] theorem gamegraphFirstIsoTheorem_mk {G : Gamegraph.{u}} {H : Gamegraph.{v}} (α : G → H)
    (hα : ∀ p : G, H.digraph.outNeighborSet (α p) = α '' G.toRulegraph.opt p)
    (hsrc : α G.start = H.start) (p : G) :
    gamegraphFirstIsoTheorem α hα hsrc (Quotient.mk (Con.ker α hα).toSetoid p) = α p := rfl

/-- `gamegraphFirstIsoTheorem` maps the starting position of `G.quotient (Con.ker α hα)` to
`H.start`. -/
theorem gamegraphFirstIsoTheorem_start {G : Gamegraph.{u}} {H : Gamegraph.{v}}
    (α : G → H)
    (hα : ∀ p : G, H.digraph.outNeighborSet (α p) = α '' G.toRulegraph.opt p)
    (hsrc : α G.start = H.start) :
    gamegraphFirstIsoTheorem α hα hsrc (G.quotient (Con.ker α hα)).start = H.start := hsrc

end FirstIsomorphism

/-! ### 8. Non-vacuity and sharpness witnesses -/

section Witnesses

private def diamondDigraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)

private def diamondGamegraph : Gamegraph.{0} where
  carrier := Fin 4
  digraph := diamondDigraph
  wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := fun u : Fin 4 ↦
    if u = 0 then 2 else if u = 3 then 0 else 1) fun {u v} h ↦ by
    rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl⟩ <;> decide
  start := 0
  isSource_start := fun u hu ↦ by
    rcases hu with ⟨_, h | h⟩ | ⟨_, h⟩ <;> cases h
  unique_source := fun s hs ↦ by
    fin_cases s
    · rfl
    · exact (hs 0 (.inl ⟨rfl, .inl rfl⟩)).elim
    · exact (hs 0 (.inl ⟨rfl, .inr rfl⟩)).elim
    · exact (hs 1 (.inr ⟨.inl rfl, rfl⟩)).elim
  reachable p := by
    fin_cases p
    · exact .refl
    · exact ReflTransGen.single (.inl ⟨rfl, .inl rfl⟩)
    · exact ReflTransGen.single (.inl ⟨rfl, .inr rfl⟩)
    · exact (ReflTransGen.single (.inl ⟨rfl, .inl rfl⟩)).tail (.inr ⟨.inl rfl, rfl⟩)

private def chain3Digraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

private def chain3Gamegraph : Gamegraph.{0} where
  carrier := Fin 3
  digraph := chain3Digraph
  wellFounded_flip := Digraph.wellFounded_flip_of_measure (f := fun u : Fin 3 ↦ 2 - u.1)
    fun {u v} h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  start := 0
  isSource_start := fun u hu ↦ by rcases hu with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  unique_source := fun s hs ↦ by
    fin_cases s
    · rfl
    · exact (hs 0 (.inl ⟨rfl, rfl⟩)).elim
    · exact (hs 1 (.inr ⟨rfl, rfl⟩)).elim
  reachable p := by
    fin_cases p
    · exact .refl
    · exact ReflTransGen.single (.inl ⟨rfl, rfl⟩)
    · exact (ReflTransGen.single (.inl ⟨rfl, rfl⟩)).tail (.inr ⟨rfl, rfl⟩)

private def diamondToChain3 : Fin 4 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2

private theorem diamondToChain3_opt :
    ∀ p : Fin 4,
      chain3Digraph.outNeighborSet (diamondToChain3 p) =
        diamondToChain3 '' diamondDigraph.outNeighborSet p := by
  intro p
  ext y
  change chain3Digraph.Adj (diamondToChain3 p) y ↔
    ∃ q : Fin 4, diamondDigraph.Adj p q ∧ diamondToChain3 q = y
  fin_cases p <;> fin_cases y <;>
    simp [chain3Digraph, diamondDigraph, diamondToChain3]

/-- Nontrivial witness exhibiting a non-diagonal congruence relation on a non-terminal
4-position diamond gamegraph, failure of the all-pairs relation $\nabla$, congruence invariance of
nim-numbers and formal birthdays, and the quotient isomorphism onto a 3-position chain gamegraph.
-/
theorem exists_nontrivial_quotient_witness :
    ∃ (G H : Gamegraph.{0}) (c : Con G.toRulegraph) (p q : G),
      p ≠ q ∧
      c ≠ Con.diag G.toRulegraph ∧
      c p q ∧
      (¬ ∃ c' : Con G.toRulegraph, ∀ x y, c' x y) ∧
      G.toRulegraph.nimNumber p = G.toRulegraph.nimNumber q ∧
      G.toRulegraph.fbd p = G.toRulegraph.fbd q ∧
      Nonempty ((G.quotient c).digraph.Iso H.digraph) := by
  let α : diamondGamegraph → chain3Gamegraph := diamondToChain3
  have hα : ∀ p : diamondGamegraph,
      chain3Gamegraph.digraph.outNeighborSet (α p) = α '' diamondGamegraph.toRulegraph.opt p :=
    diamondToChain3_opt
  let c : Con diamondGamegraph.toRulegraph := Con.ker α hα
  have hpq : c (1 : Fin 4) (2 : Fin 4) := rfl
  refine ⟨diamondGamegraph, chain3Gamegraph, c, (1 : Fin 4), (2 : Fin 4),
    (by decide : (1 : Fin 4) ≠ 2), ?_, hpq, ?_,
    diamondGamegraph.toRulegraph.nimNumber_eq_of_con c hpq,
    diamondGamegraph.toRulegraph.fbd_eq_of_con c hpq,
    ⟨gamegraphFirstIsoTheorem α hα rfl⟩⟩
  · intro heq
    have h12 : Con.diag diamondGamegraph.toRulegraph (1 : Fin 4) (2 : Fin 4) := by
      rw [← heq]; exact hpq
    exact (by decide : (1 : Fin 4) ≠ 2) h12
  · intro hnabla
    have hterm := (exists_nabla_con_iff diamondGamegraph.toRulegraph).mp hnabla (0 : Fin 4)
    exact hterm (1 : Fin 4) (.inl ⟨rfl, .inl rfl⟩)

end Witnesses

end Papers.arxiv_2312_00650
