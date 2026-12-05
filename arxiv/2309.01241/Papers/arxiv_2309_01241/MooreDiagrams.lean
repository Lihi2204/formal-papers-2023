module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andriy Oliynyk, Veronika Prokhorchuk, "On a
   finite state representation of $GL(n,\mathbb{Z})$", arXiv:2309.01241 (v1),
   https://arxiv.org/abs/2309.01241. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01241.TransvectionStates

/-!
# Binary Moore Diagrams $\mathcal{A}_1$ and $\mathcal{A}_2$ and Free-Group Generators

This module formalizes Figures 1 and 2 (`\label{fig:free_group_generator1}` and
`\label{fig:free_group_generator2}`) of Section 4 of Andriy Oliynyk and Veronika Prokhorchuk, *On a
finite state representation of $GL(n,\mathbb{Z})$* (`arXiv:2309.01241`, `arXiv:2309.01241v1`),
under standard Lean axioms:

1. **Literal TikZ diagram audit and discrepancy counterexamples (`StateA1`, `StateA2`,
   `fig1LiteralEdges`, `IsValidMooreDiagram`, `not_isValidMooreDiagram_fig1LiteralEdges`,
   `fig2LiteralEdges`, `not_targetsInStateA2_fig2LiteralEdges`,
   `not_exists_hom_SL2_paperT1_paperS1`)**:
   Verbatim transcription of the 18 TikZ arrows in Figures 1 and 2 (`references.tex`, lines
   304–321 and 340–357), proof that `fig1LiteralEdges` fails Moore determinism at `c0`, proof that
   `fig2LiteralEdges` references the external target `(b)`, and proof that `(paperT1, paperS1)`
   admits no homomorphism from $\mathrm{SL}(2, \mathbb{Z})$.
2. **Repaired binary Moore automata and exact state counts (`mooreA1`, `mooreA2`,
   `freeGenA`–`freeGenF`, `freeGenAFiniteState`, `freeGenDFiniteState`, `stateCount_freeGenA`,
   `stateCount_freeGenD`)**:
   The repaired binary Moore automata $\mathcal{A}_1$ and $\mathcal{A}_2$, induced finite-state
   automorphisms $a, b, c, d, e, f \in \mathrm{FAut}(\mathcal{T}_2)$, and exact state counts
   $|Q(a)| = 9$ and $|Q(d)| = 7$.

## Main declarations

- `Papers.arxiv_2309_01241.StateA1`, `Papers.arxiv_2309_01241.StateA2`,
  `Papers.arxiv_2309_01241.fig1LiteralEdges`, `Papers.arxiv_2309_01241.fig2LiteralEdges`,
  `Papers.arxiv_2309_01241.IsValidMooreDiagram`,
  `Papers.arxiv_2309_01241.not_isValidMooreDiagram_fig1LiteralEdges`,
  `Papers.arxiv_2309_01241.not_targetsInStateA2_fig2LiteralEdges`,
  `Papers.arxiv_2309_01241.not_exists_hom_SL2_paperT1_paperS1`
- `Papers.arxiv_2309_01241.mooreA1`, `Papers.arxiv_2309_01241.mooreA2`,
  `Papers.arxiv_2309_01241.freeGenA`, `Papers.arxiv_2309_01241.freeGenB`,
  `Papers.arxiv_2309_01241.freeGenC`, `Papers.arxiv_2309_01241.freeGenD`,
  `Papers.arxiv_2309_01241.freeGenE`, `Papers.arxiv_2309_01241.freeGenF`,
  `Papers.arxiv_2309_01241.freeGenAFiniteState`, `Papers.arxiv_2309_01241.freeGenDFiniteState`,
  `Papers.arxiv_2309_01241.stateCount_freeGenA`, `Papers.arxiv_2309_01241.stateCount_freeGenD`

## Source correspondence & errata

- `references.tex` (`arXiv:2309.01241v1`), Section 4
  (lines 286–361): Figures 1–2.
- See `README.md#formalization-notes` for Figures 1–2 and `not_exists_hom_SL2_paperT1_paperS1`.
-/

public section

namespace Papers.arxiv_2309_01241

open TreeAut TreeAut.BrunnerSidki

/-! ### 1. Literal TikZ Moore Diagram Audit and Discrepancy Counterexamples -/

section DiagramAudit

/-- Nine-vertex state type of the first binary Moore automaton for the free-group generator. -/
inductive StateA1
  | a | a0 | a1 | b | b0 | b1 | c | c0 | c1
  deriving DecidableEq

/-- Canonical bijection between `StateA1` and `Fin 9`. -/
def stateA1EquivFin9 : StateA1 ≃ Fin 9 where
  toFun
    | .a => 0 | .a0 => 1 | .a1 => 2 | .b => 3 | .b0 => 4
    | .b1 => 5 | .c => 6 | .c0 => 7 | .c1 => 8
  invFun := ![.a, .a0, .a1, .b, .b0, .b1, .c, .c0, .c1]
  left_inv q := by cases q <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `StateA1` transported along `stateA1EquivFin9`. -/
instance instFintypeStateA1 : Fintype StateA1 :=
  Fintype.ofEquiv (Fin 9) stateA1EquivFin9.symm

/-- Nine-vertex state type of the second binary Moore automaton for the free-group generator. -/
inductive StateA2
  | d | d0 | d1 | e | e0 | e1 | f | f0 | f1
  deriving DecidableEq

/-- Canonical bijection between `StateA2` and `Fin 9`. -/
def stateA2EquivFin9 : StateA2 ≃ Fin 9 where
  toFun
    | .d => 0 | .d0 => 1 | .d1 => 2 | .e => 3 | .e0 => 4
    | .e1 => 5 | .f => 6 | .f0 => 7 | .f1 => 8
  invFun := ![.d, .d0, .d1, .e, .e0, .e1, .f, .f0, .f1]
  left_inv q := by cases q <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `Fintype` instance on `StateA2` transported along `stateA2EquivFin9`. -/
instance instFintypeStateA2 : Fintype StateA2 :=
  Fintype.ofEquiv (Fin 9) stateA2EquivFin9.symm

/-- Literal 18-arrow transition list `(source, input, output, target)` on `StateA1` over
`Fin 2`. -/
def fig1LiteralEdges : List (StateA1 × Fin 2 × Fin 2 × StateA1) :=
  [ (.a, 0, 0, .a0), (.a0, 0, 0, .a), (.a, 1, 1, .a1), (.a1, 1, 1, .a),
    (.b, 0, 1, .b0), (.b0, 0, 1, .b), (.b, 1, 0, .b1), (.b1, 0, 1, .b),
    (.c, 0, 0, .c0), (.c0, 1, 1, .c), (.c, 1, 1, .c1), (.c1, 0, 0, .c),
    (.a0, 1, 1, .b), (.a1, 0, 0, .b), (.b0, 1, 0, .c), (.b1, 1, 0, .a),
    (.c0, 1, 0, .b), (.c1, 1, 1, .b) ]

/-- Determinism and completeness condition for a directed Moore-diagram edge list: every pair
`(q, x)` has a unique `(output, target)` edge `(q, x, y, s) ∈ E`. -/
def IsValidMooreDiagram {Q X : Type*} (E : List (Q × X × X × Q)) : Prop :=
  ∀ (q : Q) (x : X), ∃! y_s : X × Q, (q, x, y_s.1, y_s.2) ∈ E

/-- Definitional unfolding of `IsValidMooreDiagram`. -/
theorem isValidMooreDiagram_def {Q X : Type*} (E : List (Q × X × X × Q)) :
    IsValidMooreDiagram E =
      (∀ (q : Q) (x : X), ∃! y_s : X × Q, (q, x, y_s.1, y_s.2) ∈ E) := by rfl

/-- Equivalence characterization of `IsValidMooreDiagram`. -/
@[simp, grind =]
theorem isValidMooreDiagram_iff {Q X : Type*} {E : List (Q × X × X × Q)} :
    IsValidMooreDiagram E ↔
      ∀ (q : Q) (x : X), ∃! y_s : X × Q, (q, x, y_s.1, y_s.2) ∈ E :=
  Iff.rfl

/-- The literal 18-arrow list `fig1LiteralEdges` is not a valid deterministic Moore diagram:
state `StateA1.c0` has no outgoing transition for input `0 : Fin 2` (and two distinct outgoing
transitions for input `1 : Fin 2`). -/
theorem not_isValidMooreDiagram_fig1LiteralEdges :
    ¬ IsValidMooreDiagram fig1LiteralEdges := by
  intro h
  obtain ⟨⟨y, s⟩, hmem, _⟩ := h .c0 0
  fin_cases y <;> cases s <;> simp [fig1LiteralEdges] at hmem

/-- Literal 18-arrow transition list `(source, input, output, target?)` on `StateA2` over
`Fin 2`, encoding out-of-diagram target labels as `none`. -/
def fig2LiteralEdges : List (StateA2 × Fin 2 × Fin 2 × Option StateA2) :=
  [ (.d, 0, 0, some .d0), (.d0, 0, 0, some .d), (.d, 1, 1, some .d1), (.d1, 0, 0, some .d),
    (.e, 0, 1, some .e0), (.e0, 0, 0, some .e), (.e, 1, 0, some .e1), (.e1, 1, 1, some .e),
    (.f, 0, 0, some .f0), (.f0, 1, 1, some .f), (.f, 1, 1, some .f1), (.f1, 1, 1, some .f),
    (.d0, 1, 1, none), (.d1, 1, 1, some .e), (.e0, 1, 1, some .f), (.e1, 0, 0, some .d),
    (.f0, 0, 0, some .e), (.f1, 0, 0, none) ]

/-- Not every edge in `fig2LiteralEdges` targets a vertex of `StateA2` (specifically, the
transitions `(d0, 1)` and `(f1, 0)` point to `none`, representing the external label `(b)`). -/
theorem not_targetsInStateA2_fig2LiteralEdges :
    ¬ ∀ e ∈ fig2LiteralEdges, e.2.2.2.isSome := by
  intro h
  simpa using h (.d0, 1, 1, none) (by simp [fig2LiteralEdges])

private def bit2 (a b : Fin 2) : Fin 2 → Fin 2 := fun k ↦ if k = 0 then a else b
private theorem bit2_zero (a b : Fin 2) : bit2 a b 0 = a := rfl
private theorem bit2_one (a b : Fin 2) : bit2 a b 1 = b := rfl
private theorem fin2_one_add_one : (1 : Fin 2) + 1 = 0 := rfl

private theorem bit2_ne_of_snd {a₁ a₂ b₁ b₂ : Fin 2} (hb : b₁ ≠ b₂) :
    bit2 a₁ b₁ ≠ bit2 a₂ b₂ := fun h ↦ hb (congrFun h 1)

private theorem tauPerm2_bit2 (a b : Fin 2) :
    tauPerm 2 (by decide) (bit2 a b) = bit2 (a + b) b := by
  funext k; rw [tauPerm_apply, show i0 2 (by decide) = 0 from rfl,
    show i1 2 (by decide) = 1 from rfl]
  fin_cases k <;> rfl

private theorem sigmaTauPerm2_bit2 (a b : Fin 2) :
    (sigmaPerm 2 (by decide) * tauPerm 2 (by decide)) (bit2 a b) = bit2 (a + b + 1) b := by
  funext k; rw [Equiv.Perm.mul_apply, tauPerm2_bit2, sigmaPerm_apply,
    show (⟨0, by omega⟩ : Fin 2) = 0 from rfl]
  fin_cases k <;> rfl

private theorem piPerm2_bit2 (a b : Fin 2) :
    piPerm 2 0 1 (bit2 a b) = bit2 b a := by
  funext k; fin_cases k <;> simp [piPerm_apply, bit2]

private theorem paperS2_bit2_cons (a b : Fin 2) (w : List (Fin 2 → Fin 2)) :
    paperS 2 0 1 (bit2 a b :: w) = bit2 b a :: paperS 2 0 1 w := by
  rw [TreeAut.apply_cons, firstLevelPerm_paperS, piPerm2_bit2, restrictLetter_paperS]

private theorem paperT1_bit2_cons (a b : Fin 2) (w : List (Fin 2 → Fin 2)) :
    paperT1 2 (by decide) (bit2 a b :: w) =
      bit2 (a + b) b ::
        if a = 1 ∧ b = 1 then paperT2 2 (by decide) w else paperT1 2 (by decide) w := by
  rw [TreeAut.apply_cons, firstLevelPerm_paperT1, tauPerm2_bit2, restrictLetter_paperT1,
    show i0 2 (by decide) = 0 from rfl, show i1 2 (by decide) = 1 from rfl, bit2_zero, bit2_one]
  split_ifs <;> rfl

private theorem paperT2_bit2_cons (a b : Fin 2) (w : List (Fin 2 → Fin 2)) :
    paperT2 2 (by decide) (bit2 a b :: w) =
      bit2 (a + b + 1) b ::
        if a = 1 ∧ b = 0 then paperT1 2 (by decide) w else paperT2 2 (by decide) w := by
  rw [TreeAut.apply_cons, firstLevelPerm_paperT2, sigmaTauPerm2_bit2, restrictLetter_paperT2,
    show i0 2 (by decide) = 0 from rfl, show i1 2 (by decide) = 1 from rfl, bit2_zero, bit2_one]
  split_ifs <;> rfl

private theorem paperT1_inv_bit2_cons (a b : Fin 2) (w : List (Fin 2 → Fin 2)) :
    (paperT1 2 (by decide))⁻¹ (bit2 a b :: w) =
      bit2 (a + b) b ::
        if a = 0 ∧ b = 1 then (paperT2 2 (by decide))⁻¹ w else (paperT1 2 (by decide))⁻¹ w := by
  rw [TreeAut.apply_cons, firstLevelPerm_paperT1_inv, tauPerm2_bit2, restrictLetter_paperT1_inv,
    show i0 2 (by decide) = 0 from rfl, show i1 2 (by decide) = 1 from rfl, bit2_zero, bit2_one]
  split_ifs <;> rfl

private theorem paperT2_inv_bit2_cons (a b : Fin 2) (w : List (Fin 2 → Fin 2)) :
    (paperT2 2 (by decide))⁻¹ (bit2 a b :: w) =
      bit2 (a + b + 1) b ::
        if a = 0 ∧ b = 0 then (paperT1 2 (by decide))⁻¹ w else (paperT2 2 (by decide))⁻¹ w := by
  rw [TreeAut.apply_cons, firstLevelPerm_paperT2_inv, sigmaTauPerm2_bit2,
    restrictLetter_paperT2_inv, show i0 2 (by decide) = 0 from rfl,
    show i1 2 (by decide) = 1 from rfl, bit2_zero, bit2_one]
  split_ifs <;> rfl

private theorem fin2_one_eq_zero : ((1 : Fin 2) = 0) = False := by decide
private theorem fin2_zero_eq_one : ((0 : Fin 2) = 1) = False := by decide

/-- Under the literal `paperT2` transition rule, no group homomorphism
`Matrix.SpecialLinearGroup (Fin 2) ℤ →* (TreeAut (Fin 2 → Fin 2))ᵐᵒᵖ` sends
`transvection one_ne_zero 1 ↦ op (paperT1 2 _)` and
`transvection zero_ne_one 1 ↦ op (paperS1 2 _)`, because the braid relation in
$\mathrm{SL}(2, \mathbb{Z})$ fails at tree depth $3$. -/
theorem not_exists_hom_SL2_paperT1_paperS1 :
    ¬ ∃ φ : Matrix.SpecialLinearGroup (Fin 2) ℤ →* (TreeAut (Fin 2 → Fin 2))ᵐᵒᵖ,
      φ (Matrix.SpecialLinearGroup.transvection one_ne_zero 1) =
        MulOpposite.op (paperT1 2 (by decide)) ∧
      φ (Matrix.SpecialLinearGroup.transvection zero_ne_one 1) =
        MulOpposite.op (paperS1 2 (by decide)) := by
  rintro ⟨φ, h1, h2⟩
  let A : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    Matrix.SpecialLinearGroup.transvection one_ne_zero 1
  let C : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    Matrix.SpecialLinearGroup.transvection zero_ne_one 1
  let B : Matrix.SpecialLinearGroup (Fin 2) ℤ := C⁻¹
  have hbraid : A * B * A = B * A * B := by
    apply Subtype.ext; ext i j
    have htoGL : ((Matrix.SpecialLinearGroup.toGL (A * B * A) :
          Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) i j =
        ((Matrix.SpecialLinearGroup.toGL (B * A * B) :
          Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) i j := by
      dsimp only [A, B, C]
      simp only [map_mul, map_inv, TauCeti.toGL_transvection_eq_transvectionUnit,
        TauCeti.transvectionUnit_inv, Units.val_mul, TauCeti.coe_transvectionUnit,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.transvection, Matrix.add_apply,
        Matrix.one_apply, Matrix.single_apply]
      fin_cases i <;> fin_cases j <;> decide
    exact htoGL
  let s1 := paperS1 2 (by decide)
  let t1 := paperT1 2 (by decide)
  have hφB : φ B = MulOpposite.op s1⁻¹ := by dsimp only [B, C]; rw [map_inv, h2, MulOpposite.op_inv]
  have htree : t1 * s1⁻¹ * t1 = s1⁻¹ * t1 * s1⁻¹ := by
    apply MulOpposite.op_injective
    have hL : φ (A * B * A) = MulOpposite.op (t1 * s1⁻¹ * t1) := by
      dsimp only [A]; simp only [map_mul, h1, hφB]; rfl
    have hR : φ (B * A * B) = MulOpposite.op (s1⁻¹ * t1 * s1⁻¹) := by
      dsimp only [A]; simp only [map_mul, h1, hφB]; rfl
    rw [← hL, ← hR, hbraid]
  have hs1inv : s1⁻¹ = paperS 2 0 1 * (paperT1 2 (by decide))⁻¹ * paperS 2 0 1 := by
    simp only [s1, paperS1_def, show i0 2 (by decide) = 0 from rfl,
      show i1 2 (by decide) = 1 from rfl, mul_inv_rev, paperS_inv, mul_assoc]
  let w : List (Fin 2 → Fin 2) := [bit2 1 0, bit2 0 0, bit2 0 0]
  have heval := congrArg (fun u : TreeAut (Fin 2 → Fin 2) ↦ u w) htree
  simp only [TreeAut.mul_apply, t1, hs1inv, w, paperS2_bit2_cons, paperT1_bit2_cons,
    paperT2_bit2_cons, paperT1_inv_bit2_cons, paperT2_inv_bit2_cons, TreeAut.apply_nil,
    add_zero, zero_add, fin2_one_add_one, fin2_one_eq_zero, fin2_zero_eq_one,
    and_self, and_true, and_false, ↓reduceIte] at heval
  exact bit2_ne_of_snd (by decide : (0 : Fin 2) ≠ 1)
    (List.cons.inj (List.cons.inj (List.cons.inj heval).2).2).1

end DiagramAudit

/-! ### 2. Repaired Binary Moore Automata $\mathcal{A}_1$ and $\mathcal{A}_2$ and State Counts -/

section BinaryMooreAutomata

/-- Repaired nine-state binary invertible Mealy automaton $\mathcal{A}_1$ on `StateA1` realizing
the prefix-block encoding of $\{t_1^2, t_1 t_2, t_2^2\}$. -/
def mooreA1 : MealyAutomaton StateA1 (Fin 2) where
  output
    | .b | .b0 | .b1 => Equiv.swap 0 1
    | .a | .a0 | .a1 | .c | .c0 | .c1 => 1
  step q x := match q with
    | .a => if x = 0 then .a0 else .a1
    | .a0 => if x = 0 then .a else .b
    | .a1 => if x = 0 then .b else .a
    | .b => if x = 0 then .b0 else .b1
    | .b0 => if x = 0 then .a else .c
    | .b1 => .b
    | .c => if x = 0 then .c0 else .c1
    | .c0 => if x = 0 then .b else .c
    | .c1 => if x = 0 then .c else .b

/-- Output permutation of `mooreA1` at state `q : StateA1`. -/
@[simp, grind =]
theorem mooreA1_output (q : StateA1) :
    mooreA1.output q = match q with
      | .b | .b0 | .b1 => Equiv.swap 0 1
      | .a | .a0 | .a1 | .c | .c0 | .c1 => 1 := by rfl

/-- State transition of `mooreA1` at state `q : StateA1` and input `x : Fin 2`. -/
@[simp, grind =]
theorem mooreA1_step (q : StateA1) (x : Fin 2) :
    mooreA1.step q x = match q with
      | .a => if x = 0 then .a0 else .a1
      | .a0 => if x = 0 then .a else .b
      | .a1 => if x = 0 then .b else .a
      | .b => if x = 0 then .b0 else .b1
      | .b0 => if x = 0 then .a else .c
      | .b1 => .b
      | .c => if x = 0 then .c0 else .c1
      | .c0 => if x = 0 then .b else .c
      | .c1 => if x = 0 then .c else .b := by rfl

/-- Repaired nine-vertex binary invertible Mealy automaton $\mathcal{A}_2$ on `StateA2` realizing
the prefix-block encoding of $\{s_1^2, s_1 s_2, s_2^2\}$. -/
def mooreA2 : MealyAutomaton StateA2 (Fin 2) where
  output
    | .e => Equiv.swap 0 1
    | .d | .d0 | .d1 | .e0 | .e1 | .f | .f0 | .f1 => 1
  step q x := match q with
    | .d => if x = 0 then .d0 else .d1
    | .d0 => if x = 0 then .d else .e
    | .d1 => if x = 0 then .d else .e
    | .e => if x = 0 then .e0 else .e1
    | .e0 => if x = 0 then .d else .f
    | .e1 => .e
    | .f => if x = 0 then .f0 else .f1
    | .f0 => if x = 0 then .e else .f
    | .f1 => if x = 0 then .e else .f

/-- Output permutation of `mooreA2` at state `q : StateA2`. -/
@[simp, grind =]
theorem mooreA2_output (q : StateA2) :
    mooreA2.output q = match q with
      | .e => Equiv.swap 0 1
      | .d | .d0 | .d1 | .e0 | .e1 | .f | .f0 | .f1 => 1 := by rfl

/-- State transition of `mooreA2` at state `q : StateA2` and input `x : Fin 2`. -/
@[simp, grind =]
theorem mooreA2_step (q : StateA2) (x : Fin 2) :
    mooreA2.step q x = match q with
      | .d => if x = 0 then .d0 else .d1
      | .d0 => if x = 0 then .d else .e
      | .d1 => if x = 0 then .d else .e
      | .e => if x = 0 then .e0 else .e1
      | .e0 => if x = 0 then .d else .f
      | .e1 => .e
      | .f => if x = 0 then .f0 else .f1
      | .f0 => if x = 0 then .e else .f
      | .f1 => if x = 0 then .e else .f := by rfl

/-- Binary rooted-tree automorphism $a \in \mathrm{Aut}(\mathcal{T}_2)$ defined by initial state
`StateA1.a` of `mooreA1`. -/
def freeGenA : TreeAut (Fin 2) := mooreA1.toTreeAut .a

/-- Binary rooted-tree automorphism $b \in \mathrm{Aut}(\mathcal{T}_2)$ defined by state
`StateA1.b` of `mooreA1`. -/
def freeGenB : TreeAut (Fin 2) := mooreA1.toTreeAut .b

/-- Binary rooted-tree automorphism $c \in \mathrm{Aut}(\mathcal{T}_2)$ defined by state
`StateA1.c` of `mooreA1`. -/
def freeGenC : TreeAut (Fin 2) := mooreA1.toTreeAut .c

/-- Binary rooted-tree automorphism $d \in \mathrm{Aut}(\mathcal{T}_2)$ defined by initial state
`StateA2.d` of `mooreA2`. -/
def freeGenD : TreeAut (Fin 2) := mooreA2.toTreeAut .d

/-- Binary rooted-tree automorphism $e \in \mathrm{Aut}(\mathcal{T}_2)$ defined by state
`StateA2.e` of `mooreA2`. -/
def freeGenE : TreeAut (Fin 2) := mooreA2.toTreeAut .e

/-- Binary rooted-tree automorphism $f \in \mathrm{Aut}(\mathcal{T}_2)$ defined by state
`StateA2.f` of `mooreA2`. -/
def freeGenF : TreeAut (Fin 2) := mooreA2.toTreeAut .f

/-- Definitional unfolding of `freeGenA`. -/
theorem freeGenA_def : freeGenA = mooreA1.toTreeAut .a := by rfl

/-- Definitional unfolding of `freeGenB`. -/
theorem freeGenB_def : freeGenB = mooreA1.toTreeAut .b := by rfl

/-- Definitional unfolding of `freeGenC`. -/
theorem freeGenC_def : freeGenC = mooreA1.toTreeAut .c := by rfl

/-- Definitional unfolding of `freeGenD`. -/
theorem freeGenD_def : freeGenD = mooreA2.toTreeAut .d := by rfl

/-- Definitional unfolding of `freeGenE`. -/
theorem freeGenE_def : freeGenE = mooreA2.toTreeAut .e := by rfl

/-- Definitional unfolding of `freeGenF`. -/
theorem freeGenF_def : freeGenF = mooreA2.toTreeAut .f := by rfl

/-- `freeGenA` is a finite-state binary rooted-tree automorphism. -/
@[simp]
theorem isFiniteState_freeGenA : freeGenA.IsFiniteState := mooreA1.isFiniteState_toTreeAut .a

/-- `freeGenB` is a finite-state binary rooted-tree automorphism. -/
@[simp]
theorem isFiniteState_freeGenB : freeGenB.IsFiniteState := mooreA1.isFiniteState_toTreeAut .b

/-- `freeGenC` is a finite-state binary rooted-tree automorphism. -/
@[simp]
theorem isFiniteState_freeGenC : freeGenC.IsFiniteState := mooreA1.isFiniteState_toTreeAut .c

/-- `freeGenD` is a finite-state binary rooted-tree automorphism. -/
@[simp]
theorem isFiniteState_freeGenD : freeGenD.IsFiniteState := mooreA2.isFiniteState_toTreeAut .d

/-- `freeGenE` is a finite-state binary rooted-tree automorphism. -/
@[simp]
theorem isFiniteState_freeGenE : freeGenE.IsFiniteState := mooreA2.isFiniteState_toTreeAut .e

/-- `freeGenF` is a finite-state binary rooted-tree automorphism. -/
@[simp]
theorem isFiniteState_freeGenF : freeGenF.IsFiniteState := mooreA2.isFiniteState_toTreeAut .f

/-- Generator $a$ packaged as an element of `TreeAut.finiteStateSubgroup (Fin 2)`. -/
def freeGenAFiniteState : TreeAut.finiteStateSubgroup (Fin 2) :=
  ⟨freeGenA, TreeAut.mem_finiteStateSubgroup_iff.mpr isFiniteState_freeGenA⟩

/-- Generator $d$ packaged as an element of `TreeAut.finiteStateSubgroup (Fin 2)`. -/
def freeGenDFiniteState : TreeAut.finiteStateSubgroup (Fin 2) :=
  ⟨freeGenD, TreeAut.mem_finiteStateSubgroup_iff.mpr isFiniteState_freeGenD⟩

/-- Underlying tree automorphism of `freeGenAFiniteState` is `freeGenA`. -/
@[simp]
theorem coe_freeGenAFiniteState : (freeGenAFiniteState : TreeAut (Fin 2)) = freeGenA := by rfl

/-- Underlying tree automorphism of `freeGenDFiniteState` is `freeGenD`. -/
@[simp]
theorem coe_freeGenDFiniteState : (freeGenDFiniteState : TreeAut (Fin 2)) = freeGenD := by rfl

private theorem mooreA1_reachable (s : StateA1) :
    ∃ v : List (Fin 2), mooreA1.stepWord .a v = s := by
  cases s
  exacts [⟨[], rfl⟩, ⟨[0], rfl⟩, ⟨[1], rfl⟩, ⟨[0, 1], rfl⟩, ⟨[0, 1, 0], rfl⟩,
    ⟨[0, 1, 1], rfl⟩, ⟨[0, 1, 0, 1], rfl⟩, ⟨[0, 1, 0, 1, 0], rfl⟩, ⟨[0, 1, 0, 1, 1], rfl⟩]

private theorem stepBit_eq_of_toTreeAut_eq {Q : Type*} {M : MealyAutomaton Q (Fin 2)} {q₁ q₂ : Q}
    (h : M.toTreeAut q₁ = M.toTreeAut q₂) (v : List (Fin 2)) :
    M.output (M.stepWord q₁ v) 0 = M.output (M.stepWord q₂ v) 0 := by
  simpa using congrArg (fun g : TreeAut (Fin 2) ↦ (g.restrict v).firstLevelPerm 0) h

private theorem injective_mooreA1_toTreeAut : Function.Injective mooreA1.toTreeAut := by
  intro q₁ q₂ h
  have h0 := stepBit_eq_of_toTreeAut_eq h []
  have h1 := stepBit_eq_of_toTreeAut_eq h [0]
  have h2 := stepBit_eq_of_toTreeAut_eq h [1]
  have h3 := stepBit_eq_of_toTreeAut_eq h [0, 0]
  have h4 := stepBit_eq_of_toTreeAut_eq h [0, 0, 0]
  have h5 := stepBit_eq_of_toTreeAut_eq h [1, 0, 0]
  cases q₁ <;> cases q₂ <;> simp at h0 h1 h2 h3 h4 h5 ⊢

/-- Exact state count of `freeGenA` is `9`. -/
@[simp]
theorem stateCount_freeGenA : freeGenA.stateCount = 9 := by
  rw [freeGenA_def, mooreA1.stateCount_toTreeAut_eq_of_injective_of_reachable .a
    injective_mooreA1_toTreeAut mooreA1_reachable, Nat.card_eq_fintype_card,
    Fintype.card_congr stateA1EquivFin9, Fintype.card_fin]

private inductive StateA2Red
  | d | d0 | e | e0 | e1 | f | f0
  deriving DecidableEq

private def stateA2RedEquivFin7 : StateA2Red ≃ Fin 7 where
  toFun | .d => 0 | .d0 => 1 | .e => 2 | .e0 => 3 | .e1 => 4 | .f => 5 | .f0 => 6
  invFun := ![.d, .d0, .e, .e0, .e1, .f, .f0]
  left_inv q := by cases q <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance instFintypeStateA2Red : Fintype StateA2Red :=
  Fintype.ofEquiv (Fin 7) stateA2RedEquivFin7.symm

private def projA2 : StateA2 → StateA2Red
  | .d => .d | .d0 | .d1 => .d0 | .e => .e | .e0 => .e0 | .e1 => .e1 | .f => .f | .f0 | .f1 => .f0

private def mooreA2Red : MealyAutomaton StateA2Red (Fin 2) where
  output
    | .e => Equiv.swap 0 1
    | .d | .d0 | .e0 | .e1 | .f | .f0 => 1
  step q x := match q with
    | .d => .d0
    | .d0 => if x = 0 then .d else .e
    | .e => if x = 0 then .e0 else .e1
    | .e0 => if x = 0 then .d else .f
    | .e1 => .e
    | .f => .f0
    | .f0 => if x = 0 then .e else .f

private theorem mooreA2_toTreeAut_eq_red (q : StateA2) :
    mooreA2.toTreeAut q = mooreA2Red.toTreeAut (projA2 q) := by
  symm
  refine mooreA2.eq_toTreeAut_of_wreathMk (g := fun s ↦ mooreA2Red.toTreeAut (projA2 s))
    (fun s ↦ ?_) q
  rw [MealyAutomaton.toTreeAut_eq_wreathMk]
  refine congrArg₂ TreeAut.wreathMk (by cases s <;> rfl) (funext fun x ↦ ?_)
  cases s <;> fin_cases x <;> rfl

/-- States `d0` and `d1` of `mooreA2` induce the same tree automorphism. -/
theorem mooreA2_toTreeAut_d0_eq_d1 : mooreA2.toTreeAut .d0 = mooreA2.toTreeAut .d1 := by
  rw [mooreA2_toTreeAut_eq_red .d0, mooreA2_toTreeAut_eq_red .d1]; rfl

/-- States `f0` and `f1` of `mooreA2` induce the same tree automorphism. -/
theorem mooreA2_toTreeAut_f0_eq_f1 : mooreA2.toTreeAut .f0 = mooreA2.toTreeAut .f1 := by
  rw [mooreA2_toTreeAut_eq_red .f0, mooreA2_toTreeAut_eq_red .f1]; rfl

private theorem mooreA2Red_reachable (s : StateA2Red) :
    ∃ v : List (Fin 2), mooreA2Red.stepWord .d v = s := by
  cases s
  exacts [⟨[], rfl⟩, ⟨[0], rfl⟩, ⟨[0, 1], rfl⟩, ⟨[0, 1, 0], rfl⟩,
    ⟨[0, 1, 1], rfl⟩, ⟨[0, 1, 0, 1], rfl⟩, ⟨[0, 1, 0, 1, 0], rfl⟩]

private theorem injective_mooreA2Red_toTreeAut : Function.Injective mooreA2Red.toTreeAut := by
  intro q₁ q₂ h
  have h0 := stepBit_eq_of_toTreeAut_eq h []
  have h1 := stepBit_eq_of_toTreeAut_eq h [0]
  have h2 := stepBit_eq_of_toTreeAut_eq h [1]
  have h3 := stepBit_eq_of_toTreeAut_eq h [0, 1]
  have h4 := stepBit_eq_of_toTreeAut_eq h [0, 0]
  cases q₁ <;> cases q₂ <;> simp [mooreA2Red] at h0 h1 h2 h3 h4 ⊢

/-- Exact state count of `freeGenD` is `7` (since `d0` and `d1` induce equal states, as do `f0`
and `f1`). -/
@[simp]
theorem stateCount_freeGenD : freeGenD.stateCount = 7 := by
  have hd : freeGenD = mooreA2Red.toTreeAut .d := mooreA2_toTreeAut_eq_red .d
  rw [hd, mooreA2Red.stateCount_toTreeAut_eq_of_injective_of_reachable .d
    injective_mooreA2Red_toTreeAut mooreA2Red_reachable, Nat.card_eq_fintype_card,
    Fintype.card_congr stateA2RedEquivFin7, Fintype.card_fin]

end BinaryMooreAutomata

end Papers.arxiv_2309_01241
