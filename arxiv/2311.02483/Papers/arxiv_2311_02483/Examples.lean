module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Centers of
   quantum-Wajsberg algebras", arXiv:2311.02483v1, https://arxiv.org/abs/2311.02483. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_02483/README.md.
-/

public import Papers.arxiv_2311_02483.WajsbergCenter
public import Papers.arxiv_2311_02483.OMLCenter

/-!
# Concrete Quantum-Wajsberg Algebras, Non-Distributive OML-Centers, and Center Witnesses

This module formalizes the concrete 6-element quantum-Wajsberg algebra and non-distributivity of
the OML-center from Section 5 of L. C. Ciungu, *Centers of quantum-Wajsberg algebras*
(`arXiv:2311.02483v1`), together with the counterexample to the literal printed right-hand side of
Proposition 4.4(2) and non-vacuity witnesses for quasi-linear quantum-Wajsberg algebras and
simultaneous proper Wajsberg- and OML-centers, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_02483.SixElemOMLQW`: the 6-element quantum-Wajsberg algebra
  $X = \{0, a, b, c, d, 1\}$ with trivial Wajsberg-center $\mathcal{Z}(X) = \{0, 1\}$ and full
  OML-center $\mathcal{O}(X) = X$, verifying the operation tables for $\to$, $\Cap$, $\Cup_L$, and
  $\Cap_L$, the induced `ComplOrthomodularLattice` structure, and $\Cup_L \neq \Cup$,
  $\Cap_L \neq \Cap$.
- `Papers.arxiv_2311_02483.SixElemOMLQW.cupL_a_capL_b_c_ne`,
  `Papers.arxiv_2311_02483.exists_omlCenter_sup_inf_ne`: failure of lattice distributivity
  $a \Cup_L (b \Cap_L c) = a \neq 1 = (a \Cup_L b) \Cap_L (a \Cup_L c)$ in
  `OMLCenter SixElemOMLQW`.
- `Papers.arxiv_2311_02483.odot_one_cap_one_zero_ne_cap_odot_cup`,
  `Papers.arxiv_2311_02483.not_forall_odot_cap_eq_cap_odot_cup`,
  `Papers.arxiv_2311_02483.exists_mem_centerSet_sixElemOMLQW_odot_cap_ne`: disproof of the
  literal typographical identity $x \odot (y \Cap z) = (x \odot y) \Cap (x \Cup z)$ on every
  nontrivial quantum-Wajsberg algebra (in particular on `SixElemOMLQW` and `Bool`).
- `Papers.arxiv_2311_02483.QuasiLinearFour`: a 4-element quasi-linear quantum-Wajsberg algebra
  that is not join-commutative ($\mathcal{Z}(X) = \{0, 1\} \neq X$), witnessing non-Wajsberg
  quasi-linearity.
- `Papers.arxiv_2311_02483.LukThreeChain`, `Papers.arxiv_2311_02483.QWProd`,
  `Papers.arxiv_2311_02483.mem_centerSet_qwProd_iff`,
  `Papers.arxiv_2311_02483.mem_omlCenterSet_qwProd_iff`: the 3-element Łukasiewicz chain,
  componentwise direct products of quantum-Wajsberg algebras, and a witness
  `QWProd LukThreeChain SixElemOMLQW` with strictly intermediate, incomparable Wajsberg- and
  OML-centers.

## Source correspondence

Corresponds to Section 5, Section 4 (`\label{lqbe-30}`
typographical counterexample), and Section 3 (`\label{cqbe-180-10}`, `\label{cqbe-190}`
non-vacuity witnesses) of L. C. Ciungu, *Centers of quantum-Wajsberg algebras*
(`arXiv:2311.02483v1`):

- Example 5.13 (`\label{oqbe-120}`, `main.tex` lines 945–995): `SixElemOMLQW`,
  `SixElemOMLQW.impTable`, `SixElemOMLQW.instQuantumWajsbergAlgebra`, `SixElemOMLQW.capTable`,
  `SixElemOMLQW.cap_eq_capTable`, `SixElemOMLQW.centerSet_eq`,
  `SixElemOMLQW.wajsbergCenter_eq_bot`, `SixElemOMLQW.omlCenterSet_eq_univ`,
  `SixElemOMLQW.omlCenterSubalgebra_eq_top`, `SixElemOMLQW.cupLTable`,
  `SixElemOMLQW.cupL_eq_cupLTable`, `SixElemOMLQW.capLTable`, `SixElemOMLQW.capL_eq_capLTable`,
  `SixElemOMLQW.complOrthomodularLattice`, `SixElemOMLQW.cupL_a_b_ne_cup_a_b`,
  `SixElemOMLQW.capL_a_b_ne_cap_a_b`, `SixElemOMLQW.cupL_ne_cup`, `SixElemOMLQW.capL_ne_cap`.
- Remark 5.14 (`\label{oqbe-130}`, `main.tex` lines 997–999):
  `SixElemOMLQW.cupL_a_capL_b_c`, `SixElemOMLQW.capL_cupL_a_b_cupL_a_c`,
  `SixElemOMLQW.cupL_a_capL_b_c_ne`, `exists_omlCenter_sup_inf_ne`,
  `not_exists_distribLattice_omlCenter`.
- Proposition 4.4(2) (`\label{lqbe-30}`, `main.tex` line 688) typographical counterexample:
  `odot_one_cap_one_zero_ne_cap_odot_cup`, `not_forall_odot_cap_eq_cap_odot_cup`,
  `exists_mem_centerSet_odot_cap_ne_cap_odot_cup`,
  `exists_mem_centerSet_sixElemOMLQW_odot_cap_ne`, `exists_mem_centerSet_bool_odot_cap_ne`.
- Non-vacuity witnesses for Definition 3.20, Proposition 3.21, Theorem 4.8, and Sections 3–5:
  `QuasiLinearFour`,
  `LukThreeChain`, `QWProd`, `bot_lt_wajsbergCenter_lukThreeChain_sixElemOMLQW`,
  `wajsbergCenter_lukThreeChain_sixElemOMLQW_lt_top`,
  `bot_lt_omlCenterSubalgebra_lukThreeChain_sixElemOMLQW`,
  `omlCenterSubalgebra_lukThreeChain_sixElemOMLQW_lt_top`,
  `wajsbergCenter_ne_omlCenterSubalgebra_lukThreeChain_sixElemOMLQW`.

## Formalization Notes

In Proposition 4.4(2) (`\label{lqbe-30}`, `main.tex` line 688) of `arXiv:2311.02483v1`, the
printed right-hand side reads $(x \odot y) \Cap (x \Cup z)$ rather than
$(x \odot y) \Cap (x \odot z)$. For $x = 1$, $y = 1$, $z = 0 \in \mathcal{Z}(X)$ in any nontrivial
quantum-Wajsberg algebra $X$, $1 \odot (1 \Cap 0) = 0 \neq 1 = (1 \odot 1) \Cap (1 \Cup 0)$,
proved in `odot_one_cap_one_zero_ne_cap_odot_cup` and `not_forall_odot_cap_eq_cap_odot_cup` (the
intended distributivity identity is proved in `Papers.arxiv_2311_02483.CenterLattice`; see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2311_02483

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumWajsbergAlgebra

/-! ### The 6-Element Orthomodular Quantum-Wajsberg Algebra -/

/-- Carrier of the 6-element quantum-Wajsberg algebra $\{0, a, b, c, d, 1\}$ whose Wajsberg-center
is $\{0, 1\}$ and whose OML-center is the entire algebra (isomorphic to $MO_2$). -/
inductive SixElemOMLQW : Type | zero | a | b | c | d | one deriving DecidableEq, Repr

namespace SixElemOMLQW

/-- Finite enumeration of all six elements of `SixElemOMLQW`. -/
instance instFintype : Fintype SixElemOMLQW where
  elems := {.zero, .a, .b, .c, .d, .one}
  complete x := by cases x <;> simp

/-- `SixElemOMLQW` has distinct constants $0$ and $1$. -/
instance instNontrivial : Nontrivial SixElemOMLQW := ⟨⟨.zero, .one, by decide⟩⟩

/-- Default element `zero` of `SixElemOMLQW`. -/
instance instInhabited : Inhabited SixElemOMLQW := ⟨.zero⟩

/-- Bottom constant `0` of `SixElemOMLQW`. -/
instance instZero : Zero SixElemOMLQW := ⟨.zero⟩

/-- Top constant `1` of `SixElemOMLQW`. -/
instance instOne : One SixElemOMLQW := ⟨.one⟩

/-- Explicit implication table $\to$ on `SixElemOMLQW`. -/
def impTable : SixElemOMLQW → SixElemOMLQW → SixElemOMLQW
  | .zero, _ | _, .one => .one
  | .one, y => y
  | .a, .zero | .a, .c => .c
  | .b, .zero | .b, .d => .d
  | .c, .zero | .c, .a => .a
  | .d, .zero | .d, .b => .b
  | _, _ => .one

/-- BE preorder $x \le y \iff x \to y = 1$ on `SixElemOMLQW`. -/
instance instLE : LE SixElemOMLQW := ⟨fun x y ↦ impTable x y = .one⟩

/-- Decidability of the BE preorder `≤` on `SixElemOMLQW`. -/
instance instDecidableLE (x y : SixElemOMLQW) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (impTable x y = .one))

/-- BE algebra structure on `SixElemOMLQW`. -/
instance instBEAlgebra : BEAlgebra SixElemOMLQW where
  imp := impTable
  imp_self x := by cases x <;> rfl
  imp_one x := by cases x <;> rfl
  one_imp x := by cases x <;> rfl
  imp_left_comm x y z := by cases x <;> cases y <;> cases z <;> rfl
  le_iff_imp_eq_one _ _ := Iff.rfl

/-- Bounded BE algebra structure on `SixElemOMLQW`. -/
instance instBoundedBEAlgebra : BoundedBEAlgebra SixElemOMLQW where
  zero_le x := by cases x <;> rfl

/-- Evaluation of `imp` on `SixElemOMLQW` via `impTable`. -/
@[simp, grind =] theorem imp_eq (x y : SixElemOMLQW) : imp x y = impTable x y := by rfl

/-- Involutive BE algebra structure on `SixElemOMLQW`. -/
instance instInvolutiveBEAlgebra : InvolutiveBEAlgebra SixElemOMLQW where
  bCompl_bCompl x := by rw [bCompl_def, bCompl_def, imp_eq, imp_eq]; cases x <;> rfl

/-- Evaluation of `bCompl` on `SixElemOMLQW` via `impTable · .zero`. -/
@[simp, grind =] theorem bCompl_eq (x : SixElemOMLQW) : bCompl x = impTable x .zero := by
  rw [bCompl_def, imp_eq]; rfl

/-- Explicit derived meet table $\Cap$ on `SixElemOMLQW`. -/
def capTable : SixElemOMLQW → SixElemOMLQW → SixElemOMLQW
  | .zero, _ | _, .zero => .zero
  | .a, .c | .c, .a | .b, .d | .d, .b => .zero
  | x, .one => x
  | _, y => y

private lemma cap_eq_capTable_aux (x y : SixElemOMLQW) : cap x y = capTable x y := by
  rw [cap_def, bCompl_eq, bCompl_eq, bCompl_eq, imp_eq, imp_eq]; cases x <;> cases y <;> rfl

/-- Quantum-Wajsberg algebra structure on `SixElemOMLQW`. -/
instance instQuantumWajsbergAlgebra : QuantumWajsbergAlgebra SixElemOMLQW where
  imp_cap_cap x y z := by
    simp only [cap_eq_capTable_aux, imp_eq]; cases x <;> cases y <;> cases z <;> rfl

/-- Agreement of the derived meet `cap` on `SixElemOMLQW` with `capTable`. -/
@[simp, grind =] theorem cap_eq_capTable (x y : SixElemOMLQW) : cap x y = capTable x y :=
  cap_eq_capTable_aux x y

/-- Failure of $\Cap$-commutativity on `.a` and `.b` in `SixElemOMLQW`. -/
theorem cap_a_b_ne_cap_b_a : cap SixElemOMLQW.a .b ≠ cap .b .a := by
  rw [cap_eq_capTable, cap_eq_capTable]; decide

/-- The element `.a` does not belong to the commutative center of `SixElemOMLQW`. -/
theorem a_not_mem_centerSet : SixElemOMLQW.a ∉ centerSet SixElemOMLQW := fun h ↦
  cap_a_b_ne_cap_b_a (commutes_iff.mp (mem_centerSet_iff.mp h .b))

/-- The commutative center of `SixElemOMLQW` consists strictly of $\{0, 1\}$. -/
theorem centerSet_eq : centerSet SixElemOMLQW = {0, 1} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · cases x with
    | zero => exact Or.inl rfl
    | one => exact Or.inr rfl
    | a | c =>
      have h := commutes_iff.mp (mem_centerSet_iff.mp hx .b)
      rw [cap_eq_capTable, cap_eq_capTable] at h; cases h
    | b | d =>
      have h := commutes_iff.mp (mem_centerSet_iff.mp hx .a)
      rw [cap_eq_capTable, cap_eq_capTable] at h; cases h
  · rintro (rfl | rfl)
    · exact zero_mem_centerSet
    · exact one_mem_centerSet

/-- The Wajsberg-center subalgebra of `SixElemOMLQW` is the bottom subalgebra $\{0, 1\}$. -/
theorem wajsbergCenter_eq_bot : wajsbergCenter SixElemOMLQW = ⊥ := by
  rw [← SetLike.coe_set_eq, coe_wajsbergCenter, QWSubalgebra.coe_bot, centerSet_eq]

/-- Every element of `SixElemOMLQW` satisfies $x = x^* \to x$, so $\mathcal{O}(X) = X$. -/
theorem omlCenterSet_eq_univ : omlCenterSet SixElemOMLQW = Set.univ := by
  rw [omlCenterSet_eq_univ_iff]; intro x; rw [bCompl_eq, imp_eq]; cases x <;> rfl

/-- The OML-center subalgebra of `SixElemOMLQW` is the improper subalgebra $\top$. -/
theorem omlCenterSubalgebra_eq_top : omlCenterSubalgebra SixElemOMLQW = ⊤ :=
  omlCenterSubalgebra_eq_top_iff.mpr omlCenterSet_eq_univ

/-- Explicit OML-join table $\Cup_L$ on `SixElemOMLQW`. -/
def cupLTable : SixElemOMLQW → SixElemOMLQW → SixElemOMLQW
  | .zero, y => y
  | x, .zero => x
  | .a, .a => .a | .b, .b => .b | .c, .c => .c | .d, .d => .d
  | _, _ => .one

/-- Agreement of `cupL` on `SixElemOMLQW` with `cupLTable`. -/
@[simp, grind =] theorem cupL_eq_cupLTable (x y : SixElemOMLQW) : cupL x y = cupLTable x y := by
  rw [cupL_def, bCompl_eq, imp_eq]; cases x <;> cases y <;> rfl

/-- Explicit OML-meet table $\Cap_L$ on `SixElemOMLQW`. -/
def capLTable : SixElemOMLQW → SixElemOMLQW → SixElemOMLQW
  | .zero, _ | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | .a, .a => .a | .b, .b => .b | .c, .c => .c | .d, .d => .d
  | _, _ => .zero

/-- Agreement of `capL` on `SixElemOMLQW` with `capLTable`. -/
@[simp, grind =] theorem capL_eq_capLTable (x y : SixElemOMLQW) : capL x y = capLTable x y := by
  rw [capL_def, odot_def, bCompl_eq, bCompl_eq, imp_eq]; cases x <;> cases y <;> rfl

/-- Induced orthomodular lattice structure `(SixElemOMLQW, capL, cupL, bCompl, 0, 1)` directly on
`SixElemOMLQW` via $\mathcal{O}(\mathrm{SixElemOMLQW}) = \mathrm{SixElemOMLQW}$. -/
@[instance_reducible]
def complOrthomodularLattice : ComplOrthomodularLattice SixElemOMLQW :=
  toComplOrthomodularLatticeOfOmlCenterSetEqUniv omlCenterSet_eq_univ

/-- Existential witness that `(SixElemOMLQW, capL, cupL, bCompl, 0, 1)` forms a
`ComplOrthomodularLattice`. -/
theorem exists_complOrthomodularLattice :
    ∃ L : ComplOrthomodularLattice SixElemOMLQW,
      (∀ x y : SixElemOMLQW, @Max.max SixElemOMLQW L.toMax x y = cupL x y) ∧
      (∀ x y : SixElemOMLQW, @Min.min SixElemOMLQW L.toMin x y = capL x y) ∧
      (∀ x : SixElemOMLQW, @Compl.compl SixElemOMLQW L.toCompl x = bCompl x) ∧
      @Bot.bot SixElemOMLQW L.toBot = 0 ∧ @Top.top SixElemOMLQW L.toTop = 1 :=
  exists_complOrthomodularLattice_iff_omlCenterSet_eq_univ.mpr omlCenterSet_eq_univ

/-- Explicit witness $a \Cup_L b = 1 \neq b = a \Cup b$ separating $\Cup_L$ from $\Cup$. -/
theorem cupL_a_b_ne_cup_a_b : cupL SixElemOMLQW.a .b ≠ cup .a .b := by
  rw [cupL_eq_cupLTable, cup_def, imp_eq, imp_eq]; decide

/-- Explicit witness $a \Cap_L b = 0 \neq b = a \Cap b$ separating $\Cap_L$ from $\Cap$. -/
theorem capL_a_b_ne_cap_a_b : capL SixElemOMLQW.a .b ≠ cap .a .b := by
  rw [capL_eq_capLTable, cap_eq_capTable]; decide

/-- The binary operations $\Cup_L$ and $\Cup$ do not coincide on `SixElemOMLQW`. -/
theorem cupL_ne_cup : (cupL : SixElemOMLQW → SixElemOMLQW → SixElemOMLQW) ≠ cup := fun h ↦
  cupL_a_b_ne_cup_a_b (congrFun (congrFun h .a) .b)

/-- The binary operations $\Cap_L$ and $\Cap$ do not coincide on `SixElemOMLQW`. -/
theorem capL_ne_cap : (capL : SixElemOMLQW → SixElemOMLQW → SixElemOMLQW) ≠ cap := fun h ↦
  capL_a_b_ne_cap_a_b (congrFun (congrFun h .a) .b)

/-! ### Non-Distributivity of the OML-Center Lattice -/

/-- In `SixElemOMLQW`, $a \Cup_L (b \Cap_L c) = a$. -/
theorem cupL_a_capL_b_c : cupL SixElemOMLQW.a (capL .b .c) = .a := by
  rw [capL_eq_capLTable, cupL_eq_cupLTable]; rfl

/-- In `SixElemOMLQW`, $(a \Cup_L b) \Cap_L (a \Cup_L c) = 1$. -/
theorem capL_cupL_a_b_cupL_a_c : capL (cupL SixElemOMLQW.a .b) (cupL .a .c) = 1 := by
  rw [cupL_eq_cupLTable, cupL_eq_cupLTable, capL_eq_capLTable]; rfl

/-- Failure of $\Cup_L$-over-$\Cap_L$ distributivity on `SixElemOMLQW`:
$a \Cup_L (b \Cap_L c) \neq (a \Cup_L b) \Cap_L (a \Cup_L c)$. -/
theorem cupL_a_capL_b_c_ne :
    cupL SixElemOMLQW.a (capL .b .c) ≠ capL (cupL .a .b) (cupL .a .c) := by
  rw [cupL_a_capL_b_c, capL_cupL_a_b_cupL_a_c]; decide

end SixElemOMLQW

/-- The OML-center lattice `OMLCenter SixElemOMLQW` is not distributive: there exist
$x, y, z \in \mathcal{O}(\mathrm{SixElemOMLQW})$ with
$x \sqcup (y \sqcap z) \neq (x \sqcup y) \sqcap (x \sqcup z)$. -/
theorem exists_omlCenter_sup_inf_ne :
    ∃ x y z : OMLCenter SixElemOMLQW, x ⊔ (y ⊓ z) ≠ (x ⊔ y) ⊓ (x ⊔ z) := by
  have ha : SixElemOMLQW.a ∈ omlCenterSet SixElemOMLQW := by
    rw [SixElemOMLQW.omlCenterSet_eq_univ]; trivial
  have hb : SixElemOMLQW.b ∈ omlCenterSet SixElemOMLQW := by
    rw [SixElemOMLQW.omlCenterSet_eq_univ]; trivial
  have hc : SixElemOMLQW.c ∈ omlCenterSet SixElemOMLQW := by
    rw [SixElemOMLQW.omlCenterSet_eq_univ]; trivial
  refine ⟨⟨.a, ha⟩, ⟨.b, hb⟩, ⟨.c, hc⟩, fun h ↦ SixElemOMLQW.cupL_a_capL_b_c_ne ?_⟩
  simpa only [OMLCenter.val_sup, OMLCenter.val_inf] using congrArg OMLCenter.val h

/-- No `DistribLattice` structure extends `OMLCenter.instLattice` on `OMLCenter SixElemOMLQW`. -/
theorem not_exists_distribLattice_omlCenter :
    ¬ ∃ D : DistribLattice (OMLCenter SixElemOMLQW), D.toLattice = OMLCenter.instLattice := by
  rintro ⟨D, hD⟩
  obtain ⟨x, y, z, hne⟩ := exists_omlCenter_sup_inf_ne
  have hdist := @sup_inf_left (OMLCenter SixElemOMLQW) D x y z
  rw [congrArg (fun L ↦ L.toSemilatticeSup.toMax) hD,
    congrArg (fun L ↦ L.toSemilatticeInf.toMin) hD] at hdist
  exact hne hdist

/-! ### Counterexamples to $x \odot (y \Cap z) = (x \odot y) \Cap (x \Cup z)$ -/

/-- In any nontrivial quantum-Wajsberg algebra $X$, taking $x = 1$, $y = 1$, $z = 0 \in
\mathcal{Z}(X)$ yields $1 \odot (1 \Cap 0) = 0 \neq 1 = (1 \odot 1) \Cap (1 \Cup 0)$. -/
theorem odot_one_cap_one_zero_ne_cap_odot_cup {X : Type*} [QuantumWajsbergAlgebra X]
    [Nontrivial X] :
    odot (1 : X) (cap 1 0) ≠ cap (odot (1 : X) 1) (cup 1 0) := by
  rw [one_cap, odot_zero, one_odot, one_cup, one_cap]; exact zero_ne_one

/-- On any nontrivial quantum-Wajsberg algebra $X$, the literal printed identity
$\forall x, y, z \in \mathcal{Z}(X),\; x \odot (y \Cap z) = (x \odot y) \Cap (x \Cup z)$ fails. -/
theorem not_forall_odot_cap_eq_cap_odot_cup (X : Type*) [QuantumWajsbergAlgebra X]
    [Nontrivial X] :
    ¬ ∀ x ∈ centerSet X, ∀ y ∈ centerSet X, ∀ z ∈ centerSet X,
      odot x (cap y z) = cap (odot x y) (cup x z) := fun h ↦
  odot_one_cap_one_zero_ne_cap_odot_cup
    (h 1 one_mem_centerSet 1 one_mem_centerSet 0 zero_mem_centerSet)

/-- Existential witness in $\mathcal{Z}(X)$ refuting $x \odot (y \Cap z) = (x \odot y) \Cap
(x \Cup z)$ on any nontrivial quantum-Wajsberg algebra $X$. -/
theorem exists_mem_centerSet_odot_cap_ne_cap_odot_cup (X : Type*) [QuantumWajsbergAlgebra X]
    [Nontrivial X] :
    ∃ x ∈ centerSet X, ∃ y ∈ centerSet X, ∃ z ∈ centerSet X,
      odot x (cap y z) ≠ cap (odot x y) (cup x z) :=
  ⟨1, one_mem_centerSet, 1, one_mem_centerSet, 0, zero_mem_centerSet,
    odot_one_cap_one_zero_ne_cap_odot_cup⟩

/-- Concrete existential witness in `centerSet SixElemOMLQW` refuting
$x \odot (y \Cap z) = (x \odot y) \Cap (x \Cup z)$. -/
theorem exists_mem_centerSet_sixElemOMLQW_odot_cap_ne :
    ∃ x ∈ centerSet SixElemOMLQW, ∃ y ∈ centerSet SixElemOMLQW,
      ∃ z ∈ centerSet SixElemOMLQW, odot x (cap y z) ≠ cap (odot x y) (cup x z) :=
  exists_mem_centerSet_odot_cap_ne_cap_odot_cup SixElemOMLQW

/-- Concrete existential witness in `centerSet Bool` refuting
$x \odot (y \Cap z) = (x \odot y) \Cap (x \Cup z)$. -/
theorem exists_mem_centerSet_bool_odot_cap_ne :
    ∃ x ∈ centerSet Bool, ∃ y ∈ centerSet Bool, ∃ z ∈ centerSet Bool,
      odot x (cap y z) ≠ cap (odot x y) (cup x z) :=
  exists_mem_centerSet_odot_cap_ne_cap_odot_cup Bool

/-! ### A Non-Wajsberg Quasi-Linear Quantum-Wajsberg Algebra -/

/-- A 4-element quantum-Wajsberg algebra $\{0, a, b, 1\}$ that is quasi-linear yet not
join-commutative ($\mathcal{Z}(X) = \{0, 1\} \neq X$), witnessing that quasi-linear
quantum-Wajsberg algebras strictly generalize linearly ordered Wajsberg algebras. -/
inductive QuasiLinearFour : Type | zero | a | b | one deriving DecidableEq, Repr

namespace QuasiLinearFour

/-- Finite enumeration of `QuasiLinearFour`. -/
instance instFintype : Fintype QuasiLinearFour where
  elems := {.zero, .a, .b, .one}
  complete x := by cases x <;> simp

/-- `QuasiLinearFour` is nontrivial ($0 \neq 1$). -/
instance instNontrivial : Nontrivial QuasiLinearFour := ⟨⟨.zero, .one, by decide⟩⟩

/-- Default element `zero` of `QuasiLinearFour`. -/
instance instInhabited : Inhabited QuasiLinearFour := ⟨.zero⟩

/-- Bottom constant `0` of `QuasiLinearFour`. -/
instance instZero : Zero QuasiLinearFour := ⟨.zero⟩

/-- Top constant `1` of `QuasiLinearFour`. -/
instance instOne : One QuasiLinearFour := ⟨.one⟩

/-- Implication table on `QuasiLinearFour`: $a \to 0 = a$, $b \to 0 = b$, $1 \to y = y$, and $1$
on all other pairs (in particular $a \to b = b \to a = 1$). -/
def impTable : QuasiLinearFour → QuasiLinearFour → QuasiLinearFour
  | .zero, _ | _, .one => .one
  | .one, y => y
  | .a, .zero => .a | .b, .zero => .b
  | _, _ => .one

/-- BE preorder $x \le y \iff x \to y = 1$ on `QuasiLinearFour`. -/
instance instLE : LE QuasiLinearFour := ⟨fun x y ↦ impTable x y = .one⟩

/-- Decidability of `≤` on `QuasiLinearFour`. -/
instance instDecidableLE (x y : QuasiLinearFour) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (impTable x y = .one))

/-- BE algebra structure on `QuasiLinearFour`. -/
instance instBEAlgebra : BEAlgebra QuasiLinearFour where
  imp := impTable
  imp_self x := by cases x <;> rfl
  imp_one x := by cases x <;> rfl
  one_imp x := by cases x <;> rfl
  imp_left_comm x y z := by cases x <;> cases y <;> cases z <;> rfl
  le_iff_imp_eq_one _ _ := Iff.rfl

/-- Bounded BE algebra structure on `QuasiLinearFour`. -/
instance instBoundedBEAlgebra : BoundedBEAlgebra QuasiLinearFour where
  zero_le x := by cases x <;> rfl

/-- Evaluation of `imp` on `QuasiLinearFour` via `impTable`. -/
@[simp, grind =] theorem imp_eq (x y : QuasiLinearFour) : imp x y = impTable x y := by rfl

/-- Involutive BE algebra structure on `QuasiLinearFour`. -/
instance instInvolutiveBEAlgebra : InvolutiveBEAlgebra QuasiLinearFour where
  bCompl_bCompl x := by rw [bCompl_def, bCompl_def, imp_eq, imp_eq]; cases x <;> rfl

/-- Derived meet table $\Cap$ on `QuasiLinearFour`. -/
def capTable : QuasiLinearFour → QuasiLinearFour → QuasiLinearFour
  | .zero, _ | _, .zero => .zero
  | .one, y => y | x, .one => x
  | _, y => y

private lemma cap_eq_capTable_aux (x y : QuasiLinearFour) : cap x y = capTable x y := by
  rw [cap_def, bCompl_def, bCompl_def, bCompl_def, imp_eq, imp_eq, imp_eq, imp_eq, imp_eq]
  cases x <;> cases y <;> rfl

/-- Quantum-Wajsberg algebra structure on `QuasiLinearFour`. -/
instance instQuantumWajsbergAlgebra : QuantumWajsbergAlgebra QuasiLinearFour where
  imp_cap_cap x y z := by
    simp only [cap_eq_capTable_aux, imp_eq]; cases x <;> cases y <;> cases z <;> rfl

/-- Agreement of `cap` on `QuasiLinearFour` with `capTable`. -/
@[simp, grind =] theorem cap_eq_capTable (x y : QuasiLinearFour) : cap x y = capTable x y :=
  cap_eq_capTable_aux x y

/-- `QuasiLinearFour` satisfies `IsQuasiLinear`: whenever $x \nleq_Q y$, one has $y < x$. -/
theorem isQuasiLinear : IsQuasiLinear QuasiLinearFour := by
  rw [isQuasiLinear_iff]; intro x y
  rw [leQ_iff, cap_eq_capTable, le_iff_imp_eq_one, imp_eq]
  cases x <;> cases y <;> decide

/-- Explicit non-commutativity $a \Cap b = b \neq a = b \Cap a$ in `QuasiLinearFour`. -/
theorem cap_a_b_ne_cap_b_a : cap QuasiLinearFour.a .b ≠ cap .b .a := by
  rw [cap_eq_capTable, cap_eq_capTable]; decide

/-- `QuasiLinearFour` is not join-commutative (`¬ BEAlgebra.IsSupComm`), hence is not a Wajsberg
algebra. -/
theorem not_isSupComm : ¬ BEAlgebra.IsSupComm QuasiLinearFour := by
  rw [isSupComm_iff_cap_comm]; intro h; exact cap_a_b_ne_cap_b_a (h .a .b)

/-- The Wajsberg-center of `QuasiLinearFour` is proper (`wajsbergCenter QuasiLinearFour ≠ ⊤`). -/
theorem wajsbergCenter_ne_top : wajsbergCenter QuasiLinearFour ≠ ⊤ := fun h ↦
  not_isSupComm (isSupComm_iff_wajsbergCenter_eq_top.mpr h)

end QuasiLinearFour

/-! ### The 3-Element Łukasiewicz Chain and Direct Products of Quantum-Wajsberg Algebras -/

/-- Carrier of the 3-valued Łukasiewicz quantum-Wajsberg algebra $\{0, m, 1\}$ with $m^* = m$,
whose Wajsberg-center is the entire algebra and whose OML-center is $\{0, 1\}$. -/
inductive LukThreeChain : Type | zero | mid | one deriving DecidableEq, Repr

namespace LukThreeChain

/-- Finite enumeration of `LukThreeChain`. -/
instance instFintype : Fintype LukThreeChain where
  elems := {.zero, .mid, .one}
  complete x := by cases x <;> simp

/-- `LukThreeChain` is nontrivial ($0 \neq 1$). -/
instance instNontrivial : Nontrivial LukThreeChain := ⟨⟨.zero, .one, by decide⟩⟩

/-- Default element `zero` of `LukThreeChain`. -/
instance instInhabited : Inhabited LukThreeChain := ⟨.zero⟩

/-- Bottom constant `0` of `LukThreeChain`. -/
instance instZero : Zero LukThreeChain := ⟨.zero⟩

/-- Top constant `1` of `LukThreeChain`. -/
instance instOne : One LukThreeChain := ⟨.one⟩

/-- Łukasiewicz 3-valued implication table: $m \to 0 = m$, $1 \to y = y$, and $1$ otherwise. -/
def impTable : LukThreeChain → LukThreeChain → LukThreeChain
  | .zero, _ | _, .one => .one
  | .one, y => y
  | .mid, .zero => .mid | .mid, .mid => .one

/-- BE order $x \le y \iff x \to y = 1$ on `LukThreeChain`. -/
instance instLE : LE LukThreeChain := ⟨fun x y ↦ impTable x y = .one⟩

/-- Decidability of `≤` on `LukThreeChain`. -/
instance instDecidableLE (x y : LukThreeChain) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (impTable x y = .one))

/-- BE algebra structure on `LukThreeChain`. -/
instance instBEAlgebra : BEAlgebra LukThreeChain where
  imp := impTable
  imp_self x := by cases x <;> rfl
  imp_one x := by cases x <;> rfl
  one_imp x := by cases x <;> rfl
  imp_left_comm x y z := by cases x <;> cases y <;> cases z <;> rfl
  le_iff_imp_eq_one _ _ := Iff.rfl

/-- Bounded BE algebra structure on `LukThreeChain`. -/
instance instBoundedBEAlgebra : BoundedBEAlgebra LukThreeChain where
  zero_le x := by cases x <;> rfl

/-- Evaluation of `imp` on `LukThreeChain` via `impTable`. -/
@[simp, grind =] theorem imp_eq (x y : LukThreeChain) : imp x y = impTable x y := by rfl

/-- Involutive BE algebra structure on `LukThreeChain`. -/
instance instInvolutiveBEAlgebra : InvolutiveBEAlgebra LukThreeChain where
  bCompl_bCompl x := by rw [bCompl_def, bCompl_def, imp_eq, imp_eq]; cases x <;> rfl

/-- Derived meet table $\Cap$ (standard chain minimum) on `LukThreeChain`. -/
def capTable : LukThreeChain → LukThreeChain → LukThreeChain
  | .zero, _ | _, .zero => .zero
  | .one, y => y | x, .one => x
  | .mid, .mid => .mid

private lemma cap_eq_capTable_aux (x y : LukThreeChain) : cap x y = capTable x y := by
  rw [cap_def, bCompl_def, bCompl_def, bCompl_def, imp_eq, imp_eq, imp_eq, imp_eq, imp_eq]
  cases x <;> cases y <;> rfl

/-- Quantum-Wajsberg algebra structure on `LukThreeChain`. -/
instance instQuantumWajsbergAlgebra : QuantumWajsbergAlgebra LukThreeChain where
  imp_cap_cap x y z := by
    simp only [cap_eq_capTable_aux, imp_eq]; cases x <;> cases y <;> cases z <;> rfl

/-- Agreement of `cap` on `LukThreeChain` with `capTable`. -/
@[simp, grind =] theorem cap_eq_capTable (x y : LukThreeChain) : cap x y = capTable x y :=
  cap_eq_capTable_aux x y

/-- `LukThreeChain` is quasi-linear. -/
theorem isQuasiLinear : IsQuasiLinear LukThreeChain := by
  rw [isQuasiLinear_iff]; intro x y
  rw [leQ_iff, cap_eq_capTable, le_iff_imp_eq_one, imp_eq]
  cases x <;> cases y <;> decide

/-- `LukThreeChain` is join-commutative (`BEAlgebra.IsSupComm`). -/
theorem isSupComm : BEAlgebra.IsSupComm LukThreeChain := by
  rw [isSupComm_iff_cap_comm]; intro x y; simp only [cap_eq_capTable]; cases x <;> cases y <;> rfl

/-- Every element of `LukThreeChain` lies in `centerSet LukThreeChain`. -/
theorem centerSet_eq_univ : centerSet LukThreeChain = Set.univ :=
  isSupComm_iff_centerSet_eq_univ.mp isSupComm

/-- The Wajsberg-center of `LukThreeChain` is the full algebra $\top$. -/
theorem wajsbergCenter_eq_top : wajsbergCenter LukThreeChain = ⊤ :=
  isSupComm_iff_wajsbergCenter_eq_top.mp isSupComm

/-- The midpoint `mid` does not belong to `omlCenterSet LukThreeChain` since
$m^* \to m = m \to m = 1 \neq m$. -/
theorem mid_not_mem_omlCenterSet : LukThreeChain.mid ∉ omlCenterSet LukThreeChain := by
  rw [mem_omlCenterSet_iff, bCompl_def, imp_eq, imp_eq]; decide

/-- The OML-center subalgebra of `LukThreeChain` is the trivial subalgebra $\bot = \{0, 1\}$. -/
theorem omlCenterSubalgebra_eq_bot : omlCenterSubalgebra LukThreeChain = ⊥ := by
  rw [QWSubalgebra.eq_bot_iff]; intro x hx
  cases x with
  | zero => exact Or.inl rfl
  | mid => exact absurd (mem_omlCenterSubalgebra_iff.mp hx) mid_not_mem_omlCenterSet
  | one => exact Or.inr rfl

/-- Non-Booleanity witness in `LukThreeChain`: $m \Cap m^* = m$. -/
theorem cap_mid_bCompl_mid : cap LukThreeChain.mid (bCompl .mid) = .mid := by
  rw [bCompl_def, imp_eq, cap_eq_capTable]; rfl

/-- `LukThreeChain` fails the Boolean/ortholattice law $x \Cap x^* = 0$ at $x = m$. -/
theorem cap_mid_bCompl_mid_ne_zero : cap LukThreeChain.mid (bCompl .mid) ≠ 0 := by
  rw [cap_mid_bCompl_mid]; decide

end LukThreeChain

/-- Project-local direct product of two types, used to equip Cartesian products of
quantum-Wajsberg algebras with componentwise operations without orphan instances on `Prod`. -/
@[ext]
structure QWProd (X Y : Type*) where
  /-- First coordinate of the product element. -/
  fst : X
  /-- Second coordinate of the product element. -/
  snd : Y
  deriving DecidableEq, Repr

namespace QWProd

/-- Default element of `QWProd X Y` from inhabited factors. -/
instance instInhabited {X Y : Type*} [Inhabited X] [Inhabited Y] : Inhabited (QWProd X Y) :=
  ⟨⟨default, default⟩⟩

/-- `QWProd X Y` is nontrivial whenever `X` is nontrivial and `Y` is inhabited. -/
instance instNontrivial {X Y : Type*} [Nontrivial X] [Inhabited Y] : Nontrivial (QWProd X Y) := by
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
  exact ⟨⟨⟨x₁, default⟩, ⟨x₂, default⟩, fun h ↦ hne (congrArg fst h)⟩⟩

section AlgebraicStructure

variable {X Y : Type*} [QuantumWajsbergAlgebra X] [QuantumWajsbergAlgebra Y]

/-- Componentwise bottom element `(0, 0)` of `QWProd X Y`. -/
instance instZero : Zero (QWProd X Y) := ⟨⟨0, 0⟩⟩

/-- Componentwise top element `(1, 1)` of `QWProd X Y`. -/
instance instOne : One (QWProd X Y) := ⟨⟨1, 1⟩⟩

/-- Componentwise BE preorder on `QWProd X Y`. -/
instance instLE : LE (QWProd X Y) := ⟨fun p q ↦ p.fst ≤ q.fst ∧ p.snd ≤ q.snd⟩

/-- First coordinate of `0` in `QWProd X Y`. -/
@[simp, grind =] theorem fst_zero : (0 : QWProd X Y).fst = 0 := by rfl

/-- Second coordinate of `0` in `QWProd X Y`. -/
@[simp, grind =] theorem snd_zero : (0 : QWProd X Y).snd = 0 := by rfl

/-- First coordinate of `1` in `QWProd X Y`. -/
@[simp, grind =] theorem fst_one : (1 : QWProd X Y).fst = 1 := by rfl

/-- Second coordinate of `1` in `QWProd X Y`. -/
@[simp, grind =] theorem snd_one : (1 : QWProd X Y).snd = 1 := by rfl

/-- Characterization of the componentwise BE order on `QWProd X Y`. -/
@[simp, grind =] theorem le_iff {p q : QWProd X Y} : p ≤ q ↔ p.fst ≤ q.fst ∧ p.snd ≤ q.snd :=
  Iff.rfl

/-- Componentwise `BEAlgebra` structure on `QWProd X Y`. -/
instance instBEAlgebra : BEAlgebra (QWProd X Y) where
  imp p q := ⟨imp p.fst q.fst, imp p.snd q.snd⟩
  imp_self p := QWProd.ext (BEAlgebra.imp_self p.fst) (BEAlgebra.imp_self p.snd)
  imp_one p := QWProd.ext (imp_one p.fst) (imp_one p.snd)
  one_imp p := QWProd.ext (one_imp p.fst) (one_imp p.snd)
  imp_left_comm p q r :=
    QWProd.ext (imp_left_comm p.fst q.fst r.fst) (imp_left_comm p.snd q.snd r.snd)
  le_iff_imp_eq_one p q := by
    rw [le_iff, QWProd.ext_iff, le_iff_imp_eq_one, le_iff_imp_eq_one]; rfl

/-- Componentwise `BoundedBEAlgebra` structure on `QWProd X Y`. -/
instance instBoundedBEAlgebra : BoundedBEAlgebra (QWProd X Y) where
  zero_le p := ⟨zero_le p.fst, zero_le p.snd⟩

private lemma fst_imp_aux (p q : QWProd X Y) : (imp p q).fst = imp p.fst q.fst := by rfl
private lemma snd_imp_aux (p q : QWProd X Y) : (imp p q).snd = imp p.snd q.snd := by rfl

private lemma fst_bCompl_aux (p : QWProd X Y) : (bCompl p).fst = bCompl p.fst := by
  rw [bCompl_def, bCompl_def, fst_imp_aux, fst_zero]

private lemma snd_bCompl_aux (p : QWProd X Y) : (bCompl p).snd = bCompl p.snd := by
  rw [bCompl_def, bCompl_def, snd_imp_aux, snd_zero]

/-- Componentwise `InvolutiveBEAlgebra` structure on `QWProd X Y`. -/
instance instInvolutiveBEAlgebra : InvolutiveBEAlgebra (QWProd X Y) where
  bCompl_bCompl p :=
    QWProd.ext (by rw [fst_bCompl_aux, fst_bCompl_aux, bCompl_bCompl])
      (by rw [snd_bCompl_aux, snd_bCompl_aux, bCompl_bCompl])

private lemma fst_cap_aux (p q : QWProd X Y) : (cap p q).fst = cap p.fst q.fst := by
  rw [cap_def, cap_def, fst_bCompl_aux, fst_imp_aux, fst_imp_aux, fst_bCompl_aux, fst_bCompl_aux]

private lemma snd_cap_aux (p q : QWProd X Y) : (cap p q).snd = cap p.snd q.snd := by
  rw [cap_def, cap_def, snd_bCompl_aux, snd_imp_aux, snd_imp_aux, snd_bCompl_aux, snd_bCompl_aux]

/-- Componentwise `QuantumWajsbergAlgebra` structure on `QWProd X Y`. -/
instance instQuantumWajsbergAlgebra : QuantumWajsbergAlgebra (QWProd X Y) where
  imp_cap_cap p q r :=
    QWProd.ext (by simp only [fst_imp_aux, fst_cap_aux, imp_cap_cap])
      (by simp only [snd_imp_aux, snd_cap_aux, imp_cap_cap])

/-- First coordinate of `imp p q` in `QWProd X Y`. -/
@[simp, grind =] theorem fst_imp (p q : QWProd X Y) : (imp p q).fst = imp p.fst q.fst := by rfl

/-- Second coordinate of `imp p q` in `QWProd X Y`. -/
@[simp, grind =] theorem snd_imp (p q : QWProd X Y) : (imp p q).snd = imp p.snd q.snd := by rfl

/-- First coordinate of `bCompl p` in `QWProd X Y`. -/
@[simp, grind =] theorem fst_bCompl (p : QWProd X Y) : (bCompl p).fst = bCompl p.fst :=
  fst_bCompl_aux p

/-- Second coordinate of `bCompl p` in `QWProd X Y`. -/
@[simp, grind =] theorem snd_bCompl (p : QWProd X Y) : (bCompl p).snd = bCompl p.snd :=
  snd_bCompl_aux p

/-- First coordinate of `cap p q` in `QWProd X Y`. -/
@[simp, grind =] theorem fst_cap (p q : QWProd X Y) : (cap p q).fst = cap p.fst q.fst :=
  fst_cap_aux p q

/-- Second coordinate of `cap p q` in `QWProd X Y`. -/
@[simp, grind =] theorem snd_cap (p q : QWProd X Y) : (cap p q).snd = cap p.snd q.snd :=
  snd_cap_aux p q

end AlgebraicStructure

end QWProd

/-- Two elements of `QWProd X Y` commute if and only if both coordinates commute. -/
theorem commutes_qwProd_iff {X Y : Type*} [QuantumWajsbergAlgebra X] [QuantumWajsbergAlgebra Y]
    {p q : QWProd X Y} :
    Commutes p q ↔ Commutes p.fst q.fst ∧ Commutes p.snd q.snd := by
  rw [commutes_iff, commutes_iff, commutes_iff, QWProd.ext_iff,
    QWProd.fst_cap, QWProd.fst_cap, QWProd.snd_cap, QWProd.snd_cap]

/-- Componentwise characterization of the commutative center:
`(x, y) ∈ centerSet (QWProd X Y) ↔ x ∈ centerSet X ∧ y ∈ centerSet Y`. -/
theorem mem_centerSet_qwProd_iff {X Y : Type*} [QuantumWajsbergAlgebra X]
    [QuantumWajsbergAlgebra Y] {p : QWProd X Y} :
    p ∈ centerSet (QWProd X Y) ↔ p.fst ∈ centerSet X ∧ p.snd ∈ centerSet Y := by
  simp only [mem_centerSet_iff]
  refine ⟨fun hp ↦ ⟨fun x ↦ (commutes_qwProd_iff.mp (hp ⟨x, 0⟩)).1,
    fun y ↦ (commutes_qwProd_iff.mp (hp ⟨0, y⟩)).2⟩,
    fun ⟨hx, hy⟩ q ↦ commutes_qwProd_iff.mpr ⟨hx q.fst, hy q.snd⟩⟩

/-- Componentwise characterization of the OML-center:
`(x, y) ∈ omlCenterSet (QWProd X Y) ↔ x ∈ omlCenterSet X ∧ y ∈ omlCenterSet Y`. -/
theorem mem_omlCenterSet_qwProd_iff {X Y : Type*} [QuantumWajsbergAlgebra X]
    [QuantumWajsbergAlgebra Y] {p : QWProd X Y} :
    p ∈ omlCenterSet (QWProd X Y) ↔ p.fst ∈ omlCenterSet X ∧ p.snd ∈ omlCenterSet Y := by
  rw [mem_omlCenterSet_iff, mem_omlCenterSet_iff, mem_omlCenterSet_iff, QWProd.ext_iff,
    QWProd.fst_imp, QWProd.fst_bCompl, QWProd.snd_imp, QWProd.snd_bCompl]

/-- On `QWProd LukThreeChain SixElemOMLQW`, the Wajsberg-center strictly contains $\bot$
(witnessed by `(mid, 0)`). -/
theorem bot_lt_wajsbergCenter_lukThreeChain_sixElemOMLQW :
    ⊥ < wajsbergCenter (QWProd LukThreeChain SixElemOMLQW) := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hmem : (⟨.mid, .zero⟩ : QWProd LukThreeChain SixElemOMLQW) ∈
      wajsbergCenter (QWProd LukThreeChain SixElemOMLQW) := by
    rw [mem_wajsbergCenter_iff, mem_centerSet_qwProd_iff, LukThreeChain.centerSet_eq_univ]
    exact ⟨trivial, zero_mem_centerSet⟩
  rw [← h, QWSubalgebra.mem_bot] at hmem
  rcases hmem with h0 | h1
  · have hf := congrArg QWProd.fst h0; rw [QWProd.fst_zero] at hf; cases hf
  · have hf := congrArg QWProd.fst h1; rw [QWProd.fst_one] at hf; cases hf

/-- On `QWProd LukThreeChain SixElemOMLQW`, the Wajsberg-center is strictly smaller than $\top$
(witnessed by `(0, a)`). -/
theorem wajsbergCenter_lukThreeChain_sixElemOMLQW_lt_top :
    wajsbergCenter (QWProd LukThreeChain SixElemOMLQW) < ⊤ := by
  refine lt_of_le_of_ne le_top fun h ↦ SixElemOMLQW.a_not_mem_centerSet ?_
  have hmem : (⟨.zero, .a⟩ : QWProd LukThreeChain SixElemOMLQW) ∈
      wajsbergCenter (QWProd LukThreeChain SixElemOMLQW) := by
    rw [h]; exact QWSubalgebra.mem_top _
  exact (mem_centerSet_qwProd_iff.mp (mem_wajsbergCenter_iff.mp hmem)).2

/-- On `QWProd LukThreeChain SixElemOMLQW`, the OML-center subalgebra strictly contains $\bot$
(witnessed by `(0, a)`). -/
theorem bot_lt_omlCenterSubalgebra_lukThreeChain_sixElemOMLQW :
    ⊥ < omlCenterSubalgebra (QWProd LukThreeChain SixElemOMLQW) := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  have hmem : (⟨.zero, .a⟩ : QWProd LukThreeChain SixElemOMLQW) ∈
      omlCenterSubalgebra (QWProd LukThreeChain SixElemOMLQW) := by
    rw [mem_omlCenterSubalgebra_iff, mem_omlCenterSet_qwProd_iff,
      SixElemOMLQW.omlCenterSet_eq_univ]
    exact ⟨zero_mem_omlCenterSet, trivial⟩
  rw [← h, QWSubalgebra.mem_bot] at hmem
  rcases hmem with h0 | h1
  · have hs := congrArg QWProd.snd h0; rw [QWProd.snd_zero] at hs; cases hs
  · have hs := congrArg QWProd.snd h1; rw [QWProd.snd_one] at hs; cases hs

/-- On `QWProd LukThreeChain SixElemOMLQW`, the OML-center subalgebra is strictly smaller than
$\top$ (witnessed by `(mid, 0)`). -/
theorem omlCenterSubalgebra_lukThreeChain_sixElemOMLQW_lt_top :
    omlCenterSubalgebra (QWProd LukThreeChain SixElemOMLQW) < ⊤ := by
  refine lt_of_le_of_ne le_top fun h ↦ LukThreeChain.mid_not_mem_omlCenterSet ?_
  have hmem : (⟨.mid, .zero⟩ : QWProd LukThreeChain SixElemOMLQW) ∈
      omlCenterSubalgebra (QWProd LukThreeChain SixElemOMLQW) := by
    rw [h]; exact QWSubalgebra.mem_top _
  exact (mem_omlCenterSet_qwProd_iff.mp (mem_omlCenterSubalgebra_iff.mp hmem)).1

/-- On `QWProd LukThreeChain SixElemOMLQW`, the Wajsberg-center and the OML-center subalgebra are
distinct proper nontrivial subalgebras. -/
theorem wajsbergCenter_ne_omlCenterSubalgebra_lukThreeChain_sixElemOMLQW :
    wajsbergCenter (QWProd LukThreeChain SixElemOMLQW) ≠
      omlCenterSubalgebra (QWProd LukThreeChain SixElemOMLQW) := by
  intro h
  have hmem : (⟨.mid, .zero⟩ : QWProd LukThreeChain SixElemOMLQW) ∈
      wajsbergCenter (QWProd LukThreeChain SixElemOMLQW) := by
    rw [mem_wajsbergCenter_iff, mem_centerSet_qwProd_iff, LukThreeChain.centerSet_eq_univ]
    exact ⟨trivial, zero_mem_centerSet⟩
  rw [h, mem_omlCenterSubalgebra_iff, mem_omlCenterSet_qwProd_iff] at hmem
  exact LukThreeChain.mid_not_mem_omlCenterSet hmem.1

end Papers.arxiv_2311_02483

end
