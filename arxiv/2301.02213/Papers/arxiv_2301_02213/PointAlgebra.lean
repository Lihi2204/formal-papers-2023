module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Jipsen, Jaš Šemrl, "Representable and
   diagonally representable weakening relation algebras", arXiv:2301.02213 (v1),
   https://arxiv.org/abs/2301.02213. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02213.SmallAlgebras
public import Papers.arxiv_2301_02213.Sugihara

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# $\mathbf{wk}(\mathbf{2})$, the Point Algebra $\mathbf{P}$, and Subalgebras $\mathbf{S}_4$,
$\mathbf{W}_{6,1}$

Formalization of Section 6 (`main.tex:725-781`, Figure 1) of Peter Jipsen and Jaš Šemrl,
*Representable and diagonally representable weakening relation algebras* (`arXiv:2301.02213v1`),
covering the 6-element full weakening relation algebra $\mathbf{wk}(\mathbf{2})$, the 8-element
point algebra $\mathbf{P}$, and its subalgebras $\mathbf{S}_4$ and $\mathbf{W}_{6,1}$ (together
with the proof that $\mathbf{P}$, $\mathbf{S}_4$, and $\mathbf{W}_{6,1}$ have no finite
representations).

## Main declarations

- `wk2Zero`, `wk2A`, `wk2TildeA`, `algWk2EquivWeakeningRelBool`, `weakeningRel_bool_card`,
  `algWk2ToWeakeningRelBool`, `algWk2_isRepresentable`, `algWk2_not_isRepresentableDiagonal`:
  the 6-element full weakening relation algebra $\mathbf{wk}(\mathbf{2})$ (`main.tex:725`).
- `PointAlg`, `PointAlg.card`, `PointAlg.isRepresentableDiagonal`,
  `PointAlg.no_finite_representation`: the 8-element point algebra $\mathbf{P}$
  (`main.tex:743-748`, Figure 1).
- `SubS4`, `subS4_card`, `subS4_isRepresentable`, `subS4_not_isRepresentableDiagonal`,
  `algS4_no_finite_representation`, `W61`, `w61_card`, `w61_isRepresentableDiagonal`,
  `w61_no_finite_representation`: the weakening subalgebras $\mathbf{S}_4$ and $\mathbf{W}_{6,1}$
  (`main.tex:745-750`, Figure 1).

## Source correspondence

From `main.tex` (`arXiv:2301.02213v1`), Section 6:
- Full weakening relation algebra $\mathbf{wk}(\mathbf{2})$ (`main.tex:725`): `wk2Zero`,
  `algWk2EquivWeakeningRelBool`, `weakeningRel_bool_card`, `algWk2_isRepresentable`.
- Point algebra $\mathbf{P}$ and subalgebras $\mathbf{S}_4$, $\mathbf{W}_{6,1}$ (`main.tex:743-781`,
  Figure 1): `PointAlg`, `SubS4`, `W61`, `PointAlg.no_finite_representation`,
  `algS4_no_finite_representation`, `w61_no_finite_representation`.

## Formalization notes

None.

## Standard axioms

All proofs in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2301_02213

open CyclicInvolutiveUnitalDLatticeMagma

/-! ### The Full Weakening Relation Algebra $\mathbf{wk}(\mathbf{2})$ (`main.tex:725`) -/

section FullWk2

/-- The dual identity element $0 = \{(\mathrm{false}, \mathrm{true})\}$ in
`WeakeningRel Bool` (`main.tex:725`). -/
def wk2Zero : WeakeningRel Bool where
  carrier := {(false, true)}
  isWeakening :=
    (isWeakeningRelation_def _).mpr fun x' x y y' hx hxy hy ↦ by
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩
      cases x' <;> cases y' <;>
        first | rfl | exact absurd hx (by decide) | exact absurd hy (by decide)

/-- Membership characterization for `wk2Zero`. -/
@[simp, grind =]
theorem mem_wk2Zero (p : Bool × Bool) : p ∈ wk2Zero ↔ p = (false, true) := Iff.rfl

/-- The idempotent atom $a = \{(\mathrm{false}, \mathrm{false}), (\mathrm{false}, \mathrm{true})\}$
in `WeakeningRel Bool` (`main.tex:725`). -/
def wk2A : WeakeningRel Bool where
  carrier := {p : Bool × Bool | p.1 = false}
  isWeakening :=
    (isWeakeningRelation_def _).mpr fun x' x _ _ hx hxy _ ↦ by
      cases x' <;> cases x <;> first | rfl | exact hxy | exact absurd hx (by decide)

/-- Membership characterization for `wk2A`. -/
@[simp, grind =]
theorem mem_wk2A (p : Bool × Bool) : p ∈ wk2A ↔ p.1 = false := Iff.rfl

/-- The idempotent element
${\sim}a = \{(\mathrm{false}, \mathrm{true}), (\mathrm{true}, \mathrm{true})\}$
in `WeakeningRel Bool` (`main.tex:725`). -/
def wk2TildeA : WeakeningRel Bool where
  carrier := {p : Bool × Bool | p.2 = true}
  isWeakening :=
    (isWeakeningRelation_def _).mpr fun _ _ y y' _ hxy hy ↦ by
      cases y <;> cases y' <;> first | rfl | exact hxy | exact absurd hy (by decide)

/-- Membership characterization for `wk2TildeA`. -/
@[simp, grind =]
theorem mem_wk2TildeA (p : Bool × Bool) : p ∈ wk2TildeA ↔ p.2 = true := Iff.rfl

private def algWk2ToWkRelBoolFun : AlgWk2 → WeakeningRel Bool
  | .bot => ⊥
  | .zero => wk2Zero
  | .a => wk2A
  | .tildeA => wk2TildeA
  | .one => 1
  | .top => ⊤

private noncomputable def wkRelBoolToAlgWk2Fun (R : WeakeningRel Bool) : AlgWk2 := by
  classical
  exact if (true, false) ∈ R then .top
  else if (false, false) ∈ R then
    if (true, true) ∈ R then .one else .a
  else if (true, true) ∈ R then .tildeA
  else if (false, true) ∈ R then .zero
  else .bot

private lemma wkRelBool_left_inv (x : AlgWk2) :
    wkRelBoolToAlgWk2Fun (algWk2ToWkRelBoolFun x) = x := by
  cases x <;>
    simp [wkRelBoolToAlgWk2Fun, algWk2ToWkRelBoolFun, mem_wk2Zero, mem_wk2A, mem_wk2TildeA]

private lemma wkRelBool_right_inv (R : WeakeningRel Bool) :
    algWk2ToWkRelBoolFun (wkRelBoolToAlgWk2Fun R) = R := by
  ext ⟨x, y⟩
  have h01 : (true, false) ∈ R → ∀ u v : Bool, (u, v) ∈ R := fun h u v ↦
    R.weakening (by cases u <;> decide) h (by cases v <;> decide)
  have h00 : (false, false) ∈ R → (false, true) ∈ R := fun h ↦
    R.weakening le_rfl h (by decide)
  have h11 : (true, true) ∈ R → (false, true) ∈ R := fun h ↦
    R.weakening (by decide) h le_rfl
  by_cases htf : (true, false) ∈ R <;> by_cases hff : (false, false) ∈ R <;>
    by_cases htt : (true, true) ∈ R <;> by_cases hft : (false, true) ∈ R <;>
    simp only [wkRelBoolToAlgWk2Fun, htf, hff, htt, hft, ↓reduceIte, algWk2ToWkRelBoolFun] <;>
    cases x <;> cases y <;> simp_all

/-- Explicit equivalence `AlgWk2 ≃ WeakeningRel Bool` witnessing the 6 elements of
$\mathbf{wk}(\mathbf{2})$ (`main.tex:725`). -/
noncomputable def algWk2EquivWeakeningRelBool : AlgWk2 ≃ WeakeningRel Bool where
  toFun := algWk2ToWkRelBoolFun
  invFun := wkRelBoolToAlgWk2Fun
  left_inv := wkRelBool_left_inv
  right_inv := wkRelBool_right_inv

noncomputable instance : Fintype (WeakeningRel Bool) :=
  Fintype.ofEquiv AlgWk2 algWk2EquivWeakeningRelBool

/-- The full weakening relation algebra $\mathbf{wk}(\mathbf{2})$ has cardinality 6
(`main.tex:725`). -/
theorem weakeningRel_bool_card : Fintype.card (WeakeningRel Bool) = 6 := by
  rw [Fintype.card_congr algWk2EquivWeakeningRelBool.symm, AlgWk2.card]

/-- Exhaustive enumeration of the 6 elements of $\mathbf{wk}(\mathbf{2})$ (`main.tex:725`). -/
theorem weakeningRel_bool_eq_or (R : WeakeningRel Bool) :
    R = ⊥ ∨ R = wk2Zero ∨ R = wk2A ∨ R = wk2TildeA ∨ R = 1 ∨ R = ⊤ := by
  have h := wkRelBool_right_inv R
  generalize wkRelBoolToAlgWk2Fun R = x at h
  cases x <;> simp [algWk2ToWkRelBoolFun] at h <;> simp [h]

private lemma mem_algWk2ToWkRelBoolFun_iff (x : AlgWk2) (u v : Bool) :
    (u, v) ∈ algWk2ToWkRelBoolFun x ↔
      match x with
      | .bot => False
      | .zero => u = false ∧ v = true
      | .a => u = false
      | .tildeA => v = true
      | .one => u ≤ v
      | .top => True := by
  cases x <;> simp [algWk2ToWkRelBoolFun, mem_wk2Zero, mem_wk2A, mem_wk2TildeA]

private lemma algWk2_inf_val (x y : AlgWk2) :
    x ⊓ y = match x, y with
      | .bot, _ | _, .bot => .bot
      | .top, z | z, .top => z
      | .one, z | z, .one => z
      | .a, .tildeA | .tildeA, .a => .zero
      | .a, .a => .a
      | .tildeA, .tildeA => .tildeA
      | .zero, _ | _, .zero => .zero := by
  cases x <;> cases y <;> decide

private lemma algWk2_sup_val (x y : AlgWk2) :
    x ⊔ y = match x, y with
      | .top, _ | _, .top => .top
      | .bot, z | z, .bot => z
      | .zero, z | z, .zero => z
      | .a, .tildeA | .tildeA, .a => .one
      | .a, .a => .a
      | .tildeA, .tildeA => .tildeA
      | .one, _ | _, .one => .one := by
  cases x <;> cases y <;> decide

private lemma algWk2_mul_val (x y : AlgWk2) :
    x * y = match x, y with
      | .bot, _ | _, .bot | .tildeA, .a => .bot
      | .one, z | z, .one => z
      | .zero, .zero | .zero, .a | .tildeA, .zero => .bot
      | .a, .zero | .zero, .tildeA | .a, .tildeA => .zero
      | .zero, .top | .a, .a | .a, .top => .a
      | .top, .zero | .tildeA, .tildeA | .top, .tildeA => .tildeA
      | .top, .a | .tildeA, .top | .top, .top => .top := by
  cases x <;> cases y <;> decide

private lemma algWk2_tilde_val (x : AlgWk2) :
    ~x = match x with
      | .bot => .top
      | .one => .zero
      | .a => .tildeA
      | .tildeA => .a
      | .zero => .one
      | .top => .bot := by
  cases x <;> decide

/-- Canonical homomorphism `AlgWk2 → WeakeningRel Bool` (`main.tex:725, 899-906`). -/
def algWk2ToWeakeningRelBool : Hom AlgWk2 (WeakeningRel Bool) where
  toFun := algWk2ToWkRelBoolFun
  map_inf' x y := by
    ext ⟨u, v⟩
    change (u, v) ∈ algWk2ToWkRelBoolFun (x ⊓ y) ↔
      (u, v) ∈ algWk2ToWkRelBoolFun x ⊓ algWk2ToWkRelBoolFun y
    rw [WeakeningRel.mem_inf, algWk2_inf_val]
    simp only [mem_algWk2ToWkRelBoolFun_iff]
    cases x <;> cases y <;> cases u <;> cases v <;> decide
  map_sup' x y := by
    ext ⟨u, v⟩
    change (u, v) ∈ algWk2ToWkRelBoolFun (x ⊔ y) ↔
      (u, v) ∈ algWk2ToWkRelBoolFun x ⊔ algWk2ToWkRelBoolFun y
    rw [WeakeningRel.mem_sup, algWk2_sup_val]
    simp only [mem_algWk2ToWkRelBoolFun_iff]
    cases x <;> cases y <;> cases u <;> cases v <;> decide
  map_bot' := rfl
  map_top' := rfl
  map_mul' x y := by
    ext ⟨u, v⟩
    change (u, v) ∈ algWk2ToWkRelBoolFun (x * y) ↔
      (u, v) ∈ algWk2ToWkRelBoolFun x * algWk2ToWkRelBoolFun y
    rw [WeakeningRel.mem_mul, algWk2_mul_val]
    simp only [mem_algWk2ToWkRelBoolFun_iff]
    cases x <;> cases y <;> cases u <;> cases v <;> decide
  map_one' := rfl
  map_tilde' x := by
    ext ⟨u, v⟩
    change (u, v) ∈ algWk2ToWkRelBoolFun (~x) ↔ (u, v) ∈ ~(algWk2ToWkRelBoolFun x)
    rw [WeakeningRel.mem_tilde, algWk2_tilde_val]
    simp only [mem_algWk2ToWkRelBoolFun_iff]
    cases x <;> cases u <;> cases v <;> decide

/-- In `WeakeningRel Bool`, `wk2Zero` equals the dual identity `0 = ~1`. -/
theorem wk2Zero_eq_zero : wk2Zero = (zero : WeakeningRel Bool) := by
  have h : (~(1 : AlgWk2)) = .zero := by decide
  have h' := congrArg algWk2ToWeakeningRelBool h
  rw [algWk2ToWeakeningRelBool.map_tilde, algWk2ToWeakeningRelBool.map_one] at h'
  exact h'.symm

/-- In `WeakeningRel Bool`, `0 ; 0 = ⊥` (`main.tex:904-905`). -/
theorem wk2Zero_mul_wk2Zero : wk2Zero * wk2Zero = ⊥ :=
  (algWk2ToWeakeningRelBool.map_mul .zero .zero).symm

/-- In `WeakeningRel Bool`, `a` is idempotent (`main.tex:902`). -/
theorem wk2A_mul_wk2A : wk2A * wk2A = wk2A :=
  (algWk2ToWeakeningRelBool.map_mul .a .a).symm

/-- In `WeakeningRel Bool`, `wk2TildeA = ~wk2A`. -/
theorem wk2TildeA_eq_tilde : wk2TildeA = ~wk2A := by
  have h : (~AlgWk2.a : AlgWk2) = .tildeA := by decide
  have h' := congrArg algWk2ToWeakeningRelBool h
  rw [algWk2ToWeakeningRelBool.map_tilde] at h'
  exact h'.symm

/-- In `WeakeningRel Bool`, `~a` is idempotent (`main.tex:903`). -/
theorem wk2TildeA_mul_wk2TildeA : wk2TildeA * wk2TildeA = wk2TildeA :=
  (algWk2ToWeakeningRelBool.map_mul .tildeA .tildeA).symm

/-- `AlgWk2` is representable over the 2-element chain `Bool` (`main.tex:725, 899-906`). -/
theorem algWk2_isRepresentable : IsRepresentable AlgWk2 := by
  refine ⟨Bool, inferInstance, algWk2ToWeakeningRelBool, ?_, ?_⟩
  · exact algWk2EquivWeakeningRelBool.injective
  · rw [algWk2ToWeakeningRelBool.map_top]
    exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- `AlgWk2` is not diagonal ($1 \cdot 0 = 0 \ne \bot$). -/
theorem algWk2_not_isDiagonal : ¬ IsDiagonal AlgWk2 := by
  rw [isDiagonal_iff]; decide

/-- `AlgWk2` is not diagonally representable. -/
theorem algWk2_not_isRepresentableDiagonal : ¬ IsRepresentableDiagonal AlgWk2 :=
  fun h ↦ algWk2_not_isDiagonal ((isRepresentableDiagonal_iff).mp h).2

end FullWk2

/-! ### The Point Algebra $\mathbf{P}$ and Subalgebras $\mathbf{S}_4$, $\mathbf{W}_{6,1}$
(`main.tex:743-781`, Figure 1) -/

section PointAlgebraAndSubalgebras

/-- Strict order relation `<` on `DiscreteOrder ℚ`. -/
def ptLt : WeakeningRel (DiscreteOrder ℚ) where
  carrier := {p : DiscreteOrder ℚ × DiscreteOrder ℚ | p.1.val < p.2.val}
  isWeakening := DiscreteOrder.isWeakeningRelation _

/-- Membership characterization for `ptLt`. -/
@[simp, grind =]
theorem mem_ptLt (p : DiscreteOrder ℚ × DiscreteOrder ℚ) : p ∈ ptLt ↔ p.1.val < p.2.val :=
  Iff.rfl

/-- Strict converse order relation `>` on `DiscreteOrder ℚ`. -/
def ptGt : WeakeningRel (DiscreteOrder ℚ) where
  carrier := {p : DiscreteOrder ℚ × DiscreteOrder ℚ | p.2.val < p.1.val}
  isWeakening := DiscreteOrder.isWeakeningRelation _

/-- Membership characterization for `ptGt`. -/
@[simp, grind =]
theorem mem_ptGt (p : DiscreteOrder ℚ × DiscreteOrder ℚ) : p ∈ ptGt ↔ p.2.val < p.1.val :=
  Iff.rfl

/-- Non-strict order relation `≤` on `DiscreteOrder ℚ`. -/
def ptLe : WeakeningRel (DiscreteOrder ℚ) where
  carrier := {p : DiscreteOrder ℚ × DiscreteOrder ℚ | p.1.val ≤ p.2.val}
  isWeakening := DiscreteOrder.isWeakeningRelation _

/-- Membership characterization for `ptLe`. -/
@[simp, grind =]
theorem mem_ptLe (p : DiscreteOrder ℚ × DiscreteOrder ℚ) : p ∈ ptLe ↔ p.1.val ≤ p.2.val :=
  Iff.rfl

/-- Non-strict converse order relation `≥` on `DiscreteOrder ℚ`. -/
def ptGe : WeakeningRel (DiscreteOrder ℚ) where
  carrier := {p : DiscreteOrder ℚ × DiscreteOrder ℚ | p.2.val ≤ p.1.val}
  isWeakening := DiscreteOrder.isWeakeningRelation _

/-- Membership characterization for `ptGe`. -/
@[simp, grind =]
theorem mem_ptGe (p : DiscreteOrder ℚ × DiscreteOrder ℚ) : p ∈ ptGe ↔ p.2.val ≤ p.1.val :=
  Iff.rfl

/-- Diversity relation `< ∪ >` on `DiscreteOrder ℚ`. -/
def ptNe : WeakeningRel (DiscreteOrder ℚ) where
  carrier := {p : DiscreteOrder ℚ × DiscreteOrder ℚ | p.1.val ≠ p.2.val}
  isWeakening := DiscreteOrder.isWeakeningRelation _

/-- Membership characterization for `ptNe`. -/
@[simp, grind =]
theorem mem_ptNe (p : DiscreteOrder ℚ × DiscreteOrder ℚ) : p ∈ ptNe ↔ p.1.val ≠ p.2.val :=
  Iff.rfl

private theorem ptLt_mul_ptLt : ptLt * ptLt = ptLt := by
  ext ⟨x, z⟩
  change (x, z) ∈ ptLt * ptLt ↔ (x, z) ∈ ptLt
  simp only [WeakeningRel.mem_mul, mem_ptLt]
  refine ⟨fun ⟨y, hxy, hyz⟩ ↦ lt_trans hxy hyz, fun hxz ↦ ?_⟩
  exact ⟨⟨(x.val + z.val) / 2⟩, by linarith, by linarith⟩

private theorem ptGt_mul_ptGt : ptGt * ptGt = ptGt := by
  ext ⟨x, z⟩
  change (x, z) ∈ ptGt * ptGt ↔ (x, z) ∈ ptGt
  simp only [WeakeningRel.mem_mul, mem_ptGt]
  refine ⟨fun ⟨y, hxy, hyz⟩ ↦ lt_trans hyz hxy, fun hxz ↦ ?_⟩
  exact ⟨⟨(x.val + z.val) / 2⟩, by linarith, by linarith⟩

private theorem ptLt_mul_ptGt : ptLt * ptGt = ⊤ := by
  ext ⟨x, z⟩
  change (x, z) ∈ ptLt * ptGt ↔ (x, z) ∈ (⊤ : WeakeningRel (DiscreteOrder ℚ))
  simp only [WeakeningRel.mem_mul, mem_ptLt, mem_ptGt, WeakeningRel.mem_top, iff_true]
  exact ⟨⟨max x.val z.val + 1⟩,
    lt_of_le_of_lt (le_max_left _ _) (by linarith),
    lt_of_le_of_lt (le_max_right _ _) (by linarith)⟩

private theorem ptGt_mul_ptLt : ptGt * ptLt = ⊤ := by
  ext ⟨x, z⟩
  change (x, z) ∈ ptGt * ptLt ↔ (x, z) ∈ (⊤ : WeakeningRel (DiscreteOrder ℚ))
  simp only [WeakeningRel.mem_mul, mem_ptGt, mem_ptLt, WeakeningRel.mem_top, iff_true]
  exact ⟨⟨min x.val z.val - 1⟩,
    lt_of_lt_of_le (by linarith) (min_le_left _ _),
    lt_of_lt_of_le (by linarith) (min_le_right _ _)⟩

/-- The 8-element point algebra $\mathbf{P}$ (`main.tex:743-744`, Figure 1), generated by the
three atoms $\mathrm{id}_{\mathbb{Q}}$, $<$, and $>$ in `WeakeningRel (DiscreteOrder ℚ)`. -/
inductive PointAlg : Type
  | bot
  | id
  | lt
  | gt
  | le
  | ge
  | ne
  | top
  deriving DecidableEq

namespace PointAlg

/-- Index map `PointAlg → Fin 8`. -/
@[expose] def toFin : PointAlg → Fin 8
  | .bot => 0
  | .id => 1
  | .lt => 2
  | .gt => 3
  | .le => 4
  | .ge => 5
  | .ne => 6
  | .top => 7

/-- Inverse index map `Fin 8 → PointAlg`. -/
@[expose] def ofFin : Fin 8 → PointAlg
  | 0 => .bot
  | 1 => .id
  | 2 => .lt
  | 3 => .gt
  | 4 => .le
  | 5 => .ge
  | 6 => .ne
  | 7 => .top

instance : Fintype PointAlg :=
  Fintype.ofEquiv (Fin 8) (finEquivOfIndex toFin ofFin
    (fun x ↦ by cases x <;> rfl) (fun i ↦ by fin_cases i <;> rfl))

/-- Boolean triple coordinates for `PointAlg`. -/
@[expose] def toTriple : PointAlg → Bool × Bool × Bool
  | .bot => (false, false, false)
  | .id => (true, false, false)
  | .lt => (false, true, false)
  | .gt => (false, false, true)
  | .le => (true, true, false)
  | .ge => (true, false, true)
  | .ne => (false, true, true)
  | .top => (true, true, true)

/-- Inverse Boolean triple coordinates for `PointAlg`. -/
@[expose] def ofTriple : Bool × Bool × Bool → PointAlg
  | (false, false, false) => .bot
  | (true, false, false) => .id
  | (false, true, false) => .lt
  | (false, false, true) => .gt
  | (true, true, false) => .le
  | (true, false, true) => .ge
  | (false, true, true) => .ne
  | (true, true, true) => .top

/-- Atom decomposition of an element of `PointAlg`. -/
@[expose] def atomList : PointAlg → List PointAlg
  | .bot => []
  | .id => [.id]
  | .lt => [.lt]
  | .gt => [.gt]
  | .le => [.id, .lt]
  | .ge => [.id, .gt]
  | .ne => [.lt, .gt]
  | .top => [.id, .lt, .gt]

/-- Atom multiplication table of `PointAlg`. -/
@[expose] def atomMul : PointAlg → PointAlg → PointAlg
  | .id, x => x
  | x, .id => x
  | .lt, .lt => .lt
  | .gt, .gt => .gt
  | .lt, .gt => .top
  | .gt, .lt => .top
  | _, _ => .bot

/-- Join operation on `PointAlg`. -/
@[expose] def supOp (x y : PointAlg) : PointAlg := ofTriple (toTriple x ⊔ toTriple y)

/-- Composition operation on `PointAlg`. -/
@[expose] def mulOp (x y : PointAlg) : PointAlg :=
  (atomList x).foldl (fun acc el ↦
    (atomList y).foldl (fun acc' b ↦ supOp acc' (atomMul el b)) acc) .bot

/-- Algebraic specification of `PointAlg`. -/
@[expose] def spec : FiniteAlgSpec PointAlg where
  le x y := toTriple x ≤ toTriple y
  sup := supOp
  inf x y := ofTriple (toTriple x ⊓ toTriple y)
  bot := .bot
  top := .top
  mul := mulOp
  one := .id
  tilde
    | .bot => .top
    | .id => .ne
    | .lt => .le
    | .gt => .ge
    | .le => .lt
    | .ge => .gt
    | .ne => .id
    | .top => .bot

@[instance_reducible] instance : CyclicInvolutiveUnitalDLatticeMagma PointAlg :=
  ofFiniteAlgSpec spec
@[instance_reducible] instance : DecidableRel ((· ≤ ·) : PointAlg → PointAlg → Prop) := spec.decLe

/-- `PointAlg` has cardinality 8 (`main.tex:743-744`). -/
theorem card : Fintype.card PointAlg = 8 := by decide

/-- Composition in `PointAlg` is associative. -/
theorem mul_assoc (x y z : PointAlg) : (x * y) * z = x * (y * z) := by
  revert x y z; decide

/-- Canonical embedding of `PointAlg` into `WeakeningRel (DiscreteOrder ℚ)` (`main.tex:743`). -/
def toWeakeningRelFun : PointAlg → WeakeningRel (DiscreteOrder ℚ)
  | .bot => ⊥
  | .id => 1
  | .lt => ptLt
  | .gt => ptGt
  | .le => ptLe
  | .ge => ptGe
  | .ne => ptNe
  | .top => ⊤

private lemma mem_toWeakeningRelFun_iff (x : PointAlg) (u v : DiscreteOrder ℚ) :
    (u, v) ∈ toWeakeningRelFun x ↔
      match x with
      | .bot => False
      | .id => u.val = v.val
      | .lt => u.val < v.val
      | .gt => v.val < u.val
      | .le => u.val ≤ v.val
      | .ge => v.val ≤ u.val
      | .ne => u.val ≠ v.val
      | .top => True := by
  cases x <;>
    simp [toWeakeningRelFun, WeakeningRel.mem_bot, WeakeningRel.mem_top, WeakeningRel.mem_one,
      mem_ptLt, mem_ptGt, mem_ptLe, mem_ptGe, mem_ptNe, DiscreteOrder.le_iff, DiscreteOrder.ext_iff]

/-- Injectivity of `PointAlg.toWeakeningRelFun`. -/
theorem toWeakeningRelFun_injective : Function.Injective toWeakeningRelFun := by
  intro x y h
  have h00 : ((⟨0⟩, ⟨0⟩) : DiscreteOrder ℚ × DiscreteOrder ℚ) ∈ toWeakeningRelFun x ↔
      (⟨0⟩, ⟨0⟩) ∈ toWeakeningRelFun y := by rw [h]
  have h01 : ((⟨0⟩, ⟨1⟩) : DiscreteOrder ℚ × DiscreteOrder ℚ) ∈ toWeakeningRelFun x ↔
      (⟨0⟩, ⟨1⟩) ∈ toWeakeningRelFun y := by rw [h]
  have h10 : ((⟨1⟩, ⟨0⟩) : DiscreteOrder ℚ × DiscreteOrder ℚ) ∈ toWeakeningRelFun x ↔
      (⟨1⟩, ⟨0⟩) ∈ toWeakeningRelFun y := by rw [h]
  simp only [mem_toWeakeningRelFun_iff] at h00 h01 h10
  norm_num at h00 h01 h10
  revert h00 h01 h10
  cases x <;> cases y <;> decide

private lemma mem_toWeakeningRelFun_iff_triple (x : PointAlg) (u v : DiscreteOrder ℚ) :
    (u, v) ∈ toWeakeningRelFun x ↔
      (u.val = v.val ∧ (toTriple x).1 = true) ∨
      (u.val < v.val ∧ (toTriple x).2.1 = true) ∨
      (v.val < u.val ∧ (toTriple x).2.2 = true) := by
  rcases lt_trichotomy u.val v.val with hlt | heq | hgt
  · cases x <;> simp [mem_toWeakeningRelFun_iff, toTriple, hlt.ne, hlt.not_gt, hlt.le,
      hlt.not_ge, hlt]
  · cases x <;> simp [mem_toWeakeningRelFun_iff, toTriple, heq]
  · cases x <;> simp [mem_toWeakeningRelFun_iff, toTriple, hgt.ne', hgt.not_gt, hgt.le,
      hgt.not_ge, hgt]

private lemma pointAlg_toTriple_inf (x y : PointAlg) :
    toTriple (x ⊓ y) =
      ((toTriple x).1 && (toTriple y).1,
       (toTriple x).2.1 && (toTriple y).2.1,
       (toTriple x).2.2 && (toTriple y).2.2) := by
  cases x <;> cases y <;> decide

private lemma pointAlg_toTriple_sup (x y : PointAlg) :
    toTriple (x ⊔ y) =
      ((toTriple x).1 || (toTriple y).1,
       (toTriple x).2.1 || (toTriple y).2.1,
       (toTriple x).2.2 || (toTriple y).2.2) := by
  cases x <;> cases y <;> decide

private lemma pointAlg_toTriple_tilde (x : PointAlg) :
    toTriple (~x) = (!(toTriple x).1, !(toTriple x).2.2, !(toTriple x).2.1) := by
  cases x <;> decide

private lemma pointAlg_toTriple_mul (x y : PointAlg) :
    toTriple (x * y) =
      let a := toTriple x
      let b := toTriple y
      ((a.1 && b.1) || (a.2.1 && b.2.2) || (a.2.2 && b.2.1),
       (a.1 && b.2.1) || (a.2.1 && b.1) || (a.2.1 && b.2.1) ||
         (a.2.1 && b.2.2) || (a.2.2 && b.2.1),
       (a.1 && b.2.2) || (a.2.2 && b.1) || (a.2.2 && b.2.2) ||
         (a.2.1 && b.2.2) || (a.2.2 && b.2.1)) := by
  cases x <;> cases y <;> decide

/-- Canonical homomorphism `PointAlg → WeakeningRel (DiscreteOrder ℚ)`. -/
def toWeakeningRelHom : Hom PointAlg (WeakeningRel (DiscreteOrder ℚ)) where
  toFun := toWeakeningRelFun
  map_inf' x y := by
    ext ⟨u, v⟩
    change (u, v) ∈ toWeakeningRelFun (x ⊓ y) ↔
      (u, v) ∈ toWeakeningRelFun x ⊓ toWeakeningRelFun y
    rw [WeakeningRel.mem_inf]
    simp only [mem_toWeakeningRelFun_iff_triple, pointAlg_toTriple_inf]
    rcases lt_trichotomy u.val v.val with hlt | heq | hgt
    · simp_all [hlt.ne, hlt.not_gt]
    · simp_all
    · simp_all [hgt.ne', hgt.not_gt]
  map_sup' x y := by
    ext ⟨u, v⟩
    change (u, v) ∈ toWeakeningRelFun (x ⊔ y) ↔
      (u, v) ∈ toWeakeningRelFun x ⊔ toWeakeningRelFun y
    rw [WeakeningRel.mem_sup]
    simp only [mem_toWeakeningRelFun_iff_triple, pointAlg_toTriple_sup]
    rcases lt_trichotomy u.val v.val with hlt | heq | hgt
    · simp_all [hlt.ne, hlt.not_gt, Bool.or_eq_true]
    · simp_all [Bool.or_eq_true]
    · simp_all [hgt.ne', hgt.not_gt, Bool.or_eq_true]
  map_bot' := rfl
  map_top' := rfl
  map_mul' x y := by
    ext ⟨u, v⟩
    change (u, v) ∈ toWeakeningRelFun (x * y) ↔
      (u, v) ∈ toWeakeningRelFun x * toWeakeningRelFun y
    rw [WeakeningRel.mem_mul]
    simp only [mem_toWeakeningRelFun_iff_triple, pointAlg_toTriple_mul]
    constructor
    · intro hmem
      rcases lt_trichotomy u.val v.val with huv | huv | huv
      · have hne : u.val ≠ v.val := huv.ne
        have hngt : ¬ v.val < u.val := huv.not_gt
        simp only [hne, false_and, hngt, huv, true_and, false_or, or_false, Bool.or_eq_true,
          Bool.and_eq_true] at hmem
        rcases hmem with ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
        · exact ⟨u, Or.inl ⟨rfl, h1⟩, Or.inr (Or.inl ⟨huv, h2⟩)⟩
        · exact ⟨v, Or.inr (Or.inl ⟨huv, h1⟩), Or.inl ⟨rfl, h2⟩⟩
        · exact ⟨⟨(u.val + v.val) / 2⟩,
            Or.inr (Or.inl ⟨by dsimp; linarith, h1⟩),
            Or.inr (Or.inl ⟨by dsimp; linarith, h2⟩)⟩
        · exact ⟨⟨v.val + 1⟩,
            Or.inr (Or.inl ⟨by dsimp; linarith, h1⟩),
            Or.inr (Or.inr ⟨by dsimp; linarith, h2⟩)⟩
        · exact ⟨⟨u.val - 1⟩,
            Or.inr (Or.inr ⟨by dsimp; linarith, h1⟩),
            Or.inr (Or.inl ⟨by dsimp; linarith, h2⟩)⟩
      · simp only [huv, lt_self_iff_false, true_and, false_and, or_false, Bool.or_eq_true,
          Bool.and_eq_true] at hmem
        rcases hmem with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
        · exact ⟨u, Or.inl ⟨rfl, h1⟩, Or.inl ⟨huv, h2⟩⟩
        · exact ⟨⟨u.val + 1⟩,
            Or.inr (Or.inl ⟨by dsimp; linarith, h1⟩),
            Or.inr (Or.inr ⟨by dsimp; linarith, h2⟩)⟩
        · exact ⟨⟨u.val - 1⟩,
            Or.inr (Or.inr ⟨by dsimp; linarith, h1⟩),
            Or.inr (Or.inl ⟨by dsimp; linarith, h2⟩)⟩
      · have hne : u.val ≠ v.val := huv.ne'
        have hnlt : ¬ u.val < v.val := huv.not_gt
        simp only [hne, false_and, hnlt, huv, true_and, false_or, Bool.or_eq_true,
          Bool.and_eq_true] at hmem
        rcases hmem with ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
        · exact ⟨u, Or.inl ⟨rfl, h1⟩, Or.inr (Or.inr ⟨huv, h2⟩)⟩
        · exact ⟨v, Or.inr (Or.inr ⟨huv, h1⟩), Or.inl ⟨rfl, h2⟩⟩
        · exact ⟨⟨(u.val + v.val) / 2⟩,
            Or.inr (Or.inr ⟨by dsimp; linarith, h1⟩),
            Or.inr (Or.inr ⟨by dsimp; linarith, h2⟩)⟩
        · exact ⟨⟨u.val + 1⟩,
            Or.inr (Or.inl ⟨by dsimp; linarith, h1⟩),
            Or.inr (Or.inr ⟨by dsimp; linarith, h2⟩)⟩
        · exact ⟨⟨v.val - 1⟩,
            Or.inr (Or.inr ⟨by dsimp; linarith, h1⟩),
            Or.inr (Or.inl ⟨by dsimp; linarith, h2⟩)⟩
    · rintro ⟨w, hxw, hwy⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true]
      rcases hxw with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
        rcases hwy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
        rcases lt_trichotomy u.val v.val with huv | huv | huv <;>
        first
        | (exfalso; linarith)
        | simp [huv.ne, huv.ne', huv.not_gt, huv, hx2, hy2]
        | simp [huv, lt_self_iff_false, hx2, hy2]
  map_one' := rfl
  map_tilde' x := by
    ext ⟨u, v⟩
    change (u, v) ∈ toWeakeningRelFun (~x) ↔ (u, v) ∈ ~(toWeakeningRelFun x)
    rw [WeakeningRel.mem_tilde]
    simp only [mem_toWeakeningRelFun_iff_triple, pointAlg_toTriple_tilde]
    rcases lt_trichotomy u.val v.val with hlt | heq | hgt
    · simp_all [hlt.ne, hlt.ne', hlt.not_gt]
    · simp_all
    · simp_all [hgt.ne, hgt.ne', hgt.not_gt]

/-- The point algebra $\mathbf{P}$ is diagonally representable (`main.tex:743`). -/
theorem isRepresentableDiagonal : IsRepresentableDiagonal PointAlg := by
  rw [isRepresentableDiagonal_def]
  refine ⟨DiscreteOrder ℚ, inferInstance, toWeakeningRelHom, ⟨toWeakeningRelFun_injective, ?_⟩,
    DiscreteOrder.le_iff⟩
  rw [toWeakeningRelHom.map_top]
  exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- The point algebra $\mathbf{P}$ is representable (`main.tex:743`). -/
theorem isRepresentable : IsRepresentable PointAlg :=
  (isRepresentableDiagonal_iff.mp isRepresentableDiagonal).1

end PointAlg

/-- The 4-element weakening subalgebra $\mathbf{S}_4 = \{\emptyset, <, \le, \mathbb{Q}^2\}$
embedded in `WeakeningRel ℚ` (`main.tex:745`). -/
abbrev SubS4 : Type := AlgS4

/-- Strict order relation `<` as a weakening relation on `(ℚ, ≤)`. -/
def ratLtWeakening : WeakeningRel ℚ where
  carrier := {p : ℚ × ℚ | p.1 < p.2}
  isWeakening :=
    (isWeakeningRelation_def _).mpr fun _ _ _ _ hx hxy hy ↦
      lt_of_le_of_lt hx (lt_of_lt_of_le hxy hy)

/-- Membership characterization for `ratLtWeakening`. -/
@[simp, grind =]
theorem mem_ratLtWeakening (p : ℚ × ℚ) : p ∈ ratLtWeakening ↔ p.1 < p.2 := Iff.rfl

private def subS4ToRatFun : SubS4 → WeakeningRel ℚ
  | .bot => ⊥
  | .zero => ratLtWeakening
  | .one => 1
  | .top => ⊤

private lemma mem_subS4ToRatFun_iff (x : SubS4) (u v : ℚ) :
    (u, v) ∈ subS4ToRatFun x ↔
      match x with
      | .bot => False
      | .zero => u < v
      | .one => u ≤ v
      | .top => True := by
  cases x <;>
    simp [subS4ToRatFun, WeakeningRel.mem_bot, WeakeningRel.mem_top,
      WeakeningRel.mem_one, mem_ratLtWeakening]

private lemma subS4_inf_val (x y : SubS4) :
    x ⊓ y = match x, y with
      | .bot, _ | _, .bot => .bot
      | .zero, _ | _, .zero => .zero
      | .one, _ | _, .one => .one
      | .top, .top => .top := by
  cases x <;> cases y <;> decide

private lemma subS4_sup_val (x y : SubS4) :
    x ⊔ y = match x, y with
      | .top, _ | _, .top => .top
      | .one, _ | _, .one => .one
      | .zero, _ | _, .zero => .zero
      | .bot, .bot => .bot := by
  cases x <;> cases y <;> decide

private lemma subS4_mul_val (x y : SubS4) :
    x * y = match x, y with
      | .bot, _ | _, .bot => .bot
      | .top, _ | _, .top => .top
      | .zero, _ | _, .zero => .zero
      | .one, .one => .one := by
  cases x <;> cases y <;> decide

private lemma subS4_tilde_val (x : SubS4) :
    ~x = match x with
      | .bot => .top
      | .zero => .one
      | .one => .zero
      | .top => .bot := by
  cases x <;> decide

/-- Canonical embedding `SubS4 → WeakeningRel ℚ` (`main.tex:745`). -/
def subS4ToWeakeningRelRat : Hom SubS4 (WeakeningRel ℚ) where
  toFun := subS4ToRatFun
  map_inf' x y := by
    ext ⟨u, v⟩
    change (u, v) ∈ subS4ToRatFun (x ⊓ y) ↔
      (u, v) ∈ subS4ToRatFun x ⊓ subS4ToRatFun y
    rw [WeakeningRel.mem_inf, subS4_inf_val]
    simp only [mem_subS4ToRatFun_iff]
    rcases lt_trichotomy u v with hlt | heq | hgt
    · cases x <;> cases y <;> simp [hlt, hlt.le]
    · cases x <;> cases y <;> simp [heq]
    · cases x <;> cases y <;> simp [hgt.not_gt, hgt.not_ge]
  map_sup' x y := by
    ext ⟨u, v⟩
    change (u, v) ∈ subS4ToRatFun (x ⊔ y) ↔
      (u, v) ∈ subS4ToRatFun x ⊔ subS4ToRatFun y
    rw [WeakeningRel.mem_sup, subS4_sup_val]
    simp only [mem_subS4ToRatFun_iff]
    rcases lt_trichotomy u v with hlt | heq | hgt
    · cases x <;> cases y <;> simp [hlt, hlt.le]
    · cases x <;> cases y <;> simp [heq]
    · cases x <;> cases y <;> simp [hgt.not_gt, hgt.not_ge]
  map_bot' := rfl
  map_top' := rfl
  map_mul' x y := by
    have hlt_lt : ratLtWeakening * ratLtWeakening = ratLtWeakening := by
      ext ⟨u, v⟩
      change (u, v) ∈ ratLtWeakening * ratLtWeakening ↔ (u, v) ∈ ratLtWeakening
      simp only [WeakeningRel.mem_mul, mem_ratLtWeakening]
      exact ⟨fun ⟨z, huz, hzv⟩ ↦ lt_trans huz hzv,
        fun huv ↦ ⟨(u + v) / 2, by linarith, by linarith⟩⟩
    have hlt_top : ratLtWeakening * (⊤ : WeakeningRel ℚ) = ⊤ := by
      ext ⟨u, v⟩
      change (u, v) ∈ ratLtWeakening * (⊤ : WeakeningRel ℚ) ↔ (u, v) ∈ (⊤ : WeakeningRel ℚ)
      simp only [WeakeningRel.mem_mul, mem_ratLtWeakening, WeakeningRel.mem_top, and_true,
        iff_true]
      exact ⟨u + 1, by linarith⟩
    have htop_lt : (⊤ : WeakeningRel ℚ) * ratLtWeakening = ⊤ := by
      ext ⟨u, v⟩
      change (u, v) ∈ (⊤ : WeakeningRel ℚ) * ratLtWeakening ↔ (u, v) ∈ (⊤ : WeakeningRel ℚ)
      simp only [WeakeningRel.mem_mul, mem_ratLtWeakening, WeakeningRel.mem_top, true_and,
        iff_true]
      exact ⟨v - 1, by linarith⟩
    have htop_top : (⊤ : WeakeningRel ℚ) * (⊤ : WeakeningRel ℚ) = ⊤ := by
      ext ⟨u, v⟩
      change (u, v) ∈ (⊤ : WeakeningRel ℚ) * (⊤ : WeakeningRel ℚ) ↔
        (u, v) ∈ (⊤ : WeakeningRel ℚ)
      simp only [WeakeningRel.mem_mul, WeakeningRel.mem_top, and_self, iff_true]
      exact ⟨u, trivial⟩
    change subS4ToRatFun (x * y) = subS4ToRatFun x * subS4ToRatFun y
    rw [subS4_mul_val]
    cases x <;> cases y <;>
      simp [subS4ToRatFun, hlt_lt, hlt_top, htop_lt, htop_top,
        CyclicInvolutiveUnitalDLatticeMagma.mul_one, CyclicInvolutiveUnitalDLatticeMagma.one_mul,
        CyclicInvolutiveUnitalDLatticeMagma.mul_bot, CyclicInvolutiveUnitalDLatticeMagma.bot_mul]
  map_one' := rfl
  map_tilde' x := by
    ext ⟨u, v⟩
    change (u, v) ∈ subS4ToRatFun (~x) ↔ (u, v) ∈ ~(subS4ToRatFun x)
    rw [WeakeningRel.mem_tilde, subS4_tilde_val]
    simp only [mem_subS4ToRatFun_iff]
    rcases lt_trichotomy u v with hlt | heq | hgt
    · cases x <;> simp [hlt, hlt.not_gt, hlt.le, hlt.not_ge]
    · cases x <;> simp [heq]
    · cases x <;> simp [hgt, hgt.not_gt, hgt.not_ge]

/-- Membership characterization for `subS4ToWeakeningRelRat`. -/
theorem mem_subS4ToWeakeningRelRat_iff (x : SubS4) (u v : ℚ) :
    (u, v) ∈ subS4ToWeakeningRelRat x ↔
      match x with
      | .bot => False
      | .zero => u < v
      | .one => u ≤ v
      | .top => True :=
  mem_subS4ToRatFun_iff x u v

/-- `SubS4` has cardinality 4 (`main.tex:745`). -/
theorem subS4_card : Fintype.card SubS4 = 4 := AlgS4.card

/-- `SubS4` is representable over $(\mathbb{Q}, \le)$ (`main.tex:745`). -/
theorem subS4_isRepresentable : IsRepresentable SubS4 := by
  refine ⟨ℚ, inferInstance, subS4ToWeakeningRelRat, ?_, ?_⟩
  · intro x y h
    have h00 : ((0, 0) : ℚ × ℚ) ∈ subS4ToRatFun x ↔ (0, 0) ∈ subS4ToRatFun y := by
      change (0, 0) ∈ subS4ToWeakeningRelRat x ↔ (0, 0) ∈ subS4ToWeakeningRelRat y
      rw [h]
    have h01 : ((0, 1) : ℚ × ℚ) ∈ subS4ToRatFun x ↔ (0, 1) ∈ subS4ToRatFun y := by
      change (0, 1) ∈ subS4ToWeakeningRelRat x ↔ (0, 1) ∈ subS4ToWeakeningRelRat y
      rw [h]
    have h10 : ((1, 0) : ℚ × ℚ) ∈ subS4ToRatFun x ↔ (1, 0) ∈ subS4ToRatFun y := by
      change (1, 0) ∈ subS4ToWeakeningRelRat x ↔ (1, 0) ∈ subS4ToWeakeningRelRat y
      rw [h]
    simp only [mem_subS4ToRatFun_iff] at h00 h01 h10
    norm_num at h00 h01 h10
    revert h00 h01 h10
    cases x <;> cases y <;> decide
  · rw [subS4ToWeakeningRelRat.map_top]
    exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- `SubS4` is not diagonal: $1 \cdot 0 = 0 \ne \bot$ (`main.tex:750`). -/
theorem subS4_not_isDiagonal : ¬ IsDiagonal SubS4 := by
  rw [isDiagonal_iff]
  decide

/-- `SubS4` is not diagonally representable (`main.tex:749-750`). -/
theorem subS4_not_isRepresentableDiagonal : ¬ IsRepresentableDiagonal SubS4 :=
  fun h ↦ subS4_not_isDiagonal ((isRepresentableDiagonal_iff).mp h).2

private def sugiharaFourToAlgS4Fun (x : SugiharaEven 1) : AlgS4 :=
  if x.val ≤ -2 then .bot
  else if x.val = -1 then .zero
  else if x.val = 1 then .one
  else .top

private def sugiharaFourToAlgS4 : Hom (SugiharaEven 1) AlgS4 where
  toFun := sugiharaFourToAlgS4Fun
  map_inf' a b := by
    have ha : a.val = -2 ∨ a.val = -1 ∨ a.val = 1 ∨ a.val = 2 := by
      have := a.lower
      have := a.upper
      have := a.ne_zero
      omega
    have hb : b.val = -2 ∨ b.val = -1 ∨ b.val = 1 ∨ b.val = 2 := by
      have := b.lower
      have := b.upper
      have := b.ne_zero
      omega
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
      · simp only [sugiharaFourToAlgS4Fun, SugiharaEven.val_inf, ha, hb]
        decide
  map_sup' a b := by
    have ha : a.val = -2 ∨ a.val = -1 ∨ a.val = 1 ∨ a.val = 2 := by
      have := a.lower
      have := a.upper
      have := a.ne_zero
      omega
    have hb : b.val = -2 ∨ b.val = -1 ∨ b.val = 1 ∨ b.val = 2 := by
      have := b.lower
      have := b.upper
      have := b.ne_zero
      omega
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
      · simp only [sugiharaFourToAlgS4Fun, SugiharaEven.val_sup, ha, hb]
        decide
  map_bot' := by
    simp only [sugiharaFourToAlgS4Fun, SugiharaEven.val_bot]
    decide
  map_top' := by
    simp only [sugiharaFourToAlgS4Fun, SugiharaEven.val_top]
    decide
  map_mul' a b := by
    have ha : a.val = -2 ∨ a.val = -1 ∨ a.val = 1 ∨ a.val = 2 := by
      have := a.lower
      have := a.upper
      have := a.ne_zero
      omega
    have hb : b.val = -2 ∨ b.val = -1 ∨ b.val = 1 ∨ b.val = 2 := by
      have := b.lower
      have := b.upper
      have := b.ne_zero
      omega
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
      · simp only [sugiharaFourToAlgS4Fun, SugiharaEven.val_mul, sugiharaMul_def, ha, hb]
        decide
  map_one' := by
    simp only [sugiharaFourToAlgS4Fun, SugiharaEven.val_one]
    decide
  map_tilde' a := by
    have ha : a.val = -2 ∨ a.val = -1 ∨ a.val = 1 ∨ a.val = 2 := by
      have := a.lower
      have := a.upper
      have := a.ne_zero
      omega
    rcases ha with ha | ha | ha | ha <;>
      · simp only [sugiharaFourToAlgS4Fun, SugiharaEven.val_tilde, ha]
        decide

/-- $\mathbf{S}_4$ (`AlgS4`) admits no representation over any finite poset (`main.tex:747-748`). -/
theorem algS4_no_finite_representation :
    ∀ (X : Type*) [PartialOrder X] [Finite X]
      (h : Hom AlgS4 (WeakeningRel X)), ¬ IsRepresentation h := by
  intro X _ _ h hh
  have hinj : Function.Injective (h.comp sugiharaFourToAlgS4) := by
    intro a b hab
    have h' := hh.injective hab
    have ha_lo := a.lower
    have ha_hi := a.upper
    have ha_nz := a.ne_zero
    have hb_lo := b.lower
    have hb_hi := b.upper
    have hb_nz := b.ne_zero
    ext
    dsimp [Hom.comp, sugiharaFourToAlgS4, sugiharaFourToAlgS4Fun] at h'
    split_ifs at h' <;> simp_all <;> omega
  exact sugiharaFour_no_finite_representation X (h.comp sugiharaFourToAlgS4)
    ⟨hinj, by
      rw [Hom.comp_apply, sugiharaFourToAlgS4.map_top]
      exact hh.top_equivalence⟩

/-- The 6-element weakening subalgebra $\mathbf{W}_{6,1} = \{\emptyset, \mathrm{id}_{\mathbb{Q}},
<, \le, {<}{\cup}{>}, \mathbb{Q}^2\}$ of the point algebra (`main.tex:746`). -/
abbrev W61 : Type := AlgW61

private def w61ToPointAlg : Hom W61 PointAlg where
  toFun
    | .bot => .bot
    | .one => .id
    | .a => .lt
    | .tildeA => .le
    | .zero => .ne
    | .top => .top
  map_inf' x y := by cases x <;> cases y <;> decide
  map_sup' x y := by cases x <;> cases y <;> decide
  map_bot' := rfl
  map_top' := rfl
  map_mul' x y := by cases x <;> cases y <;> decide
  map_one' := rfl
  map_tilde' x := by cases x <;> decide

/-- Canonical embedding `W61 → WeakeningRel (DiscreteOrder ℚ)` (`main.tex:746`). -/
def w61ToWeakeningRel : Hom W61 (WeakeningRel (DiscreteOrder ℚ)) :=
  Hom.comp PointAlg.toWeakeningRelHom w61ToPointAlg

/-- `W61` has cardinality 6 (`main.tex:746`). -/
theorem w61_card : Fintype.card W61 = 6 := AlgW61.card

/-- `W61` is diagonally representable over `DiscreteOrder ℚ` (`main.tex:749`). -/
theorem w61_isRepresentableDiagonal : IsRepresentableDiagonal W61 := by
  rw [isRepresentableDiagonal_def]
  refine ⟨DiscreteOrder ℚ, inferInstance, w61ToWeakeningRel, ⟨?_, ?_⟩, DiscreteOrder.le_iff⟩
  · intro x y h
    change PointAlg.toWeakeningRelFun (w61ToPointAlg x) =
      PointAlg.toWeakeningRelFun (w61ToPointAlg y) at h
    have hinj := PointAlg.toWeakeningRelFun_injective h
    clear h
    cases x <;> cases y <;> simp_all [w61ToPointAlg]
  · rw [w61ToWeakeningRel.map_top]
    exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- `W61` is representable (`main.tex:746`). -/
theorem w61_isRepresentable : IsRepresentable W61 :=
  let ⟨X, instPO, h, hh, _⟩ := (isRepresentableDiagonal_def W61).mp w61_isRepresentableDiagonal
  ⟨X, instPO, h, hh⟩

/-- $\mathbf{W}_{6,1}$ admits no representation over any finite poset (`main.tex:747-748`):
the atom $a$ satisfies $a \ne \bot$, $a \cdot 1 = \bot$, and $a ; a = a$, forcing $h(a)$ to be a
nonempty irreflexive transitive densely interpolated relation on $X$. -/
theorem w61_no_finite_representation :
    ∀ (X : Type*) [PartialOrder X] [Finite X]
      (h : Hom W61 (WeakeningRel X)), ¬ IsRepresentation h := by
  intro X _ _ h hh
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let elA : W61 := AlgW61.a
  have ha_ne_bot : elA ≠ ⊥ := by decide
  have ha_inf_one : elA ⊓ 1 = ⊥ := by decide
  have ha_idem : elA * elA = elA := by decide
  have ha_nonempty : ∃ p : X × X, p ∈ h elA := by
    by_contra hnone
    push Not at hnone
    have hbot : h elA = h ⊥ := by
      ext p
      change p ∈ h elA ↔ p ∈ h ⊥
      rw [h.map_bot, WeakeningRel.mem_bot]
      exact ⟨fun hp ↦ hnone p hp, False.elim⟩
    exact ha_ne_bot (hh.injective hbot)
  have hirrefl : ∀ u : X, (u, u) ∉ h elA := by
    intro u huu
    have h1 : (u, u) ∈ (1 : WeakeningRel X) := (WeakeningRel.mem_one (u, u)).mpr le_rfl
    have hmem : (u, u) ∈ h (elA ⊓ 1) := by
      rw [h.map_inf, WeakeningRel.mem_inf]
      exact ⟨huu, h.map_one ▸ h1⟩
    rw [ha_inf_one, h.map_bot] at hmem
    exact hmem
  have htrans : ∀ {u v w : X}, (u, v) ∈ h elA → (v, w) ∈ h elA → (u, w) ∈ h elA := by
    intro u v w huv hvw
    rw [← ha_idem, h.map_mul, WeakeningRel.mem_mul]
    exact ⟨v, huv, hvw⟩
  have hdense : ∀ {u v : X}, (u, v) ∈ h elA → ∃ z : X, (u, z) ∈ h elA ∧ (z, v) ∈ h elA := by
    intro u v huv
    rw [← ha_idem, h.map_mul, WeakeningRel.mem_mul] at huv
    exact huv
  let S (u : X) : Finset X := Finset.univ.filter fun w : X ↦ (u, w) ∈ h elA
  have hdesc : ∀ n : ℕ, ∀ u v : X, (S u).card = n → (u, v) ∈ h elA → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u v hcard huv
      obtain ⟨z, huz, hzv⟩ := hdense huv
      have hsub : S z ⊂ S u := by
        refine ⟨fun w hw ↦ ?_, fun hsu ↦ ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          exact htrans huz hw
        · have hz_in : z ∈ S z := hsu (by simp [S, huz])
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz_in
          exact hirrefl z hz_in
      have hlt : (S z).card < n := hcard ▸ Finset.card_lt_card hsub
      exact ih (S z).card hlt z v rfl hzv
  obtain ⟨⟨u, v⟩, huv⟩ := ha_nonempty
  exact hdesc (S u).card u v rfl huv

/-- The point algebra $\mathbf{P}$ admits no representation over any finite poset
(`main.tex:747-748`), since $\mathbf{W}_{6,1}$ embeds into $\mathbf{P}$. -/
theorem PointAlg.no_finite_representation :
    ∀ (X : Type*) [PartialOrder X] [Finite X]
      (h : Hom PointAlg (WeakeningRel X)), ¬ IsRepresentation h := by
  intro X _ _ h hh
  have hinj : Function.Injective (h.comp w61ToPointAlg) := by
    intro x y hab
    have h' := hh.injective hab
    clear hab
    cases x <;> cases y <;> simp_all [w61ToPointAlg]
  exact w61_no_finite_representation X (h.comp w61ToPointAlg)
    ⟨hinj, by
      rw [Hom.comp_apply, w61ToPointAlg.map_top]
      exact hh.top_equivalence⟩

end PointAlgebraAndSubalgebras

end Papers.arxiv_2301_02213
