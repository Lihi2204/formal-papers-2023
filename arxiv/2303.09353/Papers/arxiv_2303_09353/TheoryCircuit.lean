module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shang-Wei Lin, Si-Han Chen, Tzu-Fan Wang,
   Yean-Ru Chen, "A Quantum SMT Solver for Bit-Vector Theory", arXiv:2303.09353,
   https://arxiv.org/abs/2303.09353. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09353.BVArithmetic

/-!
# Theory Circuit, Quantum Comparator, and Atom Correctness (Section 3.2)

This module formalizes the Theory Circuit from Section 3.2 of Lin, Chen, Wang, and Chen,
*"A Quantum SMT Solver for Bit-Vector Theory"* (`arXiv:2303.09353`, `main.tex:393-520`):

* The comparator output specification `(O₁, O₂) ∈ {(0, 1), (1, 0), (0, 0)}` (`ComparatorSpec`,
  `main.tex:419-429`).
* The six quantum atom circuits for `▷ ∈ {<, >, =, ≥, ≤, ≠}` (`atomCircuit`,
  `fig:atom_circuit` (a)–(f)).
* **Theorem 3** (`thm:Atom-correctness`, `main.tex:433-435`): Atom correctness
  (`theorem_atom_correctness`).
* A concrete self-inverse `w`-bit quantum comparator circuit (`bvComparatorCircuit`) built purely
  from `X` and `CCNOT` gates and proved to satisfy `ComparatorSpec` for all `a, b : BitVec w`.
* The end-to-end theory circuit `bvAtomCircuit` composing `bvExprCircuit`, `bvComparatorCircuit`,
  and `atomCircuit` (`theorem_bv_atom_circuit_correctness`).

## Main definitions

* `Papers.arxiv_2303_09353.ComparatorSpec`: exact 2-bit comparator specification (`main.tex:422`).
* `Papers.arxiv_2303_09353.atomCircuit`: quantum circuit realizing `E₁ ▷ E₂` from `(O₁, O₂)`.
* `Papers.arxiv_2303_09353.bvComparatorCircuit`: concrete `w`-bit quantum comparator circuit.
* `Papers.arxiv_2303_09353.bvAtomCircuit`: end-to-end quantum circuit for a `BVAtom w r`.

## Main results

* `Papers.arxiv_2303_09353.theorem_atom_correctness`: Theorem 3 (`thm:Atom-correctness`).
* `Papers.arxiv_2303_09353.eval_bvComparatorCircuit_ket`: correctness of `bvComparatorCircuit`.
* `Papers.arxiv_2303_09353.theorem_bv_atom_circuit_correctness`: end-to-end atom circuit
  correctness on `BVExpr` arithmetic + comparator + relation extraction.
-/

public section

namespace Papers.arxiv_2303_09353

open Cslib.Quantum

/-! ### Comparator Specification and 6-Case Atom Circuit (Theorem 3, `main.tex:419-439`) -/

/-- Output specification of the quantum bit-vector comparator (`main.tex:419-429`):
`(O₁, O₂) = (0, 1)` if `a < b`, `(1, 0)` if `a > b`, `(0, 0)` if `a = b`; `(1, 1)` never occurs. -/
def ComparatorSpec {w : ℕ} (a b : BitVec w) (o₁ o₂ : Bool) : Prop :=
  (o₁ = true ↔ b.toNat < a.toNat) ∧ (o₂ = true ↔ a.toNat < b.toNat)

/-- `(O₁, O₂) = (1, 1)` cannot occur under `ComparatorSpec`. -/
theorem comparatorSpec_not_both_true {w : ℕ} {a b : BitVec w} {o₁ o₂ : Bool}
    (h : ComparatorSpec a b o₁ o₂) : ¬(o₁ = true ∧ o₂ = true) := by
  rintro ⟨h1, h2⟩
  have hgt : b.toNat < a.toNat := h.1.mp h1
  have hlt : a.toNat < b.toNat := h.2.mp h2
  omega

/-- Equivalence of `ComparatorSpec` with the explicit 3-case table in `main.tex:422-428`. -/
theorem comparatorSpec_iff_cases {w : ℕ} (a b : BitVec w) (o₁ o₂ : Bool) :
    ComparatorSpec a b o₁ o₂ ↔
      (a.toNat < b.toNat → o₁ = false ∧ o₂ = true) ∧
      (b.toNat < a.toNat → o₁ = true ∧ o₂ = false) ∧
      (a = b → o₁ = false ∧ o₂ = false) := by
  constructor
  · intro h
    refine ⟨fun hlt => ?_, fun hgt => ?_, fun heq => ?_⟩
    · exact ⟨Bool.eq_false_iff.mpr fun h1 => by have := h.1.mp h1; omega, h.2.mpr hlt⟩
    · exact ⟨h.1.mpr hgt, Bool.eq_false_iff.mpr fun h2 => by have := h.2.mp h2; omega⟩
    · subst heq
      exact ⟨Bool.eq_false_iff.mpr fun h1 => by have := h.1.mp h1; omega,
        Bool.eq_false_iff.mpr fun h2 => by have := h.2.mp h2; omega⟩
  · rintro ⟨hlt, hgt, heq⟩
    rcases lt_trichotomy a.toNat b.toNat with h1 | h2 | h3
    · obtain ⟨ho1, ho2⟩ := hlt h1
      constructor <;> simp [ho1, ho2, h1, Nat.not_lt.mpr (Nat.le_of_lt h1)]
    · have hab : a = b := BitVec.eq_of_toNat_eq h2
      obtain ⟨ho1, ho2⟩ := heq hab
      constructor <;> simp [ho1, ho2, h2]
    · obtain ⟨ho1, ho2⟩ := hgt h3
      constructor <;> simp [ho1, ho2, h3, Nat.not_lt.mpr (Nat.le_of_lt h3)]

/-- Quantum circuit constructing the `atom` output bit from comparator outputs `(o₁, o₂)` for
each of the six relations `▷ ∈ {<, >, =, ≥, ≤, ≠}` (`fig:atom_circuit` (a)–(f), `main.tex:431`).
Leaves `o₁` and `o₂` unchanged. -/
noncomputable def atomCircuit {N : ℕ} (op : CompOp) (o₁ o₂ atom : Fin N)
    (h₁₂ : o₁ ≠ o₂) (h₁a : o₁ ≠ atom) (h₂a : o₂ ≠ atom) : Circuit N :=
  match op with
  | .gt => [cnotGate o₁ atom h₁a]
  | .lt => [cnotGate o₂ atom h₂a]
  | .eq => [xGate o₁, xGate o₂, ccnotGate o₁ o₂ atom h₁₂ h₁a h₂a, xGate o₂, xGate o₁]
  | .ne =>
    [xGate atom, xGate o₁, xGate o₂, ccnotGate o₁ o₂ atom h₁₂ h₁a h₂a, xGate o₂, xGate o₁]
  | .le => [cnotGate o₁ atom h₁a, xGate atom]
  | .ge => [cnotGate o₂ atom h₂a, xGate atom]

/-- `atomCircuit` is self-inverse for every comparison operator `op`. -/
theorem isSelfInverse_atomCircuit {N : ℕ} (op : CompOp) (o₁ o₂ atom : Fin N)
    (h₁₂ : o₁ ≠ o₂) (h₁a : o₁ ≠ atom) (h₂a : o₂ ≠ atom) :
    IsSelfInverse (atomCircuit op o₁ o₂ atom h₁₂ h₁a h₂a) := by
  cases op with
  | gt => exact isSelfInverse_cnotGate _ _ _
  | lt => exact isSelfInverse_cnotGate _ _ _
  | eq =>
    unfold atomCircuit
    exact isSelfInverse_cons (xGate_mul_self _)
      (isSelfInverse_cons (xGate_mul_self _)
        (isSelfInverse_cons (ccnotGate_mul_self _ _ _ _ _ _)
          (isSelfInverse_cons (xGate_mul_self _) (isSelfInverse_xGate _))))
  | ne =>
    unfold atomCircuit
    exact isSelfInverse_cons (xGate_mul_self _)
      (isSelfInverse_cons (xGate_mul_self _)
        (isSelfInverse_cons (xGate_mul_self _)
          (isSelfInverse_cons (ccnotGate_mul_self _ _ _ _ _ _)
            (isSelfInverse_cons (xGate_mul_self _) (isSelfInverse_xGate _)))))
  | le =>
    exact isSelfInverse_cons (cnotGate_mul_self _ _ _) (isSelfInverse_xGate _)
  | ge =>
    exact isSelfInverse_cons (cnotGate_mul_self _ _ _) (isSelfInverse_xGate _)

/-- Exact computational-basis transition of `atomCircuit` under `ComparatorSpec`: updates only
`atom` to `op.eval a b`, preserving `o₁`, `o₂`, and every other wire. -/
theorem eval_atomCircuit_ket {N w : ℕ} (op : CompOp) (o₁ o₂ atom : Fin N)
    (h₁₂ : o₁ ≠ o₂) (h₁a : o₁ ≠ atom) (h₂a : o₂ ≠ atom)
    (a b : BitVec w) (x : Fin N → Bool)
    (hcmp : ComparatorSpec a b (x o₁) (x o₂)) (hatom : x atom = false) :
    Circuit.eval (atomCircuit op o₁ o₂ atom h₁₂ h₁a h₂a) (ket x) =
      ket (Function.update x atom (op.eval a b)) := by
  have ho1_eq : x o₁ = decide (b.toNat < a.toNat) := by
    cases h : x o₁
    · have hnot : ¬(b.toNat < a.toNat) := fun hlt => by
        have := hcmp.1.mpr hlt
        exact Bool.false_ne_true (h ▸ this)
      simp [hnot]
    · simp [hcmp.1.mp h]
  have ho2_eq : x o₂ = decide (a.toNat < b.toNat) := by
    cases h : x o₂
    · have hnot : ¬(a.toNat < b.toNat) := fun hlt => by
        have := hcmp.2.mpr hlt
        exact Bool.false_ne_true (h ▸ this)
      simp [hnot]
    · simp [hcmp.2.mp h]
  cases op with
  | gt =>
    unfold atomCircuit
    simp only [Circuit.eval_cons, Circuit.eval_nil, eval_cnotGate_ket, hatom, Bool.false_xor,
      ho1_eq, CompOp.eval_gt]
  | lt =>
    unfold atomCircuit
    simp only [Circuit.eval_cons, Circuit.eval_nil, eval_cnotGate_ket, hatom, Bool.false_xor,
      ho2_eq, CompOp.eval_lt]
  | eq =>
    unfold atomCircuit
    simp only [Circuit.eval_cons, Circuit.eval_nil, eval_xGate_ket, eval_ccnotGate_ket]
    congr 1
    funext u
    rcases eq_or_ne u o₁ with rfl | hu1
    · simp [h₁₂, h₁a]
    · rcases eq_or_ne u o₂ with rfl | hu2
      · simp [h₁₂.symm, h₂a]
      · rcases eq_or_ne u atom with rfl | hua
        · simp only [Function.update_of_ne (Ne.symm h₁a), Function.update_of_ne (Ne.symm h₂a),
            Function.update_self, Function.update_of_ne h₁₂, Function.update_of_ne h₁₂.symm,
            Function.update_of_ne h₁a, Function.update_of_ne h₂a, hatom, Bool.false_xor,
            ho1_eq, ho2_eq, CompOp.eval_eq]
          rcases lt_trichotomy a.toNat b.toNat with hlt | heq | hgt
          · have hne : a ≠ b := fun h => by subst h; omega
            simp [hlt, Nat.not_lt.mpr (Nat.le_of_lt hlt), hne]
          · have hab : a = b := BitVec.eq_of_toNat_eq heq
            simp [hab]
          · have hne : a ≠ b := fun h => by subst h; omega
            simp [hgt, Nat.not_lt.mpr (Nat.le_of_lt hgt), hne]
        · simp [hu1, hu2, hua]
  | ne =>
    unfold atomCircuit
    simp only [Circuit.eval_cons, Circuit.eval_nil, eval_xGate_ket, eval_ccnotGate_ket]
    congr 1
    funext u
    rcases eq_or_ne u o₁ with rfl | hu1
    · simp [h₁₂, h₁a]
    · rcases eq_or_ne u o₂ with rfl | hu2
      · simp [h₁₂.symm, h₂a]
      · rcases eq_or_ne u atom with rfl | hua
        · simp only [Function.update_of_ne (Ne.symm h₁a), Function.update_of_ne (Ne.symm h₂a),
            Function.update_self, Function.update_of_ne h₁₂, Function.update_of_ne h₁₂.symm,
            Function.update_of_ne h₁a, Function.update_of_ne h₂a, hatom, Bool.not_false,
            ho1_eq, ho2_eq, CompOp.eval_ne]
          rcases lt_trichotomy a.toNat b.toNat with hlt | heq | hgt
          · have hne : a ≠ b := fun h => by subst h; omega
            simp [hlt, Nat.not_lt.mpr (Nat.le_of_lt hlt), hne]
          · have hab : a = b := BitVec.eq_of_toNat_eq heq
            simp [hab]
          · have hne : a ≠ b := fun h => by subst h; omega
            simp [hgt, Nat.not_lt.mpr (Nat.le_of_lt hgt), hne]
        · simp [hu1, hu2, hua]
  | le =>
    unfold atomCircuit
    simp only [Circuit.eval_cons, Circuit.eval_nil, eval_cnotGate_ket, eval_xGate_ket]
    congr 1
    funext u
    rcases eq_or_ne u atom with rfl | hua
    · simp only [Function.update_self, hatom, Bool.false_xor, ho1_eq, CompOp.eval_le]
      by_cases h : a.toNat ≤ b.toNat
      · simp [h, Nat.not_lt.mpr h]
      · have hlt : b.toNat < a.toNat := by omega
        simp [h, hlt]
    · simp [hua]
  | ge =>
    unfold atomCircuit
    simp only [Circuit.eval_cons, Circuit.eval_nil, eval_cnotGate_ket, eval_xGate_ket]
    congr 1
    funext u
    rcases eq_or_ne u atom with rfl | hua
    · simp only [Function.update_self, hatom, Bool.false_xor, ho2_eq, CompOp.eval_ge]
      by_cases h : b.toNat ≤ a.toNat
      · simp [h, Nat.not_lt.mpr h]
      · have hlt : a.toNat < b.toNat := by omega
        simp [h, hlt]
    · simp [hua]

/-- **Theorem 3 (`thm:Atom-correctness`, `main.tex:433-435`): Atom Correctness.**
For each atom `E₁ ▷ E₂` (`op : CompOp`, values `a, b : BitVec w`) and comparator output qubits
`(o₁, o₂)` satisfying `ComparatorSpec a b (x o₁) (x o₂)`, running `atomCircuit` with target bit
`atom` initialized to `0` produces a basis state `|x'⟩` satisfying
`x' atom = true ↔ op.eval a b = true`, while preserving `o₁`, `o₂`, and all other qubits. -/
theorem theorem_atom_correctness {N w : ℕ} (op : CompOp) (o₁ o₂ atom : Fin N)
    (h₁₂ : o₁ ≠ o₂) (h₁a : o₁ ≠ atom) (h₂a : o₂ ≠ atom)
    (a b : BitVec w) (x : Fin N → Bool)
    (hcmp : ComparatorSpec a b (x o₁) (x o₂)) (hatom : x atom = false) :
    ∃ x' : Fin N → Bool,
      Circuit.eval (atomCircuit op o₁ o₂ atom h₁₂ h₁a h₂a) (ket x) = ket x' ∧
      (x' atom = true ↔ op.eval a b = true) ∧
      (∀ u : Fin N, u ≠ atom → x' u = x u) := by
  refine ⟨Function.update x atom (op.eval a b),
    eval_atomCircuit_ket op o₁ o₂ atom h₁₂ h₁a h₂a a b x hcmp hatom, ?_, ?_⟩
  · rw [Function.update_self]
  · intro u hu
    exact Function.update_of_ne hu _ _

/-! ### Concrete `w`-Bit Quantum Comparator Circuit (MSB-to-LSB, Oliveira–Ramos Style) -/

/-- Work-qubit count for `bvComparatorCircuit` on width `w`: `w` prefix-equality internal ancillas
plus `2` reusable scratch ancillas `g, l`. -/
@[expose] def bvComparatorWorkCount (w : ℕ) : ℕ := w + 2

/-- Single MSB-to-LSB comparator bit cell: records `eqAnc := ¬o₁ ∧ ¬o₂`, computes
`g := a_i ∧ ¬b_i` and `l := ¬a_i ∧ b_i`, updates `o₁ ⊕= eqAnc ∧ g` and `o₂ ⊕= eqAnc ∧ l`,
and uncomputes `l, g` back to `0`. -/
private noncomputable def cmpBitCell {N : ℕ}
    (ai bi o₁ o₂ eqAnc gAnc lAnc : Fin N)
    (hab : ai ≠ bi)
    (ho₁₂ : o₁ ≠ o₂)
    (h1e : o₁ ≠ eqAnc) (h2e : o₂ ≠ eqAnc)
    (hag : ai ≠ gAnc) (hbg : bi ≠ gAnc)
    (hal : ai ≠ lAnc) (hbl : bi ≠ lAnc)
    (heg : eqAnc ≠ gAnc) (hel : eqAnc ≠ lAnc)
    (heo₁ : eqAnc ≠ o₁) (heo₂ : eqAnc ≠ o₂)
    (hgo₁ : gAnc ≠ o₁) (hlo₂ : lAnc ≠ o₂) : Circuit N :=
  let eqComp := [xGate o₁, xGate o₂, ccnotGate o₁ o₂ eqAnc ho₁₂ h1e h2e, xGate o₂, xGate o₁]
  let gComp := [xGate bi, ccnotGate ai bi gAnc hab hag hbg, xGate bi]
  let lComp := [xGate ai, ccnotGate ai bi lAnc hab hal hbl, xGate ai]
  eqComp ++ gComp ++ lComp ++
  [ccnotGate eqAnc gAnc o₁ heg heo₁ hgo₁,
   ccnotGate eqAnc lAnc o₂ hel heo₂ hlo₂] ++
  lComp ++ gComp

private theorem isSelfInverse_cmpBitCell {N : ℕ}
    (ai bi o₁ o₂ eqAnc gAnc lAnc : Fin N)
    (hab : ai ≠ bi) (ho₁₂ : o₁ ≠ o₂)
    (h1e : o₁ ≠ eqAnc) (h2e : o₂ ≠ eqAnc)
    (hag : ai ≠ gAnc) (hbg : bi ≠ gAnc)
    (hal : ai ≠ lAnc) (hbl : bi ≠ lAnc)
    (heg : eqAnc ≠ gAnc) (hel : eqAnc ≠ lAnc)
    (heo₁ : eqAnc ≠ o₁) (heo₂ : eqAnc ≠ o₂)
    (hgo₁ : gAnc ≠ o₁) (hlo₂ : lAnc ≠ o₂) :
    IsSelfInverse (cmpBitCell ai bi o₁ o₂ eqAnc gAnc lAnc hab ho₁₂ h1e h2e
      hag hbg hal hbl heg hel heo₁ heo₂ hgo₁ hlo₂) := by
  unfold cmpBitCell
  have hEq : IsSelfInverse
      [xGate o₁, xGate o₂, ccnotGate o₁ o₂ eqAnc ho₁₂ h1e h2e, xGate o₂, xGate o₁] :=
    isSelfInverse_cons (xGate_mul_self _)
      (isSelfInverse_cons (xGate_mul_self _)
        (isSelfInverse_cons (ccnotGate_mul_self _ _ _ _ _ _)
          (isSelfInverse_cons (xGate_mul_self _) (isSelfInverse_xGate _))))
  have hG : IsSelfInverse [xGate bi, ccnotGate ai bi gAnc hab hag hbg, xGate bi] :=
    isSelfInverse_cons (xGate_mul_self _)
      (isSelfInverse_cons (ccnotGate_mul_self _ _ _ _ _ _) (isSelfInverse_xGate _))
  have hL : IsSelfInverse [xGate ai, ccnotGate ai bi lAnc hab hal hbl, xGate ai] :=
    isSelfInverse_cons (xGate_mul_self _)
      (isSelfInverse_cons (ccnotGate_mul_self _ _ _ _ _ _) (isSelfInverse_xGate _))
  have hUpd : IsSelfInverse
      [ccnotGate eqAnc gAnc o₁ heg heo₁ hgo₁, ccnotGate eqAnc lAnc o₂ hel heo₂ hlo₂] :=
    isSelfInverse_cons (ccnotGate_mul_self _ _ _ _ _ _) (isSelfInverse_ccnotGate _ _ _ _ _ _)
  exact isSelfInverse_append
    (isSelfInverse_append
      (isSelfInverse_append (isSelfInverse_append (isSelfInverse_append hEq hG) hL) hUpd) hL) hG

private theorem eval_norGadget_ket {N : ℕ} (u₁ u₂ t : Fin N)
    (h₁₂ : u₁ ≠ u₂) (h₁t : u₁ ≠ t) (h₂t : u₂ ≠ t) (z : Fin N → Bool) (ht : z t = false) :
    Circuit.eval [xGate u₁, xGate u₂, ccnotGate u₁ u₂ t h₁₂ h₁t h₂t, xGate u₂, xGate u₁] (ket z) =
      ket (Function.update z t (!z u₁ && !z u₂)) := by
  simp only [Circuit.eval_cons, Circuit.eval_nil, eval_xGate_ket, eval_ccnotGate_ket]
  congr 1
  funext w
  rcases eq_or_ne w u₁ with rfl | hw1
  · simp [h₁₂, h₁t]
  · rcases eq_or_ne w u₂ with rfl | hw2
    · simp [h₁₂.symm, h₂t]
    · rcases eq_or_ne w t with rfl | hwt
      · simp [h₁₂, h₁₂.symm, h₁t, h₁t.symm, h₂t, h₂t.symm, ht]
      · simp [hw1, hw2, hwt]

private theorem eval_gtBitGadget_ket {N : ℕ} (a b t : Fin N)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (z : Fin N → Bool) :
    Circuit.eval [xGate b, ccnotGate a b t hab hat hbt, xGate b] (ket z) =
      ket (Function.update z t (z t ^^ (z a && !z b))) := by
  simp only [Circuit.eval_cons, Circuit.eval_nil, eval_xGate_ket, eval_ccnotGate_ket]
  congr 1
  funext w
  rcases eq_or_ne w b with rfl | hwb
  · simp [hbt]
  · rcases eq_or_ne w t with rfl | hwt
    · simp [hab, hbt, hbt.symm]
    · simp [hwb, hwt]

private theorem eval_ltBitGadget_ket {N : ℕ} (a b t : Fin N)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (z : Fin N → Bool) :
    Circuit.eval [xGate a, ccnotGate a b t hab hat hbt, xGate a] (ket z) =
      ket (Function.update z t (z t ^^ (!z a && z b))) := by
  simp only [Circuit.eval_cons, Circuit.eval_nil, eval_xGate_ket, eval_ccnotGate_ket]
  congr 1
  funext w
  rcases eq_or_ne w a with rfl | hwa
  · simp [hat]
  · rcases eq_or_ne w t with rfl | hwt
    · simp [hab.symm, hat, hat.symm]
    · simp [hwa, hwt]

private theorem eval_cmpBitCell_ket {N : ℕ}
    (ai bi o₁ o₂ eqAnc gAnc lAnc : Fin N)
    (hab : ai ≠ bi) (ho₁₂ : o₁ ≠ o₂)
    (hao₁ : ai ≠ o₁) (hao₂ : ai ≠ o₂) (hbo₁ : bi ≠ o₁) (hbo₂ : bi ≠ o₂)
    (hae : ai ≠ eqAnc) (hbe : bi ≠ eqAnc)
    (h1e : o₁ ≠ eqAnc) (h2e : o₂ ≠ eqAnc)
    (hag : ai ≠ gAnc) (hbg : bi ≠ gAnc)
    (hal : ai ≠ lAnc) (hbl : bi ≠ lAnc)
    (heg : eqAnc ≠ gAnc) (hel : eqAnc ≠ lAnc) (hgl : gAnc ≠ lAnc)
    (hgo₁ : gAnc ≠ o₁) (hgo₂ : gAnc ≠ o₂) (hlo₁ : lAnc ≠ o₁) (hlo₂ : lAnc ≠ o₂)
    (z : Fin N → Bool)
    (heq0 : z eqAnc = false) (hg0 : z gAnc = false) (hl0 : z lAnc = false) :
    let e := !z o₁ && !z o₂
    let o₁' := z o₁ ^^ (e && (z ai && !z bi))
    let o₂' := z o₂ ^^ (e && (!z ai && z bi))
    Circuit.eval (cmpBitCell ai bi o₁ o₂ eqAnc gAnc lAnc hab ho₁₂ h1e h2e
      hag hbg hal hbl heg hel h1e.symm h2e.symm hgo₁ hlo₂) (ket z) =
      ket (Function.update (Function.update (Function.update z eqAnc e) o₁ o₁') o₂ o₂') := by
  dsimp only
  set e := !z o₁ && !z o₂
  set g := z ai && !z bi
  set l := !z ai && z bi
  set z₁ := Function.update z eqAnc e
  set z₂ := Function.update z₁ gAnc g
  set z₃ := Function.update z₂ lAnc l
  set o₁' := z o₁ ^^ (e && g)
  set o₂' := z o₂ ^^ (e && l)
  set z₄ := Function.update (Function.update z₃ o₁ o₁') o₂ o₂'
  set z₅ := Function.update z₄ lAnc false
  set z₆ := Function.update z₅ gAnc false
  have h1 : Circuit.eval
      [xGate o₁, xGate o₂, ccnotGate o₁ o₂ eqAnc ho₁₂ h1e h2e, xGate o₂, xGate o₁] (ket z) =
      ket z₁ :=
    eval_norGadget_ket o₁ o₂ eqAnc ho₁₂ h1e h2e z heq0
  have h2 : Circuit.eval
      [xGate bi, ccnotGate ai bi gAnc hab hag hbg, xGate bi] (ket z₁) = ket z₂ := by
    rw [eval_gtBitGadget_ket ai bi gAnc hab hag hbg z₁]
    congr 1; funext u
    rcases eq_or_ne u gAnc with rfl | hu
    · simp [z₁, z₂, heg.symm, hae, hbe, hg0, g]
    · simp [z₂, hu]
  have h3 : Circuit.eval
      [xGate ai, ccnotGate ai bi lAnc hab hal hbl, xGate ai] (ket z₂) = ket z₃ := by
    rw [eval_ltBitGadget_ket ai bi lAnc hab hal hbl z₂]
    congr 1; funext u
    rcases eq_or_ne u lAnc with rfl | hu
    · simp [z₁, z₂, z₃, hel.symm, hgl.symm, hae, hbe, hag, hbg, hl0, l]
    · simp [z₃, hu]
  have h4 : Circuit.eval [ccnotGate eqAnc gAnc o₁ heg h1e.symm hgo₁,
      ccnotGate eqAnc lAnc o₂ hel h2e.symm hlo₂] (ket z₃) = ket z₄ := by
    simp only [Circuit.eval_cons, Circuit.eval_nil, eval_ccnotGate_ket]
    congr 1; funext u
    rcases eq_or_ne u o₂ with rfl | hu2
    · simp [z₁, z₂, z₃, z₄, ho₁₂.symm, h1e.symm, h2e, hgo₂.symm, hlo₁, hlo₂.symm,
        heg, hel, hgl, o₂']
    · rcases eq_or_ne u o₁ with rfl | hu1
      · simp [z₁, z₂, z₃, z₄, hu2, h1e, hgo₁.symm, hlo₁.symm, heg, hel, hgl, o₁']
      · simp [z₄, hu2, hu1]
  have h5 : Circuit.eval
      [xGate ai, ccnotGate ai bi lAnc hab hal hbl, xGate ai] (ket z₄) = ket z₅ := by
    rw [eval_ltBitGadget_ket ai bi lAnc hab hal hbl z₄]
    congr 1; funext u
    rcases eq_or_ne u lAnc with rfl | hu
    · simp [z₁, z₂, z₃, z₄, z₅, hao₁, hao₂, hbo₁, hbo₂, hae, hbe, hag, hbg, hal, hbl,
        hlo₁, hlo₂, l]
    · simp [z₅, hu]
  have h6 : Circuit.eval
      [xGate bi, ccnotGate ai bi gAnc hab hag hbg, xGate bi] (ket z₅) = ket z₆ := by
    rw [eval_gtBitGadget_ket ai bi gAnc hab hag hbg z₅]
    congr 1; funext u
    rcases eq_or_ne u gAnc with rfl | hu
    · simp [z₁, z₂, z₃, z₄, z₅, z₆, hao₁, hao₂, hbo₁, hbo₂, hae, hbe, hag, hbg, hal, hbl,
        hgo₁, hgo₂, hgl, g]
    · simp [z₆, hu]
  unfold cmpBitCell
  rw [Circuit.eval_append, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_append, h1, h2, h3, h4, h5, h6]
  congr 1
  funext u
  rcases eq_or_ne u o₂ with rfl | hu2
  · simp [z₆, z₅, z₄, hgo₂.symm, hlo₂.symm]
  · rcases eq_or_ne u o₁ with rfl | hu1
    · simp [z₆, z₅, z₄, hu2, hgo₁.symm, hlo₁.symm]
    · rcases eq_or_ne u eqAnc with rfl | hue
      · simp [z₆, z₅, z₄, z₃, z₂, z₁, hu2, hu1, heg, hel]
      · rcases eq_or_ne u gAnc with rfl | hug
        · simp [z₆, z₁, hu2, hu1, hue, hg0]
        · rcases eq_or_ne u lAnc with rfl | hul
          · simp [z₆, z₅, z₁, hu2, hu1, hue, hug, hl0]
          · simp [z₆, z₅, z₄, z₃, z₂, z₁, hu2, hu1, hue, hug, hul]

/-- Concrete `w`-bit quantum comparator circuit (`fig:arithmetic-comparator` (b), `main.tex:419`).
Compares `aReg` and `bReg` from MSB down to LSB using only `X` and `CCNOT` gates, writing the
2-bit comparison result to `(o₁, o₂)` while preserving `aReg`, `bReg`, and all outside wires. -/
noncomputable def bvComparatorCircuit {N w : ℕ}
    (aReg bReg : Fin w ↪ Fin N) (o₁ o₂ : Fin N)
    (work : Fin (bvComparatorWorkCount w) ↪ Fin N)
    (hab : ∀ i j, aReg i ≠ bReg j)
    (ho₁₂ : o₁ ≠ o₂)
    (haw : ∀ i j, aReg i ≠ work j) (hbw : ∀ i j, bReg i ≠ work j)
    (ho₁w : ∀ j, o₁ ≠ work j) (ho₂w : ∀ j, o₂ ≠ work j) : Circuit N :=
  let eqAll : Fin w ↪ Fin N := sliceLeft work
  let scratch : Fin 2 ↪ Fin N := sliceRight work
  let gAnc : Fin N := scratch 0
  let lAnc : Fin N := scratch 1
  (List.finRange w).flatMap fun step =>
    let idx : Fin w := ⟨w - 1 - step.val, by omega⟩
    let eqAnc := eqAll step
    cmpBitCell (aReg idx) (bReg idx) o₁ o₂ eqAnc gAnc lAnc
      (hab idx idx) ho₁₂
      (ho₁w _) (ho₂w _)
      (haw idx _) (hbw idx _)
      (haw idx _) (hbw idx _)
      (sliceLeft_ne_sliceRight work step 0)
      (sliceLeft_ne_sliceRight work step 1)
      (ho₁w _).symm (ho₂w _).symm
      (ho₁w _).symm (ho₂w _).symm

/-- `bvComparatorCircuit` is self-inverse (built purely from `X` and `CCNOT` gates). -/
theorem isSelfInverse_bvComparatorCircuit {N w : ℕ}
    (aReg bReg : Fin w ↪ Fin N) (o₁ o₂ : Fin N)
    (work : Fin (bvComparatorWorkCount w) ↪ Fin N)
    (hab : ∀ i j, aReg i ≠ bReg j)
    (ho₁₂ : o₁ ≠ o₂)
    (haw : ∀ i j, aReg i ≠ work j) (hbw : ∀ i j, bReg i ≠ work j)
    (ho₁w : ∀ j, o₁ ≠ work j) (ho₂w : ∀ j, o₂ ≠ work j) :
    IsSelfInverse (bvComparatorCircuit aReg bReg o₁ o₂ work hab ho₁₂ haw hbw ho₁w ho₂w) :=
  isSelfInverse_flatMap fun _ _ =>
    isSelfInverse_cmpBitCell _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

private theorem div_pow_step {w : ℕ} (v : BitVec w) (j : ℕ) (hj : j < w) :
    v.toNat / 2 ^ j = 2 * (v.toNat / 2 ^ (j + 1)) + if v[j] then 1 else 0 := by
  have h1 : v.toNat / 2 ^ (j + 1) = (v.toNat / 2 ^ j) / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [h1]
  have hbit : v[j] = v.toNat.testBit j := by
    rw [← BitVec.getLsbD_eq_getElem hj]
    rfl
  rw [hbit, Nat.testBit_eq_decide_div_mod_eq]
  have hmod := Nat.div_add_mod (v.toNat / 2 ^ j) 2
  have hlt : (v.toNat / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases h : (v.toNat / 2 ^ j) % 2 = 1
  · simp [h]; omega
  · simp [h]; omega

/-- **Correctness of `bvComparatorCircuit`**: on any basis state `|x⟩` with `o₁, o₂` and `work`
initialized to `0`, `bvComparatorCircuit` produces `(y o₁, y o₂)` satisfying
`ComparatorSpec (readBV x aReg) (readBV x bReg) (y o₁) (y o₂)` while preserving `aReg`, `bReg`,
and every wire outside `{o₁, o₂} ∪ work`. -/
theorem eval_bvComparatorCircuit_ket {N w : ℕ}
    (aReg bReg : Fin w ↪ Fin N) (o₁ o₂ : Fin N)
    (work : Fin (bvComparatorWorkCount w) ↪ Fin N)
    (hab : ∀ i j, aReg i ≠ bReg j)
    (ho₁₂ : o₁ ≠ o₂)
    (hao₁ : ∀ i, aReg i ≠ o₁) (hao₂ : ∀ i, aReg i ≠ o₂)
    (hbo₁ : ∀ i, bReg i ≠ o₁) (hbo₂ : ∀ i, bReg i ≠ o₂)
    (haw : ∀ i j, aReg i ≠ work j) (hbw : ∀ i j, bReg i ≠ work j)
    (ho₁w : ∀ j, o₁ ≠ work j) (ho₂w : ∀ j, o₂ ≠ work j)
    (x : Fin N → Bool)
    (ho₁ : x o₁ = false) (ho₂ : x o₂ = false)
    (hwork : ∀ j : Fin (bvComparatorWorkCount w), x (work j) = false) :
    ∃ y : Fin N → Bool,
      Circuit.eval (bvComparatorCircuit aReg bReg o₁ o₂ work hab ho₁₂ haw hbw ho₁w ho₂w)
        (ket x) = ket y ∧
      ComparatorSpec (readBV x aReg) (readBV x bReg) (y o₁) (y o₂) ∧
      (∀ u : Fin N, u ≠ o₁ → u ≠ o₂ →
        (∀ j : Fin (bvComparatorWorkCount w), u ≠ work j) → y u = x u) := by
  let eqAll : Fin w ↪ Fin N := sliceLeft work
  let scratch : Fin 2 ↪ Fin N := sliceRight work
  let gAnc : Fin N := scratch 0
  let lAnc : Fin N := scratch 1
  have hgl : gAnc ≠ lAnc := fun h => by
    have := scratch.injective h
    exact absurd this (by decide)
  set a := readBV x aReg
  set b := readBV x bReg
  let stepFn : Fin w → Circuit N := fun step =>
    let idx : Fin w := ⟨w - 1 - step.val, by omega⟩
    let eqAnc := eqAll step
    cmpBitCell (aReg idx) (bReg idx) o₁ o₂ eqAnc gAnc lAnc
      (hab idx idx) ho₁₂
      (ho₁w _) (ho₂w _)
      (haw idx _) (hbw idx _)
      (haw idx _) (hbw idx _)
      (sliceLeft_ne_sliceRight work step 0)
      (sliceLeft_ne_sliceRight work step 1)
      (ho₁w _).symm (ho₂w _).symm
      (ho₁w _).symm (ho₂w _).symm
  have hsteps : ∀ (k : ℕ) (hk : k ≤ w),
      ∃ y : Fin N → Bool,
        Circuit.eval (((List.finRange w).take k).flatMap stepFn) (ket x) = ket y ∧
        (y o₁ = true ↔ b.toNat / 2 ^ (w - k) < a.toNat / 2 ^ (w - k)) ∧
        (y o₂ = true ↔ a.toNat / 2 ^ (w - k) < b.toNat / 2 ^ (w - k)) ∧
        (∀ s : Fin w, k ≤ s.val → y (eqAll s) = false) ∧
        y gAnc = false ∧ y lAnc = false ∧
        (∀ u : Fin N, u ≠ o₁ → u ≠ o₂ →
          (∀ j : Fin (bvComparatorWorkCount w), u ≠ work j) → y u = x u) := by
    intro k hk
    induction k with
    | zero =>
      have ha0 : a.toNat / 2 ^ w = 0 := Nat.div_eq_of_lt a.isLt
      have hb0 : b.toNat / 2 ^ w = 0 := Nat.div_eq_of_lt b.isLt
      refine ⟨x, by simp, ?_, ?_, fun _ _ => hwork _, hwork _, hwork _, fun _ _ _ _ => rfl⟩
      · simp [ho₁, ha0, hb0]
      · simp [ho₂, ha0, hb0]
    | succ k ih =>
      obtain ⟨y, hy_eval, hy_o1, hy_o2, hy_eq, hy_g, hy_l, hy_out⟩ := ih (by omega)
      let step : Fin w := ⟨k, hk⟩
      let idx : Fin w := ⟨w - 1 - k, by omega⟩
      have hstep_val : step.val = k := rfl
      have htake : (List.finRange w).take (k + 1) = (List.finRange w).take k ++ [step] :=
        list_take_finRange_succ hk
      have hy_ai : y (aReg idx) = a[idx.val] := by
        rw [hy_out (aReg idx) (hao₁ idx) (hao₂ idx) (fun j => haw idx j), readBV_getElem]
      have hy_bi : y (bReg idx) = b[idx.val] := by
        rw [hy_out (bReg idx) (hbo₁ idx) (hbo₂ idx) (fun j => hbw idx j), readBV_getElem]
      have hcell := eval_cmpBitCell_ket (aReg idx) (bReg idx) o₁ o₂ (eqAll step) gAnc lAnc
        (hab idx idx) ho₁₂ (hao₁ idx) (hao₂ idx) (hbo₁ idx) (hbo₂ idx)
        (haw idx _) (hbw idx _) (ho₁w _) (ho₂w _)
        (haw idx _) (hbw idx _) (haw idx _) (hbw idx _)
        (sliceLeft_ne_sliceRight work step 0) (sliceLeft_ne_sliceRight work step 1) hgl
        (ho₁w _).symm (ho₂w _).symm (ho₁w _).symm (ho₂w _).symm
        y (hy_eq step le_rfl) hy_g hy_l
      set e := !y o₁ && !y o₂
      set o₁' := y o₁ ^^ (e && (y (aReg idx) && !y (bReg idx)))
      set o₂' := y o₂ ^^ (e && (!y (aReg idx) && y (bReg idx)))
      let y' := Function.update (Function.update (Function.update y (eqAll step) e) o₁ o₁') o₂ o₂'
      have hpow : w - k = (w - (k + 1)) + 1 := by omega
      have hidx_val : idx.val = w - (k + 1) := by simp [idx]; omega
      have ha_step : a.toNat / 2 ^ (w - (k + 1)) =
          2 * (a.toNat / 2 ^ (w - k)) + if a[idx.val] then 1 else 0 := by
        rw [hpow, ← hidx_val]
        exact div_pow_step a idx.val idx.isLt
      have hb_step : b.toNat / 2 ^ (w - (k + 1)) =
          2 * (b.toNat / 2 ^ (w - k)) + if b[idx.val] then 1 else 0 := by
        rw [hpow, ← hidx_val]
        exact div_pow_step b idx.val idx.isLt
      refine ⟨y', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [htake, List.flatMap_append, List.flatMap_singleton, Circuit.eval_append, hy_eval]
        exact hcell
      · have hy'_o1 : y' o₁ = o₁' := by simp [y', ho₁₂]
        rw [hy'_o1, ha_step, hb_step]
        simp only [o₁', e, hy_ai, hy_bi]
        cases h1 : y o₁ <;> cases h2 : y o₂
        · have hnot1 : ¬(b.toNat / 2 ^ (w - k) < a.toNat / 2 ^ (w - k)) := by
            intro h; exact Bool.false_ne_true (h1 ▸ hy_o1.mpr h)
          have hnot2 : ¬(a.toNat / 2 ^ (w - k) < b.toNat / 2 ^ (w - k)) := by
            intro h; exact Bool.false_ne_true (h2 ▸ hy_o2.mpr h)
          have heq : a.toNat / 2 ^ (w - k) = b.toNat / 2 ^ (w - k) := by omega
          cases ha : a[idx.val] <;> cases hb : b[idx.val] <;> simp [heq]
        · have hlt : a.toNat / 2 ^ (w - k) < b.toNat / 2 ^ (w - k) := hy_o2.mp h2
          cases ha : a[idx.val] <;> cases hb : b[idx.val] <;> simp <;> omega
        · have hgt : b.toNat / 2 ^ (w - k) < a.toNat / 2 ^ (w - k) := hy_o1.mp h1
          cases ha : a[idx.val] <;> cases hb : b[idx.val] <;> simp <;> omega
        · exfalso
          have hgt := hy_o1.mp h1
          have hlt := hy_o2.mp h2
          omega
      · have hy'_o2 : y' o₂ = o₂' := by simp [y']
        rw [hy'_o2, ha_step, hb_step]
        simp only [o₂', e, hy_ai, hy_bi]
        cases h1 : y o₁ <;> cases h2 : y o₂
        · have hnot1 : ¬(b.toNat / 2 ^ (w - k) < a.toNat / 2 ^ (w - k)) := by
            intro h; exact Bool.false_ne_true (h1 ▸ hy_o1.mpr h)
          have hnot2 : ¬(a.toNat / 2 ^ (w - k) < b.toNat / 2 ^ (w - k)) := by
            intro h; exact Bool.false_ne_true (h2 ▸ hy_o2.mpr h)
          have heq : a.toNat / 2 ^ (w - k) = b.toNat / 2 ^ (w - k) := by omega
          cases ha : a[idx.val] <;> cases hb : b[idx.val] <;> simp [heq]
        · have hlt : a.toNat / 2 ^ (w - k) < b.toNat / 2 ^ (w - k) := hy_o2.mp h2
          cases ha : a[idx.val] <;> cases hb : b[idx.val] <;> simp <;> omega
        · have hgt : b.toNat / 2 ^ (w - k) < a.toNat / 2 ^ (w - k) := hy_o1.mp h1
          cases ha : a[idx.val] <;> cases hb : b[idx.val] <;> simp <;> omega
        · exfalso
          have hgt := hy_o1.mp h1
          have hlt := hy_o2.mp h2
          omega
      · intro s hs
        have hne : eqAll s ≠ eqAll step := fun h => by
          have := congrArg Fin.val (eqAll.injective h); simp [step] at this; omega
        have hne2 : eqAll s ≠ o₂ := (ho₂w _).symm
        have hne1 : eqAll s ≠ o₁ := (ho₁w _).symm
        change Function.update (Function.update (Function.update y (eqAll step) e) o₁ o₁')
          o₂ o₂' (eqAll s) = false
        rw [Function.update_of_ne hne2, Function.update_of_ne hne1, Function.update_of_ne hne]
        exact hy_eq s (by omega)
      · have hg2 : gAnc ≠ o₂ := (ho₂w _).symm
        have hg1 : gAnc ≠ o₁ := (ho₁w _).symm
        have hge : gAnc ≠ eqAll step := (sliceLeft_ne_sliceRight work step 0).symm
        change Function.update (Function.update (Function.update y (eqAll step) e) o₁ o₁')
          o₂ o₂' gAnc = false
        rw [Function.update_of_ne hg2, Function.update_of_ne hg1, Function.update_of_ne hge]
        exact hy_g
      · have hl2 : lAnc ≠ o₂ := (ho₂w _).symm
        have hl1 : lAnc ≠ o₁ := (ho₁w _).symm
        have hle : lAnc ≠ eqAll step := (sliceLeft_ne_sliceRight work step 1).symm
        change Function.update (Function.update (Function.update y (eqAll step) e) o₁ o₁')
          o₂ o₂' lAnc = false
        rw [Function.update_of_ne hl2, Function.update_of_ne hl1, Function.update_of_ne hle]
        exact hy_l
      · intro u hu1 hu2 huw
        have hue : u ≠ eqAll step := huw _
        change Function.update (Function.update (Function.update y (eqAll step) e) o₁ o₁')
          o₂ o₂' u = x u
        rw [Function.update_of_ne hu2, Function.update_of_ne hu1, Function.update_of_ne hue]
        exact hy_out u hu1 hu2 huw
  obtain ⟨y, hev, ho1', ho2', _, _, _, hrest⟩ := hsteps w le_rfl
  have htake : (List.finRange w).take w = List.finRange w := List.take_of_length_le (by simp)
  rw [htake] at hev
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one] at ho1' ho2'
  exact ⟨y, hev, ⟨ho1', ho2'⟩, hrest⟩

/-! ### End-to-End Concrete $\mathcal{BV}$ Atom Circuit -/

/-- Work-qubit count for evaluating a complete `BVAtom w r` (`lhs`, `rhs`, comparator outputs,
and comparator ancillas). -/
@[expose] def BVAtom.workCount {w r : ℕ} (atom : BVAtom w r) : ℕ :=
  w + (w + (atom.lhs.workCount + (atom.rhs.workCount + (2 + bvComparatorWorkCount w))))

/-- End-to-end quantum Theory Circuit for a single `BVAtom w r` (`E₁ ▷ E₂`): evaluates `E₁` and
`E₂` via `bvExprCircuit`, runs `bvComparatorCircuit` to obtain `(O₁, O₂)`, and applies
`atomCircuit` to compute the `atom` qubit. -/
noncomputable def bvAtomCircuit {N w r : ℕ} (atom : BVAtom w r)
    (bvVarWire : Fin r × Fin w ↪ Fin N)
    (atomWire : Fin N)
    (work : Fin atom.workCount ↪ Fin N)
    (hvw : ∀ p j, bvVarWire p ≠ work j)
    (haw : ∀ j, atomWire ≠ work j) : Circuit N :=
  let out₁ : Fin w ↪ Fin N := sliceLeft work
  let s₁ := sliceRight work
  let out₂ : Fin w ↪ Fin N := sliceLeft s₁
  let s₂ := sliceRight s₁
  let w₁ : Fin atom.lhs.workCount ↪ Fin N := sliceLeft s₂
  let s₃ := sliceRight s₂
  let w₂ : Fin atom.rhs.workCount ↪ Fin N := sliceLeft s₃
  let s₄ := sliceRight s₃
  let cmpOut : Fin 2 ↪ Fin N := sliceLeft s₄
  let cmpWork : Fin (bvComparatorWorkCount w) ↪ Fin N := sliceRight s₄
  let o₁ := cmpOut 0
  let o₂ := cmpOut 1
  let c₁ := bvExprCircuit atom.lhs bvVarWire out₁ w₁
    (fun p _ => hvw p _) (fun p _ => hvw p _)
    (fun _ _ => sliceLeft_ne_sliceRight work _ _)
  let c₂ := bvExprCircuit atom.rhs bvVarWire out₂ w₂
    (fun p _ => hvw p _) (fun p _ => hvw p _)
    (fun _ _ => sliceLeft_ne_sliceRight s₁ _ _)
  let cCmp := bvComparatorCircuit out₁ out₂ o₁ o₂ cmpWork
    (fun _ _ => sliceLeft_ne_sliceRight work _ _)
    (fun h => absurd (cmpOut.injective h) (by decide))
    (fun _ _ => sliceLeft_ne_sliceRight work _ _)
    (fun _ _ => sliceLeft_ne_sliceRight s₁ _ _)
    (fun j => sliceLeft_ne_sliceRight s₄ 0 j)
    (fun j => sliceLeft_ne_sliceRight s₄ 1 j)
  let cAtom := atomCircuit atom.op o₁ o₂ atomWire
    (fun h => absurd (cmpOut.injective h) (by decide))
    (haw _).symm (haw _).symm
  c₁ ++ c₂ ++ cCmp ++ cAtom

/-- `bvAtomCircuit` is self-inverse (uses only `X`, `CNOT`, `CCNOT`). -/
theorem isSelfInverse_bvAtomCircuit {N w r : ℕ} (atom : BVAtom w r)
    (bvVarWire : Fin r × Fin w ↪ Fin N) (atomWire : Fin N)
    (work : Fin atom.workCount ↪ Fin N)
    (hvw : ∀ p j, bvVarWire p ≠ work j)
    (haw : ∀ j, atomWire ≠ work j) :
    IsSelfInverse (bvAtomCircuit atom bvVarWire atomWire work hvw haw) := by
  unfold bvAtomCircuit
  exact isSelfInverse_append
    (isSelfInverse_append
      (isSelfInverse_append
        (isSelfInverse_bvExprCircuit _ _ _ _ _ _ _)
        (isSelfInverse_bvExprCircuit _ _ _ _ _ _ _))
      (isSelfInverse_bvComparatorCircuit _ _ _ _ _ _ _ _ _ _ _))
    (isSelfInverse_atomCircuit _ _ _ _ _ _ _)

/-- **End-to-End Theory Circuit Correctness (Section 3.2, Theorem 3)**:
Running `bvAtomCircuit` on any basis state `|x⟩` with `atomWire` and `work` initialized to `0`
computes `y atomWire = true ↔ atom.eval (fun i => readBV x (bvVarReg bvVarWire i)) = true`,
while leaving all bit-vector input variables and every wire outside `{atomWire} ∪ work`
completely unchanged. -/
theorem theorem_bv_atom_circuit_correctness {N w r : ℕ} (atom : BVAtom w r)
    (bvVarWire : Fin r × Fin w ↪ Fin N) (atomWire : Fin N)
    (work : Fin atom.workCount ↪ Fin N)
    (hvw : ∀ p j, bvVarWire p ≠ work j)
    (haw : ∀ j, atomWire ≠ work j)
    (x : Fin N → Bool)
    (hatom : x atomWire = false)
    (hwork : ∀ j : Fin atom.workCount, x (work j) = false) :
    ∃ y : Fin N → Bool,
      Circuit.eval (bvAtomCircuit atom bvVarWire atomWire work hvw haw) (ket x) = ket y ∧
      (y atomWire = true ↔ atom.eval (fun i => readBV x (bvVarReg bvVarWire i)) = true) ∧
      (∀ u : Fin N, u ≠ atomWire → (∀ j : Fin atom.workCount, u ≠ work j) → y u = x u) := by
  let out₁ : Fin w ↪ Fin N := sliceLeft work
  let s₁ := sliceRight work
  let out₂ : Fin w ↪ Fin N := sliceLeft s₁
  let s₂ := sliceRight s₁
  let w₁ : Fin atom.lhs.workCount ↪ Fin N := sliceLeft s₂
  let s₃ := sliceRight s₂
  let w₂ : Fin atom.rhs.workCount ↪ Fin N := sliceLeft s₃
  let s₄ := sliceRight s₃
  let cmpOut : Fin 2 ↪ Fin N := sliceLeft s₄
  let cmpWork : Fin (bvComparatorWorkCount w) ↪ Fin N := sliceRight s₄
  let o₁ := cmpOut 0
  let o₂ := cmpOut 1
  -- Stage 1: evaluate `atom.lhs` into `out₁`.
  obtain ⟨y₁, hy₁_eval, hy₁_bv, hy₁_rest⟩ :=
    eval_bvExprCircuit_ket atom.lhs bvVarWire out₁ w₁
      (fun p _ => hvw p _) (fun p _ => hvw p _)
      (fun _ _ => sliceLeft_ne_sliceRight work _ _)
      x (fun _ => hwork _) (fun _ => hwork _)
  -- Stage 2: evaluate `atom.rhs` into `out₂`.
  have hy₁_out₂ : ∀ i : Fin w, y₁ (out₂ i) = false := fun i => by
    rw [hy₁_rest (out₂ i) (fun _ => (sliceLeft_ne_sliceRight work _ _).symm)
      (fun _ => sliceLeft_ne_sliceRight s₁ _ _)]
    exact hwork _
  have hy₁_w₂ : ∀ j : Fin atom.rhs.workCount, y₁ (w₂ j) = false := fun j => by
    rw [hy₁_rest (w₂ j) (fun _ => (sliceLeft_ne_sliceRight work _ _).symm)
      (fun _ => (sliceLeft_ne_sliceRight s₂ _ _).symm)]
    exact hwork _
  obtain ⟨y₂, hy₂_eval, hy₂_bv, hy₂_rest⟩ :=
    eval_bvExprCircuit_ket atom.rhs bvVarWire out₂ w₂
      (fun p _ => hvw p _) (fun p _ => hvw p _)
      (fun _ _ => sliceLeft_ne_sliceRight s₁ _ _)
      y₁ hy₁_out₂ hy₁_w₂
  have hy₁_env : (fun i => readBV y₁ (bvVarReg bvVarWire i)) =
      (fun i => readBV x (bvVarReg bvVarWire i)) :=
    funext fun i => readBV_congr _ fun k =>
      hy₁_rest (bvVarReg bvVarWire i k) (fun _ => hvw (i, k) _) (fun _ => hvw (i, k) _)
  have hy₂_out₁ : readBV y₂ out₁ = readBV y₁ out₁ :=
    readBV_congr _ fun k => hy₂_rest (out₁ k)
      (fun _ => sliceLeft_ne_sliceRight work _ _)
      (fun _ => sliceLeft_ne_sliceRight work _ _)
  -- Stage 3: compare `out₁` and `out₂` into `(o₁, o₂)`.
  have hy₂_o₁ : y₂ o₁ = false := by
    rw [hy₂_rest o₁ (fun _ => (sliceLeft_ne_sliceRight s₁ _ _).symm)
        (fun _ => (sliceLeft_ne_sliceRight s₃ _ _).symm),
      hy₁_rest o₁ (fun _ => (sliceLeft_ne_sliceRight work _ _).symm)
        (fun _ => (sliceLeft_ne_sliceRight s₂ _ _).symm)]
    exact hwork _
  have hy₂_o₂ : y₂ o₂ = false := by
    rw [hy₂_rest o₂ (fun _ => (sliceLeft_ne_sliceRight s₁ _ _).symm)
        (fun _ => (sliceLeft_ne_sliceRight s₃ _ _).symm),
      hy₁_rest o₂ (fun _ => (sliceLeft_ne_sliceRight work _ _).symm)
        (fun _ => (sliceLeft_ne_sliceRight s₂ _ _).symm)]
    exact hwork _
  have hy₂_cmpWork : ∀ j : Fin (bvComparatorWorkCount w), y₂ (cmpWork j) = false := fun j => by
    rw [hy₂_rest (cmpWork j) (fun _ => (sliceLeft_ne_sliceRight s₁ _ _).symm)
        (fun _ => (sliceLeft_ne_sliceRight s₃ _ _).symm),
      hy₁_rest (cmpWork j) (fun _ => (sliceLeft_ne_sliceRight work _ _).symm)
        (fun _ => (sliceLeft_ne_sliceRight s₂ _ _).symm)]
    exact hwork _
  obtain ⟨y₃, hy₃_eval, hy₃_cmp, hy₃_rest⟩ :=
    eval_bvComparatorCircuit_ket out₁ out₂ o₁ o₂ cmpWork
      (fun _ _ => sliceLeft_ne_sliceRight work _ _)
      (fun h => absurd (cmpOut.injective h) (by decide))
      (fun _ => sliceLeft_ne_sliceRight work _ _)
      (fun _ => sliceLeft_ne_sliceRight work _ _)
      (fun _ => sliceLeft_ne_sliceRight s₁ _ _)
      (fun _ => sliceLeft_ne_sliceRight s₁ _ _)
      (fun _ _ => sliceLeft_ne_sliceRight work _ _)
      (fun _ _ => sliceLeft_ne_sliceRight s₁ _ _)
      (fun j => sliceLeft_ne_sliceRight s₄ 0 j)
      (fun j => sliceLeft_ne_sliceRight s₄ 1 j)
      y₂ hy₂_o₁ hy₂_o₂ hy₂_cmpWork
  -- Stage 4: apply `atomCircuit` to compute `atomWire`.
  have hy₃_atom : y₃ atomWire = false := by
    rw [hy₃_rest atomWire (haw _) (haw _) (fun _ => haw _),
      hy₂_rest atomWire (fun _ => haw _) (fun _ => haw _),
      hy₁_rest atomWire (fun _ => haw _) (fun _ => haw _), hatom]
  obtain ⟨y₄, hy₄_eval, hy₄_atom, hy₄_rest⟩ :=
    theorem_atom_correctness atom.op o₁ o₂ atomWire
      (fun h => absurd (cmpOut.injective h) (by decide))
      (haw _).symm (haw _).symm
      (readBV y₂ out₁) (readBV y₂ out₂) y₃ hy₃_cmp hy₃_atom
  refine ⟨y₄, ?_, ?_, ?_⟩
  · unfold bvAtomCircuit
    rw [Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
      hy₁_eval, hy₂_eval, hy₃_eval]
    exact hy₄_eval
  · rw [hy₄_atom, hy₂_out₁, hy₁_bv, hy₂_bv, hy₁_env]
    rfl
  · intro u hua huw
    rw [hy₄_rest u hua,
      hy₃_rest u (huw _) (huw _) (fun _ => huw _),
      hy₂_rest u (fun _ => huw _) (fun _ => huw _),
      hy₁_rest u (fun _ => huw _) (fun _ => huw _)]

end Papers.arxiv_2303_09353
