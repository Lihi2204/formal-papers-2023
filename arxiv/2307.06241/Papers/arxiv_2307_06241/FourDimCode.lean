module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cibele Cristina Trinca, Reginaldo Palazzo
   Jr., Ricardo Augusto Watanabe, Clarice Dias de Albuquerque, José Carmelo Interlando, Antônio
   Aparecido de Andrade, "New Three and Four-Dimensional Toric and Burst-Error-Correcting
   Quantum Codes", arXiv:2307.06241 (v1), https://arxiv.org/abs/2307.06241. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import PaperLib.InformationTheory.Coding.CSSCode.Codespace
public import PaperLib.InformationTheory.Coding.LeeMetric.Sphere
public import Papers.arxiv_2307_06241.FourDimLattice
public import Mathlib.Data.ZMod.Basic

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Four-Dimensional Quotient Toric Quantum Code (`[[54, 6, 3]]`, $q = 9$)

This module formalizes the four-dimensional quotient toric CSS quantum code of Section 5 of
Trinca, Palazzo, Watanabe, de Albuquerque, Interlando, and de Andrade,
*New Three and Four-Dimensional Toric and Burst-Error-Correcting Quantum Codes*
(`arXiv:2307.06241v1`), building on `Papers.arxiv_2307_06241.FourDimLattice` under standard Lean
axioms. The exact homological CSS distance (`dist = 6`, hence `3 ≤ dist`) lives in
`Papers.arxiv_2307_06241.FourDimDistance`.

## Main declarations

* `QuotientTorus4`, `quotientTorus4Map`, `quotientTorus4Map_def`, `quotientTorus4EquivZMod9`,
  `quotientTorus4EquivZMod9_quotientTorus4Map`, `card_quotientTorus4`, `leeSphere4QuotientEquiv`,
  `leeSphere4QuotientEquiv_apply`: `9`-element quotient torus and 4D unit Lee sphere bijection.
* `Plaquette4`, `p01`–`p23`, `p01_def`–`p23_def`, `plaquette4EquivFin6`,
  `plaquette4EquivFin6_apply`, `plaquette4_eq_cases`, `card_plaquette4`, `sum_plaquette4_eq`,
  `step4`, `otherDir4`, `thirdDir4`, `quotientToricCode4D`, `quotientToricCode4D_def`,
  `quotientToricCode4D_hX_apply`, `quotientToricCode4D_hZ_apply`,
  `card_quotientToricCode4D_qubits`, `commutes_quotientToricCode4D`:
  `[[54, 6, 3]]` quotient toric CSS code.
* `delta9`, `toric4ZMod9`, `equivCheck9`, `equivQubit9`, `quotientToricCode4D_hX_submatrix`,
  `quotientToricCode4D_hZ_submatrix`, `complPlaquette4`, `complPlaquette4Equiv`,
  `toric4ZMod9_hZ_submatrix_eq_hX`, `toric4ZMod9_commutes`, `sheetSum4`,
  `toric4ZMod9_hZ_row_in_ker_sheetSum4`, `toric4ZMod9_rank_hX`, `logicalDim_quotientToricCode4D`,
  `qubitEquiv54`, `quotientToricCode4DFin`, `commutes_quotientToricCode4DFin`,
  `logicalDim_quotientToricCode4DFin`, `cssCodespace_quotientToricCode4D_ne_bot`:
  `ZMod 9` model, exact rank `24`, logical dimension `6`, and nontrivial codespace.

## Source correspondence

* `Artigo_Quantum_Preprint.tex`, Section 5 (`\label{four}`,
  lines 280, 298–301): `QuotientTorus4`, `leeSphere4QuotientEquiv`, `quotientToricCode4D`,
  `commutes_quotientToricCode4D`, `logicalDim_quotientToricCode4D`, `quotientToricCode4DFin`,
  `cssCodespace_quotientToricCode4D_ne_bot`.
-/

public section

open Finset Matrix
open scoped BigOperators Papers.arxiv_2307_06241

namespace Papers.arxiv_2307_06241

/-! ### 1. Quotient Torus `QuotientTorus4` and Unit Lee Sphere Bijection -/

section QuotientTorus

/-- The `9`-element quotient torus `(Fin 4 → ZMod 9) ⧸ classicalCode4` indexing the
fundamental regions of the 4D lattice code. -/
abbrev QuotientTorus4 := (Fin 4 → ZMod 9) ⧸ classicalCode4

/-- Canonical additive quotient homomorphism `(Fin 4 → ZMod 9) →+ QuotientTorus4`. -/
def quotientTorus4Map : (Fin 4 → ZMod 9) →+ QuotientTorus4 :=
  QuotientAddGroup.mk' classicalCode4

/-- Definitional expansion of `quotientTorus4Map`. -/
theorem quotientTorus4Map_def :
    quotientTorus4Map = QuotientAddGroup.mk' classicalCode4 := by
  rfl

/-- Additive group isomorphism `QuotientTorus4 ≃+ ZMod 9` induced by `syndrome4Hom`. -/
noncomputable def quotientTorus4EquivZMod9 : QuotientTorus4 ≃+ ZMod 9 :=
  (QuotientAddGroup.quotientAddEquivOfEq (by
    ext c
    rw [AddMonoidHom.mem_ker, syndrome4Hom_apply, mem_classicalCode4_iff] :
      classicalCode4 = syndrome4Hom.ker)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective syndrome4Hom
      fun r ↦ ⟨syndromeLeader4 r, syndrome4Hom_syndromeLeader4 r⟩)

/-- Evaluation of `quotientTorus4EquivZMod9` on `quotientTorus4Map x`. -/
@[simp, grind =]
theorem quotientTorus4EquivZMod9_quotientTorus4Map (x : Fin 4 → ZMod 9) :
    quotientTorus4EquivZMod9 (quotientTorus4Map x) = syndrome4Hom x := by
  rfl

/-- The quotient torus `QuotientTorus4` has cardinality `9`. -/
theorem card_quotientTorus4 : Fintype.card QuotientTorus4 = 9 := by
  rw [Fintype.card_congr quotientTorus4EquivZMod9.toEquiv, ZMod.card]

/-- Bijection between the 4D unit Lee sphere `leeSphere4` and `QuotientTorus4`. -/
noncomputable def leeSphere4QuotientEquiv : leeSphere4 ≃ QuotientTorus4 where
  toFun s := quotientTorus4Map s.1
  invFun q := ⟨syndromeLeader4 (quotientTorus4EquivZMod9 q), syndromeLeader4_mem _⟩
  left_inv s := by
    apply Subtype.ext
    change syndromeLeader4 (quotientTorus4EquivZMod9 (quotientTorus4Map s.1)) = s.1
    rw [quotientTorus4EquivZMod9_quotientTorus4Map, syndromeLeader4_syndrome4Hom_of_mem s.2]
  right_inv q := by
    refine QuotientAddGroup.induction_on q fun x ↦ ?_
    change quotientTorus4Map (syndromeLeader4 (syndrome4Hom x)) = quotientTorus4Map x
    rw [eq_comm, ← sub_eq_zero, ← map_sub, quotientTorus4Map_def, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, mem_classicalCode4_iff, ← syndrome4Hom_apply, map_sub,
      syndrome4Hom_syndromeLeader4, sub_self]

/-- Forward evaluation of `leeSphere4QuotientEquiv`. -/
@[simp, grind =]
theorem leeSphere4QuotientEquiv_apply (s : leeSphere4) :
    leeSphere4QuotientEquiv s = quotientTorus4Map s.1 := by
  rfl

end QuotientTorus

/-! ### 2. Four-Dimensional Quotient Toric CSS Code -/

section QuotientToricCode4D

/-- The `6` two-dimensional plaquette orientations `(μ, ν)` (`μ < ν`) in four dimensions. -/
abbrev Plaquette4 := {p : Fin 4 × Fin 4 // p.1 < p.2}

/-- Plaquette orientation `(0, 1)`. -/
def p01 : Plaquette4 := ⟨(0, 1), by decide⟩

/-- Plaquette orientation `(0, 2)`. -/
def p02 : Plaquette4 := ⟨(0, 2), by decide⟩

/-- Plaquette orientation `(0, 3)`. -/
def p03 : Plaquette4 := ⟨(0, 3), by decide⟩

/-- Plaquette orientation `(1, 2)`. -/
def p12 : Plaquette4 := ⟨(1, 2), by decide⟩

/-- Plaquette orientation `(1, 3)`. -/
def p13 : Plaquette4 := ⟨(1, 3), by decide⟩

/-- Plaquette orientation `(2, 3)`. -/
def p23 : Plaquette4 := ⟨(2, 3), by decide⟩

/-- Definitional expansion of `p01`. -/
theorem p01_def : p01 = ⟨(0, 1), by decide⟩ := by rfl

/-- Definitional expansion of `p02`. -/
theorem p02_def : p02 = ⟨(0, 2), by decide⟩ := by rfl

/-- Definitional expansion of `p03`. -/
theorem p03_def : p03 = ⟨(0, 3), by decide⟩ := by rfl

/-- Definitional expansion of `p12`. -/
theorem p12_def : p12 = ⟨(1, 2), by decide⟩ := by rfl

/-- Definitional expansion of `p13`. -/
theorem p13_def : p13 = ⟨(1, 3), by decide⟩ := by rfl

/-- Definitional expansion of `p23`. -/
theorem p23_def : p23 = ⟨(2, 3), by decide⟩ := by rfl

/-- Explicit equivalence indexing the `6` four-dimensional plaquette orientations by `Fin 6`. -/
def plaquette4EquivFin6 : Plaquette4 ≃ Fin 6 where
  toFun p :=
    if p = p01 then 0 else if p = p02 then 1 else if p = p03 then 2
    else if p = p12 then 3 else if p = p13 then 4 else 5
  invFun i := match i.1 with
    | 0 => p01 | 1 => p02 | 2 => p03 | 3 => p12 | 4 => p13 | _ => p23
  left_inv p := by fin_cases p <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Forward evaluation of `plaquette4EquivFin6`. -/
theorem plaquette4EquivFin6_apply (p : Plaquette4) :
    plaquette4EquivFin6 p =
      if p = p01 then 0 else if p = p02 then 1 else if p = p03 then 2
      else if p = p12 then 3 else if p = p13 then 4 else 5 := by
  rfl

/-- Exhaustive six-case disjunction on `Plaquette4`. -/
theorem plaquette4_eq_cases (p : Plaquette4) :
    p = p01 ∨ p = p02 ∨ p = p03 ∨ p = p12 ∨ p = p13 ∨ p = p23 := by
  fin_cases p <;> decide

/-- There are `6` two-dimensional plaquette orientations in four dimensions. -/
theorem card_plaquette4 : Fintype.card Plaquette4 = 6 := by
  rw [Fintype.card_congr plaquette4EquivFin6, Fintype.card_fin]

/-- Explicit expansion of a sum over `Plaquette4`. -/
theorem sum_plaquette4_eq {M : Type*} [AddCommMonoid M] (f : Plaquette4 → M) :
    ∑ p : Plaquette4, f p = f p01 + f p02 + f p03 + f p12 + f p13 + f p23 := by
  rw [← Equiv.sum_comp plaquette4EquivFin6.symm f, Fin.sum_univ_six]
  rfl

/-- Elementary step translation in `QuotientTorus4` along coordinate axis `μ : Fin 4`. -/
def step4 (μ : Fin 4) : QuotientTorus4 :=
  quotientTorus4Map (Pi.single μ 1)

/-- Definitional expansion of `step4`. -/
theorem step4_def (μ : Fin 4) : step4 μ = quotientTorus4Map (Pi.single μ 1) := by
  rfl

/-- Given a plaquette `p` and an incident direction `ρ`, returns the other direction of `p`. -/
def otherDir4 (p : Plaquette4) (ρ : Fin 4) : Fin 4 :=
  if ρ = p.1.1 then p.1.2 else p.1.1

/-- Definitional expansion of `otherDir4`. -/
theorem otherDir4_def :
    otherDir4 = fun (p : Plaquette4) (ρ : Fin 4) ↦ if ρ = p.1.1 then p.1.2 else p.1.1 := by
  rfl

/-- Evaluation of `otherDir4`. -/
theorem otherDir4_apply (p : Plaquette4) (ρ : Fin 4) :
    otherDir4 p ρ = if ρ = p.1.1 then p.1.2 else p.1.1 := by
  rfl

/-- Given a plaquette `p` and a normal direction `lam`, returns the remaining direction in the
`3`-cube spanned by `p` and `lam` (`6 - (p.1 + p.2 + lam)` mod `4`). -/
def thirdDir4 (p : Plaquette4) (lam : Fin 4) : Fin 4 :=
  ⟨(6 - (p.1.1.1 + p.1.2.1 + lam.1)) % 4, Nat.mod_lt _ (by decide)⟩

/-- Coordinate value of `thirdDir4`. -/
theorem thirdDir4_val (p : Plaquette4) (lam : Fin 4) :
    (thirdDir4 p lam).1 = (6 - (p.1.1.1 + p.1.2.1 + lam.1)) % 4 := by
  rfl

/-- The 4D quotient toric CSS quantum code `[[54, 6, 3]]` on `QuotientTorus4`, with qubits on
the `6 × 9 = 54` 2-faces (`Plaquette4 × QuotientTorus4`), `X`-checks on the `4 × 9 = 36` edges
cobounding incident 2-faces, and `Z`-checks on the `4 × 9 = 36` 3-cubes bounding their `6`
boundary 2-faces. -/
def quotientToricCode4D :
    QuantumCoding.CSSCode (Plaquette4 × QuotientTorus4)
      (Fin 4 × QuotientTorus4) (Fin 4 × QuotientTorus4) where
  hX := Matrix.of fun (ρ, v) (p, y) ↦
    if ρ = p.1.1 ∨ ρ = p.1.2 then
      (if y = v then 1 else 0) + (if y + step4 (otherDir4 p ρ) = v then 1 else 0)
    else 0
  hZ := Matrix.of fun (lam, x) (p, y) ↦
    if lam ≠ p.1.1 ∧ lam ≠ p.1.2 then
      (if y = x then 1 else 0) + (if y = x + step4 (thirdDir4 p lam) then 1 else 0)
    else 0

/-- Definitional expansion of `quotientToricCode4D`. -/
theorem quotientToricCode4D_def :
    quotientToricCode4D =
      { hX := Matrix.of fun (ρ, v) (p, y) ↦
          if ρ = p.1.1 ∨ ρ = p.1.2 then
            (if y = v then 1 else 0) + (if y + step4 (otherDir4 p ρ) = v then 1 else 0)
          else 0
        hZ := Matrix.of fun (lam, x) (p, y) ↦
          if lam ≠ p.1.1 ∧ lam ≠ p.1.2 then
            (if y = x then 1 else 0) + (if y = x + step4 (thirdDir4 p lam) then 1 else 0)
          else 0 } := by
  rfl

/-- Entrywise evaluation of `quotientToricCode4D.hX`. -/
theorem quotientToricCode4D_hX_apply (ρ : Fin 4) (v : QuotientTorus4) (p : Plaquette4)
    (y : QuotientTorus4) :
    quotientToricCode4D.hX (ρ, v) (p, y) =
      if ρ = p.1.1 ∨ ρ = p.1.2 then
        (if y = v then 1 else 0) + (if y + step4 (otherDir4 p ρ) = v then 1 else 0)
      else 0 := by
  rfl

/-- Entrywise evaluation of `quotientToricCode4D.hZ`. -/
theorem quotientToricCode4D_hZ_apply (lam : Fin 4) (x : QuotientTorus4) (p : Plaquette4)
    (y : QuotientTorus4) :
    quotientToricCode4D.hZ (lam, x) (p, y) =
      if lam ≠ p.1.1 ∧ lam ≠ p.1.2 then
        (if y = x then 1 else 0) + (if y = x + step4 (thirdDir4 p lam) then 1 else 0)
      else 0 := by
  rfl

/-- The number of physical qubits of `quotientToricCode4D` is `6 × 9 = 54`. -/
theorem card_quotientToricCode4D_qubits :
    Fintype.card (Plaquette4 × QuotientTorus4) = 54 := by
  rw [Fintype.card_prod, card_plaquette4, card_quotientTorus4]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma sum_ite_add_mul {v σ : QuotientTorus4} (f : QuotientTorus4 → ZMod 2) :
    (∑ y : QuotientTorus4, (if y + σ = v then (1 : ZMod 2) else 0) * f y) = f (v - σ) := by
  rw [Finset.sum_eq_single (v - σ)]
  · simp
  · intro y _ hy
    have hy' : y + σ ≠ v := fun h ↦ hy (eq_sub_of_add_eq h)
    simp [hy']
  · intro hmem; exact absurd (Finset.mem_univ (v - σ)) hmem

private lemma inner_commutes_term (v x σ τ : QuotientTorus4) :
    (∑ y : QuotientTorus4,
      ((if y = v then (1 : ZMod 2) else 0) + (if y + σ = v then 1 else 0)) *
      ((if y = x then 1 else 0) + (if y = x + τ then 1 else 0))) =
    (if x = v then (1 : ZMod 2) else 0) + (if x + σ = v then 1 else 0) +
      (if x + τ = v then 1 else 0) + (if x + τ + σ = v then 1 else 0) := by
  have h0 : (∑ y : QuotientTorus4,
      (if y = v then (1 : ZMod 2) else 0) *
      ((if y = x then 1 else 0) + (if y = x + τ then 1 else 0))) =
      (if v = x then (1 : ZMod 2) else 0) + (if v = x + τ then 1 else 0) := by simp
  have h1 := sum_ite_add_mul (v := v) (σ := σ)
    (fun y ↦ (if y = x then (1 : ZMod 2) else 0) + (if y = x + τ then 1 else 0))
  simp only [add_mul, Finset.sum_add_distrib, h0, h1]
  have e1 : (v = x) ↔ (x = v) := eq_comm
  have e2 : (v = x + τ) ↔ (x + τ = v) := eq_comm
  have e3 : (v - σ = x) ↔ (x + σ = v) := by rw [sub_eq_iff_eq_add, eq_comm, add_comm]
  have e4 : (v - σ = x + τ) ↔ (x + τ + σ = v) := by rw [sub_eq_iff_eq_add, eq_comm, add_comm]
  simp only [e1, e2, e3, e4]
  ring

private lemma commutes_pair_cancel (v x σ τ : QuotientTorus4) :
    ((if x = v then (1 : ZMod 2) else 0) + (if x + σ = v then 1 else 0) +
      (if x + τ = v then 1 else 0) + (if x + τ + σ = v then 1 else 0)) +
    ((if x = v then (1 : ZMod 2) else 0) + (if x + τ = v then 1 else 0) +
      (if x + σ = v then 1 else 0) + (if x + σ + τ = v then 1 else 0)) = 0 := by
  rw [show x + τ + σ = x + σ + τ by rw [add_assoc, add_comm τ σ, ← add_assoc],
    show ((if x = v then (1 : ZMod 2) else 0) + (if x + τ = v then 1 else 0) +
      (if x + σ = v then 1 else 0) + (if x + σ + τ = v then 1 else 0)) =
      ((if x = v then (1 : ZMod 2) else 0) + (if x + σ = v then 1 else 0) +
      (if x + τ = v then 1 else 0) + (if x + σ + τ = v then 1 else 0)) by ring]
  exact zmod2_add_self _

/-- `quotientToricCode4D` satisfies CSS commutativity (`hX * hZᵀ = 0`). -/
theorem commutes_quotientToricCode4D : quotientToricCode4D.Commutes := by
  rw [QuantumCoding.CSSCode.commutes_iff_dotProduct]
  intro ⟨ρ, v⟩ ⟨lam, x⟩
  simp only [dotProduct, Matrix.row_apply, Fintype.sum_prod_type,
    quotientToricCode4D_hX_apply, quotientToricCode4D_hZ_apply]
  have hsplit : ∀ p : Plaquette4,
      (∑ y : QuotientTorus4,
        (if ρ = p.1.1 ∨ ρ = p.1.2 then
          (if y = v then (1 : ZMod 2) else 0) +
            (if y + step4 (otherDir4 p ρ) = v then 1 else 0)
        else 0) *
        (if lam ≠ p.1.1 ∧ lam ≠ p.1.2 then
          (if y = x then (1 : ZMod 2) else 0) +
            (if y = x + step4 (thirdDir4 p lam) then 1 else 0)
        else 0)) =
      if (ρ = p.1.1 ∨ ρ = p.1.2) ∧ (lam ≠ p.1.1 ∧ lam ≠ p.1.2) then
        (if x = v then (1 : ZMod 2) else 0) + (if x + step4 (otherDir4 p ρ) = v then 1 else 0) +
          (if x + step4 (thirdDir4 p lam) = v then 1 else 0) +
          (if x + step4 (thirdDir4 p lam) + step4 (otherDir4 p ρ) = v then 1 else 0)
      else 0 := by
    intro p
    by_cases h1 : ρ = p.1.1 ∨ ρ = p.1.2 <;> by_cases h2 : lam ≠ p.1.1 ∧ lam ≠ p.1.2
    · simp only [eq_true h1, eq_true h2, true_and, ↓reduceIte]
      exact inner_commutes_term v x (step4 (otherDir4 p ρ)) (step4 (thirdDir4 p lam))
    · simp only [eq_true h1, eq_false h2, true_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    · simp only [eq_false h1, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    · simp only [eq_false h1, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  simp_rw [hsplit, sum_plaquette4_eq]
  fin_cases ρ <;> fin_cases lam <;>
    simp only [p01, p02, p03, p12, p13, p23, otherDir4, thirdDir4,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      ↓reduceIte, ne_eq, not_true_eq_false, and_false, and_true,
      or_false, or_true, Fin.reduceEq, not_false_eq_true, add_zero, zero_add] <;>
    exact commutes_pair_cancel v x _ _

end QuotientToricCode4D

/-! ### 3. `ZMod 9` Coordinate Model, Exact Rank `24`, and Logical Dimension `6` -/

section ZMod9Model

/-- Concrete `ZMod 9` step displacements `![7, 5, 3, 1]` corresponding to `step4 μ` under
`quotientTorus4EquivZMod9`. -/
def delta9 : Fin 4 → ZMod 9 := ![7, 5, 3, 1]

/-- Definitional expansion of `delta9`. -/
theorem delta9_def : delta9 = ![7, 5, 3, 1] := by rfl

/-- Entrywise evaluation of `delta9`. -/
theorem delta9_apply (μ : Fin 4) : delta9 μ = ![7, 5, 3, 1] μ := by rfl

/-- Identification of `step4 μ` under `quotientTorus4EquivZMod9`. -/
theorem quotientTorus4EquivZMod9_step4 (μ : Fin 4) :
    quotientTorus4EquivZMod9 (step4 μ) = delta9 μ := by
  fin_cases μ <;>
    (simp only [step4, delta9, quotientTorus4EquivZMod9_quotientTorus4Map, syndrome4Hom_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one];
     decide)

/-- `ZMod 9` coordinate realization of `quotientToricCode4D`. -/
def toric4ZMod9 :
    QuantumCoding.CSSCode (Plaquette4 × ZMod 9) (Fin 4 × ZMod 9) (Fin 4 × ZMod 9) where
  hX := Matrix.of fun (ρ, v) (p, y) ↦
    if ρ = p.1.1 ∨ ρ = p.1.2 then
      (if y = v then 1 else 0) + (if y + delta9 (otherDir4 p ρ) = v then 1 else 0)
    else 0
  hZ := Matrix.of fun (lam, x) (p, y) ↦
    if lam ≠ p.1.1 ∧ lam ≠ p.1.2 then
      (if y = x then 1 else 0) + (if y = x + delta9 (thirdDir4 p lam) then 1 else 0)
    else 0

/-- Definitional expansion of `toric4ZMod9`. -/
theorem toric4ZMod9_def :
    toric4ZMod9 =
      { hX := Matrix.of fun (ρ, v) (p, y) ↦
          if ρ = p.1.1 ∨ ρ = p.1.2 then
            (if y = v then 1 else 0) + (if y + delta9 (otherDir4 p ρ) = v then 1 else 0)
          else 0
        hZ := Matrix.of fun (lam, x) (p, y) ↦
          if lam ≠ p.1.1 ∧ lam ≠ p.1.2 then
            (if y = x then 1 else 0) + (if y = x + delta9 (thirdDir4 p lam) then 1 else 0)
          else 0 } := by
  rfl

/-- Entrywise evaluation of `toric4ZMod9.hX`. -/
theorem toric4ZMod9_hX_apply (ρ : Fin 4) (v : ZMod 9) (p : Plaquette4) (y : ZMod 9) :
    toric4ZMod9.hX (ρ, v) (p, y) =
      if ρ = p.1.1 ∨ ρ = p.1.2 then
        (if y = v then 1 else 0) + (if y + delta9 (otherDir4 p ρ) = v then 1 else 0)
      else 0 := by
  rfl

/-- Entrywise evaluation of `toric4ZMod9.hZ`. -/
theorem toric4ZMod9_hZ_apply (lam : Fin 4) (x : ZMod 9) (p : Plaquette4) (y : ZMod 9) :
    toric4ZMod9.hZ (lam, x) (p, y) =
      if lam ≠ p.1.1 ∧ lam ≠ p.1.2 then
        (if y = x then 1 else 0) + (if y = x + delta9 (thirdDir4 p lam) then 1 else 0)
      else 0 := by
  rfl

/-- Coordinate equivalence on check indices `(Fin 4 × QuotientTorus4) ≃ (Fin 4 × ZMod 9)`. -/
noncomputable def equivCheck9 : (Fin 4 × QuotientTorus4) ≃ (Fin 4 × ZMod 9) :=
  Equiv.prodCongr (Equiv.refl _) quotientTorus4EquivZMod9.toEquiv

/-- Forward evaluation of `equivCheck9`. -/
@[simp, grind =]
theorem equivCheck9_apply (c : Fin 4 × QuotientTorus4) :
    equivCheck9 c = (c.1, quotientTorus4EquivZMod9 c.2) := by
  rfl

/-- Coordinate equivalence on qubit indices
`(Plaquette4 × QuotientTorus4) ≃ (Plaquette4 × ZMod 9)`. -/
noncomputable def equivQubit9 : (Plaquette4 × QuotientTorus4) ≃ (Plaquette4 × ZMod 9) :=
  Equiv.prodCongr (Equiv.refl _) quotientTorus4EquivZMod9.toEquiv

/-- Forward evaluation of `equivQubit9`. -/
@[simp, grind =]
theorem equivQubit9_apply (q : Plaquette4 × QuotientTorus4) :
    equivQubit9 q = (q.1, quotientTorus4EquivZMod9 q.2) := by
  rfl

/-- Submatrix identification between `toric4ZMod9.hX` and `quotientToricCode4D.hX`. -/
theorem quotientToricCode4D_hX_submatrix :
    toric4ZMod9.hX.submatrix equivCheck9 equivQubit9 = quotientToricCode4D.hX := by
  ext ⟨ρ, v⟩ ⟨p, y⟩
  simp only [Matrix.submatrix_apply, equivCheck9_apply, equivQubit9_apply, toric4ZMod9_hX_apply,
    quotientToricCode4D_hX_apply, ← quotientTorus4EquivZMod9_step4, ← map_add,
    EmbeddingLike.apply_eq_iff_eq]

/-- Submatrix identification between `toric4ZMod9.hZ` and `quotientToricCode4D.hZ`. -/
theorem quotientToricCode4D_hZ_submatrix :
    toric4ZMod9.hZ.submatrix equivCheck9 equivQubit9 = quotientToricCode4D.hZ := by
  ext ⟨lam, x⟩ ⟨p, y⟩
  simp only [Matrix.submatrix_apply, equivCheck9_apply, equivQubit9_apply, toric4ZMod9_hZ_apply,
    quotientToricCode4D_hZ_apply, ← quotientTorus4EquivZMod9_step4, ← map_add,
    EmbeddingLike.apply_eq_iff_eq]

/-- Orthogonal complement pairing on `Plaquette4`. -/
def complPlaquette4 (p : Plaquette4) : Plaquette4 :=
  if p = p01 then p23 else if p = p02 then p13 else if p = p03 then p12
  else if p = p12 then p03 else if p = p13 then p02 else p01

/-- Evaluation of `complPlaquette4`. -/
theorem complPlaquette4_apply (p : Plaquette4) :
    complPlaquette4 p =
      if p = p01 then p23 else if p = p02 then p13 else if p = p03 then p12
      else if p = p12 then p03 else if p = p13 then p02 else p01 := by
  rfl

/-- `complPlaquette4` is an involution. -/
theorem complPlaquette4_involutive : Function.Involutive complPlaquette4 := by
  intro p; fin_cases p <;> decide

/-- Orthogonal complement permutation `Plaquette4 ≃ Plaquette4`. -/
def complPlaquette4Equiv : Plaquette4 ≃ Plaquette4 :=
  Function.Involutive.toPerm complPlaquette4 complPlaquette4_involutive

/-- Forward evaluation of `complPlaquette4Equiv`. -/
@[simp, grind =]
theorem complPlaquette4Equiv_apply (p : Plaquette4) :
    complPlaquette4Equiv p = complPlaquette4 p := by
  rfl

private lemma dual_dir_match (lam : Fin 4) (p : Plaquette4) :
    (lam ≠ (complPlaquette4 p).1.1 ∧ lam ≠ (complPlaquette4 p).1.2 ↔
      lam = p.1.1 ∨ lam = p.1.2) ∧
    ((lam ≠ (complPlaquette4 p).1.1 ∧ lam ≠ (complPlaquette4 p).1.2) →
      thirdDir4 (complPlaquette4 p) lam = otherDir4 p lam) := by
  fin_cases lam <;> fin_cases p <;> decide

/-- Self-duality of `toric4ZMod9`: `hZ` equals `hX` up to sign inversion on `ZMod 9` and
plaquette complementation. -/
theorem toric4ZMod9_hZ_submatrix_eq_hX :
    toric4ZMod9.hZ.submatrix
      (fun c : Fin 4 × ZMod 9 ↦ (c.1, -c.2))
      (fun q : Plaquette4 × ZMod 9 ↦ (complPlaquette4Equiv q.1, -q.2)) =
    toric4ZMod9.hX := by
  ext ⟨lam, x⟩ ⟨p, y⟩
  simp only [Matrix.submatrix_apply, toric4ZMod9_hZ_apply, toric4ZMod9_hX_apply,
    complPlaquette4Equiv_apply]
  obtain ⟨hcond, hdir⟩ := dual_dir_match lam p
  by_cases hρ : lam = p.1.1 ∨ lam = p.1.2
  · have hlam : lam ≠ (complPlaquette4 p).1.1 ∧ lam ≠ (complPlaquette4 p).1.2 := hcond.mpr hρ
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hlam hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd hρ hn), hdir hlam]
    have hshift : (-y = -x + delta9 (otherDir4 p lam)) ↔
        (y + delta9 (otherDir4 p lam) = x) := by
      constructor
      · intro h; rw [← neg_neg y, h]; ring
      · intro h; rw [← h]; ring
    simp only [neg_inj, hshift]
  · have hlam : ¬ (lam ≠ (complPlaquette4 p).1.1 ∧ lam ≠ (complPlaquette4 p).1.2) :=
      fun h ↦ hρ (hcond.mp h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlam),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hρ)]

private lemma toric4ZMod9_rank_hZ_eq_rank_hX :
    toric4ZMod9.hZ.rank = toric4ZMod9.hX.rank := by
  let e1 : (Fin 4 × ZMod 9) ≃ (Fin 4 × ZMod 9) := Equiv.prodCongr (Equiv.refl _) (Equiv.neg _)
  let e2 : (Plaquette4 × ZMod 9) ≃ (Plaquette4 × ZMod 9) :=
    Equiv.prodCongr complPlaquette4Equiv (Equiv.neg _)
  have h := congrArg Matrix.rank toric4ZMod9_hZ_submatrix_eq_hX
  change (toric4ZMod9.hZ.submatrix e1 e2).rank = toric4ZMod9.hX.rank at h
  rwa [Matrix.rank_submatrix] at h

/-- `toric4ZMod9` satisfies CSS commutativity (`hX * hZᵀ = 0`). -/
theorem toric4ZMod9_commutes : toric4ZMod9.Commutes := by
  rw [QuantumCoding.CSSCode.commutes_iff_dotProduct]
  intro cx cz
  have hdot := commutes_quotientToricCode4D.dotProduct_row_eq_zero
    (equivCheck9.symm cx) (equivCheck9.symm cz)
  rw [← quotientToricCode4D_hX_submatrix, ← quotientToricCode4D_hZ_submatrix] at hdot
  simpa [dotProduct, Matrix.row_apply, Matrix.submatrix_apply, ← Equiv.sum_comp equivQubit9]
    using hdot

/-- Linear sheet-sum functional `w ↦ (p ↦ ∑ y : ZMod 9, w (p, y))` detecting nontrivial
homological `2`-cycles on each plaquette orientation. -/
def sheetSum4 : (Plaquette4 × ZMod 9 → ZMod 2) →ₗ[ZMod 2] (Plaquette4 → ZMod 2) where
  toFun w p := ∑ y : ZMod 9, w (p, y)
  map_add' u v := by ext p; simp [Finset.sum_add_distrib]
  map_smul' c w := by ext p; simp [Finset.mul_sum]

/-- Evaluation of `sheetSum4`. -/
theorem sheetSum4_apply (w : Plaquette4 × ZMod 9 → ZMod 2) (p : Plaquette4) :
    sheetSum4 w p = ∑ y : ZMod 9, w (p, y) := by
  rfl

private lemma sum_zmod9_pair (a b : ZMod 9) :
    (∑ y : ZMod 9, ((if y = a then (1 : ZMod 2) else 0) + (if y = b then 1 else 0))) = 0 := by
  rw [Finset.sum_add_distrib]
  simp [zmod2_add_self]

/-- Every `Z`-check generator row of `toric4ZMod9.hZ` lies in `LinearMap.ker sheetSum4`. -/
theorem toric4ZMod9_hZ_row_in_ker_sheetSum4 (cz : Fin 4 × ZMod 9) :
    toric4ZMod9.hZ.row cz ∈ LinearMap.ker sheetSum4 := by
  rcases cz with ⟨lam, x⟩
  rw [LinearMap.mem_ker]
  ext p
  simp only [sheetSum4_apply, Matrix.row_apply, toric4ZMod9_hZ_apply, Pi.zero_apply]
  by_cases hcond : lam ≠ p.1.1 ∧ lam ≠ p.1.2
  · simp only [eq_true hcond, ite_true, sum_zmod9_pair]
  · simp [eq_false hcond]

private lemma sheet4_mem_zNormalizerCode (p₀ : Plaquette4) :
    (fun q : Plaquette4 × ZMod 9 ↦ if q.1 = p₀ then (1 : ZMod 2) else 0) ∈
      toric4ZMod9.zNormalizerCode := by
  rw [QuantumCoding.CSSCode.mem_zNormalizerCode_iff]
  ext ⟨ρ, v⟩
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Fintype.sum_prod_type,
    toric4ZMod9_hX_apply, Pi.zero_apply]
  rw [Finset.sum_eq_single p₀]
  · simp only [↓reduceIte, mul_one]
    by_cases hρ : ρ = p₀.1.1 ∨ ρ = p₀.1.2
    · simp only [eq_true hρ, ite_true, eq_sub_iff_add_eq.symm, sum_zmod9_pair]
    · simp [eq_false hρ]
  · intro p _ hp; simp [hp]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma sheetSum4_restrict_surjective :
    Function.Surjective (sheetSum4.domRestrict toric4ZMod9.zNormalizerCode) := by
  intro f
  refine ⟨∑ p₀ : Plaquette4,
      f p₀ • ⟨fun q : Plaquette4 × ZMod 9 ↦ if q.1 = p₀ then (1 : ZMod 2) else 0,
        sheet4_mem_zNormalizerCode p₀⟩, ?_⟩
  ext p
  rw [LinearMap.domRestrict_apply, Submodule.coe_sum, map_sum, Finset.sum_apply]
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, sheetSum4_apply]
  rw [Finset.sum_eq_single p]
  · simp [show (9 : ZMod 2) = 1 by decide]
  · intro p₀ _ hp₀; simp [Ne.symm hp₀]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma toric4ZMod9_rank_hX_le : toric4ZMod9.hX.rank ≤ 24 := by
  have hsub : toric4ZMod9.zStabilizerCode.comap toric4ZMod9.zNormalizerCode.subtype ≤
      LinearMap.ker (sheetSum4.domRestrict toric4ZMod9.zNormalizerCode) := by
    rintro ⟨w, _⟩ hw
    rw [Submodule.mem_comap, Submodule.coe_subtype,
      QuantumCoding.CSSCode.mem_zStabilizerCode_iff] at hw
    obtain ⟨a, ha⟩ := hw
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply, ← ha,
      show a ᵥ* toric4ZMod9.hZ = ∑ cz : Fin 4 × ZMod 9, a cz • toric4ZMod9.hZ.row cz by
        ext q; simp [Matrix.vecMul, dotProduct, Finset.sum_apply], map_sum]
    exact Finset.sum_eq_zero fun cz _ ↦ by
      rw [map_smul, LinearMap.mem_ker.mp (toric4ZMod9_hZ_row_in_ker_sheetSum4 cz), smul_zero]
  let qMap := Submodule.liftQ
    (toric4ZMod9.zStabilizerCode.comap toric4ZMod9.zNormalizerCode.subtype)
    (sheetSum4.domRestrict toric4ZMod9.zNormalizerCode) hsub
  have hq_surj : Function.Surjective qMap := fun y ↦ by
    obtain ⟨x, rfl⟩ := sheetSum4_restrict_surjective y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  have hdim_quot := LinearMap.finrank_range_le qMap
  rw [LinearMap.range_eq_top.mpr hq_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
    card_plaquette4, ← toric4ZMod9_commutes.logicalDim_eq_finrank_quotient,
    QuantumCoding.CSSCode.logicalDim_def, Fintype.card_prod, card_plaquette4, ZMod.card,
    toric4ZMod9_rank_hZ_eq_rank_hX] at hdim_quot
  omega

private def selColP (b : ℕ) : Plaquette4 :=
  match b with | 0 => p03 | 1 => p13 | _ => p23

private def selRow24 (k : Fin 24) : Fin 4 × ZMod 9 :=
  (⟨k.1 / 8, by omega⟩, ((k.1 % 8 : ℕ) : ZMod 9))

private def selCol24 (k : Fin 24) : Plaquette4 × ZMod 9 :=
  (selColP (k.1 / 8), ((k.1 % 8 : ℕ) : ZMod 9))

private def subHX24 : Matrix (Fin 24) (Fin 24) (ZMod 2) :=
  toric4ZMod9.hX.submatrix selRow24 selCol24

private lemma subHX24_block_info (a b : Fin 3) :
    let p := selColP b.1
    let a4 : Fin 4 := Fin.castLE (by decide : 3 ≤ 4) a
    (a4 = p.1.1 ∨ a4 = p.1.2 ↔ a = b) ∧ (a = b → delta9 (otherDir4 p a4) = 1) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma subHX24_isLowerTriangular : subHX24.IsLowerTriangular := by
  intro i j hij
  have hij_nat : i.1 < j.1 := hij
  have _hi24 : i.1 < 24 := i.2
  have _hj24 : j.1 < 24 := j.2
  let ai : Fin 3 := ⟨i.1 / 8, by omega⟩
  let aj : Fin 3 := ⟨j.1 / 8, by omega⟩
  have hai : (⟨i.1 / 8, by omega⟩ : Fin 4) = Fin.castLE (by decide : 3 ≤ 4) ai := rfl
  have hinfo := subHX24_block_info ai aj
  dsimp only at hinfo
  simp only [subHX24, Matrix.submatrix_apply, toric4ZMod9_hX_apply, selRow24, selCol24, hai]
  rcases Nat.lt_trichotomy (i.1 / 8) (j.1 / 8) with hlt | heq | hgt
  · have hne : ai ≠ aj := fun h ↦ by have := congrArg Fin.val h; dsimp [ai, aj] at this; omega
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa [aj] using hinfo.1.not.mpr hne)
  · have haeq : ai = aj := Fin.ext heq
    have hmod : i.1 % 8 < j.1 % 8 := by omega
    have hcond : Fin.castLE (by decide : 3 ≤ 4) ai = (selColP (j.1 / 8)).1.1 ∨
        Fin.castLE (by decide : 3 ≤ 4) ai = (selColP (j.1 / 8)).1.2 := by
      simpa [aj] using hinfo.1.mpr haeq
    have hdelta : delta9 (otherDir4 (selColP (j.1 / 8)) (Fin.castLE (by decide : 3 ≤ 4) ai)) =
        1 := by simpa [aj] using hinfo.2 haeq
    have hne1 : ((j.1 % 8 : ℕ) : ZMod 9) ≠ ((i.1 % 8 : ℕ) : ZMod 9) := by
      intro h; have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
    have hne2 : ((j.1 % 8 : ℕ) : ZMod 9) + 1 ≠ ((i.1 % 8 : ℕ) : ZMod 9) := by
      intro h; have hv := congrArg ZMod.val h
      rw [show ((j.1 % 8 : ℕ) : ZMod 9) + 1 = ((j.1 % 8 + 1 : ℕ) : ZMod 9) by push_cast; rfl,
        ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn), hdelta,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne2), add_zero]
  · omega

private lemma subHX24_diag (i : Fin 24) : subHX24 i i = 1 := by
  have hi24 : i.1 < 24 := i.2
  let ai : Fin 3 := ⟨i.1 / 8, by omega⟩
  have hai : (⟨i.1 / 8, by omega⟩ : Fin 4) = Fin.castLE (by decide : 3 ≤ 4) ai := rfl
  have hinfo := subHX24_block_info ai ai
  dsimp only at hinfo
  have hcond : Fin.castLE (by decide : 3 ≤ 4) ai = (selColP (i.1 / 8)).1.1 ∨
      Fin.castLE (by decide : 3 ≤ 4) ai = (selColP (i.1 / 8)).1.2 := by
    simpa [ai] using hinfo.1.mpr rfl
  have hdelta : delta9 (otherDir4 (selColP (i.1 / 8)) (Fin.castLE (by decide : 3 ≤ 4) ai)) =
      1 := by simpa [ai] using hinfo.2 rfl
  have h10 : ((i.1 % 8 : ℕ) : ZMod 9) + 1 ≠ ((i.1 % 8 : ℕ) : ZMod 9) :=
    fun h ↦ absurd (add_eq_left.mp h) (by decide)
  simp only [subHX24, Matrix.submatrix_apply, toric4ZMod9_hX_apply, selRow24, selCol24, hai]
  simp only [eq_true hcond, ite_true, hdelta, eq_false h10, ite_false, add_zero]

private lemma le_toric4ZMod9_rank_hX : 24 ≤ toric4ZMod9.hX.rank := by
  have hdet : subHX24.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular subHX24 subHX24_isLowerTriangular]
    simp [subHX24_diag]
  have hsub_rk : subHX24.rank = 24 := by
    rw [Matrix.rank_of_isUnit subHX24 ((Matrix.isUnit_iff_isUnit_det subHX24).mpr
      (by rw [hdet]; exact isUnit_one)), Fintype.card_fin]
  exact hsub_rk ▸ Matrix.rank_submatrix_le toric4ZMod9.hX selRow24 selCol24

/-- The binary check matrix `toric4ZMod9.hX` has exact rank `24` over `ZMod 2`. -/
theorem toric4ZMod9_rank_hX : toric4ZMod9.hX.rank = 24 :=
  le_antisymm toric4ZMod9_rank_hX_le le_toric4ZMod9_rank_hX

/-- `quotientToricCode4D` encodes `logicalDim = 6` logical qubits. -/
theorem logicalDim_quotientToricCode4D : quotientToricCode4D.logicalDim = 6 := by
  have hrankX : quotientToricCode4D.hX.rank = 24 := by
    rw [← quotientToricCode4D_hX_submatrix, Matrix.rank_submatrix, toric4ZMod9_rank_hX]
  have hrankZ : quotientToricCode4D.hZ.rank = 24 := by
    rw [← quotientToricCode4D_hZ_submatrix, Matrix.rank_submatrix, toric4ZMod9_rank_hZ_eq_rank_hX,
      toric4ZMod9_rank_hX]
  rw [QuantumCoding.CSSCode.logicalDim_def, card_quotientToricCode4D_qubits, hrankX, hrankZ]

/-- Equivalence indexing the `54` physical qubits of `quotientToricCode4D` by `Fin 54`. -/
noncomputable def qubitEquiv54 : Fin 54 ≃ Plaquette4 × QuotientTorus4 :=
  finProdFinEquiv.symm.trans
    (Equiv.prodCongr plaquette4EquivFin6.symm quotientTorus4EquivZMod9.symm.toEquiv)

/-- `quotientToricCode4D` reindexed onto `Fin 54` so that its stabilizer codespace lives in
`QuantumInformation.QubitSpace 54`. -/
noncomputable def quotientToricCode4DFin :
    QuantumCoding.CSSCode (Fin 54) (Fin 4 × QuotientTorus4) (Fin 4 × QuotientTorus4) where
  hX := quotientToricCode4D.hX.submatrix id qubitEquiv54
  hZ := quotientToricCode4D.hZ.submatrix id qubitEquiv54

/-- Definitional expansion of `quotientToricCode4DFin`. -/
theorem quotientToricCode4DFin_def :
    quotientToricCode4DFin =
      { hX := quotientToricCode4D.hX.submatrix id qubitEquiv54
        hZ := quotientToricCode4D.hZ.submatrix id qubitEquiv54 } := by
  rfl

/-- The reindexed 54-qubit code `quotientToricCode4DFin` satisfies CSS commutativity. -/
theorem commutes_quotientToricCode4DFin : quotientToricCode4DFin.Commutes := by
  rw [QuantumCoding.CSSCode.commutes_iff_dotProduct]
  intro cx cz
  have h := commutes_quotientToricCode4D.dotProduct_row_eq_zero cx cz
  have hsum : quotientToricCode4DFin.hX.row cx ⬝ᵥ quotientToricCode4DFin.hZ.row cz =
      quotientToricCode4D.hX.row cx ⬝ᵥ quotientToricCode4D.hZ.row cz := by
    simp only [quotientToricCode4DFin_def, dotProduct, Matrix.row_apply, Matrix.submatrix_apply,
      id_eq]
    exact Equiv.sum_comp qubitEquiv54
      (fun q ↦ quotientToricCode4D.hX cx q * quotientToricCode4D.hZ cz q)
  rw [hsum, h]

/-- The reindexed 54-qubit code `quotientToricCode4DFin` encodes `logicalDim = 6` logical
qubits. -/
theorem logicalDim_quotientToricCode4DFin : quotientToricCode4DFin.logicalDim = 6 := by
  have hrankX : quotientToricCode4DFin.hX.rank = quotientToricCode4D.hX.rank := by
    rw [quotientToricCode4DFin_def]; exact Matrix.rank_submatrix _ (Equiv.refl _) qubitEquiv54
  have hrankZ : quotientToricCode4DFin.hZ.rank = quotientToricCode4D.hZ.rank := by
    rw [quotientToricCode4DFin_def]; exact Matrix.rank_submatrix _ (Equiv.refl _) qubitEquiv54
  have hdim := logicalDim_quotientToricCode4D
  rw [QuantumCoding.CSSCode.logicalDim_def] at hdim ⊢
  rw [hrankX, hrankZ, Fintype.card_fin]
  rwa [card_quotientToricCode4D_qubits] at hdim

/-- The stabilizer codespace of the `[[54, 6, 3]]` four-dimensional quotient toric code in
`QuantumInformation.QubitSpace 54` is nontrivial (`≠ ⊥`). -/
theorem cssCodespace_quotientToricCode4D_ne_bot :
    quotientToricCode4DFin.cssCodespace ≠ ⊥ :=
  commutes_quotientToricCode4DFin.cssCodespace_ne_bot

end ZMod9Model

end Papers.arxiv_2307_06241

end
