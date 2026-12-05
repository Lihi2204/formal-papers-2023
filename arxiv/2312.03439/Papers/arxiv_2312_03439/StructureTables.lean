module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Kolesnikov, Anna I. Polovinkina,
   "The Table of the Structure Constants for the Complex Simple Lie Algebra of Type F_4 and its
   Application to the Calculation of Commutators in the Chevalley Group of Type F_4 over Fields
   and Rings", arXiv:2312.03439 (v1), https://arxiv.org/abs/2312.03439. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03439.RootSystem

/-!
# Structure-Constant Tables and Extraspecial Pairs for Type $F_4$

This module formalizes the twenty extraspecial root pairs of type $F_4$ with respect to the
lexicographic root order $\prec$, the elementary abelian $2$-group `ExtraspecialSigns` of $2^{20}$
extraspecial sign choices and its root-rescaling coboundary action, the explicit integer tables
(Tables 5 and 6) for the all-positive extraspecial choice, Table 2 for arbitrary extraspecial
choices, and the skew-symmetry, opposite-negation, and root-string magnitude identities, all under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.03439».f4LexToPos`, `f4PosToLex`, `f4LexPosEquiv`, `f4LexEquiv`: index
  equivalences between signed Table 1 root indices and `f4SimplyConnectedRootDatum`.
* `Papers.«arxiv-2312.03439».f4AddRoot`: computable root-addition lookup on `Fin 48`, verified
  against `TauCeti.DynkinType.f4Root` and `f4SimplyConnectedRootDatum.root`.
* `Papers.«arxiv-2312.03439».ExtraspecialSigns`: the twenty independent signs
  $\pm 1 \in \mathbb{Z}^\times$ equipped with `CommGroup`, `Fintype` ($2^{20}$ elements), and
  coboundary rescaling `ExtraspecialSigns.rootSign`.
* `Papers.«arxiv-2312.03439».f4Table5`, `f4Table6`, `f4PosStructureConstant`, `f4StructureConstant`:
  the $24 \times 24$ all-positive tables and complete $48 \times 48$ structure constants together
  with coboundary multiplication, skew-symmetry, opposite-root negation, and
  `abs_f4StructureConstant_of_add_some`.
* `Papers.«arxiv-2312.03439».f4ExtraspecialLexPairs`, `f4ExtraspecialPairAt`,
  `isExtraspecialPair_f4LexEquiv_iff`, `f4Table2Formula`, `f4Table2Formula_eq`,
  `f4Table2Formula_injective`: characterization of `TauCeti.IsExtraspecialPair` under
  `f4LexLinearOrder` and verification of Table 2.

## Source correspondence

* §1.2, Table 2 (lines 207–238 of `arXiv:2312.03439v1`): the 20 extraspecial root pairs and sign
  parameters $\epsilon_1,\dots,\epsilon_0,\delta_1,\dots,\delta_6,\gamma_1,\gamma_2,\gamma_3,
  \alpha_1$.
* §2.1, Tables 5 and 6 (lines 4271–4342 of `arXiv:2312.03439v1`): complete integer tables of
  $N_{r,s}$ ($r, s \in F_4^+$) and $N_{r,-s}$ ($0 \prec r \prec s$) when all extraspecial structure
  constants are positive.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2312_03439

open scoped RealInnerProductSpace
open TauCeti TauCeti.DynkinType

/-! ### 1. Root-Index Permutations and Computable Root Addition -/

/-- Lexicographic permutation `Fin 24 → Fin 24` mapping Table 1 positive root indices (`0..23`) to
the pinned positive root indices of `TauCeti.DynkinType.f4Root`. -/
@[expose] def f4LexToPos : Fin 24 → Fin 24 :=
  ![3, 2, 4, 1, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]

/-- Inverse lexicographic permutation mapping pinned positive root indices (`0..23`) to Table 1
positive root indices (`0..23`). -/
@[expose] def f4PosToLex : Fin 24 → Fin 24 :=
  ![9, 3, 1, 0, 2, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]

/-- Equivalence between Table 1 positive root indices and pinned positive root indices. -/
@[expose] def f4LexPosEquiv : Fin 24 ≃ Fin 24 where
  toFun := f4LexToPos
  invFun := f4PosToLex
  left_inv := by decide
  right_inv := by decide

/-- `f4LexToPos` coincides with the positive-root permutation `table1ToTauCetiPos`. -/
@[simp] theorem f4LexToPos_eq_table1ToTauCetiPos : f4LexToPos = table1ToTauCetiPos := by
  have h1 : ∀ k : Fin 24, f4Root (Fin.castAdd 24 (f4LexToPos k)) =
      ∑ j : Fin 4, (table1Quadruple k j : ℤ) • f4Root (Fin.castAdd 44 j) := by
    intro k; rw [table1Quadruple_def]; revert k; decide
  funext k
  have h2 := f4Root_eq_sum_f4SimpleCoeff (Fin.castAdd 24 (table1ToTauCetiPos k))
  simp only [f4SimplyConnectedRootDatum_root, f4SimpleCoeff_table1ToTauCetiPos] at h2
  exact Fin.castAdd_injective 24 24 (f4Root.injective ((h1 k).trans h2.symm))

/-- `f4LexPosEquiv` coincides as an equivalence with `table1ToTauCetiPos`. -/
theorem f4LexPosEquiv_eq_table1ToTauCetiPos : f4LexPosEquiv = table1ToTauCetiPos :=
  Equiv.ext (congr_fun f4LexToPos_eq_table1ToTauCetiPos)

/-- `f4PosToLex` coincides with `table1ToTauCetiPos.symm`. -/
@[simp] theorem f4PosToLex_eq_table1ToTauCetiPos_symm : f4PosToLex = table1ToTauCetiPos.symm :=
  congr_arg (fun e : Fin 24 ≃ Fin 24 ↦ ⇑e.symm) f4LexPosEquiv_eq_table1ToTauCetiPos

/-- Evaluation of `f4LexPosEquiv` agrees with `table1ToTauCetiPos`. -/
@[simp] theorem f4LexPosEquiv_apply (i : Fin 24) : f4LexPosEquiv i = table1ToTauCetiPos i := by
  rw [f4LexPosEquiv_eq_table1ToTauCetiPos]

/-- Evaluation of `f4LexPosEquiv.symm` agrees with `table1ToTauCetiPos.symm`. -/
@[simp] theorem f4LexPosEquiv_symm_apply (i : Fin 24) :
    f4LexPosEquiv.symm i = table1ToTauCetiPos.symm i := by
  rw [f4LexPosEquiv_eq_table1ToTauCetiPos]

/-- Equivalence between signed Table 1 root indices (`0..23` positive, `24..47` negative) and the
pinned 48-root index set of `f4SimplyConnectedRootDatum`. -/
@[expose] def f4LexEquiv : Fin 48 ≃ Fin 48 where
  toFun x := if h : x.1 < 24 then Fin.castAdd 24 (f4LexToPos ⟨x.1, h⟩)
    else Fin.addNat (f4LexToPos ⟨x.1 - 24, by omega⟩) 24
  invFun x := if h : x.1 < 24 then Fin.castAdd 24 (f4PosToLex ⟨x.1, h⟩)
    else Fin.addNat (f4PosToLex ⟨x.1 - 24, by omega⟩) 24
  left_inv := by decide
  right_inv := by decide

/-- On positive Table 1 indices `Fin.castAdd 24 i`, `f4LexEquiv` applies `table1ToTauCetiPos`. -/
@[simp] theorem f4LexEquiv_castAdd (i : Fin 24) :
    f4LexEquiv (Fin.castAdd 24 i) = Fin.castAdd 24 (table1ToTauCetiPos i) := by
  simp [f4LexEquiv, i.isLt]

/-- On negative Table 1 indices `Fin.addNat i 24`, `f4LexEquiv` shifts `table1ToTauCetiPos` by
`24`. -/
@[simp] theorem f4LexEquiv_addNat (i : Fin 24) :
    f4LexEquiv (Fin.addNat i 24) = Fin.addNat (table1ToTauCetiPos i) 24 := by
  simp [f4LexEquiv]

/-- Inverse of `f4LexEquiv` on positive pinned root indices `Fin.castAdd 24 i`. -/
@[simp] theorem f4LexEquiv_symm_castAdd (i : Fin 24) :
    f4LexEquiv.symm (Fin.castAdd 24 i) = Fin.castAdd 24 (table1ToTauCetiPos.symm i) := by
  simp [f4LexEquiv, i.isLt]

/-- Inverse of `f4LexEquiv` on negative pinned root indices `Fin.addNat i 24`. -/
@[simp] theorem f4LexEquiv_symm_addNat (i : Fin 24) :
    f4LexEquiv.symm (Fin.addNat i 24) = Fin.addNat (table1ToTauCetiPos.symm i) 24 := by
  simp [f4LexEquiv]

private theorem f4OppositeRootIndex_eq_add_twentyFour (α : Fin 48) :
    f4OppositeRootIndex α = α + 24 := by
  rw [f4OppositeRootIndex_eq_reflectionPerm, f4SimplyConnectedRootDatum_reflectionPerm]
  revert α; decide

private theorem f4Root_opposite (α : Fin 48) : f4Root (f4OppositeRootIndex α) = -f4Root α := by
  rw [← f4SimplyConnectedRootDatum_root, f4OppositeRootIndex_eq_reflectionPerm,
    f4SimplyConnectedRootDatum.root_reflectionPerm,
    f4SimplyConnectedRootDatum.reflection_apply_self, f4SimplyConnectedRootDatum_root]

/-- `f4OppositeRootIndex` conjugates across `f4LexEquiv` to half-turn shift `+ 24` on `Fin 48`. -/
@[simp] theorem f4OppositeRootIndex_f4LexEquiv (x : Fin 48) :
    f4OppositeRootIndex (f4LexEquiv x) = f4LexEquiv (x + 24) := by
  rw [f4OppositeRootIndex_eq_add_twentyFour]; revert x; decide

/-- Opposite of a positive Table 1 root index `f4LexEquiv (Fin.castAdd 24 i)`. -/
theorem f4OppositeRootIndex_f4LexEquiv_castAdd (i : Fin 24) :
    f4OppositeRootIndex (f4LexEquiv (Fin.castAdd 24 i)) = f4LexEquiv (Fin.addNat i 24) := by
  rw [f4OppositeRootIndex_f4LexEquiv]; congr 1; revert i; decide

/-- Opposite of a negative Table 1 root index `f4LexEquiv (Fin.addNat i 24)`. -/
theorem f4OppositeRootIndex_f4LexEquiv_addNat (i : Fin 24) :
    f4OppositeRootIndex (f4LexEquiv (Fin.addNat i 24)) = f4LexEquiv (Fin.castAdd 24 i) := by
  rw [f4OppositeRootIndex_f4LexEquiv]; congr 1; revert i; decide

/-- Four-tuple coordinate representation of `f4Root α` for fast computable lookup. -/
@[expose] def f4Root4 (α : Fin 48) : ℤ × ℤ × ℤ × ℤ :=
  match α.1 with
  | 0 => (2, -1, 0, 0)   | 1 => (-1, 2, -2, 0)  | 2 => (0, -1, 2, -1)  | 3 => (0, 0, -1, 2)
  | 4 => (0, -1, 1, 1)   | 5 => (-1, 1, 0, -1)  | 6 => (-1, 1, -1, 1)  | 7 => (-1, 0, 2, -2)
  | 8 => (-1, 0, 1, 0)   | 9 => (-1, 0, 0, 2)   | 10 => (1, 1, -2, 0)  | 11 => (1, 0, 0, -1)
  | 12 => (1, 0, -1, 1)  | 13 => (1, -1, 2, -2) | 14 => (1, -1, 1, 0)  | 15 => (1, -1, 0, 2)
  | 16 => (0, 1, 0, -2)  | 17 => (0, 1, -1, 0)  | 18 => (0, 1, -2, 2)  | 19 => (0, 0, 1, -1)
  | 20 => (0, 0, 0, 1)   | 21 => (0, -1, 2, 0)  | 22 => (-1, 1, 0, 0)  | 23 => (1, 0, 0, 0)
  | 24 => (-2, 1, 0, 0)  | 25 => (1, -2, 2, 0)  | 26 => (0, 1, -2, 1)  | 27 => (0, 0, 1, -2)
  | 28 => (0, 1, -1, -1) | 29 => (1, -1, 0, 1)  | 30 => (1, -1, 1, -1) | 31 => (1, 0, -2, 2)
  | 32 => (1, 0, -1, 0)  | 33 => (1, 0, 0, -2)  | 34 => (-1, -1, 2, 0) | 35 => (-1, 0, 0, 1)
  | 36 => (-1, 0, 1, -1) | 37 => (-1, 1, -2, 2) | 38 => (-1, 1, -1, 0) | 39 => (-1, 1, 0, -2)
  | 40 => (0, -1, 0, 2)  | 41 => (0, -1, 1, 0)  | 42 => (0, -1, 2, -2) | 43 => (0, 0, -1, 1)
  | 44 => (0, 0, 0, -1)  | 45 => (0, 1, -2, 0)  | 46 => (1, -1, 0, 0)  | 47 => (-1, 0, 0, 0)
  | _ => (0, 0, 0, 0)

/-- Inverse coordinate lookup candidate for `f4Root4`. -/
@[expose] def candRoot4 : ℤ × ℤ × ℤ × ℤ → Fin 48
  | (2, -1, 0, 0) => 0   | (-1, 2, -2, 0) => 1  | (0, -1, 2, -1) => 2  | (0, 0, -1, 2) => 3
  | (0, -1, 1, 1) => 4   | (-1, 1, 0, -1) => 5  | (-1, 1, -1, 1) => 6  | (-1, 0, 2, -2) => 7
  | (-1, 0, 1, 0) => 8   | (-1, 0, 0, 2) => 9   | (1, 1, -2, 0) => 10  | (1, 0, 0, -1) => 11
  | (1, 0, -1, 1) => 12  | (1, -1, 2, -2) => 13 | (1, -1, 1, 0) => 14  | (1, -1, 0, 2) => 15
  | (0, 1, 0, -2) => 16  | (0, 1, -1, 0) => 17  | (0, 1, -2, 2) => 18  | (0, 0, 1, -1) => 19
  | (0, 0, 0, 1) => 20   | (0, -1, 2, 0) => 21  | (-1, 1, 0, 0) => 22  | (1, 0, 0, 0) => 23
  | (-2, 1, 0, 0) => 24  | (1, -2, 2, 0) => 25  | (0, 1, -2, 1) => 26  | (0, 0, 1, -2) => 27
  | (0, 1, -1, -1) => 28 | (1, -1, 0, 1) => 29  | (1, -1, 1, -1) => 30 | (1, 0, -2, 2) => 31
  | (1, 0, -1, 0) => 32  | (1, 0, 0, -2) => 33  | (-1, -1, 2, 0) => 34 | (-1, 0, 0, 1) => 35
  | (-1, 0, 1, -1) => 36 | (-1, 1, -2, 2) => 37 | (-1, 1, -1, 0) => 38 | (-1, 1, 0, -2) => 39
  | (0, -1, 0, 2) => 40  | (0, -1, 1, 0) => 41  | (0, -1, 2, -2) => 42 | (0, 0, -1, 1) => 43
  | (0, 0, 0, -1) => 44  | (0, 1, -2, 0) => 45  | (1, -1, 0, 0) => 46  | (-1, 0, 0, 0) => 47
  | _ => 0

private theorem candRoot4_f4Root4 (γ : Fin 48) : candRoot4 (f4Root4 γ) = γ := by
  fin_cases γ <;> rfl

private theorem f4Root4_eq (α : Fin 48) :
    f4Root4 α = (f4Root α 0, f4Root α 1, f4Root α 2, f4Root α 3) := by fin_cases α <;> rfl

/-- Componentwise addition of integer quadruples. -/
@[expose] def add4 (x y : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

private theorem f4Root_eq_add_iff_f4Root4 (α β γ : Fin 48) :
    f4Root γ = f4Root α + f4Root β ↔ f4Root4 γ = add4 (f4Root4 α) (f4Root4 β) := by
  simp only [f4Root4_eq, add4]
  refine ⟨fun h ↦ by simp only [h, Pi.add_apply], fun h ↦ ?_⟩
  ext k; fin_cases k <;> simp_all

/-- Constant-time root-addition lookup in the pinned 48-root system `f4SimplyConnectedRootDatum`. -/
@[expose] def f4AddRoot (α β : Fin 48) : Option (Fin 48) :=
  let v := add4 (f4Root4 α) (f4Root4 β)
  let γ := candRoot4 v
  if f4Root4 γ == v then some γ else none

/-- `f4AddRoot α β` returns `some γ` if and only if `f4Root γ = f4Root α + f4Root β`. -/
@[simp] theorem f4AddRoot_eq_some_iff (α β γ : Fin 48) :
    f4AddRoot α β = some γ ↔ f4Root γ = f4Root α + f4Root β := by
  rw [f4Root_eq_add_iff_f4Root4]
  dsimp only [f4AddRoot]
  split_ifs with heq
  · rw [beq_iff_eq] at heq
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := Option.some.inj h; rwa [← h']
    · rw [← h, candRoot4_f4Root4]
  · refine ⟨fun h ↦ absurd h (by simp), fun h ↦ ?_⟩
    rw [← h, candRoot4_f4Root4, beq_self_eq_true] at heq
    exact absurd rfl heq

/-- Characterization of `f4AddRoot α β = some γ` via `f4SimplyConnectedRootDatum.root`. -/
theorem f4AddRoot_eq_some_iff_root (α β γ : Fin 48) :
    f4AddRoot α β = some γ ↔ f4SimplyConnectedRootDatum.root γ =
      f4SimplyConnectedRootDatum.root α + f4SimplyConnectedRootDatum.root β := by simp

/-- `f4AddRoot α β` returns `none` if and only if `f4Root α + f4Root β` is not a root. -/
@[simp] theorem f4AddRoot_eq_none_iff (α β : Fin 48) :
    f4AddRoot α β = none ↔ f4Root α + f4Root β ∉ Set.range f4Root := by
  cases h : f4AddRoot α β with
  | none =>
    simp only [true_iff]
    rintro ⟨γ, hγ⟩
    have hs := (f4AddRoot_eq_some_iff α β γ).mpr hγ
    rw [h] at hs; cases hs
  | some γ =>
    simp only [reduceCtorEq, false_iff, not_not]
    exact ⟨γ, (f4AddRoot_eq_some_iff α β γ).mp h⟩

/-- Characterization of `f4AddRoot α β = none` via `f4SimplyConnectedRootDatum.root`. -/
theorem f4AddRoot_eq_none_iff_root (α β : Fin 48) :
    f4AddRoot α β = none ↔ f4SimplyConnectedRootDatum.root α +
      f4SimplyConnectedRootDatum.root β ∉ Set.range f4SimplyConnectedRootDatum.root := by simp

/-- Commutativity of root addition `f4AddRoot`. -/
theorem f4AddRoot_comm (α β : Fin 48) : f4AddRoot α β = f4AddRoot β α := by
  cases h : f4AddRoot β α with
  | none => rw [f4AddRoot_eq_none_iff] at h ⊢; rwa [add_comm]
  | some γ => rw [f4AddRoot_eq_some_iff] at h ⊢; rw [h, add_comm]

/-- Compatibility of `f4AddRoot` with `f4OppositeRootIndex`. -/
theorem f4AddRoot_opposite (α β : Fin 48) :
    f4AddRoot (f4OppositeRootIndex α) (f4OppositeRootIndex β) =
      (f4AddRoot α β).map f4OppositeRootIndex := by
  cases h : f4AddRoot α β with
  | none =>
    simp only [Option.map_none, f4AddRoot_eq_none_iff] at h ⊢
    rintro ⟨δ, hδ⟩; refine h ⟨f4OppositeRootIndex δ, ?_⟩
    rw [f4Root_opposite, hδ, f4Root_opposite, f4Root_opposite]; abel
  | some γ =>
    simp only [Option.map_some, f4AddRoot_eq_some_iff] at h ⊢
    rw [f4Root_opposite, f4Root_opposite, f4Root_opposite, h]; abel

/-! ### 2. Extraspecial Sign Group and Root-Rescaling Coboundary -/

/-- The twenty independent signs $\pm 1 \in \mathbb{Z}^\times$ attached to the extraspecial pairs
of roots of type $F_4$ in Table 2 (`ε₁..ε₀, δ₁..δ₆, γ₁..γ₃, α₁`). -/
@[ext]
structure ExtraspecialSigns where
  /-- Sign $\epsilon_1$ for `(0001, 0010)`. -/ ε₁ : ℤˣ := 1
  /-- Sign $\epsilon_2$ for `(0001, 0110)`. -/ ε₂ : ℤˣ := 1
  /-- Sign $\epsilon_3$ for `(0001, 0120)`. -/ ε₃ : ℤˣ := 1
  /-- Sign $\epsilon_4$ for `(0001, 0121)`. -/ ε₄ : ℤˣ := 1
  /-- Sign $\epsilon_5$ for `(0001, 1110)`. -/ ε₅ : ℤˣ := 1
  /-- Sign $\epsilon_6$ for `(0001, 1120)`. -/ ε₆ : ℤˣ := 1
  /-- Sign $\epsilon_7$ for `(0001, 1121)`. -/ ε₇ : ℤˣ := 1
  /-- Sign $\epsilon_8$ for `(0001, 1220)`. -/ ε₈ : ℤˣ := 1
  /-- Sign $\epsilon_9$ for `(0001, 1221)`. -/ ε₉ : ℤˣ := 1
  /-- Sign $\epsilon_0$ for `(0001, 1231)`. -/ ε₀ : ℤˣ := 1
  /-- Sign $\delta_1$ for `(0010, 0100)`. -/ δ₁ : ℤˣ := 1
  /-- Sign $\delta_2$ for `(0010, 0110)`. -/ δ₂ : ℤˣ := 1
  /-- Sign $\delta_3$ for `(0010, 1100)`. -/ δ₃ : ℤˣ := 1
  /-- Sign $\delta_4$ for `(0010, 1110)`. -/ δ₄ : ℤˣ := 1
  /-- Sign $\delta_5$ for `(0010, 1221)`. -/ δ₅ : ℤˣ := 1
  /-- Sign $\delta_6$ for `(0010, 1232)`. -/ δ₆ : ℤˣ := 1
  /-- Sign $\gamma_1$ for `(0100, 1000)`. -/ γ₁ : ℤˣ := 1
  /-- Sign $\gamma_2$ for `(0100, 1120)`. -/ γ₂ : ℤˣ := 1
  /-- Sign $\gamma_3$ for `(0100, 1242)`. -/ γ₃ : ℤˣ := 1
  /-- Sign $\alpha_1$ for `(1000, 1342)`. -/ α₁ : ℤˣ := 1

/-- The all-positive choice of extraspecial signs (`+1` in every coordinate). -/
@[expose] def ExtraspecialSigns.allOnes : ExtraspecialSigns := {}

/-- Indexed lookup of the twenty extraspecial sign parameters (`0..19`). -/
@[expose] def ExtraspecialSigns.get (s : ExtraspecialSigns) (k : Fin 20) : ℤˣ :=
  match k.1 with
  | 0 => s.ε₁  | 1 => s.ε₂  | 2 => s.ε₃  | 3 => s.ε₄  | 4 => s.ε₅
  | 5 => s.ε₆  | 6 => s.ε₇  | 7 => s.ε₈  | 8 => s.ε₉  | 9 => s.ε₀
  | 10 => s.δ₁ | 11 => s.δ₂ | 12 => s.δ₃ | 13 => s.δ₄ | 14 => s.δ₅
  | 15 => s.δ₆ | 16 => s.γ₁ | 17 => s.γ₂ | 18 => s.γ₃ | 19 => s.α₁
  | _ => 1

/-- Extensionality of `ExtraspecialSigns` via `ExtraspecialSigns.get`. -/
theorem ExtraspecialSigns.ext_get {s₁ s₂ : ExtraspecialSigns}
    (h : ∀ k : Fin 20, s₁.get k = s₂.get k) : s₁ = s₂ := by
  cases s₁; cases s₂; simp only [mk.injEq]
  exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9,
    h 10, h 11, h 12, h 13, h 14, h 15, h 16, h 17, h 18, h 19⟩

/-- Bijection between `ExtraspecialSigns` and functions `Fin 20 → ℤˣ`. -/
def ExtraspecialSigns.getEquiv : ExtraspecialSigns ≃ (Fin 20 → ℤˣ) where
  toFun s := s.get
  invFun f :=
    { ε₁ := f 0, ε₂ := f 1, ε₃ := f 2, ε₄ := f 3, ε₅ := f 4,
      ε₆ := f 5, ε₇ := f 6, ε₈ := f 7, ε₉ := f 8, ε₀ := f 9,
      δ₁ := f 10, δ₂ := f 11, δ₃ := f 12, δ₄ := f 13, δ₅ := f 14,
      δ₆ := f 15, γ₁ := f 16, γ₂ := f 17, γ₃ := f 18, α₁ := f 19 }
  left_inv s := ExtraspecialSigns.ext_get fun k ↦ by fin_cases k <;> rfl
  right_inv f := funext fun k ↦ by fin_cases k <;> rfl

/-- Evaluation of `ExtraspecialSigns.getEquiv` is `ExtraspecialSigns.get`. -/
@[simp] theorem ExtraspecialSigns.getEquiv_apply (s : ExtraspecialSigns) (k : Fin 20) :
    s.getEquiv k = s.get k := by rfl

/-- Coordinate lookup on `ExtraspecialSigns.getEquiv.symm f` recovers `f`. -/
@[simp] theorem ExtraspecialSigns.get_getEquiv_symm (f : Fin 20 → ℤˣ) (k : Fin 20) :
    (ExtraspecialSigns.getEquiv.symm f).get k = f k :=
  congr_fun (ExtraspecialSigns.getEquiv.right_inv f) k

/-- Decidable equality on `ExtraspecialSigns`. -/
instance instDecidableEqExtraspecialSigns : DecidableEq ExtraspecialSigns :=
  ExtraspecialSigns.getEquiv.injective.decidableEq

/-- Finite-type instance on `ExtraspecialSigns` via `ExtraspecialSigns.getEquiv`. -/
instance instFintypeExtraspecialSigns : Fintype ExtraspecialSigns :=
  Fintype.ofEquiv (Fin 20 → ℤˣ) ExtraspecialSigns.getEquiv.symm

/-- There are $2^{20}$ choices of extraspecial signs in `ExtraspecialSigns`. -/
@[simp] theorem card_extraspecialSigns : Fintype.card ExtraspecialSigns = 2 ^ 20 := by
  rw [Fintype.card_congr ExtraspecialSigns.getEquiv, Fintype.card_fun, Fintype.card_units_int,
    Fintype.card_fin]

/-- Multiplicative identity on `ExtraspecialSigns` (`ExtraspecialSigns.allOnes`). -/
instance instOneExtraspecialSigns : One ExtraspecialSigns := ⟨ExtraspecialSigns.allOnes⟩

/-- Componentwise multiplication of the twenty sign fields on `ExtraspecialSigns`. -/
instance instMulExtraspecialSigns : Mul ExtraspecialSigns where
  mul s₁ s₂ :=
    { ε₁ := s₁.ε₁ * s₂.ε₁, ε₂ := s₁.ε₂ * s₂.ε₂, ε₃ := s₁.ε₃ * s₂.ε₃, ε₄ := s₁.ε₄ * s₂.ε₄,
      ε₅ := s₁.ε₅ * s₂.ε₅, ε₆ := s₁.ε₆ * s₂.ε₆, ε₇ := s₁.ε₇ * s₂.ε₇, ε₈ := s₁.ε₈ * s₂.ε₈,
      ε₉ := s₁.ε₉ * s₂.ε₉, ε₀ := s₁.ε₀ * s₂.ε₀, δ₁ := s₁.δ₁ * s₂.δ₁, δ₂ := s₁.δ₂ * s₂.δ₂,
      δ₃ := s₁.δ₃ * s₂.δ₃, δ₄ := s₁.δ₄ * s₂.δ₄, δ₅ := s₁.δ₅ * s₂.δ₅, δ₆ := s₁.δ₆ * s₂.δ₆,
      γ₁ := s₁.γ₁ * s₂.γ₁, γ₂ := s₁.γ₂ * s₂.γ₂, γ₃ := s₁.γ₃ * s₂.γ₃, α₁ := s₁.α₁ * s₂.α₁ }

/-- Inversion on `ExtraspecialSigns` (`s⁻¹ = s`, since every unit in `ℤˣ` squares to `1`). -/
instance instInvExtraspecialSigns : Inv ExtraspecialSigns := ⟨id⟩

/-- `(1 : ExtraspecialSigns)` is `ExtraspecialSigns.allOnes`. -/
@[simp] theorem ExtraspecialSigns.one_eq_allOnes :
    (1 : ExtraspecialSigns) = ExtraspecialSigns.allOnes := by rfl

/-- Every element of `ExtraspecialSigns` is its own inverse. -/
@[simp] theorem ExtraspecialSigns.inv_eq_self (s : ExtraspecialSigns) : s⁻¹ = s := by rfl

/-- Coordinate lookup on `ExtraspecialSigns.allOnes` is `1`. -/
@[simp] theorem ExtraspecialSigns.allOnes_get (k : Fin 20) :
    ExtraspecialSigns.allOnes.get k = 1 := by fin_cases k <;> rfl

/-- Coordinate lookup on `s₁ * s₂` multiplies coordinates in `ℤˣ`. -/
@[simp] theorem ExtraspecialSigns.mul_get (s₁ s₂ : ExtraspecialSigns) (k : Fin 20) :
    (s₁ * s₂).get k = s₁.get k * s₂.get k := by fin_cases k <;> rfl

/-- Squaring any `ExtraspecialSigns` yields `ExtraspecialSigns.allOnes`. -/
@[simp] theorem ExtraspecialSigns.mul_self (s : ExtraspecialSigns) :
    s * s = ExtraspecialSigns.allOnes :=
  ExtraspecialSigns.ext_get fun k ↦ by simp

/-- Elementary abelian $2$-group structure on `ExtraspecialSigns`. -/
instance instCommGroupExtraspecialSigns : CommGroup ExtraspecialSigns where
  mul_assoc a b c := ExtraspecialSigns.ext_get fun k ↦ by simp [mul_assoc]
  one_mul a := ExtraspecialSigns.ext_get fun k ↦ by simp
  mul_one a := ExtraspecialSigns.ext_get fun k ↦ by simp
  inv_mul_cancel a := by simp
  mul_comm a b := ExtraspecialSigns.ext_get fun k ↦ by simp [mul_comm]

private def prodMap {α : Type*} (f : α → ℤˣ) : List α → ℤˣ
  | [] => 1
  | x :: xs => f x * prodMap f xs

private theorem prodMap_mul {α : Type*} (f g : α → ℤˣ) (l : List α) :
    prodMap (fun x ↦ f x * g x) l = prodMap f l * prodMap g l := by
  induction l with | nil => simp [prodMap] | cons x xs ih => simp [prodMap, ih]; ac_rfl

/-- Evaluate a 20-bit parity mask on `ExtraspecialSigns`. -/
def ExtraspecialSigns.evalMask (s : ExtraspecialSigns) (m : BitVec 20) : ℤˣ :=
  prodMap (fun k ↦ if m.getLsbD k.1 then s.get k else 1) (List.finRange 20)

/-- Evaluate an explicit list of extraspecial sign indices on `ExtraspecialSigns`. -/
def ExtraspecialSigns.evalList (s : ExtraspecialSigns) (l : List (Fin 20)) : ℤˣ :=
  prodMap s.get l

/-- Evaluating `ExtraspecialSigns.evalList` on the empty list gives `1`. -/
@[simp] theorem ExtraspecialSigns.evalList_nil (s : ExtraspecialSigns) : s.evalList [] = 1 := by
  rfl

/-- Evaluating `ExtraspecialSigns.evalList` on `k :: ks` multiplies `s.get k` by
`s.evalList ks`. -/
@[simp] theorem ExtraspecialSigns.evalList_cons (s : ExtraspecialSigns) (k : Fin 20)
    (ks : List (Fin 20)) : s.evalList (k :: ks) = s.get k * s.evalList ks := by rfl

private theorem prodMap_filter (s : ExtraspecialSigns) (p : Fin 20 → Bool) (l : List (Fin 20)) :
    prodMap (fun k ↦ if p k then s.get k else 1) l = prodMap s.get (l.filter p) := by
  induction l with
  | nil => simp [prodMap]
  | cons x xs ih => by_cases hx : p x <;> simp [prodMap, hx, ih]

/-- `evalMask` agrees with `evalList` on the filtered active bits of the mask. -/
theorem ExtraspecialSigns.evalMask_eq_evalList (s : ExtraspecialSigns) (m : BitVec 20) :
    s.evalMask m = s.evalList ((List.finRange 20).filter (fun k ↦ m.getLsbD k.1)) :=
  prodMap_filter s _ _

private theorem ite_mul_ite_xor (a b : Bool) (u : ℤˣ) :
    (if (a != b) then u else 1) = (if a then u else 1) * (if b then u else 1) := by
  rcases a with _ | _ <;> rcases b with _ | _ <;> simp

/-- `evalMask` converts bitwise XOR of masks into multiplication in `ℤˣ`. -/
theorem ExtraspecialSigns.evalMask_xor (s : ExtraspecialSigns) (m₁ m₂ : BitVec 20) :
    s.evalMask (m₁ ^^^ m₂) = s.evalMask m₁ * s.evalMask m₂ := by
  simp only [ExtraspecialSigns.evalMask, BitVec.getLsbD_xor, ite_mul_ite_xor]
  exact prodMap_mul _ _ _

/-- `evalMask` is multiplicative in `ExtraspecialSigns`. -/
@[simp] theorem ExtraspecialSigns.mul_evalMask (s₁ s₂ : ExtraspecialSigns) (m : BitVec 20) :
    (s₁ * s₂).evalMask m = s₁.evalMask m * s₂.evalMask m := by
  have hite : ∀ k : Fin 20, (if m.getLsbD k.1 then s₁.get k * s₂.get k else 1) =
      (if m.getLsbD k.1 then s₁.get k else 1) * (if m.getLsbD k.1 then s₂.get k else 1) :=
    fun k ↦ by cases m.getLsbD k.1 <;> simp
  simp only [ExtraspecialSigns.evalMask, ExtraspecialSigns.mul_get, hite]
  exact prodMap_mul _ _ _

/-- `evalMask` at the zero mask is `1`. -/
@[simp] theorem ExtraspecialSigns.evalMask_zero (s : ExtraspecialSigns) : s.evalMask 0#20 = 1 := by
  have h : (List.finRange 20).filter (fun k ↦ (0#20).getLsbD k.1) = [] := by decide
  rw [ExtraspecialSigns.evalMask_eq_evalList, h]; rfl

/-- `evalMask` evaluated on `ExtraspecialSigns.allOnes` is `1`. -/
@[simp] theorem ExtraspecialSigns.evalMask_allOnes (m : BitVec 20) :
    ExtraspecialSigns.allOnes.evalMask m = 1 := by
  have hprod : ∀ l : List (Fin 20), prodMap ExtraspecialSigns.allOnes.get l = 1 := fun l ↦ by
    induction l with | nil => rfl | cons x xs ih => simp [prodMap, ih]
  rw [ExtraspecialSigns.evalMask_eq_evalList]; exact hprod _

/-- The 20-bit sign mask attached to each positive root (in pinned order `0..23`). -/
@[expose] def posRootMask : Fin 24 → BitVec 20 := ![
  0x0, 0x0, 0x0, 0x0, 0x1, 0x400, 0x402, 0xc00, 0xc04, 0xc0c, 0x10000, 0x11000,
  0x11010, 0x13000, 0x13020, 0x13060, 0x33000, 0x33080, 0x33180, 0x37080, 0x37280,
  0x3f280, 0x7f280, 0xff280]

private def posRootList (i : Fin 24) : List (Fin 20) :=
  match i.1 with
  | 0 => [] | 1 => [] | 2 => [] | 3 => [] | 4 => [0] | 5 => [10] | 6 => [1, 10] | 7 => [10, 11]
  | 8 => [2, 10, 11] | 9 => [2, 3, 10, 11] | 10 => [16] | 11 => [12, 16] | 12 => [4, 12, 16]
  | 13 => [12, 13, 16] | 14 => [5, 12, 13, 16] | 15 => [5, 6, 12, 13, 16]
  | 16 => [12, 13, 16, 17] | 17 => [7, 12, 13, 16, 17] | 18 => [7, 8, 12, 13, 16, 17]
  | 19 => [7, 12, 13, 14, 16, 17] | 20 => [7, 9, 12, 13, 14, 16, 17]
  | 21 => [7, 9, 12, 13, 14, 15, 16, 17] | 22 => [7, 9, 12, 13, 14, 15, 16, 17, 18]
  | 23 => [7, 9, 12, 13, 14, 15, 16, 17, 18, 19] | _ => []

private theorem filter_posRootMask_eq (i : Fin 24) :
    (List.finRange 20).filter (fun k ↦ (posRootMask i).getLsbD k.1) = posRootList i := by
  revert i; decide

/-- Explicit rescaling signs on the 24 positive roots (in pinned order `0..23`) realizing
arbitrary Table 2 signs `s` from the all-positive system. -/
def ExtraspecialSigns.posRootSign (s : ExtraspecialSigns) (i : Fin 24) : ℤˣ :=
  match i.1 with
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => s.ε₁ | 5 => s.δ₁ | 6 => s.δ₁ * s.ε₂
  | 7 => s.δ₁ * s.δ₂ | 8 => s.δ₁ * s.δ₂ * s.ε₃ | 9 => s.δ₁ * s.δ₂ * s.ε₃ * s.ε₄
  | 10 => s.γ₁ | 11 => s.γ₁ * s.δ₃ | 12 => s.γ₁ * s.δ₃ * s.ε₅ | 13 => s.γ₁ * s.δ₃ * s.δ₄
  | 14 => s.γ₁ * s.δ₃ * s.δ₄ * s.ε₆ | 15 => s.γ₁ * s.δ₃ * s.δ₄ * s.ε₆ * s.ε₇
  | 16 => s.γ₁ * s.γ₂ * s.δ₃ * s.δ₄ | 17 => s.γ₁ * s.γ₂ * s.δ₃ * s.δ₄ * s.ε₈
  | 18 => s.γ₁ * s.γ₂ * s.δ₃ * s.δ₄ * s.ε₈ * s.ε₉
  | 19 => s.γ₁ * s.γ₂ * s.δ₃ * s.δ₄ * s.δ₅ * s.ε₈
  | 20 => s.γ₁ * s.γ₂ * s.δ₃ * s.δ₄ * s.δ₅ * s.ε₀ * s.ε₈
  | 21 => s.γ₁ * s.γ₂ * s.δ₃ * s.δ₄ * s.δ₅ * s.δ₆ * s.ε₀ * s.ε₈
  | 22 => s.γ₁ * s.γ₂ * s.γ₃ * s.δ₃ * s.δ₄ * s.δ₅ * s.δ₆ * s.ε₀ * s.ε₈
  | 23 => s.α₁ * s.γ₁ * s.γ₂ * s.γ₃ * s.δ₃ * s.δ₄ * s.δ₅ * s.δ₆ * s.ε₀ * s.ε₈
  | _ => 1

/-- `posRootSign` equals `evalMask` on `posRootMask`. -/
theorem ExtraspecialSigns.posRootSign_eq_evalMask (s : ExtraspecialSigns) (i : Fin 24) :
    s.posRootSign i = s.evalMask (posRootMask i) := by
  rw [ExtraspecialSigns.evalMask_eq_evalList, filter_posRootMask_eq]
  fin_cases i <;>
    simp [ExtraspecialSigns.posRootSign, posRootList, ExtraspecialSigns.evalList, prodMap,
      ExtraspecialSigns.get] <;> ac_rfl

/-- `posRootSign` is multiplicative in `ExtraspecialSigns`. -/
@[simp] theorem ExtraspecialSigns.mul_posRootSign (s₁ s₂ : ExtraspecialSigns) (i : Fin 24) :
    (s₁ * s₂).posRootSign i = s₁.posRootSign i * s₂.posRootSign i := by
  simp [ExtraspecialSigns.posRootSign_eq_evalMask]

/-- `posRootSign` on `ExtraspecialSigns.allOnes` is `1`. -/
@[simp] theorem ExtraspecialSigns.allOnes_posRootSign (i : Fin 24) :
    ExtraspecialSigns.allOnes.posRootSign i = 1 := by
  simp [ExtraspecialSigns.posRootSign_eq_evalMask]

/-- Rescaling sign on all 48 roots of `f4SimplyConnectedRootDatum` (symmetric under negation). -/
def ExtraspecialSigns.rootSign (s : ExtraspecialSigns) (α : Fin 48) : ℤˣ :=
  s.posRootSign ⟨α.1 % 24, Nat.mod_lt _ (by decide)⟩

/-- `rootSign` expressed via `evalMask` and `posRootMask`. -/
theorem ExtraspecialSigns.rootSign_eq_evalMask (s : ExtraspecialSigns) (α : Fin 48) :
    s.rootSign α = s.evalMask (posRootMask ⟨α.1 % 24, Nat.mod_lt _ (by decide)⟩) :=
  s.posRootSign_eq_evalMask _

/-- `rootSign` is multiplicative in `ExtraspecialSigns`. -/
@[simp] theorem ExtraspecialSigns.mul_rootSign (s₁ s₂ : ExtraspecialSigns) (α : Fin 48) :
    (s₁ * s₂).rootSign α = s₁.rootSign α * s₂.rootSign α := by simp [ExtraspecialSigns.rootSign]

/-- `rootSign` on `ExtraspecialSigns.allOnes` is `1` for every root. -/
@[simp] theorem ExtraspecialSigns.allOnes_rootSign (α : Fin 48) :
    ExtraspecialSigns.allOnes.rootSign α = 1 := by simp [ExtraspecialSigns.rootSign]

/-- Every `rootSign` squares to `1` in `ℤˣ`. -/
theorem ExtraspecialSigns.rootSign_mul_self (s : ExtraspecialSigns) (α : Fin 48) :
    s.rootSign α * s.rootSign α = 1 := Int.units_mul_self _

/-- Every coerced `(s.rootSign α : ℤ)` squares to `1` in `ℤ`. -/
theorem ExtraspecialSigns.val_rootSign_mul_self (s : ExtraspecialSigns) (α : Fin 48) :
    (s.rootSign α : ℤ) * (s.rootSign α : ℤ) = 1 := by
  rw [← Units.val_mul, s.rootSign_mul_self α, Units.val_one]

/-- Every coerced `(s.rootSign α : ℤ)` has absolute value `1`. -/
@[simp] theorem ExtraspecialSigns.abs_val_rootSign (s : ExtraspecialSigns) (α : Fin 48) :
    |(s.rootSign α : ℤ)| = 1 := by
  rcases Int.units_eq_one_or (s.rootSign α) with h | h <;> simp [h]

/-- `rootSign` is invariant under passing to the opposite root `f4OppositeRootIndex α`. -/
@[simp] theorem ExtraspecialSigns.rootSign_opposite (s : ExtraspecialSigns) (α : Fin 48) :
    s.rootSign (f4OppositeRootIndex α) = s.rootSign α := by
  rw [f4OppositeRootIndex_eq_add_twentyFour]; dsimp only [ExtraspecialSigns.rootSign]
  congr 1; revert α; decide

/-! ### 3. Tables 5 and 6, Structure Constants, and Symmetry Identities -/

/-- Table 5 of Kolesnikov–Polovinkina: structure constants $N_{r, s}$ for positive roots
$r, s \in F_4^+$ (in Table 1 lexicographic order) when all extraspecial constants are positive. -/
@[expose] def f4Table5 : Fin 24 → Fin 24 → ℤ := ![
  ![ 0,  1,  0,  0,  1,  0,  1,  2,  0,  0,  0,  1,  0,  1,  2,  0,  1,  2,  0,  1,  0,  0,  0,  0],
  ![-1,  0,  0,  1,  2,  1,  0,  0,  0,  0,  1,  2,  1,  0,  0,  0,  0,  1,  1,  0,  2,  0,  0,  0],
  ![ 0,  0,  0,  1,  1,  2,  0,  0,  0,  0,  1,  1,  2,  0,  0,  0, -1, -1,  0, -2,  0,  0,  0,  0],
  ![ 0, -1, -1,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  1,  1,  1,  0,  0,  0,  0,  0,  1,  0,  0],
  ![-1, -2, -1,  0,  0,  0,  0,  0,  0,  1,  0, -2, -1,  0,  1,  1,  0,  0,  0,  0, -2,  0,  0,  0],
  ![ 0, -1, -2,  0,  0,  0,  0,  0,  0,  1,  0, -1, -2, -1, -1,  0,  0,  0,  0,  2,  0,  0,  0,  0],
  ![-1,  0,  0,  0,  0,  0,  0,  0,  0,  1,  1,  0, -1,  0,  0,  1,  0,  0,  1,  0,  0,  0,  0,  0],
  ![-2,  0,  0,  0,  0,  0,  0,  0,  0,  1,  1,  1, -1,  0, -2,  0,  0, -2,  0,  0,  0,  0,  0,  0],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  1,  1,  0,  1,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0],
  ![ 0,  0,  0, -1, -1, -1, -1, -1, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0],
  ![ 0, -1, -1,  0,  0,  0, -1, -1, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0],
  ![-1, -2, -1,  0,  2,  1,  0, -1, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  2,  0,  0,  0],
  ![ 0, -1, -2,  0,  1,  2,  1,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -2,  0,  0,  0,  0],
  ![-1,  0,  0, -1,  0,  1,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0],
  ![-2,  0,  0, -1, -1,  1,  0,  2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  2,  0,  0,  0,  0,  0,  0],
  ![ 0,  0,  0, -1, -1,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0],
  ![-1,  0,  1,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0],
  ![-2, -1,  1,  0,  0,  0,  0,  2,  0,  0,  0,  0,  0,  0, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0],
  ![ 0, -1,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
  ![-1,  0,  2,  0,  0, -2,  0,  0,  0,  0,  0,  0,  2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
  ![ 0, -2,  0,  0,  2,  0,  0,  0,  0,  0,  0, -2,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
  ![ 0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0]]

/-- Table 6 of Kolesnikov–Polovinkina: strictly upper-triangular structure constants $N_{r, -s}$
for positive roots $r \prec s$ (in Table 1 lexicographic order) when all extraspecial constants are
positive. -/
@[expose] def f4Table6 : Fin 24 → Fin 24 → ℤ := ![
  ![ 0,  0, -1,  0,  0, -1,  0, -2, -1,  0,  0,  0, -1,  0, -2, -1,  0, -2, -1,  0, -1,  0,  0,  0],
  ![ 0,  0,  1,  0, -2,  0, -1, -1,  0,  0,  0, -2,  0, -1, -1,  0,  0,  0,  0, -1, -2, -1,  0,  0],
  ![ 0,  0,  0,  0,  0, -2,  0, -1, -1,  0,  0,  0, -2,  0, -1, -1,  0,  0,  0,  2,  1,  1,  0,  0],
  ![ 0,  0,  0,  0,  1,  1,  0,  0,  0,  0, -1,  0,  0,  0,  0,  0, -1, -1, -1,  0,  0,  0, -1,  0],
  ![ 0,  0,  0,  0,  0,  1,  1,  1,  0,  0,  0, -2,  0,  0,  0,  0,  1,  1,  0, -1, -2,  0,  1,  0],
  ![ 0,  0,  0,  0,  0,  0,  0,  1,  1,  0,  0,  0, -2,  0,  0,  0,  0,  1,  1,  2,  1,  0, -1,  0],
  ![ 0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0, -1,  0,  0, -1,  0,  0,  1,  0, -1, -1,  0],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  0,  0,  0,  0, -2,  0,  0, -2,  0, -1,  1,  1,  1,  0],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0, -1,  0,  0, -1,  0, -1, -1, -1,  0],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  1,  1,  1,  1,  1,  0,  0,  0,  0,  0,  0,  0, -1],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  1,  0,  0,  0,  1,  1,  1,  0,  0,  0,  0,  1],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  1,  1,  0, -1, -1,  0,  1,  2,  0,  0, -1],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  1,  0, -1, -1, -2, -1,  0,  0,  1],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  1,  0,  0, -1,  0,  1,  0,  1],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  2,  0,  1, -1, -1,  0, -1],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  1,  1,  0,  1],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0, -1,  0,  0,  1, -1],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  1, -1,  0, -1,  1],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1,  0,  1, -1],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -1,  1, -1],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -1,  1],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1, -1],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  1],
  ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0,  0]]

/-- Complete $48 \times 48$ table of structure constants for the all-positive extraspecial choice,
assembled from Tables 5 and 6 via skew-symmetry and the Chevalley involution. -/
@[expose] def f4PosStructureConstant (α β : Fin 48) : ℤ :=
  match f4LexEquiv.symm α, f4LexEquiv.symm β with
  | ⟨i, hi⟩, ⟨j, hj⟩ =>
    if hi' : i < 24 then
      if hj' : j < 24 then f4Table5 ⟨i, hi'⟩ ⟨j, hj'⟩
      else
        let j' : Fin 24 := ⟨j - 24, by omega⟩
        if (⟨i, hi'⟩ : Fin 24) ≤ j' then f4Table6 ⟨i, hi'⟩ j' else f4Table6 j' ⟨i, hi'⟩
    else
      let i' : Fin 24 := ⟨i - 24, by omega⟩
      if hj' : j < 24 then
        if (⟨j, hj'⟩ : Fin 24) ≤ i' then -f4Table6 ⟨j, hj'⟩ i' else -f4Table6 i' ⟨j, hj'⟩
      else -f4Table5 i' ⟨j - 24, by omega⟩

/-- Unfolding identity for `f4PosStructureConstant`. -/
theorem f4PosStructureConstant_def (α β : Fin 48) :
    f4PosStructureConstant α β =
      match f4LexEquiv.symm α, f4LexEquiv.symm β with
      | ⟨i, hi⟩, ⟨j, hj⟩ =>
        if hi' : i < 24 then
          if hj' : j < 24 then f4Table5 ⟨i, hi'⟩ ⟨j, hj'⟩
          else
            let j' : Fin 24 := ⟨j - 24, by omega⟩
            if (⟨i, hi'⟩ : Fin 24) ≤ j' then f4Table6 ⟨i, hi'⟩ j' else f4Table6 j' ⟨i, hi'⟩
        else
          let i' : Fin 24 := ⟨i - 24, by omega⟩
          if hj' : j < 24 then
            if (⟨j, hj'⟩ : Fin 24) ≤ i' then -f4Table6 ⟨j, hj'⟩ i' else -f4Table6 i' ⟨j, hj'⟩
          else -f4Table5 i' ⟨j - 24, by omega⟩ := by rfl

/-- On pairs of positive roots in Table 1 order, `f4PosStructureConstant` equals `f4Table5`. -/
theorem f4PosStructureConstant_pos_pos (i j : Fin 24) :
    f4PosStructureConstant (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.castAdd 24 j)) =
      f4Table5 i j := by fin_cases i <;> (revert j; decide)

/-- For $0 \prec r_i \prec r_j$, `f4PosStructureConstant` at $(r_i, -r_j)$ equals `f4Table6 i j`. -/
theorem f4PosStructureConstant_pos_neg (i j : Fin 24) (hij : i < j) :
    f4PosStructureConstant (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.addNat j 24)) =
      f4Table6 i j := by fin_cases i <;> (revert j hij; decide)

private theorem f4Table5_eq_zero_of_add_none (i j : Fin 24)
    (h : f4AddRoot (Fin.castAdd 24 (f4LexToPos i)) (Fin.castAdd 24 (f4LexToPos j)) = none) :
    f4Table5 i j = 0 := by fin_cases i <;> (revert j h; decide)

private theorem f4Table6_eq_zero_of_add_none (i j : Fin 24) (hij : i ≤ j)
    (h : f4AddRoot (Fin.castAdd 24 (f4LexToPos i)) (Fin.addNat (f4LexToPos j) 24) = none) :
    f4Table6 i j = 0 := by fin_cases i <;> (revert j hij h; decide)

private theorem f4Table5_skew (i j : Fin 24) : f4Table5 j i = -f4Table5 i j := by
  fin_cases i <;> (revert j; decide)

private theorem f4Table6_diag (i : Fin 24) : f4Table6 i i = 0 := by revert i; decide

private theorem f4LexEquiv_symm_opposite (α : Fin 48) :
    f4LexEquiv.symm (f4OppositeRootIndex α) = f4LexEquiv.symm α + 24 := by
  apply f4LexEquiv.injective
  rw [Equiv.apply_symm_apply, ← f4OppositeRootIndex_f4LexEquiv, Equiv.apply_symm_apply]

private theorem fin48_cases (x : Fin 48) :
    (∃ i : Fin 24, x = Fin.castAdd 24 i) ∨ (∃ i : Fin 24, x = Fin.addNat i 24) := by
  by_cases hx : x.1 < 24
  · exact Or.inl ⟨⟨x.1, hx⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨x.1 - 24, by omega⟩, Fin.ext (by simp; omega)⟩

private theorem castAdd_add24 (i : Fin 24) :
    (Fin.castAdd 24 i + 24 : Fin 48) = Fin.addNat i 24 := by revert i; decide

private theorem addNat_add24 (i : Fin 24) :
    (Fin.addNat i 24 + 24 : Fin 48) = Fin.castAdd 24 i := by revert i; decide

private theorem f4OppositeRootIndex_castAdd_f4LexToPos (i : Fin 24) :
    f4OppositeRootIndex (Fin.castAdd 24 (f4LexToPos i)) = Fin.addNat (f4LexToPos i) 24 := by
  rw [f4OppositeRootIndex_eq_add_twentyFour]; exact castAdd_add24 (f4LexToPos i)

private theorem f4OppositeRootIndex_addNat_f4LexToPos (i : Fin 24) :
    f4OppositeRootIndex (Fin.addNat (f4LexToPos i) 24) = Fin.castAdd 24 (f4LexToPos i) := by
  rw [f4OppositeRootIndex_eq_add_twentyFour]; exact addNat_add24 (f4LexToPos i)

private theorem f4AddRoot_swap_pos_neg_none {i j : Fin 24}
    (h : f4AddRoot (Fin.castAdd 24 (f4LexToPos i)) (Fin.addNat (f4LexToPos j) 24) = none) :
    f4AddRoot (Fin.castAdd 24 (f4LexToPos j)) (Fin.addNat (f4LexToPos i) 24) = none := by
  have hopp := f4AddRoot_opposite (Fin.castAdd 24 (f4LexToPos i)) (Fin.addNat (f4LexToPos j) 24)
  rw [h, Option.map_none, f4OppositeRootIndex_castAdd_f4LexToPos,
    f4OppositeRootIndex_addNat_f4LexToPos, f4AddRoot_comm] at hopp
  exact hopp

/-- `f4PosStructureConstant α β` vanishes whenever `α + β` is not a root. -/
theorem f4PosStructureConstant_eq_zero_of_add_none (α β : Fin 48)
    (h : f4AddRoot α β = none) : f4PosStructureConstant α β = 0 := by
  have hα : α = f4LexEquiv (f4LexEquiv.symm α) := (Equiv.apply_symm_apply _ _).symm
  have hβ : β = f4LexEquiv (f4LexEquiv.symm β) := (Equiv.apply_symm_apply _ _).symm
  dsimp only [f4PosStructureConstant]
  rcases fin48_cases (f4LexEquiv.symm α) with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
    rcases fin48_cases (f4LexEquiv.symm β) with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [hi] at hα ⊢; rw [hj] at hβ ⊢
    rw [f4LexEquiv_castAdd, ← f4LexToPos_eq_table1ToTauCetiPos] at hα hβ; rw [hα, hβ] at h
    simp only [Fin.val_castAdd, i.isLt, j.isLt, ↓reduceDIte, Fin.eta]
    exact f4Table5_eq_zero_of_add_none i j h
  · rw [hi] at hα ⊢; rw [hj] at hβ ⊢
    rw [f4LexEquiv_castAdd, ← f4LexToPos_eq_table1ToTauCetiPos] at hα
    rw [f4LexEquiv_addNat, ← f4LexToPos_eq_table1ToTauCetiPos] at hβ; rw [hα, hβ] at h
    have hnj : ¬ j.1 + 24 < 24 := by omega
    simp only [Fin.val_castAdd, Fin.val_addNat, i.isLt, hnj, ↓reduceDIte, Nat.add_sub_cancel,
      Fin.eta]
    split_ifs with hle
    · exact f4Table6_eq_zero_of_add_none i j hle h
    · exact f4Table6_eq_zero_of_add_none j i (le_of_not_ge hle) (f4AddRoot_swap_pos_neg_none h)
  · rw [hi] at hα ⊢; rw [hj] at hβ ⊢
    rw [f4LexEquiv_addNat, ← f4LexToPos_eq_table1ToTauCetiPos] at hα
    rw [f4LexEquiv_castAdd, ← f4LexToPos_eq_table1ToTauCetiPos] at hβ; rw [hα, hβ] at h
    have hni : ¬ i.1 + 24 < 24 := by omega
    simp only [Fin.val_castAdd, Fin.val_addNat, hni, j.isLt, ↓reduceDIte, Nat.add_sub_cancel,
      Fin.eta]
    rw [f4AddRoot_comm] at h
    split_ifs with hle
    · rw [f4Table6_eq_zero_of_add_none j i hle h]; ring
    · rw [f4Table6_eq_zero_of_add_none i j (le_of_not_ge hle) (f4AddRoot_swap_pos_neg_none h)]; ring
  · rw [hi] at hα ⊢; rw [hj] at hβ ⊢
    rw [f4LexEquiv_addNat, ← f4LexToPos_eq_table1ToTauCetiPos] at hα hβ; rw [hα, hβ] at h
    have hni : ¬ i.1 + 24 < 24 := by omega
    have hnj : ¬ j.1 + 24 < 24 := by omega
    simp only [Fin.val_addNat, hni, hnj, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
    have hopp := f4AddRoot_opposite (Fin.addNat (f4LexToPos i) 24) (Fin.addNat (f4LexToPos j) 24)
    rw [h, Option.map_none, f4OppositeRootIndex_addNat_f4LexToPos,
      f4OppositeRootIndex_addNat_f4LexToPos] at hopp
    rw [f4Table5_eq_zero_of_add_none i j hopp]; ring

/-- Skew-symmetry of the all-positive structure constants `f4PosStructureConstant`. -/
theorem f4PosStructureConstant_skew (α β : Fin 48) :
    f4PosStructureConstant β α = -f4PosStructureConstant α β := by
  dsimp only [f4PosStructureConstant]
  rcases f4LexEquiv.symm α with ⟨i, hi⟩
  rcases f4LexEquiv.symm β with ⟨j, hj⟩
  dsimp only
  by_cases hi' : i < 24 <;> by_cases hj' : j < 24 <;> simp only [hi', hj', ↓reduceDIte]
  · exact f4Table5_skew ⟨i, hi'⟩ ⟨j, hj'⟩
  · by_cases hle : (⟨i, hi'⟩ : Fin 24) ≤ ⟨j - 24, by omega⟩ <;> simp [hle]
  · by_cases hle : (⟨j, hj'⟩ : Fin 24) ≤ ⟨i - 24, by omega⟩ <;> simp [hle]
  · rw [f4Table5_skew]

/-- Chevalley-involution negation $N_{-\alpha, -\beta} = -N_{\alpha, \beta}$ for
`f4PosStructureConstant`. -/
theorem f4PosStructureConstant_opposite (α β : Fin 48) :
    f4PosStructureConstant (f4OppositeRootIndex α) (f4OppositeRootIndex β) =
      -f4PosStructureConstant α β := by
  dsimp only [f4PosStructureConstant]
  rw [f4LexEquiv_symm_opposite α, f4LexEquiv_symm_opposite β]
  rcases fin48_cases (f4LexEquiv.symm α) with ⟨i, hi⟩ | ⟨i, hi⟩ <;>
    rcases fin48_cases (f4LexEquiv.symm β) with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
    rw [hi, hj]
  · rw [castAdd_add24, castAdd_add24]
    have hni : ¬ i.1 + 24 < 24 := by omega
    have hnj : ¬ j.1 + 24 < 24 := by omega
    simp [i.isLt, j.isLt, hni, hnj]
  · rw [castAdd_add24, addNat_add24]
    have hni : ¬ i.1 + 24 < 24 := by omega
    have hnj : ¬ j.1 + 24 < 24 := by omega
    simp only [Fin.val_castAdd, Fin.val_addNat, i.isLt, j.isLt, hni, hnj, ↓reduceDIte,
      Nat.add_sub_cancel, Fin.eta]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [le_of_lt hij, not_le.mpr hij]
    · simp [f4Table6_diag]
    · simp [le_of_lt hji, not_le.mpr hji]
  · rw [addNat_add24, castAdd_add24]
    have hni : ¬ i.1 + 24 < 24 := by omega
    have hnj : ¬ j.1 + 24 < 24 := by omega
    simp only [Fin.val_castAdd, Fin.val_addNat, i.isLt, j.isLt, hni, hnj, ↓reduceDIte,
      Nat.add_sub_cancel, Fin.eta]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [le_of_lt hij, not_le.mpr hij]
    · simp [f4Table6_diag]
    · simp [le_of_lt hji, not_le.mpr hji]
  · rw [addNat_add24, addNat_add24]
    have hni : ¬ i.1 + 24 < 24 := by omega
    have hnj : ¬ j.1 + 24 < 24 := by omega
    simp [i.isLt, j.isLt, hni, hnj]

/-- Complete $48 \times 48$ structure constants realizing arbitrary Table 2 signs `s`, obtained as
the coboundary rescaling of `f4PosStructureConstant` by `s.rootSign`. -/
def f4StructureConstant (s : ExtraspecialSigns) (α β : Fin 48) : ℤ :=
  match f4AddRoot α β with
  | some γ => (s.rootSign α : ℤ) * (s.rootSign β : ℤ) * (s.rootSign γ : ℤ) *
      f4PosStructureConstant α β
  | none => 0

/-- Explicit formula for `f4StructureConstant s α β` when `f4AddRoot α β = some γ`. -/
theorem f4StructureConstant_of_add_some (s : ExtraspecialSigns) {α β γ : Fin 48}
    (h : f4AddRoot α β = some γ) :
    f4StructureConstant s α β =
      (s.rootSign α : ℤ) * (s.rootSign β : ℤ) * (s.rootSign γ : ℤ) *
        f4PosStructureConstant α β := by simp [f4StructureConstant, h]

/-- `f4StructureConstant s α β` vanishes whenever `f4AddRoot α β = none`. -/
theorem f4StructureConstant_eq_zero_of_add_none (s : ExtraspecialSigns) (α β : Fin 48)
    (h : f4AddRoot α β = none) : f4StructureConstant s α β = 0 := by simp [f4StructureConstant, h]

/-- Coboundary composition law for `f4StructureConstant` under multiplication in
`ExtraspecialSigns`. -/
theorem f4StructureConstant_mul (s₁ s₂ : ExtraspecialSigns) {α β γ : Fin 48}
    (h : f4AddRoot α β = some γ) :
    f4StructureConstant (s₁ * s₂) α β =
      (s₁.rootSign α : ℤ) * (s₁.rootSign β : ℤ) * (s₁.rootSign γ : ℤ) *
        f4StructureConstant s₂ α β := by
  simp only [f4StructureConstant_of_add_some _ h, ExtraspecialSigns.mul_rootSign, Units.val_mul]
  ring

/-- Parity mask of the twenty extraspecial signs entering `f4StructureConstant s α β`. -/
@[expose] def coboundaryMask (α β : Fin 48) : BitVec 20 :=
  match f4AddRoot α β with
  | some γ => posRootMask ⟨α.1 % 24, Nat.mod_lt _ (by decide)⟩ ^^^
      posRootMask ⟨β.1 % 24, Nat.mod_lt _ (by decide)⟩ ^^^
      posRootMask ⟨γ.1 % 24, Nat.mod_lt _ (by decide)⟩
  | none => 0

/-- Evaluation of `f4StructureConstant s α β` via `s.evalMask (coboundaryMask α β)`. -/
theorem f4StructureConstant_eq_evalMask (s : ExtraspecialSigns) (α β : Fin 48) :
    f4StructureConstant s α β =
      (s.evalMask (coboundaryMask α β) : ℤ) * f4PosStructureConstant α β := by
  dsimp only [f4StructureConstant, coboundaryMask]
  cases h : f4AddRoot α β with
  | none => simp [f4PosStructureConstant_eq_zero_of_add_none α β h]
  | some γ =>
    simp only [ExtraspecialSigns.rootSign_eq_evalMask, ExtraspecialSigns.evalMask_xor,
      Units.val_mul]

/-- At `ExtraspecialSigns.allOnes`, `f4StructureConstant` reduces to `f4PosStructureConstant`. -/
@[simp] theorem f4StructureConstant_allOnes (α β : Fin 48) :
    f4StructureConstant ExtraspecialSigns.allOnes α β = f4PosStructureConstant α β := by
  simp [f4StructureConstant_eq_evalMask]

/-- Skew-symmetry $N_{\beta, \alpha} = -N_{\alpha, \beta}$ of `f4StructureConstant`. -/
theorem f4StructureConstant_skew (s : ExtraspecialSigns) (α β : Fin 48) :
    f4StructureConstant s β α = -f4StructureConstant s α β := by
  dsimp only [f4StructureConstant]; rw [f4AddRoot_comm β α]
  cases f4AddRoot α β with
  | none => simp
  | some γ => rw [f4PosStructureConstant_skew]; ring

/-- Chevalley-involution negation $N_{-\alpha, -\beta} = -N_{\alpha, \beta}$ of
`f4StructureConstant`. -/
theorem f4StructureConstant_opposite (s : ExtraspecialSigns) (α β : Fin 48) :
    f4StructureConstant s (f4OppositeRootIndex α) (f4OppositeRootIndex β) =
      -f4StructureConstant s α β := by
  dsimp only [f4StructureConstant]; rw [f4AddRoot_opposite]
  cases f4AddRoot α β with
  | none => simp
  | some γ =>
    simp only [Option.map_some, ExtraspecialSigns.rootSign_opposite,
      f4PosStructureConstant_opposite]; ring

private theorem f4_chainBotCoeff_of_add {α β γ : Fin 48}
    (h : f4SimplyConnectedRootDatum.root γ =
      f4SimplyConnectedRootDatum.root α + f4SimplyConnectedRootDatum.root β) :
    f4SimplyConnectedRootDatum.chainBotCoeff α β =
      if f4Length β = 1 ∧ f4Length γ = 2 then 1 else 0 := by
  rcases f4Length_eq_one_or_eq_two β with hβ | hβ <;>
    rcases f4Length_eq_one_or_eq_two γ with hγ | hγ
  · simp only [hβ, hγ]
    exact f4_chainBotCoeff_eq_zero_of_add_of_length_eq α β γ (hβ.trans hγ.symm)
      (h.trans (add_comm _ _))
  · simp only [hβ, hγ, and_self]
    exact f4_chainBotCoeff_eq_one_of_short_add_short_eq_long α β γ hβ hγ (h.trans (add_comm _ _))
  · simp only [hβ, hγ]
    have hα : f4Length α = 1 := by
      rcases f4Length_eq_one_or_eq_two α with hα | hα
      · exact hα
      · have h2 := f4Length_eq_two_of_root_eq_add_of_long_long α β γ hα hβ (h.trans (add_comm _ _))
        omega
    exact RootPairing.chainBotCoeff_eq_zero_comm.mp
      (f4_chainBotCoeff_eq_zero_of_add_of_length_eq β α γ (hα.trans hγ.symm) h)
  · simp only [hβ, hγ]
    exact f4_chainBotCoeff_eq_zero_of_add_of_length_eq α β γ (hβ.trans hγ.symm)
      (h.trans (add_comm _ _))

private def absPosStructureConstantCheck (α β : Fin 48) : Bool :=
  match f4AddRoot α β with
  | some γ =>
    |f4PosStructureConstant α β| == (if f4Length β == 1 && f4Length γ == 2 then (2 : ℤ) else 1)
  | none => true

private theorem absPosStructureConstantCheck_eq_true (α β : Fin 48) :
    absPosStructureConstantCheck α β = true := by
  dsimp only [absPosStructureConstantCheck]; simp only [f4Length_def]
  fin_cases α <;> (revert β; decide)

private theorem abs_f4PosStructureConstant_eq_ite {α β γ : Fin 48} (h : f4AddRoot α β = some γ) :
    |f4PosStructureConstant α β| = if f4Length β = 1 ∧ f4Length γ = 2 then 2 else 1 := by
  have hc := absPosStructureConstantCheck_eq_true α β
  simp only [absPosStructureConstantCheck, h, beq_iff_eq] at hc
  by_cases h1 : f4Length β = 1 <;> by_cases h2 : f4Length γ = 2 <;> simp_all

/-- Whenever `f4AddRoot α β = some γ`, `|f4StructureConstant s α β| = chainBotCoeff α β + 1`. -/
theorem abs_f4StructureConstant_of_add_some (s : ExtraspecialSigns) {α β γ : Fin 48}
    (h : f4AddRoot α β = some γ) :
    |f4StructureConstant s α β| = (f4SimplyConnectedRootDatum.chainBotCoeff α β : ℤ) + 1 := by
  have hroot := (f4AddRoot_eq_some_iff_root α β γ).mp h
  rw [f4StructureConstant_of_add_some s h, abs_mul, abs_mul, abs_mul,
    ExtraspecialSigns.abs_val_rootSign, ExtraspecialSigns.abs_val_rootSign,
    ExtraspecialSigns.abs_val_rootSign, one_mul, one_mul, one_mul,
    abs_f4PosStructureConstant_eq_ite h, f4_chainBotCoeff_of_add hroot]
  split_ifs <;> norm_num

/-! ### 4. Table 2 and Exact `TauCeti.IsExtraspecialPair` Characterization -/

/-- The twenty extraspecial pairs `(i, j)` in Table 1 lexicographic order (`0 ≤ i < j < 24`). -/
@[expose] def f4ExtraspecialLexPairs : List (Fin 24 × Fin 24) := [
  (0, 1), (0, 4), (0, 6), (0, 7), (0, 11), (0, 13), (0, 14), (0, 16), (0, 17), (0, 19), (1, 3),
  (1, 4), (1, 10), (1, 11), (1, 17), (1, 20), (3, 9), (3, 13), (3, 21), (9, 22)]

/-- Indexed enumeration `Fin 20 → Fin 24 × Fin 24` of the twenty extraspecial pairs in Table 2. -/
@[expose] def f4ExtraspecialPairAt (k : Fin 20) : Fin 24 × Fin 24 :=
  ![(0, 1), (0, 4), (0, 6), (0, 7), (0, 11), (0, 13), (0, 14), (0, 16), (0, 17), (0, 19),
    (1, 3), (1, 4), (1, 10), (1, 11), (1, 17), (1, 20), (3, 9), (3, 13), (3, 21), (9, 22)] k

/-- `List.ofFn f4ExtraspecialPairAt` recovers `f4ExtraspecialLexPairs`. -/
theorem ofFn_f4ExtraspecialPairAt : List.ofFn f4ExtraspecialPairAt = f4ExtraspecialLexPairs := by
  decide

/-- `f4ExtraspecialPairAt` is injective on `Fin 20`. -/
theorem f4ExtraspecialPairAt_injective : Function.Injective f4ExtraspecialPairAt := by decide

private def f4LexPosIndex (i : Fin 24) : Fin 48 := Fin.castAdd 24 (f4LexToPos i)
private def f4LexNegIndex (i : Fin 24) : Fin 48 := Fin.addNat (f4LexToPos i) 24

private def isExtraspecialLexBool (i j : Fin 24) : Bool :=
  decide (i < j) &&
    match f4AddRoot (f4LexPosIndex i) (f4LexPosIndex j) with
    | none => false
    | some γ =>
      (List.finRange 24).all fun i' ↦
        if i' < i then
          match f4AddRoot γ (f4LexNegIndex i') with
          | some β' => !(decide (β'.1 < 24))
          | none => true
        else true

private theorem isExtraspecialLexBool_eq_mem (i j : Fin 24) :
    (isExtraspecialLexBool i j = true) ↔ (i, j) ∈ f4ExtraspecialLexPairs := by
  fin_cases i <;> (revert j; decide)

private theorem f4LexLinearOrder_le_pos_iff (i j : Fin 24) :
    @LE.le (Fin 48) f4LexLinearOrder.toLE
      (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.castAdd 24 j)) ↔ i ≤ j := by
  let _ : LinearOrder (Fin 48) := f4LexLinearOrder
  rw [← not_lt, f4LexEquiv_castAdd, f4LexEquiv_castAdd, f4LexLinearOrder_table1ToTauCetiPos_lt_iff,
    not_lt]

/-- Exact characterization of `TauCeti.IsExtraspecialPair` on positive roots of
`f4SimplyConnectedRootDatum` ordered by `f4LexLinearOrder` (additive by
`isAdditiveRootOrder_f4LexLinearOrder`): a pair `(i, j)` of Table 1 indices is extraspecial if and
only if `(i, j) ∈ f4ExtraspecialLexPairs`. -/
theorem isExtraspecialPair_f4LexEquiv_iff (i j : Fin 24) :
    @IsExtraspecialPair (Fin 48) ℤ (Fin 4 → ℤ) (Fin 4 → ℤ) _ _ _ _ _ _
      f4SimplyConnectedRootDatum f4LexLinearOrder f4SimplyConnectedBase
      (f4LexEquiv (Fin.castAdd 24 i)) (f4LexEquiv (Fin.castAdd 24 j)) ↔
      (i, j) ∈ f4ExtraspecialLexPairs := by
  have _ := isAdditiveRootOrder_f4LexLinearOrder
  have hpos_eq (m : Fin 24) : f4LexPosIndex m = f4LexEquiv (Fin.castAdd 24 m) := by
    simp [f4LexPosIndex]
  have hneg_eq (m : Fin 24) : f4LexNegIndex m = f4LexEquiv (Fin.addNat m 24) := by
    simp [f4LexNegIndex]
  rw [← isExtraspecialLexBool_eq_mem]
  let _ : LinearOrder (Fin 48) := f4LexLinearOrder
  constructor
  · intro h
    have hij : i < j := by
      have hlt := h.lt
      rwa [f4LexEquiv_castAdd, f4LexEquiv_castAdd,
        f4LexLinearOrder_table1ToTauCetiPos_lt_iff] at hlt
    obtain ⟨γ, hγ⟩ := h.add_mem_range
    have hγ' : f4AddRoot (f4LexPosIndex i) (f4LexPosIndex j) = some γ := by
      rw [hpos_eq, hpos_eq]; exact (f4AddRoot_eq_some_iff_root _ _ _).mpr hγ
    simp only [isExtraspecialLexBool, hij, decide_true, hγ', Bool.true_and, List.all_eq_true,
      List.mem_finRange, forall_true_left]
    intro i'
    split_ifs with hi'
    · cases hsub : f4AddRoot γ (f4LexNegIndex i') with
      | none => rfl
      | some β' =>
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]; intro hβ'
        have hsum : f4SimplyConnectedRootDatum.root (f4LexEquiv (Fin.castAdd 24 i')) +
            f4SimplyConnectedRootDatum.root β' =
            f4SimplyConnectedRootDatum.root (f4LexEquiv (Fin.castAdd 24 i)) +
              f4SimplyConnectedRootDatum.root (f4LexEquiv (Fin.castAdd 24 j)) := by
          rw [hneg_eq] at hsub
          have hsub' := (f4AddRoot_eq_some_iff _ _ _).mp hsub
          simp only [f4SimplyConnectedRootDatum_root] at hγ ⊢
          have hneg : f4Root (f4LexEquiv (Fin.addNat i' 24)) =
              -f4Root (f4LexEquiv (Fin.castAdd 24 i')) := by simp
          rw [hsub', hγ, hneg]; abel
        have hpos_i' : f4SimplyConnectedBase.IsPos (f4LexEquiv (Fin.castAdd 24 i')) := by
          simp [f4SimplyConnectedBase_isPos_iff_lt]
        have hpos_β' : f4SimplyConnectedBase.IsPos β' :=
          (f4SimplyConnectedBase_isPos_iff_lt β').mpr hβ'
        have hle := (f4LexLinearOrder_le_pos_iff i i').mp (h.le_of_isPos hpos_i' hpos_β' hsum)
        omega
    · rfl
  · intro hbool
    dsimp only [isExtraspecialLexBool] at hbool
    rw [Bool.and_eq_true, decide_eq_true_eq] at hbool
    rcases hbool with ⟨hij, hrem⟩
    cases hγ : f4AddRoot (f4LexPosIndex i) (f4LexPosIndex j) with
    | none => simp [hγ] at hrem
    | some γ =>
      rw [hγ, List.all_eq_true] at hrem; rw [hpos_eq, hpos_eq] at hγ
      have hγroot := (f4AddRoot_eq_some_iff_root _ _ _).mp hγ
      refine
        { isPos_left := by simp [f4SimplyConnectedBase_isPos_iff_lt]
          isPos_right := by simp [f4SimplyConnectedBase_isPos_iff_lt]
          lt := by
            simp only [f4LexEquiv_castAdd]
            exact (f4LexLinearOrder_table1ToTauCetiPos_lt_iff i j).mpr hij
          add_mem_range := ⟨γ, hγroot⟩
          le_left := fun α' β' hs hsum ↦ ?_ }
      have hα'lt : α'.1 < 24 := (f4SimplyConnectedBase_isPos_iff_lt α').mp hs.isPos_left
      have hβ'lt : β'.1 < 24 := (f4SimplyConnectedBase_isPos_iff_lt β').mp hs.isPos_right
      let i' : Fin 24 := table1ToTauCetiPos.symm ⟨α'.1, hα'lt⟩
      have hα'eq : α' = f4LexEquiv (Fin.castAdd 24 i') := by simp [i']
      rw [hα'eq, f4LexLinearOrder_le_pos_iff]
      by_contra hnotle
      have hi' : i' < i := Nat.lt_of_not_ge hnotle
      have hsub : f4AddRoot γ (f4LexNegIndex i') = some β' := by
        rw [hneg_eq, f4AddRoot_eq_some_iff]
        simp only [f4SimplyConnectedRootDatum_root] at hγroot hsum
        have hneg : f4Root (f4LexEquiv (Fin.addNat i' 24)) = -f4Root α' := by rw [hα'eq]; simp
        rw [hγroot, ← hsum, hneg]; abel
      have hcheck := hrem i' (List.mem_finRange i')
      simp [hi', hsub, hβ'lt] at hcheck

/-- Table 2 of Kolesnikov–Polovinkina: the twenty structure constants attached to the extraspecial
pairs `f4ExtraspecialPairAt k` (`k : Fin 20`) for `s : ExtraspecialSigns`. -/
def f4Table2Formula (s : ExtraspecialSigns) (k : Fin 20) : ℤ :=
  ![(s.ε₁ : ℤ), (s.ε₂ : ℤ), (s.ε₃ : ℤ), 2 * (s.ε₄ : ℤ), (s.ε₅ : ℤ),
    (s.ε₆ : ℤ), 2 * (s.ε₇ : ℤ), (s.ε₈ : ℤ), 2 * (s.ε₉ : ℤ), (s.ε₀ : ℤ),
    (s.δ₁ : ℤ), 2 * (s.δ₂ : ℤ), (s.δ₃ : ℤ), 2 * (s.δ₄ : ℤ), (s.δ₅ : ℤ),
    2 * (s.δ₆ : ℤ), (s.γ₁ : ℤ), (s.γ₂ : ℤ), (s.γ₃ : ℤ), (s.α₁ : ℤ)] k

private def f4Table2Mag (k : Fin 20) : ℤ :=
  ![1, 1, 1, 2, 1, 1, 2, 1, 2, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1] k

private theorem f4Table2_mask_and_mag (k : Fin 20) :
    f4PosStructureConstant (f4LexPosIndex (f4ExtraspecialPairAt k).1)
        (f4LexPosIndex (f4ExtraspecialPairAt k).2) = f4Table2Mag k ∧
      (List.finRange 20).filter
        (fun m ↦ (coboundaryMask (f4LexPosIndex (f4ExtraspecialPairAt k).1)
          (f4LexPosIndex (f4ExtraspecialPairAt k).2)).getLsbD m.1) = [k] := by
  revert k; decide

/-- On each of the twenty extraspecial pairs `f4ExtraspecialPairAt k`, `f4StructureConstant s`
evaluates to the corresponding Table 2 entry `f4Table2Formula s k`. -/
theorem f4Table2Formula_eq (s : ExtraspecialSigns) (k : Fin 20) :
    f4StructureConstant s (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).1))
      (f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).2)) = f4Table2Formula s k := by
  have h1 : f4LexPosIndex (f4ExtraspecialPairAt k).1 =
      f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).1) := by simp [f4LexPosIndex]
  have h2 : f4LexPosIndex (f4ExtraspecialPairAt k).2 =
      f4LexEquiv (Fin.castAdd 24 (f4ExtraspecialPairAt k).2) := by simp [f4LexPosIndex]
  obtain ⟨hmag, hmask⟩ := f4Table2_mask_and_mag k
  rw [h1, h2] at hmag hmask
  rw [f4StructureConstant_eq_evalMask, ExtraspecialSigns.evalMask_eq_evalList, hmag, hmask]
  fin_cases k <;>
    simp [f4Table2Formula, f4Table2Mag, ExtraspecialSigns.evalList, prodMap, ExtraspecialSigns.get,
      mul_comm]

/-- `ExtraspecialSigns` is uniquely determined by `f4Table2Formula`. -/
theorem f4Table2Formula_injective : Function.Injective f4Table2Formula := by
  have hmul (s : ExtraspecialSigns) (k : Fin 20) :
      f4Table2Formula s k = f4Table2Mag k * (s.get k : ℤ) := by
    fin_cases k <;> simp [f4Table2Formula, f4Table2Mag, ExtraspecialSigns.get]
  have hmag (k : Fin 20) : f4Table2Mag k ≠ 0 := by revert k; decide
  intro s₁ s₂ h
  exact ExtraspecialSigns.ext_get fun k ↦ Units.ext
    (mul_left_cancel₀ (hmag k) ((hmul s₁ k).symm.trans ((congr_fun h k).trans (hmul s₂ k))))

end Papers.arxiv_2312_03439
