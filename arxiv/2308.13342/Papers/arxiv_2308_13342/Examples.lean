module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Criel Merino, Iain Moffatt, Steven Noble,
   "The critical group of a combinatorial map", arXiv:2308.13342,
   https://arxiv.org/abs/2308.13342, DOI: https://doi.org/10.5070/c65365550. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13342.MapChipFiring

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Worked Examples and Delta-Matroid Non-Determination Counterexample (§3, §6, §7, §8)

Formalizes the worked examples and delta-matroid counterexample from Sections 3, 6, 7, and 8 of
Criel Merino, Iain Moffatt, and Steven Noble, *The critical group of a combinatorial map*
(`arXiv:2308.13342v2`), under standard Lean axioms (with Section 9 continued in
`Papers.«arxiv-2308.13342».FurtherExamples`):

1. **Running four-edge torus map (`exampleMap1`)**:
   - **Example 3.6 (`\label{basicexamp2}`)**: explicit interlace matrices `A(G, {c})` and
     `A(G, {a,b,c})`, two-edge skew-pivot identity `A(G^{\{c\}}) * {a,b} = A(G^{\{a,b,c\}})`,
     Smith normal form `diag(1, 1, 1, 6)`, and `mapCriticalGroup exampleMap1 ≃+ ZMod 6`.
   - **Example 6.2**: spanning quasi-tree sets by genus, characteristic polynomials `t^4 + 5 t^2`
     and `t^4 + 4 t^2 + 1`, and genus generating polynomials `5 t^2 + 1` and `t^4 + 4 t^2 + 1` for
     `G^{\{c\}}` and `G^{\{a,b,c\}}`.
   - **Example 7.2 (`\label{ex:lap}`)**: explicit `4 × 4` directed medial Laplacian matrix, Smith
     normal form `diag(1, 1, 6, 0)`, and `laplacianCriticalGroup exampleMap1 ≃+ ZMod 6`.
   - **Example 8.4 (`\label{ex:cf}`)**: explicit firing cycle `a → c → b → d` from `(-1, 0, 1, 0)`
     and complete classification of all `6` critical edge chip-firing states.
2. **Remark 6.7 (`\label{dfth}`, delta-matroid non-determination)**: two 6-edge bouquets
   `remark67Bouquet1` and `remark67Bouquet2` with identical binary interlace matrices and identical
   spanning quasi-tree delta-matroids, yet non-isomorphic critical groups `ZMod 3 × ZMod 6` and
   `ZMod 18`.
-/

public section

namespace Papers.arxiv_2308_13342

open Equiv
open scoped Matrix Polynomial

/-! ### 1. Computable Map, Cycle-Index Interlace, and Smith-Witness Infrastructure -/

/-- Computable combinatorial map on `Fin m × Bool` following Convention 2.2 (`edgeRev (i, s) =
(i, !s)`). -/
@[expose]
def mkDirectedRibbonGraph (m : ℕ) (rot : Equiv.Perm (Fin m × Bool)) : PaperLib.RibbonGraph.{0} where
  D := Fin m × Bool
  fintypeD := inferInstance
  decidableEqD := inferInstance
  rot := rot
  edgeRev :=
    { toFun := fun (i, s) ↦ (i, !s)
      invFun := fun (i, s) ↦ (i, !s)
      left_inv := fun ⟨_, s⟩ ↦ by cases s <;> rfl
      right_inv := fun ⟨_, s⟩ ↦ by cases s <;> rfl }
  isPerfectMatching_edgeRev :=
    TauCeti.isPerfectMatching_iff.mpr
      ⟨fun ⟨_, s⟩ ↦ by cases s <;> rfl,
        fun p h ↦ by rcases p with ⟨_, (_ | _)⟩ <;> exact Bool.noConfusion (Prod.mk.inj h).2⟩

/-- Edge equivalence `(mkDirectedRibbonGraph m rot).Edge ≃ Fin m`. -/
@[expose]
def directedEdgeEquiv (m : ℕ) (rot : Equiv.Perm (Fin m × Bool)) :
    (mkDirectedRibbonGraph m rot).Edge ≃ Fin m where
  toFun := Quotient.lift Prod.fst fun (i, s) (j, t) h ↦ by
    rcases ((mkDirectedRibbonGraph m rot).involutive_edgeRev.sameCycle_iff (i, s) (j, t)).mp h
      with h1 | h2
    · exact congrArg Prod.fst h1
    · change (i, s) = (j, !t) at h2; exact (Prod.mk.inj h2).1
  invFun i := (mkDirectedRibbonGraph m rot).edgeOf (i, true)
  left_inv q := by
    obtain ⟨⟨i, s⟩, rfl⟩ := Quotient.exists_rep q
    cases s
    · exact (mkDirectedRibbonGraph m rot).edgeOf_edgeRev (i, false)
    · rfl
  right_inv _ := rfl

/-- Canonical edge orientation on `mkDirectedRibbonGraph m rot` with head `(i, true)` and tail
`(i, false)`. -/
@[expose]
def canonicalFinOrientation (m : ℕ) (rot : Equiv.Perm (Fin m × Bool)) :
    MapOrientation (mkDirectedRibbonGraph m rot) where
  head e := (directedEdgeEquiv m rot e, true)
  edgeOf_head e := (directedEdgeEquiv m rot).left_inv e

/-- Computable partial-dual dart involution on `Fin m × Bool` flipping `Bool` on `S`. -/
@[expose]
def finEdgeRevRestrict {m : ℕ} (S : Finset (Fin m)) : Equiv.Perm (Fin m × Bool) where
  toFun p := if p.1 ∈ S then (p.1, !p.2) else p
  invFun p := if p.1 ∈ S then (p.1, !p.2) else p
  left_inv := fun ⟨i, b⟩ ↦ by by_cases h : i ∈ S <;> simp [h]
  right_inv := fun ⟨i, b⟩ ↦ by by_cases h : i ∈ S <;> simp [h]

/-- Action of `(finEdgeRevRestrict S).toFun` on a dart `p : Fin m × Bool`. -/
theorem finEdgeRevRestrict_toFun {m : ℕ} (S : Finset (Fin m)) (p : Fin m × Bool) :
    (finEdgeRevRestrict S).toFun p = if p.1 ∈ S then (p.1, !p.2) else p := rfl

theorem edgeRevRestrict_mkDirectedRibbonGraph {m : ℕ} (rot : Equiv.Perm (Fin m × Bool))
    (S : Finset (Fin m)) :
    edgeRevRestrict (mkDirectedRibbonGraph m rot)
        (S.map (directedEdgeEquiv m rot).symm.toEmbedding) =
      finEdgeRevRestrict S := by
  refine Equiv.ext fun d ↦ ?_
  let p : Fin m × Bool := d
  have hmem : (mkDirectedRibbonGraph m rot).edgeOf d ∈
      S.map (directedEdgeEquiv m rot).symm.toEmbedding ↔ p.1 ∈ S := by
    rw [Finset.mem_map_equiv]
    rfl
  have hlhs := edgeRevRestrict_apply (mkDirectedRibbonGraph m rot)
    (S.map (directedEdgeEquiv m rot).symm.toEmbedding) d
  change edgeRevRestrict (mkDirectedRibbonGraph m rot)
      (S.map (directedEdgeEquiv m rot).symm.toEmbedding) d =
    if p.1 ∈ S then (p.1, !p.2) else p
  rw [hlhs]
  by_cases hi : p.1 ∈ S
  · rw [ite_eq_left (hmem.mpr hi), ite_eq_left hi]; rfl
  · rw [ite_eq_right (mt hmem.mp hi), ite_eq_right hi]

theorem edgeRevRestrict_exampleMap1_eq_fin (S : Finset (Fin 4)) :
    edgeRevRestrict exampleMap1 (S.map exampleMap1EdgeEquiv.symm.toEmbedding) =
      finEdgeRevRestrict S := by
  refine Equiv.ext fun d ↦ ?_
  let p : Fin 4 × Bool := d
  have hmem : exampleMap1.edgeOf d ∈
      S.map exampleMap1EdgeEquiv.symm.toEmbedding ↔ p.1 ∈ S := by
    rw [Finset.mem_map_equiv]
    rfl
  have hlhs := edgeRevRestrict_apply exampleMap1
    (S.map exampleMap1EdgeEquiv.symm.toEmbedding) d
  change edgeRevRestrict exampleMap1
      (S.map exampleMap1EdgeEquiv.symm.toEmbedding) d =
    if p.1 ∈ S then (p.1, !p.2) else p
  rw [hlhs]
  by_cases hi : p.1 ∈ S
  · rw [ite_eq_left (hmem.mpr hi), ite_eq_left hi]; rfl
  · rw [ite_eq_right (mt hmem.mp hi), ite_eq_right hi]

/-- Pure `Fin 4 × Bool` rotation function of `exampleMap1`. -/
@[expose]
def exampleMap1RotFun : Fin 4 × Bool → Fin 4 × Bool
  | (0, false) => (1, true) | (1, true) => (2, false) | (2, false) => (1, false)
  | (1, false) => (3, false) | (3, false) => (0, false) | (0, true) => (2, true)
  | (2, true) => (3, true) | (3, true) => (0, true)

theorem exampleMap1_rot_eq_rotFun (d : Fin 4 × Bool) :
    (exampleMap1.rot d : Fin 4 × Bool) = exampleMap1RotFun d := by
  apply Prod.ext <;> (revert d; decide)

theorem edgeRevRestrict_partialDual_apply (M : PaperLib.RibbonGraph.{0})
    (A : Finset M.Edge) (B : Finset (partialDual M A).Edge) (d : (partialDual M A).D) :
    edgeRevRestrict (partialDual M A) B d = edgeRevRestrict M B d :=
  (edgeRevRestrict_apply (partialDual M A) B d).trans (edgeRevRestrict_apply M B d).symm

/-- Auxiliary traversal for `cycleStep` given cycle head `h` and query `x`. -/
@[expose]
def cycleStepAux {α : Type*} [DecidableEq α] (h x : α) : List α → α
  | [] => x
  | [a] => if x = a then h else x
  | a :: b :: rest => if x = a then b else cycleStepAux h x (b :: rest)

/-- Computable single-cycle step on a list `c` of distinct elements. -/
@[expose]
def cycleStep {α : Type*} [DecidableEq α] (c : List α) (x : α) : α :=
  match c with
  | [] => x
  | h :: _ => cycleStepAux h x c

/-- Computable disjoint-cycle step applying the first cycle in `cs` moving `x`. -/
@[expose]
def cyclesStep {α : Type*} [DecidableEq α] (cs : List (List α)) (x : α) : α :=
  cs.foldl (fun acc c ↦ if acc = x then cycleStep c x else acc) x

/-- Computable interlace entry from a dart position table `pos : M.D → Fin (2 * m)`. -/
@[expose]
def computableInterlace {m : ℕ} {M : PaperLib.RibbonGraph.{0}} (pos : M.D → Fin (2 * m))
    (ω : MapOrientation M) (eE : M.Edge ≃ Fin m) (i j : Fin m) : ℤ :=
  let N := 2 * m
  let hi := (pos (ω.head (eE.symm i))).1
  let ti := (pos (ω.tail (eE.symm i))).1
  let hj := (pos (ω.head (eE.symm j))).1
  let tj := (pos (ω.tail (eE.symm j))).1
  let si := (ti + N - hi) % N
  let dh := (hj + N - hi) % N
  let dt := (tj + N - hi) % N
  (if 0 < dh ∧ dh < si then 1 else 0) - (if 0 < dt ∧ dt < si then 1 else 0)

/-- Definitional formula for `computableInterlace`. -/
theorem computableInterlace_def {m : ℕ} {M : PaperLib.RibbonGraph.{0}} (pos : M.D → Fin (2 * m))
    (ω : MapOrientation M) (eE : M.Edge ≃ Fin m) (i j : Fin m) :
    computableInterlace pos ω eE i j =
      (if 0 < ((pos (ω.head (eE.symm j))).1 + 2 * m - (pos (ω.head (eE.symm i))).1) % (2 * m) ∧
          ((pos (ω.head (eE.symm j))).1 + 2 * m - (pos (ω.head (eE.symm i))).1) % (2 * m) <
            ((pos (ω.tail (eE.symm i))).1 + 2 * m - (pos (ω.head (eE.symm i))).1) % (2 * m)
        then 1 else 0) -
      (if 0 < ((pos (ω.tail (eE.symm j))).1 + 2 * m - (pos (ω.head (eE.symm i))).1) % (2 * m) ∧
          ((pos (ω.tail (eE.symm j))).1 + 2 * m - (pos (ω.head (eE.symm i))).1) % (2 * m) <
            ((pos (ω.tail (eE.symm i))).1 + 2 * m - (pos (ω.head (eE.symm i))).1) % (2 * m)
        then 1 else 0) := rfl

/-- Computable dart lookup in a cycle list `L : List (Fin m × Bool)`. -/
@[expose]
def listOrb {m : ℕ} (hm : 0 < m) (L : List (Fin m × Bool)) (k : Fin (2 * m)) : Fin m × Bool :=
  L.getD k.1 (⟨0, hm⟩, false)

/-- Computable index lookup in a cycle list `L : List (Fin m × Bool)`. -/
@[expose]
def listPos {m : ℕ} (hm : 0 < m) (L : List (Fin m × Bool)) (d : Fin m × Bool) : Fin (2 * m) :=
  ⟨L.idxOf d % (2 * m), Nat.mod_lt _ (by omega)⟩

/-- Pure `Fin m × Bool` interlace entry from a dart cycle list `L : List (Fin m × Bool)`. -/
@[expose]
def computableFinInterlace {m : ℕ} (hm : 0 < m) (L : List (Fin m × Bool)) (i j : Fin m) : ℤ :=
  let N := 2 * m
  let hi := (listPos hm L (i, true)).1
  let ti := (listPos hm L (i, false)).1
  let hj := (listPos hm L (j, true)).1
  let tj := (listPos hm L (j, false)).1
  let si := (ti + N - hi) % N
  let dh := (hj + N - hi) % N
  let dt := (tj + N - hi) % N
  (if 0 < dh ∧ dh < si then 1 else 0) - (if 0 < dt ∧ dt < si then 1 else 0)

/-- Verifies `IsSpanningQuasiTree M T` and computes `(interlaceMatrix M ω T).submatrix eE.symm
eE.symm` from a computable cyclic orbit enumeration `(orb, pos)`. -/
theorem isSpanningQuasiTree_and_interlaceMatrix_eq_computable {m : ℕ} (hm : 0 < m)
    {M : PaperLib.RibbonGraph.{0}} (eE : M.Edge ≃ Fin m) (ω : MapOrientation M)
    (T : Finset M.Edge) (orb : Fin (2 * m) → M.D) (pos : M.D → Fin (2 * m))
    (hcard : Fintype.card M.D = 2 * m)
    (hleft : ∀ d : M.D, orb (pos d) = d)
    (hstep : ∀ k : Fin (2 * m),
      (partialDual M T).rot (orb k) = orb ⟨(k.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩) :
    IsSpanningQuasiTree M T ∧
      (interlaceMatrix M ω T).submatrix eE.symm eE.symm =
        Matrix.of (computableInterlace pos ω eE) := by
  let τ : Equiv.Perm M.D := (partialDual M T).rot
  have hτ_step : ∀ j : Fin (2 * m),
      τ (orb j) = orb ⟨(j.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ := hstep
  have hpow : ∀ (k : Fin (2 * m)) (n : ℕ),
      (τ ^ n) (orb k) = orb ⟨(k.1 + n) % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
    intro k n
    induction n with
    | zero =>
      simp only [pow_zero, Equiv.Perm.one_apply, Nat.add_zero]
      exact congrArg orb (Fin.ext (Nat.mod_eq_of_lt k.2)).symm
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hτ_step]
      refine congrArg orb (Fin.ext ?_)
      dsimp only
      rw [Nat.mod_add_mod, Nat.add_assoc]
  have hshift (x y : M.D) :
      (τ ^ (((pos y).1 + 2 * m - (pos x).1) % (2 * m))) x = y := by
    have h1 := hpow (pos x) (((pos y).1 + 2 * m - (pos x).1) % (2 * m))
    rw [hleft x] at h1
    rw [h1]
    have hmod : ((pos x).1 + ((pos y).1 + 2 * m - (pos x).1) % (2 * m)) % (2 * m) = (pos y).1 := by
      have hx := (pos x).2; have hy := (pos y).2
      rw [Nat.add_mod_mod, show (pos x).1 + ((pos y).1 + 2 * m - (pos x).1) =
        (pos y).1 + 2 * m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    exact (congrArg orb (Fin.ext hmod)).trans (hleft y)
  have hτ : IsCyclicPerm τ := by
    rw [isCyclicPerm_iff]
    intro x y
    exact ⟨(((pos y).1 + 2 * m - (pos x).1) % (2 * m) : ℕ), by exact_mod_cast hshift x y⟩
  have hsqt : IsSpanningQuasiTree M T := (isSpanningQuasiTree_iff_isCyclicPerm M T).mpr hτ
  have hidx (x y : M.D) :
      cyclicIdx hτ x y = ((pos y).1 + 2 * m - (pos x).1) % (2 * m) := by
    have hlt : ((pos y).1 + 2 * m - (pos x).1) % (2 * m) < Fintype.card M.D := by
      rw [hcard]; exact Nat.mod_lt _ (by omega)
    simpa [hshift x y] using cyclicIdx_pow hτ x hlt
  refine ⟨hsqt, ?_⟩
  ext i j
  rw [Matrix.submatrix_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rw [interlaceMatrix_diag]
    dsimp only [computableInterlace]
    set hi := (pos (ω.head (eE.symm i))).1
    set ti := (pos (ω.tail (eE.symm i))).1
    have hhi : hi < 2 * m := (pos _).2
    have hdh : (hi + 2 * m - hi) % (2 * m) = 0 := by
      rw [show hi + 2 * m - hi = 2 * m by omega, Nat.mod_self]
    rw [hdh]
    simp
  · have hne : eE.symm i ≠ eE.symm j := eE.symm.injective.ne hij
    rw [interlaceMatrix_apply, interlaceEntry_eq_dartInterval_diff ω hτ (eE.symm i) (eE.symm j)]
    have h1 : (ω.head (eE.symm j) ∈ dartInterval M ω τ (eE.symm i)) ↔
        (0 < ((pos (ω.head (eE.symm j))).1 + 2 * m - (pos (ω.head (eE.symm i))).1) % (2 * m) ∧
          ((pos (ω.head (eE.symm j))).1 + 2 * m - (pos (ω.head (eE.symm i))).1) % (2 * m) <
            ((pos (ω.tail (eE.symm i))).1 + 2 * m - (pos (ω.head (eE.symm i))).1) % (2 * m)) := by
      rw [mem_dartInterval_iff_cyclicIdx ω hτ, headToTailSteps_eq_cyclicIdx ω hτ, hidx, hidx]
    have h2 : (ω.tail (eE.symm j) ∈ dartInterval M ω τ (eE.symm i)) ↔
        (0 < ((pos (ω.tail (eE.symm j))).1 + 2 * m - (pos (ω.head (eE.symm i))).1) % (2 * m) ∧
          ((pos (ω.tail (eE.symm j))).1 + 2 * m - (pos (ω.head (eE.symm i))).1) % (2 * m) <
            ((pos (ω.tail (eE.symm i))).1 + 2 * m - (pos (ω.head (eE.symm i))).1) % (2 * m)) := by
      rw [mem_dartInterval_iff_cyclicIdx ω hτ, headToTailSteps_eq_cyclicIdx ω hτ, hidx, hidx]
    dsimp only [computableInterlace]
    rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]

/-- Pure `Fin m × Bool` cycle-list specialization of
`isSpanningQuasiTree_and_interlaceMatrix_eq_computable`. -/
theorem isSpanningQuasiTree_and_interlace_of_fin {m : ℕ} (hm : 0 < m)
    {M : PaperLib.RibbonGraph.{0}} (dEquiv : Fin m × Bool ≃ M.D)
    (eE : M.Edge ≃ Fin m) (ω : MapOrientation M) (T : Finset M.Edge)
    (L : List (Fin m × Bool)) (rotStep : Fin m × Bool → Fin m × Bool)
    (hhd : ∀ i : Fin m, dEquiv.symm (ω.head (eE.symm i)) = (i, true))
    (htl : ∀ i : Fin m, dEquiv.symm (ω.tail (eE.symm i)) = (i, false))
    (hrot : ∀ d : Fin m × Bool, dEquiv.symm ((partialDual M T).rot (dEquiv d)) = rotStep d)
    (hleft : ∀ d : Fin m × Bool, listOrb hm L (listPos hm L d) = d)
    (hstep : ∀ k : Fin (2 * m),
      rotStep (listOrb hm L k) = listOrb hm L ⟨(k.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩) :
    IsSpanningQuasiTree M T ∧
      (interlaceMatrix M ω T).submatrix eE.symm eE.symm =
        Matrix.of (computableFinInterlace hm L) := by
  have hcard : Fintype.card M.D = 2 * m := by
    rw [← Fintype.card_congr dEquiv]
    simp [mul_comm]
  have ⟨hsqt, hA⟩ := isSpanningQuasiTree_and_interlaceMatrix_eq_computable hm eE ω T
    (fun k ↦ dEquiv (listOrb hm L k)) (fun d ↦ listPos hm L (dEquiv.symm d)) hcard
    (fun d ↦ by rw [hleft, Equiv.apply_symm_apply])
    (fun k ↦ dEquiv.symm.injective (by rw [hrot, hstep, Equiv.symm_apply_apply]))
  refine ⟨hsqt, hA.trans ?_⟩
  ext i j
  simp only [Matrix.of_apply, computableInterlace, computableFinInterlace, hhd, htl]

/-- Specialization of `isSpanningQuasiTree_and_interlace_of_fin` to `mkDirectedRibbonGraph m rot0`.
-/
theorem isSpanningQuasiTree_and_interlace_mkDirected {m : ℕ} (hm : 0 < m)
    (rot0 : Equiv.Perm (Fin m × Bool)) (S : Finset (Fin m)) (L : List (Fin m × Bool))
    (hleft : ∀ d : Fin m × Bool, listOrb hm L (listPos hm L d) = d)
    (hstep : ∀ k : Fin (2 * m),
      (finEdgeRevRestrict S).toFun (rot0.toFun (listOrb hm L k)) =
        listOrb hm L ⟨(k.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩) :
    let M := mkDirectedRibbonGraph m rot0
    let eE := directedEdgeEquiv m rot0
    let ω := canonicalFinOrientation m rot0
    IsSpanningQuasiTree M (S.map eE.symm.toEmbedding) ∧
      (interlaceMatrix M ω (S.map eE.symm.toEmbedding)).submatrix eE.symm eE.symm =
        Matrix.of (computableFinInterlace hm L) := by
  dsimp only
  let M := mkDirectedRibbonGraph m rot0
  let eE := directedEdgeEquiv m rot0
  let ω := canonicalFinOrientation m rot0
  refine isSpanningQuasiTree_and_interlace_of_fin hm (Equiv.refl _) eE ω
    (S.map eE.symm.toEmbedding) L (fun d ↦ (finEdgeRevRestrict S).toFun (rot0.toFun d))
    (fun i ↦ by
      change (eE (eE.symm i), true) = (i, true)
      rw [Equiv.apply_symm_apply])
    (fun i ↦ by
      rw [← MapOrientation.edgeRev_head]
      change (eE (eE.symm i), !true) = (i, false)
      rw [Equiv.apply_symm_apply]; rfl)
    (fun d ↦ congrFun (congrArg Equiv.toFun (edgeRevRestrict_mkDirectedRibbonGraph rot0 S))
      (rot0.toFun d))
    hleft hstep

/-- Specialization of `isSpanningQuasiTree_and_interlace_of_fin` to `exampleMap1`. -/
theorem isSpanningQuasiTree_and_interlace_exampleMap1 (S : Finset (Fin 4))
    (L : List (Fin 4 × Bool))
    (hleft : ∀ d : Fin 4 × Bool, listOrb (by decide) L (listPos (by decide) L d) = d)
    (hstep : ∀ k : Fin (2 * 4),
      (finEdgeRevRestrict S).toFun (exampleMap1RotFun (listOrb (by decide) L k)) =
        listOrb (by decide) L ⟨(k.1 + 1) % (2 * 4), Nat.mod_lt _ (by decide)⟩) :
    IsSpanningQuasiTree exampleMap1 (S.map exampleMap1EdgeEquiv.symm.toEmbedding) ∧
      (interlaceMatrix exampleMap1 exampleMap1Orientation
        (S.map exampleMap1EdgeEquiv.symm.toEmbedding)).submatrix
          exampleMap1EdgeEquiv.symm exampleMap1EdgeEquiv.symm =
        Matrix.of (computableFinInterlace (by decide) L) :=
  isSpanningQuasiTree_and_interlace_of_fin (by decide) (Equiv.refl _)
    exampleMap1EdgeEquiv exampleMap1Orientation (S.map exampleMap1EdgeEquiv.symm.toEmbedding) L
    (fun d ↦ (finEdgeRevRestrict S).toFun (exampleMap1RotFun d))
    (fun i ↦ by
      change (exampleMap1EdgeEquiv (exampleMap1EdgeEquiv.symm i), true) = (i, true)
      rw [Equiv.apply_symm_apply])
    (fun i ↦ by
      rw [← MapOrientation.edgeRev_head]
      change (exampleMap1EdgeEquiv (exampleMap1EdgeEquiv.symm i), !true) = (i, false)
      rw [Equiv.apply_symm_apply]; rfl)
    (fun d ↦ by
      change (edgeRevRestrict exampleMap1 (S.map exampleMap1EdgeEquiv.symm.toEmbedding) *
        exampleMap1.rot) d = _
      rw [edgeRevRestrict_exampleMap1_eq_fin]; rfl)
    hleft hstep

/-- Structural summation on `Fin n` avoiding `Multiset` quotients during kernel reduction. -/
@[expose]
def finSum : ∀ n : ℕ, (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => f 0 + finSum n (fun i ↦ f i.succ)

theorem sum_fin_eq_finSum {n : ℕ} (f : Fin n → ℤ) : (∑ i : Fin n, f i) = finSum n f := by
  induction n with
  | zero => exact Fin.sum_univ_zero f
  | succ n ih => rw [Fin.sum_univ_succ, ih]; rfl

/-- Computable matrix-table product over `Fin n`. -/
@[expose]
def tabMulFin {n : ℕ} (A B : Fin n → Fin n → ℤ) (i j : Fin n) : ℤ :=
  finSum n (fun k ↦ A i k * B k j)

/-- Computable triple matrix-table product `U * B * V` over `Fin n`. -/
@[expose]
def tabMul3Fin {n : ℕ} (U B V : Fin n → Fin n → ℤ) (i j : Fin n) : ℤ :=
  finSum n (fun k ↦ finSum n (fun l ↦ U i l * B l k) * V k j)

theorem matrix_of_eq {n : ℕ} {A B : Fin n → Fin n → ℤ}
    (h : ∀ i j : Fin n, A i j = B i j) :
    Matrix.of A = Matrix.of B := by
  ext i j; exact h i j

theorem matrix_of_mul_eq_one {n : ℕ} {U Ui : Fin n → Fin n → ℤ}
    (h : ∀ i j : Fin n, tabMulFin U Ui i j = if i = j then 1 else 0) :
    Matrix.of U * Matrix.of Ui = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, sum_fin_eq_finSum, ← h i j]
  rfl

theorem matrix_of_mul3_eq_diagonal {n : ℕ} {U B V : Fin n → Fin n → ℤ} (d : Fin n → ℕ)
    (h : ∀ i j : Fin n, tabMul3Fin U B V i j = if i = j then (d i : ℤ) else 0) :
    Matrix.of U * Matrix.of B * Matrix.of V = Matrix.diagonal (fun i : Fin n ↦ (d i : ℤ)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, sum_fin_eq_finSum]
  exact h i j

/-- `rowCokernel` of an integer diagonal matrix `diag(d_0, ..., d_{m-1})` is isomorphic to
`∀ i : Fin m, ZMod (d i)`. -/
noncomputable def rowCokernelDiagonalEquiv {m : ℕ} (d : Fin m → ℕ) :
    rowCokernel (Matrix.diagonal fun i : Fin m ↦ (d i : ℤ)) ≃+ ∀ i : Fin m, ZMod (d i) := by
  let φ : (Fin m → ℤ) →+ ∀ i : Fin m, ZMod (d i) :=
    { toFun := fun v i ↦ (v i : ZMod (d i))
      map_zero' := by ext i; simp
      map_add' := fun u v ↦ by ext i; simp }
  have hsurj : Function.Surjective φ := fun y ↦ by
    choose u hu using fun i ↦ ZMod.intCast_surjective (y i)
    exact ⟨u, funext hu⟩
  have hker : (rowSpan (Matrix.diagonal fun i : Fin m ↦ (d i : ℤ))).toAddSubgroup = φ.ker := by
    ext v
    rw [Submodule.mem_toAddSubgroup, mem_rowSpan_iff, AddMonoidHom.mem_ker, funext_iff]
    constructor
    · rintro ⟨u, rfl⟩ i
      have hi : (u ᵥ* Matrix.diagonal fun k : Fin m ↦ (d k : ℤ)) i = (d i : ℤ) * u i := by
        simp [Matrix.vecMul, dotProduct, Matrix.diagonal_apply, mul_comm]
      change (((u ᵥ* Matrix.diagonal fun k : Fin m ↦ (d k : ℤ)) i : ℤ) : ZMod (d i)) = 0
      rw [hi, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_mul_right _ _
    · intro hv
      have hdvd : ∀ i : Fin m, ∃ c : ℤ, v i = (d i : ℤ) * c := fun i ↦
        (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) (d i)).mp (hv i)
      choose u hu using hdvd
      refine ⟨u, ?_⟩
      ext i
      simp [Matrix.vecMul, dotProduct, Matrix.diagonal_apply, hu i, mul_comm]
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

/-- Computes `rowCokernel B ≃+ ∀ i : Fin m, ZMod (d i)` from integer unimodular Smith witnesses
`U * Ui = 1`, `V * Vi = 1`, `U * B * V = Matrix.diagonal (fun i ↦ (d i : ℤ))`. -/
noncomputable def rowCokernelEquivOfSNFWitness {m : ℕ} {B U Ui V Vi : Matrix (Fin m) (Fin m) ℤ}
    {d : Fin m → ℕ} (hU : U * Ui = 1) (hV : V * Vi = 1)
    (hSNF : U * B * V = Matrix.diagonal fun i : Fin m ↦ (d i : ℤ)) :
    rowCokernel B ≃+ ∀ i : Fin m, ZMod (d i) := by
  have hU_unit : IsUnit U.det :=
    IsUnit.of_mul_eq_one Ui.det (by rw [← Matrix.det_mul, hU, Matrix.det_one])
  have hV_unit : IsUnit V.det :=
    IsUnit.of_mul_eq_one Vi.det (by rw [← Matrix.det_mul, hV, Matrix.det_one])
  exact (rowCokernelEquivOfUnitMul hU_unit hV_unit).symm.trans <|
    (Submodule.quotEquivOfEq _ _ (congrArg rowSpan hSNF)).toAddEquiv.trans
      (rowCokernelDiagonalEquiv d)

/-- Eliminates `ZMod 1` coordinates leaving a single cyclic factor `ZMod (d k)`. -/
def piZMod1EquivSingle {m : ℕ} (d : Fin m → ℕ) (k : Fin m) (h1 : ∀ i, i ≠ k → d i = 1) :
    (∀ i : Fin m, ZMod (d i)) ≃+ ZMod (d k) where
  toFun f := f k
  invFun x i := if h : i = k then h ▸ x else 0
  left_inv f := by
    ext i
    by_cases hik : i = k
    · subst hik; simp
    · simp only [hik, ↓reduceDIte]
      have hd1 := h1 i hik
      have hsub : Subsingleton (ZMod (d i)) := by rw [hd1]; infer_instance
      exact hsub.elim _ _
  right_inv x := by simp
  map_add' _ _ := rfl

/-- Eliminates `ZMod 1` coordinates leaving two cyclic factors `ZMod (d k₁) × ZMod (d k₂)`. -/
def piZMod1EquivPair {m : ℕ} (d : Fin m → ℕ) (k₁ k₂ : Fin m) (hne : k₁ ≠ k₂)
    (h1 : ∀ i, i ≠ k₁ → i ≠ k₂ → d i = 1) :
    (∀ i : Fin m, ZMod (d i)) ≃+ ZMod (d k₁) × ZMod (d k₂) where
  toFun f := (f k₁, f k₂)
  invFun p i := if h₁ : i = k₁ then h₁ ▸ p.1 else if h₂ : i = k₂ then h₂ ▸ p.2 else 0
  left_inv f := by
    ext i
    by_cases hi1 : i = k₁
    · subst hi1; simp
    · by_cases hi2 : i = k₂
      · subst hi2; simp [hne.symm]
      · simp only [hi1, hi2, ↓reduceDIte]
        have hd1 := h1 i hi1 hi2
        have hsub : Subsingleton (ZMod (d i)) := by rw [hd1]; infer_instance
        exact hsub.elim _ _
  right_inv := fun ⟨a, b⟩ ↦ by simp [hne.symm]
  map_add' f g := by ext <;> rfl

/-- Eliminates `ZMod 1` coordinates on `![1, 1, 1, 5, 5, 10]`. -/
def piZMod1EquivG1 :
    (∀ i : Fin 6, ZMod (![1, 1, 1, 5, 5, 10] i)) ≃+ ZMod 5 × ZMod 5 × ZMod 10 where
  toFun f := (f 3, f 4, f 5)
  invFun p := fun | 0 => 0 | 1 => 0 | 2 => 0 | 3 => p.1 | 4 => p.2.1 | 5 => p.2.2
  left_inv f := by
    ext i
    fin_cases i
    · exact @Subsingleton.elim (ZMod 1) inferInstance _ _
    · exact @Subsingleton.elim (ZMod 1) inferInstance _ _
    · exact @Subsingleton.elim (ZMod 1) inferInstance _ _
    · rfl
    · rfl
    · rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl
  map_add' _ _ := rfl

/-- Eliminates `ZMod 1` coordinates on `![1, 1, 1, 7, 7, 7, 14, 14]`. -/
def piZMod1EquivG4 :
    (∀ i : Fin 8, ZMod (![1, 1, 1, 7, 7, 7, 14, 14] i)) ≃+
      (Fin 3 → ZMod 7) × (Fin 2 → ZMod 14) where
  toFun f := (fun | 0 => f 3 | 1 => f 4 | 2 => f 5, fun | 0 => f 6 | 1 => f 7)
  invFun p := fun
    | 0 => 0 | 1 => 0 | 2 => 0
    | 3 => p.1 0 | 4 => p.1 1 | 5 => p.1 2
    | 6 => p.2 0 | 7 => p.2 1
  left_inv f := by
    ext i
    fin_cases i
    · exact @Subsingleton.elim (ZMod 1) inferInstance _ _
    · exact @Subsingleton.elim (ZMod 1) inferInstance _ _
    · exact @Subsingleton.elim (ZMod 1) inferInstance _ _
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  right_inv := fun ⟨p, q⟩ ↦ by
    ext j <;> fin_cases j <;> rfl
  map_add' _ _ := by
    ext j <;> fin_cases j <;> rfl

/-- Compressed Schur presentation `mapCriticalGroup M ≃+ rowCokernel (Matrix.of S)` from a
computable `Fin m × Bool` dart cycle `L` and tree/cotree partition `ePart : Fin r ⊕ Fin c ≃ Fin m`
on which the top-left `Fin r × Fin r` interlace block vanishes. -/
noncomputable def mapCriticalGroupEquivSchurOfFinCycle {m r c : ℕ} (hm : 0 < m)
    {M : PaperLib.RibbonGraph.{0}} {eE : M.Edge ≃ Fin m} {ω : MapOrientation M}
    {T : Finset M.Edge} (L : List (Fin m × Bool))
    (hsqtA : IsSpanningQuasiTree M T ∧
      (interlaceMatrix M ω T).submatrix eE.symm eE.symm =
        Matrix.of (computableFinInterlace hm L))
    (ePart : Fin r ⊕ Fin c ≃ Fin m) (S : Fin c → Fin c → ℤ)
    (hTT : ∀ i j : Fin r,
      computableFinInterlace hm L (ePart (Sum.inl i)) (ePart (Sum.inl j)) = 0)
    (hSchur : ∀ i j : Fin c,
      finSum r (fun k ↦
        computableFinInterlace hm L (ePart (Sum.inl k)) (ePart (Sum.inr i)) *
          computableFinInterlace hm L (ePart (Sum.inl k)) (ePart (Sum.inr j))) +
        computableFinInterlace hm L (ePart (Sum.inr i)) (ePart (Sum.inr j)) +
        (if i = j then 1 else 0) = S i j) :
    mapCriticalGroup M ≃+ rowCokernel (Matrix.of S) := by
  obtain ⟨hsqt, hA⟩ := hsqtA
  let A₀ : Matrix (Fin m) (Fin m) ℤ := Matrix.of (computableFinInterlace hm L)
  have hSkew₀ : A₀ᵀ = -A₀ := by
    dsimp only [A₀]
    rw [← hA]
    ext x y
    simpa using congrFun (congrFun (interlaceMatrix_transpose M ω T) (eE.symm x)) (eE.symm y)
  let B : Matrix (Fin r) (Fin c) ℤ :=
    Matrix.of fun i j ↦ A₀ (ePart (Sum.inl i)) (ePart (Sum.inr j))
  let D : Matrix (Fin c) (Fin c) ℤ :=
    Matrix.of fun i j ↦ A₀ (ePart (Sum.inr i)) (ePart (Sum.inr j)) + if i = j then 1 else 0
  let φ : Fin r ⊕ Fin c ≃ M.Edge := ePart.trans eE.symm
  have hblk : (interlaceMatrix M ω T + 1).submatrix φ φ = Matrix.fromBlocks 1 B (-Bᵀ) D := by
    ext (i | i) (j | j)
    · have h0 := hTT i j
      have h1 : (interlaceMatrix M ω T) (φ (Sum.inl i)) (φ (Sum.inl j)) = 0 := by
        have := congrFun (congrFun hA (ePart (Sum.inl i))) (ePart (Sum.inl j))
        simpa [φ, Matrix.submatrix_apply] using this.trans h0
      simp only [Matrix.submatrix_apply, Matrix.add_apply, h1, zero_add, Matrix.fromBlocks_apply₁₁]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, φ.injective.ne (Sum.inl_injective.ne hij)]
    · have hne : φ (Sum.inl i) ≠ φ (Sum.inr j) := φ.injective.ne Sum.inl_ne_inr
      have h1 := congrFun (congrFun hA (ePart (Sum.inl i))) (ePart (Sum.inr j))
      simpa [φ, B, A₀, Matrix.one_apply_ne hne] using h1
    · have hne : φ (Sum.inr i) ≠ φ (Sum.inl j) := φ.injective.ne Sum.inr_ne_inl
      have h1 := congrFun (congrFun hA (ePart (Sum.inr i))) (ePart (Sum.inl j))
      have h2 : A₀ (ePart (Sum.inr i)) (ePart (Sum.inl j)) =
          -A₀ (ePart (Sum.inl j)) (ePart (Sum.inr i)) := by
        simpa [Matrix.transpose_apply] using
          congrFun (congrFun hSkew₀ (ePart (Sum.inl j))) (ePart (Sum.inr i))
      simpa [φ, B, A₀, Matrix.one_apply_ne hne, h2] using h1
    · have h1 := congrFun (congrFun hA (ePart (Sum.inr i))) (ePart (Sum.inr j))
      rw [Matrix.submatrix_apply, Matrix.of_apply] at h1
      simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.fromBlocks_apply₂₂, D,
        Matrix.of_apply, A₀]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.one_apply_eq, ite_eq_left rfl]
        exact congrArg (· + 1) h1
      · have hne : φ (Sum.inr i) ≠ φ (Sum.inr j) := φ.injective.ne (Sum.inr_injective.ne hij)
        rw [Matrix.one_apply_ne hne, ite_eq_right hij]
        exact congrArg (· + 0) h1
  have hSD : Bᵀ * B + D = Matrix.of S := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, sum_fin_eq_finSum]
    simpa [B, D, A₀, add_assoc] using hSchur i j
  exact (mapCriticalGroupEquivInterlaceCokernel hsqt ω).trans <|
    (rowCokernelEquivSubmatrix φ (interlaceMatrix M ω T + 1)).symm.trans <|
      (Submodule.quotEquivOfEq _ _ (congrArg rowSpan hblk)).toAddEquiv.trans <|
        (rowCokernelSchurRight B D).trans
          (Submodule.quotEquivOfEq _ _ (congrArg rowSpan hSD)).toAddEquiv

/-- Computable single-cycle test on `Fin m × Bool` checking that `(0, false)` returns to itself
for the first time at step `2 * m`. -/
@[expose]
def isSingleCycleAux {m : ℕ} (f : Fin m × Bool → Fin m × Bool)
    (d₀ cur : Fin m × Bool) : ℕ → Bool
  | 0 => decide (cur = d₀)
  | k + 1 => decide (cur ≠ d₀) && isSingleCycleAux f d₀ (f cur) k

/-- Computable single-cycle test on `Fin m × Bool` starting from `(0, false)`. -/
@[expose]
def isSingleCycle {m : ℕ} (hm : 0 < m) (f : Fin m × Bool → Fin m × Bool) : Bool :=
  let d₀ : Fin m × Bool := (⟨0, hm⟩, false)
  isSingleCycleAux f d₀ (f d₀) (2 * m - 1)

private lemma isSingleCycleAux_iff {m : ℕ} (f : Fin m × Bool → Fin m × Bool)
    (d₀ : Fin m × Bool) (k : ℕ) :
    ∀ cur : Fin m × Bool,
      isSingleCycleAux f d₀ cur k = true ↔
        (∀ j < k, (f^[j] cur) ≠ d₀) ∧ f^[k] cur = d₀ := by
  induction k with
  | zero =>
    intro cur
    simp [isSingleCycleAux]
  | succ k ih =>
    intro cur
    simp only [isSingleCycleAux, Bool.and_eq_true, decide_eq_true_eq, ih (f cur),
      Function.iterate_succ_apply]
    refine ⟨fun ⟨h0, hlt, heq⟩ ↦ ⟨fun j hj ↦ ?_, heq⟩, fun ⟨hlt, heq⟩ ↦
      ⟨hlt 0 (Nat.succ_pos k), fun j hj ↦ ?_, heq⟩⟩
    · cases j with
      | zero => exact h0
      | succ j => simpa [Function.iterate_succ_apply] using hlt j (Nat.lt_of_succ_lt_succ hj)
    · simpa [Function.iterate_succ_apply] using hlt (j + 1) (Nat.succ_lt_succ hj)

/-- `IsCyclicPerm τ` on `Fin m × Bool` (`0 < m`) is equivalent to `isSingleCycle hm τ.toFun = true`.
-/
theorem isCyclicPerm_iff_isSingleCycle {m : ℕ} (hm : 0 < m) (τ : Equiv.Perm (Fin m × Bool)) :
    IsCyclicPerm τ ↔ isSingleCycle hm τ.toFun = true := by
  let d₀ : Fin m × Bool := (⟨0, hm⟩, false)
  have hcard : Fintype.card (Fin m × Bool) = 2 * m := by simp [mul_comm]
  have hcoe : τ.toFun = (τ : Fin m × Bool → Fin m × Bool) := rfl
  have h2m : (2 * m - 1).succ = 2 * m := by omega
  rw [isSingleCycle, isSingleCycleAux_iff, hcoe]
  constructor
  · intro hτ
    have hper : Function.minimalPeriod τ d₀ = 2 * m :=
      (minimalPeriod_eq_card_of_isCyclicPerm hτ d₀).trans hcard
    refine ⟨fun j hj hc ↦ ?_, ?_⟩
    · rw [← Function.iterate_succ_apply] at hc
      have hdvd : Function.minimalPeriod τ d₀ ∣ j + 1 :=
        Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hc
      have hle := Nat.le_of_dvd (Nat.succ_pos j) hdvd
      omega
    · rw [← Function.iterate_succ_apply, h2m, ← hper]
      exact Function.iterate_minimalPeriod
  · rintro ⟨hnot, hret⟩
    rw [← Function.iterate_succ_apply, h2m] at hret
    have hper_dvd : Function.minimalPeriod τ d₀ ∣ 2 * m :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hret
    have hper_pos : 0 < Function.minimalPeriod τ d₀ :=
      Function.minimalPeriod_pos_of_mem_periodicPts (τ.injective.mem_periodicPts d₀)
    have hper_eq : Function.minimalPeriod τ d₀ = 2 * m := by
      have hle := Nat.le_of_dvd (by omega) hper_dvd
      by_contra hne
      have hlt : Function.minimalPeriod τ d₀ - 1 < 2 * m - 1 := by omega
      have hsucc : (Function.minimalPeriod τ d₀ - 1).succ = Function.minimalPeriod τ d₀ := by omega
      have hit : (τ^[Function.minimalPeriod τ d₀ - 1] (τ d₀)) = d₀ := by
        rw [← Function.iterate_succ_apply, hsucc]
        exact Function.iterate_minimalPeriod
      exact hnot _ hlt hit
    let g : Fin (2 * m) → Fin m × Bool := fun k ↦ (τ ^ k.1) d₀
    have hinj : Function.Injective g := fun a b hab ↦ Fin.ext <|
      Function.iterate_injOn_Iio_minimalPeriod
        (show a.1 < Function.minimalPeriod τ d₀ by omega)
        (show b.1 < Function.minimalPeriod τ d₀ by omega)
        (by simpa [g, Equiv.Perm.coe_pow] using hab)
    have hsurj : Function.Surjective g :=
      ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, by simp [hcard]⟩).2
    have hsame_d₀ : ∀ x : Fin m × Bool, τ.SameCycle d₀ x := fun x ↦ by
      obtain ⟨k, rfl⟩ := hsurj x
      exact ⟨(k.1 : ℤ), by simp [g]⟩
    rw [isCyclicPerm_iff]
    exact fun x y ↦ (hsame_d₀ x).symm.trans (hsame_d₀ y)

/-- Transfers `isCyclicPerm_iff_isSingleCycle` across `e : Fin m × Bool ≃ D` using a pure
`Fin m × Bool` step function `f`. -/
theorem isCyclicPerm_iff_isSingleCycle_of_eq {m : ℕ} (hm : 0 < m)
    {D : Type} (e : Fin m × Bool ≃ D) (τ : Equiv.Perm D)
    (f : Fin m × Bool → Fin m × Bool)
    (hf : ∀ d : Fin m × Bool, e.symm (τ (e d)) = f d) :
    IsCyclicPerm τ ↔ isSingleCycle hm f = true := by
  let τ₀ : Equiv.Perm (Fin m × Bool) := e.symm.permCongr τ
  have hpow : ∀ (n : ℕ) (x : Fin m × Bool), (τ₀ ^ n) x = e.symm ((τ ^ n) (e x)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro x; simp [pow_succ', Equiv.Perm.mul_apply, ih, τ₀]
  have hinv_pow : ∀ (n : ℕ) (x : Fin m × Bool), (τ₀⁻¹ ^ n) x = e.symm ((τ⁻¹ ^ n) (e x)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      exact τ₀.injective (by simp [τ₀])
  have hzpow : ∀ (z : ℤ) (x : Fin m × Bool), (τ₀ ^ z) x = e.symm ((τ ^ z) (e x)) := by
    intro z x
    cases z with
    | ofNat n => exact hpow n x
    | negSucc n => simpa [zpow_negSucc, inv_pow] using hinv_pow (n + 1) x
  have hcyc : IsCyclicPerm τ ↔ IsCyclicPerm τ₀ := by
    simp only [isCyclicPerm_iff]
    refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
    · obtain ⟨k, hk⟩ := h (e x) (e y)
      exact ⟨k, by rw [hzpow, hk, Equiv.symm_apply_apply]⟩
    · obtain ⟨k, hk⟩ := h (e.symm x) (e.symm y)
      exact ⟨k, e.symm.injective (by simpa [hzpow] using hk)⟩
  have hfun : τ₀.toFun = f := funext hf
  rw [hcyc, isCyclicPerm_iff_isSingleCycle hm τ₀, hfun]

/-- Computable orbit-index lookup from orbit representatives `reps : Fin k → Fin m × Bool` within
step bound `B`. -/
@[expose]
def orbitIdFromReps {m k : ℕ} (hk : 0 < k) (B : ℕ) (f : Fin m × Bool → Fin m × Bool)
    (reps : Fin k → Fin m × Bool) (d : Fin m × Bool) : Fin k :=
  match (List.finRange k).find? (fun i ↦
    (List.range B).any (fun n ↦ decide (f^[n] (reps i) = d))) with
  | some i => i
  | none => ⟨0, hk⟩

/-- Linear-time orbit-count certificate for a permutation `τ` modeled by `f : Fin m × Bool →
Fin m × Bool`. -/
theorem orbitCount_eq_of_oid {m k B : ℕ} {D : Type} (e : Fin m × Bool ≃ D) (τ : Equiv.Perm D)
    (f : Fin m × Bool → Fin m × Bool) (oid : Fin m × Bool → Fin k)
    (rep : Fin k → Fin m × Bool)
    (hf : ∀ d : Fin m × Bool, e.symm (τ (e d)) = f d)
    (hinv : ∀ d : Fin m × Bool, oid (f d) = oid d)
    (hrep : ∀ i : Fin k, oid (rep i) = i)
    (hreach : ∀ d : Fin m × Bool,
      (List.range B).any (fun n ↦ decide (f^[n] (rep (oid d)) = d)) = true) :
    TauCeti.orbitCount τ = k := by
  have hτ_eq : ∀ x : D, oid (e.symm (τ x)) = oid (e.symm x) := fun x ↦ by
    have h1 := hf (e.symm x)
    rw [Equiv.apply_symm_apply] at h1
    rw [h1, hinv]
  have hpow_oid : ∀ (n : ℕ) (x : D), oid (e.symm ((τ ^ n) x)) = oid (e.symm x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, hτ_eq, ih]
  have hsame_oid : ∀ x y : D, τ.SameCycle x y → oid (e.symm x) = oid (e.symm y) := by
    rintro x y ⟨z, rfl⟩
    cases z with
    | ofNat n => exact (hpow_oid n x).symm
    | negSucc n =>
      have hx : (τ ^ (n + 1)) ((τ ^ Int.negSucc n) x) = x := by
        rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add,
          show (↑(n + 1) : ℤ) + Int.negSucc n = 0 by omega, zpow_zero, Equiv.Perm.one_apply]
      simpa [hx] using hpow_oid (n + 1) ((τ ^ Int.negSucc n) x)
  have hpow_f : ∀ (n : ℕ) (d : Fin m × Bool), (τ ^ n) (e d) = e (f^[n] d) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro d
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
      exact e.symm.injective (by rw [Equiv.symm_apply_apply, hf])
  let φ : Quotient (Equiv.Perm.SameCycle.setoid τ) ≃ Fin k :=
    { toFun := Quotient.lift (fun x ↦ oid (e.symm x)) hsame_oid
      invFun := fun i ↦ Quotient.mk _ (e (rep i))
      left_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        obtain ⟨n, _, hn⟩ := List.any_eq_true.mp (hreach (e.symm x))
        have hn' : f^[n] (rep (oid (e.symm x))) = e.symm x := of_decide_eq_true hn
        apply Quotient.sound
        exact ⟨(n : ℤ), by
          rw [zpow_natCast, hpow_f, Quotient.lift_mk, hn', Equiv.apply_symm_apply]⟩
      right_inv := fun i ↦ by
        change oid (e.symm (e (rep i))) = i
        rw [Equiv.symm_apply_apply, hrep] }
  rw [TauCeti.orbitCount_def, Nat.card_congr φ]
  simp

/-- Computes `(mapVertexCount, edgeCount, mapFaceCount, mapGenus)` of `mkDirectedRibbonGraph m rot0`
via linear-time vertex and dual-face orbit certificates. -/
theorem invariants_mkDirected {m v fc g B : ℕ} (hm : 0 < m) (hv : 0 < v) (hfc : 0 < fc)
    (rot0 : Equiv.Perm (Fin m × Bool))
    (vReps : Fin v → Fin m × Bool) (fReps : Fin fc → Fin m × Bool)
    (hv_inv : ∀ d : Fin m × Bool,
      orbitIdFromReps hv B rot0.toFun vReps (rot0.toFun d) =
        orbitIdFromReps hv B rot0.toFun vReps d)
    (hv_rep : ∀ i : Fin v, orbitIdFromReps hv B rot0.toFun vReps (vReps i) = i)
    (hv_reach : ∀ d : Fin m × Bool,
      (List.range B).any (fun n ↦
        decide (rot0.toFun^[n] (vReps (orbitIdFromReps hv B rot0.toFun vReps d)) = d)) = true)
    (hf_inv : ∀ d : Fin m × Bool,
      let fd := fun x : Fin m × Bool ↦ ((rot0.toFun x).1, !(rot0.toFun x).2)
      orbitIdFromReps hfc B fd fReps (fd d) = orbitIdFromReps hfc B fd fReps d)
    (hf_rep : ∀ i : Fin fc,
      let fd := fun x : Fin m × Bool ↦ ((rot0.toFun x).1, !(rot0.toFun x).2)
      orbitIdFromReps hfc B fd fReps (fReps i) = i)
    (hf_reach : ∀ d : Fin m × Bool,
      let fd := fun x : Fin m × Bool ↦ ((rot0.toFun x).1, !(rot0.toFun x).2)
      (List.range B).any (fun n ↦
        decide (fd^[n] (fReps (orbitIdFromReps hfc B fd fReps d)) = d)) = true)
    (hg : ((2 - ((v : ℤ) - m + fc)) / 2).toNat = g) :
    let M := mkDirectedRibbonGraph m rot0
    mapVertexCount M = v ∧ M.edgeCount = m ∧ mapFaceCount M = fc ∧ mapGenus M = g := by
  dsimp only
  let M := mkDirectedRibbonGraph m rot0
  have : Nonempty M.D := ⟨(⟨0, hm⟩, true)⟩
  have : Nonempty (chmutovDual M).D := ⟨(⟨0, hm⟩, true)⟩
  have hvc : mapVertexCount M = v := by
    rw [mapVertexCount_of_nonempty, M.vertexCount_eq_orbitCount]
    exact orbitCount_eq_of_oid (Equiv.refl _) M.rot rot0.toFun
      (orbitIdFromReps hv B rot0.toFun vReps) vReps (fun _ ↦ rfl) hv_inv hv_rep hv_reach
  have hec : M.edgeCount = m := by
    have h2 := M.two_mul_edgeCount
    have hcard : Fintype.card M.D = 2 * m := by
      change Fintype.card (Fin m × Bool) = 2 * m
      simp [mul_comm]
    omega
  have hfc_eq : mapFaceCount M = fc := by
    rw [← mapVertexCount_chmutovDual, mapVertexCount_of_nonempty,
      (chmutovDual M).vertexCount_eq_orbitCount]
    exact orbitCount_eq_of_oid (Equiv.refl _) (chmutovDual M).rot
      (fun x ↦ ((rot0.toFun x).1, !(rot0.toFun x).2))
      (orbitIdFromReps hfc B _ fReps) fReps
      (fun d ↦ by
        have h1 := edgeRevRestrict_apply M Finset.univ (M.rot d)
        rw [ite_eq_left (Finset.mem_univ _)] at h1
        exact h1)
      hf_inv hf_rep hf_reach
  have hgc : mapGenus M = g := by
    rw [mapGenus_def, mapEulerChar_def, hvc, hec, hfc_eq, hg]
  exact ⟨hvc, hec, hfc_eq, hgc⟩

/-- Recovers `(bouquetInterlaceMatrix B ω).charpoly` directly from its `charpolyRev`. -/
theorem charpoly_eq_of_charpolyRev {E : Type*} [Fintype E] [DecidableEq E]
    (A : Matrix E E ℤ) (P R : ℤ[X]) (hR : A.charpolyRev = R)
    (hdegP : P.natDegree ≤ Fintype.card E)
    (hcoeff : ∀ k ≤ Fintype.card E, R.coeff k = P.coeff (Fintype.card E - k)) :
    A.charpoly = P := by
  ext j
  by_cases hj : j ≤ Fintype.card E
  · have hsub : Fintype.card E - (Fintype.card E - j) = j := by omega
    have hle : Fintype.card E - j ≤ Fintype.card E := Nat.sub_le _ _
    have hc : A.charpolyRev.coeff (Fintype.card E - j) = A.charpoly.coeff j := by
      rw [Matrix.charpolyRev_eq_reflect, Polynomial.coeff_reflect, Polynomial.revAt_le hle, hsub]
    rw [← hc, hR, hcoeff _ hle, hsub]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [Matrix.charpoly_natDegree_eq_dim]; omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-! ### 2. Running Torus Map (`exampleMap1`): Examples 3.6, 6.2, 7.2, and 8.4 -/

private def exampleMap1CycC : List (Fin 4 × Bool) :=
  [(0, false), (1, true), (2, true), (3, true), (0, true), (2, false), (1, false), (3, false)]

private def exampleMap1CycABC : List (Fin 4 × Bool) :=
  [(0, false), (1, false), (3, false), (0, true), (2, false), (1, true), (2, true), (3, true)]

/-- **Example 3.6 (`\label{basicexamp2}`)**: explicit `4 × 4` interlace matrix `A(G, {c})` on
`exampleMap1`. -/
theorem interlaceMatrix_exampleMap1_c :
    (interlaceMatrix exampleMap1 exampleMap1Orientation
      (({2} : Finset (Fin 4)).map exampleMap1EdgeEquiv.symm.toEmbedding)).submatrix
        exampleMap1EdgeEquiv.symm exampleMap1EdgeEquiv.symm =
      !![(0 : ℤ), -1, -1, -1; 1, 0, 0, 1; 1, 0, 0, 1; 1, -1, -1, 0] := by
  have ⟨_, hA⟩ := isSpanningQuasiTree_and_interlace_exampleMap1 {2} exampleMap1CycC
    (by decide) (by decide)
  exact hA.trans (matrix_of_eq (by decide))

/-- **Example 3.6 (`\label{basicexamp2}`)**: explicit `4 × 4` interlace matrix `A(G, {a,b,c})` on
`exampleMap1`. -/
theorem interlaceMatrix_exampleMap1_abc :
    (interlaceMatrix exampleMap1 exampleMap1Orientation
      (({0, 1, 2} : Finset (Fin 4)).map exampleMap1EdgeEquiv.symm.toEmbedding)).submatrix
        exampleMap1EdgeEquiv.symm exampleMap1EdgeEquiv.symm =
      !![(0 : ℤ), 1, 0, 1; -1, 0, 1, 1; 0, -1, 0, 0; -1, -1, 0, 0] := by
  have ⟨_, hA⟩ := isSpanningQuasiTree_and_interlace_exampleMap1 {0, 1, 2} exampleMap1CycABC
    (by decide) (by decide)
  exact hA.trans (matrix_of_eq (by decide))

/-- **Example 3.6 (`\label{basicexamp2}`)**: two-edge skew-pivot identity
`skewPivot A(G, {c}) a b = A(G, {a,b,c})`. -/
theorem skewPivot_interlaceMatrix_exampleMap1_c :
    skewPivot !![(0 : ℤ), -1, -1, -1; 1, 0, 0, 1; 1, 0, 0, 1; 1, -1, -1, 0] (0 : Fin 4) 1 =
      !![(0 : ℤ), 1, 0, 1; -1, 0, 1, 1; 0, -1, 0, 0; -1, -1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skewPivot_apply_of_ne _ (by decide : (0 : Fin 4) ≠ 1)]

/-- **Example 3.6 (`\label{basicexamp2}`)**: `mapCriticalGroup exampleMap1 ≃+ ZMod 6` via the Smith
normal form `diag(1, 1, 1, 6)` of `A(G, {c}) + I_4`. -/
noncomputable def mapCriticalGroup_exampleMap1_equiv :
    mapCriticalGroup exampleMap1 ≃+ ZMod 6 := by
  let Tc := ({2} : Finset (Fin 4)).map exampleMap1EdgeEquiv.symm.toEmbedding
  have hTc : IsSpanningQuasiTree exampleMap1 Tc :=
    (spanningQuasiTrees_exampleMap1 {2}).mpr (by decide)
  have hsub : (interlaceMatrix exampleMap1 exampleMap1Orientation Tc + 1).submatrix
      exampleMap1EdgeEquiv.symm exampleMap1EdgeEquiv.symm =
      !![(1 : ℤ), -1, -1, -1; 1, 1, 0, 1; 1, 0, 1, 1; 1, -1, -1, 1] := by
    ext i j
    have hij := congrFun (congrFun interlaceMatrix_exampleMap1_c i) j
    rw [Matrix.submatrix_apply] at hij
    rw [Matrix.submatrix_apply, Matrix.add_apply, hij]
    by_cases h : i = j
    · subst h
      rw [Matrix.one_apply_eq]
      fin_cases i <;> simp
    · rw [Matrix.one_apply_ne (exampleMap1EdgeEquiv.symm.injective.ne h), add_zero]
      fin_cases i <;> fin_cases j <;> simp_all
  let U : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; -1, 1, 0, 0; -1, 2, -1, 0; -3, 4, -2, 1]
  let Ui : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 1, 1, 0, 0; 1, 2, -1, 0; 1, 0, -2, 1]
  let V : Matrix (Fin 4) (Fin 4) ℤ := !![1, 1, 0, -1; 0, 0, 1, -2; 0, 1, 0, -2; 0, 0, -1, 3]
  let Vi : Matrix (Fin 4) (Fin 4) ℤ := !![1, -1, -1, -1; 0, 2, 1, 2; 0, 3, 0, 2; 0, 1, 0, 1]
  have hU : U * Ui = 1 := by dsimp only [U, Ui]; exact matrix_of_mul_eq_one (by decide)
  have hV : V * Vi = 1 := by dsimp only [V, Vi]; exact matrix_of_mul_eq_one (by decide)
  have hSNF : U * !![(1 : ℤ), -1, -1, -1; 1, 1, 0, 1; 1, 0, 1, 1; 1, -1, -1, 1] * V =
      Matrix.diagonal (fun i : Fin 4 ↦ ((![1, 1, 1, 6] : Fin 4 → ℕ) i : ℤ)) := by
    dsimp only [U, V]
    refine matrix_of_mul3_eq_diagonal _ ?_
    decide
  exact (mapCriticalGroupEquivInterlaceCokernel hTc exampleMap1Orientation).trans <|
    (rowCokernelEquivSubmatrix exampleMap1EdgeEquiv.symm _).symm.trans <|
      (Submodule.quotEquivOfEq _ _ (congrArg rowSpan hsub)).toAddEquiv.trans <|
        (rowCokernelEquivOfSNFWitness hU hV hSNF).trans
          (piZMod1EquivSingle ![1, 1, 1, 6] 3 fun i hi ↦ by fin_cases i <;> simp_all)

/-- Computable expansion of `(bouquetInterlaceMatrix B ω).charpolyRev` by edge-subset cardinality
for bouquets modeled on `Fin m × Bool`. -/
theorem bouquetCharpolyRev_of_finBouquet {m : ℕ} (hm : 0 < m)
    {B : PaperLib.RibbonGraph.{0}} (hB : IsBouquet B) (ω : MapOrientation B)
    (eE : B.Edge ≃ Fin m) (rot0 : Fin m × Bool → Fin m × Bool)
    (hrot : ∀ S : Finset (Fin m),
      IsSpanningQuasiTree B (S.map eE.symm.toEmbedding) ↔
        isSingleCycle hm (fun d ↦ (finEdgeRevRestrict S).toFun (rot0 d)) = true) :
    (bouquetInterlaceMatrix B ω).charpolyRev =
      ∑ k ∈ Finset.range (m + 1),
        (((Finset.univ : Finset (Finset (Fin m))).filter
          (fun S ↦ decide (S.card = k) &&
            isSingleCycle hm (fun d ↦ (finEdgeRevRestrict S).toFun (rot0 d)))).card :
            ℤ[X]) * Polynomial.X ^ k := by
  rw [charpolyRev_bouquetInterlaceMatrix hB ω]
  let emb : Finset (Fin m) ↪ Finset B.Edge :=
    ⟨fun S ↦ S.map eE.symm.toEmbedding, fun A C h ↦ by
      ext i
      have := Finset.ext_iff.mp h (eE.symm i)
      simpa using this⟩
  have hmap : spanningQuasiTreeFinset B =
      ((Finset.univ : Finset (Finset (Fin m))).filter
        (fun S ↦ isSingleCycle hm (fun d ↦ (finEdgeRevRestrict S).toFun (rot0 d)) = true)).map
        emb := by
    ext X
    rw [mem_spanningQuasiTreeFinset_iff, Finset.mem_map]
    have heqX : (X.map eE.toEmbedding).map eE.symm.toEmbedding = X := by
      ext e; simp
    refine ⟨fun hX ↦ ⟨X.map eE.toEmbedding, ?_, heqX⟩, ?_⟩
    · rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), ← hrot, heqX]
      exact hX
    · rintro ⟨S, hS, rfl⟩
      exact (hrot S).mpr (Finset.mem_filter.mp hS).2
  have hsum_card : ∀ X ∈ spanningQuasiTreeFinset B,
      (Polynomial.X : ℤ[X]) ^ (2 * mapGenus (inducedSubmap B X)) = Polynomial.X ^ X.card :=
    fun X hX ↦ by
      rw [two_mul_mapGenus_inducedSubmap_eq_card_of_isBouquet hB
        ((mem_spanningQuasiTreeFinset_iff B X).mp hX)]
  rw [Finset.sum_congr rfl hsum_card, hmap, Finset.sum_map,
    Finset.sum_congr rfl (fun S _ ↦ by
      change Polynomial.X ^ (S.map eE.symm.toEmbedding).card = Polynomial.X ^ S.card
      rw [Finset.card_map])]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (m + 1))
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (S.card_le_univ.trans (by simp))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hf : ((Finset.univ.filter fun S : Finset (Fin m) ↦
      isSingleCycle hm (fun d ↦ (finEdgeRevRestrict S).toFun (rot0 d)) = true).filter
        fun S ↦ S.card = k) =
      Finset.univ.filter (fun S : Finset (Fin m) ↦
        (decide (S.card = k) &&
          isSingleCycle hm (fun d ↦ (finEdgeRevRestrict S).toFun (rot0 d))) = true) := by
    ext S; simp [and_comm]
  rw [hf, Finset.sum_congr rfl (fun S hS ↦ by
    have hc : S.card = k := (by simpa using (Finset.mem_filter.mp hS).2 : S.card = k ∧ _).1
    rw [hc]), Finset.sum_const, nsmul_eq_mul]

/-- **Example 6.2 (`G^{\{c\}}`)**: exact spanning quasi-tree sets, `charpoly = X^4 + 5 X^2`, and
genus polynomial `charpolyRev = 5 X^2 + 1` for the bouquet `partialDual exampleMap1 {c}`. -/
theorem example62_partialDual_c :
    let Tc := ({2} : Finset (Fin 4)).map exampleMap1EdgeEquiv.symm.toEmbedding
    let Bc := partialDual exampleMap1 Tc
    let ωc := exampleMap1Orientation.toPartialDual Tc
    let eEc : Bc.Edge ≃ Fin 4 := exampleMap1EdgeEquiv
    (∀ S : Finset (Fin 4),
      IsSpanningQuasiTree Bc (S.map eEc.symm.toEmbedding) ↔
        S ∈ ({∅, {0, 1}, {0, 2}, {0, 3}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4)))) ∧
      (bouquetInterlaceMatrix Bc ωc).charpolyRev = 5 * Polynomial.X ^ 2 + 1 ∧
      (bouquetInterlaceMatrix Bc ωc).charpoly = Polynomial.X ^ 4 + 5 * Polynomial.X ^ 2 := by
  dsimp only
  let Tc := ({2} : Finset (Fin 4)).map exampleMap1EdgeEquiv.symm.toEmbedding
  let Bc := partialDual exampleMap1 Tc
  let ωc := exampleMap1Orientation.toPartialDual Tc
  let eEc : Bc.Edge ≃ Fin 4 := exampleMap1EdgeEquiv
  have hB : IsBouquet Bc := isBouquet_partialDual_exampleMap1.1
  let rotC : Fin 4 × Bool → Fin 4 × Bool :=
    fun d ↦ (finEdgeRevRestrict ({2} : Finset (Fin 4))).toFun (exampleMap1RotFun d)
  have hcyc : ∀ S : Finset (Fin 4),
      IsSpanningQuasiTree Bc (S.map eEc.symm.toEmbedding) ↔
        isSingleCycle (by decide)
          (fun d ↦ (finEdgeRevRestrict S).toFun (rotC d)) = true := by
    intro S
    rw [isSpanningQuasiTree_iff_isCyclicPerm]
    refine isCyclicPerm_iff_isSingleCycle_of_eq (by decide) (Equiv.refl _)
      (partialDual Bc (S.map eEc.symm.toEmbedding)).rot _ fun d ↦ ?_
    let d1 : Fin 4 × Bool := (exampleMap1.rot d : Fin 4 × Bool)
    have hr1 : d1 = exampleMap1RotFun d := exampleMap1_rot_eq_rotFun d
    let d2 : Fin 4 × Bool := (Bc.rot d : Fin 4 × Bool)
    have hr2 : d2 = rotC d :=
      (congrFun (congrArg Equiv.toFun (edgeRevRestrict_exampleMap1_eq_fin {2})) d1).trans
        (congrArg (finEdgeRevRestrict {2}).toFun hr1)
    have hpd : ((partialDual Bc (S.map eEc.symm.toEmbedding)).rot d : Fin 4 × Bool) =
        (edgeRevRestrict exampleMap1 (S.map exampleMap1EdgeEquiv.symm.toEmbedding)).toFun d2 :=
      edgeRevRestrict_partialDual_apply exampleMap1 Tc _ (Bc.rot d)
    exact hpd.trans <|
      (congrFun (congrArg Equiv.toFun (edgeRevRestrict_exampleMap1_eq_fin S)) d2).trans
        (congrArg (finEdgeRevRestrict S).toFun hr2)
  have hsqt : ∀ S : Finset (Fin 4),
      IsSpanningQuasiTree Bc (S.map eEc.symm.toEmbedding) ↔
        S ∈ ({∅, {0, 1}, {0, 2}, {0, 3}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) := by
    intro S; rw [hcyc S]; dsimp only [rotC]; revert S; decide
  have hrev : (bouquetInterlaceMatrix Bc ωc).charpolyRev = 5 * Polynomial.X ^ 2 + 1 := by
    rw [bouquetCharpolyRev_of_finBouquet (by decide) hB ωc eEc rotC hcyc]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    dsimp only [rotC]
    have c0 : ((Finset.univ : Finset (Finset (Fin 4))).filter (fun S ↦
        decide (S.card = 0) && isSingleCycle (by decide) (fun d ↦
          (finEdgeRevRestrict S).toFun ((finEdgeRevRestrict {2}).toFun
            (exampleMap1RotFun d))))).card = 1 := by decide
    have c1 : ((Finset.univ : Finset (Finset (Fin 4))).filter (fun S ↦
        decide (S.card = 1) && isSingleCycle (by decide) (fun d ↦
          (finEdgeRevRestrict S).toFun ((finEdgeRevRestrict {2}).toFun
            (exampleMap1RotFun d))))).card = 0 := by decide
    have c2 : ((Finset.univ : Finset (Finset (Fin 4))).filter (fun S ↦
        decide (S.card = 2) && isSingleCycle (by decide) (fun d ↦
          (finEdgeRevRestrict S).toFun ((finEdgeRevRestrict {2}).toFun
            (exampleMap1RotFun d))))).card = 5 := by decide
    have c3 : ((Finset.univ : Finset (Finset (Fin 4))).filter (fun S ↦
        decide (S.card = 3) && isSingleCycle (by decide) (fun d ↦
          (finEdgeRevRestrict S).toFun ((finEdgeRevRestrict {2}).toFun
            (exampleMap1RotFun d))))).card = 0 := by decide
    have c4 : ((Finset.univ : Finset (Finset (Fin 4))).filter (fun S ↦
        decide (S.card = 4) && isSingleCycle (by decide) (fun d ↦
          (finEdgeRevRestrict S).toFun ((finEdgeRevRestrict {2}).toFun
            (exampleMap1RotFun d))))).card = 0 := by decide
    rw [c0, c1, c2, c3, c4]
    push_cast; ring
  have hcardE : Fintype.card Bc.Edge = 4 := Fintype.card_congr eEc
  refine ⟨hsqt, hrev, charpoly_eq_of_charpolyRev _ _ _ hrev (by rw [hcardE]; compute_degree!) ?_⟩
  intro k hk
  rw [hcardE] at hk ⊢
  interval_cases k <;> simp [Polynomial.coeff_one]

/-- **Example 6.2 (`G^{\{a,b,c\}}`)**: exact spanning quasi-tree sets, `charpoly = X^4 + 4 X^2 + 1`,
and genus polynomial `charpolyRev = X^4 + 4 X^2 + 1` for `partialDual exampleMap1 {a,b,c}`. -/
theorem example62_partialDual_abc :
    let Tabc := ({0, 1, 2} : Finset (Fin 4)).map exampleMap1EdgeEquiv.symm.toEmbedding
    let Babc := partialDual exampleMap1 Tabc
    let ωabc := exampleMap1Orientation.toPartialDual Tabc
    let eEabc : Babc.Edge ≃ Fin 4 := exampleMap1EdgeEquiv
    (∀ S : Finset (Fin 4),
      IsSpanningQuasiTree Babc (S.map eEabc.symm.toEmbedding) ↔
        S ∈ ({∅, {0, 1}, {0, 3}, {1, 2}, {1, 3}, {0, 1, 2, 3}} : Finset (Finset (Fin 4)))) ∧
      (bouquetInterlaceMatrix Babc ωabc).charpolyRev =
        Polynomial.X ^ 4 + 4 * Polynomial.X ^ 2 + 1 ∧
      (bouquetInterlaceMatrix Babc ωabc).charpoly =
        Polynomial.X ^ 4 + 4 * Polynomial.X ^ 2 + 1 := by
  dsimp only
  let Tabc := ({0, 1, 2} : Finset (Fin 4)).map exampleMap1EdgeEquiv.symm.toEmbedding
  let Babc := partialDual exampleMap1 Tabc
  let ωabc := exampleMap1Orientation.toPartialDual Tabc
  let eEabc : Babc.Edge ≃ Fin 4 := exampleMap1EdgeEquiv
  have hB : IsBouquet Babc := isBouquet_partialDual_exampleMap1.2
  let rotABC : Fin 4 × Bool → Fin 4 × Bool :=
    fun d ↦ (finEdgeRevRestrict ({0, 1, 2} : Finset (Fin 4))).toFun (exampleMap1RotFun d)
  have hcyc : ∀ S : Finset (Fin 4),
      IsSpanningQuasiTree Babc (S.map eEabc.symm.toEmbedding) ↔
        isSingleCycle (by decide)
          (fun d ↦ (finEdgeRevRestrict S).toFun (rotABC d)) = true := by
    intro S
    rw [isSpanningQuasiTree_iff_isCyclicPerm]
    refine isCyclicPerm_iff_isSingleCycle_of_eq (by decide) (Equiv.refl _)
      (partialDual Babc (S.map eEabc.symm.toEmbedding)).rot _ fun d ↦ ?_
    let d1 : Fin 4 × Bool := (exampleMap1.rot d : Fin 4 × Bool)
    have hr1 : d1 = exampleMap1RotFun d := exampleMap1_rot_eq_rotFun d
    let d2 : Fin 4 × Bool := (Babc.rot d : Fin 4 × Bool)
    have hr2 : d2 = rotABC d :=
      (congrFun (congrArg Equiv.toFun (edgeRevRestrict_exampleMap1_eq_fin {0, 1, 2})) d1).trans
        (congrArg (finEdgeRevRestrict {0, 1, 2}).toFun hr1)
    have hpd : ((partialDual Babc (S.map eEabc.symm.toEmbedding)).rot d : Fin 4 × Bool) =
        (edgeRevRestrict exampleMap1 (S.map exampleMap1EdgeEquiv.symm.toEmbedding)).toFun d2 :=
      edgeRevRestrict_partialDual_apply exampleMap1 Tabc _ (Babc.rot d)
    exact hpd.trans <|
      (congrFun (congrArg Equiv.toFun (edgeRevRestrict_exampleMap1_eq_fin S)) d2).trans
        (congrArg (finEdgeRevRestrict S).toFun hr2)
  have hsqt : ∀ S : Finset (Fin 4),
      IsSpanningQuasiTree Babc (S.map eEabc.symm.toEmbedding) ↔
        S ∈ ({∅, {0, 1}, {0, 3}, {1, 2}, {1, 3}, {0, 1, 2, 3}} : Finset (Finset (Fin 4))) := by
    intro S; rw [hcyc S]; dsimp only [rotABC]; revert S; decide
  have hrev : (bouquetInterlaceMatrix Babc ωabc).charpolyRev =
      Polynomial.X ^ 4 + 4 * Polynomial.X ^ 2 + 1 := by
    rw [bouquetCharpolyRev_of_finBouquet (by decide) hB ωabc eEabc rotABC hcyc]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    dsimp only [rotABC]
    have c0 : ((Finset.univ : Finset (Finset (Fin 4))).filter (fun S ↦
        decide (S.card = 0) && isSingleCycle (by decide) (fun d ↦
          (finEdgeRevRestrict S).toFun ((finEdgeRevRestrict {0, 1, 2}).toFun
            (exampleMap1RotFun d))))).card = 1 := by decide
    have c1 : ((Finset.univ : Finset (Finset (Fin 4))).filter (fun S ↦
        decide (S.card = 1) && isSingleCycle (by decide) (fun d ↦
          (finEdgeRevRestrict S).toFun ((finEdgeRevRestrict {0, 1, 2}).toFun
            (exampleMap1RotFun d))))).card = 0 := by decide
    have c2 : ((Finset.univ : Finset (Finset (Fin 4))).filter (fun S ↦
        decide (S.card = 2) && isSingleCycle (by decide) (fun d ↦
          (finEdgeRevRestrict S).toFun ((finEdgeRevRestrict {0, 1, 2}).toFun
            (exampleMap1RotFun d))))).card = 4 := by decide
    have c3 : ((Finset.univ : Finset (Finset (Fin 4))).filter (fun S ↦
        decide (S.card = 3) && isSingleCycle (by decide) (fun d ↦
          (finEdgeRevRestrict S).toFun ((finEdgeRevRestrict {0, 1, 2}).toFun
            (exampleMap1RotFun d))))).card = 0 := by decide
    have c4 : ((Finset.univ : Finset (Finset (Fin 4))).filter (fun S ↦
        decide (S.card = 4) && isSingleCycle (by decide) (fun d ↦
          (finEdgeRevRestrict S).toFun ((finEdgeRevRestrict {0, 1, 2}).toFun
            (exampleMap1RotFun d))))).card = 1 := by decide
    rw [c0, c1, c2, c3, c4]
    push_cast; ring
  have hcardE : Fintype.card Babc.Edge = 4 := Fintype.card_congr eEabc
  refine ⟨hsqt, hrev, charpoly_eq_of_charpolyRev _ _ _ hrev (by rw [hcardE]; compute_degree!) ?_⟩
  intro k hk
  rw [hcardE] at hk ⊢
  interval_cases k <;> simp [Polynomial.coeff_one]

/-- **Example 7.2 (`\label{ex:lap}`)**: explicit `4 × 4` Laplacian matrix `Δ(M⃗(G))` of the directed
medial graph of `exampleMap1`, together with its Smith normal form `diag(1, 1, 6, 0)`. -/
theorem directedMedialLaplacian_exampleMap1_and_snf :
    ((directedMedialGraph exampleMap1).outLaplacianMatrix (fun _ ↦ (1 : ℤ))).submatrix
        exampleMap1EdgeEquiv.symm exampleMap1EdgeEquiv.symm =
      !![(2 : ℤ), -1, -1, 0; 0, 2, -1, -1; 0, -1, 2, -1; -2, 0, 0, 2] ∧
    ∃ U Ui V Vi : Matrix (Fin 4) (Fin 4) ℤ,
      U * Ui = 1 ∧ V * Vi = 1 ∧
        U * !![(2 : ℤ), -1, -1, 0; 0, 2, -1, -1; 0, -1, 2, -1; -2, 0, 0, 2] * V =
          Matrix.diagonal (fun i : Fin 4 ↦ ((![1, 1, 6, 0] : Fin 4 → ℕ) i : ℤ)) := by
  refine ⟨?_, ?_⟩
  · ext i j
    rw [Matrix.submatrix_apply, Matrix.of_apply, ← digraphLaplacian_def, digraphLaplacian_apply,
      outdeg_directedMedialGraph, Nat.cast_ofNat, digraphAdjMatrix_apply,
      if_congr exampleMap1EdgeEquiv.symm.injective.eq_iff rfl rfl]
    let dT : exampleMap1.D := (i, true)
    let dF : exampleMap1.D := (i, false)
    have hne_d : dT ≠ dF := fun h ↦ Bool.noConfusion (Prod.mk.inj h).2
    have hout : (directedMedialGraph exampleMap1).outEdges (exampleMap1EdgeEquiv.symm i) =
        {dT, dF} := by
      ext d
      let p : Fin 4 × Bool := d
      rw [(directedMedialGraph exampleMap1).mem_outEdges, directedMedialGraph_src,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        have hx : p.1 = i := by
          have := congrArg exampleMap1EdgeEquiv h
          rwa [Equiv.apply_symm_apply] at this
        change p = (i, true) ∨ p = (i, false)
        rcases p with ⟨x, (_ | _)⟩ <;> simp_all
      · rintro (rfl | rfl)
        · rfl
        · exact (exampleMap1.edgeOf_edgeRev (i, false)).symm
    have htgt (d : exampleMap1.D) :
        ((directedMedialGraph exampleMap1).tgt d = exampleMap1EdgeEquiv.symm j) ↔
          (exampleMap1RotFun d).1 = j := by
      rw [directedMedialGraph_tgt, ← exampleMap1EdgeEquiv.apply_eq_iff_eq, Equiv.apply_symm_apply]
      exact iff_of_eq (congrArg (fun p : Fin 4 × Bool ↦ p.1 = j) (exampleMap1_rot_eq_rotFun d))
    have hcard_f : ({e ∈ (directedMedialGraph exampleMap1).outEdges (exampleMap1EdgeEquiv.symm i) |
        (directedMedialGraph exampleMap1).tgt e = exampleMap1EdgeEquiv.symm j}).card =
        (if (exampleMap1RotFun (i, true)).1 = j then 1 else 0) +
          (if (exampleMap1RotFun (i, false)).1 = j then 1 else 0) := by
      rw [hout, Finset.card_filter, Finset.sum_pair hne_d,
        if_congr (htgt dT) rfl rfl, if_congr (htgt dF) rfl rfl]
    rw [hcard_f]
    have hfin : ∀ a b : Fin 4,
        (if a = b then (2 : ℤ) else 0) -
          ↑((if (exampleMap1RotFun (a, true)).1 = b then (1 : ℕ) else 0) +
            (if (exampleMap1RotFun (a, false)).1 = b then (1 : ℕ) else 0)) =
          ![![2, -1, -1, 0], ![0, 2, -1, -1], ![0, -1, 2, -1], ![-2, 0, 0, 2]] a b := by
      decide
    exact hfin i j
  · refine ⟨!![-1, 0, 0, 0; -2, -1, 0, 0; -3, -1, 1, 0; 1, 1, 1, 1],
      !![-1, 0, 0, 0; 2, -1, 0, 0; -1, -1, 1, 0; 0, 2, -1, 1],
      !![0, 0, 0, 1; 1, 0, -1, 1; 0, 0, 1, 1; 0, 1, -3, 1],
      !![-2, 1, 1, 0; -4, 0, 3, 1; -1, 0, 1, 0; 1, 0, 0, 0],
      matrix_of_mul_eq_one (by decide),
      matrix_of_mul_eq_one (by decide),
      ?_⟩
    refine matrix_of_mul3_eq_diagonal _ ?_
    decide

/-- **Example 7.2 (`\label{ex:lap}`)**: `laplacianCriticalGroup exampleMap1 ≃+ ZMod 6`. -/
noncomputable def laplacianCriticalGroup_exampleMap1_equiv :
    laplacianCriticalGroup exampleMap1 ≃+ ZMod 6 :=
  have hconn : IsConnectedMap exampleMap1 :=
    ((spanningQuasiTrees_exampleMap1 {2}).mpr (by decide)).isConnectedMap
  (mapCriticalGroupEquivLaplacian hconn).symm.trans mapCriticalGroup_exampleMap1_equiv

private def mkExampleMap1State (v : Fin 4 → ℤ)
    (hsum : finSum 4 v = 0) (hnonneg : ∀ i : Fin 4, i ≠ 0 → 0 ≤ v i) :
    MapEdgeChipState exampleMap1 (exampleMap1EdgeEquiv.symm 0) where
  val e := v (exampleMap1EdgeEquiv e)
  sum_eq_zero := by
    rw [← exampleMap1EdgeEquiv.symm.sum_comp (fun e ↦ v (exampleMap1EdgeEquiv e))]
    simp only [Equiv.apply_symm_apply, sum_fin_eq_finSum]
    exact hsum
  nonneg_of_ne e he :=
    hnonneg (exampleMap1EdgeEquiv e) fun h0 ↦ he (exampleMap1EdgeEquiv.injective (h0.trans
      (exampleMap1EdgeEquiv.apply_symm_apply 0).symm))

private lemma fireMapEdgeVec_exampleMap1 (v : Fin 4 → ℤ) (k : Fin 4) (j : Fin 4) :
    fireMapEdgeVec exampleMap1 exampleMap1Orientation (fun e ↦ v (exampleMap1EdgeEquiv e))
      (exampleMap1EdgeEquiv.symm k) (exampleMap1EdgeEquiv.symm j) =
      v j - (if j = k then 2 else 0) +
        (if (exampleMap1RotFun (k, false)).1 = j then 1 else 0) +
        (if (exampleMap1RotFun (k, true)).1 = j then 1 else 0) := by
  simp only [fireMapEdgeVec_def, Pi.add_apply, Pi.sub_apply, Pi.single_apply,
    Equiv.apply_symm_apply, exampleMap1EdgeEquiv.symm.apply_eq_iff_eq]
  have hh : exampleMap1Orientation.head (exampleMap1EdgeEquiv.symm k) =
      ((k, true) : exampleMap1.D) := by
    change (exampleMap1EdgeEquiv (exampleMap1EdgeEquiv.symm k), true) = (k, true)
    rw [Equiv.apply_symm_apply]
  have ht : exampleMap1Orientation.tail (exampleMap1EdgeEquiv.symm k) =
      ((k, false) : exampleMap1.D) := by
    rw [← MapOrientation.edgeRev_head, hh]; rfl
  have hcond (d : exampleMap1.D) :
      (exampleMap1EdgeEquiv.symm j = exampleMap1.edgeOf (exampleMap1.rot d)) ↔
        (exampleMap1RotFun d).1 = j := by
    rw [eq_comm, ← exampleMap1EdgeEquiv.apply_eq_iff_eq, Equiv.apply_symm_apply]
    exact iff_of_eq (congrArg (fun p : Fin 4 × Bool ↦ p.1 = j) (exampleMap1_rot_eq_rotFun d))
  rw [hh, ht, if_congr (hcond ((k, false) : exampleMap1.D)) rfl rfl,
    if_congr (hcond ((k, true) : exampleMap1.D)) rfl rfl]

private lemma validFourStepCycle_exampleMap1 (v₀ v₁ v₂ v₃ : Fin 4 → ℤ) (k₀ k₁ k₂ k₃ : Fin 4)
    (hs₀ : finSum 4 v₀ = 0) (hn₀ : ∀ i : Fin 4, i ≠ 0 → 0 ≤ v₀ i)
    (hs₁ : finSum 4 v₁ = 0) (hn₁ : ∀ i : Fin 4, i ≠ 0 → 0 ≤ v₁ i)
    (hs₂ : finSum 4 v₂ = 0) (hn₂ : ∀ i : Fin 4, i ≠ 0 → 0 ≤ v₂ i)
    (hs₃ : finSum 4 v₃ = 0) (hn₃ : ∀ i : Fin 4, i ≠ 0 → 0 ≤ v₃ i)
    (hstab : ∀ i : Fin 4, i ≠ 0 → v₀ i < 2)
    (hk₀ : k₀ = 0) (hc₁ : k₁ ≠ 0 ∧ 2 ≤ v₁ k₁) (hc₂ : k₂ ≠ 0 ∧ 2 ≤ v₂ k₂)
    (hc₃ : k₃ ≠ 0 ∧ 2 ≤ v₃ k₃)
    (hperm : ∀ j : Fin 4, ([k₀, k₁, k₂, k₃] : List (Fin 4)).count j = 1)
    (hf₀ : ∀ j : Fin 4, v₀ j - (if j = k₀ then 2 else 0) +
      (if (exampleMap1RotFun (k₀, false)).1 = j then 1 else 0) +
      (if (exampleMap1RotFun (k₀, true)).1 = j then 1 else 0) = v₁ j)
    (hf₁ : ∀ j : Fin 4, v₁ j - (if j = k₁ then 2 else 0) +
      (if (exampleMap1RotFun (k₁, false)).1 = j then 1 else 0) +
      (if (exampleMap1RotFun (k₁, true)).1 = j then 1 else 0) = v₂ j)
    (hf₂ : ∀ j : Fin 4, v₂ j - (if j = k₂ then 2 else 0) +
      (if (exampleMap1RotFun (k₂, false)).1 = j then 1 else 0) +
      (if (exampleMap1RotFun (k₂, true)).1 = j then 1 else 0) = v₃ j)
    (hf₃ : ∀ j : Fin 4, v₃ j - (if j = k₃ then 2 else 0) +
      (if (exampleMap1RotFun (k₃, false)).1 = j then 1 else 0) +
      (if (exampleMap1RotFun (k₃, true)).1 = j then 1 else 0) = v₀ j) :
    IsCriticalMapEdgeState exampleMap1 (exampleMap1EdgeEquiv.symm 0)
      (mkExampleMap1State v₀ hs₀ hn₀) := by
  let q := exampleMap1EdgeEquiv.symm 0
  let s₀ := mkExampleMap1State v₀ hs₀ hn₀
  let s₁ := mkExampleMap1State v₁ hs₁ hn₁
  let s₂ := mkExampleMap1State v₂ hs₂ hn₂
  let s₃ := mkExampleMap1State v₃ hs₃ hn₃
  have hcan₀ : CanFireMapEdge exampleMap1 q s₀ (exampleMap1EdgeEquiv.symm k₀) := by
    rw [canFireMapEdge_def, hk₀, ite_eq_left rfl]
    intro f hf
    exact hstab (exampleMap1EdgeEquiv f) fun h0 ↦
      hf (exampleMap1EdgeEquiv.injective (h0.trans (exampleMap1EdgeEquiv.apply_symm_apply 0).symm))
  have hcan₁ : CanFireMapEdge exampleMap1 q s₁ (exampleMap1EdgeEquiv.symm k₁) := by
    rw [canFireMapEdge_def, ite_eq_right (exampleMap1EdgeEquiv.symm.injective.ne hc₁.1)]
    simpa [s₁, mkExampleMap1State] using hc₁.2
  have hcan₂ : CanFireMapEdge exampleMap1 q s₂ (exampleMap1EdgeEquiv.symm k₂) := by
    rw [canFireMapEdge_def, ite_eq_right (exampleMap1EdgeEquiv.symm.injective.ne hc₂.1)]
    simpa [s₂, mkExampleMap1State] using hc₂.2
  have hcan₃ : CanFireMapEdge exampleMap1 q s₃ (exampleMap1EdgeEquiv.symm k₃) := by
    rw [canFireMapEdge_def, ite_eq_right (exampleMap1EdgeEquiv.symm.injective.ne hc₃.1)]
    simpa [s₃, mkExampleMap1State] using hc₃.2
  have hstep (va vb : Fin 4 → ℤ) (hsa : finSum 4 va = 0) (hna : ∀ i, i ≠ 0 → 0 ≤ va i)
      (hsb : finSum 4 vb = 0) (hnb : ∀ i, i ≠ 0 → 0 ≤ vb i) (k : Fin 4)
      (hc : CanFireMapEdge exampleMap1 q (mkExampleMap1State va hsa hna)
        (exampleMap1EdgeEquiv.symm k))
      (hf : ∀ j : Fin 4, va j - (if j = k then 2 else 0) +
        (if (exampleMap1RotFun (k, false)).1 = j then 1 else 0) +
        (if (exampleMap1RotFun (k, true)).1 = j then 1 else 0) = vb j) :
      fireMapEdgeState exampleMap1 q (mkExampleMap1State va hsa hna) _ hc =
        mkExampleMap1State vb hsb hnb := by
    ext e; obtain ⟨j, rfl⟩ := exampleMap1EdgeEquiv.symm.surjective e
    rw [val_fireMapEdgeState exampleMap1 exampleMap1Orientation]
    dsimp only [mkExampleMap1State]; rw [fireMapEdgeVec_exampleMap1]
    simpa [mkExampleMap1State] using hf j
  have hstep₀ := hstep v₀ v₁ hs₀ hn₀ hs₁ hn₁ k₀ hcan₀ hf₀
  have hstep₁ := hstep v₁ v₂ hs₁ hn₁ hs₂ hn₂ k₁ hcan₁ hf₁
  have hstep₂ := hstep v₂ v₃ hs₂ hn₂ hs₃ hn₃ k₂ hcan₂ hf₂
  have hstep₃ := hstep v₃ v₀ hs₃ hn₃ hs₀ hn₀ k₃ hcan₃ hf₃
  refine ⟨fun e he ↦ hstab (exampleMap1EdgeEquiv e) fun h0 ↦
      he (exampleMap1EdgeEquiv.injective (h0.trans (exampleMap1EdgeEquiv.apply_symm_apply 0).symm)),
    ([k₀, k₁, k₂, k₃] : List (Fin 4)).map exampleMap1EdgeEquiv.symm, fun e ↦ ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := exampleMap1EdgeEquiv.symm.surjective e
    have hcnt : (([k₀, k₁, k₂, k₃] : List (Fin 4)).map exampleMap1EdgeEquiv.symm).count
        (exampleMap1EdgeEquiv.symm j) = ([k₀, k₁, k₂, k₃] : List (Fin 4)).count j := by
      simp only [List.map_cons, List.map_nil, List.count_cons, List.count_nil,
        beq_iff_eq, exampleMap1EdgeEquiv.symm.injective.eq_iff]
    exact hcnt.trans (hperm j)
  · refine .cons hcan₀ ?_
    rw [hstep₀]; refine .cons hcan₁ ?_
    rw [hstep₁]; refine .cons hcan₂ ?_
    rw [hstep₂]; refine .cons hcan₃ ?_
    rw [hstep₃]; exact .nil s₀

/-- **Example 8.4 (`\label{ex:cf}`)**: complete characterization of the `6` critical states of the
edge chip-firing game on `exampleMap1` with distinguished edge `q = a` (`0`). -/
theorem isCriticalMapEdgeState_exampleMap1_iff
    (s : MapEdgeChipState exampleMap1 (exampleMap1EdgeEquiv.symm 0)) :
    IsCriticalMapEdgeState exampleMap1 (exampleMap1EdgeEquiv.symm 0) s ↔
      (fun i : Fin 4 ↦ s.val (exampleMap1EdgeEquiv.symm i)) ∈
        ({![-1, 0, 1, 0], ![-1, 1, 0, 0], ![-2, 0, 1, 1],
          ![-2, 1, 0, 1], ![-2, 1, 1, 0], ![-3, 1, 1, 1]} : Finset (Fin 4 → ℤ)) := by
  have hc1 : IsCriticalMapEdgeState exampleMap1 (exampleMap1EdgeEquiv.symm 0)
      (mkExampleMap1State ![-1, 0, 1, 0] (by decide) (by decide)) :=
    validFourStepCycle_exampleMap1 ![-1, 0, 1, 0] ![-3, 1, 2, 0] ![-3, 2, 0, 1] ![-3, 0, 1, 2]
      0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
      (by intro j; revert j; decide) (by intro j; revert j; decide)
      (by intro j; revert j; decide) (by intro j; revert j; decide) (by intro j; revert j; decide)
  have hc2 : IsCriticalMapEdgeState exampleMap1 (exampleMap1EdgeEquiv.symm 0)
      (mkExampleMap1State ![-1, 1, 0, 0] (by decide) (by decide)) :=
    validFourStepCycle_exampleMap1 ![-1, 1, 0, 0] ![-3, 2, 1, 0] ![-3, 0, 2, 1] ![-3, 1, 0, 2]
      0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
      (by intro j; revert j; decide) (by intro j; revert j; decide)
      (by intro j; revert j; decide) (by intro j; revert j; decide) (by intro j; revert j; decide)
  have hc3 : IsCriticalMapEdgeState exampleMap1 (exampleMap1EdgeEquiv.symm 0)
      (mkExampleMap1State ![-2, 0, 1, 1] (by decide) (by decide)) :=
    validFourStepCycle_exampleMap1 ![-2, 0, 1, 1] ![-4, 1, 2, 1] ![-4, 2, 0, 2] ![-4, 0, 1, 3]
      0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
      (by intro j; revert j; decide) (by intro j; revert j; decide)
      (by intro j; revert j; decide) (by intro j; revert j; decide) (by intro j; revert j; decide)
  have hc4 : IsCriticalMapEdgeState exampleMap1 (exampleMap1EdgeEquiv.symm 0)
      (mkExampleMap1State ![-2, 1, 0, 1] (by decide) (by decide)) :=
    validFourStepCycle_exampleMap1 ![-2, 1, 0, 1] ![-4, 2, 1, 1] ![-4, 0, 2, 2] ![-4, 1, 0, 3]
      0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
      (by intro j; revert j; decide) (by intro j; revert j; decide)
      (by intro j; revert j; decide) (by intro j; revert j; decide) (by intro j; revert j; decide)
  have hc5 : IsCriticalMapEdgeState exampleMap1 (exampleMap1EdgeEquiv.symm 0)
      (mkExampleMap1State ![-2, 1, 1, 0] (by decide) (by decide)) :=
    validFourStepCycle_exampleMap1 ![-2, 1, 1, 0] ![-4, 2, 2, 0] ![-4, 0, 3, 1] ![-4, 1, 1, 2]
      0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
    (by intro j; revert j; decide) (by intro j; revert j; decide)
    (by intro j; revert j; decide) (by intro j; revert j; decide) (by intro j; revert j; decide)
  have hc6 : IsCriticalMapEdgeState exampleMap1 (exampleMap1EdgeEquiv.symm 0)
      (mkExampleMap1State ![-3, 1, 1, 1] (by decide) (by decide)) :=
    validFourStepCycle_exampleMap1 ![-3, 1, 1, 1] ![-5, 2, 2, 1] ![-5, 0, 3, 2] ![-5, 1, 1, 3]
      0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
      (by intro j; revert j; decide) (by intro j; revert j; decide)
      (by intro j; revert j; decide) (by intro j; revert j; decide) (by intro j; revert j; decide)
  have heq_state (v : Fin 4 → ℤ) (hs₀ : finSum 4 v = 0) (hn₀ : ∀ i : Fin 4, i ≠ 0 → 0 ≤ v i)
      (h : (fun i : Fin 4 ↦ s.val (exampleMap1EdgeEquiv.symm i)) = v) :
      s = mkExampleMap1State v hs₀ hn₀ := by
    ext e
    have hi := congrFun h (exampleMap1EdgeEquiv e)
    simpa [mkExampleMap1State] using hi
  refine ⟨fun hcrit ↦ ?_, fun hmem ↦ ?_⟩
  · have hsum : s.val (exampleMap1EdgeEquiv.symm 0) + s.val (exampleMap1EdgeEquiv.symm 1) +
        s.val (exampleMap1EdgeEquiv.symm 2) + s.val (exampleMap1EdgeEquiv.symm 3) = 0 := by
      have hs0 := s.sum_eq_zero
      rw [← exampleMap1EdgeEquiv.symm.sum_comp s.val, sum_fin_eq_finSum] at hs0
      change s.val (exampleMap1EdgeEquiv.symm 0) +
        (s.val (exampleMap1EdgeEquiv.symm 1) +
          (s.val (exampleMap1EdgeEquiv.symm 2) +
            (s.val (exampleMap1EdgeEquiv.symm 3) + 0))) = 0 at hs0
      omega
    have hb1 : 0 ≤ s.val (exampleMap1EdgeEquiv.symm 1) ∧
        s.val (exampleMap1EdgeEquiv.symm 1) < 2 :=
      ⟨s.nonneg_of_ne _ (exampleMap1EdgeEquiv.symm.injective.ne (by decide)),
        hcrit.1 _ (exampleMap1EdgeEquiv.symm.injective.ne (by decide))⟩
    have hb2 : 0 ≤ s.val (exampleMap1EdgeEquiv.symm 2) ∧
        s.val (exampleMap1EdgeEquiv.symm 2) < 2 :=
      ⟨s.nonneg_of_ne _ (exampleMap1EdgeEquiv.symm.injective.ne (by decide)),
        hcrit.1 _ (exampleMap1EdgeEquiv.symm.injective.ne (by decide))⟩
    have hb3 : 0 ≤ s.val (exampleMap1EdgeEquiv.symm 3) ∧
        s.val (exampleMap1EdgeEquiv.symm 3) < 2 :=
      ⟨s.nonneg_of_ne _ (exampleMap1EdgeEquiv.symm.injective.ne (by decide)),
        hcrit.1 _ (exampleMap1EdgeEquiv.symm.injective.ne (by decide))⟩
    have hconn : IsConnectedMap exampleMap1 :=
      ((spanningQuasiTrees_exampleMap1 {2}).mpr (by decide)).isConnectedMap
    have hrow0 : ∀ (w : Fin 4 → ℤ) (hw_s : finSum 4 w = 0)
        (hw_n : ∀ i : Fin 4, i ≠ 0 → 0 ≤ w i),
        IsCriticalMapEdgeState exampleMap1 (exampleMap1EdgeEquiv.symm 0)
          (mkExampleMap1State w hw_s hw_n) →
        (∀ i : Fin 4, s.val (exampleMap1EdgeEquiv.symm i) - w i = ![2, -1, -1, 0] i) →
        False := by
      intro w hw_s hw_n hwc hdiff
      let sw := mkExampleMap1State w hw_s hw_n
      have hcoset : (Submodule.Quotient.mk s.toZeroSum : laplacianCriticalGroup exampleMap1) =
          Submodule.Quotient.mk sw.toZeroSum := by
        rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, mem_rowSpan_iff]
        refine ⟨Pi.single (exampleMap1EdgeEquiv.symm 0) 1, ?_⟩
        ext e
        obtain ⟨j, rfl⟩ := exampleMap1EdgeEquiv.symm.surjective e
        have hlap := congrFun (congrFun directedMedialLaplacian_exampleMap1_and_snf.1 0) j
        rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val_zero] at hlap
        rw [Matrix.single_vecMul, one_smul, Matrix.row_apply, hlap, ← hdiff j, Submodule.coe_sub,
          Pi.sub_apply, DollarGameState.coe_toZeroSum, DollarGameState.coe_toZeroSum]
        dsimp only [sw, mkExampleMap1State]; rw [Equiv.apply_symm_apply]
      have heq := (existsUnique_criticalMapEdgeState_in_coset hconn
        (exampleMap1EdgeEquiv.symm 0) (Submodule.Quotient.mk sw.toZeroSum)).unique
        ⟨hcrit, hcoset⟩ ⟨hwc, rfl⟩
      have h0 := congrArg (fun t ↦ t.val (exampleMap1EdgeEquiv.symm 0)) heq
      have hd0 := hdiff 0
      dsimp only [sw, mkExampleMap1State] at h0; rw [Equiv.apply_symm_apply] at h0
      simp only [Matrix.cons_val_zero] at hd0; omega
    have h1_cases : s.val (exampleMap1EdgeEquiv.symm 1) = 0 ∨
        s.val (exampleMap1EdgeEquiv.symm 1) = 1 := by omega
    have h2_cases : s.val (exampleMap1EdgeEquiv.symm 2) = 0 ∨
        s.val (exampleMap1EdgeEquiv.symm 2) = 1 := by omega
    have h3_cases : s.val (exampleMap1EdgeEquiv.symm 3) = 0 ∨
        s.val (exampleMap1EdgeEquiv.symm 3) = 1 := by omega
    rcases h1_cases with h1 | h1 <;> rcases h2_cases with h2 | h2 <;>
      rcases h3_cases with h3 | h3
    · refine (hrow0 ![-2, 1, 1, 0] (by decide) (by decide) hc5 fun i ↦ ?_).elim
      fin_cases i <;> dsimp <;> omega
    · refine (hrow0 ![-3, 1, 1, 1] (by decide) (by decide) hc6 fun i ↦ ?_).elim
      fin_cases i <;> dsimp <;> omega
    · rw [show (fun i ↦ s.val (exampleMap1EdgeEquiv.symm i)) = ![-1, 0, 1, 0] from
        by ext i; fin_cases i <;> dsimp <;> omega]; decide
    · rw [show (fun i ↦ s.val (exampleMap1EdgeEquiv.symm i)) = ![-2, 0, 1, 1] from
        by ext i; fin_cases i <;> dsimp <;> omega]; decide
    · rw [show (fun i ↦ s.val (exampleMap1EdgeEquiv.symm i)) = ![-1, 1, 0, 0] from
        by ext i; fin_cases i <;> dsimp <;> omega]; decide
    · rw [show (fun i ↦ s.val (exampleMap1EdgeEquiv.symm i)) = ![-2, 1, 0, 1] from
        by ext i; fin_cases i <;> dsimp <;> omega]; decide
    · rw [show (fun i ↦ s.val (exampleMap1EdgeEquiv.symm i)) = ![-2, 1, 1, 0] from
        by ext i; fin_cases i <;> dsimp <;> omega]; decide
    · rw [show (fun i ↦ s.val (exampleMap1EdgeEquiv.symm i)) = ![-3, 1, 1, 1] from
        by ext i; fin_cases i <;> dsimp <;> omega]; decide
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h
    · rwa [heq_state ![-1, 0, 1, 0] (by decide) (by decide) h]
    · rwa [heq_state ![-1, 1, 0, 0] (by decide) (by decide) h]
    · rwa [heq_state ![-2, 0, 1, 1] (by decide) (by decide) h]
    · rwa [heq_state ![-2, 1, 0, 1] (by decide) (by decide) h]
    · rwa [heq_state ![-2, 1, 1, 0] (by decide) (by decide) h]
    · rwa [heq_state ![-3, 1, 1, 1] (by decide) (by decide) h]

end Papers.arxiv_2308_13342
