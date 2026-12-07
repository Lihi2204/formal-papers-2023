module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruiwen Dong, "Termination of linear loops under commutative updates", arXiv:2302.01003 (v2),
https://arxiv.org/abs/2302.01003v2. Original paper copyright (c) 2023 Ruiwen Dong, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Computability.EffectiveAlgebra.Linear.RationalKernel
public import Papers.arxiv_2302_01003.Defs
public import Papers.arxiv_2302_01003.Duality

import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Partrec.List
import TauCeti.Computability.RE

/-!
# Computable List-Level Primitives for Commutative Linear Loop Termination

This module provides the computable list-vector, list-matrix, constraint-filtering, and rational
witness extraction primitives underlying the Theorem 5 decision procedure of Ruiwen Dong,
*Termination of linear loops under commutative updates* (`arXiv:2302.01003v2`), verified under
standard Lean axioms:

1. **Computability combinators**: `computablePred_comp`, `computablePred_forall_lt`.
2. **List-vector and list-matrix primitives**: `RatMat`, `listMatEntry`, `normVec`, `normMat`,
   `listMatTranspose`, `listMatMulVec`, `listMatPowMulVec`, together with their decoding and
   computability theorems.
3. **Zero-constraint filtering**: `dualCone_congr_set`, `filterNonzeroVecLists`,
   `filterNonzeroVecLists_def`, `computable_filterNonzeroVecLists`,
   `vecOfList_ne_zero_of_mem_filterNonzeroVecLists`, `dualCone_filterNonzeroVecLists`.
4. **Rational line witness extraction**: `extractRatLineWitnessLists`,
   `length_extractRatLineWitnessLists`, `vecOfList_extractRatLineWitnessLists`,
   `computable_extractRatLineWitnessLists`.
-/

public section

namespace Papers.arxiv_2302_01003

open BigOperators PointedCone
open Matrix hiding ratToRealVec ratToRealVec_def ratToRealVec_apply

/-! ### Section 1: Computability Combinators -/

/-- Pullback of a `ComputablePred` along a `Computable` map is `ComputablePred`. -/
theorem computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {g : α → β} (hp : ComputablePred p) (hg : Computable g) :
    ComputablePred fun a ↦ p (g a) := by
  classical exact (hp.decide.comp hg).computablePred

/-- Bounded universal quantification over `i < n a` preserves `ComputablePred`. -/
theorem computablePred_forall_lt {α : Type*} [Primcodable α] {n : α → ℕ}
    {P : α × ℕ → Prop} (hn : Computable n) (hP : ComputablePred P) :
    ComputablePred fun a ↦ ∀ i < n a, P (a, i) :=
  (ComputablePred.forall_mem_list (Primrec.list_range.to_comp.comp hn) hP).of_eq fun _ ↦ by
    simp [List.mem_range]

private theorem computable_list_foldr {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {l : α → List β} {z : α → σ} {op : α × β × σ → σ}
    (hl : Computable l) (hz : Computable z) (hop : Computable op) :
    Computable fun a ↦ (l a).foldr (fun b s ↦ op (a, b, s)) (z a) := by
  have harg : Computable fun p : α × σ × β ↦ (p.1, p.2.2, p.2.1) :=
    Computable.fst.pair
      (((Computable.snd (α := σ) (β := β)).comp (Computable.snd (α := α))).pair
        ((Computable.fst (α := σ) (β := β)).comp (Computable.snd (α := α))))
  refine (Computable.list_foldl (Computable.list_reverse.comp hl) hz (hop.comp harg).to₂).of_eq
    fun a ↦ ?_
  dsimp only
  exact List.foldl_reverse (f := fun s b ↦ op (a, b, s)) (b := z a) (l := l a)

private theorem computable_list_findSome? {α β γ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ]
    {l : α → List β} {f : α → β → Option γ} (hl : Computable l) (hf : Computable₂ f) :
    Computable fun a ↦ (l a).findSome? (f a) := by
  have hfa : Computable fun q : α × β × Option γ ↦ f q.1 q.2.1 :=
    hf.comp (Computable.fst (α := α) (β := β × Option γ))
      ((Computable.fst (α := β) (β := Option γ)).comp (Computable.snd (α := α)))
  have hacc : Computable fun q : α × β × Option γ ↦ q.2.2 :=
    (Computable.snd (α := β) (β := Option γ)).comp (Computable.snd (α := α))
  have hsome : Computable₂ fun (_ : α × β × Option γ) (c : γ) ↦ (some c : Option γ) :=
    (Computable.option_some.comp (Computable.snd (α := α × β × Option γ))).to₂
  have hcases := Computable.option_casesOn hfa hacc hsome
  refine (computable_list_foldr hl (Computable.const (none : Option γ)) hcases).of_eq fun a ↦ ?_
  induction l a with
  | nil => rfl
  | cons x xs ih => simp only [List.findSome?, List.foldr_cons, ih]; cases f a x <;> rfl

/-! ### Section 2: Basic List-Vector and List-Matrix Computable Primitives -/

/-- Rational matrix encoded as a list of row lists (`List (List ℚ)`). -/
abbrev RatMat := List (List ℚ)

/-- Read the `(i, j)` entry of a list-encoded rational matrix, defaulting out-of-bounds entries to
`0`. -/
@[expose] def listMatEntry (M : RatMat) (i j : ℕ) : ℚ := (M.getD i []).getD j 0

/-- Definitional unfolding of `listMatEntry`. -/
theorem listMatEntry_def (M : RatMat) (i j : ℕ) :
    listMatEntry M i j = (M.getD i []).getD j 0 := rfl

/-- Normalize a list-encoded rational vector to length `d` by zero-padding or truncating. -/
def normVec (d : ℕ) (v : List ℚ) : List ℚ := (List.range d).map fun i ↦ v.getD i 0

/-- Normalize a list-encoded rational matrix to a `d × d` grid via `listMatEntry`. -/
def normMat (d : ℕ) (M : RatMat) : RatMat :=
  (List.range d).map fun i ↦ (List.range d).map fun j ↦ listMatEntry M i j

/-- Compute the `n × m` transpose of an `m × n` list-encoded rational matrix. -/
def listMatTranspose (m n : ℕ) (M : RatMat) : RatMat :=
  (List.range n).map fun j ↦ (List.range m).map fun i ↦ listMatEntry M i j

/-- Multiply an `m × n` list-encoded rational matrix by a list-encoded vector. -/
def listMatMulVec (m n : ℕ) (M : RatMat) (v : List ℚ) : List ℚ :=
  (List.range m).map fun i ↦ ((List.range n).map fun j ↦ listMatEntry M i j * v.getD j 0).sum

/-- Iteratively multiply a `d × d` list-encoded rational matrix `e` times onto a vector `v`. -/
def listMatPowMulVec (d : ℕ) (M : RatMat) : ℕ → List ℚ → List ℚ
  | 0, v => normVec d v
  | e + 1, v => listMatMulVec d d M (listMatPowMulVec d M e v)

/-- Sum over `(List.range n).map f` equals `∑ i : Fin n, f i.1`. -/
theorem list_sum_map_range {A : Type*} [AddCommMonoid A] (n : ℕ) (f : ℕ → A) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

/-- Decoding `normVec d v` as a `Fin d → ℚ` vector equals `Matrix.vecOfList d v`. -/
theorem vecOfList_normVec (d : ℕ) (v : List ℚ) :
    Matrix.vecOfList d (normVec d v) = Matrix.vecOfList d v := by
  ext i; simp [normVec, List.getD_eq_getElem?_getD]

/-- Encoding `Matrix.vecOfList d v` back to a list equals `normVec d v`. -/
theorem listOfVec_vecOfList_eq_normVec (d : ℕ) (v : List ℚ) :
    Matrix.listOfVec (Matrix.vecOfList d v) = normVec d v := by
  rw [Matrix.listOfVec_def, normVec]
  exact List.ext_getElem (by simp) fun i hi₁ _ ↦ by
    have : i < d := by simpa using hi₁
    simp [List.getD_eq_getElem?_getD]

/-- Any list `v` of length `d` is fixed by `normVec d`. -/
theorem normVec_eq_self_of_length {d : ℕ} {v : List ℚ} (hv : v.length = d) :
    normVec d v = v :=
  List.ext_getElem (by simp [normVec, hv]) fun i hi₁ _ ↦ by
    have hi : i < d := by simpa [normVec] using hi₁
    simp [normVec, List.getD_eq_getElem?_getD, hi, hv]

/-- `listMatPowMulVec d M e v` always has length `d`. -/
theorem length_listMatPowMulVec (d : ℕ) (M : RatMat) (e : ℕ) (v : List ℚ) :
    (listMatPowMulVec d M e v).length = d := by
  cases e <;> simp [listMatPowMulVec, normVec, listMatMulVec]

/-- Encoding `Matrix.matOfLists d d M` back to a list of rows equals `normMat d M`. -/
theorem listsOfMat_matOfLists_eq_normMat (d : ℕ) (M : RatMat) :
    Matrix.listsOfMat (Matrix.matOfLists d d M) = normMat d M := by
  rw [Matrix.listsOfMat_def, normMat]
  exact List.ext_getElem (by simp) fun i _ _ ↦ List.ext_getElem (by simp) fun j _ _ ↦ by
    simp [Matrix.matOfLists_apply, listMatEntry]

/-- Decoding `normMat d M` as a `d × d` matrix equals `Matrix.matOfLists d d M`. -/
theorem matOfLists_normMat (d : ℕ) (M : RatMat) :
    Matrix.matOfLists d d (normMat d M) = Matrix.matOfLists d d M := by
  ext i j; simp [normMat, listMatEntry, List.getD_eq_getElem?_getD]

/-- Decoding `listMatTranspose m n M` yields the transpose `(Matrix.matOfLists m n M)ᵀ`. -/
theorem matOfLists_listMatTranspose (m n : ℕ) (M : RatMat) :
    Matrix.matOfLists n m (listMatTranspose m n M) = (Matrix.matOfLists m n M)ᵀ := by
  ext j i; simp [listMatTranspose, List.getD_eq_getElem?_getD, listMatEntry]

/-- Round-tripping `listMatTranspose d d M` through `matOfLists` and `listsOfMat` is the
identity. -/
theorem listsOfMat_matOfLists_listMatTranspose (d : ℕ) (M : RatMat) :
    Matrix.listsOfMat (Matrix.matOfLists d d (listMatTranspose d d M)) =
      listMatTranspose d d M := by
  rw [listsOfMat_matOfLists_eq_normMat]
  refine List.ext_getElem (by simp [normMat, listMatTranspose]) fun i hi₁ _ ↦ ?_
  have hi : i < d := by simpa [normMat] using hi₁
  refine List.ext_getElem (by simp [normMat, listMatTranspose]) fun j hj₁ _ ↦ ?_
  have hj : j < d := by simpa [normMat, hi] using hj₁
  simp [normMat, listMatTranspose, listMatEntry, List.getD_eq_getElem?_getD, hi, hj]

/-- Decoding `listMatMulVec m n M v` equals matrix-vector multiplication
`(Matrix.matOfLists m n M).mulVec (Matrix.vecOfList n v)`. -/
theorem vecOfList_listMatMulVec (m n : ℕ) (M : RatMat) (v : List ℚ) :
    Matrix.vecOfList m (listMatMulVec m n M v) =
      (Matrix.matOfLists m n M).mulVec (Matrix.vecOfList n v) := by
  ext i
  simp [listMatMulVec, Matrix.mulVec, dotProduct, list_sum_map_range, listMatEntry,
    List.getD_eq_getElem?_getD]

/-- Decoding `listMatPowMulVec d M e v` equals `(Matrix.matOfLists d d M ^ e).mulVec
(Matrix.vecOfList d v)`. -/
theorem vecOfList_listMatPowMulVec (d : ℕ) (M : RatMat) (e : ℕ) (v : List ℚ) :
    Matrix.vecOfList d (listMatPowMulVec d M e v) =
      (Matrix.matOfLists d d M ^ e).mulVec (Matrix.vecOfList d v) := by
  induction e with
  | zero => simp [listMatPowMulVec, vecOfList_normVec]
  | succ e ih =>
    rw [listMatPowMulVec, vecOfList_listMatMulVec, ih, pow_succ', Matrix.mulVec_mulVec]

/-- Composition of `listMatEntry` with computable functions is `Computable`. -/
theorem computable_listMatEntry {α : Type*} [Primcodable α] {M : α → RatMat}
    {i j : α → ℕ} (hM : Computable M) (hi : Computable i) (hj : Computable j) :
    Computable fun a ↦ listMatEntry (M a) (i a) (j a) :=
  (Primrec.list_getD (0 : ℚ)).to_comp.comp
    ((Primrec.list_getD ([] : List ℚ)).to_comp.comp hM hi) hj

/-- Composition of `normVec` with computable functions is `Computable`. -/
theorem computable_normVec {α : Type*} [Primcodable α] {d : α → ℕ} {v : α → List ℚ}
    (hd : Computable d) (hv : Computable v) : Computable fun a ↦ normVec (d a) (v a) :=
  (Computable.list_map (Primrec.list_range.to_comp.comp hd) (Computable₂.mk <|
    (Primrec.list_getD (0 : ℚ)).to_comp.comp (hv.comp Computable.fst) Computable.snd)).of_eq
    fun _ ↦ rfl

/-- `normMat` is `Computable`. -/
theorem computable_normMat : Computable fun q : ℕ × RatMat ↦ normMat q.1 q.2 := by
  have hrow : Primrec₂ fun (q : ℕ × RatMat) (i : ℕ) ↦
      (List.range q.1).map fun j ↦ listMatEntry q.2 i j :=
    Primrec₂.mk <| Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) <|
      Primrec₂.mk <| (Primrec.list_getD (0 : ℚ)).comp
        ((Primrec.list_getD ([] : List ℚ)).comp
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
        Primrec.snd
  exact (Primrec.list_map (Primrec.list_range.comp Primrec.fst) hrow).to_comp.of_eq fun _ ↦ rfl

/-- `listMatTranspose` is `Computable`. -/
theorem computable_listMatTranspose :
    Computable fun q : (ℕ × ℕ) × RatMat ↦ listMatTranspose q.1.1 q.1.2 q.2 := by
  have hcol : Primrec₂ fun (q : (ℕ × ℕ) × RatMat) (j : ℕ) ↦
      (List.range q.1.1).map fun i ↦ listMatEntry q.2 i j :=
    Primrec₂.mk <| Primrec.list_map
      (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) <|
      Primrec₂.mk <| (Primrec.list_getD (0 : ℚ)).comp
        ((Primrec.list_getD ([] : List ℚ)).comp
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        (Primrec.snd.comp Primrec.fst)
  exact (Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst))
    hcol).to_comp.of_eq fun _ ↦ rfl

private abbrev MulVecArgs := (ℕ × ℕ) × RatMat × List ℚ

/-- `listMatMulVec` is `Computable`. -/
theorem computable_listMatMulVec :
    Computable fun q : (ℕ × ℕ) × RatMat × List ℚ ↦ listMatMulVec q.1.1 q.1.2 q.2.1 q.2.2 := by
  have hterm : Computable fun p : (MulVecArgs × ℕ) × ℕ ↦
      listMatEntry p.1.1.2.1 p.1.2 p.2 * p.1.1.2.2.getD p.2 0 :=
    (computable_listMatEntry
      (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
      (Computable.snd.comp Computable.fst) Computable.snd).mul
      ((Primrec.list_getD (0 : ℚ)).to_comp.comp
        (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
        Computable.snd)
  have hentry : Computable₂ fun (q : MulVecArgs) (i : ℕ) ↦
      ((List.range q.1.2).map fun j ↦ listMatEntry q.2.1 i j * q.2.2.getD j 0).sum :=
    Computable₂.mk <| Computable.list_sum <| Computable.list_map
      (Primrec.list_range.to_comp.comp
        (Computable.snd.comp (Computable.fst.comp Computable.fst)))
      hterm.to₂
  exact (Computable.list_map
    (Primrec.list_range.to_comp.comp (Computable.fst.comp Computable.fst)) hentry).of_eq
    fun _ ↦ rfl

/-- `listMatPowMulVec` is `Computable`. -/
theorem computable_listMatPowMulVec :
    Computable fun q : (ℕ × RatMat) × ℕ × List ℚ ↦ listMatPowMulVec q.1.1 q.1.2 q.2.1 q.2.2 := by
  let A := (ℕ × RatMat) × ℕ × List ℚ
  have hzero := computable_normVec
    ((Computable.fst (α := ℕ) (β := RatMat)).comp
      (Computable.fst (α := ℕ × RatMat) (β := ℕ × List ℚ)))
    ((Computable.snd (α := ℕ) (β := List ℚ)).comp
      (Computable.snd (α := ℕ × RatMat) (β := ℕ × List ℚ)))
  have harg : Computable fun s : A × ℕ × List ℚ ↦ ((s.1.1.1, s.1.1.1), s.1.1.2, s.2.2) :=
    ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
      (Computable.fst.comp (Computable.fst.comp Computable.fst))).pair
      ((Computable.snd.comp (Computable.fst.comp Computable.fst)).pair
        (Computable.snd.comp Computable.snd))
  have hstep := computable_listMatMulVec.comp harg
  refine (Computable.nat_rec (Computable.fst.comp Computable.snd) hzero hstep.to₂).of_eq
    fun ⟨⟨d, M⟩, e, v⟩ ↦ ?_
  induction e with | zero => rfl | succ n ih => exact congrArg (listMatMulVec d d M) ih

/-! ### Section 3: Zero-Constraint Filtering (`filterNonzeroVecLists`) -/

/-- Two finite families of vectors generating each other's elements inside `dualCone` have equal
dual cones. -/
theorem dualCone_congr_set {d m n : ℕ} {u : Fin m → Fin d → ℝ} {v : Fin n → Fin d → ℝ}
    (hu : ∀ i, u i ∈ (dualCone v : Set (Fin d → ℝ)))
    (hv : ∀ j, v j ∈ (dualCone u : Set (Fin d → ℝ))) : dualCone u = dualCone v :=
  le_antisymm (by rw [dualCone_def, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hu i)
    (by rw [dualCone_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hv j)

private def hasNonzeroCoord (d : ℕ) (v : List ℚ) : Bool :=
  (List.range d).any fun i ↦ decide (v.getD i 0 ≠ 0)

/-- Computably filter out constraint vectors in `List (List ℚ)` whose first `d` coordinates are all
zero, preserving `dualCone` identically and ensuring all remaining constraint vectors are non-zero.
-/
def filterNonzeroVecLists (d : ℕ) (cs : List (List ℚ)) : List (List ℚ) :=
  cs.filter (hasNonzeroCoord d)

/-- Definitional characterization of `filterNonzeroVecLists`. -/
theorem filterNonzeroVecLists_def (d : ℕ) (cs : List (List ℚ)) :
    filterNonzeroVecLists d cs =
      cs.filter fun v ↦ (List.range d).any fun i ↦ decide (v.getD i 0 ≠ 0) := by rfl

/-- `filterNonzeroVecLists` is `Computable`. -/
theorem computable_filterNonzeroVecLists :
    Computable fun q : ℕ × List (List ℚ) ↦ filterNonzeroVecLists q.1 q.2 := by
  have hneq : Primrec₂ fun (p : ℕ × List ℚ) (i : ℕ) ↦ decide (p.2.getD i 0 ≠ 0) :=
    Primrec₂.mk <| (Primrec.not.comp (Primrec.eq.decide.comp
      ((Primrec.list_getD (0 : ℚ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.const (0 : ℚ)))).of_eq fun _ ↦ decide_not.symm
  have hcoord : Primrec fun p : ℕ × List ℚ ↦ hasNonzeroCoord p.1 p.2 :=
    (Primrec.list_any (Primrec.list_range.comp Primrec.fst) hneq).of_eq fun _ ↦ rfl
  have hbr : Primrec₂ fun (q : ℕ × List (List ℚ)) (v : List ℚ) ↦
      cond (hasNonzeroCoord q.1 v) [v] [] :=
    Primrec₂.mk <| (Primrec.cond (hcoord.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
      (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List (List ℚ))))
      (Primrec.const ([] : List (List ℚ)))).of_eq fun _ ↦ rfl
  refine (Primrec.list_flatten.comp (Primrec.list_map Primrec.snd hbr)).to_comp.of_eq fun q ↦ ?_
  change (q.2.map fun v ↦ cond (hasNonzeroCoord q.1 v) [v] []).flatten =
    q.2.filter (hasNonzeroCoord q.1)
  induction q.2 with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.flatten_cons, List.filter_cons, ih]
    cases hasNonzeroCoord q.1 x <;> rfl

/-- Every vector remaining in `filterNonzeroVecLists d cs` decodes to a non-zero vector in
$\mathbb{Q}^d$. -/
theorem vecOfList_ne_zero_of_mem_filterNonzeroVecLists {d : ℕ} {cs : List (List ℚ)}
    {v : List ℚ} (hv : v ∈ filterNonzeroVecLists d cs) : Matrix.vecOfList d v ≠ 0 := by
  rw [filterNonzeroVecLists_def, List.mem_filter, List.any_eq_true] at hv
  obtain ⟨_, i, hi, hne⟩ := hv; rw [List.mem_range] at hi; intro h0
  have hi0 := congrFun h0 ⟨i, hi⟩; rw [Matrix.vecOfList_apply, Pi.zero_apply] at hi0
  exact (of_decide_eq_true hne) hi0

/-- Filtering zero vectors with `filterNonzeroVecLists` preserves `dualCone` identically. -/
theorem dualCone_filterNonzeroVecLists (d : ℕ) (cs : List (List ℚ)) :
    dualCone (fun i : Fin (filterNonzeroVecLists d cs).length ↦
        ratToRealVec (Matrix.vecOfList d ((filterNonzeroVecLists d cs).getD i.1 []))) =
      dualCone (fun i : Fin cs.length ↦ ratToRealVec (Matrix.vecOfList d (cs.getD i.1 []))) := by
  let cs' := filterNonzeroVecLists d cs
  have hget_mem {l : List (List ℚ)} (i : Fin l.length) : l.getD i.1 [] ∈ l := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2, Option.getD_some]
    exact List.getElem_mem i.2
  refine dualCone_congr_set ?_ ?_
  · intro i
    have hmem : cs'.getD i.1 [] ∈ cs.filter (hasNonzeroCoord d) := hget_mem i
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp hmem).1
    have hj_getD : cs.getD j [] = cs'.getD i.1 [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hj_eq]
    change ratToRealVec (Matrix.vecOfList d (cs'.getD i.1 [])) ∈ _
    rw [← hj_getD]; exact generator_mem_dualCone _ ⟨j, hj⟩
  · intro j
    by_cases h0 : Matrix.vecOfList d (cs.getD j.1 []) = 0
    · rw [h0, ratToRealVec_zero]; exact Submodule.zero_mem _
    · obtain ⟨l, hl⟩ : ∃ l : Fin d, (cs.getD j.1 []).getD l.1 0 ≠ 0 := by
        by_contra hall; push Not at hall
        exact h0 (funext fun l ↦ by rw [Matrix.vecOfList_apply, Pi.zero_apply]; exact hall l)
      have hmem_cs' : cs.getD j.1 [] ∈ cs' := by
        rw [show cs' = filterNonzeroVecLists d cs from rfl,
          filterNonzeroVecLists_def, List.mem_filter]
        exact ⟨hget_mem j, List.any_eq_true.mpr ⟨l.1, List.mem_range.mpr l.2, decide_eq_true hl⟩⟩
      obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmem_cs'
      have hi_getD : cs'.getD i [] = cs.getD j.1 [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hi_eq]
      change ratToRealVec (Matrix.vecOfList d (cs.getD j.1 [])) ∈ _
      rw [← hi_getD]; exact generator_mem_dualCone _ ⟨i, hi⟩

/-! ### Section 4: Computable Rational Line Witness Extraction (`extractRatLineWitnessLists`) -/

private def padExpList (k : ℕ) (e : List ℕ) : List ℕ :=
  (List.range k).map fun i ↦ e.getD i 0

private def coeffOfMonomialListLists (k : ℕ) (l : List (List ℕ × ℚ)) (e : List ℕ) : ℚ :=
  l.foldr (fun p acc ↦ if padExpList k p.1 = padExpList k e then p.2 + acc else acc) 0

private def findPosMonomialStep (k : ℕ) (l : List (List ℕ × ℚ)) (p : List ℕ × ℚ) :
    Option (List ℕ × ℚ) :=
  let q := coeffOfMonomialListLists k l p.1
  if 0 < q then some (padExpList k p.1, q) else none

private def findPosMonomialListLists (k : ℕ) (l : List (List ℕ × ℚ)) : Option (List ℕ × ℚ) :=
  l.findSome? (findPosMonomialStep k l)

private def findPosMonomialTupleStep (k : ℕ) (t : List (List (List ℕ × ℚ))) (i : ℕ) :
    Option (ℕ × List ℕ × ℚ) :=
  (findPosMonomialListLists k (t.getD i [])).map fun mq ↦ (i, mq.1, mq.2)

private def findPosMonomialTupleLists (k n : ℕ) (t : List (List (List ℕ × ℚ))) :
    Option (ℕ × List ℕ × ℚ) :=
  (List.range n).findSome? (findPosMonomialTupleStep k t)

private def evalOrbitStep (d : ℕ) (pair : RatMat × ℕ) (acc : List ℚ) : List ℚ :=
  listMatPowMulVec d (listMatTranspose d d pair.1) pair.2 acc

private def evalMonomialRatVecLists (d k : ℕ) (As : List RatMat) (cs : List (List ℚ))
    (i₀ : ℕ) (m : List ℕ) (q : ℚ) : List ℚ :=
  let pairs := (List.range k).map fun j ↦ (As.getD j [], m.getD j 0)
  (pairs.foldr (evalOrbitStep d) (normVec d (cs.getD i₀ []))).map (q * ·)

/-- Computable list-level version of `Duality.extractRatLineWitness`: given dimensions `(d, k, n)`,
list-encoded rational matrices `As`, constraint vectors `cs`, and a rational kernel polynomial tuple
`P`, extracts a list-encoded rational vector of length `d` equal to `extractRatLineWitness A c P`.
-/
def extractRatLineWitnessLists (d k n : ℕ) (As : List (List (List ℚ)))
    (cs : List (List ℚ)) (P : List (List (List ℕ × ℚ))) : List ℚ :=
  Option.casesOn (findPosMonomialTupleLists k n P)
    ((List.range d).map fun _ ↦ 0)
    fun imq ↦ evalMonomialRatVecLists d k As cs imq.1 imq.2.1 imq.2.2

/-- The list witness returned by `extractRatLineWitnessLists` always has length `d`. -/
theorem length_extractRatLineWitnessLists (d k n : ℕ) (As : List RatMat)
    (cs : List (List ℚ)) (P : List (List (List ℕ × ℚ))) :
    (extractRatLineWitnessLists d k n As cs P).length = d := by
  rw [extractRatLineWitnessLists]
  cases findPosMonomialTupleLists k n P with
  | none => simp
  | some imq =>
    dsimp only [evalMonomialRatVecLists]; rw [List.length_map]
    generalize ((List.range k).map fun j ↦ (As.getD j [], imq.2.1.getD j 0)) = pairs
    cases pairs <;> simp [normVec, evalOrbitStep, length_listMatPowMulVec]

private theorem padExpList_eq_iff (k : ℕ) (u v : List ℕ) :
    padExpList k u = padExpList k v ↔ ∀ j : Fin k, u.getD j.1 0 = v.getD j.1 0 :=
  ⟨fun h j ↦ by
    simpa [padExpList, List.getD_eq_getElem?_getD, j.2] using congrArg (·.getD j.1 0) h,
   fun h ↦ List.ext_getElem (by simp [padExpList]) fun j hj _ ↦ by
     have hk : j < k := by simpa [padExpList] using hj
     simpa [padExpList] using h ⟨j, hk⟩⟩

private theorem coeffOfMonomialListLists_eq (k : ℕ) (l : List (List ℕ × ℚ)) (e : List ℕ) :
    coeffOfMonomialListLists k l e = coeffOfMonomialList l (fun j : Fin k ↦ e.getD j.1 0) := by
  induction l with
  | nil => rw [coeffOfMonomialListLists, List.foldr_nil, coeffOfMonomialList_nil]
  | cons p l ih =>
    simp only [coeffOfMonomialListLists, List.foldr_cons, coeffOfMonomialList_cons] at ih ⊢
    rw [ih]; exact if_congr (padExpList_eq_iff k p.1 e) rfl rfl

private theorem list_findSome?_map_eq {α β γ : Type*} (l : List α)
    (f : α → Option β) (g : β → γ) :
    (l.findSome? f).map g = l.findSome? fun a ↦ (f a).map g := by
  induction l with
  | nil => rfl
  | cons a l ih => dsimp only [List.findSome?]; cases f a <;> simp [ih]

private theorem findPosMonomialListLists_eq (k : ℕ) (l : List (List ℕ × ℚ)) :
    findPosMonomialListLists k l =
      (findPosMonomialInList k l).map fun mq ↦ (List.ofFn mq.1, mq.2) := by
  rw [findPosMonomialListLists, findPosMonomialInList_def, list_findSome?_map_eq]
  congr 1; funext p; dsimp only [findPosMonomialStep]; rw [coeffOfMonomialListLists_eq]
  split_ifs with hq
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    exact List.ext_getElem (by simp [padExpList]) fun j hj _ ↦ by
      have : j < k := by simpa [padExpList] using hj
      simp [padExpList]
  · rfl

private theorem findPosMonomialTupleLists_eq (k n : ℕ) (t : List (List (List ℕ × ℚ))) :
    findPosMonomialTupleLists k n t =
      (findPosMonomialInTuple k n t).map fun imq ↦ (imq.1.1, List.ofFn imq.2.1, imq.2.2) := by
  have hrg : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [findPosMonomialTupleLists, findPosMonomialInTuple_def, list_findSome?_map_eq, hrg,
    List.findSome?_map]
  congr 1; funext i; dsimp only [Function.comp_apply, findPosMonomialTupleStep]
  rw [findPosMonomialListLists_eq, Option.map_map, Option.map_map]; rfl

private theorem vecOfList_evalMonomialRatVecLists (d k n : ℕ) (As : List RatMat)
    (cs : List (List ℚ)) (i₀ : Fin n) (m : Fin k → ℕ) (q : ℚ) :
    Matrix.vecOfList d (evalMonomialRatVecLists d k As cs i₀.1 (List.ofFn m) q) =
      evalMonomialRatVec (fun j : Fin k ↦ Matrix.matOfLists d d (As.getD j.1 []))
        (fun i : Fin n ↦ Matrix.vecOfList d (cs.getD i.1 [])) i₀ m q := by
  let A : Fin k → Matrix (Fin d) (Fin d) ℚ := fun j ↦ Matrix.matOfLists d d (As.getD j.1 [])
  let c : Fin n → Fin d → ℚ := fun i ↦ Matrix.vecOfList d (cs.getD i.1 [])
  have hpairs : ((List.range k).map fun j ↦ (As.getD j [], (List.ofFn m).getD j 0)) =
      (List.finRange k).map fun j ↦ (As.getD j.1 [], m j) :=
    List.ext_getElem (by simp) fun j hj₁ _ ↦ by
      have hk : j < k := by simpa using hj₁
      simp [hk, List.getD_eq_getElem?_getD]
  have hfold : ∀ l : List (Fin k),
      Matrix.vecOfList d ((l.map fun j ↦ (As.getD j.1 [], m j)).foldr
        (evalOrbitStep d) (normVec d (cs.getD i₀.1 []))) =
      ((l.map fun j ↦ (A j)ᵀ ^ m j).prod).mulVec (c i₀) := by
    intro l; induction l with
    | nil => simp [c, vecOfList_normVec]
    | cons j l ih =>
      simp only [List.map_cons, List.foldr_cons, List.prod_cons, ← Matrix.mulVec_mulVec,
        evalOrbitStep]
      rw [vecOfList_listMatPowMulVec, matOfLists_listMatTranspose, ih]
  rw [evalMonomialRatVecLists]
  let orbitVec := ((List.range k).map fun j ↦ (As.getD j [], (List.ofFn m).getD j 0)).foldr
    (evalOrbitStep d) (normVec d (cs.getD i₀.1 []))
  have hsmul : Matrix.vecOfList d (orbitVec.map (q * ·)) = q • Matrix.vecOfList d orbitVec := by
    ext r; rw [Matrix.vecOfList_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecOfList_apply,
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases orbitVec[r.1]? <;> simp
  change Matrix.vecOfList d (orbitVec.map (q * ·)) = _
  rw [hsmul]; dsimp only [orbitVec]
  rw [hpairs, hfold (List.finRange k), ← matrixProd_def, evalMonomialRatVec_def]

/-- Soundness of `extractRatLineWitnessLists` relative to `Duality.extractRatLineWitness`. -/
theorem vecOfList_extractRatLineWitnessLists (d k n : ℕ) (As : List (List (List ℚ)))
    (cs : List (List ℚ)) (P : List (List (List ℕ × ℚ))) :
    Matrix.vecOfList d (extractRatLineWitnessLists d k n As cs P) =
      extractRatLineWitness (fun j : Fin k ↦ Matrix.matOfLists d d (As.getD j.1 []))
        (fun i : Fin n ↦ Matrix.vecOfList d (cs.getD i.1 [])) P := by
  rw [extractRatLineWitnessLists, extractRatLineWitness_def, findPosMonomialTupleLists_eq]
  cases h : findPosMonomialInTuple k n P with
  | none => ext r; simp [List.getD_eq_getElem?_getD, r.2]
  | some imq => exact vecOfList_evalMonomialRatVecLists d k n As cs imq.1 imq.2.1 imq.2.2

private theorem computable_padExpList {α : Type*} [Primcodable α] {k : α → ℕ} {e : α → List ℕ}
    (hk : Computable k) (he : Computable e) : Computable fun a ↦ padExpList (k a) (e a) :=
  (Computable.list_map (Primrec.list_range.to_comp.comp hk) (Computable₂.mk <|
    (Primrec.list_getD (0 : ℕ)).to_comp.comp (he.comp Computable.fst) Computable.snd)).of_eq
    fun _ ↦ rfl

private theorem computable_coeffOfMonomialListLists :
    Computable fun q : (ℕ × List (List ℕ × ℚ)) × List ℕ ↦
      coeffOfMonomialListLists q.1.1 q.1.2 q.2 := by
  classical
  let S := ((ℕ × List (List ℕ × ℚ)) × List ℕ) × (List ℕ × ℚ) × ℚ
  have hk : Computable fun s : S ↦ s.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have heq : ComputablePred fun s : S ↦ padExpList s.1.1.1 s.2.1.1 = padExpList s.1.1.1 s.1.2 :=
    Computable.computablePred_eq
      (computable_padExpList hk (Computable.fst.comp (Computable.fst.comp Computable.snd)))
      (computable_padExpList hk (Computable.snd.comp Computable.fst))
  have hadd : Computable fun s : S ↦ s.2.1.2 + s.2.2 :=
    (Computable.snd.comp (Computable.fst.comp Computable.snd)).add
      (Computable.snd.comp Computable.snd)
  have hstep : Computable fun s : S ↦
      cond (decide (padExpList s.1.1.1 s.2.1.1 = padExpList s.1.1.1 s.1.2))
        (s.2.1.2 + s.2.2) s.2.2 :=
    Computable.cond (computablePred_iff_computable_decide.mp heq) hadd
      (Computable.snd.comp Computable.snd)
  refine (computable_list_foldr (Computable.snd.comp Computable.fst) (Computable.const (0 : ℚ))
    hstep).of_eq fun ⟨⟨k, l⟩, e⟩ ↦ ?_
  dsimp only [coeffOfMonomialListLists]
  congr 1; ext ⟨a, b⟩ acc; by_cases h : padExpList k a = padExpList k e <;> simp [h]

private theorem computable_findPosMonomialStep :
    Computable₂ fun (q : ℕ × List (List ℕ × ℚ)) (p : List ℕ × ℚ) ↦
      findPosMonomialStep q.1 q.2 p := by
  classical
  let X := (ℕ × List (List ℕ × ℚ)) × (List ℕ × ℚ)
  have hqArg : Computable fun x : X ↦ (x.1, x.2.1) :=
    Computable.fst.pair (Computable.fst.comp Computable.snd)
  have hq := computable_coeffOfMonomialListLists.comp hqArg
  have hpos := computablePred_comp Computability.computablePred_rat_lt
    ((Computable.const (0 : ℚ)).pair hq)
  have hsome := Computable.option_some.comp
    ((computable_padExpList (Computable.fst.comp (Computable.fst (α := ℕ × List (List ℕ × ℚ))))
      (Computable.fst.comp (Computable.snd (α := ℕ × List (List ℕ × ℚ))))).pair hq)
  refine Computable₂.mk <| (Computable.cond (computablePred_iff_computable_decide.mp hpos)
    hsome (Computable.const (none : Option (List ℕ × ℚ)))).of_eq fun ⟨⟨k, l⟩, p⟩ ↦ ?_
  dsimp only [findPosMonomialStep]; by_cases h : 0 < coeffOfMonomialListLists k l p.1 <;> simp [h]

private theorem computable_findPosMonomialListLists :
    Computable fun q : ℕ × List (List ℕ × ℚ) ↦ findPosMonomialListLists q.1 q.2 :=
  (computable_list_findSome? Computable.snd computable_findPosMonomialStep).of_eq fun _ ↦ rfl

private theorem computable_findPosMonomialTupleStep :
    Computable₂ fun (q : (ℕ × ℕ) × List (List (List ℕ × ℚ))) (i : ℕ) ↦
      findPosMonomialTupleStep q.1.1 q.2 i := by
  let X := ((ℕ × ℕ) × List (List (List ℕ × ℚ))) × ℕ
  have harg : Computable fun x : X ↦ (x.1.1.1, x.1.2.getD x.2 []) :=
    (Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
      ((Primrec.list_getD ([] : List (List ℕ × ℚ))).to_comp.comp
        (Computable.snd.comp Computable.fst) Computable.snd)
  have hf : Computable fun x : X ↦ findPosMonomialListLists x.1.1.1 (x.1.2.getD x.2 []) :=
    (computable_findPosMonomialListLists.comp harg).of_eq fun _ ↦ rfl
  have hres : Computable₂ fun (x : X) (mq : List ℕ × ℚ) ↦ (x.2, mq.1, mq.2) :=
    Computable₂.mk ((Computable.snd.comp Computable.fst).pair Computable.snd)
  have hmap : Computable fun x : X ↦
      (findPosMonomialListLists x.1.1.1 (x.1.2.getD x.2 [])).map fun mq ↦ (x.2, mq.1, mq.2) :=
    (Computable.option_map hf hres).of_eq fun _ ↦ rfl
  exact Computable₂.mk (hmap.of_eq fun _ ↦ rfl)

private theorem computable_findPosMonomialTupleLists :
    Computable fun q : (ℕ × ℕ) × List (List (List ℕ × ℚ)) ↦
      findPosMonomialTupleLists q.1.1 q.1.2 q.2 :=
  (computable_list_findSome?
    (Primrec.list_range.to_comp.comp (Computable.snd.comp Computable.fst))
    computable_findPosMonomialTupleStep).of_eq fun _ ↦ rfl

private abbrev EvalWitnessArgs := (ℕ × ℕ) × (List RatMat × List (List ℚ)) × (ℕ × List ℕ × ℚ)

private theorem computable_evalMonomialRatVecLists_aux :
    Computable fun a : EvalWitnessArgs ↦
      evalMonomialRatVecLists a.1.1 a.1.2 a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2.1 a.2.2.2.2 := by
  have hd : Computable fun a : EvalWitnessArgs ↦ a.1.1 := Computable.fst.comp Computable.fst
  have hAs : Computable fun a : EvalWitnessArgs ↦ a.2.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  have hm : Computable fun a : EvalWitnessArgs ↦ a.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hq : Computable fun a : EvalWitnessArgs ↦ a.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hpairs := Computable.list_map
    (Primrec.list_range.to_comp.comp (Computable.snd.comp Computable.fst))
    (((Primrec.list_getD ([] : RatMat)).to_comp.comp (hAs.comp Computable.fst) Computable.snd).pair
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp (hm.comp Computable.fst) Computable.snd)).to₂
  have hinit := computable_normVec hd ((Primrec.list_getD ([] : List ℚ)).to_comp.comp
    (Computable.snd.comp (Computable.fst.comp Computable.snd))
    (Computable.fst.comp (Computable.snd.comp Computable.snd)))
  have htrArg : Computable fun s : EvalWitnessArgs × (RatMat × ℕ) × List ℚ ↦
      ((s.1.1.1, s.1.1.1), s.2.1.1) :=
    ((hd.comp Computable.fst).pair (hd.comp Computable.fst)).pair
      (Computable.fst.comp (Computable.fst.comp Computable.snd))
  have htr := computable_listMatTranspose.comp htrArg
  have hpowArg := ((hd.comp Computable.fst).pair htr).pair
    ((Computable.snd.comp (Computable.fst.comp Computable.snd)).pair
      (Computable.snd.comp Computable.snd))
  have horbit := computable_list_foldr hpairs hinit (computable_listMatPowMulVec.comp hpowArg)
  exact (Computable.list_map horbit ((hq.comp Computable.fst).mul Computable.snd).to₂).of_eq
    fun _ ↦ rfl

private abbrev WitnessInput :=
  (ℕ × ℕ × ℕ) × List RatMat × List (List ℚ) × List (List (List ℕ × ℚ))

/-- `extractRatLineWitnessLists` is `Computable` on list-encoded dimensions, matrices, constraint
vectors, and rational kernel polynomial tuples. -/
theorem computable_extractRatLineWitnessLists :
    Computable fun q :
        (ℕ × ℕ × ℕ) × List RatMat × List (List ℚ) × List (List (List ℕ × ℚ)) ↦
      extractRatLineWitnessLists q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2.1 q.2.2.2 := by
  have hd : Computable fun q : WitnessInput ↦ q.1.1 := Computable.fst.comp Computable.fst
  have hk : Computable fun q : WitnessInput ↦ q.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hfind := computable_findPosMonomialTupleLists.comp
    ((hk.pair (Computable.snd.comp (Computable.snd.comp Computable.fst))).pair
      (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hnone := Computable.list_map (Primrec.list_range.to_comp.comp hd)
    (Computable.const (0 : ℚ)).to₂
  have hsome := computable_evalMonomialRatVecLists_aux.comp
    (((hd.comp Computable.fst).pair (hk.comp Computable.fst)).pair
      ((((Computable.fst.comp Computable.snd).comp Computable.fst).pair
        ((Computable.fst.comp (Computable.snd.comp Computable.snd)).comp Computable.fst)).pair
        Computable.snd))
  exact (Computable.option_casesOn hfind hnone hsome.to₂).of_eq fun _ ↦ rfl

end Papers.arxiv_2302_01003
