module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, Ekin Akyurek, Yuyang Wang,
   "Backpropagation through Back Substitution with a Backslash", arXiv:2303.15449 (v2),
   https://arxiv.org/abs/2303.15449. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.RingTheory.Nilpotent.UpperTriangular
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Weighted Directed Acyclic Graphs, Path Weights, Elimination, and Sink Augmentation

Formalization of Sections 3.1.1–3.1.4 of Edelman, Akyürek, and Wang,
*Backpropagation through Back Substitution with a Backslash* (`arXiv:2303.15449v2`), under standard
Lean axioms:

1. **Weighted acyclic digraphs and path weights**: nilpotent Neumann-series inversion
   (`one_sub_inv_eq_sum_pow_of_pow_eq_zero`), specialization to strictly triangular and acyclic
   digraph matrices, exact identification of `(W ^ k) u v` and `((1 - W)⁻¹) u v` with finite sums
   of directed walk weights (`walkWeight`), explicit recursive forward and back substitution
   (`forwardSubst`, `backSubst`), forward/backward path-weight equivalence, and the 5-node DAG
   example (`hwEdgeMatrix`).
2. **Row factorization and Catalan parenthesizations**: general row factorization
   `(1 - U)⁻¹ = ((List.finRange n).map (rowFactor U)).prod`, transvection factorization for the
   5-node DAG, associative tree evaluation (`evalTreeProd`), and Catalan parenthesization counting
   (`card_parenthesizations_eq_catalan`, `catalan 5 = 42`).
3. **Node/edge elimination**: rank-one update `eliminateNode U v`, strict upper triangularity,
   `(1 - eliminateNode U v)⁻¹ = (1 - U)⁻¹.submatrix Subtype.val Subtype.val`, and the 4-node
   eliminated DAG.
4. **Sink edge addition**: `appendSinkEdge U t e`, two-factor block inverse, folding the added
   edge weight into the sink vector, and the 5-node DAG specialization.
-/

public section

open Matrix Finset

namespace Papers.arxiv_2303_15449

/-! ### 1. Weighted Acyclic Digraphs, Neumann Series, and Forward/Back Substitution -/

section NeumannSeries

variable {n R : Type*} [Fintype n] [DecidableEq n]

private theorem one_sub_mul_geomSum_of_pow_eq_zero [Ring R] {A : Matrix n n R} {m : ℕ}
    (hA : A ^ m = 0) : (1 - A) * ∑ k ∈ Finset.range m, A ^ k = 1 := by
  have haux : ∀ r : ℕ, (1 - A) * ∑ k ∈ Finset.range r, A ^ k = 1 - A ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
      abel
  rw [haux, hA, sub_zero]

/-- If `A ^ m = 0` over a commutative ring, then `1 - A` is a unit. -/
theorem isUnit_one_sub_of_pow_eq_zero [CommRing R] {A : Matrix n n R} {m : ℕ} (hA : A ^ m = 0) :
    IsUnit (1 - A) := by
  have hmul := one_sub_mul_geomSum_of_pow_eq_zero hA
  exact ⟨⟨1 - A, ∑ k ∈ Finset.range m, A ^ k, hmul, mul_eq_one_comm.mp hmul⟩, rfl⟩

/-- If `A ^ m = 0` over a commutative ring, then `(1 - A)⁻¹ = ∑ k < m, A ^ k`. -/
theorem one_sub_inv_eq_sum_pow_of_pow_eq_zero [CommRing R] {A : Matrix n n R} {m : ℕ}
    (hA : A ^ m = 0) : (1 - A)⁻¹ = ∑ k ∈ Finset.range m, A ^ k :=
  Matrix.inv_eq_right_inv (one_sub_mul_geomSum_of_pow_eq_zero hA)

/-- For any strictly upper-triangular matrix `U`, `1 - U` is a unit. -/
theorem isUnit_one_sub_of_isStrictlyUpperTriangular [CommRing R] [Preorder n]
    {U : Matrix n n R} (hU : U.IsStrictlyUpperTriangular) : IsUnit (1 - U) :=
  isUnit_one_sub_of_pow_eq_zero hU.pow_card_eq_zero

/-- Neumann series for strictly upper-triangular `U`: `(1 - U)⁻¹ = ∑ k < card n, U ^ k`. -/
theorem one_sub_inv_eq_sum_pow_of_isStrictlyUpperTriangular [CommRing R] [Preorder n]
    {U : Matrix n n R} (hU : U.IsStrictlyUpperTriangular) :
    (1 - U)⁻¹ = ∑ k ∈ Finset.range (Fintype.card n), U ^ k :=
  one_sub_inv_eq_sum_pow_of_pow_eq_zero hU.pow_card_eq_zero

/-- If `Lᵀ` is strictly upper triangular, then `L ^ card n = 0`. -/
theorem pow_card_eq_zero_of_transpose_isStrictlyUpperTriangular [CommRing R] [Preorder n]
    {L : Matrix n n R} (hL : Lᵀ.IsStrictlyUpperTriangular) : L ^ Fintype.card n = 0 := by
  have h : (L ^ Fintype.card n)ᵀ = 0 := by rw [Matrix.transpose_pow, hL.pow_card_eq_zero]
  simpa using congrArg Matrix.transpose h

/-- If `Lᵀ` is strictly upper triangular, then `1 - L` is a unit. -/
theorem isUnit_one_sub_of_transpose_isStrictlyUpperTriangular [CommRing R] [Preorder n]
    {L : Matrix n n R} (hL : Lᵀ.IsStrictlyUpperTriangular) : IsUnit (1 - L) :=
  isUnit_one_sub_of_pow_eq_zero (pow_card_eq_zero_of_transpose_isStrictlyUpperTriangular hL)

/-- Neumann series for strictly lower-triangular `L` (i.e. `Lᵀ` strictly upper triangular). -/
theorem one_sub_inv_eq_sum_pow_of_transpose_isStrictlyUpperTriangular [CommRing R] [Preorder n]
    {L : Matrix n n R} (hL : Lᵀ.IsStrictlyUpperTriangular) :
    (1 - L)⁻¹ = ∑ k ∈ Finset.range (Fintype.card n), L ^ k :=
  one_sub_inv_eq_sum_pow_of_pow_eq_zero
    (pow_card_eq_zero_of_transpose_isStrictlyUpperTriangular hL)

end NeumannSeries

section AcyclicWalkWeights

variable {V R : Type*}

/-- Product of edge weights `W x y` along a directed walk `p : TauCeti.ArrowWalk D.AdjHom u v`. -/
def walkWeight [Mul R] [One R] (W : Matrix V V R) {D : Digraph V} {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk D.AdjHom u v → R
  | _, @Quiver.Path.nil _ .(_) _ => 1
  | _, @Quiver.Path.cons _ .(_) _ x y p _ => walkWeight W p * W x y

/-- The weight of the empty walk at `u` is `1`. -/
@[simp]
theorem walkWeight_nil [Mul R] [One R] (W : Matrix V V R) {D : Digraph V} (u : V) :
    walkWeight W (TauCeti.ArrowWalk.nil (Q := D.AdjHom) u) = 1 := by rfl

/-- Appending an edge `(x, v)` multiplies the walk weight on the right by `W x v`. -/
@[simp]
theorem walkWeight_cons [Mul R] [One R] (W : Matrix V V R) {D : Digraph V} {u x v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u x) (e : D.AdjHom x v) :
    walkWeight W (p.cons e) = walkWeight W p * W x v := by rfl

/-- Walk weight is multiplicative under walk concatenation. -/
theorem walkWeight_comp [Monoid R] (W : Matrix V V R) {D : Digraph V} {u x v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u x) (q : TauCeti.ArrowWalk D.AdjHom x v) :
    walkWeight W (p.comp q) = walkWeight W p * walkWeight W q := by
  induction q with
  | nil => simp [TauCeti.ArrowWalk.comp]
  | cons q e ih =>
    have hcomp : p.comp (TauCeti.ArrowWalk.cons q e) = (p.comp q).cons e := rfl
    rw [hcomp, walkWeight_cons, walkWeight_cons, ih, mul_assoc]

/-- If `W` is supported on the edges of an acyclic finite digraph `D`, then `W ^ card V = 0`. -/
theorem pow_card_eq_zero_of_isAcyclic [Fintype V] [DecidableEq V] [Semiring R]
    {D : Digraph V} (hD : D.IsAcyclic) {W : Matrix V V R}
    (hW : ∀ u v, ¬ D.Adj u v → W u v = 0) : W ^ Fintype.card V = 0 := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD
  have hSBT : W.IsStrictlyBlockTriangular σ :=
    Matrix.isStrictlyBlockTriangular_iff.mpr fun u v hlt ↦ hW u v fun hadj ↦ hlt (hσ hadj)
  exact hSBT.pow_card_eq_zero

/-- For `W` supported on an acyclic finite digraph `D`, `1 - W` is a unit. -/
theorem isUnit_one_sub_of_isAcyclic [Fintype V] [DecidableEq V] [CommRing R]
    {D : Digraph V} (hD : D.IsAcyclic) {W : Matrix V V R}
    (hW : ∀ u v, ¬ D.Adj u v → W u v = 0) : IsUnit (1 - W) :=
  isUnit_one_sub_of_pow_eq_zero (pow_card_eq_zero_of_isAcyclic hD hW)

/-- Neumann series for `W` supported on an acyclic finite digraph `D`. -/
theorem one_sub_inv_eq_sum_pow_of_isAcyclic [Fintype V] [DecidableEq V] [CommRing R]
    {D : Digraph V} (hD : D.IsAcyclic) {W : Matrix V V R}
    (hW : ∀ u v, ¬ D.Adj u v → W u v = 0) :
    (1 - W)⁻¹ = ∑ k ∈ Finset.range (Fintype.card V), W ^ k :=
  one_sub_inv_eq_sum_pow_of_pow_eq_zero (pow_card_eq_zero_of_isAcyclic hD hW)

private def arrowWalkLengthSuccEquiv (D : Digraph V) (k : ℕ) (u v : V) :
    {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k + 1} ≃
      Σ x : V, {q : TauCeti.ArrowWalk D.AdjHom u x // q.length = k} × D.AdjHom x v where
  toFun := fun ⟨p, hp⟩ ↦
    match p, hp with
    | .cons q e, h => ⟨_, ⟨q, Nat.succ.inj h⟩, e⟩
  invFun := fun ⟨_, ⟨q, hq⟩, e⟩ ↦ ⟨q.cons e, congrArg Nat.succ hq⟩
  left_inv := by
    rintro ⟨p, hp⟩
    cases p with
    | nil => cases hp
    | cons _ _ => rfl
  right_inv := by rintro ⟨_, ⟨_, _⟩, _⟩; rfl

/-- On a finite vertex type, there are finitely many length-`k` walks from `u` to `v`. -/
theorem finite_arrowWalk_of_length [Finite V] (D : Digraph V) (k : ℕ) (u v : V) :
    Finite {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k} := by
  induction k generalizing v with
  | zero =>
    refine @Finite.of_subsingleton _ ⟨?_⟩
    rintro ⟨p₁, h₁⟩ ⟨p₂, h₂⟩
    cases p₁ with
    | nil => cases p₂ with | nil => rfl | cons _ _ => cases h₂
    | cons _ _ => cases h₁
  | succ k ih =>
    have : ∀ x : V, Finite {q : TauCeti.ArrowWalk D.AdjHom u x // q.length = k} := ih
    exact Finite.of_equiv _ (arrowWalkLengthSuccEquiv D k u v).symm

/-- Every directed walk in a finite acyclic digraph has length strictly less than `card V`. -/
theorem arrowWalk_length_lt_card_of_isAcyclic [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) : p.length < Fintype.card V := by
  have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp (hD.isPath_arrowWalk p)
  have hlen : p.vertices.length = p.length + 1 := by
    rw [p.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map, p.length_arrows]
  have hle : p.vertices.length ≤ Fintype.card V := hnodup.length_le_card
  omega

private def arrowWalkEquivSigmaLength [Fintype V] {D : Digraph V} (hD : D.IsAcyclic) (u v : V) :
    TauCeti.ArrowWalk D.AdjHom u v ≃
      Σ k : Fin (Fintype.card V), {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k.val} where
  toFun p := ⟨⟨p.length, arrowWalk_length_lt_card_of_isAcyclic hD p⟩, ⟨p, rfl⟩⟩
  invFun x := x.2.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨k, hk⟩, ⟨p, hp⟩⟩
    dsimp only at hp
    subst hp
    rfl

/-- On a finite acyclic digraph, there are finitely many directed walks from `u` to `v`. -/
theorem finite_arrowWalk_of_isAcyclic [Finite V] {D : Digraph V} (hD : D.IsAcyclic) (u v : V) :
    Finite (TauCeti.ArrowWalk D.AdjHom u v) := by
  let _ : Fintype V := Fintype.ofFinite V
  have : ∀ k : Fin (Fintype.card V),
      Finite {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k.val} :=
    fun k ↦ finite_arrowWalk_of_length D k.val u v
  exact Finite.of_equiv _ (arrowWalkEquivSigmaLength hD u v).symm

private theorem sum_adjHom_mul [Semiring R] {D : Digraph V} {W : Matrix V V R}
    (hW : ∀ u v, ¬ D.Adj u v → W u v = 0) {α : Type*} [Fintype α]
    (f : α → R) (x v : V) [Fintype (D.AdjHom x v)] :
    (∑ q : α, f q) * W x v = ∑ s : α × D.AdjHom x v, f s.1 * W x v := by
  rw [Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hadj : D.Adj x v
  · have huniq : Unique (D.AdjHom x v) := { default := ⟨hadj⟩, uniq := fun ⟨_⟩ ↦ rfl }
    rw [Fintype.sum_unique]
  · have hemp : IsEmpty (D.AdjHom x v) := ⟨fun e ↦ hadj e.down⟩
    rw [hW x v hadj, mul_zero, Fintype.sum_empty]

/-- Entry `(u, v)` of `W ^ k` equals the sum of `walkWeight W p` over all length-`k` directed
walks from `u` to `v` in `D`. -/
theorem pow_apply_eq_sum_walkWeight [Fintype V] [DecidableEq V] [Semiring R]
    {D : Digraph V} {W : Matrix V V R} (hW : ∀ u v, ¬ D.Adj u v → W u v = 0)
    (k : ℕ) (u v : V) [Fintype {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k}] :
    (W ^ k) u v =
      ∑ p : {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k}, walkWeight W p.1 := by
  classical
  induction k generalizing v with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      rw [Fintype.sum_eq_single ⟨.nil u, rfl⟩]
      · simp
      · rintro ⟨p, hp⟩ hne
        cases p with
        | nil => exact (hne rfl).elim
        | cons _ _ => cases hp
    · simp only [huv, ↓reduceIte]
      have hemp : IsEmpty {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = 0} :=
        ⟨fun ⟨p, hp⟩ ↦ huv (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ u v p hp)⟩
      exact (Fintype.sum_empty _).symm
  | succ k ih =>
    let _ (x : V) : Fintype {q : TauCeti.ArrowWalk D.AdjHom u x // q.length = k} :=
      have := finite_arrowWalk_of_length D k u x; Fintype.ofFinite _
    rw [pow_succ, Matrix.mul_apply]
    have heq := Fintype.sum_equiv (arrowWalkLengthSuccEquiv D k u v)
      (fun p ↦ walkWeight W p.1) (fun s ↦ walkWeight W s.2.1.1 * W s.1 v) (by
        rintro ⟨p, hp⟩
        cases p with | nil => cases hp | cons q e => exact walkWeight_cons W q e)
    rw [heq, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [ih x, sum_adjHom_mul hW]

private def walkTupleSuccEquiv (D : Digraph V) (k : ℕ) (u v : V) :
    {c : Fin (k + 2) → V //
        c 0 = u ∧ c (Fin.last (k + 1)) = v ∧ ∀ i : Fin (k + 1), D.Adj (c i.castSucc) (c i.succ)} ≃
      Σ x : V,
        {c : Fin (k + 1) → V //
          c 0 = u ∧ c (Fin.last k) = x ∧ ∀ i : Fin k, D.Adj (c i.castSucc) (c i.succ)} ×
        D.AdjHom x v where
  toFun := fun ⟨c, h0, hl, hs⟩ ↦
    ⟨c (Fin.last k).castSucc,
      ⟨Fin.init c, by simpa [Fin.init] using h0, rfl, fun i ↦ by
        have h1 : (Fin.init c) i.castSucc = c i.castSucc.castSucc := rfl
        have h2 : (Fin.init c) i.succ = c i.castSucc.succ := by simp only [Fin.init]; congr 1
        rw [h1, h2]; exact hs i.castSucc⟩,
      ⟨by simpa [hl] using hs (Fin.last k)⟩⟩
  invFun := fun ⟨x, ⟨c, h0, hl, hs⟩, e⟩ ↦
    ⟨Fin.snoc (α := fun _ ↦ V) c v, by simpa using h0, by simp, fun i ↦ by
      refine Fin.lastCases (by simpa [hl] using e.down) (fun j ↦ ?_) i
      have h1 : Fin.snoc (α := fun _ ↦ V) c v j.castSucc.castSucc = c j.castSucc := by simp
      have h2 : Fin.snoc (α := fun _ ↦ V) c v j.castSucc.succ = c j.succ := by
        rw [show j.castSucc.succ = j.succ.castSucc from Fin.ext rfl]
        exact Fin.snoc_castSucc (α := fun _ ↦ V) v c j.succ
      rw [h1, h2]; exact hs j⟩
  left_inv := fun ⟨c, _, hl, _⟩ ↦ Subtype.ext <| funext <|
    Fin.lastCases (by simpa using hl.symm) (fun j ↦ by simp [Fin.init])
  right_inv := by
    rintro ⟨x, ⟨c, _, hl, _⟩, ⟨_⟩⟩
    have hx : Fin.snoc (α := fun _ ↦ V) c v (Fin.last k).castSucc = x := by simp [hl]
    refine Sigma.ext hx ?_
    subst hx
    simp only [Fin.init_snoc, heq_eq_eq]

/-- Walk-tuple form of `pow_apply_eq_sum_walkWeight`: `(W ^ k) u v` equals the sum of edge-weight
products over all length-`k` directed vertex tuples from `u` to `v` in `D`. -/
theorem pow_apply_eq_sum_walkTuple [Fintype V] [DecidableEq V] [CommSemiring R]
    {D : Digraph V} {W : Matrix V V R} (hW : ∀ u v, ¬ D.Adj u v → W u v = 0)
    (k : ℕ) (u v : V)
    [Fintype {c : Fin (k + 1) → V //
      c 0 = u ∧ c (Fin.last k) = v ∧ ∀ i : Fin k, D.Adj (c i.castSucc) (c i.succ)}] :
    (W ^ k) u v =
      ∑ c : {c : Fin (k + 1) → V //
        c 0 = u ∧ c (Fin.last k) = v ∧ ∀ i : Fin k, D.Adj (c i.castSucc) (c i.succ)},
        ∏ i : Fin k, W (c.1 i.castSucc) (c.1 i.succ) := by
  classical
  induction k generalizing v with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      rw [Fintype.sum_eq_single ⟨fun _ ↦ u, rfl, rfl, fun i ↦ Fin.elim0 i⟩]
      · simp
      · rintro ⟨c, hc0, _, _⟩ hne
        exact (hne (Subtype.ext (funext fun i ↦ by fin_cases i; exact hc0))).elim
    · simp only [huv, ↓reduceIte]
      have hemp : IsEmpty {c : Fin 1 → V //
          c 0 = u ∧ c (Fin.last 0) = v ∧ ∀ i : Fin 0, D.Adj (c i.castSucc) (c i.succ)} :=
        ⟨fun ⟨c, hc0, hcl, _⟩ ↦ huv (hc0.symm.trans hcl)⟩
      exact (Fintype.sum_empty _).symm
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have heq := Fintype.sum_equiv (walkTupleSuccEquiv D k u v)
      (fun c ↦ ∏ i : Fin (k + 1), W (c.1 i.castSucc) (c.1 i.succ))
      (fun s ↦ (∏ i : Fin k, W (s.2.1.1 i.castSucc) (s.2.1.1 i.succ)) * W s.1 v)
      (by
        rintro ⟨c, _, hl, _⟩
        rw [Fin.prod_univ_castSucc]
        refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ ↦ rfl) ?_
        simp [walkTupleSuccEquiv, hl])
    rw [heq, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [ih x, sum_adjHom_mul hW]

/-- Path-weights matrix theorem: on any finite acyclic digraph `D` with
edge-weight matrix `W`, entry `(u, v)` of `(1 - W)⁻¹` equals the finite sum of `walkWeight W p`
over all directed walks `p` from `u` to `v`. -/
theorem one_sub_inv_apply_eq_sum_walkWeight [Fintype V] [DecidableEq V] [CommRing R]
    {D : Digraph V} (hD : D.IsAcyclic) {W : Matrix V V R}
    (hW : ∀ u v, ¬ D.Adj u v → W u v = 0) (u v : V)
    [Fintype (TauCeti.ArrowWalk D.AdjHom u v)] :
    ((1 - W)⁻¹) u v = ∑ p : TauCeti.ArrowWalk D.AdjHom u v, walkWeight W p := by
  classical
  let _ (k : Fin (Fintype.card V)) :
      Fintype {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = k.val} :=
    have := finite_arrowWalk_of_length D k.val u v; Fintype.ofFinite _
  rw [one_sub_inv_eq_sum_pow_of_isAcyclic hD hW, Matrix.sum_apply, ← Fin.sum_univ_eq_sum_range]
  have heq := Fintype.sum_equiv (arrowWalkEquivSigmaLength hD u v)
    (fun p ↦ walkWeight W p) (fun s ↦ walkWeight W s.2.1) (fun _ ↦ rfl)
  rw [heq, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun k _ ↦ pow_apply_eq_sum_walkWeight hW k.val u v

end AcyclicWalkWeights

section ForwardBackSubst

variable {n : ℕ} {R : Type*}

/-- Explicit forward substitution solving `(1 - L) *ᵥ x = b` for strictly lower-triangular `L`. -/
def forwardSubst [Semiring R] (L : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (i : Fin n) : R :=
  b i + ∑ j ∈ (Finset.univ.filter (· < i)).attach, L i j.1 * forwardSubst L b j.1
termination_by i.val
decreasing_by exact (Finset.mem_filter.mp j.2).2

/-- Recurrence equation for `forwardSubst`. -/
theorem forwardSubst_apply [Semiring R] (L : Matrix (Fin n) (Fin n) R) (b : Fin n → R)
    (i : Fin n) :
    forwardSubst L b i =
      b i + ∑ j ∈ Finset.univ.filter (· < i), L i j * forwardSubst L b j := by
  rw [forwardSubst,
    Finset.sum_attach (Finset.univ.filter (· < i)) (fun j ↦ L i j * forwardSubst L b j)]

/-- Explicit back substitution solving `(1 - U) *ᵥ y = b` for strictly upper-triangular `U`. -/
def backSubst [Semiring R] (U : Matrix (Fin n) (Fin n) R) (b : Fin n → R) (i : Fin n) : R :=
  b i + ∑ j ∈ (Finset.univ.filter (i < ·)).attach, U i j.1 * backSubst U b j.1
termination_by n - 1 - i.val
decreasing_by
  have hlt : i.val < j.1.val := (Finset.mem_filter.mp j.2).2
  exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hlt (Nat.le_sub_one_of_lt j.1.isLt)) hlt

/-- Recurrence equation for `backSubst`. -/
theorem backSubst_apply [Semiring R] (U : Matrix (Fin n) (Fin n) R) (b : Fin n → R)
    (i : Fin n) :
    backSubst U b i =
      b i + ∑ j ∈ Finset.univ.filter (i < ·), U i j * backSubst U b j := by
  rw [backSubst,
    Finset.sum_attach (Finset.univ.filter (i < ·)) (fun j ↦ U i j * backSubst U b j)]

/-- Forward substitution solves `(1 - L) *ᵥ x = b` whenever `Lᵀ` is strictly upper triangular. -/
theorem one_sub_mulVec_forwardSubst [Ring R] {L : Matrix (Fin n) (Fin n) R}
    (hL : Lᵀ.IsStrictlyUpperTriangular) (b : Fin n → R) :
    (1 - L) *ᵥ forwardSubst L b = b := by
  ext i
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec, Matrix.mulVec, dotProduct]
  have hsum : ∑ j : Fin n, L i j * forwardSubst L b j =
      ∑ j ∈ Finset.univ.filter (· < i), L i j * forwardSubst L b j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
    have hlt : ¬ (j < i) := by simpa using hnot
    have hzero : L i j = 0 := Matrix.isStrictlyUpperTriangular_iff.mp hL hlt
    rw [hzero, zero_mul]
  rw [hsum, forwardSubst_apply, add_sub_cancel_right]

/-- Forward substitution computes `(1 - L)⁻¹ *ᵥ b`. -/
theorem forwardSubst_eq_inv_mulVec [CommRing R] {L : Matrix (Fin n) (Fin n) R}
    (hL : Lᵀ.IsStrictlyUpperTriangular) (b : Fin n → R) :
    forwardSubst L b = (1 - L)⁻¹ *ᵥ b := by
  have hdet : IsUnit (1 - L).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_one_sub_of_transpose_isStrictlyUpperTriangular hL)
  calc forwardSubst L b
      = ((1 - L)⁻¹ * (1 - L)) *ᵥ forwardSubst L b := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (1 - L)⁻¹ *ᵥ ((1 - L) *ᵥ forwardSubst L b) := by rw [Matrix.mulVec_mulVec]
    _ = (1 - L)⁻¹ *ᵥ b := by rw [one_sub_mulVec_forwardSubst hL b]

/-- Back substitution solves `(1 - U) *ᵥ y = b` whenever `U` is strictly upper triangular. -/
theorem one_sub_mulVec_backSubst [Ring R] {U : Matrix (Fin n) (Fin n) R}
    (hU : U.IsStrictlyUpperTriangular) (b : Fin n → R) :
    (1 - U) *ᵥ backSubst U b = b := by
  ext i
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec, Matrix.mulVec, dotProduct]
  have hsum : ∑ j : Fin n, U i j * backSubst U b j =
      ∑ j ∈ Finset.univ.filter (i < ·), U i j * backSubst U b j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
    have hlt : ¬ (i < j) := by simpa using hnot
    rw [Matrix.isStrictlyUpperTriangular_iff.mp hU hlt, zero_mul]
  rw [hsum, backSubst_apply, add_sub_cancel_right]

/-- Back substitution computes `(1 - U)⁻¹ *ᵥ b`. -/
theorem backSubst_eq_inv_mulVec [CommRing R] {U : Matrix (Fin n) (Fin n) R}
    (hU : U.IsStrictlyUpperTriangular) (b : Fin n → R) :
    backSubst U b = (1 - U)⁻¹ *ᵥ b := by
  have hdet : IsUnit (1 - U).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_isStrictlyUpperTriangular hU)
  calc backSubst U b
      = ((1 - U)⁻¹ * (1 - U)) *ᵥ backSubst U b := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (1 - U)⁻¹ *ᵥ ((1 - U) *ᵥ backSubst U b) := by rw [Matrix.mulVec_mulVec]
    _ = (1 - U)⁻¹ *ᵥ b := by rw [one_sub_mulVec_backSubst hU b]

/-- Matrix equivalence between forward and backward path-weight evaluation. -/
theorem forward_eq_backward_pathWeights_matrix [CommRing R] {s : Type*}
    (L : Matrix (Fin n) (Fin n) R) (S : Matrix (Fin n) s R) (t : Fin n → R) :
    Sᵀ *ᵥ ((1 - Lᵀ)⁻¹ *ᵥ t) = t ᵥ* ((1 - L)⁻¹ * S) := by
  have hsub : 1 - Lᵀ = (1 - L)ᵀ := by simp
  rw [hsub, ← Matrix.transpose_nonsing_inv, Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
  ext j
  simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]

/-- Back substitution paired with `S` equals forward evaluation paired with `t`. -/
theorem forward_eq_backward_pathWeights [CommRing R] {s : Type*}
    {L : Matrix (Fin n) (Fin n) R} (hL : Lᵀ.IsStrictlyUpperTriangular)
    (S : Matrix (Fin n) s R) (t : Fin n → R) :
    Sᵀ *ᵥ backSubst Lᵀ t = t ᵥ* ((1 - L)⁻¹ * S) := by
  rw [backSubst_eq_inv_mulVec hL t, forward_eq_backward_pathWeights_matrix]

end ForwardBackSubst

section FiveNodeExample

variable {R : Type*}

/-- Edge-weight matrix `Lᵀ` of the 5-node DAG with weights `a, b, c, d`. -/
def hwEdgeMatrix [Zero R] (a b c d : R) : Matrix (Fin 5) (Fin 5) R :=
  !![0, 0, a, 0, 0; 0, 0, b, 0, 0; 0, 0, 0, c, 0; 0, 0, 0, 0, d; 0, 0, 0, 0, 0]

/-- Definitional unfolding of `hwEdgeMatrix`. -/
theorem hwEdgeMatrix_def [Zero R] (a b c d : R) :
    hwEdgeMatrix a b c d =
      !![0, 0, a, 0, 0; 0, 0, b, 0, 0; 0, 0, 0, c, 0; 0, 0, 0, 0, d; 0, 0, 0, 0, 0] := by rfl

/-- Explicit path-weights matrix `(I - Lᵀ)⁻¹` for the 5-node DAG with weights `a, b, c, d`. -/
def hwPathMatrix [Zero R] [One R] [Mul R] (a b c d : R) : Matrix (Fin 5) (Fin 5) R :=
  !![1, 0, a, a * c, a * c * d; 0, 1, b, b * c, b * c * d;
     0, 0, 1, c, c * d; 0, 0, 0, 1, d; 0, 0, 0, 0, 1]

/-- Definitional unfolding of `hwPathMatrix`. -/
theorem hwPathMatrix_def [Zero R] [One R] [Mul R] (a b c d : R) :
    hwPathMatrix a b c d =
      !![1, 0, a, a * c, a * c * d; 0, 1, b, b * c, b * c * d;
         0, 0, 1, c, c * d; 0, 0, 0, 1, d; 0, 0, 0, 0, 1] := by rfl

/-- Source selection matrix for nodes 1 and 2 (`0, 1 : Fin 5`) of the 5-node DAG. -/
def hwSources [Zero R] [One R] : Matrix (Fin 5) (Fin 2) R :=
  !![1, 0; 0, 1; 0, 0; 0, 0; 0, 0]

/-- Definitional unfolding of `hwSources`. -/
theorem hwSources_def [Zero R] [One R] :
    (hwSources : Matrix (Fin 5) (Fin 2) R) = !![1, 0; 0, 1; 0, 0; 0, 0; 0, 0] := by rfl

/-- Sink selection vector for node 5 (`4 : Fin 5`) of the 5-node DAG. -/
def hwSink [Zero R] [One R] : Fin 5 → R := ![0, 0, 0, 0, 1]

/-- Definitional unfolding of `hwSink`. -/
theorem hwSink_def [Zero R] [One R] : (hwSink : Fin 5 → R) = ![0, 0, 0, 0, 1] := by rfl

/-- The 5-node DAG edge-weight matrix `hwEdgeMatrix a b c d` is strictly upper triangular. -/
theorem isStrictlyUpperTriangular_hwEdgeMatrix [Zero R] (a b c d : R) :
    (hwEdgeMatrix a b c d).IsStrictlyUpperTriangular := by
  rw [Matrix.isStrictlyUpperTriangular_iff]
  intro i j hlt
  fin_cases i <;> fin_cases j <;> simp [hwEdgeMatrix] at hlt ⊢

/-- Explicit inverse `(1 - hwEdgeMatrix a b c d)⁻¹ = hwPathMatrix a b c d`. -/
theorem one_sub_hwEdgeMatrix_inv [CommRing R] (a b c d : R) :
    (1 - hwEdgeMatrix a b c d)⁻¹ = hwPathMatrix a b c d := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hwEdgeMatrix, hwPathMatrix, Matrix.mul_apply, Fin.sum_univ_five] <;> ring

/-- Source-to-sink path weights of the 5-node DAG equal `![a * c * d, b * c * d]`. -/
theorem hw_pathWeights_eq [CommRing R] (a b c d : R) :
    (hwSources (R := R))ᵀ *ᵥ ((1 - hwEdgeMatrix a b c d)⁻¹ *ᵥ hwSink) =
      ![a * c * d, b * c * d] := by
  rw [one_sub_hwEdgeMatrix_inv]
  ext i
  fin_cases i <;>
    simp [hwSources, hwSink, hwPathMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

end FiveNodeExample

/-! ### 2. Row Factorization and Catalan Parenthesizations -/

section RowFactorization

variable {n : ℕ} {R : Type*}

private def rowMatrix [Zero R] (U : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i = k then U i j else 0

/-- Elementary row factor `1 + Matrix.of (fun i j ↦ if i = k then U i j else 0)` for `(1 - U)⁻¹`.
-/
def rowFactor [Zero R] [One R] [Add R] (U : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  1 + Matrix.of fun i j ↦ if i = k then U i j else 0

/-- Definitional unfolding of `rowFactor`. -/
theorem rowFactor_def [Zero R] [One R] [Add R] (U : Matrix (Fin n) (Fin n) R) (k : Fin n) :
    rowFactor U k = 1 + Matrix.of fun i j ↦ if i = k then U i j else 0 := by rfl

/-- Entry formula for `rowFactor`. -/
@[simp]
theorem rowFactor_apply [Zero R] [One R] [Add R] (U : Matrix (Fin n) (Fin n) R) (k i j : Fin n) :
    rowFactor U k i j = (1 : Matrix (Fin n) (Fin n) R) i j + if i = k then U i j else 0 := by rfl

private theorem rowMatrix_mul_rowMatrix_eq_zero [Semiring R] {U : Matrix (Fin n) (Fin n) R}
    (hU : U.IsStrictlyUpperTriangular) {i j : Fin n} (hji : j ≤ i) :
    rowMatrix U i * rowMatrix U j = 0 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hri : r = i
  · by_cases hmj : m = j
    · subst hri hmj
      simp [rowMatrix, Matrix.isStrictlyUpperTriangular_iff_le.mp hU hji]
    · simp [rowMatrix, hmj]
  · simp [rowMatrix, hri]

private theorem one_sub_rowMatrix_mul_rowFactor [Ring R] {U : Matrix (Fin n) (Fin n) R}
    (hU : U.IsStrictlyUpperTriangular) (k : Fin n) :
    (1 - rowMatrix U k) * rowFactor U k = 1 := by
  have hsq : rowMatrix U k * rowMatrix U k = 0 := rowMatrix_mul_rowMatrix_eq_zero hU le_rfl
  change (1 - rowMatrix U k) * (1 + rowMatrix U k) = 1
  rw [sub_mul, one_mul, mul_add, mul_one, hsq, add_zero, add_sub_cancel_right]

private theorem list_prod_one_sub_rowMatrix_of_pairwise [Ring R] {U : Matrix (Fin n) (Fin n) R}
    (hU : U.IsStrictlyUpperTriangular) :
    ∀ l : List (Fin n), l.Pairwise (· > ·) →
      (l.map fun k ↦ 1 - rowMatrix U k).prod = 1 - (l.map (rowMatrix U)).sum
  | [], _ => by simp
  | a :: t, hpair => by
    rw [List.pairwise_cons] at hpair
    rw [List.map_cons, List.prod_cons, list_prod_one_sub_rowMatrix_of_pairwise hU t hpair.2]
    have hmul : rowMatrix U a * (t.map (rowMatrix U)).sum = 0 := by
      have hdist : ∀ s : List (Fin n), (∀ b ∈ s, b < a) →
          rowMatrix U a * (s.map (rowMatrix U)).sum = 0 := by
        intro s hs
        induction s with
        | nil => simp
        | cons b s ih =>
          rw [List.map_cons, List.sum_cons, mul_add,
            rowMatrix_mul_rowMatrix_eq_zero hU (le_of_lt (hs b List.mem_cons_self)),
            zero_add, ih fun c hc ↦ hs c (List.mem_cons_of_mem b hc)]
      exact hdist t hpair.1
    rw [sub_mul, one_mul, mul_sub, mul_one, hmul, sub_zero, List.map_cons, List.sum_cons]
    abel

private theorem list_prod_reverse_mul_list_prod [Ring R] {U : Matrix (Fin n) (Fin n) R}
    (hU : U.IsStrictlyUpperTriangular) (l : List (Fin n)) :
    (l.reverse.map fun k ↦ 1 - rowMatrix U k).prod * (l.map (rowFactor U)).prod = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.prod_cons,
      mul_assoc, ← mul_assoc (1 - rowMatrix U a), one_sub_rowMatrix_mul_rowFactor hU a,
      one_mul, ih]

/-- General row-factorization theorem: for any strictly upper-triangular `U`,
`(1 - U)⁻¹ = ((List.finRange n).map (rowFactor U)).prod`. -/
theorem one_sub_inv_eq_list_prod_rowFactor [CommRing R] {U : Matrix (Fin n) (Fin n) R}
    (hU : U.IsStrictlyUpperTriangular) :
    (1 - U)⁻¹ = ((List.finRange n).map (rowFactor U)).prod := by
  refine Matrix.inv_eq_right_inv ?_
  have hpair : (List.finRange n).reverse.Pairwise (· > ·) := by
    rw [List.pairwise_reverse]
    exact List.pairwise_lt_finRange n
  have hsum : ((List.finRange n).reverse.map (rowMatrix U)).sum = U := by
    rw [List.map_reverse, List.sum_reverse]
    have hfin : ((List.finRange n).map (rowMatrix U)).sum = ∑ k : Fin n, rowMatrix U k :=
      (Fin.sum_univ_def (rowMatrix U)).symm
    rw [hfin]
    ext i j
    simp [Matrix.sum_apply, rowMatrix]
  rw [← list_prod_one_sub_rowMatrix_of_pairwise hU _ hpair |>.trans (congrArg (1 - ·) hsum)]
  exact list_prod_reverse_mul_list_prod hU (List.finRange n)

/-- Transvection factorization of `(1 - hwEdgeMatrix a b c d)⁻¹`. -/
theorem one_sub_hwEdgeMatrix_inv_eq_transvections [CommRing R] (a b c d : R) :
    (1 - hwEdgeMatrix a b c d)⁻¹ =
      Matrix.transvection 0 2 a * Matrix.transvection 1 2 b *
      Matrix.transvection 2 3 c * Matrix.transvection 3 4 d := by
  rw [one_sub_inv_eq_list_prod_rowFactor (isStrictlyUpperTriangular_hwEdgeMatrix a b c d)]
  have h0 : rowFactor (hwEdgeMatrix a b c d) 0 = Matrix.transvection 0 2 a := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hwEdgeMatrix, Matrix.transvection]
  have h1 : rowFactor (hwEdgeMatrix a b c d) 1 = Matrix.transvection 1 2 b := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hwEdgeMatrix, Matrix.transvection]
  have h2 : rowFactor (hwEdgeMatrix a b c d) 2 = Matrix.transvection 2 3 c := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hwEdgeMatrix, Matrix.transvection]
  have h3 : rowFactor (hwEdgeMatrix a b c d) 3 = Matrix.transvection 3 4 d := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hwEdgeMatrix, Matrix.transvection]
  have h4 : rowFactor (hwEdgeMatrix a b c d) 4 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hwEdgeMatrix]
  have hfr : List.finRange 5 = [0, 1, 2, 3, 4] := by decide
  rw [hfr]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h0, h1, h2, h3, h4,
    mul_one, mul_assoc]

end RowFactorization

section CatalanParenthesizations

/-- Evaluate a parenthesized product of `t.numLeaves` elements specified by a binary tree `t`. -/
def evalTreeProd {α : Type*} [Mul α] : (t : BinaryTree Unit) → (Fin t.numLeaves → α) → α
  | .nil, v => v ⟨0, Nat.zero_lt_one⟩
  | .node _ l r, v =>
    evalTreeProd l (fun i ↦ v (Fin.castAdd r.numLeaves i)) *
      evalTreeProd r (fun j ↦ v (Fin.natAdd l.numLeaves j))

/-- Evaluating a leaf tree returns its single factor. -/
@[simp]
theorem evalTreeProd_nil {α : Type*} [Mul α] (v : Fin 1 → α) : evalTreeProd .nil v = v 0 := by rfl

/-- Evaluating a binary node multiplies the evaluations of its left and right subtrees. -/
@[simp]
theorem evalTreeProd_node {α : Type*} [Mul α] (u : Unit) (l r : BinaryTree Unit)
    (v : Fin (l.numLeaves + r.numLeaves) → α) :
    evalTreeProd (.node u l r) v =
      evalTreeProd l (fun i ↦ v (Fin.castAdd r.numLeaves i)) *
        evalTreeProd r (fun j ↦ v (Fin.natAdd l.numLeaves j)) := by rfl

/-- Left-associated comb tree with `m` internal nodes (forward evaluation). -/
def leftComb : ℕ → BinaryTree Unit
  | 0 => .nil
  | m + 1 => .node () (leftComb m) .nil

/-- Right-associated comb tree with `m` internal nodes (backward evaluation). -/
def rightComb : ℕ → BinaryTree Unit
  | 0 => .nil
  | m + 1 => .node () .nil (rightComb m)

/-- Base case of `leftComb`. -/
@[simp] theorem leftComb_zero : leftComb 0 = .nil := by rfl

/-- Recursive step of `leftComb`. -/
@[simp] theorem leftComb_succ (m : ℕ) : leftComb (m + 1) = .node () (leftComb m) .nil := by rfl

/-- Base case of `rightComb`. -/
@[simp] theorem rightComb_zero : rightComb 0 = .nil := by rfl

/-- Recursive step of `rightComb`. -/
@[simp] theorem rightComb_succ (m : ℕ) : rightComb (m + 1) = .node () .nil (rightComb m) := by rfl

/-- `leftComb m` has `m` internal nodes. -/
@[simp]
theorem leftComb_numNodes (m : ℕ) : (leftComb m).numNodes = m := by
  induction m with | zero => rfl | succ m ih => simp [ih]

/-- `rightComb m` has `m` internal nodes. -/
@[simp]
theorem rightComb_numNodes (m : ℕ) : (rightComb m).numNodes = m := by
  induction m with | zero => rfl | succ m ih => simp [ih]

/-- Over any monoid, every binary tree parenthesization evaluates to `(List.ofFn v).prod`. -/
theorem evalTreeProd_eq_list_prod {α : Type*} [Monoid α] (t : BinaryTree Unit)
    (v : Fin t.numLeaves → α) : evalTreeProd t v = (List.ofFn v).prod := by
  induction t using BinaryTree.unitRecOn with
  | base =>
    dsimp only [BinaryTree.numLeaves] at v ⊢
    rw [evalTreeProd_nil]
    simp
  | ind l r ihl ihr =>
    dsimp only [BinaryTree.numLeaves] at v ⊢
    rw [evalTreeProd_node, ihl, ihr, ← List.prod_append]
    congr 1
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hkl
    · simp [Fin.castAdd]
    · congr 1; ext; simp only [Fin.natAdd_mk]; omega

/-- Every tree `t ∈ BinaryTree.treesOfNumNodesEq m` evaluates a length-`(m + 1)` tuple to
`(List.ofFn v).prod`. -/
theorem evalTreeProd_eq_list_prod_of_mem {α : Type*} [Monoid α] {m : ℕ}
    {t : BinaryTree Unit} (ht : t ∈ BinaryTree.treesOfNumNodesEq m) (v : Fin (m + 1) → α) :
    evalTreeProd t
        (v ∘ Fin.cast (t.numLeaves_eq_numNodes_succ.trans
          (congrArg Nat.succ (BinaryTree.mem_treesOfNumNodesEq.mp ht)))) =
      (List.ofFn v).prod := by
  rw [evalTreeProd_eq_list_prod]
  congr 1
  refine List.ext_getElem ?_ fun k hk₁ hk₂ ↦ ?_
  · simp [BinaryTree.numLeaves_eq_numNodes_succ, BinaryTree.mem_treesOfNumNodesEq.mp ht]
  · simp only [List.getElem_ofFn, Function.comp_apply, Fin.cast_mk]

/-- The number of full binary parenthesizations of `m + 1` factors is `catalan m`. -/
theorem card_parenthesizations_eq_catalan (m : ℕ) :
    #(BinaryTree.treesOfNumNodesEq m) = catalan m :=
  BinaryTree.treesOfNumNodesEq_card_eq_catalan m

/-- The 5th Catalan number is `42` (42 binary parenthesizations of a 6-factor product). -/
theorem catalan_five_eq : catalan 5 = 42 := by
  rw [catalan_eq_centralBinom_div]
  decide

end CatalanParenthesizations

/-! ### 3. General Node/Edge Elimination via Schur-Complement Update -/

section NodeElimination

variable {n R : Type*}

/-- Eliminating vertex `v` from edge-weight matrix `U`: deletes row and column `v` and performs
the rank-one update `(i, j) ↦ U i j + U i v * U v j`. -/
def eliminateNode [Add R] [Mul R] (U : Matrix n n R) (v : n) :
    Matrix {i : n // i ≠ v} {i : n // i ≠ v} R :=
  Matrix.of fun i j ↦ U i.1 j.1 + U i.1 v * U v j.1

/-- Definitional unfolding of `eliminateNode`. -/
theorem eliminateNode_def [Add R] [Mul R] (U : Matrix n n R) (v : n) :
    eliminateNode U v = Matrix.of fun i j ↦ U i.1 j.1 + U i.1 v * U v j.1 := by rfl

/-- Entry formula for `eliminateNode`. -/
@[simp]
theorem eliminateNode_apply [Add R] [Mul R] (U : Matrix n n R) (v : n)
    (i j : {x : n // x ≠ v}) : eliminateNode U v i j = U i.1 j.1 + U i.1 v * U v j.1 := by rfl

/-- Node elimination preserves strict upper triangularity. -/
theorem isStrictlyUpperTriangular_eliminateNode [Semiring R] [Preorder n]
    {U : Matrix n n R} (hU : U.IsStrictlyUpperTriangular) (v : n) :
    (eliminateNode U v).IsStrictlyUpperTriangular := by
  rw [Matrix.isStrictlyUpperTriangular_iff] at hU ⊢
  intro i j hlt
  have hij : ¬ (i.1 < j.1) := hlt
  simp only [eliminateNode_apply, hU hij, zero_add]
  by_cases hiv : i.1 < v
  · rw [hU (fun h ↦ hij (lt_trans hiv h)), mul_zero]
  · rw [hU hiv, zero_mul]

/-- General edge/node elimination theorem: assuming `U v v = 0` and
`IsUnit (1 - U)`, the path-weights matrix after eliminating `v` is the principal submatrix of
`(1 - U)⁻¹` with row and column `v` deleted. -/
theorem one_sub_eliminateNode_inv_eq_submatrix_of_isUnit [Fintype n] [DecidableEq n] [CommRing R]
    {U : Matrix n n R} (v : n) (hvv : U v v = 0) (hU : IsUnit (1 - U)) :
    (1 - eliminateNode U v)⁻¹ = (1 - U)⁻¹.submatrix Subtype.val Subtype.val := by
  refine Matrix.inv_eq_right_inv ?_
  have hmul : (1 - U) * (1 - U)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have hrow : ∀ a b : n,
      (1 - U)⁻¹ a b - ∑ k : n, U a k * (1 - U)⁻¹ k b = if a = b then 1 else 0 := by
    intro a b
    have h := congrFun (congrFun hmul a) b
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at h
    exact h
  have hsplit : ∀ f : n → R, ∑ k : n, f k = f v + ∑ k : {x : n // x ≠ v}, f k.1 := by
    intro f
    rw [← Fintype.sum_subtype_add_sum_subtype (· ≠ v) f, add_comm]
    congr 1
    rw [Fintype.sum_eq_single ⟨v, not_not.mpr rfl⟩]
    intro ⟨x, hx⟩ hne
    exact (hne (Subtype.ext (not_not.mp hx))).elim
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.submatrix_apply, eliminateNode_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hvrow : (1 - U)⁻¹ v j.1 =
      ∑ k : {x : n // x ≠ v}, U v k.1 * (1 - U)⁻¹ k.1 j.1 := by
    have h := hrow v j.1
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm j.2), sub_eq_zero] at h
    rw [h, hsplit (fun k ↦ U v k * (1 - U)⁻¹ k j.1), hvv, zero_mul, zero_add]
  have hirow := hrow i.1 j.1
  rw [hsplit (fun k ↦ U i.1 k * (1 - U)⁻¹ k j.1), add_comm] at hirow
  rw [← hvrow]
  simpa [Subtype.ext_iff] using hirow

/-- Node elimination theorem specialized to strictly upper-triangular matrices `U`. -/
theorem one_sub_eliminateNode_inv_eq_submatrix [Fintype n] [DecidableEq n] [CommRing R]
    [Preorder n] {U : Matrix n n R} (hU : U.IsStrictlyUpperTriangular) (v : n) :
    (1 - eliminateNode U v)⁻¹ = (1 - U)⁻¹.submatrix Subtype.val Subtype.val :=
  one_sub_eliminateNode_inv_eq_submatrix_of_isUnit v (hU.diag_eq_zero v)
    (isUnit_one_sub_of_isStrictlyUpperTriangular hU)

/-- Order-preserving reindexing `Fin 4 ≃ {i : Fin 5 // i ≠ 2}` skipping node 3 (`2 : Fin 5`). -/
def elimFin5Equiv : Fin 4 ≃ {i : Fin 5 // i ≠ 2} where
  toFun i := ⟨Fin.succAbove 2 i, Fin.succAbove_ne 2 i⟩
  invFun x :=
    if h : x.1.val < 2 then ⟨x.1.val, by omega⟩
    else ⟨x.1.val - 1, by have : x.1.val < 5 := x.1.isLt; omega⟩
  left_inv i := by fin_cases i <;> decide
  right_inv := by
    rintro ⟨x, hx⟩
    fin_cases x <;> first | exact (hx rfl).elim | (apply Subtype.ext; rfl)

/-- Forward map of `elimFin5Equiv` is `Fin.succAbove 2`. -/
@[simp]
theorem elimFin5Equiv_apply_val (i : Fin 4) : (elimFin5Equiv i).1 = Fin.succAbove 2 i := by rfl

/-- Edge-weight matrix obtained by eliminating node 3 (`2 : Fin 5`) from `hwEdgeMatrix`. -/
def hwElimEdgeMatrix [Zero R] [Mul R] (a b c d : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, a * c, 0; 0, 0, b * c, 0; 0, 0, 0, d; 0, 0, 0, 0]

/-- Definitional unfolding of `hwElimEdgeMatrix`. -/
theorem hwElimEdgeMatrix_def [Zero R] [Mul R] (a b c d : R) :
    hwElimEdgeMatrix a b c d =
      !![0, 0, a * c, 0; 0, 0, b * c, 0; 0, 0, 0, d; 0, 0, 0, 0] := by rfl

/-- Reindexing `eliminateNode (hwEdgeMatrix a b c d) 2` onto `Fin 4` gives the exact `4×4`
eliminated `4×4` edge-weight matrix `hwElimEdgeMatrix a b c d`. -/
theorem eliminateNode_hwEdgeMatrix_reindex [CommRing R] (a b c d : R) :
    Matrix.reindex elimFin5Equiv.symm elimFin5Equiv.symm
      (eliminateNode (hwEdgeMatrix a b c d) 2) = hwElimEdgeMatrix a b c d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hwEdgeMatrix, hwElimEdgeMatrix, elimFin5Equiv, Fin.succAbove]

/-- The path-weights matrix of the eliminated 4-node DAG equals the submatrix of
`(1 - hwEdgeMatrix a b c d)⁻¹` with row and column `2` removed. -/
theorem one_sub_hwElimEdgeMatrix_inv [CommRing R] (a b c d : R) :
    (1 - hwElimEdgeMatrix a b c d)⁻¹ =
      (1 - hwEdgeMatrix a b c d)⁻¹.submatrix (Fin.succAbove 2) (Fin.succAbove 2) := by
  have h1 := one_sub_eliminateNode_inv_eq_submatrix
    (isStrictlyUpperTriangular_hwEdgeMatrix a b c d) 2
  have hre : hwElimEdgeMatrix a b c d =
      (eliminateNode (hwEdgeMatrix a b c d) 2).submatrix elimFin5Equiv elimFin5Equiv := by
    simpa [Matrix.reindex_apply] using (eliminateNode_hwEdgeMatrix_reindex a b c d).symm
  have hdet : IsUnit (1 - eliminateNode (hwEdgeMatrix a b c d) 2).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp <| isUnit_one_sub_of_isStrictlyUpperTriangular <|
      isStrictlyUpperTriangular_eliminateNode (isStrictlyUpperTriangular_hwEdgeMatrix a b c d) 2
  have hinv : (1 - hwElimEdgeMatrix a b c d)⁻¹ =
      (1 - eliminateNode (hwEdgeMatrix a b c d) 2)⁻¹.submatrix elimFin5Equiv elimFin5Equiv := by
    refine Matrix.inv_eq_right_inv ?_
    have hsub : 1 - hwElimEdgeMatrix a b c d =
        (1 - eliminateNode (hwEdgeMatrix a b c d) 2).submatrix elimFin5Equiv elimFin5Equiv := by
      rw [hre, ← Matrix.submatrix_one_equiv elimFin5Equiv]; rfl
    rw [hsub, Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ hdet,
      Matrix.submatrix_one_equiv]
  rw [hinv, h1]
  ext i j
  simp

end NodeElimination

/-! ### 4. General Edge Addition at the Sink Node -/

section SinkEdgeAddition

variable {n R : Type*}

/-- Augmenting edge-weight matrix `U` with a new sink node connected via edge weights `e • t`. -/
def appendSinkEdge [Zero R] [SMul R R] (U : Matrix n n R) (t : n → R) (e : R) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) R :=
  Matrix.fromBlocks U (Matrix.replicateCol Unit (e • t)) 0 0

/-- Definitional unfolding of `appendSinkEdge`. -/
theorem appendSinkEdge_def [Zero R] [SMul R R] (U : Matrix n n R) (t : n → R) (e : R) :
    appendSinkEdge U t e = Matrix.fromBlocks U (Matrix.replicateCol Unit (e • t)) 0 0 := by rfl

/-- Top-left block of `appendSinkEdge`. -/
@[simp] theorem appendSinkEdge_inl_inl [Zero R] [SMul R R] (U : Matrix n n R) (t : n → R) (e : R)
    (i j : n) : appendSinkEdge U t e (Sum.inl i) (Sum.inl j) = U i j := by rfl

/-- Top-right block of `appendSinkEdge`. -/
@[simp] theorem appendSinkEdge_inl_inr [Zero R] [SMul R R] (U : Matrix n n R) (t : n → R) (e : R)
    (i : n) (u : Unit) : appendSinkEdge U t e (Sum.inl i) (Sum.inr u) = e • t i := by rfl

/-- Bottom-left block of `appendSinkEdge`. -/
@[simp] theorem appendSinkEdge_inr_inl [Zero R] [SMul R R] (U : Matrix n n R) (t : n → R) (e : R)
    (u : Unit) (j : n) : appendSinkEdge U t e (Sum.inr u) (Sum.inl j) = 0 := by rfl

/-- Bottom-right block of `appendSinkEdge`. -/
@[simp] theorem appendSinkEdge_inr_inr [Zero R] [SMul R R] (U : Matrix n n R) (t : n → R) (e : R)
    (u v : Unit) : appendSinkEdge U t e (Sum.inr u) (Sum.inr v) = 0 := by rfl

/-- Two-factor block inverse of the sink-augmented matrix `appendSinkEdge U t e`. -/
theorem one_sub_appendSinkEdge_inv_eq_mul [Fintype n] [DecidableEq n] [CommRing R]
    {U : Matrix n n R} (hU : IsUnit (1 - U)) (t : n → R) (e : R) :
    (1 - appendSinkEdge U t e)⁻¹ =
      Matrix.fromBlocks (1 - U)⁻¹ 0 0 1 *
        Matrix.fromBlocks 1 (Matrix.replicateCol Unit (e • t)) 0 1 := by
  refine Matrix.inv_eq_right_inv ?_
  have hdet : IsUnit (1 - U).det := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have hsub : 1 - appendSinkEdge U t e =
      Matrix.fromBlocks (1 - U) (-Matrix.replicateCol Unit (e • t)) 0 1 := by
    ext (i | u) (j | v) <;> simp [Matrix.one_apply]
  rw [hsub, ← Matrix.mul_assoc, Matrix.fromBlocks_multiply,
    Matrix.mul_nonsing_inv _ hdet, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

/-- Folding the added sink edge weight `e` multiplicatively into the sink vector `t`. -/
theorem appendSinkEdge_pathWeights_eq [Fintype n] [DecidableEq n] [CommRing R] {s : Type*}
    {U : Matrix n n R} (hU : IsUnit (1 - U)) (S : Matrix n s R) (t : n → R) (e : R) :
    (Matrix.fromRows S 0)ᵀ *ᵥ
        ((1 - appendSinkEdge U t e)⁻¹ *ᵥ Sum.elim 0 (fun _ ↦ 1)) =
      Sᵀ *ᵥ ((1 - U)⁻¹ *ᵥ (e • t)) := by
  rw [one_sub_appendSinkEdge_inv_eq_mul hU t e, ← Matrix.mulVec_mulVec]
  have hstep1 :
      Matrix.fromBlocks (1 : Matrix n n R) (Matrix.replicateCol Unit (e • t)) 0
          (1 : Matrix Unit Unit R) *ᵥ Sum.elim (0 : n → R) (fun _ : Unit ↦ (1 : R)) =
        Sum.elim (e • t) (fun _ ↦ 1) := by
    ext (i | u) <;> simp [Matrix.mulVec, dotProduct]
  have hstep2 :
      Matrix.fromBlocks (1 - U)⁻¹ 0 0 (1 : Matrix Unit Unit R) *ᵥ
          Sum.elim (e • t) (fun _ : Unit ↦ (1 : R)) =
        Sum.elim ((1 - U)⁻¹ *ᵥ (e • t)) (fun _ ↦ 1) := by
    ext (i | u) <;> simp [Matrix.mulVec, dotProduct]
  rw [hstep1, hstep2]
  ext j
  simp [Matrix.mulVec, dotProduct, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr]

/-- Specialization of sink edge addition to `hwEdgeMatrix a b c d`, yielding
`![a * c * d * e, b * c * d * e]`. -/
theorem hw_appendSinkEdge_pathWeights_eq [CommRing R] (a b c d e : R) :
    (Matrix.fromRows (hwSources (R := R)) 0)ᵀ *ᵥ
        ((1 - appendSinkEdge (hwEdgeMatrix a b c d) hwSink e)⁻¹ *ᵥ
          Sum.elim 0 (fun _ ↦ 1)) =
      ![a * c * d * e, b * c * d * e] := by
  have hU : IsUnit (1 - hwEdgeMatrix a b c d) :=
    isUnit_one_sub_of_isStrictlyUpperTriangular (isStrictlyUpperTriangular_hwEdgeMatrix a b c d)
  rw [appendSinkEdge_pathWeights_eq hU, Matrix.mulVec_smul, Matrix.mulVec_smul, hw_pathWeights_eq]
  ext i
  fin_cases i <;> simp [mul_comm]

end SinkEdgeAddition

end Papers.arxiv_2303_15449
