module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import CslibFrontier.Algorithms.LatticeReduction.NearestPlane
public import Papers.arxiv_2312_01804.LenstraLinAlg
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Round
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clamped List-Based Gram-Schmidt and LLL Core Definitions and Bounds

This module provides the bit-length-clamped list-based definitions of exact rational
Gram-Schmidt orthogonalization (`listGSRowsClamped`), LLL basis reduction (`listLLLClamped`), and
Babai's nearest-plane algorithm (`listNearestPlaneClamped`), together with Euclidean row
embeddings, exact polynomial bit-length bounds for Gram-Schmidt (`listGSRowsClamped_spec`), and
row-operation lemmas consumed by `LenstraLLL`.
-/

namespace Papers.arxiv_2312_01804

open Cslib.Algorithms.LatticeReduction InnerProductSpace

public section

/-- Check that every integer in a vector has bit-length at most `maxBits`. -/
@[expose]
def vecIntSizeOk (maxBits : ℕ) (v : List ℤ) : Bool :=
  v.all (intSizeOk maxBits)

/-- Nearest integer to a rational number `q`, defined as `⌊q + 1 / 2⌋` (equals `round q`). -/
@[expose]
def ratRound (q : ℚ) : ℤ :=
  ⌊q + (1 / 2 : ℚ)⌋

/-- Exact rational dot product of the first `p` entries of two lists. -/
@[expose]
def ratDot (p : ℕ) (u v : List ℚ) : ℚ :=
  (List.range p).foldl (fun acc j => acc + u.getD j 0 * v.getD j 0) 0

/-- Exact rational Gram-Schmidt projection coefficient `⟨g, v⟩ / ⟨g, g⟩`. -/
@[expose]
def listProjCoeff (p : ℕ) (g v : List ℚ) : ℚ :=
  ratDot p g v / ratDot p g g

/-- One Gram-Schmidt orthogonalization step computing row `t` of `G` from rows `0, ..., t - 1`. -/
@[expose]
def listGSRowsStep (p : ℕ) (bq : List (List ℚ)) (G : List (List ℚ)) (t : ℕ) : List (List ℚ) :=
  let bt := bq.getD t []
  let coeffs := (List.range t).map fun j => listProjCoeff p (G.getD j []) bt
  let newRow := (List.range p).map fun k =>
    bt.getD k 0 - (List.range t).foldl (fun acc j =>
      acc + coeffs.getD j 0 * (G.getD j []).getD k 0) 0
  (List.range p).map fun i => if i == t then newRow else G.getD i []

/-- Bit-length-clamped Gram-Schmidt step. -/
@[expose]
def listGSRowsStepClamped (maxBits p : ℕ) (bq : List (List ℚ)) (G : List (List ℚ)) (t : ℕ) :
    List (List ℚ) :=
  if matRatSizeOk maxBits G then
    let G' := listGSRowsStep p bq G t
    if matRatSizeOk maxBits G' then G' else G
  else G

/-- Clamped exact rational Gram-Schmidt rows of a `p × p` integer matrix `B`. -/
@[expose]
def listGSRowsClamped (maxBits p : ℕ) (B : List (List ℤ)) : List (List ℚ) :=
  let bq := (List.range p).map fun i =>
    (List.range p).map fun j => ((B.getD i []).getD j 0 : ℚ)
  (List.range p).foldl (listGSRowsStepClamped maxBits p bq) bq

/-- Replace row `i` of `B` by `B[i] - r * B[j]`. -/
@[expose]
def listSubRow (p : ℕ) (B : List (List ℤ)) (i j : ℕ) (r : ℤ) : List (List ℤ) :=
  let rowI := B.getD i []
  let rowJ := B.getD j []
  let newRow := (List.range p).map fun l => rowI.getD l 0 - r * rowJ.getD l 0
  (List.range p).map fun idx => if idx == i then newRow else B.getD idx []

/-- Swap rows `i` and `j` of a `p`-row integer matrix `B`. -/
@[expose]
def listSwapRows (p : ℕ) (B : List (List ℤ)) (i j : ℕ) : List (List ℤ) :=
  (List.range p).map fun idx =>
    if idx == i then B.getD j []
    else if idx == j then B.getD i []
    else B.getD idx []

/-- One LLL size-reduction step on row `i` against row `j` using Gram-Schmidt rows `G`. -/
@[expose]
def listReduceStep (p : ℕ) (G : List (List ℚ)) (B : List (List ℤ)) (i j : ℕ) : List (List ℤ) :=
  let biQ := (List.range p).map fun l => ((B.getD i []).getD l 0 : ℚ)
  let r := ratRound (listProjCoeff p (G.getD j []) biQ)
  listSubRow p B i j r

/-- Clamped single step inside `listReduceRowClamped` reducing row `i` against `t - 1 - s`. -/
@[expose]
def listReduceRowStepClamped (maxBits p : ℕ) (G : List (List ℚ)) (i t : ℕ)
    (B : List (List ℤ)) (s : ℕ) : List (List ℤ) :=
  if matIntSizeOk maxBits B then
    let B' := listReduceStep p G B i (t - 1 - s)
    if matIntSizeOk maxBits B' then B' else B
  else B

/-- Clamped size reduction of row `i` against rows `t - 1, ..., 0`. -/
@[expose]
def listReduceRowClamped (maxBits p : ℕ) (G : List (List ℚ)) (i t : ℕ)
    (B : List (List ℤ)) : List (List ℤ) :=
  (List.range t).foldl (listReduceRowStepClamped maxBits p G i t) B

/-- Boolean Lovász exchange test `(3/4) ‖b*ᵢ‖² ≤ ‖b*ⱼ‖² + μⱼᵢ² ‖b*ᵢ‖²`. -/
@[expose]
def listExchangeCond (p : ℕ) (G : List (List ℚ)) (B : List (List ℤ)) (i j : ℕ) : Bool :=
  let gi := ratDot p (G.getD i []) (G.getD i [])
  let gj := ratDot p (G.getD j []) (G.getD j [])
  let bjQ := (List.range p).map fun l => ((B.getD j []).getD l 0 : ℚ)
  let mu := listProjCoeff p (G.getD i []) bjQ
  decide ((3 / 4 : ℚ) * gi ≤ gj + mu * mu * gi)

/-- One clamped round of the LLL loop on state `(B, k)`. -/
@[expose]
def listLLLStepClamped (maxBits p : ℕ) (st : List (List ℤ) × ℕ) (_ : ℕ) :
    List (List ℤ) × ℕ :=
  let (B, k) := st
  if k < p then
    if k == 0 then (B, 1)
    else if !matIntSizeOk maxBits B then (B, k)
    else
      let G := listGSRowsClamped maxBits p B
      let B₁ := listReduceStep p G B k (k - 1)
      if !matIntSizeOk maxBits B₁ then (B, k)
      else if listExchangeCond p G B₁ (k - 1) k then
        let B' := listReduceRowClamped maxBits p G k (k - 1) B₁
        if matIntSizeOk maxBits B' then (B', k + 1) else (B, k)
      else
        let B' := listSwapRows p B₁ (k - 1) k
        if matIntSizeOk maxBits B' then (B', k - 1) else (B, k)
  else (B, k)

/-- Clamped list-based LLL algorithm running `fuel` rounds on a `p × p` integer matrix `B`. -/
@[expose]
def listLLLClamped (maxBits p fuel : ℕ) (B : List (List ℤ)) : List (List ℤ) :=
  let B0 := (List.range p).map fun i => (List.range p).map fun j => (B.getD i []).getD j 0
  ((List.range fuel).foldl (listLLLStepClamped maxBits p) (B0, 0)).1

/-- One clamped step of Babai's nearest-plane loop reducing residual `r` against row `p - 1 - s`. -/
@[expose]
def listNearestPlaneStepClamped (maxBits p : ℕ) (G : List (List ℚ)) (B : List (List ℤ))
    (r : List ℤ) (s : ℕ) : List ℤ :=
  if vecIntSizeOk maxBits r then
    let k := p - 1 - s
    let rQ := (List.range p).map fun l => (r.getD l 0 : ℚ)
    let c := ratRound (listProjCoeff p (G.getD k []) rQ)
    let bk := B.getD k []
    let r' := (List.range p).map fun l => r.getD l 0 - c * bk.getD l 0
    if vecIntSizeOk maxBits r' then r' else r
  else r

/-- Clamped list-based Babai nearest-plane algorithm on basis rows `B` and integer target `t`. -/
@[expose]
def listNearestPlaneClamped (maxBits p : ℕ) (B : List (List ℤ)) (t : List ℤ) : List ℤ :=
  let G := listGSRowsClamped maxBits p B
  let r0 := (List.range p).map fun l => t.getD l 0
  let r := (List.range p).foldl (listNearestPlaneStepClamped maxBits p G B) r0
  (List.range p).map fun l => t.getD l 0 - r.getD l 0

/-- Sum of squared Euclidean norms of the first `p` rows of an integer list matrix `B`. -/
@[expose]
def listSqNormSum (p : ℕ) (B : List (List ℤ)) : ℕ :=
  ((List.range p).foldl (fun acc i =>
    acc + (List.range p).foldl (fun s j =>
      let z := (B.getD i []).getD j 0
      s + z * z) 0) (0 : ℤ)).toNat

/-- Explicit bit-size swap budget for `3/4`-LLL on a `p × p` basis with squared-norm sum `S`. -/
@[expose]
def lllSwapBudget (p S : ℕ) : ℕ :=
  3 * (S.size + 1) * (p * (p - 1) / 2)

/-- Uniform scalar bound governing all intermediate numbers during `listLLLClamped` on a `p × p`
integer basis with initial squared-norm sum `S₀ = max 1 (listSqNormSum p B)`. -/
@[expose]
def lllMaxScalar (p S₀ : ℕ) : ℕ :=
  let Q₀ := S₀ ^ (p * p)
  let M_top := p * Q₀ + S₀
  let R_max := (3 * (p + 1) * Q₀ ^ 2) ^ p * M_top
  Q₀ * R_max ^ 2

theorem ratRound_eq (q : ℚ) : ratRound q = ⌊q + (1 / 2 : ℚ)⌋ := rfl

theorem listGSRowsStep_eq (p : ℕ) (bq G : List (List ℚ)) (t : ℕ) :
    listGSRowsStep p bq G t =
      (let bt := bq.getD t []
      let coeffs := (List.range t).map fun j => listProjCoeff p (G.getD j []) bt
      let newRow := (List.range p).map fun k =>
        bt.getD k 0 - (List.range t).foldl (fun acc j =>
          acc + coeffs.getD j 0 * (G.getD j []).getD k 0) 0
      (List.range p).map fun i => if i == t then newRow else G.getD i []) := rfl

theorem listGSRowsStepClamped_eq (maxBits p : ℕ) (bq G : List (List ℚ)) (t : ℕ) :
    listGSRowsStepClamped maxBits p bq G t =
      (if matRatSizeOk maxBits G then
        let G' := listGSRowsStep p bq G t
        if matRatSizeOk maxBits G' then G' else G
      else G) := rfl

theorem listSubRow_eq (p : ℕ) (B : List (List ℤ)) (i j : ℕ) (r : ℤ) :
    listSubRow p B i j r =
      (let rowI := B.getD i []
      let rowJ := B.getD j []
      let newRow := (List.range p).map fun l => rowI.getD l 0 - r * rowJ.getD l 0
      (List.range p).map fun idx => if idx == i then newRow else B.getD idx []) := rfl

theorem listSwapRows_eq (p : ℕ) (B : List (List ℤ)) (i j : ℕ) :
    listSwapRows p B i j =
      ((List.range p).map fun idx =>
        if idx == i then B.getD j []
        else if idx == j then B.getD i []
        else B.getD idx []) := rfl

theorem listReduceStep_eq (p : ℕ) (G : List (List ℚ)) (B : List (List ℤ)) (i j : ℕ) :
    listReduceStep p G B i j =
      (let biQ := (List.range p).map fun l => ((B.getD i []).getD l 0 : ℚ)
      let r := ratRound (listProjCoeff p (G.getD j []) biQ)
      listSubRow p B i j r) := rfl

theorem listReduceRowStepClamped_eq (maxBits p : ℕ) (G : List (List ℚ)) (i t : ℕ)
    (B : List (List ℤ)) (s : ℕ) :
    listReduceRowStepClamped maxBits p G i t B s =
      (if matIntSizeOk maxBits B then
        let B' := listReduceStep p G B i (t - 1 - s)
        if matIntSizeOk maxBits B' then B' else B
      else B) := rfl

theorem listReduceRowClamped_eq (maxBits p : ℕ) (G : List (List ℚ)) (i t : ℕ)
    (B : List (List ℤ)) :
    listReduceRowClamped maxBits p G i t B =
      (List.range t).foldl (listReduceRowStepClamped maxBits p G i t) B := rfl

theorem listLLLStepClamped_eq (maxBits p : ℕ) (st : List (List ℤ) × ℕ) (idx : ℕ) :
    listLLLStepClamped maxBits p st idx =
      (let (B, k) := st
      if k < p then
        if k == 0 then (B, 1)
        else if !matIntSizeOk maxBits B then (B, k)
        else
          let G := listGSRowsClamped maxBits p B
          let B₁ := listReduceStep p G B k (k - 1)
          if !matIntSizeOk maxBits B₁ then (B, k)
          else if listExchangeCond p G B₁ (k - 1) k then
            let B' := listReduceRowClamped maxBits p G k (k - 1) B₁
            if matIntSizeOk maxBits B' then (B', k + 1) else (B, k)
          else
            let B' := listSwapRows p B₁ (k - 1) k
            if matIntSizeOk maxBits B' then (B', k - 1) else (B, k)
      else (B, k)) := rfl

theorem listNearestPlaneStepClamped_eq (maxBits p : ℕ) (G : List (List ℚ)) (B : List (List ℤ))
    (r : List ℤ) (s : ℕ) :
    listNearestPlaneStepClamped maxBits p G B r s =
      (if vecIntSizeOk maxBits r then
        let k := p - 1 - s
        let rQ := (List.range p).map fun l => (r.getD l 0 : ℚ)
        let c := ratRound (listProjCoeff p (G.getD k []) rQ)
        let bk := B.getD k []
        let r' := (List.range p).map fun l => r.getD l 0 - c * bk.getD l 0
        if vecIntSizeOk maxBits r' then r' else r
      else r) := rfl

theorem listNearestPlaneClamped_eq (maxBits p : ℕ) (B : List (List ℤ)) (t : List ℤ) :
    listNearestPlaneClamped maxBits p B t =
      (let G := listGSRowsClamped maxBits p B
      let r0 := (List.range p).map fun l => t.getD l 0
      let r := (List.range p).foldl (listNearestPlaneStepClamped maxBits p G B) r0
      (List.range p).map fun l => t.getD l 0 - r.getD l 0) := rfl

theorem lllSwapBudget_eq (p S : ℕ) :
    lllSwapBudget p S = 3 * (S.size + 1) * (p * (p - 1) / 2) := rfl

theorem lllMaxScalar_eq (p S₀ : ℕ) :
    lllMaxScalar p S₀ =
      (let Q₀ := S₀ ^ (p * p)
      let M_top := p * Q₀ + S₀
      let R_max := (3 * (p + 1) * Q₀ ^ 2) ^ p * M_top
      Q₀ * R_max ^ 2) := rfl

/-! ### Euclidean Embeddings and Transparent Prefix-Reduced Predicate -/

/-- Embed an integer list of length `p` into `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def listIntToEuc (p : ℕ) (v : List ℤ) : EuclideanSpace ℝ (Fin p) :=
  ratToEuclidean fun j : Fin p => (v.getD j.val 0 : ℚ)

/-- The `p` rows of an integer list matrix `B` as vectors in `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def listRealRows (p : ℕ) (B : List (List ℤ)) :
    Fin p → EuclideanSpace ℝ (Fin p) :=
  fun i => listIntToEuc p (B.getD i.val [])

/-- Predicate that a list matrix has exact `p × p` rectangular shape. -/
@[expose]
def IsRectMat {α : Type} (p : ℕ) (M : List (List α)) : Prop :=
  M.length = p ∧ ∀ row ∈ M, row.length = p

/-- Transparent prefix-reduced invariant for the first `k` vectors of a basis `b`. -/
@[expose]
def PrefixReducedAt {p : ℕ} (δ : ℝ) (b : Fin p → EuclideanSpace ℝ (Fin p)) (k : ℕ) : Prop :=
  (∀ i j : Fin p, (i : ℕ) < k → j < i → |gramSchmidtCoeff ℝ b i j| ≤ 1 / 2) ∧
  (∀ i j : Fin p, (j : ℕ) < k → (j : ℕ) = (i : ℕ) + 1 → ExchangeCondAt δ b i j)

/-- Trivial prefix-reducedness at `k = 0`. -/
theorem prefixReducedAt_zero {p : ℕ} (δ : ℝ) (b : Fin p → EuclideanSpace ℝ (Fin p)) :
    PrefixReducedAt δ b 0 :=
  ⟨fun _ _ hi _ => absurd hi (Nat.not_lt_zero _),
   fun _ _ hj _ => absurd hj (Nat.not_lt_zero _)⟩

/-- Trivial prefix-reducedness at `k = 1`. -/
theorem prefixReducedAt_one {p : ℕ} (δ : ℝ) (b : Fin p → EuclideanSpace ℝ (Fin p)) :
    PrefixReducedAt δ b 1 :=
  ⟨fun i j hi hji => absurd hji (by rw [Fin.lt_def]; omega), fun _ _ hj hij => by omega⟩

/-- Full prefix-reducedness (`p ≤ k`) yields `IsReduced`. -/
theorem PrefixReducedAt.isReduced {p : ℕ} {δ : ℝ} {b : Fin p → EuclideanSpace ℝ (Fin p)} {k : ℕ}
    (hb : PrefixReducedAt δ b k) (hk : p ≤ k) : IsReduced δ b :=
  ⟨fun i j hji => hb.1 i j (lt_of_lt_of_le i.isLt hk) hji,
   fun i j hij => hb.2 i j (lt_of_lt_of_le j.isLt hk) hij⟩

/-- Monotonicity of `PrefixReducedAt` in `k`. -/
theorem PrefixReducedAt.mono {p : ℕ} {δ : ℝ} {b : Fin p → EuclideanSpace ℝ (Fin p)} {k k' : ℕ}
    (hb : PrefixReducedAt δ b k) (h : k' ≤ k) : PrefixReducedAt δ b k' :=
  ⟨fun i j hi hji => hb.1 i j (by omega) hji, fun i j hj hij => hb.2 i j (by omega) hij⟩

/-- Congruence of `PrefixReducedAt` when two bases agree on indices `< k`. -/
theorem PrefixReducedAt.congr {p : ℕ} {δ : ℝ} {b c : Fin p → EuclideanSpace ℝ (Fin p)} {k : ℕ}
    (hb : PrefixReducedAt δ b k) (h : ∀ i : Fin p, (i : ℕ) < k → c i = b i) :
    PrefixReducedAt δ c k := by
  have hgs : ∀ i : Fin p, (i : ℕ) < k → gramSchmidt ℝ c i = gramSchmidt ℝ b i := fun i hi =>
    gramSchmidt_congr_Iic fun j hj => h j (lt_of_le_of_lt hj hi)
  have hmu : ∀ i j : Fin p, (i : ℕ) < k → j ≤ i →
      gramSchmidtCoeff ℝ c i j = gramSchmidtCoeff ℝ b i j := fun i j hi hji => by
    rw [gramSchmidtCoeff, gramSchmidtCoeff, hgs j (lt_of_le_of_lt hji hi), h i hi]
  refine ⟨fun i j hi hji => hmu i j hi hji.le ▸ hb.1 i j hi hji, fun i j hj hij => ?_⟩
  have hi : (i : ℕ) < k := by omega
  have hle : i ≤ j := Fin.le_def.2 (by omega)
  simpa only [ExchangeCondAt, hgs i hi, hgs j hj, hmu j i hj hle] using hb.2 i j hj hij

/-- Extending `PrefixReducedAt` from `k` to `k + 1`. -/
theorem PrefixReducedAt.succ {p : ℕ} {δ : ℝ} {b : Fin p → EuclideanSpace ℝ (Fin p)} {k : ℕ}
    (hb : PrefixReducedAt δ b k) (hk : k < p)
    (hsize : ∀ l : Fin p, (l : ℕ) < k → |gramSchmidtCoeff ℝ b ⟨k, hk⟩ l| ≤ 1 / 2)
    (hex : 0 < k → ExchangeCondAt δ b ⟨k - 1, by omega⟩ ⟨k, hk⟩) :
    PrefixReducedAt δ b (k + 1) := by
  refine ⟨fun i j hi hji => ?_, fun i j hj hij => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · exact hb.1 i j hi hji
    · obtain rfl : i = ⟨k, hk⟩ := Fin.ext hi
      exact hsize j hji
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
    · exact hb.2 i j hj hij
    · obtain rfl : j = ⟨k, hk⟩ := Fin.ext hj
      have hi : i = ⟨k - 1, by omega⟩ := Fin.ext (by simp at hij ⊢; omega)
      rw [hi]
      exact hex (by omega)

/-- Coordinate evaluation of `listIntToEuc`. -/
theorem listIntToEuc_apply (p : ℕ) (v : List ℤ) (j : Fin p) :
    listIntToEuc p v j = (v.getD j.val 0 : ℝ) := by
  simp [listIntToEuc]

/-- Coordinate evaluation of `listRealRows`. -/
theorem listRealRows_apply (p : ℕ) (B : List (List ℤ)) (i j : Fin p) :
    listRealRows p B i j = ((B.getD i.val []).getD j.val 0 : ℝ) := by
  simp [listRealRows, listIntToEuc]

/-- Real inner product of two embedded integer list vectors equals their integer dot product. -/
theorem inner_listIntToEuc {p : ℕ} (u v : List ℤ) :
    inner ℝ (listIntToEuc p u) (listIntToEuc p v) =
      ((dotProduct (intVecOfList p u) (intVecOfList p v) : ℤ) : ℝ) := by
  rw [listIntToEuc, listIntToEuc, inner_ratToEuclidean, dotProduct, dotProduct]
  simp [intVecOfList_apply]

/-- Squared Euclidean norm of an embedded integer list vector equals its self dot product. -/
theorem norm_sq_listIntToEuc {p : ℕ} (v : List ℤ) :
    ‖listIntToEuc p v‖ ^ 2 = ((dotProduct (intVecOfList p v) (intVecOfList p v) : ℤ) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_listIntToEuc]

/-- Every integer list matrix has an integral Gram matrix. -/
theorem hasIntegralGram_listRealRows (p : ℕ) (B : List (List ℤ)) :
    HasIntegralGram (listRealRows p B) :=
  fun _ _ => ⟨_, inner_listIntToEuc _ _⟩

/-- `listSqNormSum` casts to the sum of squared Euclidean norms of the rows. -/
theorem listSqNormSum_eq {p : ℕ} (B : List (List ℤ)) :
    (listSqNormSum p B : ℝ) = ∑ i : Fin p, ‖listRealRows p B i‖ ^ 2 := by
  have hinner : ∀ (row : List ℤ) (k : ℕ) (hk : k ≤ p),
      (List.range k).foldl (fun (s : ℤ) j => s + row.getD j 0 * row.getD j 0) 0 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p => j.val < k),
        row.getD j.val 0 * row.getD j.val 0 := by
    intro row k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hflt : Finset.univ.filter (fun j : Fin p => j.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin p => j.val < k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hflt, Finset.sum_insert (by simp), add_comm]
  have houter : ∀ k ≤ p,
      (List.range k).foldl (fun (acc : ℤ) i =>
        acc + (List.range p).foldl (fun (s : ℤ) j =>
          let z := (B.getD i []).getD j 0; s + z * z) 0) 0 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin p => i.val < k),
        dotProduct (intVecOfList p (B.getD i.val [])) (intVecOfList p (B.getD i.val [])) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hflt : Finset.univ.filter (fun i : Fin p => i.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin p => i.val < k) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hflt, Finset.sum_insert (by simp), add_comm]
      congr 1
      have h1 := hinner (B.getD k []) p le_rfl
      have huniv : Finset.univ.filter (fun j : Fin p => j.val < p) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact j.isLt
      rw [huniv] at h1
      exact h1
  have htot := houter p le_rfl
  have huniv : Finset.univ.filter (fun i : Fin p => i.val < p) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.isLt
  rw [huniv] at htot
  have hnn : 0 ≤ ∑ i : Fin p,
      dotProduct (intVecOfList p (B.getD i.val [])) (intVecOfList p (B.getD i.val [])) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  dsimp only [listSqNormSum]
  rw [htot, ← Int.cast_natCast, Int.toNat_of_nonneg hnn, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => (norm_sq_listIntToEuc _).symm

/-- Every row's squared norm is at most `listSqNormSum p B`. -/
theorem norm_sq_listRealRows_le (p : ℕ) (B : List (List ℤ)) (i : Fin p) :
    ‖listRealRows p B i‖ ^ 2 ≤ (listSqNormSum p B : ℝ) := by
  rw [listSqNormSum_eq]
  exact Finset.single_le_sum (f := fun j => ‖listRealRows p B j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- `ratDot` computes the rational dot product over `Fin p`. -/
theorem ratDot_eq_dotProduct {p : ℕ} (u v : List ℚ) :
    ratDot p u v = dotProduct (fun j : Fin p => u.getD j.val 0)
      (fun j : Fin p => v.getD j.val 0) := by
  have hgo : ∀ k ≤ p,
      (List.range k).foldl (fun acc j => acc + u.getD j 0 * v.getD j 0) 0 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p => j.val < k), u.getD j.val 0 * v.getD j.val 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hflt : Finset.univ.filter (fun j : Fin p => j.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter fun j : Fin p => j.val < k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hflt, Finset.sum_insert (by simp), add_comm]
  have h := hgo p le_rfl
  have huniv : Finset.univ.filter (fun j : Fin p => j.val < p) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact j.isLt
  rw [huniv] at h
  exact h

/-- Real cast of `listProjCoeff` equals the real Euclidean Gram-Schmidt projection ratio. -/
theorem cast_listProjCoeff {p : ℕ} (g v : List ℚ) :
    (listProjCoeff p g v : ℝ) =
      inner ℝ (ratToEuclidean fun k : Fin p => g.getD k.val 0)
        (ratToEuclidean fun k : Fin p => v.getD k.val 0) /
      ‖ratToEuclidean fun k : Fin p => g.getD k.val 0‖ ^ 2 := by
  rw [listProjCoeff, Rat.cast_div, ratDot_eq_dotProduct, ratDot_eq_dotProduct,
    inner_ratToEuclidean, norm_sq_ratToEuclidean]

/-! ### Exact Polynomial Bit-Length Bounds for Gram-Schmidt and LLL -/

private lemma gramPrefixDet_le_potential {p : ℕ} {b : Fin p → EuclideanSpace ℝ (Fin p)}
    (hli : LinearIndependent ℝ b) (hint : HasIntegralGram b) {k : ℕ} (hk : k < p) :
    gramPrefixDet b k ≤ potential b := by
  have hmem : k ∈ Finset.range p := Finset.mem_range.mpr hk
  rw [potential, ← Finset.mul_prod_erase _ _ hmem]
  have hone : 1 ≤ ∏ m ∈ (Finset.range p).erase k, gramPrefixDet b m :=
    Finset.one_le_prod₀ fun m hm =>
      one_le_gramPrefixDet hli hint (le_of_lt (Finset.mem_range.mp (Finset.mem_of_mem_erase hm)))
  exact le_mul_of_one_le_right (le_of_lt (gramPrefixDet_pos hli k)) hone

/-- Two-sided Gram-Schmidt squared-norm bounds `1 / Q₀ ≤ ‖b*ⱼ‖² ≤ Q₀` from integral Gram matrix
and `potential b, gramPrefixDet b p ≤ Q₀`. -/
theorem norm_sq_gramSchmidt_bounds {p Q₀ : ℕ} {b : Fin p → EuclideanSpace ℝ (Fin p)}
    (hli : LinearIndependent ℝ b) (hint : HasIntegralGram b)
    (hpot : potential b ≤ (Q₀ : ℝ)) (hdp : gramPrefixDet b p ≤ (Q₀ : ℝ))
    (hQ₀ : 1 ≤ Q₀) (j : Fin p) :
    (1 : ℝ) / (Q₀ : ℝ) ≤ ‖gramSchmidt ℝ b j‖ ^ 2 ∧ ‖gramSchmidt ℝ b j‖ ^ 2 ≤ (Q₀ : ℝ) := by
  have hdj_ge : (1 : ℝ) ≤ gramPrefixDet b j := one_le_gramPrefixDet hli hint (le_of_lt j.isLt)
  have hdj_le : gramPrefixDet b j ≤ (Q₀ : ℝ) :=
    le_trans (gramPrefixDet_le_potential hli hint j.isLt) hpot
  have hdj1_ge : (1 : ℝ) ≤ gramPrefixDet b (j + 1) := one_le_gramPrefixDet hli hint j.isLt
  have hdj1_le : gramPrefixDet b (j + 1) ≤ (Q₀ : ℝ) := by
    by_cases hlt : (j : ℕ) + 1 < p
    · exact le_trans (gramPrefixDet_le_potential hli hint hlt) hpot
    · have heq : (j : ℕ) + 1 = p := by omega
      rw [heq]; exact hdp
  have hsucc := gramPrefixDet_succ b j
  have hQ0_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (by omega : 0 < Q₀)
  constructor
  · rw [div_le_iff₀ hQ0_pos]
    calc (1 : ℝ) ≤ gramPrefixDet b (j + 1) := hdj1_ge
      _ = gramPrefixDet b j * ‖gramSchmidt ℝ b j‖ ^ 2 := hsucc
      _ ≤ (Q₀ : ℝ) * ‖gramSchmidt ℝ b j‖ ^ 2 := mul_le_mul_of_nonneg_right hdj_le (sq_nonneg _)
      _ = ‖gramSchmidt ℝ b j‖ ^ 2 * (Q₀ : ℝ) := mul_comm _ _
  · calc ‖gramSchmidt ℝ b j‖ ^ 2
        ≤ gramPrefixDet b j * ‖gramSchmidt ℝ b j‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hdj_ge
      _ = gramPrefixDet b (j + 1) := hsucc.symm
      _ ≤ (Q₀ : ℝ) := hdj1_le

private lemma gramSchmidt_coord_bound {p Q₀ M_cur : ℕ} {B : List (List ℤ)}
    (hli : LinearIndependent ℝ (listRealRows p B))
    (hpot : potential (listRealRows p B) ≤ (Q₀ : ℝ))
    (hM : ∀ i : Fin p, ‖listRealRows p B i‖ ^ 2 ≤ (M_cur : ℝ))
    (hQ₀ : 1 ≤ Q₀) (hM1 : 1 ≤ M_cur) (i : Fin p) (gRow : List ℚ)
    (hg : ratToEuclidean (fun j : Fin p => gRow.getD j.val 0) =
      gramSchmidt ℝ (listRealRows p B) i) (j : Fin p) :
    (gRow.getD j.val 0).num.natAbs ≤ Q₀ * M_cur ∧ (gRow.getD j.val 0).den ≤ Q₀ := by
  let t : ℕ := i.val
  have ht_le : t ≤ p := le_of_lt i.isLt
  let rZ : Fin p → Fin p → ℤ := fun a => intVecOfList p (B.getD a.val [])
  let G_Z : Matrix (Fin t) (Fin t) ℤ := Matrix.of fun a b =>
    dotProduct (rZ (Fin.castLE ht_le a)) (rZ (Fin.castLE ht_le b))
  let v_Z : Fin t → ℤ := fun a => dotProduct (rZ (Fin.castLE ht_le a)) (rZ i)
  let d : ℤ := G_Z.det
  have hint := hasIntegralGram_listRealRows p B
  have hd_eq : (d : ℝ) = gramPrefixDet (listRealRows p B) t := by
    rw [gramPrefixDet_eq_det (listRealRows p B) ht_le]
    dsimp only [d]
    rw [Int.cast_det]
    congr 1; ext a b
    simp only [Matrix.map_apply, G_Z, Matrix.of_apply, Matrix.gram_apply, Function.comp_apply,
      listRealRows, inner_listIntToEuc, rZ]
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := hd_eq ▸ one_le_gramPrefixDet hli hint ht_le
  have hd_le_Q0 : (d : ℝ) ≤ (Q₀ : ℝ) :=
    hd_eq ▸ le_trans (gramPrefixDet_le_potential hli hint i.isLt) hpot
  have hd_ne : d ≠ 0 := by intro h0; rw [h0, Int.cast_zero] at hd_ge1; linarith
  have hd_abs : d.natAbs ≤ Q₀ := by
    have hd_pos : 0 ≤ d := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (d : ℝ))
    have h1 : ((d.natAbs : ℕ) : ℝ) = (d : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hd_pos]
    exact_mod_cast (h1.symm ▸ hd_le_Q0)
  let c_Z : Fin t → ℤ := G_Z.adjugate.mulVec v_Z
  let w_Z : Fin p → ℤ := fun k => d * rZ i k - ∑ a : Fin t, c_Z a * rZ (Fin.castLE ht_le a) k
  let wEuc : EuclideanSpace ℝ (Fin p) := ratToEuclidean fun k => (w_Z k : ℚ)
  have hw_vec : wEuc = (d : ℝ) • listRealRows p B i -
      ∑ a : Fin t, (c_Z a : ℝ) • listRealRows p B (Fin.castLE ht_le a) := by
    ext k
    have hsum_app : (∑ a : Fin t, (c_Z a : ℝ) • listRealRows p B (Fin.castLE ht_le a)) k =
        ∑ a : Fin t, (c_Z a : ℝ) * listRealRows p B (Fin.castLE ht_le a) k := by
      have hgo : ∀ (s : Finset (Fin t)),
          (∑ a ∈ s, (c_Z a : ℝ) • listRealRows p B (Fin.castLE ht_le a)) k =
          ∑ a ∈ s, (c_Z a : ℝ) * listRealRows p B (Fin.castLE ht_le a) k := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, ih]
      exact hgo Finset.univ
    simp only [wEuc, ratToEuclidean_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      hsum_app, listRealRows_apply, w_Z, rZ, intVecOfList_apply]
    push_cast; rfl
  have hw_orth : ∀ a : Fin t, inner ℝ (listRealRows p B (Fin.castLE ht_le a)) wEuc = 0 := by
    intro a
    rw [hw_vec, inner_sub_right, inner_smul_right, inner_sum]
    simp_rw [inner_smul_right]
    have hmul : (G_Z.mulVec c_Z) a = d * v_Z a := by
      dsimp only [c_Z]
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    have hsum_eq : ∑ b : Fin t, (c_Z b : ℝ) *
        inner ℝ (listRealRows p B (Fin.castLE ht_le a)) (listRealRows p B (Fin.castLE ht_le b)) =
        ((G_Z.mulVec c_Z) a : ℝ) := by
      rw [Matrix.mulVec, dotProduct, Int.cast_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hin : inner ℝ (listRealRows p B (Fin.castLE ht_le a))
          (listRealRows p B (Fin.castLE ht_le b)) = (G_Z a b : ℝ) := by
        simp only [listRealRows, inner_listIntToEuc, G_Z, Matrix.of_apply, rZ]
      rw [hin, Int.cast_mul]; ring
    have hin_v : inner ℝ (listRealRows p B (Fin.castLE ht_le a)) (listRealRows p B i) =
        (v_Z a : ℝ) := by
      simp only [listRealRows, inner_listIntToEuc, v_Z, rZ]
    rw [hsum_eq, hin_v, hmul, Int.cast_mul]; ring
  have hgs_eq : gramSchmidt ℝ (listRealRows p B) i = ((d : ℝ)⁻¹) • wEuc := by
    have hd_R_ne : (d : ℝ) ≠ 0 := by linarith
    symm
    refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_
    · have hsub : ((d : ℝ)⁻¹) • wEuc - listRealRows p B i =
          -∑ a : Fin t, (((d : ℝ)⁻¹) * (c_Z a : ℝ)) • listRealRows p B (Fin.castLE ht_le a) := by
        rw [hw_vec, smul_sub, smul_smul, inv_mul_cancel₀ hd_R_ne, one_smul, Finset.smul_sum]
        simp_rw [smul_smul]; abel
      rw [hsub]
      refine neg_mem (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_)
      exact Submodule.subset_span ⟨Fin.castLE ht_le a, Fin.lt_def.mpr a.isLt, rfl⟩
    · rw [Submodule.mem_orthogonal]
      intro u hu
      refine Submodule.span_induction
        (p := fun u _ => inner ℝ u (((d : ℝ)⁻¹) • wEuc) = 0) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨l, hl, rfl⟩
        have hlt : l.val < t := Fin.lt_def.mp hl
        rw [inner_smul_right, show l = Fin.castLE ht_le ⟨l.val, hlt⟩ from Fin.ext rfl,
          hw_orth ⟨l.val, hlt⟩, mul_zero]
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro r x _ hx; rw [real_inner_smul_left, hx, mul_zero]
  have hcoord : ((gRow.getD j.val 0 : ℚ) : ℝ) = ((w_Z j : ℤ) : ℝ) / (d : ℝ) := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin p) => v j) (hg.trans hgs_eq)
    simp only [ratToEuclidean_apply, PiLp.smul_apply, smul_eq_mul, wEuc, Rat.cast_intCast] at h
    rw [div_eq_inv_mul]; exact h
  have hmulQ : (d : ℚ) * gRow.getD j.val 0 = (w_Z j : ℚ) := by
    have hd_R_ne : (d : ℝ) ≠ 0 := by linarith
    have hR : (((d : ℚ) * gRow.getD j.val 0 : ℚ) : ℝ) = ((w_Z j : ℚ) : ℝ) := by
      push_cast; rw [hcoord]; field_simp [hd_R_ne]
    exact_mod_cast hR
  have habs_le : |((gRow.getD j.val 0 : ℚ) : ℝ)| ≤ (M_cur : ℝ) := by
    have h1 : |((gRow.getD j.val 0 : ℚ) : ℝ)| ≤ ‖gramSchmidt ℝ (listRealRows p B) i‖ := by
      rw [← hg, ← Real.norm_eq_abs]
      simpa [ratToEuclidean_apply] using
        PiLp.norm_apply_le (ratToEuclidean fun k : Fin p => gRow.getD k.val 0) j
    have h2 : ‖gramSchmidt ℝ (listRealRows p B) i‖ ≤ ‖listRealRows p B i‖ :=
      norm_gramSchmidt_le ℝ (listRealRows p B) i
    have hM1R : (1 : ℝ) ≤ (M_cur : ℝ) := by exact_mod_cast hM1
    have h4 : ‖listRealRows p B i‖ ≤ (M_cur : ℝ) := by
      have := hM i; nlinarith [norm_nonneg (listRealRows p B i)]
    exact le_trans h1 (le_trans h2 h4)
  have hw_abs : (w_Z j).natAbs ≤ Q₀ * M_cur := by
    have hR : ((w_Z j).natAbs : ℝ) ≤ (Q₀ : ℝ) * (M_cur : ℝ) := by
      have h1 : ((w_Z j).natAbs : ℝ) = |(w_Z j : ℝ)| := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
      rw [h1]
      have h2 : (w_Z j : ℝ) = (d : ℝ) * ((gRow.getD j.val 0 : ℚ) : ℝ) := by
        have := congrArg (Rat.cast (K := ℝ)) hmulQ
        simpa using this.symm
      rw [h2, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ))]
      exact mul_le_mul hd_le_Q0 habs_le (abs_nonneg _) (by positivity)
    exact_mod_cast hR
  obtain ⟨hn, hd⟩ := rat_num_den_le_of_mul_eq hd_ne hmulQ
  exact ⟨le_trans hn hw_abs, le_trans hd hd_abs⟩

/-- Exact specification of `listGSRowsClamped`: computes exact rational Gram-Schmidt rows whenever
`maxBits` dominates `(Q₀ * M_cur).size`. -/
theorem listGSRowsClamped_spec {p maxBits Q₀ M_cur : ℕ} {B : List (List ℤ)}
    (hli : LinearIndependent ℝ (listRealRows p B))
    (hpot : potential (listRealRows p B) ≤ (Q₀ : ℝ))
    (hM : ∀ i : Fin p, ‖listRealRows p B i‖ ^ 2 ≤ (M_cur : ℝ))
    (hQ₀ : 1 ≤ Q₀) (hM1 : 1 ≤ M_cur)
    (hbits : (Q₀ * M_cur).size ≤ maxBits) :
    let G := listGSRowsClamped maxBits p B
    IsRectMat p G ∧
    ∀ i : Fin p, ratToEuclidean (fun j : Fin p => (G.getD i.val []).getD j.val 0) =
      gramSchmidt ℝ (listRealRows p B) i := by
  set bq := (List.range p).map fun i =>
    (List.range p).map fun j => ((B.getD i []).getD j 0 : ℚ)
  have hbq_rect : IsRectMat p bq := ⟨by simp [bq], fun row hrow => by
    simp only [bq, List.mem_map, List.mem_range] at hrow
    obtain ⟨_, _, rfl⟩ := hrow; simp⟩
  have hbq_get : ∀ i j : Fin p,
      (bq.getD i.val []).getD j.val 0 = ((B.getD i.val []).getD j.val 0 : ℚ) := by
    intro i j
    rw [List.getD_eq_getElem (l := bq) _ (by simp [bq, i.isLt])]
    dsimp only [bq]
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ (by simp [j.isLt]),
      List.getElem_map, List.getElem_range]
  have hbq_euc : ∀ i : Fin p,
      ratToEuclidean (fun j : Fin p => (bq.getD i.val []).getD j.val 0) = listRealRows p B i := by
    intro i; ext j
    simp only [ratToEuclidean_apply, hbq_get i j, Rat.cast_intCast, listRealRows_apply]
  have hbi_bound : ∀ i j : Fin p, ((B.getD i.val []).getD j.val 0).natAbs ≤ M_cur := by
    intro i j
    have hsq : (((B.getD i.val []).getD j.val 0 : ℤ) : ℝ) ^ 2 ≤ (M_cur : ℝ) := by
      have h1 : |(((B.getD i.val []).getD j.val 0 : ℤ) : ℝ)| ≤ ‖listRealRows p B i‖ := by
        rw [← Real.norm_eq_abs, ← listRealRows_apply]
        exact PiLp.norm_apply_le (listRealRows p B i) j
      have h2 : |(((B.getD i.val []).getD j.val 0 : ℤ) : ℝ)| ^ 2 ≤ ‖listRealRows p B i‖ ^ 2 := by
        nlinarith [abs_nonneg (((B.getD i.val []).getD j.val 0 : ℤ) : ℝ),
          norm_nonneg (listRealRows p B i)]
      rw [sq_abs] at h2
      exact le_trans h2 (hM i)
    have hsqN : ((B.getD i.val []).getD j.val 0).natAbs ^ 2 ≤ M_cur := by
      have h1 : (((B.getD i.val []).getD j.val 0 : ℤ) : ℝ) ^ 2 =
          (((B.getD i.val []).getD j.val 0).natAbs : ℝ) ^ 2 := by
        rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [h1] at hsq; exact_mod_cast hsq
    exact le_trans (Nat.le_self_pow two_ne_zero _) hsqN
  have hok_inv : ∀ (s : ℕ) (G : List (List ℚ)),
      IsRectMat p G →
      (∀ i : Fin p, i.val < s →
        ratToEuclidean (fun j : Fin p => (G.getD i.val []).getD j.val 0) =
          gramSchmidt ℝ (listRealRows p B) i) →
      (∀ i : Fin p, s ≤ i.val →
        ∀ j : Fin p, (G.getD i.val []).getD j.val 0 = ((B.getD i.val []).getD j.val 0 : ℚ)) →
      matRatSizeOk maxBits G = true := by
    intro s G hrect hlt hge
    refine List.all_eq_true.mpr fun row hrow => List.all_eq_true.mpr fun q hq => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    have hi' : i < p := hrect.1 ▸ hi
    have hj' : j < p := hrect.2 _ (List.getElem_mem hi) ▸ hj
    have hq_eq : (G[i])[j] = (G.getD i []).getD j 0 := by
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    rw [hq_eq]
    by_cases his : i < s
    · obtain ⟨hn, hd⟩ := gramSchmidt_coord_bound hli hpot hM hQ₀ hM1 ⟨i, hi'⟩
        (G.getD i []) (hlt ⟨i, hi'⟩ his) ⟨j, hj'⟩
      simp only [ratSizeOk_eq, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨le_trans (Nat.size_le_size hn) hbits,
        le_trans (Nat.size_le_size (le_trans hd (Nat.le_mul_of_pos_right Q₀ (by omega)))) hbits⟩
    · rw [hge ⟨i, hi'⟩ (not_lt.mp his) ⟨j, hj'⟩]
      simp only [ratSizeOk_eq, Bool.and_eq_true, decide_eq_true_eq]
      rw [Rat.num_intCast, Rat.den_intCast]
      exact ⟨le_trans (Nat.size_le_size (le_trans (hbi_bound ⟨i, hi'⟩ ⟨j, hj'⟩)
          (Nat.le_mul_of_pos_left M_cur (by omega)))) hbits,
        le_trans (Nat.size_le_size (Nat.mul_pos hQ₀ hM1)) hbits⟩
  have hgo : ∀ s ≤ p,
      let G := (List.range s).foldl (listGSRowsStepClamped maxBits p bq) bq
      IsRectMat p G ∧
      (∀ i : Fin p, i.val < s →
        ratToEuclidean (fun j : Fin p => (G.getD i.val []).getD j.val 0) =
          gramSchmidt ℝ (listRealRows p B) i) ∧
      (∀ i : Fin p, s ≤ i.val →
        ∀ j : Fin p, (G.getD i.val []).getD j.val 0 = ((B.getD i.val []).getD j.val 0 : ℚ)) := by
    intro s hs
    induction s with
    | zero => exact ⟨hbq_rect, fun i hi => by omega, fun i _ j => hbq_get i j⟩
    | succ s ih =>
      obtain ⟨hrect, hlt, hge⟩ := ih (by omega)
      set G := (List.range s).foldl (listGSRowsStepClamped maxBits p bq) bq
      have hokG : matRatSizeOk maxBits G = true := hok_inv s G hrect hlt hge
      set G' := listGSRowsStep p bq G s
      have hrect' : IsRectMat p G' := by
        refine ⟨by simp [G', listGSRowsStep], fun row hrow => ?_⟩
        simp only [G', listGSRowsStep, List.mem_map, List.mem_range] at hrow
        obtain ⟨idx, hidx, rfl⟩ := hrow
        by_cases heq : idx = s
        · simp [heq]
        · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte]
          rw [List.getD_eq_getElem _ _ (hrect.1.symm ▸ hidx)]
          exact hrect.2 _ (List.getElem_mem _)
      have hG'_ne : ∀ i : Fin p, i.val ≠ s → G'.getD i.val [] = G.getD i.val [] := by
        intro i hi
        dsimp only [G', listGSRowsStep]
        rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map, List.getElem_range]
        simp [beq_eq_false_iff_ne.mpr hi]
      have hlt' : ∀ i : Fin p, i.val < s + 1 →
          ratToEuclidean (fun j : Fin p => (G'.getD i.val []).getD j.val 0) =
            gramSchmidt ℝ (listRealRows p B) i := by
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with his | his
        · rw [hG'_ne i (by omega)]; exact hlt i his
        · have hi_eq : i = ⟨s, hs⟩ := Fin.ext his
          subst hi_eq
          have hrow_s : ∀ k : Fin p, (G'.getD s []).getD k.val 0 =
              (bq.getD s []).getD k.val 0 -
              ∑ j ∈ Finset.Iio (⟨s, hs⟩ : Fin p),
                listProjCoeff p (G.getD j.val []) (bq.getD s []) *
                  (G.getD j.val []).getD k.val 0 := by
            intro k
            have hG's : G'.getD s [] = (List.range p).map fun k =>
                (bq.getD s []).getD k 0 - (List.range s).foldl (fun acc j =>
                  acc + ((List.range s).map fun t =>
                    listProjCoeff p (G.getD t []) (bq.getD s [])).getD j 0 *
                    (G.getD j []).getD k 0) 0 := by
              dsimp only [G', listGSRowsStep]
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
              simp only [beq_self_eq_true, ↓reduceIte]
            rw [hG's, List.getD_eq_getElem _ _ (by simp [k.isLt]), List.getElem_map,
              List.getElem_range]
            congr 1
            have hsum_f : ∀ m ≤ s,
                (List.range m).foldl (fun acc j =>
                  acc + ((List.range s).map fun t =>
                    listProjCoeff p (G.getD t []) (bq.getD s [])).getD j 0 *
                    (G.getD j []).getD k.val 0) 0 =
                ∑ j ∈ Finset.univ.filter (fun j : Fin p => j.val < m),
                  listProjCoeff p (G.getD j.val []) (bq.getD s []) *
                    (G.getD j.val []).getD k.val 0 := by
              intro m hm
              induction m with
              | zero => simp
              | succ m ihm =>
                rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                  ihm (by omega)]
                have hflt : Finset.univ.filter (fun j : Fin p => j.val < m + 1) =
                    insert ⟨m, by omega⟩ (Finset.univ.filter fun j : Fin p => j.val < m) := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Fin.ext_iff]; omega
                rw [hflt, Finset.sum_insert (by simp), add_comm]
                congr 1
                rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
            rw [hsum_f s le_rfl]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext j; simp [Finset.mem_Iio, Fin.lt_def]
          have hfun_eq : (fun k : Fin p => (G'.getD s []).getD k.val 0) =
              fun k : Fin p => (bq.getD s []).getD k.val 0 -
                ∑ j ∈ Finset.Iio (⟨s, hs⟩ : Fin p),
                  listProjCoeff p (G.getD j.val []) (bq.getD s []) *
                    (G.getD j.val []).getD k.val 0 := funext hrow_s
          rw [hfun_eq, ratToEuclidean_sub_sum, hbq_euc ⟨s, hs⟩, gramSchmidt_def]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_lt : j.val < s := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
          have hgj := hlt j hj_lt
          simp only [Submodule.starProjection_singleton, cast_listProjCoeff, hgj, hbq_euc ⟨s, hs⟩,
            RCLike.ofReal_real_eq_id, id_eq]
      have hge' : ∀ i : Fin p, s + 1 ≤ i.val →
          ∀ j : Fin p, (G'.getD i.val []).getD j.val 0 = ((B.getD i.val []).getD j.val 0 : ℚ) := by
        intro i hi j
        rw [hG'_ne i (by omega)]; exact hge i (by omega) j
      have hokG' : matRatSizeOk maxBits G' = true := hok_inv (s + 1) G' hrect' hlt' hge'
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only [listGSRowsStepClamped]
      rw [hokG, hokG']; simp only [↓reduceIte]
      exact ⟨hrect', hlt', hge'⟩
  obtain ⟨hrect, hlt, _⟩ := hgo p le_rfl
  exact ⟨hrect, fun i => hlt i i.isLt⟩

/-- Norm bound for a prefix-reduced row `i < k`: `‖bᵢ‖² ≤ p * Q₀`. -/
theorem norm_sq_of_prefixReduced {p Q₀ : ℕ} {b : Fin p → EuclideanSpace ℝ (Fin p)}
    (hli : LinearIndependent ℝ b) (hint : HasIntegralGram b)
    (hpot : potential b ≤ (Q₀ : ℝ)) (hdp : gramPrefixDet b p ≤ (Q₀ : ℝ))
    (hQ₀ : 1 ≤ Q₀) {k : ℕ} (hpre : PrefixReducedAt (3 / 4) b k)
    {i : Fin p} (hi : i.val < k) :
    ‖b i‖ ^ 2 ≤ (p : ℝ) * (Q₀ : ℝ) := by
  have hdec := gramSchmidt_add_sum_coeff (𝕜 := ℝ) b i
  have hsum_orth : ∀ (s : Finset (Fin p)) (c : Fin p → ℝ),
      ‖∑ j ∈ s, c j • gramSchmidt ℝ b j‖ ^ 2 =
      ∑ j ∈ s, c j ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2 := by
    intro s c
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hin : inner ℝ (c a • gramSchmidt ℝ b a)
          (∑ j ∈ s, c j • gramSchmidt ℝ b j) = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : a ≠ j := fun h => ha (h ▸ hj)
        rw [real_inner_smul_left, inner_smul_right, gramSchmidt_orthogonal ℝ b hne,
          mul_zero, mul_zero]
      have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hin
      rw [sq, hpy, ← sq, ← sq, ih, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hin0 : inner ℝ (gramSchmidt ℝ b i)
      (∑ j ∈ Finset.Iio i, gramSchmidtCoeff ℝ b i j • gramSchmidt ℝ b j) = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [inner_smul_right, gramSchmidt_orthogonal ℝ b (ne_of_gt (Finset.mem_Iio.mp hj)), mul_zero]
  have horth : ‖b i‖ ^ 2 = ‖gramSchmidt ℝ b i‖ ^ 2 +
      ∑ j ∈ Finset.Iio i, gramSchmidtCoeff ℝ b i j ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2 := by
    rw [hdec]
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hin0
    rw [sq, hpy, ← sq, ← sq, hsum_orth]
  rw [horth]
  have hi_le := (norm_sq_gramSchmidt_bounds hli hint hpot hdp hQ₀ i).2
  have hsum_le : ∑ j ∈ Finset.Iio i, gramSchmidtCoeff ℝ b i j ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2 ≤
      ∑ _j ∈ Finset.Iio i, (Q₀ : ℝ) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hmu := hpre.1 i j hi (Finset.mem_Iio.mp hj)
    have hmu2 : gramSchmidtCoeff ℝ b i j ^ 2 ≤ 1 := by
      nlinarith [sq_abs (gramSchmidtCoeff ℝ b i j), abs_nonneg (gramSchmidtCoeff ℝ b i j)]
    have hj_le := (norm_sq_gramSchmidt_bounds hli hint hpot hdp hQ₀ j).2
    calc gramSchmidtCoeff ℝ b i j ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2
        ≤ 1 * (Q₀ : ℝ) := mul_le_mul hmu2 hj_le (sq_nonneg _) zero_le_one
      _ = (Q₀ : ℝ) := one_mul _
  have hcard : (Finset.Iio i).card + 1 ≤ p := by
    have : (Finset.Iio i).card = i.val := Fin.card_Iio i
    have := i.isLt; omega
  calc ‖gramSchmidt ℝ b i‖ ^ 2 +
        ∑ j ∈ Finset.Iio i, gramSchmidtCoeff ℝ b i j ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2
      ≤ (Q₀ : ℝ) + ∑ _j ∈ Finset.Iio i, (Q₀ : ℝ) := add_le_add hi_le hsum_le
    _ = (((Finset.Iio i).card + 1 : ℕ) : ℝ) * (Q₀ : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
    _ ≤ (p : ℝ) * (Q₀ : ℝ) := by gcongr

/-- Multiplicative norm-growth bound for one size-reduction / Babai subtraction step. -/
theorem norm_sub_round_smul_le {p Q₀ : ℕ} {b : Fin p → EuclideanSpace ℝ (Fin p)}
    (hli : LinearIndependent ℝ b) (hint : HasIntegralGram b)
    (hpot : potential b ≤ (Q₀ : ℝ)) (hdp : gramPrefixDet b p ≤ (Q₀ : ℝ))
    (hQ₀ : 1 ≤ Q₀) (j : Fin p) (hbj : ‖b j‖ ^ 2 ≤ (p : ℝ) * (Q₀ : ℝ))
    (v : EuclideanSpace ℝ (Fin p)) (R : ℝ) (hR1 : 1 ≤ R) (hv : ‖v‖ ≤ R) :
    let c : ℤ := round (inner ℝ (gramSchmidt ℝ b j) v / ‖gramSchmidt ℝ b j‖ ^ 2)
    ‖v - c • b j‖ ≤ ((3 * (p + 1) * Q₀ ^ 2 : ℕ) : ℝ) * R := by
  intro c
  have hgs_lo := (norm_sq_gramSchmidt_bounds hli hint hpot hdp hQ₀ j).1
  have hQ0_pos : (0 : ℝ) < (Q₀ : ℝ) := by exact_mod_cast (by omega : 0 < Q₀)
  have hgs_pos : 0 < ‖gramSchmidt ℝ b j‖ := by
    have : 0 < ‖gramSchmidt ℝ b j‖ ^ 2 := lt_of_lt_of_le (by positivity) hgs_lo
    exact lt_of_not_ge fun hle => by nlinarith [norm_nonneg (gramSchmidt ℝ b j)]
  have hQ1 : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hQ₀
  have hmu_le : |inner ℝ (gramSchmidt ℝ b j) v / ‖gramSchmidt ℝ b j‖ ^ 2| ≤ R * (Q₀ : ℝ) := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hgs_pos)]
    have hcs := abs_real_inner_le_norm (gramSchmidt ℝ b j) v
    have hgs_inv : 1 / ‖gramSchmidt ℝ b j‖ ≤ (Q₀ : ℝ) := by
      rw [div_le_iff₀ hgs_pos]
      have h1 : 1 ≤ ‖gramSchmidt ℝ b j‖ ^ 2 * (Q₀ : ℝ) := by
        rwa [div_le_iff₀ hQ0_pos] at hgs_lo
      have hsq : 1 ≤ ‖gramSchmidt ℝ b j‖ ^ 2 * (Q₀ : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ‖gramSchmidt ℝ b j‖]
      nlinarith [norm_nonneg (gramSchmidt ℝ b j)]
    calc |inner ℝ (gramSchmidt ℝ b j) v| / ‖gramSchmidt ℝ b j‖ ^ 2
        ≤ (‖gramSchmidt ℝ b j‖ * ‖v‖) / ‖gramSchmidt ℝ b j‖ ^ 2 := by gcongr
      _ = ‖v‖ * (1 / ‖gramSchmidt ℝ b j‖) := by field_simp [hgs_pos.ne']
      _ ≤ R * (Q₀ : ℝ) := mul_le_mul hv hgs_inv (by positivity) (by linarith)
  have hc_le : |(c : ℝ)| ≤ 2 * R * (Q₀ : ℝ) := by
    have hr := abs_sub_round (inner ℝ (gramSchmidt ℝ b j) v / ‖gramSchmidt ℝ b j‖ ^ 2)
    have h1 : |(c : ℝ)| ≤ |inner ℝ (gramSchmidt ℝ b j) v / ‖gramSchmidt ℝ b j‖ ^ 2| + 1 / 2 := by
      have := abs_sub_abs_le_abs_sub (c : ℝ)
        (inner ℝ (gramSchmidt ℝ b j) v / ‖gramSchmidt ℝ b j‖ ^ 2)
      rw [abs_sub_comm] at this; linarith
    nlinarith
  have hbj_le : ‖b j‖ ≤ (p + 1 : ℝ) * (Q₀ : ℝ) := by
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hsq : ‖b j‖ ^ 2 ≤ ((p + 1 : ℝ) * (Q₀ : ℝ)) ^ 2 := by nlinarith
    nlinarith [norm_nonneg (b j)]
  have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have h1_pq : (1 : ℝ) ≤ ((p : ℝ) + 1) * (Q₀ : ℝ) ^ 2 := by nlinarith
  calc ‖v - c • b j‖ ≤ ‖v‖ + ‖c • b j‖ := norm_sub_le _ _
    _ = ‖v‖ + |(c : ℝ)| * ‖b j‖ := by
        rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs]
    _ ≤ R + (2 * R * (Q₀ : ℝ)) * ((p + 1 : ℝ) * (Q₀ : ℝ)) := by gcongr
    _ ≤ ((3 * (p + 1) * Q₀ ^ 2 : ℕ) : ℝ) * R := by push_cast; nlinarith

/-! ### Elementary List Matrix Operations vs. Upstream LLL Steps -/

/-- `listSubRow` preserves `p × p` rectangular shape. -/
theorem listSubRow_rect {p : ℕ} {B : List (List ℤ)} (hB : IsRectMat p B) (i j : ℕ) (r : ℤ) :
    IsRectMat p (listSubRow p B i j r) := by
  refine ⟨by simp [listSubRow], fun row hrow => ?_⟩
  simp only [listSubRow, List.mem_map, List.mem_range] at hrow
  obtain ⟨idx, hidx, rfl⟩ := hrow
  by_cases heq : idx = i
  · simp [heq]
  · simp only [beq_eq_false_iff_ne.mpr heq, Bool.false_eq_true, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (hB.1.symm ▸ hidx)]
    exact hB.2 _ (List.getElem_mem _)

/-- Integer row vectors after `listSubRow`. -/
theorem listSubRow_intRows {p : ℕ} (B : List (List ℤ)) (i j : Fin p) (r : ℤ) :
    (fun a : Fin p => intVecOfList p ((listSubRow p B i.val j.val r).getD a.val [])) =
      Function.update (fun a : Fin p => intVecOfList p (B.getD a.val [])) i
        (intVecOfList p (B.getD i.val []) - r • intVecOfList p (B.getD j.val [])) := by
  funext a l
  simp only [intVecOfList_apply]
  have hrow : (listSubRow p B i.val j.val r).getD a.val [] =
      if a.val == i.val then
        (List.range p).map fun m => (B.getD i.val []).getD m 0 - r * (B.getD j.val []).getD m 0
      else B.getD a.val [] := by
    dsimp only [listSubRow]
    rw [List.getD_eq_getElem _ _ (by simp [a.isLt]), List.getElem_map, List.getElem_range]
  rw [hrow]
  by_cases hai : a = i
  · subst hai
    simp only [beq_self_eq_true, ↓reduceIte, Function.update_self, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [List.getD_eq_getElem _ _ (by simp [l.isLt]), List.getElem_map, List.getElem_range]
    rfl
  · have hv : a.val ≠ i.val := fun hv => hai (Fin.ext hv)
    simp only [beq_eq_false_iff_ne.mpr hv, Bool.false_eq_true, ↓reduceIte,
      Function.update_of_ne hai]
    rfl

/-- Real embedded rows after `listSubRow`. -/
theorem listSubRow_realRows {p : ℕ} (B : List (List ℤ)) (i j : Fin p) (r : ℤ) :
    listRealRows p (listSubRow p B i.val j.val r) =
      Function.update (listRealRows p B) i (listRealRows p B i - r • listRealRows p B j) := by
  funext a; ext l
  have h := congrFun (congrFun (listSubRow_intRows B i j r) a) l
  by_cases hai : a = i
  · subst hai
    simp only [Function.update_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      intVecOfList_apply] at h
    simp only [listRealRows_apply, Function.update_self, PiLp.sub_apply, PiLp.smul_apply,
      zsmul_eq_mul, h, Int.cast_sub, Int.cast_mul]
  · simp only [Function.update_of_ne hai, intVecOfList_apply] at h
    simp only [listRealRows_apply, Function.update_of_ne hai, h]

/-- `listSwapRows` preserves `p × p` rectangular shape. -/
theorem listSwapRows_rect {p : ℕ} {B : List (List ℤ)} (hB : IsRectMat p B) (i j : Fin p) :
    IsRectMat p (listSwapRows p B i.val j.val) := by
  refine ⟨by simp [listSwapRows], fun row hrow => ?_⟩
  simp only [listSwapRows, List.mem_map, List.mem_range] at hrow
  obtain ⟨idx, hidx, rfl⟩ := hrow
  by_cases h1 : idx = i.val
  · simp only [h1, beq_self_eq_true, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (hB.1.symm ▸ j.isLt)]; exact hB.2 _ (List.getElem_mem _)
  · by_cases h2 : idx = j.val
    · rw [beq_eq_false_iff_ne.mpr h1, beq_iff_eq.mpr h2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (hB.1.symm ▸ i.isLt)]; exact hB.2 _ (List.getElem_mem _)
    · rw [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (hB.1.symm ▸ hidx)]; exact hB.2 _ (List.getElem_mem _)

/-- Integer row vectors after `listSwapRows`. -/
theorem listSwapRows_intRows {p : ℕ} (B : List (List ℤ)) (i j : Fin p) :
    (fun a : Fin p => intVecOfList p ((listSwapRows p B i.val j.val).getD a.val [])) =
      (fun a : Fin p => intVecOfList p (B.getD a.val [])) ∘ Equiv.swap i j := by
  funext a l
  simp only [intVecOfList_apply, Function.comp_apply]
  have hrow : (listSwapRows p B i.val j.val).getD a.val [] =
      if a.val == i.val then B.getD j.val []
      else if a.val == j.val then B.getD i.val []
      else B.getD a.val [] := by
    dsimp only [listSwapRows]
    rw [List.getD_eq_getElem _ _ (by simp [a.isLt]), List.getElem_map, List.getElem_range]
  rw [hrow]
  by_cases h1 : a = i
  · subst h1; simp
  · by_cases h2 : a = j
    · subst h2
      have hv : (a.val == i.val) = false := beq_eq_false_iff_ne.mpr (fun hv => h1 (Fin.ext hv))
      simp only [hv, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, Equiv.swap_apply_right]
    · have hv1 : (a.val == i.val) = false := beq_eq_false_iff_ne.mpr (fun hv => h1 (Fin.ext hv))
      have hv2 : (a.val == j.val) = false := beq_eq_false_iff_ne.mpr (fun hv => h2 (Fin.ext hv))
      simp [hv1, hv2, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Real embedded rows after `listSwapRows`. -/
theorem listSwapRows_realRows {p : ℕ} (B : List (List ℤ)) (i j : Fin p) :
    listRealRows p (listSwapRows p B i.val j.val) = listRealRows p B ∘ Equiv.swap i j := by
  funext a; ext l
  have h := congrFun (congrFun (listSwapRows_intRows B i j) a) l
  simp only [listRealRows_apply, Function.comp_apply] at h ⊢
  exact congrArg (Int.cast : ℤ → ℝ) h

/-- Swapping two rows preserves the full Gram determinant `gramPrefixDet b p`. -/
theorem gramPrefixDet_full_swap {p : ℕ} (b : Fin p → EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    gramPrefixDet (b ∘ Equiv.swap i j) p = gramPrefixDet b p := by
  rw [gramPrefixDet_eq_det _ le_rfl, gramPrefixDet_eq_det _ le_rfl]
  let σ := Equiv.swap i j
  have hcomp : (b ∘ σ) ∘ Fin.castLE le_rfl = (b ∘ Fin.castLE le_rfl) ∘ σ := rfl
  exact hcomp ▸ Matrix.det_submatrix_equiv_self σ (Matrix.gram ℝ (b ∘ Fin.castLE le_rfl))

/-- Real embedded rows after one `listReduceStep`. -/
theorem listReduceStep_realRows {p : ℕ} {G : List (List ℚ)} {B : List (List ℤ)}
    (hG : ∀ l : Fin p, ratToEuclidean (fun m : Fin p => (G.getD l.val []).getD m.val 0) =
      gramSchmidt ℝ (listRealRows p B) l)
    (i j : Fin p) :
    listRealRows p (listReduceStep p G B i.val j.val) =
      Function.update (listRealRows p B) i
        (listRealRows p B i - round (gramSchmidtCoeff ℝ (listRealRows p B) i j) •
          listRealRows p B j) := by
  dsimp only [listReduceStep]
  rw [listSubRow_realRows]
  have hr : ratRound (listProjCoeff p (G.getD j.val [])
      ((List.range p).map fun l => ((B.getD i.val []).getD l 0 : ℚ))) =
      round (gramSchmidtCoeff ℝ (listRealRows p B) i j) := by
    rw [ratRound, ← round_eq, ← Rat.round_cast (α := ℝ), cast_listProjCoeff, hG j, gramSchmidtCoeff]
    have hbi : ratToEuclidean (fun m : Fin p =>
        ((List.range p).map fun l => ((B.getD i.val []).getD l 0 : ℚ)).getD m.val 0) =
        listRealRows p B i := by
      ext m
      rw [ratToEuclidean_apply, List.getD_eq_getElem _ _ (by simp [m.isLt]), List.getElem_map,
        List.getElem_range, listRealRows_apply]; simp
    rw [hbi]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [hr]

/-- `listExchangeCond` matches upstream `ExchangeCondAt (3 / 4)` when `G` holds exact GS rows. -/
theorem listExchangeCond_iff {p : ℕ} {G : List (List ℚ)} {B : List (List ℤ)}
    (hG : ∀ l : Fin p, ratToEuclidean (fun m : Fin p => (G.getD l.val []).getD m.val 0) =
      gramSchmidt ℝ (listRealRows p B) l)
    {i j : Fin p} (hij : i < j) :
    listExchangeCond p G B i.val j.val = true ↔
      ExchangeCondAt ((3 / 4 : ℚ) : ℝ) (listRealRows p B) i j := by
  dsimp only [listExchangeCond]
  rw [decide_eq_true_eq, ExchangeCondAt, norm_sq_gramSchmidt_add_smul _ hij]
  have hgi : ((ratDot p (G.getD i.val []) (G.getD i.val []) : ℚ) : ℝ) =
      ‖gramSchmidt ℝ (listRealRows p B) i‖ ^ 2 := by
    rw [← hG i, norm_sq_ratToEuclidean, ratDot_eq_dotProduct]
  have hgj : ((ratDot p (G.getD j.val []) (G.getD j.val []) : ℚ) : ℝ) =
      ‖gramSchmidt ℝ (listRealRows p B) j‖ ^ 2 := by
    rw [← hG j, norm_sq_ratToEuclidean, ratDot_eq_dotProduct]
  have hmu : ((listProjCoeff p (G.getD i.val [])
      ((List.range p).map fun l => ((B.getD j.val []).getD l 0 : ℚ)) : ℚ) : ℝ) =
      gramSchmidtCoeff ℝ (listRealRows p B) j i := by
    rw [cast_listProjCoeff, hG i, gramSchmidtCoeff]
    have hbj : ratToEuclidean (fun m : Fin p =>
        ((List.range p).map fun l => ((B.getD j.val []).getD l 0 : ℚ)).getD m.val 0) =
        listRealRows p B j := by
      ext m
      rw [ratToEuclidean_apply, List.getD_eq_getElem _ _ (by simp [m.isLt]), List.getElem_map,
        List.getElem_range, listRealRows_apply]; simp
    rw [hbj]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rw [hgi, hgj, hmu, ← sq (gramSchmidtCoeff ℝ (listRealRows p B) j i)]

/-- Euclidean row norm bound implies `matIntSizeOk maxBits B = true`. -/
theorem matIntSizeOk_of_norm_bound {p maxBits R : ℕ} {B : List (List ℤ)}
    (hB : IsRectMat p B) (hR : ∀ i : Fin p, ‖listRealRows p B i‖ ≤ (R : ℝ))
    (hbits : R.size ≤ maxBits) :
    matIntSizeOk maxBits B = true := by
  refine List.all_eq_true.mpr fun row hrow => List.all_eq_true.mpr fun z hz => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
  have hi' : i < p := hB.1 ▸ hi
  have hj' : j < p := hB.2 _ (List.getElem_mem hi) ▸ hj
  have hz_eq : (B[i])[j] = (B.getD i []).getD j 0 := by
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  rw [hz_eq]
  have habs : ((B.getD i []).getD j 0).natAbs ≤ R := by
    have h1 : |(((B.getD i []).getD j 0 : ℤ) : ℝ)| ≤ ‖listRealRows p B ⟨i, hi'⟩‖ := by
      rw [← Real.norm_eq_abs, ← listRealRows_apply p B ⟨i, hi'⟩ ⟨j, hj'⟩]
      exact PiLp.norm_apply_le (listRealRows p B ⟨i, hi'⟩) ⟨j, hj'⟩
    have h2 : (((B.getD i []).getD j 0).natAbs : ℝ) ≤ (R : ℝ) := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
      exact le_trans h1 (hR ⟨i, hi'⟩)
    exact_mod_cast h2
  simp only [intSizeOk_eq, decide_eq_true_eq]
  exact le_trans (Nat.size_le_size habs) hbits

end

end Papers.arxiv_2312_01804
