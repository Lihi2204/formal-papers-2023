module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Wills, Ting-Chun Lin, Min-Hsiu Hsieh,
   "General Distance Balancing for Quantum Locally Testable Codes", arXiv:2305.00689,
   https://arxiv.org/abs/2305.00689. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import PaperLib.InformationTheory.Coding.SpherePacking
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Distance Balancing for Quantum Locally Testable Codes: Core Definitions

Core definitions and elementary lemmas for arXiv:2305.00689 (*General Distance Balancing for
Quantum Locally Testable Codes* by Adam Wills, Ting-Chun Lin, and Min-Hsiu Hsieh), built on
`QuantumCoding.CSSCode` and `TauCeti.hammingDistInf`:

* **Binary vector and Hamming weight helpers**: `fun_zmod2_sub_eq_add`,
  `hammingDist_eq_hammingNorm_add`, and triangle/product weight bounds over `ZMod 2`.
* **Code locality and co-complexes** (§2.1): `classicalLocality`, `cssLocality`, and `coComplex`
  (swapping `X`- and `Z`-check matrices).
* **Independent checks and classical LTC soundness** (§2.2): `HasIndependentChecks` (linearly
  independent parity-check rows, equivalent to surjectivity and full row rank) and
  `IsClassicalLTC` (syndrome-to-distance soundness inequality with coset shift invariance).
* **Distance balancing chain complex** (§2.3, Figure 1 `\label{chainComplex}`): `dbHX`
  ($\partial_1$), `dbHZ` ($\partial_2^T$), `dbPartial3` ($\partial_3$), `distanceBalanced`, chain
  complex identities $\partial_1 \partial_2 = 0$ and $\partial_2 \partial_3 = 0$, commutativity,
  explicit `mulVec` formulas, and exact locality bounds.
* **Convex-combination inequality** (§3, Fact 3.1 `\label{fact}`): `fact_convex_comb` (repaired
  with nonnegative weights `0 ≤ λ i`) and `fact_counterexample_signed_weights` witnessing that
  nonnegativity cannot be omitted.
-/

public section

noncomputable section

open Finset Matrix QuantumCoding TauCeti
open scoped BigOperators

namespace Papers.arxiv_2305_00689

/-! ### 1. Binary Arithmetic and Hamming Weight Helpers -/

section BinaryHelpers

/-- Every element of `ZMod 2` equals `0` or `1`. -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- Every element of `ZMod 2` satisfies `a + a = 0`. -/
theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

/-- Negation is the identity on `ZMod 2`. -/
theorem zmod2_neg_eq (a : ZMod 2) : -a = a := by
  revert a; decide

/-- Vector addition of a binary vector with itself vanishes. -/
theorem fun_zmod2_add_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 :=
  funext fun i ↦ zmod2_add_self (x i)

/-- Negation is the identity on binary vectors. -/
theorem fun_zmod2_neg_eq {ι : Type*} (x : ι → ZMod 2) : -x = x :=
  funext fun i ↦ zmod2_neg_eq (x i)

/-- Subtraction equals addition on binary vectors. -/
theorem fun_zmod2_sub_eq_add {ι : Type*} (x y : ι → ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, fun_zmod2_neg_eq]

/-- Hamming distance between binary vectors equals the Hamming weight of their sum. -/
theorem hammingDist_eq_hammingNorm_add {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingDist x y = hammingNorm (x + y) := by
  rw [hammingDist_eq_hammingNorm, fun_zmod2_neg_eq]

/-- Subadditivity of `hammingNorm` for binary vectors. -/
theorem hammingNorm_add_le {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingNorm (x + y) ≤ hammingNorm x + hammingNorm y := by
  have h := hammingDist_triangle (x + y) x 0
  rw [hammingDist_zero_right, hammingDist_zero_right, hammingDist_eq_hammingNorm_add,
    add_comm (x + y) x, ← add_assoc, fun_zmod2_add_self, zero_add] at h
  omega

/-- Triangle inequality for finite sums of binary vectors under `hammingNorm`. -/
theorem hammingNorm_sum_le {α ι : Type*} [Fintype ι] (s : Finset α) (f : α → ι → ZMod 2) :
    hammingNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, hammingNorm (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (hammingNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Lower bound `|x| ≤ |x + y| + |y|` for binary vectors. -/
theorem hammingNorm_le_add_right {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingNorm x ≤ hammingNorm (x + y) + hammingNorm y := by
  have h := hammingNorm_add_le (x + y) y
  rwa [add_assoc, fun_zmod2_add_self, add_zero] at h

/-- Lower bound `|y| ≤ |x + y| + |x|` for binary vectors. -/
theorem hammingNorm_le_add_left {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingNorm y ≤ hammingNorm (x + y) + hammingNorm x := by
  rw [add_comm x y]
  exact hammingNorm_le_add_right y x

/-- Hamming weight on a disjoint sum `α ⊕ β` splits as the sum of weights on each summand. -/
theorem hammingNorm_sum_elim {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ZMod 2) (v : β → ZMod 2) :
    hammingNorm (Sum.elim u v) = hammingNorm u + hammingNorm v := by
  classical
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- Hamming weight of a function on `α ⊕ β` splits into its left and right restrictions. -/
theorem hammingNorm_sum_type {α β : Type*} [Fintype α] [Fintype β]
    (x : α ⊕ β → ZMod 2) :
    hammingNorm x = hammingNorm (x ∘ Sum.inl) + hammingNorm (x ∘ Sum.inr) := by
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by
    ext (a | b) <;> rfl
  conv_lhs => rw [hx]
  exact hammingNorm_sum_elim _ _

/-- Hamming weight of a function on a product `α × β` sums column weights over `β`. -/
theorem hammingNorm_prod_right {α β : Type*} [Fintype α] [Fintype β]
    (f : α × β → ZMod 2) :
    hammingNorm f = ∑ b : β, hammingNorm (fun a ↦ f (a, b)) := by
  classical
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type_right]

/-- Hamming weight of a function on a product `α × β` sums row weights over `α`. -/
theorem hammingNorm_prod_left {α β : Type*} [Fintype α] [Fintype β]
    (f : α × β → ZMod 2) :
    hammingNorm f = ∑ a : α, hammingNorm (fun b ↦ f (a, b)) := by
  classical
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type]

/-- Hamming weight of a scalar multiple of a binary vector is bounded by the vector's weight. -/
theorem hammingNorm_smul_le {ι : Type*} [Fintype ι] (c : ZMod 2) (x : ι → ZMod 2) :
    hammingNorm (c • x) ≤ hammingNorm x := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp
  · simp

/-- Hamming weight of an outer product `(a, b) ↦ u a * v b` equals `|u| * |v|`. -/
theorem hammingNorm_outerProd {α β : Type*} [Fintype α] [Fintype β]
    (u : α → ZMod 2) (v : β → ZMod 2) :
    hammingNorm (fun p : α × β ↦ u p.1 * v p.2) = hammingNorm u * hammingNorm v := by
  classical
  rw [hammingNorm_prod_right]
  have hterm : ∀ b : β, hammingNorm (fun a ↦ u a * v b) =
      if v b ≠ 0 then hammingNorm u else 0 := fun b ↦ by
    rcases zmod2_eq_zero_or_one (v b) with hb | hb
    · simp only [hb, mul_zero, ne_eq, not_true_eq_false, ↓reduceIte]
      exact hammingNorm_zero
    · simp [hb]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    smul_eq_mul, mul_comm, hammingNorm]

end BinaryHelpers

/-! ### 2. Code Locality and Co-Complexes -/

section LocalityAndCoComplex

variable {Q C_X C_Z E V : Type*}

/-- Locality of a classical binary parity-check matrix `H : Matrix E V (ZMod 2)`: the maximum
Hamming weight over all rows (check weights) and all columns (variable degrees). -/
def classicalLocality [Fintype E] [Fintype V] (H : Matrix E V (ZMod 2)) : ℕ :=
  max (Finset.univ.sup fun e : E ↦ hammingNorm (H.row e))
    (Finset.univ.sup fun v : V ↦ hammingNorm (H.col v))

/-- Every row weight of `H` is bounded by `classicalLocality H`. -/
theorem hammingNorm_row_le_classicalLocality [Fintype E] [Fintype V]
    (H : Matrix E V (ZMod 2)) (e : E) :
    hammingNorm (H.row e) ≤ classicalLocality H :=
  le_trans (Finset.le_sup (f := fun e : E ↦ hammingNorm (H.row e)) (Finset.mem_univ e))
    (le_max_left _ _)

/-- Every column weight of `H` is bounded by `classicalLocality H`. -/
theorem hammingNorm_col_le_classicalLocality [Fintype E] [Fintype V]
    (H : Matrix E V (ZMod 2)) (v : V) :
    hammingNorm (H.col v) ≤ classicalLocality H :=
  le_trans (Finset.le_sup (f := fun v : V ↦ hammingNorm (H.col v)) (Finset.mem_univ v))
    (le_max_right _ _)

/-- Upper-bound characterization of `classicalLocality H`. -/
theorem classicalLocality_le_iff [Fintype E] [Fintype V] (H : Matrix E V (ZMod 2)) (w : ℕ) :
    classicalLocality H ≤ w ↔
      (∀ e : E, hammingNorm (H.row e) ≤ w) ∧ (∀ v : V, hammingNorm (H.col v) ≤ w) := by
  simp [classicalLocality, Finset.sup_le_iff]

/-- Transposing a matrix preserves `classicalLocality`. -/
theorem classicalLocality_transpose [Fintype E] [Fintype V] (H : Matrix E V (ZMod 2)) :
    classicalLocality Hᵀ = classicalLocality H := by
  simp only [classicalLocality, Matrix.row_transpose, Matrix.col_transpose, max_comm]

/-- Locality of a CSS code `C`: the maximum weight of any row or column of `C.hX` and `C.hZ`
(Section 2.1 of arXiv:2305.00689). -/
def cssLocality [Fintype Q] [Fintype C_X] [Fintype C_Z] (C : CSSCode Q C_X C_Z) : ℕ :=
  max (classicalLocality C.hX) (classicalLocality C.hZ)

/-- Expansion of `cssLocality C` as the maximum of the `X`- and `Z`-check localities. -/
theorem cssLocality_eq_max [Fintype Q] [Fintype C_X] [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    cssLocality C = max (classicalLocality C.hX) (classicalLocality C.hZ) := by rfl

/-- Upper-bound characterization of `cssLocality C`. -/
theorem cssLocality_le_iff [Fintype Q] [Fintype C_X] [Fintype C_Z]
    (C : CSSCode Q C_X C_Z) (w : ℕ) :
    cssLocality C ≤ w ↔ classicalLocality C.hX ≤ w ∧ classicalLocality C.hZ ≤ w :=
  max_le_iff

/-- Every `X`-check row weight is bounded by `cssLocality C`. -/
theorem hammingNorm_hX_row_le_cssLocality [Fintype Q] [Fintype C_X] [Fintype C_Z]
    (C : CSSCode Q C_X C_Z) (j : C_X) :
    hammingNorm (C.hX.row j) ≤ cssLocality C :=
  (hammingNorm_row_le_classicalLocality C.hX j).trans (le_max_left _ _)

/-- Every `X`-check column weight is bounded by `cssLocality C`. -/
theorem hammingNorm_hX_col_le_cssLocality [Fintype Q] [Fintype C_X] [Fintype C_Z]
    (C : CSSCode Q C_X C_Z) (q : Q) :
    hammingNorm (C.hX.col q) ≤ cssLocality C :=
  (hammingNorm_col_le_classicalLocality C.hX q).trans (le_max_left _ _)

/-- Every `Z`-check row weight is bounded by `cssLocality C`. -/
theorem hammingNorm_hZ_row_le_cssLocality [Fintype Q] [Fintype C_X] [Fintype C_Z]
    (C : CSSCode Q C_X C_Z) (k : C_Z) :
    hammingNorm (C.hZ.row k) ≤ cssLocality C :=
  (hammingNorm_row_le_classicalLocality C.hZ k).trans (le_max_right _ _)

/-- Every `Z`-check column weight is bounded by `cssLocality C`. -/
theorem hammingNorm_hZ_col_le_cssLocality [Fintype Q] [Fintype C_X] [Fintype C_Z]
    (C : CSSCode Q C_X C_Z) (q : Q) :
    hammingNorm (C.hZ.col q) ≤ cssLocality C :=
  (hammingNorm_col_le_classicalLocality C.hZ q).trans (le_max_right _ _)

/-- The co-complex `C*` of a CSS code `C`, obtained by swapping `hX` and `hZ` (Section 2.1 of
arXiv:2305.00689). -/
def coComplex (C : CSSCode Q C_X C_Z) : CSSCode Q C_Z C_X :=
  ⟨C.hZ, C.hX⟩

@[simp]
theorem coComplex_hX (C : CSSCode Q C_X C_Z) : (coComplex C).hX = C.hZ := by rfl

@[simp]
theorem coComplex_hZ (C : CSSCode Q C_X C_Z) : (coComplex C).hZ = C.hX := by rfl

@[simp]
theorem coComplex_coComplex (C : CSSCode Q C_X C_Z) : coComplex (coComplex C) = C := by rfl

/-- Taking the co-complex preserves CSS commutativity. -/
theorem coComplex_commutes [Fintype Q] {C : CSSCode Q C_X C_Z} (hC : C.Commutes) :
    (coComplex C).Commutes :=
  hC.hZ_mul_hX_transpose

/-- Taking the co-complex preserves logical dimension. -/
theorem logicalDim_coComplex [Fintype Q] (C : CSSCode Q C_X C_Z) :
    (coComplex C).logicalDim = C.logicalDim := by
  simp only [CSSCode.logicalDim_def, coComplex_hX, coComplex_hZ, Nat.sub_right_comm]

/-- Taking the co-complex swaps `xDistENat` and `zDistENat`. -/
theorem xDistENat_coComplex [Fintype Q] [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    (coComplex C).xDistENat = C.zDistENat := by rfl

/-- Taking the co-complex swaps `zDistENat` and `xDistENat`. -/
theorem zDistENat_coComplex [Fintype Q] [Fintype C_X] (C : CSSCode Q C_X C_Z) :
    (coComplex C).zDistENat = C.xDistENat := by rfl

/-- Taking the co-complex swaps `xDist` and `zDist`. -/
theorem xDist_coComplex [Fintype Q] [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    (coComplex C).xDist = C.zDist := by rfl

/-- Taking the co-complex swaps `zDist` and `xDist`. -/
theorem zDist_coComplex [Fintype Q] [Fintype C_X] (C : CSSCode Q C_X C_Z) :
    (coComplex C).zDist = C.xDist := by rfl

/-- Taking the co-complex preserves the minimum distance `dist`. -/
theorem dist_coComplex [Fintype Q] [Fintype C_X] [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    (coComplex C).dist = C.dist := by
  simp only [CSSCode.dist_def, xDist_coComplex, zDist_coComplex, min_comm]

/-- Taking the co-complex preserves `cssLocality`. -/
theorem cssLocality_coComplex [Fintype Q] [Fintype C_X] [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    cssLocality (coComplex C) = cssLocality C := by
  simp only [cssLocality, coComplex_hX, coComplex_hZ, max_comm]

end LocalityAndCoComplex

/-! ### 3. Independent Checks and Classical Local Testability -/

section ClassicalLTC

variable {E V : Type*}

/-- A binary parity-check matrix `H : Matrix E V (ZMod 2)` has *independent checks* if its rows
are linearly independent over `ZMod 2` (Section 2.2 of arXiv:2305.00689). -/
def HasIndependentChecks (H : Matrix E V (ZMod 2)) : Prop :=
  LinearIndependent (ZMod 2) H.row

/-- Independent checks is equivalent to injectivity of left vector-matrix multiplication
`vecMul`. -/
theorem hasIndependentChecks_iff_injective_vecMul [Fintype E] (H : Matrix E V (ZMod 2)) :
    HasIndependentChecks H ↔ Function.Injective (fun c : E → ZMod 2 ↦ c ᵥ* H) := by
  rw [HasIndependentChecks, Fintype.linearIndependent_iff]
  constructor
  · intro hli c₁ c₂ hEq
    have hEq' : c₁ ᵥ* H = c₂ ᵥ* H := hEq
    have hdiff : (c₁ - c₂) ᵥ* H = 0 := by
      rw [Matrix.sub_vecMul, hEq', sub_self]
    have hsum : ∑ e : E, (c₁ - c₂) e • H.row e = 0 := by
      ext v
      simpa [Matrix.vecMul, dotProduct, Matrix.row_apply] using congrFun hdiff v
    ext e
    have h0 := hli (c₁ - c₂) hsum e
    exact sub_eq_zero.mp h0
  · intro hinj c hsum e
    have hvm : c ᵥ* H = 0 ᵥ* H := by
      ext v
      simpa [Matrix.vecMul, dotProduct, Matrix.row_apply] using congrFun hsum v
    exact congrFun (hinj hvm) e

/-- Independent checks is equivalent to full row rank `H.rank = Fintype.card E`. -/
theorem hasIndependentChecks_iff_rank_eq [Fintype E] [Fintype V] (H : Matrix E V (ZMod 2)) :
    HasIndependentChecks H ↔ H.rank = Fintype.card E := by
  have hgen : Module.finrank (ZMod 2) H.generatedBy = H.rank := Matrix.finrank_generatedBy H
  have hspan : H.generatedBy = Submodule.span (ZMod 2) (Set.range H.row) := by
    ext v
    rw [Matrix.mem_generatedBy_iff, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a, ?_⟩
      ext j
      simp [Matrix.vecMul, dotProduct, Matrix.row_apply]
    · rintro ⟨a, rfl⟩
      refine ⟨a, ?_⟩
      ext j
      simp [Matrix.vecMul, dotProduct, Matrix.row_apply]
  rw [HasIndependentChecks]
  constructor
  · intro hli
    rw [← hgen, hspan, finrank_span_eq_card hli]
  · intro hrank
    have hcard : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range H.row)) =
        Fintype.card E := by
      rw [← hspan, hgen, hrank]
    exact linearIndependent_iff_card_eq_finrank_span.mpr (by
      rw [Set.finrank]
      exact hcard.symm)

/-- Independent checks is equivalent to surjectivity of `H.mulVec` (Section 2.2 of
arXiv:2305.00689). -/
theorem hasIndependentChecks_iff_surjective_mulVec [Finite E] [Fintype V]
    (H : Matrix E V (ZMod 2)) :
    HasIndependentChecks H ↔ Function.Surjective H.mulVec := by
  let _ := Fintype.ofFinite E
  rw [hasIndependentChecks_iff_rank_eq]
  have hlin : H.rank = Module.finrank (ZMod 2) (LinearMap.range H.mulVecLin) := rfl
  constructor
  · intro hrank
    have htop : LinearMap.range H.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [← hlin, hrank, Module.finrank_pi])
    exact LinearMap.range_eq_top.mp htop
  · intro hsurj
    rw [hlin, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi]

/-- Independent checks implies `Fintype.card E ≤ Fintype.card V`. -/
theorem HasIndependentChecks.card_le [Fintype E] [Fintype V] {H : Matrix E V (ZMod 2)}
    (hH : HasIndependentChecks H) :
    Fintype.card E ≤ Fintype.card V := by
  rw [hasIndependentChecks_iff_rank_eq] at hH
  exact hH ▸ Matrix.rank_le_card_width H

/-- Independent checks gives surjectivity of `H.mulVec`. -/
theorem HasIndependentChecks.surjective_mulVec [Finite E] [Fintype V] {H : Matrix E V (ZMod 2)}
    (hH : HasIndependentChecks H) :
    Function.Surjective H.mulVec :=
  (hasIndependentChecks_iff_surjective_mulVec H).mp hH

/-- Independent checks implies `Hᵀ.mulVec` is injective. -/
theorem HasIndependentChecks.injective_transpose_mulVec [Fintype E] {H : Matrix E V (ZMod 2)}
    (hH : HasIndependentChecks H) :
    Function.Injective Hᵀ.mulVec := by
  intro c₁ c₂ hEq
  apply (hasIndependentChecks_iff_injective_vecMul H).mp hH
  simpa only [Matrix.mulVec_transpose] using hEq

/-- Dimension of the kernel of a full-row-rank parity-check matrix is `|V| - |E|`. -/
theorem HasIndependentChecks.finrank_checkedBy [Fintype E] [Fintype V] {H : Matrix E V (ZMod 2)}
    (hH : HasIndependentChecks H) :
    Module.finrank (ZMod 2) H.checkedBy = Fintype.card V - Fintype.card E := by
  rw [Matrix.finrank_checkedBy, (hasIndependentChecks_iff_rank_eq H).mp hH]

/-- A binary parity-check matrix `H : Matrix E V (ZMod 2)` defines a classical locally testable
code (LTC) with soundness `ρ : ℝ` if for every word `x : V → ZMod 2`,
`|H *ᵥ x| / |E| ≥ ρ * d(x, ker H) / |V|` (Section 2.2 of arXiv:2305.00689). -/
def IsClassicalLTC [Fintype E] [Fintype V] (H : Matrix E V (ZMod 2)) (ρ : ℝ) : Prop :=
  ∀ x : V → ZMod 2,
    ρ * ((hammingDistInf x (H.checkedBy : Set (V → ZMod 2)) : ℝ) / (Fintype.card V : ℝ)) ≤
      (hammingNorm (H *ᵥ x) : ℝ) / (Fintype.card E : ℝ)

/-- Pointwise characterization of `IsClassicalLTC`. -/
theorem isClassicalLTC_iff [Fintype E] [Fintype V] (H : Matrix E V (ZMod 2)) (ρ : ℝ) :
    IsClassicalLTC H ρ ↔
      ∀ x : V → ZMod 2,
        ρ * ((hammingDistInf x (H.checkedBy : Set (V → ZMod 2)) : ℝ) / (Fintype.card V : ℝ)) ≤
          (hammingNorm (H *ᵥ x) : ℝ) / (Fintype.card E : ℝ) := by rfl

/-- Antitonicity of classical LTC soundness: decreasing `ρ` preserves `IsClassicalLTC`. -/
theorem IsClassicalLTC.anti [Fintype E] [Fintype V] {H : Matrix E V (ZMod 2)} {ρ ρ' : ℝ}
    (h : IsClassicalLTC H ρ) (hρ : ρ' ≤ ρ) : IsClassicalLTC H ρ' := by
  intro x
  have hnn : 0 ≤ (hammingDistInf x (H.checkedBy : Set (V → ZMod 2)) : ℝ) /
      (Fintype.card V : ℝ) := by
    positivity
  exact (mul_le_mul_of_nonneg_right hρ hnn).trans (h x)

/-- Every parity-check matrix is classically locally testable for any nonpositive soundness
`ρ ≤ 0`. -/
theorem isClassicalLTC_of_nonpos [Fintype E] [Fintype V] (H : Matrix E V (ZMod 2)) {ρ : ℝ}
    (hρ : ρ ≤ 0) : IsClassicalLTC H ρ := by
  intro x
  have h1 : ρ * ((hammingDistInf x (H.checkedBy : Set (V → ZMod 2)) : ℝ) /
      (Fintype.card V : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hρ (by positivity)
  exact h1.trans (by positivity)

/-- Point-to-kernel distance is invariant under adding a codeword `c ∈ H.checkedBy`
(observation at Section 3 of arXiv:2305.00689). -/
theorem hammingDistInf_checkedBy_add [Fintype V] (H : Matrix E V (ZMod 2))
    (x : V → ZMod 2) {c : V → ZMod 2} (hc : c ∈ H.checkedBy) :
    hammingDistInf (x + c) (H.checkedBy : Set (V → ZMod 2)) =
      hammingDistInf x (H.checkedBy : Set (V → ZMod 2)) := by
  have hne : (H.checkedBy : Set (V → ZMod 2)).Nonempty := ⟨0, H.checkedBy.zero_mem⟩
  apply le_antisymm
  · obtain ⟨w, hw, hweq⟩ := exists_mem_hammingDist_eq_hammingDistInf x hne
    have hwc : w + c ∈ (H.checkedBy : Set (V → ZMod 2)) := H.checkedBy.add_mem hw hc
    calc hammingDistInf (x + c) (H.checkedBy : Set (V → ZMod 2))
        ≤ hammingDist (x + c) (w + c) := hammingDistInf_le hwc
      _ = hammingDist x w := by
          rw [hammingDist_eq_hammingNorm_add, hammingDist_eq_hammingNorm_add]
          congr 1
          calc (x + c) + (w + c) = (x + w) + (c + c) := by abel
            _ = x + w := by rw [fun_zmod2_add_self, add_zero]
      _ = hammingDistInf x (H.checkedBy : Set (V → ZMod 2)) := hweq
  · obtain ⟨w, hw, hweq⟩ := exists_mem_hammingDist_eq_hammingDistInf (x + c) hne
    have hwc : w + c ∈ (H.checkedBy : Set (V → ZMod 2)) := H.checkedBy.add_mem hw hc
    calc hammingDistInf x (H.checkedBy : Set (V → ZMod 2))
        ≤ hammingDist x (w + c) := hammingDistInf_le hwc
      _ = hammingDist (x + c) w := by
          rw [hammingDist_eq_hammingNorm_add, hammingDist_eq_hammingNorm_add]
          congr 1
          abel
      _ = hammingDistInf (x + c) (H.checkedBy : Set (V → ZMod 2)) := hweq

/-- Point-to-kernel distance is bounded above by the Hamming weight of `x`. -/
theorem hammingDistInf_checkedBy_le_hammingNorm [Fintype V] (H : Matrix E V (ZMod 2))
    (x : V → ZMod 2) :
    hammingDistInf x (H.checkedBy : Set (V → ZMod 2)) ≤ hammingNorm x := by
  simpa only [hammingDist_zero_right] using
    hammingDistInf_le (y := x) (C := (H.checkedBy : Set (V → ZMod 2))) H.checkedBy.zero_mem

/-- For any word `x`, there exists a codeword `z ∈ H.checkedBy` achieving
`|x + z| = d(x, ker H)`. -/
theorem exists_mem_checkedBy_hammingNorm_add_eq [Fintype V] (H : Matrix E V (ZMod 2))
    (x : V → ZMod 2) :
    ∃ z ∈ H.checkedBy, hammingNorm (x + z) = hammingDistInf x (H.checkedBy : Set (V → ZMod 2)) := by
  obtain ⟨z, hz, heq⟩ := exists_mem_hammingDist_eq_hammingDistInf x
    (C := (H.checkedBy : Set (V → ZMod 2))) ⟨0, H.checkedBy.zero_mem⟩
  exact ⟨z, hz, by rwa [← hammingDist_eq_hammingNorm_add]⟩

/-- Multiplicative form of classical LTC soundness: when `0 < |E|`,
`(|E| * ρ / |V|) * d(x, ker H) ≤ |H *ᵥ x|`. -/
theorem IsClassicalLTC.mul_le_hammingNorm [Fintype E] [Fintype V] {H : Matrix E V (ZMod 2)}
    {ρ : ℝ} (h : IsClassicalLTC H ρ) [Nonempty E] (x : V → ZMod 2) :
    ((Fintype.card E : ℝ) * ρ / (Fintype.card V : ℝ)) *
      (hammingDistInf x (H.checkedBy : Set (V → ZMod 2)) : ℝ) ≤
      (hammingNorm (H *ᵥ x) : ℝ) := by
  have hE : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  have hx := h x
  rw [le_div_iff₀ hE] at hx
  linarith [show ((Fintype.card E : ℝ) * ρ / (Fintype.card V : ℝ)) *
      (hammingDistInf x (H.checkedBy : Set (V → ZMod 2)) : ℝ) =
      ρ * ((hammingDistInf x (H.checkedBy : Set (V → ZMod 2)) : ℝ) / (Fintype.card V : ℝ)) *
        (Fintype.card E : ℝ) by ring]

end ClassicalLTC

/-! ### 4. Distance Balancing Chain Complex (Figure 1) -/

section DistanceBalancing

variable {Q C_X C_Z E V : Type*}

/-- The `X`-check matrix $\partial_1 = \begin{pmatrix} H_X \otimes I_V & I_{C_X} \otimes H^T
\end{pmatrix}$ of the distance-balanced CSS code (Figure 1 of arXiv:2305.00689). -/
def dbHX [DecidableEq C_X] [DecidableEq V] (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) :
    Matrix (C_X × V) ((Q × V) ⊕ (C_X × E)) (ZMod 2) :=
  Matrix.of fun r c ↦ match c with
    | .inl (q, v') => if r.2 = v' then C.hX r.1 q else 0
    | .inr (j', e) => if r.1 = j' then H e r.2 else 0

/-- The `Z`-check matrix $\partial_2^T = \begin{pmatrix} H_Z \otimes I_V & 0 \\
I_Q \otimes H & H_X^T \otimes I_E \end{pmatrix}$ of the distance-balanced CSS code
(Figure 1 of arXiv:2305.00689). -/
def dbHZ [DecidableEq Q] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) :
    Matrix ((C_Z × V) ⊕ (Q × E)) ((Q × V) ⊕ (C_X × E)) (ZMod 2) :=
  Matrix.of fun r c ↦ match r, c with
    | .inl (k, v), .inl (q, v') => if v = v' then C.hZ k q else 0
    | .inl _, .inr _ => 0
    | .inr (q, e), .inl (q', v') => if q = q' then H e v' else 0
    | .inr (q, e), .inr (j', e') => if e = e' then C.hX j' q else 0

/-- The third boundary map $\partial_3 : C_3 \to C_2$ of the 4-term homological product chain
complex $C \times R^*$ (Figure 1 of arXiv:2305.00689). -/
def dbPartial3 [DecidableEq C_Z] [DecidableEq E]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) :
    Matrix ((C_Z × V) ⊕ (Q × E)) (C_Z × E) (ZMod 2) :=
  Matrix.of fun r c ↦ match r with
    | .inl (k, v) => if k = c.1 then H c.2 v else 0
    | .inr (q, e) => if e = c.2 then C.hZ c.1 q else 0

/-- The distance-balanced CSS code $C' = (C_2 \xrightarrow{\partial_2} C_1 \xrightarrow{\partial_1}
C_0)$ extracted from the homological product $C \times R^*$ (Section 2.3 of arXiv:2305.00689). -/
def distanceBalanced [DecidableEq Q] [DecidableEq C_X] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) :
    CSSCode ((Q × V) ⊕ (C_X × E)) (C_X × V) ((C_Z × V) ⊕ (Q × E)) where
  hX := dbHX C H
  hZ := dbHZ C H

@[simp]
theorem distanceBalanced_hX [DecidableEq Q] [DecidableEq C_X] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) :
    (distanceBalanced C H).hX = dbHX C H := by rfl

@[simp]
theorem distanceBalanced_hZ [DecidableEq Q] [DecidableEq C_X] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) :
    (distanceBalanced C H).hZ = dbHZ C H := by rfl

@[simp]
theorem dbHX_apply_inl [DecidableEq C_X] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) (j : C_X) (v : V) (q : Q) (v' : V) :
    dbHX C H (j, v) (.inl (q, v')) = if v = v' then C.hX j q else 0 := by rfl

@[simp]
theorem dbHX_apply_inr [DecidableEq C_X] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) (j : C_X) (v : V) (j' : C_X) (e : E) :
    dbHX C H (j, v) (.inr (j', e)) = if j = j' then H e v else 0 := by rfl

@[simp]
theorem dbHZ_apply_inl_inl [DecidableEq Q] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) (k : C_Z) (v : V) (q : Q) (v' : V) :
    dbHZ C H (.inl (k, v)) (.inl (q, v')) = if v = v' then C.hZ k q else 0 := by rfl

@[simp]
theorem dbHZ_apply_inl_inr [DecidableEq Q] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) (k : C_Z) (v : V) (j' : C_X) (e : E) :
    dbHZ C H (.inl (k, v)) (.inr (j', e)) = 0 := by rfl

@[simp]
theorem dbHZ_apply_inr_inl [DecidableEq Q] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) (q : Q) (e : E) (q' : Q) (v' : V) :
    dbHZ C H (.inr (q, e)) (.inl (q', v')) = if q = q' then H e v' else 0 := by rfl

@[simp]
theorem dbHZ_apply_inr_inr [DecidableEq Q] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) (q : Q) (e : E) (j' : C_X) (e' : E) :
    dbHZ C H (.inr (q, e)) (.inr (j', e')) = if e = e' then C.hX j' q else 0 := by rfl

/-- Evaluation of $\partial_1 (x)$ on coordinates `(j, v) : C_X × V`. -/
theorem dbHX_mulVec_apply [Fintype Q] [Fintype C_X] [Fintype E] [Fintype V]
    [DecidableEq C_X] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2))
    (α : Q × V → ZMod 2) (β : C_X × E → ZMod 2) (j : C_X) (v : V) :
    (dbHX C H *ᵥ Sum.elim α β) (j, v) =
      (C.hX *ᵥ fun q ↦ α (q, v)) j + (Hᵀ *ᵥ fun e ↦ β (j, e)) v := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type, dbHX_apply_inl, dbHX_apply_inr, Matrix.transpose_apply]
  congr 1
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp

/-- Evaluation of $\partial_1^T (\gamma)$ on left coordinates `.inl (q, v)`. -/
theorem dbHX_transpose_mulVec_inl [Fintype C_X] [Fintype V]
    [DecidableEq C_X] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2))
    (γ : C_X × V → ZMod 2) (q : Q) (v : V) :
    ((dbHX C H)ᵀ *ᵥ γ) (.inl (q, v)) = (C.hXᵀ *ᵥ fun j ↦ γ (j, v)) q := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
    dbHX_apply_inl]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Evaluation of $\partial_1^T (\gamma)$ on right coordinates `.inr (j, e)`. -/
theorem dbHX_transpose_mulVec_inr [Fintype C_X] [Fintype V]
    [DecidableEq C_X] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2))
    (γ : C_X × V → ZMod 2) (j : C_X) (e : E) :
    ((dbHX C H)ᵀ *ᵥ γ) (.inr (j, e)) = (H *ᵥ fun v ↦ γ (j, v)) e := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
    dbHX_apply_inr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp

/-- Evaluation of $\partial_2^T (\alpha, \beta)$ on left coordinates `.inl (k, v)`. -/
theorem dbHZ_mulVec_inl [Fintype Q] [Fintype C_X] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2))
    (α : Q × V → ZMod 2) (β : C_X × E → ZMod 2) (k : C_Z) (v : V) :
    (dbHZ C H *ᵥ Sum.elim α β) (.inl (k, v)) = (C.hZ *ᵥ fun q ↦ α (q, v)) k := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type, dbHZ_apply_inl_inl, dbHZ_apply_inl_inr, zero_mul,
    Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp

/-- Evaluation of $\partial_2^T (\alpha, \beta)$ on right coordinates `.inr (q, e)`. -/
theorem dbHZ_mulVec_inr [Fintype Q] [Fintype C_X] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2))
    (α : Q × V → ZMod 2) (β : C_X × E → ZMod 2) (q : Q) (e : E) :
    (dbHZ C H *ᵥ Sum.elim α β) (.inr (q, e)) =
      (H *ᵥ fun v ↦ α (q, v)) e + (C.hXᵀ *ᵥ fun j ↦ β (j, e)) q := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type, dbHZ_apply_inr_inl, dbHZ_apply_inr_inr, Matrix.transpose_apply]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp

/-- Evaluation of $\partial_2 (a, b)$ on left coordinates `.inl (q, v)`. -/
theorem dbHZ_transpose_mulVec_inl [Fintype Q] [Fintype C_Z] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2))
    (a : C_Z × V → ZMod 2) (b : Q × E → ZMod 2) (q : Q) (v : V) :
    ((dbHZ C H)ᵀ *ᵥ Sum.elim a b) (.inl (q, v)) =
      (C.hZᵀ *ᵥ fun k ↦ a (k, v)) q + (Hᵀ *ᵥ fun e ↦ b (q, e)) v := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, dbHZ_apply_inl_inl, dbHZ_apply_inr_inl]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp

/-- Evaluation of $\partial_2 (a, b)$ on right coordinates `.inr (j, e)`. -/
theorem dbHZ_transpose_mulVec_inr [Fintype Q] [Fintype C_Z] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2))
    (a : C_Z × V → ZMod 2) (b : Q × E → ZMod 2) (j : C_X) (e : E) :
    ((dbHZ C H)ᵀ *ᵥ Sum.elim a b) (.inr (j, e)) = (C.hX *ᵥ fun q ↦ b (q, e)) j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, dbHZ_apply_inl_inr, dbHZ_apply_inr_inr,
    zero_mul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp

/-- Chain complex identity $\partial_1 \partial_2 = 0$: if `C.Commutes`, then the distance-balanced
code `(distanceBalanced C H)` is a valid commuting CSS code. -/
theorem distanceBalanced_commutes [Fintype Q] [Fintype C_X] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq C_X] [DecidableEq E] [DecidableEq V]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes) (H : Matrix E V (ZMod 2)) :
    (distanceBalanced C H).Commutes := by
  rw [CSSCode.commutes_iff, distanceBalanced_hX, distanceBalanced_hZ]
  ext ⟨j, v⟩ (⟨k, v'⟩ | ⟨q', e'⟩)
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, dbHX_apply_inl, dbHX_apply_inr, dbHZ_apply_inl_inl,
      dbHZ_apply_inl_inr, mul_zero, Finset.sum_const_zero, add_zero]
    by_cases hv : v = v'
    · subst hv
      have hcomm : ∑ q : Q, C.hX j q * C.hZ k q = 0 := hC.dotProduct_row_eq_zero j k
      convert hcomm using 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp
    · refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hvw : v = w
      · subst hvw; simp [Ne.symm hv]
      · simp [hvw]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, dbHX_apply_inl, dbHX_apply_inr, dbHZ_apply_inr_inl,
      dbHZ_apply_inr_inr]
    have h1 : ∑ x : Q, ∑ y : V,
        (if v = y then C.hX j x else 0) * (if q' = x then H e' y else 0) =
        C.hX j q' * H e' v := by
      rw [Finset.sum_eq_single q']
      · rw [Finset.sum_eq_single v]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro h; exact absurd (Finset.mem_univ v) h
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ q') h
    have h2 : ∑ x : C_X, ∑ y : E,
        (if j = x then H y v else 0) * (if e' = y then C.hX x q' else 0) =
        C.hX j q' * H e' v := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single e']
        · simp [mul_comm]
        · intro y _ hy; simp [Ne.symm hy]
        · intro h; exact absurd (Finset.mem_univ e') h
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [h1, h2, zmod2_add_self]

/-- Chain complex identity $\partial_2 \partial_3 = 0$ for the 4-term homological product
$C \times R^*$ (Figure 1 of arXiv:2305.00689). -/
theorem dbPartial2_mul_dbPartial3 [Fintype Q] [Fintype C_Z] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq C_Z] [DecidableEq E] [DecidableEq V]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes) (H : Matrix E V (ZMod 2)) :
    (dbHZ C H)ᵀ * dbPartial3 C H = 0 := by
  ext (⟨q, v⟩ | ⟨j, e⟩) ⟨k, e'⟩
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, dbHZ_apply_inl_inl, dbHZ_apply_inr_inl, dbPartial3, Matrix.of_apply]
    have h1 : ∑ x : C_Z, ∑ y : V,
        (if y = v then C.hZ x q else 0) * (if x = k then H e' y else 0) =
        C.hZ k q * H e' v := by
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ v) h
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        simp [hx]
      · intro h; exact absurd (Finset.mem_univ k) h
    have h2 : ∑ x : Q, ∑ y : E,
        (if x = q then H y v else 0) * (if y = e' then C.hZ k x else 0) =
        C.hZ k q * H e' v := by
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single e']
        · simp [mul_comm]
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ e') h
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        simp [hx]
      · intro h; exact absurd (Finset.mem_univ q) h
    rw [h1, h2, zmod2_add_self]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_sum_type,
      Fintype.sum_prod_type, dbHZ_apply_inl_inr, dbHZ_apply_inr_inr, dbPartial3, Matrix.of_apply,
      zero_mul, Finset.sum_const_zero, zero_add]
    by_cases hee' : e = e'
    · subst hee'
      have hcomm : ∑ q : Q, C.hX j q * C.hZ k q = 0 := hC.dotProduct_row_eq_zero j k
      convert hcomm using 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp
    · refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : y = e
      · subst hy; simp [hee']
      · simp [hy]

private lemma hammingNorm_const_zero {ι : Type*} [Fintype ι] :
    hammingNorm (fun _ : ι ↦ (0 : ZMod 2)) = 0 :=
  hammingNorm_zero

/-- Exact row weight of `dbHX C H` at `(j, v)`. -/
theorem hammingNorm_dbHX_row [Fintype Q] [Fintype C_X] [Fintype E] [Fintype V]
    [DecidableEq C_X] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) (j : C_X) (v : V) :
    hammingNorm ((dbHX C H).row (j, v)) = hammingNorm (C.hX.row j) + hammingNorm (H.col v) := by
  classical
  rw [hammingNorm_sum_type, hammingNorm_prod_left, hammingNorm_prod_left]
  congr 1
  · simp only [Function.comp_apply, Matrix.row_apply, dbHX_apply_inl]
    have hterm : ∀ q : Q, hammingNorm (fun v' : V ↦ if v = v' then C.hX j q else 0) =
        if C.hX j q ≠ 0 then 1 else 0 := fun q ↦ by
      simp only [hammingNorm, Finset.card_filter]
      rw [Finset.sum_eq_single v]
      · simp
      · intro v' _ hv'; simp [Ne.symm hv']
      · intro h; exact absurd (Finset.mem_univ v) h
    simp_rw [hterm, ← Finset.card_filter]
    rfl
  · simp only [Function.comp_apply, Matrix.row_apply, dbHX_apply_inr]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]; rfl
    · intro j' _ hj'; simp only [Ne.symm hj', ↓reduceIte]; exact hammingNorm_const_zero
    · intro h; exact absurd (Finset.mem_univ j) h

/-- Exact column weight of `dbHX C H` at `.inl (q, v)`. -/
theorem hammingNorm_dbHX_col_inl [Fintype C_X] [Fintype V]
    [DecidableEq C_X] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) (q : Q) (v : V) :
    hammingNorm ((dbHX C H).col (.inl (q, v))) = hammingNorm (C.hX.col q) := by
  classical
  rw [hammingNorm_prod_right]
  rw [Finset.sum_eq_single v]
  · simp only [Matrix.col_apply, dbHX_apply_inl, ↓reduceIte]; rfl
  · intro v' _ hv'; simp only [Matrix.col_apply, dbHX_apply_inl, hv', ↓reduceIte]
    exact hammingNorm_const_zero
  · intro h; exact absurd (Finset.mem_univ v) h

/-- Exact column weight of `dbHX C H` at `.inr (j, e)`. -/
theorem hammingNorm_dbHX_col_inr [Fintype C_X] [Fintype V]
    [DecidableEq C_X] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) (j : C_X) (e : E) :
    hammingNorm ((dbHX C H).col (.inr (j, e))) = hammingNorm (H.row e) := by
  classical
  rw [hammingNorm_prod_left]
  rw [Finset.sum_eq_single j]
  · simp only [Matrix.col_apply, dbHX_apply_inr, ↓reduceIte]; rfl
  · intro j' _ hj'; simp only [Matrix.col_apply, dbHX_apply_inr, hj', ↓reduceIte]
    exact hammingNorm_const_zero
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Exact row weight of `dbHZ C H` at `.inl (k, v)`. -/
theorem hammingNorm_dbHZ_row_inl [Fintype Q] [Fintype C_X] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) (k : C_Z) (v : V) :
    hammingNorm ((dbHZ C H).row (.inl (k, v))) = hammingNorm (C.hZ.row k) := by
  classical
  rw [hammingNorm_sum_type]
  have hr : hammingNorm ((dbHZ C H).row (.inl (k, v)) ∘ Sum.inr) = 0 := by
    change hammingNorm (fun _ : C_X × E ↦ (0 : ZMod 2)) = 0
    exact hammingNorm_const_zero
  rw [hr, add_zero, hammingNorm_prod_right, Finset.sum_eq_single v]
  · simp only [Function.comp_apply, Matrix.row_apply, dbHZ_apply_inl_inl, ↓reduceIte]; rfl
  · intro v' _ hv'
    simp only [Function.comp_apply, Matrix.row_apply, dbHZ_apply_inl_inl, Ne.symm hv', ↓reduceIte]
    exact hammingNorm_const_zero
  · intro h; exact absurd (Finset.mem_univ v) h

/-- Exact row weight of `dbHZ C H` at `.inr (q, e)`. -/
theorem hammingNorm_dbHZ_row_inr [Fintype Q] [Fintype C_X] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) (q : Q) (e : E) :
    hammingNorm ((dbHZ C H).row (.inr (q, e))) =
      hammingNorm (H.row e) + hammingNorm (C.hX.col q) := by
  classical
  rw [hammingNorm_sum_type, hammingNorm_prod_left, hammingNorm_prod_right]
  congr 1
  · rw [Finset.sum_eq_single q]
    · simp only [Function.comp_apply, Matrix.row_apply, dbHZ_apply_inr_inl, ↓reduceIte]; rfl
    · intro q' _ hq'
      simp only [Function.comp_apply, Matrix.row_apply, dbHZ_apply_inr_inl, Ne.symm hq', ↓reduceIte]
      exact hammingNorm_const_zero
    · intro h; exact absurd (Finset.mem_univ q) h
  · rw [Finset.sum_eq_single e]
    · simp only [Function.comp_apply, Matrix.row_apply, dbHZ_apply_inr_inr, ↓reduceIte]; rfl
    · intro e' _ he'
      simp only [Function.comp_apply, Matrix.row_apply, dbHZ_apply_inr_inr, Ne.symm he', ↓reduceIte]
      exact hammingNorm_const_zero
    · intro h; exact absurd (Finset.mem_univ e) h

/-- Exact column weight of `dbHZ C H` at `.inl (q, v)`. -/
theorem hammingNorm_dbHZ_col_inl [Fintype Q] [Fintype C_Z] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) (q : Q) (v : V) :
    hammingNorm ((dbHZ C H).col (.inl (q, v))) =
      hammingNorm (C.hZ.col q) + hammingNorm (H.col v) := by
  classical
  rw [hammingNorm_sum_type, hammingNorm_prod_right, hammingNorm_prod_left]
  congr 1
  · rw [Finset.sum_eq_single v]
    · simp only [Function.comp_apply, Matrix.col_apply, dbHZ_apply_inl_inl, ↓reduceIte]; rfl
    · intro v' _ hv'
      simp only [Function.comp_apply, Matrix.col_apply, dbHZ_apply_inl_inl, hv', ↓reduceIte]
      exact hammingNorm_const_zero
    · intro h; exact absurd (Finset.mem_univ v) h
  · rw [Finset.sum_eq_single q]
    · simp only [Function.comp_apply, Matrix.col_apply, dbHZ_apply_inr_inl, ↓reduceIte]; rfl
    · intro q' _ hq'
      simp only [Function.comp_apply, Matrix.col_apply, dbHZ_apply_inr_inl, hq', ↓reduceIte]
      exact hammingNorm_const_zero
    · intro h; exact absurd (Finset.mem_univ q) h

/-- Exact column weight of `dbHZ C H` at `.inr (j, e)`. -/
theorem hammingNorm_dbHZ_col_inr [Fintype Q] [Fintype C_Z] [Fintype E] [Fintype V]
    [DecidableEq Q] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) (j : C_X) (e : E) :
    hammingNorm ((dbHZ C H).col (.inr (j, e))) = hammingNorm (C.hX.row j) := by
  classical
  rw [hammingNorm_sum_type]
  have hl : hammingNorm ((dbHZ C H).col (.inr (j, e)) ∘ Sum.inl) = 0 := by
    change hammingNorm (fun _ : C_Z × V ↦ (0 : ZMod 2)) = 0
    exact hammingNorm_const_zero
  rw [hl, zero_add, hammingNorm_prod_right, Finset.sum_eq_single e]
  · simp only [Function.comp_apply, Matrix.col_apply, dbHZ_apply_inr_inr, ↓reduceIte]; rfl
  · intro e' _ he'
    simp only [Function.comp_apply, Matrix.col_apply, dbHZ_apply_inr_inr, he', ↓reduceIte]
    exact hammingNorm_const_zero
  · intro h; exact absurd (Finset.mem_univ e) h

/-- Locality upper bound for distance balancing:
`cssLocality C' ≤ cssLocality C + classicalLocality H` (Section 2.3 of arXiv:2305.00689). -/
theorem cssLocality_distanceBalanced_le [Fintype Q] [Fintype C_X] [Fintype C_Z] [Fintype E]
    [Fintype V] [DecidableEq Q] [DecidableEq C_X] [DecidableEq E] [DecidableEq V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) :
    cssLocality (distanceBalanced C H) ≤ cssLocality C + classicalLocality H := by
  rw [cssLocality_le_iff, distanceBalanced_hX, distanceBalanced_hZ,
    classicalLocality_le_iff, classicalLocality_le_iff]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨j, v⟩
    rw [hammingNorm_dbHX_row]
    exact Nat.add_le_add (hammingNorm_hX_row_le_cssLocality C j)
      (hammingNorm_col_le_classicalLocality H v)
  · rintro (⟨q, v⟩ | ⟨j, e⟩)
    · rw [hammingNorm_dbHX_col_inl]
      exact (hammingNorm_hX_col_le_cssLocality C q).trans (Nat.le_add_right _ _)
    · rw [hammingNorm_dbHX_col_inr]
      exact (hammingNorm_row_le_classicalLocality H e).trans (Nat.le_add_left _ _)
  · rintro (⟨k, v⟩ | ⟨q, e⟩)
    · rw [hammingNorm_dbHZ_row_inl]
      exact (hammingNorm_hZ_row_le_cssLocality C k).trans (Nat.le_add_right _ _)
    · rw [hammingNorm_dbHZ_row_inr]
      rw [add_comm]
      exact Nat.add_le_add (hammingNorm_hX_col_le_cssLocality C q)
        (hammingNorm_row_le_classicalLocality H e)
  · rintro (⟨q, v⟩ | ⟨j, e⟩)
    · rw [hammingNorm_dbHZ_col_inl]
      exact Nat.add_le_add (hammingNorm_hZ_col_le_cssLocality C q)
        (hammingNorm_col_le_classicalLocality H v)
    · rw [hammingNorm_dbHZ_col_inr]
      exact (hammingNorm_hX_row_le_cssLocality C j).trans (Nat.le_add_right _ _)

/-- Locality lower bound for distance balancing when `V` is nonempty:
`cssLocality C ≤ cssLocality (distanceBalanced C H)`. -/
theorem cssLocality_le_distanceBalanced [Fintype Q] [Fintype C_X] [Fintype C_Z] [Fintype E]
    [Fintype V] [DecidableEq Q] [DecidableEq C_X] [DecidableEq E] [DecidableEq V] [Nonempty V]
    (C : CSSCode Q C_X C_Z) (H : Matrix E V (ZMod 2)) :
    cssLocality C ≤ cssLocality (distanceBalanced C H) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  rw [cssLocality_le_iff, classicalLocality_le_iff, classicalLocality_le_iff]
  refine ⟨⟨fun j ↦ ?_, fun q ↦ ?_⟩, ⟨fun k ↦ ?_, fun q ↦ ?_⟩⟩
  · have h := hammingNorm_hX_row_le_cssLocality (distanceBalanced C H) (j, v₀)
    rw [distanceBalanced_hX, hammingNorm_dbHX_row] at h
    omega
  · have h := hammingNorm_hX_col_le_cssLocality (distanceBalanced C H) (.inl (q, v₀))
    rwa [distanceBalanced_hX, hammingNorm_dbHX_col_inl] at h
  · have h := hammingNorm_hZ_row_le_cssLocality (distanceBalanced C H) (.inl (k, v₀))
    rwa [distanceBalanced_hZ, hammingNorm_dbHZ_row_inl] at h
  · have h := hammingNorm_hZ_col_le_cssLocality (distanceBalanced C H) (.inl (q, v₀))
    rw [distanceBalanced_hZ, hammingNorm_dbHZ_col_inl] at h
    omega

end DistanceBalancing

/-! ### 5. Fact 3.1: Convex-Combination Inequality and Sharpness -/

section Fact31

/-- **Fact 3.1** (`\label{fact}`, Section 3 of arXiv:2305.00689, with explicit nonnegativity
`0 ≤ lam i`): if `b i ≤ a` for all `i ∈ s`, `0 ≤ lam i` for all `i ∈ s`, and
`∑ i ∈ s, lam i = 1`, then `∑ i ∈ s, lam i * b i ≤ a`. -/
theorem fact_convex_comb {ι : Type*} (s : Finset ι) {a : ℝ} {b lam : ι → ℝ}
    (hb : ∀ i ∈ s, b i ≤ a) (hlam_nn : ∀ i ∈ s, 0 ≤ lam i) (hlam_sum : ∑ i ∈ s, lam i = 1) :
    ∑ i ∈ s, lam i * b i ≤ a := by
  calc ∑ i ∈ s, lam i * b i
      ≤ ∑ i ∈ s, lam i * a :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hb i hi) (hlam_nn i hi)
    _ = (∑ i ∈ s, lam i) * a := (Finset.sum_mul s lam a).symm
    _ = a := by rw [hlam_sum, one_mul]

/-- Two-term specialization of Fact 3.1: if `b₁ ≤ a`, `b₂ ≤ a`, and `0 ≤ t ≤ 1`,
then `t * b₁ + (1 - t) * b₂ ≤ a`. -/
theorem fact_convex_comb_two {a b₁ b₂ t : ℝ} (h₁ : b₁ ≤ a) (h₂ : b₂ ≤ a)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * b₁ + (1 - t) * b₂ ≤ a := by
  nlinarith

/-- Counterexample witnessing that the nonnegativity hypothesis `0 ≤ lam i` omitted in the literal
statement of Fact 3.1 (`main.tex:328`) is necessary: for `a = 1`, `b = ![1, 0]`, `lam = ![2, -1]`,
one has `b i ≤ a` and `∑ i, lam i = 1`, yet `a < ∑ i, lam i * b i`. -/
theorem fact_counterexample_signed_weights :
    ∃ (a : ℝ) (b lam : Fin 2 → ℝ),
      (∀ i, b i ≤ a) ∧ (∑ i, lam i = 1) ∧ a < ∑ i, lam i * b i := by
  refine ⟨1, ![1, 0], ![2, -1], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · simp [Fin.sum_univ_two]

end Fact31

end Papers.arxiv_2305_00689
