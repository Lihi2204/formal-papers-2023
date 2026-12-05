module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toniann Pitassi, Morgan Shirley, and Adi
   Shraibman, "The Strength of Equality Oracles in Communication", lipics-itcs-2023-89, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.89. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_89.Blocky
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.ENat.IInf
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finite.Basic
import Papers.lipics_itcs_2023_89.Bollobas

/-!
# Binary Gamma-2 Measure and Characterizations of Equality-Oracle Classes

This module formalizes Section 2.2 and Section 3 of Pitassi–Shirley–Shraibman (ITCS 2023):
- `gamma2B` ($\gamma_{2,B}$) and `gamma2BInf` ($\gamma_{2,B}^\infty$),
- **Lemma 15**: equivalence between `{0, 1}` matrix factorizations and rectangle decompositions,
- **Lemma 16**: monotonicity under pullbacks (deletion, duplication, permutation, zero-padding),
- **Lemma 17**: $\gamma_{2,B}(B) \le 1$ for blocky $B$, $\gamma_{2,B}(0) = 0$, and
  $\gamma_{2,B}(B) = 1$ for nonzero blocky $B$,
- **Lemma 18**: submultiplicativity
  $\gamma_{2,B}(A_1 \circ A_2) \le \gamma_{2,B}(A_1)\gamma_{2,B}(A_2)$,
- **Lemma 19**: disproof witness (`lemma19_counterexample`) showing the literal unbalanced
  subadditivity claim fails for disjoint $\{0,1\}$-matrices, alongside the valid componentwise,
  symmetric-load, and quadratic bounds used downstream,
- **Lemma 20 & Corollary 21**: $\gamma_{2,B}(J_n - I_n) = \Theta(\log n)$ (lower bound via
  Bollobás's two-families theorem; upper bound via explicit blocky bit-splitting partition) and
  $\gamma_{2,B}(J - B) \le \lceil \log_2(\min(|X|, |Y|) + 1) \rceil$ for blocky $B$,
- **Lemma 22**: $\gamma_{2,B}(A) \le \chi_1^B(A) \le (\gamma_{2,B}(A))^2$ and the
  $\gamma_{2,B}^\infty$ / $C_1^B$ twin,
- **Lemma 23, Lemma 24, Theorem 2, and Corollary 3**: full characterizations of `UP^{EQcc}`,
  `NP^{EQcc}`, `U·EQ^{cc}`, and `∃·EQ^{cc}`, proving `ClassUPEQcc = ClassUEQcc` and
  `ClassNPEQcc = ClassExistsEQcc`.
-/

public section

namespace Papers.lipics_itcs_2023_89

open Cslib Cslib.Communication

section Definitions

/-- Convert a Boolean matrix `F : X → Y → Bool` to its `{0, 1}`-valued integer matrix. -/
@[expose] def toNatMat {X Y : Type*} (F : X → Y → Bool) : X → Y → ℕ :=
  fun x y => (F x y).toNat

/-- Pointwise evaluation lemma for `toNatMat`. -/
@[simp] theorem toNatMat_apply {X Y : Type*} (F : X → Y → Bool) (x : X) (y : Y) :
    toNatMat F x y = (F x y).toNat := rfl

/-- A `{0, 1}` matrix factorization `U * Vᵀ = A` of inner dimension `K` (Section 2.2). -/
@[expose] def IsBinaryFactorization {X Y : Type*} (A : X → Y → ℕ) {K : ℕ}
    (U : X → Fin K → Bool) (V : Y → Fin K → Bool) : Prop :=
  ∀ x y, (∑ k : Fin K, (U x k && V y k).toNat) = A x y

/-- Maximum squared $\ell_2$-norm (row Hamming weight) of `U : X → Fin K → Bool`. -/
@[expose] def rowLoad {X : Type*} [Fintype X] {K : ℕ} (U : X → Fin K → Bool) : ℕ :=
  Finset.univ.sup fun x => ∑ k : Fin K, (U x k).toNat

/-- Maximum squared $\ell_2$-norm (column factor row Hamming weight) of `V : Y → Fin K → Bool`. -/
@[expose] def colLoad {Y : Type*} [Fintype Y] {K : ℕ} (V : Y → Fin K → Bool) : ℕ :=
  Finset.univ.sup fun y => ∑ k : Fin K, (V y k).toNat

/-- A combinatorial rectangle decomposition `∑_{k} (S k × T k) = A` (Lemma 15). -/
@[expose] noncomputable def IsRectDecomp {X Y : Type*} (A : X → Y → ℕ) {K : ℕ}
    (S : Fin K → Finset X) (T : Fin K → Finset Y) : Prop :=
  by classical exact ∀ x y, (∑ k : Fin K, if x ∈ S k ∧ y ∈ T k then 1 else 0) = A x y

/-- Maximum number of rectangles in `S` containing any row `x`. -/
@[expose] noncomputable def rectRowLoad {X : Type*} [Fintype X] {K : ℕ}
    (S : Fin K → Finset X) : ℕ :=
  by classical exact Finset.univ.sup fun x => (Finset.univ.filter fun k : Fin K => x ∈ S k).card

/-- Maximum number of rectangles in `T` containing any column `y`. -/
@[expose] noncomputable def rectColLoad {Y : Type*} [Fintype Y] {K : ℕ}
    (T : Fin K → Finset Y) : ℕ :=
  by classical exact Finset.univ.sup fun y => (Finset.univ.filter fun k : Fin K => y ∈ T k).card

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Every non-negative integer matrix on finite domains admits a `{0, 1}`-factorization
(into singleton rectangles with multiplicity `A x y`). -/
theorem exists_binaryFactorization (A : X → Y → ℕ) :
    ∃ (n : ℕ), ∃ (K : ℕ) (U : X → Fin K → Bool) (V : Y → Fin K → Bool),
      IsBinaryFactorization A U V ∧ rowLoad U * colLoad V ≤ n := by
  classical
  let ι := Σ p : X × Y, Fin (A p.1 p.2)
  let e := Fintype.equivFin ι
  let K := Fintype.card ι
  let U : X → Fin K → Bool := fun x k => decide ((e.symm k).1.1 = x)
  let V : Y → Fin K → Bool := fun y k => decide ((e.symm k).1.2 = y)
  refine ⟨rowLoad U * colLoad V, K, U, V, fun x y => ?_, le_rfl⟩
  have hsum : (∑ k : Fin K, (U x k && V y k).toNat) =
      ∑ q : ι, (decide (q.1.1 = x) && decide (q.1.2 = y)).toNat := by
    refine Fintype.sum_equiv e.symm _ _ fun k => rfl
  rw [hsum, Fintype.sum_sigma]
  rw [Finset.sum_eq_single (x, y)]
  · simp
  · intro p _ hne
    refine Finset.sum_eq_zero fun _ _ => ?_
    have : ¬(p.1 = x ∧ p.2 = y) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
    by_cases h1 : p.1 = x
    · have h2 : p.2 ≠ y := fun h => this ⟨h1, h⟩
      simp [h1, h2]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Squared binary $\gamma_2$ measure: minimum of `rowLoad U * colLoad V` over all `{0, 1}`
factorizations `U * Vᵀ = A`. -/
noncomputable def gamma2BSq (A : X → Y → ℕ) : ℕ :=
  by classical exact Nat.find (exists_binaryFactorization A)

/-- **Section 2.2 ($\gamma_{2,B}$)**: The binary $\gamma_2$ measure of a non-negative integer matrix
`A`, equal to the minimum of `r(U) * r(V) = √(rowLoad U * colLoad V)` over `{0, 1}` factorizations
`U * Vᵀ = A`. -/
noncomputable def gamma2B (A : X → Y → ℕ) : ℝ :=
  Real.sqrt (gamma2BSq A : ℝ)

/-- An $\infty$-approximation of a Boolean matrix `A`: `A'` is a non-negative integer matrix
vanishing on zeroes of `A` and at least `1` on ones of `A` (Section 2.2). -/
@[expose] def IsInfApprox {X Y : Type*} (A : X → Y → Bool) (A' : X → Y → ℕ) : Prop :=
  ∀ x y, (A x y = false → A' x y = 0) ∧ (A x y = true → 1 ≤ A' x y)

/-- The canonical `{0, 1}` matrix `toNatMat A` is an $\infty$-approximation of `A`. -/
theorem isInfApprox_toNatMat {X Y : Type*} (A : X → Y → Bool) :
    IsInfApprox A (toNatMat A) := by
  intro x y
  cases h : A x y <;> simp [toNatMat, h]

/-- Existence of a finite squared $\gamma_{2,B}^\infty$ value for any Boolean matrix. -/
theorem exists_gamma2BInfSq (A : X → Y → Bool) :
    ∃ n : ℕ, ∃ A' : X → Y → ℕ, IsInfApprox A A' ∧ gamma2BSq A' ≤ n :=
  ⟨gamma2BSq (toNatMat A), toNatMat A, isInfApprox_toNatMat A, le_rfl⟩

/-- Squared $\gamma_{2,B}^\infty(A)$: minimum of `gamma2BSq A'` over all `IsInfApprox A A'`. -/
noncomputable def gamma2BInfSq (A : X → Y → Bool) : ℕ :=
  by classical exact Nat.find (exists_gamma2BInfSq A)

/-- **Section 2.2 ($\gamma_{2,B}^\infty$)**: The infinity-approximate binary $\gamma_2$ measure of a
Boolean matrix `A`. -/
noncomputable def gamma2BInf (A : X → Y → Bool) : ℝ :=
  Real.sqrt (gamma2BInfSq A : ℝ)

/-- `gamma2B A` is always nonnegative. -/
theorem gamma2B_nonneg (A : X → Y → ℕ) : 0 ≤ gamma2B A :=
  Real.sqrt_nonneg _

/-- `(gamma2B A)^2 = gamma2BSq A`. -/
theorem gamma2B_sq (A : X → Y → ℕ) : (gamma2B A) ^ 2 = (gamma2BSq A : ℝ) :=
  Real.sq_sqrt (Nat.cast_nonneg _)

/-- `gamma2BInf A` is always nonnegative. -/
theorem gamma2BInf_nonneg (A : X → Y → Bool) : 0 ≤ gamma2BInf A :=
  Real.sqrt_nonneg _

/-- `(gamma2BInf A)^2 = gamma2BInfSq A`. -/
theorem gamma2BInf_sq (A : X → Y → Bool) : (gamma2BInf A) ^ 2 = (gamma2BInfSq A : ℝ) :=
  Real.sq_sqrt (Nat.cast_nonneg _)

/-- Definition unfolding lemma for `gamma2B`. -/
theorem gamma2B_eq_sqrt (A : X → Y → ℕ) : gamma2B A = Real.sqrt (gamma2BSq A : ℝ) := by
  rw [← Real.sqrt_sq (gamma2B_nonneg A), gamma2B_sq]

/-- Definition unfolding lemma for `gamma2BInf`. -/
theorem gamma2BInf_eq_sqrt (A : X → Y → Bool) : gamma2BInf A = Real.sqrt (gamma2BInfSq A : ℝ) := by
  rw [← Real.sqrt_sq (gamma2BInf_nonneg A), gamma2BInf_sq]

private theorem isRectDecomp_eq {X Y : Type*} {A : X → Y → ℕ} {K : ℕ}
    {S : Fin K → Finset X} {T : Fin K → Finset Y} (h : IsRectDecomp A S T)
    (x : X) (y : Y) [DecidablePred fun k : Fin K => x ∈ S k ∧ y ∈ T k] :
    (∑ k : Fin K, if x ∈ S k ∧ y ∈ T k then 1 else 0) = A x y := by
  convert h x y

private theorem isRectDecomp_of_forall {X Y : Type*} {A : X → Y → ℕ} {K : ℕ}
    {S : Fin K → Finset X} {T : Fin K → Finset Y}
    [∀ x y, DecidablePred fun k : Fin K => x ∈ S k ∧ y ∈ T k]
    (h : ∀ x y, (∑ k : Fin K, if x ∈ S k ∧ y ∈ T k then 1 else 0) = A x y) :
    IsRectDecomp A S T := by
  intro x y
  rw [← h x y]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hp : x ∈ S k ∧ y ∈ T k <;> simp [hp]

private theorem isRectDecomp_mem {X Y : Type*} {A : X → Y → ℕ} {K : ℕ}
    {S : Fin K → Finset X} {T : Fin K → Finset Y} (h : IsRectDecomp A S T)
    {x : X} {y : Y} {k : Fin K} (hx : x ∈ S k) (hy : y ∈ T k) : 1 ≤ A x y := by
  classical
  have hle := Finset.single_le_sum
    (f := fun k' : Fin K => if x ∈ S k' ∧ y ∈ T k' then 1 else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  rw [isRectDecomp_eq h x y] at hle
  simpa [hx, hy] using hle

private theorem isRectDecomp_ne_empty_of_pos {X Y : Type*} {A : X → Y → ℕ} {K : ℕ}
    {S : Fin K → Finset X} {T : Fin K → Finset Y} (h : IsRectDecomp A S T)
    {x : X} {y : Y} (hpos : 1 ≤ A x y) :
    ∃ k : Fin K, x ∈ S k ∧ y ∈ T k := by
  by_contra hn
  push Not at hn
  classical
  have hz : (∑ k : Fin K, if x ∈ S k ∧ y ∈ T k then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun ⟨hx, hy⟩ => absurd hy (hn k hx)
  rw [isRectDecomp_eq h x y] at hz
  omega

private theorem card_filter_congr_dec {α : Type*} (s : Finset α) (p : α → Prop)
    (d₁ d₂ : DecidablePred p) :
    (@Finset.filter α p d₁ s).card = (@Finset.filter α p d₂ s).card := by
  congr 1; ext a; simp

private theorem card_filter_le_rectRowLoad {K : ℕ} (S : Fin K → Finset X) (x : X)
    [DecidablePred fun k : Fin K => x ∈ S k] :
    (Finset.univ.filter fun k : Fin K => x ∈ S k).card ≤ rectRowLoad S := by
  unfold rectRowLoad
  refine Eq.trans_le ?_ (Finset.le_sup (Finset.mem_univ x))
  exact card_filter_congr_dec Finset.univ (fun k : Fin K => x ∈ S k) _ _

private theorem card_filter_le_rectColLoad {K : ℕ} (T : Fin K → Finset Y) (y : Y)
    [DecidablePred fun k : Fin K => y ∈ T k] :
    (Finset.univ.filter fun k : Fin K => y ∈ T k).card ≤ rectColLoad T := by
  unfold rectColLoad
  refine Eq.trans_le ?_ (Finset.le_sup (Finset.mem_univ y))
  exact card_filter_congr_dec Finset.univ (fun k : Fin K => y ∈ T k) _ _

private theorem rectRowLoad_le_iff {K : ℕ} {S : Fin K → Finset X} {n : ℕ}
    [∀ x : X, DecidablePred fun k : Fin K => x ∈ S k] :
    rectRowLoad S ≤ n ↔
      ∀ x : X, (Finset.univ.filter fun k : Fin K => x ∈ S k).card ≤ n := by
  constructor
  · intro h x; exact (card_filter_le_rectRowLoad S x).trans h
  · intro h
    unfold rectRowLoad
    refine Finset.sup_le fun x _ => ?_
    exact (card_filter_congr_dec Finset.univ (fun k : Fin K => x ∈ S k) _ _).trans_le (h x)

private theorem rectColLoad_le_iff {K : ℕ} {T : Fin K → Finset Y} {n : ℕ}
    [∀ y : Y, DecidablePred fun k : Fin K => y ∈ T k] :
    rectColLoad T ≤ n ↔
      ∀ y : Y, (Finset.univ.filter fun k : Fin K => y ∈ T k).card ≤ n := by
  constructor
  · intro h y; exact (card_filter_le_rectColLoad T y).trans h
  · intro h
    unfold rectColLoad
    refine Finset.sup_le fun y _ => ?_
    exact (card_filter_congr_dec Finset.univ (fun k : Fin K => y ∈ T k) _ _).trans_le (h y)

private theorem rectRowLoad_comap_le {X' : Type*} [Fintype X'] {K : ℕ}
    (S' : Fin K → Finset X') (S : Fin K → Finset X) (a : X' → X)
    (h : ∀ x' k, x' ∈ S' k → a x' ∈ S k) :
    rectRowLoad S' ≤ rectRowLoad S := by
  classical
  refine rectRowLoad_le_iff.mpr fun x' => ?_
  refine (Finset.card_le_card fun k hk => ?_).trans (card_filter_le_rectRowLoad S (a x'))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h x' k (Finset.mem_filter.mp hk).2⟩

private theorem rectColLoad_comap_le {Y' : Type*} [Fintype Y'] {K : ℕ}
    (T' : Fin K → Finset Y') (T : Fin K → Finset Y) (b : Y' → Y)
    (h : ∀ y' k, y' ∈ T' k → b y' ∈ T k) :
    rectColLoad T' ≤ rectColLoad T := by
  classical
  refine rectColLoad_le_iff.mpr fun y' => ?_
  refine (Finset.card_le_card fun k hk => ?_).trans (card_filter_le_rectColLoad T (b y'))
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h y' k (Finset.mem_filter.mp hk).2⟩

/-- Any `{0, 1}`-factorization upper-bounds `gamma2BSq A`. -/
theorem gamma2BSq_le_of_factorization {A : X → Y → ℕ} {K : ℕ}
    {U : X → Fin K → Bool} {V : Y → Fin K → Bool}
    (h : IsBinaryFactorization A U V) :
    gamma2BSq A ≤ rowLoad U * colLoad V := by
  classical
  exact Nat.find_min' (exists_binaryFactorization A) ⟨K, U, V, h, le_rfl⟩

/-- Any `{0, 1}`-factorization upper-bounds `gamma2B A`. -/
theorem gamma2B_le_of_factorization {A : X → Y → ℕ} {K : ℕ}
    {U : X → Fin K → Bool} {V : Y → Fin K → Bool}
    (h : IsBinaryFactorization A U V) :
    gamma2B A ≤ Real.sqrt ((rowLoad U : ℝ) * colLoad V) := by
  rw [gamma2B, ← Nat.cast_mul]
  exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (gamma2BSq_le_of_factorization h))

/-- Existence of an optimal `{0, 1}`-factorization achieving `gamma2BSq A` and `gamma2B A`. -/
theorem exists_optimal_factorization (A : X → Y → ℕ) :
    ∃ (K : ℕ) (U : X → Fin K → Bool) (V : Y → Fin K → Bool),
      IsBinaryFactorization A U V ∧ rowLoad U * colLoad V = gamma2BSq A := by
  classical
  obtain ⟨K, U, V, h, hle⟩ := Nat.find_spec (exists_binaryFactorization A)
  exact ⟨K, U, V, h, le_antisymm hle (gamma2BSq_le_of_factorization h)⟩

/-- Any $\infty$-approximation upper-bounds `gamma2BInfSq A`. -/
theorem gamma2BInfSq_le_of_approx {A : X → Y → Bool} {A' : X → Y → ℕ}
    (h : IsInfApprox A A') : gamma2BInfSq A ≤ gamma2BSq A' := by
  classical
  exact Nat.find_min' (exists_gamma2BInfSq A) ⟨A', h, le_rfl⟩

/-- Any $\infty$-approximation upper-bounds `gamma2BInf A`. -/
theorem gamma2BInf_le_of_approx {A : X → Y → Bool} {A' : X → Y → ℕ}
    (h : IsInfApprox A A') : gamma2BInf A ≤ gamma2B A' :=
  Real.sqrt_le_sqrt (Nat.cast_le.mpr (gamma2BInfSq_le_of_approx h))

/-- Existence of an optimal $\infty$-approximation achieving `gamma2BInfSq A` and `gamma2BInf A`. -/
theorem exists_optimal_infApprox (A : X → Y → Bool) :
    ∃ A' : X → Y → ℕ, IsInfApprox A A' ∧ gamma2BSq A' = gamma2BInfSq A := by
  classical
  obtain ⟨A', h, hle⟩ := Nat.find_spec (exists_gamma2BInfSq A)
  exact ⟨A', h, le_antisymm hle (gamma2BInfSq_le_of_approx h)⟩

/-- `gamma2BInf A ≤ gamma2B (toNatMat A)`. -/
theorem gamma2BInf_le_gamma2B (A : X → Y → Bool) :
    gamma2BInf A ≤ gamma2B (toNatMat A) :=
  gamma2BInf_le_of_approx (isInfApprox_toNatMat A)

end Definitions

section Lemma15To19

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Converting a `{0, 1}`-factorization to a rectangle decomposition preserves exactness and
row/column loads. -/
theorem isRectDecomp_of_factorization {A : X → Y → ℕ} {K : ℕ}
    {U : X → Fin K → Bool} {V : Y → Fin K → Bool} (h : IsBinaryFactorization A U V) :
    let S : Fin K → Finset X := fun k => Finset.univ.filter fun x => U x k = true
    let T : Fin K → Finset Y := fun k => Finset.univ.filter fun y => V y k = true
    IsRectDecomp A S T ∧ rectRowLoad S = rowLoad U ∧ rectColLoad T = colLoad V := by
  classical
  dsimp only
  refine ⟨fun x y => ?_, ?_, ?_⟩
  · rw [← h x y]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases hU : U x k <;> cases hV : V y k <;> simp [hU, hV]
  · simp only [rectRowLoad, rowLoad]
    congr 1
    ext x
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases hU : U x k <;> simp [hU]
  · simp only [rectColLoad, colLoad]
    congr 1
    ext y
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases hV : V y k <;> simp [hV]

/-- Converting a rectangle decomposition to a `{0, 1}`-factorization preserves exactness and
row/column loads. -/
theorem isBinaryFactorization_of_rectDecomp {A : X → Y → ℕ} {K : ℕ}
    {S : Fin K → Finset X} {T : Fin K → Finset Y} (h : IsRectDecomp A S T) :
    let U : X → Fin K → Bool := by classical exact fun x k => decide (x ∈ S k)
    let V : Y → Fin K → Bool := by classical exact fun y k => decide (y ∈ T k)
    IsBinaryFactorization A U V ∧ rowLoad U = rectRowLoad S ∧ colLoad V = rectColLoad T := by
  classical
  dsimp only
  refine ⟨fun x y => ?_, ?_, ?_⟩
  · rw [← h x y]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hx : x ∈ S k <;> by_cases hy : y ∈ T k <;> simp [hx, hy]
  · simp only [rowLoad, rectRowLoad]
    congr 1
    ext x
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hx : x ∈ S k <;> simp [hx]
  · simp only [colLoad, rectColLoad]
    congr 1
    ext y
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hy : y ∈ T k <;> simp [hy]

/-- **Lemma 15 (upper bound)**: any combinatorial rectangle decomposition `(S, T)` of `A` gives
`gamma2BSq A ≤ rectRowLoad S * rectColLoad T`. -/
theorem gamma2BSq_le_of_rectDecomp {A : X → Y → ℕ} {K : ℕ}
    {S : Fin K → Finset X} {T : Fin K → Finset Y} (h : IsRectDecomp A S T) :
    gamma2BSq A ≤ rectRowLoad S * rectColLoad T := by
  obtain ⟨hf, hr, hc⟩ := isBinaryFactorization_of_rectDecomp h
  simpa only [hr, hc] using gamma2BSq_le_of_factorization hf

/-- **Lemma 15 (full characterization)**: `gamma2B A` equals the minimum of
`√(rectRowLoad S * rectColLoad T)` over all combinatorial rectangle decompositions of `A`. -/
theorem lemma15_gamma2B_eq_min_rectDecomp (A : X → Y → ℕ) :
    (∀ (K : ℕ) (S : Fin K → Finset X) (T : Fin K → Finset Y),
        IsRectDecomp A S T → gamma2B A ≤ Real.sqrt ((rectRowLoad S : ℝ) * rectColLoad T)) ∧
      (∃ (K : ℕ) (S : Fin K → Finset X) (T : Fin K → Finset Y),
        IsRectDecomp A S T ∧ gamma2B A = Real.sqrt ((rectRowLoad S : ℝ) * rectColLoad T)) := by
  constructor
  · intro K S T h
    rw [gamma2B, ← Nat.cast_mul]
    exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (gamma2BSq_le_of_rectDecomp h))
  · obtain ⟨K, U, V, hfac, hopt⟩ := exists_optimal_factorization A
    obtain ⟨hrect, hr, hc⟩ := isRectDecomp_of_factorization hfac
    refine ⟨K, _, _, hrect, ?_⟩
    rw [gamma2B, ← hopt, ← hr, ← hc, Nat.cast_mul]

/-- **Lemma 16 (pullback monotonicity)**: deleting, duplicating, or permuting rows/columns does not
increase `gamma2BSq` or `gamma2B`. -/
theorem gamma2BSq_comap_le {X' Y' : Type*} [Fintype X'] [Fintype Y']
    (A : X → Y → ℕ) (a : X' → X) (b : Y' → Y) :
    gamma2BSq (fun x' y' => A (a x') (b y')) ≤ gamma2BSq A := by
  obtain ⟨K, U, V, hfac, hopt⟩ := exists_optimal_factorization A
  let U' : X' → Fin K → Bool := fun x' k => U (a x') k
  let V' : Y' → Fin K → Bool := fun y' k => V (b y') k
  have hfac' : IsBinaryFactorization (fun x' y' => A (a x') (b y')) U' V' :=
    fun x' y' => hfac (a x') (b y')
  have hr : rowLoad U' ≤ rowLoad U :=
    Finset.sup_le fun x' _ => Finset.le_sup (f := fun x => ∑ k : Fin K, (U x k).toNat)
      (Finset.mem_univ (a x'))
  have hc : colLoad V' ≤ colLoad V :=
    Finset.sup_le fun y' _ => Finset.le_sup (f := fun y => ∑ k : Fin K, (V y k).toNat)
      (Finset.mem_univ (b y'))
  exact (gamma2BSq_le_of_factorization hfac').trans
    ((Nat.mul_le_mul hr hc).trans_eq hopt)

/-- **Lemma 16 (pullback monotonicity for `gamma2B`)**. -/
theorem lemma16_gamma2B_comap_le {X' Y' : Type*} [Fintype X'] [Fintype Y']
    (A : X → Y → ℕ) (a : X' → X) (b : Y' → Y) :
    gamma2B (fun x' y' => A (a x') (b y')) ≤ gamma2B A :=
  Real.sqrt_le_sqrt (Nat.cast_le.mpr (gamma2BSq_comap_le A a b))

/-- **Lemma 16 (zero-padding invariance)**: adding all-zero rows and columns does not increase
`gamma2B`. -/
theorem lemma16_gamma2B_padZero_le {X₀ Y₀ : Type*} [Fintype X₀] [Fintype Y₀]
    (A : X → Y → ℕ) :
    gamma2B (fun (p : X ⊕ X₀) (q : Y ⊕ Y₀) =>
      match p, q with
      | Sum.inl x, Sum.inl y => A x y
      | _, _ => 0) ≤ gamma2B A := by
  obtain ⟨K, U, V, hfac, hopt⟩ := exists_optimal_factorization A
  let U' : X ⊕ X₀ → Fin K → Bool :=
    fun p k => match p with | Sum.inl x => U x k | Sum.inr _ => false
  let V' : Y ⊕ Y₀ → Fin K → Bool :=
    fun q k => match q with | Sum.inl y => V y k | Sum.inr _ => false
  have hfac' : IsBinaryFactorization
      (fun (p : X ⊕ X₀) (q : Y ⊕ Y₀) =>
        match p, q with | Sum.inl x, Sum.inl y => A x y | _, _ => 0) U' V' := by
    intro p q
    cases p <;> cases q
    · exact hfac _ _
    · exact Finset.sum_eq_zero fun _ _ => by simp [V']
    · exact Finset.sum_eq_zero fun _ _ => by simp [U']
    · exact Finset.sum_eq_zero fun _ _ => by simp [U']
  have hr : rowLoad U' ≤ rowLoad U := by
    refine Finset.sup_le fun p _ => ?_
    cases p with
    | inl x =>
        exact Finset.le_sup (f := fun x => ∑ k : Fin K, (U x k).toNat) (Finset.mem_univ x)
    | inr _ => simp [U']
  have hc : colLoad V' ≤ colLoad V := by
    refine Finset.sup_le fun q _ => ?_
    cases q with
    | inl y =>
        exact Finset.le_sup (f := fun y => ∑ k : Fin K, (V y k).toNat) (Finset.mem_univ y)
    | inr _ => simp [V']
  refine Real.sqrt_le_sqrt (Nat.cast_le.mpr ?_)
  exact (gamma2BSq_le_of_factorization hfac').trans ((Nat.mul_le_mul hr hc).trans_eq hopt)

/-- Every blocky matrix admits a rectangle decomposition with row load `≤ 1` and column load `≤ 1`.
-/
theorem exists_rectDecomp_le_one_of_isBlocky {B : X → Y → Bool} (hB : IsBlocky B) :
    ∃ (K : ℕ) (S : Fin K → Finset X) (T : Fin K → Finset Y),
      IsRectDecomp (toNatMat B) S T ∧ rectRowLoad S ≤ 1 ∧ rectColLoad T ≤ 1 := by
  classical
  obtain ⟨K, Sset, Tset, hdisj, hiff⟩ := isBlocky_iff_fin_disjoint_rectangles.mp hB
  let S : Fin K → Finset X := fun k => Finset.univ.filter fun x => x ∈ Sset k
  let T : Fin K → Finset Y := fun k => Finset.univ.filter fun y => y ∈ Tset k
  have hS_disj : ∀ k₁ k₂ x, x ∈ S k₁ → x ∈ S k₂ → k₁ = k₂ := fun k₁ k₂ x h1 h2 => by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne).1 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hT_disj : ∀ k₁ k₂ y, y ∈ T k₁ → y ∈ T k₂ → k₁ = k₂ := fun k₁ k₂ y h1 h2 => by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne).2 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  refine ⟨K, S, T, fun x y => ?_, ?_, ?_⟩
  · cases hBxy : B x y
    · have hf : toNatMat B x y = 0 := by simp [toNatMat, hBxy]
      rw [hf]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hn : ¬(x ∈ S k ∧ y ∈ T k) := fun ⟨hx, hy⟩ => by
        have ht : B x y = true := (hiff x y).mpr ⟨k, (Finset.mem_filter.mp hx).2,
          (Finset.mem_filter.mp hy).2⟩
        simp [hBxy] at ht
      simp [hn]
    · have ht : toNatMat B x y = 1 := by simp [toNatMat, hBxy]
      rw [ht]
      obtain ⟨k₀, hx0, hy0⟩ := (hiff x y).mp hBxy
      rw [Finset.sum_eq_single k₀]
      · simp [S, T, hx0, hy0]
      · intro k _ hne
        have hn : ¬(x ∈ S k ∧ y ∈ T k) := fun ⟨hx, _⟩ =>
          hne (hS_disj k k₀ x hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩))
        simp [hn]
      · exact fun h => absurd (Finset.mem_univ _) h
  · refine Finset.sup_le fun x _ => Finset.card_le_one.mpr fun k₁ h1 k₂ h2 => ?_
    exact hS_disj k₁ k₂ x (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  · refine Finset.sup_le fun y _ => Finset.card_le_one.mpr fun k₁ h1 k₂ h2 => ?_
    exact hT_disj k₁ k₂ y (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2

/-- **Lemma 17 (upper bound)**: every blocky matrix has `gamma2B (toNatMat B) ≤ 1`. -/
theorem gamma2B_le_one_of_isBlocky {B : X → Y → Bool} (hB : IsBlocky B) :
    gamma2B (toNatMat B) ≤ 1 := by
  obtain ⟨K, S, T, hdec, hr, hc⟩ := exists_rectDecomp_le_one_of_isBlocky hB
  have hsq : gamma2BSq (toNatMat B) ≤ 1 :=
    (gamma2BSq_le_of_rectDecomp hdec).trans (by simpa using Nat.mul_le_mul hr hc)
  calc gamma2B (toNatMat B)
      = Real.sqrt (gamma2BSq (toNatMat B) : ℝ) := rfl
    _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by exact_mod_cast hsq)
    _ = 1 := Real.sqrt_one

/-- **Lemma 17 edge case**: the all-zero matrix is blocky and has `gamma2B 0 = 0` (not `1`). -/
theorem gamma2B_zero_eq_zero :
    gamma2B (fun (_ : X) (_ : Y) => (0 : ℕ)) = 0 := by
  let U0 : X → Fin 0 → Bool := fun _ k => k.elim0
  let V0 : Y → Fin 0 → Bool := fun _ k => k.elim0
  have hfac : IsBinaryFactorization (fun (_ : X) (_ : Y) => 0) U0 V0 := fun _ _ => by simp
  have hle : gamma2BSq (fun (_ : X) (_ : Y) => 0) ≤ rowLoad U0 * colLoad V0 :=
    gamma2BSq_le_of_factorization hfac
  have hr0 : rowLoad U0 = 0 := by simp [rowLoad]
  have hc0 : colLoad V0 = 0 := by simp [colLoad]
  rw [hr0, hc0, mul_zero] at hle
  have h0 : gamma2BSq (fun (_ : X) (_ : Y) => 0) = 0 := Nat.le_zero.mp hle
  simp [gamma2B, h0]

/-- **Lemma 17 (sharp version)**: every *nonzero* blocky matrix `B` has `gamma2B (toNatMat B) = 1`.
-/
theorem lemma17_gamma2B_eq_one_of_isBlocky_ne_zero {B : X → Y → Bool} (hB : IsBlocky B)
    (hne : ∃ x y, B x y = true) : gamma2B (toNatMat B) = 1 := by
  refine le_antisymm (gamma2B_le_one_of_isBlocky hB) ?_
  obtain ⟨x₀, y₀, hxy⟩ := hne
  obtain ⟨K, U, V, hfac, hopt⟩ := exists_optimal_factorization (toNatMat B)
  have hsum : (∑ k : Fin K, (U x₀ k && V y₀ k).toNat) = 1 := by
    simpa [toNatMat, hxy] using hfac x₀ y₀
  have hex : ∃ k : Fin K, U x₀ k = true ∧ V y₀ k = true := by
    by_contra hn
    push Not at hn
    have hz : ∀ k : Fin K, (U x₀ k && V y₀ k).toNat = 0 := fun k => by
      cases hU : U x₀ k <;> cases hV : V y₀ k <;> simp_all
    simp [hz] at hsum
  obtain ⟨k₀, hU0, hV0⟩ := hex
  have hr1 : 1 ≤ rowLoad U := by
    have h1 : 1 ≤ ∑ k : Fin K, (U x₀ k).toNat := by
      have := Finset.single_le_sum (f := fun k => (U x₀ k).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k₀)
      simpa [hU0] using this
    exact h1.trans (Finset.le_sup (f := fun x => ∑ k : Fin K, (U x k).toNat) (Finset.mem_univ x₀))
  have hc1 : 1 ≤ colLoad V := by
    have h1 : 1 ≤ ∑ k : Fin K, (V y₀ k).toNat := by
      have := Finset.single_le_sum (f := fun k => (V y₀ k).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k₀)
      simpa [hV0] using this
    exact h1.trans (Finset.le_sup (f := fun y => ∑ k : Fin K, (V y k).toNat) (Finset.mem_univ y₀))
  have hsq : 1 ≤ gamma2BSq (toNatMat B) := by
    rw [← hopt]
    exact Nat.mul_le_mul hr1 hc1
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (gamma2BSq (toNatMat B) : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hsq)
    _ = gamma2B (toNatMat B) := rfl

/-- Componentwise rectangle decomposition of the entrywise product `A₁ * A₂` multiplies row loads
and column loads. -/
theorem isRectDecomp_mul {A₁ A₂ : X → Y → ℕ} {K₁ K₂ : ℕ}
    {S₁ : Fin K₁ → Finset X} {T₁ : Fin K₁ → Finset Y}
    {S₂ : Fin K₂ → Finset X} {T₂ : Fin K₂ → Finset Y}
    (h₁ : IsRectDecomp A₁ S₁ T₁) (h₂ : IsRectDecomp A₂ S₂ T₂) :
    let e := (finProdFinEquiv (m := K₁) (n := K₂)).symm
    let S : Fin (K₁ * K₂) → Finset X := by classical exact fun k => S₁ (e k).1 ∩ S₂ (e k).2
    let T : Fin (K₁ * K₂) → Finset Y := by classical exact fun k => T₁ (e k).1 ∩ T₂ (e k).2
    IsRectDecomp (fun x y => A₁ x y * A₂ x y) S T ∧
      rectRowLoad S ≤ rectRowLoad S₁ * rectRowLoad S₂ ∧
      rectColLoad T ≤ rectColLoad T₁ * rectColLoad T₂ := by
  classical
  dsimp only
  let e := (finProdFinEquiv (m := K₁) (n := K₂)).symm
  let S : Fin (K₁ * K₂) → Finset X := fun k => S₁ (e k).1 ∩ S₂ (e k).2
  let T : Fin (K₁ * K₂) → Finset Y := fun k => T₁ (e k).1 ∩ T₂ (e k).2
  refine ⟨fun x y => ?_, ?_, ?_⟩
  · have hsum : (∑ k : Fin (K₁ * K₂), if x ∈ S k ∧ y ∈ T k then 1 else 0) =
        ∑ p : Fin K₁ × Fin K₂,
          (if x ∈ S₁ p.1 ∧ y ∈ T₁ p.1 then 1 else 0) *
            (if x ∈ S₂ p.2 ∧ y ∈ T₂ p.2 then 1 else 0) := by
      refine Fintype.sum_equiv e _ _ fun k => ?_
      simp only [S, T, Finset.mem_inter]
      by_cases h1 : x ∈ S₁ (e k).1 <;> by_cases h2 : x ∈ S₂ (e k).2 <;>
        by_cases h3 : y ∈ T₁ (e k).1 <;> by_cases h4 : y ∈ T₂ (e k).2 <;> simp [h1, h2, h3, h4]
    rw [hsum, Fintype.sum_prod_type]
    have hfac : (∑ i : Fin K₁, ∑ j : Fin K₂,
        (if x ∈ S₁ i ∧ y ∈ T₁ i then 1 else 0) * (if x ∈ S₂ j ∧ y ∈ T₂ j then 1 else 0)) =
        (∑ i : Fin K₁, if x ∈ S₁ i ∧ y ∈ T₁ i then 1 else 0) *
          (∑ j : Fin K₂, if x ∈ S₂ j ∧ y ∈ T₂ j then 1 else 0) :=
      (Finset.sum_mul_sum _ _ _ _).symm
    rw [hfac, h₁ x y, h₂ x y]
  · refine Finset.sup_le fun x _ => ?_
    have hcard : (Finset.univ.filter fun k : Fin (K₁ * K₂) => x ∈ S k).card =
        (Finset.univ.filter fun k₁ : Fin K₁ => x ∈ S₁ k₁).card *
          (Finset.univ.filter fun k₂ : Fin K₂ => x ∈ S₂ k₂).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.sum_mul_sum]
      have hprod : (∑ k : Fin (K₁ * K₂), if x ∈ S k then 1 else 0) =
          ∑ p : Fin K₁ × Fin K₂,
            (if x ∈ S₁ p.1 then 1 else 0) * (if x ∈ S₂ p.2 then 1 else 0) := by
        refine Fintype.sum_equiv e _ _ fun k => ?_
        simp only [S, Finset.mem_inter]
        by_cases h1 : x ∈ S₁ (e k).1 <;> by_cases h2 : x ∈ S₂ (e k).2 <;> simp [h1, h2]
      rw [hprod, Fintype.sum_prod_type]
    rw [hcard]
    exact Nat.mul_le_mul
      (Finset.le_sup (f := fun x => (Finset.univ.filter fun k₁ : Fin K₁ => x ∈ S₁ k₁).card)
        (Finset.mem_univ x))
      (Finset.le_sup (f := fun x => (Finset.univ.filter fun k₂ : Fin K₂ => x ∈ S₂ k₂).card)
        (Finset.mem_univ x))
  · refine Finset.sup_le fun y _ => ?_
    have hcard : (Finset.univ.filter fun k : Fin (K₁ * K₂) => y ∈ T k).card =
        (Finset.univ.filter fun k₁ : Fin K₁ => y ∈ T₁ k₁).card *
          (Finset.univ.filter fun k₂ : Fin K₂ => y ∈ T₂ k₂).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.sum_mul_sum]
      have hprod : (∑ k : Fin (K₁ * K₂), if y ∈ T k then 1 else 0) =
          ∑ p : Fin K₁ × Fin K₂,
            (if y ∈ T₁ p.1 then 1 else 0) * (if y ∈ T₂ p.2 then 1 else 0) := by
        refine Fintype.sum_equiv e _ _ fun k => ?_
        simp only [T, Finset.mem_inter]
        by_cases h1 : y ∈ T₁ (e k).1 <;> by_cases h2 : y ∈ T₂ (e k).2 <;> simp [h1, h2]
      rw [hprod, Fintype.sum_prod_type]
    rw [hcard]
    exact Nat.mul_le_mul
      (Finset.le_sup (f := fun y => (Finset.univ.filter fun k₁ : Fin K₁ => y ∈ T₁ k₁).card)
        (Finset.mem_univ y))
      (Finset.le_sup (f := fun y => (Finset.univ.filter fun k₂ : Fin K₂ => y ∈ T₂ k₂).card)
        (Finset.mem_univ y))

/-- **Lemma 18**: Entrywise Hadamard product is submultiplicative for `gamma2B`
(generalized to arbitrary non-negative integer matrices). -/
theorem lemma18_gamma2B_mul_le (A₁ A₂ : X → Y → ℕ) :
    gamma2B (fun x y => A₁ x y * A₂ x y) ≤ gamma2B A₁ * gamma2B A₂ := by
  classical
  obtain ⟨K₁, S₁, T₁, h₁, heq₁⟩ := (lemma15_gamma2B_eq_min_rectDecomp A₁).2
  obtain ⟨K₂, S₂, T₂, h₂, heq₂⟩ := (lemma15_gamma2B_eq_min_rectDecomp A₂).2
  obtain ⟨hprod, hr, hc⟩ := isRectDecomp_mul h₁ h₂
  have hsq : gamma2BSq (fun x y => A₁ x y * A₂ x y) ≤
      (rectRowLoad S₁ * rectColLoad T₁) * (rectRowLoad S₂ * rectColLoad T₂) := by
    calc gamma2BSq (fun x y => A₁ x y * A₂ x y)
        ≤ rectRowLoad (fun k => S₁ ((finProdFinEquiv.symm k).1) ∩ S₂ ((finProdFinEquiv.symm k).2)) *
            rectColLoad (fun k => T₁ ((finProdFinEquiv.symm k).1) ∩ T₂ ((finProdFinEquiv.symm k).2))
          := gamma2BSq_le_of_rectDecomp hprod
      _ ≤ (rectRowLoad S₁ * rectRowLoad S₂) * (rectColLoad T₁ * rectColLoad T₂) :=
          Nat.mul_le_mul hr hc
      _ = (rectRowLoad S₁ * rectColLoad T₁) * (rectRowLoad S₂ * rectColLoad T₂) := by ring
  rw [heq₁, heq₂, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have hsqR : (gamma2BSq (fun x y => A₁ x y * A₂ x y) : ℝ) ≤
      ((rectRowLoad S₁ : ℝ) * rectColLoad T₁) * ((rectRowLoad S₂ : ℝ) * rectColLoad T₂) := by
    exact_mod_cast hsq
  exact hsqR

/-- **Lemma 18 (Boolean form)**: `gamma2B (A₁ ∧ A₂) ≤ gamma2B A₁ * gamma2B A₂`. -/
theorem lemma18_gamma2B_and_le (A₁ A₂ : X → Y → Bool) :
    gamma2B (toNatMat fun x y => A₁ x y && A₂ x y) ≤
      gamma2B (toNatMat A₁) * gamma2B (toNatMat A₂) := by
  have heq : toNatMat (fun x y => A₁ x y && A₂ x y) =
      fun x y => toNatMat A₁ x y * toNatMat A₂ x y := by
    ext x y
    simp only [toNatMat]
    cases A₁ x y <;> cases A₂ x y <;> rfl
  rw [heq]
  exact lemma18_gamma2B_mul_le (toNatMat A₁) (toNatMat A₂)

/-- **Lemma 19 (componentwise form)**: adding any two non-negative integer matrices (including
disjoint `{0, 1}` matrices) adds row loads and adds column loads separately. -/
theorem isRectDecomp_add {A₁ A₂ : X → Y → ℕ} {K₁ K₂ : ℕ}
    {S₁ : Fin K₁ → Finset X} {T₁ : Fin K₁ → Finset Y}
    {S₂ : Fin K₂ → Finset X} {T₂ : Fin K₂ → Finset Y}
    (h₁ : IsRectDecomp A₁ S₁ T₁) (h₂ : IsRectDecomp A₂ S₂ T₂) :
    IsRectDecomp (fun x y => A₁ x y + A₂ x y) (Fin.append S₁ S₂) (Fin.append T₁ T₂) ∧
      rectRowLoad (Fin.append S₁ S₂) ≤ rectRowLoad S₁ + rectRowLoad S₂ ∧
      rectColLoad (Fin.append T₁ T₂) ≤ rectColLoad T₁ + rectColLoad T₂ := by
  classical
  refine ⟨fun x y => ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [h₁ x y, h₂ x y]
  · refine Finset.sup_le fun x _ => ?_
    rw [Finset.card_filter, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, ← Finset.card_filter]
    exact Nat.add_le_add
      (Finset.le_sup (f := fun x => (Finset.univ.filter fun k₁ : Fin K₁ => x ∈ S₁ k₁).card)
        (Finset.mem_univ x))
      (Finset.le_sup (f := fun x => (Finset.univ.filter fun k₂ : Fin K₂ => x ∈ S₂ k₂).card)
        (Finset.mem_univ x))
  · refine Finset.sup_le fun y _ => ?_
    rw [Finset.card_filter, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, ← Finset.card_filter]
    exact Nat.add_le_add
      (Finset.le_sup (f := fun y => (Finset.univ.filter fun k₁ : Fin K₁ => y ∈ T₁ k₁).card)
        (Finset.mem_univ y))
      (Finset.le_sup (f := fun y => (Finset.univ.filter fun k₂ : Fin K₂ => y ∈ T₂ k₂).card)
        (Finset.mem_univ y))

/-- **Lemma 19 (finite sum componentwise form)**: a finite sum of `m` matrices whose rectangle
decompositions have row loads `≤ r` and column loads `≤ c` has a rectangle decomposition with row
load `≤ m * r` and column load `≤ m * c`. -/
theorem exists_rectDecomp_fin_sum {ι : Type*} [Fintype ι] (M : ι → X → Y → ℕ)
    {r c : ℕ}
    (h : ∀ i : ι, ∃ (K : ℕ) (S : Fin K → Finset X) (T : Fin K → Finset Y),
      IsRectDecomp (M i) S T ∧ rectRowLoad S ≤ r ∧ rectColLoad T ≤ c) :
    ∃ (K : ℕ) (S : Fin K → Finset X) (T : Fin K → Finset Y),
      IsRectDecomp (fun x y => ∑ i : ι, M i x y) S T ∧
        rectRowLoad S ≤ Fintype.card ι * r ∧ rectColLoad T ≤ Fintype.card ι * c := by
  classical
  choose K S T hdec hr hc using h
  let e := Fintype.equivFin (Σ i : ι, Fin (K i))
  let Ktot := Fintype.card (Σ i : ι, Fin (K i))
  let Stot : Fin Ktot → Finset X := fun k => S (e.symm k).1 (e.symm k).2
  let Ttot : Fin Ktot → Finset Y := fun k => T (e.symm k).1 (e.symm k).2
  refine ⟨Ktot, Stot, Ttot, fun x y => ?_, ?_, ?_⟩
  · have hsum : (∑ k : Fin Ktot, if x ∈ Stot k ∧ y ∈ Ttot k then 1 else 0) =
        ∑ q : Σ i : ι, Fin (K i), if x ∈ S q.1 q.2 ∧ y ∈ T q.1 q.2 then 1 else 0 :=
      Fintype.sum_equiv e.symm _ _ fun _ => rfl
    rw [hsum, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => hdec i x y
  · refine Finset.sup_le fun x _ => ?_
    rw [Finset.card_filter]
    have hsum : (∑ k : Fin Ktot, if x ∈ Stot k then 1 else 0) =
        ∑ q : Σ i : ι, Fin (K i), if x ∈ S q.1 q.2 then 1 else 0 :=
      Fintype.sum_equiv e.symm _ _ fun _ => rfl
    rw [hsum, Fintype.sum_sigma]
    calc ∑ i : ι, ∑ k : Fin (K i), (if x ∈ S i k then 1 else 0)
        ≤ ∑ _i : ι, r := Finset.sum_le_sum fun i _ => by
          rw [← Finset.card_filter]
          exact (Finset.le_sup (f := fun x => (Finset.univ.filter fun k => x ∈ S i k).card)
            (Finset.mem_univ x)).trans (hr i)
      _ = Fintype.card ι * r := by simp
  · refine Finset.sup_le fun y _ => ?_
    rw [Finset.card_filter]
    have hsum : (∑ k : Fin Ktot, if y ∈ Ttot k then 1 else 0) =
        ∑ q : Σ i : ι, Fin (K i), if y ∈ T q.1 q.2 then 1 else 0 :=
      Fintype.sum_equiv e.symm _ _ fun _ => rfl
    rw [hsum, Fintype.sum_sigma]
    calc ∑ i : ι, ∑ k : Fin (K i), (if y ∈ T i k then 1 else 0)
        ≤ ∑ _i : ι, c := Finset.sum_le_sum fun i _ => by
          rw [← Finset.card_filter]
          exact (Finset.le_sup (f := fun y => (Finset.univ.filter fun k => y ∈ T i k).card)
            (Finset.mem_univ y)).trans (hc i)
      _ = Fintype.card ι * c := by simp

/-- **Lemma 19 (unconditional quadratic bound)**: for any two non-negative integer matrices
`A₁, A₂`, `gamma2B (A₁ + A₂) ≤ (gamma2B A₁)^2 + (gamma2B A₂)^2`. -/
theorem gamma2B_add_le_sq_add_sq (A₁ A₂ : X → Y → ℕ) :
    gamma2B (fun x y => A₁ x y + A₂ x y) ≤ (gamma2B A₁) ^ 2 + (gamma2B A₂) ^ 2 := by
  classical
  have hzero_of_sq_zero {A : X → Y → ℕ} (h0 : gamma2BSq A = 0) : ∀ x y, A x y = 0 := by
    obtain ⟨K, S, T, hd, heq⟩ := (lemma15_gamma2B_eq_min_rectDecomp A).2
    intro x y
    by_contra hne
    obtain ⟨k₀, hx0, hy0⟩ := isRectDecomp_ne_empty_of_pos hd (Nat.pos_of_ne_zero hne)
    have h1r : 1 ≤ (Finset.univ.filter fun k : Fin K => x ∈ S k).card :=
      Finset.card_pos.mpr ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩⟩
    have hr : 1 ≤ rectRowLoad S := h1r.trans (card_filter_le_rectRowLoad S x)
    have h1c : 1 ≤ (Finset.univ.filter fun k : Fin K => y ∈ T k).card :=
      Finset.card_pos.mpr ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0⟩⟩
    have hc : 1 ≤ rectColLoad T := h1c.trans (card_filter_le_rectColLoad T y)
    have hprod : 1 ≤ (rectRowLoad S : ℝ) * rectColLoad T := by
      exact_mod_cast Nat.mul_le_mul hr hc
    rw [gamma2B, h0, Nat.cast_zero, Real.sqrt_zero] at heq
    have hsq : Real.sqrt ((rectRowLoad S : ℝ) * rectColLoad T) ≥ 1 := by
      simpa using Real.sqrt_le_sqrt hprod
    linarith
  by_cases h1 : gamma2BSq A₁ = 0
  · have hA1 := hzero_of_sq_zero h1
    have hsum_eq : (fun x y => A₁ x y + A₂ x y) = A₂ := by
      ext x y; simp [hA1 x y]
    rw [hsum_eq, gamma2B_sq, gamma2B_sq, h1, Nat.cast_zero, zero_add, gamma2B]
    rcases Nat.eq_zero_or_pos (gamma2BSq A₂) with h2 | h2
    · simp [h2]
    · have h1le : (1 : ℝ) ≤ gamma2BSq A₂ := by exact_mod_cast h2
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  · by_cases h2 : gamma2BSq A₂ = 0
    · have hA2 := hzero_of_sq_zero h2
      have hsum_eq : (fun x y => A₁ x y + A₂ x y) = A₁ := by
        ext x y; simp [hA2 x y]
      rw [hsum_eq, gamma2B_sq, gamma2B_sq, h2, Nat.cast_zero, add_zero, gamma2B]
      have h1le : (1 : ℝ) ≤ gamma2BSq A₁ := by exact_mod_cast Nat.pos_of_ne_zero h1
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    · obtain ⟨K₁, U₁, V₁, hf1, hopt1⟩ := exists_optimal_factorization A₁
      obtain ⟨K₂, U₂, V₂, hf2, hopt2⟩ := exists_optimal_factorization A₂
      obtain ⟨hd1, hr1, hc1⟩ := isRectDecomp_of_factorization hf1
      obtain ⟨hd2, hr2, hc2⟩ := isRectDecomp_of_factorization hf2
      obtain ⟨hadd, hrl, hcl⟩ := isRectDecomp_add hd1 hd2
      have hpos1 : 0 < rowLoad U₁ * colLoad V₁ := by omega
      have hpos2 : 0 < rowLoad U₂ * colLoad V₂ := by omega
      have hr1_pos : 0 < rowLoad U₁ := Nat.pos_of_mul_pos_right hpos1
      have hc1_pos : 0 < colLoad V₁ := Nat.pos_of_mul_pos_left hpos1
      have hr2_pos : 0 < rowLoad U₂ := Nat.pos_of_mul_pos_right hpos2
      have hc2_pos : 0 < colLoad V₂ := Nat.pos_of_mul_pos_left hpos2
      have hr1_le : rowLoad U₁ ≤ gamma2BSq A₁ := by
        rw [← hopt1]; exact Nat.le_mul_of_pos_right _ hc1_pos
      have hc1_le : colLoad V₁ ≤ gamma2BSq A₁ := by
        rw [← hopt1]; exact Nat.le_mul_of_pos_left _ hr1_pos
      have hr2_le : rowLoad U₂ ≤ gamma2BSq A₂ := by
        rw [← hopt2]; exact Nat.le_mul_of_pos_right _ hc2_pos
      have hc2_le : colLoad V₂ ≤ gamma2BSq A₂ := by
        rw [← hopt2]; exact Nat.le_mul_of_pos_left _ hr2_pos
      have hrl' : rectRowLoad _ ≤ gamma2BSq A₁ + gamma2BSq A₂ :=
        hrl.trans (by rw [hr1, hr2]; omega)
      have hcl' : rectColLoad _ ≤ gamma2BSq A₁ + gamma2BSq A₂ :=
        hcl.trans (by rw [hc1, hc2]; omega)
      have hsq : gamma2BSq (fun x y => A₁ x y + A₂ x y) ≤
          (gamma2BSq A₁ + gamma2BSq A₂) * (gamma2BSq A₁ + gamma2BSq A₂) :=
        (gamma2BSq_le_of_rectDecomp hadd).trans (Nat.mul_le_mul hrl' hcl')
      rw [gamma2B, gamma2B_sq, gamma2B_sq]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsqR : (gamma2BSq (fun x y => A₁ x y + A₂ x y) : ℝ) ≤
          ((gamma2BSq A₁ : ℝ) + gamma2BSq A₂) ^ 2 := by
        have : ((gamma2BSq A₁ : ℝ) + gamma2BSq A₂) ^ 2 =
            (((gamma2BSq A₁ + gamma2BSq A₂) * (gamma2BSq A₁ + gamma2BSq A₂) : ℕ) : ℝ) := by
          push_cast; ring
        rw [this]
        exact_mod_cast hsq
      exact hsqR

section Lemma19Counterexample

private abbrev Line29 := Fin 5 × ZMod 29
private abbrev Point29 := ZMod 29 × ZMod 29
private abbrev Node29 := Line29 ⊕ Point29

private instance : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- Point-line incidence matrix `M l p` over `𝔽₂₉` with 5 slopes (`d_r = 29`, `d_c = 5`). -/
private def inc29 (l : Line29) (p : Point29) : Bool :=
  decide (p.2 = (l.1 : ZMod 29) * p.1 + l.2)

/-- `inc29` is `K_{2,2}`-free: any 1-monochromatic rectangle has either `|S| ≤ 1` or `|T| ≤ 1`. -/
private theorem inc29_k22_free {l₁ l₂ : Line29} {p₁ p₂ : Point29}
    (h11 : inc29 l₁ p₁ = true) (h12 : inc29 l₁ p₂ = true)
    (h21 : inc29 l₂ p₁ = true) (h22 : inc29 l₂ p₂ = true) :
    l₁ = l₂ ∨ p₁ = p₂ := by
  simp only [inc29, decide_eq_true_eq] at h11 h12 h21 h22
  have hmul : ((l₁.1 : ZMod 29) - (l₂.1 : ZMod 29)) * (p₁.1 - p₂.1) = 0 := by
    have ha : (l₁.1 : ZMod 29) * p₁.1 + l₁.2 = (l₂.1 : ZMod 29) * p₁.1 + l₂.2 :=
      h11.symm.trans h21
    have hb : (l₁.1 : ZMod 29) * p₂.1 + l₁.2 = (l₂.1 : ZMod 29) * p₂.1 + l₂.2 :=
      h12.symm.trans h22
    linear_combination ha - hb
  rcases mul_eq_zero.mp hmul with hl | hp
  · left
    have ha : (l₁.1 : ZMod 29) = (l₂.1 : ZMod 29) := sub_eq_zero.mp hl
    have ha' : l₁.1 = l₂.1 := by
      have hv1 : ((l₁.1 : ZMod 29).val) = l₁.1.1 := ZMod.val_natCast_of_lt (by omega)
      have hv2 : ((l₂.1 : ZMod 29).val) = l₂.1.1 := ZMod.val_natCast_of_lt (by omega)
      exact Fin.ext (hv1.symm.trans ((congrArg ZMod.val ha).trans hv2))
    have hb : l₁.2 = l₂.2 := by
      have hsub : (l₁.1 : ZMod 29) * p₁.1 + l₁.2 = (l₁.1 : ZMod 29) * p₁.1 + l₂.2 := by
        rw [h11.symm, h21, ha]
      exact add_left_cancel hsub
    exact Prod.ext ha' hb
  · right
    have hx : p₁.1 = p₂.1 := sub_eq_zero.mp hp
    have hy : p₁.2 = p₂.2 := by rw [h11, h12, hx]
    exact Prod.ext hx hy

private theorem inc29_total_ones :
    (∑ l : Line29, ∑ p : Point29, (inc29 l p).toNat) = 5 * 29 * 29 := by
  have hrow (l : Line29) : (∑ p : Point29, (inc29 l p).toNat) = 29 := by
    rw [Fintype.sum_prod_type]
    have hinner (x : ZMod 29) :
        (∑ y : ZMod 29, (inc29 l (x, y)).toNat) = 1 := by
      rw [Finset.sum_eq_single ((l.1 : ZMod 29) * x + l.2)]
      · simp [inc29]
      · intro y _ hne; simp [inc29, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp [hinner]
  simp [hrow]

/-- Counting inequality for any rectangle decomposition of `inc29`: `5 * kx + 29 * ky ≥ 145`. -/
private theorem inc29_decomp_bound {K : ℕ}
    {S : Fin K → Finset Line29} {T : Fin K → Finset Point29}
    (h : IsRectDecomp (toNatMat inc29) S T) :
    5 * rectRowLoad S + 29 * rectColLoad T ≥ 145 := by
  classical
  have hrect_dich (k : Fin K) : (S k).card ≤ 1 ∨ (T k).card ≤ 1 := by
    by_contra hboth
    push Not at hboth
    obtain ⟨l₁, hl1, l₂, hl2, hne_l⟩ := Finset.one_lt_card.mp hboth.1
    obtain ⟨p₁, hp1, p₂, hp2, hne_p⟩ := Finset.one_lt_card.mp hboth.2
    have hmem {l p} (hl : l ∈ S k) (hp : p ∈ T k) : inc29 l p = true := by
      have h1 : 1 ≤ toNatMat inc29 l p := isRectDecomp_mem h hl hp
      simp only [toNatMat] at h1
      cases hb : inc29 l p <;> simp_all
    rcases inc29_k22_free (hmem hl1 hp1) (hmem hl1 hp2) (hmem hl2 hp1) (hmem hl2 hp2) with
      rfl | rfl
    · exact hne_l rfl
    · exact hne_p rfl
  have hsum_card : (∑ k : Fin K, (S k).card * (T k).card) = 5 * 29 * 29 := by
    rw [← inc29_total_ones]
    have h1 : (∑ k : Fin K, (S k).card * (T k).card) =
        ∑ k : Fin K, ∑ l : Line29, ∑ p : Point29, if l ∈ S k ∧ p ∈ T k then 1 else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      calc (S k).card * (T k).card
          = ∑ _l ∈ S k, (T k).card := by simp
        _ = ∑ l : Line29, if l ∈ S k then (T k).card else 0 := by simp [Finset.sum_ite_mem]
        _ = ∑ l : Line29, ∑ p : Point29, if l ∈ S k ∧ p ∈ T k then 1 else 0 := by
            refine Finset.sum_congr rfl fun l _ => ?_
            by_cases hl : l ∈ S k <;> simp [hl]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => isRectDecomp_eq h l p
  have hle_sum : ∑ k : Fin K, (S k).card * (T k).card ≤
      (∑ k : Fin K, (S k).card) + (∑ k : Fin K, (T k).card) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rcases hrect_dich k with hs | ht
    · calc (S k).card * (T k).card ≤ 1 * (T k).card := Nat.mul_le_mul_right _ hs
        _ = (T k).card := one_mul _
        _ ≤ (S k).card + (T k).card := Nat.le_add_left _ _
    · calc (S k).card * (T k).card ≤ (S k).card * 1 := Nat.mul_le_mul_left _ ht
        _ = (S k).card := mul_one _
        _ ≤ (S k).card + (T k).card := Nat.le_add_right _ _
  have hS_bound : (∑ k : Fin K, (S k).card) ≤ 5 * 29 * rectRowLoad S := by
    have h1 : (∑ k : Fin K, (S k).card) =
        ∑ l : Line29, (Finset.univ.filter fun k : Fin K => l ∈ S k).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by simp [Finset.sum_ite_mem]
    rw [h1]
    calc ∑ l : Line29, (Finset.univ.filter fun k : Fin K => l ∈ S k).card
        ≤ ∑ _l : Line29, rectRowLoad S :=
          Finset.sum_le_sum fun l _ => card_filter_le_rectRowLoad S l
      _ = Fintype.card Line29 * rectRowLoad S := by simp
      _ = 5 * 29 * rectRowLoad S := by simp [Line29]
  have hT_bound : (∑ k : Fin K, (T k).card) ≤ 29 * 29 * rectColLoad T := by
    have h1 : (∑ k : Fin K, (T k).card) =
        ∑ p : Point29, (Finset.univ.filter fun k : Fin K => p ∈ T k).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by simp [Finset.sum_ite_mem]
    rw [h1]
    calc ∑ p : Point29, (Finset.univ.filter fun k : Fin K => p ∈ T k).card
        ≤ ∑ _p : Point29, rectColLoad T :=
          Finset.sum_le_sum fun p _ => card_filter_le_rectColLoad T p
      _ = Fintype.card Point29 * rectColLoad T := by simp
      _ = 29 * 29 * rectColLoad T := by simp [Point29]
  omega

/-- **Disproof of literal Lemma 19**: there exist disjoint `{0, 1}`-valued square matrices `A₁, A₂`
of the same dimensions such that `gamma2B (A₁ + A₂) > gamma2B A₁ + gamma2B A₂`.
Specifically, on `V = (Fin 5 × ZMod 29) ⊕ (ZMod 29 × ZMod 29)`, placing the 5-slope point-line
incidence matrix over `𝔽₂₉` in the `(inl, inr)` block (`A₁`) and its transpose in the `(inr, inl)`
block (`A₂`) yields `gamma2B A₁ ≤ √5`, `gamma2B A₂ ≤ √5`, so `gamma2B A₁ + gamma2B A₂ ≤ 2√5 = √20`,
while `gamma2B (A₁ + A₂) ≥ √24 > √20`. -/
theorem lemma19_counterexample :
    ∃ (V : Type) (_ : Fintype V) (A₁ A₂ : V → V → Bool),
      (∀ u v, ¬(A₁ u v = true ∧ A₂ u v = true)) ∧
        gamma2B (toNatMat A₁) + gamma2B (toNatMat A₂) <
          gamma2B (fun u v => toNatMat A₁ u v + toNatMat A₂ u v) := by
  classical
  let A₁ : Node29 → Node29 → Bool := fun u v =>
    match u, v with
    | Sum.inl l, Sum.inr p => inc29 l p
    | _, _ => false
  let A₂ : Node29 → Node29 → Bool := fun u v =>
    match u, v with
    | Sum.inr p, Sum.inl l => inc29 l p
    | _, _ => false
  refine ⟨Node29, inferInstance, A₁, A₂, ?_, ?_⟩
  · intro u v ⟨h1, h2⟩
    cases u <;> cases v <;> simp [A₁, A₂] at h1 h2
  · -- Upper bound `gamma2BSq (toNatMat A₁) ≤ 5` via one rectangle per line `l : Line29`.
    let eL := Fintype.equivFin Line29
    let K := Fintype.card Line29
    let S₁ : Fin K → Finset Node29 := fun k => {Sum.inl (eL.symm k)}
    let T₁ : Fin K → Finset Node29 := fun k =>
      Finset.univ.filter fun v => match v with
        | Sum.inr p => inc29 (eL.symm k) p = true
        | Sum.inl _ => false
    have hdec1 : IsRectDecomp (toNatMat A₁) S₁ T₁ := by
      intro u v
      cases u with
      | inr _ =>
          simp only [toNatMat, A₁, Bool.toNat_false]
          exact Finset.sum_eq_zero fun k _ => by simp [S₁]
      | inl l =>
          rw [Finset.sum_eq_single (eL l)]
          · cases v with
            | inl _ => simp [S₁, T₁, A₁, toNatMat]
            | inr p =>
                cases hp : inc29 l p <;> simp [S₁, T₁, A₁, toNatMat, hp]
          · intro k _ hne
            have hne' : l ≠ eL.symm k := fun h => hne (by rw [h, Equiv.apply_symm_apply])
            simp [S₁, hne']
          · intro h; exact absurd (Finset.mem_univ _) h
    have hr1 : rectRowLoad S₁ ≤ 1 := by
      refine Finset.sup_le fun u _ => Finset.card_le_one.mpr fun k₁ h1 k₂ h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁, Finset.mem_singleton] at h1 h2
      exact eL.symm.injective (Sum.inl.inj (h1.symm.trans h2))
    have hc1 : rectColLoad T₁ ≤ 5 := by
      refine rectColLoad_le_iff.mpr fun v => ?_
      cases v with
      | inl _ => simp [T₁]
      | inr p =>
          have hcard : (Finset.univ.filter fun k : Fin K => Sum.inr p ∈ T₁ k).card =
              (Finset.univ.filter fun l : Line29 => inc29 l p = true).card := by
            rw [Finset.card_filter, Finset.card_filter]
            exact Fintype.sum_equiv eL.symm _ _ fun k => by simp [T₁]
          have h5 : (Finset.univ.filter fun l : Line29 => inc29 l p = true).card = 5 := by
            rw [Finset.card_filter, Fintype.sum_prod_type]
            have hinner (a : Fin 5) :
                (∑ b : ZMod 29, if inc29 (a, b) p = true then 1 else 0) = 1 := by
              rw [Finset.sum_eq_single (p.2 - (a : ZMod 29) * p.1)]
              · simp [inc29]
              · intro b _ hne
                have hne' : p.2 ≠ (a : ZMod 29) * p.1 + b := fun heq =>
                  hne (eq_sub_of_add_eq' heq.symm)
                simp [inc29, hne']
              · intro h; exact absurd (Finset.mem_univ _) h
            simp [hinner]
          convert (hcard.trans h5).le using 1
    have hA1_le : gamma2B (toNatMat A₁) ≤ Real.sqrt 5 := by
      have hsq : gamma2BSq (toNatMat A₁) ≤ 5 :=
        (gamma2BSq_le_of_rectDecomp hdec1).trans (by simpa using Nat.mul_le_mul hr1 hc1)
      exact Real.sqrt_le_sqrt (by exact_mod_cast hsq)
    -- Symmetric upper bound `gamma2B (toNatMat A₂) ≤ √5` by swapping `(S₁, T₁)`.
    have hdec2 : IsRectDecomp (toNatMat A₂) T₁ S₁ := by
      intro u v
      have h1 := hdec1 v u
      have heq : toNatMat A₂ u v = toNatMat A₁ v u := by
        cases u <;> cases v <;> rfl
      rw [heq, ← h1]
      exact Finset.sum_congr rfl fun k _ => by simp [and_comm]
    have hA2_le : gamma2B (toNatMat A₂) ≤ Real.sqrt 5 := by
      have hsq : gamma2BSq (toNatMat A₂) ≤ 5 :=
        (gamma2BSq_le_of_rectDecomp hdec2).trans
          ((Nat.mul_le_mul hc1 hr1).trans_eq (by decide))
      exact Real.sqrt_le_sqrt (by exact_mod_cast hsq)
    -- Lower bound `gamma2B (A₁ + A₂) ≥ √24`.
    obtain ⟨Kopt, Sopt, Topt, hopt, heq_opt⟩ :=
      (lemma15_gamma2B_eq_min_rectDecomp (fun u v => toNatMat A₁ u v + toNatMat A₂ u v)).2
    let S_L : Fin Kopt → Finset Line29 := fun k =>
      Finset.univ.filter fun l => Sum.inl l ∈ Sopt k
    let T_P : Fin Kopt → Finset Point29 := fun k =>
      Finset.univ.filter fun p => Sum.inr p ∈ Topt k
    let S_P : Fin Kopt → Finset Line29 := fun k =>
      Finset.univ.filter fun l => Sum.inl l ∈ Topt k
    let T_L : Fin Kopt → Finset Point29 := fun k =>
      Finset.univ.filter fun p => Sum.inr p ∈ Sopt k
    have hdec_M : IsRectDecomp (toNatMat inc29) S_L T_P := isRectDecomp_of_forall fun l p => by
      have hlp := isRectDecomp_eq hopt (Sum.inl l) (Sum.inr p)
      have heq : (∑ k : Fin Kopt, if l ∈ S_L k ∧ p ∈ T_P k then 1 else 0) =
          ∑ k : Fin Kopt, if Sum.inl l ∈ Sopt k ∧ Sum.inr p ∈ Topt k then 1 else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [S_L, T_P]
      rw [heq, hlp]
      rfl
    have hdec_Mt : IsRectDecomp (toNatMat inc29) S_P T_L := isRectDecomp_of_forall fun l p => by
      have hpl := isRectDecomp_eq hopt (Sum.inr p) (Sum.inl l)
      have heq : (∑ k : Fin Kopt, if l ∈ S_P k ∧ p ∈ T_L k then 1 else 0) =
          ∑ k : Fin Kopt, if Sum.inr p ∈ Sopt k ∧ Sum.inl l ∈ Topt k then 1 else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [S_P, T_L, and_comm]
      rw [heq, hpl]
      simp [A₁, A₂, toNatMat]
    have hb1 : 5 * rectRowLoad S_L + 29 * rectColLoad T_P ≥ 145 := inc29_decomp_bound hdec_M
    have hb2 : 5 * rectRowLoad S_P + 29 * rectColLoad T_L ≥ 145 := inc29_decomp_bound hdec_Mt
    have hSL_le : rectRowLoad S_L ≤ rectRowLoad Sopt :=
      rectRowLoad_comap_le S_L Sopt Sum.inl fun l k h => (Finset.mem_filter.mp h).2
    have hTP_le : rectColLoad T_P ≤ rectColLoad Topt :=
      rectColLoad_comap_le T_P Topt Sum.inr fun p k h => (Finset.mem_filter.mp h).2
    have hSP_le : rectRowLoad S_P ≤ rectColLoad Topt := by
      refine rectRowLoad_le_iff.mpr fun l => ?_
      refine (Finset.card_le_card fun k hk => ?_).trans
        (card_filter_le_rectColLoad Topt (Sum.inl l))
      have hk' : Sum.inl l ∈ Topt k := by simpa [S_P] using (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩
    have hTL_le : rectColLoad T_L ≤ rectRowLoad Sopt := by
      refine rectColLoad_le_iff.mpr fun p => ?_
      refine (Finset.card_le_card fun k hk => ?_).trans
        (card_filter_le_rectRowLoad Sopt (Sum.inr p))
      have hk' : Sum.inr p ∈ Sopt k := by simpa [T_L] using (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩
    have h00 : 1 ≤ toNatMat inc29 (0, 0) (0, 0) := by decide
    obtain ⟨k₀, hkx0, hky0⟩ := isRectDecomp_ne_empty_of_pos hdec_M h00
    have h1x0 : 1 ≤ (Finset.univ.filter fun k : Fin Kopt => (0, 0) ∈ S_L k).card :=
      Finset.card_pos.mpr ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkx0⟩⟩
    have hkx_pos : 1 ≤ rectRowLoad Sopt :=
      (h1x0.trans (card_filter_le_rectRowLoad S_L (0, 0))).trans hSL_le
    have h1y0 : 1 ≤ (Finset.univ.filter fun k : Fin Kopt => (0, 0) ∈ T_P k).card :=
      Finset.card_pos.mpr ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hky0⟩⟩
    have hky_pos : 1 ≤ rectColLoad Topt :=
      (h1y0.trans (card_filter_le_rectColLoad T_P (0, 0))).trans hTP_le
    have hprod24 : 24 ≤ rectRowLoad Sopt * rectColLoad Topt := by
      set kx := rectRowLoad Sopt
      set ky := rectColLoad Topt
      have h1 : 5 * kx + 29 * ky ≥ 145 := by omega
      have h2 : 29 * kx + 5 * ky ≥ 145 := by omega
      by_cases hkx5 : 5 ≤ kx
      · by_cases hky5 : 5 ≤ ky
        · nlinarith
        · interval_cases ky <;> omega
      · interval_cases kx <;> omega
    have h24_le : Real.sqrt 24 ≤ gamma2B (fun u v => toNatMat A₁ u v + toNatMat A₂ u v) := by
      rw [heq_opt]
      refine Real.sqrt_le_sqrt ?_
      exact_mod_cast hprod24
    have h20_lt_24 : 2 * Real.sqrt 5 < Real.sqrt 24 := by
      have h2s : 2 * Real.sqrt 5 = Real.sqrt 20 := by
        have h4 : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4, ← Real.sqrt_mul (by norm_num)]
        norm_num
      rw [h2s]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

end Lemma19Counterexample

end Lemma15To19

section Lemma20AndCorollary21

/-- The `n × n` non-equality matrix `J_n - I_n`. -/
@[expose] def neqMat (n : ℕ) : Fin n → Fin n → Bool :=
  fun i j => decide (i ≠ j)

private theorem div_pow_succ_eq_of_testBit_eq {a b k m : ℕ}
    (ha : a < 2 ^ m) (hb : b < 2 ^ m)
    (h : ∀ t, k < t → t < m → a.testBit t = b.testBit t) :
    a / 2 ^ (k + 1) = b / 2 ^ (k + 1) := by
  refine Nat.eq_of_testBit_eq fun r => ?_
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.add_comm r (k + 1)]
  by_cases hlt : k + 1 + r < m
  · exact h (k + 1 + r) (by omega) hlt
  · have hge : m ≤ k + 1 + r := Nat.le_of_not_lt hlt
    have ha0 : a.testBit (k + 1 + r) = false :=
      Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by omega) hge))
    have hb0 : b.testBit (k + 1 + r) = false :=
      Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by omega) hge))
    rw [ha0, hb0]

/-- Explicit blocky 1-partition of `J_n - I_n` of size `Nat.clog 2 n`: block `k` catches pairs
`(i, j)` whose most significant differing bit is `k`. -/
theorem blockyPartitionNum_neqMat_le (n : ℕ) :
    blockyPartitionNum (neqMat n) ≤ Nat.clog 2 n := by
  rw [blockyPartitionNum_le_iff]
  set b := Nat.clog 2 n
  have hn_le : n ≤ 2 ^ b := Nat.le_pow_clog one_lt_two n
  let B : Fin b → Fin n → Fin n → Bool := fun k i j =>
    decide ((i : ℕ) / 2 ^ ((k : ℕ) + 1) = (j : ℕ) / 2 ^ ((k : ℕ) + 1) ∧
      (i : ℕ).testBit k = !((j : ℕ).testBit k))
  refine ⟨B, fun k => ?_, fun i j => ?_⟩
  · refine isBlocky_of_exists_eq
      (fun i : Fin n => ((i : ℕ) / 2 ^ ((k : ℕ) + 1), (i : ℕ).testBit k))
      (fun j : Fin n => ((j : ℕ) / 2 ^ ((k : ℕ) + 1), !((j : ℕ).testBit k)))
      fun i j => by simp [B]
  · cases hij : neqMat n i j
    · have heq : i = j := by
        by_contra hne
        simp [neqMat, hne] at hij
      subst heq
      simp only [Bool.toNat_false]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hn : ¬((i : ℕ).testBit k = !((i : ℕ).testBit k)) := by
        cases (i : ℕ).testBit k <;> decide
      simp [B, hn]
    · have hne : (i : ℕ) ≠ (j : ℕ) := by
        simp only [neqMat, decide_eq_true_eq] at hij
        exact fun h => hij (Fin.ext h)
      have hdiff_ne : (Finset.univ.filter fun k : Fin b =>
          (i : ℕ).testBit k ≠ (j : ℕ).testBit k).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have heq_bits : ∀ t : ℕ, (i : ℕ).testBit t = (j : ℕ).testBit t := fun t => by
          by_cases ht : t < b
          · by_contra hnt
            have hmem : (⟨t, ht⟩ : Fin b) ∈ Finset.univ.filter fun k : Fin b =>
                (i : ℕ).testBit k ≠ (j : ℕ).testBit k :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt⟩
            rw [hempty] at hmem
            exact Finset.notMem_empty _ hmem
          · have hge : b ≤ t := Nat.le_of_not_lt ht
            have hi0 : (i : ℕ).testBit t = false :=
              Nat.testBit_lt_two_pow ((i.isLt.trans_le hn_le).trans_le
                (Nat.pow_le_pow_right (by omega) hge))
            have hj0 : (j : ℕ).testBit t = false :=
              Nat.testBit_lt_two_pow ((j.isLt.trans_le hn_le).trans_le
                (Nat.pow_le_pow_right (by omega) hge))
            rw [hi0, hj0]
        exact hne (Nat.eq_of_testBit_eq heq_bits)
      let Sdiff := Finset.univ.filter fun k : Fin b => (i : ℕ).testBit k ≠ (j : ℕ).testBit k
      let kstar : Fin b := Sdiff.max' hdiff_ne
      have hkstar_mem : kstar ∈ Sdiff := Finset.max'_mem Sdiff hdiff_ne
      have hkstar_diff : (i : ℕ).testBit kstar ≠ (j : ℕ).testBit kstar :=
        (Finset.mem_filter.mp hkstar_mem).2
      have hkstar_div : (i : ℕ) / 2 ^ ((kstar : ℕ) + 1) = (j : ℕ) / 2 ^ ((kstar : ℕ) + 1) := by
        refine div_pow_succ_eq_of_testBit_eq (i.isLt.trans_le hn_le) (j.isLt.trans_le hn_le)
          fun t hgt hlt => ?_
        by_contra hnt
        have hmem : (⟨t, hlt⟩ : Fin b) ∈ Sdiff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnt⟩
        have hle := Finset.le_max' Sdiff ⟨t, hlt⟩ hmem
        exact Nat.not_lt.mpr hle hgt
      have hkstar_true : B kstar i j = true := by
        simp only [B, decide_eq_true_eq]
        refine ⟨hkstar_div, ?_⟩
        cases hi : (i : ℕ).testBit kstar <;> cases hj : (j : ℕ).testBit kstar <;> simp_all
      simp only [Bool.toNat_true]
      rw [Finset.sum_eq_single kstar]
      · simp [hkstar_true]
      · intro k _ hnek
        have hkf : B k i j = false := by
          simp only [B, decide_eq_false_iff_not]
          rintro ⟨hdiv, htb⟩
          have hdiffk : (i : ℕ).testBit k ≠ (j : ℕ).testBit k := by
            cases hi : (i : ℕ).testBit k <;> cases hj : (j : ℕ).testBit k <;> simp_all
          have hk_le : k ≤ kstar :=
            Finset.le_max' Sdiff k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiffk⟩)
          have hk_lt : (k : ℕ) < (kstar : ℕ) := lt_of_le_of_ne hk_le (fun h => hnek (Fin.ext h))
          have heq_star : (i : ℕ).testBit kstar = (j : ℕ).testBit kstar := by
            have h1 := congrArg (fun m => m.testBit ((kstar : ℕ) - ((k : ℕ) + 1))) hdiv
            rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow,
              Nat.add_comm ((kstar : ℕ) - ((k : ℕ) + 1)) ((k : ℕ) + 1)] at h1
            have hadd : (k : ℕ) + 1 + ((kstar : ℕ) - ((k : ℕ) + 1)) = (kstar : ℕ) := by omega
            rwa [hadd] at h1
          exact hkstar_diff heq_star
        simp [hkf]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Symmetric rectangle decomposition of `J_n - I_n` with row load and column load both at most
`Nat.clog 2 n`. -/
theorem exists_rectDecomp_neqMat (n : ℕ) :
    ∃ (K : ℕ) (S : Fin K → Finset (Fin n)) (T : Fin K → Finset (Fin n)),
      IsRectDecomp (toNatMat (neqMat n)) S T ∧
        rectRowLoad S ≤ Nat.clog 2 n ∧ rectColLoad T ≤ Nat.clog 2 n := by
  obtain ⟨B, hB, hsum⟩ := blockyPartitionNum_le_iff.mp (blockyPartitionNum_neqMat_le n)
  have h1 := exists_rectDecomp_fin_sum (fun i : Fin (Nat.clog 2 n) => toNatMat (B i))
    (r := 1) (c := 1) (fun i => exists_rectDecomp_le_one_of_isBlocky (hB i))
  obtain ⟨K, S, T, hdec, hr, hc⟩ := h1
  refine ⟨K, S, T, fun x y => (hdec x y).trans (hsum x y), ?_, ?_⟩
  · simpa using hr
  · simpa using hc

/-- **Lemma 20 (upper bound)**: `gamma2B (J_n - I_n) ≤ Nat.clog 2 n`. -/
theorem lemma20_gamma2B_neqMat_le (n : ℕ) :
    gamma2B (toNatMat (neqMat n)) ≤ (Nat.clog 2 n : ℝ) := by
  obtain ⟨K, S, T, hdec, hr, hc⟩ := exists_rectDecomp_neqMat n
  have hsq : gamma2BSq (toNatMat (neqMat n)) ≤ Nat.clog 2 n * Nat.clog 2 n :=
    (gamma2BSq_le_of_rectDecomp hdec).trans (Nat.mul_le_mul hr hc)
  calc gamma2B (toNatMat (neqMat n))
      = Real.sqrt (gamma2BSq (toNatMat (neqMat n)) : ℝ) := rfl
    _ ≤ Real.sqrt ((Nat.clog 2 n : ℝ) * Nat.clog 2 n) := by
        refine Real.sqrt_le_sqrt ?_; exact_mod_cast hsq
    _ = (Nat.clog 2 n : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg _)

/-- **Lemma 20 (lower bound)**: `Real.log n / 2 ≤ gamma2B (J_n - I_n)` for `n ≥ 1`, via
Bollobás's two-families theorem (`half_log_le_sqrt_of_bollobas`). -/
theorem lemma20_half_log_le_gamma2B_neqMat {n : ℕ} (hn : 0 < n) :
    Real.log n / 2 ≤ gamma2B (toNatMat (neqMat n)) := by
  classical
  obtain ⟨K, S, T, hdec, heq⟩ := (lemma15_gamma2B_eq_min_rectDecomp (toNatMat (neqMat n))).2
  let Aset : Fin n → Finset (Fin K) := fun i => Finset.univ.filter fun k => i ∈ S k
  let Bset : Fin n → Finset (Fin K) := fun j => Finset.univ.filter fun k => j ∈ T k
  have hdisj : ∀ i : Fin n, Disjoint (Aset i) (Bset i) := fun i => by
    rw [Finset.disjoint_left]
    intro k h1 h2
    have hmem := isRectDecomp_mem hdec (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    simp [toNatMat, neqMat] at hmem
  have hcross : ∀ i j : Fin n, i ≠ j → ¬Disjoint (Aset i) (Bset j) := fun i j hij hdj => by
    have h1 : 1 ≤ toNatMat (neqMat n) i j := by simp [toNatMat, neqMat, hij]
    obtain ⟨k, hx, hy⟩ := isRectDecomp_ne_empty_of_pos hdec h1
    exact Finset.disjoint_left.mp hdj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
  have hkx : ∀ i : Fin n, (Aset i).card ≤ rectRowLoad S := fun i => by
    change (Finset.univ.filter fun k : Fin K => i ∈ S k).card ≤ rectRowLoad S
    exact card_filter_le_rectRowLoad S i
  have hky : ∀ j : Fin n, (Bset j).card ≤ rectColLoad T := fun j => by
    change (Finset.univ.filter fun k : Fin K => j ∈ T k).card ≤ rectColLoad T
    exact card_filter_le_rectColLoad T j
  rw [heq]
  exact half_log_le_sqrt_of_bollobas hn Aset Bset hdisj hcross hkx hky

/-- Symmetric rectangle decomposition of the complement `!B` of any blocky matrix `B : X → Y → Bool`
with row load and column load both at most `Nat.clog 2 (min |X| |Y| + 1)`. -/
theorem exists_rectDecomp_not_blocky {X Y : Type*} [Fintype X] [Fintype Y]
    {B : X → Y → Bool} (hB : IsBlocky B) :
    let m := min (Fintype.card X) (Fintype.card Y) + 1
    ∃ (K : ℕ) (S : Fin K → Finset X) (T : Fin K → Finset Y),
      IsRectDecomp (toNatMat fun x y => !B x y) S T ∧
        rectRowLoad S ≤ Nat.clog 2 m ∧ rectColLoad T ≤ Nat.clog 2 m := by
  classical
  dsimp only
  set m := min (Fintype.card X) (Fintype.card Y) + 1
  obtain ⟨fX, fY, hiff⟩ := hB
  -- Pull back `neqMat m` along maps `a : X → Fin m`, `b : Y → Fin m` such that
  -- `B x y = true ↔ a x = b y`.
  have hmaps : ∃ (a : X → Fin m) (b : Y → Fin m), ∀ x y, B x y = true ↔ a x = b y := by
    by_cases hcard : Fintype.card X ≤ Fintype.card Y
    · have hm : m = Fintype.card X + 1 := by simp [m, min_eq_left hcard]
      let eX := Fintype.equivFin X
      -- Map each `x` to the canonical representative of its `fX`-fiber in `Fin |X| ⊆ Fin m`.
      let repX : X → X := fun x => Classical.choose (⟨x, rfl⟩ : ∃ x₀, fX x₀ = fX x)
      have hrep_self (x : X) : fX (repX x) = fX x :=
        Classical.choose_spec (⟨x, rfl⟩ : ∃ x₀, fX x₀ = fX x)
      have hrep_eq {x₁ x₂ : X} (h : fX x₁ = fX x₂) : repX x₁ = repX x₂ := by
        simp only [repX]; congr 1; ext x₀; rw [h]
      let a : X → Fin m := fun x => ⟨(eX (repX x)).1, by omega⟩
      let b : Y → Fin m := fun y =>
        if hy : ∃ x, fX x = fY y then ⟨(eX (repX hy.choose)).1, by omega⟩
        else ⟨Fintype.card X, by omega⟩
      refine ⟨a, b, fun x y => ?_⟩
      rw [hiff]
      constructor
      · intro hxy
        have hy : ∃ x', fX x' = fY y := ⟨x, hxy⟩
        simp only [a, b, hy, ↓reduceDIte, Fin.mk.injEq]
        exact congrArg (fun z => (eX z).1) (hrep_eq (hxy.trans hy.choose_spec.symm))
      · intro heq
        by_cases hy : ∃ x', fX x' = fY y
        · simp only [a, b, hy, ↓reduceDIte, Fin.mk.injEq] at heq
          have heq' : repX x = repX hy.choose := eX.injective (Fin.ext heq)
          have hfx := congrArg fX heq'
          rw [hrep_self, hrep_self] at hfx
          exact hfx.trans hy.choose_spec
        · simp only [a, b, hy, ↓reduceDIte, Fin.mk.injEq] at heq
          have hlt := (eX (repX x)).isLt
          omega
    · have hcard' : Fintype.card Y ≤ Fintype.card X := le_of_not_ge hcard
      have hm : m = Fintype.card Y + 1 := by simp [m, min_eq_right hcard']
      let eY := Fintype.equivFin Y
      let repY : Y → Y := fun y => Classical.choose (⟨y, rfl⟩ : ∃ y₀, fY y₀ = fY y)
      have hrep_self (y : Y) : fY (repY y) = fY y :=
        Classical.choose_spec (⟨y, rfl⟩ : ∃ y₀, fY y₀ = fY y)
      have hrep_eq {y₁ y₂ : Y} (h : fY y₁ = fY y₂) : repY y₁ = repY y₂ := by
        simp only [repY]; congr 1; ext y₀; rw [h]
      let b : Y → Fin m := fun y => ⟨(eY (repY y)).1, by omega⟩
      let a : X → Fin m := fun x =>
        if hx : ∃ y, fY y = fX x then ⟨(eY (repY hx.choose)).1, by omega⟩
        else ⟨Fintype.card Y, by omega⟩
      refine ⟨a, b, fun x y => ?_⟩
      rw [hiff]
      constructor
      · intro hxy
        have hx : ∃ y', fY y' = fX x := ⟨y, hxy.symm⟩
        simp only [a, b, hx, ↓reduceDIte, Fin.mk.injEq]
        exact congrArg (fun z => (eY z).1) (hrep_eq (hx.choose_spec.trans hxy))
      · intro heq
        by_cases hx : ∃ y', fY y' = fX x
        · simp only [a, b, hx, ↓reduceDIte, Fin.mk.injEq] at heq
          have heq' : repY hx.choose = repY y := eY.injective (Fin.ext heq)
          have hfy := congrArg fY heq'
          rw [hrep_self, hrep_self] at hfy
          exact hx.choose_spec.symm.trans hfy
        · simp only [a, b, hx, ↓reduceDIte, Fin.mk.injEq] at heq
          have hlt := (eY (repY y)).isLt
          omega
  obtain ⟨a, b, hab⟩ := hmaps
  obtain ⟨K, S₀, T₀, hdec₀, hr₀, hc₀⟩ := exists_rectDecomp_neqMat m
  let S : Fin K → Finset X := fun k => Finset.univ.filter fun x => a x ∈ S₀ k
  let T : Fin K → Finset Y := fun k => Finset.univ.filter fun y => b y ∈ T₀ k
  refine ⟨K, S, T, isRectDecomp_of_forall fun x y => ?_, ?_, ?_⟩
  · have h1 := isRectDecomp_eq hdec₀ (a x) (b y)
    have hnot : (!B x y) = neqMat m (a x) (b y) := by
      cases hBxy : B x y
      · have hne : a x ≠ b y := fun h => by
          have := (hab x y).mpr h; simp [hBxy] at this
        simp [neqMat, hne]
      · have heq : a x = b y := (hab x y).mp hBxy
        simp [neqMat, heq]
    have hsum : (∑ k : Fin K, if x ∈ S k ∧ y ∈ T k then 1 else 0) =
        ∑ k : Fin K, if a x ∈ S₀ k ∧ b y ∈ T₀ k then 1 else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hax : a x ∈ S₀ k <;> by_cases hby : b y ∈ T₀ k <;> simp [S, T, hax, hby]
    rw [hsum, h1, toNatMat, toNatMat, hnot]
  · exact (rectRowLoad_comap_le S S₀ a fun x k h => (Finset.mem_filter.mp h).2).trans hr₀
  · exact (rectColLoad_comap_le T T₀ b fun y k h => (Finset.mem_filter.mp h).2).trans hc₀

/-- **Corollary 21**: For any blocky matrix `B` on finite domains `X × Y`,
`gamma2B (J - B) ≤ Nat.clog 2 (min |X| |Y| + 1)`. -/
theorem corollary21_gamma2B_not_blocky_le {X Y : Type*} [Fintype X] [Fintype Y]
    {B : X → Y → Bool} (hB : IsBlocky B) :
    gamma2B (toNatMat fun x y => !B x y) ≤
      (Nat.clog 2 (min (Fintype.card X) (Fintype.card Y) + 1) : ℝ) := by
  obtain ⟨K, S, T, hdec, hr, hc⟩ := exists_rectDecomp_not_blocky hB
  set c := Nat.clog 2 (min (Fintype.card X) (Fintype.card Y) + 1)
  have hsq : gamma2BSq (toNatMat fun x y => !B x y) ≤ c * c :=
    (gamma2BSq_le_of_rectDecomp hdec).trans (Nat.mul_le_mul hr hc)
  calc gamma2B (toNatMat fun x y => !B x y)
      = Real.sqrt (gamma2BSq (toNatMat fun x y => !B x y) : ℝ) := rfl
    _ ≤ Real.sqrt ((c : ℝ) * c) := by refine Real.sqrt_le_sqrt ?_; exact_mod_cast hsq
    _ = (c : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg _)

end Lemma20AndCorollary21

end Papers.lipics_itcs_2023_89
