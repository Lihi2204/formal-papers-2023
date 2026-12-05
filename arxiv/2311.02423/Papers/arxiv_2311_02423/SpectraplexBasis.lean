module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Payoff-based learning with matrix multiplicative weights in
   quantum games", arXiv:2311.02423 (v1), https://arxiv.org/abs/2311.02423. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02423.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Classical `(IWE)`, Traceless Hermitian Orthonormal Basis, and Pivot Feasibility

Section 4 (`Body/Estimates.tex`, `Appendix/App-Estimates.tex`) of `arXiv:2311.02423v1`:
1. Classical `(IWE)`: `FiniteGame`, `classicalIWE`, `classicalIWE_unbiased`.
2. Orthonormal basis: `BasisIndex`, `samplingBasisVec`, `tangentSubspace`,
   `samplingBasis`, `finrank_tangentSubspace`, `SignedDirIdx`, `signedSamplingDir`.
3. Pivot feasibility: `refMatrix`, `safetyRadius`, `pivotMatrix`,
   `refMatrix_add_safetyRadius_smul_mem_spectraplex`, `pivotMatrix_add_smul_mem_spectraplex`,
   `norm_refMatrix_sub_le`, `inv_safetyRadius_mul_norm_refMatrix_sub_le`.
-/

public section
noncomputable section
namespace Papers.arxiv_2311_02423
open scoped ComplexOrder Matrix Matrix.Norms.Frobenius

/-! ### Section 1: Classical Importance-Weighted Estimator `(IWE)` -/

/-- A finite normal-form game with player set `ι`, pure action sets `A i`, and payoffs
`u i : (∀ j, A j) → ℝ` (`Body/Estimates.tex:33-48`). -/
structure FiniteGame (ι : Type*) [Fintype ι] (A : ι → Type*) [∀ i, Fintype (A i)] where
  /-- Payoff function `u_i(a)` of player `i` at pure strategy profile `a`. -/
  u : ι → (∀ j, A j) → ℝ
/-- The classical importance-weighted estimator (`\label{eq:IWE}`, `Body/Estimates.tex:36-42`). -/
def classicalIWE {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (G : FiniteGame ι A) (x : ∀ i, A i → ℝ) (i : ι) [DecidableEq (A i)]
    (a : A i) (aHat : ∀ j, A j) : ℝ :=
  ((if a = aHat i then (1 : ℝ) else 0) / x i a) * G.u i aHat
theorem classicalIWE_apply {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (G : FiniteGame ι A) (x : ∀ i, A i → ℝ) (i : ι) [DecidableEq (A i)]
    (a : A i) (aHat : ∀ j, A j) : classicalIWE G x i a aHat =
      ((if a = aHat i then (1 : ℝ) else 0) / x i a) * G.u i aHat := by rfl
/-- Finite-sum expectation identity for `classicalIWE` under positive action weights `x`. -/
theorem sum_prod_mul_classicalIWE {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (G : FiniteGame ι A) {x : ∀ j, A j → ℝ} (hxpos : ∀ j b, 0 < x j b)
    (i : ι) [DecidableEq (A i)] (a : A i) :
    ∑ aHat : (∀ j, A j), (∏ j, x j (aHat j)) * classicalIWE G x i a aHat =
      GameTheory.multilinearPayoff G.u i (Function.update x i (Pi.single a 1)) := by
  rw [GameTheory.multilinearPayoff_apply]; refine Finset.sum_congr rfl fun aHat _ ↦ ?_
  rw [classicalIWE_apply]; by_cases ha : a = aHat i
  · subst ha; simp only [↓reduceIte, one_div]
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ x j (aHat j)) (Finset.mem_univ i)]
    have hprod : ∏ j, Function.update x i (Pi.single (aHat i) (1 : ℝ)) j (aHat j) =
        ∏ j ∈ Finset.univ.erase i, x j (aHat j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
        Pi.single_eq_same, one_mul]
      exact Finset.prod_congr rfl fun j hj ↦ by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hprod]; field_simp [(hxpos i (aHat i)).ne']
  · simp only [ha, ↓reduceIte, zero_div, zero_mul, mul_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Pi.single_eq_of_ne (Ne.symm ha)]),
      zero_mul]
/-- Probability mass function on a finite action type `α` induced by simplex weights `w`. -/
def mixedStrategyPMF {α : Type*} [Fintype α] (w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a, w a = 1) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a))
    (by rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hw0 a, hw1, ENNReal.ofReal_one])
@[simp] theorem mixedStrategyPMF_apply {α : Type*} [Fintype α] (w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a, w a = 1) (a : α) :
    mixedStrategyPMF w hw0 hw1 a = ENNReal.ofReal (w a) := by simp [mixedStrategyPMF]
/-- Unbiasedness of `classicalIWE`: under `∏ j, x j`, `E[classicalIWE G x i a aHat]` equals
player `i`'s mixed payoff when playing pure action `a` against `x_{-i}`. -/
theorem classicalIWE_unbiased {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (G : FiniteGame ι A) {x : ∀ j, A j → ℝ} (hxpos : ∀ j b, 0 < x j b)
    (hxsum : ∀ j, ∑ b, x j b = 1) (i : ι) [DecidableEq (A i)] (a : A i) :
    ∫ aHat, classicalIWE G x i a aHat ∂(MeasureTheory.Measure.pi fun j ↦
      (mixedStrategyPMF (x j) (fun b ↦ (hxpos j b).le) (hxsum j)).toMeasure) =
      GameTheory.multilinearPayoff G.u i (Function.update x i (Pi.single a 1)) := by
  let μj : ∀ j, MeasureTheory.Measure (A j) := fun j ↦
    (mixedStrategyPMF (x j) (fun b ↦ (hxpos j b).le) (hxsum j)).toMeasure
  change ∫ aHat, classicalIWE G x i a aHat ∂(MeasureTheory.Measure.pi μj) = _
  have hreal_sing (aHat : ∀ j, A j) :
      (MeasureTheory.Measure.pi μj).real {aHat} = ∏ j, x j (aHat j) := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.pi_singleton]
    have hsing (j : ι) : μj j {aHat j} = ENNReal.ofReal (x j (aHat j)) := by
      dsimp only [μj]; rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]; simp
    simp_rw [hsing, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun j _ ↦ ENNReal.toReal_ofReal (hxpos j (aHat j)).le
  rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  simp_rw [smul_eq_mul, hreal_sing]; exact sum_prod_mul_classicalIWE G hxpos i a

/-! ### Section 2: Traceless Hermitian Orthonormal Basis (`prop:basis`) -/

/-- Index type for the `(card m)^2 - 1` orthonormal basis elements `E_j`, `e_{kℓ}`, `ẽ_{kℓ}`
(`Body/Estimates.tex`). -/
abbrev BasisIndex (m : Type*) [Fintype m] : Type :=
  Fin (Fintype.card m - 1) ⊕
    {p : Fin (Fintype.card m) × Fin (Fintype.card m) // p.1 < p.2} ⊕
    {p : Fin (Fintype.card m) × Fin (Fintype.card m) // p.1 < p.2}
theorem card_basisIndex (m : Type*) [Fintype m] :
    Fintype.card (BasisIndex m) = Fintype.card m ^ 2 - 1 := by
  simp only [BasisIndex, Fintype.card_sum, Fintype.card_fin]; set d := Fintype.card m
  have heq : {p : Fin d × Fin d // p.1 < p.2} ⊕ {p : Fin d × Fin d // p.1 < p.2} ⊕ Fin d ≃
      Fin d × Fin d :=
    { toFun := fun s ↦ match s with
        | Sum.inl p => p.1 | Sum.inr (Sum.inl p) => (p.1.2, p.1.1) | Sum.inr (Sum.inr a) => (a, a)
      invFun := fun p ↦ if h1 : p.1 < p.2 then Sum.inl ⟨p, h1⟩
        else if h2 : p.2 < p.1 then Sum.inr (Sum.inl ⟨(p.2, p.1), h2⟩) else Sum.inr (Sum.inr p.1)
      left_inv := fun s ↦ by
        rcases s with ⟨⟨a, b⟩, h⟩ | ⟨⟨a, b⟩, h⟩ | a
        exacts [by simp [h], by simp [h, not_lt.mpr h.le], by simp]
      right_inv := fun ⟨a, b⟩ ↦ by
        rcases lt_trichotomy a b with h | rfl | h
        exacts [by simp [h], by simp, by simp [h, not_lt.mpr h.le]] }
  have hc := Fintype.card_congr heq
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc; rw [sq]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · simp [hd] at hc ⊢; omega
  · have : 1 ≤ d * d := Nat.mul_pos hd hd; omega
theorem two_le_card_of_basisIndex {m : Type*} [Fintype m] (e : BasisIndex m) :
    2 ≤ Fintype.card m := by
  rcases e with j | (⟨⟨a, b⟩, h⟩ | ⟨⟨a, b⟩, h⟩)
  · have := j.isLt; omega
  all_goals have := b.isLt; have : a.val < b.val := h; omega
private def invSqrt2 : ℝ := (Real.sqrt 2)⁻¹
private lemma invSqrt2_sq : invSqrt2 * invSqrt2 = 2⁻¹ := by
  rw [invSqrt2, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
private lemma invSqrt2_mul_two : invSqrt2 * 2 = Real.sqrt 2 := by
  rw [invSqrt2, inv_mul_eq_div, div_eq_iff (by positivity : Real.sqrt 2 ≠ 0),
    Real.mul_self_sqrt (by norm_num)]
private def diagScale (j : ℕ) : ℝ := (Real.sqrt (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)))⁻¹
private def diagWeight (j a : ℕ) : ℝ :=
  if a ≤ j then 1 else if a = j + 1 then -((j + 1 : ℕ) : ℝ) else 0
private def finBasisVec (d : ℕ)
    (e : Fin (d - 1) ⊕ {p : Fin d × Fin d // p.1 < p.2} ⊕ {p : Fin d × Fin d // p.1 < p.2}) :
    Matrix (Fin d) (Fin d) ℂ := match e with
  | Sum.inl j => diagScale j.val • Matrix.diagonal (fun a ↦ (diagWeight j.val a.val : ℂ))
  | Sum.inr (Sum.inl p) =>
    (invSqrt2 : ℂ) • (Matrix.single p.1.1 p.1.2 1 + Matrix.single p.1.2 p.1.1 1)
  | Sum.inr (Sum.inr p) =>
    (Complex.I * (invSqrt2 : ℂ)) • (Matrix.single p.1.1 p.1.2 1 - Matrix.single p.1.2 p.1.1 1)
/-- The orthonormal sampling basis vectors `E_j`, `e_{kℓ}`, and `ẽ_{kℓ}` on `Matrix m m ℂ`
(`Body/Estimates.tex:172-184`), indexed by `BasisIndex m` via `Fintype.equivFin m`. -/
def samplingBasisVec (m : Type*) [Fintype m] (e : BasisIndex m) :
    Matrix m m ℂ :=
  (finBasisVec (Fintype.card m) e).submatrix (Fintype.equivFin m) (Fintype.equivFin m)
private lemma submatrix_mul_equiv_self {m : Type*} [Fintype m] (σ : m ≃ Fin (Fintype.card m))
    (M N : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card m)) ℂ) :
    M.submatrix σ σ * N.submatrix σ σ = (M * N).submatrix σ σ := by
  ext a b; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact σ.sum_comp fun x ↦ M (σ a) x * N x (σ b)
private lemma trace_submatrix_equiv {m : Type*} [Fintype m] (σ : m ≃ Fin (Fintype.card m))
    (M : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card m)) ℂ) :
    (M.submatrix σ σ).trace = M.trace := σ.sum_comp fun x ↦ M x x
private lemma trace_mul_single {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (k l : Fin d) (c : ℂ) :
    (A * Matrix.single k l c).trace = c * A l k := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single l (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h.symm])
    (by simp), Finset.sum_eq_single k (fun _ _ h ↦ by simp [h.symm]) (by simp)]
  simp [mul_comm]
private lemma dotProduct_single_mulVec {d : ℕ} (u : Fin d → ℂ) (k l : Fin d) (c : ℂ) :
    star u ⬝ᵥ (Matrix.single k l c).mulVec u = c * star (u k) * u l := by
  simp only [dotProduct, Matrix.mulVec, Matrix.single_apply, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_eq_single k (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h.symm])
    (by simp), Finset.sum_eq_single l (fun _ _ h ↦ by simp [h.symm]) (by simp)]
  simp; ring
private lemma sum_diagWeight_fun {d j : ℕ} (hj : j + 1 < d) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    ∑ a : Fin d, f (diagWeight j a.val) = ((j + 1 : ℕ) : ℝ) * f 1 + f (-((j + 1 : ℕ) : ℝ)) := by
  rw [Fin.sum_univ_eq_sum_range (fun a ↦ f (diagWeight j a)) d,
    ← Finset.sum_subset (Finset.range_mono hj) fun a ha hna ↦ by
      simp only [Finset.mem_range, not_lt] at ha hna
      simp [diagWeight, show ¬a ≤ j by omega, show a ≠ j + 1 by omega, hf0],
    Finset.sum_range_succ]
  have hhead : ∑ a ∈ Finset.range (j + 1), f (diagWeight j a) = ((j + 1 : ℕ) : ℝ) * f 1 := by
    calc ∑ a ∈ Finset.range (j + 1), f (diagWeight j a)
        = ∑ _a ∈ Finset.range (j + 1), f 1 := Finset.sum_congr rfl fun a ha ↦ by
            simp [diagWeight, Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)]
      _ = ((j + 1 : ℕ) : ℝ) * f 1 := by simp
  rw [hhead, show diagWeight j (j + 1) = -((j + 1 : ℕ) : ℝ) by simp [diagWeight]]
private lemma sum_diagWeight {d j : ℕ} (hj : j + 1 < d) :
    ∑ a : Fin d, diagWeight j a.val = 0 := by simpa using sum_diagWeight_fun hj id rfl
private lemma sum_diagWeight_sq {d j : ℕ} (hj : j + 1 < d) :
    ∑ a : Fin d, diagWeight j a.val ^ 2 = ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) := by
  rw [sum_diagWeight_fun hj (· ^ 2) (by norm_num)]; push_cast; ring
private lemma diagWeight_mul_of_lt {j₁ j₂ : ℕ} (hlt : j₁ < j₂) (a : ℕ) :
    diagWeight j₁ a * diagWeight j₂ a = diagWeight j₁ a := by
  by_cases h1 : a ≤ j₁
  · simp [diagWeight, h1, show a ≤ j₂ by omega]
  · by_cases h2 : a = j₁ + 1
    · subst h2; simp [diagWeight, show j₁ + 1 ≤ j₂ by omega]
    · simp [diagWeight, h1, h2]
private lemma trace_mul_finBasisVec_sym {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)
    (p : {p : Fin d × Fin d // p.1 < p.2}) : (B * finBasisVec d (Sum.inr (Sum.inl p))).trace =
      (invSqrt2 : ℂ) * (B p.1.2 p.1.1 + B p.1.1 p.1.2) := by
  simp only [finBasisVec, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
    trace_mul_single, smul_eq_mul, one_mul]
private lemma trace_mul_finBasisVec_skew {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ)
    (p : {p : Fin d × Fin d // p.1 < p.2}) : (B * finBasisVec d (Sum.inr (Sum.inr p))).trace =
      (Complex.I * (invSqrt2 : ℂ)) * (B p.1.2 p.1.1 - B p.1.1 p.1.2) := by
  simp only [finBasisVec, Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub,
    trace_mul_single, smul_eq_mul, one_mul]
private lemma finBasisVec_isHermitian (d : ℕ)
    (e : Fin (d - 1) ⊕ {p : Fin d × Fin d // p.1 < p.2} ⊕ {p : Fin d × Fin d // p.1 < p.2}) :
    (finBasisVec d e).IsHermitian := by
  rcases e with j | (⟨⟨k, l⟩, _⟩ | ⟨⟨k, l⟩, _⟩)
  · ext a b; by_cases hab : a = b
    · subst hab; simp [finBasisVec, Complex.real_smul]
    · simp [finBasisVec, hab, Ne.symm hab]
  · ext a b; simp only [Matrix.conjTranspose_apply, finBasisVec, Matrix.smul_apply,
      Matrix.add_apply, Matrix.single_apply, smul_eq_mul, star_mul', star_add, Complex.star_def,
      Complex.conj_ofReal, apply_ite (starRingEnd ℂ), map_one, map_zero,
      and_comm (a := k = b), and_comm (a := l = b)]
    rw [add_comm (if l = a ∧ k = b then (1 : ℂ) else 0)]
  · ext a b; simp only [Matrix.conjTranspose_apply, finBasisVec, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.single_apply, smul_eq_mul, star_mul', star_sub, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, apply_ite (starRingEnd ℂ), map_one, map_zero,
      and_comm (a := k = b), and_comm (a := l = b)]; ring
private lemma trace_finBasisVec (d : ℕ)
    (e : Fin (d - 1) ⊕ {p : Fin d × Fin d // p.1 < p.2} ⊕ {p : Fin d × Fin d // p.1 < p.2}) :
    (finBasisVec d e).trace = 0 := by
  have hsing (k l : Fin d) (hne : k ≠ l) (c : ℂ) : (Matrix.single k l c).trace = 0 := by
    simp [Matrix.trace, show ∀ a : Fin d, ¬(k = a ∧ l = a) from
      fun a ⟨h1, h2⟩ ↦ hne (h1.trans h2.symm)]
  rcases e with j | (⟨⟨k, l⟩, hkl⟩ | ⟨⟨k, l⟩, hkl⟩)
  · have hj : j.val + 1 < d := by have := j.isLt; omega
    simp only [finBasisVec, Matrix.trace_smul, Matrix.trace_diagonal, Complex.real_smul,
      ← Complex.ofReal_sum, sum_diagWeight hj, Complex.ofReal_zero, mul_zero]
  · simp [finBasisVec, Matrix.trace_add, hsing k l hkl.ne, hsing l k hkl.ne']
  · simp [finBasisVec, Matrix.trace_sub, hsing k l hkl.ne, hsing l k hkl.ne']
private lemma trace_finBasisVec_mul_self (d : ℕ)
    (e : Fin (d - 1) ⊕ {p : Fin d × Fin d // p.1 < p.2} ⊕ {p : Fin d × Fin d // p.1 < p.2}) :
    (finBasisVec d e * finBasisVec d e).trace = 1 := by
  have h2 : ((invSqrt2 : ℂ) * (invSqrt2 : ℂ)) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, invSqrt2_sq, Complex.ofReal_inv]; norm_num
  rcases e with j | (p | p)
  · have hj : j.val + 1 < d := by have := j.isLt; omega
    have hpos : (0 : ℝ) < ((j.val + 1 : ℕ) : ℝ) * ((j.val + 2 : ℕ) : ℝ) := by positivity
    rw [finBasisVec, Matrix.smul_mul, Matrix.mul_smul, Matrix.diagonal_mul_diagonal,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_diagonal, Complex.real_smul,
      Complex.real_smul]
    simp only [← sq, ← Complex.ofReal_pow, ← Complex.ofReal_sum, sum_diagWeight_sq hj]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_assoc, ← sq,
      show diagScale j.val ^ 2 = (((j.val + 1 : ℕ) : ℝ) * ((j.val + 2 : ℕ) : ℝ))⁻¹ by
        dsimp only [diagScale]; rw [inv_pow, Real.sq_sqrt hpos.le],
      inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  · rw [trace_mul_finBasisVec_sym]; simp only [finBasisVec, Matrix.smul_apply, Matrix.add_apply,
      Matrix.single_apply, smul_eq_mul, p.2.ne, p.2.ne', and_self, ↓reduceIte, add_zero, zero_add]
    calc _ = 2 * ((invSqrt2 : ℂ) * (invSqrt2 : ℂ)) := by ring
      _ = 1 := by rw [h2]; norm_num
  · rw [trace_mul_finBasisVec_skew]; simp only [finBasisVec, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.single_apply, smul_eq_mul, p.2.ne, p.2.ne', and_self, ↓reduceIte, zero_sub, sub_zero]
    calc _ = -(2 : ℂ) * (Complex.I * Complex.I) * ((invSqrt2 : ℂ) * (invSqrt2 : ℂ)) := by ring
      _ = 1 := by rw [Complex.I_mul_I, h2]; norm_num
private lemma finBasisVec_offdiag_zero {d : ℕ} (p₂ : {p : Fin d × Fin d // p.1 < p.2})
    {e₁ : Fin (d - 1) ⊕ {p : Fin d × Fin d // p.1 < p.2} ⊕ {p : Fin d × Fin d // p.1 < p.2}}
    (hdisj : match e₁ with
      | Sum.inl _ => True
      | Sum.inr (Sum.inl p₁) => p₁ ≠ p₂
      | Sum.inr (Sum.inr p₁) => p₁ ≠ p₂) :
    finBasisVec d e₁ p₂.1.2 p₂.1.1 = 0 ∧ finBasisVec d e₁ p₂.1.1 p₂.1.2 = 0 := by
  rcases e₁ with j₁ | (p₁ | p₁)
  · simp [finBasisVec, p₂.2.ne, p₂.2.ne']
  all_goals
    have h1 : ¬(p₁.1.1 = p₂.1.2 ∧ p₁.1.2 = p₂.1.1) :=
      fun ⟨a, b⟩ ↦ lt_asymm p₁.2 (by rw [a, b]; exact p₂.2)
    have h2 : ¬(p₁.1.2 = p₂.1.1 ∧ p₁.1.1 = p₂.1.2) :=
      fun ⟨a, b⟩ ↦ lt_asymm p₁.2 (by rw [a, b]; exact p₂.2)
    have h3 : ¬(p₁.1.1 = p₂.1.1 ∧ p₁.1.2 = p₂.1.2) :=
      fun ⟨a, b⟩ ↦ hdisj (Subtype.ext (Prod.ext a b))
    have h4 : ¬(p₁.1.2 = p₂.1.2 ∧ p₁.1.1 = p₂.1.1) :=
      fun ⟨a, b⟩ ↦ hdisj (Subtype.ext (Prod.ext b a))
    simp [finBasisVec, h1, h2, h3, h4]
private lemma trace_finBasisVec_mul_ne (d : ℕ)
    {e₁ e₂ : Fin (d - 1) ⊕ {p : Fin d × Fin d // p.1 < p.2} ⊕ {p : Fin d × Fin d // p.1 < p.2}}
    (hne : e₁ ≠ e₂) : (finBasisVec d e₁ * finBasisVec d e₂).trace = 0 := by
  have hdiag_lt (j₁ j₂ : Fin (d - 1)) (hjt : j₁ < j₂) :
      (finBasisVec d (Sum.inl j₁) * finBasisVec d (Sum.inl j₂)).trace = 0 := by
    have hj₁ : j₁.val + 1 < d := by have := j₁.isLt; omega
    simp only [finBasisVec, Matrix.smul_mul, Matrix.mul_smul, Matrix.diagonal_mul_diagonal,
      Matrix.trace_smul, Matrix.trace_diagonal, Complex.real_smul, ← Complex.ofReal_mul,
      diagWeight_mul_of_lt hjt, ← Complex.ofReal_sum, sum_diagWeight hj₁, Complex.ofReal_zero,
      mul_zero]
  have hsym {e₁} (p : {p : Fin d × Fin d // p.1 < p.2})
      (hd : finBasisVec d e₁ p.1.2 p.1.1 = 0 ∧ finBasisVec d e₁ p.1.1 p.1.2 = 0) :
      (finBasisVec d e₁ * finBasisVec d (Sum.inr (Sum.inl p))).trace = 0 := by
    rw [trace_mul_finBasisVec_sym, hd.1, hd.2, add_zero, mul_zero]
  have hskew {e₁} (p : {p : Fin d × Fin d // p.1 < p.2})
      (hd : finBasisVec d e₁ p.1.2 p.1.1 = 0 ∧ finBasisVec d e₁ p.1.1 p.1.2 = 0) :
      (finBasisVec d e₁ * finBasisVec d (Sum.inr (Sum.inr p))).trace = 0 := by
    rw [trace_mul_finBasisVec_skew, hd.1, hd.2, sub_zero, mul_zero]
  rcases e₁ with j₁ | (p₁ | p₁) <;> rcases e₂ with j₂ | (p₂ | p₂)
  · rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    exacts [hdiag_lt j₁ j₂ hlt, absurd rfl hne,
      by rw [Matrix.trace_mul_comm]; exact hdiag_lt j₂ j₁ hgt]
  · exact hsym p₂ (finBasisVec_offdiag_zero p₂ (e₁ := Sum.inl j₁) trivial)
  · exact hskew p₂ (finBasisVec_offdiag_zero p₂ (e₁ := Sum.inl j₁) trivial)
  · rw [Matrix.trace_mul_comm]
    exact hsym p₁ (finBasisVec_offdiag_zero p₁ (e₁ := Sum.inl j₂) trivial)
  · exact hsym p₂ (finBasisVec_offdiag_zero p₂ (e₁ := Sum.inr (Sum.inl p₁))
      fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inl) h))
  · by_cases hpq : p₁ = p₂
    · subst hpq; rw [trace_mul_finBasisVec_skew]; simp [finBasisVec, p₁.2.ne, p₁.2.ne']
    · exact hskew p₂ (finBasisVec_offdiag_zero p₂ (e₁ := Sum.inr (Sum.inl p₁)) hpq)
  · rw [Matrix.trace_mul_comm]
    exact hskew p₁ (finBasisVec_offdiag_zero p₁ (e₁ := Sum.inl j₂) trivial)
  · by_cases hpq : p₁ = p₂
    · subst hpq; rw [trace_mul_finBasisVec_sym]; simp [finBasisVec, p₁.2.ne, p₁.2.ne']
    · exact hsym p₂ (finBasisVec_offdiag_zero p₂ (e₁ := Sum.inr (Sum.inr p₁)) hpq)
  · exact hskew p₂ (finBasisVec_offdiag_zero p₂ (e₁ := Sum.inr (Sum.inr p₁))
      fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inr) h))
theorem samplingBasisVec_isHermitian (m : Type*) [Fintype m] (e : BasisIndex m) :
    (samplingBasisVec m e).IsHermitian :=
  (finBasisVec_isHermitian (Fintype.card m) e).submatrix (Fintype.equivFin m)
theorem trace_samplingBasisVec (m : Type*) [Fintype m] (e : BasisIndex m) :
    (samplingBasisVec m e).trace = 0 := by
  rw [samplingBasisVec, trace_submatrix_equiv, trace_finBasisVec]
theorem samplingBasisVec_mem_tangentSpace (m : Type*) [Fintype m]
    (e : BasisIndex m) : samplingBasisVec m e ∈ tangentSpace m :=
  mem_tangentSpace_iff.mpr ⟨samplingBasisVec_isHermitian m e, trace_samplingBasisVec m e⟩
theorem re_trace_samplingBasisVec_mul_self (m : Type*) [Fintype m]
    (e : BasisIndex m) : RCLike.re (samplingBasisVec m e * samplingBasisVec m e).trace = 1 := by
  rw [samplingBasisVec, submatrix_mul_equiv_self, trace_submatrix_equiv,
    trace_finBasisVec_mul_self, RCLike.one_re]
theorem re_trace_samplingBasisVec_mul_ne (m : Type*) [Fintype m]
    {e₁ e₂ : BasisIndex m} (hne : e₁ ≠ e₂) :
    RCLike.re (samplingBasisVec m e₁ * samplingBasisVec m e₂).trace = 0 := by
  rw [samplingBasisVec, samplingBasisVec, submatrix_mul_equiv_self, trace_submatrix_equiv,
    trace_finBasisVec_mul_ne _ hne, map_zero]
private lemma ofReal_norm_sq_eq_trace_conjTranspose_mul {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) : ((‖A‖ ^ 2 : ℝ) : ℂ) = (Aᴴ * A).trace := by
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
  push_cast; rfl
@[simp] theorem norm_samplingBasisVec (m : Type*) [Fintype m] [DecidableEq m] (e : BasisIndex m) :
    ‖samplingBasisVec m e‖ = 1 := by
  have h1 := ofReal_norm_sq_eq_trace_conjTranspose_mul (samplingBasisVec m e)
  rw [(samplingBasisVec_isHermitian m e).eq] at h1
  have hsq : ‖samplingBasisVec m e‖ ^ 2 = 1 := by
    rw [← RCLike.ofReal_re (K := ℂ) (‖samplingBasisVec m e‖ ^ 2)]
    exact (congrArg RCLike.re h1).trans (re_trace_samplingBasisVec_mul_self m e)
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
/-- The traceless Hermitian subspace `tangentSpace m` as a real `Submodule ℝ (Matrix m m ℂ)`. -/
def tangentSubspace (m : Type*) [Fintype m] : Submodule ℝ (Matrix m m ℂ) where
  carrier := tangentSpace m
  add_mem' {A B} hA hB := by
    rw [mem_tangentSpace_iff] at hA hB ⊢
    exact ⟨hA.1.add hB.1, by rw [Matrix.trace_add, hA.2, hB.2, add_zero]⟩
  zero_mem' := mem_tangentSpace_iff.mpr ⟨Matrix.isHermitian_zero, Matrix.trace_zero m ℂ⟩
  smul_mem' c {A} hA := by
    rw [mem_tangentSpace_iff] at hA ⊢
    exact ⟨hA.1.smul (IsSelfAdjoint.all c), by rw [Matrix.trace_smul, hA.2, smul_zero]⟩
@[simp] theorem mem_tangentSubspace_iff {m : Type*} [Fintype m] {Z : Matrix m m ℂ} :
    Z ∈ tangentSubspace m ↔ Z ∈ tangentSpace m := Iff.rfl
theorem samplingBasisVec_mem_tangentSubspace (m : Type*) [Fintype m]
    (e : BasisIndex m) : samplingBasisVec m e ∈ tangentSubspace m :=
  samplingBasisVec_mem_tangentSpace m e
private lemma re_trace_sum_smul_samplingBasisVec {m : Type*} [Fintype m]
    (c : BasisIndex m → ℝ) (e₀ : BasisIndex m) :
    RCLike.re ((∑ e : BasisIndex m, c e • samplingBasisVec m e) * samplingBasisVec m e₀).trace =
      c e₀ := by
  rw [Finset.sum_mul, Matrix.trace_sum, map_sum]
  simp only [Matrix.smul_mul, Matrix.trace_smul, RCLike.smul_re]
  rw [Finset.sum_eq_single e₀ (fun e _ he ↦ by simp [re_trace_samplingBasisVec_mul_ne m he])
    (fun hmem ↦ (hmem (Finset.mem_univ e₀)).elim), re_trace_samplingBasisVec_mul_self, mul_one]
theorem linearIndependent_samplingBasisVec (m : Type*) [Fintype m] :
    LinearIndependent ℝ (samplingBasisVec m) := by
  rw [Fintype.linearIndependent_iff]; intro c hc e₀
  rw [← re_trace_sum_smul_samplingBasisVec c e₀, hc, zero_mul, Matrix.trace_zero, map_zero]

private lemma eq_zero_of_tangent_orth {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (htr : H.trace = 0)
    (horth : ∀ e, RCLike.re (H * finBasisVec d e).trace = 0) : H = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Subsingleton.elim H 0
  · have hsqrt_ne : Real.sqrt 2 ≠ 0 := by positivity
    have hlt (k l : Fin d) (hkl : k < l) : H k l = 0 := by
      have hkl_conj : H l k = star (H k l) := by rw [← Matrix.conjTranspose_apply, hH.eq]
      have h1 := horth (Sum.inr (Sum.inl ⟨(k, l), hkl⟩))
      have h2 := horth (Sum.inr (Sum.inr ⟨(k, l), hkl⟩))
      rw [trace_mul_finBasisVec_sym, hkl_conj] at h1
      rw [trace_mul_finBasisVec_skew, hkl_conj] at h2
      simp only [Complex.star_def, RCLike.re_eq_complex_re, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.add_re, Complex.sub_re, Complex.sub_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, zero_sub, sub_zero] at h1 h2
      have hre0 : Real.sqrt 2 * (H k l).re = 0 := by rw [← invSqrt2_mul_two]; linarith
      have him0 : Real.sqrt 2 * (H k l).im = 0 := by rw [← invSqrt2_mul_two]; linarith
      exact Complex.ext ((mul_eq_zero.mp hre0).resolve_left hsqrt_ne)
        ((mul_eq_zero.mp him0).resolve_left hsqrt_ne)
    let c₀ : ℝ := (H ⟨0, hd⟩ ⟨0, hd⟩).re
    have hdiag_eq : ∀ n (hn : n < d), (H ⟨n, hn⟩ ⟨n, hn⟩).re = c₀ := by
      intro n; induction n using Nat.strong_induction_on with | ind n ih =>
      intro hn; rcases n with _ | j
      · rfl
      · have hj_tr : RCLike.re (H * finBasisVec d (Sum.inl ⟨j, by omega⟩)).trace =
            diagScale j * ∑ k : Fin d, (H k k).re * diagWeight j k.val := by
          rw [finBasisVec, Matrix.mul_smul, Matrix.trace_smul, RCLike.smul_re]; congr 1
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
            mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by simp
        have h0 := horth (Sum.inl ⟨j, by omega⟩); rw [hj_tr] at h0
        have hsc : (0 : ℝ) < diagScale j := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
        have hz : ∑ k : Fin d, c₀ * diagWeight j k.val = 0 := by
          rw [← Finset.mul_sum, sum_diagWeight (by omega : j + 1 < d), mul_zero]
        have hsum0 : ∑ k : Fin d, ((H k k).re - c₀) * diagWeight j k.val = 0 := by
          simpa only [sub_mul, Finset.sum_sub_distrib, hz, sub_zero] using
            (mul_eq_zero.mp h0).resolve_left hsc.ne'
        rw [Finset.sum_eq_single ⟨j + 1, hn⟩] at hsum0
        · rw [show diagWeight j (j + 1) = -((j + 1 : ℕ) : ℝ) by simp [diagWeight]] at hsum0
          linarith [(mul_eq_zero.mp hsum0).resolve_right (neg_ne_zero.mpr (by positivity))]
        · intro k _ hk; by_cases hklt : k.val ≤ j
          · rw [show (H k k).re = c₀ from ih k.val (by omega) k.isLt, sub_self, zero_mul]
          · simp [diagWeight, hklt, show k.val ≠ j + 1 from fun h ↦ hk (Fin.ext h)]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have htr_re : (d : ℝ) * c₀ = 0 := by
      have hsum : ∑ a : Fin d, (H a a).re = RCLike.re H.trace := by
        simp [Matrix.trace, Matrix.diag_apply, map_sum]
      rw [Finset.sum_congr rfl fun a _ ↦ hdiag_eq a.val a.isLt, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      rw [hsum, htr, map_zero]
    have hc₀ : c₀ = 0 := (mul_eq_zero.mp htr_re).resolve_left (Nat.cast_ne_zero.mpr hd.ne')
    ext a b; rcases lt_trichotomy a b with h | rfl | h
    · exact hlt a b h
    · have him : (H a a).im = 0 := by
        have hst : star (H a a) = H a a := by rw [← Matrix.conjTranspose_apply, hH.eq]
        have := congrArg Complex.im hst; simp at this; linarith
      exact Complex.ext ((hdiag_eq a.val a.isLt).trans hc₀) him
    · rw [show H a b = star (H b a) from by rw [← Matrix.conjTranspose_apply, hH.eq],
        hlt b a h, star_zero]; simp
/-- **Proposition 1 (`prop:basis`)**: orthogonal projection expansion reproduces
`projTraceless A`. -/
theorem sum_re_trace_smul_samplingBasisVec_eq_projTraceless {m : Type*} [Fintype m]
    [DecidableEq m] (A : Matrix m m ℂ) :
    ∑ e : BasisIndex m, RCLike.re (A * samplingBasisVec m e).trace • samplingBasisVec m e =
      projTraceless A := by
  set H : Matrix m m ℂ := (2⁻¹ : ℝ) • (A + Aᴴ)
  have hre_A (e : BasisIndex m) : RCLike.re (A * samplingBasisVec m e).trace =
      RCLike.re (projTraceless A * samplingBasisVec m e).trace := by
    have hre_adj : RCLike.re (Aᴴ * samplingBasisVec m e).trace =
        RCLike.re (A * samplingBasisVec m e).trace := by
      rw [← Matrix.trace_mul_comm]; nth_rw 1 [← (samplingBasisVec_isHermitian m e).eq]
      rw [← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, Complex.star_def,
        RCLike.re_eq_complex_re, Complex.conj_re]
    have hre_H : RCLike.re (A * samplingBasisVec m e).trace =
        RCLike.re (H * samplingBasisVec m e).trace := by
      simp only [H, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
        RCLike.smul_re, map_add, hre_adj]; ring
    have htr1 : (((Fintype.card m : ℝ)⁻¹ * RCLike.re H.trace) • (1 : Matrix m m ℂ) *
        samplingBasisVec m e).trace = 0 := by
      rw [Matrix.smul_mul, one_mul, Matrix.trace_smul, trace_samplingBasisVec, smul_zero]
    rw [hre_H, projTraceless_def A, sub_mul, Matrix.trace_sub, htr1, sub_zero]
  simp_rw [hre_A]; set Z : Matrix m m ℂ := projTraceless A
  set P : Matrix m m ℂ := ∑ e : BasisIndex m,
    RCLike.re (Z * samplingBasisVec m e).trace • samplingBasisVec m e
  set R : Matrix m m ℂ := Z - P
  have hR : R ∈ tangentSpace m := (tangentSubspace m).sub_mem (projTraceless_mem_tangentSpace A)
    ((tangentSubspace m).sum_mem fun e _ ↦
      (tangentSubspace m).smul_mem _ (samplingBasisVec_mem_tangentSubspace m e))
  have horth_R (e₀ : BasisIndex m) : RCLike.re (R * samplingBasisVec m e₀).trace = 0 := by
    rw [show R = Z - P from rfl, sub_mul, Matrix.trace_sub, map_sub,
      re_trace_sum_smul_samplingBasisVec, sub_self]
  let σ := Fintype.equivFin m
  let R₀ : Matrix (Fin (Fintype.card m)) (Fin (Fintype.card m)) ℂ := R.submatrix σ.symm σ.symm
  have hR₀_sub : R = R₀.submatrix σ σ := by ext a b; simp [R₀]
  have hR₀ : R₀ = 0 := by
    refine eq_zero_of_tangent_orth ((mem_tangentSpace_iff.mp hR).1.submatrix σ.symm) ?_ ?_
    · rw [← trace_submatrix_equiv σ R₀, ← hR₀_sub]; exact (mem_tangentSpace_iff.mp hR).2
    · intro e; rw [show (R₀ * finBasisVec (Fintype.card m) e).trace =
          (R * samplingBasisVec m e).trace by
        rw [← trace_submatrix_equiv σ (R₀ * finBasisVec (Fintype.card m) e),
          ← submatrix_mul_equiv_self σ, ← hR₀_sub]; rfl]; exact horth_R e
  exact (sub_eq_zero.mp (show R = 0 by ext a b; simp [hR₀_sub, hR₀])).symm
/-- **Proposition 1 (`prop:basis`)**: `samplingBasisVec m` forms a `Module.Basis` of
`tangentSubspace m` over `ℝ`. -/
def samplingBasis (m : Type*) [Fintype m] [DecidableEq m] :
    Module.Basis (BasisIndex m) ℝ (tangentSubspace m) :=
  let v : BasisIndex m → tangentSubspace m := fun e ↦
    ⟨samplingBasisVec m e, samplingBasisVec_mem_tangentSubspace m e⟩
  have hcomp : (tangentSubspace m).subtype ∘ v = samplingBasisVec m := funext fun _ ↦ rfl
  Module.Basis.mk
    (LinearIndependent.of_comp (tangentSubspace m).subtype
      (hcomp.symm ▸ linearIndependent_samplingBasisVec m))
    (by
      rintro ⟨Z, hZ⟩ _
      have hspan : (⟨Z, hZ⟩ : tangentSubspace m) = ∑ e : BasisIndex m,
          RCLike.re (Z * samplingBasisVec m e).trace • v e := Subtype.ext <| by
        simpa only [Submodule.coe_sum, SetLike.val_smul, v] using
          ((sum_re_trace_smul_samplingBasisVec_eq_projTraceless Z).trans
            (projTraceless_eq_self hZ)).symm
      rw [hspan]; exact Submodule.sum_mem _ fun e _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩))
/-- **Proposition 1 (`prop:basis`)**: `Module.finrank ℝ (tangentSubspace m) = card m ^ 2 - 1`. -/
theorem finrank_tangentSubspace (m : Type*) [Fintype m] :
    Module.finrank ℝ (tangentSubspace m) = Fintype.card m ^ 2 - 1 := by
  classical
  exact (Module.finrank_eq_card_basis (samplingBasis m)).trans (card_basisIndex m)
/-- Index type `BasisIndex m × Bool` for the `2 * ((card m)^2 - 1)` signed sampling directions. -/
abbrev SignedDirIdx (m : Type*) [Fintype m] : Type := BasisIndex m × Bool
theorem card_signedDirIdx (m : Type*) [Fintype m] :
    Fintype.card (SignedDirIdx m) = 2 * (Fintype.card m ^ 2 - 1) := by
  rw [Fintype.card_prod, card_basisIndex, Fintype.card_bool, mul_comm]
/-- Signed sampling direction `Z = ±E` (`Body/Estimates.tex:193`). -/
def signedSamplingDir (m : Type*) [Fintype m] (s : SignedDirIdx m) :
    Matrix m m ℂ := if s.2 then samplingBasisVec m s.1 else -samplingBasisVec m s.1
theorem signedSamplingDir_mem_tangentSpace (m : Type*) [Fintype m]
    (s : SignedDirIdx m) : signedSamplingDir m s ∈ tangentSpace m := by
  rw [signedSamplingDir]; split_ifs
  · exact samplingBasisVec_mem_tangentSpace m s.1
  · exact (tangentSubspace m).neg_mem (samplingBasisVec_mem_tangentSubspace m s.1)
@[simp] theorem norm_signedSamplingDir (m : Type*) [Fintype m]
    (s : SignedDirIdx m) : ‖signedSamplingDir m s‖ = 1 := by
  classical
  cases hb : s.2 <;> simp [signedSamplingDir, hb]
theorem sum_signedSamplingDir_eq_zero (m : Type*) [Fintype m] :
    ∑ s : SignedDirIdx m, signedSamplingDir m s = 0 := by
  rw [Fintype.sum_prod_type]; exact Finset.sum_eq_zero fun e _ ↦ by simp [signedSamplingDir]
theorem sum_re_trace_smul_signedSamplingDir (m : Type*) [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) :
    ∑ s : SignedDirIdx m, RCLike.re (A * signedSamplingDir m s).trace • signedSamplingDir m s =
      (2 : ℝ) • projTraceless A := by
  rw [Fintype.sum_prod_type]
  have hterm (e : BasisIndex m) : (∑ b : Bool, RCLike.re (A * signedSamplingDir m (e, b)).trace •
      signedSamplingDir m (e, b)) =
      (2 : ℝ) • (RCLike.re (A * samplingBasisVec m e).trace • samplingBasisVec m e) := by
    simp [signedSamplingDir, two_smul]
  simp_rw [hterm, ← Finset.smul_sum, sum_re_trace_smul_samplingBasisVec_eq_projTraceless]

/-! ### Section 3: Reference Point, Safety Radius, and Pivot Feasibility (`prop:adjustment`) -/

/-- The maximally mixed reference matrix `R = (card m)⁻¹ • 1` (`Body/Estimates.tex:210`). -/
def refMatrix (m : Type*) [Fintype m] [DecidableEq m] : Matrix m m ℂ := (Fintype.card m : ℝ)⁻¹ • 1
theorem refMatrix_def (m : Type*) [Fintype m] [DecidableEq m] :
    refMatrix m = (Fintype.card m : ℝ)⁻¹ • 1 := by rfl
/-- Exact safety radius `r = min ((card m * (card m - 1))^{-1/2}) (√2 / card m)`. -/
def safetyRadius (m : Type*) [Fintype m] : ℝ :=
  min (Real.sqrt ((Fintype.card m : ℝ) * ((Fintype.card m : ℝ) - 1)))⁻¹
    (Real.sqrt 2 / Fintype.card m)
theorem safetyRadius_def (m : Type*) [Fintype m] :
    safetyRadius m = min (Real.sqrt ((Fintype.card m : ℝ) * ((Fintype.card m : ℝ) - 1)))⁻¹
      (Real.sqrt 2 / Fintype.card m) := by rfl
/-- The interior-shifted pivot state `ρ^(δ) = ρ + (δ / r) • (R - ρ)`. -/
def pivotMatrix (m : Type*) [Fintype m] [DecidableEq m] (ρ : Matrix m m ℂ) (δ : ℝ) :
    Matrix m m ℂ := ρ + (δ / safetyRadius m) • (refMatrix m - ρ)
theorem pivotMatrix_def (m : Type*) [Fintype m] [DecidableEq m] (ρ : Matrix m m ℂ) (δ : ℝ) :
    pivotMatrix m ρ δ = ρ + (δ / safetyRadius m) • (refMatrix m - ρ) := by rfl
/-- Joint reference profile `R = (R_i)_{i ∈ ι}` in `JointMatrix d`. -/
def jointRefMatrix {ι : Type*} (d : ι → Type*) [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] :
    JointMatrix d := WithLp.toLp 2 fun i ↦ refMatrix (d i)
@[simp] theorem jointRefMatrix_apply {ι : Type*} (d : ι → Type*) [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] (i : ι) : jointRefMatrix d i = refMatrix (d i) := by rfl
/-- Joint interior-shifted pivot profile `X^(δ) = (X_i^(δ))_{i ∈ ι}` in `JointMatrix d`. -/
def jointPivot {ι : Type*} (d : ι → Type*) [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (X : JointMatrix d) (δ : ℝ) : JointMatrix d :=
  WithLp.toLp 2 fun i ↦ pivotMatrix (d i) (X i) δ
@[simp] theorem jointPivot_apply {ι : Type*} (d : ι → Type*) [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] (X : JointMatrix d) (δ : ℝ) (i : ι) :
    jointPivot d X δ i = pivotMatrix (d i) (X i) δ := by rfl
theorem refMatrix_mem_spectraplex (m : Type*) [Fintype m] [DecidableEq m] [Nonempty m] :
    refMatrix m ∈ spectraplex m :=
  mem_spectraplex_iff.mpr Matrix.isDensityMatrix_inv_card_smul_one
theorem posDef_refMatrix (m : Type*) [Fintype m] [DecidableEq m] [Nonempty m] :
    (refMatrix m).PosDef := Matrix.posDef_inv_card_smul_one
theorem jointRefMatrix_mem_jointSpectraplex {ι : Type*} (d : ι → Type*) [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] [∀ i, Nonempty (d i)] :
    jointRefMatrix d ∈ jointSpectraplex d :=
  mem_jointSpectraplex_iff.mpr fun i ↦ mem_spectraplex_iff.mp (refMatrix_mem_spectraplex (d i))
theorem safetyRadius_eq_inv_sqrt {m : Type*} [Fintype m] (hm : 2 ≤ Fintype.card m) :
    safetyRadius m = (Real.sqrt ((Fintype.card m : ℝ) * ((Fintype.card m : ℝ) - 1)))⁻¹ := by
  have hd : (2 : ℝ) ≤ Fintype.card m := by exact_mod_cast hm
  have hle : (Fintype.card m : ℝ) / Real.sqrt 2 ≤
      Real.sqrt ((Fintype.card m : ℝ) * ((Fintype.card m : ℝ) - 1)) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Fintype.card m : ℝ) / Real.sqrt 2)]
    exact Real.sqrt_le_sqrt (by rw [div_pow, Real.sq_sqrt (by norm_num)]; nlinarith)
  exact min_eq_left ((inv_anti₀ (by positivity) hle).trans_eq (by rw [inv_div]))
theorem pos_safetyRadius {m : Type*} [Fintype m] (hm : 2 ≤ Fintype.card m) :
    0 < safetyRadius m := by
  rw [safetyRadius_eq_inv_sqrt hm]; have hd : (2 : ℝ) ≤ Fintype.card m := by exact_mod_cast hm
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by nlinarith))
private lemma posSemidef_fin_ref_add_diag (d : ℕ) (hd : 2 ≤ d) (r : ℝ) (hr0 : 0 ≤ r)
    (hr1 : r ≤ (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)))⁻¹) (j : Fin (d - 1)) (sgn : Bool) :
    ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) +
      (if sgn then r else -r) • finBasisVec d (Sum.inl j)).PosSemidef := by
  let s : ℝ := if sgn then r else -r
  have hmat : ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) + s • finBasisVec d (Sum.inl j)) =
      Matrix.diagonal fun k ↦
        (((d : ℝ)⁻¹ + s * diagScale j.val * diagWeight j.val k.val : ℝ) : ℂ) := by
    ext a b; by_cases hab : a = b
    · subst hab; simp [finBasisVec, Complex.real_smul, mul_assoc]
    · simp [finBasisVec, hab]
  rw [hmat]; refine Matrix.PosSemidef.diagonal fun k ↦ Complex.zero_le_real.mpr ?_
  let n : ℝ := ((j.val + 1 : ℕ) : ℝ); have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn1 : (1 : ℝ) ≤ n := by simp only [n]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hnd : n + 1 ≤ d := by
    have := j.isLt; simp only [n]; exact_mod_cast (by omega : j.val + 2 ≤ d)
  have hden2 : (0 : ℝ) < Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) := Real.sqrt_pos.mpr (by nlinarith)
  have hsc : n * diagScale j.val ≤ Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) / d := by
    have hprod : (d : ℝ) * n ≤
        Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) * Real.sqrt (n * (n + 1)) := by
      have : 0 ≤ (d : ℝ) * n * ((d : ℝ) - n - 1) := mul_nonneg (by positivity) (by linarith)
      rw [← Real.sqrt_mul (by nlinarith), ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ d * n)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    rw [diagScale, show (((j.val + 1 : ℕ) : ℝ) * ((j.val + 2 : ℕ) : ℝ)) = n * (n + 1) by
        simp only [n]; push_cast; ring,
      mul_inv_le_iff₀ (Real.sqrt_pos.mpr (by positivity)), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    linarith
  have hdsc : 0 ≤ diagScale j.val := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hrn : r * diagScale j.val * n ≤ (d : ℝ)⁻¹ := calc
    r * diagScale j.val * n = r * (n * diagScale j.val) := by ring
    _ ≤ (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)))⁻¹ *
        (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1)) / d) :=
        mul_le_mul hr1 hsc (mul_nonneg (by positivity) hdsc) (inv_nonneg.mpr hden2.le)
    _ = (d : ℝ)⁻¹ := by rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hden2.ne', one_mul]
  have hdw : |diagWeight j.val k.val| ≤ n := by
    dsimp only [diagWeight]; split_ifs
    · simpa using hn1
    · simp only [n, abs_neg]; rw [abs_of_nonneg (by positivity)]
    · simp only [abs_zero]; positivity
  have hbound : |s * diagScale j.val * diagWeight j.val k.val| ≤ (d : ℝ)⁻¹ := by
    rw [abs_mul, abs_mul, show |s| = r by cases sgn <;> simp [s, abs_of_nonneg hr0],
      abs_of_nonneg hdsc]
    exact (mul_le_mul_of_nonneg_left hdw (mul_nonneg hr0 hdsc)).trans hrn
  linarith [neg_abs_le (s * diagScale j.val * diagWeight j.val k.val)]
private lemma posSemidef_fin_ref_add_offdiag (d : ℕ) (hd : 2 ≤ d) (r : ℝ) (hr0 : 0 ≤ r)
    (hr2 : r ≤ Real.sqrt 2 / d) (p : {p : Fin d × Fin d // p.1 < p.2}) (symSkew sgn : Bool) :
    ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) + (if sgn then r else -r) • finBasisVec d
      (if symSkew then Sum.inr (Sum.inl p) else Sum.inr (Sum.inr p))).PosSemidef := by
  rcases p with ⟨⟨k, l⟩, hkl⟩; have hne : k ≠ l := hkl.ne; let s : ℝ := if sgn then r else -r
  let e : Fin (d - 1) ⊕ {p : Fin d × Fin d // p.1 < p.2} ⊕ {p : Fin d × Fin d // p.1 < p.2} :=
    if symSkew then Sum.inr (Sum.inl ⟨(k, l), hkl⟩) else Sum.inr (Sum.inr ⟨(k, l), hkl⟩)
  let M : Matrix (Fin d) (Fin d) ℂ := (d : ℝ)⁻¹ • 1 + s • finBasisVec d e
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).add
    ((finBasisVec_isHermitian d e).smul (IsSelfAdjoint.all s)), fun u ↦ ?_⟩
  have h1_quad : star u ⬝ᵥ ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)).mulVec u =
      (((d : ℝ)⁻¹ * ∑ a : Fin d, Complex.normSq (u a) : ℝ) : ℂ) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1; exact Finset.sum_congr rfl fun a _ ↦ by simp [mul_comm, Complex.mul_conj]
  let z : ℂ := star (u k) * u l; let t : ℝ := invSqrt2 * (if symSkew then 2 * z.re else -2 * z.im)
  have ht_eq : star u ⬝ᵥ (finBasisVec d e).mulVec u = (t : ℂ) := by
    have hstar : star (u l) * u k = star z := by simp [z, mul_comm]
    cases hsk : symSkew <;> simp only [e, hsk, Bool.false_eq_true, ↓reduceIte, finBasisVec,
        Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_smul,
        dotProduct_sub, dotProduct_add, dotProduct_single_mulVec, smul_eq_mul, one_mul, hstar, t]
    · change Complex.I * (invSqrt2 : ℂ) * (z - star z) = _
      rw [show Complex.I * (invSqrt2 : ℂ) * (z - star z) =
          (invSqrt2 : ℂ) * (Complex.I * z - Complex.I * star z) by ring,
        show Complex.I * z - Complex.I * star z = ((-2 * z.im : ℝ) : ℂ) from
          Complex.ext (by simp; ring) (by simp)]
      push_cast; ring
    · change (invSqrt2 : ℂ) * (z + star z) = _
      rw [show z + star z = ((2 * z.re : ℝ) : ℂ) from Complex.ext (by simp; ring) (by simp)]
      push_cast; ring
  have ht_le : |t| ≤ invSqrt2 * (Complex.normSq (u k) + Complex.normSq (u l)) := by
    have hzb : 2 * ‖z‖ ≤ Complex.normSq (u k) + Complex.normSq (u l) := by
      simp only [z, norm_mul, norm_star, Complex.normSq_eq_norm_sq]
      nlinarith [sq_nonneg (‖u k‖ - ‖u l‖)]
    have hinv : 0 ≤ invSqrt2 := inv_nonneg.mpr (Real.sqrt_nonneg 2)
    dsimp only [t]; rw [abs_mul, abs_of_nonneg hinv]; refine mul_le_mul_of_nonneg_left ?_ hinv
    cases symSkew <;> simpa [abs_mul] using (mul_le_mul_of_nonneg_left
      (by first | exact Complex.abs_im_le_norm z | exact Complex.abs_re_le_norm z)
      (by norm_num)).trans hzb
  have hM_quad : star u ⬝ᵥ M.mulVec u =
      (((d : ℝ)⁻¹ * ∑ a : Fin d, Complex.normSq (u a) + s * t : ℝ) : ℂ) := by
    rw [show M.mulVec u = ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)).mulVec u +
        (s • finBasisVec d e).mulVec u from by simp [M, Matrix.add_mulVec],
      dotProduct_add, h1_quad, Matrix.smul_mulVec, dotProduct_smul, ht_eq, Complex.real_smul]
    push_cast; rfl
  rw [hM_quad, Complex.zero_le_real]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsqrt_cancel : (Real.sqrt 2 / d) * invSqrt2 = (d : ℝ)⁻¹ := by
    rw [invSqrt2, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (by positivity), one_mul]
  have hsum_ge : Complex.normSq (u k) + Complex.normSq (u l) ≤
      ∑ a : Fin d, Complex.normSq (u a) := by
    rw [← Finset.sum_pair hne (f := fun a ↦ Complex.normSq (u a))]
    exact Finset.sum_le_univ_sum_of_nonneg fun a ↦ Complex.normSq_nonneg (u a)
  have hst_bound : |s * t| ≤ (d : ℝ)⁻¹ * ∑ a : Fin d, Complex.normSq (u a) := by
    have hs : |s| = r := by cases sgn <;> simp [s, abs_of_nonneg hr0]
    calc |s * t| = r * |t| := by rw [abs_mul, hs]
      _ ≤ (Real.sqrt 2 / d) * (invSqrt2 * (Complex.normSq (u k) + Complex.normSq (u l))) :=
          mul_le_mul hr2 ht_le (abs_nonneg t) (by positivity)
      _ = (d : ℝ)⁻¹ * (Complex.normSq (u k) + Complex.normSq (u l)) := by
          rw [← mul_assoc, hsqrt_cancel]
      _ ≤ (d : ℝ)⁻¹ * ∑ a : Fin d, Complex.normSq (u a) :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  linarith [neg_abs_le (s * t)]
/-- **Proposition 2 (`prop:adjustment`)**: for every signed direction `s : SignedDirIdx m`,
`refMatrix m + safetyRadius m • signedSamplingDir m s ∈ spectraplex m`. -/
theorem refMatrix_add_safetyRadius_smul_mem_spectraplex {m : Type*} [Fintype m] [DecidableEq m]
    (s : SignedDirIdx m) :
    refMatrix m + safetyRadius m • signedSamplingDir m s ∈ spectraplex m := by
  have hm : 2 ≤ Fintype.card m := two_le_card_of_basisIndex s.1
  have hne : Nonempty m := Fintype.card_pos_iff.mp (by omega)
  have hr0 : 0 ≤ safetyRadius m := (pos_safetyRadius hm).le
  rw [mem_spectraplex_iff, Matrix.isDensityMatrix_iff]; refine ⟨?_, ?_⟩
  · let σ := Fintype.equivFin m; let d := Fintype.card m
    let c : ℝ := if s.2 then safetyRadius m else -safetyRadius m
    have heq : refMatrix m + safetyRadius m • signedSamplingDir m s =
        ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) + c • finBasisVec d s.1).submatrix σ σ := by
      ext a b; dsimp only [d, c, σ]
      cases hb : s.2 <;> simp [refMatrix_def, hb, signedSamplingDir, samplingBasisVec,
        Complex.real_smul, Matrix.one_apply, (Fintype.equivFin m).apply_eq_iff_eq]
    rw [heq, Matrix.posSemidef_submatrix_equiv]
    rcases hs1 : s.1 with j | (p | p)
    · exact posSemidef_fin_ref_add_diag d hm (safetyRadius m) hr0 (min_le_left _ _) j s.2
    · exact posSemidef_fin_ref_add_offdiag d hm (safetyRadius m) hr0 (min_le_right _ _) p true s.2
    · exact posSemidef_fin_ref_add_offdiag d hm (safetyRadius m) hr0
        (min_le_right _ _) p false s.2
  · rw [Matrix.trace_add, Matrix.trace_smul,
      (mem_spectraplex_iff.mp (refMatrix_mem_spectraplex m)).trace,
      (mem_tangentSpace_iff.mp (signedSamplingDir_mem_tangentSpace m s)).2, smul_zero, add_zero]
/-- Convex-combination feasibility of the pivot state `pivotMatrix m ρ δ` in `spectraplex m`. -/
theorem pivotMatrix_mem_spectraplex {m : Type*} [Fintype m] [DecidableEq m]
    (hm : 2 ≤ Fintype.card m) {ρ : Matrix m m ℂ} (hρ : ρ ∈ spectraplex m) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδr : δ ≤ safetyRadius m) : pivotMatrix m ρ δ ∈ spectraplex m := by
  have hne : Nonempty m := Fintype.card_pos_iff.mp (by omega)
  have hrpos : 0 < safetyRadius m := pos_safetyRadius hm; let t : ℝ := δ / safetyRadius m
  rw [show pivotMatrix m ρ δ = (1 - t) • ρ + t • refMatrix m from by
    rw [pivotMatrix_def, sub_smul, one_smul, smul_sub]; abel]
  exact convex_spectraplex m hρ (refMatrix_mem_spectraplex m)
    (sub_nonneg.mpr ((div_le_one hrpos).mpr hδr)) (div_nonneg hδ0 hrpos.le) (by ring)
/-- **Proposition 2 (`prop:adjustment`), pivot perturbation feasibility**: for `2 ≤ card m`,
`ρ ∈ spectraplex m`, and `0 ≤ δ ≤ safetyRadius m`,
`pivotMatrix m ρ δ + δ • signedSamplingDir m s ∈ spectraplex m`. -/
theorem pivotMatrix_add_smul_mem_spectraplex {m : Type*} [Fintype m] [DecidableEq m]
    (hm : 2 ≤ Fintype.card m) {ρ : Matrix m m ℂ} (hρ : ρ ∈ spectraplex m) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδr : δ ≤ safetyRadius m) (s : SignedDirIdx m) :
    pivotMatrix m ρ δ + δ • signedSamplingDir m s ∈ spectraplex m := by
  have hrpos : 0 < safetyRadius m := pos_safetyRadius hm; let t : ℝ := δ / safetyRadius m
  rw [show pivotMatrix m ρ δ + δ • signedSamplingDir m s =
      (1 - t) • ρ + t • (refMatrix m + safetyRadius m • signedSamplingDir m s) from by
    rw [pivotMatrix_def, smul_add, smul_smul, div_mul_cancel₀ δ hrpos.ne', sub_smul, one_smul,
      smul_sub]; abel]
  exact convex_spectraplex m hρ (refMatrix_add_safetyRadius_smul_mem_spectraplex s)
    (sub_nonneg.mpr ((div_le_one hrpos).mpr hδr)) (div_nonneg hδ0 hrpos.le) (by ring)

/-- Exact squared Frobenius distance between `refMatrix m` and any `ρ ∈ spectraplex m`. -/
theorem norm_refMatrix_sub_sq {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ ∈ spectraplex m) :
    ‖refMatrix m - ρ‖ ^ 2 = ‖ρ‖ ^ 2 - (Fintype.card m : ℝ)⁻¹ := by
  have hρ' := mem_spectraplex_iff.mp hρ; have hne : Nonempty m := hρ'.nonempty
  have hd_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hherm : (refMatrix m - ρ).IsHermitian :=
    (mem_spectraplex_iff.mp (refMatrix_mem_spectraplex m)).isHermitian.sub hρ'.isHermitian
  refine Complex.ofReal_injective ?_
  rw [ofReal_norm_sq_eq_trace_conjTranspose_mul, hherm.eq]
  have h11 : (refMatrix m * refMatrix m).trace = ((Fintype.card m : ℝ)⁻¹ : ℂ) := by
    rw [refMatrix_def, Matrix.smul_mul, one_mul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, Complex.real_smul, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, inv_mul_cancel₀ (by exact_mod_cast hd_pos.ne'), mul_one]
  have h1r : (refMatrix m * ρ).trace = ((Fintype.card m : ℝ)⁻¹ : ℂ) := by
    rw [refMatrix_def, Matrix.smul_mul, one_mul, Matrix.trace_smul, hρ'.trace, Complex.real_smul,
      mul_one, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [show ((refMatrix m - ρ) * (refMatrix m - ρ)).trace = (refMatrix m * refMatrix m).trace -
        (refMatrix m * ρ).trace - (ρ * refMatrix m).trace + (ρ * ρ).trace by
      simp only [sub_mul, mul_sub, Matrix.trace_sub]; ring,
    h11, h1r, Matrix.trace_mul_comm, h1r, show (ρ * ρ).trace = ((‖ρ‖ ^ 2 : ℝ) : ℂ) by
      simpa [hρ'.isHermitian.eq] using (ofReal_norm_sq_eq_trace_conjTranspose_mul ρ).symm]
  push_cast; ring
theorem norm_refMatrix_sub_le {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ ∈ spectraplex m) :
    ‖refMatrix m - ρ‖ ^ 2 ≤ 1 - (Fintype.card m : ℝ)⁻¹ := by
  rw [norm_refMatrix_sub_sq hρ]; linarith [(mem_spectraplex_iff.mp hρ).frobenius_norm_sq_le_one]
theorem inv_safetyRadius_mul_norm_refMatrix_sub_le {m : Type*} [Fintype m] [DecidableEq m]
    (hm : 2 ≤ Fintype.card m) {ρ : Matrix m m ℂ} (hρ : ρ ∈ spectraplex m) :
    (safetyRadius m)⁻¹ * ‖refMatrix m - ρ‖ ≤ (Fintype.card m : ℝ) - 1 := by
  have hd : (2 : ℝ) ≤ Fintype.card m := by exact_mod_cast hm
  have hd_pos : (0 : ℝ) < Fintype.card m := by linarith
  rw [safetyRadius_eq_inv_sqrt hm, inv_inv]
  have hnorm_le : ‖refMatrix m - ρ‖ ≤ Real.sqrt (1 - (Fintype.card m : ℝ)⁻¹) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (norm_refMatrix_sub_le hρ)
  refine (mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← Real.sqrt_mul (by nlinarith), show (Fintype.card m : ℝ) * ((Fintype.card m : ℝ) - 1) *
      (1 - (Fintype.card m : ℝ)⁻¹) = ((Fintype.card m : ℝ) - 1) ^ 2 by
    field_simp [hd_pos.ne'], Real.sqrt_sq (by linarith)]

end Papers.arxiv_2311_02423
