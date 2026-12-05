module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Taylor Brysiewicz, Jonathan D. Hauenstein, and Caroline Hills,
"Max-convolution through numerics and tropical geometry", arXiv:2306.11506,
https://arxiv.org/abs/2306.11506. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2306_11506.Bounds
public import Papers.arxiv_2306_11506.DifferencePnormBounds

/-!
# Max-Convolution Algorithms, Bounds, and Applications

This module formalizes Section 5 of Taylor Brysiewicz, Jonathan D.
Hauenstein, and Caroline Hills, *Max-convolution through numerics and tropical geometry*
(`arXiv:2306.11506`), under standard Lean axioms.

## Main declarations

- **Classical convolution, max-convolution, and polynomial representation**: `convCoeff`,
  `convSliceLen`, `convSlice`, `convSliceInt`, `maxConvCoeff`, `maxConvCoeffInt`,
  `vecMax_convSlice_eq`, `convSliceLen_le_min`, `expSum_convSlice_eq_convCoeff`, `polyFromPowVec`,
  and `polyFromPowVec_mul`.
- **Algorithms 1 and 2 and two-sided rounding**: `maxConL`, `maxConL_eq_maxConvCoeff`, `maxConD`,
  `maxConD_eq_maxConvCoeff`, `twoSidedRound_eq_of_abs_lt_half`, `twoSidedRound_eq_of_err_lt_half`,
  and `twoSidedRound_eq_of_one_sided_err`.
- **Concrete max-convolution examples**: `ex51VecA`, `ex51VecB`, `ex51MaxConv`,
  `ex51_maxConvCoeff_eq`, `ex51_convCoeff_six_eq`, `ex51_maxConL_six_eq`, and
  `ex51_maxConD_six_exp_eq`.
- **Maximum Consecutive Subsums Problem (Section 5.1)**: `consecSubsum`, `maxConsecSubsum`,
  `maxConsecSubsumInt`, `mcspVecA`, `mcspVecB`, `mcsp_reduction_eq`, `mcsp_full_sum_eq`,
  `ex54Vec`, `ex54_maxConsecSubsum_two`, and `ex54_maxConsecSubsum_five`.
- **Service curve constraints and `t → 0⁺` duality (Section 5.2)**:
  `tendsto_logApprox_nhdsGT_zero`, `tendsto_ratioApprox_nhdsGT_zero`,
  `tendsto_diffApprox_nhdsGT_zero`, `minConvolution`, `serviceCurveBeta`, `serviceCurveGamma`,
  and `serviceCurve_bounds`.

## Source correspondence

- Equations (12)–(13) (`a \star b`, `c_k`, `A_t(x)`, `B_t(x)`, `v^{(k)}`): `convCoeff`,
  `maxConvCoeff`, `maxConvCoeffInt`, `convSlice`, `vecMax_convSlice_eq`,
  `expSum_convSlice_eq_convCoeff`, `polyFromPowVec`, `polyFromPowVec_mul`.
- Algorithm 1: `maxConL`, `maxConL_eq_maxConvCoeff`.
- Algorithm 2: `maxConD`, `maxConD_eq_maxConvCoeff`.
- Remark 5.2 (two-sided rounding under approximate convolution):
  `twoSidedRound_eq_of_err_lt_half`, `twoSidedRound_eq_of_one_sided_err`.
- Examples 5.1 and 5.3: `ex51VecA`, `ex51VecB`, `ex51MaxConv`,
  `ex51_maxConvCoeff_eq`, `ex51_convCoeff_six_eq`, `ex51_maxConL_six_eq`,
  `ex51_maxConD_six_exp_eq`.
- Section 5.1 (`\textbf{MCSP}`) and Example 5.4: `consecSubsum`, `maxConsecSubsum`, `mcspVecA`,
  `mcspVecB`, `mcsp_reduction_eq`, `mcsp_full_sum_eq`, `ex54Vec`, `ex54_maxConsecSubsum_two`,
  `ex54_maxConsecSubsum_five`.
- Section 5.2 (`\label{eq:serviceConstr}`, `t → 0⁺` duality): `tendsto_logApprox_nhdsGT_zero`,
  `tendsto_ratioApprox_nhdsGT_zero`, `tendsto_diffApprox_nhdsGT_zero`, `minConvolution`,
  `serviceCurveBeta`, `serviceCurveGamma`, `serviceCurve_bounds`.
-/

@[expose] public section

namespace Papers.arxiv_2306_11506

open Filter Topology

/-! ### Classical convolution, max-convolution, and polynomial representation -/

section ConvolutionDefs

/-- Classical discrete convolution `(a ⋆ b)_k = ∑_{i = max(0, k - m)}^{min(k, n)} a_i · b_{k - i}`
of two real vectors `a : Fin (n + 1) → ℝ` and `b : Fin (m + 1) → ℝ`. -/
noncomputable def convCoeff {n m : ℕ} (a : Fin (n + 1) → ℝ) (b : Fin (m + 1) → ℝ)
    (k : Fin (n + m + 1)) : ℝ :=
  ∑ i ∈ (Finset.Icc (k.1 - m) (min k.1 n)).attach,
    a ⟨i.1, by have hi := Finset.mem_Icc.mp i.2; omega⟩ *
      b ⟨k.1 - i.1, by have hi := Finset.mem_Icc.mp i.2; omega⟩

/-- Definitional expansion of `convCoeff`. -/
theorem convCoeff_def {n m : ℕ} (a : Fin (n + 1) → ℝ) (b : Fin (m + 1) → ℝ)
    (k : Fin (n + m + 1)) :
    convCoeff a b k =
      ∑ i ∈ (Finset.Icc (k.1 - m) (min k.1 n)).attach,
        a ⟨i.1, by have hi := Finset.mem_Icc.mp i.2; omega⟩ *
          b ⟨k.1 - i.1, by have hi := Finset.mem_Icc.mp i.2; omega⟩ := rfl

/-- The number `min(k, n) + 1 - max(0, k - m)` of valid summand pairs `(i, k - i)` contributing
to index `k` of the convolution of vectors of lengths `n + 1` and `m + 1`. -/
def convSliceLen (n m : ℕ) (k : Fin (n + m + 1)) : ℕ :=
  min k.1 n + 1 - (k.1 - m)

/-- Definitional expansion of `convSliceLen`. -/
theorem convSliceLen_def (n m : ℕ) (k : Fin (n + m + 1)) :
    convSliceLen n m k = min k.1 n + 1 - (k.1 - m) := rfl

instance instNeZeroConvSliceLen (n m : ℕ) (k : Fin (n + m + 1)) :
    NeZero (convSliceLen n m k) :=
  ⟨by rw [convSliceLen_def]; omega⟩

/-- Index bound `(k - m) + r < n + 1` for a slice coordinate `r : Fin (convSliceLen n m k)`. -/
theorem convSlice_fst_lt {n m : ℕ} (k : Fin (n + m + 1))
    (r : Fin (convSliceLen n m k)) :
    (k.1 - m) + r.1 < n + 1 := by
  have hr : r.1 < min k.1 n + 1 - (k.1 - m) := r.2
  omega

/-- Index bound `k - ((k - m) + r) < m + 1` for a slice coordinate `r : Fin (convSliceLen n m k)`.
-/
theorem convSlice_snd_lt {n m : ℕ} (k : Fin (n + m + 1))
    (r : Fin (convSliceLen n m k)) :
    k.1 - ((k.1 - m) + r.1) < m + 1 := by
  have hr : r.1 < min k.1 n + 1 - (k.1 - m) := r.2
  omega

/-- The slice vector `v^{(k)} = (a_i + b_{k - i} | max(0, k - m) ≤ i ≤ min(k, n))` of length
`convSliceLen n m k`. -/
def convSlice {n m : ℕ} (a : Fin (n + 1) → ℝ) (b : Fin (m + 1) → ℝ)
    (k : Fin (n + m + 1)) : Fin (convSliceLen n m k) → ℝ :=
  fun r ↦ a ⟨(k.1 - m) + r.1, convSlice_fst_lt k r⟩ +
    b ⟨k.1 - ((k.1 - m) + r.1), convSlice_snd_lt k r⟩

/-- Definitional expansion of `convSlice`. -/
theorem convSlice_def {n m : ℕ} (a : Fin (n + 1) → ℝ) (b : Fin (m + 1) → ℝ)
    (k : Fin (n + m + 1)) :
    convSlice a b k = fun r ↦
      a ⟨(k.1 - m) + r.1, convSlice_fst_lt k r⟩ +
        b ⟨k.1 - ((k.1 - m) + r.1), convSlice_snd_lt k r⟩ := rfl

/-- Component evaluation of `convSlice`. -/
@[simp]
theorem convSlice_apply {n m : ℕ} (a : Fin (n + 1) → ℝ) (b : Fin (m + 1) → ℝ)
    (k : Fin (n + m + 1)) (r : Fin (convSliceLen n m k)) :
    convSlice a b k r =
      a ⟨(k.1 - m) + r.1, convSlice_fst_lt k r⟩ +
        b ⟨k.1 - ((k.1 - m) + r.1), convSlice_snd_lt k r⟩ := rfl

/-- Integer-valued slice vector `v^{(k)} = (a_i + b_{k - i} | max(0, k - m) ≤ i ≤ min(k, n))`
of length `convSliceLen n m k`. -/
def convSliceInt {n m : ℕ} (a : Fin (n + 1) → ℤ) (b : Fin (m + 1) → ℤ)
    (k : Fin (n + m + 1)) : Fin (convSliceLen n m k) → ℤ :=
  fun r ↦ a ⟨(k.1 - m) + r.1, convSlice_fst_lt k r⟩ +
    b ⟨k.1 - ((k.1 - m) + r.1), convSlice_snd_lt k r⟩

/-- Definitional expansion of `convSliceInt`. -/
theorem convSliceInt_def {n m : ℕ} (a : Fin (n + 1) → ℤ) (b : Fin (m + 1) → ℤ)
    (k : Fin (n + m + 1)) :
    convSliceInt a b k = fun r ↦
      a ⟨(k.1 - m) + r.1, convSlice_fst_lt k r⟩ +
        b ⟨k.1 - ((k.1 - m) + r.1), convSlice_snd_lt k r⟩ := rfl

/-- Component evaluation of `convSliceInt`. -/
@[simp]
theorem convSliceInt_apply {n m : ℕ} (a : Fin (n + 1) → ℤ) (b : Fin (m + 1) → ℤ)
    (k : Fin (n + m + 1)) (r : Fin (convSliceLen n m k)) :
    convSliceInt a b k r =
      a ⟨(k.1 - m) + r.1, convSlice_fst_lt k r⟩ +
        b ⟨k.1 - ((k.1 - m) + r.1), convSlice_snd_lt k r⟩ := rfl

/-- Exact real max-convolution coefficient
`(a ⊞ b)_k = max_{max(0, k - m) ≤ i ≤ min(k, n)} (a_i + b_{k - i})`. -/
noncomputable def maxConvCoeff {n m : ℕ} (a : Fin (n + 1) → ℝ) (b : Fin (m + 1) → ℝ)
    (k : Fin (n + m + 1)) : ℝ :=
  (Finset.Icc (k.1 - m) (min k.1 n)).attach.sup'
    ((Finset.nonempty_Icc.mpr (by omega)).attach)
    fun i ↦ a ⟨i.1, by have hi := Finset.mem_Icc.mp i.2; omega⟩ +
      b ⟨k.1 - i.1, by have hi := Finset.mem_Icc.mp i.2; omega⟩

/-- Definitional expansion of `maxConvCoeff`. -/
theorem maxConvCoeff_def {n m : ℕ} (a : Fin (n + 1) → ℝ) (b : Fin (m + 1) → ℝ)
    (k : Fin (n + m + 1)) :
    maxConvCoeff a b k =
      (Finset.Icc (k.1 - m) (min k.1 n)).attach.sup'
        ((Finset.nonempty_Icc.mpr (by omega)).attach)
        fun i ↦ a ⟨i.1, by have hi := Finset.mem_Icc.mp i.2; omega⟩ +
          b ⟨k.1 - i.1, by have hi := Finset.mem_Icc.mp i.2; omega⟩ := rfl

/-- Exact integer max-convolution coefficient
`(a ⊞ b)_k = max_{max(0, k - m) ≤ i ≤ min(k, n)} (a_i + b_{k - i})`. -/
def maxConvCoeffInt {n m : ℕ} (a : Fin (n + 1) → ℤ) (b : Fin (m + 1) → ℤ)
    (k : Fin (n + m + 1)) : ℤ :=
  (Finset.Icc (k.1 - m) (min k.1 n)).attach.sup'
    ((Finset.nonempty_Icc.mpr (by omega)).attach)
    fun i ↦ a ⟨i.1, by have hi := Finset.mem_Icc.mp i.2; omega⟩ +
      b ⟨k.1 - i.1, by have hi := Finset.mem_Icc.mp i.2; omega⟩

/-- Definitional expansion of `maxConvCoeffInt`. -/
theorem maxConvCoeffInt_def {n m : ℕ} (a : Fin (n + 1) → ℤ) (b : Fin (m + 1) → ℤ)
    (k : Fin (n + m + 1)) :
    maxConvCoeffInt a b k =
      (Finset.Icc (k.1 - m) (min k.1 n)).attach.sup'
        ((Finset.nonempty_Icc.mpr (by omega)).attach)
        fun i ↦ a ⟨i.1, by have hi := Finset.mem_Icc.mp i.2; omega⟩ +
          b ⟨k.1 - i.1, by have hi := Finset.mem_Icc.mp i.2; omega⟩ := rfl

/-- The univariate polynomial `A_t(x) = ∑_{i=0}^n t^{a_i} x^i ∈ ℝ[x]` associated to an exponent
vector `a : Fin (n + 1) → ℝ` and base `t : ℝ`. -/
noncomputable def polyFromPowVec {n : ℕ} (a : Fin (n + 1) → ℝ) (t : ℝ) : Polynomial ℝ :=
  ∑ i : Fin (n + 1), Polynomial.C (t ^ a i) * Polynomial.X ^ (i : ℕ)

/-- Definitional expansion of `polyFromPowVec`. -/
theorem polyFromPowVec_def {n : ℕ} (a : Fin (n + 1) → ℝ) (t : ℝ) :
    polyFromPowVec a t =
      ∑ i : Fin (n + 1), Polynomial.C (t ^ a i) * Polynomial.X ^ (i : ℕ) := rfl

end ConvolutionDefs

/-! ### Slice identities, convolution equivalence, and polynomial product -/

section ConvolutionIdentities

/-- The slice length at index `k` is bounded above by `min (n + 1) (m + 1)`. -/
theorem convSliceLen_le_min (n m : ℕ) (k : Fin (n + m + 1)) :
    convSliceLen n m k ≤ min (n + 1) (m + 1) := by
  rw [convSliceLen_def]
  omega

/-- Casting `convSliceInt` to `ℝ` agrees with `convSlice` on the cast vectors. -/
theorem convSlice_intCast {n m : ℕ} (a : Fin (n + 1) → ℤ) (b : Fin (m + 1) → ℤ)
    (k : Fin (n + m + 1)) :
    convSlice (fun i ↦ (a i : ℝ)) (fun j ↦ (b j : ℝ)) k =
      fun r ↦ (convSliceInt a b k r : ℝ) := by
  ext r
  simp [Int.cast_add]

private lemma intCast_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℤ) :
    Int.cast (s.sup' hs f) = s.sup' hs (fun i : ι ↦ (f i : ℝ)) := by
  apply le_antisymm
  · obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs f
    rw [heq]
    exact Finset.le_sup' (f := fun i : ι ↦ (f i : ℝ)) hi₀
  · refine Finset.sup'_le _ _ fun i hi ↦ ?_
    exact Int.cast_le.mpr (Finset.le_sup' (f := f) hi)

/-- Casting `maxConvCoeffInt` to `ℝ` agrees with `maxConvCoeff` on the cast vectors. -/
theorem maxConvCoeff_intCast {n m : ℕ} (a : Fin (n + 1) → ℤ) (b : Fin (m + 1) → ℤ)
    (k : Fin (n + m + 1)) :
    maxConvCoeff (fun i ↦ (a i : ℝ)) (fun j ↦ (b j : ℝ)) k =
      (maxConvCoeffInt a b k : ℝ) := by
  rw [maxConvCoeff_def, maxConvCoeffInt_def, intCast_sup']
  simp [Int.cast_add]

/-- The maximum entry of the slice vector `convSlice a b k` equals `maxConvCoeff a b k`. -/
theorem vecMax_convSlice_eq {n m : ℕ} (a : Fin (n + 1) → ℝ) (b : Fin (m + 1) → ℝ)
    (k : Fin (n + m + 1)) :
    vecMax (convSlice a b k) = maxConvCoeff a b k := by
  rw [vecMax_def, maxConvCoeff_def]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun r _ ↦ ?_
    have hi : (k.1 - m) + r.1 ∈ Finset.Icc (k.1 - m) (min k.1 n) := by
      have hr : r.1 < min k.1 n + 1 - (k.1 - m) := r.2
      rw [Finset.mem_Icc]
      omega
    exact Finset.le_sup'
      (fun j : {x // x ∈ Finset.Icc (k.1 - m) (min k.1 n)} ↦
        a ⟨j.1, by have hj := Finset.mem_Icc.mp j.2; omega⟩ +
          b ⟨k.1 - j.1, by have hj := Finset.mem_Icc.mp j.2; omega⟩)
      (Finset.mem_attach _ ⟨(k.1 - m) + r.1, hi⟩)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hi := Finset.mem_Icc.mp i.2
    let r : Fin (convSliceLen n m k) :=
      ⟨i.1 - (k.1 - m), by rw [convSliceLen_def]; omega⟩
    have hidx : (k.1 - m) + r.1 = i.1 := by simp [r]; omega
    have hval :
        a ⟨i.1, by omega⟩ + b ⟨k.1 - i.1, by omega⟩ = convSlice a b k r := by
      simp [hidx]
    rw [hval]
    exact Finset.le_sup' (convSlice a b k) (Finset.mem_univ r)

/-- The integer supremum of `convSliceInt a b k` equals `maxConvCoeffInt a b k`. -/
theorem sup_convSliceInt_eq {n m : ℕ} (a : Fin (n + 1) → ℤ) (b : Fin (m + 1) → ℤ)
    (k : Fin (n + m + 1)) :
    Finset.univ.sup' Finset.univ_nonempty (convSliceInt a b k) = maxConvCoeffInt a b k := by
  apply Int.cast_injective (α := ℝ)
  rw [← vecMax_intCast, ← convSlice_intCast, vecMax_convSlice_eq, maxConvCoeff_intCast]

/-- For `0 < t`, `expSum (convSlice a b k) t` equals the classical convolution
`convCoeff (fun i ↦ t ^ a i) (fun j ↦ t ^ b j) k`. -/
theorem expSum_convSlice_eq_convCoeff {n m : ℕ} (a : Fin (n + 1) → ℝ) (b : Fin (m + 1) → ℝ)
    (k : Fin (n + m + 1)) {t : ℝ} (ht : 0 < t) :
    expSum (convSlice a b k) t =
      convCoeff (fun i ↦ t ^ a i) (fun j ↦ t ^ b j) k := by
  rw [expSum_def, convCoeff_def]
  refine Finset.sum_bij
    (fun r _ ↦ (⟨(k.1 - m) + r.1, by
      have hr : r.1 < min k.1 n + 1 - (k.1 - m) := r.2
      rw [Finset.mem_Icc]
      omega⟩ : {x // x ∈ Finset.Icc (k.1 - m) (min k.1 n)})) ?_ ?_ ?_ ?_
  · intro r _
    exact Finset.mem_attach _ _
  · intro r₁ _ r₂ _ h
    have hv := congrArg Subtype.val h
    dsimp only at hv
    ext
    omega
  · intro i _
    have hi := Finset.mem_Icc.mp i.2
    refine ⟨⟨i.1 - (k.1 - m), by rw [convSliceLen_def]; omega⟩, Finset.mem_univ _, ?_⟩
    ext
    dsimp only
    omega
  · intro r _
    rw [convSlice_apply, Real.rpow_add ht]

/-- Equivalent zero-padded sum over `Fin (n + 1)` for `convCoeff` (eq. (12)). -/
theorem convCoeff_eq_sum_fin {n m : ℕ} (a : Fin (n + 1) → ℝ) (b : Fin (m + 1) → ℝ)
    (k : Fin (n + m + 1)) :
    convCoeff a b k =
      ∑ i : Fin (n + 1),
        if h : i.1 ≤ k.1 ∧ k.1 - i.1 ≤ m then
          a i * b ⟨k.1 - i.1, Nat.lt_succ_of_le h.2⟩
        else 0 := by
  rw [convCoeff_def]
  symm
  refine Finset.sum_bij_ne_zero
    (fun i _ hne ↦ (⟨i.1, by
      have hi := i.2
      have hm : i.1 ≤ k.1 ∧ k.1 - i.1 ≤ m := by
        by_contra h
        exact hne (by simp only [h, ↓reduceDIte])
      rw [Finset.mem_Icc]
      omega⟩ : {x // x ∈ Finset.Icc (k.1 - m) (min k.1 n)})) ?_ ?_ ?_ ?_
  · intro i _ _
    exact Finset.mem_attach _ _
  · intro i₁ _ _ i₂ _ _ h
    have hv := congrArg Subtype.val h
    dsimp only at hv
    exact Fin.ext hv
  · intro i _ hne
    rcases Finset.mem_Icc.mp i.2 with ⟨hi1, hi2⟩
    have hin : i.1 < n + 1 := by omega
    have hm : i.1 ≤ k.1 ∧ k.1 - i.1 ≤ m := by omega
    exact ⟨⟨i.1, hin⟩, Finset.mem_univ _,
      by simp only [hm, and_self, ↓reduceDIte]; exact hne, rfl⟩
  · intro i _ hne
    have hm : i.1 ≤ k.1 ∧ k.1 - i.1 ≤ m := by
      by_contra h
      exact hne (by simp only [h, ↓reduceDIte])
    simp only [hm, and_self, ↓reduceDIte]

/-- Polynomial multiplication identity (eqs. (12)–(13)): for `0 < t`, the product
`A_t(x) * B_t(x)` has `k`-th coefficient `expSum (convSlice a b k) t`. -/
theorem polyFromPowVec_mul {n m : ℕ} (a : Fin (n + 1) → ℝ) (b : Fin (m + 1) → ℝ)
    {t : ℝ} (ht : 0 < t) :
    polyFromPowVec a t * polyFromPowVec b t =
      ∑ k : Fin (n + m + 1),
        Polynomial.C (expSum (convSlice a b k) t) * Polynomial.X ^ (k : ℕ) := by
  have hprod :
      polyFromPowVec a t * polyFromPowVec b t =
        ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
          Polynomial.C (t ^ a i * t ^ b j) * Polynomial.X ^ (i.1 + j.1) := by
    rw [polyFromPowVec_def, polyFromPowVec_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.C_mul, pow_add]
    ring
  rw [hprod]
  have hfiber :
      (∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        Polynomial.C (t ^ a i * t ^ b j) * Polynomial.X ^ (i.1 + j.1)) =
      ∑ k : Fin (n + m + 1), ∑ i : Fin (n + 1),
        if h : i.1 ≤ k.1 ∧ k.1 - i.1 ≤ m then
          Polynomial.C (t ^ a i * t ^ b ⟨k.1 - i.1, Nat.lt_succ_of_le h.2⟩) *
            Polynomial.X ^ (k : ℕ)
        else (0 : Polynomial ℝ) := by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow :
        (∑ k : Fin (n + m + 1),
          if h : i.1 ≤ k.1 ∧ k.1 - i.1 ≤ m then
            Polynomial.C (t ^ a i * t ^ b ⟨k.1 - i.1, Nat.lt_succ_of_le h.2⟩) *
              Polynomial.X ^ (k : ℕ)
          else (0 : Polynomial ℝ)) =
        ∑ j : Fin (m + 1),
          Polynomial.C (t ^ a i * t ^ b j) * Polynomial.X ^ (i.1 + j.1) := by
      refine Finset.sum_bij_ne_zero
        (fun (k : Fin (n + m + 1)) _ hne ↦ (⟨k.1 - i.1, by
          have h1 : i.1 ≤ k.1 ∧ k.1 - i.1 ≤ m := by
            by_contra hc
            exact hne (by simp only [hc, ↓reduceDIte])
          omega⟩ : Fin (m + 1))) ?_ ?_ ?_ ?_
      · intro k _ _
        exact Finset.mem_univ _
      · intro k₁ _ hne₁ k₂ _ hne₂ h
        have h1 : i.1 ≤ k₁.1 ∧ k₁.1 - i.1 ≤ m := by
          by_contra hc
          exact hne₁ (by simp only [hc, ↓reduceDIte])
        have h2 : i.1 ≤ k₂.1 ∧ k₂.1 - i.1 ≤ m := by
          by_contra hc
          exact hne₂ (by simp only [hc, ↓reduceDIte])
        have hk := congrArg Fin.val h
        dsimp only at hk
        ext
        omega
      · intro j _ hne
        let k : Fin (n + m + 1) := ⟨i.1 + j.1, by omega⟩
        have hm : i.1 ≤ k.1 ∧ k.1 - i.1 ≤ m := by dsimp only [k]; omega
        refine ⟨k, Finset.mem_univ _, ?_, ?_⟩
        · have hj : (⟨k.1 - i.1, Nat.lt_succ_of_le hm.2⟩ : Fin (m + 1)) = j := by
            ext
            dsimp only [k]
            omega
          simp only [hm, and_self, ↓reduceDIte, hj]
          exact hne
        · ext
          dsimp only [k]
          omega
      · intro k _ hne
        have h1 : i.1 ≤ k.1 ∧ k.1 - i.1 ≤ m := by
          by_contra hc
          exact hne (by simp only [hc, ↓reduceDIte])
        have hk : i.1 + (k.1 - i.1) = k.1 := by omega
        simp only [h1, and_self, ↓reduceDIte, hk]
    exact hrow.symm
  rw [hfiber]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [expSum_convSlice_eq_convCoeff a b k ht, convCoeff_eq_sum_fin, map_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hm : i.1 ≤ k.1 ∧ k.1 - i.1 ≤ m
  · simp only [hm, and_self, ↓reduceDIte]
  · simp only [hm, ↓reduceDIte, Polynomial.C_0, zero_mul]

end ConvolutionIdentities

/-! ### Algorithms 1 and 2 (`algo:MaxConL`, `algo:MaxConD`) and Remark 5.2 -/

section Algorithms

/-- Algorithm 1 (`MaxCon` via `L_v`): computes the `k`-th max-convolution coefficient of integer
vectors `a : Fin (n + 1) → ℤ` and `b : Fin (m + 1) → ℤ` via
`⌊log_t (((t^a) ⋆ (t^b))_k)⌋`. -/
noncomputable def maxConL {n m : ℕ} (a : Fin (n + 1) → ℤ) (b : Fin (m + 1) → ℤ)
    (t : ℝ) (k : Fin (n + m + 1)) : ℤ :=
  Int.floor (Real.logb t
    (convCoeff (fun i ↦ t ^ (a i : ℝ)) (fun j ↦ t ^ (b j : ℝ)) k))

/-- Definitional expansion of `maxConL`. -/
theorem maxConL_def {n m : ℕ} (a : Fin (n + 1) → ℤ) (b : Fin (m + 1) → ℤ)
    (t : ℝ) (k : Fin (n + m + 1)) :
    maxConL a b t k =
      Int.floor (Real.logb t
        (convCoeff (fun i ↦ t ^ (a i : ℝ)) (fun j ↦ t ^ (b j : ℝ)) k)) := rfl

/-- Exact recovery for Algorithm 1: for `t > max(n, m) + 1`,
`maxConL a b t k` equals the exact integer max-convolution coefficient `maxConvCoeffInt a b k`. -/
theorem maxConL_eq_maxConvCoeff {n m : ℕ} (a : Fin (n + 1) → ℤ) (b : Fin (m + 1) → ℤ)
    {t : ℝ} (ht : (max n m : ℝ) + 1 < t) (k : Fin (n + m + 1)) :
    maxConL a b t k = maxConvCoeffInt a b k := by
  let v := convSliceInt a b k
  let vr : Fin (convSliceLen n m k) → ℝ := fun r ↦ (v r : ℝ)
  have ht0 : 0 < t := by
    have hnn : (0 : ℝ) ≤ (max n m : ℝ) := by positivity
    linarith
  have hlog :
      Real.logb t (convCoeff (fun i ↦ t ^ (a i : ℝ)) (fun j ↦ t ^ (b j : ℝ)) k) =
        logApprox vr t := by
    rw [Real.logb, ← expSum_convSlice_eq_convCoeff _ _ k ht0, convSlice_intCast,
      logApprox_def, logExpSum_def]
  rw [maxConL_def, hlog, ← sup_convSliceInt_eq a b k]
  refine floor_logApprox_int_eq v ?_
  let N := convSliceLen n m k
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (NeZero.pos N)
  have hN_le : (N : ℝ) ≤ (max n m : ℝ) + 1 := by
    have h1 : N ≤ min (n + 1) (m + 1) := convSliceLen_le_min n m k
    have h2 : min (n + 1) (m + 1) ≤ max n m + 1 := by omega
    exact_mod_cast h1.trans h2
  have hμ1 : (1 : ℝ) ≤ (maxMult vr : ℝ) := Nat.one_le_cast.mpr (maxMult_pos vr)
  have hμN : (maxMult vr : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (maxMult_le vr)
  have hsq :
      Real.sqrt ((maxMult vr : ℝ) ^ 2 + 4 * ((N : ℝ) - (maxMult vr : ℝ))) ≤
        2 * (N : ℝ) - (maxMult vr : ℝ) := by
    have hrhs : 0 ≤ 2 * (N : ℝ) - (maxMult vr : ℝ) := by linarith
    rw [← Real.sqrt_sq hrhs]
    refine Real.sqrt_le_sqrt ?_
    nlinarith
  linarith

/-- Algorithm 2 (`MaxCon` via `D_v`): computes the `k`-th max-convolution coefficient of integer
vectors `a : Fin (n + 1) → ℤ` and `b : Fin (m + 1) → ℤ` via
`⌈log_α (((α * t)^a ⋆ (α * t)^b)_k / (t^a ⋆ t^b)_k)⌉`. -/
noncomputable def maxConD {n m : ℕ} (a : Fin (n + 1) → ℤ) (b : Fin (m + 1) → ℤ)
    (t α : ℝ) (k : Fin (n + m + 1)) : ℤ :=
  Int.ceil (Real.logb α
    (convCoeff (fun i ↦ (α * t) ^ (a i : ℝ)) (fun j ↦ (α * t) ^ (b j : ℝ)) k /
      convCoeff (fun i ↦ t ^ (a i : ℝ)) (fun j ↦ t ^ (b j : ℝ)) k))

/-- Definitional expansion of `maxConD`. -/
theorem maxConD_def {n m : ℕ} (a : Fin (n + 1) → ℤ) (b : Fin (m + 1) → ℤ)
    (t α : ℝ) (k : Fin (n + m + 1)) :
    maxConD a b t α k =
      Int.ceil (Real.logb α
        (convCoeff (fun i ↦ (α * t) ^ (a i : ℝ)) (fun j ↦ (α * t) ^ (b j : ℝ)) k /
          convCoeff (fun i ↦ t ^ (a i : ℝ)) (fun j ↦ t ^ (b j : ℝ)) k)) := rfl

/-- Exact recovery for Algorithm 2: for `α > 1` and
`t > max(e, max(n, m))`, `maxConD a b t α k` equals the exact integer max-convolution coefficient
`maxConvCoeffInt a b k`. -/
theorem maxConD_eq_maxConvCoeff {n m : ℕ} (a : Fin (n + 1) → ℤ) (b : Fin (m + 1) → ℤ)
    {t α : ℝ} (hα : 1 < α) (ht : max (Real.exp 1) (max n m : ℝ) < t)
    (k : Fin (n + m + 1)) :
    maxConD a b t α k = maxConvCoeffInt a b k := by
  let v := convSliceInt a b k
  let vr : Fin (convSliceLen n m k) → ℝ := fun r ↦ (v r : ℝ)
  have hα0 : 0 < α := zero_lt_one.trans hα
  have ht0 : 0 < t := lt_trans (Real.exp_pos 1) (lt_of_le_of_lt (le_max_left _ _) ht)
  have hlog :
      Real.logb α
        (convCoeff (fun i ↦ (α * t) ^ (a i : ℝ)) (fun j ↦ (α * t) ^ (b j : ℝ)) k /
          convCoeff (fun i ↦ t ^ (a i : ℝ)) (fun j ↦ t ^ (b j : ℝ)) k) =
        diffApprox vr t α := by
    rw [Real.logb, ← expSum_convSlice_eq_convCoeff _ _ k (mul_pos hα0 ht0),
      ← expSum_convSlice_eq_convCoeff _ _ k ht0, convSlice_intCast,
      ← diffApprox_eq_log_div vr ht0 hα0]
  rw [maxConD_def, hlog, ← sup_convSliceInt_eq a b k]
  refine ceil_diffApprox_int_eq v hα ?_
  let N := convSliceLen n m k
  have hμ1 : (1 : ℝ) ≤ (maxMult vr : ℝ) := Nat.one_le_cast.mpr (maxMult_pos vr)
  have hμN : (maxMult vr : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (maxMult_le vr)
  have hN_le : (N : ℝ) ≤ (max n m : ℝ) + 1 := by
    have h1 : N ≤ min (n + 1) (m + 1) := convSliceLen_le_min n m k
    have h2 : min (n + 1) (m + 1) ≤ max n m + 1 := by omega
    exact_mod_cast h1.trans h2
  have hratio : ((N : ℝ) - (maxMult vr : ℝ)) / (maxMult vr : ℝ) ≤ (max n m : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  exact lt_of_le_of_lt (max_le (le_max_left _ _) (hratio.trans (le_max_right _ _))) ht

/-- Remark 5.2 (two-sided rounding): if `|y - M| < 1 / 2` for an integer `M : ℤ`, then
nearest-integer rounding `⌊y + 1 / 2⌋` recovers `M`. -/
theorem twoSidedRound_eq_of_abs_lt_half {y : ℝ} {M : ℤ} (h : |y - (M : ℝ)| < 1 / 2) :
    Int.floor (y + 1 / 2) = M := by
  rw [abs_lt] at h
  rw [Int.floor_eq_iff]
  constructor <;> linarith

/-- Remark 5.2 (combined approximation error): if `|y_approx - y_exact| + |y_exact - M| < 1 / 2`
for an integer `M : ℤ`, then `⌊y_approx + 1 / 2⌋ = M`. -/
theorem twoSidedRound_eq_of_err_lt_half {y_approx y_exact : ℝ} {M : ℤ}
    (h : |y_approx - y_exact| + |y_exact - (M : ℝ)| < 1 / 2) :
    Int.floor (y_approx + 1 / 2) = M := by
  refine twoSidedRound_eq_of_abs_lt_half ?_
  have htri : |y_approx - (M : ℝ)| ≤ |y_approx - y_exact| + |y_exact - (M : ℝ)| := by
    simpa [sub_add_sub_cancel] using abs_add_le (y_approx - y_exact) (y_exact - (M : ℝ))
  exact lt_of_le_of_lt htri h

/-- Remark 5.2 (one-sided bound with `δ ≤ 1 / 2`): if `0 ≤ y_exact - M < δ` and
`|y_approx - y_exact| ≤ 1 / 2 - δ`, then `⌊y_approx + 1 / 2⌋ = M`. -/
theorem twoSidedRound_eq_of_one_sided_err {y_approx y_exact δ : ℝ} {M : ℤ}
    (hlo : 0 ≤ y_exact - (M : ℝ)) (hhi : y_exact - (M : ℝ) < δ)
    (herr : |y_approx - y_exact| ≤ 1 / 2 - δ) :
    Int.floor (y_approx + 1 / 2) = M := by
  rw [abs_le] at herr
  rw [Int.floor_eq_iff]
  constructor <;> linarith

end Algorithms

/-! ### Examples 5.1 and 5.3 -/

section Examples51And53

/-- First input vector `a = (3, 1, 2, 4, 1, 2)` of Examples 5.1 and 5.3. -/
def ex51VecA : Fin 6 → ℤ :=
  ![3, 1, 2, 4, 1, 2]

/-- Second input vector `b = (5, 3, 0, 4)` of Examples 5.1 and 5.3. -/
def ex51VecB : Fin 4 → ℤ :=
  ![5, 3, 0, 4]

/-- Exact max-convolution vector `c = (8, 6, 7, 9, 7, 7, 8, 5, 6)` of `ex51VecA` and
`ex51VecB`. -/
def ex51MaxConv : Fin 9 → ℤ :=
  ![8, 6, 7, 9, 7, 7, 8, 5, 6]

/-- Exact integer max-convolution of `ex51VecA` and `ex51VecB` equals `ex51MaxConv`. -/
theorem ex51_maxConvCoeff_eq (k : Fin 9) :
    maxConvCoeffInt ex51VecA ex51VecB k = ex51MaxConv k := by
  fin_cases k <;> decide

/-- Exact classical convolution vector `(6^a ⋆ 6^b)` at `t^* = 6` in Examples 5.1 and 5.3. -/
theorem ex51_convCoeff_six_eq (k : Fin 9) :
    convCoeff (fun i ↦ (6 : ℝ) ^ (ex51VecA i : ℝ))
      (fun j ↦ (6 : ℝ) ^ (ex51VecB j : ℝ)) k =
      (![1679616, 93312, 281448, 10365414, 334404, 329184, 1687398, 7812, 46656] :
        Fin 9 → ℝ) k := by
  rw [← expSum_convSlice_eq_convCoeff (fun i ↦ (ex51VecA i : ℝ))
    (fun j ↦ (ex51VecB j : ℝ)) k (by norm_num : (0 : ℝ) < 6), expSum_def]
  fin_cases k <;>
    (first
      | change ∑ i : Fin 1, _ = _
      | change ∑ i : Fin 2, _ = _
      | change ∑ i : Fin 3, _ = _
      | change ∑ i : Fin 4, _ = _) <;>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
    simp [convSlice_def, ex51VecA, ex51VecB] <;>
    norm_num

/-- Algorithm 1 (`maxConL`) at `t^* = 6` recovers `ex51MaxConv` in Example 5.1. -/
theorem ex51_maxConL_six_eq (k : Fin 9) :
    maxConL ex51VecA ex51VecB 6 k = ex51MaxConv k := by
  let v := convSliceInt ex51VecA ex51VecB k
  let vr : Fin (convSliceLen 5 3 k) → ℝ := fun r ↦ (v r : ℝ)
  have hlog :
      Real.logb 6
        (convCoeff (fun i ↦ (6 : ℝ) ^ (ex51VecA i : ℝ))
          (fun j ↦ (6 : ℝ) ^ (ex51VecB j : ℝ)) k) =
        logApprox vr 6 := by
    rw [Real.logb, ← expSum_convSlice_eq_convCoeff (fun i ↦ (ex51VecA i : ℝ))
      (fun j ↦ (ex51VecB j : ℝ)) k (by norm_num : (0 : ℝ) < 6),
      convSlice_intCast, logApprox_def, logExpSum_def]
  rw [maxConL_def, hlog, ← ex51_maxConvCoeff_eq k, ← sup_convSliceInt_eq ex51VecA ex51VecB k]
  refine floor_logApprox_int_eq v ?_
  let N := convSliceLen 5 3 k
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (NeZero.pos N)
  have hN4 : (N : ℝ) ≤ 4 := by
    have h1 : N ≤ min (5 + 1) (3 + 1) := convSliceLen_le_min 5 3 k
    exact_mod_cast h1
  have hμ1 : (1 : ℝ) ≤ (maxMult vr : ℝ) := Nat.one_le_cast.mpr (maxMult_pos vr)
  have hμN : (maxMult vr : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (maxMult_le vr)
  have hsq :
      Real.sqrt ((maxMult vr : ℝ) ^ 2 + 4 * ((N : ℝ) - (maxMult vr : ℝ))) ≤
        2 * (N : ℝ) - (maxMult vr : ℝ) := by
    have hrhs : 0 ≤ 2 * (N : ℝ) - (maxMult vr : ℝ) := by linarith
    rw [← Real.sqrt_sq hrhs]
    refine Real.sqrt_le_sqrt ?_
    nlinarith
  linarith

/-- Algorithm 2 (`maxConD`) at `t^* = 6` and `α^* = e` recovers `ex51MaxConv` in Example 5.3. -/
theorem ex51_maxConD_six_exp_eq (k : Fin 9) :
    maxConD ex51VecA ex51VecB 6 (Real.exp 1) k = ex51MaxConv k := by
  rw [maxConD_eq_maxConvCoeff ex51VecA ex51VecB (Real.one_lt_exp_iff.mpr zero_lt_one) _ k,
    ex51_maxConvCoeff_eq k]
  have hexp : Real.exp 1 < 6 := by
    have hhalf : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      have h := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
      linarith
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have hinv : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by
      rw [← Real.exp_neg]
      ring_nf
    rw [hinv, lt_inv_comm₀ (by norm_num) hpos] at hhalf
    have h1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]
      norm_num
    nlinarith
  have hmax : (max (5 : ℕ) (3 : ℕ) : ℝ) < 6 := by norm_num
  exact max_lt hexp hmax

end Examples51And53

/-! ### Section 5.1: Maximum Consecutive Subsums Problem (MCSP) and Example 5.4 -/

section MCSP

/-- The consecutive subsum `∑_{i=0}^{k-1} v_{j+i}` of length `k` starting at index `j`. -/
def consecSubsum {n : ℕ} (v : Fin n → ℝ) (k j : ℕ) (hjk : j + k ≤ n) : ℝ :=
  ∑ i : Fin k, v ⟨j + i.1, by have hi := i.2; omega⟩

/-- Definitional expansion of `consecSubsum`. -/
theorem consecSubsum_def {n : ℕ} (v : Fin n → ℝ) (k j : ℕ) (hjk : j + k ≤ n) :
    consecSubsum v k j hjk = ∑ i : Fin k, v ⟨j + i.1, by have hi := i.2; omega⟩ := rfl

/-- The maximum consecutive subsum of length `k` (`k ≤ n`) of a real vector `v : Fin n → ℝ`. -/
noncomputable def maxConsecSubsum {n : ℕ} (v : Fin n → ℝ) (k : ℕ) (hkn : k ≤ n) : ℝ :=
  (Finset.Icc 0 (n - k)).attach.sup'
    ((Finset.nonempty_Icc.mpr (by omega)).attach)
    fun j ↦ consecSubsum v k j.1 (by have hj := Finset.mem_Icc.mp j.2; omega)

/-- Definitional expansion of `maxConsecSubsum`. -/
theorem maxConsecSubsum_def {n : ℕ} (v : Fin n → ℝ) (k : ℕ) (hkn : k ≤ n) :
    maxConsecSubsum v k hkn =
      (Finset.Icc 0 (n - k)).attach.sup'
        ((Finset.nonempty_Icc.mpr (by omega)).attach)
        fun j ↦ consecSubsum v k j.1 (by have hj := Finset.mem_Icc.mp j.2; omega) := rfl

/-- Exact integer maximum consecutive subsum of length `k` (`k ≤ n`) for `v : Fin n → ℤ`. -/
def maxConsecSubsumInt {n : ℕ} (v : Fin n → ℤ) (k : ℕ) (hkn : k ≤ n) : ℤ :=
  (Finset.Icc 0 (n - k)).attach.sup'
    ((Finset.nonempty_Icc.mpr (by omega)).attach)
    fun j ↦ ∑ i : Fin k, v ⟨j.1 + i.1, by
      have hj := Finset.mem_Icc.mp j.2
      have hi := i.2
      omega⟩

/-- Definitional expansion of `maxConsecSubsumInt`. -/
theorem maxConsecSubsumInt_def {n : ℕ} (v : Fin n → ℤ) (k : ℕ) (hkn : k ≤ n) :
    maxConsecSubsumInt v k hkn =
      (Finset.Icc 0 (n - k)).attach.sup'
        ((Finset.nonempty_Icc.mpr (by omega)).attach)
        fun j ↦ ∑ i : Fin k, v ⟨j.1 + i.1, by
          have hj := Finset.mem_Icc.mp j.2
          have hi := i.2
          omega⟩ := rfl

/-- Casting `maxConsecSubsumInt` to `ℝ` agrees with `maxConsecSubsum` on the cast vector. -/
theorem maxConsecSubsum_intCast {n : ℕ} (v : Fin n → ℤ) (k : ℕ) (hkn : k ≤ n) :
    maxConsecSubsum (fun i ↦ (v i : ℝ)) k hkn =
      (maxConsecSubsumInt v k hkn : ℝ) := by
  rw [maxConsecSubsum_def, maxConsecSubsumInt_def, intCast_sup']
  simp [consecSubsum_def, Int.cast_sum]

/-- First MCSP reduction vector `a_r = -∑_{i < r} v_i` for `r ∈ {0, ..., n}`. -/
def mcspVecA {n : ℕ} (v : Fin n → ℝ) (r : Fin (n + 1)) : ℝ :=
  -(∑ i ∈ (Finset.range r.1).attach, v ⟨i.1, by have hi := Finset.mem_range.mp i.2; omega⟩)

/-- Definitional expansion of `mcspVecA`. -/
theorem mcspVecA_def {n : ℕ} (v : Fin n → ℝ) (r : Fin (n + 1)) :
    mcspVecA v r =
      -(∑ i ∈ (Finset.range r.1).attach,
        v ⟨i.1, by have hi := Finset.mem_range.mp i.2; omega⟩) := rfl

/-- Second MCSP reduction vector `b_s = ∑_{i < n - s} v_i` for `s ∈ {0, ..., n}`. -/
def mcspVecB {n : ℕ} (v : Fin n → ℝ) (s : Fin (n + 1)) : ℝ :=
  ∑ i ∈ (Finset.range (n - s.1)).attach, v ⟨i.1, by have hi := Finset.mem_range.mp i.2; omega⟩

/-- Definitional expansion of `mcspVecB`. -/
theorem mcspVecB_def {n : ℕ} (v : Fin n → ℝ) (s : Fin (n + 1)) :
    mcspVecB v s =
      ∑ i ∈ (Finset.range (n - s.1)).attach,
        v ⟨i.1, by have hi := Finset.mem_range.mp i.2; omega⟩ := rfl

/-- Section 5.1 reduction of MCSP to MAXCON: for `1 ≤ k ≤ n`,
`(mcspVecA v ⊞ mcspVecB v)_{n - k}` equals `maxConsecSubsum v k hkn`. -/
theorem mcsp_reduction_eq {n : ℕ} (v : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    maxConvCoeff (mcspVecA v) (mcspVecB v) ⟨n - k, by omega⟩ =
      maxConsecSubsum v k hkn := by
  have hterm :
      ∀ (j : ℕ) (hj : j ≤ n - k),
        mcspVecA v ⟨j, by omega⟩ + mcspVecB v ⟨(n - k) - j, by omega⟩ =
          consecSubsum v k j (by omega) := by
    intro j hj
    rw [mcspVecA_def, mcspVecB_def, consecSubsum_def]
    let w : ℕ → ℝ := fun idx ↦ if h : idx < n then v ⟨idx, h⟩ else 0
    have hA :
        (∑ i ∈ (Finset.range j).attach,
            v ⟨i.1, by have hi := Finset.mem_range.mp i.2; omega⟩) =
          ∑ i ∈ Finset.range j, w i := by
      rw [← Finset.sum_attach (Finset.range j) w]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := Finset.mem_range.mp i.2
      simp [w, show i.1 < n by omega]
    have hB :
        (∑ i ∈ (Finset.range (n - ((n - k) - j))).attach,
            v ⟨i.1, by have hi := Finset.mem_range.mp i.2; omega⟩) =
          ∑ i ∈ Finset.range (j + k), w i := by
      have hlen : n - ((n - k) - j) = j + k := by omega
      have hsum1 :
          (∑ i ∈ (Finset.range (n - ((n - k) - j))).attach,
              v ⟨i.1, by have hi := Finset.mem_range.mp i.2; omega⟩) =
            ∑ i ∈ (Finset.range (n - ((n - k) - j))).attach, w i.1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := Finset.mem_range.mp i.2
        simp [w, show i.1 < n by omega]
      rw [hsum1, Finset.sum_attach (Finset.range (n - ((n - k) - j))) w, hlen]
    have hC :
        (∑ i : Fin k, v ⟨j + i.1, by have hi := i.2; omega⟩) =
          ∑ i ∈ Finset.range k, w (j + i) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := i.2
      simp [w, show j + i.1 < n by omega]
    rw [hA, hB, hC, Finset.sum_range_add]
    ring
  rw [maxConvCoeff_def, maxConsecSubsum_def]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    have hj := Finset.mem_Icc.mp j.2
    dsimp only at hj
    have hle : j.1 ≤ n - k := by omega
    rw [hterm j.1 hle]
    exact Finset.le_sup'
      (fun u : {x // x ∈ Finset.Icc 0 (n - k)} ↦
        consecSubsum v k u.1 (by have hu := Finset.mem_Icc.mp u.2; omega))
      (Finset.mem_attach _ ⟨j.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩⟩)
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    have hj := Finset.mem_Icc.mp j.2
    rw [← hterm j.1 hj.2]
    exact Finset.le_sup'
      (fun u : {x // x ∈ Finset.Icc ((n - k) - n) (min (n - k) n)} ↦
        mcspVecA v ⟨u.1, by have hu := Finset.mem_Icc.mp u.2; omega⟩ +
          mcspVecB v ⟨(n - k) - u.1, by have hu := Finset.mem_Icc.mp u.2; omega⟩)
      (Finset.mem_attach _ ⟨j.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)

/-- Full-length MCSP identity (Section 5.1): `(mcspVecA v ⊞ mcspVecB v)_0 = ∑_{i=0}^{n-1} v_i`. -/
theorem mcsp_full_sum_eq {n : ℕ} (v : Fin n → ℝ) :
    maxConvCoeff (mcspVecA v) (mcspVecB v) ⟨0, by omega⟩ = ∑ i : Fin n, v i := by
  have h0 :
      mcspVecA v ⟨0, by omega⟩ + mcspVecB v ⟨0 - 0, by omega⟩ = ∑ i : Fin n, v i := by
    rw [mcspVecA_def, mcspVecB_def]
    simp only [Nat.sub_zero, Finset.range_zero, Finset.attach_empty, Finset.sum_empty, neg_zero,
      zero_add]
    refine Finset.sum_bij
      (fun i _ ↦ (⟨i.1, by have hi := Finset.mem_range.mp i.2; omega⟩ : Fin n))
      ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      have hv := congrArg Fin.val h
      exact Subtype.ext hv
    · intro i _
      refine ⟨⟨i.1, Finset.mem_range.mpr i.2⟩, Finset.mem_attach _ _, ?_⟩
      ext
      rfl
    · intro i _
      rfl
  rw [maxConvCoeff_def]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hi := Finset.mem_Icc.mp i.2
    dsimp only at hi
    have hi0 : i.1 = 0 := by omega
    simp only [hi0]
    exact le_of_eq h0
  · rw [← h0]
    exact Finset.le_sup'
      (fun u : {x // x ∈ Finset.Icc ((0 : ℕ) - n) (min 0 n)} ↦
        mcspVecA v ⟨u.1, by have hu := Finset.mem_Icc.mp u.2; omega⟩ +
          mcspVecB v ⟨0 - u.1, by have hu := Finset.mem_Icc.mp u.2; omega⟩)
      (Finset.mem_attach _ ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)

/-- Input vector `v = (1, 4, 2, 3, 8, 1, 1, 5, 6, 7, 5)` of Example 5.4. -/
def ex54Vec : Fin 11 → ℤ :=
  ![1, 4, 2, 3, 8, 1, 1, 5, 6, 7, 5]

/-- In Example 5.4, the largest sum of `2` consecutive entries of `ex54Vec` is `13` (`6 + 7`). -/
theorem ex54_maxConsecSubsum_two :
    maxConsecSubsumInt ex54Vec 2 (by omega) = 13 := by
  rw [maxConsecSubsumInt_def]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    obtain ⟨val, hmem⟩ := j
    rw [Finset.mem_Icc] at hmem
    have hle9 : val ≤ 9 := by omega
    interval_cases val <;> decide +revert
  · exact Finset.le_sup'
      (fun j : {x // x ∈ Finset.Icc 0 (11 - 2)} ↦
        ∑ i : Fin 2, ex54Vec ⟨j.1 + i.1, by
          have hj := Finset.mem_Icc.mp j.2
          have hi := i.2
          omega⟩)
      (Finset.mem_attach _ ⟨8, by decide⟩)

/-- In Example 5.4, the largest sum of `5` consecutive entries of `ex54Vec` is `24`
(`1 + 5 + 6 + 7 + 5`). -/
theorem ex54_maxConsecSubsum_five :
    maxConsecSubsumInt ex54Vec 5 (by omega) = 24 := by
  rw [maxConsecSubsumInt_def]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    obtain ⟨val, hmem⟩ := j
    rw [Finset.mem_Icc] at hmem
    have hle6 : val ≤ 6 := by omega
    interval_cases val <;> decide +revert
  · exact Finset.le_sup'
      (fun j : {x // x ∈ Finset.Icc 0 (11 - 5)} ↦
        ∑ i : Fin 5, ex54Vec ⟨j.1 + i.1, by
          have hj := Finset.mem_Icc.mp j.2
          have hi := i.2
          omega⟩)
      (Finset.mem_attach _ ⟨6, by decide⟩)

end MCSP

/-! ### Section 5.2: `t → 0⁺` duality and service curve constraints -/

section ServiceCurves

/-- As `t → 0⁺`, `logApprox v t` converges to `vecMin v`. -/
theorem tendsto_logApprox_nhdsGT_zero {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    Tendsto (logApprox v) (𝓝[>] 0) (𝓝 (vecMin v)) := by
  have hlim : Tendsto (fun t : ℝ ↦ -logApprox (-v) t⁻¹) (𝓝[>] 0) (𝓝 (-vecMax (-v))) :=
    ((tendsto_logApprox_atTop (-v)).comp tendsto_inv_nhdsGT_zero).neg
  rw [vecMax_neg, neg_neg] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hinv := logApprox_inv v (inv_pos.mpr ht)
  rw [inv_inv] at hinv
  linarith

/-- As `t → 0⁺`, `ratioApprox v t` converges to `vecMin v`. -/
theorem tendsto_ratioApprox_nhdsGT_zero {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    Tendsto (ratioApprox v) (𝓝[>] 0) (𝓝 (vecMin v)) := by
  have hlim : Tendsto (fun t : ℝ ↦ -ratioApprox (-v) t⁻¹) (𝓝[>] 0) (𝓝 (-vecMax (-v))) :=
    ((tendsto_ratioApprox_atTop (-v)).comp tendsto_inv_nhdsGT_zero).neg
  rw [vecMax_neg, neg_neg] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hinv := ratioApprox_inv v (inv_pos.mpr ht)
  rw [inv_inv] at hinv
  linarith

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {c : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_diffApprox_atTop {n : ℕ} [NeZero n] (w : Fin n → ℝ) {α : ℝ}
    (hα : 1 < α) :
    Tendsto (fun t : ℝ ↦ diffApprox w t α) atTop (𝓝 (vecMax w)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  set s := Finset.univ.filter (fun i ↦ w i < vecMax w)
  have hterm1 :
      ∀ i ∈ s,
        Tendsto (fun t : ℝ ↦ t ^ (w i - vecMax w) * (1 - α ^ (w i - vecMax w)))
          atTop (𝓝 0) := by
    intro i hi
    have hpos : 0 < vecMax w - w i := sub_pos.mpr (Finset.mem_filter.mp hi).2
    have ht0 : Tendsto (fun t : ℝ ↦ t ^ (w i - vecMax w)) atTop (𝓝 0) := by
      simpa [neg_sub] using tendsto_rpow_neg_atTop hpos
    simpa using ht0.mul tendsto_const_nhds
  have hterm2 :
      ∀ i ∈ s, Tendsto (fun t : ℝ ↦ (α * t) ^ (w i - vecMax w)) atTop (𝓝 0) := by
    intro i hi
    have hpos : 0 < vecMax w - w i := sub_pos.mpr (Finset.mem_filter.mp hi).2
    have ht0 : Tendsto (fun t : ℝ ↦ t ^ (w i - vecMax w)) atTop (𝓝 0) := by
      simpa [neg_sub] using tendsto_rpow_neg_atTop hpos
    have hmul : Tendsto (fun t : ℝ ↦ α * t) atTop atTop :=
      tendsto_id.const_mul_atTop hα0
    exact ht0.comp hmul
  have hnum :
      Tendsto
        (fun t : ℝ ↦
          ∑ i ∈ s, t ^ (w i - vecMax w) * (1 - α ^ (w i - vecMax w)))
        atTop (𝓝 0) := by
    simpa using tendsto_finset_sum_real s hterm1
  have hden :
      Tendsto
        (fun t : ℝ ↦
          (maxMult w : ℝ) + ∑ i ∈ s, (α * t) ^ (w i - vecMax w))
        atTop (𝓝 (maxMult w : ℝ)) := by
    have hsum :
        Tendsto (fun t : ℝ ↦ ∑ i ∈ s, (α * t) ^ (w i - vecMax w)) atTop (𝓝 0) := by
      simpa using tendsto_finset_sum_real s hterm2
    simpa using (tendsto_const_nhds (x := (maxMult w : ℝ))).add hsum
  have hμ : (maxMult w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (maxMult_pos w).ne'
  have hquot :
      Tendsto
        (fun t : ℝ ↦
          1 +
            (∑ i ∈ s, t ^ (w i - vecMax w) * (1 - α ^ (w i - vecMax w))) /
              ((maxMult w : ℝ) + ∑ i ∈ s, (α * t) ^ (w i - vecMax w)))
        atTop (𝓝 1) := by
    have hdiv := hnum.div hden hμ
    rw [zero_div] at hdiv
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
  have hlog :
      Tendsto
        (fun t : ℝ ↦
          Real.log
            (1 +
              (∑ i ∈ s, t ^ (w i - vecMax w) * (1 - α ^ (w i - vecMax w))) /
                ((maxMult w : ℝ) + ∑ i ∈ s, (α * t) ^ (w i - vecMax w))) /
            Real.log α)
        atTop (𝓝 0) := by
    have hcont : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    have hcomp := (hcont.tendsto.comp hquot).div_const (Real.log α)
    simpa using hcomp
  have hdiff : Tendsto (fun t : ℝ ↦ vecMax w - diffApprox w t α) atTop (𝓝 0) := by
    refine hlog.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (vecMax_sub_diffApprox_eq w ht hα0 hα.ne').symm
  simpa using (tendsto_const_nhds (x := vecMax w)).sub hdiff

/-- As `t → 0⁺`, `diffApprox v t α` (`α > 1`) converges to `vecMin v`. -/
theorem tendsto_diffApprox_nhdsGT_zero {n : ℕ} [NeZero n] (v : Fin n → ℝ) {α : ℝ}
    (hα : 1 < α) :
    Tendsto (fun t : ℝ ↦ diffApprox v t α) (𝓝[>] 0) (𝓝 (vecMin v)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hmul_gt : Tendsto (fun t : ℝ ↦ α * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun t : ℝ ↦ α * t) (𝓝[>] (0 : ℝ)) (𝓝 (α * 0)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_pos hα0 ht
  have hinv_atTop : Tendsto (fun t : ℝ ↦ (α * t)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hmul_gt
  have hlim :
      Tendsto (fun t : ℝ ↦ -diffApprox (-v) (α * t)⁻¹ α) (𝓝[>] 0) (𝓝 (-vecMax (-v))) :=
    ((tendsto_diffApprox_atTop (-v) hα).comp hinv_atTop).neg
  rw [vecMax_neg, neg_neg] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (diffApprox_inv_duality v ht hα0).symm

/-- Continuous min-plus convolution `(f ⊗ g)(T) = inf_{0 ≤ s ≤ T} (f(s) + g(T - s))` on
`[0, T]`. -/
noncomputable def minConvolution (f g : ℝ → ℝ) (T : ℝ) : ℝ :=
  sInf ((fun s : ℝ ↦ f s + g (T - s)) '' Set.Icc 0 T)

/-- Definitional expansion of `minConvolution`. -/
theorem minConvolution_def (f g : ℝ → ℝ) (T : ℝ) :
    minConvolution f g T = sInf ((fun s : ℝ ↦ f s + g (T - s)) '' Set.Icc 0 T) := rfl

/-- The lower service curve `β(T) = T` from Section 5.2. -/
def serviceCurveBeta (T : ℝ) : ℝ :=
  T

/-- Definitional expansion of `serviceCurveBeta`. -/
theorem serviceCurveBeta_def (T : ℝ) : serviceCurveBeta T = T := rfl

/-- Component evaluation of `serviceCurveBeta`. -/
@[simp]
theorem serviceCurveBeta_apply (T : ℝ) : serviceCurveBeta T = T := rfl

/-- The upper maximum service curve `γ(T) = 0` for `T ≤ 3` and `γ(T) = T - 3` for `T > 3`
(3-second delay service constraint from Section 5.2). -/
noncomputable def serviceCurveGamma (T : ℝ) : ℝ :=
  if T ≤ 3 then 0 else T - 3

/-- Definitional expansion of `serviceCurveGamma`. -/
theorem serviceCurveGamma_def (T : ℝ) :
    serviceCurveGamma T = if T ≤ 3 then 0 else T - 3 := rfl

/-- Component evaluation of `serviceCurveGamma`. -/
@[simp]
theorem serviceCurveGamma_apply (T : ℝ) :
    serviceCurveGamma T = if T ≤ 3 then 0 else T - 3 := rfl

/-- For `0 ≤ T`, the upper delay curve satisfies `serviceCurveGamma T ≤ serviceCurveBeta T`. -/
theorem serviceCurveGamma_le_serviceCurveBeta {T : ℝ} (hT : 0 ≤ T) :
    serviceCurveGamma T ≤ serviceCurveBeta T := by
  rw [serviceCurveGamma_apply, serviceCurveBeta_apply]
  split_ifs <;> linarith

/-- Any point `s ∈ [0, T]` gives an upper bound `minConvolution f g T ≤ f s + g (T - s)`
whenever the image of `[0, T]` is bounded below. -/
theorem minConvolution_le_of_mem {f g : ℝ → ℝ} {T s : ℝ}
    (hbdd : BddBelow ((fun u : ℝ ↦ f u + g (T - u)) '' Set.Icc 0 T))
    (hs : s ∈ Set.Icc 0 T) :
    minConvolution f g T ≤ f s + g (T - s) := by
  rw [minConvolution_def]
  exact csInf_le hbdd ⟨s, hs, rfl⟩

/-- Network calculus service-curve envelope: if an output arrival
curve `R_out` satisfies the lower service-curve witness `R s₀ + β(T - s₀) ≤ R_out T` for some
`s₀ ∈ [0, T]` (with `R(·) + β(T - ·)` bounded below on `[0, T]`) and the upper maximum service
curve constraint `R_out T ≤ R s + γ(T - s)` for all `s ∈ [0, T]`, then
`(R ⊗ β)(T) ≤ R_out T ≤ R(s) + γ(T - s)` for all `s ∈ [0, T]`. -/
theorem serviceCurve_bounds {R R_out : ℝ → ℝ} {T : ℝ}
    (hbdd : BddBelow ((fun s : ℝ ↦ R s + serviceCurveBeta (T - s)) '' Set.Icc 0 T))
    (hlo : ∃ s₀ ∈ Set.Icc 0 T, R s₀ + serviceCurveBeta (T - s₀) ≤ R_out T)
    (hhi : ∀ s ∈ Set.Icc 0 T, R_out T ≤ R s + serviceCurveGamma (T - s)) :
    minConvolution R serviceCurveBeta T ≤ R_out T ∧
      ∀ s ∈ Set.Icc 0 T, R_out T ≤ R s + serviceCurveGamma (T - s) := by
  refine ⟨?_, hhi⟩
  obtain ⟨s₀, hs₀, hle⟩ := hlo
  exact (minConvolution_le_of_mem hbdd hs₀).trans hle

end ServiceCurves

section ErrataWitnesses

/-- Counterexample to the heuristic bound $t^* > \max(e, n - 1, m - 1)$ in Algorithm 2: for $a =
(0, 0, 2) \in \mathbb{Z}^3$ ($n = 2$) and
$b = (0, 0, 0) \in \mathbb{Z}^3$ ($m = 2$), the middle slice $v^{(2)} = (0, 0, 2)$ has length
$N = 3$ and maximum multiplicity $\mu_M = 1$, so $(N - \mu_M)/\mu_M = 2 > 1 = \max(n - 1, m - 1)$
(while the sharp bound $t^* > \max(e, n, m)$ proved in `maxConD_eq_maxConvCoeffInt` holds). -/
theorem maxConD_slice_ratio_counterexample :
    let a : Fin 3 → ℤ := ![0, 0, 2]
    let b : Fin 3 → ℤ := ![0, 0, 0]
    let v := convSliceInt a b 2
    let vr : Fin (convSliceLen 2 2 2) → ℝ := fun r ↦ (v r : ℝ)
    convSliceLen 2 2 2 = 3 ∧
      maxMult vr = 1 ∧
      ((convSliceLen 2 2 2 : ℝ) - (maxMult vr : ℝ)) / (maxMult vr : ℝ) = 2 ∧
      ((max (2 - 1) (2 - 1) : ℕ) : ℝ) <
        ((convSliceLen 2 2 2 : ℝ) - (maxMult vr : ℝ)) / (maxMult vr : ℝ) := by
  intro a b v vr
  have hlen : convSliceLen 2 2 2 = 3 := by decide
  have hmax : vecMax vr = 2 := by
    rw [show vr = fun r ↦ (v r : ℝ) from rfl, vecMax_intCast]
    have hsup : Finset.univ.sup' Finset.univ_nonempty v = 2 := by decide
    rw [hsup]
    norm_num
  have hμ : maxMult vr = 1 := by
    rw [maxMult_def, hmax, mult_def]
    have hfilt : (Finset.univ.filter fun r : Fin (convSliceLen 2 2 2) ↦ vr r = 2) =
        {⟨2, by decide⟩} := by
      have hint : (Finset.univ.filter fun r : Fin (convSliceLen 2 2 2) ↦ v r = 2) =
          {⟨2, by decide⟩} := by decide
      convert hint using 2 with r
      dsimp [vr]
      exact_mod_cast Iff.rfl
    rw [hfilt, Finset.card_singleton]
  have hlenR : (convSliceLen 2 2 2 : ℝ) = 3 := by exact_mod_cast hlen
  have hμR : (maxMult vr : ℝ) = 1 := by exact_mod_cast hμ
  refine ⟨hlen, hμ, ?_, ?_⟩
  · rw [hlenR, hμR]
    norm_num
  · rw [hlenR, hμR]
    norm_num

/-- Counterexample to the typographical term $t^3 x^3$ in $A_t(x)$ in Example 5.1
(`\label{ex:MaxCon1}`, `SmoothMax.tex` line 973): for $a = (3, 1, 2, 4, 1, 2)$ and $t = 6$, the
printed polynomial $6^3 + 6^1 x + 6^2 x^2 + 6^3 x^3 + 6^1 x^4 + 6^2 x^5$ evaluates at $x = 1$ to
$516 \ne 1596 = A_6(1)$. -/
theorem ex51_poly_typo_counterexample :
    (6 : ℝ) ^ 3 + (6 : ℝ) ^ 1 * 1 + (6 : ℝ) ^ 2 * 1 ^ 2 + (6 : ℝ) ^ 3 * 1 ^ 3 +
      (6 : ℝ) ^ 1 * 1 ^ 4 + (6 : ℝ) ^ 2 * 1 ^ 5 = 516 ∧
    (polyFromPowVec (fun i ↦ (ex51VecA i : ℝ)) 6).eval 1 = 1596 ∧
    (516 : ℝ) ≠ 1596 := by
  refine ⟨by norm_num, ?_, ne_of_lt (by norm_num)⟩
  rw [polyFromPowVec_def]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Polynomial.eval_add, Polynomial.eval_zero,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one, ex51VecA]
  norm_num

end ErrataWitnesses

end Papers.arxiv_2306_11506
