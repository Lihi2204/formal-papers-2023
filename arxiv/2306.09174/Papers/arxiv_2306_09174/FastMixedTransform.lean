module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Potts, Pascal Schröter, "ANOVA
   approximation with mixed tensor product basis on scattered points", arXiv:2306.09174,
   https://arxiv.org/abs/2306.09174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09174.IndexSets
public import Papers.arxiv_2306_09174.MixedBasis

/-!
# Non-Equidistant Fast Mixed Transform and Grouped Mixed Transformations

Formalization of Section 4.1 (`\label{sec:4.1}`, lines 542–689) and Section 4.2 (`\label{sec:4.2}`,
lines 690–760) of Daniel Potts and Pascal Schröter, *ANOVA approximation with mixed tensor product
basis on scattered points* (`NFMT.tex`), built on
`Papers.«arxiv-2306.09174».IndexSets` and `Papers.«arxiv-2306.09174».MixedBasis`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2306.09174»`:

* **1D reductions**: `fourier_add_fourier_neg`,
  `unitCosineFun_eq_sqrt2_fourier_sum`, `unitChebyshevFun_eq_sqrt2_fourier_sum`,
  `sum_unitCosineFun_eq_sum_fourier`, `sum_unitChebyshevFun_eq_sum_fourier`.
* **NFMT maps, weights, and evaluation**: `nfmtCoordNodeMap`, `nfmtNodeMap`,
  `continuous_nfmtCoordNodeMap`, `continuous_nfmtNodeMap`, `nfmtCoordIndexMap`, `nfmtIndexMap`,
  `nfmtIndexMap_mem_hypercubeFreqSet`, `nfmtCoordWeight`, `nfmtCoeffWeight`, `nfmtFourierCoeff`,
  `nfmt_eval_eq`.
* **Matrix factorization, Algorithms 1 & 2, errata**: `nfmtFourierMatrix`,
  `nfmtDiagMatrix`, `nfmtProjMatrix`, `nfmtCanonInclMatrix`, `nfmtPullbackMatrix`,
  `nfmtPullbackMatrix_eq_nfmtProjMatrix_mul_canonIncl`, `mixedEvalMatrix_eq_nfmt_factorization`,
  `nfmt_alg1_mulVec`, `nfmt_alg2_transpose_mulVec`, `nfmt_alg2_conjTranspose_mulVec`,
  `erratum_eq3_diag_before_proj_fails`, `erratum_alg2_weight_at_k_fails`.
* **Grouped mixed transformations**: `restrictSignature`, `restrictDomain`,
  `extendIndex`, `restrictIndex`, `mixedModeFun_extendIndex`, `extendIndex_mem_thinnedFreqSet_iff`,
  `groupedBlockCanonMatrix`, `groupedBlockEval`, `mixedEvalMatrix_groupedFreqSet_eq_sum_blocks`,
  `mixedEvalMatrix_groupedFreqSet_mulVec_eq_sum_blocks`,
  `mixedEvalMatrix_groupedFreqSet_transpose_mulVec`,
  `mixedEvalMatrix_groupedFreqSet_conjTranspose_mulVec`.

## Source correspondence & errata

* `\label{sec:4.1}` (lines 542–689): `\eqref{eq:6m}`, `\eqref{eq:7}`, `\eqref{eq:22}`,
  `\eqref{eq:23}`, Theorem `\label{s:1}` (`\eqref{eq:13}`, `\eqref{eq:15}`), `\eqref{eq:3}`,
  Algorithms 1 & 2 (`\eqref{eq:2}`). `\label{sec:4.2}` (lines 690–760): `\eqref{eq:11}`,
  `\eqref{eq:18}`, Algorithms 3 & 4.
* **Errata**: (1) `\eqref{eq:3}` (lines 629–640) indexes `D` on `\mathcal{I}_{\mathbf{N}}^{\dbf}`
  after `\mathbf{P}^\top` instead of `\mathcal{I}_{\mathbf{N}}^{\expbf}` before pullback
  (`erratum_eq3_diag_before_proj_fails`); (2) Algorithm 2 (lines 670–675) checks `k_j` instead
  of `l_j` (`erratum_alg2_weight_at_k_fails`); (3) minor typos on lines 588 (`k_k`), 649/667
  (`\mathcal{I}_\Nbf^\dbf`), 713 (unrestricted `\mathcal{X}`), and 746 (`\phi_\mathbf{k}^{m,n}`).
-/

public section

namespace Papers.arxiv_2306_09174

open MeasureTheory
open scoped Matrix

/-! ### 1. One-Dimensional Trigonometric Reductions -/

section OneDimReductions

/-- Sum of conjugate-pair exponential Fourier modes `\phi_k^{\exp}(t) + \phi_{-k}^{\exp}(t)`. -/
theorem fourier_add_fourier_neg (k : ℤ) (t : ℝ) :
    _root_.fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) +
        _root_.fourier (T := (1 : ℝ)) (-k) (t : AddCircle (1 : ℝ)) =
      (2 * Real.cos (2 * Real.pi * k * t) : ℂ) := by
  rw [_root_.fourier_coe_apply, _root_.fourier_coe_apply]
  have h1 : (2 : ℂ) * Real.pi * Complex.I * k * t / (1 : ℝ) =
      ((2 * Real.pi * (k : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : (2 : ℂ) * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * t / (1 : ℝ) =
      ((-(2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, h2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- Positive-frequency half-period cosine mode as a symmetric Fourier sum at `x / 2`. -/
theorem unitCosineFun_eq_sqrt2_fourier_sum {k : ℕ} (hk : k ≠ 0) (x : unitInterval) :
    unitInterval.unitCosineFun k x = (Real.sqrt 2 / 2 : ℂ) *
      (_root_.fourier (T := (1 : ℝ)) (k : ℤ) (((x : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) +
        _root_.fourier (T := (1 : ℝ)) (-(k : ℤ)) (((x : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))) := by
  rw [unitInterval.unitCosineFun_of_ne_zero hk, fourier_add_fourier_neg]
  have hreal : Real.sqrt 2 * Real.cos (Real.pi * (k : ℝ) * (x : ℝ)) =
      Real.sqrt 2 / 2 * (2 * Real.cos (2 * Real.pi * ((k : ℤ) : ℝ) * ((x : ℝ) / 2))) := by
    rw [show 2 * Real.pi * ((k : ℤ) : ℝ) * ((x : ℝ) / 2) = Real.pi * (k : ℝ) * (x : ℝ) by
      push_cast; ring]; ring
  exact_mod_cast hreal

/-- Positive-frequency Chebyshev mode as a symmetric Fourier sum at `arccos (2x - 1) / (2π)`. -/
theorem unitChebyshevFun_eq_sqrt2_fourier_sum {k : ℕ} (hk : k ≠ 0) (x : unitInterval) :
    unitInterval.unitChebyshevFun k x = (Real.sqrt 2 / 2 : ℂ) *
      (_root_.fourier (T := (1 : ℝ)) (k : ℤ)
          ((Real.arccos (2 * (x : ℝ) - 1) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) +
        _root_.fourier (T := (1 : ℝ)) (-(k : ℤ))
          ((Real.arccos (2 * (x : ℝ) - 1) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) := by
  rw [unitInterval.unitChebyshevFun_of_ne_zero hk, fourier_add_fourier_neg]
  have hreal : Real.sqrt 2 * Real.cos ((k : ℝ) * Real.arccos (2 * (x : ℝ) - 1)) =
      Real.sqrt 2 / 2 * (2 * Real.cos (2 * Real.pi * ((k : ℤ) : ℝ) *
        (Real.arccos (2 * (x : ℝ) - 1) / (2 * Real.pi)))) := by
    rw [show 2 * Real.pi * ((k : ℤ) : ℝ) * (Real.arccos (2 * (x : ℝ) - 1) / (2 * Real.pi)) =
        (k : ℝ) * Real.arccos (2 * (x : ℝ) - 1) by push_cast; field_simp [Real.pi_ne_zero]]; ring
  exact_mod_cast hreal

private lemma sum_range_cos_mode_eq_sum_Icc (φ : ℕ → ℂ) (t : AddCircle (1 : ℝ))
    (h0 : φ 0 = 1) (hne : ∀ {k : ℕ}, k ≠ 0 → φ k = (Real.sqrt 2 / 2 : ℂ) *
      (_root_.fourier (T := (1 : ℝ)) (k : ℤ) t + _root_.fourier (T := (1 : ℝ)) (-(k : ℤ)) t))
    (N : ℕ) (c : ℕ → ℂ) :
    ∑ k ∈ Finset.range N, c k * φ k = ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1),
      (if m = 0 then (1 : ℂ) else (Real.sqrt 2 / 2 : ℂ)) * c m.natAbs *
        _root_.fourier (T := (1 : ℝ)) m t := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]; rcases N with _ | n
      · have h1 : Finset.Icc (-((0 : ℕ) : ℤ) + 1) (((0 : ℕ) : ℤ) - 1) = ∅ := by decide
        have h2 : Finset.Icc (-((0 + 1 : ℕ) : ℤ) + 1) (((0 + 1 : ℕ) : ℤ) - 1) = {0} := by decide
        rw [h1, h2, Finset.sum_empty, zero_add, Finset.sum_singleton, h0, mul_one,
          ite_eq_left rfl, one_mul, Int.natAbs_zero, _root_.fourier_zero, mul_one]
      · set M : ℕ := n + 1; have hM_ne : M ≠ 0 := Nat.succ_ne_zero n
        have hset : Finset.Icc (-((M + 1 : ℕ) : ℤ) + 1) (((M + 1 : ℕ) : ℤ) - 1) =
            insert (M : ℤ) (insert (-(M : ℤ)) (Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1))) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have hp : (M : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hM_ne
        rw [ite_eq_right hp, ite_eq_right (neg_ne_zero.mpr hp), Int.natAbs_natCast,
          Int.natAbs_neg, Int.natAbs_natCast, hne hM_ne]; ring

/-- Exact 1D transformation rewriting a half-period cosine sum into a Fourier sum at `x / 2`. -/
theorem sum_unitCosineFun_eq_sum_fourier (N : ℕ) (c : ℕ → ℂ) (x : unitInterval) :
    ∑ k ∈ Finset.range N, c k * unitInterval.unitCosineFun k x =
      ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1),
        (if m = 0 then (1 : ℂ) else (Real.sqrt 2 / 2 : ℂ)) * c m.natAbs *
          _root_.fourier (T := (1 : ℝ)) m (((x : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) :=
  sum_range_cos_mode_eq_sum_Icc (fun k ↦ unitInterval.unitCosineFun k x)
    (((x : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) (by rw [unitInterval.unitCosineFun_zero]; rfl)
    (fun hk ↦ unitCosineFun_eq_sqrt2_fourier_sum hk x) N c

/-- Exact 1D transformation rewriting a Chebyshev sum into a Fourier sum at
`arccos (2x - 1) / (2π)`. -/
theorem sum_unitChebyshevFun_eq_sum_fourier (N : ℕ) (c : ℕ → ℂ) (x : unitInterval) :
    ∑ k ∈ Finset.range N, c k * unitInterval.unitChebyshevFun k x =
      ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1),
        (if m = 0 then (1 : ℂ) else (Real.sqrt 2 / 2 : ℂ)) * c m.natAbs *
          _root_.fourier (T := (1 : ℝ)) m
            ((Real.arccos (2 * (x : ℝ) - 1) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) :=
  sum_range_cos_mode_eq_sum_Icc (fun k ↦ unitInterval.unitChebyshevFun k x)
    ((Real.arccos (2 * (x : ℝ) - 1) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))
    (by rw [unitInterval.unitChebyshevFun_zero]; rfl)
    (fun hk ↦ unitChebyshevFun_eq_sqrt2_fourier_sum hk x) N c

end OneDimReductions

/-! ### 2. NFMT Maps, Coefficient Weights, and Main Evaluation Theorem -/

section NfmtMaps

/-- One-dimensional NFMT coordinate node transformation `t_j : k.Domain → AddCircle 1`. -/
noncomputable def nfmtCoordNodeMap (k : BasisKind) : k.Domain → AddCircle (1 : ℝ) := match k with
  | .exp => id
  | .cos => fun x ↦ (((x : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))
  | .alg => fun x ↦ ((Real.arccos (2 * (x : ℝ) - 1) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))

/-- Defining equation for `Papers.«arxiv-2306.09174».nfmtCoordNodeMap`. -/
theorem nfmtCoordNodeMap_def (k : BasisKind) (x : k.Domain) : nfmtCoordNodeMap k x = match k, x with
    | .exp, x => x
    | .cos, x => (((x : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ))
    | .alg, x => ((Real.arccos (2 * (x : ℝ) - 1) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
  cases k <;> rfl
/-- Evaluation of `nfmtCoordNodeMap` on `.exp` coordinates. -/
@[simp, grind =] theorem nfmtCoordNodeMap_exp (x : AddCircle (1 : ℝ)) :
    nfmtCoordNodeMap .exp x = x := by unfold nfmtCoordNodeMap; rfl
/-- Evaluation of `nfmtCoordNodeMap` on `.cos` coordinates. -/
@[simp, grind =] theorem nfmtCoordNodeMap_cos (x : unitInterval) : nfmtCoordNodeMap .cos x =
    (((x : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) := by unfold nfmtCoordNodeMap; rfl
/-- Evaluation of `nfmtCoordNodeMap` on `.alg` coordinates. -/
@[simp, grind =] theorem nfmtCoordNodeMap_alg (x : unitInterval) : nfmtCoordNodeMap .alg x =
    ((Real.arccos (2 * (x : ℝ) - 1) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
  unfold nfmtCoordNodeMap; rfl

/-- Continuity of the coordinate node map `nfmtCoordNodeMap k`. -/
@[fun_prop] theorem continuous_nfmtCoordNodeMap (k : BasisKind) :
    Continuous (nfmtCoordNodeMap k) := by
  have hcoe : Continuous ((↑) : unitInterval → ℝ) := continuous_subtype_val
  cases k
  · simpa [show nfmtCoordNodeMap .exp = id from funext nfmtCoordNodeMap_exp] using continuous_id
  · simp only [show nfmtCoordNodeMap .cos = fun x : unitInterval ↦
      (((x : ℝ) / 2 : ℝ) : AddCircle (1 : ℝ)) from funext nfmtCoordNodeMap_cos]
    exact continuous_coinduced_rng.comp (hcoe.div_const 2)
  · simp only [show nfmtCoordNodeMap .alg = fun x : unitInterval ↦
      ((Real.arccos (2 * (x : ℝ) - 1) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) from
      funext nfmtCoordNodeMap_alg]
    exact continuous_coinduced_rng.comp ((Real.continuous_arccos.comp
      ((continuous_const.mul hcoe).sub continuous_const)).div_const (2 * Real.pi))

/-- One-dimensional NFMT index projection `s_j : ℤ → k.Index`. -/
def nfmtCoordIndexMap (k : BasisKind) (N : ℕ) : ℤ → k.Index := match k with
  | .exp => id
  | .cos => fun m ↦ if m = -((N / 2 : ℕ) : ℤ) then 0 else m.natAbs
  | .alg => fun m ↦ if m = -((N / 2 : ℕ) : ℤ) then 0 else m.natAbs

/-- Defining equation for `Papers.«arxiv-2306.09174».nfmtCoordIndexMap`. -/
theorem nfmtCoordIndexMap_def (k : BasisKind) (N : ℕ) (m : ℤ) : nfmtCoordIndexMap k N m =
    match k with
    | .exp => m
    | .cos => if m = -((N / 2 : ℕ) : ℤ) then 0 else m.natAbs
    | .alg => if m = -((N / 2 : ℕ) : ℤ) then 0 else m.natAbs := by cases k <;> rfl
/-- Evaluation of `nfmtCoordIndexMap` on `.exp` coordinates. -/
@[simp, grind =] theorem nfmtCoordIndexMap_exp (N : ℕ) (m : ℤ) :
    nfmtCoordIndexMap .exp N m = m := by unfold nfmtCoordIndexMap; rfl
/-- Evaluation of `nfmtCoordIndexMap` on `.cos` coordinates. -/
@[simp, grind =] theorem nfmtCoordIndexMap_cos (N : ℕ) (m : ℤ) : nfmtCoordIndexMap .cos N m =
    if m = -((N / 2 : ℕ) : ℤ) then 0 else m.natAbs := by unfold nfmtCoordIndexMap; rfl
/-- Evaluation of `nfmtCoordIndexMap` on `.alg` coordinates. -/
@[simp, grind =] theorem nfmtCoordIndexMap_alg (N : ℕ) (m : ℤ) : nfmtCoordIndexMap .alg N m =
    if m = -((N / 2 : ℕ) : ℤ) then 0 else m.natAbs := by unfold nfmtCoordIndexMap; rfl

/-- `nfmtCoordIndexMap k N` is a left inverse to `toExpIndex k`. -/
@[simp] theorem nfmtCoordIndexMap_toExpIndex (k : BasisKind) (N : ℕ) (n : k.Index) :
    nfmtCoordIndexMap k N (toExpIndex k n) = n := by
  have hcos (m : ℕ) : (if (m : ℤ) = -((N / 2 : ℕ) : ℤ) then 0 else (m : ℤ).natAbs) = m := by
    split_ifs with h
    · exact (Nat.cast_eq_zero.mp (by linarith [Int.natCast_nonneg m, Int.natCast_nonneg (N / 2)] :
        (m : ℤ) = 0)).symm
    · exact Int.natAbs_natCast m
  cases k
  · simp
  · change ℕ at n; simpa only [toExpIndex_cos, nfmtCoordIndexMap_cos] using hcos n
  · change ℕ at n; simpa only [toExpIndex_alg, nfmtCoordIndexMap_alg] using hcos n

/-- `nfmtCoordIndexMap k N` maps `coordHypercube .exp N` into `coordHypercube k N`. -/
theorem nfmtCoordIndexMap_mem_coordHypercube (k : BasisKind) {N : ℕ} {m : ℤ}
    (hm : m ∈ coordHypercube .exp N) : nfmtCoordIndexMap k N m ∈ coordHypercube k N := by
  rw [mem_coordHypercube_exp_iff] at hm; cases k
  · simpa [mem_coordHypercube_exp_iff] using hm
  · rw [nfmtCoordIndexMap_cos, mem_coordHypercube_cos_iff]; split_ifs with h <;> omega
  · rw [nfmtCoordIndexMap_alg, mem_coordHypercube_alg_iff]; split_ifs with h <;> omega

/-- One-dimensional NFMT diagonal weight (`1`, `0`, or `√2 / 2`). -/
noncomputable def nfmtCoordWeight (k : BasisKind) (N : ℕ) (m : ℤ) : ℂ :=
  if k = .exp ∨ m = 0 then 1
  else if k ≠ .exp ∧ m = -((N / 2 : ℕ) : ℤ) then 0 else (Real.sqrt 2 / 2 : ℂ)
/-- Defining equation for `Papers.«arxiv-2306.09174».nfmtCoordWeight`. -/
theorem nfmtCoordWeight_def (k : BasisKind) (N : ℕ) (m : ℤ) : nfmtCoordWeight k N m =
    if k = .exp ∨ m = 0 then 1
    else if k ≠ .exp ∧ m = -((N / 2 : ℕ) : ℤ) then 0 else (Real.sqrt 2 / 2 : ℂ) := by
  unfold nfmtCoordWeight; rfl
/-- On `.exp` coordinates, `nfmtCoordWeight` equals `1`. -/
@[simp, grind =] theorem nfmtCoordWeight_exp (N : ℕ) (m : ℤ) :
    nfmtCoordWeight .exp N m = 1 := by rw [nfmtCoordWeight_def, ite_eq_left (Or.inl rfl)]
/-- At zero frequency, `nfmtCoordWeight` equals `1`. -/
@[simp, grind =] theorem nfmtCoordWeight_zero (k : BasisKind) (N : ℕ) :
    nfmtCoordWeight k N 0 = 1 := by rw [nfmtCoordWeight_def, ite_eq_left (Or.inr rfl)]
/-- On non-exponential coordinates with `2 ≤ N`, the Nyquist mode `-(N / 2)` receives `0`. -/
theorem nfmtCoordWeight_neg_half {k : BasisKind} (hk : k ≠ .exp) {N : ℕ} (hN : 2 ≤ N) :
    nfmtCoordWeight k N (-((N / 2 : ℕ) : ℤ)) = 0 := by
  rw [nfmtCoordWeight_def, ite_eq_right (not_or.mpr ⟨hk, by omega⟩), ite_eq_left ⟨hk, rfl⟩]
/-- On non-exponential coordinates at nonzero modes other than `-(N / 2)`, `nfmtCoordWeight`
equals `√2 / 2`. -/
theorem nfmtCoordWeight_of_ne {k : BasisKind} (hk : k ≠ .exp) {N : ℕ} {m : ℤ} (hm0 : m ≠ 0)
    (hmN : m ≠ -((N / 2 : ℕ) : ℤ)) : nfmtCoordWeight k N m = (Real.sqrt 2 / 2 : ℂ) := by
  rw [nfmtCoordWeight_def, ite_eq_right (not_or.mpr ⟨hk, hm0⟩), ite_eq_right fun h ↦ hmN h.2]
/-- Every one-dimensional NFMT weight is real-valued, hence self-conjugate. -/
theorem star_nfmtCoordWeight (k : BasisKind) (N : ℕ) (m : ℤ) :
    star (nfmtCoordWeight k N m) = nfmtCoordWeight k N m := by
  rw [nfmtCoordWeight_def]; split_ifs <;> simp

section MultiDimMaps

variable {ι : Type*} (sig : ι → BasisKind)

/-- Multivariate NFMT node map `\mathbf{t}` from `MixedDomain sig` to
`MixedDomain (ι := ι) (fun _ ↦ BasisKind.exp)`. -/
noncomputable def nfmtNodeMap (x : MixedDomain sig) :
    MixedDomain (ι := ι) (fun _ ↦ BasisKind.exp) :=
  fun j ↦ nfmtCoordNodeMap (sig j) (x j)
/-- Defining equation for `Papers.«arxiv-2306.09174».nfmtNodeMap`. -/
theorem nfmtNodeMap_def (x : MixedDomain sig) : nfmtNodeMap sig x =
    fun j ↦ nfmtCoordNodeMap (sig j) (x j) := by unfold nfmtNodeMap; rfl
/-- Coordinatewise evaluation of `Papers.«arxiv-2306.09174».nfmtNodeMap`. -/
@[simp, grind =] theorem nfmtNodeMap_apply (x : MixedDomain sig) (j : ι) :
    nfmtNodeMap sig x j = nfmtCoordNodeMap (sig j) (x j) := by unfold nfmtNodeMap; rfl
/-- Continuity of `Papers.«arxiv-2306.09174».nfmtNodeMap`. -/
@[fun_prop] theorem continuous_nfmtNodeMap : Continuous (nfmtNodeMap sig) := by
  rw [show nfmtNodeMap sig = fun x j ↦ nfmtCoordNodeMap (sig j) (x j) from
    funext (nfmtNodeMap_def sig)]
  exact continuous_pi fun j ↦ (continuous_nfmtCoordNodeMap (sig j)).comp (continuous_apply j)

/-- Multivariate NFMT index projection `\mathbf{s}` from exponential to mixed indices. -/
def nfmtIndexMap (N : ι → ℕ) (k : MixedIndex (ι := ι) (fun _ ↦ BasisKind.exp)) :
    MixedIndex sig :=
  fun j ↦ nfmtCoordIndexMap (sig j) (N j) (k j)
/-- Defining equation for `Papers.«arxiv-2306.09174».nfmtIndexMap`. -/
theorem nfmtIndexMap_def (N : ι → ℕ) (k : MixedIndex (ι := ι) (fun _ ↦ BasisKind.exp)) :
    nfmtIndexMap sig N k = fun j ↦ nfmtCoordIndexMap (sig j) (N j) (k j) := by
  unfold nfmtIndexMap; rfl
/-- Coordinatewise evaluation of `Papers.«arxiv-2306.09174».nfmtIndexMap`. -/
@[simp, grind =] theorem nfmtIndexMap_apply (N : ι → ℕ)
    (k : MixedIndex (ι := ι) (fun _ ↦ BasisKind.exp)) (j : ι) :
    nfmtIndexMap sig N k j = nfmtCoordIndexMap (sig j) (N j) (k j) := by
  unfold nfmtIndexMap; rfl
/-- `nfmtIndexMap sig N` is a left inverse to `mixedToExpIndex sig`. -/
@[simp] theorem nfmtIndexMap_mixedToExpIndex (N : ι → ℕ) (k : MixedIndex sig) :
    nfmtIndexMap sig N (mixedToExpIndex sig k) = k := by ext j; simp

end MultiDimMaps

private lemma sum_coordHypercube_exp_filter_cos_like (wt : ℕ → ℤ → ℂ)
    (h0 : ∀ N, wt N 0 = 1) (hneg : ∀ N, 2 ≤ N → wt N (-((N / 2 : ℕ) : ℤ)) = 0)
    (hne : ∀ N m, m ≠ 0 → m ≠ -((N / 2 : ℕ) : ℤ) → wt N m = (Real.sqrt 2 / 2 : ℂ))
    {N n : ℕ} (hn : n < N / 2) (t : AddCircle (1 : ℝ)) :
    ∑ m ∈ (coordHypercube .exp N).filter
        (fun m ↦ (if m = -((N / 2 : ℕ) : ℤ) then 0 else m.natAbs) = n),
        wt N m * _root_.fourier (T := (1 : ℝ)) m t =
      if n = 0 then 1 else (Real.sqrt 2 / 2 : ℂ) *
        (_root_.fourier (T := (1 : ℝ)) (n : ℤ) t + _root_.fourier (T := (1 : ℝ)) (-(n : ℤ)) t) := by
  have h2 : 2 ≤ N := by omega
  by_cases hn0 : n = 0
  · subst hn0; have hM0 : (-((N / 2 : ℕ) : ℤ)) ≠ 0 := by omega
    have hfilt : (coordHypercube .exp N).filter (fun m ↦ (if m = -((N / 2 : ℕ) : ℤ) then 0 else
        m.natAbs) = 0) = {-((N / 2 : ℕ) : ℤ), 0} := by
      ext m; simp only [Finset.mem_filter, mem_coordHypercube_exp_iff, Finset.mem_insert,
        Finset.mem_singleton]
      split_ifs with hm
      · exact ⟨fun _ ↦ Or.inl hm, by rintro (rfl | rfl) <;>
          [exact ⟨⟨by omega, by omega⟩, rfl⟩; exact absurd hm hM0.symm]⟩
      · simp only [Int.natAbs_eq_zero]; refine ⟨fun h ↦ Or.inr h.2, fun h ↦ ⟨⟨by omega, by omega⟩,
          by rcases h with rfl | rfl <;> [exact absurd rfl hm; rfl]⟩⟩
    rw [hfilt, Finset.sum_pair hM0, hneg N h2, zero_mul, zero_add, h0 N, one_mul,
      _root_.fourier_zero, ite_eq_left rfl]
  · have hpn : (n : ℤ) ≠ -(n : ℤ) := by omega
    have hfilt : (coordHypercube .exp N).filter (fun m ↦ (if m = -((N / 2 : ℕ) : ℤ) then 0 else
        m.natAbs) = n) = {(n : ℤ), -(n : ℤ)} := by
      ext m; simp only [Finset.mem_filter, mem_coordHypercube_exp_iff, Finset.mem_insert,
        Finset.mem_singleton]
      split_ifs with hm
      · exact ⟨fun h ↦ absurd h.2 (Ne.symm hn0), by rintro (rfl | rfl) <;> omega⟩
      · refine ⟨fun ⟨_, _⟩ ↦ by omega, ?_⟩; rintro (rfl | rfl)
        · exact ⟨⟨by omega, by omega⟩, Int.natAbs_natCast n⟩
        · exact ⟨⟨by omega, by omega⟩, by simp⟩
    rw [hfilt, Finset.sum_pair hpn, hne N (n : ℤ) (by omega) (by omega),
      hne N (-(n : ℤ)) (by omega) (by omega), ← mul_add, ite_eq_right hn0]

private lemma sum_coordHypercube_exp_filter_nfmtCoordIndexMap (d : BasisKind) {N : ℕ}
    {n : d.Index} (hn : n ∈ coordHypercube d N) (x : d.Domain) :
    ∑ m ∈ (coordHypercube .exp N).filter (fun m ↦ nfmtCoordIndexMap d N m = n),
        nfmtCoordWeight d N m * _root_.fourier (T := (1 : ℝ)) m (nfmtCoordNodeMap d x) =
      d.modeFun n x := by
  cases d
  · rw [mem_coordHypercube_exp_iff] at hn
    rw [show (coordHypercube .exp N).filter (fun m ↦ nfmtCoordIndexMap .exp N m = n) = {n} from by
        ext m; simp only [Finset.mem_filter, mem_coordHypercube_exp_iff, nfmtCoordIndexMap_exp,
          Finset.mem_singleton]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hn, h⟩⟩,
      Finset.sum_singleton, nfmtCoordWeight_exp, one_mul, nfmtCoordNodeMap_exp,
      BasisKind.modeFun_exp]
  · change ℕ at n; rw [mem_coordHypercube_cos_iff] at hn; simp only [nfmtCoordIndexMap_cos]
    rw [sum_coordHypercube_exp_filter_cos_like (nfmtCoordWeight .cos)
      (fun _ ↦ nfmtCoordWeight_zero .cos _) (fun _ ↦ nfmtCoordWeight_neg_half (k := .cos)
      (by decide)) (fun _ _ ↦ nfmtCoordWeight_of_ne (k := .cos) (by decide)) hn]
    split_ifs with hn0
    · subst hn0; rw [BasisKind.modeFun_zero]; rfl
    · rw [nfmtCoordNodeMap_cos, BasisKind.modeFun_cos, unitCosineFun_eq_sqrt2_fourier_sum hn0 x]
  · change ℕ at n; rw [mem_coordHypercube_alg_iff] at hn; simp only [nfmtCoordIndexMap_alg]
    rw [sum_coordHypercube_exp_filter_cos_like (nfmtCoordWeight .alg)
      (fun _ ↦ nfmtCoordWeight_zero .alg _) (fun _ ↦ nfmtCoordWeight_neg_half (k := .alg)
      (by decide)) (fun _ _ ↦ nfmtCoordWeight_of_ne (k := .alg) (by decide)) hn]
    split_ifs with hn0
    · subst hn0; rw [BasisKind.modeFun_zero]; rfl
    · rw [nfmtCoordNodeMap_alg, BasisKind.modeFun_alg, unitChebyshevFun_eq_sqrt2_fourier_sum hn0 x]

section NfmtEval

variable {ι : Type*} [Fintype ι] (sig : ι → BasisKind)

/-- `nfmtIndexMap sig N` maps `hypercubeFreqSet (fun _ ↦ BasisKind.exp) N` into
`hypercubeFreqSet sig N` for every bandwidth vector `N : ι → ℕ`. -/
theorem nfmtIndexMap_mem_hypercubeFreqSet {N : ι → ℕ}
    {k : MixedIndex (ι := ι) (fun _ ↦ BasisKind.exp)}
    (hk : k ∈ hypercubeFreqSet (fun _ ↦ BasisKind.exp) N) :
    nfmtIndexMap sig N k ∈ hypercubeFreqSet sig N := by
  rw [mem_hypercubeFreqSet_iff] at hk ⊢; exact fun j ↦ nfmtCoordIndexMap_mem_coordHypercube _ (hk j)

/-- Multivariate NFMT weight factor multiplying coordinate weights across all dimensions. -/
noncomputable def nfmtCoeffWeight (N : ι → ℕ)
    (l : MixedIndex (ι := ι) (fun _ ↦ BasisKind.exp)) : ℂ :=
  ∏ j : ι, nfmtCoordWeight (sig j) (N j) (l j)
/-- Defining equation for `Papers.«arxiv-2306.09174».nfmtCoeffWeight`. -/
theorem nfmtCoeffWeight_def (N : ι → ℕ) : nfmtCoeffWeight sig N =
    fun l ↦ ∏ j : ι, nfmtCoordWeight (sig j) (N j) (l j) := by unfold nfmtCoeffWeight; rfl
/-- Pointwise evaluation of `Papers.«arxiv-2306.09174».nfmtCoeffWeight`. -/
@[simp, grind =] theorem nfmtCoeffWeight_apply (N : ι → ℕ)
    (l : MixedIndex (ι := ι) (fun _ ↦ BasisKind.exp)) : nfmtCoeffWeight sig N l =
    ∏ j : ι, nfmtCoordWeight (sig j) (N j) (l j) := by unfold nfmtCoeffWeight; rfl
/-- At the zero multi-index, `nfmtCoeffWeight` equals `1`. -/
theorem nfmtCoeffWeight_zero (N : ι → ℕ) : nfmtCoeffWeight sig N 0 = 1 := by simp
/-- Every multivariate NFMT weight factor is real-valued, hence self-conjugate. -/
theorem star_nfmtCoeffWeight (N : ι → ℕ) (l : MixedIndex (ι := ι) (fun _ ↦ BasisKind.exp)) :
    star (nfmtCoeffWeight sig N l) = nfmtCoeffWeight sig N l := by
  rw [nfmtCoeffWeight_apply, star_prod]
  exact Finset.prod_congr rfl fun j _ ↦ star_nfmtCoordWeight (sig j) (N j) (l j)

/-- Transformed Fourier coefficient `\hat{f}^{\expbf}_{\mathbf{l}}` used in the NFMT. -/
noncomputable def nfmtFourierCoeff (N : ι → ℕ) (c : MixedIndex sig → ℂ)
    (l : MixedIndex (ι := ι) (fun _ ↦ BasisKind.exp)) : ℂ :=
  c (nfmtIndexMap sig N l) * nfmtCoeffWeight sig N l
/-- Defining equation for `Papers.«arxiv-2306.09174».nfmtFourierCoeff`. -/
theorem nfmtFourierCoeff_def (N : ι → ℕ) (c : MixedIndex sig → ℂ) : nfmtFourierCoeff sig N c =
    fun l ↦ c (nfmtIndexMap sig N l) * nfmtCoeffWeight sig N l := by unfold nfmtFourierCoeff; rfl
/-- Pointwise evaluation of `Papers.«arxiv-2306.09174».nfmtFourierCoeff`. -/
@[simp, grind =] theorem nfmtFourierCoeff_apply (N : ι → ℕ) (c : MixedIndex sig → ℂ)
    (l : MixedIndex (ι := ι) (fun _ ↦ BasisKind.exp)) : nfmtFourierCoeff sig N c l =
    c (nfmtIndexMap sig N l) * nfmtCoeffWeight sig N l := by unfold nfmtFourierCoeff; rfl

/-- Fundamental NFMT evaluation identity: any multivariate mixed polynomial on
`hypercubeFreqSet sig N` coincides at `x` with a pure exponential polynomial on
`hypercubeFreqSet (fun _ ↦ BasisKind.exp) N` evaluated at `nfmtNodeMap sig x`. -/
theorem nfmt_eval_eq (N : ι → ℕ) (c : MixedIndex sig → ℂ) (x : MixedDomain sig) :
    ∑ k ∈ hypercubeFreqSet sig N, c k * mixedModeFun sig k x =
      ∑ l ∈ hypercubeFreqSet (fun _ ↦ BasisKind.exp) N, nfmtFourierCoeff sig N c l *
        mixedModeFun (fun _ ↦ BasisKind.exp) l (nfmtNodeMap sig x) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to fun l hl ↦ nfmtIndexMap_mem_hypercubeFreqSet sig hl]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hinner : ∑ l ∈ (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N).filter
        (fun l ↦ nfmtIndexMap sig N l = k), nfmtFourierCoeff sig N c l *
          mixedModeFun (fun _ ↦ BasisKind.exp) l (nfmtNodeMap sig x) =
      c k * ∑ l ∈ (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N).filter
          (fun l ↦ nfmtIndexMap sig N l = k), ∏ j : ι, nfmtCoordWeight (sig j) (N j) (l j) *
            _root_.fourier (T := (1 : ℝ)) (l j) (nfmtCoordNodeMap (sig j) (x j)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_; rw [Finset.mem_filter] at hl
    rw [nfmtFourierCoeff_apply, hl.2, nfmtCoeffWeight_apply, mixedModeFun_apply, mul_assoc,
      ← Finset.prod_mul_distrib]
    exact congrArg (c k * ·) (Finset.prod_congr rfl fun j _ ↦ by
      rw [BasisKind.modeFun_exp, nfmtNodeMap_apply])
  let F : ι → Finset ℤ := fun j ↦
    (coordHypercube .exp (N j)).filter (fun m ↦ nfmtCoordIndexMap (sig j) (N j) m = k j)
  rw [hinner, show (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N).filter
      (fun l ↦ nfmtIndexMap sig N l = k) = Fintype.piFinset F from by
      ext l; simp only [Finset.mem_filter, mem_hypercubeFreqSet_iff, Fintype.mem_piFinset, F,
        funext_iff, nfmtIndexMap_apply]
      exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨h1 j, h2 j⟩, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩,
    (Finset.prod_univ_sum F fun j m ↦ nfmtCoordWeight (sig j) (N j) m *
      _root_.fourier (T := (1 : ℝ)) m (nfmtCoordNodeMap (sig j) (x j))).symm, mixedModeFun_apply]
  exact congrArg (c k * ·) (Finset.prod_congr rfl fun j _ ↦
    (sum_coordHypercube_exp_filter_nfmtCoordIndexMap (sig j)
      ((mem_hypercubeFreqSet_iff sig N k).mp hk j) (x j)).symm)

end NfmtEval

end NfmtMaps

/-! ### 3. Matrix Factorization, Algorithms 1 & 2, and Section 4.1 Errata Witnesses -/

section MatrixFactorization

section NfmtMatrices

variable {ι : Type*} [Fintype ι] (sig : ι → BasisKind)

/-- Non-equidistant Fourier matrix `\mathbf{A}` evaluated at `nfmtNodeMap sig ∘ X`. -/
noncomputable def nfmtFourierMatrix {ιX : Type*} (X : ιX → MixedDomain sig) (N : ι → ℕ) :
    Matrix ιX (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N) ℂ :=
  mixedEvalMatrix (fun _ ↦ BasisKind.exp) (nfmtNodeMap sig ∘ X)
    (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N)

/-- Defining equation for `Papers.«arxiv-2306.09174».nfmtFourierMatrix`. -/
theorem nfmtFourierMatrix_def {ιX : Type*} (X : ιX → MixedDomain sig) (N : ι → ℕ) :
    nfmtFourierMatrix sig X N =
      mixedEvalMatrix (fun _ ↦ BasisKind.exp) (nfmtNodeMap sig ∘ X)
        (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N) := by
  unfold nfmtFourierMatrix; rfl
/-- Entrywise evaluation of `Papers.«arxiv-2306.09174».nfmtFourierMatrix`. -/
@[simp, grind =] theorem nfmtFourierMatrix_apply {ιX : Type*} (X : ιX → MixedDomain sig)
    (N : ι → ℕ) (j : ιX) (l : hypercubeFreqSet (fun _ ↦ BasisKind.exp) N) :
    nfmtFourierMatrix sig X N j l = mixedModeFun (fun _ ↦ BasisKind.exp) l.1
      (nfmtNodeMap sig (X j)) := by rw [nfmtFourierMatrix_def, mixedEvalMatrix_apply]; rfl

/-- Diagonal NFMT weight matrix `\mathbf{D}_{\expbf}` on
`hypercubeFreqSet (fun _ ↦ BasisKind.exp) N`. -/
noncomputable def nfmtDiagMatrix (N : ι → ℕ) :
    Matrix (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N)
      (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N) ℂ :=
  Matrix.diagonal fun l ↦ nfmtCoeffWeight sig N l.1
/-- Defining equation for `Papers.«arxiv-2306.09174».nfmtDiagMatrix`. -/
theorem nfmtDiagMatrix_def (N : ι → ℕ) : nfmtDiagMatrix sig N =
    Matrix.diagonal fun l ↦ nfmtCoeffWeight sig N l.1 := by unfold nfmtDiagMatrix; rfl
/-- Entrywise evaluation of `Papers.«arxiv-2306.09174».nfmtDiagMatrix`. -/
@[simp, grind =] theorem nfmtDiagMatrix_apply (N : ι → ℕ)
    (l l' : hypercubeFreqSet (fun _ ↦ BasisKind.exp) N) : nfmtDiagMatrix sig N l l' =
    if l = l' then nfmtCoeffWeight sig N l.1 else 0 := by rw [nfmtDiagMatrix_def]; rfl
/-- `nfmtDiagMatrix` is symmetric under matrix transposition. -/
theorem nfmtDiagMatrix_transpose (N : ι → ℕ) : (nfmtDiagMatrix sig N)ᵀ = nfmtDiagMatrix sig N := by
  rw [nfmtDiagMatrix_def, Matrix.diagonal_transpose]
/-- `nfmtDiagMatrix` is Hermitian because all NFMT weights are real. -/
theorem nfmtDiagMatrix_conjTranspose (N : ι → ℕ) :
    (nfmtDiagMatrix sig N)ᴴ = nfmtDiagMatrix sig N := by
  ext l l'; rw [Matrix.conjTranspose_apply, nfmtDiagMatrix_apply, nfmtDiagMatrix_apply]
  by_cases h : l' = l
  · subst h; rw [ite_eq_left rfl, star_nfmtCoeffWeight]
  · simp [h, Ne.symm h]

/-- Exponential-space projection matrix `\mathbf{P}_{\expbf}`. -/
noncomputable def nfmtProjMatrix (N : ι → ℕ) :
    Matrix (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N)
      (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N) ℂ :=
  Matrix.of fun l l' ↦ if l'.1 = mixedToExpIndex sig (nfmtIndexMap sig N l.1) then 1 else 0
/-- Defining equation for `Papers.«arxiv-2306.09174».nfmtProjMatrix`. -/
theorem nfmtProjMatrix_def (N : ι → ℕ) : nfmtProjMatrix sig N = Matrix.of fun l l' ↦
    if l'.1 = mixedToExpIndex sig (nfmtIndexMap sig N l.1) then 1 else 0 := by
  unfold nfmtProjMatrix; rfl
/-- Entrywise evaluation of `Papers.«arxiv-2306.09174».nfmtProjMatrix`. -/
@[simp, grind =] theorem nfmtProjMatrix_apply (N : ι → ℕ)
    (l l' : hypercubeFreqSet (fun _ ↦ BasisKind.exp) N) : nfmtProjMatrix sig N l l' =
    if l'.1 = mixedToExpIndex sig (nfmtIndexMap sig N l.1) then 1 else 0 := by
  rw [nfmtProjMatrix_def]; rfl

/-- Canonical inclusion matrix `\mathbf{\Pi}` embedding `hypercubeFreqSet sig N`. -/
noncomputable def nfmtCanonInclMatrix (N : ι → ℕ) :
    Matrix (hypercubeFreqSet sig N)
      (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N) ℂ :=
  Matrix.of fun k l ↦ if mixedToExpIndex sig k.1 = l.1 then 1 else 0
/-- Defining equation for `Papers.«arxiv-2306.09174».nfmtCanonInclMatrix`. -/
theorem nfmtCanonInclMatrix_def (N : ι → ℕ) : nfmtCanonInclMatrix sig N =
    Matrix.of fun k l ↦ if mixedToExpIndex sig k.1 = l.1 then 1 else 0 := by
  unfold nfmtCanonInclMatrix; rfl
/-- Entrywise evaluation of `Papers.«arxiv-2306.09174».nfmtCanonInclMatrix`. -/
@[simp, grind =] theorem nfmtCanonInclMatrix_apply (N : ι → ℕ) (k : hypercubeFreqSet sig N)
    (l : hypercubeFreqSet (fun _ ↦ BasisKind.exp) N) : nfmtCanonInclMatrix sig N k l =
    if mixedToExpIndex sig k.1 = l.1 then 1 else 0 := by rw [nfmtCanonInclMatrix_def]; rfl

/-- Pullback matrix from `hypercubeFreqSet (fun _ ↦ BasisKind.exp) N` to
`hypercubeFreqSet sig N`. -/
noncomputable def nfmtPullbackMatrix (N : ι → ℕ) :
    Matrix (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N)
      (hypercubeFreqSet sig N) ℂ :=
  Matrix.of fun l k ↦ if nfmtIndexMap sig N l.1 = k.1 then 1 else 0
/-- Defining equation for `Papers.«arxiv-2306.09174».nfmtPullbackMatrix`. -/
theorem nfmtPullbackMatrix_def (N : ι → ℕ) : nfmtPullbackMatrix sig N =
    Matrix.of fun l k ↦ if nfmtIndexMap sig N l.1 = k.1 then 1 else 0 := by
  unfold nfmtPullbackMatrix; rfl
/-- Entrywise evaluation of `Papers.«arxiv-2306.09174».nfmtPullbackMatrix`. -/
@[simp, grind =] theorem nfmtPullbackMatrix_apply (N : ι → ℕ)
    (l : hypercubeFreqSet (fun _ ↦ BasisKind.exp) N) (k : hypercubeFreqSet sig N) :
    nfmtPullbackMatrix sig N l k = if nfmtIndexMap sig N l.1 = k.1 then 1 else 0 := by
  rw [nfmtPullbackMatrix_def]; rfl

/-- Conjugate transpose of `nfmtPullbackMatrix` agrees with its transpose. -/
theorem nfmtPullbackMatrix_conjTranspose (N : ι → ℕ) :
    (nfmtPullbackMatrix sig N)ᴴ = (nfmtPullbackMatrix sig N)ᵀ := by
  ext k l; rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, nfmtPullbackMatrix_apply]
  split_ifs <;> simp

/-- Factoring `nfmtPullbackMatrix` as `nfmtProjMatrix sig N * (nfmtCanonInclMatrix sig N)ᵀ`. -/
theorem nfmtPullbackMatrix_eq_nfmtProjMatrix_mul_canonIncl (N : ι → ℕ) :
    nfmtPullbackMatrix sig N = nfmtProjMatrix sig N * (nfmtCanonInclMatrix sig N)ᵀ := by
  ext l k; rw [nfmtPullbackMatrix_apply, Matrix.mul_apply]
  let l₀ : hypercubeFreqSet (fun _ ↦ BasisKind.exp) N :=
    ⟨mixedToExpIndex sig (nfmtIndexMap sig N l.1),
      mixedToExpIndex_mem_hypercubeFreqSet sig (nfmtIndexMap_mem_hypercubeFreqSet sig l.2)⟩
  rw [Finset.sum_eq_single l₀ (fun l' _ hl' ↦ by
      rw [nfmtProjMatrix_apply, ite_eq_right fun h ↦ hl' (Subtype.ext h), zero_mul])
    (fun hl₀ ↦ absurd (Finset.mem_univ l₀) hl₀)]
  simp only [nfmtProjMatrix_apply, Matrix.transpose_apply, nfmtCanonInclMatrix_apply, l₀,
    ite_true, one_mul]
  by_cases hlk : nfmtIndexMap sig N l.1 = k.1
  · simp [hlk]
  · rw [ite_eq_right hlk, ite_eq_right fun h ↦ hlk ((mixedToExpIndex_injective sig h).symm)]

/-- Corrected NFMT matrix factorization of `mixedEvalMatrix sig X (hypercubeFreqSet sig N)`. -/
theorem mixedEvalMatrix_eq_nfmt_factorization {ιX : Type*} (X : ιX → MixedDomain sig)
    (N : ι → ℕ) :
    mixedEvalMatrix sig X (hypercubeFreqSet sig N) =
        nfmtFourierMatrix sig X N * nfmtDiagMatrix sig N * nfmtProjMatrix sig N *
          (nfmtCanonInclMatrix sig N)ᵀ ∧
      mixedEvalMatrix sig X (hypercubeFreqSet sig N) =
        nfmtFourierMatrix sig X N * nfmtDiagMatrix sig N * nfmtPullbackMatrix sig N := by
  have hpull : mixedEvalMatrix sig X (hypercubeFreqSet sig N) =
      nfmtFourierMatrix sig X N * nfmtDiagMatrix sig N * nfmtPullbackMatrix sig N := by
    ext j k; rw [mixedEvalMatrix_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, nfmtFourierMatrix_apply, nfmtDiagMatrix_apply,
      nfmtPullbackMatrix_apply]
    have hsimp : ∑ l : hypercubeFreqSet (fun _ ↦ BasisKind.exp) N,
          (∑ l' : hypercubeFreqSet (fun _ ↦ BasisKind.exp) N,
            mixedModeFun (fun _ ↦ BasisKind.exp) l'.1 (nfmtNodeMap sig (X j)) *
              if l' = l then nfmtCoeffWeight sig N l'.1 else 0) *
            (if nfmtIndexMap sig N l.1 = k.1 then 1 else 0) =
        ∑ l ∈ (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N).attach,
          nfmtFourierCoeff sig N (fun k' ↦ if k' = k.1 then 1 else 0) l.1 *
            mixedModeFun (fun _ ↦ BasisKind.exp) l.1 (nfmtNodeMap sig (X j)) := by
      rw [← Finset.univ_eq_attach]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_eq_single l (fun l' _ hl' ↦ by simp [hl'])
        (fun hl ↦ absurd (Finset.mem_univ l) hl)]
      simp only [ite_true, nfmtFourierCoeff_apply]; ring
    rw [hsimp, Finset.sum_attach (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N) fun l ↦
        nfmtFourierCoeff sig N (fun k' ↦ if k' = k.1 then 1 else 0) l *
          mixedModeFun (fun _ ↦ BasisKind.exp) l (nfmtNodeMap sig (X j)),
      ← nfmt_eval_eq sig N (fun k' ↦ if k' = k.1 then 1 else 0) (X j),
      Finset.sum_eq_single k.1 (fun k' _ hk' ↦ by simp [hk']) (fun hk ↦ absurd k.2 hk)]
    simp
  refine ⟨?_, hpull⟩
  rw [hpull, nfmtPullbackMatrix_eq_nfmtProjMatrix_mul_canonIncl sig N]
  simp only [Matrix.mul_assoc]

/-- Forward NFMT matrix-vector evaluation of a mixed polynomial on `hypercubeFreqSet sig N`. -/
theorem nfmt_alg1_mulVec {ιX : Type*} (X : ιX → MixedDomain sig) (N : ι → ℕ)
    (c : MixedIndex sig → ℂ) :
    mixedEvalMatrix sig X (hypercubeFreqSet sig N) *ᵥ (fun k ↦ c k.1) =
      nfmtFourierMatrix sig X N *ᵥ (fun l ↦ nfmtFourierCoeff sig N c l.1) := by
  ext j; rw [mixedEvalMatrix_mulVec_sum, nfmt_eval_eq sig N c (X j), nfmtFourierMatrix_def,
    mixedEvalMatrix_mulVec_sum]; rfl

private lemma nfmtPullback_transpose_mul_nfmtDiag_mulVec (N : ι → ℕ)
    (v : hypercubeFreqSet (fun _ ↦ BasisKind.exp) N → ℂ) (k : hypercubeFreqSet sig N) :
    ((nfmtPullbackMatrix sig N)ᵀ *ᵥ (nfmtDiagMatrix sig N *ᵥ v)) k =
      ∑ l ∈ (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N).attach.filter
          (fun l ↦ nfmtIndexMap sig N l.1 = k.1), nfmtCoeffWeight sig N l.1 * v l := by
  rw [Matrix.mulVec]; simp only [dotProduct, Matrix.transpose_apply, nfmtPullbackMatrix_apply]
  rw [← Finset.univ_eq_attach, Finset.sum_filter]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hD : (nfmtDiagMatrix sig N *ᵥ v) l = nfmtCoeffWeight sig N l.1 * v l := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single l (fun l' _ hl' ↦ by simp [hl'.symm])
      (fun hl ↦ absurd (Finset.mem_univ l) hl)]; simp
  rw [hD]; split_ifs <;> ring

/-- Transposed NFMT evaluation of `((mixedEvalMatrix sig X (hypercubeFreqSet sig N))ᵀ *ᵥ g)` via
`nfmtFourierMatrix`. -/
theorem nfmt_alg2_transpose_mulVec {ιX : Type*} [Fintype ιX] (X : ιX → MixedDomain sig)
    (N : ι → ℕ) (g : ιX → ℂ) (k : hypercubeFreqSet sig N) :
    ((mixedEvalMatrix sig X (hypercubeFreqSet sig N))ᵀ *ᵥ g) k =
      ∑ l ∈ (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N).attach.filter
          (fun l ↦ nfmtIndexMap sig N l.1 = k.1),
        nfmtCoeffWeight sig N l.1 * ((nfmtFourierMatrix sig X N)ᵀ *ᵥ g) l := by
  rw [(mixedEvalMatrix_eq_nfmt_factorization sig X N).2, Matrix.transpose_mul,
    Matrix.transpose_mul, nfmtDiagMatrix_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact nfmtPullback_transpose_mul_nfmtDiag_mulVec sig N _ k

/-- Adjoint NFMT evaluation of `((mixedEvalMatrix sig X (hypercubeFreqSet sig N))ᴴ *ᵥ g)` via
`nfmtFourierMatrix`. -/
theorem nfmt_alg2_conjTranspose_mulVec {ιX : Type*} [Fintype ιX] (X : ιX → MixedDomain sig)
    (N : ι → ℕ) (g : ιX → ℂ) (k : hypercubeFreqSet sig N) :
    ((mixedEvalMatrix sig X (hypercubeFreqSet sig N))ᴴ *ᵥ g) k =
      ∑ l ∈ (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N).attach.filter
          (fun l ↦ nfmtIndexMap sig N l.1 = k.1),
        nfmtCoeffWeight sig N l.1 * ((nfmtFourierMatrix sig X N)ᴴ *ᵥ g) l := by
  rw [(mixedEvalMatrix_eq_nfmt_factorization sig X N).2, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, nfmtDiagMatrix_conjTranspose, nfmtPullbackMatrix_conjTranspose,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact nfmtPullback_transpose_mul_nfmtDiag_mulVec sig N _ k

end NfmtMatrices

private def erratumCosX : Fin 1 → MixedDomain ![.cos] :=
  ![fun ⟨i, hi⟩ ↦ match i, hi with | 0, _ => (0 : unitInterval)]

private lemma erratum_cos4_filter :
    let sig : Fin 1 → BasisKind := ![.cos]; let N : Fin 1 → ℕ := ![4]
    let k₀ : hypercubeFreqSet sig N := ⟨0, (mem_hypercubeFreqSet_iff _ _ _).mpr fun j ↦ by
      fin_cases j; exact (zero_mem_coordHypercube_iff _ _).mpr (by decide)⟩
    let lneg : hypercubeFreqSet (fun _ ↦ BasisKind.exp) N :=
      ⟨fun _ ↦ -2, (mem_hypercubeFreqSet_iff _ _ _).mpr fun j ↦ by fin_cases j; simp [N]⟩
    let lzero : hypercubeFreqSet (fun _ ↦ BasisKind.exp) N :=
      ⟨fun _ ↦ 0, (mem_hypercubeFreqSet_iff _ _ _).mpr fun j ↦ by fin_cases j; simp [N]⟩
    lneg ≠ lzero ∧ (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N).attach.filter
        (fun l ↦ nfmtIndexMap sig N l.1 = k₀.1) = {lneg, lzero} ∧
      (∀ l : hypercubeFreqSet (fun _ ↦ BasisKind.exp) N,
        nfmtFourierMatrix sig erratumCosX N 0 l = 1) := by
  intro sig N k₀ lneg lzero
  refine ⟨fun h ↦ by have h0 := congrFun (congrArg Subtype.val h) 0; norm_num [lneg, lzero] at h0,
    ?_, fun l ↦ ?_⟩
  · ext l; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    have hmem := (mem_hypercubeFreqSet_iff _ _ _).mp l.2 0; rw [mem_coordHypercube_exp_iff] at hmem
    change (-((4 / 2 : ℕ) : ℤ)) ≤ l.1 0 ∧ l.1 0 < ((4 / 2 : ℕ) : ℤ) at hmem
    have hiff : nfmtIndexMap sig N l.1 = k₀.1 ↔ l = lneg ∨ l = lzero := by
      simp only [Subtype.ext_iff, funext_iff, Fin.forall_fin_one, nfmtIndexMap_apply, sig, N, k₀,
        Matrix.cons_val_zero, Pi.zero_apply, nfmtCoordIndexMap_cos, lneg, lzero]
      change (if l.1 0 = -((4 / 2 : ℕ) : ℤ) then (0 : ℕ) else (l.1 0).natAbs) = 0 ↔
        l.1 0 = -2 ∨ l.1 0 = 0
      norm_num at hmem ⊢; by_cases h : l.1 0 = -2 <;> simp [h]
    exact ⟨fun h ↦ hiff.mp h.2, fun h ↦ ⟨Finset.mem_attach _ l, hiff.mpr h⟩⟩
  · have hX0 : nfmtNodeMap sig (erratumCosX 0) = 0 := by ext j; fin_cases j; simp [erratumCosX, sig]
    rw [nfmtFourierMatrix_apply, hX0, mixedModeFun_apply, Fin.prod_univ_one,
      BasisKind.modeFun_exp, Pi.zero_apply, _root_.fourier_eval_zero]

/-- Counterexample showing that diagonal NFMT weights on `hypercubeFreqSet sig N` after
`nfmtPullbackMatrix` yield `2 ≠ 1` at `(0, k₀)` for `sig = ![.cos]`, `N = ![4]`, `X = ![0]`. -/
theorem erratum_eq3_diag_before_proj_fails :
    let sig : Fin 1 → BasisKind := ![.cos]; let N : Fin 1 → ℕ := ![4]
    let X : Fin 1 → MixedDomain sig :=
      ![fun ⟨i, hi⟩ ↦ match i, hi with | 0, _ => (0 : unitInterval)]
    let k₀ : hypercubeFreqSet sig N := ⟨0, (mem_hypercubeFreqSet_iff _ _ _).mpr fun j ↦ by
      fin_cases j; exact (zero_mem_coordHypercube_iff _ _).mpr (by decide)⟩
    let diagOnHypercube : Matrix (hypercubeFreqSet sig N) (hypercubeFreqSet sig N) ℂ :=
      Matrix.diagonal fun k ↦ ∏ j, nfmtCoordWeight (sig j) (N j) (toExpIndex (sig j) (k.1 j))
    (nfmtFourierMatrix sig X N * nfmtPullbackMatrix sig N * diagOnHypercube) 0 k₀ = 2 ∧
      (2 : ℂ) ≠ mixedModeFun sig 0 (X 0) ∧ mixedModeFun sig 0 (X 0) = 1 := by
  intro sig N X k₀ diagOnHypercube; rw [show X = erratumCosX from rfl]
  obtain ⟨hne, hfilt, hmat⟩ := erratum_cos4_filter
  have hmode : mixedModeFun sig 0 (erratumCosX 0) = 1 := by simp [mixedModeFun_zero]
  have hp : (nfmtFourierMatrix sig erratumCosX N * nfmtPullbackMatrix sig N * diagOnHypercube) 0
      k₀ = (nfmtFourierMatrix sig erratumCosX N * nfmtPullbackMatrix sig N) 0 k₀ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [diagOnHypercube, hk])
      (fun hk ↦ absurd (Finset.mem_univ k₀) hk)]; simp [diagOnHypercube, k₀]
  have hsum : (nfmtFourierMatrix sig erratumCosX N * nfmtPullbackMatrix sig N) 0 k₀ = 2 := by
    rw [Matrix.mul_apply, Finset.univ_eq_attach]
    simp_rw [nfmtPullbackMatrix_apply, show ∀ l, nfmtFourierMatrix sig erratumCosX N 0 l = 1 from
      hmat, one_mul]
    rw [show (∑ l ∈ (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N).attach,
        if nfmtIndexMap sig N l.1 = k₀.1 then (1 : ℂ) else 0) =
        ∑ l ∈ (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N).attach.filter
          (fun l ↦ nfmtIndexMap sig N l.1 = k₀.1), (1 : ℂ) from (Finset.sum_filter _ _).symm,
      hfilt, Finset.sum_pair hne]; norm_num
  refine ⟨hp.trans hsum, ?_, hmode⟩; rw [hmode]; norm_num

/-- Counterexample showing that evaluating `nfmtCoordWeight` at `k_j` instead of `l_j` in the
transposed NFMT yields `2 ≠ 1 = ((mixedEvalMatrix sig X (hypercubeFreqSet sig N))ᵀ *ᵥ ![1]) k₀`.
-/
theorem erratum_alg2_weight_at_k_fails :
    let sig : Fin 1 → BasisKind := ![.cos]; let N : Fin 1 → ℕ := ![4]
    let X : Fin 1 → MixedDomain sig :=
      ![fun ⟨i, hi⟩ ↦ match i, hi with | 0, _ => (0 : unitInterval)]
    let k₀ : hypercubeFreqSet sig N := ⟨0, (mem_hypercubeFreqSet_iff _ _ _).mpr fun j ↦ by
      fin_cases j; exact (zero_mem_coordHypercube_iff _ _).mpr (by decide)⟩
    let g : Fin 1 → ℂ := ![1]
    (∑ l ∈ (hypercubeFreqSet (fun _ ↦ BasisKind.exp) N).attach.filter
          (fun l ↦ nfmtIndexMap sig N l.1 = k₀.1),
        (∏ j, nfmtCoordWeight (sig j) (N j) (toExpIndex (sig j) (k₀.1 j))) *
          ((nfmtFourierMatrix sig X N)ᵀ *ᵥ g) l) = 2 ∧
      ((mixedEvalMatrix sig X (hypercubeFreqSet sig N))ᵀ *ᵥ g) k₀ = 1 ∧ (2 : ℂ) ≠ 1 := by
  intro sig N X k₀ g; rw [show X = erratumCosX from rfl]
  obtain ⟨hne, hfilt, hmat⟩ := erratum_cos4_filter
  have htrue : ((mixedEvalMatrix sig erratumCosX (hypercubeFreqSet sig N))ᵀ *ᵥ g) k₀ = 1 := by
    rw [mixedEvalMatrix_transpose_mulVec, Fin.sum_univ_one]; simp [g, k₀, mixedModeFun_zero]
  have hmatT : ∀ l, ((nfmtFourierMatrix sig erratumCosX N)ᵀ *ᵥ g) l = 1 := fun l ↦ by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply, hmat l]; simp [g]
  have hk_wt : (∏ j, nfmtCoordWeight (sig j) (N j) (toExpIndex (sig j) (k₀.1 j))) = 1 := by
    simp [k₀]
  refine ⟨?_, htrue, by norm_num⟩
  rw [hfilt, Finset.sum_pair hne]; simp only [hk_wt, hmatT, mul_one]; norm_num

end MatrixFactorization

/-! ### 4. Grouped Mixed Transformations -/

section GroupedTransformations

section IndexRestriction

variable {ι : Type*} (sig : ι → BasisKind) (u : Finset ι)

/-- Restriction of `sig : ι → BasisKind` to a coordinate subset `u : Finset ι`. -/
@[reducible, expose] def restrictSignature : u → BasisKind := fun j ↦ sig j.1
/-- Defining equation for `Papers.«arxiv-2306.09174».restrictSignature`. -/
theorem restrictSignature_def : restrictSignature sig u = fun j ↦ sig j.1 := by
  unfold restrictSignature; rfl
/-- Coordinatewise evaluation of `Papers.«arxiv-2306.09174».restrictSignature`. -/
theorem restrictSignature_apply (j : u) : restrictSignature sig u j = sig j.1 := by
  unfold restrictSignature; rfl

/-- Projection of `x : MixedDomain sig` onto `u : Finset ι`. -/
def restrictDomain (x : MixedDomain sig) : MixedDomain (restrictSignature sig u) := fun j ↦ x j.1
/-- Defining equation for `Papers.«arxiv-2306.09174».restrictDomain`. -/
theorem restrictDomain_def (x : MixedDomain sig) :
    restrictDomain sig u x = fun (j : u) ↦ x j.1 := by unfold restrictDomain; rfl
/-- Coordinatewise evaluation of `Papers.«arxiv-2306.09174».restrictDomain`. -/
@[simp, grind =] theorem restrictDomain_apply (x : MixedDomain sig) (j : u) :
    restrictDomain sig u x j = x j.1 := by unfold restrictDomain; rfl

/-- Zero-extension of `l : MixedIndex (restrictSignature sig u)` to `MixedIndex sig`. -/
noncomputable def extendIndex (l : MixedIndex (restrictSignature sig u)) : MixedIndex sig :=
  let _ := Classical.decEq ι; fun j ↦ if hj : j ∈ u then l ⟨j, hj⟩ else 0
/-- Defining equation for `Papers.«arxiv-2306.09174».extendIndex`. -/
theorem extendIndex_def [DecidableEq ι] (l : MixedIndex (restrictSignature sig u)) :
    extendIndex sig u l = fun j ↦ if hj : j ∈ u then l ⟨j, hj⟩ else 0 := by
  unfold extendIndex; have hdec : Classical.decEq ι = ‹DecidableEq ι› := Subsingleton.elim _ _
  dsimp only; rw [hdec]
/-- Coordinate evaluation of `extendIndex` inside `u`. -/
@[simp, grind =] theorem extendIndex_apply_of_mem {u : Finset ι}
    (l : MixedIndex (restrictSignature sig u)) {j : ι} (hj : j ∈ u) :
    extendIndex sig u l j = l ⟨j, hj⟩ := by classical rw [extendIndex_def]; simp [hj]
/-- Coordinate evaluation of `extendIndex` outside `u`. -/
@[simp, grind =] theorem extendIndex_apply_of_notMem {u : Finset ι}
    (l : MixedIndex (restrictSignature sig u)) {j : ι} (hj : j ∉ u) :
    extendIndex sig u l j = 0 := by classical rw [extendIndex_def]; simp [hj]
/-- `extendIndex sig u` is injective. -/
theorem extendIndex_injective : Function.Injective (extendIndex sig u) := by
  intro l₁ l₂ h; ext j; have hj := congrFun h j.1
  rwa [extendIndex_apply_of_mem sig l₁ j.2, extendIndex_apply_of_mem sig l₂ j.2] at hj

/-- Restriction of a full mixed multi-index `k : MixedIndex sig` to coordinates in `u`. -/
def restrictIndex (k : MixedIndex sig) : MixedIndex (restrictSignature sig u) := fun j ↦ k j.1
/-- Defining equation for `Papers.«arxiv-2306.09174».restrictIndex`. -/
theorem restrictIndex_def (k : MixedIndex sig) :
    restrictIndex sig u k = fun (j : u) ↦ k j.1 := by unfold restrictIndex; rfl
/-- Coordinate evaluation of `Papers.«arxiv-2306.09174».restrictIndex`. -/
@[simp, grind =] theorem restrictIndex_apply (k : MixedIndex sig) (j : u) :
    restrictIndex sig u k j = k j.1 := by unfold restrictIndex; rfl
/-- `restrictIndex sig u` is a left inverse to `extendIndex sig u`. -/
@[simp] theorem restrictIndex_extendIndex (l : MixedIndex (restrictSignature sig u)) :
    restrictIndex sig u (extendIndex sig u l) = l := by ext j; simp [j.2]

end IndexRestriction

private lemma mem_coordThinned_of_ne_zero {k : BasisKind} {N : ℕ} (hN : N ≠ 0) {n : k.Index}
    (hn : n ∈ coordThinned k N) : n ≠ 0 ∧ n ∈ coordHypercube k N := by
  rw [mem_coordThinned_iff] at hn
  rcases hn with ⟨h0, _⟩ | ⟨_, hne, hmem⟩
  · exact absurd h0 hN
  · exact ⟨hne, hmem⟩

section GroupedEval

variable {ι : Type*} [Fintype ι] (sig : ι → BasisKind)

/-- Evaluating a mixed mode at an extended index reduces to `restrictDomain sig u x`. -/
theorem mixedModeFun_extendIndex (u : Finset ι) (l : MixedIndex (restrictSignature sig u))
    (x : MixedDomain sig) :
    mixedModeFun sig (extendIndex sig u l) x =
      mixedModeFun (restrictSignature sig u) l (restrictDomain sig u x) := by
  rw [mixedModeFun_apply, mixedModeFun_apply]
  have hsub : ∏ j : ι, (sig j).modeFun (extendIndex sig u l j) (x j) =
      ∏ j ∈ u, (sig j).modeFun (extendIndex sig u l j) (x j) := by
    refine (Finset.prod_subset (Finset.subset_univ u) fun j _ hj ↦ ?_).symm
    rw [extendIndex_apply_of_notMem sig l hj, BasisKind.modeFun_zero]; rfl
  rw [hsub, ← Finset.prod_coe_sort u fun j ↦ (sig j).modeFun (extendIndex sig u l j) (x j)]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [extendIndex_apply_of_mem sig l j.2, restrictDomain_apply]

/-- Characterization of when `extendIndex sig u l` lies in `thinnedFreqSet sig Nu`. -/
theorem extendIndex_mem_thinnedFreqSet_iff {u : Finset ι} {Nu : ι → ℕ}
    (hNu : ∀ j, j ∈ u ↔ Nu j ≠ 0) (l : MixedIndex (restrictSignature sig u)) :
    extendIndex sig u l ∈ thinnedFreqSet sig Nu ↔
      l ∈ hypercubeFreqSet (restrictSignature sig u) (fun i ↦ Nu i.1) ∧
        Function.coeffSupp l = Finset.univ := by
  rw [mem_thinnedFreqSet_iff, mem_hypercubeFreqSet_iff, Function.coeffSupp_eq_univ_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨hmem, hnz⟩ j ↦ ?_⟩
  · simpa [extendIndex_apply_of_mem sig l i.2] using
      (mem_coordThinned_of_ne_zero ((hNu i.1).mp i.2) (h i.1)).2
  · simpa [extendIndex_apply_of_mem sig l i.2] using
      (mem_coordThinned_of_ne_zero ((hNu i.1).mp i.2) (h i.1)).1
  · rw [mem_coordThinned_iff]; by_cases hj : j ∈ u
    · right; exact ⟨(hNu j).mp hj, by simpa [extendIndex_apply_of_mem sig l hj] using hnz ⟨j, hj⟩,
        by simpa [extendIndex_apply_of_mem sig l hj] using hmem ⟨j, hj⟩⟩
    · left; exact ⟨by by_contra hne; exact hj ((hNu j).mpr hne),
        extendIndex_apply_of_notMem sig l hj⟩

private lemma restrictIndex_mem_of_mem_thinnedFreqSet {u : Finset ι} {Nu : ι → ℕ}
    (hNu : ∀ j, j ∈ u ↔ Nu j ≠ 0) {k : MixedIndex sig} (hk : k ∈ thinnedFreqSet sig Nu) :
    restrictIndex sig u k ∈ hypercubeFreqSet (restrictSignature sig u) (fun i ↦ Nu i.1) ∧
      (∀ i : u, restrictIndex sig u k i ≠ 0) ∧
      extendIndex sig u (restrictIndex sig u k) = k := by
  rw [mem_thinnedFreqSet_iff] at hk
  refine ⟨(mem_hypercubeFreqSet_iff _ _ _).mpr fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · simpa [restrictIndex_apply] using (mem_coordThinned_of_ne_zero ((hNu i.1).mp i.2) (hk i.1)).2
  · simpa [restrictIndex_apply] using (mem_coordThinned_of_ne_zero ((hNu i.1).mp i.2) (hk i.1)).1
  · ext j; by_cases hj : j ∈ u
    · simp [extendIndex_apply_of_mem sig _ hj, restrictIndex_apply]
    · have hi := hk j; rw [mem_coordThinned_iff] at hi
      rcases hi with ⟨_, hk0⟩ | ⟨hne, _, _⟩
      · rw [extendIndex_apply_of_notMem sig _ hj, hk0]
      · exact absurd ((hNu j).mpr hne) hj

/-- Block canonical projection matrix `\tilde{\mathbf{\Pi}}_u` embedding full-support
`u`-restricted hypercube entries into `groupedFreqSet sig U N`. -/
noncomputable def groupedBlockCanonMatrix (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ)
    (u : Finset ι) : Matrix (groupedFreqSet sig U N)
    (hypercubeFreqSet (restrictSignature sig u) (fun i ↦ N u i.1)) ℂ :=
  Matrix.of fun k l ↦ if k.1 = extendIndex sig u l.1 ∧ ∀ i : u, l.1 i ≠ 0 then 1 else 0

/-- Defining equation for `Papers.«arxiv-2306.09174».groupedBlockCanonMatrix`. -/
theorem groupedBlockCanonMatrix_def (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ)
    (u : Finset ι) : groupedBlockCanonMatrix sig U N u = Matrix.of fun k l ↦
      if k.1 = extendIndex sig u l.1 ∧ ∀ i : u, l.1 i ≠ 0 then 1 else 0 := by
  unfold groupedBlockCanonMatrix; rfl

/-- Entrywise evaluation of `Papers.«arxiv-2306.09174».groupedBlockCanonMatrix`. -/
@[simp, grind =] theorem groupedBlockCanonMatrix_apply (U : Finset (Finset ι))
    (N : Finset ι → ι → ℕ) (u : Finset ι) (k : groupedFreqSet sig U N)
    (l : hypercubeFreqSet (restrictSignature sig u) (fun i ↦ N u i.1)) :
    groupedBlockCanonMatrix sig U N u k l =
      if k.1 = extendIndex sig u l.1 ∧ ∀ i : u, l.1 i ≠ 0 then 1 else 0 := by
  rw [groupedBlockCanonMatrix_def]; rfl

/-- Action of `(groupedBlockCanonMatrix sig U N u)ᵀ` on a coefficient vector `c` over
`groupedFreqSet sig U N`. -/
theorem groupedBlockCanonMatrix_transpose_mulVec [DecidableEq ι] (U : Finset (Finset ι))
    (N : Finset ι → ι → ℕ) (hN : ∀ u ∈ U, ∀ j, j ∈ u ↔ N u j ≠ 0) {u : Finset ι} (hu : u ∈ U)
    (c : groupedFreqSet sig U N → ℂ)
    (l : hypercubeFreqSet (restrictSignature sig u) (fun i ↦ N u i.1)) :
    ((groupedBlockCanonMatrix sig U N u)ᵀ *ᵥ c) l =
      if hl : Function.coeffSupp l.1 = Finset.univ then
        c ⟨extendIndex sig u l.1, (mem_groupedFreqSet_iff sig U N _).2
          ⟨u, hu, (extendIndex_mem_thinnedFreqSet_iff sig (hN u hu) l.1).2 ⟨l.2, hl⟩⟩⟩
      else 0 := by
  rw [Matrix.mulVec]; simp only [dotProduct, Matrix.transpose_apply, groupedBlockCanonMatrix_apply]
  by_cases hl : Function.coeffSupp l.1 = Finset.univ
  · have hnz : ∀ i : u, l.1 i ≠ 0 := (Function.coeffSupp_eq_univ_iff l.1).mp hl
    let k₀ : groupedFreqSet sig U N := ⟨extendIndex sig u l.1, (mem_groupedFreqSet_iff sig U N _).2
      ⟨u, hu, (extendIndex_mem_thinnedFreqSet_iff sig (hN u hu) l.1).2 ⟨l.2, hl⟩⟩⟩
    rw [dite_eq_left hl, Finset.sum_eq_single k₀ (fun k _ hk ↦ by
      rw [ite_eq_right fun h ↦ hk (Subtype.ext h.1), zero_mul])
      (fun hk ↦ absurd (Finset.mem_univ k₀) hk)]; simp [k₀, hnz]
  · have hnot : ¬ ∀ i : u, l.1 i ≠ 0 := fun h ↦ hl ((Function.coeffSupp_eq_univ_iff l.1).mpr h)
    rw [dite_eq_right hl]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [ite_eq_right fun h ↦ hnot h.2, zero_mul]

/-- Block-sum matrix decomposition of `mixedEvalMatrix sig X (groupedFreqSet sig U N)`. -/
theorem mixedEvalMatrix_groupedFreqSet_eq_sum_blocks {ιX : Type*} (X : ιX → MixedDomain sig)
    (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ)
    (hN : ∀ u ∈ U, ∀ j, j ∈ u ↔ N u j ≠ 0) :
    mixedEvalMatrix sig X (groupedFreqSet sig U N) =
      ∑ u ∈ U, mixedEvalMatrix (restrictSignature sig u) (restrictDomain sig u ∘ X)
        (hypercubeFreqSet (restrictSignature sig u) (fun i ↦ N u i.1)) *
        (groupedBlockCanonMatrix sig U N u)ᵀ := by
  classical
  ext j k; rw [mixedEvalMatrix_apply, Matrix.sum_apply]
  have hk_mem := k.2; rw [mem_groupedFreqSet_iff] at hk_mem; obtain ⟨u₀, hu₀, hku₀⟩ := hk_mem
  obtain ⟨hl₀_mem, hl₀_nz, hl₀_ext⟩ :=
    restrictIndex_mem_of_mem_thinnedFreqSet sig (hN u₀ hu₀) hku₀
  let l₀ : hypercubeFreqSet (restrictSignature sig u₀) (fun i ↦ N u₀ i.1) :=
    ⟨restrictIndex sig u₀ k.1, hl₀_mem⟩
  have hterm : ∀ u ∈ U, (mixedEvalMatrix (restrictSignature sig u) (restrictDomain sig u ∘ X)
        (hypercubeFreqSet (restrictSignature sig u) (fun i ↦ N u i.1)) *
        (groupedBlockCanonMatrix sig U N u)ᵀ) j k =
      if u = u₀ then mixedModeFun sig k.1 (X j) else 0 := by
    intro u hu; rw [Matrix.mul_apply]; by_cases hu_eq : u = u₀
    · subst hu_eq; rw [ite_eq_left rfl, Finset.sum_eq_single l₀ (fun l _ hl ↦ by
        simp only [Matrix.transpose_apply, groupedBlockCanonMatrix_apply]; split_ifs with h
        · exfalso; apply hl; ext i; have hi := congrFun h.1 i.1
          rw [extendIndex_apply_of_mem sig l.1 i.2] at hi; exact hi.symm
        · simp) (fun hl ↦ absurd (Finset.mem_univ l₀) hl)]
      simp only [mixedEvalMatrix_apply, Matrix.transpose_apply, groupedBlockCanonMatrix_apply,
        Function.comp_apply, l₀]
      rw [ite_eq_left ⟨hl₀_ext.symm, hl₀_nz⟩, mul_one,
        ← mixedModeFun_extendIndex sig u (restrictIndex sig u k.1) (X j), hl₀_ext]
    · rw [ite_eq_right hu_eq]; refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp only [Matrix.transpose_apply, groupedBlockCanonMatrix_apply]; split_ifs with h
      · exfalso; have hl_ext := (extendIndex_mem_thinnedFreqSet_iff sig (hN u hu) l.1).2
          ⟨l.2, (Function.coeffSupp_eq_univ_iff l.1).mpr h.2⟩
        rw [← h.1] at hl_ext; exact Finset.disjoint_left.mp
          (disjoint_thinnedFreqSet_of_ne sig hu_eq (hN u hu) (hN u₀ hu₀)) hl_ext hku₀
      · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hu₀]

/-- Grouped mixed evaluation decomposes as a sum over `u ∈ U` of lower-dimensional hypercube
evaluations on `restrictDomain sig u ∘ X`. -/
theorem groupedBlockEval [DecidableEq ι] {ιX : Type*} (X : ιX → MixedDomain sig)
    (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ)
    (hN : ∀ u ∈ U, ∀ j, j ∈ u ↔ N u j ≠ 0) (c : groupedFreqSet sig U N → ℂ) (j : ιX) :
    (mixedEvalMatrix sig X (groupedFreqSet sig U N) *ᵥ c) j = ∑ u ∈ U.attach,
      (mixedEvalMatrix (restrictSignature sig u.1) (restrictDomain sig u.1 ∘ X)
          (hypercubeFreqSet (restrictSignature sig u.1) (fun i ↦ N u.1 i.1)) *ᵥ fun l ↦
        if hl : Function.coeffSupp l.1 = Finset.univ then
          c ⟨extendIndex sig u.1 l.1, (mem_groupedFreqSet_iff sig U N _).2 ⟨u.1, u.2,
            (extendIndex_mem_thinnedFreqSet_iff sig (hN u.1 u.2) l.1).2 ⟨l.2, hl⟩⟩⟩
        else 0) j := by
  rw [mixedEvalMatrix_groupedFreqSet_eq_sum_blocks sig X U N hN, Matrix.sum_mulVec]
  simp only [Finset.sum_apply, ← Matrix.mulVec_mulVec]
  rw [← Finset.sum_attach U fun u ↦ (mixedEvalMatrix (restrictSignature sig u)
    (restrictDomain sig u ∘ X) (hypercubeFreqSet (restrictSignature sig u) (fun i ↦ N u i.1)) *ᵥ
    ((groupedBlockCanonMatrix sig U N u)ᵀ *ᵥ c)) j]
  exact Finset.sum_congr rfl fun u _ ↦ by
    congr 2; ext l; exact groupedBlockCanonMatrix_transpose_mulVec sig U N hN u.2 c l

/-- Matrix-vector block-sum factorization of `mixedEvalMatrix sig X (groupedFreqSet sig U N)`. -/
theorem mixedEvalMatrix_groupedFreqSet_mulVec_eq_sum_blocks {ιX : Type*}
    (X : ιX → MixedDomain sig) (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ)
    (hN : ∀ u ∈ U, ∀ j, j ∈ u ↔ N u j ≠ 0) (c : groupedFreqSet sig U N → ℂ) :
    mixedEvalMatrix sig X (groupedFreqSet sig U N) *ᵥ c = ∑ u ∈ U,
      mixedEvalMatrix (restrictSignature sig u) (restrictDomain sig u ∘ X)
        (hypercubeFreqSet (restrictSignature sig u) (fun i ↦ N u i.1)) *ᵥ
        ((groupedBlockCanonMatrix sig U N u)ᵀ *ᵥ c) := by
  rw [mixedEvalMatrix_groupedFreqSet_eq_sum_blocks sig X U N hN, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun u _ ↦ (Matrix.mulVec_mulVec _ _ _).symm

/-- Transpose grouped mixed transform decomposing
`(mixedEvalMatrix sig X (groupedFreqSet sig U N))ᵀ *ᵥ g` across blocks `u ∈ U`. -/
theorem mixedEvalMatrix_groupedFreqSet_transpose_mulVec {ιX : Type*} [Fintype ιX]
    (X : ιX → MixedDomain sig) (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ)
    (hN : ∀ u ∈ U, ∀ j, j ∈ u ↔ N u j ≠ 0) (g : ιX → ℂ) :
    (mixedEvalMatrix sig X (groupedFreqSet sig U N))ᵀ *ᵥ g = ∑ u ∈ U,
      groupedBlockCanonMatrix sig U N u *ᵥ ((mixedEvalMatrix (restrictSignature sig u)
        (restrictDomain sig u ∘ X) (hypercubeFreqSet (restrictSignature sig u)
          (fun i ↦ N u i.1)))ᵀ *ᵥ g) := by
  rw [mixedEvalMatrix_groupedFreqSet_eq_sum_blocks sig X U N hN, Matrix.transpose_sum,
    Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec]

/-- Adjoint grouped mixed transform decomposing
`(mixedEvalMatrix sig X (groupedFreqSet sig U N))ᴴ *ᵥ g` across blocks `u ∈ U`. -/
theorem mixedEvalMatrix_groupedFreqSet_conjTranspose_mulVec {ιX : Type*} [Fintype ιX]
    (X : ιX → MixedDomain sig) (U : Finset (Finset ι)) (N : Finset ι → ι → ℕ)
    (hN : ∀ u ∈ U, ∀ j, j ∈ u ↔ N u j ≠ 0) (g : ιX → ℂ) :
    (mixedEvalMatrix sig X (groupedFreqSet sig U N))ᴴ *ᵥ g = ∑ u ∈ U,
      groupedBlockCanonMatrix sig U N u *ᵥ ((mixedEvalMatrix (restrictSignature sig u)
        (restrictDomain sig u ∘ X) (hypercubeFreqSet (restrictSignature sig u)
          (fun i ↦ N u i.1)))ᴴ *ᵥ g) := by
  rw [mixedEvalMatrix_groupedFreqSet_eq_sum_blocks sig X U N hN, Matrix.conjTranspose_sum,
    Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hconj : ((groupedBlockCanonMatrix sig U N u)ᵀ)ᴴ = groupedBlockCanonMatrix sig U N u := by
    ext k l; rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, groupedBlockCanonMatrix_apply]
    split_ifs <;> simp
  rw [Matrix.conjTranspose_mul, hconj, Matrix.mulVec_mulVec]

end GroupedEval

end GroupedTransformations

end Papers.arxiv_2306_09174
