module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin-Martin Aigner, Andreas Bärmann,
   Kristin Braun, Frauke Liers, Sebastian Pokutta, Oskar Schneider, Kartikey Sharma, Sebastian
   Tschuppik, "Data-driven Distributionally Robust Optimization over Time", arXiv:2304.05377v1,
   https://arxiv.org/abs/2304.05377. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05377.AmbiguitySets
public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Topology.Sion

/-!
# Dual Reformulations and DRO-over-Time Iterative Framework

This module formalizes Section 2.3 ("Solving DRO via Reformulation"), Section 2.4 ("DRO over
Time", `Alg:DRO_over_time_draft`), and the positive-definite spectral lower bound for kernel balls
from Aigner et al. (*Data-driven Distributionally Robust Optimization over Time*,
`arXiv:2304.05377v1`):

1. **Positive-definite spectral lower bound and kernel ball compactness**:
   reuses `Matrix.IsHermitian.minEigenvalue` (`PaperLib.Analysis.Matrix.HermitianInverse`) to
   establish Rayleigh-type lower bounds `minEigenvalue_mul_l2Norm_sq_le_kernelNormSq` and
   `sqrt_minEigenvalue_mul_l2Norm_le_kernelNorm`, exact calibration `minEigenvalue_smul_one` on
   scalar multiples of the identity, and `isCompact_kernelBall`.
2. **Confidence-interval LP dual reformulation**:
   `boxDualInnerFeasible`, `boxDualInnerObj`, `boxDualInnerVal`, `boxDualOptVal`, weak duality
   (`boxDual_weak_duality`), and strong duality (`droInnerVal_boxAmbiguitySet_eq_dual`,
   `droOptVal_boxAmbiguitySet_eq_dual`, `droOptVal_ciAmbiguitySet_eq_dual`) via
   `Optimization.simplexLPOptVal_eq_simplexLPDualOptVal`.
3. **Kernel and $\ell_2$-norm dual reformulation**:
   `kernelDualInnerObj`, `kernelDualFeasible`, `kernelDualInnerVal`, `kernelDualOptVal`, the
   $\ell_2$ specializations `l2DualInnerObj`, `l2DualInnerVal`, `l2DualOptVal`, weak duality
   (`kernelDual_weak_duality`), and strong duality (`droInnerVal_kernelAmbiguitySet_eq_dual`,
   `droOptVal_kernelAmbiguitySet_eq_dual`, `droInnerVal_l2AmbiguitySet_eq_dual`,
   `droOptVal_l2AmbiguitySet_eq_dual`) via Sion's minimax theorem (`Sion.minimax'`).
4. **DRO over Time and concrete `Fin 2` witnesses**:
   `IsDroOverTimeSeq`, reformulation equivalences, joint-minimizer certificates, and explicit
   non-vacuity checks on `Fin 2` including a non-identity positive-definite kernel matrix.

## Main declarations

- `Papers.«arxiv-2304.05377».minEigenvalue_mul_l2Norm_sq_le_kernelNormSq`,
  `Papers.«arxiv-2304.05377».sqrt_minEigenvalue_mul_l2Norm_le_kernelNorm`,
  `Papers.«arxiv-2304.05377».minEigenvalue_smul_one`,
  `Papers.«arxiv-2304.05377».isCompact_kernelBall`
- `Papers.«arxiv-2304.05377».boxDualInnerFeasible`, `Papers.«arxiv-2304.05377».boxDualInnerObj`,
  `Papers.«arxiv-2304.05377».boxDualInnerVal`, `Papers.«arxiv-2304.05377».boxDualOptVal`,
  `Papers.«arxiv-2304.05377».boxDual_weak_duality`,
  `Papers.«arxiv-2304.05377».droInnerVal_boxAmbiguitySet_eq_dual`,
  `Papers.«arxiv-2304.05377».droOptVal_boxAmbiguitySet_eq_dual`,
  `Papers.«arxiv-2304.05377».droOptVal_ciAmbiguitySet_eq_dual`
- `Papers.«arxiv-2304.05377».kernelDualInnerObj`, `Papers.«arxiv-2304.05377».kernelDualFeasible`,
  `Papers.«arxiv-2304.05377».kernelDualInnerVal`, `Papers.«arxiv-2304.05377».kernelDualOptVal`,
  `Papers.«arxiv-2304.05377».l2DualInnerObj`, `Papers.«arxiv-2304.05377».l2DualInnerVal`,
  `Papers.«arxiv-2304.05377».l2DualOptVal`, `Papers.«arxiv-2304.05377».kernelDual_weak_duality`,
  `Papers.«arxiv-2304.05377».droInnerVal_kernelAmbiguitySet_eq_dual`,
  `Papers.«arxiv-2304.05377».droOptVal_kernelAmbiguitySet_eq_dual`,
  `Papers.«arxiv-2304.05377».droInnerVal_l2AmbiguitySet_eq_dual`,
  `Papers.«arxiv-2304.05377».droOptVal_l2AmbiguitySet_eq_dual`
- `Papers.«arxiv-2304.05377».IsDroOverTimeSeq`

## Source correspondence

- `data_driven_dro_v2.tex`, Section 2.3 (`\eqref{Eq:DRO_ref}`): `boxDualInnerFeasible`,
  `boxDualInnerObj`, `boxDualInnerVal`, `boxDualOptVal`, `droOptVal_boxAmbiguitySet_eq_dual`,
  `droOptVal_ciAmbiguitySet_eq_dual`.
- `data_driven_dro_v2.tex`, Section 2.3 (`\eqref{eq:DRON_l2}`): `kernelDualInnerObj`,
  `kernelDualFeasible`, `kernelDualInnerVal`, `kernelDualOptVal`, `l2DualInnerObj`,
  `l2DualInnerVal`, `l2DualOptVal`, `droOptVal_kernelAmbiguitySet_eq_dual`,
  `droOptVal_l2AmbiguitySet_eq_dual`.
- `data_driven_dro_v2.tex`, Section 2.4 (`Alg:DRO_over_time_draft`): `IsDroOverTimeSeq`.
- `extension.tex`, Proof of `lemma:kernel_shrinking_difference`:
  `Matrix.IsHermitian.minEigenvalue`, `sqrt_minEigenvalue_mul_l2Norm_le_kernelNorm`.
-/

public section

noncomputable section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2304_05377

/-! ### 1. Positive-Definite Spectral Lower Bound and Kernel Ball Compactness -/

section SpectralLowerBound

/-- Quadratic form spectral lower bound:
`hM.isHermitian.minEigenvalue * l2Norm q ^ 2 ≤ kernelNormSq M q`. -/
theorem minEigenvalue_mul_l2Norm_sq_le_kernelNormSq {S : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] {M : Matrix S S ℝ} (hM : M.PosDef) (q : S → ℝ) :
    hM.isHermitian.minEigenvalue * l2Norm q ^ 2 ≤ kernelNormSq M q := by
  have hdot : q ⬝ᵥ q = l2Norm q ^ 2 := by
    rw [l2Norm_sq, dotProduct]
    exact Finset.sum_congr rfl fun s _ ↦ (sq (q s)).symm
  rw [← hdot, kernelNormSq_def]
  exact hM.isHermitian.minEigenvalue_mul_dotProduct_le q

/-- Norm spectral lower bound:
`√(hM.isHermitian.minEigenvalue) * l2Norm q ≤ kernelNorm M q`. -/
theorem sqrt_minEigenvalue_mul_l2Norm_le_kernelNorm {S : Type*} [Fintype S] [Nonempty S]
    [DecidableEq S] {M : Matrix S S ℝ} (hM : M.PosDef) (q : S → ℝ) :
    Real.sqrt hM.isHermitian.minEigenvalue * l2Norm q ≤ kernelNorm M q := by
  rw [kernelNorm_def]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt hM.minEigenvalue_pos.le]
  exact minEigenvalue_mul_l2Norm_sq_le_kernelNormSq hM q

/-- Exact calibration: the minimum eigenvalue of `c • 1` for `0 < c` equals `c`. -/
theorem minEigenvalue_smul_one {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {c : ℝ} (hc : 0 < c) :
    ((Matrix.PosDef.one (n := S) (R := ℝ)).smul hc).isHermitian.minEigenvalue = c := by
  let M : Matrix S S ℝ := c • (1 : Matrix S S ℝ)
  have hM : M.PosDef := (Matrix.PosDef.one (n := S) (R := ℝ)).smul hc
  have heig : ∀ i : S, hM.isHermitian.eigenvalues i = c := fun i ↦ by
    rw [hM.isHermitian.eigenvalues_eq i]
    let v : EuclideanSpace ℝ S := hM.isHermitian.eigenvectorBasis i
    have hmul : M *ᵥ (v : S → ℝ) = c • (v : S → ℝ) := by
      simp [M, smul_mulVec, one_mulVec]
    have hnorm : (v : S → ℝ) ⬝ᵥ star (v : S → ℝ) = 1 := by
      rw [← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
        hM.isHermitian.eigenvectorBasis.orthonormal.1 i]
      norm_num
    change RCLike.re (star (v : S → ℝ) ⬝ᵥ (M *ᵥ (v : S → ℝ))) = c
    rw [hmul, dotProduct_smul, star_trivial, dotProduct_comm,
      show (v : S → ℝ) ⬝ᵥ (v : S → ℝ) = 1 by simpa [star_trivial] using hnorm]
    simp
  have hleast := hM.isHermitian.isLeast_range_eigenvalues_minEigenvalue
  obtain ⟨i₀, hi₀⟩ := hleast.1
  have hle : hM.isHermitian.minEigenvalue ≤ c := by
    obtain ⟨s₀⟩ := ‹Nonempty S›
    exact (hM.isHermitian.minEigenvalue_le_eigenvalues s₀).trans_eq (heig s₀)
  exact le_antisymm hle (hi₀ ▸ (heig i₀).ge)

/-- Every coordinate of `q : S → ℝ` is bounded in absolute value by `l2Norm q`. -/
theorem abs_apply_le_l2Norm {S : Type*} [Fintype S] (q : S → ℝ) (s : S) :
    |q s| ≤ l2Norm q := by
  rw [l2Norm_def]
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (fun t _ ↦ sq_nonneg (q t)) (Finset.mem_univ s)

/-- Upper bound on `l2Norm q` in terms of `kernelNorm M q` for a positive definite matrix `M`. -/
theorem l2Norm_le_kernelNorm_div_sqrt {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : M.PosDef) (q : S → ℝ) :
    l2Norm q ≤ kernelNorm M q / Real.sqrt hM.isHermitian.minEigenvalue := by
  have hsqrt : 0 < Real.sqrt hM.isHermitian.minEigenvalue := Real.sqrt_pos.mpr hM.minEigenvalue_pos
  rw [le_div_iff₀ hsqrt, mul_comm]
  exact sqrt_minEigenvalue_mul_l2Norm_le_kernelNorm hM q

/-- A closed kernel-norm ball `{p | kernelNorm M (p - pHat) ≤ ε}` is closed. -/
theorem isClosed_kernelBall {S : Type*} [Fintype S] (M : Matrix S S ℝ) (pHat : S → ℝ) (ε : ℝ) :
    IsClosed {p : S → ℝ | kernelNorm M (p - pHat) ≤ ε} :=
  isClosed_le ((continuous_kernelNorm M).comp (continuous_id.sub continuous_const)) continuous_const

/-- A closed kernel-norm ball `{p | kernelNorm M (p - pHat) ≤ ε}` is convex whenever
`M.PosSemidef`. -/
theorem convex_kernelBall {S : Type*} [Fintype S] {M : Matrix S S ℝ} (hM : M.PosSemidef)
    (pHat : S → ℝ) (ε : ℝ) :
    Convex ℝ {p : S → ℝ | kernelNorm M (p - pHat) ≤ ε} := by
  intro p hp q hq a b ha hb hab
  have hvec : (a • p + b • q) - pHat = a • (p - pHat) + b • (q - pHat) := by
    ext s
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : a * pHat s + b * pHat s = pHat s := by rw [← add_mul, hab, one_mul]
    linarith
  change kernelNorm M ((a • p + b • q) - pHat) ≤ ε
  rw [hvec]
  calc kernelNorm M (a • (p - pHat) + b • (q - pHat))
      ≤ kernelNorm M (a • (p - pHat)) + kernelNorm M (b • (q - pHat)) :=
        kernelNorm_add_le hM _ _
    _ = |a| * kernelNorm M (p - pHat) + |b| * kernelNorm M (q - pHat) := by
        rw [kernelNorm_smul M, kernelNorm_smul M]
    _ = a * kernelNorm M (p - pHat) + b * kernelNorm M (q - pHat) := by
        rw [abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * ε + b * ε := add_le_add (mul_le_mul_of_nonneg_left hp ha)
        (mul_le_mul_of_nonneg_left hq hb)
    _ = ε := by rw [← add_mul, hab, one_mul]

/-- A kernel-norm ball `{p : S → ℝ | kernelNorm M (p - pHat) ≤ ε}` is compact whenever `M.PosDef`.
-/
theorem isCompact_kernelBall {S : Type*} [Fintype S] {M : Matrix S S ℝ} (hM : M.PosDef)
    (pHat : S → ℝ) (ε : ℝ) :
    IsCompact {p : S → ℝ | kernelNorm M (p - pHat) ≤ ε} := by
  by_cases hS : Nonempty S
  · classical
    let R : ℝ := max 0 ε / Real.sqrt hM.isHermitian.minEigenvalue
    have hsqrt : 0 < Real.sqrt hM.isHermitian.minEigenvalue :=
      Real.sqrt_pos.mpr hM.minEigenvalue_pos
    have hsub : {p : S → ℝ | kernelNorm M (p - pHat) ≤ ε} ⊆
        Set.Icc (fun s ↦ pHat s - R) (fun s ↦ pHat s + R) := by
      intro p hp
      have hp' : kernelNorm M (p - pHat) ≤ max 0 ε := le_trans hp (le_max_right 0 ε)
      have hcoord : ∀ s, |p s - pHat s| ≤ R := fun s ↦ by
        calc |p s - pHat s| ≤ l2Norm (p - pHat) := abs_apply_le_l2Norm (p - pHat) s
          _ ≤ kernelNorm M (p - pHat) / Real.sqrt hM.isHermitian.minEigenvalue :=
              l2Norm_le_kernelNorm_div_sqrt hM (p - pHat)
          _ ≤ max 0 ε / Real.sqrt hM.isHermitian.minEigenvalue :=
              div_le_div_of_nonneg_right hp' hsqrt.le
      refine ⟨fun s ↦ ?_, fun s ↦ ?_⟩
      · linarith [(abs_le.mp (hcoord s)).1]
      · linarith [(abs_le.mp (hcoord s)).2]
    exact IsCompact.of_isClosed_subset isCompact_Icc (isClosed_kernelBall M pHat ε) hsub
  · have : Subsingleton (S → ℝ) := ⟨fun a b ↦ funext fun s ↦ (hS ⟨s⟩).elim⟩
    exact (Set.subsingleton_of_subsingleton).isCompact

end SpectralLowerBound

/-! ### 2. Confidence-Interval LP Dual Reformulation -/

section BoxDualReformulation

/-- Dual feasible set for the confidence-interval inner worst-case LP: triples `(z, α, β)` with
`α ≥ 0`, `β ≥ 0`, and `f x k ≤ z - α k + β k` for all scenarios `k : S`. -/
def boxDualInnerFeasible {χ S : Type*} (f : χ → S → ℝ) (x : χ) :
    Set (ℝ × (S → ℝ) × (S → ℝ)) :=
  {w | (∀ k, 0 ≤ w.2.1 k) ∧ (∀ k, 0 ≤ w.2.2 k) ∧ ∀ k, f x k ≤ w.1 - w.2.1 k + w.2.2 k}

/-- Definitional equation for `boxDualInnerFeasible`. -/
theorem boxDualInnerFeasible_def {χ S : Type*} (f : χ → S → ℝ) (x : χ) :
    boxDualInnerFeasible f x =
      {w | (∀ k, 0 ≤ w.2.1 k) ∧ (∀ k, 0 ≤ w.2.2 k) ∧ ∀ k, f x k ≤ w.1 - w.2.1 k + w.2.2 k} := by rfl

@[simp, grind =]
theorem mem_boxDualInnerFeasible_iff {χ S : Type*} {f : χ → S → ℝ} {x : χ}
    {w : ℝ × (S → ℝ) × (S → ℝ)} :
    w ∈ boxDualInnerFeasible f x ↔
      (∀ k, 0 ≤ w.2.1 k) ∧ (∀ k, 0 ≤ w.2.2 k) ∧ ∀ k, f x k ≤ w.1 - w.2.1 k + w.2.2 k := by rfl

/-- Dual objective `z - ∑ k, l k * α k + ∑ k, u k * β k` for the confidence-interval DRO
reformulation. -/
def boxDualInnerObj {S : Type*} [Fintype S] (l u : S → ℝ)
    (w : ℝ × (S → ℝ) × (S → ℝ)) : ℝ :=
  w.1 - ∑ k, l k * w.2.1 k + ∑ k, u k * w.2.2 k

/-- Definitional equation for `boxDualInnerObj`. -/
theorem boxDualInnerObj_def {S : Type*} [Fintype S] (l u : S → ℝ)
    (w : ℝ × (S → ℝ) × (S → ℝ)) :
    boxDualInnerObj l u w = w.1 - ∑ k, l k * w.2.1 k + ∑ k, u k * w.2.2 k := by rfl

/-- Optimal inner dual value over `boxDualInnerFeasible f x` for fixed `x : χ`. -/
def boxDualInnerVal {χ S : Type*} [Fintype S] (f : χ → S → ℝ) (l u : S → ℝ) (x : χ) : ℝ :=
  sInf (boxDualInnerObj l u '' boxDualInnerFeasible f x)

/-- Definitional equation for `boxDualInnerVal`. -/
theorem boxDualInnerVal_def {χ S : Type*} [Fintype S] (f : χ → S → ℝ) (l u : S → ℝ) (x : χ) :
    boxDualInnerVal f l u x = sInf (boxDualInnerObj l u '' boxDualInnerFeasible f x) := by rfl

/-- Optimal value of the full confidence-interval dual DRO program. -/
def boxDualOptVal {χ S : Type*} [Fintype S] (f : χ → S → ℝ) (X : Set χ)
    (l u : S → ℝ) : ℝ :=
  sInf ((fun p : χ × ℝ × (S → ℝ) × (S → ℝ) ↦ boxDualInnerObj l u p.2) ''
    {p | p.1 ∈ X ∧ p.2 ∈ boxDualInnerFeasible f p.1})

/-- Definitional equation for `boxDualOptVal`. -/
theorem boxDualOptVal_def {χ S : Type*} [Fintype S] (f : χ → S → ℝ) (X : Set χ)
    (l u : S → ℝ) :
    boxDualOptVal f X l u =
      sInf ((fun p : χ × ℝ × (S → ℝ) × (S → ℝ) ↦ boxDualInnerObj l u p.2) ''
        {p | p.1 ∈ X ∧ p.2 ∈ boxDualInnerFeasible f p.1}) := by rfl

/-- `boxDualInnerFeasible f x` is always nonempty. -/
theorem boxDualInnerFeasible_nonempty {χ S : Type*} [Finite S] (f : χ → S → ℝ) (x : χ) :
    (boxDualInnerFeasible f x).Nonempty := by
  have := Fintype.ofFinite S
  refine ⟨(∑ k, |f x k|, 0, 0), fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun k ↦ ?_⟩
  simp only [Pi.zero_apply, sub_zero, add_zero]
  exact (le_abs_self (f x k)).trans
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (f x j)) (Finset.mem_univ k))

/-- **Weak duality** for the confidence-interval DRO reformulation: for every primal distribution
`p ∈ boxAmbiguitySet l u` and dual feasible triple `w ∈ boxDualInnerFeasible f x`,
`expectedObj f x p ≤ boxDualInnerObj l u w`. -/
theorem boxDual_weak_duality {χ S : Type*} [Fintype S] {f : χ → S → ℝ} {l u : S → ℝ}
    {x : χ} {p : S → ℝ} {w : ℝ × (S → ℝ) × (S → ℝ)}
    (hp : p ∈ boxAmbiguitySet l u) (hw : w ∈ boxDualInnerFeasible f x) :
    expectedObj f x p ≤ boxDualInnerObj l u w := by
  rw [expectedObj_def, boxDualInnerObj_def]
  have h1 : ∑ k, f x k * p k ≤ ∑ k, (w.1 - w.2.1 k + w.2.2 k) * p k :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hw.2.2 k) (hp.1.1 k)
  have hexp : ∑ k, (w.1 - w.2.1 k + w.2.2 k) * p k =
      w.1 - ∑ k, p k * w.2.1 k + ∑ k, p k * w.2.2 k := by
    simp only [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hp.1.2, mul_one]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    · exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hlow : ∑ k, l k * w.2.1 k ≤ ∑ k, p k * w.2.1 k :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hp.2 k).1 (hw.1 k)
  have hupp : ∑ k, p k * w.2.2 k ≤ ∑ k, u k * w.2.2 k :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hp.2 k).2 (hw.2.1 k)
  linarith

/-- Whenever `boxAmbiguitySet l u` is nonempty, `boxDualInnerObj l u '' boxDualInnerFeasible f x`
is bounded below. -/
theorem bddBelow_boxDualInnerObj {χ S : Type*} [Fintype S] (f : χ → S → ℝ) {l u : S → ℝ}
    (hne : (boxAmbiguitySet l u).Nonempty) (x : χ) :
    BddBelow (boxDualInnerObj l u '' boxDualInnerFeasible f x) := by
  rcases hne with ⟨p, hp⟩
  exact ⟨expectedObj f x p, by rintro _ ⟨w, hw, rfl⟩; exact boxDual_weak_duality hp hw⟩

private def boxLPA (S : Type*) [Fintype S] :
    Fin (Fintype.card S + Fintype.card S) → Fin (Fintype.card S) → ℝ :=
  Fin.addCases (fun k₀ i ↦ if i = k₀ then -1 else 0) (fun k₀ i ↦ if i = k₀ then 1 else 0)

private def boxLPB {S : Type*} [Fintype S] (e : S ≃ Fin (Fintype.card S)) (l u : S → ℝ) :
    Fin (Fintype.card S + Fintype.card S) → ℝ :=
  Fin.addCases (fun k₀ ↦ -l (e.symm k₀)) (fun k₀ ↦ u (e.symm k₀))

private lemma sum_boxLPA_left {S : Type*} [Fintype S]
    (m : Fin (Fintype.card S) → ℝ) (k₀ : Fin (Fintype.card S)) :
    ∑ i, boxLPA S (Fin.castAdd (Fintype.card S) k₀) i * m i = -m k₀ := by
  simp only [boxLPA, Fin.addCases_left, ite_mul, neg_one_mul, zero_mul]
  rw [Finset.sum_eq_single k₀ (fun i _ hne ↦ by simp [hne]) (by simp)]
  simp

private lemma sum_boxLPA_right {S : Type*} [Fintype S]
    (m : Fin (Fintype.card S) → ℝ) (k₀ : Fin (Fintype.card S)) :
    ∑ i, boxLPA S (Fin.natAdd (Fintype.card S) k₀) i * m i = m k₀ := by
  simp only [boxLPA, Fin.addCases_right, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single k₀ (fun i _ hne ↦ by simp [hne]) (by simp)]
  simp

private lemma sum_lam_boxLPA {S : Type*} [Fintype S]
    (lam : Fin (Fintype.card S + Fintype.card S) → ℝ) (i : Fin (Fintype.card S)) :
    ∑ j, lam j * boxLPA S j i =
      -lam (Fin.castAdd (Fintype.card S) i) + lam (Fin.natAdd (Fintype.card S) i) := by
  rw [Fin.sum_univ_add]
  simp only [boxLPA, Fin.addCases_left, Fin.addCases_right]
  have h1 : ∑ k₀, lam (Fin.castAdd (Fintype.card S) k₀) * (if i = k₀ then (-1 : ℝ) else 0) =
      -lam (Fin.castAdd (Fintype.card S) i) := by
    rw [Finset.sum_eq_single i (fun k₀ _ hne ↦ by simp [hne.symm]) (by simp)]
    simp
  have h2 : ∑ k₀, lam (Fin.natAdd (Fintype.card S) k₀) * (if i = k₀ then (1 : ℝ) else 0) =
      lam (Fin.natAdd (Fintype.card S) i) := by
    rw [Finset.sum_eq_single i (fun k₀ _ hne ↦ by simp [hne.symm]) (by simp)]
    simp
  rw [h1, h2]

/-- **Inner strong duality for confidence-interval ambiguity sets**: under only
`(boxAmbiguitySet l u).Nonempty`, `droInnerVal f (boxAmbiguitySet l u) x = boxDualInnerVal f l u x`.
-/
theorem droInnerVal_boxAmbiguitySet_eq_dual {χ S : Type*} [Fintype S] (f : χ → S → ℝ)
    {l u : S → ℝ} (hne : (boxAmbiguitySet l u).Nonempty) (x : χ) :
    droInnerVal f (boxAmbiguitySet l u) x = boxDualInnerVal f l u x := by
  classical
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let c : Fin (Fintype.card S) → ℝ := fun i ↦ f x (e.symm i)
  let A := boxLPA S
  let b := boxLPB e l u
  have hprimal_img :
      ((fun p ↦ expectedObj f x p) '' boxAmbiguitySet l u) =
        ((fun m ↦ ∑ i, m i * c i) '' Optimization.simplexLPFeasible A b) := by
    ext v
    constructor
    · rintro ⟨p, hp, rfl⟩
      let m : Fin (Fintype.card S) → ℝ := fun i ↦ p (e.symm i)
      have hm_simp : m ∈ Optimization.probSimplex (Fintype.card S) :=
        ⟨fun i ↦ hp.1.1 _, (Fintype.sum_equiv e.symm m p fun _ ↦ rfl).trans hp.1.2⟩
      have hm_ineq : ∀ j, ∑ i, A j i * m i ≤ b j := by
        refine Fin.addCases (fun k₀ ↦ ?_) (fun k₀ ↦ ?_)
        · change ∑ i, boxLPA S (Fin.castAdd (Fintype.card S) k₀) i * m i ≤
            boxLPB e l u (Fin.castAdd (Fintype.card S) k₀)
          rw [sum_boxLPA_left]
          simp only [boxLPB, Fin.addCases_left, m]
          exact neg_le_neg (hp.2 (e.symm k₀)).1
        · change ∑ i, boxLPA S (Fin.natAdd (Fintype.card S) k₀) i * m i ≤
            boxLPB e l u (Fin.natAdd (Fintype.card S) k₀)
          rw [sum_boxLPA_right]
          simp only [boxLPB, Fin.addCases_right, m]
          exact (hp.2 (e.symm k₀)).2
      have hobj : ∑ i, m i * c i = expectedObj f x p := by
        rw [expectedObj_def]
        exact Fintype.sum_equiv e.symm (fun i ↦ m i * c i) (fun s ↦ f x s * p s)
          fun i ↦ by dsimp only [m, c]; ring
      exact ⟨m, ⟨hm_simp, hm_ineq⟩, hobj⟩
    · rintro ⟨m, hm, rfl⟩
      let p : S → ℝ := fun s ↦ m (e s)
      have hp_simp : p ∈ probSimplex S :=
        ⟨fun s ↦ hm.1.1 _, (Fintype.sum_equiv e p m fun _ ↦ rfl).trans hm.1.2⟩
      have hp_box : ∀ s, l s ≤ p s ∧ p s ≤ u s := fun s ↦ by
        refine ⟨?_, ?_⟩
        · have hle := hm.2 (Fin.castAdd (Fintype.card S) (e s))
          change ∑ i, boxLPA S (Fin.castAdd (Fintype.card S) (e s)) i * m i ≤
            boxLPB e l u (Fin.castAdd (Fintype.card S) (e s)) at hle
          rw [sum_boxLPA_left] at hle
          simp only [boxLPB, Fin.addCases_left, Equiv.symm_apply_apply, neg_le_neg_iff] at hle
          exact hle
        · have hle := hm.2 (Fin.natAdd (Fintype.card S) (e s))
          change ∑ i, boxLPA S (Fin.natAdd (Fintype.card S) (e s)) i * m i ≤
            boxLPB e l u (Fin.natAdd (Fintype.card S) (e s)) at hle
          rw [sum_boxLPA_right] at hle
          simp only [boxLPB, Fin.addCases_right, Equiv.symm_apply_apply] at hle
          exact hle
      have hobj : expectedObj f x p = ∑ i, m i * c i := by
        rw [expectedObj_def]
        exact Fintype.sum_equiv e (fun s ↦ f x s * p s) (fun i ↦ m i * c i) fun s ↦ by
          dsimp only [p, c]; simp only [Equiv.symm_apply_apply]; ring
      exact ⟨p, ⟨hp_simp, hp_box⟩, hobj⟩
  have hdual_img :
      (boxDualInnerObj l u '' boxDualInnerFeasible f x) =
        ((fun w : ℝ × (Fin (Fintype.card S + Fintype.card S) → ℝ) ↦ w.1 + ∑ j, w.2 j * b j) ''
          Optimization.simplexLPDualFeasible c A) := by
    ext v
    constructor
    · rintro ⟨⟨z, α, β⟩, ⟨hα, hβ, hcon⟩, rfl⟩
      let lam : Fin (Fintype.card S + Fintype.card S) → ℝ :=
        Fin.addCases (fun k₀ ↦ α (e.symm k₀)) (fun k₀ ↦ β (e.symm k₀))
      have hlam_nn : ∀ j, 0 ≤ lam j := by
        refine Fin.addCases (fun k₀ ↦ ?_) (fun k₀ ↦ ?_)
        · simp only [lam, Fin.addCases_left]; exact hα (e.symm k₀)
        · simp only [lam, Fin.addCases_right]; exact hβ (e.symm k₀)
      have hlam_con : ∀ i, c i ≤ z + ∑ j, lam j * A j i := fun i ↦ by
        change c i ≤ z + ∑ j, lam j * boxLPA S j i
        rw [sum_lam_boxLPA]
        simp only [lam, Fin.addCases_left, Fin.addCases_right, c]
        linarith [hcon (e.symm i)]
      have hobj : z + ∑ j, lam j * b j = boxDualInnerObj l u (z, α, β) := by
        rw [boxDualInnerObj_def, Fin.sum_univ_add]
        simp only [lam, b, boxLPB, Fin.addCases_left, Fin.addCases_right]
        have h1 : ∑ k₀, α (e.symm k₀) * -l (e.symm k₀) = -∑ k, l k * α k := by
          rw [← Finset.sum_neg_distrib]
          exact Fintype.sum_equiv e.symm _ _ fun k₀ ↦ by ring
        have h2 : ∑ k₀, β (e.symm k₀) * u (e.symm k₀) = ∑ k, u k * β k :=
          Fintype.sum_equiv e.symm _ _ fun k₀ ↦ by ring
        rw [h1, h2]
        ring
      exact ⟨(z, lam), ⟨hlam_nn, hlam_con⟩, hobj⟩
    · rintro ⟨⟨z, lam⟩, ⟨hlam, hcon⟩, rfl⟩
      let α : S → ℝ := fun k ↦ lam (Fin.castAdd (Fintype.card S) (e k))
      let β : S → ℝ := fun k ↦ lam (Fin.natAdd (Fintype.card S) (e k))
      have hcon' : ∀ k, f x k ≤ z - α k + β k := fun k ↦ by
        have hk := hcon (e k)
        change c (e k) ≤ z + ∑ j, lam j * boxLPA S j (e k) at hk
        rw [sum_lam_boxLPA] at hk
        simp only [c, Equiv.symm_apply_apply] at hk
        dsimp only [α, β]
        linarith
      have hobj : boxDualInnerObj l u (z, α, β) = z + ∑ j, lam j * b j := by
        rw [boxDualInnerObj_def, Fin.sum_univ_add]
        simp only [b, boxLPB, Fin.addCases_left, Fin.addCases_right]
        have h1 : ∑ k₀, lam (Fin.castAdd (Fintype.card S) k₀) * -l (e.symm k₀) =
            -∑ k, l k * α k := by
          rw [← Finset.sum_neg_distrib]
          exact (Fintype.sum_equiv e (fun k ↦ -(l k * α k))
            (fun k₀ ↦ lam (Fin.castAdd (Fintype.card S) k₀) * -l (e.symm k₀))
            fun k ↦ by simp [α]; ring).symm
        have h2 : ∑ k₀, lam (Fin.natAdd (Fintype.card S) k₀) * u (e.symm k₀) =
            ∑ k, u k * β k :=
          (Fintype.sum_equiv e (fun k ↦ u k * β k)
            (fun k₀ ↦ lam (Fin.natAdd (Fintype.card S) k₀) * u (e.symm k₀))
            fun k ↦ by simp [β]; ring).symm
        rw [h1, h2]
        ring
      exact ⟨(z, α, β), ⟨fun k ↦ hlam _, fun k ↦ hlam _, hcon'⟩, hobj⟩
  have hfeas : (Optimization.simplexLPFeasible A b).Nonempty := by
    rcases hne with ⟨p, hp⟩
    have himg : expectedObj f x p ∈ (fun p ↦ expectedObj f x p) '' boxAmbiguitySet l u :=
      ⟨p, hp, rfl⟩
    rw [hprimal_img] at himg
    rcases himg with ⟨m, hm, _⟩
    exact ⟨m, hm⟩
  rw [droInnerVal_def, boxDualInnerVal_def, hprimal_img, hdual_img]
  exact Optimization.simplexLPOptVal_eq_simplexLPDualOptVal c A b hfeas

private lemma sInf_sInf_image_eq {α β : Type*} (X : Set α) (F : α → Set β) (g : α → β → ℝ)
    (hF_ne : ∀ x ∈ X, (F x).Nonempty)
    (hF_bdd : ∀ x ∈ X, BddBelow (g x '' F x)) :
    sInf ((fun x ↦ sInf (g x '' F x)) '' X) =
      sInf ((fun p : α × β ↦ g p.1 p.2) '' {p | p.1 ∈ X ∧ p.2 ∈ F p.1}) := by
  let A : Set ℝ := (fun x ↦ sInf (g x '' F x)) '' X
  let B : Set ℝ := (fun p : α × β ↦ g p.1 p.2) '' {p | p.1 ∈ X ∧ p.2 ∈ F p.1}
  change sInf A = sInf B
  by_cases hX : X.Nonempty
  · have hA_ne : A.Nonempty := hX.image _
    have hB_ne : B.Nonempty := by
      rcases hX with ⟨x, hx⟩
      rcases hF_ne x hx with ⟨y, hy⟩
      exact ⟨g x y, ⟨(x, y), ⟨hx, hy⟩, rfl⟩⟩
    have hbdd_iff : BddBelow A ↔ BddBelow B := by
      constructor
      · rintro ⟨m, hm⟩
        refine ⟨m, ?_⟩
        rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        have h1 : m ≤ sInf (g x '' F x) := hm ⟨x, hx, rfl⟩
        exact h1.trans (csInf_le (hF_bdd x hx) ⟨y, hy, rfl⟩)
      · rintro ⟨m, hm⟩
        refine ⟨m, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        refine le_csInf ((hF_ne x hx).image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        exact hm ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    by_cases hbddA : BddBelow A
    · have hbddB : BddBelow B := hbdd_iff.mp hbddA
      refine le_antisymm ?_ ?_
      · refine le_csInf hB_ne ?_
        rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        exact (csInf_le hbddA ⟨x, hx, rfl⟩).trans (csInf_le (hF_bdd x hx) ⟨y, hy, rfl⟩)
      · refine le_csInf hA_ne ?_
        rintro _ ⟨x, hx, rfl⟩
        refine le_csInf ((hF_ne x hx).image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        exact csInf_le hbddB ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    · have hnbddB : ¬ BddBelow B := mt hbdd_iff.mpr hbddA
      rw [Real.sInf_of_not_bddBelow hbddA, Real.sInf_of_not_bddBelow hnbddB]
  · rw [Set.not_nonempty_iff_eq_empty] at hX
    have hB_empty : B = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨x, y⟩, ⟨hx, _⟩, rfl⟩
      rw [hX] at hx
      exact hx
    simp [A, hX, hB_empty]

/-- **Full strong duality for confidence-interval DRO**: under only
`(boxAmbiguitySet l u).Nonempty`, `droOptVal f X (boxAmbiguitySet l u) = boxDualOptVal f X l u`.
-/
theorem droOptVal_boxAmbiguitySet_eq_dual {χ S : Type*} [Fintype S] (f : χ → S → ℝ)
    (X : Set χ) {l u : S → ℝ} (hne : (boxAmbiguitySet l u).Nonempty) :
    droOptVal f X (boxAmbiguitySet l u) = boxDualOptVal f X l u := by
  rw [droOptVal_def, boxDualOptVal_def]
  have heq : ((fun x ↦ droInnerVal f (boxAmbiguitySet l u) x) '' X) =
      ((fun x ↦ boxDualInnerVal f l u x) '' X) :=
    Set.image_congr fun x _ ↦ droInnerVal_boxAmbiguitySet_eq_dual f hne x
  rw [heq]
  simp only [boxDualInnerVal_def]
  exact sInf_sInf_image_eq X (fun x ↦ boxDualInnerFeasible f x) (fun _ w ↦ boxDualInnerObj l u w)
    (fun x _ ↦ boxDualInnerFeasible_nonempty f x) (fun x _ ↦ bddBelow_boxDualInnerObj f hne x)

/-- Inner strong duality for the Fitzpatrick–Scott confidence-interval ambiguity set
`ciAmbiguitySet pHat δ t` when `t ≥ 1`, `pHat ∈ probSimplex S`, and `0 < δ < 1`. -/
theorem droInnerVal_ciAmbiguitySet_eq_dual {χ S : Type*} [Fintype S] (f : χ → S → ℝ)
    {pHat : S → ℝ} (hpHat : pHat ∈ probSimplex S) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {t : ℕ} (ht : 1 ≤ t) (x : χ) :
    droInnerVal f (ciAmbiguitySet pHat δ t) x =
      boxDualInnerVal f (ciLower pHat δ t) (ciUpper pHat δ t) x := by
  have ht0 : t ≠ 0 := by omega
  have hmem : pHat ∈ boxAmbiguitySet (ciLower pHat δ t) (ciUpper pHat δ t) := by
    have hc := center_mem_ciAmbiguitySet hpHat hδ0 hδ1 t
    simpa [ciAmbiguitySet_def, ht0] using hc
  rw [ciAmbiguitySet_def]
  split_ifs with hzero
  · exact absurd hzero ht0
  · exact droInnerVal_boxAmbiguitySet_eq_dual f ⟨pHat, hmem⟩ x

/-- **Strong duality for the confidence-interval DRO problem**: for `t ≥ 1`,
`pHat ∈ probSimplex S`, and `0 < δ < 1`, the primal DRO value over `ciAmbiguitySet pHat δ t`
equals `boxDualOptVal f X (ciLower pHat δ t) (ciUpper pHat δ t)`. -/
theorem droOptVal_ciAmbiguitySet_eq_dual {χ S : Type*} [Fintype S] (f : χ → S → ℝ)
    (X : Set χ) {pHat : S → ℝ} (hpHat : pHat ∈ probSimplex S) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {t : ℕ} (ht : 1 ≤ t) :
    droOptVal f X (ciAmbiguitySet pHat δ t) =
      boxDualOptVal f X (ciLower pHat δ t) (ciUpper pHat δ t) := by
  have ht0 : t ≠ 0 := by omega
  have hmem : pHat ∈ boxAmbiguitySet (ciLower pHat δ t) (ciUpper pHat δ t) := by
    have hc := center_mem_ciAmbiguitySet hpHat hδ0 hδ1 t
    simpa [ciAmbiguitySet_def, ht0] using hc
  rw [ciAmbiguitySet_def]
  split_ifs with hzero
  · exact absurd hzero ht0
  · exact droOptVal_boxAmbiguitySet_eq_dual f X ⟨pHat, hmem⟩

end BoxDualReformulation

/-! ### 3. Kernel and $\ell_2$-Norm Dual Reformulations -/

section KernelAndL2DualReformulation

/-- Dual inner objective
`∑ k, pHat k * (f x k + w.2 k) + ε * kernelNorm M⁻¹ (fun k ↦ f x k + w.1 + w.2 k)`
for kernel-based DRO. -/
def kernelDualInnerObj {χ S : Type*} [Fintype S] [DecidableEq S] (f : χ → S → ℝ)
    (M : Matrix S S ℝ) (pHat : S → ℝ) (ε : ℝ) (x : χ) (w : ℝ × (S → ℝ)) : ℝ :=
  ∑ k, pHat k * (f x k + w.2 k) + ε * kernelNorm M⁻¹ (fun k ↦ f x k + w.1 + w.2 k)

/-- Definitional equation for `kernelDualInnerObj`. -/
theorem kernelDualInnerObj_def {χ S : Type*} [Fintype S] [DecidableEq S] (f : χ → S → ℝ)
    (M : Matrix S S ℝ) (pHat : S → ℝ) (ε : ℝ) (x : χ) (w : ℝ × (S → ℝ)) :
    kernelDualInnerObj f M pHat ε x w =
      ∑ k, pHat k * (f x k + w.2 k) + ε * kernelNorm M⁻¹ (fun k ↦ f x k + w.1 + w.2 k) := by rfl

/-- Dual feasible set `{ (z, r) ∈ ℝ × (S → ℝ) | ∀ k, 0 ≤ r k }` for kernel and $\ell_2$-norm DRO
reformulations. -/
def kernelDualFeasible {S : Type*} : Set (ℝ × (S → ℝ)) :=
  {w | ∀ k, 0 ≤ w.2 k}

/-- Definitional equation for `kernelDualFeasible`. -/
theorem kernelDualFeasible_def {S : Type*} :
    kernelDualFeasible (S := S) = {w | ∀ k, 0 ≤ w.2 k} := by rfl

@[simp, grind =]
theorem mem_kernelDualFeasible_iff {S : Type*} {w : ℝ × (S → ℝ)} :
    w ∈ kernelDualFeasible ↔ ∀ k, 0 ≤ w.2 k := by rfl

/-- `kernelDualFeasible` is always nonempty. -/
theorem kernelDualFeasible_nonempty {S : Type*} : (kernelDualFeasible (S := S)).Nonempty :=
  ⟨(0, 0), fun _ ↦ le_rfl⟩

/-- `kernelDualFeasible` is convex. -/
theorem convex_kernelDualFeasible {S : Type*} : Convex ℝ (kernelDualFeasible (S := S)) :=
  fun _ hw₁ _ hw₂ _ _ ha hb _ k ↦ add_nonneg (mul_nonneg ha (hw₁ k)) (mul_nonneg hb (hw₂ k))

/-- Optimal inner dual value over `kernelDualFeasible` for kernel-based DRO. -/
def kernelDualInnerVal {χ S : Type*} [Fintype S] [DecidableEq S] (f : χ → S → ℝ)
    (M : Matrix S S ℝ) (pHat : S → ℝ) (ε : ℝ) (x : χ) : ℝ :=
  sInf (kernelDualInnerObj f M pHat ε x '' kernelDualFeasible)

/-- Definitional equation for `kernelDualInnerVal`. -/
theorem kernelDualInnerVal_def {χ S : Type*} [Fintype S] [DecidableEq S] (f : χ → S → ℝ)
    (M : Matrix S S ℝ) (pHat : S → ℝ) (ε : ℝ) (x : χ) :
    kernelDualInnerVal f M pHat ε x =
      sInf (kernelDualInnerObj f M pHat ε x '' kernelDualFeasible) := by rfl

/-- Optimal value of the full kernel-based dual DRO program. -/
def kernelDualOptVal {χ S : Type*} [Fintype S] [DecidableEq S] (f : χ → S → ℝ)
    (X : Set χ) (M : Matrix S S ℝ) (pHat : S → ℝ) (ε : ℝ) : ℝ :=
  sInf ((fun p : χ × ℝ × (S → ℝ) ↦ kernelDualInnerObj f M pHat ε p.1 p.2) ''
    {p | p.1 ∈ X ∧ p.2 ∈ kernelDualFeasible})

/-- Definitional equation for `kernelDualOptVal`. -/
theorem kernelDualOptVal_def {χ S : Type*} [Fintype S] [DecidableEq S] (f : χ → S → ℝ)
    (X : Set χ) (M : Matrix S S ℝ) (pHat : S → ℝ) (ε : ℝ) :
    kernelDualOptVal f X M pHat ε =
      sInf ((fun p : χ × ℝ × (S → ℝ) ↦ kernelDualInnerObj f M pHat ε p.1 p.2) ''
        {p | p.1 ∈ X ∧ p.2 ∈ kernelDualFeasible}) := by rfl

/-- Dual inner objective for the $\ell_2$-norm ambiguity set (`A = I`), using `l2Norm` directly. -/
def l2DualInnerObj {χ S : Type*} [Fintype S] (f : χ → S → ℝ) (pHat : S → ℝ) (ε : ℝ)
    (x : χ) (w : ℝ × (S → ℝ)) : ℝ :=
  ∑ k, pHat k * (f x k + w.2 k) + ε * l2Norm (fun k ↦ f x k + w.1 + w.2 k)

/-- Definitional equation for `l2DualInnerObj`. -/
theorem l2DualInnerObj_def {χ S : Type*} [Fintype S] (f : χ → S → ℝ) (pHat : S → ℝ) (ε : ℝ)
    (x : χ) (w : ℝ × (S → ℝ)) :
    l2DualInnerObj f pHat ε x w =
      ∑ k, pHat k * (f x k + w.2 k) + ε * l2Norm (fun k ↦ f x k + w.1 + w.2 k) := by rfl

/-- Optimal inner dual value for the $\ell_2$-norm ambiguity set. -/
def l2DualInnerVal {χ S : Type*} [Fintype S] (f : χ → S → ℝ) (pHat : S → ℝ) (ε : ℝ)
    (x : χ) : ℝ :=
  sInf (l2DualInnerObj f pHat ε x '' kernelDualFeasible)

/-- Definitional equation for `l2DualInnerVal`. -/
theorem l2DualInnerVal_def {χ S : Type*} [Fintype S] (f : χ → S → ℝ) (pHat : S → ℝ) (ε : ℝ)
    (x : χ) :
    l2DualInnerVal f pHat ε x = sInf (l2DualInnerObj f pHat ε x '' kernelDualFeasible) := by rfl

/-- Optimal value of the full $\ell_2$-norm dual DRO program. -/
def l2DualOptVal {χ S : Type*} [Fintype S] (f : χ → S → ℝ) (X : Set χ) (pHat : S → ℝ)
    (ε : ℝ) : ℝ :=
  sInf ((fun p : χ × ℝ × (S → ℝ) ↦ l2DualInnerObj f pHat ε p.1 p.2) ''
    {p | p.1 ∈ X ∧ p.2 ∈ kernelDualFeasible})

/-- Definitional equation for `l2DualOptVal`. -/
theorem l2DualOptVal_def {χ S : Type*} [Fintype S] (f : χ → S → ℝ) (X : Set χ)
    (pHat : S → ℝ) (ε : ℝ) :
    l2DualOptVal f X pHat ε =
      sInf ((fun p : χ × ℝ × (S → ℝ) ↦ l2DualInnerObj f pHat ε p.1 p.2) ''
        {p | p.1 ∈ X ∧ p.2 ∈ kernelDualFeasible}) := by rfl

/-- For the identity matrix `1`, `kernelNorm 1 q = l2Norm q`. -/
theorem kernelNorm_one {S : Type*} [Fintype S] [DecidableEq S] (q : S → ℝ) :
    kernelNorm (1 : Matrix S S ℝ) q = l2Norm q := by
  rw [kernelNorm_def, kernelNormSq_def, one_mulVec, l2Norm_def]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ (sq (q s)).symm

/-- `l2AmbiguitySet pHat ε` coincides with `kernelAmbiguitySet 1 pHat ε`. -/
theorem l2AmbiguitySet_eq_kernelAmbiguitySet_one {S : Type*} [Fintype S] [DecidableEq S]
    (pHat : S → ℝ) (ε : ℝ) :
    l2AmbiguitySet pHat ε = kernelAmbiguitySet (1 : Matrix S S ℝ) pHat ε := by
  ext p
  simp [kernelNorm_one]

/-- When `M = 1`, `kernelDualInnerObj` coincides with `l2DualInnerObj`. -/
theorem kernelDualInnerObj_one {χ S : Type*} [Fintype S] [DecidableEq S] (f : χ → S → ℝ)
    (pHat : S → ℝ) (ε : ℝ) (x : χ) (w : ℝ × (S → ℝ)) :
    kernelDualInnerObj f (1 : Matrix S S ℝ) pHat ε x w = l2DualInnerObj f pHat ε x w := by
  rw [kernelDualInnerObj_def, l2DualInnerObj_def, inv_one, kernelNorm_one]

private lemma inv_mulVec_mulVec_cancel {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : M.PosDef) (q : S → ℝ) :
    M⁻¹ *ᵥ (M *ᵥ q) = q := by
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul M (Ne.isUnit hM.det_pos.ne'), one_mulVec]

private lemma mulVec_inv_mulVec_cancel {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : M.PosDef) (v : S → ℝ) :
    M *ᵥ (M⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv M (Ne.isUnit hM.det_pos.ne'), one_mulVec]

/-- **Weak duality** for kernel-based DRO: for a positive definite matrix `M`,
`pHat ∈ probSimplex S`, `p ∈ kernelAmbiguitySet M pHat ε`, and `w ∈ kernelDualFeasible`,
`expectedObj f x p ≤ kernelDualInnerObj f M pHat ε x w`. -/
theorem kernelDual_weak_duality {χ S : Type*} [Fintype S] [DecidableEq S]
    {f : χ → S → ℝ} {M : Matrix S S ℝ} (hM : M.PosDef) {pHat : S → ℝ}
    (hpHat : pHat ∈ probSimplex S) {ε : ℝ} {x : χ} {p : S → ℝ} {w : ℝ × (S → ℝ)}
    (hp : p ∈ kernelAmbiguitySet M pHat ε) (hw : w ∈ kernelDualFeasible) :
    expectedObj f x p ≤ kernelDualInnerObj f M pHat ε x w := by
  let q : S → ℝ := p - pHat
  let v : S → ℝ := fun k ↦ f x k + w.1 + w.2 k
  have hsum_q : ∑ k, q k = 0 := by
    simp only [q, Pi.sub_apply, Finset.sum_sub_distrib, hp.1.2, hpHat.2, sub_self]
  have h_alg : expectedObj f x p + ∑ k, w.2 k * p k =
      ∑ k, pHat k * (f x k + w.2 k) + v ⬝ᵥ q := by
    have hz : ∑ k, w.1 * q k = 0 := by rw [← Finset.mul_sum, hsum_q, mul_zero]
    have hdot : v ⬝ᵥ q =
        ∑ k, f x k * p k - ∑ k, f x k * pHat k + ∑ k, w.1 * q k +
          ∑ k, w.2 k * p k - ∑ k, w.2 k * pHat k := by
      simp only [dotProduct, v, q, Pi.sub_apply]
      have hterm : ∀ k : S, (f x k + w.1 + w.2 k) * (p k - pHat k) =
          f x k * p k - f x k * pHat k + w.1 * (p k - pHat k) +
            w.2 k * p k - w.2 k * pHat k := fun k ↦ by ring
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hdot, hz, expectedObj_def]
    have hph : ∑ k, pHat k * (f x k + w.2 k) = ∑ k, f x k * pHat k + ∑ k, w.2 k * pHat k := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      · exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    linarith
  have hrp : 0 ≤ ∑ k, w.2 k * p k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (hp.1.1 k)
  have hcs : (v ⬝ᵥ q) ^ 2 ≤ kernelNormSq M⁻¹ v * kernelNormSq M q := by
    have h1 := posSemidef_dotProduct_mulVec_sq_le hM.inv.posSemidef v (M *ᵥ q)
    rw [inv_mulVec_mulVec_cancel hM q] at h1
    have hq_quad : (M *ᵥ q) ⬝ᵥ q = kernelNormSq M q := by
      rw [dotProduct_comm, kernelNormSq_def]
    rw [hq_quad, ← kernelNormSq_def] at h1
    exact h1
  have hcs_norm : v ⬝ᵥ q ≤ kernelNorm M⁻¹ v * kernelNorm M q := by
    have hsq : (v ⬝ᵥ q) ^ 2 ≤ (kernelNorm M⁻¹ v * kernelNorm M q) ^ 2 := by
      rw [mul_pow, kernelNorm_sq hM.inv.posSemidef v, kernelNorm_sq hM.posSemidef q]
      exact hcs
    exact (abs_le_of_sq_le_sq' hsq
      (mul_nonneg (kernelNorm_nonneg _ _) (kernelNorm_nonneg _ _))).2
  have hnorm_le : kernelNorm M⁻¹ v * kernelNorm M q ≤ ε * kernelNorm M⁻¹ v := by
    calc kernelNorm M⁻¹ v * kernelNorm M q
        ≤ kernelNorm M⁻¹ v * ε :=
          mul_le_mul_of_nonneg_left hp.2 (kernelNorm_nonneg _ _)
      _ = ε * kernelNorm M⁻¹ v := mul_comm _ _
  rw [kernelDualInnerObj_def]
  linarith

/-- Whenever `M.PosDef`, `pHat ∈ probSimplex S`, and `0 ≤ ε`,
`kernelDualInnerObj f M pHat ε x '' kernelDualFeasible` is bounded below. -/
theorem bddBelow_kernelDualInnerObj {χ S : Type*} [Fintype S] [DecidableEq S]
    (f : χ → S → ℝ) {M : Matrix S S ℝ} (hM : M.PosDef) {pHat : S → ℝ}
    (hpHat : pHat ∈ probSimplex S) {ε : ℝ} (hε : 0 ≤ ε) (x : χ) :
    BddBelow (kernelDualInnerObj f M pHat ε x '' kernelDualFeasible) :=
  ⟨expectedObj f x pHat, by
    rintro _ ⟨w, hw, rfl⟩
    exact kernelDual_weak_duality hM hpHat (center_mem_kernelAmbiguitySet M hpHat hε) hw⟩

private def kernelNegLagrangian {χ S : Type*} [Fintype S] (f : χ → S → ℝ) (x : χ)
    (p : S → ℝ) (w : ℝ × (S → ℝ)) : ℝ :=
  -(expectedObj f x p) - w.1 * (∑ k, p k - 1) - ∑ k, w.2 k * p k

private lemma continuous_kernelNegLagrangian_left {χ S : Type*} [Fintype S] (f : χ → S → ℝ)
    (x : χ) (w : ℝ × (S → ℝ)) :
    Continuous fun p : S → ℝ ↦ kernelNegLagrangian f x p w := by
  unfold kernelNegLagrangian
  simp_rw [expectedObj_def]
  fun_prop

private lemma continuous_kernelNegLagrangian_right {χ S : Type*} [Fintype S] (f : χ → S → ℝ)
    (x : χ) (p : S → ℝ) :
    Continuous fun w : ℝ × (S → ℝ) ↦ kernelNegLagrangian f x p w := by
  unfold kernelNegLagrangian
  simp_rw [expectedObj_def]
  fun_prop

private lemma convexOn_kernelNegLagrangian_left {χ S : Type*} [Fintype S] (f : χ → S → ℝ)
    (x : χ) (K : Set (S → ℝ)) (hK : Convex ℝ K) (w : ℝ × (S → ℝ)) :
    ConvexOn ℝ K fun p ↦ kernelNegLagrangian f x p w := by
  refine ⟨hK, fun p₁ _ p₂ _ a b _ _ hab ↦ ?_⟩
  have hlin : kernelNegLagrangian f x (a • p₁ + b • p₂) w =
      a * kernelNegLagrangian f x p₁ w + b * kernelNegLagrangian f x p₂ w := by
    simp only [kernelNegLagrangian, expectedObj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum1 : ∑ k, f x k * (a * p₁ k + b * p₂ k) =
        a * (∑ k, f x k * p₁ k) + b * (∑ k, f x k * p₂ k) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum2 : ∑ k, (a * p₁ k + b * p₂ k) = a * (∑ k, p₁ k) + b * (∑ k, p₂ k) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsum3 : ∑ k, w.2 k * (a * p₁ k + b * p₂ k) =
        a * (∑ k, w.2 k * p₁ k) + b * (∑ k, w.2 k * p₂ k) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum1, hsum2, hsum3, show a = 1 - b by linarith]
    ring
  simpa [smul_eq_mul] using le_of_eq hlin

private lemma concaveOn_kernelNegLagrangian_right {χ S : Type*} [Fintype S] (f : χ → S → ℝ)
    (x : χ) (p : S → ℝ) :
    ConcaveOn ℝ kernelDualFeasible fun w ↦ kernelNegLagrangian f x p w := by
  refine ⟨convex_kernelDualFeasible, fun w₁ _ w₂ _ a b _ _ hab ↦ ?_⟩
  have hlin : kernelNegLagrangian f x p (a • w₁ + b • w₂) =
      a * kernelNegLagrangian f x p w₁ + b * kernelNegLagrangian f x p w₂ := by
    simp only [kernelNegLagrangian, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ k, (a * w₁.2 k + b * w₂.2 k) * p k =
        a * (∑ k, w₁.2 k * p k) + b * (∑ k, w₂.2 k * p k) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, show a = 1 - b by linarith]
    ring
  simpa [smul_eq_mul] using le_of_eq hlin.symm

private lemma kernelNegLagrangian_eq_inner {χ S : Type*} [Fintype S] (f : χ → S → ℝ)
    {pHat : S → ℝ} (hpHat : pHat ∈ probSimplex S) (x : χ) (p : S → ℝ) (w : ℝ × (S → ℝ)) :
    kernelNegLagrangian f x p w =
      -(∑ k, pHat k * (f x k + w.2 k)) - (fun k ↦ f x k + w.1 + w.2 k) ⬝ᵥ (p - pHat) := by
  simp only [kernelNegLagrangian, expectedObj_def, dotProduct, Pi.sub_apply]
  have hdot : ∑ k, (f x k + w.1 + w.2 k) * (p k - pHat k) =
      ∑ k, f x k * p k - ∑ k, f x k * pHat k + w.1 * (∑ k, p k - 1) +
        ∑ k, w.2 k * p k - ∑ k, w.2 k * pHat k := by
    have hterm : ∀ k : S, (f x k + w.1 + w.2 k) * (p k - pHat k) =
        f x k * p k - f x k * pHat k + w.1 * (p k - pHat k) +
          w.2 k * p k - w.2 k * pHat k := fun k ↦ by ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hpHat.2]
  have hph : ∑ k, pHat k * (f x k + w.2 k) = ∑ k, f x k * pHat k + ∑ k, w.2 k * pHat k := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    · exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  linarith

private lemma iSup_kernelNegLagrangian_of_mem {χ S : Type*} [Fintype S] (f : χ → S → ℝ)
    {M : Matrix S S ℝ} {pHat : S → ℝ} {ε : ℝ} (x : χ) {p : S → ℝ}
    (hp : p ∈ kernelAmbiguitySet M pHat ε) :
    (⨆ w ∈ kernelDualFeasible, ((kernelNegLagrangian f x p w : ℝ) : EReal)) =
      ((-(expectedObj f x p) : ℝ) : EReal) := by
  refine le_antisymm ?_
    (le_iSup₂_of_le (0 : ℝ × (S → ℝ)) (fun _ ↦ le_rfl) (by simp [kernelNegLagrangian]))
  refine iSup₂_le fun w hw ↦ EReal.coe_le_coe_iff.mpr ?_
  have hrp : 0 ≤ ∑ k, w.2 k * p k := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (hp.1.1 k)
  simp only [kernelNegLagrangian, hp.1.2, sub_self, mul_zero, sub_zero]
  linarith

private lemma iSup_kernelNegLagrangian_of_not_mem_probSimplex {χ S : Type*} [Fintype S]
    (f : χ → S → ℝ) (x : χ) {p : S → ℝ} (hnot : p ∉ probSimplex S) :
    (⨆ w ∈ kernelDualFeasible, ((kernelNegLagrangian f x p w : ℝ) : EReal)) = ⊤ := by
  classical
  refine (EReal.eq_top_iff_forall_lt _).2 fun y ↦ ?_
  by_cases hsum : ∑ k, p k = 1
  · have hnot_nn : ¬ ∀ k, 0 ≤ p k := fun hnn ↦ hnot ⟨hnn, hsum⟩
    push Not at hnot_nn
    obtain ⟨k₀, hk₀⟩ := hnot_nn
    have hneg_pos : 0 < -p k₀ := neg_pos.mpr hk₀
    let t : ℝ := max 0 ((y + 1 + expectedObj f x p) / (-p k₀))
    have ht0 : 0 ≤ t := le_max_left _ _
    let w : ℝ × (S → ℝ) := (0, Pi.single k₀ t)
    have hw_mem : w ∈ kernelDualFeasible := fun k ↦ by
      dsimp only [w]
      by_cases hk : k = k₀
      · subst hk; simpa using ht0
      · simp [Pi.single_eq_of_ne hk]
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_)
      (le_iSup₂ (f := fun w _ ↦ ((kernelNegLagrangian f x p w : ℝ) : EReal)) w hw_mem)
    have hsum_rp : ∑ k, w.2 k * p k = t * p k₀ := by
      dsimp only [w]
      rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ by simp [Pi.single_eq_of_ne hne]) (by simp)]
      simp
    have hmul : y + 1 + expectedObj f x p ≤ t * (-p k₀) :=
      (div_le_iff₀ hneg_pos).mp (le_max_right _ _)
    simp only [kernelNegLagrangian, w, zero_mul, sub_zero, hsum_rp]
    linarith
  · have hδ : ∑ k, p k - 1 ≠ 0 := sub_ne_zero.mpr hsum
    let z : ℝ := -(y + 1 + expectedObj f x p) / (∑ k, p k - 1)
    let w : ℝ × (S → ℝ) := (z, 0)
    have hw_mem : w ∈ kernelDualFeasible := fun _ ↦ le_rfl
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_)
      (le_iSup₂ (f := fun w _ ↦ ((kernelNegLagrangian f x p w : ℝ) : EReal)) w hw_mem)
    have hval : kernelNegLagrangian f x p w = y + 1 := by
      simp only [kernelNegLagrangian, w, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
      have hz : z * (∑ k, p k - 1) = -(y + 1 + expectedObj f x p) := by
        dsimp only [z]
        field_simp [hδ]
      linarith
    linarith

/-- **Inner strong duality for kernel-based DRO**: for a positive definite matrix `M`,
`pHat ∈ probSimplex S`, and `0 ≤ ε`,
`droInnerVal f (kernelAmbiguitySet M pHat ε) x = kernelDualInnerVal f M pHat ε x`. -/
theorem droInnerVal_kernelAmbiguitySet_eq_dual {χ S : Type*} [Fintype S] [DecidableEq S]
    (f : χ → S → ℝ) {M : Matrix S S ℝ} (hM : M.PosDef) {pHat : S → ℝ}
    (hpHat : pHat ∈ probSimplex S) {ε : ℝ} (hε : 0 ≤ ε) (x : χ) :
    droInnerVal f (kernelAmbiguitySet M pHat ε) x = kernelDualInnerVal f M pHat ε x := by
  have hne_amb : (kernelAmbiguitySet M pHat ε).Nonempty :=
    ⟨pHat, center_mem_kernelAmbiguitySet M hpHat hε⟩
  have hle : droInnerVal f (kernelAmbiguitySet M pHat ε) x ≤ kernelDualInnerVal f M pHat ε x := by
    rw [droInnerVal_def, kernelDualInnerVal_def]
    refine csSup_le (hne_amb.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    refine le_csInf (kernelDualFeasible_nonempty.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact kernelDual_weak_duality hM hpHat hp hw
  refine le_antisymm hle ?_
  let K : Set (S → ℝ) := {p : S → ℝ | kernelNorm M (p - pHat) ≤ ε}
  have hneK : K.Nonempty := ⟨pHat, by simp [K, hε]⟩
  have hcK : Convex ℝ K := convex_kernelBall hM.posSemidef pHat ε
  have hkK : IsCompact K := isCompact_kernelBall hM pHat ε
  have key :
      (⨅ p ∈ K, ⨆ w ∈ kernelDualFeasible, ((kernelNegLagrangian f x p w : ℝ) : EReal)) =
        ⨆ w ∈ kernelDualFeasible, ⨅ p ∈ K, ((kernelNegLagrangian f x p w : ℝ) : EReal) :=
    Sion.minimax' (ne_X := hneK) (cX := hcK) (kX := hkK)
      (cY := convex_kernelDualFeasible)
      (hfy := fun w _ ↦ (continuous_coe_real_ereal.comp
        (continuous_kernelNegLagrangian_left f x w)).lowerSemicontinuous.lowerSemicontinuousOn _)
      (hfy' := fun w _ ↦
        (convexOn_kernelNegLagrangian_left f x K hcK w).quasiconvexOn.monotone_comp
          (g := Real.toEReal) EReal.coe_strictMono.monotone)
      (hfx := fun p _ ↦ (continuous_coe_real_ereal.comp
        (continuous_kernelNegLagrangian_right f x p)).upperSemicontinuous.upperSemicontinuousOn
        _)
      (hfx' := fun p _ ↦
        (concaveOn_kernelNegLagrangian_right f x p).quasiconcaveOn.monotone_comp
          (g := Real.toEReal) EReal.coe_strictMono.monotone)
  have h1 : ((-(droInnerVal f (kernelAmbiguitySet M pHat ε) x) : ℝ) : EReal) ≤
      ⨅ p ∈ K, ⨆ w ∈ kernelDualFeasible, ((kernelNegLagrangian f x p w : ℝ) : EReal) := by
    refine le_iInf₂ fun p hpK ↦ ?_
    by_cases hp_simp : p ∈ probSimplex S
    · have hp_amb : p ∈ kernelAmbiguitySet M pHat ε := ⟨hp_simp, hpK⟩
      rw [iSup_kernelNegLagrangian_of_mem f x hp_amb, EReal.coe_le_coe_iff]
      have hbd : expectedObj f x p ≤ droInnerVal f (kernelAmbiguitySet M pHat ε) x :=
        expectedObj_le_droInnerVal (kernelAmbiguitySet_subset_probSimplex M pHat ε) hp_amb
      linarith
    · rw [iSup_kernelNegLagrangian_of_not_mem_probSimplex f x hp_simp]
      exact le_top
  have h2 : (⨆ w ∈ kernelDualFeasible, ⨅ p ∈ K,
        ((kernelNegLagrangian f x p w : ℝ) : EReal)) ≤
      ((-(kernelDualInnerVal f M pHat ε x) : ℝ) : EReal) := by
    refine iSup₂_le fun w hw ↦ ?_
    let v : S → ℝ := fun k ↦ f x k + w.1 + w.2 k
    let pStar : S → ℝ :=
      if kernelNorm M⁻¹ v = 0 then pHat else pHat + (ε / kernelNorm M⁻¹ v) • (M⁻¹ *ᵥ v)
    have hpStar_mem : pStar ∈ K := by
      dsimp only [K, pStar]
      split_ifs with hv0
      · simp [hε]
      · have hnorm_pos : 0 < kernelNorm M⁻¹ v :=
          lt_of_le_of_ne (kernelNorm_nonneg _ _) (Ne.symm hv0)
        have hdiff : (pHat + (ε / kernelNorm M⁻¹ v) • (M⁻¹ *ᵥ v)) - pHat =
            (ε / kernelNorm M⁻¹ v) • (M⁻¹ *ᵥ v) := by abel
        have hkn_eq : kernelNorm M (M⁻¹ *ᵥ v) = kernelNorm M⁻¹ v := by
          rw [kernelNorm_def, kernelNorm_def, kernelNormSq_def, kernelNormSq_def,
            mulVec_inv_mulVec_cancel hM v, dotProduct_comm]
        rw [Set.mem_ofPred_eq, hdiff, kernelNorm_smul M,
          abs_of_nonneg (div_nonneg hε hnorm_pos.le), hkn_eq]
        have hmul : ε / kernelNorm M⁻¹ v * kernelNorm M⁻¹ v = ε := by
          field_simp [hnorm_pos.ne']
        linarith
    have hL_val : kernelNegLagrangian f x pStar w = -(kernelDualInnerObj f M pHat ε x w) := by
      rw [kernelNegLagrangian_eq_inner f hpHat, kernelDualInnerObj_def]
      dsimp only [pStar]
      split_ifs with hv0
      · have hv_zero : v = 0 := by
          by_contra hvne
          have hpos : 0 < v ⬝ᵥ (M⁻¹ *ᵥ v) := by
            simpa using hM.inv.dotProduct_mulVec_pos hvne
          have hsq0 : v ⬝ᵥ (M⁻¹ *ᵥ v) = 0 := by
            rw [← kernelNormSq_def, ← kernelNorm_sq hM.inv.posSemidef v, hv0]
            ring
          linarith
        have hv_sub : (fun k ↦ f x k + w.1 + w.2 k) = 0 := hv_zero
        simp [hv_sub]
      · have hnorm_pos : 0 < kernelNorm M⁻¹ v :=
          lt_of_le_of_ne (kernelNorm_nonneg _ _) (Ne.symm hv0)
        have hdiff : (pHat + (ε / kernelNorm M⁻¹ v) • (M⁻¹ *ᵥ v)) - pHat =
            (ε / kernelNorm M⁻¹ v) • (M⁻¹ *ᵥ v) := by abel
        change -(∑ k, pHat k * (f x k + w.2 k)) -
            v ⬝ᵥ ((pHat + (ε / kernelNorm M⁻¹ v) • (M⁻¹ *ᵥ v)) - pHat) =
          -(∑ k, pHat k * (f x k + w.2 k) + ε * kernelNorm M⁻¹ v)
        rw [hdiff, dotProduct_smul, smul_eq_mul, ← kernelNormSq_def,
          ← kernelNorm_sq hM.inv.posSemidef v]
        have hprod : ε / kernelNorm M⁻¹ v * kernelNorm M⁻¹ v ^ 2 = ε * kernelNorm M⁻¹ v := by
          field_simp [hnorm_pos.ne']
        rw [hprod]
        ring
    have hdual_le : kernelDualInnerVal f M pHat ε x ≤ kernelDualInnerObj f M pHat ε x w :=
      csInf_le (bddBelow_kernelDualInnerObj f hM hpHat hε x) ⟨w, hw, rfl⟩
    refine (iInf₂_le pStar hpStar_mem).trans ?_
    rw [EReal.coe_le_coe_iff, hL_val]
    linarith
  have hfinal := EReal.coe_le_coe_iff.mp (h1.trans (le_of_eq_of_le key h2))
  linarith

/-- **Full strong duality for kernel-based DRO**: for a positive definite matrix `M`,
`pHat ∈ probSimplex S`, and `0 ≤ ε`,
`droOptVal f X (kernelAmbiguitySet M pHat ε) = kernelDualOptVal f X M pHat ε`. -/
theorem droOptVal_kernelAmbiguitySet_eq_dual {χ S : Type*} [Fintype S] [DecidableEq S]
    (f : χ → S → ℝ) (X : Set χ) {M : Matrix S S ℝ} (hM : M.PosDef) {pHat : S → ℝ}
    (hpHat : pHat ∈ probSimplex S) {ε : ℝ} (hε : 0 ≤ ε) :
    droOptVal f X (kernelAmbiguitySet M pHat ε) = kernelDualOptVal f X M pHat ε := by
  rw [droOptVal_def, kernelDualOptVal_def]
  have heq : ((fun x ↦ droInnerVal f (kernelAmbiguitySet M pHat ε) x) '' X) =
      ((fun x ↦ kernelDualInnerVal f M pHat ε x) '' X) :=
    Set.image_congr fun x _ ↦ droInnerVal_kernelAmbiguitySet_eq_dual f hM hpHat hε x
  rw [heq]
  simp only [kernelDualInnerVal_def]
  exact sInf_sInf_image_eq X (fun _ ↦ kernelDualFeasible)
    (fun x w ↦ kernelDualInnerObj f M pHat ε x w)
    (fun _ _ ↦ kernelDualFeasible_nonempty)
    (fun x _ ↦ bddBelow_kernelDualInnerObj f hM hpHat hε x)

/-- **Inner strong duality for $\ell_2$-norm ambiguity sets**: for `pHat ∈ probSimplex S` and
`0 ≤ ε`, `droInnerVal f (l2AmbiguitySet pHat ε) x = l2DualInnerVal f pHat ε x`. -/
theorem droInnerVal_l2AmbiguitySet_eq_dual {χ S : Type*} [Fintype S] (f : χ → S → ℝ)
    {pHat : S → ℝ} (hpHat : pHat ∈ probSimplex S) {ε : ℝ} (hε : 0 ≤ ε) (x : χ) :
    droInnerVal f (l2AmbiguitySet pHat ε) x = l2DualInnerVal f pHat ε x := by
  classical
  rw [l2AmbiguitySet_eq_kernelAmbiguitySet_one,
    droInnerVal_kernelAmbiguitySet_eq_dual f Matrix.PosDef.one hpHat hε x,
    kernelDualInnerVal_def, l2DualInnerVal_def]
  simp_rw [kernelDualInnerObj_one]

/-- **Full strong duality for $\ell_2$-norm DRO**: for `pHat ∈ probSimplex S` and `0 ≤ ε`,
`droOptVal f X (l2AmbiguitySet pHat ε) = l2DualOptVal f X pHat ε`. -/
theorem droOptVal_l2AmbiguitySet_eq_dual {χ S : Type*} [Fintype S] (f : χ → S → ℝ)
    (X : Set χ) {pHat : S → ℝ} (hpHat : pHat ∈ probSimplex S) {ε : ℝ} (hε : 0 ≤ ε) :
    droOptVal f X (l2AmbiguitySet pHat ε) = l2DualOptVal f X pHat ε := by
  classical
  rw [l2AmbiguitySet_eq_kernelAmbiguitySet_one,
    droOptVal_kernelAmbiguitySet_eq_dual f X Matrix.PosDef.one hpHat hε,
    kernelDualOptVal_def, l2DualOptVal_def]
  simp_rw [kernelDualInnerObj_one]

end KernelAndL2DualReformulation

/-! ### 4. DRO over Time (Algorithm 1) and Concrete `Fin 2` Witnesses -/

section DroOverTimeAndWitnesses

/-- Predicate characterizing an exact DRO-over-Time solution sequence `x : ℕ → Ω → χ`:
at every round `t ≥ 1` and sample `ω`, `x t ω ∈ X` minimizes the worst-case inner expectation
`droInnerVal f (P (t - 1) ω)` over `X`. -/
@[expose]
def IsDroOverTimeSeq {Ω χ S : Type*} [Fintype S] (f : χ → S → ℝ) (X : Set χ)
    (P : ℕ → Ω → Set (S → ℝ)) (x : ℕ → Ω → χ) : Prop :=
  ∀ ω, ∀ t, 1 ≤ t → x t ω ∈ X ∧ IsMinOn (droInnerVal f (P (t - 1) ω)) X (x t ω)

/-- Definitional equation for `IsDroOverTimeSeq`. -/
theorem isDroOverTimeSeq_def {Ω χ S : Type*} [Fintype S] (f : χ → S → ℝ) (X : Set χ)
    (P : ℕ → Ω → Set (S → ℝ)) (x : ℕ → Ω → χ) :
    IsDroOverTimeSeq f X P x =
      (∀ ω, ∀ t, 1 ≤ t → x t ω ∈ X ∧ IsMinOn (droInnerVal f (P (t - 1) ω)) X (x t ω)) := by rfl

@[simp, grind =]
theorem isDroOverTimeSeq_iff {Ω χ S : Type*} [Fintype S] {f : χ → S → ℝ} {X : Set χ}
    {P : ℕ → Ω → Set (S → ℝ)} {x : ℕ → Ω → χ} :
    IsDroOverTimeSeq f X P x ↔
      ∀ ω, ∀ t, 1 ≤ t → x t ω ∈ X ∧ IsMinOn (droInnerVal f (P (t - 1) ω)) X (x t ω) := by rfl

/-- Feasibility of `x t ω` in `X` for every `t ≥ 1` along a DRO-over-Time sequence. -/
theorem IsDroOverTimeSeq.mem {Ω χ S : Type*} [Fintype S] {f : χ → S → ℝ} {X : Set χ}
    {P : ℕ → Ω → Set (S → ℝ)} {x : ℕ → Ω → χ} (h : IsDroOverTimeSeq f X P x)
    (ω : Ω) {t : ℕ} (ht : 1 ≤ t) : x t ω ∈ X :=
  (h ω t ht).1

/-- Optimality of `x t ω` for `droInnerVal f (P (t - 1) ω)` on `X` along a DRO-over-Time sequence.
-/
theorem IsDroOverTimeSeq.isMinOn {Ω χ S : Type*} [Fintype S] {f : χ → S → ℝ} {X : Set χ}
    {P : ℕ → Ω → Set (S → ℝ)} {x : ℕ → Ω → χ} (h : IsDroOverTimeSeq f X P x)
    (ω : Ω) {t : ℕ} (ht : 1 ≤ t) : IsMinOn (droInnerVal f (P (t - 1) ω)) X (x t ω) :=
  (h ω t ht).2

/-- Equivalence between `IsDroOverTimeSeq` for box ambiguity sets and minimizing the LP dual
reformulation `boxDualInnerVal` at each step. -/
theorem isDroOverTimeSeq_box_iff {Ω χ S : Type*} [Fintype S] {f : χ → S → ℝ} {X : Set χ}
    {l u : ℕ → Ω → S → ℝ} {x : ℕ → Ω → χ}
    (hne : ∀ ω t, (boxAmbiguitySet (l t ω) (u t ω)).Nonempty) :
    IsDroOverTimeSeq f X (fun t ω ↦ boxAmbiguitySet (l t ω) (u t ω)) x ↔
      ∀ ω, ∀ t, 1 ≤ t →
        x t ω ∈ X ∧ IsMinOn (boxDualInnerVal f (l (t - 1) ω) (u (t - 1) ω)) X (x t ω) := by
  refine forall₂_congr fun ω t ↦ imp_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have heq : droInnerVal f (boxAmbiguitySet (l (t - 1) ω) (u (t - 1) ω)) =
      boxDualInnerVal f (l (t - 1) ω) (u (t - 1) ω) :=
    funext fun y ↦ droInnerVal_boxAmbiguitySet_eq_dual f (hne ω (t - 1)) y
  rw [heq]

/-- Equivalence between `IsDroOverTimeSeq` for confidence-interval ambiguity sets
`ciAmbiguitySet` and minimizing the dual objective at each step (with `boxDualInnerVal 0 1` at
`t = 1` where `P 0 ω = probSimplex S`, and `boxDualInnerVal (ciLower ...) (ciUpper ...)` for
`t ≥ 2`). -/
theorem isDroOverTimeSeq_ci_iff {Ω χ S : Type*} [Fintype S] {f : χ → S → ℝ} {X : Set χ}
    {pHat : ℕ → Ω → S → ℝ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hpHat : ∀ ω t, 1 ≤ t → pHat t ω ∈ probSimplex S) {x : ℕ → Ω → χ} [Nonempty S] :
    IsDroOverTimeSeq f X (fun t ω ↦ ciAmbiguitySet (pHat t ω) δ t) x ↔
      ∀ ω, ∀ t, 1 ≤ t → x t ω ∈ X ∧
        (if t = 1 then IsMinOn (boxDualInnerVal f 0 (fun _ ↦ 1)) X (x t ω)
         else IsMinOn (boxDualInnerVal f (ciLower (pHat (t - 1) ω) δ (t - 1))
           (ciUpper (pHat (t - 1) ω) δ (t - 1))) X (x t ω)) := by
  refine forall₂_congr fun ω t ↦ imp_congr_right fun ht ↦ and_congr_right fun _ ↦ ?_
  split_ifs with ht1
  · subst ht1
    have hbox0 : boxAmbiguitySet (0 : S → ℝ) (fun _ ↦ 1) = probSimplex S := by
      ext p
      simp only [mem_boxAmbiguitySet_iff, Pi.zero_apply, and_iff_left_iff_imp]
      exact fun hp s ↦ ⟨hp.1 s, probSimplex_le_one hp s⟩
    have heq : droInnerVal f (ciAmbiguitySet (pHat 0 ω) δ 0) =
        boxDualInnerVal f (0 : S → ℝ) (fun _ ↦ 1) := by
      ext y
      rw [ciAmbiguitySet_zero, ← hbox0]
      exact droInnerVal_boxAmbiguitySet_eq_dual f (hbox0.symm ▸ probSimplex_nonempty) y
    rw [heq]
  · have ht_sub : 1 ≤ t - 1 := by omega
    have heq : droInnerVal f (ciAmbiguitySet (pHat (t - 1) ω) δ (t - 1)) =
        boxDualInnerVal f (ciLower (pHat (t - 1) ω) δ (t - 1))
          (ciUpper (pHat (t - 1) ω) δ (t - 1)) :=
      funext fun y ↦ droInnerVal_ciAmbiguitySet_eq_dual f (hpHat ω (t - 1) ht_sub) hδ0 hδ1
        ht_sub y
    rw [heq]

/-- Equivalence between `IsDroOverTimeSeq` for kernel-based ambiguity sets and minimizing
`kernelDualInnerVal` at each step. -/
theorem isDroOverTimeSeq_kernel_iff {Ω χ S : Type*} [Fintype S] [DecidableEq S]
    {f : χ → S → ℝ} {X : Set χ} {M : Matrix S S ℝ} (hM : M.PosDef)
    {pHat : ℕ → Ω → S → ℝ} {ε : ℕ → Ω → ℝ} {x : ℕ → Ω → χ}
    (hpHat : ∀ ω t, pHat t ω ∈ probSimplex S) (hε : ∀ ω t, 0 ≤ ε t ω) :
    IsDroOverTimeSeq f X (fun t ω ↦ kernelAmbiguitySet M (pHat t ω) (ε t ω)) x ↔
      ∀ ω, ∀ t, 1 ≤ t →
        x t ω ∈ X ∧ IsMinOn (kernelDualInnerVal f M (pHat (t - 1) ω) (ε (t - 1) ω)) X (x t ω) := by
  refine forall₂_congr fun ω t ↦ imp_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have heq : droInnerVal f (kernelAmbiguitySet M (pHat (t - 1) ω) (ε (t - 1) ω)) =
      kernelDualInnerVal f M (pHat (t - 1) ω) (ε (t - 1) ω) :=
    funext fun y ↦ droInnerVal_kernelAmbiguitySet_eq_dual f hM (hpHat ω _) (hε ω _) y
  rw [heq]

/-- Equivalence between `IsDroOverTimeSeq` for $\ell_2$-norm ambiguity sets and minimizing
`l2DualInnerVal` at each step. -/
theorem isDroOverTimeSeq_l2_iff {Ω χ S : Type*} [Fintype S]
    {f : χ → S → ℝ} {X : Set χ} {pHat : ℕ → Ω → S → ℝ} {ε : ℕ → Ω → ℝ} {x : ℕ → Ω → χ}
    (hpHat : ∀ ω t, pHat t ω ∈ probSimplex S) (hε : ∀ ω t, 0 ≤ ε t ω) :
    IsDroOverTimeSeq f X (fun t ω ↦ l2AmbiguitySet (pHat t ω) (ε t ω)) x ↔
      ∀ ω, ∀ t, 1 ≤ t →
        x t ω ∈ X ∧ IsMinOn (l2DualInnerVal f (pHat (t - 1) ω) (ε (t - 1) ω)) X (x t ω) := by
  refine forall₂_congr fun ω t ↦ imp_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have heq : droInnerVal f (l2AmbiguitySet (pHat (t - 1) ω) (ε (t - 1) ω)) =
      l2DualInnerVal f (pHat (t - 1) ω) (ε (t - 1) ω) :=
    funext fun y ↦ droInnerVal_l2AmbiguitySet_eq_dual f (hpHat ω _) (hε ω _) y
  rw [heq]

/-- Joint minimizers `(x t ω, w t ω)` of the confidence-interval LP dual reformulation produce a
valid `IsDroOverTimeSeq`. -/
theorem isDroOverTimeSeq_of_boxDual_minimizers {Ω χ S : Type*} [Fintype S]
    {f : χ → S → ℝ} {X : Set χ} {l u : ℕ → Ω → S → ℝ}
    (hne : ∀ ω t, (boxAmbiguitySet (l t ω) (u t ω)).Nonempty)
    {x : ℕ → Ω → χ} {w : ℕ → Ω → ℝ × (S → ℝ) × (S → ℝ)}
    (hx : ∀ ω t, 1 ≤ t → x t ω ∈ X)
    (hw : ∀ ω t, 1 ≤ t → w t ω ∈ boxDualInnerFeasible f (x t ω))
    (hmin : ∀ ω t, 1 ≤ t → ∀ y ∈ X, ∀ v ∈ boxDualInnerFeasible f y,
      boxDualInnerObj (l (t - 1) ω) (u (t - 1) ω) (w t ω) ≤
        boxDualInnerObj (l (t - 1) ω) (u (t - 1) ω) v) :
    IsDroOverTimeSeq f X (fun t ω ↦ boxAmbiguitySet (l t ω) (u t ω)) x := by
  rw [isDroOverTimeSeq_box_iff hne]
  intro ω t ht
  refine ⟨hx ω t ht, fun y hy ↦ ?_⟩
  change boxDualInnerVal f (l (t - 1) ω) (u (t - 1) ω) (x t ω) ≤
    boxDualInnerVal f (l (t - 1) ω) (u (t - 1) ω) y
  have h1 : boxDualInnerVal f (l (t - 1) ω) (u (t - 1) ω) (x t ω) ≤
      boxDualInnerObj (l (t - 1) ω) (u (t - 1) ω) (w t ω) :=
    csInf_le (bddBelow_boxDualInnerObj f (hne ω (t - 1)) (x t ω)) ⟨w t ω, hw ω t ht, rfl⟩
  have h2 : boxDualInnerObj (l (t - 1) ω) (u (t - 1) ω) (w t ω) ≤
      boxDualInnerVal f (l (t - 1) ω) (u (t - 1) ω) y := by
    rw [boxDualInnerVal_def]
    refine le_csInf ((boxDualInnerFeasible_nonempty f y).image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hmin ω t ht y hy v hv
  exact h1.trans h2

/-- Joint minimizers `(x t ω, w t ω)` of the kernel dual reformulation produce a valid
`IsDroOverTimeSeq`. -/
theorem isDroOverTimeSeq_of_kernelDual_minimizers {Ω χ S : Type*} [Fintype S] [DecidableEq S]
    {f : χ → S → ℝ} {X : Set χ} {M : Matrix S S ℝ} (hM : M.PosDef)
    {pHat : ℕ → Ω → S → ℝ} {ε : ℕ → Ω → ℝ}
    (hpHat : ∀ ω t, pHat t ω ∈ probSimplex S) (hε : ∀ ω t, 0 ≤ ε t ω)
    {x : ℕ → Ω → χ} {w : ℕ → Ω → ℝ × (S → ℝ)}
    (hx : ∀ ω t, 1 ≤ t → x t ω ∈ X)
    (hw : ∀ ω t, 1 ≤ t → w t ω ∈ kernelDualFeasible)
    (hmin : ∀ ω t, 1 ≤ t → ∀ y ∈ X, ∀ v ∈ kernelDualFeasible,
      kernelDualInnerObj f M (pHat (t - 1) ω) (ε (t - 1) ω) (x t ω) (w t ω) ≤
        kernelDualInnerObj f M (pHat (t - 1) ω) (ε (t - 1) ω) y v) :
    IsDroOverTimeSeq f X (fun t ω ↦ kernelAmbiguitySet M (pHat t ω) (ε t ω)) x := by
  rw [isDroOverTimeSeq_kernel_iff hM hpHat hε]
  intro ω t ht
  refine ⟨hx ω t ht, fun y hy ↦ ?_⟩
  change kernelDualInnerVal f M (pHat (t - 1) ω) (ε (t - 1) ω) (x t ω) ≤
    kernelDualInnerVal f M (pHat (t - 1) ω) (ε (t - 1) ω) y
  have h1 : kernelDualInnerVal f M (pHat (t - 1) ω) (ε (t - 1) ω) (x t ω) ≤
      kernelDualInnerObj f M (pHat (t - 1) ω) (ε (t - 1) ω) (x t ω) (w t ω) :=
    csInf_le (bddBelow_kernelDualInnerObj f hM (hpHat ω _) (hε ω _) (x t ω))
      ⟨w t ω, hw ω t ht, rfl⟩
  have h2 : kernelDualInnerObj f M (pHat (t - 1) ω) (ε (t - 1) ω) (x t ω) (w t ω) ≤
      kernelDualInnerVal f M (pHat (t - 1) ω) (ε (t - 1) ω) y := by
    rw [kernelDualInnerVal_def]
    refine le_csInf (kernelDualFeasible_nonempty.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact hmin ω t ht y hy v hv
  exact h1.trans h2

/-- Non-identity positive definite `2 × 2` symmetric matrix on `Fin 2` with diagonal `2` and
off-diagonal `1`. -/
def fin2NonDiagKernel : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1

@[simp, grind =]
theorem fin2NonDiagKernel_apply (i j : Fin 2) :
    fin2NonDiagKernel i j = if i = j then (2 : ℝ) else 1 := by rfl

/-- The matrix `fin2NonDiagKernel` is positive definite. -/
theorem posDef_fin2NonDiagKernel : fin2NonDiagKernel.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [fin2NonDiagKernel]
  · have hcalc : star x ⬝ᵥ (fin2NonDiagKernel *ᵥ x) =
        (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, fin2NonDiagKernel]
      ring
    rw [hcalc]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
    rcases hne with h0 | h1
    · positivity
    · positivity

private lemma droInnerVal_fin2_mid {P : Set (Fin 2 → ℝ)} (hP : P ⊆ probSimplex (Fin 2))
    (hpMid : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ P) :
    let f : ℝ → Fin 2 → ℝ := fun x k ↦ if k = 0 then x else 1 - x
    droInnerVal f P (1 / 2) = 1 / 2 := by
  intro f
  rw [droInnerVal_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨![1 / 2, 1 / 2], hpMid, rfl⟩⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    simp only [expectedObj_def, Fin.sum_univ_two, f]
    have hsum := (hP hp).2
    rw [Fin.sum_univ_two] at hsum
    norm_num
    linarith
  · calc (1 / 2 : ℝ) = expectedObj f (1 / 2) ![1 / 2, 1 / 2] := by
          norm_num [expectedObj_def, Fin.sum_univ_two, f]
      _ ≤ sSup ((fun p ↦ expectedObj f (1 / 2) p) '' P) :=
          le_csSup (bddAbove_expectedObj_of_subset _ hP) ⟨![1 / 2, 1 / 2], hpMid, rfl⟩

private lemma droOptVal_fin2_eq_half {P : Set (Fin 2 → ℝ)} (hP : P ⊆ probSimplex (Fin 2))
    (hpMid : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ P) :
    let f : ℝ → Fin 2 → ℝ := fun x k ↦ if k = 0 then x else 1 - x
    droOptVal f (Set.Icc (0 : ℝ) 1) P = 1 / 2 := by
  intro f
  have hmid_exp : ∀ x, expectedObj f x ![1 / 2, 1 / 2] = 1 / 2 := fun x ↦ by
    simp only [expectedObj_def, Fin.sum_univ_two, f, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    ring
  have hlb : 1 / 2 ≤ droOptVal f (Set.Icc (0 : ℝ) 1) P := by
    rw [droOptVal_def]
    refine le_csInf ⟨_, ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
    rintro _ ⟨x, _, rfl⟩
    calc (1 / 2 : ℝ) = expectedObj f x ![1 / 2, 1 / 2] := (hmid_exp x).symm
      _ ≤ droInnerVal f P x := expectedObj_le_droInnerVal hP hpMid
  have hub : droOptVal f (Set.Icc (0 : ℝ) 1) P ≤ 1 / 2 := by
    rw [droOptVal_def]
    have hbdd : BddBelow ((fun x ↦ droInnerVal f P x) '' Set.Icc (0 : ℝ) 1) := by
      refine ⟨1 / 2, ?_⟩
      rintro _ ⟨x, _, rfl⟩
      calc (1 / 2 : ℝ) = expectedObj f x ![1 / 2, 1 / 2] := (hmid_exp x).symm
        _ ≤ droInnerVal f P x := expectedObj_le_droInnerVal hP hpMid
    exact (csInf_le hbdd ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, rfl⟩).trans_eq
      (droInnerVal_fin2_mid hP hpMid)
  exact le_antisymm hub hlb

/-- Concrete `Fin 2` non-vacuity check for the confidence-interval LP dual reformulation:
with `f x = ![x, 1 - x]`, `X = [0, 1]`, `l = ![1/4, 1/4]`, and `u = ![3/4, 3/4]`, both the primal
DRO value and the dual value equal `1 / 2`. -/
theorem exists_boxDual_strong_duality_fin_two :
    let f : ℝ → Fin 2 → ℝ := fun x k ↦ if k = 0 then x else 1 - x
    let X : Set ℝ := Set.Icc (0 : ℝ) 1
    let l : Fin 2 → ℝ := ![1 / 4, 1 / 4]
    let u : Fin 2 → ℝ := ![3 / 4, 3 / 4]
    droOptVal f X (boxAmbiguitySet l u) = 1 / 2 ∧ boxDualOptVal f X l u = 1 / 2 := by
  intro f X l u
  have hpMid : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ boxAmbiguitySet l u := by
    refine ⟨⟨fun k ↦ by fin_cases k <;> norm_num, ?_⟩, fun k ↦ ?_⟩
    · norm_num [Fin.sum_univ_two]
    · fin_cases k <;> norm_num [l, u]
  have hdro := droOptVal_fin2_eq_half (boxAmbiguitySet_subset_probSimplex l u) hpMid
  exact ⟨hdro, (droOptVal_boxAmbiguitySet_eq_dual f X ⟨_, hpMid⟩).symm.trans hdro⟩

/-- Concrete `Fin 2` inner strong-duality check on the non-identity positive-definite kernel matrix
`fin2NonDiagKernel` with `x = 1`, `pHat = ![1/2, 1/2]`, and `ε = 1/2`, where the dual norm
`kernelNorm fin2NonDiagKernel⁻¹` is active and equals `√(1/2)`. -/
theorem exists_kernelDual_inner_strong_duality_fin_two :
    let f : ℝ → Fin 2 → ℝ := fun x k ↦ if k = 0 then x else 1 - x
    let pHat : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    droInnerVal f (kernelAmbiguitySet fin2NonDiagKernel pHat (1 / 2)) 1 =
        1 / 2 + 1 / (2 * Real.sqrt 2) ∧
      kernelDualInnerVal f fin2NonDiagKernel pHat (1 / 2) 1 =
        1 / 2 + 1 / (2 * Real.sqrt 2) := by
  intro f pHat
  have hpHat : pHat ∈ probSimplex (Fin 2) := by
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [pHat], ?_⟩
    norm_num [pHat, Fin.sum_univ_two]
  have hM := posDef_fin2NonDiagKernel
  let d : ℝ := 1 / (2 * Real.sqrt 2)
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hd_sq : d ^ 2 = 1 / 8 := by
    dsimp only [d]
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hd_lt : d < 1 / 2 := by
    have hsqrt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    dsimp only [d]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let pStar : Fin 2 → ℝ := ![1 / 2 + d, 1 / 2 - d]
  have hpStar_mem : pStar ∈ kernelAmbiguitySet fin2NonDiagKernel pHat (1 / 2) := by
    refine ⟨⟨fun k ↦ by fin_cases k <;> simp [pStar] <;> linarith, ?_⟩, ?_⟩
    · simp only [pStar, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · rw [kernelNorm_def]
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have hq : kernelNormSq fin2NonDiagKernel (pStar - pHat) = 2 * d ^ 2 := by
        simp [kernelNormSq_def, dotProduct, mulVec, Fin.sum_univ_two, pStar, pHat,
          fin2NonDiagKernel]
        ring
      rw [hq, hd_sq]
      norm_num
  have hpStar_val : expectedObj f 1 pStar = 1 / 2 + d := by
    simp [expectedObj_def, f, pStar]
  let wStar : ℝ × (Fin 2 → ℝ) := (-1 / 2, 0)
  have hwStar_mem : wStar ∈ kernelDualFeasible := fun _ ↦ le_rfl
  have hwStar_val : kernelDualInnerObj f fin2NonDiagKernel pHat (1 / 2) 1 wStar = 1 / 2 + d := by
    let v : Fin 2 → ℝ := fun k ↦ f 1 k + wStar.1 + wStar.2 k
    have hv : v = ![1 / 2, -(1 / 2)] := by
      ext k; fin_cases k <;> norm_num [v, f, wStar]
    have hinv_v : fin2NonDiagKernel⁻¹ *ᵥ v = ![1 / 2, -(1 / 2)] := by
      apply mulVec_injective_of_isUnit hM.isUnit
      rw [mulVec_inv_mulVec_cancel hM v, hv]
      ext k
      fin_cases k <;>
        simp only [mulVec, dotProduct, Fin.sum_univ_two, fin2NonDiagKernel, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        norm_num
    have hkn : kernelNorm fin2NonDiagKernel⁻¹ v = 1 / Real.sqrt 2 := by
      rw [kernelNorm_def, kernelNormSq_def, hinv_v, hv]
      have hdot : ![(1 / 2 : ℝ), -(1 / 2)] ⬝ᵥ ![(1 / 2 : ℝ), -(1 / 2)] = 1 / 2 := by
        norm_num [dotProduct, Fin.sum_univ_two]
      rw [hdot, Real.sqrt_div (by norm_num), Real.sqrt_one]
    rw [kernelDualInnerObj_def]
    change ∑ k, pHat k * (f 1 k + wStar.2 k) + 1 / 2 * kernelNorm fin2NonDiagKernel⁻¹ v = 1 / 2 + d
    rw [hkn]
    have hsum : ∑ k, pHat k * (f 1 k + wStar.2 k) = 1 / 2 := by
      norm_num [Fin.sum_univ_two, pHat, f, wStar]
    rw [hsum]
    dsimp only [d]
    ring
  have hle_primal :
      1 / 2 + d ≤ droInnerVal f (kernelAmbiguitySet fin2NonDiagKernel pHat (1 / 2)) 1 :=
    hpStar_val ▸
      expectedObj_le_droInnerVal (kernelAmbiguitySet_subset_probSimplex _ _ _) hpStar_mem
  have hle_dual : kernelDualInnerVal f fin2NonDiagKernel pHat (1 / 2) 1 ≤ 1 / 2 + d :=
    hwStar_val ▸ csInf_le (bddBelow_kernelDualInnerObj f hM hpHat (ε := 1 / 2) (by norm_num) 1)
      ⟨wStar, hwStar_mem, rfl⟩
  have hstrong := droInnerVal_kernelAmbiguitySet_eq_dual f hM hpHat (ε := 1 / 2) (by norm_num) 1
  have hval : droInnerVal f (kernelAmbiguitySet fin2NonDiagKernel pHat (1 / 2)) 1 = 1 / 2 + d :=
    le_antisymm (hstrong.symm ▸ hle_dual) hle_primal
  exact ⟨hval, hstrong.symm.trans hval⟩

/-- Concrete `Fin 2` full strong-duality check on `fin2NonDiagKernel`:
with `f x = ![x, 1 - x]`, `X = [0, 1]`, `pHat = ![1/2, 1/2]`, and `ε = 1/2`, both `droOptVal`
and `kernelDualOptVal` equal `1 / 2`. -/
theorem exists_kernelDual_strong_duality_fin_two :
    let f : ℝ → Fin 2 → ℝ := fun x k ↦ if k = 0 then x else 1 - x
    let X : Set ℝ := Set.Icc (0 : ℝ) 1
    let pHat : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    droOptVal f X (kernelAmbiguitySet fin2NonDiagKernel pHat (1 / 2)) = 1 / 2 ∧
      kernelDualOptVal f X fin2NonDiagKernel pHat (1 / 2) = 1 / 2 := by
  intro f X pHat
  have hpHat : pHat ∈ probSimplex (Fin 2) := by
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [pHat], ?_⟩
    norm_num [pHat, Fin.sum_univ_two]
  have hpHat_mem : pHat ∈ kernelAmbiguitySet fin2NonDiagKernel pHat (1 / 2) :=
    center_mem_kernelAmbiguitySet _ hpHat (by norm_num)
  have hdro := droOptVal_fin2_eq_half (kernelAmbiguitySet_subset_probSimplex _ _ _) hpHat_mem
  exact ⟨hdro,
    (droOptVal_kernelAmbiguitySet_eq_dual f X posDef_fin2NonDiagKernel hpHat
      (ε := 1 / 2) (by norm_num)).symm.trans hdro⟩

/-- Concrete `Fin 2` witness of an `IsDroOverTimeSeq` under time-varying kernel ambiguity sets. -/
theorem exists_isDroOverTimeSeq_fin_two :
    ∃ (f : ℝ → Fin 2 → ℝ) (X : Set ℝ) (P : ℕ → Unit → Set (Fin 2 → ℝ)) (x : ℕ → Unit → ℝ),
      IsDroOverTimeSeq f X P x := by
  let f : ℝ → Fin 2 → ℝ := fun x k ↦ if k = 0 then x else 1 - x
  let X : Set ℝ := Set.Icc (0 : ℝ) 1
  let pHat : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let P : ℕ → Unit → Set (Fin 2 → ℝ) :=
    fun t _ ↦ kernelAmbiguitySet fin2NonDiagKernel pHat (1 / (t + 1 : ℝ))
  let x : ℕ → Unit → ℝ := fun _ _ ↦ 1 / 2
  refine ⟨f, X, P, x, fun ω t _ ↦ ⟨⟨by norm_num, by norm_num⟩, fun y _ ↦ ?_⟩⟩
  have hpHat_mem : pHat ∈ P (t - 1) ω := by
    refine ⟨⟨fun k ↦ by fin_cases k <;> norm_num [pHat], ?_⟩, ?_⟩
    · norm_num [pHat, Fin.sum_univ_two]
    · simp only [sub_self, kernelNorm_zero]
      positivity
  have h12 := droInnerVal_fin2_mid (kernelAmbiguitySet_subset_probSimplex _ _ _) hpHat_mem
  have hy : 1 / 2 ≤ droInnerVal f (P (t - 1) ω) y := by
    have hexp : expectedObj f y pHat = 1 / 2 := by
      simp only [expectedObj_def, Fin.sum_univ_two, f, pHat, Matrix.cons_val_zero,
        Matrix.cons_val_one, ↓reduceIte, Fin.isValue, Fin.reduceEq]
      ring
    calc (1 / 2 : ℝ) = expectedObj f y pHat := hexp.symm
      _ ≤ droInnerVal f (P (t - 1) ω) y :=
          expectedObj_le_droInnerVal (kernelAmbiguitySet_subset_probSimplex _ _ _) hpHat_mem
  change droInnerVal f (P (t - 1) ω) (1 / 2) ≤ droInnerVal f (P (t - 1) ω) y
  rw [h12]
  exact hy

end DroOverTimeAndWitnesses

end Papers.arxiv_2304_05377

end
