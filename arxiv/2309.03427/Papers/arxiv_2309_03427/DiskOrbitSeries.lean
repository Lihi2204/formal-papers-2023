module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Marcos R. do Carmo, Marcos S.
   Ferreira, "On the invariant subspace problem via universal Toeplitz operators on the Hardy
   space $H^{2}(\\mathbb{D}^{2})$", arXiv:2309.03427v1, https://arxiv.org/abs/2309.03427v1, DOI:
   https://doi.org/10.1007/s00574-024-00386-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03427.DiskInnerReducibility

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness

/-!
# 1D Hardy-Space Orbit Series on $\ell^1$, $\ell^2$ Divergence, and Cyclic Obstructions

This module develops the 1D Hardy-space orbit series operator on $\ell^1(\mathbb{N}; \mathbb{C})$,
the $\ell^2$ divergence counterexample, cyclic-vector obstructions, and dense non-closed range
properties of $I \pm S^*$ underlying Section 4 of João Marcos R. do Carmo and Marcos S. Ferreira,
*On the invariant subspace problem via universal Toeplitz operators on the Hardy space
$H^2(\mathbb{D}^2)$* (`arXiv:2309.03427`, `main.tex`), proved under
standard Lean axioms:

1. **Orbit series operator on $\ell^1(\mathbb{N}; \mathbb{C})$ and $\ell^2$ divergence**:
   construction of `diskOrbitSeriesCLM` summing `∑' i, β_i ((T_φ)†)^i g` for `β ∈ ℓ¹`, together
   with an explicit `ℓ²` divergence witness (`diskDivergentSeq`, `diskDivergentVec`) for
   `(TauCeti.hardyShift)†`.
2. **Cyclic-vector existence and $\ell^1$ obstruction**: existence of cyclic vectors for
   `(TauCeti.toeplitz φ)†` when `φ` is a non-constant inner multiplier, and proof that no nonzero
   `ℓ¹` orbit series of a cyclic vector can belong to a proper closed invariant subspace.
3. **Dense non-closed range of $I \pm S^*$**: density and non-closedness of the ranges of
   `I - (TauCeti.hardyShift)†` and `I + (TauCeti.hardyShift)†` on `TauCeti.HardySpace`.

## Main declarations

- `Papers.«arxiv-2309.03427».diskOrbitSeriesCLM`,
  `Papers.«arxiv-2309.03427».diskOrbitSeriesCLM_def`,
  `Papers.«arxiv-2309.03427».hasSum_diskOrbitSeries`,
  `Papers.«arxiv-2309.03427».diskOrbitSeriesCLM_single`,
  `Papers.«arxiv-2309.03427».norm_diskOrbitSeriesCLM_le`,
  `Papers.«arxiv-2309.03427».diskOrbitSeriesCLM_mem_closedCyclicSubspace`
- `Papers.«arxiv-2309.03427».diskDivergentSeq`,
  `Papers.«arxiv-2309.03427».diskDivergentSeq_def`,
  `Papers.«arxiv-2309.03427».diskDivergentVec`,
  `Papers.«arxiv-2309.03427».diskDivergentVec_def`,
  `Papers.«arxiv-2309.03427».not_summable_diskDivergentSeq_adjoint_hardyShift_pow`
- `Papers.«arxiv-2309.03427».exists_closedCyclicSubspace_adjoint_toeplitz_eq_top`,
  `Papers.«arxiv-2309.03427».diskOrbitSeriesCLM_mem_proper_invariant_eq_zero`
- `Papers.«arxiv-2309.03427».dense_range_id_sub_adjoint_hardyShift`,
  `Papers.«arxiv-2309.03427».not_isClosed_range_id_sub_adjoint_hardyShift`,
  `Papers.«arxiv-2309.03427».dense_range_id_add_adjoint_hardyShift`,
  `Papers.«arxiv-2309.03427».not_isClosed_range_id_add_adjoint_hardyShift`

## Source correspondence

- `main.tex` (`arXiv:2309.03427`):
  - Section 4, Lemma 15 and Theorems 16–17 1D orbit operator (lines 301–342):
    `diskOrbitSeriesCLM`, `not_summable_diskDivergentSeq_adjoint_hardyShift_pow`,
    `exists_closedCyclicSubspace_adjoint_toeplitz_eq_top`,
    `diskOrbitSeriesCLM_mem_proper_invariant_eq_zero`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule TopologicalSpace Topology
open scoped ENNReal InnerProduct InnerProductSpace NNReal

namespace Papers.arxiv_2309_03427

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT
private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma adjoint_pow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (n : ℕ) : (T ^ n)† = (T†) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  | succ k ih =>
    rw [pow_succ', pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.adjoint_comp, ih]

private lemma norm_pow_apply_le_of_norm_le_one {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℂ H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (i : ℕ) (x : H) : ‖(T ^ i) x‖ ≤ ‖x‖ := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (T.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hT).trans ih)

private lemma eq_top_of_orthogonal_eq_bot {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {M : Submodule ℂ H} [CompleteSpace M]
    (h : Mᗮ = ⊥) : M = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal M, h]
  exact eq_top_iff.mpr fun _ _ _ hy ↦ by rw [(Submodule.mem_bot ℂ).mp hy, inner_zero_left]

private lemma const_mem_hardyMultiplierAlgebra (c : ℂ) :
    Lp.const ∞ μT c ∈ TauCeti.hardyMultiplierAlgebra := by
  have heq : Lp.const ∞ μT c = algebraMap ℂ LinfT c := by
    rw [Lp.algebraMap_eq_const, Algebra.algebraMap_self_apply]
  rw [heq]
  exact Subalgebra.algebraMap_mem TauCeti.hardyMultiplierAlgebra c

private lemma diskFunction_toeplitz_const (c : ℂ) (z : ℂ) :
    (TauCeti.toeplitz (Lp.const ∞ μT c) (TauCeti.hardyBasis 0)).diskFunction z = c := by
  rw [TauCeti.toeplitz_const, smul_apply, ContinuousLinearMap.id_apply,
    TauCeti.HardySpace.diskFunction_smul, TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero,
    mul_one]

/-! ### 3. Orbit Series on `ℓ¹`, `ℓ²` Divergence, and Cyclic Obstruction -/

section OrbitSeries

private lemma summable_norm_orbitSeries
    (φ : LinfT) (hφ : ‖φ‖ ≤ 1) (g : TauCeti.HardySpace) (β : lp (fun _ : ℕ ↦ ℂ) 1) :
    Summable (fun i : ℕ ↦ ‖(β i : ℂ) • (((TauCeti.toeplitz φ)†) ^ i) g‖) := by
  have hβ : Summable (fun i : ℕ ↦ ‖β i‖) := by
    simpa using (lp.hasSum_norm (by norm_num : 0 < (1 : ℝ≥0∞).toReal) β).summable
  have hT_le : ‖(TauCeti.toeplitz φ)†‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map, TauCeti.norm_toeplitz]; exact hφ
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (hβ.mul_right ‖g‖)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_pow_apply_le_of_norm_le_one hT_le i g) (norm_nonneg _)

private def diskOrbitSeriesLM (φ : LinfT) (hφ : ‖φ‖ ≤ 1) (g : TauCeti.HardySpace) :
    lp (fun _ : ℕ ↦ ℂ) 1 →ₗ[ℂ] TauCeti.HardySpace where
  toFun β := ∑' i : ℕ, (β i : ℂ) • (((TauCeti.toeplitz φ)†) ^ i) g
  map_add' β₁ β₂ := by
    simp only [lp.coeFn_add, Pi.add_apply, add_smul]
    exact (summable_norm_orbitSeries φ hφ g β₁).of_norm.tsum_add
      (summable_norm_orbitSeries φ hφ g β₂).of_norm
  map_smul' c β := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
    exact (((summable_norm_orbitSeries φ hφ g β).of_norm).hasSum.const_smul c).tsum_eq

/-- The bounded linear orbit series operator `J_{g,φ} : ℓ¹(ℕ; ℂ) →L[ℂ] TauCeti.HardySpace`
associated to a contractive symbol `φ` (`‖φ‖ ≤ 1`) and vector `g`, mapping `β` to
`∑' i : ℕ, β_i • ((T_φ)†)^i g`. -/
def diskOrbitSeriesCLM (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (hφ : ‖φ‖ ≤ 1)
    (g : TauCeti.HardySpace) : lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] TauCeti.HardySpace :=
  (diskOrbitSeriesLM φ hφ g).mkContinuous ‖g‖ fun β ↦ by
    have hsn := summable_norm_orbitSeries φ hφ g β
    have hβ_has := lp.hasSum_norm (by norm_num : 0 < (1 : ℝ≥0∞).toReal) β
    simp only [ENNReal.toReal_one, Real.rpow_one] at hβ_has
    have hT_le : ‖(TauCeti.toeplitz φ)†‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map, TauCeti.norm_toeplitz]; exact hφ
    calc ‖diskOrbitSeriesLM φ hφ g β‖
        ≤ ∑' i : ℕ, ‖(β i : ℂ) • (((TauCeti.toeplitz φ)†) ^ i) g‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' i : ℕ, ‖β i‖ * ‖g‖ := hsn.tsum_le_tsum (fun i ↦ by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (norm_pow_apply_le_of_norm_le_one hT_le i g)
            (norm_nonneg _)) (hβ_has.summable.mul_right ‖g‖)
      _ = (∑' i : ℕ, ‖β i‖) * ‖g‖ := tsum_mul_right
      _ = ‖g‖ * ‖β‖ := by rw [hβ_has.tsum_eq, mul_comm]

/-- Explicit `tsum` formula for `diskOrbitSeriesCLM`. -/
theorem diskOrbitSeriesCLM_def (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (hφ : ‖φ‖ ≤ 1)
    (g : TauCeti.HardySpace) (β : lp (fun _ : ℕ ↦ ℂ) 1) :
    diskOrbitSeriesCLM φ hφ g β =
      ∑' i : ℕ, (β i : ℂ) • (((TauCeti.toeplitz φ)†) ^ i) g := by rfl

/-- Unconditional convergence of the backward-Toeplitz orbit series to `diskOrbitSeriesCLM`. -/
theorem hasSum_diskOrbitSeries (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (hφ : ‖φ‖ ≤ 1)
    (g : TauCeti.HardySpace) (β : lp (fun _ : ℕ ↦ ℂ) 1) :
    HasSum (fun i : ℕ ↦ (β i : ℂ) • (((TauCeti.toeplitz φ)†) ^ i) g)
      (diskOrbitSeriesCLM φ hφ g β) :=
  (summable_norm_orbitSeries φ hφ g β).of_norm.hasSum

/-- Evaluation of `diskOrbitSeriesCLM` on a standard basis sequence `lp.single 1 i c`. -/
@[simp, grind =] theorem diskOrbitSeriesCLM_single
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (hφ : ‖φ‖ ≤ 1)
    (g : TauCeti.HardySpace) (i : ℕ) (c : ℂ) :
    diskOrbitSeriesCLM φ hφ g (lp.single 1 i c) = c • (((TauCeti.toeplitz φ)†) ^ i) g := by
  rw [diskOrbitSeriesCLM_def, tsum_eq_single i fun j hj ↦ by
    rw [lp.single_apply, Pi.single_eq_of_ne hj, zero_smul]]
  rw [lp.single_apply, Pi.single_eq_same]

/-- Operator norm bound `‖J_{g,φ}‖ ≤ ‖g‖` on `ℓ¹(ℕ; ℂ)`. -/
theorem norm_diskOrbitSeriesCLM_le (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (hφ : ‖φ‖ ≤ 1)
    (g : TauCeti.HardySpace) :
    ‖diskOrbitSeriesCLM φ hφ g‖ ≤ ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _

/-- Every `ℓ¹` orbit series `diskOrbitSeriesCLM φ hφ g β` belongs to the closed cyclic subspace of
`g` under `(TauCeti.toeplitz φ)†`. -/
theorem diskOrbitSeriesCLM_mem_closedCyclicSubspace
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (hφ : ‖φ‖ ≤ 1)
    (g : TauCeti.HardySpace) (β : lp (fun _ : ℕ ↦ ℂ) 1) :
    diskOrbitSeriesCLM φ hφ g β ∈
      ContinuousLinearMap.closedCyclicSubspace ((TauCeti.toeplitz φ)†) g := by
  refine (ContinuousLinearMap.isClosedInvariantSubspace_closedCyclicSubspace _ g).1.mem_of_tendsto
    (hasSum_diskOrbitSeries φ hφ g β).tendsto_sum_nat (Eventually.of_forall fun _ ↦ ?_)
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (β i)
    (ContinuousLinearMap.pow_mem_closedCyclicSubspace _ g i)

private lemma memℓp_rpow_neg_three_fourths :
    Memℓp (fun i : ℕ ↦ ((((i : ℝ) + 1) ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ)) 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real]
  have hp : Summable (fun k : ℕ ↦ (k : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hp1 : Summable (fun i : ℕ ↦ ((i : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hp
  refine hp1.congr fun i ↦ ?_
  have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.rpow_natCast,
    ← Real.rpow_mul hpos.le]
  congr 1; norm_num

/-- Explicit `ℓ²(ℕ; ℂ)` sequence `i ↦ (i + 1)^(-3/4)` witnessing divergence of the `ℓ²` backward
shift orbit series. -/
def diskDivergentSeq : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun i ↦ ((((i : ℝ) + 1) ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ), memℓp_rpow_neg_three_fourths⟩

/-- Explicit coordinate formula for `diskDivergentSeq`. -/
theorem diskDivergentSeq_def (i : ℕ) :
    diskDivergentSeq i = ((((i : ℝ) + 1) ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) := by rfl

@[simp, grind =] theorem diskDivergentSeq_apply (i : ℕ) :
    diskDivergentSeq i = ((((i : ℝ) + 1) ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) := by rfl

/-- Explicit Hardy vector whose `hardyBasis` coordinates are `(m + 1)^(-3/4)`. -/
def diskDivergentVec : TauCeti.HardySpace :=
  TauCeti.hardyBasis.repr.symm diskDivergentSeq

/-- Explicit definition of `diskDivergentVec`. -/
theorem diskDivergentVec_def :
    diskDivergentVec = TauCeti.hardyBasis.repr.symm diskDivergentSeq := by rfl

@[simp, grind =] theorem hardyBasis_repr_diskDivergentVec (m : ℕ) :
    TauCeti.hardyBasis.repr diskDivergentVec m =
      ((((m : ℝ) + 1) ^ (-(3 / 4 : ℝ)) : ℝ) : ℂ) := by
  rw [diskDivergentVec_def, LinearIsometryEquiv.apply_symm_apply, diskDivergentSeq_apply]

/-- **Divergence of the `ℓ²` backward-shift orbit series.** Even for the unilateral shift symbol
`φ(z) = z`, the series `∑ i, β_i • ((S)†)^i g` fails to converge in `TauCeti.HardySpace` for
`β = diskDivergentSeq ∈ ℓ²(ℕ; ℂ)` and `g = diskDivergentVec ∈ H²(𝕋)`. -/
theorem not_summable_diskDivergentSeq_adjoint_hardyShift_pow :
    ¬ Summable (fun i : ℕ ↦
      (diskDivergentSeq i : ℂ) • (((TauCeti.hardyShift)†) ^ i) diskDivergentVec) := by
  intro hsum
  set v : TauCeti.HardySpace :=
    ∑' i : ℕ, (diskDivergentSeq i : ℂ) • (((TauCeti.hardyShift)†) ^ i) diskDivergentVec
  let c₀ : ℝ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos two_pos _
  have hcoord_ge (k : ℕ) :
      c₀ ^ 2 * ((k + 1 : ℕ) : ℝ)⁻¹ ≤ ‖TauCeti.hardyBasis.repr v k‖ ^ 2 := by
    have hre := Complex.reCLM.hasSum ((innerSL ℂ (TauCeti.hardyBasis k)).hasSum hsum.hasSum)
    have hre_congr : HasSum
        (fun i : ℕ ↦ ((i : ℝ) + 1) ^ (-(3 / 4 : ℝ)) *
          (((i + k : ℕ) : ℝ) + 1) ^ (-(3 / 4 : ℝ)))
        (TauCeti.hardyBasis.repr v k).re := by
      rw [HilbertBasis.repr_apply_apply]
      refine hre.congr_fun fun i ↦ ?_
      symm
      change (⟪TauCeti.hardyBasis k,
        (diskDivergentSeq i : ℂ) • (((TauCeti.hardyShift)†) ^ i) diskDivergentVec⟫_ℂ).re = _
      rw [inner_smul_right (𝕜 := ℂ), ← adjoint_pow, ContinuousLinearMap.adjoint_inner_right,
        TauCeti.hardyShift_pow_hardyBasis, ← HilbertBasis.repr_apply_apply,
        hardyBasis_repr_diskDivergentVec, diskDivergentSeq_apply, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have hterm_ge : ∀ i ∈ Finset.range (k + 1),
        c₀ * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) ≤
          ((i : ℝ) + 1) ^ (-(3 / 4 : ℝ)) * (((i + k : ℕ) : ℝ) + 1) ^ (-(3 / 4 : ℝ)) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hi1_le : (i : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hik 1
      have hik1_le : ((i + k : ℕ) : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by push_cast; linarith
      have hb1 : ((k : ℝ) + 1) ^ (-(3 / 4 : ℝ)) ≤ ((i : ℝ) + 1) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hi1_le (by norm_num)
      have hb2 : (2 * ((k : ℝ) + 1)) ^ (-(3 / 4 : ℝ)) ≤
          (((i + k : ℕ) : ℝ) + 1) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hik1_le (by norm_num)
      rw [Real.mul_rpow two_pos.le (by positivity)] at hb2
      refine le_trans (le_of_eq ?_) (mul_le_mul hb1 hb2 (by positivity) (by positivity))
      dsimp only [c₀]
      have hadd := (Real.rpow_add (by positivity : (0 : ℝ) < (k : ℝ) + 1)
        (-(3 / 4 : ℝ)) (-(3 / 4 : ℝ))).symm
      norm_num at hadd; rw [← hadd]; ring
    have hsum_ge : c₀ * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ (TauCeti.hardyBasis.repr v k).re := by
      have h1 := Finset.sum_le_sum hterm_ge
      have h2 := sum_le_hasSum (Finset.range (k + 1))
        (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (Real.rpow_nonneg (by positivity) _)) hre_congr
      refine le_trans (le_of_eq ?_) (h1.trans h2)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have hkp : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      calc c₀ * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))
          = c₀ * (((k : ℝ) + 1) ^ (1 : ℝ) * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
            rw [← Real.rpow_add hkp]; norm_num
        _ = ((k : ℝ) + 1) * (c₀ * ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
            rw [Real.rpow_one]; ring
    have hnorm_ge : c₀ * ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ ‖TauCeti.hardyBasis.repr v k‖ :=
      hsum_ge.trans (Complex.re_le_norm _)
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hnorm_ge 2)
    rw [mul_pow, ← Real.rpow_natCast (((k : ℝ) + 1) ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul (by positivity)]
    have hexp : -(1 / 2 : ℝ) * (2 : ℕ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, Nat.cast_add, Nat.cast_one]
  have hv_sum : Summable (fun k : ℕ ↦ ‖TauCeti.hardyBasis.repr v k‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp (TauCeti.hardyBasis.repr v)).summable (by norm_num)
  have hharm1 : Summable (fun k : ℕ ↦ c₀ ^ 2 * ((k + 1 : ℕ) : ℝ)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hcoord_ge hv_sum
  have hharm2 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) :=
    (hharm1.mul_left ((c₀ ^ 2)⁻¹)).congr fun k ↦
      inv_mul_cancel_left₀ (pow_ne_zero 2 hc₀_pos.ne') _
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hharm2)

private lemma adjoint_pow_comp_pow_of_isometry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H} (hS : Isometry S) :
    (∀ (k : ℕ) (x : H), ((S†) ^ k) ((S ^ k) x) = x) ∧
      (∀ {a b : ℕ}, a ≤ b → ∀ x : H, ((S†) ^ b) ((S ^ a) x) = ((S†) ^ (b - a)) x) := by
  have hBS (x : H) : (S†) (S x) = x := by
    have hc := (ContinuousLinearMap.isometry_iff_adjoint_comp_self S).mp hS
    simpa using congrArg (fun L : H →L[ℂ] H ↦ L x) hc
  have hdiag (k : ℕ) : ∀ x : H, ((S†) ^ k) ((S ^ k) x) = x := by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hBS, ih]
  refine ⟨hdiag, fun {a b} hab x ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left, add_comm a d, pow_add, mul_apply_eq_comp, hdiag a x]

private lemma diskFunction_toeplitz_pow
    {φ : LinfT} (hφ : φ ∈ TauCeti.hardyMultiplierAlgebra) (m : ℕ) (u : TauCeti.HardySpace)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (((TauCeti.toeplitz φ) ^ m) u).diskFunction z =
      ((TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction z) ^ m * u.diskFunction z := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp,
      TauCeti.diskFunction_toeplitz_apply hφ _ hz, ih, pow_succ', mul_assoc]

private lemma dense_wold_span_of_isNonconstantInnerMultiplier
    {φ : LinfT} (hφ : IsNonconstantInnerMultiplier φ) :
    Dense ((Submodule.span ℂ
      (⋃ m : ℕ, ((TauCeti.toeplitz φ) ^ m) '' (((TauCeti.toeplitz φ)†).ker :
        Set TauCeti.HardySpace)) : Submodule ℂ TauCeti.HardySpace) : Set TauCeti.HardySpace) := by
  set S := TauCeti.toeplitz φ
  set B := S†
  have hS_iso : Isometry S := TauCeti.isometry_toeplitz_of_isInnerMultiplier hφ.isInnerMultiplier
  have hBS (x : TauCeti.HardySpace) : B (S x) = x :=
    (adjoint_pow_comp_pow_of_isometry hS_iso).1 1 x
  let W₀ : Submodule ℂ TauCeti.HardySpace :=
    Submodule.span ℂ (⋃ m : ℕ, (S ^ m) '' (B.ker : Set TauCeti.HardySpace))
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  have : CompleteSpace W₀.topologicalClosure :=
    (Submodule.isClosed_topologicalClosure W₀).completeSpace_coe
  have : CompleteSpace S.range :=
    (TauCeti.isClosed_range_toeplitz_of_isInnerMultiplier hφ.isInnerMultiplier).completeSpace_coe
  refine eq_top_of_orthogonal_eq_bot (eq_bot_iff.mpr fun f hf ↦ ?_)
  rw [Submodule.mem_bot]
  have hBm_range (m : ℕ) : (B ^ m) f ∈ S.range := by
    rw [← Submodule.orthogonal_orthogonal S.range]
    intro x hx
    have hx_ker : x ∈ B.ker := LinearMap.mem_ker.mpr <| ext_inner_right ℂ fun y ↦ by
      rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      exact inner_eq_zero_symm.mp (hx _ ⟨y, rfl⟩)
    have hgen : (S ^ m) x ∈ W₀.topologicalClosure :=
      Submodule.le_topologicalClosure W₀
        (Submodule.subset_span (Set.mem_iUnion.mpr ⟨m, x, hx_ker, rfl⟩))
    have h0 := hf ((S ^ m) x) hgen
    rwa [← ContinuousLinearMap.adjoint_inner_right, adjoint_pow] at h0
  have hf_div (m : ℕ) : f = (S ^ m) ((B ^ m) f) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rcases hBm_range k with ⟨h, hh⟩
      have hh' : S h = (B ^ k) f := hh
      have hBk1 : (B ^ (k + 1)) f = h := by
        rw [pow_succ', mul_apply_eq_comp, ← hh', hBS]
      calc f = (S ^ k) ((B ^ k) f) := ih
        _ = (S ^ k) (S h) := by rw [← hh']
        _ = (S ^ (k + 1)) h := by rw [pow_succ, mul_apply_eq_comp]
        _ = (S ^ (k + 1)) ((B ^ (k + 1)) f) := by rw [hBk1]
  refine (TauCeti.HardySpace.eqOn_diskFunction_zero_iff f).mp fun z hz ↦ ?_
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set Θz := (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction z
  have hΘz : ‖Θz‖ < 1 :=
    (isNonconstantInnerMultiplier_iff_forall_norm_diskFunction_lt_one hφ.isInnerMultiplier).mp
      hφ z hz
  have hB_norm : ‖B‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map, TauCeti.norm_toeplitz, hφ.isInnerMultiplier.norm_eq_one]
  have hbound (m : ℕ) : ‖f.diskFunction z‖ ≤ ‖Θz‖ ^ m * (‖f‖ / √(1 - ‖z‖ ^ 2)) := by
    conv_lhs => rw [hf_div m]
    rw [diskFunction_toeplitz_pow hφ.isInnerMultiplier.mem_hardyMultiplierAlgebra m _ hz1,
      norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) m)
    exact (((B ^ m) f).norm_diskFunction_le hz1).trans
      (div_le_div_of_nonneg_right (norm_pow_apply_le_of_norm_le_one hB_norm m f)
        (Real.sqrt_nonneg _))
  have hlim : Tendsto (fun m : ℕ ↦ ‖Θz‖ ^ m * (‖f‖ / √(1 - ‖z‖ ^ 2))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg Θz) hΘz).mul_const
      (‖f‖ / √(1 - ‖z‖ ^ 2))
  exact norm_le_zero_iff.mp (ge_of_tendsto hlim (Eventually.of_forall hbound))

/-- **Existence of a backward-Toeplitz cyclic vector.** For every non-constant inner multiplier
`φ`, there exists `g ∈ TauCeti.HardySpace` whose closed `(TauCeti.toeplitz φ)†`-cyclic subspace is
all of `TauCeti.HardySpace`. -/
theorem exists_closedCyclicSubspace_adjoint_toeplitz_eq_top
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : IsNonconstantInnerMultiplier φ) :
    ∃ g : TauCeti.HardySpace,
      ContinuousLinearMap.closedCyclicSubspace ((TauCeti.toeplitz φ)†) g = ⊤ := by
  set S := TauCeti.toeplitz φ
  set B := S†
  have hS_iso : Isometry S := TauCeti.isometry_toeplitz_of_isInnerMultiplier hφ.isInnerMultiplier
  obtain ⟨hBS_diag, hBS_ge⟩ := adjoint_pow_comp_pow_of_isometry hS_iso
  have hB_norm : ‖B‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map, TauCeti.norm_toeplitz, hφ.isInnerMultiplier.norm_eq_one]
  let W₀ : Submodule ℂ TauCeti.HardySpace :=
    Submodule.span ℂ (⋃ m : ℕ, (S ^ m) '' (B.ker : Set TauCeti.HardySpace))
  have hW₀_dense : Dense (W₀ : Set TauCeti.HardySpace) :=
    dense_wold_span_of_isNonconstantInnerMultiplier hφ
  have hnilp : ∀ v ∈ W₀, ∃ L : ℕ, ∀ k : ℕ, L < k → (B ^ k) v = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases Set.mem_iUnion.mp hx with ⟨m, u, hu_ker, rfl⟩
      refine ⟨m, fun k hk ↦ ?_⟩
      rw [hBS_ge hk.le]
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hk)
      rw [hd, pow_succ, mul_apply_eq_comp]
      change (B ^ d) (B u) = 0
      rw [show B u = 0 from hu_ker, map_zero]
    | zero => exact ⟨0, fun k _ ↦ map_zero (B ^ k)⟩
    | add _ _ _ _ hx hy =>
      obtain ⟨L₁, hL₁⟩ := hx; obtain ⟨L₂, hL₂⟩ := hy
      exact ⟨max L₁ L₂, fun k hk ↦ by
        rw [map_add, hL₁ k ((le_max_left L₁ L₂).trans_lt hk),
          hL₂ k ((le_max_right L₁ L₂).trans_lt hk), add_zero]⟩
    | smul _ _ _ hx =>
      obtain ⟨L, hL⟩ := hx
      exact ⟨L, fun k hk ↦ by rw [map_smul, hL k hk, smul_zero]⟩
  have hH_sep : SeparableSpace TauCeti.HardySpace := by
    have : SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := ContinuousLinearMap.separableSpace_lp_nat
    exact TauCeti.hardyBasis.repr.symm.toHomeomorph.isQuotientMap.separableSpace
  have : SecondCountableTopology TauCeti.HardySpace :=
    UniformSpace.secondCountable_of_separable TauCeti.HardySpace
  have : SeparableSpace ↥W₀ := inferInstance
  have : Nonempty ↥W₀ := ⟨0⟩
  obtain ⟨q₀, hq₀_dense⟩ := TopologicalSpace.exists_dense_seq ↥W₀
  let q : ℕ → TauCeti.HardySpace := fun j ↦ (q₀ (Nat.unpair j).1 : TauCeti.HardySpace)
  choose L hL using fun j ↦ hnilp (q j) (q₀ (Nat.unpair j).1).2
  let N : ℕ → ℕ := Nat.rec 0 fun j nj ↦ nj + L j + 1
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun j ↦ by
    change N j < N j + L j + 1; omega
  have hN_gap {k j : ℕ} (hkj : k < j) : N k + L k < N j :=
    (Nat.lt_succ_self (N k + L k)).trans_le (hN_mono.monotone (Nat.succ_le_of_lt hkj))
  let c : ℕ → ℝ := Nat.rec (1 / (‖q 0‖ + 1))
    fun k ck ↦ ck / (4 * ((k : ℝ) + 1) * (‖q (k + 1)‖ + 1))
  have hc_pos (k : ℕ) : 0 < c k := by
    induction k with
    | zero => change 0 < 1 / (‖q 0‖ + 1); positivity
    | succ k ih => change 0 < c k / (4 * ((k : ℝ) + 1) * (‖q (k + 1)‖ + 1)); positivity
  have hc_step (k : ℕ) : c (k + 1) ≤ c k * (1 / 4 : ℝ) := by
    change c k / (4 * ((k : ℝ) + 1) * (‖q (k + 1)‖ + 1)) ≤ c k * (1 / 4)
    have hden : (4 : ℝ) ≤ 4 * ((k : ℝ) + 1) * (‖q (k + 1)‖ + 1) := by
      have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) * (‖q (k + 1)‖ + 1) :=
        one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
          (by linarith [norm_nonneg (q (k + 1))])
      linarith
    rw [← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_left (hc_pos k).le (by norm_num) hden
  have hc_add (j m : ℕ) : c (j + m) ≤ c j * (1 / 4 : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      calc c (j + (m + 1)) = c ((j + m) + 1) := by rw [add_assoc]
        _ ≤ c (j + m) * (1 / 4) := hc_step (j + m)
        _ ≤ (c j * (1 / 4) ^ m) * (1 / 4) := mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = c j * (1 / 4) ^ (m + 1) := by rw [pow_succ, mul_assoc]
  have hc_tail (j m : ℕ) :
      c (j + 1 + m) * ‖q (j + 1 + m)‖ ≤ (c j / (4 * ((j : ℝ) + 1))) * (1 / 4 : ℝ) ^ m := by
    have heq : j + 1 + m = (j + m) + 1 := by omega
    rw [heq]
    have hdef : c ((j + m) + 1) * (‖q ((j + m) + 1)‖ + 1) =
        c (j + m) / (4 * (((j + m : ℕ) : ℝ) + 1)) := by
      change (c (j + m) / (4 * (((j + m : ℕ) : ℝ) + 1) * (‖q ((j + m) + 1)‖ + 1))) *
        (‖q ((j + m) + 1)‖ + 1) = _
      have hne : ‖q ((j + m) + 1)‖ + 1 ≠ 0 := by positivity
      field_simp [hne]
    calc c ((j + m) + 1) * ‖q ((j + m) + 1)‖
        ≤ c ((j + m) + 1) * (‖q ((j + m) + 1)‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (hc_pos ((j + m) + 1)).le
      _ = c (j + m) / (4 * (((j + m : ℕ) : ℝ) + 1)) := hdef
      _ ≤ c (j + m) / (4 * ((j : ℝ) + 1)) :=
          div_le_div_of_nonneg_left (hc_pos (j + m)).le (by positivity)
            (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
      _ ≤ (c j * (1 / 4 : ℝ) ^ m) / (4 * ((j : ℝ) + 1)) :=
          div_le_div_of_nonneg_right (hc_add j m) (by positivity)
      _ = (c j / (4 * ((j : ℝ) + 1))) * (1 / 4 : ℝ) ^ m := by ring
  let term : ℕ → TauCeti.HardySpace := fun k ↦ Complex.ofReal (c k) • ((S ^ (N k)) (q k))
  have hterm_norm (k : ℕ) : ‖term k‖ = c k * ‖q k‖ := by
    dsimp only [term]
    rw [norm_smul, Complex.norm_of_nonneg (hc_pos k).le]
    have hSn : ∀ n (u : TauCeti.HardySpace), ‖(S ^ n) u‖ = ‖u‖ := by
      intro n; induction n with
      | zero => intro u; simp
      | succ n ih =>
        intro u; rw [pow_succ', mul_apply_eq_comp,
          TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier hφ.isInnerMultiplier, ih]
    rw [hSn]
  have hterm_sum_norm : Summable (fun k : ℕ ↦ ‖term k‖) := by
    rw [← summable_nat_add_iff 1]
    have hgeom : Summable (fun m : ℕ ↦ (c 0 / 4) * (1 / 4 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (c 0 / 4)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hgeom
    rw [add_comm m 1, hterm_norm (1 + m)]
    simpa using hc_tail 0 m
  have hterm_sum : Summable term := hterm_sum_norm.of_norm
  let g : TauCeti.HardySpace := ∑' k : ℕ, term k
  refine ⟨g, eq_top_iff.mpr fun x _ ↦ ?_⟩
  have happrox (j : ℕ) :
      ‖((Complex.ofReal (c j))⁻¹ • ((B ^ (N j)) g)) - q j‖ ≤ 1 / ((j : ℝ) + 1) := by
    have hBg : (B ^ (N j)) g = ∑' k : ℕ, (B ^ (N j)) (term k) := (B ^ (N j)).map_tsum hterm_sum
    have hBterm_sum : Summable (fun k : ℕ ↦ (B ^ (N j)) (term k)) := (B ^ (N j)).summable hterm_sum
    rw [hBg, ← hBterm_sum.sum_add_tsum_nat_add (j + 1)]
    have hfin_eq : ∑ k ∈ Finset.range (j + 1), (B ^ (N j)) (term k) =
        Complex.ofReal (c j) • q j := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ ?_, zero_add]
      · dsimp only [term]; rw [map_smul, hBS_diag (N j) (q j)]
      · have hkj : k < j := Finset.mem_range.mp hk
        dsimp only [term]
        rw [map_smul, hBS_ge (hN_mono hkj).le, hL k (N j - N k) (by have := hN_gap hkj; omega),
          smul_zero]
    rw [hfin_eq, smul_add, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hc_pos j).ne'),
      one_smul, add_sub_cancel_left, norm_smul, norm_inv, Complex.norm_of_nonneg (hc_pos j).le]
    have htail_norm : Summable (fun m : ℕ ↦ ‖(B ^ (N j)) (term (m + (j + 1)))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun m ↦ norm_pow_apply_le_of_norm_le_one hB_norm (N j) _)
        ((summable_nat_add_iff (j + 1)).mpr hterm_sum_norm)
    have hgeom : Summable (fun m : ℕ ↦ (c j / (4 * ((j : ℝ) + 1))) * (1 / 4 : ℝ) ^ m) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htsum_le : ‖∑' m : ℕ, (B ^ (N j)) (term (m + (j + 1)))‖ ≤
        (c j / (4 * ((j : ℝ) + 1))) * (4 / 3 : ℝ) := by
      calc ‖∑' m : ℕ, (B ^ (N j)) (term (m + (j + 1)))‖
          ≤ ∑' m : ℕ, ‖(B ^ (N j)) (term (m + (j + 1)))‖ := norm_tsum_le_tsum_norm htail_norm
        _ ≤ ∑' m : ℕ, (c j / (4 * ((j : ℝ) + 1))) * (1 / 4 : ℝ) ^ m :=
            htail_norm.tsum_le_tsum (fun m ↦ by
              refine (norm_pow_apply_le_of_norm_le_one hB_norm (N j) _).trans ?_
              rw [add_comm m (j + 1), hterm_norm]; exact hc_tail j m) hgeom
        _ = (c j / (4 * ((j : ℝ) + 1))) * (∑' m : ℕ, (1 / 4 : ℝ) ^ m) := tsum_mul_left
        _ = (c j / (4 * ((j : ℝ) + 1))) * (4 / 3 : ℝ) := by
            rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    calc (c j)⁻¹ * ‖∑' m : ℕ, (B ^ (N j)) (term (m + (j + 1)))‖
        ≤ (c j)⁻¹ * ((c j / (4 * ((j : ℝ) + 1))) * (4 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left htsum_le (inv_nonneg.mpr (hc_pos j).le)
      _ = 1 / (3 * ((j : ℝ) + 1)) := by
          have hcne : c j ≠ 0 := (hc_pos j).ne'
          field_simp [hcne]
      _ ≤ 1 / ((j : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  change x ∈ (ContinuousLinearMap.closedCyclicSubspace B g : Set TauCeti.HardySpace)
  rw [← (ContinuousLinearMap.isClosedInvariantSubspace_closedCyclicSubspace B g).1.closure_eq,
    Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨w, hwW₀, hw_dist⟩ := Metric.mem_closure_iff.mp (hW₀_dense x) (ε / 3) (by positivity)
  obtain ⟨i, hi_dist⟩ := Metric.denseRange_iff.mp hq₀_dense ⟨w, hwW₀⟩ (ε / 3) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (3 / ε)
  let j := Nat.pair i M
  have hjM : M ≤ j := Nat.right_le_pair i M
  have hqj : q j = (q₀ i : TauCeti.HardySpace) := by simp [q, j, Nat.unpair_pair]
  let vj : TauCeti.HardySpace := (Complex.ofReal (c j))⁻¹ • ((B ^ (N j)) g)
  refine ⟨vj, Submodule.smul_mem _ _ (ContinuousLinearMap.pow_mem_closedCyclicSubspace B g (N j)),
    ?_⟩
  have h1j : 1 / ((j : ℝ) + 1) < ε / 3 := by
    have hlt : 3 / ε < (j : ℝ) + 1 :=
      hM.trans_le (by exact_mod_cast (hjM.trans (Nat.le_succ j)))
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [(div_lt_iff₀ hε).mp hlt]
  have hi_dist' : dist (q j) w < ε / 3 := by
    rw [hqj]; simpa [Subtype.dist_eq, dist_comm] using hi_dist
  have h1 : dist w (q j) < ε / 3 := by rwa [dist_comm]
  have h2 : dist (q j) vj ≤ 1 / ((j : ℝ) + 1) := by rw [dist_comm, dist_eq_norm]; exact happrox j
  linarith [dist_triangle x w vj, dist_triangle w (q j) vj]

/-- **Cyclic-vector obstruction for `diskOrbitSeriesCLM`.** If `φ` is a non-constant inner
multiplier, `g` is cyclic for `(TauCeti.toeplitz φ)†`, and `U` is a proper closed
`(TauCeti.toeplitz φ)†`-invariant subspace of `TauCeti.HardySpace`, then the only sequence
`β ∈ ℓ¹(ℕ; ℂ)` with `diskOrbitSeriesCLM φ hφ g β ∈ U` is `β = 0`. -/
theorem diskOrbitSeriesCLM_mem_proper_invariant_eq_zero
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hφ_in : IsNonconstantInnerMultiplier φ) {hφ : ‖φ‖ ≤ 1}
    {g : TauCeti.HardySpace}
    (hg : ContinuousLinearMap.closedCyclicSubspace ((TauCeti.toeplitz φ)†) g = ⊤)
    {U : Submodule ℂ TauCeti.HardySpace}
    (hU : ((TauCeti.toeplitz φ)†).IsClosedInvariantSubspace U) (hU_ne : U ≠ ⊤)
    {β : lp (fun _ : ℕ ↦ ℂ) 1}
    (hmem : diskOrbitSeriesCLM φ hφ g β ∈ U) :
    β = 0 := by
  have hφ_alg := hφ_in.isInnerMultiplier.mem_hardyMultiplierAlgebra
  set S := TauCeti.toeplitz φ
  set B := S†
  have : CompleteSpace U := hU.1.completeSpace_coe
  have hU_orth_ne : Uᗮ ≠ ⊥ := fun hbot ↦ hU_ne (eq_top_of_orthogonal_eq_bot hbot)
  obtain ⟨ψ, hψU, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_orth_ne
  have hU_orth_pow (m : ℕ) : (S ^ m) ψ ∈ Uᗮ := by
    induction m with
    | zero => simpa using hψU
    | succ k ih =>
      intro y hy
      rw [pow_succ', mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left]
      exact ih _ (hU.2 hy)
  have hβ_sum : Summable (fun i : ℕ ↦ ‖β i‖) := by
    simpa using (lp.hasSum_norm (by norm_num : 0 < (1 : ℝ≥0∞).toReal) β).summable
  have hφ_pow_le (i : ℕ) : ‖φ ^ i‖ ≤ 1 := by
    cases i with
    | zero => rw [pow_zero]; exact TauCeti.isInnerMultiplier_one.norm_eq_one.le
    | succ k => exact (norm_pow_le' φ (Nat.succ_pos k)).trans (pow_le_one₀ (norm_nonneg φ) hφ)
  have hγ_sum : Summable (fun i : ℕ ↦ star (β i : ℂ) • (φ ^ i)) :=
    Summable.of_norm_bounded hβ_sum fun i ↦ by
      rw [norm_smul, norm_star]; exact mul_le_of_le_one_right (norm_nonneg _) (hφ_pow_le i)
  let γ : LinfT := ∑' i : ℕ, star (β i : ℂ) • (φ ^ i)
  have hγ_mem : γ ∈ TauCeti.hardyMultiplierAlgebra :=
    TauCeti.isClosed_hardyMultiplierAlgebra.mem_of_tendsto hγ_sum.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun _ ↦ TauCeti.hardyMultiplierAlgebra.sum_mem fun i _ ↦
        Subalgebra.smul_mem TauCeti.hardyMultiplierAlgebra (pow_mem hφ_alg i) _)
  have htoeplitz_pow (i : ℕ) : TauCeti.toeplitz (φ ^ i) = S ^ i := by
    simpa [TauCeti.hardyMultiplierHom_apply, S] using
      TauCeti.hardyMultiplierHom.map_pow ⟨φ, hφ_alg⟩ i
  have hS1 : ‖S‖ ≤ 1 := by rw [TauCeti.norm_toeplitz]; exact hφ
  have hTγ_apply (h : TauCeti.HardySpace) :
      TauCeti.toeplitz γ h = ∑' i : ℕ, star (β i : ℂ) • ((S ^ i) h) := by
    have hev := ((ContinuousLinearMap.apply ℂ TauCeti.HardySpace h).comp
      TauCeti.toeplitz).map_tsum hγ_sum
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, γ] at hev ⊢
    rw [hev]
    refine tsum_congr fun i ↦ ?_
    rw [map_smul, smul_apply, htoeplitz_pow]
  have hpair (h : TauCeti.HardySpace) :
      ⟪h, diskOrbitSeriesCLM φ hφ g β⟫_ℂ = ⟪TauCeti.toeplitz γ h, g⟫_ℂ := by
    rw [diskOrbitSeriesCLM_def, ← innerSL_apply_apply ℂ,
      (innerSL ℂ h).map_tsum (summable_norm_orbitSeries φ hφ g β).of_norm]
    have hsum_h : Summable (fun i : ℕ ↦ star (β i : ℂ) • ((S ^ i) h)) :=
      Summable.of_norm_bounded (hβ_sum.mul_right ‖h‖) fun i ↦ by
        rw [norm_smul, norm_star]
        exact mul_le_mul_of_nonneg_left (norm_pow_apply_le_of_norm_le_one hS1 i h) (norm_nonneg _)
    rw [hTγ_apply h, ← inner_conj_symm, ← innerSL_apply_apply ℂ, (innerSL ℂ g).map_tsum hsum_h,
      RCLike.conj_tsum]
    refine tsum_congr fun i ↦ ?_
    rw [innerSL_apply_apply, innerSL_apply_apply, inner_smul_right (𝕜 := ℂ),
      inner_smul_right (𝕜 := ℂ), map_mul, ← inner_conj_symm, RCLike.star_def,
      RingHomCompTriple.comp_apply, RingHom.id_apply, ← adjoint_pow,
      ContinuousLinearMap.adjoint_inner_left]
  have hcomm_γ_S (m : ℕ) :
      TauCeti.toeplitz γ ((S ^ m) ψ) = (S ^ m) (TauCeti.toeplitz γ ψ) := by
    have h1 := TauCeti.hardyMultiplierHom.map_mul ⟨γ, hγ_mem⟩ (⟨φ, hφ_alg⟩ ^ m)
    have h2 := TauCeti.hardyMultiplierHom.map_mul (⟨φ, hφ_alg⟩ ^ m) ⟨γ, hγ_mem⟩
    have hmul_eq : (⟨γ, hγ_mem⟩ : TauCeti.hardyMultiplierAlgebra) * ⟨φ, hφ_alg⟩ ^ m =
        ⟨φ, hφ_alg⟩ ^ m * ⟨γ, hγ_mem⟩ := Subtype.ext (mul_comm _ _)
    rw [hmul_eq, map_pow] at h1; rw [map_pow] at h2
    simpa [TauCeti.hardyMultiplierHom_apply, S, mul_apply_eq_comp] using
      congrArg (fun L : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace ↦ L ψ) (h1.symm.trans h2)
  have hTγψ_zero : TauCeti.toeplitz γ ψ = 0 := by
    let f_lin := innerSL ℂ (TauCeti.toeplitz γ ψ)
    have hker : ContinuousLinearMap.closedCyclicSubspace B g ≤ f_lin.ker := by
      rw [ContinuousLinearMap.closedCyclicSubspace_def]
      refine Submodule.topologicalClosure_minimal _ ?_ f_lin.isClosed_ker
      rw [Submodule.span_le]; rintro _ ⟨m, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        ← adjoint_pow, ← ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_adjoint, ← hcomm_γ_S m, ← hpair ((S ^ m) ψ)]
      exact inner_eq_zero_symm.mp (hU_orth_pow m _ hmem)
    rw [hg] at hker
    exact inner_self_eq_zero.mp (hker Submodule.mem_top)
  have hβ_l2 : Memℓp (fun i : ℕ ↦ star (β i : ℂ)) 2 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_star]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) (hβ_sum.mul_left ‖β‖)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm one_ne_zero β i) (norm_nonneg _)
  let yβ : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm ⟨fun i ↦ star (β i : ℂ), hβ_l2⟩
  let Γ : ℂ → ℂ := yβ.diskFunction
  have hΓ_an : AnalyticOnNhd ℂ Γ (Metric.ball 0 1) := yβ.analyticOnNhd_diskFunction
  have hΓ_apply (w : ℂ) : Γ w = ∑' i : ℕ, star (β i : ℂ) * w ^ i := by
    dsimp only [Γ]; rw [TauCeti.HardySpace.diskFunction_def]
    refine tsum_congr fun i ↦ ?_
    rw [← TauCeti.hardyBasis_repr, LinearIsometryEquiv.apply_symm_apply]
  set Θ := (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction
  have hΘ_maps : MapsTo Θ (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦
    mem_ball_zero_iff.mpr
      ((isNonconstantInnerMultiplier_iff_forall_norm_diskFunction_lt_one hφ_in.isInnerMultiplier).mp
        hφ_in z hz)
  have hTγ0_eq (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      (TauCeti.toeplitz γ (TauCeti.hardyBasis 0)).diskFunction z = Γ (Θ z) := by
    have hsum_e0 : Summable (fun i : ℕ ↦ star (β i : ℂ) • ((S ^ i) (TauCeti.hardyBasis 0))) :=
      Summable.of_norm_bounded hβ_sum fun i ↦ by
        rw [norm_smul, norm_star]
        exact mul_le_of_le_one_right (norm_nonneg _)
          ((norm_pow_apply_le_of_norm_le_one hS1 i _).trans_eq (TauCeti.hardyBasis.orthonormal.1 0))
    rw [← TauCeti.HardySpace.diskEvaluation_apply ⟨z, hz⟩, hTγ_apply (TauCeti.hardyBasis 0),
      (TauCeti.HardySpace.diskEvaluation ⟨z, hz⟩).map_tsum hsum_e0, hΓ_apply (Θ z)]
    refine tsum_congr fun i ↦ ?_
    rw [map_smul, TauCeti.HardySpace.diskEvaluation_apply, smul_eq_mul,
      diskFunction_toeplitz_pow hφ_alg i _ (mem_ball_zero_iff.mp hz),
      TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]
  have hprod_zero (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      Γ (Θ z) * ψ.diskFunction z = 0 := by
    rw [← hTγ0_eq z hz, ← TauCeti.diskFunction_toeplitz_apply hγ_mem ψ (mem_ball_zero_iff.mp hz),
      hTγψ_zero, TauCeti.HardySpace.diskFunction_zero]
  have hΓΘ_an : AnalyticOnNhd ℂ (Γ ∘ Θ) (Metric.ball 0 1) :=
    hΓ_an.comp (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).analyticOnNhd_diskFunction hΘ_maps
  have hΓΘ_zero : Set.EqOn (Γ ∘ Θ) 0 (Metric.ball 0 1) := by
    have hψ_not_zero : ¬ Set.EqOn ψ.diskFunction 0 (Metric.ball 0 1) :=
      fun h0 ↦ hψ0 ((TauCeti.HardySpace.eqOn_diskFunction_zero_iff ψ).mp h0)
    rw [Set.EqOn, not_forall] at hψ_not_zero
    obtain ⟨z₀, hz₀_imp⟩ := hψ_not_zero
    rw [not_imp] at hz₀_imp; obtain ⟨hz₀, hψz₀⟩ := hz₀_imp
    have hev_zero : ∀ᶠ z in 𝓝 z₀, (Γ ∘ Θ) z = 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz₀,
        (ψ.analyticOnNhd_diskFunction z₀ hz₀).continuousAt.eventually_ne hψz₀] with z hz hne
      exact (mul_eq_zero.mp (hprod_zero z hz)).resolve_right hne
    exact hΓΘ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 1).isPreconnected
      hz₀ hev_zero
  have hΓ_zero : Set.EqOn Γ 0 (Metric.ball 0 1) := by
    set w₀ := Θ 0
    have hw₀ : w₀ ∈ Metric.ball (0 : ℂ) 1 := hΘ_maps (Metric.mem_ball_self zero_lt_one)
    rcases (hΓ_an w₀ hw₀).eventually_eq_zero_or_eventually_ne_zero with hev0 | hev_ne
    · exact hΓ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 1).isPreconnected
        hw₀ hev0
    · exfalso
      rw [eventually_nhdsWithin_iff] at hev_ne
      have hΘ_an := (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).analyticOnNhd_diskFunction
      have hΘ_const_nhds : ∀ᶠ z in 𝓝 (0 : ℂ), Θ z = w₀ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one),
          (hΘ_an 0 (Metric.mem_ball_self zero_lt_one)).continuousAt.eventually hev_ne]
          with z hz hne
        by_contra hzw₀; exact hne hzw₀ (hΓΘ_zero hz)
      have hΘ_const : Set.EqOn Θ (Function.const ℂ w₀) (Metric.ball 0 1) :=
        hΘ_an.eqOn_of_preconnected_of_eventuallyEq (fun _ _ ↦ analyticAt_const)
          (convex_ball 0 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hΘ_const_nhds
      exact hφ_in.ne_const w₀ (TauCeti.eq_of_eqOn_diskFunction_toeplitz hφ_alg
        (const_mem_hardyMultiplierAlgebra w₀) fun z hz ↦ by
          rw [diskFunction_toeplitz_const]; exact hΘ_const hz)
  have hyβ_zero : yβ = 0 := (TauCeti.HardySpace.eqOn_diskFunction_zero_iff yβ).mp hΓ_zero
  refine lp.ext (funext fun i ↦ ?_)
  have hi : star (β i : ℂ) = 0 := by
    have h1 := congrArg (fun u : TauCeti.HardySpace ↦ TauCeti.hardyBasis.repr u i) hyβ_zero
    simpa [yβ] using h1
  simpa using star_eq_zero.mp hi

end OrbitSeries

/-! ### 4. Dense Non-Closed Range of `I ± (hardyShift)†` -/

section DenseNonClosedRange

private lemma repr_adjoint_hardyShift (g : TauCeti.HardySpace) (n : ℕ) :
    TauCeti.hardyBasis.repr (((TauCeti.hardyShift)†) g) n =
      TauCeti.hardyBasis.repr g (n + 1) := by
  rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    TauCeti.hardyShift_hardyBasis, ← HilbertBasis.repr_apply_apply]

private lemma dense_and_not_isClosed_range_id_sub_smul_adjoint_hardyShift
    {c : ℂ} (hc : ‖c‖ = 1) :
    Dense ((ContinuousLinearMap.id ℂ TauCeti.HardySpace -
        c • (TauCeti.hardyShift)†).range : Set TauCeti.HardySpace) ∧
      ¬ IsClosed ((ContinuousLinearMap.id ℂ TauCeti.HardySpace -
        c • (TauCeti.hardyShift)†).range : Set TauCeti.HardySpace) := by
  let T := ContinuousLinearMap.id ℂ TauCeti.HardySpace - c • (TauCeti.hardyShift)†
  have hBS (x : TauCeti.HardySpace) : ((TauCeti.hardyShift)†) (TauCeti.hardyShift x) = x :=
    (adjoint_pow_comp_pow_of_isometry TauCeti.isometry_hardyShift).1 1 x
  have hdense : Dense (T.range : Set TauCeti.HardySpace) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    have : CompleteSpace T.range.topologicalClosure :=
      (Submodule.isClosed_topologicalClosure T.range).completeSpace_coe
    refine eq_top_of_orthogonal_eq_bot (eq_bot_iff.mpr fun f hf ↦ ?_)
    rw [Submodule.mem_bot]
    have hTadj : (T†) f = 0 := ext_inner_right ℂ fun x ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
      exact inner_eq_zero_symm.mp (hf (T x) (Submodule.le_topologicalClosure T.range ⟨x, rfl⟩))
    have hSf : f = star c • TauCeti.hardyShift f := by
      dsimp only [T] at hTadj
      rwa [LinearIsometryEquiv.map_sub, LinearIsometryEquiv.map_smulₛₗ,
        ContinuousLinearMap.adjoint_id, ContinuousLinearMap.adjoint_adjoint, sub_apply,
        ContinuousLinearMap.id_apply, smul_apply, ← RCLike.star_def, sub_eq_zero] at hTadj
    have hcoord (n : ℕ) : TauCeti.hardyBasis.repr f n = 0 := by
      induction n with
      | zero =>
        rw [hSf, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          HilbertBasis.repr_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
          adjoint_hardyShift_hardyBasis_zero, inner_zero_left, mul_zero]
      | succ k ih =>
        rw [hSf, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          HilbertBasis.repr_apply_apply, ← TauCeti.hardyShift_hardyBasis k,
          ← ContinuousLinearMap.adjoint_inner_left, hBS, ← HilbertBasis.repr_apply_apply, ih,
          mul_zero]
    exact TauCeti.hardyBasis.repr.injective (lp.ext (funext fun n ↦ by simp [hcoord n]))
  refine ⟨hdense, fun hclosed ↦ ?_⟩
  have hrange_top : (T.range : Set TauCeti.HardySpace) = Set.univ := by
    rw [← hclosed.closure_eq, hdense.closure_eq]
  have hv_l2 : Memℓp (fun n : ℕ ↦ (star c) ^ n / ((n : ℂ) + 1)) 2 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_div, norm_pow, norm_star, hc, one_pow]
    have hp : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) ^ (2 : ℕ))) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    have hp1 : Summable (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) ^ 2)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hp
    refine hp1.congr fun n ↦ ?_
    have hn_eq : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hn_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, one_pow]
  let v : TauCeti.HardySpace :=
    TauCeti.hardyBasis.repr.symm ⟨fun n ↦ (star c) ^ n / ((n : ℂ) + 1), hv_l2⟩
  have hv_mem : v ∈ (T.range : Set TauCeti.HardySpace) := by rw [hrange_top]; trivial
  rcases hv_mem with ⟨g, hg⟩
  have hg' : g - c • ((TauCeti.hardyShift)†) g = v := hg
  let a : ℕ → ℂ := fun n ↦ c ^ n * TauCeti.hardyBasis.repr g n
  have hcs : c * star c = 1 := by
    rw [RCLike.star_def, mul_comm, Complex.conj_mul', hc]; norm_num
  have hstep (n : ℕ) : a n - a (n + 1) = 1 / ((n : ℂ) + 1) := by
    have hcoord := congrArg (fun u : TauCeti.HardySpace ↦ TauCeti.hardyBasis.repr u n) hg'
    dsimp only [v] at hcoord
    rw [map_sub, map_smul, LinearIsometryEquiv.apply_symm_apply, lp.coeFn_sub, lp.coeFn_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, repr_adjoint_hardyShift] at hcoord
    dsimp only [a]
    calc c ^ n * TauCeti.hardyBasis.repr g n - c ^ (n + 1) * TauCeti.hardyBasis.repr g (n + 1)
        = c ^ n * (TauCeti.hardyBasis.repr g n - c * TauCeti.hardyBasis.repr g (n + 1)) := by
          rw [pow_succ]; ring
      _ = c ^ n * ((star c) ^ n / ((n : ℂ) + 1)) := by rw [hcoord]
      _ = (c * star c) ^ n / ((n : ℂ) + 1) := by rw [mul_div_assoc', ← mul_pow]
      _ = 1 / ((n : ℂ) + 1) := by rw [hcs, one_pow]
  have hsum_le (s : Finset ℕ) : ∑ n ∈ s, ((n + 1 : ℕ) : ℝ)⁻¹ ≤ 2 * ‖g‖ := by
    let N := s.sup id + 1
    have hs_sub : s ⊆ Finset.range N := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    refine (Finset.sum_le_sum_of_subset_of_nonneg hs_sub (fun _ _ _ ↦ by positivity)).trans ?_
    have htel : ∑ n ∈ Finset.range N, (a n - a (n + 1)) = a 0 - a N := Finset.sum_range_sub' a N
    have hre : (∑ n ∈ Finset.range N, (a n - a (n + 1))).re =
        ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ)⁻¹ := by
      simp_rw [hstep]; rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hn_eq : (1 : ℂ) / ((n : ℂ) + 1) = ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
        push_cast; simp [one_div]
      rw [hn_eq, Complex.ofReal_re]
    have ha_norm (k : ℕ) : ‖a k‖ ≤ ‖g‖ := by
      dsimp only [a]
      rw [norm_mul, norm_pow, hc, one_pow, one_mul, ← TauCeti.hardyBasis.repr.norm_map g]
      exact lp.norm_apply_le_norm two_ne_zero _ k
    calc ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ)⁻¹
        = (a 0 - a N).re := by rw [← htel, hre]
      _ ≤ ‖a 0 - a N‖ := Complex.re_le_norm _
      _ ≤ ‖a 0‖ + ‖a N‖ := norm_sub_le _ _
      _ ≤ ‖g‖ + ‖g‖ := add_le_add (ha_norm 0) (ha_norm N)
      _ = 2 * ‖g‖ := by ring
  have hharm : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) :=
    summable_of_sum_le (fun _ ↦ by positivity) hsum_le
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hharm)

/-- The range of `I - (TauCeti.hardyShift)†` is dense in `TauCeti.HardySpace`. -/
theorem dense_range_id_sub_adjoint_hardyShift :
    Dense ((ContinuousLinearMap.id ℂ TauCeti.HardySpace -
      (TauCeti.hardyShift)†).range : Set TauCeti.HardySpace) := by
  simpa using (dense_and_not_isClosed_range_id_sub_smul_adjoint_hardyShift (c := 1) norm_one).1

/-- The range of `I - (TauCeti.hardyShift)†` is not closed in `TauCeti.HardySpace`. -/
theorem not_isClosed_range_id_sub_adjoint_hardyShift :
    ¬ IsClosed ((ContinuousLinearMap.id ℂ TauCeti.HardySpace -
      (TauCeti.hardyShift)†).range : Set TauCeti.HardySpace) := by
  simpa using (dense_and_not_isClosed_range_id_sub_smul_adjoint_hardyShift (c := 1) norm_one).2

/-- The range of `I + (TauCeti.hardyShift)†` is dense in `TauCeti.HardySpace`. -/
theorem dense_range_id_add_adjoint_hardyShift :
    Dense ((ContinuousLinearMap.id ℂ TauCeti.HardySpace +
      (TauCeti.hardyShift)†).range : Set TauCeti.HardySpace) := by
  have heq : ContinuousLinearMap.id ℂ TauCeti.HardySpace + (TauCeti.hardyShift)† =
      ContinuousLinearMap.id ℂ TauCeti.HardySpace - (-1 : ℂ) • (TauCeti.hardyShift)† := by
    ext x; simp
  rw [heq]
  exact (dense_and_not_isClosed_range_id_sub_smul_adjoint_hardyShift (c := -1) (by simp)).1

/-- The range of `I + (TauCeti.hardyShift)†` is not closed in `TauCeti.HardySpace`. -/
theorem not_isClosed_range_id_add_adjoint_hardyShift :
    ¬ IsClosed ((ContinuousLinearMap.id ℂ TauCeti.HardySpace +
      (TauCeti.hardyShift)†).range : Set TauCeti.HardySpace) := by
  have heq : ContinuousLinearMap.id ℂ TauCeti.HardySpace + (TauCeti.hardyShift)† =
      ContinuousLinearMap.id ℂ TauCeti.HardySpace - (-1 : ℂ) • (TauCeti.hardyShift)† := by
    ext x; simp
  rw [heq]
  exact (dense_and_not_isClosed_range_id_sub_smul_adjoint_hardyShift (c := -1) (by simp)).2

end DenseNonClosedRange


end Papers.arxiv_2309_03427
