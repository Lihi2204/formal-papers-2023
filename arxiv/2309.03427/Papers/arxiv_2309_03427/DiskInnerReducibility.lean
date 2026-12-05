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

public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import PaperLib.Analysis.InvariantSubspace.Universal

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness

/-!
# 1D Non-Constant Inner Multipliers and Backward-Shift Reducibility

This module develops the one-dimensional Hardy-space inner-multiplier and reducibility engines
underlying Sections 3 and 4 of João Marcos R. do Carmo and Marcos S. Ferreira, *On the invariant
subspace problem via universal Toeplitz operators on the Hardy space $H^2(\mathbb{D}^2)$*
(`arXiv:2309.03427`, `main.tex`), proved under standard Lean axioms:

1. **Non-constant inner multipliers and essential lower bounds**: characterization of
   `IsNonconstantInnerMultiplier` via strict interior modulus bounds `< 1` on `Metric.ball 0 1`
   (Maximum Modulus Principle) and the Martínez-Avendaño–Rosenthal essential lower bound
   `∀ᵐ t, (1 - ‖φ(z₀)‖) / 2 < ‖φ(t) - φ(z₀)‖`.
2. **Reducibility of backward-shift-invariant subspaces and 1D counterexample**: every closed
   `(TauCeti.hardyShift)†`-invariant subspace `V` of `TauCeti.HardySpace` with
   `1 < Module.rank ℂ V` admits a proper nonzero closed invariant subspace via Beurling's theorem,
   Szegő kernel eigenvectors, and holomorphic square roots of zero-free inner functions; conversely,
   for every `φ ∈ TauCeti.hardyMultiplierAlgebra`, the one-dimensional subspace spanned by
   `TauCeti.hardyBasis 0` is proper, nonzero, closed, and `((TauCeti.toeplitz φ)†)`-invariant, yet
   admits no proper nonzero closed invariant subspace.

## Main declarations

- `Papers.«arxiv-2309.03427».IsNonconstantInnerMultiplier`,
  `Papers.«arxiv-2309.03427».isNonconstantInnerMultiplier_iff_forall_norm_diskFunction_lt_one`,
  `Papers.«arxiv-2309.03427».isNonconstantInnerMultiplier_iff_exists_norm_diskFunction_lt_one`,
  `Papers.«arxiv-2309.03427».ae_lt_norm_sub_diskFunction_of_isNonconstantInnerMultiplier`,
  `Papers.«arxiv-2309.03427».isNonconstantInnerMultiplier_fourierLp_pos`,
  `Papers.«arxiv-2309.03427».isNonconstantInnerMultiplier_fourierLp_one`,
  `Papers.«arxiv-2309.03427».not_isNonconstantInnerMultiplier_const`
- `Papers.«arxiv-2309.03427».adjoint_toeplitz_hardyBasis_zero`,
  `Papers.«arxiv-2309.03427».adjoint_hardyShift_hardyBasis_zero`,
  `Papers.«arxiv-2309.03427».exists_isProperNonzeroClosedInvariant_restrict_adjoint_hardyShift`,
  `Papers.«arxiv-2309.03427».
    exists_isProperNonzeroClosedInvariant_restrict_adjoint_hardyShift_of_not_finiteDimensional`,
  `Papers.«arxiv-2309.03427».isProperNonzeroClosedInvariant_span_hardyBasis_zero`,
  `Papers.«arxiv-2309.03427».
    not_exists_isProperNonzeroClosedInvariant_restrict_span_hardyBasis_zero`

## Source correspondence

- `main.tex` (`arXiv:2309.03427`):
  - Section 3, Example 7 and Proposition 8 (lines 192–209):
    `IsNonconstantInnerMultiplier`,
    `isNonconstantInnerMultiplier_iff_forall_norm_diskFunction_lt_one`,
    `ae_lt_norm_sub_diskFunction_of_isNonconstantInnerMultiplier`.
  - Section 4, Theorem 14 1D hypothesis analysis (lines 286–297):
    `exists_isProperNonzeroClosedInvariant_restrict_adjoint_hardyShift`,
    `isProperNonzeroClosedInvariant_span_hardyBasis_zero`,
    `not_exists_isProperNonzeroClosedInvariant_restrict_span_hardyBasis_zero`.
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

private lemma eq_bot_of_eq_range_orthogonal_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {M N : Submodule ℂ H} (hMN : M = Nᗮ) (hN : N = ⊤) : M = ⊥ :=
  eq_bot_iff.mpr fun x hx ↦ inner_self_eq_zero.mp ((hMN ▸ hx) x (hN ▸ Submodule.mem_top))

/-! ### 1. Non-Constant Inner Multipliers and Essential Lower Bounds -/

section NonconstantInner

/-- An essentially bounded circle symbol `φ` is a *non-constant inner multiplier* if `φ` is an inner
multiplier (`φ ∈ H^∞(𝕋)` with `‖φ t‖ = 1` a.e.) and is not equal to any constant `L^∞` symbol. -/
def IsNonconstantInnerMultiplier (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : Prop :=
  TauCeti.IsInnerMultiplier φ ∧
    ∀ c : ℂ, φ ≠ Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) c

/-- Explicit propositional formula for `IsNonconstantInnerMultiplier`. -/
theorem isNonconstantInnerMultiplier_def (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsNonconstantInnerMultiplier φ =
      (TauCeti.IsInnerMultiplier φ ∧
        ∀ c : ℂ, φ ≠ Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) c) := by rfl

@[simp, grind =] theorem isNonconstantInnerMultiplier_iff
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} :
    IsNonconstantInnerMultiplier φ ↔
      TauCeti.IsInnerMultiplier φ ∧
        ∀ c : ℂ, φ ≠ Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) c := Iff.rfl

/-- Every non-constant inner multiplier is an inner multiplier. -/
theorem IsNonconstantInnerMultiplier.isInnerMultiplier
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : IsNonconstantInnerMultiplier φ) :
    TauCeti.IsInnerMultiplier φ := hφ.1

/-- Every non-constant inner multiplier differs from every constant `L^∞` symbol. -/
theorem IsNonconstantInnerMultiplier.ne_const
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : IsNonconstantInnerMultiplier φ)
    (c : ℂ) : φ ≠ Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) c := hφ.2 c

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

/-- An inner multiplier `φ` is non-constant if and only if its analytic disk extension has modulus
strictly less than `1` at every point of the open unit disc `Metric.ball 0 1`. -/
theorem isNonconstantInnerMultiplier_iff_forall_norm_diskFunction_lt_one
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : TauCeti.IsInnerMultiplier φ) :
    IsNonconstantInnerMultiplier φ ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖(TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction z‖ < 1 := by
  rw [isNonconstantInnerMultiplier_iff]
  have hφ_alg := hφ.mem_hardyMultiplierAlgebra
  constructor
  · rintro ⟨-, hnc⟩ z hz
    have hle : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        ‖(TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction w‖ ≤ 1 := fun w hw ↦
      (TauCeti.norm_diskFunction_toeplitz_hardyBasis_zero_le hφ_alg hw).trans_eq hφ.norm_eq_one
    refine lt_of_le_of_ne (hle z hz) fun heq ↦ ?_
    set F := (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction
    have hmax : IsMaxOn (norm ∘ F) (Metric.ball (0 : ℂ) 1) z := fun w hw ↦ by
      change ‖F w‖ ≤ ‖F z‖; rw [heq]; exact hle w hw
    have hconst : Set.EqOn F (Function.const ℂ (F z)) (Metric.ball (0 : ℂ) 1) :=
      Complex.eq_const_of_exists_max
        (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).differentiableOn_diskFunction hz hmax
    refine hnc (F z) (TauCeti.eq_of_eqOn_diskFunction_toeplitz hφ_alg
      (const_mem_hardyMultiplierAlgebra (F z)) fun w hw ↦ ?_)
    rw [diskFunction_toeplitz_const]
    exact hconst hw
  · refine fun hlt ↦ ⟨hφ, fun c hpc ↦ ?_⟩
    have h0 := hlt 0 (Metric.mem_ball_self zero_lt_one)
    rw [hpc, diskFunction_toeplitz_const] at h0
    have hnorm1 : ‖c‖ = 1 := by
      have h1 := TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier hφ (TauCeti.hardyBasis 0)
      rw [hpc, TauCeti.toeplitz_const, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        TauCeti.hardyBasis.orthonormal.1 0, mul_one] at h1
      exact h1
    exact lt_irrefl (1 : ℝ) (hnorm1 ▸ h0)

/-- An inner multiplier `φ` is non-constant if and only if its analytic disk extension has modulus
strictly less than `1` at some point of the open unit disc `Metric.ball 0 1`. -/
theorem isNonconstantInnerMultiplier_iff_exists_norm_diskFunction_lt_one
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : TauCeti.IsInnerMultiplier φ) :
    IsNonconstantInnerMultiplier φ ↔
      ∃ z ∈ Metric.ball (0 : ℂ) 1,
        ‖(TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction z‖ < 1 := by
  constructor
  · intro hnc
    exact ⟨0, Metric.mem_ball_self zero_lt_one,
      (isNonconstantInnerMultiplier_iff_forall_norm_diskFunction_lt_one hφ).mp hnc 0
        (Metric.mem_ball_self zero_lt_one)⟩
  · rintro ⟨z, -, hlt⟩
    refine ⟨hφ, fun c hpc ↦ ?_⟩
    rw [hpc, diskFunction_toeplitz_const] at hlt
    have hnorm1 : ‖c‖ = 1 := by
      have h1 := TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier hφ (TauCeti.hardyBasis 0)
      rw [hpc, TauCeti.toeplitz_const, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        TauCeti.hardyBasis.orthonormal.1 0, mul_one] at h1
      exact h1
    exact lt_irrefl (1 : ℝ) (hnorm1 ▸ hlt)

/-- **Martínez-Avendaño–Rosenthal essential lower bound.** For any non-constant inner multiplier
`φ` and any `z₀ ∈ Metric.ball 0 1`, setting `w₀ = F_{T_φ e_0}(z₀)`, we have `‖w₀‖ < 1` and
`(1 - ‖w₀‖) / 2 < ‖φ t - w₀‖` almost everywhere on `UnitAddCircle`. -/
theorem ae_lt_norm_sub_diskFunction_of_isNonconstantInnerMultiplier
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : IsNonconstantInnerMultiplier φ)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    ‖(TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction z₀‖ < 1 ∧
      ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        (1 - ‖(TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction z₀‖) / 2 <
          ‖φ t - (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction z₀‖ := by
  set w₀ := (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction z₀
  have hw₀ : ‖w₀‖ < 1 :=
    (isNonconstantInnerMultiplier_iff_forall_norm_diskFunction_lt_one hφ.1).mp hφ z₀ hz₀
  refine ⟨hw₀, hφ.1.ae_norm_eq_one.mono fun t ht ↦ ?_⟩
  have htri := norm_sub_norm_le (φ t) w₀
  rw [ht] at htri
  linarith

/-- Every positive Fourier monomial `fourierLp ∞ (m : ℤ)` (`1 ≤ m`) is a non-constant inner
multiplier. -/
theorem isNonconstantInnerMultiplier_fourierLp_pos {m : ℕ} (hm : 1 ≤ m) :
    IsNonconstantInnerMultiplier (fourierLp (T := 1) ∞ (m : ℤ)) := by
  have hin := TauCeti.isInnerMultiplier_fourierLp_natCast m
  refine (isNonconstantInnerMultiplier_iff_exists_norm_diskFunction_lt_one hin).mpr
    ⟨0, Metric.mem_ball_self zero_lt_one, ?_⟩
  rw [TauCeti.toeplitz_fourierLp_natCast_hardyBasis, add_zero,
    TauCeti.HardySpace.diskFunction_hardyBasis, zero_pow (by omega : m ≠ 0), norm_zero]
  exact zero_lt_one

/-- The coordinate symbol `fourierLp ∞ 1` is a non-constant inner multiplier. -/
theorem isNonconstantInnerMultiplier_fourierLp_one :
    IsNonconstantInnerMultiplier (fourierLp (T := 1) ∞ 1) := by
  simpa using isNonconstantInnerMultiplier_fourierLp_pos le_rfl

/-- Negative witness: no constant circle symbol is a non-constant inner multiplier. -/
theorem not_isNonconstantInnerMultiplier_const (c : ℂ) :
    ¬ IsNonconstantInnerMultiplier (Lp.const ∞ (AddCircle.haarAddCircle (T := 1)) c) :=
  fun h ↦ h.2 c rfl

end NonconstantInner

/-! ### 2. Reducibility of `(hardyShift)†`-Invariant Subspaces and 1D Counterexample -/

section Reducibility

private lemma reproducingKernel_zero_eq_hardyBasis_zero :
    TauCeti.HardySpace.reproducingKernel ⟨0, Metric.mem_ball_self zero_lt_one⟩ =
      TauCeti.hardyBasis 0 := by
  symm
  rw [TauCeti.HardySpace.eq_reproducingKernel_iff]
  intro x
  rw [← HilbertBasis.repr_apply_apply, TauCeti.hardyBasis_repr, Nat.cast_zero,
    TauCeti.HardySpace.diskFunction_apply_zero]

/-- For every analytic multiplier `φ ∈ H^∞(𝕋)`, the zeroth Hardy basis vector `e_0` is an
eigenvector of `(T_φ)†` with eigenvalue `star (F_{T_φ e_0}(0))`. -/
theorem adjoint_toeplitz_hardyBasis_zero
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : φ ∈ TauCeti.hardyMultiplierAlgebra) :
    ((TauCeti.toeplitz φ)†) (TauCeti.hardyBasis 0) =
      star ((TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction 0) •
        TauCeti.hardyBasis 0 := by
  rw [← reproducingKernel_zero_eq_hardyBasis_zero,
    TauCeti.adjoint_toeplitz_reproducingKernel hφ ⟨0, Metric.mem_ball_self zero_lt_one⟩,
    reproducingKernel_zero_eq_hardyBasis_zero, RCLike.star_def]

/-- The backward unilateral shift `(TauCeti.hardyShift)†` annihilates `TauCeti.hardyBasis 0`. -/
@[simp] theorem adjoint_hardyShift_hardyBasis_zero :
    ((TauCeti.hardyShift)†) (TauCeti.hardyBasis 0) = 0 := by
  rw [TauCeti.hardyShift_def, adjoint_toeplitz_hardyBasis_zero
    ((TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one),
    TauCeti.toeplitz_fourierLp_one_hardyBasis, TauCeti.HardySpace.diskFunction_hardyBasis,
    pow_one, star_zero, zero_smul]

private lemma exists_proper_of_eigenvector {T : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace}
    {V : Submodule ℂ TauCeti.HardySpace} (hV : T.IsClosedInvariantSubspace V)
    (hrank : 1 < Module.rank ℂ V) {v : TauCeti.HardySpace} (hv : v ∈ V) (hv0 : v ≠ 0)
    {μ : ℂ} (heig : T v = μ • v) :
    ∃ W : Submodule ℂ V, (T.restrictInvariant hV.2).IsProperNonzeroClosedInvariant W := by
  let v₀ : V := ⟨v, hv⟩
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ hv0 (congrArg Subtype.val h)
  let W : Submodule ℂ V := Submodule.span ℂ {v₀}
  have hW_inv : W ∈ Module.End.invtSubmodule (T.restrictInvariant hV.2).toLinearMap := by
    intro x hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, map_smul,
      show T.restrictInvariant hV.2 v₀ = μ • v₀ from Subtype.ext heig]
    exact W.smul_mem c (W.smul_mem μ (Submodule.mem_span_singleton_self v₀))
  have hW_closed : IsClosed (W : Set V) := Submodule.isClosed_of_finiteDimensional W
  refine ⟨W, ⟨hW_closed, hW_inv⟩,
    fun hbot ↦ hv₀_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.mem_span_singleton_self v₀)),
    fun htop ↦ ?_⟩
  have hfinW : Module.finrank ℂ W = 1 := finrank_span_singleton hv₀_ne
  have hrankW : Module.rank ℂ W = 1 := by
    rw [← Module.finrank_eq_rank ℂ W, hfinW, Nat.cast_one]
  rw [htop, rank_top] at hrankW
  exact not_lt_of_ge hrankW.le hrank

private lemma exists_hardySpace_eqOn_diskFunction_of_bounded
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hF_le : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖F w‖ ≤ 1) :
    ∃ y : TauCeti.HardySpace, ∀ w ∈ Metric.ball (0 : ℂ) 1, y.diskFunction w = F w := by
  let p := cauchyPowerSeries F 0 (1 / 2 : ℝ≥0)
  let c : ℕ → ℂ := fun k ↦ p.coeff k
  have hp_R (R : ℝ≥0) (hR0 : 0 < R) (hR1 : (R : ℝ) < 1) : HasFPowerSeriesOnBall F p 0 R :=
    ((hF.mono (closedBall_subset_ball (by norm_num))).hasFPowerSeriesOnBall
      (by norm_num)).exchange_radius
      ((hF.mono (closedBall_subset_ball hR1)).hasFPowerSeriesOnBall hR0)
  have hp_hasSum {w : ℂ} (hw : ‖w‖ < 1) : HasSum (fun k : ℕ ↦ c k * w ^ k) (F w) := by
    let R : ℝ≥0 := ⟨(‖w‖ + 1) / 2, by positivity⟩
    have hR0 : 0 < (R : ℝ) := by change 0 < (‖w‖ + 1) / 2; linarith [norm_nonneg w]
    simpa [c, FormalMultilinearSeries.apply_eq_pow_smul_coeff, mul_comm] using
      (hp_R R hR0 (by change (‖w‖ + 1) / 2 < 1; linarith)).hasSum (by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.coe_nnreal_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff hR0).mpr (by change ‖w‖ < (‖w‖ + 1) / 2; linarith))
  have hsum_r_le (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (s : Finset ℕ) :
      ∑ k ∈ s, ‖c k‖ ^ 2 * r ^ (2 * k) ≤ 1 := by
    let R : ℝ≥0 := ⟨(r + 1) / 2, by linarith⟩
    have hR := hp_R R (by change (0 : ℝ) < (r + 1) / 2; linarith)
      (by change (r + 1) / 2 < 1; linarith)
    have hsum_abs : Summable (fun k : ℕ ↦ ‖c k‖ * r ^ k) :=
      (p.summable_norm_mul_pow (lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr
        (show (⟨r, hr0.le⟩ : ℝ≥0) < R by change r < (r + 1) / 2; linarith))
        hR.r_le)).of_nonneg_of_le
          (fun k ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le k))
          fun k ↦ mul_le_mul_of_nonneg_right
            (((p k).le_opNorm (fun _ ↦ (1 : ℂ))).trans_eq (by simp)) (pow_nonneg hr0.le k)
    let g : ℕ → C(UnitAddCircle, ℂ) := fun k ↦ (c k * (r : ℂ) ^ k) • fourier (T := 1) (k : ℤ)
    have hg_sum : Summable g := Summable.of_norm_bounded hsum_abs fun k ↦ by
      rw [norm_smul, fourier_norm, mul_one, norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le]
    let Φ : C(UnitAddCircle, ℂ) := ∑' k : ℕ, g k
    have hΦ_apply (t : UnitAddCircle) : Φ t = F ((r : ℂ) * toC t) := by
      have hw : ‖(r : ℂ) * toC t‖ < 1 := by
        rw [norm_mul, Complex.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one]; exact hr1
      refine (ContinuousMap.tsum_apply hg_sum t).symm.trans
        ((tsum_congr fun k ↦ ?_).trans (hp_hasSum hw).tsum_eq)
      simp only [g, ContinuousMap.smul_apply, smul_eq_mul, fourier_apply, natCast_zsmul,
        AddCircle.toCircle_nsmul, Circle.coe_pow, toC]; ring
    let u : L2T := ContinuousMap.toLp 2 μT ℂ Φ
    have hu_norm_sq : ‖u‖ ^ 2 ≤ 1 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      have hae : (fun t ↦ ‖u t‖ ^ 2) =ᵐ[μT] fun t ↦ ‖F ((r : ℂ) * toC t)‖ ^ 2 :=
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μT Φ).mono fun t ht ↦ by
          dsimp only [u]; rw [ht, hΦ_apply]
      rw [integral_congr_ae hae]
      have hsc : Continuous fun t : UnitAddCircle ↦ (r : ℂ) * toC t :=
        continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle)
      have hball_r (t : UnitAddCircle) : (r : ℂ) * toC t ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le, Circle.norm_coe, mul_one]
        exact hr1
      have hcont_F : Continuous (fun t : UnitAddCircle ↦ ‖F ((r : ℂ) * toC t)‖ ^ 2) :=
        ((hF.continuousOn.comp_continuous hsc hball_r).norm).pow 2
      refine (integral_mono (hcont_F.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const (1 : ℝ)) fun t ↦ ?_).trans_eq ?_
      · have hle1 : ‖F ((r : ℂ) * toC t)‖ ≤ 1 := hF_le _ (hball_r t)
        nlinarith [norm_nonneg (F ((r : ℂ) * toC t))]
      · simp [MeasureTheory.probReal_univ]
    have hu_eq : u = ∑' k : ℕ, (c k * (r : ℂ) ^ k) • fourierBasis (T := 1) (k : ℤ) := by
      dsimp only [u, Φ]; rw [ContinuousLinearMap.map_tsum _ hg_sum]
      congr 1; funext k; simp [g, coe_fourierBasis]
    have hu_sum : Summable (fun k : ℕ ↦ (c k * (r : ℂ) ^ k) • fourierBasis (T := 1) (k : ℤ)) :=
      Summable.of_norm_bounded hsum_abs fun k ↦ by
        rw [norm_smul, (fourierBasis (T := 1)).orthonormal.1 (k : ℤ), mul_one, norm_mul, norm_pow,
          Complex.norm_of_nonneg hr0.le]
    have hrepr (k : ℕ) : (fourierBasis (T := 1)).repr u (k : ℤ) = c k * (r : ℂ) ^ k := by
      rw [HilbertBasis.repr_apply_apply, hu_eq, ← innerSL_apply_apply ℂ,
        ContinuousLinearMap.map_tsum _ hu_sum, tsum_eq_single k fun m hm ↦ by
          rw [innerSL_apply_apply, inner_smul_right,
            (orthonormal_iff_ite.mp (fourierBasis (T := 1)).orthonormal (k : ℤ) (m : ℤ)).trans
              (ite_eq_right (by omega)), mul_zero]]
      rw [innerSL_apply_apply, inner_smul_right,
        inner_self_eq_one_of_norm_eq_one ((fourierBasis (T := 1)).orthonormal.1 (k : ℤ)), mul_one]
    have hparseval : ∑ k ∈ s.image Int.ofNat, ‖(fourierBasis (T := 1)).repr u k‖ ^ 2 ≤
        ‖u‖ ^ 2 := by
      have hs := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        ((fourierBasis (T := 1)).repr u)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hs
      exact sum_le_hasSum (s.image Int.ofNat) (fun _ _ ↦ sq_nonneg _) hs
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Int.ofNat.inj h)] at hparseval
    refine le_trans (le_of_eq ?_) (hparseval.trans hu_norm_sq)
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Int.ofNat_eq_natCast, hrepr k, norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le, mul_pow,
      ← pow_mul, mul_comm k 2]
  have hsum_le (s : Finset ℕ) : ∑ k ∈ s, ‖c k‖ ^ 2 ≤ 1 := by
    have hr : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
            |>.congr fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring)
      simpa only [sub_zero] using h0
    have hcont_poly : Continuous (fun r : ℝ ↦ ∑ k ∈ s, ‖c k‖ ^ 2 * r ^ (2 * k)) := by fun_prop
    have htend : Tendsto (fun n : ℕ ↦ ∑ k ∈ s, ‖c k‖ ^ 2 * (1 - 1 / ((n : ℝ) + 2)) ^ (2 * k))
        atTop (𝓝 (∑ k ∈ s, ‖c k‖ ^ 2)) := by
      simpa only [Function.comp_def, one_pow, mul_one] using (hcont_poly.tendsto 1).comp hr
    refine le_of_tendsto htend (Eventually.of_forall fun n ↦ hsum_r_le _ ?_ ?_ s)
    · have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    · exact sub_lt_self 1 (by positivity)
  have hc_l2 : Memℓp c 2 := memℓp_gen <| by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact summable_of_sum_le (fun _ ↦ sq_nonneg _) hsum_le
  refine ⟨TauCeti.hardyBasis.repr.symm ⟨c, hc_l2⟩, fun w hw ↦ ?_⟩
  rw [TauCeti.HardySpace.diskFunction_def, ← (hp_hasSum (mem_ball_zero_iff.mp hw)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [← TauCeti.hardyBasis_repr, LinearIsometryEquiv.apply_symm_apply]

private lemma exists_inner_sq_eq_of_diskFunction_ne_zero
    {θ : LinfT} (hθ : TauCeti.IsInnerMultiplier θ)
    (hΘ0 : ∀ α ∈ Metric.ball (0 : ℂ) 1,
      (TauCeti.toeplitz θ (TauCeti.hardyBasis 0)).diskFunction α ≠ 0) :
    ∃ η : LinfT, TauCeti.IsInnerMultiplier η ∧ η * η = θ := by
  have hθ_alg := hθ.mem_hardyMultiplierAlgebra
  set Θ := (TauCeti.toeplitz θ (TauCeti.hardyBasis 0)).diskFunction
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) 1) := by
    have : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_ball_self zero_lt_one⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨F, hF_diff, hF_sq⟩ := TauCeti.exists_differentiableOn_pow_eq hsc Metric.isOpen_ball
    (TauCeti.toeplitz θ (TauCeti.hardyBasis 0)).differentiableOn_diskFunction
    (fun ⟨α, hα, hα0⟩ ↦ hΘ0 α hα hα0) (by norm_num : (2 : ℕ) ≠ 0)
  have hF_le : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖F w‖ ≤ 1 := fun w hw ↦ by
    have hFw : F w ^ 2 = Θ w := hF_sq hw
    have hsq : ‖F w‖ ^ 2 ≤ 1 := by
      rw [← norm_pow, hFw]
      exact (TauCeti.norm_diskFunction_toeplitz_hardyBasis_zero_le hθ_alg hw).trans_eq
        hθ.norm_eq_one
    nlinarith [norm_nonneg (F w)]
  obtain ⟨y, hy_eq⟩ := exists_hardySpace_eqOn_diskFunction_of_bounded hF_diff hF_le
  let zθ : TauCeti.HardySpace := TauCeti.toeplitz θ (TauCeti.hardyBasis 0)
  have hzθ_ae : (zθ : L2T) =ᵐ[μT] (θ : UnitAddCircle → ℂ) := by
    rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ_alg]
    filter_upwards [Lp.multiplicationOperator_ae θ ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) :
      L2T), coeFn_fourierLp (T := 1) 2 0] with t ht h0
    rw [ht, TauCeti.coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, h0, fourier_zero,
      smul_eq_mul, mul_one]
  let r₀ : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr₀_pos (n : ℕ) : 0 < r₀ n := by
    have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [r₀]; linarith
  have hr₀_lt (n : ℕ) : r₀ n < 1 := sub_lt_self 1 (by positivity)
  have hr₀_lim : Tendsto r₀ atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hr₀_lt)
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hmeas_y : TendstoInMeasure μT
      (fun n t ↦ y.diskFunction (r₀ n * toC t)) atTop (y : L2T) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
      (y.tendsto_eLpNorm_diskFunction_sub.comp hr₀_lim)
  obtain ⟨ns₁, hns₁, hae_y⟩ := hmeas_y.exists_seq_tendsto_ae
  have hmeas_θ : TendstoInMeasure μT
      (fun k t ↦ zθ.diskFunction (r₀ (ns₁ k) * toC t)) atTop (zθ : L2T) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
      (zθ.tendsto_eLpNorm_diskFunction_sub.comp (hr₀_lim.comp hns₁.tendsto_atTop))
  obtain ⟨ns₂, hns₂, hae_θ⟩ := hmeas_θ.exists_seq_tendsto_ae
  have hy_sq_ae : ∀ᵐ t ∂μT, ((y : L2T) t) ^ 2 = θ t := by
    filter_upwards [hae_y, hae_θ, hzθ_ae] with t hty htθ hzt
    have hlim1 : Tendsto (fun j ↦ (y.diskFunction (r₀ (ns₁ (ns₂ j)) * toC t)) ^ 2)
        atTop (𝓝 (((y : L2T) t) ^ 2)) := (hty.comp hns₂.tendsto_atTop).pow 2
    have hlim2 : Tendsto (fun j ↦ zθ.diskFunction (r₀ (ns₁ (ns₂ j)) * toC t))
        atTop (𝓝 (θ t)) := by rwa [← hzt]
    refine tendsto_nhds_unique hlim1 (hlim2.congr fun j ↦ ?_)
    have hball : (r₀ (ns₁ (ns₂ j)) : ℂ) * toC t ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr₀_pos _).le, Circle.norm_coe,
        mul_one]
      exact hr₀_lt _
    have hFball : F ((r₀ (ns₁ (ns₂ j)) : ℂ) * toC t) ^ 2 =
        zθ.diskFunction ((r₀ (ns₁ (ns₂ j)) : ℂ) * toC t) := hF_sq hball
    rw [hy_eq _ hball, hFball]
  have hy_norm_ae : ∀ᵐ t ∂μT, ‖(y : L2T) t‖ = 1 := by
    filter_upwards [hy_sq_ae, hθ.ae_norm_eq_one] with t hsq h1
    have hnsq : ‖(y : L2T) t‖ ^ 2 = 1 := by rw [← norm_pow, hsq, h1]
    nlinarith [norm_nonneg ((y : L2T) t)]
  have hmem_η : MemLp ((y : L2T) : UnitAddCircle → ℂ) ∞ μT :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) 1 (hy_norm_ae.mono fun _ ht ↦ ht.le)
  let η : LinfT := hmem_η.toLp (y : L2T)
  have hη_in : TauCeti.IsInnerMultiplier η := by
    rw [TauCeti.isInnerMultiplier_iff]
    refine ⟨(TauCeti.mem_hardyMultiplierAlgebra_iff η).mpr fun n hn ↦ ?_, ?_⟩
    · rw [fourierCoeff_congr_ae hmem_η.coeFn_toLp]
      exact TauCeti.HardySpace.fourierCoeff_eq_zero y hn
    · filter_upwards [hmem_η.coeFn_toLp, hy_norm_ae] with t ht h1; rwa [ht]
  refine ⟨η, hη_in, Lp.ext ?_⟩
  filter_upwards [Lp.coeFn_mul η η, hmem_η.coeFn_toLp, hy_sq_ae] with t hmul ht hsq
  rw [hmul, Pi.mul_apply, ht, ← sq, hsq]

/-- **Reducibility of backward-shift-invariant subspaces.** Every closed
`(TauCeti.hardyShift)†`-invariant subspace `V` of `TauCeti.HardySpace` with `1 < Module.rank ℂ V`
admits a proper nonzero closed invariant subspace. -/
theorem exists_isProperNonzeroClosedInvariant_restrict_adjoint_hardyShift
    (V : Submodule ℂ TauCeti.HardySpace)
    (hV : ((TauCeti.hardyShift)†).IsClosedInvariantSubspace V)
    (hrank : 1 < Module.rank ℂ V) :
    ∃ W : Submodule ℂ V,
      (((TauCeti.hardyShift)†).restrictInvariant hV.2).IsProperNonzeroClosedInvariant W := by
  by_cases he0 : TauCeti.hardyBasis 0 ∈ V
  · exact exists_proper_of_eigenvector hV hrank he0
      (norm_ne_zero_iff.mp (by rw [TauCeti.hardyBasis.orthonormal.1 0]; exact one_ne_zero))
      (by rw [adjoint_hardyShift_hardyBasis_zero, zero_smul])
  · have : CompleteSpace V := hV.1.completeSpace_coe
    have hV_orth_ne : Vᗮ ≠ ⊥ := fun hbot ↦ he0 <| by
      rw [eq_top_of_orthogonal_eq_bot hbot]; exact Submodule.mem_top
    have hV_orth_inv : ∀ f ∈ Vᗮ, TauCeti.hardyShift f ∈ Vᗮ := fun f hf v hv ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_left]; exact hf _ (hV.2 hv)
    obtain ⟨θ, hθ, hrange_θ⟩ := TauCeti.exists_isInnerMultiplier_range_eq_of_hardyShift_invariant
      Vᗮ hV_orth_ne (Submodule.isClosed_orthogonal V) hV_orth_inv
    have hθ_alg := hθ.mem_hardyMultiplierAlgebra
    have hV_eq : V = (TauCeti.toeplitz θ).rangeᗮ := by
      rw [hrange_θ, Submodule.orthogonal_orthogonal]
    have hθ_nc : IsNonconstantInnerMultiplier θ := by
      refine ⟨hθ, fun c hθc ↦ ?_⟩
      have hc0 : c ≠ 0 := by
        intro rfl
        have h1 := hθ.norm_eq_one
        rw [← TauCeti.norm_toeplitz, hθc, TauCeti.toeplitz_const,
          zero_smul ℂ (ContinuousLinearMap.id ℂ TauCeti.HardySpace), norm_zero] at h1
        exact zero_ne_one h1
      have htop : (TauCeti.toeplitz θ).range = ⊤ := by
        rw [hθc, TauCeti.toeplitz_const]
        exact LinearMap.range_eq_top.mpr fun x ↦ ⟨c⁻¹ • x, smul_inv_smul₀ hc0 x⟩
      have hV_bot : V = ⊥ := eq_bot_of_eq_range_orthogonal_top hV_eq htop
      rw [hV_bot, rank_bot] at hrank
      exact not_lt_of_ge zero_le_one hrank
    set Θ := (TauCeti.toeplitz θ (TauCeti.hardyBasis 0)).diskFunction
    by_cases hzero : ∃ α ∈ Metric.ball (0 : ℂ) 1, Θ α = 0
    · obtain ⟨α, hα, hΘα⟩ := hzero
      let k := TauCeti.HardySpace.reproducingKernel ⟨α, hα⟩
      have hk_V : k ∈ V := by
        rw [hV_eq]; rintro _ ⟨f, rfl⟩
        rw [inner_eq_zero_symm, TauCeti.HardySpace.inner_reproducingKernel]
        dsimp only [ContinuousLinearMap.coe_coe]
        rw [TauCeti.diskFunction_toeplitz_apply hθ_alg f (mem_ball_zero_iff.mp hα)]
        change Θ α * f.diskFunction α = 0
        rw [hΘα, zero_mul]
      have hk_eig : ((TauCeti.hardyShift)†) k =
          starRingEnd ℂ ((TauCeti.hardyShift (TauCeti.hardyBasis 0)).diskFunction α) • k := by
        rw [TauCeti.hardyShift_def]
        exact TauCeti.adjoint_toeplitz_reproducingKernel
          ((TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one) ⟨α, hα⟩
      exact exists_proper_of_eigenvector hV hrank hk_V
        (TauCeti.HardySpace.reproducingKernel_ne_zero ⟨α, hα⟩) hk_eig
    · push Not at hzero
      obtain ⟨η, hη, hη_sq⟩ := exists_inner_sq_eq_of_diskFunction_ne_zero hθ hzero
      have hη_alg := hη.mem_hardyMultiplierAlgebra
      have hcomp : TauCeti.toeplitz θ = (TauCeti.toeplitz η).comp (TauCeti.toeplitz η) := by
        have hm := TauCeti.hardyMultiplierHom.map_mul ⟨η, hη_alg⟩ ⟨η, hη_alg⟩
        simpa [TauCeti.hardyMultiplierHom_apply, hη_sq, ContinuousLinearMap.mul_def] using hm
      let Kη : Submodule ℂ TauCeti.HardySpace := (TauCeti.toeplitz η).rangeᗮ
      have hKη_le_V : Kη ≤ V := by
        rw [hV_eq]; refine Submodule.orthogonal_le ?_
        rintro _ ⟨f, rfl⟩
        refine ⟨TauCeti.toeplitz η f, ?_⟩
        change ((TauCeti.toeplitz η).comp (TauCeti.toeplitz η)) f = TauCeti.toeplitz θ f
        rw [hcomp]
      have hKη_inv : ((TauCeti.hardyShift)†).IsClosedInvariantSubspace Kη := by
        refine ⟨Submodule.isClosed_orthogonal _, fun f hf ↦ ?_⟩
        rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, Submodule.mem_orthogonal]
        rintro _ ⟨g, rfl⟩
        rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_right]
        have hcomm : TauCeti.hardyShift (TauCeti.toeplitz η g) =
            TauCeti.toeplitz η (TauCeti.hardyShift g) := by
          have hc := ((TauCeti.commute_toeplitz_fourierLp_one_iff η).mpr hη_alg).symm.eq
          simpa [TauCeti.hardyShift_def, mul_apply_eq_comp] using
            congrArg (fun L : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace ↦ L g) hc
        rw [hcomm]
        exact (Submodule.mem_orthogonal _ _).mp hf _ ⟨TauCeti.hardyShift g, rfl⟩
      have : CompleteSpace (TauCeti.toeplitz η).range :=
        (TauCeti.isClosed_range_toeplitz_of_isInnerMultiplier hη).completeSpace_coe
      have : CompleteSpace (TauCeti.toeplitz θ).range :=
        (TauCeti.isClosed_range_toeplitz_of_isInnerMultiplier hθ).completeSpace_coe
      have hKη_ne_bot : Kη ≠ ⊥ := fun hbot ↦ by
        have hsurj_η : Function.Surjective (TauCeti.toeplitz η) :=
          LinearMap.range_eq_top.mp (eq_top_of_orthogonal_eq_bot hbot)
        have hrange_θ_top : (TauCeti.toeplitz θ).range = ⊤ := by
          rw [hcomp]; exact LinearMap.range_eq_top.mpr (hsurj_η.comp hsurj_η)
        have hV_bot : V = ⊥ := eq_bot_of_eq_range_orthogonal_top hV_eq hrange_θ_top
        rw [hV_bot, rank_bot] at hrank
        exact not_lt_of_ge zero_le_one hrank
      have hKη_ne_V : Kη ≠ V := fun heq ↦ by
        have hrange_eq : (TauCeti.toeplitz η).range = (TauCeti.toeplitz θ).range := by
          rw [← Submodule.orthogonal_orthogonal (TauCeti.toeplitz η).range,
            ← Submodule.orthogonal_orthogonal (TauCeti.toeplitz θ).range, ← hV_eq, ← heq]
        have hmem : TauCeti.toeplitz η (TauCeti.hardyBasis 0) ∈ (TauCeti.toeplitz θ).range := by
          rw [← hrange_eq]; exact ⟨TauCeti.hardyBasis 0, rfl⟩
        rcases hmem with ⟨h, hh⟩
        have hh' : TauCeti.toeplitz η (TauCeti.toeplitz η h) =
            TauCeti.toeplitz η (TauCeti.hardyBasis 0) := by
          change ((TauCeti.toeplitz η).comp (TauCeti.toeplitz η)) h = _
          rw [← hcomp]; exact hh
        have he0_eq : TauCeti.hardyBasis 0 = TauCeti.toeplitz η h :=
          (TauCeti.isometry_toeplitz_of_isInnerMultiplier hη).injective hh'.symm
        have hh_norm : ‖h‖ = 1 := by
          rw [← TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier hη h, ← he0_eq,
            TauCeti.hardyBasis.orthonormal.1 0]
        have hh_d0 : ‖h.diskFunction 0‖ ≤ 1 := by
          simpa [hh_norm] using h.norm_diskFunction_le (by simp : ‖(0 : ℂ)‖ < 1)
        have hd0 := congrArg (fun u : TauCeti.HardySpace ↦ ‖u.diskFunction 0‖) he0_eq
        rw [TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero, norm_one,
          TauCeti.diskFunction_toeplitz_apply hη_alg h (by simp : ‖(0 : ℂ)‖ < 1), norm_mul] at hd0
        have hΘ0_eq : Θ 0 =
            ((TauCeti.toeplitz η (TauCeti.hardyBasis 0)).diskFunction 0) ^ 2 := by
          dsimp only [Θ]
          rw [hcomp, ContinuousLinearMap.comp_apply,
            TauCeti.diskFunction_toeplitz_apply hη_alg _ (by simp : ‖(0 : ℂ)‖ < 1), sq]
        have hΘ0_lt : ‖Θ 0‖ < 1 :=
          (isNonconstantInnerMultiplier_iff_forall_norm_diskFunction_lt_one hθ).mp hθ_nc 0
            (Metric.mem_ball_self zero_lt_one)
        rw [hΘ0_eq, norm_pow] at hΘ0_lt
        nlinarith [norm_nonneg ((TauCeti.toeplitz η (TauCeti.hardyBasis 0)).diskFunction 0)]
      let W : Submodule ℂ V := Kη.comap V.subtype
      have hW_map : W.map V.subtype = Kη := Submodule.map_comap_eq_self (by simpa using hKη_le_V)
      refine ⟨W, (ContinuousLinearMap.isClosedInvariantSubspace_map_subtype_iff hV W).mp
        (hW_map ▸ hKη_inv), fun hbot ↦ hKη_ne_bot ?_, fun htop ↦ hKη_ne_V ?_⟩
      · rw [← hW_map, hbot, Submodule.map_bot]
      · rw [← hW_map, htop, Submodule.map_top, Submodule.range_subtype]

/-- Infinite-dimensional corollary: every infinite-dimensional closed
`(TauCeti.hardyShift)†`-invariant subspace of `TauCeti.HardySpace` admits a proper nonzero closed
invariant subspace. -/
theorem exists_isProperNonzeroClosedInvariant_restrict_adjoint_hardyShift_of_not_finiteDimensional
    (V : Submodule ℂ TauCeti.HardySpace)
    (hV : ((TauCeti.hardyShift)†).IsClosedInvariantSubspace V)
    (hinf : ¬ FiniteDimensional ℂ V) :
    ∃ W : Submodule ℂ V,
      (((TauCeti.hardyShift)†).restrictInvariant hV.2).IsProperNonzeroClosedInvariant W := by
  classical
  refine exists_isProperNonzeroClosedInvariant_restrict_adjoint_hardyShift V hV ?_
  have haleph : Cardinal.aleph0 ≤ Module.rank ℂ V := by
    by_contra hlt; push Not at hlt
    exact hinf (Module.rank_lt_aleph0_iff.mp hlt)
  exact lt_of_lt_of_le Cardinal.one_lt_aleph0 haleph

/-- For every analytic multiplier `φ ∈ H^∞(𝕋)`, the one-dimensional subspace spanned by
`TauCeti.hardyBasis 0` is a proper nonzero closed `((TauCeti.toeplitz φ)†)`-invariant subspace of
`TauCeti.HardySpace`. -/
theorem isProperNonzeroClosedInvariant_span_hardyBasis_zero
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hφ : φ ∈ TauCeti.hardyMultiplierAlgebra) :
    ((TauCeti.toeplitz φ)†).IsProperNonzeroClosedInvariant
      (Submodule.span ℂ {TauCeti.hardyBasis 0}) := by
  let V₀ : Submodule ℂ TauCeti.HardySpace := Submodule.span ℂ {TauCeti.hardyBasis 0}
  refine ⟨⟨Submodule.isClosed_of_finiteDimensional V₀, fun x hx ↦ ?_⟩, fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, map_smul,
      adjoint_toeplitz_hardyBasis_zero hφ]
    exact V₀.smul_mem c (V₀.smul_mem _ (Submodule.mem_span_singleton_self _))
  · have he0 : TauCeti.hardyBasis 0 = 0 :=
      (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.mem_span_singleton_self _)
    have hn := TauCeti.hardyBasis.orthonormal.1 0
    rw [he0, norm_zero] at hn; exact zero_ne_one hn
  · have he1 : TauCeti.hardyBasis 1 ∈ V₀ := by dsimp only [V₀]; rw [htop]; exact Submodule.mem_top
    rcases Submodule.mem_span_singleton.mp he1 with ⟨c, hc⟩
    have h01 := congrArg (fun u ↦ ⟪TauCeti.hardyBasis 0, u⟫_ℂ) hc
    rw [inner_smul_right, inner_self_eq_one_of_norm_eq_one (TauCeti.hardyBasis.orthonormal.1 0),
      mul_one, TauCeti.hardyBasis.orthonormal.2 zero_ne_one] at h01
    rw [h01, zero_smul] at hc
    have hn := TauCeti.hardyBasis.orthonormal.1 1
    rw [← hc, norm_zero] at hn; exact zero_ne_one hn

/-- For every analytic multiplier `φ ∈ H^∞(𝕋)`, the restriction of `(TauCeti.toeplitz φ)†` to the
one-dimensional invariant subspace `ℂ ∙ TauCeti.hardyBasis 0` admits no proper nonzero closed
invariant subspace. -/
theorem not_exists_isProperNonzeroClosedInvariant_restrict_span_hardyBasis_zero
    {φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hinv : Submodule.span ℂ {TauCeti.hardyBasis 0} ∈
      Module.End.invtSubmodule ((TauCeti.toeplitz φ)†).toLinearMap) :
    ¬ ∃ W : Submodule ℂ (Submodule.span ℂ {TauCeti.hardyBasis 0}),
      (((TauCeti.toeplitz φ)†).restrictInvariant hinv).IsProperNonzeroClosedInvariant W := by
  classical
  rintro ⟨W, -, hW_bot, hW_top⟩
  let V₀ : Submodule ℂ TauCeti.HardySpace := Submodule.span ℂ {TauCeti.hardyBasis 0}
  have he0_ne : TauCeti.hardyBasis 0 ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [TauCeti.hardyBasis.orthonormal.1 0]; exact one_ne_zero)
  have hfin1 : Module.finrank ℂ V₀ = 1 := finrank_span_singleton he0_ne
  have : FiniteDimensional ℂ V₀ := Module.finite_of_finrank_pos (by omega)
  have : Nontrivial W := by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_bot
    exact ⟨⟨⟨w, hw⟩, 0, fun h ↦ hw0 (congrArg Subtype.val h)⟩⟩
  have hpos : 0 < Module.finrank ℂ W := Module.finrank_pos (R := ℂ) (M := W)
  have hle : Module.finrank ℂ W ≤ Module.finrank ℂ V₀ := Submodule.finrank_le W
  rw [hfin1] at hle
  exact hW_top (Submodule.eq_top_of_finrank_eq (by rw [hfin1]; omega))

end Reducibility

end Papers.arxiv_2309_03427
