module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Remy, Maria Suwińska, "On Gevrey
   regularity of solutions for inhomogeneous nonlinear moment partial differential equations",
   arXiv:2309.01702, https://arxiv.org/abs/2309.01702. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2309_01702.GevreySeries
public import Papers.arxiv_2309_01702.MomentDeriv
public import Papers.arxiv_2309_01702.MomentFunctions
public import Papers.arxiv_2309_01702.NewtonPolygon
public import Papers.arxiv_2309_01702.Polydisc
public import Papers.arxiv_2309_01702.RegularMoments

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Optimality Lower Bound and Generic Critical Gevrey Regularity

Formalizes Section 6.2 (`L1314–1445`) of Remy–Suwińska (`arXiv:2309.01702v1`,
`nonlinear_moment_PDE_V11.tex`), establishing that the critical Gevrey order `criticalValue eq`
cannot in general be improved:
* `Lemma 6.6` (`\label{ExFunction}`, `L1330–1340`): `exFunction`, `taylorCoeff_exFunction`,
  `extend_exFunction_eq_prod_tsum`, `extend_momentDerivMultiPolydisc_exFunction_zero`,
  `taylorCoeff_exFunction_pos`.
* `Lemma 6.8` (`\label{TechnicalLemmaEx}`, `L1430–1445`): `prod_shifted_ge_factorial`.
* Nonnegative-real Taylor coefficient algebra: `HasNonnegRealTaylorCoeffs` and its closure and
  monotonicity properties.
* `Proposition 6.7` (`\label{ex}`, `L1342–1428`): `criticalValue_eq_of_single_factor`,
  `momentTimeCoeff_lower_bound_of_exEq`, `not_isGevreyOrder_lt_criticalValue_of_exEq`, and
  non-vacuity witnesses `exists_optimality_data_of_exEq`, `exists_exEq_pde_witness`.

All declarations use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2309_01702

private lemma ofReal_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, ((f i : ℝ) : ℂ)) = ((∏ i ∈ s, f i : ℝ) : ℂ) :=
  (map_prod Complex.ofRealHom f s).symm

/-! ### Lemma 6.6: The Extremal Analytic Function `ℰ_m` -/

section ExFunctionSection

private lemma exCoordCoeff_pos {s : ℝ} {m : ℂ → ℂ} (hm : IsRegularMomentFunction s m)
    {a : ℝ} (ha : 0 < a) (j : ℕ) : 0 < a ^ j * (j.factorial : ℝ) ^ s / momentSeq m j :=
  div_pos (mul_pos (pow_pos ha j) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr j.factorial_pos) s))
    (hm.isMoment.momentSeq_pos j)

private lemma exCoordCoeff_le_one {s : ℝ} {m : ℂ → ℂ} (hm : IsRegularMomentFunction s m)
    {a : ℝ} (ha : 0 < a)
    (ha_le : ∀ j : ℕ, a * ((j : ℝ) + 1) ^ s ≤ momentSeq m (j + 1) / momentSeq m j) (j : ℕ) :
    a ^ j * (j.factorial : ℝ) ^ s / momentSeq m j ≤ 1 := by
  induction j with
  | zero => simp [hm.isMoment.momentSeq_zero]
  | succ j ih =>
    have hmj := hm.isMoment.momentSeq_pos j; have hmj1 := hm.isMoment.momentSeq_pos (j + 1)
    have hrat := div_pos hmj1 hmj
    have hfac : (((j + 1).factorial : ℝ)) ^ s = ((j : ℝ) + 1) ^ s * (j.factorial : ℝ) ^ s := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.mul_rpow (by positivity) (by positivity)]
    rw [show a ^ (j + 1) * (((j + 1).factorial : ℝ)) ^ s / momentSeq m (j + 1) =
        (a ^ j * (j.factorial : ℝ) ^ s / momentSeq m j) *
          (a * ((j : ℝ) + 1) ^ s / (momentSeq m (j + 1) / momentSeq m j)) by
      rw [pow_succ, hfac]; field_simp [hmj.ne', hmj1.ne']]
    simpa only [one_mul] using mul_le_mul ih ((div_le_one hrat).mpr (ha_le j))
      (div_nonneg (by positivity) hrat.le) zero_le_one

private lemma exFunction_norm_smul_le {N : ℕ} {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ}
    (hm : ∀ d, IsRegularMomentFunction (s d) (m d)) {a : Fin N → ℝ} (ha : ∀ d, 0 < a d)
    (ha_le : ∀ (d : Fin N) (j : ℕ),
      a d * ((j : ℝ) + 1) ^ (s d) ≤ momentSeq (m d) (j + 1) / momentSeq (m d) j)
    (α : Fin N → ℕ) :
    ‖(∏ d : Fin N, (1 : ℂ) ^ α d) • ∏ d : Fin N, ((a d ^ α d * ((α d).factorial : ℝ) ^ (s d) /
        momentSeq (m d) (α d) : ℝ) : ℂ)‖ ≤ 1 := by
  simp only [one_pow, Finset.prod_const_one, one_smul, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun d _ ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (exCoordCoeff_pos (hm d) (ha d) (α d)).le]
  exact exCoordCoeff_le_one (hm d) (ha d) (ha_le d) (α d)

private lemma exFunction_diff {N : ℕ} {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ}
    (hm : ∀ d, IsRegularMomentFunction (s d) (m d)) {a : Fin N → ℝ} (ha : ∀ d, 0 < a d)
    (ha_le : ∀ (d : Fin N) (j : ℕ),
      a d * ((j : ℝ) + 1) ^ (s d) ≤ momentSeq (m d) (j + 1) / momentSeq (m d) j) :
    DifferentiableOn ℂ (fun z : Fin N → ℂ ↦ ∑' α : Fin N → ℕ, (∏ d : Fin N, z d ^ α d) *
        ∏ d : Fin N, ((a d ^ α d * ((α d).factorial : ℝ) ^ (s d) /
          momentSeq (m d) (α d) : ℝ) : ℂ)) (polydisc (fun _ : Fin N ↦ (1 : ℝ))) := by
  have hd := Complex.differentiableOn_monomial_tsum_of_norm_smul_le
    (exFunction_norm_smul_le hm ha ha_le)
  have hball : (Set.univ.pi fun _ : Fin N ↦ ball (0 : ℂ) ‖(1 : ℂ)‖) =
      (polydisc (fun _ : Fin N ↦ (1 : ℝ)) : Set (Fin N → ℂ)) := by rw [coe_polydisc]; simp
  simpa only [smul_eq_mul] using hball ▸ hd

/-- **Lemma 6.6 (`\label{ExFunction}`, `L1330–1340`)**: The extremal analytic function
`ℰ_m(x) = ∏_{d=1}^N ∑_{j ≥ 0} a_d^j j!^{s_d} x_d^j / m_d(j)` on the unit polydisc `D_{1,…,1}`. -/
noncomputable def exFunction {N : ℕ} {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ}
    (hm : ∀ d, IsRegularMomentFunction (s d) (m d)) {a : Fin N → ℝ} (ha : ∀ d, 0 < a d)
    (ha_le : ∀ (d : Fin N) (j : ℕ),
      a d * ((j : ℝ) + 1) ^ (s d) ≤ momentSeq (m d) (j + 1) / momentSeq (m d) j) :
    HolomorphicPolydisc (fun _ : Fin N ↦ (1 : ℝ)) :=
  HolomorphicOn.of (polydisc (fun _ : Fin N ↦ (1 : ℝ))) _ (exFunction_diff hm ha ha_le)

/-- Exact multivariate Taylor coefficients of `exFunction` at `0`. -/
@[simp]
theorem taylorCoeff_exFunction {N : ℕ} {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ}
    (hm : ∀ d, IsRegularMomentFunction (s d) (m d)) {a : Fin N → ℝ} (ha : ∀ d, 0 < a d)
    (ha_le : ∀ (d : Fin N) (j : ℕ),
      a d * ((j : ℝ) + 1) ^ (s d) ≤ momentSeq (m d) (j + 1) / momentSeq (m d) j)
    (β : Fin N → ℕ) :
    taylorCoeff (exFunction hm ha ha_le) β = ∏ d : Fin N,
      ((a d ^ β d * ((β d).factorial : ℝ) ^ (s d) / momentSeq (m d) (β d) : ℝ) : ℂ) := by
  have hEq : (fun α : Fin N → ℕ ↦ ∏ d : Fin N, ((a d ^ α d * ((α d).factorial : ℝ) ^ (s d) /
      momentSeq (m d) (α d) : ℝ) : ℂ)) = taylorCoeff (exFunction hm ha ha_le) := by
    refine eq_taylorCoeff_of_hasSum (fun _ ↦ zero_lt_one) (exFunction hm ha ha_le) fun z hz ↦ ?_
    rw [exFunction, HolomorphicOn.extend_of_mem _ _ hz]
    simpa only [smul_eq_mul] using (Complex.summable_norm_monomial_of_norm_smul_le
      (exFunction_norm_smul_le hm ha ha_le)
      (fun d ↦ by simpa using mem_polydisc_iff.mp hz d)).of_norm.hasSum
  exact (congrFun hEq β).symm

/-- Product-of-series representation of `exFunction` on `D_{1,…,1}` (`L1332`). -/
theorem extend_exFunction_eq_prod_tsum {N : ℕ} {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ}
    (hm : ∀ d, IsRegularMomentFunction (s d) (m d)) {a : Fin N → ℝ} (ha : ∀ d, 0 < a d)
    (ha_le : ∀ (d : Fin N) (j : ℕ),
      a d * ((j : ℝ) + 1) ^ (s d) ≤ momentSeq (m d) (j + 1) / momentSeq (m d) j)
    {x : Fin N → ℂ} (hx : x ∈ polydisc (fun _ : Fin N ↦ (1 : ℝ))) :
    HolomorphicOn.extend (exFunction hm ha ha_le) x = ∏ d : Fin N, ∑' j : ℕ,
      ((a d ^ j * (j.factorial : ℝ) ^ (s d) / momentSeq (m d) j : ℝ) : ℂ) * x d ^ j := by
  have hnorm (d : Fin N) : Summable fun j : ℕ ↦
      ‖((a d ^ j * (j.factorial : ℝ) ^ (s d) / momentSeq (m d) j : ℝ) : ℂ) * x d ^ j‖ := by
    refine (summable_geometric_of_lt_one (norm_nonneg _)
      (mem_polydisc_iff.mp hx d)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (exCoordCoeff_pos (hm d) (ha d) j).le]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) j)
      (exCoordCoeff_le_one (hm d) (ha d) (ha_le d) j)
  rw [TauCeti.prod_tsum_of_summable_norm hnorm, ← (hasSum_taylorCoeff _ hx).tsum_eq]
  refine tsum_congr fun β ↦ ?_
  rw [taylorCoeff_exFunction, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun d _ ↦ by ring

/-- Value at `0` of `∂_{m;x}^q (exFunction)` (`L1405`). -/
theorem extend_momentDerivMultiPolydisc_exFunction_zero {N : ℕ} {s : Fin N → ℝ}
    {m : Fin N → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    {a : Fin N → ℝ} (ha : ∀ d, 0 < a d)
    (ha_le : ∀ (d : Fin N) (j : ℕ),
      a d * ((j : ℝ) + 1) ^ (s d) ≤ momentSeq (m d) (j + 1) / momentSeq (m d) j)
    (q : Fin N → ℕ) :
    HolomorphicOn.extend
        (momentDerivMultiPolydisc hm (fun _ ↦ zero_lt_one) q (exFunction hm ha ha_le)) 0 =
      ∏ d : Fin N, ((a d ^ q d * ((q d).factorial : ℝ) ^ (s d) : ℝ) : ℂ) := by
  rw [← taylorCoeff_zero_index, taylorCoeff_momentDerivMultiPolydisc, taylorCoeff_exFunction]
  simp only [Pi.zero_apply, zero_add, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  rw [(hm d).isMoment.momentSeq_zero, div_one, ← Complex.ofReal_mul]
  congr 1; exact mul_div_cancel₀ _ ((hm d).isMoment.momentSeq_ne_zero (q d))

/-- Every multivariate Taylor coefficient of `exFunction` is strictly positive real. -/
theorem taylorCoeff_exFunction_pos {N : ℕ} {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ}
    (hm : ∀ d, IsRegularMomentFunction (s d) (m d)) {a : Fin N → ℝ} (ha : ∀ d, 0 < a d)
    (ha_le : ∀ (d : Fin N) (j : ℕ),
      a d * ((j : ℝ) + 1) ^ (s d) ≤ momentSeq (m d) (j + 1) / momentSeq (m d) j)
    (β : Fin N → ℕ) :
    (taylorCoeff (exFunction hm ha ha_le) β).im = 0 ∧
      0 < (taylorCoeff (exFunction hm ha ha_le) β).re := by
  rw [taylorCoeff_exFunction, ofReal_prod, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, Finset.prod_pos fun d _ ↦ exCoordCoeff_pos (hm d) (ha d) (β d)⟩

end ExFunctionSection

/-! ### Lemma 6.8: Shifted Factorial Product Inequality -/

section TechnicalLemmaExSection

private lemma factorial_mul_prod_Icc (m v : ℕ) :
    m.factorial * ∏ ℓ ∈ Finset.Icc 1 v, (m + ℓ) = (m + v).factorial := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ v + 1), ← mul_assoc, ih, ← add_assoc,
      mul_comm ((m + v).factorial), ← Nat.factorial_succ]

private lemma prod_range_prod_Icc_eq_factorial (j v : ℕ) :
    ∏ k ∈ Finset.range j, ∏ ℓ ∈ Finset.Icc 1 v, (k * v + ℓ) = (j * v).factorial := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.prod_range_succ, ih, factorial_mul_prod_Icc, Nat.succ_mul]

/-- **Lemma 6.8 (`\label{TechnicalLemmaEx}`, `L1430–1445`)**:
`(j * v)! ≤ ∏_{k=0}^{j-1} ∏_{ℓ=1}^v (k (v + a) + ℓ)` for all `j, v, a : ℕ`. -/
theorem prod_shifted_ge_factorial (j v a : ℕ) :
    (j * v).factorial ≤ ∏ k ∈ Finset.range j, ∏ ℓ ∈ Finset.Icc 1 v, (k * (v + a) + ℓ) := by
  rw [← prod_range_prod_Icc_eq_factorial j v]
  exact Finset.prod_le_prod fun _ _ ↦ Finset.prod_le_prod fun _ _ ↦ by nlinarith

end TechnicalLemmaExSection

/-! ### Nonnegative-Real Taylor Coefficient Helper API -/

section NonnegRealTaylorCoeffs

/-- Predicate stating that all multivariate Taylor coefficients of `f` at `0` are nonnegative real
numbers (`im = 0 ∧ 0 ≤ re`). -/
def HasNonnegRealTaylorCoeffs {N : ℕ} {ρ : Fin N → ℝ} (f : HolomorphicPolydisc ρ) : Prop :=
  ∀ β : Fin N → ℕ, (taylorCoeff f β).im = 0 ∧ 0 ≤ (taylorCoeff f β).re

/-- Definitional unfolding of `HasNonnegRealTaylorCoeffs`. -/
theorem hasNonnegRealTaylorCoeffs_def {N : ℕ} {ρ : Fin N → ℝ} (f : HolomorphicPolydisc ρ) :
    HasNonnegRealTaylorCoeffs f ↔
      ∀ β : Fin N → ℕ, (taylorCoeff f β).im = 0 ∧ 0 ≤ (taylorCoeff f β).re := by
  rw [HasNonnegRealTaylorCoeffs]

/-- Exact evaluation at `0` of `momentDerivMultiPolydisc hm hρ ℓ f` via `taylorCoeff f ℓ`. -/
theorem extend_momentDerivMultiPolydisc_zero {N : ℕ} {ρ : Fin N → ℝ}
    {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    (hρ : ∀ d, 0 < ρ d) (ℓ : Fin N → ℕ) (f : HolomorphicPolydisc ρ) :
    HolomorphicOn.extend (momentDerivMultiPolydisc hm hρ ℓ f) 0 =
      ((∏ d : Fin N, momentSeq (m d) (ℓ d) : ℝ) : ℂ) * taylorCoeff f ℓ := by
  rw [← taylorCoeff_zero_index, taylorCoeff_momentDerivMultiPolydisc]
  simp only [Pi.zero_apply, zero_add]; rw [ofReal_prod]; congr 2
  exact Finset.prod_congr rfl fun d _ ↦ by rw [(hm d).isMoment.momentSeq_zero, div_one]

private lemma ofReal_mul_im_eq {c : ℝ} (hc : 0 < c) (z : ℂ) :
    ((c : ℂ) * z).im = 0 ↔ z.im = 0 := by
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hc.ne', fun h ↦ mul_eq_zero_of_right c h⟩

/-- Characterization of `HasNonnegRealTaylorCoeffs f` by nonnegativity of all spatial moment
derivatives `∂_{m;x}^ℓ f` at `0`. -/
theorem hasNonnegRealTaylorCoeffs_iff_momentDeriv {N : ℕ} {ρ : Fin N → ℝ}
    {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    (hρ : ∀ d, 0 < ρ d) (f : HolomorphicPolydisc ρ) :
    HasNonnegRealTaylorCoeffs f ↔ ∀ ℓ : Fin N → ℕ,
      (HolomorphicOn.extend (momentDerivMultiPolydisc hm hρ ℓ f) 0).im = 0 ∧
        0 ≤ (HolomorphicOn.extend (momentDerivMultiPolydisc hm hρ ℓ f) 0).re := by
  rw [hasNonnegRealTaylorCoeffs_def]
  refine forall_congr' fun ℓ ↦ ?_
  have hc : 0 < ∏ d : Fin N, momentSeq (m d) (ℓ d) :=
    Finset.prod_pos fun d _ ↦ (hm d).isMoment.momentSeq_pos (ℓ d)
  rw [extend_momentDerivMultiPolydisc_zero hm hρ ℓ f, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ofReal_mul_im_eq hc]
  exact and_congr Iff.rfl ⟨fun h ↦ mul_nonneg hc.le h, fun h ↦ nonneg_of_mul_nonneg_right h hc⟩

/-- Characterization of strict positivity of all Taylor coefficients via `∂_{m;x}^ℓ f(0)`. -/
theorem forall_taylorCoeff_pos_iff_momentDeriv {N : ℕ} {ρ : Fin N → ℝ}
    {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    (hρ : ∀ d, 0 < ρ d) (f : HolomorphicPolydisc ρ) :
    (∀ β : Fin N → ℕ, (taylorCoeff f β).im = 0 ∧ 0 < (taylorCoeff f β).re) ↔
      ∀ ℓ : Fin N → ℕ,
        (HolomorphicOn.extend (momentDerivMultiPolydisc hm hρ ℓ f) 0).im = 0 ∧
          0 < (HolomorphicOn.extend (momentDerivMultiPolydisc hm hρ ℓ f) 0).re := by
  refine forall_congr' fun ℓ ↦ ?_
  have hc : 0 < ∏ d : Fin N, momentSeq (m d) (ℓ d) :=
    Finset.prod_pos fun d _ ↦ (hm d).isMoment.momentSeq_pos (ℓ d)
  rw [extend_momentDerivMultiPolydisc_zero hm hρ ℓ f, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ofReal_mul_im_eq hc]
  exact and_congr Iff.rfl ⟨fun h ↦ mul_pos hc h, fun h ↦ pos_of_mul_pos_right h hc.le⟩

theorem hasNonnegRealTaylorCoeffs_exFunction {N : ℕ} {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ}
    (hm : ∀ d, IsRegularMomentFunction (s d) (m d)) {a : Fin N → ℝ} (ha : ∀ d, 0 < a d)
    (ha_le : ∀ (d : Fin N) (j : ℕ),
      a d * ((j : ℝ) + 1) ^ (s d) ≤ momentSeq (m d) (j + 1) / momentSeq (m d) j) :
    HasNonnegRealTaylorCoeffs (exFunction hm ha ha_le) :=
  fun β ↦ ⟨(taylorCoeff_exFunction_pos hm ha ha_le β).1,
    (taylorCoeff_exFunction_pos hm ha ha_le β).2.le⟩

theorem hasNonnegRealTaylorCoeffs_zero {N : ℕ} {ρ : Fin N → ℝ} :
    HasNonnegRealTaylorCoeffs (0 : HolomorphicPolydisc ρ) := fun _ ↦ by simp

theorem hasNonnegRealTaylorCoeffs_algebraMap {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d)
    {c : ℝ} (hc : 0 ≤ c) :
    HasNonnegRealTaylorCoeffs (algebraMap ℂ (HolomorphicPolydisc ρ) (c : ℂ)) := fun β ↦ by
  rw [taylorCoeff_algebraMap hρ]; split_ifs <;> simp [hc]

theorem HasNonnegRealTaylorCoeffs.add {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d)
    {f g : HolomorphicPolydisc ρ} (hf : HasNonnegRealTaylorCoeffs f)
    (hg : HasNonnegRealTaylorCoeffs g) : HasNonnegRealTaylorCoeffs (f + g) := fun β ↦ by
  rw [taylorCoeff_add hρ]; exact ⟨by simp [(hf β).1, (hg β).1], add_nonneg (hf β).2 (hg β).2⟩

theorem HasNonnegRealTaylorCoeffs.smul {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d)
    {c : ℝ} (hc : 0 ≤ c) {f : HolomorphicPolydisc ρ} (hf : HasNonnegRealTaylorCoeffs f) :
    HasNonnegRealTaylorCoeffs (((c : ℝ) : ℂ) • f) := fun β ↦ by
  rw [taylorCoeff_smul hρ]
  exact ⟨by simp [Complex.mul_im, (hf β).1], by simpa [Complex.mul_re] using mul_nonneg hc (hf β).2⟩

theorem HasNonnegRealTaylorCoeffs.mul {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d)
    {f g : HolomorphicPolydisc ρ} (hf : HasNonnegRealTaylorCoeffs f)
    (hg : HasNonnegRealTaylorCoeffs g) : HasNonnegRealTaylorCoeffs (f * g) := by
  classical
  intro β; rw [taylorCoeff_mul hρ, Complex.im_sum, Complex.re_sum]
  refine ⟨Finset.sum_eq_zero fun p _ ↦ by rw [Complex.mul_im, (hf p.1).1, (hg p.2).1]; ring,
    Finset.sum_nonneg fun p _ ↦ ?_⟩
  rw [Complex.mul_re, (hf p.1).1, (hg p.2).1, mul_zero, sub_zero]
  exact mul_nonneg (hf p.1).2 (hg p.2).2

theorem hasNonnegRealTaylorCoeffs_sum {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d)
    {ι : Type*} (s : Finset ι) (f : ι → HolomorphicPolydisc ρ)
    (hf : ∀ i ∈ s, HasNonnegRealTaylorCoeffs (f i)) :
    HasNonnegRealTaylorCoeffs (∑ i ∈ s, f i) :=
  Finset.sum_induction f HasNonnegRealTaylorCoeffs (fun _ _ ha hb ↦ ha.add hρ hb)
    hasNonnegRealTaylorCoeffs_zero hf

theorem hasNonnegRealTaylorCoeffs_prod {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ d, 0 < ρ d)
    {ι : Type*} (s : Finset ι) (f : ι → HolomorphicPolydisc ρ)
    (hf : ∀ i ∈ s, HasNonnegRealTaylorCoeffs (f i)) :
    HasNonnegRealTaylorCoeffs (∏ i ∈ s, f i) :=
  Finset.prod_induction f HasNonnegRealTaylorCoeffs (fun _ _ ha hb ↦ ha.mul hρ hb)
    (by simpa [Algebra.algebraMap_eq_smul_one] using
      hasNonnegRealTaylorCoeffs_algebraMap hρ zero_le_one) hf

theorem HasNonnegRealTaylorCoeffs.momentDerivMulti {N : ℕ} {ρ : Fin N → ℝ}
    {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    (hρ : ∀ d, 0 < ρ d) (q : Fin N → ℕ) {f : HolomorphicPolydisc ρ}
    (hf : HasNonnegRealTaylorCoeffs f) :
    HasNonnegRealTaylorCoeffs (momentDerivMultiPolydisc hm hρ q f) := fun β ↦ by
  rw [taylorCoeff_momentDerivMultiPolydisc, ofReal_prod]
  have hnn : 0 ≤ ∏ d : Fin N, momentSeq (m d) (β d + q d) / momentSeq (m d) (β d) :=
    Finset.prod_nonneg fun d _ ↦
      div_nonneg ((hm d).isMoment.momentSeq_pos _).le ((hm d).isMoment.momentSeq_pos _).le
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    (hf (β + q)).1, mul_zero, zero_mul, add_zero, sub_zero]
  exact ⟨trivial, mul_nonneg hnn (hf (β + q)).2⟩

theorem HasNonnegRealTaylorCoeffs.restrict {N : ℕ} {ρ₁ ρ₂ : Fin N → ℝ}
    (hρ₁ : ∀ d, 0 < ρ₁ d) (hle : ∀ d, ρ₁ d ≤ ρ₂ d) {f : HolomorphicPolydisc ρ₂}
    (hf : HasNonnegRealTaylorCoeffs f) :
    HasNonnegRealTaylorCoeffs (HolomorphicOn.restrict (polydisc_mono hle) f) := fun β ↦ by
  rw [taylorCoeff_restrict hρ₁ hle f β]; exact hf β

theorem HasNonnegRealTaylorCoeffs.re_extend_momentDeriv_nonneg {N : ℕ} {ρ : Fin N → ℝ}
    {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    (hρ : ∀ d, 0 < ρ d) (q : Fin N → ℕ) {f : HolomorphicPolydisc ρ}
    (hf : HasNonnegRealTaylorCoeffs f) :
    0 ≤ (HolomorphicOn.extend (momentDerivMultiPolydisc hm hρ q f) 0).re :=
  ((hasNonnegRealTaylorCoeffs_iff_momentDeriv hm hρ f).mp hf q).2

/-- Monotonicity at `0` under multiplication by a function with nonnegative-real Taylor
coefficients (`L1388`, `L1400`). -/
theorem HasNonnegRealTaylorCoeffs.re_mul_momentDeriv_le {N : ℕ} {ρ : Fin N → ℝ}
    {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    (hρ : ∀ d, 0 < ρ d) (q : Fin N → ℕ) {f g : HolomorphicPolydisc ρ}
    (hf : HasNonnegRealTaylorCoeffs f) (hg : HasNonnegRealTaylorCoeffs g) :
    (taylorCoeff f 0).re * (taylorCoeff (momentDerivMultiPolydisc hm hρ q g) 0).re ≤
      (taylorCoeff (momentDerivMultiPolydisc hm hρ q (f * g)) 0).re := by
  classical
  let c : ℝ := ∏ d : Fin N, momentSeq (m d) (q d)
  have hc : 0 ≤ c := Finset.prod_nonneg fun d _ ↦ ((hm d).isMoment.momentSeq_pos (q d)).le
  have hext (h : HolomorphicPolydisc ρ) :
      (taylorCoeff (momentDerivMultiPolydisc hm hρ q h) 0).re = c * (taylorCoeff h q).re := by
    rw [taylorCoeff_zero_index, extend_momentDerivMultiPolydisc_zero hm hρ q h, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hext g, hext (f * g), ← mul_assoc, mul_comm (taylorCoeff f 0).re c, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [taylorCoeff_mul hρ, Complex.re_sum]
  let p₀ : (Fin N →₀ ℕ) × (Fin N →₀ ℕ) := (0, Finsupp.equivFunOnFinite.symm q)
  have hp₀ : (taylorCoeff f 0).re * (taylorCoeff g q).re =
      (taylorCoeff f p₀.1 * taylorCoeff g p₀.2).re := by
    rw [show (p₀.1 : Fin N → ℕ) = 0 from rfl,
      show (p₀.2 : Fin N → ℕ) = q from funext fun d ↦ by simp [p₀],
      Complex.mul_re, (hf 0).1, (hg q).1, mul_zero, sub_zero]
  rw [hp₀]
  refine Finset.single_le_sum (f := fun p : (Fin N →₀ ℕ) × (Fin N →₀ ℕ) ↦
      (taylorCoeff f p.1 * taylorCoeff g p.2).re) (fun p _ ↦ ?_) (by simp [p₀])
  rw [Complex.mul_re, (hf p.1).1, (hg p.2).1, mul_zero, sub_zero]
  exact mul_nonneg (hf p.1).2 (hg p.2).2

/-- `HolomorphicOn.extend` version of `re_mul_momentDeriv_le` at `0`. -/
theorem HasNonnegRealTaylorCoeffs.re_extend_mul_momentDeriv_le {N : ℕ} {ρ : Fin N → ℝ}
    {s : Fin N → ℝ} {m : Fin N → ℂ → ℂ} (hm : ∀ d, IsRegularMomentFunction (s d) (m d))
    (hρ : ∀ d, 0 < ρ d) (q : Fin N → ℕ) {f g : HolomorphicPolydisc ρ}
    (hf : HasNonnegRealTaylorCoeffs f) (hg : HasNonnegRealTaylorCoeffs g) :
    (HolomorphicOn.extend f 0).re *
        (HolomorphicOn.extend (momentDerivMultiPolydisc hm hρ q g) 0).re ≤
      (HolomorphicOn.extend (momentDerivMultiPolydisc hm hρ q (f * g)) 0).re := by
  rw [← taylorCoeff_zero_index f, ← taylorCoeff_zero_index (momentDerivMultiPolydisc hm hρ q g),
    ← taylorCoeff_zero_index (momentDerivMultiPolydisc hm hρ q (f * g))]
  exact hf.re_mul_momentDeriv_le hm hρ q hg

end NonnegRealTaylorCoeffs

/-! ### Proposition 6.7: Lower Bound on Critical Gevrey Order -/

section Proposition67

private lemma extend_sum_of_mem {N : ℕ} {ρ : Fin N → ℝ} {ι : Type*}
    (s : Finset ι) (f : ι → HolomorphicPolydisc ρ) {x : Fin N → ℂ} (hx : x ∈ polydisc ρ) :
    HolomorphicOn.extend (∑ p ∈ s, f p) x = ∑ p ∈ s, HolomorphicOn.extend (f p) x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, HolomorphicOn.extend_add _ _ hx, ih]

/-- **Critical value formula (`L1380`)**: under the single-factor structure of `k_star`,
`σ_c = (s₀ i* + ∑ d, s_d q*_d - s₀ κ) / (κ + v* - i*)`. -/
theorem criticalValue_eq_of_single_factor {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (_hAss1 : SatisfiesAss1 eq) (hS : (slopeTerms eq).Nonempty)
    {k_star : Fin eq.numTerms} (_hk_star : k_star ∈ slopeTerms eq)
    (hmin : minSlope eq hS = edgeSlope eq k_star)
    {ℓ_star : Fin (eq.terms k_star).n}
    (hℓ_other : ∀ ℓ ≠ ℓ_star, (eq.terms k_star).i ℓ = 0 ∧ (eq.terms k_star).q ℓ = 0)
    (hr_star : (eq.terms k_star).r ℓ_star = 1) :
    criticalValue eq = (eq.s₀ * ((eq.terms k_star).i ℓ_star : ℝ) +
        ∑ d : Fin N, eq.s d * ((eq.terms k_star).q ℓ_star d : ℝ) - eq.s₀ * (eq.κ : ℝ)) /
      ((eq.κ : ℝ) + ((eq.terms k_star).v : ℝ) - ((eq.terms k_star).i ℓ_star : ℝ)) := by
  rw [criticalValue_of_nonempty eq hS, hmin, edgeSlope_def, inv_div]
  have hX : termX eq k_star = eq.s₀ * ((eq.terms k_star).i ℓ_star : ℝ) +
      ∑ d : Fin N, eq.s d * ((eq.terms k_star).q ℓ_star d : ℝ) := by
    rw [termX_def, Finset.sum_eq_single ℓ_star
      (fun ℓ _ hℓ ↦ by simp [(hℓ_other ℓ hℓ).1, (hℓ_other ℓ hℓ).2, weightedOrder_def])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [hr_star, Nat.cast_one, mul_one, one_mul, weightedOrder_def]
  have hY : termY (eq.terms k_star) =
      ((eq.terms k_star).v : ℝ) - ((eq.terms k_star).i ℓ_star : ℝ) := by
    rw [termY_def, Finset.sum_eq_single ℓ_star
      (fun ℓ _ hℓ ↦ by simp [(hℓ_other ℓ hℓ).1]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [hr_star]
  rw [hX, hY]; ring

private lemma momentTimeCoeff_algebraMap_coeff {N : ℕ} [NeZero N] (eq : NonlinearMomentPDE N)
    (c : ℝ) (j₀ : ℕ) :
    momentTimeCoeff eq.m₀ (ofAnalyticSpacetime eq.hρ₀ eq.hρ
        (algebraMap ℂ (HolomorphicPolydisc (Fin.cons eq.ρ₀ eq.ρ)) (c : ℂ))) j₀ =
      if j₀ = 0 then algebraMap ℂ (HolomorphicPolydisc eq.ρ) (c : ℂ) else 0 := by
  rw [AlgHom.commutes, momentTimeCoeff_def, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
  split_ifs with hj
  · subst hj; rw [eq.hm₀.isMoment.momentSeq_zero]; simp
  · simp

private lemma hasNonnegRealTaylorCoeffs_pdeRecursionSummand {N : ℕ} [NeZero N]
    {eq : NonlinearMomentPDE N} {c_coeff : Fin eq.numTerms → ℝ} (hc_pos : ∀ k, 0 < c_coeff k)
    (hcoeff : ∀ k, (eq.terms k).coeff =
      algebraMap ℂ (HolomorphicPolydisc (Fin.cons eq.ρ₀ eq.ρ)) (c_coeff k : ℂ))
    {u : PowerSeries (HolomorphicPolydisc eq.ρ)}
    (k : Fin eq.numTerms) (j : ℕ) (idx : Fin (termTotalOrder (eq.terms k) + 1) → ℕ)
    (hu : ∀ a : Fin (termTotalOrder (eq.terms k)), HasNonnegRealTaylorCoeffs
      (momentTimeCoeff eq.m₀ u (idx a.succ + (eq.terms k).i (termFactorIndex (eq.terms k) a)))) :
    HasNonnegRealTaylorCoeffs
      (pdeRecursionSummand eq (eq.terms k) j (momentTimeCoeff eq.m₀ u) idx) := by
  rw [pdeRecursionSummand_def]
  refine HasNonnegRealTaylorCoeffs.smul eq.hρ (momentMultinomial_pos eq.hm₀.isMoment j idx).le
    (HasNonnegRealTaylorCoeffs.mul eq.hρ ?_ (hasNonnegRealTaylorCoeffs_prod eq.hρ Finset.univ _
      fun a _ ↦ (hu a).momentDerivMulti eq.hm eq.hρ _))
  rw [hcoeff k, momentTimeCoeff_algebraMap_coeff]
  split_ifs
  · exact hasNonnegRealTaylorCoeffs_algebraMap eq.hρ (hc_pos k).le
  · exact hasNonnegRealTaylorCoeffs_zero

private lemma hasNonnegRealTaylorCoeffs_momentTimeCoeff {N : ℕ} [NeZero N]
    {eq : NonlinearMomentPDE N} {c_coeff : Fin eq.numTerms → ℝ} (hc_pos : ∀ k, 0 < c_coeff k)
    (hcoeff : ∀ k, (eq.terms k).coeff =
      algebraMap ℂ (HolomorphicPolydisc (Fin.cons eq.ρ₀ eq.ρ)) (c_coeff k : ℂ))
    {φ : Fin eq.κ → HolomorphicPolydisc eq.ρ}
    (hφ : ∀ j : Fin eq.κ, HasNonnegRealTaylorCoeffs (φ j))
    {f u : PowerSeries (HolomorphicPolydisc eq.ρ)}
    (hf : ∀ j : ℕ, HasNonnegRealTaylorCoeffs (momentTimeCoeff eq.m₀ f j))
    (hsol : IsFormalSolution eq φ f u) (j : ℕ) :
    HasNonnegRealTaylorCoeffs (momentTimeCoeff eq.m₀ u j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hj : j < eq.κ
    · rw [((isFormalSolution_iff_recursion eq φ f u).mp hsol).1 ⟨j, hj⟩]; exact hφ ⟨j, hj⟩
    · rw [← Nat.sub_add_cancel (not_lt.mp hj), eq_recursion hsol (j - eq.κ)]
      refine (hf (j - eq.κ)).add eq.hρ (hasNonnegRealTaylorCoeffs_sum eq.hρ Finset.univ _
        fun k _ ↦ ?_)
      by_cases hv : (eq.terms k).v ≤ j - eq.κ
      · rw [pdeRecursionTermSum_of_le eq (eq.terms k) hv]
        refine hasNonnegRealTaylorCoeffs_sum eq.hρ _ _ fun idx hidx ↦
          hasNonnegRealTaylorCoeffs_pdeRecursionSummand hc_pos hcoeff k (j - eq.κ) idx fun a ↦
            ih _ ?_
        have hle : idx a.succ ≤ j - eq.κ - (eq.terms k).v :=
          (Finset.mem_finsuppAntidiag.mp hidx).1 ▸
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a.succ)
        have hi := (eq.terms k).hi (termFactorIndex (eq.terms k) a); omega
      · rw [pdeRecursionTermSum_of_lt eq (eq.terms k) (not_le.mp hv)]
        exact hasNonnegRealTaylorCoeffs_zero

private lemma existsUnique_termFactorIndex_eq {N κ : ℕ} {ρ₀ : ℝ} {ρ : Fin N → ℝ}
    (t : MomentPdeTerm N κ ρ₀ ρ) {ℓ_star : Fin t.n} (hr : t.r ℓ_star = 1) :
    ∃! a_star : Fin (termTotalOrder t), termFactorIndex t a_star = ℓ_star := by
  let z₀ : Fin (t.r ℓ_star) := ⟨0, by rw [hr]; exact zero_lt_one⟩
  let a_star := Fin.cast (termTotalOrder_def t).symm (finSigmaFinEquiv ⟨ℓ_star, z₀⟩)
  refine ⟨a_star, by simp [a_star, termFactorIndex_def], fun a ha ↦ Fin.ext ?_⟩
  dsimp only at ha; rw [termFactorIndex_def] at ha
  have hcast : Fin.cast (termTotalOrder_def t) a = finSigmaFinEquiv ⟨ℓ_star, z₀⟩ := by
    apply finSigmaFinEquiv.symm.injective; rw [finSigmaFinEquiv.symm_apply_apply]
    rcases hp : finSigmaFinEquiv.symm (Fin.cast (termTotalOrder_def t) a) with ⟨ℓ, y⟩
    obtain rfl : ℓ = ℓ_star := by simpa [hp] using ha
    exact congrArg (Sigma.mk ℓ) (Fin.ext (by have := y.isLt; simp [z₀]; omega))
  simpa [a_star] using congrArg Fin.val hcast

private lemma momentSeq_add_div_ge {s a : ℝ} {m : ℂ → ℂ} (hm : IsMomentFunction s m)
    (ha_le : ∀ n : ℕ, a * ((n : ℝ) + 1) ^ s ≤ momentSeq m (n + 1) / momentSeq m n)
    (n v : ℕ) (ha0 : 0 ≤ a) :
    a ^ v * (∏ ℓ ∈ Finset.Icc 1 v, ((n : ℝ) + (ℓ : ℝ))) ^ s ≤
      momentSeq m (n + v) / momentSeq m n := by
  induction v with
  | zero => simp [div_self (hm.momentSeq_ne_zero n)]
  | succ v ih =>
    have hsplit : momentSeq m (n + (v + 1)) / momentSeq m n =
        (momentSeq m (n + v) / momentSeq m n) *
          (momentSeq m ((n + v) + 1) / momentSeq m (n + v)) := by
      rw [← add_assoc, mul_comm (momentSeq m (n + v) / momentSeq m n),
        div_mul_div_cancel₀ (hm.momentSeq_ne_zero (n + v))]
    have hstep : a * ((n : ℝ) + ((v + 1 : ℕ) : ℝ)) ^ s ≤
        momentSeq m ((n + v) + 1) / momentSeq m (n + v) := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using ha_le (n + v)
    have hrpow : (∏ ℓ ∈ Finset.Icc 1 (v + 1), ((n : ℝ) + (ℓ : ℝ))) ^ s =
        (∏ ℓ ∈ Finset.Icc 1 v, ((n : ℝ) + (ℓ : ℝ))) ^ s * ((n : ℝ) + ((v + 1 : ℕ) : ℝ)) ^ s := by
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ v + 1),
        Real.mul_rpow (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)]
    rw [hsplit, pow_succ, hrpow]
    exact (le_of_eq (by ring)).trans (mul_le_mul ih hstep (by positivity)
      (div_nonneg (hm.momentSeq_pos _).le (hm.momentSeq_pos _).le))

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Real.mul_rpow (hf a (by simp))
      (Finset.prod_nonneg fun i hi ↦ hf i (by simp [hi])), ih fun i hi ↦ hf i (by simp [hi])]

private lemma rpow_sum_eq_prod_rpow {ι : Type*} (s : Finset ι) {x : ℝ} (hx : 0 < x)
    (f : ι → ℝ) : x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, Real.rpow_add hx, ih]

private lemma exEq_step_lower_bound {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    {c_coeff : Fin eq.numTerms → ℝ} (hc_pos : ∀ k, 0 < c_coeff k)
    (hcoeff : ∀ k, (eq.terms k).coeff =
      algebraMap ℂ (HolomorphicPolydisc (Fin.cons eq.ρ₀ eq.ρ)) (c_coeff k : ℂ))
    {k_star : Fin eq.numTerms} {ℓ_star : Fin (eq.terms k_star).n}
    (hℓ_other : ∀ ℓ ≠ ℓ_star, (eq.terms k_star).i ℓ = 0 ∧ (eq.terms k_star).q ℓ = 0)
    (hr_star : (eq.terms k_star).r ℓ_star = 1)
    {φ : Fin eq.κ → HolomorphicPolydisc eq.ρ} (hφ_nn : ∀ j, HasNonnegRealTaylorCoeffs (φ j))
    (hφ0_pos : 0 < (HolomorphicOn.extend (φ ⟨0, eq.hκ⟩) 0).re)
    {f u : PowerSeries (HolomorphicPolydisc eq.ρ)}
    (hf_nn : ∀ j : ℕ, HasNonnegRealTaylorCoeffs (momentTimeCoeff eq.m₀ f j))
    (hsol : IsFormalSolution eq φ f u) :
    ∃ A₀ > 0, ∀ (j : ℕ) (q : Fin N → ℕ),
      let t_star := eq.terms k_star; let i_star := t_star.i ℓ_star
      let q_star := t_star.q ℓ_star; let p := t_star.v + eq.κ - i_star
      A₀ * (momentSeq eq.m₀ (j * p + t_star.v) / momentSeq eq.m₀ (j * p)) *
          (HolomorphicOn.extend (momentDerivMultiPolydisc eq.hm eq.hρ (q + q_star)
            (momentTimeCoeff eq.m₀ u (j * p + i_star))) 0).re ≤
        (HolomorphicOn.extend (momentDerivMultiPolydisc eq.hm eq.hρ q
          (momentTimeCoeff eq.m₀ u ((j + 1) * p + i_star))) 0).re := by
  classical
  let t_star := eq.terms k_star; let i_star := t_star.i ℓ_star
  let q_star := t_star.q ℓ_star; let p := t_star.v + eq.κ - i_star
  have hi_lt : i_star < eq.κ := t_star.hi ℓ_star
  have hu_nn : ∀ j : ℕ, HasNonnegRealTaylorCoeffs (momentTimeCoeff eq.m₀ u j) :=
    hasNonnegRealTaylorCoeffs_momentTimeCoeff hc_pos hcoeff hφ_nn hf_nn hsol
  obtain ⟨a_star, ha_star_eq, ha_star_uniq⟩ := existsUnique_termFactorIndex_eq t_star hr_star
  let A_holo : HolomorphicPolydisc eq.ρ :=
    algebraMap ℂ (HolomorphicPolydisc eq.ρ) (c_coeff k_star : ℂ) *
      ∏ _a ∈ Finset.univ.erase a_star, momentTimeCoeff eq.m₀ u 0
  have hA_holo_nn : HasNonnegRealTaylorCoeffs A_holo :=
    (hasNonnegRealTaylorCoeffs_algebraMap eq.hρ (hc_pos k_star).le).mul eq.hρ
      (hasNonnegRealTaylorCoeffs_prod eq.hρ _ _ fun _ _ ↦ hu_nn 0)
  have hz0 : (0 : Fin N → ℂ) ∈ polydisc eq.ρ := zero_mem_polydisc eq.hρ
  have hu0_pos : (HolomorphicOn.extend (momentTimeCoeff eq.m₀ u 0) 0).im = 0 ∧
      0 < (HolomorphicOn.extend (momentTimeCoeff eq.m₀ u 0) 0).re := by
    rw [((isFormalSolution_iff_recursion eq φ f u).mp hsol).1 ⟨0, eq.hκ⟩]
    exact ⟨by rw [← taylorCoeff_zero_index]; exact (hφ_nn ⟨0, eq.hκ⟩ 0).1, hφ0_pos⟩
  have hA₀_pos : 0 < (HolomorphicOn.extend A_holo 0).re := by
    rw [show HolomorphicOn.extend A_holo 0 = (c_coeff k_star : ℂ) *
        (HolomorphicOn.extend (momentTimeCoeff eq.m₀ u 0) 0) ^ (Finset.univ.erase a_star).card by
      dsimp only [A_holo]; rw [Finset.prod_const, HolomorphicOn.extend_mul _ _ hz0,
        HolomorphicOn.extend_algebraMap _ hz0, HolomorphicOn.extend_pow _ _ hz0],
      show HolomorphicOn.extend (momentTimeCoeff eq.m₀ u 0) 0 =
        ((HolomorphicOn.extend (momentTimeCoeff eq.m₀ u 0) 0).re : ℂ) from
        Complex.ext rfl hu0_pos.1,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos (hc_pos k_star) (pow_pos hu0_pos.2 _)
  refine ⟨(HolomorphicOn.extend A_holo 0).re, hA₀_pos, fun j q ↦ ?_⟩
  dsimp only; let J := j * p + t_star.v
  have hrec := eq_recursion hsol J
  rw [show J + eq.κ = (j + 1) * p + i_star by
    dsimp only [J, p]; zify [show i_star ≤ t_star.v + eq.κ by omega]; ring] at hrec
  let idx_star : Fin (termTotalOrder t_star + 1) →₀ ℕ := Finsupp.single a_star.succ (j * p)
  have hidx_mem : idx_star ∈ Finset.finsuppAntidiag Finset.univ (J - t_star.v) := by
    rw [Finset.mem_finsuppAntidiag, show J - t_star.v = j * p by dsimp only [J]; omega]
    exact ⟨by rw [Finset.sum_eq_single a_star.succ (fun x _ hx ↦ by simp [idx_star, hx])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [idx_star], Finset.subset_univ _⟩
  have hsummand_eq : pdeRecursionSummand eq t_star J (momentTimeCoeff eq.m₀ u) idx_star =
      ((momentSeq eq.m₀ (j * p + t_star.v) / momentSeq eq.m₀ (j * p) : ℝ) : ℂ) •
        (A_holo * momentDerivMultiPolydisc eq.hm eq.hρ q_star
          (momentTimeCoeff eq.m₀ u (j * p + i_star))) := by
    rw [pdeRecursionSummand_def]
    have hmult : momentMultinomial eq.m₀ J idx_star =
        momentSeq eq.m₀ (j * p + t_star.v) / momentSeq eq.m₀ (j * p) := by
      rw [momentMultinomial_def]; congr 1
      rw [Finset.prod_eq_single a_star.succ (fun x _ hx ↦ by
        rw [show idx_star x = 0 by simp [idx_star, hx], eq.hm₀.isMoment.momentSeq_zero])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [idx_star]
    have hcoeff_star : momentTimeCoeff eq.m₀ (ofAnalyticSpacetime eq.hρ₀ eq.hρ t_star.coeff)
        (idx_star 0) = algebraMap ℂ (HolomorphicPolydisc eq.ρ) (c_coeff k_star : ℂ) := by
      rw [show idx_star 0 = 0 by simp [idx_star, (Fin.succ_ne_zero a_star).symm],
        show t_star.coeff = (eq.terms k_star).coeff from rfl, hcoeff k_star,
        momentTimeCoeff_algebraMap_coeff]; simp
    have hprod_split : (∏ a : Fin (termTotalOrder t_star),
          momentDerivMultiPolydisc eq.hm eq.hρ (t_star.q (termFactorIndex t_star a))
            (momentTimeCoeff eq.m₀ u (idx_star a.succ + t_star.i (termFactorIndex t_star a)))) =
        momentDerivMultiPolydisc eq.hm eq.hρ q_star
          (momentTimeCoeff eq.m₀ u (j * p + i_star)) *
            ∏ _a ∈ Finset.univ.erase a_star, momentTimeCoeff eq.m₀ u 0 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a_star)]
      refine congrArg₂ (· * ·) (by rw [show idx_star a_star.succ = j * p by simp [idx_star],
        ha_star_eq]) (Finset.prod_congr rfl fun b hb ↦ ?_)
      have hne : b ≠ a_star := Finset.ne_of_mem_erase hb
      obtain ⟨hi0, hq0⟩ := hℓ_other _ fun heq ↦ hne (ha_star_uniq b heq)
      rw [show idx_star b.succ = 0 by simp [idx_star, hne], hi0, hq0, add_zero,
        momentDerivMultiPolydisc_zero eq.hm eq.hρ, LinearMap.id_apply]
    rw [hmult, hcoeff_star, hprod_split]; dsimp only [A_holo]; ring_nf
  have hsingle_le : (HolomorphicOn.extend (momentDerivMultiPolydisc eq.hm eq.hρ q
      (pdeRecursionSummand eq t_star J (momentTimeCoeff eq.m₀ u) idx_star)) 0).re ≤
      (HolomorphicOn.extend (momentDerivMultiPolydisc eq.hm eq.hρ q
        (momentTimeCoeff eq.m₀ u ((j + 1) * p + i_star))) 0).re := by
    calc
      _ ≤ (HolomorphicOn.extend (momentDerivMultiPolydisc eq.hm eq.hρ q
            (pdeRecursionTermSum eq t_star J (momentTimeCoeff eq.m₀ u))) 0).re := by
        rw [pdeRecursionTermSum_of_le eq t_star (by dsimp only [J]; omega), map_sum,
          extend_sum_of_mem _ _ hz0, Complex.re_sum]
        exact Finset.single_le_sum (f := fun idx : Fin (termTotalOrder t_star + 1) →₀ ℕ ↦
          (HolomorphicOn.extend (momentDerivMultiPolydisc eq.hm eq.hρ q
            (pdeRecursionSummand eq t_star J (momentTimeCoeff eq.m₀ u) idx)) 0).re)
          (fun idx _ ↦ (hasNonnegRealTaylorCoeffs_pdeRecursionSummand hc_pos hcoeff k_star J idx
            fun _ ↦ hu_nn _).re_extend_momentDeriv_nonneg eq.hm eq.hρ q) hidx_mem
      _ ≤ _ := by
        rw [hrec, map_add, map_sum, HolomorphicOn.extend_add _ _ hz0, extend_sum_of_mem _ _ hz0,
          Complex.add_re, Complex.re_sum]
        refine le_add_of_nonneg_of_le ((hf_nn J).re_extend_momentDeriv_nonneg eq.hm eq.hρ q)
          (Finset.single_le_sum (f := fun k : Fin eq.numTerms ↦
            (HolomorphicOn.extend (momentDerivMultiPolydisc eq.hm eq.hρ q
              (pdeRecursionTermSum eq (eq.terms k) J (momentTimeCoeff eq.m₀ u))) 0).re)
            (fun k _ ↦ ?_) (Finset.mem_univ k_star))
        by_cases hv : (eq.terms k).v ≤ J
        · rw [pdeRecursionTermSum_of_le eq (eq.terms k) hv]
          refine HasNonnegRealTaylorCoeffs.re_extend_momentDeriv_nonneg eq.hm eq.hρ q ?_
          exact hasNonnegRealTaylorCoeffs_sum eq.hρ _ _ fun idx _ ↦
            hasNonnegRealTaylorCoeffs_pdeRecursionSummand hc_pos hcoeff k J idx fun _ ↦ hu_nn _
        · rw [pdeRecursionTermSum_of_lt eq (eq.terms k) (not_le.mp hv)]
          exact hasNonnegRealTaylorCoeffs_zero.re_extend_momentDeriv_nonneg eq.hm eq.hρ q
  rw [hsummand_eq, map_smul, HolomorphicOn.extend_smul _ _ hz0, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hsingle_le
  have hmul_le := hA_holo_nn.re_extend_mul_momentDeriv_le eq.hm eq.hρ q
    ((hu_nn (j * p + i_star)).momentDerivMulti eq.hm eq.hρ q_star)
  rw [← LinearMap.comp_apply, ← momentDerivMultiPolydisc_add eq.hm eq.hρ] at hmul_le
  rw [mul_assoc (HolomorphicOn.extend A_holo 0).re,
    mul_left_comm (HolomorphicOn.extend A_holo 0).re]
  exact (mul_le_mul_of_nonneg_left hmul_le (div_nonneg (eq.hm₀.isMoment.momentSeq_pos _).le
    (eq.hm₀.isMoment.momentSeq_pos _).le)).trans hsingle_le

/-- **Inequality `(ineqEx)` (`L1420`)**: explicit factorial lower bound on
`(extend (momentTimeCoeff eq.m₀ u (j * p + i*)) 0).re`. -/
theorem momentTimeCoeff_lower_bound_of_exEq {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hρ_one : eq.ρ = fun _ : Fin N ↦ (1 : ℝ))
    {c_coeff : Fin eq.numTerms → ℝ} (hc_pos : ∀ k, 0 < c_coeff k)
    (hcoeff : ∀ k, (eq.terms k).coeff =
      algebraMap ℂ (HolomorphicPolydisc (Fin.cons eq.ρ₀ eq.ρ)) (c_coeff k : ℂ))
    {k_star : Fin eq.numTerms} {ℓ_star : Fin (eq.terms k_star).n}
    (hℓ_other : ∀ ℓ ≠ ℓ_star, (eq.terms k_star).i ℓ = 0 ∧ (eq.terms k_star).q ℓ = 0)
    (hr_star : (eq.terms k_star).r ℓ_star = 1)
    {a : Fin N → ℝ} (ha : ∀ d, 0 < a d)
    (ha_le : ∀ (d : Fin N) (j : ℕ), a d * ((j : ℝ) + 1) ^ (eq.s d) ≤
      momentSeq (eq.m d) (j + 1) / momentSeq (eq.m d) j)
    {φ : Fin eq.κ → HolomorphicPolydisc eq.ρ}
    (hφ_ex : ∀ x ∈ polydisc eq.ρ,
      HolomorphicOn.extend (φ ⟨(eq.terms k_star).i ℓ_star, (eq.terms k_star).hi ℓ_star⟩) x =
        HolomorphicOn.extend (exFunction eq.hm ha ha_le) x)
    (hφ_pos : ∀ j : Fin eq.κ, j ≠ ⟨(eq.terms k_star).i ℓ_star, (eq.terms k_star).hi ℓ_star⟩ →
      ∀ ℓ : Fin N → ℕ,
        (HolomorphicOn.extend (momentDerivMultiPolydisc eq.hm eq.hρ ℓ (φ j)) 0).im = 0 ∧
          0 < (HolomorphicOn.extend (momentDerivMultiPolydisc eq.hm eq.hρ ℓ (φ j)) 0).re)
    {f u : PowerSeries (HolomorphicPolydisc eq.ρ)}
    (hf_nonneg : ∀ j : ℕ, ∀ ℓ : Fin N → ℕ,
      (HolomorphicOn.extend (momentDerivMultiPolydisc eq.hm eq.hρ ℓ
        (momentTimeCoeff eq.m₀ f j)) 0).im = 0 ∧
      0 ≤ (HolomorphicOn.extend (momentDerivMultiPolydisc eq.hm eq.hρ ℓ
        (momentTimeCoeff eq.m₀ f j)) 0).re)
    (hsol : IsFormalSolution eq φ f u) :
    ∃ C > 0, ∃ K > 0, ∀ j : ℕ,
      let t_star := eq.terms k_star; let i_star := t_star.i ℓ_star
      let q_star := t_star.q ℓ_star; let p := t_star.v + eq.κ - i_star
      C * K ^ j * ((j * t_star.v).factorial : ℝ) ^ eq.s₀ *
          (∏ d : Fin N, ((j * q_star d).factorial : ℝ) ^ eq.s d) ≤
        (HolomorphicOn.extend (momentTimeCoeff eq.m₀ u (j * p + i_star)) 0).re := by
  let t_star := eq.terms k_star; let i_star := t_star.i ℓ_star
  let q_star := t_star.q ℓ_star; let p := t_star.v + eq.κ - i_star
  have hi_lt : i_star < eq.κ := t_star.hi ℓ_star
  have hle_one : ∀ d, eq.ρ d ≤ 1 := fun d ↦ le_of_eq (congrFun hρ_one d)
  have hφ_nn : ∀ j : Fin eq.κ, HasNonnegRealTaylorCoeffs (φ j) := fun j ↦ by
    by_cases hj : j = ⟨i_star, hi_lt⟩
    · subst hj; exact (HolomorphicOn.eq_of_extend_eqOn fun x hx ↦ (hφ_ex x hx).trans
        (HolomorphicOn.extend_restrict _ _ hx).symm) ▸
        (hasNonnegRealTaylorCoeffs_exFunction eq.hm ha ha_le).restrict eq.hρ hle_one
    · exact (hasNonnegRealTaylorCoeffs_iff_momentDeriv eq.hm eq.hρ (φ j)).mpr
        fun ℓ ↦ ⟨(hφ_pos j hj ℓ).1, (hφ_pos j hj ℓ).2.le⟩
  have hφ0_pos : 0 < (HolomorphicOn.extend (φ ⟨0, eq.hκ⟩) 0).re := by
    by_cases h0 : (⟨0, eq.hκ⟩ : Fin eq.κ) = ⟨i_star, hi_lt⟩
    · rw [h0, hφ_ex 0 (zero_mem_polydisc eq.hρ), ← taylorCoeff_zero_index, taylorCoeff_exFunction,
        Finset.prod_eq_one fun d _ ↦ by simp [(eq.hm d).isMoment.momentSeq_zero]]; simp
    · simpa using (hφ_pos ⟨0, eq.hκ⟩ h0 0).2
  have hf_nn : ∀ j : ℕ, HasNonnegRealTaylorCoeffs (momentTimeCoeff eq.m₀ f j) :=
    fun j ↦ (hasNonnegRealTaylorCoeffs_iff_momentDeriv eq.hm eq.hρ _).mpr (hf_nonneg j)
  obtain ⟨A₀, hA₀_pos, hstep⟩ := exEq_step_lower_bound hc_pos hcoeff hℓ_other hr_star
    hφ_nn hφ0_pos hf_nn hsol
  let mrat (k : ℕ) : ℝ := momentSeq eq.m₀ (k * p + t_star.v) / momentSeq eq.m₀ (k * p)
  have hiter : ∀ (j : ℕ) (q : Fin N → ℕ), A₀ ^ j * (∏ k ∈ Finset.range j, mrat k) *
      (HolomorphicOn.extend (momentDerivMultiPolydisc eq.hm eq.hρ (q + fun d ↦ j * q_star d)
        (momentTimeCoeff eq.m₀ u i_star)) 0).re ≤
      (HolomorphicOn.extend (momentDerivMultiPolydisc eq.hm eq.hρ q
        (momentTimeCoeff eq.m₀ u (j * p + i_star))) 0).re := by
    intro j; induction j with
    | zero => intro q; rw [show (fun d : Fin N ↦ (0 : ℕ) * q_star d) = 0 from funext
      fun _ ↦ zero_mul _, add_zero]; simp
    | succ j ih =>
      intro q; have h1 := ih (q + q_star)
      rw [show (q + q_star) + (fun d : Fin N ↦ j * q_star d) = q + fun d ↦ (j + 1) * q_star d by
        ext d; simp; ring] at h1
      calc
        _ = A₀ * mrat j * (A₀ ^ j * (∏ k ∈ Finset.range j, mrat k) *
              (HolomorphicOn.extend (momentDerivMultiPolydisc eq.hm eq.hρ
                (q + fun d ↦ (j + 1) * q_star d) (momentTimeCoeff eq.m₀ u i_star)) 0).re) := by
          rw [pow_succ, Finset.prod_range_succ]; ring
        _ ≤ A₀ * mrat j * _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg hA₀_pos.le
          (div_nonneg (eq.hm₀.isMoment.momentSeq_pos _).le (eq.hm₀.isMoment.momentSeq_pos _).le))
        _ ≤ _ := hstep j q
  obtain ⟨a₀, ha₀_pos, ha₀_le⟩ := eq.hm₀.exists_lower_ratio
  refine ⟨1, zero_lt_one, A₀ * a₀ ^ t_star.v * (∏ d : Fin N, a d ^ q_star d),
    mul_pos (mul_pos hA₀_pos (pow_pos ha₀_pos _))
      (Finset.prod_pos fun d _ ↦ pow_pos (ha d) _), fun j ↦ ?_⟩
  dsimp only; have hj0 := hiter j 0
  rw [momentDerivMultiPolydisc_zero eq.hm eq.hρ, LinearMap.id_apply, zero_add] at hj0
  have hu_i_eq : momentTimeCoeff eq.m₀ u i_star =
      HolomorphicOn.restrict (polydisc_mono hle_one) (exFunction eq.hm ha ha_le) := by
    rw [((isFormalSolution_iff_recursion eq φ f u).mp hsol).1 ⟨i_star, hi_lt⟩]
    exact HolomorphicOn.eq_of_extend_eqOn fun x hx ↦
      (hφ_ex x hx).trans (HolomorphicOn.extend_restrict _ _ hx).symm
  have hex_val : (HolomorphicOn.extend (momentDerivMultiPolydisc eq.hm eq.hρ
      (fun d ↦ j * q_star d) (momentTimeCoeff eq.m₀ u i_star)) 0).re =
      (∏ d : Fin N, a d ^ q_star d) ^ j * ∏ d : Fin N, ((j * q_star d).factorial : ℝ) ^ eq.s d := by
    rw [hu_i_eq, extend_momentDerivMultiPolydisc_zero eq.hm eq.hρ,
      taylorCoeff_restrict eq.hρ hle_one (exFunction eq.hm ha ha_le),
      ← extend_momentDerivMultiPolydisc_zero eq.hm (fun _ ↦ zero_lt_one)
        (fun d ↦ j * q_star d) (exFunction eq.hm ha ha_le),
      extend_momentDerivMultiPolydisc_exFunction_zero eq.hm ha ha_le, ofReal_prod,
      Complex.ofReal_re, Finset.prod_mul_distrib, ← Finset.prod_pow]
    congr 1; exact Finset.prod_congr rfl fun d _ ↦ by rw [pow_mul']
  let a_shift : ℕ := eq.κ - i_star
  have hm0_prod_ge : (a₀ ^ t_star.v) ^ j * ((j * t_star.v).factorial : ℝ) ^ eq.s₀ ≤
      ∏ k ∈ Finset.range j, mrat k := by
    have hprod_ge : ∏ k ∈ Finset.range j, (a₀ ^ t_star.v * (∏ ℓ ∈ Finset.Icc 1 t_star.v,
          ((k : ℝ) * (t_star.v + a_shift : ℕ) + (ℓ : ℝ))) ^ eq.s₀) ≤
        ∏ k ∈ Finset.range j, mrat k := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ by
      dsimp only [mrat]; rw [show p = t_star.v + a_shift by dsimp only [p, a_shift]; omega]
      simpa [Nat.cast_mul, Nat.cast_add] using momentSeq_add_div_ge eq.hm₀.isMoment ha₀_le
        (k * (t_star.v + a_shift)) t_star.v ha₀_pos.le
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← finset_prod_rpow _ _ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)] at hprod_ge
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast prod_shifted_ge_factorial j t_star.v a_shift) eq.hs₀.le)
      (by positivity)).trans hprod_ge
  rw [hex_val] at hj0
  rw [show 1 * (A₀ * a₀ ^ t_star.v * ∏ d : Fin N, a d ^ q_star d) ^ j *
      ((j * t_star.v).factorial : ℝ) ^ eq.s₀ *
      ∏ d : Fin N, ((j * q_star d).factorial : ℝ) ^ eq.s d =
    A₀ ^ j * ((a₀ ^ t_star.v) ^ j * ((j * t_star.v).factorial : ℝ) ^ eq.s₀) *
      ((∏ d : Fin N, a d ^ q_star d) ^ j *
        ∏ d : Fin N, ((j * q_star d).factorial : ℝ) ^ eq.s d) by
    simp only [one_mul, mul_pow]; ring]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm0_prod_ge (pow_nonneg hA₀_pos.le _))
    (mul_nonneg (pow_nonneg (Finset.prod_nonneg fun d _ ↦ pow_nonneg (ha d).le _) _)
      (Finset.prod_nonneg fun d _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans hj0

private lemma factorial_ge_stirling_simple (n : ℕ) :
    Real.exp (-1) * (Real.exp (-1)) ^ n * (n : ℝ) ^ n ≤ (n.factorial : ℝ) := by
  rw [← Real.Gamma_nat_eq_factorial]
  have hbase : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrpow : (n : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ (((n : ℝ) + 1) - 1 / 2) := by
    rw [show ((n : ℝ) + 1) - 1 / 2 = (1 / 2 : ℝ) + (n : ℝ) by ring,
      Real.rpow_add (by linarith), Real.rpow_natCast]
    simpa only [one_mul] using mul_le_mul (Real.one_le_rpow hbase (by norm_num))
      (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) n)
      (pow_nonneg (Nat.cast_nonneg n) n) (by positivity)
  have hexp : Real.exp (-((n : ℝ) + 1)) = Real.exp (-1) * (Real.exp (-1)) ^ n := by
    rw [show -((n : ℝ) + 1) = -1 + (-1 : ℝ) * (n : ℝ) by ring, Real.exp_add,
      Real.exp_mul, Real.rpow_natCast]
  calc
    Real.exp (-1) * (Real.exp (-1)) ^ n * (n : ℝ) ^ n =
        1 * (n : ℝ) ^ n * Real.exp (-((n : ℝ) + 1)) := by rw [hexp]; ring
    _ ≤ Real.sqrt (2 * Real.pi) * ((n : ℝ) + 1) ^ (((n : ℝ) + 1) - 1 / 2) *
          Real.exp (-((n : ℝ) + 1)) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul (Real.le_sqrt_of_sq_le ?_)
        hrpow (pow_nonneg (Nat.cast_nonneg n) n) (by positivity)) (Real.exp_pos _).le
      linarith [Real.pi_gt_three]
    _ ≤ Real.Gamma ((n : ℝ) + 1) := Real.stirling_le_Gamma_of_one_le hbase

private lemma rpow_factorial_ge_of_nonneg {s : ℝ} (hs : 0 ≤ s) (j m : ℕ) (hj : 1 ≤ j) :
    Real.exp (-s) * (Real.exp (-s * (m : ℝ)) * ((m : ℝ) ^ m) ^ s) ^ j *
        (j : ℝ) ^ (s * (m : ℝ) * (j : ℝ)) ≤ ((j * m).factorial : ℝ) ^ s := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hst := Real.rpow_le_rpow (by positivity) (factorial_ge_stirling_simple (j * m)) hs
  have ha : Real.exp (-1) ^ s = Real.exp (-s) := by rw [← Real.exp_mul]; ring_nf
  have hb : ((Real.exp (-1)) ^ (j * m)) ^ s = (Real.exp (-s * (m : ℝ))) ^ j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.exp_pos _).le, ← Real.exp_mul,
      ← Real.rpow_natCast (Real.exp (-s * (m : ℝ))), ← Real.exp_mul]; congr 1; push_cast; ring
  have hc : (((j * m : ℕ) : ℝ) ^ (j * m)) ^ s =
      (((m : ℝ) ^ m) ^ s) ^ j * (j : ℝ) ^ (s * (m : ℝ) * (j : ℝ)) := by
    rw [show ((j * m : ℕ) : ℝ) ^ (j * m) = ((m : ℝ) ^ m) ^ j * (j : ℝ) ^ (m * j) by
        push_cast; rw [mul_pow, ← pow_mul, mul_comm m j]; ring,
      Real.mul_rpow (by positivity) (by positivity)]
    refine congrArg₂ (· * ·) ?_ (by
      rw [← Real.rpow_natCast (j : ℝ), ← Real.rpow_mul hj_pos.le]; congr 1; push_cast; ring)
    rw [← Real.rpow_natCast (((m : ℝ) ^ m) ^ s), ← Real.rpow_natCast ((m : ℝ) ^ m),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm (j : ℝ) s]
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (Real.exp_pos _).le (by positivity), ha, hb, hc] at hst
  exact (le_of_eq (by rw [mul_pow]; ring)).trans hst

private lemma gamma_one_add_linear_le {α : ℝ} (hα : 0 ≤ α) (p i : ℕ) :
    ∃ C > 0, ∃ K > 0, ∀ j : ℕ, 1 ≤ j → Real.Gamma (1 + α * ((j * p + i : ℕ) : ℝ)) ≤
      C * K ^ j * (j : ℝ) ^ (1 + α * (i : ℝ)) * (j : ℝ) ^ (α * (p : ℝ) * (j : ℝ)) := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun j hj ↦ by
      simpa [Real.Gamma_one] using (by exact_mod_cast hj : (1 : ℝ) ≤ (j : ℝ))⟩
  · let B : ℝ := 1 + α * (i : ℝ); let A : ℝ := α * (p : ℝ)
    refine ⟨Real.sqrt (2 * Real.pi) * (A + B) ^ B, by positivity, (A + B) ^ A, by positivity,
      fun j hj ↦ ?_⟩
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    let t : ℝ := 1 + α * ((j * p + i : ℕ) : ℝ)
    have ht_eq : t = A * (j : ℝ) + B := by dsimp only [t, A, B]; push_cast; ring
    have hB1 : 1 ≤ B := by dsimp only [B]; linarith [mul_nonneg hα (Nat.cast_nonneg i)]
    have hA0 : 0 ≤ A := mul_nonneg hα (Nat.cast_nonneg p)
    have ht1 : 1 ≤ t := by rw [ht_eq]; nlinarith
    have hpow : t ^ (t - 1 / 2) ≤ ((A + B) * (j : ℝ)) ^ (A * (j : ℝ) + B) :=
      (Real.rpow_le_rpow_of_exponent_le ht1 (by rw [ht_eq]; linarith)).trans
        (Real.rpow_le_rpow (by linarith) (by rw [ht_eq]; nlinarith) (by positivity))
    calc Real.Gamma t ≤ Real.sqrt (2 * Real.pi) * t ^ (t - 1 / 2) * Real.exp (-t + 1) :=
          (stirling_bounds_of_one_le ht1).2.1.trans (stirling_bounds_of_one_le ht1).2.2.le
      _ ≤ Real.sqrt (2 * Real.pi) * (((A + B) * (j : ℝ)) ^ (A * (j : ℝ) + B)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity))
            (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
      _ = Real.sqrt (2 * Real.pi) * (A + B) ^ B * ((A + B) ^ A) ^ j *
            (j : ℝ) ^ B * (j : ℝ) ^ (A * (j : ℝ)) := by
          rw [Real.rpow_add (by positivity), Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast ((A + B) ^ A) j, ← Real.rpow_mul (by positivity)]; ring

private lemma not_forall_one_le_rpow_decay {C K M δ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hδ : 0 < δ)
    (h : ∀ j : ℕ, 1 ≤ j → 1 ≤ C * K ^ j * (j : ℝ) ^ (M - δ * (j : ℝ))) : False := by
  have hlim_pow : Tendsto (fun j : ℕ ↦ (j : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hδ)).comp tendsto_natCast_atTop_atTop
  have hlim_geom : Tendsto (fun j : ℕ ↦ C * (1 / 2 : ℝ) ^ j) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul C
  obtain ⟨j, hj1, hjM, hjK, hjC⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually_ge_atTop (2 * M)).and
      ((hlim_pow.eventually_ge_atTop (2 * K)).and
        (hlim_geom.eventually (gt_mem_nhds zero_lt_one))))).exists
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
  have hrpow_M := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hj1 : (1 : ℝ) ≤ j)
    (by linarith : M - δ * (j : ℝ) ≤ -(δ / 2) * (j : ℝ))
  have hK_half : K * (j : ℝ) ^ (-(δ / 2)) ≤ 1 / 2 := by
    rw [Real.rpow_neg hj_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hj_pos _)]
    linarith
  have hpow_half : K ^ j * (j : ℝ) ^ (-(δ / 2) * (j : ℝ)) ≤ (1 / 2 : ℝ) ^ j := by
    rw [show (j : ℝ) ^ (-(δ / 2) * (j : ℝ)) = ((j : ℝ) ^ (-(δ / 2))) ^ j by
      rw [← Real.rpow_natCast ((j : ℝ) ^ (-(δ / 2))) j, ← Real.rpow_mul hj_pos.le], ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hK_half j
  have h2 : C * K ^ j * (j : ℝ) ^ (M - δ * (j : ℝ)) ≤ C * (1 / 2 : ℝ) ^ j :=
    (mul_le_mul_of_nonneg_left hrpow_M (by positivity)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow_half hC)
  linarith [h j hj1]

/-- **Proposition 6.7 (`\label{ex}`, `L1342–1428`)**: For an equation of the form `(exEq)` with
positive constant coefficients, `φ_{i*} = ℰ_m`, `∂_{m;x}^ℓ φ_j(0) > 0` (`j ≠ i*`), and
`∂_{m;x}^ℓ f_{j,*}(0) ≥ 0`, `u` is NOT `σ'`-Gevrey for any `σ' < criticalValue eq`. -/
theorem not_isGevreyOrder_lt_criticalValue_of_exEq {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hρ_one : eq.ρ = fun _ : Fin N ↦ (1 : ℝ))
    (hAss1 : SatisfiesAss1 eq) (hS : (slopeTerms eq).Nonempty)
    {c_coeff : Fin eq.numTerms → ℝ} (hc_pos : ∀ k, 0 < c_coeff k)
    (hcoeff : ∀ k, (eq.terms k).coeff =
      algebraMap ℂ (HolomorphicPolydisc (Fin.cons eq.ρ₀ eq.ρ)) (c_coeff k : ℂ))
    {k_star : Fin eq.numTerms} (hk_star : k_star ∈ slopeTerms eq)
    (hmin : minSlope eq hS = edgeSlope eq k_star)
    {ℓ_star : Fin (eq.terms k_star).n}
    (hℓ_other : ∀ ℓ ≠ ℓ_star, (eq.terms k_star).i ℓ = 0 ∧ (eq.terms k_star).q ℓ = 0)
    (hr_star : (eq.terms k_star).r ℓ_star = 1)
    {a : Fin N → ℝ} (ha : ∀ d, 0 < a d)
    (ha_le : ∀ (d : Fin N) (j : ℕ), a d * ((j : ℝ) + 1) ^ (eq.s d) ≤
      momentSeq (eq.m d) (j + 1) / momentSeq (eq.m d) j)
    {φ : Fin eq.κ → HolomorphicPolydisc eq.ρ}
    (hφ_ex : ∀ x ∈ polydisc eq.ρ,
      HolomorphicOn.extend (φ ⟨(eq.terms k_star).i ℓ_star, (eq.terms k_star).hi ℓ_star⟩) x =
        HolomorphicOn.extend (exFunction eq.hm ha ha_le) x)
    (hφ_pos : ∀ j : Fin eq.κ, j ≠ ⟨(eq.terms k_star).i ℓ_star, (eq.terms k_star).hi ℓ_star⟩ →
      ∀ ℓ : Fin N → ℕ,
        (HolomorphicOn.extend (momentDerivMultiPolydisc eq.hm eq.hρ ℓ (φ j)) 0).im = 0 ∧
          0 < (HolomorphicOn.extend (momentDerivMultiPolydisc eq.hm eq.hρ ℓ (φ j)) 0).re)
    {f u : PowerSeries (HolomorphicPolydisc eq.ρ)}
    (hf_nonneg : ∀ j : ℕ, ∀ ℓ : Fin N → ℕ,
      (HolomorphicOn.extend (momentDerivMultiPolydisc eq.hm eq.hρ ℓ
        (momentTimeCoeff eq.m₀ f j)) 0).im = 0 ∧
      0 ≤ (HolomorphicOn.extend (momentDerivMultiPolydisc eq.hm eq.hρ ℓ
        (momentTimeCoeff eq.m₀ f j)) 0).re)
    (hsol : IsFormalSolution eq φ f u) {σ' : ℝ} (hσ' : σ' < criticalValue eq) :
    ¬ IsGevreyOrder σ' u := by
  intro hu; have hσ'_nn : 0 ≤ σ' := isGevreyOrder_nonneg hu
  let t_star := eq.terms k_star; let i_star := t_star.i ℓ_star
  let q_star := t_star.q ℓ_star; let p := t_star.v + eq.κ - i_star
  have hi_lt : i_star < eq.κ := t_star.hi ℓ_star
  have hp_pos : 0 < p := by dsimp only [p]; omega
  obtain ⟨C_ex, hC_ex, K_ex, hK_ex, hineq⟩ := momentTimeCoeff_lower_bound_of_exEq hρ_one hc_pos
    hcoeff hℓ_other hr_star ha ha_le hφ_ex hφ_pos hf_nonneg hsol
  obtain ⟨_, r, hr_pos, _, C₁, hC₁, K₁, hK₁, hgev⟩ :=
    (isGevreyOrder_iff_momentTimeCoeff eq.hm₀.isMoment σ' u).mp hu
  obtain ⟨_, _, C₀, hC₀, _, _, A₀, hA₀, hgamma_m0⟩ := eq.hm₀.isMoment.exists_gamma_bounds
  obtain ⟨C_s₀, hC_s₀, K_s₀, hK_s₀, hs₀_bd⟩ := gamma_one_add_linear_le eq.hs₀.le p i_star
  obtain ⟨C_σ, hC_σ, K_σ, hK_σ, hσ_bd⟩ := gamma_one_add_linear_le hσ'_nn p i_star
  let C_den := C_ex * Real.exp (-eq.s₀) * ∏ d : Fin N, Real.exp (-(eq.s d))
  let K_den := K_ex * (Real.exp (-eq.s₀ * (t_star.v : ℝ)) *
      ((t_star.v : ℝ) ^ t_star.v) ^ eq.s₀) *
    ∏ d : Fin N, (Real.exp (-(eq.s d) * (q_star d : ℝ)) * ((q_star d : ℝ) ^ q_star d) ^ eq.s d)
  let C_num := C₁ * C₀ * (K₁ * A₀) ^ i_star * C_s₀ * C_σ
  let K_num := (K₁ * A₀) ^ p * K_s₀ * K_σ
  have hrpow_pos (m : ℕ) (r : ℝ) : 0 < ((m : ℝ) ^ m) ^ r := by
    rcases eq_or_ne m 0 with rfl | h <;>
      [simp; exact Real.rpow_pos_of_pos (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) _) _]
  have hC_den : 0 < C_den :=
    mul_pos (mul_pos hC_ex (Real.exp_pos _)) (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)
  have hK_den : 0 < K_den := mul_pos (mul_pos hK_ex (mul_pos (Real.exp_pos _) (hrpow_pos _ _)))
    (Finset.prod_pos fun d _ ↦ mul_pos (Real.exp_pos _) (hrpow_pos _ _))
  let E_den : ℝ := eq.s₀ * (t_star.v : ℝ) + ∑ d : Fin N, eq.s d * (q_star d : ℝ)
  let E_num : ℝ := (σ' + eq.s₀) * (p : ℝ)
  have hp_real_eq : (p : ℝ) = (eq.κ : ℝ) + (t_star.v : ℝ) - (i_star : ℝ) := by
    dsimp only [p, i_star, t_star]
    rw [Nat.cast_sub (by omega : t_star.i ℓ_star ≤ t_star.v + eq.κ), Nat.cast_add]; ring
  have hδ : 0 < E_den - E_num := by
    have hcrit_mul : criticalValue eq * (p : ℝ) = eq.s₀ * (i_star : ℝ) +
        ∑ d : Fin N, eq.s d * (q_star d : ℝ) - eq.s₀ * (eq.κ : ℝ) := by
      rw [criticalValue_eq_of_single_factor hAss1 hS hk_star hmin hℓ_other hr_star, ← hp_real_eq,
        div_mul_cancel₀ _ (Nat.cast_pos.mpr hp_pos).ne']
    rw [show E_den - E_num = (criticalValue eq - σ') * (p : ℝ) by
      dsimp only [E_den, E_num]; linear_combination -hcrit_mul - eq.s₀ * hp_real_eq]
    exact mul_pos (sub_pos.mpr hσ') (Nat.cast_pos.mpr hp_pos)
  let δ := E_den - E_num
  let M_const : ℝ := (1 + eq.s₀ * (i_star : ℝ)) + (1 + σ' * (i_star : ℝ))
  let C_big := C_num / C_den; let K_big := K_num / K_den
  refine not_forall_one_le_rpow_decay (M := M_const) (by positivity : 0 ≤ C_big)
    (by positivity : 0 ≤ K_big) hδ fun j hj ↦ ?_
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hq_prod : (∏ d : Fin N, Real.exp (-(eq.s d))) * (∏ d : Fin N, Real.exp (-(eq.s d) *
        (q_star d : ℝ)) * ((q_star d : ℝ) ^ q_star d) ^ eq.s d) ^ j *
      (j : ℝ) ^ ((∑ d : Fin N, eq.s d * (q_star d : ℝ)) * (j : ℝ)) ≤
      ∏ d : Fin N, ((j * q_star d).factorial : ℝ) ^ eq.s d := by
    rw [Finset.sum_mul, rpow_sum_eq_prod_rpow Finset.univ hj_pos, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun d _ ↦
      rpow_factorial_ge_of_nonneg (by linarith [eq.hs d]) j (q_star d) hj
  have hden_le : C_den * K_den ^ j * (j : ℝ) ^ (E_den * (j : ℝ)) ≤
      (HolomorphicOn.extend (momentTimeCoeff eq.m₀ u (j * p + i_star)) 0).re := by
    have hsplit : C_den * K_den ^ j * (j : ℝ) ^ (E_den * (j : ℝ)) = C_ex * K_ex ^ j *
        (Real.exp (-eq.s₀) * (Real.exp (-eq.s₀ * (t_star.v : ℝ)) *
          ((t_star.v : ℝ) ^ t_star.v) ^ eq.s₀) ^ j * (j : ℝ) ^ (eq.s₀ * (t_star.v : ℝ) * (j : ℝ))) *
        ((∏ d : Fin N, Real.exp (-(eq.s d))) * (∏ d : Fin N, Real.exp (-(eq.s d) * (q_star d : ℝ)) *
          ((q_star d : ℝ) ^ q_star d) ^ eq.s d) ^ j *
          (j : ℝ) ^ ((∑ d : Fin N, eq.s d * (q_star d : ℝ)) * (j : ℝ))) := by
      dsimp only [C_den, K_den, E_den]; rw [add_mul, Real.rpow_add hj_pos, mul_pow, mul_pow]; ring
    exact hsplit.symm ▸ (mul_le_mul (mul_le_mul_of_nonneg_left
      (rpow_factorial_ge_of_nonneg eq.hs₀.le j t_star.v hj) (by positivity))
      hq_prod (by positivity) (by positivity)).trans (hineq j)
  have hnum_le : (HolomorphicOn.extend (momentTimeCoeff eq.m₀ u (j * p + i_star)) 0).re ≤
      C_num * K_num ^ j * (j : ℝ) ^ M_const * (j : ℝ) ^ (E_num * (j : ℝ)) := by
    have hstep1 := ((Complex.re_le_norm _).trans (hgev (j * p + i_star) 0
      (mem_uniformPolydisc_iff.mpr fun _ ↦ by simpa using hr_pos))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgamma_m0 (j * p + i_star)).2
        (by positivity)) (Real.Gamma_pos_of_pos (by positivity)).le)
    have hM_eq := Real.rpow_add hj_pos (1 + eq.s₀ * (i_star : ℝ)) (1 + σ' * (i_star : ℝ))
    have hE_eq : (j : ℝ) ^ (E_num * (j : ℝ)) =
        (j : ℝ) ^ (eq.s₀ * (p : ℝ) * (j : ℝ)) * (j : ℝ) ^ (σ' * (p : ℝ) * (j : ℝ)) := by
      dsimp only [E_num]; rw [← Real.rpow_add hj_pos]; congr 1; ring
    refine (hstep1.trans_eq (by rw [mul_pow]; ring)).trans ((mul_le_mul (mul_le_mul_of_nonneg_left
      (hs₀_bd j hj) (by positivity : 0 ≤ C₁ * C₀ * (K₁ * A₀) ^ (j * p + i_star)))
      (hσ_bd j hj) (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)).trans_eq ?_)
    dsimp only [C_num, K_num]; rw [hM_eq, hE_eq, pow_add, pow_mul', mul_pow, mul_pow]; ring
  have hdiv := (one_le_div (by positivity : 0 < C_den * K_den ^ j *
    (j : ℝ) ^ (E_den * (j : ℝ)))).mpr (hden_le.trans hnum_le)
  refine hdiv.trans_eq ?_; dsimp only [C_big, K_big, δ]
  rw [show C_num * K_num ^ j * (j : ℝ) ^ M_const * (j : ℝ) ^ (E_num * (j : ℝ)) /
      (C_den * K_den ^ j * (j : ℝ) ^ (E_den * (j : ℝ))) = C_num / C_den * (K_num ^ j / K_den ^ j) *
      ((j : ℝ) ^ M_const * (j : ℝ) ^ (E_num * (j : ℝ)) / (j : ℝ) ^ (E_den * (j : ℝ))) by ring,
    div_pow, show (j : ℝ) ^ M_const * (j : ℝ) ^ (E_num * (j : ℝ)) / (j : ℝ) ^ (E_den * (j : ℝ)) =
      (j : ℝ) ^ (M_const - (E_den - E_num) * (j : ℝ)) by
      rw [← Real.rpow_add hj_pos, ← Real.rpow_sub hj_pos]; congr 1; ring]

/-- **Non-vacuity witness (`Proposition 6.7`)**: for any `(EQ1)` equation satisfying the hypotheses
of `not_isGevreyOrder_lt_criticalValue_of_exEq`, choosing `φ _ = exFunction ...` and `f = 0` yields
a `0`-Gevrey inhomogeneity `f` and a formal solution `u` that is `σ'`-Gevrey for no
`σ' < criticalValue eq`. -/
theorem exists_optimality_data_of_exEq {N : ℕ} [NeZero N] {eq : NonlinearMomentPDE N}
    (hρ_one : eq.ρ = fun _ : Fin N ↦ (1 : ℝ))
    (hAss1 : SatisfiesAss1 eq) (hS : (slopeTerms eq).Nonempty)
    {c_coeff : Fin eq.numTerms → ℝ} (hc_pos : ∀ k, 0 < c_coeff k)
    (hcoeff : ∀ k, (eq.terms k).coeff =
      algebraMap ℂ (HolomorphicPolydisc (Fin.cons eq.ρ₀ eq.ρ)) (c_coeff k : ℂ))
    {k_star : Fin eq.numTerms} (hk_star : k_star ∈ slopeTerms eq)
    (hmin : minSlope eq hS = edgeSlope eq k_star)
    {ℓ_star : Fin (eq.terms k_star).n}
    (hℓ_other : ∀ ℓ ≠ ℓ_star, (eq.terms k_star).i ℓ = 0 ∧ (eq.terms k_star).q ℓ = 0)
    (hr_star : (eq.terms k_star).r ℓ_star = 1) :
    ∃ (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ) (f u : PowerSeries (HolomorphicPolydisc eq.ρ)),
      IsFormalSolution eq φ f u ∧ IsGevreyOrder 0 f ∧
        (∀ σ' < criticalValue eq, ¬ IsGevreyOrder σ' u) := by
  classical
  choose a ha ha_le using fun d : Fin N ↦ (eq.hm d).exists_lower_ratio
  have hle_one : ∀ d, eq.ρ d ≤ 1 := fun d ↦ le_of_eq (congrFun hρ_one d)
  let φ : Fin eq.κ → HolomorphicPolydisc eq.ρ := fun _ ↦
    HolomorphicOn.restrict (polydisc_mono hle_one) (exFunction eq.hm ha ha_le)
  have hφ_pos : ∀ j : Fin eq.κ, j ≠ ⟨(eq.terms k_star).i ℓ_star, (eq.terms k_star).hi ℓ_star⟩ →
      ∀ ℓ : Fin N → ℕ,
        (HolomorphicOn.extend (momentDerivMultiPolydisc eq.hm eq.hρ ℓ (φ j)) 0).im = 0 ∧
          0 < (HolomorphicOn.extend (momentDerivMultiPolydisc eq.hm eq.hρ ℓ (φ j)) 0).re :=
    fun j _ ↦ (forall_taylorCoeff_pos_iff_momentDeriv eq.hm eq.hρ (φ j)).mp fun β ↦ by
      dsimp only [φ]; rw [taylorCoeff_restrict eq.hρ hle_one]
      exact taylorCoeff_exFunction_pos eq.hm ha ha_le β
  exact ⟨φ, 0, formalSolution eq φ 0, formalSolution_isFormalSolution eq φ 0,
    isGevreyOrder_zero eq.hρ le_rfl, fun σ' hσ' ↦ not_isGevreyOrder_lt_criticalValue_of_exEq
      hρ_one hAss1 hS hc_pos hcoeff hk_star hmin hℓ_other hr_star ha ha_le
      (fun _ hx ↦ HolomorphicOn.extend_restrict _ _ hx) hφ_pos
      (fun _ _ ↦ by simp [momentTimeCoeff_def]) (formalSolution_isFormalSolution eq φ 0) hσ'⟩

/-- Concrete `NonlinearMomentPDE 1` witness (`∂_t u - ∂_{m₁;x} u = 0` with `s₀ = 1`, `s₁ = 2`,
`criticalValue = 1`) jointly inhabiting all structural hypotheses of
`exists_optimality_data_of_exEq`. -/
theorem exists_exEq_pde_witness :
    ∃ (eq : NonlinearMomentPDE 1),
      eq.ρ = (fun _ ↦ (1 : ℝ)) ∧ SatisfiesAss1 eq ∧ (slopeTerms eq).Nonempty ∧
        criticalValue eq = 1 ∧ ∃ (φ : Fin eq.κ → HolomorphicPolydisc eq.ρ)
          (f u : PowerSeries (HolomorphicPolydisc eq.ρ)),
          IsFormalSolution eq φ f u ∧ IsGevreyOrder 0 f ∧
            (∀ σ' < criticalValue eq, ¬ IsGevreyOrder σ' u) := by
  let term0 : MomentPdeTerm 1 1 1 (fun _ ↦ 1) :=
    { n := 1, hn := zero_lt_one, i := fun _ ↦ 0, hi := fun _ ↦ zero_lt_one, q := fun _ _ ↦ 1,
      r := fun _ ↦ 1, hr := fun _ ↦ le_rfl, hiq_inj := fun _ _ _ ↦ Fin.ext (by omega), v := 0,
      coeff := algebraMap ℂ (HolomorphicPolydisc (Fin.cons 1 (fun _ ↦ 1))) (1 : ℝ),
      coeff_t0_ne_zero := fun hρ₀ h ↦ by
        have h0 := congrArg (fun g : HolomorphicPolydisc (fun _ : Fin 1 ↦ 1) ↦
          HolomorphicOn.extend g 0) h
        have hz_sp : (Fin.cons (0 : ℂ) (0 : Fin 1 → ℂ) : Fin 2 → ℂ) ∈
            polydisc (Fin.cons 1 (fun _ ↦ 1)) :=
          mem_polydisc_iff.mpr fun d ↦ by fin_cases d <;> simp [hρ₀]
        rw [extend_evalTimeZero hρ₀ _ (zero_mem_polydisc fun _ ↦ zero_lt_one),
          HolomorphicOn.extend_algebraMap _ hz_sp, HolomorphicOn.extend_zero] at h0
        exact one_ne_zero h0 }
  let eq : NonlinearMomentPDE 1 :=
    { s₀ := 1, hs₀ := zero_lt_one, m₀ := gammaMomentFunction 1,
      hm₀ := isRegularMomentFunction_gamma zero_lt_one, s := fun _ ↦ 2, hs := fun _ ↦ by norm_num,
      m := fun _ ↦ gammaMomentFunction 2, hm := fun _ ↦ isRegularMomentFunction_gamma zero_lt_two,
      ρ₀ := 1, hρ₀ := zero_lt_one, ρ := fun _ ↦ 1, hρ := fun _ ↦ zero_lt_one, κ := 1, hκ := le_rfl,
      numTerms := 1, hnumTerms := zero_lt_one, terms := fun _ ↦ term0,
      terms_inj := fun _ _ _ ↦ Fin.ext (by omega) }
  have hAss1 : SatisfiesAss1 eq :=
    (satisfiesAss1_def eq).mpr fun k ↦ by rw [Fin.eq_zero k]; simp [eq, term0]
  have hk_mem : (0 : Fin eq.numTerms) ∈ slopeTerms eq := by
    rw [mem_slopeTerms_iff]; simp [eq, term0, termX_def, weightedOrder_def]
  have hS : (slopeTerms eq).Nonempty := ⟨0, hk_mem⟩
  have hmin : minSlope eq hS = edgeSlope eq 0 := by
    rw [minSlope_def]; exact le_antisymm (Finset.inf'_le _ hk_mem)
      (Finset.le_inf' _ _ fun k _ ↦ by rw [Fin.eq_zero k])
  have hcrit : criticalValue eq = 1 := by
    rw [criticalValue_eq_of_single_factor hAss1 hS hk_mem hmin
      (fun ℓ hℓ ↦ absurd (Fin.eq_zero ℓ) hℓ) rfl]; simp [eq, term0]; norm_num
  exact ⟨eq, rfl, hAss1, hS, hcrit, exists_optimality_data_of_exEq rfl hAss1 hS
    (fun _ ↦ zero_lt_one) (fun _ ↦ rfl) hk_mem hmin (fun ℓ hℓ ↦ absurd (Fin.eq_zero ℓ) hℓ) rfl⟩

end Proposition67

end Papers.arxiv_2309_01702
