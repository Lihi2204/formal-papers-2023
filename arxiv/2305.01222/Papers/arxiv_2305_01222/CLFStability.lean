module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Schneeberger, Florian Dörfler,
   Silvia Mastellone, "SOS Construction of Compatible Control Lyapunov and Barrier Functions",
   arXiv:2305.01222 (v1), https://arxiv.org/abs/2305.01222v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2305_01222.SOSProgram

import Mathlib.Tactic

/-!
# Safety Predicates and Control Lyapunov Function Closed-Loop Stability

This module formalizes Section 2.1 and Section 3.1 of Schneeberger, Dörfler, and Mastellone, *"SOS
Construction of Compatible Control Lyapunov and Barrier Functions"* (`arXiv:2305.01222v1`):

1. **Safety and forward invariance (Section 2.1)**: `IsSafe` and `IsSafeOn` built on
   `ODE.IsForwardInvariant` and `ODE.IsForwardInvariantOn`.
2. **Control Lyapunov Functions (CLFs) and closed-loop stability (Section 3.1)**: `inputColumn`,
   `IsCLF` (Definition 1), empty-set reformulation `isCLF_iff_emptySet`, derivation from
   `IsCLFSOSCertificate` (`IsCLFSOSCertificate.isCLF`), Lyapunov stability
   `isLyapunovStable_of_fderiv_nonpos`, local asymptotic stability
   `isLocallyAsymptoticallyStable_of_clf_dissipation`, asymptotic stability on compact
   forward-invariant sets `isGloballyAsymptoticallyStableIn_of_compact_invariant`, equilibrium
   extraction `IsCLFSOSCertificate.isEquilibrium_of_isPosDefWrt`, unconditional local asymptotic
   stability `IsCLFSOSCertificate.isLocallyAsymptoticallyStable`, global asymptotic stability under
   compact sublevel sets (repaired Lemma 1), and the counterexample
   `not_isGloballyAsymptoticallyStableIn_of_isCLFSOSCertificate` refuting global asymptotic
   stability without compact sublevel sets.
3. **Regularity of polynomial and rational closed-loop vector fields**:
   `continuous_closedLoop_rationalController`, `contDiff_closedLoop_rationalController`, and
   `contDiff_polyEval`.

## Main declarations

- `Papers.arxiv_2305_01222.IsSafe`, `Papers.arxiv_2305_01222.IsSafeOn`.
- `Papers.arxiv_2305_01222.inputColumn`, `Papers.arxiv_2305_01222.IsCLF`,
  `Papers.arxiv_2305_01222.isCLF_iff_emptySet`,
  `Papers.arxiv_2305_01222.IsCLFSOSCertificate.isCLF`.
- `Papers.arxiv_2305_01222.isLyapunovStable_of_fderiv_nonpos`,
  `Papers.arxiv_2305_01222.isLocallyAsymptoticallyStable_of_clf_dissipation`,
  `Papers.arxiv_2305_01222.isGloballyAsymptoticallyStableIn_of_compact_invariant`,
  `Papers.arxiv_2305_01222.isGloballyAsymptoticallyStableIn_univ_of_compact_sublevel`,
  `Papers.arxiv_2305_01222.IsCLFSOSCertificate.isEquilibrium_of_isPosDefWrt`,
  `Papers.arxiv_2305_01222.IsCLFSOSCertificate.isLocallyAsymptoticallyStable`,
  `IsCLFSOSCertificate.isGloballyAsymptoticallyStableIn_of_compact_sublevel` (repaired Lemma 1),
  `Papers.arxiv_2305_01222.not_isGloballyAsymptoticallyStableIn_of_isCLFSOSCertificate`.
- `Papers.arxiv_2305_01222.continuous_closedLoop_rationalController`,
  `Papers.arxiv_2305_01222.contDiff_closedLoop_rationalController`,
  `Papers.arxiv_2305_01222.contDiff_polyEval`.

## Source correspondence

Corresponds to `ifacconf.tex`:
- Section 2.1 (Safety): `IsSafe`, `IsSafeOn`.
- Section 3.1 (`\label{def:clf}`, Eqs. (9)–(14)): `IsCLF`,
  `isCLF_iff_emptySet`, `IsCLFSOSCertificate.isCLF`,
  `isLocallyAsymptoticallyStable_of_clf_dissipation`,
  `IsCLFSOSCertificate.isEquilibrium_of_isPosDefWrt`,
  `IsCLFSOSCertificate.isLocallyAsymptoticallyStable`,
  `IsCLFSOSCertificate.isGloballyAsymptoticallyStableIn_of_compact_sublevel`,
  `not_isGloballyAsymptoticallyStableIn_of_isCLFSOSCertificate`.

## Formalization notes

See `Papers/arxiv_2305_01222/README.md` (`## Formalization Notes`) for Lemma 1: positive
definiteness of a polynomial `V` w.r.t. `x*` does not
imply radial unboundedness in dimension `n ≥ 2`, and `IsCLFSOSCertificate` with `IsPosDefWrt`
need not yield global asymptotic stability on `Set.univ` without compact sublevel sets (witnessed
by `not_isGloballyAsymptoticallyStableIn_of_isCLFSOSCertificate`). Global asymptotic stability
requires compact sublevel sets (or radial unboundedness) of `V`, whereas closed-loop equilibrium,
local asymptotic stability, and asymptotic stability on compact forward-invariant safe sets hold
unconditionally.
-/

public section

namespace Papers.arxiv_2305_01222

open Filter Metric MvPolynomial Set Topology
open scoped Matrix

/-! ### Safety and forward invariance -/

section Safety

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An autonomous dynamical system `dx/dt = v(x)` is *safe* with respect to a safe set `Xs` and an
allowable set `Xa` if `Xs` is globally forward invariant under `v` and `Xs ⊆ Xa`. -/
@[expose] def IsSafe (v : E → E) (Xs Xa : Set E) : Prop :=
  ODE.IsForwardInvariant v Xs ∧ Xs ⊆ Xa

/-- Explicit definitional formula for `IsSafe`. -/
theorem isSafe_def (v : E → E) (Xs Xa : Set E) :
    IsSafe v Xs Xa = (ODE.IsForwardInvariant v Xs ∧ Xs ⊆ Xa) := rfl

/-- Characterization of `IsSafe`. -/
@[grind =] theorem isSafe_iff (v : E → E) (Xs Xa : Set E) :
    IsSafe v Xs Xa ↔ ODE.IsForwardInvariant v Xs ∧ Xs ⊆ Xa := Iff.rfl

/-- Domain-relative safety of `dx/dt = v(x)` on `Ω` with respect to safe set `Xs` and allowable
set `Xa`. -/
@[expose] def IsSafeOn (v : E → E) (Ω Xs Xa : Set E) : Prop :=
  ODE.IsForwardInvariantOn v Ω Xs ∧ Xs ⊆ Xa

/-- Explicit definitional formula for `IsSafeOn`. -/
theorem isSafeOn_def (v : E → E) (Ω Xs Xa : Set E) :
    IsSafeOn v Ω Xs Xa = (ODE.IsForwardInvariantOn v Ω Xs ∧ Xs ⊆ Xa) := rfl

/-- Characterization of `IsSafeOn`. -/
@[grind =] theorem isSafeOn_iff (v : E → E) (Ω Xs Xa : Set E) :
    IsSafeOn v Ω Xs Xa ↔ ODE.IsForwardInvariantOn v Ω Xs ∧ Xs ⊆ Xa := Iff.rfl

end Safety

/-! ### Control Lyapunov Functions and closed-loop stability -/

section CLF

/-- `j`-th input column vector `G(x) e_j ∈ EuclideanSpace ℝ (Fin n)` of `sys` at state `x`. -/
@[expose] noncomputable def inputColumn {n m : ℕ} (sys : PolyControlSystem n m)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ sys.evalInputMatrix x i j)

/-- Explicit definitional formula for `inputColumn`. -/
theorem inputColumn_def {n m : ℕ} (sys : PolyControlSystem n m)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    inputColumn sys x j = WithLp.toLp 2 (fun i ↦ sys.evalInputMatrix x i j) := rfl

/-- Coordinate evaluation of `inputColumn`. -/
@[simp, grind =] theorem inputColumn_apply {n m : ℕ} (sys : PolyControlSystem n m)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) (i : Fin n) :
    inputColumn sys x j i = polyEval (sys.G i j) x := rfl

/-- Directional derivative of `polyEval V` along the drift field `sys.evalDrift x`. -/
theorem fderiv_polyEval_evalDrift {n m : ℕ} (sys : PolyControlSystem n m)
    (V : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (polyEval V) x (sys.evalDrift x) =
      ∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i V) * polyEval (sys.f i) x := by
  rw [fderiv_polyEval_apply]
  simp

/-- Directional derivative of `polyEval V` along the `j`-th input column `inputColumn sys x j`. -/
theorem fderiv_polyEval_inputColumn {n m : ℕ} (sys : PolyControlSystem n m)
    (V : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    fderiv ℝ (polyEval V) x (inputColumn sys x j) =
      ∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i V) * polyEval (sys.G i j) x := by
  rw [fderiv_polyEval_apply]
  simp

/-- A differentiable scalar function `V : EuclideanSpace ℝ (Fin n) → ℝ` is a *Control Lyapunov
Function (CLF)* for `sys` with respect to `xStar` if `V` is positive definite w.r.t. `xStar` and
`∇V(x)ᵀ f(x) < 0` whenever `∇V(x)ᵀ G(x) = 0` and `x ≠ xStar`. -/
@[expose] def IsCLF {n m : ℕ} (sys : PolyControlSystem n m)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  Differentiable ℝ V ∧
  IsPosDefWrt V xStar ∧
  ∀ x : EuclideanSpace ℝ (Fin n), x ≠ xStar →
    (∀ j : Fin m, fderiv ℝ V x (inputColumn sys x j) = 0) →
    fderiv ℝ V x (sys.evalDrift x) < 0

/-- Explicit definitional formula for `IsCLF`. -/
theorem isCLF_def {n m : ℕ} (sys : PolyControlSystem n m)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsCLF sys V xStar =
      (Differentiable ℝ V ∧
      IsPosDefWrt V xStar ∧
      ∀ x : EuclideanSpace ℝ (Fin n), x ≠ xStar →
        (∀ j : Fin m, fderiv ℝ V x (inputColumn sys x j) = 0) →
        fderiv ℝ V x (sys.evalDrift x) < 0) := rfl

/-- Characterization of `IsCLF`. -/
@[grind =] theorem isCLF_iff {n m : ℕ} (sys : PolyControlSystem n m)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsCLF sys V xStar ↔
      Differentiable ℝ V ∧
      IsPosDefWrt V xStar ∧
      ∀ x : EuclideanSpace ℝ (Fin n), x ≠ xStar →
        (∀ j : Fin m, fderiv ℝ V x (inputColumn sys x j) = 0) →
        fderiv ℝ V x (sys.evalDrift x) < 0 := Iff.rfl

/-- Empty-set reformulation of the CLF decrease condition (Eq. (10)). -/
theorem isCLF_iff_emptySet {n m : ℕ} (sys : PolyControlSystem n m)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsCLF sys V xStar ↔
      Differentiable ℝ V ∧
      IsPosDefWrt V xStar ∧
      {x : EuclideanSpace ℝ (Fin n) |
        0 ≤ fderiv ℝ V x (sys.evalDrift x) ∧
        (∀ j : Fin m, fderiv ℝ V x (inputColumn sys x j) = 0) ∧
        x ≠ xStar} = ∅ := by
  rw [isCLF_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [Set.mem_ofPred_eq, not_and]
  exact ⟨fun h x hdrift hG hne ↦ absurd (h x hne hG) (not_lt.mpr hdrift),
    fun h x hne hG ↦ lt_of_not_ge fun hdrift ↦ h x hdrift hG hne⟩

/-- Every CLF SOS certificate (Eq. (12)) with positive-definite `V` and nondegenerate regularization
`l` certifies that `polyEval V` is a CLF for `sys`. -/
theorem IsCLFSOSCertificate.isCLF {n m : ℕ} {sys : PolyControlSystem n m}
    {V l s₁ : MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ} {ε₁ : ℝ}
    (h : IsCLFSOSCertificate sys V l s₁ p ε₁) :
    ∃ xStar : EuclideanSpace ℝ (Fin n), IsCLF sys (polyEval V) xStar := by
  have hs₁_pos_all : ∀ x, 0 < polyEval s₁ x := IsCLFSOSCertificate.pos_polyEval_s₁ h
  obtain ⟨⟨xStar, hV, _, hl_ne⟩, _, _, hsos⟩ := h
  refine ⟨xStar, fun x ↦ (hasFDerivAt_polyEval V x).differentiableAt, hV, fun x hx hG ↦ ?_⟩
  have hs₁_pos : 0 < polyEval s₁ x := hs₁_pos_all x
  have hev := polyEval_nonneg_of_isSumSq hsos x
  simp only [polyEval_apply] at hev
  simp only [map_sub, map_neg, map_sum, map_add, map_mul, map_pow] at hev
  have hG_sum :
      ∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i V) *
        ∑ j : Fin m, MvPolynomial.eval x (sys.G i j) * MvPolynomial.eval x (p j) = 0 := by
    calc ∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i V) *
            ∑ j : Fin m, MvPolynomial.eval x (sys.G i j) * MvPolynomial.eval x (p j)
        = ∑ i : Fin n, ∑ j : Fin m,
            (MvPolynomial.eval x (MvPolynomial.pderiv i V) * MvPolynomial.eval x (sys.G i j)) *
              MvPolynomial.eval x (p j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin m,
            (∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i V) *
              MvPolynomial.eval x (sys.G i j)) * MvPolynomial.eval x (p j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
      _ = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hj := hG j
          rw [fderiv_polyEval_inputColumn] at hj
          simp only [polyEval_apply] at hj
          rw [hj, zero_mul]
  have hl_pos : 0 < (MvPolynomial.eval x l) ^ 2 := pow_two_pos_of_ne_zero (hl_ne x hx)
  have hprod :
      MvPolynomial.eval x s₁ *
        ∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i V) * MvPolynomial.eval x (sys.f i) <
      0 := by
    have hsum_distrib :
        ∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i V) *
          (MvPolynomial.eval x s₁ * MvPolynomial.eval x (sys.f i) +
            ∑ j : Fin m, MvPolynomial.eval x (sys.G i j) * MvPolynomial.eval x (p j)) =
        MvPolynomial.eval x s₁ *
          (∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i V) *
            MvPolynomial.eval x (sys.f i)) +
          ∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i V) *
            ∑ j : Fin m, MvPolynomial.eval x (sys.G i j) * MvPolynomial.eval x (p j) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ by ring)
    linarith
  rw [fderiv_polyEval_evalDrift]
  simp only [polyEval_apply] at hs₁_pos ⊢
  exact neg_of_mul_neg_right hprod hs₁_pos.le

private lemma first_exit_ball_of_continuous {E : Type*} [PseudoMetricSpace E]
    {x : ℝ → E} {xStar : E} {r T : ℝ} (hT : 0 ≤ T)
    (hx_cont : ContinuousOn x (Icc 0 T)) (hx0 : dist (x 0) xStar < r)
    (hxT : r ≤ dist (x T) xStar) :
    ∃ tstar ∈ Ioc (0 : ℝ) T, dist (x tstar) xStar = r ∧
      ∀ s ∈ Icc (0 : ℝ) tstar, dist (x s) xStar ≤ r := by
  let A : Set ℝ := {s ∈ Icc 0 T | r ≤ dist (x s) xStar}
  let tstar := sInf A
  have hdist_cont : ContinuousOn (fun s ↦ dist (x s) xStar) (Icc 0 T) :=
    (continuous_id.dist continuous_const).comp_continuousOn hx_cont
  have hA_closed : IsClosed A :=
    hdist_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hmem : tstar ∈ A := hA_closed.csInf_mem ⟨T, ⟨hT, le_rfl⟩, hxT⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hpos : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦ by linarith [h ▸ hmem.2]
  have hlt : ∀ s ∈ Ico (0 : ℝ) tstar, dist (x s) xStar < r := fun s hs ↦ by_contra fun hnot ↦
    not_le_of_gt hs.2 (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
      ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hnot⟩)
  have hle : dist (x tstar) xStar ≤ r := by
    have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hpos]; infer_instance
    exact le_of_tendsto
      ((hdist_cont tstar hmem.1).mono fun s (hs : s ∈ Ico 0 tstar) ↦ ⟨hs.1, hs.2.le.trans hmem.1.2⟩)
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt s hs).le)
  have heq : dist (x tstar) xStar = r := le_antisymm hle hmem.2
  refine ⟨tstar, ⟨hpos, hmem.1.2⟩, heq, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.2 with rfl | hslt
  · exact heq.le
  · exact (hlt s ⟨hs.1, hslt⟩).le

private lemma antitoneOn_comp_of_fderiv_nonpos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {V : E → ℝ} {S : Set E} {x : ℝ → E} {a b : ℝ}
    (hx_sol : ∀ t ∈ Icc a b, HasDerivWithinAt x (v (x t)) (Icc a b) t)
    (hx_mem : ∀ t ∈ Icc a b, x t ∈ S)
    (hV_diff : ∀ z ∈ S, DifferentiableAt ℝ V z)
    (hdiss : ∀ z ∈ S, fderiv ℝ V z (v z) ≤ 0) :
    AntitoneOn (V ∘ x) (Icc a b) := by
  have hcont : ContinuousOn (V ∘ x) (Icc a b) := fun t ht ↦
    ((hV_diff (x t) (hx_mem t ht)).continuousAt.comp_continuousWithinAt
      (hx_sol t ht).continuousWithinAt)
  have hd : ∀ t ∈ Ico a b, HasDerivWithinAt (V ∘ x) (fderiv ℝ V (x t) (v (x t))) (Ici t) t := by
    intro t ht
    have hxt : HasDerivWithinAt x (v (x t)) (Ici t) t :=
      (hx_sol t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2,
          fun u hu ↦ ⟨ht.1.trans hu.2, le_of_lt hu.1⟩⟩)
    exact (hV_diff (x t) (hx_mem t (Ico_subset_Icc_self ht))).hasFDerivAt.comp_hasDerivWithinAt
      t hxt
  intro s hs t ht hst
  have hcont_st : ContinuousOn (V ∘ x) (Icc s t) := hcont.mono (Icc_subset_Icc hs.1 ht.2)
  have hd_st : ∀ u ∈ Ico s t,
      HasDerivWithinAt (V ∘ x) (fderiv ℝ V (x u) (v (x u))) (Ici u) u := fun u hu ↦
    hd u ⟨hs.1.trans hu.1, hu.2.trans_le ht.2⟩
  have hres := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := V ∘ x)
    (V' := fun u ↦ fderiv ℝ V (x u) (v (x u))) (lam := 0) hcont_st hd_st
    (fun u hu ↦ by
      simpa using hdiss (x u) (hx_mem u ⟨hs.1.trans hu.1, hu.2.le.trans ht.2⟩)) ⟨hst, le_rfl⟩
  simpa using hres

private lemma pos_min_on_sphere {n : ℕ} [NeZero n] {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hV_cont : Continuous V) (hV_pos : IsPosDefWrt V xStar)
    {r : ℝ} (hr : 0 < r) :
    ∃ m > (0 : ℝ), ∀ z : EuclideanSpace ℝ (Fin n), dist z xStar = r → m ≤ V z := by
  have hS_comp : IsCompact (Metric.sphere xStar r) := isCompact_sphere xStar r
  have hS_ne : (Metric.sphere xStar r).Nonempty := by
    let e0 : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (Pi.single 0 r)
    refine ⟨xStar + e0, ?_⟩
    rw [Metric.mem_sphere, dist_self_add_left]
    have hnorm : ‖e0‖ = r := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin n, ‖e0 i‖ ^ 2 = r ^ 2 := by
        rw [Finset.sum_eq_single 0]
        · simp [e0, abs_of_pos hr]
        · intro i _ hi
          simp [e0, hi]
        · intro h
          exact absurd (Finset.mem_univ 0) h
      rw [hsum, Real.sqrt_sq hr.le]
    exact hnorm
  obtain ⟨zMin, hzMin, hmin⟩ := hS_comp.exists_isMinOn hS_ne hV_cont.continuousOn
  have hz_ne : zMin ≠ xStar := fun h ↦ by
    rw [Metric.mem_sphere, h, dist_self] at hzMin
    linarith
  exact ⟨V zMin, hV_pos.2 zMin hz_ne, fun z hz ↦ hmin hz⟩

/-- **Lyapunov stability at `xStar`** in finite dimensions: any $C^1$ positive-definite function
`V` with `∇V(x) · v(x) ≤ 0` near `xStar` renders `xStar` Lyapunov stable
(`ODE.IsLyapunovStable`). -/
theorem isLyapunovStable_of_fderiv_nonpos {n : ℕ} {v : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hv0 : v xStar = 0)
    (hV_diff : Differentiable ℝ V) (hV_pos : IsPosDefWrt V xStar)
    (hdiss : ∀ x, fderiv ℝ V x (v x) ≤ 0) :
    ODE.IsLyapunovStable v xStar := by
  rw [ODE.isLyapunovStable_iff]
  refine ⟨hv0, fun ε hε ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨1, zero_lt_one, fun T hT x hx _ t ht ↦ ?_⟩
    have : x t = xStar := Subsingleton.elim _ _
    simpa [this] using hε
  · have : NeZero n := ⟨hn0⟩
    let r : ℝ := min ε 1
    have hr : 0 < r := lt_min hε zero_lt_one
    obtain ⟨m, hm, hmin⟩ := pos_min_on_sphere hV_diff.continuous hV_pos hr
    have hcont0 : ContinuousAt V xStar := hV_diff.continuous.continuousAt
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp hcont0 m hm
    refine ⟨min δ₁ r, lt_min hδ₁ hr, fun T hT x hx hx0 t ht ↦ ?_⟩
    have hlt_r : dist (x t) xStar < r := by
      by_contra hnot
      obtain ⟨tstar, htstar, htstar_eq, _⟩ :=
        first_exit_ball_of_continuous ht.1 (hx.continuousOn.mono (Icc_subset_Icc_right ht.2))
          (hx0.trans_le (min_le_right _ _)) (not_lt.mp hnot)
      have hanti := antitoneOn_comp_of_fderiv_nonpos
        (fun s hs ↦ (hx.hasDerivWithinAt ⟨hs.1, hs.2.trans (htstar.2.trans ht.2)⟩).mono
          (Icc_subset_Icc (le_rfl : (0 : ℝ) ≤ 0) (htstar.2.trans ht.2)))
        (fun _ _ ↦ Set.mem_univ _) (fun z _ ↦ hV_diff z) (fun z _ ↦ hdiss z)
      have hV_le : V (x tstar) ≤ V (x 0) :=
        hanti ⟨le_rfl, htstar.1.le⟩ ⟨htstar.1.le, le_rfl⟩ htstar.1.le
      have hVx0 : V (x 0) < m := by
        have hb := hball (hx0.trans_le (min_le_left _ _))
        rw [Real.dist_eq, hV_pos.1, sub_zero, abs_of_nonneg (hV_pos.nonneg (x 0))] at hb
        exact hb
      linarith [hmin (x tstar) htstar_eq]
    exact hlt_r.trans_le (min_le_left _ _)

private lemma tendsto_of_compact_forwardInvariant_strict_lyapunov {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hv_cont : Continuous v)
    (hV_c1 : ContDiff ℝ 1 V) (hV_pos : IsPosDefWrt V xStar)
    (hdiss : ∀ x, x ≠ xStar → fderiv ℝ V x (v x) < 0)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : ODE.IsGlobalForwardODESol v univ (x 0) x)
    (hxK : ∀ t ≥ 0, x t ∈ K) :
    Tendsto x atTop (𝓝 xStar) := by
  have hV_diff : Differentiable ℝ V := hV_c1.differentiable one_ne_zero
  have hL_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ V z (v z)) :=
    ((hV_c1.continuous_fderiv one_ne_zero).clm_apply hv_cont)
  have hdiss_le : ∀ z, fderiv ℝ V z (v z) ≤ 0 := fun z ↦ by
    rcases eq_or_ne z xStar with rfl | hne
    · rcases eq_or_ne n 0 with rfl | hn0
      · have hv0 : v z = 0 := Subsingleton.elim _ _
        simp [hv0]
      · have : NeZero n := ⟨hn0⟩
        let e0 : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (Pi.single 0 1)
        have he0 : e0 ≠ 0 := fun h ↦ by
          have h0 : e0 0 = (0 : EuclideanSpace ℝ (Fin n)) 0 := congrFun (congrArg WithLp.ofLp h) 0
          simp [e0] at h0
        let seqPt : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ z + ((k + 1 : ℝ)⁻¹) • e0
        have hseq_ne : ∀ k : ℕ, seqPt k ≠ z := fun k h ↦ by
          have hsmul : ((k + 1 : ℝ)⁻¹) • e0 = 0 := by
            dsimp [seqPt] at h
            simpa using congrArg (· - z) h
          rcases smul_eq_zero.mp hsmul with hc | he
          · exact inv_ne_zero (by positivity) hc
          · exact he0 he
        have hseq_lim : Tendsto seqPt atTop (𝓝 z) := by
          have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℝ)⁻¹)) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [seqPt] using tendsto_const_nhds.add (hinv.smul_const e0)
        exact le_of_tendsto (hL_cont.continuousAt.tendsto.comp hseq_lim)
          (Filter.Eventually.of_forall fun k ↦ (hdiss (seqPt k) (hseq_ne k)).le)
    · exact (hdiss z hne).le
  have hVx_anti : AntitoneOn (V ∘ x) (Ici 0) := fun s hs t ht hst ↦
    antitoneOn_comp_of_fderiv_nonpos
      (fun u hu ↦ (hx.hasDerivWithinAt (hs.trans hu.1)).mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr hs)))
      (fun _ _ ↦ Set.mem_univ _) (fun z _ ↦ hV_diff z) (fun z _ ↦ hdiss_le z)
      ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  by_contra hnot_lim
  rw [Metric.tendsto_atTop] at hnot_lim
  push Not at hnot_lim
  obtain ⟨η, hη, hseq⟩ := hnot_lim
  choose tSeq htSeq_ge htSeq_far using fun k : ℕ ↦ hseq (k : ℝ)
  obtain ⟨y, hyK, φ, hφ_mono, hφ_lim⟩ :=
    hK.tendsto_subseq fun k ↦ hxK (tSeq k) (le_trans (Nat.cast_nonneg k) (htSeq_ge k))
  have hy_ne : y ≠ xStar := by
    intro hy_eq
    have hdist_lim : Tendsto (fun k ↦ dist (x (tSeq (φ k))) xStar) atTop (𝓝 (dist y xStar)) :=
      (continuous_id.dist continuous_const).continuousAt.tendsto.comp hφ_lim
    rw [hy_eq, dist_self] at hdist_lim
    have hlt := (Metric.tendsto_atTop.mp hdist_lim η hη)
    obtain ⟨k, hk⟩ := hlt
    have hk0 := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hk0
    linarith [htSeq_far (φ k)]
  have hLy_neg : fderiv ℝ V y (v y) < 0 := hdiss y hy_ne
  obtain ⟨ρ, hρ, hball_neg⟩ := Metric.continuousAt_iff.mp hL_cont.continuousAt
    ((-fderiv ℝ V y (v y)) / 2) (by linarith)
  have hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, ‖v z‖ ≤ M := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, le_rfl, fun _ h ↦ h.elim⟩
    · obtain ⟨zMax, _, hzMax⟩ := hK.exists_isMaxOn hKne hv_cont.norm.continuousOn
      exact ⟨max (‖v zMax‖) 0, le_max_right _ _, fun z hz ↦ (hzMax hz).trans (le_max_left _ _)⟩
  obtain ⟨M, hM_nonneg, hv_le_M⟩ := hv_bdd
  let τ : ℝ := ρ / (2 * (M + 1))
  have hτ_pos : 0 < τ := div_pos hρ (by positivity)
  have hdrop : ∀ k : ℕ, dist (x (tSeq (φ k))) y < ρ / 2 →
      V (x (tSeq (φ k) + τ)) ≤ V (x (tSeq (φ k))) - ((-fderiv ℝ V y (v y)) / 2) * τ := by
    intro k hnear
    let t0 := tSeq (φ k)
    have ht0 : 0 ≤ t0 := le_trans (Nat.cast_nonneg _) (htSeq_ge (φ k))
    have hlip : ∀ s ∈ Icc t0 (t0 + τ), dist (x s) (x t0) ≤ M * (s - t0) := fun s hs ↦ by
      by_cases hxeq : x s = x t0
      · rw [hxeq, dist_self]
        exact mul_nonneg hM_nonneg (sub_nonneg.mpr hs.1)
      · have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨x s, x t0, hxeq⟩⟩
        rw [dist_eq_norm]
        obtain ⟨L, hL_norm, hL_apply⟩ := exists_dual_vector' ℝ (x s - x t0)
        simp only [RCLike.ofReal_real_eq_id, id_eq] at hL_apply
        rw [← hL_apply]
        have hsc_cont : ContinuousOn (fun u ↦ L (x u - x t0) - M * (u - t0)) (Icc t0 s) :=
          ((L.continuous.comp_continuousOn ((hx.continuousOn.mono
            (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht0))).sub continuousOn_const)).sub
            (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
        have hsc_der : ∀ u ∈ Ico t0 s,
            HasDerivWithinAt (fun u ↦ L (x u - x t0) - M * (u - t0))
              (L (v (x u)) - M) (Ici u) u := fun u hu ↦ by
          have hxu : HasDerivWithinAt (fun w ↦ x w - x t0) (v (x u)) (Ici u) u :=
            ((hx.hasDerivWithinAt (ht0.trans hu.1)).mono
              (Ici_subset_Ici.mpr (ht0.trans hu.1))).sub_const (x t0)
          have hlin : HasDerivWithinAt (fun w ↦ M * (w - t0)) M (Ici u) u := by
            simpa using (((hasDerivAt_id' u).sub_const t0).const_mul M).hasDerivWithinAt
          exact (L.hasFDerivAt.comp_hasDerivWithinAt u hxu).sub hlin
        have hsc_nonpos : ∀ u ∈ Ico t0 s, L (v (x u)) - M ≤ 0 := fun u hu ↦ by
          have hLu : L (v (x u)) ≤ ‖L‖ * ‖v (x u)‖ :=
            (Real.le_norm_self (L (v (x u)))).trans (L.le_opNorm (v (x u)))
          have hvM : ‖v (x u)‖ ≤ M := hv_le_M (x u) (hxK u (ht0.trans hu.1))
          nlinarith [norm_nonneg (v (x u))]
        have hmv0 := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
          hsc_cont hsc_der (fun u hu ↦ by simpa using hsc_nonpos u hu) ⟨hs.1, le_rfl⟩
        simp only [sub_self, map_zero, mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one] at hmv0
        linarith
    have hinside : ∀ s ∈ Icc t0 (t0 + τ), dist (x s) y < ρ := fun s hs ↦ by
      calc dist (x s) y ≤ dist (x s) (x t0) + dist (x t0) y := dist_triangle _ _ _
        _ ≤ M * (s - t0) + dist (x t0) y := by gcongr; exact hlip s hs
        _ < M * τ + ρ / 2 := add_lt_add_of_le_of_lt
              (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hM_nonneg) hnear
        _ ≤ (M + 1) * (ρ / (2 * (M + 1))) + ρ / 2 := by
              nlinarith [hτ_pos]
        _ = ρ := by field_simp; ring
    have hd_sub : ∀ s ∈ Ico t0 (t0 + τ),
        HasDerivWithinAt (V ∘ x) (fderiv ℝ V (x s) (v (x s))) (Ici s) s := fun s hs ↦
      (hV_diff (x s)).hasFDerivAt.comp_hasDerivWithinAt s
        ((hx.hasDerivWithinAt (ht0.trans hs.1)).mono (Ici_subset_Ici.mpr (ht0.trans hs.1)))
    have hslope : ∀ s ∈ Ico t0 (t0 + τ),
        fderiv ℝ V (x s) (v (x s)) ≤ -((-fderiv ℝ V y (v y)) / 2) := fun s hs ↦ by
      have hb := hball_neg (hinside s (Ico_subset_Icc_self hs))
      rw [Real.dist_eq] at hb
      linarith [(abs_lt.mp hb).2]
    let cDrop : ℝ := (-fderiv ℝ V y (v y)) / 2
    have hmv := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (V := fun u ↦ V (x u) + cDrop * u)
      (V' := fun u ↦ fderiv ℝ V (x u) (v (x u)) + cDrop)
      (lam := 0)
      ((hV_diff.continuous.comp_continuousOn
        (hx.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht0)))).add
        (continuousOn_const.mul continuousOn_id))
      (fun s hs ↦ (hd_sub s hs).add
        (by simpa using ((hasDerivAt_id' s).const_mul cDrop).hasDerivWithinAt))
      (fun s hs ↦ by
        have hsl : fderiv ℝ V (x s) (v (x s)) ≤ -cDrop := hslope s hs
        simp only [zero_mul, neg_zero]
        linarith)
      ⟨by linarith, le_rfl⟩
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hmv
    dsimp [cDrop] at hmv
    linarith
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hφ_lim (ρ / 2) (half_pos hρ)
  have hsteps : ∀ m : ℕ, ∃ k ≥ N₀,
      V (x (tSeq (φ k) + τ)) ≤ V (x 0) - (m + 1 : ℝ) * (((-fderiv ℝ V y (v y)) / 2) * τ) := by
    intro m
    induction m with
    | zero =>
      refine ⟨N₀, le_rfl, ?_⟩
      have h0 := hdrop N₀ (hN₀ N₀ le_rfl)
      have ht0 : 0 ≤ tSeq (φ N₀) := le_trans (Nat.cast_nonneg _) (htSeq_ge (φ N₀))
      have hanti0 : V (x (tSeq (φ N₀))) ≤ V (x 0) :=
        hVx_anti le_rfl ht0 ht0
      linarith
    | succ m ih =>
      obtain ⟨k, hkN, hkm⟩ := ih
      have hex : ∃ k' > k, tSeq (φ k) + τ ≤ tSeq (φ k') := by
        have hlim_t : Tendsto (fun j ↦ (φ j : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
        have hev_both : ∀ᶠ j : ℕ in atTop,
            (k + 1 : ℝ) ≤ (j : ℝ) ∧ tSeq (φ k) + τ ≤ (φ j : ℝ) :=
          (Filter.tendsto_atTop.mp tendsto_natCast_atTop_atTop (k + 1 : ℝ)).and
            (Filter.tendsto_atTop.mp hlim_t (tSeq (φ k) + τ))
        obtain ⟨k', hk'⟩ := Filter.eventually_atTop.mp hev_both
        obtain ⟨hk1, hφk'⟩ := hk' k' le_rfl
        have hk_lt : k < k' := by
          have : k + 1 ≤ k' := by exact_mod_cast hk1
          omega
        exact ⟨k', hk_lt, hφk'.trans (htSeq_ge (φ k'))⟩
      obtain ⟨k', hk'gt, ht_le⟩ := hex
      refine ⟨k', hkN.trans hk'gt.le, ?_⟩
      have hdrop' := hdrop k' (hN₀ k' (hkN.trans hk'gt.le))
      have ht_prev : 0 ≤ tSeq (φ k) + τ :=
        add_nonneg (le_trans (Nat.cast_nonneg _) (htSeq_ge (φ k))) hτ_pos.le
      have hanti' : V (x (tSeq (φ k'))) ≤ V (x (tSeq (φ k) + τ)) :=
        hVx_anti ht_prev (ht_prev.trans ht_le) ht_le
      push_cast
      linarith
  let cStep : ℝ := ((-fderiv ℝ V y (v y)) / 2) * τ
  have hcStep : 0 < cStep := mul_pos (by linarith) hτ_pos
  obtain ⟨m, hm_big⟩ := exists_nat_gt (V (x 0) / cStep)
  obtain ⟨k, _, hVk⟩ := hsteps m
  have ht_end : 0 ≤ tSeq (φ k) + τ :=
    add_nonneg (le_trans (Nat.cast_nonneg _) (htSeq_ge (φ k))) hτ_pos.le
  have hnonneg : 0 ≤ V (x (tSeq (φ k) + τ)) := hV_pos.nonneg _
  have hmul : V (x 0) < (m + 1 : ℝ) * cStep := by
    have h1 : V (x 0) / cStep < (m + 1 : ℝ) := hm_big.trans (by linarith)
    exact (div_lt_iff₀ hcStep).mp h1
  dsimp [cStep] at hmul
  linarith

/-- **Local asymptotic stability of a CLF-stabilized closed-loop system**: if `V` is $C^1$ and
positive definite w.r.t. `xStar` and `∇V(x) · v(x) < 0` for all `x ≠ xStar`, then `xStar` is
locally asymptotically stable (`ODE.IsLocallyAsymptoticallyStable`). -/
theorem isLocallyAsymptoticallyStable_of_clf_dissipation {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hv_cont : Continuous v) (hv0 : v xStar = 0)
    (hV_c1 : ContDiff ℝ 1 V) (hV_pos : IsPosDefWrt V xStar)
    (hdiss : ∀ x, x ≠ xStar → fderiv ℝ V x (v x) < 0) :
    ODE.IsLocallyAsymptoticallyStable v xStar := by
  have hV_diff : Differentiable ℝ V := hV_c1.differentiable one_ne_zero
  have hlyap : ODE.IsLyapunovStable v xStar :=
    isLyapunovStable_of_fderiv_nonpos hv0 hV_diff hV_pos fun x ↦ by
      rcases eq_or_ne x xStar with rfl | hne
      · simp [hv0]
      · exact (hdiss x hne).le
  rw [ODE.isLocallyAsymptoticallyStable_iff]
  obtain ⟨δ₀, hδ₀, htrap⟩ := hlyap.norm_lt_of_global zero_lt_one
  refine ⟨hlyap, δ₀, hδ₀, fun x hx hx0 ↦ ?_⟩
  refine tendsto_of_compact_forwardInvariant_strict_lyapunov (isCompact_closedBall xStar 1)
    hv_cont hV_c1 hV_pos hdiss hx fun t ht ↦ ?_
  rw [Metric.mem_closedBall]
  exact (htrap x hx hx0 t ht).le

/-- **Asymptotic stability on a compact forward-invariant set**: if `K` is compact and forward
invariant under `v`, `xStar ∈ K`, `V` is $C^1$ and positive definite w.r.t. `xStar`, and
`∇V(x) · v(x) < 0` for all `x ≠ xStar`, then `v` is asymptotically stable on `K`
(`ODE.IsGloballyAsymptoticallyStableIn v K xStar`). -/
theorem isGloballyAsymptoticallyStableIn_of_compact_invariant {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hxStarK : xStar ∈ K)
    (hK_inv : ODE.IsForwardInvariant v K) (hv_cont : Continuous v) (hv0 : v xStar = 0)
    (hV_c1 : ContDiff ℝ 1 V) (hV_pos : IsPosDefWrt V xStar)
    (hdiss : ∀ x, x ≠ xStar → fderiv ℝ V x (v x) < 0) :
    ODE.IsGloballyAsymptoticallyStableIn v K xStar := by
  rw [ODE.isGloballyAsymptoticallyStableIn_iff]
  refine ⟨hxStarK,
    isLyapunovStable_of_fderiv_nonpos hv0 (hV_c1.differentiable one_ne_zero) hV_pos (fun x ↦ by
      rcases eq_or_ne x xStar with rfl | hne
      · simp [hv0]
      · exact (hdiss x hne).le),
    fun x hx hx0 ↦ tendsto_of_compact_forwardInvariant_strict_lyapunov hK hv_cont hV_c1 hV_pos
      hdiss hx fun t ht ↦ hK_inv (x 0) hx0 x hx t ht⟩

/-- **Global asymptotic stability under compact sublevel sets (repaired Lemma 1)**: if `V` is
$C^1$, positive definite w.r.t. `xStar`, has compact sublevel sets `{z | V z ≤ c}`, and satisfies
`∇V(x) · v(x) < 0` for all `x ≠ xStar`, then `v` is globally asymptotically stable on `Set.univ`. -/
theorem isGloballyAsymptoticallyStableIn_univ_of_compact_sublevel {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hv_cont : Continuous v) (hv0 : v xStar = 0)
    (hV_c1 : ContDiff ℝ 1 V) (hV_pos : IsPosDefWrt V xStar)
    (hV_sub_comp : ∀ c : ℝ, IsCompact {z : EuclideanSpace ℝ (Fin n) | V z ≤ c})
    (hdiss : ∀ x, x ≠ xStar → fderiv ℝ V x (v x) < 0) :
    ODE.IsGloballyAsymptoticallyStableIn v univ xStar := by
  have hV_diff : Differentiable ℝ V := hV_c1.differentiable one_ne_zero
  rw [ODE.isGloballyAsymptoticallyStableIn_iff]
  refine ⟨trivial,
    isLyapunovStable_of_fderiv_nonpos hv0 hV_diff hV_pos (fun x ↦ by
      rcases eq_or_ne x xStar with rfl | hne
      · simp [hv0]
      · exact (hdiss x hne).le),
    fun x hx _ ↦ ?_⟩
  have hanti : AntitoneOn (V ∘ x) (Ici 0) := fun s hs t ht hst ↦
    antitoneOn_comp_of_fderiv_nonpos
      (fun u hu ↦ (hx.hasDerivWithinAt (hs.trans hu.1)).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs)))
      (fun _ _ ↦ Set.mem_univ _) (fun z _ ↦ hV_diff z) (fun z _ ↦ by
        rcases eq_or_ne z xStar with rfl | hne
        · simp [hv0]
        · exact (hdiss z hne).le)
      ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  exact tendsto_of_compact_forwardInvariant_strict_lyapunov (hV_sub_comp (V (x 0)))
    hv_cont hV_c1 hV_pos hdiss hx fun t ht ↦ hanti le_rfl ht ht

/-- Continuity criterion for maps into `EuclideanSpace ℝ (Fin n)` via coordinate projections. -/
theorem continuous_to_euclideanSpace {n : ℕ} {α : Type*} [tα : TopologicalSpace α]
    {f : α → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ i : Fin n, @Continuous α ℝ tα _ (fun a ↦ f a i)) :
    @Continuous α (EuclideanSpace ℝ (Fin n)) tα _ f := by
  rw [← (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.comp_continuous_iff]
  exact continuous_pi hf

/-- Coordinate projections of continuous maps into `EuclideanSpace ℝ (Fin n)` are continuous. -/
theorem continuous_euclideanSpace_apply {n : ℕ} {α : Type*} [tα : TopologicalSpace α]
    {f : α → EuclideanSpace ℝ (Fin n)}
    (hf : @Continuous α (EuclideanSpace ℝ (Fin n)) tα _ f) (i : Fin n) :
    @Continuous α ℝ tα _ (fun a ↦ f a i) := by
  have hpi : @Continuous α (Fin n → ℝ) tα _ ((EuclideanSpace.equiv (Fin n) ℝ) ∘ f) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.comp_continuous_iff.mpr hf
  exact (continuous_apply i).comp hpi

/-- The rational closed-loop vector field `sys.closedLoop (rationalController s₁ p)` is continuous
wherever the denominator polynomial `s₁` is nonvanishing. -/
theorem continuous_closedLoop_rationalController {n m : ℕ} (sys : PolyControlSystem n m)
    (s₁ : MvPolynomial (Fin n) ℝ) (p : Fin m → MvPolynomial (Fin n) ℝ)
    (hs₁ : ∀ x, polyEval s₁ x ≠ 0) :
    Continuous (sys.closedLoop (rationalController s₁ p)) := by
  refine continuous_to_euclideanSpace fun i ↦ ?_
  have hcoord : (fun x : EuclideanSpace ℝ (Fin n) ↦
      sys.closedLoop (rationalController s₁ p) x i) =
      fun x ↦ polyEval (sys.f i) x +
        ∑ j : Fin m, polyEval (sys.G i j) x * (polyEval (p j) x / polyEval s₁ x) := by
    ext x
    simp
  rw [hcoord]
  have hsum : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ j : Fin m, polyEval (sys.G i j) x * (polyEval (p j) x / polyEval s₁ x)) := by
    have hterm : ∀ j : Fin m, Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        polyEval (sys.G i j) x * (polyEval (p j) x / polyEval s₁ x)) := fun j ↦
      (continuous_polyEval (sys.G i j)).mul
        ((continuous_polyEval (p j)).div (continuous_polyEval s₁) hs₁)
    fun_prop
  exact (continuous_polyEval (sys.f i)).add hsum

/-- Every multivariate polynomial evaluation `polyEval V` is $C^1$ on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_polyEval {n : ℕ} (V : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ 1 (polyEval V) := by
  classical
  induction V using MvPolynomial.induction_on with
  | C r =>
    have hconst : polyEval (MvPolynomial.C r : MvPolynomial (Fin n) ℝ) = fun _ ↦ r := by
      ext x; simp [polyEval_apply]
    rw [hconst]
    exact contDiff_const
  | add p q ihp ihq =>
    have hadd : polyEval (p + q) = polyEval p + polyEval q := by
      ext x; simp [polyEval_apply]
    rw [hadd]
    exact ihp.add ihq
  | mul_X p j ihp =>
    have hmul : polyEval (p * X j) = fun x ↦ polyEval p x * EuclideanSpace.proj (𝕜 := ℝ) j x := by
      ext x; simp [polyEval_apply]
    rw [hmul]
    exact ihp.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

/-- Smoothness (`C^1`) criterion for maps into `EuclideanSpace ℝ (Fin n)` via coordinates. -/
private lemma contDiff_to_euclideanSpace {n : ℕ} {α : Type*}
    [NormedAddCommGroup α] [NormedSpace ℝ α] {f : α → EuclideanSpace ℝ (Fin n)}
    (hf : ∀ i : Fin n, ContDiff ℝ 1 (fun a ↦ f a i)) :
    ContDiff ℝ 1 f := by
  have heq : f = fun a ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ f a i) := by
    ext a i
    rfl
  rw [heq]
  exact ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.mpr hf))

/-- The rational closed-loop vector field `sys.closedLoop (rationalController s₁ p)` is $C^1$
wherever the denominator polynomial `s₁` is nonvanishing. -/
theorem contDiff_closedLoop_rationalController {n m : ℕ} (sys : PolyControlSystem n m)
    (s₁ : MvPolynomial (Fin n) ℝ) (p : Fin m → MvPolynomial (Fin n) ℝ)
    (hs₁ : ∀ x, polyEval s₁ x ≠ 0) :
    ContDiff ℝ 1 (sys.closedLoop (rationalController s₁ p)) := by
  refine contDiff_to_euclideanSpace fun i ↦ ?_
  have hcoord : (fun x : EuclideanSpace ℝ (Fin n) ↦
      sys.closedLoop (rationalController s₁ p) x i) =
      fun x ↦ polyEval (sys.f i) x +
        ∑ j : Fin m, polyEval (sys.G i j) x * (polyEval (p j) x / polyEval s₁ x) := by
    ext x
    simp
  rw [hcoord]
  have hsum : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ j : Fin m, polyEval (sys.G i j) x * (polyEval (p j) x / polyEval s₁ x)) :=
    ContDiff.sum fun j _ ↦ (contDiff_polyEval (sys.G i j)).mul
      ((contDiff_polyEval (p j)).div (contDiff_polyEval s₁) hs₁)
  exact (contDiff_polyEval (sys.f i)).add hsum

private lemma clf_dissipation_of_isPosDefWrt {n m : ℕ}
    {sys : PolyControlSystem n m} {V l s₁ : MvPolynomial (Fin n) ℝ}
    {p : Fin m → MvPolynomial (Fin n) ℝ} {ε₁ : ℝ}
    (h : IsCLFSOSCertificate sys V l s₁ p ε₁) {xStar : EuclideanSpace ℝ (Fin n)}
    (hV_pos : IsPosDefWrt (polyEval V) xStar) :
    ∀ z, z ≠ xStar →
      fderiv ℝ (polyEval V) z (sys.closedLoop (rationalController s₁ p) z) < 0 := by
  obtain ⟨xStar', hV_pos', hdiss'⟩ := h.clf_dissipation
  have hxStar_eq : xStar' = xStar := by
    by_contra hne
    have h1 := hV_pos.2 xStar' hne
    rw [hV_pos'.1] at h1
    exact lt_irrefl 0 h1
  rw [← hxStar_eq]
  exact hdiss'

/-- Every CLF SOS certificate with positive-definite `V` around `xStar` automatically renders
`xStar` an equilibrium of `sys.closedLoop (rationalController s₁ p)`. -/
theorem IsCLFSOSCertificate.isEquilibrium_of_isPosDefWrt {n m : ℕ}
    {sys : PolyControlSystem n m} {V l s₁ : MvPolynomial (Fin n) ℝ}
    {p : Fin m → MvPolynomial (Fin n) ℝ} {ε₁ : ℝ}
    (h : IsCLFSOSCertificate sys V l s₁ p ε₁) {xStar : EuclideanSpace ℝ (Fin n)}
    (hV_pos : IsPosDefWrt (polyEval V) xStar) :
    IsEquilibrium sys (rationalController s₁ p) xStar := by
  let v := sys.closedLoop (rationalController s₁ p)
  have hs₁_ne : ∀ x, polyEval s₁ x ≠ 0 := fun x ↦ (h.pos_polyEval_s₁ x).ne'
  have hv_c1 : ContDiff ℝ 1 v := contDiff_closedLoop_rationalController sys s₁ p hs₁_ne
  have hv_lip : LocallyLipschitzOn univ v :=
    (hv_c1.contDiffOn).locallyLipschitzOn convex_univ
  obtain ⟨δ, hδ, x, hx⟩ := ODE.exists_localForwardODESol isOpen_univ hv_lip (mem_univ xStar)
  have hdiss := clf_dissipation_of_isPosDefWrt h hV_pos
  have hV_diff : Differentiable ℝ (polyEval V) := (contDiff_polyEval V).differentiable one_ne_zero
  have hfderiv0 : fderiv ℝ (polyEval V) xStar = 0 := by
    have hmin : IsLocalMin (polyEval V) xStar :=
      Filter.Eventually.of_forall fun z ↦ by
        rw [hV_pos.1]
        exact hV_pos.nonneg z
    exact hmin.fderiv_eq_zero
  have hdiss_le : ∀ z, fderiv ℝ (polyEval V) z (v z) ≤ 0 := fun z ↦ by
    rcases eq_or_ne z xStar with rfl | hne
    · simp [hfderiv0]
    · exact (hdiss z hne).le
  have hanti : AntitoneOn (polyEval V ∘ x) (Icc 0 δ) :=
    antitoneOn_comp_of_fderiv_nonpos hx.2.2.2 (fun _ _ ↦ mem_univ _)
      (fun z _ ↦ hV_diff z) (fun z _ ↦ hdiss_le z)
  have hx_const : ∀ t ∈ Icc 0 δ, x t = xStar := fun t ht ↦ by
    have hle : polyEval V (x t) ≤ polyEval V (x 0) :=
      hanti ⟨le_rfl, hδ.le⟩ ht ht.1
    rw [hx.apply_zero, hV_pos.1] at hle
    by_contra hne
    linarith [hV_pos.2 (x t) hne]
  have hderiv_sol : HasDerivWithinAt x (v xStar) (Icc 0 δ) 0 := by
    simpa [hx.apply_zero] using hx.hasDerivWithinAt ⟨le_rfl, hδ.le⟩
  have hderiv_const : HasDerivWithinAt x 0 (Icc 0 δ) 0 := by
    have hc : HasDerivWithinAt (fun _ : ℝ ↦ xStar) 0 (Icc 0 δ) 0 :=
      hasDerivWithinAt_const (0 : ℝ) (Icc 0 δ) xStar
    exact hc.congr (fun t ht ↦ hx_const t ht) hx.apply_zero
  have huniq : UniqueDiffWithinAt ℝ (Icc 0 δ) 0 :=
    (uniqueDiffOn_Icc hδ) 0 ⟨le_rfl, hδ.le⟩
  rw [isEquilibrium_iff]
  exact (hderiv_sol.derivWithin huniq).symm.trans (hderiv_const.derivWithin huniq)

/-- **Unconditional local asymptotic stability from a CLF SOS certificate**: given a CLF SOS
certificate `IsCLFSOSCertificate sys V l s₁ p ε₁` with `V` positive definite w.r.t. `xStar`, the
closed-loop system under `rationalController s₁ p` is locally asymptotically stable at `xStar`. -/
theorem IsCLFSOSCertificate.isLocallyAsymptoticallyStable {n m : ℕ}
    {sys : PolyControlSystem n m} {V l s₁ : MvPolynomial (Fin n) ℝ}
    {p : Fin m → MvPolynomial (Fin n) ℝ} {ε₁ : ℝ}
    (h : IsCLFSOSCertificate sys V l s₁ p ε₁) {xStar : EuclideanSpace ℝ (Fin n)}
    (hV_pos : IsPosDefWrt (polyEval V) xStar) :
    ODE.IsLocallyAsymptoticallyStable (sys.closedLoop (rationalController s₁ p)) xStar :=
  isLocallyAsymptoticallyStable_of_clf_dissipation
    (continuous_closedLoop_rationalController sys s₁ p fun x ↦ (h.pos_polyEval_s₁ x).ne')
    (h.isEquilibrium_of_isPosDefWrt hV_pos) (contDiff_polyEval V) hV_pos
    (clf_dissipation_of_isPosDefWrt h hV_pos)

/-- **Global asymptotic stability from a CLF SOS certificate (repaired Lemma 1)**: given a CLF
SOS certificate `IsCLFSOSCertificate sys V l s₁ p ε₁` whose polynomial `V` is positive definite
w.r.t. `xStar` and has compact sublevel sets, the closed-loop system is globally asymptotically
stable on `Set.univ`. -/
theorem IsCLFSOSCertificate.isGloballyAsymptoticallyStableIn_of_compact_sublevel {n m : ℕ}
    {sys : PolyControlSystem n m} {V l s₁ : MvPolynomial (Fin n) ℝ}
    {p : Fin m → MvPolynomial (Fin n) ℝ} {ε₁ : ℝ}
    (h : IsCLFSOSCertificate sys V l s₁ p ε₁) {xStar : EuclideanSpace ℝ (Fin n)}
    (hV_pos : IsPosDefWrt (polyEval V) xStar)
    (hV_sub_comp : ∀ c : ℝ, IsCompact {z : EuclideanSpace ℝ (Fin n) | polyEval V z ≤ c}) :
    ODE.IsGloballyAsymptoticallyStableIn (sys.closedLoop (rationalController s₁ p)) univ xStar :=
  isGloballyAsymptoticallyStableIn_univ_of_compact_sublevel
    (continuous_closedLoop_rationalController sys s₁ p fun x ↦ (h.pos_polyEval_s₁ x).ne')
    (h.isEquilibrium_of_isPosDefWrt hV_pos) (contDiff_polyEval V) hV_pos hV_sub_comp
    (clf_dissipation_of_isPosDefWrt h hV_pos)

end CLF

/-! ### Counterexample to global asymptotic stability without compact sublevel sets -/

section Counterexample

private noncomputable def ceSys : PolyControlSystem 2 2 where
  f := 0
  G := Matrix.of fun i j ↦ if i = j then 1 else 0

private noncomputable def ceV : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 2 + X 1 ^ 2 * (X 0 - 1) ^ 2

private noncomputable def ceP : MvPolynomial (Fin 2) ℝ :=
  X 0 + X 1 ^ 2 * (X 0 - 1)

private noncomputable def ceQ : MvPolynomial (Fin 2) ℝ :=
  X 1 * (X 0 - 1) ^ 2

private noncomputable def cel : MvPolynomial (Fin 2) ℝ :=
  ceP ^ 2 + ceQ ^ 2

private noncomputable def ces₁ : MvPolynomial (Fin 2) ℝ :=
  1 + X 0 ^ 10 + X 1 ^ 10

private noncomputable def ceβ : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C 20 * X 1 ^ 3

private noncomputable def cep : Fin 2 → MvPolynomial (Fin 2) ℝ
  | ⟨0, _⟩ => -cel * (2 * ceP) - ceβ * (2 * ceQ)
  | ⟨1, _⟩ => -cel * (2 * ceQ) + ceβ * (2 * ceP)

private lemma polyEval_ceV (z : EuclideanSpace ℝ (Fin 2)) :
    polyEval ceV z = z 0 ^ 2 + z 1 ^ 2 * (z 0 - 1) ^ 2 := by
  simp [ceV, polyEval_apply]

private lemma polyEval_ceP (z : EuclideanSpace ℝ (Fin 2)) :
    polyEval ceP z = z 0 + z 1 ^ 2 * (z 0 - 1) := by
  simp [ceP, polyEval_apply]

private lemma polyEval_ceQ (z : EuclideanSpace ℝ (Fin 2)) :
    polyEval ceQ z = z 1 * (z 0 - 1) ^ 2 := by
  simp [ceQ, polyEval_apply]

private lemma polyEval_cel (z : EuclideanSpace ℝ (Fin 2)) :
    polyEval cel z = polyEval ceP z ^ 2 + polyEval ceQ z ^ 2 := by
  simp [cel, polyEval_apply]

private lemma polyEval_ces₁ (z : EuclideanSpace ℝ (Fin 2)) :
    polyEval ces₁ z = 1 + z 0 ^ 10 + z 1 ^ 10 := by
  simp [ces₁, polyEval_apply]

private lemma polyEval_ceβ (z : EuclideanSpace ℝ (Fin 2)) :
    polyEval ceβ z = 20 * z 1 ^ 3 := by
  simp [ceβ, polyEval_apply]

private lemma polyEval_ces₁_pos (z : EuclideanSpace ℝ (Fin 2)) : 0 < polyEval ces₁ z := by
  rw [polyEval_ces₁]
  have h0 : 0 ≤ z 0 ^ 10 := (show z 0 ^ 10 = (z 0 ^ 5) ^ 2 by ring) ▸ sq_nonneg _
  have h1 : 0 ≤ z 1 ^ 10 := (show z 1 ^ 10 = (z 1 ^ 5) ^ 2 by ring) ▸ sq_nonneg _
  linarith

private lemma ceClosedLoop_apply (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ceSys.closedLoop (rationalController ces₁ cep) z i =
      polyEval (cep i) z / polyEval ces₁ z := by
  fin_cases i <;>
    simp [ceSys, PolyControlSystem.closedLoop_apply, rationalController_apply, polyEval_apply]

private lemma ceV_isPosDefWrt : IsPosDefWrt (polyEval ceV) 0 := by
  refine ⟨by rw [polyEval_ceV]; simp, fun z hz ↦ ?_⟩
  rw [polyEval_ceV]
  by_cases hz0 : z 0 = 0
  · have hz1 : z 1 ≠ 0 := fun h1 ↦ hz (by ext i; fin_cases i <;> simp [hz0, h1])
    have hpos : 0 < z 1 ^ 2 := pow_two_pos_of_ne_zero hz1
    nlinarith [sq_nonneg (z 0)]
  · have hpos : 0 < z 0 ^ 2 := pow_two_pos_of_ne_zero hz0
    have hnn : 0 ≤ z 1 ^ 2 * (z 0 - 1) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith

private lemma cel_zero_and_ne :
    polyEval cel 0 = 0 ∧ ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 → polyEval cel z ≠ 0 := by
  refine ⟨by rw [polyEval_cel, polyEval_ceP, polyEval_ceQ]; simp, fun z hz h0 ↦ ?_⟩
  rw [polyEval_cel] at h0
  have hP0 : polyEval ceP z = 0 := by
    nlinarith [sq_nonneg (polyEval ceP z), sq_nonneg (polyEval ceQ z)]
  have hQ0 : polyEval ceQ z = 0 := by
    nlinarith [sq_nonneg (polyEval ceP z), sq_nonneg (polyEval ceQ z)]
  rw [polyEval_ceQ, mul_eq_zero, sq_eq_zero_iff] at hQ0
  rw [polyEval_ceP] at hP0
  rcases hQ0 with hz1 | hz01
  · have hz0 : z 0 = 0 := by rw [hz1] at hP0; linarith
    exact hz (by ext i; fin_cases i <;> simp [hz0, hz1])
  · have : z 0 = 1 := sub_eq_zero.mp hz01
    rw [this] at hP0
    linarith

private lemma ce_cert : IsCLFSOSCertificate ceSys ceV cel ces₁ cep 1 := by
  refine ⟨⟨0, ceV_isPosDefWrt, cel_zero_and_ne.1, cel_zero_and_ne.2⟩, one_pos, ?_, ?_⟩
  · have hrew : ces₁ - MvPolynomial.C 1 = (X 0 ^ 5) ^ 2 + (X 1 ^ 5) ^ 2 := by
      rw [map_one]
      dsimp [ces₁]
      ring
    rw [hrew]
    exact (IsSquare.sq _).isSumSq.add (IsSquare.sq _).isSumSq
  · have hp0 : MvPolynomial.pderiv 0 ceV = 2 * ceP := by
      dsimp [ceV, ceP]
      rw [map_add, MvPolynomial.pderiv_mul]
      simp only [MvPolynomial.pderiv_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        mul_one, mul_zero, zero_mul, zero_add, map_sub, MvPolynomial.pderiv_one, sub_zero]
      ring
    have hp1 : MvPolynomial.pderiv 1 ceV = 2 * ceQ := by
      dsimp [ceV, ceQ]
      rw [map_add, MvPolynomial.pderiv_mul]
      simp only [MvPolynomial.pderiv_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        mul_one, mul_zero, add_zero, map_sub, MvPolynomial.pderiv_one, sub_zero]
      ring
    have hrew : -∑ i, MvPolynomial.pderiv i ceV *
        (ces₁ * ceSys.f i + ∑ j, ceSys.G i j * cep j) - cel ^ 2 =
        MvPolynomial.C 3 * cel ^ 2 := by
      rw [Fin.sum_univ_two, hp0, hp1]
      dsimp [ceSys]
      simp only [mul_zero, zero_add, Fin.sum_univ_two, ite_true, Fin.reduceEq, ite_false]
      dsimp [cep, cel]
      rw [map_ofNat C 3]
      ring
    rw [hrew]
    have hC3 : IsSumSq (MvPolynomial.C (3 : ℝ) : MvPolynomial (Fin 2) ℝ) :=
      (show (MvPolynomial.C (3 : ℝ) : MvPolynomial (Fin 2) ℝ) =
        MvPolynomial.C (Real.sqrt 3) ^ 2 by
        rw [← map_pow, Real.sq_sqrt (by norm_num)]) ▸ (IsSquare.sq _).isSumSq
    exact hC3.mul (IsSquare.sq cel).isSumSq

private lemma norm_ceClosedLoop_le (z : EuclideanSpace ℝ (Fin 2)) :
    ‖ceSys.closedLoop (rationalController ces₁ cep) z‖ ≤ 500 := by
  let u : ℝ := max 1 (max |z 0| |z 1|)
  have hu1 : 1 ≤ u := le_max_left _ _
  have hu0 : 0 ≤ u := zero_le_one.trans hu1
  have hz0 : |z 0| ≤ u := (le_max_left _ _).trans (le_max_right _ _)
  have hz1 : |z 1| ≤ u := (le_max_right _ _).trans (le_max_right _ _)
  have hz01 : |z 0 - 1| ≤ 2 * u := by
    have h1 : |z 0 - 1| ≤ |z 0| + |(-1 : ℝ)| := abs_add_le (z 0) (-1)
    norm_num at h1
    linarith
  have hu_le_pow : ∀ {a b : ℕ}, a ≤ b → u ^ a ≤ u ^ b := fun hab ↦ pow_le_pow_right₀ hu1 hab
  have hu13 : u ≤ u ^ 3 := by simpa using hu_le_pow (by decide : 1 ≤ 3)
  have hu69 : u ^ 6 ≤ u ^ 9 := hu_le_pow (by decide : 6 ≤ 9)
  have hu910 : u ^ 9 ≤ u ^ 10 := hu_le_pow (by decide : 9 ≤ 10)
  have hu9_nn : 0 ≤ u ^ 9 := pow_nonneg hu0 9
  have hP_bd : |polyEval ceP z| ≤ 3 * u ^ 3 := by
    rw [polyEval_ceP]
    calc |z 0 + z 1 ^ 2 * (z 0 - 1)|
        ≤ |z 0| + |z 1 ^ 2 * (z 0 - 1)| := abs_add_le _ _
      _ = |z 0| + |z 1| ^ 2 * |z 0 - 1| := by rw [abs_mul, abs_pow]
      _ ≤ u + u ^ 2 * (2 * u) := by gcongr
      _ ≤ u ^ 3 + 2 * u ^ 3 := by linarith
      _ = 3 * u ^ 3 := by ring
  have hQ_bd : |polyEval ceQ z| ≤ 4 * u ^ 3 := by
    rw [polyEval_ceQ, abs_mul, abs_pow]
    calc |z 1| * |z 0 - 1| ^ 2 ≤ u * (2 * u) ^ 2 := by gcongr
      _ = 4 * u ^ 3 := by ring
  have hl_bd : |polyEval cel z| ≤ 25 * u ^ 6 := by
    rw [polyEval_cel, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    calc polyEval ceP z ^ 2 + polyEval ceQ z ^ 2
        = |polyEval ceP z| ^ 2 + |polyEval ceQ z| ^ 2 := by rw [sq_abs, sq_abs]
      _ ≤ (3 * u ^ 3) ^ 2 + (4 * u ^ 3) ^ 2 := by gcongr
      _ = 25 * u ^ 6 := by ring
  have hβ_bd : |polyEval ceβ z| ≤ 20 * u ^ 3 := by
    rw [polyEval_ceβ, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 20)]
    gcongr
  have hp0_bd : |polyEval (cep 0) z| ≤ 320 * u ^ 10 := by
    have hev : polyEval (cep 0) z =
        -polyEval cel z * (2 * polyEval ceP z) - polyEval ceβ z * (2 * polyEval ceQ z) := by
      simp [cep, polyEval_apply]
    rw [hev]
    calc |-polyEval cel z * (2 * polyEval ceP z) - polyEval ceβ z * (2 * polyEval ceQ z)|
        ≤ |-polyEval cel z * (2 * polyEval ceP z)| + |polyEval ceβ z * (2 * polyEval ceQ z)| :=
          abs_sub _ _
      _ = |polyEval cel z| * (2 * |polyEval ceP z|) +
        |polyEval ceβ z| * (2 * |polyEval ceQ z|) := by
          simp [abs_mul, abs_neg]
      _ ≤ (25 * u ^ 6) * (2 * (3 * u ^ 3)) + (20 * u ^ 3) * (2 * (4 * u ^ 3)) := by gcongr
      _ = 150 * u ^ 9 + 160 * u ^ 6 := by ring
      _ ≤ 150 * u ^ 9 + 160 * u ^ 9 := by linarith
      _ = 310 * u ^ 9 := by ring
      _ ≤ 320 * u ^ 10 := by linarith
  have hp1_bd : |polyEval (cep 1) z| ≤ 320 * u ^ 10 := by
    have hev : polyEval (cep 1) z =
        -polyEval cel z * (2 * polyEval ceQ z) + polyEval ceβ z * (2 * polyEval ceP z) := by
      simp [cep, polyEval_apply]
    rw [hev]
    calc |-polyEval cel z * (2 * polyEval ceQ z) + polyEval ceβ z * (2 * polyEval ceP z)|
        ≤ |-polyEval cel z * (2 * polyEval ceQ z)| + |polyEval ceβ z * (2 * polyEval ceP z)| :=
          abs_add_le _ _
      _ = |polyEval cel z| * (2 * |polyEval ceQ z|) +
        |polyEval ceβ z| * (2 * |polyEval ceP z|) := by
          simp [abs_mul, abs_neg]
      _ ≤ (25 * u ^ 6) * (2 * (4 * u ^ 3)) + (20 * u ^ 3) * (2 * (3 * u ^ 3)) := by gcongr
      _ = 200 * u ^ 9 + 120 * u ^ 6 := by ring
      _ ≤ 200 * u ^ 9 + 120 * u ^ 9 := by linarith
      _ = 320 * u ^ 9 := by ring
      _ ≤ 320 * u ^ 10 := by linarith
  have hu10_le : u ^ 10 ≤ polyEval ces₁ z := by
    rw [polyEval_ces₁]
    have hz0_nn : 0 ≤ z 0 ^ 10 := (show z 0 ^ 10 = (z 0 ^ 5) ^ 2 by ring) ▸ sq_nonneg _
    have hz1_nn : 0 ≤ z 1 ^ 10 := (show z 1 ^ 10 = (z 1 ^ 5) ^ 2 by ring) ▸ sq_nonneg _
    have hz0_abs10 : |z 0| ^ 10 = z 0 ^ 10 := by
      calc |z 0| ^ 10 = (|z 0| ^ 2) ^ 5 := by ring
        _ = (z 0 ^ 2) ^ 5 := by rw [sq_abs]
        _ = z 0 ^ 10 := by ring
    have hz1_abs10 : |z 1| ^ 10 = z 1 ^ 10 := by
      calc |z 1| ^ 10 = (|z 1| ^ 2) ^ 5 := by ring
        _ = (z 1 ^ 2) ^ 5 := by rw [sq_abs]
        _ = z 1 ^ 10 := by ring
    rcases le_total 1 (max |z 0| |z 1|) with h1m | hm1
    · have hu_eq : u = max |z 0| |z 1| := max_eq_right h1m
      rcases le_total |z 0| |z 1| with h01 | h10
      · rw [hu_eq, max_eq_right h01, hz1_abs10]
        linarith
      · rw [hu_eq, max_eq_left h10, hz0_abs10]
        linarith
    · have hu_eq : u = 1 := max_eq_left hm1
      rw [hu_eq]
      linarith
  have hs₁_pos : 0 < polyEval ces₁ z := polyEval_ces₁_pos z
  have hcoord_bd : ∀ i : Fin 2, |ceSys.closedLoop (rationalController ces₁ cep) z i| ≤ 320 :=
    fun i ↦ by
    rw [ceClosedLoop_apply, abs_div, abs_of_pos hs₁_pos]
    refine (div_le_iff₀ hs₁_pos).mpr ?_
    have hi : |polyEval (cep i) z| ≤ 320 * u ^ 10 := by
      fin_cases i
      · exact hp0_bd
      · exact hp1_bd
    exact hi.trans (by gcongr)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  have hsq0 : ceSys.closedLoop (rationalController ces₁ cep) z 0 ^ 2 ≤ 320 ^ 2 := by
    rw [← sq_abs]
    nlinarith [hcoord_bd 0, abs_nonneg (ceSys.closedLoop (rationalController ces₁ cep) z 0)]
  have hsq1 : ceSys.closedLoop (rationalController ces₁ cep) z 1 ^ 2 ≤ 320 ^ 2 := by
    rw [← sq_abs]
    nlinarith [hcoord_bd 1, abs_nonneg (ceSys.closedLoop (rationalController ces₁ cep) z 1)]
  have h500 : Real.sqrt (500 ^ 2) = 500 := Real.sqrt_sq (by norm_num)
  exact (Real.sqrt_le_sqrt (by linarith)).trans_eq h500

private lemma exists_global_ce_sol (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      ODE.IsGlobalForwardODESol (ceSys.closedLoop (rationalController ces₁ cep)) univ x₀ x := by
  let v := ceSys.closedLoop (rationalController ces₁ cep)
  have hv_c1 : ContDiff ℝ 1 v :=
    contDiff_closedLoop_rationalController ceSys ces₁ cep fun z ↦ (polyEval_ces₁_pos z).ne'
  have hv_lip : LocallyLipschitzOn univ v :=
    (hv_c1.contDiffOn).locallyLipschitzOn convex_univ
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hv_lip (mem_univ x₀) with
    ⟨x, hx, _⟩ | ⟨T_max, hT_pos, x, _, hx_sol, _, hexit⟩
  · exact ⟨x, hx⟩
  · exfalso
    have hblow := ODE.tendsto_norm_atTop_of_compact_exit fun K hK ↦ hexit K hK (subset_univ K)
    have hev : ∀ᶠ t in 𝓝[<] T_max, ‖x₀‖ + 500 * T_max + 1 ≤ ‖x t‖ :=
      hblow (Ici_mem_atTop (‖x₀‖ + 500 * T_max + 1))
    obtain ⟨t, ht_big, ht_mem⟩ := (hev.and (Ioo_mem_nhdsLT hT_pos)).exists
    have hlip_bound : ‖x t - x 0‖ ≤ 500 * (t - 0) :=
      norm_image_sub_le_of_norm_deriv_right_le_segment
        (hx_sol.continuousOn.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht_mem.2⟩)
        (fun s hs ↦ hx_sol.hasDerivWithinAt_Ici ⟨hs.1, hs.2.trans ht_mem.2⟩)
        (fun s _ ↦ norm_ceClosedLoop_le (x s))
        t ⟨ht_mem.1.le, le_rfl⟩
    have hnorm_le : ‖x t‖ ≤ ‖x₀‖ + 500 * T_max := by
      have h1 : ‖x t‖ - ‖x 0‖ ≤ ‖x t - x 0‖ := norm_sub_norm_le _ _
      rw [hx_sol.apply_zero] at h1 hlip_bound
      nlinarith [ht_mem.2]
    linarith

private lemma ce_p0_two_neg (y : ℝ) :
    polyEval (cep 0) (WithLp.toLp 2 ![2, y]) < 0 := by
  have hev : polyEval (cep 0) (WithLp.toLp 2 ![2, y]) =
      -2 * y ^ 6 - 54 * y ^ 4 - 28 * y ^ 2 - 16 := by
    simp [cep, cel, ceP, ceQ, ceβ, polyEval_apply]
    ring
  rw [hev]
  have hy6 : 0 ≤ y ^ 6 := (show y ^ 6 = (y ^ 3) ^ 2 by ring) ▸ sq_nonneg _
  have hy4 : 0 ≤ y ^ 4 := (show y ^ 4 = (y ^ 2) ^ 2 by ring) ▸ sq_nonneg _
  linarith [sq_nonneg y]

private lemma ce_p1_one_add_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < polyEval (cep 1) (WithLp.toLp 2 ![1 + t, 2]) := by
  have hev : polyEval (cep 1) (WithLp.toLp 2 ![1 + t, 2]) =
      -16 * t ^ 6 - 100 * t ^ 4 - 40 * t ^ 3 - 4 * t ^ 2 + 1600 * t + 320 := by
    simp [cep, cel, ceP, ceQ, ceβ, polyEval_apply]
    ring
  rw [hev]
  have ht6 : t ^ 6 ≤ 1 := pow_le_one₀ ht0 ht1
  have ht4 : t ^ 4 ≤ 1 := pow_le_one₀ ht0 ht1
  have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht0 ht1
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht1
  linarith

private lemma ce_curved_normal_pos {z : EuclideanSpace ℝ (Fin 2)}
    (hy2 : 2 ≤ z 1) (hcurve : (z 0 - 1) * z 1 ^ 2 = 1) :
    0 < z 1 ^ 2 * polyEval (cep 0) z + 2 * (z 0 - 1) * z 1 * polyEval (cep 1) z := by
  let y : ℝ := z 1
  have hy_pos : 0 < y := by linarith
  have hy_ne : y ≠ 0 := hy_pos.ne'
  have hz0 : z 0 = 1 + (y ^ 2)⁻¹ := by
    calc z 0 = (z 0 - 1) + 1 := by ring
      _ = (y ^ 2)⁻¹ + 1 := by rw [eq_inv_of_mul_eq_one_left hcurve]
      _ = 1 + (y ^ 2)⁻¹ := by ring
  have hpoly :
      y ^ 10 * (y ^ 2 * polyEval (cep 0) z + 2 * (z 0 - 1) * y * polyEval (cep 1) z) =
      104 * y ^ 12 + 56 * y ^ 10 - 12 * y ^ 8 - 22 * y ^ 6 - 18 * y ^ 4 - 4 * y ^ 2 - 4 := by
    have hz1 : z 1 = y := rfl
    simp only [cep, cel, ceP, ceQ, ceβ, polyEval_apply, map_sub, map_neg, map_mul, map_add,
      map_pow, map_one, eval_X, map_ofNat]
    rw [hz0, hz1]
    field_simp [hy_ne]
    ring
  have hy1 : 1 ≤ y := by linarith
  have hy_pow_le : ∀ {a b : ℕ}, a ≤ b → y ^ a ≤ y ^ b := fun hab ↦ pow_le_pow_right₀ hy1 hab
  have hy12_8 : y ^ 8 ≤ y ^ 12 := hy_pow_le (by decide : 8 ≤ 12)
  have hy12_6 : y ^ 6 ≤ y ^ 12 := hy_pow_le (by decide : 6 ≤ 12)
  have hy12_4 : y ^ 4 ≤ y ^ 12 := hy_pow_le (by decide : 4 ≤ 12)
  have hy12_2 : y ^ 2 ≤ y ^ 12 := hy_pow_le (by decide : 2 ≤ 12)
  have hy12_1 : 1 ≤ y ^ 12 := one_le_pow₀ hy1
  have hy10_pos : 0 < y ^ 10 := by positivity
  have hrhs_pos :
      0 < 104 * y ^ 12 + 56 * y ^ 10 - 12 * y ^ 8 - 22 * y ^ 6 - 18 * y ^ 4 - 4 * y ^ 2 - 4 := by
    linarith
  rw [← hpoly] at hrhs_pos
  exact pos_of_mul_pos_right hrhs_pos hy10_pos.le

private lemma eventually_nonneg_of_nonneg_of_deriv_pos {f : ℝ → ℝ} {t₀ f' : ℝ}
    (hd : HasDerivWithinAt f f' (Ici t₀) t₀) (hf0 : 0 ≤ f t₀) (hpos : f t₀ = 0 → 0 < f') :
    ∀ᶠ s in 𝓝[>] t₀, 0 ≤ f s := by
  rcases lt_or_eq_of_le hf0 with hlt | heq
  · exact ((hd.continuousWithinAt.mono Ioi_subset_Ici_self).eventually
      (Ioi_mem_nhds hlt)).mono fun _ (h : 0 < _) ↦ h.le
  · have hslope : Tendsto (slope f t₀) (𝓝[>] t₀) (𝓝 f') := by
      have hs := hasDerivWithinAt_iff_tendsto_slope.mp (hd.mono Ioi_subset_Ici_self)
      rwa [sdiff_singleton_eq_self (lt_irrefl t₀)] at hs
    have hslope_ev : ∀ᶠ s in 𝓝[>] t₀, 0 < slope f t₀ s :=
      hslope (Ioi_mem_nhds (hpos heq.symm))
    exact (hslope_ev.and self_mem_nhdsWithin).mono fun s ⟨hs_pos, hs_gt⟩ ↦ by
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hs_gt), zero_mul, sub_pos] at hs_pos
      linarith

private lemma ce_trap_invariant {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : ODE.IsGlobalForwardODESol (ceSys.closedLoop (rationalController ces₁ cep)) univ
      (WithLp.toLp 2 ![2, 2]) x) :
    ∀ t ≥ 0, x t 0 ≤ 2 ∧ 2 ≤ x t 1 ∧ 1 ≤ (x t 0 - 1) * x t 1 ^ 2 := by
  let R : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | z 0 ≤ 2 ∧ 2 ≤ z 1 ∧ 1 ≤ (z 0 - 1) * z 1 ^ 2}
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ max (z 0 - 2) (max (2 - z 1) (1 - (z 0 - 1) * z 1 ^ 2))
  have hg_iff : ∀ z, g z ≤ 0 ↔ z ∈ R := fun z ↦ by
    simp only [g, R, max_le_iff, sub_nonpos, Set.mem_ofPred_eq]
  have hg_cont : Continuous g := by
    have h0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
    have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
    exact (h0.sub continuous_const).max ((continuous_const.sub h1).max
      (continuous_const.sub ((h0.sub continuous_const).mul (h1.pow 2))))
  intro T hT
  by_contra hnot
  have hT_pos_g : 0 < g (x T) := by rwa [← not_le, hg_iff]
  have hx0_mem : x 0 ∈ R := by
    have h0 : x 0 0 = 2 := by rw [hx.apply_zero]; rfl
    have h1 : x 0 1 = 2 := by rw [hx.apply_zero]; rfl
    exact ⟨by linarith, by linarith, by rw [h0, h1]; norm_num⟩
  let A : Set ℝ := {s ∈ Icc 0 T | g (x s) ≤ 0}
  let tstar := sSup A
  have hgx_cont : ContinuousOn (g ∘ x) (Icc 0 T) :=
    hg_cont.comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self)
  have hA_bdd : BddAbove A := ⟨T, fun _ hs ↦ hs.1.2⟩
  have hA_ne : A.Nonempty := ⟨0, ⟨le_rfl, hT⟩, (hg_iff (x 0)).mpr hx0_mem⟩
  have hA_closed : IsClosed A :=
    hgx_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hmem : tstar ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have hlt_T : tstar < T := lt_of_le_of_ne hmem.1.2 fun heq ↦ by linarith [heq ▸ hmem.2]
  have hgt_T : ∀ s ∈ Ioc tstar T, 0 < g (x s) := fun s hs ↦ by_contra fun hnot' ↦
    not_le_of_gt hs.1 (le_csSup hA_bdd ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hnot'⟩)
  have hx_tstar : x tstar ∈ R := (hg_iff (x tstar)).mp hmem.2
  have hdx0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.comp_hasDerivWithinAt tstar
    (hx.hasDerivWithinAt_Ici hmem.1.1)
  have hdx1 := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.comp_hasDerivWithinAt tstar
    (hx.hasDerivWithinAt_Ici hmem.1.1)
  have hev0 : ∀ᶠ s in 𝓝[>] tstar, x s 0 ≤ 2 := by
    have hd := (hasDerivWithinAt_const tstar (Ici tstar) (2 : ℝ)).sub hdx0
    have hev := eventually_nonneg_of_nonneg_of_deriv_pos hd
        (sub_nonneg.mpr hx_tstar.1) fun heq ↦ by
      have hx0_eq : x tstar 0 = 2 := by
        change 2 - x tstar 0 = 0 at heq
        linarith
      have hx_vec : x tstar = WithLp.toLp 2 ![2, x tstar 1] := by
        ext i; fin_cases i <;> simp [hx0_eq]
      change 0 < 0 - ceSys.closedLoop (rationalController ces₁ cep) (x tstar) 0
      rw [sub_pos, ceClosedLoop_apply, hx_vec]
      exact div_neg_of_neg_of_pos (ce_p0_two_neg (x tstar 1)) (polyEval_ces₁_pos _)
    exact hev.mono fun s hs ↦ by
      change 0 ≤ 2 - x s 0 at hs
      linarith
  have hev1 : ∀ᶠ s in 𝓝[>] tstar, 2 ≤ x s 1 := by
    have hd := hdx1.sub_const (2 : ℝ)
    have hev := eventually_nonneg_of_nonneg_of_deriv_pos hd
        (sub_nonneg.mpr hx_tstar.2.1) fun heq ↦ by
      have hx1_eq : x tstar 1 = 2 := by
        change x tstar 1 - 2 = 0 at heq
        linarith
      have hcurve : 1 ≤ (x tstar 0 - 1) * 4 := by
        have h22 := hx_tstar.2.2
        rw [hx1_eq] at h22
        linarith
      let t0 : ℝ := x tstar 0 - 1
      have ht0_ge : 0 ≤ t0 := by dsimp [t0]; linarith
      have ht0_le : t0 ≤ 1 := by dsimp [t0]; linarith [hx_tstar.1]
      have hx_vec : x tstar = WithLp.toLp 2 ![1 + t0, 2] := by
        ext i; fin_cases i <;> simp [t0, hx1_eq]
      change 0 < ceSys.closedLoop (rationalController ces₁ cep) (x tstar) 1
      rw [ceClosedLoop_apply, hx_vec]
      exact div_pos (ce_p1_one_add_pos ht0_ge ht0_le) (polyEval_ces₁_pos _)
    exact hev.mono fun s hs ↦ by
      change 0 ≤ x s 1 - 2 at hs
      linarith
  have hev2 : ∀ᶠ s in 𝓝[>] tstar, 1 ≤ (x s 0 - 1) * x s 1 ^ 2 := by
    have hcurve_d := ((hdx0.sub_const (1 : ℝ)).mul (hdx1.pow 2)).sub_const (1 : ℝ)
    have hev := eventually_nonneg_of_nonneg_of_deriv_pos hcurve_d
        (sub_nonneg.mpr hx_tstar.2.2) fun heq ↦ by
      have hceq : (x tstar 0 - 1) * x tstar 1 ^ 2 = 1 := by
        change (x tstar 0 - 1) * x tstar 1 ^ 2 - 1 = 0 at heq
        linarith
      have hnorm_pos := ce_curved_normal_pos hx_tstar.2.1 hceq
      have hs₁_pos := polyEval_ces₁_pos (x tstar)
      have hrew :
          ceSys.closedLoop (rationalController ces₁ cep) (x tstar) 0 * x tstar 1 ^ 2 +
            (x tstar 0 - 1) * (↑2 * x tstar 1 ^ (2 - 1) *
              ceSys.closedLoop (rationalController ces₁ cep) (x tstar) 1) =
          (x tstar 1 ^ 2 * polyEval (cep 0) (x tstar) +
            2 * (x tstar 0 - 1) * x tstar 1 * polyEval (cep 1) (x tstar)) /
            polyEval ces₁ (x tstar) := by
        rw [ceClosedLoop_apply, ceClosedLoop_apply]
        norm_num
        ring
      change 0 < ceSys.closedLoop (rationalController ces₁ cep) (x tstar) 0 * x tstar 1 ^ 2 +
        (x tstar 0 - 1) * (↑2 * x tstar 1 ^ (2 - 1) *
          ceSys.closedLoop (rationalController ces₁ cep) (x tstar) 1)
      rw [hrew]
      exact div_pos hnorm_pos hs₁_pos
    exact hev.mono fun s hs ↦ by
      change 0 ≤ (x s 0 - 1) * x s 1 ^ 2 - 1 at hs
      linarith
  have hev_mem : ∀ᶠ s in 𝓝[>] tstar, s ∈ Ioc tstar T := Ioc_mem_nhdsGT hlt_T
  obtain ⟨s, ⟨hs0, hs1, hs2⟩, hs_mem⟩ :=
    ((hev0.and (hev1.and hev2)).and hev_mem).exists
  have hs_le : g (x s) ≤ 0 := (hg_iff (x s)).mpr ⟨hs0, hs1, hs2⟩
  linarith [hgt_T s hs_mem]

/-- **Refutation of Lemma 1 without compact sublevel sets**:
there exist a 2-state, 2-input polynomial control system `sys`, a polynomial CLF `V` positive
definite w.r.t. `0` (`IsPosDefWrt (polyEval V) 0`), and a CLF SOS certificate
`IsCLFSOSCertificate sys V l s₁ p ε₁` whose closed-loop system under `rationalController s₁ p`
fails to be globally asymptotically stable on `Set.univ`. -/
theorem not_isGloballyAsymptoticallyStableIn_of_isCLFSOSCertificate :
    ∃ (sys : PolyControlSystem 2 2) (V l s₁ : MvPolynomial (Fin 2) ℝ)
      (p : Fin 2 → MvPolynomial (Fin 2) ℝ) (ε₁ : ℝ),
      IsCLFSOSCertificate sys V l s₁ p ε₁ ∧
      IsPosDefWrt (polyEval V) 0 ∧
      ¬ ODE.IsGloballyAsymptoticallyStableIn
        (sys.closedLoop (rationalController s₁ p)) univ 0 := by
  refine ⟨ceSys, ceV, cel, ces₁, cep, 1, ce_cert, ceV_isPosDefWrt, fun hgas ↦ ?_⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  obtain ⟨x, hx⟩ := exists_global_ce_sol x₀
  have htrap : ∀ t ≥ 0, 2 ≤ x t 1 := fun t ht ↦ (ce_trap_invariant hx t ht).2.1
  have hlim : Tendsto x atTop (𝓝 0) :=
    hgas.2.2 x (hx.apply_zero ▸ hx) (mem_univ _)
  have hlim1 : Tendsto (fun t ↦ x t 1) atTop (𝓝 0) := by
    have hproj : Continuous (EuclideanSpace.proj (𝕜 := ℝ) 1 : EuclideanSpace ℝ (Fin 2) → ℝ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
    simpa [Function.comp_def] using (hproj.tendsto 0).comp hlim
  have hle0 : (2 : ℝ) ≤ 0 :=
    ge_of_tendsto hlim1 ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ htrap t ht)
  linarith

end Counterexample

end Papers.arxiv_2305_01222



