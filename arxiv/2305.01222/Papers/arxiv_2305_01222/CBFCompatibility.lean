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

public import Papers.arxiv_2305_01222.CLFStability

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Control Barrier Functions, Multiple-CBF Safety, and Compatible CLF–CBF Unification

This module formalizes Section 3.2 and Section 4 of Schneeberger, Dörfler, and Mastellone, *"SOS
Construction of Compatible Control Lyapunov and Barrier Functions"* (`arXiv:2305.01222v1`):

1. **Control Barrier Functions (CBFs) and forward invariance (Section 3.2)**: `barrierSublevelSet`,
   `IsCBF` (Definition 2), empty-set characterization `isCBF_iff_emptySet`, Putinar SOS necessity
   under compact zero-level set `putinar_cbf_sos_of_isCompact_zeroSet` (Assumption 1), and forward
   invariance `isForwardInvariant_barrierSublevelSet_of_strict_boundary` and
   `IsCBFSOSCertificate.isForwardInvariant_barrierSublevelSet` (Lemma 2).
2. **Multiple CBFs and compatible CLF–CBF unification (Section 4)**: `multiBarrierSafeSet`,
   `allowableSet`, `HasCBFControlSharing`, `multiple_cbf_safety` (Lemma 3),
   `barrierSublevelSet_subset_of_sos`, `HasCLFCBFControlSharing` (Definition 4),
   `compatible_clf_cbf_stability_and_safety` (Proposition 1), and end-to-end soundness of
   `IsCompatibleSOSCertificate` and `UnifiedSOSProgram.Feasible` (including the repaired `IsSafe`
   corollaries `IsCompatibleSOSCertificate.isSafe_and_stability` and
   `UnifiedSOSProgram.Feasible.isSafe_and_stability`).
3. **Non-vacuity and counterexample witnesses**: intended-domain safety and global asymptotic
   stability witnesses `exists_compatible_safe_and_asympStable_witness` and
   `exists_multiCBF_controlSharing_witness` (2-barrier control sharing), plus the Eq. (25)
   safety counterexample `not_isSafe_of_isCompatibleSOSCertificate` and the bivariate polynomial
   counterexample `counterexamplePoly_isPosDefWrt_not_radiallyUnbounded` for Lemma 1.

## Main declarations

- `Papers.arxiv_2305_01222.barrierSublevelSet`, `Papers.arxiv_2305_01222.IsCBF`,
  `Papers.arxiv_2305_01222.putinar_cbf_sos_of_isCompact_zeroSet`,
  `Papers.arxiv_2305_01222.IsCBFSOSCertificate.isForwardInvariant_barrierSublevelSet`.
- `Papers.arxiv_2305_01222.multiBarrierSafeSet`, `Papers.arxiv_2305_01222.allowableSet`,
  `Papers.arxiv_2305_01222.HasCBFControlSharing`, `Papers.arxiv_2305_01222.multiple_cbf_safety`,
  `Papers.arxiv_2305_01222.HasCLFCBFControlSharing`,
  `Papers.arxiv_2305_01222.compatible_clf_cbf_stability_and_safety`,
  `Papers.arxiv_2305_01222.IsCompatibleSOSCertificate.safety_and_stability`,
  `Papers.arxiv_2305_01222.IsCompatibleSOSCertificate.isSafe_and_stability`,
  `Papers.arxiv_2305_01222.UnifiedSOSProgram.Feasible.safety_and_stability`,
  `Papers.arxiv_2305_01222.UnifiedSOSProgram.Feasible.isSafe_and_stability`.
- `Papers.arxiv_2305_01222.exists_compatible_safe_and_asympStable_witness`,
  `Papers.arxiv_2305_01222.exists_multiCBF_controlSharing_witness`,
  `Papers.arxiv_2305_01222.not_isSafe_of_isCompatibleSOSCertificate`,
  `Papers.arxiv_2305_01222.counterexamplePoly_isPosDefWrt_not_radiallyUnbounded`.

## Source correspondence

Corresponds to `ifacconf.tex`:
- Section 3.2 (`\label{def:cbf}`, Eqs. (15)–(19)): `barrierSublevelSet`, `IsCBF`,
  `isCBF_iff_emptySet`,
  `putinar_cbf_sos_of_isCompact_zeroSet`,
  `IsCBFSOSCertificate.isForwardInvariant_barrierSublevelSet`.
- Section 4.1 (`\label{ass:compact_allowable_set}`,
  Eqs. (20)–(25)): `multiBarrierSafeSet`, `allowableSet`, `HasCBFControlSharing`,
  `multiple_cbf_safety`, `barrierSublevelSet_subset_of_sos`,
  `not_isSafe_of_isCompatibleSOSCertificate`.
- Section 4.2 (`\label{def:control_sharing_clf_cbf}`,
  Eq. (26)): `HasCLFCBFControlSharing`, `compatible_clf_cbf_stability_and_safety`,
  `IsCompatibleSOSCertificate.safety_and_stability`,
  `IsCompatibleSOSCertificate.isSafe_and_stability`,
  `UnifiedSOSProgram.Feasible.isSafe_and_stability`.

## Formalization notes

See `Papers/arxiv_2305_01222/README.md` (`## Formalization Notes`):
- Bivariate polynomial counterexample `counterexamplePoly_isPosDefWrt_not_radiallyUnbounded` for
  Lemma 1.
- Section 4.1 Eq. (24) writes `{x | w_i(x) ≥ 0, -B_i(x) ≥ 0} = ∅` for `{B_i ≤ 0} ⊆ {w_i ≤ 0}`,
  which corresponds to strict interior inclusion `{B_i ≤ 0} ⊆ {w_i < 0}`.
- Section 4.1 Eq. (25) (`B_i - s₄_i w_i ∈ Σ[x]` with `s₄_i ∈ Σ[x]`) does not by itself enforce
  `{B_i ≤ 0} ⊆ {w_i ≤ 0}` when `s₄_i` vanishes on `{B_i = 0}` (witnessed by
  `not_isSafe_of_isCompatibleSOSCertificate`); adding `0 < polyEval (s₄ i) x` on `{B_i = 0}`
  repairs full `IsSafe` soundness in `IsCompatibleSOSCertificate.isSafe_and_stability` and
  `UnifiedSOSProgram.Feasible.isSafe_and_stability`.
-/

public section

namespace Papers.arxiv_2305_01222

open Filter Metric MvPolynomial Set Topology
open scoped Matrix

/-! ### Control Barrier Functions and forward invariance -/

section CBF

/-- Zero sublevel set `{x : EuclideanSpace ℝ (Fin n) | polyEval B x ≤ 0}` of a barrier
polynomial `B`. -/
@[expose] def barrierSublevelSet {n : ℕ} (B : MvPolynomial (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | polyEval B x ≤ 0}

/-- Explicit definitional formula for `barrierSublevelSet`. -/
theorem barrierSublevelSet_def {n : ℕ} (B : MvPolynomial (Fin n) ℝ) :
    barrierSublevelSet B = {x | polyEval B x ≤ 0} := rfl

/-- Membership characterization for `barrierSublevelSet`. -/
@[simp, grind =] theorem mem_barrierSublevelSet_iff {n : ℕ} {B : MvPolynomial (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ barrierSublevelSet B ↔ polyEval B x ≤ 0 := Iff.rfl

/-- `barrierSublevelSet B` is closed for every polynomial `B`. -/
theorem isClosed_barrierSublevelSet {n : ℕ} (B : MvPolynomial (Fin n) ℝ) :
    IsClosed (barrierSublevelSet B) :=
  isClosed_Iic.preimage (continuous_polyEval B)

/-- A differentiable function `B : EuclideanSpace ℝ (Fin n) → ℝ` with nonempty zero sublevel set
is a *Control Barrier Function (CBF)* for `sys` if `∇B(x)ᵀ f(x) < 0` whenever `∇B(x)ᵀ G(x) = 0`
and `B(x) = 0` (Definition 2). -/
@[expose] def IsCBF {n m : ℕ} (sys : PolyControlSystem n m)
    (B : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Differentiable ℝ B ∧
  {x : EuclideanSpace ℝ (Fin n) | B x ≤ 0}.Nonempty ∧
  ∀ x : EuclideanSpace ℝ (Fin n), B x = 0 →
    (∀ j : Fin m, fderiv ℝ B x (inputColumn sys x j) = 0) →
    fderiv ℝ B x (sys.evalDrift x) < 0

/-- Explicit definitional formula for `IsCBF`. -/
theorem isCBF_def {n m : ℕ} (sys : PolyControlSystem n m)
    (B : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsCBF sys B =
      (Differentiable ℝ B ∧
      {x : EuclideanSpace ℝ (Fin n) | B x ≤ 0}.Nonempty ∧
      ∀ x : EuclideanSpace ℝ (Fin n), B x = 0 →
        (∀ j : Fin m, fderiv ℝ B x (inputColumn sys x j) = 0) →
        fderiv ℝ B x (sys.evalDrift x) < 0) := rfl

/-- Characterization of `IsCBF`. -/
@[grind =] theorem isCBF_iff {n m : ℕ} (sys : PolyControlSystem n m)
    (B : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsCBF sys B ↔
      Differentiable ℝ B ∧
      {x : EuclideanSpace ℝ (Fin n) | B x ≤ 0}.Nonempty ∧
      ∀ x : EuclideanSpace ℝ (Fin n), B x = 0 →
        (∀ j : Fin m, fderiv ℝ B x (inputColumn sys x j) = 0) →
        fderiv ℝ B x (sys.evalDrift x) < 0 := Iff.rfl

/-- Empty-set reformulation of the CBF condition (Eq. (17)). -/
theorem isCBF_iff_emptySet {n m : ℕ} (sys : PolyControlSystem n m)
    (B : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsCBF sys B ↔
      Differentiable ℝ B ∧
      {x : EuclideanSpace ℝ (Fin n) | B x ≤ 0}.Nonempty ∧
      {x : EuclideanSpace ℝ (Fin n) |
        0 ≤ fderiv ℝ B x (sys.evalDrift x) ∧
        (∀ j : Fin m, fderiv ℝ B x (inputColumn sys x j) = 0) ∧
        B x = 0} = ∅ := by
  rw [isCBF_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Set.eq_empty_iff_forall_notMem]
  simp only [Set.mem_ofPred_eq, not_and]
  exact ⟨fun h x hdrift hG hB0 ↦ absurd (h x hB0 hG) (not_lt.mpr hdrift),
    fun h x hB0 hG ↦ lt_of_not_ge fun hdrift ↦ h x hdrift hG hB0⟩

/-- **Putinar SOS necessity for CBFs (Eq. (18))**: under Assumption 1 (compactness of the zero
level set `{x | polyEval B x = 0}`), the empty-set CBF condition (Eq. (17)) implies the existence
of a CBF SOS certificate `IsCBFSOSCertificate sys B s₁ p pTop ε₁`. -/
theorem putinar_cbf_sos_of_isCompact_zeroSet {n m : ℕ} (sys : PolyControlSystem n m)
    (B : MvPolynomial (Fin n) ℝ)
    (hCompact : IsCompact {x : EuclideanSpace ℝ (Fin n) | polyEval B x = 0})
    (hEmpty : {x : EuclideanSpace ℝ (Fin n) |
      0 ≤ fderiv ℝ (polyEval B) x (sys.evalDrift x) ∧
      (∀ j : Fin m, fderiv ℝ (polyEval B) x (inputColumn sys x j) = 0) ∧
      polyEval B x = 0} = ∅) :
    ∃ (s₁ : MvPolynomial (Fin n) ℝ) (p : Fin m → MvPolynomial (Fin n) ℝ)
      (pTop : MvPolynomial (Fin n) ℝ) (ε₁ : ℝ),
      IsCBFSOSCertificate sys B s₁ p pTop ε₁ := by
  let f₁ : MvPolynomial (Fin n) ℝ := ∑ i : Fin n, MvPolynomial.pderiv i B * sys.f i
  let f₂ : MvPolynomial (Fin n) ℝ := -(B ^ 2)
  let h : Fin (m + 1) → MvPolynomial (Fin n) ℝ :=
    Fin.lastCases B fun j ↦ ∑ i : Fin n, MvPolynomial.pderiv i B * sys.G i j
  have hf₂_set : {x : EuclideanSpace ℝ (Fin n) | 0 ≤ polyEval f₂ x} =
      {x : EuclideanSpace ℝ (Fin n) | polyEval B x = 0} := by
    ext x
    simp only [f₂, Set.mem_ofPred_eq, polyEval_apply, map_neg, map_pow, Left.nonneg_neg_iff]
    exact ⟨fun hle ↦ sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)), fun heq ↦ by simp [heq]⟩
  have hEmpty' : {x : EuclideanSpace ℝ (Fin n) |
      0 ≤ polyEval f₁ x ∧ 0 ≤ polyEval f₂ x ∧ ∀ k, polyEval (h k) x = 0} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem] at hEmpty ⊢
    intro x ⟨hx1, hx2, hxk⟩
    apply hEmpty x
    refine ⟨?_, fun j ↦ ?_, ?_⟩
    · rw [fderiv_polyEval_evalDrift]
      simpa [f₁, polyEval_apply] using hx1
    · rw [fderiv_polyEval_inputColumn]
      have hj := hxk (Fin.castSucc j)
      simpa [h, polyEval_apply] using hj
    · have hm := hxk (Fin.last m)
      simpa [h] using hm
  obtain ⟨s₂, q, hs₂, hsos⟩ := putinar_positivstellensatz f₁ f₂ h (hf₂_set ▸ hCompact) hEmpty'
  refine ⟨1, fun j ↦ q (Fin.castSucc j), q (Fin.last m) - s₂ * B, 1,
    zero_lt_one, by simp [IsSumSq.zero], ?_⟩
  have hrew :
      -∑ i : Fin n, MvPolynomial.pderiv i B *
          (1 * sys.f i + ∑ j : Fin m, sys.G i j * q (Fin.castSucc j)) -
        (q (Fin.last m) - s₂ * B) * B =
      -(f₁ + s₂ * f₂) - ∑ k : Fin (m + 1), q k * h k := by
    rw [Fin.sum_univ_castSucc]
    dsimp [f₁, f₂, h]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    have hswap :
        ∑ i : Fin n, MvPolynomial.pderiv i B * ∑ j : Fin m, sys.G i j * q (Fin.castSucc j) =
        ∑ j : Fin m, q (Fin.castSucc j) * ∑ i : Fin n, MvPolynomial.pderiv i B * sys.G i j := by
      calc ∑ i : Fin n, MvPolynomial.pderiv i B * ∑ j : Fin m, sys.G i j * q (Fin.castSucc j)
          = ∑ i : Fin n, ∑ j : Fin m,
              q (Fin.castSucc j) * (MvPolynomial.pderiv i B * sys.G i j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : Fin m, ∑ i : Fin n,
              q (Fin.castSucc j) * (MvPolynomial.pderiv i B * sys.G i j) := Finset.sum_comm
        _ = ∑ j : Fin m, q (Fin.castSucc j) * ∑ i : Fin n, MvPolynomial.pderiv i B * sys.G i j := by
            simp_rw [← Finset.mul_sum]
    simp_rw [one_mul, mul_add, Finset.sum_add_distrib]
    rw [hswap]
    ring
  rwa [hrew]

private lemma exit_zero_of_sublevel {E : Type*}
    {g : E → ℝ} {x : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hg_cont : ContinuousOn (g ∘ x) (Icc 0 T)) (h0 : g (x 0) ≤ 0) (hT_pos : 0 < g (x T)) :
    ∃ tstar ∈ Ico (0 : ℝ) T, g (x tstar) = 0 ∧ ∀ s ∈ Ioc tstar T, 0 < g (x s) := by
  let A : Set ℝ := {s ∈ Icc 0 T | g (x s) ≤ 0}
  let tstar := sSup A
  have hA_bdd : BddAbove A := ⟨T, fun _ hs ↦ hs.1.2⟩
  have hA_ne : A.Nonempty := ⟨0, ⟨le_rfl, hT⟩, h0⟩
  have hA_closed : IsClosed A :=
    hg_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hmem : tstar ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have hlt_T : tstar < T := lt_of_le_of_ne hmem.1.2 fun h ↦ by linarith [h ▸ hmem.2]
  have hgt : ∀ s ∈ Ioc tstar T, 0 < g (x s) := fun s hs ↦ by_contra fun hnot ↦
    not_le_of_gt hs.1 (le_csSup hA_bdd ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hnot⟩)
  have hge : 0 ≤ g (x tstar) := by
    have hne : (𝓝[Ioc tstar T] tstar).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hlt_T]; infer_instance
    exact ge_of_tendsto
      ((hg_cont tstar hmem.1).mono fun s (hs : s ∈ Ioc tstar T) ↦
        ⟨hmem.1.1.trans hs.1.le, hs.2⟩)
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hgt s hs).le)
  exact ⟨tstar, ⟨hmem.1.1, hlt_T⟩, le_antisymm hmem.2 hge, hgt⟩

/-- **Forward invariance under strict boundary dissipation (Lemma 2, boundary form)**: if
`∇B(x) · v(x) < 0` at every zero boundary point `B(x) = 0`, then `barrierSublevelSet B` is
globally forward invariant under `v`. -/
theorem isForwardInvariant_barrierSublevelSet_of_strict_boundary {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {B : MvPolynomial (Fin n) ℝ}
    (hbnd : ∀ x, polyEval B x = 0 → fderiv ℝ (polyEval B) x (v x) < 0) :
    ODE.IsForwardInvariant v (barrierSublevelSet B) := by
  intro x₀ hx₀ x hx T hT
  by_contra hnot
  rw [mem_barrierSublevelSet_iff, not_le] at hnot
  obtain ⟨tstar, htstar, htstar_zero, hpos⟩ :=
    exit_zero_of_sublevel (g := polyEval B) hT
      ((continuous_polyEval B).comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self))
      (hx.apply_zero ▸ hx₀) hnot
  have hderiv : HasDerivWithinAt (polyEval B ∘ x)
      (fderiv ℝ (polyEval B) (x tstar) (v (x tstar))) (Ici tstar) tstar :=
    (hasFDerivAt_polyEval B (x tstar)).fderiv ▸
      (hasFDerivAt_polyEval B (x tstar)).comp_hasDerivWithinAt tstar
        (hx.hasDerivWithinAt_Ici htstar.1)
  have hneg : fderiv ℝ (polyEval B) (x tstar) (v (x tstar)) < 0 := hbnd (x tstar) htstar_zero
  have hdiff_eq : Ioc tstar T \ {tstar} = Ioc tstar T :=
    Set.sdiff_singleton_eq_self fun h ↦ lt_irrefl _ h.1
  have hne : (𝓝[Ioc tstar T \ {tstar}] tstar).NeBot := by
    rw [hdiff_eq, nhdsWithin_Ioc_eq_nhdsGT htstar.2]
    infer_instance
  have hslope : ∀ᶠ s in 𝓝[Ioc tstar T \ {tstar}] tstar, slope (polyEval B ∘ x) tstar s < 0 :=
    hasDerivWithinAt_iff_tendsto_slope.mp
      (hderiv.mono (s := Ioc tstar T) fun _ hs ↦ hs.1.le) (Iio_mem_nhds hneg)
  obtain ⟨s, hs_lt, hs_mem⟩ := (hslope.and self_mem_nhdsWithin).exists
  have hs_pos : 0 < s - tstar := sub_pos.mpr hs_mem.1.1
  simp only [slope_def_field, Function.comp_apply, htstar_zero, sub_zero,
    div_lt_iff₀ hs_pos, zero_mul] at hs_lt
  linarith [hpos s hs_mem.1]

/-- **Forward invariance from a CBF SOS certificate (Lemma 2, Eq. (18))**: every CBF SOS
certificate `IsCBFSOSCertificate sys B s₁ p pTop ε₁` renders `barrierSublevelSet B` globally
forward invariant under the rational feedback controller `rationalController s₁ p`. -/
theorem IsCBFSOSCertificate.isForwardInvariant_barrierSublevelSet {n m : ℕ}
    {sys : PolyControlSystem n m} {B s₁ : MvPolynomial (Fin n) ℝ}
    {p : Fin m → MvPolynomial (Fin n) ℝ} {pTop : MvPolynomial (Fin n) ℝ} {ε₁ : ℝ}
    (h : IsCBFSOSCertificate sys B s₁ p pTop ε₁) :
    ODE.IsForwardInvariant (sys.closedLoop (rationalController s₁ p)) (barrierSublevelSet B) := by
  intro x₀ hx₀ x hx T hT
  by_contra hnot
  rw [mem_barrierSublevelSet_iff, not_le] at hnot
  obtain ⟨tstar, htstar, htstar_zero, hpos⟩ :=
    exit_zero_of_sublevel (g := polyEval B) hT
      ((continuous_polyEval B).comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self))
      (hx.apply_zero ▸ hx₀) hnot
  let α : ℝ → ℝ := fun s ↦ -polyEval pTop (x s) / polyEval s₁ (x s)
  have hα_cont : ContinuousOn α (Icc tstar T) := by
    refine ((continuous_polyEval pTop).neg.comp_continuousOn
      (hx.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr htstar.1)))).div
      ((continuous_polyEval s₁).comp_continuousOn
        (hx.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr htstar.1))))
      fun s _ ↦ (h.pos_polyEval_s₁ (x s)).ne'
  obtain ⟨zMax, _, hzMax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨tstar, le_rfl, htstar.2.le⟩ hα_cont.norm
  let M : ℝ := max ‖α zMax‖ 0
  have hα_le : ∀ s ∈ Icc tstar T, α s ≤ M := fun s hs ↦
    (le_abs_self _).trans ((hzMax hs).trans (le_max_left _ _))
  have hderiv : ∀ s ∈ Ico tstar T,
      HasDerivWithinAt (polyEval B ∘ x)
        (fderiv ℝ (polyEval B) (x s) (sys.closedLoop (rationalController s₁ p) (x s)))
        (Ici s) s := fun s hs ↦
    (hasFDerivAt_polyEval B (x s)).fderiv ▸
      (hasFDerivAt_polyEval B (x s)).comp_hasDerivWithinAt s
        (hx.hasDerivWithinAt_Ici (htstar.1.trans hs.1))
  have hgron : ∀ s ∈ Ico tstar T,
      fderiv ℝ (polyEval B) (x s) (sys.closedLoop (rationalController s₁ p) (x s)) ≤
        -(-M) * polyEval B (x s) := by
    intro s hs
    have hs₁_pos : 0 < polyEval s₁ (x s) := h.pos_polyEval_s₁ (x s)
    have hev := polyEval_nonneg_of_isSumSq h.2.2 (x s)
    simp only [polyEval_apply] at hev
    simp only [map_sub, map_neg, map_sum, map_add, map_mul] at hev
    have hprod :
        polyEval s₁ (x s) *
          fderiv ℝ (polyEval B) (x s) (sys.closedLoop (rationalController s₁ p) (x s)) ≤
        -polyEval pTop (x s) * polyEval B (x s) := by
      rw [fderiv_polyEval_apply]
      have hclear :
          polyEval s₁ (x s) *
            ∑ i : Fin n, MvPolynomial.eval (x s) (MvPolynomial.pderiv i B) *
              (sys.closedLoop (rationalController s₁ p) (x s)) i =
          ∑ i : Fin n, MvPolynomial.eval (x s) (MvPolynomial.pderiv i B) *
            (MvPolynomial.eval (x s) s₁ * MvPolynomial.eval (x s) (sys.f i) +
              ∑ j : Fin m, MvPolynomial.eval (x s) (sys.G i j) *
                MvPolynomial.eval (x s) (p j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show polyEval s₁ (x s) * (MvPolynomial.eval (x s) (MvPolynomial.pderiv i B) *
            (sys.closedLoop (rationalController s₁ p) (x s)) i) =
          MvPolynomial.eval (x s) (MvPolynomial.pderiv i B) *
            (polyEval s₁ (x s) * (sys.closedLoop (rationalController s₁ p) (x s)) i) by ring]
        rw [polyEval_s₁_mul_closedLoop_rationalController sys s₁ p hs₁_pos.ne' i]
        simp only [polyEval_apply]
      rw [hclear]
      simp only [polyEval_apply]
      linarith
    have hdiv :
        fderiv ℝ (polyEval B) (x s) (sys.closedLoop (rationalController s₁ p) (x s)) ≤
        α s * polyEval B (x s) := by
      have h1 := (le_div_iff₀' hs₁_pos).mpr hprod
      have h2 : (-polyEval pTop (x s) * polyEval B (x s)) / polyEval s₁ (x s) =
          α s * polyEval B (x s) := by
        dsimp [α]; ring
      linarith
    have hB_nonneg : 0 ≤ polyEval B (x s) := by
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · exact htstar_zero.ge
      · exact (hpos s ⟨hgt, hs.2.le⟩).le
    have hmul := mul_le_mul_of_nonneg_right (hα_le s (Ico_subset_Icc_self hs)) hB_nonneg
    linarith
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := polyEval B ∘ x)
    (V' := fun s ↦ fderiv ℝ (polyEval B) (x s) (sys.closedLoop (rationalController s₁ p) (x s)))
    (lam := -M)
    ((continuous_polyEval B).comp_continuousOn
      (hx.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr htstar.1))))
    hderiv hgron ⟨htstar.2.le, le_rfl⟩
  simp only [Function.comp_def, htstar_zero, zero_mul] at hle
  linarith

end CBF

/-! ### Multiple CBFs and compatible CLF–CBF unification -/

section Compatibility

/-- Safe set `Xs = ⋂ i : Fin t, {x | polyEval (B i) x ≤ 0}` induced by `t` barrier
polynomials (Eq. (21)). -/
@[expose] def multiBarrierSafeSet {n t : ℕ} (B : Fin t → MvPolynomial (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋂ i : Fin t, barrierSublevelSet (B i)

/-- Explicit definitional formula for `multiBarrierSafeSet`. -/
theorem multiBarrierSafeSet_def {n t : ℕ} (B : Fin t → MvPolynomial (Fin n) ℝ) :
    multiBarrierSafeSet B = ⋂ i : Fin t, barrierSublevelSet (B i) := rfl

/-- Membership characterization for `multiBarrierSafeSet`. -/
@[simp, grind =] theorem mem_multiBarrierSafeSet_iff {n t : ℕ}
    {B : Fin t → MvPolynomial (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ multiBarrierSafeSet B ↔ ∀ i : Fin t, polyEval (B i) x ≤ 0 := by
  simp [multiBarrierSafeSet]

/-- `multiBarrierSafeSet B` is closed. -/
theorem isClosed_multiBarrierSafeSet {n t : ℕ} (B : Fin t → MvPolynomial (Fin n) ℝ) :
    IsClosed (multiBarrierSafeSet B) :=
  isClosed_iInter fun i ↦ isClosed_barrierSublevelSet (B i)

/-- Allowable state set `Xa = {x | ∀ i : Fin t, polyEval (w i) x ≤ 0}` (Eq. (22)). -/
@[expose] def allowableSet {n t : ℕ} (w : Fin t → MvPolynomial (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin t, polyEval (w i) x ≤ 0}

/-- Explicit definitional formula for `allowableSet`. -/
theorem allowableSet_def {n t : ℕ} (w : Fin t → MvPolynomial (Fin n) ℝ) :
    allowableSet w = {x | ∀ i : Fin t, polyEval (w i) x ≤ 0} := rfl

/-- Membership characterization for `allowableSet`. -/
@[simp, grind =] theorem mem_allowableSet_iff {n t : ℕ}
    {w : Fin t → MvPolynomial (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ allowableSet w ↔ ∀ i : Fin t, polyEval (w i) x ≤ 0 := Iff.rfl

/-- `allowableSet w` is closed. -/
theorem isClosed_allowableSet {n t : ℕ} (w : Fin t → MvPolynomial (Fin n) ℝ) :
    IsClosed (allowableSet w) := by
  have heq : allowableSet w = ⋂ i : Fin t, barrierSublevelSet (w i) := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_barrierSublevelSet (w i)

/-- If each barrier sublevel set is contained in the corresponding allowable sublevel set, then
`multiBarrierSafeSet B ⊆ allowableSet w`. -/
theorem multiBarrierSafeSet_subset_allowableSet {n t : ℕ}
    {B w : Fin t → MvPolynomial (Fin n) ℝ}
    (hsub : ∀ i : Fin t, barrierSublevelSet (B i) ⊆ barrierSublevelSet (w i)) :
    multiBarrierSafeSet B ⊆ allowableSet w := by
  intro x hx i
  exact hsub i (mem_multiBarrierSafeSet_iff.mp hx i)

/-- Under Assumption 2 (compactness of each `{x | polyEval (w i) x ≤ 0}`), if `t ≥ 1` and
`multiBarrierSafeSet B ⊆ allowableSet w`, then `multiBarrierSafeSet B` is compact. -/
theorem isCompact_multiBarrierSafeSet_of_sub_allowable {n t : ℕ} [NeZero t]
    {B w : Fin t → MvPolynomial (Fin n) ℝ}
    (hw_comp : ∀ i : Fin t, IsCompact (barrierSublevelSet (w i)))
    (hsub : multiBarrierSafeSet B ⊆ allowableSet w) :
    IsCompact (multiBarrierSafeSet B) :=
  (hw_comp 0).of_isClosed_subset (isClosed_multiBarrierSafeSet B) fun _ hx ↦ hsub hx 0

/-- Control-sharing property for a family of CBFs `B : Fin t → ℝ[x]` with respect to a closed-loop
feedback controller `u` (Section 4.1 Definition). -/
@[expose] def HasCBFControlSharing {n m t : ℕ} (sys : PolyControlSystem n m)
    (B : Fin t → MvPolynomial (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ uCBF : Fin t → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
    (∀ i : Fin t, IsCBF sys (polyEval (B i))) ∧
    (∀ i : Fin t, ODE.IsForwardInvariant (sys.closedLoop (uCBF i)) (barrierSublevelSet (B i))) ∧
    (∀ i : Fin t, ∀ x : EuclideanSpace ℝ (Fin n), u x = uCBF i x)

/-- Explicit definitional formula for `HasCBFControlSharing`. -/
theorem hasCBFControlSharing_def {n m t : ℕ} (sys : PolyControlSystem n m)
    (B : Fin t → MvPolynomial (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    HasCBFControlSharing sys B u =
      (∃ uCBF : Fin t → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
        (∀ i : Fin t, IsCBF sys (polyEval (B i))) ∧
        (∀ i : Fin t, ODE.IsForwardInvariant (sys.closedLoop (uCBF i)) (barrierSublevelSet (B i))) ∧
        (∀ i : Fin t, ∀ x : EuclideanSpace ℝ (Fin n), u x = uCBF i x)) := rfl

/-- **Safety under multiple CBFs with the control-sharing property (Lemma 3)**: if `B` has the
control-sharing property with feedback `u` and `barrierSublevelSet (B i) ⊆ barrierSublevelSet (w i)`
for every `i : Fin t`, then `sys.closedLoop u` is safe with respect to `multiBarrierSafeSet B` and
`allowableSet w`. -/
theorem multiple_cbf_safety {n m t : ℕ} {sys : PolyControlSystem n m}
    {B w : Fin t → MvPolynomial (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hShare : HasCBFControlSharing sys B u)
    (hsub : ∀ i : Fin t, barrierSublevelSet (B i) ⊆ barrierSublevelSet (w i)) :
    IsSafe (sys.closedLoop u) (multiBarrierSafeSet B) (allowableSet w) := by
  obtain ⟨uCBF, _, hInv, hEq⟩ := hShare
  refine ⟨?_, multiBarrierSafeSet_subset_allowableSet hsub⟩
  rw [ODE.isForwardInvariant_def]
  refine ODE.isForwardInvariantOn_iInter fun i ↦ ?_
  have hu_eq : sys.closedLoop u = sys.closedLoop (uCBF i) := by
    ext x r
    simp [hEq i x]
  rw [hu_eq]
  exact hInv i

/-- SOS sufficient condition for strict sublevel inclusion (Eq. (25)): if `s₄` is SOS and
`B - s₄ * w` is SOS, then `{x | polyEval B x < 0} ⊆ {x | polyEval w x < 0}`, and if additionally
`0 < polyEval s₄ x` whenever `polyEval B x = 0` (in particular when `IsSumSq (s₄ - C ε)` with
`ε > 0`), then `barrierSublevelSet B ⊆ barrierSublevelSet w`. -/
theorem barrierSublevelSet_subset_of_sos {n : ℕ} {B w s₄ : MvPolynomial (Fin n) ℝ}
    (hs₄ : IsSumSq s₄) (hsos : IsSumSq (B - s₄ * w))
    (hpos : ∀ x, polyEval B x = 0 → 0 < polyEval s₄ x) :
    barrierSublevelSet B ⊆ barrierSublevelSet w := by
  intro x hx
  rw [mem_barrierSublevelSet_iff] at hx
  have hev := polyEval_nonneg_of_isSumSq hsos x
  simp only [polyEval_apply] at hev hx ⊢
  simp only [map_sub, map_mul] at hev
  have hs₄_nonneg : 0 ≤ MvPolynomial.eval x s₄ := polyEval_nonneg_of_isSumSq hs₄ x
  rcases lt_or_eq_of_le hx with hlt | heq
  · by_contra hnot
    rw [mem_barrierSublevelSet_iff, not_le] at hnot
    have hmul : 0 ≤ MvPolynomial.eval x s₄ * MvPolynomial.eval x w :=
      mul_nonneg hs₄_nonneg hnot.le
    linarith
  · have hs₄_pos : 0 < MvPolynomial.eval x s₄ := hpos x heq
    by_contra hnot
    rw [mem_barrierSublevelSet_iff, not_le] at hnot
    have hmul : 0 < MvPolynomial.eval x s₄ * MvPolynomial.eval x w := mul_pos hs₄_pos hnot
    linarith

/-- Control-sharing property coupling a CLF `V` and a family of CBFs `B` via a shared feedback
controller `u` (Definition 4). -/
@[expose] def HasCLFCBFControlSharing {n m t : ℕ} (sys : PolyControlSystem n m)
    (V : MvPolynomial (Fin n) ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (B : Fin t → MvPolynomial (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ (uCLF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (uCBF : Fin t → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
    IsCLF sys (polyEval V) xStar ∧
    (∀ x, x ≠ xStar → fderiv ℝ (polyEval V) x (sys.closedLoop uCLF x) < 0) ∧
    (∀ i : Fin t, IsCBF sys (polyEval (B i))) ∧
    (∀ i : Fin t, ODE.IsForwardInvariant (sys.closedLoop (uCBF i)) (barrierSublevelSet (B i))) ∧
    (∀ x, u x = uCLF x) ∧
    (∀ i : Fin t, ∀ x, u x = uCBF i x)

/-- Explicit definitional formula for `HasCLFCBFControlSharing`. -/
theorem hasCLFCBFControlSharing_def {n m t : ℕ} (sys : PolyControlSystem n m)
    (V : MvPolynomial (Fin n) ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (B : Fin t → MvPolynomial (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    HasCLFCBFControlSharing sys V xStar B u =
      (∃ (uCLF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
        (uCBF : Fin t → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
        IsCLF sys (polyEval V) xStar ∧
        (∀ x, x ≠ xStar → fderiv ℝ (polyEval V) x (sys.closedLoop uCLF x) < 0) ∧
        (∀ i : Fin t, IsCBF sys (polyEval (B i))) ∧
        (∀ i : Fin t, ODE.IsForwardInvariant (sys.closedLoop (uCBF i)) (barrierSublevelSet (B i))) ∧
        (∀ x, u x = uCLF x) ∧
        (∀ i : Fin t, ∀ x, u x = uCBF i x)) := rfl

/-- **Main unification theorem (Proposition 1)**: given a CLF `V` and CBFs `B` having the
control-sharing property with continuous feedback `u` (vanishing at equilibrium `xStar`) such that
`barrierSublevelSet (B i) ⊆ barrierSublevelSet (w i)` for every `i`, the closed-loop system
`sys.closedLoop u` is:
1. Safe with respect to `multiBarrierSafeSet B` and `allowableSet w`;
2. Locally asymptotically stable at `xStar`;
3. Asymptotically stable on `multiBarrierSafeSet B` whenever `xStar ∈ multiBarrierSafeSet B` and
   `multiBarrierSafeSet B` is compact. -/
theorem compatible_clf_cbf_stability_and_safety {n m t : ℕ} {sys : PolyControlSystem n m}
    {V : MvPolynomial (Fin n) ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {B w : Fin t → MvPolynomial (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hu_cont : Continuous u) (heq : IsEquilibrium sys u xStar)
    (hShare : HasCLFCBFControlSharing sys V xStar B u)
    (hsub : ∀ i : Fin t, barrierSublevelSet (B i) ⊆ barrierSublevelSet (w i)) :
    IsSafe (sys.closedLoop u) (multiBarrierSafeSet B) (allowableSet w) ∧
    ODE.IsLocallyAsymptoticallyStable (sys.closedLoop u) xStar ∧
    (xStar ∈ multiBarrierSafeSet B → IsCompact (multiBarrierSafeSet B) →
      ODE.IsGloballyAsymptoticallyStableIn (sys.closedLoop u) (multiBarrierSafeSet B) xStar) := by
  obtain ⟨uCLF, uCBF, hCLF, hdiss, hCBF, hInv, huCLF, huCBF⟩ := hShare
  have hSafe : IsSafe (sys.closedLoop u) (multiBarrierSafeSet B) (allowableSet w) :=
    multiple_cbf_safety ⟨uCBF, hCBF, hInv, huCBF⟩ hsub
  have hu_eq_CLF : sys.closedLoop u = sys.closedLoop uCLF := by
    ext x r
    simp [huCLF x]
  have hv_cont : Continuous (sys.closedLoop u) := by
    refine continuous_to_euclideanSpace fun i ↦ ?_
    have hcoord : (fun x : EuclideanSpace ℝ (Fin n) ↦ sys.closedLoop u x i) =
        fun x ↦ polyEval (sys.f i) x + ∑ j : Fin m, polyEval (sys.G i j) x * u x j := by
      ext x; simp
    rw [hcoord]
    have hsum : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ j : Fin m, polyEval (sys.G i j) x * u x j) := by
      have hterm : ∀ j : Fin m, Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
          polyEval (sys.G i j) x * u x j) := fun j ↦
        (continuous_polyEval (sys.G i j)).mul (continuous_euclideanSpace_apply hu_cont j)
      fun_prop
    exact (continuous_polyEval (sys.f i)).add hsum
  have hdiss_u : ∀ x, x ≠ xStar → fderiv ℝ (polyEval V) x (sys.closedLoop u x) < 0 := by
    rw [hu_eq_CLF]
    exact hdiss
  refine ⟨hSafe,
    isLocallyAsymptoticallyStable_of_clf_dissipation hv_cont heq (contDiff_polyEval V) hCLF.2.1
      hdiss_u,
    fun hxStar hK ↦ isGloballyAsymptoticallyStableIn_of_compact_invariant hK hxStar hSafe.1
      hv_cont heq (contDiff_polyEval V) hCLF.2.1 hdiss_u⟩

/-- **End-to-end soundness of `IsCompatibleSOSCertificate` (Eq. (26))**: any compatible SOS
certificate with positive-definite `V` and nondegenerate `l` around an equilibrium `xStar` renders
`multiBarrierSafeSet B` forward invariant and `sys.closedLoop (rationalController s₁ p)` locally
asymptotically stable at `xStar` (and asymptotically stable on `multiBarrierSafeSet B` whenever
`xStar ∈ multiBarrierSafeSet B` and `multiBarrierSafeSet B` is compact). -/
theorem IsCompatibleSOSCertificate.safety_and_stability {n m t : ℕ}
    {sys : PolyControlSystem n m} {V l s₁ : MvPolynomial (Fin n) ℝ}
    {B : Fin t → MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    {pTop s₄ w : Fin t → MvPolynomial (Fin n) ℝ} {ε₁ : ℝ}
    (h : IsCompatibleSOSCertificate sys V l s₁ B p pTop s₄ w ε₁)
    {xStar : EuclideanSpace ℝ (Fin n)} (hV_pos : IsPosDefWrt (polyEval V) xStar)
    (hl0 : polyEval l xStar = 0) (hl_ne : ∀ x, x ≠ xStar → polyEval l x ≠ 0)
    (heq : IsEquilibrium sys (rationalController s₁ p) xStar) :
    ODE.IsForwardInvariant (sys.closedLoop (rationalController s₁ p)) (multiBarrierSafeSet B) ∧
    ODE.IsLocallyAsymptoticallyStable (sys.closedLoop (rationalController s₁ p)) xStar ∧
    (xStar ∈ multiBarrierSafeSet B → IsCompact (multiBarrierSafeSet B) →
      ODE.IsGloballyAsymptoticallyStableIn (sys.closedLoop (rationalController s₁ p))
        (multiBarrierSafeSet B) xStar) := by
  let u := rationalController s₁ p
  have hInv : ODE.IsForwardInvariant (sys.closedLoop u) (multiBarrierSafeSet B) := by
    rw [ODE.isForwardInvariant_def]
    exact ODE.isForwardInvariantOn_iInter fun i ↦
      (h.isCBFSOSCertificate i).isForwardInvariant_barrierSublevelSet
  have hCLFCert := h.isCLFSOSCertificate xStar hV_pos hl0 hl_ne
  obtain ⟨xStar', hV_pos', hdiss⟩ := hCLFCert.clf_dissipation
  obtain rfl : xStar' = xStar := by
    by_contra hne
    have h1 := hV_pos.2 xStar' hne
    rw [hV_pos'.1] at h1
    exact lt_irrefl 0 h1
  have hv_cont : Continuous (sys.closedLoop u) :=
    continuous_closedLoop_rationalController sys s₁ p fun x ↦ (h.pos_polyEval_s₁ x).ne'
  refine ⟨hInv,
    isLocallyAsymptoticallyStable_of_clf_dissipation hv_cont heq (contDiff_polyEval V) hV_pos hdiss,
    fun hxStar hK ↦ isGloballyAsymptoticallyStableIn_of_compact_invariant hK hxStar hInv
      hv_cont heq (contDiff_polyEval V) hV_pos hdiss⟩

/-- **Repaired full `IsSafe` soundness of `IsCompatibleSOSCertificate` (Eq. (25) + boundary
positivity)**: under the boundary nonvanishing assumption `0 < polyEval (s₄ i) x` on
`{polyEval (B i) x = 0}`, a compatible SOS certificate establishes full safety
`IsSafe (sys.closedLoop (rationalController s₁ p)) (multiBarrierSafeSet B) (allowableSet w)` in
addition to local and set-restricted asymptotic stability. -/
theorem IsCompatibleSOSCertificate.isSafe_and_stability {n m t : ℕ}
    {sys : PolyControlSystem n m} {V l s₁ : MvPolynomial (Fin n) ℝ}
    {B : Fin t → MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    {pTop s₄ w : Fin t → MvPolynomial (Fin n) ℝ} {ε₁ : ℝ}
    (h : IsCompatibleSOSCertificate sys V l s₁ B p pTop s₄ w ε₁)
    {xStar : EuclideanSpace ℝ (Fin n)} (hV_pos : IsPosDefWrt (polyEval V) xStar)
    (hl0 : polyEval l xStar = 0) (hl_ne : ∀ x, x ≠ xStar → polyEval l x ≠ 0)
    (heq : IsEquilibrium sys (rationalController s₁ p) xStar)
    (hs₄_pos : ∀ i x, polyEval (B i) x = 0 → 0 < polyEval (s₄ i) x) :
    IsSafe (sys.closedLoop (rationalController s₁ p)) (multiBarrierSafeSet B) (allowableSet w) ∧
    ODE.IsLocallyAsymptoticallyStable (sys.closedLoop (rationalController s₁ p)) xStar ∧
    (xStar ∈ multiBarrierSafeSet B → IsCompact (multiBarrierSafeSet B) →
      ODE.IsGloballyAsymptoticallyStableIn (sys.closedLoop (rationalController s₁ p))
        (multiBarrierSafeSet B) xStar) := by
  have hMain := h.safety_and_stability hV_pos hl0 hl_ne heq
  have hsub : multiBarrierSafeSet B ⊆ allowableSet w :=
    multiBarrierSafeSet_subset_allowableSet fun i ↦
      barrierSublevelSet_subset_of_sos (h.2.2.2.2.2 i) (h.2.2.2.1 i) (hs₄_pos i)
  exact ⟨⟨hMain.1, hsub⟩, hMain.2.1, hMain.2.2⟩

/-- **End-to-end soundness of `UnifiedSOSProgram.Feasible` (Section 5.2)**: any feasible solution
of `UnifiedSOSProgram` with positive-definite `V` and `l` around equilibrium `prog.xStar` renders
`multiBarrierSafeSet (prog.barrierPoly v)` forward invariant and the closed-loop system locally
asymptotically stable at `prog.xStar` (and asymptotically stable on the safe set when compact). -/
theorem UnifiedSOSProgram.Feasible.safety_and_stability {n m t d k : ℕ}
    {prog : UnifiedSOSProgram n m t d k} {v : Fin k → ℝ} {V s₁ : MvPolynomial (Fin n) ℝ}
    {s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    (h : prog.Feasible v V s₁ s₄ pTop p)
    (hV : ∀ x, x ≠ prog.xStar → 0 < polyEval V x)
    (hl0 : polyEval prog.l prog.xStar = 0)
    (hl_ne : ∀ x, x ≠ prog.xStar → polyEval prog.l x ≠ 0)
    (heq : IsEquilibrium prog.sys (rationalController s₁ p) prog.xStar) :
    ODE.IsForwardInvariant (prog.sys.closedLoop (rationalController s₁ p))
      (multiBarrierSafeSet (prog.barrierPoly v)) ∧
    ODE.IsLocallyAsymptoticallyStable (prog.sys.closedLoop (rationalController s₁ p)) prog.xStar ∧
    (prog.xStar ∈ multiBarrierSafeSet (prog.barrierPoly v) →
      IsCompact (multiBarrierSafeSet (prog.barrierPoly v)) →
      ODE.IsGloballyAsymptoticallyStableIn (prog.sys.closedLoop (rationalController s₁ p))
        (multiBarrierSafeSet (prog.barrierPoly v)) prog.xStar) :=
  h.isCompatibleSOSCertificate.safety_and_stability ⟨h.2.2.2.2.2.2, hV⟩ hl0 hl_ne heq

/-- **Repaired full `IsSafe` soundness of `UnifiedSOSProgram.Feasible` (Section 5.2 + Eq. (25))**:
under the boundary nonvanishing assumption `0 < polyEval (s₄ i) x` on
`{polyEval (prog.barrierPoly v i) x = 0}`, any feasible solution of `UnifiedSOSProgram` establishes
full safety `IsSafe ... (multiBarrierSafeSet (prog.barrierPoly v)) (allowableSet prog.w)` together
with local and set-restricted asymptotic stability. -/
theorem UnifiedSOSProgram.Feasible.isSafe_and_stability {n m t d k : ℕ}
    {prog : UnifiedSOSProgram n m t d k} {v : Fin k → ℝ} {V s₁ : MvPolynomial (Fin n) ℝ}
    {s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ} {p : Fin m → MvPolynomial (Fin n) ℝ}
    (h : prog.Feasible v V s₁ s₄ pTop p)
    (hV : ∀ x, x ≠ prog.xStar → 0 < polyEval V x)
    (hl0 : polyEval prog.l prog.xStar = 0)
    (hl_ne : ∀ x, x ≠ prog.xStar → polyEval prog.l x ≠ 0)
    (heq : IsEquilibrium prog.sys (rationalController s₁ p) prog.xStar)
    (hs₄_pos : ∀ i x, polyEval (prog.barrierPoly v i) x = 0 → 0 < polyEval (s₄ i) x) :
    IsSafe (prog.sys.closedLoop (rationalController s₁ p))
      (multiBarrierSafeSet (prog.barrierPoly v)) (allowableSet prog.w) ∧
    ODE.IsLocallyAsymptoticallyStable (prog.sys.closedLoop (rationalController s₁ p)) prog.xStar ∧
    (prog.xStar ∈ multiBarrierSafeSet (prog.barrierPoly v) →
      IsCompact (multiBarrierSafeSet (prog.barrierPoly v)) →
      ODE.IsGloballyAsymptoticallyStableIn (prog.sys.closedLoop (rationalController s₁ p))
        (multiBarrierSafeSet (prog.barrierPoly v)) prog.xStar) :=
  h.isCompatibleSOSCertificate.isSafe_and_stability ⟨h.2.2.2.2.2.2, hV⟩ hl0 hl_ne heq hs₄_pos

end Compatibility

/-! ### Non-vacuity and counterexample witnesses -/

section Witnesses

private lemma isSumSq_C_nonneg_ss {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    IsSumSq (MvPolynomial.C r : MvPolynomial (Fin n) ℝ) :=
  (show (MvPolynomial.C r : MvPolynomial (Fin n) ℝ) = MvPolynomial.C (Real.sqrt r) ^ 2 by
    rw [← map_pow, Real.sq_sqrt hr]) ▸ (IsSquare.sq _).isSumSq

private lemma isSumSq_one_sub_half :
    IsSumSq ((1 : MvPolynomial (Fin 2) ℝ) - MvPolynomial.C (1 / 2 : ℝ)) := by
  have hrew : (1 : MvPolynomial (Fin 2) ℝ) - MvPolynomial.C (1 / 2 : ℝ) =
      MvPolynomial.C (1 / 2 : ℝ) := by
    rw [← map_one MvPolynomial.C, ← map_sub]
    norm_num
  rw [hrew]
  exact isSumSq_C_nonneg_ss (by norm_num)

private lemma pderiv_zero_quartic :
    MvPolynomial.pderiv 0 (((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ^ 2) =
      4 * X 0 * (X 0 ^ 2 + X 1 ^ 2) := by
  rw [MvPolynomial.pderiv_pow]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, map_add, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    mul_one, mul_zero, add_zero]
  ring

private lemma pderiv_one_quartic :
    MvPolynomial.pderiv 1 (((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ^ 2) =
      4 * X 1 * (X 0 ^ 2 + X 1 ^ 2) := by
  rw [MvPolynomial.pderiv_pow]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, map_add, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
    mul_one, mul_zero, zero_add]
  ring

private lemma isSumSq_quartic_clf (sys : PolyControlSystem 2 1)
    (p : Fin 1 → MvPolynomial (Fin 2) ℝ)
    (hdot : X 0 * (1 * sys.f 0 + ∑ j, sys.G 0 j * p j) +
        X 1 * (1 * sys.f 1 + ∑ j, sys.G 1 j * p j) = -(X 0 ^ 2 + X 1 ^ 2)) :
    IsSumSq (-∑ i, MvPolynomial.pderiv i (((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ^ 2) *
      (1 * sys.f i + ∑ j, sys.G i j * p j) - (X 0 ^ 2 + X 1 ^ 2) ^ 2) := by
  have hrew :
      -∑ i, MvPolynomial.pderiv i (((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ^ 2) *
        (1 * sys.f i + ∑ j, sys.G i j * p j) - (X 0 ^ 2 + X 1 ^ 2) ^ 2 =
      MvPolynomial.C 3 * (X 0 ^ 2 + X 1 ^ 2) ^ 2 := by
    rw [Fin.sum_univ_two, pderiv_zero_quartic, pderiv_one_quartic]
    have hsplit :
        4 * X 0 * (X 0 ^ 2 + X 1 ^ 2) * (1 * sys.f 0 + ∑ j, sys.G 0 j * p j) +
          4 * X 1 * (X 0 ^ 2 + X 1 ^ 2) * (1 * sys.f 1 + ∑ j, sys.G 1 j * p j) =
        4 * (X 0 ^ 2 + X 1 ^ 2) *
          (X 0 * (1 * sys.f 0 + ∑ j, sys.G 0 j * p j) +
            X 1 * (1 * sys.f 1 + ∑ j, sys.G 1 j * p j)) := by ring
    rw [hsplit, hdot, map_ofNat C 3]
    ring
  rw [hrew]
  exact (isSumSq_C_nonneg_ss (by norm_num)).mul (IsSquare.sq (X 0 ^ 2 + X 1 ^ 2)).isSumSq

private lemma coord_ne_zero_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  by_contra h0
  push Not at h0
  apply hx
  ext i
  fin_cases i <;> simp [h0.1, h0.2]

private lemma isPosDefWrt_quartic :
    IsPosDefWrt (polyEval (((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ^ 2)) 0 := by
  refine ⟨by simp [polyEval_apply], fun x hx ↦ ?_⟩
  simp only [polyEval_apply, map_pow, map_add, eval_X]
  rcases coord_ne_zero_of_ne_zero hx with h0 | h1 <;> exact pow_two_pos_of_ne_zero (by positivity)

private lemma polyEval_quad_zero :
    polyEval ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) 0 = 0 := by
  simp [polyEval_apply]

private lemma polyEval_quad_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    polyEval ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) x ≠ 0 := by
  simp only [polyEval_apply, map_add, map_pow, eval_X]
  rcases coord_ne_zero_of_ne_zero hx with h0 | h1 <;> positivity

private lemma isCompact_sublevel_quartic (c : ℝ) :
    IsCompact {z : EuclideanSpace ℝ (Fin 2) |
      polyEval (((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ^ 2) z ≤ c} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_Iic.preimage (continuous_polyEval _)) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt (Real.sqrt (max c 0) + 1), fun z hz ↦ ?_⟩
  have hV_val : (z 0 ^ 2 + z 1 ^ 2) ^ 2 ≤ max c 0 := by
    have h1 : polyEval (((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ^ 2) z ≤ c := hz
    simp only [polyEval_apply, map_pow, map_add, eval_X] at h1
    exact h1.trans (le_max_left c 0)
  have hsq_le : z 0 ^ 2 + z 1 ^ 2 ≤ Real.sqrt (max c 0) + 1 := by
    have h1 : z 0 ^ 2 + z 1 ^ 2 ≤ Real.sqrt (max c 0) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ z 0 ^ 2 + z 1 ^ 2)]
      exact Real.sqrt_le_sqrt hV_val
    linarith
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

/-- **Active end-to-end safety and global asymptotic stability witness**: there exist a concrete
2-state, 1-input control system `sys`, compatible CLF `V = (x₀² + x₁²)²`, CBF `B₀ = x₀² + x₁² - 1`,
allowable polynomial `w₀ = x₀² + x₁² - 4`, and rational controller `u(x) = p(x) / s₁(x)` certified
by `IsCompatibleSOSCertificate` such that the closed-loop system is safe with respect to
`multiBarrierSafeSet B` and `allowableSet w` and is globally asymptotically stable on `Set.univ`
around `0`. -/
theorem exists_compatible_safe_and_asympStable_witness :
    ∃ (sys : PolyControlSystem 2 1) (V l s₁ : MvPolynomial (Fin 2) ℝ)
      (B : Fin 1 → MvPolynomial (Fin 2) ℝ) (p : Fin 1 → MvPolynomial (Fin 2) ℝ)
      (pTop s₄ w : Fin 1 → MvPolynomial (Fin 2) ℝ) (ε₁ : ℝ),
      IsCompatibleSOSCertificate sys V l s₁ B p pTop s₄ w ε₁ ∧
      IsSafe (sys.closedLoop (rationalController s₁ p))
        (multiBarrierSafeSet B) (allowableSet w) ∧
      ODE.IsGloballyAsymptoticallyStableIn
        (sys.closedLoop (rationalController s₁ p)) univ 0 := by
  let sys : PolyControlSystem 2 1 :=
    { f := fun i ↦ match i with
        | ⟨0, _⟩ => -X 0 + X 1
        | ⟨1, _⟩ => -X 0
      G := Matrix.of fun i j ↦ match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 0
        | ⟨1, _⟩, ⟨0, _⟩ => 1 }
  let V : MvPolynomial (Fin 2) ℝ := (X 0 ^ 2 + X 1 ^ 2) ^ 2
  let l : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2
  let s₁ : MvPolynomial (Fin 2) ℝ := 1
  let B : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ X 0 ^ 2 + X 1 ^ 2 - 1
  let p : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ -X 1
  let pTop : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ 2
  let s₄ : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ 1
  let w : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ X 0 ^ 2 + X 1 ^ 2 - 4
  let ε₁ : ℝ := 1 / 2
  have hclf_sos := isSumSq_quartic_clf sys p (by
    dsimp [sys, p]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    ring)
  have hcbf_sos : ∀ k : Fin 1,
      IsSumSq (-∑ i, MvPolynomial.pderiv i (B k) *
        (s₁ * sys.f i + ∑ j, sys.G i j * p j) - pTop k * B k) := by
    intro k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have hp0 : MvPolynomial.pderiv 0 (B 0) = 2 * X 0 := by
      simp [B, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    have hp1 : MvPolynomial.pderiv 1 (B 0) = 2 * X 1 := by
      simp [B, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    have hrew : -∑ i, MvPolynomial.pderiv i (B 0) *
        (s₁ * sys.f i + ∑ j, sys.G i j * p j) - pTop 0 * B 0 = MvPolynomial.C 2 := by
      rw [Fin.sum_univ_two, hp0, hp1]
      dsimp [B, sys, s₁, p, pTop]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [map_ofNat C 2]
      ring
    rw [hrew]
    exact isSumSq_C_nonneg_ss (by norm_num)
  have hw_sos : ∀ k : Fin 1, IsSumSq (B k - s₄ k * w k) := by
    intro k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have hrew : B 0 - s₄ 0 * w 0 = MvPolynomial.C 3 := by
      dsimp [B, s₄, w]
      rw [map_ofNat C 3]
      ring
    rw [hrew]
    exact isSumSq_C_nonneg_ss (by norm_num)
  have hCert : IsCompatibleSOSCertificate sys V l s₁ B p pTop s₄ w ε₁ :=
    ⟨by norm_num [ε₁], hclf_sos, hcbf_sos, hw_sos, isSumSq_one_sub_half, fun _ ↦ IsSumSq.one⟩
  have heq : IsEquilibrium sys (rationalController s₁ p) 0 := by
    rw [isEquilibrium_iff_forall]
    intro i
    fin_cases i <;> simp [sys, s₁, p, polyEval_apply]
  have hs₄_pos : ∀ (i : Fin 1) (x : EuclideanSpace ℝ (Fin 2)),
      polyEval (B i) x = 0 → 0 < polyEval (s₄ i) x := fun _ _ _ ↦ by
    simp [s₄, polyEval_apply]
  have hSafe_and_loc := hCert.isSafe_and_stability isPosDefWrt_quartic polyEval_quad_zero
    (fun _ hx ↦ polyEval_quad_ne_zero hx) heq hs₄_pos
  have hCLFCert := hCert.isCLFSOSCertificate (0 : EuclideanSpace ℝ (Fin 2)) isPosDefWrt_quartic
    polyEval_quad_zero fun _ hx ↦ polyEval_quad_ne_zero hx
  refine ⟨sys, V, l, s₁, B, p, pTop, s₄, w, ε₁, hCert, hSafe_and_loc.1,
    hCLFCert.isGloballyAsymptoticallyStableIn_of_compact_sublevel isPosDefWrt_quartic
      isCompact_sublevel_quartic⟩

/-- **Non-degenerate multiple-CBF and control-sharing witness (`t = 2`)**: on the 2-state, 1-input
control system `sys` with two distinct barrier polynomials `B₀ = x₀² + x₁² - 1` and
`B₁ = x₀² + x₁² - 2` and distinct allowable polynomials `w₀ = x₀² + x₁² - 4` and
`w₁ = x₀² + x₁² - 9`, the rational feedback law `u(x) = p(x) / s₁(x)` simultaneously witnesses
`IsCompatibleSOSCertificate`, `HasCBFControlSharing`, `HasCLFCBFControlSharing`, `IsSafe`,
`IsEquilibrium`, membership `0 ∈ multiBarrierSafeSet B`, compactness of `multiBarrierSafeSet B`,
and global asymptotic stability on `Set.univ`. -/
theorem exists_multiCBF_controlSharing_witness :
    ∃ (sys : PolyControlSystem 2 1) (V l s₁ : MvPolynomial (Fin 2) ℝ)
      (B : Fin 2 → MvPolynomial (Fin 2) ℝ) (p : Fin 1 → MvPolynomial (Fin 2) ℝ)
      (pTop s₄ w : Fin 2 → MvPolynomial (Fin 2) ℝ) (ε₁ : ℝ),
      B 0 ≠ B 1 ∧
      w 0 ≠ w 1 ∧
      IsCompatibleSOSCertificate sys V l s₁ B p pTop s₄ w ε₁ ∧
      HasCBFControlSharing sys B (rationalController s₁ p) ∧
      HasCLFCBFControlSharing sys V 0 B (rationalController s₁ p) ∧
      IsSafe (sys.closedLoop (rationalController s₁ p))
        (multiBarrierSafeSet B) (allowableSet w) ∧
      IsEquilibrium sys (rationalController s₁ p) 0 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ multiBarrierSafeSet B ∧
      IsCompact (multiBarrierSafeSet B) ∧
      ODE.IsGloballyAsymptoticallyStableIn
        (sys.closedLoop (rationalController s₁ p)) univ 0 := by
  let sys : PolyControlSystem 2 1 :=
    { f := fun i ↦ match i with
        | ⟨0, _⟩ => -X 0 + X 1
        | ⟨1, _⟩ => -X 0
      G := Matrix.of fun i j ↦ match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 0
        | ⟨1, _⟩, ⟨0, _⟩ => 1 }
  let V : MvPolynomial (Fin 2) ℝ := (X 0 ^ 2 + X 1 ^ 2) ^ 2
  let l : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2
  let s₁ : MvPolynomial (Fin 2) ℝ := 1
  let B : Fin 2 → MvPolynomial (Fin 2) ℝ := ![X 0 ^ 2 + X 1 ^ 2 - 1, X 0 ^ 2 + X 1 ^ 2 - 2]
  let p : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ -X 1
  let pTop : Fin 2 → MvPolynomial (Fin 2) ℝ := fun _ ↦ 2
  let s₄ : Fin 2 → MvPolynomial (Fin 2) ℝ := fun _ ↦ 1
  let w : Fin 2 → MvPolynomial (Fin 2) ℝ := ![X 0 ^ 2 + X 1 ^ 2 - 4, X 0 ^ 2 + X 1 ^ 2 - 9]
  let ε₁ : ℝ := 1 / 2
  have hB_ne : B 0 ≠ B 1 := fun h ↦ by
    have hev := congrArg (MvPolynomial.eval (0 : Fin 2 → ℝ)) h
    simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_add, map_pow, eval_X,
      Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), add_zero, map_one, map_ofNat] at hev
    linarith
  have hw_ne : w 0 ≠ w 1 := fun h ↦ by
    have hev := congrArg (MvPolynomial.eval (0 : Fin 2 → ℝ)) h
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_add, map_pow, eval_X,
      Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), add_zero, map_ofNat] at hev
    linarith
  have hclf_sos := isSumSq_quartic_clf sys p (by
    dsimp [sys, p]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    ring)
  have hp0_B : ∀ k : Fin 2, MvPolynomial.pderiv 0 (B k) = 2 * X 0 := fun k ↦ by
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
    · simp [B, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    · simp [B, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), ← map_ofNat C 2]
  have hp1_B : ∀ k : Fin 2, MvPolynomial.pderiv 1 (B k) = 2 * X 1 := fun k ↦ by
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
    · simp [B, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    · simp [B, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), ← map_ofNat C 2]
  have hcbf_sos : ∀ k : Fin 2,
      IsSumSq (-∑ i, MvPolynomial.pderiv i (B k) *
        (s₁ * sys.f i + ∑ j, sys.G i j * p j) - pTop k * B k) := by
    intro k
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
    · have hrew : -∑ i, MvPolynomial.pderiv i (B 0) *
          (s₁ * sys.f i + ∑ j, sys.G i j * p j) - pTop 0 * B 0 = MvPolynomial.C 2 := by
        rw [Fin.sum_univ_two, hp0_B 0, hp1_B 0]
        dsimp [B, sys, s₁, p, pTop]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        rw [map_ofNat C 2]
        ring
      rw [hrew]
      exact isSumSq_C_nonneg_ss (by norm_num)
    · have hrew : -∑ i, MvPolynomial.pderiv i (B 1) *
          (s₁ * sys.f i + ∑ j, sys.G i j * p j) - pTop 1 * B 1 = MvPolynomial.C 4 := by
        rw [Fin.sum_univ_two, hp0_B 1, hp1_B 1]
        dsimp [B, sys, s₁, p, pTop]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        rw [map_ofNat C 4]
        ring
      rw [hrew]
      exact isSumSq_C_nonneg_ss (by norm_num)
  have hw_sos : ∀ k : Fin 2, IsSumSq (B k - s₄ k * w k) := by
    intro k
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
    · have hrew : B 0 - s₄ 0 * w 0 = MvPolynomial.C 3 := by
        dsimp [B, s₄, w]
        rw [map_ofNat C 3]
        ring
      rw [hrew]
      exact isSumSq_C_nonneg_ss (by norm_num)
    · have hrew : B 1 - s₄ 1 * w 1 = MvPolynomial.C 7 := by
        dsimp [B, s₄, w]
        rw [map_ofNat C 7]
        ring
      rw [hrew]
      exact isSumSq_C_nonneg_ss (by norm_num)
  have hCert : IsCompatibleSOSCertificate sys V l s₁ B p pTop s₄ w ε₁ :=
    ⟨by norm_num [ε₁], hclf_sos, hcbf_sos, hw_sos, isSumSq_one_sub_half, fun _ ↦ IsSumSq.one⟩
  have heq : IsEquilibrium sys (rationalController s₁ p) 0 := by
    rw [isEquilibrium_iff_forall]
    intro i
    fin_cases i <;> simp [sys, s₁, p, polyEval_apply]
  have hCLFCert := hCert.isCLFSOSCertificate (0 : EuclideanSpace ℝ (Fin 2)) isPosDefWrt_quartic
    polyEval_quad_zero fun _ hx ↦ polyEval_quad_ne_zero hx
  obtain ⟨xStar', hCLF'⟩ := hCLFCert.isCLF
  obtain rfl : xStar' = 0 := by
    by_contra hne
    have h1 := isPosDefWrt_quartic.2 xStar' hne
    rw [hCLF'.2.1.1] at h1
    exact lt_irrefl 0 h1
  obtain ⟨xStar'', hV_pos'', hdiss⟩ := hCLFCert.clf_dissipation
  obtain rfl : xStar'' = 0 := by
    by_contra hne
    have h1 := isPosDefWrt_quartic.2 xStar'' hne
    rw [hV_pos''.1] at h1
    exact lt_irrefl 0 h1
  have hCBF : ∀ i : Fin 2, IsCBF sys (polyEval (B i)) := fun i ↦ by
    refine ⟨(contDiff_polyEval (B i)).differentiable one_ne_zero, ⟨0, ?_⟩, fun x hx hG ↦ ?_⟩
    · rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
        simp [B, polyEval_apply, map_ofNat]
    · have hG0 := hG 0
      rw [fderiv_polyEval_inputColumn, Fin.sum_univ_two, hp0_B i, hp1_B i] at hG0
      have hx1 : x 1 = 0 := by
        simp [sys, polyEval_apply] at hG0
        linarith
      rw [fderiv_polyEval_evalDrift, Fin.sum_univ_two, hp0_B i, hp1_B i]
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
      · simp only [B, Matrix.cons_val_zero, polyEval_apply, map_sub, map_add, map_pow, eval_X,
          map_one] at hx
        rw [hx1] at hx
        have hsq : x 0 ^ 2 = 1 := by linarith
        have hcalc : MvPolynomial.eval x.ofLp (2 * X 0) * polyEval (sys.f 0) x +
            MvPolynomial.eval x.ofLp (2 * X 1) * polyEval (sys.f 1) x = -2 * x 0 ^ 2 := by
          simp [sys, polyEval_apply, hx1]
          ring
        linarith
      · simp only [B, Matrix.cons_val_one, Matrix.cons_val_zero, polyEval_apply, map_sub, map_add,
          map_pow, eval_X, map_ofNat] at hx
        rw [hx1] at hx
        have hsq : x 0 ^ 2 = 2 := by linarith
        have hcalc : MvPolynomial.eval x.ofLp (2 * X 0) * polyEval (sys.f 0) x +
            MvPolynomial.eval x.ofLp (2 * X 1) * polyEval (sys.f 1) x = -2 * x 0 ^ 2 := by
          simp [sys, polyEval_apply, hx1]
          ring
        linarith
  have hInv : ∀ i : Fin 2, ODE.IsForwardInvariant
      (sys.closedLoop (rationalController s₁ p)) (barrierSublevelSet (B i)) := fun i ↦
    (hCert.isCBFSOSCertificate i).isForwardInvariant_barrierSublevelSet
  have hCBFShare : HasCBFControlSharing sys B (rationalController s₁ p) :=
    ⟨fun _ ↦ rationalController s₁ p, hCBF, hInv, fun _ _ ↦ rfl⟩
  have hCLFCBFShare : HasCLFCBFControlSharing sys V 0 B (rationalController s₁ p) :=
    ⟨rationalController s₁ p, fun _ ↦ rationalController s₁ p,
      hCLF', hdiss, hCBF, hInv, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hs₄_pos : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      polyEval (B i) x = 0 → 0 < polyEval (s₄ i) x := fun _ _ _ ↦ by
    simp [s₄, polyEval_apply]
  have hSafe_and_loc := hCert.isSafe_and_stability isPosDefWrt_quartic polyEval_quad_zero
    (fun _ hx ↦ polyEval_quad_ne_zero hx) heq hs₄_pos
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ multiBarrierSafeSet B :=
    mem_multiBarrierSafeSet_iff.mpr fun i ↦ by
      rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl <;>
        simp [B, polyEval_apply, map_ofNat]
  have hSafe_comp : IsCompact (multiBarrierSafeSet B) := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_multiBarrierSafeSet B) ?_
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun z hz ↦ ?_⟩
    have hz0 := mem_multiBarrierSafeSet_iff.mp hz 0
    simp only [B, Matrix.cons_val_zero, polyEval_apply, map_sub, map_add, map_pow, eval_X,
      map_one] at hz0
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have hsq : z 0 ^ 2 + z 1 ^ 2 ≤ 1 := by linarith
    simpa using Real.sqrt_le_sqrt hsq
  exact ⟨sys, V, l, s₁, B, p, pTop, s₄, w, ε₁, hB_ne, hw_ne, hCert, hCBFShare, hCLFCBFShare,
    hSafe_and_loc.1, heq, h0_mem, hSafe_comp,
    hCLFCert.isGloballyAsymptoticallyStableIn_of_compact_sublevel isPosDefWrt_quartic
      isCompact_sublevel_quartic⟩

/-- **Case-1 counterexample for Eq. (25) (`B_i - s₄_i w_i ∈ Σ[x]`)**: an SOS multiplier `s₄_i`
vanishing on `{B_i = 0}` can satisfy `B_i - s₄_i w_i ∈ Σ[x]` alongside all remaining conditions of
`IsCompatibleSOSCertificate` while violating `{B_i ≤ 0} ⊆ {w_i ≤ 0}` and hence `IsSafe` (refuted
at `(2, 0)` where `B₀(2, 0) = 0` and `w₀(2, 0) = 3 > 0`). -/
theorem not_isSafe_of_isCompatibleSOSCertificate :
    ∃ (sys : PolyControlSystem 2 1) (V l s₁ : MvPolynomial (Fin 2) ℝ)
      (B : Fin 1 → MvPolynomial (Fin 2) ℝ) (p : Fin 1 → MvPolynomial (Fin 2) ℝ)
      (pTop s₄ w : Fin 1 → MvPolynomial (Fin 2) ℝ) (ε₁ : ℝ),
      IsCompatibleSOSCertificate sys V l s₁ B p pTop s₄ w ε₁ ∧
      IsPosDefWrt (polyEval V) 0 ∧
      polyEval l 0 = 0 ∧
      (∀ x, x ≠ 0 → polyEval l x ≠ 0) ∧
      IsEquilibrium sys (rationalController s₁ p) 0 ∧
      ¬ IsSafe (sys.closedLoop (rationalController s₁ p))
        (multiBarrierSafeSet B) (allowableSet w) := by
  let sys : PolyControlSystem 2 1 :=
    { f := fun i ↦ match i with
        | ⟨0, _⟩ => -X 0
        | ⟨1, _⟩ => -X 1
      G := 0 }
  let V : MvPolynomial (Fin 2) ℝ := (X 0 ^ 2 + X 1 ^ 2) ^ 2
  let l : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2
  let s₁ : MvPolynomial (Fin 2) ℝ := 1
  let B : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ X 1 ^ 2 * (X 0 ^ 2 + X 1 ^ 2 - 1)
  let p : Fin 1 → MvPolynomial (Fin 2) ℝ := 0
  let pTop : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ 4
  let s₄ : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ X 1 ^ 2
  let w : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ X 0 ^ 2 + X 1 ^ 2 - 1
  let ε₁ : ℝ := 1 / 2
  have hclf_sos := isSumSq_quartic_clf sys p (by
    dsimp [sys, p]
    simp only [mul_zero, Finset.sum_const_zero, add_zero]
    ring)
  have hcbf_sos : ∀ k : Fin 1,
      IsSumSq (-∑ i, MvPolynomial.pderiv i (B k) *
        (s₁ * sys.f i + ∑ j, sys.G i j * p j) - pTop k * B k) := by
    intro k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have hp0 : MvPolynomial.pderiv 0 (B 0) = 2 * X 0 * X 1 ^ 2 := by
      dsimp [B]
      rw [MvPolynomial.pderiv_mul]
      simp only [MvPolynomial.pderiv_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, zero_mul, map_sub,
        map_add, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_one, mul_one, add_zero, sub_zero]
      ring
    have hp1 : MvPolynomial.pderiv 1 (B 0) =
        2 * X 1 * (X 0 ^ 2 + X 1 ^ 2 - 1) + X 1 ^ 2 * (2 * X 1) := by
      dsimp [B]
      rw [MvPolynomial.pderiv_mul]
      simp only [MvPolynomial.pderiv_pow, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
        MvPolynomial.pderiv_X_self, mul_one, map_sub, map_add,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, zero_add,
        MvPolynomial.pderiv_one, sub_zero]
    have hrew : -∑ i, MvPolynomial.pderiv i (B 0) *
        (s₁ * sys.f i + ∑ j, sys.G i j * p j) - pTop 0 * B 0 =
        MvPolynomial.C 2 * X 1 ^ 2 := by
      rw [Fin.sum_univ_two, hp0, hp1]
      dsimp [B, sys, s₁, p, pTop]
      simp only [mul_zero, Finset.sum_const_zero, add_zero]
      rw [map_ofNat C 2]
      ring
    rw [hrew]
    exact (isSumSq_C_nonneg_ss (by norm_num)).mul (IsSquare.sq (X 1)).isSumSq
  have hw_sos : ∀ k : Fin 1, IsSumSq (B k - s₄ k * w k) := fun k ↦ by
    have hzero : B k - s₄ k * w k = 0 := by dsimp [B, s₄, w]; ring
    rw [hzero]
    exact IsSumSq.zero
  have hCert : IsCompatibleSOSCertificate sys V l s₁ B p pTop s₄ w ε₁ :=
    ⟨by norm_num [ε₁], hclf_sos, hcbf_sos, hw_sos, isSumSq_one_sub_half,
      fun _ ↦ (IsSquare.sq (X 1)).isSumSq⟩
  have heq : IsEquilibrium sys (rationalController s₁ p) 0 := by
    rw [isEquilibrium_iff_forall]
    intro i
    fin_cases i <;> simp [sys, s₁, p, polyEval_apply]
  refine ⟨sys, V, l, s₁, B, p, pTop, s₄, w, ε₁, hCert, isPosDefWrt_quartic,
    polyEval_quad_zero, fun _ hx ↦ polyEval_quad_ne_zero hx, heq, fun hSafe ↦ ?_⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hx₀_mem : x₀ ∈ multiBarrierSafeSet B := by
    rw [mem_multiBarrierSafeSet_iff]
    intro k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    have h0 : x₀ 0 = 2 := rfl
    have h1 : x₀ 1 = 0 := rfl
    simp [B, polyEval_apply, h0, h1]
  have hx₀_allow := hSafe.2 hx₀_mem 0
  have h0 : x₀ 0 = 2 := rfl
  have h1 : x₀ 1 = 0 := rfl
  simp only [w, polyEval_apply, map_sub, map_add, map_pow, eval_X, map_one, h0, h1] at hx₀_allow
  norm_num at hx₀_allow

/-- **Counterexample for Lemma 1**: the bivariate polynomial
`V(x₀, x₁) = (x₀² x₁ - x₀)² + x₁²` is strictly positive definite with respect to `0`
(`IsPosDefWrt (polyEval V) 0`), yet evaluates to `r⁻² → 0` along `(r, r⁻¹)` as `r → +∞`, and its
unit sublevel set `{x | polyEval V x ≤ 1}` is unbounded (not compact). Thus positive definiteness of
a polynomial `V` w.r.t. `x*` does not imply radial unboundedness in dimension `n ≥ 2`. -/
theorem counterexamplePoly_isPosDefWrt_not_radiallyUnbounded :
    let V : MvPolynomial (Fin 2) ℝ := (X 0 ^ 2 * X 1 - X 0) ^ 2 + X 1 ^ 2
    IsPosDefWrt (polyEval V) 0 ∧
    Tendsto (fun r : ℝ ↦ polyEval V (WithLp.toLp 2 ![r, r⁻¹])) atTop (𝓝 0) ∧
    ¬ IsCompact {x : EuclideanSpace ℝ (Fin 2) | polyEval V x ≤ 1} := by
  intro V
  have hV_eval : ∀ x : EuclideanSpace ℝ (Fin 2),
      polyEval V x = (x 0 ^ 2 * x 1 - x 0) ^ 2 + x 1 ^ 2 := fun x ↦ by
    simp [V, polyEval_apply]
  refine ⟨⟨by rw [hV_eval]; simp, fun x hx ↦ ?_⟩, ?_, ?_⟩
  · rw [hV_eval]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, hx1])
      simp [hx1, pow_two_pos_of_ne_zero hx0]
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero hx1)
  · have hev : ∀ᶠ r : ℝ in atTop,
        polyEval V (WithLp.toLp 2 ![r, r⁻¹]) = (r⁻¹) ^ 2 := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have hr0 : r ≠ 0 := by linarith
      rw [hV_eval]
      have h0 : (WithLp.toLp 2 (![r, r⁻¹] : Fin 2 → ℝ)) 0 = r := rfl
      have h1 : (WithLp.toLp 2 (![r, r⁻¹] : Fin 2 → ℝ)) 1 = r⁻¹ := rfl
      rw [h0, h1]
      have hcancel : r ^ 2 * r⁻¹ - r = 0 := by field_simp [hr0]; ring
      rw [hcancel]
      ring
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    have h0 : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa using h0.pow 2
  · intro hComp
    rw [isCompact_iff_isClosed_bounded] at hComp
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hComp.2
    let r : ℝ := max R 1 + 1
    have hr1 : 1 ≤ r := by dsimp [r]; linarith [le_max_right R 1]
    have hr0 : r ≠ 0 := by linarith
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, r⁻¹]
    have hx_mem : x ∈ {x : EuclideanSpace ℝ (Fin 2) | polyEval V x ≤ 1} := by
      simp only [Set.mem_ofPred_eq, hV_eval]
      have h0 : x 0 = r := rfl
      have h1 : x 1 = r⁻¹ := rfl
      rw [h0, h1]
      have hcancel : r ^ 2 * r⁻¹ - r = 0 := by field_simp [hr0]; ring
      rw [hcancel]
      have hinv : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
      nlinarith [inv_nonneg.mpr (zero_le_one.trans hr1)]
    have hnorm_ge : r ≤ ‖x‖ := by
      have h0 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
      simpa [x, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hr1)] using h0
    have hnorm_le := hR x hx_mem
    dsimp [r] at hnorm_ge
    linarith [le_max_left R 1]

end Witnesses

end Papers.arxiv_2305_01222
