module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Etl, Mauro Ballicchia, Mihail
   Nedjalkov, Josef Weinbub, "Wigner transport in linear electromagnetic fields",
   arXiv:2310.08376 (v1), https://arxiv.org/abs/2310.08376, DOI:
   https://doi.org/10.1088/1751-8121/ad29a8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08376.ResolventSeries
public import Papers.arxiv_2310_08376.LorentzFlow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Backward–Forward Observable Equivalence and Linear-Lorentz Specializations

This module formalizes the full simplex-integrated equivalence
`bwObservableResolventTerm = fwObservableResolventTerm` (`\label{An}` = `\label{Anfw}` across
Sections 2.3.3 and 2.4.3) and specializes the backward resolvent solution, observable expectation
reduction, and backward–forward duality theorems to `constantForcePhaseFlow` and the full 2D
linear-field Lorentz flow `linearLorentzPhaseFlow` of Clemens Etl, Mauro Ballicchia, Mihail
Nedjalkov, and Josef Weinbub, *Wigner transport in linear electromagnetic fields*
(`arXiv:2310.08376v1`).

## Main declarations

* `Papers.arxiv_2310_08376.integral_mul_comp_scatteredFlowEquiv`,
  `Papers.arxiv_2310_08376.integral_bwScatteredTrajectory_eq_fwScatteredTrajectory`,
  `Papers.arxiv_2310_08376.prod_wignerStencilAlpha_rev`,
  `Papers.arxiv_2310_08376.integral_bwObservablePathIntegrand_eq_fwObservablePathIntegrand`,
  `Papers.arxiv_2310_08376.bwObservablePhaseSpaceIntegral_eq_fwObservablePhaseSpaceIntegral`,
  `Papers.arxiv_2310_08376.fwObservablePhaseSpaceIntegral_eq_bwObservablePhaseSpaceIntegral`,
  `Papers.arxiv_2310_08376.bwObservableResolventTerm_eq_fwObservableResolventTerm`,
  `Papers.arxiv_2310_08376.wignerObservableExpectation_bwWignerResolvent_eq_tsum`,
  `Papers.arxiv_2310_08376.wignerObservableExpectation_tsum_eq_adjointObservableExpectation`
* `Papers.arxiv_2310_08376.continuous_constantForcePhaseFlow_uncurry`,
  `Papers.arxiv_2310_08376.constantForcePhaseFlow_tsum_bwWignerResolventTerm_solves_fredholm`,
  `Papers.arxiv_2310_08376.constantForcePhaseFlow_wignerObservableTerm_eq`,
  `Papers.arxiv_2310_08376.constantForcePhaseFlow_bwObservableResolventTerm_eq_fw`,
  `Papers.arxiv_2310_08376.linearLorentzPhaseFlow_tsum_bwWignerResolventTerm_solves_fredholm`,
  `Papers.arxiv_2310_08376.linearLorentzPhaseFlow_wignerObservableTerm_eq`,
  `Papers.arxiv_2310_08376.linearLorentzPhaseFlow_bwObservableResolventTerm_eq_fw`,
  `Papers.arxiv_2310_08376.linearLorentzPhaseFlow_wignerObservableExpectation_tsum_eq_adjoint`

## Source correspondence

* Section 2.3.3 vs. Section 2.4.3, lines 520–530 and 631–652 of
  `arXiv:2310.08376v1`.
* Section 1 & Section 2.1 (`linearLorentzForce2D`, Liouville theorem).

## Formalization notes

None — see `Papers/arxiv_2310_08376/README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2310_08376

section DualityHelpers

private lemma continuous_singleScatterEquiv_symm_dual {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) (i j : Fin 2 → ℤ) :
    Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      (singleScatterEquiv Φ ΔP ΔX q.1 i j).symm q.2) := by
  have hback : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow q.1 0 q.2) :=
    hflow.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hshift : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      (phaseShiftEquiv ΔP ΔX i j).symm (Φ.flow q.1 0 q.2)) := by
    refine Continuous.prodMk (continuous_pi fun a ↦ ?_) (continuous_pi fun a ↦ ?_)
    · have ha : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          (Φ.flow q.1 0 q.2).1 a) := (continuous_apply a).comp (continuous_fst.comp hback)
      refine (continuous_add.comp (ha.prodMk
        (continuous_const (y := (i a : ℝ) * (-ΔP))))).congr fun q ↦ ?_
      simp [phaseShiftEquiv_symm_apply, phaseShift1D_apply]
    · have ha : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          (Φ.flow q.1 0 q.2).2 a) := (continuous_apply a).comp (continuous_snd.comp hback)
      refine (continuous_add.comp (ha.prodMk
        (continuous_const (y := (j a : ℝ) * (-ΔX))))).congr fun q ↦ ?_
      simp [phaseShiftEquiv_symm_apply, phaseShift1D_apply]
  have hfin : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      Φ.flow 0 q.1 ((phaseShiftEquiv ΔP ΔX i j).symm (Φ.flow q.1 0 q.2))) :=
    hflow.comp (continuous_const.prodMk (continuous_fst.prodMk hshift))
  refine hfin.congr fun q ↦ (singleScatterEquiv_symm_apply Φ ΔP ΔX q.1 i j q.2).symm

private lemma continuous_bwScatterChainEquiv_symm_dual {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) :
    ∀ (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)),
      Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        (bwScatterChainEquiv Φ ΔP ΔX q.2 ij).symm q.1)
  | 0, _ => by
    refine continuous_fst.congr fun q ↦ ?_
    simp [bwScatterChainEquiv_zero]
  | k + 1, ij => by
    have hprev := continuous_bwScatterChainEquiv_symm_dual hflow ΔP ΔX k
      (fun j ↦ ij (Fin.castSucc j))
    have ht : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
        q.2 (Fin.last k)) :=
      (continuous_apply (Fin.last k)).comp continuous_snd
    have hstep : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
        (singleScatterEquiv Φ ΔP ΔX (q.2 (Fin.last k))
          (ij (Fin.last k)).1 (ij (Fin.last k)).2).symm q.1) :=
      (continuous_singleScatterEquiv_symm_dual hflow ΔP ΔX
        (ij (Fin.last k)).1 (ij (Fin.last k)).2).comp (ht.prodMk continuous_fst)
    refine (hprev.comp (hstep.prodMk (continuous_pi fun j ↦
      (continuous_apply (Fin.castSucc j)).comp continuous_snd))).congr fun q ↦ ?_
    dsimp only [Function.comp_def]
    rw [bwScatterChainEquiv_succ, Equiv.symm_trans_apply]

private lemma continuous_scatteredFlowEquiv_symm_dual {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX T : ℝ) (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      (scatteredFlowEquiv Φ ΔP ΔX T q.2 ij).symm q.1) := by
  have hchain := continuous_bwScatterChainEquiv_symm_dual hflow ΔP ΔX n ij
  have hfin : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      Φ.flow T 0 ((bwScatterChainEquiv Φ ΔP ΔX q.2 ij).symm q.1)) :=
    hflow.comp (continuous_const.prodMk (continuous_const.prodMk hchain))
  refine hfin.congr fun q ↦ ?_
  rw [scatteredFlowEquiv_def, Equiv.symm_trans_apply, Φ.flowEquiv_symm_apply]

private lemma continuous_fwObsPhaseSpaceSurrogate_dual {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX γ T : ℝ) {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hfw₀_int : Integrable fw₀ volume)
    {C : ℝ} (hA_bd : ∀ z, |A z T| ≤ C) (n : ℕ) :
    Continuous (fun s : Fin n → ℝ ↦
      γ ^ n * Real.exp (-γ * T) *
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            ∫ z₀, fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ s (Fin.rev l))
              (fun l ↦ ij (Fin.rev l))).symm z₀) T) := by
  refine continuous_const.mul (continuous_finsetSum _ fun ij _ ↦ continuous_const.mul ?_)
  have hrev_cont : Continuous (fun s : Fin n → ℝ ↦ fun l : Fin n ↦ s (Fin.rev l)) :=
    continuous_pi fun l ↦ continuous_apply (Fin.rev l)
  have hmap_cont : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ q.2 (Fin.rev l))
        (fun l ↦ ij (Fin.rev l))).symm q.1) T) :=
    hA_cont.comp ((continuous_scatteredFlowEquiv_symm_dual hflow ΔP ΔX T n
      (fun l ↦ ij (Fin.rev l))).comp (continuous_fst.prodMk (hrev_cont.comp continuous_snd)))
  refine continuous_of_dominated (bound := fun z₀ ↦ max C 0 * ‖fw₀ z₀‖)
    (fun s ↦ ?_) (fun s ↦ Filter.Eventually.of_forall fun z₀ ↦ ?_)
    (hfw₀_int.norm.const_mul (max C 0)) (Filter.Eventually.of_forall fun z₀ ↦ ?_)
  · exact (hfw₀_int.aestronglyMeasurable.mul
      (hmap_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
  · rw [Real.norm_eq_abs, abs_mul, mul_comm |fw₀ z₀|]
    exact mul_le_mul ((hA_bd _).trans (le_max_left C 0)) le_rfl (abs_nonneg _) (le_max_right C 0)
  · exact continuous_const.mul (hmap_cont.comp (continuous_const.prodMk continuous_id))

private lemma iteratedBwTimeIntegralFrom_eq_of_strictAnti_dual :
    ∀ (k : ℕ) {f g : (Fin k → ℝ) → ℝ} {a b : ℝ}, a ≤ b →
      (∀ t ∈ bwSimplex k a b, f t = g t) →
      iteratedBwTimeIntegralFrom k a b f = iteratedBwTimeIntegralFrom k a b g
  | 0, _, _, _, _, _, h => by
    rw [iteratedBwTimeIntegralFrom_zero, iteratedBwTimeIntegralFrom_zero]
    exact h Fin.elim0 (mem_bwSimplex_iff.mpr ⟨fun k ↦ Fin.elim0 k, fun i ↦ Fin.elim0 i⟩)
  | m + 1, f, g, a, b, hab, h => by
    rw [iteratedBwTimeIntegralFrom_succ, iteratedBwTimeIntegralFrom_succ,
      intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t₁ ht₁ ↦ ?_
    refine iteratedBwTimeIntegralFrom_eq_of_strictAnti_dual m (f := fun τ ↦ f (Fin.cons t₁ τ))
      (g := fun τ ↦ g (Fin.cons t₁ τ)) ht₁.1.le fun τ hτ ↦ ?_
    have hmem := mem_bwSimplex_iff.mp hτ
    refine h (Fin.cons t₁ τ) (mem_bwSimplex_iff.mpr ⟨fun k ↦ ?_, fun i j hij ↦ ?_⟩)
    · cases k using Fin.cases with
      | zero => exact ht₁
      | succ l => exact ⟨(hmem.1 l).1, (hmem.1 l).2.trans ht₁.2⟩
    · refine Fin.cases (fun j' h' ↦ ?_) (fun i' j' h' ↦ ?_) i j hij
      · cases j' using Fin.cases with
        | zero => exact (lt_irrefl 0 h').elim
        | succ l => simpa using (hmem.1 l).2
      · cases j' using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ h').elim
        | succ l => simpa using hmem.2 (Fin.succ_lt_succ_iff.mp h')

private lemma iteratedFwTimeIntegralFrom_eq_of_strictMono_dual :
    ∀ (k : ℕ) {f g : (Fin k → ℝ) → ℝ} {a b : ℝ}, a ≤ b →
      (∀ s ∈ fwSimplex k a b, f s = g s) →
      iteratedFwTimeIntegralFrom k a b f = iteratedFwTimeIntegralFrom k a b g
  | 0, _, _, _, _, _, h => by
    rw [iteratedFwTimeIntegralFrom_zero, iteratedFwTimeIntegralFrom_zero]
    exact h Fin.elim0 (mem_fwSimplex_iff.mpr ⟨fun k ↦ Fin.elim0 k, fun i ↦ Fin.elim0 i⟩)
  | m + 1, f, g, a, b, hab, h => by
    rw [iteratedFwTimeIntegralFrom_succ, iteratedFwTimeIntegralFrom_succ,
      intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s₁ hs₁ ↦ ?_
    refine iteratedFwTimeIntegralFrom_eq_of_strictMono_dual m (f := fun σ ↦ f (Fin.cons s₁ σ))
      (g := fun σ ↦ g (Fin.cons s₁ σ)) hs₁.2.le fun σ hσ ↦ ?_
    have hmem := mem_fwSimplex_iff.mp hσ
    refine h (Fin.cons s₁ σ) (mem_fwSimplex_iff.mpr ⟨fun k ↦ ?_, fun i j hij ↦ ?_⟩)
    · cases k using Fin.cases with
      | zero => exact hs₁
      | succ l => exact ⟨hs₁.1.trans (hmem.1 l).1, (hmem.1 l).2⟩
    · refine Fin.cases (fun j' h' ↦ ?_) (fun i' j' h' ↦ ?_) i j hij
      · cases j' using Fin.cases with
        | zero => exact (lt_irrefl 0 h').elim
        | succ l => simpa using (hmem.1 l).1
      · cases j' using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ h').elim
        | succ l => simpa using hmem.2 (Fin.succ_lt_succ_iff.mp h')

private lemma piCongrLeft_rev_apply {α : Type*} {n : ℕ} (f : Fin n → α) (k : Fin n) :
    Equiv.piCongrLeft (fun _ : Fin n ↦ α) Fin.revPerm f k = f (Fin.rev k) := by
  simpa [Fin.revPerm] using
    Equiv.piCongrLeft_apply_apply (fun _ : Fin n ↦ α) Fin.revPerm f (Fin.rev k)

end DualityHelpers

/-! ### Backward–forward observable equivalence (`\label{An}` = `\label{Anfw}`) -/

section BackwardForwardDuality

variable {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}

/-- Change of variables under `scatteredFlowEquiv` for products
`f z * g (scatteredFlowEquiv ... z)`. -/
theorem integral_mul_comp_scatteredFlowEquiv {n : ℕ} {Φ : NewtonianPhaseFlow m F}
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX T : ℝ)
    (t : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ))
    (f g : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) :
    (∫ z, f z * g (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) =
      ∫ z₀, f ((scatteredFlowEquiv Φ ΔP ΔX T t ij).symm z₀) * g z₀ := by
  have hpoint :
      (fun z ↦ f z * g (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) =
        fun z ↦ f ((scatteredFlowEquiv Φ ΔP ΔX T t ij).symm
            (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) *
          g (scatteredFlowEquiv Φ ΔP ΔX T t ij z) := by
    ext z; rw [Equiv.symm_apply_apply]
  rw [hpoint]
  exact integral_comp_scatteredFlowEquiv hΦ ΔP ΔX T t ij
    (fun z₀ ↦ f ((scatteredFlowEquiv Φ ΔP ΔX T t ij).symm z₀) * g z₀)

/-- Duality between the backward phase-space integral along time-reversed `t = s ∘ Fin.rev` and
the forward phase-space integral along `s ∈ fwSimplex n 0 T`. -/
theorem integral_bwScatteredTrajectory_eq_fwScatteredTrajectory {n : ℕ}
    {Φ : NewtonianPhaseFlow m F} (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    {s : Fin n → ℝ} (hs : s ∈ fwSimplex n 0 T)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    (∫ z, A z T * fw₀ (bwScatteredTrajectory Φ ΔP ΔX T z
        (fun k ↦ s (Fin.rev k)) (fun k ↦ ij (Fin.rev k)) 0)) =
      ∫ z₀, fw₀ z₀ * A (fwScatteredTrajectory Φ ΔP ΔX z₀ s ij T) T := by
  have hmem := mem_fwSimplex_iff.mp hs
  have hanti : StrictAnti (fun k : Fin n ↦ s (Fin.rev k)) :=
    fun _ _ h ↦ hmem.2 (Fin.rev_lt_rev.mpr h)
  have h0 : ∀ k : Fin n, 0 ≤ s (Fin.rev k) := fun k ↦ (hmem.1 (Fin.rev k)).1.le
  have hT' : ∀ k : Fin n, s (Fin.rev k) < T := fun k ↦ (hmem.1 (Fin.rev k)).2
  have hbw : ∀ z, bwScatteredTrajectory Φ ΔP ΔX T z
        (fun k ↦ s (Fin.rev k)) (fun k ↦ ij (Fin.rev k)) 0 =
      scatteredFlowEquiv Φ ΔP ΔX T (fun k ↦ s (Fin.rev k)) (fun k ↦ ij (Fin.rev k)) z :=
    fun z ↦ bwScatteredTrajectory_zero_eq_scatteredFlowEquiv Φ ΔP ΔX T z hanti h0 _
  simp_rw [hbw]
  rw [integral_mul_comp_scatteredFlowEquiv hΦ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z₀ ↦ ?_)
  have hfw := fwScatteredTrajectory_horizon_eq_scatteredFlowEquiv_symm Φ ΔP ΔX T z₀
    hanti hT' (fun k ↦ ij (Fin.rev k))
  simp only [Fin.rev_rev] at hfw
  dsimp only
  have hfw' : fwScatteredTrajectory Φ ΔP ΔX z₀ s ij T =
      (scatteredFlowEquiv Φ ΔP ΔX T (fun k ↦ s (Fin.rev k))
        (fun k ↦ ij (Fin.rev k))).symm z₀ := hfw
  rw [← hfw', mul_comm]

/-- Reversing the stencil index tuple leaves `∏ k, wignerStencilAlpha (ij k).1 (ij k).2`
invariant. -/
theorem prod_wignerStencilAlpha_rev (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    (∏ k : Fin n, wignerStencilAlpha (ij (Fin.rev k)).1 (ij (Fin.rev k)).2) =
      ∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2 :=
  Equiv.prod_comp Fin.revPerm (fun k ↦ wignerStencilAlpha (ij k).1 (ij k).2)

/-- Single-path phase-space equivalence between `bwObservablePathIntegrand` at reversed time and
`fwObservablePathIntegrand` at forward time. -/
theorem integral_bwObservablePathIntegrand_eq_fwObservablePathIntegrand {n : ℕ}
    {Φ : NewtonianPhaseFlow m F} (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    {s : Fin n → ℝ} (hs : s ∈ fwSimplex n 0 T)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    (∫ z, bwObservablePathIntegrand Φ ΔP ΔX γ T A fw₀ n z
        (fun k ↦ s (Fin.rev k)) (fun k ↦ ij (Fin.rev k))) =
      ∫ z₀, fwObservablePathIntegrand Φ ΔP ΔX γ T A fw₀ n z₀ s ij := by
  have hbw_eq :
      (fun z ↦ bwObservablePathIntegrand Φ ΔP ΔX γ T A fw₀ n z
          (fun k ↦ s (Fin.rev k)) (fun k ↦ ij (Fin.rev k))) =
        fun z ↦ (γ ^ n * Real.exp (-γ * T) *
          ∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            (A z T * fw₀ (bwScatteredTrajectory Φ ΔP ΔX T z
              (fun k ↦ s (Fin.rev k)) (fun k ↦ ij (Fin.rev k)) 0)) := by
    ext z
    rw [bwObservablePathIntegrand_def, prod_wignerStencilAlpha_rev, show -T * γ = -γ * T by ring]
    ring
  have hfw_eq :
      (fun z₀ ↦ fwObservablePathIntegrand Φ ΔP ΔX γ T A fw₀ n z₀ s ij) =
        fun z₀ ↦ (γ ^ n * Real.exp (-γ * T) *
          ∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            (fw₀ z₀ * A (fwScatteredTrajectory Φ ΔP ΔX z₀ s ij T) T) := by
    ext z₀
    rw [fwObservablePathIntegrand_def]
    ring
  rw [hbw_eq, hfw_eq, integral_const_mul, integral_const_mul,
    integral_bwScatteredTrajectory_eq_fwScatteredTrajectory hΦ ΔP ΔX T A fw₀ hs ij]

/-- Phase-space sum-integral equivalence `\label{An}` vs `\label{Anfw}`: for `s ∈ fwSimplex n 0 T`,
evaluating `bwObservablePhaseSpaceIntegral` at `fun k ↦ s (Fin.rev k)` equals
`fwObservablePhaseSpaceIntegral` at `s`. -/
theorem bwObservablePhaseSpaceIntegral_eq_fwObservablePhaseSpaceIntegral {n : ℕ}
    {Φ : NewtonianPhaseFlow m F} (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    {s : Fin n → ℝ} (hs : s ∈ fwSimplex n 0 T) :
    bwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ n (fun k ↦ s (Fin.rev k)) =
      fwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ n s := by
  rw [bwObservablePhaseSpaceIntegral_def, fwObservablePhaseSpaceIntegral_def,
    show -T * γ = -γ * T by ring]
  congr 1
  let revIJ := Equiv.piCongrLeft (fun _ : Fin n ↦ (Fin 2 → ℤ) × (Fin 2 → ℤ)) Fin.revPerm
  refine Finset.sum_equiv revIJ (fun ij ↦ ?_) (fun ij _ ↦ ?_)
  · simp only [revIJ, Fintype.mem_piFinset, piCongrLeft_rev_apply]
    constructor <;> intro h k <;> simpa using h (Fin.rev k)
  · have heq_ij : (fun k : Fin n ↦ revIJ ij (Fin.rev k)) = ij := by
      ext k <;> simp [revIJ, piCongrLeft_rev_apply]
    have hprod :
        (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) =
          ∏ k : Fin n, wignerStencilAlpha (revIJ ij k).1 (revIJ ij k).2 := by
      have hp := prod_wignerStencilAlpha_rev n (revIJ ij)
      simpa only [revIJ, piCongrLeft_rev_apply, Fin.rev_rev] using hp
    have hint := integral_bwScatteredTrajectory_eq_fwScatteredTrajectory hΦ ΔP ΔX T A fw₀ hs
      (revIJ ij)
    rw [heq_ij] at hint
    rw [hint, hprod]

/-- Reverse direction of `bwObservablePhaseSpaceIntegral_eq_fwObservablePhaseSpaceIntegral`:
for `t ∈ bwSimplex n 0 T`, `fwObservablePhaseSpaceIntegral` at `fun k ↦ t (Fin.rev k)` equals
`bwObservablePhaseSpaceIntegral` at `t`. -/
theorem fwObservablePhaseSpaceIntegral_eq_bwObservablePhaseSpaceIntegral {n : ℕ}
    {Φ : NewtonianPhaseFlow m F} (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    {t : Fin n → ℝ} (ht : t ∈ bwSimplex n 0 T) :
    fwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ n (fun k ↦ t (Fin.rev k)) =
      bwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ n t := by
  have hmem := mem_bwSimplex_iff.mp ht
  have hs : (fun k ↦ t (Fin.rev k)) ∈ fwSimplex n 0 T :=
    mem_fwSimplex_iff.mpr ⟨fun k ↦ hmem.1 (Fin.rev k),
      fun _ _ h ↦ hmem.2 (Fin.rev_lt_rev.mpr h)⟩
  have h := bwObservablePhaseSpaceIntegral_eq_fwObservablePhaseSpaceIntegral hΦ ΔP ΔX γ T A fw₀ hs
  simpa [Fin.rev_rev] using h.symm

/-- **Full Backward–Forward Equivalence Theorem** (`\label{An}` = `\label{Anfw}`, Sections 2.3.3
and 2.4.3): for `0 ≤ T`, jointly continuous volume-preserving `Φ`, `L¹` initial Wigner function
`fw₀`, and bounded continuous observable `A (·) T`, the `n`-th backward and forward
simplex-integrated observable resolvent terms agree identically. -/
theorem bwObservableResolventTerm_eq_fwObservableResolventTerm {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous
      (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX γ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hfw₀_int : Integrable fw₀ volume)
    {C : ℝ} (hA_bd : ∀ z, |A z T| ≤ C) (n : ℕ) :
    bwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n =
      fwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n := by
  let S_bw : (Fin n → ℝ) → ℝ := fun t ↦
    γ ^ n * Real.exp (-T * γ) *
      ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
          ∫ z₀, fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T t ij).symm z₀) T
  let S_fw : (Fin n → ℝ) → ℝ := fun s ↦
    γ ^ n * Real.exp (-γ * T) *
      ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
          ∫ z₀, fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ s (Fin.rev l))
            (fun l ↦ ij (Fin.rev l))).symm z₀) T
  have hS_bw_cont : Continuous S_bw := by
    refine continuous_const.mul (continuous_finsetSum _ fun ij _ ↦ continuous_const.mul ?_)
    have hmap : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        A ((scatteredFlowEquiv Φ ΔP ΔX T q.2 ij).symm q.1) T) :=
      hA_cont.comp (continuous_scatteredFlowEquiv_symm_dual hflow ΔP ΔX T n ij)
    refine continuous_of_dominated (bound := fun z₀ ↦ max C 0 * ‖fw₀ z₀‖)
      (fun t ↦ (hfw₀_int.aestronglyMeasurable.mul
        (hmap.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable))
      (fun t ↦ Filter.Eventually.of_forall fun z₀ ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm |fw₀ z₀|]
        exact mul_le_mul ((hA_bd _).trans (le_max_left C 0)) le_rfl (abs_nonneg _)
          (le_max_right C 0))
      (hfw₀_int.norm.const_mul (max C 0))
      (Filter.Eventually.of_forall fun z₀ ↦ continuous_const.mul
        (hmap.comp (continuous_const.prodMk continuous_id)))
  have hS_fw_cont : Continuous S_fw :=
    continuous_fwObsPhaseSpaceSurrogate_dual hflow ΔP ΔX γ T hA_cont hfw₀_int hA_bd n
  have hbw_sur : ∀ t ∈ bwSimplex n 0 T,
      bwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ n t = S_bw t := fun t ht ↦ by
    have hmem := mem_bwSimplex_iff.mp ht
    rw [bwObservablePhaseSpaceIntegral_def]
    congr 1
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    congr 1
    have hpt : (fun z ↦ A z T * fw₀ (bwScatteredTrajectory Φ ΔP ΔX T z t ij 0)) =
        fun z ↦ fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z) *
          A ((scatteredFlowEquiv Φ ΔP ΔX T t ij).symm
            (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) T := by
      ext z
      rw [Equiv.symm_apply_apply,
        bwScatteredTrajectory_zero_eq_scatteredFlowEquiv Φ ΔP ΔX T z hmem.2
          (fun k ↦ (hmem.1 k).1.le) ij,
        mul_comm]
    rw [hpt]
    exact integral_comp_scatteredFlowEquiv hΦ ΔP ΔX T t ij
      (fun z₀ ↦ fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T t ij).symm z₀) T)
  have hfw_sur : ∀ s ∈ fwSimplex n 0 T,
      S_fw s = fwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ n s := fun s hs ↦ by
    have hmem := mem_fwSimplex_iff.mp hs
    have hanti : StrictAnti (fun l : Fin n ↦ s (Fin.rev l)) :=
      fun _ _ h ↦ hmem.2 (Fin.rev_lt_rev.mpr h)
    have hT' : ∀ l : Fin n, s (Fin.rev l) < T := fun l ↦ (hmem.1 (Fin.rev l)).2
    dsimp only [S_fw]
    rw [fwObservablePhaseSpaceIntegral_def]
    congr 1
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z₀ ↦ ?_)
    have hinv := fwScatteredTrajectory_horizon_eq_scatteredFlowEquiv_symm Φ ΔP ΔX T z₀
      hanti hT' (fun l ↦ ij (Fin.rev l))
    simpa [Fin.rev_rev] using congrArg (fun u ↦ fw₀ z₀ * A u T) hinv.symm
  have hrev_sur : ∀ s : Fin n → ℝ, S_bw (fun k ↦ s (Fin.rev k)) = S_fw s := fun s ↦ by
    dsimp only [S_bw, S_fw]
    rw [show -T * γ = -γ * T by ring]
    congr 1
    let revIJ := Equiv.piCongrLeft (fun _ : Fin n ↦ (Fin 2 → ℤ) × (Fin 2 → ℤ)) Fin.revPerm
    refine Finset.sum_equiv revIJ (fun ij ↦ ?_) (fun ij _ ↦ ?_)
    · simp only [revIJ, Fintype.mem_piFinset, piCongrLeft_rev_apply]
      constructor <;> intro h k <;> simpa using h (Fin.rev k)
    · have hprod :
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) =
            ∏ l : Fin n, wignerStencilAlpha (revIJ ij l).1 (revIJ ij l).2 := by
        have hp := prod_wignerStencilAlpha_rev n (revIJ ij)
        simpa only [revIJ, piCongrLeft_rev_apply, Fin.rev_rev] using hp
      have hsub : (fun l : Fin n ↦ (revIJ ij) l) = fun l ↦ ij (Fin.rev l) := by
        ext l <;> simp [revIJ, piCongrLeft_rev_apply]
      have hsub2 : (fun l : Fin n ↦ (revIJ ij) (Fin.rev l)) = ij := by
        ext l <;> simp [revIJ, piCongrLeft_rev_apply]
      rw [hprod]
      congr 2
      ext z₀
      simp only [hsub2]
  calc
    bwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n
      = iteratedBwTimeIntegralFrom n 0 T
          (bwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ n) := by
          rw [bwObservableResolventTerm_def, iteratedBwTimeIntegral_def]
    _ = iteratedBwTimeIntegralFrom n 0 T S_bw :=
        iteratedBwTimeIntegralFrom_eq_of_strictAnti_dual n hT hbw_sur
    _ = ∫ t in bwSimplex n 0 T, S_bw t :=
        (setIntegral_bwSimplex_eq_iteratedBwTimeIntegralFrom n hT S_bw hS_bw_cont).symm
    _ = ∫ s in fwSimplex n 0 T, S_bw (fun k ↦ s (Fin.rev k)) :=
        setIntegral_bwSimplex_eq_fwSimplex_rev n 0 T S_bw
    _ = ∫ s in fwSimplex n 0 T, S_fw s := by
        refine setIntegral_congr_fun (measurableSet_fwSimplex n 0 T) fun s _ ↦ hrev_sur s
    _ = iteratedFwTimeIntegralFrom n 0 T S_fw :=
        setIntegral_fwSimplex_eq_iteratedFwTimeIntegralFrom n hT S_fw hS_fw_cont
    _ = fwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n := by
        rw [fwObservableResolventTerm_def, iteratedFwTimeIntegral_def]
        exact iteratedFwTimeIntegralFrom_eq_of_strictMono_dual n hT hfw_sur

private lemma continuous_singleScatterEquiv_fwd_dual {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) (i j : Fin 2 → ℤ) :
    Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      singleScatterEquiv Φ ΔP ΔX q.1 i j q.2) := by
  have hback : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow q.1 0 q.2) :=
    hflow.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hshift : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      phaseShiftEquiv ΔP ΔX i j (Φ.flow q.1 0 q.2)) := by
    refine Continuous.prodMk (continuous_pi fun a ↦ ?_) (continuous_pi fun a ↦ ?_)
    · have ha : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          (Φ.flow q.1 0 q.2).1 a) := (continuous_apply a).comp (continuous_fst.comp hback)
      refine (continuous_add.comp (ha.prodMk
        (continuous_const (y := (i a : ℝ) * ΔP)))).congr fun q ↦ ?_
      simp [phaseShiftEquiv_apply, phaseShift1D_apply]
    · have ha : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          (Φ.flow q.1 0 q.2).2 a) := (continuous_apply a).comp (continuous_snd.comp hback)
      refine (continuous_add.comp (ha.prodMk
        (continuous_const (y := (j a : ℝ) * ΔX)))).congr fun q ↦ ?_
      simp [phaseShiftEquiv_apply, phaseShift1D_apply]
  have hfin : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      Φ.flow 0 q.1 (phaseShiftEquiv ΔP ΔX i j (Φ.flow q.1 0 q.2))) :=
    hflow.comp (continuous_const.prodMk (continuous_fst.prodMk hshift))
  refine hfin.congr fun q ↦ (singleScatterEquiv_apply Φ ΔP ΔX q.1 i j q.2).symm

private lemma continuous_bwScatterChainEquiv_fwd_dual {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) :
    ∀ (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)),
      Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        bwScatterChainEquiv Φ ΔP ΔX q.2 ij q.1)
  | 0, _ => by
    refine continuous_fst.congr fun q ↦ ?_
    simp [bwScatterChainEquiv_zero]
  | k + 1, ij => by
    have hprev := continuous_bwScatterChainEquiv_fwd_dual hflow ΔP ΔX k
      (fun j ↦ ij (Fin.castSucc j))
    have hprev' : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
        bwScatterChainEquiv Φ ΔP ΔX (fun j : Fin k ↦ q.2 (Fin.castSucc j))
          (fun j : Fin k ↦ ij (Fin.castSucc j)) q.1) :=
      hprev.comp (continuous_fst.prodMk (continuous_pi fun j ↦
        (continuous_apply (Fin.castSucc j)).comp continuous_snd))
    have htime : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
        q.2 (Fin.last k)) :=
      (continuous_apply (Fin.last k)).comp continuous_snd
    have hcomp := (continuous_singleScatterEquiv_fwd_dual hflow ΔP ΔX
      (ij (Fin.last k)).1 (ij (Fin.last k)).2).comp (htime.prodMk hprev')
    refine hcomp.congr fun q ↦ ?_
    simp [bwScatterChainEquiv_succ]

private lemma continuous_scatteredFlowEquiv_fwd_dual {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX T : ℝ) (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      scatteredFlowEquiv Φ ΔP ΔX T q.2 ij q.1) := by
  have hinit : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      Φ.flow 0 T q.1) :=
    hflow.comp (continuous_const.prodMk (continuous_const.prodMk continuous_fst))
  have hcomp := (continuous_bwScatterChainEquiv_fwd_dual hflow ΔP ΔX n ij).comp
    (hinit.prodMk continuous_snd)
  refine hcomp.congr fun q ↦ ?_
  dsimp only [Function.comp_def]
  rw [scatteredFlowEquiv_def, Equiv.trans_apply, Φ.flowEquiv_apply]

/-- **Concrete Backward Liouville–Neumann Expectation Series**: integrating the summed backward
Wigner resolvent
series `f_w(z, T) = ∑' n, f_n(z, T)` against a bounded continuous observable `A (·) T` equals
`∑' n, bwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n`. -/
theorem wignerObservableExpectation_bwWignerResolvent_eq_tsum {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX : ℝ) {γ T C : ℝ}
    (hγ : 0 ≤ γ) (hT : 0 ≤ T)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hfw₀_cont : Continuous fw₀)
    (hfw₀_int : Integrable fw₀ volume) (hA_bd : ∀ z, |A z T| ≤ C) :
    wignerObservableExpectation
        (fun z t ↦ ∑' n : ℕ, bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z t) A T =
      ∑' n : ℕ, bwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n := by
  have hint_and_bound : ∀ n : ℕ,
      Integrable (fun z ↦ bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z T * A z T) volume ∧
        (∫ z, ‖bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z T * A z T‖) ≤
          ((41 * γ * T) ^ n / (n.factorial : ℝ)) *
            (Real.exp (-γ * T) * C * ∫ z₀, ‖fw₀ z₀‖) := fun n ↦ by
    let μ_t : Measure (Fin n → ℝ) := volume.restrict (bwSimplex n 0 T)
    let S_fw : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → (Fin n → ℝ) → ℝ := fun z t ↦
      γ ^ n * Real.exp (-γ * T) *
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)
    let G : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) → ℝ := fun q ↦ S_fw q.1 q.2 * A q.1 T
    have hS_fw_cont : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        S_fw q.1 q.2) := by
      refine continuous_const.mul (continuous_finsetSum _ fun ij _ ↦ continuous_const.mul ?_)
      exact hfw₀_cont.comp (continuous_scatteredFlowEquiv_fwd_dual hflow ΔP ΔX T n ij)
    have hG_cont : Continuous G := hS_fw_cont.mul (hA_cont.comp continuous_fst)
    have hbw_eq : ∀ z, bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z T * A z T =
        ∫ t, G (z, t) ∂μ_t := fun z ↦ by
      have hcont_t : Continuous (fun t ↦ S_fw z t) :=
        hS_fw_cont.comp (continuous_const.prodMk continuous_id)
      rw [bwWignerResolventTerm_def, iteratedBwTimeIntegral_def]
      have hsur : iteratedBwTimeIntegralFrom n 0 T
            (fun τ ↦ bwWignerResolventTimeIntegrand Φ ΔP ΔX γ fw₀ n z T τ) =
          iteratedBwTimeIntegralFrom n 0 T (S_fw z) :=
        iteratedBwTimeIntegralFrom_eq_of_strictAnti_dual n hT fun t ht ↦ by
          rw [bwWignerResolventTimeIntegrand_def]
          dsimp only [S_fw]
          congr 1
          refine Finset.sum_congr rfl fun ij _ ↦ ?_
          have hmem := mem_bwSimplex_iff.mp ht
          rw [bwScatteredTrajectory_zero_eq_scatteredFlowEquiv Φ ΔP ΔX T z hmem.2
            (fun k ↦ (hmem.1 k).1.le) ij]
      rw [hsur, ← setIntegral_bwSimplex_eq_iteratedBwTimeIntegralFrom n hT _ hcont_t,
        ← integral_mul_const]
    have hmp_comp : ∀ (t : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)),
        Integrable (fun z ↦ fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)) volume ∧
          (∫ z, ‖fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)‖) = ∫ z₀, ‖fw₀ z₀‖ := fun t ij ↦ by
      let e : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ≃ᵐ ((Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
        { toEquiv := scatteredFlowEquiv Φ ΔP ΔX T t ij
          measurable_toFun := (measurePreserving_scatteredFlowEquiv hΦ ΔP ΔX T t ij).measurable
          measurable_invFun :=
            (measurePreserving_scatteredFlowEquiv_symm hΦ ΔP ΔX T t ij).measurable }
      have hmp := measurePreserving_scatteredFlowEquiv hΦ ΔP ΔX T t ij
      exact ⟨(hmp.integrable_comp_emb e.measurableEmbedding).mpr hfw₀_int,
        hmp.integral_comp e.measurableEmbedding (fun z₀ ↦ ‖fw₀ z₀‖)⟩
    have hG_slice_bound : ∀ t : Fin n → ℝ,
        Integrable (fun z ↦ G (z, t)) volume ∧
          (∫ z, ‖G (z, t)‖) ≤
            γ ^ n * Real.exp (-γ * T) * (41 : ℝ) ^ n * C * ∫ z₀, ‖fw₀ z₀‖ := fun t ↦ by
      have hpt : ∀ z, ‖G (z, t)‖ ≤ γ ^ n * Real.exp (-γ * T) * C *
          ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
            |∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2| *
              ‖fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)‖ := fun z ↦ by
        rw [Real.norm_eq_abs]
        dsimp only [G, S_fw]
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hγ n),
          abs_of_pos (Real.exp_pos _)]
        have hsum_le : |∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
              (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
                fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)| ≤
            ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
              |∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2| *
                ‖fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun ij _ ↦ ?_
          rw [abs_mul, Real.norm_eq_abs]
        calc
          γ ^ n * Real.exp (-γ * T) *
              |∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
                (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
                  fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)| * |A z T|
            ≤ γ ^ n * Real.exp (-γ * T) *
                (∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
                  |∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2| *
                    ‖fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)‖) * C := by
                gcongr
                exact hA_bd z
          _ = γ ^ n * Real.exp (-γ * T) * C *
                ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
                  |∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2| *
                    ‖fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)‖ := by ring
      have hdom_int : Integrable (fun z ↦ γ ^ n * Real.exp (-γ * T) * C *
          ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
            |∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2| *
              ‖fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)‖) volume := by
        refine (integrable_finsetSum _ fun ij _ ↦ ?_).const_mul _
        exact (hmp_comp t ij).1.norm.const_mul _
      have hslice_int : Integrable (fun z ↦ G (z, t)) volume :=
        hdom_int.mono' (hG_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
          (Filter.Eventually.of_forall hpt)
      refine ⟨hslice_int, ?_⟩
      calc
        ∫ z, ‖G (z, t)‖
          ≤ ∫ z, γ ^ n * Real.exp (-γ * T) * C *
              ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
                |∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2| *
                  ‖fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)‖ :=
            integral_mono hslice_int.norm hdom_int hpt
        _ = γ ^ n * Real.exp (-γ * T) * C *
              ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
                |∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2| *
                  ∫ z, ‖fw₀ (scatteredFlowEquiv Φ ΔP ΔX T t ij z)‖ := by
            rw [integral_const_mul,
              integral_finsetSum _ fun ij _ ↦ (hmp_comp t ij).1.norm.const_mul _]
            congr 1
            exact Finset.sum_congr rfl fun ij _ ↦ integral_const_mul _ _
        _ = γ ^ n * Real.exp (-γ * T) * C *
              (∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
                |∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2|) *
                ∫ z₀, ‖fw₀ z₀‖ := by
            simp_rw [(hmp_comp t _).2, ← Finset.sum_mul]
            ring
        _ = γ ^ n * Real.exp (-γ * T) * (41 : ℝ) ^ n * C * ∫ z₀, ‖fw₀ z₀‖ := by
            have hsum_abs_prod :
                ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
                    |∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2| = (41 : ℝ) ^ n := by
              have h : (∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
                  ∏ k : Fin n, |wignerStencilAlpha (ij k).1 (ij k).2|) =
                  ∏ _ : Fin n, ∑ pq ∈ stencilPairs, |wignerStencilAlpha pq.1 pq.2| :=
                (Finset.prod_univ_sum (fun _ : Fin n ↦ stencilPairs)
                  (fun (_ : Fin n) (pq : (Fin 2 → ℤ) × (Fin 2 → ℤ)) ↦
                    |wignerStencilAlpha pq.1 pq.2|)).symm
              simp only [Finset.abs_prod, h, sum_abs_wignerStencilAlpha, Finset.prod_const,
                Finset.card_univ, Fintype.card_fin]
            rw [hsum_abs_prod]; ring
    have : IsFiniteMeasure μ_t := ⟨by simp [μ_t, volume_bwSimplex_lt_top]⟩
    have hG_int : Integrable G (volume.prod μ_t) := by
      rw [integrable_prod_iff' hG_cont.aestronglyMeasurable]
      refine ⟨Filter.Eventually.of_forall fun t ↦ (hG_slice_bound t).1, ?_⟩
      let B : ℝ := γ ^ n * Real.exp (-γ * T) * (41 : ℝ) ^ n * C * ∫ z₀, ‖fw₀ z₀‖
      exact Integrable.of_mem_Icc (-B) B
        hG_cont.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable.aemeasurable
        (Filter.Eventually.of_forall fun t ↦ by
          have h0 : 0 ≤ ∫ z, ‖G (z, t)‖ := integral_nonneg fun _ ↦ norm_nonneg _
          have hb := (hG_slice_bound t).2
          exact ⟨by linarith, hb⟩)
    have hprod_int : Integrable (fun z ↦ bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z T * A z T)
        volume :=
      hG_int.integral_prod_left.congr (Filter.Eventually.of_forall fun z ↦ (hbw_eq z).symm)
    refine ⟨hprod_int, ?_⟩
    have hvol_simp : ∫ _ in bwSimplex n 0 T,
        (γ ^ n * Real.exp (-γ * T) * (41 : ℝ) ^ n * C * ∫ z₀, ‖fw₀ z₀‖) =
        ((41 * γ * T) ^ n / (n.factorial : ℝ)) * (Real.exp (-γ * T) * C * ∫ z₀, ‖fw₀ z₀‖) := by
      rw [setIntegral_bwSimplex_eq_iteratedBwTimeIntegralFrom n hT _ continuous_const,
        iteratedBwTimeIntegralFrom_const n hT, sub_zero, mul_pow, mul_pow]
      ring
    calc
      ∫ z, ‖bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z T * A z T‖
        = ∫ z, ‖∫ t, G (z, t) ∂μ_t‖ := by simp_rw [hbw_eq]
      _ ≤ ∫ z, ∫ t, ‖G (z, t)‖ ∂μ_t :=
          integral_mono (hprod_int.norm.congr (Filter.Eventually.of_forall fun z ↦ by
            dsimp only; rw [hbw_eq])) hG_int.norm.integral_prod_left
            fun z ↦ norm_integral_le_integral_norm _
      _ = ∫ q, ‖G q‖ ∂(volume.prod μ_t) := (integral_prod _ hG_int.norm).symm
      _ = ∫ t, (∫ z, ‖G (z, t)‖) ∂μ_t := integral_prod_symm _ hG_int.norm
      _ ≤ ∫ _ in bwSimplex n 0 T,
            (γ ^ n * Real.exp (-γ * T) * (41 : ℝ) ^ n * C * ∫ z₀, ‖fw₀ z₀‖) := by
          refine integral_mono hG_int.norm.integral_prod_right (integrable_const _) fun t ↦ ?_
          exact (hG_slice_bound t).2
      _ = ((41 * γ * T) ^ n / (n.factorial : ℝ)) * (Real.exp (-γ * T) * C * ∫ z₀, ‖fw₀ z₀‖) :=
          hvol_simp
  have hnorm_sum : Summable (fun n : ℕ ↦
      ∫ z, ‖bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z T * A z T‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ (hint_and_bound n).2)
      ((Real.summable_pow_div_factorial (41 * γ * T)).mul_right _)
  rw [wignerObservableExpectation_eq_tsum (fun _ ↦ rfl) (fun n ↦ (hint_and_bound n).1) hnorm_sum]
  exact tsum_congr fun n ↦
    wignerObservableTerm_bwWignerResolventTerm_eq hflow hΦ ΔP ΔX γ hT hA_cont hfw₀_cont
      hfw₀_int hA_bd n

/-- **End-to-End Weak-Formulation Backward–Forward Duality**: the phase-space
observable expectation of the backward Wigner resolvent series `∑' n, f_n(·, T)` equals the
adjoint weak expectation pairing `fw₀` with `A` along the forward flow and the time-integrated
adjoint resolvent series `∑' k, g_{k+1}`. -/
theorem wignerObservableExpectation_tsum_eq_adjointObservableExpectation {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX : ℝ) {γ T C : ℝ}
    (hγ : 0 ≤ γ) (hT : 0 ≤ T) (hC : 0 ≤ C)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hfw₀_cont : Continuous fw₀)
    (hfw₀_int : Integrable fw₀ volume) (hA_bd : ∀ z, |A z T| ≤ C) :
    wignerObservableExpectation
        (fun z t ↦ ∑' n : ℕ, bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z t) A T =
      (∫ z₀, Real.exp (-T * γ) * fw₀ z₀ * A (fwFlow Φ T z₀.1 z₀.2 0) T) +
        (∫ z₀, ∫ t₁ in (0 : ℝ)..T, Real.exp (-t₁ * γ) * fw₀ z₀ *
          ∑' k : ℕ, adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1)
            (fwFlow Φ t₁ z₀.1 z₀.2 0) t₁) := by
  calc
    wignerObservableExpectation
        (fun z t ↦ ∑' n : ℕ, bwWignerResolventTerm Φ ΔP ΔX γ fw₀ n z t) A T
      = ∑' n : ℕ, bwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n :=
        wignerObservableExpectation_bwWignerResolvent_eq_tsum Φ hflow hΦ ΔP ΔX hγ hT
          hA_cont hfw₀_cont hfw₀_int hA_bd
    _ = ∑' n : ℕ, fwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n :=
        tsum_congr fun n ↦ bwObservableResolventTerm_eq_fwObservableResolventTerm hflow hΦ
          ΔP ΔX γ hT hA_cont hfw₀_int hA_bd n
    _ = (∫ z₀, Real.exp (-T * γ) * fw₀ z₀ * A (fwFlow Φ T z₀.1 z₀.2 0) T) +
          (∫ z₀, ∫ t₁ in (0 : ℝ)..T, Real.exp (-t₁ * γ) * fw₀ z₀ *
            ∑' k : ℕ, adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1)
              (fwFlow Φ t₁ z₀.1 z₀.2 0) t₁) :=
        (adjointObservableExpectation_adjointResolvent_eq_tsum Φ hflow ΔP ΔX hγ hT hC
          hA_cont hfw₀_int hA_bd).symm

end BackwardForwardDuality

/-! ### Explicit specializations to constant-force and 2D linear-field Lorentz flows -/

section LinearLorentzSpecializations

/-- Joint continuity of `(constantForcePhaseFlow m F₀).flow` in `(τ, t, z)`. -/
theorem continuous_constantForcePhaseFlow_uncurry (m : ℝ) (F₀ : Fin 2 → ℝ) :
    Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      (constantForcePhaseFlow m F₀).flow p.1 p.2.1 p.2.2) := by
  simp only [constantForcePhaseFlow_flow]
  refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_)
  · fun_prop
  · fun_prop

/-- Backward Wigner resolvent series solution specialized to `constantForcePhaseFlow m F₀`. -/
theorem constantForcePhaseFlow_tsum_bwWignerResolventTerm_solves_fredholm
    (m : ℝ) (F₀ : Fin 2 → ℝ) (ΔP ΔX : ℝ) {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} (hfw₀ : Continuous fw₀) (hbd : ∀ z, |fw₀ z| ≤ M)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    (∑' n : ℕ, bwWignerResolventTerm (constantForcePhaseFlow m F₀) ΔP ΔX γ fw₀ n z t) =
      Real.exp (-γ * t) * fw₀ (bwFlow (constantForcePhaseFlow m F₀) 0 z.1 z.2 t) +
        ∫ t₁ in (0 : ℝ)..t,
          γ * Real.exp (-γ * (t - t₁)) *
            ∑ ij₁ ∈ stencilPairs,
              wignerStencilAlpha ij₁.1 ij₁.2 *
                ∑' n : ℕ, bwWignerResolventTerm (constantForcePhaseFlow m F₀) ΔP ΔX γ fw₀ n
                  (phaseShift1D ΔP (bwFlow (constantForcePhaseFlow m F₀) t₁ z.1 z.2 t).1 ij₁.1,
                   phaseShift1D ΔX (bwFlow (constantForcePhaseFlow m F₀) t₁ z.1 z.2 t).2 ij₁.2)
                  t₁ :=
  tsum_bwWignerResolventTerm_solves_fredholm (constantForcePhaseFlow m F₀)
    (continuous_constantForcePhaseFlow_uncurry m F₀) ΔP ΔX hγ hM hfw₀ hbd z ht

/-- Backward Wigner observable series reduction specialized to `constantForcePhaseFlow m F₀`. -/
theorem constantForcePhaseFlow_wignerObservableTerm_eq
    (m : ℝ) (F₀ : Fin 2 → ℝ) (ΔP ΔX γ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hfw₀_cont : Continuous fw₀)
    (hfw₀_int : Integrable fw₀ volume) {C : ℝ} (hA_bd : ∀ z, |A z T| ≤ C) (n : ℕ) :
    wignerObservableTerm (bwWignerResolventTerm (constantForcePhaseFlow m F₀) ΔP ΔX γ fw₀)
        A n T =
      bwObservableResolventTerm (constantForcePhaseFlow m F₀) ΔP ΔX γ T A fw₀ n :=
  wignerObservableTerm_bwWignerResolventTerm_eq
    (continuous_constantForcePhaseFlow_uncurry m F₀)
    (isVolumePreservingFlow_constantForcePhaseFlow m F₀) ΔP ΔX γ hT hA_cont hfw₀_cont
    hfw₀_int hA_bd n

/-- Backward–forward observable resolvent equivalence specialized to
`constantForcePhaseFlow m F₀`. -/
theorem constantForcePhaseFlow_bwObservableResolventTerm_eq_fw
    (m : ℝ) (F₀ : Fin 2 → ℝ) (ΔP ΔX γ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hfw₀_int : Integrable fw₀ volume)
    {C : ℝ} (hA_bd : ∀ z, |A z T| ≤ C) (n : ℕ) :
    bwObservableResolventTerm (constantForcePhaseFlow m F₀) ΔP ΔX γ T A fw₀ n =
      fwObservableResolventTerm (constantForcePhaseFlow m F₀) ΔP ΔX γ T A fw₀ n :=
  bwObservableResolventTerm_eq_fwObservableResolventTerm
    (continuous_constantForcePhaseFlow_uncurry m F₀)
    (isVolumePreservingFlow_constantForcePhaseFlow m F₀) ΔP ΔX γ hT hA_cont hfw₀_int hA_bd n

/-- Backward Wigner resolvent series solution specialized to the full 2D linear-field Lorentz flow
`linearLorentzPhaseFlow e m B₀ B₁ E_x E_y` (including `B₁ ≠ 0`). -/
theorem linearLorentzPhaseFlow_tsum_bwWignerResolventTerm_solves_fredholm
    (e m B₀ B₁ E_x E_y ΔP ΔX : ℝ) {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} (hfw₀ : Continuous fw₀) (hbd : ∀ z, |fw₀ z| ≤ M)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    (∑' n : ℕ, bwWignerResolventTerm (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y)
        ΔP ΔX γ fw₀ n z t) =
      Real.exp (-γ * t) *
          fw₀ (bwFlow (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y) 0 z.1 z.2 t) +
        ∫ t₁ in (0 : ℝ)..t,
          γ * Real.exp (-γ * (t - t₁)) *
            ∑ ij₁ ∈ stencilPairs,
              wignerStencilAlpha ij₁.1 ij₁.2 *
                ∑' n : ℕ, bwWignerResolventTerm (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y)
                  ΔP ΔX γ fw₀ n
                  (phaseShift1D ΔP
                      (bwFlow (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y) t₁ z.1 z.2 t).1 ij₁.1,
                   phaseShift1D ΔX
                      (bwFlow (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y) t₁ z.1 z.2 t).2 ij₁.2)
                  t₁ :=
  tsum_bwWignerResolventTerm_solves_fredholm (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y)
    (continuous_linearLorentzPhaseFlow_uncurry e m B₀ B₁ E_x E_y) ΔP ΔX hγ hM hfw₀ hbd z ht

/-- Backward Wigner observable series reduction specialized to the full 2D linear-field Lorentz
flow `linearLorentzPhaseFlow e m B₀ B₁ E_x E_y`. -/
theorem linearLorentzPhaseFlow_wignerObservableTerm_eq
    (e m B₀ B₁ E_x E_y ΔP ΔX γ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hfw₀_cont : Continuous fw₀)
    (hfw₀_int : Integrable fw₀ volume) {C : ℝ} (hA_bd : ∀ z, |A z T| ≤ C) (n : ℕ) :
    wignerObservableTerm
        (bwWignerResolventTerm (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y) ΔP ΔX γ fw₀) A n T =
      bwObservableResolventTerm (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y)
        ΔP ΔX γ T A fw₀ n :=
  wignerObservableTerm_bwWignerResolventTerm_eq
    (continuous_linearLorentzPhaseFlow_uncurry e m B₀ B₁ E_x E_y)
    (isVolumePreservingFlow_linearLorentzPhaseFlow e m B₀ B₁ E_x E_y) ΔP ΔX γ hT hA_cont
    hfw₀_cont hfw₀_int hA_bd n

/-- Backward–forward observable resolvent equivalence specialized to the full 2D linear-field
Lorentz flow `linearLorentzPhaseFlow e m B₀ B₁ E_x E_y`. -/
theorem linearLorentzPhaseFlow_bwObservableResolventTerm_eq_fw
    (e m B₀ B₁ E_x E_y ΔP ΔX γ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hfw₀_int : Integrable fw₀ volume)
    {C : ℝ} (hA_bd : ∀ z, |A z T| ≤ C) (n : ℕ) :
    bwObservableResolventTerm (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y) ΔP ΔX γ T A fw₀ n =
      fwObservableResolventTerm (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y) ΔP ΔX γ T A fw₀ n :=
  bwObservableResolventTerm_eq_fwObservableResolventTerm
    (continuous_linearLorentzPhaseFlow_uncurry e m B₀ B₁ E_x E_y)
    (isVolumePreservingFlow_linearLorentzPhaseFlow e m B₀ B₁ E_x E_y) ΔP ΔX γ hT hA_cont
    hfw₀_int hA_bd n

/-- End-to-end weak-formulation backward–forward duality specialized to the full 2D linear-field
Lorentz flow `linearLorentzPhaseFlow e m B₀ B₁ E_x E_y`. -/
theorem linearLorentzPhaseFlow_wignerObservableExpectation_tsum_eq_adjoint
    (e m B₀ B₁ E_x E_y ΔP ΔX : ℝ) {γ T C : ℝ} (hγ : 0 ≤ γ) (hT : 0 ≤ T) (hC : 0 ≤ C)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hfw₀_cont : Continuous fw₀)
    (hfw₀_int : Integrable fw₀ volume) (hA_bd : ∀ z, |A z T| ≤ C) :
    wignerObservableExpectation
        (fun z t ↦ ∑' n : ℕ, bwWignerResolventTerm
          (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y) ΔP ΔX γ fw₀ n z t) A T =
      (∫ z₀, Real.exp (-T * γ) * fw₀ z₀ *
          A (fwFlow (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y) T z₀.1 z₀.2 0) T) +
        (∫ z₀, ∫ t₁ in (0 : ℝ)..T, Real.exp (-t₁ * γ) * fw₀ z₀ *
          ∑' k : ℕ, adjointResolventTermFn (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y)
            ΔP ΔX γ T A (k + 1)
            (fwFlow (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y) t₁ z₀.1 z₀.2 0) t₁) :=
  wignerObservableExpectation_tsum_eq_adjointObservableExpectation
    (linearLorentzPhaseFlow e m B₀ B₁ E_x E_y)
    (continuous_linearLorentzPhaseFlow_uncurry e m B₀ B₁ E_x E_y)
    (isVolumePreservingFlow_linearLorentzPhaseFlow e m B₀ B₁ E_x E_y)
    ΔP ΔX hγ hT hC hA_cont hfw₀_cont hfw₀_int hA_bd

end LinearLorentzSpecializations

end Papers.arxiv_2310_08376
