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

public import Papers.arxiv_2310_08376.AdjointResolvent
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Forward Observable Resolvent Series and Adjoint Convergence

This module formalizes Section 2.4.3, convergence and the forward Fredholm
series representation of the adjoint resolvent `adjointResolventTermFn` of
Clemens Etl, Mauro Ballicchia, Mihail Nedjalkov, and Josef Weinbub, *Wigner transport in linear
electromagnetic fields* (`arXiv:2310.08376v1`).

## Main declarations

* `Papers.arxiv_2310_08376.fwObservablePathIntegrand`,
  `Papers.arxiv_2310_08376.fwObservableStencilSum`,
  `Papers.arxiv_2310_08376.fwObservablePhaseSpaceIntegral`,
  `Papers.arxiv_2310_08376.fwObservableResolventTerm`,
  `Papers.arxiv_2310_08376.exp_mul_fw0_mul_adjointResolventTimeIntegrand_eq`,
  `Papers.arxiv_2310_08376.integral_adjointResolventTermFn_zero_eq_fwObservableResolventTerm`,
  `Papers.arxiv_2310_08376.integral_adjointResolventTermFn_succ_eq_fwObservableResolventTerm`,
  `Papers.arxiv_2310_08376.adjointObservableTerm_adjointResolvent_eq_fw`
* `Papers.arxiv_2310_08376.abs_adjointResolventTermFn_succ_le`,
  `Papers.arxiv_2310_08376.summable_adjointResolventTermFn`,
  `Papers.arxiv_2310_08376.continuousOn_adjointResolventTermFn_succ`,
  `Papers.arxiv_2310_08376.tsum_adjointResolventTermFn_succ_eq`,
  `Papers.arxiv_2310_08376.adjointObservableExpectation_adjointResolvent_eq_tsum`

## Source correspondence

* Section 2.4.2–2.4.3 (`\label{eq:gn}`, lines 601–652 of `arXiv:2310.08376v1`).

## Formalization notes

None — see `Papers/arxiv_2310_08376/README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2310_08376

section SurrogateHelpers

private lemma continuous_singleScatterEquiv_symm_local {m : ℝ}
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

private lemma continuous_bwScatterChainEquiv_symm_local {m : ℝ}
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
    have hprev := continuous_bwScatterChainEquiv_symm_local hflow ΔP ΔX k
      (fun j ↦ ij (Fin.castSucc j))
    have ht : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
        q.2 (Fin.last k)) :=
      (continuous_apply (Fin.last k)).comp continuous_snd
    have hstep : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
        (singleScatterEquiv Φ ΔP ΔX (q.2 (Fin.last k))
          (ij (Fin.last k)).1 (ij (Fin.last k)).2).symm q.1) :=
      (continuous_singleScatterEquiv_symm_local hflow ΔP ΔX
        (ij (Fin.last k)).1 (ij (Fin.last k)).2).comp (ht.prodMk continuous_fst)
    refine (hprev.comp (hstep.prodMk (continuous_pi fun j ↦
      (continuous_apply (Fin.castSucc j)).comp continuous_snd))).congr fun q ↦ ?_
    dsimp only [Function.comp_def]
    rw [bwScatterChainEquiv_succ, Equiv.symm_trans_apply]

private lemma continuous_scatteredFlowEquiv_symm_local {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX T : ℝ) (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      (scatteredFlowEquiv Φ ΔP ΔX T q.2 ij).symm q.1) := by
  have hchain := continuous_bwScatterChainEquiv_symm_local hflow ΔP ΔX n ij
  have hfin : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      Φ.flow T 0 ((bwScatterChainEquiv Φ ΔP ΔX q.2 ij).symm q.1)) :=
    hflow.comp (continuous_const.prodMk (continuous_const.prodMk hchain))
  refine hfin.congr fun q ↦ ?_
  rw [scatteredFlowEquiv_def, Equiv.symm_trans_apply, Φ.flowEquiv_symm_apply]

private lemma continuous_fwObsPhaseSpaceSurrogate {m : ℝ}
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
    hA_cont.comp ((continuous_scatteredFlowEquiv_symm_local hflow ΔP ΔX T n
      (fun l ↦ ij (Fin.rev l))).comp (continuous_fst.prodMk (hrev_cont.comp continuous_snd)))
  refine continuous_of_dominated (bound := fun z₀ ↦ max C 0 * ‖fw₀ z₀‖)
    (fun s ↦ ?_) (fun s ↦ Filter.Eventually.of_forall fun z₀ ↦ ?_)
    (hfw₀_int.norm.const_mul (max C 0)) (Filter.Eventually.of_forall fun z₀ ↦ ?_)
  · exact (hfw₀_int.aestronglyMeasurable.mul
      (hmap_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
  · rw [Real.norm_eq_abs, abs_mul, mul_comm |fw₀ z₀|]
    exact mul_le_mul ((hA_bd _).trans (le_max_left C 0)) le_rfl (abs_nonneg _) (le_max_right C 0)
  · exact continuous_const.mul (hmap_cont.comp (continuous_const.prodMk continuous_id))

private lemma iteratedFwTimeIntegralFrom_eq_of_strictMono :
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
    refine iteratedFwTimeIntegralFrom_eq_of_strictMono m (f := fun σ ↦ f (Fin.cons s₁ σ))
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

private lemma iteratedFwTimeIntegralFrom_const_mul_local :
    ∀ (k : ℕ) (a b c : ℝ) (g : (Fin k → ℝ) → ℝ),
      iteratedFwTimeIntegralFrom k a b (fun σ ↦ c * g σ) = c * iteratedFwTimeIntegralFrom k a b g
  | 0, _, _, _, _ => by simp
  | m + 1, a, b, c, g => by
    rw [iteratedFwTimeIntegralFrom_succ, iteratedFwTimeIntegralFrom_succ,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    exact iteratedFwTimeIntegralFrom_const_mul_local m u b c (fun σ ↦ g (Fin.cons u σ))

private lemma abs_iteratedFwTimeIntegralFrom_le (k : ℕ) {a b M : ℝ} (hab : a ≤ b) (_hM : 0 ≤ M)
    {f : (Fin k → ℝ) → ℝ} (hf_cont : Continuous f) (hf_le : ∀ s ∈ fwSimplex k a b, |f s| ≤ M) :
    |iteratedFwTimeIntegralFrom k a b f| ≤ (b - a) ^ k / (k.factorial : ℝ) * M := by
  rw [← setIntegral_fwSimplex_eq_iteratedFwTimeIntegralFrom k hab f hf_cont,
    ← iteratedFwTimeIntegralFrom_const k hab M,
    ← setIntegral_fwSimplex_eq_iteratedFwTimeIntegralFrom k hab _ continuous_const]
  have hf_int : IntegrableOn f (fwSimplex k a b) volume := by
    have hcomp : IsCompact (Set.univ.pi (fun _ : Fin k ↦ Set.Icc a b)) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    exact (hf_cont.continuousOn.integrableOn_compact hcomp).mono_set
      fun _ hs m _ ↦ ⟨((mem_fwSimplex_iff.mp hs).1 m).1.le, ((mem_fwSimplex_iff.mp hs).1 m).2.le⟩
  have hM_int : IntegrableOn (fun _ : Fin k → ℝ ↦ M) (fwSimplex k a b) volume :=
    integrableOn_const (hs := (volume_fwSimplex_lt_top k a b).ne)
  rw [← Real.norm_eq_abs]
  calc
    ‖∫ s in fwSimplex k a b, f s‖
      ≤ ∫ s in fwSimplex k a b, ‖f s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in fwSimplex k a b, M :=
        setIntegral_mono_on hf_int.norm hM_int (measurableSet_fwSimplex k a b) fun s hs ↦ by
          simpa [Real.norm_eq_abs] using hf_le s hs

end SurrogateHelpers

/-! ### Forward observable series and adjoint resolvent convergence -/

section ForwardObservableSeries

variable {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}

/-- Single-path forward observable integrand of `\label{Anfw}` (Section 2.4.3, lines 646–650). -/
noncomputable def fwObservablePathIntegrand (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) : ℝ :=
  γ ^ n * Real.exp (-γ * T) * fw₀ z₀ *
    (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
    A (fwScatteredTrajectory Φ ΔP ΔX z₀ t ij T) T

theorem fwObservablePathIntegrand_def (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    fwObservablePathIntegrand Φ ΔP ΔX γ T A fw₀ n z₀ t ij =
      γ ^ n * Real.exp (-γ * T) * fw₀ z₀ *
        (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
        A (fwScatteredTrajectory Φ ΔP ΔX z₀ t ij T) T := by rfl

/-- Stencil-summed forward observable integrand at `(z₀, t)` in `\label{Anfw}`. -/
noncomputable def fwObservableStencilSum (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ) : ℝ :=
  γ ^ n * Real.exp (-γ * T) * fw₀ z₀ *
    ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
      (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
        A (fwScatteredTrajectory Φ ΔP ΔX z₀ t ij T) T

theorem fwObservableStencilSum_def (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ) :
    fwObservableStencilSum Φ ΔP ΔX γ T A fw₀ n z₀ t =
      γ ^ n * Real.exp (-γ * T) * fw₀ z₀ *
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            A (fwScatteredTrajectory Φ ΔP ΔX z₀ t ij T) T := by rfl

/-- `fwObservableStencilSum` is the sum of `fwObservablePathIntegrand` over all stencil tuples. -/
theorem fwObservableStencilSum_eq_sum_pathIntegrand (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ) :
    fwObservableStencilSum Φ ΔP ΔX γ T A fw₀ n z₀ t =
      ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        fwObservablePathIntegrand Φ ΔP ΔX γ T A fw₀ n z₀ t ij := by
  rw [fwObservableStencilSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [fwObservablePathIntegrand_def]; ring

/-- Inserting `g_n` into `\label{eq:ATfw}` cancels `e^{-t₁ γ}` against
`e^{-(T - t₁) γ}`, yielding `fwObservableStencilSum` (Section 2.4.3, lines 632–650). -/
theorem exp_mul_fw0_mul_adjointResolventTimeIntegrand_eq
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ)
    (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t₁ : ℝ) (t : Fin n → ℝ) :
    Real.exp (-t₁ * γ) * fw₀ z₀ * adjointResolventTimeIntegrand Φ ΔP ΔX γ T A n z₀ t₁ t =
      fwObservableStencilSum Φ ΔP ΔX γ T A fw₀ n z₀ t := by
  rw [adjointResolventTimeIntegrand_def, fwObservableStencilSum_def]
  have hexp : Real.exp (-t₁ * γ) * Real.exp (-(T - t₁) * γ) = Real.exp (-γ * T) := by
    rw [← Real.exp_add]; congr 1; ring
  let S : ℝ :=
    ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
      (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
        A (fwScatteredTrajectory Φ ΔP ΔX z₀ t ij T) T
  change Real.exp (-t₁ * γ) * fw₀ z₀ * (γ ^ n * Real.exp (-(T - t₁) * γ) * S) =
    γ ^ n * Real.exp (-γ * T) * fw₀ z₀ * S
  calc
    Real.exp (-t₁ * γ) * fw₀ z₀ * (γ ^ n * Real.exp (-(T - t₁) * γ) * S)
      = γ ^ n * (Real.exp (-t₁ * γ) * Real.exp (-(T - t₁) * γ)) * fw₀ z₀ * S := by ring
    _ = γ ^ n * Real.exp (-γ * T) * fw₀ z₀ * S := by rw [hexp]

/-- Forward observable phase-space sum-integral for a fixed `n`-step time tuple `t`. -/
noncomputable def fwObservablePhaseSpaceIntegral (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ) (t : Fin n → ℝ) : ℝ :=
  γ ^ n * Real.exp (-γ * T) *
    ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
      (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
        ∫ z₀, fw₀ z₀ * A (fwScatteredTrajectory Φ ΔP ΔX z₀ t ij T) T

theorem fwObservablePhaseSpaceIntegral_def (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ) (t : Fin n → ℝ) :
    fwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ n t =
      γ ^ n * Real.exp (-γ * T) *
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            ∫ z₀, fw₀ z₀ * A (fwScatteredTrajectory Φ ΔP ΔX z₀ t ij T) T := by rfl

/-- When each path integrand is integrable on phase space, the phase-space integral of
`fwObservableStencilSum` equals `fwObservablePhaseSpaceIntegral`. -/
theorem integral_fwObservableStencilSum_eq (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ) (t : Fin n → ℝ)
    (hint : ∀ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
      Integrable (fun z₀ ↦ fw₀ z₀ * A (fwScatteredTrajectory Φ ΔP ΔX z₀ t ij T) T) volume) :
    (∫ z₀, fwObservableStencilSum Φ ΔP ΔX γ T A fw₀ n z₀ t) =
      fwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ n t := by
  simp only [fwObservableStencilSum_def, fwObservablePhaseSpaceIntegral_def]
  have hpoint :
      (fun z₀ ↦ γ ^ n * Real.exp (-γ * T) * fw₀ z₀ *
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            A (fwScatteredTrajectory Φ ΔP ΔX z₀ t ij T) T) =
        fun z₀ ↦ γ ^ n * Real.exp (-γ * T) *
          ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
            (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
              (fw₀ z₀ * A (fwScatteredTrajectory Φ ΔP ΔX z₀ t ij T) T) := by
    ext z₀; rw [mul_assoc (γ ^ n * Real.exp (-γ * T)), Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun ij _ ↦ by ring
  rw [hpoint, integral_const_mul, integral_finsetSum]
  · congr 1; exact Finset.sum_congr rfl fun ij _ ↦ integral_const_mul _ _
  · exact fun ij hij ↦ (hint ij hij).const_mul _

/-- Full simplex-integrated `n`-th forward observable resolvent contribution `⟨A⟩_n(T)`
(`\label{Anfw}`, Section 2.4.3, lines 646–651). -/
noncomputable def fwObservableResolventTerm (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ) : ℝ :=
  iteratedFwTimeIntegral n T (fwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ n)

theorem fwObservableResolventTerm_def (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (n : ℕ) :
    fwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n =
      iteratedFwTimeIntegral n T (fwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ n) := by rfl

/-- Zeroth-order adjoint weak series term (`\label{eq:ATfw}`, `\label{eq:gn}` at `n = 0`)
equals `fwObservableResolventTerm ... 0`. -/
theorem integral_adjointResolventTermFn_zero_eq_fwObservableResolventTerm
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) :
    adjointObservableTerm Φ γ fw₀ (adjointResolventTermFn Φ ΔP ΔX γ T A) 0 T =
      fwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ 0 := by
  have hpi : Fintype.piFinset (fun _ : Fin 0 ↦ stencilPairs) = {default} := by
    ext ij
    exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim _ _),
      fun _ ↦ Fintype.mem_piFinset.mpr fun i ↦ Fin.elim0 i⟩
  rw [adjointObservableTerm_zero, fwObservableResolventTerm_def, iteratedFwTimeIntegral_zero,
    fwObservablePhaseSpaceIntegral_def, hpi, Finset.sum_singleton]
  simp only [adjointResolventTermFn_zero, pow_zero, one_mul, Finset.univ_eq_empty,
    Finset.prod_empty, fwScatteredTrajectory_zero]
  have hcomm : (fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      Real.exp (-T * γ) * fw₀ z * A (fwFlow Φ T z.1 z.2 0) T) =
      fun z ↦ Real.exp (-γ * T) * (fw₀ z * A (fwFlow Φ T z.1 z.2 0) T) := by
    ext z; rw [show -T * γ = -γ * T by ring]; ring
  rw [hcomm, integral_const_mul]

/-- **Section 2.4.3 Derivation Theorem**:
for `0 ≤ T`, jointly continuous `Φ.flow`, bounded continuous observable `A (·) T`, and `L¹` initial
Wigner function `fw₀`, `adjointObservableTerm` at `n = k + 1` evaluated on `adjointResolventTermFn`
yields `fwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ (k + 1)`. -/
theorem integral_adjointResolventTermFn_succ_eq_fwObservableResolventTerm
    (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX γ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T))
    (hfw₀_int : Integrable fw₀ volume) {C : ℝ} (hA_bd : ∀ z, |A z T| ≤ C) (k : ℕ) :
    adjointObservableTerm Φ γ fw₀ (adjointResolventTermFn Φ ΔP ΔX γ T A) (k + 1) T =
      fwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ (k + 1) := by
  rw [adjointObservableTerm_succ]
  let S_obs : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) → ℝ := fun q ↦
    γ ^ (k + 1) * Real.exp (-γ * T) *
      ∑ ij ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ stencilPairs),
        (∏ l : Fin (k + 1), wignerStencilAlpha (ij l).1 (ij l).2) *
          (fw₀ q.1 * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ q.2 (Fin.rev l))
            (fun l ↦ ij (Fin.rev l))).symm q.1) T)
  let S_phase : (Fin (k + 1) → ℝ) → ℝ := fun s ↦
    γ ^ (k + 1) * Real.exp (-γ * T) *
      ∑ ij ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ stencilPairs),
        (∏ l : Fin (k + 1), wignerStencilAlpha (ij l).1 (ij l).2) *
          ∫ z₀, fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ s (Fin.rev l))
            (fun l ↦ ij (Fin.rev l))).symm z₀) T
  have hrev_cont : Continuous (fun s : Fin (k + 1) → ℝ ↦ fun l : Fin (k + 1) ↦ s (Fin.rev l)) :=
    continuous_pi fun l ↦ continuous_apply (Fin.rev l)
  have hS_obs_int : Integrable S_obs (volume.prod (volume.restrict (fwSimplex (k + 1) 0 T))) := by
    have hsum : Integrable (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ stencilPairs),
          (∏ l : Fin (k + 1), wignerStencilAlpha (ij l).1 (ij l).2) *
            (fw₀ q.1 * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ q.2 (Fin.rev l))
              (fun l ↦ ij (Fin.rev l))).symm q.1) T))
        (volume.prod (volume.restrict (fwSimplex (k + 1) 0 T))) := by
      refine integrable_finsetSum _ fun ij _ ↦ ?_
      have hmap_cont : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
          A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ q.2 (Fin.rev l))
            (fun l ↦ ij (Fin.rev l))).symm q.1) T) :=
        hA_cont.comp ((continuous_scatteredFlowEquiv_symm_local hflow ΔP ΔX T (k + 1)
          (fun l ↦ ij (Fin.rev l))).comp (continuous_fst.prodMk (hrev_cont.comp continuous_snd)))
      have haesm : AEStronglyMeasurable
          (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
            fw₀ q.1 * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ q.2 (Fin.rev l))
              (fun l ↦ ij (Fin.rev l))).symm q.1) T)
          (volume.prod (volume.restrict (fwSimplex (k + 1) 0 T))) :=
        (hfw₀_int.aestronglyMeasurable.comp_fst).mul hmap_cont.aestronglyMeasurable
      have : Fact (volume (fwSimplex (k + 1) 0 T) < ⊤) :=
        ⟨volume_fwSimplex_lt_top (k + 1) 0 T⟩
      have hbound_int : Integrable
          (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
            (max C 0 * ‖fw₀ q.1‖) * (1 : ℝ))
          (volume.prod (volume.restrict (fwSimplex (k + 1) 0 T))) :=
        (hfw₀_int.norm.const_mul (max C 0)).mul_prod
          (integrableOn_const (hs := (volume_fwSimplex_lt_top (k + 1) 0 T).ne) :
            Integrable (fun _ : Fin (k + 1) → ℝ ↦ (1 : ℝ))
              (volume.restrict (fwSimplex (k + 1) 0 T)))
      have hint_ij : Integrable
          (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (k + 1) → ℝ) ↦
            fw₀ q.1 * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ q.2 (Fin.rev l))
              (fun l ↦ ij (Fin.rev l))).symm q.1) T)
          (volume.prod (volume.restrict (fwSimplex (k + 1) 0 T))) := by
        refine hbound_int.mono' haesm (Filter.Eventually.of_forall fun q ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, mul_one, mul_comm |fw₀ q.1|]
        exact mul_le_mul ((hA_bd _).trans (le_max_left C 0)) le_rfl (abs_nonneg _)
          (le_max_right C 0)
      exact hint_ij.const_mul _
    exact hsum.const_mul _
  have hphase_eq : ∀ s : Fin (k + 1) → ℝ, (∫ z₀, S_obs (z₀, s)) = S_phase s := fun s ↦ by
    dsimp only [S_obs, S_phase]
    rw [integral_const_mul, integral_finsetSum]
    · congr 1
      exact Finset.sum_congr rfl fun ij _ ↦ integral_const_mul _ _
    · intro ij _
      have hmap_cont : Continuous (fun z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ s (Fin.rev l))
            (fun l ↦ ij (Fin.rev l))).symm z₀) T) :=
        hA_cont.comp ((continuous_scatteredFlowEquiv_symm_local hflow ΔP ΔX T (k + 1)
          (fun l ↦ ij (Fin.rev l))).comp (continuous_id.prodMk continuous_const))
      have hint_z : Integrable (fun z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ s (Fin.rev l))
            (fun l ↦ ij (Fin.rev l))).symm z₀) T) volume := by
        refine (hfw₀_int.norm.const_mul (max C 0)).mono'
          (hfw₀_int.aestronglyMeasurable.mul hmap_cont.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun z₀ ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, mul_comm |fw₀ z₀|]
        exact mul_le_mul ((hA_bd _).trans (le_max_left C 0)) le_rfl (abs_nonneg _)
          (le_max_right C 0)
      exact hint_z.const_mul _
  have hfw_sur_eq : ∀ (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (s : Fin (k + 1) → ℝ),
      s ∈ fwSimplex (k + 1) 0 T →
      ∀ ij : Fin (k + 1) → (Fin 2 → ℤ) × (Fin 2 → ℤ),
        (scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ s (Fin.rev l))
          (fun l ↦ ij (Fin.rev l))).symm z₀ =
          fwScatteredTrajectory Φ ΔP ΔX z₀ s ij T := fun z₀ s hs ij ↦ by
    have hmem := mem_fwSimplex_iff.mp hs
    have hanti : StrictAnti (fun l : Fin (k + 1) ↦ s (Fin.rev l)) :=
      fun _ _ h ↦ hmem.2 (Fin.rev_lt_rev.mpr h)
    have hT' : ∀ l : Fin (k + 1), s (Fin.rev l) < T := fun l ↦ (hmem.1 (Fin.rev l)).2
    have hinv := fwScatteredTrajectory_horizon_eq_scatteredFlowEquiv_symm Φ ΔP ΔX T z₀
      hanti hT' (fun l ↦ ij (Fin.rev l))
    simpa [Fin.rev_rev] using hinv.symm
  have hfw_phase_eq : ∀ s ∈ fwSimplex (k + 1) 0 T,
      S_phase s = fwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ (k + 1) s := fun s hs ↦ by
    dsimp only [S_phase]
    rw [fwObservablePhaseSpaceIntegral_def]
    congr 1
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z₀ ↦ ?_)
    dsimp only
    rw [hfw_sur_eq z₀ s hs ij]
  have hS_phase_cont : Continuous S_phase :=
    continuous_fwObsPhaseSpaceSurrogate hflow ΔP ΔX γ T hA_cont hfw₀_int hA_bd (k + 1)
  have hz_eq : ∀ z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ),
      (∫ t₁ in (0 : ℝ)..T, Real.exp (-t₁ * γ) * fw₀ z₀ *
          adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1) (fwFlow Φ t₁ z₀.1 z₀.2 0) t₁) =
        ∫ s in fwSimplex (k + 1) 0 T, S_obs (z₀, s) := fun z₀ ↦ by
    have hS_z_cont : Continuous (fun s : Fin (k + 1) → ℝ ↦ S_obs (z₀, s)) := by
      dsimp only [S_obs]
      refine continuous_const.mul (continuous_finsetSum _ fun ij _ ↦ continuous_const.mul ?_)
      exact continuous_const.mul (hA_cont.comp ((continuous_scatteredFlowEquiv_symm_local hflow
        ΔP ΔX T (k + 1) (fun l ↦ ij (Fin.rev l))).comp (continuous_const.prodMk hrev_cont)))
    rw [setIntegral_fwSimplex_eq_iteratedFwTimeIntegralFrom (k + 1) hT _ hS_z_cont,
      iteratedFwTimeIntegralFrom_succ, intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t₁ ht₁ ↦ ?_
    rw [adjointResolventTermFn_succ]
    have hexp : Real.exp (-t₁ * γ) * (γ ^ (k + 1) * Real.exp (-(T - t₁) * γ)) =
        γ ^ (k + 1) * Real.exp (-γ * T) := by
      rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    have hmul :
        Real.exp (-t₁ * γ) * fw₀ z₀ * (γ ^ (k + 1) * Real.exp (-(T - t₁) * γ) *
          iteratedFwTimeIntegralFrom k t₁ T (fun σ ↦
            ∑ ij₁ ∈ stencilPairs,
              ∑ ij' ∈ Fintype.piFinset (fun _ : Fin k ↦ stencilPairs),
                wignerStencilAlpha ij₁.1 ij₁.2 *
                  (∏ l : Fin k, wignerStencilAlpha (ij' l).1 (ij' l).2) *
                  A (fwScatteredTrajectoryFrom Φ ΔP ΔX t₁
                    (phaseShift1D (-ΔP) (fwFlow Φ t₁ z₀.1 z₀.2 0).1 ij₁.1,
                     phaseShift1D (-ΔX) (fwFlow Φ t₁ z₀.1 z₀.2 0).2 ij₁.2)
                    σ ij' T) T)) =
          (γ ^ (k + 1) * Real.exp (-γ * T) * fw₀ z₀) *
            iteratedFwTimeIntegralFrom k t₁ T (fun σ ↦
              ∑ ij₁ ∈ stencilPairs,
                ∑ ij' ∈ Fintype.piFinset (fun _ : Fin k ↦ stencilPairs),
                  wignerStencilAlpha ij₁.1 ij₁.2 *
                    (∏ l : Fin k, wignerStencilAlpha (ij' l).1 (ij' l).2) *
                    A (fwScatteredTrajectoryFrom Φ ΔP ΔX t₁
                      (phaseShift1D (-ΔP) (fwFlow Φ t₁ z₀.1 z₀.2 0).1 ij₁.1,
                       phaseShift1D (-ΔX) (fwFlow Φ t₁ z₀.1 z₀.2 0).2 ij₁.2)
                      σ ij' T) T) := by
      rw [← hexp]; ring
    rw [hmul, ← iteratedFwTimeIntegralFrom_const_mul_local]
    refine iteratedFwTimeIntegralFrom_eq_of_strictMono k ht₁.2.le fun σ hσ ↦ ?_
    have hmemσ := mem_fwSimplex_iff.mp hσ
    have hcons_mem : Fin.cons t₁ σ ∈ fwSimplex (k + 1) 0 T := by
      refine mem_fwSimplex_iff.mpr ⟨fun l ↦ ?_, fun i j hij ↦ ?_⟩
      · cases l using Fin.cases with
        | zero => exact ht₁
        | succ m => exact ⟨ht₁.1.trans (hmemσ.1 m).1, (hmemσ.1 m).2⟩
      · refine Fin.cases (fun j' h' ↦ ?_) (fun i' j' h' ↦ ?_) i j hij
        · cases j' using Fin.cases with
          | zero => exact (lt_irrefl 0 h').elim
          | succ m => simpa using (hmemσ.1 m).1
        · cases j' using Fin.cases with
          | zero => exact (Fin.not_lt_zero _ h').elim
          | succ m => simpa using hmemσ.2 (Fin.succ_lt_succ_iff.mp h')
    dsimp only [S_obs]
    let t_cons : Fin (k + 1) → ℝ := Fin.cons t₁ σ
    let e := (Fin.consEquiv (fun _ : Fin (k + 1) ↦ (Fin 2 → ℤ) × (Fin 2 → ℤ)))
    have hsum_cons :
        (∑ ij ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ stencilPairs),
            (∏ l : Fin (k + 1), wignerStencilAlpha (ij l).1 (ij l).2) *
              (fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ t_cons (Fin.rev l))
                (fun l ↦ ij (Fin.rev l))).symm z₀) T)) =
          ∑ ij₁ ∈ stencilPairs, ∑ ij' ∈ Fintype.piFinset (fun _ : Fin k ↦ stencilPairs),
            (wignerStencilAlpha ij₁.1 ij₁.2 *
              ∏ l : Fin k, wignerStencilAlpha (ij' l).1 (ij' l).2) *
              (fw₀ z₀ * A (fwScatteredTrajectory Φ ΔP ΔX z₀
                t_cons (Fin.cons ij₁ ij') T) T) := by
      have hcongr_sum :
          (∑ ij ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ stencilPairs),
              (∏ l : Fin (k + 1), wignerStencilAlpha (ij l).1 (ij l).2) *
                (fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ t_cons (Fin.rev l))
                  (fun l ↦ ij (Fin.rev l))).symm z₀) T)) =
            ∑ ij ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ stencilPairs),
              (∏ l : Fin (k + 1), wignerStencilAlpha (ij l).1 (ij l).2) *
                (fw₀ z₀ * A (fwScatteredTrajectory Φ ΔP ΔX z₀ t_cons ij T) T) := by
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        rw [hfw_sur_eq z₀ t_cons hcons_mem ij]
      rw [hcongr_sum]
      have hmap : Fintype.piFinset (fun _ : Fin (k + 1) ↦ stencilPairs) =
          (stencilPairs ×ˢ Fintype.piFinset (fun _ : Fin k ↦ stencilPairs)).map
            e.toEmbedding := by
        ext ij
        simp only [Finset.mem_map, Finset.mem_product, Equiv.coe_toEmbedding, Fintype.mem_piFinset]
        constructor
        · intro h
          refine ⟨(ij 0, Fin.tail ij), ⟨h 0, fun l ↦ h l.succ⟩, ?_⟩
          funext l; cases l using Fin.cases <;> rfl
        · rintro ⟨⟨ij₁, ij'⟩, ⟨h₁, h'⟩, rfl⟩ l
          cases l using Fin.cases with
          | zero => exact h₁
          | succ m => exact h' m
      rw [hmap, Finset.sum_map, Finset.sum_product]
      refine Finset.sum_congr rfl fun ij₁ _ ↦ Finset.sum_congr rfl fun ij' _ ↦ ?_
      simp only [e, Equiv.coe_toEmbedding, Fin.consEquiv_apply]
      let ij_cons : Fin (k + 1) → (Fin 2 → ℤ) × (Fin 2 → ℤ) := Fin.cons ij₁ ij'
      change (∏ l : Fin (k + 1), wignerStencilAlpha (ij_cons l).1 (ij_cons l).2) * _ = _
      simp only [ij_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [Finset.mul_sum, hsum_cons, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij' _ ↦ ?_
    have hpeel_traj :
        fwScatteredTrajectory Φ ΔP ΔX z₀ (Fin.cons t₁ σ) (Fin.cons ij₁ ij') T =
          fwScatteredTrajectoryFrom Φ ΔP ΔX t₁
            (phaseShift1D (-ΔP) (fwFlow Φ t₁ z₀.1 z₀.2 0).1 ij₁.1,
             phaseShift1D (-ΔX) (fwFlow Φ t₁ z₀.1 z₀.2 0).2 ij₁.2) σ ij' T := by
      rw [fwScatteredTrajectory_def]
      exact fwScatteredTrajectoryFrom_cons_eq Φ ΔP ΔX 0 z₀ t₁ σ ij₁ ij' ht₁.2
        (fun l ↦ (hmemσ.1 l).1)
    rw [hpeel_traj]
    ring
  calc
    (∫ z₀, ∫ t₁ in (0 : ℝ)..T,
        Real.exp (-t₁ * γ) * fw₀ z₀ *
          adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1) (fwFlow Φ t₁ z₀.1 z₀.2 0) t₁)
      = ∫ z₀, ∫ s in fwSimplex (k + 1) 0 T, S_obs (z₀, s) := by
          refine integral_congr_ae (Filter.Eventually.of_forall hz_eq)
    _ = ∫ s in fwSimplex (k + 1) 0 T, ∫ z₀, S_obs (z₀, s) := integral_integral_swap hS_obs_int
    _ = ∫ s in fwSimplex (k + 1) 0 T, S_phase s := by
          refine integral_congr_ae (Filter.Eventually.of_forall hphase_eq)
    _ = iteratedFwTimeIntegralFrom (k + 1) 0 T S_phase :=
          setIntegral_fwSimplex_eq_iteratedFwTimeIntegralFrom (k + 1) hT S_phase hS_phase_cont
    _ = fwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ (k + 1) := by
          rw [fwObservableResolventTerm_def, iteratedFwTimeIntegral_def]
          exact iteratedFwTimeIntegralFrom_eq_of_strictMono (k + 1) hT hfw_phase_eq

end ForwardObservableSeries

/-! ### Convergence and integral equation for `adjointResolventTermFn` -/

section AdjointConvergence

variable {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}

private lemma sum_abs_prod_wignerStencilAlpha_local (k : ℕ) :
    ∑ ij ∈ Fintype.piFinset (fun _ : Fin k ↦ stencilPairs),
      |∏ l : Fin k, wignerStencilAlpha (ij l).1 (ij l).2| = (41 : ℝ) ^ k := by
  have h : (∑ ij ∈ Fintype.piFinset (fun _ : Fin k ↦ stencilPairs),
      ∏ l : Fin k, |wignerStencilAlpha (ij l).1 (ij l).2|) =
      ∏ _ : Fin k, ∑ pq ∈ stencilPairs, |wignerStencilAlpha pq.1 pq.2| :=
    (Finset.prod_univ_sum (fun _ : Fin k ↦ stencilPairs)
      (fun (_ : Fin k) (pq : (Fin 2 → ℤ) × (Fin 2 → ℤ)) ↦
        |wignerStencilAlpha pq.1 pq.2|)).symm
  simp only [Finset.abs_prod, h, sum_abs_wignerStencilAlpha, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private lemma continuous_fwScatteredFrom_local {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX T : ℝ) (k : ℕ) (ij' : Fin k → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    Continuous (fun q : (ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ))) × (Fin k → ℝ) ↦
      Φ.flow T 0 ((bwScatterChainEquiv Φ ΔP ΔX
        (fun l ↦ q.2 (Fin.rev l)) (fun l ↦ ij' (Fin.rev l))).symm (Φ.flow 0 q.1.1 q.1.2))) := by
  have hinit : Continuous (fun q : (ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ))) × (Fin k → ℝ) ↦
      Φ.flow 0 q.1.1 q.1.2) :=
    hflow.comp (continuous_const.prodMk
      ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_fst)))
  have hrev : Continuous (fun q : (ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ))) × (Fin k → ℝ) ↦
      fun l : Fin k ↦ q.2 (Fin.rev l)) :=
    continuous_pi fun l ↦ (continuous_apply (Fin.rev l)).comp continuous_snd
  have hchain := (continuous_bwScatterChainEquiv_symm_local hflow ΔP ΔX k
    (fun l ↦ ij' (Fin.rev l))).comp (hinit.prodMk hrev)
  exact hflow.comp (continuous_const.prodMk (continuous_const.prodMk hchain))

private lemma fwScatteredTrajectoryFrom_eq_rev_bwChain {k : ℕ} (Φ : NewtonianPhaseFlow m F)
    (ΔP ΔX t₀ : ℝ) (z' : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {σ : Fin k → ℝ} (hσ : StrictMono σ)
    (ij' : Fin k → (Fin 2 → ℤ) × (Fin 2 → ℤ)) {t' : ℝ} (ht' : ∀ l : Fin k, σ l < t') :
    fwScatteredTrajectoryFrom Φ ΔP ΔX t₀ z' σ ij' t' =
      Φ.flow t' 0 ((bwScatterChainEquiv Φ ΔP ΔX
        (fun l ↦ σ (Fin.rev l)) (fun l ↦ ij' (Fin.rev l))).symm (Φ.flow 0 t₀ z')) := by
  have hbw_eq : ∀ z₀,
      fwScatteredTrajectory Φ ΔP ΔX z₀ σ ij' t' =
        Φ.flow t' 0 ((bwScatterChainEquiv Φ ΔP ΔX
          (fun l ↦ σ (Fin.rev l)) (fun l ↦ ij' (Fin.rev l))).symm z₀) := fun z₀ ↦ by
    have hanti : StrictAnti (fun l : Fin k ↦ σ (Fin.rev l)) :=
      fun _ _ h ↦ hσ (Fin.rev_lt_rev.mpr h)
    have ht_rev : ∀ l : Fin k, σ (Fin.rev l) < t' := fun l ↦ ht' (Fin.rev l)
    have hinv := fwScatteredTrajectory_horizon_eq_scatteredFlowEquiv_symm Φ ΔP ΔX t' z₀
      hanti ht_rev (fun l ↦ ij' (Fin.rev l))
    rw [scatteredFlowEquiv_def, Equiv.symm_trans_apply, Φ.flowEquiv_symm_apply] at hinv
    simpa [Fin.rev_rev] using hinv
  have hsame : ∀ l ≤ k, ∀ (σ' : Fin l → ℝ) (ij'' : Fin l → (Fin 2 → ℤ) × (Fin 2 → ℤ))
      (t'' : ℝ),
      fwScatteredTrajectoryFrom Φ ΔP ΔX t₀ z' σ' ij'' t'' =
        fwScatteredTrajectory Φ ΔP ΔX (Φ.flow 0 t₀ z') σ' ij'' t'' := by
    intro l
    induction l with
    | zero =>
      intro _ _ _ t''
      simp [fwScatteredTrajectoryFrom_zero, fwScatteredTrajectory_zero, fwFlow_def, Φ.flow_trans]
    | succ p ih_l =>
      intro _ σ' ij'' t''
      by_cases hle : t'' ≤ σ' (Fin.last p)
      · rw [fwScatteredTrajectoryFrom_succ_of_le Φ ΔP ΔX t₀ z' σ' ij'' hle,
          fwScatteredTrajectory_succ_of_le Φ ΔP ΔX (Φ.flow 0 t₀ z') σ' ij'' hle]
        exact ih_l (by omega) _ _ t''
      · have hgt : σ' (Fin.last p) < t'' := not_le.mp hle
        rw [fwScatteredTrajectoryFrom_succ_of_gt Φ ΔP ΔX t₀ z' σ' ij'' hgt,
          fwScatteredTrajectory_succ_of_gt Φ ΔP ΔX (Φ.flow 0 t₀ z') σ' ij'' hgt]
        have hprev_eq := ih_l (by omega)
          (fun m ↦ σ' (Fin.castSucc m)) (fun m ↦ ij'' (Fin.castSucc m)) (σ' (Fin.last p))
        rw [hprev_eq]
  rw [hsame k le_rfl σ ij' t']
  exact hbw_eq (Φ.flow 0 t₀ z')

/-- Exponential–factorial uniform bound on `adjointResolventTermFn` for `n = k + 1`:
`|g_{k+1}(z₁, t₁)| ≤ ((T - t₁)^k / k!) * γ^(k+1) * e^{-(T - t₁) γ} * 41^(k+1) * C`. -/
theorem abs_adjointResolventTermFn_succ_le (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) {γ T C : ℝ} (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hA_bd : ∀ z, |A z T| ≤ C)
    (k : ℕ) (z₁ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {t₁ : ℝ} (ht₁ : t₁ ≤ T) :
    |adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1) z₁ t₁| ≤
      (T - t₁) ^ k / (k.factorial : ℝ) *
        (γ ^ (k + 1) * Real.exp (-(T - t₁) * γ) * (41 : ℝ) ^ (k + 1) * C) := by
  let adjointSur : (Fin k → ℝ) → ℝ := fun σ ↦
    ∑ ij₁ ∈ stencilPairs,
      ∑ ij' ∈ Fintype.piFinset (fun _ : Fin k ↦ stencilPairs),
        wignerStencilAlpha ij₁.1 ij₁.2 *
          (∏ l : Fin k, wignerStencilAlpha (ij' l).1 (ij' l).2) *
          A (Φ.flow T 0 ((bwScatterChainEquiv Φ ΔP ΔX
            (fun l ↦ σ (Fin.rev l)) (fun l ↦ ij' (Fin.rev l))).symm
              (Φ.flow 0 t₁ (phaseShift1D (-ΔP) z₁.1 ij₁.1,
                phaseShift1D (-ΔX) z₁.2 ij₁.2)))) T
  have hcont : Continuous adjointSur := by
    refine continuous_finsetSum _ fun ij₁ _ ↦ continuous_finsetSum _ fun ij' _ ↦
      continuous_const.mul (hA_cont.comp ?_)
    exact (continuous_fwScatteredFrom_local hflow ΔP ΔX T k ij').comp
      ((continuous_const (y := (t₁, (phaseShift1D (-ΔP) z₁.1 ij₁.1,
        phaseShift1D (-ΔX) z₁.2 ij₁.2)))).prodMk continuous_id)
  have heq :
      iteratedFwTimeIntegralFrom k t₁ T (fun σ ↦
          ∑ ij₁ ∈ stencilPairs,
            ∑ ij' ∈ Fintype.piFinset (fun _ : Fin k ↦ stencilPairs),
              wignerStencilAlpha ij₁.1 ij₁.2 *
                (∏ l : Fin k, wignerStencilAlpha (ij' l).1 (ij' l).2) *
                A (fwScatteredTrajectoryFrom Φ ΔP ΔX t₁
                  (phaseShift1D (-ΔP) z₁.1 ij₁.1, phaseShift1D (-ΔX) z₁.2 ij₁.2)
                  σ ij' T) T) =
        iteratedFwTimeIntegralFrom k t₁ T adjointSur := by
    refine iteratedFwTimeIntegralFrom_eq_of_strictMono k ht₁ fun σ hσ ↦ ?_
    have hmem := mem_fwSimplex_iff.mp hσ
    refine Finset.sum_congr rfl fun ij₁ _ ↦ Finset.sum_congr rfl fun ij' _ ↦ ?_
    rw [fwScatteredTrajectoryFrom_eq_rev_bwChain Φ ΔP ΔX t₁ _ hmem.2 ij'
      (fun l ↦ (hmem.1 l).2)]
  have hbd_sur : ∀ σ : Fin k → ℝ, |adjointSur σ| ≤ (41 : ℝ) ^ (k + 1) * C := fun σ ↦ by
    calc
      |adjointSur σ|
        ≤ ∑ ij₁ ∈ stencilPairs,
            |∑ ij' ∈ Fintype.piFinset (fun _ : Fin k ↦ stencilPairs),
              wignerStencilAlpha ij₁.1 ij₁.2 *
                (∏ l : Fin k, wignerStencilAlpha (ij' l).1 (ij' l).2) *
                A (Φ.flow T 0 ((bwScatterChainEquiv Φ ΔP ΔX
                  (fun l ↦ σ (Fin.rev l)) (fun l ↦ ij' (Fin.rev l))).symm
                    (Φ.flow 0 t₁ (phaseShift1D (-ΔP) z₁.1 ij₁.1,
                      phaseShift1D (-ΔX) z₁.2 ij₁.2)))) T| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ij₁ ∈ stencilPairs,
            ∑ ij' ∈ Fintype.piFinset (fun _ : Fin k ↦ stencilPairs),
              |wignerStencilAlpha ij₁.1 ij₁.2| *
                |∏ l : Fin k, wignerStencilAlpha (ij' l).1 (ij' l).2| * C := by
          refine Finset.sum_le_sum fun ij₁ _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ij' _ ↦ ?_)
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hA_bd _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = (41 : ℝ) ^ (k + 1) * C := by
          have hinner : ∀ ij₁ : (Fin 2 → ℤ) × (Fin 2 → ℤ),
              ∑ ij' ∈ Fintype.piFinset (fun _ : Fin k ↦ stencilPairs),
                |wignerStencilAlpha ij₁.1 ij₁.2| *
                  |∏ l : Fin k, wignerStencilAlpha (ij' l).1 (ij' l).2| * C =
                |wignerStencilAlpha ij₁.1 ij₁.2| * ((41 : ℝ) ^ k * C) := fun ij₁ ↦ by
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
              sum_abs_prod_wignerStencilAlpha_local]
          simp_rw [hinner, ← Finset.sum_mul, sum_abs_wignerStencilAlpha, pow_succ']
          ring
  have hint_bd :
      |iteratedFwTimeIntegralFrom k t₁ T adjointSur| ≤
        (T - t₁) ^ k / (k.factorial : ℝ) * ((41 : ℝ) ^ (k + 1) * C) :=
    abs_iteratedFwTimeIntegralFrom_le k ht₁ (by positivity) hcont fun σ _ ↦ hbd_sur σ
  rw [adjointResolventTermFn_succ, heq, abs_mul,
    abs_of_nonneg (mul_nonneg (pow_nonneg hγ _) (Real.exp_pos _).le)]
  calc
    γ ^ (k + 1) * Real.exp (-(T - t₁) * γ) * |iteratedFwTimeIntegralFrom k t₁ T adjointSur|
      ≤ γ ^ (k + 1) * Real.exp (-(T - t₁) * γ) *
          ((T - t₁) ^ k / (k.factorial : ℝ) * ((41 : ℝ) ^ (k + 1) * C)) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = (T - t₁) ^ k / (k.factorial : ℝ) *
          (γ ^ (k + 1) * Real.exp (-(T - t₁) * γ) * (41 : ℝ) ^ (k + 1) * C) := by ring

/-- Pointwise summability of `adjointResolventTermFn Φ ΔP ΔX γ T A n z₁ t₁` for `t₁ ≤ T`,
`0 ≤ γ`, bounded continuous observable `A (·) T`, and jointly continuous `Φ.flow`. -/
theorem summable_adjointResolventTermFn (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) {γ T C : ℝ} (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hA_bd : ∀ z, |A z T| ≤ C)
    (z₁ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {t₁ : ℝ} (ht₁ : t₁ ≤ T) :
    Summable (fun n ↦ adjointResolventTermFn Φ ΔP ΔX γ T A n z₁ t₁) := by
  rw [← summable_nat_add_iff 1]
  have hpow : Summable (fun k : ℕ ↦ ((41 * γ * (T - t₁)) ^ k / (k.factorial : ℝ)) *
      (γ * 41 * C)) :=
    (Real.summable_pow_div_factorial (41 * γ * (T - t₁))).mul_right _
  refine Summable.of_norm_bounded hpow fun k ↦ ?_
  rw [Real.norm_eq_abs]
  have hexp_le : Real.exp (-(T - t₁) * γ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  refine (abs_adjointResolventTermFn_succ_le Φ hflow ΔP ΔX hγ hC hA_cont hA_bd k z₁ ht₁).trans ?_
  have hnonneg : 0 ≤ (T - t₁) ^ k / (k.factorial : ℝ) *
      (γ ^ (k + 1) * (41 : ℝ) ^ (k + 1) * C) := by
    have ht0 : 0 ≤ T - t₁ := sub_nonneg.mpr ht₁
    positivity
  calc
    (T - t₁) ^ k / (k.factorial : ℝ) *
        (γ ^ (k + 1) * Real.exp (-(T - t₁) * γ) * (41 : ℝ) ^ (k + 1) * C)
      = Real.exp (-(T - t₁) * γ) *
          ((T - t₁) ^ k / (k.factorial : ℝ) * (γ ^ (k + 1) * (41 : ℝ) ^ (k + 1) * C)) := by ring
    _ ≤ 1 * ((T - t₁) ^ k / (k.factorial : ℝ) * (γ ^ (k + 1) * (41 : ℝ) ^ (k + 1) * C)) :=
        mul_le_mul_of_nonneg_right hexp_le hnonneg
    _ = ((41 * γ * (T - t₁)) ^ k / (k.factorial : ℝ)) * (γ * 41 * C) := by
        rw [one_mul, pow_succ, pow_succ, mul_pow, mul_pow]; ring

private noncomputable def fwScatteredFromSurrogateLocal (Φ : NewtonianPhaseFlow m F)
    (ΔP ΔX T : ℝ) {k : ℕ} (z₁ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t₁ : ℝ)
    (σ : Fin k → ℝ) (ij' : Fin k → (Fin 2 → ℤ) × (Fin 2 → ℤ))
    (ij₁ : (Fin 2 → ℤ) × (Fin 2 → ℤ)) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  Φ.flow T 0 ((bwScatterChainEquiv Φ ΔP ΔX (fun l ↦ σ (Fin.rev l))
    (fun l ↦ ij' (Fin.rev l))).symm
      (Φ.flow 0 t₁ (phaseShift1D (-ΔP) z₁.1 ij₁.1, phaseShift1D (-ΔX) z₁.2 ij₁.2)))

private lemma continuous_fwScatteredFromSurrogateLocal {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX T : ℝ) (k : ℕ) (ij₁ : (Fin 2 → ℤ) × (Fin 2 → ℤ))
    (ij' : Fin k → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    Continuous (fun q : (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) × (Fin k → ℝ) ↦
      fwScatteredFromSurrogateLocal Φ ΔP ΔX T q.1.1 q.1.2 q.2 ij' ij₁) := by
  have hshift : Continuous (fun q : (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) × (Fin k → ℝ) ↦
      (phaseShift1D (-ΔP) q.1.1.1 ij₁.1, phaseShift1D (-ΔX) q.1.1.2 ij₁.2)) := by
    refine Continuous.prodMk (continuous_pi fun a ↦ ?_) (continuous_pi fun a ↦ ?_)
    · have ha : Continuous (fun q : (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) × (Fin k → ℝ) ↦
          q.1.1.1 a) :=
        (continuous_apply a).comp (continuous_fst.comp (continuous_fst.comp continuous_fst))
      refine (continuous_add.comp (ha.prodMk
        (continuous_const (y := (ij₁.1 a : ℝ) * (-ΔP))))).congr fun q ↦ ?_
      simp [phaseShift1D_apply]
    · have ha : Continuous (fun q : (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) × (Fin k → ℝ) ↦
          q.1.1.2 a) :=
        (continuous_apply a).comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
      refine (continuous_add.comp (ha.prodMk
        (continuous_const (y := (ij₁.2 a : ℝ) * (-ΔX))))).congr fun q ↦ ?_
      simp [phaseShift1D_apply]
  have ht₁ : Continuous (fun q : (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) × (Fin k → ℝ) ↦ q.1.2) :=
    continuous_snd.comp continuous_fst
  exact (continuous_fwScatteredFrom_local hflow ΔP ΔX T k ij').comp
    ((ht₁.prodMk hshift).prodMk continuous_snd)

private lemma continuous_parametric_iteratedFwTimeIntegralFrom_local
    {X : Type*} [TopologicalSpace X] (b : ℝ) :
    ∀ (n : ℕ) {f : X → (Fin n → ℝ) → ℝ}, Continuous (Function.uncurry f) →
      Continuous (fun q : X × ℝ ↦ iteratedFwTimeIntegralFrom n q.2 b (f q.1))
  | 0, f, hf => by
    have heq : (fun q : X × ℝ ↦ iteratedFwTimeIntegralFrom 0 q.2 b (f q.1)) =
        fun q ↦ Function.uncurry f (q.1, Fin.elim0) := by
      ext q; simp [iteratedFwTimeIntegralFrom_zero]
    rw [heq]
    exact hf.comp (continuous_fst.prodMk continuous_const)
  | k + 1, f, hf => by
    let g : X → ℝ → ℝ := fun x s₁ ↦
      iteratedFwTimeIntegralFrom k s₁ b (fun σ ↦ f x (Fin.cons s₁ σ))
    let h : (X × ℝ) → (Fin k → ℝ) → ℝ := fun q σ ↦ f q.1 (Fin.cons q.2 σ)
    have hh : Continuous (Function.uncurry h) := by
      refine hf.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_pi fun j ↦ ?_))
      cases j using Fin.cases with
      | zero => exact continuous_snd.comp continuous_fst
      | succ m => exact (continuous_apply m).comp continuous_snd
    have hg : Continuous (Function.uncurry g) := by
      have hrec := continuous_parametric_iteratedFwTimeIntegralFrom_local b k hh
      exact hrec.comp ((continuous_fst.prodMk continuous_snd).prodMk continuous_snd)
    have hint_diff : ∀ q : X × ℝ,
        iteratedFwTimeIntegralFrom (k + 1) q.2 b (f q.1) =
          ∫ s₁ in q.2..b, g q.1 s₁ := fun q ↦ by
      simp [iteratedFwTimeIntegralFrom_succ, g]
    simp_rw [hint_diff]
    have hneg : ∀ q : X × ℝ, (∫ s₁ in q.2..b, g q.1 s₁) = -(∫ s₁ in b..q.2, g q.1 s₁) :=
      fun q ↦ intervalIntegral.integral_symm b q.2
    simp_rw [hneg]
    exact (intervalIntegral.continuous_parametric_primitive_of_continuous (a₀ := b) hg).neg

/-- Continuity of `adjointResolventTermFn ... (k + 1)` on `Set.univ ×ˢ Set.Iic T`. -/
theorem continuousOn_adjointResolventTermFn_succ (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX γ T : ℝ) {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (k : ℕ) :
    ContinuousOn (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦
      adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1) q.1 q.2) (Set.univ ×ˢ Set.Iic T) := by
  let g : (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) → (Fin k → ℝ) → ℝ := fun q σ ↦
    ∑ ij₁ ∈ stencilPairs,
      ∑ ij' ∈ Fintype.piFinset (fun _ : Fin k ↦ stencilPairs),
        wignerStencilAlpha ij₁.1 ij₁.2 *
          (∏ l : Fin k, wignerStencilAlpha (ij' l).1 (ij' l).2) *
          A (fwScatteredFromSurrogateLocal Φ ΔP ΔX T q.1 q.2 σ ij' ij₁) T
  have hg : Continuous (Function.uncurry g) := by
    refine continuous_finsetSum _ fun ij₁ _ ↦ continuous_finsetSum _ fun ij' _ ↦ ?_
    exact continuous_const.mul
      (hA_cont.comp (continuous_fwScatteredFromSurrogateLocal hflow ΔP ΔX T k ij₁ ij'))
  have hint_cont : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦
      γ ^ (k + 1) * Real.exp (-(T - q.2) * γ) *
        iteratedFwTimeIntegralFrom k q.2 T (g q)) := by
    refine (continuous_const.mul (Real.continuous_exp.comp
      (by fun_prop : Continuous fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦
        -(T - q.2) * γ))).mul ?_
    exact (continuous_parametric_iteratedFwTimeIntegralFrom_local T k hg).comp
      (continuous_id.prodMk continuous_snd)
  refine hint_cont.continuousOn.congr fun q hq ↦ ?_
  rw [adjointResolventTermFn_succ]
  congr 1
  refine iteratedFwTimeIntegralFrom_eq_of_strictMono k hq.2 fun σ hσ ↦ ?_
  have hmem := mem_fwSimplex_iff.mp hσ
  refine Finset.sum_congr rfl fun ij₁ _ ↦ Finset.sum_congr rfl fun ij' _ ↦ ?_
  dsimp only [fwScatteredFromSurrogateLocal]
  rw [fwScatteredTrajectoryFrom_eq_rev_bwChain Φ ΔP ΔX q.2 _ hmem.2 ij'
    (fun l ↦ (hmem.1 l).2)]

/-- Adjoint resolvent series equation for `∑' k, g_{k+1}` (`\label{eq:gn}`, Section 2.4.2):
for `t₁ ≤ T`, `0 ≤ γ`, bounded continuous observable `A (·) T`, and jointly continuous `Φ.flow`,
`∑' k, g_{k+1}(z₁, t₁)` satisfies the forward Fredholm integral equation driven by `g_1`. -/
theorem tsum_adjointResolventTermFn_succ_eq (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) {γ T C : ℝ} (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hA_bd : ∀ z, |A z T| ≤ C)
    (z₁ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {t₁ : ℝ} (ht₁ : t₁ ≤ T) :
    (∑' k : ℕ, adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1) z₁ t₁) =
      adjointResolventTermFn Φ ΔP ΔX γ T A 1 z₁ t₁ +
        ∫ t₂ in t₁..T,
          γ * Real.exp (-γ * (t₂ - t₁)) *
            ∑ ij₁ ∈ stencilPairs,
              wignerStencilAlpha ij₁.1 ij₁.2 *
                ∑' k : ℕ, adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1)
                  (fwFlow Φ t₂ (phaseShift1D (-ΔP) z₁.1 ij₁.1)
                    (phaseShift1D (-ΔX) z₁.2 ij₁.2) t₁) t₂ := by
  have hsum_succ :
      Summable (fun k : ℕ ↦ adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1) z₁ t₁) :=
    (summable_nat_add_iff 1).mpr
      (summable_adjointResolventTermFn Φ hflow ΔP ΔX hγ hC hA_cont hA_bd z₁ ht₁)
  rw [hsum_succ.tsum_eq_zero_add]
  congr 1
  let z₂ : (Fin 2 → ℤ) × (Fin 2 → ℤ) → ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ) := fun ij₁ t₂ ↦
    fwFlow Φ t₂ (phaseShift1D (-ΔP) z₁.1 ij₁.1) (phaseShift1D (-ΔX) z₁.2 ij₁.2) t₁
  let F_term : ℕ → ℝ → ℝ := fun k t₂ ↦
    γ * Real.exp (-γ * (t₂ - t₁)) *
      ∑ ij₁ ∈ stencilPairs,
        wignerStencilAlpha ij₁.1 ij₁.2 *
          adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1) (z₂ ij₁ t₂) t₂
  have hstep : ∀ k : ℕ,
      adjointResolventTermFn Φ ΔP ΔX γ T A (k + 2) z₁ t₁ = ∫ t₂ in t₁..T, F_term k t₂ := fun k ↦
    adjointResolventTermFn_succ_eq_integral Φ hflow ΔP ΔX γ T hA_cont k z₁ ht₁
  simp_rw [hstep]
  have hfw_cont : ∀ ij₁ : (Fin 2 → ℤ) × (Fin 2 → ℤ), Continuous (z₂ ij₁) := fun ij₁ ↦ by
    simp only [z₂, fwFlow_def]
    exact hflow.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hterm_cont : ∀ k : ℕ, ∀ ij₁ : (Fin 2 → ℤ) × (Fin 2 → ℤ),
      ContinuousOn (fun t₂ : ℝ ↦
        adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1) (z₂ ij₁ t₂) t₂) (Set.Icc t₁ T) := by
    intro k ij₁
    refine (continuousOn_adjointResolventTermFn_succ Φ hflow ΔP ΔX γ T hA_cont k).comp
      ((hfw_cont ij₁).prodMk continuous_id).continuousOn ?_
    intro t₂ ht₂
    exact ⟨Set.mem_univ _, ht₂.2⟩
  have hF_int : ∀ k : ℕ, IntegrableOn (F_term k) (Set.Ioc t₁ T) volume := by
    intro k
    have hF_contOn : ContinuousOn (F_term k) (Set.Icc t₁ T) := by
      refine ((continuous_const.mul (Real.continuous_exp.comp
        (by fun_prop : Continuous fun t₂ ↦ -γ * (t₂ - t₁)))).continuousOn).mul ?_
      refine continuousOn_finsetSum stencilPairs fun ij₁ _ ↦
        continuousOn_const.mul (hterm_cont k ij₁)
    exact (hF_contOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hF_bound : ∀ k : ℕ, ∀ t₂ ∈ Set.Ioc t₁ T,
      ‖F_term k t₂‖ ≤ γ * (41 : ℝ) * (((41 * γ * (T - t₁)) ^ k / (k.factorial : ℝ)) *
        (γ * (41 : ℝ) * C)) := by
    intro k t₂ ht₂
    rw [Real.norm_eq_abs]
    dsimp only [F_term]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hsum_le :
        |∑ ij₁ ∈ stencilPairs,
            wignerStencilAlpha ij₁.1 ij₁.2 *
              adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1) (z₂ ij₁ t₂) t₂| ≤
          (41 : ℝ) * ((T - t₂) ^ k / (k.factorial : ℝ) *
            (γ ^ (k + 1) * Real.exp (-(T - t₂) * γ) * (41 : ℝ) ^ (k + 1) * C)) := by
      calc
        |∑ ij₁ ∈ stencilPairs,
            wignerStencilAlpha ij₁.1 ij₁.2 *
              adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1) (z₂ ij₁ t₂) t₂|
          ≤ ∑ ij₁ ∈ stencilPairs,
              |wignerStencilAlpha ij₁.1 ij₁.2 *
                adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1) (z₂ ij₁ t₂) t₂| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ij₁ ∈ stencilPairs,
              |wignerStencilAlpha ij₁.1 ij₁.2| *
                ((T - t₂) ^ k / (k.factorial : ℝ) *
                  (γ ^ (k + 1) * Real.exp (-(T - t₂) * γ) * (41 : ℝ) ^ (k + 1) * C)) := by
            refine Finset.sum_le_sum fun ij₁ _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (abs_adjointResolventTermFn_succ_le Φ hflow ΔP ΔX hγ hC hA_cont hA_bd k
                (z₂ ij₁ t₂) ht₂.2)
              (abs_nonneg _)
        _ = (41 : ℝ) * ((T - t₂) ^ k / (k.factorial : ℝ) *
              (γ ^ (k + 1) * Real.exp (-(T - t₂) * γ) * (41 : ℝ) ^ (k + 1) * C)) := by
            rw [← Finset.sum_mul, sum_abs_wignerStencilAlpha]
    have hexp_eq :
        γ * Real.exp (-γ * (t₂ - t₁)) *
            ((41 : ℝ) * ((T - t₂) ^ k / (k.factorial : ℝ) *
              (γ ^ (k + 1) * Real.exp (-(T - t₂) * γ) * (41 : ℝ) ^ (k + 1) * C))) =
          γ * (41 : ℝ) * (((41 * γ * (T - t₂)) ^ k / (k.factorial : ℝ)) *
            (Real.exp (-(T - t₁) * γ) * (γ * (41 : ℝ) * C))) := by
      have hexp : Real.exp (-γ * (t₂ - t₁)) * Real.exp (-(T - t₂) * γ) =
          Real.exp (-(T - t₁) * γ) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        γ * Real.exp (-γ * (t₂ - t₁)) *
            ((41 : ℝ) * ((T - t₂) ^ k / (k.factorial : ℝ) *
              (γ ^ (k + 1) * Real.exp (-(T - t₂) * γ) * (41 : ℝ) ^ (k + 1) * C)))
          = γ * (41 : ℝ) * (Real.exp (-γ * (t₂ - t₁)) * Real.exp (-(T - t₂) * γ)) *
              ((41 : ℝ) ^ k * γ ^ k * (T - t₂) ^ k / (k.factorial : ℝ) *
                (γ * (41 : ℝ) * C)) := by
              rw [pow_succ, pow_succ]; ring
        _ = γ * (41 : ℝ) * (((41 * γ * (T - t₂)) ^ k / (k.factorial : ℝ)) *
              (Real.exp (-(T - t₁) * γ) * (γ * (41 : ℝ) * C))) := by
              rw [hexp, mul_pow, mul_pow]; ring
    have hexp_le : Real.exp (-(T - t₁) * γ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hsub_le : T - t₂ ≤ T - t₁ := by linarith [ht₂.1]
    have hpow_le : (41 * γ * (T - t₂)) ^ k ≤ (41 * γ * (T - t₁)) ^ k :=
      pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by positivity) hγ) (sub_nonneg.mpr ht₂.2))
        (mul_le_mul_of_nonneg_left hsub_le (mul_nonneg (by positivity) hγ)) k
    calc
      γ * Real.exp (-γ * (t₂ - t₁)) *
          |∑ ij₁ ∈ stencilPairs,
              wignerStencilAlpha ij₁.1 ij₁.2 *
                adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1) (z₂ ij₁ t₂) t₂|
        ≤ γ * Real.exp (-γ * (t₂ - t₁)) *
            ((41 : ℝ) * ((T - t₂) ^ k / (k.factorial : ℝ) *
              (γ ^ (k + 1) * Real.exp (-(T - t₂) * γ) * (41 : ℝ) ^ (k + 1) * C))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = γ * (41 : ℝ) * (((41 * γ * (T - t₂)) ^ k / (k.factorial : ℝ)) *
            (Real.exp (-(T - t₁) * γ) * (γ * (41 : ℝ) * C))) := hexp_eq
      _ ≤ γ * (41 : ℝ) * (((41 * γ * (T - t₁)) ^ k / (k.factorial : ℝ)) *
            (1 * (γ * (41 : ℝ) * C))) := by gcongr
      _ = γ * (41 : ℝ) * (((41 * γ * (T - t₁)) ^ k / (k.factorial : ℝ)) *
            (γ * (41 : ℝ) * C)) := by rw [one_mul]
  have hnorm_sum : Summable (fun k : ℕ ↦ ∫ t₂ in Set.Ioc t₁ T, ‖F_term k t₂‖) := by
    let D := γ * (41 : ℝ) * (γ * (41 : ℝ) * C)
    have hpow : Summable (fun k : ℕ ↦
        ((41 * γ * (T - t₁)) ^ k / (k.factorial : ℝ)) * (D * (T - t₁))) :=
      (Real.summable_pow_div_factorial (41 * γ * (T - t₁))).mul_right _
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hpow
    have hconst_int : IntegrableOn (fun _ : ℝ ↦
        γ * (41 : ℝ) * (((41 * γ * (T - t₁)) ^ k / (k.factorial : ℝ)) *
          (γ * (41 : ℝ) * C))) (Set.Ioc t₁ T) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    calc
      ∫ t₂ in Set.Ioc t₁ T, ‖F_term k t₂‖
        ≤ ∫ _ in Set.Ioc t₁ T,
            γ * (41 : ℝ) * (((41 * γ * (T - t₁)) ^ k / (k.factorial : ℝ)) *
              (γ * (41 : ℝ) * C)) :=
          setIntegral_mono_on (hF_int k).norm hconst_int measurableSet_Ioc (hF_bound k)
      _ = ((41 * γ * (T - t₁)) ^ k / (k.factorial : ℝ)) * (D * (T - t₁)) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht₁]
          simp only [D]; ring
  simp_rw [intervalIntegral.integral_of_le ht₁]
  rw [integral_tsum_of_summable_integral_norm hF_int hnorm_sum]
  refine setIntegral_congr_fun measurableSet_Ioc fun t₂ ht₂ ↦ ?_
  have hsum_shift : ∀ ij₁ : (Fin 2 → ℤ) × (Fin 2 → ℤ),
      Summable (fun k : ℕ ↦
        adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1) (z₂ ij₁ t₂) t₂) := fun ij₁ ↦
    (summable_nat_add_iff 1).mpr
      (summable_adjointResolventTermFn Φ hflow ΔP ΔX hγ hC hA_cont hA_bd _ ht₂.2)
  have hterm_eq : ∀ k : ℕ, F_term k t₂ =
      ∑ ij₁ ∈ stencilPairs,
        (γ * Real.exp (-γ * (t₂ - t₁)) * wignerStencilAlpha ij₁.1 ij₁.2) *
          adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1) (z₂ ij₁ t₂) t₂ := fun k ↦ by
    dsimp only [F_term]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij₁ _ ↦ by ring
  simp_rw [hterm_eq, Summable.tsum_finsetSum fun ij₁ _ ↦ (hsum_shift ij₁).mul_left _,
    tsum_mul_left]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij₁ _ ↦ by ring

/-- Unified Section 2.4.3 term identification:
for every `n : ℕ`, `adjointObservableTerm` evaluated on `adjointResolventTermFn` equals
`fwObservableResolventTerm`. -/
theorem adjointObservableTerm_adjointResolvent_eq_fw
    (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX γ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T))
    (hfw₀_int : Integrable fw₀ volume) {C : ℝ} (hA_bd : ∀ z, |A z T| ≤ C) (n : ℕ) :
    adjointObservableTerm Φ γ fw₀ (adjointResolventTermFn Φ ΔP ΔX γ T A) n T =
      fwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n := by
  cases n with
  | zero =>
    exact integral_adjointResolventTermFn_zero_eq_fwObservableResolventTerm Φ ΔP ΔX γ T A fw₀
  | succ k =>
    exact integral_adjointResolventTermFn_succ_eq_fwObservableResolventTerm Φ hflow ΔP ΔX γ hT
      hA_cont hfw₀_int hA_bd k

/-- **Concrete Adjoint Weak Series Expansion** (`\label{eq:ATfw}`, Section 2.4.1–2.4.3):
combining the `t = T` singular term with the time-integrated adjoint resolvent series
`∑' k, g_{k+1}` over `t₁ ∈ [0, T]` equals `∑' n, fwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n`.
-/
theorem adjointObservableExpectation_adjointResolvent_eq_tsum (Φ : NewtonianPhaseFlow m F)
    (hflow : Continuous (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) {γ T C : ℝ} (hγ : 0 ≤ γ) (hT : 0 ≤ T) (hC : 0 ≤ C)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hfw₀_int : Integrable fw₀ volume)
    (hA_bd : ∀ z, |A z T| ≤ C) :
    (∫ z₀, Real.exp (-T * γ) * fw₀ z₀ * A (fwFlow Φ T z₀.1 z₀.2 0) T) +
      (∫ z₀, ∫ t₁ in (0 : ℝ)..T, Real.exp (-t₁ * γ) * fw₀ z₀ *
        ∑' k : ℕ, adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1)
          (fwFlow Φ t₁ z₀.1 z₀.2 0) t₁) =
      ∑' n : ℕ, fwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n := by
  let μ : Measure (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) :=
    volume.prod (volume.restrict (Set.Ioc (0 : ℝ) T))
  let F_k : ℕ → (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) → ℝ := fun k q ↦
    Real.exp (-q.2 * γ) * fw₀ q.1 *
      adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1) (fwFlow Φ q.2 q.1.1 q.1.2 0) q.2
  let M_k : ℕ → ℝ := fun k ↦
    ((41 * γ * T) ^ k / (k.factorial : ℝ)) * (41 * γ * Real.exp (-γ * T) * C)
  have hM_nonneg : ∀ k : ℕ, 0 ≤ M_k k := fun k ↦ by dsimp only [M_k]; positivity
  have hmem_ae : ∀ᵐ q ∂μ, q.2 ∈ Set.Ioc (0 : ℝ) T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have hbound_ae : ∀ k : ℕ, ∀ᵐ q ∂μ, ‖F_k k q‖ ≤ M_k k * ‖fw₀ q.1‖ := fun k ↦ by
    filter_upwards [hmem_ae] with q hq
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [F_k]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hgn := abs_adjointResolventTermFn_succ_le Φ hflow ΔP ΔX hγ hC hA_cont hA_bd k
      (fwFlow Φ q.2 q.1.1 q.1.2 0) hq.2
    have hpow_le : (T - q.2) ^ k ≤ T ^ k :=
      pow_le_pow_left₀ (sub_nonneg.mpr hq.2) (by linarith [hq.1]) k
    have hexp : Real.exp (-q.2 * γ) * Real.exp (-(T - q.2) * γ) = Real.exp (-γ * T) := by
      rw [← Real.exp_add]; congr 1; ring
    have hprod_le :
        Real.exp (-q.2 * γ) * |adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1)
            (fwFlow Φ q.2 q.1.1 q.1.2 0) q.2| ≤ M_k k := by
      calc
        Real.exp (-q.2 * γ) * |adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1)
            (fwFlow Φ q.2 q.1.1 q.1.2 0) q.2|
          ≤ Real.exp (-q.2 * γ) * ((T - q.2) ^ k / (k.factorial : ℝ) *
              (γ ^ (k + 1) * Real.exp (-(T - q.2) * γ) * (41 : ℝ) ^ (k + 1) * C)) :=
            mul_le_mul_of_nonneg_left hgn (Real.exp_pos _).le
        _ = ((T - q.2) ^ k / (k.factorial : ℝ)) *
              (γ ^ (k + 1) * (Real.exp (-q.2 * γ) * Real.exp (-(T - q.2) * γ)) *
                (41 : ℝ) ^ (k + 1) * C) := by ring
        _ = ((T - q.2) ^ k / (k.factorial : ℝ)) *
              (γ ^ (k + 1) * Real.exp (-γ * T) * (41 : ℝ) ^ (k + 1) * C) := by rw [hexp]
        _ ≤ (T ^ k / (k.factorial : ℝ)) *
              (γ ^ (k + 1) * Real.exp (-γ * T) * (41 : ℝ) ^ (k + 1) * C) := by gcongr
        _ = M_k k := by dsimp only [M_k]; rw [pow_succ, pow_succ, mul_pow, mul_pow]; ring
    calc
      Real.exp (-q.2 * γ) * |fw₀ q.1| *
          |adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1) (fwFlow Φ q.2 q.1.1 q.1.2 0) q.2|
        = (Real.exp (-q.2 * γ) * |adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1)
            (fwFlow Φ q.2 q.1.1 q.1.2 0) q.2|) * |fw₀ q.1| := by ring
      _ ≤ M_k k * |fw₀ q.1| := mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)
  have hint : ∀ k : ℕ, Integrable (F_k k) μ := fun k ↦ by
    have hcont_flow : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦
        (fwFlow Φ q.2 q.1.1 q.1.2 0, q.2)) := by
      have h1 : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦
          Φ.flow q.2 0 q.1) :=
        hflow.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))
      exact (h1.congr fun q ↦ (fwFlow_def Φ q.2 q.1.1 q.1.2 0).symm).prodMk continuous_snd
    have hcontOn_gn : ContinuousOn (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦
        adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1) (fwFlow Φ q.2 q.1.1 q.1.2 0) q.2)
        (Set.univ ×ˢ Set.Ioc (0 : ℝ) T) :=
      (continuousOn_adjointResolventTermFn_succ Φ hflow ΔP ΔX γ T hA_cont k).comp
        hcont_flow.continuousOn fun q hq ↦ ⟨Set.mem_univ _, hq.2.2⟩
    have haesm_gn : AEStronglyMeasurable (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦
        adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1) (fwFlow Φ q.2 q.1.1 q.1.2 0) q.2) μ := by
      have hμ : μ = (volume : Measure (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ)).restrict
          (Set.univ ×ˢ Set.Ioc (0 : ℝ) T) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      rw [hμ]
      exact hcontOn_gn.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Ioc)
    have haesm_F : AEStronglyMeasurable (F_k k) μ :=
      (((Real.continuous_exp.comp (by fun_prop : Continuous fun q :
          ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ -q.2 * γ)).aestronglyMeasurable).mul
        hfw₀_int.aestronglyMeasurable.comp_fst).mul haesm_gn
    have hdom : Integrable (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦
        (M_k k * ‖fw₀ q.1‖) * (1 : ℝ)) μ :=
      (hfw₀_int.norm.const_mul (M_k k)).mul_prod
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    exact hdom.mono' haesm_F ((hbound_ae k).mono fun q hq ↦ by simpa [mul_one] using hq)
  have hnorm : Summable (fun k : ℕ ↦ ∫ q, ‖F_k k q‖ ∂μ) := by
    let D : ℝ := 41 * γ * Real.exp (-γ * T) * C * (∫ z₀, ‖fw₀ z₀‖) * T
    have hpow : Summable (fun k : ℕ ↦ ((41 * γ * T) ^ k / (k.factorial : ℝ)) * D) :=
      (Real.summable_pow_div_factorial (41 * γ * T)).mul_right D
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hpow
    have hdom : Integrable (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦
        (M_k k * ‖fw₀ q.1‖) * (1 : ℝ)) μ :=
      (hfw₀_int.norm.const_mul (M_k k)).mul_prod
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    calc
      ∫ q, ‖F_k k q‖ ∂μ
        ≤ ∫ q, (M_k k * ‖fw₀ q.1‖) * (1 : ℝ) ∂μ :=
          integral_mono_ae (hint k).norm hdom ((hbound_ae k).mono fun q hq ↦ by
            simpa [mul_one] using hq)
      _ = (∫ z₀, M_k k * ‖fw₀ z₀‖) * (∫ _ in Set.Ioc (0 : ℝ) T, (1 : ℝ)) :=
          integral_prod_mul (fun z₀ ↦ M_k k * ‖fw₀ z₀‖) (fun _ ↦ (1 : ℝ))
      _ = ((41 * γ * T) ^ k / (k.factorial : ℝ)) * D := by
          rw [integral_const_mul, setIntegral_const, smul_eq_mul, mul_one,
            Real.volume_real_Ioc_of_le hT, sub_zero]
          dsimp only [M_k, D]; ring
  have hmain := adjointObservableExpectation_eq_tsum Φ γ hT
    (gn := adjointResolventTermFn Φ ΔP ΔX γ T A)
    (g_reg := fun z t ↦ ∑' k : ℕ, adjointResolventTermFn Φ ΔP ΔX γ T A (k + 1) z t)
    (fun _ _ _ ↦ rfl) hint hnorm
  simpa only [adjointResolventTermFn_zero,
    adjointObservableTerm_adjointResolvent_eq_fw Φ hflow ΔP ΔX γ hT
      hA_cont hfw₀_int hA_bd] using hmain

end AdjointConvergence

end Papers.arxiv_2310_08376
