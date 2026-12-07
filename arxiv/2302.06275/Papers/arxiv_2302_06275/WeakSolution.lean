module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaywan Chung, Yong-Jung Kim, Min-Gi Lee,
   "Random walk with heterogeneous sojourn time", arXiv:2302.06275 (v1),
   https://arxiv.org/abs/2302.06275, DOI: https://doi.org/10.1007/s10884-025-10409-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06275.Compactness
public import Papers.arxiv_2302_06275.DiscreteEstimates

import Papers.arxiv_2302_06275.DiscretizationIBP
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Distributional Weak Solutions and Convergence (`Theorem 4.1`)

Distributional weak-solution definitions for `\tau(y) w_t = \frac{1}{2} w_{yy}` (`(4.1)`)
and `v_t = \frac{1}{2} (v / \tau)_{xx}` (`(4.3)`), equivalence under `v = \tau w`, and
convergence of the random-walk subsequence to a weak solution (`Theorem 4.1`) for
Section 4 of Jaywan Chung, Yong-Jung Kim, and Min-Gi Lee, *Random walk with heterogeneous
sojourn time* (`SojournTime_arxiv.tex`).

## Main declarations

- **Weak solutions (`Definition 4.1`, `(4.1)`, `(4.3)`)**:
  `IsWeakSolutionW`, `isWeakSolutionW_def`, `IsWeakSolutionV`, `isWeakSolutionV_def`,
  `isWeakSolutionV_iff`.
- **Convergence to weak solution (`Theorem 4.1`)**:
  `exists_subseq_weakSolutionW`, `exists_subseq_weakSolutionV`,
  `exists_subseq_weakSolutionW_of_contDiff`, `exists_subseq_weakSolutionV_of_contDiff`.
- **Non-vacuity witness**:
  `exists_nondegenerate_weakSolution`.

## Source correspondence

- `SojournTime_arxiv.tex` (Section 4, lines 465–560, 609–617).
-/

public noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace Papers.arxiv_2302_06275

/-! ### Section 4.1: Weak Solution Definitions (`Definition 4.1`) -/

section WeakSolutionDefinitions

/-- Weak solution of `\tau(y) w_t = \frac{1}{2} w_{yy}`, `w(0, y) = w_0(y)` (`(4.1)`,
`Definition 4.1`), with distributional spatial derivative `w_y = \partial_y w`. -/
def IsWeakSolutionW (w₀ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (w_y : ℝ × ℝ → ℝ) : Prop :=
  LocallyIntegrable w₀ volume ∧
  AEStronglyMeasurable (Function.uncurry w)
    (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
  AEStronglyMeasurable w_y (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
  (∀ T R : ℝ, 0 < T → 0 < R →
    IntegrableOn (Function.uncurry w) (Ioc 0 T ×ˢ Icc (-R) R) volume ∧
      IntegrableOn w_y (Ioc 0 T ×ˢ Icc (-R) R) volume) ∧
  (∀ ψ : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry ψ) →
    HasCompactSupport (Function.uncurry ψ) →
    ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * ψ p.1 p.2 =
      - ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w p.1 p.2 * deriv (ψ p.1) p.2) ∧
  (∀ ϕ : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry ϕ) →
    HasCompactSupport (Function.uncurry ϕ) →
    (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
      tauSojourn p.2 * w p.1 p.2 * deriv (fun s ↦ ϕ s p.2) p.1) +
      ∫ y, tauSojourn y * w₀ y * ϕ 0 y =
      (1 / 2 : ℝ) * ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * deriv (ϕ p.1) p.2)

/-- Definitional unfolding lemma for `IsWeakSolutionW`. -/
theorem isWeakSolutionW_def (w₀ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (w_y : ℝ × ℝ → ℝ) :
    IsWeakSolutionW w₀ w w_y ↔
      LocallyIntegrable w₀ volume ∧
      AEStronglyMeasurable (Function.uncurry w)
        (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
      AEStronglyMeasurable w_y (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
      (∀ T R : ℝ, 0 < T → 0 < R →
        IntegrableOn (Function.uncurry w) (Ioc 0 T ×ˢ Icc (-R) R) volume ∧
          IntegrableOn w_y (Ioc 0 T ×ˢ Icc (-R) R) volume) ∧
      (∀ ψ : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry ψ) →
        HasCompactSupport (Function.uncurry ψ) →
        ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * ψ p.1 p.2 =
          - ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w p.1 p.2 * deriv (ψ p.1) p.2) ∧
      (∀ ϕ : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry ϕ) →
        HasCompactSupport (Function.uncurry ϕ) →
        (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
          tauSojourn p.2 * w p.1 p.2 * deriv (fun s ↦ ϕ s p.2) p.1) +
          ∫ y, tauSojourn y * w₀ y * ϕ 0 y =
          (1 / 2 : ℝ) * ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * deriv (ϕ p.1) p.2) :=
  Iff.rfl

/-- Weak solution of `v_t = \frac{1}{2} (v / \tau)_{xx}`, `v(0, x) = v_0(x)` (`(4.3)`,
`Definition 4.1`), with distributional spatial flux derivative
`w_y = \partial_x (v / \tau)`. -/
def IsWeakSolutionV (v₀ : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (w_y : ℝ × ℝ → ℝ) : Prop :=
  LocallyIntegrable v₀ volume ∧
  AEStronglyMeasurable (Function.uncurry v)
    (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
  AEStronglyMeasurable w_y (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
  (∀ T R : ℝ, 0 < T → 0 < R →
    IntegrableOn (Function.uncurry v) (Ioc 0 T ×ˢ Icc (-R) R) volume ∧
      IntegrableOn w_y (Ioc 0 T ×ˢ Icc (-R) R) volume) ∧
  (∀ ψ : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry ψ) →
    HasCompactSupport (Function.uncurry ψ) →
    ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * ψ p.1 p.2 =
      - ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        (v p.1 p.2 / tauSojourn p.2) * deriv (ψ p.1) p.2) ∧
  (∀ ϕ : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry ϕ) →
    HasCompactSupport (Function.uncurry ϕ) →
    (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
      v p.1 p.2 * deriv (fun s ↦ ϕ s p.2) p.1) +
      ∫ x, v₀ x * ϕ 0 x =
      (1 / 2 : ℝ) * ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * deriv (ϕ p.1) p.2)

/-- Definitional unfolding lemma for `IsWeakSolutionV`. -/
theorem isWeakSolutionV_def (v₀ : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (w_y : ℝ × ℝ → ℝ) :
    IsWeakSolutionV v₀ v w_y ↔
      LocallyIntegrable v₀ volume ∧
      AEStronglyMeasurable (Function.uncurry v)
        (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
      AEStronglyMeasurable w_y (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
      (∀ T R : ℝ, 0 < T → 0 < R →
        IntegrableOn (Function.uncurry v) (Ioc 0 T ×ˢ Icc (-R) R) volume ∧
          IntegrableOn w_y (Ioc 0 T ×ˢ Icc (-R) R) volume) ∧
      (∀ ψ : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry ψ) →
        HasCompactSupport (Function.uncurry ψ) →
        ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * ψ p.1 p.2 =
          - ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
            (v p.1 p.2 / tauSojourn p.2) * deriv (ψ p.1) p.2) ∧
      (∀ ϕ : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry ϕ) →
        HasCompactSupport (Function.uncurry ϕ) →
        (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
          v p.1 p.2 * deriv (fun s ↦ ϕ s p.2) p.1) +
          ∫ x, v₀ x * ϕ 0 x =
          (1 / 2 : ℝ) * ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * deriv (ϕ p.1) p.2) :=
  Iff.rfl

private lemma locallyIntegrable_tau_mul_iff (f : ℝ → ℝ) :
    LocallyIntegrable (fun x ↦ tauSojourn x * f x) volume ↔ LocallyIntegrable f volume := by
  have hτ_norm : ∀ x, ‖tauSojourn x‖ ≤ (2 : ℝ) := fun x ↦ by
    rw [Real.norm_of_nonneg (tauSojourn_pos x).le]; exact tauSojourn_le_two x
  have hγ_norm : ∀ x, ‖gammaDiff x‖ ≤ (1 : ℝ) := fun x ↦ by
    rw [Real.norm_of_nonneg (gammaDiff_pos x).le]; exact gammaDiff_le_one x
  constructor
  · intro h x
    obtain ⟨s, hs_nhds, hs_int⟩ := h x
    refine ⟨s, hs_nhds, ?_⟩
    refine (hs_int.bdd_mul measurable_gammaDiff.aestronglyMeasurable
      (ae_of_all _ hγ_norm)).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [← mul_assoc, gammaDiff_mul_tauSojourn, one_mul]
  · intro h x
    obtain ⟨s, hs_nhds, hs_int⟩ := h x
    exact ⟨s, hs_nhds, hs_int.bdd_mul measurable_tauSojourn.aestronglyMeasurable
      (ae_of_all _ hτ_norm)⟩

/-- Equivalence of weak solutions under the transformation `v(t, x) = \tau(x) w(t, x)`
(`(4.1)` and `(4.3)`). -/
theorem isWeakSolutionV_iff (w₀ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (w_y : ℝ × ℝ → ℝ) :
    IsWeakSolutionV (fun x ↦ tauSojourn x * w₀ x) (fun t x ↦ tauSojourn x * w t x) w_y ↔
      IsWeakSolutionW w₀ w w_y := by
  have hτ_meas : Measurable (fun p : ℝ × ℝ ↦ tauSojourn p.2) :=
    measurable_tauSojourn.comp measurable_snd
  have hγ_meas : Measurable (fun p : ℝ × ℝ ↦ gammaDiff p.2) :=
    measurable_gammaDiff.comp measurable_snd
  have hτ_norm : ∀ p : ℝ × ℝ, ‖tauSojourn p.2‖ ≤ (2 : ℝ) := fun p ↦ by
    rw [Real.norm_of_nonneg (tauSojourn_pos p.2).le]; exact tauSojourn_le_two p.2
  have hγ_norm : ∀ p : ℝ × ℝ, ‖gammaDiff p.2‖ ≤ (1 : ℝ) := fun p ↦ by
    rw [Real.norm_of_nonneg (gammaDiff_pos p.2).le]; exact gammaDiff_le_one p.2
  have h_uncurry : Function.uncurry (fun t x ↦ tauSojourn x * w t x) =
      fun p : ℝ × ℝ ↦ tauSojourn p.2 * Function.uncurry w p := rfl
  have h_div : ∀ p : ℝ × ℝ, (tauSojourn p.2 * w p.1 p.2) / tauSojourn p.2 = w p.1 p.2 :=
    fun p ↦ mul_div_cancel_left₀ _ (tauSojourn_ne_zero p.2)
  simp only [isWeakSolutionV_def, isWeakSolutionW_def, locallyIntegrable_tau_mul_iff, h_uncurry,
    h_div, mul_assoc]
  refine and_congr_right fun _ ↦ and_congr ?_
    (and_congr_right fun _ ↦ and_congr ?_ (and_congr_right fun _ ↦ Iff.rfl))
  · constructor
    · intro h
      refine (hγ_meas.aestronglyMeasurable.mul h).congr (ae_of_all _ fun p ↦ ?_)
      dsimp only [Pi.mul_apply]
      rw [← mul_assoc, gammaDiff_mul_tauSojourn, one_mul]
    · intro h
      exact hτ_meas.aestronglyMeasurable.mul h
  · refine forall₄_congr fun T R _ _ ↦ and_congr ?_ Iff.rfl
    constructor
    · intro h
      refine (h.bdd_mul hγ_meas.aestronglyMeasurable (ae_of_all _ hγ_norm)).congr
        (ae_of_all _ fun p ↦ ?_)
      dsimp only
      rw [← mul_assoc, gammaDiff_mul_tauSojourn, one_mul]
    · intro h
      exact h.bdd_mul hτ_meas.aestronglyMeasurable (ae_of_all _ hτ_norm)

end WeakSolutionDefinitions

/-! ### Section 4.2: Convergence to Weak Solution (`Theorem 4.1`) -/

section ConvergenceToWeakSolution

/-- **Convergence to weak solution (`Theorem 4.1` for `w`)**: given
`w_0 \in W^{2,\infty}(\mathbb{R})` and `\varepsilon_k \to 0^+`, there exist a subsequence
`\varphi`, a bounded globally Lipschitz limit `w \in C^{0,1}([0,\infty) \times \mathbb{R})`,
and `w_y \in L^\infty((0, \infty) \times \mathbb{R})` satisfying all compactness conclusions of
`exists_subseq_compactness`, `w(0, y) = w_0(y)`, and `IsWeakSolutionW w₀ w w_y`. -/
theorem exists_subseq_weakSolutionW {w₀ w₀' : ℝ → ℝ} {C₀ C₁ C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x)
    (hC₀ : ∀ x, |w₀ x| ≤ C₀)
    (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (w : ℝ → ℝ → ℝ) (w_y : ℝ × ℝ → ℝ),
      StrictMono φ ∧
      (∀ t ≥ 0, ∀ y, |w t y| ≤ C₀) ∧
      LipschitzOnWith (Real.toNNReal ((3 / 2 : ℝ) * C₂ + C₁))
        (fun p : ℝ × ℝ ↦ w p.1 p.2) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) ∧
      AEStronglyMeasurable w_y (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
      (∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))), |w_y p| ≤ C₁) ∧
      (∀ K : Set (ℝ × ℝ), IsCompact K →
        K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) →
        ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K,
          |interpW w₀ (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ) ∧
      (∀ g : ℝ × ℝ → ℝ, IntegrableOn g (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume →
        Tendsto
          (fun k ↦ ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
            deriv (interpW w₀ (ε (φ k)) p.1) p.2 * g p)
          atTop
          (𝓝 (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * g p))) ∧
      (∀ y : ℝ, w 0 y = w₀ y) ∧
      IsWeakSolutionW w₀ w w_y := by
  obtain ⟨φ, w, w_y, hφ, hw_bdd, hw_lip, hwy_meas, hwy_bdd, hw_unif, hwy_weakStar, hweak_deriv⟩ :=
    exists_subseq_compactness hw₀' hC₀ hC₁ hC₂ hε_pos hε_lim
  have hw_init : ∀ y : ℝ, w 0 y = w₀ y :=
    limitW_zero_eq hw₀' hC₁ hε_pos hε_lim hφ hw_unif
  have hC₀_nonneg : 0 ≤ C₀ := (abs_nonneg _).trans (hC₀ 0)
  have hC₁_nonneg : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
  have hC₂_nonneg : 0 ≤ C₂ := (abs_nonneg _).trans (by simpa using hC₂ 1 0)
  have hw₀_cont : Continuous w₀ := continuous_iff_continuousAt.mpr fun x ↦ (hw₀' x).continuousAt
  refine ⟨φ, w, w_y, hφ, hw_bdd, hw_lip, hwy_meas, hwy_bdd, hw_unif, hwy_weakStar, hw_init, ?_⟩
  refine ⟨hw₀_cont.locallyIntegrable, ?_, hwy_meas, ?_, hweak_deriv, ?_⟩
  · exact (hw_lip.continuousOn.mono
      (Set.prod_mono (Ioi_subset_Ici le_rfl) Subset.rfl)).aestronglyMeasurable
      (measurableSet_Ioi.prod MeasurableSet.univ)
  · intro T R hT hR
    have hfin : (volume.prod volume) (Ioc (0 : ℝ) T ×ˢ Icc (-R) R) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Icc_lt_top
    refine ⟨?_, ?_⟩
    · let w_ext : ℝ × ℝ → ℝ :=
        (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)).indicator (fun p : ℝ × ℝ ↦ w p.1 p.2)
      have hw_ext_aesm : AEStronglyMeasurable w_ext volume :=
        (aestronglyMeasurable_indicator_iff (measurableSet_Ici.prod MeasurableSet.univ)).mpr
          (hw_lip.continuousOn.aestronglyMeasurable (measurableSet_Ici.prod MeasurableSet.univ))
      have hw_ext_int : IntegrableOn w_ext (Ioc (0 : ℝ) T ×ˢ Icc (-R) R) volume := by
        refine Measure.integrableOn_of_bounded (M := C₀) hfin.ne hw_ext_aesm ?_
        refine Eventually.of_forall fun p ↦ ?_
        dsimp [w_ext]
        by_cases hp : p ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ)
        · rw [Set.indicator_of_mem hp]
          exact hw_bdd p.1 hp.1 p.2
        · rw [Set.indicator_of_notMem hp, abs_zero]
          exact hC₀_nonneg
      exact hw_ext_int.congr_fun
        (fun (p : ℝ × ℝ) (hp : p ∈ Ioc (0 : ℝ) T ×ˢ Icc (-R) R) ↦
          Set.indicator_of_mem (show p ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) from
            ⟨hp.1.1.le, mem_univ p.2⟩) _)
        (measurableSet_Ioc.prod measurableSet_Icc)
    · let wy_ext : ℝ × ℝ → ℝ := (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)).indicator w_y
      have hwy_ext_aesm : AEStronglyMeasurable wy_ext volume :=
        (aestronglyMeasurable_indicator_iff (measurableSet_Ioi.prod MeasurableSet.univ)).mpr
          hwy_meas
      have hwy_ext_int : IntegrableOn wy_ext (Ioc (0 : ℝ) T ×ˢ Icc (-R) R) volume := by
        refine Measure.integrableOn_of_bounded (M := C₁) hfin.ne hwy_ext_aesm ?_
        have hae := ae_restrict_of_ae_restrict_of_subset
          (Set.prod_mono (Ioc_subset_Ioi_self : Ioc (0 : ℝ) T ⊆ Ioi (0 : ℝ))
            (subset_univ (Icc (-R) R))) hwy_bdd
        filter_upwards [hae, ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Icc)] with
          p hp hmem
        dsimp [wy_ext]
        rw [Set.indicator_of_mem (show p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) from
          ⟨Ioc_subset_Ioi_self hmem.1, mem_univ p.2⟩)]
        exact hp
      exact hwy_ext_int.congr_fun
        (fun (p : ℝ × ℝ) (hp : p ∈ Ioc (0 : ℝ) T ×ˢ Icc (-R) R) ↦
          Set.indicator_of_mem (show p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) from
            ⟨Ioc_subset_Ioi_self hp.1, mem_univ p.2⟩) _)
        (measurableSet_Ioc.prod measurableSet_Icc)
  · intro ϕ hϕ_diff hϕ_supp
    obtain ⟨T, R, hT, hR, hϕ_supp_t, hϕ_supp_y, hdϕt_supp_t, hdϕt_supp_y,
      hdϕy_supp_t, hdϕy_supp_y⟩ := exists_box_support_phi hϕ_supp
    have hϕ_cont : Continuous (Function.uncurry ϕ) := hϕ_diff.continuous
    have hdϕt_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ ϕ s p.2) p.1) :=
      continuous_deriv_t_ws hϕ_diff
    have hdϕy_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (ϕ p.1) p.2) :=
      continuous_deriv_y_ws hϕ_diff
    obtain ⟨Mϕ, hMϕ_nn, hMϕ⟩ := bounded_of_box_support hϕ_cont hϕ_supp_t hϕ_supp_y
    obtain ⟨M_dϕ, hM_nonneg, hMdϕ_all⟩ :=
      bounded_of_box_support hdϕy_cont hdϕy_supp_t hdϕy_supp_y
    have hbox_supp : ∀ {g : ℝ × ℝ → ℝ},
        (∀ t y, T ≤ |t| → g (t, y) = 0) → (∀ t y, R ≤ |y| → g (t, y) = 0) →
        HasCompactSupport g := by
      intro g hgt hgy
      refine HasCompactSupport.intro
        ((isCompact_Icc (a := -T) (b := T)).prod (isCompact_Icc (a := -R) (b := R)))
        fun p hp ↦ ?_
      rw [mem_prod, not_and_or] at hp
      rcases hp with ht | hy
      · exact hgt p.1 p.2 (abs_le_of_notMem_Icc ht)
      · exact hgy p.1 p.2 (abs_le_of_notMem_Icc hy)
    have hdϕt_supp : HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (fun s ↦ ϕ s p.2) p.1) :=
      hbox_supp hdϕt_supp_t hdϕt_supp_y
    have hdϕy_supp : HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (ϕ p.1) p.2) :=
      hbox_supp hdϕy_supp_t hdϕy_supp_y
    have hS_meas : MeasurableSet (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
      measurableSet_Ioi.prod MeasurableSet.univ
    have hw2_pt : ∀ t ≥ 0, ∀ y,
        Tendsto (fun k ↦ interpW2 w₀ (ε (φ k)) t y) atTop (𝓝 (w t y)) := by
      intro t ht y
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have hsub : ({(t, y)} : Set (ℝ × ℝ)) ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) := by
        intro p hp
        rw [mem_singleton_iff] at hp
        rw [hp]
        exact ⟨ht, mem_univ y⟩
      obtain ⟨_, hN2, _⟩ := tendsto_interpW123_compact hw₀' hC₁ hC₂ hε_pos hε_lim hφ hw_unif
        isCompact_singleton hsub hδ
      obtain ⟨N, hN⟩ := hN2
      exact ⟨N, fun k hk ↦ by rw [Real.dist_eq]; exact hN k hk (t, y) (mem_singleton _)⟩
    have h_lhs_lim :
        Tendsto
          (fun k ↦
            (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
              tauSojourn p.2 * interpW2 w₀ (ε (φ k)) p.1 p.2 * deriv (fun s ↦ ϕ s p.2) p.1) +
              ∫ y, tauSojourn y * interpW2 w₀ (ε (φ k)) 0 y * ϕ 0 y)
          atTop
          (𝓝 ((∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
              tauSojourn p.2 * w p.1 p.2 * deriv (fun s ↦ ϕ s p.2) p.1) +
              ∫ y, tauSojourn y * w₀ y * ϕ 0 y)) := by
      refine Tendsto.add ?_ ?_
      · have hdom1 : IntegrableOn (fun p : ℝ × ℝ ↦ (2 * C₀) * |deriv (fun s ↦ ϕ s p.2) p.1|)
            (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume :=
          ((hdϕt_cont.integrable_of_hasCompactSupport hdϕt_supp).norm.const_mul
            (2 * C₀)).integrableOn
        refine tendsto_integral_filter_of_dominated_convergence
          (fun p ↦ (2 * C₀) * |deriv (fun s ↦ ϕ s p.2) p.1|) ?_ ?_ hdom1 ?_
        · exact Eventually.of_forall fun k ↦
            (((measurable_tauSojourn.comp measurable_snd).mul
              (measurable_interpW2_ws w₀ (ε (φ k)))).mul
              hdϕt_cont.measurable).aestronglyMeasurable
        · refine Eventually.of_forall fun k ↦ ?_
          filter_upwards [ae_restrict_mem hS_meas] with p hp
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (tauSojourn_pos p.2)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (tauSojourn_le_two p.2)
              (abs_interpW2_le (hε_pos (φ k))
                (fun j ↦ by
                  rw [discreteW_zero]; exact abs_discreteInitW_le_of_bdd hC₀ (hε_pos (φ k)) j)
                hp.1.le p.2)
              (abs_nonneg _) (by positivity))
            (abs_nonneg _)
        · filter_upwards [ae_restrict_mem hS_meas] with p hp
          exact (tendsto_const_nhds.mul (hw2_pt p.1 hp.1.le p.2)).mul tendsto_const_nhds
      · have hϕ0_cont : Continuous (fun y ↦ ϕ 0 y) :=
          hϕ_cont.comp (continuous_const.prodMk continuous_id)
        have hϕ0_int : Integrable (fun y ↦ ϕ 0 y) volume :=
          integrable_of_bdd_box (R := R) (M := Mϕ) hϕ0_cont.aestronglyMeasurable
            (fun y ↦ hMϕ 0 y) (fun y hyR ↦ hϕ_supp_y 0 y hyR)
        refine tendsto_integral_filter_of_dominated_convergence
          (fun y ↦ (2 * C₀) * |ϕ 0 y|) ?_ ?_ (hϕ0_int.norm.const_mul (2 * C₀)) ?_
        · exact Eventually.of_forall fun k ↦
            ((measurable_tauSojourn.mul
              ((measurable_interpW2_ws w₀ (ε (φ k))).comp
                ((measurable_const (a := (0 : ℝ))).prodMk measurable_id))).mul
              hϕ0_cont.measurable).aestronglyMeasurable
        · refine Eventually.of_forall fun k ↦ Eventually.of_forall fun y ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (tauSojourn_pos y)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (tauSojourn_le_two y)
              (abs_interpW2_le (hε_pos (φ k))
                (fun j ↦ by
                  rw [discreteW_zero]; exact abs_discreteInitW_le_of_bdd hC₀ (hε_pos (φ k)) j)
                le_rfl y)
              (abs_nonneg _) (by positivity))
            (abs_nonneg _)
        · refine Eventually.of_forall fun y ↦ ?_
          rw [← hw_init y]
          exact (tendsto_const_nhds.mul (hw2_pt 0 le_rfl y)).mul tendsto_const_nhds
    let J : ℕ → ℕ := fun k ↦ Nat.ceil (R / ε (φ k)) + 3
    have h_ident_k : ∀ k : ℕ,
        (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
          tauSojourn p.2 * interpW2 w₀ (ε (φ k)) p.1 p.2 * deriv (fun s ↦ ϕ s p.2) p.1) +
          ∫ y, tauSojourn y * interpW2 w₀ (ε (φ k)) 0 y * ϕ 0 y =
        ((1 / 2 : ℝ) * ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
          interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * deriv (ϕ p.1) p.2) +
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T,
          ∑ j ∈ Finset.Icc (-(J k : ℤ) - 1) ((J k : ℤ) + 1),
            weakCellError w₀ ϕ (ε (φ k)) t j := by
      intro k
      let εk := ε (φ k)
      have hεk : 0 < εk := hε_pos (φ k)
      have hS_eq : Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) = Ioc 0 T ×ˢ univ ∪ Ioi T ×ˢ univ := by
        ext ⟨t, y⟩
        simp only [mem_prod, mem_Ioi, mem_union, mem_Ioc]
        exact ⟨fun h ↦ (le_or_gt t T).imp (fun hle ↦ ⟨⟨h.1, hle⟩, mem_univ _⟩)
            (fun hgt ↦ ⟨hgt, mem_univ _⟩),
          fun h ↦ h.elim (fun h1 ↦ ⟨h1.1.1, mem_univ _⟩) (fun h2 ↦ ⟨hT.trans h2.1, mem_univ _⟩)⟩
      have hdisj : Disjoint (Ioc (0 : ℝ) T ×ˢ (univ : Set ℝ)) (Ioi T ×ˢ (univ : Set ℝ)) := by
        rw [Set.disjoint_iff]
        rintro ⟨t, y⟩ ⟨h1, h2⟩
        rw [mem_prod, mem_Ioc] at h1
        rw [mem_prod, mem_Ioi] at h2
        linarith
      have hprod_eq : (volume.restrict (Ioc 0 T)).prod (volume : Measure ℝ) =
          volume.restrict (Ioc 0 T ×ˢ (univ : Set ℝ)) := by
        rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict, Measure.restrict_univ,
          Measure.volume_eq_prod]
      have h_split_int : ∀ (F : ℝ × ℝ → ℝ),
          IntegrableOn F (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume →
          (∀ p ∈ Ioi T ×ˢ (univ : Set ℝ), F p = 0) →
          ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), F p = ∫ t in (0 : ℝ)..T, ∫ y, F (t, y) := by
        intro F hF_int hF_zero
        have hF_ioc : IntegrableOn F (Ioc 0 T ×ˢ univ) volume :=
          hF_int.mono_set (Set.prod_mono Ioc_subset_Ioi_self Subset.rfl)
        have hF_ioi : IntegrableOn F (Ioi T ×ˢ univ) volume :=
          hF_int.mono_set (Set.prod_mono (Ioi_subset_Ioi hT.le) Subset.rfl)
        rw [hS_eq,
          setIntegral_union hdisj (measurableSet_Ioi.prod MeasurableSet.univ) hF_ioc hF_ioi,
          setIntegral_eq_zero_of_forall_eq_zero hF_zero, add_zero]
        change ∫ p in Ioc 0 T ×ˢ univ, F p ∂(volume.prod volume) = ∫ t in (0 : ℝ)..T, ∫ y, F (t, y)
        rw [setIntegral_prod _ hF_ioc, ← intervalIntegral.integral_of_le hT.le]
        simp only [setIntegral_univ]
      have hF1_int :
          IntegrableOn
            (fun p : ℝ × ℝ ↦ tauSojourn p.2 * interpW2 w₀ εk p.1 p.2 * deriv (fun s ↦ ϕ s p.2) p.1)
            (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume := by
        refine (hdϕt_cont.integrable_of_hasCompactSupport hdϕt_supp).integrableOn.norm.const_mul
          (2 * C₀) |>.mono' ?_ ?_
        · exact (((measurable_tauSojourn.comp measurable_snd).mul
            (measurable_interpW2_ws w₀ εk)).mul hdϕt_cont.measurable).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem hS_meas] with p hp
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (tauSojourn_pos p.2), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (tauSojourn_le_two p.2)
              (abs_interpW2_le hεk
                (fun j ↦ by rw [discreteW_zero]; exact abs_discreteInitW_le_of_bdd hC₀ hεk j)
                hp.1.le p.2)
              (abs_nonneg _) (by positivity))
            (abs_nonneg _)
      have hF2_int :
          IntegrableOn (fun p : ℝ × ℝ ↦ interpDerivYW3 w₀ εk p.1 p.2 * deriv (ϕ p.1) p.2)
            (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume := by
        refine (hdϕy_cont.integrable_of_hasCompactSupport hdϕy_supp).integrableOn.norm.const_mul
          C₁ |>.mono' ?_ ?_
        · exact ((measurable_interpDerivYW3_ws w₀ εk).mul hdϕy_cont.measurable).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem hS_meas] with p _
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            (abs_interpDerivYW3_le hεk (abs_diffQuotL_zero_le_of_hasDerivAt hw₀' hC₁ hεk) p.1 p.2)
            (abs_nonneg _)
      have hF3_int :
          IntegrableOn
            (fun p : ℝ × ℝ ↦ tauSojourn p.2 * interpDerivTW2 w₀ εk p.1 p.2 * ϕ p.1 p.2)
            (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume := by
        refine (hϕ_cont.integrable_of_hasCompactSupport hϕ_supp).integrableOn.norm.const_mul
          (2 * ((1 / 2 : ℝ) * (|w₀' 0| / (8 * εk) + 3 * C₂))) |>.mono' ?_ ?_
        · exact (((measurable_tauSojourn.comp measurable_snd).mul
            (measurable_interpDerivTW2_ws w₀ εk)).mul hϕ_cont.measurable).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem hS_meas] with p _
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (tauSojourn_pos p.2), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (tauSojourn_le_two p.2)
              (abs_interpDerivTW2_le hεk
                (abs_diffQuotQ_zero_le_of_hasDerivAt hw₀' hC₂ hεk) p.1 p.2)
              (abs_nonneg _) (by positivity))
            (abs_nonneg _)
      rw [h_split_int _ hF1_int (fun p hp ↦ by
        rw [hdϕt_supp_t p.1 p.2 ((by linarith [show T < p.1 from hp.1] : T ≤ p.1).trans
          (le_abs_self p.1)), mul_zero]),
        h_split_int _ hF2_int (fun p hp ↦ by
        rw [hdϕy_supp_t p.1 p.2 ((by linarith [show T < p.1 from hp.1] : T ≤ p.1).trans
          (le_abs_self p.1)), mul_zero])]
      have hF1_prod : Integrable
          (fun p : ℝ × ℝ ↦ tauSojourn p.2 * interpW2 w₀ εk p.1 p.2 * deriv (fun s ↦ ϕ s p.2) p.1)
          ((volume.restrict (Ioc 0 T)).prod volume) := by
        rw [hprod_eq]
        exact hF1_int.mono_set (Set.prod_mono Ioc_subset_Ioi_self Subset.rfl)
      have hϕ0_int : Integrable (fun y ↦ tauSojourn y * interpW2 w₀ εk 0 y * ϕ 0 y) := by
        have hϕ0_cont : Continuous (fun y ↦ ϕ 0 y) :=
          hϕ_cont.comp (continuous_const.prodMk continuous_id)
        refine integrable_of_bdd_box (R := R) (M := 2 * C₀ * Mϕ)
          ((measurable_tauSojourn.mul
            ((measurable_interpW2_ws w₀ εk).comp
              ((measurable_const (a := (0 : ℝ))).prodMk measurable_id))).mul
            hϕ0_cont.measurable).aestronglyMeasurable
          (fun y ↦ by
            rw [abs_mul, abs_mul, abs_of_pos (tauSojourn_pos y)]
            exact mul_le_mul (mul_le_mul (tauSojourn_le_two y)
                (abs_interpW2_le hεk
                  (fun j ↦ by rw [discreteW_zero]; exact abs_discreteInitW_le_of_bdd hC₀ hεk j)
                  le_rfl y)
                (abs_nonneg _) (by positivity))
              (hMϕ 0 y) (abs_nonneg _) (by positivity))
          (fun y hyR ↦ by rw [hϕ_supp_y 0 y hyR, mul_zero])
      have h_swap1 :
          (∫ t in (0 : ℝ)..T,
            ∫ y, tauSojourn y * interpW2 w₀ εk t y * deriv (fun s ↦ ϕ s y) t) +
            ∫ y, tauSojourn y * interpW2 w₀ εk 0 y * ϕ 0 y =
          ∫ y,
            ((∫ t in (0 : ℝ)..T,
                tauSojourn y * interpW2 w₀ εk t y * deriv (fun s ↦ ϕ s y) t) +
              tauSojourn y * interpW2 w₀ εk 0 y * ϕ 0 y) := by
        rw [intervalIntegral.integral_of_le hT.le,
          integral_integral_swap (f := fun t y ↦
            tauSojourn y * interpW2 w₀ εk t y * deriv (fun s ↦ ϕ s y) t) hF1_prod,
          ← integral_add hF1_prod.integral_prod_right hϕ0_int]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [intervalIntegral.integral_of_le hT.le]
      have h_time_y : ∀ y,
          (∫ t in (0 : ℝ)..T,
              tauSojourn y * interpW2 w₀ εk t y * deriv (fun s ↦ ϕ s y) t) +
            tauSojourn y * interpW2 w₀ εk 0 y * ϕ 0 y =
          - ∫ t in (0 : ℝ)..T, tauSojourn y * interpDerivTW2 w₀ εk t y * ϕ t y := by
        intro y
        have h1 :
            (∫ t in (0 : ℝ)..T,
              tauSojourn y * interpW2 w₀ εk t y * deriv (fun s ↦ ϕ s y) t) =
              tauSojourn y * ∫ t in (0 : ℝ)..T, interpW2 w₀ εk t y * deriv (fun s ↦ ϕ s y) t := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ ↦ by ring
        have h2 :
            (∫ t in (0 : ℝ)..T, tauSojourn y * interpDerivTW2 w₀ εk t y * ϕ t y) =
              tauSojourn y * ∫ t in (0 : ℝ)..T, interpDerivTW2 w₀ εk t y * ϕ t y := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ ↦ by ring
        rw [h1, h2]
        have hibp := integral_interpW2_time_ibp hw₀' hC₀ hC₂ hεk hT hϕ_diff
          (fun z ↦ hϕ_supp_t T z ((le_abs_self T).trans_eq' rfl)) y
        linear_combination tauSojourn y * hibp
      have hF3_prod : Integrable
          (fun p : ℝ × ℝ ↦ tauSojourn p.2 * interpDerivTW2 w₀ εk p.1 p.2 * ϕ p.1 p.2)
          ((volume.restrict (Ioc 0 T)).prod volume) := by
        rw [hprod_eq]
        exact hF3_int.mono_set (Set.prod_mono Ioc_subset_Ioi_self Subset.rfl)
      rw [h_swap1]
      simp_rw [h_time_y]
      have h_lhs_ioc :
          (∫ y, -∫ t in (0 : ℝ)..T, tauSojourn y * interpDerivTW2 w₀ εk t y * ϕ t y) =
            -∫ y, ∫ t in Ioc 0 T, tauSojourn y * interpDerivTW2 w₀ εk t y * ϕ t y := by
        rw [integral_neg]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        exact intervalIntegral.integral_of_le hT.le
      rw [h_lhs_ioc,
        ← integral_integral_swap (f := fun t y ↦
          tauSojourn y * interpDerivTW2 w₀ εk t y * ϕ t y) hF3_prod,
        ← intervalIntegral.integral_of_le hT.le, ← intervalIntegral.integral_neg]
      have hJk : R / εk + 3 ≤ (J k : ℝ) := by
        dsimp [J, εk]; push_cast; linarith [Nat.le_ceil (R / ε (φ k))]
      simp_rw [spatial_ibp_identity w₀ ϕ hεk hϕ_diff hϕ_supp_y hdϕy_supp_y (J k) hJk]
      have hint_term1 : IntervalIntegrable
          (fun t ↦ (1 / 2 : ℝ) * ∫ y, interpDerivYW3 w₀ εk t y * deriv (ϕ t) y) volume 0 T := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
        have hF2_prod : Integrable
            (fun p : ℝ × ℝ ↦ interpDerivYW3 w₀ εk p.1 p.2 * deriv (ϕ p.1) p.2)
            ((volume.restrict (Ioc 0 T)).prod volume) := by
          rw [hprod_eq]
          exact hF2_int.mono_set (Set.prod_mono Ioc_subset_Ioi_self Subset.rfl)
        exact hF2_prod.integral_prod_left.const_mul (1 / 2 : ℝ)
      have hint_term2 : IntervalIntegrable
          (fun t ↦ (1 / 2 : ℝ) *
            ∑ j ∈ Finset.Icc (-(J k : ℤ) - 1) ((J k : ℤ) + 1),
              weakCellError w₀ ϕ εk t j) volume 0 T := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
        have hint_j : ∀ j : ℤ,
            IntegrableOn (fun t ↦ weakCellError w₀ ϕ εk t j) (Ioc 0 T) volume := by
          intro j
          refine Measure.integrableOn_of_bounded
            (M := max (4 * C₁ * M_dϕ * εk) (2 * C₁ * (2 * M_dϕ) * εk))
            (by simp)
            (measurable_weakCellError w₀ hϕ_cont hεk j).aestronglyMeasurable
            (Eventually.of_forall fun t ↦ ?_)
          rw [Real.norm_eq_abs]
          by_cases hj1 : j = -1
          · subst hj1
            exact (abs_weakCellError_interface_le hw₀' hC₁ hϕ_diff hMdϕ_all hεk t).trans
              (le_max_left _ _)
          · refine (abs_weakCellError_regular_le hw₀' hC₁ hϕ_diff hεk (by positivity)
              (fun s y₁ y₂ _ ↦ (abs_sub _ _).trans
                (add_le_add (hMdϕ_all s y₁) (hMdϕ_all s y₂))) t hj1).trans ?_
            exact le_trans (by linarith [mul_nonneg hC₁_nonneg (hε_pos (φ k)).le])
              (le_max_right _ _)
        have hsum_int : IntegrableOn
            (fun t ↦ ∑ j ∈ Finset.Icc (-(J k : ℤ) - 1) ((J k : ℤ) + 1),
              weakCellError w₀ ϕ εk t j) (Ioc 0 T) volume := by
          induction (Finset.Icc (-(J k : ℤ) - 1) ((J k : ℤ) + 1)) using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (hint_j a).add ih
        exact hsum_int.const_mul (1 / 2 : ℝ)
      rw [intervalIntegral.integral_add hint_term1 hint_term2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h_err_lim :
        Tendsto
          (fun k ↦ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T,
            ∑ j ∈ Finset.Icc (-(J k : ℤ) - 1) ((J k : ℤ) + 1),
              weakCellError w₀ ϕ (ε (φ k)) t j)
          atTop (𝓝 0) := by
      have h_unif_cont : UniformContinuous (fun p : ℝ × ℝ ↦ deriv (ϕ p.1) p.2) :=
        hdϕy_supp.uniformContinuous_of_continuous hdϕy_cont
      have hεφ_lim : Tendsto (fun k ↦ ε (φ k)) atTop (𝓝 0) := hε_lim.comp hφ.tendsto_atTop
      rw [Metric.tendsto_atTop]
      intro δ hδ
      let η : ℝ := δ / (2 * (C₁ + 1) * (2 * R + 12) * T + 1)
      have hη_pos : 0 < η := by positivity
      obtain ⟨r, hr_pos, hr_unif⟩ := Metric.uniformContinuous_iff.mp h_unif_cont η hη_pos
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hεφ_lim (min (1 / 2) (r / 3))
        (lt_min (by norm_num) (by positivity))
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hεφ_lim
        (δ / (4 * (C₁ + 1) * (M_dϕ + 1) * T + 1)) (by positivity)
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      let εk := ε (φ k)
      have hεk : 0 < εk := hε_pos (φ k)
      have hεk_N1 := hN₁ k ((le_max_left N₁ N₂).trans hk)
      rw [Real.dist_eq, sub_zero, abs_of_pos hεk] at hεk_N1
      have hεk_le_half : εk ≤ 1 / 2 := (lt_min_iff.mp hεk_N1).1.le
      have hεk_lt_r : 2 * εk < r := by linarith [(lt_min_iff.mp hεk_N1).2]
      have hεk_N2 := hN₂ k ((le_max_right N₁ N₂).trans hk)
      rw [Real.dist_eq, sub_zero, abs_of_pos hεk] at hεk_N2
      have h_unif_slice : ∀ s y₁ y₂, |y₁ - y₂| ≤ 2 * εk →
          |deriv (ϕ s) y₁ - deriv (ϕ s) y₂| ≤ η := by
        intro s y₁ y₂ hy12
        have hdist : dist (s, y₁) (s, y₂) < r := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
          exact max_lt hr_pos (hy12.trans_lt hεk_lt_r)
        have h1 := hr_unif hdist
        rw [Real.dist_eq] at h1
        exact h1.le
      have h_sum_bound : ∀ t : ℝ,
          |∑ j ∈ Finset.Icc (-(J k : ℤ) - 1) ((J k : ℤ) + 1), weakCellError w₀ ϕ εk t j| ≤
            4 * C₁ * M_dϕ * εk + 2 * C₁ * (2 * R + 12) * η := by
        intro t
        let S := Finset.Icc (-(J k : ℤ) - 1) ((J k : ℤ) + 1)
        have hm1_mem : (-1 : ℤ) ∈ S := by rw [Finset.mem_Icc]; dsimp [J]; omega
        calc
          |∑ j ∈ S, weakCellError w₀ ϕ εk t j|
            ≤ ∑ j ∈ S, |weakCellError w₀ ϕ εk t j| := Finset.abs_sum_le_sum_abs _ _
          _ = |weakCellError w₀ ϕ εk t (-1)| +
                ∑ j ∈ S.erase (-1), |weakCellError w₀ ϕ εk t j| :=
              (Finset.add_sum_erase S (fun j ↦ |weakCellError w₀ ϕ εk t j|) hm1_mem).symm
          _ ≤ 4 * C₁ * M_dϕ * εk +
                ∑ _ ∈ S.erase (-1), (2 * C₁ * η * εk) := by
              refine add_le_add
                (abs_weakCellError_interface_le hw₀' hC₁ hϕ_diff hMdϕ_all hεk t) ?_
              refine Finset.sum_le_sum fun j hj ↦ ?_
              exact abs_weakCellError_regular_le hw₀' hC₁ hϕ_diff hεk hη_pos.le
                h_unif_slice t (Finset.ne_of_mem_erase hj)
          _ ≤ 4 * C₁ * M_dϕ * εk + (S.card : ℝ) * (2 * C₁ * η * εk) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              gcongr
              exact Finset.erase_subset (-1) S
          _ ≤ 4 * C₁ * M_dϕ * εk + 2 * C₁ * (2 * R + 12) * η := by
              have hc : S.card = 2 * J k + 3 := by dsimp [S]; rw [Int.card_Icc]; omega
              have hceil : (Nat.ceil (R / εk) : ℝ) ≤ R / εk + 1 :=
                (Nat.ceil_lt_add_one (by positivity)).le
              have hJ_cast : (J k : ℝ) = (Nat.ceil (R / εk) : ℝ) + 3 := by
                dsimp [J, εk]; push_cast; ring
              have hdiv2 : 2 * (R / εk) = 2 * R / εk := (mul_div_assoc 2 R εk).symm
              have hcard : (S.card : ℝ) ≤ 2 * R / εk + 12 := by
                rw [hc]; push_cast; linarith [hJ_cast, hceil, hdiv2]
              have hprod : (S.card : ℝ) * εk ≤ 2 * R + 12 := by
                calc
                  (S.card : ℝ) * εk ≤ (2 * R / εk + 12) * εk :=
                    mul_le_mul_of_nonneg_right hcard hεk.le
                  _ = 2 * R + 12 * εk := by field_simp [hεk.ne']
                  _ ≤ 2 * R + 12 := by linarith
              have h_alg :
                  (S.card : ℝ) * (2 * C₁ * η * εk) = 2 * C₁ * ((S.card : ℝ) * εk) * η := by ring
              rw [h_alg]; gcongr
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
        ← Real.norm_eq_abs]
      have hint_norm :
          ‖∫ t in (0 : ℝ)..T,
              ∑ j ∈ Finset.Icc (-(J k : ℤ) - 1) ((J k : ℤ) + 1),
                weakCellError w₀ ϕ εk t j‖ ≤
            (4 * C₁ * M_dϕ * εk + 2 * C₁ * (2 * R + 12) * η) * T := by
        calc
          ‖∫ t in (0 : ℝ)..T,
              ∑ j ∈ Finset.Icc (-(J k : ℤ) - 1) ((J k : ℤ) + 1),
                weakCellError w₀ ϕ εk t j‖
            ≤ (4 * C₁ * M_dϕ * εk + 2 * C₁ * (2 * R + 12) * η) * |T - 0| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
                rw [Real.norm_eq_abs]; exact h_sum_bound t
          _ = (4 * C₁ * M_dϕ * εk + 2 * C₁ * (2 * R + 12) * η) * T := by
              rw [sub_zero, abs_of_pos hT]
      have hterm1_lt : 2 * C₁ * M_dϕ * εk * T < δ / 2 := by
        have h1a : 2 * C₁ * M_dϕ * T ≤ (1 / 2 : ℝ) * (4 * (C₁ + 1) * (M_dϕ + 1) * T + 1) := by
          nlinarith
        have h1 : 2 * C₁ * M_dϕ * εk * T ≤
            ((1 / 2 : ℝ) * (4 * (C₁ + 1) * (M_dϕ + 1) * T + 1)) * εk := by
          calc
            2 * C₁ * M_dϕ * εk * T = (2 * C₁ * M_dϕ * T) * εk := by ring
            _ ≤ ((1 / 2 : ℝ) * (4 * (C₁ + 1) * (M_dϕ + 1) * T + 1)) * εk :=
              mul_le_mul_of_nonneg_right h1a hεk.le
        have h2 : ((1 / 2 : ℝ) * (4 * (C₁ + 1) * (M_dϕ + 1) * T + 1)) * εk <
            ((1 / 2 : ℝ) * (4 * (C₁ + 1) * (M_dϕ + 1) * T + 1)) *
              (δ / (4 * (C₁ + 1) * (M_dϕ + 1) * T + 1)) :=
          mul_lt_mul_of_pos_left hεk_N2 (by positivity)
        have h3 : ((1 / 2 : ℝ) * (4 * (C₁ + 1) * (M_dϕ + 1) * T + 1)) *
            (δ / (4 * (C₁ + 1) * (M_dϕ + 1) * T + 1)) = δ / 2 := by
          rw [mul_assoc, mul_div_cancel₀ _ (by positivity)]; ring
        linarith
      have hterm2_lt : C₁ * (2 * R + 12) * η * T < δ / 2 := by
        have h1a : C₁ * (2 * R + 12) * T <
            (1 / 2 : ℝ) * (2 * (C₁ + 1) * (2 * R + 12) * T + 1) := by nlinarith
        have h1 : C₁ * (2 * R + 12) * η * T <
            (1 / 2 : ℝ) * ((2 * (C₁ + 1) * (2 * R + 12) * T + 1) * η) := by
          calc
            C₁ * (2 * R + 12) * η * T = (C₁ * (2 * R + 12) * T) * η := by ring
            _ < ((1 / 2 : ℝ) * (2 * (C₁ + 1) * (2 * R + 12) * T + 1)) * η :=
              mul_lt_mul_of_pos_right h1a hη_pos
            _ = (1 / 2 : ℝ) * ((2 * (C₁ + 1) * (2 * R + 12) * T + 1) * η) := by ring
        have h2 : (1 / 2 : ℝ) * ((2 * (C₁ + 1) * (2 * R + 12) * T + 1) * η) = δ / 2 := by
          dsimp [η]; rw [mul_div_cancel₀ _ (by positivity)]; ring
        linarith
      calc
        (1 / 2 : ℝ) *
            ‖∫ t in (0 : ℝ)..T,
              ∑ j ∈ Finset.Icc (-(J k : ℤ) - 1) ((J k : ℤ) + 1),
                weakCellError w₀ ϕ εk t j‖
          ≤ (1 / 2 : ℝ) * ((4 * C₁ * M_dϕ * εk + 2 * C₁ * (2 * R + 12) * η) * T) :=
            mul_le_mul_of_nonneg_left hint_norm (by positivity)
        _ = 2 * C₁ * M_dϕ * εk * T + C₁ * (2 * R + 12) * η * T := by ring
        _ < δ / 2 + δ / 2 := add_lt_add hterm1_lt hterm2_lt
        _ = δ := add_halves δ
    have h_rhs_lim :
        Tendsto
          (fun k ↦
            ((1 / 2 : ℝ) * ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
              interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * deriv (ϕ p.1) p.2) +
            (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T,
              ∑ j ∈ Finset.Icc (-(J k : ℤ) - 1) ((J k : ℤ) + 1),
                weakCellError w₀ ϕ (ε (φ k)) t j)
          atTop
          (𝓝 ((1 / 2 : ℝ) * ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * deriv (ϕ p.1) p.2)) := by
      have h1_deriv := (tendsto_interpDerivYW3_weakStar hw₀' hC₀ hC₁ hC₂ hε_pos hε_lim hφ
        hwy_meas hwy_bdd hw_unif hweak_deriv
        (hdϕy_cont.integrable_of_hasCompactSupport hdϕy_supp).integrableOn).const_mul (1 / 2 : ℝ)
      have h1 : Tendsto
          (fun k ↦ (1 / 2 : ℝ) * ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
            interpDerivYW3 w₀ (ε (φ k)) p.1 p.2 * deriv (ϕ p.1) p.2)
          atTop
          (𝓝 ((1 / 2 : ℝ) *
            ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * deriv (ϕ p.1) p.2)) := by
        refine h1_deriv.congr fun k ↦ ?_
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [deriv_interpW3_y_ae w₀ (hε_pos (φ k))] with p hp
        rw [hp]
      have h12 := h1.add h_err_lim
      rw [add_zero] at h12
      exact h12
    have h_rhs_lim' :
        Tendsto
          (fun k ↦
            (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
              tauSojourn p.2 * interpW2 w₀ (ε (φ k)) p.1 p.2 * deriv (fun s ↦ ϕ s p.2) p.1) +
              ∫ y, tauSojourn y * interpW2 w₀ (ε (φ k)) 0 y * ϕ 0 y)
          atTop
          (𝓝 ((1 / 2 : ℝ) * ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * deriv (ϕ p.1) p.2)) := by
      simp_rw [h_ident_k]
      exact h_rhs_lim
    exact tendsto_nhds_unique h_lhs_lim h_rhs_lim'

/-- **Convergence to weak solution (`Theorem 4.1` for `v = \tau w`)**: under the same
assumptions, `v(t, x) = \tau(x) w(t, x)` is a weak solution of `(4.3)` with initial data
`v_0(x) = \tau(x) w_0(x)` and weak flux derivative `w_y = \partial_x (v / \tau)`, with
`\partial_y w^{\varepsilon_{\varphi(k)}} \rightharpoonup w_y` weak-$*$ in
`L^\infty((0, \infty) \times \mathbb{R})`. -/
theorem exists_subseq_weakSolutionV {w₀ w₀' : ℝ → ℝ} {C₀ C₁ C₂ : ℝ}
    (hw₀' : ∀ x, HasDerivAt w₀ (w₀' x) x)
    (hC₀ : ∀ x, |w₀ x| ≤ C₀)
    (hC₁ : ∀ x, |w₀' x| ≤ C₁)
    (hC₂ : ∀ x y, |w₀' x - w₀' y| ≤ C₂ * |x - y|)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (w : ℝ → ℝ → ℝ) (w_y : ℝ × ℝ → ℝ),
      StrictMono φ ∧
      (∀ t ≥ 0, ∀ y, |w t y| ≤ C₀) ∧
      LipschitzOnWith (Real.toNNReal ((3 / 2 : ℝ) * C₂ + C₁))
        (fun p : ℝ × ℝ ↦ w p.1 p.2) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) ∧
      AEStronglyMeasurable w_y (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
      (∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))), |w_y p| ≤ C₁) ∧
      (∀ K : Set (ℝ × ℝ), IsCompact K →
        K ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) →
        ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ K,
          |interpW w₀ (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ) ∧
      (∀ g : ℝ × ℝ → ℝ, IntegrableOn g (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume →
        Tendsto
          (fun k ↦ ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
            deriv (interpW w₀ (ε (φ k)) p.1) p.2 * g p)
          atTop
          (𝓝 (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * g p))) ∧
      (∀ y : ℝ, w 0 y = w₀ y) ∧
      IsWeakSolutionV (fun x ↦ tauSojourn x * w₀ x) (fun t x ↦ tauSojourn x * w t x) w_y := by
  obtain ⟨φ, w, w_y, hφ, hw_bdd, hw_lip, hwy_meas, hwy_bdd, hw_unif, hwy_weakStar, hw_init,
    hweakW⟩ := exists_subseq_weakSolutionW hw₀' hC₀ hC₁ hC₂ hε_pos hε_lim
  exact ⟨φ, w, w_y, hφ, hw_bdd, hw_lip, hwy_meas, hwy_bdd, hw_unif, hwy_weakStar, hw_init,
    (isWeakSolutionV_iff w₀ w w_y).mpr hweakW⟩

private lemma w2inf_bounds_of_contDiff_hasCompactSupport {w₀ : ℝ → ℝ}
    (hw₀ : ContDiff ℝ (⊤ : ℕ∞) w₀) (hw₀_supp : HasCompactSupport w₀) :
    ∃ C₀ C₁ C₂ : ℝ,
      (∀ x, HasDerivAt w₀ (deriv w₀ x) x) ∧
      (∀ x, |w₀ x| ≤ C₀) ∧
      (∀ x, |deriv w₀ x| ≤ C₁) ∧
      (∀ x y, |deriv w₀ x - deriv w₀ y| ≤ C₂ * |x - y|) := by
  have hw₀_two : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) w₀ := hw₀.of_le (by simp)
  obtain ⟨hw₀_diff, -, hw₀'_c1⟩ := (contDiff_succ_iff_deriv (n := (1 : WithTop ℕ∞))).mp hw₀_two
  have hw₀'_diff : Differentiable ℝ (deriv w₀) := hw₀'_c1.differentiable one_ne_zero
  have hw₀''_cont : Continuous (deriv (deriv w₀)) := hw₀'_c1.continuous_deriv le_rfl
  obtain ⟨C₀, hC₀⟩ := hw₀_supp.exists_bound_of_continuous hw₀.continuous
  obtain ⟨C₁, hC₁⟩ := hw₀_supp.deriv.exists_bound_of_continuous hw₀'_c1.continuous
  obtain ⟨C₂, hC₂⟩ := hw₀_supp.deriv.deriv.exists_bound_of_continuous hw₀''_cont
  refine ⟨C₀, C₁, C₂, fun x ↦ (hw₀_diff x).hasDerivAt,
    fun x ↦ by simpa [Real.norm_eq_abs] using hC₀ x,
    fun x ↦ by simpa [Real.norm_eq_abs] using hC₁ x, fun x y ↦ ?_⟩
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hw₀'_diff z)
    (fun z _ ↦ hC₂ z) convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using hlip

/-- **Convergence to weak solution (`Theorem 4.1` for `w`, `C_c^\infty(\mathbb{R})`
form)**: given `w_0 \in C_c^\infty(\mathbb{R})` and `\varepsilon_k \to 0^+`, there exist a
subsequence `\varphi`, a globally Lipschitz limit `w \in C^{0,1}([0,\infty) \times \mathbb{R})`,
and `w_y` such that `w^{\varepsilon_{\varphi(k)}} \to w` uniformly on compact subsets of
`[0, \infty) \times \mathbb{R}`, `\partial_y w^{\varepsilon_{\varphi(k)}} \rightharpoonup w_y`
weak-$*$ in `L^\infty((0, \infty) \times \mathbb{R})`, `w(0, y) = w_0(y)`, and
`IsWeakSolutionW w₀ w w_y`. -/
theorem exists_subseq_weakSolutionW_of_contDiff {w₀ : ℝ → ℝ}
    (hw₀ : ContDiff ℝ (⊤ : ℕ∞) w₀) (hw₀_supp : HasCompactSupport w₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (w : ℝ → ℝ → ℝ) (w_y : ℝ × ℝ → ℝ) (K : ℝ≥0),
      StrictMono φ ∧
      LipschitzOnWith K (fun p : ℝ × ℝ ↦ w p.1 p.2) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) ∧
      AEStronglyMeasurable w_y (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
      (∀ Kset : Set (ℝ × ℝ), IsCompact Kset →
        Kset ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) →
        ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ Kset,
          |interpW w₀ (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ) ∧
      (∀ g : ℝ × ℝ → ℝ, IntegrableOn g (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume →
        Tendsto
          (fun k ↦ ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
            deriv (interpW w₀ (ε (φ k)) p.1) p.2 * g p)
          atTop
          (𝓝 (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * g p))) ∧
      (∀ y : ℝ, w 0 y = w₀ y) ∧
      IsWeakSolutionW w₀ w w_y := by
  obtain ⟨C₀, C₁, C₂, hw₀', hC₀, hC₁, hC₂⟩ :=
    w2inf_bounds_of_contDiff_hasCompactSupport hw₀ hw₀_supp
  obtain ⟨φ, w, w_y, hφ, -, hw_lip, hwy_meas, -, hw_unif, hwy_weakStar, hw_init, hweakW⟩ :=
    exists_subseq_weakSolutionW hw₀' hC₀ hC₁ hC₂ hε_pos hε_lim
  exact ⟨φ, w, w_y, Real.toNNReal ((3 / 2 : ℝ) * C₂ + C₁), hφ, hw_lip, hwy_meas, hw_unif,
    hwy_weakStar, hw_init, hweakW⟩

/-- **Convergence to weak solution (`Theorem 4.1` for `v`, `C_c^\infty(\mathbb{R})`
form)**: given `v_0` with `v_0 / \tau \in C_c^\infty(\mathbb{R})` and `\varepsilon_k \to 0^+`,
there exist a subsequence `\varphi`, a globally Lipschitz limit `w`, and `w_y` such that
`v(t, x) = \tau(x) w(t, x)` is a weak solution of `(4.3)` with initial data `v_0`. -/
theorem exists_subseq_weakSolutionV_of_contDiff {v₀ : ℝ → ℝ}
    (hw₀ : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ v₀ x / tauSojourn x))
    (hw₀_supp : HasCompactSupport (fun x ↦ v₀ x / tauSojourn x))
    {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (w : ℝ → ℝ → ℝ) (w_y : ℝ × ℝ → ℝ) (K : ℝ≥0),
      StrictMono φ ∧
      LipschitzOnWith K (fun p : ℝ × ℝ ↦ w p.1 p.2) (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) ∧
      AEStronglyMeasurable w_y (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) ∧
      (∀ Kset : Set (ℝ × ℝ), IsCompact Kset →
        Kset ⊆ Ici (0 : ℝ) ×ˢ (univ : Set ℝ) →
        ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ p ∈ Kset,
          |interpW (fun x ↦ v₀ x / tauSojourn x) (ε (φ k)) p.1 p.2 - w p.1 p.2| < δ) ∧
      (∀ g : ℝ × ℝ → ℝ, IntegrableOn g (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) volume →
        Tendsto
          (fun k ↦ ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
            deriv (interpW (fun x ↦ v₀ x / tauSojourn x) (ε (φ k)) p.1) p.2 * g p)
          atTop
          (𝓝 (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), w_y p * g p))) ∧
      (∀ y : ℝ, w 0 y = v₀ y / tauSojourn y) ∧
      IsWeakSolutionV v₀ (fun t x ↦ tauSojourn x * w t x) w_y := by
  obtain ⟨φ, w, w_y, K, hφ, hw_lip, hwy_meas, hw_unif, hwy_weakStar, hw_init, hweakW⟩ :=
    exists_subseq_weakSolutionW_of_contDiff hw₀ hw₀_supp hε_pos hε_lim
  have hv₀_eq : (fun x ↦ tauSojourn x * (v₀ x / tauSojourn x)) = v₀ :=
    funext fun x ↦ mul_div_cancel₀ _ (tauSojourn_ne_zero x)
  have hweakV := (isWeakSolutionV_iff (fun x ↦ v₀ x / tauSojourn x) w w_y).mpr hweakW
  rw [hv₀_eq] at hweakV
  exact ⟨φ, w, w_y, K, hφ, hw_lip, hwy_meas, hw_unif, hwy_weakStar, hw_init, hweakV⟩

/-- Unconditional non-degenerate non-vacuity witness for `Theorem 4.1`: using the smooth
compactly supported probability datum `bumpCounterexampleW0` (which has `w_0'(0) \neq 0`), there
exist weak solutions `w` of `(4.1)` and `v = \tau w` of `(4.3)` with `w(0, 0) > 0`
and `w(0, 3) = 0`. -/
theorem exists_nondegenerate_weakSolution :
    ∃ (w₀ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (w_y : ℝ × ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) w₀ ∧
      HasCompactSupport w₀ ∧
      (∀ x, 0 ≤ w₀ x) ∧
      (∫ y, tauSojourn y * w₀ y) = 1 ∧
      deriv w₀ 0 ≠ 0 ∧
      0 < w 0 0 ∧
      w 0 3 = 0 ∧
      IsWeakSolutionW w₀ w w_y ∧
      IsWeakSolutionV (fun x ↦ tauSojourn x * w₀ x) (fun t x ↦ tauSojourn x * w t x) w_y := by
  obtain ⟨φ, w, w_y, K, -, -, -, -, -, hw_init, hweakW⟩ :=
    exists_subseq_weakSolutionW_of_contDiff
      contDiff_bumpCounterexampleW0 hasCompactSupport_bumpCounterexampleW0
      (ε := fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) (fun k ↦ by positivity)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨bumpCounterexampleW0, w, w_y, contDiff_bumpCounterexampleW0,
    hasCompactSupport_bumpCounterexampleW0, bumpCounterexampleW0_nonneg,
    integral_tau_mul_bumpCounterexampleW0, deriv_bumpCounterexampleW0_zero_pos.ne',
    (hw_init 0).symm ▸ bumpCounterexampleW0_zero_pos,
    (hw_init 3).trans bumpCounterexampleW0_three, hweakW,
    (isWeakSolutionV_iff bumpCounterexampleW0 w w_y).mpr hweakW⟩

end ConvergenceToWeakSolution

end Papers.arxiv_2302_06275
