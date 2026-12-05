module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15822.EquivalenceOfNotions
public import Papers.arxiv_2307_15822.FourPointLargeA
public import Papers.arxiv_2307_15822.SixPointLargeA
public import Papers.arxiv_2307_15822.ZUniversalOptimality
public import TauCeti.Analysis.CompletelyMonotone.Basic

import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation

/-!
# Main Results, Completely Monotone Extensions, Infinite Restatements, and `A₂` Scaling

Formalizes the headline results and Section 1 synthesis of Hardin and Tenpas, *Universally Optimal
Periodic Configurations in the Plane* (`arXiv:2307.15822v4`), proved under standard Lean axioms:

* Bernstein completely monotone extension (`main.tex` line 214) in both the closed-half-line form
  `isOptimalConfig_of_isContinuousCompletelyMonotoneOnIoi` and the open-half-line singular-kernel
  form `periodicEnergy_le_of_isCompletelyMonotoneOnIoi` via `TauCeti.RepresentsLaplace` /
  `TauCeti.RepresentsLaplaceOnIoi` and Tonelli's theorem.
* Scale and linear-isometry invariance of periodic universal optimality
  (`isLatticeUniversallyOptimal_smul`, `isUniversallyOptimalLattice_smul`,
  `isLatticeUniversallyOptimal_map`, `isUniversallyOptimalLattice_map`).
* Exact covolumes of `hexLatticeA2`, `rectLatticeL`, and `rotHexLattice`.
* Headline Theorem `mainThm` (`\label{mainThm}`, `main.tex` line 271), its completely monotone
  and infinite-configuration restatements (`main.tex` line 327), and the open `A₂` conjecture
  equivalence with its four scaling families (`ω^*_{m²}`, `ω^*_{2m²}`, `ω^*_{3m²}`, `ω^*_{6m²}`,
  `main.tex` lines 236–267).
-/

public section

namespace Papers.arxiv_2307_15822

noncomputable section

open Filter MeasureTheory Module Submodule
open scoped ENNReal InnerProductSpace NNReal Pointwise

/-! ### 1. Bernstein Completely Monotone Extensions (`main.tex` line 214) -/

section CompletelyMonotoneExtensions

private lemma countable_of_isZLattice {d : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    Countable Λ :=
  have := ZLattice.module_free ℝ Λ
  (Module.Free.chooseBasis ℤ Λ).repr.toEquiv.countable_iff.mpr inferInstance

private lemma measure_singleton_zero_eq_zero {d : ℕ} {f : ℝ → ℝ} (hf : IsRapidDecay d f)
    {μ : Measure ℝ≥0} (hrep : TauCeti.RepresentsLaplaceOnIoi μ f) :
    μ ({0} : Set ℝ≥0) = 0 := by
  obtain ⟨_, s, hs_gt, C, _, R, _, hdecay⟩ := hf
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs_gt
  have hle (r : ℝ) (hr : max R 1 ≤ r) :
      μ ({0} : Set ℝ≥0) ≤ ENNReal.ofReal (C * r ^ (-s)) := by
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hr)
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    calc
      μ ({0} : Set ℝ≥0)
          = ∫⁻ _p in ({0} : Set ℝ≥0), (1 : ℝ≥0∞) ∂μ := by rw [setLIntegral_const, one_mul]
      _ = ∫⁻ p in ({0} : Set ℝ≥0), ENNReal.ofReal (Real.exp (-(r ^ 2 * (p : ℝ)))) ∂μ := by
          refine setLIntegral_congr_fun (measurableSet_singleton 0) fun p hp ↦ ?_
          rw [Set.mem_singleton_iff.mp hp]; simp
      _ ≤ ∫⁻ p, ENNReal.ofReal (Real.exp (-(r ^ 2 * (p : ℝ)))) ∂μ :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ p, Real.exp (-(r ^ 2 * (p : ℝ))) ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal (hrep.integrable hr2_pos)
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
      _ = ENNReal.ofReal (f (r ^ 2)) := by
          rw [hrep.eq_laplaceTransform hr2_pos, TauCeti.laplaceTransform_apply]
      _ ≤ ENNReal.ofReal (C * r ^ (-s)) :=
          ENNReal.ofReal_le_ofReal (hdecay r ((le_max_left R 1).trans hr))
  have htend : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (C * r ^ (-s))) atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hs_pos).const_mul C
  exact le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (eventually_atTop.mpr ⟨max R 1, hle⟩))

private lemma ae_pos_of_representsLaplaceOnIoi {d : ℕ} {f : ℝ → ℝ} (hf : IsRapidDecay d f)
    {μ : Measure ℝ≥0} (hrep : TauCeti.RepresentsLaplaceOnIoi μ f) :
    ∀ᵐ p : ℝ≥0 ∂μ, 0 < p := by
  rw [ae_iff, ← measure_singleton_zero_eq_zero hf hrep]
  congr 1; ext p; simp [pos_iff_ne_zero]

private lemma ofReal_periodizePotential_eq_lintegral {d : ℕ} {f : ℝ → ℝ} (hf : IsRapidDecay d f)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {μ : Measure ℝ≥0} (hrep : TauCeti.RepresentsLaplaceOnIoi μ f)
    {x : EuclideanSpace ℝ (Fin d)}
    (hmatch : ∀ v : Λ, ENNReal.ofReal (f (‖x + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2)) =
      ∫⁻ p : ℝ≥0, ENNReal.ofReal (Real.exp (-(‖x + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2 *
        (p : ℝ)))) ∂μ) :
    ENNReal.ofReal (periodizePotential f Λ x) =
      ∫⁻ p : ℝ≥0, ENNReal.ofReal (gaussianPeriodicPotential (p : ℝ) Λ x) ∂μ ∧
    AEMeasurable (fun p : ℝ≥0 ↦ ENNReal.ofReal (gaussianPeriodicPotential (p : ℝ) Λ x)) μ := by
  have := countable_of_isZLattice Λ
  have := hrep.sigmaFinite
  have hmeas_term (v : Λ) : Measurable fun p : ℝ≥0 ↦
      ENNReal.ofReal (Real.exp (-(‖x + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2 * (p : ℝ)))) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.comp
        ((continuous_const.mul continuous_subtype_val).neg)).measurable)
  have hmeas_sum : Measurable fun p : ℝ≥0 ↦
      ∑' v : Λ, ENNReal.ofReal (Real.exp (-(‖x + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2 *
        (p : ℝ)))) := by
    simp_rw [tsum_eq_iSup_sum]
    exact .iSup fun s ↦ s.measurable_fun_sum fun v _ ↦ hmeas_term v
  have hae_eq : (fun p : ℝ≥0 ↦ ENNReal.ofReal (gaussianPeriodicPotential (p : ℝ) Λ x)) =ᵐ[μ]
      fun p : ℝ≥0 ↦ ∑' v : Λ,
        ENNReal.ofReal (Real.exp (-(‖x + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2 * (p : ℝ)))) := by
    filter_upwards [ae_pos_of_representsLaplaceOnIoi hf hrep] with p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := hp
    rw [gaussianPeriodicPotential_def, periodizePotential_def,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
        (by simpa only [gaussianPeriodicPotential_def, periodizePotential_def] using
          summable_gaussianPeriodicPotential hp_pos Λ x)]
    exact tsum_congr fun v ↦ by congr 2; ring
  have hae_meas : AEMeasurable
      (fun p : ℝ≥0 ↦ ENNReal.ofReal (gaussianPeriodicPotential (p : ℝ) Λ x)) μ :=
    hmeas_sum.aemeasurable.congr hae_eq.symm
  refine ⟨?_, hae_meas⟩
  rw [periodizePotential_def,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ hf.1 _ (sq_nonneg _))
      (summable_periodizePotential_of_isRapidDecay hf Λ x)]
  simp_rw [hmatch]
  rw [← lintegral_tsum fun v ↦ (hmeas_term v).aemeasurable]
  exact lintegral_congr_ae hae_eq.symm

private lemma ofReal_periodicEnergy_eq_lintegral {d n : ℕ} {f : ℝ → ℝ} (hf : IsRapidDecay d f)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {μ : Measure ℝ≥0} (hrep : TauCeti.RepresentsLaplaceOnIoi μ f)
    (τ : Fin n → EuclideanSpace ℝ (Fin d))
    (hmatch : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i, ∀ v : Λ,
      ENNReal.ofReal (f (‖(τ i - τ j) + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2)) =
        ∫⁻ p : ℝ≥0, ENNReal.ofReal (Real.exp
          (-(‖(τ i - τ j) + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2 * (p : ℝ)))) ∂μ) :
    ENNReal.ofReal (periodicEnergy (periodizePotential f Λ) τ) =
      ∫⁻ p : ℝ≥0, ENNReal.ofReal (periodicEnergy (gaussianPeriodicPotential (p : ℝ) Λ) τ) ∂μ := by
  have hterm (i : Fin n) (j : Fin n) (hj : j ∈ Finset.univ.erase i) :=
    ofReal_periodizePotential_eq_lintegral hf Λ hrep (hmatch i j hj)
  have hpot_nn (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ periodizePotential f Λ x :=
    tsum_nonneg fun _ ↦ hf.1 _ (sq_nonneg _)
  have hgauss_nn (p : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
      0 ≤ gaussianPeriodicPotential (p : ℝ) Λ x :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  rw [periodicEnergy_def, ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun _ _ ↦ hpot_nn _]
  have heq_inner (i : Fin n) :
      ENNReal.ofReal (∑ j ∈ Finset.univ.erase i, periodizePotential f Λ (τ i - τ j)) =
        ∫⁻ p : ℝ≥0, ∑ j ∈ Finset.univ.erase i,
          ENNReal.ofReal (gaussianPeriodicPotential (p : ℝ) Λ (τ i - τ j)) ∂μ := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hpot_nn _,
      lintegral_finsetSum' _ fun j hj ↦ (hterm i j hj).2]
    exact Finset.sum_congr rfl fun j hj ↦ (hterm i j hj).1
  simp_rw [heq_inner]
  rw [← lintegral_finsetSum' _ fun i _ ↦
    Finset.aemeasurable_fun_sum _ fun j hj ↦ (hterm i j hj).2]
  refine lintegral_congr_ae (ae_of_all μ fun p ↦ ?_)
  dsimp only
  rw [periodicEnergy_def, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ hgauss_nn p _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hgauss_nn p _]

/-- **Bernstein Completely Monotone Extension** (`main.tex` line 214, continuous on `[0, ∞)`):
if `ω` is `Λ`-universally optimal and `f : ℝ → ℝ` has `d`-rapid decay, is continuous on `[0, ∞)`,
and is completely monotone on `(0, ∞)`, then `ω` is `F_{f, Λ}`-optimal among all `n`-point
configurations in `ℝ^d`. -/
theorem isOptimalConfig_of_isContinuousCompletelyMonotoneOnIoi {d n : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {ω : Fin n → EuclideanSpace ℝ (Fin d)} (hω : IsLatticeUniversallyOptimal Λ ω)
    {f : ℝ → ℝ} (hf : IsRapidDecay d f) (hcm : TauCeti.IsContinuousCompletelyMonotoneOnIoi f) :
    IsOptimalConfig (periodizePotential f Λ) ω := by
  obtain ⟨μ, hμ⟩ := TauCeti.exists_representsLaplace_of_isContinuousCompletelyMonotoneOnIoi hcm
  have hrep := hμ.representsLaplaceOnIoi
  have hmatch (x : EuclideanSpace ℝ (Fin d)) (v : Λ) :
      ENNReal.ofReal (f (‖x + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2)) =
        ∫⁻ p : ℝ≥0, ENNReal.ofReal (Real.exp
          (-(‖x + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2 * (p : ℝ)))) ∂μ := by
    have := hμ.isFiniteMeasure
    rw [hμ.eq_laplaceTransform (sq_nonneg _), TauCeti.laplaceTransform_apply]
    exact ofReal_integral_eq_lintegral_ofReal (TauCeti.integrable_exp_neg_mul μ (sq_nonneg _))
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  intro ω'
  have hEω := ofReal_periodicEnergy_eq_lintegral hf Λ hrep ω fun _ _ _ v ↦ hmatch _ v
  have hEω' := ofReal_periodicEnergy_eq_lintegral hf Λ hrep ω' fun _ _ _ v ↦ hmatch _ v
  have hle_enn : ENNReal.ofReal (periodicEnergy (periodizePotential f Λ) ω) ≤
      ENNReal.ofReal (periodicEnergy (periodizePotential f Λ) ω') := by
    rw [hEω, hEω']
    refine lintegral_mono_ae ?_
    filter_upwards [ae_pos_of_representsLaplaceOnIoi hf hrep] with p hp
    exact ENNReal.ofReal_le_ofReal (hω (p : ℝ) hp ω')
  have hpot_nn (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ periodizePotential f Λ x :=
    tsum_nonneg fun _ ↦ hf.1 _ (sq_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hpot_nn _)).mp hle_enn

/-- Any two distinct coset representatives in `IsCosetReps Φ Λ ω` have difference outside `Φ`. -/
theorem IsCosetReps.sub_notMem {d κ : ℕ} {Φ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    {ω : Fin κ → EuclideanSpace ℝ (Fin d)} (hω : IsCosetReps Φ Λ ω) {i j : Fin κ}
    (hij : i ≠ j) : ω i - ω j ∉ Φ := fun hsub ↦
  hij ((hω.2 (ω i) (hω.1 i)).unique (by rw [sub_self]; exact zero_mem _) hsub)

/-- **Bernstein Completely Monotone Extension on `(0, ∞)`** (`main.tex` line 214, allowing singular
completely monotone kernels such as Riesz potentials): if `ω` is `Λ`-universally optimal without
`Λ`-collisions and `f : ℝ → ℝ` has `d`-rapid decay and is completely monotone on `(0, ∞)`, then
`ω` has minimal `F_{f, Λ}`-energy among all `n`-point configurations without `Λ`-collisions. -/
theorem periodicEnergy_le_of_isCompletelyMonotoneOnIoi {d n : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))} [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {ω : Fin n → EuclideanSpace ℝ (Fin d)} (hω : IsLatticeUniversallyOptimal Λ ω)
    (hω_sep : ∀ i j : Fin n, i ≠ j → ω i - ω j ∉ Λ)
    {f : ℝ → ℝ} (hf : IsRapidDecay d f) (hcm : TauCeti.IsCompletelyMonotoneOnIoi f)
    {ω' : Fin n → EuclideanSpace ℝ (Fin d)}
    (hω'_sep : ∀ i j : Fin n, i ≠ j → ω' i - ω' j ∉ Λ) :
    periodicEnergy (periodizePotential f Λ) ω ≤ periodicEnergy (periodizePotential f Λ) ω' := by
  obtain ⟨μ, hrep⟩ := TauCeti.exists_representsLaplaceOnIoi_of_isCompletelyMonotoneOnIoi hcm
  have hmatch_of_notMem {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ Λ) (v : Λ) :
      ENNReal.ofReal (f (‖x + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2)) =
        ∫⁻ p : ℝ≥0, ENNReal.ofReal (Real.exp
          (-(‖x + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2 * (p : ℝ)))) ∂μ := by
    have hne : x + (v : EuclideanSpace ℝ (Fin d)) ≠ 0 := fun h0 ↦ hx <| by
      have hx_eq : x = -(v : EuclideanSpace ℝ (Fin d)) := eq_neg_of_add_eq_zero_left h0
      rw [hx_eq]; exact neg_mem v.2
    have hpos : 0 < ‖x + (v : EuclideanSpace ℝ (Fin d))‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    rw [hrep.eq_laplaceTransform hpos, TauCeti.laplaceTransform_apply]
    exact ofReal_integral_eq_lintegral_ofReal (hrep.integrable hpos)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have hEω := ofReal_periodicEnergy_eq_lintegral hf Λ hrep ω fun i j hj v ↦
    hmatch_of_notMem (hω_sep i j (Finset.ne_of_mem_erase hj).symm) v
  have hEω' := ofReal_periodicEnergy_eq_lintegral hf Λ hrep ω' fun i j hj v ↦
    hmatch_of_notMem (hω'_sep i j (Finset.ne_of_mem_erase hj).symm) v
  have hle_enn : ENNReal.ofReal (periodicEnergy (periodizePotential f Λ) ω) ≤
      ENNReal.ofReal (periodicEnergy (periodizePotential f Λ) ω') := by
    rw [hEω, hEω']
    refine lintegral_mono_ae ?_
    filter_upwards [ae_pos_of_representsLaplaceOnIoi hf hrep] with p hp
    exact ENNReal.ofReal_le_ofReal (hω (p : ℝ) hp ω')
  have hpot_nn (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ periodizePotential f Λ x :=
    tsum_nonneg fun _ ↦ hf.1 _ (sq_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hpot_nn _)).mp hle_enn

end CompletelyMonotoneExtensions

/-! ### 2. Scale and Isometry Invariance of Universal Optimality (`main.tex` line 224) -/

section ScaleAndIsometryInvariance

private def isomLatticeEquiv {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) :
    Λ ≃ ↥(Submodule.map (U.toLinearMap.restrictScalars ℤ) Λ) where
  toFun v := ⟨U v.1, ⟨v.1, v.2, rfl⟩⟩
  invFun w := ⟨U.symm w.1, by
    obtain ⟨v, _, heq⟩ := w.2
    change U v = w.1 at heq
    rwa [← heq, LinearIsometryEquiv.symm_apply_apply]⟩
  left_inv v := Subtype.ext (U.symm_apply_apply v.1)
  right_inv w := Subtype.ext (U.apply_symm_apply w.1)

@[simp]
private lemma isomLatticeEquiv_apply_coe {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (v : Λ) :
    ((isomLatticeEquiv U Λ v :
      ↥(Submodule.map (U.toLinearMap.restrictScalars ℤ) Λ)) :
        EuclideanSpace ℝ (Fin d)) = U v.1 := rfl

private lemma map_eq_comap_symm {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) :
    Submodule.map (U.toLinearMap.restrictScalars ℤ) Λ =
      ZLattice.comap ℝ Λ U.symm.toLinearMap := by
  ext x; simp only [Submodule.mem_map, LinearMap.restrictScalars_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe, ZLattice.mem_comap]
  exact ⟨fun ⟨y, hy, heq⟩ ↦ by
    change U.symm x ∈ Λ
    rw [← heq, U.symm_apply_apply]; exact hy,
    fun hx ↦ ⟨U.symm x, hx, U.apply_symm_apply x⟩⟩

private lemma discreteTopology_map_isom {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] :
    DiscreteTopology ↥(Submodule.map (U.toLinearMap.restrictScalars ℤ) Λ) := by
  rw [map_eq_comap_symm U Λ]
  exact ZLattice.comap_discreteTopology ℝ Λ U.symm.continuous U.symm.injective

private lemma isZLattice_map_isom {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    @IsZLattice ℝ _ _ _ _ (Submodule.map (U.toLinearMap.restrictScalars ℤ) Λ)
      (discreteTopology_map_isom U Λ) :=
  @IsZLattice.mk ℝ _ _ _ _ (Submodule.map (U.toLinearMap.restrictScalars ℤ) Λ)
    (discreteTopology_map_isom U Λ) <| by
    rw [map_eq_comap_symm U Λ]
    exact ZLattice.comap_span_top ℝ Λ (IsZLattice.span_top (K := ℝ) (L := Λ)) fun y _ ↦
      ⟨U y, U.symm_apply_apply y⟩

/-- Invariance of `gaussianPeriodicPotential` under a linear isometry equivalence `U`. -/
theorem gaussianPeriodicPotential_map {d : ℕ} (a : ℝ)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    gaussianPeriodicPotential a (Submodule.map (U.toLinearMap.restrictScalars ℤ) Λ) (U x) =
      gaussianPeriodicPotential a Λ x := by
  rw [gaussianPeriodicPotential_def, gaussianPeriodicPotential_def, periodizePotential_def,
    periodizePotential_def, ← (isomLatticeEquiv U Λ).tsum_eq]
  refine tsum_congr fun v ↦ ?_
  rw [isomLatticeEquiv_apply_coe, ← U.map_add, U.norm_map]

/-- Scale invariance of `Λ`-universal optimality under `c • Λ` and `c • ω` (`c ≠ 0`). -/
theorem isLatticeUniversallyOptimal_smul {d n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (ω : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsLatticeUniversallyOptimal (c • Λ) (fun i ↦ c • ω i) ↔
      IsLatticeUniversallyOptimal Λ ω := by
  have hE (a : ℝ) (τ : Fin n → EuclideanSpace ℝ (Fin d)) :
      periodicEnergy (gaussianPeriodicPotential a (c • Λ)) (fun i ↦ c • τ i) =
        periodicEnergy (gaussianPeriodicPotential (a * c ^ 2) Λ) τ := by
    rw [periodicEnergy_def, periodicEnergy_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_sub, ← gaussianPeriodicPotential_scale hc Λ (c • (τ i - τ j)),
      inv_smul_smul₀ hc]
  rw [isLatticeUniversallyOptimal_iff, isLatticeUniversallyOptimal_iff]
  constructor
  · intro h a ha ω'
    have hopt := h (a / c ^ 2) (div_pos ha (sq_pos_of_ne_zero hc))
      (fun i ↦ c • ω' i)
    have hac : (a / c ^ 2) * c ^ 2 = a := div_mul_cancel₀ a (pow_ne_zero 2 hc)
    simpa only [hE, hac] using hopt
  · intro h a ha ω'
    have hopt := h (a * c ^ 2) (mul_pos ha (sq_pos_of_ne_zero hc))
      (fun i ↦ c⁻¹ • ω' i)
    have hrew : (fun i ↦ c • (c⁻¹ • ω' i)) = ω' := funext fun i ↦ smul_inv_smul₀ hc (ω' i)
    have h1 := hE a (fun i ↦ c⁻¹ • ω' i)
    rw [hrew] at h1
    rw [hE, h1]
    exact hopt

/-- Linear-isometry invariance of `Λ`-universal optimality. -/
theorem isLatticeUniversallyOptimal_map {d n : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (ω : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsLatticeUniversallyOptimal (Submodule.map (U.toLinearMap.restrictScalars ℤ) Λ)
        (fun i ↦ U (ω i)) ↔
      IsLatticeUniversallyOptimal Λ ω := by
  have hE (a : ℝ) (τ : Fin n → EuclideanSpace ℝ (Fin d)) :
      periodicEnergy (gaussianPeriodicPotential a
          (Submodule.map (U.toLinearMap.restrictScalars ℤ) Λ)) (fun i ↦ U (τ i)) =
        periodicEnergy (gaussianPeriodicPotential a Λ) τ := by
    rw [periodicEnergy_def, periodicEnergy_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← U.map_sub, gaussianPeriodicPotential_map]
  rw [isLatticeUniversallyOptimal_iff, isLatticeUniversallyOptimal_iff]
  constructor
  · intro h a ha ω'
    simpa only [hE] using h a ha (fun i ↦ U (ω' i))
  · intro h a ha ω'
    have hrew : (fun i ↦ U (U.symm (ω' i))) = ω' := funext fun i ↦ U.apply_symm_apply _
    have h1 := hE a (fun i ↦ U.symm (ω' i))
    rw [hrew] at h1
    rw [hE, h1]
    exact h a ha (fun i ↦ U.symm (ω' i))

private lemma isCosetReps_smul_iff {d κ : ℕ} {c : ℝ} (hc : c ≠ 0)
    (Φ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (ω : Fin κ → EuclideanSpace ℝ (Fin d)) :
    IsCosetReps (c • Φ) (c • Λ) (fun i ↦ c • ω i) ↔ IsCosetReps Φ Λ ω := by
  rw [isCosetReps_iff, isCosetReps_iff]
  constructor
  · rintro ⟨hmem, huniq⟩
    refine ⟨fun i ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨u, hu, heq⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hmem i)
      rwa [← (smul_right_injective _ hc heq)]
    · obtain ⟨i, hi, hi_uniq⟩ := huniq (c • x) (Submodule.smul_mem_pointwise_smul _ _ _ hx)
      refine ⟨i, ?_, fun j hj ↦ hi_uniq j ?_⟩
      · obtain ⟨u, hu, heq⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hi
        rw [← smul_sub] at heq
        rwa [← (smul_right_injective _ hc heq)]
      · dsimp only
        rw [← smul_sub]
        exact Submodule.smul_mem_pointwise_smul _ _ _ hj
  · rintro ⟨hmem, huniq⟩
    refine ⟨fun i ↦ Submodule.smul_mem_pointwise_smul _ _ _ (hmem i), fun x hx ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    obtain ⟨i, hi, hi_uniq⟩ := huniq y hy
    refine ⟨i, ?_, fun j hj ↦ hi_uniq j ?_⟩
    · dsimp only
      rw [← smul_sub]
      exact Submodule.smul_mem_pointwise_smul _ _ _ hi
    · obtain ⟨u, hu, heq⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hj
      rw [← smul_sub] at heq
      rwa [← (smul_right_injective _ hc heq)]

private lemma isCosetReps_map_iff {d κ : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (Φ Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (ω : Fin κ → EuclideanSpace ℝ (Fin d)) :
    IsCosetReps (Submodule.map (U.toLinearMap.restrictScalars ℤ) Φ)
        (Submodule.map (U.toLinearMap.restrictScalars ℤ) Λ) (fun i ↦ U (ω i)) ↔
      IsCosetReps Φ Λ ω := by
  rw [isCosetReps_iff, isCosetReps_iff]
  simp only [Submodule.mem_map, LinearMap.restrictScalars_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨hmem, huniq⟩
    refine ⟨fun i ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨u, hu, heq⟩ := hmem i
      rwa [← U.injective heq]
    · obtain ⟨i, ⟨u, hu, heq⟩, hi_uniq⟩ := huniq (U x) ⟨x, hx, rfl⟩
      refine ⟨i, ?_, fun j hj ↦ hi_uniq j ⟨x - ω j, hj, U.map_sub _ _⟩⟩
      dsimp only
      rw [← U.map_sub] at heq
      rwa [← U.injective heq]
  · rintro ⟨hmem, huniq⟩
    refine ⟨fun i ↦ ⟨ω i, hmem i, rfl⟩, ?_⟩
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨i, hi, hi_uniq⟩ := huniq y hy
    refine ⟨i, ⟨y - ω i, hi, U.map_sub _ _⟩, fun j ⟨u, hu, heq⟩ ↦ hi_uniq j ?_⟩
    rw [← U.map_sub] at heq
    rwa [← U.injective heq]

/-- Scale invariance of `IsUniversallyOptimalLattice` (`main.tex` line 224). -/
theorem isUniversallyOptimalLattice_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) :
    IsUniversallyOptimalLattice (c • Λ) ↔ IsUniversallyOptimalLattice Λ := by
  have hinv : ∀ Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d)), c⁻¹ • (c • Φ) = Φ := fun Φ ↦ by
    ext x; simp only [Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨y, ⟨z, hz, hy⟩, heq⟩ ↦ by rw [← hy, inv_smul_smul₀ hc] at heq; rwa [← heq],
      fun hx ↦ ⟨c • x, ⟨x, hx, rfl⟩, inv_smul_smul₀ hc x⟩⟩
  have hsmul_inv : ∀ Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d)), c • (c⁻¹ • Φ) = Φ := fun Φ ↦ by
    ext x; simp only [Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨y, ⟨z, hz, hy⟩, heq⟩ ↦ by rw [← hy, smul_inv_smul₀ hc] at heq; rwa [← heq],
      fun hx ↦ ⟨c⁻¹ • x, ⟨x, hx, rfl⟩, smul_inv_smul₀ hc x⟩⟩
  have : NeZero c := ⟨hc⟩
  have : NeZero c⁻¹ := ⟨inv_ne_zero hc⟩
  rw [isUniversallyOptimalLattice_iff, isUniversallyOptimalLattice_iff]
  constructor
  · intro h Φ _ _ hΦΛ n ω hω
    have hle : c • Φ ≤ c • Λ := fun _ hx ↦ by
      obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
      exact Submodule.smul_mem_pointwise_smul y c Λ (hΦΛ hy)
    have hcos : IsCosetReps (c • Φ) (c • Λ) (fun i ↦ c • ω i) :=
      (isCosetReps_smul_iff hc Φ Λ ω).mpr hω
    exact (isLatticeUniversallyOptimal_smul hc Φ ω).mp (h (c • Φ) inferInstance hle n _ hcos)
  · intro h Φ _ _ hΦΛ n ω hω
    have hle : c⁻¹ • Φ ≤ Λ := fun _ hx ↦ by
      obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
      obtain ⟨z, hz, hz_eq⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hΦΛ hy)
      rw [← hz_eq, inv_smul_smul₀ hc]
      exact hz
    have hcos : IsCosetReps (c⁻¹ • Φ) Λ (fun i ↦ c⁻¹ • ω i) := by
      simpa only [hinv] using (isCosetReps_smul_iff (inv_ne_zero hc) Φ (c • Λ) ω).mpr hω
    have hopt := h (c⁻¹ • Φ) inferInstance hle n _ hcos
    have hopt' := (isLatticeUniversallyOptimal_smul hc (c⁻¹ • Φ) (fun i ↦ c⁻¹ • ω i)).mpr hopt
    simpa only [hsmul_inv, smul_inv_smul₀ hc] using hopt'

/-- Linear-isometry invariance of `IsUniversallyOptimalLattice`. -/
theorem isUniversallyOptimalLattice_map {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) :
    IsUniversallyOptimalLattice (Submodule.map (U.toLinearMap.restrictScalars ℤ) Λ) ↔
      IsUniversallyOptimalLattice Λ := by
  have hcomp_symm (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) :
      Submodule.map (U.symm.toLinearMap.restrictScalars ℤ)
        (Submodule.map (U.toLinearMap.restrictScalars ℤ) Φ) = Φ := by
    ext x; simp [Submodule.mem_map]
  have hcomp (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) :
      Submodule.map (U.toLinearMap.restrictScalars ℤ)
        (Submodule.map (U.symm.toLinearMap.restrictScalars ℤ) Φ) = Φ := by
    ext x; simp [Submodule.mem_map]
  rw [isUniversallyOptimalLattice_iff, isUniversallyOptimalLattice_iff]
  constructor
  · intro h Φ _ _ hΦΛ n ω hω
    have := discreteTopology_map_isom U Φ
    exact (isLatticeUniversallyOptimal_map U Φ ω).mp
      (h _ (isZLattice_map_isom U Φ) (Submodule.map_mono hΦΛ) n _
        ((isCosetReps_map_iff U Φ Λ ω).mpr hω))
  · intro h Φ _ _ hΦΛ n ω hω
    have := discreteTopology_map_isom U.symm Φ
    have hle : Submodule.map (U.symm.toLinearMap.restrictScalars ℤ) Φ ≤ Λ := by
      rw [← hcomp_symm Λ]; exact Submodule.map_mono hΦΛ
    have hcos : IsCosetReps (Submodule.map (U.symm.toLinearMap.restrictScalars ℤ) Φ) Λ
        (fun i ↦ U.symm (ω i)) := by
      simpa only [hcomp_symm] using (isCosetReps_map_iff U.symm Φ _ ω).mpr hω
    have hopt := h _ (isZLattice_map_isom U.symm Φ) hle n _ hcos
    have hopt' := (isLatticeUniversallyOptimal_map U _ (fun i ↦ U.symm (ω i))).mpr hopt
    simpa only [hcomp, LinearIsometryEquiv.apply_symm_apply] using hopt'

end ScaleAndIsometryInvariance

/-! ### 3. Covolumes, Headline Theorem (`mainThm`), and Infinite Restatements -/

section CovolumesAndMainThm

/-- Exact covolume `ZLattice.covolume hexLatticeA2 volume = √3 / 2`. -/
@[simp]
theorem covolume_hexLatticeA2 : ZLattice.covolume hexLatticeA2 volume = Real.sqrt 3 / 2 := by
  have hsq : ZLattice.covolume hexLatticeA2 volume ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    rw [hexLatticeA2_def, ZLattice.covolume_span_sq_eq_det_gram a2RealBasis,
      Matrix.det_fin_two]
    simp only [Matrix.gram_apply, a2RealBasis_zero, a2RealBasis_one, inner_vec2]
    ring_nf
  have hcov_pos : 0 ≤ ZLattice.covolume hexLatticeA2 volume :=
    (ZLattice.covolume_pos hexLatticeA2 volume).le
  have hrhs_nn : 0 ≤ Real.sqrt 3 / 2 := by positivity
  exact (sq_eq_sq₀ hcov_pos hrhs_nn).mp hsq

/-- Exact covolume `ZLattice.covolume rectLatticeL volume = √3`. -/
@[simp]
theorem covolume_rectLatticeL : ZLattice.covolume rectLatticeL volume = Real.sqrt 3 := by
  have hdiv := (card_eq_covolume_div_of_isCosetReps rectLatticeL_le_hexLatticeA2
    isCosetReps_omega2Star).2
  rw [covolume_hexLatticeA2, Nat.cast_ofNat] at hdiv
  have hmul : ZLattice.covolume rectLatticeL volume = 2 * (Real.sqrt 3 / 2) :=
    (div_eq_iff (by positivity)).mp hdiv.symm
  linarith

/-- Exact covolume `ZLattice.covolume rotHexLattice volume = √3 / 6`. -/
@[simp]
theorem covolume_rotHexLattice : ZLattice.covolume rotHexLattice volume = Real.sqrt 3 / 6 := by
  have hdiv := (card_eq_covolume_div_of_isCosetReps hexLatticeA2_le_rotHexLattice
    isCosetReps_omega3Star).2
  rw [covolume_hexLatticeA2] at hdiv
  have hpos : 0 < ZLattice.covolume rotHexLattice volume :=
    ZLattice.covolume_pos rotHexLattice volume
  rw [Nat.cast_ofNat] at hdiv
  exact eq_div_of_mul_eq (by norm_num) (by
    have hmul : 3 * ZLattice.covolume rotHexLattice volume = Real.sqrt 3 / 2 := by
      have := congrArg (· * ZLattice.covolume rotHexLattice volume) hdiv
      simpa [div_mul_cancel₀ _ hpos.ne'] using this
    linarith)

/-- **Main Theorem (`\label{mainThm}`, `main.tex` line 271)**:
the configurations `omega4Star` and `omega6Star` are `hexLatticeA2`-universally optimal and
`rectLatticeL`-universally optimal, respectively. -/
theorem mainThm :
    IsLatticeUniversallyOptimal hexLatticeA2 omega4Star ∧
      IsLatticeUniversallyOptimal rectLatticeL omega6Star :=
  ⟨isLatticeUniversallyOptimal_omega4Star, isLatticeUniversallyOptimal_omega6Star⟩

/-- Completely monotone extension of `mainThm` to `hexLatticeA2`-periodic potentials generated by
functions continuous on `[0, ∞)` and completely monotone on `(0, ∞)` with `2`-rapid decay. -/
theorem isOptimalConfig_omega4Star_of_isContinuousCompletelyMonotoneOnIoi {f : ℝ → ℝ}
    (hf : IsRapidDecay 2 f) (hcm : TauCeti.IsContinuousCompletelyMonotoneOnIoi f) :
    IsOptimalConfig (periodizePotential f hexLatticeA2) omega4Star :=
  isOptimalConfig_of_isContinuousCompletelyMonotoneOnIoi isLatticeUniversallyOptimal_omega4Star hf
    hcm

/-- Completely monotone extension of `mainThm` to `rectLatticeL`-periodic potentials generated by
functions continuous on `[0, ∞)` and completely monotone on `(0, ∞)` with `2`-rapid decay. -/
theorem isOptimalConfig_omega6Star_of_isContinuousCompletelyMonotoneOnIoi {f : ℝ → ℝ}
    (hf : IsRapidDecay 2 f) (hcm : TauCeti.IsContinuousCompletelyMonotoneOnIoi f) :
    IsOptimalConfig (periodizePotential f rectLatticeL) omega6Star :=
  isOptimalConfig_of_isContinuousCompletelyMonotoneOnIoi isLatticeUniversallyOptimal_omega6Star hf
    hcm

/-- Singular-kernel completely monotone extension of `mainThm` for `omega4Star` among
`hexLatticeA2`-non-colliding configurations (`main.tex` line 214). -/
theorem periodicEnergy_omega4Star_le_of_isCompletelyMonotoneOnIoi {f : ℝ → ℝ}
    (hf : IsRapidDecay 2 f) (hcm : TauCeti.IsCompletelyMonotoneOnIoi f)
    {ω' : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hω'_sep : ∀ i j : Fin 4, i ≠ j → ω' i - ω' j ∉ hexLatticeA2) :
    periodicEnergy (periodizePotential f hexLatticeA2) omega4Star ≤
      periodicEnergy (periodizePotential f hexLatticeA2) ω' :=
  periodicEnergy_le_of_isCompletelyMonotoneOnIoi isLatticeUniversallyOptimal_omega4Star
    (fun _ _ hij ↦ isCosetReps_omega4Star.sub_notMem hij) hf hcm hω'_sep

/-- Singular-kernel completely monotone extension of `mainThm` for `omega6Star` among
`rectLatticeL`-non-colliding configurations (`main.tex` line 214). -/
theorem periodicEnergy_omega6Star_le_of_isCompletelyMonotoneOnIoi {f : ℝ → ℝ}
    (hf : IsRapidDecay 2 f) (hcm : TauCeti.IsCompletelyMonotoneOnIoi f)
    {ω' : Fin 6 → EuclideanSpace ℝ (Fin 2)}
    (hω'_sep : ∀ i j : Fin 6, i ≠ j → ω' i - ω' j ∉ rectLatticeL) :
    periodicEnergy (periodizePotential f rectLatticeL) omega6Star ≤
      periodicEnergy (periodizePotential f rectLatticeL) ω' :=
  periodicEnergy_le_of_isCompletelyMonotoneOnIoi isLatticeUniversallyOptimal_omega6Star
    (fun _ _ hij ↦ isCosetReps_omega6Star.sub_notMem hij) hf hcm hω'_sep

/-- **Infinite-Configuration Restatement for `omega4Star`** (`main.tex` line 327):
`(1 / 2) A₂` (`latticeConfig ((2 : ℝ)⁻¹ • hexLatticeA2)`) is universally optimal at density
`8 / √3` among all `4`-point `hexLatticeA2`-periodic configurations. -/
theorem isInfiniteUniversallyOptimalAmong_omega4Star :
    IsInfiniteUniversallyOptimalAmong (8 / Real.sqrt 3)
      {C | ∃ ω' : Fin 4 → EuclideanSpace ℝ (Fin 2), C = periodicConfig hexLatticeA2 ω'}
      (latticeConfig ((2 : ℝ)⁻¹ • hexLatticeA2)) := by
  have : NeZero ((2 : ℝ)⁻¹) := ⟨by norm_num⟩
  have hsub : hexLatticeA2 ≤ (2 : ℝ)⁻¹ • hexLatticeA2 := fun x hx ↦ by
    rw [Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨(2 : ℕ) • x, nsmul_mem hx 2, by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num⟩
  have hper := isLatticeUniversallyOptimal_omega4Star.isInfiniteUniversallyOptimalAmong
    (by decide : 1 ≤ 2) (by decide : 1 ≤ 4)
  have hdens : ((4 : ℕ) : ℝ) / ZLattice.covolume hexLatticeA2 volume = 8 / Real.sqrt 3 := by
    rw [covolume_hexLatticeA2]; ring
  rw [hdens, periodicConfig_eq_latticeConfig_of_isCosetReps hsub isCosetReps_omega4Star] at hper
  exact hper

/-- **Infinite-Configuration Restatement for `omega6Star`** (`main.tex` line 327):
`(1 / √3) R_{-π/6} A₂` (`latticeConfig rotHexLattice`) is universally optimal at density `2 √3`
among all `6`-point `rectLatticeL`-periodic configurations. -/
theorem isInfiniteUniversallyOptimalAmong_omega6Star :
    IsInfiniteUniversallyOptimalAmong (2 * Real.sqrt 3)
      {C | ∃ ω' : Fin 6 → EuclideanSpace ℝ (Fin 2), C = periodicConfig rectLatticeL ω'}
      (latticeConfig rotHexLattice) := by
  have hper := isLatticeUniversallyOptimal_omega6Star.isInfiniteUniversallyOptimalAmong
    (by decide : 1 ≤ 2) (by decide : 1 ≤ 6)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hdens : ((6 : ℕ) : ℝ) / ZLattice.covolume rectLatticeL volume = 2 * Real.sqrt 3 := by
    rw [covolume_rectLatticeL]; field_simp [hs3_ne]; rw [hsq3]; norm_num
  rw [hdens, periodicConfig_eq_latticeConfig_of_isCosetReps rectLatticeL_le_rotHexLattice
    isCosetReps_omega6Star] at hper
  exact hper

/-- Infinite-configuration restatement for the base case `omega2Star`: `A₂` is universally optimal
at density `2 / √3` among all `2`-point `L`-periodic configurations. -/
theorem isInfiniteUniversallyOptimalAmong_omega2Star :
    IsInfiniteUniversallyOptimalAmong (2 / Real.sqrt 3)
      {C | ∃ ω' : Fin 2 → EuclideanSpace ℝ (Fin 2), C = periodicConfig rectLatticeL ω'}
      (latticeConfig hexLatticeA2) := by
  have hper := isLatticeUniversallyOptimal_omega2Star.isInfiniteUniversallyOptimalAmong
    (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
  have hdens : ((2 : ℕ) : ℝ) / ZLattice.covolume rectLatticeL volume = 2 / Real.sqrt 3 := by
    rw [covolume_rectLatticeL]; simp
  rw [hdens, periodicConfig_eq_latticeConfig_of_isCosetReps rectLatticeL_le_hexLatticeA2
    isCosetReps_omega2Star] at hper
  exact hper

/-- Infinite-configuration restatement for the base case `omega3Star`: `(1 / √3) R_{-π/6} A₂` is
universally optimal at density `2 √3` among all `3`-point `A₂`-periodic configurations. -/
theorem isInfiniteUniversallyOptimalAmong_omega3Star :
    IsInfiniteUniversallyOptimalAmong (2 * Real.sqrt 3)
      {C | ∃ ω' : Fin 3 → EuclideanSpace ℝ (Fin 2), C = periodicConfig hexLatticeA2 ω'}
      (latticeConfig rotHexLattice) := by
  have hper := isLatticeUniversallyOptimal_omega3Star.isInfiniteUniversallyOptimalAmong
    (by decide : 1 ≤ 2) (by decide : 1 ≤ 3)
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hdens : ((3 : ℕ) : ℝ) / ZLattice.covolume hexLatticeA2 volume = 2 * Real.sqrt 3 := by
    rw [covolume_hexLatticeA2]; field_simp [hs3_ne]; rw [hsq3]; norm_num
  rw [hdens, periodicConfig_eq_latticeConfig_of_isCosetReps hexLatticeA2_le_rotHexLattice
    isCosetReps_omega3Star] at hper
  exact hper

end CovolumesAndMainThm

/-! ### 4. Open `A₂` Conjecture Equivalence & Four-Family Scaling (`main.tex` lines 236–267) -/

section A2ScalingEquivalences

private lemma hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
private lemma hs3_ne : Real.sqrt 3 ≠ 0 := hs3_pos.ne'

private lemma hexLatticeA2_le_inv_smul {m : ℕ} (hm : 0 < m) :
    hexLatticeA2 ≤ (m : ℝ)⁻¹ • hexLatticeA2 := fun x hx ↦ by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨m • x, nsmul_mem hx m, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]⟩

private lemma rectLatticeL_le_inv_smul_hexLatticeA2 {m : ℕ} (hm : 0 < m) :
    rectLatticeL ≤ (m : ℝ)⁻¹ • hexLatticeA2 :=
  rectLatticeL_le_hexLatticeA2.trans (hexLatticeA2_le_inv_smul hm)

private lemma hexLatticeA2_le_inv_smul_rotHexLattice {m : ℕ} (hm : 0 < m) :
    hexLatticeA2 ≤ (m : ℝ)⁻¹ • rotHexLattice := fun x hx ↦ by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨m • x, nsmul_mem (hexLatticeA2_le_rotHexLattice hx) m, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]⟩

private lemma rectLatticeL_le_inv_smul_rotHexLattice {m : ℕ} (hm : 0 < m) :
    rectLatticeL ≤ (m : ℝ)⁻¹ • rotHexLattice :=
  rectLatticeL_le_hexLatticeA2.trans (hexLatticeA2_le_inv_smul_rotHexLattice hm)

private lemma smul_map_smul_comm {c : ℝ}
    (U : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) :
    (Real.sqrt 3)⁻¹ • Submodule.map (U.toLinearMap.restrictScalars ℤ) (c • Λ) =
      c • ((Real.sqrt 3)⁻¹ • Submodule.map (U.toLinearMap.restrictScalars ℤ) Λ) := by
  ext x; simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_map,
    LinearMap.restrictScalars_apply, LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨w, ⟨y, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(Real.sqrt 3)⁻¹ • U z, ⟨U z, ⟨z, hz, rfl⟩, rfl⟩, by
      rw [map_smul, smul_comm]⟩
  · rintro ⟨w, ⟨y, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    exact ⟨U (c • z), ⟨c • z, ⟨z, hz, rfl⟩, rfl⟩, by
      rw [map_smul, smul_comm]⟩

private lemma rot2_add_apply (θ₁ θ₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2 θ₁ (rot2 θ₂ x) = rot2 (θ₁ + θ₂) x := by
  change (rot2 θ₁ * rot2 θ₂) x = rot2 (θ₁ + θ₂) x
  rw [rot2_add]

private lemma isCosetReps_rot_family_iff
    {Φ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} {m κ : ℕ}
    (ω : Fin κ → EuclideanSpace ℝ (Fin 2)) :
    IsCosetReps
        ((Real.sqrt 3) • Submodule.map ((rot2 (Real.pi / 6)).toLinearMap.restrictScalars ℤ) Φ)
        ((m : ℝ)⁻¹ • hexLatticeA2) ω ↔
      IsCosetReps Φ ((m : ℝ)⁻¹ • rotHexLattice)
        (fun i ↦ (Real.sqrt 3)⁻¹ • rot2 (-Real.pi / 6) (ω i)) := by
  have hsub1 := inv_sqrt_three_rot_neg_pi_div_six_comp Φ
  have hsub2 : (Real.sqrt 3)⁻¹ •
      Submodule.map ((rot2 (-Real.pi / 6)).toLinearMap.restrictScalars ℤ)
        ((m : ℝ)⁻¹ • hexLatticeA2) = (m : ℝ)⁻¹ • rotHexLattice := by
    rw [smul_map_smul_comm, inv_sqrt_three_rot_neg_pi_div_six_hexLatticeA2]
  have heq : IsCosetReps
      ((Real.sqrt 3)⁻¹ • Submodule.map ((rot2 (-Real.pi / 6)).toLinearMap.restrictScalars ℤ)
        ((Real.sqrt 3) • Submodule.map ((rot2 (Real.pi / 6)).toLinearMap.restrictScalars ℤ) Φ))
      ((Real.sqrt 3)⁻¹ • Submodule.map ((rot2 (-Real.pi / 6)).toLinearMap.restrictScalars ℤ)
        ((m : ℝ)⁻¹ • hexLatticeA2))
      (fun i ↦ (Real.sqrt 3)⁻¹ • rot2 (-Real.pi / 6) (ω i)) ↔
        IsCosetReps
          ((Real.sqrt 3) • Submodule.map ((rot2 (Real.pi / 6)).toLinearMap.restrictScalars ℤ) Φ)
          ((m : ℝ)⁻¹ • hexLatticeA2) ω :=
    (isCosetReps_smul_iff (inv_ne_zero hs3_ne) _ _ _).trans
      (isCosetReps_map_iff (rot2 (-Real.pi / 6)) _ _ ω)
  rw [hsub1, hsub2] at heq
  exact heq.symm

/-- **Covolume-Scaled Index Identities for the Four Families** (`main.tex` lines 255–264):
any `IsCosetReps` system for `ω^*_{m²}`, `ω^*_{2m²}`, `ω^*_{3m²}`, or `ω^*_{6m²}` has
cardinality `m²`, `2 m²`, `3 m²`, or `6 m²`, respectively. -/
theorem card_of_isCosetReps_four_families {m : ℕ} (hm : 0 < m) :
    (∀ {κ : ℕ} {ω : Fin κ → EuclideanSpace ℝ (Fin 2)},
      IsCosetReps hexLatticeA2 ((m : ℝ)⁻¹ • hexLatticeA2) ω → κ = m ^ 2) ∧
    (∀ {κ : ℕ} {ω : Fin κ → EuclideanSpace ℝ (Fin 2)},
      IsCosetReps rectLatticeL ((m : ℝ)⁻¹ • hexLatticeA2) ω → κ = 2 * m ^ 2) ∧
    (∀ {κ : ℕ} {ω : Fin κ → EuclideanSpace ℝ (Fin 2)},
      IsCosetReps hexLatticeA2 ((m : ℝ)⁻¹ • rotHexLattice) ω → κ = 3 * m ^ 2) ∧
    (∀ {κ : ℕ} {ω : Fin κ → EuclideanSpace ℝ (Fin 2)},
      IsCosetReps rectLatticeL ((m : ℝ)⁻¹ • rotHexLattice) ω → κ = 6 * m ^ 2) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have : NeZero ((m : ℝ)⁻¹) := ⟨inv_ne_zero hm_ne⟩
  have hcov_inv (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) [DiscreteTopology Λ]
      [IsZLattice ℝ Λ] :
      ZLattice.covolume ((m : ℝ)⁻¹ • Λ) volume = ((m : ℝ)⁻¹) ^ 2 * ZLattice.covolume Λ volume := by
    rw [ZLattice.covolume_smul Λ volume, finrank_euclideanSpace_fin,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
  refine ⟨fun {κ} {_ω} hω ↦ ?_, fun {κ} {_ω} hω ↦ ?_, fun {κ} {_ω} hω ↦ ?_,
      fun {κ} {_ω} hω ↦ ?_⟩
  · have h := (card_eq_covolume_div_of_isCosetReps (hexLatticeA2_le_inv_smul hm) hω).2
    rw [hcov_inv hexLatticeA2, covolume_hexLatticeA2] at h
    have h' : (κ : ℝ) = ((m ^ 2 : ℕ) : ℝ) := by
      push_cast; field_simp [hs3_ne, hm_ne] at h; linarith
    exact_mod_cast h'
  · have h := (card_eq_covolume_div_of_isCosetReps
      (rectLatticeL_le_inv_smul_hexLatticeA2 hm) hω).2
    rw [hcov_inv hexLatticeA2, covolume_rectLatticeL, covolume_hexLatticeA2] at h
    have h' : (κ : ℝ) = ((2 * m ^ 2 : ℕ) : ℝ) := by
      push_cast; field_simp [hs3_ne, hm_ne] at h; linarith
    exact_mod_cast h'
  · have h := (card_eq_covolume_div_of_isCosetReps
      (hexLatticeA2_le_inv_smul_rotHexLattice hm) hω).2
    rw [hcov_inv rotHexLattice, covolume_hexLatticeA2, covolume_rotHexLattice] at h
    have h' : (κ : ℝ) = ((3 * m ^ 2 : ℕ) : ℝ) := by
      push_cast; field_simp [hs3_ne, hm_ne] at h; linarith
    exact_mod_cast h'
  · have h := (card_eq_covolume_div_of_isCosetReps
      (rectLatticeL_le_inv_smul_rotHexLattice hm) hω).2
    rw [hcov_inv rotHexLattice, covolume_rectLatticeL, covolume_rotHexLattice] at h
    have h' : (κ : ℝ) = ((6 * m ^ 2 : ℕ) : ℝ) := by
      push_cast; field_simp [hs3_ne, hm_ne] at h; linarith
    exact_mod_cast h'

/-- **Equivalence with the Open `A₂` Universal Optimality Conjecture** (`main.tex` lines 236–246):
`hexLatticeA2` is universally optimal in the periodic coset-representative sense if and only if
`latticeConfig hexLatticeA2` is universally optimal at density `2 / √3` among all infinite
configurations in `ℝ²`. -/
theorem isUniversallyOptimalLattice_hexLatticeA2_iff_isInfinite :
    IsUniversallyOptimalLattice hexLatticeA2 ↔
      IsInfiniteUniversallyOptimal (2 / Real.sqrt 3) (latticeConfig hexLatticeA2) := by
  have h := isUniversallyOptimalLattice_iff_isInfiniteUniversallyOptimal (by decide : 1 ≤ 2)
    hexLatticeA2
  rw [covolume_hexLatticeA2, inv_div] at h
  exact h

/-- **Converse Four-Family Implications** (`main.tex` lines 255–267):
if `hexLatticeA2` is universally optimal, then for all `m ≥ 1` every member of all four families
`ω^*_{m²}`, `ω^*_{2m²}`, `ω^*_{3m²}`, and `ω^*_{6m²}` is universally optimal with respect to its
periodic lattice. -/
theorem isUniversallyOptimalLattice_hexLatticeA2_implies_four_families
    (hA2 : IsUniversallyOptimalLattice hexLatticeA2) :
    (∀ (m : ℕ), 0 < m → ∀ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin 2)),
      IsCosetReps hexLatticeA2 ((m : ℝ)⁻¹ • hexLatticeA2) ω →
        IsLatticeUniversallyOptimal hexLatticeA2 ω) ∧
    (∀ (m : ℕ), 0 < m → ∀ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin 2)),
      IsCosetReps rectLatticeL ((m : ℝ)⁻¹ • hexLatticeA2) ω →
        IsLatticeUniversallyOptimal rectLatticeL ω) ∧
    (∀ (m : ℕ), 0 < m → ∀ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin 2)),
      IsCosetReps hexLatticeA2 ((m : ℝ)⁻¹ • rotHexLattice) ω →
        IsLatticeUniversallyOptimal hexLatticeA2 ω) ∧
    (∀ (m : ℕ), 0 < m → ∀ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin 2)),
      IsCosetReps rectLatticeL ((m : ℝ)⁻¹ • rotHexLattice) ω →
        IsLatticeUniversallyOptimal rectLatticeL ω) := by
  have hrot : IsUniversallyOptimalLattice rotHexLattice := by
    rw [← inv_sqrt_three_rot_neg_pi_div_six_hexLatticeA2,
      isUniversallyOptimalLattice_smul (inv_ne_zero hs3_ne),
      isUniversallyOptimalLattice_map (rot2 (-Real.pi / 6))]
    exact hA2
  refine ⟨fun m hm κ ω hω ↦ ?_, fun m hm κ ω hω ↦ ?_, fun m hm κ ω hω ↦ ?_,
      fun m hm κ ω hω ↦ ?_⟩
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have : NeZero ((m : ℝ)⁻¹) := ⟨inv_ne_zero hm_ne⟩
    exact ((isUniversallyOptimalLattice_smul (inv_ne_zero hm_ne) hexLatticeA2).mpr hA2)
      hexLatticeA2 inferInstance (hexLatticeA2_le_inv_smul hm) κ ω hω
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have : NeZero ((m : ℝ)⁻¹) := ⟨inv_ne_zero hm_ne⟩
    exact ((isUniversallyOptimalLattice_smul (inv_ne_zero hm_ne) hexLatticeA2).mpr hA2)
      rectLatticeL inferInstance (rectLatticeL_le_inv_smul_hexLatticeA2 hm) κ ω hω
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have : NeZero ((m : ℝ)⁻¹) := ⟨inv_ne_zero hm_ne⟩
    exact ((isUniversallyOptimalLattice_smul (inv_ne_zero hm_ne) rotHexLattice).mpr hrot)
      hexLatticeA2 inferInstance (hexLatticeA2_le_inv_smul_rotHexLattice hm) κ ω hω
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have : NeZero ((m : ℝ)⁻¹) := ⟨inv_ne_zero hm_ne⟩
    exact ((isUniversallyOptimalLattice_smul (inv_ne_zero hm_ne) rotHexLattice).mpr hrot)
      rectLatticeL inferInstance (rectLatticeL_le_inv_smul_rotHexLattice hm) κ ω hω

/-- **Forward Reduction (Family `ω^*_{m²}`)** (`main.tex` lines 257 & 267):
if all `ω^*_{m²}` coset configurations are `A₂`-universally optimal for infinitely many `m > 0`,
then `hexLatticeA2` is universally optimal. -/
theorem isUniversallyOptimalLattice_hexLatticeA2_of_infinite_family1
    (hinf : {m : ℕ | 0 < m ∧ ∀ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin 2)),
      IsCosetReps hexLatticeA2 ((m : ℝ)⁻¹ • hexLatticeA2) ω →
        IsLatticeUniversallyOptimal hexLatticeA2 ω}.Infinite) :
    IsUniversallyOptimalLattice hexLatticeA2 :=
  isUniversallyOptimalLattice_of_infinite_scalings (by decide : 1 ≤ 2) le_rfl hinf

/-- **Forward Reduction (Family `ω^*_{2m²}`)** (`main.tex` lines 259 & 267):
if all `ω^*_{2m²}` coset configurations are `L`-universally optimal for infinitely many `m > 0`,
then `hexLatticeA2` is universally optimal. -/
theorem isUniversallyOptimalLattice_hexLatticeA2_of_infinite_family2
    (hinf : {m : ℕ | 0 < m ∧ ∀ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin 2)),
      IsCosetReps rectLatticeL ((m : ℝ)⁻¹ • hexLatticeA2) ω →
        IsLatticeUniversallyOptimal rectLatticeL ω}.Infinite) :
    IsUniversallyOptimalLattice hexLatticeA2 :=
  isUniversallyOptimalLattice_of_infinite_scalings (by decide : 1 ≤ 2)
    rectLatticeL_le_hexLatticeA2 hinf

/-- **Forward Reduction (Family `ω^*_{3m²}`)** (`main.tex` lines 261 & 267):
if all rotated `ω^*_{3m²}` coset configurations are `A₂`-universally optimal for infinitely many
`m > 0`, then `hexLatticeA2` is universally optimal. -/
theorem isUniversallyOptimalLattice_hexLatticeA2_of_infinite_family3
    (hinf : {m : ℕ | 0 < m ∧ ∀ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin 2)),
      IsCosetReps hexLatticeA2 ((m : ℝ)⁻¹ • rotHexLattice) ω →
        IsLatticeUniversallyOptimal hexLatticeA2 ω}.Infinite) :
    IsUniversallyOptimalLattice hexLatticeA2 := by
  have hrot : IsUniversallyOptimalLattice rotHexLattice :=
    isUniversallyOptimalLattice_of_infinite_scalings (by decide : 1 ≤ 2)
      hexLatticeA2_le_rotHexLattice hinf
  rwa [← inv_sqrt_three_rot_neg_pi_div_six_hexLatticeA2,
    isUniversallyOptimalLattice_smul (inv_ne_zero hs3_ne),
    isUniversallyOptimalLattice_map (rot2 (-Real.pi / 6))] at hrot

/-- **Forward Reduction (Family `ω^*_{6m²}`)** (`main.tex` lines 263 & 267):
if all rotated `ω^*_{6m²}` coset configurations are `L`-universally optimal for infinitely many
`m > 0`, then `hexLatticeA2` is universally optimal. -/
theorem isUniversallyOptimalLattice_hexLatticeA2_of_infinite_family4
    (hinf : {m : ℕ | 0 < m ∧ ∀ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin 2)),
      IsCosetReps rectLatticeL ((m : ℝ)⁻¹ • rotHexLattice) ω →
        IsLatticeUniversallyOptimal rectLatticeL ω}.Infinite) :
    IsUniversallyOptimalLattice hexLatticeA2 := by
  have hrot : IsUniversallyOptimalLattice rotHexLattice :=
    isUniversallyOptimalLattice_of_infinite_scalings (by decide : 1 ≤ 2)
      rectLatticeL_le_rotHexLattice hinf
  rwa [← inv_sqrt_three_rot_neg_pi_div_six_hexLatticeA2,
    isUniversallyOptimalLattice_smul (inv_ne_zero hs3_ne),
    isUniversallyOptimalLattice_map (rot2 (-Real.pi / 6))] at hrot

/-- **Exact `TFAE` Equivalence for the Open `A₂` Universal Optimality Conjecture** (`main.tex`
lines 236–267): universal optimality of `hexLatticeA2` (periodic or infinite at density `2 / √3`)
is equivalent to universal optimality across all `m ≥ 1` (or infinitely many `m > 0`) for each of
the four scaling families `(a)`–`(d)`, including the explicit `(√3 R_{π/6} Φ)` formulations from
lines 261–264. -/
theorem isUniversallyOptimalLattice_hexLatticeA2_equivalences :
    List.TFAE [
      IsUniversallyOptimalLattice hexLatticeA2,
      IsInfiniteUniversallyOptimal (2 / Real.sqrt 3) (latticeConfig hexLatticeA2),
      {m : ℕ | 0 < m ∧ ∀ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin 2)),
        IsCosetReps hexLatticeA2 ((m : ℝ)⁻¹ • hexLatticeA2) ω →
          IsLatticeUniversallyOptimal hexLatticeA2 ω}.Infinite,
      {m : ℕ | 0 < m ∧ ∀ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin 2)),
        IsCosetReps rectLatticeL ((m : ℝ)⁻¹ • hexLatticeA2) ω →
          IsLatticeUniversallyOptimal rectLatticeL ω}.Infinite,
      {m : ℕ | 0 < m ∧ ∀ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin 2)),
        IsCosetReps
          ((Real.sqrt 3) • Submodule.map ((rot2 (Real.pi / 6)).toLinearMap.restrictScalars ℤ)
            hexLatticeA2)
          ((m : ℝ)⁻¹ • hexLatticeA2) ω →
          IsLatticeUniversallyOptimal hexLatticeA2
            (fun i ↦ (Real.sqrt 3)⁻¹ • rot2 (-Real.pi / 6) (ω i))}.Infinite,
      {m : ℕ | 0 < m ∧ ∀ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin 2)),
        IsCosetReps
          ((Real.sqrt 3) • Submodule.map ((rot2 (Real.pi / 6)).toLinearMap.restrictScalars ℤ)
            rectLatticeL)
          ((m : ℝ)⁻¹ • hexLatticeA2) ω →
          IsLatticeUniversallyOptimal rectLatticeL
            (fun i ↦ (Real.sqrt 3)⁻¹ • rot2 (-Real.pi / 6) (ω i))}.Infinite
    ] := by
  have h12 : IsUniversallyOptimalLattice hexLatticeA2 ↔
      IsInfiniteUniversallyOptimal (2 / Real.sqrt 3) (latticeConfig hexLatticeA2) :=
    isUniversallyOptimalLattice_hexLatticeA2_iff_isInfinite
  have h3_eq :
      {m : ℕ | 0 < m ∧ ∀ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin 2)),
        IsCosetReps
          ((Real.sqrt 3) • Submodule.map ((rot2 (Real.pi / 6)).toLinearMap.restrictScalars ℤ)
            hexLatticeA2)
          ((m : ℝ)⁻¹ • hexLatticeA2) ω →
          IsLatticeUniversallyOptimal hexLatticeA2
            (fun i ↦ (Real.sqrt 3)⁻¹ • rot2 (-Real.pi / 6) (ω i))} =
      {m : ℕ | 0 < m ∧ ∀ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin 2)),
        IsCosetReps hexLatticeA2 ((m : ℝ)⁻¹ • rotHexLattice) ω →
          IsLatticeUniversallyOptimal hexLatticeA2 ω} := by
    ext m; simp only [Set.mem_ofPred_eq]; refine and_congr_right fun _hm ↦ ?_
    refine ⟨fun h κ ω hω ↦ ?_, fun h κ ω hω ↦ ?_⟩
    · have h1 := h κ (fun i ↦ (Real.sqrt 3) • rot2 (Real.pi / 6) (ω i)) ?_
      · simpa only [map_smul, rot2_add_apply,
          show (-Real.pi / 6 + Real.pi / 6 : ℝ) = 0 by ring, rot2_zero,
          LinearIsometryEquiv.coe_one, id_eq, smul_smul, inv_mul_cancel₀ hs3_ne,
          one_smul] using h1
      · rw [isCosetReps_rot_family_iff]
        simpa only [map_smul, rot2_add_apply,
          show (-Real.pi / 6 + Real.pi / 6 : ℝ) = 0 by ring, rot2_zero,
          LinearIsometryEquiv.coe_one, id_eq, smul_smul, inv_mul_cancel₀ hs3_ne,
          one_smul] using hω
    · exact h κ _ ((isCosetReps_rot_family_iff ω).mp hω)
  have h4_eq :
      {m : ℕ | 0 < m ∧ ∀ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin 2)),
        IsCosetReps
          ((Real.sqrt 3) • Submodule.map ((rot2 (Real.pi / 6)).toLinearMap.restrictScalars ℤ)
            rectLatticeL)
          ((m : ℝ)⁻¹ • hexLatticeA2) ω →
          IsLatticeUniversallyOptimal rectLatticeL
            (fun i ↦ (Real.sqrt 3)⁻¹ • rot2 (-Real.pi / 6) (ω i))} =
      {m : ℕ | 0 < m ∧ ∀ (κ : ℕ) (ω : Fin κ → EuclideanSpace ℝ (Fin 2)),
        IsCosetReps rectLatticeL ((m : ℝ)⁻¹ • rotHexLattice) ω →
          IsLatticeUniversallyOptimal rectLatticeL ω} := by
    ext m; simp only [Set.mem_ofPred_eq]; refine and_congr_right fun _hm ↦ ?_
    refine ⟨fun h κ ω hω ↦ ?_, fun h κ ω hω ↦ ?_⟩
    · have h1 := h κ (fun i ↦ (Real.sqrt 3) • rot2 (Real.pi / 6) (ω i)) ?_
      · simpa only [map_smul, rot2_add_apply,
          show (-Real.pi / 6 + Real.pi / 6 : ℝ) = 0 by ring, rot2_zero,
          LinearIsometryEquiv.coe_one, id_eq, smul_smul, inv_mul_cancel₀ hs3_ne,
          one_smul] using h1
      · rw [isCosetReps_rot_family_iff]
        simpa only [map_smul, rot2_add_apply,
          show (-Real.pi / 6 + Real.pi / 6 : ℝ) = 0 by ring, rot2_zero,
          LinearIsometryEquiv.coe_one, id_eq, smul_smul, inv_mul_cancel₀ hs3_ne,
          one_smul] using hω
    · exact h κ _ ((isCosetReps_rot_family_iff ω).mp hω)
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 → 3 := fun hA2 ↦ (Set.Ici_infinite 1).mono fun m hm ↦
    ⟨hm, (isUniversallyOptimalLattice_hexLatticeA2_implies_four_families hA2).1 m hm⟩
  tfae_have 3 → 1 := isUniversallyOptimalLattice_hexLatticeA2_of_infinite_family1
  tfae_have 1 → 4 := fun hA2 ↦ (Set.Ici_infinite 1).mono fun m hm ↦
    ⟨hm, (isUniversallyOptimalLattice_hexLatticeA2_implies_four_families hA2).2.1 m hm⟩
  tfae_have 4 → 1 := isUniversallyOptimalLattice_hexLatticeA2_of_infinite_family2
  tfae_have 1 → 5 := fun hA2 ↦ by
    rw [h3_eq]
    exact (Set.Ici_infinite 1).mono fun m hm ↦
      ⟨hm, (isUniversallyOptimalLattice_hexLatticeA2_implies_four_families hA2).2.2.1 m hm⟩
  tfae_have 5 → 1 := fun h ↦
    isUniversallyOptimalLattice_hexLatticeA2_of_infinite_family3 (h3_eq ▸ h)
  tfae_have 1 → 6 := fun hA2 ↦ by
    rw [h4_eq]
    exact (Set.Ici_infinite 1).mono fun m hm ↦
      ⟨hm, (isUniversallyOptimalLattice_hexLatticeA2_implies_four_families hA2).2.2.2 m hm⟩
  tfae_have 6 → 1 := fun h ↦
    isUniversallyOptimalLattice_hexLatticeA2_of_infinite_family4 (h4_eq ▸ h)
  tfae_finish

end A2ScalingEquivalences

end

end Papers.arxiv_2307_15822
