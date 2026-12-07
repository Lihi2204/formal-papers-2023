module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Nenna, Paul Pegon, "Convergence rate
   of entropy-regularized multi-marginal optimal transport costs", arXiv:2307.03023v3,
   https://arxiv.org/abs/2307.03023, DOI: https://doi.org/10.4153/s0008414x24000257. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2307_03023.GapLemma

import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Bounded Hausdorff Density on Submanifolds and Chart Pushforward Estimates

This module formalizes the bounded Hausdorff density condition $\mu \in L^\infty(\mathcal{H}^d_X)$
used in Theorem 3.7 (`upper_bound_refined`) and Proposition 4.2 (`prop_lower_bound`) of Nenna
and Pegon (2024), *Convergence rate of entropy-regularized multi-marginal optimal transport costs*,
together with bi-Lipschitz chart pushforward inequalities relating $\mu$, $\mathcal{H}^d$,
and Lebesgue volume on $\mathbb{R}^d$, as well as product pushforward bounds along the diagonalized
signature charts `SignatureChart` from `GapLemma`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2307_03023

/-! ### Bounded Hausdorff Density `MemLinftyHausdorff` -/

section MemLinftyHausdorff

/-- A measure `μ` on `ℝ^N` belongs to `L^∞(ℋ^d_X)` (`MemLinftyHausdorff d X μ`) if it is
absolutely continuous with respect to `(μH[d]).restrict X` with `L^∞` density `f`. -/
def MemLinftyHausdorff {N : ℕ} (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin N)))
    (μ : Measure (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin N) → ℝ≥0∞,
    μ = ((μH[(d : ℝ)]).restrict X).withDensity f ∧
    eLpNorm f ⊤ ((μH[(d : ℝ)]).restrict X) ≠ ⊤

/-- Definitional unfolding of `MemLinftyHausdorff`. -/
theorem memLinftyHausdorff_iff {N : ℕ} (d : ℕ) (X : Set (EuclideanSpace ℝ (Fin N)))
    (μ : Measure (EuclideanSpace ℝ (Fin N))) :
    MemLinftyHausdorff d X μ ↔
      ∃ f : EuclideanSpace ℝ (Fin N) → ℝ≥0∞,
        μ = ((μH[(d : ℝ)]).restrict X).withDensity f ∧
        eLpNorm f ⊤ ((μH[(d : ℝ)]).restrict X) ≠ ⊤ :=
  Iff.rfl

/-- If `μ ∈ L^∞(ℋ^d_X)`, then `μ ≤ M • (μH[d]).restrict X` for a finite constant `M : ℝ≥0`. -/
theorem MemLinftyHausdorff.exists_le_smul_restrict {N : ℕ}
    {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))}
    {μ : Measure (EuclideanSpace ℝ (Fin N))} (hμ : MemLinftyHausdorff d X μ) :
    ∃ M : ℝ≥0, μ ≤ (M : ℝ≥0∞) • (μH[(d : ℝ)]).restrict X := by
  rcases hμ with ⟨f, rfl, hf_top⟩
  let ν : Measure (EuclideanSpace ℝ (Fin N)) := (μH[(d : ℝ)]).restrict X
  set B : ℝ≥0∞ := eLpNorm f ⊤ ν
  have hf_meas : AEStronglyMeasurable f ν := aestronglyMeasurable_of_eLpNorm_ne_top hf_top
  have hae : ∀ᵐ x ∂ν, f x ≤ B := by
    have h : ∀ᵐ x ∂ν, ‖f x‖ₑ ≤ eLpNormEssSup f ν := ae_le_eLpNormEssSup
    simpa only [B, eLpNorm_exponent_top hf_meas, eNorm_eq_self] using h
  refine ⟨B.toNNReal, ?_⟩
  rw [ENNReal.coe_toNNReal hf_top]
  calc
    ν.withDensity f ≤ ν.withDensity (fun _ ↦ B) := withDensity_mono hae
    _ = B • ν := by
      ext s hs
      rw [withDensity_apply _ hs, lintegral_const, smul_apply, smul_eq_mul,
        Measure.restrict_apply_univ]

/-- Any measure `μ` in `L^∞(ℋ^d_X)` is dominated by a constant multiple of `μH[d]`. -/
theorem MemLinftyHausdorff.exists_le_smul_hausdorffMeasure {N : ℕ}
    {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))}
    {μ : Measure (EuclideanSpace ℝ (Fin N))} (hμ : MemLinftyHausdorff d X μ) :
    ∃ M : ℝ≥0, μ ≤ (M : ℝ≥0∞) • μH[(d : ℝ)] := by
  obtain ⟨M, hle⟩ := hμ.exists_le_smul_restrict
  exact ⟨M, hle.trans (smul_mono_right _ Measure.restrict_le_self)⟩

/-- If `μ` is dominated by `(M : ℝ≥0∞) • (μH[d]).restrict X` and `(μH[d]).restrict X` is
`σ`-finite, then `μ ∈ L^∞(ℋ^d_X)`. -/
theorem memLinftyHausdorff_of_le_smul_restrict {N : ℕ}
    {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))}
    {μ : Measure (EuclideanSpace ℝ (Fin N))}
    [SigmaFinite ((μH[(d : ℝ)]).restrict X)]
    {M : ℝ≥0} (hle : μ ≤ (M : ℝ≥0∞) • (μH[(d : ℝ)]).restrict X) :
    MemLinftyHausdorff d X μ := by
  let ν : Measure (EuclideanSpace ℝ (Fin N)) := (μH[(d : ℝ)]).restrict X
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hle
  have : SigmaFinite μ := by
    have : SigmaFinite ((M : ℝ≥0∞) • ν) :=
      ⟨⟨{ set := spanningSets ν, set_mem := fun _ ↦ Set.mem_univ _,
          finite := fun i ↦ ENNReal.mul_lt_top ENNReal.coe_ne_top.lt_top
            (measure_spanningSets_lt_top ν i),
          spanning := iUnion_spanningSets ν }⟩⟩
    exact Measure.sigmaFinite_of_le ((M : ℝ≥0∞) • ν) hle
  have hwd : ν.withDensity (μ.rnDeriv ν) = μ := Measure.withDensity_rnDeriv_eq μ ν hac
  have hm : Measurable (μ.rnDeriv ν) := Measure.measurable_rnDeriv μ ν
  have hae : ∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ (M : ℝ≥0∞) := by
    by_contra hnot
    rw [ae_iff] at hnot
    let S : Set (EuclideanSpace ℝ (Fin N)) := {x | ¬μ.rnDeriv ν x ≤ (M : ℝ≥0∞)}
    have hS_meas : MeasurableSet S := (hm measurableSet_Iic).compl
    have hS_pos : 0 < ν S := pos_iff_ne_zero.mpr hnot
    have h_iSup : ⨆ n : ℕ, ν (S ∩ spanningSets ν n) = ν S := by
      have h1 := Measure.iSup_restrict_spanningSets (μ := ν) S
      have h2 : ∀ n : ℕ, ν.restrict (spanningSets ν n) S = ν (S ∩ spanningSets ν n) := fun n ↦
        Measure.restrict_apply hS_meas
      simpa only [h2] using h1
    have hpos_ex : ∃ n : ℕ, 0 < ν (S ∩ spanningSets ν n) := by
      by_contra hall
      push Not at hall
      have hzero : ∀ n : ℕ, ν (S ∩ spanningSets ν n) = 0 :=
        fun n ↦ le_antisymm (hall n) (by positivity)
      have hνS : ν S = 0 := by rw [← h_iSup]; simp [hzero]
      exact hS_pos.ne' hνS
    obtain ⟨n, hn_pos⟩ := hpos_ex
    let T := S ∩ spanningSets ν n
    have hT_meas : MeasurableSet T := hS_meas.inter (measurableSet_spanningSets ν n)
    have hT_lt : ν T < ⊤ :=
      lt_of_le_of_lt (measure_mono inter_subset_right) (measure_spanningSets_lt_top ν n)
    have h_rn_le : ∫⁻ x in T, μ.rnDeriv ν x ∂ν ≤ (M : ℝ≥0∞) * ν T := by
      calc
        ∫⁻ x in T, μ.rnDeriv ν x ∂ν = μ T := Measure.setLIntegral_rnDeriv hac T
        _ ≤ ((M : ℝ≥0∞) • ν) T := hle T
        _ = (M : ℝ≥0∞) * ν T := by simp
    have h_const_lt : (M : ℝ≥0∞) * ν T < ∫⁻ x in T, μ.rnDeriv ν x ∂ν := by
      have h1 : (M : ℝ≥0∞) * ν T = ∫⁻ _ in T, (M : ℝ≥0∞) ∂ν := (setLIntegral_const T _).symm
      rw [h1]
      have hlt_ae : ∀ᵐ x ∂ν, x ∈ T → (M : ℝ≥0∞) < μ.rnDeriv ν x :=
        ae_of_all ν fun x hx ↦ not_le.mp hx.1
      have h_int_ne_top : (∫⁻ _ in T, (M : ℝ≥0∞) ∂ν) ≠ ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top hT_lt.ne
      exact setLIntegral_strict_mono hT_meas hn_pos.ne' hm h_int_ne_top hlt_ae
    exact not_lt_of_ge h_rn_le h_const_lt
  have hlt : eLpNorm (μ.rnDeriv ν) ⊤ ν ≠ ⊤ := by
    rw [eLpNorm_exponent_top hm.aemeasurable.aestronglyMeasurable]
    refine ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := M))
      (eLpNormEssSup_le_of_ae_eNorm_bound (C := (M : ℝ≥0∞)) ?_)
    exact hae.mono fun x hx ↦ by simpa only [eNorm_eq_self] using hx
  exact ⟨μ.rnDeriv ν, hwd.symm, hlt⟩

end MemLinftyHausdorff

/-! ### Bi-Lipschitz Chart Pushforward Bounds -/

section ChartPushforward

/-- On `ℝ^d`, `μH[d]` equals `c_d⁻¹ • volume` for a finite constant `c_d⁻¹ : ℝ≥0`. -/
private lemma hausdorffMeasure_eq_smul_volume (d : ℕ) :
    ∃ C : ℝ≥0, (μH[(d : ℝ)] : Measure (EuclideanSpace ℝ (Fin d))) = (C : ℝ≥0∞) • volume := by
  let k : ℝ≥0 :=
    Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d]
  have hk0 : k ≠ 0 := Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero d
  refine ⟨k⁻¹, ?_⟩
  have hdef : (μHE[d] : Measure (EuclideanSpace ℝ (Fin d))) = k • μH[(d : ℝ)] :=
    Measure.euclideanHausdorffMeasure_def d
  have hvol : (μHE[d] : Measure (EuclideanSpace ℝ (Fin d))) = volume :=
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume d
  rw [← hvol, hdef]
  ext s _
  simp only [smul_apply, smul_eq_mul, ENNReal.coe_inv hk0, ENNReal.smul_def]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hk0) ENNReal.coe_ne_top,
    one_mul]

/-- For a measure `μ ∈ L^∞(ℋ^d_X)` and a bi-Lipschitz chart `ψ : W ∩ X → Ω ⊆ ℝ^d` with
inverse `ψ_inv : Ω → W ∩ X`, the pushforward of `μ.restrict (W ∩ X)` by `ψ` is bounded by a
constant multiple of Lebesgue volume `volume.restrict Ω`. -/
theorem map_restrict_le_smul_volume_of_memLinftyHausdorff {N d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin N))} (hX_meas : MeasurableSet X)
    {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ : MemLinftyHausdorff d X μ)
    {W : Set (EuclideanSpace ℝ (Fin N))} (hW : IsOpen W)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d)}
    {ψ_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {L_inv : ℝ≥0} (hψ_inv_lip : LipschitzOnWith L_inv ψ_inv Ω)
    (hmaps : MapsTo ψ (W ∩ X) Ω) (hleft : LeftInvOn ψ_inv ψ (W ∩ X))
    (hψ_cont : ContinuousOn ψ W) :
    ∃ C : ℝ≥0, ((μ.restrict (W ∩ X)).map ψ : Measure (EuclideanSpace ℝ (Fin d))) ≤
      (C : ℝ≥0∞) • volume.restrict Ω := by
  obtain ⟨M, hM⟩ := hμ.exists_le_smul_hausdorffMeasure
  obtain ⟨Cd, hCd⟩ := hausdorffMeasure_eq_smul_volume d
  refine ⟨M * L_inv ^ d * Cd, ?_⟩
  have hWX_meas : MeasurableSet (W ∩ X) := hW.measurableSet.inter hX_meas
  have hψ_aemeas : AEMeasurable ψ (μ.restrict (W ∩ X)) :=
    (hψ_cont.mono inter_subset_left).aemeasurable hWX_meas
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hψ_aemeas hs, Measure.restrict_apply' hWX_meas,
    smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  let t : Set (EuclideanSpace ℝ (Fin d)) := s ∩ Ω
  have hpre_sub : ψ ⁻¹' s ∩ (W ∩ X) ⊆ ψ_inv '' t := fun x ⟨hx_pre, hx_WX⟩ ↦
    ⟨ψ x, ⟨hx_pre, hmaps hx_WX⟩, hleft hx_WX⟩
  have h_haus_le : μH[(d : ℝ)] (ψ_inv '' t) ≤ (L_inv : ℝ≥0∞) ^ d * μH[(d : ℝ)] t := by
    simpa only [ENNReal.rpow_natCast] using
      ((hψ_inv_lip.mono inter_subset_right).hausdorffMeasure_image_le (Nat.cast_nonneg d))
  calc
    μ (ψ ⁻¹' s ∩ (W ∩ X))
      ≤ ((M : ℝ≥0∞) • μH[(d : ℝ)]) (ψ ⁻¹' s ∩ (W ∩ X)) := hM _
    _ ≤ ((M : ℝ≥0∞) • μH[(d : ℝ)]) (ψ_inv '' t) := by
        simp only [smul_apply, smul_eq_mul]
        exact mul_le_mul_right (measure_mono hpre_sub) _
    _ = (M : ℝ≥0∞) * μH[(d : ℝ)] (ψ_inv '' t) := rfl
    _ ≤ (M : ℝ≥0∞) * ((L_inv : ℝ≥0∞) ^ d * μH[(d : ℝ)] t) := mul_le_mul_right h_haus_le _
    _ = (M : ℝ≥0∞) * ((L_inv : ℝ≥0∞) ^ d * ((Cd : ℝ≥0∞) * volume t)) := by
        rw [hCd]; rfl
    _ = ((M * L_inv ^ d * Cd : ℝ≥0) : ℝ≥0∞) * volume (s ∩ Ω) := by
        simp only [t, ENNReal.coe_mul, ENNReal.coe_pow]
        ring

/-- Variant of `map_restrict_le_smul_volume_of_memLinftyHausdorff` without assuming
`MeasurableSet X` when `μ` is restricted directly to an open subset `W` and supported on `X`
(`μ Xᶜ = 0`). -/
theorem map_restrict_open_le_smul_volume_of_memLinftyHausdorff {N d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin N))} {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ : MemLinftyHausdorff d X μ) (hμX : μ Xᶜ = 0)
    {W : Set (EuclideanSpace ℝ (Fin N))} (hW : IsOpen W)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d)}
    {ψ_inv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)}
    {L_inv : ℝ≥0} (hψ_inv_lip : LipschitzOnWith L_inv ψ_inv Ω)
    (hmaps : MapsTo ψ (W ∩ X) Ω) (hleft : LeftInvOn ψ_inv ψ (W ∩ X))
    (hψ_cont : ContinuousOn ψ W) :
    ∃ C : ℝ≥0, ((μ.restrict W).map ψ : Measure (EuclideanSpace ℝ (Fin d))) ≤
      (C : ℝ≥0∞) • volume.restrict Ω := by
  obtain ⟨M, hM⟩ := hμ.exists_le_smul_hausdorffMeasure
  obtain ⟨Cd, hCd⟩ := hausdorffMeasure_eq_smul_volume d
  refine ⟨M * L_inv ^ d * Cd, ?_⟩
  have hψ_aemeas : AEMeasurable ψ (μ.restrict W) := hψ_cont.aemeasurable hW.measurableSet
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hψ_aemeas hs, Measure.restrict_apply' hW.measurableSet,
    smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  let t : Set (EuclideanSpace ℝ (Fin d)) := s ∩ Ω
  have hnull : μ ((ψ ⁻¹' s ∩ W) ∩ Xᶜ) = 0 := measure_mono_null inter_subset_right hμX
  have h_eq_inter : μ (ψ ⁻¹' s ∩ W) = μ (ψ ⁻¹' s ∩ (W ∩ X)) := by
    have hsplit : μ (ψ ⁻¹' s ∩ W) ≤ μ (ψ ⁻¹' s ∩ (W ∩ X)) + μ ((ψ ⁻¹' s ∩ W) ∩ Xᶜ) := by
      calc
        μ (ψ ⁻¹' s ∩ W)
          ≤ μ ((ψ ⁻¹' s ∩ (W ∩ X)) ∪ ((ψ ⁻¹' s ∩ W) ∩ Xᶜ)) := measure_mono fun x hx ↦ by
            by_cases hxX : x ∈ X
            · exact Or.inl ⟨hx.1, hx.2, hxX⟩
            · exact Or.inr ⟨hx, hxX⟩
        _ ≤ _ := measure_union_le _ _
    rw [hnull, add_zero] at hsplit
    exact le_antisymm hsplit (measure_mono fun x hx ↦ ⟨hx.1, hx.2.1⟩)
  have hpre_sub : ψ ⁻¹' s ∩ (W ∩ X) ⊆ ψ_inv '' t := fun x ⟨hx_pre, hx_WX⟩ ↦
    ⟨ψ x, ⟨hx_pre, hmaps hx_WX⟩, hleft hx_WX⟩
  have h_haus_le : μH[(d : ℝ)] (ψ_inv '' t) ≤ (L_inv : ℝ≥0∞) ^ d * μH[(d : ℝ)] t := by
    simpa only [ENNReal.rpow_natCast] using
      ((hψ_inv_lip.mono inter_subset_right).hausdorffMeasure_image_le (Nat.cast_nonneg d))
  calc
    μ (ψ ⁻¹' s ∩ W) = μ (ψ ⁻¹' s ∩ (W ∩ X)) := h_eq_inter
    _ ≤ ((M : ℝ≥0∞) • μH[(d : ℝ)]) (ψ ⁻¹' s ∩ (W ∩ X)) := hM _
    _ ≤ ((M : ℝ≥0∞) • μH[(d : ℝ)]) (ψ_inv '' t) := by
        simp only [smul_apply, smul_eq_mul]
        exact mul_le_mul_right (measure_mono hpre_sub) _
    _ = (M : ℝ≥0∞) * μH[(d : ℝ)] (ψ_inv '' t) := rfl
    _ ≤ (M : ℝ≥0∞) * ((L_inv : ℝ≥0∞) ^ d * μH[(d : ℝ)] t) := mul_le_mul_right h_haus_le _
    _ = ((M * L_inv ^ d * Cd : ℝ≥0) : ℝ≥0∞) * volume (s ∩ Ω) := by
        rw [hCd]
        simp only [t, smul_apply, smul_eq_mul, ENNReal.coe_mul, ENNReal.coe_pow]
        ring

end ChartPushforward

/-! ### Product Pushforward Along `SignatureChart` -/

section ProductPushforward

/-- Monotonicity of finite product measures `Measure.pi` with respect to coordinatewise order
for `σ`-finite measures. -/
private lemma measure_pi_mono {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {μ ν : ∀ i, Measure (α i)}
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] (h : ∀ i, μ i ≤ ν i) :
    Measure.pi μ ≤ Measure.pi ν := by
  classical
  let d : ∀ i, α i → ℝ≥0∞ := fun i ↦ (μ i).rnDeriv (ν i)
  have h_eq : ∀ i, (ν i).withDensity (d i) = μ i := fun i ↦
    Measure.withDensity_rnDeriv_eq (μ i) (ν i) (Measure.absolutelyContinuous_of_le (h i))
  have hm : ∀ i, Measurable (d i) := fun i ↦ Measure.measurable_rnDeriv (μ i) (ν i)
  have hle_one : ∀ i, ∀ᵐ x ∂ν i, d i x ≤ 1 := fun i ↦ Measure.rnDeriv_le_one_of_le (h i)
  have hprod : (Measure.pi ν).withDensity (fun x ↦ ∏ i, d i (x i)) = Measure.pi μ := by
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    rw [withDensity_apply _ (MeasurableSet.univ_pi ht)]
    calc
      ∫⁻ x in Set.univ.pi t, ∏ i, d i (x i) ∂Measure.pi ν
        = ∫⁻ x, ∏ i, (Set.indicator (t i) (d i)) (x i) ∂Measure.pi ν := by
            rw [← lintegral_indicator (MeasurableSet.univ_pi ht)]
            refine lintegral_congr fun x ↦ ?_
            by_cases hx : x ∈ Set.univ.pi t
            · rw [Set.indicator_of_mem hx]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [Set.indicator_of_mem (hx i (mem_univ i))]
            · rw [Set.indicator_of_notMem hx]
              rw [Set.mem_univ_pi] at hx
              push Not at hx
              rcases hx with ⟨i, hi⟩
              exact (Finset.prod_eq_zero (Finset.mem_univ i)
                (Set.indicator_of_notMem hi _)).symm
      _ = ∏ i, ∫⁻ x, Set.indicator (t i) (d i) x ∂ν i :=
            TauCeti.lintegral_fintype_prod_eq_prod ν fun i ↦ (hm i).indicator (ht i)
      _ = ∏ i, μ i (t i) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [lintegral_indicator (ht i), ← withDensity_apply _ (ht i), h_eq i]
  have hae_prod : (fun x ↦ ∏ i, d i (x i)) ≤ᵐ[Measure.pi ν] 1 := by
    have hcoord : ∀ i, ∀ᵐ x ∂Measure.pi ν, d i (x i) ≤ 1 := fun i ↦
      Measure.quasiMeasurePreserving_eval ν i |>.ae (hle_one i)
    filter_upwards [ae_all_iff.mpr hcoord] with x hx
    exact Finset.prod_le_one fun i _ ↦ hx i
  calc
    Measure.pi μ = (Measure.pi ν).withDensity (fun x ↦ ∏ i, d i (x i)) := hprod.symm
    _ ≤ (Measure.pi ν).withDensity 1 := withDensity_mono hae_prod
    _ = Measure.pi ν := withDensity_one

/-- `Measure.pi` scales multilinearly under `ℝ≥0∞`-scalar multiplication on each factor. -/
private lemma measure_pi_smul {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (c : ι → ℝ≥0∞) (μ : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (c i • μ i)] :
    Measure.pi (fun i ↦ c i • μ i) = (∏ i : ι, c i) • Measure.pi μ := by
  refine Measure.pi_eq fun s _ ↦ ?_
  simp only [smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib]

/-- Pushforward of `volume` along a continuous linear equivalence between locally compact,
second-countable, finite-dimensional additive groups equals a nonnegative scalar multiple of
`volume` on the codomain by Haar uniqueness (`Measure.isAddLeftInvariant_eq_smul`). -/
private lemma map_continuousLinearEquiv_volume_eq_smul {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    [Measure.IsAddHaarMeasure (volume : Measure F)]
    (L : E ≃L[ℝ] F) :
    ∃ C : ℝ≥0, (volume : Measure E).map L = (C : ℝ≥0∞) • (volume : Measure F) := by
  have : ((volume : Measure E).map L).IsAddHaarMeasure :=
    ContinuousLinearEquiv.isAddHaarMeasure_map L volume
  refine ⟨Measure.addHaarScalarFactor ((volume : Measure E).map L) volume, ?_⟩
  exact Measure.isAddLeftInvariant_eq_smul ((volume : Measure E).map L) volume

/-- **Product pushforward bound along `SignatureChart`**: given probability measures `μ i`
supported in `X i` with bounded Hausdorff density `MemLinftyHausdorff (d i) (X i) (μ i)`, and a
diagonalizing chart `chart : SignatureChart d X K c φ xbar dPlus dMinus dZero` from `GapLemma`,
the pushforward of `(Measure.pi μ).restrict chart.U` under `chart.u` is dominated by a constant
multiple `(C : ℝ≥0∞) • volume` on `ℝ^{d⁺} × ℝ^{d⁻} × ℝ^{d⁰}`. -/
theorem map_pi_restrict_signatureChart_le_smul_volume {m N dPlus dMinus dZero : ℕ}
    {d : Fin m → ℕ} {X K : Fin m → Set (EuclideanSpace ℝ (Fin N))}
    {μ : Fin m → Measure (EuclideanSpace ℝ (Fin N))}
    [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, MemLinftyHausdorff (d i) (X i) (μ i))
    (hμX : ∀ i, μ i (X i)ᶜ = 0)
    {c : (Fin m → EuclideanSpace ℝ (Fin N)) → ℝ}
    {φ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ}
    {xbar : Fin m → EuclideanSpace ℝ (Fin N)}
    (chart : SignatureChart d X K c φ xbar dPlus dMinus dZero) :
    ∃ C : ℝ≥0,
      ((Measure.pi μ).restrict chart.U).map chart.u ≤
        (C : ℝ≥0∞) • (volume : Measure
          (EuclideanSpace ℝ (Fin dPlus) ×
            EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero))) := by
  obtain ⟨W', R', ψ', ψ_inv', Q, u₀, hchart', hU_sub, hu_eq⟩ :=
    chart.factors_through_localCharts
  let E := ∀ i : Fin m, EuclideanSpace ℝ (Fin (d i))
  let F := EuclideanSpace ℝ (Fin dPlus) ×
    EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero)
  have h_coord_push : ∀ i : Fin m, ∃ Cᵢ : ℝ≥0,
      ((μ i).restrict (W' i)).map (ψ' i) ≤
        (Cᵢ : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin (d i)))) := by
    intro i
    have hci := hchart' i
    have hR : 0 < R' i := hci.2.2.1
    have hψ_cont : ContinuousOn (ψ' i) (W' i) := hci.2.2.2.1.continuousOn
    have hψ_inv_c2 : ContDiffOn ℝ 2 (ψ_inv' i) (Metric.ball 0 (2 * R' i)) := hci.2.2.2.2.1
    have hmaps : MapsTo (ψ' i) (W' i ∩ X i) (Metric.ball 0 (R' i)) := hci.2.2.2.2.2.1
    have hleft : LeftInvOn (ψ_inv' i) (ψ' i) (W' i ∩ X i) := hci.2.2.2.2.2.2.2.1
    have hcb_ball :
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d i))) (R' i) ⊆ Metric.ball 0 (2 * R' i) :=
      Metric.closedBall_subset_ball (by linarith)
    have hDf_cont : ContinuousOn (fderiv ℝ (ψ_inv' i)) (Metric.closedBall 0 (R' i)) := by
      have h1 := (hψ_inv_c2.fderivWithin Metric.isOpen_ball.uniqueDiffOn
        (m := 1) (by norm_num)).continuousOn
      exact (h1.mono hcb_ball).congr fun u hu ↦
        (fderivWithin_of_isOpen Metric.isOpen_ball (hcb_ball hu)).symm
    obtain ⟨Bᵢ, hBᵢ⟩ := (isCompact_closedBall 0 (R' i)).exists_bound_of_continuousOn hDf_cont
    let Lᵢ : ℝ≥0 := ⟨max Bᵢ 0, le_max_right Bᵢ 0⟩
    have hψ_inv_lip : LipschitzOnWith Lᵢ (ψ_inv' i) (Metric.ball 0 (R' i)) := by
      refine (convex_ball 0 (R' i)).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
        (fun u hu ↦ (hψ_inv_c2.differentiableOn (𝕜 := ℝ) (by norm_num)).differentiableAt
          (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hu)))
        fun u hu ↦ ?_
      change ‖fderiv ℝ (ψ_inv' i) u‖ ≤ max Bᵢ 0
      exact (hBᵢ u (Metric.ball_subset_closedBall hu)).trans (le_max_left Bᵢ 0)
    obtain ⟨Cᵢ, hCᵢ⟩ := map_restrict_open_le_smul_volume_of_memLinftyHausdorff (hμ i) (hμX i)
      hci.1 hψ_inv_lip hmaps hleft hψ_cont
    exact ⟨Cᵢ, hCᵢ.trans (smul_mono_right _ Measure.restrict_le_self)⟩
  choose C_coord hC_coord using h_coord_push
  let L_lin : E ≃L[ℝ] F := (toTangentProd d).trans Q
  have : Measure.IsAddHaarMeasure (volume : Measure E) := by
    rw [MeasureTheory.volume_pi]; infer_instance
  have hF_haar : Measure.IsAddHaarMeasure (volume : Measure F) := by
    let F_sub := EuclideanSpace ℝ (Fin dMinus) × EuclideanSpace ℝ (Fin dZero)
    have hsub : Measure.IsAddHaarMeasure (volume : Measure F_sub) := by
      rw [Measure.volume_eq_prod]; infer_instance
    change Measure.IsAddHaarMeasure (volume : Measure (EuclideanSpace ℝ (Fin dPlus) × F_sub))
    rw [Measure.volume_eq_prod]; infer_instance
  obtain ⟨C_lin, hC_lin⟩ := map_continuousLinearEquiv_volume_eq_smul L_lin
  let C_prod : ℝ≥0 := ∏ i : Fin m, C_coord i
  refine ⟨C_prod * C_lin, ?_⟩
  let ν : Measure (Fin m → EuclideanSpace ℝ (Fin N)) := (Measure.pi μ).restrict (Set.univ.pi W')
  have hle_nu : (Measure.pi μ).restrict chart.U ≤ ν := Measure.restrict_mono hU_sub le_rfl
  let ψProd : (Fin m → EuclideanSpace ℝ (Fin N)) → E := fun x i ↦ ψ' i (x i)
  have hν_eq : ν = Measure.pi (fun i ↦ (μ i).restrict (W' i)) := by
    simpa [ν] using Measure.restrict_pi_pi μ W'
  have hψProd_aemeas : ∀ i : Fin m, AEMeasurable (ψ' i) ((μ i).restrict (W' i)) := fun i ↦
    (hchart' i).2.2.2.1.continuousOn.aemeasurable (hchart' i).1.measurableSet
  have hψProd_joint : AEMeasurable ψProd ν := by
    rw [hν_eq]
    exact AEMeasurable.of_eval fun i ↦
      (hψProd_aemeas i).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
  have hU_meas : MeasurableSet chart.U := chart.isOpen_U.measurableSet
  have hstep1_fun : ∀ x ∈ chart.U, chart.u x = L_lin (ψProd x) - u₀ := fun x hx ↦
    hu_eq x hx
  have hU_map_eq : ((Measure.pi μ).restrict chart.U).map chart.u =
      (((Measure.pi μ).restrict chart.U).map ψProd).map (fun y ↦ L_lin y - u₀) := by
    have hcont : Continuous (fun y : E ↦ L_lin y - u₀) := L_lin.continuous.sub continuous_const
    have hψ_U : AEMeasurable ψProd ((Measure.pi μ).restrict chart.U) :=
      hψProd_joint.mono_measure hle_nu
    rw [AEMeasurable.map_map_of_aemeasurable hcont.measurable.aemeasurable hψ_U]
    exact Measure.map_congr ((ae_restrict_mem hU_meas).mono fun x hx ↦ hstep1_fun x hx)
  have hψ_U_le_nu : ((Measure.pi μ).restrict chart.U).map ψProd ≤ ν.map ψProd :=
    Measure.map_mono_of_aemeasurable hle_nu hψProd_joint
  have hnu_psi : ν.map ψProd ≤ (C_prod : ℝ≥0∞) • (volume : Measure E) := by
    rw [hν_eq]
    have hsf_smul : ∀ i : Fin m, SigmaFinite
        ((C_coord i : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin (d i))))) := fun i ↦
      ⟨⟨{ set := spanningSets volume,
          set_mem := fun _ ↦ mem_univ _,
          finite := fun k ↦ by
            simpa only [smul_apply, smul_eq_mul] using
              ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_spanningSets_lt_top volume k),
          spanning := iUnion_spanningSets volume }⟩⟩
    have hsf_map : ∀ i : Fin m, SigmaFinite (((μ i).restrict (W' i)).map (ψ' i)) := fun i ↦
      Measure.sigmaFinite_of_le
        ((C_coord i : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin (d i))))) (hC_coord i)
    rw [Measure.pi_map_pi hψProd_aemeas]
    refine (measure_pi_mono hC_coord).trans_eq ?_
    rw [measure_pi_smul (fun i ↦ (C_coord i : ℝ≥0∞)) (fun _ ↦ (volume : Measure _)),
      ← MeasureTheory.volume_pi]
    simp [C_prod]
  have hshift_eq : (volume : Measure F).map (fun z ↦ z - u₀) = (volume : Measure F) := by
    have heq : (fun z : F ↦ z - u₀) = ((-u₀) + ·) := funext fun z ↦ by
      rw [sub_eq_neg_add]
    rw [heq, MeasureTheory.map_add_left_eq_self]
  have hcont_aff : Continuous (fun y : E ↦ L_lin y - u₀) :=
    L_lin.continuous.sub continuous_const
  have hsub_meas : Measurable (fun z : F ↦ z - u₀) :=
    (continuous_id.sub continuous_const).measurable
  calc
    ((Measure.pi μ).restrict chart.U).map chart.u
      = (((Measure.pi μ).restrict chart.U).map ψProd).map (fun y ↦ L_lin y - u₀) := hU_map_eq
    _ ≤ (ν.map ψProd).map (fun y ↦ L_lin y - u₀) :=
        Measure.map_mono hψ_U_le_nu hcont_aff.measurable
    _ ≤ ((C_prod : ℝ≥0∞) • (volume : Measure E)).map (fun y ↦ L_lin y - u₀) :=
        Measure.map_mono hnu_psi hcont_aff.measurable
    _ = (C_prod : ℝ≥0∞) • ((volume : Measure E).map (fun y ↦ L_lin y - u₀)) :=
        Measure.map_smul (C_prod : ℝ≥0∞) hcont_aff.aemeasurable
    _ = (C_prod : ℝ≥0∞) • (((volume : Measure E).map L_lin).map (fun z : F ↦ z - u₀)) := by
        rw [Measure.map_map hsub_meas L_lin.continuous.measurable]
        rfl
    _ = (C_prod : ℝ≥0∞) • (((C_lin : ℝ≥0∞) • (volume : Measure F)).map (fun z : F ↦ z - u₀)) := by
        rw [hC_lin]
    _ = (C_prod : ℝ≥0∞) • ((C_lin : ℝ≥0∞) • ((volume : Measure F).map (fun z : F ↦ z - u₀))) := by
        rw [Measure.map_smul (C_lin : ℝ≥0∞) hsub_meas.aemeasurable]
    _ = ((C_prod * C_lin : ℝ≥0) : ℝ≥0∞) • (volume : Measure F) := by
        rw [hshift_eq, smul_smul, ENNReal.coe_mul]

end ProductPushforward

end Papers.arxiv_2307_03023
