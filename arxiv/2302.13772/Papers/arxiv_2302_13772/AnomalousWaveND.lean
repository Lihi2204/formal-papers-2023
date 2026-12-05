module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Gimperlein, Michael Oberguggenberger,
   "Solutions to semilinear wave equations of very low regularity", arXiv:2302.13772,
   https://arxiv.org/abs/2302.13772, DOI: https://doi.org/10.1016/j.jde.2024.06.019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13772.AnomalousWave1D
public import Papers.arxiv_2302_13772.HigherDimSobolev

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication

/-!
# Stationary Low-Regularity Solutions for Higher-Dimensional Semilinear Wave Equations

This module formalizes the stationary higher-dimensional wave equation results in Section 7
(`\label{sec:ndim}`, lines 641–660) of Heiko Gimperlein and Michael Oberguggenberger,
*"Solutions to semilinear wave equations of very low regularity"* (`arXiv:2302.13772`):

* `stationaryLiftND`, `waveOpND`, `memDistributionSobolevLoc_stationaryLiftND`: stationary lift
  `u(x, t) ≡ u₀(x)` in `𝓓'((⊤ : Opens (SpaceTimeND n)), ℂ)`, wave operator `□ = ∂_t^2 - Δ`,
  and local Sobolev preservation `u₀ ∈ H^s_loc(ℝ^n) → u₀ ⊗ 1 ∈ H^s_loc(ℝ^{n+1})`.
* `singularSupport_radPowTempered`, `singularSupport_stationaryLiftND_radPow`: singular supports
  `\mathrm{sing\,supp}(r^\lambda) = \{0\}` and
  `\mathrm{sing\,supp}(r^\lambda \otimes 1) = \{0\} \times \mathbb{R}`.
* `stationaryLiftND_radPow_solves_NLWnD`, `prop_NLWnD_repaired`, `counterexample_eq_NLWnD_printed`:
  Proposition `\ref{prop:NLWnD}` and Eq. `\eqref{eq:NLWnD}` (`n ≥ 3`, `λ = 2 / (1 - p)`,
  `n < (n - 2) p`), rescaled profile `u_A = A r^λ` solving `□ u_A = u_A^p`, and counterexample at
  `n = 3, p = 4` to the printed 1D coefficient `-λ(λ - 1)`.
* `rem_not_memSobolev_NLWnD`, `counterexample_rem_not_memSobolev_NLWnD_n3_p2`: `Section 7` remark
  `(b)` (line 659), `r^λ ∉ H^s(ℝ^n)` for `4 ≤ n (p - 1)` and counterexample at `n = 3, p = 2`.

Higher-dimensional Lorentz boosts, spatial rotations, and anomalous propagation along arbitrary
noncharacteristic rays (`Section 7`, lines 664–686) are formalized in
`Papers.arxiv_2302_13772.AnomalousWavePropagationND`.

## Source correspondence & formalization notes

`main.tex` (Section 7, lines 641–660):
* Proposition `\ref{prop:NLWnD}` and Eq. `\eqref{eq:NLWnD}` (lines 641–655):
  `stationaryLiftND_radPow_solves_NLWnD`, `prop_NLWnD_repaired`, `counterexample_eq_NLWnD_printed`.
* Remark (b) (line 659): `rem_not_memSobolev_NLWnD`,
  `counterexample_rem_not_memSobolev_NLWnD_n3_p2`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_13772

open Complex Filter FourierTransform LineDeriv MeasureTheory Metric Set TopologicalSpace Topology
open scoped BesselPotentialSpace ContDiff Distributions ENNReal FourierTransform NNReal
  RealInnerProductSpace SchwartzMap

section AnomalousWaveND

private lemma distr_sum_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (T : ι → 𝓓'((⊤ : Opens E), ℂ))
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    (∑ i ∈ s, T i) φ = ∑ i ∈ s, T i φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Spatial basis vector `(e_i, 0)` in `SpaceTimeND n`. -/
def spaceUnitND (n : ℕ) (i : Fin n) : SpaceTimeND n :=
  WithLp.toLp 2 (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))

@[simp]
theorem spaceUnitND_def (n : ℕ) (i : Fin n) :
    spaceUnitND n i = WithLp.toLp 2 (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) :=
  rfl

/-- Time basis vector `(0, 1)` in `SpaceTimeND n`. -/
def timeUnitND (n : ℕ) : SpaceTimeND n :=
  WithLp.toLp 2 ((0 : SpaceND n), (1 : ℝ))

@[simp]
theorem timeUnitND_def (n : ℕ) :
    timeUnitND n = WithLp.toLp 2 ((0 : SpaceND n), (1 : ℝ)) :=
  rfl

/-- Stationary lift of a spatial tempered distribution `u₀ : 𝓢'(SpaceND n, ℂ)` to a
time-independent spacetime distribution `u(x, t) ≡ u₀(x)` in
`𝓓'((⊤ : Opens (SpaceTimeND n)), ℂ)`. -/
def stationaryLiftND (n : ℕ) (u₀ : 𝓢'(SpaceND n, ℂ)) :
    𝓓'((⊤ : Opens (SpaceTimeND n)), ℂ) :=
  Distribution.transportCLM (Ω' := (⊤ : Opens (SpaceTimeND n)))
    (V := (⊤ : Opens (SpaceND n × ℝ)))
    (WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceND n) ℝ) (mapsTo_univ _ _)
    (Distribution.tensorProduct
      (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u₀) constOneDistr1D (by simp))

/-- Scalar multiplication commutes with `stationaryLiftND`. -/
theorem stationaryLiftND_smul (n : ℕ) (c : ℂ) (u₀ : 𝓢'(SpaceND n, ℂ)) :
    stationaryLiftND n (c • u₀) = c • stationaryLiftND n u₀ := by
  unfold stationaryLiftND
  rw [map_smul, Distribution.smul_tensorProduct]
  ext φ; simp [Distribution.transportCLM_apply]

/-- Spatial directional derivative commutes with `stationaryLiftND`. -/
theorem lineDerivOp_space_stationaryLiftND (n : ℕ) (i : Fin n) (u₀ : 𝓢'(SpaceND n, ℂ)) :
    ∂_{spaceUnitND n i} (stationaryLiftND n u₀) =
      stationaryLiftND n (∂_{EuclideanSpace.single i (1 : ℝ)} u₀) := by
  unfold stationaryLiftND
  rw [lineDerivOp_transportCLM]
  have hV : (⊤ : Opens (SpaceND n × ℝ)).carrier ⊆
      (⊤ : Opens (SpaceND n)).carrier ×ˢ (⊤ : Opens ℝ).carrier := by simp
  have htz : Distribution.tensorProduct
      (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u₀)
      (0 : 𝓓'((⊤ : Opens ℝ), ℂ)) hV = 0 := by
    have h := Distribution.tensorProduct_smul
      (S := TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u₀)
      (T := (0 : 𝓓'((⊤ : Opens ℝ), ℂ))) (hV := hV) (0 : ℂ)
    rw [zero_smul ℂ, zero_smul ℂ] at h
    exact h
  rw [show WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceND n) ℝ (spaceUnitND n i) =
      (EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) from rfl,
    Distribution.lineDerivOp_tensorProduct, lineDerivOp_constOneDistr1D, htz, add_zero,
    ← TemperedDistribution.toDistribution_lineDerivOp]

/-- Time directional derivative annihilates `stationaryLiftND`. -/
theorem lineDerivOp_time_stationaryLiftND (n : ℕ) (u₀ : 𝓢'(SpaceND n, ℂ)) :
    ∂_{timeUnitND n} (stationaryLiftND n u₀) = 0 := by
  unfold stationaryLiftND
  rw [lineDerivOp_transportCLM]
  have hV : (⊤ : Opens (SpaceND n × ℝ)).carrier ⊆
      (⊤ : Opens (SpaceND n)).carrier ×ˢ (⊤ : Opens ℝ).carrier := by simp
  have htz : Distribution.tensorProduct
      (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u₀)
      (0 : 𝓓'((⊤ : Opens ℝ), ℂ)) hV = 0 := by
    have h := Distribution.tensorProduct_smul
      (S := TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u₀)
      (T := (0 : 𝓓'((⊤ : Opens ℝ), ℂ))) (hV := hV) (0 : ℂ)
    rw [zero_smul ℂ, zero_smul ℂ] at h
    exact h
  have hzt : Distribution.tensorProduct
      (∂_{(0 : SpaceND n)}
        (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u₀))
      constOneDistr1D hV = 0 := by
    rw [show ∂_{(0 : SpaceND n)}
        (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u₀) = 0 by
      ext φ; rw [Distribution.lineDerivOp_apply_apply]; simp]
    have h := Distribution.smul_tensorProduct
      (S := (0 : 𝓓'((⊤ : Opens (SpaceND n)), ℂ))) (T := constOneDistr1D) (hV := hV) (0 : ℂ)
    rw [zero_smul ℂ, zero_smul ℂ] at h
    exact h
  rw [show WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceND n) ℝ (timeUnitND n) =
      ((0 : SpaceND n), (1 : ℝ)) from rfl,
    Distribution.lineDerivOp_tensorProduct, lineDerivOp_constOneDistr1D, htz, hzt, add_zero,
    map_zero]

/-- The `(n + 1)`-dimensional distributional wave operator `□ = ∂_t^2 - Δ` on
`𝓓'((⊤ : Opens (SpaceTimeND n)), ℂ)`. -/
def waveOpND (n : ℕ) :
    𝓓'((⊤ : Opens (SpaceTimeND n)), ℂ) →ₗ[ℝ] 𝓓'((⊤ : Opens (SpaceTimeND n)), ℂ) where
  toFun U := ∂_{timeUnitND n} (∂_{timeUnitND n} U) -
    ∑ i : Fin n, ∂_{spaceUnitND n i} (∂_{spaceUnitND n i} U)
  map_add' U V := by
    ext φ
    simp only [add_apply, sub_apply, distr_sum_apply, Distribution.lineDerivOp_apply_apply,
      map_neg, neg_neg, Finset.sum_add_distrib]
    ring
  map_smul' r U := by
    ext φ
    simp only [smul_apply, sub_apply, distr_sum_apply, Distribution.lineDerivOp_apply_apply,
      map_neg, neg_neg, RingHom.id_apply, Complex.real_smul, ← Finset.mul_sum]
    ring

/-- Pointwise evaluation of `waveOpND`. -/
theorem waveOpND_apply (n : ℕ) (U : 𝓓'((⊤ : Opens (SpaceTimeND n)), ℂ)) :
    waveOpND n U = ∂_{timeUnitND n} (∂_{timeUnitND n} U) -
      ∑ i : Fin n, ∂_{spaceUnitND n i} (∂_{spaceUnitND n i} U) :=
  rfl

/-- On a stationary lift `u(x, t) ≡ u₀(x)`, `□ u = - stationaryLiftND n (Δ u₀)`. -/
theorem waveOpND_stationaryLiftND (n : ℕ) (u₀ : 𝓢'(SpaceND n, ℂ)) :
    waveOpND n (stationaryLiftND n u₀) = -stationaryLiftND n (laplacianTempered n u₀) := by
  have hzero : ∂_{timeUnitND n} (0 : 𝓓'((⊤ : Opens (SpaceTimeND n)), ℂ)) = 0 := by
    ext φ; rw [Distribution.lineDerivOp_apply_apply]; simp
  have hlift_sum : ∀ (s : Finset (Fin n)) (f : Fin n → 𝓢'(SpaceND n, ℂ)),
      stationaryLiftND n (∑ i ∈ s, f i) = ∑ i ∈ s, stationaryLiftND n (f i) := by
    intro s f; ext φ
    simp only [stationaryLiftND, Distribution.transportCLM_apply,
      Distribution.tensorProduct_apply (D := ℝ), distr_sum_apply,
      Distribution.complexPairing_apply, map_sum, Finset.sum_add_distrib, Finset.mul_sum]
  have hsum : (∑ i : Fin n, ∂_{spaceUnitND n i} (∂_{spaceUnitND n i} (stationaryLiftND n u₀))) =
      stationaryLiftND n (laplacianTempered n u₀) := by
    simp only [lineDerivOp_space_stationaryLiftND, laplacianTempered_def]; rw [hlift_sum]
  rw [waveOpND_apply, lineDerivOp_time_stationaryLiftND, hzero, hsum, zero_sub]

/-! ### Local Sobolev regularity of `stationaryLiftND` -/

private lemma memLp_prod_spacetimeND {n : ℕ} {h₁ : SpaceND n → ℂ} {h₂ : ℝ → ℂ}
    (hh₁ : MemLp h₁ 2 volume) (hh₂ : MemLp h₂ 2 volume) :
    MemLp (fun ξ : SpaceTimeND n ↦ h₁ ξ.ofLp.1 * h₂ ξ.ofLp.2) 2 volume := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceND n) ℝ
  have hprod_meas : AEStronglyMeasurable (fun z : SpaceND n × ℝ ↦ h₁ z.1 * h₂ z.2)
      (volume.prod volume) :=
    (hh₁.aestronglyMeasurable.comp_fst).mul (hh₂.aestronglyMeasurable.comp_snd)
  have hprod_mem : MemLp (fun z : SpaceND n × ℝ ↦ h₁ z.1 * h₂ z.2) 2 (volume.prod volume) := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num)
      (by norm_num) hprod_meas]
    have h1_lt : ∫⁻ x : SpaceND n, ‖h₁ x‖ₑ ^ (2 : ℝ) < ⊤ :=
      (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
        hh₁.aestronglyMeasurable).mp hh₁.eLpNorm_lt_top
    have h2_lt : ∫⁻ y : ℝ, ‖h₂ y‖ₑ ^ (2 : ℝ) < ⊤ :=
      (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
        hh₂.aestronglyMeasurable).mp hh₂.eLpNorm_lt_top
    have hton : ∫⁻ z : SpaceND n × ℝ, ‖h₁ z.1 * h₂ z.2‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) =
        (∫⁻ x : SpaceND n, ‖h₁ x‖ₑ ^ (2 : ℝ)) * ∫⁻ y : ℝ, ‖h₂ y‖ₑ ^ (2 : ℝ) := by
      rw [lintegral_prod _ (hprod_meas.eNorm.pow_const (2 : ℝ))]
      simp only [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2)]
      simp_rw [lintegral_const_mul'' _ (hh₂.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))]
      rw [lintegral_mul_const'' _ (hh₁.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))]
    rw [ENNReal.toReal_ofNat, hton]; exact ENNReal.mul_lt_top h1_lt h2_lt
  have hmp_ofLp : MeasurePreserving (e : SpaceTimeND n → SpaceND n × ℝ) volume volume :=
    WithLp.volume_preserving_ofLp (SpaceND n) ℝ
  have hmem_map : MemLp (fun z : SpaceND n × ℝ ↦ h₁ z.1 * h₂ z.2) 2 (volume.map e) := by
    rw [hmp_ofLp.map_eq, Measure.volume_eq_prod]; exact hprod_mem
  exact (e.toHomeomorph.measurableEmbedding.memLp_map_measure_iff).mp hmem_map

private lemma rpow_neg_half_mul_half_real (y r : ℝ) :
    (1 + y ^ 2) ^ (-r / 2) * (1 + y ^ 2) ^ (r / 2) = 1 := by
  rw [← Real.rpow_add (by positivity)]; simp [neg_div]

private lemma rpow_neg_half_mul_half_complex (y r : ℝ) :
    (((1 + y ^ 2) ^ (-r / 2) : ℝ) : ℂ) * (((1 + y ^ 2) ^ (r / 2) : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, rpow_neg_half_mul_half_real, Complex.ofReal_one]

private lemma mem_closedBall_coords_of_norm_le_nd {n : ℕ} {p : SpaceTimeND n} {R : ℝ}
    (hp : ‖p‖ ≤ R) (hR : 0 ≤ R) :
    p.ofLp.1 ∈ Metric.closedBall (0 : SpaceND n) R ∧
      p.ofLp.2 ∈ Metric.closedBall (0 : ℝ) R := by
  have hsq : ‖p.ofLp.1‖ ^ 2 + ‖p.ofLp.2‖ ^ 2 = ‖p‖ ^ 2 := by
    simpa using (WithLp.prod_norm_sq_eq_of_L2 p).symm
  rw [Metric.mem_closedBall, dist_zero_right, Metric.mem_closedBall, dist_zero_right]
  constructor <;> nlinarith [norm_nonneg p, norm_nonneg p.ofLp.1, norm_nonneg p.ofLp.2,
    sq_nonneg ‖p.ofLp.1‖, sq_nonneg ‖p.ofLp.2‖]

/-- Stationary lift `u(x, t) ≡ u₀(x)` preserves `H^s_loc` regularity from `SpaceND n` to
`SpaceTimeND n`. -/
theorem memDistributionSobolevLoc_stationaryLiftND {n : ℕ} {s : ℝ} (u₀ : 𝓢'(SpaceND n, ℂ))
    (hu₀ : MemDistributionSobolevLoc s
      (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u₀)) :
    MemDistributionSobolevLoc s (stationaryLiftND n u₀) := by
  intro ψ
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceND n) ℝ
  obtain ⟨R₀, hR₀⟩ := ψ.hasCompactSupport.isBounded.subset_closedBall (0 : SpaceTimeND n)
  let R : ℝ := max R₀ 1
  have hcoord_bound : ∀ p ∈ tsupport ψ,
      p.ofLp.1 ∈ Metric.closedBall (0 : SpaceND n) R ∧
        p.ofLp.2 ∈ Metric.closedBall (0 : ℝ) R :=
    fun p hp ↦ mem_closedBall_coords_of_norm_le_nd
      ((by simpa [dist_zero_right] using hR₀ hp : ‖p‖ ≤ R₀).trans (le_max_left R₀ 1))
      (le_trans zero_le_one (le_max_right R₀ 1))
  obtain ⟨χ₁_fun, hχ₁_cd, _, hχ₁_eq1, hχ₁_supp, _⟩ :=
    (isCompact_closedBall (0 : SpaceND n) R).exists_contDiff_cutoff
      (Metric.isOpen_ball (x := (0 : SpaceND n)) (ε := R + 1))
      (Metric.closedBall_subset_ball (by linarith))
  obtain ⟨χ₂_fun, hχ₂_cd, _, hχ₂_eq1, hχ₂_supp, _⟩ :=
    (isCompact_closedBall (0 : ℝ) R).exists_contDiff_cutoff
      (Metric.isOpen_ball (x := (0 : ℝ)) (ε := R + 1))
      (Metric.closedBall_subset_ball (by linarith))
  let χ₁ : 𝓓((⊤ : Opens (SpaceND n)), ℝ) := ⟨χ₁_fun, hχ₁_cd, hχ₁_supp, fun _ _ ↦ trivial⟩
  let χ₂ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨χ₂_fun, hχ₂_cd, hχ₂_supp, fun _ _ ↦ trivial⟩
  have hχ₁_one : ∀ x ∈ Metric.closedBall (0 : SpaceND n) R, χ₁ x = 1 := fun x hx ↦
    Set.mem_singleton_iff.mp (Set.mem_preimage.mp (interior_subset (hχ₁_eq1 hx)))
  have hχ₂_one : ∀ t ∈ Metric.closedBall (0 : ℝ) R, χ₂ t = 1 := fun t ht ↦
    Set.mem_singleton_iff.mp (Set.mem_preimage.mp (interior_subset (hχ₂_eq1 ht)))
  let v₁ : 𝓢'(SpaceND n, ℂ) :=
    realCutoffTempered χ₁ (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u₀)
  have hv₁ : v₁.MemSobolev s 2 := hu₀ χ₁
  rw [memSobolev_two_iff_exists_fourier_fun] at hv₁
  obtain ⟨g₁, hg₁_loc, hg₁_rep, hg₁_mem⟩ := hv₁
  let v₂_s : 𝓢(ℝ, ℂ) := toSchwartzComplex χ₂
  let g₂_s : 𝓢(ℝ, ℂ) := 𝓕 v₂_s
  let g₂ : ℝ → ℂ := g₂_s
  have hg₂_loc : ∀ K : Set ℝ, IsCompact K → MemLp g₂ 2 (volume.restrict K) :=
    fun K _ ↦ (g₂_s.memLp 2 volume).restrict K
  have hg₂_mem : MemLp (fun ξ₂ : ℝ ↦ (1 + ‖ξ₂‖ ^ 2) ^ (|s| / 2) • g₂ ξ₂) 2 volume := by
    have hwt : (fun ξ₂ : ℝ ↦ (((1 + ‖ξ₂‖ ^ 2) ^ (|s| / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
      fun_prop
    refine ((SchwartzMap.smulLeftCLM ℂ
      (fun ξ₂ : ℝ ↦ (((1 + ‖ξ₂‖ ^ 2) ^ (|s| / 2) : ℝ) : ℂ)) g₂_s).memLp 2 volume).ae_eq
      (.of_forall fun ξ₂ ↦ ?_)
    dsimp only; rw [SchwartzMap.smulLeftCLM_apply_apply hwt]; simp [Complex.real_smul, g₂]
  have hH2 : MemLp (fun ξ : SpaceTimeND n ↦
      ((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) • g₁ ξ.ofLp.1) *
        ((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) • g₂ ξ.ofLp.2)) 2 volume :=
    memLp_prod_spacetimeND hg₁_mem hg₂_mem
  let proj₁ : SpaceTimeND n →L[ℝ] SpaceND n :=
    (ContinuousLinearMap.fst ℝ (SpaceND n) ℝ).comp (e : SpaceTimeND n →L[ℝ] SpaceND n × ℝ)
  let proj₂ : SpaceTimeND n →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (SpaceND n) ℝ).comp (e : SpaceTimeND n →L[ℝ] SpaceND n × ℝ)
  let wInv : SpaceTimeND n → ℂ := fun ξ ↦
    (((1 + ‖proj₁ ξ‖ ^ 2) ^ (-s / 2) * (1 + ‖proj₂ ξ‖ ^ 2) ^ (-|s| / 2) : ℝ) : ℂ)
  have hwInv_tg : wInv.HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.comp
      (((Function.hasTemperateGrowth_one_add_norm_sq_rpow (H := SpaceND n) (-s / 2)).comp
          proj₁.hasTemperateGrowth).mul
        ((Function.hasTemperateGrowth_one_add_norm_sq_rpow (H := ℝ) (-|s| / 2)).comp
          proj₂.hasTemperateGrowth))
  let G : Lp ℂ 2 (volume : Measure (SpaceTimeND n)) := hH2.toLp _
  let W_four : 𝓢'(SpaceTimeND n, ℂ) :=
    TemperedDistribution.smulLeftCLM ℂ wInv (G : 𝓢'(SpaceTimeND n, ℂ))
  let W : 𝓢'(SpaceTimeND n, ℂ) := 𝓕⁻ W_four
  have hW_four_rep : ∀ Φ : 𝓢(SpaceTimeND n, ℂ),
      (𝓕 W) Φ = ∫ ξ : SpaceTimeND n, Φ ξ • (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2) := by
    intro Φ; change (𝓕 (𝓕⁻ W_four)) Φ = _
    rw [FourierTransform.fourier_fourierInv_eq]
    dsimp only [W_four]
    rw [TemperedDistribution.smulLeftCLM_apply_apply, MeasureTheory.Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hH2.coeFn_toLp.mono fun ξ hξ ↦ ?_)
    dsimp only; rw [hξ, SchwartzMap.smulLeftCLM_apply_apply hwInv_tg]
    dsimp only [wInv, proj₁, proj₂, e]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      WithLp.prodContinuousLinearEquiv_apply, Complex.real_smul, smul_eq_mul]
    have hc1 := rpow_neg_half_mul_half_complex ‖ξ.ofLp.1‖ s
    have hc2 := rpow_neg_half_mul_half_complex ‖ξ.ofLp.2‖ |s|
    calc ((((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2) : ℝ) : ℂ) *
            Φ ξ) *
          ((((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * g₁ ξ.ofLp.1 *
            ((((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) : ℝ) : ℂ) * g₂ ξ.ofLp.2))
        = Φ ξ * (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2) *
            ((((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
              (((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) *
            ((((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2) : ℝ) : ℂ) *
              (((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) : ℝ) : ℂ)) := by push_cast; ring
      _ = Φ ξ * (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2) := by rw [hc1, hc2]; ring
  have hW : W.MemSobolev s 2 := by
    rw [memSobolev_two_iff_exists_fourier_fun]
    have hweight_prod : ∀ ξ : SpaceTimeND n,
        (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤
          (1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) := fun ξ ↦ by
      have hsq : ‖ξ‖ ^ 2 = ‖ξ.ofLp.1‖ ^ 2 + ‖ξ.ofLp.2‖ ^ 2 := by
        simpa using WithLp.prod_norm_sq_eq_of_L2 ξ
      by_cases hs : 0 ≤ s
      · calc (1 + ‖ξ‖ ^ 2) ^ (s / 2)
            ≤ ((1 + ‖ξ.ofLp.1‖ ^ 2) * (1 + ‖ξ.ofLp.2‖ ^ 2)) ^ (s / 2) :=
              Real.rpow_le_rpow (by positivity)
                (by rw [hsq]; nlinarith [sq_nonneg ‖ξ.ofLp.1‖, sq_nonneg ‖ξ.ofLp.2‖]) (by linarith)
          _ = (1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) := by
              rw [Real.mul_rpow (by positivity) (by positivity), abs_of_nonneg hs]
      · push Not at hs
        have h1 : (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤ (1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity)
            (by rw [hsq]; linarith [sq_nonneg ‖ξ.ofLp.2‖]) (by linarith)
        have h2 : 1 ≤ (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) :=
          Real.one_le_rpow (by linarith [sq_nonneg ‖ξ.ofLp.2‖]) (by positivity)
        nlinarith [Real.rpow_pos_of_pos (show 0 < 1 + ‖ξ‖ ^ 2 by positivity) (s / 2)]
    refine ⟨fun ξ : SpaceTimeND n ↦ g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2, ?_, hW_four_rep, ?_⟩
    · intro K hK
      obtain ⟨RK, hRK⟩ := hK.isBounded.subset_closedBall (0 : SpaceTimeND n)
      let M : ℝ := max RK 1
      let B₁ : Set (SpaceND n) := Metric.closedBall (0 : SpaceND n) M
      let B₂ : Set ℝ := Metric.closedBall (0 : ℝ) M
      have hB₁_comp : IsCompact B₁ := isCompact_closedBall 0 M
      have hB₂_comp : IsCompact B₂ := isCompact_closedBall 0 M
      have hsp_mem := memLp_prod_spacetimeND
        ((memLp_indicator_iff_restrict hB₁_comp.measurableSet.nullMeasurableSet).mpr
          (hg₁_loc B₁ hB₁_comp))
        ((memLp_indicator_iff_restrict hB₂_comp.measurableSet.nullMeasurableSet).mpr
          (hg₂_loc B₂ hB₂_comp))
      refine (hsp_mem.restrict K).ae_eq ?_
      filter_upwards [ae_restrict_mem hK.measurableSet] with ξ hξ
      have hb := mem_closedBall_coords_of_norm_le_nd
        ((by simpa [dist_zero_right] using hRK hξ : ‖ξ‖ ≤ RK).trans (le_max_left RK 1))
        (le_trans zero_le_one (le_max_right RK 1))
      change B₁.indicator g₁ ξ.ofLp.1 * B₂.indicator g₂ ξ.ofLp.2 = g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2
      rw [Set.indicator_of_mem hb.1, Set.indicator_of_mem hb.2]
    · let wQuot : SpaceTimeND n → ℂ := fun ξ ↦
        (((1 + ‖ξ‖ ^ 2) ^ (s / 2) *
          ((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2)) : ℝ) : ℂ)
      have hwQuot_cont : Continuous wQuot := Complex.continuous_ofReal.comp
        (((continuous_const.add (continuous_norm.pow 2)).rpow_const fun _ ↦
            Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne').mul
          (((continuous_const.add ((continuous_norm.comp e.continuous.fst).pow 2)).rpow_const
            fun _ ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne').mul
          ((continuous_const.add ((continuous_norm.comp e.continuous.snd).pow 2)).rpow_const
            fun _ ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne')))
      have hprod_eq : (fun ξ : SpaceTimeND n ↦
          (1 + ‖ξ‖ ^ 2) ^ (s / 2) • (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2)) =
          fun ξ : SpaceTimeND n ↦ wQuot ξ *
            (((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) • g₁ ξ.ofLp.1) *
              ((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) • g₂ ξ.ofLp.2)) := by
        ext ξ; dsimp only [wQuot]; simp only [Complex.real_smul]
        have hc1 := rpow_neg_half_mul_half_complex ‖ξ.ofLp.1‖ s
        have hc2 := rpow_neg_half_mul_half_complex ‖ξ.ofLp.2‖ |s|
        calc (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2)
            = (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2) *
                ((((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
                  (((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) *
                ((((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2) : ℝ) : ℂ) *
                  (((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) : ℝ) : ℂ)) := by
                rw [hc1, hc2, mul_one, mul_one]
          _ = (((1 + ‖ξ‖ ^ 2) ^ (s / 2) *
                  ((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2)) : ℝ) : ℂ) *
                ((((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * g₁ ξ.ofLp.1 *
                  ((((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) : ℝ) : ℂ) * g₂ ξ.ofLp.2)) := by
                push_cast; ring
      rw [hprod_eq]
      refine hH2.of_le_mul (c := 1)
        (hwQuot_cont.aestronglyMeasurable.mul hH2.aestronglyMeasurable) (.of_forall fun ξ ↦ ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      dsimp only [wQuot]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right (hweight_prod ξ)
        (show 0 ≤ (1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2) by
          positivity)
      calc (1 + ‖ξ‖ ^ 2) ^ (s / 2) *
            ((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2))
          ≤ ((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2)) *
              ((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2)) := hmul
        _ = ((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2)) *
              ((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2)) := by ring
        _ = 1 := by rw [rpow_neg_half_mul_half_real, rpow_neg_half_mul_half_real, mul_one]
  let ψ_s : 𝓢(SpaceTimeND n, ℂ) := toSchwartzComplex ψ
  have hcutoff_eq : realCutoffTempered ψ (stationaryLiftND n u₀) =
      TemperedDistribution.smulLeftCLM ℂ (ψ_s : SpaceTimeND n → ℂ) W := by
    ext φ
    let Φ : 𝓢(SpaceTimeND n, ℂ) := SchwartzMap.smulLeftCLM ℂ (ψ_s : SpaceTimeND n → ℂ) φ
    have hψ_tg : (ψ_s : SpaceTimeND n → ℂ).HasTemperateGrowth := ψ_s.hasTemperateGrowth
    have hΦ_eq : ∀ p : SpaceTimeND n, Φ p = (ψ p : ℂ) * φ p := fun p ↦ by
      dsimp only [Φ]
      rw [SchwartzMap.smulLeftCLM_apply_apply hψ_tg, smul_eq_mul, toSchwartzComplex_apply]
    have hV : (⊤ : Opens (SpaceND n × ℝ)).carrier ⊆
        (⊤ : Opens (SpaceND n)).carrier ×ˢ (⊤ : Opens ℝ).carrier := by simp
    let Ψ : 𝓓((⊤ : Opens (SpaceND n × ℝ)), ℂ) := e.transportTestFunction (mapsTo_univ _ _)
      (smulCutoffTest ψ φ)
    let Ψ_re : 𝓓((⊤ : Opens (SpaceND n × ℝ)), ℝ) :=
      TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM Ψ
    let Ψ_im : 𝓓((⊤ : Opens (SpaceND n × ℝ)), ℝ) :=
      TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM Ψ
    let η_test : 𝓓((⊤ : Opens (SpaceND n)), ℂ) :=
      constOneDistr1D.partialPairing hV Ψ_re + Complex.I • constOneDistr1D.partialPairing hV Ψ_im
    let η_s : 𝓢(SpaceND n, ℂ) := TestFunction.toSchwartzMapCLM ℝ η_test
    have hη_val : ∀ x : SpaceND n, η_s x = ∫ t : ℝ, Φ (e.symm (x, t)) := fun x ↦ by
      rw [TestFunction.toSchwartzMapCLM_apply]; dsimp only [η_test]
      rw [add_apply, smul_apply, Distribution.partialPairing_apply,
        Distribution.partialPairing_apply,
        constOneDistr1D_def, Distribution.ofFun_apply (locallyIntegrableOn_const (1 : ℂ)),
        Distribution.ofFun_apply (locallyIntegrableOn_const (1 : ℂ))]
      have h_int : ∀ (hsub : Set.MapsTo Prod.snd ((⊤ : Opens (SpaceND n × ℝ)) : Set (SpaceND n × ℝ))
          ((⊤ : Opens ℝ) : Set ℝ)) (χ_r : 𝓓((⊤ : Opens (SpaceND n × ℝ)), ℝ)),
          Integrable (fun t : ℝ ↦ (TestFunction.sliceRight hsub χ_r x t) • (1 : ℂ)) volume :=
        fun hsub χ_r ↦ by
          let s := TestFunction.sliceRight hsub χ_r x
          exact (s.continuous.integrable_of_hasCompactSupport s.hasCompactSupport).smul_const
            (1 : ℂ)
      rw [smul_eq_mul, ← integral_const_mul,
        ← integral_add (h_int _ Ψ_re) ((h_int _ Ψ_im).const_mul _)]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [TestFunction.sliceRight_apply, Ψ_re, Ψ_im, TestFunction.postcompCLM_apply,
        Function.comp_apply, Ψ, ContinuousLinearEquiv.transportTestFunction_apply,
        smulCutoffTest_apply, Complex.reCLM_apply, Complex.imCLM_apply,
        Complex.real_smul, mul_one, hΦ_eq]
      rw [mul_comm Complex.I, Complex.re_add_im]
    have hLHS : realCutoffTempered ψ (stationaryLiftND n u₀) φ = v₁ η_s := by
      rw [realCutoffTempered_apply, stationaryLiftND,
        Distribution.complexPairing_transportCLM, Distribution.complexPairing_apply,
        Distribution.tensorProduct_apply, Distribution.tensorProduct_apply]
      change (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u₀).complexPairing
          (constOneDistr1D.partialPairing hV Ψ_re) + Complex.I *
          (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u₀).complexPairing
            (constOneDistr1D.partialPairing hV Ψ_im) =
        (realCutoffTempered χ₁
          (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u₀)) η_s
      rw [← smul_eq_mul, ← map_smul, ← map_add, realCutoffTempered_apply]
      congr 1; ext x; simp only [smulCutoffTest_apply]
      by_cases hx : x ∈ Metric.closedBall (0 : SpaceND n) R
      · rw [hχ₁_one x hx, Complex.ofReal_one, one_mul]
        exact (by dsimp only [η_s]; rw [TestFunction.toSchwartzMapCLM_apply] :
          η_s x = η_test x).symm
      · have h0 : η_s x = 0 := by
          rw [hη_val x]; refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
          have hm : e.symm (x, t) ∉ tsupport ψ := fun hmem ↦ hx (hcoord_bound _ hmem).1
          dsimp only
          rw [hΦ_eq, image_eq_zero_of_notMem_tsupport hm, Complex.ofReal_zero, zero_mul]; rfl
        change η_test x = (χ₁ x : ℂ) * η_s x
        have hη_eq : η_test x = η_s x :=
          (by dsimp only [η_s]; rw [TestFunction.toSchwartzMapCLM_apply] : η_s x = η_test x).symm
        rw [hη_eq, h0, mul_zero]
    rw [hLHS, TemperedDistribution.smulLeftCLM_apply_apply]
    change _ = W Φ
    have hW_eq : W Φ = (𝓕 W) (𝓕⁻ Φ) := by
      dsimp only [W]; rw [TemperedDistribution.fourierInv_apply,
        FourierTransform.fourier_fourierInv_eq]
    rw [hW_eq, hW_four_rep (𝓕⁻ Φ)]
    have hmp : MeasurePreserving (e.symm : SpaceND n × ℝ → SpaceTimeND n) volume volume :=
      WithLp.volume_preserving_toLp (SpaceND n) ℝ
    have hint_sp : Integrable (fun ξ : SpaceTimeND n ↦ (𝓕⁻ Φ) ξ * (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2))
        volume := by
      have hFΦ_mem : MemLp (fun ξ : SpaceTimeND n ↦ wInv ξ * (𝓕⁻ Φ) ξ) 2 volume :=
        ((SchwartzMap.smulLeftCLM ℂ wInv (𝓕⁻ Φ)).memLp 2 volume).ae_eq (.of_forall fun ξ ↦ by
          dsimp only; rw [SchwartzMap.smulLeftCLM_apply_apply hwInv_tg, smul_eq_mul])
      refine (hFΦ_mem.integrable_mul hH2).congr (.of_forall fun ξ ↦ ?_)
      dsimp only [wInv, proj₁, proj₂, e]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        WithLp.prodContinuousLinearEquiv_apply, Complex.real_smul]
      have hc1 := rpow_neg_half_mul_half_complex ‖ξ.ofLp.1‖ s
      have hc2 := rpow_neg_half_mul_half_complex ‖ξ.ofLp.2‖ |s|
      calc ((((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) * (1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2) : ℝ) : ℂ) *
              (𝓕⁻ Φ) ξ) *
            ((((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * g₁ ξ.ofLp.1 *
              ((((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) : ℝ) : ℂ) * g₂ ξ.ofLp.2))
          = (𝓕⁻ Φ) ξ * (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2) *
              ((((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
                (((1 + ‖ξ.ofLp.1‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) *
              ((((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (-|s| / 2) : ℝ) : ℂ) *
                (((1 + ‖ξ.ofLp.2‖ ^ 2) ^ (|s| / 2) : ℝ) : ℂ)) := by push_cast; ring
        _ = (𝓕⁻ Φ) ξ * (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2) := by rw [hc1, hc2]; ring
    have hint_prod : Integrable (fun z : SpaceND n × ℝ ↦ (𝓕⁻ Φ) (e.symm z) * (g₁ z.1 * g₂ z.2))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp.integrable_comp_emb e.symm.toHomeomorph.measurableEmbedding).mpr hint_sp
    have hcov : (∫ z : SpaceND n × ℝ, (𝓕⁻ Φ) (e.symm z) * (g₁ z.1 * g₂ z.2)) =
        ∫ ξ : SpaceTimeND n, (𝓕⁻ Φ) ξ * (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2) := by
      simpa [e] using hmp.integral_comp e.symm.toHomeomorph.measurableEmbedding
        (fun ξ : SpaceTimeND n ↦ (𝓕⁻ Φ) ξ * (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2))
    have hRHS_fub : (∫ ξ : SpaceTimeND n, (𝓕⁻ Φ) ξ • (g₁ ξ.ofLp.1 * g₂ ξ.ofLp.2)) =
        ∫ ξ₁ : SpaceND n, g₁ ξ₁ * ∫ ξ₂ : ℝ, (𝓕⁻ Φ) (e.symm (ξ₁, ξ₂)) * g₂ ξ₂ := by
      simp only [smul_eq_mul]
      rw [← hcov, Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_prod]
      refine integral_congr_ae (.of_forall fun ξ₁ ↦ ?_)
      dsimp only; rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ξ₂ ↦ by dsimp only; ring)
    have hΦ_prod_int : Integrable (fun z : SpaceND n × ℝ ↦ Φ (e.symm z)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp.integrable_comp_emb e.symm.toHomeomorph.measurableEmbedding).mpr Φ.integrable
    have hslice_eq : ∀ ξ₁ : SpaceND n,
        (∫ ξ₂ : ℝ, (𝓕⁻ Φ) (e.symm (ξ₁, ξ₂)) * g₂ ξ₂) = (𝓕⁻ η_s) ξ₁ := fun ξ₁ ↦ by
      let exp1 : SpaceND n → ℂ := fun x ↦
        Complex.exp (((2 * Real.pi * @inner ℝ (SpaceND n) _ x ξ₁ : ℝ) : ℂ) * Complex.I)
      let sliceFun : ℝ → ℂ := fun t ↦ ∫ x : SpaceND n, exp1 x * Φ (e.symm (x, t))
      have hint_exp1 : Integrable (fun z : SpaceND n × ℝ ↦ exp1 z.1 * Φ (e.symm z))
          (volume.prod volume) := by
        refine hΦ_prod_int.norm.mono' ?_ (.of_forall fun z ↦ by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
        exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_fst.inner continuous_const))).mul
          continuous_const)).aestronglyMeasurable).mul
          ((Φ.continuous.comp e.symm.continuous).aestronglyMeasurable)
      have hsliceFun_int : Integrable sliceFun volume := hint_exp1.integral_prod_right
      have hfour_slice : ∀ ξ₂ : ℝ, (𝓕⁻ Φ) (e.symm (ξ₁, ξ₂)) =
          ∫ t : ℝ, Complex.exp (((2 * Real.pi * (t * ξ₂) : ℝ) : ℂ) * Complex.I) *
            sliceFun t := fun ξ₂ ↦ by
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
        have hcovΦ := hmp.integral_comp e.symm.toHomeomorph.measurableEmbedding
          (fun p : SpaceTimeND n ↦
            Complex.exp (((2 * Real.pi * @inner ℝ (SpaceTimeND n) _ p (e.symm (ξ₁, ξ₂)) : ℝ) : ℂ) *
              Complex.I) • Φ p)
        have hint_p : Integrable (fun z : SpaceND n × ℝ ↦
            Complex.exp (((2 * Real.pi * (z.2 * ξ₂) : ℝ) : ℂ) * Complex.I) *
              (exp1 z.1 * Φ (e.symm z))) (volume.prod volume) := by
          refine hΦ_prod_int.norm.mono' ?_ (.of_forall fun z ↦ by
            rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul,
              Complex.norm_exp_ofReal_mul_I, one_mul])
          exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            (continuous_const.mul (continuous_snd.mul continuous_const))).mul
            continuous_const)).aestronglyMeasurable).mul hint_exp1.aestronglyMeasurable
        have hcovΦ' : (∫ p : SpaceTimeND n,
            Complex.exp (((2 * Real.pi * @inner ℝ (SpaceTimeND n) _ p (e.symm (ξ₁, ξ₂)) : ℝ) : ℂ) *
              Complex.I) • Φ p) =
            ∫ z : SpaceND n × ℝ, Complex.exp (((2 * Real.pi * (z.2 * ξ₂) : ℝ) : ℂ) * Complex.I) *
              (exp1 z.1 * Φ (e.symm z)) ∂(volume.prod volume) := by
          rw [← hcovΦ, Measure.volume_eq_prod]
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          have hinner : @inner ℝ (SpaceTimeND n) _ (e.symm z) (e.symm (ξ₁, ξ₂)) =
              @inner ℝ (SpaceND n) _ z.1 ξ₁ + z.2 * ξ₂ := by
            rw [WithLp.prod_inner_apply]; simp [e]; ring
          dsimp only; rw [hinner, smul_eq_mul]; dsimp only [exp1]
          rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [hcovΦ', MeasureTheory.integral_prod_symm _ hint_p]
        exact integral_congr_ae (.of_forall fun t ↦ by dsimp only; rw [integral_const_mul])
      have hswap1 :
          (∫ ξ₂ : ℝ, (∫ t : ℝ,
              Complex.exp (((2 * Real.pi * (t * ξ₂) : ℝ) : ℂ) * Complex.I) * sliceFun t) *
              g₂ ξ₂) =
            ∫ t : ℝ, sliceFun t * (χ₂ t : ℂ) := by
        have hint_tξ : Integrable (fun p : ℝ × ℝ ↦
            Complex.exp (((2 * Real.pi * (p.2 * p.1) : ℝ) : ℂ) * Complex.I) *
              sliceFun p.2 * g₂ p.1) (volume.prod volume) := by
          refine (((g₂_s.integrable (μ := volume)).norm.mul_prod hsliceFun_int.norm).mono' ?_
            (.of_forall fun p ↦ ?_))
          · exact (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_snd.mul continuous_fst))).mul
              continuous_const)).aestronglyMeasurable).mul
              hsliceFun_int.aestronglyMeasurable.comp_snd).mul
              g₂_s.continuous.aestronglyMeasurable.comp_fst
          · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm]
        have hLHS_id :
            (∫ ξ₂ : ℝ, (∫ t : ℝ,
                Complex.exp (((2 * Real.pi * (t * ξ₂) : ℝ) : ℂ) * Complex.I) * sliceFun t) *
                g₂ ξ₂) =
              ∫ ξ₂ : ℝ, ∫ t : ℝ,
                Complex.exp (((2 * Real.pi * (t * ξ₂) : ℝ) : ℂ) * Complex.I) *
                  sliceFun t * g₂ ξ₂ :=
          integral_congr_ae (.of_forall fun ξ₂ ↦ (integral_mul_const _ _).symm)
        rw [hLHS_id, MeasureTheory.integral_integral_swap hint_tξ]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        have hinv_t : (∫ ξ₂ : ℝ,
            Complex.exp (((2 * Real.pi * (t * ξ₂) : ℝ) : ℂ) * Complex.I) *
              sliceFun t * g₂ ξ₂) = sliceFun t * (𝓕⁻ g₂_s) t := by
          have hpull : (fun ξ₂ : ℝ ↦
              Complex.exp (((2 * Real.pi * (t * ξ₂) : ℝ) : ℂ) * Complex.I) *
                sliceFun t * g₂ ξ₂) =
              fun ξ₂ : ℝ ↦ sliceFun t *
                (Complex.exp (((2 * Real.pi * (ξ₂ * t) : ℝ) : ℂ) * Complex.I) * g₂ ξ₂) := by
            ext ξ₂; rw [mul_comm t ξ₂]; ring
          rw [hpull, integral_const_mul, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
          simp only [Real.inner_apply, smul_eq_mul]; rfl
        dsimp only; rw [hinv_t]
        have hft : (𝓕⁻ g₂_s) t = v₂_s t := by
          change (𝓕⁻ (𝓕 v₂_s)) t = v₂_s t; rw [FourierTransform.fourierInv_fourier_eq]
        rw [hft, toSchwartzComplex_apply]
      have hswap2 : (∫ t : ℝ, sliceFun t * (χ₂ t : ℂ)) = (𝓕⁻ η_s) ξ₁ := by
        obtain ⟨B, hB⟩ := (χ₂.contDiff.continuous.norm).bddAbove_range_of_hasCompactSupport
          (χ₂.hasCompactSupport.comp_left norm_zero)
        have hint_xt : Integrable (fun z : SpaceND n × ℝ ↦
            exp1 z.1 * Φ (e.symm z) * (χ₂ z.2 : ℂ)) (volume.prod volume) := by
          refine (hint_exp1.norm.mul_const B).mono' ?_ (.of_forall fun z ↦ ?_)
          · exact hint_exp1.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable
              ((Complex.continuous_ofReal.comp χ₂.continuous).comp continuous_snd))
          · rw [norm_mul, Complex.norm_real]
            exact mul_le_mul_of_nonneg_left (hB (Set.mem_range_self z.2)) (norm_nonneg _)
        have hLHS_id : (∫ t : ℝ, sliceFun t * (χ₂ t : ℂ)) =
            ∫ t : ℝ, ∫ x : SpaceND n, exp1 x * Φ (e.symm (x, t)) * (χ₂ t : ℂ) :=
          integral_congr_ae (.of_forall fun t ↦ (integral_mul_const _ _).symm)
        rw [hLHS_id, ← MeasureTheory.integral_prod_symm _ hint_xt,
          MeasureTheory.integral_prod _ hint_xt, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        have hinner_x : (∫ t : ℝ, exp1 x * Φ (e.symm (x, t)) * (χ₂ t : ℂ)) =
            exp1 x * η_s x := by
          have hpull : (fun t : ℝ ↦ exp1 x * Φ (e.symm (x, t)) * (χ₂ t : ℂ)) =
              fun t : ℝ ↦ exp1 x * ((χ₂ t : ℂ) * Φ (e.symm (x, t))) := funext fun t ↦ by ring
          rw [hpull, integral_const_mul, hη_val x]; congr 1
          refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only
          by_cases hm : e.symm (x, t) ∈ tsupport ψ
          · rw [hχ₂_one t (hcoord_bound _ hm).2, Complex.ofReal_one, one_mul]
          · rw [hΦ_eq, image_eq_zero_of_notMem_tsupport hm, Complex.ofReal_zero, zero_mul, mul_zero]
        dsimp only; rw [hinner_x, smul_eq_mul]
      calc (∫ ξ₂ : ℝ, (𝓕⁻ Φ) (e.symm (ξ₁, ξ₂)) * g₂ ξ₂)
          = ∫ ξ₂ : ℝ, (∫ t : ℝ,
              Complex.exp (((2 * Real.pi * (t * ξ₂) : ℝ) : ℂ) * Complex.I) * sliceFun t) *
              g₂ ξ₂ :=
            integral_congr_ae (.of_forall fun ξ₂ ↦ by dsimp only; rw [hfour_slice ξ₂])
        _ = ∫ t : ℝ, sliceFun t * (χ₂ t : ℂ) := hswap1
        _ = (𝓕⁻ η_s) ξ₁ := hswap2
    rw [hRHS_fub]
    have hfin : (∫ ξ₁ : SpaceND n, g₁ ξ₁ * ∫ ξ₂ : ℝ, (𝓕⁻ Φ) (e.symm (ξ₁, ξ₂)) * g₂ ξ₂) =
        ∫ ξ₁ : SpaceND n, (𝓕⁻ η_s) ξ₁ • g₁ ξ₁ :=
      integral_congr_ae (.of_forall fun ξ₁ ↦ by
        dsimp only; rw [hslice_eq ξ₁, smul_eq_mul, mul_comm])
    rw [hfin, ← hg₁_rep, TemperedDistribution.fourier_apply, FourierTransform.fourier_fourierInv_eq]
  rw [hcutoff_eq]; exact hW.smulLeftCLM ψ_s

/-! ### Singular support of `r^λ` and `stationaryLiftND n (radPowTempered n λ)` -/

/-- Smoothness of `x ↦ ‖x‖^λ` on `ℝ^n \ {0}`. -/
theorem contDiffOn_radPowFun_ne_zero (n : ℕ) (lam : ℝ) :
    ContDiffOn ℝ ∞ (radPowFun n (lam : ℂ)) {x : SpaceND n | x ≠ 0} := by
  have heq : Set.EqOn (radPowFun n (lam : ℂ))
      (fun x : SpaceND n ↦ (((‖x‖ ^ 2 : ℝ) ^ (lam / 2) : ℝ) : ℂ)) {x : SpaceND n | x ≠ 0} := by
    intro x hx; dsimp only
    rw [radPowFun_of_ne_zero (lam : ℂ) hx, ← Complex.ofReal_cpow (norm_nonneg x),
      ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x), Nat.cast_ofNat,
      mul_div_cancel₀ lam two_ne_zero]
  refine ContDiffOn.congr ?_ heq
  intro x hx
  have h1 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t ^ (lam / 2)) (‖x‖ ^ 2) :=
    Real.contDiffAt_rpow_const_of_ne (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have h2 : ContDiff ℝ ∞ (fun y : SpaceND n ↦ ‖y‖ ^ 2) := by
    have hnorm : (fun y : SpaceND n ↦ ‖y‖ ^ 2) = fun y : SpaceND n ↦ ∑ i : Fin n, (y i) ^ 2 := by
      ext y; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm]; exact ContDiff.sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x (h1.comp x h2.contDiffAt)).contDiffWithinAt

/-- Pairing of `radPowTempered n lam` (`-n < lam`) with any test function. -/
theorem radPowTempered_eq_integral_of_tsupport_subset_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {lam : ℝ} (hlam : -(n : ℝ) < lam) (φ : 𝓓((⊤ : Opens (SpaceND n)), ℝ)) :
    (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) (radPowTempered n lam)) φ =
      ∫ x : SpaceND n, φ x • radPowFun n (lam : ℂ) x := by
  rw [TemperedDistribution.toDistribution_apply, radPowTempered_eq_of_neg_dim_lt hn hlam,
    temperedOfPolyLocInt_apply]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp [TestFunction.toSchwartzMapCLM_apply])

private lemma exists_nonneg_cutoff_integral_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (x₀ : E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ψ : 𝓓((⊤ : Opens E), ℝ),
      (∀ x : E, 0 ≤ ψ x) ∧
      (0 < ∫ x : E, ψ x) ∧
      tsupport (ψ : E → ℝ) ⊆ Metric.ball x₀ ρ := by
  obtain ⟨ψ_fun, hψ_cd, hψ_range, hψ_eq1, hψ_supp, hψ_sub⟩ :=
    (isCompact_closedBall x₀ (ρ / 2)).exists_contDiff_cutoff
      (Metric.isOpen_ball (x := x₀) (ε := ρ)) (Metric.closedBall_subset_ball (by linarith))
  let ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨ψ_fun, hψ_cd, hψ_supp, fun _ _ ↦ trivial⟩
  have hψ_nn : ∀ x : E, 0 ≤ ψ x := fun x ↦ (hψ_range (Set.mem_range_self x)).1
  have hψ_int_pos : 0 < ∫ x : E, ψ x := by
    refine (integral_pos_iff_support_of_nonneg hψ_nn
      (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)).mpr ?_
    have hsub : Metric.ball x₀ (ρ / 2) ⊆ Function.support (ψ : E → ℝ) := fun x hx ↦ by
      have h1 : ψ x = 1 := Set.mem_singleton_iff.mp
        (Set.mem_preimage.mp (interior_subset (hψ_eq1 (Metric.ball_subset_closedBall hx))))
      simp [h1]
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ (by positivity)) (measure_mono hsub)
  exact ⟨ψ, hψ_nn, hψ_int_pos, hψ_sub⟩

/-- Singular support of `r^λ` (`Section 7`, Proposition `\ref{prop:NLWnD}`, line 644):
for `1 ≤ n` and `-n < λ < 0`, `\mathrm{sing\,supp}(r^\lambda) = \{0\}`. -/
theorem singularSupport_radPowTempered {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam_gt : -(n : ℝ) < lam) (hlam_lt : lam < 0) :
    Distribution.singularSupport
      (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) (radPowTempered n lam)) =
      {0} := by
  have := nontrivial_spaceND hn
  ext x
  simp only [Distribution.mem_singularSupport_iff, Opens.mem_top, true_and, Set.mem_singleton_iff]
  constructor
  · intro hnot; by_contra hx0; apply hnot
    refine ⟨{y : SpaceND n | y ≠ 0}, isOpen_ne, hx0,
      radPowFun n (lam : ℂ), contDiffOn_radPowFun_ne_zero n lam,
      fun φ _ ↦ radPowTempered_eq_integral_of_tsupport_subset_ne_zero hn hlam_gt φ⟩
  · rintro rfl hsmooth
    obtain ⟨U, hUo, h0U, F, hF_smooth, hrep⟩ := hsmooth
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hUo (0 : SpaceND n) h0U
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : SpaceND n) (r / 2)).exists_bound_of_continuousOn
      (hF_smooth.continuousOn.mono
        ((Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hr_ball))
    let B : ℝ := max M 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    let δ : ℝ := min (r / 4) ((2 * B) ^ (1 / lam))
    have hδ_pos : 0 < δ := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
    obtain ⟨y₀, hy₀_norm⟩ := exists_norm_eq (SpaceND n) (by positivity : (0 : ℝ) ≤ δ / 2)
    have hy₀_ne : y₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    let ρ : ℝ := min (‖y₀‖ / 2) (r / 4)
    have hρ_pos : 0 < ρ := lt_min (by linarith [norm_pos_iff.mpr hy₀_ne]) (by positivity)
    obtain ⟨ψ, hψ_nn, hψ_int_pos, hψ_sub⟩ := exists_nonneg_cutoff_integral_pos y₀ hρ_pos
    have hsupp_props : ∀ x ∈ tsupport (ψ : SpaceND n → ℝ),
        x ≠ 0 ∧ ‖x‖ ≤ r / 2 ∧ ‖x‖ < r ∧ 2 * B ≤ ‖x‖ ^ lam := fun x hx ↦ by
      have hb : ‖x - y₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hψ_sub hx
      have hx_low : ‖y₀‖ / 2 ≤ ‖x‖ := by
        have := norm_sub_norm_le y₀ x
        rw [norm_sub_rev] at this
        linarith [min_le_left (‖y₀‖ / 2) (r / 4)]
      have hx_up : ‖x‖ ≤ ‖y₀‖ + ‖x - y₀‖ := by simpa using norm_add_le y₀ (x - y₀)
      have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [norm_pos_iff.mpr hy₀_ne])
      have h1 : ((2 * B) ^ (1 / lam)) ^ lam < ‖x‖ ^ lam :=
        Real.rpow_lt_rpow_of_neg (norm_pos_iff.mpr hx_ne)
          (by linarith [min_le_right (r / 4) ((2 * B) ^ (1 / lam)),
            min_le_left (‖y₀‖ / 2) (r / 4)]) hlam_lt
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hlam_lt.ne, Real.rpow_one] at h1
      have hρ2 : ρ ≤ r / 4 := min_le_right _ _
      have hδ1 : δ ≤ r / 4 := min_le_left _ _
      exact ⟨hx_ne, by linarith, by linarith, h1.le⟩
    have hψ_U : tsupport ψ ⊆ U := fun x hx ↦
      hr_ball (by simpa [Metric.mem_ball, dist_zero_right] using (hsupp_props x hx).2.2.1)
    have heq1 := hrep ψ hψ_U
    rw [radPowTempered_eq_integral_of_tsupport_subset_ne_zero hn hlam_gt ψ] at heq1
    have hre_eq : (∫ x : SpaceND n, ψ x • radPowFun n (lam : ℂ) x).re =
        (∫ x : SpaceND n, ψ x • F x).re := congrArg Complex.re heq1
    have hlhs : 2 * B * ∫ x : SpaceND n, ψ x ≤
        (∫ x : SpaceND n, ψ x • radPowFun n (lam : ℂ) x).re := by
      have hint_l : Integrable (fun x : SpaceND n ↦ ψ x • radPowFun n (lam : ℂ) x) volume :=
        (integrable_schwartz_mul_of_isPolyLocInt_nd
          (isPolyLocInt_radPowFun hn (lam := (lam : ℂ)) (by simpa using hlam_gt))
          ((ψ.hasCompactSupport.comp_left rfl).toSchwartzMap
            ((Complex.ofRealCLM.contDiff).comp ψ.contDiff))).congr
          (.of_forall fun x ↦ by simp [HasCompactSupport.toSchwartzMap_toFun])
      rw [show (∫ x : SpaceND n, ψ x • radPowFun n (lam : ℂ) x).re =
          ∫ x : SpaceND n, (ψ x • radPowFun n (lam : ℂ) x).re by
            simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint_l).symm,
        ← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun x ↦ mul_nonneg (by positivity) (hψ_nn x))
        hint_l.re (.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ tsupport (ψ : SpaceND n → ℝ)
      · obtain ⟨hx_ne, _, _, hpow_ge⟩ := hsupp_props x hx
        rw [radPowFun_of_ne_zero (lam : ℂ) hx_ne, ← Complex.ofReal_cpow (norm_nonneg x),
          Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm (2 * B)]
        exact mul_le_mul_of_nonneg_left hpow_ge (hψ_nn x)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have hrhs : (∫ x : SpaceND n, ψ x • F x).re ≤ B * ∫ x : SpaceND n, ψ x := by
      have hint_r : Integrable (fun x : SpaceND n ↦ ψ x • F x) volume :=
        TestFunction.integrable_smul (Ω := ⟨U, hUo⟩) ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψ_U⟩
          (hF_smooth.continuousOn.locallyIntegrableOn hUo.measurableSet)
      rw [show (∫ x : SpaceND n, ψ x • F x).re = ∫ x : SpaceND n, (ψ x • F x).re by
            simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint_r).symm,
        ← integral_const_mul]
      refine integral_mono hint_r.re (ψ.continuous.integrable_of_hasCompactSupport
        ψ.hasCompactSupport |>.const_mul B) fun x ↦ ?_
      by_cases hx : x ∈ tsupport (ψ : SpaceND n → ℝ)
      · rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((Complex.re_le_norm (F x)).trans ((hM x (Metric.mem_closedBall.mpr
            (by simpa [dist_zero_right] using (hsupp_props x hx).2.1))).trans (le_max_left M 1)))
          (hψ_nn x)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    linarith [mul_pos hB_pos hψ_int_pos]

private lemma norm_toLp_spaceTimeND_le {n : ℕ} (x : SpaceND n) (t : ℝ) :
    ‖(WithLp.toLp 2 (x, t) : SpaceTimeND n)‖ ≤ ‖x‖ + ‖t‖ := by
  have hsq : ‖(WithLp.toLp 2 (x, t) : SpaceTimeND n)‖ ^ 2 ≤ (‖x‖ + ‖t‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖x‖ ^ 2 + ‖t‖ ^ 2 ≤ (‖x‖ + ‖t‖) ^ 2; nlinarith [norm_nonneg x, norm_nonneg t]
  nlinarith [norm_nonneg (WithLp.toLp 2 (x, t) : SpaceTimeND n), norm_nonneg x, norm_nonneg t]

private lemma stationaryLiftND_radPowTempered_apply {n : ℕ} (hn : 1 ≤ n)
    {μ : ℝ} (hμ : -(n : ℝ) < μ) (φ : 𝓓((⊤ : Opens (SpaceTimeND n)), ℝ)) :
    (stationaryLiftND n (radPowTempered n μ)) φ =
      ∫ p : SpaceTimeND n, φ p • radPowFun n (μ : ℂ) p.ofLp.1 := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceND n) ℝ
  let ψ : 𝓓((⊤ : Opens (SpaceND n × ℝ)), ℝ) := e.transportTestFunction (mapsTo_univ _ _) φ
  have hV : (⊤ : Opens (SpaceND n × ℝ)).carrier ⊆
      (⊤ : Opens (SpaceND n)).carrier ×ˢ (⊤ : Opens ℝ).carrier := by simp
  have hpart : ∀ x : SpaceND n, constOneDistr1D.partialPairing hV ψ x =
      ((∫ t : ℝ, ψ (x, t) : ℝ) : ℂ) := fun x ↦ by
    rw [Distribution.partialPairing_apply, constOneDistr1D_def, Distribution.ofFun_apply
      (locallyIntegrableOn_const (1 : ℂ))]
    simp [Complex.real_smul, TestFunction.sliceRight_apply, integral_complex_ofReal]
  let χ_re : 𝓓((⊤ : Opens (SpaceND n)), ℝ) :=
    ⟨fun x ↦ (constOneDistr1D.partialPairing hV ψ x).re,
      Complex.reCLM.contDiff.comp (constOneDistr1D.partialPairing hV ψ).contDiff,
      (constOneDistr1D.partialPairing hV ψ).hasCompactSupport.comp_left
        Complex.reCLM.map_zero, fun _ _ ↦ trivial⟩
  unfold stationaryLiftND
  rw [Distribution.transportCLM_apply, Distribution.tensorProduct_apply (D := ℝ),
    Distribution.complexPairing_apply]
  have hre_id : TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM
      (constOneDistr1D.partialPairing hV ψ) = χ_re := by ext x; rfl
  have him_zero : TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM
      (constOneDistr1D.partialPairing hV ψ) = 0 := by
    ext x; simp [TestFunction.postcompCLM_apply, hpart x]
  rw [hre_id, him_zero, map_zero, mul_zero, add_zero,
    radPowTempered_eq_integral_of_tsupport_subset_ne_zero hn hμ χ_re]
  obtain ⟨R₀, hR₀⟩ := ψ.hasCompactSupport.isBounded.subset_closedBall (0 : SpaceND n × ℝ)
  let R : ℝ := max R₀ 1
  let B₁ : Set (SpaceND n) := Metric.closedBall (0 : SpaceND n) R
  let B₂ : Set ℝ := Metric.closedBall (0 : ℝ) R
  have hψ_box : tsupport (ψ : SpaceND n × ℝ → ℝ) ⊆ B₁ ×ˢ B₂ := fun z hz ↦ by
    have hd : ‖z‖ ≤ R := (by simpa [dist_zero_right] using hR₀ hz : ‖z‖ ≤ R₀).trans
      (le_max_left R₀ 1)
    exact ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (norm_fst_le z).trans hd),
      Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (norm_snd_le z).trans hd)⟩
  obtain ⟨C, hC⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  have hmeas_base : Measurable (radPowFun n (μ : ℂ)) := by
    change Measurable (fun x : SpaceND n ↦
      if x ∈ ({0} : Set (SpaceND n)) then (0 : ℂ) else (‖x‖ : ℂ) ^ (μ : ℂ))
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      ((Complex.measurable_ofReal.comp measurable_norm).pow_const _)
  have hdom_prod : IntegrableOn (fun z : SpaceND n × ℝ ↦ (max C 0) * ‖radPowFun n (μ : ℂ) z.1‖)
      (B₁ ×ˢ B₂) (volume.prod volume) := by
    have hloc : LocallyIntegrable (radPowFun n (μ : ℂ)) volume :=
      (isPolyLocInt_radPowFun hn (lam := (μ : ℂ)) (by simpa using hμ)).locallyIntegrable
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) B₂ volume :=
      integrableOn_const (hs := (isCompact_closedBall (0 : ℝ) R).measure_lt_top.ne)
    rw [IntegrableOn, ← Measure.prod_restrict]
    simpa [mul_one] using (((hloc.integrableOn_isCompact
      (isCompact_closedBall (0 : SpaceND n) R)).norm).const_mul (max C 0)).mul_prod hconst
  have hprod_int' : Integrable (fun z : SpaceND n × ℝ ↦ ψ z • radPowFun n (μ : ℂ) z.1)
      (volume.prod volume) := by
    have hB_meas : MeasurableSet (B₁ ×ˢ B₂) :=
      (isCompact_closedBall (0 : SpaceND n) R).measurableSet.prod
        (isCompact_closedBall (0 : ℝ) R).measurableSet
    have hind : (B₁ ×ˢ B₂).indicator (fun z : SpaceND n × ℝ ↦ ψ z • radPowFun n (μ : ℂ) z.1) =
        fun z : SpaceND n × ℝ ↦ ψ z • radPowFun n (μ : ℂ) z.1 := by
      ext z; by_cases hz : z ∈ B₁ ×ˢ B₂
      · simp [Set.indicator_of_mem hz]
      · simp [Set.indicator_of_notMem hz,
          image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hψ_box hm)]
    rw [← hind, integrable_indicator_iff hB_meas]
    refine hdom_prod.mono'
      ((Complex.continuous_ofReal.comp ψ.continuous).aestronglyMeasurable.mul
        (hmeas_base.comp measurable_fst).aestronglyMeasurable).restrict
      ((ae_restrict_iff' hB_meas).2 (.of_forall fun z _ ↦ ?_))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hC z).trans (le_max_left C 0)) (norm_nonneg _)
  have hfub : (∫ z : SpaceND n × ℝ, ψ z • radPowFun n (μ : ℂ) z.1) =
      ∫ x : SpaceND n, χ_re x • radPowFun n (μ : ℂ) x := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hprod_int']
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hx : χ_re x = ∫ t : ℝ, ψ (x, t) := by
      change (constOneDistr1D.partialPairing hV ψ x).re = _; rw [hpart x]; simp
    dsimp only; rw [hx, ← integral_smul_const]
  have hmp : MeasurePreserving (e.symm : SpaceND n × ℝ → SpaceTimeND n) volume volume :=
    WithLp.volume_preserving_toLp (SpaceND n) ℝ
  rw [← hfub, ← hmp.integral_comp e.symm.toHomeomorph.measurableEmbedding
    (fun p : SpaceTimeND n ↦ φ p • radPowFun n (μ : ℂ) p.ofLp.1)]
  exact integral_congr_ae (.of_forall fun z ↦ by simp [ψ, e])

private lemma isSmoothNear_zero_of_stationaryLiftND {n : ℕ} (u₀ : 𝓢'(SpaceND n, ℂ)) (t₀ : ℝ)
    (hsmooth : WithLp.toLp 2 ((0 : SpaceND n), t₀) ∉ (stationaryLiftND n u₀).singularSupport) :
    (0 : SpaceND n) ∉
      (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u₀).singularSupport := by
  rw [Distribution.notMem_singularSupport_iff (Opens.mem_top _)] at hsmooth ⊢
  obtain ⟨U, hUo, hqU, F, hF_smooth, hrep⟩ := hsmooth
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hUo _ hqU
  let δ : ℝ := r / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceND n) ℝ
  have hbox_sub : ∀ x ∈ Metric.closedBall (0 : SpaceND n) δ,
      ∀ t ∈ Metric.closedBall t₀ (2 * δ), WithLp.toLp 2 (x, t) ∈ U := fun x hx t ht ↦ by
    refine hr_ball ?_
    rw [Metric.mem_ball, dist_eq_norm,
      show (WithLp.toLp 2 (x, t) : SpaceTimeND n) - WithLp.toLp 2 ((0 : SpaceND n), t₀) =
        WithLp.toLp 2 (x, t - t₀) from WithLp.ofLp_injective (p := 2) (Prod.ext (by simp) rfl)]
    have hn := norm_toLp_spaceTimeND_le x (t - t₀)
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_closedBall, dist_eq_norm] at ht
    dsimp only [δ] at hx ht; linarith
  obtain ⟨η, hη_nn, hη_int_pos, hη_sub⟩ := exists_nonneg_cutoff_integral_pos t₀ hδ
  let c_norm : ℝ := (∫ t : ℝ, η t)⁻¹
  let η₁ : 𝓓((⊤ : Opens ℝ), ℝ) := c_norm • η
  have hη₁_int : (∫ t : ℝ, η₁ t) = 1 := by
    change (∫ t : ℝ, c_norm * η t) = 1
    rw [integral_const_mul]; exact inv_mul_cancel₀ hη_int_pos.ne'
  have hη₁_supp : tsupport η₁ ⊆ Metric.closedBall t₀ δ :=
    (tsupport_smul_subset_right (fun _ : ℝ ↦ c_norm) (η : ℝ → ℝ)).trans
      (hη_sub.trans Metric.ball_subset_closedBall)
  refine ⟨Metric.ball (0 : SpaceND n) δ, Metric.isOpen_ball,
    Metric.mem_ball_self hδ,
    fun x : SpaceND n ↦ ∫ t : ℝ, η₁ t • F (WithLp.toLp 2 (x, t)), ?_, fun ψ hψ_supp ↦ ?_⟩
  · let K : Set ℝ := tsupport (η₁ : ℝ → ℝ)
    have hK_comp : IsCompact K := η₁.hasCompactSupport
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
    let μK : Measure K := Measure.comap (Subtype.val : K → ℝ) volume
    have : IsFiniteMeasure μK :=
      ⟨by dsimp [μK]; rw [(MeasurableEmbedding.subtype_coe hK_comp.measurableSet).comap_apply]
          simpa using hK_comp.measure_lt_top⟩
    refine (TauCeti.contDiffOn_integral_smul_of_contDiffOn (integrable_const (μ := μK) (1 : ℝ))
      continuous_subtype_val (Metric.isOpen_ball.prod Metric.isOpen_ball)
      ((η₁.contDiff.comp contDiff_snd).contDiffOn.smul (hF_smooth.comp e.symm.contDiff.contDiffOn
        fun p hp ↦ hbox_sub p.1 (Metric.ball_subset_closedBall hp.1)
          p.2 (Metric.ball_subset_closedBall hp.2)))
      (U := Metric.ball (0 : SpaceND n) δ) fun x hx y ↦ ⟨hx,
        Metric.closedBall_subset_ball (by linarith) (hη₁_supp y.2)⟩).congr fun x _ ↦ ?_
    change (∫ t : ℝ, η₁ t • F (WithLp.toLp 2 (x, t))) =
      ∫ y : K, (1 : ℝ) • (η₁ y.1 • F (WithLp.toLp 2 (x, y.1))) ∂μK
    simp only [one_smul]
    rw [MeasureTheory.integral_subtype_comap hK_comp.measurableSet
      (fun t : ℝ ↦ η₁ t • F (WithLp.toLp 2 (x, t)))]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      simp [image_eq_zero_of_notMem_tsupport ht]).symm
  · let χ_prod : 𝓓((⊤ : Opens (SpaceND n × ℝ)), ℝ) :=
      TestFunction.prodSMulCLM η₁ (subset_univ _) ψ
    let φ : 𝓓((⊤ : Opens (SpaceTimeND n)), ℝ) :=
      e.symm.transportTestFunction (mapsTo_univ _ _) χ_prod
    have hφ_U : tsupport φ ⊆ U := fun p hp ↦ by
      have hcoe : (φ : SpaceTimeND n → ℝ) = χ_prod ∘ e := by ext z; simp [φ]
      rw [hcoe] at hp
      obtain ⟨hx_supp, ht_supp⟩ := TestFunction.tsupport_prodSMulCLM_subset
        (ψ := η₁) (hV := subset_univ _) ψ (tsupport_comp_subset_preimage χ_prod e.continuous hp)
      rw [← show WithLp.toLp 2 ((e p).1, (e p).2) = p from WithLp.ofLp_injective (p := 2) rfl]
      exact hbox_sub _ (Metric.ball_subset_closedBall (hψ_supp hx_supp))
        _ (Metric.closedBall_subset_closedBall (by dsimp only [δ]; linarith) (hη₁_supp ht_supp))
    have hpair_eq :
        (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u₀) ψ =
        (stationaryLiftND n u₀) φ := by
      unfold stationaryLiftND; rw [Distribution.transportCLM_apply]
      have htr : e.transportTestFunction (mapsTo_univ _ _) φ = χ_prod := by ext z; simp [φ, χ_prod]
      rw [htr, Distribution.tensorProduct_prodSMulCLM, constOneDistr1D_def,
        Distribution.ofFun_apply (locallyIntegrableOn_const (1 : ℂ))]
      rw [show (∫ t : ℝ, η₁ t • (1 : ℂ)) = 1 by
        rw [show (fun t : ℝ ↦ η₁ t • (1 : ℂ)) = fun t : ℝ ↦ ((η₁ t : ℝ) : ℂ) by
          ext t; simp [Complex.real_smul], integral_complex_ofReal, hη₁_int, Complex.ofReal_one],
        mul_one]
    rw [hpair_eq, hrep φ hφ_U]
    have hmp : MeasurePreserving (e.symm : SpaceND n × ℝ → SpaceTimeND n) volume volume :=
      WithLp.volume_preserving_toLp (SpaceND n) ℝ
    rw [← hmp.integral_comp e.symm.toHomeomorph.measurableEmbedding
      (fun p : SpaceTimeND n ↦ φ p • F p), Measure.volume_eq_prod,
      MeasureTheory.integral_prod _ (by
        rw [← Measure.volume_eq_prod]
        exact (hmp.integrable_comp_emb e.symm.toHomeomorph.measurableEmbedding).mpr
          (TestFunction.integrable_smul (Ω := ⟨U, hUo⟩) ⟨φ, φ.contDiff, φ.hasCompactSupport,
            hφ_U⟩ (hF_smooth.continuousOn.locallyIntegrableOn hUo.measurableSet)))]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have heq : ∀ t : ℝ,
        φ (e.symm (x, t)) • F (e.symm (x, t)) = ψ x • (η₁ t • F (WithLp.toLp 2 (x, t))) := by
      intro t
      rw [show φ (e.symm (x, t)) = η₁ t * ψ x by simp [φ, χ_prod],
        show e.symm (x, t) = WithLp.toLp 2 (x, t) from rfl,
        Complex.real_smul, Complex.real_smul, Complex.real_smul]; push_cast; ring
    dsimp only; rw [← integral_smul]
    exact integral_congr_ae (.of_forall heq)

/-- Singular support of the stationary lift `u(x, t) ≡ r^λ` (`Section 7`, Proposition
`\ref{prop:NLWnD}`, line 650): for `1 ≤ n` and `-n < λ < 0`,
`\mathrm{sing\,supp}(u) = \{(0, t) : t \in \mathbb{R}\}`. -/
theorem singularSupport_stationaryLiftND_radPow {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    (hlam_gt : -(n : ℝ) < lam) (hlam_lt : lam < 0) :
    (stationaryLiftND n (radPowTempered n lam)).singularSupport =
      {q : SpaceTimeND n | q.ofLp.1 = 0} := by
  ext q
  simp only [Distribution.mem_singularSupport_iff, Opens.mem_top, true_and, Set.mem_ofPred_eq]
  constructor
  · intro hnot_smooth; by_contra hq1; apply hnot_smooth
    refine ⟨{p : SpaceTimeND n | p.ofLp.1 ≠ 0}, isOpen_ne.preimage
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceND n) ℝ).continuous.fst),
      hq1, fun p : SpaceTimeND n ↦ radPowFun n (lam : ℂ) p.ofLp.1,
      (contDiffOn_radPowFun_ne_zero n lam).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceND n) ℝ).contDiff.fst.contDiffOn
        fun _ hp ↦ hp,
      fun φ _ ↦ stationaryLiftND_radPowTempered_apply hn hlam_gt φ⟩
  · intro hq1 hsmooth
    have hq_not : WithLp.toLp 2 ((0 : SpaceND n), q.ofLp.2) ∉
        (stationaryLiftND n (radPowTempered n lam)).singularSupport := by
      rw [Distribution.notMem_singularSupport_iff (Opens.mem_top _),
        ← show q = WithLp.toLp 2 ((0 : SpaceND n), q.ofLp.2) from
          WithLp.ofLp_injective (p := 2) (Prod.ext hq1 rfl)]
      exact hsmooth
    have h0_mem : (0 : SpaceND n) ∈ Distribution.singularSupport
        (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) (radPowTempered n lam)) :=
      by
      rw [singularSupport_radPowTempered hn hlam_gt hlam_lt]; exact Set.mem_singleton 0
    exact isSmoothNear_zero_of_stationaryLiftND _ q.ofLp.2 hq_not h0_mem

/-! ### Stationary anomalous solutions in higher dimensions (`Proposition \ref{prop:NLWnD}`) -/

private lemma scaling_const_eq_nd {n p : ℕ} (hn : 3 ≤ n) (hp : 2 ≤ p)
    (hLp : (n : ℝ) < ((n : ℝ) - 2) * (p : ℝ)) :
    let lam : ℝ := 2 / (1 - (p : ℝ))
    let A : ℝ := (-(lam * (lam + (n : ℝ) - 2))) ^ ((1 : ℝ) / ((p : ℝ) - 1))
    0 < A ∧ A * (-(lam * (lam + (n : ℝ) - 2))) = A ^ p := by
  intro lam A
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1p : (1 : ℝ) - (p : ℝ) < 0 := by linarith
  have hr : 0 < (p : ℝ) - 1 := by linarith
  have hlam_lt : lam < 0 := div_neg_of_pos_of_neg zero_lt_two h1p
  have h2_pos : 0 < lam + (n : ℝ) - 2 := by
    have heq2 : lam + (n : ℝ) - 2 = (((n : ℝ) - 2) * (p : ℝ) - (n : ℝ)) / ((p : ℝ) - 1) := by
      dsimp [lam]; field_simp [h1p.ne, hr.ne']; ring
    rw [heq2]; exact div_pos (by linarith) hr
  have hc : 0 < -(lam * (lam + (n : ℝ) - 2)) := by nlinarith
  refine ⟨Real.rpow_pos_of_pos hc _, ?_⟩
  have hexp : (1 : ℝ) / ((p : ℝ) - 1) + 1 = ((1 : ℝ) / ((p : ℝ) - 1)) * (p : ℝ) := by
    field_simp [hr.ne']; ring
  calc A * (-(lam * (lam + (n : ℝ) - 2)))
      = (-(lam * (lam + (n : ℝ) - 2))) ^ ((1 : ℝ) / ((p : ℝ) - 1)) *
          (-(lam * (lam + (n : ℝ) - 2))) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (-(lam * (lam + (n : ℝ) - 2))) ^ ((1 : ℝ) / ((p : ℝ) - 1) + 1) :=
      (Real.rpow_add hc _ _).symm
    _ = ((-(lam * (lam + (n : ℝ) - 2))) ^ ((1 : ℝ) / ((p : ℝ) - 1))) ^ (p : ℝ) := by
      rw [hexp, Real.rpow_mul hc.le]
    _ = A ^ p := Real.rpow_natCast A p

/-- Stationary higher-dimensional wave equation (`Section 7`, Eq. `\eqref{eq:NLWnD}` repaired,
line 648): for `n ≥ 3`, `p ≥ 2`, `n < (n - 2) p`, and `λ = 2 / (1 - p)`, `u(x, t) ≡ r^λ`
satisfies `\partial_t^2 u - \Delta u = -\lambda(\lambda + n - 2) u^p` in the sense of
distributions with `u^p = r^{\lambda p} = r^{\lambda - 2} \in L^1_{\mathrm{loc}}(\mathbb{R}^n)`. -/
theorem stationaryLiftND_radPow_solves_NLWnD {n p : ℕ} (hn : 3 ≤ n) (hp : 2 ≤ p)
    (hLp : (n : ℝ) < ((n : ℝ) - 2) * (p : ℝ)) :
    let lam : ℝ := 2 / (1 - (p : ℝ))
    waveOpND n (stationaryLiftND n (radPowTempered n lam)) =
      (-(lam * (lam + (n : ℝ) - 2) : ℝ) : ℂ) •
        stationaryLiftND n (radPowTempered n ((p : ℝ) * lam)) := by
  intro lam
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1p : (1 : ℝ) - (p : ℝ) < 0 := by linarith
  have hexp : lam - 2 = (p : ℝ) * lam := by dsimp [lam]; field_simp [h1p.ne]; ring
  have h2 : 0 < lam + (n : ℝ) - 2 := by
    have heq2 : lam + (n : ℝ) - 2 = (((n : ℝ) - 2) * (p : ℝ) - (n : ℝ)) / ((p : ℝ) - 1) := by
      dsimp [lam]; field_simp [h1p.ne, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
    rw [heq2]; exact div_pos (by linarith) (by linarith)
  have hpole : ∀ k : ℕ, lam ≠ -(n : ℝ) - 2 * (k : ℝ) := fun k ↦ by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hpole2 : ∀ k : ℕ, lam - 2 ≠ -(n : ℝ) - 2 * (k : ℝ) := fun k ↦ by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  rw [waveOpND_stationaryLiftND, laplacian_radPowTempered (by omega) hpole hpole2, hexp]
  unfold stationaryLiftND
  rw [map_smul, Distribution.smul_tensorProduct]
  ext φ
  simp only [neg_apply, smul_apply, Distribution.transportCLM_apply, smul_eq_mul]
  push_cast; ring

/-- Counterexample to the unadjusted 1D coefficient `-\lambda(\lambda - 1)` printed in
Eq. `\eqref{eq:NLWnD}` (`main.tex`, line 648): at `n = 3`, `p = 4`, `\lambda = -2/3`,
`-\lambda(\lambda + n - 2) = 2/9 \neq -10/9 = -\lambda(\lambda - 1)` and the stationary wave
operator `waveOpND 3 (stationaryLiftND 3 (radPowTempered 3 (-2/3)))` does not equal
`(-((-2/3) * (-2/3 - 1) : ℝ) : ℂ) • stationaryLiftND 3 (radPowTempered 3 (-8/3))`. -/
theorem counterexample_eq_NLWnD_printed :
    let lam : ℝ := 2 / (1 - (4 : ℝ))
    (-(lam * (lam + (3 : ℝ) - 2) : ℝ) ≠ -(lam * (lam - 1) : ℝ)) ∧
    waveOpND 3 (stationaryLiftND 3 (radPowTempered 3 lam)) ≠
      (-(lam * (lam - 1) : ℝ) : ℂ) •
        stationaryLiftND 3 (radPowTempered 3 ((4 : ℝ) * lam)) := by
  intro lam
  have hlam_eq : lam = -2 / 3 := by dsimp [lam]; norm_num
  have hcoeff : -(lam * (lam + (3 : ℝ) - 2) : ℝ) ≠ -(lam * (lam - 1) : ℝ) := by
    rw [hlam_eq]; norm_num
  refine ⟨hcoeff, fun heq ↦ ?_⟩
  have hsol : waveOpND 3 (stationaryLiftND 3 (radPowTempered 3 lam)) =
      (-(lam * (lam + (3 : ℝ) - 2) : ℝ) : ℂ) •
        stationaryLiftND 3 (radPowTempered 3 ((4 : ℝ) * lam)) :=
    stationaryLiftND_radPow_solves_NLWnD (n := 3) (p := 4) (by norm_num) (by norm_num)
      (by norm_num)
  have hscalar_ne : (((-(lam * (lam + (3 : ℝ) - 2)) - -(lam * (lam - 1)) : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hcoeff)
  have hdist0 : stationaryLiftND 3 (radPowTempered 3 ((4 : ℝ) * lam)) = 0 := by
    ext φ
    have hsub := congrFun (congrArg DFunLike.coe (sub_eq_zero.mpr (hsol.symm.trans heq))) φ
    simp only [sub_apply, zero_apply, smul_apply, smul_eq_mul] at hsub
    have hmul : (((-(lam * (lam + (3 : ℝ) - 2)) - -(lam * (lam - 1)) : ℝ)) : ℂ) *
        stationaryLiftND 3 (radPowTempered 3 ((4 : ℝ) * lam)) φ = 0 := by
      push_cast at hsub ⊢; linear_combination hsub
    exact (mul_eq_zero.mp hmul).resolve_left hscalar_ne
  have := nontrivial_spaceND (n := 3) (by norm_num)
  let x₀ : SpaceND 3 := EuclideanSpace.single 0 (2 : ℝ)
  let q₀ : SpaceTimeND 3 := WithLp.toLp 2 (x₀, (0 : ℝ))
  obtain ⟨φ, hφ_nonneg, hφ_int_pos, hφ_supp⟩ :=
    exists_nonneg_cutoff_integral_pos q₀ (ρ := (1 / 2 : ℝ)) (by norm_num)
  have hpair0 := congrFun (congrArg DFunLike.coe hdist0) φ
  rw [zero_apply, stationaryLiftND_radPowTempered_apply (by norm_num)
    (by rw [hlam_eq]; norm_num : -(3 : ℝ) < (4 : ℝ) * lam) φ] at hpair0
  have hsupp_bound : ∀ p ∈ tsupport (φ : SpaceTimeND 3 → ℝ),
      p.ofLp.1 ≠ 0 ∧ (5 / 2 : ℝ) ^ ((4 : ℝ) * lam) ≤ ‖p.ofLp.1‖ ^ ((4 : ℝ) * lam) := fun p hp ↦ by
    have hb : ‖p - q₀‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hφ_supp hp
    have hx_sub : ‖p.ofLp.1 - x₀‖ ≤ ‖p - q₀‖ := by
      have hsq : ‖p.ofLp.1 - x₀‖ ^ 2 ≤ ‖p - q₀‖ ^ 2 := by
        have h1 := WithLp.prod_norm_sq_eq_of_L2 (p - q₀)
        change _ = ‖p.ofLp.1 - x₀‖ ^ 2 + ‖p.ofLp.2 - 0‖ ^ 2 at h1
        nlinarith [sq_nonneg ‖p.ofLp.2 - 0‖]
      nlinarith [norm_nonneg (p.ofLp.1 - x₀), norm_nonneg (p - q₀)]
    have hx₀_norm : ‖x₀‖ = 2 := by
      rw [EuclideanSpace.norm_eq]; simp [x₀]
    have hx_low : 3 / 2 ≤ ‖p.ofLp.1‖ := by
      have := norm_sub_norm_le x₀ p.ofLp.1; rw [norm_sub_rev] at this; linarith
    have hx_up : ‖p.ofLp.1‖ ≤ 5 / 2 := by
      have := norm_add_le x₀ (p.ofLp.1 - x₀); simpa [sub_add_cancel] using this.trans (by linarith)
    have hx_ne : p.ofLp.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    exact ⟨hx_ne, Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx_ne) hx_up
      (by rw [hlam_eq]; norm_num)⟩
  let c₀ : ℝ := (5 / 2 : ℝ) ^ ((4 : ℝ) * lam)
  have hint_c : Integrable (fun p : SpaceTimeND 3 ↦
      φ p • radPowFun 3 (((4 : ℝ) * lam : ℝ) : ℂ) p.ofLp.1) volume := by
    have hcont : ContinuousOn (fun p : SpaceTimeND 3 ↦
        φ p • radPowFun 3 (((4 : ℝ) * lam : ℝ) : ℂ) p.ofLp.1)
        (tsupport (φ : SpaceTimeND 3 → ℝ)) :=
      φ.continuous.continuousOn.smul
        ((contDiffOn_radPowFun_ne_zero 3 ((4 : ℝ) * lam)).continuousOn.comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceND 3) ℝ).continuous.fst.continuousOn
          fun p hp ↦ (hsupp_bound p hp).1)
    refine ((hcont.integrableOn_compact φ.hasCompactSupport).integrable_indicator
      φ.hasCompactSupport.measurableSet).congr (.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ tsupport (φ : SpaceTimeND 3 → ℝ)
    · simp [Set.indicator_of_mem hp]
    · simp [Set.indicator_of_notMem hp, image_eq_zero_of_notMem_tsupport hp]
  have hcomm : (∫ p : SpaceTimeND 3, φ p • radPowFun 3 (((4 : ℝ) * lam : ℝ) : ℂ) p.ofLp.1).re =
      ∫ p : SpaceTimeND 3, (φ p • radPowFun 3 (((4 : ℝ) * lam : ℝ) : ℂ) p.ofLp.1).re := by
    simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hint_c).symm
  have hle : c₀ * ∫ p : SpaceTimeND 3, φ p ≤
      (∫ p : SpaceTimeND 3, φ p • radPowFun 3 (((4 : ℝ) * lam : ℝ) : ℂ) p.ofLp.1).re := by
    rw [hcomm, ← integral_const_mul]
    refine integral_mono (φ.continuous.integrable_of_hasCompactSupport
      φ.hasCompactSupport |>.const_mul c₀) hint_c.re fun p ↦ ?_
    by_cases hp : p ∈ tsupport (φ : SpaceTimeND 3 → ℝ)
    · obtain ⟨hx_ne, hpow_ge⟩ := hsupp_bound p hp
      rw [radPowFun_of_ne_zero (((4 : ℝ) * lam : ℝ) : ℂ) hx_ne,
        ← Complex.ofReal_cpow (norm_nonneg p.ofLp.1),
        Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm c₀]
      exact mul_le_mul_of_nonneg_left hpow_ge (hφ_nonneg p)
    · simp [image_eq_zero_of_notMem_tsupport hp]
  rw [hpair0, Complex.zero_re] at hle
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 2) ((4 : ℝ) * lam)
  linarith [mul_pos hc₀_pos hφ_int_pos]

/-- **Proposition `\ref{prop:NLWnD}` repaired (`Section 7`, lines 641–655)**:
Let `n ≥ 3`. For every `s < n / 2`, there exist `λ < 0` and an integer `p ≥ 2` with
`n < (n - 2) p` such that:
(a) `u₀(x) = r^λ` belongs to `H^s_loc(ℝ^n) ∩ L^p_loc(ℝ^n)` with `(r^λ)^p = r^{λ - 2} ∈ L^1_loc(ℝ^n)`
and `sing supp u₀ = {0}`, and
(b) `u(x, t) ≡ u₀(x)` belongs to `H^s_loc(ℝ^{n+1})`, satisfies
`\partial_t^2 u - \Delta u = -\lambda(\lambda + n - 2) u^p` with `sing supp u = {0} × ℝ`, and
the rescaled profile `u_A = A r^λ` (`A = (-\lambda(\lambda + n - 2))^{1/(p - 1)} > 0`) solves
`\partial_t^2 u_A - \Delta u_A = u_A^p` with `u_A ∈ H^s_loc(ℝ^n)`, `u_A ⊗ 1 ∈ H^s_loc(ℝ^{n+1})`,
`sing supp u_A = {0}`, and `sing supp(u_A ⊗ 1) = {0} × ℝ`. -/
theorem prop_NLWnD_repaired {n : ℕ} (hn : 3 ≤ n) {s : ℝ} (hs : s < (n : ℝ) / 2) :
    ∃ (lam : ℝ) (p : ℕ), lam < 0 ∧ 2 ≤ p ∧ (n : ℝ) < ((n : ℝ) - 2) * (p : ℝ) ∧
      MemDistributionSobolevLoc s
        (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) (radPowTempered n lam)) ∧
      MemDistributionSobolevLoc s (stationaryLiftND n (radPowTempered n lam)) ∧
      LocallyIntegrable (radPowFun n (lam : ℂ)) volume ∧
      LocallyIntegrable (fun x : SpaceND n ↦ ‖radPowFun n (lam : ℂ) x‖ ^ p) volume ∧
      (∀ x : SpaceND n, x ≠ 0 →
        (radPowFun n (lam : ℂ) x) ^ p = radPowFun n (((p : ℝ) * lam : ℝ) : ℂ) x) ∧
      Distribution.singularSupport
        (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) (radPowTempered n lam)) =
        {0} ∧
      waveOpND n (stationaryLiftND n (radPowTempered n lam)) =
        (-(lam * (lam + (n : ℝ) - 2) : ℝ) : ℂ) •
          stationaryLiftND n (radPowTempered n ((p : ℝ) * lam)) ∧
      (stationaryLiftND n (radPowTempered n lam)).singularSupport =
        {q : SpaceTimeND n | q.ofLp.1 = 0} ∧
      let A : ℝ := (-(lam * (lam + (n : ℝ) - 2))) ^ ((1 : ℝ) / ((p : ℝ) - 1))
      let u_A : 𝓢'(SpaceND n, ℂ) := (A : ℂ) • radPowTempered n lam
      0 < A ∧
      MemDistributionSobolevLoc s
        (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u_A) ∧
      MemDistributionSobolevLoc s (stationaryLiftND n u_A) ∧
      Distribution.singularSupport
        (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u_A) = {0} ∧
      (stationaryLiftND n u_A).singularSupport = {q : SpaceTimeND n | q.ofLp.1 = 0} ∧
      waveOpND n (stationaryLiftND n u_A) =
        (1 : ℂ) • stationaryLiftND n (((A ^ p : ℝ) : ℂ) • radPowTempered n ((p : ℝ) * lam)) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let gap : ℝ := (n : ℝ) / 2 - s
  have hgap : 0 < gap := by dsimp [gap]; linarith
  let p : ℕ := max (n + 2) (Nat.ceil (2 / gap) + 2)
  have hp2 : 2 ≤ p := le_trans (by omega) (le_max_left (n + 2) _)
  have hp_gt_n1 : (n : ℝ) + 1 < (p : ℝ) := by
    have h2 : ((n + 2 : ℕ) : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    push_cast at h2; linarith
  have hLp : (n : ℝ) < ((n : ℝ) - 2) * (p : ℝ) := by nlinarith
  let lam : ℝ := 2 / (1 - (p : ℝ))
  have h1p : (1 : ℝ) - (p : ℝ) < 0 := by linarith
  have hlam_lt : lam < 0 := div_neg_of_pos_of_neg zero_lt_two h1p
  have hexp : lam - 2 = (p : ℝ) * lam := by dsimp [lam]; field_simp [h1p.ne]; ring
  obtain ⟨hlam2_gt, _, hloc_u, hloc_up, hpow_eq⟩ := radPowFun_memLpLoc_and_pow_eq hn hp2 hLp
  have hlam_gt : -(n : ℝ) < lam := by linarith
  have hs_lt : s < lam + (n : ℝ) / 2 := by
    have h1 : 2 / gap ≤ (Nat.ceil (2 / gap) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (2 / gap) + 2 : ℕ) : ℝ) ≤ (p : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    push_cast at h2
    have h3 : 2 / gap < (p : ℝ) - 1 := by linarith
    have h4 : 2 < ((p : ℝ) - 1) * gap := (div_lt_iff₀ hgap).mp h3
    have h5 : 2 / ((p : ℝ) - 1) < gap := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    have hlam_eq : lam = -(2 / ((p : ℝ) - 1)) := by
      dsimp [lam]; field_simp [h1p.ne, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
    dsimp [gap] at h5; linarith
  have hsob0 : MemDistributionSobolevLoc s
      (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) (radPowTempered n lam)) :=
    (rem_HsPropertiesOfPseudofunctions2_a1 (by omega) hlam_gt hlam_lt s).mpr hs_lt
  have hsoblift : MemDistributionSobolevLoc s (stationaryLiftND n (radPowTempered n lam)) :=
    memDistributionSobolevLoc_stationaryLiftND (radPowTempered n lam) hsob0
  have hss0 : Distribution.singularSupport
      (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) (radPowTempered n lam)) =
      {0} :=
    singularSupport_radPowTempered (by omega) hlam_gt hlam_lt
  have hwave : waveOpND n (stationaryLiftND n (radPowTempered n lam)) =
      (-(lam * (lam + (n : ℝ) - 2) : ℝ) : ℂ) •
        stationaryLiftND n (radPowTempered n ((p : ℝ) * lam)) :=
    stationaryLiftND_radPow_solves_NLWnD hn hp2 hLp
  have hss := singularSupport_stationaryLiftND_radPow (by omega) hlam_gt hlam_lt
  obtain ⟨hA_pos, hA_eq⟩ := scaling_const_eq_nd hn hp2 hLp
  have hAc_ne : (((-(lam * (lam + (n : ℝ) - 2))) ^ ((1 : ℝ) / ((p : ℝ) - 1)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hA_pos.ne'
  refine ⟨lam, p, hlam_lt, hp2, hLp, hsob0, hsoblift, hloc_u, hloc_up, fun x hx ↦ ?_,
    hss0, hwave, hss, ?_⟩
  · rw [hpow_eq x hx, ← hexp]
  · intro A u_A
    have hsob_uA : MemDistributionSobolevLoc s
        (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u_A) := by
      intro ψ
      have heq : realCutoffTempered ψ
          (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) u_A) =
          (A : ℂ) • realCutoffTempered ψ
            (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND n)) (radPowTempered n lam)) :=
        by
        ext φ
        rw [realCutoffTempered_apply, smul_apply, realCutoffTempered_apply]
        dsimp only [u_A]
        rw [map_smul, Distribution.complexPairing_smul, smul_eq_mul]
      rw [heq]
      exact (hsob0 ψ).smul (A : ℂ)
    refine ⟨hA_pos, hsob_uA, memDistributionSobolevLoc_stationaryLiftND u_A hsob_uA, ?_, ?_, ?_⟩
    · dsimp only [u_A]; rw [map_smul, singularSupport_smul_of_ne_zero hAc_ne, hss0]
    · dsimp only [u_A]; rw [stationaryLiftND_smul, singularSupport_smul_of_ne_zero hAc_ne, hss]
    · have hwave_smul : waveOpND n ((A : ℂ) • stationaryLiftND n (radPowTempered n lam)) =
          (A : ℂ) • waveOpND n (stationaryLiftND n (radPowTempered n lam)) := by
        ext φ
        simp [waveOpND_apply, Distribution.lineDerivOp_apply_apply, map_neg,
          Finset.mul_sum, mul_sub]
      dsimp only [u_A]
      rw [stationaryLiftND_smul, hwave_smul, hwave, stationaryLiftND_smul, smul_smul, smul_smul]
      congr 1
      rw [one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal hA_eq

/-- Counterexample to the literal range `p ≥ 2, n ≥ 2` stated in `Section 7`, Remark `(b)` after
Proposition `\ref{prop:NLWnD}` (`main.tex`, line 659): at `n = 3` and `p = 2`,
`λ = 2 / (1 - p) = -2` satisfies `-3 < λ < -3/2 < 0`, so `r^λ` is nonzero and belongs to
`H^s(ℝ^3)` for every `s < -1/2` (in particular for `s = -1`). The sharp exclusion holds for
`4 ≤ n * (p - 1)` (`rem_not_memSobolev_NLWnD`), which includes every `(n, p)` satisfying the
`L^p_loc` condition `n < (n - 2) * p` of Proposition `\ref{prop:NLWnD}`. -/
theorem counterexample_rem_not_memSobolev_NLWnD_n3_p2 :
    let lam : ℝ := 2 / (1 - (2 : ℝ))
    radPowTempered 3 lam ≠ 0 ∧
      (radPowTempered 3 lam).MemSobolev (-1 : ℝ) 2 := by
  dsimp only
  have hlam : (2 : ℝ) / (1 - (2 : ℝ)) = -2 := by norm_num
  rw [hlam]
  refine ⟨?_, (rem_HsPropertiesOfPseudofunctions2_a2 (n := 3) (lam := -2) (by omega)
    (by norm_num) (by norm_num) (-1)).mpr ⟨by norm_num, by norm_num⟩⟩
  intro hzero
  have hss : Distribution.singularSupport
      (TemperedDistribution.toDistribution (⊤ : Opens (SpaceND 3)) (radPowTempered 3 (-2 : ℝ))) =
      {0} :=
    singularSupport_radPowTempered (n := 3) (lam := -2) (by omega) (by norm_num) (by norm_num)
  rw [hzero, map_zero, Distribution.singularSupport_zero] at hss
  exact Set.singleton_ne_empty (0 : SpaceND 3) hss.symm

/-- **Non-membership in global `H^s(ℝ^n)`** (`Section 7`, remark `(b)` after
Proposition `\ref{prop:NLWnD}`, line 659): for `n ≥ 2` and any integer `p ≥ 2` with
`4 ≤ n (p - 1)` (in particular for all `n ≥ 3, p ≥ 3`, all `n ≥ 4, p ≥ 2`, and all `(n, p)`
satisfying Proposition `\ref{prop:NLWnD}`), `λ = 2 / (1 - p) ≥ -n / 2`, so `r^λ ∉ H^s(ℝ^n)` for
every `s : ℝ`. -/
theorem rem_not_memSobolev_NLWnD {n p : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) (hnp : 4 ≤ n * (p - 1))
    (s : ℝ) :
    let lam : ℝ := 2 / (1 - (p : ℝ))
    ¬ (radPowTempered n lam).MemSobolev s 2 := by
  intro lam hmem
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1p : (1 : ℝ) - (p : ℝ) < 0 := by linarith
  have hlam_lt : lam < 0 := div_neg_of_pos_of_neg zero_lt_two h1p
  have hnp_real : (4 : ℝ) ≤ (n : ℝ) * ((p : ℝ) - 1) := by
    have h1 : (4 : ℝ) ≤ ((n * (p - 1) : ℕ) : ℝ) := by exact_mod_cast hnp
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at h1; exact h1
  have hlam_ge : -(n : ℝ) / 2 ≤ lam := by rw [le_div_iff_of_neg h1p]; linarith
  have hlam_gt : -(n : ℝ) < lam := by linarith
  have hcond := (rem_HsPropertiesOfPseudofunctions2_a2 (by omega) hlam_gt hlam_lt s).mp hmem
  linarith [hcond.1]

end AnomalousWaveND

end Papers.arxiv_2302_13772
