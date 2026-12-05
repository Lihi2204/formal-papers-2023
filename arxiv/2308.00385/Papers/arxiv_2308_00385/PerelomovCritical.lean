module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, Martin
   Rathmair, "Phase retrieval in Fock space and perturbation of Liouville sets",
   arXiv:2308.00385, https://arxiv.org/abs/2308.00385, DOI: https://doi.org/10.4171/rmi/1517.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00385.Defs
import Papers.arxiv_2308_00385.DeterministicPhaseRetrieval
import PaperLib.Analysis.SeipSamplingInterpolation.CriticalDensity
import PaperLib.Analysis.SeipSamplingInterpolation.PlanarLattice
import PaperLib.Analysis.SeipSamplingInterpolation.WeylTranslation
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Perelomov Critical Lattices and Modified Weierstrass Sigma Witnesses

This module establishes the shift-membership property in Bargmann–Fock spaces, finite-removal
invariance of Fock Liouville sets, Perelomov's uniqueness theorem for planar lattices including
single-point and two-point removals at critical density, and the explicit modified Weierstrass
sigma witness showing critical lattices fail to be Liouville sets in Philipp Grohs, Lukas Liehr,
and Martin Rathmair's *"Phase retrieval in Fock space and perturbation of Liouville sets"*
(`arXiv:2308.00385`, DOI `10.4171/rmi/1517`), proved under standard Lean axioms.

## Main declarations

- Shift membership and finite-removal invariance: `bargmannFock_shift_mem`,
  `IsFockLiouvilleSet.diff_finite`.
- Perelomov's theorem and critical-density witness: `perelomov_uniqueness`,
  `perelomov_critical_remove_one`, `critical_lattice_witness`,
  `not_isFockUniquenessSet_of_subset_critical_remove_two`, `perelomov_critical_remove_two`,
  `perelomov_critical_remove_nontrivial`, `critical_lattice_not_liouville`,
  `latticeArea_lt_of_isFockLiouvilleSet`,
  `mul_abs_det_lt_of_isFockLiouvilleSet_realMatrixLattice`.

## Source correspondence

From `main.tex` (`arXiv:2308.00385`, dated 2025-03-06):

- Section 3 (`main.tex:471-473`, `\label{eq:shift_episolon}`): `bargmannFock_shift_mem`.
- Section 4.2 (`main.tex:602-646`, `\label{thm:perelomov}`, `\label{rem:critical_density}`):
  `perelomov_uniqueness`, `perelomov_critical_remove_one`, `critical_lattice_witness`,
  `perelomov_critical_remove_two`, `perelomov_critical_remove_nontrivial`,
  `critical_lattice_not_liouville`, `latticeArea_lt_of_isFockLiouvilleSet`,
  `mul_abs_det_lt_of_isFockLiouvilleSet_realMatrixLattice`.

-/

public noncomputable section

open Asymptotics Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2308_00385

/-! ### 1. Shift Membership in Bargmann–Fock Spaces and Finite-Removal Invariance -/

/-- For every `F : Complex.BargmannFockSpace α`, `s : ℂ`, and `ε > 0`, the translated function
`z ↦ F (z + s)` belongs to `Complex.BargmannFockSpace (α + ε)`. -/
theorem bargmannFock_shift_mem {α ε : ℝ} [hα : Fact (0 < α)] (hε : 0 < ε) [Fact (0 < α + ε)]
    (F : Complex.BargmannFockSpace α) (s : ℂ) :
    ∃ F_s : Complex.BargmannFockSpace (α + ε), ∀ z : ℂ, F_s z = F (z + s) := by
  have hα_pos : 0 < α := hα.out
  have hsum_pos : 0 < α + ε := add_pos hα_pos hε
  let δ : ℝ := ε / (2 * α)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let C_s : ℝ := α * (1 + δ⁻¹) * ‖s‖ ^ 2
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ F (z + s)) :=
    F.differentiable.comp (differentiable_id.add_const s)
  have hsq_est : ∀ z : ℂ, α * ‖z + s‖ ^ 2 ≤ (α + ε / 2) * ‖z‖ ^ 2 + C_s := fun z ↦ by
    have htri : ‖z + s‖ ^ 2 ≤ (‖z‖ + ‖s‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z s) 2
    have hyoung : (‖z‖ + ‖s‖) ^ 2 ≤ (1 + δ) * ‖z‖ ^ 2 + (1 + δ⁻¹) * ‖s‖ ^ 2 := by
      have hnonneg : 0 ≤ δ⁻¹ * (δ * ‖z‖ - ‖s‖) ^ 2 := by positivity
      have hid : (1 + δ) * ‖z‖ ^ 2 + (1 + δ⁻¹) * ‖s‖ ^ 2 - (‖z‖ + ‖s‖) ^ 2 =
          δ⁻¹ * (δ * ‖z‖ - ‖s‖) ^ 2 := by
        field_simp [hδ_pos.ne']
        ring
      linarith
    have hmul : α * ‖z + s‖ ^ 2 ≤ α * ((1 + δ) * ‖z‖ ^ 2 + (1 + δ⁻¹) * ‖s‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (htri.trans hyoung) hα_pos.le
    have hαδ : α * (1 + δ) = α + ε / 2 := by
      dsimp only [δ]
      field_simp [hα_pos.ne']
    calc α * ‖z + s‖ ^ 2
        ≤ α * (1 + δ) * ‖z‖ ^ 2 + α * (1 + δ⁻¹) * ‖s‖ ^ 2 := by linarith
      _ = (α + ε / 2) * ‖z‖ ^ 2 + C_s := by rw [hαδ]
  have hint_half : Integrable (fun z : ℂ ↦ ((ε / 2) / Real.pi) *
      Real.exp (-(ε / 2) * ‖z‖ ^ 2)) volume := by
    simpa using (Complex.integrable_gaussianPlanarMeasure_iff (by positivity : 0 ≤ ε / 2)).mp
      (Complex.integrable_norm_pow_gaussianPlanarMeasure (by positivity : 0 < ε / 2) 0)
  have hmemLp : MemLp (fun z : ℂ ↦ F (z + s)) 2 (Complex.gaussianPlanarMeasure (α + ε)) := by
    rw [memLp_two_iff_integrable_sq_norm hdiff.continuous.aestronglyMeasurable,
      Complex.integrable_gaussianPlanarMeasure_iff hsum_pos.le]
    let K : ℝ := ((α + ε) / (ε / 2)) * Real.exp C_s * ‖F‖ ^ 2
    refine (hint_half.const_mul K).mono' (by have := hdiff.continuous; fun_prop)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by rw [smul_eq_mul]; positivity), smul_eq_mul]
    have hF_sq : ‖F (z + s)‖ ^ 2 ≤ Real.exp ((α + ε / 2) * ‖z‖ ^ 2 + C_s) * ‖F‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (F.norm_apply_le (z + s)) 2
      rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
        show 2 * (α / 2 * ‖z + s‖ ^ 2) = α * ‖z + s‖ ^ 2 by ring] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hsq_est z)) (sq_nonneg _))
    calc ((α + ε) / Real.pi) * Real.exp (-(α + ε) * ‖z‖ ^ 2) * ‖F (z + s)‖ ^ 2
        ≤ ((α + ε) / Real.pi) * Real.exp (-(α + ε) * ‖z‖ ^ 2) *
            (Real.exp ((α + ε / 2) * ‖z‖ ^ 2 + C_s) * ‖F‖ ^ 2) := by gcongr
      _ = K * (((ε / 2) / Real.pi) * Real.exp (-(ε / 2) * ‖z‖ ^ 2)) := by
          dsimp only [K]
          rw [Real.exp_add, mul_comm (Real.exp ((α + ε / 2) * ‖z‖ ^ 2)) (Real.exp C_s)]
          have hexp : Real.exp (-(α + ε) * ‖z‖ ^ 2) * Real.exp ((α + ε / 2) * ‖z‖ ^ 2) =
              Real.exp (-(ε / 2) * ‖z‖ ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          calc ((α + ε) / Real.pi) * Real.exp (-(α + ε) * ‖z‖ ^ 2) *
                (Real.exp C_s * Real.exp ((α + ε / 2) * ‖z‖ ^ 2) * ‖F‖ ^ 2)
              = ((α + ε) / Real.pi) * Real.exp C_s * ‖F‖ ^ 2 *
                  (Real.exp (-(α + ε) * ‖z‖ ^ 2) * Real.exp ((α + ε / 2) * ‖z‖ ^ 2)) := by ring
            _ = ((α + ε) / Real.pi) * Real.exp C_s * ‖F‖ ^ 2 *
                  Real.exp (-(ε / 2) * ‖z‖ ^ 2) := by rw [hexp]
            _ = ((α + ε) / (ε / 2)) * Real.exp C_s * ‖F‖ ^ 2 *
                  (((ε / 2) / Real.pi) * Real.exp (-(ε / 2) * ‖z‖ ^ 2)) := by
                field_simp [hε.ne', Real.pi_pos.ne']
  exact ⟨Complex.BargmannFockSpace.ofEntire hdiff hmemLp, fun z ↦ by simp⟩

/-- Removing any finite subset preserves the Fock Liouville property. -/
theorem IsFockLiouvilleSet.diff_finite {α : ℝ} [Fact (0 < α)] {Λ S : Set ℂ}
    (hΛ : IsFockLiouvilleSet α Λ) (hS : S.Finite) : IsFockLiouvilleSet α (Λ \ S) := by
  obtain ⟨R, hR⟩ := hS.isCompact.isBounded.subset_closedBall (0 : ℂ)
  refine (hΛ.diff_closedBall R).mono ?_
  intro z hz
  exact ⟨hz.1, fun hzS ↦ hz.2 (hR hzS)⟩

/-! ### 2. Perelomov's Lattice Uniqueness Theorem and Critical-Density Witness -/

/-- **Perelomov's lattice uniqueness theorem**: a planar lattice `Λ = span ℤ {ω₁, ω₂}` with
noncollinear periods `(conj ω₁ * ω₂).im ≠ 0` is a uniqueness set for `BargmannFockSpace α` if and
only if its fundamental parallelogram area satisfies `latticeArea ω₁ ω₂ ≤ π / α`. -/
theorem perelomov_uniqueness {α : ℝ} [hα : Fact (0 < α)] {ω₁ ω₂ : ℂ}
    (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) :
    Complex.IsFockUniquenessSet α (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) ↔
      latticeArea ω₁ ω₂ ≤ Real.pi / α := by
  rw [Complex.isFockUniquenessSet_span_int_pair_iff_area hω, ← latticeArea_apply,
    le_div_iff₀ hα.out, mul_comm]

private def paraMap (τ : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun u := (u.re : ℂ) + (u.im : ℂ) * τ
  map_add' u v := by simp only [add_re, add_im, ofReal_add]; ring
  map_smul' c u := by simp [Complex.real_smul]; ring

private lemma paraMap_apply (τ u : ℂ) : paraMap τ u = (u.re : ℂ) + (u.im : ℂ) * τ := rfl

private lemma paraMap_injective {τ : ℂ} (hτ : 0 < τ.im) : Function.Injective (paraMap τ) := by
  intro u v huv
  have him : (paraMap τ u).im = (paraMap τ v).im := congrArg Complex.im huv
  have hre : (paraMap τ u).re = (paraMap τ v).re := congrArg Complex.re huv
  simp only [paraMap_apply, add_im, ofReal_im, zero_add, mul_im, ofReal_re, zero_mul, add_zero,
    add_re, mul_re, sub_zero] at him hre
  have huim : u.im = v.im := mul_right_cancel₀ hτ.ne' him
  exact Complex.ext (by linarith [show u.im * τ.re = v.im * τ.re by rw [huim]]) huim

private def paraEquiv {τ : ℂ} (hτ : 0 < τ.im) : ℂ ≃L[ℝ] ℂ :=
  (LinearEquiv.ofInjectiveEndo (paraMap τ) (paraMap_injective hτ)).toContinuousLinearEquiv

private lemma coe_paraEquiv {τ : ℂ} (hτ : 0 < τ.im) : (paraEquiv hτ : ℂ → ℂ) = paraMap τ := rfl

private lemma modularLatticeSigma_bounded_weighted {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ,
      ‖Complex.modularLatticeSigma τ z‖ * Real.exp (-(Real.pi / (2 * τ.im)) * ‖z‖ ^ 2) ≤ M := by
  let K : Set ℂ := paraMap τ '' (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1)
  have hK_cpt : IsCompact K := (isCompact_Icc.reProdIm isCompact_Icc).image
    (by rw [← coe_paraEquiv hτ]; exact (paraEquiv hτ).continuous)
  let u : ℂ → ℝ := fun z ↦
    ‖Complex.modularLatticeSigma τ z‖ * Real.exp (-(Real.pi / (2 * τ.im)) * ‖z‖ ^ 2)
  have hu_cont : Continuous u := by
    have := (Complex.differentiable_modularLatticeSigma hτ).continuous; dsimp only [u]; fun_prop
  obtain ⟨w_max, _, hmax⟩ := hK_cpt.exists_isMaxOn ⟨0, ⟨0, by simp [mem_reProdIm], map_zero _⟩⟩
    hu_cont.continuousOn
  refine ⟨u w_max, mul_nonneg (norm_nonneg _) (Real.exp_pos _).le, fun z ↦ ?_⟩
  let v := (paraEquiv hτ).symm z
  let m : ℤ := ⌊v.re⌋
  let n : ℤ := ⌊v.im⌋
  let v₀ : ℂ := ((v.re - (m : ℝ) : ℝ) : ℂ) + ((v.im - (n : ℝ) : ℝ) : ℂ) * Complex.I
  let w₀ : ℂ := paraMap τ v₀
  have hv₀_mem : v₀ ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := by
    simp only [v₀, mem_reProdIm, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_zero, add_zero, add_im, mul_im, zero_add, mem_Icc]
    exact ⟨⟨by linarith [Int.floor_le v.re], by linarith [Int.lt_floor_add_one v.re]⟩,
      ⟨by linarith [Int.floor_le v.im], by linarith [Int.lt_floor_add_one v.im]⟩⟩
  have hz_eq : w₀ + ((m : ℂ) + (n : ℂ) * τ) = z := by
    rw [← (paraEquiv hτ).apply_symm_apply z, coe_paraEquiv hτ]
    simp only [w₀, v₀, paraMap_apply, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_zero, add_zero, add_im, mul_im, zero_add]; push_cast; ring
  change u z ≤ u w_max
  rw [← hz_eq, show u (w₀ + ((m : ℂ) + (n : ℂ) * τ)) = u w₀ from
    Complex.norm_modularLatticeSigma_mul_exp_add_lattice hτ w₀ m n]
  exact hmax ⟨v₀, hv₀_mem, rfl⟩

private lemma quotient_entire_of_vanishing_unit_tau {τ : ℂ} (hτ : 0 < τ.im)
    {g : ℂ → ℂ} (hg_diff : Differentiable ℂ g)
    (hg : ∀ z ∈ (Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ) : Set ℂ), g z = 0) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ (∀ z, g z = h z * Complex.modularLatticeSigma τ z) ∧
      ∀ z ∉ (Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ) : Set ℂ),
        h z = g z / Complex.modularLatticeSigma τ z := by
  classical
  let L : Set ℂ := Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ)
  have hL_mem : ∀ z : ℂ, z ∈ L ↔ ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * τ := fun z ↦ by
    simp [L, Complex.mem_span_int_pair_iff]
  have hL_sig : ∀ z : ℂ, z ∈ L ↔ Complex.modularLatticeSigma τ z = 0 := fun z ↦ by
    rw [hL_mem, Complex.modularLatticeSigma_eq_zero_iff hτ]
  have hL_disc := Complex.isUniformlyDiscrete_span_int_pair (ω₁ := 1) (ω₂ := τ)
    (by simpa using hτ.ne')
  let h : ℂ → ℂ := fun z ↦
    if z ∈ L then deriv g z / deriv (Complex.modularLatticeSigma τ) z
    else g z / Complex.modularLatticeSigma τ z
  refine ⟨h, fun z₀ ↦ ?_, fun z ↦ ?_, fun z hz ↦ by dsimp only [L, h]; simp [hz]⟩
  · by_cases hz₀ : z₀ ∈ L
    · obtain ⟨m, n, rfl⟩ := (hL_mem z₀).mp hz₀
      have han_sig :=
        (Complex.differentiable_modularLatticeSigma hτ).differentiableOn.analyticOnNhd
          isOpen_univ ((m : ℂ) + (n : ℂ) * τ) (mem_univ _)
      have hderiv_ne : deriv (Complex.modularLatticeSigma τ) ((m : ℂ) + (n : ℂ) * τ) ≠ 0 :=
        han_sig.deriv.analyticOrderAt_eq_zero.mp (by
          simpa using (analyticOrderAt_deriv_eq_iff han_sig ((hL_sig _).mp hz₀) (n := 0)).mp
            (by simpa using Complex.analyticOrderAt_modularLatticeSigma_lattice hτ m n))
      obtain ⟨δ, hδ, hpair⟩ := Metric.isUniformlyDiscrete_iff.mp hL_disc
      have hd_g : Differentiable ℂ (dslope g ((m : ℂ) + (n : ℂ) * τ)) := differentiableOn_univ.mp
        ((differentiableOn_dslope univ_mem).mpr hg_diff.differentiableOn)
      have hd_s : Differentiable ℂ (dslope (Complex.modularLatticeSigma τ)
          ((m : ℂ) + (n : ℂ) * τ)) :=
        differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr
          (Complex.differentiable_modularLatticeSigma hτ).differentiableOn)
      refine ((hd_g _).div (hd_s _) (by rwa [dslope_same])).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with w hw
      by_cases hweq : w = (m : ℂ) + (n : ℂ) * τ
      · subst hweq; simp [h, hz₀, dslope_same]
      · have hw_nL : w ∉ L := fun hwL ↦ (hpair w hwL _ hz₀ hweq).not_gt (mem_ball.mp hw)
        change h w = dslope g ((m : ℂ) + (n : ℂ) * τ) w /
          dslope (Complex.modularLatticeSigma τ) ((m : ℂ) + (n : ℂ) * τ) w
        simp only [h, hw_nL, ↓reduceIte, dslope_of_ne _ hweq, slope_def_field, hg _ hz₀,
          (hL_sig _).mp hz₀, sub_zero]
        field_simp [sub_ne_zero.mpr hweq]
    · have hs_ne : Complex.modularLatticeSigma τ z₀ ≠ 0 := mt (hL_sig z₀).mpr hz₀
      exact ((hg_diff z₀).div (Complex.differentiable_modularLatticeSigma hτ z₀)
        hs_ne).congr_of_eventuallyEq (Eventually.mono
          (((Complex.differentiable_modularLatticeSigma hτ).continuous.isOpen_preimage _
            isOpen_ne).mem_nhds hs_ne) fun w hw ↦ by simp [h, mt (hL_sig w).mp hw])
  · by_cases hz : z ∈ L
    · simp [h, hz, hg z hz, (hL_sig z).mp hz]
    · simp [h, hz, div_mul_cancel₀ _ (mt (hL_sig z).mpr hz)]

private lemma linear_mul_sigma_of_vanishing_punctured_unit_tau {τ : ℂ} (hτ : 0 < τ.im)
    [Fact (0 < Real.pi / τ.im)] (f : Complex.BargmannFockSpace (Real.pi / τ.im))
    (hf : ∀ z ∈ (Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ) : Set ℂ) \ {0}, f z = 0) :
    ∃ a b : ℂ, ∀ z : ℂ, z * f z = (b + a * z) * Complex.modularLatticeSigma τ z := by
  let L : Set ℂ := Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ)
  have hL_mem : ∀ z : ℂ, z ∈ L ↔ ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * τ := fun z ↦ by
    simp [L, Complex.mem_span_int_pair_iff]
  have hL_sig : ∀ z : ℂ, z ∈ L ↔ Complex.modularLatticeSigma τ z = 0 := fun z ↦ by
    rw [hL_mem, Complex.modularLatticeSigma_eq_zero_iff hτ]
  have hg_diff : Differentiable ℂ (fun z : ℂ ↦ z * f z) := differentiable_id.mul f.differentiable
  have hg_zero : ∀ z ∈ L, z * f z = 0 := fun z hz ↦ by
    by_cases hz0 : z = 0
    · simp [hz0]
    · simp [hf z ⟨hz, hz0⟩]
  obtain ⟨h, hdiff, hmul, hdiv⟩ := quotient_entire_of_vanishing_unit_tau hτ hg_diff hg_zero
  let h₁ : ℂ → ℂ := dslope h 0
  have hh₁_diff : Differentiable ℂ h₁ :=
    differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr hdiff.differentiableOn)
  have hpara_cont : Continuous (paraMap τ) := by
    rw [← coe_paraEquiv hτ]; exact (paraEquiv hτ).continuous
  let ends : Set ℝ := {-1 / 2, 1 / 2}
  have hends_cpt : IsCompact ends := (Set.toFinite ends).isCompact
  let F₀ : Set ℂ := (Icc (-1 / 2 : ℝ) (1 / 2) ×ℂ ends) ∪ (ends ×ℂ Icc (-1 / 2 : ℝ) (1 / 2))
  let B₀ : Set ℂ := paraMap τ '' F₀
  have hF₀_cpt : IsCompact F₀ :=
    (isCompact_Icc.reProdIm hends_cpt).union (hends_cpt.reProdIm isCompact_Icc)
  have hB₀_cpt : IsCompact B₀ := hF₀_cpt.image hpara_cont
  have hB₀_ne : B₀.Nonempty := ⟨paraMap τ ((1 / 2 : ℝ) : ℂ), ⟨((1 / 2 : ℝ) : ℂ),
    Or.inr ⟨by rw [mem_preimage]; exact Set.mem_insert_of_mem _ (by norm_num),
      by rw [mem_preimage, Complex.ofReal_im, mem_Icc]; norm_num⟩, rfl⟩⟩
  have hB₀_nL : ∀ z ∈ B₀, z ∉ L := by
    rintro _ ⟨u, hu, rfl⟩ hmem
    obtain ⟨m, n, hmne⟩ := (hL_mem _).mp hmem
    have hu_eq : u = (m : ℂ) + (n : ℂ) * Complex.I :=
      paraMap_injective hτ (by rw [hmne]; simp [paraMap_apply])
    have hnot_half : ∀ k : ℤ, (k : ℝ) ∉ ends := fun k hk ↦ by
      rcases Set.mem_insert_iff.mp hk with hk1 | hk2
      · have : (2 * k : ℤ) = -1 := mod_cast (by linarith : 2 * (k : ℝ) = -1); omega
      · have : (2 * k : ℤ) = 1 :=
          mod_cast (by linarith [Set.mem_singleton_iff.mp hk2] : 2 * (k : ℝ) = 1); omega
    rcases hu with hu1 | hu2
    · exact hnot_half n (by simpa [hu_eq] using hu1.2)
    · exact hnot_half m (by simpa [hu_eq] using hu2.1)
  let u_sig : ℂ → ℝ := fun z ↦
    ‖Complex.modularLatticeSigma τ z‖ * Real.exp (-(Real.pi / (2 * τ.im)) * ‖z‖ ^ 2)
  have hu_cont : Continuous u_sig := by
    have := (Complex.differentiable_modularLatticeSigma hτ).continuous
    dsimp only [u_sig]; fun_prop
  obtain ⟨w_min, hw_minB, hmin⟩ := hB₀_cpt.exists_isMinOn hB₀_ne hu_cont.continuousOn
  have hc₀_pos : 0 < u_sig w_min :=
    mul_pos (norm_pos_iff.mpr (mt (hL_sig w_min).mpr (hB₀_nL w_min hw_minB))) (Real.exp_pos _)
  let L_inv : ℂ →L[ℝ] ℂ := (paraEquiv hτ).symm.toContinuousLinearMap
  let M_bnd : ℝ := ‖f‖ / u_sig w_min + ‖h 0‖ * (2 * (1 + ‖L_inv‖))
  have hh₁_le : ∀ z : ℂ, ‖h₁ z‖ ≤ M_bnd := fun z ↦ by
    let v := (paraEquiv hτ).symm z
    let N : ℕ := Nat.ceil |v.re| + Nat.ceil |v.im| + 1
    let rN : ℝ := 1 / 2 + (N : ℝ)
    have hrN_pos : 0 < rN := by dsimp only [rN]; positivity
    have hrN_ge : 1 ≤ rN := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := mod_cast (by omega : 1 ≤ N)
      dsimp only [rN]; linarith
    let U_N : Set ℂ := Ioo (-rN) rN ×ℂ Ioo (-rN) rN
    let K_N : Set ℂ := paraMap τ '' U_N
    have hKN_bdd : Bornology.IsBounded K_N :=
      (((isCompact_Icc (a := -rN) (b := rN)).reProdIm
        (isCompact_Icc (a := -rN) (b := rN))).image hpara_cont).isBounded.subset
        (image_mono fun u hu ↦ ⟨Ioo_subset_Icc_self hu.1, Ioo_subset_Icc_self hu.2⟩)
    have hz_cl : z ∈ closure K_N := by
      refine image_closure_subset_closure_image hpara_cont ⟨v, ?_, ?_⟩
      · rw [closure_reProdIm, closure_Ioo (neg_lt_self hrN_pos).ne, mem_reProdIm,
          mem_Icc, mem_Icc]
        have hre : |v.re| ≤ (N : ℝ) := (Nat.le_ceil _).trans (mod_cast (by omega))
        have him : |v.im| ≤ (N : ℝ) := (Nat.le_ceil _).trans (mod_cast (by omega))
        dsimp only [rN]
        exact ⟨⟨by linarith [neg_abs_le v.re], by linarith [le_abs_self v.re]⟩,
          ⟨by linarith [neg_abs_le v.im], by linarith [le_abs_self v.im]⟩⟩
      · rw [← coe_paraEquiv hτ]; exact (paraEquiv hτ).apply_symm_apply z
    refine Complex.norm_le_of_forall_mem_frontier_norm_le hKN_bdd hh₁_diff.diffContOnCl
      (fun w hw ↦ ?_) hz_cl
    rw [show frontier K_N = paraMap τ '' frontier U_N by
      dsimp only [K_N]; rw [← coe_paraEquiv hτ]
      exact ((paraEquiv hτ).toHomeomorph.image_frontier _).symm] at hw
    obtain ⟨u, hu_fr, rfl⟩ := hw
    rw [frontier_reProdIm, closure_Ioo (neg_lt_self hrN_pos).ne,
      frontier_Ioo (neg_lt_self hrN_pos)] at hu_fr
    let m : ℤ := ⌈u.re - 1 / 2⌉
    let n : ℤ := ⌈u.im - 1 / 2⌉
    let u₀ : ℂ := ((u.re - (m : ℝ) : ℝ) : ℂ) + ((u.im - (n : ℝ) : ℝ) : ℂ) * Complex.I
    have hu₀_F₀ : u₀ ∈ F₀ := by
      have hcm : ∀ x : ℝ, x - (⌈x - 1 / 2⌉ : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := fun x ↦
        ⟨by linarith [Int.ceil_lt_add_one (x - 1 / 2)], by linarith [Int.le_ceil (x - 1 / 2)]⟩
      have hch : ∀ x : ℝ, x ∈ ({-rN, rN} : Set ℝ) →
          x - (⌈x - 1 / 2⌉ : ℝ) ∈ ({-1 / 2, 1 / 2} : Set ℝ) := fun x hx ↦
        Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (by
          rcases Set.mem_insert_iff.mp hx with rfl | hx2
          · rw [show -rN - 1 / 2 = ((-1 - (N : ℤ) : ℤ) : ℝ) by dsimp only [rN]; push_cast; ring,
              Int.ceil_intCast]; dsimp only [rN]; push_cast; ring
          · rw [Set.mem_singleton_iff.mp hx2,
              show rN - 1 / 2 = ((N : ℤ) : ℝ) by dsimp only [rN]; push_cast; ring,
              Int.ceil_intCast]; dsimp only [rN]; push_cast; ring))
      have hu₀_re : u₀.re = u.re - (m : ℝ) := by simp [u₀]
      have hu₀_im : u₀.im = u.im - (n : ℝ) := by simp [u₀]
      rcases hu_fr with ⟨hre, him⟩ | ⟨hre, him⟩
      · exact Or.inl ⟨by rw [mem_preimage, hu₀_re]; exact hcm u.re,
          by rw [mem_preimage, hu₀_im]; exact hch u.im him⟩
      · exact Or.inr ⟨by rw [mem_preimage, hu₀_re]; exact hch u.re hre,
          by rw [mem_preimage, hu₀_im]; exact hcm u.im⟩
    have hu_eq : paraMap τ u = paraMap τ u₀ + ((m : ℂ) + (n : ℂ) * τ) := by
      simp only [u₀, paraMap_apply, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, add_zero, add_im, mul_im, zero_add]
      push_cast; ring
    have hu_nL : paraMap τ u ∉ L := fun hmem ↦ hB₀_nL (paraMap τ u₀) ⟨u₀, hu₀_F₀, rfl⟩ (by
      have hm_mem : (m : ℂ) + (n : ℂ) * τ ∈ L := (hL_mem _).mpr ⟨m, n, rfl⟩
      dsimp only [L] at hmem hm_mem ⊢
      rw [SetLike.mem_coe] at hmem hm_mem ⊢
      have hsub := Submodule.sub_mem (Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ)) hmem hm_mem
      rwa [hu_eq, add_sub_cancel_right] at hsub)
    have hu_norm_ge : 1 ≤ ‖u‖ := by
      rcases hu_fr with ⟨_, him⟩ | ⟨hre, _⟩
      · have habs : |u.im| = rN := by
          rcases Set.mem_insert_iff.mp him with h1 | h2
          · rw [show u.im = -rN from h1, abs_neg, abs_of_pos hrN_pos]
          · rw [Set.mem_singleton_iff.mp h2, abs_of_pos hrN_pos]
        exact hrN_ge.trans (habs ▸ Complex.abs_im_le_norm u)
      · have habs : |u.re| = rN := by
          rcases Set.mem_insert_iff.mp hre with h1 | h2
          · rw [show u.re = -rN from h1, abs_neg, abs_of_pos hrN_pos]
          · rw [Set.mem_singleton_iff.mp h2, abs_of_pos hrN_pos]
        exact hrN_ge.trans (habs ▸ Complex.abs_re_le_norm u)
    have hw_ne : paraMap τ u ≠ 0 := fun h0 ↦ hu_nL (h0 ▸ Submodule.zero_mem _)
    have hw_inv_le : ‖paraMap τ u‖⁻¹ ≤ 2 * (1 + ‖L_inv‖) := by
      have h1 : 1 ≤ (1 + ‖L_inv‖) * ‖paraMap τ u‖ := by
        calc (1 : ℝ) ≤ ‖u‖ := hu_norm_ge
          _ = ‖L_inv (paraMap τ u)‖ := by
              dsimp only [L_inv]
              rw [ContinuousLinearEquiv.coe_coe, ← coe_paraEquiv hτ,
                (paraEquiv hτ).symm_apply_apply]
          _ ≤ ‖L_inv‖ * ‖paraMap τ u‖ := L_inv.le_opNorm _
          _ ≤ (1 + ‖L_inv‖) * ‖paraMap τ u‖ := by gcongr; linarith
      have hw_pos : 0 < ‖paraMap τ u‖ := norm_pos_iff.mpr hw_ne
      rw [inv_le_iff_one_le_mul₀ hw_pos]
      nlinarith
    have hu_sig_ge : u_sig w_min ≤ u_sig (paraMap τ u) := by
      rw [hu_eq, show u_sig (paraMap τ u₀ + ((m : ℂ) + (n : ℂ) * τ)) = u_sig (paraMap τ u₀) from
        Complex.norm_modularLatticeSigma_mul_exp_add_lattice hτ (paraMap τ u₀) m n]
      exact hmin ⟨u₀, hu₀_F₀, rfl⟩
    have hf_le : ‖f (paraMap τ u)‖ ≤
        Real.exp ((Real.pi / (2 * τ.im)) * ‖paraMap τ u‖ ^ 2) * ‖f‖ := by
      simpa [show (Real.pi / τ.im) / 2 = Real.pi / (2 * τ.im) by ring] using
        f.norm_apply_le (paraMap τ u)
    have hsig_pos : 0 < ‖Complex.modularLatticeSigma τ (paraMap τ u)‖ :=
      norm_pos_iff.mpr (mt (hL_sig _).mpr hu_nL)
    have hquot_le : ‖f (paraMap τ u) / Complex.modularLatticeSigma τ (paraMap τ u)‖ ≤
        ‖f‖ / u_sig w_min := by
      rw [norm_div, div_le_div_iff₀ hsig_pos hc₀_pos]
      have hden : u_sig w_min * Real.exp ((Real.pi / (2 * τ.im)) * ‖paraMap τ u‖ ^ 2) ≤
          ‖Complex.modularLatticeSigma τ (paraMap τ u)‖ :=
        calc u_sig w_min * Real.exp ((Real.pi / (2 * τ.im)) * ‖paraMap τ u‖ ^ 2)
            ≤ u_sig (paraMap τ u) * Real.exp ((Real.pi / (2 * τ.im)) * ‖paraMap τ u‖ ^ 2) := by
              gcongr
          _ = ‖Complex.modularLatticeSigma τ (paraMap τ u)‖ := by
              dsimp only [u_sig]; rw [mul_assoc, ← Real.exp_add]; simp
      calc ‖f (paraMap τ u)‖ * u_sig w_min
          ≤ (Real.exp ((Real.pi / (2 * τ.im)) * ‖paraMap τ u‖ ^ 2) * ‖f‖) * u_sig w_min := by
            gcongr
        _ = ‖f‖ * (u_sig w_min * Real.exp ((Real.pi / (2 * τ.im)) * ‖paraMap τ u‖ ^ 2)) := by ring
        _ ≤ ‖f‖ * ‖Complex.modularLatticeSigma τ (paraMap τ u)‖ := by gcongr
    have hh₁_eq : h₁ (paraMap τ u) =
        f (paraMap τ u) / Complex.modularLatticeSigma τ (paraMap τ u) -
          h 0 * (paraMap τ u)⁻¹ := by
      dsimp only [h₁]
      rw [dslope_of_ne _ hw_ne, slope_def_field, sub_zero, hdiv _ hu_nL]
      field_simp [hw_ne, mt (hL_sig _).mpr hu_nL]
    rw [hh₁_eq]
    calc ‖f (paraMap τ u) / Complex.modularLatticeSigma τ (paraMap τ u) -
            h 0 * (paraMap τ u)⁻¹‖
        ≤ ‖f (paraMap τ u) / Complex.modularLatticeSigma τ (paraMap τ u)‖ +
            ‖h 0‖ * ‖paraMap τ u‖⁻¹ := by
          simpa [norm_mul, norm_inv] using
            norm_sub_le (f (paraMap τ u) / Complex.modularLatticeSigma τ (paraMap τ u))
              (h 0 * (paraMap τ u)⁻¹)
      _ ≤ ‖f‖ / u_sig w_min + ‖h 0‖ * (2 * (1 + ‖L_inv‖)) := by gcongr
  obtain ⟨a, ha⟩ := hh₁_diff.exists_eq_const_of_bounded
    (isBounded_iff_forall_norm_le.mpr ⟨M_bnd, fun _ ⟨z, hz⟩ ↦ hz ▸ hh₁_le z⟩)
  refine ⟨a, h 0, fun z ↦ ?_⟩
  rw [hmul z]
  congr 1
  by_cases hz : z = 0
  · subst hz; simp
  · have hd : h₁ z = a := congrFun ha z
    dsimp only [h₁] at hd
    rw [dslope_of_ne _ hz, slope_def_field, sub_zero, div_eq_iff hz] at hd
    linear_combination hd

private lemma isFockUniquenessSet_punctured_unit_tau {τ : ℂ} (hτ : 0 < τ.im)
    [Fact (0 < Real.pi / τ.im)] :
    Complex.IsFockUniquenessSet (Real.pi / τ.im)
      ((Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ) : Set ℂ) \ {0}) := by
  rw [Complex.isFockUniquenessSet_iff]
  intro f hf
  obtain ⟨a, b, hlin⟩ := linear_mul_sigma_of_vanishing_punctured_unit_tau hτ f hf
  let L : Set ℂ := Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ)
  have hL_sig : ∀ z : ℂ, z ∈ L ↔ Complex.modularLatticeSigma τ z = 0 := fun z ↦ by
    simp [L, Complex.mem_span_int_pair_iff, Complex.modularLatticeSigma_eq_zero_iff hτ]
  let u_sig : ℂ → ℝ := fun z ↦
    ‖Complex.modularLatticeSigma τ z‖ * Real.exp (-(Real.pi / (2 * τ.im)) * ‖z‖ ^ 2)
  have hu_cont : Continuous u_sig := by
    have := (Complex.differentiable_modularLatticeSigma hτ).continuous
    dsimp only [u_sig]; fun_prop
  let p₀ : ℂ := paraMap τ (1 / 2 + 1 / 2 * Complex.I)
  have hp₀_nL : p₀ ∉ L := fun hmem ↦ by
    obtain ⟨m, n, hmne⟩ := Complex.mem_span_int_pair_iff.mp hmem
    dsimp only [p₀] at hmne
    have heq : (1 / 2 : ℂ) + 1 / 2 * Complex.I = (m : ℂ) + (n : ℂ) * Complex.I :=
      paraMap_injective hτ (by rw [hmne]; simp [paraMap_apply])
    have hre : (1 / 2 : ℝ) = (m : ℝ) := by simpa using congrArg Complex.re heq
    have : (2 * m : ℤ) = 1 := mod_cast (by linarith : 2 * (m : ℝ) = 1); omega
  have hp₀_pos : 0 < u_sig p₀ :=
    mul_pos (norm_pos_iff.mpr (mt (hL_sig p₀).mpr hp₀_nL)) (Real.exp_pos _)
  have hopen_P : IsOpen (paraMap τ '' (Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1)) := by
    rw [← coe_paraEquiv hτ]
    exact (paraEquiv hτ).toHomeomorph.isOpenMap _ (isOpen_Ioo.reProdIm isOpen_Ioo)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_P p₀
    ⟨1 / 2 + 1 / 2 * Complex.I, by simp [mem_reProdIm]; norm_num, rfl⟩
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hu_cont.continuousAt
    (u_sig p₀ / 2) (half_pos hp₀_pos)
  let ρ : ℝ := min r δ
  have hρ_pos : 0 < ρ := lt_min hr_pos hδ_pos
  have hρ_sub : ball p₀ ρ ⊆ paraMap τ '' (Ioo (0 : ℝ) 1 ×ℂ Ioo (0 : ℝ) 1) :=
    (ball_subset_ball (min_le_left _ _)).trans hr_sub
  have hρ_val : ∀ w ∈ ball p₀ ρ, u_sig p₀ / 2 ≤ u_sig w := fun w hw ↦ by
    have h1 := hδ_ball ((ball_subset_ball (min_le_right _ _)) hw)
    rw [Real.dist_eq, abs_lt] at h1; linarith
  let B : ℕ × ℕ → Set ℂ := fun mn ↦ (· + ((mn.1 : ℂ) + (mn.2 : ℂ) * τ)) '' ball p₀ ρ
  have hB_meas : ∀ mn : ℕ × ℕ, MeasurableSet (B mn) := fun mn ↦
    (Homeomorph.addRight ((mn.1 : ℂ) + (mn.2 : ℂ) * τ)).toMeasurableEquiv.measurableSet_image.mpr
      isOpen_ball.measurableSet
  have hB_disj : Pairwise fun mn₁ mn₂ ↦ Disjoint (B mn₁) (B mn₂) :=
    fun mn₁ mn₂ hmne ↦ Set.disjoint_left.mpr fun z ⟨w₁, hw₁, hz₁⟩ ⟨w₂, hw₂, hz₂⟩ ↦ by
      obtain ⟨u₁, hu₁, rfl⟩ := hρ_sub hw₁
      obtain ⟨u₂, hu₂, rfl⟩ := hρ_sub hw₂
      have heq : paraMap τ (u₁ + (mn₁.1 : ℂ) + (mn₁.2 : ℂ) * Complex.I) =
          paraMap τ (u₂ + (mn₂.1 : ℂ) + (mn₂.2 : ℂ) * Complex.I) := by
        simp only [paraMap_apply, add_re, natCast_re, mul_re, I_re, mul_zero, natCast_im, I_im,
          mul_one, sub_zero, add_zero, add_im, mul_im, ofReal_add, ofReal_natCast] at *
        linear_combination hz₁.trans hz₂.symm
      have hinj := paraMap_injective hτ heq
      have hre := congrArg Complex.re hinj
      have him := congrArg Complex.im hinj
      simp only [add_re, natCast_re, mul_re, I_re, mul_zero, natCast_im, I_im, mul_one, sub_zero,
        add_zero, add_im, mul_im] at hre him
      have hm_eq : mn₁.1 = mn₂.1 := by
        have hlt1 : (mn₁.1 : ℤ) - (mn₂.1 : ℤ) < 1 :=
          mod_cast (by linarith [hu₁.1.1, hu₂.1.2] : (mn₁.1 : ℝ) - (mn₂.1 : ℝ) < 1)
        have hgt1 : (-1 : ℤ) < (mn₁.1 : ℤ) - (mn₂.1 : ℤ) :=
          mod_cast (by linarith [hu₁.1.2, hu₂.1.1] : (-1 : ℝ) < (mn₁.1 : ℝ) - (mn₂.1 : ℝ))
        omega
      have hn_eq : mn₁.2 = mn₂.2 := by
        have hlt1 : (mn₁.2 : ℤ) - (mn₂.2 : ℤ) < 1 :=
          mod_cast (by linarith [hu₁.2.1, hu₂.2.2] : (mn₁.2 : ℝ) - (mn₂.2 : ℝ) < 1)
        have hgt1 : (-1 : ℤ) < (mn₁.2 : ℤ) - (mn₂.2 : ℤ) :=
          mod_cast (by linarith [hu₁.2.2, hu₂.2.1] : (-1 : ℝ) < (mn₁.2 : ℝ) - (mn₂.2 : ℝ))
        omega
      exact hmne (Prod.ext hm_eq hn_eq)
  have hB_vol : ∀ mn : ℕ × ℕ, volume (B mn) = volume (ball p₀ ρ) := fun mn ↦ by
    rw [show B mn = (fun z : ℂ ↦ z + -((mn.1 : ℂ) + (mn.2 : ℂ) * τ)) ⁻¹' ball p₀ ρ by
      ext z; simp [B], measure_preimage_add_right]
  have hvol_pos : 0 < volume.real (ball p₀ ρ) := by
    rw [Measure.real_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hρ_pos.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
    positivity
  let g_int : ℂ → ℝ := fun z ↦ ‖f z‖ ^ 2 * Real.exp (-(Real.pi / τ.im) * ‖z‖ ^ 2)
  have hint_f : Integrable g_int volume :=
    (((Complex.integrable_gaussianPlanarMeasure_iff (div_pos Real.pi_pos hτ).le).mp
      f.integrable_norm_sq).const_mul τ.im).congr (Filter.Eventually.of_forall fun z ↦ by
        dsimp only [g_int]; rw [smul_eq_mul]; field_simp [hτ.ne', Real.pi_pos.ne'])
  have hB_ne_zero : ∀ (mn : ℕ × ℕ) (z : ℂ), z ∈ B mn → z ≠ 0 := by
    rintro mn z ⟨w, hw, rfl⟩ h0
    obtain ⟨u, hu, rfl⟩ := hρ_sub hw
    have heq : paraMap τ (u + (mn.1 : ℂ) + (mn.2 : ℂ) * Complex.I) = paraMap τ 0 := by
      rw [map_zero]
      simp only [paraMap_apply, add_re, natCast_re, mul_re, I_re, mul_zero, natCast_im, I_im,
        mul_one, sub_zero, add_zero, add_im, mul_im, ofReal_add, ofReal_natCast] at *
      linear_combination h0
    have hre := congrArg Complex.re (paraMap_injective hτ heq)
    simp only [add_re, natCast_re, mul_re, I_re, mul_zero, natCast_im, I_im, mul_one, sub_zero,
      add_zero, zero_re] at hre
    linarith [hu.1.1, Nat.cast_nonneg (α := ℝ) mn.1]
  have hpoint_low : ∀ (mn : ℕ × ℕ) (z : ℂ), z ∈ B mn →
      (u_sig p₀ / 2) ^ 2 * (‖b + a * z‖ ^ 2 / ‖z‖ ^ 2) ≤ g_int z := fun mn z hz ↦ by
    have hz_ne := hB_ne_zero mn z hz
    have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
    obtain ⟨w, hw, rfl⟩ := hz
    let sh : ℂ := (mn.1 : ℂ) + (mn.2 : ℂ) * τ
    have hu_sh : u_sig (w + sh) = u_sig w := by
      simpa [u_sig, sh, neg_mul] using
        Complex.norm_modularLatticeSigma_mul_exp_add_lattice hτ w (mn.1 : ℤ) (mn.2 : ℤ)
    have hid : ‖w + sh‖ ^ 2 * g_int (w + sh) = ‖b + a * (w + sh)‖ ^ 2 * u_sig w ^ 2 := by
      rw [← hu_sh]
      dsimp only [g_int, u_sig]
      rw [← mul_assoc, ← mul_pow, ← norm_mul, hlin (w + sh), norm_mul, mul_pow, mul_pow,
        ← Real.exp_nat_mul, Nat.cast_ofNat,
        show 2 * (-(Real.pi / (2 * τ.im)) * ‖w + sh‖ ^ 2) = -(Real.pi / τ.im) * ‖w + sh‖ ^ 2 by
          ring]
      ring
    change (u_sig p₀ / 2) ^ 2 * (‖b + a * (w + sh)‖ ^ 2 / ‖w + sh‖ ^ 2) ≤ g_int (w + sh)
    change 0 < ‖w + sh‖ ^ 2 at hz_pos
    rw [← mul_div_assoc, div_le_iff₀ hz_pos, mul_comm _ (‖w + sh‖ ^ 2), hid]
    have hw_le := hρ_val w hw
    have hhalf := (half_pos hp₀_pos).le
    calc (u_sig p₀ / 2) ^ 2 * ‖b + a * (w + sh)‖ ^ 2
        ≤ u_sig w ^ 2 * ‖b + a * (w + sh)‖ ^ 2 := by gcongr
      _ = ‖b + a * (w + sh)‖ ^ 2 * u_sig w ^ 2 := by ring
  have ha0 : a = 0 := by
    by_contra ha_ne
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne
    let M₀ : ℕ := Nat.ceil (2 * ‖b‖ / ‖a‖ + ‖p₀‖ + ρ) + 1
    have hlow_m : ∀ k : ℕ,
        (u_sig p₀ / 2) ^ 2 * (‖a‖ ^ 2 / 4) * volume.real (ball p₀ ρ) ≤
          ∫ z in B (M₀ + k, 0), g_int z := fun k ↦ by
      rw [← show ∫ _ in B (M₀ + k, 0), (u_sig p₀ / 2) ^ 2 * (‖a‖ ^ 2 / 4) =
          (u_sig p₀ / 2) ^ 2 * (‖a‖ ^ 2 / 4) * volume.real (ball p₀ ρ) by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, hB_vol _, ← Measure.real_def,
          mul_comm]]
      refine setIntegral_mono_on (integrableOn_const (hs := by
          rw [hB_vol _]; exact measure_ball_lt_top.ne)) hint_f.integrableOn (hB_meas _)
        fun z hz ↦ ?_
      refine le_trans ?_ (hpoint_low (M₀ + k, 0) z hz)
      obtain ⟨w, hw, rfl⟩ := hz
      have hw_norm : ‖w‖ ≤ ‖p₀‖ + ρ := by
        have hd : ‖w - p₀‖ < ρ := by simpa [dist_eq_norm] using hw
        linarith [norm_sub_norm_le w p₀]
      let z' : ℂ := w + (((M₀ + k : ℕ) : ℂ) + (0 : ℕ) * τ)
      have hz_norm_ge : 2 * ‖b‖ / ‖a‖ < ‖z'‖ := by
        dsimp only [z']
        simp only [Nat.cast_zero, zero_mul, add_zero]
        have hm_ge : 2 * ‖b‖ / ‖a‖ + ‖p₀‖ + ρ < ((M₀ + k : ℕ) : ℝ) := by
          have h1 : 2 * ‖b‖ / ‖a‖ + ‖p₀‖ + ρ ≤ (Nat.ceil (2 * ‖b‖ / ‖a‖ + ‖p₀‖ + ρ) : ℝ) :=
            Nat.le_ceil _
          have h2 : (Nat.ceil (2 * ‖b‖ / ‖a‖ + ‖p₀‖ + ρ) : ℝ) + 1 ≤ ((M₀ + k : ℕ) : ℝ) := by
            dsimp only [M₀]; exact_mod_cast (by omega : _ + 1 ≤ _ + 1 + k)
          linarith
        have htri := norm_sub_norm_le (((M₀ + k : ℕ) : ℂ)) (-w)
        simp only [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at htri
        rw [add_comm w]
        linarith
      have hz'_pos : 0 < ‖z'‖ := lt_of_le_of_lt (by positivity) hz_norm_ge
      have hba_ge : (‖a‖ / 2) * ‖z'‖ ≤ ‖b + a * z'‖ := by
        have h1 : 2 * ‖b‖ < ‖z'‖ * ‖a‖ := (div_lt_iff₀ ha_pos).mp hz_norm_ge
        have h2 := norm_sub_norm_le (a * z') (-b)
        rw [sub_neg_eq_add, norm_neg, norm_mul, add_comm (a * z') b] at h2
        linarith
      have hquot : ‖a‖ ^ 2 / 4 ≤ ‖b + a * z'‖ ^ 2 / ‖z'‖ ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hz'_pos)]
        have hsq := pow_le_pow_left₀ (by positivity) hba_ge 2
        nlinarith
      exact mul_le_mul_of_nonneg_left hquot (sq_nonneg _)
    let step : ℝ := (u_sig p₀ / 2) ^ 2 * (‖a‖ ^ 2 / 4) * volume.real (ball p₀ ρ)
    have hstep_pos : 0 < step := by dsimp only [step]; positivity
    have hsum_le : ∀ N : ℕ, (N : ℝ) * step ≤ ∫ z, g_int z := fun N ↦ by
      let S_N : Finset (ℕ × ℕ) := (Finset.range N).map
        ⟨fun k ↦ (M₀ + k, 0), fun k₁ k₂ h ↦ by simpa using Prod.ext_iff.mp h⟩
      calc (N : ℝ) * step
          = ∑ _k ∈ Finset.range N, step := by simp
        _ ≤ ∑ k ∈ Finset.range N, ∫ z in B (M₀ + k, 0), g_int z :=
            Finset.sum_le_sum fun k _ ↦ hlow_m k
        _ = ∑ mn ∈ S_N, ∫ z in B mn, g_int z := by dsimp only [S_N]; rw [Finset.sum_map]; rfl
        _ = ∫ z in ⋃ mn ∈ S_N, B mn, g_int z := by
            rw [integral_biUnion_finset _ (fun mn _ ↦ hB_meas mn) (hB_disj.set_pairwise _)
              (fun mn _ ↦ hint_f.integrableOn)]
        _ ≤ ∫ z, g_int z :=
            setIntegral_le_integral hint_f (Filter.Eventually.of_forall fun _ ↦ by
              dsimp only [g_int]; positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt ((∫ z, g_int z) / step)
    linarith [(div_lt_iff₀ hstep_pos).mp hN, hsum_le N]
  have hb0 : b = 0 := by
    by_contra hb_ne
    have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb_ne
    let C₀ : ℝ := ‖p₀‖ + ρ + 2 + 2 * ‖τ‖
    have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
    let S_box : ℕ → Finset (ℕ × ℕ) := fun j ↦
      Finset.Ico (2 ^ j) (2 ^ (j + 1)) ×ˢ Finset.Ico (2 ^ j) (2 ^ (j + 1))
    have hS_card : ∀ j : ℕ, (S_box j).card = (2 ^ j) ^ 2 := fun j ↦ by
      dsimp only [S_box]
      rw [Finset.card_product, Nat.card_Ico, show 2 ^ (j + 1) - 2 ^ j = 2 ^ j by
        rw [pow_succ]; omega, sq]
    let step : ℝ := (u_sig p₀ / 2) ^ 2 * (‖b‖ ^ 2 / C₀ ^ 2) * volume.real (ball p₀ ρ)
    have hstep_pos : 0 < step := by dsimp only [step]; positivity
    have hbox_low : ∀ j : ℕ, step ≤ ∑ mn ∈ S_box j, ∫ z in B mn, g_int z := fun j ↦ by
      have hmn_low : ∀ mn ∈ S_box j,
          step / (((2 ^ j) ^ 2 : ℕ) : ℝ) ≤ ∫ z in B mn, g_int z := fun mn hmn ↦ by
        rw [← show ∫ _ in B mn,
            (u_sig p₀ / 2) ^ 2 * (‖b‖ ^ 2 / (C₀ ^ 2 * ((2 ^ j : ℝ) ^ 2))) =
            step / (((2 ^ j) ^ 2 : ℕ) : ℝ) by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, hB_vol mn, ← Measure.real_def]
          dsimp only [step]
          push_cast
          field_simp [hC₀_pos.ne']]
        refine setIntegral_mono_on (integrableOn_const (hs := by
            rw [hB_vol mn]; exact measure_ball_lt_top.ne)) hint_f.integrableOn (hB_meas mn)
          fun z hz ↦ ?_
        refine le_trans ?_ (hpoint_low mn z hz)
        rw [ha0, zero_mul, add_zero]
        have hz_ne := hB_ne_zero mn z hz
        have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
        obtain ⟨w, hw, rfl⟩ := hz
        have hw_norm : ‖w‖ ≤ ‖p₀‖ + ρ := by
          have hd : ‖w - p₀‖ < ρ := by simpa [dist_eq_norm] using hw
          linarith [norm_sub_norm_le w p₀]
        have hm_lt : (mn.1 : ℝ) ≤ 2 * (2 ^ j : ℝ) := by
          have h1 : mn.1 < 2 ^ (j + 1) := (Finset.mem_Ico.mp (Finset.mem_product.mp hmn).1).2
          rw [pow_succ, mul_comm] at h1
          exact_mod_cast h1.le
        have hn_lt : (mn.2 : ℝ) ≤ 2 * (2 ^ j : ℝ) := by
          have h1 : mn.2 < 2 ^ (j + 1) := (Finset.mem_Ico.mp (Finset.mem_product.mp hmn).2).2
          rw [pow_succ, mul_comm] at h1
          exact_mod_cast h1.le
        have h2j_ge_one : (1 : ℝ) ≤ (2 ^ j : ℝ) := one_le_pow₀ (by norm_num)
        have hz_le : ‖w + ((mn.1 : ℂ) + (mn.2 : ℂ) * τ)‖ ≤ C₀ * (2 ^ j : ℝ) := by
          calc ‖w + ((mn.1 : ℂ) + (mn.2 : ℂ) * τ)‖
              ≤ ‖w‖ + ‖(mn.1 : ℂ) + (mn.2 : ℂ) * τ‖ := norm_add_le _ _
            _ ≤ ‖w‖ + (‖(mn.1 : ℂ)‖ + ‖(mn.2 : ℂ) * τ‖) :=
                add_le_add_right (norm_add_le _ _) _
            _ = ‖w‖ + (mn.1 : ℝ) + (mn.2 : ℝ) * ‖τ‖ := by
                rw [Complex.norm_natCast, norm_mul, Complex.norm_natCast]; ring
            _ ≤ (‖p₀‖ + ρ) * (2 ^ j : ℝ) + 2 * (2 ^ j : ℝ) + (2 * (2 ^ j : ℝ)) * ‖τ‖ := by
                have hwp : ‖w‖ ≤ (‖p₀‖ + ρ) * (2 ^ j : ℝ) :=
                  hw_norm.trans (le_mul_of_one_le_right (by positivity) h2j_ge_one)
                have hnt : (mn.2 : ℝ) * ‖τ‖ ≤ (2 * (2 ^ j : ℝ)) * ‖τ‖ := by gcongr
                linarith
            _ = C₀ * (2 ^ j : ℝ) := by dsimp only [C₀]; ring
        have hsq_le : ‖w + ((mn.1 : ℂ) + (mn.2 : ℂ) * τ)‖ ^ 2 ≤ C₀ ^ 2 * (2 ^ j : ℝ) ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hz_le 2
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hz_pos) hsq_le
      have hcard_pos : (((2 ^ j) ^ 2 : ℕ) : ℝ) ≠ 0 := by positivity
      calc step
          = ∑ _mn ∈ S_box j, step / (((2 ^ j) ^ 2 : ℕ) : ℝ) := by
            rw [Finset.sum_const, hS_card j, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos]
        _ ≤ ∑ mn ∈ S_box j, ∫ z in B mn, g_int z := Finset.sum_le_sum hmn_low
    have hS_disj : Pairwise fun j₁ j₂ ↦ Disjoint (S_box j₁) (S_box j₂) :=
      fun j₁ j₂ hjne ↦ Finset.disjoint_left.mpr fun mn h1 h2 ↦ by
        have hm1 := Finset.mem_Ico.mp (Finset.mem_product.mp h1).1
        have hm2 := Finset.mem_Ico.mp (Finset.mem_product.mp h2).1
        rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · have hle : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by omega) hlt
          omega
        · exact hjne rfl
        · have hle : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by omega) hgt
          omega
    have hsum_J : ∀ J : ℕ, (J : ℝ) * step ≤ ∫ z, g_int z := fun J ↦ by
      let U_J : Finset (ℕ × ℕ) := (Finset.range J).biUnion S_box
      calc (J : ℝ) * step
          = ∑ _j ∈ Finset.range J, step := by simp
        _ ≤ ∑ j ∈ Finset.range J, ∑ mn ∈ S_box j, ∫ z in B mn, g_int z :=
            Finset.sum_le_sum fun j _ ↦ hbox_low j
        _ = ∑ mn ∈ U_J, ∫ z in B mn, g_int z :=
            (Finset.sum_biUnion (hS_disj.set_pairwise _)).symm
        _ = ∫ z in ⋃ mn ∈ U_J, B mn, g_int z := by
            rw [integral_biUnion_finset _ (fun mn _ ↦ hB_meas mn) (hB_disj.set_pairwise _)
              (fun mn _ ↦ hint_f.integrableOn)]
        _ ≤ ∫ z, g_int z :=
            setIntegral_le_integral hint_f (Filter.Eventually.of_forall fun _ ↦ by
              dsimp only [g_int]; positivity)
    obtain ⟨J, hJ⟩ := exists_nat_gt ((∫ z, g_int z) / step)
    linarith [(div_lt_iff₀ hstep_pos).mp hJ, hsum_J J]
  have hf_nz : ∀ z : ℂ, z ≠ 0 → f z = 0 := fun z hz ↦ by
    have h := hlin z
    rw [ha0, hb0, zero_mul, add_zero, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hz
  have hf0 : f 0 = 0 := by
    have hcont : ContinuousAt (f : ℂ → ℂ) 0 := f.continuous.continuousAt
    have hlim : Tendsto (f : ℂ → ℂ) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.mpr
        (Filter.Eventually.of_forall fun z hz ↦ (hf_nz z hz).symm))
    exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim
  exact RKHS.ext fun z ↦ if hz : z = 0 then by simp [hz, hf0] else by simp [hf_nz z hz]

private lemma isFockUniquenessSet_congr_weight {α₁ α₂ : ℝ} [Fact (0 < α₁)] [Fact (0 < α₂)]
    (h : α₁ = α₂) {Z : Set ℂ} :
    Complex.IsFockUniquenessSet α₁ Z ↔ Complex.IsFockUniquenessSet α₂ Z := by
  subst h; rfl

/-- At the critical lattice area `latticeArea ω₁ ω₂ = π / α`, removing any single lattice point
`z₀ ∈ Λ` leaves `Λ \ {z₀}` a uniqueness set for `BargmannFockSpace α`. -/
theorem perelomov_critical_remove_one {α : ℝ} [hα : Fact (0 < α)] {ω₁ ω₂ z₀ : ℂ}
    (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) (hcrit : latticeArea ω₁ ω₂ = Real.pi / α)
    (hz₀ : z₀ ∈ (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ)) :
    Complex.IsFockUniquenessSet α
      ((Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) \ {z₀}) := by
  have hα_pos : 0 < α := hα.out
  wlog hpos : 0 < (starRingEnd ℂ ω₁ * ω₂).im generalizing ω₁ ω₂
  · have him_swap : (starRingEnd ℂ ω₂ * ω₁).im = -(starRingEnd ℂ ω₁ * ω₂).im := by
      have hconj : starRingEnd ℂ (starRingEnd ℂ ω₁ * ω₂) = starRingEnd ℂ ω₂ * ω₁ := by
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
      rw [← hconj, Complex.conj_im]
    have hω' : (starRingEnd ℂ ω₂ * ω₁).im ≠ 0 := by rw [him_swap, neg_ne_zero]; exact hω
    have hpos' : 0 < (starRingEnd ℂ ω₂ * ω₁).im := by
      rcases lt_or_gt_of_ne hω with hlt | hgt
      · linarith
      · exact absurd hgt hpos
    have harea' : latticeArea ω₂ ω₁ = Real.pi / α := by
      rw [latticeArea_apply, him_swap, abs_neg, ← latticeArea_apply, hcrit]
    rw [Set.pair_comm ω₁ ω₂] at hz₀ ⊢
    exact this hω' harea' hz₀ hpos'
  let M_sub := Submodule.span ℤ ({ω₁, ω₂} : Set ℂ)
  let Λ : Set ℂ := (M_sub : Set ℂ)
  have hshift : (· + (-z₀)) '' (Λ \ {z₀}) = Λ \ {0} := by
    ext w
    simp only [mem_image, Set.mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨u, ⟨huΛ, huz⟩, rfl⟩
      refine ⟨Submodule.add_mem M_sub huΛ (Submodule.neg_mem M_sub hz₀), ?_⟩
      intro h0
      exact huz (eq_of_sub_eq_zero (by rwa [← sub_eq_add_neg] at h0))
    · rintro ⟨hwΛ, hw0⟩
      refine ⟨w + z₀,
        ⟨Submodule.add_mem M_sub hwΛ hz₀, fun h ↦ hw0 (by linear_combination h)⟩, ?_⟩
      ring
  rw [← Complex.isFockUniquenessSet_image_add_right_iff (Λ \ {z₀}) (-z₀), hshift]
  have hω₁ : ω₁ ≠ 0 := fun h0 ↦ by simp [h0] at hω
  have hnorm_pos : 0 < ‖ω₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hω₁)
  let τ : ℂ := ω₂ / ω₁
  have hω₂_eq : ω₂ = ω₁ * τ := (mul_div_cancel₀ ω₂ hω₁).symm
  have him_eq : (starRingEnd ℂ ω₁ * ω₂).im = ‖ω₁‖ ^ 2 * τ.im := by
    rw [hω₂_eq, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_ofReal_mul]
  have hτ_pos : 0 < τ.im := by nlinarith
  have hcrit_tau : α * ‖ω₁‖ ^ 2 = Real.pi / τ.im := by
    rw [latticeArea_apply, abs_of_pos hpos, him_eq] at hcrit
    have h1 : (‖ω₁‖ ^ 2 * τ.im) * α = Real.pi := (eq_div_iff hα_pos.ne').mp hcrit
    exact (eq_div_iff hτ_pos.ne').mpr (by linear_combination h1)
  have : Fact (0 < Real.pi / τ.im) := ⟨div_pos Real.pi_pos hτ_pos⟩
  have : Fact (0 < α * ‖ω₁‖ ^ 2) := ⟨mul_pos hα_pos hnorm_pos⟩
  have : NeZero ω₁ := ⟨hω₁⟩
  let L_τ : Set ℂ := Submodule.span ℤ ({(1 : ℂ), τ} : Set ℂ)
  have hmul_id : ∀ m n : ℤ, ω₁ * ((m : ℂ) * 1 + (n : ℂ) * τ) = (m : ℂ) * ω₁ + (n : ℂ) * ω₂ :=
    fun m n ↦ by dsimp only [τ]; field_simp [hω₁]
  have hmul_set : (ω₁ * ·) '' (L_τ \ {0}) = Λ \ {0} := by
    ext z
    simp only [L_τ, Λ, M_sub, mem_image, Set.mem_sdiff, SetLike.mem_coe,
      Complex.mem_span_int_pair_iff, mem_singleton_iff]
    constructor
    · rintro ⟨w, ⟨⟨m, n, rfl⟩, hw0⟩, rfl⟩
      exact ⟨⟨m, n, hmul_id m n⟩, mul_ne_zero hω₁ hw0⟩
    · rintro ⟨⟨m, n, rfl⟩, hz0⟩
      refine ⟨(m : ℂ) * 1 + (n : ℂ) * τ, ⟨⟨m, n, rfl⟩, fun hw0 ↦ hz0 ?_⟩, hmul_id m n⟩
      rw [← hmul_id m n, hw0, mul_zero]
  rw [← hmul_set,
    isFockUniquenessSet_congr_weight (mul_div_cancel_right₀ α hnorm_pos.ne').symm,
    Complex.isFockUniquenessSet_image_mul_left_iff (α := α * ‖ω₁‖ ^ 2) (L_τ \ {0}) ω₁,
    isFockUniquenessSet_congr_weight hcrit_tau]
  exact isFockUniquenessSet_punctured_unit_tau hτ_pos

/-- Modified Weierstrass sigma witness at critical lattice density: when
`latticeArea ω₁ ω₂ = π / α` and `z₁, z₂ ∈ Λ` are distinct lattice points,
`Q(z) = σ_Λ(z) / ((z - z₁)(z - z₂))` defines a nonzero, nonconstant function
`Q ∈ BargmannFockSpace α` vanishing on `Λ \ {z₁, z₂}` and bounded on `Λ`. -/
theorem critical_lattice_witness {α : ℝ} [hα : Fact (0 < α)] {ω₁ ω₂ z₁ z₂ : ℂ}
    (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) (hcrit : latticeArea ω₁ ω₂ = Real.pi / α)
    (hz₁ : z₁ ∈ (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ))
    (hz₂ : z₂ ∈ (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ)) (hne : z₁ ≠ z₂) :
    ∃ Q : Complex.BargmannFockSpace α,
      Q ≠ 0 ∧ (∃ w₁ w₂ : ℂ, Q w₁ ≠ Q w₂) ∧
      (∀ z ∈ (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) \ {z₁, z₂}, Q z = 0) ∧
      (∃ M : ℝ, ∀ z ∈ (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ), ‖Q z‖ ≤ M) := by
  have hα_pos : 0 < α := hα.out
  wlog hpos : 0 < (starRingEnd ℂ ω₁ * ω₂).im generalizing ω₁ ω₂
  · have him_swap : (starRingEnd ℂ ω₂ * ω₁).im = -(starRingEnd ℂ ω₁ * ω₂).im := by
      have hconj : starRingEnd ℂ (starRingEnd ℂ ω₁ * ω₂) = starRingEnd ℂ ω₂ * ω₁ := by
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
      rw [← hconj, Complex.conj_im]
    have hω' : (starRingEnd ℂ ω₂ * ω₁).im ≠ 0 := by rw [him_swap, neg_ne_zero]; exact hω
    have hpos' : 0 < (starRingEnd ℂ ω₂ * ω₁).im := by
      rcases lt_or_gt_of_ne hω with hlt | hgt
      · linarith
      · exact absurd hgt hpos
    have harea' : latticeArea ω₂ ω₁ = Real.pi / α := by
      rw [latticeArea_apply, him_swap, abs_neg, ← latticeArea_apply, hcrit]
    rw [Set.pair_comm ω₁ ω₂] at hz₁ hz₂ ⊢
    exact this hω' harea' hz₁ hz₂ hpos'
  let Λ : Set ℂ := (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ)
  have hω₁ : ω₁ ≠ 0 := fun h0 ↦ by simp [h0] at hω
  have hnorm_pos : 0 < ‖ω₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hω₁)
  let τ : ℂ := ω₂ / ω₁
  have hω₂_eq : ω₂ = ω₁ * τ := (mul_div_cancel₀ ω₂ hω₁).symm
  have him_eq : (starRingEnd ℂ ω₁ * ω₂).im = ‖ω₁‖ ^ 2 * τ.im := by
    rw [hω₂_eq, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, Complex.im_ofReal_mul]
  have hτ_pos : 0 < τ.im := by nlinarith
  have hα_eq : Real.pi / (τ.im * ‖ω₁‖ ^ 2) = α := by
    rw [latticeArea_apply, abs_of_pos hpos, him_eq] at hcrit
    have h1 : (‖ω₁‖ ^ 2 * τ.im) * α = Real.pi := (eq_div_iff hα_pos.ne').mp hcrit
    exact (div_eq_iff (mul_pos hτ_pos hnorm_pos).ne').mpr (by linear_combination h1.symm)
  let σ_Λ : ℂ → ℂ := fun z ↦ Complex.modularLatticeSigma τ (z / ω₁)
  have hσ_diff : Differentiable ℂ σ_Λ :=
    (Complex.differentiable_modularLatticeSigma hτ_pos).comp (differentiable_id.div_const ω₁)
  have hσ_zero : ∀ z : ℂ, σ_Λ z = 0 ↔ z ∈ Λ := fun z ↦ by
    dsimp only [σ_Λ, Λ]
    rw [Complex.modularLatticeSigma_eq_zero_iff hτ_pos, SetLike.mem_coe,
      Complex.mem_span_int_pair_iff]
    constructor
    · rintro ⟨m, n, hmn⟩
      refine ⟨m, n, ?_⟩
      have hmul := congrArg (ω₁ * ·) hmn
      dsimp only [τ] at hmul
      field_simp [hω₁] at hmul
      linear_combination hmul
    · rintro ⟨m, n, rfl⟩
      exact ⟨m, n, by dsimp only [τ]; field_simp [hω₁]⟩
  obtain ⟨C, hC_nn, hC_bnd⟩ := modularLatticeSigma_bounded_weighted hτ_pos
  have hσ_est : ∀ z : ℂ, ‖σ_Λ z‖ ≤ C * Real.exp ((α / 2) * ‖z‖ ^ 2) := fun z ↦ by
    have hb := hC_bnd (z / ω₁)
    have hexp_eq : -(Real.pi / (2 * τ.im)) * ‖z / ω₁‖ ^ 2 = -(α / 2) * ‖z‖ ^ 2 := by
      rw [norm_div, div_pow, ← hα_eq]
      field_simp [hτ_pos.ne', hnorm_pos.ne']
    rw [hexp_eq] at hb
    calc ‖σ_Λ z‖
        = (‖σ_Λ z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) * Real.exp ((α / 2) * ‖z‖ ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ C * Real.exp ((α / 2) * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
  let g₁ : ℂ → ℂ := dslope σ_Λ z₁
  have hg₁_diff : Differentiable ℂ g₁ :=
    differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr hσ_diff.differentiableOn)
  have hg₁_eq : ∀ z : ℂ, z ≠ z₁ → g₁ z = σ_Λ z / (z - z₁) := fun z hz ↦ by
    dsimp only [g₁]
    rw [dslope_of_ne _ hz, slope_def_field, (hσ_zero z₁).mpr hz₁, sub_zero]
  have hg₁_z₂ : g₁ z₂ = 0 := by
    rw [hg₁_eq z₂ hne.symm, (hσ_zero z₂).mpr hz₂, zero_div]
  let qFun : ℂ → ℂ := dslope g₁ z₂
  have hq_diff : Differentiable ℂ qFun :=
    differentiableOn_univ.mp ((differentiableOn_dslope univ_mem).mpr hg₁_diff.differentiableOn)
  have hq_eq : ∀ z : ℂ, z ≠ z₁ → z ≠ z₂ → qFun z = σ_Λ z / ((z - z₁) * (z - z₂)) :=
    fun z hz1 hz2 ↦ by
      dsimp only [qFun]
      rw [dslope_of_ne _ hz2, slope_def_field, hg₁_z₂, sub_zero, hg₁_eq z hz1, div_div]
  have hint_jap : Integrable (fun z : ℂ ↦ ((1 : ℝ) + ‖z‖ ^ 2) ^ (-(4 : ℝ) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume)
      (by rw [Complex.finrank_real_complex]; norm_num)
  let R : ℝ := 2 * max ‖z₁‖ ‖z₂‖ + 1
  have hmax_nn : 0 ≤ max ‖z₁‖ ‖z₂‖ := le_max_of_le_left (norm_nonneg z₁)
  have hR_ge_one : 1 ≤ R := by dsimp only [R]; linarith
  let f_ball : ℂ → ℝ := fun z ↦
    (α / Real.pi) * Real.exp (-α * ‖z‖ ^ 2) * ‖qFun z‖ ^ 2 * ((1 + ‖z‖ ^ 2) ^ 2)
  have hf_ball_cont : Continuous f_ball := by
    have := hq_diff.continuous
    dsimp only [f_ball]
    fun_prop
  obtain ⟨w_max, _, hmax_ball⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr (by linarith)) hf_ball_cont.continuousOn
  let M_dom : ℝ := max (f_ball w_max) (64 * (α / Real.pi) * C ^ 2)
  have hmemLp : MemLp qFun 2 (Complex.gaussianPlanarMeasure α) := by
    rw [memLp_two_iff_integrable_sq_norm hq_diff.continuous.aestronglyMeasurable,
      Complex.integrable_gaussianPlanarMeasure_iff hα_pos.le]
    refine (hint_jap.const_mul M_dom).mono' (by have := hq_diff.continuous; fun_prop)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by rw [smul_eq_mul]; positivity), smul_eq_mul]
    have hrpow_eq : ((1 : ℝ) + ‖z‖ ^ 2) ^ (-(4 : ℝ) / 2) = (((1 : ℝ) + ‖z‖ ^ 2) ^ 2)⁻¹ := by
      rw [show -(4 : ℝ) / 2 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
    by_cases hz_ball : z ∈ closedBall (0 : ℂ) R
    · have hle1 : f_ball z ≤ M_dom := (hmax_ball hz_ball).trans (le_max_left _ _)
      have hpos_sq : 0 < ((1 : ℝ) + ‖z‖ ^ 2) ^ 2 := by positivity
      rw [hrpow_eq, ← div_eq_mul_inv, le_div_iff₀ hpos_sq]
      exact hle1
    · have hR_lt : R < ‖z‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hz_ball
      have hz_gt_one : 1 < ‖z‖ := lt_of_le_of_lt hR_ge_one hR_lt
      have hz1_le : ‖z₁‖ ≤ R / 2 := by dsimp only [R]; linarith [le_max_left ‖z₁‖ ‖z₂‖]
      have hz2_le : ‖z₂‖ ≤ R / 2 := by dsimp only [R]; linarith [le_max_right ‖z₁‖ ‖z₂‖]
      have hsub1 : ‖z‖ / 2 ≤ ‖z - z₁‖ := by linarith [norm_sub_norm_le z z₁]
      have hsub2 : ‖z‖ / 2 ≤ ‖z - z₂‖ := by linarith [norm_sub_norm_le z z₂]
      have hne1 : z ≠ z₁ := sub_ne_zero.mp (norm_pos_iff.mp (by linarith))
      have hne2 : z ≠ z₂ := sub_ne_zero.mp (norm_pos_iff.mp (by linarith))
      have hden_ge : (‖z‖ / 2) ^ 2 ≤ ‖(z - z₁) * (z - z₂)‖ := by
        rw [norm_mul, sq]
        exact mul_le_mul hsub1 hsub2 (by positivity) (norm_nonneg _)
      have hden_sq : ‖z‖ ^ 4 / 16 ≤ ‖(z - z₁) * (z - z₂)‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hden_ge 2
        linarith [show ((‖z‖ / 2) ^ 2) ^ 2 = ‖z‖ ^ 4 / 16 by ring]
      have hjp_inv : ‖z‖ ^ (-4 : ℝ) ≤ 4 * ((1 : ℝ) + ‖z‖ ^ 2) ^ (-(4 : ℝ) / 2) := by
        have h1 : (1 : ℝ) + ‖z‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 := by nlinarith
        have hsq : ((1 : ℝ) + ‖z‖ ^ 2) ^ 2 ≤ 4 * ‖z‖ ^ 4 := by
          have hp := pow_le_pow_left₀ (by positivity) h1 2
          linarith [show (2 * ‖z‖ ^ 2) ^ 2 = 4 * ‖z‖ ^ 4 by ring]
        have hr1 : ‖z‖ ^ (-4 : ℝ) = (‖z‖ ^ 4)⁻¹ := by
          rw [show (-4 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg (norm_nonneg z),
            Real.rpow_natCast]
        rw [hr1, hrpow_eq, inv_eq_one_div, ← div_eq_mul_inv]
        exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
      have hσ_sq : Real.exp (-α * ‖z‖ ^ 2) * ‖σ_Λ z‖ ^ 2 ≤ C ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hσ_est z) 2
        rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
          show 2 * (α / 2 * ‖z‖ ^ 2) = α * ‖z‖ ^ 2 by ring] at h1
        calc Real.exp (-α * ‖z‖ ^ 2) * ‖σ_Λ z‖ ^ 2
            ≤ Real.exp (-α * ‖z‖ ^ 2) * (C ^ 2 * Real.exp (α * ‖z‖ ^ 2)) := by gcongr
          _ = C ^ 2 * (Real.exp (-α * ‖z‖ ^ 2) * Real.exp (α * ‖z‖ ^ 2)) := by ring
          _ = C ^ 2 := by rw [← Real.exp_add]; simp
      have hq_sq : ‖qFun z‖ ^ 2 ≤ 16 * ‖σ_Λ z‖ ^ 2 * ‖z‖ ^ (-4 : ℝ) := by
        rw [hq_eq z hne1 hne2, norm_div, div_pow,
          show (-4 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg (norm_nonneg z), Real.rpow_natCast,
          ← div_eq_mul_inv]
        have hd_pos : 0 < ‖(z - z₁) * (z - z₂)‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero (sub_ne_zero.mpr hne1)
            (sub_ne_zero.mpr hne2)))
        rw [div_le_div_iff₀ hd_pos (by positivity)]
        nlinarith [sq_nonneg ‖σ_Λ z‖]
      calc (α / Real.pi) * Real.exp (-α * ‖z‖ ^ 2) * ‖qFun z‖ ^ 2
          ≤ (α / Real.pi) * Real.exp (-α * ‖z‖ ^ 2) *
              (16 * ‖σ_Λ z‖ ^ 2 * ‖z‖ ^ (-4 : ℝ)) := by gcongr
        _ = 16 * (α / Real.pi) * (Real.exp (-α * ‖z‖ ^ 2) * ‖σ_Λ z‖ ^ 2) *
              ‖z‖ ^ (-4 : ℝ) := by ring
        _ ≤ 16 * (α / Real.pi) * C ^ 2 * (4 * ((1 : ℝ) + ‖z‖ ^ 2) ^ (-(4 : ℝ) / 2)) := by
            refine mul_le_mul ?_ hjp_inv (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hσ_sq (by positivity)
        _ = (64 * (α / Real.pi) * C ^ 2) * ((1 : ℝ) + ‖z‖ ^ 2) ^ (-(4 : ℝ) / 2) := by ring
        _ ≤ M_dom * ((1 : ℝ) + ‖z‖ ^ 2) ^ (-(4 : ℝ) / 2) := by
            gcongr; exact le_max_right _ _
  let Q : Complex.BargmannFockSpace α := Complex.BargmannFockSpace.ofEntire hq_diff hmemLp
  have hQ_apply : ∀ z : ℂ, Q z = qFun z := fun z ↦ by simp [Q]
  have hQ_vanish : ∀ z ∈ Λ \ ({z₁, z₂} : Set ℂ), Q z = 0 := by
    rintro z ⟨hzΛ, hnot⟩
    rw [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    rw [hQ_apply, hq_eq z hnot.1 hnot.2, (hσ_zero z).mpr hzΛ, zero_div]
  have hQ_bdd : ∃ M : ℝ, ∀ z ∈ Λ, ‖Q z‖ ≤ M := by
    refine ⟨max 0 (max ‖Q z₁‖ ‖Q z₂‖), fun z hzΛ ↦ ?_⟩
    by_cases hz12 : z ∈ ({z₁, z₂} : Set ℂ)
    · rcases hz12 with rfl | rfl
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    · rw [hQ_vanish z ⟨hzΛ, hz12⟩, norm_zero]
      exact le_max_left _ _
  let w₁ : ℂ := ((1 / 2 : ℝ) : ℂ) * ω₁
  have hw₁_nΛ : w₁ ∉ Λ := by
    intro hmem
    have hzero := (hσ_zero w₁).mpr hmem
    dsimp only [σ_Λ, w₁] at hzero
    rw [mul_div_cancel_right₀ _ hω₁, Complex.modularLatticeSigma_eq_zero_iff hτ_pos] at hzero
    obtain ⟨m, n, hmn⟩ := hzero
    have him := congrArg Complex.im hmn
    simp only [ofReal_im, add_im, intCast_im, zero_add, mul_im, intCast_re, zero_mul,
      add_zero] at him
    have hn0 : n = 0 := Int.cast_eq_zero.mp (mul_eq_zero.mp him.symm |>.resolve_right hτ_pos.ne')
    subst hn0
    simp only [Int.cast_zero, zero_mul, add_zero] at hmn
    have hre' : (1 / 2 : ℝ) = (m : ℝ) := by simpa using congrArg Complex.re hmn
    have : (2 * m : ℤ) = 1 := mod_cast (by linarith : 2 * (m : ℝ) = 1)
    omega
  have hQw₁_ne : Q w₁ ≠ 0 := by
    have hne1 : w₁ ≠ z₁ := fun h ↦ hw₁_nΛ (h ▸ hz₁)
    have hne2 : w₁ ≠ z₂ := fun h ↦ hw₁_nΛ (h ▸ hz₂)
    rw [hQ_apply, hq_eq w₁ hne1 hne2]
    exact div_ne_zero (mt (hσ_zero w₁).mp hw₁_nΛ)
      (mul_ne_zero (sub_ne_zero.mpr hne1) (sub_ne_zero.mpr hne2))
  have hinf : (Λ \ ({z₁, z₂} : Set ℂ)).Nonempty :=
    ((Complex.infinite_span_int_pair hω).sdiff (Set.toFinite {z₁, z₂})).nonempty
  obtain ⟨w₂, hw₂⟩ := hinf
  have hQw₂_eq : Q w₂ = 0 := hQ_vanish w₂ hw₂
  refine ⟨Q, fun h0 ↦ hQw₁_ne (by simp [h0]), ⟨w₁, w₂, fun heq ↦ hQw₁_ne (heq.trans hQw₂_eq)⟩,
    hQ_vanish, hQ_bdd⟩

/-- Any subset `S ⊆ Λ \ {z₁, z₂}` of a critical lattice with two distinct points removed fails to
be a uniqueness set for `BargmannFockSpace α`. -/
theorem not_isFockUniquenessSet_of_subset_critical_remove_two {α : ℝ} [Fact (0 < α)]
    {ω₁ ω₂ z₁ z₂ : ℂ} {S : Set ℂ} (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0)
    (hcrit : latticeArea ω₁ ω₂ = Real.pi / α)
    (hz₁ : z₁ ∈ (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ))
    (hz₂ : z₂ ∈ (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ)) (hne : z₁ ≠ z₂)
    (hS : S ⊆ (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) \ {z₁, z₂}) :
    ¬ Complex.IsFockUniquenessSet α S := by
  obtain ⟨Q, hQ_ne, -, hQ_vanish, -⟩ := critical_lattice_witness hω hcrit hz₁ hz₂ hne
  intro hU
  exact hQ_ne (Complex.isFockUniquenessSet_iff.mp hU Q fun z hz ↦ hQ_vanish z (hS hz))

/-- Removing two distinct lattice points `z₁ ≠ z₂` from a critical lattice
`latticeArea ω₁ ω₂ = π / α` destroys the uniqueness property for `BargmannFockSpace α`. -/
theorem perelomov_critical_remove_two {α : ℝ} [Fact (0 < α)] {ω₁ ω₂ z₁ z₂ : ℂ}
    (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) (hcrit : latticeArea ω₁ ω₂ = Real.pi / α)
    (hz₁ : z₁ ∈ (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ))
    (hz₂ : z₂ ∈ (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ)) (hne : z₁ ≠ z₂) :
    ¬ Complex.IsFockUniquenessSet α
      ((Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) \ {z₁, z₂}) :=
  not_isFockUniquenessSet_of_subset_critical_remove_two hω hcrit hz₁ hz₂ hne Subset.rfl

/-- Removing any subset `T` containing more than one point of a critical lattice
`latticeArea ω₁ ω₂ = π / α` destroys the uniqueness property for `BargmannFockSpace α`. -/
theorem perelomov_critical_remove_nontrivial {α : ℝ} [Fact (0 < α)] {ω₁ ω₂ : ℂ} {T : Set ℂ}
    (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) (hcrit : latticeArea ω₁ ω₂ = Real.pi / α)
    (hT : ((Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) ∩ T).Nontrivial) :
    ¬ Complex.IsFockUniquenessSet α
      ((Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) \ T) := by
  obtain ⟨z₁, ⟨hz₁Λ, hz₁T⟩, z₂, ⟨hz₂Λ, hz₂T⟩, hne⟩ := hT
  refine not_isFockUniquenessSet_of_subset_critical_remove_two hω hcrit hz₁Λ hz₂Λ hne ?_
  intro z ⟨hzΛ, hzT⟩
  exact ⟨hzΛ, fun hz12 ↦ hzT (by rcases hz12 with rfl | rfl <;> assumption)⟩

/-- A planar lattice at critical area `latticeArea ω₁ ω₂ = π / α` is not a Liouville set for
`BargmannFockSpace α`. -/
theorem critical_lattice_not_liouville {α : ℝ} [Fact (0 < α)] {ω₁ ω₂ : ℂ}
    (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0) (hcrit : latticeArea ω₁ ω₂ = Real.pi / α) :
    ¬ IsFockLiouvilleSet α (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) := by
  have hω₁_ne : ω₁ ≠ 0 := fun h0 ↦ by simp [h0] at hω
  have hz₁ : (0 : ℂ) ∈ (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) := Submodule.zero_mem _
  have hz₂ : ω₁ ∈ (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ) :=
    Submodule.subset_span (by simp)
  obtain ⟨Q, -, ⟨w₁, w₂, hne_w⟩, -, hQ_bdd⟩ :=
    critical_lattice_witness hω hcrit hz₁ hz₂ hω₁_ne.symm
  intro hL
  obtain ⟨c, hc⟩ := isFockLiouvilleSet_iff.mp hL Q hQ_bdd
  exact hne_w ((hc w₁).trans (hc w₂).symm)

/-- Necessity half of the lattice Liouville characterization: if `span ℤ {ω₁, ω₂}` is a Liouville
set for `BargmannFockSpace α`, then `latticeArea ω₁ ω₂ < π / α`. -/
theorem latticeArea_lt_of_isFockLiouvilleSet {α : ℝ} [Fact (0 < α)] {ω₁ ω₂ : ℂ}
    (hω : (starRingEnd ℂ ω₁ * ω₂).im ≠ 0)
    (hL : IsFockLiouvilleSet α (Submodule.span ℤ ({ω₁, ω₂} : Set ℂ) : Set ℂ)) :
    latticeArea ω₁ ω₂ < Real.pi / α := by
  have hle : latticeArea ω₁ ω₂ ≤ Real.pi / α :=
    (perelomov_uniqueness hω).mp hL.isFockUniquenessSet
  exact lt_of_le_of_ne hle fun heq ↦ critical_lattice_not_liouville hω heq hL

/-- Matrix-lattice form of `latticeArea_lt_of_isFockLiouvilleSet`: if `A.det ≠ 0` and
`Complex.realMatrixLattice A` is a Liouville set for `BargmannFockSpace α`, then
`α * |A.det| < π`. -/
theorem mul_abs_det_lt_of_isFockLiouvilleSet_realMatrixLattice {α : ℝ} [hα : Fact (0 < α)]
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    (hL : IsFockLiouvilleSet α (Complex.realMatrixLattice A)) :
    α * |A.det| < Real.pi := by
  rw [Complex.realMatrixLattice_eq_span_int_pair] at hL
  have him : (starRingEnd ℂ ((A 0 0 : ℂ) + (A 1 0 : ℂ) * Complex.I) *
      ((A 0 1 : ℂ) + (A 1 1 : ℂ) * Complex.I)).im = A.det := by
    rw [Matrix.det_fin_two, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
      mul_zero, sub_zero, add_zero, mul_one, zero_add]
    ring
  have hlt := latticeArea_lt_of_isFockLiouvilleSet (by rwa [him]) hL
  rw [latticeArea_apply, him, lt_div_iff₀ hα.out] at hlt
  linarith


end Papers.arxiv_2308_00385
