module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Natali, Gabriel E. Bittencourt
   Moraes, "Transverse instability of periodic standing waves for the generalized nonlinear
   Schrodinger equation", arXiv:2310.03467, https://arxiv.org/abs/2310.03467. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03467.Defs
public import Papers.arxiv_2310_03467.SobolevEmbedding
public import Papers.arxiv_2310_03467.Regularity
public import Papers.arxiv_2310_03467.HillSpectrum
public import Papers.arxiv_2310_03467.PeriodMonotonicity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Variational Existence of Even and Odd Periodic Standing Waves (arXiv:2310.03467)

This module proves existence of even and odd periodic standing-wave minimizers by the direct
method of the calculus of variations, derives the exact Euler--Lagrange equation with Lagrange
multiplier $c_2 = 2\Gamma / \tau$ together with the sharp normalization repair and counterexamples
for non-normalized constraints, establishes phase-rotation symmetry and phase reduction to real
periodic waves, and proves second-variation nonnegativity for the Hill quadratic forms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_03467

/-! ### 1. Complex Evaluation, Energy Equivalence, Homogeneity, and Non-Emptiness -/
/-- Complex-valued pointwise evaluation of a product periodic Sobolev function on `ℝ`. -/
def evalC {L : ℝ} (u : ProdH1Per L) (x : ℝ) : ℂ :=
  (eval1D u.ofLp.1 x : ℂ) + Complex.I * (eval1D u.ofLp.2 x : ℂ)
/-- Definitional unfolding of `evalC`. -/
theorem evalC_def {L : ℝ} (u : ProdH1Per L) (x : ℝ) :
    evalC u x = (eval1D u.ofLp.1 x : ℂ) + Complex.I * (eval1D u.ofLp.2 x : ℂ) := by rfl
private theorem sq_rpow_half_eq_abs_rpow (y α : ℝ) : (y ^ 2) ^ (α / 2) = |y| ^ α := by
  rw [← sq_abs y, ← Real.rpow_natCast |y| 2, ← Real.rpow_mul (abs_nonneg _)]
  congr 1; norm_num; ring
private theorem norm_sq_ofReal_add_I_mul (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
private theorem norm_rpow_ofReal_add_I_mul {α : ℝ} (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ α = (a ^ 2 + b ^ 2) ^ (α / 2) := by
  rw [← norm_sq_ofReal_add_I_mul a b, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 1; norm_num; ring
private def sectorSet (L α τ : ℝ) (S : Submodule ℝ (L2Per L)) : Set (ProdH1Per L) :=
  { u | u.ofLp.1.val ∈ S ∧ u.ofLp.2.val ∈ S ∧ lpPowerIntegral L α u = τ }
private theorem sectorSet_even (L α τ : ℝ) [Fact (0 < L)] :
    sectorSet L α τ (evenL2Submodule L) = evenConstraintSet L α τ := by
  ext u; simp [sectorSet, mem_evenConstraintSet_iff, mem_evenL2Submodule_iff]
private theorem sectorSet_odd (L α υ : ℝ) [Fact (0 < L)] :
    sectorSet L α υ (oddL2Submodule L) = oddConstraintSet L α υ := by
  ext u; simp [sectorSet, mem_oddConstraintSet_iff, mem_oddL2Submodule_iff]
private theorem smul_mem_sector {L : ℝ} [Fact (0 < L)] (S : Submodule ℝ (L2Per L)) (r : ℝ)
    {u : ProdH1Per L} (h1 : u.ofLp.1.val ∈ S) (h2 : u.ofLp.2.val ∈ S) :
    (r • u).ofLp.1.val ∈ S ∧ (r • u).ofLp.2.val ∈ S :=
  ⟨by change (r • u.ofLp.1).val ∈ S; rw [PeriodicSobolev.val_smul]; exact S.smul_mem r h1,
   by change (r • u.ofLp.2).val ∈ S; rw [PeriodicSobolev.val_smul]; exact S.smul_mem r h2⟩
private theorem add_smul_mem_sector {L : ℝ} [Fact (0 < L)] (S : Submodule ℝ (L2Per L)) (c t : ℝ)
    {u v : ProdH1Per L} (hu : u.ofLp.1.val ∈ S ∧ u.ofLp.2.val ∈ S)
    (hv : v.ofLp.1.val ∈ S ∧ v.ofLp.2.val ∈ S) :
    (c • (u + t • v)).ofLp.1.val ∈ S ∧ (c • (u + t • v)).ofLp.2.val ∈ S :=
  smul_mem_sector S c
    (by change (u.ofLp.1 + t • v.ofLp.1).val ∈ S
        rw [PeriodicSobolev.val_add, PeriodicSobolev.val_smul]
        exact S.add_mem hu.1 (S.smul_mem t hv.1))
    (by change (u.ofLp.2 + t • v.ofLp.2).val ∈ S
        rw [PeriodicSobolev.val_add, PeriodicSobolev.val_smul]
        exact S.add_mem hu.2 (S.smul_mem t hv.2))
/-- Nonnegativity of `energyB` for `0 ≤ ω`. -/
theorem energyB_nonneg {L ω : ℝ} [Fact (0 < L)] (hω : 0 ≤ ω) (u : ProdH1Per L) :
    0 ≤ energyB L ω u := by
  rw [energyB_def]
  have h1 := periodicGradEnergy_nonneg u.ofLp.1; have h2 := periodicGradEnergy_nonneg u.ofLp.2
  have h3 : 0 ≤ ‖u.ofLp.1.val‖ ^ 2 + ‖u.ofLp.2.val‖ ^ 2 := by positivity
  nlinarith
private theorem bddBelow_energyB_image {L ω : ℝ} [Fact (0 < L)] (hω : 0 ≤ ω)
    (A : Set (ProdH1Per L)) : BddBelow (energyB L ω '' A) :=
  ⟨0, fun _ ⟨u, _, hu⟩ ↦ hu ▸ energyB_nonneg hω u⟩
/-- Norm equivalence of the variational functional `energyB` on `ProdH1Per L`. -/
theorem energyB_equiv_norm_sq {L ω : ℝ} [Fact (0 < L)] (hω : 0 < ω) (u : ProdH1Per L) :
    0 < min 1 ω ∧ min 1 ω * ‖u‖ ^ 2 / 2 ≤ energyB L ω u ∧
      energyB L ω u ≤ max 1 ω * ‖u‖ ^ 2 / 2 := by
  have hprod : ‖u‖ ^ 2 = ‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 u
  have h1 := norm_sq_one_eq_L2_add_periodicGradEnergy u.ofLp.1
  have h2 := norm_sq_one_eq_L2_add_periodicGradEnergy u.ofLp.2
  simp only [PeriodicSobolev.toL2_apply] at h1 h2; rw [energyB_def]
  have hg := add_nonneg (periodicGradEnergy_nonneg u.ofLp.1) (periodicGradEnergy_nonneg u.ofLp.2)
  have hl : 0 ≤ ‖u.ofLp.1.val‖ ^ 2 + ‖u.ofLp.2.val‖ ^ 2 := by positivity
  refine ⟨lt_min zero_lt_one hω, ?_, ?_⟩ <;>
    nlinarith [min_le_left 1 ω, min_le_right 1 ω, le_max_left 1 ω, le_max_right 1 ω]
private theorem periodicGradEnergy_smul {L : ℝ} [hL : Fact (0 < L)] (c : ℝ) (w : H1Per L) :
    periodicGradEnergy 1 L (c • w) = c ^ 2 * periodicGradEnergy 1 L w := by
  rw [periodicGradEnergy_def, periodicGradEnergy_def, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by
    rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out,
      torusSinCoeff_smul_periodic hL.out]; ring
/-- Quadratic homogeneity of `energyB` under scalar multiplication. -/
theorem energyB_smul {L ω : ℝ} [Fact (0 < L)] (c : ℝ) (u : ProdH1Per L) :
    energyB L ω (c • u) = c ^ 2 * energyB L ω u := by
  rw [energyB_def, energyB_def]
  simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, periodicGradEnergy_smul,
    PeriodicSobolev.val_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
/-- Positive homogeneity of `lpPowerIntegral` of degree `α + 2`. -/
theorem lpPowerIntegral_smul {L α c : ℝ} [Fact (0 < L)] (hc : 0 ≤ c) (u : ProdH1Per L) :
    lpPowerIntegral L α (c • u) = c ^ (α + 2) * lpPowerIntegral L α u := by
  rw [lpPowerIntegral_def, lpPowerIntegral_def, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, eval1D_smul]
    rw [show (c * eval1D u.ofLp.1 x) ^ 2 + (c * eval1D u.ofLp.2 x) ^ 2 =
        c ^ 2 * (eval1D u.ofLp.1 x ^ 2 + eval1D u.ofLp.2 x ^ 2) by ring,
      Real.mul_rpow (sq_nonneg c) (by positivity), sq_rpow_half_eq_abs_rpow, abs_of_nonneg hc]
private theorem energyB_pos_lower_bound_of_lpPowerIntegral {L α ω τ : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) (hτ : 0 < τ) :
    ∃ δ > 0, ∀ u : ProdH1Per L, lpPowerIntegral L α u = τ → δ ≤ energyB L ω u := by
  obtain ⟨C, hC_pos, hC_bd⟩ := exists_sup_bound_eval1D L
  have hLpos : 0 < L := hL.out; have hm_pos : 0 < min 1 ω := lt_min zero_lt_one hω
  let r : ℝ := (τ / L) ^ (1 / (α + 2)) / C
  have hr_pos : 0 < r := div_pos (Real.rpow_pos_of_pos (div_pos hτ hLpos) _) hC_pos
  refine ⟨min 1 ω * r ^ 2 / 2, by positivity, fun u hu ↦ ?_⟩
  have hint := intervalIntegral.integral_mono_on (μ := volume) hLpos.le
    (f := fun x ↦ (eval1D u.ofLp.1 x ^ 2 + eval1D u.ofLp.2 x ^ 2) ^ ((α + 2) / 2))
    (g := fun _ ↦ (C * ‖u‖) ^ (α + 2))
    (((((continuous_eval1D _).pow 2).add ((continuous_eval1D _).pow 2)).rpow_const
      fun _ ↦ Or.inr (by linarith)).intervalIntegrable 0 L)
    (continuous_const.intervalIntegrable 0 L) fun x _ ↦ by
      rw [show (C * ‖u‖) ^ (α + 2) = (C ^ 2 * ‖u‖ ^ 2) ^ ((α + 2) / 2) by
        rw [← mul_pow, sq_rpow_half_eq_abs_rpow, abs_of_nonneg (by positivity)]]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      have h1 := sq_abs (eval1D u.ofLp.1 x) ▸ pow_le_pow_left₀ (abs_nonneg _) (hC_bd u.ofLp.1 x) 2
      have h2 := sq_abs (eval1D u.ofLp.2 x) ▸ pow_le_pow_left₀ (abs_nonneg _) (hC_bd u.ofLp.2 x) 2
      have hprod : ‖u‖ ^ 2 = ‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 u
      nlinarith
  rw [← lpPowerIntegral_def, hu, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
  have hrpow := Real.rpow_le_rpow (div_nonneg hτ.le hLpos.le)
    ((div_le_iff₀ hLpos).2 (by linarith)) (show (0 : ℝ) ≤ 1 / (α + 2) by positivity)
  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith : α + 2 ≠ 0),
    Real.rpow_one] at hrpow
  nlinarith [(energyB_equiv_norm_sq hω u).2.1,
    pow_le_pow_left₀ hr_pos.le ((div_le_iff₀ hC_pos).2 (by linarith) : r ≤ ‖u‖) 2]
/-- Non-emptiness of the even constraint manifold for positive parameters. -/
theorem evenConstraintSet_nonempty {L α τ : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hτ : 0 < τ) : (evenConstraintSet L α τ).Nonempty := by
  have hLpos : 0 < L := hL.out; let c : ℝ := (τ / L) ^ (1 / (α + 2))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hτ hLpos) _
  have hc_per : Function.Periodic (fun _ : ℝ ↦ c) L := fun _ ↦ rfl
  refine ⟨WithLp.toLp 2 (ofContDiffPeriodicH1 (fun _ ↦ c) contDiff_const hc_per, 0),
    (mem_evenConstraintSet_iff L α τ _).2
      ⟨isEvenL2_of_even_contDiff contDiff_const hc_per fun _ ↦ rfl,
        by rw [isEvenL2_def]; intro k; rw [PeriodicSobolev.val_zero]
           exact torusSinCoeff_zero_periodic hLpos k, ?_⟩⟩
  rw [lpPowerIntegral_def, intervalIntegral.integral_congr (g := fun _ ↦ τ / L) fun x _ ↦ by
      rw [eval1D_ofContDiffPeriodicH1 _ contDiff_const hc_per, eval1D_zero, zero_pow two_ne_zero,
        add_zero, sq_rpow_half_eq_abs_rpow, abs_of_pos hc_pos,
        ← Real.rpow_mul (div_nonneg hτ.le hLpos.le),
        one_div_mul_cancel (by linarith : α + 2 ≠ 0), Real.rpow_one],
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_div_cancel₀ _ hLpos.ne']
/-- Non-emptiness of the odd constraint manifold for positive parameters. -/
theorem oddConstraintSet_nonempty {L α υ : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hυ : 0 < υ) : (oddConstraintSet L α υ).Nonempty := by
  have hLpos : 0 < L := hL.out; let s : ℝ → ℝ := fun x ↦ Real.sin (2 * Real.pi * x / L)
  have hs_c1 : ContDiff ℝ 1 s :=
    Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const L)
  have hs_per : Function.Periodic s L := fun x ↦ by
    dsimp [s]; rw [show 2 * Real.pi * (x + L) / L = 2 * Real.pi * x / L + 2 * Real.pi by
      field_simp [hLpos.ne'], Real.sin_add_two_pi]
  have hs_odd : ∀ x, s (-x) = -s x := fun x ↦ by
    dsimp [s]; rw [show 2 * Real.pi * (-x) / L = -(2 * Real.pi * x / L) by ring, Real.sin_neg]
  let v : ProdH1Per L := WithLp.toLp 2 (ofContDiffPeriodicH1 s hs_c1 hs_per, 0)
  have hv_pos : 0 < lpPowerIntegral L α v := by
    rw [lpPowerIntegral_def]
    refine intervalIntegral.integral_pos hLpos
      ((((continuous_eval1D _).pow 2).add ((continuous_eval1D _).pow 2)).rpow_const
        fun _ ↦ Or.inr (by linarith)).continuousOn
      (fun x _ ↦ Real.rpow_nonneg (by positivity) _) ⟨L / 4, ⟨by linarith, by linarith⟩, ?_⟩
    dsimp only [v]; rw [eval1D_ofContDiffPeriodicH1, eval1D_zero]; dsimp only [s]
    rw [show 2 * Real.pi * (L / 4) / L = Real.pi / 2 by field_simp [hLpos.ne']; ring,
      Real.sin_pi_div_two]; norm_num
  let c : ℝ := (υ / lpPowerIntegral L α v) ^ (1 / (α + 2))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hυ hv_pos) _
  have hv_mem := smul_mem_sector (oddL2Submodule L) c (u := v)
    ((mem_oddL2Submodule_iff _).2 (isOddL2_of_odd_contDiff hs_c1 hs_per hs_odd))
    (by change (0 : H1Per L).val ∈ oddL2Submodule L
        rw [PeriodicSobolev.val_zero]; exact Submodule.zero_mem _)
  refine ⟨c • v, (mem_oddConstraintSet_iff L α υ _).2
    ⟨(mem_oddL2Submodule_iff _).1 hv_mem.1, (mem_oddL2Submodule_iff _).1 hv_mem.2, ?_⟩⟩
  rw [lpPowerIntegral_smul hc_pos.le v, ← Real.rpow_mul (div_nonneg hυ.le hv_pos.le),
    one_div_mul_cancel (by linarith : α + 2 ≠ 0), Real.rpow_one, div_mul_cancel₀ _ hv_pos.ne']
private theorem infEnergy_scaling_and_pos {L α ω τ : ℝ} [Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) (hτ : 0 < τ) (S : Submodule ℝ (L2Per L))
    (hne1 : (sectorSet L α 1 S).Nonempty) :
    sInf (energyB L ω '' sectorSet L α τ S) =
      τ ^ (2 / (α + 2)) * sInf (energyB L ω '' sectorSet L α 1 S) ∧
    0 < sInf (energyB L ω '' sectorSet L α τ S) := by
  let c : ℝ := τ ^ (1 / (α + 2)); have hc_pos : 0 < c := Real.rpow_pos_of_pos hτ _
  have hc_pow : c ^ (α + 2) = τ := by
    dsimp [c]; rw [← Real.rpow_mul hτ.le, one_div_mul_cancel (by linarith : α + 2 ≠ 0),
      Real.rpow_one]
  have hc_sq : c ^ 2 = τ ^ (2 / (α + 2)) := by
    dsimp [c]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hτ.le]; congr 1; norm_num; ring
  have hSτ_eq : energyB L ω '' sectorSet L α τ S =
      (fun y ↦ τ ^ (2 / (α + 2)) * y) '' (energyB L ω '' sectorSet L α 1 S) := by
    ext y; constructor
    · rintro ⟨u, ⟨h1, h2, huτ⟩, rfl⟩; have hm := smul_mem_sector S c⁻¹ h1 h2
      refine ⟨energyB L ω (c⁻¹ • u), ⟨c⁻¹ • u, ⟨hm.1, hm.2, ?_⟩, rfl⟩, ?_⟩
      · rw [lpPowerIntegral_smul (inv_nonneg.2 hc_pos.le), huτ, Real.inv_rpow hc_pos.le,
          hc_pow, inv_mul_cancel₀ hτ.ne']
      · dsimp only; rw [energyB_smul, ← hc_sq, inv_pow, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero 2 hc_pos.ne'), one_mul]
    · rintro ⟨_, ⟨u, ⟨h1, h2, hu1⟩, rfl⟩, rfl⟩; have hm := smul_mem_sector S c h1 h2
      exact ⟨c • u, ⟨hm.1, hm.2, by rw [lpPowerIntegral_smul hc_pos.le, hu1, mul_one, hc_pow]⟩,
        by dsimp only; rw [energyB_smul, hc_sq]⟩
  have hSτ_ne : (energyB L ω '' sectorSet L α τ S).Nonempty := hSτ_eq ▸ (hne1.image _).image _
  have hpow_pos : 0 < τ ^ (2 / (α + 2)) := Real.rpow_pos_of_pos hτ _
  obtain ⟨δ, hδ_pos, hδ⟩ := energyB_pos_lower_bound_of_lpPowerIntegral (L := L) hα hω hτ
  exact ⟨le_antisymm ((div_le_iff₀' hpow_pos).1 (le_csInf (hne1.image _) fun y hy ↦
      (div_le_iff₀' hpow_pos).2 (csInf_le (bddBelow_energyB_image hω.le _)
        (hSτ_eq ▸ ⟨y, hy, rfl⟩))))
      (le_csInf hSτ_ne fun _ hy ↦ by
        rcases hSτ_eq ▸ hy with ⟨y, hy', rfl⟩
        exact mul_le_mul_of_nonneg_left
          (csInf_le (bddBelow_energyB_image hω.le _) hy') hpow_pos.le),
    lt_of_lt_of_le hδ_pos (le_csInf hSτ_ne fun _ ⟨u, hu, heq⟩ ↦ heq ▸ hδ u hu.2.2)⟩
/-- Homogeneity scaling and strict positivity of `infEvenEnergy`. -/
theorem infEvenEnergy_scaling {L α ω τ : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) (hτ : 0 < τ) :
    infEvenEnergy L α ω τ = τ ^ (2 / (α + 2)) * infEvenEnergy L α ω 1 ∧
      0 < infEvenEnergy L α ω τ := by
  rw [infEvenEnergy_def, infEvenEnergy_def, ← sectorSet_even, ← sectorSet_even]
  exact infEnergy_scaling_and_pos (L := L) (ω := ω) hα hω hτ (evenL2Submodule L)
    (sectorSet_even L α 1 ▸ evenConstraintSet_nonempty hα zero_lt_one)
/-- Homogeneity scaling and strict positivity of `infOddEnergy`. -/
theorem infOddEnergy_scaling {L α ω υ : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) (hυ : 0 < υ) :
    infOddEnergy L α ω υ = υ ^ (2 / (α + 2)) * infOddEnergy L α ω 1 ∧
      0 < infOddEnergy L α ω υ := by
  rw [infOddEnergy_def, infOddEnergy_def, ← sectorSet_odd, ← sectorSet_odd]
  exact infEnergy_scaling_and_pos (L := L) (ω := ω) hα hω hυ (oddL2Submodule L)
    (sectorSet_odd L α 1 ▸ oddConstraintSet_nonempty hα zero_lt_one)

/-! ### 2. Direct-Method Compactness and Lower Semicontinuity -/
private theorem hasSum_energyB {L ω : ℝ} [hL : Fact (0 < L)] (u : ProdH1Per L) :
    HasSum (fun k : Fin 1 → ℤ ↦ (1 / 2 : ℝ) * (L * (periodicFreqSq L k + ω) *
      (torusCosCoeff u.ofLp.1.val k ^ 2 + torusSinCoeff u.ofLp.1.val k ^ 2 +
        torusCosCoeff u.ofLp.2.val k ^ 2 + torusSinCoeff u.ofLp.2.val k ^ 2)))
      (energyB L ω u) := by
  rw [energyB_def]
  convert ((((hasSum_periodicGradEnergy u.ofLp.1).add (hasSum_periodicGradEnergy u.ofLp.2)).add
    (((hasSum_norm_sq_periodicBoxMeasure hL.out u.ofLp.1.val).mul_left ω).add
      ((hasSum_norm_sq_periodicBoxMeasure hL.out u.ofLp.2.val).mul_left ω))).mul_left (1 / 2 : ℝ))
    using 1
  · funext k; rw [pow_one]; ring
  · ring
/-- Sequential compactness and lower semicontinuity of `energyB` for bounded sequences in
`ProdH1Per L`. -/
theorem exists_subseq_prodH1_tendsto_L2_energyB_le {L ω Γ M : ℝ} [hL : Fact (0 < L)]
    (hω : 0 < ω) {u : ℕ → ProdH1Per L} (hM : ∀ n, ‖u n‖ ≤ M)
    (hΓ : Tendsto (fun n ↦ energyB L ω (u n)) atTop (𝓝 Γ)) :
    ∃ (uStar : ProdH1Per L) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun j ↦ prodH1ToL2 L (u (σ j))) atTop (𝓝 (prodH1ToL2 L uStar)) ∧
      energyB L ω uStar ≤ Γ := by
  have hcomp_le (w : ProdH1Per L) : ‖w.ofLp.1‖ ≤ ‖w‖ ∧ ‖w.ofLp.2‖ ≤ ‖w‖ := by
    have hsq : ‖w‖ ^ 2 = ‖w.ofLp.1‖ ^ 2 + ‖w.ofLp.2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 w
    exact ⟨by nlinarith [norm_nonneg w, norm_nonneg w.ofLp.1, sq_nonneg ‖w.ofLp.2‖],
      by nlinarith [norm_nonneg w, norm_nonneg w.ofLp.2, sq_nonneg ‖w.ofLp.1‖]⟩
  obtain ⟨u1Star, σ₁, hσ₁, -, -, hlow1⟩ := PeriodicSobolev.exists_subseq_weak_and_strong_toLower
    (by omega : 0 < 1) (fun n ↦ (hcomp_le (u n)).1.trans (hM n))
  obtain ⟨u2Star, σ₂, hσ₂, -, -, hlow2⟩ := PeriodicSobolev.exists_subseq_weak_and_strong_toLower
    (by omega : 0 < 1) (fun j ↦ (hcomp_le (u (σ₁ j))).2.trans (hM (σ₁ j)))
  let σ := σ₁ ∘ σ₂; let uStar : ProdH1Per L := WithLp.toLp 2 (u1Star, u2Star)
  have hσ : StrictMono σ := hσ₁.comp hσ₂; have hlow1' := hlow1.comp hσ₂.tendsto_atTop
  have htoL2 {v : ℕ → H1Per L} {vStar : H1Per L}
      (hv : Tendsto (fun j ↦ PeriodicSobolev.toLower (by omega : 0 ≤ 1) (v j)) atTop
        (𝓝 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) vStar))) :
      Tendsto (fun j ↦ PeriodicSobolev.toL2 (v j)) atTop (𝓝 (PeriodicSobolev.toL2 vStar)) := by
    simpa only [Function.comp_def, PeriodicSobolev.toL2_toLower] using
      ((PeriodicSobolev.toL2 (d := 1) (L := L) (m := 0)).continuous.tendsto _).comp hv
  have hL2 : Tendsto (fun j ↦ prodH1ToL2 L (u (σ j))) atTop (𝓝 (prodH1ToL2 L uStar)) := by
    have hL2_eq (w : ProdH1Per L) : prodH1ToL2 L w =
        WithLp.toLp 2 (PeriodicSobolev.toL2 w.ofLp.1, PeriodicSobolev.toL2 w.ofLp.2) :=
      WithLp.ofLp_injective 2 (Prod.ext (prodH1ToL2_fst L w) (prodH1ToL2_snd L w))
    simp only [hL2_eq]
    exact (((WithLp.prodContinuousLinearEquiv 2 ℝ (L2Per L) (L2Per L)).symm.continuous).tendsto
      _).comp ((htoL2 hlow1').prodMk_nhds (htoL2 hlow2))
  have hcoeff {v : ℕ → H1Per L} {vStar : H1Per L}
      (hv : Tendsto (fun j ↦ PeriodicSobolev.toLower (by omega : 0 ≤ 1) (v j)) atTop
        (𝓝 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) vStar))) (k : Fin 1 → ℤ) :
      Tendsto (fun j ↦ torusCosCoeff (v j).val k) atTop (𝓝 (torusCosCoeff vStar.val k)) ∧
      Tendsto (fun j ↦ torusSinCoeff (v j).val k) atTop (𝓝 (torusSinCoeff vStar.val k)) :=
    ⟨by simpa only [Function.comp_def, PeriodicSobolev.cosCoeffCLM_apply,
          PeriodicSobolev.val_toLower] using
        ((PeriodicSobolev.cosCoeffCLM (d := 1) (L := L) (m := 0) k).continuous.tendsto _).comp hv,
     by simpa only [Function.comp_def, PeriodicSobolev.sinCoeffCLM_apply,
          PeriodicSobolev.val_toLower] using
        ((PeriodicSobolev.sinCoeffCLM (d := 1) (L := L) (m := 0) k).continuous.tendsto _).comp hv⟩
  refine ⟨uStar, σ, hσ, hL2, ?_⟩
  rw [← (hasSum_energyB (ω := ω) uStar).tsum_eq]
  refine (hasSum_energyB (ω := ω) uStar).summable.tsum_le_of_sum_le fun S ↦
    le_of_tendsto_of_tendsto (by
      classical
      refine Finset.induction_on S (by simp) fun k S' hk hS' ↦ by
        simp only [Finset.sum_insert hk]
        exact (((((((((hcoeff hlow1' k).1.pow 2).add ((hcoeff hlow1' k).2.pow 2)).add
          ((hcoeff hlow2 k).1.pow 2)).add ((hcoeff hlow2 k).2.pow 2)).const_mul
          (L * (periodicFreqSq L k + ω))).const_mul (1 / 2 : ℝ))).add hS'))
      (hΓ.comp hσ.tendsto_atTop) (Filter.Eventually.of_forall fun j ↦
        ((hasSum_energyB (ω := ω) (u (σ j))).summable.sum_le_tsum S fun k _ ↦ by
          have hLpos : 0 < L := hL.out; have hfq := periodicFreqSq_nonneg L k; positivity).trans_eq
          (hasSum_energyB (ω := ω) (u (σ j))).tsum_eq)
private theorem exists_minimizer_of_closed_sector {L α ω τ : ℝ} [Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) {S : Submodule ℝ (L2Per L)} (hS_closed : IsClosed (S : Set (L2Per L)))
    (hne : (sectorSet L α τ S).Nonempty) :
    ∃ Φ ∈ sectorSet L α τ S, energyB L ω Φ = sInf (energyB L ω '' sectorSet L α τ S) := by
  let Cset := sectorSet L α τ S; let Γ := sInf (energyB L ω '' Cset)
  have hImg_bdd := bddBelow_energyB_image hω.le Cset
  have hex (n : ℕ) : ∃ u ∈ Cset, energyB L ω u < Γ + 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨u, hu, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (hne.image _)
      (show Γ < Γ + 1 / ((n : ℝ) + 1) by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    exact ⟨u, hu, hy⟩
  choose u hu_mem hu_lt using hex
  have hΓ_tend : Tendsto (fun n ↦ energyB L ω (u n)) atTop (𝓝 Γ) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun n ↦ csInf_le hImg_bdd ⟨u n, hu_mem n, rfl⟩) (fun n ↦ (hu_lt n).le)
  have hm_pos : 0 < min 1 ω := lt_min zero_lt_one hω
  have hM (n : ℕ) : ‖u n‖ ≤ Real.sqrt (2 * (Γ + 1) / min 1 ω) := by
    have hle1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    rw [← Real.sqrt_sq (norm_nonneg (u n))]
    exact Real.sqrt_le_sqrt
      ((le_div_iff₀ hm_pos).2 (by linarith [(energyB_equiv_norm_sq hω (u n)).2.1, hu_lt n]))
  obtain ⟨uStar, σ, _, hL2, hle⟩ := exists_subseq_prodH1_tendsto_L2_energyB_le hω hM hΓ_tend
  have hp1 (w : ProdH1Per L) :
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (L2Per L) (L2Per L)) (prodH1ToL2 L w)).1 =
        w.ofLp.1.val := (prodH1ToL2_fst L w).trans (PeriodicSobolev.toL2_apply _)
  have hp2 (w : ProdH1Per L) :
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (L2Per L) (L2Per L)) (prodH1ToL2 L w)).2 =
        w.ofLp.2.val := (prodH1ToL2_snd L w).trans (PeriodicSobolev.toL2_apply _)
  have h1S := hS_closed.mem_of_tendsto (by simpa only [Function.comp_def, hp1] using
      ((continuous_fst.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Per L) (L2Per L)).continuous).tendsto _).comp hL2)
    (Filter.Eventually.of_forall fun j ↦ (hu_mem (σ j)).1)
  have h2S := hS_closed.mem_of_tendsto (by simpa only [Function.comp_def, hp2] using
      ((continuous_snd.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (L2Per L) (L2Per L)).continuous).tendsto _).comp hL2)
    (Filter.Eventually.of_forall fun j ↦ (hu_mem (σ j)).2.1)
  have hlp_eq : lpPowerIntegral L α uStar = τ :=
    tendsto_nhds_unique (tendsto_lpPowerIntegral_of_bounded_tendsto_L2 hα (fun j ↦ hM (σ j)) hL2)
      (by simpa only [fun j ↦ (hu_mem (σ j)).2.2] using (tendsto_const_nhds (x := τ)))
  exact ⟨uStar, ⟨h1S, h2S, hlp_eq⟩,
    le_antisymm hle (csInf_le hImg_bdd ⟨uStar, ⟨h1S, h2S, hlp_eq⟩, rfl⟩)⟩

/-! ### 3. Calculus Helpers for First and Second Variations -/
private def lineJ' (L α : ℝ) (Φ v : ProdH1Per L) (t : ℝ) : ℝ :=
  (α + 2) * ∫ x in (0 : ℝ)..L,
    ((eval1D Φ.ofLp.1 x + t * eval1D v.ofLp.1 x) ^ 2 +
      (eval1D Φ.ofLp.2 x + t * eval1D v.ofLp.2 x) ^ 2) ^ (α / 2) *
      ((eval1D Φ.ofLp.1 x + t * eval1D v.ofLp.1 x) * eval1D v.ofLp.1 x +
        (eval1D Φ.ofLp.2 x + t * eval1D v.ofLp.2 x) * eval1D v.ofLp.2 x)
private theorem hasDerivAt_intervalIntegral_of_continuousOn_deriv {L t₀ δ : ℝ} (hL : 0 < L)
    (hδ : 0 < δ) {g g' : ℝ → ℝ → ℝ}
    (hg_cont : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), Continuous (g t))
    (hg'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g' p.1 p.2) (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc 0 L))
    (hderiv : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ∀ x ∈ Icc 0 L, HasDerivAt (fun s ↦ g s x) (g' t x) t) :
    HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..L, g t x) (∫ x in (0 : ℝ)..L, g' t₀ x) t₀ := by
  have ht0 : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg'_cont
  have hnhds : Ioo (t₀ - δ) (t₀ + δ) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (bound := fun _ ↦ M) (s := Ioo (t₀ - δ) (t₀ + δ)) hnhds
    (Filter.Eventually.mono hnhds fun t ht ↦
      (hg_cont t (Ioo_subset_Icc_self ht)).aestronglyMeasurable)
    ((hg_cont t₀ ht0).intervalIntegrable 0 L)
    (((hg'_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun x hx ↦ ⟨ht0, hx⟩).aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono (by rw [uIoc_of_le hL.le]; exact Ioc_subset_Icc_self) le_rfl))
    (Filter.Eventually.of_forall fun x hx t ht ↦ by
      rw [uIoc_of_le hL.le] at hx; exact hM (t, x) ⟨Ioo_subset_Icc_self ht, ⟨hx.1.le, hx.2⟩⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x hx t ht ↦ by
      rw [uIoc_of_le hL.le] at hx; exact hderiv t (Ioo_subset_Icc_self ht) x ⟨hx.1.le, hx.2⟩)).2
private theorem hasDerivAt_pair_rpow {α : ℝ} (hα : 0 < α) (a₁ a₂ b₁ b₂ t : ℝ) :
    HasDerivAt (fun s ↦ ((a₁ + s * b₁) ^ 2 + (a₂ + s * b₂) ^ 2) ^ ((α + 2) / 2))
      ((α + 2) * ((a₁ + t * b₁) ^ 2 + (a₂ + t * b₂) ^ 2) ^ (α / 2) *
        ((a₁ + t * b₁) * b₁ + (a₂ + t * b₂) * b₂)) t := by
  let u₁ := a₁ + t * b₁; let u₂ := a₂ + t * b₂
  by_cases h0 : u₁ ^ 2 + u₂ ^ 2 = 0
  · have hu1 : u₁ = 0 := by nlinarith [sq_nonneg u₁, sq_nonneg u₂]
    have hu2 : u₂ = 0 := by nlinarith [sq_nonneg u₁, sq_nonneg u₂]
    rw [show (α + 2) * (u₁ ^ 2 + u₂ ^ 2) ^ (α / 2) * (u₁ * b₁ + u₂ * b₂) = 0 by simp [hu1, hu2],
      hasDerivAt_iff_tendsto_slope_zero,
      show (fun s : ℝ ↦ s⁻¹ • ((((a₁ + (t + s) * b₁) ^ 2 + (a₂ + (t + s) * b₂) ^ 2) ^
          ((α + 2) / 2)) - (u₁ ^ 2 + u₂ ^ 2) ^ ((α + 2) / 2))) =
        fun s : ℝ ↦ (s⁻¹ * |s| ^ (α + 2)) * (b₁ ^ 2 + b₂ ^ 2) ^ ((α + 2) / 2) from funext fun s ↦ by
      rw [show a₁ + (t + s) * b₁ = s * b₁ by dsimp [u₁] at hu1; linarith,
        show a₂ + (t + s) * b₂ = s * b₂ by dsimp [u₂] at hu2; linarith,
        h0, Real.zero_rpow (by linarith : (α + 2) / 2 ≠ 0), sub_zero, smul_eq_mul,
        show (s * b₁) ^ 2 + (s * b₂) ^ 2 = s ^ 2 * (b₁ ^ 2 + b₂ ^ 2) by ring,
        Real.mul_rpow (sq_nonneg s) (by positivity), sq_rpow_half_eq_abs_rpow, mul_assoc]]
    simpa using (squeeze_zero_norm' (Filter.Eventually.mono self_mem_nhdsWithin fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _),
          show |s| ^ (α + 2) = |s| * |s| ^ (α + 1) by
            rw [show α + 2 = 1 + (α + 1) by ring, Real.rpow_add (abs_pos.2 hs), Real.rpow_one],
          ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hs), one_mul])
        (by simpa [Function.comp_def, Real.zero_rpow (by linarith : α + 1 ≠ 0)] using
          (((Real.continuous_rpow_const (show (0 : ℝ) ≤ α + 1 by linarith)).comp
            continuous_abs).tendsto 0).mono_left nhdsWithin_le_nhds) :
      Tendsto (fun s : ℝ ↦ s⁻¹ * |s| ^ (α + 2)) (𝓝[≠] 0) (𝓝 0)).mul_const
        ((b₁ ^ 2 + b₂ ^ 2) ^ ((α + 2) / 2))
  · have hlin (a b : ℝ) : HasDerivAt (fun s ↦ (a + s * b) ^ 2) (2 * (a + t * b) * b) t := by
      simpa [pow_one] using (show HasDerivAt (fun s ↦ a + s * b) b t by
        simpa using (hasDerivAt_const t a).fun_add ((hasDerivAt_id t).mul_const b)).fun_pow 2
    convert (Real.hasDerivAt_rpow_const (p := (α + 2) / 2) (Or.inl h0)).comp t
      ((hlin a₁ b₁).fun_add (hlin a₂ b₂)) using 1
    · rfl
    · rw [show (α + 2) / 2 - 1 = α / 2 by ring]; ring
private theorem hasDerivAt_lpPowerIntegral_line {L α : ℝ} [hL : Fact (0 < L)] (hα : 0 < α)
    (Φ v : ProdH1Per L) (t : ℝ) :
    HasDerivAt (fun s ↦ lpPowerIntegral L α (Φ + s • v)) (lineJ' L α Φ v t) t := by
  have h1 : Continuous fun p : ℝ × ℝ ↦ eval1D Φ.ofLp.1 p.2 + p.1 * eval1D v.ofLp.1 p.2 :=
    ((continuous_eval1D _).comp continuous_snd).add
      (continuous_fst.mul ((continuous_eval1D _).comp continuous_snd))
  have h2 : Continuous fun p : ℝ × ℝ ↦ eval1D Φ.ofLp.2 p.2 + p.1 * eval1D v.ofLp.2 p.2 :=
    ((continuous_eval1D _).comp continuous_snd).add
      (continuous_fst.mul ((continuous_eval1D _).comp continuous_snd))
  convert hasDerivAt_intervalIntegral_of_continuousOn_deriv (t₀ := t) (δ := 1) hL.out zero_lt_one
    (g := fun s x ↦ ((eval1D Φ.ofLp.1 x + s * eval1D v.ofLp.1 x) ^ 2 +
      (eval1D Φ.ofLp.2 x + s * eval1D v.ofLp.2 x) ^ 2) ^ ((α + 2) / 2))
    (g' := fun s x ↦ (α + 2) * ((eval1D Φ.ofLp.1 x + s * eval1D v.ofLp.1 x) ^ 2 +
      (eval1D Φ.ofLp.2 x + s * eval1D v.ofLp.2 x) ^ 2) ^ (α / 2) *
      ((eval1D Φ.ofLp.1 x + s * eval1D v.ofLp.1 x) * eval1D v.ofLp.1 x +
        (eval1D Φ.ofLp.2 x + s * eval1D v.ofLp.2 x) * eval1D v.ofLp.2 x))
    (fun s _ ↦ (((h1.pow 2).add (h2.pow 2)).rpow_const fun _ ↦ Or.inr (by linarith)).comp
      (continuous_const.prodMk continuous_id))
    (((continuous_const.mul (((h1.pow 2).add (h2.pow 2)).rpow_const
      fun _ ↦ Or.inr (by linarith))).mul
        ((h1.mul ((continuous_eval1D _).comp continuous_snd)).add
          (h2.mul ((continuous_eval1D _).comp continuous_snd)))).continuousOn)
    (fun s _ x _ ↦ hasDerivAt_pair_rpow hα _ _ _ _ s) using 1
  · funext s; rw [lpPowerIntegral_def]; exact intervalIntegral.integral_congr fun x _ ↦ by
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, eval1D_add, eval1D_smul]
  · dsimp only [lineJ']; rw [← intervalIntegral.integral_const_mul]; simp only [mul_assoc]
private theorem periodicGradEnergy_add_smul {L : ℝ} [hL : Fact (0 < L)]
    (u v : H1Per L) (t : ℝ) :
    periodicGradEnergy 1 L (u + t • v) =
      periodicGradEnergy 1 L u + 2 * t * periodicGradInner 1 L u v +
        t ^ 2 * periodicGradEnergy 1 L v :=
  (hasSum_periodicGradEnergy (u + t • v)).unique
    ((((hasSum_periodicGradEnergy u).add ((hasSum_periodicGradInner u v).mul_left (2 * t))).add
      ((hasSum_periodicGradEnergy v).mul_left (t ^ 2))).congr_fun fun k ↦ by
      rw [PeriodicSobolev.val_add, PeriodicSobolev.val_smul, torusCosCoeff_add_periodic hL.out,
        torusSinCoeff_add_periodic hL.out, torusCosCoeff_smul_periodic hL.out,
        torusSinCoeff_smul_periodic hL.out]; ring)
private theorem energyB_add_smul {L ω : ℝ} [Fact (0 < L)] (Φ v : ProdH1Per L) (t : ℝ) :
    energyB L ω (Φ + t • v) = energyB L ω Φ +
      t * (periodicGradInner 1 L Φ.ofLp.1 v.ofLp.1 + periodicGradInner 1 L Φ.ofLp.2 v.ofLp.2 +
        ω * (⟪Φ.ofLp.1.val, v.ofLp.1.val⟫_ℝ + ⟪Φ.ofLp.2.val, v.ofLp.2.val⟫_ℝ)) +
      t ^ 2 * energyB L ω v := by
  rw [energyB_def, energyB_def, energyB_def]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, periodicGradEnergy_add_smul, PeriodicSobolev.val_add, PeriodicSobolev.val_smul,
    norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
private theorem isLocalMin_normalized_energy {L α ω τ : ℝ} [Fact (0 < L)]
    (hα : 0 < α) (hτ : 0 < τ) (S : Submodule ℝ (L2Per L)) {Φ v : ProdH1Per L}
    (hΦS : Φ.ofLp.1.val ∈ S ∧ Φ.ofLp.2.val ∈ S) (hΦτ : lpPowerIntegral L α Φ = τ)
    (hmin : ∀ u ∈ sectorSet L α τ S, energyB L ω Φ ≤ energyB L ω u)
    (hvS : v.ofLp.1.val ∈ S ∧ v.ofLp.2.val ∈ S) :
    IsLocalMin (fun t : ℝ ↦ τ ^ (2 / (α + 2)) *
      (lpPowerIntegral L α (Φ + t • v) ^ (-(2 / (α + 2))) * energyB L ω (Φ + t • v))) 0 := by
  refine ((hasDerivAt_lpPowerIntegral_line hα Φ v 0).continuousAt.eventually
    (Ioi_mem_nhds (by simpa [hΦτ] using hτ))).mono fun t ht ↦ ?_
  let Jt := lpPowerIntegral L α (Φ + t • v); let c : ℝ := (τ / Jt) ^ (1 / (α + 2))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hτ ht) _
  have hm := add_smul_mem_sector S c t hΦS hvS
  have hle := hmin (c • (Φ + t • v)) ⟨hm.1, hm.2, by
    rw [lpPowerIntegral_smul hc_pos.le, ← Real.rpow_mul (div_nonneg hτ.le ht.le),
      one_div_mul_cancel (by linarith : α + 2 ≠ 0), Real.rpow_one, div_mul_cancel₀ _ ht.ne']⟩
  rw [energyB_smul] at hle
  have hc_sq : c ^ 2 = τ ^ (2 / (α + 2)) * Jt ^ (-(2 / (α + 2))) := by
    dsimp [c]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (div_nonneg hτ.le ht.le),
      show 1 / (α + 2) * (2 : ℕ) = 2 / (α + 2) by norm_num; ring,
      Real.div_rpow hτ.le ht.le, div_eq_mul_inv, Real.rpow_neg ht.le]
  dsimp only; rw [zero_smul, add_zero, hΦτ, ← mul_assoc, ← Real.rpow_add hτ, add_neg_cancel,
    Real.rpow_zero, one_mul]; rwa [← mul_assoc, ← hc_sq]
private theorem minimizer_first_variation_of_sector {L α ω τ : ℝ} [Fact (0 < L)]
    (hα : 0 < α) (hτ : 0 < τ) (S : Submodule ℝ (L2Per L))
    {Φ : ProdH1Per L} (hΦS : Φ.ofLp.1.val ∈ S ∧ Φ.ofLp.2.val ∈ S)
    (hΦτ : lpPowerIntegral L α Φ = τ)
    (hmin : ∀ u ∈ sectorSet L α τ S, energyB L ω Φ ≤ energyB L ω u)
    (v : ProdH1Per L) (hvS : v.ofLp.1.val ∈ S ∧ v.ofLp.2.val ∈ S) :
    periodicGradInner 1 L Φ.ofLp.1 v.ofLp.1 + periodicGradInner 1 L Φ.ofLp.2 v.ofLp.2 +
      ω * (⟪Φ.ofLp.1.val, v.ofLp.1.val⟫_ℝ + ⟪Φ.ofLp.2.val, v.ofLp.2.val⟫_ℝ) =
      (2 * energyB L ω Φ / τ) * ∫ x in (0 : ℝ)..L,
        ((eval1D Φ.ofLp.1 x) ^ 2 + (eval1D Φ.ofLp.2 x) ^ 2) ^ (α / 2) *
          (eval1D Φ.ofLp.1 x * eval1D v.ofLp.1 x + eval1D Φ.ofLp.2 x * eval1D v.ofLp.2 x) := by
  let dB := periodicGradInner 1 L Φ.ofLp.1 v.ofLp.1 + periodicGradInner 1 L Φ.ofLp.2 v.ofLp.2 +
    ω * (⟪Φ.ofLp.1.val, v.ofLp.1.val⟫_ℝ + ⟪Φ.ofLp.2.val, v.ofLp.2.val⟫_ℝ)
  let I := ∫ x in (0 : ℝ)..L, ((eval1D Φ.ofLp.1 x) ^ 2 + (eval1D Φ.ofLp.2 x) ^ 2) ^ (α / 2) *
    (eval1D Φ.ofLp.1 x * eval1D v.ofLp.1 x + eval1D Φ.ofLp.2 x * eval1D v.ofLp.2 x)
  have hB_deriv : HasDerivAt (fun t : ℝ ↦ energyB L ω (Φ + t • v)) dB 0 := by
    rw [show (fun t : ℝ ↦ energyB L ω (Φ + t • v)) =
        fun t : ℝ ↦ energyB L ω Φ + t * dB + t ^ 2 * energyB L ω v from
      funext (energyB_add_smul Φ v)]
    convert ((hasDerivAt_const (0 : ℝ) (energyB L ω Φ)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const dB)).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (energyB L ω v)) using 1
    · funext t; simp
    · norm_num
  have hJ0 : lpPowerIntegral L α (Φ + (0 : ℝ) • v) = τ := by simp [hΦτ]
  have hJ'0 : HasDerivAt (fun s : ℝ ↦ lpPowerIntegral L α (Φ + s • v)) ((α + 2) * I) 0 := by
    simpa [lineJ', I] using hasDerivAt_lpPowerIntegral_line hα Φ v 0
  have hrpow : HasDerivAt (fun t : ℝ ↦ lpPowerIntegral L α (Φ + t • v) ^ (-(2 / (α + 2))))
      ((-(2 / (α + 2))) * τ ^ (-(2 / (α + 2)) - 1) * ((α + 2) * I)) 0 := by
    simpa only [Function.comp_def, hJ0] using
      (Real.hasDerivAt_rpow_const (p := -(2 / (α + 2))) (Or.inl (hJ0.symm ▸ hτ.ne'))).comp
        (0 : ℝ) hJ'0
  have hzero := (isLocalMin_normalized_energy hα hτ S hΦS hΦτ hmin hvS).hasDerivAt_eq_zero
    (by simpa only [hJ0, zero_smul, add_zero] using
      (hrpow.fun_mul hB_deriv).const_mul (τ ^ (2 / (α + 2))))
  have h1 : τ ^ (2 / (α + 2)) * τ ^ (-(2 / (α + 2)) - 1) = τ⁻¹ := by
    rw [← Real.rpow_add hτ, show 2 / (α + 2) + (-(2 / (α + 2)) - 1) = -1 by ring, Real.rpow_neg_one]
  have h2 : τ ^ (2 / (α + 2)) * τ ^ (-(2 / (α + 2))) = 1 := by
    rw [← Real.rpow_add hτ, add_neg_cancel, Real.rpow_zero]
  rw [hΦτ, show τ ^ (2 / (α + 2)) * ((-(2 / (α + 2))) * τ ^ (-(2 / (α + 2)) - 1) * ((α + 2) * I) *
      energyB L ω Φ + τ ^ (-(2 / (α + 2))) * dB) = dB - (2 * energyB L ω Φ / τ) * I by
    calc _ = (-(2 / (α + 2))) * (τ ^ (2 / (α + 2)) * τ ^ (-(2 / (α + 2)) - 1)) *
            ((α + 2) * I) * energyB L ω Φ +
            (τ ^ (2 / (α + 2)) * τ ^ (-(2 / (α + 2)))) * dB := by ring
      _ = (-(2 / (α + 2))) * τ⁻¹ * ((α + 2) * I) * energyB L ω Φ + 1 * dB := by rw [h1, h2]
      _ = dB - (2 * energyB L ω Φ / τ) * I := by
            field_simp [(by linarith : α + 2 ≠ 0), hτ.ne']; ring] at hzero
  linarith

/-! ### 4. Regularity, Normalization, and Counterexample Cores -/
private theorem deriv_deriv_linear_comb {f₁ f₂ : ℝ → ℝ} (h1 : ContDiff ℝ 2 f₁)
    (h2 : ContDiff ℝ 2 f₂) (c₁ c₂ : ℝ) :
    (∀ x, deriv (fun t ↦ c₁ * f₁ t + c₂ * f₂ t) x = c₁ * deriv f₁ x + c₂ * deriv f₂ x) ∧
    (∀ x, deriv (deriv (fun t ↦ c₁ * f₁ t + c₂ * f₂ t)) x =
      c₁ * deriv (deriv f₁) x + c₂ * deriv (deriv f₂) x) := by
  have hd1 (x : ℝ) : deriv (fun t ↦ c₁ * f₁ t + c₂ * f₂ t) x = c₁ * deriv f₁ x + c₂ * deriv f₂ x :=
    (((h1.differentiable (by norm_num) x).hasDerivAt.const_mul c₁).fun_add
      ((h2.differentiable (by norm_num) x).hasDerivAt.const_mul c₂)).deriv
  refine ⟨hd1, fun x ↦ ?_⟩
  rw [show deriv (fun t ↦ c₁ * f₁ t + c₂ * f₂ t) = fun t ↦ c₁ * deriv f₁ t + c₂ * deriv f₂ t from
    funext hd1]
  exact ((((contDiff_succ_iff_deriv.1 h1).2.2).differentiable one_ne_zero x).hasDerivAt.const_mul
    c₁ |>.fun_add ((((contDiff_succ_iff_deriv.1 h2).2.2).differentiable one_ne_zero x
      ).hasDerivAt.const_mul c₂)).deriv
private theorem deriv_deriv_ofReal_add_I_mul {f₁ f₂ : ℝ → ℝ}
    (h1 : ContDiff ℝ 2 f₁) (h2 : ContDiff ℝ 2 f₂) (x : ℝ) :
    deriv (deriv (fun t ↦ (f₁ t : ℂ) + Complex.I * (f₂ t : ℂ))) x =
      ((deriv (deriv f₁) x : ℝ) : ℂ) + Complex.I * ((deriv (deriv f₂) x : ℝ) : ℂ) := by
  have hmk {g₁ g₂ : ℝ → ℝ} {d₁ d₂ t : ℝ} (hg1 : HasDerivAt g₁ d₁ t) (hg2 : HasDerivAt g₂ d₂ t) :
      HasDerivAt (fun s ↦ (g₁ s : ℂ) + Complex.I * (g₂ s : ℂ))
        ((d₁ : ℂ) + Complex.I * (d₂ : ℂ)) t :=
    hg1.ofReal_comp.fun_add (hg2.ofReal_comp.const_mul Complex.I)
  rw [show deriv (fun s ↦ (f₁ s : ℂ) + Complex.I * (f₂ s : ℂ)) =
      fun t ↦ ((deriv f₁ t : ℝ) : ℂ) + Complex.I * ((deriv f₂ t : ℝ) : ℂ) from funext fun t ↦
      (hmk (h1.differentiable (by norm_num) t).hasDerivAt
        (h2.differentiable (by norm_num) t).hasDerivAt).deriv]
  exact (hmk (((contDiff_succ_iff_deriv.1 h1).2.2).differentiable one_ne_zero x).hasDerivAt
    (((contDiff_succ_iff_deriv.1 h2).2.2).differentiable one_ne_zero x).hasDerivAt).deriv
private theorem mulPotentialCLM_ae_lift_prod_H1 {L : ℝ} [hL : Fact (0 < L)]
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_per : Function.Periodic q L) (w : H1Per L) :
    (mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 w) : UnitAddTorus (Fin 1) → ℝ)
      =ᵐ[periodicBoxMeasure 1 L]
      liftPeriodicToTorus L (fun x ↦ q x * eval1D w x)
        (hq_per.mul (eval1D_periodic hL.out.ne' w)) := by
  rw [PeriodicSobolev.toL2_apply]
  filter_upwards [mulPotentialCLM_coeFn hq_cont hq_per w.val, evalTorus_ae_eq w] with z hqz hwz
  rw [hqz, hwz]; obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (z 0)
  have hz : z = toTorus1 L (L * a) := funext fun i ↦ by
    rw [Subsingleton.elim i 0, toTorus1_def, mul_div_cancel_left₀ a hL.out.ne', ha]
  rw [hz, liftPeriodicToTorus_toTorus1 hL.out.ne', ← eval1D_eq_evalTorus]
  exact (liftPeriodicToTorus_toTorus1 hL.out.ne' (fun x ↦ q x * eval1D w x) _ (L * a)).symm
private theorem minimizer_euler_lagrange_core {L α ω τ : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hτ : 0 < τ) (S : Submodule ℝ (L2Per L))
    {Φ : ProdH1Per L} (hΦS : Φ.ofLp.1.val ∈ S ∧ Φ.ofLp.2.val ∈ S)
    (hΦτ : lpPowerIntegral L α Φ = τ) (hB_pos : 0 < energyB L ω Φ)
    (hmin : ∀ u ∈ sectorSet L α τ S, energyB L ω Φ ≤ energyB L ω u)
    (hreg : ∀ (u : H1Per L) (q : ℝ → ℝ) (hq_cont : Continuous q) (hq_per : Function.Periodic q L),
      u.val ∈ S →
      (∀ w : H1Per L, w.val ∈ S → periodicGradInner 1 L u w =
        ⟪mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 u), PeriodicSobolev.toL2 w⟫_ℝ) →
      (∀ x, q (-x) = q x) →
      ∃ u2 : H2Per L, u2.val ∈ S ∧ PeriodicSobolev.toLower (by omega) u2 = u ∧
        -PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 u2) =
          mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 u))
    (hq_even_of : ∀ x, ((eval1D Φ.ofLp.1 (-x)) ^ 2 + (eval1D Φ.ofLp.2 (-x)) ^ 2) =
      (eval1D Φ.ofLp.1 x) ^ 2 + (eval1D Φ.ofLp.2 x) ^ 2) :
    let c₂ := 2 * energyB L ω Φ / τ
    0 < c₂ ∧
    (∃ u₁ u₂ : H2Per L, u₁.val ∈ S ∧ u₂.val ∈ S ∧
      PeriodicSobolev.toLower (by omega) u₁ = Φ.ofLp.1 ∧
      PeriodicSobolev.toLower (by omega) u₂ = Φ.ofLp.2) ∧
    IsComplexWaveSolWithMult L α ω c₂ (evalC Φ) := by
  let c₂ := 2 * energyB L ω Φ / τ
  let q : ℝ → ℝ := fun x ↦ c₂ * ((eval1D Φ.ofLp.1 x) ^ 2 + (eval1D Φ.ofLp.2 x) ^ 2) ^ (α / 2) - ω
  have hq_cont : Continuous q := (continuous_const.mul ((((continuous_eval1D _).pow 2).add
    ((continuous_eval1D _).pow 2)).rpow_const fun _ ↦ Or.inr (by linarith))).sub continuous_const
  have hq_per : Function.Periodic q L := fun x ↦ by
    dsimp only [q]
    rw [eval1D_periodic hL.out.ne' Φ.ofLp.1 x, eval1D_periodic hL.out.ne' Φ.ofLp.2 x]
  have h0S : (0 : H1Per L).val ∈ S := by rw [PeriodicSobolev.val_zero]; exact S.zero_mem
  have hgrad0 (u : H1Per L) : periodicGradInner 1 L u 0 = 0 := by
    rw [periodicGradInner_def]; refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out,
      torusSinCoeff_zero_periodic hL.out]; ring
  have hfirst := minimizer_first_variation_of_sector hα hτ S hΦS hΦτ hmin
  have hcomp (a : H1Per L) (haS : a.val ∈ S)
      (hweak : ∀ w : H1Per L, w.val ∈ S → periodicGradInner 1 L a w + ω * ⟪a.val, w.val⟫_ℝ =
        c₂ * ∫ x in (0 : ℝ)..L, ((eval1D Φ.ofLp.1 x) ^ 2 + (eval1D Φ.ofLp.2 x) ^ 2) ^ (α / 2) *
          (eval1D a x * eval1D w x)) :
      ∃ u2 : H2Per L, u2.val ∈ S ∧ PeriodicSobolev.toLower (by omega) u2 = a ∧
        ContDiff ℝ 2 (eval1D a) ∧ ∀ x, -deriv (deriv (eval1D a)) x = q x * eval1D a x := by
    obtain ⟨u2, hu2S, hlo, hlap⟩ := hreg a q hq_cont hq_per haS (fun w hw ↦ by
      have hinner := inner_toL2_eq_intervalIntegral a w
      simp only [PeriodicSobolev.toL2_apply] at hinner
      have hsplit : ∫ x in (0 : ℝ)..L, q x * eval1D a x * eval1D w x =
          c₂ * (∫ x in (0 : ℝ)..L, ((eval1D Φ.ofLp.1 x) ^ 2 + (eval1D Φ.ofLp.2 x) ^ 2) ^ (α / 2) *
            (eval1D a x * eval1D w x)) - ω * (∫ x in (0 : ℝ)..L, eval1D a x * eval1D w x) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub
            (f := fun x ↦ c₂ * ((eval1D Φ.ofLp.1 x ^ 2 + eval1D Φ.ofLp.2 x ^ 2) ^ (α / 2) *
              (eval1D a x * eval1D w x)))
            (g := fun x ↦ ω * (eval1D a x * eval1D w x))
            ((continuous_const.mul (((((continuous_eval1D _).pow 2).add
              ((continuous_eval1D _).pow 2)).rpow_const (p := α / 2)
              fun _ ↦ Or.inr (by linarith)).mul
              ((continuous_eval1D _).mul (continuous_eval1D _)))).intervalIntegrable 0 L)
            ((continuous_const.mul
              ((continuous_eval1D _).mul (continuous_eval1D _))).intervalIntegrable 0 L)]
        exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [q]; ring
      rw [inner_mulPotentialCLM_eq_intervalIntegral hq_cont hq_per, hsplit, ← hinner]
      linarith [hweak w hw]) (fun x ↦ by dsimp only [q]; rw [hq_even_of x])
    obtain ⟨hc, hode⟩ := contDiff_two_of_H2_laplacian_eq_cont u2
      (hq_cont.mul (continuous_eval1D _)) (hq_per.mul (eval1D_periodic hL.out.ne' _))
      (hlap ▸ mulPotentialCLM_ae_lift_prod_H1 hq_cont hq_per a)
    rw [hlo] at hc hode; exact ⟨u2, hu2S, hlo, hc, hode⟩
  obtain ⟨u₁, hu₁S, hlo₁, hc1, hode1⟩ := hcomp Φ.ofLp.1 hΦS.1 fun w hw ↦ by
    have h := hfirst (WithLp.toLp 2 (w, 0)) ⟨hw, h0S⟩
    rw [hgrad0, add_zero, PeriodicSobolev.val_zero, inner_zero_right, add_zero] at h
    exact h.trans (congrArg (c₂ * ·) (intervalIntegral.integral_congr fun x _ ↦ by
      rw [eval1D_zero]; ring))
  obtain ⟨u₂, hu₂S, hlo₂, hc2, hode2⟩ := hcomp Φ.ofLp.2 hΦS.2 fun w hw ↦ by
    have h := hfirst (WithLp.toLp 2 (0, w)) ⟨h0S, hw⟩
    rw [hgrad0, zero_add, PeriodicSobolev.val_zero, inner_zero_right, zero_add] at h
    exact h.trans (congrArg (c₂ * ·) (intervalIntegral.integral_congr fun x _ ↦ by
      rw [eval1D_zero]; ring))
  refine ⟨by positivity, ⟨u₁, u₂, hu₁S, hu₂S, hlo₁, hlo₂⟩,
    (isComplexWaveSolWithMult_iff ..).2 ⟨(Complex.ofRealCLM.contDiff.comp hc1).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hc2)), fun x ↦ by
        simp only [evalC_def, eval1D_periodic hL.out.ne' _ x], fun x ↦ ?_⟩⟩
  rw [show evalC Φ = fun t ↦ (eval1D Φ.ofLp.1 t : ℂ) + Complex.I * (eval1D Φ.ofLp.2 t : ℂ) from
    funext (evalC_def Φ), deriv_deriv_ofReal_add_I_mul hc1 hc2 x, norm_rpow_ofReal_add_I_mul]
  have h1 := hode1 x; have h2 := hode2 x; dsimp only [q] at h1 h2
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add] <;> linarith
private theorem mult_scaling_formula {α Γ₁ τ : ℝ} (hα : 0 < α) (hτ : 0 < τ) :
    2 * (τ ^ (2 / (α + 2)) * Γ₁) / τ = 2 * Γ₁ * τ ^ (-(α / (α + 2))) := by
  rw [mul_div_assoc, show τ ^ (2 / (α + 2)) * Γ₁ / τ = Γ₁ * (τ ^ (2 / (α + 2)) * τ ^ (-1 : ℝ)) by
      rw [Real.rpow_neg_one]; ring, ← Real.rpow_add hτ,
    show 2 / (α + 2) + -1 = -(α / (α + 2)) by field_simp [(by linarith : α + 2 ≠ 0)]; ring]; ring
private theorem normalized_mult_eq_one_iff {α Γ₁ τ : ℝ} (hα : 0 < α) (hΓ₁ : 0 < Γ₁) (hτ : 0 < τ) :
    2 * (τ ^ (2 / (α + 2)) * Γ₁) / τ = 1 ↔ τ = (2 * Γ₁) ^ ((α + 2) / α) := by
  have hα2 : α + 2 ≠ 0 := by linarith
  have h2Γ₁ : 0 < 2 * Γ₁ := by positivity
  rw [mult_scaling_formula hα hτ]; constructor
  · intro h
    rw [show 2 * Γ₁ = τ ^ (α / (α + 2)) by
      rw [eq_inv_of_mul_eq_one_left h, Real.rpow_neg hτ.le, inv_inv],
      ← Real.rpow_mul hτ.le, show α / (α + 2) * ((α + 2) / α) = 1 by field_simp [hα.ne', hα2],
      Real.rpow_one]
  · intro h; rw [h, ← Real.rpow_mul h2Γ₁.le,
      show (α + 2) / α * -(α / (α + 2)) = -1 by field_simp [hα.ne', hα2],
      Real.rpow_neg_one, mul_inv_cancel₀ h2Γ₁.ne']
private theorem exists_minimizer_normalized_core {L α ω : ℝ} [Fact (0 < L)]
    (hα : 0 < α) (S : Submodule ℝ (L2Per L)) {C : ℝ → Set (ProdH1Per L)} {I : ℝ → ℝ}
    (hC : ∀ t, C t = sectorSet L α t S)
    (hscale : ∀ t > 0, I t = t ^ (2 / (α + 2)) * I 1 ∧ 0 < I t)
    (hex : ∀ t > 0, ∃ Φ ∈ C t, energyB L ω Φ = I t)
    (hel : ∀ t > 0, ∀ Φ ∈ C t, energyB L ω Φ = I t →
      IsComplexWaveSolWithMult L α ω (2 * I t / t) (evalC Φ)) :
    let τs := (2 * I 1) ^ ((α + 2) / α)
    0 < τs ∧ 2 * I τs = τs ∧
    (∃ Φ ∈ C τs, energyB L ω Φ = I τs ∧ IsComplexWaveSol L α ω (evalC Φ)) ∧
    (∀ Φ ∈ C τs, energyB L ω Φ = I τs → IsComplexWaveSol L α ω (evalC Φ)) ∧
    (∀ τ > 0, ∀ Φ ∈ C τ, energyB L ω Φ = I τ →
      let c₂ := 2 * I τ / τ; let Ψ := c₂ ^ (1 / α) • Φ
      Ψ ∈ C τs ∧ energyB L ω Ψ = I τs ∧ IsComplexWaveSol L α ω (evalC Ψ)) := by
  have hI₁_pos : 0 < I 1 := (hscale 1 zero_lt_one).2
  let τs : ℝ := (2 * I 1) ^ ((α + 2) / α)
  have hτs_pos : 0 < τs := Real.rpow_pos_of_pos (by positivity) _
  have hc₂_one : 2 * I τs / τs = 1 := by
    rw [(hscale τs hτs_pos).1]; exact (normalized_mult_eq_one_iff hα hI₁_pos hτs_pos).2 rfl
  have hall : ∀ Φ ∈ C τs, energyB L ω Φ = I τs → IsComplexWaveSol L α ω (evalC Φ) := fun Φ hm h ↦ by
    rw [isComplexWaveSol_iff, ← hc₂_one]; exact hel τs hτs_pos Φ hm h
  obtain ⟨Φ₀, hΦ₀_mem, hΦ₀_min⟩ := hex τs hτs_pos
  refine ⟨hτs_pos, (div_eq_one_iff_eq hτs_pos.ne').1 hc₂_one,
    ⟨Φ₀, hΦ₀_mem, hΦ₀_min, hall Φ₀ hΦ₀_mem hΦ₀_min⟩, hall, fun τ hτ Φ hmem hmin ↦ ?_⟩
  let c₂ := 2 * I τ / τ; let r := c₂ ^ (1 / α); have hα2 : α + 2 ≠ 0 := by linarith
  have hc₂_pos : 0 < c₂ := div_pos (mul_pos zero_lt_two (hscale τ hτ).2) hτ
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hc₂_pos _
  have hc₂_expr : c₂ = 2 * I 1 * τ ^ (-(α / (α + 2))) := by
    dsimp [c₂]; rw [(hscale τ hτ).1]; exact mult_scaling_formula hα hτ
  have hr_pow : r ^ (α + 2) * τ = τs := by
    dsimp [r, τs]; rw [← Real.rpow_mul hc₂_pos.le, show 1 / α * (α + 2) = (α + 2) / α by ring,
      hc₂_expr, Real.mul_rpow (by positivity) (Real.rpow_nonneg hτ.le _), ← Real.rpow_mul hτ.le,
      show -(α / (α + 2)) * ((α + 2) / α) = -1 by field_simp [hα.ne', hα2],
      Real.rpow_neg_one, mul_assoc, inv_mul_cancel₀ hτ.ne', mul_one]
  have hΨ_mem : r • Φ ∈ C τs := by
    rw [hC] at hmem ⊢; have hs := smul_mem_sector S r hmem.1 hmem.2.1
    exact ⟨hs.1, hs.2, by rw [lpPowerIntegral_smul hr_pos.le, hmem.2.2, hr_pow]⟩
  have hΨ_min : energyB L ω (r • Φ) = I τs := by
    rw [energyB_smul, hmin, (hscale τs hτs_pos).1, (hscale τ hτ).1]; dsimp [r, τs]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hc₂_pos.le,
      show 1 / α * (2 : ℕ) = 2 / α by norm_num; ring, hc₂_expr,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hτ.le _), ← Real.rpow_mul hτ.le,
      ← Real.rpow_mul (by positivity : 0 ≤ 2 * I 1),
      show (α + 2) / α * (2 / (α + 2)) = 2 / α by field_simp [hα.ne', hα2],
      show -(α / (α + 2)) * (2 / α) = -(2 / (α + 2)) by field_simp [hα.ne', hα2],
      mul_assoc, ← mul_assoc (τ ^ (-(2 / (α + 2)))), ← Real.rpow_add hτ, neg_add_cancel,
      Real.rpow_zero, one_mul]
  exact ⟨hΨ_mem, hΨ_min, hall (r • Φ) hΨ_mem hΨ_min⟩
private theorem literal_false_of_ne_normalized_core {L α ω τ : ℝ}
    (hα : 0 < α) (hτ : 0 < τ) {Φ : ProdH1Per L} (hΦτ : lpPowerIntegral L α Φ = τ)
    {c₂ : ℝ} (hc₂_ne : c₂ ≠ 1) (hsol_c₂ : IsComplexWaveSolWithMult L α ω c₂ (evalC Φ)) :
    ¬ IsComplexWaveSol L α ω (evalC Φ) := by
  intro hsol1
  have h1 := (isComplexWaveSolWithMult_iff L α ω 1 _).1 ((isComplexWaveSol_iff L α ω _).1 hsol1)
  have h2 := (isComplexWaveSolWithMult_iff L α ω c₂ _).1 hsol_c₂
  have hzero (x : ℝ) : evalC Φ x = 0 := by
    have he1 := h1.2.2 x; simp only [Complex.ofReal_one, one_mul] at he1
    have hsub : ((1 - c₂ : ℝ) : ℂ) * (((‖evalC Φ x‖ ^ α : ℝ) : ℂ) * evalC Φ x) = 0 := by
      have heq := he1.symm.trans (h2.2.2 x); push_cast; linear_combination heq
    rcases mul_eq_zero.1 ((mul_eq_zero.1 hsub).resolve_left
      (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hc₂_ne.symm))) with hpow | hx
    · refine norm_eq_zero.1 ?_; by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) α).ne'
        (Complex.ofReal_eq_zero.1 hpow)
    · exact hx
  have hlp0 : lpPowerIntegral L α Φ = 0 := by
    rw [lpPowerIntegral_def]
    refine (intervalIntegral.integral_congr fun x _ ↦ ?_).trans intervalIntegral.integral_zero
    have hz := hzero x; rw [evalC_def] at hz
    rw [show eval1D Φ.ofLp.1 x ^ 2 + eval1D Φ.ofLp.2 x ^ 2 = 0 by
      rw [← norm_sq_ofReal_add_I_mul, hz, norm_zero, zero_pow two_ne_zero],
      Real.zero_rpow (by linarith : (α + 2) / 2 ≠ 0)]
  linarith
private theorem literal_counterexample_core {L α ω : ℝ}
    {C : ℝ → Set (ProdH1Per L)} {I : ℝ → ℝ} (hI₁ : 0 < I 1)
    (hex : ∀ t > 0, ∃ Φ ∈ C t, energyB L ω Φ = I t)
    (hfalse : ∀ t > 0, t ≠ (2 * I 1) ^ ((α + 2) / α) → ∀ Φ ∈ C t, energyB L ω Φ = I t →
      ¬ IsComplexWaveSol L α ω (evalC Φ)) :
    ∃ t > 0, (∃ Φ ∈ C t, energyB L ω Φ = I t) ∧
      ∀ Φ ∈ C t, energyB L ω Φ = I t → ¬ IsComplexWaveSol L α ω (evalC Φ) := by
  let t : ℝ := (2 * I 1) ^ ((α + 2) / α) + 1
  have ht_pos : 0 < t := by
    dsimp [t]; linarith [Real.rpow_pos_of_pos (show 0 < 2 * I 1 by positivity) ((α + 2) / α)]
  exact ⟨t, ht_pos, hex t ht_pos, hfalse t ht_pos (by dsimp [t]; linarith)⟩
private theorem min_le_sector_of_eq_sInf {L α ω τ : ℝ} [Fact (0 < L)] (hω : 0 ≤ ω)
    {S : Submodule ℝ (L2Per L)} {Φ : ProdH1Per L}
    (hmin : energyB L ω Φ = sInf (energyB L ω '' sectorSet L α τ S)) :
    ∀ u ∈ sectorSet L α τ S, energyB L ω Φ ≤ energyB L ω u := fun u hu ↦
  hmin ▸ csInf_le (bddBelow_energyB_image hω _) ⟨u, hu, rfl⟩

/-! ### 5. Even Minimization Problem: Existence, Euler--Lagrange, Repair, and Counterexample -/
/-- Existence of a minimizer on the even constraint manifold. -/
theorem exists_even_minimizer {L α ω τ : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) (hτ : 0 < τ) :
    ∃ Φ ∈ evenConstraintSet L α τ, energyB L ω Φ = infEvenEnergy L α ω τ := by
  obtain ⟨Φ, hΦ_mem, hΦ_min⟩ := exists_minimizer_of_closed_sector (L := L) (α := α) (ω := ω)
    (τ := τ) hα hω (isClosed_evenL2Submodule L)
    (sectorSet_even L α τ ▸ evenConstraintSet_nonempty hα hτ)
  exact ⟨Φ, sectorSet_even L α τ ▸ hΦ_mem,
    by rw [infEvenEnergy_def, ← sectorSet_even]; exact hΦ_min⟩
/-- Exact Euler--Lagrange equation and $H^2$ regularity for any even minimizer. -/
theorem even_minimizer_euler_lagrange {L α ω τ : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) (hτ : 0 < τ) {Φ : ProdH1Per L}
    (hmem : Φ ∈ evenConstraintSet L α τ) (hmin : energyB L ω Φ = infEvenEnergy L α ω τ) :
    let c₂ := 2 * infEvenEnergy L α ω τ / τ
    0 < c₂ ∧
    (∃ u₁ u₂ : H2Per L, u₁ ∈ evenSubmodule L 2 ∧ u₂ ∈ evenSubmodule L 2 ∧
      PeriodicSobolev.toLower (by omega) u₁ = Φ.ofLp.1 ∧
      PeriodicSobolev.toLower (by omega) u₂ = Φ.ofLp.2) ∧
    IsComplexWaveSolWithMult L α ω c₂ (evalC Φ) := by
  have hm := (mem_evenConstraintSet_iff L α τ Φ).1 hmem
  have hcore := minimizer_euler_lagrange_core (L := L) (ω := ω) hα hτ (evenL2Submodule L)
    ⟨(mem_evenL2Submodule_iff _).2 hm.1, (mem_evenL2Submodule_iff _).2 hm.2.1⟩ hm.2.2
    (hmin.symm ▸ (infEvenEnergy_scaling hα hω hτ).2)
    (min_le_sector_of_eq_sInf hω.le (by rwa [infEvenEnergy_def, ← sectorSet_even] at hmin))
    (fun u q hq_cont hq_per huS hweak hq_even ↦ by
      obtain ⟨u2, hu2e, hlo, hlap⟩ := exists_H2_even_of_weak_laplacian_even
        ((mem_evenL2Submodule_iff _).1 huS)
        ((mem_evenL2Submodule_iff _).1 (mulPotentialCLM_maps_even hq_cont hq_per hq_even
          (by rw [PeriodicSobolev.toL2_apply]; exact huS)))
        (fun w hw ↦ hweak w ((mem_evenL2Submodule_iff _).2 ((mem_evenSubmodule_iff _).1 hw)))
      exact ⟨u2, (mem_evenL2Submodule_iff _).2 ((mem_evenSubmodule_iff _).1 hu2e), hlo, hlap⟩)
    (fun x ↦ by rw [eval1D_even_of_isEvenL2 hm.1 x, eval1D_even_of_isEvenL2 hm.2.1 x])
  rw [hmin] at hcore; obtain ⟨hc₂, ⟨u₁, u₂, hu1, hu2, hlo1, hlo2⟩, hsol⟩ := hcore
  exact ⟨hc₂, ⟨u₁, u₂, (mem_evenSubmodule_iff _).2 ((mem_evenL2Submodule_iff _).1 hu1),
    (mem_evenSubmodule_iff _).2 ((mem_evenL2Submodule_iff _).1 hu2), hlo1, hlo2⟩, hsol⟩
/-- Sharp normalized existence and rescaling equivalence for the even minimization problem. -/
theorem exists_even_minimizer_normalized {L α ω : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) :
    let τs := (2 * infEvenEnergy L α ω 1) ^ ((α + 2) / α)
    0 < τs ∧ 2 * infEvenEnergy L α ω τs = τs ∧
    (∃ Φ ∈ evenConstraintSet L α τs,
      energyB L ω Φ = infEvenEnergy L α ω τs ∧ IsComplexWaveSol L α ω (evalC Φ)) ∧
    (∀ Φ ∈ evenConstraintSet L α τs,
      energyB L ω Φ = infEvenEnergy L α ω τs → IsComplexWaveSol L α ω (evalC Φ)) ∧
    (∀ τ > 0, ∀ Φ ∈ evenConstraintSet L α τ, energyB L ω Φ = infEvenEnergy L α ω τ →
      let c₂ := 2 * infEvenEnergy L α ω τ / τ; let Ψ := c₂ ^ (1 / α) • Φ
      Ψ ∈ evenConstraintSet L α τs ∧ energyB L ω Ψ = infEvenEnergy L α ω τs ∧
      IsComplexWaveSol L α ω (evalC Ψ)) :=
  exists_minimizer_normalized_core (L := L) (ω := ω) (C := evenConstraintSet L α)
    (I := infEvenEnergy L α ω) hα (evenL2Submodule L) (fun t ↦ (sectorSet_even L α t).symm)
    (fun _ ht ↦ infEvenEnergy_scaling hα hω ht) (fun _ ht ↦ exists_even_minimizer hα hω ht)
    (fun _ ht _ hm hmin ↦ (even_minimizer_euler_lagrange hα hω ht hm hmin).2.2)
/-- For any non-normalized constraint level `τ ≠ τ_*`, no even minimizer solves the unscaled
standing-wave equation with multiplier `1`. -/
theorem prop_2_1_literal_false_of_ne_normalized {L α ω τ : ℝ} [Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) (hτ : 0 < τ)
    (hne : τ ≠ (2 * infEvenEnergy L α ω 1) ^ ((α + 2) / α)) {Φ : ProdH1Per L}
    (hmem : Φ ∈ evenConstraintSet L α τ) (hmin : energyB L ω Φ = infEvenEnergy L α ω τ) :
    ¬ IsComplexWaveSol L α ω (evalC Φ) := by
  have hc₂_ne : 2 * infEvenEnergy L α ω τ / τ ≠ 1 := by
    rw [ne_eq, (infEvenEnergy_scaling hα hω hτ).1,
      normalized_mult_eq_one_iff hα (infEvenEnergy_scaling hα hω zero_lt_one).2 hτ]; exact hne
  exact literal_false_of_ne_normalized_core hα hτ ((mem_evenConstraintSet_iff L α τ Φ).1 hmem).2.2
    hc₂_ne (even_minimizer_euler_lagrange hα hω hτ hmem hmin).2.2
/-- Explicit counterexample showing that the unnormalized even minimization problem fails to
produce a solution of the multiplier-`1` standing-wave equation for general `τ > 0`. -/
theorem prop_2_1_literal_counterexample {L α ω : ℝ} [Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) :
    ∃ τ > 0, (∃ Φ ∈ evenConstraintSet L α τ, energyB L ω Φ = infEvenEnergy L α ω τ) ∧
      ∀ Φ ∈ evenConstraintSet L α τ, energyB L ω Φ = infEvenEnergy L α ω τ →
        ¬ IsComplexWaveSol L α ω (evalC Φ) :=
  literal_counterexample_core (infEvenEnergy_scaling (L := L) hα hω zero_lt_one).2
    (fun _ ht ↦ exists_even_minimizer hα hω ht)
    (fun _ ht hne _ hm hmin ↦ prop_2_1_literal_false_of_ne_normalized hα hω ht hne hm hmin)

/-! ### 6. Phase-Rotation Symmetry -/
/-- Phase rotation $e^{i\theta} u = (\cos\theta\, u_1 - \sin\theta\, u_2,
\sin\theta\, u_1 + \cos\theta\, u_2)$ on `ProdH1Per L`. -/
def phaseRotate (L : ℝ) [Fact (0 < L)] (θ : ℝ) (u : ProdH1Per L) : ProdH1Per L :=
  WithLp.toLp 2 (Real.cos θ • u.ofLp.1 - Real.sin θ • u.ofLp.2,
    Real.sin θ • u.ofLp.1 + Real.cos θ • u.ofLp.2)
/-- Definitional unfolding of `phaseRotate`. -/
theorem phaseRotate_def (L : ℝ) [Fact (0 < L)] (θ : ℝ) (u : ProdH1Per L) :
    phaseRotate L θ u = WithLp.toLp 2 (Real.cos θ • u.ofLp.1 - Real.sin θ • u.ofLp.2,
      Real.sin θ • u.ofLp.1 + Real.cos θ • u.ofLp.2) := by rfl
/-- Complex evaluation intertwines `phaseRotate` with multiplication by $e^{i\theta}$. -/
theorem evalC_phaseRotate {L : ℝ} [Fact (0 < L)] (θ : ℝ) (u : ProdH1Per L) (x : ℝ) :
    evalC (phaseRotate L θ u) x = Complex.exp (Complex.I * (θ : ℂ)) * evalC u x := by
  rw [phaseRotate_def, evalC_def, evalC_def]; simp only [eval1D_sub, eval1D_add, eval1D_smul]
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring_nf; rw [Complex.I_sq]; ring
/-- Phase rotation preserves the variational energy `energyB`. -/
theorem energyB_phaseRotate {L ω : ℝ} [hL : Fact (0 < L)] (θ : ℝ) (u : ProdH1Per L) :
    energyB L ω (phaseRotate L θ u) = energyB L ω u := by
  have hcs := Real.cos_sq_add_sin_sq θ; rw [energyB_def, energyB_def, phaseRotate_def]
  have hgrad : periodicGradEnergy 1 L (Real.cos θ • u.ofLp.1 - Real.sin θ • u.ofLp.2) +
      periodicGradEnergy 1 L (Real.sin θ • u.ofLp.1 + Real.cos θ • u.ofLp.2) =
      periodicGradEnergy 1 L u.ofLp.1 + periodicGradEnergy 1 L u.ofLp.2 :=
    ((hasSum_periodicGradEnergy _).add (hasSum_periodicGradEnergy _)).unique
      (((hasSum_periodicGradEnergy u.ofLp.1).add
        (hasSum_periodicGradEnergy u.ofLp.2)).congr_fun fun k ↦ by
        simp only [PeriodicSobolev.val_sub, PeriodicSobolev.val_add, PeriodicSobolev.val_smul,
          torusCosCoeff_sub_periodic hL.out, torusSinCoeff_sub_periodic hL.out,
          torusCosCoeff_add_periodic hL.out, torusSinCoeff_add_periodic hL.out,
          torusCosCoeff_smul_periodic hL.out, torusSinCoeff_smul_periodic hL.out]
        linear_combination L ^ 1 * periodicFreqSq L k *
          (torusCosCoeff u.ofLp.1.val k ^ 2 + torusSinCoeff u.ofLp.1.val k ^ 2 +
            torusCosCoeff u.ofLp.2.val k ^ 2 + torusSinCoeff u.ofLp.2.val k ^ 2) * hcs)
  have hl2 : ‖(Real.cos θ • u.ofLp.1 - Real.sin θ • u.ofLp.2).val‖ ^ 2 +
      ‖(Real.sin θ • u.ofLp.1 + Real.cos θ • u.ofLp.2).val‖ ^ 2 =
      ‖u.ofLp.1.val‖ ^ 2 + ‖u.ofLp.2.val‖ ^ 2 := by
    simp only [PeriodicSobolev.val_sub, PeriodicSobolev.val_add, PeriodicSobolev.val_smul,
      norm_sub_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_left, inner_smul_right, conj_trivial]
    linear_combination (‖u.ofLp.1.val‖ ^ 2 + ‖u.ofLp.2.val‖ ^ 2) * hcs
  simp only [hgrad, hl2]
/-- Phase rotation preserves the $L^{\alpha+2}$ constraint integral `lpPowerIntegral`. -/
theorem lpPowerIntegral_phaseRotate {L α : ℝ} [Fact (0 < L)] (θ : ℝ) (u : ProdH1Per L) :
    lpPowerIntegral L α (phaseRotate L θ u) = lpPowerIntegral L α u := by
  rw [lpPowerIntegral_def, lpPowerIntegral_def, phaseRotate_def]
  exact intervalIntegral.integral_congr fun x _ ↦ by
    simp only [eval1D_sub, eval1D_add, eval1D_smul]; congr 1
    linear_combination (eval1D u.ofLp.1 x ^ 2 + eval1D u.ofLp.2 x ^ 2) * Real.cos_sq_add_sin_sq θ
private theorem phaseRotate_mem_sectorSet {L α τ : ℝ} [Fact (0 < L)] (θ : ℝ)
    (S : Submodule ℝ (L2Per L)) {u : ProdH1Per L} (hu : u ∈ sectorSet L α τ S) :
    phaseRotate L θ u ∈ sectorSet L α τ S :=
  ⟨by rw [phaseRotate_def]; change (Real.cos θ • u.ofLp.1 - Real.sin θ • u.ofLp.2).val ∈ S
      rw [PeriodicSobolev.val_sub, PeriodicSobolev.val_smul, PeriodicSobolev.val_smul]
      exact S.sub_mem (S.smul_mem _ hu.1) (S.smul_mem _ hu.2.1),
   by rw [phaseRotate_def]; change (Real.sin θ • u.ofLp.1 + Real.cos θ • u.ofLp.2).val ∈ S
      rw [PeriodicSobolev.val_add, PeriodicSobolev.val_smul, PeriodicSobolev.val_smul]
      exact S.add_mem (S.smul_mem _ hu.1) (S.smul_mem _ hu.2.1),
   by rw [lpPowerIntegral_phaseRotate]; exact hu.2.2⟩
/-- Phase rotation preserves the even constraint manifold. -/
theorem phaseRotate_mem_evenConstraintSet {L α τ : ℝ} [Fact (0 < L)] (θ : ℝ)
    {u : ProdH1Per L} (hu : u ∈ evenConstraintSet L α τ) :
    phaseRotate L θ u ∈ evenConstraintSet L α τ := by
  rw [← sectorSet_even] at hu ⊢; exact phaseRotate_mem_sectorSet θ _ hu
/-- Phase rotation preserves the odd constraint manifold. -/
theorem phaseRotate_mem_oddConstraintSet {L α υ : ℝ} [Fact (0 < L)] (θ : ℝ)
    {u : ProdH1Per L} (hu : u ∈ oddConstraintSet L α υ) :
    phaseRotate L θ u ∈ oddConstraintSet L α υ := by
  rw [← sectorSet_odd] at hu ⊢; exact phaseRotate_mem_sectorSet θ _ hu
/-- Multiplying by a unit phase $e^{i\theta}$ preserves solutions of the complex standing-wave
equation. -/
theorem isComplexWaveSolWithMult_phaseRotate {L α ω c₂ : ℝ} (θ : ℝ) {Φ : ℝ → ℂ}
    (hsol : IsComplexWaveSolWithMult L α ω c₂ Φ) :
    IsComplexWaveSolWithMult L α ω c₂ (fun x ↦ Complex.exp (Complex.I * (θ : ℂ)) * Φ x) := by
  have hs := (isComplexWaveSolWithMult_iff L α ω c₂ Φ).1 hsol
  let ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp [ζ]; rw [mul_comm Complex.I (θ : ℂ)]; exact Complex.norm_exp_ofReal_mul_I θ
  rw [isComplexWaveSolWithMult_iff]
  refine ⟨contDiff_const.mul hs.1, fun x ↦ by dsimp only; rw [hs.2.1 x], fun x ↦ ?_⟩
  have hd2 : deriv (deriv (fun t ↦ ζ * Φ t)) x = ζ * deriv (deriv Φ) x := by
    rw [show deriv (fun t ↦ ζ * Φ t) = fun t ↦ ζ * deriv Φ t from
      funext fun t ↦ ((hs.1.differentiable (by norm_num) t).hasDerivAt.const_mul ζ).deriv]
    exact ((((contDiff_succ_iff_deriv.1 hs.1).2.2).differentiable one_ne_zero x
      ).hasDerivAt.const_mul ζ).deriv
  rw [hd2, norm_mul, hζ_norm, one_mul]; linear_combination congrArg (ζ * ·) (hs.2.2 x)
/-- Phase rotation on `ProdH1Per L` preserves solutions of the complex standing-wave equation. -/
theorem isComplexWaveSolWithMult_evalC_phaseRotate {L α ω c₂ : ℝ} [Fact (0 < L)]
    (θ : ℝ) {u : ProdH1Per L} (hsol : IsComplexWaveSolWithMult L α ω c₂ (evalC u)) :
    IsComplexWaveSolWithMult L α ω c₂ (evalC (phaseRotate L θ u)) := by
  rw [show evalC (phaseRotate L θ u) = fun x ↦ Complex.exp (Complex.I * (θ : ℂ)) * evalC u x from
    funext (evalC_phaseRotate θ u)]
  exact isComplexWaveSolWithMult_phaseRotate θ hsol

/-! ### 7. Odd Minimization Problem: Existence, Euler--Lagrange, Repair, and Counterexample -/
/-- Existence of a minimizer on the odd constraint manifold. -/
theorem exists_odd_minimizer {L α ω υ : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) (hυ : 0 < υ) :
    ∃ Ψ ∈ oddConstraintSet L α υ, energyB L ω Ψ = infOddEnergy L α ω υ := by
  obtain ⟨Ψ, hΨ_mem, hΨ_min⟩ := exists_minimizer_of_closed_sector (L := L) (α := α) (ω := ω)
    (τ := υ) hα hω (isClosed_oddL2Submodule L)
    (sectorSet_odd L α υ ▸ oddConstraintSet_nonempty hα hυ)
  exact ⟨Ψ, sectorSet_odd L α υ ▸ hΨ_mem, by rw [infOddEnergy_def, ← sectorSet_odd]; exact hΨ_min⟩
/-- Exact Euler--Lagrange equation and $H^2$ regularity for any odd minimizer. -/
theorem odd_minimizer_euler_lagrange {L α ω υ : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) (hυ : 0 < υ) {Ψ : ProdH1Per L}
    (hmem : Ψ ∈ oddConstraintSet L α υ) (hmin : energyB L ω Ψ = infOddEnergy L α ω υ) :
    let c₂ := 2 * infOddEnergy L α ω υ / υ
    0 < c₂ ∧
    (∃ u₁ u₂ : H2Per L, u₁ ∈ oddSubmodule L 2 ∧ u₂ ∈ oddSubmodule L 2 ∧
      PeriodicSobolev.toLower (by omega) u₁ = Ψ.ofLp.1 ∧
      PeriodicSobolev.toLower (by omega) u₂ = Ψ.ofLp.2) ∧
    IsComplexWaveSolWithMult L α ω c₂ (evalC Ψ) := by
  have hm := (mem_oddConstraintSet_iff L α υ Ψ).1 hmem
  have hcore := minimizer_euler_lagrange_core (L := L) (ω := ω) hα hυ (oddL2Submodule L)
    ⟨(mem_oddL2Submodule_iff _).2 hm.1, (mem_oddL2Submodule_iff _).2 hm.2.1⟩ hm.2.2
    (hmin.symm ▸ (infOddEnergy_scaling hα hω hυ).2)
    (min_le_sector_of_eq_sInf hω.le (by rwa [infOddEnergy_def, ← sectorSet_odd] at hmin))
    (fun u q hq_cont hq_per huS hweak hq_even ↦ by
      obtain ⟨u2, hu2o, hlo, hlap⟩ := exists_H2_odd_of_weak_laplacian_odd
        ((mem_oddL2Submodule_iff _).1 huS)
        ((mem_oddL2Submodule_iff _).1 (mulPotentialCLM_maps_odd hq_cont hq_per hq_even
          (by rw [PeriodicSobolev.toL2_apply]; exact huS)))
        (fun w hw ↦ hweak w ((mem_oddL2Submodule_iff _).2 ((mem_oddSubmodule_iff _).1 hw)))
      exact ⟨u2, (mem_oddL2Submodule_iff _).2 ((mem_oddSubmodule_iff _).1 hu2o), hlo, hlap⟩)
    (fun x ↦ by rw [eval1D_odd_of_isOddL2 hm.1 x, eval1D_odd_of_isOddL2 hm.2.1 x]; ring)
  rw [hmin] at hcore; obtain ⟨hc₂, ⟨u₁, u₂, hu1, hu2, hlo1, hlo2⟩, hsol⟩ := hcore
  exact ⟨hc₂, ⟨u₁, u₂, (mem_oddSubmodule_iff _).2 ((mem_oddL2Submodule_iff _).1 hu1),
    (mem_oddSubmodule_iff _).2 ((mem_oddL2Submodule_iff _).1 hu2), hlo1, hlo2⟩, hsol⟩
/-- Sharp normalized existence and rescaling equivalence for the odd minimization problem. -/
theorem exists_odd_minimizer_normalized {L α ω : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) :
    let υs := (2 * infOddEnergy L α ω 1) ^ ((α + 2) / α)
    0 < υs ∧ 2 * infOddEnergy L α ω υs = υs ∧
    (∃ Ψ ∈ oddConstraintSet L α υs,
      energyB L ω Ψ = infOddEnergy L α ω υs ∧ IsComplexWaveSol L α ω (evalC Ψ)) ∧
    (∀ Ψ ∈ oddConstraintSet L α υs,
      energyB L ω Ψ = infOddEnergy L α ω υs → IsComplexWaveSol L α ω (evalC Ψ)) ∧
    (∀ υ > 0, ∀ Ψ ∈ oddConstraintSet L α υ, energyB L ω Ψ = infOddEnergy L α ω υ →
      let c₂ := 2 * infOddEnergy L α ω υ / υ; let Φ := c₂ ^ (1 / α) • Ψ
      Φ ∈ oddConstraintSet L α υs ∧ energyB L ω Φ = infOddEnergy L α ω υs ∧
      IsComplexWaveSol L α ω (evalC Φ)) :=
  exists_minimizer_normalized_core (L := L) (ω := ω) (C := oddConstraintSet L α)
    (I := infOddEnergy L α ω) hα (oddL2Submodule L) (fun t ↦ (sectorSet_odd L α t).symm)
    (fun _ ht ↦ infOddEnergy_scaling hα hω ht) (fun _ ht ↦ exists_odd_minimizer hα hω ht)
    (fun _ ht _ hm hmin ↦ (odd_minimizer_euler_lagrange hα hω ht hm hmin).2.2)
/-- For any non-normalized constraint level `υ ≠ υ_*`, no odd minimizer solves the unscaled
standing-wave equation with multiplier `1`. -/
theorem prop_2_3_literal_false_of_ne_normalized {L α ω υ : ℝ} [Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) (hυ : 0 < υ)
    (hne : υ ≠ (2 * infOddEnergy L α ω 1) ^ ((α + 2) / α)) {Ψ : ProdH1Per L}
    (hmem : Ψ ∈ oddConstraintSet L α υ) (hmin : energyB L ω Ψ = infOddEnergy L α ω υ) :
    ¬ IsComplexWaveSol L α ω (evalC Ψ) := by
  have hc₂_ne : 2 * infOddEnergy L α ω υ / υ ≠ 1 := by
    rw [ne_eq, (infOddEnergy_scaling hα hω hυ).1,
      normalized_mult_eq_one_iff hα (infOddEnergy_scaling hα hω zero_lt_one).2 hυ]; exact hne
  exact literal_false_of_ne_normalized_core hα hυ ((mem_oddConstraintSet_iff L α υ Ψ).1 hmem).2.2
    hc₂_ne (odd_minimizer_euler_lagrange hα hω hυ hmem hmin).2.2
/-- Explicit counterexample showing that the unnormalized odd minimization problem fails to
produce a solution of the multiplier-`1` standing-wave equation for general `υ > 0`. -/
theorem prop_2_3_literal_counterexample {L α ω : ℝ} [Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) :
    ∃ υ > 0, (∃ Ψ ∈ oddConstraintSet L α υ, energyB L ω Ψ = infOddEnergy L α ω υ) ∧
      ∀ Ψ ∈ oddConstraintSet L α υ, energyB L ω Ψ = infOddEnergy L α ω υ →
        ¬ IsComplexWaveSol L α ω (evalC Ψ) :=
  literal_counterexample_core (infOddEnergy_scaling (L := L) hα hω zero_lt_one).2
    (fun _ ht ↦ exists_odd_minimizer hα hω ht)
    (fun _ ht hne _ hm hmin ↦ prop_2_3_literal_false_of_ne_normalized hα hω ht hne hm hmin)

/-! ### 8. Phase Reduction of Even and Odd Complex Standing Waves to Real Waves -/
private theorem exists_unit_orth (x₁ x₂ : ℝ) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ a * x₁ + b * x₂ = 0 := by
  by_cases h0 : x₁ ^ 2 + x₂ ^ 2 = 0
  · exact ⟨1, 0, by ring, by rw [show x₁ = 0 by nlinarith [sq_nonneg x₁, sq_nonneg x₂]]; ring⟩
  · have hpos : 0 < x₁ ^ 2 + x₂ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    let r := Real.sqrt (x₁ ^ 2 + x₂ ^ 2); have hr : r ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    refine ⟨-x₂ / r, x₁ / r, ?_, by field_simp [hr]; ring⟩
    rw [div_pow, div_pow, ← add_div, neg_sq, Real.sq_sqrt hpos.le, add_comm, div_self h0]
private theorem contDiff_re_im {φ₁ φ₂ : ℝ → ℝ}
    (h : ContDiff ℝ 2 (fun x ↦ (φ₁ x : ℂ) + Complex.I * (φ₂ x : ℂ))) :
    ContDiff ℝ 2 φ₁ ∧ ContDiff ℝ 2 φ₂ :=
  ⟨by convert Complex.reCLM.contDiff.comp h using 1; funext x; simp,
   by convert Complex.imCLM.contDiff.comp h using 1; funext x; simp⟩
private theorem phase_reduction_core {L α ω c₂ : ℝ} (hL : 0 < L) (hα : 0 < α)
    {φ₁ φ₂ : ℝ → ℝ}
    (hsol : IsComplexWaveSolWithMult L α ω c₂ (fun x ↦ (φ₁ x : ℂ) + Complex.I * (φ₂ x : ℂ)))
    {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1)
    (hw0 : a * φ₁ 0 + b * φ₂ 0 = 0) (hw'0 : a * deriv φ₁ 0 + b * deriv φ₂ 0 = 0) :
    ∃ θ₀ : ℝ, ∃ φ : ℝ → ℝ, (∀ x, φ x = b * φ₁ x - a * φ₂ x) ∧
      ContDiff ℝ 2 φ ∧ Function.Periodic φ L ∧
      (∀ x, -(deriv (deriv φ) x) + ω * φ x = c₂ * |φ x| ^ α * φ x) ∧
      (∀ x, (φ₁ x : ℂ) + Complex.I * (φ₂ x : ℂ) =
        Complex.exp (Complex.I * (θ₀ : ℂ)) * (φ x : ℂ)) := by
  have hs := (isComplexWaveSolWithMult_iff L α ω c₂ _).1 hsol
  obtain ⟨h1_c2, h2_c2⟩ := contDiff_re_im hs.1
  have h1_per : Function.Periodic φ₁ L := fun x ↦ by simpa using congrArg Complex.re (hs.2.1 x)
  have h2_per : Function.Periodic φ₂ L := fun x ↦ by simpa using congrArg Complex.im (hs.2.1 x)
  have hode_real (x : ℝ) :
      -(deriv (deriv φ₁) x) + ω * φ₁ x = c₂ * (φ₁ x ^ 2 + φ₂ x ^ 2) ^ (α / 2) * φ₁ x ∧
      -(deriv (deriv φ₂) x) + ω * φ₂ x = c₂ * (φ₁ x ^ 2 + φ₂ x ^ 2) ^ (α / 2) * φ₂ x := by
    have h := hs.2.2 x
    rw [deriv_deriv_ofReal_add_I_mul h1_c2 h2_c2 x, norm_rpow_ofReal_add_I_mul] at h
    exact ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩
  let w : ℝ → ℝ := fun x ↦ a * φ₁ x + b * φ₂ x
  have hw_c2 : ContDiff ℝ 2 w := (contDiff_const.mul h1_c2).add (contDiff_const.mul h2_c2)
  have hw_d := deriv_deriv_linear_comb h1_c2 h2_c2 a b
  let q : ℝ → ℝ := fun x ↦ ω - c₂ * (φ₁ x ^ 2 + φ₂ x ^ 2) ^ (α / 2)
  have hq_per : Function.Periodic q L := fun x ↦ by dsimp [q]; rw [h1_per x, h2_per x]
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    (continuous_const.sub (continuous_const.mul
      (((h1_c2.continuous.pow 2).add (h2_c2.continuous.pow 2)).rpow_const (p := α / 2)
        fun _ ↦ Or.inr (by linarith)))).continuousOn
  have hw_zero : ∀ x, w x = 0 := secondOrder_ode_unique_zero (hw_c2.differentiable (by norm_num))
    (((contDiff_succ_iff_deriv.1 hw_c2).2.2).differentiable one_ne_zero) (le_max_right M₀ 0)
    (fun x ↦ by
      obtain ⟨y, hy, hxy⟩ := hq_per.exists_mem_Ico₀ hL x
      have hq_bd : |q x| ≤ max M₀ 0 := by
        rw [hxy, ← Real.norm_eq_abs]; exact (hM₀ y ⟨hy.1, hy.2.le⟩).trans (le_max_left M₀ 0)
      rw [show deriv (deriv w) x = q x * w x by
          rw [hw_d.2 x]; dsimp [q, w]
          linear_combination -a * (hode_real x).1 - b * (hode_real x).2, abs_mul]
      exact mul_le_mul_of_nonneg_right hq_bd (abs_nonneg _))
    hw0 (by rw [hw_d.1 0]; exact hw'0)
  let φ : ℝ → ℝ := fun x ↦ b * φ₁ x + (-a) * φ₂ x
  have hφ1_eq (x : ℝ) : φ₁ x = b * φ x := by
    dsimp [φ]; linear_combination -φ₁ x * hab + a * hw_zero x
  have hφ2_eq (x : ℝ) : φ₂ x = -a * φ x := by
    dsimp [φ]; linear_combination -φ₂ x * hab + b * hw_zero x
  let z : ℂ := (b : ℂ) + Complex.I * ((-a : ℝ) : ℂ)
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by dsimp [z]; rw [norm_sq_ofReal_add_I_mul]; linarith
    nlinarith [norm_nonneg z]
  have hexp : Complex.exp (Complex.I * (Complex.arg z : ℂ)) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz_norm, Complex.ofReal_one, one_mul, mul_comm (Complex.arg z : ℂ) Complex.I] at h
  refine ⟨Complex.arg z, φ, fun x ↦ by dsimp [φ]; ring,
    (contDiff_const.mul h1_c2).add (contDiff_const.mul h2_c2),
    fun x ↦ by dsimp [φ]; rw [h1_per x, h2_per x], fun x ↦ ?_,
    fun x ↦ by rw [hexp, hφ1_eq x, hφ2_eq x]; dsimp [z]; push_cast; ring⟩
  rw [(deriv_deriv_linear_comb h1_c2 h2_c2 b (-a)).2 x,
    ← show (φ₁ x ^ 2 + φ₂ x ^ 2) ^ (α / 2) = |φ x| ^ α by
      rw [show φ₁ x ^ 2 + φ₂ x ^ 2 = φ x ^ 2 by
        rw [hφ1_eq x, hφ2_eq x]; linear_combination φ x ^ 2 * hab, sq_rpow_half_eq_abs_rpow]]
  dsimp [φ]; linear_combination b * (hode_real x).1 - a * (hode_real x).2
/-- Phase reduction for even complex periodic standing waves: every even $C^2$ $L$-periodic
solution of $-\Phi'' + \omega\Phi = c_2|\Phi|^\alpha\Phi$ is a constant phase multiple of a real
even $L$-periodic solution. -/
theorem even_complex_wave_phase_reduction {L α ω c₂ : ℝ} (hL : 0 < L) (hα : 0 < α)
    {φ₁ φ₂ : ℝ → ℝ}
    (h1_even : ∀ x, φ₁ (-x) = φ₁ x) (h2_even : ∀ x, φ₂ (-x) = φ₂ x)
    (hsol : IsComplexWaveSolWithMult L α ω c₂ (fun x ↦ (φ₁ x : ℂ) + Complex.I * (φ₂ x : ℂ))) :
    ∃ θ₀ : ℝ, ∃ φ : ℝ → ℝ,
      ContDiff ℝ 2 φ ∧ Function.Periodic φ L ∧ (∀ x, φ (-x) = φ x) ∧
      (∀ x, -(deriv (deriv φ) x) + ω * φ x = c₂ * |φ x| ^ α * φ x) ∧
      (∀ x, (φ₁ x : ℂ) + Complex.I * (φ₂ x : ℂ) =
        Complex.exp (Complex.I * (θ₀ : ℂ)) * (φ x : ℂ)) := by
  obtain ⟨h1_c2, h2_c2⟩ := contDiff_re_im ((isComplexWaveSolWithMult_iff L α ω c₂ _).1 hsol).1
  have hderiv_even_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f) (he : ∀ x, f (-x) = f x) :
      deriv f 0 = 0 := by
    have h1 : HasDerivAt (fun s ↦ f (-s)) (-deriv f 0) 0 := by
      simpa [Function.comp_def] using
        (by simpa using (hf 0).hasDerivAt : HasDerivAt f (deriv f 0) (-0)).comp 0 (hasDerivAt_neg 0)
    rw [show (fun s ↦ f (-s)) = f from funext he] at h1; linarith [h1.deriv]
  obtain ⟨a, b, hab, hw0⟩ := exists_unit_orth (φ₁ 0) (φ₂ 0)
  obtain ⟨θ₀, φ, hφ_eq, hφ_c2, hφ_per, hφ_ode, hrepr⟩ := phase_reduction_core hL hα hsol hab hw0
    (by rw [hderiv_even_zero (h1_c2.differentiable (by norm_num)) h1_even,
      hderiv_even_zero (h2_c2.differentiable (by norm_num)) h2_even]; ring)
  exact ⟨θ₀, φ, hφ_c2, hφ_per, fun x ↦ by rw [hφ_eq, hφ_eq, h1_even x, h2_even x], hφ_ode, hrepr⟩
/-- Phase reduction for odd complex periodic standing waves: every odd $C^2$ $L$-periodic
solution of $-\Phi'' + \omega\Phi = c_2|\Phi|^\alpha\Phi$ is a constant phase multiple of a real
odd $L$-periodic solution. -/
theorem odd_complex_wave_phase_reduction {L α ω c₂ : ℝ} (hL : 0 < L) (hα : 0 < α)
    {φ₁ φ₂ : ℝ → ℝ}
    (h1_odd : ∀ x, φ₁ (-x) = -φ₁ x) (h2_odd : ∀ x, φ₂ (-x) = -φ₂ x)
    (hsol : IsComplexWaveSolWithMult L α ω c₂ (fun x ↦ (φ₁ x : ℂ) + Complex.I * (φ₂ x : ℂ))) :
    ∃ θ₀ : ℝ, ∃ φ : ℝ → ℝ,
      ContDiff ℝ 2 φ ∧ Function.Periodic φ L ∧ (∀ x, φ (-x) = -φ x) ∧
      (∀ x, -(deriv (deriv φ) x) + ω * φ x = c₂ * |φ x| ^ α * φ x) ∧
      (∀ x, (φ₁ x : ℂ) + Complex.I * (φ₂ x : ℂ) =
        Complex.exp (Complex.I * (θ₀ : ℂ)) * (φ x : ℂ)) := by
  have h0_1 : φ₁ 0 = 0 := by have h := h1_odd 0; rw [neg_zero] at h; linarith
  have h0_2 : φ₂ 0 = 0 := by have h := h2_odd 0; rw [neg_zero] at h; linarith
  obtain ⟨a, b, hab, hw'0⟩ := exists_unit_orth (deriv φ₁ 0) (deriv φ₂ 0)
  obtain ⟨θ₀, φ, hφ_eq, hφ_c2, hφ_per, hφ_ode, hrepr⟩ :=
    phase_reduction_core hL hα hsol hab (by rw [h0_1, h0_2]; ring) hw'0
  exact ⟨θ₀, φ, hφ_c2, hφ_per, fun x ↦ by rw [hφ_eq, hφ_eq, h1_odd x, h2_odd x]; ring,
    hφ_ode, hrepr⟩

/-! ### 9. Conserved Functionals and Second-Variation Nonnegativity -/
/-- Conserved energy $E(u) = \frac{1}{2}\int_0^L (|u_x|^2 - \frac{2}{\alpha+2}|u|^{\alpha+2})dx$. -/
def energyE (L α : ℝ) (u : ProdH1Per L) : ℝ :=
  (1 / 2 : ℝ) * (periodicGradEnergy 1 L u.ofLp.1 + periodicGradEnergy 1 L u.ofLp.2) -
    (1 / (α + 2)) * lpPowerIntegral L α u
/-- Definitional unfolding of `energyE`. -/
theorem energyE_def (L α : ℝ) (u : ProdH1Per L) :
    energyE L α u = (1 / 2 : ℝ) * (periodicGradEnergy 1 L u.ofLp.1 +
      periodicGradEnergy 1 L u.ofLp.2) - (1 / (α + 2)) * lpPowerIntegral L α u := by rfl
/-- Conserved mass functional $F(u) = \frac{1}{2}\int_0^L |u|^2\,dx$. -/
def massF (L : ℝ) (u : ProdH1Per L) : ℝ := (1 / 2 : ℝ) * (‖u.ofLp.1.val‖ ^ 2 + ‖u.ofLp.2.val‖ ^ 2)
/-- Definitional unfolding of `massF`. -/
theorem massF_def (L : ℝ) (u : ProdH1Per L) :
    massF L u = (1 / 2 : ℝ) * (‖u.ofLp.1.val‖ ^ 2 + ‖u.ofLp.2.val‖ ^ 2) := by rfl
/-- Action functional $G(u) = E(u) + \omega F(u)$. -/
def actionG (L α ω : ℝ) (u : ProdH1Per L) : ℝ := energyE L α u + ω * massF L u
/-- Definitional unfolding of `actionG`. -/
theorem actionG_def (L α ω : ℝ) (u : ProdH1Per L) :
    actionG L α ω u = energyE L α u + ω * massF L u := by rfl
/-- Relation between the action functional `actionG`, `energyB`, and `lpPowerIntegral`. -/
theorem actionG_eq_energyB_sub (L α ω : ℝ) (u : ProdH1Per L) :
    actionG L α ω u = energyB L ω u - (1 / (α + 2)) * lpPowerIntegral L α u := by
  rw [actionG_def, energyE_def, massF_def, energyB_def]; ring
private theorem periodic_deriv {f : ℝ → ℝ} {L : ℝ} (hper : Function.Periodic f L) :
    Function.Periodic (deriv f) L := fun x ↦ by
  have h : deriv (fun t ↦ f (t + L)) x = deriv f (x + L) := by
    simpa using deriv_comp_add_const f L x
  rw [show (fun t ↦ f (t + L)) = f from funext hper] at h; exact h.symm
/-- Negative direction for $\mathcal{L}_1$: $\langle \mathcal{L}_1 \varphi, \varphi \rangle
= -\alpha \tau < 0$ for any nontrivial periodic standing-wave solution $\varphi$. -/
theorem hillForm1_self_neg {L α ω τ : ℝ} [hL : Fact (0 < L)] (hα : 0 < α) (hτ : 0 < τ)
    {φ : ℝ → ℝ} (hsol : IsPeriodicWaveSol L α ω φ)
    (hnorm : ∫ x in (0 : ℝ)..L, |φ x| ^ (α + 2) = τ) :
    let h := (isPeriodicWaveSol_iff L α ω φ).1 hsol
    let u := ofContDiffPeriodicH1 φ (h.1.of_le one_le_two) h.2.1
    hillForm1 L α ω hα φ h.1.continuous h.2.1 u u = -α * τ ∧
      hillForm1 L α ω hα φ h.1.continuous h.2.1 u u < 0 := by
  have h := (isPeriodicWaveSol_iff L α ω φ).1 hsol; have hper := h.2.1
  have hper2 : Function.Periodic (fun x ↦ -deriv (deriv φ) x) L := fun x ↦ by
    dsimp only; rw [periodic_deriv (periodic_deriv hper) x]
  let u2 := ofContDiffPeriodicH2 φ h.1 hper
  let u := ofContDiffPeriodicH1 φ (h.1.of_le one_le_two) hper
  have hlo : PeriodicSobolev.toLower (by omega) u2 = u := toLower_ofContDiffPeriodicH2 φ h.1 hper
  have hlap_inner :
      ⟪-PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 u2), PeriodicSobolev.toL2 u⟫_ℝ =
        ∫ x in (0 : ℝ)..L, -(deriv (deriv φ) x) * φ x := by
    rw [L2.inner_def, integral_congr_ae (by
        filter_upwards [neg_periodicLaplacianL_ofContDiffPeriodicH2_ae_eq φ h.1 hper,
          evalTorus_ae_eq u] with z h1 h2
        rw [h1, PeriodicSobolev.toL2_apply, h2, RCLike.inner_apply, conj_trivial]; ring :
        _ =ᵐ[periodicBoxMeasure 1 L]
          fun z ↦ liftPeriodicToTorus L (fun x ↦ -deriv (deriv φ) x) hper2 z * evalTorus u z),
      integral_periodicBoxMeasure_eq_intervalIntegral hL.out]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [liftPeriodicToTorus_toTorus1 hL.out.ne', ← eval1D_eq_evalTorus,
        eval1D_ofContDiffPeriodicH1]
  have heq : hillForm1 L α ω hα φ h.1.continuous hper u u = -α * τ := by
    rw [hillForm1_apply, ← hlo, ← inner_neg_periodicLaplacianL_eq_periodicGradInner, hlo,
      hlap_inner, inner_mulPotentialCLM_eq_intervalIntegral]
    dsimp only [u]; simp_rw [eval1D_ofContDiffPeriodicH1]
    rw [← intervalIntegral.integral_add
        (f := fun x ↦ -deriv (deriv φ) x * φ x) (g := fun x ↦ potential1 α ω φ x * φ x * φ x)
        (((((contDiff_succ_iff_deriv.1 h.1).2.2).continuous_deriv le_rfl).neg.mul
          h.1.continuous).intervalIntegrable 0 L)
        ((((continuous_potential1 hα h.1.continuous).mul h.1.continuous).mul
          h.1.continuous).intervalIntegrable 0 L),
      ← hnorm, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hpow : |φ x| ^ (α + 2) = |φ x| ^ α * (φ x) ^ 2 := by
      rw [← sq_abs (φ x)]
      rcases eq_or_lt_of_le (abs_nonneg (φ x)) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith : α + 2 ≠ 0), Real.zero_rpow hα.ne', zero_mul]
      · rw [Real.rpow_add hpos, Real.rpow_two]
    rw [potential1_apply, hpow]; linear_combination φ x * h.2.2 x
  exact ⟨heq, by rw [heq]; nlinarith⟩
private theorem nonneg_second_deriv_of_local_min {h h' : ℝ → ℝ} {d₂ δ : ℝ} (hδ : 0 < δ)
    (hmin : IsLocalMin h 0) (hh' : ∀ t ∈ Icc (-δ) δ, HasDerivAt h (h' t) t)
    (hh'0 : h' 0 = 0) (hh'' : HasDerivAt h' d₂ 0) : 0 ≤ d₂ := by
  by_contra hlt; push Not at hlt
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhdsWithin_iff.1
    ((hasDerivAt_iff_tendsto_slope.1 hh'').eventually (Iio_mem_nhds hlt))
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhds_iff.1 hmin
  let t₀ := min (min r₁ r₂) δ / 2; have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
  have ht₀_le : t₀ ≤ δ := by dsimp [t₀]; linarith [min_le_right (min r₁ r₂) δ]
  have hlt_h := (strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 t₀)
    (fun s hs ↦ (hh' s ⟨by linarith [hs.1], hs.2.trans ht₀_le⟩).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hh' s ⟨by linarith [(interior_Icc (a := (0 : ℝ)) (b := t₀) ▸ hs).1],
      (interior_Icc (a := (0 : ℝ)) (b := t₀) ▸ hs).2.le.trans ht₀_le⟩).hasDerivWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      have hneg : slope h' 0 s < 0 := hr₁ ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
        have hs2 := hs.2; dsimp only [t₀] at hs2
        linarith [min_le_left (min r₁ r₂) δ, min_le_left r₁ r₂], hs.1.ne'⟩
      rwa [slope_def_field, hh'0, sub_zero, sub_zero, div_lt_iff₀ hs.1, zero_mul] at hneg))
    (left_mem_Icc.2 ht₀_pos.le) (right_mem_Icc.2 ht₀_pos.le) ht₀_pos
  have hle_h : h 0 ≤ h t₀ := hr₂ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    dsimp only [t₀]; linarith [min_le_left (min r₁ r₂) δ, min_le_right r₁ r₂])
  linarith
private theorem hasDerivAt_abs_rpow_mul_self {α : ℝ} (hα : 0 < α) (s : ℝ) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ α * y) ((α + 1) * |s| ^ α) s := by
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · have hd : HasDerivAt (fun y ↦ -((-y) ^ (α + 1))) ((α + 1) * (-s) ^ α) s := by
      convert ((Real.hasDerivAt_rpow_const (p := α + 1)
        (Or.inl (neg_pos.2 hneg).ne')).comp s (hasDerivAt_neg s)).neg using 1
      · rfl
      · rw [add_sub_cancel_right]; ring
    rw [abs_of_neg hneg]
    exact hd.congr_of_eventuallyEq (Filter.Eventually.mono (Iio_mem_nhds hneg) fun y hy ↦ by
      dsimp only; rw [abs_of_neg hy, Real.rpow_add (neg_pos.2 hy), Real.rpow_one]; ring)
  · rw [abs_zero, Real.zero_rpow hα.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have htend : Tendsto (fun t : ℝ ↦ |t| ^ α) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hα.ne'] using
        (((Real.continuous_rpow_const hα.le).comp continuous_abs).tendsto 0).mono_left
          nhdsWithin_le_nhds
    exact htend.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦ by
      simp only [zero_add, abs_zero, Real.zero_rpow hα.ne', zero_mul, sub_zero, smul_eq_mul]
      rw [inv_mul_eq_div, mul_div_cancel_right₀ _ ht])
  · rw [abs_of_pos hpos]
    have hd : HasDerivAt (fun y ↦ y ^ (α + 1)) ((α + 1) * s ^ α) s := by
      simpa only [add_sub_cancel_right] using
        Real.hasDerivAt_rpow_const (x := s) (p := α + 1) (Or.inl hpos.ne')
    exact hd.congr_of_eventuallyEq (Filter.Eventually.mono (Ioi_mem_nhds hpos) fun y hy ↦ by
      dsimp only; rw [abs_of_pos hy, Real.rpow_add hy, Real.rpow_one])
private theorem second_variation_of_sector {L α ω τ : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hτ : 0 < τ) (S : Submodule ℝ (L2Per L))
    {Φ : ProdH1Per L} (hΦS : Φ.ofLp.1.val ∈ S ∧ Φ.ofLp.2.val ∈ S)
    (hΦτ : lpPowerIntegral L α Φ = τ) (hnorm : 2 * energyB L ω Φ = τ)
    (hmin : ∀ u ∈ sectorSet L α τ S, energyB L ω Φ ≤ energyB L ω u)
    (v : ProdH1Per L) (hvS : v.ofLp.1.val ∈ S ∧ v.ofLp.2.val ∈ S)
    (hJ'0 : lineJ' L α Φ v 0 = 0) {J''0 : ℝ} (hJ'' : HasDerivAt (lineJ' L α Φ v) J''0 0) :
    0 ≤ 2 * energyB L ω v - (1 / (α + 2)) * J''0 := by
  let B : ℝ → ℝ := fun t ↦ energyB L ω (Φ + t • v)
  let J : ℝ → ℝ := fun t ↦ lpPowerIntegral L α (Φ + t • v)
  have hI0 : ∫ x in (0 : ℝ)..L, ((eval1D Φ.ofLp.1 x) ^ 2 + (eval1D Φ.ofLp.2 x) ^ 2) ^ (α / 2) *
      (eval1D Φ.ofLp.1 x * eval1D v.ofLp.1 x + eval1D Φ.ofLp.2 x * eval1D v.ofLp.2 x) = 0 := by
    dsimp only [lineJ'] at hJ'0; simp only [zero_mul, add_zero] at hJ'0
    exact (mul_eq_zero.1 hJ'0).resolve_left (by linarith)
  have hdB0 := minimizer_first_variation_of_sector hα hτ S hΦS hΦτ hmin v hvS
  rw [hI0, mul_zero] at hdB0
  let B' : ℝ → ℝ := fun t ↦ 2 * energyB L ω v * t; let J' := lineJ' L α Φ v
  have hB_eq (t : ℝ) : B t = energyB L ω Φ + t ^ 2 * energyB L ω v := by
    dsimp only [B]; rw [energyB_add_smul, hdB0]; ring
  have hB_deriv (t : ℝ) : HasDerivAt B (B' t) t := by
    rw [show B = fun s ↦ energyB L ω Φ + s ^ 2 * energyB L ω v from funext hB_eq]
    convert (hasDerivAt_const t (energyB L ω Φ)).fun_add
      ((hasDerivAt_pow 2 t).mul_const (energyB L ω v)) using 1; dsimp only [B']; ring
  have hJ_deriv (t : ℝ) : HasDerivAt J (J' t) t := hasDerivAt_lpPowerIntegral_line hα Φ v t
  have hJ0 : J 0 = τ := by simp [J, hΦτ]
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhds_iff.1
    ((hJ_deriv 0).continuousAt.eventually (Ioi_mem_nhds (hJ0.symm ▸ hτ)))
  let h : ℝ → ℝ := fun t ↦ τ ^ (2 / (α + 2)) * (J t ^ (-(2 / (α + 2))) * B t)
  let h' : ℝ → ℝ := fun t ↦ τ ^ (2 / (α + 2)) * J t ^ (-(2 / (α + 2))) *
    (B' t - (2 / (α + 2)) * (B t / J t) * J' t)
  refine nonneg_second_deriv_of_local_min (h := h) (h' := h') (half_pos hδ₀_pos)
    (isLocalMin_normalized_energy hα hτ S hΦS hΦτ hmin hvS) (fun t ht ↦ ?_)
    (by dsimp only [h', B', J']; simp [hJ'0]) ?_
  · have hJt : 0 < J t := hδ₀ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith [abs_le.2 ht])
    have hrpow : HasDerivAt (fun s ↦ J s ^ (-(2 / (α + 2))))
        ((-(2 / (α + 2))) * J t ^ (-(2 / (α + 2)) - 1) * J' t) t := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (p := -(2 / (α + 2))) (Or.inl hJt.ne')).comp t (hJ_deriv t)
    convert (hrpow.fun_mul (hB_deriv t)).const_mul (τ ^ (2 / (α + 2))) using 1
    dsimp only [h']
    rw [show J t ^ (-(2 / (α + 2)) - 1) = J t ^ (-(2 / (α + 2))) / J t by
      rw [sub_eq_add_neg, Real.rpow_add hJt, Real.rpow_neg_one, ← div_eq_mul_inv]]; ring
  · have hf1 : HasDerivAt (fun t ↦ τ ^ (2 / (α + 2)) * J t ^ (-(2 / (α + 2))))
        (τ ^ (2 / (α + 2)) * ((-(2 / (α + 2))) * τ ^ (-(2 / (α + 2)) - 1) * J' 0)) 0 := by
      simpa only [Function.comp_def, hJ0] using ((Real.hasDerivAt_rpow_const (p := -(2 / (α + 2)))
        (Or.inl (hJ0.symm ▸ hτ.ne'))).comp 0 (hJ_deriv 0)).const_mul (τ ^ (2 / (α + 2)))
    convert hf1.fun_mul ((by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * energyB L ω v) :
      HasDerivAt B' (2 * energyB L ω v) 0).fun_sub ((((hB_deriv 0).fun_div (hJ_deriv 0)
        (hJ0.symm ▸ hτ.ne')).const_mul (2 / (α + 2))).fun_mul hJ'')) using 1
    rw [hJ0, show J' 0 = 0 from hJ'0, show B 0 = energyB L ω Φ by rw [hB_eq 0]; ring,
      show B' 0 = 0 by dsimp only [B']; ring,
      show τ ^ (2 / (α + 2)) * τ ^ (-(2 / (α + 2))) = 1 by
        rw [← Real.rpow_add hτ, add_neg_cancel, Real.rpow_zero]]
    simp only [mul_zero, zero_mul, sub_zero, zero_div, one_mul]
    field_simp [(by linarith : α + 2 ≠ 0), hτ.ne']
    rw [show 2 * J''0 * energyB L ω Φ = J''0 * (2 * energyB L ω Φ) by ring, hnorm]; ring
private theorem two_mul_energyB_single {L ω : ℝ} [hL : Fact (0 < L)] (v : H1Per L) :
    2 * energyB L ω (WithLp.toLp 2 (v, (0 : H1Per L))) =
      periodicGradInner 1 L v v + ω * ∫ x in (0 : ℝ)..L, eval1D v x * eval1D v x ∧
    2 * energyB L ω (WithLp.toLp 2 ((0 : H1Per L), v)) =
      periodicGradInner 1 L v v + ω * ∫ x in (0 : ℝ)..L, eval1D v x * eval1D v x := by
  have hgrad_self : periodicGradInner 1 L v v = periodicGradEnergy 1 L v := by
    rw [periodicGradInner_def, periodicGradEnergy_def]; exact tsum_congr fun k ↦ by ring
  have hgrad0 : periodicGradEnergy 1 L (0 : H1Per L) = 0 := by
    rw [periodicGradEnergy_def]; refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out,
      torusSinCoeff_zero_periodic hL.out]; ring
  have hnorm_v : ‖v.val‖ ^ 2 = ∫ x in (0 : ℝ)..L, eval1D v x * eval1D v x := by
    simpa only [PeriodicSobolev.toL2_apply, real_inner_self_eq_norm_sq] using
      inner_toL2_eq_intervalIntegral v v
  constructor <;> (rw [energyB_def]; simp only [hgrad0,
    PeriodicSobolev.val_zero, norm_zero, zero_pow two_ne_zero, hgrad_self, hnorm_v]; ring)
private theorem hillForm_sub_eq_of_potential {L ω c : ℝ} [Fact (0 < L)]
    {q : ℝ → ℝ} (hq_cont : Continuous q) (hq_per : Function.Periodic q L)
    (p : ℝ → ℝ) (hp_cont : Continuous p) (v : H1Per L)
    (heq : ∀ x, q x * eval1D v x * eval1D v x = ω * (eval1D v x * eval1D v x) - p x)
    (hB : 2 * c = periodicGradInner 1 L v v + ω * ∫ x in (0 : ℝ)..L, eval1D v x * eval1D v x) :
    periodicGradInner 1 L v v +
        ⟪mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 v), PeriodicSobolev.toL2 v⟫_ℝ =
      2 * c - ∫ x in (0 : ℝ)..L, p x := by
  rw [inner_mulPotentialCLM_eq_intervalIntegral, hB, add_sub_assoc]; congr 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (f := fun x ↦ ω * (eval1D v x * eval1D v x)) (g := p)
    ((continuous_const.mul ((continuous_eval1D v).mul
      (continuous_eval1D v))).intervalIntegrable 0 L)
    (hp_cont.intervalIntegrable 0 L)]
  exact intervalIntegral.integral_congr fun x _ ↦ heq x
private theorem real_minimizer_second_variation_sector {L α ω τ : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hτ : 0 < τ) (S : Submodule ℝ (L2Per L))
    {u : H1Per L} (huS : u.val ∈ S)
    (hΦτ : lpPowerIntegral L α (WithLp.toLp 2 (u, (0 : H1Per L))) = τ)
    (hnorm : 2 * energyB L ω (WithLp.toLp 2 (u, (0 : H1Per L))) = τ)
    (hmin : ∀ w ∈ sectorSet L α τ S,
      energyB L ω (WithLp.toLp 2 (u, (0 : H1Per L))) ≤ energyB L ω w) :
    (∀ v : H1Per L, v.val ∈ S →
      (∫ x in (0 : ℝ)..L, |eval1D u x| ^ α * eval1D u x * eval1D v x) = 0 →
      0 ≤ hillForm1 L α ω hα (eval1D u) (continuous_eval1D u)
        (eval1D_periodic hL.out.ne' u) v v) ∧
    (∀ v : H1Per L, v.val ∈ S →
      0 ≤ hillForm2 L α ω hα (eval1D u) (continuous_eval1D u)
        (eval1D_periodic hL.out.ne' u) v v) := by
  let Φ : ProdH1Per L := WithLp.toLp 2 (u, 0); have hα2 : α + 2 ≠ 0 := by linarith
  have h0S : (0 : H1Per L).val ∈ S := by rw [PeriodicSobolev.val_zero]; exact S.zero_mem
  constructor
  · intro v hvS horth; let V : ProdH1Per L := WithLp.toLp 2 (v, 0)
    have hJ'_eq : lineJ' L α Φ V = fun t : ℝ ↦ (α + 2) * ∫ x in (0 : ℝ)..L,
        |eval1D u x + t * eval1D v x| ^ α * (eval1D u x + t * eval1D v x) * eval1D v x := by
      funext t; dsimp only [lineJ', Φ, V]; congr 1
      exact intervalIntegral.integral_congr fun x _ ↦ by
        simp only [eval1D_zero, mul_zero, add_zero, zero_pow two_ne_zero,
          sq_rpow_half_eq_abs_rpow, mul_assoc]
    have hc_lin : Continuous fun p : ℝ × ℝ ↦ eval1D u p.2 + p.1 * eval1D v p.2 :=
      ((continuous_eval1D u).comp continuous_snd).add
        (continuous_fst.mul ((continuous_eval1D v).comp continuous_snd))
    have hsec := second_variation_of_sector hα hτ S ⟨huS, h0S⟩ hΦτ hnorm hmin V ⟨hvS, h0S⟩
      (by rw [hJ'_eq]; simp [horth]) (by
        rw [hJ'_eq]
        simpa only [zero_mul, add_zero] using (hasDerivAt_intervalIntegral_of_continuousOn_deriv
          (t₀ := 0) (δ := 1) hL.out zero_lt_one
          (g := fun t x ↦ |eval1D u x + t * eval1D v x| ^ α *
            (eval1D u x + t * eval1D v x) * eval1D v x)
          (g' := fun t x ↦ (α + 1) * |eval1D u x + t * eval1D v x| ^ α * eval1D v x ^ 2)
          (fun t _ ↦ (((hc_lin.abs.rpow_const fun _ ↦ Or.inr hα.le).mul hc_lin).mul
            ((continuous_eval1D v).comp continuous_snd)).comp
              (continuous_const.prodMk continuous_id))
          (((continuous_const.mul (hc_lin.abs.rpow_const fun _ ↦ Or.inr hα.le)).mul
            (((continuous_eval1D v).comp continuous_snd).pow 2)).continuousOn)
          (fun t _ x _ ↦ by
            have hlin : HasDerivAt (fun s : ℝ ↦ eval1D u x + s * eval1D v x) (eval1D v x) t := by
              simpa using (hasDerivAt_const t (eval1D u x)).fun_add
                ((hasDerivAt_id t).mul_const (eval1D v x))
            convert ((hasDerivAt_abs_rpow_mul_self hα (eval1D u x + t * eval1D v x)).comp t
              hlin).mul_const (eval1D v x) using 1
            · funext s; rfl
            · ring)).const_mul (α + 2))
    rw [← mul_assoc, one_div_mul_cancel hα2, one_mul] at hsec
    rwa [hillForm1_apply, hillForm_sub_eq_of_potential _ _
      (fun x ↦ (α + 1) * |eval1D u x| ^ α * eval1D v x ^ 2)
      ((continuous_const.mul ((continuous_eval1D u).abs.rpow_const fun _ ↦ Or.inr hα.le)).mul
        ((continuous_eval1D v).pow 2)) v
      (fun x ↦ by rw [potential1_apply]; ring) (two_mul_energyB_single (ω := ω) v).1]
  · intro v hvS; let V : ProdH1Per L := WithLp.toLp 2 (0, v)
    let K : ℝ → ℝ := fun t ↦ (α + 2) * ∫ x in (0 : ℝ)..L,
      ((eval1D u x) ^ 2 + (t * eval1D v x) ^ 2) ^ (α / 2) * eval1D v x ^ 2
    have hJ'_eq : lineJ' L α Φ V = fun t : ℝ ↦ t * K t := by
      funext t; dsimp only [lineJ', K, Φ, V]; rw [mul_left_comm]; congr 1
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        simp only [eval1D_zero, mul_zero, add_zero, zero_add]; ring
    have hK_cont : Continuous K := continuous_const.mul (contDiff_zero.1 ((contDiff_zero.2
      ((((((continuous_eval1D u).comp continuous_snd).pow 2).add
        ((continuous_fst.mul ((continuous_eval1D v).comp continuous_snd)).pow 2)).rpow_const
        (p := α / 2) fun _ ↦ Or.inr (by linarith)).mul
        (((continuous_eval1D v).comp continuous_snd).pow 2))).parametric_intervalIntegral
      (μ := volume) (a := 0) (b := L)))
    have hJ'' : HasDerivAt (lineJ' L α Φ V) (K 0) 0 := by
      rw [hJ'_eq, hasDerivAt_iff_tendsto_slope]
      exact (hK_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦ by
          simp only [slope_def_field, zero_mul, sub_zero]; rw [mul_div_cancel_left₀ _ ht])
    have hsec := second_variation_of_sector hα hτ S ⟨huS, h0S⟩ hΦτ hnorm hmin V
      ⟨h0S, hvS⟩ (by rw [hJ'_eq]; exact zero_mul _) hJ''
    dsimp only [K] at hsec; rw [← mul_assoc, one_div_mul_cancel hα2, one_mul] at hsec
    rwa [hillForm2_apply, hillForm_sub_eq_of_potential _ _
      (fun x ↦ ((eval1D u x) ^ 2 + (0 * eval1D v x) ^ 2) ^ (α / 2) * eval1D v x ^ 2)
      (((((continuous_eval1D u).pow 2).add ((continuous_const.mul
        (continuous_eval1D v)).pow 2)).rpow_const fun _ ↦ Or.inr (by linarith)).mul
        ((continuous_eval1D v).pow 2)) v
      (fun x ↦ by
        rw [potential2_apply, zero_mul, zero_pow two_ne_zero, add_zero, sq_rpow_half_eq_abs_rpow]
        ring) (two_mul_energyB_single (ω := ω) v).2]
/-- Second-variation nonnegativity for a real normalized even minimizer: $\mathcal{L}_1$ is
nonnegative on the even tangent hyperplane orthogonal to $|\varphi|^\alpha \varphi$, and
$\mathcal{L}_2$ is nonnegative on the entire even subspace. -/
theorem even_minimizer_second_variation {L α ω τ : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) (hτ : 0 < τ)
    {u : H1Per L} (hmem : WithLp.toLp 2 (u, (0 : H1Per L)) ∈ evenConstraintSet L α τ)
    (hmin : energyB L ω (WithLp.toLp 2 (u, (0 : H1Per L))) = infEvenEnergy L α ω τ)
    (hnorm : 2 * infEvenEnergy L α ω τ = τ) :
    (∀ v : H1Per L, IsEvenL2 v.val →
      (∫ x in (0 : ℝ)..L, |eval1D u x| ^ α * eval1D u x * eval1D v x) = 0 →
      0 ≤ hillForm1 L α ω hα (eval1D u) (continuous_eval1D u)
        (eval1D_periodic hL.out.ne' u) v v) ∧
    (∀ v : H1Per L, IsEvenL2 v.val →
      0 ≤ hillForm2 L α ω hα (eval1D u) (continuous_eval1D u)
        (eval1D_periodic hL.out.ne' u) v v) := by
  have hm := (mem_evenConstraintSet_iff L α τ _).1 hmem
  simpa only [mem_evenL2Submodule_iff] using real_minimizer_second_variation_sector (L := L)
    (ω := ω) hα hτ (evenL2Submodule L) ((mem_evenL2Submodule_iff _).2 hm.1) hm.2.2
    (hmin.symm ▸ hnorm)
    (min_le_sector_of_eq_sInf hω.le (by rwa [infEvenEnergy_def, ← sectorSet_even] at hmin))
/-- Second-variation nonnegativity for a real normalized odd minimizer: $\mathcal{L}_1$ is
nonnegative on the odd tangent hyperplane orthogonal to $|\varphi|^\alpha \varphi$, and
$\mathcal{L}_2$ is nonnegative on the entire odd subspace. -/
theorem odd_minimizer_second_variation {L α ω υ : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) (hυ : 0 < υ)
    {u : H1Per L} (hmem : WithLp.toLp 2 (u, (0 : H1Per L)) ∈ oddConstraintSet L α υ)
    (hmin : energyB L ω (WithLp.toLp 2 (u, (0 : H1Per L))) = infOddEnergy L α ω υ)
    (hnorm : 2 * infOddEnergy L α ω υ = υ) :
    (∀ v : H1Per L, IsOddL2 v.val →
      (∫ x in (0 : ℝ)..L, |eval1D u x| ^ α * eval1D u x * eval1D v x) = 0 →
      0 ≤ hillForm1 L α ω hα (eval1D u) (continuous_eval1D u)
        (eval1D_periodic hL.out.ne' u) v v) ∧
    (∀ v : H1Per L, IsOddL2 v.val →
      0 ≤ hillForm2 L α ω hα (eval1D u) (continuous_eval1D u)
        (eval1D_periodic hL.out.ne' u) v v) := by
  have hm := (mem_oddConstraintSet_iff L α υ _).1 hmem
  simpa only [mem_oddL2Submodule_iff] using real_minimizer_second_variation_sector (L := L)
    (ω := ω) hα hυ (oddL2Submodule L) ((mem_oddL2Submodule_iff _).2 hm.1) hm.2.2
    (hmin.symm ▸ hnorm)
    (min_le_sector_of_eq_sInf hω.le (by rwa [infOddEnergy_def, ← sectorSet_odd] at hmin))

end Papers.arxiv_2310_03467
