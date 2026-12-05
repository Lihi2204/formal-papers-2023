/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Mielke, "Non-equilibrium steady
   states as saddle points and EDP-convergence for slow-fast gradient systems",
   arXiv:2303.07175, https://arxiv.org/abs/2303.07175, DOI: https://doi.org/10.1063/5.0149910.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07175.MembraneMaps
public import Papers.arxiv_2303_07175.CoshStructure
public import PaperLib.Optimization.Minimax.SaddlePoint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Linear Diffusion Membrane Limit and Otto Gradient-Structure Reduction

Formalization of Section 5.1 (linear diffusion membrane coordinate rescaling and static effective
dissipation) and Section 5.2 (EDP-convergence membrane reduction in the Otto gradient structure)
from `NESS_saddle20231005.ltx`:

1. Piecewise derivative scales `psiEpsDeriv`, `phiEpsDeriv`, rescaled mobility `membraneKEps`,
   and rescaled energy density matrix `membraneAEps`, together with the three-piece change of
   variables `integral_comp_psiEps`.
2. Repaired energy pullback `membrane_energy_pullback_eq`, an explicit counterexample
   `membrane_pullback_scaling_counterexample` to the reciprocal prefactor printed in the source
   transformation, dissipation pullback `membrane_dissip_pullback_eq`, and no-flux mass
   conservation `membrane_mass_conservation`.
3. Case-2 static fast flux characterization `membrane_static_fast_flux_eq` and exact harmonic
   mean quadratic reduction `isLeast_membraneQuadFastRStar` and `sInf_membraneQuadFastRStar_eq`.
4. Otto-structure saddle-point reduction `membrane_formula_saddle_and_minimax` with explicit
   saddle witness, remainder bounds, `EReal` minimax equality, and BER decomposition, proved
   under standard Lean axioms.

## Formalization Notes

* In `NESS_saddle20231005.ltx` (lines 2081–2085), the pullback
  of `ρ` is printed with a reciprocal derivative prefactor `(ϕ'_ε)⁻¹ (u ∘ ϕ_ε)`, which yields
  an `ε³` scaling inside `[-1, 1]` instead of `ε` (`membrane_pullback_scaling_counterexample`);
  the direct pullback `ρ = u ∘ ϕ_ε` restores the stated energy and PDE scaling
  (`membrane_energy_pullback_eq`).
-/

public section

namespace Papers.arxiv_2303_07175

noncomputable section

open scoped Matrix

/-! ### Piecewise Derivative Scales and Membrane Coefficients -/

section MembraneRescaling

/-- Piecewise derivative `ψ'_ε(x)` equal to `1` for `|x| ≥ 1` and `ε` for `|x| < 1`. -/
def psiEpsDeriv (ε x : ℝ) : ℝ := if 1 ≤ |x| then 1 else ε

theorem psiEpsDeriv_def (ε x : ℝ) : psiEpsDeriv ε x = if 1 ≤ |x| then 1 else ε := by rfl

theorem psiEpsDeriv_of_one_le_abs {ε x : ℝ} (hx : 1 ≤ |x|) : psiEpsDeriv ε x = 1 := by
  simp [psiEpsDeriv_def, hx]

theorem psiEpsDeriv_of_abs_lt_one {ε x : ℝ} (hx : |x| < 1) : psiEpsDeriv ε x = ε := by
  simp [psiEpsDeriv_def, not_le.mpr hx]

theorem psiEpsDeriv_of_mem_Ioo_neg_two_neg_one {ε x : ℝ} (hx : x ∈ Set.Ioo (-2) (-1)) :
    psiEpsDeriv ε x = 1 :=
  psiEpsDeriv_of_one_le_abs ((by linarith [hx.2] : (1 : ℝ) ≤ -x).trans (neg_le_abs x))

theorem psiEpsDeriv_of_mem_Ioo_neg_one_one {ε x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    psiEpsDeriv ε x = ε := psiEpsDeriv_of_abs_lt_one (abs_lt.mpr hx)

theorem psiEpsDeriv_of_mem_Ioo_one_two {ε x : ℝ} (hx : x ∈ Set.Ioo 1 2) :
    psiEpsDeriv ε x = 1 := psiEpsDeriv_of_one_le_abs (hx.1.le.trans (le_abs_self x))

theorem psiEpsDeriv_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < psiEpsDeriv ε x := by
  by_cases hx : 1 ≤ |x| <;> simp [psiEpsDeriv_def, hx, hε]

theorem psiEpsDeriv_neg (ε x : ℝ) : psiEpsDeriv ε (-x) = psiEpsDeriv ε x := by
  simp [psiEpsDeriv_def, abs_neg]

@[simp, grind =] theorem psiEpsDeriv_zero (ε : ℝ) : psiEpsDeriv ε 0 = ε := by
  simp [psiEpsDeriv_def]

@[simp, grind =] theorem psiEpsDeriv_one (ε : ℝ) : psiEpsDeriv ε 1 = 1 := by
  simp [psiEpsDeriv_def]

@[simp, grind =] theorem psiEpsDeriv_neg_one (ε : ℝ) : psiEpsDeriv ε (-1) = 1 := by
  simp [psiEpsDeriv_def]

/-- Piecewise derivative `φ'_ε(y)` equal to `1` for `|y| ≥ ε` and `ε⁻¹` for `|y| < ε`. -/
def phiEpsDeriv (ε y : ℝ) : ℝ := if ε ≤ |y| then 1 else ε⁻¹

theorem phiEpsDeriv_def (ε y : ℝ) : phiEpsDeriv ε y = if ε ≤ |y| then 1 else ε⁻¹ := by rfl

theorem phiEpsDeriv_of_le_abs {ε y : ℝ} (hy : ε ≤ |y|) : phiEpsDeriv ε y = 1 := by
  simp [phiEpsDeriv_def, hy]

theorem phiEpsDeriv_of_abs_lt {ε y : ℝ} (hy : |y| < ε) : phiEpsDeriv ε y = ε⁻¹ := by
  simp [phiEpsDeriv_def, not_le.mpr hy]

theorem phiEpsDeriv_of_mem_Ioo_left {ε y : ℝ} (hy : y ∈ Set.Ioo (-1 - ε) (-ε)) :
    phiEpsDeriv ε y = 1 :=
  phiEpsDeriv_of_le_abs ((by linarith [hy.2] : ε ≤ -y).trans (neg_le_abs y))

theorem phiEpsDeriv_of_mem_Ioo_mid {ε y : ℝ} (hy : y ∈ Set.Ioo (-ε) ε) :
    phiEpsDeriv ε y = ε⁻¹ := phiEpsDeriv_of_abs_lt (abs_lt.mpr hy)

theorem phiEpsDeriv_of_mem_Ioo_right {ε y : ℝ} (hy : y ∈ Set.Ioo ε (1 + ε)) :
    phiEpsDeriv ε y = 1 := phiEpsDeriv_of_le_abs (hy.1.le.trans (le_abs_self y))

theorem phiEpsDeriv_pos {ε : ℝ} (hε : 0 < ε) (y : ℝ) : 0 < phiEpsDeriv ε y := by
  by_cases hy : ε ≤ |y| <;> simp [phiEpsDeriv_def, hy, hε]

theorem phiEpsDeriv_psiEps_eq_inv {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    phiEpsDeriv ε (psiEps ε x) = (psiEpsDeriv ε x)⁻¹ := by
  rcases lt_or_ge |x| 1 with hx | hx
  · rw [psiEpsDeriv_of_abs_lt_one hx, phiEpsDeriv_of_abs_lt]
    have hxm := abs_lt.mp hx
    rw [psiEps_of_mem_Icc hxm.1.le hxm.2.le, abs_mul, abs_of_pos hε]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hx hε
  · rw [psiEpsDeriv_of_one_le_abs hx, inv_one, phiEpsDeriv_of_le_abs]
    rcases le_abs.mp hx with hx1 | hxm
    · rw [psiEps_of_one_le hx1]; exact (by linarith : ε ≤ x + ε - 1).trans (le_abs_self _)
    · rw [psiEps_of_le_neg_one (by linarith)]
      exact (by linarith : ε ≤ -(x - ε + 1)).trans (neg_le_abs _)

theorem psiEpsDeriv_phiEps_eq_inv {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    psiEpsDeriv ε (phiEps ε y) = (phiEpsDeriv ε y)⁻¹ := by
  have h := phiEpsDeriv_psiEps_eq_inv hε (phiEps ε y); rw [psiEps_phiEps hε] at h; rw [h, inv_inv]

/-- Rescaled membrane mobility `K_ε(y) = (φ'_ε(y))⁻¹ • K(φ_ε(y))`. -/
def membraneKEps {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ) (ε y : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (phiEpsDeriv ε y)⁻¹ • K (phiEps ε y)

theorem membraneKEps_def {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ) (ε y : ℝ) :
    membraneKEps K ε y = (phiEpsDeriv ε y)⁻¹ • K (phiEps ε y) := by rfl

@[simp, grind =]
theorem membraneKEps_apply {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ) (ε y : ℝ) (i j : Fin n) :
    membraneKEps K ε y i j = (phiEpsDeriv ε y)⁻¹ * K (phiEps ε y) i j := by rfl

theorem membraneKEps_of_mem_Ioo_left {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ} {ε y : ℝ}
    (hε : 0 < ε) (hy : y ∈ Set.Ioo (-1 - ε) (-ε)) : membraneKEps K ε y = K (y + ε - 1) := by
  rw [membraneKEps_def, phiEpsDeriv_of_mem_Ioo_left hy, inv_one, one_smul,
    phiEps_of_le_neg hε hy.2.le]

theorem membraneKEps_of_mem_Ioo_mid {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ} {ε y : ℝ}
    (hε : 0 < ε) (hy : y ∈ Set.Ioo (-ε) ε) : membraneKEps K ε y = ε • K (y / ε) := by
  rw [membraneKEps_def, phiEpsDeriv_of_mem_Ioo_mid hy, inv_inv,
    phiEps_of_mem_Icc hε hy.1.le hy.2.le]

theorem membraneKEps_of_mem_Ioo_right {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ} {ε y : ℝ}
    (hy : y ∈ Set.Ioo ε (1 + ε)) : membraneKEps K ε y = K (y - ε + 1) := by
  rw [membraneKEps_def, phiEpsDeriv_of_mem_Ioo_right hy, inv_one, one_smul, phiEps_of_le hy.1.le]

theorem membraneKEps_psiEps {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hε : 0 < ε) (x : ℝ) : membraneKEps K ε (psiEps ε x) = psiEpsDeriv ε x • K x := by
  rw [membraneKEps_def, phiEpsDeriv_psiEps_eq_inv hε, inv_inv, phiEps_psiEps hε]

/-- Rescaled membrane energy matrix `A_ε(y) = A(φ_ε(y))`. -/
def membraneAEps {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (ε y : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := A (phiEps ε y)

theorem membraneAEps_def {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (ε y : ℝ) :
    membraneAEps A ε y = A (phiEps ε y) := by rfl

@[simp, grind =]
theorem membraneAEps_apply {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (ε y : ℝ) (i j : Fin n) :
    membraneAEps A ε y i j = A (phiEps ε y) i j := by rfl

theorem membraneAEps_of_mem_Ioo_left {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {ε y : ℝ}
    (hε : 0 < ε) (hy : y ∈ Set.Ioo (-1 - ε) (-ε)) : membraneAEps A ε y = A (y + ε - 1) := by
  rw [membraneAEps_def, phiEps_of_le_neg hε hy.2.le]

theorem membraneAEps_of_mem_Ioo_mid {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {ε y : ℝ}
    (hε : 0 < ε) (hy : y ∈ Set.Ioo (-ε) ε) : membraneAEps A ε y = A (y / ε) := by
  rw [membraneAEps_def, phiEps_of_mem_Icc hε hy.1.le hy.2.le]

theorem membraneAEps_of_mem_Ioo_right {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {ε y : ℝ}
    (hy : y ∈ Set.Ioo ε (1 + ε)) : membraneAEps A ε y = A (y - ε + 1) := by
  rw [membraneAEps_def, phiEps_of_le hy.1.le]

theorem membraneAEps_psiEps {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hε : 0 < ε) (x : ℝ) : membraneAEps A ε (psiEps ε x) = A x := by
  rw [membraneAEps_def, phiEps_psiEps hε]

end MembraneRescaling

/-! ### Coordinate Change, Energy and Dissipation Pullbacks, and Mass Conservation -/

section PullbackAndConservation

private lemma ae_ne_real (c : ℝ) : ∀ᵐ x ∂MeasureTheory.volume, x ≠ c := by
  rw [MeasureTheory.ae_iff]; simp

private lemma intervalIntegrable_congr_uIoc {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (hfg : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc a b → g x = f x) :
    IntervalIntegrable g MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff] at hf ⊢
  exact hf.congr_fun_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
    (hfg.mono fun x hx hxmem ↦ (hx hxmem).symm))

private lemma intervalIntegral_split_three {f : ℝ → ℝ} {a b c d : ℝ}
    (hab : IntervalIntegrable f MeasureTheory.volume a b)
    (hbc : IntervalIntegrable f MeasureTheory.volume b c)
    (hcd : IntervalIntegrable f MeasureTheory.volume c d) :
    (∫ x in a..d, f x) = ((∫ x in a..b, f x) + ∫ x in b..c, f x) + ∫ x in c..d, f x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hab.trans hbc) hcd,
    ← intervalIntegral.integral_add_adjacent_intervals hab hbc]

private lemma psiEps_piece_integrable_iff (ε : ℝ) {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c)
    (f : ℝ → ℝ) (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt (psiEps ε) c x) :
    IntervalIntegrable (fun x ↦ f (psiEps ε x) * c) MeasureTheory.volume a b ↔
      IntervalIntegrable f MeasureTheory.volume (psiEps ε a) (psiEps ε b) :=
  intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (a := a) (b := b) (g := f)
    (continuous_psiEps ε).continuousOn
    (fun x hx ↦ hderiv x (by rwa [min_eq_left hab, max_eq_right hab] at hx)) (fun _ _ ↦ hc)

private lemma psiEps_piece_integral (ε : ℝ) {a b c : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b) (hc : 0 ≤ c)
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt (psiEps ε) c x)
    (hg : IntervalIntegrable g MeasureTheory.volume a b)
    (hfg : ∀ x ∈ Set.Ioo a b, f (psiEps ε x) * c = g x) :
    IntervalIntegrable f MeasureTheory.volume (psiEps ε a) (psiEps ε b) ∧
      (∫ y in (psiEps ε a)..(psiEps ε b), f y) = ∫ x in a..b, g x := by
  have hae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc a b → f (psiEps ε x) * c = g x := by
    filter_upwards [ae_ne_real b] with x hne hx
    rw [Set.uIoc_of_le hab] at hx; exact hfg x ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩
  have hint := (psiEps_piece_integrable_iff ε hab hc f hderiv).mp
    (intervalIntegrable_congr_uIoc hg hae)
  have heq := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := a) (b := b) (g := f)
    (continuous_psiEps ε).continuousOn
    (fun x hx ↦ hderiv x (by rwa [min_eq_left hab, max_eq_right hab] at hx)) (fun _ _ ↦ hc)
  exact ⟨hint, heq.symm.trans (intervalIntegral.integral_congr_ae hae)⟩

private lemma psiEps_piece_hi {ε c a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b) (hc : 0 ≤ c)
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt (psiEps ε) c x)
    (hf : IntervalIntegrable f MeasureTheory.volume (psiEps ε a) (psiEps ε b))
    (hfg : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc a b → f (psiEps ε x) * c = g x) :
    IntervalIntegrable g MeasureTheory.volume a b :=
  intervalIntegrable_congr_uIoc ((psiEps_piece_integrable_iff ε hab hc f hderiv).mpr hf)
    (hfg.mono fun _ hx hm ↦ (hx hm).symm)

private lemma integral_comp_psiEps_of_pieces {ε : ℝ} (hε : 0 < ε) {f g₁ g₂ g₃ : ℝ → ℝ}
    (h1 : IntervalIntegrable g₁ MeasureTheory.volume (-2) (-1))
    (h2 : IntervalIntegrable g₂ MeasureTheory.volume (-1) 1)
    (h3 : IntervalIntegrable g₃ MeasureTheory.volume 1 2)
    (heq1 : ∀ x ∈ Set.Ioo (-2 : ℝ) (-1), f (psiEps ε x) * 1 = g₁ x)
    (heq2 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, f (psiEps ε x) * ε = g₂ x)
    (heq3 : ∀ x ∈ Set.Ioo (1 : ℝ) 2, f (psiEps ε x) * 1 = g₃ x) :
    (∫ y in (-1 - ε)..(1 + ε), f y) =
      ((∫ x in (-2 : ℝ)..(-1), g₁ x) + ∫ x in (-1 : ℝ)..1, g₂ x) +
        ∫ x in (1 : ℝ)..2, g₃ x := by
  obtain ⟨hf1, hp1⟩ := psiEps_piece_integral ε (by norm_num : (-2 : ℝ) ≤ -1) zero_le_one
    (fun _ hx ↦ hasDerivAt_psiEps_of_lt_neg_one hx.2) h1 heq1
  obtain ⟨hf2, hp2⟩ := psiEps_piece_integral ε (by norm_num : (-1 : ℝ) ≤ 1) hε.le
    (fun _ hx ↦ hasDerivAt_psiEps_of_mem_Ioo hx) h2 heq2
  obtain ⟨hf3, hp3⟩ := psiEps_piece_integral ε (by norm_num : (1 : ℝ) ≤ 2) zero_le_one
    (fun _ hx ↦ hasDerivAt_psiEps_of_one_lt hx.1) h3 heq3
  rw [psiEps_neg_two, psiEps_neg_one] at hf1 hp1; rw [psiEps_neg_one, psiEps_one] at hf2 hp2
  rw [psiEps_one, psiEps_two] at hf3 hp3
  rw [intervalIntegral_split_three hf1 hf2 hf3, hp1, hp2, hp3]

/-- Piecewise coordinate-change formula for `psiEps ε`:
`∫ y in (-1 - ε)..(1 + ε), f y = ∫ x in (-2)..2, f (psiEps ε x) * psiEpsDeriv ε x`. -/
theorem integral_comp_psiEps {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (h1 : IntervalIntegrable f MeasureTheory.volume (-1 - ε) (-ε))
    (h2 : IntervalIntegrable f MeasureTheory.volume (-ε) ε)
    (h3 : IntervalIntegrable f MeasureTheory.volume ε (1 + ε)) :
    (∫ y in (-1 - ε)..(1 + ε), f y) =
      ∫ x in (-2 : ℝ)..2, f (psiEps ε x) * psiEpsDeriv ε x := by
  let g : ℝ → ℝ := fun x ↦ f (psiEps ε x) * psiEpsDeriv ε x
  have hi1 : IntervalIntegrable g MeasureTheory.volume (-2) (-1) :=
    psiEps_piece_hi (by norm_num) zero_le_one (fun _ hx ↦ hasDerivAt_psiEps_of_lt_neg_one hx.2)
      (by rwa [psiEps_neg_two, psiEps_neg_one]) (Filter.Eventually.of_forall fun x hx ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at hx; dsimp only [g]
        rw [psiEpsDeriv_of_one_le_abs
          ((show (1 : ℝ) ≤ -x by linarith [hx.2]).trans (neg_le_abs x))])
  have hi2 : IntervalIntegrable g MeasureTheory.volume (-1) 1 :=
    psiEps_piece_hi (by norm_num) hε.le (fun _ hx ↦ hasDerivAt_psiEps_of_mem_Ioo hx)
      (by rwa [psiEps_neg_one, psiEps_one]) (by
        filter_upwards [ae_ne_real 1] with x hx1 hxmem
        rw [Set.uIoc_of_le (by norm_num)] at hxmem; dsimp only [g]
        rw [psiEpsDeriv_of_mem_Ioo_neg_one_one ⟨hxmem.1, lt_of_le_of_ne hxmem.2 hx1⟩])
  have hi3 : IntervalIntegrable g MeasureTheory.volume 1 2 :=
    psiEps_piece_hi (by norm_num) zero_le_one (fun _ hx ↦ hasDerivAt_psiEps_of_one_lt hx.1)
      (by rwa [psiEps_one, psiEps_two]) (Filter.Eventually.of_forall fun x hx ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at hx; dsimp only [g]
        rw [psiEpsDeriv_of_one_le_abs (hx.1.le.trans (le_abs_self x))])
  rw [integral_comp_psiEps_of_pieces hε (f := f) hi1 hi2 hi3
      (fun x hx ↦ by dsimp only [g]; rw [psiEpsDeriv_of_mem_Ioo_neg_two_neg_one hx])
      (fun x hx ↦ by dsimp only [g]; rw [psiEpsDeriv_of_mem_Ioo_neg_one_one hx])
      (fun x hx ↦ by dsimp only [g]; rw [psiEpsDeriv_of_mem_Ioo_one_two hx]),
    ← intervalIntegral_split_three hi1 hi2 hi3]

/-- Repaired membrane energy pullback identity under `ρ(y) = u(φ_ε(y))`. -/
theorem membrane_energy_pullback_eq {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {u ρ : ℝ → Fin n → ℝ} {ε : ℝ} (hε : 0 < ε) (hρ : ∀ y, ρ y = u (phiEps ε y))
    (h1 : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * (u x ⬝ᵥ (A x *ᵥ u x)))
      MeasureTheory.volume (-2) (-1))
    (h2 : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * (u x ⬝ᵥ (A x *ᵥ u x)))
      MeasureTheory.volume (-1) 1)
    (h3 : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * (u x ⬝ᵥ (A x *ᵥ u x)))
      MeasureTheory.volume 1 2) :
    (∫ y in (-1 - ε)..(1 + ε), (1 / 2 : ℝ) * (ρ y ⬝ᵥ (membraneAEps A ε y *ᵥ ρ y))) =
      (∫ x in (-2 : ℝ)..(-1), (1 / 2 : ℝ) * (u x ⬝ᵥ (A x *ᵥ u x))) +
        (∫ x in (1 : ℝ)..2, (1 / 2 : ℝ) * (u x ⬝ᵥ (A x *ᵥ u x))) +
        ε * ∫ x in (-1 : ℝ)..1, (1 / 2 : ℝ) * (u x ⬝ᵥ (A x *ᵥ u x)) := by
  let f : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * (ρ y ⬝ᵥ (membraneAEps A ε y *ᵥ ρ y))
  have hfg : ∀ x, f (psiEps ε x) = (1 / 2 : ℝ) * (u x ⬝ᵥ (A x *ᵥ u x)) := fun x ↦ by
    simp only [f, hρ, membraneAEps_psiEps hε, phiEps_psiEps hε]
  change (∫ y in (-1 - ε)..(1 + ε), f y) = _
  rw [integral_comp_psiEps_of_pieces hε (f := f) h1 (h2.mul_const ε) h3
      (fun x _ ↦ by rw [hfg, mul_one]) (fun x _ ↦ by rw [hfg]) (fun x _ ↦ by rw [hfg, mul_one]),
    intervalIntegral.integral_mul_const]; ring

private lemma intervalIntegral_const_ae {h : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hh : ∀ x ∈ Set.Ioo a b, h x = c) :
    IntervalIntegrable h MeasureTheory.volume a b ∧ (∫ x in a..b, h x) = (b - a) * c := by
  have hae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.uIoc a b → h x = c := by
    filter_upwards [ae_ne_real b] with x hne hx
    rw [Set.uIoc_of_le hab] at hx; exact hh x ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩
  refine ⟨intervalIntegrable_congr_uIoc (intervalIntegrable_const (c := c)) hae, ?_⟩
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul]

/-- Counterexample demonstrating that the reciprocal prefactor `ρ(y) = (φ'_ε(y))⁻¹ • u(φ_ε(y))`
produces `9/8 ≠ 3/2` at `ε = 1/2`, `n = 1`, `A ≡ 1`, `u ≡ 1`. -/
theorem membrane_pullback_scaling_counterexample :
    let ε : ℝ := 1 / 2
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let u : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
    let ρ : ℝ → Fin 1 → ℝ := fun y ↦ (phiEpsDeriv ε y)⁻¹ • u (phiEps ε y)
    (∫ y in (-1 - ε)..(1 + ε), (1 / 2 : ℝ) * (ρ y ⬝ᵥ (membraneAEps A ε y *ᵥ ρ y))) = 9 / 8 ∧
      (∫ x in (-2 : ℝ)..2, (1 / 2 : ℝ) * (u x ⬝ᵥ (A x *ᵥ u x)) * psiEpsDeriv ε x) = 3 / 2 ∧
      (∫ y in (-1 - ε)..(1 + ε), (1 / 2 : ℝ) * (ρ y ⬝ᵥ (membraneAEps A ε y *ᵥ ρ y))) ≠
        ∫ x in (-2 : ℝ)..2, (1 / 2 : ℝ) * (u x ⬝ᵥ (A x *ᵥ u x)) * psiEpsDeriv ε x := by
  intro ε A u ρ
  let f : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * (ρ y ⬝ᵥ (membraneAEps A ε y *ᵥ ρ y))
  let g : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (u x ⬝ᵥ (A x *ᵥ u x)) * psiEpsDeriv ε x
  have hf_eq (y : ℝ) : f y = (1 / 2 : ℝ) * (phiEpsDeriv ε y)⁻¹ ^ 2 := by
    simp [f, ρ, A, u, dotProduct, Matrix.mulVec, sq]
  have hg_eq (x : ℝ) : g x = (1 / 2 : ℝ) * psiEpsDeriv ε x := by
    simp [g, A, u, dotProduct, Matrix.mulVec]
  obtain ⟨hi_f1, hf1⟩ := intervalIntegral_const_ae (h := f) (a := -1 - ε) (b := -ε) (c := 1 / 2)
    (by norm_num [ε]) fun y hy ↦ by rw [hf_eq, phiEpsDeriv_of_mem_Ioo_left hy]; norm_num
  obtain ⟨hi_f2, hf2⟩ := intervalIntegral_const_ae (h := f) (a := -ε) (b := ε) (c := 1 / 8)
    (by norm_num [ε]) fun y hy ↦ by rw [hf_eq, phiEpsDeriv_of_mem_Ioo_mid hy]; norm_num [ε]
  obtain ⟨hi_f3, hf3⟩ := intervalIntegral_const_ae (h := f) (a := ε) (b := 1 + ε) (c := 1 / 2)
    (by norm_num [ε]) fun y hy ↦ by rw [hf_eq, phiEpsDeriv_of_mem_Ioo_right hy]; norm_num
  obtain ⟨hi_g1, hg1⟩ := intervalIntegral_const_ae (h := g) (a := -2) (b := -1) (c := 1 / 2)
    (by norm_num) fun x hx ↦ by rw [hg_eq, psiEpsDeriv_of_mem_Ioo_neg_two_neg_one hx, mul_one]
  obtain ⟨hi_g2, hg2⟩ := intervalIntegral_const_ae (h := g) (a := -1) (b := 1) (c := 1 / 4)
    (by norm_num) fun x hx ↦ by rw [hg_eq, psiEpsDeriv_of_mem_Ioo_neg_one_one hx]; norm_num [ε]
  obtain ⟨hi_g3, hg3⟩ := intervalIntegral_const_ae (h := g) (a := 1) (b := 2) (c := 1 / 2)
    (by norm_num) fun x hx ↦ by rw [hg_eq, psiEpsDeriv_of_mem_Ioo_one_two hx, mul_one]
  have hLHS : (∫ y in (-1 - ε)..(1 + ε), f y) = 9 / 8 := by
    rw [intervalIntegral_split_three hi_f1 hi_f2 hi_f3, hf1, hf2, hf3]; norm_num [ε]
  have hRHS : (∫ x in (-2 : ℝ)..2, g x) = 3 / 2 := by
    rw [intervalIntegral_split_three hi_g1 hi_g2 hi_g3, hg1, hg2, hg3]; norm_num
  exact ⟨hLHS, hRHS, by rw [hLHS, hRHS]; norm_num⟩

/-- Slow dual dissipation potential `R^*_slow(ξ')` on `(-2, -1) ∪ (1, 2)`. -/
def membraneRSlowStar {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ) (ξ' : ℝ → Fin n → ℝ) : ℝ :=
  (∫ x in (-2 : ℝ)..(-1), (1 / 2 : ℝ) * (ξ' x ⬝ᵥ (K x *ᵥ ξ' x))) +
    ∫ x in (1 : ℝ)..2, (1 / 2 : ℝ) * (ξ' x ⬝ᵥ (K x *ᵥ ξ' x))

theorem membraneRSlowStar_def {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ) (ξ' : ℝ → Fin n → ℝ) :
    membraneRSlowStar K ξ' = (∫ x in (-2 : ℝ)..(-1), (1 / 2 : ℝ) * (ξ' x ⬝ᵥ (K x *ᵥ ξ' x))) +
      ∫ x in (1 : ℝ)..2, (1 / 2 : ℝ) * (ξ' x ⬝ᵥ (K x *ᵥ ξ' x)) := by rfl

/-- Quadratic fast dual dissipation potential `R^*_fast(ζ')` on `(-1, 1)`. -/
def membraneQuadFastRStar {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ) (ζ' : ℝ → Fin n → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (1 / 2 : ℝ) * (ζ' x ⬝ᵥ (K x *ᵥ ζ' x))

theorem membraneQuadFastRStar_def {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (ζ' : ℝ → Fin n → ℝ) : membraneQuadFastRStar K ζ' =
      ∫ x in (-1 : ℝ)..1, (1 / 2 : ℝ) * (ζ' x ⬝ᵥ (K x *ᵥ ζ' x)) := by rfl

private lemma deriv_scomp_unit_piece {n : ℕ} {μ μ' ξ ξ' : ℝ → Fin n → ℝ} {ε : ℝ}
    {s t : Set ℝ} (hs : IsOpen s) (ht : ∀ x ∈ s, psiEps ε x ∈ t)
    (hd : ∀ x ∈ s, HasDerivAt (psiEps ε) 1 x)
    (hlink : ∀ x ∈ s, μ (psiEps ε x) = (psiEpsDeriv ε x)⁻¹ • ξ x)
    (hpsi1 : ∀ x ∈ s, psiEpsDeriv ε x = 1)
    (hμ : ∀ y ∈ t, HasDerivAt μ (μ' y) y) (hξ : ∀ x ∈ s, HasDerivAt ξ (ξ' x) x) :
    ∀ x ∈ s, μ' (psiEps ε x) = ξ' x := fun x hx ↦ by
  have hc := (hμ _ (ht x hx)).scomp x (hd x hx)
  have hr : HasDerivAt (fun z ↦ μ (psiEps ε z)) (ξ' x) x := by
    refine (hξ x hx).congr_of_eventuallyEq ?_
    filter_upwards [hs.mem_nhds hx] with z hz; rw [hlink z hz, hpsi1 z hz, inv_one, one_smul]
  simpa only [one_smul] using hc.unique hr

/-- Rescaled membrane dissipation pullback identity: under `μ(ψ_ε(x)) = (ψ'_ε(x))⁻¹ • ξ(x)`,
the `y`-dissipation on `(-1 - ε, 1 + ε)` equals `membraneRSlowStar K ξ' +`
`membraneQuadFastRStar K (fun x ↦ ε⁻¹ • ξ' x)`. -/
theorem membrane_dissip_pullback_eq {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {μ μ' ξ ξ' : ℝ → Fin n → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hlink1 : ∀ x ∈ Set.Ioo (-2 : ℝ) (-1), μ (psiEps ε x) = (psiEpsDeriv ε x)⁻¹ • ξ x)
    (hlink2 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, μ (psiEps ε x) = (psiEpsDeriv ε x)⁻¹ • ξ x)
    (hlink3 : ∀ x ∈ Set.Ioo 1 2, μ (psiEps ε x) = (psiEpsDeriv ε x)⁻¹ • ξ x)
    (hμ1 : ∀ y ∈ Set.Ioo (-1 - ε) (-ε), HasDerivAt μ (μ' y) y)
    (hμ2 : ∀ y ∈ Set.Ioo (-ε) ε, HasDerivAt μ (μ' y) y)
    (hμ3 : ∀ y ∈ Set.Ioo ε (1 + ε), HasDerivAt μ (μ' y) y)
    (hξ1 : ∀ x ∈ Set.Ioo (-2 : ℝ) (-1), HasDerivAt ξ (ξ' x) x)
    (hξ2 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt ξ (ξ' x) x)
    (hξ3 : ∀ x ∈ Set.Ioo 1 2, HasDerivAt ξ (ξ' x) x)
    (hint1 : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * (ξ' x ⬝ᵥ (K x *ᵥ ξ' x)))
      MeasureTheory.volume (-2) (-1))
    (hint2 : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * (ξ' x ⬝ᵥ (K x *ᵥ ξ' x)))
      MeasureTheory.volume (-1) 1)
    (hint3 : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) * (ξ' x ⬝ᵥ (K x *ᵥ ξ' x)))
      MeasureTheory.volume 1 2) :
    (∫ y in (-1 - ε)..(1 + ε), (1 / 2 : ℝ) * (μ' y ⬝ᵥ (membraneKEps K ε y *ᵥ μ' y))) =
      membraneRSlowStar K ξ' + membraneQuadFastRStar K (fun x ↦ ε⁻¹ • ξ' x) := by
  let f : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * (μ' y ⬝ᵥ (membraneKEps K ε y *ᵥ μ' y))
  let g₂ : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * ((ε⁻¹ • ξ' x) ⬝ᵥ (K x *ᵥ (ε⁻¹ • ξ' x)))
  have hμ'_1 := deriv_scomp_unit_piece isOpen_Ioo (fun x hx ↦ by
      rw [psiEps_of_le_neg_one hx.2.le]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun _ hx ↦ hasDerivAt_psiEps_of_lt_neg_one hx.2) hlink1
    (fun _ hx ↦ psiEpsDeriv_of_mem_Ioo_neg_two_neg_one hx) hμ1 hξ1
  have hμ'_2 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, μ' (psiEps ε x) = (ε⁻¹ * ε⁻¹) • ξ' x := fun x hx ↦ by
    have hc := (hμ2 (psiEps ε x) (by
      rw [psiEps_of_mem_Icc hx.1.le hx.2.le]
      exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩)).scomp x
        (hasDerivAt_psiEps_of_mem_Ioo hx)
    have hr : HasDerivAt (fun t ↦ μ (psiEps ε t)) (ε⁻¹ • ξ' x) x :=
      ((hξ2 x hx).const_smul ε⁻¹).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
        rw [hlink2 t ht, psiEpsDeriv_of_mem_Ioo_neg_one_one ht]; rfl)
    simpa [smul_smul, inv_mul_cancel₀ hε.ne', one_smul] using congrArg (ε⁻¹ • ·) (hc.unique hr)
  have hμ'_3 := deriv_scomp_unit_piece isOpen_Ioo (fun x hx ↦ by
      rw [psiEps_of_one_le hx.1.le]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun _ hx ↦ hasDerivAt_psiEps_of_one_lt hx.1) hlink3
    (fun _ hx ↦ psiEpsDeriv_of_mem_Ioo_one_two hx) hμ3 hξ3
  have hint2_scaled : IntervalIntegrable g₂ MeasureTheory.volume (-1) 1 := by
    rw [show g₂ = fun x ↦ (ε⁻¹ * ε⁻¹) * ((1 / 2 : ℝ) * (ξ' x ⬝ᵥ (K x *ᵥ ξ' x))) from by
      ext x; simp only [g₂, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring]
    exact hint2.const_mul (ε⁻¹ * ε⁻¹)
  change (∫ y in (-1 - ε)..(1 + ε), f y) = _
  rw [integral_comp_psiEps_of_pieces hε (f := f) hint1 hint2_scaled hint3
      (fun x hx ↦ by simp only [f, membraneKEps_psiEps hε,
        psiEpsDeriv_of_mem_Ioo_neg_two_neg_one hx, one_smul, mul_one, hμ'_1 x hx])
      (fun x hx ↦ by
        simp only [f, g₂, membraneKEps_psiEps hε, psiEpsDeriv_of_mem_Ioo_neg_one_one hx,
          hμ'_2 x hx, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul]; field_simp [hε.ne'])
      (fun x hx ↦ by simp only [f, membraneKEps_psiEps hε,
        psiEpsDeriv_of_mem_Ioo_one_two hx, one_smul, mul_one, hμ'_3 x hx]),
    membraneRSlowStar_def, membraneQuadFastRStar_def]; ring

private lemma continuousOn_aestronglyMeasurable_uIoc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.uIoc a b)) := by
  rw [Set.uIoc_of_le hab]
  exact (hf.aestronglyMeasurable measurableSet_Icc).mono_measure
    (MeasureTheory.Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)

/-- Mass conservation for a divergence-form conservation law `∂_t ρ = ∂_y J` on `[a, b]` with
no-flux boundary conditions `J(t, a) = J(t, b) = 0`. -/
theorem membrane_mass_conservation {ρ J J' : ℝ → ℝ → ℝ} {a b t δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hρ_cont : ∀ s ∈ Set.Ioo (t - δ) (t + δ), ContinuousOn (ρ s) (Set.Icc a b))
    (hJ'_cont : ContinuousOn (Function.uncurry J') (Set.Icc (t - δ) (t + δ) ×ˢ Set.Icc a b))
    (hPDE : ∀ s ∈ Set.Ioo (t - δ) (t + δ), ∀ y ∈ Set.Ioo a b,
      HasDerivAt (fun τ ↦ ρ τ y) (J' s y) s)
    (hJ_cont : ContinuousOn (J t) (Set.Icc a b))
    (hJ_deriv : ∀ y ∈ Set.Ioo a b, HasDerivAt (J t) (J' t y) y)
    (hJa : J t a = 0) (hJb : J t b = 0) :
    HasDerivAt (fun s ↦ ∫ y in a..b, ρ s y) 0 t := by
  obtain ⟨⟨s₀, y₀⟩, _, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(t, a), ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, hab⟩⟩⟩ hJ'_cont.norm
  have ht_mem : t ∈ Set.Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hIoo_nhds : Set.Ioo (t - δ) (t + δ) ∈ nhds t := Ioo_mem_nhds (by linarith) (by linarith)
  have hJ't_cont : ContinuousOn (J' t) (Set.Icc a b) := hJ'_cont.comp
    (continuous_const.prodMk continuous_id).continuousOn
    fun y hy ↦ ⟨Set.Ioo_subset_Icc_self ht_mem, hy⟩
  have hparam := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (bound := fun _ ↦ ‖J' s₀ y₀‖) hIoo_nhds
    (Filter.Eventually.mono hIoo_nhds fun s hs ↦
      continuousOn_aestronglyMeasurable_uIoc hab (hρ_cont s hs))
    ((hρ_cont t ht_mem).intervalIntegrable_of_Icc hab)
    (continuousOn_aestronglyMeasurable_uIoc hab hJ't_cont)
    (Filter.Eventually.of_forall fun y hy s hs ↦ by
      rw [Set.uIoc_of_le hab] at hy
      exact hmax (show (s, y) ∈ Set.Icc (t - δ) (t + δ) ×ˢ Set.Icc a b from
        ⟨Set.Ioo_subset_Icc_self hs, Set.Ioc_subset_Icc_self hy⟩))
    intervalIntegrable_const (by
      filter_upwards [ae_ne_real b] with y hyb hy s hs
      rw [Set.uIoc_of_le hab] at hy; exact hPDE s hs y ⟨hy.1, lt_of_le_of_ne hy.2 hyb⟩)).2
  rwa [show (∫ y in a..b, J' t y) = 0 from by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hJ_cont hJ_deriv
      (hJ't_cont.intervalIntegrable_of_Icc hab), hJa, hJb, sub_zero]] at hparam

end PullbackAndConservation

/-! ### Case-2 Static Fast Equation and Effective Quadratic Dissipation -/

section StaticFastQuadratic

private lemma continuousOn_intervalIntegrable {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1)) :
    IntervalIntegrable g MeasureTheory.volume (-1) 1 :=
  hg.intervalIntegrable_of_Icc (by norm_num)

private lemma continuousOn_K_inv_entry {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (K x).PosDef) (i j : Fin n) :
    ContinuousOn (fun x ↦ (K x)⁻¹ i j) (Set.Icc (-1 : ℝ) 1) :=
  (continuous_apply_apply i j :
    Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j).comp_continuousOn
    (continuousOn_matrix_inv_of_posDef hKc hKpos)

private lemma integral_Icc_eq_sub {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt f (f' x) (Set.Icc (-1 : ℝ) 1) x)
    (hf' : ContinuousOn f' (Set.Icc (-1 : ℝ) 1)) :
    (∫ x in (-1 : ℝ)..1, f' x) = f 1 - f (-1) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    (fun x hx ↦ (hf x hx).continuousWithinAt)
    (fun x hx ↦ (hf x (Set.Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (continuousOn_intervalIntegrable hf')

private lemma integral_Icc_hasDerivWithinAt {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasDerivWithinAt (fun u ↦ ∫ t in (-1 : ℝ)..u, g t) (g x) (Set.Icc (-1 : ℝ) 1) x := by
  have : Fact (x ∈ Set.Icc (-1 : ℝ) 1) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Icc (-1 : ℝ) 1)
    ((hg.mono (Set.Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
    (hg.stronglyMeasurableAtFilter_nhdsWithin (μ := MeasureTheory.volume) measurableSet_Icc x)
    (hg x hx)

private lemma harmonicMeanMatrix_inv_mul_eq_one {n : ℕ} [NeZero n]
    {K : ℝ → Matrix (Fin n) (Fin n) ℝ} (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (K x).PosDef) :
    let I : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ∫ x in (-1 : ℝ)..1, (K x)⁻¹ i j
    harmonicMeanMatrix K * I = 1 ∧ I * harmonicMeanMatrix K = 1 := by
  intro I; have hHpos := (harmonicMeanMatrix_posDef_of_continuousOn hKc hKpos).1
  have hI_unit : IsUnit I.det := by
    by_contra hnot
    have hzero : harmonicMeanMatrix K = 0 := by
      rw [harmonicMeanMatrix_def, Matrix.inv_def]
      change Ring.inverse I.det • I.adjugate = 0; rw [Ring.inverse_non_unit _ hnot, zero_smul]
    have h0pos := hHpos.dotProduct_mulVec_pos (x := Pi.single 0 (1 : ℝ)) (by simp)
    rw [hzero] at h0pos; simp at h0pos
  rw [harmonicMeanMatrix_def]
  exact ⟨Matrix.nonsing_inv_mul I hI_unit, Matrix.mul_nonsing_inv I hI_unit⟩

/-- Static fast equation characterization: if `K(x) w'(x) = c` is constant on `[-1, 1]`, then
`c = ℍ_K (w(1) - w(-1))`. -/
theorem membrane_static_fast_flux_eq {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {w_pot w_pot' : ℝ → Fin n → ℝ} {c : Fin n → ℝ} (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (K x).PosDef)
    (hw : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt w_pot (w_pot' x) (Set.Icc (-1 : ℝ) 1) x)
    (hconst : ∀ x ∈ Set.Icc (-1 : ℝ) 1, K x *ᵥ w_pot' x = c) :
    c = harmonicMeanMatrix K *ᵥ (w_pot 1 - w_pot (-1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    have hw'_eq : ∀ x ∈ Set.Icc (-1 : ℝ) 1, w_pot' x = (K x)⁻¹ *ᵥ c := fun x hx ↦ by
      rw [← Matrix.one_mulVec (w_pot' x),
        ← Matrix.nonsing_inv_mul _ (hKpos x hx).det_pos.ne'.isUnit, ← Matrix.mulVec_mulVec,
        hconst x hx]
    have hentry := continuousOn_K_inv_entry hKc hKpos
    let I : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ∫ x in (-1 : ℝ)..1, (K x)⁻¹ i j
    have hdiff_w : w_pot 1 - w_pot (-1) = I *ᵥ c := by
      ext i; rw [Pi.sub_apply, ← integral_Icc_eq_sub (f := fun x ↦ w_pot x i)
          (f' := fun x ↦ ∑ j : Fin n, (K x)⁻¹ i j * c j) (fun x hx ↦ by
            have h := hasDerivWithinAt_pi.mp (hw x hx) i
            rwa [show w_pot' x i = ∑ j : Fin n, (K x)⁻¹ i j * c j from by
              rw [hw'_eq x hx]; rfl] at h)
          (continuousOn_finsetSum Finset.univ fun j _ ↦ (hentry i j).mul continuousOn_const),
        intervalIntegral.integral_finsetSum fun j _ ↦
          (continuousOn_intervalIntegrable (hentry i j)).mul_const (c j)]
      simp only [I, Matrix.mulVec, dotProduct, Matrix.of_apply]
      exact Finset.sum_congr rfl fun j _ ↦
        intervalIntegral.integral_mul_const (c j) (fun x ↦ (K x)⁻¹ i j)
    rw [← Matrix.one_mulVec c, ← (harmonicMeanMatrix_inv_mul_eq_one hKc hKpos).1,
      ← Matrix.mulVec_mulVec, ← hdiff_w]

/-- Admissible `C¹([-1, 1]; ℝⁿ)` paths `(ζ, ζ')` satisfying Dirichlet boundary conditions
`ζ(-1) = etaMinus` and `ζ(1) = etaPlus`. -/
def IsAdmMembraneForce {n : ℕ} (etaMinus etaPlus : Fin n → ℝ)
    (p : (ℝ → Fin n → ℝ) × (ℝ → Fin n → ℝ)) : Prop :=
  p.1 (-1) = etaMinus ∧ p.1 1 = etaPlus ∧ ContinuousOn p.2 (Set.Icc (-1 : ℝ) 1) ∧
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt p.1 (p.2 x) (Set.Icc (-1 : ℝ) 1) x

theorem isAdmMembraneForce_def {n : ℕ} (etaMinus etaPlus : Fin n → ℝ)
    (p : (ℝ → Fin n → ℝ) × (ℝ → Fin n → ℝ)) : IsAdmMembraneForce etaMinus etaPlus p =
      (p.1 (-1) = etaMinus ∧ p.1 1 = etaPlus ∧ ContinuousOn p.2 (Set.Icc (-1 : ℝ) 1) ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt p.1 (p.2 x) (Set.Icc (-1 : ℝ) 1) x) := by rfl

@[simp, grind =]
theorem isAdmMembraneForce_iff {n : ℕ} (etaMinus etaPlus : Fin n → ℝ)
    (p : (ℝ → Fin n → ℝ) × (ℝ → Fin n → ℝ)) : IsAdmMembraneForce etaMinus etaPlus p ↔
      p.1 (-1) = etaMinus ∧ p.1 1 = etaPlus ∧ ContinuousOn p.2 (Set.Icc (-1 : ℝ) 1) ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt p.1 (p.2 x) (Set.Icc (-1 : ℝ) 1) x := by
  rw [isAdmMembraneForce_def]

/-- Reduced quadratic dual membrane dissipation
`R_Y^*(η₋, η₊) = (1/2) (η₊ - η₋) · ℍ_K (η₊ - η₋)`. -/
def membraneQuadEffDual {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (etaMinus etaPlus : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((etaPlus - etaMinus) ⬝ᵥ (harmonicMeanMatrix K *ᵥ (etaPlus - etaMinus)))

theorem membraneQuadEffDual_def {n : ℕ} (K : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (etaMinus etaPlus : Fin n → ℝ) : membraneQuadEffDual K etaMinus etaPlus = (1 / 2 : ℝ) *
      ((etaPlus - etaMinus) ⬝ᵥ (harmonicMeanMatrix K *ᵥ (etaPlus - etaMinus))) := by rfl

private lemma continuousOn_quadForm {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {v₁ v₂ : ℝ → Fin n → ℝ} (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hv₁ : ContinuousOn v₁ (Set.Icc (-1 : ℝ) 1)) (hv₂ : ContinuousOn v₂ (Set.Icc (-1 : ℝ) 1)) :
    ContinuousOn (fun x ↦ (1 / 2 : ℝ) * (v₁ x ⬝ᵥ (K x *ᵥ v₂ x))) (Set.Icc (-1 : ℝ) 1) :=
  continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ ↦
    (continuousOn_pi.mp hv₁ i).mul (continuousOn_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply_apply i j :
        Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j).comp_continuousOn hKc).mul
        (continuousOn_pi.mp hv₂ j)))

/-- Exact `IsLeast` characterization of the quadratic fast membrane infimum: the minimizer is
explicitly given by `ζ_*(x) = η₋ + (∫_{-1}^x K(t)⁻¹ dt) ℍ_K (η₊ - η₋)`. -/
theorem isLeast_membraneQuadFastRStar {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (K x).PosDef) (etaMinus etaPlus : Fin n → ℝ) :
    IsLeast ((fun p : (ℝ → Fin n → ℝ) × (ℝ → Fin n → ℝ) ↦ membraneQuadFastRStar K p.2) ''
        {p | IsAdmMembraneForce etaMinus etaPlus p})
      (membraneQuadEffDual K etaMinus etaPlus) := by
  let c : Fin n → ℝ := harmonicMeanMatrix K *ᵥ (etaPlus - etaMinus)
  let ζStar : ℝ → Fin n → ℝ := fun x ↦
    etaMinus + (Matrix.of fun i j ↦ ∫ t in (-1 : ℝ)..x, (K t)⁻¹ i j) *ᵥ c
  let ζStar' : ℝ → Fin n → ℝ := fun x ↦ (K x)⁻¹ *ᵥ c
  have hentry := continuousOn_K_inv_entry hKc hKpos
  have hζStar_adm : IsAdmMembraneForce etaMinus etaPlus (ζStar, ζStar') := by
    rw [isAdmMembraneForce_iff]; refine ⟨by ext i; simp [ζStar, Matrix.mulVec, dotProduct], ?_,
      continuousOn_pi.mpr fun i ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
        (hentry i j).mul continuousOn_const, fun x hx ↦ hasDerivWithinAt_pi.mpr fun i ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · ext i; exact i.elim0
      · have : NeZero n := ⟨hn.ne'⟩
        let I : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ∫ t in (-1 : ℝ)..1, (K t)⁻¹ i j
        change etaMinus + I *ᵥ (harmonicMeanMatrix K *ᵥ (etaPlus - etaMinus)) = etaPlus
        rw [Matrix.mulVec_mulVec, (harmonicMeanMatrix_inv_mul_eq_one hKc hKpos).2,
          Matrix.one_mulVec]; abel
    · change HasDerivWithinAt (fun y ↦ etaMinus i + ∑ j : Fin n,
        (∫ t in (-1 : ℝ)..y, (K t)⁻¹ i j) * c j) (∑ j : Fin n, (K x)⁻¹ i j * c j)
        (Set.Icc (-1 : ℝ) 1) x
      exact (HasDerivWithinAt.fun_sum fun j _ ↦
        (integral_Icc_hasDerivWithinAt (hentry i j) hx).mul_const (c j)).const_add _
  have hadm_parts := (isAdmMembraneForce_iff etaMinus etaPlus (ζStar, ζStar')).mp hζStar_adm
  dsimp only at hadm_parts
  have hKc_star : ∀ x ∈ Set.Icc (-1 : ℝ) 1, K x *ᵥ ζStar' x = c := fun x hx ↦ by
    change K x *ᵥ ((K x)⁻¹ *ᵥ c) = c
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hKpos x hx).det_pos.ne'.isUnit,
      Matrix.one_mulVec]
  have hζStar_val : membraneQuadFastRStar K ζStar' = membraneQuadEffDual K etaMinus etaPlus := by
    rw [membraneQuadFastRStar_def, intervalIntegral.integral_congr
        (g := fun x ↦ (1 / 2 : ℝ) * (ζStar' x ⬝ᵥ c)) fun x hx ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at hx; rw [hKc_star x hx],
      integral_Icc_eq_sub (f := fun x ↦ (1 / 2 : ℝ) * (ζStar x ⬝ᵥ c))
        (f' := fun x ↦ (1 / 2 : ℝ) * (ζStar' x ⬝ᵥ c))
        (fun x hx ↦ (HasDerivWithinAt.fun_sum fun i _ ↦
          (hasDerivWithinAt_pi.mp (hadm_parts.2.2.2 x hx) i).mul_const (c i)).const_mul _)
        (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ ↦
          (continuousOn_pi.mp hadm_parts.2.2.1 i).mul continuousOn_const)),
      hadm_parts.1, hadm_parts.2.1, membraneQuadEffDual_def, ← mul_sub, ← sub_dotProduct]
  refine ⟨⟨(ζStar, ζStar'), hζStar_adm, hζStar_val⟩, ?_⟩
  rintro _ ⟨⟨ζ, ζ'⟩, hadm_raw, rfl⟩; dsimp only
  have hadm := (isAdmMembraneForce_iff etaMinus etaPlus (ζ, ζ')).mp hadm_raw; dsimp only at hadm
  have hcross_cont : ContinuousOn (fun x ↦ (ζ' x - ζStar' x) ⬝ᵥ c) (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      ((continuousOn_pi.mp hadm.2.2.1 i).sub (continuousOn_pi.mp hadm_parts.2.2.1 i)).mul
        continuousOn_const
  have hcross_zero : (∫ x in (-1 : ℝ)..1, (ζ' x - ζStar' x) ⬝ᵥ c) = 0 := by
    rw [integral_Icc_eq_sub (f := fun x ↦ (ζ x - ζStar x) ⬝ᵥ c)
        (f' := fun x ↦ (ζ' x - ζStar' x) ⬝ᵥ c)
        (fun x hx ↦ HasDerivWithinAt.fun_sum fun i _ ↦
          ((hasDerivWithinAt_pi.mp (hadm.2.2.2 x hx) i).sub
            (hasDerivWithinAt_pi.mp (hadm_parts.2.2.2 x hx) i)).mul_const (c i)) hcross_cont,
      hadm.1, hadm.2.1, hadm_parts.1, hadm_parts.2.1, sub_self, sub_self, zero_dotProduct,
      sub_self]
  have hrem_int : IntervalIntegrable
      (fun x ↦ (1 / 2 : ℝ) * ((ζ' x - ζStar' x) ⬝ᵥ (K x *ᵥ (ζ' x - ζStar' x))))
      MeasureTheory.volume (-1) 1 := continuousOn_intervalIntegrable <|
    continuousOn_quadForm hKc (hadm.2.2.1.sub hadm_parts.2.2.1) (hadm.2.2.1.sub hadm_parts.2.2.1)
  have heq_int : membraneQuadFastRStar K ζ' =
      membraneQuadFastRStar K ζStar' + (∫ x in (-1 : ℝ)..1, (ζ' x - ζStar' x) ⬝ᵥ c) +
        ∫ x in (-1 : ℝ)..1, (1 / 2 : ℝ) * ((ζ' x - ζStar' x) ⬝ᵥ (K x *ᵥ (ζ' x - ζStar' x))) := by
    rw [membraneQuadFastRStar_def, membraneQuadFastRStar_def,
      intervalIntegral.integral_congr (g := fun x ↦
        (1 / 2 : ℝ) * (ζStar' x ⬝ᵥ (K x *ᵥ ζStar' x)) + ((ζ' x - ζStar' x) ⬝ᵥ c) +
          (1 / 2 : ℝ) * ((ζ' x - ζStar' x) ⬝ᵥ (K x *ᵥ (ζ' x - ζStar' x)))) fun x hx ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hx
        have hcross_symm : ζStar' x ⬝ᵥ (K x *ᵥ (ζ' x - ζStar' x)) = (ζ' x - ζStar' x) ⬝ᵥ c := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            (Matrix.isHermitian_iff_isSymm.mp (hKpos x hx).isHermitian).eq, hKc_star x hx,
            dotProduct_comm]
        conv_lhs => rw [show ζ' x = ζStar' x + (ζ' x - ζStar' x) by abel]
        dsimp only
        rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross_symm,
          dotProduct_comm (ζ' x - ζStar' x) (K x *ᵥ ζStar' x), hKc_star x hx,
          dotProduct_comm c (ζ' x - ζStar' x)]; ring,
      intervalIntegral.integral_add ((continuousOn_intervalIntegrable
        (continuousOn_quadForm hKc hadm_parts.2.2.1 hadm_parts.2.2.1)).add
        (continuousOn_intervalIntegrable hcross_cont)) hrem_int,
      intervalIntegral.integral_add (continuousOn_intervalIntegrable
        (continuousOn_quadForm hKc hadm_parts.2.2.1 hadm_parts.2.2.1))
        (continuousOn_intervalIntegrable hcross_cont)]
  have hrem_nn : 0 ≤ ∫ x in (-1 : ℝ)..1,
      (1 / 2 : ℝ) * ((ζ' x - ζStar' x) ⬝ᵥ (K x *ᵥ (ζ' x - ζStar' x))) :=
    intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦ mul_nonneg (by norm_num)
      (by simpa only [star_trivial] using
        (hKpos x hx).posSemidef.dotProduct_mulVec_nonneg (ζ' x - ζStar' x))
  linarith

/-- Exact `sInf` formula for the quadratic fast membrane dissipation over admissible
`C¹([-1, 1]; ℝⁿ)` paths. -/
theorem sInf_membraneQuadFastRStar_eq {n : ℕ} {K : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (K x).PosDef) (etaMinus etaPlus : Fin n → ℝ) :
    sInf ((fun p : (ℝ → Fin n → ℝ) × (ℝ → Fin n → ℝ) ↦ membraneQuadFastRStar K p.2) ''
        {p | IsAdmMembraneForce etaMinus etaPlus p}) =
      membraneQuadEffDual K etaMinus etaPlus :=
  (isLeast_membraneQuadFastRStar hKc hKpos etaMinus etaPlus).csInf_eq

end StaticFastQuadratic

/-! ### Otto Gradient-Structure Membrane Reduction -/

section OttoMembraneReduction

/-- Effective harmonic-mean mobility `K_eff = (∫_{-1}^1 (A(x) / K(x)) dx)⁻¹`. -/
def ottoMembraneKeff (K A : ℝ → ℝ) : ℝ := (∫ x in (-1 : ℝ)..1, A x / K x)⁻¹

theorem ottoMembraneKeff_def (K A : ℝ → ℝ) :
    ottoMembraneKeff K A = (∫ x in (-1 : ℝ)..1, A x / K x)⁻¹ := by rfl

theorem ottoMembraneKeff_pos {K A : ℝ → ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1)) (hAc : ContinuousOn A (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < K x) (hApos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < A x) :
    0 < ottoMembraneKeff K A :=
  ottoMembraneKeff_def K A ▸ inv_pos.mpr <| intervalIntegral.intervalIntegral_pos_of_pos_on
    (continuousOn_intervalIntegrable (hAc.div hKc fun x hx ↦ (hKpos x hx).ne'))
    (fun x hx ↦ div_pos (hApos x (Set.Ioo_subset_Icc_self hx))
      (hKpos x (Set.Ioo_subset_Icc_self hx))) (by norm_num)

/-- Fast Otto-structure B-function `B_{e, R_fast}(w, ζ)` evaluated on `w`, `v' = (A * w)'`,
and `ζ'`. -/
def ottoFastB (K A w v' ζ' : ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1,
    (1 / 2 : ℝ) * (K x * w x * (ζ' x) ^ 2 - (K x * w x / (A x * w x) ^ 2) * (v' x) ^ 2)

theorem ottoFastB_def (K A w v' ζ' : ℝ → ℝ) :
    ottoFastB K A w v' ζ' = ∫ x in (-1 : ℝ)..1, (1 / 2 : ℝ) *
      (K x * w x * (ζ' x) ^ 2 - (K x * w x / (A x * w x) ^ 2) * (v' x) ^ 2) := by rfl

/-- Effective cosh-type reduced dual dissipation potential
`R_Y^*(w₋, w₊; ζ₋, ζ₊) = K_eff √(A(-1) w₋ A(1) w₊) C^*(ζ₊ - ζ₋)`. -/
def ottoMembraneRStarY (K A : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus : ℝ) : ℝ :=
  ottoMembraneKeff K A * Real.sqrt (A (-1) * wMinus * (A 1 * wPlus)) *
    coshDissip (zetaPlus - zetaMinus)

theorem ottoMembraneRStarY_def (K A : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus : ℝ) :
    ottoMembraneRStarY K A wMinus wPlus zetaMinus zetaPlus =
      ottoMembraneKeff K A * Real.sqrt (A (-1) * wMinus * (A 1 * wPlus)) *
        coshDissip (zetaPlus - zetaMinus) := by rfl

/-- Explicit saddle-point value `J(w₋, w₊; ζ₋, ζ₊)` for the Otto membrane reduction. -/
def ottoMembraneVal (K A : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus : ℝ) : ℝ :=
  ottoMembraneRStarY K A wMinus wPlus zetaMinus zetaPlus - 2 * ottoMembraneKeff K A *
    (Real.sqrt (A 1 * wPlus) - Real.sqrt (A (-1) * wMinus)) ^ 2

theorem ottoMembraneVal_def (K A : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus : ℝ) :
    ottoMembraneVal K A wMinus wPlus zetaMinus zetaPlus =
      ottoMembraneRStarY K A wMinus wPlus zetaMinus zetaPlus - 2 * ottoMembraneKeff K A *
        (Real.sqrt (A 1 * wPlus) - Real.sqrt (A (-1) * wMinus)) ^ 2 := by rfl

/-- Admissible density pairs `(w, v')` with `v = A * w ∈ C¹([-1, 1])`, `w > 0` on `[-1, 1]`,
and `w(-1) = wMinus`, `w(1) = wPlus`. -/
def IsAdmOttoDensity (A : ℝ → ℝ) (wMinus wPlus : ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  p.1 (-1) = wMinus ∧ p.1 1 = wPlus ∧ (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < p.1 x) ∧
    ContinuousOn (fun x ↦ A x * p.1 x) (Set.Icc (-1 : ℝ) 1) ∧
    ContinuousOn p.2 (Set.Icc (-1 : ℝ) 1) ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ A t * p.1 t) (p.2 x) (Set.Icc (-1 : ℝ) 1) x

theorem isAdmOttoDensity_def (A : ℝ → ℝ) (wMinus wPlus : ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) :
    IsAdmOttoDensity A wMinus wPlus p = (p.1 (-1) = wMinus ∧ p.1 1 = wPlus ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < p.1 x) ∧
      ContinuousOn (fun x ↦ A x * p.1 x) (Set.Icc (-1 : ℝ) 1) ∧
      ContinuousOn p.2 (Set.Icc (-1 : ℝ) 1) ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        HasDerivWithinAt (fun t ↦ A t * p.1 t) (p.2 x) (Set.Icc (-1 : ℝ) 1) x) := by rfl

@[simp, grind =]
theorem isAdmOttoDensity_iff (A : ℝ → ℝ) (wMinus wPlus : ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) :
    IsAdmOttoDensity A wMinus wPlus p ↔
      p.1 (-1) = wMinus ∧ p.1 1 = wPlus ∧ (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < p.1 x) ∧
        ContinuousOn (fun x ↦ A x * p.1 x) (Set.Icc (-1 : ℝ) 1) ∧
        ContinuousOn p.2 (Set.Icc (-1 : ℝ) 1) ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          HasDerivWithinAt (fun t ↦ A t * p.1 t) (p.2 x) (Set.Icc (-1 : ℝ) 1) x := by
  rw [isAdmOttoDensity_def]

/-- Admissible driving-force pairs `(ζ, ζ')` with `ζ ∈ C¹([-1, 1])` and `ζ(-1) = zetaMinus`,
`ζ(1) = zetaPlus`. -/
def IsAdmOttoForce (zetaMinus zetaPlus : ℝ) (q : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  q.1 (-1) = zetaMinus ∧ q.1 1 = zetaPlus ∧ ContinuousOn q.2 (Set.Icc (-1 : ℝ) 1) ∧
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt q.1 (q.2 x) (Set.Icc (-1 : ℝ) 1) x

theorem isAdmOttoForce_def (zetaMinus zetaPlus : ℝ) (q : (ℝ → ℝ) × (ℝ → ℝ)) :
    IsAdmOttoForce zetaMinus zetaPlus q =
      (q.1 (-1) = zetaMinus ∧ q.1 1 = zetaPlus ∧ ContinuousOn q.2 (Set.Icc (-1 : ℝ) 1) ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt q.1 (q.2 x) (Set.Icc (-1 : ℝ) 1) x) := by rfl

@[simp, grind =]
theorem isAdmOttoForce_iff (zetaMinus zetaPlus : ℝ) (q : (ℝ → ℝ) × (ℝ → ℝ)) :
    IsAdmOttoForce zetaMinus zetaPlus q ↔
      q.1 (-1) = zetaMinus ∧ q.1 1 = zetaPlus ∧ ContinuousOn q.2 (Set.Icc (-1 : ℝ) 1) ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt q.1 (q.2 x) (Set.Icc (-1 : ℝ) 1) x := by
  rw [isAdmOttoForce_def]

/-- Transformed bilinear functional `I(v, η)`: under `v = A * w` and `η = √v * exp(-ζ/2)`,
`ottoFastB K A p.1 p.2 q.2 = -2 ∫_{-1}^1 (K / A) η' (v / η)' dx`. -/
theorem ottoFastB_transformed_I_eq {K A : ℝ → ℝ} {wMinus wPlus zetaMinus zetaPlus : ℝ}
    {p q : (ℝ → ℝ) × (ℝ → ℝ)} (hApos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < A x)
    (hp : IsAdmOttoDensity A wMinus wPlus p) (hq : IsAdmOttoForce zetaMinus zetaPlus q) :
    let v : ℝ → ℝ := fun x ↦ A x * p.1 x
    let η : ℝ → ℝ := fun x ↦ Real.sqrt (v x) * Real.exp (-q.1 x / 2)
    let η' : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * η x * (p.2 x / v x - q.2 x)
    let r : ℝ → ℝ := fun x ↦ v x / η x
    let r' : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * r x * (p.2 x / v x + q.2 x)
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt η (η' x) (Set.Icc (-1 : ℝ) 1) x) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt r (r' x) (Set.Icc (-1 : ℝ) 1) x) ∧
      ottoFastB K A p.1 p.2 q.2 = -2 * ∫ x in (-1 : ℝ)..1, (K x / A x) * η' x * r' x := by
  intro v η η' r r'
  have hp' := (isAdmOttoDensity_iff A wMinus wPlus p).mp hp
  have hq' := (isAdmOttoForce_iff zetaMinus zetaPlus q).mp hq
  have hη_deriv : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt η (η' x) (Set.Icc (-1 : ℝ) 1) x := fun x hx ↦ by
    have hAp := mul_pos (hApos x hx) (hp'.2.2.1 x hx)
    refine (((hp'.2.2.2.2.2 x hx).sqrt hAp.ne').mul
      ((hq'.2.2.2 x hx).neg.div_const 2).exp).congr_deriv ?_
    dsimp only [η', η, v]; rw [Pi.neg_apply]
    field_simp [(Real.sqrt_pos.mpr hAp).ne', hAp.ne', (hApos x hx).ne', (hp'.2.2.1 x hx).ne']
    rw [Real.sq_sqrt hAp.le]; ring
  have hr_deriv : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasDerivWithinAt r (r' x) (Set.Icc (-1 : ℝ) 1) x := fun x hx ↦ by
    have hv_pos : 0 < v x := mul_pos (hApos x hx) (hp'.2.2.1 x hx)
    have hη_pos : 0 < η x := mul_pos (Real.sqrt_pos.mpr hv_pos) (Real.exp_pos _)
    refine ((hp'.2.2.2.2.2 x hx).fun_div (hη_deriv x hx) hη_pos.ne').congr_deriv ?_
    dsimp only [r', r, η']; field_simp [hv_pos.ne', hη_pos.ne']; ring
  refine ⟨hη_deriv, hr_deriv, ?_⟩
  rw [ottoFastB_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by norm_num)] at hx
  have hv_pos : 0 < v x := mul_pos (hApos x hx) (hp'.2.2.1 x hx)
  have hη_ne : η x ≠ 0 := (mul_pos (Real.sqrt_pos.mpr hv_pos) (Real.exp_pos _)).ne'
  dsimp only [η', r', r, v]
  field_simp [(hApos x hx).ne', (hp'.2.2.1 x hx).ne', hv_pos.ne', hη_ne]; ring

private lemma convex_comb_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < a + (b - a) * t := by
  nlinarith [lt_min ha hb, min_le_left a b, min_le_right a b]

private lemma sqrt_exp_half_mul {r : ℝ} (z : ℝ) (hr : 0 ≤ r) :
    (Real.sqrt r * Real.exp (-z / 2)) * (Real.sqrt r * Real.exp (z / 2)) = r := by
  rw [mul_mul_mul_comm, Real.mul_self_sqrt hr, ← Real.exp_add, show -z / 2 + z / 2 = 0 by ring,
    Real.exp_zero, mul_one]

private lemma log_sqrt_exp_half_div {r : ℝ} (z : ℝ) (hr : 0 < r) :
    Real.log ((Real.sqrt r * Real.exp (z / 2)) / (Real.sqrt r * Real.exp (-z / 2))) = z := by
  rw [mul_div_mul_left _ _ (Real.sqrt_pos.mpr hr).ne', ← Real.exp_sub,
    show z / 2 - -z / 2 = z by ring, Real.log_exp]

/-- Normalized harmonic-resistance coordinate `θ(x) = K_eff ∫_{-1}^x (A(t) / K(t)) dt`. -/
def ottoSaddleTheta (K A : ℝ → ℝ) (x : ℝ) : ℝ :=
  ottoMembraneKeff K A * ∫ t in (-1 : ℝ)..x, A t / K t

theorem ottoSaddleTheta_def (K A : ℝ → ℝ) (x : ℝ) :
    ottoSaddleTheta K A x = ottoMembraneKeff K A * ∫ t in (-1 : ℝ)..x, A t / K t := by rfl

/-- Optimal transformed coordinate `η_*(x)` interpolating linearly in `θ(x)`. -/
def ottoSaddleEta (K A : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) : ℝ :=
  Real.sqrt (A (-1) * wMinus) * Real.exp (-zetaMinus / 2) +
    (Real.sqrt (A 1 * wPlus) * Real.exp (-zetaPlus / 2) -
      Real.sqrt (A (-1) * wMinus) * Real.exp (-zetaMinus / 2)) * ottoSaddleTheta K A x

theorem ottoSaddleEta_def (K A : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) :
    ottoSaddleEta K A wMinus wPlus zetaMinus zetaPlus x =
      Real.sqrt (A (-1) * wMinus) * Real.exp (-zetaMinus / 2) +
        (Real.sqrt (A 1 * wPlus) * Real.exp (-zetaPlus / 2) - Real.sqrt (A (-1) * wMinus) *
          Real.exp (-zetaMinus / 2)) * ottoSaddleTheta K A x := by rfl

/-- Derivative `η'_*(x)` of `ottoSaddleEta`. -/
def ottoSaddleEtaDeriv (K A : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) : ℝ :=
  (Real.sqrt (A 1 * wPlus) * Real.exp (-zetaPlus / 2) - Real.sqrt (A (-1) * wMinus) *
    Real.exp (-zetaMinus / 2)) * (ottoMembraneKeff K A * (A x / K x))

theorem ottoSaddleEtaDeriv_def (K A : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) :
    ottoSaddleEtaDeriv K A wMinus wPlus zetaMinus zetaPlus x =
      (Real.sqrt (A 1 * wPlus) * Real.exp (-zetaPlus / 2) - Real.sqrt (A (-1) * wMinus) *
        Real.exp (-zetaMinus / 2)) * (ottoMembraneKeff K A * (A x / K x)) := by rfl

/-- Optimal conjugate coordinate `q_*(x) = v_*(x) / η_*(x)` interpolating linearly in `θ(x)`. -/
def ottoSaddleQ (K A : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) : ℝ :=
  Real.sqrt (A (-1) * wMinus) * Real.exp (zetaMinus / 2) +
    (Real.sqrt (A 1 * wPlus) * Real.exp (zetaPlus / 2) -
      Real.sqrt (A (-1) * wMinus) * Real.exp (zetaMinus / 2)) * ottoSaddleTheta K A x

theorem ottoSaddleQ_def (K A : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) :
    ottoSaddleQ K A wMinus wPlus zetaMinus zetaPlus x =
      Real.sqrt (A (-1) * wMinus) * Real.exp (zetaMinus / 2) +
        (Real.sqrt (A 1 * wPlus) * Real.exp (zetaPlus / 2) - Real.sqrt (A (-1) * wMinus) *
          Real.exp (zetaMinus / 2)) * ottoSaddleTheta K A x := by rfl

/-- Derivative `q'_*(x)` of `ottoSaddleQ`. -/
def ottoSaddleQDeriv (K A : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) : ℝ :=
  (Real.sqrt (A 1 * wPlus) * Real.exp (zetaPlus / 2) - Real.sqrt (A (-1) * wMinus) *
    Real.exp (zetaMinus / 2)) * (ottoMembraneKeff K A * (A x / K x))

theorem ottoSaddleQDeriv_def (K A : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) :
    ottoSaddleQDeriv K A wMinus wPlus zetaMinus zetaPlus x =
      (Real.sqrt (A 1 * wPlus) * Real.exp (zetaPlus / 2) - Real.sqrt (A (-1) * wMinus) *
        Real.exp (zetaMinus / 2)) * (ottoMembraneKeff K A * (A x / K x)) := by rfl

/-- Optimal saddle density `w_*(x) = η_*(x) q_*(x) / A(x)`. -/
def ottoSaddleW (K A : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) : ℝ :=
  ottoSaddleEta K A wMinus wPlus zetaMinus zetaPlus x *
    ottoSaddleQ K A wMinus wPlus zetaMinus zetaPlus x / A x

theorem ottoSaddleW_def (K A : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) :
    ottoSaddleW K A wMinus wPlus zetaMinus zetaPlus x =
      ottoSaddleEta K A wMinus wPlus zetaMinus zetaPlus x *
        ottoSaddleQ K A wMinus wPlus zetaMinus zetaPlus x / A x := by rfl

/-- Derivative `v'_*(x) = (A w_*)'(x) = η'_*(x) q_*(x) + η_*(x) q'_*(x)`. -/
def ottoSaddleVDeriv (K A : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) : ℝ :=
  ottoSaddleEtaDeriv K A wMinus wPlus zetaMinus zetaPlus x *
    ottoSaddleQ K A wMinus wPlus zetaMinus zetaPlus x +
  ottoSaddleEta K A wMinus wPlus zetaMinus zetaPlus x *
    ottoSaddleQDeriv K A wMinus wPlus zetaMinus zetaPlus x

theorem ottoSaddleVDeriv_def (K A : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) :
    ottoSaddleVDeriv K A wMinus wPlus zetaMinus zetaPlus x =
      ottoSaddleEtaDeriv K A wMinus wPlus zetaMinus zetaPlus x * ottoSaddleQ K A wMinus wPlus
          zetaMinus zetaPlus x + ottoSaddleEta K A wMinus wPlus zetaMinus zetaPlus x *
        ottoSaddleQDeriv K A wMinus wPlus zetaMinus zetaPlus x := by rfl

/-- Optimal saddle force `ζ_*(x) = log(q_*(x) / η_*(x))`. -/
def ottoSaddleZeta (K A : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) : ℝ :=
  Real.log (ottoSaddleQ K A wMinus wPlus zetaMinus zetaPlus x /
    ottoSaddleEta K A wMinus wPlus zetaMinus zetaPlus x)

theorem ottoSaddleZeta_def (K A : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) :
    ottoSaddleZeta K A wMinus wPlus zetaMinus zetaPlus x =
      Real.log (ottoSaddleQ K A wMinus wPlus zetaMinus zetaPlus x /
        ottoSaddleEta K A wMinus wPlus zetaMinus zetaPlus x) := by rfl

/-- Derivative `ζ'_*(x) = q'_*(x) / q_*(x) - η'_*(x) / η_*(x)`. -/
def ottoSaddleZetaDeriv (K A : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) : ℝ :=
  ottoSaddleQDeriv K A wMinus wPlus zetaMinus zetaPlus x /
    ottoSaddleQ K A wMinus wPlus zetaMinus zetaPlus x -
  ottoSaddleEtaDeriv K A wMinus wPlus zetaMinus zetaPlus x /
    ottoSaddleEta K A wMinus wPlus zetaMinus zetaPlus x

theorem ottoSaddleZetaDeriv_def (K A : ℝ → ℝ) (wMinus wPlus zetaMinus zetaPlus x : ℝ) :
    ottoSaddleZetaDeriv K A wMinus wPlus zetaMinus zetaPlus x =
      ottoSaddleQDeriv K A wMinus wPlus zetaMinus zetaPlus x / ottoSaddleQ K A wMinus wPlus
          zetaMinus zetaPlus x - ottoSaddleEtaDeriv K A wMinus wPlus zetaMinus zetaPlus x /
        ottoSaddleEta K A wMinus wPlus zetaMinus zetaPlus x := by rfl

private lemma ottoSaddleEtaDeriv_mul_ratio (K A : ℝ → ℝ)
    (wMinus wPlus zetaMinus zetaPlus : ℝ) {x : ℝ} (hAx : A x ≠ 0) (hKx : K x ≠ 0) :
    (K x / A x) * ottoSaddleEtaDeriv K A wMinus wPlus zetaMinus zetaPlus x =
      ottoMembraneKeff K A * (Real.sqrt (A 1 * wPlus) * Real.exp (-zetaPlus / 2) -
        Real.sqrt (A (-1) * wMinus) * Real.exp (-zetaMinus / 2)) := by
  rw [ottoSaddleEtaDeriv_def]; field_simp [hAx, hKx]

private lemma ottoSaddleQDeriv_mul_ratio (K A : ℝ → ℝ)
    (wMinus wPlus zetaMinus zetaPlus : ℝ) {x : ℝ} (hAx : A x ≠ 0) (hKx : K x ≠ 0) :
    (K x / A x) * ottoSaddleQDeriv K A wMinus wPlus zetaMinus zetaPlus x =
      ottoMembraneKeff K A * (Real.sqrt (A 1 * wPlus) * Real.exp (zetaPlus / 2) -
        Real.sqrt (A (-1) * wMinus) * Real.exp (zetaMinus / 2)) := by
  rw [ottoSaddleQDeriv_def]; field_simp [hAx, hKx]

private lemma ottoSaddleTheta_props {K A : ℝ → ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1)) (hAc : ContinuousOn A (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < K x) (hApos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < A x) :
    ottoSaddleTheta K A (-1) = 0 ∧ ottoSaddleTheta K A 1 = 1 ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ ottoSaddleTheta K A x ∧ ottoSaddleTheta K A x ≤ 1) ∧
      ContinuousOn (ottoSaddleTheta K A) (Set.Icc (-1 : ℝ) 1) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt (ottoSaddleTheta K A)
        (ottoMembraneKeff K A * (A x / K x)) (Set.Icc (-1 : ℝ) 1) x := by
  have hratio_cont : ContinuousOn (fun t ↦ A t / K t) (Set.Icc (-1 : ℝ) 1) :=
    hAc.div hKc fun x hx ↦ (hKpos x hx).ne'
  have hkeff_pos := ottoMembraneKeff_pos hKc hAc hKpos hApos
  have hint_pos := intervalIntegral.intervalIntegral_pos_of_pos_on
    (continuousOn_intervalIntegrable hratio_cont) (fun x hx ↦ div_pos
      (hApos x (Set.Ioo_subset_Icc_self hx)) (hKpos x (Set.Ioo_subset_Icc_self hx))) (by norm_num)
  have h1 : ottoSaddleTheta K A 1 = 1 := by
    rw [ottoSaddleTheta_def, ottoMembraneKeff_def, inv_mul_cancel₀ hint_pos.ne']
  have hderiv : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt (ottoSaddleTheta K A)
      (ottoMembraneKeff K A * (A x / K x)) (Set.Icc (-1 : ℝ) 1) x := fun x hx ↦ by
    rw [funext (ottoSaddleTheta_def K A)]
    exact (integral_Icc_hasDerivWithinAt hratio_cont hx).const_mul (ottoMembraneKeff K A)
  refine ⟨by rw [ottoSaddleTheta_def, intervalIntegral.integral_same, mul_zero], h1,
    fun x hx ↦ ?_, fun x hx ↦ (hderiv x hx).continuousWithinAt, hderiv⟩
  have h0 : 0 ≤ ∫ t in (-1 : ℝ)..x, A t / K t := intervalIntegral.integral_nonneg hx.1
    fun t ht ↦ div_nonneg (hApos t ⟨ht.1, ht.2.trans hx.2⟩).le
      (hKpos t ⟨ht.1, ht.2.trans hx.2⟩).le
  have hr : 0 ≤ ∫ t in x..1, A t / K t := intervalIntegral.integral_nonneg hx.2
    fun t ht ↦ div_nonneg (hApos t ⟨hx.1.trans ht.1, ht.2⟩).le
      (hKpos t ⟨hx.1.trans ht.1, ht.2⟩).le
  have hadd : (∫ t in (-1 : ℝ)..x, A t / K t) + (∫ t in x..1, A t / K t) =
      ∫ t in (-1 : ℝ)..1, A t / K t := intervalIntegral.integral_add_adjacent_intervals
    ((hratio_cont.mono (Set.Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1)
    ((hratio_cont.mono (Set.Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc hx.2)
  refine ⟨mul_nonneg hkeff_pos.le h0, ?_⟩
  rw [← h1, ottoSaddleTheta_def, ottoSaddleTheta_def]
  exact mul_le_mul_of_nonneg_left (by linarith) hkeff_pos.le

private lemma ottoSaddle_lin_props {K A : ℝ → ℝ} (c₀ c₁ : ℝ)
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1)) (hAc : ContinuousOn A (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < K x) (hApos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < A x)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    let f : ℝ → ℝ := fun x ↦ c₀ + (c₁ - c₀) * ottoSaddleTheta K A x
    let f' : ℝ → ℝ := fun x ↦ (c₁ - c₀) * (ottoMembraneKeff K A * (A x / K x))
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < f x) ∧ ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
      ContinuousOn f' (Set.Icc (-1 : ℝ) 1) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt f (f' x) (Set.Icc (-1 : ℝ) 1) x := by
  obtain ⟨_, _, hθb, hθc, hθd⟩ := ottoSaddleTheta_props hKc hAc hKpos hApos
  exact ⟨fun x hx ↦ convex_comb_pos hc₀ hc₁ (hθb x hx).1 (hθb x hx).2,
    continuousOn_const.add (continuousOn_const.mul hθc),
    continuousOn_const.mul (continuousOn_const.mul (hAc.div hKc fun x hx ↦ (hKpos x hx).ne')),
    fun x hx ↦ ((hθd x hx).const_mul _).const_add _⟩

private lemma ottoSaddleEtaQ_props {K A : ℝ → ℝ} {wMinus wPlus : ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1)) (hAc : ContinuousOn A (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < K x) (hApos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < A x)
    (hwMinus : 0 < wMinus) (hwPlus : 0 < wPlus) (zetaMinus zetaPlus : ℝ) :
    let etaStar := ottoSaddleEta K A wMinus wPlus zetaMinus zetaPlus
    let etaStar' := ottoSaddleEtaDeriv K A wMinus wPlus zetaMinus zetaPlus
    let qStar := ottoSaddleQ K A wMinus wPlus zetaMinus zetaPlus
    let qStar' := ottoSaddleQDeriv K A wMinus wPlus zetaMinus zetaPlus
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < etaStar x ∧ 0 < qStar x) ∧
      ContinuousOn etaStar (Set.Icc (-1 : ℝ) 1) ∧ ContinuousOn qStar (Set.Icc (-1 : ℝ) 1) ∧
      ContinuousOn etaStar' (Set.Icc (-1 : ℝ) 1) ∧ ContinuousOn qStar' (Set.Icc (-1 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt etaStar (etaStar' x) (Set.Icc (-1 : ℝ) 1) x) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt qStar (qStar' x) (Set.Icc (-1 : ℝ) 1) x) := by
  have hAm := mul_pos (hApos (-1) ⟨le_rfl, by norm_num⟩) hwMinus
  have hAp := mul_pos (hApos 1 ⟨by norm_num, le_rfl⟩) hwPlus
  obtain ⟨hηp, hηc, hη'c, hηd⟩ := ottoSaddle_lin_props
    (Real.sqrt (A (-1) * wMinus) * Real.exp (-zetaMinus / 2))
    (Real.sqrt (A 1 * wPlus) * Real.exp (-zetaPlus / 2)) hKc hAc hKpos hApos
    (mul_pos (Real.sqrt_pos.mpr hAm) (Real.exp_pos _))
    (mul_pos (Real.sqrt_pos.mpr hAp) (Real.exp_pos _))
  obtain ⟨hqp, hqc, hq'c, hqd⟩ := ottoSaddle_lin_props
    (Real.sqrt (A (-1) * wMinus) * Real.exp (zetaMinus / 2))
    (Real.sqrt (A 1 * wPlus) * Real.exp (zetaPlus / 2)) hKc hAc hKpos hApos
    (mul_pos (Real.sqrt_pos.mpr hAm) (Real.exp_pos _))
    (mul_pos (Real.sqrt_pos.mpr hAp) (Real.exp_pos _))
  simp_rw [← funext (ottoSaddleEta_def K A wMinus wPlus zetaMinus zetaPlus)] at hηp hηc hηd
  simp_rw [← funext (ottoSaddleEtaDeriv_def K A wMinus wPlus zetaMinus zetaPlus)] at hη'c hηd
  simp_rw [← funext (ottoSaddleQ_def K A wMinus wPlus zetaMinus zetaPlus)] at hqp hqc hqd
  simp_rw [← funext (ottoSaddleQDeriv_def K A wMinus wPlus zetaMinus zetaPlus)] at hq'c hqd
  exact ⟨fun x hx ↦ ⟨hηp x hx, hqp x hx⟩, hηc, hqc, hη'c, hq'c, hηd, hqd⟩

/-- Admissibility of the optimal density pair `(ottoSaddleW, ottoSaddleVDeriv)`. -/
theorem isAdmOttoDensity_ottoSaddle {K A : ℝ → ℝ} {wMinus wPlus : ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1)) (hAc : ContinuousOn A (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < K x) (hApos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < A x)
    (hwMinus : 0 < wMinus) (hwPlus : 0 < wPlus) (zetaMinus zetaPlus : ℝ) :
    IsAdmOttoDensity A wMinus wPlus
      (ottoSaddleW K A wMinus wPlus zetaMinus zetaPlus,
        ottoSaddleVDeriv K A wMinus wPlus zetaMinus zetaPlus) := by
  obtain ⟨hm1, h1, _, _, _⟩ := ottoSaddleTheta_props hKc hAc hKpos hApos
  obtain ⟨hpos, hη_cont, hq_cont, hη'_cont, hq'_cont, hη_deriv, hq_deriv⟩ :=
    ottoSaddleEtaQ_props hKc hAc hKpos hApos hwMinus hwPlus zetaMinus zetaPlus
  rw [isAdmOttoDensity_iff]; dsimp only
  have hv_eq : Set.EqOn (fun x ↦ A x * ottoSaddleW K A wMinus wPlus zetaMinus zetaPlus x)
      (fun x ↦ ottoSaddleEta K A wMinus wPlus zetaMinus zetaPlus x *
        ottoSaddleQ K A wMinus wPlus zetaMinus zetaPlus x) (Set.Icc (-1 : ℝ) 1) := fun x hx ↦ by
    dsimp only; rw [ottoSaddleW_def, mul_div_cancel₀ _ (hApos x hx).ne']
  refine ⟨?_, ?_, fun x hx ↦ div_pos (mul_pos (hpos x hx).1 (hpos x hx).2) (hApos x hx),
    (hη_cont.mul hq_cont).congr hv_eq, ?_, fun x hx ↦ ?_⟩
  · have hAm := hApos (-1) ⟨le_rfl, by norm_num⟩
    simp only [ottoSaddleW_def, ottoSaddleEta_def, ottoSaddleQ_def, hm1, mul_zero, add_zero]
    rw [sqrt_exp_half_mul zetaMinus (mul_pos hAm hwMinus).le, mul_div_cancel_left₀ _ hAm.ne']
  · have hAp := hApos 1 ⟨by norm_num, le_rfl⟩
    simp only [ottoSaddleW_def, ottoSaddleEta_def, ottoSaddleQ_def, h1, mul_one, add_sub_cancel]
    rw [sqrt_exp_half_mul zetaPlus (mul_pos hAp hwPlus).le, mul_div_cancel_left₀ _ hAp.ne']
  · rw [funext (ottoSaddleVDeriv_def K A wMinus wPlus zetaMinus zetaPlus)]
    exact (hη'_cont.mul hq_cont).add (hη_cont.mul hq'_cont)
  · have hmul := (hη_deriv x hx).mul (hq_deriv x hx)
    rw [← ottoSaddleVDeriv_def] at hmul; exact hmul.congr hv_eq (hv_eq hx)

/-- Admissibility of the optimal force pair `(ottoSaddleZeta, ottoSaddleZetaDeriv)`. -/
theorem isAdmOttoForce_ottoSaddle {K A : ℝ → ℝ} {wMinus wPlus : ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1)) (hAc : ContinuousOn A (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < K x) (hApos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < A x)
    (hwMinus : 0 < wMinus) (hwPlus : 0 < wPlus) (zetaMinus zetaPlus : ℝ) :
    IsAdmOttoForce zetaMinus zetaPlus
      (ottoSaddleZeta K A wMinus wPlus zetaMinus zetaPlus,
        ottoSaddleZetaDeriv K A wMinus wPlus zetaMinus zetaPlus) := by
  obtain ⟨hm1, h1, _, _, _⟩ := ottoSaddleTheta_props hKc hAc hKpos hApos
  obtain ⟨hpos, hη_cont, hq_cont, hη'_cont, hq'_cont, hη_deriv, hq_deriv⟩ :=
    ottoSaddleEtaQ_props hKc hAc hKpos hApos hwMinus hwPlus zetaMinus zetaPlus
  rw [isAdmOttoForce_iff]; dsimp only; refine ⟨?_, ?_, ?_, fun x hx ↦ ?_⟩
  · simp only [ottoSaddleZeta_def, ottoSaddleQ_def, ottoSaddleEta_def, hm1, mul_zero, add_zero]
    exact log_sqrt_exp_half_div zetaMinus (mul_pos (hApos (-1) ⟨le_rfl, by norm_num⟩) hwMinus)
  · simp only [ottoSaddleZeta_def, ottoSaddleQ_def, ottoSaddleEta_def, h1, mul_one,
      add_sub_cancel]
    exact log_sqrt_exp_half_div zetaPlus (mul_pos (hApos 1 ⟨by norm_num, le_rfl⟩) hwPlus)
  · rw [funext (ottoSaddleZetaDeriv_def K A wMinus wPlus zetaMinus zetaPlus)]
    exact (hq'_cont.div hq_cont fun x hx ↦ (hpos x hx).2.ne').sub
      (hη'_cont.div hη_cont fun x hx ↦ (hpos x hx).1.ne')
  · rw [funext (ottoSaddleZeta_def K A wMinus wPlus zetaMinus zetaPlus)]
    refine (((hq_deriv x hx).fun_div (hη_deriv x hx) (hpos x hx).1.ne').log
      (div_pos (hpos x hx).2 (hpos x hx).1).ne').congr_deriv ?_
    rw [ottoSaddleZetaDeriv_def]; field_simp [(hpos x hx).2.ne', (hpos x hx).1.ne']

private lemma continuousOn_ottoFastB_integrand {K A : ℝ → ℝ} {wMinus wPlus : ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1)) (hAc : ContinuousOn A (Set.Icc (-1 : ℝ) 1))
    (hApos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < A x)
    {p : (ℝ → ℝ) × (ℝ → ℝ)} (hp : IsAdmOttoDensity A wMinus wPlus p)
    {ζ' : ℝ → ℝ} (hζ' : ContinuousOn ζ' (Set.Icc (-1 : ℝ) 1)) :
    ContinuousOn (fun x ↦ (1 / 2 : ℝ) * (K x * p.1 x * (ζ' x) ^ 2 -
      (K x * p.1 x / (A x * p.1 x) ^ 2) * (p.2 x) ^ 2)) (Set.Icc (-1 : ℝ) 1) := by
  have hp' := (isAdmOttoDensity_iff A wMinus wPlus p).mp hp
  have hw_cont : ContinuousOn p.1 (Set.Icc (-1 : ℝ) 1) :=
    (hp'.2.2.2.1.div hAc fun x hx ↦ (hApos x hx).ne').congr fun x hx ↦ by
      change p.1 x = (A x * p.1 x) / A x; rw [mul_div_cancel_left₀ _ (hApos x hx).ne']
  exact continuousOn_const.mul (((hKc.mul hw_cont).mul (hζ'.pow 2)).sub
    (((hKc.mul hw_cont).div (hp'.2.2.2.1.pow 2) fun x hx ↦
      pow_ne_zero 2 (mul_pos (hApos x hx) (hp'.2.2.1 x hx)).ne').mul (hp'.2.2.2.2.1.pow 2)))

/-- Exact evaluation of `ottoFastB` at the saddle witness `(w_*, v'_*, ζ_*, ζ'_*)`. -/
theorem ottoFastB_saddle_eval {K A : ℝ → ℝ} {wMinus wPlus : ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1)) (hAc : ContinuousOn A (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < K x) (hApos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < A x)
    (hwMinus : 0 < wMinus) (hwPlus : 0 < wPlus) (zetaMinus zetaPlus : ℝ) :
    ottoFastB K A (ottoSaddleW K A wMinus wPlus zetaMinus zetaPlus)
        (ottoSaddleVDeriv K A wMinus wPlus zetaMinus zetaPlus)
        (ottoSaddleZetaDeriv K A wMinus wPlus zetaMinus zetaPlus) =
      ottoMembraneVal K A wMinus wPlus zetaMinus zetaPlus := by
  let qStar := ottoSaddleQ K A wMinus wPlus zetaMinus zetaPlus
  let qStar' := ottoSaddleQDeriv K A wMinus wPlus zetaMinus zetaPlus
  let wStar := ottoSaddleW K A wMinus wPlus zetaMinus zetaPlus
  let vStar' := ottoSaddleVDeriv K A wMinus wPlus zetaMinus zetaPlus
  let ζStar' := ottoSaddleZetaDeriv K A wMinus wPlus zetaMinus zetaPlus
  obtain ⟨hm1, h1, _, _, _⟩ := ottoSaddleTheta_props hKc hAc hKpos hApos
  obtain ⟨hpos, _, _, _, hq'_cont, _, hq_deriv⟩ :=
    ottoSaddleEtaQ_props hKc hAc hKpos hApos hwMinus hwPlus zetaMinus zetaPlus
  let ηMinus := Real.sqrt (A (-1) * wMinus) * Real.exp (-zetaMinus / 2)
  let ηPlus := Real.sqrt (A 1 * wPlus) * Real.exp (-zetaPlus / 2)
  let qMinus := Real.sqrt (A (-1) * wMinus) * Real.exp (zetaMinus / 2)
  let qPlus := Real.sqrt (A 1 * wPlus) * Real.exp (zetaPlus / 2)
  have hcongr : ottoFastB K A wStar vStar' ζStar' =
      -2 * (ottoMembraneKeff K A * (ηPlus - ηMinus)) * ∫ x in (-1 : ℝ)..1, qStar' x := by
    rw [ottoFastB_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hc := ottoSaddleEtaDeriv_mul_ratio K A wMinus wPlus zetaMinus zetaPlus
      (hApos x hx).ne' (hKpos x hx).ne'
    dsimp only [wStar, vStar', ζStar', qStar', ηMinus, ηPlus] at hc ⊢
    rw [ottoSaddleW_def, ottoSaddleVDeriv_def, ottoSaddleZetaDeriv_def, ← hc]
    field_simp [(hApos x hx).ne', (hpos x hx).1.ne', (hpos x hx).2.ne']; ring
  have hftc : (∫ x in (-1 : ℝ)..1, qStar' x) = qPlus - qMinus := by
    rw [integral_Icc_eq_sub hq_deriv hq'_cont]; change qStar 1 - qStar (-1) = qPlus - qMinus
    simp only [qStar, qMinus, qPlus, ottoSaddleQ_def, hm1, h1, mul_zero, add_zero, mul_one,
      add_sub_cancel]
  have hAm := (mul_pos (hApos (-1) ⟨le_rfl, by norm_num⟩) hwMinus).le
  have hAp := (mul_pos (hApos 1 ⟨by norm_num, le_rfl⟩) hwPlus).le
  have he1 : Real.exp (-zetaMinus / 2) * Real.exp (zetaPlus / 2) =
      Real.exp ((zetaPlus - zetaMinus) / 2) := by rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-zetaPlus / 2) * Real.exp (zetaMinus / 2) =
      Real.exp (-((zetaPlus - zetaMinus) / 2)) := by rw [← Real.exp_add]; congr 1; ring
  have hprod_eval : (ηPlus - ηMinus) * (qPlus - qMinus) = A 1 * wPlus + A (-1) * wMinus -
      Real.sqrt (A (-1) * wMinus * (A 1 * wPlus)) *
        (Real.exp ((zetaPlus - zetaMinus) / 2) + Real.exp (-((zetaPlus - zetaMinus) / 2))) := by
    dsimp only [ηMinus, ηPlus, qMinus, qPlus]
    linear_combination sqrt_exp_half_mul zetaPlus hAp + sqrt_exp_half_mul zetaMinus hAm -
      Real.sqrt (A (-1) * wMinus * (A 1 * wPlus)) * (he1 + he2) -
      (Real.exp (-zetaMinus / 2) * Real.exp (zetaPlus / 2) +
        Real.exp (-zetaPlus / 2) * Real.exp (zetaMinus / 2)) * (Real.sqrt_mul hAm _).symm
  have hdiff_sq : (Real.sqrt (A 1 * wPlus) - Real.sqrt (A (-1) * wMinus)) ^ 2 =
      A 1 * wPlus - 2 * Real.sqrt (A (-1) * wMinus * (A 1 * wPlus)) + A (-1) * wMinus := by
    rw [sub_sq, Real.sq_sqrt hAp, Real.sq_sqrt hAm, mul_assoc 2,
      mul_comm (Real.sqrt (A 1 * wPlus)), ← Real.sqrt_mul hAm]
  rw [hcongr, hftc, ottoMembraneVal_def, ottoMembraneRStarY_def, coshDissip_def, Real.cosh_eq]
  linear_combination -2 * ottoMembraneKeff K A * hprod_eval + 2 * ottoMembraneKeff K A * hdiff_sq

/-- Upper bound for `ottoFastB` over admissible densities `p`, with explicit nonpositive remainder
integral in `u = (A * p.1) / v_*`. -/
theorem ottoFastB_le_saddle {K A : ℝ → ℝ} {wMinus wPlus : ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1)) (hAc : ContinuousOn A (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < K x) (hApos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < A x)
    (hwMinus : 0 < wMinus) (hwPlus : 0 < wPlus) (zetaMinus zetaPlus : ℝ)
    {p : (ℝ → ℝ) × (ℝ → ℝ)} (hp : IsAdmOttoDensity A wMinus wPlus p) :
    let etaStar := ottoSaddleEta K A wMinus wPlus zetaMinus zetaPlus
    let qStar := ottoSaddleQ K A wMinus wPlus zetaMinus zetaPlus
    let vStar : ℝ → ℝ := fun x ↦ etaStar x * qStar x
    let vStar' := ottoSaddleVDeriv K A wMinus wPlus zetaMinus zetaPlus
    let ζStar' := ottoSaddleZetaDeriv K A wMinus wPlus zetaMinus zetaPlus
    let u : ℝ → ℝ := fun x ↦ A x * p.1 x / vStar x
    let u' : ℝ → ℝ := fun x ↦ (p.2 x * vStar x - A x * p.1 x * vStar' x) / (vStar x) ^ 2
    ottoFastB K A p.1 p.2 ζStar' = ottoMembraneVal K A wMinus wPlus zetaMinus zetaPlus -
        ∫ x in (-1 : ℝ)..1, (1 / 2 : ℝ) * (K x / A x) * vStar x * ((u' x) ^ 2 / u x) ∧
      ottoFastB K A p.1 p.2 ζStar' ≤ ottoMembraneVal K A wMinus wPlus zetaMinus zetaPlus := by
  intro etaStar qStar vStar vStar' ζStar' u u'
  have hp' := (isAdmOttoDensity_iff A wMinus wPlus p).mp hp
  have hsaddle_w :=
    isAdmOttoDensity_ottoSaddle hKc hAc hKpos hApos hwMinus hwPlus zetaMinus zetaPlus
  have hsaddle_w' := (isAdmOttoDensity_iff A wMinus wPlus _).mp hsaddle_w
  have hsaddle_ζ' := (isAdmOttoForce_iff zetaMinus zetaPlus _).mp
    (isAdmOttoForce_ottoSaddle hKc hAc hKpos hApos hwMinus hwPlus zetaMinus zetaPlus)
  dsimp only at hsaddle_w' hsaddle_ζ'
  obtain ⟨hpos, hη_cont, hq_cont, _, _, hη_deriv, hq_deriv⟩ :=
    ottoSaddleEtaQ_props hKc hAc hKpos hApos hwMinus hwPlus zetaMinus zetaPlus
  have hvStar_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < vStar x :=
    fun x hx ↦ mul_pos (hpos x hx).1 (hpos x hx).2
  have hvStar_cont : ContinuousOn vStar (Set.Icc (-1 : ℝ) 1) := hη_cont.mul hq_cont
  have hu_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < u x :=
    fun x hx ↦ div_pos (mul_pos (hApos x hx) (hp'.2.2.1 x hx)) (hvStar_pos x hx)
  have hu_cont : ContinuousOn u (Set.Icc (-1 : ℝ) 1) :=
    hp'.2.2.2.1.div hvStar_cont fun x hx ↦ (hvStar_pos x hx).ne'
  have hu'_cont : ContinuousOn u' (Set.Icc (-1 : ℝ) 1) := ((hp'.2.2.2.2.1.mul hvStar_cont).sub
    (hp'.2.2.2.1.mul hsaddle_w'.2.2.2.2.1)).div (hvStar_cont.pow 2) fun x hx ↦
      pow_ne_zero 2 (hvStar_pos x hx).ne'
  have hu_deriv : ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt u (u' x) (Set.Icc (-1 : ℝ) 1) x :=
    fun x hx ↦ (hp'.2.2.2.2.2 x hx).fun_div (by
      have hm := (hη_deriv x hx).mul (hq_deriv x hx); rwa [← ottoSaddleVDeriv_def] at hm)
      (hvStar_pos x hx).ne'
  let wStar := ottoSaddleW K A wMinus wPlus zetaMinus zetaPlus
  have hu_end {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hp_eq : p.1 x = wStar x) : u x = 1 := by
    dsimp only [u, vStar, etaStar, qStar, wStar] at hp_eq ⊢
    rw [hp_eq, ottoSaddleW_def, mul_div_cancel₀ _ (hApos x hx).ne',
      div_self (hvStar_pos x hx).ne']
  let cEta := ottoMembraneKeff K A * (Real.sqrt (A 1 * wPlus) * Real.exp (-zetaPlus / 2) -
    Real.sqrt (A (-1) * wMinus) * Real.exp (-zetaMinus / 2))
  let cQ := ottoMembraneKeff K A * (Real.sqrt (A 1 * wPlus) * Real.exp (zetaPlus / 2) -
    Real.sqrt (A (-1) * wMinus) * Real.exp (zetaMinus / 2))
  let fStar : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) *
    (K x * wStar x * (ζStar' x) ^ 2 - (K x * wStar x / (A x * wStar x) ^ 2) * (vStar' x) ^ 2)
  let rem : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (K x / A x) * vStar x * ((u' x) ^ 2 / u x)
  have hfStar_cont : ContinuousOn fStar (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_ottoFastB_integrand hKc hAc hApos hsaddle_w hsaddle_ζ'.2.2.1
  have heval_star : (∫ x in (-1 : ℝ)..1, fStar x) =
      ottoMembraneVal K A wMinus wPlus zetaMinus zetaPlus := by
    simpa only [ottoFastB_def] using
      ottoFastB_saddle_eval hKc hAc hKpos hApos hwMinus hwPlus zetaMinus zetaPlus
  have hηr {x} (hx : x ∈ Set.Icc (-1 : ℝ) 1) := ottoSaddleEtaDeriv_mul_ratio K A wMinus wPlus
    zetaMinus zetaPlus (hApos x hx).ne' (hKpos x hx).ne'
  have hqr {x} (hx : x ∈ Set.Icc (-1 : ℝ) 1) := ottoSaddleQDeriv_mul_ratio K A wMinus wPlus
    zetaMinus zetaPlus (hApos x hx).ne' (hKpos x hx).ne'
  let G' : ℝ → ℝ := fun x ↦ u' x * (cEta * qStar x + cQ * etaStar x) + (u x - 1) * (-fStar x)
  have hG'_cont : ContinuousOn G' (Set.Icc (-1 : ℝ) 1) :=
    (hu'_cont.mul ((continuousOn_const.mul hq_cont).add (continuousOn_const.mul hη_cont))).add
      ((hu_cont.sub continuousOn_const).mul hfStar_cont.neg)
  have hrem_int : IntervalIntegrable rem MeasureTheory.volume (-1) 1 :=
    continuousOn_intervalIntegrable <|
      ((continuousOn_const.mul (hKc.div hAc fun x hx ↦ (hApos x hx).ne')).mul hvStar_cont).mul
        ((hu'_cont.pow 2).div hu_cont fun x hx ↦ (hu_pos x hx).ne')
  have hid : ottoFastB K A p.1 p.2 ζStar' =
      ottoMembraneVal K A wMinus wPlus zetaMinus zetaPlus - ∫ x in (-1 : ℝ)..1, rem x := by
    have hG0 : (∫ x in (-1 : ℝ)..1, G' x) = 0 := by
      rw [integral_Icc_eq_sub (fun x hx ↦ ((hu_deriv x hx).sub_const 1).mul (by
          refine (((hq_deriv x hx).const_mul cEta).add
            ((hη_deriv x hx).const_mul cQ)).congr_deriv ?_
          dsimp only [cEta, cQ, fStar, wStar, vStar', ζStar']
          rw [← hηr hx, ← hqr hx, ottoSaddleW_def, ottoSaddleVDeriv_def, ottoSaddleZetaDeriv_def]
          field_simp [(hApos x hx).ne', (hpos x hx).1.ne', (hpos x hx).2.ne']; ring)) hG'_cont]
      dsimp only [Pi.mul_apply]
      rw [hu_end ⟨by norm_num, le_rfl⟩ (hp'.2.1.trans hsaddle_w'.2.1.symm),
        hu_end ⟨le_rfl, by norm_num⟩ (hp'.1.trans hsaddle_w'.1.symm),
        sub_self, zero_mul, zero_mul, sub_self]
    rw [ottoFastB_def, intervalIntegral.integral_congr (g := fun x ↦ fStar x - G' x - rem x)
        fun x hx ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at hx
          dsimp only [fStar, G', rem, u, u', wStar, vStar, vStar', ζStar', etaStar, qStar, cEta,
            cQ]
          rw [ottoSaddleVDeriv_def, ← hηr hx, ← hqr hx, ottoSaddleW_def, ottoSaddleZetaDeriv_def]
          field_simp [(hApos x hx).ne', (hpos x hx).1.ne', (hpos x hx).2.ne',
            (hp'.2.2.1 x hx).ne']; ring,
      intervalIntegral.integral_sub ((continuousOn_intervalIntegrable hfStar_cont).sub
        (continuousOn_intervalIntegrable hG'_cont)) hrem_int,
      intervalIntegral.integral_sub (continuousOn_intervalIntegrable hfStar_cont)
        (continuousOn_intervalIntegrable hG'_cont), hG0, sub_zero, heval_star]
  exact ⟨hid, hid ▸ sub_le_self _ (intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (div_pos (hKpos x hx) (hApos x hx)).le)
      (hvStar_pos x hx).le) (div_nonneg (sq_nonneg _) (hu_pos x hx).le))⟩

/-- Lower bound for `ottoFastB` over admissible driving forces `q`, with explicit nonnegative
quadratic remainder integral. -/
theorem saddle_le_ottoFastB {K A : ℝ → ℝ} {wMinus wPlus : ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1)) (hAc : ContinuousOn A (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < K x) (hApos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < A x)
    (hwMinus : 0 < wMinus) (hwPlus : 0 < wPlus) {zetaMinus zetaPlus : ℝ}
    {q : (ℝ → ℝ) × (ℝ → ℝ)} (hq : IsAdmOttoForce zetaMinus zetaPlus q) :
    let wStar := ottoSaddleW K A wMinus wPlus zetaMinus zetaPlus
    let vStar' := ottoSaddleVDeriv K A wMinus wPlus zetaMinus zetaPlus
    let ζStar' := ottoSaddleZetaDeriv K A wMinus wPlus zetaMinus zetaPlus
    ottoFastB K A wStar vStar' q.2 = ottoMembraneVal K A wMinus wPlus zetaMinus zetaPlus +
        ∫ x in (-1 : ℝ)..1, (1 / 2 : ℝ) * K x * wStar x * (q.2 x - ζStar' x) ^ 2 ∧
      ottoMembraneVal K A wMinus wPlus zetaMinus zetaPlus ≤ ottoFastB K A wStar vStar' q.2 := by
  intro wStar vStar' ζStar'
  have hq' := (isAdmOttoForce_iff zetaMinus zetaPlus q).mp hq
  have hsaddle_w :=
    isAdmOttoDensity_ottoSaddle hKc hAc hKpos hApos hwMinus hwPlus zetaMinus zetaPlus
  have hsaddle_w' := (isAdmOttoDensity_iff A wMinus wPlus _).mp hsaddle_w
  have hsaddle_ζ' := (isAdmOttoForce_iff zetaMinus zetaPlus _).mp
    (isAdmOttoForce_ottoSaddle hKc hAc hKpos hApos hwMinus hwPlus zetaMinus zetaPlus)
  dsimp only at hsaddle_w' hsaddle_ζ'
  obtain ⟨hpos, _, _, _, _, _, _⟩ :=
    ottoSaddleEtaQ_props hKc hAc hKpos hApos hwMinus hwPlus zetaMinus zetaPlus
  let cZeta := ottoMembraneKeff K A *
    (Real.sqrt (A (-1) * wMinus) * Real.exp (-zetaMinus / 2) *
        (Real.sqrt (A 1 * wPlus) * Real.exp (zetaPlus / 2)) -
      Real.sqrt (A (-1) * wMinus) * Real.exp (zetaMinus / 2) *
        (Real.sqrt (A 1 * wPlus) * Real.exp (-zetaPlus / 2)))
  have hconst_flux : ∀ x ∈ Set.Icc (-1 : ℝ) 1, K x * wStar x * ζStar' x = cZeta := fun x hx ↦ by
    have hAx := (hApos x hx).ne'; have hKx := (hKpos x hx).ne'
    have hη_ne := (hpos x hx).1.ne'; have hq_ne := (hpos x hx).2.ne'
    dsimp only [wStar, ζStar', cZeta]; rw [ottoSaddleW_def, ottoSaddleZetaDeriv_def]
    calc K x * (ottoSaddleEta K A wMinus wPlus zetaMinus zetaPlus x *
          ottoSaddleQ K A wMinus wPlus zetaMinus zetaPlus x / A x) *
          (ottoSaddleQDeriv K A wMinus wPlus zetaMinus zetaPlus x /
            ottoSaddleQ K A wMinus wPlus zetaMinus zetaPlus x -
          ottoSaddleEtaDeriv K A wMinus wPlus zetaMinus zetaPlus x /
            ottoSaddleEta K A wMinus wPlus zetaMinus zetaPlus x)
        = ottoSaddleEta K A wMinus wPlus zetaMinus zetaPlus x *
            ((K x / A x) * ottoSaddleQDeriv K A wMinus wPlus zetaMinus zetaPlus x) -
          ottoSaddleQ K A wMinus wPlus zetaMinus zetaPlus x *
            ((K x / A x) * ottoSaddleEtaDeriv K A wMinus wPlus zetaMinus zetaPlus x) := by
          field_simp [hAx, hη_ne, hq_ne]
      _ = _ := by
          rw [ottoSaddleEtaDeriv_mul_ratio K A wMinus wPlus zetaMinus zetaPlus hAx hKx,
            ottoSaddleQDeriv_mul_ratio K A wMinus wPlus zetaMinus zetaPlus hAx hKx,
            ottoSaddleEta_def, ottoSaddleQ_def]; ring
  let fStar : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) *
    (K x * wStar x * (ζStar' x) ^ 2 - (K x * wStar x / (A x * wStar x) ^ 2) * (vStar' x) ^ 2)
  let cross : ℝ → ℝ := fun x ↦ cZeta * (q.2 x - ζStar' x)
  let rem : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * K x * wStar x * (q.2 x - ζStar' x) ^ 2
  have hfStar_cont : ContinuousOn fStar (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_ottoFastB_integrand hKc hAc hApos hsaddle_w hsaddle_ζ'.2.2.1
  have heval_star : (∫ x in (-1 : ℝ)..1, fStar x) =
      ottoMembraneVal K A wMinus wPlus zetaMinus zetaPlus := by
    simpa only [ottoFastB_def] using
      ottoFastB_saddle_eval hKc hAc hKpos hApos hwMinus hwPlus zetaMinus zetaPlus
  have hcross_cont : ContinuousOn cross (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_const.mul (hq'.2.2.1.sub hsaddle_ζ'.2.2.1)
  have hcross_zero : (∫ x in (-1 : ℝ)..1, cross x) = 0 := by
    rw [integral_Icc_eq_sub (fun x hx ↦ ((hq'.2.2.2 x hx).sub
      (hsaddle_ζ'.2.2.2 x hx)).const_mul cZeta) hcross_cont]; dsimp only [Pi.sub_apply]
    rw [hq'.1, hq'.2.1, hsaddle_ζ'.1, hsaddle_ζ'.2.1, sub_self, sub_self, mul_zero, sub_self]
  have hrem_int : IntervalIntegrable rem MeasureTheory.volume (-1) 1 :=
    continuousOn_intervalIntegrable <| ((continuousOn_const.mul hKc).mul
      ((hsaddle_w'.2.2.2.1.div hAc fun x hx ↦ (hApos x hx).ne').congr fun x hx ↦
        (mul_div_cancel_left₀ _ (hApos x hx).ne').symm)).mul
      ((hq'.2.2.1.sub hsaddle_ζ'.2.2.1).pow 2)
  have hid : ottoFastB K A wStar vStar' q.2 =
      ottoMembraneVal K A wMinus wPlus zetaMinus zetaPlus + ∫ x in (-1 : ℝ)..1, rem x := by
    rw [ottoFastB_def, intervalIntegral.integral_congr (g := fun x ↦ fStar x + cross x + rem x)
        fun x hx ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at hx
          dsimp only [fStar, cross, rem]; rw [← hconst_flux x hx]; ring,
      intervalIntegral.integral_add ((continuousOn_intervalIntegrable hfStar_cont).add
        (continuousOn_intervalIntegrable hcross_cont)) hrem_int,
      intervalIntegral.integral_add (continuousOn_intervalIntegrable hfStar_cont)
        (continuousOn_intervalIntegrable hcross_cont), hcross_zero, add_zero, heval_star]
  exact ⟨hid, hid ▸ le_add_of_nonneg_right (intervalIntegral.integral_nonneg (by norm_num)
    fun x hx ↦ mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hKpos x hx).le)
      (hsaddle_w'.2.2.1 x hx).le) (sq_nonneg _))⟩

/-- BER decomposition identity for the reduced Otto membrane value:
`J(w₋, w₊; ζ₋, ζ₊) = R_Y^*(w₋, w₊; ζ₋, ζ₊) - R_Y^*(w₋, w₊; log(A(-1) w₋), log(A(1) w₊))`. -/
theorem ottoMembraneVal_eq_ber {K A : ℝ → ℝ} {wMinus wPlus : ℝ}
    (hApos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < A x)
    (hwMinus : 0 < wMinus) (hwPlus : 0 < wPlus) (zetaMinus zetaPlus : ℝ) :
    ottoMembraneVal K A wMinus wPlus zetaMinus zetaPlus =
      ottoMembraneRStarY K A wMinus wPlus zetaMinus zetaPlus - ottoMembraneRStarY K A wMinus wPlus
        (Real.log (A (-1) * wMinus)) (Real.log (A 1 * wPlus)) := by
  have hAm_pos := mul_pos (hApos (-1) ⟨le_rfl, by norm_num⟩) hwMinus
  have hAp_pos := mul_pos (hApos 1 ⟨by norm_num, le_rfl⟩) hwPlus
  have hs := sqrt_mul_coshDissip_log_div hAp_pos hAm_pos
  rw [mul_comm (A 1 * wPlus) (A (-1) * wMinus)] at hs
  rw [ottoMembraneVal_def, ottoMembraneRStarY_def, ottoMembraneRStarY_def,
    ← Real.log_div hAp_pos.ne' hAm_pos.ne', mul_assoc (ottoMembraneKeff K A),
    mul_assoc (ottoMembraneKeff K A), hs]; ring

/-- Main theorem of the Otto membrane reduction: `(ζ_*, w_*)` is a saddle point of `ottoFastB`
over `IsAdmOttoForce × IsAdmOttoDensity`, achieving strong `EReal` minimax equality with
`ottoMembraneVal` and BER decomposition `ottoMembraneRStarY - ottoMembraneRStarY(log(A w))`. -/
theorem membrane_formula_saddle_and_minimax {K A : ℝ → ℝ} {wMinus wPlus : ℝ}
    (hKc : ContinuousOn K (Set.Icc (-1 : ℝ) 1)) (hAc : ContinuousOn A (Set.Icc (-1 : ℝ) 1))
    (hKpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < K x) (hApos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < A x)
    (hwMinus : 0 < wMinus) (hwPlus : 0 < wPlus) (zetaMinus zetaPlus : ℝ) :
    let AdmDensity : Set ((ℝ → ℝ) × (ℝ → ℝ)) := {p | IsAdmOttoDensity A wMinus wPlus p}
    let AdmForce : Set ((ℝ → ℝ) × (ℝ → ℝ)) := {q | IsAdmOttoForce zetaMinus zetaPlus q}
    let pStar := (ottoSaddleW K A wMinus wPlus zetaMinus zetaPlus,
      ottoSaddleVDeriv K A wMinus wPlus zetaMinus zetaPlus)
    let qStar := (ottoSaddleZeta K A wMinus wPlus zetaMinus zetaPlus,
      ottoSaddleZetaDeriv K A wMinus wPlus zetaMinus zetaPlus)
    pStar ∈ AdmDensity ∧ qStar ∈ AdmForce ∧
      IsSaddlePointOn AdmForce AdmDensity (fun q p ↦ ottoFastB K A p.1 p.2 q.2) qStar pStar ∧
      ottoFastB K A pStar.1 pStar.2 qStar.2 =
        ottoMembraneVal K A wMinus wPlus zetaMinus zetaPlus ∧
      (⨆ p ∈ AdmDensity, ⨅ q ∈ AdmForce, (ottoFastB K A p.1 p.2 q.2 : EReal)) =
        (ottoMembraneVal K A wMinus wPlus zetaMinus zetaPlus : EReal) ∧
      (⨅ q ∈ AdmForce, ⨆ p ∈ AdmDensity, (ottoFastB K A p.1 p.2 q.2 : EReal)) =
        (ottoMembraneVal K A wMinus wPlus zetaMinus zetaPlus : EReal) ∧
      ottoMembraneVal K A wMinus wPlus zetaMinus zetaPlus =
        ottoMembraneRStarY K A wMinus wPlus zetaMinus zetaPlus - ottoMembraneRStarY K A
          wMinus wPlus (Real.log (A (-1) * wMinus)) (Real.log (A 1 * wPlus)) := by
  intro AdmDensity AdmForce pStar qStar
  have hpStar := isAdmOttoDensity_ottoSaddle hKc hAc hKpos hApos hwMinus hwPlus zetaMinus zetaPlus
  have hqStar := isAdmOttoForce_ottoSaddle hKc hAc hKpos hApos hwMinus hwPlus zetaMinus zetaPlus
  have heval := ottoFastB_saddle_eval hKc hAc hKpos hApos hwMinus hwPlus zetaMinus zetaPlus
  have hsaddle : IsSaddlePointOn AdmForce AdmDensity (fun q p ↦ ottoFastB K A p.1 p.2 q.2) qStar
      pStar := fun _ hq _ hp ↦
    (ottoFastB_le_saddle hKc hAc hKpos hApos hwMinus hwPlus zetaMinus zetaPlus hp).2.trans
      (saddle_le_ottoFastB hKc hAc hKpos hApos hwMinus hwPlus hq).2
  obtain ⟨hsup_inf, hinf_sup⟩ :=
    Optimization.iSup₂_iInf₂_eq_iInf₂_iSup₂_of_isSaddlePointOn hqStar hpStar hsaddle
  rw [heval] at hsup_inf hinf_sup
  exact ⟨hpStar, hqStar, hsaddle, heval, hsup_inf, hinf_sup.symm,
    ottoMembraneVal_eq_ber hApos hwMinus hwPlus zetaMinus zetaPlus⟩

end OttoMembraneReduction
end
end Papers.arxiv_2303_07175
