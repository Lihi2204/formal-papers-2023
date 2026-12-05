module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads J. Damgaard, "Self-adjointness of a
   simplified Dirac interaction operator without any cutoffs", arXiv:2311.12870 (v1),
   https://arxiv.org/abs/2311.12870. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12870.OffLastFiberBounds

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Last-Coordinate Annihilation Cancellation and Off-Last $L^2$ Bounds

This module formalizes the exact last-coordinate cancellation (`\label{that_term}`) and the
Section 5 off-last $L^2$ annihilation bounds, geometric decay, and Fock remainder operator
$\sum_{k=0}^\infty \ket{\sum_{l < m+2k+2} \hat A^-_{m+2k+2, l} \chi_{m+2k+2}}$ from Mads J.
Damgaard, *Self-adjointness of a simplified Dirac interaction operator without any cutoffs*
(`arXiv:2311.12870v1`), proved under standard Lean axioms.

## Main declarations and source correspondence

* Section 5, Eqs. `\label{E_n_over_k_n_to_the_3rd_integral}`, `\label{that_term}`:
  `aMinusTerm_last_chiStepTerm`, `aMinusTerm_last_chiStep`,
  `aMinusTerm_last_chiStep_add_aPlusSector`, `tsum_eLpNorm_sq_aMinusTerm_last_add_aPlusSector`.
* Section 5, Eqs. `\label{A_l_eq_j_chi_n_j_norm_bound_v2}`–
  `\label{A_l_less_than_n_chi_n_j_norm_bound_simult}`: `aMinusChiStepTermLp`,
  `offLastAMinusStepFn`, `offLastAMinusStepLp`, `offLastAMinusTowerLp`, `offLastAMinusKet`,
  `norm_aMinusChiStepTermLp_diag_sq_le`, `norm_sum_aMinusChiStepTermLp_diag_sq_le`,
  `norm_aMinusChiStepTermLp_offDiag_sq_le`, `norm_sum_aMinusChiStepTermLp_offDiag_sq_le`,
  `norm_offLastAMinusTowerLp_sq_le`, `norm_offLastAMinusTowerLp_le_geom`,
  `norm_offLastAMinusKet_sq_le_constC1`, `norm_offLastAMinusKet_le_half`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_12870

open MeasureTheory Measure Filter Set Function
open scoped ENNReal NNReal Topology

/-! ### 1. Exact Cancellation of Last-Coordinate Annihilation -/

private theorem last_fiber_chiStepTerm_eq (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (j : Fin (n + 1)) (g : ConfigSpace n → ℂ) (x : ConfigSpace (n + 1)) (q : Vec3) :
    (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
        chiStepTerm n D j g (insertCoord (Fin.last (n + 1)) q x.1, x.2 - q) =
      (((shellIoo3 (Real.exp (pWeight (n + 1) x.1 / 2))
          (Real.exp (pWeight (n + 1) x.1))).indicator (fun v ↦ (‖v‖ ^ 3)⁻¹) q : ℝ) : ℂ) *
        ((((-Real.sqrt ((n + 2 : ℕ) : ℝ) / (2 * Real.pi * pWeight (n + 1) x.1)) : ℝ) : ℂ) *
          (Dᶜ ×ˢ Set.univ).indicator (aPlusTerm n j g) x) := by
  let k' : PhotonMomenta (n + 2) := insertCoord (Fin.last (n + 1)) q x.1
  have hk'_init : Fin.init k' = x.1 := by
    dsimp [k']; rw [← removeCoord_last, removeCoord_insertCoord_self]
  have hk'_last : k' (Fin.last (n + 1)) = q := insertCoord_apply_self (Fin.last (n + 1)) q x.1
  have hk'_j : k' j.castSucc = x.1 j := by
    dsimp [k']; rw [← Fin.succAbove_last, insertCoord_apply_succAbove]
  have hrecoil : x.2 - q + k' j.castSucc + k' (Fin.last (n + 1)) = x.2 + x.1 j := by
    rw [hk'_j, hk'_last]; abel
  have hmem_iff : k' ∈ shellE (n + 1) ∩ extendPhotonSet Dᶜ ↔
      q ∈ shellIoo3 (Real.exp (pWeight (n + 1) x.1 / 2)) (Real.exp (pWeight (n + 1) x.1)) ∧
        x.1 ∈ Dᶜ := by
    rw [mem_inter_iff, mem_shellE_iff, mem_extendPhotonSet, hk'_init, hk'_last, mem_shellIoo3_iff]
  change (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * chiStepTerm n D j g (k', x.2 - q) = _
  rw [chiStepTerm_apply]; dsimp only; rw [hk'_init, hrecoil]
  by_cases hxD : x.1 ∈ Dᶜ
  · rw [Set.indicator_of_mem (s := Dᶜ ×ˢ Set.univ) ⟨hxD, trivial⟩]
    by_cases hq : q ∈ shellIoo3 (Real.exp (pWeight (n + 1) x.1 / 2))
        (Real.exp (pWeight (n + 1) x.1))
    · rw [Set.indicator_of_mem (hmem_iff.mpr ⟨hq, hxD⟩), Set.indicator_of_mem hq, hk'_init,
        hk'_j, hk'_last, aPlusTerm_apply]
      have hsqrt_cube : ‖q‖ ^ 3 = Real.sqrt ‖q‖ * Real.sqrt (‖q‖ ^ 5) := by
        rw [← Real.sqrt_mul (norm_nonneg q), show ‖q‖ * ‖q‖ ^ 5 = (‖q‖ ^ 3) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]; congr 1
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring, hsqrt_cube]
      simp only [div_eq_mul_inv, mul_inv]; ring
    · rw [Set.indicator_of_notMem (fun h ↦ hq (hmem_iff.mp h).1), Set.indicator_of_notMem hq]; simp
  · rw [Set.indicator_of_notMem (fun h ↦ hxD (hmem_iff.mp h).2),
      Set.indicator_of_notMem (s := Dᶜ ×ˢ Set.univ) (fun h ↦ hxD h.1)]; simp

private theorem integrable_last_fiber_chiStepTerm (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (j : Fin (n + 1)) (g : ConfigSpace n → ℂ) (x : ConfigSpace (n + 1)) :
    Integrable (fun q : Vec3 ↦ (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
      chiStepTerm n D j g (insertCoord (Fin.last (n + 1)) q x.1, x.2 - q)) volume := by
  rw [funext (last_fiber_chiStepTerm_eq n D j g x)]
  exact ((integrableOn_inv_norm_cube_shellIoo3 (Real.exp_pos _)).integrable_indicator
    (measurableSet_shellIoo3 _ _)).ofReal.mul_const _

/-- Exact pointwise evaluation of $\hat A^-_{n+2, n+2} \chi_{n+2, j} g =
-1_{D^\complement \times \mathbb{R}^3} \hat A^+_{n, j} g$. -/
theorem aMinusTerm_last_chiStepTerm (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (j : Fin (n + 1)) (g : ConfigSpace n → ℂ) :
    aMinusTerm (n + 1) (Fin.last (n + 1)) (chiStepTerm n D j g) =
      -(Dᶜ ×ˢ Set.univ).indicator (aPlusTerm n j g) := by
  ext x; rw [aMinusTerm_apply, Pi.neg_apply, funext (last_fiber_chiStepTerm_eq n D j g x)]
  have hreal := (integrableOn_inv_norm_cube_shellIoo3
    (Real.exp_pos (pWeight (n + 1) x.1 / 2))).integrable_indicator
    (measurableSet_shellIoo3 _ (Real.exp (pWeight (n + 1) x.1)))
  have hofReal : (∫ q : Vec3, (((shellIoo3 (Real.exp (pWeight (n + 1) x.1 / 2))
      (Real.exp (pWeight (n + 1) x.1))).indicator (fun v ↦ (‖v‖ ^ 3)⁻¹) q : ℝ) : ℂ)) =
      ((2 * Real.pi * pWeight (n + 1) x.1 : ℝ) : ℂ) :=
    (Complex.ofRealCLM.integral_comp_comm hreal).trans (congrArg (fun r : ℝ ↦ (r : ℂ))
      (integral_indicator_exp_shell_inv_norm_cube _ (pWeight_pos (n + 1) x.1).le))
  rw [integral_mul_const, hofReal,
    show ((n + 1 : ℕ) + 1 : ℝ) = ((n + 2 : ℕ) : ℝ) by push_cast; ring, ← mul_assoc, ← mul_assoc]
  have hp_ne : pWeight (n + 1) x.1 ≠ 0 := (pWeight_pos (n + 1) x.1).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt_ne : Real.sqrt ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcoef : (((Real.sqrt ((n + 2 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) *
      ((2 * Real.pi * pWeight (n + 1) x.1 : ℝ) : ℂ) *
      ((-Real.sqrt ((n + 2 : ℕ) : ℝ) / (2 * Real.pi * pWeight (n + 1) x.1) : ℝ) : ℂ) = -1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp]
    congr 1; field_simp
  rw [hcoef, neg_one_mul]

/-- Exact pointwise evaluation of last-coordinate annihilation on the recursive step:
$\hat A^-_{n+2, n+2} (\chi_{n+2} g) = -1_{D^\complement \times \mathbb{R}^3} \hat A^+_n g$. -/
theorem aMinusTerm_last_chiStep (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (g : ConfigSpace n → ℂ) :
    aMinusTerm (n + 1) (Fin.last (n + 1)) (chiStep n D g) =
      -(Dᶜ ×ˢ Set.univ).indicator (aPlusSector n g) := by
  ext x; rw [aMinusTerm_apply, Pi.neg_apply]
  simp_rw [chiStep_apply, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ (fun j _ ↦ integrable_last_fiber_chiStepTerm n D j g x),
    Finset.mul_sum]
  have hsum : (∑ j : Fin (n + 1), (((Real.sqrt ((n + 1 : ℕ) + 1 : ℝ))⁻¹ : ℝ) : ℂ) *
      ∫ q : Vec3, (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
        chiStepTerm n D j g (insertCoord (Fin.last (n + 1)) q x.1, x.2 - q)) =
      ∑ j : Fin (n + 1), -(Dᶜ ×ˢ Set.univ).indicator (aPlusTerm n j g) x :=
    Finset.sum_congr rfl fun j _ ↦ by
      simpa [aMinusTerm_apply] using congr_fun (aMinusTerm_last_chiStepTerm n D j g) x
  rw [hsum, Finset.sum_neg_distrib]; congr 1
  by_cases hxD : x ∈ Dᶜ ×ˢ (Set.univ : Set Vec3)
  · simp [Set.indicator_of_mem hxD, aPlusSector_apply]
  · simp [Set.indicator_of_notMem hxD]

/-- Pointwise last-coordinate annihilation-creation cancellation identity (`main.tex` line 656):
$\hat A^-_{n+2, n+2} (\chi_{n+2} g) + \hat A^+_n g =
1_{D \times \mathbb{R}^3} \hat A^+_n g$. -/
theorem aMinusTerm_last_chiStep_add_aPlusSector (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (g : ConfigSpace n → ℂ) :
    aMinusTerm (n + 1) (Fin.last (n + 1)) (chiStep n D g) + aPlusSector n g =
      (D ×ˢ Set.univ).indicator (aPlusSector n g) := by
  ext x; rw [Pi.add_apply, aMinusTerm_last_chiStep, Pi.neg_apply]
  by_cases hxD : x.1 ∈ D
  · rw [Set.indicator_of_notMem (s := Dᶜ ×ˢ Set.univ) (fun h ↦ h.1 hxD),
      Set.indicator_of_mem (s := D ×ˢ Set.univ) ⟨hxD, trivial⟩, neg_zero, zero_add]
  · rw [Set.indicator_of_mem (s := Dᶜ ×ˢ Set.univ) ⟨hxD, trivial⟩,
      Set.indicator_of_notMem (s := D ×ˢ Set.univ) (fun h ↦ hxD h.1), neg_add_cancel]

/-- Almost-everywhere cancellation on every level `k` of the $L^2$ candidate tower `chiTowerLp`. -/
theorem aMinusTerm_last_chiTowerLp_add_aPlusSector_ae (m : ℕ) (D : Set (PhotonMomenta (m + 1)))
    (hD : MeasurableSet D) (χm : SectorHilbert m) (k : ℕ) :
    aMinusTerm (m + 2 * k + 1) (Fin.last (m + 2 * k + 1)) (chiTowerLp m D hD χm (k + 1)) +
        aPlusSector (m + 2 * k) (chiTowerLp m D hD χm k) =ᵐ[volume]
      (chiTruncSet m D k ×ˢ Set.univ).indicator
        (aPlusSector (m + 2 * k) (chiTowerLp m D hD χm k)) := by
  rw [chiTowerLp_succ]
  filter_upwards [aMinusTerm_congr_ae (Fin.last (m + 2 * k + 1))
    (coeFn_chiStepLp (m + 2 * k) (chiTruncSet m D k) (MeasurableSet.chiTruncSet hD k)
      (chiTowerLp m D hD χm k))] with x hx
  rw [Pi.add_apply, hx, ← Pi.add_apply, aMinusTerm_last_chiStep_add_aPlusSector]

/-- Base-step ($k = 0$) almost-everywhere cancellation on `chiTowerLp`. -/
theorem aMinusTerm_last_chiTowerLp_one_add_aPlusSector_ae (m : ℕ)
    (D : Set (PhotonMomenta (m + 1))) (hD : MeasurableSet D) (χm : SectorHilbert m) :
    aMinusTerm (m + 1) (Fin.last (m + 1)) (chiTowerLp m D hD χm 1) +
        aPlusSector m χm =ᵐ[volume] (D ×ˢ Set.univ).indicator (aPlusSector m χm) := by
  simpa [chiTowerLp_zero, chiTruncSet_zero] using
    aMinusTerm_last_chiTowerLp_add_aPlusSector_ae m D hD χm 0

/-- Higher-step ($k \ge 1$) almost-everywhere exact vanishing on `chiTowerLp`. -/
theorem aMinusTerm_last_chiTowerLp_succ_add_aPlusSector_ae (m : ℕ)
    (D : Set (PhotonMomenta (m + 1))) (hD : MeasurableSet D) (χm : SectorHilbert m) (k : ℕ) :
    aMinusTerm (m + 2 * (k + 1) + 1) (Fin.last (m + 2 * (k + 1) + 1))
        (chiTowerLp m D hD χm (k + 2)) +
      aPlusSector (m + 2 * (k + 1)) (chiTowerLp m D hD χm (k + 1)) =ᵐ[volume] 0 :=
  (aMinusTerm_last_chiTowerLp_add_aPlusSector_ae m D hD χm (k + 1)).trans <| by
    rw [chiTruncSet_succ]; exact Eventually.of_forall fun _ ↦ by simp

/-- Every level `k` of the cancelled sum belongs to $L^2$ when
$1_{D\times\mathbb{R}^3}\hat A^+_m \chi_m \in L^2$. -/
theorem memLp_aMinusTerm_last_chiTowerLp_add_aPlusSector (m : ℕ)
    (D : Set (PhotonMomenta (m + 1))) (hD : MeasurableSet D) (χm : SectorHilbert m)
    (hPlus : MemLp ((D ×ˢ Set.univ).indicator (aPlusSector m χm)) 2 volume) :
    ∀ k : ℕ, MemLp
      (aMinusTerm (m + 2 * k + 1) (Fin.last (m + 2 * k + 1)) (chiTowerLp m D hD χm (k + 1)) +
        aPlusSector (m + 2 * k) (chiTowerLp m D hD χm k)) 2 volume
  | 0 => by
    change MemLp (aMinusTerm (m + 1) (Fin.last (m + 1)) (chiTowerLp m D hD χm 1) +
      aPlusSector m (chiTowerLp m D hD χm 0)) 2 volume
    rw [chiTowerLp_zero]
    exact hPlus.ae_eq (aMinusTerm_last_chiTowerLp_one_add_aPlusSector_ae m D hD χm).symm
  | k + 1 => MemLp.zero.ae_eq
      (aMinusTerm_last_chiTowerLp_succ_add_aPlusSector_ae m D hD χm k).symm

/-- Series norm identity matching Section 5, Eq. `\label{that_term}`:
$\sum_{k=0}^\infty \|\hat A^-_{m+2k+2, m+2k+2}\chi_{m+2k+2} + \hat A^+_{m+2k}\chi_{m+2k}\|^2 =
\|1_{D \times \mathbb{R}^3}\hat A^+_m \chi_m\|^2$. -/
theorem tsum_eLpNorm_sq_aMinusTerm_last_add_aPlusSector (m : ℕ)
    (D : Set (PhotonMomenta (m + 1))) (hD : MeasurableSet D) (χm : SectorHilbert m)
    (hPlus : MemLp ((D ×ˢ Set.univ).indicator (aPlusSector m χm)) 2 volume) :
    (∑' k : ℕ, (eLpNorm
        (aMinusTerm (m + 2 * k + 1) (Fin.last (m + 2 * k + 1)) (chiTowerLp m D hD χm (k + 1)) +
          aPlusSector (m + 2 * k) (chiTowerLp m D hD χm k)) 2 volume).toReal ^ 2) =
      ‖hPlus.toLp ((D ×ˢ Set.univ).indicator (aPlusSector m χm))‖ ^ 2 := by
  rw [tsum_eq_single 0]
  · change (eLpNorm (aMinusTerm (m + 1) (Fin.last (m + 1)) (chiTowerLp m D hD χm 1) +
        aPlusSector m (chiTowerLp m D hD χm 0)) 2 volume).toReal ^ 2 = _
    rw [chiTowerLp_zero,
      eLpNorm_congr_ae (aMinusTerm_last_chiTowerLp_one_add_aPlusSector_ae m D hD χm),
      Lp.norm_toLp]
  · intro k hk; obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [eLpNorm_congr_ae (aMinusTerm_last_chiTowerLp_succ_add_aPlusSector_ae m D hD χm k'),
      eLpNorm_zero, ENNReal.toReal_zero, zero_pow two_ne_zero]

/-! ### 2. Off-Last $L^2$ Wrappers, Paper Bounds, Geometric Decay, and $C_1$ Bound -/

/-- Every off-last annihilation summand $\hat A^-_{n+2, l}(\chi_{n+2, j} g)$ belongs to $L^2$. -/
theorem MemLp.aMinusTerm_chiStepTerm {n : ℕ} {D : Set (PhotonMomenta (n + 1))}
    (hD : MeasurableSet D) (l j : Fin (n + 1)) {g : ConfigSpace n → ℂ} (hg : MemLp g 2 volume) :
    MemLp (aMinusTerm (n + 1) l.castSucc (Papers.arxiv_2311_12870.chiStepTerm n D j g))
      2 volume := by
  let gLp : SectorHilbert n := hg.toLp g
  have hcongr := aMinusTerm_congr_ae l.castSucc (chiStepTerm_congr_ae D j (MemLp.coeFn_toLp hg))
  have hasm := AEStronglyMeasurable.aMinusTerm l.castSucc
    (AEStronglyMeasurable.chiStepTerm hD j (Lp.aestronglyMeasurable gLp))
  by_cases hlj : l = j
  · subst hlj
    refine (memLp_two_and_norm_sq_le_of_lintegral hasm (B := (2 * Real.pi / ((n + 1 : ℕ) : ℝ)) *
      Real.exp (-Real.exp ((n + 2 : ℕ) : ℝ)) * Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) * ‖gLp‖ ^ 2)
      (by positivity) ?_).1.ae_eq hcongr
    rw [ENNReal.ofReal_mul (by positivity), ← lintegral_enorm_sq_eq_ofReal_norm_sq gLp]
    exact diag_aMinus_chiStepTerm_lintegral_sq_le hD l (Lp.aestronglyMeasurable gLp)
  · refine (memLp_two_and_norm_sq_le_of_lintegral hasm
      (B := (2 * Real.pi / (9 * ((n + 1 : ℕ) : ℝ))) *
        Real.exp (-Real.exp ((n + 2 : ℕ) : ℝ)) * Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) * ‖gLp‖ ^ 2)
      (by positivity) ?_).1.ae_eq hcongr
    rw [ENNReal.ofReal_mul (by positivity), ← lintegral_enorm_sq_eq_ofReal_norm_sq gLp]
    exact offDiag_aMinus_chiStepTerm_lintegral_sq_le l j hlj (Lp.aestronglyMeasurable gLp)

/-- The $L^2$ sector vector $\hat A^-_{n+2, l}(\chi_{n+2, j} g) \in \mathrm{SectorHilbert}(n+1)$. -/
def aMinusChiStepTermLp (n : ℕ) (D : Set (PhotonMomenta (n + 1))) (hD : MeasurableSet D)
    (l j : Fin (n + 1)) (g : SectorHilbert n) : SectorHilbert (n + 1) :=
  (MemLp.aMinusTerm_chiStepTerm hD l j (Lp.memLp g)).toLp
    (aMinusTerm (n + 1) l.castSucc (chiStepTerm n D j g))

theorem aMinusChiStepTermLp_def (n : ℕ) (D : Set (PhotonMomenta (n + 1))) (hD : MeasurableSet D)
    (l j : Fin (n + 1)) (g : SectorHilbert n) :
    aMinusChiStepTermLp n D hD l j g =
      (MemLp.aMinusTerm_chiStepTerm hD l j (Lp.memLp g)).toLp
        (aMinusTerm (n + 1) l.castSucc (chiStepTerm n D j g)) := by rfl

theorem coeFn_aMinusChiStepTermLp (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (hD : MeasurableSet D) (l j : Fin (n + 1)) (g : SectorHilbert n) :
    (aMinusChiStepTermLp n D hD l j g : ConfigSpace (n + 1) → ℂ) =ᵐ[volume]
      aMinusTerm (n + 1) l.castSucc (chiStepTerm n D j g) := MemLp.coeFn_toLp _

private theorem exp_neg_exp_le_inv_nat_add_two (n : ℕ) :
    Real.exp (-Real.exp ((n + 2 : ℕ) : ℝ)) ≤ ((n + 2 : ℕ) : ℝ)⁻¹ := by
  rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
  linarith [Real.add_one_le_exp ((n + 2 : ℕ) : ℝ),
    Real.add_one_le_exp (Real.exp ((n + 2 : ℕ) : ℝ))]

private theorem cube_mul_exp_neg_exp_le_one {x : ℝ} (hx : 2 ≤ x) :
    x ^ 3 * Real.exp (-Real.exp x) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  have h1 := Real.sum_le_exp_of_nonneg (show 0 ≤ x by linarith) 3
  have h2 := Real.sum_le_exp_of_nonneg (Real.exp_pos x).le 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1 h2
  have h2x : 2 * x ≤ Real.exp x := by nlinarith
  have hpow : (2 * x) ^ 3 ≤ (Real.exp x) ^ 3 := by gcongr
  nlinarith [sq_nonneg (Real.exp x), (Real.exp_pos x).le]

private theorem decayProd_mono_C {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C₂) (m : ℕ) :
    ∀ k : ℕ, decayProd C₁ m k ≤ decayProd C₂ m k
  | 0 => by simp
  | k + 1 => by
    rw [decayProd_succ, decayProd_succ]
    exact mul_le_mul (decayProd_mono_C hC₁ hC m k) (by gcongr) (by positivity)
      (decayProd_nonneg (hC₁.trans hC) m k)

/-- Sharpened diagonal off-last $L^2$ bound retaining $\exp(-\exp(n + 2))$. -/
theorem norm_aMinusChiStepTermLp_diag_sq_le_sharpened (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (hD : MeasurableSet D) (j : Fin (n + 1)) (g : SectorHilbert n) :
    ‖aMinusChiStepTermLp n D hD j j g‖ ^ 2 ≤
      (2 * Real.pi / ((n + 1 : ℕ) : ℝ)) * Real.exp (-Real.exp ((n + 2 : ℕ) : ℝ)) *
        Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) * ‖g‖ ^ 2 := by
  rw [aMinusChiStepTermLp_def, Lp.norm_toLp]
  refine (memLp_two_and_norm_sq_le_of_lintegral (AEStronglyMeasurable.aMinusTerm j.castSucc
      (AEStronglyMeasurable.chiStepTerm hD j (Lp.aestronglyMeasurable g))) (by positivity) ?_).2
  rw [ENNReal.ofReal_mul (by positivity), ← lintegral_enorm_sq_eq_ofReal_norm_sq g]
  exact diag_aMinus_chiStepTerm_lintegral_sq_le hD j (Lp.aestronglyMeasurable g)

/-- Diagonal off-last $L^2$ bound matching Section 5,
Eq. `\label{A_l_eq_j_chi_n_j_norm_bound_v2}`. -/
theorem norm_aMinusChiStepTermLp_diag_sq_le (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (hD : MeasurableSet D) (j : Fin (n + 1)) (g : SectorHilbert n) :
    ‖aMinusChiStepTermLp n D hD j j g‖ ^ 2 ≤
      10 * Real.pi ^ 2 * Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ) * ‖g‖ ^ 2 := by
  refine (norm_aMinusChiStepTermLp_diag_sq_le_sharpened n D hD j g).trans ?_
  have h1 : 2 * Real.pi / ((n + 1 : ℕ) : ℝ) ≤ 10 * Real.pi ^ 2 :=
    (div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos n)).trans
      (by nlinarith [Real.two_le_pi])
  have hexp := exp_neg_exp_le_inv_nat_add_two n
  exact (by gcongr : _ ≤ (10 * Real.pi ^ 2) * ((n + 2 : ℕ) : ℝ)⁻¹ *
    Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) * ‖g‖ ^ 2).trans_eq (by ring)

/-- Summed diagonal off-last $L^2$ bound matching Section 5,
Eq. `\label{sum_A_l_eq_j_chi_n_j_norm_bound}`. -/
theorem norm_sum_aMinusChiStepTermLp_diag_sq_le (m : ℕ) (D : Set (PhotonMomenta (m + 1)))
    (hD : MeasurableSet D) (χm : SectorHilbert m) (k : ℕ) :
    ‖∑ j : Fin (m + 2 * k + 1),
        aMinusChiStepTermLp (m + 2 * k) (chiTruncSet m D k) (MeasurableSet.chiTruncSet hD k) j j
          (chiTowerLp m D hD χm k)‖ ^ 2 ≤
      decayProd (10 * Real.pi ^ 2) m (k + 1) * ‖χm‖ ^ 2 := by
  let n := m + 2 * k; let x : ℝ := ((n + 2 : ℕ) : ℝ)
  let B : ℝ := (2 * Real.pi / ((n + 1 : ℕ) : ℝ)) * Real.exp (-Real.exp x) *
    Real.exp (-2 * x) * ‖chiTowerLp m D hD χm k‖ ^ 2
  have hcard : ((Finset.univ : Finset (Fin (n + 1))).card : ℝ) = ((n + 1 : ℕ) : ℝ) := by simp
  have hsum : (∑ j : Fin (n + 1), ‖aMinusChiStepTermLp n (chiTruncSet m D k)
      (MeasurableSet.chiTruncSet hD k) j j (chiTowerLp m D hD χm k)‖ ^ 2) ≤
      ((n + 1 : ℕ) : ℝ) * B :=
    (Finset.sum_le_sum fun j _ ↦ norm_aMinusChiStepTermLp_diag_sq_le_sharpened n
      (chiTruncSet m D k) (MeasurableSet.chiTruncSet hD k) j (chiTowerLp m D hD χm k)).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, hcard])
  have hx2 : 2 ≤ x := by dsimp [x]; push_cast; linarith
  have hnx : ((n + 1 : ℕ) : ℝ) ≤ x ^ 3 :=
    (show ((n + 1 : ℕ) : ℝ) ≤ x by dsimp [x]; push_cast; linarith).trans
      ((le_mul_of_one_le_right (by positivity) (by nlinarith : 1 ≤ x ^ 2)).trans_eq (by ring))
  have hcoef : ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) * Real.exp (-Real.exp x) ≤
      10 * Real.pi ^ 2 * (2 * (k + 1) : ℝ) := by
    have hc1 : ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) * Real.exp (-Real.exp x) ≤ 2 * Real.pi := by
      have : 0 ≤ (2 * Real.pi) * Real.exp (-Real.exp x) := by positivity
      exact (by nlinarith : _ ≤ (2 * Real.pi) * (x ^ 3 * Real.exp (-Real.exp x))).trans
        ((mul_le_mul_of_nonneg_left (cube_mul_exp_neg_exp_le_one hx2) (by positivity)).trans_eq
          (mul_one _))
    have hk1 : (1 : ℝ) ≤ (2 * (k + 1) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (k + 1))
    exact hc1.trans (by nlinarith [Real.two_le_pi])
  have hih := (norm_chiTowerLp_sq_le_decayProd m D hD χm k).trans (mul_le_mul_of_nonneg_right
    (decayProd_mono_C (C₁ := (2 * Real.pi) ^ 2) (C₂ := 10 * Real.pi ^ 2)
      (by positivity) (by nlinarith [sq_nonneg Real.pi]) m k) (sq_nonneg _))
  refine (norm_sum_sq_le_card_mul_sum_norm_sq Finset.univ _).trans ?_; rw [hcard]
  have h1 : ((n + 1 : ℕ) : ℝ) * ∑ j : Fin (n + 1), ‖aMinusChiStepTermLp n (chiTruncSet m D k)
      (MeasurableSet.chiTruncSet hD k) j j (chiTowerLp m D hD χm k)‖ ^ 2 ≤
      (((n + 1 : ℕ) : ℝ) * (2 * Real.pi) * Real.exp (-Real.exp x)) *
        Real.exp (-2 * x) * ‖chiTowerLp m D hD χm k‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
    dsimp [B]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  refine h1.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hcoef (by positivity)) hih (sq_nonneg _)
    (by positivity)).trans_eq ?_)
  rw [decayProd_succ]; dsimp [x, n]; push_cast; ring_nf

/-- Sharpened off-diagonal off-last $L^2$ bound ($l \ne j$) retaining $\exp(-\exp(n + 2))$. -/
theorem norm_aMinusChiStepTermLp_offDiag_sq_le_sharpened (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (hD : MeasurableSet D) {l j : Fin (n + 1)} (hlj : l ≠ j) (g : SectorHilbert n) :
    ‖aMinusChiStepTermLp n D hD l j g‖ ^ 2 ≤
      (2 * Real.pi / (9 * ((n + 1 : ℕ) : ℝ))) * Real.exp (-Real.exp ((n + 2 : ℕ) : ℝ)) *
        Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) * ‖g‖ ^ 2 := by
  rw [aMinusChiStepTermLp_def, Lp.norm_toLp]
  refine (memLp_two_and_norm_sq_le_of_lintegral (AEStronglyMeasurable.aMinusTerm l.castSucc
      (AEStronglyMeasurable.chiStepTerm hD j (Lp.aestronglyMeasurable g))) (by positivity) ?_).2
  rw [ENNReal.ofReal_mul (by positivity), ← lintegral_enorm_sq_eq_ofReal_norm_sq g]
  exact offDiag_aMinus_chiStepTerm_lintegral_sq_le l j hlj (Lp.aestronglyMeasurable g)

/-- Off-diagonal off-last $L^2$ bound matching Section 5,
Eq. `\label{A_l_neq_j_chi_n_j_norm_bound_v2}`. -/
theorem norm_aMinusChiStepTermLp_offDiag_sq_le (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (hD : MeasurableSet D) {l j : Fin (n + 1)} (hlj : l ≠ j) (g : SectorHilbert n) :
    ‖aMinusChiStepTermLp n D hD l j g‖ ^ 2 ≤
      (2 * Real.pi) ^ 3 * Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) / ((n + 2 : ℕ) : ℝ) * ‖g‖ ^ 2 := by
  refine (norm_aMinusChiStepTermLp_offDiag_sq_le_sharpened n D hD hlj g).trans ?_
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  have h1 : 2 * Real.pi / (9 * ((n + 1 : ℕ) : ℝ)) ≤ (2 * Real.pi) ^ 3 := by
    have hdiv : 2 * Real.pi / (9 * ((n + 1 : ℕ) : ℝ)) ≤ 2 * Real.pi :=
      div_le_self (by positivity) (by linarith)
    have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
    exact hdiv.trans (by nlinarith [Real.pi_pos])
  have hexp := exp_neg_exp_le_inv_nat_add_two n
  exact (by gcongr : _ ≤ (2 * Real.pi) ^ 3 * ((n + 2 : ℕ) : ℝ)⁻¹ *
    Real.exp (-2 * ((n + 2 : ℕ) : ℝ)) * ‖g‖ ^ 2).trans_eq (by ring)

/-- Summed off-diagonal off-last $L^2$ bound matching Section 5,
Eq. `\label{sum_A_l_neq_j_chi_n_j_norm_bound}`. -/
theorem norm_sum_aMinusChiStepTermLp_offDiag_sq_le (m : ℕ) (D : Set (PhotonMomenta (m + 1)))
    (hD : MeasurableSet D) (χm : SectorHilbert m) (k : ℕ) :
    ‖∑ j : Fin (m + 2 * k + 1), ∑ l ∈ Finset.univ.erase j,
        aMinusChiStepTermLp (m + 2 * k) (chiTruncSet m D k) (MeasurableSet.chiTruncSet hD k) l j
          (chiTowerLp m D hD χm k)‖ ^ 2 ≤
      2 * Real.pi * ((m + 2 * (k + 1) : ℝ) ^ 2) *
        decayProd ((2 * Real.pi) ^ 2) m (k + 1) * ‖χm‖ ^ 2 := by
  let n := m + 2 * k; let x : ℝ := ((n + 2 : ℕ) : ℝ)
  let B : ℝ := (2 * Real.pi / (9 * ((n + 1 : ℕ) : ℝ))) * Real.exp (-Real.exp x) *
    Real.exp (-2 * x) * ‖chiTowerLp m D hD χm k‖ ^ 2
  have hinner : ∀ j : Fin (n + 1),
      ‖∑ l ∈ Finset.univ.erase j, aMinusChiStepTermLp n (chiTruncSet m D k)
        (MeasurableSet.chiTruncSet hD k) l j (chiTowerLp m D hD χm k)‖ ^ 2 ≤ ((n : ℝ) ^ 2) * B :=
    fun j ↦ by
      have hcard : ((Finset.univ.erase j).card : ℝ) = (n : ℝ) := by simp
      refine (norm_sum_sq_le_card_mul_sum_norm_sq (Finset.univ.erase j) _).trans ?_; rw [hcard]
      have hs := (Finset.sum_le_sum fun l hl ↦ norm_aMinusChiStepTermLp_offDiag_sq_le_sharpened n
        (chiTruncSet m D k) (MeasurableSet.chiTruncSet hD k) (Finset.ne_of_mem_erase hl)
        (chiTowerLp m D hD χm k)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hcard])
      exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)
  have hcard_u : ((Finset.univ : Finset (Fin (n + 1))).card : ℝ) = ((n + 1 : ℕ) : ℝ) := by simp
  have houter : ((n + 1 : ℕ) : ℝ) * (∑ j : Fin (n + 1),
      ‖∑ l ∈ Finset.univ.erase j, aMinusChiStepTermLp n (chiTruncSet m D k)
        (MeasurableSet.chiTruncSet hD k) l j (chiTowerLp m D hD χm k)‖ ^ 2) ≤
      (((n + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * (2 * Real.pi / 9) * Real.exp (-Real.exp x)) *
        Real.exp (-2 * x) * ‖chiTowerLp m D hD χm k‖ ^ 2 := by
    have hs := (Finset.sum_le_sum fun j _ ↦ hinner j).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, hcard_u])
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
    dsimp [B]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hx2 : 2 ≤ x := by dsimp [x]; push_cast; linarith
  have hnx : ((n + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 ≤ x ^ 3 := by
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ x := by dsimp [x]; push_cast; linarith
    have h2 : (n : ℝ) ^ 2 ≤ x ^ 2 :=
      (sq_le_sq₀ (by positivity) (by positivity)).mpr (by dsimp [x]; push_cast; linarith)
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)
  have hcoef : ((n + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * (2 * Real.pi / 9) * Real.exp (-Real.exp x) ≤
      2 * Real.pi * x ^ 2 * ((2 * Real.pi) ^ 2 * (2 * (k + 1) : ℝ)) := by
    have hc1 : ((n + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 * (2 * Real.pi / 9) * Real.exp (-Real.exp x) ≤
        2 * Real.pi / 9 := by
      have : 0 ≤ (2 * Real.pi / 9) * Real.exp (-Real.exp x) := by positivity
      exact (by nlinarith : _ ≤ (2 * Real.pi / 9) * (x ^ 3 * Real.exp (-Real.exp x))).trans
        ((mul_le_mul_of_nonneg_left (cube_mul_exp_neg_exp_le_one hx2)
          (by positivity)).trans_eq (mul_one _))
    have hk1 : (1 : ℝ) ≤ (2 * (k + 1) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * (k + 1))
    have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.two_le_pi]
    have hp1 : (1 : ℝ) ≤ x ^ 2 * ((2 * Real.pi) ^ 2 * (2 * (k + 1) : ℝ)) :=
      one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_mul_of_one_le_of_one_le hpi hk1)
    exact hc1.trans (by nlinarith [Real.pi_pos])
  refine (norm_sum_sq_le_card_mul_sum_norm_sq Finset.univ _).trans ?_; rw [hcard_u]
  refine houter.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hcoef (by positivity))
    (norm_chiTowerLp_sq_le_decayProd m D hD χm k) (sq_nonneg _) (by positivity)).trans_eq ?_)
  rw [decayProd_succ]; dsimp [x, n]; push_cast; ring_nf

private theorem integrable_aMinus_fiber_chiStepTerm {n : ℕ} {D : Set (PhotonMomenta (n + 1))}
    (hD : MeasurableSet D) (i : Fin (n + 2)) (j : Fin (n + 1))
    {g : ConfigSpace n → ℂ} (hg : MemLp g 2 volume) :
    ∀ᵐ x : ConfigSpace (n + 1) ∂volume, Integrable (fun q : Vec3 ↦
      (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
        chiStepTerm n D j g (insertCoord i q x.1, x.2 - q)) volume :=
  i.lastCases (Eventually.of_forall (integrable_last_fiber_chiStepTerm n D j g)) fun l ↦
    if hlj : l = j then
      by subst hlj; exact Eventually.of_forall (integrable_diag_fiber_chiStepTerm hD l g)
    else integrable_offDiag_fiber_chiStepTerm hD hlj hg

private theorem integrable_aMinus_fiber_chiStep {n : ℕ} {D : Set (PhotonMomenta (n + 1))}
    (hD : MeasurableSet D) (i : Fin (n + 2)) {g : ConfigSpace n → ℂ} (hg : MemLp g 2 volume) :
    ∀ᵐ x : ConfigSpace (n + 1) ∂volume, Integrable (fun q : Vec3 ↦
      (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
        chiStep n D g (insertCoord i q x.1, x.2 - q)) volume := by
  filter_upwards [eventually_all.mpr fun j : Fin (n + 1) ↦
    integrable_aMinus_fiber_chiStepTerm hD i j hg] with x hx
  have hsum : ∀ s : Finset (Fin (n + 1)), Integrable (fun q : Vec3 ↦ ∑ j ∈ s,
      (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * chiStepTerm n D j g (insertCoord i q x.1, x.2 - q))
      volume := by
    intro s; induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih =>
      simp_rw [Finset.sum_cons]; exact ((hx a).add ih).congr (Eventually.of_forall fun _ ↦ rfl)
  exact (hsum Finset.univ).congr (Eventually.of_forall fun q ↦ by
    simp [chiStep_apply, Finset.mul_sum])

/-- Every annihilation fiber of `chiStepLp n D hD g` is integrable almost everywhere. -/
theorem integrable_aMinus_fiber_chiStepLp (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (hD : MeasurableSet D) (g : SectorHilbert n) (i : Fin (n + 2)) :
    ∀ᵐ x : ConfigSpace (n + 1) ∂volume, Integrable (fun q : Vec3 ↦
      (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) *
        chiStepLp n D hD g (insertCoord i q x.1, x.2 - q)) volume := by
  filter_upwards [integrable_aMinus_fiber_chiStep hD i (Lp.memLp g),
    ae_ae_of_ae_prod ((measurePreserving_insertCoord_sub i).quasiMeasurePreserving.ae_eq_comp
      (coeFn_chiStepLp n D hD g))] with x hint hxeq
  exact hint.congr (hxeq.mono fun q hq ↦ congrArg _ hq.symm)

private theorem aMinusTerm_chiStep_ae_sum {n : ℕ} {D : Set (PhotonMomenta (n + 1))}
    (hD : MeasurableSet D) (l : Fin (n + 1)) {g : ConfigSpace n → ℂ} (hg : MemLp g 2 volume) :
    aMinusTerm (n + 1) l.castSucc (chiStep n D g) =ᵐ[volume]
      fun x ↦ ∑ j : Fin (n + 1), aMinusTerm (n + 1) l.castSucc (chiStepTerm n D j g) x := by
  have hrec : ∀ s : Finset (Fin (n + 1)),
      (∀ᵐ x : ConfigSpace (n + 1) ∂volume, Integrable (fun q : Vec3 ↦
        (((Real.sqrt ‖q‖)⁻¹ : ℝ) : ℂ) * (∑ j ∈ s, chiStepTerm n D j g)
          (insertCoord l.castSucc q x.1, x.2 - q)) volume) ∧
      aMinusTerm (n + 1) l.castSucc (∑ j ∈ s, chiStepTerm n D j g) =ᵐ[volume]
        fun x ↦ ∑ j ∈ s, aMinusTerm (n + 1) l.castSucc (chiStepTerm n D j g) x := by
    intro s; induction s using Finset.cons_induction with
    | empty => exact ⟨Eventually.of_forall fun _ ↦ by simp, Eventually.of_forall fun _ ↦ by simp⟩
    | cons a s _ ih =>
      simp only [Finset.sum_cons]
      have ha := integrable_aMinus_fiber_chiStepTerm hD l.castSucc a hg
      refine ⟨by filter_upwards [ha, ih.1] with x h1 h2
                 exact (h1.add h2).congr (Eventually.of_forall fun q ↦ by simp [mul_add]), ?_⟩
      filter_upwards [aMinusTerm_add_ae l.castSucc ha ih.1, ih.2] with x hadd hsum
      rw [hadd, Pi.add_apply, hsum]
  have hfun : chiStep n D g = ∑ j : Fin (n + 1), chiStepTerm n D j g := by
    ext x; simp [chiStep_apply]
  exact hfun ▸ (hrec Finset.univ).2

/-- Off-last-coordinate annihilation on the recursive step:
$\sum_{l < n + 2} \hat A^-_{n+2, l}(\chi_{n+2} g)$. -/
def offLastAMinusStepFn (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (g : ConfigSpace n → ℂ) (x : ConfigSpace (n + 1)) : ℂ :=
  ∑ l : Fin (n + 1), aMinusTerm (n + 1) l.castSucc (chiStep n D g) x

theorem offLastAMinusStepFn_def (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (g : ConfigSpace n → ℂ) :
    offLastAMinusStepFn n D g =
      fun x ↦ ∑ l : Fin (n + 1), aMinusTerm (n + 1) l.castSucc (chiStep n D g) x := by rfl

@[simp]
theorem offLastAMinusStepFn_apply (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (g : ConfigSpace n → ℂ) (x : ConfigSpace (n + 1)) :
    offLastAMinusStepFn n D g x =
      ∑ l : Fin (n + 1), aMinusTerm (n + 1) l.castSucc (chiStep n D g) x := by rfl

private theorem memLp_finsetSum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- `offLastAMinusStepFn n D g` belongs to $L^2(\mathrm{ConfigSpace}(n + 1))$. -/
theorem MemLp.offLastAMinusStepFn {n : ℕ} {D : Set (PhotonMomenta (n + 1))}
    (hD : MeasurableSet D) {g : ConfigSpace n → ℂ} (hg : MemLp g 2 volume) :
    MemLp (Papers.arxiv_2311_12870.offLastAMinusStepFn n D g) 2 volume := by
  rw [offLastAMinusStepFn_def]
  exact memLp_finsetSum Finset.univ fun l _ ↦ (memLp_finsetSum Finset.univ fun j _ ↦
    MemLp.aMinusTerm_chiStepTerm hD l j hg).ae_eq (aMinusTerm_chiStep_ae_sum hD l hg).symm

/-- $L^2$ sector wrapper for `offLastAMinusStepFn`. -/
def offLastAMinusStepLp (n : ℕ) (D : Set (PhotonMomenta (n + 1))) (hD : MeasurableSet D)
    (g : SectorHilbert n) : SectorHilbert (n + 1) :=
  (MemLp.offLastAMinusStepFn hD (Lp.memLp g)).toLp (offLastAMinusStepFn n D g)

theorem offLastAMinusStepLp_def (n : ℕ) (D : Set (PhotonMomenta (n + 1))) (hD : MeasurableSet D)
    (g : SectorHilbert n) :
    offLastAMinusStepLp n D hD g =
      (MemLp.offLastAMinusStepFn hD (Lp.memLp g)).toLp (offLastAMinusStepFn n D g) := by rfl

theorem coeFn_offLastAMinusStepLp (n : ℕ) (D : Set (PhotonMomenta (n + 1))) (hD : MeasurableSet D)
    (g : SectorHilbert n) :
    (offLastAMinusStepLp n D hD g : ConfigSpace (n + 1) → ℂ) =ᵐ[volume]
      offLastAMinusStepFn n D g := MemLp.coeFn_toLp _

private theorem coeFn_finsetSum_sector {n : ℕ} {ι : Type*} (s : Finset ι)
    (v : ι → SectorHilbert n) :
    ((∑ a ∈ s, v a : SectorHilbert n) : ConfigSpace n → ℂ) =ᵐ[volume]
      fun x ↦ ∑ a ∈ s, v a x := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact Lp.coeFn_zero ℂ 2 (volume : Measure (ConfigSpace n))
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    filter_upwards [Lp.coeFn_add (v a) (∑ b ∈ s, v b), ih] with x hadd hs
    rw [hadd, Pi.add_apply, hs]

theorem offLastAMinusStepLp_eq_sum (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (hD : MeasurableSet D) (g : SectorHilbert n) :
    offLastAMinusStepLp n D hD g =
      ∑ j : Fin (n + 1), ∑ l : Fin (n + 1), aMinusChiStepTermLp n D hD l j g := by
  apply Lp.ext
  filter_upwards [coeFn_offLastAMinusStepLp n D hD g,
    coeFn_finsetSum_sector Finset.univ (fun j ↦ ∑ l, aMinusChiStepTermLp n D hD l j g),
    eventually_all.mpr fun j ↦ coeFn_finsetSum_sector Finset.univ
      (fun l ↦ aMinusChiStepTermLp n D hD l j g),
    eventually_all.mpr fun l ↦ eventually_all.mpr fun j ↦ coeFn_aMinusChiStepTermLp n D hD l j g,
    eventually_all.mpr fun l ↦ aMinusTerm_chiStep_ae_sum hD l (Lp.memLp g)]
    with x hx1 hx2 hx3 hx4 hx5
  rw [hx1, offLastAMinusStepFn_apply, hx2]
  exact (Finset.sum_congr rfl fun l _ ↦ hx5 l).trans
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ ↦ by
      rw [hx3 j]; exact Finset.sum_congr rfl fun l _ ↦ (hx4 l j).symm))

/-- Sharpened uniform contraction $\|\sum_{l < n+2} \hat A^-_{n+2, l}(\chi_{n+2} g)\| \le
\frac{1}{4}\|g\|$. -/
theorem norm_offLastAMinusStepLp_le_quarter (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (hD : MeasurableSet D) (g : SectorHilbert n) :
    ‖offLastAMinusStepLp n D hD g‖ ≤ (1 / 4 : ℝ) * ‖g‖ := by
  let x : ℝ := ((n + 2 : ℕ) : ℝ)
  let B : ℝ := (2 * Real.pi / ((n + 1 : ℕ) : ℝ)) * Real.exp (-Real.exp x) *
    Real.exp (-2 * x) * ‖g‖ ^ 2
  have hterm : ∀ l j : Fin (n + 1), ‖aMinusChiStepTermLp n D hD l j g‖ ^ 2 ≤ B := fun l j ↦ by
    by_cases hlj : l = j
    · exact hlj ▸ norm_aMinusChiStepTermLp_diag_sq_le_sharpened n D hD l g
    · refine (norm_aMinusChiStepTermLp_offDiag_sq_le_sharpened n D hD hlj g).trans ?_
      have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hdiv : 2 * Real.pi / (9 * ((n + 1 : ℕ) : ℝ)) ≤ 2 * Real.pi / ((n + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hn1 (by linarith)
      dsimp [B]; gcongr
  have hcard : ((Finset.univ : Finset (Fin (n + 1))).card : ℝ) = ((n + 1 : ℕ) : ℝ) := by simp
  have hsum_sq : ‖offLastAMinusStepLp n D hD g‖ ^ 2 ≤
      ((n + 1 : ℕ) : ℝ) ^ 3 * (2 * Real.pi) * Real.exp (-Real.exp x) *
        Real.exp (-2 * x) * ‖g‖ ^ 2 := by
    rw [offLastAMinusStepLp_eq_sum]
    have hin : ∀ j : Fin (n + 1),
        ‖∑ l : Fin (n + 1), aMinusChiStepTermLp n D hD l j g‖ ^ 2 ≤
          ((n + 1 : ℕ) : ℝ) ^ 2 * B := fun j ↦ by
      refine (norm_sum_sq_le_card_mul_sum_norm_sq Finset.univ _).trans ?_; rw [hcard]
      have hs := (Finset.sum_le_sum fun l _ ↦ hterm l j).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, hcard])
      exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)
    refine (norm_sum_sq_le_card_mul_sum_norm_sq Finset.univ _).trans ?_; rw [hcard]
    have hs := (Finset.sum_le_sum fun j _ ↦ hin j).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, hcard])
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq ?_
    dsimp [B]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hx2 : 2 ≤ x := by dsimp [x]; push_cast; linarith
  have hx3_exp : ((n + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-2 * x) ≤ 27 / 8 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hnx : ((n + 1 : ℕ) : ℝ) ≤ x := by dsimp [x]; push_cast; linarith
    have h1 : x ≤ (3 / 2 : ℝ) * Real.exp (2 * x / 3) := by
      linarith [Real.add_one_le_exp (2 * x / 3)]
    exact (by gcongr : ((n + 1 : ℕ) : ℝ) ^ 3 ≤ x ^ 3).trans
      ((by gcongr : x ^ 3 ≤ ((3 / 2 : ℝ) * Real.exp (2 * x / 3)) ^ 3).trans_eq
        (by rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf))
  have hexp_exp : Real.exp (-Real.exp x) ≤ 1 / 432 := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
    have he2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 5
    have he7 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7) 7
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at he2 he7
    have h7x : (7 : ℝ) ≤ Real.exp x :=
      (by norm_num at he2; linarith : (7 : ℝ) ≤ Real.exp 2).trans (Real.exp_le_exp.mpr hx2)
    exact (by norm_num at he7; linarith : (432 : ℝ) ≤ Real.exp 7).trans (Real.exp_le_exp.mpr h7x)
  have hcoef : ((n + 1 : ℕ) : ℝ) ^ 3 * (2 * Real.pi) * Real.exp (-Real.exp x) *
      Real.exp (-2 * x) ≤ (1 / 4 : ℝ) ^ 2 := by
    have hpi8 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
    calc ((n + 1 : ℕ) : ℝ) ^ 3 * (2 * Real.pi) * Real.exp (-Real.exp x) * Real.exp (-2 * x)
      _ = (((n + 1 : ℕ) : ℝ) ^ 3 * Real.exp (-2 * x)) *
            ((2 * Real.pi) * Real.exp (-Real.exp x)) := by ring
      _ ≤ (27 / 8 : ℝ) * (8 * (1 / 432 : ℝ)) := mul_le_mul hx3_exp
          (mul_le_mul hpi8 hexp_exp (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = (1 / 4 : ℝ) ^ 2 := by norm_num
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    (hsum_sq.trans ((mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)).trans_eq (by ring)))

/-- Uniform contraction $\|\chi_{n+2} g\| \le \frac{1}{2}\|g\|$ for every truncation set `D`. -/
theorem norm_chiStepLp_le_half (n : ℕ) (D : Set (PhotonMomenta (n + 1)))
    (hD : MeasurableSet D) (g : SectorHilbert n) : ‖chiStepLp n D hD g‖ ≤ (1 / 2 : ℝ) * ‖g‖ := by
  let x : ℝ := ((n + 2 : ℕ) : ℝ)
  have hx2 : 2 ≤ x := by dsimp [x]; push_cast; linarith
  have h1 : (((n + 1 : ℕ) : ℝ) * x / 3) * Real.exp (-Real.exp x) ≤ 1 := by
    have hle : ((n + 1 : ℕ) : ℝ) * x / 3 ≤ x ^ 3 := by
      have hnx : ((n + 1 : ℕ) : ℝ) ≤ x := by dsimp [x]; push_cast; linarith
      have hx_le : x ^ 2 ≤ x ^ 3 := by nlinarith
      nlinarith
    exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans (cube_mul_exp_neg_exp_le_one hx2)
  have h2 : Real.exp (-2 * x) ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [neg_mul, Real.exp_neg, show (1 / 2 : ℝ) ^ 2 = (4 : ℝ)⁻¹ by norm_num,
      inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
    have he4 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at he4
    exact (by norm_num at he4; linarith : (4 : ℝ) ≤ Real.exp 4).trans
      (Real.exp_le_exp.mpr (by linarith))
  have hsq : ‖chiStepLp n D hD g‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖g‖) ^ 2 :=
    (norm_chiStepLp_sq_le_sharpened n D hD g).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) zero_le_one)
        (sq_nonneg _)).trans_eq (by ring))
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Off-last annihilation $L^2$ tower $\sum_{l < m+2k+2} \hat A^-_{m+2k+2, l} \chi_{m+2k+2} \in
\mathrm{SectorHilbert}(m + 2k + 1)$. -/
def offLastAMinusTowerLp (m : ℕ) (D : Set (PhotonMomenta (m + 1))) (hD : MeasurableSet D)
    (χm : SectorHilbert m) (k : ℕ) : SectorHilbert (m + 2 * k + 1) :=
  offLastAMinusStepLp (m + 2 * k) (chiTruncSet m D k) (MeasurableSet.chiTruncSet hD k)
    (chiTowerLp m D hD χm k)

theorem offLastAMinusTowerLp_def (m : ℕ) (D : Set (PhotonMomenta (m + 1))) (hD : MeasurableSet D)
    (χm : SectorHilbert m) (k : ℕ) :
    offLastAMinusTowerLp m D hD χm k =
      offLastAMinusStepLp (m + 2 * k) (chiTruncSet m D k) (MeasurableSet.chiTruncSet hD k)
        (chiTowerLp m D hD χm k) := by rfl

@[simp]
theorem offLastAMinusTowerLp_zero (m : ℕ) (D : Set (PhotonMomenta (m + 1))) (hD : MeasurableSet D)
    (χm : SectorHilbert m) :
    offLastAMinusTowerLp m D hD χm 0 = offLastAMinusStepLp m D hD χm := by
  rw [offLastAMinusTowerLp_def]; simp

theorem coeFn_offLastAMinusTowerLp (m : ℕ) (D : Set (PhotonMomenta (m + 1)))
    (hD : MeasurableSet D) (χm : SectorHilbert m) (k : ℕ) :
    (offLastAMinusTowerLp m D hD χm k : ConfigSpace (m + 2 * k + 1) → ℂ) =ᵐ[volume]
      offLastAMinusStepFn (m + 2 * k) (chiTruncSet m D k) (chiTowerLp m D hD χm k) :=
  coeFn_offLastAMinusStepLp _ _ _ _

/-- Combined off-last annihilation $L^2$ bound matching Section 5,
Eq. `\label{A_l_less_than_n_chi_n_j_norm_bound}`. -/
theorem norm_offLastAMinusTowerLp_sq_le (m : ℕ) (D : Set (PhotonMomenta (m + 1)))
    (hD : MeasurableSet D) (χm : SectorHilbert m) (k : ℕ) :
    ‖offLastAMinusTowerLp m D hD χm k‖ ^ 2 ≤
      8 * Real.pi * ((m + 2 * (k + 1) : ℝ) ^ 2) *
        decayProd (10 * Real.pi ^ 2) m (k + 1) * ‖χm‖ ^ 2 := by
  rw [offLastAMinusTowerLp_def, offLastAMinusStepLp_eq_sum]
  let term := fun l j : Fin (m + 2 * k + 1) ↦
    aMinusChiStepTermLp (m + 2 * k) (chiTruncSet m D k) (MeasurableSet.chiTruncSet hD k) l j
      (chiTowerLp m D hD χm k)
  have hsplit : (∑ j, ∑ l, term l j) =
      (∑ j, term j j) + ∑ j, ∑ l ∈ Finset.univ.erase j, term l j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦
      (Finset.add_sum_erase Finset.univ (fun l ↦ term l j) (Finset.mem_univ j)).symm
  rw [hsplit]
  have h2 : ‖(∑ j, term j j) + ∑ j, ∑ l ∈ Finset.univ.erase j, term l j‖ ^ 2 ≤
      2 * ‖∑ j, term j j‖ ^ 2 + 2 * ‖∑ j, ∑ l ∈ Finset.univ.erase j, term l j‖ ^ 2 := by
    have h1 := norm_add_le (∑ j, term j j) (∑ j, ∑ l ∈ Finset.univ.erase j, term l j)
    have hsq : ‖(∑ j, term j j) + ∑ j, ∑ l ∈ Finset.univ.erase j, term l j‖ ^ 2 ≤
        (‖∑ j, term j j‖ + ‖∑ j, ∑ l ∈ Finset.univ.erase j, term l j‖) ^ 2 := by gcongr
    nlinarith [sq_nonneg (‖∑ j, term j j‖ - ‖∑ j, ∑ l ∈ Finset.univ.erase j, term l j‖)]
  have hmono := decayProd_mono_C (C₁ := (2 * Real.pi) ^ 2) (C₂ := 10 * Real.pi ^ 2)
    (by positivity) (by nlinarith [sq_nonneg Real.pi]) m (k + 1)
  have hdiag := norm_sum_aMinusChiStepTermLp_diag_sq_le m D hD χm k
  have hoff := (norm_sum_aMinusChiStepTermLp_offDiag_sq_le m D hD χm k).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono (by positivity)) (sq_nonneg _))
  have hx2 : (4 : ℝ) ≤ (m + 2 * (k + 1) : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (m + 2 * (k + 1) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  have hd_nn : 0 ≤ decayProd (10 * Real.pi ^ 2) m (k + 1) * ‖χm‖ ^ 2 :=
    mul_nonneg (decayProd_nonneg (by positivity) m (k + 1)) (sq_nonneg _)
  have h2_le : 2 ≤ 4 * Real.pi * ((m + 2 * (k + 1) : ℝ) ^ 2) := by nlinarith [Real.two_le_pi]
  have hsum_le : 2 * ‖∑ j, term j j‖ ^ 2 + 2 * ‖∑ j, ∑ l ∈ Finset.univ.erase j, term l j‖ ^ 2 ≤
      (2 + 4 * Real.pi * ((m + 2 * (k + 1) : ℝ) ^ 2)) *
        (decayProd (10 * Real.pi ^ 2) m (k + 1) * ‖χm‖ ^ 2) :=
    (add_le_add (mul_le_mul_of_nonneg_left hdiag zero_le_two)
      (mul_le_mul_of_nonneg_left hoff zero_le_two)).trans_eq (by ring)
  have hcoef : 2 + 4 * Real.pi * ((m + 2 * (k + 1) : ℝ) ^ 2) ≤
      8 * Real.pi * ((m + 2 * (k + 1) : ℝ) ^ 2) := by linarith
  exact (h2.trans hsum_le).trans ((mul_le_mul_of_nonneg_right hcoef hd_nn).trans_eq (by ring))

/-- Sharpened geometric norm bound $\|\mathrm{offLastAMinusTowerLp}\, m\, D\, hD\, \chi_m\, k\| \le
\frac{1}{4}(1/2)^k \|\chi_m\|$ used for Section 8's Young convolution bound. -/
theorem norm_offLastAMinusTowerLp_le_geom (m : ℕ) (D : Set (PhotonMomenta (m + 1)))
    (hD : MeasurableSet D) (χm : SectorHilbert m) :
    ∀ k : ℕ, ‖offLastAMinusTowerLp m D hD χm k‖ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k * ‖χm‖
  | 0 => by simpa [offLastAMinusTowerLp_zero] using norm_offLastAMinusStepLp_le_quarter m D hD χm
  | k + 1 => by
    rw [offLastAMinusTowerLp_def]
    refine (norm_offLastAMinusStepLp_le_quarter _ _ _ _).trans
      ((mul_le_mul_of_nonneg_left (norm_chiTowerLp_succ_le_geom m D hD χm k)
        (by positivity)).trans ?_)
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k * ‖χm‖ := by positivity
    rw [pow_succ]; nlinarith

/-- Summability in `FockHilbert` of the off-last annihilation single-sector states. -/
theorem summable_ketSector_offLastAMinusTowerLp (m : ℕ) (D : Set (PhotonMomenta (m + 1)))
    (hD : MeasurableSet D) (χm : SectorHilbert m) :
    Summable (fun k : ℕ ↦ ketSector (m + 2 * k + 1) (offLastAMinusTowerLp m D hD χm k)) := by
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (((summable_geometric_two).mul_left (1 / 4 : ℝ)).mul_right ‖χm‖))
  rw [norm_ketSector]; simpa [mul_assoc] using norm_offLastAMinusTowerLp_le_geom m D hD χm k

/-- Fock remainder vector $\sum_{k=0}^\infty \ket{\sum_{l < m+2k+2} \hat A^-_{m+2k+2, l}
\chi_{m+2k+2}} \in \mathbf{H}$. -/
def offLastAMinusKet (m : ℕ) (D : Set (PhotonMomenta (m + 1))) (hD : MeasurableSet D)
    (χm : SectorHilbert m) : FockHilbert :=
  ∑' k : ℕ, ketSector (m + 2 * k + 1) (offLastAMinusTowerLp m D hD χm k)

theorem offLastAMinusKet_def (m : ℕ) (D : Set (PhotonMomenta (m + 1))) (hD : MeasurableSet D)
    (χm : SectorHilbert m) :
    offLastAMinusKet m D hD χm =
      ∑' k : ℕ, ketSector (m + 2 * k + 1) (offLastAMinusTowerLp m D hD χm k) := by rfl

private def fockEvalCLM (n : ℕ) : FockHilbert →L[ℂ] SectorHilbert n :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ψ n, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun ψ ↦ by rw [one_mul]; exact lp.norm_apply_le_norm two_ne_zero ψ n)

private theorem tsum_fock_apply {f : ℕ → FockHilbert} (hf : Summable f) (n : ℕ) :
    (∑' k : ℕ, f k) n = ∑' k : ℕ, f k n := (fockEvalCLM n).map_tsum hf

@[simp]
theorem offLastAMinusKet_apply_odd (m : ℕ) (D : Set (PhotonMomenta (m + 1)))
    (hD : MeasurableSet D) (χm : SectorHilbert m) (k : ℕ) :
    offLastAMinusKet m D hD χm (m + 2 * k + 1) = offLastAMinusTowerLp m D hD χm k := by
  rw [offLastAMinusKet_def, tsum_fock_apply (summable_ketSector_offLastAMinusTowerLp m D hD χm),
    tsum_eq_single k]
  · simp
  · intro k' _; exact ketSector_apply_of_ne _ (by omega)

theorem offLastAMinusKet_apply_of_forall_ne (m : ℕ) (D : Set (PhotonMomenta (m + 1)))
    (hD : MeasurableSet D) (χm : SectorHilbert m) {s : ℕ} (hs : ∀ k : ℕ, s ≠ m + 2 * k + 1) :
    offLastAMinusKet m D hD χm s = 0 := by
  rw [offLastAMinusKet_def, tsum_fock_apply (summable_ketSector_offLastAMinusTowerLp m D hD χm)]
  simp [ketSector_apply_of_ne _ (hs _)]

/-- Uniform off-last annihilation Fock norm bound matching Section 5,
Eq. `\label{A_l_less_than_n_chi_n_j_norm_bound_simult}`:
$\|\mathrm{offLastAMinusKet}\|^2 \le C_1 \|\chi_m\|^2$. -/
theorem norm_offLastAMinusKet_sq_le_constC1 (m : ℕ) (D : Set (PhotonMomenta (m + 1)))
    (hD : MeasurableSet D) (χm : SectorHilbert m) :
    ‖offLastAMinusKet m D hD χm‖ ^ 2 ≤ constC1 * ‖χm‖ ^ 2 := by
  rw [fock_norm_sq_eq_tsum]
  have hinj : Function.Injective (fun k : ℕ ↦ m + 2 * k + 1) := fun _ _ h ↦ by dsimp at h; omega
  have hsupp : Function.support (fun s : ℕ ↦ ‖offLastAMinusKet m D hD χm s‖ ^ 2) ⊆
      Set.range (fun k : ℕ ↦ m + 2 * k + 1) := fun s hs ↦ by
    by_contra hnot; apply hs; dsimp only
    rw [offLastAMinusKet_apply_of_forall_ne m D hD χm fun k hk ↦ hnot ⟨k, hk.symm⟩, norm_zero,
      zero_pow two_ne_zero]
  rw [← hinj.tsum_eq hsupp]; simp_rw [offLastAMinusKet_apply_odd]
  have hmaj : Summable (fun k : ℕ ↦ 8 * Real.pi * ((m + 2 * (k + 1) : ℝ) ^ 2) *
      decayProd (10 * Real.pi ^ 2) m (k + 1) * ‖χm‖ ^ 2) := by
    simpa [mul_assoc] using ((summable_weighted_decayProd (by positivity : 0 ≤ 10 * Real.pi ^ 2) m
      ).mul_left (8 * Real.pi)).mul_right (‖χm‖ ^ 2)
  refine ((Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (norm_offLastAMinusTowerLp_sq_le m D hD χm) hmaj).tsum_le_tsum
    (norm_offLastAMinusTowerLp_sq_le m D hD χm) hmaj).trans ?_
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (tsum_weighted_decayProd_le_constC1 m) (sq_nonneg _)

/-- Sharpened Fock norm bound $\|\mathrm{offLastAMinusKet}\, m\, D\, hD\, \chi_m\| \le
\frac{1}{2}\|\chi_m\|$. -/
theorem norm_offLastAMinusKet_le_half (m : ℕ) (D : Set (PhotonMomenta (m + 1)))
    (hD : MeasurableSet D) (χm : SectorHilbert m) :
    ‖offLastAMinusKet m D hD χm‖ ≤ (1 / 2 : ℝ) * ‖χm‖ := by
  rw [offLastAMinusKet_def]
  have hs : Summable (fun k : ℕ ↦
      ‖ketSector (m + 2 * k + 1) (offLastAMinusTowerLp m D hD χm k)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (((summable_geometric_two).mul_left (1 / 4 : ℝ)).mul_right ‖χm‖)
    rw [norm_ketSector]; simpa [mul_assoc] using norm_offLastAMinusTowerLp_le_geom m D hD χm k
  refine ((norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun k ↦ by
      rw [norm_ketSector]; simpa [mul_assoc] using norm_offLastAMinusTowerLp_le_geom m D hD χm k)
      (((summable_geometric_two).mul_right ‖χm‖).mul_left (1 / 4 : ℝ)))).trans_eq ?_
  rw [tsum_mul_left, tsum_mul_right, tsum_geometric_two]; ring

end Papers.arxiv_2311_12870
end
end
