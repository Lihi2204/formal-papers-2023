/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Domingos, João Xavier, "Distributed
   detection of ARMA signals", arXiv:2304.07225 (v1), https://arxiv.org/abs/2304.07225. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.DifferenceEquation.FractionalDifference.ZTransform
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecificLimits.Normed
public import Papers.arxiv_2304_07225.CholeskyARMA

import PaperLib.FieldTheory.IsAlgClosed.Roots
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Complex $\mathcal{Z}$-Transforms, ARMA Pole-Residue Expansion, and Asymptotic Signal Energy

Formalizes Section 2.2 (region of absolute convergence, $\mathcal{Z}$-transform via canonical
`FractionalDifference.zTransform` / `FractionalDifference.zTransformROC`, and simple-pole partial
fraction inversion) and Sections 6.2–6.3 (Theorem 4 single-agent asymptotic whitened signal energy,
network energy aggregation, and strongly vs. weakly informative agents) of João Domingos and João
Xavier, *"Distributed detection of ARMA signals"* (`arXiv:2304.07225v1`). `Assumption3` uses the
corrected `rawWhitenedDenom`/`rawWhitenedNum` of `Defs.lean` (fixing the $p_i \leftrightarrow q_i$
transposition in eqs. (415)/(985); see `README.md#formalization-notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2304_07225

open Filter Asymptotics ProbabilityTheory PaperLib
open scoped Topology

/-! ### 1. Poles, Residues, and Partial Fraction Inversion for Reduced ARMA Transfers -/

section SingleAgent
variable {C D : Polynomial ℝ}

theorem IsReducedARMATransfer.denom_ne_zero (hCD : IsReducedARMATransfer C D) : C ≠ 0 :=
  fun h0 ↦ by simpa [h0] using hCD.denom_coeff_zero

theorem IsReducedARMATransfer.num_ne_zero (hCD : IsReducedARMATransfer C D) : D ≠ 0 := by
  obtain ⟨w₁, hw₁, _⟩ := hCD.unique_dominant_pole
  exact fun h0 ↦ hCD.no_common_roots w₁ hw₁ (by simp [h0])

theorem IsReducedARMATransfer.map_denom_ne_zero (hCD : IsReducedARMATransfer C D) :
    C.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hCD.denom_ne_zero

theorem IsReducedARMATransfer.map_separable (hCD : IsReducedARMATransfer C D) :
    (C.map (algebraMap ℝ ℂ)).Separable := hCD.separable.map

theorem IsReducedARMATransfer.map_degree_lt (hCD : IsReducedARMATransfer C D) :
    (D.map (algebraMap ℝ ℂ)).degree < (C.map (algebraMap ℝ ℂ)).degree := by
  simpa [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective] using hCD.degree_lt

private lemma rootSet_map_complex (C : Polynomial ℝ) :
    (C.map (algebraMap ℝ ℂ)).rootSet ℂ = C.rootSet ℂ := by
  ext w; simp [Polynomial.rootSet, Polynomial.aroots_def]

private lemma aeval_eq_zero_of_mem_rootSet {w : ℂ} (hw : w ∈ C.rootSet ℂ) :
    Polynomial.aeval w C = 0 := (Polynomial.mem_rootSet.mp hw).2

theorem IsReducedARMATransfer.ne_zero_of_mem_rootSet (hCD : IsReducedARMATransfer C D)
    {w : ℂ} (hw : w ∈ C.rootSet ℂ) : w ≠ 0 := fun hw0 ↦ by
  have h1 : Polynomial.aeval (0 : ℂ) C = 1 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, hCD.denom_coeff_zero, map_one]
  exact one_ne_zero (h1.symm.trans (hw0 ▸ aeval_eq_zero_of_mem_rootSet hw))

theorem IsReducedARMATransfer.rootSet_nonempty (hCD : IsReducedARMATransfer C D) :
    (C.rootSet ℂ).Nonempty := by
  obtain ⟨w₁, hw₁, _⟩ := hCD.unique_dominant_pole
  exact ⟨w₁, Polynomial.mem_rootSet.mpr ⟨hCD.denom_ne_zero, hw₁⟩⟩

/-- Complex $\mathcal{Z}$-plane pole $p = w^{-1}$ associated to a lag-polynomial root $w$. -/
def armaPole (w : ℂ) : ℂ := w⁻¹
theorem armaPole_def (w : ℂ) : armaPole w = w⁻¹ := by rfl

/-- Partial-fraction residue $r = -w^{-1} D(w) / C'(w)$ at simple pole $p = w^{-1}$ (240)/(998). -/
def armaResidue (C D : Polynomial ℝ) (w : ℂ) : ℂ :=
  -w⁻¹ * (Polynomial.aeval w D / Polynomial.aeval w (Polynomial.derivative C))
theorem armaResidue_def (C D : Polynomial ℝ) (w : ℂ) :
    armaResidue C D w =
      -w⁻¹ * (Polynomial.aeval w D / Polynomial.aeval w (Polynomial.derivative C)) := by rfl

theorem IsReducedARMATransfer.armaPole_ne_zero (hCD : IsReducedARMATransfer C D)
    {w : ℂ} (hw : w ∈ C.rootSet ℂ) : armaPole w ≠ 0 :=
  inv_ne_zero (hCD.ne_zero_of_mem_rootSet hw)

theorem IsReducedARMATransfer.norm_armaPole_le_one (hCD : IsReducedARMATransfer C D)
    {w : ℂ} (hw : w ∈ C.rootSet ℂ) : ‖armaPole w‖ ≤ 1 := by
  rw [armaPole_def, norm_inv]
  exact inv_le_one_of_one_le₀ (hCD.poles_stable w (aeval_eq_zero_of_mem_rootSet hw))

private lemma ne_zero_of_coeff_zero_eq_one_mem_rootSet (hC0 : C.coeff 0 = 1)
    {w : ℂ} (hw : w ∈ C.rootSet ℂ) : w ≠ 0 := fun hw0 ↦ by
  have h1 : Polynomial.aeval (0 : ℂ) C = 1 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, hC0, map_one]
  exact one_ne_zero (h1.symm.trans (hw0 ▸ aeval_eq_zero_of_mem_rootSet hw))

private lemma aeval_derivative_ne_zero_of_separable (hsep : C.Separable)
    {w : ℂ} (hw : w ∈ C.rootSet ℂ) : Polynomial.aeval w (Polynomial.derivative C) ≠ 0 := by
  obtain ⟨a, b, hab⟩ := hsep.map (f := algebraMap ℝ ℂ)
  intro hd
  have h1 := congrArg (Polynomial.eval w) hab
  rw [Polynomial.derivative_map] at h1
  simp [Polynomial.eval_map_algebraMap, aeval_eq_zero_of_mem_rootSet hw, hd] at h1

theorem IsReducedARMATransfer.armaResidue_ne_zero (hCD : IsReducedARMATransfer C D)
    {w : ℂ} (hw : w ∈ C.rootSet ℂ) : armaResidue C D w ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hCD.ne_zero_of_mem_rootSet hw)))
    (div_ne_zero (hCD.no_common_roots w (aeval_eq_zero_of_mem_rootSet hw))
      (aeval_derivative_ne_zero_of_separable hCD.separable hw))

/-- General Section 2.2 punctured-limit residue formula (eq. (240)) for any simple-pole denominator
$C$ with $C(0) = 1$, without requiring stability or a unique dominant pole. -/
theorem tendsto_armaResidue_of_separable (hC0 : C.coeff 0 = 1) (hsep : C.Separable)
    (D : Polynomial ℝ) {w : ℂ} (hw : w ∈ C.rootSet ℂ) :
    Tendsto
      (fun z : ℂ ↦ (1 - armaPole w * z⁻¹) * (Polynomial.aeval z⁻¹ D / Polynomial.aeval z⁻¹ C))
      (𝓝[≠] (armaPole w)) (𝓝 (armaResidue C D w)) := by
  set Cℂ : Polynomial ℂ := C.map (algebraMap ℝ ℂ)
  set Dℂ : Polynomial ℂ := D.map (algebraMap ℝ ℂ)
  set Q : Polynomial ℂ := Cℂ /ₘ (Polynomial.X - Polynomial.C w)
  have hw0 : w ≠ 0 := ne_zero_of_coeff_zero_eq_one_mem_rootSet hC0 hw
  have hp0 : armaPole w ≠ 0 := inv_ne_zero hw0
  have hroot : Cℂ.IsRoot w := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    exact aeval_eq_zero_of_mem_rootSet hw
  have hfac : (Polynomial.X - Polynomial.C w) * Q = Cℂ :=
    Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot
  have hQw : Q.eval w = Polynomial.aeval w (Polynomial.derivative C) := by
    have hd := congrArg (Polynomial.eval w ∘ Polynomial.derivative) hfac
    simp only [Function.comp_apply, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
      zero_mul, add_zero] at hd
    rw [hd, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
  have hinv : ContinuousAt (fun z : ℂ ↦ z⁻¹) (armaPole w) := continuousAt_inv₀ hp0
  have hD_lim : Tendsto (fun z : ℂ ↦ Dℂ.eval z⁻¹) (𝓝 (armaPole w)) (𝓝 (Polynomial.aeval w D)) := by
    simpa [Dℂ, Function.comp_def, armaPole_def, inv_inv, Polynomial.eval_map_algebraMap] using
      Dℂ.continuous.continuousAt.tendsto.comp hinv
  have hQ_lim : Tendsto (fun z : ℂ ↦ Q.eval z⁻¹) (𝓝 (armaPole w))
      (𝓝 (Polynomial.aeval w (Polynomial.derivative C))) := by
    simpa [Function.comp_def, armaPole_def, inv_inv, hQw] using
      Q.continuous.continuousAt.tendsto.comp hinv
  refine ((tendsto_const_nhds.mul
    (hD_lim.div hQ_lim (aeval_derivative_ne_zero_of_separable hsep hw))).mono_left
      nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hp0),
    eventually_mem_nhdsWithin] with z _hz0 hzp
  have huw : z⁻¹ - w ≠ 0 := sub_ne_zero.mpr fun h ↦
    (Set.mem_compl_singleton_iff.mp hzp) (by rw [armaPole_def, ← h, inv_inv])
  have hC_eval : Polynomial.aeval z⁻¹ C = (z⁻¹ - w) * Q.eval z⁻¹ := by
    rw [← Polynomial.eval_map_algebraMap]; change Cℂ.eval z⁻¹ = _; simp [← hfac]
  have h1 : 1 - armaPole w * z⁻¹ = -w⁻¹ * (z⁻¹ - w) := by
    rw [armaPole_def, show (1 : ℂ) = w⁻¹ * w from (inv_mul_cancel₀ hw0).symm]; ring
  dsimp only [Pi.div_apply]
  rw [h1, hC_eval, show Dℂ.eval z⁻¹ = D.aeval z⁻¹ from Polynomial.eval_map_algebraMap _ _]
  rw [← mul_div_mul_left (D.aeval z⁻¹) (Q.eval z⁻¹) huw]; ring

/-- Punctured-limit residue formula matching eqs. (240) and (998). -/
theorem IsReducedARMATransfer.tendsto_armaResidue (hCD : IsReducedARMATransfer C D)
    {w : ℂ} (hw : w ∈ C.rootSet ℂ) :
    Tendsto
      (fun z : ℂ ↦ (1 - armaPole w * z⁻¹) * (Polynomial.aeval z⁻¹ D / Polynomial.aeval z⁻¹ C))
      (𝓝[≠] (armaPole w)) (𝓝 (armaResidue C D w)) :=
  tendsto_armaResidue_of_separable hCD.denom_coeff_zero hCD.separable D hw

private lemma one_sub_C_mul_X_mul_geom (p : ℂ) :
    ((1 - Polynomial.C p * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) *
      PowerSeries.mk (fun k ↦ p ^ k) = 1 := by
  ext k
  rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X, sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_mk,
    PowerSeries.coeff_C_mul]
  cases k <;> simp [pow_succ']

private lemma poly_coe_sum {ι : Type*} (s : Finset ι) (g : ι → Polynomial ℂ) :
    ((∑ i ∈ s, g i : Polynomial ℂ) : PowerSeries ℂ) = ∑ i ∈ s, (g i : PowerSeries ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Polynomial.coe_add, ih]

/-- **General Section 2.2 partial fraction closed form** (eq. (245)) for any strictly-proper
simple-pole rational transfer ($C(0) = 1$, $\deg D < \deg C$, $C$ separable). -/
theorem armaTransferCoeff_eq_sum_rootSet_of_separable
    (hC0 : C.coeff 0 = 1) (hdeg : D.degree < C.degree) (hsep : C.Separable) (k : ℕ) :
    (armaTransferCoeff C D k : ℂ) =
      ∑ w : C.rootSet ℂ, armaResidue C D (w : ℂ) * (armaPole (w : ℂ)) ^ k := by
  have hC_ne : C ≠ 0 := fun h0 ↦ by simp [h0] at hC0
  have hmap_ne : C.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hC_ne
  have hmap_deg : (D.map (algebraMap ℝ ℂ)).degree < (C.map (algebraMap ℝ ℂ)).degree := by
    simpa [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective] using hdeg
  set Cℂ : Polynomial ℂ := C.map (algebraMap ℝ ℂ)
  set Dℂ : Polynomial ℂ := D.map (algebraMap ℝ ℂ)
  let S : PowerSeries ℂ := ∑ w : C.rootSet ℂ,
    PowerSeries.C (armaResidue C D (w : ℂ)) * PowerSeries.mk (fun m ↦ (armaPole (w : ℂ)) ^ m)
  have hunit : IsUnit (Cℂ : PowerSeries ℂ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      Polynomial.coeff_coe, Polynomial.coeff_map, hC0, map_one]; exact isUnit_one
  have hmap_coe : ∀ P : Polynomial ℝ, PowerSeries.map (algebraMap ℝ ℂ) (P : PowerSeries ℝ) =
      (P.map (algebraMap ℝ ℂ) : PowerSeries ℂ) :=
    fun P ↦ by ext m; simp [PowerSeries.coeff_map, Polynomial.coeff_coe]
  have hL : (Cℂ : PowerSeries ℂ) * PowerSeries.map (algebraMap ℝ ℂ) (armaTransferSeries C D) =
      (Dℂ : PowerSeries ℂ) := by
    have hmul := congrArg (PowerSeries.map (algebraMap ℝ ℂ))
      (coe_mul_armaTransferSeries (hC0 ▸ one_ne_zero) D)
    rw [map_mul, hmap_coe, hmap_coe] at hmul; exact hmul
  have hR : (Cℂ : PowerSeries ℂ) * S = (Dℂ : PowerSeries ℂ) := by
    rw [Finset.mul_sum]
    have hD_sum : Dℂ = ∑ w : C.rootSet ℂ,
        Polynomial.C (Dℂ.eval (w : ℂ) / Cℂ.derivative.eval (w : ℂ)) *
          (Cℂ /ₘ (Polynomial.X - Polynomial.C (w : ℂ))) :=
      (Polynomial.eq_sum_rootSet_lagrange hmap_ne hsep.map hmap_deg).trans (Fintype.sum_equiv
        (Equiv.subtypeEquivRight fun x ↦ by rw [rootSet_map_complex]) _ _ fun _ ↦ rfl)
    rw [hD_sum, poly_coe_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hw0 : (w : ℂ) ≠ 0 := ne_zero_of_coeff_zero_eq_one_mem_rootSet hC0 w.2
    have hroot : Cℂ.IsRoot (w : ℂ) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
      exact aeval_eq_zero_of_mem_rootSet w.2
    have hfac : Cℂ = (Cℂ /ₘ (Polynomial.X - Polynomial.C (w : ℂ))) *
        (Polynomial.C (-(w : ℂ)) * (1 - Polynomial.C (armaPole (w : ℂ)) * Polynomial.X)) := by
      have hlin : Polynomial.X - Polynomial.C (w : ℂ) =
          Polynomial.C (-(w : ℂ)) * (1 - Polynomial.C (armaPole (w : ℂ)) * Polynomial.X) := by
        simp [armaPole_def, mul_sub, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hw0]; ring
      rw [← hlin, mul_comm, Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot]
    have hres_mul : armaResidue C D (w : ℂ) * (-(w : ℂ)) =
        Dℂ.eval (w : ℂ) / Cℂ.derivative.eval (w : ℂ) := by
      rw [armaResidue_def, mul_right_comm, neg_mul_neg, inv_mul_cancel₀ hw0, one_mul]
      simp [Dℂ, Cℂ, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    have hgeom : (Cℂ : PowerSeries ℂ) * PowerSeries.mk (fun m ↦ (armaPole (w : ℂ)) ^ m) =
        ((Cℂ /ₘ (Polynomial.X - Polynomial.C (w : ℂ))) : PowerSeries ℂ) *
          PowerSeries.C (-(w : ℂ)) := by
      conv_lhs => rw [hfac]
      rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, mul_assoc,
        one_sub_C_mul_X_mul_geom, mul_one]
    rw [mul_left_comm, hgeom,
      show PowerSeries.C (armaResidue C D (w : ℂ)) *
        (((Cℂ /ₘ (Polynomial.X - Polynomial.C (w : ℂ))) : PowerSeries ℂ) *
          PowerSeries.C (-(w : ℂ))) =
        (PowerSeries.C (armaResidue C D (w : ℂ)) * PowerSeries.C (-(w : ℂ))) *
          ((Cℂ /ₘ (Polynomial.X - Polynomial.C (w : ℂ))) : PowerSeries ℂ) by ring,
      ← map_mul, hres_mul, Polynomial.coe_mul, Polynomial.coe_C]
  simpa [S, map_sum, PowerSeries.coeff_C_mul, armaTransferCoeff_apply] using
    congrArg (PowerSeries.coeff k) (hunit.mul_left_cancel (hL.trans hR.symm))

/-- **Partial fraction closed form** (eqs. (245) & (994)):
$\widehat{\theta}(k) = \sum_{w \in C.\mathrm{rootSet}\;\mathbb{C}} r_w\, p_w^k$. -/
theorem IsReducedARMATransfer.armaTransferCoeff_eq_sum_rootSet
    (hCD : IsReducedARMATransfer C D) (k : ℕ) :
    (armaTransferCoeff C D k : ℂ) =
      ∑ w : C.rootSet ℂ, armaResidue C D (w : ℂ) * (armaPole (w : ℂ)) ^ k :=
  armaTransferCoeff_eq_sum_rootSet_of_separable hCD.denom_coeff_zero hCD.degree_lt hCD.separable k

/-! ### 2. Dominant Pole, Spectral Radius, and Rational $\mathcal{Z}$-Transform ROC -/

/-- Unique complex root $w_1$ of $C$ minimizing $\|w\|$ (hence maximizing $|w^{-1}|$). -/
def dominantRoot (hCD : IsReducedARMATransfer C D) : ℂ := hCD.unique_dominant_pole.choose
theorem dominantRoot_def (hCD : IsReducedARMATransfer C D) :
    dominantRoot hCD = hCD.unique_dominant_pole.choose := by rfl

/-- Unique dominant pole $p_1 = w_1^{-1}$ of `IsReducedARMATransfer C D` (eq. (419)). -/
def dominantPole (hCD : IsReducedARMATransfer C D) : ℂ := armaPole (dominantRoot hCD)
theorem dominantPole_def (hCD : IsReducedARMATransfer C D) :
    dominantPole hCD = armaPole (dominantRoot hCD) := by rfl

/-- Residue $r_1$ at the unique dominant pole $p_1$. -/
def dominantResidue (hCD : IsReducedARMATransfer C D) : ℂ := armaResidue C D (dominantRoot hCD)
theorem dominantResidue_def (hCD : IsReducedARMATransfer C D) :
    dominantResidue hCD = armaResidue C D (dominantRoot hCD) := by rfl

/-- Maximum pole magnitude $\rho_i = |p_{i,1}| = \|\mathrm{dominantPole}(hCD)\|$ (eq. (419)). -/
def poleSpectralRadius (hCD : IsReducedARMATransfer C D) : ℝ := ‖dominantPole hCD‖
theorem poleSpectralRadius_def (hCD : IsReducedARMATransfer C D) :
    poleSpectralRadius hCD = ‖dominantPole hCD‖ := by rfl

theorem dominantRoot_mem_rootSet (hCD : IsReducedARMATransfer C D) :
    dominantRoot hCD ∈ C.rootSet ℂ :=
  Polynomial.mem_rootSet.mpr ⟨hCD.denom_ne_zero, hCD.unique_dominant_pole.choose_spec.1⟩

theorem poleSpectralRadius_pos (hCD : IsReducedARMATransfer C D) : 0 < poleSpectralRadius hCD :=
  norm_pos_iff.mpr (hCD.armaPole_ne_zero (dominantRoot_mem_rootSet hCD))

theorem poleSpectralRadius_le_one (hCD : IsReducedARMATransfer C D) : poleSpectralRadius hCD ≤ 1 :=
  hCD.norm_armaPole_le_one (dominantRoot_mem_rootSet hCD)

theorem dominantResidue_ne_zero (hCD : IsReducedARMATransfer C D) : dominantResidue hCD ≠ 0 :=
  hCD.armaResidue_ne_zero (dominantRoot_mem_rootSet hCD)

theorem norm_armaPole_lt_poleSpectralRadius (hCD : IsReducedARMATransfer C D)
    {w : ℂ} (hw : w ∈ C.rootSet ℂ) (hne : w ≠ dominantRoot hCD) :
    ‖armaPole w‖ < poleSpectralRadius hCD := by
  rw [armaPole_def, poleSpectralRadius_def, dominantPole_def, armaPole_def, norm_inv, norm_inv]
  exact inv_strictAnti₀
    (norm_pos_iff.mpr (hCD.ne_zero_of_mem_rootSet (dominantRoot_mem_rootSet hCD)))
    (hCD.unique_dominant_pole.choose_spec.2 w (aeval_eq_zero_of_mem_rootSet hw) hne)

theorem norm_armaPole_le_poleSpectralRadius (hCD : IsReducedARMATransfer C D)
    {w : ℂ} (hw : w ∈ C.rootSet ℂ) : ‖armaPole w‖ ≤ poleSpectralRadius hCD := by
  rcases eq_or_ne w (dominantRoot hCD) with rfl | hne
  · exact le_rfl
  · exact (norm_armaPole_lt_poleSpectralRadius hCD hw hne).le

private lemma exists_subdominant_radius_lt (hCD : IsReducedARMATransfer C D) :
    ∃ r : ℝ, 0 ≤ r ∧ r < poleSpectralRadius hCD ∧
      ∀ w : C.rootSet ℂ, (w : ℂ) ≠ dominantRoot hCD → ‖armaPole (w : ℂ)‖ ≤ r := by
  classical
  let s : Finset (C.rootSet ℂ) := Finset.univ.erase ⟨dominantRoot hCD, dominantRoot_mem_rootSet hCD⟩
  rcases s.eq_empty_or_nonempty with hs | hs
  · exact ⟨0, le_rfl, poleSpectralRadius_pos hCD, fun w hw ↦ False.elim (Finset.notMem_empty w
      (hs ▸ Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mp hw, Finset.mem_univ w⟩))⟩
  · obtain ⟨w₀, hw₀⟩ := id hs
    exact ⟨s.sup' hs fun w ↦ ‖armaPole (w : ℂ)‖,
      (norm_nonneg _).trans (Finset.le_sup' (fun w : C.rootSet ℂ ↦ ‖armaPole (w : ℂ)‖) hw₀),
      (Finset.sup'_lt_iff hs).mpr fun (w : C.rootSet ℂ) hw ↦
        norm_armaPole_lt_poleSpectralRadius hCD w.2
          (Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hw).1),
      fun w hw ↦ Finset.le_sup' (fun u : C.rootSet ℂ ↦ ‖armaPole (u : ℂ)‖)
        (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mp hw, Finset.mem_univ w⟩)⟩

private lemma tendsto_sum_finset {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter ℕ} (s : Finset ι) {f : ι → ℕ → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- General Section 2.2 region-of-convergence inclusion (eq. (227)): for any strictly-proper
simple-pole rational transfer ($C(0) = 1$, $\deg D < \deg C$, $C$ separable), every nonzero
$z \in \mathbb{C}$ strictly outside all poles ($\forall w \in C.\mathrm{rootSet}\;\mathbb{C},\;
\|p_w\| < \|z\|$) lies in `FractionalDifference.zTransformROC`. -/
theorem mem_zTransformROC_armaTransferCoeff_of_forall_pole_lt
    (hC0 : C.coeff 0 = 1) (hdeg : D.degree < C.degree) (hsep : C.Separable)
    {z : ℂ} (hz0 : z ≠ 0) (hz : ∀ w : C.rootSet ℂ, ‖armaPole (w : ℂ)‖ < ‖z‖) :
    z ∈ FractionalDifference.zTransformROC (fun k ↦ (armaTransferCoeff C D k : ℂ)) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let B : C.rootSet ℂ → ℕ → ℝ :=
    fun w k ↦ ‖armaResidue C D (w : ℂ)‖ * ‖armaPole (w : ℂ) * z⁻¹‖ ^ k
  rw [FractionalDifference.mem_zTransformROC_iff, FractionalDifference.hasZTransformAt_iff]
  refine ⟨hz0, Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (summable_sum (s := Finset.univ) (f := B) fun w _ ↦ ?_)⟩
  · dsimp only [B]
    rw [armaTransferCoeff_eq_sum_rootSet_of_separable hC0 hdeg hsep k, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
    rw [mul_assoc, ← mul_pow, norm_mul, norm_pow]
  · have hq : ‖armaPole (w : ℂ) * z⁻¹‖ < 1 := by
      rw [norm_mul, norm_inv]
      exact (div_lt_one hz_pos).mpr (hz w)
    exact (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left ‖armaResidue C D (w : ℂ)‖

theorem mem_zTransformROC_armaTransferCoeff_of_lt (hCD : IsReducedARMATransfer C D)
    {z : ℂ} (hz : poleSpectralRadius hCD < ‖z‖) :
    z ∈ FractionalDifference.zTransformROC (fun k ↦ (armaTransferCoeff C D k : ℂ)) :=
  mem_zTransformROC_armaTransferCoeff_of_forall_pole_lt hCD.denom_coeff_zero hCD.degree_lt
    hCD.separable (norm_pos_iff.mp ((poleSpectralRadius_pos hCD).trans hz))
    fun w ↦ (norm_armaPole_le_poleSpectralRadius hCD w.2).trans_lt hz

theorem poleSpectralRadius_lt_norm_of_mem_zTransformROC (hCD : IsReducedARMATransfer C D) {z : ℂ}
    (hz : z ∈ FractionalDifference.zTransformROC (fun k ↦ (armaTransferCoeff C D k : ℂ))) :
    poleSpectralRadius hCD < ‖z‖ := by
  classical
  rw [FractionalDifference.mem_zTransformROC_iff, FractionalDifference.hasZTransformAt_iff] at hz
  by_contra hnot
  let p₁ : ℂ := dominantPole hCD
  have hp₁_ne : p₁ ≠ 0 := hCD.armaPole_ne_zero (dominantRoot_mem_rootSet hCD)
  have hinv_le : ‖p₁⁻¹‖ ≤ ‖z⁻¹‖ := by
    rw [norm_inv, norm_inv]; exact inv_anti₀ (norm_pos_iff.mpr hz.1) (not_lt.mp hnot)
  have hsum_p₁ : Summable fun k : ℕ ↦ ‖(armaTransferCoeff C D k : ℂ) * p₁⁻¹ ^ k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hinv_le k) (norm_nonneg _))
      hz.2
  let w₁ : C.rootSet ℂ := ⟨dominantRoot hCD, dominantRoot_mem_rootSet hCD⟩
  have hexp : ∀ k : ℕ, (armaTransferCoeff C D k : ℂ) * p₁⁻¹ ^ k = dominantResidue hCD +
      ∑ w ∈ Finset.univ.erase w₁, armaResidue C D (w : ℂ) * (armaPole (w : ℂ) * p₁⁻¹) ^ k := by
    intro k
    rw [hCD.armaTransferCoeff_eq_sum_rootSet k, Finset.sum_mul,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ w₁)]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun w _ ↦ by rw [mul_assoc, ← mul_pow])
    change armaResidue C D (dominantRoot hCD) * p₁ ^ k * p₁⁻¹ ^ k = dominantResidue hCD
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hp₁_ne, one_pow, mul_one, dominantResidue_def]
  have hsub_lim : Tendsto
      (fun k : ℕ ↦ ∑ w ∈ Finset.univ.erase w₁,
        armaResidue C D (w : ℂ) * (armaPole (w : ℂ) * p₁⁻¹) ^ k)
      atTop (𝓝 (∑ _w ∈ Finset.univ.erase w₁, (0 : ℂ))) :=
    tendsto_sum_finset (Finset.univ.erase w₁) fun w hw ↦ by
      have hne : (w : ℂ) ≠ dominantRoot hCD := Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hw).1
      have hq : ‖armaPole (w : ℂ) * p₁⁻¹‖ < 1 := by
        rw [norm_mul, norm_inv]
        exact (div_lt_one (poleSpectralRadius_pos hCD)).mpr
          (norm_armaPole_lt_poleSpectralRadius hCD w.2 hne)
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul
        (armaResidue C D (w : ℂ))
  rw [Finset.sum_const_zero] at hsub_lim
  have hc : Tendsto (fun k : ℕ ↦ (armaTransferCoeff C D k : ℂ) * p₁⁻¹ ^ k)
      atTop (𝓝 (dominantResidue hCD + 0)) :=
    (tendsto_const_nhds.add hsub_lim).congr fun k ↦ (hexp k).symm
  rw [add_zero] at hc
  exact dominantResidue_ne_zero hCD
    (norm_eq_zero.mp (tendsto_nhds_unique hc.norm hsum_p₁.tendsto_atTop_zero))

/-- Exact ROC characterization (eq. (227) & L420):
$\mathcal{ROC} = \{z \in \mathbb{C} \mid \rho_i < \|z\|\}$. -/
theorem mem_zTransformROC_armaTransferCoeff_iff (hCD : IsReducedARMATransfer C D) {z : ℂ} :
    z ∈ FractionalDifference.zTransformROC (fun k ↦ (armaTransferCoeff C D k : ℂ)) ↔
      poleSpectralRadius hCD < ‖z‖ :=
  ⟨poleSpectralRadius_lt_norm_of_mem_zTransformROC hCD,
    mem_zTransformROC_armaTransferCoeff_of_lt hCD⟩

/-- General Section 2.2 partial-fraction form of the $\mathcal{Z}$-transform (eq. (235)) for any
strictly-proper simple-pole rational transfer ($C(0) = 1$, $\deg D < \deg C$, $C$ separable)
outside its poles. -/
theorem zTransform_armaTransferCoeff_eq_sum_rootSet_of_separable
    (hC0 : C.coeff 0 = 1) (hdeg : D.degree < C.degree) (hsep : C.Separable)
    {z : ℂ} (hz0 : z ≠ 0) (hz : ∀ w : C.rootSet ℂ, ‖armaPole (w : ℂ)‖ < ‖z‖) :
    FractionalDifference.realZTransform (armaTransferCoeff C D) z =
      ∑ w : C.rootSet ℂ, armaResidue C D (w : ℂ) / (1 - armaPole (w : ℂ) * z⁻¹) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hterm : ∀ k : ℕ, (armaTransferCoeff C D k : ℂ) * z⁻¹ ^ k =
      ∑ w : C.rootSet ℂ, armaResidue C D (w : ℂ) * (armaPole (w : ℂ) * z⁻¹) ^ k := fun k ↦ by
    rw [armaTransferCoeff_eq_sum_rootSet_of_separable hC0 hdeg hsep k, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [mul_assoc, ← mul_pow]
  rw [FractionalDifference.realZTransform_def, FractionalDifference.zTransform_def, funext hterm]
  refine (hasSum_sum fun w _ ↦ ?_).tsum_eq
  have hq : ‖armaPole (w : ℂ) * z⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv]
    exact (div_lt_one hz_pos).mpr (hz w)
  rw [div_eq_mul_inv]
  exact (hasSum_geometric_of_norm_lt_one hq).mul_left (armaResidue C D (w : ℂ))

/-- Partial-fraction form of the $\mathcal{Z}$-transform for $\|z\| > \rho_i$ (eq. (235)). -/
theorem zTransform_armaTransferCoeff_eq_sum_rootSet (hCD : IsReducedARMATransfer C D)
    {z : ℂ} (hz : poleSpectralRadius hCD < ‖z‖) :
    FractionalDifference.realZTransform (armaTransferCoeff C D) z =
      ∑ w : C.rootSet ℂ, armaResidue C D (w : ℂ) / (1 - armaPole (w : ℂ) * z⁻¹) :=
  zTransform_armaTransferCoeff_eq_sum_rootSet_of_separable hCD.denom_coeff_zero hCD.degree_lt
    hCD.separable (norm_pos_iff.mp ((poleSpectralRadius_pos hCD).trans hz))
    fun w ↦ (norm_armaPole_le_poleSpectralRadius hCD w.2).trans_lt hz

/-- General Section 2.2 rational transfer-function evaluation of the $\mathcal{Z}$-transform
(eq. (224)) for any strictly-proper simple-pole rational transfer outside its poles. -/
theorem zTransform_armaTransferCoeff_eq_aeval_div_of_separable
    (hC0 : C.coeff 0 = 1) (hdeg : D.degree < C.degree) (hsep : C.Separable)
    {z : ℂ} (hz0 : z ≠ 0) (hz : ∀ w : C.rootSet ℂ, ‖armaPole (w : ℂ)‖ < ‖z‖) :
    FractionalDifference.realZTransform (armaTransferCoeff C D) z =
      Polynomial.aeval z⁻¹ D / Polynomial.aeval z⁻¹ C := by
  have hC_ne0 : C ≠ 0 := fun h0 ↦ by simp [h0] at hC0
  have hmap_ne : C.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hC_ne0
  have hmap_deg : (D.map (algebraMap ℝ ℂ)).degree < (C.map (algebraMap ℝ ℂ)).degree := by
    simpa [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective] using hdeg
  set Cℂ : Polynomial ℂ := C.map (algebraMap ℝ ℂ)
  set Dℂ : Polynomial ℂ := D.map (algebraMap ℝ ℂ)
  have hC_ne : Cℂ.eval z⁻¹ ≠ 0 := fun h0 ↦ by
    have hmem : z⁻¹ ∈ C.rootSet ℂ :=
      rootSet_map_complex C ▸ (Polynomial.mem_rootSet_of_ne hmap_ne).mpr h0
    have hlt := hz ⟨z⁻¹, hmem⟩
    rw [armaPole_def, inv_inv] at hlt; exact lt_irrefl _ hlt
  rw [zTransform_armaTransferCoeff_eq_sum_rootSet_of_separable hC0 hdeg hsep hz0 hz,
    ← Polynomial.eval_map_algebraMap D z⁻¹, ← Polynomial.eval_map_algebraMap C z⁻¹,
    Polynomial.eval_div_eval_eq_sum_rootSet hmap_ne hsep.map hmap_deg hC_ne]
  symm
  refine (Fintype.sum_equiv (Equiv.subtypeEquivRight fun x ↦ by rw [rootSet_map_complex]) _
    (fun w : C.rootSet ℂ ↦
      (Dℂ.eval (w : ℂ) / Cℂ.derivative.eval (w : ℂ)) / (z⁻¹ - (w : ℂ)))
    (fun _ ↦ rfl)).trans (Finset.sum_congr rfl fun w _ ↦ ?_)
  have hw0 : (w : ℂ) ≠ 0 := ne_zero_of_coeff_zero_eq_one_mem_rootSet hC0 w.2
  have hden : 1 - armaPole (w : ℂ) * z⁻¹ = -(w : ℂ)⁻¹ * (z⁻¹ - (w : ℂ)) := by
    rw [armaPole_def, show (1 : ℂ) = (w : ℂ)⁻¹ * (w : ℂ) from (inv_mul_cancel₀ hw0).symm]; ring
  rw [armaResidue_def, hden, mul_div_mul_left _ _ (neg_ne_zero.mpr (inv_ne_zero hw0))]
  simp [Dℂ, Cℂ, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]

/-- Rational transfer-function evaluation of the $\mathcal{Z}$-transform for $\|z\| > \rho_i$
(eqs. (224) & (985)): $X(z^{-1}) = D(z^{-1}) / C(z^{-1})$. -/
theorem zTransform_armaTransferCoeff_eq_aeval_div (hCD : IsReducedARMATransfer C D)
    {z : ℂ} (hz : poleSpectralRadius hCD < ‖z‖) :
    FractionalDifference.realZTransform (armaTransferCoeff C D) z =
      Polynomial.aeval z⁻¹ D / Polynomial.aeval z⁻¹ C :=
  zTransform_armaTransferCoeff_eq_aeval_div_of_separable hCD.denom_coeff_zero hCD.degree_lt
    hCD.separable (norm_pos_iff.mp ((poleSpectralRadius_pos hCD).trans hz))
    fun w ↦ (norm_armaPole_le_poleSpectralRadius hCD w.2).trans_lt hz

/-! ### 3. Theorem 4: Single-Agent Asymptotic Whitened Signal Energy (Section 6.2) -/

private lemma isLittleO_regimeA_of_bdd {g : ℕ → ℝ} (hbdd : ∃ M : ℝ, ∀ k : ℕ, |g k| ≤ M) :
    g =o[atTop] TimeScaling.regimeA.eval := by
  obtain ⟨M, hM⟩ := hbdd
  rw [isLittleO_timeScaling_iff_tendsto_div]
  refine squeeze_zero_norm (fun k ↦ ?_)
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
      Tendsto (fun k : ℕ ↦ max M 0 / ((k : ℝ) + 1)) atTop (𝓝 0))
  rw [TimeScaling.eval_regimeA, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  exact div_le_div_of_nonneg_right ((hM k).trans (le_max_left M 0)) (by positivity)

private lemma norm_add_sq_sub_norm_sq_le (a b : ℂ) :
    |‖a + b‖ ^ 2 - ‖a‖ ^ 2| ≤ 2 * ‖a‖ * ‖b‖ + ‖b‖ ^ 2 := by
  have hdiff : |‖a + b‖ - ‖a‖| ≤ ‖b‖ := by simpa using abs_norm_sub_norm_le (a + b) a
  have hsum : 0 ≤ ‖a + b‖ + ‖a‖ := by positivity
  calc |‖a + b‖ ^ 2 - ‖a‖ ^ 2| = |‖a + b‖ - ‖a‖| * (‖a + b‖ + ‖a‖) := by
        rw [← abs_of_nonneg hsum, ← abs_mul]; ring_nf
    _ ≤ ‖b‖ * (2 * ‖a‖ + ‖b‖) :=
        mul_le_mul hdiff (by linarith [norm_add_le a b]) hsum (norm_nonneg b)
    _ = 2 * ‖a‖ * ‖b‖ + ‖b‖ ^ 2 := by ring

private lemma sum_range_pow_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ m ∈ Finset.range n, r ^ m ≤ (1 - r)⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hr1)]
  have hgeom : (∑ m ∈ Finset.range n, r ^ m) * (1 - r) = 1 - r ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  linarith [pow_nonneg hr0 n]

/-- Uniform boundedness of $u(k) = \sum_{m=0}^k \widehat{\theta}_i(m)^2 - |r_{i,1}|^2 (k + 1)$
when $\rho_i = 1$ (eqs. (1034)–(1042)). -/
theorem exists_abs_sum_sq_sub_le_of_poleSpectralRadius_eq_one
    (hCD : IsReducedARMATransfer C D) (hρ : poleSpectralRadius hCD = 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ,
      |(∑ m ∈ Finset.range (k + 1), (armaTransferCoeff C D m) ^ 2) -
        ‖dominantResidue hCD‖ ^ 2 * ((k : ℝ) + 1)| ≤ M := by
  classical
  obtain ⟨r, hr0, hr_lt, hr_bound⟩ := exists_subdominant_radius_lt hCD
  have hr1 : r < 1 := hr_lt.trans_eq hρ
  let w₁ : C.rootSet ℂ := ⟨dominantRoot hCD, dominantRoot_mem_rootSet hCD⟩
  let s : Finset (C.rootSet ℂ) := Finset.univ.erase w₁
  let B : ℝ := ∑ w ∈ s, ‖armaResidue C D (w : ℂ)‖
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let K : ℝ := 2 * ‖dominantResidue hCD‖ * B + B ^ 2
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K * (1 - r)⁻¹, mul_nonneg hK0 (inv_nonneg.mpr (sub_nonneg.mpr hr1.le)), fun k ↦ ?_⟩
  have hrew : (∑ m ∈ Finset.range (k + 1), (armaTransferCoeff C D m) ^ 2) -
      ‖dominantResidue hCD‖ ^ 2 * ((k : ℝ) + 1) =
      ∑ m ∈ Finset.range (k + 1), ((armaTransferCoeff C D m) ^ 2 - ‖dominantResidue hCD‖ ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  rw [hrew]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun m _ ↦ (?_ : _ ≤ K * r ^ m)).trans ?_)
  · let a : ℂ := dominantResidue hCD * (dominantPole hCD) ^ m
    let b : ℂ := ∑ w ∈ s, armaResidue C D (w : ℂ) * (armaPole (w : ℂ)) ^ m
    have hab : (armaTransferCoeff C D m : ℂ) = a + b := by
      rw [hCD.armaTransferCoeff_eq_sum_rootSet m, ← Finset.add_sum_erase _ _ (Finset.mem_univ w₁)]
      rfl
    have ha_norm : ‖a‖ = ‖dominantResidue hCD‖ := by
      have hp1 : ‖dominantPole hCD‖ = 1 := hρ; simp [a, hp1]
    have hb_norm : ‖b‖ ≤ B * r ^ m :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun w hw ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _)
            (hr_bound w (Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hw).1)) m)
          (norm_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm)
    have hr_sq : (r ^ m) ^ 2 ≤ r ^ m := by
      simpa [sq] using mul_le_mul_of_nonneg_right (pow_le_one₀ hr0 hr1.le) (pow_nonneg hr0 m)
    rw [show (armaTransferCoeff C D m) ^ 2 = ‖a + b‖ ^ 2 by
      rw [← hab, Complex.norm_real, Real.norm_eq_abs, sq_abs], ← ha_norm]
    have hquad := mul_le_mul_of_nonneg_left hr_sq (sq_nonneg B)
    nlinarith [norm_add_sq_sub_norm_sq_le a b, ha_norm, hb_norm, norm_nonneg a, norm_nonneg b]
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_one_sub hr0 hr1 (k + 1)) hK0

/-- **Theorem 4, critical regime $\rho_i = 1$** (`\label{theorem:single_agent_energy}`, (1025)). -/
theorem theorem4_single_agent_energy_regimeA
    (hCD : IsReducedARMATransfer C D) (hρ : poleSpectralRadius hCD = 1) :
    (fun k ↦ (∑ m ∈ Finset.range (k + 1), (armaTransferCoeff C D m) ^ 2) -
        ‖dominantResidue hCD‖ ^ 2 * TimeScaling.regimeA.eval k)
      =o[atTop] TimeScaling.regimeA.eval := by
  obtain ⟨M, _, hM⟩ := exists_abs_sum_sq_sub_le_of_poleSpectralRadius_eq_one hCD hρ
  exact isLittleO_regimeA_of_bdd ⟨M, fun k ↦ by simpa [TimeScaling.eval_regimeA] using hM k⟩

/-- Square-summability of `armaTransferCoeff C D` in the subcritical regime $\rho_i < 1$. -/
theorem summable_sq_armaTransferCoeff_of_poleSpectralRadius_lt_one
    (hCD : IsReducedARMATransfer C D) (hρ : poleSpectralRadius hCD < 1) :
    Summable fun m : ℕ ↦ (armaTransferCoeff C D m) ^ 2 := by
  let B : ℝ := ∑ w : C.rootSet ℂ, ‖armaResidue C D (w : ℂ)‖
  let ρ : ℝ := poleSpectralRadius hCD
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith [poleSpectralRadius_pos hCD]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one (sq_nonneg ρ) hρ2_lt).mul_left (B ^ 2))
  have habs : |armaTransferCoeff C D m| ≤ B * ρ ^ m := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hCD.armaTransferCoeff_eq_sum_rootSet m]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun w _ ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_armaPole_le_poleSpectralRadius hCD w.2) m)
        (norm_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm)
  simpa only [sq_abs, mul_pow, pow_right_comm] using pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Strict positivity $\sum_{m=0}^\infty \widehat{\theta}_i(m)^2 > 0$ when $\rho_i < 1$. -/
theorem tsum_sq_armaTransferCoeff_pos_of_poleSpectralRadius_lt_one
    (hCD : IsReducedARMATransfer C D) (hρ : poleSpectralRadius hCD < 1) :
    0 < ∑' m : ℕ, (armaTransferCoeff C D m) ^ 2 := by
  have hex : ∃ m : ℕ, armaTransferCoeff C D m ≠ 0 := by
    by_contra! hall
    have hser : armaTransferSeries C D = 0 := by ext m; simpa [armaTransferCoeff_apply] using hall m
    have hDps : (D : PowerSeries ℝ) = 0 := by
      rw [← coe_mul_armaTransferSeries (hCD.denom_coeff_zero ▸ one_ne_zero) D, hser, mul_zero]
    exact hCD.num_ne_zero (by
      ext m
      simpa [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff m) hDps)
  obtain ⟨m₀, hm₀⟩ := hex
  exact (sq_pos_of_ne_zero hm₀).trans_le
    ((summable_sq_armaTransferCoeff_of_poleSpectralRadius_lt_one hCD hρ).le_tsum m₀
      fun _ _ ↦ sq_nonneg _)

/-- Exact complex Gram-sum identity in the subcritical regime $\rho_i < 1$ (eq. (1026)). -/
theorem ofReal_tsum_sq_armaTransferCoeff_eq_sum_rootSet
    (hCD : IsReducedARMATransfer C D) (hρ : poleSpectralRadius hCD < 1) :
    ((∑' m : ℕ, (armaTransferCoeff C D m) ^ 2 : ℝ) : ℂ) =
      ∑ w₁ : C.rootSet ℂ, ∑ w₂ : C.rootSet ℂ,
        (armaResidue C D (w₁ : ℂ) * star (armaResidue C D (w₂ : ℂ))) /
          (1 - armaPole (w₁ : ℂ) * star (armaPole (w₂ : ℂ))) := by
  have h1 := Complex.hasSum_ofReal.mpr
    (summable_sq_armaTransferCoeff_of_poleSpectralRadius_lt_one hCD hρ).hasSum
  have hterm : ∀ m : ℕ, (((armaTransferCoeff C D m) ^ 2 : ℝ) : ℂ) =
      ∑ w₁ : C.rootSet ℂ, ∑ w₂ : C.rootSet ℂ,
        (armaResidue C D (w₁ : ℂ) * star (armaResidue C D (w₂ : ℂ))) *
          (armaPole (w₁ : ℂ) * star (armaPole (w₂ : ℂ))) ^ m := fun m ↦ by
    have hself : (((armaTransferCoeff C D m) ^ 2 : ℝ) : ℂ) =
        (armaTransferCoeff C D m : ℂ) * star (armaTransferCoeff C D m : ℂ) := by
      push_cast; rw [Complex.star_def, Complex.conj_ofReal, sq]
    rw [hself, hCD.armaTransferCoeff_eq_sum_rootSet m, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w₂ _ ↦ by rw [star_mul, star_pow, mul_pow]; ring
  refine h1.unique (funext hterm ▸ hasSum_sum fun w₁ _ ↦ hasSum_sum fun w₂ _ ↦ ?_)
  have hq : ‖armaPole (w₁ : ℂ) * star (armaPole (w₂ : ℂ))‖ < 1 := by
    rw [norm_mul, norm_star]
    have hle := mul_le_mul (norm_armaPole_le_poleSpectralRadius hCD w₁.2)
      (norm_armaPole_le_poleSpectralRadius hCD w₂.2) (norm_nonneg _) (poleSpectralRadius_pos hCD).le
    nlinarith [poleSpectralRadius_pos hCD]
  rw [div_eq_mul_inv]; exact (hasSum_geometric_of_norm_lt_one hq).mul_left _

private lemma tsum_sq_eq_re_sum_rootSet
    (hCD : IsReducedARMATransfer C D) (hρ : poleSpectralRadius hCD < 1) :
    (∑' m : ℕ, (armaTransferCoeff C D m) ^ 2) =
      (∑ w₁ : C.rootSet ℂ, ∑ w₂ : C.rootSet ℂ,
        (armaResidue C D (w₁ : ℂ) * star (armaResidue C D (w₂ : ℂ))) /
          (1 - armaPole (w₁ : ℂ) * star (armaPole (w₂ : ℂ)))).re := by
  simpa using congrArg Complex.re (ofReal_tsum_sq_armaTransferCoeff_eq_sum_rootSet hCD hρ)

/-- **Theorem 4, subcritical regime $\rho_i < 1$** (`\label{theorem:single_agent_energy}`,
eq. (1026)). -/
theorem theorem4_single_agent_energy_regimeB
    (hCD : IsReducedARMATransfer C D) (hρ : poleSpectralRadius hCD < 1) :
    (fun k ↦ (∑ m ∈ Finset.range (k + 1), (armaTransferCoeff C D m) ^ 2) -
        (∑ w₁ : C.rootSet ℂ, ∑ w₂ : C.rootSet ℂ,
          (armaResidue C D (w₁ : ℂ) * star (armaResidue C D (w₂ : ℂ))) /
            (1 - armaPole (w₁ : ℂ) * star (armaPole (w₂ : ℂ)))).re)
      =o[atTop] TimeScaling.regimeB.eval := by
  rw [isLittleO_timeScaling_iff_tendsto_div]
  simp only [TimeScaling.eval_regimeB, div_one, ← tsum_sq_eq_re_sum_rootSet hCD hρ]
  have hlim := ((summable_sq_armaTransferCoeff_of_poleSpectralRadius_lt_one
    hCD hρ).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  rw [← sub_self (∑' m : ℕ, (armaTransferCoeff C D m) ^ 2)]; exact hlim.sub_const _

end SingleAgent

/-! ### 5. Network Energy Aggregation & Weakly Informative Agents (Sections 6.2–6.3) -/

/-- **Assumption 3 (Network ARMA models)** across all $N$ agents. -/
@[expose]
def Assumption3 {N : ℕ} (M : DistributedARMA N) (C D : Fin N → Polynomial ℝ) : Prop :=
  ∀ i, (∃ G : Polynomial ℝ, G.coeff 0 ≠ 0 ∧ rawWhitenedDenom M i = G * C i ∧
          rawWhitenedNum M i = G * D i) ∧ IsReducedARMATransfer (C i) (D i)
theorem assumption3_def {N : ℕ} (M : DistributedARMA N) (C D : Fin N → Polynomial ℝ) :
    Assumption3 M C D =
      (∀ i, (∃ G : Polynomial ℝ, G.coeff 0 ≠ 0 ∧ rawWhitenedDenom M i = G * C i ∧
              rawWhitenedNum M i = G * D i) ∧ IsReducedARMATransfer (C i) (D i)) := by rfl

theorem Assumption3.of_uncancelled {N : ℕ} {M : DistributedARMA N}
    (h : ∀ i, IsReducedARMATransfer (rawWhitenedDenom M i) (rawWhitenedNum M i)) :
    Assumption3 M (rawWhitenedDenom M) (rawWhitenedNum M) :=
  fun i ↦ ⟨⟨1, by simp, (one_mul _).symm, (one_mul _).symm⟩, h i⟩

theorem Assumption3.armaWhiteningFilter_eq_armaTransferCoeff {N : ℕ} {M : DistributedARMA N}
    {C D : Fin N → Polynomial ℝ} (hA3 : Assumption3 M C D) (i : Fin N) (k : ℕ) :
    armaWhiteningFilter M.sigma (M.p i) (M.q i) (M.a i) (M.b i) (armaSignalSeq M i) k =
      armaTransferCoeff (C i) (D i) k := by
  obtain ⟨⟨G, hG0, hDen, hNum⟩, hCD⟩ := hA3 i
  exact armaWhiteningFilter_armaSignalSeq_eq_armaTransferCoeff_of_mul M i hG0
    (hCD.denom_coeff_zero ▸ one_ne_zero) hDen hNum k

section Network
variable {N : ℕ} [NeZero N] {M : DistributedARMA N} {C D : Fin N → Polynomial ℝ}

/-- Maximum pole magnitude $\rho = \max_{1 \le i \le N} \rho_i$ across the network (eq. (1053)). -/
def networkMaxRadius (hA3 : Assumption3 M C D) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ poleSpectralRadius (hA3 i).2
theorem networkMaxRadius_def (hA3 : Assumption3 M C D) :
    networkMaxRadius hA3 =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ poleSpectralRadius (hA3 i).2 := by rfl

private lemma poleSpectralRadius_le_max (hA3 : Assumption3 M C D) (i : Fin N) :
    poleSpectralRadius (hA3 i).2 ≤ networkMaxRadius hA3 :=
  Finset.le_sup' (fun j : Fin N ↦ poleSpectralRadius (hA3 j).2) (Finset.mem_univ i)

theorem networkMaxRadius_pos (hA3 : Assumption3 M C D) : 0 < networkMaxRadius hA3 :=
  (poleSpectralRadius_pos (hA3 0).2).trans_le (poleSpectralRadius_le_max hA3 0)

theorem networkMaxRadius_le_one (hA3 : Assumption3 M C D) : networkMaxRadius hA3 ≤ 1 :=
  Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ poleSpectralRadius_le_one (hA3 i).2

/-- Subset $\mathcal{I} \subseteq \{1, \dots, N\}$ of strongly informative agents (1058)/(1062). -/
def stronglyInformativeSet (hA3 : Assumption3 M C D) : Finset (Fin N) :=
  if networkMaxRadius hA3 = 1 then Finset.univ.filter fun i ↦ poleSpectralRadius (hA3 i).2 = 1
  else Finset.univ
theorem stronglyInformativeSet_def (hA3 : Assumption3 M C D) :
    stronglyInformativeSet hA3 =
      if networkMaxRadius hA3 = 1 then Finset.univ.filter fun i ↦ poleSpectralRadius (hA3 i).2 = 1
      else Finset.univ := by rfl
theorem stronglyInformativeSet_of_eq_one (hA3 : Assumption3 M C D) (hρ : networkMaxRadius hA3 = 1) :
    stronglyInformativeSet hA3 = Finset.univ.filter fun i ↦ poleSpectralRadius (hA3 i).2 = 1 := by
  simp [stronglyInformativeSet_def, hρ]
theorem stronglyInformativeSet_of_lt_one (hA3 : Assumption3 M C D) (hρ : networkMaxRadius hA3 < 1) :
    stronglyInformativeSet hA3 = Finset.univ := by simp [stronglyInformativeSet_def, hρ.ne]

/-- Network time-scaling regime activated by $\rho = \max_i \rho_i$ (L1056–1063). -/
def networkTimeScaling (hA3 : Assumption3 M C D) : TimeScaling :=
  if networkMaxRadius hA3 = 1 then .regimeA else .regimeB
theorem networkTimeScaling_def (hA3 : Assumption3 M C D) :
    networkTimeScaling hA3 = if networkMaxRadius hA3 = 1 then .regimeA else .regimeB := by rfl
theorem networkTimeScaling_of_eq_one (hA3 : Assumption3 M C D) (hρ : networkMaxRadius hA3 = 1) :
    networkTimeScaling hA3 = .regimeA := by simp [networkTimeScaling_def, hρ]
theorem networkTimeScaling_of_lt_one (hA3 : Assumption3 M C D) (hρ : networkMaxRadius hA3 < 1) :
    networkTimeScaling hA3 = .regimeB := by simp [networkTimeScaling_def, hρ.ne]

/-- Network asymptotic energy rate $\alpha > 0$ matching eqs. (1057) & (1061) verbatim. -/
def networkEnergyRate (hA3 : Assumption3 M C D) : ℝ :=
  if networkMaxRadius hA3 = 1 then
    ∑ i ∈ stronglyInformativeSet hA3, ‖dominantResidue (hA3 i).2‖ ^ 2
  else
    ∑ i ∈ stronglyInformativeSet hA3,
      (∑ w₁ : (C i).rootSet ℂ, ∑ w₂ : (C i).rootSet ℂ,
        (armaResidue (C i) (D i) (w₁ : ℂ) * star (armaResidue (C i) (D i) (w₂ : ℂ))) /
          (1 - armaPole (w₁ : ℂ) * star (armaPole (w₂ : ℂ)))).re
theorem networkEnergyRate_def (hA3 : Assumption3 M C D) :
    networkEnergyRate hA3 =
      if networkMaxRadius hA3 = 1 then
        ∑ i ∈ stronglyInformativeSet hA3, ‖dominantResidue (hA3 i).2‖ ^ 2
      else
        ∑ i ∈ stronglyInformativeSet hA3,
          (∑ w₁ : (C i).rootSet ℂ, ∑ w₂ : (C i).rootSet ℂ,
            (armaResidue (C i) (D i) (w₁ : ℂ) * star (armaResidue (C i) (D i) (w₂ : ℂ))) /
              (1 - armaPole (w₁ : ℂ) * star (armaPole (w₂ : ℂ)))).re := by rfl
theorem networkEnergyRate_of_eq_one (hA3 : Assumption3 M C D) (hρ : networkMaxRadius hA3 = 1) :
    networkEnergyRate hA3 = ∑ i ∈ stronglyInformativeSet hA3, ‖dominantResidue (hA3 i).2‖ ^ 2 := by
  simp [networkEnergyRate_def, hρ]
theorem networkEnergyRate_of_lt_one (hA3 : Assumption3 M C D) (hρ : networkMaxRadius hA3 < 1) :
    networkEnergyRate hA3 = ∑ i : Fin N,
      (∑ w₁ : (C i).rootSet ℂ, ∑ w₂ : (C i).rootSet ℂ,
        (armaResidue (C i) (D i) (w₁ : ℂ) * star (armaResidue (C i) (D i) (w₂ : ℂ))) /
          (1 - armaPole (w₁ : ℂ) * star (armaPole (w₂ : ℂ)))).re := by
  simp [networkEnergyRate_def, stronglyInformativeSet_of_lt_one hA3 hρ, hρ.ne]

theorem networkEnergyRate_pos (hA3 : Assumption3 M C D) : 0 < networkEnergyRate hA3 := by
  rcases lt_or_eq_of_le (networkMaxRadius_le_one hA3) with hρ | hρ
  · rw [networkEnergyRate_of_lt_one hA3 hρ]
    refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    have hi := (poleSpectralRadius_le_max hA3 i).trans_lt hρ
    rw [← tsum_sq_eq_re_sum_rootSet (hA3 i).2 hi]
    exact tsum_sq_armaTransferCoeff_pos_of_poleSpectralRadius_lt_one (hA3 i).2 hi
  · rw [networkEnergyRate_of_eq_one hA3 hρ, stronglyInformativeSet_of_eq_one hA3 hρ]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin N ↦ poleSpectralRadius (hA3 j).2)
    exact Finset.sum_pos
      (fun i _ ↦ sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (dominantResidue_ne_zero (hA3 i).2)))
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀.symm.trans hρ⟩⟩

/-- **Section 6.3 Weakly Informative Agents (regime (a), $\rho = 1$)**: muting measurements
outside any $S \supseteq \mathcal{I}$ preserves `HasEnergyGrowth` at `networkEnergyRate hA3`. -/
theorem muted_network_arma_hasEnergyGrowth_regimeA (hA3 : Assumption3 M C D)
    (hρ : networkMaxRadius hA3 = 1) {S : Finset (Fin N)}
    (hS : (Finset.univ.filter fun i ↦ poleSpectralRadius (hA3 i).2 = 1) ⊆ S) :
    HasEnergyGrowth
      (fun k i ↦ if i ∈ S then
        armaWhiteningFilter M.sigma (M.p i) (M.q i) (M.a i) (M.b i) (armaSignalSeq M i) k
      else 0)
      (networkEnergyRate hA3) .regimeA := by
  have hIS : stronglyInformativeSet hA3 ⊆ S := by rwa [stronglyInformativeSet_of_eq_one hA3 hρ]
  rw [hasEnergyGrowth_def]
  refine ⟨networkEnergyRate_pos hA3, ?_⟩
  have hstrong := IsLittleO.sum (s := stronglyInformativeSet hA3) fun i hi ↦ by
    have hi' : poleSpectralRadius (hA3 i).2 = 1 := by
      rw [stronglyInformativeSet_of_eq_one hA3 hρ] at hi; exact (Finset.mem_filter.mp hi).2
    exact theorem4_single_agent_energy_regimeA (hA3 i).2 hi'
  have hweak : (∑ i ∈ S \ stronglyInformativeSet hA3, fun k ↦
      ∑ m ∈ Finset.range (k + 1), (armaTransferCoeff (C i) (D i) m) ^ 2)
      =o[atTop] TimeScaling.regimeA.eval :=
    IsLittleO.sum fun i hi ↦ by
      have hne1 : poleSpectralRadius (hA3 i).2 ≠ 1 := fun h1 ↦ (Finset.mem_sdiff.mp hi).2
        (by rw [stronglyInformativeSet_of_eq_one hA3 hρ]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
      have hsum := summable_sq_armaTransferCoeff_of_poleSpectralRadius_lt_one (hA3 i).2
        (lt_of_le_of_ne (poleSpectralRadius_le_one (hA3 i).2) hne1)
      refine isLittleO_regimeA_of_bdd ⟨∑' m : ℕ, (armaTransferCoeff (C i) (D i) m) ^ 2, fun k ↦ ?_⟩
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact hsum.sum_le_tsum (Finset.range (k + 1)) fun _ _ ↦ sq_nonneg _
  refine (hweak.add hstrong).congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
  simp only [Finset.sum_apply, networkEnergyRate_of_eq_one hA3 hρ, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← add_sub_assoc, Finset.sum_sdiff hIS]
  rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [hi]]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [hi, hA3.armaWhiteningFilter_eq_armaTransferCoeff]

/-- **Network ARMA cumulative energy growth** (Section 6.2, eqs. (979) & (1053)–(1063)). -/
theorem network_arma_hasEnergyGrowth (hA3 : Assumption3 M C D) :
    HasEnergyGrowth
      (fun k i ↦ armaWhiteningFilter M.sigma (M.p i) (M.q i) (M.a i) (M.b i) (armaSignalSeq M i) k)
      (networkEnergyRate hA3) (networkTimeScaling hA3) := by
  rcases lt_or_eq_of_le (networkMaxRadius_le_one hA3) with hρ | hρ
  · rw [networkTimeScaling_of_lt_one hA3 hρ, hasEnergyGrowth_def]
    refine ⟨networkEnergyRate_pos hA3, ?_⟩
    have hsum := IsLittleO.sum (s := (Finset.univ : Finset (Fin N))) fun i _ ↦
      theorem4_single_agent_energy_regimeB (hA3 i).2
        ((poleSpectralRadius_le_max hA3 i).trans_lt hρ)
    refine hsum.congr' (Eventually.of_forall fun k ↦ ?_) EventuallyEq.rfl
    simp only [Finset.sum_apply, networkEnergyRate_of_lt_one hA3 hρ, TimeScaling.eval_regimeB,
      mul_one, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]; simp_rw [hA3.armaWhiteningFilter_eq_armaTransferCoeff]
  · rw [networkTimeScaling_of_eq_one hA3 hρ]
    simpa using muted_network_arma_hasEnergyGrowth_regimeA hA3 hρ (Finset.subset_univ _)

/-- **Section 6.3 All Agents Informative in Regime (b)** ($\rho < 1$): for any active subset $S$,
the cumulative energy of the muted trajectory converges to $\sum_{i \in S} \alpha_i$. -/
theorem muted_network_energy_tendsto_regimeB (hA3 : Assumption3 M C D)
    (hρ : networkMaxRadius hA3 < 1) (S : Finset (Fin N)) :
    Tendsto
      (fun k ↦ ∑ m ∈ Finset.range (k + 1), ∑ i : Fin N,
        (if i ∈ S then
          armaWhiteningFilter M.sigma (M.p i) (M.q i) (M.a i) (M.b i) (armaSignalSeq M i) m
        else 0) ^ 2)
      atTop
      (𝓝 (∑ i ∈ S,
        (∑ w₁ : (C i).rootSet ℂ, ∑ w₂ : (C i).rootSet ℂ,
          (armaResidue (C i) (D i) (w₁ : ℂ) * star (armaResidue (C i) (D i) (w₂ : ℂ))) /
            (1 - armaPole (w₁ : ℂ) * star (armaPole (w₂ : ℂ)))).re)) := by
  refine (tendsto_sum_finset S
    (f := fun i k ↦ ∑ m ∈ Finset.range (k + 1), (armaTransferCoeff (C i) (D i) m) ^ 2)
    fun i _ ↦ ?_).congr fun k ↦ ?_
  · have hi := (poleSpectralRadius_le_max hA3 i).trans_lt hρ
    rw [← tsum_sq_eq_re_sum_rootSet (hA3 i).2 hi]
    exact ((summable_sq_armaTransferCoeff_of_poleSpectralRadius_lt_one
      (hA3 i).2 hi).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [hi]]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp [hi, hA3.armaWhiteningFilter_eq_armaTransferCoeff]

/-- **Section 6.3 Strict Floor Loss in Regime (b)** ($\rho < 1$, L1071–1072): muting any nonempty
set of agents ($S \ne \mathrm{univ}$) strictly decreases the asymptotic energy floor. -/
theorem muted_network_energy_lt_regimeB (hA3 : Assumption3 M C D)
    (hρ : networkMaxRadius hA3 < 1) {S : Finset (Fin N)} (hS : S ≠ Finset.univ) :
    (∑ i ∈ S,
      (∑ w₁ : (C i).rootSet ℂ, ∑ w₂ : (C i).rootSet ℂ,
        (armaResidue (C i) (D i) (w₁ : ℂ) * star (armaResidue (C i) (D i) (w₂ : ℂ))) /
          (1 - armaPole (w₁ : ℂ) * star (armaPole (w₂ : ℂ)))).re) <
      networkEnergyRate hA3 := by
  have hne : (Finset.univ \ S).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦
    hS (Finset.Subset.antisymm (Finset.subset_univ S) (Finset.sdiff_eq_empty_iff_subset.mp he))
  rw [networkEnergyRate_of_lt_one hA3 hρ, ← Finset.sum_sdiff (Finset.subset_univ S)]
  have hpos : 0 < ∑ i ∈ Finset.univ \ S,
      (∑ w₁ : (C i).rootSet ℂ, ∑ w₂ : (C i).rootSet ℂ,
        (armaResidue (C i) (D i) (w₁ : ℂ) * star (armaResidue (C i) (D i) (w₂ : ℂ))) /
          (1 - armaPole (w₁ : ℂ) * star (armaPole (w₂ : ℂ)))).re :=
    Finset.sum_pos (fun i _ ↦ by
      have hi := (poleSpectralRadius_le_max hA3 i).trans_lt hρ
      rw [← tsum_sq_eq_re_sum_rootSet (hA3 i).2 hi]
      exact tsum_sq_armaTransferCoeff_pos_of_poleSpectralRadius_lt_one (hA3 i).2 hi) hne
  linarith

/-- In regime (b) ($\rho < 1$), muting any nonempty set of agents ($S \ne \mathrm{univ}$) breaks
`HasEnergyGrowth` at the full network rate `networkEnergyRate hA3`. -/
theorem not_muted_network_arma_hasEnergyGrowth_regimeB (hA3 : Assumption3 M C D)
    (hρ : networkMaxRadius hA3 < 1) {S : Finset (Fin N)} (hS : S ≠ Finset.univ) :
    ¬ HasEnergyGrowth
      (fun k i ↦ if i ∈ S then
        armaWhiteningFilter M.sigma (M.p i) (M.q i) (M.a i) (M.b i) (armaSignalSeq M i) k
      else 0)
      (networkEnergyRate hA3) .regimeB := by
  intro hgrow
  have hlim₁ := hgrow.tendsto_div
  simp only [TimeScaling.eval_regimeB, div_one] at hlim₁
  exact (muted_network_energy_lt_regimeB hA3 hρ hS).ne
    (tendsto_nhds_unique (muted_network_energy_tendsto_regimeB hA3 hρ S) hlim₁)

end Network

end Papers.arxiv_2304_07225
