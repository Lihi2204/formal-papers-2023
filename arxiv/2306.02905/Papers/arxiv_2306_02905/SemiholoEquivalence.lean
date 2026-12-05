module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bode, Eder L. Sanchez Quiceno,
   "Inner and Partial non-degeneracy of mixed functions", arXiv:2306.02905,
   https://arxiv.org/abs/2306.02905, DOI: https://doi.org/10.2996/kmj48301. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.02905/README.md.
-/

public import Papers.arxiv_2306_02905.PolarDeformation
public import Papers.arxiv_2306_02905.PartialNonDegeneracy
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Semiholomorphic Isolated-Singularity Equivalence (Proposition 4.2)

This module formalizes the polar sign, axis-transport, and extreme-vertex non-degeneracy
lemmas together with Conditions `(S-i)` and `(S-ii)` and Proposition 4.2
(`\label{prop:strongboundary}`) of Bode and Sánchez Quiceno (`arXiv:2306.02905v1`), proving under
standard Lean axioms that for a $u$-semiholomorphic polynomial satisfying `(S-i)` and `(S-ii)`,
having an isolated singularity at the origin is equivalent to strong partial Newton non-degeneracy
(`SPND`).

## Main declarations

- `Papers.«arxiv-2306.02905».polarFaceMap_uZero_of_restrictUZero`,
  `Papers.«arxiv-2306.02905».polarFaceMap_uZero_of_slope_gt`: polar axis transport along $u = 0$.
- `Papers.«arxiv-2306.02905».SatisfiesCondSi`,
  `Papers.«arxiv-2306.02905».SatisfiesCondSii`: Conditions `(S-i)` and `(S-ii)`.
- `Papers.«arxiv-2306.02905».puncturedIsolatedSingularity_iff_isSPND_of_condS`,
  `Papers.«arxiv-2306.02905».isolatedSingularity_iff_isSPND_of_condS`: Proposition 4.2.

## Source correspondence

Corresponds to `NecessaryCond_withoutsemi.tex`
(`arXiv:2306.02905v1`): Section 4 (`\label{section5}`), Proposition 4.2
(`\label{prop:strongboundary}`, lines 1164–1207).

## Formalization notes

None.
-/

public section

open Filter Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2306_02905

/-! ### Polar sign, axis-transport, and extreme-vertex `IND` helpers -/

private theorem m1_eq_zero_of_isUSemiholomorphic {h : MixedPolynomial} (hh : IsUSemiholomorphic h)
    {m : Fin 4 →₀ ℕ} (hm : m ∈ h.support) : m 1 = 0 := by
  by_contra h1
  let m' : Fin 4 →₀ ℕ := m - Finsupp.single 1 1
  have hadd : m' + Finsupp.single 1 1 = m := by ext i; fin_cases i <;> simp [m']; omega
  have hm'1 : (m' 1 : ℂ) + 1 = (m 1 : ℂ) := by exact_mod_cast (by simp [m']; omega : m' 1 + 1 = m 1)
  have hc : (pderivUbar h).coeff m' ≠ 0 := by
    rw [pderivUbar_def, MvPolynomial.coeff_pderiv, hadd, hm'1]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) (Nat.cast_ne_zero.mpr h1)
  rw [(isUSemiholomorphic_def h).mp hh] at hc; exact hc (by simp)

private theorem sign_or_exists_zero_on_Ioo_prod {δ a b : ℝ} (hδ : 0 < δ) (hab : a < b)
    {φ : ℝ × ℝ → ℝ} (hφ : ContinuousOn φ (Set.Ioo 0 δ ×ˢ Set.Ioo a b)) :
    (∀ p ∈ Set.Ioo 0 δ ×ˢ Set.Ioo a b, 0 < φ p) ∨
      (∀ p ∈ Set.Ioo 0 δ ×ˢ Set.Ioo a b, φ p < 0) ∨
      (∃ p ∈ Set.Ioo 0 δ ×ˢ Set.Ioo a b, φ p = 0) := by
  by_cases hz : ∃ p ∈ Set.Ioo 0 δ ×ˢ Set.Ioo a b, φ p = 0
  · exact Or.inr (Or.inr hz)
  · push Not at hz
    have hp₀ : (δ / 2, (a + b) / 2) ∈ Set.Ioo 0 δ ×ˢ Set.Ioo a b :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hprec : IsPreconnected (Set.Ioo 0 δ ×ˢ Set.Ioo a b) :=
      isPreconnected_Ioo.prod isPreconnected_Ioo
    rcases lt_or_gt_of_ne (hz _ hp₀) with hneg | hpos
    · right; left; intro p hp
      rcases lt_or_gt_of_ne (hz p hp) with h | h
      · exact h
      · obtain ⟨q, hq, hq0⟩ := hprec.intermediate_value hp₀ hp hφ ⟨hneg.le, h.le⟩
        exact absurd hq0 (hz q hq)
    · left; intro p hp
      rcases lt_or_gt_of_ne (hz p hp) with h | h
      · obtain ⟨q, hq, hq0⟩ := hprec.intermediate_value hp hp₀ hφ ⟨h.le, hpos.le⟩
        exact absurd hq0 (hz q hq)
      · exact h

private theorem isLocalExtr_of_strict_sign_on_rect {δ δ' a b a' b' τ₀ : ℝ}
    (hδ' : 0 < δ') (hδ_le : δ' ≤ δ) (ha_le : a ≤ a') (hb_le : b' ≤ b) (hτ₀ : τ₀ ∈ Set.Ioo a' b')
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContinuousOn Φ (Set.Ioo (-δ) δ ×ˢ Set.Ioo a b)) (h0 : Φ (0, τ₀) = 0)
    (hsign : (∀ p ∈ Set.Ioo 0 δ' ×ˢ Set.Ioo a' b', 0 < Φ p) ∨
      (∀ p ∈ Set.Ioo 0 δ' ×ˢ Set.Ioo a' b', Φ p < 0)) : IsLocalExtr (fun τ ↦ Φ (0, τ)) τ₀ := by
  have hδ_pos : 0 < δ := lt_of_lt_of_le hδ' hδ_le
  have hlim : ∀ τ ∈ Set.Ioo a' b',
      Tendsto (fun s : ℝ ↦ Φ (s, τ)) (𝓝[>] 0) (𝓝 (Φ (0, τ))) := fun τ hτ ↦
    ((hΦ.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by simp [hδ_pos], by simp [hδ_pos]⟩,
        ⟨by simp; linarith [hτ.1], by simp; linarith [hτ.2]⟩⟩)).comp
      (continuous_id.prodMk
        (continuous_const : Continuous fun _ : ℝ ↦ τ)).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  have hIoo : Set.Ioo a' b' ∈ 𝓝 τ₀ := isOpen_Ioo.mem_nhds hτ₀
  rcases hsign with hpos | hneg
  · exact Or.inl (IsMinOn.isLocalMin (fun τ hτ ↦ by
      change Φ (0, τ₀) ≤ Φ (0, τ); rw [h0]
      exact ge_of_tendsto (hlim τ hτ)
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ') fun s hs ↦ (hpos (s, τ) ⟨hs, hτ⟩).le)) hIoo)
  · exact Or.inr (IsMaxOn.isLocalMax (fun τ hτ ↦ by
      change Φ (0, τ) ≤ Φ (0, τ₀); rw [h0]
      exact le_of_tendsto (hlim τ hτ)
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ') fun s hs ↦ (hneg (s, τ) ⟨hs, hτ⟩).le)) hIoo)

private theorem indep_u_eval (P : WeightVec) (H : MixedPolynomial) (u₁ u₂ v : ℂ) :
    evalMixed (faceFunction P (restrictUZero H)) (mkC2 u₁ v) =
      evalMixed (faceFunction P (restrictUZero H)) (mkC2 u₂ v) := by
  rw [faceFunction_eq_homogPart, evalMixed_def, evalMixed_def, MvPolynomial.eval_eq',
    MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [mem_support_homogPart_iff, MvPolynomial.mem_support_iff, coeff_restrictUZero] at hm
  split_ifs at hm with h01
  · rw [Fin.prod_univ_four, Fin.prod_univ_four]; simp [h01.1, h01.2]
  · exact absurd rfl hm.1

/-- Polar axis vanishing on $u = 0$ transfers from `faceFunction P (restrictUZero g)` to
`polarFaceMap Q g 0 t₀`. -/
theorem polarFaceMap_uZero_of_restrictUZero {P Q : WeightVec} {g : MixedPolynomial}
    {u_z : ℂ} {t₀ : ℝ}
    (hru : evalMixed (faceFunction P (restrictUZero g))
      (mkC2 u_z (Complex.exp ((t₀ : ℂ) * Complex.I))) = 0) :
    polarFaceMap Q g 0 t₀ = 0 := by
  set e₀ := Complex.exp ((t₀ : ℂ) * Complex.I)
  have hQ : evalMixed (faceFunction Q (restrictUZero g)) (mkC2 1 e₀) = 0 := by
    rw [← faceFunction_restrictUZero_eq P Q, ← indep_u_eval P g u_z 1 e₀]; exact hru
  rw [polarFaceMap_def]
  by_cases hne : restrictUZero (faceFunction Q g) = 0
  · simpa [evalMixed_restrictUZero, e₀] using congrArg (fun p ↦ evalMixed p (mkC2 1 e₀)) hne
  · simpa [evalMixed_restrictUZero, e₀] using
      (congrArg (fun p ↦ evalMixed p (mkC2 1 e₀))
        (restrictUZero_faceFunction_eq_of_ne_zero hne)).trans hQ

/-- If $Q.\\mathrm{slope} < P.\\mathrm{slope}$ and `polarFaceMap P g u₀ t₀ = 0`, then
`polarFaceMap Q g 0 t₀ = 0`. -/
theorem polarFaceMap_uZero_of_slope_gt {P Q : WeightVec} {g : MixedPolynomial}
    {u₀ : ℂ} {t₀ : ℝ} (hgt : Q.slope < P.slope) (hroot : polarFaceMap P g u₀ t₀ = 0) :
    polarFaceMap Q g 0 t₀ = 0 := by
  set e₀ := Complex.exp ((t₀ : ℂ) * Complex.I)
  rw [polarFaceMap_def]
  by_cases hru : restrictUZero (faceFunction Q g) = 0
  · simpa [evalMixed_restrictUZero, e₀] using congrArg (fun p ↦ evalMixed p (mkC2 1 e₀)) hru
  · have htr := (faceFunction_eq_restrictUZero_faceFunction_of_slope_gt hru hgt).2
    have h0 : evalMixed (restrictUZero (faceFunction Q g)) (mkC2 u₀ e₀) = 0 := by
      rw [← htr]; simpa [polarFaceMap_def, e₀] using hroot
    simpa [evalMixed_restrictUZero, e₀] using h0

private theorem evalMixed_mkC2_zero_left_of_deg {p : MixedPolynomial}
    (hdeg : ∀ m ∈ p.support, 1 ≤ m 0 + m 1) (v : ℂ) : evalMixed p (mkC2 0 v) = 0 := by
  rw [evalMixed_def, MvPolynomial.eval_eq']
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hpos := hdeg m hm; rw [Fin.prod_univ_four]
  simp only [evalAssign_zero, evalAssign_one, evalAssign_two, evalAssign_three,
    mkC2_zero, mkC2_one, map_zero]
  rcases (by omega : 1 ≤ m 0 ∨ 1 ≤ m 1) with hm0 | hm1
  · rw [zero_pow (by omega : m 0 ≠ 0)]; ring
  · rw [zero_pow (by omega : m 1 ≠ 0)]; ring

/-- If $h$ is `IND` and its leftmost extreme vertex $w_L = (a, b)$ has $a \ge 1$, then $h_{\{w_L\}}$
has no zeros in $(\mathbb{C}^*)^2$. -/
private theorem no_torus_root_vertexPoly_extremeVertexLeft_of_isIND {h : MixedPolynomial}
    (hh : IsIND h) (ha : 1 ≤ (extremeVertexLeft h).1) {z₀ : C2} (hz₀ : z₀ ∈ torusC2) :
    evalMixed (vertexPoly (extremeVertexLeft h) h) z₀ ≠ 0 := by
  have hh_ne : h ≠ 0 := hh.ne_zero
  obtain ⟨hind1, _, _⟩ := isIND_iff_effectiveWeights.mp hh
  obtain ⟨hu₀, hv₀⟩ := mem_torusC2_iff.mp hz₀
  let P₁ := firstWeight h; set wL := extremeVertexLeft h; intro hroot
  have hfs_wL : wL ∈ faceSupport P₁ h := extremeVertexLeft_mem_faceSupport_firstWeight hh_ne
  have hall_u : ∀ m ∈ (faceFunction P₁ h).support, wL.1 ≤ m 0 + m 1 := fun m hm ↦ by
    have hw : radialExp m ∈ faceSupport P₁ h := by
      rw [← radialSupport_faceFunction]; exact mem_radialSupport_iff.mpr ⟨m, hm, rfl⟩
    have hle := extremeVertexLeft_le (mem_faceSupport_iff.mp hw).1
    rcases hle with hlt | ⟨heq, _⟩
    · exact le_of_lt (by simpa [radialExp_fst] using hlt)
    · rw [heq, radialExp_fst]
  have hz0_val : evalMixed (faceFunction P₁ h) (mkC2 0 (z₀ 1)) = 0 :=
    evalMixed_mkC2_zero_left_of_deg (fun m hm ↦ le_trans ha (hall_u m hm)) (z₀ 1)
  let R := faceFunction P₁ h - vertexPoly wL h
  have hR_deg : ∀ m ∈ R.support, wL.1 + 1 ≤ m 0 + m 1 := fun m hm ↦ by
    rw [MvPolynomial.mem_support_iff] at hm
    have hsub : R.coeff m = (faceFunction P₁ h).coeff m - (vertexPoly wL h).coeff m := by simp [R]
    rw [hsub, coeff_faceFunction, coeff_vertexPoly] at hm
    by_cases hr : radialExp m = wL
    · exfalso; apply hm
      have hdeg_eq : monomialRadialDeg P₁ m = minRadialDegNat P₁ h := by
        rw [monomialRadialDeg_def, hr, (mem_faceSupport_iff.mp hfs_wL).2]
      simp [hr, hdeg_eq]
    · simp only [hr, ↓reduceIte, sub_zero] at hm
      split_ifs at hm with hdeg
      · have hw_in : radialExp m ∈ faceSupport P₁ h :=
          mem_faceSupport_iff.mpr ⟨mem_radialSupport_iff.mpr
            ⟨m, MvPolynomial.mem_support_iff.mpr hm, rfl⟩, by rwa [← monomialRadialDeg_def]⟩
        have hle := extremeVertexLeft_le (mem_faceSupport_iff.mp hw_in).1
        rcases hle with hlt | ⟨heq1, _⟩
        · simpa [radialExp_fst] using hlt
        · have heq1' : (radialExp m).1 = wL.1 := heq1.symm
          rw [radialExp_fst] at heq1'
          exfalso; apply hr
          have heq_deg := (mem_faceSupport_iff.mp hw_in).2.trans
            (mem_faceSupport_iff.mp hfs_wL).2.symm
          simp only [radialWeight_def, radialExp_fst] at heq_deg; rw [heq1'] at heq_deg
          have hp2 := P₁.hp2
          exact Prod.ext (by rw [radialExp_fst, heq1']) (by nlinarith)
      · exact absurd rfl hm
  have hpderiv_eq : ∀ idx : Fin 4,
      evalMixed (MvPolynomial.pderiv idx (faceFunction P₁ h)) (mkC2 0 (z₀ 1)) =
        evalMixed (MvPolynomial.pderiv idx (vertexPoly wL h)) (mkC2 0 (z₀ 1)) := fun idx ↦ by
    have hpR : evalMixed (MvPolynomial.pderiv idx R) (mkC2 0 (z₀ 1)) = 0 :=
      evalMixed_mkC2_zero_left_of_deg (fun m' hm' ↦ by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm'
        have hle := hR_deg _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm'))
        fin_cases idx <;> (simp [Finsupp.add_apply] at hle; omega)) (z₀ 1)
    rw [show faceFunction P₁ h = vertexPoly wL h + R by simp [R], map_add, evalMixed_add, hpR,
      add_zero]
  have hvw_deg : ∀ m ∈ (vertexPoly wL h).support, m 0 + m 1 = wL.1 := fun m hm ↦ by
    rw [MvPolynomial.mem_support_iff, coeff_vertexPoly] at hm
    split_ifs at hm with hr
    · simpa [radialExp_fst] using congrArg Prod.fst hr
    · exact absurd rfl hm
  have hpV_zero (idx : Fin 4) (hidx : idx = 2 ∨ idx = 3) :
      evalMixed (MvPolynomial.pderiv idx (faceFunction P₁ h)) (mkC2 0 (z₀ 1)) = 0 := by
    rw [hpderiv_eq idx]
    refine evalMixed_mkC2_zero_left_of_deg (fun m' hm' ↦ ?_) (z₀ 1)
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm'
    have hle := hvw_deg _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm'))
    rcases hidx with rfl | rfl <;> (simp [Finsupp.add_apply] at hle; omega)
  have hsing_0 : mkC2 0 (z₀ 1) ∈ singularSet (faceFunction P₁ h) := by
    rw [mem_singularSet_iff, evalMixed_s1, evalMixed_s2, evalMixed_s3, pderivV_def, pderivVbar_def,
      hpV_zero 2 (Or.inl rfl), hpV_zero 3 (Or.inr rfl)]
    simp only [map_zero, mul_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Complex.ofReal_zero, true_and, and_true]
    by_cases ha1 : wL.1 = 1
    · set c₀ := evalMixed (pderivU (vertexPoly wL h)) (mkC2 0 (z₀ 1))
      set c₁ := evalMixed (pderivUbar (vertexPoly wL h)) (mkC2 0 (z₀ 1))
      let ψ : ℝ → ℂ := fun r ↦ evalMixed (vertexPoly wL h) (mkC2 ((r : ℂ) * z₀ 0) (z₀ 1))
      have hψ_zero : ψ = fun _ ↦ 0 := funext fun r ↦ by
        have hsc : ψ r = (r : ℂ) * evalMixed (vertexPoly wL h) z₀ := by
          rw [show z₀ = mkC2 (z₀ 0) (z₀ 1) from (mkC2_eta z₀).symm]
          simp only [ψ, evalMixed_def, MvPolynomial.eval_eq', Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm01 : (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by have := hvw_deg m hm; omega
          rw [Fin.prod_univ_four, Fin.prod_univ_four]
          rcases hm01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
            simp only [evalAssign_zero, evalAssign_one, evalAssign_two, evalAssign_three,
              mkC2_zero, mkC2_one, h0, h1, pow_zero, pow_one, map_mul, Complex.conj_ofReal] <;> ring
        rw [hsc, hroot, mul_zero]
      let L : ℝ →L[ℝ] C2 := (ContinuousLinearMap.id ℝ ℝ).smulRight (mkC2 (z₀ 0) 0)
      have hL_ap (r : ℝ) : L r = mkC2 ((r : ℂ) * z₀ 0) 0 := by
        simp [L, Complex.real_smul]
      have hd : HasFDerivAt ψ
          ((fderiv ℝ (evalMixed (vertexPoly wL h)) (mkC2 0 (z₀ 1))).comp L) 0 := by
        have hcomp : ψ = evalMixed (vertexPoly wL h) ∘ fun r ↦ L r + mkC2 0 (z₀ 1) := by
          funext r; simp [ψ, hL_ap]
        have h0 : L 0 + mkC2 0 (z₀ 1) = mkC2 0 (z₀ 1) := by simp [hL_ap]
        rw [hcomp]
        simpa [h0] using (differentiable_evalMixed (vertexPoly wL h)
          (L 0 + mkC2 0 (z₀ 1))).hasFDerivAt.comp 0 (L.hasFDerivAt.add_const _)
      have hval := ContinuousLinearMap.ext_iff.mp
        (hd.unique (hψ_zero ▸ hasFDerivAt_const (0 : ℂ) (0 : ℝ))) 1
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, hL_ap, Complex.ofReal_one,
        one_mul, fderiv_evalMixed_apply, mkC2_zero, mkC2_one, mul_zero, map_zero, add_zero,
        zero_apply] at hval
      have hn := congrArg norm (eq_neg_of_add_eq_zero_left hval)
      simp only [norm_mul, norm_neg, RCLike.norm_conj] at hn
      have hc_norm : ‖c₀‖ = ‖c₁‖ := mul_right_cancel₀ (norm_ne_zero_iff.mpr hu₀) hn
      rw [pderivU_def, pderivUbar_def, hpderiv_eq 0, hpderiv_eq 1, ← pderivU_def, ← pderivUbar_def]
      change (((‖c₀‖ ^ 2 - ‖c₁‖ ^ 2 : ℝ) : ℂ)) = 0; rw [hc_norm, sub_self, Complex.ofReal_zero]
    · have hpU_zero (idx : Fin 4) (hidx : idx = 0 ∨ idx = 1) :
          evalMixed (MvPolynomial.pderiv idx (faceFunction P₁ h)) (mkC2 0 (z₀ 1)) = 0 := by
        rw [hpderiv_eq idx]
        refine evalMixed_mkC2_zero_left_of_deg (fun m' hm' ↦ ?_) (z₀ 1)
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm'
        have hle := hvw_deg _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm'))
        rcases hidx with rfl | rfl <;> (simp [Finsupp.add_apply] at hle; omega)
      rw [pderivU_def, pderivUbar_def, hpU_zero 0 (Or.inl rfl), hpU_zero 1 (Or.inr rfl)]; simp
  exact Set.eq_empty_iff_forall_notMem.mp hind1 (mkC2 0 (z₀ 1))
    ⟨⟨mem_zeroSet_iff.mpr hz0_val, hsing_0⟩, by simpa using hv₀⟩

private theorem no_torus_root_vertexPoly_extremeVertexRight_of_isIND {h : MixedPolynomial}
    (hh : IsIND h) (hb : 1 ≤ (extremeVertexRight h).2) {z₀ : C2} (hz₀ : z₀ ∈ torusC2) :
    evalMixed (vertexPoly (extremeVertexRight h) h) z₀ ≠ 0 := by
  obtain ⟨hu₀, hv₀⟩ := mem_torusC2_iff.mp hz₀
  have h1 := no_torus_root_vertexPoly_extremeVertexLeft_of_isIND (isIND_swapPoly_iff.mpr hh)
    (by simpa [extremeVertexLeft_swapPoly] using hb) (mkC2_mem_torusC2_iff.mpr ⟨hv₀, hu₀⟩)
  rw [extremeVertexLeft_swapPoly, vertexPoly_swapPoly, evalMixed_swapPoly] at h1
  simpa using h1

/-! ### Conditions `(S-i)`, `(S-ii)` and Proposition 4.2 (`\label{prop:strongboundary}`) -/

/-- Condition `(S-i)` for a $u$-semiholomorphic polynomial $f$: $f_u$ is `IND`. -/
def SatisfiesCondSi (f : MixedPolynomial) : Prop := IsIND (pderivU f)

theorem satisfiesCondSi_def (f : MixedPolynomial) :
    SatisfiesCondSi f ↔ IsIND (pderivU f) := by rfl

/-- Condition `(S-ii)` for a $u$-semiholomorphic polynomial $f$: along every continuous local root
parametrization $t \mapsto u(t)$ of $(f_u)_P(u, e^{it}) = 0$ for an effective $1$-face weight $P$ of
$f_u$, any local extremum of $t \mapsto \mathrm{Re}((s_{3,f})_P(u(t), e^{it}))$ has non-zero
value. -/
def SatisfiesCondSii (f : MixedPolynomial) : Prop :=
  ∀ P ∈ effectiveOneFaceWeights (pderivU f), ∀ (t₀ ε : ℝ) (u : ℝ → ℂ),
    0 < ε → ContinuousOn u (Set.Ioo (t₀ - ε) (t₀ + ε)) →
    (∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε), polarFaceMap P (pderivU f) (u t) t = 0) →
    IsLocalExtr (fun t ↦ (polarFaceMap P (s3 f) (u t) t).re) t₀ →
    polarFaceMap P (s3 f) (u t₀) t₀ ≠ 0

theorem satisfiesCondSii_def (f : MixedPolynomial) :
    SatisfiesCondSii f ↔
      ∀ P ∈ effectiveOneFaceWeights (pderivU f), ∀ (t₀ ε : ℝ) (u : ℝ → ℂ),
        0 < ε → ContinuousOn u (Set.Ioo (t₀ - ε) (t₀ + ε)) →
        (∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε), polarFaceMap P (pderivU f) (u t) t = 0) →
        IsLocalExtr (fun t ↦ (polarFaceMap P (s3 f) (u t) t).re) t₀ →
        polarFaceMap P (s3 f) (u t₀) t₀ ≠ 0 := by rfl

private theorem isUSemiholomorphic_pderiv (idx : Fin 4) {f : MixedPolynomial}
    (hf : IsUSemiholomorphic f) : IsUSemiholomorphic (MvPolynomial.pderiv idx f) := by
  rw [isUSemiholomorphic_def, pderivUbar_def, MvPolynomial.pderiv_comm]
  rw [isUSemiholomorphic_def, pderivUbar_def] at hf; simp [hf]

private theorem isUSemiholomorphic_pderivU {f : MixedPolynomial} (hf : IsUSemiholomorphic f) :
    IsUSemiholomorphic (pderivU f) := by
  rw [pderivU_def]; exact isUSemiholomorphic_pderiv 0 hf

private theorem isUSemiholomorphic_pderivV {f : MixedPolynomial} (hf : IsUSemiholomorphic f) :
    IsUSemiholomorphic (pderivV f) := by
  rw [pderivV_def]; exact isUSemiholomorphic_pderiv 2 hf

private theorem isUSemiholomorphic_pderivVbar {f : MixedPolynomial} (hf : IsUSemiholomorphic f) :
    IsUSemiholomorphic (pderivVbar f) := by
  rw [pderivVbar_def]; exact isUSemiholomorphic_pderiv 3 hf

private theorem support_restrictVZero_of_isUSemiholomorphic {h : MixedPolynomial}
    (hh : IsUSemiholomorphic h) {m : Fin 4 →₀ ℕ} (hm : m ∈ (restrictVZero h).support) :
    m = Finsupp.single 0 (m 0) := by
  rw [MvPolynomial.mem_support_iff, coeff_restrictVZero] at hm
  split_ifs at hm with h23
  · have hm1 := m1_eq_zero_of_isUSemiholomorphic hh (MvPolynomial.mem_support_iff.mpr hm)
    ext i; fin_cases i <;> simp [hm1, h23.1, h23.2]
  · exact absurd rfl hm

private theorem lead_of_support_varU {H : MixedPolynomial}
    (hsupp : ∀ m ∈ H.support, m = Finsupp.single 0 (m 0)) (hne : H ≠ 0) :
    let P₀ := mkWeightVec 1 1; let k := minRadialDegNat P₀ H
    let a := H.coeff (Finsupp.single 0 k)
    a ≠ 0 ∧ faceFunction P₀ H = MvPolynomial.C a * varU ^ k ∧
      minRadialDeg P₀ H = (k : WithTop ℕ) := by
  intro P₀ k a
  have ha : a ≠ 0 := by
    obtain ⟨w, hw, hweq⟩ := exists_mem_radialSupport_eq_minRadialDegNat hne (P := P₀)
    obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw
    have hms := hsupp m hm
    have hk : m 0 = k := by
      have : radialWeight P₀ (radialExp m) = k := hweq
      conv_lhs at this => rw [hms]
      simpa [radialWeight_def, P₀] using this
    change H.coeff (Finsupp.single 0 k) ≠ 0
    rw [← hk, ← hms]; exact MvPolynomial.mem_support_iff.mp hm
  have hff : faceFunction P₀ H = MvPolynomial.C a * varU ^ k := by
    ext m
    rw [coeff_faceFunction, MvPolynomial.coeff_C_mul, varU_def, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ H.support
    · have hms := hsupp m hm
      have hdeg : monomialRadialDeg P₀ m = m 0 := by
        conv_lhs => rw [hms]; simp [monomialRadialDeg_single, P₀]
      rw [hdeg]
      by_cases hmk : m 0 = k
      · have hms_k : m = Finsupp.single 0 k := hms.trans (by rw [hmk]); simp [k, hmk, hms_k.symm, a]
      · have hne_m : Finsupp.single (0 : Fin 4) k ≠ m := fun he ↦ hmk <| by
          simpa using (congrArg (fun x : Fin 4 →₀ ℕ ↦ x 0) he).symm
        simp [k, hmk, hne_m]
    · have hc0 : H.coeff m = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hm
      by_cases heq : Finsupp.single (0 : Fin 4) k = m
      · subst heq; simp [a, hc0]
      · simp [heq, hc0]
  exact ⟨ha, hff, minRadialDeg_of_ne_zero hne P₀⟩

private theorem spnd_restrictVZero_of_isUSemiholomorphic {f : MixedPolynomial}
    (hf : IsUSemiholomorphic f) (hiso : IsPuncturedIsolatedSingularity f) (P : WeightVec) :
    {z ∈ torusC2 | evalMixed (faceFunction P (restrictVZero (s1 f))) z = 0 ∧
      evalMixed (faceFunction P (restrictVZero (s2 f))) z = 0 ∧
      evalMixed (faceFunction P (restrictVZero (s3 f))) z = 0} = ∅ := by
  have hubar : pderivUbar f = 0 := (isUSemiholomorphic_def f).mp hf
  have hs2_eq : restrictVZero (s2 f) =
      restrictVZero (pderivU f) * conjMixed (restrictVZero (pderivU f)) := by
    apply evalMixed_injective; funext z; simp [s2_def, hubar, evalMixed_restrictVZero]
  let P₀ := mkWeightVec 1 1
  by_cases hpu : restrictVZero (pderivU f) = 0
  · rw [Set.eq_empty_iff_forall_notMem]; rintro z₀ ⟨hz₀T, _, _, hs3_z₀⟩
    rw [faceFunction_restrictVZero_eq P P₀] at hs3_z₀
    set A := restrictVZero (pderivV f); set B := restrictVZero (pderivVbar f)
    have hA_u : ∀ m ∈ A.support, m = Finsupp.single 0 (m 0) := fun _ hm ↦
      support_restrictVZero_of_isUSemiholomorphic (isUSemiholomorphic_pderivV hf) hm
    have hB_u : ∀ m ∈ B.support, m = Finsupp.single 0 (m 0) := fun _ hm ↦
      support_restrictVZero_of_isUSemiholomorphic (isUSemiholomorphic_pderivVbar hf) hm
    have hs3_AB : restrictVZero (s3 f) = A * conjMixed A - B * conjMixed B := by
      apply evalMixed_injective; funext z; simp [A, B, s3_def, evalMixed_restrictVZero]
    obtain ⟨U₀, hU₀, hU₀_sub⟩ := (isPuncturedIsolatedSingularity_def f).mp hiso
    obtain ⟨r₀, hr₀_pos, hball⟩ := Metric.mem_nhds_iff.mp hU₀
    have hsing_axis : ∀ u : ℂ, u ≠ 0 → ‖u‖ < r₀ →
        evalMixed (restrictVZero (s3 f)) (mkC2 u 1) ≠ 0 := fun u hu_ne hu_lt h0 ↦ by
      have hz_sing : mkC2 u 0 ∈ singularSet f := by
        rw [mem_singularSet_of_isUSemiholomorphic hf]
        exact ⟨by simpa [evalMixed_restrictVZero] using
            congrArg (fun g ↦ evalMixed g (mkC2 u 1)) hpu,
          by simpa [evalMixed_restrictVZero] using h0⟩
      have hz_ball : mkC2 u 0 ∈ U₀ := hball <| by
        rw [Metric.mem_ball, dist_zero_right]
        have hnsq : ‖mkC2 u 0‖ ^ 2 = ‖u‖ ^ 2 := by simp [norm_mkC2_sq]
        rwa [show ‖mkC2 u 0‖ = ‖u‖ by nlinarith [norm_nonneg (mkC2 u 0), norm_nonneg u]]
      exact hu_ne (by simpa using congrArg (fun w : C2 ↦ w 0) (hU₀_sub ⟨hz_ball, hz_sing⟩))
    have hs3_ne : restrictVZero (s3 f) ≠ 0 := fun h0 ↦
      hsing_axis ((r₀ / 2 : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (by positivity))
        (by simp [abs_of_pos hr₀_pos]; linarith) (by simp [h0])
    have hz₀_ne : z₀ 0 ≠ 0 := (mem_torusC2_iff.mp hz₀T).1
    by_cases hB0 : B = 0
    · obtain ⟨ha, hffA, _⟩ :=
        lead_of_support_varU hA_u (fun hA0 ↦ hs3_ne (by simp [hs3_AB, hA0, hB0]))
      rw [hs3_AB, hB0, zero_mul, sub_zero, faceFunction_mul, faceFunction_conjMixed, hffA] at hs3_z₀
      simp [ha, hz₀_ne] at hs3_z₀
    · by_cases hA0 : A = 0
      · obtain ⟨hb, hffB, _⟩ := lead_of_support_varU hB_u hB0
        rw [hs3_AB, hA0, zero_mul, zero_sub, faceFunction_neg, faceFunction_mul,
          faceFunction_conjMixed, hffB] at hs3_z₀
        simp [hb, hz₀_ne] at hs3_z₀
      · obtain ⟨ha, hffA, hdA⟩ := lead_of_support_varU hA_u hA0
        obtain ⟨hb, hffB, hdB⟩ := lead_of_support_varU hB_u hB0
        set kA := minRadialDegNat P₀ A; set kB := minRadialDegNat P₀ B
        set a := A.coeff (Finsupp.single 0 kA); set b := B.coeff (Finsupp.single 0 kB)
        rcases lt_trichotomy kA kB with hlt | heq | hgt
        · have hd_lt : minRadialDeg P₀ (A * conjMixed A) < minRadialDeg P₀ (B * conjMixed B) := by
            rw [minRadialDeg_mul, minRadialDeg_conjMixed, minRadialDeg_mul, minRadialDeg_conjMixed,
              hdA, hdB]; exact_mod_cast (by omega : kA + kA < kB + kB)
          rw [hs3_AB, faceFunction_sub_of_lt hd_lt, faceFunction_mul, faceFunction_conjMixed,
            hffA] at hs3_z₀
          simp [ha, hz₀_ne] at hs3_z₀
        · have hB_coeff : B.coeff (Finsupp.single 0 kA) = b := by rw [heq]
          by_cases hnorm : ‖a‖ = ‖b‖
          · set lam : ℂ := a * b⁻¹
            have hlam_norm : ‖lam‖ = 1 := by
              rw [norm_mul, norm_inv, hnorm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb)]
            have hlam_conj : lam * conj lam = 1 := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam_norm, one_pow,
                Complex.ofReal_one]
            set C := A - MvPolynomial.C lam * B
            have hC_ne : C ≠ 0 := fun hC0 ↦ hs3_ne <| by
              rw [hs3_AB, sub_eq_zero.mp hC0]; apply evalMixed_injective; funext w
              simp only [evalMixed_sub, evalMixed_mul, evalMixed_conjMixed, evalMixed_C,
                evalMixed_zero, map_mul]
              linear_combination (evalMixed B w * conj (evalMixed B w)) * hlam_conj
            have hC_u : ∀ m ∈ C.support, m = Finsupp.single 0 (m 0) := fun m hm ↦ by
              rw [MvPolynomial.mem_support_iff] at hm
              have hsub_m : C.coeff m = A.coeff m - lam * B.coeff m := by simp [C]
              by_cases hAm : A.coeff m = 0
              · exact hB_u m
                  (MvPolynomial.mem_support_iff.mpr fun h0 ↦ hm (by simp [hsub_m, hAm, h0]))
              · exact hA_u m (MvPolynomial.mem_support_iff.mpr hAm)
            obtain ⟨hc, hffC, _⟩ := lead_of_support_varU hC_u hC_ne
            set mC := minRadialDegNat P₀ C; set c := C.coeff (Finsupp.single 0 mC)
            have hk_lt_m : kA < mC := by
              have hle_C : kA ≤ mC := by
                have hsub_m : C.coeff (Finsupp.single 0 mC) =
                    A.coeff (Finsupp.single 0 mC) - lam * B.coeff (Finsupp.single 0 mC) := by
                  simp [C]
                by_cases hAm : A.coeff (Finsupp.single 0 mC) = 0
                · have hBm : B.coeff (Finsupp.single 0 mC) ≠ 0 := fun h0 ↦
                    hc (by change C.coeff (Finsupp.single 0 mC) = 0; rw [hsub_m, hAm, h0]; simp)
                  simpa [← heq, kB, radialWeight_def, P₀] using
                    minRadialDegNat_le_of_mem_radialSupport (P := P₀)
                      (mem_radialSupport_iff.mpr ⟨_, MvPolynomial.mem_support_iff.mpr hBm, rfl⟩)
                · simpa [kA, radialWeight_def, P₀] using
                    minRadialDegNat_le_of_mem_radialSupport (P := P₀)
                      (mem_radialSupport_iff.mpr ⟨_, MvPolynomial.mem_support_iff.mpr hAm, rfl⟩)
              refine lt_of_le_of_ne hle_C fun heq_km ↦ hc ?_
              have hsub_c : C.coeff (Finsupp.single 0 mC) =
                  A.coeff (Finsupp.single 0 mC) - lam * B.coeff (Finsupp.single 0 mC) := by simp [C]
              change C.coeff (Finsupp.single 0 mC) = 0
              rw [hsub_c, ← heq_km, hB_coeff]; simp [a, lam, mul_assoc, inv_mul_cancel₀ hb]
            set γ : ℂ := conj lam * conj b * c
            have hconj_ne : ∀ z : ℂ, z ≠ 0 → conj z ≠ 0 := fun z hz h0 ↦
              hz (by simpa using congrArg conj h0)
            have hγ_ne : γ ≠ 0 := mul_ne_zero
              (mul_ne_zero (hconj_ne lam (by intro hl; simp [hl] at hlam_norm)) (hconj_ne b hb)) hc
            let Ψ : ℝ × ℝ → ℝ := fun p ↦
              2 * (conj lam * conj (polarPolyLiftU P₀ B p.2 p.1 1) *
                polarPolyLiftU P₀ C p.2 p.1 1).re +
                p.1 ^ (mC - kA) * ‖polarPolyLiftU P₀ C p.2 p.1 1‖ ^ 2
            have hΨ_cont : Continuous Ψ := by
              have hB_c : Continuous fun p : ℝ × ℝ ↦ polarPolyLiftU P₀ B p.2 p.1 1 :=
                (contDiff_polarPolyLiftU (n := 0) P₀ B).continuous.comp
                  (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))
              have hC_c : Continuous fun p : ℝ × ℝ ↦ polarPolyLiftU P₀ C p.2 p.1 1 :=
                (contDiff_polarPolyLiftU (n := 0) P₀ C).continuous.comp
                  (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))
              exact (continuous_const.mul (Complex.continuous_re.comp
                ((continuous_const.mul (Complex.continuous_conj.comp hB_c)).mul hC_c))).add
                ((continuous_fst.pow (mC - kA)).mul ((continuous_norm.comp hC_c).pow 2))
            have hΨ_zero : ∀ θ : ℝ, Ψ (0, θ) =
                2 * (γ * Complex.exp ((((mC - kA : ℕ) : ℝ) * θ : ℂ) * Complex.I)).re := fun θ ↦ by
              simp only [Ψ, zero_pow (Nat.sub_pos_of_lt hk_lt_m).ne', zero_mul, add_zero,
                polarPolyLiftU_zero, polarFaceMapU_def]
              dsimp only [P₀]; rw [hffB, hffC, ← heq]
              simp only [evalMixed_mul, evalMixed_C, evalMixed_pow, evalMixed_varU, mkC2_zero]
              set e := Complex.exp ((θ : ℂ) * Complex.I)
              have he_norm : conj e * e = 1 := by
                rw [← Complex.exp_conj, show conj ((θ : ℂ) * Complex.I) = -((θ : ℂ) * Complex.I)
                  by simp, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
              have hk_pow : e ^ mC = e ^ kA * e ^ (mC - kA) := by
                rw [← pow_add, Nat.add_sub_of_le hk_lt_m.le]
              have hexp_pow : e ^ (mC - kA) =
                  Complex.exp ((((mC - kA : ℕ) : ℝ) * θ : ℂ) * Complex.I) := by
                rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
              simp only [hk_pow, map_mul, map_pow]
              have hprod : conj a * (conj b)⁻¹ * (conj b * (conj e) ^ kA) *
                  (c * (e ^ kA * e ^ (mC - kA))) = (conj e * e) ^ kA * (γ * e ^ (mC - kA)) := by
                dsimp only [γ, lam]; rw [mul_pow, map_mul, map_inv₀]; ring
              rw [show conj lam * (conj b * (conj e) ^ kA) * (c * (e ^ kA * e ^ (mC - kA))) =
                conj a * (conj b)⁻¹ * (conj b * (conj e) ^ kA) * (c * (e ^ kA * e ^ (mC - kA)))
                by simp [lam], hprod, he_norm, one_pow, one_mul, hexp_pow]
            obtain ⟨θγ, hθγ⟩ := exists_unit_exp γ
            have hmk_neC : ((mC - kA : ℕ) : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hk_lt_m).ne'
            set θ₁ : ℝ := -θγ / (mC - kA : ℕ); set θ₂ : ℝ := (-θγ + Real.pi) / (mC - kA : ℕ)
            have hΨ_pos : 0 < Ψ (0, θ₁) := by
              rw [hΨ_zero θ₁, hθγ, show (((mC - kA : ℕ) : ℝ) * θ₁ : ℂ) * Complex.I =
                (-θγ : ℂ) * Complex.I by push_cast [θ₁]; field_simp [hmk_neC], mul_assoc,
                ← Complex.exp_add, show (θγ : ℂ) * Complex.I + (-θγ : ℂ) * Complex.I = 0 by ring,
                Complex.exp_zero, mul_one, Complex.ofReal_re]
              exact mul_pos two_pos (norm_pos_iff.mpr hγ_ne)
            have hΨ_neg : Ψ (0, θ₂) < 0 := by
              rw [hΨ_zero θ₂, hθγ, show (((mC - kA : ℕ) : ℝ) * θ₂ : ℂ) * Complex.I =
                (-θγ : ℂ) * Complex.I + Real.pi * Complex.I by
                  push_cast [θ₂]; field_simp [hmk_neC],
                Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, mul_neg, mul_assoc,
                ← Complex.exp_add, show (θγ : ℂ) * Complex.I + (-θγ : ℂ) * Complex.I = 0 by ring,
                Complex.exp_zero, mul_one, Complex.neg_re, Complex.ofReal_re]
              linarith [norm_pos_iff.mpr hγ_ne]
            have hnhds : {s : ℝ | 0 < Ψ (s, θ₁) ∧ Ψ (s, θ₂) < 0} ∈ 𝓝 (0 : ℝ) :=
              Filter.inter_mem
                ((hΨ_cont.comp
                  (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds
                  (Ioi_mem_nhds hΨ_pos))
                ((hΨ_cont.comp
                  (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds
                  (Iio_mem_nhds hΨ_neg))
            obtain ⟨δ₁, hδ₁_pos, hb1⟩ := Metric.mem_nhds_iff.mp hnhds
            set sStar : ℝ := min (r₀ / 2) (δ₁ / 2)
            have hs_pos : 0 < sStar := lt_min (by positivity) (by positivity)
            obtain ⟨hs1, hs2⟩ := hb1 (by
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
              exact lt_of_le_of_lt (min_le_right _ _) (by linarith))
            obtain ⟨θStar, _, hθStar⟩ := intermediate_value_uIcc
              (hΨ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
              (Set.mem_uIcc.mpr (Or.inr ⟨hs2.le, hs1.le⟩))
            change Ψ (sStar, θStar) = 0 at hθStar
            set uStar : ℂ := (sStar : ℂ) * Complex.exp ((θStar : ℂ) * Complex.I)
            have hval_zero : evalMixed (restrictVZero (s3 f)) (mkC2 uStar 1) = 0 := by
              have hA_eq : evalMixed A (mkC2 uStar 1) =
                  lam * evalMixed B (mkC2 uStar 1) + evalMixed C (mkC2 uStar 1) := by
                conv_lhs => rw [show A = MvPolynomial.C lam * B + C by simp [C]]; simp
              have hB_sc : evalMixed B (mkC2 uStar 1) =
                  (sStar : ℂ) ^ kA * polarPolyLiftU P₀ B θStar sStar 1 := by
                rw [show evalMixed B (mkC2 uStar 1) = evalMixed B (mkC2 uStar sStar) by
                  simp [B, evalMixed_restrictVZero]]
                simpa [P₀, uStar, ← heq, kB] using
                  evalMixed_scale_eq_polarPolyLiftU P₀ B θStar sStar 1
              have hC_sc : evalMixed C (mkC2 uStar 1) =
                  (sStar : ℂ) ^ mC * polarPolyLiftU P₀ C θStar sStar 1 := by
                rw [show evalMixed C (mkC2 uStar 1) = evalMixed C (mkC2 uStar sStar) by
                  simp [C, A, B, evalMixed_restrictVZero]]
                simpa [P₀, uStar, mC] using evalMixed_scale_eq_polarPolyLiftU P₀ C θStar sStar 1
              refine Complex.ext ?_
                (by rw [evalMixed_restrictVZero, evalMixed_s3, Complex.ofReal_im, Complex.zero_im])
              rw [hs3_AB, evalMixed_sub, evalMixed_mul, evalMixed_conjMixed, evalMixed_mul,
                evalMixed_conjMixed, hA_eq, hB_sc, hC_sc]
              set β := polarPolyLiftU P₀ B θStar sStar 1
              set γc := polarPolyLiftU P₀ C θStar sStar 1
              have hγ_norm : γc * conj γc = ((‖γc‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
              have hexp_sum : (sStar : ℂ) ^ kA * (sStar : ℂ) ^ mC =
                  ((sStar ^ (kA + mC) : ℝ) : ℂ) := by rw [← pow_add, Complex.ofReal_pow]
              have hexp_2m : (sStar : ℂ) ^ mC * (sStar : ℂ) ^ mC =
                  ((sStar ^ (kA + mC) : ℝ) : ℂ) * ((sStar ^ (mC - kA) : ℝ) : ℂ) := by
                rw [← Complex.ofReal_mul, ← pow_add, ← pow_add,
                  show kA + mC + (mC - kA) = mC + mC by omega, Complex.ofReal_pow]
              have halg : (lam * ((sStar : ℂ) ^ kA * β) + (sStar : ℂ) ^ mC * γc) *
                  conj (lam * ((sStar : ℂ) ^ kA * β) + (sStar : ℂ) ^ mC * γc) -
                  (sStar : ℂ) ^ kA * β * conj ((sStar : ℂ) ^ kA * β) =
                  ((sStar ^ (kA + mC) : ℝ) : ℂ) *
                    (conj (conj lam * conj β * γc) + conj lam * conj β * γc +
                      ((sStar ^ (mC - kA) * ‖γc‖ ^ 2 : ℝ) : ℂ)) := by
                simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, Complex.ofReal_mul,
                  RingHomCompTriple.comp_apply, RingHom.id_apply]
                linear_combination
                  ((sStar : ℂ) ^ kA * (sStar : ℂ) ^ kA * β * conj β) * hlam_conj +
                  (lam * β * conj γc + conj lam * conj β * γc) * hexp_sum +
                  (γc * conj γc) * hexp_2m +
                  ((sStar ^ (kA + mC) : ℝ) : ℂ) * ((sStar ^ (mC - kA) : ℝ) : ℂ) * hγ_norm
              rw [halg, Complex.re_ofReal_mul,
                show (conj (conj lam * conj β * γc) + conj lam * conj β * γc +
                  ((sStar ^ (mC - kA) * ‖γc‖ ^ 2 : ℝ) : ℂ)).re = Ψ (sStar, θStar) by
                    simp only [Ψ, β, γc, Complex.add_re, Complex.conj_re, Complex.ofReal_re]; ring,
                hθStar, mul_zero, Complex.zero_re]
            exact hsing_axis uStar
              (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs_pos.ne') (Complex.exp_ne_zero _))
              (by rw [norm_mul, Complex.norm_of_nonneg hs_pos.le,
                    Complex.norm_exp_ofReal_mul_I, mul_one]
                  exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
              hval_zero
          · have hd_eq :
                minRadialDeg P₀ (A * conjMixed A) = minRadialDeg P₀ (B * conjMixed B) := by
              rw [minRadialDeg_mul, minRadialDeg_conjMixed, minRadialDeg_mul,
                minRadialDeg_conjMixed, hdA, hdB, heq]
            have hsub_ff :
                faceFunction P₀ (A * conjMixed A) - faceFunction P₀ (B * conjMixed B) =
                MvPolynomial.C ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) * varU ^ kA * varUbar ^ kA := by
              rw [faceFunction_mul, faceFunction_conjMixed, faceFunction_mul,
                faceFunction_conjMixed, hffA, hffB, ← heq]
              apply evalMixed_injective; funext w
              simp only [evalMixed_sub, evalMixed_mul, evalMixed_conjMixed, evalMixed_C,
                evalMixed_pow, evalMixed_varU, evalMixed_varUbar, map_mul, map_pow,
                Complex.ofReal_sub]
              have ha2 : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
              have hb2 : b * conj b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
              linear_combination (w 0 ^ kA * conj (w 0) ^ kA) * (ha2 - hb2)
            have hnorm_sq_ne : (‖a‖ ^ 2 : ℝ) - ‖b‖ ^ 2 ≠ 0 := fun h0 ↦ hnorm <| by
              nlinarith [norm_nonneg a, norm_nonneg b]
            have hsub_ne : faceFunction P₀ (A * conjMixed A) -
                faceFunction P₀ (B * conjMixed B) ≠ 0 := fun h0 ↦ hnorm_sq_ne <|
              Complex.ofReal_eq_zero.mp (by
                have hev := congrArg (fun p ↦ evalMixed p (mkC2 1 0)) h0
                rw [hsub_ff] at hev; simpa using hev)
            rw [hs3_AB, faceFunction_sub_of_eq hd_eq hsub_ne, hsub_ff] at hs3_z₀
            simp [hz₀_ne] at hs3_z₀; norm_cast at hs3_z₀
        · have hd_gt : minRadialDeg P₀ (B * conjMixed B) < minRadialDeg P₀ (A * conjMixed A) := by
            rw [minRadialDeg_mul, minRadialDeg_conjMixed, minRadialDeg_mul, minRadialDeg_conjMixed,
              hdA, hdB]; exact_mod_cast (by omega : kB + kB < kA + kA)
          rw [hs3_AB, faceFunction_sub_of_gt hd_gt, faceFunction_mul, faceFunction_conjMixed,
            hffB] at hs3_z₀
          simp [hb, hz₀_ne] at hs3_z₀
  · obtain ⟨hc, hff, _⟩ := lead_of_support_varU
      (fun _ hm ↦
        support_restrictVZero_of_isUSemiholomorphic (isUSemiholomorphic_pderivU hf) hm) hpu
    rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨hzT, _, hs2_z, _⟩
    rw [faceFunction_restrictVZero_eq P P₀, hs2_eq, faceFunction_mul, faceFunction_conjMixed, hff,
      evalMixed_mul, evalMixed_conjMixed, mul_eq_zero, map_eq_zero, or_self, evalMixed_mul,
      evalMixed_C, evalMixed_pow, evalMixed_varU] at hs2_z
    exact mul_ne_zero hc (pow_ne_zero _ (mem_torusC2_iff.mp hzT).1) hs2_z

private theorem no_s3_zero_along_polar_surface {f : MixedPolynomial}
    (hf : IsUSemiholomorphic f) (hiso : IsPuncturedIsolatedSingularity f)
    (hSii : SatisfiesCondSii f) {P : WeightVec} (hP : P ∈ effectiveOneFaceWeights (pderivU f))
    {t₀ δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {U : ℝ → ℝ → ℂ}
    (hU_cont : ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2)
      (Set.Ioo (-δ) δ ×ˢ Set.Ioo (t₀ - ε) (t₀ + ε)))
    (hpu_sol : ∀ s ∈ Set.Ioo 0 δ, ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε),
      evalMixed (pderivU f)
        (mkC2 ((s : ℂ) ^ P.p1 * U s t) ((s : ℂ) ^ P.p2 * Complex.exp ((t : ℂ) * Complex.I))) = 0)
    (hU0_root : ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε), polarFaceMap P (pderivU f) (U 0 t) t = 0) :
    polarFaceMap P (s3 f) (U 0 t₀) t₀ ≠ 0 := by
  intro hs3_0
  obtain ⟨W₀, hW₀, hW₀_sub⟩ := (isPuncturedIsolatedSingularity_def f).mp hiso
  let dom := Set.Ioo (-δ) δ ×ˢ Set.Ioo (t₀ - ε) (t₀ + ε)
  let γ : ℝ × ℝ → C2 := fun p ↦
    mkC2 ((p.1 : ℂ) ^ P.p1 * U p.1 p.2) ((p.1 : ℂ) ^ P.p2 * Complex.exp ((p.2 : ℂ) * Complex.I))
  have hγ_cont : ContinuousOn γ dom :=
    (mkC2CLM.continuous.comp_continuousOn
      ((((Complex.continuous_ofReal.comp continuous_fst).pow P.p1).continuousOn.mul hU_cont).prodMk
        (((Complex.continuous_ofReal.comp continuous_fst).pow P.p2).continuousOn.mul
          ((Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp continuous_snd).mul
              (continuous_const : Continuous fun _ : ℝ × ℝ ↦ Complex.I))).continuousOn)))).congr
      fun p _ ↦ by simp [γ]
  have hγ_base : γ (0, t₀) = 0 := by
    apply ext_C2 <;> simp [γ, zero_pow P.p1_ne_zero, zero_pow P.p2_ne_zero]
  obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.mp
    ((hγ_cont.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)).preimage_mem_nhds (hγ_base ▸ hW₀))
  set δ' : ℝ := min δ (r₁ / 2); set ε' : ℝ := min ε (r₁ / 2)
  have hδ' : 0 < δ' := lt_min hδ (by positivity); have hε' : 0 < ε' := lt_min hε (by positivity)
  let Φ : ℝ × ℝ → ℝ := fun p ↦ (polarPolyLift P (s3 f) (U p.1 p.2) p.1 p.2).re
  have hΦ_cont : ContinuousOn Φ dom := Complex.continuous_re.comp_continuousOn <|
    (contDiff_polarPolyLift (n := 0) P (s3 f)).continuous.comp_continuousOn
      (hU_cont.prodMk (continuousOn_fst.prodMk continuousOn_snd))
  have hΦ_ne_zero : ∀ p ∈ Set.Ioo 0 δ' ×ˢ Set.Ioo (t₀ - ε') (t₀ + ε'), Φ p ≠ 0 := by
    rintro ⟨s, t⟩ ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩ hΦ0; dsimp only at hs0 hs1 ht0 ht1
    have hp_ball : (s, t) ∈ Metric.ball (0, t₀) r₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt (abs_lt.mpr ⟨by linarith, by linarith [min_le_right δ (r₁ / 2)]⟩)
        (abs_lt.mpr ⟨by linarith [min_le_right ε (r₁ / 2)], by linarith [min_le_right ε (r₁ / 2)]⟩)
    have hs3_zero : evalMixed (s3 f) (γ (s, t)) = 0 := by
      refine Complex.ext ?_ (by rw [evalMixed_s3, Complex.ofReal_im, Complex.zero_im])
      rw [evalMixed_scale_eq_polarPolyLift, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      change s ^ minRadialDegNat P (s3 f) * Φ (s, t) = 0; rw [hΦ0, mul_zero]
    have hγ_eq0 : γ (s, t) = 0 := hW₀_sub ⟨hball hp_ball,
      (mem_singularSet_of_isUSemiholomorphic hf (γ (s, t))).mpr
        ⟨hpu_sol s ⟨hs0, lt_of_lt_of_le hs1 (min_le_left _ _)⟩ t
          ⟨by linarith [min_le_left ε (r₁ / 2)], by linarith [min_le_left ε (r₁ / 2)]⟩, hs3_zero⟩⟩
    have hv0 : (s : ℂ) ^ P.p2 * Complex.exp ((t : ℂ) * Complex.I) = 0 := by
      simpa [γ] using congrArg (fun w : C2 ↦ w 1) hγ_eq0
    exact mul_ne_zero (pow_ne_zero P.p2 (Complex.ofReal_ne_zero.mpr hs0.ne'))
      (Complex.exp_ne_zero _) hv0
  have hrect_sub : Set.Ioo 0 δ' ×ˢ Set.Ioo (t₀ - ε') (t₀ + ε') ⊆ dom :=
    fun p ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩ ↦ ⟨⟨by linarith [min_le_left δ (r₁ / 2)],
      lt_of_lt_of_le hs1 (min_le_left _ _)⟩,
      ⟨by linarith [min_le_left ε (r₁ / 2)], by linarith [min_le_left ε (r₁ / 2)]⟩⟩
  have hsign : (∀ p ∈ Set.Ioo 0 δ' ×ˢ Set.Ioo (t₀ - ε') (t₀ + ε'), 0 < Φ p) ∨
      (∀ p ∈ Set.Ioo 0 δ' ×ˢ Set.Ioo (t₀ - ε') (t₀ + ε'), Φ p < 0) := by
    rcases sign_or_exists_zero_on_Ioo_prod hδ' (by linarith : t₀ - ε' < t₀ + ε')
      (hΦ_cont.mono hrect_sub) with h1 | h2 | ⟨p, hp, hp0⟩
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd hp0 (hΦ_ne_zero p hp)
  have hextr : IsLocalExtr (fun t ↦ (polarFaceMap P (s3 f) (U 0 t) t).re) t₀ := by
    rw [show (fun t ↦ (polarFaceMap P (s3 f) (U 0 t) t).re) = fun t ↦ Φ (0, t) by
      funext t; simp [Φ]]
    exact isLocalExtr_of_strict_sign_on_rect hδ' (min_le_left _ _)
      (by linarith [min_le_left ε (r₁ / 2)]) (by linarith [min_le_left ε (r₁ / 2)])
      ⟨by linarith, by linarith⟩ hΦ_cont (by simp [Φ, hs3_0]) hsign
  have hU0_cont : ContinuousOn (U 0) (Set.Ioo (t₀ - ε') (t₀ + ε')) :=
    hU_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
      ⟨⟨by simp [hδ], by simp [hδ]⟩,
        ⟨by simp; linarith [min_le_left ε (r₁ / 2), ht.1],
         by simp; linarith [min_le_left ε (r₁ / 2), ht.2]⟩⟩
  exact hSii P hP t₀ ε' (U 0) hε' hU0_cont
    (fun t ht ↦ hU0_root t ⟨by linarith [min_le_left ε (r₁ / 2), ht.1],
      by linarith [min_le_left ε (r₁ / 2), ht.2]⟩) hextr hs3_0

private theorem no_common_root_of_simple_pderivU {f : MixedPolynomial}
    (hf : IsUSemiholomorphic f) (hiso : IsPuncturedIsolatedSingularity f)
    (hSii : SatisfiesCondSii f) {P : WeightVec} (hP : P ∈ effectiveOneFaceWeights (pderivU f))
    {u₀ : ℂ} {t₀ : ℝ} (hroot : polarFaceMap P (pderivU f) u₀ t₀ = 0)
    (hdu : evalMixed (pderivU (faceFunction P (pderivU f)))
      (mkC2 u₀ (Complex.exp ((t₀ : ℂ) * Complex.I))) ≠ 0) :
    polarFaceMap P (s3 f) u₀ t₀ ≠ 0 := by
  obtain ⟨δ, hδ, ε, hε, U, hU0, hU_cont, hU_sol⟩ :=
    exists_polarPolyLift_root_of_isUSemiholomorphic (isUSemiholomorphic_pderivU hf) hroot hdu
  rw [← hU0]
  exact no_s3_zero_along_polar_surface hf hiso hSii hP hδ hε hU_cont
    (fun s hs t ht ↦ by
      rw [evalMixed_scale_eq_polarPolyLift, hU_sol s ⟨by linarith [hs.1], hs.2⟩ t ht, mul_zero])
    (fun t ht ↦ by simpa using hU_sol 0 ⟨by linarith, hδ⟩ t ht)

private theorem vertexPoly_root_is_singular_of_isUSemiholomorphic {g : MixedPolynomial}
    (hg : IsUSemiholomorphic g) {w : ℕ × ℕ} {u₀ v₀ : ℂ} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0)
    (hroot : evalMixed (vertexPoly w g) (mkC2 u₀ v₀) = 0) :
    evalMixed (vertexPoly w g) (mkC2 1 v₀) = 0 ∧ mkC2 1 v₀ ∈ singularSet (vertexPoly w g) := by
  have hsupp : ∀ m ∈ (vertexPoly w g).support, m 1 = 0 ∧ m 0 = w.1 := fun m hm ↦ by
    rw [MvPolynomial.mem_support_iff, coeff_vertexPoly] at hm
    split_ifs at hm with hr
    · have hm1 := m1_eq_zero_of_isUSemiholomorphic hg (MvPolynomial.mem_support_iff.mpr hm)
      exact ⟨hm1, by simpa [radialExp_fst, hm1] using congrArg Prod.fst hr⟩
    · exact absurd rfl hm
  have hscale_u : ∀ u : ℂ, evalMixed (vertexPoly w g) (mkC2 u v₀) =
      u ^ w.1 * evalMixed (vertexPoly w g) (mkC2 1 v₀) := fun u ↦ by
    rw [evalMixed_def, evalMixed_def, MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨hm1, hm0⟩ := hsupp m hm; rw [Fin.prod_univ_four, Fin.prod_univ_four]
    simp only [evalAssign_zero, evalAssign_one, evalAssign_two, evalAssign_three,
      mkC2_zero, mkC2_one, hm0, hm1, pow_zero, one_pow]; ring
  have h1_zero : evalMixed (vertexPoly w g) (mkC2 1 v₀) = 0 :=
    (mul_eq_zero.mp (hscale_u u₀ ▸ hroot)).resolve_left (pow_ne_zero w.1 hu₀)
  refine ⟨h1_zero, ?_⟩
  have hvw_semi : IsUSemiholomorphic (vertexPoly w g) := by
    rw [isUSemiholomorphic_def, pderivUbar_def]; ext m; rw [MvPolynomial.coeff_pderiv]
    by_cases hm_in : m + Finsupp.single 1 1 ∈ (vertexPoly w g).support
    · exfalso; have := (hsupp _ hm_in).1; simp at this
    · rw [MvPolynomial.mem_support_iff, not_not] at hm_in; simp [hm_in]
  have hdu_zero : evalMixed (pderivU (vertexPoly w g)) (mkC2 1 v₀) = 0 := by
    let emb : ℂ →L[ℝ] C2 := mkC2CLM.comp (ContinuousLinearMap.inl ℝ ℂ ℂ)
    have hemb_ap (u : ℂ) : emb u = mkC2 u 0 := by simp [emb]
    have hd : HasFDerivAt (fun u : ℂ ↦ evalMixed (vertexPoly w g) (mkC2 u v₀))
        (ContinuousLinearMap.mul ℝ ℂ (evalMixed (pderivU (vertexPoly w g)) (mkC2 1 v₀))) 1 := by
      have heq : (fun u : ℂ ↦ evalMixed (vertexPoly w g) (mkC2 u v₀)) =
          (evalMixed (vertexPoly w g)) ∘ fun u ↦ emb u + mkC2 0 v₀ := by funext u; simp [hemb_ap]
      rw [heq]
      refine ((differentiable_evalMixed (vertexPoly w g) (emb 1 + mkC2 0 v₀)).hasFDerivAt.comp 1
        (emb.hasFDerivAt.add_const (mkC2 0 v₀))).congr_fderiv ?_
      ext du; simp [hemb_ap, fderiv_evalMixed_apply, (isUSemiholomorphic_def _).mp hvw_semi]
    rw [show (fun u : ℂ ↦ evalMixed (vertexPoly w g) (mkC2 u v₀)) = fun _ ↦ 0 by
      funext u; rw [hscale_u u, h1_zero, mul_zero]] at hd
    simpa using ContinuousLinearMap.ext_iff.mp (hd.unique (hasFDerivAt_const (0 : ℂ) (1 : ℂ))) 1
  have hff_eq := faceFunction_vertexPoly (mkWeightVec 1 1) w g
  rw [← hff_eq] at h1_zero hdu_zero ⊢
  exact mem_singularSet_faceFunction_of_pderivU_eq_zero hvw_semi
    (by simpa using hv₀) h1_zero hdu_zero

/-- Punctured-neighborhood form of Proposition 4.2 (`\label{prop:strongboundary}`): for a
$u$-semiholomorphic polynomial satisfying `(S-i)` and `(S-ii)`, punctured isolatedness of the
singular set at the origin is equivalent to strong partial Newton non-degeneracy (`SPND`). -/
theorem puncturedIsolatedSingularity_iff_isSPND_of_condS {f : MixedPolynomial}
    (hf : IsUSemiholomorphic f) (hSi : SatisfiesCondSi f) (hSii : SatisfiesCondSii f) :
    IsPuncturedIsolatedSingularity f ↔ IsSPND f := by
  refine ⟨fun hiso ↦ ?_, isPuncturedIsolatedSingularity_of_isSPND⟩
  set g := pderivU f; have hg_semi : IsUSemiholomorphic g := isUSemiholomorphic_pderivU hf
  have hg_ind : IsIND g := (satisfiesCondSi_def f).mp hSi; have hg_ne : g ≠ 0 := hg_ind.ne_zero
  obtain ⟨hind1, _, hind_mid⟩ := isIND_iff_effectiveWeights.mp hg_ind
  set Q₁ := firstWeight g; set Qₘ := lastWeight g
  have hQ₁_mem : Q₁ ∈ effectiveOneFaceWeights g := firstWeight_mem_effectiveOneFaceWeights g
  have hUZero : ∀ P : WeightVec,
      {z ∈ torusC2 | evalMixed (faceFunction P (restrictUZero (s1 f))) z = 0 ∧
        evalMixed (faceFunction P (restrictUZero (s2 f))) z = 0 ∧
        evalMixed (faceFunction P (restrictUZero (s3 f))) z = 0} = ∅ := fun P ↦ by
    rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨hzT, _, hs2_z, hs3_z⟩
    obtain ⟨_, u_z, t₀, _, _, _, hiff_z⟩ := torusC2_polar_decomp P hzT
    have hubar : pderivUbar f = 0 := (isUSemiholomorphic_def f).mp hf
    have hs2_ru : restrictUZero (s2 f) = restrictUZero g * conjMixed (restrictUZero g) := by
      apply evalMixed_injective; funext w; simp [g, s2_def, hubar, evalMixed_restrictUZero]
    have hg_ru_z : evalMixed (faceFunction P (restrictUZero g)) z = 0 := by
      rwa [hs2_ru, faceFunction_mul, faceFunction_conjMixed, evalMixed_mul, evalMixed_conjMixed,
        mul_eq_zero, map_eq_zero, or_self] at hs2_z
    set e₀ := Complex.exp ((t₀ : ℂ) * Complex.I); have he₀_ne : e₀ ≠ 0 := Complex.exp_ne_zero _
    have hs3_Q₁_0 : polarFaceMap Q₁ (s3 f) 0 t₀ = 0 :=
      polarFaceMap_uZero_of_restrictUZero (by simpa [polarFaceMap_def] using (hiff_z _).mp hs3_z)
    by_cases hru_g : restrictUZero g = 0
    · have hroot_curve : ∀ t : ℝ, polarFaceMap Q₁ g 0 t = 0 := fun t ↦ by
        rw [polarFaceMap_def]
        refine evalMixed_mkC2_zero_left_of_deg (fun m hm ↦ ?_) _
        have hmw : radialExp m ∈ radialSupport g :=
          (mem_faceSupport_iff.mp ((radialSupport_faceFunction Q₁ g) ▸
            mem_radialSupport_iff.mpr ⟨m, hm, rfl⟩)).1
        by_contra h0
        have hmem : radialExp m ∈ radialSupport (restrictUZero g) := by
          rw [radialSupport_restrictUZero, Finset.mem_filter]; exact ⟨hmw, by simp; omega⟩
        rw [hru_g, radialSupport_zero] at hmem; simp at hmem
      exact no_s3_zero_along_polar_surface hf hiso hSii hQ₁_mem zero_lt_one zero_lt_one
        (U := fun _ _ ↦ 0) continuousOn_const
        (fun s _ t _ ↦ by
          simpa [g, evalMixed_restrictUZero] using
            congrArg (fun p ↦ evalMixed p
              (mkC2 1 ((s : ℂ) ^ Q₁.p2 * Complex.exp ((t : ℂ) * Complex.I)))) hru_g)
        (fun t _ ↦ hroot_curve t) hs3_Q₁_0
    · have hg_Q₁_0 : polarFaceMap Q₁ g 0 t₀ = 0 := polarFaceMap_uZero_of_restrictUZero
        (by simpa [polarFaceMap_def] using (hiff_z _).mp hg_ru_z)
      have hg_Q₁_0_ev : evalMixed (faceFunction Q₁ g) (mkC2 0 e₀) = 0 := by
        simpa [polarFaceMap_def, e₀] using hg_Q₁_0
      have hdu_ne : evalMixed (pderivU (faceFunction Q₁ g)) (mkC2 0 e₀) ≠ 0 := fun hdu0 ↦
        Set.eq_empty_iff_forall_notMem.mp hind1 (mkC2 0 e₀)
          ⟨⟨mem_zeroSet_iff.mpr hg_Q₁_0_ev, mem_singularSet_faceFunction_of_pderivU_eq_zero hg_semi
            (by simpa using he₀_ne) hg_Q₁_0_ev hdu0⟩, by simpa using he₀_ne⟩
      exact no_common_root_of_simple_pderivU hf hiso hSii hQ₁_mem hg_Q₁_0 hdu_ne hs3_Q₁_0
  rw [isSPND_def]; intro P
  refine ⟨⟨hUZero P, spnd_restrictVZero_of_isUSemiholomorphic hf hiso P⟩, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨hzT, hs1_z, hs2_z, hs3_z⟩
  obtain ⟨hg_z, _⟩ := (s1_s2_s3_face_eq_zero_iff_of_isUSemiholomorphic hf P z).mp
    ⟨hs1_z, hs2_z, hs3_z⟩
  obtain ⟨_, u₀, t₀, _, hu₀_ne, _, hiff⟩ := torusC2_polar_decomp P hzT
  have hg_root : polarFaceMap P g u₀ t₀ = 0 := (hiff g).mp hg_z
  have hs3_root : polarFaceMap P (s3 f) u₀ t₀ = 0 := (hiff (s3 f)).mp hs3_z
  set e₀ := Complex.exp ((t₀ : ℂ) * Complex.I); have he₀_ne : e₀ ≠ 0 := Complex.exp_ne_zero _
  rcases mem_oneFaceWeights_or_singleton_faceSupport hg_ne P with hmem | ⟨w, hfs⟩
  · have hP'_eff : P.toPrim ∈ effectiveOneFaceWeights g := by
      rwa [effectiveOneFaceWeights_of_ne_nil (List.ne_nil_of_mem hmem)]
    have hg_root' : polarFaceMap P.toPrim g u₀ t₀ = 0 := by
      rwa [polarFaceMap_eq_of_slope_eq P.slope_toPrim]
    have hs3_root' : polarFaceMap P.toPrim (s3 f) u₀ t₀ = 0 := by
      rwa [polarFaceMap_eq_of_slope_eq P.slope_toPrim]
    have hg_ev' : evalMixed (faceFunction P.toPrim g) (mkC2 u₀ e₀) = 0 := by
      simpa [polarFaceMap_def, e₀] using hg_root'
    obtain ⟨hlo, hhi⟩ := slope_between_of_mem_effectiveOneFaceWeights hP'_eff
    have hdu_ne : evalMixed (pderivU (faceFunction P.toPrim g)) (mkC2 u₀ e₀) ≠ 0 := fun hdu0 ↦
      Set.eq_empty_iff_forall_notMem.mp ((isFaceND_def _).mp (hind_mid P.toPrim hlo hhi))
        (mkC2 u₀ e₀)
        ⟨⟨mem_zeroSet_iff.mpr hg_ev', mem_singularSet_faceFunction_of_pderivU_eq_zero hg_semi
          (by simpa using he₀_ne) hg_ev' hdu0⟩, mkC2_mem_torusC2_iff.mpr ⟨hu₀_ne, he₀_ne⟩⟩
    exact no_common_root_of_simple_pderivU hf hiso hSii hP'_eff hg_root' hdu_ne hs3_root'
  · have hff_vw : faceFunction P g = vertexPoly w g :=
      faceFunction_eq_vertexPoly_of_faceSupport_eq_singleton hfs
    have hvw_root : evalMixed (vertexPoly w g) (mkC2 u₀ e₀) = 0 := by
      rwa [polarFaceMap_def, hff_vw] at hg_root
    have hT_pt : mkC2 u₀ e₀ ∈ torusC2 := mkC2_mem_torusC2_iff.mpr ⟨hu₀_ne, he₀_ne⟩
    by_cases hgt : Q₁.slope < P.slope
    · have hw_eq : w = extremeVertexLeft g := Finset.singleton_injective
        (hfs.symm.trans (faceSupport_eq_extremeVertexLeft_of_slope_gt hg_ne hgt))
      subst hw_eq
      by_cases hw1 : (extremeVertexLeft g).1 = 0
      · have hg_Q₁_0 : polarFaceMap Q₁ g 0 t₀ = 0 := polarFaceMap_uZero_of_slope_gt hgt hg_root
        have hs3_Q₁_0 : polarFaceMap Q₁ (s3 f) 0 t₀ = 0 :=
          polarFaceMap_uZero_of_slope_gt hgt hs3_root
        have hg_Q₁_0_ev : evalMixed (faceFunction Q₁ g) (mkC2 0 e₀) = 0 := by
          simpa [polarFaceMap_def, e₀] using hg_Q₁_0
        have hdu_ne : evalMixed (pderivU (faceFunction Q₁ g)) (mkC2 0 e₀) ≠ 0 := fun hdu0 ↦
          Set.eq_empty_iff_forall_notMem.mp hind1 (mkC2 0 e₀)
            ⟨⟨mem_zeroSet_iff.mpr hg_Q₁_0_ev, mem_singularSet_faceFunction_of_pderivU_eq_zero
              hg_semi (by simpa using he₀_ne) hg_Q₁_0_ev hdu0⟩, by simpa using he₀_ne⟩
        exact no_common_root_of_simple_pderivU hf hiso hSii hQ₁_mem hg_Q₁_0 hdu_ne hs3_Q₁_0
      · exact no_torus_root_vertexPoly_extremeVertexLeft_of_isIND hg_ind
          (Nat.pos_of_ne_zero hw1) hT_pt hvw_root
    · by_cases hlt : P.slope < Qₘ.slope
      · have hw_eq : w = extremeVertexRight g := Finset.singleton_injective
          (hfs.symm.trans (faceSupport_eq_extremeVertexRight_of_slope_lt hg_ne hlt))
        subst hw_eq
        by_cases hw2 : (extremeVertexRight g).2 = 0
        · have hvw_ne : vertexPoly (extremeVertexRight g) g ≠ 0 := by
            rw [← hff_vw]
            exact faceFunction_eq_zero_iff.not.mpr hg_ne
          obtain ⟨ha, hff_v, _⟩ := lead_of_support_varU (fun m hm ↦ by
            rw [MvPolynomial.mem_support_iff, coeff_vertexPoly] at hm
            split_ifs at hm with hr
            · have hm1 := m1_eq_zero_of_isUSemiholomorphic hg_semi
                (MvPolynomial.mem_support_iff.mpr hm)
              have h23 : m 2 = 0 ∧ m 3 = 0 := by
                have := congrArg Prod.snd hr; simpa [radialExp_snd, hw2] using this
              ext i; fin_cases i <;> simp [hm1, h23.1, h23.2]
            · exact absurd rfl hm) hvw_ne
          rw [← faceFunction_vertexPoly (mkWeightVec 1 1), hff_v] at hvw_root
          exact mul_ne_zero ha (pow_ne_zero _ hu₀_ne)
            (by simpa [evalMixed_mul, evalMixed_C, evalMixed_pow, evalMixed_varU] using hvw_root)
        · exact no_torus_root_vertexPoly_extremeVertexRight_of_isIND hg_ind
            (Nat.pos_of_ne_zero hw2) hT_pt hvw_root
      · obtain ⟨h1_zero, h1_sing⟩ :=
          vertexPoly_root_is_singular_of_isUSemiholomorphic hg_semi hu₀_ne he₀_ne hvw_root
        have hnd := hind_mid P (le_of_not_gt hlt) (le_of_not_gt hgt); rw [hff_vw] at hnd
        exact Set.eq_empty_iff_forall_notMem.mp ((isFaceND_def _).mp hnd) (mkC2 1 e₀)
          ⟨⟨mem_zeroSet_iff.mpr h1_zero, h1_sing⟩, mkC2_mem_torusC2_iff.mpr ⟨one_ne_zero, he₀_ne⟩⟩

/-- Proposition 4.2 (`\label{prop:strongboundary}`, Bode–Sánchez Quiceno): for a
$u$-semiholomorphic polynomial $f$ that is singular at the origin and satisfies Conditions `(S-i)`
and `(S-ii)`, $f$ has an isolated singularity at the origin if and only if $f$ is strongly
partially Newton non-degenerate (`SPND`). -/
theorem isolatedSingularity_iff_isSPND_of_condS {f : MixedPolynomial}
    (hf : IsUSemiholomorphic f) (hs0 : (0 : C2) ∈ singularSet f)
    (hSi : SatisfiesCondSi f) (hSii : SatisfiesCondSii f) :
    HasIsolatedSingularity f ↔ IsSPND f :=
  (hasIsolatedSingularity_iff_of_mem_singularSet hs0).trans
    (puncturedIsolatedSingularity_iff_isSPND_of_condS hf hSi hSii)

end Papers.arxiv_2306_02905
