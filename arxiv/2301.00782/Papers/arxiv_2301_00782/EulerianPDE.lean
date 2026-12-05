module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Maria I. Delova, "On
   Multidimensional Axisymmetric Oscillations of a Collisional Cold Plasma", arXiv:2301.00782,
   https://arxiv.org/abs/2301.00782. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00782.CharacteristicFlow
public import Papers.arxiv_2301_00782.Characteristics
public import Papers.arxiv_2301_00782.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.ODE.Gronwall

/-!
# Eulerian Cold-Plasma & Euler–Poisson PDE Reconstruction and Blowup Non-Existence

Bridges between the characteristic flow (`CharacteristicFlow.lean`) and full-space Eulerian radial
solutions of the reduced cold-plasma PDE system (`\eqref{4}`) and the repulsive Euler–Poisson
system (`\eqref{EP}`) for Olga S. Rozanova and Maria I. Delova,
*On Radially Symmetric Oscillations of a Collisional Cold Plasma* (`arXiv:2301.00782`).

## Main declarations

* **Full-space radial `C¹` smoothness, potential, and PDE bridges**:
  `radialPotential`, `hasFDerivAt_radialPotential`, `contDiff_one_radialField`,
  `isColdPlasmaSol_radialField_univ`, `isRadialColdPlasmaSol_to_isEulerPoissonSol`.
* **Forward PDE-to-characteristic uniqueness and blowup non-existence**:
  `isRadialColdPlasmaSol_to_characteristicFG`, `radialColdPlasmaSol_eq_along_characteristic`,
  `not_exists_isPerturbedDivODE_of_Q_eq_zero`, `not_exists_radialColdPlasmaSol_of_Q_eq_zero`.
* **Master characteristic-to-Eulerian PDE reconstruction (`C¹` Cold Plasma & `C²` Euler–Poisson)**:
  `exists_radialColdPlasmaSol_of_flow`, `exists_eulerPoissonSol_of_flow`.

## Axioms

All results in this module rely only on standard Lean axioms.
-/

public section

open Filter Set MeasureTheory
open scoped Matrix Topology InnerProductSpace

namespace Papers.arxiv_2301_00782

/-! ### Private Calculus and Linear-Algebra Helpers -/

section PrivateHelpers

private theorem hasDerivWithinAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F}
    {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun x ↦ (f x, g x)) (f', g') s t := by
  have h : (ContinuousLinearMap.toSpanSingleton ℝ f').prod
      (ContinuousLinearMap.toSpanSingleton ℝ g') =
      ContinuousLinearMap.toSpanSingleton ℝ (f', g') :=
    ContinuousLinearMap.ext fun _ ↦ by simp
  rw [HasDerivWithinAt, HasDerivAtFilter, ← h]
  exact HasFDerivAtFilter.prodMk hf hg

private theorem hasDerivAt_prodMk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {f' : E} {g' : F} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x ↦ (f x, g x)) (f', g') t := by
  rw [← hasDerivWithinAt_univ] at hf hg ⊢
  exact hasDerivWithinAt_prodMk hf hg

private theorem hasDerivAt_fst_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {v : E × F} {t : ℝ}
    (hf : HasDerivAt f v t) : HasDerivAt (fun s ↦ (f s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t hf

private theorem hasDerivAt_snd_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {v : E × F} {t : ℝ}
    (hf : HasDerivAt f v t) : HasDerivAt (fun s ↦ (f s).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t hf

private theorem radialField_eq_max_zero {d : ℕ} (H : ℝ → ℝ) :
    radialField (d := d) H = radialField (d := d) (fun r ↦ H (max r 0)) := by
  ext x; simp [radialField_apply]

private theorem continuousAt_comp_max_zero {H : ℝ → ℝ} (hH : ContinuousWithinAt H (Ici 0) 0) :
    ContinuousAt (fun r : ℝ ↦ H (max r 0)) 0 := by
  have hmax : Continuous (fun r : ℝ ↦ max r 0) := continuous_id.max continuous_const
  have hmap : Tendsto (fun r : ℝ ↦ max r 0) (𝓝 0) (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using hmax.continuousAt (x := (0 : ℝ)) |>.tendsto)
      (Eventually.of_forall fun r ↦ le_max_right r 0)
  rw [ContinuousAt, max_self]
  exact hH.tendsto.comp hmap

private theorem hasFDerivAt_radialField_zero_of_cwa {d : ℕ} {H : ℝ → ℝ}
    (hH : ContinuousWithinAt H (Ici 0) 0) :
    HasFDerivAt (radialField (d := d) H)
      (H 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) 0 := by
  rw [radialField_eq_max_zero]
  simpa using hasFDerivAt_radialField_zero (d := d) (continuousAt_comp_max_zero hH)

private theorem euclidDiv_radialField_zero_of_cwa {d : ℕ} {H : ℝ → ℝ}
    (hH : ContinuousWithinAt H (Ici 0) 0) :
    euclidDiv (radialField (d := d) H) 0 = (d : ℝ) * H 0 := by
  rw [radialField_eq_max_zero]
  simpa using euclidDiv_radialField_zero (d := d) (continuousAt_comp_max_zero hH)

private theorem hasDerivAt_uncurry_fst {H : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {t r : ℝ}
    (hL : HasFDerivAt (Function.uncurry H) L (t, r)) : HasDerivAt (fun τ ↦ H τ r) (L (1, 0)) t := by
  simpa [Function.comp_def] using
    hL.comp_hasDerivAt t (hasDerivAt_prodMk (hasDerivAt_id t) (hasDerivAt_const t r))

private theorem hasDerivAt_uncurry_snd {H : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {t r : ℝ}
    (hL : HasFDerivAt (Function.uncurry H) L (t, r)) : HasDerivAt (H t) (L (0, 1)) r := by
  simpa [Function.comp_def] using
    hL.comp_hasDerivAt r (hasDerivAt_prodMk (hasDerivAt_const r t) (hasDerivAt_id r))

private theorem hasDerivWithinAt_uncurry_comp {H : ℝ → ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    {t r_val H_t H_r r' : ℝ} {r : ℝ → ℝ} {J : Set ℝ}
    (hL : HasFDerivAt (Function.uncurry H) L (t, r_val))
    (hHt : HasDerivAt (fun τ ↦ H τ r_val) H_t t)
    (hHr : HasDerivAt (H t) H_r r_val) (hr_eq : r t = r_val)
    (hr : HasDerivWithinAt r r' J t) :
    HasDerivWithinAt (fun τ ↦ H τ (r τ)) (H_t + r' * H_r) J t := by
  have h1 : L (1, 0) = H_t := (hasDerivAt_uncurry_fst hL).unique hHt
  have h2 : L (0, 1) = H_r := (hasDerivAt_uncurry_snd hL).unique hHr
  have hcomp := (hr_eq ▸ hL).comp_hasDerivWithinAt t
    (hasDerivWithinAt_prodMk (hasDerivWithinAt_id t J) hr)
  refine hcomp.congr_deriv ?_
  have hvec : ((1 : ℝ), r') = (1, 0) + r' • ((0 : ℝ), 1) := by ext <;> simp
  rw [hvec, map_add, map_smul, smul_eq_mul, h1, h2]

private theorem hasDerivWithinAt_primitive_Icc {f : ℝ → ℝ} {a b t₀ : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ht₀ : t₀ ∈ Icc a b) :
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun x ↦ ∫ τ in t₀..x, f τ) (f t) (Icc a b) t := by
  intro t ht
  let fext : ℝ → ℝ := fun s ↦ f (Set.projIcc a b hab s)
  have hfext : Continuous fext :=
    hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.coe_prop _
  have hd : HasDerivWithinAt (fun x ↦ ∫ τ in t₀..x, fext τ) (fext t) (Icc a b) t :=
    (intervalIntegral.integral_hasDerivAt_right (hfext.intervalIntegrable _ _)
      hfext.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
      hfext.continuousAt).hasDerivWithinAt
  have heq : EqOn (fun x ↦ ∫ τ in t₀..x, f τ) (fun x ↦ ∫ τ in t₀..x, fext τ) (Icc a b) := by
    intro x hx; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτab : τ ∈ Icc a b := by
      simpa only [min_self, max_self] using
        Icc_subset_Icc (min_le_min ht₀.1 hx.1) (max_le_max ht₀.2 hx.2) hτ
    simp [fext, Set.projIcc_of_mem hab hτab]
  rw [← show fext t = f t by simp [fext, Set.projIcc_of_mem hab ht]]
  exact hd.congr heq (heq ht)

private theorem isBlockLinearSolOn_mono {d : ℕ} {ν : ℝ} {F G : ℝ → ℝ}
    {Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ} {P : ℝ → Matrix (Fin 2) (Fin 1) ℝ}
    {J₁ J₂ : Set ℝ} (hsub : J₁ ⊆ J₂)
    (hQP : Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
      (fun _ ↦ 0) (plasmaRiccatiM22 d ν F G) Q P J₂) :
    Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
      (fun _ ↦ 0) (plasmaRiccatiM22 d ν F G) Q P J₁ := by
  rw [Matrix.isBlockLinearSolOn_iff] at hQP ⊢
  intro t ht
  exact ⟨Matrix.hasDerivWithinAt_iff_entry.2 fun i j ↦
      (Matrix.hasDerivWithinAt_iff_entry.mp (hQP t (hsub ht)).1 i j).mono hsub,
    Matrix.hasDerivWithinAt_iff_entry.2 fun i j ↦
      (Matrix.hasDerivWithinAt_iff_entry.mp (hQP t (hsub ht)).2 i j).mono hsub⟩

private noncomputable def lowerTriangEquiv (a b : ℝ) (hb : b ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := (p.1, a * p.1 + b * p.2)
  invFun p := (p.1, (p.2 - a * p.1) / b)
  map_add' x y := Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add]; ring)
  map_smul' c x := Prod.ext rfl (by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring)
  left_inv p := Prod.ext rfl (by dsimp only; field_simp [hb]; ring)
  right_inv p := Prod.ext rfl (by dsimp only; field_simp [hb]; ring)
  continuous_toFun := continuous_fst.prodMk
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    ((continuous_snd.sub (continuous_const.mul continuous_fst)).div_const b)

private theorem lowerTriangEquiv_symm_apply (a b : ℝ) (hb : b ≠ 0) (p : ℝ × ℝ) :
    (lowerTriangEquiv a b hb).symm p = (p.1, (p.2 - a * p.1) / b) := rfl

private theorem continuous_rankOne (d : ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      (ContinuousLinearMap.toSpanSingleton ℝ x).comp (innerSL ℝ x)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have heq : (fun x : E ↦ (ContinuousLinearMap.toSpanSingleton ℝ x).comp (innerSL ℝ x)) =
      fun x : E ↦ ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ x) x :=
    funext fun y ↦ ContinuousLinearMap.ext fun v ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply]
  rw [heq]
  exact ((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp
    (innerSL ℝ (E := E)).continuous).clm_apply continuous_id

end PrivateHelpers

/-! ### 1. Full-Space Radial `C¹` Smoothness, Cold Plasma, and Euler–Poisson Bridges -/

section FullSpaceBridges

/-- Any radial vector field `x ↦ H(‖x‖) • x` whose profile `H` is `C¹` on `[0, ∞)` is globally
`C¹` on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_one_radialField {d : ℕ} {H H' : ℝ → ℝ}
    (hH : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt H (H' r) (Ici 0) r)
    (hH' : ContinuousOn H' (Ici 0)) :
    ContDiff ℝ 1 (radialField (d := d) H) := by
  let E := EuclideanSpace ℝ (Fin d)
  let rankOne : E → (E →L[ℝ] E) :=
    fun x ↦ (ContinuousLinearMap.toSpanSingleton ℝ x).comp (innerSL ℝ x)
  let D : E → (E →L[ℝ] E) := fun x ↦
    if x = 0 then H 0 • ContinuousLinearMap.id ℝ E
    else H ‖x‖ • ContinuousLinearMap.id ℝ E + (H' ‖x‖ * ‖x‖⁻¹) • rankOne x
  have hD : ∀ x : E, HasFDerivAt (radialField (d := d) H) (D x) x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx
      simpa only [D, ↓reduceIte] using
        hasFDerivAt_radialField_zero_of_cwa (d := d) (hH 0 le_rfl).continuousWithinAt
    · have hHx : HasDerivAt H (H' ‖x‖) ‖x‖ :=
        (hH ‖x‖ (norm_nonneg x)).hasDerivAt (Ici_mem_nhds (norm_pos_iff.mpr hx))
      simpa only [D, hx, ↓reduceIte, rankOne] using hasFDerivAt_radialField_of_ne hx hHx
  have hfderiv : fderiv ℝ (radialField (d := d) H) = D := funext fun x ↦ (hD x).fderiv
  rw [contDiff_one_iff_fderiv, hfderiv]
  refine ⟨fun x ↦ (hD x).differentiableAt, continuous_iff_continuousAt.mpr fun x ↦ ?_⟩
  have hH_cont : ContinuousOn H (Ici 0) := fun r hr ↦ (hH r hr).continuousWithinAt
  have hHnorm : Continuous (fun y : E ↦ H ‖y‖) :=
    hH_cont.comp_continuous continuous_norm fun y ↦ norm_nonneg y
  have hH'norm : Continuous (fun y : E ↦ H' ‖y‖) :=
    hH'.comp_continuous continuous_norm fun y ↦ norm_nonneg y
  have hrankOne_cont : Continuous rankOne := continuous_rankOne d
  by_cases hx : x = 0
  · subst hx
    have hrem : Tendsto
        (fun y : E ↦ if y = 0 then (0 : E →L[ℝ] E) else (H' ‖y‖ * ‖y‖⁻¹) • rankOne y)
        (𝓝 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound_lim : Tendsto (fun y : E ↦ ‖y‖ * |H' ‖y‖|) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_norm.tendsto (0 : E)).mul (hH'norm.abs.tendsto (0 : E))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y = 0
      · simp [hy]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_inv, abs_norm]
        have hrop : ‖rankOne y‖ ≤ ‖y‖ ^ 2 := by
          refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg ‖y‖) fun v ↦ ?_
          simp only [rankOne, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, norm_smul,
            Real.norm_eq_abs]
          calc |inner ℝ y v| * ‖y‖ ≤ (‖y‖ * ‖v‖) * ‖y‖ :=
                mul_le_mul_of_nonneg_right (abs_real_inner_le_norm y v) (norm_nonneg y)
            _ = ‖y‖ ^ 2 * ‖v‖ := by ring
        have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
        calc |H' ‖y‖| * ‖y‖⁻¹ * ‖rankOne y‖
            ≤ |H' ‖y‖| * ‖y‖⁻¹ * ‖y‖ ^ 2 := by gcongr
          _ = ‖y‖ * |H' ‖y‖| := by field_simp [hyn]
    have hmain : Tendsto
        (fun y : E ↦ H ‖y‖ • ContinuousLinearMap.id ℝ E +
          if y = 0 then (0 : E →L[ℝ] E) else (H' ‖y‖ * ‖y‖⁻¹) • rankOne y)
        (𝓝 0) (𝓝 (D 0)) := by
      have h1 : Tendsto (fun y : E ↦ H ‖y‖ • ContinuousLinearMap.id ℝ E) (𝓝 0)
          (𝓝 (H 0 • ContinuousLinearMap.id ℝ E)) := by
        simpa using (hHnorm.tendsto (0 : E)).smul tendsto_const_nhds
      simpa [D] using h1.add hrem
    refine hmain.congr fun y ↦ ?_
    by_cases hy : y = 0 <;> simp [D, hy]
  · have hcont_ne : ContinuousAt
        (fun y : E ↦ H ‖y‖ • ContinuousLinearMap.id ℝ E + (H' ‖y‖ * ‖y‖⁻¹) • rankOne y) x :=
      (hHnorm.continuousAt.smul continuousAt_const).add
        ((hH'norm.continuousAt.mul (continuous_norm.continuousAt.inv₀
          (norm_ne_zero_iff.mpr hx))).smul hrankOne_cont.continuousAt)
    exact hcont_ne.congr (eventually_nhds_iff.mpr
      ⟨{y : E | y ≠ 0}, fun y (hy : y ≠ 0) ↦ by simp only [D, hy, ↓reduceIte], isOpen_ne, hx⟩)

/-- Radial scalar force potential `Φ(x) = -∫₀^‖x‖ s G(s) ds` whose gradient is `-G(‖x‖) • x`. -/
noncomputable def radialPotential {d : ℕ} (G : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -∫ s in (0 : ℝ)..‖x‖, s * G s

@[simp, grind =]
theorem radialPotential_apply {d : ℕ} (G : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    radialPotential (d := d) G x = -∫ s in (0 : ℝ)..‖x‖, s * G s := by
  rw [radialPotential]

/-- Fréchet derivative of the radial potential `Φ(x) = -∫₀^‖x‖ s G(s) ds`: for any `G` continuous
on `[0, ∞)`, `∇Φ(x) = -G(‖x‖) • x = -radialField G x` everywhere on `EuclideanSpace ℝ (Fin d)`. -/
theorem hasFDerivAt_radialPotential {d : ℕ} {G : ℝ → ℝ} (hG : ContinuousOn G (Ici 0))
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (radialPotential (d := d) G) (innerSL ℝ (-radialField (d := d) G x)) x := by
  by_cases hx : x = 0
  · subst hx
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, radialField_zero, neg_zero, map_zero, zero_apply, sub_zero,
      radialPotential_apply, norm_zero, intervalIntegral.integral_same]
    rw [Asymptotics.isLittleO_iff]
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hG.mono fun s hs ↦ hs.1 : ContinuousOn G (Icc (0 : ℝ) 1))
    set M' : ℝ := max M 0
    intro c hc
    have hM'p : 0 < M' + 1 := by linarith [le_max_right M 0]
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d))
      (lt_min zero_lt_one (div_pos hc hM'p))] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hbound : ‖-∫ s in (0 : ℝ)..‖y‖, s * G s‖ ≤ (‖y‖ * M') * |‖y‖ - 0| := by
      rw [norm_neg]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le (norm_nonneg y)] at hs
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hs.1.le]
      exact mul_le_mul hs.2
        ((hM s ⟨hs.1.le, hs.2.trans (hy.le.trans (min_le_left _ _))⟩).trans (le_max_left M 0))
        (norm_nonneg _) (norm_nonneg y)
    rw [sub_zero, abs_of_nonneg (norm_nonneg y)] at hbound
    have h1 : (M' + 1) * ‖y‖ ≤ c :=
      (mul_le_mul_of_nonneg_left (hy.le.trans (min_le_right _ _)) hM'p.le).trans_eq
        (mul_div_cancel₀ c hM'p.ne')
    nlinarith [norm_nonneg y]
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hf : ContinuousOn (fun s ↦ s * G s) (Icc (0 : ℝ) (‖x‖ + 1)) :=
      (continuousOn_id.mul hG).mono fun _ hs ↦ hs.1
    have hprim : HasDerivAt (fun r ↦ -∫ s in (0 : ℝ)..r, s * G s) (-(‖x‖ * G ‖x‖)) ‖x‖ :=
      ((hasDerivWithinAt_primitive_Icc (by linarith) hf ⟨le_rfl, by linarith⟩
        ‖x‖ ⟨hr.le, by linarith⟩).hasDerivAt (Icc_mem_nhds hr (by linarith))).neg
    refine (hprim.comp_hasFDerivAt x (TauCeti.hasFDerivAt_norm_of_ne hx)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, innerSL_apply_apply, radialField_apply, inner_neg_left, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul]
    have hne : ‖x‖ ≠ 0 := hr.ne'
    field_simp [hne]

/-- Full-space cold-plasma PDE bridge: any radial solution on `S × (0, ∞)` with `F(t, ·)`, `G(t, ·)`
continuous at `0` yields a classical solution of `IsColdPlasmaSol` on `S × Set.univ`. -/
theorem isColdPlasmaSol_radialField_univ {d : ℕ} {ν : ℝ} {F G F_r G_r : ℝ → ℝ → ℝ} {S : Set ℝ}
    (hF₀ : ∀ t ∈ S, ContinuousAt (F t) 0) (hG₀ : ∀ t ∈ S, ContinuousAt (G t) 0)
    (hsol : IsRadialColdPlasmaSol d ν F G F_r G_r S (Ioi 0)) :
    IsColdPlasmaSol ν (fun t ↦ radialField (d := d) (F t))
      (fun t ↦ radialField (d := d) (G t)) S Set.univ := by
  have hne := isColdPlasmaSol_radialField_of_ne (d := d) (R := Ioi 0)
    (fun x hx ↦ norm_pos_iff.mpr hx) hsol
  refine ⟨fun t ht x _ ↦ ?_, fun t ht x _ ↦ ?_, fun t ht x _ ↦ ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨(hasFDerivAt_radialField_zero (d := d) (hF₀ t ht)).differentiableAt,
        (hasFDerivAt_radialField_zero (d := d) (hG₀ t ht)).differentiableAt⟩
    · exact hne.1 t ht x hx
  · rcases eq_or_ne x 0 with rfl | hx
    · simpa [radialField_zero, (hasFDerivAt_radialField_zero (d := d) (hF₀ t ht)).fderiv] using
        hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin d))
    · exact hne.2.1 t ht x hx
  · rcases eq_or_ne x 0 with rfl | hx
    · simpa [radialField_zero, euclidDiv_radialField_zero (d := d) (hG₀ t ht)] using
        hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin d))
    · exact hne.2.2 t ht x hx

/-- Full-space Euler–Poisson PDE bridge: any radial cold-plasma solution on an open time set
`S_open ⊇ S` with `G` jointly `C²` on `S_open × (0, ∞)` and regular boundary behaviour at `r = 0`
gives a classical solution `(n, V, Φ, ∇Φ) = (1 - div E, V, radialPotential G, -E)` of
`IsEulerPoissonSol` on `S × Set.univ`. -/
theorem isRadialColdPlasmaSol_to_isEulerPoissonSol {d : ℕ} {ν : ℝ}
    {F G F_r G_r : ℝ → ℝ → ℝ} {S S_open : Set ℝ}
    (hS_sub : S ⊆ S_open) (hS_open : IsOpen S_open)
    (hG_c2 : ContDiffOn ℝ 2 (Function.uncurry G) (S_open ×ˢ Ioi 0))
    (hF0 : ∀ t ∈ S_open, ContinuousWithinAt (F t) (Ici 0) 0)
    (hG0 : ∀ t ∈ S_open, ContinuousWithinAt (G t) (Ici 0) 0 ∧
      HasDerivAt (fun τ ↦ G τ 0) (F t 0 - (d : ℝ) * F t 0 * G t 0) t)
    (hGr0 : ∀ t ∈ S_open, Tendsto (fun r ↦ r * G_r t r) (𝓝[Ici 0] 0) (𝓝 0))
    (hsol : IsRadialColdPlasmaSol d ν F G F_r G_r S_open (Ioi 0)) :
    IsEulerPoissonSol ν
      (fun t x ↦ 1 - euclidDiv (radialField (d := d) (G t)) x)
      (fun t ↦ radialField (d := d) (F t))
      (fun t ↦ radialPotential (d := d) (G t))
      (fun t x ↦ -radialField (d := d) (G t) x)
      S Set.univ := by
  let N : ℝ → ℝ → ℝ := fun t r ↦ 1 - (d : ℝ) * G t r - r * G_r t r
  have hn_eq : ∀ t ∈ S_open, ∀ x : EuclideanSpace ℝ (Fin d),
      1 - euclidDiv (radialField (d := d) (G t)) x = N t ‖x‖ := fun t ht x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [euclidDiv_radialField_zero_of_cwa (hG0 t ht).1]; simp [N]
    · rw [euclidDiv_radialField_of_ne hx (hsol.2 t ht ‖x‖ (norm_pos_iff.mpr hx)).1]
      dsimp only [N]; ring
  have hflux_eq : ∀ t ∈ S_open,
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        (1 - euclidDiv (radialField (d := d) (G t)) y) • radialField (d := d) (F t) y) =
      radialField (d := d) (fun r ↦ N t r * F t r) := fun t ht ↦ by
    ext y; rw [hn_eq t ht y, radialField_apply, radialField_apply, smul_smul]
  have hcont_diff : ∀ t ∈ S, ∀ x : EuclideanSpace ℝ (Fin d),
      DifferentiableAt ℝ (fun y ↦ (1 - euclidDiv (radialField (d := d) (G t)) y) •
        radialField (d := d) (F t) y) x ∧
      HasDerivAt (fun τ ↦ 1 - euclidDiv (radialField (d := d) (G τ)) x)
        (-euclidDiv (fun y ↦ (1 - euclidDiv (radialField (d := d) (G t)) y) •
          radialField (d := d) (F t) y) x) t := fun t ht x ↦ by
    have ht_open : t ∈ S_open := hS_sub ht
    rw [hflux_eq t ht_open]
    rcases eq_or_ne x 0 with rfl | hx
    · have hev : (fun τ ↦ 1 - euclidDiv (radialField (d := d) (G τ)) 0) =ᶠ[𝓝 t]
          fun τ ↦ 1 - (d : ℝ) * G τ 0 :=
        eventually_nhds_iff.mpr ⟨S_open, fun τ hτ ↦ by
          dsimp only; rw [hn_eq τ hτ 0]; simp [N], hS_open, ht_open⟩
      have hd0 : HasDerivAt (fun τ ↦ 1 - (d : ℝ) * G τ 0)
          (-(d : ℝ) * (F t 0 - (d : ℝ) * F t 0 * G t 0)) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub ((hG0 t ht_open).2.const_mul (d : ℝ))).congr_deriv
          (by ring)
      have hN_cwa : ContinuousWithinAt (fun r ↦ N t r * F t r) (Ici 0) 0 := by
        have hN0 : ContinuousWithinAt (N t) (Ici 0) 0 := by
          simpa [ContinuousWithinAt, N] using
            (tendsto_const_nhds.sub ((hG0 t ht_open).1.tendsto.const_mul (d : ℝ))).sub
              (hGr0 t ht_open)
        exact hN0.mul (hF0 t ht_open)
      refine ⟨(hasFDerivAt_radialField_zero_of_cwa (d := d) hN_cwa).differentiableAt, ?_⟩
      rw [euclidDiv_radialField_zero_of_cwa hN_cwa]
      refine (hd0.congr_of_eventuallyEq hev).congr_deriv ?_
      simp only [N, zero_mul, sub_zero]; ring
    · set r := ‖x‖; have hr : 0 < r := norm_pos_iff.mpr hx
      have hopen : IsOpen (S_open ×ˢ Ioi (0 : ℝ)) := hS_open.prod isOpen_Ioi
      have hmem : (t, r) ∈ S_open ×ˢ Ioi (0 : ℝ) := ⟨ht_open, hr⟩
      have hGc2_at : ContDiffAt ℝ 2 (Function.uncurry G) (t, r) :=
        hG_c2.contDiffAt (hopen.mem_nhds hmem)
      have hsymm : IsSymmSndFDerivAt ℝ (Function.uncurry G) (t, r) :=
        hGc2_at.isSymmSndFDerivAt (by simp)
      have hfg_fd : HasFDerivAt (fderiv ℝ (Function.uncurry G))
          (fderiv ℝ (fderiv ℝ (Function.uncurry G)) (t, r)) (t, r) :=
        ((hGc2_at.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiableAt
          (by decide)).hasFDerivAt
      have hGr_ev : ∀ᶠ p in 𝓝 (t, r), fderiv ℝ (Function.uncurry G) p (0, 1) = G_r p.1 p.2 :=
        eventually_nhds_iff.mpr ⟨S_open ×ˢ Ioi 0, fun p hp ↦
          (hasDerivAt_uncurry_snd ((hG_c2.contDiffAt (hopen.mem_nhds hp)).differentiableAt
            (by decide)).hasFDerivAt).unique (hsol.2 p.1 hp.1 p.2 hp.2).1, hopen, hmem⟩
      have hGt_ev : ∀ᶠ p in 𝓝 (t, r),
          fderiv ℝ (Function.uncurry G) p (1, 0) =
            -F p.1 p.2 * p.2 * G_r p.1 p.2 + F p.1 p.2 - (d : ℝ) * F p.1 p.2 * G p.1 p.2 :=
        eventually_nhds_iff.mpr ⟨S_open ×ˢ Ioi 0, fun p hp ↦
          (hasDerivAt_uncurry_fst ((hG_c2.contDiffAt (hopen.mem_nhds hp)).differentiableAt
            (by decide)).hasFDerivAt).unique (hsol.2 p.1 hp.1 p.2 hp.2).2, hopen, hmem⟩
      have hGr_t : HasDerivAt (fun τ ↦ G_r τ r)
          (fderiv ℝ (fderiv ℝ (Function.uncurry G)) (t, r) (1, 0) (0, 1)) t := by
        have h1 := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), 1)).hasFDerivAt.comp_hasDerivAt t
          (hfg_fd.comp_hasDerivAt t (hasDerivAt_prodMk (hasDerivAt_id t) (hasDerivAt_const t r)))
        simpa [Function.comp_def] using h1.congr_of_eventuallyEq
          (((continuous_id.prodMk continuous_const).continuousAt.eventually hGr_ev).mono
            fun _ h ↦ h.symm)
      have hGr_r : HasDerivAt (G_r t)
          (fderiv ℝ (fderiv ℝ (Function.uncurry G)) (t, r) (0, 1) (0, 1)) r := by
        have h1 := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), 1)).hasFDerivAt.comp_hasDerivAt r
          (hfg_fd.comp_hasDerivAt r (hasDerivAt_prodMk (hasDerivAt_const r t) (hasDerivAt_id r)))
        simpa [Function.comp_def] using h1.congr_of_eventuallyEq
          (((continuous_const.prodMk continuous_id).continuousAt.eventually hGr_ev).mono
            fun _ h ↦ h.symm)
      set G_rr := fderiv ℝ (fderiv ℝ (Function.uncurry G)) (t, r) (0, 1) (0, 1)
      have hGt_r1 : HasDerivAt
          (fun ρ ↦ -F t ρ * ρ * G_r t ρ + F t ρ - (d : ℝ) * F t ρ * G t ρ)
          (fderiv ℝ (fderiv ℝ (Function.uncurry G)) (t, r) (0, 1) (1, 0)) r := by
        have h1 := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), 0)).hasFDerivAt.comp_hasDerivAt r
          (hfg_fd.comp_hasDerivAt r (hasDerivAt_prodMk (hasDerivAt_const r t) (hasDerivAt_id r)))
        simpa [Function.comp_def] using h1.congr_of_eventuallyEq
          (((continuous_const.prodMk continuous_id).continuousAt.eventually hGt_ev).mono
            fun _ h ↦ h.symm)
      have hFr := (hsol.1 t ht_open r hr).1; have hGr := (hsol.2 t ht_open r hr).1
      have hGt_r2 : HasDerivAt
          (fun ρ ↦ -F t ρ * ρ * G_r t ρ + F t ρ - (d : ℝ) * F t ρ * G t ρ)
          (-(F_r t r * r * G_r t r + F t r * G_r t r + F t r * r * G_rr) + F_r t r -
            (d : ℝ) * (F_r t r * G t r + F t r * G_r t r)) r :=
        ((((hFr.neg.mul (hasDerivAt_id r)).mul hGr_r).add hFr).sub
          ((hFr.const_mul (d : ℝ)).mul hGr)).congr_deriv (by simp; ring)
      have hmixed : fderiv ℝ (fderiv ℝ (Function.uncurry G)) (t, r) (1, 0) (0, 1) =
          -(F_r t r * r * G_r t r + F t r * G_r t r + F t r * r * G_rr) + F_r t r -
            (d : ℝ) * (F_r t r * G t r + F t r * G_r t r) := by
        rw [hsymm.eq (1, 0) (0, 1)]; exact hGt_r1.unique hGt_r2
      have hNr : HasDerivAt (N t) (-((d : ℝ) + 1) * G_r t r - r * G_rr) r :=
        (((hasDerivAt_const r (1 : ℝ)).sub (hGr.const_mul (d : ℝ))).sub
          ((hasDerivAt_id r).mul hGr_r)).congr_deriv (by simp; ring)
      refine ⟨(hasFDerivAt_radialField_of_ne hx (hNr.fun_mul hFr)).differentiableAt, ?_⟩
      rw [euclidDiv_radialField_of_ne hx (hNr.fun_mul hFr)]
      have hev_n : (fun τ ↦ 1 - euclidDiv (radialField (d := d) (G τ)) x) =ᶠ[𝓝 t]
          fun τ ↦ N τ r :=
        eventually_nhds_iff.mpr ⟨S_open, fun τ hτ ↦ hn_eq τ hτ x, hS_open, ht_open⟩
      have hNt : HasDerivAt (fun τ ↦ N τ r)
          (-(d : ℝ) * (-F t r * r * G_r t r + F t r - (d : ℝ) * F t r * G t r) -
            r * fderiv ℝ (fderiv ℝ (Function.uncurry G)) (t, r) (1, 0) (0, 1)) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub ((hsol.2 t ht_open r hr).2.const_mul (d : ℝ))).sub
          (hGr_t.const_mul r)).congr_deriv (by ring)
      refine (hNt.congr_of_eventuallyEq hev_n).congr_deriv ?_
      rw [hmixed]; simp only [N, r]; ring
  refine ⟨fun t ht x _ ↦ ?_, fun t ht x _ ↦ (hcont_diff t ht x).2,
    fun t ht x _ ↦ ?_, fun t _ x _ ↦ ?_⟩
  · have ht_open : t ∈ S_open := hS_sub ht
    have hGc : ContinuousOn (G t) (Ici 0) := fun r hr ↦ by
      rcases eq_or_lt_of_le hr with rfl | hpos
      · exact (hG0 t ht_open).1
      · exact (hsol.2 t ht_open r hpos).1.continuousAt.continuousWithinAt
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨hasFDerivAt_radialPotential hGc 0,
        (hasFDerivAt_radialField_zero_of_cwa (hF0 t ht_open)).differentiableAt,
        (hasFDerivAt_radialField_zero_of_cwa (hG0 t ht_open).1).differentiableAt.neg,
        (hcont_diff t ht 0).1⟩
    · exact ⟨hasFDerivAt_radialPotential hGc x,
        (hasFDerivAt_radialField_of_ne hx
          (hsol.1 t ht_open ‖x‖ (norm_pos_iff.mpr hx)).1).differentiableAt,
        (hasFDerivAt_radialField_of_ne hx
          (hsol.2 t ht_open ‖x‖ (norm_pos_iff.mpr hx)).1).differentiableAt.neg,
        (hcont_diff t ht x).1⟩
  · have ht_open : t ∈ S_open := hS_sub ht
    rcases eq_or_ne x 0 with rfl | hx
    · simpa [radialField_zero, (hasFDerivAt_radialField_zero_of_cwa (d :=
      d) (hF0 t ht_open)).fderiv]
        using hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin d))
    · exact (isColdPlasmaSol_radialField_of_ne (d := d) (R := Ioi 0)
        (fun y hy ↦ norm_pos_iff.mpr hy) hsol).2.1 t ht_open x hx
  · dsimp only
    rw [show (fun x ↦ -radialField (d := d) (G t) x) = -(radialField (d := d) (G t)) from rfl,
      euclidDiv_def, euclidDiv_def, fderiv_neg, ContinuousLinearMap.toLinearMap_neg, map_neg]
    ring

end FullSpaceBridges

/-! ### 2. Forward PDE-to-Characteristic Bridge & Blowup Non-Existence -/

section ForwardBridgeAndBlowup

/-- Any jointly differentiable radial cold-plasma solution restricts along a characteristic curve
`r' = F(t, r) r` (`r > 0`) to a solution of the characteristic ODE system `\eqref{FG4}`. -/
theorem isRadialColdPlasmaSol_to_characteristicFG {d : ℕ} {ν : ℝ}
    {F G F_r G_r : ℝ → ℝ → ℝ} {S J : Set ℝ} {r : ℝ → ℝ} (hJS : J ⊆ S)
    (hF_diff : ∀ t ∈ J, DifferentiableAt ℝ (Function.uncurry F) (t, r t))
    (hG_diff : ∀ t ∈ J, DifferentiableAt ℝ (Function.uncurry G) (t, r t))
    (hsol : IsRadialColdPlasmaSol d ν F G F_r G_r S (Ioi 0))
    (hr_pos : ∀ t ∈ J, 0 < r t)
    (hr_deriv : ∀ t ∈ J, HasDerivWithinAt r (F t (r t) * r t) J t) :
    IsCharacteristicFG d ν (fun t ↦ F t (r t)) (fun t ↦ G t (r t)) J := fun t ht ↦ by
  have hFs := hsol.1 t (hJS ht) (r t) (hr_pos t ht)
  have hGs := hsol.2 t (hJS ht) (r t) (hr_pos t ht)
  exact ⟨(hasDerivWithinAt_uncurry_comp (hF_diff t ht).hasFDerivAt hFs.2 hFs.1 rfl
      (hr_deriv t ht)).congr_deriv (by ring),
    (hasDerivWithinAt_uncurry_comp (hG_diff t ht).hasFDerivAt hGs.2 hGs.1 rfl
      (hr_deriv t ht)).congr_deriv (by ring)⟩

/-- Gronwall uniqueness along a known characteristic curve: any `C¹` radial cold-plasma PDE
solution agrees with a characteristic ODE solution `(Fc, Gc)` along `ρ(t) = r₀ exp(∫₀ᵗ Fc)` on
`[0, T]`. -/
theorem radialColdPlasmaSol_eq_along_characteristic {d : ℕ} {ν T r₀ : ℝ}
    (hT : 0 ≤ T) (hr₀ : 0 < r₀) {F G F_r G_r : ℝ → ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hTU : Icc 0 T ⊆ U)
    (hF_c1 : ContDiffOn ℝ 1 (Function.uncurry F) (U ×ˢ Ioi 0))
    (hG_c1 : ContDiffOn ℝ 1 (Function.uncurry G) (U ×ˢ Ioi 0))
    (hsol : IsRadialColdPlasmaSol d ν F G F_r G_r (Icc 0 T) (Ioi 0))
    {Fc Gc : ℝ → ℝ} (hFG : IsCharacteristicFG d ν Fc Gc (Icc 0 T))
    (hF0 : F 0 r₀ = Fc 0) (hG0 : G 0 r₀ = Gc 0) :
    let ρ : ℝ → ℝ := fun t ↦ r₀ * Real.exp (∫ τ in (0 : ℝ)..t, Fc τ)
    ∀ t ∈ Icc 0 T, F t (ρ t) = Fc t ∧ G t (ρ t) = Gc t := by
  intro ρ
  have hFc_cont : ContinuousOn Fc (Icc 0 T) := fun t ht ↦ (hFG t ht).1.continuousWithinAt
  have hintF := hasDerivWithinAt_primitive_Icc hT hFc_cont ⟨le_rfl, hT⟩
  have hρ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt ρ (Fc t * ρ t) (Icc 0 T) t := fun t ht ↦
    ((hintF t ht).exp.const_mul r₀).congr_deriv (by simp [ρ]; ring)
  have hρ_pos : ∀ t ∈ Icc 0 T, 0 < ρ t := fun t _ ↦ mul_pos hr₀ (Real.exp_pos _)
  have hρ_cont : ContinuousOn ρ (Icc 0 T) := fun t ht ↦ (hρ_deriv t ht).continuousWithinAt
  have hopen : IsOpen (U ×ˢ Ioi (0 : ℝ)) := hU.prod isOpen_Ioi
  have hmem : ∀ t ∈ Icc 0 T, (t, ρ t) ∈ U ×ˢ Ioi (0 : ℝ) := fun t ht ↦ ⟨hTU ht, hρ_pos t ht⟩
  have hpair_cont : ContinuousOn (fun t ↦ (t, ρ t)) (Icc 0 T) := continuousOn_id.prodMk hρ_cont
  have hFr_cont : ContinuousOn (fun t ↦ F_r t (ρ t)) (Icc 0 T) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), 1)).continuous.comp_continuousOn
      ((hF_c1.continuousOn_fderiv_of_isOpen hopen le_rfl).comp hpair_cont hmem)).congr fun t ht ↦
      ((hsol.1 t ht (ρ t) (hρ_pos t ht)).1).unique (hasDerivAt_uncurry_snd
        ((hF_c1.contDiffAt (hopen.mem_nhds (hmem t ht))).differentiableAt (by decide)).hasFDerivAt)
  have hGr_cont : ContinuousOn (fun t ↦ G_r t (ρ t)) (Icc 0 T) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), 1)).continuous.comp_continuousOn
      ((hG_c1.continuousOn_fderiv_of_isOpen hopen le_rfl).comp hpair_cont hmem)).congr fun t ht ↦
      ((hsol.2 t ht (ρ t) (hρ_pos t ht)).1).unique (hasDerivAt_uncurry_snd
        ((hG_c1.contDiffAt (hopen.mem_nhds (hmem t ht))).differentiableAt (by decide)).hasFDerivAt)
  let a₁₁ : ℝ → ℝ := fun t ↦ -ρ t * F_r t (ρ t) - (F t (ρ t) + Fc t) - ν
  let a₂₁ : ℝ → ℝ := fun t ↦ -ρ t * G_r t (ρ t) + 1 - (d : ℝ) * G t (ρ t)
  let a₂₂ : ℝ → ℝ := fun t ↦ -(d : ℝ) * Fc t
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((hρ_cont.neg.mul hFr_cont).sub
      ((hF_c1.continuousOn.comp hpair_cont hmem).add hFc_cont)).sub continuousOn_const :
      ContinuousOn a₁₁ (Icc 0 T))
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((hρ_cont.neg.mul hGr_cont).add continuousOn_const).sub
      (continuousOn_const.mul (hG_c1.continuousOn.comp hpair_cont hmem)) :
      ContinuousOn a₂₁ (Icc 0 T))
  obtain ⟨C₃, hC₃⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_const.mul hFc_cont : ContinuousOn a₂₂ (Icc 0 T))
  set K : ℝ := max (max C₁ 0 + 1) (max C₂ 0 + max C₃ 0)
  let δ : ℝ → ℝ × ℝ := fun t ↦ (F t (ρ t) - Fc t, G t (ρ t) - Gc t)
  let δ' : ℝ → ℝ × ℝ := fun t ↦ (a₁₁ t * (δ t).1 - (δ t).2, a₂₁ t * (δ t).1 + a₂₂ t * (δ t).2)
  have hδ_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt δ (δ' t) (Icc 0 T) t := fun t ht ↦ by
    have hFdiff := (hF_c1.contDiffAt (hopen.mem_nhds (hmem t ht))).differentiableAt (by decide)
    have hGdiff := (hG_c1.contDiffAt (hopen.mem_nhds (hmem t ht))).differentiableAt (by decide)
    have hFs := hsol.1 t ht (ρ t) (hρ_pos t ht); have hGs := hsol.2 t ht (ρ t) (hρ_pos t ht)
    exact hasDerivWithinAt_prodMk
      (((hasDerivWithinAt_uncurry_comp hFdiff.hasFDerivAt hFs.2 hFs.1 rfl
        (hρ_deriv t ht)).sub (hFG t ht).1).congr_deriv (by simp only [δ, a₁₁]; ring))
      (((hasDerivWithinAt_uncurry_comp hGdiff.hasFDerivAt hGs.2 hGs.1 rfl
        (hρ_deriv t ht)).sub (hFG t ht).2).congr_deriv (by simp only [δ, a₂₁, a₂₂]; ring))
  have hδ_bound : ∀ t ∈ Icc 0 T, ‖δ' t‖ ≤ K * ‖δ t‖ := fun t ht ↦ by
    have h1 : |(δ t).1| ≤ ‖δ t‖ := le_max_left _ _
    have h2 : |(δ t).2| ≤ ‖δ t‖ := le_max_right _ _
    have hδnn : 0 ≤ ‖δ t‖ := norm_nonneg (δ t)
    have hb1 : |a₁₁ t| ≤ max C₁ 0 := (hC₁ t ht).trans (le_max_left _ _)
    have hb2 : |a₂₁ t| ≤ max C₂ 0 := (hC₂ t ht).trans (le_max_left _ _)
    have hb3 : |a₂₂ t| ≤ max C₃ 0 := (hC₃ t ht).trans (le_max_left _ _)
    rw [Prod.norm_def (δ' t)]; simp only [Real.norm_eq_abs]
    refine max_le ?_ ?_
    · have htri := abs_sub (a₁₁ t * (δ t).1) (δ t).2; rw [abs_mul] at htri
      have hm := mul_le_mul hb1 h1 (abs_nonneg _) (le_max_right _ _)
      have hK1 : max C₁ 0 + 1 ≤ K := le_max_left _ _; nlinarith
    · have htri := abs_add_le (a₂₁ t * (δ t).1) (a₂₂ t * (δ t).2); rw [abs_mul, abs_mul] at htri
      have hm1 := mul_le_mul hb2 h1 (abs_nonneg _) (le_max_right _ _)
      have hm2 := mul_le_mul hb3 h2 (abs_nonneg _) (le_max_right _ _)
      have hK2 : max C₂ 0 + max C₃ 0 ≤ K := le_max_right _ _; nlinarith
  intro t ht
  have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
    hδ_deriv hδ_bound ⟨le_rfl, hT⟩
    (by simp [δ, ρ, intervalIntegral.integral_same, hF0, hG0]) t ht
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst hzero), sub_eq_zero.mp (congrArg Prod.snd hzero)⟩

/-- Blowup non-existence for the perturbed divergence Riccati ODE `\eqref{uv}`: if the Radon
linearization scalar `Q` vanishes at `t_blow > 0`, then no solution `(u, v)` exists on
`[0, t_blow]`, and any solution on `[0, t_blow)` is unbounded below (`u → -∞`). -/
theorem not_exists_isPerturbedDivODE_of_Q_eq_zero {d : ℕ} {ν t_blow u₀ v₀ : ℝ}
    (ht_blow : 0 < t_blow) {F G : ℝ → ℝ}
    (hFG : IsCharacteristicFG d ν F G (Icc 0 t_blow))
    {Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ} {P : ℝ → Matrix (Fin 2) (Fin 1) ℝ}
    (hQP : Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
      (fun _ ↦ 0) (plasmaRiccatiM22 d ν F G) Q P (Icc 0 t_blow))
    (hQ0 : Q 0 = 1) (hP0 : P 0 = uvMatrix (fun _ ↦ u₀) (fun _ ↦ v₀) 0)
    (hQ_zero : Q t_blow 0 0 = 0) :
    (¬ ∃ u v : ℝ → ℝ, IsPerturbedDivODE d ν F G u v (Icc 0 t_blow) ∧ u 0 = u₀ ∧ v 0 = v₀) ∧
    (∀ u v : ℝ → ℝ, IsPerturbedDivODE d ν F G u v (Ico 0 t_blow) → u 0 = u₀ → v 0 = v₀ →
      ¬ BddBelow (u '' Ico 0 t_blow)) := by
  have hQ_eq_exp : ∀ {J : Set ℝ} (_hJ : J.OrdConnected) (_h0J : (0 : ℝ) ∈ J)
      (_hJsub : J ⊆ Icc 0 t_blow) {u v : ℝ → ℝ}
      (_huv : IsPerturbedDivODE d ν F G u v J) (_hu0 : u 0 = u₀) (_hv0 : v 0 = v₀)
      (_hintu : ∀ t ∈ J, HasDerivWithinAt (fun x ↦ ∫ τ in (0 : ℝ)..x, u τ) (u t) J t),
      ∀ t ∈ J, Q t 0 0 = Real.exp (∫ τ in (0 : ℝ)..t, u τ) := by
    intro J hJ h0J hJsub u v huv hu0 hv0 hintu
    let q : ℝ → ℝ := fun t ↦ Real.exp (∫ τ in (0 : ℝ)..t, u τ)
    let Qaux : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ Matrix.of fun _ _ ↦ q t
    let Paux : ℝ → Matrix (Fin 2) (Fin 1) ℝ := uvMatrix (fun t ↦ q t * u t) (fun t ↦ q t * v t)
    have hq_deriv : ∀ t ∈ J, HasDerivWithinAt q (q t * u t) J t := fun t ht ↦
      (hintu t ht).exp.congr_deriv (by ring)
    have hQaux : Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
        (fun _ ↦ 0) (plasmaRiccatiM22 d ν F G) Qaux Paux J := by
      rw [Matrix.isBlockLinearSolOn_iff]; intro t ht
      refine ⟨Matrix.hasDerivWithinAt_iff_entry.2 fun i j ↦ ?_,
        Matrix.hasDerivWithinAt_iff_entry.2 fun i j ↦ ?_⟩
      · fin_cases i; fin_cases j
        exact (hq_deriv t ht).congr_deriv (by simp [Paux, Matrix.mul_apply])
      · fin_cases i <;> fin_cases j
        · exact ((hq_deriv t ht).mul (huv t ht).1).congr_deriv
            (by simp [Paux, Matrix.mul_apply, Fin.sum_univ_two]; ring)
        · exact ((hq_deriv t ht).mul (huv t ht).2).congr_deriv
            (by simp [Paux, Matrix.mul_apply, Fin.sum_univ_two]; ring)
    have hQ0' : Qaux 0 = Q 0 := by
      rw [hQ0]; ext i j; fin_cases i; fin_cases j; simp [Qaux, q, intervalIntegral.integral_same]
    have hP0' : Paux 0 = P 0 := by
      rw [hP0]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Paux, q, intervalIntegral.integral_same, hu0, hv0]
    have huniq := blockLinear_unique_on_ordConnected hJ h0J
      (fun t ht ↦ ((hFG t (hJsub ht)).1.mono hJsub).continuousWithinAt)
      (fun t ht ↦ ((hFG t (hJsub ht)).2.mono hJsub).continuousWithinAt)
      (isBlockLinearSolOn_mono hJsub hQP) hQaux hQ0'.symm hP0'.symm
    intro t ht; rw [(huniq t ht).1]; simp [Qaux, q]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, v, huv, hu0, hv0⟩
    have hintu := hasDerivWithinAt_primitive_Icc ht_blow.le
      (fun t ht ↦ (huv t ht).1.continuousWithinAt) ⟨le_rfl, ht_blow.le⟩
    have hval := hQ_eq_exp ordConnected_Icc ⟨le_rfl, ht_blow.le⟩ Subset.rfl huv hu0 hv0 hintu
      t_blow ⟨ht_blow.le, le_rfl⟩
    exact absurd (hQ_zero.symm.trans hval) (Real.exp_pos _).ne
  · intro u v huv hu0 hv0 ⟨m, hm⟩
    have hintu : ∀ t ∈ Ico 0 t_blow,
        HasDerivWithinAt (fun x ↦ ∫ τ in (0 : ℝ)..x, u τ) (u t) (Ico 0 t_blow) t := fun t ht ↦ by
      set b := (t + t_blow) / 2
      have htb : t < b := by dsimp only [b]; linarith [ht.2]
      have hbt : b < t_blow := by dsimp only [b]; linarith [ht.2]
      have hsub : Icc 0 b ⊆ Ico 0 t_blow := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hbt⟩
      have hd := hasDerivWithinAt_primitive_Icc (by linarith [ht.1])
        (fun s hs ↦ ((huv s (hsub hs)).1.mono hsub).continuousWithinAt)
        ⟨le_rfl, by linarith [ht.1]⟩ t ⟨ht.1, htb.le⟩
      exact hd.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨Iio b, isOpen_Iio, htb, fun x hx ↦ ⟨hx.2.1, hx.1.le⟩⟩)
    have hQexp := hQ_eq_exp ordConnected_Ico ⟨le_rfl, ht_blow⟩ Ico_subset_Icc_self
      huv hu0 hv0 hintu
    have hle : ∀ t ∈ Ico 0 t_blow, Real.exp (m * t) ≤ Q t 0 0 := fun t ht ↦ by
      rw [hQexp t ht]; refine Real.exp_le_exp.mpr ?_
      have hsub : Icc 0 t ⊆ Ico 0 t_blow := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hu_c : ContinuousOn u (Icc 0 t) :=
        fun s hs ↦ ((huv s (hsub hs)).1.mono hsub).continuousWithinAt
      have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.1
        intervalIntegrable_const (hu_c.intervalIntegrable_of_Icc ht.1)
        fun s hs ↦ hm ⟨s, hsub hs, rfl⟩
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t m] using hmono
    have hne : NeBot (𝓝[Ico 0 t_blow] t_blow) := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ico ht_blow.ne]; exact right_mem_Icc.mpr ht_blow.le)
    have hQ_lim : Tendsto (fun t ↦ Q t 0 0) (𝓝[Ico 0 t_blow] t_blow) (𝓝 (Q t_blow 0 0)) := by
      have hd := Matrix.hasDerivWithinAt_iff_entry.mp
        ((Matrix.isBlockLinearSolOn_iff.mp hQP) t_blow ⟨ht_blow.le, le_rfl⟩).1 0 0
      exact hd.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono t_blow Ico_subset_Icc_self)
    have hexp_lim : Tendsto (fun t ↦ Real.exp (m * t)) (𝓝[Ico 0 t_blow] t_blow)
        (𝓝 (Real.exp (m * t_blow))) :=
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hfinal := le_of_tendsto_of_tendsto hexp_lim hQ_lim
      (eventually_nhdsWithin_of_forall fun t ht ↦ hle t ht)
    rw [hQ_zero] at hfinal; exact not_lt_of_ge hfinal (Real.exp_pos _)

/-- Blowup non-existence for radial cold-plasma PDE solutions: if `Q(t_blow) = 0` along the
characteristic starting at `r_* > 0`, then no jointly `C¹` radial PDE solution `(F, G)` with
initial data `(F₀, G₀)` can exist on `[0, t_blow] × (0, ∞)`. -/
theorem not_exists_radialColdPlasmaSol_of_Q_eq_zero {d : ℕ} {ν t_blow r_star F₀' G₀' : ℝ}
    (ht_blow : 0 < t_blow) (hr_star : 0 < r_star) {F₀ G₀ Fc Gc : ℝ → ℝ}
    (hF₀ : HasDerivAt F₀ F₀' r_star) (hG₀ : HasDerivAt G₀ G₀' r_star)
    (hFG : IsCharacteristicFG d ν Fc Gc (Icc 0 t_blow))
    (hFc0 : Fc 0 = F₀ r_star) (hGc0 : Gc 0 = G₀ r_star)
    {Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ} {P : ℝ → Matrix (Fin 2) (Fin 1) ℝ}
    (hQP : Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
      (fun _ ↦ 0) (plasmaRiccatiM22 d ν Fc Gc) Q P (Icc 0 t_blow))
    (hQ0 : Q 0 = 1)
    (hP0 : P 0 = uvMatrix (fun _ ↦ r_star * F₀') (fun _ ↦ r_star * G₀') 0)
    (hQ_zero : Q t_blow 0 0 = 0) :
    ¬ ∃ (F G F_r G_r : ℝ → ℝ → ℝ) (U : Set ℝ),
        IsOpen U ∧ Icc 0 t_blow ⊆ U ∧
        ContDiffOn ℝ 1 (Function.uncurry F) (U ×ˢ Ioi 0) ∧
        ContDiffOn ℝ 1 (Function.uncurry G) (U ×ˢ Ioi 0) ∧
        IsRadialColdPlasmaSol d ν F G F_r G_r (Icc 0 t_blow) (Ioi 0) ∧
        (∀ r ∈ Ioi (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r) := by
  rintro ⟨F, G, F_r, G_r, U, hU, hTU, hF_c1, hG_c1, hsol, hinit⟩
  have hFc_c : ContinuousOn Fc (Icc 0 t_blow) := fun t ht ↦ (hFG t ht).1.continuousWithinAt
  have hGc_c : ContinuousOn Gc (Icc 0 t_blow) := fun t ht ↦ (hFG t ht).2.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hFc_c.pow 2).add (hGc_c.pow 2))
  set R : ℝ := Real.sqrt (max M 0) + 1
  have hR : 0 < R := by linarith [Real.sqrt_nonneg (max M 0)]
  have hR_lt : ∀ t ∈ Icc 0 t_blow, Fc t ^ 2 + Gc t ^ 2 < R ^ 2 := fun t ht ↦ by
    have h1 : Fc t ^ 2 + Gc t ^ 2 ≤ max M 0 := by
      have hb := hM t ht
      change |Fc t ^ 2 + Gc t ^ 2| ≤ M at hb
      rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hb
      exact hb.trans (le_max_left _ _)
    have hsq : Real.sqrt (max M 0) ^ 2 = max M 0 := Real.sq_sqrt (le_max_right _ _)
    dsimp only [R]; nlinarith [Real.sqrt_nonneg (max M 0)]
  have hflow_star := isCharacteristicFG_eq_smoothPlasmaFlow hR ordConnected_Icc
    ⟨le_rfl, ht_blow.le⟩ hFG (fun t ht ↦ (hR_lt t ht).le)
  have hstar_ball : ∀ t ∈ Icc 0 t_blow,
      (charState d ν R hR F₀ G₀ t r_star).1 ^ 2 +
        (charState d ν R hR F₀ G₀ t r_star).2.1 ^ 2 < R ^ 2 := fun t ht ↦ by
    have ⟨h1, h2⟩ := hflow_star t ht
    rw [charState_apply, ← hFc0, ← hGc0, ← h1, ← h2]; exact hR_lt t ht
  have htube : ∃ V ∈ 𝓝 r_star, V ⊆ Ioi (0 : ℝ) ∧ ∀ r₀ ∈ V, ∀ t ∈ Icc 0 t_blow,
      (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 +
        (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 < R ^ 2 := by
    let Φ : ℝ × ℝ → ℝ := fun p ↦
      (charState d ν R hR F₀ G₀ p.1 p.2).1 ^ 2 + (charState d ν R hR F₀ G₀ p.1 p.2).2.1 ^ 2
    have hΦ_cont : ∀ t ∈ Icc 0 t_blow, ContinuousAt Φ (t, r_star) := fun t _ ↦ by
      have harg : ContinuousAt (fun p : ℝ × ℝ ↦ ((F₀ p.2, G₀ p.2, (0 : ℝ)), p.1)) (t, r_star) :=
        (((hF₀.continuousAt.comp continuous_snd.continuousAt).prodMk
          ((hG₀.continuousAt.comp continuous_snd.continuousAt).prodMk continuousAt_const)).prodMk
          continuous_fst.continuousAt)
      have hcs : ContinuousAt (fun p : ℝ × ℝ ↦ charState d ν R hR F₀ G₀ p.1 p.2) (t, r_star) := by
        rw [show (fun p : ℝ × ℝ ↦ charState d ν R hR F₀ G₀ p.1 p.2) =
            (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ smoothPlasmaFlow d ν R hR q.1 q.2) ∘
              fun p : ℝ × ℝ ↦ ((F₀ p.2, G₀ p.2, (0 : ℝ)), p.1) from
          funext fun p ↦ charState_apply d ν R hR F₀ G₀ p.1 p.2]
        exact (contDiff_smoothPlasmaFlow d ν R hR).continuous.continuousAt.comp harg
      exact ((continuous_fst.continuousAt.comp hcs).pow 2).add
        (((continuous_fst.comp continuous_snd).continuousAt.comp hcs).pow 2)
    have hloc : ∀ t ∈ Icc 0 t_blow, ∃ W ∈ 𝓝 t, ∃ V ∈ 𝓝 r_star,
        ∀ s ∈ W, ∀ r₀ ∈ V, Φ (s, r₀) < R ^ 2 := fun t ht ↦ by
      have hev : ∀ᶠ p in 𝓝 (t, r_star), Φ p < R ^ 2 :=
        (hΦ_cont t ht).eventually (Iio_mem_nhds (hstar_ball t ht))
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
      obtain ⟨pW, hpW, pV, hpV, himp⟩ := hev
      exact ⟨{s | pW s}, hpW, {r₀ | pV r₀}, hpV, fun s hs r₀ hr₀ ↦ himp hs hr₀⟩
    choose W hW V hV hWV using hloc
    let W' : ℝ → Set ℝ := fun t ↦ if ht : t ∈ Icc 0 t_blow then W t ht else univ
    let V' : ℝ → Set ℝ := fun t ↦ if ht : t ∈ Icc 0 t_blow then V t ht else univ
    obtain ⟨sFin, hsFin_sub, hsFin_cov⟩ := isCompact_Icc.elim_nhds_subcover W' fun t ht ↦ by
      dsimp only [W']; split_ifs with h
      · exact hW t h
      · exact absurd ht h
    let V0 : Set ℝ := Ioi 0 ∩ ⋂ t ∈ sFin, V' t
    have hV0_mem : V0 ∈ 𝓝 r_star := Filter.inter_mem (Ioi_mem_nhds hr_star)
      ((Filter.biInter_finset_mem sFin).mpr fun t ht ↦ by
        have htI := hsFin_sub t ht; dsimp only [V']; split_ifs with h
        · exact hV t h
        · exact absurd htI h)
    refine ⟨V0, hV0_mem, inter_subset_left, fun r₀ hr₀ t ht ↦ ?_⟩
    obtain ⟨u, huFin, htu⟩ := mem_iUnion₂.mp (hsFin_cov ht)
    have hu : u ∈ Icc 0 t_blow := hsFin_sub u huFin
    have htu' : t ∈ W u hu := by dsimp only [W'] at htu; split_ifs at htu; exact htu
    have hr₀u : r₀ ∈ V u hu := by
      have hmem := mem_iInter₂.mp hr₀.2 u huFin
      dsimp only [V'] at hmem; split_ifs at hmem; exact hmem
    exact hWV u hu t htu' r₀ hr₀u
  obtain ⟨V, hV_nhds, hV_pos, hV_ball⟩ := htube
  have hagree : ∀ r₀ ∈ V,
      F t_blow (charRadius d ν R hR F₀ G₀ t_blow r₀) = (charState d ν R hR F₀ G₀ t_blow r₀).1 ∧
      G t_blow (charRadius d ν R hR F₀ G₀ t_blow r₀) = (charState d ν R hR F₀ G₀ t_blow r₀).2.1 :=
    fun r₀ hr₀ ↦ by
      obtain ⟨hFG_r₀, hint_r₀⟩ := smoothPlasmaFlow_isCharacteristicFG (d := d) (ν := ν) hR
        (z₀ := (F₀ r₀, G₀ r₀, 0)) (J := Icc 0 t_blow) (fun t ht ↦ by
          rw [← charState_apply]; exact (hV_ball r₀ hr₀ t ht).le)
      have hF_r₀_c : ContinuousOn (fun s ↦ (smoothPlasmaFlow d ν R hR (F₀ r₀, G₀ r₀, 0) s).1)
          (Icc 0 t_blow) := fun s hs ↦ (hFG_r₀ s hs).1.continuousWithinAt
      have hint_eq : (smoothPlasmaFlow d ν R hR (F₀ r₀, G₀ r₀, 0) t_blow).2.2 =
          ∫ τ in (0 : ℝ)..t_blow, (smoothPlasmaFlow d ν R hR (F₀ r₀, G₀ r₀, 0) τ).1 := by
        have hprim := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_blow.le
          (fun s hs ↦ (hint_r₀ s hs).continuousWithinAt)
          (fun s hs ↦ (hint_r₀ s (Ioo_subset_Icc_self hs)).hasDerivAt
            (mem_nhds_iff.mpr ⟨Ioo 0 t_blow, Ioo_subset_Icc_self, isOpen_Ioo, hs⟩))
          (hF_r₀_c.intervalIntegrable_of_Icc ht_blow.le)
        simpa [smoothPlasmaFlow_zero] using hprim.symm
      have huniq := radialColdPlasmaSol_eq_along_characteristic ht_blow.le (hV_pos hr₀) hU hTU
        hF_c1 hG_c1 hsol hFG_r₀
        (by simpa [smoothPlasmaFlow_zero] using (hinit r₀ (hV_pos hr₀)).1)
        (by simpa [smoothPlasmaFlow_zero] using (hinit r₀ (hV_pos hr₀)).2)
        t_blow ⟨ht_blow.le, le_rfl⟩
      rw [charRadius_apply, charState_apply, hint_eq]
      exact huniq
  obtain ⟨hQP_v, hQv0, hPv0⟩ := variational_isBlockLinearSolOn hR
    (F₀ := F₀) (G₀ := G₀) (F₀' := fun _ ↦ F₀') (G₀' := fun _ ↦ G₀')
    (J := Icc 0 t_blow) (r₀ := r_star) hstar_ball
  have hQP_v' : Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
      (fun _ ↦ 0) (plasmaRiccatiM22 d ν Fc Gc)
      (fun t ↦ Matrix.of fun _ _ ↦ radonQ d ν R hR F₀ G₀ (fun _ ↦ F₀') (fun _ ↦ G₀') t r_star)
      (uvMatrix (fun t ↦ radonP1 d ν R hR F₀ G₀ (fun _ ↦ F₀') (fun _ ↦ G₀') t r_star)
        (fun t ↦ radonP2 d ν R hR F₀ G₀ (fun _ ↦ F₀') (fun _ ↦ G₀') t r_star))
      (Icc 0 t_blow) := by
    rw [Matrix.isBlockLinearSolOn_iff] at hQP_v ⊢; intro t ht
    have hM_eq : plasmaRiccatiM22 d ν (fun s ↦ (charState d ν R hR F₀ G₀ s r_star).1)
        (fun s ↦ (charState d ν R hR F₀ G₀ s r_star).2.1) t = plasmaRiccatiM22 d ν Fc Gc t := by
      ext i j; simp only [plasmaRiccatiM22_apply, charState_apply, ← hFc0, ← hGc0,
        ← (hflow_star t ht).1, ← (hflow_star t ht).2]
    have h := hQP_v t ht; rwa [hM_eq] at h
  have hQP_eq := blockLinear_unique_on_ordConnected ordConnected_Icc ⟨le_rfl, ht_blow.le⟩
    hFc_c hGc_c hQP hQP_v' (hQ0.trans hQv0.symm) (hP0.trans hPv0.symm)
    t_blow ⟨ht_blow.le, le_rfl⟩
  have hQ_rstar_zero : radonQ d ν R hR F₀ G₀ (fun _ ↦ F₀') (fun _ ↦ G₀') t_blow r_star = 0 := by
    have h1 := congrFun (congrFun hQP_eq.1 0) 0
    rw [hQ_zero, Matrix.of_apply] at h1; exact h1.symm
  have hrad_deriv : HasDerivAt (fun s ↦ charRadius d ν R hR F₀ G₀ t_blow s) 0 r_star := by
    have h := hasDerivAt_charRadius_r (d := d) (ν := ν) hR (t := t_blow)
      (F₀' := fun _ ↦ F₀') (G₀' := fun _ ↦ G₀') hF₀ hG₀
    rwa [hQ_rstar_zero, mul_zero] at h
  have hrad_pos : 0 < charRadius d ν R hR F₀ G₀ t_blow r_star := by
    rw [charRadius_apply]; exact mul_pos hr_star (Real.exp_pos _)
  have hcs_deriv := hasDerivAt_charState_r (d := d) (ν := ν) hR (t := t_blow)
    (F₀' := fun _ ↦ F₀') (G₀' := fun _ ↦ G₀') hF₀ hG₀
  have hv1 : (variationalVec d ν R hR F₀ G₀ (fun _ ↦ F₀') (fun _ ↦ G₀') t_blow r_star).1 = 0 := by
    have hLHS : HasDerivAt (fun s ↦ F t_blow (charRadius d ν R hR F₀ G₀ t_blow s)) 0 r_star := by
      simpa [Function.comp_def] using
        (hsol.1 t_blow ⟨ht_blow.le, le_rfl⟩ _ hrad_pos).1.comp r_star hrad_deriv
    have hev : (fun s ↦ F t_blow (charRadius d ν R hR F₀ G₀ t_blow s)) =ᶠ[𝓝 r_star]
        fun s ↦ (charState d ν R hR F₀ G₀ t_blow s).1 :=
      Filter.mem_of_superset hV_nhds fun s hs ↦ (hagree s hs).1
    exact ((hasDerivAt_fst_comp hcs_deriv).congr_of_eventuallyEq hev).unique hLHS
  have hv2 : (variationalVec d ν R hR F₀ G₀ (fun _ ↦ F₀') (fun _ ↦ G₀') t_blow r_star).2.1 = 0 := by
    have hLHS : HasDerivAt (fun s ↦ G t_blow (charRadius d ν R hR F₀ G₀ t_blow s)) 0 r_star := by
      simpa [Function.comp_def] using
        (hsol.2 t_blow ⟨ht_blow.le, le_rfl⟩ _ hrad_pos).1.comp r_star hrad_deriv
    have hev : (fun s ↦ G t_blow (charRadius d ν R hR F₀ G₀ t_blow s)) =ᶠ[𝓝 r_star]
        fun s ↦ (charState d ν R hR F₀ G₀ t_blow s).2.1 :=
      Filter.mem_of_superset hV_nhds fun s hs ↦ (hagree s hs).2
    exact ((hasDerivAt_fst_comp (hasDerivAt_snd_comp hcs_deriv)).congr_of_eventuallyEq
      hev).unique hLHS
  have hQ_tb_eq : Q t_blow = 0 := by ext i j; fin_cases i; fin_cases j; exact hQ_zero
  have hP_tb_eq : P t_blow = 0 := by
    rw [hQP_eq.2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp only [uvMatrix_apply, Matrix.zero_apply, radonP1_apply, radonP2_apply, hv1, hv2,
        mul_zero, ite_self]
  have hzero_sol : Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
      (fun _ ↦ 0) (plasmaRiccatiM22 d ν Fc Gc) (fun _ ↦ 0) (fun _ ↦ 0) (Icc 0 t_blow) := by
    rw [Matrix.isBlockLinearSolOn_iff]; intro t _
    exact ⟨Matrix.hasDerivWithinAt_iff_entry.2 fun i j ↦ by
        simpa using hasDerivWithinAt_const t (Icc 0 t_blow) (0 : ℝ),
      Matrix.hasDerivWithinAt_iff_entry.2 fun i j ↦ by
        simpa using hasDerivWithinAt_const t (Icc 0 t_blow) (0 : ℝ)⟩
  have hQ0_zero := (blockLinear_unique_on_ordConnected ordConnected_Icc ⟨ht_blow.le, le_rfl⟩
    hFc_c hGc_c hQP hzero_sol hQ_tb_eq hP_tb_eq 0 ⟨le_rfl, ht_blow.le⟩).1
  rw [hQ0] at hQ0_zero
  have h10 : (1 : ℝ) = 0 := congrFun (congrFun hQ0_zero 0) 0
  norm_num at h10

end ForwardBridgeAndBlowup

/-! ### 3. Master Characteristic-to-Eulerian PDE Reconstruction (`C¹` and `C²`) -/

section MasterReconstruction

private theorem exists_eulerian_of_smooth_ext {d k : ℕ} (hk : 1 ≤ k) {ν R : ℝ} (hR : 0 < R)
    {J_open : Set ℝ} (hJ_open : IsOpen J_open) (hJ_ord : J_open.OrdConnected)
    (h0J : (0 : ℝ) ∈ J_open) {Fhat Ghat Fhat' Ghat' : ℝ → ℝ}
    (hFhat_cd : ContDiff ℝ (k : ℕ∞) Fhat) (hGhat_cd : ContDiff ℝ (k : ℕ∞) Ghat)
    (hFhat_deriv : ∀ r, HasDerivAt Fhat (Fhat' r) r)
    (hGhat_deriv : ∀ r, HasDerivAt Ghat (Ghat' r) r)
    (hball : ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ J_open,
      (charState d ν R hR Fhat Ghat t r₀).1 ^ 2 +
        (charState d ν R hR Fhat Ghat t r₀).2.1 ^ 2 < R ^ 2)
    (hQ : ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ J_open,
      0 < radonQ d ν R hR Fhat Ghat Fhat' Ghat' t r₀) :
    ∃ F G F_r G_r r₀Inv : ℝ → ℝ → ℝ,
      (∀ r ∈ Ici (0 : ℝ), F 0 r = Fhat r ∧ G 0 r = Ghat r) ∧
      IsRadialColdPlasmaSol d ν F G F_r G_r J_open (Ioi 0) ∧
      ContDiffOn ℝ (k : ℕ∞) (Function.uncurry F) (J_open ×ˢ Ioi 0) ∧
      ContDiffOn ℝ (k : ℕ∞) (Function.uncurry G) (J_open ×ˢ Ioi 0) ∧
      (∀ t ∈ J_open, ContinuousAt (F t) 0 ∧ ContinuousAt (G t) 0) ∧
      (∀ t ∈ J_open, HasDerivAt (fun τ ↦ G τ 0) (F t 0 - (d : ℝ) * F t 0 * G t 0) t) ∧
      (∀ t ∈ J_open, ContinuousOn (F_r t) (Ici 0) ∧ ContinuousOn (G_r t) (Ici 0)) ∧
      (∀ t ∈ J_open, ∀ r ∈ Ici (0 : ℝ),
        HasDerivWithinAt (F t) (F_r t r) (Ici 0) r ∧
        HasDerivWithinAt (G t) (G_r t r) (Ici 0) r) ∧
      (∀ t ∈ J_open, ∀ r ∈ Ici (0 : ℝ),
        let r₀ := r₀Inv t r
        0 ≤ r₀ ∧
        charRadius d ν R hR Fhat Ghat t r₀ = r ∧
        F t r = (charState d ν R hR Fhat Ghat t r₀).1 ∧
        G t r = (charState d ν R hR Fhat Ghat t r₀).2.1 ∧
        r * F_r t r =
          radonP1 d ν R hR Fhat Ghat Fhat' Ghat' t r₀ /
            radonQ d ν R hR Fhat Ghat Fhat' Ghat' t r₀ ∧
        r * G_r t r =
          radonP2 d ν R hR Fhat Ghat Fhat' Ghat' t r₀ /
            radonQ d ν R hR Fhat Ghat Fhat' Ghat' t r₀) := by
  classical
  have hk_ne : ((k : ℕ∞) : WithTop ℕ∞) ≠ 0 :=
    WithTop.coe_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have h1le : (1 : WithTop ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast hk
  have hcs_cd : ContDiff ℝ (k : ℕ∞) (fun p : ℝ × ℝ ↦ charState d ν R hR Fhat Ghat p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ charState d ν R hR Fhat Ghat p.1 p.2) =
        (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ smoothPlasmaFlow d ν R hR q.1 q.2) ∘
          fun p : ℝ × ℝ ↦ ((Fhat p.2, Ghat p.2, (0 : ℝ)), p.1) from
      funext fun p ↦ charState_apply d ν R hR Fhat Ghat p.1 p.2]
    exact ((contDiff_smoothPlasmaFlow d ν R hR).of_le
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).comp
      (((hFhat_cd.comp contDiff_snd).prodMk
        ((hGhat_cd.comp contDiff_snd).prodMk contDiff_const)).prodMk contDiff_fst)
  let Θ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, charRadius d ν R hR Fhat Ghat p.1 p.2)
  have hΘ_cd : ContDiff ℝ (k : ℕ∞) Θ := by
    rw [show Θ = fun p : ℝ × ℝ ↦ (p.1, p.2 * Real.exp (charState d ν R hR Fhat Ghat p.1 p.2).2.2)
      from funext fun p ↦ Prod.ext rfl (charRadius_apply d ν R hR Fhat Ghat p.1 p.2)]
    exact contDiff_fst.prodMk (contDiff_snd.mul (contDiff_snd.comp (contDiff_snd.comp hcs_cd)).exp)
  let bDen : ℝ → ℝ → ℝ := fun t r₀ ↦
    Real.exp (charState d ν R hR Fhat Ghat t r₀).2.2 * radonQ d ν R hR Fhat Ghat Fhat' Ghat' t r₀
  have hb_pos : ∀ {t r₀ : ℝ}, t ∈ J_open → r₀ ∈ Ici (0 : ℝ) → 0 < bDen t r₀ :=
    fun {t r₀} ht hr₀ ↦ mul_pos (Real.exp_pos _) (hQ r₀ hr₀ t ht)
  have hΘ_fderiv : ∀ {t r₀ : ℝ} (ht : t ∈ J_open) (hr₀ : r₀ ∈ Ici (0 : ℝ)),
      HasFDerivAt Θ
        (lowerTriangEquiv
          ((charState d ν R hR Fhat Ghat t r₀).1 * charRadius d ν R hR Fhat Ghat t r₀)
          (bDen t r₀) (hb_pos ht hr₀).ne' : ℝ × ℝ →L[ℝ] ℝ × ℝ) (t, r₀) := by
    intro t r₀ ht hr₀
    have hdiff := (hΘ_cd.differentiable hk_ne (t, r₀)).hasFDerivAt
    refine hdiff.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have hd1 : HasDerivAt (fun τ ↦ Θ (τ, r₀)) (fderiv ℝ Θ (t, r₀) (1, 0)) t := by
      simpa [Function.comp_def] using hdiff.comp_hasDerivAt t
        (hasDerivAt_prodMk (hasDerivAt_id t) (hasDerivAt_const t r₀))
    have hd2 : HasDerivAt (fun s ↦ Θ (t, s)) (fderiv ℝ Θ (t, r₀) (0, 1)) r₀ := by
      simpa [Function.comp_def] using hdiff.comp_hasDerivAt r₀
        (hasDerivAt_prodMk (hasDerivAt_const r₀ t) (hasDerivAt_id r₀))
    have h1 : fderiv ℝ Θ (t, r₀) (1, 0) =
        (1, (charState d ν R hR Fhat Ghat t r₀).1 * charRadius d ν R hR Fhat Ghat t r₀) :=
      hd1.unique (hasDerivAt_prodMk (hasDerivAt_id t)
        (hasDerivAt_charRadius_t_of_sq_le hR (hball r₀ hr₀ t ht).le))
    have h2 : fderiv ℝ Θ (t, r₀) (0, 1) = (0, bDen t r₀) :=
      hd2.unique (hasDerivAt_prodMk (hasDerivAt_const r₀ t)
        (hasDerivAt_charRadius_r hR (hFhat_deriv r₀) (hGhat_deriv r₀)))
    have hvec : v = v.1 • ((1 : ℝ), 0) + v.2 • ((0 : ℝ), 1) := by ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, h1, h2]
    exact Prod.ext (by simp [lowerTriangEquiv]) (by simp [lowerTriangEquiv]; ring)
  have hstrict : ∀ t ∈ J_open,
      StrictMonoOn (fun r₀ ↦ charRadius d ν R hR Fhat Ghat t r₀) (Ici 0) := fun t ht ↦ by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun r₀ _ ↦ (hasDerivAt_charRadius_r hR (hFhat_deriv r₀)
        (hGhat_deriv r₀)).continuousAt.continuousWithinAt) fun r₀ hr₀ ↦ ?_
    rw [interior_Ici] at hr₀
    rw [(hasDerivAt_charRadius_r hR (hFhat_deriv r₀) (hGhat_deriv r₀)).deriv]
    exact hb_pos ht hr₀.le
  have hrad_lb : ∀ t ∈ J_open, ∀ r₀ ∈ Ici (0 : ℝ),
      r₀ * Real.exp (-R * |t|) ≤ charRadius d ν R hR Fhat Ghat t r₀ := fun t ht r₀ hr₀ ↦ by
    set a := min (0 : ℝ) t; set b := max (0 : ℝ) t
    have hsub : Icc a b ⊆ J_open := by
      rcases le_total 0 t with h | h
      · simpa [a, b, h] using hJ_ord.out h0J ht
      · simpa [a, b, h] using hJ_ord.out ht h0J
    have hdist : |(charState d ν R hR Fhat Ghat t r₀).2.2 -
        (charState d ν R hR Fhat Ghat 0 r₀).2.2| ≤ R * |t - 0| := by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun τ ↦ (charState d ν R hR Fhat Ghat τ r₀).2.2)
        (f' := fun τ ↦ (charState d ν R hR Fhat Ghat τ r₀).1)
        (fun τ hτ ↦ by
          have hd := hasDerivAt_smoothPlasmaFlow d ν R hR (Fhat r₀, Ghat r₀, 0) τ
          have hb := hball r₀ hr₀ τ (hsub hτ); rw [charState_apply] at hb
          rw [smoothPlasma3DField_eq_of_sq_le hR hb.le] at hd
          simpa only [charState_apply] using
            (hasDerivAt_snd_comp (hasDerivAt_snd_comp hd)).hasDerivWithinAt)
        (fun τ hτ ↦ by
          rw [Real.norm_eq_abs]
          exact abs_le.mpr (abs_le_of_sq_le_sq'
            (by nlinarith [sq_nonneg (charState d ν R hR Fhat Ghat τ r₀).2.1,
              hball r₀ hr₀ τ (hsub hτ)]) hR.le))
        (convex_Icc a b) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    have h0eq : (charState d ν R hR Fhat Ghat 0 r₀).2.2 = 0 := by
      simp [charState_apply, smoothPlasmaFlow_zero]
    rw [h0eq, sub_zero, sub_zero] at hdist
    rw [charRadius_apply]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hdist).1])) hr₀
  have hbij : ∀ {t r : ℝ}, t ∈ J_open → 0 ≤ r →
      ∃ r₀ ∈ Ici (0 : ℝ), charRadius d ν R hR Fhat Ghat t r₀ = r := fun {t r} ht hr ↦ by
    set r₁ := r * Real.exp (R * |t|)
    have hr₁ : 0 ≤ r₁ := mul_nonneg hr (Real.exp_pos _).le
    have hcont : ContinuousOn (fun s ↦ charRadius d ν R hR Fhat Ghat t s) (Icc 0 r₁) :=
      fun s _ ↦ (hasDerivAt_charRadius_r hR (hFhat_deriv s)
        (hGhat_deriv s)).continuousAt.continuousWithinAt
    have h0val : charRadius d ν R hR Fhat Ghat t 0 = 0 := by simp [charRadius_apply]
    have h1val : r ≤ charRadius d ν R hR Fhat Ghat t r₁ := by
      calc r = r₁ * Real.exp (-R * |t|) := by
            simp only [r₁, mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
              mul_one]
        _ ≤ charRadius d ν R hR Fhat Ghat t r₁ := hrad_lb t ht r₁ hr₁
    obtain ⟨r₀, hr₀, heq⟩ := intermediate_value_Icc hr₁ hcont ⟨by rw [h0val]; exact hr, h1val⟩
    exact ⟨r₀, hr₀.1, heq⟩
  let r₀Inv : ℝ → ℝ → ℝ := fun t r ↦
    if ht : t ∈ J_open then (hbij ht (le_max_right r 0)).choose else 0
  have hr₀Inv_nonneg : ∀ t ∈ J_open, ∀ r : ℝ, 0 ≤ r₀Inv t r := fun t ht r ↦ by
    simp only [r₀Inv, ht, ↓reduceDIte]; exact (hbij ht (le_max_right r 0)).choose_spec.1
  have hr₀Inv_right : ∀ t ∈ J_open, ∀ r ∈ Ici (0 : ℝ),
      charRadius d ν R hR Fhat Ghat t (r₀Inv t r) = r := fun t ht r hr ↦ by
    simp only [r₀Inv, ht, ↓reduceDIte]
    simpa [max_eq_left hr] using (hbij ht (le_max_right r 0)).choose_spec.2
  have hr₀Inv_left : ∀ t ∈ J_open, ∀ r₀ ∈ Ici (0 : ℝ),
      r₀Inv t (charRadius d ν R hR Fhat Ghat t r₀) = r₀ := fun t ht r₀ hr₀ ↦ by
    have hrad_nn : charRadius d ν R hR Fhat Ghat t r₀ ∈ Ici (0 : ℝ) := by
      rw [mem_Ici, charRadius_apply]; exact mul_nonneg hr₀ (Real.exp_pos _).le
    exact (hstrict t ht).injOn (hr₀Inv_nonneg t ht _) hr₀ (hr₀Inv_right t ht _ hrad_nn)
  have hr₀Inv_nonpos : ∀ t ∈ J_open, ∀ {r : ℝ}, r ≤ 0 → r₀Inv t r = 0 := fun t ht {r} hr ↦ by
    have h1 : charRadius d ν R hR Fhat Ghat t (r₀Inv t r) = 0 := by
      simp only [r₀Inv, ht, ↓reduceDIte]
      simpa [max_eq_right hr] using (hbij ht (le_max_right r 0)).choose_spec.2
    exact (hstrict t ht).injOn (hr₀Inv_nonneg t ht r) le_rfl (by simpa [charRadius_apply] using h1)
  have hr₀Inv_zero_t : ∀ r ∈ Ici (0 : ℝ), r₀Inv 0 r = r := fun r hr ↦ by
    have hrad0 : charRadius d ν R hR Fhat Ghat 0 r = r := by
      simp [charRadius_apply, charState_apply, smoothPlasmaFlow_zero]
    have h := hr₀Inv_left 0 h0J r hr; rwa [hrad0] at h
  have hlocal_inv : ∀ {t r : ℝ} (ht : t ∈ J_open) (hr : r ∈ Ici (0 : ℝ)),
      ∃ g : ℝ × ℝ → ℝ × ℝ,
        ContDiffAt ℝ (k : ℕ∞) g (t, r) ∧
        HasFDerivAt g
          ((lowerTriangEquiv
            ((charState d ν R hR Fhat Ghat t (r₀Inv t r)).1 *
              charRadius d ν R hR Fhat Ghat t (r₀Inv t r))
            (bDen t (r₀Inv t r)) (hb_pos ht (hr₀Inv_nonneg t ht r)).ne').symm :
            ℝ × ℝ →L[ℝ] ℝ × ℝ) (t, r) ∧
        (∀ᶠ p in 𝓝 (t, r), 0 ≤ p.2 → g p = (p.1, r₀Inv p.1 p.2)) := by
    intro t r ht hr
    set r₀ := r₀Inv t r; have hr₀ : 0 ≤ r₀ := hr₀Inv_nonneg t ht r
    have hΘ_eq : Θ (t, r₀) = (t, r) := Prod.ext rfl (hr₀Inv_right t ht r hr)
    have hfd := hΘ_fderiv ht hr₀
    have hcd_at : ContDiffAt ℝ (k : ℕ∞) Θ (t, r₀) := hΘ_cd.contDiffAt
    let g := hcd_at.localInverse hfd hk_ne
    have hstrict_at : HasStrictFDerivAt Θ
        (lowerTriangEquiv
          ((charState d ν R hR Fhat Ghat t r₀).1 * charRadius d ν R hR Fhat Ghat t r₀)
          (bDen t r₀) (hb_pos ht hr₀).ne' : ℝ × ℝ →L[ℝ] ℝ × ℝ) (t, r₀) :=
      hcd_at.hasStrictFDerivAt hfd hk_ne
    have hg_eq : g = hstrict_at.localInverse Θ _ _ := rfl
    refine ⟨g, hΘ_eq ▸ hcd_at.to_localInverse hfd hk_ne,
      hΘ_eq ▸ (hg_eq ▸ hstrict_at.to_localInverse.hasFDerivAt), ?_⟩
    have hright_ev : ∀ᶠ p in 𝓝 (t, r), Θ (g p) = p :=
      hΘ_eq ▸ (hg_eq ▸ hstrict_at.eventually_right_inverse)
    have hJ_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, r), p.1 ∈ J_open :=
      continuous_fst.continuousAt.eventually (hJ_open.mem_nhds ht)
    filter_upwards [hright_ev, hJ_ev] with p hp hJp hp2
    have hp1 : (g p).1 = p.1 := by simpa only [Θ] using congrArg Prod.fst hp
    have hrad_eq : charRadius d ν R hR Fhat Ghat p.1 (g p).2 = p.2 := by
      have h2 := congrArg Prod.snd hp; simpa only [Θ, hp1] using h2
    have hgp2_nn : 0 ≤ (g p).2 := by
      rw [charRadius_apply] at hrad_eq
      exact nonneg_of_mul_nonneg_left (hrad_eq.symm ▸ hp2) (Real.exp_pos _)
    exact Prod.ext hp1 (by rw [← hrad_eq, hr₀Inv_left p.1 hJp (g p).2 hgp2_nn])
  let F : ℝ → ℝ → ℝ := fun t r ↦ (charState d ν R hR Fhat Ghat t (r₀Inv t r)).1
  let G : ℝ → ℝ → ℝ := fun t r ↦ (charState d ν R hR Fhat Ghat t (r₀Inv t r)).2.1
  let F_r : ℝ → ℝ → ℝ := fun t r ↦
    (variationalVec d ν R hR Fhat Ghat Fhat' Ghat' t (r₀Inv t r)).1 / bDen t (r₀Inv t r)
  let G_r : ℝ → ℝ → ℝ := fun t r ↦
    (variationalVec d ν R hR Fhat Ghat Fhat' Ghat' t (r₀Inv t r)).2.1 / bDen t (r₀Inv t r)
  have hr₀Inv_open_prop : ∀ t ∈ J_open, ∀ r ∈ Ioi (0 : ℝ),
      ContDiffAt ℝ (k : ℕ∞) (Function.uncurry r₀Inv) (t, r) ∧
      HasDerivAt (fun τ ↦ r₀Inv τ r)
        (-((charState d ν R hR Fhat Ghat t (r₀Inv t r)).1 * r) / bDen t (r₀Inv t r)) t ∧
      HasDerivAt (r₀Inv t) (1 / bDen t (r₀Inv t r)) r := fun t ht r hr ↦ by
    obtain ⟨g, hg_cd, hg_fd, hg_ev⟩ := hlocal_inv ht (le_of_lt hr)
    have hpos_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, r), 0 ≤ p.2 :=
      continuous_snd.continuousAt.eventually (Ici_mem_nhds hr)
    have heq_ev : (fun p : ℝ × ℝ ↦ (p.1, r₀Inv p.1 p.2)) =ᶠ[𝓝 (t, r)] g := by
      filter_upwards [hg_ev, hpos_ev] with p hp h2 using (hp h2).symm
    have hfd_r₀ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (t, r)
      (hg_fd.congr_of_eventuallyEq heq_ev)
    refine ⟨contDiffAt_snd.comp (t, r) (hg_cd.congr_of_eventuallyEq heq_ev), ?_, ?_⟩
    · have hdt := hfd_r₀.comp_hasDerivAt t
        (hasDerivAt_prodMk (hasDerivAt_id t) (hasDerivAt_const t r))
      change HasDerivAt (fun τ ↦ r₀Inv τ r) _ t at hdt
      refine hdt.congr_deriv ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearEquiv.coe_coe, lowerTriangEquiv_symm_apply, hr₀Inv_right t ht r hr.le]
      ring
    · have hdr := hfd_r₀.comp_hasDerivAt r
        (hasDerivAt_prodMk (hasDerivAt_const r t) (hasDerivAt_id r))
      change HasDerivAt (r₀Inv t) _ r at hdr
      refine hdr.congr_deriv ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearEquiv.coe_coe, lowerTriangEquiv_symm_apply]
      ring
  have hr₀Inv_deriv_Ici : ∀ t ∈ J_open, ∀ r ∈ Ici (0 : ℝ),
      HasDerivWithinAt (r₀Inv t) (1 / bDen t (r₀Inv t r)) (Ici 0) r := fun t ht r hr ↦ by
    obtain ⟨g, _, hg_fd, hg_ev⟩ := hlocal_inv ht hr
    have hg_r : HasDerivAt (fun y ↦ (g (t, y)).2) (1 / bDen t (r₀Inv t r)) r := by
      have h1 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (t, r) hg_fd).comp_hasDerivAt r
        (hasDerivAt_prodMk (hasDerivAt_const r t) (hasDerivAt_id r))
      change HasDerivAt (fun y ↦ (g (t, y)).2) _ r at h1
      refine h1.congr_deriv ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearEquiv.coe_coe, lowerTriangEquiv_symm_apply]
      ring
    have hev_y : ∀ᶠ y in 𝓝[Ici (0 : ℝ)] r, r₀Inv t y = (g (t, y)).2 := by
      have h1 : ∀ᶠ y in 𝓝 r, 0 ≤ y → g (t, y) = (t, r₀Inv t y) :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually hg_ev
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y hy hy0
      exact (congrArg Prod.snd (hy hy0)).symm
    exact hg_r.hasDerivWithinAt.congr_of_eventuallyEq hev_y
      (congrArg Prod.snd (hg_ev.self_of_nhds hr)).symm
  have hvar_cont : ∀ t : ℝ,
      Continuous (fun r₀ ↦ variationalVec d ν R hR Fhat Ghat Fhat' Ghat' t r₀) := fun t ↦ by
    have hflow_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ smoothPlasmaFlow d ν R hR z t) :=
      (contDiff_smoothPlasmaFlow d ν R hR).comp (contDiff_id.prodMk contDiff_const)
    have hFhat'_c : Continuous Fhat' := by
      rw [show Fhat' = deriv Fhat from funext fun r ↦ (hFhat_deriv r).deriv.symm]
      exact (hFhat_cd.of_le h1le).continuous_deriv le_rfl
    have hGhat'_c : Continuous Ghat' := by
      rw [show Ghat' = deriv Ghat from funext fun r ↦ (hGhat_deriv r).deriv.symm]
      exact (hGhat_cd.of_le h1le).continuous_deriv le_rfl
    rw [show (fun r₀ ↦ variationalVec d ν R hR Fhat Ghat Fhat' Ghat' t r₀) =
        fun r₀ ↦ fderiv ℝ (fun z ↦ smoothPlasmaFlow d ν R hR z t)
          (Fhat r₀, Ghat r₀, 0) (Fhat' r₀, Ghat' r₀, 0) from
      funext fun r₀ ↦ variationalVec_apply d ν R hR Fhat Ghat Fhat' Ghat' t r₀]
    exact ((hflow_cd.continuous_fderiv (by decide)).comp
      (hFhat_cd.continuous.prodMk (hGhat_cd.continuous.prodMk continuous_const))).clm_apply
      (hFhat'_c.prodMk (hGhat'_c.prodMk continuous_const))
  refine ⟨F, G, F_r, G_r, r₀Inv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr; simp [F, G, hr₀Inv_zero_t r hr, charState_apply, smoothPlasmaFlow_zero]
  · refine ⟨fun t ht r hr ↦ ?_, fun t ht r hr ↦ ?_⟩
    · obtain ⟨_, hdt_r₀, hdr_r₀⟩ := hr₀Inv_open_prop t ht r hr
      set r₀ := r₀Inv t r; have hr₀ : 0 ≤ r₀ := hr₀Inv_nonneg t ht r
      have hcs_r := hasDerivAt_charState_r (d := d) (ν := ν) hR (t := t)
        (hFhat_deriv r₀) (hGhat_deriv r₀)
      have hFr : HasDerivAt (F t) (F_r t r) r := by
        have h := (hasDerivAt_fst_comp hcs_r).comp r hdr_r₀
        change HasDerivAt (F t) _ r at h
        exact h.congr_deriv (by dsimp only [F_r, r₀]; ring)
      have hH1_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (charState d ν R hR Fhat Ghat p.1 p.2).1) :=
        contDiff_fst.comp (hcs_cd.of_le h1le)
      have hH1_t : HasDerivAt (fun τ ↦ (charState d ν R hR Fhat Ghat τ r₀).1)
          (-F t r ^ 2 - G t r - ν * F t r) t := by
        have hd := hasDerivAt_smoothPlasmaFlow d ν R hR (Fhat r₀, Ghat r₀, 0) t
        have hb := hball r₀ hr₀ t ht; rw [charState_apply] at hb
        rw [smoothPlasma3DField_eq_of_sq_le hR hb.le] at hd
        simpa only [charState_apply, F, G, r₀] using hasDerivAt_fst_comp hd
      have hFt : HasDerivAt (fun τ ↦ F τ r)
          (-F t r * r * F_r t r - F t r ^ 2 - G t r - ν * F t r) t := by
        have hcomp := hasDerivWithinAt_uncurry_comp (J := univ)
          (H := fun τ s ↦ (charState d ν R hR Fhat Ghat τ s).1)
          (hH1_cd.differentiable (by decide) (t, r₀)).hasFDerivAt
          hH1_t (hasDerivAt_fst_comp hcs_r) rfl hdt_r₀.hasDerivWithinAt
        rw [hasDerivWithinAt_univ] at hcomp
        exact hcomp.congr_deriv (by simp only [F, F_r, r₀]; ring)
      exact ⟨hFr, hFt⟩
    · obtain ⟨_, hdt_r₀, hdr_r₀⟩ := hr₀Inv_open_prop t ht r hr
      set r₀ := r₀Inv t r; have hr₀ : 0 ≤ r₀ := hr₀Inv_nonneg t ht r
      have hcs_r := hasDerivAt_charState_r (d := d) (ν := ν) hR (t := t)
        (hFhat_deriv r₀) (hGhat_deriv r₀)
      have hGr : HasDerivAt (G t) (G_r t r) r := by
        have h := (hasDerivAt_fst_comp (hasDerivAt_snd_comp hcs_r)).comp r hdr_r₀
        change HasDerivAt (G t) _ r at h
        exact h.congr_deriv (by dsimp only [G_r, r₀]; ring)
      have hH2_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (charState d ν R hR Fhat Ghat p.1 p.2).2.1) :=
        contDiff_fst.comp (contDiff_snd.comp (hcs_cd.of_le h1le))
      have hH2_t : HasDerivAt (fun τ ↦ (charState d ν R hR Fhat Ghat τ r₀).2.1)
          (F t r - (d : ℝ) * F t r * G t r) t := by
        have hd := hasDerivAt_smoothPlasmaFlow d ν R hR (Fhat r₀, Ghat r₀, 0) t
        have hb := hball r₀ hr₀ t ht; rw [charState_apply] at hb
        rw [smoothPlasma3DField_eq_of_sq_le hR hb.le] at hd
        simpa only [charState_apply, F, G, r₀] using hasDerivAt_fst_comp (hasDerivAt_snd_comp hd)
      have hGt : HasDerivAt (fun τ ↦ G τ r)
          (-F t r * r * G_r t r + F t r - (d : ℝ) * F t r * G t r) t := by
        have hcomp := hasDerivWithinAt_uncurry_comp (J := univ)
          (H := fun τ s ↦ (charState d ν R hR Fhat Ghat τ s).2.1)
          (hH2_cd.differentiable (by decide) (t, r₀)).hasFDerivAt
          hH2_t (hasDerivAt_fst_comp (hasDerivAt_snd_comp hcs_r)) rfl hdt_r₀.hasDerivWithinAt
        rw [hasDerivWithinAt_univ] at hcomp
        exact hcomp.congr_deriv (by simp only [F, G_r, r₀]; ring)
      exact ⟨hGr, hGt⟩
  · intro p hp
    exact ((contDiff_fst.comp hcs_cd).contDiffAt.comp p
      (contDiffAt_fst.prodMk (hr₀Inv_open_prop p.1 hp.1 p.2 hp.2).1)).contDiffWithinAt
  · intro p hp
    exact ((contDiff_fst.comp (contDiff_snd.comp hcs_cd)).contDiffAt.comp p
      (contDiffAt_fst.prodMk (hr₀Inv_open_prop p.1 hp.1 p.2 hp.2).1)).contDiffWithinAt
  · intro t ht
    have hr₀_cont0 : ContinuousAt (r₀Inv t) 0 := by
      have hright : ContinuousWithinAt (r₀Inv t) (Ici 0) 0 :=
        (hr₀Inv_deriv_Ici t ht 0 le_rfl).continuousWithinAt
      have hleft : ContinuousWithinAt (r₀Inv t) (Iic 0) 0 :=
        continuousWithinAt_const.congr (fun y hy ↦ hr₀Inv_nonpos t ht hy)
          (hr₀Inv_nonpos t ht le_rfl)
      rw [← continuousWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]; exact hleft.union hright
    have hcs_t : Continuous (fun s ↦ charState d ν R hR Fhat Ghat t s) :=
      hcs_cd.continuous.comp (continuous_const.prodMk continuous_id)
    exact ⟨(continuous_fst.comp hcs_t).continuousAt.comp hr₀_cont0,
      ((continuous_fst.comp continuous_snd).comp hcs_t).continuousAt.comp hr₀_cont0⟩
  · intro t ht
    have hev : (fun τ ↦ G τ 0) =ᶠ[𝓝 t] fun τ ↦ (charState d ν R hR Fhat Ghat τ 0).2.1 :=
      eventually_nhds_iff.mpr ⟨J_open, fun τ hτ ↦ by
        simp [G, hr₀Inv_nonpos τ hτ le_rfl], hJ_open, ht⟩
    have hd := hasDerivAt_smoothPlasmaFlow d ν R hR (Fhat 0, Ghat 0, 0) t
    have hb := hball 0 le_rfl t ht; rw [charState_apply] at hb
    rw [smoothPlasma3DField_eq_of_sq_le hR hb.le] at hd
    have h21 : HasDerivAt (fun τ ↦ (charState d ν R hR Fhat Ghat τ 0).2.1)
        ((charState d ν R hR Fhat Ghat t 0).1 -
          (d : ℝ) * (charState d ν R hR Fhat Ghat t 0).1 *
            (charState d ν R hR Fhat Ghat t 0).2.1) t := by
      simpa only [charState_apply] using hasDerivAt_fst_comp (hasDerivAt_snd_comp hd)
    simpa only [F, G, hr₀Inv_nonpos t ht le_rfl] using h21.congr_of_eventuallyEq hev
  · intro t ht
    have hr₀_c : ContinuousOn (r₀Inv t) (Ici 0) :=
      fun r hr ↦ (hr₀Inv_deriv_Ici t ht r hr).continuousWithinAt
    have hcs_t : Continuous (fun s ↦ charState d ν R hR Fhat Ghat t s) :=
      hcs_cd.continuous.comp (continuous_const.prodMk continuous_id)
    have hQ_c : Continuous (fun r₀ ↦ radonQ d ν R hR Fhat Ghat Fhat' Ghat' t r₀) := by
      rw [show (fun r₀ ↦ radonQ d ν R hR Fhat Ghat Fhat' Ghat' t r₀) =
          fun r₀ ↦ 1 + r₀ * (variationalVec d ν R hR Fhat Ghat Fhat' Ghat' t r₀).2.2 from
        funext fun r₀ ↦ radonQ_apply d ν R hR Fhat Ghat Fhat' Ghat' t r₀]
      exact continuous_const.add (continuous_id.mul
        (continuous_snd.comp (continuous_snd.comp (hvar_cont t))))
    have hb_c : Continuous (bDen t) :=
      (Real.continuous_exp.comp (continuous_snd.comp (continuous_snd.comp hcs_t))).mul hQ_c
    have hb_ne : ∀ r ∈ Ici (0 : ℝ), bDen t (r₀Inv t r) ≠ 0 :=
      fun r _ ↦ (hb_pos ht (hr₀Inv_nonneg t ht r)).ne'
    exact ⟨((continuous_fst.comp (hvar_cont t)).comp_continuousOn hr₀_c).div
        (hb_c.comp_continuousOn hr₀_c) hb_ne,
      (((continuous_fst.comp continuous_snd).comp (hvar_cont t)).comp_continuousOn hr₀_c).div
        (hb_c.comp_continuousOn hr₀_c) hb_ne⟩
  · intro t ht r hr
    set r₀ := r₀Inv t r
    have hcs_r := hasDerivAt_charState_r (d := d) (ν := ν) hR (t := t)
      (hFhat_deriv r₀) (hGhat_deriv r₀)
    have hdr := hr₀Inv_deriv_Ici t ht r hr
    have h1 := (hasDerivAt_fst_comp hcs_r).comp_hasDerivWithinAt r hdr
    change HasDerivWithinAt (F t) _ (Ici 0) r at h1
    have h2 := (hasDerivAt_fst_comp (hasDerivAt_snd_comp hcs_r)).comp_hasDerivWithinAt r hdr
    change HasDerivWithinAt (G t) _ (Ici 0) r at h2
    exact ⟨h1.congr_deriv (by dsimp only [F_r, r₀]; ring),
      h2.congr_deriv (by dsimp only [G_r, r₀]; ring)⟩
  · intro t ht r hr
    set r₀ := r₀Inv t r; have hr₀ : 0 ≤ r₀ := hr₀Inv_nonneg t ht r
    have hrad : charRadius d ν R hR Fhat Ghat t r₀ = r := hr₀Inv_right t ht r hr
    have hexp_ne : Real.exp (charState d ν R hR Fhat Ghat t r₀).2.2 ≠ 0 := Real.exp_ne_zero _
    have hQ_ne : radonQ d ν R hR Fhat Ghat Fhat' Ghat' t r₀ ≠ 0 := (hQ r₀ hr₀ t ht).ne'
    refine ⟨hr₀, hrad, rfl, rfl, ?_, ?_⟩
    · have hgoal : r * ((variationalVec d ν R hR Fhat Ghat Fhat' Ghat' t r₀).1 /
          (Real.exp (charState d ν R hR Fhat Ghat t r₀).2.2 *
            radonQ d ν R hR Fhat Ghat Fhat' Ghat' t r₀)) =
          r₀ * (variationalVec d ν R hR Fhat Ghat Fhat' Ghat' t r₀).1 /
            radonQ d ν R hR Fhat Ghat Fhat' Ghat' t r₀ := by
        rw [← hrad, charRadius_apply]; field_simp [hexp_ne, hQ_ne]
      simpa only [F_r, bDen, radonP1_apply, r₀] using hgoal
    · have hgoal : r * ((variationalVec d ν R hR Fhat Ghat Fhat' Ghat' t r₀).2.1 /
          (Real.exp (charState d ν R hR Fhat Ghat t r₀).2.2 *
            radonQ d ν R hR Fhat Ghat Fhat' Ghat' t r₀)) =
          r₀ * (variationalVec d ν R hR Fhat Ghat Fhat' Ghat' t r₀).2.1 /
            radonQ d ν R hR Fhat Ghat Fhat' Ghat' t r₀ := by
        rw [← hrad, charRadius_apply]; field_simp [hexp_ne, hQ_ne]
      simpa only [G_r, bDen, radonP2_apply, r₀] using hgoal

/-- **Master `C¹` characteristic-to-Eulerian reconstruction**: given `C¹` initial profiles
`(F₀, G₀)` on `[0, ∞)` whose smooth characteristic flow stays inside `{F̃² + G̃² < R²}` with
`radonQ > 0` on `J_open × [0, ∞)` (`I ⊆ J_open`), reconstructs a full-space `C¹` radial solution
of `IsColdPlasmaSol` on `I × Set.univ` with exact characteristic correspondence. -/
theorem exists_radialColdPlasmaSol_of_flow {d : ℕ} {ν R : ℝ} (hR : 0 < R)
    {J_open I : Set ℝ} (hJ_open : IsOpen J_open) (hJ_ord : J_open.OrdConnected)
    (h0J : (0 : ℝ) ∈ J_open) (hIJ : I ⊆ J_open)
    {F₀ G₀ F₀' G₀' : ℝ → ℝ}
    (hF₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀ (F₀' r) (Ici 0) r)
    (hF₀' : ContinuousOn F₀' (Ici 0))
    (hG₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀ (G₀' r) (Ici 0) r)
    (hG₀' : ContinuousOn G₀' (Ici 0))
    (hball : ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ J_open,
      (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 +
        (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 < R ^ 2)
    (hQ : ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ J_open,
      0 < radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀) :
    ∃ F G F_r G_r r₀Inv : ℝ → ℝ → ℝ,
      ((∀ r ∈ Ici (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
        radialField (d := d) (F 0) = radialField (d := d) F₀ ∧
        radialField (d := d) (G 0) = radialField (d := d) G₀) ∧
      IsRadialColdPlasmaSol d ν F G F_r G_r I (Ioi 0) ∧
      IsColdPlasmaSol ν (fun t ↦ radialField (d := d) (F t))
        (fun t ↦ radialField (d := d) (G t)) I Set.univ ∧
      (∀ t ∈ I, ContDiff ℝ 1 (radialField (d := d) (F t)) ∧
        ContDiff ℝ 1 (radialField (d := d) (G t))) ∧
      (∀ t ∈ I, ∀ r ∈ Ici (0 : ℝ),
        HasDerivWithinAt (F t) (F_r t r) (Ici 0) r ∧
        HasDerivWithinAt (G t) (G_r t r) (Ici 0) r) ∧
      (∀ t ∈ I, ∀ r ∈ Ici (0 : ℝ),
        let r₀ := r₀Inv t r
        0 ≤ r₀ ∧
        charRadius d ν R hR F₀ G₀ t r₀ = r ∧
        F t r = (charState d ν R hR F₀ G₀ t r₀).1 ∧
        G t r = (charState d ν R hR F₀ G₀ t r₀).2.1 ∧
        r * F_r t r =
          radonP1 d ν R hR F₀ G₀ F₀' G₀' t r₀ / radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀ ∧
        r * G_r t r =
          radonP2 d ν R hR F₀ G₀ F₀' G₀' t r₀ / radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀) := by
  let Fhat := c1ExtendRight F₀ F₀'; let Ghat := c1ExtendRight G₀ G₀'
  let Fhat' : ℝ → ℝ := fun r ↦ if 0 ≤ r then F₀' r else F₀' 0
  let Ghat' : ℝ → ℝ := fun r ↦ if 0 ≤ r then G₀' r else G₀' 0
  have hcs_eq : ∀ {t r₀ : ℝ}, 0 ≤ r₀ →
      charState d ν R hR Fhat Ghat t r₀ = charState d ν R hR F₀ G₀ t r₀ := fun {t r₀} hr₀ ↦ by
    rw [charState_apply, charState_apply]
    dsimp only [Fhat, Ghat]
    rw [c1ExtendRight_of_nonneg hr₀, c1ExtendRight_of_nonneg hr₀]
  have hvv_eq : ∀ {t r₀ : ℝ}, 0 ≤ r₀ →
      variationalVec d ν R hR Fhat Ghat Fhat' Ghat' t r₀ =
        variationalVec d ν R hR F₀ G₀ F₀' G₀' t r₀ := fun {t r₀} hr₀ ↦ by
    rw [variationalVec_apply, variationalVec_apply]
    dsimp only [Fhat, Ghat, Fhat', Ghat']
    rw [c1ExtendRight_of_nonneg hr₀, c1ExtendRight_of_nonneg hr₀]
    simp only [hr₀, ↓reduceIte]
  obtain ⟨F, G, F_r, G_r, r₀Inv, h0, hsolJ, _, _, hcont0, _, hderivC, hderivIci, hcorr⟩ :=
    exists_eulerian_of_smooth_ext (d := d) (k := 1) le_rfl hR hJ_open hJ_ord h0J
      (Fhat := Fhat) (Ghat := Ghat) (Fhat' := Fhat') (Ghat' := Ghat')
      (by simpa using contDiff_one_c1ExtendRight hF₀ hF₀')
      (by simpa using contDiff_one_c1ExtendRight hG₀ hG₀')
      (hasDerivAt_c1ExtendRight hF₀ hF₀') (hasDerivAt_c1ExtendRight hG₀ hG₀')
      (fun r₀ hr₀ t ht ↦ by rw [hcs_eq hr₀]; exact hball r₀ hr₀ t ht)
      (fun r₀ hr₀ t ht ↦ by
        rw [radonQ_apply, hvv_eq hr₀, ← radonQ_apply]; exact hQ r₀ hr₀ t ht)
  have hsolI : IsRadialColdPlasmaSol d ν F G F_r G_r I (Ioi 0) :=
    ⟨fun t ht r hr ↦ hsolJ.1 t (hIJ ht) r hr, fun t ht r hr ↦ hsolJ.2 t (hIJ ht) r hr⟩
  have h0' : ∀ r ∈ Ici (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r := fun r hr ↦ by
    have h := h0 r hr; dsimp only [Fhat, Ghat] at h
    rwa [c1ExtendRight_of_nonneg hr, c1ExtendRight_of_nonneg hr] at h
  refine ⟨F, G, F_r, G_r, r₀Inv, ⟨h0', ?_, ?_⟩, hsolI,
    isColdPlasmaSol_radialField_univ (fun t ht ↦ (hcont0 t (hIJ ht)).1)
      (fun t ht ↦ (hcont0 t (hIJ ht)).2) hsolI,
    fun t ht ↦ ⟨contDiff_one_radialField (fun r hr ↦ (hderivIci t (hIJ ht) r hr).1)
        (hderivC t (hIJ ht)).1,
      contDiff_one_radialField (fun r hr ↦ (hderivIci t (hIJ ht) r hr).2)
        (hderivC t (hIJ ht)).2⟩,
    fun t ht r hr ↦ hderivIci t (hIJ ht) r hr, fun t ht r hr ↦ ?_⟩
  · ext x; simp [radialField_apply, (h0' ‖x‖ (norm_nonneg x)).1]
  · ext x; simp [radialField_apply, (h0' ‖x‖ (norm_nonneg x)).2]
  · obtain ⟨hr₀, hrad, hF, hG, hFr, hGr⟩ := hcorr t (hIJ ht) r hr
    refine ⟨hr₀, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [charRadius_apply, hcs_eq hr₀, ← charRadius_apply] at hrad
    · rwa [hcs_eq hr₀] at hF
    · rwa [hcs_eq hr₀] at hG
    · rwa [radonP1_apply, radonQ_apply, hvv_eq hr₀, ← radonP1_apply, ← radonQ_apply] at hFr
    · rwa [radonP2_apply, radonQ_apply, hvv_eq hr₀, ← radonP2_apply, ← radonQ_apply] at hGr

/-- **Master `C²` characteristic-to-Eulerian reconstruction**: under `C²` initial profiles
`(F₀, G₀)` on `[0, ∞)` with strict ball trapping and `radonQ > 0` on `J_open × [0, ∞)`
(`I ⊆ J_open`), reconstructs a classical full-space solution `(n, V, Φ, ∇Φ)` of `IsEulerPoissonSol`
on `I × Set.univ` with jointly `C²` profiles on `J_open × (0, ∞)` and exact characteristic
correspondence. -/
theorem exists_eulerPoissonSol_of_flow {d : ℕ} {ν R : ℝ} (hR : 0 < R)
    {J_open I : Set ℝ} (hJ_open : IsOpen J_open) (hJ_ord : J_open.OrdConnected)
    (h0J : (0 : ℝ) ∈ J_open) (hIJ : I ⊆ J_open)
    {F₀ G₀ F₀' G₀' F₀'' G₀'' : ℝ → ℝ}
    (hF₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀ (F₀' r) (Ici 0) r)
    (hF₀' : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀' (F₀'' r) (Ici 0) r)
    (hF₀'' : ContinuousOn F₀'' (Ici 0))
    (hG₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀ (G₀' r) (Ici 0) r)
    (hG₀' : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀' (G₀'' r) (Ici 0) r)
    (hG₀'' : ContinuousOn G₀'' (Ici 0))
    (hball : ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ J_open,
      (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 +
        (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 < R ^ 2)
    (hQ : ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ J_open,
      0 < radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀) :
    ∃ F G F_r G_r r₀Inv : ℝ → ℝ → ℝ,
      ((∀ r ∈ Ici (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
        radialField (d := d) (F 0) = radialField (d := d) F₀ ∧
        radialField (d := d) (G 0) = radialField (d := d) G₀) ∧
      IsRadialColdPlasmaSol d ν F G F_r G_r I (Ioi 0) ∧
      IsColdPlasmaSol ν (fun t ↦ radialField (d := d) (F t))
        (fun t ↦ radialField (d := d) (G t)) I Set.univ ∧
      IsEulerPoissonSol ν
        (fun t x ↦ 1 - euclidDiv (radialField (d := d) (G t)) x)
        (fun t ↦ radialField (d := d) (F t))
        (fun t ↦ radialPotential (d := d) (G t))
        (fun t x ↦ -radialField (d := d) (G t) x) I Set.univ ∧
      ContDiffOn ℝ 2 (Function.uncurry F) (J_open ×ˢ Ioi 0) ∧
      ContDiffOn ℝ 2 (Function.uncurry G) (J_open ×ˢ Ioi 0) ∧
      (∀ t ∈ I, ContDiff ℝ 1 (radialField (d := d) (F t)) ∧
        ContDiff ℝ 1 (radialField (d := d) (G t))) ∧
      (∀ t ∈ I, ∀ r ∈ Ici (0 : ℝ),
        HasDerivWithinAt (F t) (F_r t r) (Ici 0) r ∧
        HasDerivWithinAt (G t) (G_r t r) (Ici 0) r) ∧
      (∀ t ∈ I, ∀ r ∈ Ici (0 : ℝ),
        let r₀ := r₀Inv t r
        0 ≤ r₀ ∧
        charRadius d ν R hR F₀ G₀ t r₀ = r ∧
        F t r = (charState d ν R hR F₀ G₀ t r₀).1 ∧
        G t r = (charState d ν R hR F₀ G₀ t r₀).2.1 ∧
        r * F_r t r =
          radonP1 d ν R hR F₀ G₀ F₀' G₀' t r₀ / radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀ ∧
        r * G_r t r =
          radonP2 d ν R hR F₀ G₀ F₀' G₀' t r₀ / radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀) := by
  let Fhat := c2ExtendRight F₀ F₀' F₀''; let Ghat := c2ExtendRight G₀ G₀' G₀''
  let Fhat' := c1ExtendRight F₀' F₀''; let Ghat' := c1ExtendRight G₀' G₀''
  have hcs_eq : ∀ {t r₀ : ℝ}, 0 ≤ r₀ →
      charState d ν R hR Fhat Ghat t r₀ = charState d ν R hR F₀ G₀ t r₀ := fun {t r₀} hr₀ ↦ by
    rw [charState_apply, charState_apply]
    dsimp only [Fhat, Ghat]
    rw [c2ExtendRight_of_nonneg hr₀, c2ExtendRight_of_nonneg hr₀]
  have hvv_eq : ∀ {t r₀ : ℝ}, 0 ≤ r₀ →
      variationalVec d ν R hR Fhat Ghat Fhat' Ghat' t r₀ =
        variationalVec d ν R hR F₀ G₀ F₀' G₀' t r₀ := fun {t r₀} hr₀ ↦ by
    rw [variationalVec_apply, variationalVec_apply]
    dsimp only [Fhat, Ghat, Fhat', Ghat']
    rw [c2ExtendRight_of_nonneg hr₀, c2ExtendRight_of_nonneg hr₀,
      c1ExtendRight_of_nonneg hr₀, c1ExtendRight_of_nonneg hr₀]
  obtain ⟨F, G, F_r, G_r, r₀Inv, h0, hsolJ, hFc2, hGc2, hcont0, hG0t, hderivC, hderivIci, hcorr⟩ :=
    exists_eulerian_of_smooth_ext (d := d) (k := 2) (by decide) hR hJ_open hJ_ord h0J
      (Fhat := Fhat) (Ghat := Ghat) (Fhat' := Fhat') (Ghat' := Ghat')
      (by simpa using contDiff_two_c2ExtendRight hF₀ hF₀' hF₀'')
      (by simpa using contDiff_two_c2ExtendRight hG₀ hG₀' hG₀'')
      (hasDerivAt_c2ExtendRight hF₀) (hasDerivAt_c2ExtendRight hG₀)
      (fun r₀ hr₀ t ht ↦ by rw [hcs_eq hr₀]; exact hball r₀ hr₀ t ht)
      (fun r₀ hr₀ t ht ↦ by
        rw [radonQ_apply, hvv_eq hr₀, ← radonQ_apply]; exact hQ r₀ hr₀ t ht)
  have hsolI : IsRadialColdPlasmaSol d ν F G F_r G_r I (Ioi 0) :=
    ⟨fun t ht r hr ↦ hsolJ.1 t (hIJ ht) r hr, fun t ht r hr ↦ hsolJ.2 t (hIJ ht) r hr⟩
  have h0' : ∀ r ∈ Ici (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r := fun r hr ↦ by
    have h := h0 r hr; dsimp only [Fhat, Ghat] at h
    rwa [c2ExtendRight_of_nonneg hr, c2ExtendRight_of_nonneg hr] at h
  have hEP := isRadialColdPlasmaSol_to_isEulerPoissonSol hIJ hJ_open (by simpa using hGc2)
    (fun t ht ↦ (hcont0 t ht).1.continuousWithinAt)
    (fun t ht ↦ ⟨(hcont0 t ht).2.continuousWithinAt, hG0t t ht⟩)
    (fun t ht ↦ by
      simpa using (continuousWithinAt_id (s := Ici (0 : ℝ)) (x := 0)).tendsto.mul
        ((hderivC t ht).2 0 le_rfl).tendsto)
    hsolJ
  refine ⟨F, G, F_r, G_r, r₀Inv, ⟨h0', ?_, ?_⟩, hsolI,
    isColdPlasmaSol_radialField_univ (fun t ht ↦ (hcont0 t (hIJ ht)).1)
      (fun t ht ↦ (hcont0 t (hIJ ht)).2) hsolI,
    hEP, by simpa using hFc2, by simpa using hGc2,
    fun t ht ↦ ⟨contDiff_one_radialField (fun r hr ↦ (hderivIci t (hIJ ht) r hr).1)
        (hderivC t (hIJ ht)).1,
      contDiff_one_radialField (fun r hr ↦ (hderivIci t (hIJ ht) r hr).2)
        (hderivC t (hIJ ht)).2⟩,
    fun t ht r hr ↦ hderivIci t (hIJ ht) r hr, fun t ht r hr ↦ ?_⟩
  · ext x; simp [radialField_apply, (h0' ‖x‖ (norm_nonneg x)).1]
  · ext x; simp [radialField_apply, (h0' ‖x‖ (norm_nonneg x)).2]
  · obtain ⟨hr₀, hrad, hF, hG, hFr, hGr⟩ := hcorr t (hIJ ht) r hr
    refine ⟨hr₀, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [charRadius_apply, hcs_eq hr₀, ← charRadius_apply] at hrad
    · rwa [hcs_eq hr₀] at hF
    · rwa [hcs_eq hr₀] at hG
    · rwa [radonP1_apply, radonQ_apply, hvv_eq hr₀, ← radonP1_apply, ← radonQ_apply] at hFr
    · rwa [radonP2_apply, radonQ_apply, hvv_eq hr₀, ← radonP2_apply, ← radonQ_apply] at hGr

end MasterReconstruction

end Papers.arxiv_2301_00782

end
