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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2301_00782.CharacteristicFlow
public import Papers.arxiv_2301_00782.Characteristics
public import Papers.arxiv_2301_00782.Defs
public import Papers.arxiv_2301_00782.EulerianPDE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Threshold Smoothness and Blowup Criteria (Theorem 2)

Formalization of Section 4 (`lines 593–706`) and Theorem 2 (`\label{T21}`, `lines 193–245`) of
Olga S. Rozanova and Maria I. Delova, *On Radially Symmetric Oscillations of a Collisional Cold
Plasma* (`arXiv:2301.00782`): Hill-energy Bellman comparison bounds, repaired Theorem 2(a)–(b)
Eulerian `C¹`/`C²` smoothness criteria, and repaired Theorem 2(c) Sturm finite-time blowup.

All results in this module rely only on standard Lean axioms.
-/

public section

open Filter Set MeasureTheory
open scoped Matrix Topology InnerProductSpace

namespace Papers.arxiv_2301_00782

/-! ### Private Calculus and Integration Helpers -/

private theorem antitoneOn_of_deriv_nonpos_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ J, HasDerivWithinAt f (f' t) J t)
    (hnonpos : ∀ t ∈ J, f' t ≤ 0) : AntitoneOn f J := by
  have hda : ∀ t ∈ interior J, HasDerivAt f (f' t) t := fun t ht ↦
    (hf t (interior_subset ht)).hasDerivAt
      (mem_nhds_iff.mpr ⟨interior J, interior_subset, isOpen_interior, ht⟩)
  exact antitoneOn_of_deriv_nonpos hJ.convex (fun t ht ↦ (hf t ht).continuousWithinAt)
    (fun t ht ↦ (hda t ht).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by rw [(hda t ht).deriv]; exact hnonpos t (interior_subset ht)

private theorem monotoneOn_of_deriv_nonneg_ordConnected {J : Set ℝ} (hJ : J.OrdConnected)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ J, HasDerivWithinAt f (f' t) J t)
    (hnonneg : ∀ t ∈ J, 0 ≤ f' t) : MonotoneOn f J := fun _ ha _ hb hab ↦
  neg_le_neg_iff.mp (antitoneOn_of_deriv_nonpos_ordConnected hJ
    (fun t ht ↦ (hf t ht).neg) (fun t ht ↦ neg_nonpos.mpr (hnonneg t ht)) ha hb hab)

private theorem projIcc_continuous {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b)) : Continuous (fun s ↦ F (Set.projIcc a b hab s)) :=
  hF.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.coe_prop _

private theorem hasDerivWithinAt_primitive_Icc {F : ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (hF : ContinuousOn F J) {a b t₀ t : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b)
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun x ↦ ∫ τ in t₀..x, F τ) (F t) (Icc a b) t := by
  let Fext : ℝ → ℝ := fun s ↦ F (Set.projIcc a b hab s)
  have hFext : Continuous Fext := projIcc_continuous hab (hF.mono (hJ.out ha hb))
  have hd : HasDerivWithinAt (fun x ↦ ∫ τ in t₀..x, Fext τ) (Fext t) (Icc a b) t :=
    (intervalIntegral.integral_hasDerivAt_right (hFext.intervalIntegrable _ _)
      hFext.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
      hFext.continuousAt).hasDerivWithinAt
  have heq' : EqOn (fun x ↦ ∫ τ in t₀..x, F τ) (fun x ↦ ∫ τ in t₀..x, Fext τ) (Icc a b) :=
    fun x hx ↦ intervalIntegral.integral_congr fun τ hτ ↦ by
      have hτab : τ ∈ Icc a b := by
        simpa only [min_self, max_self] using
          Icc_subset_Icc (min_le_min ht₀.1 hx.1) (max_le_max ht₀.2 hx.2) hτ
      simp [Fext, Set.projIcc_of_mem hab hτab]
  rw [← show Fext t = F t by simp [Fext, Set.projIcc_of_mem hab ht]]
  exact hd.congr heq' (heq' ht)

private theorem hasDerivWithinAt_integral_Ici {F : ℝ → ℝ} (hF : ContinuousOn F (Ici 0))
    {t : ℝ} (ht : t ∈ Ici 0) :
    HasDerivWithinAt (fun x ↦ ∫ τ in (0 : ℝ)..x, F τ) (F t) (Ici 0) t := by
  have hb : (0 : ℝ) ≤ t + 1 := by linarith [show 0 ≤ t from ht]
  exact (hasDerivWithinAt_primitive_Icc ordConnected_Ici hF (le_rfl : (0 : ℝ) ≤ 0) hb hb
    ⟨le_rfl, hb⟩ ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun _ hz ↦ ⟨hz.2, le_of_lt hz.1⟩⟩)

private theorem inv_sqrt_eq_rpow {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x)⁻¹ = x ^ (-(1 / 2 : ℝ)) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le]

private theorem le_of_tendsto_Ico {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousWithinAt f (Icc a b) b) (hg : ContinuousWithinAt g (Icc a b) b)
    (hfg : ∀ x ∈ Ico a b, f x ≤ g x) : f b ≤ g b := by
  have hne : NeBot (𝓝[Ico a b] b) := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ico hab.ne]; exact right_mem_Icc.mpr hab.le)
  exact le_of_tendsto_of_tendsto (hf.mono_left (nhdsWithin_mono b Ico_subset_Icc_self))
    (hg.mono_left (nhdsWithin_mono b Ico_subset_Icc_self)) (eventually_nhdsWithin_of_forall hfg)

private theorem mul_pi_div_two_mul {ω : ℝ} (hω : 0 < ω) :
    ω * (Real.pi / (2 * ω)) = Real.pi / 2 := by field_simp [hω.ne']

private theorem exists_first_nonneg_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hfa : f a < 0) (hfb : 0 ≤ f b) :
    ∃ t_star ∈ Ioc a b, (∀ u ∈ Ico a t_star, f u < 0) ∧ f t_star = 0 := by
  let S : Set ℝ := {u ∈ Icc a b | 0 ≤ f u}
  have hS_bdd : BddBelow S := ⟨a, fun _ hx ↦ hx.1.1⟩
  set t_star := sInf S
  have ht_mem : t_star ∈ S := (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
    ⟨b, right_mem_Icc.mpr hab.le, hfb⟩ hS_bdd
  have ht_gt : a < t_star :=
    ht_mem.1.1.lt_of_ne fun h0 ↦ by rw [← h0] at ht_mem; linarith [ht_mem.2]
  have hneg : ∀ u ∈ Ico a t_star, f u < 0 := fun u hu ↦ by
    by_contra hu_ge; push Not at hu_ge
    exact absurd (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans ht_mem.1.2⟩, hu_ge⟩) (not_le_of_gt hu.2)
  exact ⟨t_star, ⟨ht_gt, ht_mem.1.2⟩, hneg, le_antisymm
    (le_of_tendsto_Ico ht_gt ((hf t_star ht_mem.1).mono (Icc_subset_Icc_right ht_mem.1.2))
      continuousWithinAt_const fun x hx ↦ (hneg x hx).le) ht_mem.2⟩

/-! ### 1. Hill Energy & Bellman Comparison Bounds (`\eqref{zy}`, `\eqref{H1}`, `\eqref{H2}`) -/

/-- Exact perturbation `J(t) - (1 - ν^2 / 4)` of the Hill potential `\eqref{J}` around the
damped-oscillator frequency squared `ω^2 = 1 - ν^2 / 4`. -/
noncomputable def hillPerturb (d : ℕ) (ν : ℝ) (F G : ℝ → ℝ) (t : ℝ) : ℝ :=
  hillPotentialJ d ν F G t - (1 - ν ^ 2 / 4)

@[simp] theorem hillPerturb_def (d : ℕ) (ν : ℝ) (F G : ℝ → ℝ) (t : ℝ) :
    hillPerturb d ν F G t = hillPotentialJ d ν F G t - (1 - ν ^ 2 / 4) := by rfl

private theorem continuousOn_abs_hillPerturb {d : ℕ} {ν : ℝ} {F G : ℝ → ℝ} {J : Set ℝ}
    (hF : ContinuousOn F J) (hG : ContinuousOn G J) :
    ContinuousOn (fun s : ℝ ↦ |hillPerturb d ν F G s|) J := by
  have heq : hillPerturb d ν F G = fun s ↦ -(((d : ℝ) - 2) * ((d : ℝ) - 4) / 4) * F s ^ 2 +
      ((d : ℝ) - 2) * ν * F s - (((d : ℝ) + 2) / 2) * G s :=
    funext fun s ↦ by simp only [hillPerturb, hillPotentialJ_def]; ring
  exact ContinuousOn.abs (by rw [heq]; exact ((continuousOn_const.mul (hF.pow 2)).add
    (continuousOn_const.mul hF)).sub (continuousOn_const.mul hG))

/-- In spatial dimensions `d = 2` and `d = 4`, `(d - 2)(d - 4) = 0`, so `hillPerturb` coincides
with the paper's `phiIntegrand` (`line 198`). -/
theorem hillPerturb_eq_phiIntegrand_of_two_or_four {d : ℕ} (hd : d = 2 ∨ d = 4)
    (ν : ℝ) (F G : ℝ → ℝ) (t : ℝ) : hillPerturb d ν F G t = phiIntegrand d ν F G t := by
  rcases hd with rfl | rfl <;> simp [hillPerturb, hillPotentialJ_def, phiIntegrand_def]; ring

/-- Uniform upper bound on `|hillPerturb d ν F G t|` over `GMinus ≤ G t ≤ GPlus` and
`F t ^ 2 ≤ fMaxSq`. -/
noncomputable def phiAbsBound (d : ℕ) (ν GMinus GPlus fMaxSq : ℝ) : ℝ :=
  (((d : ℝ) + 2) / 2) * max (-GMinus) GPlus +
    ((d : ℝ) - 2) * ν * Real.sqrt fMaxSq + (|((d : ℝ) - 2) * ((d : ℝ) - 4)| / 4) * fMaxSq

theorem phiAbsBound_def (d : ℕ) (ν GMinus GPlus fMaxSq : ℝ) :
    phiAbsBound d ν GMinus GPlus fMaxSq = (((d : ℝ) + 2) / 2) * max (-GMinus) GPlus +
      ((d : ℝ) - 2) * ν * Real.sqrt fMaxSq + (|((d : ℝ) - 2) * ((d : ℝ) - 4)| / 4) * fMaxSq := by
  rfl

theorem phiAbsBound_nonneg {d : ℕ} (hd : 2 ≤ d) {ν GMinus GPlus fMaxSq : ℝ}
    (hν : 0 ≤ ν) (hG : GMinus ≤ GPlus) (hf : 0 ≤ fMaxSq) :
    0 ≤ phiAbsBound d ν GMinus GPlus fMaxSq := by
  have hd2_nn : (0 : ℝ) ≤ (d : ℝ) - 2 := sub_nonneg.mpr (Nat.ofNat_le_cast.mpr hd)
  have hmax : 0 ≤ max (-GMinus) GPlus := by
    rcases le_or_gt 0 GPlus with h | h
    exacts [h.trans (le_max_right _ _), (by linarith : 0 ≤ -GMinus).trans (le_max_left _ _)]
  unfold phiAbsBound; positivity

/-- Upper bound `hillPerturb d ν F G τ ≤ jPlusSharp d ν GMinus fMaxSq - 1 + ν^2 / 4`. -/
theorem hillPerturb_le_jPlusSharp_sub {d : ℕ} (hd : 2 ≤ d) {ν : ℝ} (hν : 0 ≤ ν)
    {F G : ℝ → ℝ} {τ GMinus fMaxSq : ℝ} (hG : GMinus ≤ G τ) (hF : F τ ^ 2 ≤ fMaxSq) :
    hillPerturb d ν F G τ ≤ jPlusSharp d ν GMinus fMaxSq - 1 + ν ^ 2 / 4 := by
  have hd2_nn : (0 : ℝ) ≤ (d : ℝ) - 2 := sub_nonneg.mpr (Nat.ofNat_le_cast.mpr hd)
  have hlinF := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hF)))
    (mul_nonneg hd2_nn hν)
  have hquadF : -(((d : ℝ) - 2) * ((d : ℝ) - 4) / 4) * F τ ^ 2 ≤
      if d = 3 then fMaxSq / 4 else 0 := by
    by_cases hd3 : d = 3
    · subst hd3; simp; linarith
    · simp only [hd3, ↓reduceIte]
      have hprod : 0 ≤ ((d : ℝ) - 2) * ((d : ℝ) - 4) := by
        rcases eq_or_lt_of_le hd with rfl | _
        · norm_num
        · by_cases hd4 : d = 4
          · subst hd4; norm_num
          · have : (4 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr (by omega); nlinarith
      nlinarith [sq_nonneg (F τ)]
  simp only [hillPerturb, hillPotentialJ_def, jPlusSharp_def]; nlinarith

/-- Absolute bound `|hillPerturb d ν F G τ| ≤ phiAbsBound d ν GMinus GPlus fMaxSq`. -/
theorem abs_hillPerturb_le_phiAbsBound {d : ℕ} (hd : 2 ≤ d) {ν : ℝ} (hν : 0 ≤ ν)
    {F G : ℝ → ℝ} {τ GMinus GPlus fMaxSq : ℝ}
    (hGlo : GMinus ≤ G τ) (hGhi : G τ ≤ GPlus) (hF : F τ ^ 2 ≤ fMaxSq) :
    |hillPerturb d ν F G τ| ≤ phiAbsBound d ν GMinus GPlus fMaxSq := by
  have hd2_nn : (0 : ℝ) ≤ (d : ℝ) - 2 := sub_nonneg.mpr (Nat.ofNat_le_cast.mpr hd)
  have hG_abs : |G τ| ≤ max (-GMinus) GPlus := abs_le.mpr
    ⟨by linarith [le_max_left (-GMinus) GPlus], hGhi.trans (le_max_right (-GMinus) GPlus)⟩
  have hF_abs : |F τ| ≤ Real.sqrt fMaxSq :=
    (Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hF)
  set a : ℝ := -(((d : ℝ) - 2) * ((d : ℝ) - 4) / 4) * F τ ^ 2
  set b : ℝ := ((d : ℝ) - 2) * ν * F τ; set c : ℝ := (((d : ℝ) + 2) / 2) * G τ
  have hrew : hillPerturb d ν F G τ = a + b - c := by
    simp only [hillPerturb, hillPotentialJ_def, a, b, c]; ring
  have htri : |a + b - c| ≤ |a| + |b| + |c| :=
    (abs_sub (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)
  have h1 : |a| ≤ (|((d : ℝ) - 2) * ((d : ℝ) - 4)| / 4) * fMaxSq := by
    rw [show |a| = (|((d : ℝ) - 2) * ((d : ℝ) - 4)| / 4) * F τ ^ 2 by
      dsimp only [a]; rw [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (sq_nonneg (F τ))]]
    exact mul_le_mul_of_nonneg_left hF (by positivity)
  have h2 : |b| ≤ ((d : ℝ) - 2) * ν * Real.sqrt fMaxSq := by
    rw [show |b| = ((d : ℝ) - 2) * ν * |F τ| by
      dsimp only [b]; rw [abs_mul, abs_of_nonneg (mul_nonneg hd2_nn hν)]]
    exact mul_le_mul_of_nonneg_left hF_abs (mul_nonneg hd2_nn hν)
  have h3 : |c| ≤ (((d : ℝ) + 2) / 2) * max (-GMinus) GPlus := by
    rw [show |c| = (((d : ℝ) + 2) / 2) * |G τ| by
      dsimp only [c]; rw [abs_mul, abs_of_nonneg (by positivity)]]
    exact mul_le_mul_of_nonneg_left hG_abs (by positivity)
  rw [hrew]; unfold phiAbsBound; linarith

/-- Exact oscillator-energy derivative identity along `IsHillSol d ν F G H Z J` (`line 630`). -/
theorem hasDerivWithinAt_hillOscEnergy {d : ℕ} {ν : ℝ} (hω : 1 - ν ^ 2 / 4 ≠ 0)
    {F G H Z : ℝ → ℝ} {J : Set ℝ} (hHZ : IsHillSol d ν F G H Z J) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ H s ^ 2 + (1 - ν ^ 2 / 4)⁻¹ * Z s ^ 2)
      ((-2 * (1 - ν ^ 2 / 4)⁻¹ * hillPerturb d ν F G t) * H t * Z t) J t := by
  obtain ⟨hHt, hZt⟩ := hHZ t ht
  refine ((hHt.pow 2).add ((hZt.pow 2).const_mul (1 - ν ^ 2 / 4)⁻¹)).congr_deriv ?_
  have h4 : 4 - ν ^ 2 ≠ 0 := fun h ↦ hω (by linarith)
  simp only [hillPerturb, hillPotentialJ_def]; field_simp [hω, h4]; ring

/-- Specialization of `hasDerivWithinAt_hillOscEnergy` to `d = 2` or `d = 4`. -/
theorem hasDerivWithinAt_hillOscEnergy_phi {d : ℕ} (hd : d = 2 ∨ d = 4) {ν : ℝ}
    (hω : 1 - ν ^ 2 / 4 ≠ 0) {F G H Z : ℝ → ℝ} {J : Set ℝ}
    (hHZ : IsHillSol d ν F G H Z J) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ H s ^ 2 + (1 - ν ^ 2 / 4)⁻¹ * Z s ^ 2)
      ((-2 * (1 - ν ^ 2 / 4)⁻¹ * phiIntegrand d ν F G t) * H t * Z t) J t := by
  rw [← hillPerturb_eq_phiIntegrand_of_two_or_four hd]
  exact hasDerivWithinAt_hillOscEnergy hω hHZ ht

/-- **Bellman energy comparison bound (`\eqref{zy}`)**: for `0 < ν < 2`, along `(H, Z)` on
`[0, ∞)`. -/
theorem bellman_hill_energy_bound {d : ℕ} {ν : ℝ} (hν0 : 0 < ν) (hν2 : ν < 2)
    {F G H Z intAbsPerturb : ℝ → ℝ} (hHZ : IsHillSol d ν F G H Z (Ici 0))
    (hint : ∀ t ∈ Ici 0, HasDerivWithinAt intAbsPerturb |hillPerturb d ν F G t| (Ici 0) t)
    (hint0 : intAbsPerturb 0 = 0) {t : ℝ} (ht : t ∈ Ici 0) :
    H t ^ 2 + (1 - ν ^ 2 / 4)⁻¹ * Z t ^ 2 ≤
      (H 0 ^ 2 + (1 - ν ^ 2 / 4)⁻¹ * Z 0 ^ 2) *
        Real.exp ((1 - ν ^ 2 / 4) ^ (-(1 / 2 : ℝ)) * intAbsPerturb t) := by
  have hω2 : 0 < 1 - ν ^ 2 / 4 := by nlinarith
  set ω : ℝ := Real.sqrt (1 - ν ^ 2 / 4); have hω_sq : ω ^ 2 = 1 - ν ^ 2 / 4 := Real.sq_sqrt hω2.le
  let E : ℝ → ℝ := fun s ↦ H s ^ 2 + (1 - ν ^ 2 / 4)⁻¹ * Z s ^ 2
  have hW0 := antitoneOn_of_deriv_nonpos_ordConnected ordConnected_Ici
    (f := fun s ↦ E s * Real.exp (-ω⁻¹ * intAbsPerturb s))
    (fun s hs ↦ (hasDerivWithinAt_hillOscEnergy hω2.ne' hHZ hs).mul
      ((hint s hs).const_mul (-ω⁻¹)).exp) (fun s _ ↦ by
      have ham : 2 * |H s| * (ω⁻¹ * |Z s|) ≤ E s := by
        linarith [sq_nonneg (|H s| - ω⁻¹ * |Z s|), sq_abs (H s),
          show (ω⁻¹ * |Z s|) ^ 2 =
            (1 - ν ^ 2 / 4)⁻¹ * Z s ^ 2 by rw [mul_pow, inv_pow, hω_sq, sq_abs]]
      have hstep : (-2 * (1 - ν ^ 2 / 4)⁻¹ * hillPerturb d ν F G s) * H s * Z s ≤
          ω⁻¹ * |hillPerturb d ν F G s| * E s := (le_abs_self _).trans (by
        rw [show |(-2 * (1 - ν ^ 2 / 4)⁻¹ * hillPerturb d ν F G s) * H s * Z s| =
            (ω⁻¹ * |hillPerturb d ν F G s|) * (2 * |H s| * (ω⁻¹ * |Z s|)) by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (two_pos : (0 : ℝ) < 2),
            abs_of_pos (inv_pos.mpr hω2), ← hω_sq, sq, mul_inv]; ring]
        exact mul_le_mul_of_nonneg_left ham
          (mul_nonneg (inv_nonneg.mpr (Real.sqrt_pos.mpr hω2).le) (abs_nonneg _)))
      nlinarith [Real.exp_pos (-ω⁻¹ * intAbsPerturb s)]) (le_rfl : (0 : ℝ) ≤ 0) ht ht
  simp only [hint0, mul_zero, Real.exp_zero, mul_one] at hW0
  rw [← inv_sqrt_eq_rpow hω2]
  have h := mul_le_mul_of_nonneg_right hW0 (Real.exp_pos (ω⁻¹ * intAbsPerturb t)).le
  rwa [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at h

/-- **Repaired Bellman amplitude bound (`\eqref{H1}`)**: for `0 < ν < 2`, yields both the sharp
`(2 √(1 - ν^2 / 4))⁻¹` exponent bound and the unhalved `(1 - ν^2 / 4)^(-1/2)` bound. -/
theorem bellman_hill_abs_bound {d : ℕ} {ν : ℝ} (hν0 : 0 < ν) (hν2 : ν < 2)
    {F G H Z intAbsPerturb : ℝ → ℝ} (hHZ : IsHillSol d ν F G H Z (Ici 0))
    (hint : ∀ t ∈ Ici 0, HasDerivWithinAt intAbsPerturb |hillPerturb d ν F G t| (Ici 0) t)
    (hint0 : intAbsPerturb 0 = 0) {t : ℝ} (ht : t ∈ Ici 0) :
    |H t| ≤ Real.sqrt (H 0 ^ 2 + (1 - ν ^ 2 / 4)⁻¹ * Z 0 ^ 2) *
        Real.exp ((2 * Real.sqrt (1 - ν ^ 2 / 4))⁻¹ * intAbsPerturb t) ∧
      |H t| ≤ Real.sqrt (H 0 ^ 2 + (1 - ν ^ 2 / 4)⁻¹ * Z 0 ^ 2) *
        Real.exp ((1 - ν ^ 2 / 4) ^ (-(1 / 2 : ℝ)) * intAbsPerturb t) := by
  have hω2 : 0 < 1 - ν ^ 2 / 4 := by nlinarith
  have hint_nn : 0 ≤ intAbsPerturb t := by
    simpa [hint0] using monotoneOn_of_deriv_nonneg_ordConnected ordConnected_Ici hint
      (fun _ _ ↦ abs_nonneg _) (le_rfl : (0 : ℝ) ≤ 0) ht ht
  have h1 : |H t| ≤ Real.sqrt (H 0 ^ 2 + (1 - ν ^ 2 / 4)⁻¹ * Z 0 ^ 2) *
      Real.exp ((2 * Real.sqrt (1 - ν ^ 2 / 4))⁻¹ * intAbsPerturb t) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine (Real.sqrt_le_sqrt ((le_add_of_nonneg_right (by positivity)).trans
      (bellman_hill_energy_bound hν0 hν2 hHZ hint hint0 ht))).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), ← Real.exp_half, ← inv_sqrt_eq_rpow hω2, mul_inv]
    congr 2; ring
  refine ⟨h1, h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ?_ hint_nn)) (Real.sqrt_nonneg _))⟩
  rw [← inv_sqrt_eq_rpow hω2, mul_inv]; nlinarith [inv_nonneg.mpr (Real.sqrt_pos.mpr hω2).le]

/-- **Finite-horizon Bellman bound (`\eqref{H2}`)**: on `[0, T]` (`T > 0`), bounds `|H t|` with
exponent `(2 √(1 - ν^2 / 4))⁻¹ * phiAbsBound d ν GMinus GPlus fMaxSq * T`. -/
theorem bellman_hill_finiteHorizon_bound {d : ℕ} (hd : 2 ≤ d) {ν : ℝ} (hν0 : 0 < ν) (hν2 : ν < 2)
    {F G H Z : ℝ → ℝ} (hHZ : IsHillSol d ν F G H Z (Ici 0))
    (hF_cont : ContinuousOn F (Ici 0)) (hG_cont : ContinuousOn G (Ici 0))
    {GMinus GPlus fMaxSq T : ℝ} (hT : 0 < T)
    (hGlo : ∀ τ ∈ Icc 0 T, GMinus ≤ G τ) (hGhi : ∀ τ ∈ Icc 0 T, G τ ≤ GPlus)
    (hF : ∀ τ ∈ Icc 0 T, F τ ^ 2 ≤ fMaxSq) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |H t| ≤ Real.sqrt (H 0 ^ 2 + (1 - ν ^ 2 / 4)⁻¹ * Z 0 ^ 2) *
      Real.exp ((2 * Real.sqrt (1 - ν ^ 2 / 4))⁻¹ *
        phiAbsBound d ν GMinus GPlus fMaxSq * T) := by
  have hω2 : 0 < 1 - ν ^ 2 / 4 := by nlinarith
  have hpc := continuousOn_abs_hillPerturb (d := d) (ν := ν) hF_cont hG_cont
  set B : ℝ := phiAbsBound d ν GMinus GPlus fMaxSq
  have hB_nn : 0 ≤ B := phiAbsBound_nonneg hd hν0.le
    ((hGlo 0 (left_mem_Icc.mpr hT.le)).trans (hGhi 0 (left_mem_Icc.mpr hT.le)))
    ((sq_nonneg (F 0)).trans (hF 0 (left_mem_Icc.mpr hT.le)))
  have h1 := intervalIntegral.integral_mono_on ht.1
    ((hpc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1)
    (intervalIntegrable_const (c := B) (μ := volume)) fun τ hτ ↦
      abs_hillPerturb_le_phiAbsBound hd hν0.le (hGlo τ ⟨hτ.1, hτ.2.trans ht.2⟩)
        (hGhi τ ⟨hτ.1, hτ.2.trans ht.2⟩) (hF τ ⟨hτ.1, hτ.2.trans ht.2⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at h1
  refine (bellman_hill_abs_bound hν0 hν2 hHZ (fun s hs ↦ hasDerivWithinAt_integral_Ici hpc hs)
    intervalIntegral.integral_same (Icc_subset_Ici_self ht)).1.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left ht.2 hB_nn)) (by positivity)

/-- Global $L^1(0, \infty)$ integrability of `|hillPerturb d ν F G τ|` for every characteristic
solution `(F, G)` on `[0, ∞)` with `d ≥ 2`, `ν > 0`, and `G(0) < 1 / d`. -/
theorem integrable_abs_hillPerturb_on_Ici {d : ℕ} (hd : 2 ≤ d) {ν : ℝ} (hν : 0 < ν)
    {F G : ℝ → ℝ} (hFG : IsCharacteristicFG d ν F G (Ici 0)) (hG0 : G 0 < 1 / (d : ℝ)) :
    BddAbove (Set.range fun t : Ici (0 : ℝ) ↦
      ∫ τ in (0 : ℝ)..(t : ℝ), |hillPerturb d ν F G τ|) := by
  obtain ⟨GMinus, GPlus, FMax, _, hFG_bdd, hlim⟩ :=
    characteristicFG_bdd_and_tendsto_zero hd hν hFG hG0
  obtain ⟨δ, hδ, c, hc, C, hC, hloc⟩ := exists_local_exp_stability_origin (d := d) (by omega) hν
  have hc2 : Continuous fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 := by fun_prop
  have hlim_sq : Tendsto (fun t ↦ F t ^ 2 + G t ^ 2) atTop (𝓝 0) :=
    (by simpa using hc2.continuousAt (x := (0, 0)).tendsto :
      Tendsto (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) (𝓝 (0, 0)) (𝓝 0)).comp hlim
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hlim_sq (δ ^ 2) (sq_pos_of_pos hδ)
  set T₁ : ℝ := max T₀ 0; have hT₁_nn : 0 ≤ T₁ := le_max_right _ _
  have hsh : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun u ↦ T₁ + u) 1 (Ici 0) s := fun s _ ↦
    ((hasDerivAt_id s).const_add T₁).hasDerivWithinAt
  have hFG_shift : IsCharacteristicFG d ν (fun s ↦ F (T₁ + s)) (fun s ↦ G (T₁ + s)) (Ici 0) :=
    fun s hs ↦ ⟨((hFG (T₁ + s) (add_nonneg hT₁_nn hs)).1.comp s (hsh s hs)
        (fun _ hx ↦ add_nonneg hT₁_nn hx)).congr_deriv (by simp),
      ((hFG (T₁ + s) (add_nonneg hT₁_nn hs)).2.comp s (hsh s hs)
        (fun _ hx ↦ add_nonneg hT₁_nn hx)).congr_deriv (by simp)⟩
  obtain ⟨hexp_tail, _⟩ := hloc hFG_shift (by
    rw [add_zero]; have h1 := hT₀ T₁ (le_max_left _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1)
  set K₀ : ℝ := phiAbsBound d ν GMinus GPlus (FMax ^ 2)
  set R₁ : ℝ := Real.sqrt (C * (F T₁ ^ 2 + G T₁ ^ 2))
  set K₁ : ℝ := (((d : ℝ) + 2) / 2 + ((d : ℝ) - 2) * ν +
    (|((d : ℝ) - 2) * ((d : ℝ) - 4)| / 4) * FMax) * R₁
  have hd2_nn : (0 : ℝ) ≤ (d : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith
  have hFMax_nn : 0 ≤ FMax := (abs_nonneg (F 0)).trans (hFG_bdd 0 le_rfl).2.2
  have htail_bound : ∀ t ≥ T₁, |hillPerturb d ν F G t| ≤ K₁ * Real.exp (-(c / 2) * (t - T₁)) := by
    intro t ht; set E : ℝ := R₁ * Real.exp (-(c / 2) * (t - T₁))
    have hsq := hexp_tail (t - T₁) (sub_nonneg.mpr ht); rw [add_sub_cancel, add_zero] at hsq
    have hnorm : Real.sqrt (F t ^ 2 + G t ^ 2) ≤ E :=
      (Real.sqrt_le_sqrt hsq).trans_eq (by
        rw [Real.sqrt_mul (mul_nonneg hC.le (by positivity)), ← Real.exp_half]; congr 2; ring)
    have hF_le : |F t| ≤ E := ((Real.sqrt_sq_eq_abs _).symm.le.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))).trans hnorm
    have hG_le : |G t| ≤ E := ((Real.sqrt_sq_eq_abs _).symm.le.trans
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))).trans hnorm
    have hF2_le : F t ^ 2 ≤ FMax * E := by
      rw [← sq_abs, sq]
      exact mul_le_mul (hFG_bdd t (hT₁_nn.trans ht)).2.2 hF_le (abs_nonneg _) hFMax_nn
    have htri := abs_hillPerturb_le_phiAbsBound hd hν.le
      (GMinus := -|G t|) (GPlus := |G t|) (fMaxSq := F t ^ 2) (neg_abs_le _) (le_abs_self _) le_rfl
    simp only [phiAbsBound, neg_neg, max_self, Real.sqrt_sq_eq_abs] at htri
    exact htri.trans ((by gcongr : _ ≤ (((d : ℝ) + 2) / 2) * E + ((d : ℝ) - 2) * ν * E +
      (|((d : ℝ) - 2) * ((d : ℝ) - 4)| / 4) * (FMax * E)).trans_eq (by dsimp only [K₁, E]; ring))
  have hpc := continuousOn_abs_hillPerturb (d := d) (ν := ν)
    (fun t ht ↦ (hFG t ht).1.continuousWithinAt) (fun t ht ↦ (hFG t ht).2.continuousWithinAt)
  refine ⟨K₀ * T₁ + K₁ * (2 / c), ?_⟩; rintro _ ⟨⟨t, ht⟩, rfl⟩
  set M : ℝ := max t T₁; have htM : t ≤ M := le_max_left _ _; have hT₁M : T₁ ≤ M := le_max_right _ _
  have hmono : ∫ τ in (0 : ℝ)..t, |hillPerturb d ν F G τ| ≤
      ∫ τ in (0 : ℝ)..M, |hillPerturb d ν F G τ| := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((hpc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) ht)
      ((hpc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht))).intervalIntegrable_of_Icc
        (μ := volume) htM)
    linarith [intervalIntegral.integral_nonneg (μ := volume) htM fun τ _ ↦
      abs_nonneg (hillPerturb d ν F G τ)]
  have hti : IntervalIntegrable (fun s ↦ |hillPerturb d ν F G s|) volume T₁ M :=
    ((hpc.mono (Ici_subset_Ici.mpr hT₁_nn)).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT₁M
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hpc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hT₁_nn) hti
  have hpart1 : ∫ τ in (0 : ℝ)..T₁, |hillPerturb d ν F G τ| ≤ K₀ * T₁ := by
    simpa [intervalIntegral.integral_const, mul_comm] using intervalIntegral.integral_mono_on
      hT₁_nn ((hpc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT₁_nn)
      (intervalIntegrable_const (μ := volume)) fun τ hτ ↦
        abs_hillPerturb_le_phiAbsBound hd hν.le (hFG_bdd τ hτ.1).1 (hFG_bdd τ hτ.1).2.1
          (by have := (hFG_bdd τ hτ.1).2.2; rw [← sq_abs]; gcongr)
  have hpart2 : ∫ τ in T₁..M, |hillPerturb d ν F G τ| ≤ K₁ * (2 / c) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := T₁) (b := M)
      (f' := fun τ ↦ K₁ * Real.exp (-(c / 2) * (τ - T₁)))
      (fun s _ ↦ ((((hasDerivAt_id s).sub_const T₁).const_mul (-(c / 2))).exp.const_mul
        (-K₁ * (2 / c))).congr_deriv (by simp only [id_eq]; field_simp [hc.ne']))
      (Continuous.intervalIntegrable (by fun_prop) T₁ M)
    have h1 := intervalIntegral.integral_mono_on hT₁M hti
      (Continuous.intervalIntegrable (by fun_prop) T₁ M) fun τ hτ ↦ htail_bound τ hτ.1
    simp only [id_eq] at hftc; rw [hftc, sub_self, mul_zero, Real.exp_zero, mul_one] at h1
    linarith [show 0 ≤ K₁ * (2 / c) * Real.exp (-(c / 2) * (M - T₁)) by positivity]
  linarith

/-! ### 2. Repaired Theorem 2(a) & Theorem 2(b) (`\eqref{suffcond1}`, `\eqref{suffcond2}`) -/

/-- Repaired Theorem 2(a) functional `ℱ₁^sharp` along a characteristic, incorporating the sharp
Bellman exponent `(2 √(1 - ν^2 / 4))⁻¹` (`\eqref{suffcond1}`). -/
noncomputable def f1Sharp (ν MPlus H₀ H₁ intAbsPerturbInf : ℝ) : ℝ :=
  f1Functional ν MPlus H₀ H₁ ((2 * Real.sqrt (1 - ν ^ 2 / 4))⁻¹ * intAbsPerturbInf)

theorem f1Sharp_def (ν MPlus H₀ H₁ intAbsPerturbInf : ℝ) :
    f1Sharp ν MPlus H₀ H₁ intAbsPerturbInf =
      f1Functional ν MPlus H₀ H₁ ((2 * Real.sqrt (1 - ν ^ 2 / 4))⁻¹ * intAbsPerturbInf) := by rfl

/-- Repaired Theorem 2(b) finite-horizon functional `ℱ₂^sharp(T)` along a characteristic,
bounding `|J - (1 - ν^2 / 4)|` by `phiAbsBound` with the sharp Bellman factor
`(2 √(1 - ν^2 / 4))⁻¹` (`\eqref{suffcond2}`). -/
noncomputable def f2Sharp (d : ℕ) (T ν MPlus GMinus GPlus fMaxSq H₀ H₁ : ℝ) : ℝ :=
  f1Functional ν MPlus H₀ H₁
    ((2 * Real.sqrt (1 - ν ^ 2 / 4))⁻¹ * phiAbsBound d ν GMinus GPlus fMaxSq * T)

theorem f2Sharp_def (d : ℕ) (T ν MPlus GMinus GPlus fMaxSq H₀ H₁ : ℝ) :
    f2Sharp d T ν MPlus GMinus GPlus fMaxSq H₀ H₁ =
      f1Functional ν MPlus H₀ H₁
        ((2 * Real.sqrt (1 - ν ^ 2 / 4))⁻¹ * phiAbsBound d ν GMinus GPlus fMaxSq * T) := by rfl

private theorem inv_two_sqrt_le_one_of_le_sqrt_three {ν : ℝ} (hν0 : 0 < ν)
    (hν3 : ν ≤ Real.sqrt 3) : (2 * Real.sqrt (1 - ν ^ 2 / 4))⁻¹ ≤ 1 := by
  have hν_sq : ν ^ 2 ≤ 3 := by
    have h := mul_self_le_mul_self hν0.le hν3
    rwa [← sq, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h
  have h := Real.sqrt_le_sqrt (show (1 / 4 : ℝ) ≤ 1 - ν ^ 2 / 4 by linarith)
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  exact inv_le_one_of_one_le₀ (by linarith)

/-- For `0 < ν ≤ √3`, `f1Sharp ≤ f1Functional`. -/
theorem f1Sharp_le_f1Functional_of_le_sqrt_three {ν MPlus H₀ H₁ intAbsPerturbInf : ℝ}
    (hν0 : 0 < ν) (hν3 : ν ≤ Real.sqrt 3) (hM : 0 ≤ MPlus) (hint : 0 ≤ intAbsPerturbInf) :
    f1Sharp ν MPlus H₀ H₁ intAbsPerturbInf ≤ f1Functional ν MPlus H₀ H₁ intAbsPerturbInf := by
  rw [f1Sharp_def, f1Functional_def, f1Functional_def]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by nlinarith [inv_two_sqrt_le_one_of_le_sqrt_three hν0 hν3])) (by positivity)

/-- In `d = 2, 4`, for `0 < ν ≤ √3`, `GMinus ≤ 0`, `GPlus ≤ -GMinus`: `f2Sharp ≤ f2Functional`. -/
theorem f2Sharp_le_f2Functional_of_le_sqrt_three_dim24 {d : ℕ} (hd : d = 2 ∨ d = 4)
    {T ν MPlus GMinus GPlus fMaxSq H₀ H₁ : ℝ}
    (hν0 : 0 < ν) (hν3 : ν ≤ Real.sqrt 3) (hT : 0 < T) (hM : 0 ≤ MPlus)
    (hGMinus : GMinus ≤ 0) (hGsym : GPlus ≤ -GMinus) :
    f2Sharp d T ν MPlus GMinus GPlus fMaxSq H₀ H₁ ≤
      f2Functional T ν MPlus (jPlusSharp d ν GMinus fMaxSq) H₀ H₁ := by
  rw [f2Sharp_def, f1Functional_def, f2Functional_def]
  have hmax : max (-GMinus) GPlus = -GMinus := max_eq_left hGsym
  have hphi_eq : phiAbsBound d ν GMinus GPlus fMaxSq =
      jPlusSharp d ν GMinus fMaxSq - 1 + ν ^ 2 / 4 := by
    rcases hd with rfl | rfl <;> simp [phiAbsBound_def, jPlusSharp_def, hmax] <;> ring
  have hphi_nn : 0 ≤ phiAbsBound d ν GMinus GPlus fMaxSq := by
    rcases hd with rfl | rfl <;> simp [phiAbsBound_def,
      hmax] <;> nlinarith [Real.sqrt_nonneg fMaxSq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [← hphi_eq]
  nlinarith [inv_two_sqrt_le_one_of_le_sqrt_three hν0 hν3, mul_nonneg hphi_nn hT.le]

private theorem hillIntegral_abs_le_of_bound {d : ℕ} {ν : ℝ} (hν0 : 0 < ν)
    {intF H : ℝ → ℝ} (hintF_cont : ContinuousOn intF (Ici 0)) (hH_cont : ContinuousOn H (Ici 0))
    {MPlus HBar t : ℝ} (ht : 0 ≤ t) (hM : ∀ τ ∈ Icc 0 t, radonWeightS d intF τ ≤ MPlus)
    (hH : ∀ τ ∈ Icc 0 t, |H τ| ≤ HBar) :
    |∫ τ in (0 : ℝ)..t, H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ| ≤
      (2 / ν) * MPlus * HBar * (1 - Real.exp (-(ν / 2) * t)) := by
  have hH_nn : 0 ≤ HBar := (abs_nonneg _).trans (hH 0 (left_mem_Icc.mpr ht))
  have hic : ContinuousOn
      (fun τ ↦ H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ) (Ici 0) :=
    (hH_cont.mul (Continuous.continuousOn (by fun_prop))).mul
      (Continuous.comp_continuousOn Real.continuous_exp (continuousOn_const.mul hintF_cont))
  have habs_le : |∫ τ in (0 : ℝ)..t, H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ| ≤
      ∫ τ in (0 : ℝ)..t, (HBar * MPlus) * Real.exp (-(ν / 2) * τ) := by
    refine (intervalIntegral.abs_integral_le_integral_abs ht).trans
      (intervalIntegral.integral_mono_on ht
        ((hic.mono Icc_subset_Ici_self).norm.intervalIntegrable_of_Icc ht)
        (Continuous.intervalIntegrable (by fun_prop) 0 t) fun τ hτ ↦ ?_)
    have hMτ := hM τ hτ; simp only [radonWeightS_def] at hMτ ⊢
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_right (hH τ hτ) (Real.exp_pos (-(ν / 2) * τ)).le)
      hMτ (Real.exp_pos _).le (mul_nonneg hH_nn (Real.exp_pos (-(ν / 2) * τ)).le)
    linarith [show HBar * Real.exp (-(ν / 2) * τ) * MPlus =
      (HBar * MPlus) * Real.exp (-(ν / 2) * τ) by ring]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f' := fun τ ↦ (HBar * MPlus) * Real.exp (-(ν / 2) * τ))
    (fun s _ ↦ ((((hasDerivAt_id s).const_mul (-(ν / 2))).exp.const_mul
      (-(HBar * MPlus) * (2 / ν))).congr_deriv (by simp only [id_eq]; field_simp [hν0.ne'])))
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  simp only [id_eq] at hftc
  rw [hftc, mul_zero, Real.exp_zero, mul_one] at habs_le; exact habs_le.trans_eq (by ring)

/-- Quantitative Hill-integral lower bound: if `(2 / ν) * MPlus * HBar ≤ θ`, then
`∫₀ᵗ H(τ) exp(-(ν/2) τ) S(τ) dτ ≥ -θ` uniformly for all `t ≥ 0`. -/
theorem hillIntegral_ge_neg_of_bound {d : ℕ} {ν : ℝ} (hν0 : 0 < ν)
    {intF H : ℝ → ℝ} (hintF_cont : ContinuousOn intF (Ici 0)) (hH_cont : ContinuousOn H (Ici 0))
    {MPlus HBar θ t : ℝ} (ht : 0 ≤ t) (hM : ∀ τ ∈ Icc 0 t, radonWeightS d intF τ ≤ MPlus)
    (hH : ∀ τ ∈ Icc 0 t, |H τ| ≤ HBar) (hthresh : (2 / ν) * MPlus * HBar ≤ θ) :
    -θ ≤ ∫ τ in (0 : ℝ)..t, H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ := by
  have hM_nn : 0 ≤ MPlus := (Real.exp_pos _).le.trans (hM 0 (left_mem_Icc.mpr ht))
  have hH_nn : 0 ≤ HBar := (abs_nonneg _).trans (hH 0 (left_mem_Icc.mpr ht))
  have : 0 ≤ (2 / ν) * MPlus * HBar := by positivity
  nlinarith [(abs_le.mp (hillIntegral_abs_le_of_bound hν0 hintF_cont hH_cont ht hM hH)).1,
    Real.exp_pos (-(ν / 2) * t)]

/-- Core Hill-integral positivity bound (`\eqref{intH}`): whenever `radonWeightS d intF τ ≤ MPlus`
and `|H τ| ≤ HBar` on `[0, t]` (`t ≥ 0`) with `(2 / ν) * MPlus * HBar ≤ 1`, the Radon denominator
satisfies `1 + ∫₀ᵗ H(τ) exp(-(ν/2) τ) S(τ) dτ > 0`. -/
theorem hillIntegral_gt_neg_one_of_bound {d : ℕ} {ν : ℝ} (hν0 : 0 < ν)
    {intF H : ℝ → ℝ} (hintF_cont : ContinuousOn intF (Ici 0)) (hH_cont : ContinuousOn H (Ici 0))
    {MPlus HBar t : ℝ} (ht : 0 ≤ t) (hM : ∀ τ ∈ Icc 0 t, radonWeightS d intF τ ≤ MPlus)
    (hH : ∀ τ ∈ Icc 0 t, |H τ| ≤ HBar) (hthresh : (2 / ν) * MPlus * HBar ≤ 1) :
    -1 < ∫ τ in (0 : ℝ)..t, H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ := by
  rcases eq_or_lt_of_le ht with rfl | _
  · simp
  · have hM_nn : 0 ≤ MPlus := (Real.exp_pos _).le.trans (hM 0 (left_mem_Icc.mpr ht))
    have hH_nn : 0 ≤ HBar := (abs_nonneg _).trans (hH 0 (left_mem_Icc.mpr ht))
    have habs := hillIntegral_abs_le_of_bound hν0 hintF_cont hH_cont ht hM hH
    rcases eq_or_lt_of_le (mul_nonneg hM_nn hH_nn) with h0 | hpos
    · rw [show (2 / ν) * MPlus * HBar = 0 by rw [mul_assoc, ← h0, mul_zero], zero_mul] at habs
      linarith [(abs_le.mp habs).1]
    · have hmul : 0 < (2 / ν) * MPlus * HBar :=
        mul_assoc (2 / ν) MPlus HBar ▸ mul_pos (by positivity) hpos
      have hstrict : (2 / ν) * MPlus * HBar * (1 - Real.exp (-(ν / 2) * t)) < 1 :=
        (mul_lt_mul_of_pos_left (sub_lt_self 1 (Real.exp_pos (-(ν / 2) * t))) hmul).trans_le
          (by rw [mul_one]; exact hthresh)
      linarith [(abs_le.mp habs).1]

private theorem hillIntegral_gt_neg_one_of_f1Sharp {d : ℕ} {ν MPlus intInf : ℝ}
    (hν0 : 0 < ν) (hν2 : ν < 2) {F G intF H Z : ℝ → ℝ}
    (hFG : IsCharacteristicFG d ν F G (Ici 0)) (hintF : ContinuousOn intF (Ici 0))
    (hHZ : IsHillSol d ν F G H Z (Ici 0)) (hM : ∀ t ∈ Ici (0 : ℝ), radonWeightS d intF t ≤ MPlus)
    (hint_bdd : ∀ t ∈ Ici (0 : ℝ), ∫ τ in (0 : ℝ)..t, |hillPerturb d ν F G τ| ≤ intInf)
    (hf1 : f1Sharp ν MPlus (H 0) (Z 0) intInf ≤ 1) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    -1 < ∫ τ in (0 : ℝ)..t, H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ := by
  have hpc := continuousOn_abs_hillPerturb (d := d) (ν := ν)
    (fun s hs ↦ (hFG s hs).1.continuousWithinAt) (fun s hs ↦ (hFG s hs).2.continuousWithinAt)
  exact hillIntegral_gt_neg_one_of_bound hν0 hintF (fun s hs ↦ (hHZ s hs).1.continuousWithinAt) ht
    (fun τ hτ ↦ hM τ (Icc_subset_Ici_self hτ))
    (fun τ hτ ↦ (bellman_hill_abs_bound hν0 hν2 hHZ
        (fun s hs ↦ hasDerivWithinAt_integral_Ici hpc hs)
        intervalIntegral.integral_same (Icc_subset_Ici_self hτ)).1.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (hint_bdd τ (Icc_subset_Ici_self hτ)) (by positivity))) (Real.sqrt_nonneg _)))
    (by simpa only [f1Sharp_def, f1Functional_def, mul_assoc] using hf1)

private theorem charState_isCharacteristicFG {d : ℕ} {ν R : ℝ} (hR : 0 < R)
    {F₀ G₀ : ℝ → ℝ} {J : Set ℝ} {r₀ : ℝ}
    (hball : ∀ t ∈ J,
      (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 + (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 ≤ R ^ 2) :
    IsCharacteristicFG d ν (fun t ↦ (charState d ν R hR F₀ G₀ t r₀).1)
      (fun t ↦ (charState d ν R hR F₀ G₀ t r₀).2.1) J ∧
    ∀ t ∈ J, HasDerivWithinAt (fun s ↦ (charState d ν R hR F₀ G₀ s r₀).2.2)
      (charState d ν R hR F₀ G₀ t r₀).1 J t := by
  simpa only [charState_apply] using smoothPlasmaFlow_isCharacteristicFG hR
    fun t ht ↦ by simpa only [charState_apply] using hball t ht

private theorem radonQ_eq_one_add_hillIntegral {d : ℕ} {ν R : ℝ} (hR : 0 < R)
    (F₀ G₀ F₀' G₀' : ℝ → ℝ) (r₀ : ℝ)
    (hball : ∀ t ∈ Ici (0 : ℝ),
      (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 + (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 < R ^ 2) :
    (charState d ν R hR F₀ G₀ 0 r₀).1 = F₀ r₀ ∧ (charState d ν R hR F₀ G₀ 0 r₀).2.1 = G₀ r₀ ∧
    (charState d ν R hR F₀ G₀ 0 r₀).2.2 = 0 ∧
    IsCharacteristicFG d ν (fun t ↦ (charState d ν R hR F₀ G₀ t r₀).1)
      (fun t ↦ (charState d ν R hR F₀ G₀ t r₀).2.1) (Ici 0) ∧
    (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ (charState d ν R hR F₀ G₀ s r₀).2.2)
      (charState d ν R hR F₀ G₀ t r₀).1 (Ici 0) t) ∧
    ∃ H Z : ℝ → ℝ, IsHillSol d ν (fun t ↦ (charState d ν R hR F₀ G₀ t r₀).1)
        (fun t ↦ (charState d ν R hR F₀ G₀ t r₀).2.1) H Z (Ici 0) ∧
      H 0 = h0Val (r₀ * F₀' r₀) ∧ Z 0 = h1Val d ν (F₀ r₀) (r₀ * F₀' r₀) (r₀ * G₀' r₀) ∧
      ∀ t ∈ Ici (0 : ℝ), radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀ = 1 + ∫ τ in (0 : ℝ)..t,
        H τ * Real.exp (-(ν / 2) * τ) *
          radonWeightS d (fun s ↦ (charState d ν R hR F₀ G₀ s r₀).2.2) τ := by
  have h0 : charState d ν R hR F₀ G₀ 0 r₀ = (F₀ r₀, G₀ r₀, 0) := by
    simp [charState_apply, smoothPlasmaFlow_zero]
  have hFc0 : (charState d ν R hR F₀ G₀ 0 r₀).1 = F₀ r₀ := congrArg Prod.fst h0
  have hGc0 : (charState d ν R hR F₀ G₀ 0 r₀).2.1 = G₀ r₀ := congrArg (Prod.fst ∘ Prod.snd) h0
  have hi0 : (charState d ν R hR F₀ G₀ 0 r₀).2.2 = 0 := congrArg (Prod.snd ∘ Prod.snd) h0
  obtain ⟨hFG, hintF⟩ := charState_isCharacteristicFG hR fun t ht ↦ (hball t ht).le
  obtain ⟨hQP, hQ0, hP0⟩ := variational_isBlockLinearSolOn hR
    (F₀ := F₀) (G₀ := G₀) (F₀' := F₀') (G₀' := G₀') (J := Ici 0) (r₀ := r₀) hball
  obtain ⟨H, Z, hHZ, hH0, hZ0, _, hQeq⟩ := blockLinear_to_isHillSol ordConnected_Ici
    (le_rfl : (0 : ℝ) ≤ 0) hFG hintF hi0 hQP hQ0 hP0
  rw [hFc0] at hZ0; exact ⟨hFc0, hGc0, hi0, hFG, hintF, H, Z, hHZ, hH0, hZ0, fun t ht ↦ hQeq t ht⟩

/-- Global characteristic and Hill existence from `(f₀, g₀, u₀, v₀)` (`g₀ < 1 / d`), with bounded
`radonWeightS` and $L^1(0, \infty)$ Hill perturbation. -/
theorem exists_global_characteristic_and_hill {d : ℕ} (hd : 2 ≤ d) {ν : ℝ} (hν0 : 0 < ν)
    {f₀ g₀ u₀ v₀ : ℝ} (hg₀ : g₀ < 1 / (d : ℝ)) :
    ∃ F G intF H Z : ℝ → ℝ,
      F 0 = f₀ ∧ G 0 = g₀ ∧ intF 0 = 0 ∧ H 0 = h0Val u₀ ∧ Z 0 = h1Val d ν f₀ u₀ v₀ ∧
      IsCharacteristicFG d ν F G (Ici 0) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt intF (F t) (Ici 0) t) ∧
      IsHillSol d ν F G H Z (Ici 0) ∧
      BddAbove (Set.range fun t : Ici (0 : ℝ) ↦ radonWeightS d intF t) ∧
      BddAbove (Set.range fun t : Ici (0 : ℝ) ↦
        ∫ τ in (0 : ℝ)..(t : ℝ), |hillPerturb d ν F G τ|) := by
  obtain ⟨R, hR, hflow⟩ := exists_uniform_ball_of_lyapunov hd hν0
    (le_trans (abs_nonneg f₀) (le_max_left |f₀| |g₀|)) hg₀
  have hball : ∀ t ∈ Ici (0 : ℝ), (charState d ν R hR (fun _ ↦ f₀) (fun _ ↦ g₀) t 1).1 ^ 2 +
      (charState d ν R hR (fun _ ↦ f₀) (fun _ ↦ g₀) t 1).2.1 ^ 2 < R ^ 2 := fun t ht ↦ by
    simpa only [charState_apply] using
      ((hflow (le_max_left _ _) (le_max_right _ _) le_rfl).1 t ht).1
  obtain ⟨hFc0, hGc0, hi0, hFG, hintF, H, Z, hHZ, hH0, hZ0, _⟩ :=
    radonQ_eq_one_add_hillIntegral hR (fun _ ↦ f₀) (fun _ ↦ g₀) (fun _ ↦ u₀) (fun _ ↦ v₀) 1 hball
  simp only [one_mul] at hH0 hZ0
  obtain ⟨GMinus, _, _, hGPlus, hFG_bdd, _⟩ :=
    characteristicFG_bdd_and_tendsto_zero hd hν0 hFG (by rwa [hGc0])
  have hS_bdd : BddAbove (Set.range fun t : Ici (0 : ℝ) ↦
      radonWeightS d (fun s ↦ (charState d ν R hR (fun _ ↦ f₀) (fun _ ↦ g₀) s 1).2.2) t) := by
    refine ⟨mFactor d GMinus g₀, ?_⟩; rintro _ ⟨⟨t, ht⟩, rfl⟩
    have h := (radonWeightS_bounds_of_G_bounds (by omega) ordConnected_Ici (le_rfl : (0 : ℝ) ≤ 0)
      hFG hintF hi0 (by rwa [hGc0]) hGPlus ht (hFG_bdd t ht).1 (hFG_bdd t ht).2.1).2.2
    rwa [hGc0] at h
  exact ⟨_, _, _, H, Z, hFc0, hGc0, hi0, hH0, hZ0, hFG, hintF, hHZ, hS_bdd,
    integrable_abs_hillPerturb_on_Ici hd hν0 hFG (by rwa [hGc0])⟩

/-- **Single-characteristic repaired Theorem 2(a) (`\eqref{suffcond1}`)**: from `(f₀, g₀, u₀, v₀)`
alone (`g₀ < 1 / d`), constructs global `(F, G, intF, H, Z)` and yields `Q > 0` and global `(u, v)`
whenever `f1Sharp ≤ 1`. -/
theorem theorem2a_single_characteristic {d : ℕ} (hd : 2 ≤ d) {ν : ℝ} (hν0 : 0 < ν) (hν2 : ν < 2)
    {f₀ g₀ u₀ v₀ : ℝ} (hg₀ : g₀ < 1 / (d : ℝ)) :
    ∃ F G intF H Z : ℝ → ℝ,
      F 0 = f₀ ∧ G 0 = g₀ ∧ intF 0 = 0 ∧ H 0 = h0Val u₀ ∧ Z 0 = h1Val d ν f₀ u₀ v₀ ∧
      IsCharacteristicFG d ν F G (Ici 0) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt intF (F t) (Ici 0) t) ∧
      IsHillSol d ν F G H Z (Ici 0) ∧
      BddAbove (Set.range fun t : Ici (0 : ℝ) ↦ radonWeightS d intF t) ∧
      BddAbove (Set.range fun t : Ici (0 : ℝ) ↦
        ∫ τ in (0 : ℝ)..(t : ℝ), |hillPerturb d ν F G τ|) ∧
      ∀ {MPlus intAbsPerturbInf : ℝ},
        (∀ t ∈ Ici (0 : ℝ), radonWeightS d intF t ≤ MPlus) →
        (∀ t ∈ Ici (0 : ℝ), ∫ τ in (0 : ℝ)..t, |hillPerturb d ν F G τ| ≤ intAbsPerturbInf) →
        f1Sharp ν MPlus (h0Val u₀) (h1Val d ν f₀ u₀ v₀) intAbsPerturbInf ≤ 1 →
        (∀ t ∈ Ici (0 : ℝ), 0 < 1 + ∫ τ in (0 : ℝ)..t,
          H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ) ∧
        ∃ u v : ℝ → ℝ, IsPerturbedDivODE d ν F G u v (Ici 0) ∧ u 0 = u₀ ∧ v 0 = v₀ := by
  obtain ⟨F, G, intF, H, Z, hF0, hG0, hintF0, hH0, hZ0, hFG, hintF, hHZ, hS_bdd, hP_bdd⟩ :=
    exists_global_characteristic_and_hill hd hν0 hg₀
  refine ⟨F, G, intF, H, Z, hF0, hG0, hintF0, hH0, hZ0, hFG, hintF, hHZ, hS_bdd, hP_bdd,
    fun {MPlus intAbsPerturbInf} hM hint_bdd hf1 ↦ ?_⟩
  have hgt : ∀ t ∈ Ici (0 : ℝ), -1 < ∫ τ in (0 : ℝ)..t,
      H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ := fun t ht ↦
    hillIntegral_gt_neg_one_of_f1Sharp hν0 hν2 hFG (fun s hs ↦ (hintF s hs).continuousWithinAt)
      hHZ hM hint_bdd (by rwa [hH0, hZ0]) ht
  exact ⟨fun t ht ↦ by linarith [hgt t ht],
    exists_global_isPerturbedDivODE_of_hillIntegral_gt_neg_one hFG hintF hintF0 hHZ hH0
      (by rwa [hF0]) hgt⟩

private theorem reconstruct_c1_and_divODE_of_flow {d : ℕ} {ν R : ℝ} (hR : 0 < R)
    {J_open I : Set ℝ} (hJ_open : IsOpen J_open) (hJ_ord : J_open.OrdConnected)
    (h0J : (0 : ℝ) ∈ J_open) (hIJ : I ⊆ J_open) {F₀ G₀ F₀' G₀' : ℝ → ℝ}
    (hF₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀ (F₀' r) (Ici 0) r)
    (hF₀' : ContinuousOn F₀' (Ici 0))
    (hG₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀ (G₀' r) (Ici 0) r)
    (hG₀' : ContinuousOn G₀' (Ici 0))
    (hball : ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ J_open,
      (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 + (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 < R ^ 2)
    (hQ : ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ J_open, 0 < radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀) :
    ∃ F G F_r G_r : ℝ → ℝ → ℝ, (∀ r ∈ Ici (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
      IsRadialColdPlasmaSol d ν F G F_r G_r I (Ioi 0) ∧
      IsColdPlasmaSol ν (fun t ↦ radialField (d := d) (F t))
        (fun t ↦ radialField (d := d) (G t)) I Set.univ ∧
      (∀ t ∈ I, ContDiff ℝ 1 (radialField (d := d) (F t)) ∧
        ContDiff ℝ 1 (radialField (d := d) (G t))) ∧
      (∀ r₀ ∈ Ici (0 : ℝ), ∃ Fc Gc u v : ℝ → ℝ, Fc 0 = F₀ r₀ ∧ Gc 0 = G₀ r₀ ∧
        u 0 = r₀ * F₀' r₀ ∧ v 0 = r₀ * G₀' r₀ ∧ IsCharacteristicFG d ν Fc Gc I ∧
        IsPerturbedDivODE d ν Fc Gc u v I) := by
  obtain ⟨F, G, F_r, G_r, _, h0, hrad, hcp, hcd, _, _⟩ :=
    exists_radialColdPlasmaSol_of_flow hR hJ_open hJ_ord h0J hIJ hF₀ hF₀' hG₀ hG₀' hball hQ
  refine ⟨F, G, F_r, G_r, h0.1, hrad, hcp, hcd, fun r₀ hr₀ ↦ ?_⟩
  have hball_r : ∀ t ∈ I, (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 +
      (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 < R ^ 2 := fun t ht ↦ hball r₀ hr₀ t (hIJ ht)
  obtain ⟨hQP, hQ0, hP0⟩ := variational_isBlockLinearSolOn hR
    (F₀ := F₀) (G₀ := G₀) (F₀' := F₀') (G₀' := G₀') (J := I) (r₀ := r₀) hball_r
  let Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦
    Matrix.of fun _ _ ↦ radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀
  let P : ℝ → Matrix (Fin 2) (Fin 1) ℝ := uvMatrix
    (fun t ↦ radonP1 d ν R hR F₀ G₀ F₀' G₀' t r₀) (fun t ↦ radonP2 d ν R hR F₀ G₀ F₀' G₀' t r₀)
  let u : ℝ → ℝ := fun t ↦ (P t * (Q t)⁻¹) 0 0; let v : ℝ → ℝ := fun t ↦ (P t * (Q t)⁻¹) 1 0
  have hQ0' : Q 0 = 1 := hQ0
  have hP0' : P 0 = uvMatrix (fun _ ↦ r₀ * F₀' r₀) (fun _ ↦ r₀ * G₀' r₀) 0 := hP0
  have huv_eq : uvMatrix u v = fun t ↦ P t * (Q t)⁻¹ :=
    funext fun t ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [u, v]
  exact ⟨fun t ↦ (charState d ν R hR F₀ G₀ t r₀).1, fun t ↦ (charState d ν R hR F₀ G₀ t r₀).2.1,
    u, v, by simp [charState_apply, smoothPlasmaFlow_zero],
    by simp [charState_apply, smoothPlasmaFlow_zero],
    by dsimp only [u]; rw [hQ0', hP0']; simp, by dsimp only [v]; rw [hQ0', hP0']; simp,
    (charState_isCharacteristicFG hR fun t ht ↦ (hball_r t ht).le).1,
    isPerturbedDivODE_iff_isRectRiccatiSolOn.mpr (huv_eq ▸ Matrix.isRectRiccatiSolOn_mul_inv hQP
      fun t ht ↦ by rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
                    exact (hQ r₀ hr₀ t (hIJ ht)).ne'.isUnit)⟩

private theorem theorem2a_flow_pos {d : ℕ} (hd : 2 ≤ d) {ν B GBar : ℝ}
    (hν0 : 0 < ν) (hν2 : ν < 2) (hGBar : GBar < 1 / (d : ℝ))
    {F₀ G₀ F₀' G₀' MPlus intAbsPerturbInf : ℝ → ℝ}
    (hunif : ∀ r ∈ Ici (0 : ℝ), |F₀ r| ≤ B ∧ |G₀ r| ≤ B ∧ G₀ r ≤ GBar ∧
      |r * F₀' r| ≤ B ∧ |r * G₀' r| ≤ B)
    (hbound : ∀ r₀ ∈ Ici (0 : ℝ), ∀ Fc Gc : ℝ → ℝ,
      IsCharacteristicFG d ν Fc Gc (Ici 0) → Fc 0 = F₀ r₀ → Gc 0 = G₀ r₀ →
      (∀ t ∈ Ici (0 : ℝ), mFactor d (Gc t) (G₀ r₀) ≤ MPlus r₀) ∧
      (∀ t ∈ Ici (0 : ℝ), ∫ τ in (0 : ℝ)..t, |hillPerturb d ν Fc Gc τ| ≤ intAbsPerturbInf r₀))
    (hf1 : ∀ r₀ ∈ Ici (0 : ℝ), f1Sharp ν (MPlus r₀) (h0Val (r₀ * F₀' r₀))
      (h1Val d ν (F₀ r₀) (r₀ * F₀' r₀) (r₀ * G₀' r₀)) (intAbsPerturbInf r₀) ≤ 1) :
    ∃ (R : ℝ) (hR : 0 < R) (δ : ℝ), 0 < δ ∧
      (∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Ioi (-δ),
        (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 + (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 < R ^ 2) ∧
      (∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Ioi (-δ), 0 < radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀) := by
  have hB : 0 ≤ B := (abs_nonneg (F₀ 0)).trans (hunif 0 le_rfl).1
  obtain ⟨R, hR, R₀, hR₀, hR₀R, hsub⟩ := exists_uniform_subball_of_lyapunov hd hν0 hB hGBar
  have hball_Ici : ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 + (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 ≤ R₀ ^ 2 :=
    fun r₀ hr₀ t ht ↦ by simpa only [charState_apply] using
      ((hsub (hunif r₀ hr₀).1 (hunif r₀ hr₀).2.1 (hunif r₀ hr₀).2.2.1).1 t ht).1
  obtain ⟨δ, hδ, hleft⟩ := extend_ball_and_radonQ_left (d := d) (ν := ν) hR hR₀ hR₀R hB
    (fun r₀ hr₀ ↦ by
      simpa [charState_apply, smoothPlasmaFlow_zero] using hball_Ici r₀ hr₀ 0 le_rfl)
    (fun r₀ hr₀ ↦ ⟨(hunif r₀ hr₀).2.2.2.1, (hunif r₀ hr₀).2.2.2.2⟩)
  have hQ_Ici : ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      0 < radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀ := fun r₀ hr₀ t ht ↦ by
    obtain ⟨hFc0, hGc0, hi0, hFG, hintF, H, Z, hHZ, hH0, hZ0, hQeq⟩ :=
      radonQ_eq_one_add_hillIntegral hR F₀ G₀ F₀' G₀' r₀
        fun s hs ↦ (hball_Ici r₀ hr₀ s hs).trans_lt (by nlinarith)
    obtain ⟨hM_m, hint_bdd⟩ := hbound r₀ hr₀ _ _ hFG hFc0 hGc0
    rw [hQeq t ht]
    linarith [hillIntegral_gt_neg_one_of_f1Sharp hν0 hν2 hFG
      (fun s hs ↦ (hintF s hs).continuousWithinAt) hHZ (fun s hs ↦ by
        have hSm := (radonWeightS_eq_mFactor (by omega) ordConnected_Ici (le_rfl : (0 : ℝ) ≤ 0)
          hFG hintF hi0 (by rw [hGc0]; exact (hunif r₀ hr₀).2.2.1.trans_lt hGBar) hs).2
        rw [hSm, hGc0]; exact hM_m s hs)
      hint_bdd (by rw [hH0, hZ0]; exact hf1 r₀ hr₀) ht]
  refine ⟨R, hR, δ, hδ, fun r₀ hr₀ t ht ↦ ?_, fun r₀ hr₀ t ht ↦ ?_⟩
  · rcases le_or_gt 0 t with ht0 | ht0
    exacts [(hball_Ici r₀ hr₀ t ht0).trans_lt (by nlinarith),
      (hleft r₀ hr₀ t ⟨le_of_lt ht, ht0.le⟩).1]
  · rcases le_or_gt 0 t with ht0 | ht0
    exacts [hQ_Ici r₀ hr₀ t ht0, (hleft r₀ hr₀ t ⟨le_of_lt ht, ht0.le⟩).2]

/-- **Repaired Theorem 2(a) (`\eqref{suffcond1}`, global Eulerian `C¹` smoothness)**:
under uniformly bounded subcritical `C¹` radial data with `∀ r₀ ≥ 0, f1Sharp ≤ 1`, constructs a
global full-space `C¹` radial solution of `IsColdPlasmaSol` on `[0, ∞) × ℝ^d` and global
perturbed-divergence solutions along all characteristics. -/
theorem theorem2a_global_smoothness {d : ℕ} (hd : 2 ≤ d) {ν B GBar : ℝ}
    (hν0 : 0 < ν) (hν2 : ν < 2) (hGBar : GBar < 1 / (d : ℝ))
    {F₀ G₀ F₀' G₀' MPlus intAbsPerturbInf : ℝ → ℝ}
    (hF₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀ (F₀' r) (Ici 0) r)
    (hF₀' : ContinuousOn F₀' (Ici 0))
    (hG₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀ (G₀' r) (Ici 0) r)
    (hG₀' : ContinuousOn G₀' (Ici 0))
    (hunif : ∀ r ∈ Ici (0 : ℝ), |F₀ r| ≤ B ∧ |G₀ r| ≤ B ∧ G₀ r ≤ GBar ∧
      |r * F₀' r| ≤ B ∧ |r * G₀' r| ≤ B)
    (hbound : ∀ r₀ ∈ Ici (0 : ℝ), ∀ Fc Gc : ℝ → ℝ,
      IsCharacteristicFG d ν Fc Gc (Ici 0) → Fc 0 = F₀ r₀ → Gc 0 = G₀ r₀ →
      (∀ t ∈ Ici (0 : ℝ), mFactor d (Gc t) (G₀ r₀) ≤ MPlus r₀) ∧
      (∀ t ∈ Ici (0 : ℝ), ∫ τ in (0 : ℝ)..t, |hillPerturb d ν Fc Gc τ| ≤ intAbsPerturbInf r₀))
    (hf1 : ∀ r₀ ∈ Ici (0 : ℝ), f1Sharp ν (MPlus r₀) (h0Val (r₀ * F₀' r₀))
      (h1Val d ν (F₀ r₀) (r₀ * F₀' r₀) (r₀ * G₀' r₀)) (intAbsPerturbInf r₀) ≤ 1) :
    ∃ F G F_r G_r : ℝ → ℝ → ℝ, (∀ r ∈ Ici (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
      IsRadialColdPlasmaSol d ν F G F_r G_r (Ici 0) (Ioi 0) ∧
      IsColdPlasmaSol ν (fun t ↦ radialField (d := d) (F t))
        (fun t ↦ radialField (d := d) (G t)) (Ici 0) Set.univ ∧
      (∀ t ∈ Ici (0 : ℝ), ContDiff ℝ 1 (radialField (d := d) (F t)) ∧
        ContDiff ℝ 1 (radialField (d := d) (G t))) ∧
      (∀ r₀ ∈ Ici (0 : ℝ), ∃ Fc Gc u v : ℝ → ℝ, Fc 0 = F₀ r₀ ∧ Gc 0 = G₀ r₀ ∧
        u 0 = r₀ * F₀' r₀ ∧ v 0 = r₀ * G₀' r₀ ∧ IsCharacteristicFG d ν Fc Gc (Ici 0) ∧
        IsPerturbedDivODE d ν Fc Gc u v (Ici 0)) := by
  obtain ⟨R, hR, δ, hδ, hball, hQ⟩ := theorem2a_flow_pos hd hν0 hν2 hGBar hunif hbound hf1
  exact reconstruct_c1_and_divODE_of_flow hR isOpen_Ioi ordConnected_Ioi (neg_lt_zero.mpr hδ)
    (fun t ht ↦ lt_of_lt_of_le (neg_lt_zero.mpr hδ) ht) hF₀ hF₀' hG₀ hG₀' hball hQ

/-- Supremum corollary of `theorem2a_global_smoothness`: if `(⨆ r₀ : Ici 0, f1Sharp ...) < 1`,
global Eulerian `C¹` smoothness holds. -/
theorem theorem2a_global_smoothness_of_iSup_lt_one {d : ℕ} (hd : 2 ≤ d) {ν B GBar : ℝ}
    (hν0 : 0 < ν) (hν2 : ν < 2) (hGBar : GBar < 1 / (d : ℝ))
    {F₀ G₀ F₀' G₀' MPlus intAbsPerturbInf : ℝ → ℝ}
    (hF₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀ (F₀' r) (Ici 0) r)
    (hF₀' : ContinuousOn F₀' (Ici 0))
    (hG₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀ (G₀' r) (Ici 0) r)
    (hG₀' : ContinuousOn G₀' (Ici 0))
    (hunif : ∀ r ∈ Ici (0 : ℝ), |F₀ r| ≤ B ∧ |G₀ r| ≤ B ∧ G₀ r ≤ GBar ∧
      |r * F₀' r| ≤ B ∧ |r * G₀' r| ≤ B)
    (hbound : ∀ r₀ ∈ Ici (0 : ℝ), ∀ Fc Gc : ℝ → ℝ,
      IsCharacteristicFG d ν Fc Gc (Ici 0) → Fc 0 = F₀ r₀ → Gc 0 = G₀ r₀ →
      (∀ t ∈ Ici (0 : ℝ), mFactor d (Gc t) (G₀ r₀) ≤ MPlus r₀) ∧
      (∀ t ∈ Ici (0 : ℝ), ∫ τ in (0 : ℝ)..t, |hillPerturb d ν Fc Gc τ| ≤ intAbsPerturbInf r₀))
    (hbdd : BddAbove (Set.range fun r₀ : Ici (0 : ℝ) ↦ f1Sharp ν (MPlus r₀) (h0Val (r₀ * F₀' r₀))
      (h1Val d ν (F₀ r₀) (r₀ * F₀' r₀) (r₀ * G₀' r₀)) (intAbsPerturbInf r₀)))
    (hsup : (⨆ r₀ : Ici (0 : ℝ), f1Sharp ν (MPlus r₀) (h0Val (r₀ * F₀' r₀))
      (h1Val d ν (F₀ r₀) (r₀ * F₀' r₀) (r₀ * G₀' r₀)) (intAbsPerturbInf r₀)) < 1) :
    ∃ F G F_r G_r : ℝ → ℝ → ℝ, (∀ r ∈ Ici (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
      IsRadialColdPlasmaSol d ν F G F_r G_r (Ici 0) (Ioi 0) ∧
      IsColdPlasmaSol ν (fun t ↦ radialField (d := d) (F t))
        (fun t ↦ radialField (d := d) (G t)) (Ici 0) Set.univ ∧
      (∀ t ∈ Ici (0 : ℝ), ContDiff ℝ 1 (radialField (d := d) (F t)) ∧
        ContDiff ℝ 1 (radialField (d := d) (G t))) ∧
      (∀ r₀ ∈ Ici (0 : ℝ), ∃ Fc Gc u v : ℝ → ℝ, Fc 0 = F₀ r₀ ∧ Gc 0 = G₀ r₀ ∧
        u 0 = r₀ * F₀' r₀ ∧ v 0 = r₀ * G₀' r₀ ∧ IsCharacteristicFG d ν Fc Gc (Ici 0) ∧
        IsPerturbedDivODE d ν Fc Gc u v (Ici 0)) :=
  theorem2a_global_smoothness hd hν0 hν2 hGBar hF₀ hF₀' hG₀ hG₀' hunif hbound
    fun r₀ hr₀ ↦ (le_ciSup hbdd ⟨r₀, hr₀⟩).trans hsup.le

/-- Direct corollary of `theorem2a_global_smoothness` for `0 < ν ≤ √3` using `f1Functional`. -/
theorem theorem2a_global_smoothness_of_f1Functional_le_sqrt_three {d : ℕ} (hd : 2 ≤ d)
    {ν B GBar : ℝ} (hν0 : 0 < ν) (hν3 : ν ≤ Real.sqrt 3) (hGBar : GBar < 1 / (d : ℝ))
    {F₀ G₀ F₀' G₀' MPlus intAbsPerturbInf : ℝ → ℝ}
    (hF₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀ (F₀' r) (Ici 0) r)
    (hF₀' : ContinuousOn F₀' (Ici 0))
    (hG₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀ (G₀' r) (Ici 0) r)
    (hG₀' : ContinuousOn G₀' (Ici 0))
    (hunif : ∀ r ∈ Ici (0 : ℝ), |F₀ r| ≤ B ∧ |G₀ r| ≤ B ∧ G₀ r ≤ GBar ∧
      |r * F₀' r| ≤ B ∧ |r * G₀' r| ≤ B)
    (hbound : ∀ r₀ ∈ Ici (0 : ℝ), ∀ Fc Gc : ℝ → ℝ,
      IsCharacteristicFG d ν Fc Gc (Ici 0) → Fc 0 = F₀ r₀ → Gc 0 = G₀ r₀ →
      (∀ t ∈ Ici (0 : ℝ), mFactor d (Gc t) (G₀ r₀) ≤ MPlus r₀) ∧
      (∀ t ∈ Ici (0 : ℝ), ∫ τ in (0 : ℝ)..t, |hillPerturb d ν Fc Gc τ| ≤ intAbsPerturbInf r₀))
    (hf1 : ∀ r₀ ∈ Ici (0 : ℝ), f1Functional ν (MPlus r₀) (h0Val (r₀ * F₀' r₀))
      (h1Val d ν (F₀ r₀) (r₀ * F₀' r₀) (r₀ * G₀' r₀)) (intAbsPerturbInf r₀) ≤ 1) :
    ∃ F G F_r G_r : ℝ → ℝ → ℝ, (∀ r ∈ Ici (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
      IsRadialColdPlasmaSol d ν F G F_r G_r (Ici 0) (Ioi 0) ∧
      IsColdPlasmaSol ν (fun t ↦ radialField (d := d) (F t))
        (fun t ↦ radialField (d := d) (G t)) (Ici 0) Set.univ ∧
      (∀ t ∈ Ici (0 : ℝ), ContDiff ℝ 1 (radialField (d := d) (F t)) ∧
        ContDiff ℝ 1 (radialField (d := d) (G t))) ∧
      (∀ r₀ ∈ Ici (0 : ℝ), ∃ Fc Gc u v : ℝ → ℝ, Fc 0 = F₀ r₀ ∧ Gc 0 = G₀ r₀ ∧
        u 0 = r₀ * F₀' r₀ ∧ v 0 = r₀ * G₀' r₀ ∧ IsCharacteristicFG d ν Fc Gc (Ici 0) ∧
        IsPerturbedDivODE d ν Fc Gc u v (Ici 0)) := by
  have hν2 : ν < 2 := hν3.trans_lt (by rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]; norm_num)
  refine theorem2a_global_smoothness hd hν0 hν2 hGBar hF₀ hF₀' hG₀ hG₀' hunif hbound fun r₀ hr₀ ↦ ?_
  obtain ⟨Fc, Gc, _, _, _, hFc0, hGc0, _, _, _, hFG, _, _, _, _⟩ :=
    exists_global_characteristic_and_hill hd hν0 (u₀ := 0) (v₀ := 0)
      ((hunif r₀ hr₀).2.2.1.trans_lt hGBar)
  obtain ⟨hM_m, hint_bdd⟩ := hbound r₀ hr₀ Fc Gc hFG hFc0 hGc0
  have hu0 : 0 < 1 - (d : ℝ) * G₀ r₀ := sub_pos.mpr
    ((lt_div_iff₀' (Nat.cast_pos.mpr (by omega))).mp ((hunif r₀ hr₀).2.2.1.trans_lt hGBar))
  have hM_nn : 0 ≤ MPlus r₀ := by
    have h0 := hM_m 0 le_rfl
    rw [hGc0, mFactor_def, div_self hu0.ne', Real.one_rpow] at h0; linarith
  exact (f1Sharp_le_f1Functional_of_le_sqrt_three hν0 hν3 hM_nn
    (by simpa [intervalIntegral.integral_same] using hint_bdd 0 le_rfl)).trans (hf1 r₀ hr₀)

/-- **`C²` Euler–Poisson upgrade of Theorem 2(a)**: constructs a global classical solution
`(n, V, Φ, ∇Φ)` of `IsEulerPoissonSol` on `[0, ∞) × ℝ^d` with `C¹` radial fields. -/
theorem theorem2a_eulerPoisson {d : ℕ} (hd : 2 ≤ d) {ν B GBar : ℝ}
    (hν0 : 0 < ν) (hν2 : ν < 2) (hGBar : GBar < 1 / (d : ℝ))
    {F₀ G₀ F₀' G₀' F₀'' G₀'' MPlus intAbsPerturbInf : ℝ → ℝ}
    (hF₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀ (F₀' r) (Ici 0) r)
    (hF₀' : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀' (F₀'' r) (Ici 0) r)
    (hF₀'' : ContinuousOn F₀'' (Ici 0))
    (hG₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀ (G₀' r) (Ici 0) r)
    (hG₀' : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀' (G₀'' r) (Ici 0) r)
    (hG₀'' : ContinuousOn G₀'' (Ici 0))
    (hunif : ∀ r ∈ Ici (0 : ℝ), |F₀ r| ≤ B ∧ |G₀ r| ≤ B ∧ G₀ r ≤ GBar ∧
      |r * F₀' r| ≤ B ∧ |r * G₀' r| ≤ B)
    (hbound : ∀ r₀ ∈ Ici (0 : ℝ), ∀ Fc Gc : ℝ → ℝ,
      IsCharacteristicFG d ν Fc Gc (Ici 0) → Fc 0 = F₀ r₀ → Gc 0 = G₀ r₀ →
      (∀ t ∈ Ici (0 : ℝ), mFactor d (Gc t) (G₀ r₀) ≤ MPlus r₀) ∧
      (∀ t ∈ Ici (0 : ℝ), ∫ τ in (0 : ℝ)..t, |hillPerturb d ν Fc Gc τ| ≤ intAbsPerturbInf r₀))
    (hf1 : ∀ r₀ ∈ Ici (0 : ℝ), f1Sharp ν (MPlus r₀) (h0Val (r₀ * F₀' r₀))
      (h1Val d ν (F₀ r₀) (r₀ * F₀' r₀) (r₀ * G₀' r₀)) (intAbsPerturbInf r₀) ≤ 1) :
    ∃ F G F_r G_r : ℝ → ℝ → ℝ, (∀ r ∈ Ici (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
      IsRadialColdPlasmaSol d ν F G F_r G_r (Ici 0) (Ioi 0) ∧
      IsColdPlasmaSol ν (fun t ↦ radialField (d := d) (F t))
        (fun t ↦ radialField (d := d) (G t)) (Ici 0) Set.univ ∧
      IsEulerPoissonSol ν (fun t x ↦ 1 - euclidDiv (radialField (d := d) (G t)) x)
        (fun t ↦ radialField (d := d) (F t)) (fun t ↦ radialPotential (d := d) (G t))
        (fun t x ↦ -radialField (d := d) (G t) x) (Ici 0) Set.univ ∧
      (∀ t ∈ Ici (0 : ℝ), ContDiff ℝ 1 (radialField (d := d) (F t)) ∧
        ContDiff ℝ 1 (radialField (d := d) (G t))) := by
  obtain ⟨R, hR, δ, hδ, hball, hQ⟩ := theorem2a_flow_pos hd hν0 hν2 hGBar hunif hbound hf1
  obtain ⟨F, G, F_r, G_r, _, h0, hrad, hcp, hEP, _, _, hcd, _, _⟩ :=
    exists_eulerPoissonSol_of_flow (I := Ici 0) hR isOpen_Ioi ordConnected_Ioi
      (neg_lt_zero.mpr hδ) (fun t ht ↦ lt_of_lt_of_le (neg_lt_zero.mpr hδ) ht)
      hF₀ hF₀' hF₀'' hG₀ hG₀' hG₀'' hball hQ
  exact ⟨F, G, F_r, G_r, h0.1, hrad, hcp, hEP, hcd⟩

private theorem theorem2b_flow_pos {d : ℕ} (hd : 2 ≤ d) {ν T B GBar θ : ℝ}
    (hν0 : 0 < ν) (hν2 : ν < 2) (hT : 0 < T) (hGBar : GBar < 1 / (d : ℝ)) (hθ : θ < 1)
    {F₀ G₀ F₀' G₀' GMinus GPlus fMaxSq : ℝ → ℝ}
    (hunif : ∀ r ∈ Ici (0 : ℝ), |F₀ r| ≤ B ∧ |G₀ r| ≤ B ∧ G₀ r ≤ GBar ∧
      |r * F₀' r| ≤ B ∧ |r * G₀' r| ≤ B)
    (hG_sub : ∀ r₀ ∈ Ici (0 : ℝ), GMinus r₀ ≤ G₀ r₀ ∧ G₀ r₀ ≤ GPlus r₀ ∧ GPlus r₀ < 1 / (d : ℝ))
    (hsublevel : ∀ r₀ ∈ Ici (0 : ℝ), ∀ Gv Fv : ℝ,
      Gv < 1 / (d : ℝ) → lyapunovPhi d Gv Fv ≤ lyapunovPhi d (G₀ r₀) (F₀ r₀) →
      GMinus r₀ ≤ Gv ∧ Gv ≤ GPlus r₀ ∧ Fv ^ 2 ≤ fMaxSq r₀)
    (hf2 : ∀ r₀ ∈ Ici (0 : ℝ), f2Sharp d T ν (mFactor d (GMinus r₀) (G₀ r₀)) (GMinus r₀)
      (GPlus r₀) (fMaxSq r₀) (h0Val (r₀ * F₀' r₀))
      (h1Val d ν (F₀ r₀) (r₀ * F₀' r₀) (r₀ * G₀' r₀)) ≤ θ) :
    ∃ (R : ℝ) (hR : 0 < R) (δ₁ δ₂ : ℝ), 0 < δ₁ ∧ 0 < δ₂ ∧
      (∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Ioo (-δ₁) (T + δ₂),
        (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 + (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 < R ^ 2) ∧
      (∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Ioo (-δ₁) (T + δ₂), 0 < radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨R, hR, R₀, hR₀, hR₀R, hsub⟩ :=
    exists_uniform_subball_of_lyapunov hd hν0 ((abs_nonneg (F₀ 0)).trans (hunif 0 le_rfl).1) hGBar
  have hball_Ici : ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ),
      (charState d ν R hR F₀ G₀ t r₀).1 ^ 2 + (charState d ν R hR F₀ G₀ t r₀).2.1 ^ 2 ≤ R₀ ^ 2 ∧
      (charState d ν R hR F₀ G₀ t r₀).2.1 < 1 / (d : ℝ) := fun r₀ hr₀ t ht ↦ by
    simpa only [charState_apply] using
      (hsub (hunif r₀ hr₀).1 (hunif r₀ hr₀).2.1 (hunif r₀ hr₀).2.2.1).1 t ht
  obtain ⟨δ₁, hδ₁, hleft⟩ := extend_ball_and_radonQ_left (d := d) (ν := ν) hR hR₀ hR₀R
    ((abs_nonneg (F₀ 0)).trans (hunif 0 le_rfl).1) (fun r₀ hr₀ ↦ by
      simpa [charState_apply, smoothPlasmaFlow_zero] using (hball_Ici r₀ hr₀ 0 le_rfl).1)
    (fun r₀ hr₀ ↦ ⟨(hunif r₀ hr₀).2.2.2.1, (hunif r₀ hr₀).2.2.2.2⟩)
  have hQ_Icc : ∀ r₀ ∈ Ici (0 : ℝ), ∀ t ∈ Icc 0 T,
      1 - θ ≤ radonQ d ν R hR F₀ G₀ F₀' G₀' t r₀ := fun r₀ hr₀ t ht ↦ by
    obtain ⟨hFc0, hGc0, hi0, hFG, hintF, H, Z, hHZ, hH0, hZ0, hQeq⟩ :=
      radonQ_eq_one_add_hillIntegral hR F₀ G₀ F₀' G₀' r₀
        fun s hs ↦ (hball_Ici r₀ hr₀ s hs).1.trans_lt (by nlinarith)
    have hbox : ∀ s ∈ Ici (0 : ℝ), GMinus r₀ ≤ (charState d ν R hR F₀ G₀ s r₀).2.1 ∧
        (charState d ν R hR F₀ G₀ s r₀).2.1 ≤ GPlus r₀ ∧
        (charState d ν R hR F₀ G₀ s r₀).1 ^ 2 ≤ fMaxSq r₀ := fun s hs ↦ by
      have hphi := antitoneOn_lyapunovPhi hd1 hν0.le ordConnected_Ici hFG
        (fun u hu ↦ (hball_Ici r₀ hr₀ u hu).2) (le_rfl : (0 : ℝ) ≤ 0) hs hs
      dsimp only at hphi; rw [hFc0, hGc0] at hphi
      exact hsublevel r₀ hr₀ _ _ (hball_Ici r₀ hr₀ s hs).2 hphi
    rw [hQeq t ht.1]
    linarith [hillIntegral_ge_neg_of_bound hν0 (θ := θ) (fun s hs ↦ (hintF s hs).continuousWithinAt)
      (fun s hs ↦ (hHZ s hs).1.continuousWithinAt) ht.1 (fun τ hτ ↦ by
        have h := (radonWeightS_bounds_of_G_bounds hd1 ordConnected_Ici (le_rfl : (0 : ℝ) ≤ 0) hFG
          hintF hi0 (by rw [hGc0]; exact (hunif r₀ hr₀).2.2.1.trans_lt hGBar)
          (hG_sub r₀ hr₀).2.2 hτ.1 (hbox τ hτ.1).1 (hbox τ hτ.1).2.1).2.2
        rwa [hGc0] at h)
      (fun τ hτ ↦ bellman_hill_finiteHorizon_bound hd hν0 hν2 hHZ
        (fun s hs ↦ (hFG s hs).1.continuousWithinAt) (fun s hs ↦ (hFG s hs).2.continuousWithinAt)
        hT (fun s hs ↦ (hbox s hs.1).1) (fun s hs ↦ (hbox s hs.1).2.1)
        (fun s hs ↦ (hbox s hs.1).2.2) ⟨hτ.1, hτ.2.trans ht.2⟩)
      (by
        have h := hf2 r₀ hr₀
        rw [← hH0, ← hZ0, f2Sharp_def, f1Functional_def] at h
        simpa only [mul_assoc] using h)]
  obtain ⟨δ₂, hδ₂, hright⟩ := extend_ball_and_radonQ_right (d := d) (ν := ν) hR hR₀ hR₀R
    ((abs_nonneg (F₀ 0)).trans (hunif 0 le_rfl).1) hT.le (sub_pos.mpr hθ)
    (fun r₀ hr₀ t ht ↦ (hball_Ici r₀ hr₀ t ht.1).1) (fun r₀ hr₀ ↦ hQ_Icc r₀ hr₀ T ⟨hT.le, le_rfl⟩)
    (fun r₀ hr₀ ↦ ⟨(hunif r₀ hr₀).2.2.2.1, (hunif r₀ hr₀).2.2.2.2⟩)
  refine ⟨R, hR, δ₁, δ₂, hδ₁, hδ₂, fun r₀ hr₀ t ht ↦ ?_, fun r₀ hr₀ t ht ↦ ?_⟩
  · rcases le_or_gt t 0 with ht0 | ht0
    · exact (hleft r₀ hr₀ t ⟨ht.1.le, ht0⟩).1
    · rcases le_or_gt t T with htT | htT
      exacts [(hball_Ici r₀ hr₀ t ht0.le).1.trans_lt (by nlinarith),
        (hright r₀ hr₀ t ⟨htT.le, ht.2.le⟩).1]
  · rcases le_or_gt t 0 with ht0 | ht0
    · exact (hleft r₀ hr₀ t ⟨ht.1.le, ht0⟩).2
    · rcases le_or_gt t T with htT | htT
      exacts [by linarith [hQ_Icc r₀ hr₀ t ⟨ht0.le, htT⟩], (hright r₀ hr₀ t ⟨htT.le, ht.2.le⟩).2]

/-- **Repaired Theorem 2(b) (`\eqref{suffcond2}`, finite-horizon Eulerian `C¹` smoothness)**:
under initial-data-only Lyapunov sublevel bounds and `f2Sharp ... ≤ θ < 1`, constructs a full-space
`C¹` radial solution of `IsColdPlasmaSol` on `[0, T] × ℝ^d` and characteristic `(Fc, Gc, u, v)`. -/
theorem theorem2b_finiteHorizon_smoothness {d : ℕ} (hd : 2 ≤ d) {ν T B GBar θ : ℝ}
    (hν0 : 0 < ν) (hν2 : ν < 2) (hT : 0 < T) (hGBar : GBar < 1 / (d : ℝ)) (hθ : θ < 1)
    {F₀ G₀ F₀' G₀' GMinus GPlus fMaxSq : ℝ → ℝ}
    (hF₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀ (F₀' r) (Ici 0) r)
    (hF₀' : ContinuousOn F₀' (Ici 0))
    (hG₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀ (G₀' r) (Ici 0) r)
    (hG₀' : ContinuousOn G₀' (Ici 0))
    (hunif : ∀ r ∈ Ici (0 : ℝ), |F₀ r| ≤ B ∧ |G₀ r| ≤ B ∧ G₀ r ≤ GBar ∧
      |r * F₀' r| ≤ B ∧ |r * G₀' r| ≤ B)
    (hG_sub : ∀ r₀ ∈ Ici (0 : ℝ), GMinus r₀ ≤ G₀ r₀ ∧ G₀ r₀ ≤ GPlus r₀ ∧ GPlus r₀ < 1 / (d : ℝ))
    (hsublevel : ∀ r₀ ∈ Ici (0 : ℝ), ∀ Gv Fv : ℝ,
      Gv < 1 / (d : ℝ) → lyapunovPhi d Gv Fv ≤ lyapunovPhi d (G₀ r₀) (F₀ r₀) →
      GMinus r₀ ≤ Gv ∧ Gv ≤ GPlus r₀ ∧ Fv ^ 2 ≤ fMaxSq r₀)
    (hf2 : ∀ r₀ ∈ Ici (0 : ℝ), f2Sharp d T ν (mFactor d (GMinus r₀) (G₀ r₀)) (GMinus r₀)
      (GPlus r₀) (fMaxSq r₀) (h0Val (r₀ * F₀' r₀))
      (h1Val d ν (F₀ r₀) (r₀ * F₀' r₀) (r₀ * G₀' r₀)) ≤ θ) :
    ∃ F G F_r G_r : ℝ → ℝ → ℝ, (∀ r ∈ Ici (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
      IsRadialColdPlasmaSol d ν F G F_r G_r (Icc 0 T) (Ioi 0) ∧
      IsColdPlasmaSol ν (fun t ↦ radialField (d := d) (F t))
        (fun t ↦ radialField (d := d) (G t)) (Icc 0 T) Set.univ ∧
      (∀ t ∈ Icc 0 T, ContDiff ℝ 1 (radialField (d := d) (F t)) ∧
        ContDiff ℝ 1 (radialField (d := d) (G t))) ∧
      (∀ r₀ ∈ Ici (0 : ℝ), ∃ Fc Gc u v : ℝ → ℝ, Fc 0 = F₀ r₀ ∧ Gc 0 = G₀ r₀ ∧
        u 0 = r₀ * F₀' r₀ ∧ v 0 = r₀ * G₀' r₀ ∧ IsCharacteristicFG d ν Fc Gc (Icc 0 T) ∧
        IsPerturbedDivODE d ν Fc Gc u v (Icc 0 T)) := by
  obtain ⟨R, hR, δ₁, δ₂, hδ₁, hδ₂, hball, hQ⟩ :=
    theorem2b_flow_pos hd hν0 hν2 hT hGBar hθ hunif hG_sub hsublevel hf2
  exact reconstruct_c1_and_divODE_of_flow hR isOpen_Ioo ordConnected_Ioo
    ⟨neg_lt_zero.mpr hδ₁, by linarith⟩ (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    hF₀ hF₀' hG₀ hG₀' hball hQ

/-- Direct corollary of `theorem2b_finiteHorizon_smoothness` in `d = 2, 4` for `0 < ν ≤ √3` and
`GPlus ≤ -GMinus`, using `f2Functional`. -/
theorem theorem2b_finiteHorizon_of_f2Functional_dim24 {d : ℕ} (hd : d = 2 ∨ d = 4)
    {ν T B GBar θ : ℝ} (hν0 : 0 < ν) (hν3 : ν ≤ Real.sqrt 3) (hT : 0 < T)
    (hGBar : GBar < 1 / (d : ℝ)) (hθ : θ < 1)
    {F₀ G₀ F₀' G₀' GMinus GPlus fMaxSq : ℝ → ℝ}
    (hF₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀ (F₀' r) (Ici 0) r)
    (hF₀' : ContinuousOn F₀' (Ici 0))
    (hG₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀ (G₀' r) (Ici 0) r)
    (hG₀' : ContinuousOn G₀' (Ici 0))
    (hunif : ∀ r ∈ Ici (0 : ℝ), |F₀ r| ≤ B ∧ |G₀ r| ≤ B ∧ G₀ r ≤ GBar ∧
      |r * F₀' r| ≤ B ∧ |r * G₀' r| ≤ B)
    (hG_sub : ∀ r₀ ∈ Ici (0 : ℝ), GMinus r₀ ≤ G₀ r₀ ∧ G₀ r₀ ≤ GPlus r₀ ∧ GPlus r₀ < 1 / (d : ℝ))
    (hGsym : ∀ r₀ ∈ Ici (0 : ℝ), GPlus r₀ ≤ -GMinus r₀)
    (hsublevel : ∀ r₀ ∈ Ici (0 : ℝ), ∀ Gv Fv : ℝ,
      Gv < 1 / (d : ℝ) → lyapunovPhi d Gv Fv ≤ lyapunovPhi d (G₀ r₀) (F₀ r₀) →
      GMinus r₀ ≤ Gv ∧ Gv ≤ GPlus r₀ ∧ Fv ^ 2 ≤ fMaxSq r₀)
    (hf2 : ∀ r₀ ∈ Ici (0 : ℝ), f2Functional T ν (mFactor d (GMinus r₀) (G₀ r₀))
      (jPlusSharp d ν (GMinus r₀) (fMaxSq r₀)) (h0Val (r₀ * F₀' r₀))
      (h1Val d ν (F₀ r₀) (r₀ * F₀' r₀) (r₀ * G₀' r₀)) ≤ θ) :
    ∃ F G F_r G_r : ℝ → ℝ → ℝ, (∀ r ∈ Ici (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
      IsRadialColdPlasmaSol d ν F G F_r G_r (Icc 0 T) (Ioi 0) ∧
      IsColdPlasmaSol ν (fun t ↦ radialField (d := d) (F t))
        (fun t ↦ radialField (d := d) (G t)) (Icc 0 T) Set.univ ∧
      (∀ t ∈ Icc 0 T, ContDiff ℝ 1 (radialField (d := d) (F t)) ∧
        ContDiff ℝ 1 (radialField (d := d) (G t))) ∧
      (∀ r₀ ∈ Ici (0 : ℝ), ∃ Fc Gc u v : ℝ → ℝ, Fc 0 = F₀ r₀ ∧ Gc 0 = G₀ r₀ ∧
        u 0 = r₀ * F₀' r₀ ∧ v 0 = r₀ * G₀' r₀ ∧ IsCharacteristicFG d ν Fc Gc (Icc 0 T) ∧
        IsPerturbedDivODE d ν Fc Gc u v (Icc 0 T)) := by
  have hd2 : 2 ≤ d := by rcases hd with rfl | rfl <;> omega
  have hν2 : ν < 2 := hν3.trans_lt (by rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]; norm_num)
  refine theorem2b_finiteHorizon_smoothness hd2 hν0 hν2 hT hGBar hθ hF₀ hF₀' hG₀ hG₀'
    hunif hG_sub hsublevel fun r₀ hr₀ ↦ ?_
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hG0_lt : G₀ r₀ < 1 / (d : ℝ) := (hunif r₀ hr₀).2.2.1.trans_lt hGBar
  have hM_nn : 0 ≤ mFactor d (GMinus r₀) (G₀ r₀) := by
    rw [mFactor_def]
    exact Real.rpow_nonneg (div_nonneg (sub_nonneg.mpr ((lt_div_iff₀' hd_pos).mp
      ((hG_sub r₀ hr₀).1.trans_lt hG0_lt)).le)
      (sub_nonneg.mpr ((lt_div_iff₀' hd_pos).mp hG0_lt).le)) _
  exact (f2Sharp_le_f2Functional_of_le_sqrt_three_dim24 hd hν0 hν3 hT hM_nn
    (by linarith [(hG_sub r₀ hr₀).1, (hG_sub r₀ hr₀).2.1, hGsym r₀ hr₀])
    (hGsym r₀ hr₀)).trans (hf2 r₀ hr₀)

/-- **`C²` Euler–Poisson upgrade of Theorem 2(b)**: constructs a classical solution
`(n, V, Φ, ∇Φ)` of `IsEulerPoissonSol` on `[0, T] × ℝ^d` with `C¹` radial fields. -/
theorem theorem2b_eulerPoisson {d : ℕ} (hd : 2 ≤ d) {ν T B GBar θ : ℝ}
    (hν0 : 0 < ν) (hν2 : ν < 2) (hT : 0 < T) (hGBar : GBar < 1 / (d : ℝ)) (hθ : θ < 1)
    {F₀ G₀ F₀' G₀' F₀'' G₀'' GMinus GPlus fMaxSq : ℝ → ℝ}
    (hF₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀ (F₀' r) (Ici 0) r)
    (hF₀' : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt F₀' (F₀'' r) (Ici 0) r)
    (hF₀'' : ContinuousOn F₀'' (Ici 0))
    (hG₀ : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀ (G₀' r) (Ici 0) r)
    (hG₀' : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt G₀' (G₀'' r) (Ici 0) r)
    (hG₀'' : ContinuousOn G₀'' (Ici 0))
    (hunif : ∀ r ∈ Ici (0 : ℝ), |F₀ r| ≤ B ∧ |G₀ r| ≤ B ∧ G₀ r ≤ GBar ∧
      |r * F₀' r| ≤ B ∧ |r * G₀' r| ≤ B)
    (hG_sub : ∀ r₀ ∈ Ici (0 : ℝ), GMinus r₀ ≤ G₀ r₀ ∧ G₀ r₀ ≤ GPlus r₀ ∧ GPlus r₀ < 1 / (d : ℝ))
    (hsublevel : ∀ r₀ ∈ Ici (0 : ℝ), ∀ Gv Fv : ℝ,
      Gv < 1 / (d : ℝ) → lyapunovPhi d Gv Fv ≤ lyapunovPhi d (G₀ r₀) (F₀ r₀) →
      GMinus r₀ ≤ Gv ∧ Gv ≤ GPlus r₀ ∧ Fv ^ 2 ≤ fMaxSq r₀)
    (hf2 : ∀ r₀ ∈ Ici (0 : ℝ), f2Sharp d T ν (mFactor d (GMinus r₀) (G₀ r₀)) (GMinus r₀)
      (GPlus r₀) (fMaxSq r₀) (h0Val (r₀ * F₀' r₀))
      (h1Val d ν (F₀ r₀) (r₀ * F₀' r₀) (r₀ * G₀' r₀)) ≤ θ) :
    ∃ F G F_r G_r : ℝ → ℝ → ℝ, (∀ r ∈ Ici (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r) ∧
      IsRadialColdPlasmaSol d ν F G F_r G_r (Icc 0 T) (Ioi 0) ∧
      IsColdPlasmaSol ν (fun t ↦ radialField (d := d) (F t))
        (fun t ↦ radialField (d := d) (G t)) (Icc 0 T) Set.univ ∧
      IsEulerPoissonSol ν (fun t x ↦ 1 - euclidDiv (radialField (d := d) (G t)) x)
        (fun t ↦ radialField (d := d) (F t)) (fun t ↦ radialPotential (d := d) (G t))
        (fun t x ↦ -radialField (d := d) (G t) x) (Icc 0 T) Set.univ ∧
      (∀ t ∈ Icc 0 T, ContDiff ℝ 1 (radialField (d := d) (F t)) ∧
        ContDiff ℝ 1 (radialField (d := d) (G t))) := by
  obtain ⟨R, hR, δ₁, δ₂, hδ₁, hδ₂, hball, hQ⟩ :=
    theorem2b_flow_pos hd hν0 hν2 hT hGBar hθ hunif hG_sub hsublevel hf2
  obtain ⟨F, G, F_r, G_r, _, h0, hrad, hcp, hEP, _, _, hcd, _, _⟩ :=
    exists_eulerPoissonSol_of_flow (I := Icc 0 T) hR isOpen_Ioo ordConnected_Ioo
      ⟨neg_lt_zero.mpr hδ₁, by linarith⟩ (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      hF₀ hF₀' hF₀'' hG₀ hG₀' hG₀'' hball hQ
  exact ⟨F, G, F_r, G_r, h0.1, hrad, hcp, hEP, hcd⟩

/-! ### 3. Repaired Theorem 2(c) (`\eqref{suffcond3}`) & Sturm Finite-Time Blowup -/

/-- Repaired Theorem 2(c) Sturm blowup functional `ℱ₃^sharp` along a characteristic. -/
noncomputable def f3Sharp (ν MMinus JMinus JPlus H₀ H₁ : ℝ) : ℝ :=
  MMinus * Real.exp (-(ν * Real.pi) / (2 * Real.sqrt JMinus)) *
    (Real.sqrt (H₀ ^ 2 + JPlus⁻¹ * H₁ ^ 2) / Real.sqrt JPlus)

theorem f3Sharp_def (ν MMinus JMinus JPlus H₀ H₁ : ℝ) :
    f3Sharp ν MMinus JMinus JPlus H₀ H₁ =
      MMinus * Real.exp (-(ν * Real.pi) / (2 * Real.sqrt JMinus)) *
        (Real.sqrt (H₀ ^ 2 + JPlus⁻¹ * H₁ ^ 2) / Real.sqrt JPlus) := by rfl

/-- Exact energy monotonicity identity (`line 695`):
`d/dt (H^2 + J_+⁻¹ Z^2) = (2 (J_+ - J) / J_+) H Z`. -/
theorem hasDerivWithinAt_hillPlusEnergy {d : ℕ} {ν JPlus : ℝ} (hJPlus : JPlus ≠ 0)
    {F G H Z : ℝ → ℝ} {J : Set ℝ} (hHZ : IsHillSol d ν F G H Z J) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ H s ^ 2 + JPlus⁻¹ * Z s ^ 2)
      ((2 * (JPlus - hillPotentialJ d ν F G t) / JPlus) * H t * Z t) J t := by
  obtain ⟨hHt, hZt⟩ := hHZ t ht
  refine ((hHt.pow 2).add ((hZt.pow 2).const_mul JPlus⁻¹)).congr_deriv ?_
  field_simp [hJPlus]; ring

private theorem sturm_ratio_le_of_nonpos {d : ℕ} {ν JPlus T_max t_star b RPlus : ℝ}
    (hJPlus : 0 < JPlus) (ht_star_nn : 0 ≤ t_star) (ht_star_lt : t_star < b)
    (hb_le : b ≤ T_max) (hb_q : b ≤ t_star + Real.pi / (2 * Real.sqrt JPlus))
    {F G H Z : ℝ → ℝ} (hHZ : IsHillSol d ν F G H Z (Icc 0 T_max))
    (hJ_hi : ∀ u ∈ Icc 0 T_max, hillPotentialJ d ν F G u ≤ JPlus)
    (hZ_star : Z t_star = 0) (hH_star : H t_star ≤ -RPlus)
    (hH_nonpos : ∀ u ∈ Icc t_star b, H u ≤ 0) :
    ∀ u ∈ Icc t_star b, H u ≤ -RPlus * Real.cos (Real.sqrt JPlus * (u - t_star)) := by
  set ωp : ℝ := Real.sqrt JPlus; have hωp : 0 < ωp := Real.sqrt_pos.mpr hJPlus
  have hcd : ∀ s u, HasDerivWithinAt (fun x ↦ Real.cos (ωp * (x - t_star)))
      (-Real.sin (ωp * (u - t_star)) * ωp) s u := fun _ u ↦ by
    simpa [Function.comp_def] using ((Real.hasDerivAt_cos (ωp * (u - t_star))).comp u
      (((hasDerivAt_id u).sub_const t_star).const_mul ωp)).hasDerivWithinAt
  have hsd : ∀ s u, HasDerivWithinAt (fun x ↦ Real.sin (ωp * (x - t_star)))
      (Real.cos (ωp * (u - t_star)) * ωp) s u := fun _ u ↦ by
    simpa [Function.comp_def] using ((Real.hasDerivAt_sin (ωp * (u - t_star))).comp u
      (((hasDerivAt_id u).sub_const t_star).const_mul ωp)).hasDerivWithinAt
  let W : ℝ → ℝ := fun u ↦
    Z u * Real.cos (ωp * (u - t_star)) + ωp * H u * Real.sin (ωp * (u - t_star))
  have hsub := Icc_subset_Icc ht_star_nn hb_le
  have hW_anti : AntitoneOn W (Icc t_star b) :=
    antitoneOn_of_deriv_nonpos_ordConnected ordConnected_Icc
      (f' := fun u ↦ (JPlus - hillPotentialJ d ν F G u) * H u * Real.cos (ωp * (u - t_star)))
      (fun u hu ↦ ((((hHZ u (hsub hu)).2.mono hsub).mul (hcd _ u)).add
        ((((hHZ u (hsub hu)).1.mono hsub).const_mul ωp).mul (hsd _ u))).congr_deriv
        (by rw [← Real.sq_sqrt hJPlus.le]; ring))
      fun u hu ↦ mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (hJ_hi u (hsub hu))) (hH_nonpos u hu)) (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [mul_nonneg hωp.le (sub_nonneg.mpr hu.1), Real.pi_pos],
          by linarith [mul_le_mul_of_nonneg_left (by linarith [hu.2, hb_q] :
            u - t_star ≤ Real.pi / (2 * ωp)) hωp.le, mul_pi_div_two_mul hωp]⟩)
  have hcos_pos : ∀ u ∈ Ico t_star b, 0 < Real.cos (ωp * (u - t_star)) := fun u hu ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_nonneg hωp.le (sub_nonneg.mpr hu.1), Real.pi_pos],
      by linarith [mul_lt_mul_of_pos_left (by linarith [hu.2, hb_q] :
        u - t_star < Real.pi / (2 * ωp)) hωp, mul_pi_div_two_mul hωp]⟩
  have hQ_anti : AntitoneOn (fun u ↦ H u / Real.cos (ωp * (u - t_star))) (Ico t_star b) :=
    antitoneOn_of_deriv_nonpos_ordConnected ordConnected_Ico
      (f' := fun u ↦ W u / Real.cos (ωp * (u - t_star)) ^ 2)
      (fun u hu ↦ (((hHZ u (hsub (Ico_subset_Icc_self hu))).1.mono
        (Ico_subset_Icc_self.trans hsub)).div (hcd _ u) (hcos_pos u hu).ne').congr_deriv
        (by dsimp only [W]; ring))
      (fun u hu ↦ div_nonpos_of_nonpos_of_nonneg ((by simp [W, hZ_star] : W t_star = 0) ▸
        hW_anti (left_mem_Icc.mpr ht_star_lt.le) (Ico_subset_Icc_self hu) hu.1) (sq_nonneg _))
  have hH_open : ∀ u ∈ Ico t_star b, H u ≤ -RPlus * Real.cos (ωp * (u - t_star)) := fun u hu ↦
    (div_le_iff₀ (hcos_pos u hu)).mp
      ((hQ_anti ⟨le_rfl, ht_star_lt⟩ hu hu.1).trans (by simp [hH_star]))
  intro u hu; rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · exact le_of_tendsto_Ico ht_star_lt (((hHZ u (hsub hu)).1.mono hsub).continuousWithinAt)
      (Continuous.continuousAt (by fun_prop)).continuousWithinAt hH_open
  · exact hH_open u ⟨hu.1, hlt⟩

/-- Sturm lower-frequency comparison (`J ≥ J_- > 0`): starting from `H(0) ≤ 0` and `Z(0) < 0`,
`Z` reaches `0` at some `t_* ∈ (0, π / (2 √J_-)]` with `H(t_*) ≤ -√(H(0)^2 + J_+⁻¹ Z(0)^2)`. -/
theorem hill_reaches_minimum_before_half_period {d : ℕ} {ν JMinus JPlus T_max : ℝ}
    (hJMinus : 0 < JMinus) (hJ_le : JMinus ≤ JPlus) (hT_max : Real.pi / Real.sqrt JMinus ≤ T_max)
    {F G H Z : ℝ → ℝ} (hHZ : IsHillSol d ν F G H Z (Icc 0 T_max))
    (hJ_bnd : ∀ t ∈ Icc 0 T_max,
      JMinus ≤ hillPotentialJ d ν F G t ∧ hillPotentialJ d ν F G t ≤ JPlus)
    (hH0 : H 0 ≤ 0) (hZ0 : Z 0 < 0) :
    ∃ t_star ∈ Ioc 0 (Real.pi / (2 * Real.sqrt JMinus)),
      Z t_star = 0 ∧ (∀ t ∈ Icc 0 t_star, H t ≤ 0 ∧ Z t ≤ 0) ∧
      H t_star ≤ -Real.sqrt (H 0 ^ 2 + JPlus⁻¹ * Z 0 ^ 2) := by
  set ωm : ℝ := Real.sqrt JMinus; set t_half : ℝ := Real.pi / (2 * ωm)
  have hωm : 0 < ωm := Real.sqrt_pos.mpr hJMinus
  have ht_half_pos : 0 < t_half := div_pos Real.pi_pos (by positivity)
  have ht_half_le : t_half ≤ T_max :=
    (div_le_div_of_nonneg_left Real.pi_pos.le hωm (by linarith)).trans hT_max
  have hex_nonneg : ∃ t ∈ Icc 0 t_half, 0 ≤ Z t := by
    by_contra hall_neg; push Not at hall_neg
    let θ : ℝ → ℝ := fun u ↦ Real.arctan (ωm * H u / Z u) - ωm * u
    have hθ_mono : MonotoneOn θ (Icc 0 t_half) := by
      refine monotoneOn_of_deriv_nonneg_ordConnected ordConnected_Icc
        (f' := fun u ↦ (1 + (ωm * H u / Z u) ^ 2)⁻¹ *
          ((ωm * Z u * Z u - ωm * H u * (-hillPotentialJ d ν F G u * H u)) / Z u ^ 2) - ωm)
        (fun u hu ↦ (((Real.hasDerivAt_arctan _).comp_hasDerivWithinAt u
          ((((hHZ u ⟨hu.1, hu.2.trans ht_half_le⟩).1.mono
            (Icc_subset_Icc_right ht_half_le)).const_mul ωm).div
            ((hHZ u ⟨hu.1, hu.2.trans ht_half_le⟩).2.mono (Icc_subset_Icc_right ht_half_le))
            (hall_neg u hu).ne)).sub
          (by simpa using ((hasDerivAt_id u).const_mul ωm).hasDerivWithinAt)).congr_deriv
          (by simp only [Pi.div_apply]; ring)) fun u hu ↦ ?_
      have hJ_ge : ωm ^ 2 ≤ hillPotentialJ d ν F G u :=
        (Real.sq_sqrt hJMinus.le).symm ▸ (hJ_bnd u ⟨hu.1, hu.2.trans ht_half_le⟩).1
      have hnum : (1 + (ωm * H u / Z u) ^ 2) * ωm ≤
          (ωm * Z u * Z u - ωm * H u * (-hillPotentialJ d ν F G u * H u)) / Z u ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_neg (hall_neg u hu)),
          show (1 + (ωm * H u / Z u) ^ 2) * ωm * Z u ^ 2 = ωm * Z u ^ 2 + ωm * ωm ^ 2 * H u ^ 2 by
            rw [div_pow, mul_pow]; field_simp [(hall_neg u hu).ne]]
        linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ_ge hωm.le)
          (sq_nonneg (H u)),
          show ωm * Z u * Z u - ωm * H u * (-hillPotentialJ d ν F G u * H u) =
            ωm * Z u ^ 2 + ωm * hillPotentialJ d ν F G u * H u ^ 2 by ring]
      linarith [(le_inv_mul_iff₀ (by positivity : 0 < 1 + (ωm * H u / Z u) ^ 2)).mpr hnum]
    have hθ0 : 0 ≤ θ 0 := by
      dsimp only [θ]; rw [mul_zero, sub_zero, ← neg_div_neg_eq]
      exact Real.arctan_nonneg.mpr (div_nonneg (by nlinarith) (by linarith))
    have hθ_h := hθ_mono (left_mem_Icc.mpr ht_half_pos.le) ⟨ht_half_pos.le, le_rfl⟩ ht_half_pos.le
    dsimp only [θ] at hθ_h
    linarith [mul_pi_div_two_mul hωm, Real.arctan_lt_pi_div_two (ωm * H t_half / Z t_half)]
  obtain ⟨t₁_ub, ht₁_mem, hZt₁⟩ := hex_nonneg
  have ht₁_pos : 0 < t₁_ub := ht₁_mem.1.lt_of_ne fun h0 ↦ by rw [← h0] at hZt₁; linarith
  obtain ⟨t_star, ht_star_mem, hZ_neg_before, hZ_star⟩ := exists_first_nonneg_Icc ht₁_pos
    (ContinuousOn.mono (fun t ht ↦ (hHZ t ht).2.continuousWithinAt)
      (Icc_subset_Icc_right (ht₁_mem.2.trans ht_half_le))) hZ0 hZt₁
  have ht_star_le_T : t_star ≤ T_max := (ht_star_mem.2.trans ht₁_mem.2).trans ht_half_le
  have hZ_le_star : ∀ t ∈ Icc 0 t_star, Z t ≤ 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    exacts [hZ_star.le, (hZ_neg_before t ⟨ht.1, hlt⟩).le]
  have hH_le_star : ∀ t ∈ Icc 0 t_star, H t ≤ 0 := fun t ht ↦
    ((antitoneOn_of_deriv_nonpos_ordConnected ordConnected_Icc
      (fun u hu ↦ (hHZ u ⟨hu.1, hu.2.trans ht_star_le_T⟩).1.mono
        (Icc_subset_Icc_right ht_star_le_T)) hZ_le_star)
      (left_mem_Icc.mpr ht_star_mem.1.le) ht ht.1).trans hH0
  have hJPlus_pos : 0 < JPlus := lt_of_lt_of_le hJMinus hJ_le
  have hEp0 := (monotoneOn_of_deriv_nonneg_ordConnected ordConnected_Icc
    (fun u hu ↦ (hasDerivWithinAt_hillPlusEnergy hJPlus_pos.ne' hHZ
      ⟨hu.1, hu.2.trans ht_star_le_T⟩).mono (Icc_subset_Icc_right ht_star_le_T))
    (fun u hu ↦ mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (mul_nonneg zero_le_two
        (sub_nonneg.mpr (hJ_bnd u ⟨hu.1, hu.2.trans ht_star_le_T⟩).2)) hJPlus_pos.le)
      (hH_le_star u hu)) (hZ_le_star u hu)))
    (left_mem_Icc.mpr ht_star_mem.1.le) ⟨ht_star_mem.1.le, le_rfl⟩ ht_star_mem.1.le
  simp only [hZ_star, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at hEp0
  have h1 := Real.sqrt_le_sqrt hEp0
  rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (hH_le_star t_star ⟨ht_star_mem.1.le, le_rfl⟩)] at h1
  exact ⟨t_star, ⟨ht_star_mem.1, ht_star_mem.2.trans ht₁_mem.2⟩, hZ_star,
    fun t ht ↦ ⟨hH_le_star t ht, hZ_le_star t ht⟩, by linarith⟩

/-- Sturm upper-frequency comparison on `[t_*, t_* + π / (2 √J_+)]`. -/
theorem hill_quarter_period_upper_bound {d : ℕ} {ν JPlus T_max t_star RPlus : ℝ}
    (hJPlus : 0 < JPlus) (ht_star_nonneg : 0 ≤ t_star)
    (ht_end : t_star + Real.pi / (2 * Real.sqrt JPlus) ≤ T_max)
    {F G H Z : ℝ → ℝ} (hHZ : IsHillSol d ν F G H Z (Icc 0 T_max))
    (hJ_hi : ∀ t ∈ Icc 0 T_max, hillPotentialJ d ν F G t ≤ JPlus)
    (hZ_star : Z t_star = 0) (hR_pos : 0 < RPlus) (hH_star : H t_star ≤ -RPlus) :
    ∀ t ∈ Icc t_star (t_star + Real.pi / (2 * Real.sqrt JPlus)),
      H t ≤ -RPlus * Real.cos (Real.sqrt JPlus * (t - t_star)) := by
  set ωp : ℝ := Real.sqrt JPlus; set t₁ : ℝ := t_star + Real.pi / (2 * ωp)
  have hωp : 0 < ωp := Real.sqrt_pos.mpr hJPlus
  have ht₁_gt : t_star < t₁ := by
    dsimp only [t₁]; linarith [div_pos Real.pi_pos (by positivity : 0 < 2 * ωp)]
  refine sturm_ratio_le_of_nonpos hJPlus ht_star_nonneg ht₁_gt ht_end le_rfl hHZ hJ_hi hZ_star
    hH_star fun t ht ↦ ?_
  by_contra hgt; push Not at hgt
  obtain ⟨u₀, hu₀_mem, hH_neg_before, hH_u₀⟩ := exists_first_nonneg_Icc
    (ht.1.lt_of_ne fun h0 ↦ by rw [← h0] at hgt; linarith)
    (ContinuousOn.mono (fun s hs ↦ (hHZ s hs).1.continuousWithinAt)
      (Icc_subset_Icc ht_star_nonneg (ht.2.trans ht_end))) (by linarith) hgt.le
  have hu₀_lt : u₀ < t := hu₀_mem.2.lt_of_ne fun heq ↦ by rw [heq] at hH_u₀; linarith
  have hbu₀ := sturm_ratio_le_of_nonpos hJPlus ht_star_nonneg hu₀_mem.1
    ((hu₀_mem.2.trans ht.2).trans ht_end) (hu₀_mem.2.trans ht.2) hHZ hJ_hi hZ_star hH_star
    (fun u hu ↦ by rcases eq_or_lt_of_le hu.2 with rfl | hlt
                   exacts [hH_u₀.le, (hH_neg_before u ⟨hu.1, hlt⟩).le]) u₀ ⟨hu₀_mem.1.le, le_rfl⟩
  have hcos_u₀ : 0 < Real.cos (ωp * (u₀ - t_star)) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [mul_nonneg hωp.le (sub_nonneg.mpr hu₀_mem.1.le), Real.pi_pos], by
      have h1 := mul_lt_mul_of_pos_left (by linarith [hu₀_lt, ht.2] : u₀ - t_star < t₁ - t_star) hωp
      have h2 : ωp * (t₁ - t_star) = Real.pi / 2 := by
        dsimp only [t₁]; rw [add_sub_cancel_left]; exact mul_pi_div_two_mul hωp
      linarith⟩
  dsimp only [ωp] at hcos_u₀; linarith [mul_pos hR_pos hcos_u₀]

/-- **General finite-time Radon denominator vanishing**: if the Hill integral drops below `-1` at
`t₁ ∈ (0, T_max]`, then `1 + ∫₀^{t_blow} H(τ) exp(-(ν/2) τ) S(τ) dτ = 0` for some `t_blow`. -/
theorem exists_finiteTime_Q_eq_zero {d : ℕ} {ν T_max t₁ : ℝ}
    (ht₁_pos : 0 < t₁) (ht₁_le : t₁ ≤ T_max)
    {intF H : ℝ → ℝ} (hintF_cont : ContinuousOn intF (Icc 0 T_max))
    (hH_cont : ContinuousOn H (Icc 0 T_max))
    (hdrop : ∫ τ in (0 : ℝ)..t₁, H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ < -1) :
    ∃ t_blow ∈ Ioo 0 T_max,
      1 + ∫ τ in (0 : ℝ)..t_blow, H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ = 0 := by
  let g : ℝ → ℝ := fun τ ↦ H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ
  let Q : ℝ → ℝ := fun t ↦ 1 + ∫ τ in (0 : ℝ)..t, g τ
  have hgext := projIcc_continuous (ht₁_pos.le.trans ht₁_le)
    ((hH_cont.mul (Continuous.continuousOn (by fun_prop))).mul
      (Continuous.comp_continuousOn Real.continuous_exp (continuousOn_const.mul hintF_cont)) :
      ContinuousOn g (Icc 0 T_max))
  have hQ_cont : ContinuousOn Q (Icc 0 t₁) :=
    (continuous_const (y := (1 : ℝ)).add (intervalIntegral.continuous_primitive
      (fun a b ↦ hgext.intervalIntegrable (μ := volume) a b) 0)).continuousOn.congr fun x hx ↦ by
      change 1 + ∫ τ in (0 : ℝ)..x, g τ = 1 + ∫ τ in (0 : ℝ)..x, _
      congr 1; refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      rw [uIcc_of_le hx.1] at hτ
      simp [g, neg_mul, Set.projIcc_of_mem (ht₁_pos.le.trans ht₁_le)
        (Icc_subset_Icc_right (hx.2.trans ht₁_le) hτ)]
  obtain ⟨t_blow, ht_mem, hQ_blow⟩ := intermediate_value_Icc' ht₁_pos.le hQ_cont
    (show (0 : ℝ) ∈ Icc (Q t₁) (Q 0) from ⟨by dsimp only [Q, g]; linarith, by simp [Q]⟩)
  exact ⟨t_blow, ⟨ht_mem.1.lt_of_ne fun h0 ↦ by rw [← h0] at hQ_blow; simp [Q] at hQ_blow,
    (ht_mem.2.trans ht₁_le).lt_of_ne fun heq ↦ by
      rw [le_antisymm ht_mem.2 (heq ▸ ht₁_le)] at hQ_blow; dsimp only [Q, g] at hQ_blow; linarith⟩,
    hQ_blow⟩

/-- **Repaired Theorem 2(c) (`\eqref{suffcond3}`)**: if `1 < f3Sharp`, then at some
`t_blow ∈ (0, π / √J_-)`, `Q` vanishes, no `(u, v)` exists on `[0, t_blow]`, and any solution on
`[0, t_blow)` is unbounded below (`u → -∞`). -/
theorem theorem2c_finiteTime_blowup {d : ℕ} {ν MMinus JMinus JPlus u₀ v₀ : ℝ}
    (hν : 0 ≤ ν) (hJMinus : 0 < JMinus) (hJ_le : JMinus ≤ JPlus) {F G intF H Z : ℝ → ℝ}
    (hFG : IsCharacteristicFG d ν F G (Icc 0 (Real.pi / Real.sqrt JMinus)))
    (hintF : ∀ t ∈ Icc 0 (Real.pi / Real.sqrt JMinus),
      HasDerivWithinAt intF (F t) (Icc 0 (Real.pi / Real.sqrt JMinus)) t)
    (hintF0 : intF 0 = 0) (hHZ : IsHillSol d ν F G H Z (Icc 0 (Real.pi / Real.sqrt JMinus)))
    (hH0_eq : H 0 = h0Val u₀) (hZ0_eq : Z 0 = h1Val d ν (F 0) u₀ v₀)
    (hJ_bnd : ∀ t ∈ Icc 0 (Real.pi / Real.sqrt JMinus),
      JMinus ≤ hillPotentialJ d ν F G t ∧ hillPotentialJ d ν F G t ≤ JPlus)
    (hM_bnd : ∀ t ∈ Icc 0 (Real.pi / Real.sqrt JMinus), MMinus ≤ radonWeightS d intF t)
    (hH0 : H 0 ≤ 0) (hZ0 : Z 0 < 0) (hf3 : 1 < f3Sharp ν MMinus JMinus JPlus (H 0) (Z 0)) :
    ∃ t_blow ∈ Ioo 0 (Real.pi / Real.sqrt JMinus),
      1 + ∫ τ in (0 : ℝ)..t_blow, H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ = 0 ∧
      (¬ ∃ u v : ℝ → ℝ, IsPerturbedDivODE d ν F G u v (Icc 0 t_blow) ∧ u 0 = u₀ ∧ v 0 = v₀) ∧
      (∀ u v : ℝ → ℝ, IsPerturbedDivODE d ν F G u v (Ico 0 t_blow) → u 0 = u₀ → v 0 = v₀ →
        ¬ BddBelow (u '' Ico 0 t_blow)) := by
  set T_max : ℝ := Real.pi / Real.sqrt JMinus
  have hJPlus : 0 < JPlus := lt_of_lt_of_le hJMinus hJ_le
  set ωm : ℝ := Real.sqrt JMinus; set ωp : ℝ := Real.sqrt JPlus
  have hωm : 0 < ωm := Real.sqrt_pos.mpr hJMinus; have hωp : 0 < ωp := Real.sqrt_pos.mpr hJPlus
  have hω_le : ωm ≤ ωp := Real.sqrt_le_sqrt hJ_le
  obtain ⟨t_star, ht_star_mem, hZ_star, hHZ_le, hH_star⟩ :=
    hill_reaches_minimum_before_half_period hJMinus hJ_le le_rfl hHZ hJ_bnd hH0 hZ0
  set t₁ : ℝ := t_star + Real.pi / (2 * ωp)
  have ht_q_pos : 0 < Real.pi / (2 * ωp) := div_pos Real.pi_pos (by positivity)
  have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; linarith [ht_star_mem.1]
  have ht_star_le_T : t_star ≤ T_max :=
    ht_star_mem.2.trans (div_le_div_of_nonneg_left Real.pi_pos.le hωm (by linarith))
  have ht₁_le : t₁ ≤ T_max := by
    have h1 : Real.pi / (2 * ωp) ≤ Real.pi / (2 * ωm) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    linarith [ht_star_mem.2, show Real.pi / (2 * ωm) + Real.pi / (2 * ωm) = T_max by
      dsimp only [T_max, ωm]; ring]
  set RPlus : ℝ := Real.sqrt (H 0 ^ 2 + JPlus⁻¹ * Z 0 ^ 2)
  have hR_pos : 0 < RPlus := Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (inv_pos.mpr hJPlus) (sq_pos_of_neg hZ0)))
  have hquarter := hill_quarter_period_upper_bound hJPlus ht_star_mem.1.le ht₁_le hHZ
    (fun t ht ↦ (hJ_bnd t ht).2) hZ_star hR_pos hH_star
  have hintF_c : ContinuousOn intF (Icc 0 T_max) := fun t ht ↦ (hintF t ht).continuousWithinAt
  have hH_c : ContinuousOn H (Icc 0 T_max) := fun t ht ↦ (hHZ t ht).1.continuousWithinAt
  have hic : ContinuousOn
      (fun τ ↦ H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ) (Icc 0 T_max) :=
    (hH_c.mul (Continuous.continuousOn (by fun_prop))).mul
      (Continuous.comp_continuousOn Real.continuous_exp (continuousOn_const.mul hintF_c))
  have hi1 := (hic.mono (Icc_subset_Icc_right ht_star_le_T)).intervalIntegrable_of_Icc
    (μ := volume) ht_star_mem.1.le
  have hi2 := (hic.mono (Icc_subset_Icc ht_star_mem.1.le ht₁_le)).intervalIntegrable_of_Icc
    (μ := volume) (by dsimp only [t₁]; linarith)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hpart1 : ∫ τ in (0 : ℝ)..t_star,
      H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ ≤ 0 := by
    simpa using intervalIntegral.integral_mono_on ht_star_mem.1.le hi1
      (intervalIntegrable_const (μ := volume)) fun τ hτ ↦ mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (hHZ_le τ hτ).1 (Real.exp_pos _).le) (Real.exp_pos _).le
  set c_damp : ℝ := MMinus * Real.exp (-(ν * Real.pi) / (2 * ωm))
  have harg : ωp * (t₁ - t_star) = Real.pi / 2 := by
    dsimp only [t₁]; rw [add_sub_cancel_left]; exact mul_pi_div_two_mul hωp
  have hpart2 : ∫ τ in t_star..t₁, H τ * Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ ≤
      -f3Sharp ν MMinus JMinus JPlus (H 0) (Z 0) := by
    have hcos_int := Continuous.intervalIntegrable (μ := volume)
      (u := fun τ ↦ (-c_damp * RPlus) * Real.cos (ωp * (τ - t_star))) (by fun_prop) t_star t₁
    have h1 := intervalIntegral.integral_mono_on (by dsimp only [t₁]; linarith) hi2 hcos_int
      fun τ hτ ↦ by
        have hle : τ - t_star ≤ t₁ - t_star := by linarith [hτ.2]
        have hcos_nn : 0 ≤ Real.cos (ωp * (τ - t_star)) := Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [mul_nonneg hωp.le (sub_nonneg.mpr hτ.1), Real.pi_pos],
            by linarith [mul_le_mul_of_nonneg_left hle hωp.le]⟩
        have hexp_ge : Real.exp (-(ν * Real.pi) / (2 * ωm)) ≤ Real.exp (-(ν / 2) * τ) :=
          Real.exp_le_exp.mpr (by
            have := mul_le_mul_of_nonneg_left (hτ.2.trans ht₁_le) (by positivity : 0 ≤ ν / 2)
            linarith [show -((ν / 2) * (Real.pi / ωm)) = -(ν * Real.pi) / (2 * ωm) by ring])
        have hc_le : c_damp ≤ Real.exp (-(ν / 2) * τ) * radonWeightS d intF τ :=
          (mul_le_mul (hM_bnd τ ⟨ht_star_mem.1.le.trans hτ.1, hτ.2.trans ht₁_le⟩) hexp_ge
            (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq (mul_comm _ _)
        rw [show (-c_damp * RPlus) * Real.cos (ωp * (τ - t_star)) =
          (-RPlus * Real.cos (ωp * (τ - t_star))) * c_damp by ring, mul_assoc]
        exact mul_le_mul_of_nonpos_of_nonneg (by dsimp only [ωp]; exact hquarter τ hτ) hc_le
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) hcos_nn)
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t_star) (b := t₁)
      (fun s _ ↦ ((((Real.hasDerivAt_sin (ωp * (s - t_star))).comp s
        (((hasDerivAt_id s).sub_const t_star).const_mul ωp)).const_mul
        (-c_damp * RPlus / ωp))).congr_deriv (by field_simp [hωp.ne'])) hcos_int
    simp only [Function.comp_def, id_eq] at hftc
    rw [hftc, harg, sub_self, mul_zero, Real.sin_zero, Real.sin_pi_div_two] at h1
    have heq : (-c_damp * RPlus / ωp) * 1 - (-c_damp * RPlus / ωp) * 0 =
        -f3Sharp ν MMinus JMinus JPlus (H 0) (Z 0) := by
      dsimp only [f3Sharp, c_damp, RPlus, ωm, ωp]; ring
    linarith
  obtain ⟨t_blow, ht_blow, hQ_zero⟩ :=
    exists_finiteTime_Q_eq_zero ht₁_pos ht₁_le hintF_c hH_c (by linarith)
  have hsub : Icc 0 t_blow ⊆ Icc 0 T_max := Icc_subset_Icc_right ht_blow.2.le
  have hFG_sub : IsCharacteristicFG d ν F G (Icc 0 t_blow) :=
    fun t ht ↦ ⟨(hFG t (hsub ht)).1.mono hsub, (hFG t (hsub ht)).2.mono hsub⟩
  obtain ⟨Q, P, hQP, hQ0, hP0, _, hQeq⟩ := isHillSol_to_blockLinear ordConnected_Icc
    ⟨le_rfl, ht_blow.1.le⟩ hFG_sub (fun t ht ↦ (hintF t (hsub ht)).mono hsub) hintF0
    (fun t ht ↦ ⟨(hHZ t (hsub ht)).1.mono hsub, (hHZ t (hsub ht)).2.mono hsub⟩) hH0_eq hZ0_eq
  obtain ⟨hno_sol, hunbdd⟩ := not_exists_isPerturbedDivODE_of_Q_eq_zero ht_blow.1 hFG_sub hQP hQ0
    hP0 ((hQeq t_blow ⟨ht_blow.1.le, le_rfl⟩).trans hQ_zero)
  exact ⟨t_blow, ht_blow, hQ_zero, hno_sol, hunbdd⟩

/-- **Eulerian PDE blowup corollary of Theorem 2(c)**: no jointly `C¹` radial cold-plasma PDE
solution exists on `[0, t_blow] × (0, ∞)` when `1 < f3Sharp` along `r_* > 0`. -/
theorem theorem2c_pde_blowup {d : ℕ} {ν MMinus JMinus JPlus r_star F₀' G₀' : ℝ}
    (hν : 0 ≤ ν) (hJMinus : 0 < JMinus) (hJ_le : JMinus ≤ JPlus) (hr_star : 0 < r_star)
    {F₀ G₀ Fc Gc : ℝ → ℝ} (hF₀ : HasDerivAt F₀ F₀' r_star) (hG₀ : HasDerivAt G₀ G₀' r_star)
    (hFG : IsCharacteristicFG d ν Fc Gc (Icc 0 (Real.pi / Real.sqrt JMinus)))
    (hFc0 : Fc 0 = F₀ r_star) (hGc0 : Gc 0 = G₀ r_star)
    (hJ_bnd : ∀ t ∈ Icc 0 (Real.pi / Real.sqrt JMinus),
      JMinus ≤ hillPotentialJ d ν Fc Gc t ∧ hillPotentialJ d ν Fc Gc t ≤ JPlus)
    (hM_bnd : ∀ t ∈ Icc 0 (Real.pi / Real.sqrt JMinus),
      MMinus ≤ radonWeightS d (fun s ↦ ∫ τ in (0 : ℝ)..s, Fc τ) t)
    (hH0 : h0Val (r_star * F₀') ≤ 0)
    (hZ0 : h1Val d ν (F₀ r_star) (r_star * F₀') (r_star * G₀') < 0)
    (hf3 : 1 < f3Sharp ν MMinus JMinus JPlus
      (h0Val (r_star * F₀')) (h1Val d ν (F₀ r_star) (r_star * F₀') (r_star * G₀'))) :
    ∃ t_blow ∈ Ioo 0 (Real.pi / Real.sqrt JMinus),
      ¬ ∃ (F G F_r G_r : ℝ → ℝ → ℝ) (U : Set ℝ), IsOpen U ∧ Icc 0 t_blow ⊆ U ∧
          ContDiffOn ℝ 1 (Function.uncurry F) (U ×ˢ Ioi 0) ∧
          ContDiffOn ℝ 1 (Function.uncurry G) (U ×ˢ Ioi 0) ∧
          IsRadialColdPlasmaSol d ν F G F_r G_r (Icc 0 t_blow) (Ioi 0) ∧
          (∀ r ∈ Ioi (0 : ℝ), F 0 r = F₀ r ∧ G 0 r = G₀ r) := by
  set T_max : ℝ := Real.pi / Real.sqrt JMinus
  have hT_pos : 0 < T_max := div_pos Real.pi_pos (Real.sqrt_pos.mpr hJMinus)
  have hFc_c : ContinuousOn Fc (Icc 0 T_max) := fun t ht ↦ (hFG t ht).1.continuousWithinAt
  have hGc_c : ContinuousOn Gc (Icc 0 T_max) := fun t ht ↦ (hFG t ht).2.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hFc_c.pow 2).add (hGc_c.pow 2))
  set R : ℝ := Real.sqrt (max M 0) + 1; have hR : 0 < R := by linarith [Real.sqrt_nonneg (max M 0)]
  have hR_lt : ∀ t ∈ Icc 0 T_max, Fc t ^ 2 + Gc t ^ 2 < R ^ 2 := fun t ht ↦ by
    have h := hM t ht; change |Fc t ^ 2 + Gc t ^ 2| ≤ M at h
    rw [abs_of_nonneg (by positivity)] at h
    have := Real.sq_sqrt (le_max_right M 0)
    dsimp only [R]; nlinarith [Real.sqrt_nonneg (max M 0), h.trans (le_max_left M (0 : ℝ))]
  have hflow := isCharacteristicFG_eq_smoothPlasmaFlow hR ordConnected_Icc ⟨le_rfl, hT_pos.le⟩ hFG
    fun t ht ↦ (hR_lt t ht).le
  have hcs_eq : ∀ t ∈ Icc 0 T_max, (charState d ν R hR F₀ G₀ t r_star).1 = Fc t ∧
      (charState d ν R hR F₀ G₀ t r_star).2.1 = Gc t := fun t ht ↦ by
    rw [charState_apply, ← hFc0, ← hGc0]; exact ⟨(hflow t ht).1.symm, (hflow t ht).2.symm⟩
  obtain ⟨hQP_cs, hQ0, hP0⟩ := variational_isBlockLinearSolOn hR
    (F₀ := F₀) (G₀ := G₀) (F₀' := fun _ ↦ F₀') (G₀' := fun _ ↦ G₀') (J := Icc 0 T_max)
    (r₀ := r_star) fun t ht ↦ by rw [(hcs_eq t ht).1, (hcs_eq t ht).2]; exact hR_lt t ht
  have hQP : Matrix.IsBlockLinearSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
      (fun _ ↦ 0) (plasmaRiccatiM22 d ν Fc Gc)
      (fun t ↦ Matrix.of fun _ _ ↦ radonQ d ν R hR F₀ G₀ (fun _ ↦ F₀') (fun _ ↦ G₀') t r_star)
      (uvMatrix (fun t ↦ radonP1 d ν R hR F₀ G₀ (fun _ ↦ F₀') (fun _ ↦ G₀') t r_star)
        (fun t ↦ radonP2 d ν R hR F₀ G₀ (fun _ ↦ F₀') (fun _ ↦ G₀') t r_star)) (Icc 0 T_max) := by
    rw [Matrix.isBlockLinearSolOn_iff] at hQP_cs ⊢; intro t ht
    have hm : plasmaRiccatiM22 d ν (fun s ↦ (charState d ν R hR F₀ G₀ s r_star).1)
        (fun s ↦ (charState d ν R hR F₀ G₀ s r_star).2.1) t = plasmaRiccatiM22 d ν Fc Gc t := by
      ext i j; simp only [plasmaRiccatiM22_apply, (hcs_eq t ht).1, (hcs_eq t ht).2]
    simpa only [hm] using hQP_cs t ht
  have hintFc : ∀ t ∈ Icc 0 T_max, HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..s, Fc τ) (Fc t)
      (Icc 0 T_max) t := fun t ht ↦ hasDerivWithinAt_primitive_Icc ordConnected_Icc hFc_c
    ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le ⟨le_rfl, hT_pos.le⟩ ht
  obtain ⟨H, Z, hHZ, hH0_eq, hZ0_eq, _, hQeq⟩ := blockLinear_to_isHillSol ordConnected_Icc
    ⟨le_rfl, hT_pos.le⟩ hFG hintFc intervalIntegral.integral_same hQP hQ0 hP0
  obtain ⟨t_blow, ht_blow, hQ_zero, _, _⟩ := theorem2c_finiteTime_blowup hν hJMinus hJ_le hFG
    hintFc intervalIntegral.integral_same hHZ hH0_eq hZ0_eq hJ_bnd hM_bnd
    (by rwa [hH0_eq]) (by rwa [hZ0_eq, hFc0]) (by rwa [hH0_eq, hZ0_eq, hFc0])
  have hsub : Icc 0 t_blow ⊆ Icc 0 T_max := Icc_subset_Icc_right ht_blow.2.le
  exact ⟨t_blow, ht_blow, not_exists_radialColdPlasmaSol_of_Q_eq_zero ht_blow.1 hr_star hF₀ hG₀
    (fun t ht ↦ ⟨(hFG t (hsub ht)).1.mono hsub, (hFG t (hsub ht)).2.mono hsub⟩) hFc0 hGc0
    (by rw [Matrix.isBlockLinearSolOn_iff] at hQP ⊢; intro t ht
        exact ⟨Matrix.hasDerivWithinAt_iff_entry.2 fun i j ↦
            (Matrix.hasDerivWithinAt_iff_entry.mp (hQP t (hsub ht)).1 i j).mono hsub,
          Matrix.hasDerivWithinAt_iff_entry.2 fun i j ↦
            (Matrix.hasDerivWithinAt_iff_entry.mp (hQP t (hsub ht)).2 i j).mono hsub⟩)
    hQ0 hP0 ((hQeq t_blow ⟨ht_blow.1.le, ht_blow.2.le⟩).trans hQ_zero)⟩

end Papers.arxiv_2301_00782

end
