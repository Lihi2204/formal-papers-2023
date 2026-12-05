module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fazeel Anwar, Muhammad Usman, Muhammad
   Danish Zia, "Perturbation determinant and Levinson's formula for Schr\"odinger operators with
   generalized point interaction", arXiv:2301.11388 (v2), https://arxiv.org/abs/2301.11388.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2301_11388.Defs
public import Papers.arxiv_2301_11388.HalfLineJost

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Faddeev Jost Solutions, Low-Energy Master Identity, and Unconditional Lemma 3.1

Self-contained Volterra/Neumann construction of the half-line Faddeev Jost solution
`\theta(x, \zeta)` and its spatial derivative `\theta'(x, \zeta)` for real Faddeev potentials
`IsFaddeevPotential V` on `\mathrm{Im}\,\zeta \ge 0`, proving closed upper half-plane continuity,
conjugation symmetry, real-axis Wronskian, non-vanishing on `\mathbb{R} \setminus \{0\}`, the
master low-energy identity without `C^2` regularity, unconditional Lemma 3.1 of
`arXiv:2301.11388v2`, and the uniform high-energy limit `D(\zeta^2) \to 1`.

All proofs use standard Lean axioms only.
-/

public section
namespace Papers.arxiv_2301_11388
open Asymptotics Complex Filter MeasureTheory Set
open intervalIntegral (integral_of_le integral_add_adjacent_intervals integral_eq_sub_of_hasDerivAt
  integral_same continuousOn_primitive_interval' continuous_primitive
  norm_integral_le_of_norm_le_const)
open scoped Topology
/-! ### Part 1: Half-Plane Domains, AC Integration by Parts, Volterra Kernel, Simplex Identity -/
/-- Closed upper half-plane `\{\zeta \in \mathbb{C} \mid \mathrm{Im}\,\zeta \ge 0\}`. -/
def upperClosed : Set ℂ := {ζ : ℂ | 0 ≤ ζ.im}
/-- Definitional unfolding of `upperClosed`. -/
theorem upperClosed_def : upperClosed = {ζ : ℂ | 0 ≤ ζ.im} := by rw [upperClosed]
/-- Membership characterization for `upperClosed`. -/
@[simp, grind =] theorem mem_upperClosed {ζ : ℂ} : ζ ∈ upperClosed ↔ 0 ≤ ζ.im := by
  rw [upperClosed]; rfl
/-- Punctured closed upper half-plane `\{\zeta \mid \mathrm{Im}\,\zeta \ge 0 \land \zeta \neq 0\}`.
-/
def upperClosedPunct : Set ℂ := {ζ : ℂ | 0 ≤ ζ.im ∧ ζ ≠ 0}
/-- Definitional unfolding of `upperClosedPunct`. -/
theorem upperClosedPunct_def : upperClosedPunct = {ζ : ℂ | 0 ≤ ζ.im ∧ ζ ≠ 0} := by
  rw [upperClosedPunct]
/-- Membership characterization for `upperClosedPunct`. -/
@[grind =] theorem mem_upperClosedPunct {ζ : ℂ} :
    ζ ∈ upperClosedPunct ↔ 0 ≤ ζ.im ∧ ζ ≠ 0 := by rw [upperClosedPunct]; rfl
private lemma ev_all {α : Type*} {l : Filter α} {p : α → Prop} (h : ∀ x, p x) : ∀ᶠ x in l, p x :=
  Eventually.of_forall h
section SetIntHelpers
variable {E : Type*} [NormedAddCommGroup E]
private lemma ii_of_ioc {f : ℝ → E} {a b : ℝ} (h : a ≤ b) (hf : IntegrableOn f (Ioc a b) volume) :
    IntervalIntegrable f volume a b := (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr hf
variable [NormedSpace ℝ E]
private lemma sInt_Ioi_eq_sub {f : ℝ → E} (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) {x : ℝ}
    (hx : 0 ≤ x) : (∫ t in Ioi x, f t) = (∫ t in Ioi (0 : ℝ), f t) - ∫ t in (0 : ℝ)..x, f t := by
  refine eq_sub_of_add_eq' ?_
  rw [← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hx)), integral_of_le hx]
private lemma sInt_Ioi_sub {f : ℝ → E} (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) {a x : ℝ}
    (ha : 0 ≤ a) (hax : a ≤ x) : (∫ t in Ioi x, f t) - (∫ t in Ioi a, f t) = ∫ t in a..x, -f t := by
  rw [sInt_Ioi_eq_sub hf (ha.trans hax), sInt_Ioi_eq_sub hf ha, intervalIntegral.integral_neg,
    ← integral_add_adjacent_intervals (ii_of_ioc ha (hf.mono_set Ioc_subset_Ioi_self))
      (ii_of_ioc hax (hf.mono_set fun _ (ht : _ ∈ Ioc a x) ↦ lt_of_le_of_lt ha ht.1))]; abel
private lemma cont_sInt_Ioi {f : ℝ → E} (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) :
    ContinuousOn (fun x : ℝ ↦ ∫ t in Ioi x, f t) (Ici (0 : ℝ)) := by
  refine ContinuousOn.congr (continuousOn_const.sub fun x (hx0 : 0 ≤ x) ↦ ?_)
    (fun _ hx ↦ sInt_Ioi_eq_sub hf hx)
  have h1 : (0 : ℝ) ≤ x + 1 := by linarith
  have hc := continuousOn_primitive_interval' (ii_of_ioc h1 (hf.mono_set Ioc_subset_Ioi_self))
    (by rw [uIcc_of_le h1]; exact ⟨le_rfl, h1⟩); rw [uIcc_of_le h1] at hc
  exact (hc.continuousWithinAt ⟨hx0, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
    ⟨Iio (x + 1), isOpen_Iio, by simp, fun _ hy ↦ ⟨hy.2, hy.1.le⟩⟩)
private lemma tendsto_sInt_Ioi {f : ℝ → E} (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) :
    Tendsto (fun x : ℝ ↦ ∫ t in Ioi x, f t) atTop (𝓝 (0 : E)) := by
  have hsub := (tendsto_const_nhds (x := ∫ t in Ioi (0 : ℝ), f t)).sub
    (intervalIntegral_tendsto_integral_Ioi 0 hf tendsto_id); rw [sub_self] at hsub
  exact hsub.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦ (sInt_Ioi_eq_sub hf hx).symm)
end SetIntHelpers
section ACHelpers
variable {𝕜 : Type*} [RCLike 𝕜]
private lemma int_Ioc_mul_cont {f g : ℝ → 𝕜} {a b : ℝ} (hf : IntegrableOn f (Ioc a b) volume)
    (hg : ContinuousOn g (Icc a b)) : IntegrableOn (fun t ↦ g t * f t) (Ioc a b) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (hf.norm.const_mul C).mono' (((hg.mono Ioc_subset_Icc_self).aestronglyMeasurable
    measurableSet_Ioc).mul hf.aestronglyMeasurable) (ae_restrict_of_forall_mem measurableSet_Ioc
      fun t ht ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC t (Ioc_subset_Icc_self ht)) (norm_nonneg _))
private lemma ibp_ac {f f' h h' : ℝ → 𝕜} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, f x - f a = ∫ t in a..x, f' t)
    (hh : ∀ x ∈ Icc a b, h x - h a = ∫ t in a..x, h' t)
    (hf' : IntegrableOn f' (Ioc a b) volume) (hh' : IntegrableOn h' (Ioc a b) volume) :
    ∫ t in a..b, (f' t * h t + f t * h' t) = f b * h b - f a * h a := by
  let μ := volume.restrict (Ioc a b)
  let F : ℝ × ℝ → 𝕜 := ({p : ℝ × ℝ | p.1 ≤ p.2}).indicator fun p ↦ f' p.1 * h' p.2
  have hF : Integrable F (μ.prod μ) :=
    (hf'.mul_prod hh').indicator (isClosed_le continuous_fst continuous_snd).measurableSet
  have hswap := (integral_prod F hF).symm.trans (integral_prod_symm F hF)
  have mk_c : ∀ {u u' : ℝ → 𝕜}, (∀ x ∈ Icc a b, u x - u a = ∫ t in a..x, u' t) →
      IntegrableOn u' (Ioc a b) volume → ContinuousOn u (Icc a b) := fun {u _} hu hu' ↦ by
    have hc := (continuousOn_const (c := u a)).add
      (continuousOn_primitive_interval' (ii_of_ioc hab hu') left_mem_uIcc)
    rw [uIcc_of_le hab] at hc; exact hc.congr fun x hx ↦ by dsimp; linear_combination hu x hx
  have hfh : IntegrableOn (fun t ↦ f' t * h t) (Ioc a b) volume :=
    (int_Ioc_mul_cont hf' (mk_c hh hh')).congr (ae_of_all _ fun _ ↦ mul_comm ..)
  have hfh' := int_Ioc_mul_cont hh' (mk_c hf hf')
  have hL : (∫ t, ∫ s, F (t, s) ∂μ ∂μ) = h b * (f b - f a) - ∫ t in a..b, f' t * h t := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        have hsub : ∫ s in t..b, h' s = h b - h t := by
          have hadj := integral_add_adjacent_intervals
            (ii_of_ioc ht.1.le (hh'.mono_set (Ioc_subset_Ioc_right ht.2)))
            (ii_of_ioc ht.2 (hh'.mono_set (Ioc_subset_Ioc_left ht.1.le)))
          linear_combination hadj - hh b (right_mem_Icc.mpr hab) + hh t ⟨ht.1.le, ht.2⟩
        rw [show (fun s ↦ F (t, s)) = (Ici t).indicator fun s ↦ f' t * h' s from funext fun s ↦ by
            by_cases hts : t ≤ s <;> simp [F, hts], setIntegral_indicator measurableSet_Ici,
          show Ioc a b ∩ Ici t = Icc t b from ext fun _ ↦ ⟨fun ⟨⟨_, h2⟩, hts⟩ ↦ ⟨hts, h2⟩,
            fun ⟨hts, h2⟩ ↦ ⟨⟨ht.1.trans_le hts, h2⟩, hts⟩⟩, integral_Icc_eq_integral_Ioc,
          ← integral_of_le ht.2, intervalIntegral.integral_const_mul, hsub],
      ← integral_of_le hab, show (fun t ↦ f' t * (h b - h t)) = fun t ↦ h b * f' t - f' t * h t
        from funext fun _ ↦ by ring,
      intervalIntegral.integral_sub (ii_of_ioc hab (hf'.const_mul (h b))) (ii_of_ioc hab hfh),
      intervalIntegral.integral_const_mul, ← hf b (right_mem_Icc.mpr hab)]
  have hR : (∫ s, ∫ t, F (t, s) ∂μ ∂μ) = (∫ s in a..b, f s * h' s) - f a * (h b - h a) := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [show (fun t ↦ F (t, s)) = (Iic s).indicator fun t ↦ f' t * h' s from funext fun t ↦ by
            by_cases hts : t ≤ s <;> simp [F, hts], setIntegral_indicator measurableSet_Iic,
          show Ioc a b ∩ Iic s = Ioc a s from ext fun _ ↦ ⟨fun ⟨⟨h1, _⟩, hts⟩ ↦ ⟨h1, hts⟩,
            fun ⟨h1, hts⟩ ↦ ⟨⟨h1, hts.trans hs.2⟩, hts⟩⟩, ← integral_of_le hs.1.le,
          intervalIntegral.integral_mul_const, ← hf s ⟨hs.1.le, hs.2⟩],
      ← integral_of_le hab, show (fun s ↦ (f s - f a) * h' s) = fun s ↦ f s * h' s - f a * h' s
        from funext fun _ ↦ by ring,
      intervalIntegral.integral_sub (ii_of_ioc hab hfh') (ii_of_ioc hab (hh'.const_mul (f a))),
      intervalIntegral.integral_const_mul, ← hh b (right_mem_Icc.mpr hab)]
  rw [intervalIntegral.integral_add (ii_of_ioc hab hfh) (ii_of_ioc hab hfh')]
  linear_combination hL - hswap - hR
private lemma int_pow_deriv_ac {f f' : ℝ → 𝕜} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, f x - f a = ∫ t in a..x, f' t) (hf' : IntegrableOn f' (Ioc a b) volume) :
    ∀ (n : ℕ) {x : ℝ}, x ∈ Icc a b →
      f x ^ (n + 1) - f a ^ (n + 1) = (n + 1 : 𝕜) * ∫ t in a..x, f' t * f t ^ n
  | 0, x, hx => by simpa using hf x hx
  | n + 1, x, hx => by
      have hfc : ContinuousOn f (Icc a b) := by
        have hc := (continuousOn_const (c := f a)).add
          (continuousOn_primitive_interval' (ii_of_ioc hab hf') left_mem_uIcc)
        rw [uIcc_of_le hab] at hc; exact hc.congr fun y hy ↦ by dsimp; linear_combination hf y hy
      have hh' : IntegrableOn (fun t ↦ (n + 1 : 𝕜) * (f' t * f t ^ n)) (Ioc a x) volume :=
        ((int_Ioc_mul_cont (hf'.mono_set (Ioc_subset_Ioc_right hx.2))
          ((hfc.pow n).mono (Icc_subset_Icc_right hx.2))).congr
            (ae_of_all _ fun _ ↦ mul_comm ..)).const_mul _
      have hibp := ibp_ac hx.1 (fun y hy ↦ hf y ⟨hy.1, hy.2.trans hx.2⟩)
        (fun y hy ↦ by rw [int_pow_deriv_ac hab hf hf' n ⟨hy.1, hy.2.trans hx.2⟩,
          ← intervalIntegral.integral_const_mul]) (hf'.mono_set (Ioc_subset_Ioc_right hx.2)) hh'
      rw [show (fun t ↦ f' t * f t ^ (n + 1) + f t * ((n + 1 : 𝕜) * (f' t * f t ^ n))) = fun t ↦
          ((n + 1 : ℕ) + 1 : 𝕜) * (f' t * f t ^ (n + 1)) from funext fun _ ↦ by push_cast; ring,
        intervalIntegral.integral_const_mul] at hibp
      rw [pow_succ' (f x), pow_succ' (f a)]; exact hibp.symm
end ACHelpers
private noncomputable def fKer (ζ : ℂ) (s : ℝ) : ℂ := ∫ u in (0 : ℝ)..s, exp (2 * I * ζ * (u : ℂ))
private lemma norm_exp2_le {ζ : ℂ} (hζ : 0 ≤ ζ.im) {u : ℝ} (hu : 0 ≤ u) :
    ‖exp (2 * I * ζ * (u : ℂ))‖ ≤ 1 := by
  rw [norm_exp, show (2 * I * ζ * (u : ℂ)).re = -2 * ζ.im * u by simp [mul_re, mul_im]]
  exact Real.exp_le_one_iff.mpr (by nlinarith)
private lemma norm_fKer_le {ζ : ℂ} (hζ : 0 ≤ ζ.im) {s : ℝ} (hs : 0 ≤ s) : ‖fKer ζ s‖ ≤ s := by
  simpa [fKer, abs_of_nonneg hs] using norm_integral_le_of_norm_le_const (C := 1)
    (f := fun u : ℝ ↦ exp (2 * I * ζ * (u : ℂ))) (a := 0) (b := s) fun u hu ↦ by
      rw [uIoc_of_le hs] at hu; exact norm_exp2_le hζ hu.1.le
private lemma fKer_eq_div {ζ : ℂ} (hζ : ζ ≠ 0) (s : ℝ) :
    fKer ζ s = (exp (2 * I * ζ * (s : ℂ)) - 1) / (2 * I * ζ) := by
  have h2Iζ : 2 * I * ζ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hζ
  have h := integral_eq_sub_of_hasDerivAt (f := fun v : ℝ ↦ exp (2 * I * ζ * (v : ℂ)) / (2 * I * ζ))
    (fun u _ ↦ ((by simpa [mul_one] using (ofRealCLM.hasDerivAt (x := u)).const_mul (2 * I * ζ) :
      HasDerivAt (fun v : ℝ ↦ 2 * I * ζ * (v : ℂ)) _ u).cexp.div_const _).congr_deriv
        (by field_simp [h2Iζ]))
    ((by fun_prop : Continuous fun u : ℝ ↦ exp (2 * I * ζ * (u : ℂ))).intervalIntegrable 0 s)
  dsimp [fKer]; rw [h]; simp only [ofReal_zero, mul_zero, exp_zero]; ring
private lemma norm_fKer_le_inv {ζ : ℂ} (hζ : 0 ≤ ζ.im) (hne : ζ ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    ‖fKer ζ s‖ ≤ 1 / ‖ζ‖ := by
  rw [fKer_eq_div hne s, norm_div, show ‖2 * I * ζ‖ = 2 * ‖ζ‖ by simp]
  have hnum : ‖exp (2 * I * ζ * (s : ℂ)) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith [norm_exp2_le hζ hs])
  rw [div_le_div_iff₀ (by positivity) (norm_pos_iff.mpr hne)]; nlinarith [norm_nonneg ζ]
private lemma fKer_neg_conj (ζ : ℂ) (s : ℝ) :
    fKer (-starRingEnd ℂ ζ) s = starRingEnd ℂ (fKer ζ s) := by
  dsimp [fKer]; refine (intervalIntegral.integral_congr fun u _ ↦ ?_).trans
    (conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      ((by fun_prop : Continuous fun u : ℝ ↦ exp (2 * I * ζ * (u : ℂ))).intervalIntegrable 0 s))
  change exp (2 * I * -starRingEnd ℂ ζ * (u : ℂ)) = starRingEnd ℂ (exp (2 * I * ζ * (u : ℂ)))
  rw [← exp_conj]; congr 1; simp only [map_mul, map_ofNat, conj_I, conj_ofReal]; ring
private lemma cont_fKer_r (ζ : ℂ) : Continuous (fKer ζ) :=
  continuous_primitive (fun a b ↦ (by fun_prop : Continuous fun u : ℝ ↦
    exp (2 * I * ζ * (u : ℂ))).intervalIntegrable a b) 0
private lemma cont_fKer_l {s : ℝ} (hs : 0 ≤ s) : ContinuousOn (fun ζ ↦ fKer ζ s) upperClosed := by
  rw [show (fun ζ : ℂ ↦ fKer ζ s) = fun ζ ↦ ∫ u in Ioc (0 : ℝ) s, exp (2 * I * ζ * (u : ℂ))
      from funext fun _ ↦ integral_of_le hs]
  exact continuousOn_of_dominated (bound := fun _ : ℝ ↦ (1 : ℝ))
    (fun ζ _ ↦ (by fun_prop : Continuous fun u : ℝ ↦
      exp (2 * I * ζ * (u : ℂ))).aestronglyMeasurable)
    (fun ζ hζ ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun _ hu ↦
      norm_exp2_le (mem_upperClosed.mp hζ) hu.1.le)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (ev_all fun _ ↦ by fun_prop)
private noncomputable def fMom (V : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Ioi x, t * |V t|
private noncomputable def fTail (V : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Ioi x, |V t|
section Priv1
variable {V : ℝ → ℝ} (hV : IsFaddeevPotential V)
include hV
private lemma hV_meas : AEStronglyMeasurable V (volume.restrict (Ioi (0 : ℝ))) :=
  (isFaddeevPotential_iff.mp hV).1
private lemma int_abs_V : IntegrableOn (fun t : ℝ ↦ |V t|) (Ioi (0 : ℝ)) volume :=
  (isL1Potential_iff.mp hV.isL1Potential).norm.congr (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
private lemma int_mul_abs_V : IntegrableOn (fun t : ℝ ↦ t * |V t|) (Ioi (0 : ℝ)) volume :=
  (isFaddeevPotential_iff.mp hV).2.mono' (continuous_id.aestronglyMeasurable.mul (hV_meas hV).norm)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.le (abs_nonneg _))]
      nlinarith [abs_nonneg (V t)])
private lemma fMom_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : fMom V y ≤ fMom V x :=
  setIntegral_mono_set ((int_mul_abs_V hV).mono_set (Ioi_subset_Ioi hx))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht ↦ mul_nonneg (hx.trans ht.le)
      (abs_nonneg _)) (ev_all fun _ h ↦ Ioi_subset_Ioi hxy h)
private lemma fTail_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : fTail V y ≤ fTail V x :=
  setIntegral_mono_set ((int_abs_V hV).mono_set (Ioi_subset_Ioi hx))
    (ae_of_all _ fun _ ↦ abs_nonneg _) (ev_all fun _ h ↦ Ioi_subset_Ioi hxy h)
private lemma int_fTail : IntegrableOn (fTail V) (Ioi (0 : ℝ)) volume := by
  refine ⟨((cont_sInt_Ioi (int_abs_V hV)).mono Ioi_subset_Ici_self).aestronglyMeasurable
    measurableSet_Ioi, ?_⟩
  rw [HasFiniteIntegral]; let μ := volume.restrict (Ioi (0 : ℝ))
  let G : ℝ → ℝ → ENNReal := fun x t ↦
    ({p : ℝ × ℝ | p.1 < p.2}).indicator (fun p ↦ ENNReal.ofReal |V p.2|) (x, t)
  have h1 : (∫⁻ x in Ioi (0 : ℝ), ‖fTail V x‖ₑ) = ∫⁻ x, ∫⁻ t, G x t ∂μ ∂μ :=
    setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      dsimp [fTail]; rw [Real.eNorm_eq_ofReal (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        abs_nonneg _), ofReal_integral_eq_lintegral_ofReal ((int_abs_V hV).mono_set
          (Ioi_subset_Ioi hx.le)) (ae_of_all _ fun _ ↦ abs_nonneg _), show (fun t ↦ G x t) =
          (Ioi x).indicator fun t ↦ ENNReal.ofReal |V t| from funext fun t ↦ by
            by_cases h : x < t <;> simp [G, h], lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, inter_comm,
        inter_eq_right.mpr (Ioi_subset_Ioi hx.le)]
  have hR : (∫⁻ t, ∫⁻ x, G x t ∂μ ∂μ) = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t * |V t|) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [show (fun x ↦ G x t) = (Iio t).indicator fun _ ↦ ENNReal.ofReal |V t| from
          funext fun x ↦ by by_cases h : x < t <;> simp [G, h],
        lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        inter_comm, show Ioi (0 : ℝ) ∩ Iio t = Ioo 0 t from rfl, setLIntegral_const,
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_mul ht.le, mul_comm]
  rw [h1, lintegral_lintegral_swap (f := G) (μ := μ) (ν := μ)
    ((((hV_meas hV).norm.aemeasurable).ennreal_ofReal.comp_snd).indicator
      (isOpen_lt continuous_fst continuous_snd).measurableSet), hR]
  exact lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ (Real.eNorm_eq_ofReal
    (mul_nonneg ht.le (abs_nonneg _))).symm) (int_mul_abs_V hV).hasFiniteIntegral
end Priv1
private lemma int_mul_tail_pow {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi (0 : ℝ)) volume)
    (hg_nn : ∀ t, 0 < t → 0 ≤ g t) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : IntegrableOn
    (fun t : ℝ ↦ g t * (∫ s in Ioi t, g s) ^ n) (Ioi x) volume ∧ ∫ t in Ioi x, g t *
    (∫ s in Ioi t, g s) ^ n = (∫ s in Ioi x, g s) ^ (n + 1) / (n + 1 : ℝ) := by
  set T : ℝ → ℝ := fun y ↦ ∫ s in Ioi y, g s; have hgx := hg.mono_set (Ioi_subset_Ioi hx)
  have hint : IntegrableOn (fun t ↦ g t * T t ^ n) (Ioi x) volume :=
    (hgx.mul_const (T x ^ n)).mono' (hgx.aestronglyMeasurable.mul ((((cont_sInt_Ioi hg).pow
      n).mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hx))).aestronglyMeasurable
      measurableSet_Ioi)) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have ht0 : 0 < t := lt_of_le_of_lt hx ht
        have hT_nn : 0 ≤ T t := setIntegral_nonneg measurableSet_Ioi fun s hs ↦
          hg_nn s (ht0.trans hs)
        have hle : T t ≤ T x := setIntegral_mono_set hgx (ae_restrict_of_forall_mem
          measurableSet_Ioi fun s hs ↦ hg_nn s (lt_of_le_of_lt hx hs))
          (ev_all fun _ h ↦ Ioi_subset_Ioi ht.le h)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg_nn t ht0) (pow_nonneg hT_nn _))]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT_nn hle n) (hg_nn t ht0))
  refine ⟨hint, ?_⟩
  have hlim := tendsto_nhds_unique (((tendsto_const_nhds (x := T x ^ (n + 1))).sub
      ((tendsto_sInt_Ioi hg).pow (n + 1))).congr' ((eventually_ge_atTop x).mono fun R hR ↦ by
        have hpow := int_pow_deriv_ac (f := T) (f' := fun t ↦ -g t) hR (fun _ hy ↦ sInt_Ioi_sub hg
          hx hy.1) (hg.neg.mono_set fun _ (ht : _ ∈ Ioc x R) ↦ lt_of_le_of_lt hx ht.1) n
          (right_mem_Icc.mpr hR)
        rw [show (fun t ↦ (-g t) * T t ^ n) = fun t ↦ -(g t * T t ^ n) from funext fun _ ↦ by ring,
          intervalIntegral.integral_neg] at hpow; dsimp [T] at hpow ⊢; linear_combination -hpow))
    ((intervalIntegral_tendsto_integral_Ioi x hint tendsto_id).const_mul (n + 1 : ℝ))
  rw [zero_pow (Nat.succ_ne_zero n), sub_zero] at hlim
  exact eq_div_of_mul_eq (by positivity) (by linear_combination -hlim)
/-! ### Part 2: Volterra/Neumann Construction of `faddeevJost` and `faddeevJostDeriv` -/
private lemma norm_fKer_V_le {V : ℝ → ℝ} {ζ : ℂ} (hζ : 0 ≤ ζ.im) {s t B : ℝ} (hs0 : 0 ≤ s)
    (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ ≤ B) : ‖fKer ζ s * (V t : ℂ) * z‖ ≤ B * (t * |V t|) := by
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_right ((norm_fKer_le hζ hs0).trans hst) (abs_nonneg (V t))
  linarith [mul_le_mul h1 hz (norm_nonneg _) (mul_nonneg (hs0.trans hst) (abs_nonneg _))]
private lemma int_fKer_mul {V : ℝ → ℝ} (hV : IsFaddeevPotential V) {ζ : ℂ} (hζ : 0 ≤ ζ.im) {x : ℝ}
    (hx : 0 ≤ x) {f : ℝ → ℂ} {B : ℝ} (hfc : ContinuousOn f (Ici (0 : ℝ)))
    (hfb : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ B) :
    IntegrableOn (fun t : ℝ ↦ fKer ζ (t - x) * (V t : ℂ) * f t) (Ioi x) volume :=
  ((int_mul_abs_V hV).mono_set (Ioi_subset_Ioi hx) |>.const_mul B).mono'
    ((((cont_fKer_r ζ).comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
      ((continuous_ofReal.comp_aestronglyMeasurable (hV_meas hV)).mono_measure
        (Measure.restrict_mono (Ioi_subset_Ioi hx) le_rfl))).mul
      ((hfc.mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hx))).aestronglyMeasurable
        measurableSet_Ioi)) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact norm_fKer_V_le hζ (sub_nonneg.mpr ht.le) (sub_le_self t hx) (hfb t (hx.trans ht.le)))
private lemma fMom_pow_le {V : ℝ → ℝ} (hV : IsFaddeevPotential V) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    fMom V x ^ n / (n.factorial : ℝ) ≤ fMom V 0 ^ n / (n.factorial : ℝ) :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ (setIntegral_nonneg measurableSet_Ioi fun _ hs ↦
    mul_nonneg (hx.trans hs.le) (abs_nonneg _)) (fMom_anti hV le_rfl hx) n) (by positivity)
private noncomputable def njTerm (V : ℝ → ℝ) (ζ : ℂ) : ℕ → ℝ → ℂ
  | 0 => fun _ ↦ 1
  | n + 1 => fun x ↦ ∫ t in Ioi x, fKer ζ (t - x) * (V t : ℂ) * njTerm V ζ n t
private lemma njTerm_props {V : ℝ → ℝ} (hV : IsFaddeevPotential V) : ∀ n : ℕ,
    (∀ {ζ : ℂ}, 0 ≤ ζ.im → ContinuousOn (njTerm V ζ n) (Ici (0 : ℝ))) ∧
    (∀ {x : ℝ}, 0 ≤ x → ContinuousOn (fun ζ ↦ njTerm V ζ n x) upperClosed) ∧
    (∀ {ζ : ℂ}, 0 ≤ ζ.im → ∀ {x : ℝ}, 0 ≤ x → ‖njTerm V ζ n x‖ ≤ fMom V x ^ n / n.factorial) ∧
    (∀ {ζ : ℂ}, 0 ≤ ζ.im → ∀ {x : ℝ}, 0 ≤ x →
      njTerm V (-starRingEnd ℂ ζ) n x = starRingEnd ℂ (njTerm V ζ n x))
  | 0 => ⟨fun _ ↦ continuousOn_const, fun _ ↦ continuousOn_const,
      fun _ _ ↦ by simp [njTerm], fun _ _ ↦ by simp [njTerm]⟩
  | n + 1 => by
      obtain ⟨hcx, hcζ, hbd, hconj⟩ := njTerm_props hV n
      have hM_int := int_mul_abs_V hV; set B : ℝ := fMom V 0 ^ n / (n.factorial : ℝ)
      have hbdB : ∀ {ζ : ℂ}, 0 ≤ ζ.im → ∀ t : ℝ, 0 ≤ t → ‖njTerm V ζ n t‖ ≤ B :=
        fun hζ t ht ↦ (hbd hζ ht).trans (fMom_pow_le hV ht n)
      have hint_term : ∀ {ζ : ℂ}, 0 ≤ ζ.im → ∀ {x : ℝ}, 0 ≤ x → IntegrableOn
          (fun t ↦ fKer ζ (t - x) * (V t : ℂ) * njTerm V ζ n t) (Ioi x) volume :=
        fun {_} hζ {_} hx ↦ int_fKer_mul hV hζ hx (hcx hζ) (hbdB hζ)
      refine ⟨fun {ζ} hζ ↦ ?_, fun {x} hx ↦ ?_, fun {ζ} hζ {x} hx ↦ ?_, fun {ζ} hζ {x} hx ↦ ?_⟩
      · refine (continuousOn_of_dominated
          (F := fun x t ↦ fKer ζ (max (t - x) 0) * (V t : ℂ) * njTerm V ζ n t)
          (bound := fun t : ℝ ↦ B * (t * |V t|))
          (fun x _ ↦ ((((cont_fKer_r ζ).comp ((continuous_id.sub continuous_const).max
            continuous_const)).aestronglyMeasurable.mul (continuous_ofReal.comp_aestronglyMeasurable
              (hV_meas hV))).mul (((hcx hζ).mono Ioi_subset_Ici_self).aestronglyMeasurable
                measurableSet_Ioi)))
          (fun x (hx : 0 ≤ x) ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
            norm_fKer_V_le hζ (le_max_right _ _) (max_le (sub_le_self t hx) ht.le)
              (hbdB hζ t ht.le)) (hM_int.const_mul B) (ev_all fun t ↦
            ((((cont_fKer_r ζ).comp ((continuous_const.sub continuous_id).max
              continuous_const)).continuousOn).mul continuousOn_const).mul
              continuousOn_const)).congr fun x hx ↦ by
            dsimp [njTerm]
            rw [← inter_eq_right.mpr (Ioi_subset_Ioi hx), ← setIntegral_indicator measurableSet_Ioi]
            refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
            by_cases hxt : x < t
            · simp [mem_Ioi.mpr hxt, max_eq_left (sub_nonneg.mpr hxt.le)]
            · simp [hxt, max_eq_right (sub_nonpos.mpr (not_lt.mp hxt)), fKer]
      · dsimp [njTerm]
        exact continuousOn_of_dominated (bound := fun t : ℝ ↦ B * (t * |V t|))
          (fun ζ hζ ↦ (hint_term (mem_upperClosed.mp hζ) hx).aestronglyMeasurable)
          (fun ζ hζ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
            norm_fKer_V_le (mem_upperClosed.mp hζ) (sub_nonneg.mpr ht.le)
              (sub_le_self t hx) (hbdB (mem_upperClosed.mp hζ) t (hx.trans ht.le)))
          ((hM_int.mono_set (Ioi_subset_Ioi hx)).const_mul B)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
            ((cont_fKer_l (sub_nonneg.mpr ht.le)).mul continuousOn_const).mul
              (hcζ (hx.trans ht.le)))
      · have hsim := int_mul_tail_pow hM_int (fun _ ht ↦ mul_nonneg ht.le (abs_nonneg _)) n hx
        dsimp [njTerm]
        refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on (hint_term hζ hx).norm
          (hsim.1.div_const _) measurableSet_Ioi fun t ht ↦ by
            have hle := norm_fKer_V_le (V := V) hζ (sub_nonneg.mpr ht.le) (sub_le_self t hx)
              (hbd hζ (hx.trans ht.le))
            dsimp [fMom] at hle; exact hle.trans_eq (by ring)).trans_eq (by
          rw [integral_div, hsim.2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
            div_div]; rfl))
      · dsimp [njTerm]
        refine (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_).trans
          (conjCLE.toContinuousLinearMap.integral_comp_comm (hint_term hζ hx))
        rw [fKer_neg_conj, hconj hζ (hx.trans ht.le)]
        change starRingEnd ℂ (fKer ζ (t - x)) * (V t : ℂ) * starRingEnd ℂ (njTerm V ζ n t) =
          starRingEnd ℂ (fKer ζ (t - x) * (V t : ℂ) * njTerm V ζ n t)
        simp only [map_mul, conj_ofReal]
private noncomputable def nj (V : ℝ → ℝ) (ζ : ℂ) (x : ℝ) : ℂ := ∑' n, njTerm V ζ n x
/-- The half-line Faddeev Jost solution `\theta(x, \zeta) = e^{i \zeta x} m(x, \zeta)`. -/
noncomputable def faddeevJost (V : ℝ → ℝ) (ζ : ℂ) (x : ℝ) : ℂ := exp (I * ζ * (x : ℂ)) * nj V ζ x
private noncomputable def njDeriv (V : ℝ → ℝ) (ζ : ℂ) (x : ℝ) : ℂ :=
  -∫ t in Ioi x, exp (2 * I * ζ * ((t - x : ℝ) : ℂ)) * (V t : ℂ) * nj V ζ t
/-- Spatial derivative `\theta'(x, \zeta)` of the half-line Faddeev Jost solution. -/
noncomputable def faddeevJostDeriv (V : ℝ → ℝ) (ζ : ℂ) (x : ℝ) : ℂ :=
  exp (I * ζ * (x : ℂ)) * njDeriv V ζ x + I * ζ * faddeevJost V ζ x
private lemma exp2_cancel (ζ : ℂ) (x t : ℝ) :
    exp (-2 * I * ζ * (x : ℂ)) * exp (2 * I * ζ * (t : ℂ)) =
      exp (2 * I * ζ * ((t - x : ℝ) : ℂ)) := by rw [← exp_add]; congr 1; push_cast; ring
private lemma njDeriv_eq_exp {V : ℝ → ℝ} (ζ : ℂ) (x : ℝ) : njDeriv V ζ x =
    -exp (-2 * I * ζ * (x : ℂ)) *
      ∫ t in Ioi x, exp (2 * I * ζ * (t : ℂ)) * (V t : ℂ) * nj V ζ t := by
  rw [neg_mul, ← integral_const_mul]; dsimp [njDeriv]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    rw [← mul_assoc, ← mul_assoc, exp2_cancel]
section Priv2
variable {V : ℝ → ℝ} (hV : IsFaddeevPotential V)
include hV
private lemma summable_njTerm {ζ : ℂ} (hζ : 0 ≤ ζ.im) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun n : ℕ ↦ ‖njTerm V ζ n x‖) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  (fun n ↦ (njTerm_props hV n).2.2.1 hζ hx) (Real.summable_pow_div_factorial _)
private lemma norm_nj_le {ζ : ℂ} (hζ : 0 ≤ ζ.im) {x : ℝ} (hx : 0 ≤ x) :
    ‖nj V ζ x‖ ≤ Real.exp (fMom V 0) :=
  (norm_tsum_le_tsum_norm (summable_njTerm hV hζ hx)).trans
    (((summable_njTerm hV hζ hx).tsum_le_tsum (fun n ↦ (njTerm_props hV n).2.2.1 hζ hx)
      (Real.summable_pow_div_factorial _)).trans_eq
        (by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]) |>.trans
      (Real.exp_le_exp.mpr (fMom_anti hV le_rfl hx)))
private lemma cont_nj_x {ζ : ℂ} (hζ : 0 ≤ ζ.im) : ContinuousOn (nj V ζ) (Ici (0 : ℝ)) :=
  continuousOn_tsum (u := fun n : ℕ ↦ fMom V 0 ^ n / (n.factorial : ℝ))
    (fun n ↦ (njTerm_props hV n).1 hζ) (Real.summable_pow_div_factorial _)
    (fun n _ hx ↦ ((njTerm_props hV n).2.2.1 hζ hx).trans (fMom_pow_le hV hx n))
private lemma cont_nj_ζ {x : ℝ} (hx : 0 ≤ x) : ContinuousOn (fun ζ ↦ nj V ζ x) upperClosed :=
  continuousOn_tsum (u := fun n : ℕ ↦ fMom V x ^ n / (n.factorial : ℝ))
    (fun n ↦ (njTerm_props hV n).2.1 hx) (Real.summable_pow_div_factorial _)
    (fun n _ hζ ↦ (njTerm_props hV n).2.2.1 (mem_upperClosed.mp hζ) hx)
private lemma int_V_nj {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    IntegrableOn (fun t : ℝ ↦ (V t : ℂ) * nj V ζ t) (Ioi (0 : ℝ)) volume :=
  ((int_abs_V hV).const_mul (Real.exp (fMom V 0))).mono'
    ((continuous_ofReal.comp_aestronglyMeasurable (hV_meas hV)).mul (((cont_nj_x hV hζ).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      rw [norm_mul, norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_nj_le hV hζ ht.le) (abs_nonneg _))
private lemma int_exp_V_nj {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    IntegrableOn (fun t : ℝ ↦ exp (2 * I * ζ * (t : ℂ)) * (V t : ℂ) * nj V ζ t) (Ioi 0) volume :=
  ((int_abs_V hV).const_mul (Real.exp (fMom V 0))).mono'
    ((((by fun_prop : Continuous fun t : ℝ ↦ exp (2 * I * ζ * (t : ℂ))).aestronglyMeasurable).mul
      (continuous_ofReal.comp_aestronglyMeasurable (hV_meas hV))).mul (((cont_nj_x hV hζ).mono
        Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
      have h1 := mul_le_mul_of_nonneg_right (norm_exp2_le hζ ht.le) (abs_nonneg (V t))
      linarith [mul_le_mul h1 (norm_nj_le hV hζ ht.le) (norm_nonneg _) (by positivity)])
private lemma nj_volterra {ζ : ℂ} (hζ : 0 ≤ ζ.im) {x : ℝ} (hx : 0 ≤ x) :
    nj V ζ x = 1 + ∫ t in Ioi x, fKer ζ (t - x) * (V t : ℂ) * nj V ζ t := by
  have hM_int := (int_mul_abs_V hV).mono_set (Ioi_subset_Ioi hx)
  have hshift : HasSum (fun n : ℕ ↦ njTerm V ζ (n + 1) x) (nj V ζ x - 1) := by
    dsimp [nj]; simpa [njTerm] using (hasSum_nat_add_iff' 1).mpr
      (summable_njTerm hV hζ hx).of_norm.hasSum
  have hbdB : ∀ n t, 0 ≤ t → ‖njTerm V ζ n t‖ ≤ fMom V 0 ^ n / (n.factorial : ℝ) :=
    fun n t ht ↦ ((njTerm_props hV n).2.2.1 hζ ht).trans (fMom_pow_le hV ht n)
  have hint_n := fun n ↦ int_fKer_mul hV hζ hx ((njTerm_props hV n).1 hζ) (hbdB n)
  have htsum_int : HasSum (fun n ↦ ∫ t in Ioi x, fKer ζ (t - x) * (V t : ℂ) * njTerm V ζ n t)
      (∫ t in Ioi x, fKer ζ (t - x) * (V t : ℂ) * nj V ζ t) := by
    dsimp [nj]; rw [setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ tsum_mul_left.symm]
    exact hasSum_integral_of_summable_integral_norm hint_n (Summable.of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦
        (setIntegral_mono_on (hint_n n).norm (hM_int.const_mul _) measurableSet_Ioi fun t ht ↦
          norm_fKer_V_le hζ (sub_nonneg.mpr ht.le) (sub_le_self t hx)
            (hbdB n t (hx.trans ht.le))).trans_eq (by rw [integral_const_mul]; rfl))
      ((Real.summable_pow_div_factorial (fMom V 0)).mul_right (fMom V x)))
  linear_combination hshift.unique htsum_int
private lemma tendsto_nj {ζ : ℂ} (hζ : 0 ≤ ζ.im) : Tendsto (nj V ζ) atTop (𝓝 (1 : ℂ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (g := fun x ↦ Real.exp (fMom V 0) * fMom V x) (ev_all fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ by
      rw [show nj V ζ x - 1 = ∫ t in Ioi x, fKer ζ (t - x) * (V t : ℂ) * nj V ζ t by
        linear_combination nj_volterra hV hζ hx]
      exact (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
        (int_fKer_mul hV hζ hx (cont_nj_x hV hζ) (fun _ ht ↦ norm_nj_le hV hζ ht)).norm
        (((int_mul_abs_V hV).mono_set (Ioi_subset_Ioi hx)).const_mul (Real.exp (fMom V 0)))
        measurableSet_Ioi fun t ht ↦ norm_fKer_V_le hζ (sub_nonneg.mpr ht.le) (sub_le_self t hx)
          (norm_nj_le hV hζ (hx.trans ht.le))).trans_eq (by rw [integral_const_mul]; rfl)))
    (by simpa [fMom] using (tendsto_sInt_Ioi (int_mul_abs_V hV)).const_mul (Real.exp (fMom V 0)))
private lemma norm_exp_V_nj_le {ζ : ℂ} (hζ : 0 ≤ ζ.im) {x t : ℝ} (hx : 0 ≤ x) (hxt : x < t) :
    ‖exp (2 * I * ζ * ((t - x : ℝ) : ℂ)) * (V t : ℂ) * nj V ζ t‖ ≤
      Real.exp (fMom V 0) * |V t| := by
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_right (norm_exp2_le hζ (sub_nonneg.mpr hxt.le))
    (abs_nonneg (V t))
  linarith [mul_le_mul h1 (norm_nj_le hV hζ (hx.trans hxt.le)) (norm_nonneg _) (by positivity)]
private lemma int_njDeriv_ig {ζ : ℂ} (hζ : 0 ≤ ζ.im) {x : ℝ} (hx : 0 ≤ x) : IntegrableOn
    (fun t ↦ exp (2 * I * ζ * ((t - x : ℝ) : ℂ)) * (V t : ℂ) * nj V ζ t) (Ioi x) volume :=
  IntegrableOn.congr_fun (((int_exp_V_nj hV hζ).mono_set (Ioi_subset_Ioi hx)).const_mul
    (exp (-2 * I * ζ * (x : ℂ)))) (fun _ _ ↦ by rw [← mul_assoc, ← mul_assoc, exp2_cancel])
    measurableSet_Ioi
private lemma norm_njDeriv_le {ζ : ℂ} (hζ : 0 ≤ ζ.im) {x : ℝ} (hx : 0 ≤ x) :
    ‖njDeriv V ζ x‖ ≤ Real.exp (fMom V 0) * fTail V x := by
  dsimp [njDeriv]; rw [norm_neg]
  exact (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    (int_njDeriv_ig hV hζ hx).norm (((int_abs_V hV).mono_set (Ioi_subset_Ioi hx)).const_mul _)
    measurableSet_Ioi fun _ ht ↦ norm_exp_V_nj_le hV hζ hx ht).trans_eq
      (by rw [integral_const_mul]; rfl))
private lemma tendsto_njDeriv {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    Tendsto (njDeriv V ζ) atTop (𝓝 (0 : ℂ)) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (g := fun x ↦ Real.exp (fMom V 0) * fTail V x) (ev_all fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦ norm_njDeriv_le hV hζ hx)
    (by simpa [fTail] using (tendsto_sInt_Ioi (int_abs_V hV)).const_mul (Real.exp (fMom V 0)))
private lemma cont_njDeriv_x {ζ : ℂ} (hζ : 0 ≤ ζ.im) : ContinuousOn (njDeriv V ζ) (Ici (0 : ℝ)) :=
  (((by fun_prop : Continuous fun x : ℝ ↦ -exp (-2 * I * ζ * (x : ℂ))).continuousOn).mul
    (cont_sInt_Ioi (int_exp_V_nj hV hζ))).congr fun x _ ↦ njDeriv_eq_exp ζ x
private lemma int_njDeriv_Ioc {ζ : ℂ} (hζ : 0 ≤ ζ.im) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (njDeriv V ζ) (Ioc a b) volume := ((cont_njDeriv_x hV hζ).mono fun _
    (h : _ ∈ Icc a b) ↦ ha.trans h.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
private lemma cont_njDeriv_ζ {x : ℝ} (hx : 0 ≤ x) :
    ContinuousOn (fun ζ ↦ njDeriv V ζ x) upperClosed := by
  dsimp [njDeriv]
  exact (continuousOn_of_dominated (bound := fun t : ℝ ↦ Real.exp (fMom V 0) * |V t|)
    (fun ζ hζ ↦ (int_njDeriv_ig hV (mem_upperClosed.mp hζ) hx).aestronglyMeasurable)
    (fun ζ hζ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht ↦
      norm_exp_V_nj_le hV (mem_upperClosed.mp hζ) hx ht)
    (((int_abs_V hV).mono_set (Ioi_subset_Ioi hx)).const_mul _)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ((by fun_prop : ContinuousOn
      (fun ζ : ℂ ↦ exp (2 * I * ζ * ((t - x : ℝ) : ℂ)) * (V t : ℂ)) upperClosed)).mul
      (cont_nj_ζ hV (hx.trans ht.le)))).neg
end Priv2
/-- For the zero potential, `faddeevJost 0 ζ x = e^{i \zeta x}`. -/
@[simp] theorem faddeevJost_zero_pot (ζ : ℂ) (x : ℝ) :
    faddeevJost 0 ζ x = exp (I * ζ * (x : ℂ)) := by
  dsimp [faddeevJost, nj]; rw [tsum_eq_single 0 fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; simp [njTerm]]; simp [njTerm]
/-- For the zero potential, `faddeevJostDeriv 0 ζ x = i \zeta e^{i \zeta x}`. -/
@[simp] theorem faddeevJostDeriv_zero_pot (ζ : ℂ) (x : ℝ) :
    faddeevJostDeriv 0 ζ x = I * ζ * exp (I * ζ * (x : ℂ)) := by
  dsimp [faddeevJostDeriv]; rw [show njDeriv 0 ζ x = 0 by simp [njDeriv],
    mul_zero, zero_add, faddeevJost_zero_pot]
private lemma nj_neg_conj {V : ℝ → ℝ} (hV : IsFaddeevPotential V) {ζ : ℂ} (hζ : 0 ≤ ζ.im) {x : ℝ}
    (hx : 0 ≤ x) : nj V (-starRingEnd ℂ ζ) x = starRingEnd ℂ (nj V ζ x) := by
  dsimp [nj]; rw [show (fun n : ℕ ↦ njTerm V (-starRingEnd ℂ ζ) n x) = fun n : ℕ ↦
    conjCLE (njTerm V ζ n x) from funext fun n ↦ (njTerm_props hV n).2.2.2 hζ hx]
  exact (((summable_njTerm hV hζ hx).of_norm.hasSum).map
    conjCLE.toAddMonoidHom conjCLE.continuous).tsum_eq
/-- Conjugation symmetry `\theta(x, -\overline{\zeta}) = \overline{\theta(x, \zeta)}`. -/
theorem faddeevJost_neg_conj {V : ℝ → ℝ} (hV : IsFaddeevPotential V)
    {ζ : ℂ} (hζ : 0 ≤ ζ.im) {x : ℝ} (hx : 0 ≤ x) :
    faddeevJost V (-starRingEnd ℂ ζ) x = starRingEnd ℂ (faddeevJost V ζ x) := by
  dsimp [faddeevJost]; rw [nj_neg_conj hV hζ hx, map_mul, ← exp_conj]; congr 2
  simp only [map_mul, conj_I, conj_ofReal]; ring
/-- Conjugation symmetry `\theta'(x, -\overline{\zeta}) = \overline{\theta'(x, \zeta)}`. -/
theorem faddeevJostDeriv_neg_conj {V : ℝ → ℝ} (hV : IsFaddeevPotential V)
    {ζ : ℂ} (hζ : 0 ≤ ζ.im) {x : ℝ} (hx : 0 ≤ x) :
    faddeevJostDeriv V (-starRingEnd ℂ ζ) x = starRingEnd ℂ (faddeevJostDeriv V ζ x) := by
  have hmd : njDeriv V (-starRingEnd ℂ ζ) x = starRingEnd ℂ (njDeriv V ζ x) := by
    dsimp [njDeriv]; rw [map_neg]; congr 1
    refine (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_).trans
      (conjCLE.toContinuousLinearMap.integral_comp_comm (int_njDeriv_ig hV hζ hx))
    rw [nj_neg_conj hV hζ (hx.trans ht.le)]
    change exp (2 * I * -starRingEnd ℂ ζ * ((t - x : ℝ) : ℂ)) * (V t : ℂ) * starRingEnd ℂ (nj V ζ
      t) = starRingEnd ℂ (exp (2 * I * ζ * ((t - x : ℝ) : ℂ)) * (V t : ℂ) * nj V ζ t)
    simp only [map_mul, conj_ofReal, ← exp_conj]; congr 3; simp only [map_ofNat, conj_I]; ring
  dsimp [faddeevJostDeriv]
  rw [hmd, faddeevJost_neg_conj hV hζ hx, map_add, map_mul, map_mul, map_mul, ← exp_conj, conj_I]
  congr 1; · congr 2; simp only [map_mul, conj_I, conj_ofReal]; ring
  · ring
/-- At zero energy `\zeta = 0`, `\theta(x, 0)` is real-valued for `x \ge 0`. -/
theorem faddeevJost_zero_im {V : ℝ → ℝ} (hV : IsFaddeevPotential V) {x : ℝ} (hx : 0 ≤ x) :
    (faddeevJost V 0 x).im = 0 := conj_eq_iff_im.mp
  (by simpa using (faddeevJost_neg_conj hV (by simp : (0 : ℝ) ≤ (0 : ℂ).im) hx).symm)
/-- At zero energy `\zeta = 0`, `\theta'(x, 0)` is real-valued for `x \ge 0`. -/
theorem faddeevJostDeriv_zero_im {V : ℝ → ℝ} (hV : IsFaddeevPotential V) {x : ℝ} (hx : 0 ≤ x) :
    (faddeevJostDeriv V 0 x).im = 0 := conj_eq_iff_im.mp
  (by simpa using (faddeevJostDeriv_neg_conj hV (by simp : (0 : ℝ) ≤ (0 : ℂ).im) hx).symm)
/-- On the real axis `k \in \mathbb{R}`, `\theta(x, -k) = \overline{\theta(x, k)}`. -/
theorem faddeevJost_neg_real {V : ℝ → ℝ} (hV : IsFaddeevPotential V) (k : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    faddeevJost V (-(k : ℂ)) x = starRingEnd ℂ (faddeevJost V (k : ℂ) x) := by
  simpa using faddeevJost_neg_conj hV (by simp : (0 : ℝ) ≤ ((k : ℂ)).im) hx
/-- On the real axis `k \in \mathbb{R}`, `\theta'(x, -k) = \overline{\theta'(x, k)}`. -/
theorem faddeevJostDeriv_neg_real {V : ℝ → ℝ} (hV : IsFaddeevPotential V) (k : ℝ) {x : ℝ}
    (hx : 0 ≤ x) : faddeevJostDeriv V (-(k : ℂ)) x = starRingEnd ℂ (faddeevJostDeriv V (k : ℂ) x)
    := by simpa using faddeevJostDeriv_neg_conj hV (by simp : (0 : ℝ) ≤ ((k : ℂ)).im) hx
/-- Continuity of `\zeta \mapsto \theta(x, \zeta)` on `upperClosed` for `x \ge 0`. -/
theorem continuousOn_faddeevJost {V : ℝ → ℝ} (hV : IsFaddeevPotential V) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousOn (fun ζ ↦ faddeevJost V ζ x) upperClosed :=
  (by fun_prop : ContinuousOn (fun ζ : ℂ ↦ exp (I * ζ * (x : ℂ))) upperClosed).mul (cont_nj_ζ hV hx)
/-- Continuity of `\zeta \mapsto \theta'(x, \zeta)` on `upperClosed` for `x \ge 0`. -/
theorem continuousOn_faddeevJostDeriv {V : ℝ → ℝ} (hV : IsFaddeevPotential V) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousOn (fun ζ ↦ faddeevJostDeriv V ζ x) upperClosed :=
  ((by fun_prop : ContinuousOn (fun ζ : ℂ ↦ exp (I * ζ * (x : ℂ))) upperClosed).mul
    (cont_njDeriv_ζ hV hx)).add ((by fun_prop : ContinuousOn (fun ζ : ℂ ↦ I * ζ) upperClosed).mul
      (continuousOn_faddeevJost hV hx))
/-! ### Part 3: Carathéodory ODE, Real-Axis Wronskian, and Master Low-Energy Identity -/
section Priv3
variable {V : ℝ → ℝ} (hV : IsFaddeevPotential V)
include hV
private lemma njDeriv_sub_eq {ζ : ℂ} (hζ : 0 ≤ ζ.im) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    njDeriv V ζ b - njDeriv V ζ a = ∫ t in a..b, ((V t : ℂ) * nj V ζ t - 2 * I * ζ * njDeriv V ζ t)
    := by
  have hint0 := int_exp_V_nj hV hζ
  have hc : ∀ x : ℝ, exp (-2 * I * ζ * (x : ℂ)) * exp (2 * I * ζ * (x : ℂ)) = 1 :=
    fun x ↦ by simpa using exp2_cancel ζ x x
  have hm : ∀ x : ℝ, exp (2 * I * ζ * (x : ℂ)) * njDeriv V ζ x =
      -∫ t in Ioi x, exp (2 * I * ζ * (t : ℂ)) * (V t : ℂ) * nj V ζ t := fun x ↦ by
    rw [njDeriv_eq_exp]
    linear_combination -(∫ t in Ioi x, exp (2 * I * ζ * (t : ℂ)) * (V t : ℂ) * nj V ζ t) * hc x
  have hibp := ibp_ac (f := fun x ↦ exp (-2 * I * ζ * (x : ℂ)))
    (h := fun x ↦ exp (2 * I * ζ * (x : ℂ)) * njDeriv V ζ x) hab
    (fun x _ ↦ (integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
        convert ((ofRealCLM.hasDerivAt (x := t)).const_mul (-2 * I * ζ)).cexp using 1
        simp only [ofRealCLM_apply, ofReal_one, mul_one]; ring)
      ((by fun_prop : Continuous fun t : ℝ ↦ -2 * I * ζ * exp (-2 * I * ζ * (t : ℂ))
        ).intervalIntegrable a x)).symm)
    (fun x hx ↦ by have hs := sInt_Ioi_sub hint0 ha hx.1; rw [intervalIntegral.integral_neg] at hs
                   rw [hm x, hm a]; linear_combination -hs)
    ((by fun_prop : Continuous fun t : ℝ ↦ -2 * I * ζ * exp (-2 * I * ζ * (t : ℂ))
      ).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hint0.mono_set fun _ (ht : _ ∈ Ioc a b) ↦ lt_of_le_of_lt ha ht.1)
  rw [show (fun t : ℝ ↦ -2 * I * ζ * exp (-2 * I * ζ * (t : ℂ)) * (exp (2 * I * ζ * (t : ℂ)) *
        njDeriv V ζ t) + exp (-2 * I * ζ * (t : ℂ)) * (exp (2 * I * ζ * (t : ℂ)) * (V t : ℂ) *
        nj V ζ t)) = fun t ↦ (V t : ℂ) * nj V ζ t - 2 * I * ζ * njDeriv V ζ t from funext fun t ↦
      by linear_combination (-2 * I * ζ * njDeriv V ζ t + (V t : ℂ) * nj V ζ t) * hc t,
    ← mul_assoc, hc, one_mul, ← mul_assoc, hc, one_mul] at hibp; exact hibp.symm
private lemma nj_sub_eq {ζ : ℂ} (hζ : 0 ≤ ζ.im) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    nj V ζ b - nj V ζ a = ∫ x in a..b, njDeriv V ζ x := by
  have hVm := int_V_nj hV hζ; have hd := njDeriv_sub_eq hV hζ ha hab; by_cases hne : ζ ≠ 0
  · have h2Iz : 2 * I * ζ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hne
    have hrel : ∀ {x : ℝ}, 0 ≤ x → 2 * I * ζ * (nj V ζ x - 1) =
        -njDeriv V ζ x - ∫ t in Ioi x, (V t : ℂ) * nj V ζ t := fun {x} hx ↦ by
      rw [show nj V ζ x - 1 = ∫ t in Ioi x, fKer ζ (t - x) * (V t : ℂ) * nj V ζ t by
          linear_combination nj_volterra hV hζ hx, ← integral_const_mul,
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ (by
          rw [fKer_eq_div hne]; field_simp [h2Iz] :
          2 * I * ζ * (fKer ζ (t - x) * (V t : ℂ) * nj V ζ t) =
            exp (2 * I * ζ * ((t - x : ℝ) : ℂ)) * (V t : ℂ) * nj V ζ t - (V t : ℂ) * nj V ζ t),
        integral_sub (int_njDeriv_ig hV hζ hx) (hVm.mono_set (Ioi_subset_Ioi hx))]
      dsimp [njDeriv]; ring
    have hdiff := sInt_Ioi_sub hVm ha hab; rw [intervalIntegral.integral_neg] at hdiff
    rw [intervalIntegral.integral_sub (ii_of_ioc hab (hVm.mono_set fun _ (ht : _ ∈ Ioc a b) ↦
          lt_of_le_of_lt ha ht.1)) ((ii_of_ioc hab (int_njDeriv_Ioc hV hζ ha)).const_mul _),
      intervalIntegral.integral_const_mul] at hd
    exact mul_left_cancel₀ h2Iz (by linear_combination hrel (ha.trans hab) - hrel ha - hd - hdiff)
  · push Not at hne; subst hne
    have htVm : IntegrableOn (fun t : ℝ ↦ (t : ℂ) * ((V t : ℂ) * nj V 0 t)) (Ioi 0) volume :=
      ((int_mul_abs_V hV).const_mul (Real.exp (fMom V 0))).mono'
        (continuous_ofReal.aestronglyMeasurable.mul hVm.aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ht.le]
          linarith [mul_le_mul_of_nonneg_left (norm_nj_le hV hζ ht.le)
            (mul_nonneg ht.le (abs_nonneg (V t)))])
    have hrel : ∀ {x : ℝ}, 0 ≤ x → nj V 0 x - 1 = (∫ t in Ioi x, (t : ℂ) * ((V t : ℂ) * nj V 0 t))
        + (x : ℂ) * njDeriv V 0 x := fun {x} hx ↦ by
      rw [show nj V 0 x - 1 = ∫ t in Ioi x, ((t - x : ℝ) : ℂ) * (V t : ℂ) * nj V 0 t by
          have hv := nj_volterra hV hζ hx
          simp only [fKer, mul_zero, zero_mul, exp_zero, intervalIntegral.integral_const, mul_one,
            sub_zero, real_smul] at hv; linear_combination hv,
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ (by push_cast; ring :
          ((t - x : ℝ) : ℂ) * (V t : ℂ) * nj V 0 t =
            (t : ℂ) * ((V t : ℂ) * nj V 0 t) - (x : ℂ) * ((V t : ℂ) * nj V 0 t)),
        integral_sub (htVm.mono_set (Ioi_subset_Ioi hx))
          ((hVm.mono_set (Ioi_subset_Ioi hx)).const_mul _), integral_const_mul]
      dsimp [njDeriv]; simp only [mul_zero, zero_mul, exp_zero, one_mul]; ring
    have hibp := ibp_ac (f := fun t : ℝ ↦ (t : ℂ)) (f' := fun _ ↦ (1 : ℂ)) (h := njDeriv V 0)
      (h' := fun t ↦ (V t : ℂ) * nj V 0 t) hab (fun _ _ ↦ by simp [real_smul])
      (fun _ hx ↦ by simpa using njDeriv_sub_eq hV hζ ha hx.1)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hVm.mono_set fun _ (ht : _ ∈ Ioc a b) ↦ lt_of_le_of_lt ha ht.1)
    have hdiff := sInt_Ioi_sub htVm ha hab; rw [intervalIntegral.integral_neg] at hdiff
    rw [show (fun t : ℝ ↦ (1 : ℂ) * njDeriv V 0 t + (t : ℂ) * ((V t : ℂ) * nj V 0 t)) =
        fun t ↦ njDeriv V 0 t + (t : ℂ) * ((V t : ℂ) * nj V 0 t) from funext fun _ ↦ by ring,
      intervalIntegral.integral_add (ii_of_ioc hab (int_njDeriv_Ioc hV hζ ha))
        (ii_of_ioc hab (htVm.mono_set fun _ (ht : _ ∈ Ioc a b) ↦ lt_of_le_of_lt ha ht.1))] at hibp
    linear_combination hrel (ha.trans hab) - hrel ha - hibp + hdiff
private lemma wronskian_nj_sub {ζ₁ ζ₂ : ℂ} (h₁ : 0 ≤ ζ₁.im) (h₂ : 0 ≤ ζ₂.im) {R : ℝ} (hR : 0 ≤ R) :
    (njDeriv V ζ₁ R * nj V ζ₂ R - nj V ζ₁ R * njDeriv V ζ₂ R) -
    (njDeriv V ζ₁ 0 * nj V ζ₂ 0 - nj V ζ₁ 0 * njDeriv V ζ₂ 0) = ∫ t in (0 : ℝ)..R,
    (-2 * I * ζ₁ * njDeriv V ζ₁ t * nj V ζ₂ t + 2 * I * ζ₂ * nj V ζ₁ t * njDeriv V ζ₂ t) := by
  have hc_m : ∀ {z : ℂ}, 0 ≤ z.im → ContinuousOn (nj V z) (Icc 0 R) := fun hz ↦
    (cont_nj_x hV hz).mono fun _ (ht : _ ∈ Icc 0 R) ↦ ht.1
  have hc_md : ∀ {z : ℂ}, 0 ≤ z.im → ContinuousOn (njDeriv V z) (Icc 0 R) := fun hz ↦
    (cont_njDeriv_x hV hz).mono fun _ (ht : _ ∈ Icc 0 R) ↦ ht.1
  have hi_r : ∀ {z : ℂ}, 0 ≤ z.im → IntegrableOn
      (fun t ↦ (V t : ℂ) * nj V z t - 2 * I * z * njDeriv V z t) (Ioc 0 R) volume := fun hz ↦
    ((int_V_nj hV hz).mono_set Ioc_subset_Ioi_self).sub ((int_njDeriv_Ioc hV hz le_rfl).const_mul _)
  have h1 := ibp_ac hR (fun _ hx ↦ nj_sub_eq hV h₂ le_rfl hx.1)
    (fun _ hx ↦ njDeriv_sub_eq hV h₁ le_rfl hx.1) (int_njDeriv_Ioc hV h₂ le_rfl) (hi_r h₁)
  have h2 := ibp_ac hR (fun _ hx ↦ nj_sub_eq hV h₁ le_rfl hx.1)
    (fun _ hx ↦ njDeriv_sub_eq hV h₂ le_rfl hx.1) (int_njDeriv_Ioc hV h₁ le_rfl) (hi_r h₂)
  have hsub := intervalIntegral.integral_sub ((((hc_md h₂).mul (hc_md h₁)).intervalIntegrable_of_Icc
    hR).add (ii_of_ioc hR (int_Ioc_mul_cont (hi_r h₁) (hc_m h₂)))) ((((hc_md h₁).mul
      (hc_md h₂)).intervalIntegrable_of_Icc hR).add (ii_of_ioc hR (int_Ioc_mul_cont (hi_r h₂)
        (hc_m h₁))))
  simp only [Pi.mul_apply] at hsub
  rw [h1, h2, show (fun t ↦ (njDeriv V ζ₂ t * njDeriv V ζ₁ t + nj V ζ₂ t * ((V t : ℂ) * nj V ζ₁ t
      - 2 * I * ζ₁ * njDeriv V ζ₁ t)) - (njDeriv V ζ₁ t * njDeriv V ζ₂ t + nj V ζ₁ t * ((V t : ℂ)
      * nj V ζ₂ t - 2 * I * ζ₂ * njDeriv V ζ₂ t))) = fun t ↦ -2 * I * ζ₁ * njDeriv V ζ₁ t *
      nj V ζ₂ t + 2 * I * ζ₂ * nj V ζ₁ t * njDeriv V ζ₂ t from funext fun _ ↦ by ring] at hsub
  linear_combination -hsub
end Priv3
/-- The Faddeev Jost solution and its derivative cannot both vanish at `x = 0` when
`\mathrm{Im}\,\zeta \ge 0`. -/
theorem faddeevJost_not_both_zero {V : ℝ → ℝ} (hV : IsFaddeevPotential V) {ζ : ℂ}
    (hζ : 0 ≤ ζ.im) : faddeevJost V ζ 0 ≠ 0 ∨ faddeevJostDeriv V ζ 0 ≠ 0 := by
  by_contra h; push Not at h
  have hm0 : nj V ζ 0 = 0 := by simpa [faddeevJost] using h.1
  have hmd0 : njDeriv V ζ 0 = 0 := by
    have h2 := h.2; dsimp [faddeevJostDeriv] at h2; rw [h.1] at h2; simpa using h2
  have hzero : ∀ R : ℝ, 0 ≤ R → nj V ζ R = 0 := fun R hR ↦ by
    let g : ℝ → ℝ := fun t ↦ 1 + |V t| + 2 * ‖ζ‖; let G : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
    let u : ℝ → ℝ := fun x ↦ ‖nj V ζ x‖ + ‖njDeriv V ζ x‖
    set C₀ : ℝ := Real.exp (fMom V 0) + Real.exp (fMom V 0) * fTail V 0
    have hg_int : IntegrableOn g (Ioc 0 R) volume := ((integrableOn_const (hs :=
      measure_Ioc_lt_top.ne)).add ((int_abs_V hV).mono_set Ioc_subset_Ioi_self)).add
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    have hG_cont : ContinuousOn G (Icc 0 R) := by
      have hc := continuousOn_primitive_interval' (ii_of_ioc hR hg_int) left_mem_uIcc
      rwa [uIcc_of_le hR] at hc
    have hiter : ∀ n : ℕ, ∀ x ∈ Icc 0 R, u x ≤ C₀ * (G x ^ n / (n.factorial : ℝ)) := fun n ↦ by
      induction n with
      | zero =>
        intro x hx; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
        exact add_le_add (norm_nj_le hV hζ hx.1) ((norm_njDeriv_le hV hζ hx.1).trans
          (mul_le_mul_of_nonneg_left (fTail_anti hV le_rfl hx.1) (Real.exp_pos _).le))
      | succ n ih =>
        intro x hx
        have h1 := nj_sub_eq hV hζ le_rfl hx.1; have h2 := njDeriv_sub_eq hV hζ le_rfl hx.1
        rw [hm0, sub_zero, integral_of_le hx.1] at h1
        rw [hmd0, sub_zero, integral_of_le hx.1] at h2
        have hi1 := (int_njDeriv_Ioc hV hζ le_rfl (b := x)).norm
        have hi2 : IntegrableOn (fun t ↦ ‖(V t : ℂ) * nj V ζ t - 2 * I * ζ * njDeriv V ζ t‖)
            (Ioc 0 x) volume := (((int_V_nj hV hζ).mono_set Ioc_subset_Ioi_self).sub
              ((int_njDeriv_Ioc hV hζ le_rfl (b := x)).const_mul _)).norm
        have hGint : IntegrableOn (fun t ↦ g t * G t ^ n) (Ioc 0 x) volume :=
          (int_Ioc_mul_cont (hg_int.mono_set (Ioc_subset_Ioc_right hx.2))
            ((hG_cont.pow n).mono (Icc_subset_Icc_right hx.2))).congr
              (ae_of_all _ fun _ ↦ mul_comm ..)
        have hle : u x ≤ ∫ t in Ioc 0 x, (C₀ / (n.factorial : ℝ)) * (g t * G t ^ n) := by
          refine (add_le_add (h1 ▸ norm_integral_le_integral_norm _)
            (h2 ▸ norm_integral_le_integral_norm _)).trans ?_
          rw [← integral_add hi1 hi2]
          refine setIntegral_mono_on (hi1.add hi2) (hGint.const_mul _) measurableSet_Ioc fun t ht ↦
            ?_
          have htri : ‖(V t : ℂ) * nj V ζ t - 2 * I * ζ * njDeriv V ζ t‖ ≤ (|V t| + 2 * ‖ζ‖) * u t
            := (norm_sub_le _ _).trans (by
              simp only [norm_mul, norm_real, Real.norm_eq_abs, norm_ofNat, norm_I, mul_one]
              dsimp [u]; nlinarith [abs_nonneg (V t), norm_nonneg ζ, norm_nonneg (nj V ζ t),
                norm_nonneg (njDeriv V ζ t)])
          have hstep := mul_le_mul_of_nonneg_left (ih t ⟨ht.1.le, ht.2.trans hx.2⟩)
            (by dsimp [g]; positivity : 0 ≤ g t)
          dsimp [g, u] at htri hstep ⊢
          nlinarith [norm_nonneg (nj V ζ t), show g t * (C₀ * (G t ^ n / (n.factorial : ℝ))) =
            (C₀ / (n.factorial : ℝ)) * (g t * G t ^ n) by dsimp [g]; ring]
        have hpow := int_pow_deriv_ac (f := G) (f' := g) hR
          (fun _ _ ↦ by dsimp [G]; simp only [integral_same, sub_zero]) hg_int n hx
        simp only [G, integral_same, zero_pow (Nat.succ_ne_zero n), sub_zero] at hpow
        rw [integral_const_mul, ← integral_of_le hx.1, show ∫ t in (0 : ℝ)..x, g t * G t ^ n =
            G x ^ (n + 1) / (n + 1 : ℝ) from eq_div_of_mul_eq (by positivity)
              (by linear_combination -hpow)] at hle
        exact hle.trans_eq (by rw [Nat.factorial_succ]; push_cast; field_simp)
    have hle0 : u R ≤ 0 := ge_of_tendsto'
      (by simpa using (Real.summable_pow_div_factorial (G R)).tendsto_atTop_zero.const_mul C₀)
      (fun n ↦ hiter n R (right_mem_Icc.mpr hR))
    exact norm_eq_zero.mp (le_antisymm
      (by dsimp [u] at hle0; linarith [norm_nonneg (njDeriv V ζ R)]) (norm_nonneg _))
  exact one_ne_zero (tendsto_nhds_unique (tendsto_nj hV hζ) (tendsto_const_nhds.congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun x hx ↦ (hzero x hx).symm)))
/-- Real-axis Wronskian `\theta(0, k) \theta'(0, -k) - \theta'(0, k) \theta(0, -k) = -2 i k`. -/
theorem faddeevJost_real_wronskian {V : ℝ → ℝ} (hV : IsFaddeevPotential V) (k : ℝ) :
    faddeevJost V (k : ℂ) 0 * faddeevJostDeriv V (-(k : ℂ)) 0 -
      faddeevJostDeriv V (k : ℂ) 0 * faddeevJost V (-(k : ℂ)) 0 = -2 * I * (k : ℂ) := by
  have hk : (0 : ℝ) ≤ ((k : ℂ)).im := (by simp); have hnk : (0 : ℝ) ≤ (-(k : ℂ)).im := (by simp)
  set W : ℝ → ℂ := fun x ↦ nj V (k : ℂ) x * njDeriv V (-(k : ℂ)) x -
      njDeriv V (k : ℂ) x * nj V (-(k : ℂ)) x -
      2 * I * (k : ℂ) * nj V (k : ℂ) x * nj V (-(k : ℂ)) x
  have hW_const : ∀ R : ℝ, 0 ≤ R → W R = W 0 := fun R hR ↦ by
    have hwr := wronskian_nj_sub hV hk hnk hR
    have hprod := ibp_ac hR (fun _ hx ↦ nj_sub_eq hV hk le_rfl hx.1)
      (fun _ hx ↦ nj_sub_eq hV hnk le_rfl hx.1)
      (int_njDeriv_Ioc hV hk le_rfl) (int_njDeriv_Ioc hV hnk le_rfl)
    rw [show (fun t ↦ -2 * I * (k : ℂ) * njDeriv V (k : ℂ) t * nj V (-(k : ℂ)) t +
        2 * I * (-(k : ℂ)) * nj V (k : ℂ) t * njDeriv V (-(k : ℂ)) t) =
        fun t ↦ (-2 * I * (k : ℂ)) * (njDeriv V (k : ℂ) t * nj V (-(k : ℂ)) t +
          nj V (k : ℂ) t * njDeriv V (-(k : ℂ)) t) from funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul, hprod] at hwr; dsimp [W]; linear_combination -hwr
  have hW0 : W 0 = -2 * I * (k : ℂ) := by
    linear_combination tendsto_nhds_unique (tendsto_const_nhds.congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun R hR ↦ (hW_const R hR).symm))
      ((((tendsto_nj hV hk).mul (tendsto_njDeriv hV hnk)).sub
        ((tendsto_njDeriv hV hk).mul (tendsto_nj hV hnk))).sub
        ((tendsto_const_nhds.mul (tendsto_nj hV hk)).mul (tendsto_nj hV hnk)))
  rw [show faddeevJost V (k : ℂ) 0 * faddeevJostDeriv V (-(k : ℂ)) 0 -
      faddeevJostDeriv V (k : ℂ) 0 * faddeevJost V (-(k : ℂ)) 0 = W 0 by
    dsimp [W, faddeevJost, faddeevJostDeriv]; simp; ring, hW0]
/-- Imaginary-part Wronskian `\mathrm{Im}(\theta'(0, k) \overline{\theta(0, k)}) = k`. -/
theorem im_faddeevJostDeriv_mul_conj {V : ℝ → ℝ} (hV : IsFaddeevPotential V) (k : ℝ) :
    (faddeevJostDeriv V (k : ℂ) 0 * starRingEnd ℂ (faddeevJost V (k : ℂ) 0)).im = k := by
  have hW := faddeevJost_real_wronskian hV k
  rw [faddeevJost_neg_real hV k le_rfl, faddeevJostDeriv_neg_real hV k le_rfl] at hW
  set z : ℂ := faddeevJostDeriv V (k : ℂ) 0 * starRingEnd ℂ (faddeevJost V (k : ℂ) 0)
  have hsub : z - starRingEnd ℂ z = 2 * I * (k : ℂ) := by
    simp only [z, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; linear_combination -hW
  exact ofReal_injective (mul_left_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero)
    (by have him := sub_conj z; push_cast at him; linear_combination -him + hsub))
/-- `freeDenom a b c d k` has no nonzero real roots when `a d - b c = -1`. -/
theorem freeDenom_real_ne_zero {a b c d : ℝ} (hdet : a * d - b * c = -1) {k : ℝ} (hk : k ≠ 0) :
    freeDenom a b c d (k : ℂ) ≠ 0 := by
  intro h0; rw [freeDenom_def] at h0
  have hre := congr_arg Complex.re h0; have him := congr_arg Complex.im h0
  simp only [sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
    zero_mul, add_re, pow_two, sub_im, mul_im, add_im, zero_add, add_zero, zero_re, zero_im]
    at hre him
  have had : a = d := sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (a - d) * k = 0)).resolve_right
    hk)
  have hc : c = -(b * (k * k)) := (by linarith); rw [had, hc] at hdet
  nlinarith [sq_nonneg d, sq_nonneg (b * k)]
/-- For real Faddeev potentials and `a d - b c = -1`, `charNumN` has no nonzero real zeros. -/
theorem charNumN_faddeevJost_real_ne_zero {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) {k : ℝ}
    (hk : k ≠ 0) : charNumN a b c d (faddeevJost V₁ (k : ℂ) 0) (faddeevJostDeriv V₁ (k : ℂ) 0)
    (faddeevJost V₂ (k : ℂ) 0) (faddeevJostDeriv V₂ (k : ℂ) 0) ≠ 0 := by
  intro h0
  have him₁ := im_faddeevJostDeriv_mul_conj hV₁ k; have him₂ := im_faddeevJostDeriv_mul_conj hV₂ k
  set w₁ := faddeevJost V₁ (k : ℂ) 0; set w₁' := faddeevJostDeriv V₁ (k : ℂ) 0
  set w₂ := faddeevJost V₂ (k : ℂ) 0; set w₂' := faddeevJostDeriv V₂ (k : ℂ) 0
  have hw₁ : w₁ ≠ 0 := fun h ↦ by rw [h, map_zero, mul_zero, zero_im] at him₁; exact hk him₁.symm
  set u : ℂ := (a : ℂ) * w₂ + (b : ℂ) * w₂'; set v : ℂ := (c : ℂ) * w₂ + (d : ℂ) * w₂'
  have huv : w₁' * u = w₁ * v := by rw [charNumN_def] at h0; linear_combination h0
  set lam : ℂ := u / w₁
  have hway1 : (v * starRingEnd ℂ u).im = ‖lam‖ ^ 2 * k := by
    have hu : u = lam * w₁ := by dsimp [lam]; field_simp [hw₁]
    have hv : v = lam * w₁' := by dsimp [lam]; linear_combination -(by
      rw [mul_div_assoc', huv, mul_div_cancel_left₀ _ hw₁] : w₁' * (u / w₁) = v)
    have hsq : lam * starRingEnd ℂ lam = (‖lam‖ ^ 2 : ℝ) := by rw [mul_conj, normSq_eq_norm_sq]
    rw [hu, hv, map_mul, show lam * w₁' * (starRingEnd ℂ lam * starRingEnd ℂ w₁) =
        ((‖lam‖ ^ 2 : ℝ) : ℂ) * (w₁' * starRingEnd ℂ w₁) by
      linear_combination (w₁' * starRingEnd ℂ w₁) * hsq, im_ofReal_mul, him₁]
  have hway2 : (v * starRingEnd ℂ u).im = -k := by
    have hexp : v * starRingEnd ℂ u = ((a * c * ‖w₂‖ ^ 2 + b * d * ‖w₂'‖ ^ 2 : ℝ) : ℂ) +
        ((b * c : ℝ) : ℂ) * (w₂ * starRingEnd ℂ w₂') +
        ((a * d : ℝ) : ℂ) * (w₂' * starRingEnd ℂ w₂) := by
      have h2 : ∀ z : ℂ, z * starRingEnd ℂ z = ((‖z‖ : ℂ) ^ 2) := fun z ↦ by
        rw [mul_conj, normSq_eq_norm_sq]; push_cast; rfl
      dsimp [u, v]; simp only [map_add, map_mul, conj_ofReal, ofReal_add, ofReal_mul, ofReal_pow]
      linear_combination (a : ℂ) * c * h2 w₂ + (b : ℂ) * d * h2 w₂'
    have hconj_im : (w₂ * starRingEnd ℂ w₂').im = -k := by
      rw [show w₂ * starRingEnd ℂ w₂' = starRingEnd ℂ (w₂' * starRingEnd ℂ w₂) by simp [mul_comm],
        conj_im, him₂]
    rw [hexp, add_im, add_im, ofReal_im, im_ofReal_mul, im_ofReal_mul, hconj_im, him₂, zero_add]
    linear_combination k * hdet
  exact hk ((mul_eq_zero.mp (by linarith : (‖lam‖ ^ 2 + 1) * k = 0)).resolve_left (by positivity))
private lemma norm_njDeriv_nj_le {V : ℝ → ℝ} (hV : IsFaddeevPotential V) {ζ : ℂ} (hζ : 0 ≤ ζ.im)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖njDeriv V ζ t * nj V 0 t‖ ≤ (Real.exp (fMom V 0) * Real.exp (fMom V 0)) * fTail V t := by
  rw [norm_mul]; linarith [mul_le_mul (norm_njDeriv_le hV hζ ht)
    (norm_nj_le hV (by simp : (0 : ℝ) ≤ (0 : ℂ).im) ht) (norm_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ abs_nonneg _))]
private lemma int_njDeriv_nj {V : ℝ → ℝ} (hV : IsFaddeevPotential V) {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    IntegrableOn (fun t ↦ njDeriv V ζ t * nj V 0 t) (Ioi (0 : ℝ)) volume :=
  ((int_fTail hV).const_mul _).mono' ((((cont_njDeriv_x hV hζ).mul (cont_nj_x hV (by simp))).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht ↦ norm_njDeriv_nj_le hV hζ ht.le)
private lemma tendsto_ucp {f : ℂ → ℂ} (hf : ContinuousOn f upperClosed) :
    Tendsto f (𝓝[upperClosedPunct] (0 : ℂ)) (𝓝 (f 0)) :=
  (hf.continuousWithinAt (by simp : (0 : ℂ) ∈ upperClosed)).tendsto.mono_left
    (nhdsWithin_mono 0 fun _ (h : _ ∈ upperClosedPunct) ↦ h.1)
private lemma isLittleO_mul_tendsto {f g : ℂ → ℂ} {L A : ℂ}
    (hf : (fun ζ ↦ f ζ - A * ζ) =o[𝓝[upperClosedPunct] (0 : ℂ)] (fun ζ ↦ ζ))
    (hg : Tendsto g (𝓝[upperClosedPunct] (0 : ℂ)) (𝓝 L)) :
    (fun ζ ↦ f ζ * g ζ - A * L * ζ) =o[𝓝[upperClosedPunct] (0 : ℂ)] (fun ζ ↦ ζ) := by
  have h1 : (fun ζ ↦ (f ζ - A * ζ) * g ζ) =o[𝓝[upperClosedPunct] (0 : ℂ)] (fun ζ ↦ ζ) := by
    simpa only [mul_one] using hf.mul_isBigO (hg.isBigO_one ℂ)
  have h2 : (fun ζ ↦ A * ζ * (g ζ - L)) =o[𝓝[upperClosedPunct] (0 : ℂ)] (fun ζ ↦ ζ) := by
    have hsub := hg.sub (tendsto_const_nhds (x := L)); rw [sub_self] at hsub
    simpa only [mul_one] using ((isBigO_refl (fun ζ : ℂ ↦ ζ) _).const_mul_left A).mul_isLittleO
      ((isLittleO_one_iff ℂ).mpr hsub)
  exact (h1.add h2).congr' (ev_all fun _ ↦ by ring) EventuallyEq.rfl
/-- **Master Low-Energy Identity** on `upperClosed` (without `C^2` regularity). -/
theorem faddeevJost_lowEnergy_master_upperClosed {V : ℝ → ℝ} (hV : IsFaddeevPotential V) :
    (fun ζ ↦ (faddeevJostDeriv V ζ 0 * faddeevJost V 0 0 -
        faddeevJost V ζ 0 * faddeevJostDeriv V 0 0) - I * ζ)
      =o[𝓝[upperClosed] (0 : ℂ)] (fun ζ ↦ ζ) := by
  have h0im : (0 : ℝ) ≤ (0 : ℂ).im := by simp
  have hmaster : ∀ {ζ : ℂ}, 0 ≤ ζ.im →
      faddeevJostDeriv V ζ 0 * faddeevJost V 0 0 - faddeevJost V ζ 0 * faddeevJostDeriv V 0 0 =
        I * ζ * faddeevJost V ζ 0 * faddeevJost V 0 0 +
          2 * I * ζ * ∫ t in Ioi (0 : ℝ), njDeriv V ζ t * nj V 0 t := fun {ζ} hζ ↦ by
    have hEq := tendsto_nhds_unique (((((tendsto_njDeriv hV hζ).mul (tendsto_nj hV h0im)).sub
        ((tendsto_nj hV hζ).mul (tendsto_njDeriv hV h0im))).sub tendsto_const_nhds).congr'
        ((eventually_ge_atTop (0 : ℝ)).mono fun R hR ↦ by
          have h := wronskian_nj_sub hV hζ h0im hR
          rwa [show (fun t ↦ -2 * I * ζ * njDeriv V ζ t * nj V 0 t + 2 * I * 0 * nj V ζ t *
              njDeriv V 0 t) = fun t ↦ (-2 * I * ζ) * (njDeriv V ζ t * nj V 0 t) from
              funext fun _ ↦ by ring, intervalIntegral.integral_const_mul] at h))
      ((intervalIntegral_tendsto_integral_Ioi 0 (int_njDeriv_nj hV hζ) tendsto_id).const_mul
        (-2 * I * ζ))
    dsimp [faddeevJost, faddeevJostDeriv]
    simp only [mul_zero, exp_zero, one_mul, zero_mul, add_zero]; linear_combination -hEq
  have hint0 : ∫ t in Ioi (0 : ℝ), njDeriv V 0 t * nj V 0 t = (1 - faddeevJost V 0 0 ^ 2) / 2 := by
    have hEq := tendsto_nhds_unique ((intervalIntegral_tendsto_integral_Ioi 0
        (int_njDeriv_nj hV h0im) tendsto_id).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun R hR ↦
          by have hpow := int_pow_deriv_ac hR (fun _ hx ↦ nj_sub_eq hV h0im le_rfl hx.1)
               (int_njDeriv_Ioc hV h0im le_rfl) 1 (right_mem_Icc.mpr hR)
             simp only [pow_one, Nat.cast_one, id_eq] at hpow ⊢
             change nj V 0 R ^ 2 - nj V 0 0 ^ 2 = ((1 : ℂ) + 1) * ∫ t in (0 : ℝ)..R,
               njDeriv V 0 t * nj V 0 t at hpow; linear_combination -hpow / 2))
      ((((tendsto_nj hV h0im).pow 2).sub (tendsto_const_nhds (x := nj V 0 0 ^ 2))).div_const 2)
    dsimp [faddeevJost]; simp only [mul_zero, exp_zero, one_mul]; simpa using hEq
  set g : ℂ → ℂ := fun ζ ↦ I * faddeevJost V ζ 0 * faddeevJost V 0 0 +
      2 * I * (∫ t in Ioi (0 : ℝ), njDeriv V ζ t * nj V 0 t) - I
  have hint_cont : ContinuousOn (fun ζ ↦ ∫ t in Ioi (0 : ℝ), njDeriv V ζ t * nj V 0 t)
      upperClosed := continuousOn_of_dominated
    (bound := fun t : ℝ ↦ (Real.exp (fMom V 0) * Real.exp (fMom V 0)) * fTail V t)
    (fun ζ hζ ↦ (int_njDeriv_nj hV (mem_upperClosed.mp hζ)).aestronglyMeasurable)
    (fun ζ hζ ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht ↦
      norm_njDeriv_nj_le hV (mem_upperClosed.mp hζ) ht.le)
    ((int_fTail hV).const_mul _) (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht ↦
      (cont_njDeriv_ζ hV ht.le).mul continuousOn_const)
  have hg_cont : ContinuousOn g upperClosed :=
    (((continuousOn_const.mul (continuousOn_faddeevJost hV le_rfl)).mul continuousOn_const).add
      (continuousOn_const.mul hint_cont)).sub continuousOn_const
  have hg_tend : Tendsto g (𝓝[upperClosed] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    have h := hg_cont.continuousWithinAt (by simp : (0 : ℂ) ∈ upperClosed)
    have hg0 : g 0 = 0 := (by dsimp [g]; rw [hint0]; ring); rwa [ContinuousWithinAt, hg0] at h
  rw [isLittleO_iff]; intro c hc
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp hg_tend c hc] with ζ hζ hgζ
  rw [show (faddeevJostDeriv V ζ 0 * faddeevJost V 0 0 -
      faddeevJost V ζ 0 * faddeevJostDeriv V 0 0) - I * ζ = ζ * g ζ by
    dsimp [g]; linear_combination hmaster (mem_upperClosed.mp hζ), norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (by simpa [dist_zero_right] using hgζ.le) (norm_nonneg _)
/-- **Master Low-Energy Identity** on `upperClosedPunct`. -/
theorem faddeevJost_lowEnergy_master {V : ℝ → ℝ} (hV : IsFaddeevPotential V) : (fun ζ ↦
  (faddeevJostDeriv V ζ 0 * faddeevJost V 0 0 - faddeevJost V ζ 0 * faddeevJostDeriv V 0 0) - I *
  ζ) =o[𝓝[upperClosedPunct] (0 : ℂ)] (fun ζ ↦ ζ) := (faddeevJost_lowEnergy_master_upperClosed
  hV).mono (nhdsWithin_mono 0 fun _ (h : _ ∈ upperClosedPunct) ↦ h.1)
/-- Low-energy logarithmic-derivative expansion when `\theta(0, 0) \neq 0`. -/
theorem faddeevJost_logDeriv_lowEnergy {V : ℝ → ℝ} (hV : IsFaddeevPotential V)
    (hw0 : faddeevJost V 0 0 ≠ 0) : (fun ζ ↦ faddeevJostDeriv V ζ 0 / faddeevJost V ζ 0 -
        faddeevJostDeriv V 0 0 / faddeevJost V 0 0 - I * ζ / faddeevJost V 0 0 ^ 2)
      =o[𝓝[upperClosedPunct] (0 : ℂ)] id := by
  have hw_tend := tendsto_ucp (continuousOn_faddeevJost hV le_rfl)
  have hinv_tend : Tendsto (fun ζ ↦ (faddeevJost V ζ 0 * faddeevJost V 0 0)⁻¹)
      (𝓝[upperClosedPunct] (0 : ℂ)) (𝓝 ((faddeevJost V 0 0 ^ 2)⁻¹)) :=
    (by simpa [pow_two] using hw_tend.mul (tendsto_const_nhds (x := faddeevJost V 0 0)) :
      Tendsto (fun ζ ↦ faddeevJost V ζ 0 * faddeevJost V 0 0) _ _).inv₀ (pow_ne_zero 2 hw0)
  refine (isLittleO_mul_tendsto (faddeevJost_lowEnergy_master hV) hinv_tend).congr' ?_
    EventuallyEq.rfl
  filter_upwards [hw_tend.eventually_ne hw0] with ζ hζ; field_simp [hζ, hw0]
/-- When `\theta(0, 0) = 0`, `\theta(0, \zeta)` is differentiable within `upperClosed` at `0` with
derivative `-i / \theta'(0, 0)`. -/
theorem hasDerivWithinAt_faddeevJost_zero {V : ℝ → ℝ} (hV : IsFaddeevPotential V)
    (hw0 : faddeevJost V 0 0 = 0) :
    HasDerivWithinAt (fun ζ ↦ faddeevJost V ζ 0) (-I / faddeevJostDeriv V 0 0) upperClosed 0 := by
  have hwd0 := (faddeevJost_not_both_zero hV (by simp)).resolve_left (not_not.mpr hw0)
  rw [hasDerivWithinAt_iff_isLittleO]
  exact ((faddeevJost_lowEnergy_master_upperClosed hV).const_mul_left
    (-(faddeevJostDeriv V 0 0))⁻¹).congr' (ev_all fun _ ↦ by
      rw [hw0]; simp only [mul_zero, zero_sub, sub_zero, smul_eq_mul]; field_simp [hwd0]; ring)
    (ev_all fun _ ↦ by simp)
/-- Linear low-energy expansion of `\theta(0, \zeta)` when `\theta(0, 0) = 0`. -/
theorem faddeevJost_zero_linear_lowEnergy {V : ℝ → ℝ} (hV : IsFaddeevPotential V)
    (hw0 : faddeevJost V 0 0 = 0) : (fun ζ ↦ faddeevJost V ζ 0 - (-I / faddeevJostDeriv V 0 0) * ζ)
      =o[𝓝[upperClosedPunct] (0 : ℂ)] id :=
  ((hasDerivWithinAt_iff_isLittleO.mp (hasDerivWithinAt_faddeevJost_zero hV hw0)).mono
    (nhdsWithin_mono 0 fun _ (hx : _ ∈ upperClosedPunct) ↦ hx.1)).congr' (ev_all fun _ ↦ by
      rw [hw0]; simp only [sub_zero, smul_eq_mul]; ring) (ev_all fun _ ↦ by simp)
/-! ### Part 4: Unconditional Lemma 3.1 and High-Energy Asymptotics -/
/-- Perturbation determinant `D(\zeta^2) = N(\zeta) / \mathrm{freeDenom}(\zeta)` on Faddeev Jost
solutions `faddeevJost V₁`, `faddeevJost V₂`. -/
noncomputable def faddeevPerturbationDet (a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) (ζ : ℂ) : ℂ :=
  charNumN a b c d (faddeevJost V₁ ζ 0) (faddeevJostDeriv V₁ ζ 0)
    (faddeevJost V₂ ζ 0) (faddeevJostDeriv V₂ ζ 0) / freeDenom a b c d ζ
/-- Definitional unfolding of `faddeevPerturbationDet`. -/
theorem faddeevPerturbationDet_def (a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) (ζ : ℂ) : faddeevPerturbationDet
    a b c d V₁ V₂ ζ = charNumN a b c d (faddeevJost V₁ ζ 0) (faddeevJostDeriv V₁ ζ 0)
    (faddeevJost V₂ ζ 0) (faddeevJostDeriv V₂ ζ 0) / freeDenom a b c d ζ := by
  rw [faddeevPerturbationDet]
/-- Non-vanishing of `faddeevPerturbationDet` on the nonzero real axis when `a d - b c = -1`. -/
theorem faddeevPerturbationDet_real_ne_zero {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) {k : ℝ}
    (hk : k ≠ 0) : faddeevPerturbationDet a b c d V₁ V₂ (k : ℂ) ≠ 0 := by
  rw [faddeevPerturbationDet_def]
  exact div_ne_zero (charNumN_faddeevJost_real_ne_zero hdet hV₁ hV₂ hk)
    (freeDenom_real_ne_zero hdet hk)
/-- Real-axis conjugate symmetry `D((-k)^2) = \overline{D(k^2)}` for real Faddeev potentials. -/
theorem faddeevPerturbationDet_neg_real (a b c d : ℝ) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) (k : ℝ) : faddeevPerturbationDet a
    b c d V₁ V₂ (-(k : ℂ)) = starRingEnd ℂ (faddeevPerturbationDet a b c d V₁ V₂ (k : ℂ)) := by
  rw [faddeevPerturbationDet_def, faddeevPerturbationDet_def, charNumN_def, charNumN_def,
    freeDenom_def, freeDenom_def, faddeevJost_neg_real hV₁ k le_rfl, faddeevJostDeriv_neg_real hV₁
    k le_rfl, faddeevJost_neg_real hV₂ k le_rfl, faddeevJostDeriv_neg_real hV₂ k le_rfl]
  simp only [map_div₀, map_sub, map_add, map_mul, map_pow, conj_ofReal, conj_I]; ring_nf
/-- Corrected linear coefficient `\tilde{\alpha}_1` when `w₁₀ ≠ 0`, `w₂₀ ≠ 0`, and `L(0) = 0`. -/
noncomputable def faddeevCorrectedAlpha1 (a b d : ℝ) (w₁₀ w₁'₀ w₂₀ w₂'₀ : ℂ) : ℂ :=
  ((b : ℂ) * (w₁'₀ / w₂₀ + w₂'₀ / w₁₀) + (a : ℂ) * (w₂₀ / w₁₀) - (d : ℂ) * (w₁₀ / w₂₀)) * I
/-- Definitional unfolding of `faddeevCorrectedAlpha1`. -/
theorem faddeevCorrectedAlpha1_def (a b d : ℝ) (w₁₀ w₁'₀ w₂₀ w₂'₀ : ℂ) :
    faddeevCorrectedAlpha1 a b d w₁₀ w₁'₀ w₂₀ w₂'₀ = ((b : ℂ) * (w₁'₀ / w₂₀ + w₂'₀ / w₁₀) +
        (a : ℂ) * (w₂₀ / w₁₀) - (d : ℂ) * (w₁₀ / w₂₀)) * I := by rw [faddeevCorrectedAlpha1]
/-- Pole-order integer `P(a, b, c, d) \in \{0, 1, 2\}` of `freeDenom a b c d` at `\zeta = 0`. -/
noncomputable def faddeevPoleOrder (a b c d : ℝ) : ℤ :=
  if c ≠ 0 then 0 else if a - d ≠ 0 then 1 else if b ≠ 0 then 2 else 0
/-- Definitional unfolding of `faddeevPoleOrder`. -/
theorem faddeevPoleOrder_def (a b c d : ℝ) : faddeevPoleOrder a b c d =
    if c ≠ 0 then 0 else if a - d ≠ 0 then 1 else if b ≠ 0 then 2 else 0 := by rw [faddeevPoleOrder]
/-- Unified zero-order integer `X \in \{Q, R, S, T\}` of `charNumN` at `\zeta = 0`. -/
noncomputable def faddeevZeroOrder (a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) : ℤ :=
  let w₁₀ := faddeevJost V₁ 0 0; let w₁'₀ := faddeevJostDeriv V₁ 0 0
  let w₂₀ := faddeevJost V₂ 0 0; let w₂'₀ := faddeevJostDeriv V₂ 0 0
  if w₁₀ ≠ 0 ∧ w₂₀ ≠ 0 then if charFuncL a b c d w₁₀ w₁'₀ w₂₀ w₂'₀ ≠ 0 then 0
    else if faddeevCorrectedAlpha1 a b d w₁₀ w₁'₀ w₂₀ w₂'₀ ≠ 0 then 1 else if b ≠ 0 then 2 else 0
  else if w₁₀ = 0 ∧ w₂₀ ≠ 0 then if alpha2 a b w₁'₀ w₂₀ w₂'₀ ≠ 0 then 0 else 1
  else if w₁₀ ≠ 0 ∧ w₂₀ = 0 then if alpha3 b d w₁₀ w₁'₀ w₂'₀ ≠ 0 then 0 else 1
  else if b ≠ 0 then 0
    else if alpha4 a d w₁'₀ w₂'₀ (-I / w₁'₀) (-I / w₂'₀) ≠ 0 then 1 else if c ≠ 0 then 2 else 0
/-- Definitional unfolding of `faddeevZeroOrder`. -/
theorem faddeevZeroOrder_def (a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) : faddeevZeroOrder a b c d V₁ V₂ =
    let w₁₀ := faddeevJost V₁ 0 0; let w₁'₀ := faddeevJostDeriv V₁ 0 0
    let w₂₀ := faddeevJost V₂ 0 0; let w₂'₀ := faddeevJostDeriv V₂ 0 0
    if w₁₀ ≠ 0 ∧ w₂₀ ≠ 0 then if charFuncL a b c d w₁₀ w₁'₀ w₂₀ w₂'₀ ≠ 0 then 0
      else if faddeevCorrectedAlpha1 a b d w₁₀ w₁'₀ w₂₀ w₂'₀ ≠ 0 then 1 else if b ≠ 0 then 2 else 0
    else if w₁₀ = 0 ∧ w₂₀ ≠ 0 then if alpha2 a b w₁'₀ w₂₀ w₂'₀ ≠ 0 then 0 else 1
    else if w₁₀ ≠ 0 ∧ w₂₀ = 0 then if alpha3 b d w₁₀ w₁'₀ w₂'₀ ≠ 0 then 0 else 1
    else if b ≠ 0 then 0 else if alpha4 a d w₁'₀ w₂'₀ (-I / w₁'₀) (-I / w₂'₀) ≠ 0 then 1
      else if c ≠ 0 then 2 else 0 := by rw [faddeevZeroOrder]
private lemma eq_ofReal_re {z : ℂ} (hz : z.im = 0) : (z.re : ℂ) = z :=
  Complex.ext rfl (by simp [hz])
private lemma re_ne_zero {z : ℂ} (hz : z ≠ 0) (hi : z.im = 0) : z.re ≠ 0 :=
  fun h ↦ hz (by rw [← eq_ofReal_re hi, h]; simp)
/-- Non-vanishing of `faddeevCorrectedAlpha1` when `w₁₀ ≠ 0`, `w₂₀ ≠ 0`, and `L(0) = 0`. -/
theorem faddeevCorrectedAlpha1_ne_zero {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {w₁₀ w₁'₀ w₂₀ w₂'₀ : ℂ} (hw₁ : w₁₀ ≠ 0) (hw₂ : w₂₀ ≠ 0)
    (hi₁ : w₁₀.im = 0) (hi₁' : w₁'₀.im = 0) (hi₂ : w₂₀.im = 0) (hi₂' : w₂'₀.im = 0)
    (hL0 : charFuncL a b c d w₁₀ w₁'₀ w₂₀ w₂'₀ = 0) :
    faddeevCorrectedAlpha1 a b d w₁₀ w₁'₀ w₂₀ w₂'₀ ≠ 0 := by
  set r₁ := w₁₀.re; set s₁ := w₁'₀.re; set r₂ := w₂₀.re; set s₂ := w₂'₀.re
  have hr₁ : r₁ ≠ 0 := re_ne_zero hw₁ hi₁; have hr₂ : r₂ ≠ 0 := re_ne_zero hw₂ hi₂
  set q₁ := s₁ / r₁; set q₂ := s₂ / r₂
  have hL_real : a * q₁ - d * q₂ + b * (q₁ * q₂) - c = 0 := by
    rw [charFuncL_def, ← eq_ofReal_re hi₁, ← eq_ofReal_re hi₁', ← eq_ofReal_re hi₂,
      ← eq_ofReal_re hi₂', mul_div_mul_comm] at hL0
    exact ofReal_eq_zero.mp (by dsimp [q₁, q₂]; push_cast; exact hL0)
  have hXY : (a + b * q₂) * (b * q₁ - d) = 1 := by
    have hc : c = a * q₁ - d * q₂ + b * (q₁ * q₂) := (by linarith); rw [hc] at hdet; linarith
  have hcomb_ne : (a + b * q₂) * (r₂ / r₁) + (b * q₁ - d) * (r₁ / r₂) ≠ 0 := fun h0 ↦ by
    have h1 : (r₁ / r₂) * (r₂ / r₁) = 1 := by field_simp [hr₁, hr₂]
    have hprod : (a + b * q₂) ^ 2 + (r₁ / r₂) ^ 2 = 0 := by
      linear_combination (a + b * q₂) * (r₁ / r₂) * h0 - (a + b * q₂) ^ 2 * h1 - (r₁ / r₂) ^ 2 * hXY
    nlinarith [sq_pos_of_ne_zero (div_ne_zero hr₁ hr₂), sq_nonneg (a + b * q₂)]
  have hreal_eq : b * (s₁ / r₂ + s₂ / r₁) + a * (r₂ / r₁) - d * (r₁ / r₂) =
      (a + b * q₂) * (r₂ / r₁) + (b * q₁ - d) * (r₁ / r₂) := by dsimp [q₁, q₂]; field_simp; ring
  rw [faddeevCorrectedAlpha1_def, ← eq_ofReal_re hi₁, ← eq_ofReal_re hi₁', ← eq_ofReal_re hi₂,
    ← eq_ofReal_re hi₂', show (b : ℂ) * ((s₁ : ℂ) / (r₂ : ℂ) + (s₂ : ℂ) / (r₁ : ℂ)) +
      (a : ℂ) * ((r₂ : ℂ) / (r₁ : ℂ)) - (d : ℂ) * ((r₁ : ℂ) / (r₂ : ℂ)) =
      (((a + b * q₂) * (r₂ / r₁) + (b * q₁ - d) * (r₁ / r₂) : ℝ) : ℂ) by
        rw [← hreal_eq]; push_cast; rfl]
  exact mul_ne_zero (ofReal_ne_zero.mpr hcomb_ne) I_ne_zero
/-- Non-vanishing of the linear coefficient when `w₁₀ = 0`, `w₂₀ ≠ 0`, `alpha2 = 0`. -/
theorem faddeevCase3_coeff_ne_zero {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {w₁'₀ w₂₀ w₂'₀ : ℂ} (hw₁' : w₁'₀ ≠ 0) (hw₂ : w₂₀ ≠ 0)
    (hi₁' : w₁'₀.im = 0) (hi₂ : w₂₀.im = 0) (hα₂ : alpha2 a b w₁'₀ w₂₀ w₂'₀ = 0) :
    b ≠ 0 ∧ I * ((b : ℂ) * w₁'₀ / w₂₀ + w₂₀ / ((b : ℂ) * w₁'₀)) ≠ 0 := by
  have hab : (a : ℂ) * w₂₀ + (b : ℂ) * w₂'₀ = 0 := by
    rw [alpha2_def] at hα₂; exact (mul_eq_zero.mp (by linear_combination hα₂ :
      w₁'₀ * ((a : ℂ) * w₂₀ + (b : ℂ) * w₂'₀) = 0)).resolve_left hw₁'
  have hb : b ≠ 0 := fun hb0 ↦ by
    rw [hb0, ofReal_zero, zero_mul, add_zero] at hab
    have ha0 : a = 0 := ofReal_eq_zero.mp ((mul_eq_zero.mp hab).resolve_right hw₂)
    rw [ha0, hb0] at hdet; norm_num at hdet
  refine ⟨hb, ?_⟩; have hr₁' := re_ne_zero hw₁' hi₁'; have hr₂ := re_ne_zero hw₂ hi₂
  set t : ℝ := b * w₁'₀.re / w₂₀.re; have ht : t ≠ 0 := div_ne_zero (mul_ne_zero hb hr₁') hr₂
  rw [show (b : ℂ) * w₁'₀ / w₂₀ + w₂₀ / ((b : ℂ) * w₁'₀) = ((t + t⁻¹ : ℝ) : ℂ) by
    rw [← eq_ofReal_re hi₁', ← eq_ofReal_re hi₂]; dsimp [t]; push_cast; field_simp [hb, hr₁', hr₂]]
  exact mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr fun h0 ↦ by
    have := congr_arg (fun z ↦ t * z) h0
    rw [mul_add, mul_inv_cancel₀ ht, mul_zero] at this; nlinarith [sq_nonneg t])
/-- Non-vanishing of the linear coefficient when `w₁₀ ≠ 0`, `w₂₀ = 0`, `alpha3 = 0`. -/
theorem faddeevCase4_coeff_ne_zero {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {w₁₀ w₁'₀ w₂'₀ : ℂ} (hw₁ : w₁₀ ≠ 0) (hw₂' : w₂'₀ ≠ 0)
    (hi₁ : w₁₀.im = 0) (hi₂' : w₂'₀.im = 0) (hα₃ : alpha3 b d w₁₀ w₁'₀ w₂'₀ = 0) :
    b ≠ 0 ∧ I * ((b : ℂ) * w₂'₀ / w₁₀ + w₁₀ / ((b : ℂ) * w₂'₀)) ≠ 0 :=
  faddeevCase3_coeff_ne_zero (a := -d) (b := b) (c := c) (d := -a) (w₂'₀ := w₁'₀) (by linarith) hw₂'
    hw₁ hi₂' hi₁ (by rw [alpha2_def]; rw [alpha3_def] at hα₃; push_cast; linear_combination hα₃)
/-- Non-vanishing of `alpha4` when `w₁₀ = 0`, `w₂₀ = 0`, and `b = 0` when `a d - b c = -1`. -/
theorem faddeevAlpha4_ne_zero {a c d : ℝ} (hdet : a * d - 0 * c = -1)
    {w₁'₀ w₂'₀ : ℂ} (hw₁' : w₁'₀ ≠ 0) (hw₂' : w₂'₀ ≠ 0) (hi₁' : w₁'₀.im = 0) (hi₂' : w₂'₀.im = 0) :
    alpha4 a d w₁'₀ w₂'₀ (-I / w₁'₀) (-I / w₂'₀) ≠ 0 := by
  set s₁ := w₁'₀.re; set s₂ := w₂'₀.re
  have hs₁ : s₁ ≠ 0 := re_ne_zero hw₁' hi₁'; have hs₂ : s₂ ≠ 0 := re_ne_zero hw₂' hi₂'
  have hnum_ne : d * s₂ ^ 2 - a * s₁ ^ 2 ≠ 0 := fun h0 ↦ by
    have hlhs : d ^ 2 * s₂ ^ 2 + s₁ ^ 2 = 0 := by linear_combination d * h0 + s₁ ^ 2 * hdet
    nlinarith [sq_pos_of_ne_zero hs₁, sq_nonneg (d * s₂)]
  rw [alpha4_def, ← eq_ofReal_re hi₁', ← eq_ofReal_re hi₂',
    show (a : ℂ) * (s₁ : ℂ) * (-I / (s₂ : ℂ)) - (d : ℂ) * (-I / (s₁ : ℂ)) * (s₂ : ℂ) =
      I * (((d * s₂ ^ 2 - a * s₁ ^ 2 : ℝ) : ℂ) / ((s₁ : ℂ) * (s₂ : ℂ))) by
      push_cast; field_simp [hs₁, hs₂]; ring]
  exact mul_ne_zero I_ne_zero (div_ne_zero (ofReal_ne_zero.mpr hnum_ne)
    (mul_ne_zero (ofReal_ne_zero.mpr hs₁) (ofReal_ne_zero.mpr hs₂)))
section LowEnergyHelpers
local notation "F₀" => 𝓝[upperClosedPunct] (0 : ℂ)
private abbrev HasOrder (f : ℂ → ℂ) (p : ℤ) : Prop :=
  ∃ C : ℂ, C ≠ 0 ∧ (fun ζ ↦ f ζ - C * ζ ^ p) =o[F₀] (fun ζ ↦ ζ ^ p)
private noncomputable abbrev cn (a b c d : ℝ) (V₁ V₂ : ℝ → ℝ) (ζ : ℂ) : ℂ :=
  charNumN a b c d (faddeevJost V₁ ζ 0) (faddeevJostDeriv V₁ ζ 0)
    (faddeevJost V₂ ζ 0) (faddeevJostDeriv V₂ ζ 0)
private lemma isBigO_of_linear {f : ℂ → ℂ} {A : ℂ}
    (hf : (fun ζ ↦ f ζ - A * ζ) =o[F₀] (fun ζ ↦ ζ)) : f =O[F₀] (fun ζ ↦ ζ) :=
  (hf.isBigO.add ((isBigO_refl (fun ζ : ℂ ↦ ζ) F₀).const_mul_left A)).congr
    (fun _ ↦ by ring) (fun _ ↦ rfl)
private lemma isLittleO_div_ucp {num den : ℂ → ℂ} {C_num C_den : ℂ} {p q : ℤ}
    (hC_den : C_den ≠ 0) (hnum : (fun ζ ↦ num ζ - C_num * ζ ^ p) =o[F₀] (fun ζ ↦ ζ ^ p))
    (hden : (fun ζ ↦ den ζ - C_den * ζ ^ q) =o[F₀] (fun ζ ↦ ζ ^ q)) :
    (fun ζ ↦ num ζ / den ζ - (C_num / C_den) * ζ ^ (p - q)) =o[F₀] (fun ζ ↦ ζ ^ (p - q)) := by
  let r₁ := fun ζ ↦ (num ζ - C_num * ζ ^ p) / ζ ^ p
  let r₂ := fun ζ ↦ (den ζ - C_den * ζ ^ q) / ζ ^ q
  have hden_lim : Tendsto (fun ζ ↦ C_den + r₂ ζ) F₀ (𝓝 C_den) := by
    simpa using tendsto_const_nhds.add hden.tendsto_div_nhds_zero
  let rem := fun ζ ↦ (C_den * r₁ ζ - C_num * r₂ ζ) / (C_den * (C_den + r₂ ζ))
  have hrem_lim : Tendsto rem F₀ (𝓝 0) := by
    have hdiv := ((show Tendsto (fun ζ ↦ C_den * r₁ ζ - C_num * r₂ ζ) F₀ (𝓝 0) by
      simpa using (tendsto_const_nhds.mul hnum.tendsto_div_nhds_zero).sub
        (tendsto_const_nhds.mul hden.tendsto_div_nhds_zero))).div
      (tendsto_const_nhds.mul hden_lim) (mul_ne_zero hC_den hC_den); rwa [zero_div] at hdiv
  refine (((isLittleO_one_iff ℂ).mpr hrem_lim).mul_isBigO
    (isBigO_refl (fun ζ : ℂ ↦ ζ ^ (p - q)) F₀)).congr' ?_ (ev_all fun _ ↦ by simp)
  filter_upwards [self_mem_nhdsWithin, hden_lim.eventually_ne hC_den] with ζ hζ hden_ne
  rw [show num ζ = (C_num + r₁ ζ) * ζ ^ p by dsimp [r₁]; field_simp [zpow_ne_zero p hζ.2]; ring,
    show den ζ = (C_den + r₂ ζ) * ζ ^ q by dsimp [r₂]; field_simp [zpow_ne_zero q hζ.2]; ring,
    mul_div_mul_comm, ← zpow_sub₀ hζ.2 p q]; dsimp [rem]; field_simp [hC_den, hden_ne]; ring
private lemma freeDenom_lowE {a b c d : ℝ} (hdet : a * d - b * c = -1) :
    HasOrder (freeDenom a b c d) (faddeevPoleOrder a b c d) := by
  by_cases hc : c ≠ 0
  · refine ⟨-(c : ℂ), neg_ne_zero.mpr (ofReal_ne_zero.mpr hc), ?_⟩
    rw [show faddeevPoleOrder a b c d = 0 by rw [faddeevPoleOrder_def]; simp [hc]]
    have h1 : Tendsto (fun ζ : ℂ ↦ ((a : ℂ) - d) * I * ζ - (b : ℂ) * ζ ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul tendsto_id).sub
        (tendsto_const_nhds.mul ((continuous_pow 2).tendsto (0 : ℂ)))
    exact ((isLittleO_one_iff ℂ).mpr (h1.mono_left nhdsWithin_le_nhds)).congr' (ev_all fun _ ↦ by
      dsimp only; rw [freeDenom_def]; simp only [zpow_zero, mul_one]; ring) (ev_all fun _ ↦ by simp)
  · push Not at hc
    have had : a - d ≠ 0 := fun h ↦ by
      have heq : a = d := sub_eq_zero.mp h; rw [hc, heq] at hdet; nlinarith [sq_nonneg d]
    refine ⟨((a : ℂ) - d) * I, mul_ne_zero (by exact_mod_cast had) I_ne_zero, ?_⟩
    rw [show faddeevPoleOrder a b c d = 1 by rw [faddeevPoleOrder_def]; simp [hc, had]]
    exact (((isBigO_refl (fun ζ : ℂ ↦ ζ) F₀).const_mul_left (-(b : ℂ))).mul_isLittleO
      ((isLittleO_one_iff ℂ).mpr (tendsto_id.mono_left nhdsWithin_le_nhds))).congr' (ev_all fun _ ↦
        by dsimp only; rw [freeDenom_def, hc]; simp only [zpow_one, ofReal_zero, add_zero, id_eq]
           ring) (ev_all fun _ ↦ by simp)
private lemma charNumN_case2_linear {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂)
    (hw₁₀ : faddeevJost V₁ 0 0 ≠ 0) (hw₂₀ : faddeevJost V₂ 0 0 ≠ 0)
    (hL0 : charFuncL a b c d (faddeevJost V₁ 0 0) (faddeevJostDeriv V₁ 0 0)
      (faddeevJost V₂ 0 0) (faddeevJostDeriv V₂ 0 0) = 0) : HasOrder (cn a b c d V₁ V₂) 1 := by
  set w₁ := fun ζ ↦ faddeevJost V₁ ζ 0; set w₁' := fun ζ ↦ faddeevJostDeriv V₁ ζ 0
  set w₂ := fun ζ ↦ faddeevJost V₂ ζ 0; set w₂' := fun ζ ↦ faddeevJostDeriv V₂ ζ 0
  have hw₁_t := tendsto_ucp (continuousOn_faddeevJost hV₁ le_rfl)
  have hw₂_t := tendsto_ucp (continuousOn_faddeevJost hV₂ le_rfl)
  have hw₂'_t := tendsto_ucp (continuousOn_faddeevJostDeriv hV₂ le_rfl)
  refine ⟨faddeevCorrectedAlpha1 a b d (w₁ 0) (w₁' 0) (w₂ 0) (w₂' 0),
    faddeevCorrectedAlpha1_ne_zero hdet hw₁₀ hw₂₀ (faddeevJost_zero_im hV₁ le_rfl)
      (faddeevJostDeriv_zero_im hV₁ le_rfl) (faddeevJost_zero_im hV₂ le_rfl)
      (faddeevJostDeriv_zero_im hV₂ le_rfl) hL0, ?_⟩
  set δ₁ := fun ζ ↦ w₁' ζ / w₁ ζ - w₁' 0 / w₁ 0; set δ₂ := fun ζ ↦ w₂' ζ / w₂ ζ - w₂' 0 / w₂ 0
  have hδ₁ : (fun ζ ↦ δ₁ ζ - (I / w₁ 0 ^ 2) * ζ) =o[F₀] (fun ζ ↦ ζ) :=
    (faddeevJost_logDeriv_lowEnergy hV₁ hw₁₀).congr'
      (ev_all fun _ ↦ by dsimp [δ₁, w₁, w₁']; ring) EventuallyEq.rfl
  have hδ₂ : (fun ζ ↦ δ₂ ζ - (I / w₂ 0 ^ 2) * ζ) =o[F₀] (fun ζ ↦ ζ) :=
    (faddeevJost_logDeriv_lowEnergy hV₂ hw₂₀).congr'
      (ev_all fun _ ↦ by dsimp [δ₂, w₂, w₂']; ring) EventuallyEq.rfl
  have hprod_o : (fun ζ ↦ (b : ℂ) * (δ₁ ζ * δ₂ ζ)) =o[F₀] (fun ζ ↦ ζ) := by
    have hδ₂_o1 : δ₂ =o[F₀] (fun _ : ℂ ↦ (1 : ℂ)) := (isLittleO_one_iff ℂ).mpr (by
      have h := (hw₂'_t.div hw₂_t hw₂₀).sub (tendsto_const_nhds (x := w₂' 0 / w₂ 0))
      rwa [sub_self] at h)
    simpa only [mul_one] using ((isBigO_of_linear hδ₁).mul_isLittleO hδ₂_o1).const_mul_left (b : ℂ)
  set c₁ : ℂ := (a : ℂ) + (b : ℂ) * (w₂' 0 / w₂ 0); set c₂ : ℂ := (b : ℂ) * (w₁' 0 / w₁ 0) - (d : ℂ)
  set A : ℂ := c₁ * (I / w₁ 0 ^ 2) + c₂ * (I / w₂ 0 ^ 2)
  have hL_o : (fun ζ ↦ charFuncL a b c d (w₁ ζ) (w₁' ζ) (w₂ ζ) (w₂' ζ) - A * ζ) =o[F₀]
      (fun ζ ↦ ζ) := (((hδ₁.const_mul_left c₁).add (hδ₂.const_mul_left c₂)).add hprod_o).congr'
    (ev_all fun _ ↦ by
      dsimp only; rw [charFuncL_def] at hL0 ⊢; dsimp [δ₁, δ₂, c₁, c₂, A]
      rw [mul_div_mul_comm] at hL0 ⊢; linear_combination -hL0) EventuallyEq.rfl
  have hN_o := isLittleO_mul_tendsto hL_o (hw₁_t.mul hw₂_t)
  rw [show A * (w₁ 0 * w₂ 0) = faddeevCorrectedAlpha1 a b d (w₁ 0) (w₁' 0) (w₂ 0) (w₂' 0) by
    rw [faddeevCorrectedAlpha1_def]; dsimp [A, c₁, c₂, w₁, w₁', w₂, w₂']
    field_simp [hw₁₀, hw₂₀]; ring] at hN_o
  refine hN_o.congr' ?_ (ev_all fun _ ↦ by simp)
  filter_upwards [hw₁_t.eventually_ne hw₁₀, hw₂_t.eventually_ne hw₂₀] with ζ h1 h2
  dsimp only [cn]; rw [← charFuncL_mul_eq_charNumN h1 h2, zpow_one]; ring
private lemma charNumN_case3_linear {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂)
    (hw₁₀ : faddeevJost V₁ 0 0 = 0) (hw₂₀ : faddeevJost V₂ 0 0 ≠ 0)
    (hα₂ : alpha2 a b (faddeevJostDeriv V₁ 0 0) (faddeevJost V₂ 0 0)
      (faddeevJostDeriv V₂ 0 0) = 0) : HasOrder (cn a b c d V₁ V₂) 1 := by
  set w₁ := fun ζ ↦ faddeevJost V₁ ζ 0; set w₁' := fun ζ ↦ faddeevJostDeriv V₁ ζ 0
  set w₂ := fun ζ ↦ faddeevJost V₂ ζ 0; set w₂' := fun ζ ↦ faddeevJostDeriv V₂ ζ 0
  have hw₁'₀ := (faddeevJost_not_both_zero hV₁ (by simp)).resolve_left (not_not.mpr hw₁₀)
  obtain ⟨hb, hC_ne⟩ := faddeevCase3_coeff_ne_zero hdet hw₁'₀ hw₂₀
    (faddeevJostDeriv_zero_im hV₁ le_rfl) (faddeevJost_zero_im hV₂ le_rfl) hα₂
  refine ⟨I * ((b : ℂ) * w₁' 0 / w₂ 0 + w₂ 0 / ((b : ℂ) * w₁' 0)), hC_ne, ?_⟩
  have hab : (a : ℂ) * w₂ 0 + (b : ℂ) * w₂' 0 = 0 := by
    rw [alpha2_def] at hα₂; exact (mul_eq_zero.mp (by linear_combination hα₂ :
      w₁' 0 * ((a : ℂ) * w₂ 0 + (b : ℂ) * w₂' 0) = 0)).resolve_left hw₁'₀
  have hbC : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb
  have hcd : (c : ℂ) * w₂ 0 + (d : ℂ) * w₂' 0 = w₂ 0 / (b : ℂ) := by
    have hdetC : (a : ℂ) * d - b * c = -1 := by exact_mod_cast hdet
    apply mul_left_cancel₀ hbC; rw [mul_div_cancel₀ _ hbC]
    linear_combination (d : ℂ) * hab - w₂ 0 * hdetC
  have ht1 := isLittleO_mul_tendsto
    (f := fun ζ ↦ (b : ℂ) / w₂ 0 * (w₂' ζ * w₂ 0 - w₂ ζ * w₂' 0)) (A := (b : ℂ) / w₂ 0 * I)
    (((faddeevJost_lowEnergy_master hV₂).const_mul_left ((b : ℂ) / w₂ 0)).congr'
      (ev_all fun _ ↦ by dsimp [w₂, w₂']; ring) EventuallyEq.rfl)
    (tendsto_ucp (continuousOn_faddeevJostDeriv hV₁ le_rfl))
  have ht2 := isLittleO_mul_tendsto (faddeevJost_zero_linear_lowEnergy hV₁ hw₁₀)
    ((tendsto_const_nhds (x := (c : ℂ)).mul (tendsto_ucp (continuousOn_faddeevJost hV₂ le_rfl))).add
      (tendsto_const_nhds (x := (d : ℂ)).mul
        (tendsto_ucp (continuousOn_faddeevJostDeriv hV₂ le_rfl))))
  refine (ht1.sub ht2).congr' (ev_all fun ζ ↦ ?_) (ev_all fun _ ↦ by simp); dsimp only
  have hrew : (a : ℂ) * w₂ ζ + (b : ℂ) * w₂' ζ =
      (b : ℂ) / w₂ 0 * (w₂' ζ * w₂ 0 - w₂ ζ * w₂' 0) := by
    apply mul_left_cancel₀ hw₂₀
    rw [show w₂ 0 * ((b : ℂ) / w₂ 0 * (w₂' ζ * w₂ 0 - w₂ ζ * w₂' 0)) = (b : ℂ) * (w₂' ζ * w₂ 0 -
      w₂ ζ * w₂' 0) by rw [← mul_assoc, mul_div_left_comm, div_self hw₂₀, mul_one]]
    linear_combination w₂ ζ * hab
  have hC_eq : (b : ℂ) / w₂ 0 * I * w₁' 0 - -I / w₁' 0 * ((c : ℂ) * w₂ 0 + (d : ℂ) * w₂' 0) =
      I * ((b : ℂ) * w₁' 0 / w₂ 0 + w₂ 0 / ((b : ℂ) * w₁' 0)) := by
    rw [hcd]; field_simp [hbC, hw₁'₀, hw₂₀]; ring
  dsimp only [cn]; rw [charNumN_def, zpow_one, ← hC_eq]; linear_combination -w₁' ζ * hrew
private lemma charNumN_case5_linear {a c d : ℝ} (hdet : a * d - 0 * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂)
    (hw₁₀ : faddeevJost V₁ 0 0 = 0) (hw₂₀ : faddeevJost V₂ 0 0 = 0) :
    HasOrder (cn a 0 c d V₁ V₂) 1 := by
  set w₁ := fun ζ ↦ faddeevJost V₁ ζ 0; set w₁' := fun ζ ↦ faddeevJostDeriv V₁ ζ 0
  set w₂ := fun ζ ↦ faddeevJost V₂ ζ 0; set w₂' := fun ζ ↦ faddeevJostDeriv V₂ ζ 0
  have hw₁'₀ := (faddeevJost_not_both_zero hV₁ (by simp)).resolve_left (not_not.mpr hw₁₀)
  have hw₂'₀ := (faddeevJost_not_both_zero hV₂ (by simp)).resolve_left (not_not.mpr hw₂₀)
  refine ⟨alpha4 a d (w₁' 0) (w₂' 0) (-I / w₁' 0) (-I / w₂' 0), faddeevAlpha4_ne_zero hdet hw₁'₀
    hw₂'₀ (faddeevJostDeriv_zero_im hV₁ le_rfl) (faddeevJostDeriv_zero_im hV₂ le_rfl), ?_⟩
  have ht1 := isLittleO_mul_tendsto (faddeevJost_zero_linear_lowEnergy hV₂ hw₂₀)
    (tendsto_const_nhds (x := (a : ℂ)).mul (tendsto_ucp (continuousOn_faddeevJostDeriv hV₁ le_rfl)))
  have ht2 := isLittleO_mul_tendsto (faddeevJost_zero_linear_lowEnergy hV₁ hw₁₀)
    (tendsto_const_nhds (x := (d : ℂ)).mul (tendsto_ucp (continuousOn_faddeevJostDeriv hV₂ le_rfl)))
  have hw₂_t := tendsto_ucp (continuousOn_faddeevJost hV₂ le_rfl)
  have ht3 : (fun ζ ↦ (c : ℂ) * w₁ ζ * w₂ ζ) =o[F₀] (fun ζ ↦ ζ) :=
    (((isBigO_of_linear (faddeevJost_zero_linear_lowEnergy hV₁ hw₁₀)).mul_isLittleO
      ((isLittleO_one_iff ℂ).mpr (by rwa [hw₂₀] at hw₂_t))).const_mul_left (c : ℂ)).congr'
      (ev_all fun _ ↦ by ring) (ev_all fun _ ↦ by simp)
  exact ((ht1.sub ht2).sub ht3).congr' (ev_all fun _ ↦ by
    dsimp only [cn]; rw [charNumN_def, alpha4_def, zpow_one]; simp only [ofReal_zero, zero_mul]
    ring) (ev_all fun _ ↦ by simp)
/-- Low-energy asymptotics of the perturbation determinant: for any real
Faddeev potentials `V₁, V₂` and any point-interaction parameters with `a d - b c = -1`, the
perturbation determinant `D(\zeta^2)` satisfies `D(\zeta^2) = C_0 \zeta^{X - P} (1 + o(1))`
(`C_0 \neq 0`) as `\zeta \to 0` in `upperClosedPunct`. -/
theorem faddeevPerturbationDet_low_energy_asymp {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) :
    ∃ C₀ : ℂ, C₀ ≠ 0 ∧ (fun ζ ↦ faddeevPerturbationDet a b c d V₁ V₂ ζ -
          C₀ * ζ ^ (faddeevZeroOrder a b c d V₁ V₂ - faddeevPoleOrder a b c d))
        =o[𝓝[upperClosedPunct] (0 : ℂ)]
        (fun ζ ↦ ζ ^ (faddeevZeroOrder a b c d V₁ V₂ - faddeevPoleOrder a b c d)) := by
  obtain ⟨C_den, hC_den, hden⟩ := freeDenom_lowE hdet
  set w₁ := fun ζ ↦ faddeevJost V₁ ζ 0; set w₁' := fun ζ ↦ faddeevJostDeriv V₁ ζ 0
  set w₂ := fun ζ ↦ faddeevJost V₂ ζ 0; set w₂' := fun ζ ↦ faddeevJostDeriv V₂ ζ 0
  set N := cn a b c d V₁ V₂; set X := faddeevZeroOrder a b c d V₁ V₂
  suffices hnum : HasOrder N X by
    obtain ⟨C_num, hC_num, hN_o⟩ := hnum
    exact ⟨C_num / C_den, div_ne_zero hC_num hC_den, (isLittleO_div_ucp hC_den hN_o hden).congr'
      (ev_all fun _ ↦ by dsimp only; rw [faddeevPerturbationDet_def]) EventuallyEq.rfl⟩
  have hzero_case : N 0 ≠ 0 → X = 0 → HasOrder N X := fun hN0 hX ↦ by
    refine ⟨N 0, hN0, ?_⟩; rw [hX]
    let c₁ := continuousOn_faddeevJost hV₁ le_rfl; let c₂ := continuousOn_faddeevJost hV₂ le_rfl
    let c₁' := continuousOn_faddeevJostDeriv hV₁ le_rfl
    let c₂' := continuousOn_faddeevJostDeriv hV₂ le_rfl
    have hN_t : Tendsto N F₀ (𝓝 (N 0)) := tendsto_ucp (by
      rw [show N = fun ζ ↦ (a : ℂ) * w₁' ζ * w₂ ζ - (d : ℂ) * w₁ ζ * w₂' ζ +
        (b : ℂ) * w₁' ζ * w₂' ζ - (c : ℂ) * w₁ ζ * w₂ ζ from funext fun _ ↦ charNumN_def ..]
      exact (((continuousOn_const.mul c₁').mul c₂).sub ((continuousOn_const.mul c₁).mul c₂')).add
        ((continuousOn_const.mul c₁').mul c₂') |>.sub ((continuousOn_const.mul c₁).mul c₂))
    have hsub := hN_t.sub (tendsto_const_nhds (x := N 0)); rw [sub_self] at hsub
    exact ((isLittleO_one_iff ℂ).mpr hsub).congr' (ev_all fun _ ↦ by simp) (ev_all fun _ ↦ by simp)
  by_cases hw₁₀ : w₁ 0 ≠ 0 <;> by_cases hw₂₀ : w₂ 0 ≠ 0
  · by_cases hL0 : charFuncL a b c d (w₁ 0) (w₁' 0) (w₂ 0) (w₂' 0) ≠ 0
    · exact hzero_case (by dsimp [N, cn]; rw [← charFuncL_mul_eq_charNumN hw₁₀ hw₂₀]
                           exact mul_ne_zero (mul_ne_zero hL0 hw₁₀) hw₂₀)
        (by dsimp only [X]; rw [faddeevZeroOrder_def]; simp [w₁, w₁', w₂, w₂', hw₁₀, hw₂₀, hL0])
    · push Not at hL0
      have hα₁ := faddeevCorrectedAlpha1_ne_zero hdet hw₁₀ hw₂₀ (faddeevJost_zero_im hV₁ le_rfl)
        (faddeevJostDeriv_zero_im hV₁ le_rfl) (faddeevJost_zero_im hV₂ le_rfl)
        (faddeevJostDeriv_zero_im hV₂ le_rfl) hL0
      rw [show X = 1 by simp [X, faddeevZeroOrder_def, w₁, w₁', w₂, w₂', hw₁₀, hw₂₀, hL0, hα₁]]
      exact charNumN_case2_linear hdet hV₁ hV₂ hw₁₀ hw₂₀ hL0
  · push Not at hw₂₀
    by_cases hα₃ : alpha3 b d (w₁ 0) (w₁' 0) (w₂' 0) ≠ 0
    · exact hzero_case (by rwa [show N 0 = alpha3 b d (w₁ 0) (w₁' 0) (w₂' 0) by
          dsimp [N, cn, w₁, w₁', w₂, w₂'] at hw₂₀ ⊢; rw [charNumN_def, alpha3_def, hw₂₀]; ring])
        (by dsimp only [X]; rw [faddeevZeroOrder_def]; simp [w₁, w₁', w₂, w₂', hw₁₀, hw₂₀, hα₃])
    · push Not at hα₃
      rw [show X = 1 by simp [X, faddeevZeroOrder_def, w₁, w₁', w₂, w₂', hw₁₀, hw₂₀, hα₃]]
      obtain ⟨C, hC, hsym⟩ := charNumN_case3_linear (a := -d) (b := b) (c := c) (d := -a)
        (by linarith) hV₂ hV₁ hw₂₀ hw₁₀
        (by rw [alpha2_def]; rw [alpha3_def] at hα₃; push_cast; linear_combination hα₃)
      exact ⟨C, hC, hsym.congr' (ev_all fun _ ↦ by
        dsimp [N, cn]; rw [charNumN_def, charNumN_def]; push_cast; ring) EventuallyEq.rfl⟩
  · push Not at hw₁₀
    by_cases hα₂ : alpha2 a b (w₁' 0) (w₂ 0) (w₂' 0) ≠ 0
    · exact hzero_case (by rwa [show N 0 = alpha2 a b (w₁' 0) (w₂ 0) (w₂' 0) by
          dsimp [N, cn, w₁, w₁', w₂, w₂'] at hw₁₀ ⊢; rw [charNumN_def, alpha2_def, hw₁₀]; ring])
        (by dsimp only [X]; rw [faddeevZeroOrder_def]; simp [w₁, w₁', w₂, w₂', hw₁₀, hw₂₀, hα₂])
    · push Not at hα₂
      rw [show X = 1 by simp [X, faddeevZeroOrder_def, w₁, w₁', w₂, w₂', hw₁₀, hw₂₀, hα₂]]
      exact charNumN_case3_linear hdet hV₁ hV₂ hw₁₀ hw₂₀ hα₂
  · push Not at hw₁₀ hw₂₀
    have hw₁'₀ := (faddeevJost_not_both_zero hV₁ (by simp)).resolve_left (not_not.mpr hw₁₀)
    have hw₂'₀ := (faddeevJost_not_both_zero hV₂ (by simp)).resolve_left (not_not.mpr hw₂₀)
    by_cases hb : b ≠ 0
    · exact hzero_case (by
        dsimp [N, cn, w₁, w₂] at hw₁₀ hw₂₀ ⊢; rw [charNumN_def, hw₁₀, hw₂₀]
        simpa using mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hb) hw₁'₀) hw₂'₀)
        (by dsimp only [X]; rw [faddeevZeroOrder_def]; simp [w₁, w₂, hw₁₀, hw₂₀, hb])
    · push Not at hb; subst hb
      have hα₄ := faddeevAlpha4_ne_zero hdet hw₁'₀ hw₂'₀ (faddeevJostDeriv_zero_im hV₁ le_rfl)
        (faddeevJostDeriv_zero_im hV₂ le_rfl)
      rw [show X = 1 by dsimp only [X]; rw [faddeevZeroOrder_def]; simp [w₁, w₂, hw₁₀, hw₂₀, hα₄]]
      exact charNumN_case5_linear hdet hV₁ hV₂ hw₁₀ hw₂₀
end LowEnergyHelpers
/-- Uniform high-energy decay `\|\theta(0, \zeta) - 1\| \le C / \|\zeta\|` on `upperClosed`. -/
theorem faddeevJost_zero_high_energy_bound {V : ℝ → ℝ} (hV : IsFaddeevPotential V) :
    ∃ C : ℝ, ∀ ζ : ℂ, 0 ≤ ζ.im → ζ ≠ 0 → ‖faddeevJost V ζ 0 - 1‖ ≤ C / ‖ζ‖ := by
  refine ⟨Real.exp (fMom V 0) * fTail V 0, fun ζ hζ hne ↦ ?_⟩
  rw [show faddeevJost V ζ 0 - 1 = ∫ t in Ioi (0 : ℝ), fKer ζ t * (V t : ℂ) * nj V ζ t by
    have hv := nj_volterra hV hζ le_rfl; simp only [sub_zero] at hv
    dsimp [faddeevJost]; simp only [mul_zero, exp_zero, one_mul]; linear_combination hv]
  have hint := int_fKer_mul hV hζ le_rfl (cont_nj_x hV hζ) (fun _ ht ↦ norm_nj_le hV hζ ht)
  simp only [sub_zero] at hint; set M : ℝ := Real.exp (fMom V 0)
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hint.norm
    ((int_abs_V hV).const_mul (M / ‖ζ‖)) measurableSet_Ioi fun t ht ↦ ?_).trans_eq
      (by rw [integral_const_mul]; dsimp [fTail]; ring))
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_right (norm_fKer_le_inv hζ hne ht.le) (abs_nonneg (V t))
  have h2 := mul_le_mul h1 (norm_nj_le hV hζ ht.le) (norm_nonneg _) (by positivity)
  linarith [show 1 / ‖ζ‖ * |V t| * M = M / ‖ζ‖ * |V t| by ring]
/-- Uniform high-energy limit `D(\zeta^2) \to 1` as `\|\zeta\| \to \infty` in `upperClosed`. -/
theorem faddeevPerturbationDet_tendsto_one_atTop {a b c d : ℝ} (hdet : a * d - b * c = -1)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : IsFaddeevPotential V₁) (hV₂ : IsFaddeevPotential V₂) :
    Tendsto (fun ζ ↦ faddeevPerturbationDet a b c d V₁ V₂ ζ)
      (comap (fun z : ℂ ↦ ‖z‖) atTop ⊓ 𝓟 upperClosed) (𝓝 1) := by
  let F : Filter ℂ := comap (fun z : ℂ ↦ ‖z‖) atTop ⊓ 𝓟 upperClosed
  let cT (z : ℂ) : Tendsto (fun _ : ℂ ↦ z) F (𝓝 z) := tendsto_const_nhds
  have hnorm_top : Tendsto (fun z : ℂ ↦ ‖z‖) F atTop := tendsto_comap.mono_left inf_le_left
  have hmem_uc : ∀ᶠ ζ in F, 0 ≤ ζ.im := mem_inf_of_right (mem_principal_self upperClosed)
  have hne0 : ∀ᶠ ζ in F, ζ ≠ 0 := hnorm_top.eventually_gt_atTop (0 : ℝ) |>.mono fun _ h ↦
    norm_pos_iff.mp h
  have hinv : Tendsto (fun ζ : ℂ ↦ (1 : ℂ) / ζ) F (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    ((tendsto_inv_atTop_zero.comp hnorm_top).congr fun _ ↦ by simp [one_div])
  have sq_zero : ∀ {f : ℂ → ℂ} (C : ℝ), (∀ᶠ ζ in F, ‖f ζ‖ ≤ C / ‖ζ‖) → Tendsto f F (𝓝 0) :=
    fun C hbd ↦ tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (g := fun ζ ↦ C / ‖ζ‖)
      (ev_all fun _ ↦ norm_nonneg _) hbd
      (by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hnorm_top).const_mul C))
  have hw_lim : ∀ {V : ℝ → ℝ}, IsFaddeevPotential V → Tendsto (fun ζ ↦ faddeevJost V ζ 0) F (𝓝 1) :=
    fun hV ↦ by
      obtain ⟨C, hC⟩ := faddeevJost_zero_high_energy_bound hV
      exact tendsto_sub_nhds_zero_iff.mp (sq_zero C (by
        filter_upwards [hmem_uc, hne0] with ζ hζ h0; exact hC ζ hζ h0))
  have hq_lim : ∀ {V : ℝ → ℝ}, IsFaddeevPotential V →
      Tendsto (fun ζ ↦ faddeevJostDeriv V ζ 0 / ζ) F (𝓝 I) := fun {V} hV ↦ by
    have hmd := sq_zero (f := fun ζ ↦ njDeriv V ζ 0 / ζ) (Real.exp (fMom V 0) * fTail V 0) (by
      filter_upwards [hmem_uc, hne0] with ζ hζ _; rw [norm_div]
      exact div_le_div_of_nonneg_right (norm_njDeriv_le hV hζ le_rfl) (norm_nonneg _))
    exact (by simpa using hmd.add ((cT I).mul (hw_lim hV)) :
      Tendsto (fun ζ ↦ njDeriv V ζ 0 / ζ + I * faddeevJost V ζ 0) F (𝓝 I)).congr'
      (hne0.mono fun _ h0 ↦ by
        dsimp [faddeevJostDeriv]; simp only [mul_zero, exp_zero, one_mul]; field_simp [h0])
  have hw₁ := hw_lim hV₁; have hw₂ := hw_lim hV₂; have hq₁ := hq_lim hV₁; have hq₂ := hq_lim hV₂
  have finish : ∀ {k : ℕ} {L : ℂ}, L ≠ 0 →
      Tendsto (fun ζ ↦ charNumN a b c d (faddeevJost V₁ ζ 0) (faddeevJostDeriv V₁ ζ 0)
        (faddeevJost V₂ ζ 0) (faddeevJostDeriv V₂ ζ 0) / ζ ^ k) F (𝓝 L) →
      Tendsto (fun ζ ↦ freeDenom a b c d ζ / ζ ^ k) F (𝓝 L) →
      Tendsto (fun ζ ↦ faddeevPerturbationDet a b c d V₁ V₂ ζ) F (𝓝 1) := fun {k L} hL hn hd ↦ by
    have hdiv := hn.div hd hL; rw [div_self hL] at hdiv
    exact hdiv.congr' (hne0.mono fun _ h0 ↦ by
      dsimp only [Pi.div_apply]
      rw [faddeevPerturbationDet_def, div_div_div_cancel_right₀ (pow_ne_zero k h0)])
  by_cases hb : b ≠ 0
  · have hinv2 : Tendsto (fun ζ : ℂ ↦ (1 : ℂ) / ζ ^ 2) F (𝓝 0) := by
      simpa [div_pow, one_pow] using hinv.pow 2
    refine finish (k := 2) (L := -(b : ℂ)) (neg_ne_zero.mpr (ofReal_ne_zero.mpr hb)) ?_ ?_
    · have ht := (((((cT a).mul hq₁).mul hw₂).sub (((cT d).mul hw₁).mul hq₂)).mul hinv).add
        (((cT b).mul hq₁).mul hq₂) |>.sub ((((cT c).mul hw₁).mul hw₂).mul hinv2)
      rw [show ((a : ℂ) * I * 1 - (d : ℂ) * 1 * I) * 0 + (b : ℂ) * I * I - (c : ℂ) * 1 * 1 * 0 =
        -(b : ℂ) by linear_combination (b : ℂ) * I_sq] at ht
      exact ht.congr' (hne0.mono fun _ h0 ↦ by dsimp only; rw [charNumN_def]; field_simp [h0])
    · have ht := (((cT (((a : ℂ) - d) * I)).mul hinv).sub (cT b)).sub ((cT c).mul hinv2)
      simp only [mul_zero, zero_sub, sub_zero] at ht
      exact ht.congr' (hne0.mono fun _ h0 ↦ by dsimp only; rw [freeDenom_def]; field_simp; ring)
  · push Not at hb
    have had : a - d ≠ 0 := fun h ↦ by
      have heq : a = d := sub_eq_zero.mp h; rw [hb, heq] at hdet; nlinarith [sq_nonneg d]
    refine finish (k := 1) (L := ((a : ℂ) - d) * I) (mul_ne_zero (by exact_mod_cast had) I_ne_zero)
      ?_ ?_
    · have ht := ((((cT a).mul hq₁).mul hw₂).sub (((cT d).mul hw₁).mul hq₂)).sub
        ((((cT c).mul hw₁).mul hw₂).mul hinv)
      rw [show (a : ℂ) * I * 1 - (d : ℂ) * 1 * I - (c : ℂ) * 1 * 1 * 0 = ((a : ℂ) - d) * I by ring]
        at ht
      exact ht.congr' (hne0.mono fun _ h0 ↦ by
        dsimp only; rw [charNumN_def, hb, pow_one]; simp only [ofReal_zero, zero_mul, add_zero]
        field_simp [h0])
    · have ht := (cT (((a : ℂ) - d) * I)).sub ((cT c).mul hinv)
      simp only [mul_zero, sub_zero] at ht
      exact ht.congr' (hne0.mono fun _ h0 ↦ by
        dsimp only; rw [freeDenom_def, hb, pow_one]; simp only [ofReal_zero, zero_mul, zero_add]
        field_simp [h0])

/-! ### Exact Agreement Between `halfLineJost` and `faddeevJost` for `\zeta \neq 0` -/

private lemma jostReducedTerm_eq_njTerm (V : ℝ → ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    ∀ n : ℕ, ∀ x : ℝ, jostReducedTerm V ζ n x = njTerm V ζ n x
  | 0, _ => by rw [jostReducedTerm_zero]; rfl
  | n + 1, x => by
    rw [jostReducedTerm_succ]; dsimp [njTerm]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [fKer_eq_div hζ (t - x), jostReducedTerm_eq_njTerm V hζ n t]
    simp only [Complex.ofReal_sub]

/-- For every `\zeta \neq 0`, the `L^1` Volterra/Neumann Jost solution `halfLineJost V \zeta x`
coincides identically with the Faddeev Volterra/Neumann Jost solution `faddeevJost V \zeta x`. -/
theorem halfLineJost_eq_faddeevJost (V : ℝ → ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) (x : ℝ) :
    halfLineJost V ζ x = faddeevJost V ζ x := by
  rw [halfLineJost_def, jostReduced_def, faddeevJost]
  dsimp [nj]
  congr 1
  exact tsum_congr fun n ↦ jostReducedTerm_eq_njTerm V hζ n x

/-- For every `\zeta \neq 0`, `halfLineJostDeriv V \zeta x` coincides identically with
`faddeevJostDeriv V \zeta x`. -/
theorem halfLineJostDeriv_eq_faddeevJostDeriv (V : ℝ → ℝ) {ζ : ℂ} (hζ : ζ ≠ 0) (x : ℝ) :
    halfLineJostDeriv V ζ x = faddeevJostDeriv V ζ x := by
  rw [halfLineJostDeriv_def, faddeevJostDeriv, halfLineJost_eq_faddeevJost V hζ x]
  dsimp [njDeriv]
  have hnj : ∀ t : ℝ, jostReduced V ζ t = nj V ζ t := fun t ↦ by
    rw [jostReduced_def]; dsimp [nj]
    exact tsum_congr fun n ↦ jostReducedTerm_eq_njTerm V hζ n t
  have hint :
      (∫ t in Ioi x, exp (2 * I * ζ * ((t : ℂ) - x)) * (V t : ℂ) * jostReduced V ζ t) =
        ∫ t in Ioi x, exp (2 * I * ζ * ((t - x : ℝ) : ℂ)) * (V t : ℂ) * nj V ζ t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [hnj t, Complex.ofReal_sub]
  rw [hint, mul_neg]
  ring

end Papers.arxiv_2301_11388
