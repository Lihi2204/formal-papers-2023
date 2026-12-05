module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishwam Khapre, Kang Lyu, Andrew Yu, "Sharp
   bound for embedded eigenvalues of Dirac operators with decaying potentials",
   arXiv:2312.15866, https://arxiv.org/abs/2312.15866. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2312_15866.DiracODE
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Prüfer Transformation, $L^2$ Characterization, and Radius Bounds

Formalizes Section 2's Prüfer polar transformation, the $L^2$ eigenvalue characterization
(Proposition 2.1), the differential equations `(r)`–`(ctp)` for Prüfer variables, the integral
radius lower bound for Carathéodory Dirac solutions, and global existence/uniqueness for the
Prüfer angle ODE.

## Main declarations

- `Papers.«arxiv-2312.15866».memLp_pair_iff_memLp_radius`: Equivalence between $(u, v) \in L^2
  \oplus L^2$ and $R \in L^2$ for Prüfer variables $(R, \theta)$ of a Dirac solution.
- `Papers.«arxiv-2312.15866».proposition_2_1`: Equivalence between $\lambda$ being an eigenvalue
  of $L_{p,q}$ under boundary condition $\phi_0$ and $R \in L^2(0, \infty)$.
- `Papers.«arxiv-2312.15866».prufer_hasDerivAt_dirac`: Equivalence between the Prüfer radial and
  angular equations `(r)`–`(t)` and the Dirac eigenvalue equation.
- `Papers.«arxiv-2312.15866».prufer_polar_potential_eq`: Polar potential identities `(crp)` and
  `(ctp)` when $q = V\cos\varphi$, $p = V\sin\varphi$.
- `Papers.«arxiv-2312.15866».diracSol_eq_zero_of_init_zero`: Uniqueness of Carathéodory Dirac
  solutions from initial data at $0$.
- `Papers.«arxiv-2312.15866».diracSol_radius_pos` and
  `Papers.«arxiv-2312.15866».diracSol_log_radius_ge_neg_integral`: Strict positivity of
  $R = \sqrt{u^2 + v^2}$ and the logarithmic lower bound for Carathéodory Dirac solutions.
- `Papers.«arxiv-2312.15866».existsUnique_pruferAngle_at` and
  `Papers.«arxiv-2312.15866».pruferVars_of_classicalDiracSol_with_angle`: Global Prüfer polar
  coordinates for classical Dirac solutions.

## Source correspondence

- Proposition `prop1` (`\label{prop1}`) and equations `(r)`, `(t)`, `(crp)`, `(ctp)` in
  Section 2 of `arXiv:2312.15866`.
-/

public section

namespace Papers.arxiv_2312_15866

open MeasureTheory Set Filter
open scoped Topology

/-- For any Carathéodory Dirac solution $(u, v)$ with Prüfer variables $(R, \theta)$,
$(u, v) \in L^2(0, \infty) \oplus L^2(0, \infty)$ if and only if $R \in L^2(0, \infty)$. -/
theorem memLp_pair_iff_memLp_radius {p q : ℝ → ℝ} {lam : ℝ} {u v R θ : ℝ → ℝ}
    (hsol : IsDiracSol p q lam u v) (hprufer : IsPruferVars u v R θ) :
    (MemLp u 2 (volume.restrict (Ioi 0)) ∧ MemLp v 2 (volume.restrict (Ioi 0))) ↔
      MemLp R 2 (volume.restrict (Ioi 0)) := by
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Ioi 0)) :=
    (hsol.continuousOn_fst.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Ioi 0)) :=
    (hsol.continuousOn_snd.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hsqrt_meas : AEStronglyMeasurable (fun x ↦ Real.sqrt (u x ^ 2 + v x ^ 2))
      (volume.restrict (Ioi 0)) :=
    ((((hsol.continuousOn_fst.mono Ioi_subset_Ici_self).pow 2).add
      ((hsol.continuousOn_snd.mono Ioi_subset_Ici_self).pow 2)).sqrt).aestronglyMeasurable
      measurableSet_Ioi
  have hae : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 < x :=
    ae_restrict_mem measurableSet_Ioi
  have hR_meas : AEStronglyMeasurable R (volume.restrict (Ioi 0)) := by
    refine hsqrt_meas.congr ?_
    filter_upwards [hae] with x hx
    rw [hprufer.sq_add_sq hx, Real.sqrt_sq (le_of_lt (hprufer.pos hx))]
  constructor
  · rintro ⟨hu, hv⟩
    refine (hu.norm.add hv.norm).of_le hR_meas ?_
    filter_upwards [hae] with x hx
    have hR_pos : 0 < R x := hprufer.pos hx
    have hsq : R x ^ 2 = u x ^ 2 + v x ^ 2 := (hprufer.sq_add_sq hx).symm
    have hle : R x ≤ |u x| + |v x| := by
      nlinarith [sq_nonneg (|u x| + |v x| - R x), sq_abs (u x), sq_abs (v x),
        abs_nonneg (u x), abs_nonneg (v x)]
    simp only [Pi.add_apply, Real.norm_of_nonneg (le_of_lt hR_pos), Real.norm_eq_abs]
    exact hle.trans (le_abs_self _)
  · intro hR
    refine ⟨hR.of_le hu_meas ?_, hR.of_le hv_meas ?_⟩
    · filter_upwards [hae] with x hx
      have hR_pos : 0 < R x := hprufer.pos hx
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (le_of_lt hR_pos), hprufer.cos_eq hx, abs_mul,
        abs_of_pos hR_pos]
      exact mul_le_of_le_one_right (le_of_lt hR_pos) (Real.abs_cos_le_one _)
    · filter_upwards [hae] with x hx
      have hR_pos : 0 < R x := hprufer.pos hx
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (le_of_lt hR_pos), hprufer.sin_eq hx, abs_mul,
        abs_of_pos hR_pos]
      exact mul_le_of_le_one_right (le_of_lt hR_pos) (Real.abs_sin_le_one _)

/-- **Prüfer differential equations `(r)` and `(t)`**: If $u(t) = R(t)\cos\theta(t)$ and
$v(t) = R(t)\sin\theta(t)$ satisfy $R'/R = -q\cos 2\theta - p\sin 2\theta$ and
$\theta' = -\lambda + q\sin 2\theta - p\cos 2\theta$ at `x`, then $(u, v)$ solves the Dirac
eigenvalue system $L_{p,q}(u, v)^T = \lambda (u, v)^T$ at `x`. -/
theorem prufer_hasDerivAt_dirac {p q R θ : ℝ → ℝ} {lam R' θ' x : ℝ}
    (hR : HasDerivAt R R' x) (hθ : HasDerivAt θ θ' x)
    (hR_eq : R' = (-q x * Real.cos (2 * θ x) - p x * Real.sin (2 * θ x)) * R x)
    (hθ_eq : θ' = -lam + q x * Real.sin (2 * θ x) - p x * Real.cos (2 * θ x)) :
    HasDerivAt (fun t ↦ R t * Real.cos (θ t))
      ((lam - p x) * (R x * Real.sin (θ x)) - q x * (R x * Real.cos (θ x))) x ∧
    HasDerivAt (fun t ↦ R t * Real.sin (θ t))
      (-(lam + p x) * (R x * Real.cos (θ x)) + q x * (R x * Real.sin (θ x))) x := by
  have hcos : HasDerivAt (fun t ↦ Real.cos (θ t)) (-Real.sin (θ x) * θ') x :=
    (Real.hasDerivAt_cos (θ x)).comp x hθ
  have hsin : HasDerivAt (fun t ↦ Real.sin (θ t)) (Real.cos (θ x) * θ') x :=
    (Real.hasDerivAt_sin (θ x)).comp x hθ
  have hu := hR.mul hcos
  have hv := hR.mul hsin
  have hcos2 : Real.cos (2 * θ x) = Real.cos (θ x) ^ 2 - Real.sin (θ x) ^ 2 :=
    Real.cos_two_mul' (θ x)
  have hsin2 : Real.sin (2 * θ x) = 2 * Real.sin (θ x) * Real.cos (θ x) :=
    Real.sin_two_mul (θ x)
  have hpyth : Real.cos (θ x) ^ 2 + Real.sin (θ x) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ x)
  refine ⟨?_, ?_⟩
  · convert hu using 1
    rw [hR_eq, hθ_eq, hcos2, hsin2]
    linear_combination (p x * R x * Real.sin (θ x) + q x * R x * Real.cos (θ x)) * hpyth
  · convert hv using 1
    rw [hR_eq, hθ_eq, hcos2, hsin2]
    linear_combination (p x * R x * Real.cos (θ x) - q x * R x * Real.sin (θ x)) * hpyth

/-- **Polar potential identities `(crp)` and `(ctp)`**: When $q(x) = V(x)\cos\varphi(x)$ and
$p(x) = V(x)\sin\varphi(x)$, the radial and angular Prüfer coupling terms simplify to
$-V(x)\cos(2\theta(x) - \varphi(x))$ and $V(x)\sin(2\theta(x) - \varphi(x))$. -/
theorem prufer_polar_potential_eq (V φ θ : ℝ) :
    -(V * Real.cos φ) * Real.cos (2 * θ) - (V * Real.sin φ) * Real.sin (2 * θ) =
      -V * Real.cos (2 * θ - φ) ∧
    (V * Real.cos φ) * Real.sin (2 * θ) - (V * Real.sin φ) * Real.cos (2 * θ) =
      V * Real.sin (2 * θ - φ) := by
  rw [Real.cos_sub, Real.sin_sub]
  constructor <;> ring

/-- A classical $C^1$ Dirac solution with continuous potentials is a Carathéodory integral
solution. -/
theorem IsClassicalDiracSol.isDiracSol {p q : ℝ → ℝ} {lam : ℝ} {u v : ℝ → ℝ}
    (hsol : IsClassicalDiracSol p q lam u v)
    (hp : ContinuousOn p (Ici 0)) (hq : ContinuousOn q (Ici 0)) :
    IsDiracSol p q lam u v := by
  have hu_cont : ContinuousOn u (Ici 0) :=
    fun x hx ↦ (hsol.hasDerivAt_fst hx).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v (Ici 0) :=
    fun x hx ↦ (hsol.hasDerivAt_snd hx).continuousAt.continuousWithinAt
  rw [isDiracSol_iff]
  refine ⟨hu_cont, hv_cont, fun x hx ↦ ?_⟩
  have hsub : uIcc (0 : ℝ) x ⊆ Ici 0 := by
    rw [uIcc_of_le hx]
    exact Icc_subset_Ici_self
  have hf_cont : ContinuousOn (fun t ↦ (lam - p t) * v t - q t * u t) (uIcc 0 x) :=
    (((continuousOn_const.sub (hp.mono hsub)).mul (hv_cont.mono hsub)).sub
      ((hq.mono hsub).mul (hu_cont.mono hsub)))
  have hg_cont : ContinuousOn (fun t ↦ -(lam + p t) * u t + q t * v t) (uIcc 0 x) :=
    ((((continuousOn_const.add (hp.mono hsub)).neg).mul (hu_cont.mono hsub)).add
      ((hq.mono hsub).mul (hv_cont.mono hsub)))
  refine ⟨hf_cont.intervalIntegrable, hg_cont.intervalIntegrable, ?_, ?_⟩
  · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hsol.hasDerivAt_fst (hsub ht)) hf_cont.intervalIntegrable).symm
  · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hsol.hasDerivAt_snd (hsub ht)) hg_cont.intervalIntegrable).symm

/-- On any open subset of $(0, \infty)$ where $p$ and $q$ are continuous, a Carathéodory Dirac
solution is classically differentiable and satisfies the pointwise Dirac eigenvalue system. -/
theorem IsDiracSol.hasDerivAt_of_continuousOn {p q : ℝ → ℝ} {lam : ℝ} {u v : ℝ → ℝ}
    (hsol : IsDiracSol p q lam u v) {s : Set ℝ} (hs_open : IsOpen s) (hs_pos : s ⊆ Ioi 0)
    (hp_cont : ContinuousOn p s) (hq_cont : ContinuousOn q s) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt u ((lam - p x) * v x - q x * u x) x ∧
    HasDerivAt v (-(lam + p x) * u x + q x * v x) x := by
  have hu_cont := hsol.continuousOn_fst
  have hv_cont := hsol.continuousOn_snd
  have hx0 : 0 < x := hs_pos hx
  have hs_Ici : s ⊆ Ici 0 := hs_pos.trans Ioi_subset_Ici_self
  have hf_cont : ContinuousOn (fun t ↦ (lam - p t) * v t - q t * u t) s :=
    ((continuousOn_const.sub hp_cont).mul (hv_cont.mono hs_Ici)).sub
      (hq_cont.mul (hu_cont.mono hs_Ici))
  have hg_cont : ContinuousOn (fun t ↦ -(lam + p t) * u t + q t * v t) s :=
    (((continuousOn_const.add hp_cont).neg).mul (hu_cont.mono hs_Ici)).add
      (hq_cont.mul (hv_cont.mono hs_Ici))
  have hs_nhds : s ∈ 𝓝 x := hs_open.mem_nhds hx
  have h1 : HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, ((lam - p t) * v t - q t * u t))
      ((lam - p x) * v x - q x * u x) x :=
    intervalIntegral.integral_hasDerivAt_right (hsol.intervalIntegrable_fst (le_of_lt hx0))
      (hf_cont.stronglyMeasurableAtFilter hs_open x hx)
      (hf_cont.continuousAt hs_nhds)
  have h2 : HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, (-(lam + p t) * u t + q t * v t))
      (-(lam + p x) * u x + q x * v x) x :=
    intervalIntegral.integral_hasDerivAt_right (hsol.intervalIntegrable_snd (le_of_lt hx0))
      (hg_cont.stronglyMeasurableAtFilter hs_open x hx)
      (hg_cont.continuousAt hs_nhds)
  have hev : Ioi (0 : ℝ) ∈ 𝓝 x := Ioi_mem_nhds hx0
  refine ⟨?_, ?_⟩
  · have hcongr :
        (fun y ↦ u 0 + ∫ t in (0 : ℝ)..y, ((lam - p t) * v t - q t * u t)) =ᶠ[𝓝 x] u := by
      filter_upwards [hev] with y hy
      linarith [hsol.integral_fst (le_of_lt hy)]
    exact (h1.const_add (u 0)).congr_of_eventuallyEq hcongr.symm
  · have hcongr :
        (fun y ↦ v 0 + ∫ t in (0 : ℝ)..y, (-(lam + p t) * u t + q t * v t)) =ᶠ[𝓝 x] v := by
      filter_upwards [hev] with y hy
      linarith [hsol.integral_snd (le_of_lt hy)]
    exact (h2.const_add (v 0)).congr_of_eventuallyEq hcongr.symm

private lemma diracSol_sq_sum_ac {p q : ℝ → ℝ} {lam : ℝ} {u v : ℝ → ℝ}
    (hsol : IsDiracSol p q lam u v) {b : ℝ} (hb : 0 ≤ b) :
    AbsolutelyContinuousOnInterval (fun t ↦ u t ^ 2 + v t ^ 2) 0 b ∧
    ∀ᵐ t, t ∈ uIoc (0 : ℝ) b →
      deriv (fun s ↦ u s ^ 2 + v s ^ 2) t =
        2 * (-q t * (u t ^ 2 - v t ^ 2) - p t * (2 * u t * v t)) := by
  set f := fun t ↦ (lam - p t) * v t - q t * u t
  set h := fun t ↦ -(lam + p t) * u t + q t * v t
  have hf_ii : IntervalIntegrable f volume 0 b := hsol.intervalIntegrable_fst hb
  have hg_ii : IntervalIntegrable h volume 0 b := hsol.intervalIntegrable_snd hb
  have hu_ac : AbsolutelyContinuousOnInterval u 0 b := by
    have hac := ((LipschitzWith.const (u 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hf_ii.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    refine hac.congr fun t ht ↦ ?_
    rw [uIcc_of_le hb] at ht
    have hteq : u t - u 0 = ∫ s in (0 : ℝ)..t, f s := hsol.integral_fst ht.1
    change u 0 + ∫ s in (0 : ℝ)..t, f s = u t
    linarith
  have hv_ac : AbsolutelyContinuousOnInterval v 0 b := by
    have hac := ((LipschitzWith.const (v 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hg_ii.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    refine hac.congr fun t ht ↦ ?_
    rw [uIcc_of_le hb] at ht
    have hteq : v t - v 0 = ∫ s in (0 : ℝ)..t, h s := hsol.integral_snd ht.1
    change v 0 + ∫ s in (0 : ℝ)..t, h s = v t
    linarith
  have hw_ac : AbsolutelyContinuousOnInterval (fun t ↦ u t ^ 2 + v t ^ 2) 0 b :=
    ((hu_ac.mul hu_ac).add (hv_ac.mul hv_ac)).congr (fun t _ ↦ by dsimp; ring)
  refine ⟨hw_ac, ?_⟩
  have hfu : ∀ᵐ t, t ∈ uIoc (0 : ℝ) b → deriv u t = f t := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hf_ii] with t ht hmem
    have hmem' : t ∈ uIcc (0 : ℝ) b := uIoc_subset_uIcc hmem
    have hd : HasDerivAt (fun x ↦ u 0 + ∫ s in (0 : ℝ)..x, f s) (f t) t :=
      (ht hmem' 0 left_mem_uIcc).const_add (u 0)
    have heq : (fun x ↦ u 0 + ∫ s in (0 : ℝ)..x, f s) =ᶠ[𝓝 t] u := by
      rw [uIoc_of_le hb] at hmem
      filter_upwards [Ioi_mem_nhds hmem.1] with x hx
      have hxeq : u x - u 0 = ∫ s in (0 : ℝ)..x, f s := hsol.integral_fst (le_of_lt hx)
      linarith
    exact (hd.congr_of_eventuallyEq heq.symm).deriv
  have hhv : ∀ᵐ t, t ∈ uIoc (0 : ℝ) b → deriv v t = h t := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hg_ii] with t ht hmem
    have hmem' : t ∈ uIcc (0 : ℝ) b := uIoc_subset_uIcc hmem
    have hd : HasDerivAt (fun x ↦ v 0 + ∫ s in (0 : ℝ)..x, h s) (h t) t :=
      (ht hmem' 0 left_mem_uIcc).const_add (v 0)
    have heq : (fun x ↦ v 0 + ∫ s in (0 : ℝ)..x, h s) =ᶠ[𝓝 t] v := by
      rw [uIoc_of_le hb] at hmem
      filter_upwards [Ioi_mem_nhds hmem.1] with x hx
      have hxeq : v x - v 0 = ∫ s in (0 : ℝ)..x, h s := hsol.integral_snd (le_of_lt hx)
      linarith
    exact (hd.congr_of_eventuallyEq heq.symm).deriv
  filter_upwards [hu_ac.ae_differentiableAt, hv_ac.ae_differentiableAt, hfu, hhv] with
    t hdu hdv hdu_eq hdv_eq hmem
  have hmem' : t ∈ uIcc (0 : ℝ) b := uIoc_subset_uIcc hmem
  have hdu' : HasDerivAt u (f t) t := hdu_eq hmem ▸ (hdu hmem').hasDerivAt
  have hdv' : HasDerivAt v (h t) t := hdv_eq hmem ▸ (hdv hmem').hasDerivAt
  have hsq : HasDerivAt (fun s ↦ u s ^ 2 + v s ^ 2) (2 * u t * f t + 2 * v t * h t) t := by
    convert (hdu'.pow 2).add (hdv'.pow 2) using 1
    ring
  rw [hsq.deriv]
  dsimp [f, h]
  ring

private lemma abs_sq_sub_and_two_mul_le (u v p q : ℝ) :
    |2 * (-q * (u ^ 2 - v ^ 2) - p * (2 * u * v))| ≤ 2 * (|p| + |q|) * (u ^ 2 + v ^ 2) := by
  set w := u ^ 2 + v ^ 2
  have hw : 0 ≤ w := by positivity
  have h1 : |u ^ 2 - v ^ 2| ≤ w := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]
  have h2 : |2 * u * v| ≤ w := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u - v), sq_nonneg (u + v)]
  calc
    |2 * (-q * (u ^ 2 - v ^ 2) - p * (2 * u * v))|
        = 2 * |-q * (u ^ 2 - v ^ 2) - p * (2 * u * v)| := by rw [abs_mul, abs_of_pos two_pos]
    _ ≤ 2 * (|-q * (u ^ 2 - v ^ 2)| + |p * (2 * u * v)|) := by
          gcongr; exact abs_sub _ _
    _ = 2 * (|q| * |u ^ 2 - v ^ 2| + |p| * |2 * u * v|) := by
          rw [abs_mul, abs_neg, abs_mul]
    _ ≤ 2 * (|q| * w + |p| * w) := by gcongr
    _ = 2 * (|p| + |q|) * w := by ring

private lemma diracSol_integratingFactor_ac {p q : ℝ → ℝ}
    (hp : LocallyIntegrableOn p (Ici 0) volume)
    (hq : LocallyIntegrableOn q (Ici 0) volume) {x : ℝ} (hx : 0 ≤ x) (c : ℝ) :
    IntervalIntegrable (fun t ↦ 2 * (|p t| + |q t|)) volume 0 x ∧
    AbsolutelyContinuousOnInterval
      (fun s ↦ Real.exp (c * ∫ t in (0 : ℝ)..s, 2 * (|p t| + |q t|))) 0 x ∧
    ∀ᵐ t, t ∈ uIoc (0 : ℝ) x →
      deriv (fun s ↦ Real.exp (c * ∫ r in (0 : ℝ)..s, 2 * (|p r| + |q r|))) t =
        c * (2 * (|p t| + |q t|)) *
          Real.exp (c * ∫ r in (0 : ℝ)..t, 2 * (|p r| + |q r|)) := by
  have hsub : uIcc (0 : ℝ) x ⊆ Ici 0 := by rw [uIcc_of_le hx]; exact Icc_subset_Ici_self
  have hp_i : IntervalIntegrable p volume 0 x :=
    ((hp.mono_set hsub).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hq_i : IntervalIntegrable q volume 0 x :=
    ((hq.mono_set hsub).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hm_int : IntervalIntegrable (fun t ↦ 2 * (|p t| + |q t|)) volume 0 x :=
    (hp_i.abs.add hq_i.abs).const_mul 2
  set M := fun s ↦ ∫ t in (0 : ℝ)..s, 2 * (|p t| + |q t|)
  have hM_ac : AbsolutelyContinuousOnInterval M 0 x :=
    hm_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hcM_ac : AbsolutelyContinuousOnInterval (fun s ↦ c * M s) 0 x := hM_ac.const_mul c
  have hM_bound : ∀ s ∈ uIcc (0 : ℝ) x, |c| * M s ≤ |c| * M x := by
    intro s hs
    rw [uIcc_of_le hx] at hs
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    exact intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
      (ae_of_all _ fun t ↦ by positivity) hm_int
  set B := |c| * M x
  have hE_lip : LipschitzOnWith (Real.toNNReal (Real.exp B)) Real.exp (Iic B) := by
    refine lipschitzOnWith_iff_norm_sub_le.mpr fun a ha b hb ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.coe_toNNReal _ (Real.exp_nonneg _)]
    have hbound : ∀ y ∈ Iic B, ‖deriv Real.exp y‖ ≤ Real.exp B := by
      intro y hy
      rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr hy
    exact Convex.norm_image_sub_le_of_norm_deriv_le (fun y _ ↦ Real.differentiableAt_exp)
      hbound (convex_Iic _) hb ha
  have hcM_le_B : ∀ s ∈ uIcc (0 : ℝ) x, c * M s ∈ Iic B := by
    intro s hs
    have hMs_nn : 0 ≤ M s := by
      rw [uIcc_of_le hx] at hs
      exact intervalIntegral.integral_nonneg hs.1 fun t _ ↦ by positivity
    calc
      c * M s ≤ |c * M s| := le_abs_self _
      _ = |c| * M s := by rw [abs_mul, abs_of_nonneg hMs_nn]
      _ ≤ B := hM_bound s hs
  refine ⟨hm_int, hE_lip.comp_absolutelyContinuousOnInterval hcM_le_B hcM_ac, ?_⟩
  filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hm_int] with t ht hmem
  have hdM : HasDerivAt M (2 * (|p t| + |q t|)) t := ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc
  have hhd : HasDerivAt (fun s ↦ Real.exp (c * M s))
      (Real.exp (c * M t) * (c * (2 * (|p t| + |q t|)))) t :=
    (hdM.const_mul c).exp
  rw [hhd.deriv]
  ring

private lemma diracSol_sq_sum_pos {p q : ℝ → ℝ} {lam : ℝ} {u v : ℝ → ℝ}
    (hsol : IsDiracSol p q lam u v)
    (hp : LocallyIntegrableOn p (Ici 0) volume)
    (hq : LocallyIntegrableOn q (Ici 0) volume)
    (hne : u 0 ≠ 0 ∨ v 0 ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    0 < u x ^ 2 + v x ^ 2 := by
  have hw0 : 0 < u 0 ^ 2 + v 0 ^ 2 := by
    rcases hne with hu0 | hv0
    · positivity
    · positivity
  rcases diracSol_integratingFactor_ac hp hq hx 1 with ⟨_, hE_ac, hE_deriv⟩
  rcases diracSol_sq_sum_ac hsol hx with ⟨hw_ac, hdw⟩
  set w := fun s ↦ u s ^ 2 + v s ^ 2
  set E := fun s ↦ Real.exp ((1 : ℝ) * ∫ t in (0 : ℝ)..s, 2 * (|p t| + |q t|))
  have hprod : ∫ t in (0 : ℝ)..x, (deriv w t * E t + w t * deriv E t) = w x * E x - w 0 * E 0 :=
    hw_ac.integral_deriv_mul_eq_sub hE_ac
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..x, (deriv w t * E t + w t * deriv E t) := by
    rw [intervalIntegral.integral_of_le hx]
    refine MeasureTheory.integral_nonneg_of_ae ?_
    change ∀ᵐ t ∂volume.restrict (Ioc 0 x), 0 ≤ deriv w t * E t + w t * deriv E t
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hdw, hE_deriv] with t hdw_t hdE_t htIoc
    have hmem : t ∈ uIoc (0 : ℝ) x := by rwa [uIoc_of_le hx]
    rw [hdw_t hmem, hdE_t hmem, one_mul]
    have hEt : 0 ≤ E t := Real.exp_nonneg _
    have hcs : -(2 * (|p t| + |q t|) * w t) ≤
        2 * (-q t * (u t ^ 2 - v t ^ 2) - p t * (2 * u t * v t)) :=
      (abs_le.mp (abs_sq_sub_and_two_mul_le (u t) (v t) (p t) (q t))).1
    nlinarith
  have hE0 : E 0 = 1 := by simp [E]
  rw [hprod, hE0, mul_one] at hnonneg
  have hEx : 0 < E x := Real.exp_pos _
  nlinarith

private lemma diracSol_sq_sum_eq_zero_of_init_zero {p q : ℝ → ℝ} {lam : ℝ} {u v : ℝ → ℝ}
    (hsol : IsDiracSol p q lam u v)
    (hp : LocallyIntegrableOn p (Ici 0) volume)
    (hq : LocallyIntegrableOn q (Ici 0) volume)
    (hu0 : u 0 = 0) (hv0 : v 0 = 0) {x : ℝ} (hx : 0 ≤ x) :
    u x ^ 2 + v x ^ 2 = 0 := by
  rcases diracSol_integratingFactor_ac hp hq hx (-1) with ⟨_, hE_ac, hE_deriv⟩
  rcases diracSol_sq_sum_ac hsol hx with ⟨hw_ac, hdw⟩
  set w := fun s ↦ u s ^ 2 + v s ^ 2
  set E := fun s ↦ Real.exp ((-1 : ℝ) * ∫ t in (0 : ℝ)..s, 2 * (|p t| + |q t|))
  have hprod : ∫ t in (0 : ℝ)..x, (deriv w t * E t + w t * deriv E t) = w x * E x - w 0 * E 0 :=
    hw_ac.integral_deriv_mul_eq_sub hE_ac
  have hnonpos : ∫ t in (0 : ℝ)..x, (deriv w t * E t + w t * deriv E t) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hx]
    refine MeasureTheory.integral_nonpos_of_ae ?_
    change ∀ᵐ t ∂volume.restrict (Ioc 0 x), deriv w t * E t + w t * deriv E t ≤ 0
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hdw, hE_deriv] with t hdw_t hdE_t htIoc
    have hmem : t ∈ uIoc (0 : ℝ) x := by rwa [uIoc_of_le hx]
    rw [hdw_t hmem, hdE_t hmem]
    have hEt : 0 ≤ E t := Real.exp_nonneg _
    have hcs : 2 * (-q t * (u t ^ 2 - v t ^ 2) - p t * (2 * u t * v t)) ≤
        2 * (|p t| + |q t|) * w t :=
      (abs_le.mp (abs_sq_sub_and_two_mul_le (u t) (v t) (p t) (q t))).2
    nlinarith
  have hw0 : w 0 = 0 := by simp [w, hu0, hv0]
  rw [hprod, hw0, zero_mul, sub_zero] at hnonpos
  have hEx : 0 < E x := Real.exp_pos _
  have hwx : 0 ≤ w x := by dsimp [w]; positivity
  nlinarith

/-- Uniqueness of Carathéodory Dirac solutions from vanishing initial data at $x = 0$:
if $p, q$ are locally integrable on $[0, \infty)$ and $u(0) = v(0) = 0$, then $(u, v) = (0, 0)$
on $[0, \infty)$. -/
theorem diracSol_eq_zero_of_init_zero {p q : ℝ → ℝ} {lam : ℝ} {u v : ℝ → ℝ}
    (hsol : IsDiracSol p q lam u v)
    (hp : LocallyIntegrableOn p (Ici 0) volume)
    (hq : LocallyIntegrableOn q (Ici 0) volume)
    (hu0 : u 0 = 0) (hv0 : v 0 = 0) {x : ℝ} (hx : 0 ≤ x) :
    u x = 0 ∧ v x = 0 := by
  have hsq : u x ^ 2 + v x ^ 2 = 0 :=
    diracSol_sq_sum_eq_zero_of_init_zero hsol hp hq hu0 hv0 hx
  exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u x), sq_nonneg (v x)]),
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (u x), sq_nonneg (v x)])⟩

/-- Any non-trivial Carathéodory Dirac solution with $u(0) \neq 0 \lor v(0) \neq 0$, boundary
condition $\phi_0$, and $u, v \in L^2(0, \infty)$ witnesses that $\lambda$ is an eigenvalue. -/
theorem IsDiracEigenvalue.of_init_ne {p q : ℝ → ℝ} {φ₀ lam : ℝ} {u v : ℝ → ℝ}
    (hsol : IsDiracSol p q lam u v) (hbc : SatisfiesDiracBC φ₀ u v)
    (hne : u 0 ≠ 0 ∨ v 0 ≠ 0)
    (hu : MemLp u 2 (volume.restrict (Ioi 0)))
    (hv : MemLp v 2 (volume.restrict (Ioi 0))) :
    IsDiracEigenvalue p q φ₀ lam := by
  rw [isDiracEigenvalue_iff]
  refine ⟨u, v, hsol, hbc, ?_, hu, hv⟩
  rintro ⟨hu_ae, hv_ae⟩
  have hnot_ae : ∀ f : ℝ → ℝ, ContinuousOn f (Ici 0) → f 0 ≠ 0 →
      ¬(f =ᵐ[volume.restrict (Ioi 0)] 0) := by
    intro f hf hf0 hfae
    have hmem : {t : ℝ | f t ≠ 0} ∈ 𝓝[Ici (0 : ℝ)] 0 :=
      hf 0 (mem_Ici.mpr le_rfl) (isOpen_ne.mem_nhds hf0)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hmem
    have hIoo_sub : Ioo (0 : ℝ) δ ⊆ {t : ℝ | f t ≠ 0} := by
      intro t ht
      refine hsub ⟨?_, le_of_lt ht.1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2
    have hzero : volume.restrict (Ioi (0 : ℝ)) (Ioo 0 δ) = 0 := by
      have hae0 : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ∉ Ioo 0 δ := by
        filter_upwards [hfae] with t ht hmem_t
        exact hIoo_sub hmem_t ht
      exact (by simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hae0 :
        volume.restrict (Ioi (0 : ℝ)) (Ioo 0 δ) = 0)
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr Ioo_subset_Ioi_self, Real.volume_Ioo] at hzero
    have hpos : 0 < ENNReal.ofReal (δ - 0) :=
      ENNReal.ofReal_pos.mpr (sub_pos.mpr hδ)
    exact (ne_of_gt hpos) hzero
  rcases hne with hu0 | hv0
  · exact hnot_ae u hsol.continuousOn_fst hu0 hu_ae
  · exact hnot_ae v hsol.continuousOn_snd hv0 hv_ae

/-- For locally integrable potentials $p, q$ on $[0, \infty)$, $\lambda$ is an eigenvalue of
$L_{p,q}$ if and only if there exists a Carathéodory solution $(u, v) \in L^2 \oplus L^2$ with
boundary condition $\phi_0$ and non-vanishing initial value $(u(0), v(0)) \neq (0, 0)$. -/
theorem isDiracEigenvalue_iff_init_ne {p q : ℝ → ℝ} {φ₀ lam : ℝ}
    (hp : LocallyIntegrableOn p (Ici 0) volume)
    (hq : LocallyIntegrableOn q (Ici 0) volume) :
    IsDiracEigenvalue p q φ₀ lam ↔
      ∃ u v : ℝ → ℝ,
        IsDiracSol p q lam u v ∧
        SatisfiesDiracBC φ₀ u v ∧
        (u 0 ≠ 0 ∨ v 0 ≠ 0) ∧
        MemLp u 2 (volume.restrict (Ioi 0)) ∧
        MemLp v 2 (volume.restrict (Ioi 0)) := by
  constructor
  · rw [isDiracEigenvalue_iff]
    rintro ⟨u, v, hsol, hbc, hne, hu, hv⟩
    refine ⟨u, v, hsol, hbc, ?_, hu, hv⟩
    by_contra h0
    push Not at h0
    have hzero : ∀ x ≥ 0, u x = 0 ∧ v x = 0 := fun x hx ↦
      diracSol_eq_zero_of_init_zero hsol hp hq h0.1 h0.2 hx
    refine hne ⟨?_, ?_⟩
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ ?_)
      exact (hzero x (le_of_lt hx)).1
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx ↦ ?_)
      exact (hzero x (le_of_lt hx)).2
  · rintro ⟨u, v, hsol, hbc, hne, hu, hv⟩
    exact IsDiracEigenvalue.of_init_ne hsol hbc hne hu hv

/-- **Proposition 2.1 (`\label{prop1}`)**: Let $(R(x), \theta(x))$ be the Prüfer variables of a
non-trivial solution $(u, v)$ of $L_{p,q}(u, v)^T = \lambda (u, v)^T$ satisfying the boundary
condition `(boundarycondition)`. Then $\lambda$ is an eigenvalue of $L_{p,q}$ if and only if
$R \in L^2(0, \infty)$. -/
theorem proposition_2_1 {p q : ℝ → ℝ} {φ₀ lam : ℝ} {u v R θ : ℝ → ℝ}
    (hp : LocallyIntegrableOn p (Ici 0) volume)
    (hq : LocallyIntegrableOn q (Ici 0) volume)
    (hsol : IsDiracSol p q lam u v) (hbc : SatisfiesDiracBC φ₀ u v)
    (hne : u 0 ≠ 0 ∨ v 0 ≠ 0) (hprufer : IsPruferVars u v R θ) :
    IsDiracEigenvalue p q φ₀ lam ↔ MemLp R 2 (volume.restrict (Ioi 0)) := by
  constructor
  · intro heig
    obtain ⟨u', v', hsol', hbc', hne', hu', hv'⟩ :=
      (isDiracEigenvalue_iff_init_ne hp hq).mp heig
    have hbc_u : u 0 * Real.sin φ₀ = v 0 * Real.cos φ₀ :=
      sub_eq_zero.mp ((satisfiesDiracBC_iff _ _ _).mp hbc)
    have hbc_u' : u' 0 * Real.sin φ₀ = v' 0 * Real.cos φ₀ :=
      sub_eq_zero.mp ((satisfiesDiracBC_iff _ _ _).mp hbc')
    have hdet : u' 0 * v 0 = v' 0 * u 0 := by
      have hs : Real.sin φ₀ * (u' 0 * v 0 - v' 0 * u 0) = 0 := by
        calc
          Real.sin φ₀ * (u' 0 * v 0 - v' 0 * u 0)
              = (u' 0 * Real.sin φ₀) * v 0 - v' 0 * (u 0 * Real.sin φ₀) := by ring
          _ = (v' 0 * Real.cos φ₀) * v 0 - v' 0 * (v 0 * Real.cos φ₀) := by
                rw [hbc_u', hbc_u]
          _ = 0 := by ring
      have hc : Real.cos φ₀ * (u' 0 * v 0 - v' 0 * u 0) = 0 := by
        calc
          Real.cos φ₀ * (u' 0 * v 0 - v' 0 * u 0)
              = u' 0 * (v 0 * Real.cos φ₀) - (v' 0 * Real.cos φ₀) * u 0 := by ring
          _ = u' 0 * (u 0 * Real.sin φ₀) - (u' 0 * Real.sin φ₀) * u 0 := by
                rw [hbc_u, hbc_u']
          _ = 0 := by ring
      have hsq : (Real.sin φ₀ ^ 2 + Real.cos φ₀ ^ 2) * (u' 0 * v 0 - v' 0 * u 0) = 0 := by
        linear_combination Real.sin φ₀ * hs + Real.cos φ₀ * hc
      rw [Real.sin_sq_add_cos_sq, one_mul, sub_eq_zero] at hsq
      exact hsq
    obtain ⟨c, hc_ne, hcu, hcv⟩ : ∃ c : ℝ, c ≠ 0 ∧ u' 0 = c * u 0 ∧ v' 0 = c * v 0 := by
      by_cases hu0 : u 0 = 0
      · have hv0 : v 0 ≠ 0 := hne.resolve_left (not_not.mpr hu0)
        have hu'0 : u' 0 = 0 := by
          rw [hu0, mul_zero] at hdet
          exact (mul_eq_zero.mp hdet).resolve_right hv0
        have hv'0 : v' 0 ≠ 0 := hne'.resolve_left (not_not.mpr hu'0)
        refine ⟨v' 0 / v 0, div_ne_zero hv'0 hv0, ?_, ?_⟩
        · rw [hu0, mul_zero, hu'0]
        · exact (div_mul_cancel₀ _ hv0).symm
      · refine ⟨u' 0 / u 0, ?_, (div_mul_cancel₀ _ hu0).symm, ?_⟩
        · intro hc0
          have hu'0 : u' 0 = 0 := (div_eq_zero_iff.mp hc0).resolve_right hu0
          have hv'0 : v' 0 = 0 := by
            have h := hdet
            rw [hu'0, zero_mul] at h
            exact (mul_eq_zero.mp h.symm).resolve_right hu0
          exact hne'.elim (fun h ↦ h hu'0) (fun h ↦ h hv'0)
        · rw [div_mul_eq_mul_div, hdet, mul_div_cancel_right₀ _ hu0]
    have hdiff := hsol'.sub_smul c hsol
    have hdiff0 : (fun t ↦ u' t - c * u t) 0 = 0 ∧ (fun t ↦ v' t - c * v t) 0 = 0 :=
      ⟨sub_eq_zero.mpr hcu, sub_eq_zero.mpr hcv⟩
    have heq : ∀ x ≥ 0, u x = c⁻¹ * u' x ∧ v x = c⁻¹ * v' x := by
      intro x hx
      have h0 := diracSol_eq_zero_of_init_zero hdiff hp hq hdiff0.1 hdiff0.2 hx
      constructor
      · have : u' x = c * u x := sub_eq_zero.mp h0.1
        rw [this, inv_mul_cancel_left₀ hc_ne]
      · have : v' x = c * v x := sub_eq_zero.mp h0.2
        rw [this, inv_mul_cancel_left₀ hc_ne]
    have hu_mem : MemLp u 2 (volume.restrict (Ioi 0)) := by
      refine (hu'.const_mul c⁻¹).ae_eq ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (heq x (le_of_lt hx)).1.symm
    have hv_mem : MemLp v 2 (volume.restrict (Ioi 0)) := by
      refine (hv'.const_mul c⁻¹).ae_eq ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact (heq x (le_of_lt hx)).2.symm
    exact (memLp_pair_iff_memLp_radius hsol hprufer).mp ⟨hu_mem, hv_mem⟩
  · intro hR
    obtain ⟨hu_mem, hv_mem⟩ := (memLp_pair_iff_memLp_radius hsol hprufer).mpr hR
    exact IsDiracEigenvalue.of_init_ne hsol hbc hne hu_mem hv_mem

/-- For any non-trivial Carathéodory Dirac solution with locally integrable potentials on
$[0, \infty)$, the Euclidean radius $R(x) = \sqrt{u(x)^2 + v(x)^2}$ is strictly positive for
all $x \ge 0$. -/
theorem diracSol_radius_pos {p q : ℝ → ℝ} {lam : ℝ} {u v : ℝ → ℝ}
    (hsol : IsDiracSol p q lam u v)
    (hp : LocallyIntegrableOn p (Ici 0) volume)
    (hq : LocallyIntegrableOn q (Ici 0) volume)
    (hne : u 0 ≠ 0 ∨ v 0 ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    0 < Real.sqrt (u x ^ 2 + v x ^ 2) :=
  Real.sqrt_pos.mpr (diracSol_sq_sum_pos hsol hp hq hne hx)

/-- **Fundamental logarithmic radius lower bound**: For any non-trivial Carathéodory Dirac
solution $(u, v)$ with locally integrable potentials $p, q$ on $[0, \infty)$, the radius
$R(x) = \sqrt{u(x)^2 + v(x)^2}$ satisfies
$$\ln R(x) - \ln R(x_0) \ge -\int_{x_0}^x \sqrt{p(t)^2 + q(t)^2}\,dt$$
for all $0 \le x_0 \le x$. -/
theorem diracSol_log_radius_ge_neg_integral {p q : ℝ → ℝ} {lam : ℝ} {u v : ℝ → ℝ}
    (hsol : IsDiracSol p q lam u v)
    (hp : LocallyIntegrableOn p (Ici 0) volume)
    (hq : LocallyIntegrableOn q (Ici 0) volume)
    (hne : u 0 ≠ 0 ∨ v 0 ≠ 0) {x₀ x : ℝ} (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ x) :
    IntervalIntegrable (potRadius p q) volume x₀ x ∧
    Real.log (Real.sqrt (u x ^ 2 + v x ^ 2)) - Real.log (Real.sqrt (u x₀ ^ 2 + v x₀ ^ 2)) ≥
      -∫ t in x₀..x, potRadius p q t := by
  have hb : 0 ≤ x := hx₀.trans hx
  set w := fun t ↦ u t ^ 2 + v t ^ 2
  have hw_cont : ContinuousOn w (Icc 0 x) :=
    ((hsol.continuousOn_fst.mono Icc_subset_Ici_self).pow 2).add
      ((hsol.continuousOn_snd.mono Icc_subset_Ici_self).pow 2)
  have hw_pos : ∀ t ∈ Icc 0 x, 0 < w t := fun t ht ↦ diracSol_sq_sum_pos hsol hp hq hne ht.1
  obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hb) hw_cont
  set δ := w t_min
  have hδ : 0 < δ := hw_pos t_min ht_min_mem
  rcases diracSol_sq_sum_ac hsol hb with ⟨hw_ac, hdw⟩
  have hlog_lip : LipschitzOnWith (Real.toNNReal δ⁻¹) Real.log (Ici δ) := by
    refine lipschitzOnWith_iff_norm_sub_le.mpr fun a ha b hb' ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.coe_toNNReal _ (inv_nonneg.mpr (le_of_lt hδ))]
    have hbound : ∀ y ∈ Ici δ, ‖deriv Real.log y‖ ≤ δ⁻¹ := by
      intro y hy
      have hy_pos : 0 < y := hδ.trans_le hy
      rw [Real.deriv_log, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hy_pos))]
      exact inv_anti₀ hδ hy
    exact Convex.norm_image_sub_le_of_norm_deriv_le
      (fun y hy ↦ (Real.differentiableAt_log (ne_of_gt (hδ.trans_le hy))))
      hbound (convex_Ici _) hb' ha
  have hlog_ac0 : AbsolutelyContinuousOnInterval (fun t ↦ Real.log (w t)) 0 x := by
    refine hlog_lip.comp_absolutelyContinuousOnInterval (fun t ht ↦ ?_) hw_ac
    rw [uIcc_of_le hb] at ht
    exact ht_min ht
  have hlog_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.log (w t)) x₀ x :=
    hlog_ac0.mono (by rw [uIcc_of_le hx, uIcc_of_le hb]; exact Icc_subset_Icc_left hx₀)
  have hftc : ∫ t in x₀..x, deriv (fun s ↦ Real.log (w s)) t =
      Real.log (w x) - Real.log (w x₀) :=
    hlog_ac.integral_deriv_eq_sub
  have hsub_Ici : uIcc x₀ x ⊆ Ici 0 := by
    rw [uIcc_of_le hx]; exact Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hx₀)
  have hp_ii : IntervalIntegrable p volume x₀ x :=
    ((hp.mono_set hsub_Ici).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hq_ii : IntervalIntegrable q volume x₀ x :=
    ((hq.mono_set hsub_Ici).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hpot_ii : IntervalIntegrable (potRadius p q) volume x₀ x := by
    refine (hp_ii.abs.add hq_ii.abs).mono_fun' ?_ ?_
    · rw [uIoc_of_le hx]
      exact Real.continuous_sqrt.comp_aestronglyMeasurable
        ((AEStronglyMeasurable.pow hp_ii.1.1 2).add (AEStronglyMeasurable.pow hq_ii.1.1 2))
    · filter_upwards with t
      rw [Real.norm_of_nonneg (potRadius_nonneg p q t), potRadius_def]
      nlinarith [Real.sqrt_nonneg (p t ^ 2 + q t ^ 2),
        Real.sq_sqrt (add_nonneg (sq_nonneg (p t)) (sq_nonneg (q t))),
        sq_nonneg (|p t| + |q t|), sq_abs (p t), sq_abs (q t),
        abs_nonneg (p t), abs_nonneg (q t)]
  refine ⟨hpot_ii, ?_⟩
  have hlog_sqrt : ∀ s ≥ 0, Real.log (Real.sqrt (w s)) = Real.log (w s) / 2 := by
    intro s _
    rw [Real.log_sqrt (by dsimp [w]; positivity)]
  rw [hlog_sqrt x hb, hlog_sqrt x₀ hx₀, ← sub_div, ← hftc]
  have hdiv_int : ∫ t in x₀..x, (-2 * potRadius p q t) ≤
      ∫ t in x₀..x, deriv (fun s ↦ Real.log (w s)) t := by
    rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
    refine MeasureTheory.integral_mono_ae (hpot_ii.const_mul (-2)).1
      hlog_ac.intervalIntegrable_deriv.1 ?_
    change ∀ᵐ t ∂volume.restrict (Ioc x₀ x),
      -2 * potRadius p q t ≤ deriv (fun s ↦ Real.log (w s)) t
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hw_ac.ae_differentiableAt, hdw] with t hdiff hdw_t htIoc
    have hmem : t ∈ uIoc x₀ x := by rwa [uIoc_of_le hx]
    have hmem0 : t ∈ uIoc (0 : ℝ) x := by
      rw [uIoc_of_le hb]
      exact ⟨hx₀.trans_lt htIoc.1, htIoc.2⟩
    have hmem_Icc : t ∈ Icc 0 x := uIcc_of_le hb ▸ uIoc_subset_uIcc hmem0
    have hwt_pos : 0 < w t := hw_pos t hmem_Icc
    have hdw_has : HasDerivAt w (deriv w t) t := (hdiff (uIoc_subset_uIcc hmem0)).hasDerivAt
    have hdlog : HasDerivAt (fun s ↦ Real.log (w s)) ((w t)⁻¹ * deriv w t) t :=
      (Real.hasDerivAt_log (ne_of_gt hwt_pos)).comp t hdw_has
    rw [hdlog.deriv, hdw_t hmem0]
    have hcs : -potRadius p q t * w t ≤
        -q t * (u t ^ 2 - v t ^ 2) - p t * (2 * u t * v t) := by
      have hid : (u t ^ 2 - v t ^ 2) ^ 2 + (2 * u t * v t) ^ 2 = w t ^ 2 := by
        dsimp [w]; ring
      have hsq_cs : (q t * (u t ^ 2 - v t ^ 2) + p t * (2 * u t * v t)) ^ 2 ≤
          (p t ^ 2 + q t ^ 2) * w t ^ 2 := by
        nlinarith [sq_nonneg (p t * (u t ^ 2 - v t ^ 2) - q t * (2 * u t * v t)), hid]
      have hprod_sq : (potRadius p q t * w t) ^ 2 = (p t ^ 2 + q t ^ 2) * w t ^ 2 := by
        rw [mul_pow, potRadius_def, Real.sq_sqrt (by positivity)]
      have hnonneg_rhs : 0 ≤ potRadius p q t * w t :=
        mul_nonneg (potRadius_nonneg p q t) (le_of_lt hwt_pos)
      have habs : |q t * (u t ^ 2 - v t ^ 2) + p t * (2 * u t * v t)| ≤ potRadius p q t * w t := by
        nlinarith [sq_abs (q t * (u t ^ 2 - v t ^ 2) + p t * (2 * u t * v t)),
          abs_nonneg (q t * (u t ^ 2 - v t ^ 2) + p t * (2 * u t * v t)), hsq_cs, hprod_sq]
      have habs2 := (abs_le.mp habs).2
      rw [neg_mul]
      linarith
    calc
      -2 * potRadius p q t = (w t)⁻¹ * (-2 * potRadius p q t * w t) := by
        field_simp [ne_of_gt hwt_pos]
      _ ≤ (w t)⁻¹ * (2 * (-q t * (u t ^ 2 - v t ^ 2) - p t * (2 * u t * v t))) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (le_of_lt hwt_pos))
  rw [intervalIntegral.integral_const_mul] at hdiv_int
  linarith

private noncomputable def pruferAngleField (p q : ℝ → ℝ) (lam t θ : ℝ) : ℝ :=
  -lam + q t * Real.sin (2 * θ) - p t * Real.cos (2 * θ)

private lemma lipschitzWith_pruferAngleField (p q : ℝ → ℝ) (lam t : ℝ) :
    LipschitzWith (Real.toNNReal (2 * (|p t| + |q t|))) (pruferAngleField p q lam t) := by
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
  have hsin : |Real.sin (2 * θ₁) - Real.sin (2 * θ₂)| ≤ 2 * |θ₁ - θ₂| := by
    have h := Real.lipschitzWith_sin.dist_le_mul (2 * θ₁) (2 * θ₂)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
    calc
      |Real.sin (2 * θ₁) - Real.sin (2 * θ₂)| ≤ |2 * θ₁ - 2 * θ₂| := h
      _ = 2 * |θ₁ - θ₂| := by rw [← mul_sub, abs_mul, abs_of_pos two_pos]
  have hcos : |Real.cos (2 * θ₁) - Real.cos (2 * θ₂)| ≤ 2 * |θ₁ - θ₂| := by
    have h := Real.lipschitzWith_cos.dist_le_mul (2 * θ₁) (2 * θ₂)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
    calc
      |Real.cos (2 * θ₁) - Real.cos (2 * θ₂)| ≤ |2 * θ₁ - 2 * θ₂| := h
      _ = 2 * |θ₁ - θ₂| := by rw [← mul_sub, abs_mul, abs_of_pos two_pos]
  calc
    |pruferAngleField p q lam t θ₁ - pruferAngleField p q lam t θ₂|
        = |q t * (Real.sin (2 * θ₁) - Real.sin (2 * θ₂)) -
            p t * (Real.cos (2 * θ₁) - Real.cos (2 * θ₂))| := by
          dsimp [pruferAngleField]; ring_nf
    _ ≤ |q t * (Real.sin (2 * θ₁) - Real.sin (2 * θ₂))| +
          |p t * (Real.cos (2 * θ₁) - Real.cos (2 * θ₂))| := abs_sub _ _
    _ = |q t| * |Real.sin (2 * θ₁) - Real.sin (2 * θ₂)| +
          |p t| * |Real.cos (2 * θ₁) - Real.cos (2 * θ₂)| := by rw [abs_mul, abs_mul]
    _ ≤ |q t| * (2 * |θ₁ - θ₂|) + |p t| * (2 * |θ₁ - θ₂|) := by gcongr
    _ = 2 * (|p t| + |q t|) * |θ₁ - θ₂| := by ring

private lemma exists_pruferAngle_Icc {p q : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q) (lam θ₀ T : ℝ) (hT : 0 < T) :
    ∃ θ : ℝ → ℝ,
      θ 0 = θ₀ ∧
      ∀ t ∈ Icc (-T) T, HasDerivWithinAt θ (pruferAngleField p q lam t (θ t)) (Icc (-T) T) t := by
  have hL_cont : Continuous (fun t ↦ |lam| + |p t| + |q t|) :=
    ((continuous_const.add hp.abs).add hq.abs)
  obtain ⟨t_L, _, ht_L⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : -T ≤ T)) hL_cont.continuousOn
  set L := max (|lam| + |p t_L| + |q t_L|) 0
  have hL_nn : 0 ≤ L := le_max_right _ _
  have hM_cont : Continuous (fun t ↦ 2 * (|p t| + |q t|)) :=
    continuous_const.mul (hp.abs.add hq.abs)
  obtain ⟨t_M, _, ht_M⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : -T ≤ T)) hM_cont.continuousOn
  set M := max (2 * (|p t_M| + |q t_M|)) 0
  have ht₀ : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, le_of_lt hT⟩
  have hPL : IsPicardLindelof (pruferAngleField p q lam) ⟨0, ht₀⟩ θ₀
      (Real.toNNReal (L * (2 * T))) 0 (Real.toNNReal L) (Real.toNNReal M) :=
    { lipschitzOnWith := fun t ht ↦ by
        refine (lipschitzWith_pruferAngleField p q lam t).lipschitzOnWith.weaken ?_
        exact Real.toNNReal_mono ((ht_M ht).trans (le_max_left _ _))
      continuousOn := fun y _ ↦ by
        have h1 : Continuous fun t ↦ -lam + q t * Real.sin (2 * y) - p t * Real.cos (2 * y) :=
          ((continuous_const.add (hq.mul continuous_const)).sub (hp.mul continuous_const))
        exact h1.continuousOn
      norm_le := fun t ht y _ ↦ by
        rw [Real.coe_toNNReal _ hL_nn, Real.norm_eq_abs]
        calc
          |pruferAngleField p q lam t y|
              ≤ |-lam + q t * Real.sin (2 * y)| + |p t * Real.cos (2 * y)| := by
                dsimp [pruferAngleField]; exact abs_sub _ _
          _ ≤ (|lam| + |q t| * |Real.sin (2 * y)|) + |p t| * |Real.cos (2 * y)| := by
                gcongr
                · calc
                    |-lam + q t * Real.sin (2 * y)| ≤ |-lam| + |q t * Real.sin (2 * y)| :=
                      abs_add_le _ _
                    _ = |lam| + |q t| * |Real.sin (2 * y)| := by rw [abs_neg, abs_mul]
                · rw [abs_mul]
          _ ≤ (|lam| + |q t| * 1) + |p t| * 1 := by
                gcongr
                · exact Real.abs_sin_le_one _
                · exact Real.abs_cos_le_one _
          _ ≤ |lam| + |p t_L| + |q t_L| := by
                simp only [mul_one]
                have h : |lam| + |p t| + |q t| ≤ |lam| + |p t_L| + |q t_L| := ht_L ht
                linarith
          _ ≤ L := le_max_left _ _
      mul_max_le := by
        rw [Real.coe_toNNReal _ hL_nn, Real.coe_toNNReal _ (by positivity)]
        simp only [tsub_zero, NNReal.coe_zero]
        have hmax : max T (0 - -T) ≤ 2 * T := max_le (by linarith) (by linarith)
        nlinarith }
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Global existence and uniqueness of solutions to the Prüfer angular differential equation
$\theta'(x) = -\lambda + q(x)\sin(2\theta(x)) - p(x)\cos(2\theta(x))$ on $\mathbb{R}$ for
continuous potentials $p, q : \mathbb{R} \to \mathbb{R}$. -/
theorem existsUnique_pruferAngle {p q : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q) (lam θ₀ : ℝ) :
    ∃! θ : ℝ → ℝ,
      θ 0 = θ₀ ∧
      ∀ x : ℝ, HasDerivAt θ (-lam + q x * Real.sin (2 * θ x) - p x * Real.cos (2 * θ x)) x := by
  have hex_n : ∀ n : ℕ, ∃ θ : ℝ → ℝ,
      θ 0 = θ₀ ∧
      ∀ t ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ),
        HasDerivWithinAt θ (pruferAngleField p q lam t (θ t))
          (Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)) t :=
    fun n ↦ exists_pruferAngle_Icc hp hq lam θ₀ (n + 1 : ℝ) (by positivity)
  choose θn hθn0 hθn_deriv using hex_n
  have hcompat : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (-(m + 1 : ℝ)) (m + 1 : ℝ), θn m t = θn n t := by
    intro m n hmn t ht
    have hmn' : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hmn
    have hsub : Icc (-(m + 1 : ℝ)) (m + 1 : ℝ) ⊆ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) :=
      Icc_subset_Icc (by linarith) hmn'
    have hM_cont : Continuous (fun s ↦ 2 * (|p s| + |q s|)) :=
      continuous_const.mul (hp.abs.add hq.abs)
    obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by linarith : -(m + 1 : ℝ) ≤ m + 1)) hM_cont.continuousOn
    set K := Real.toNNReal (max (2 * (|p s_max| + |q s_max|)) 0)
    have hlip : ∀ s ∈ Ioo (-(m + 1 : ℝ)) (m + 1 : ℝ),
        LipschitzOnWith K (pruferAngleField p q lam s) univ := fun s hs ↦
      (lipschitzWith_pruferAngleField p q lam s).lipschitzOnWith.weaken
        (Real.toNNReal_mono ((hs_max (Ioo_subset_Icc_self hs)).trans (le_max_left _ _)))
    have heqOn := ODE_solution_unique_of_mem_Icc hlip
      (⟨by linarith, by positivity⟩ : (0 : ℝ) ∈ Ioo (-(m + 1 : ℝ)) (m + 1 : ℝ))
      (fun s hs ↦ (hθn_deriv m s hs).continuousWithinAt)
      (fun s hs ↦ (hθn_deriv m s (Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2))
      (fun _ _ ↦ trivial)
      (ContinuousOn.mono (fun s hs ↦ (hθn_deriv n s hs).continuousWithinAt) hsub)
      (fun s hs ↦ (hθn_deriv n s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds (by linarith [hs.1, hmn']) (lt_of_lt_of_le hs.2 hmn')))
      (fun _ _ ↦ trivial)
      (hθn0 m |>.trans (hθn0 n).symm)
    exact heqOn ht
  let idx : ℝ → ℕ := fun x ↦ Nat.ceil |x|
  have hmem_idx : ∀ x : ℝ, x ∈ Icc (-(idx x + 1 : ℝ)) (idx x + 1 : ℝ) := by
    intro x
    have hle : |x| ≤ (idx x : ℝ) := Nat.le_ceil |x|
    rw [abs_le] at hle
    exact ⟨by linarith, by linarith⟩
  let θ : ℝ → ℝ := fun x ↦ θn (idx x) x
  have hθ0 : θ 0 = θ₀ := by
    have h0 : idx 0 = 0 := by simp [idx]
    simp [θ, h0, hθn0 0]
  have hderiv_all : ∀ x : ℝ,
      HasDerivAt θ (pruferAngleField p q lam x (θ x)) x := by
    intro x
    set n := idx x + 1
    have hx_Ioo : x ∈ Ioo (-(n : ℝ)) (n : ℝ) := by
      have hle : |x| ≤ (idx x : ℝ) := Nat.le_ceil |x|
      rw [abs_le] at hle
      dsimp [n]; push_cast; constructor <;> linarith
    have hx_Icc : x ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) :=
      ⟨by linarith [hx_Ioo.1], by linarith [hx_Ioo.2]⟩
    have hdθ : HasDerivAt (θn n) (pruferAngleField p q lam x (θn n x)) x :=
      (hθn_deriv n x hx_Icc).hasDerivAt (Icc_mem_nhds (by linarith [hx_Ioo.1])
        (by linarith [hx_Ioo.2]))
    have hev : θn n =ᶠ[𝓝 x] θ := by
      have hnhds : Ioo (-(n : ℝ)) (n : ℝ) ∈ 𝓝 x := Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2
      filter_upwards [hnhds] with t ht
      have ht_le : |t| ≤ (n : ℝ) := by
        rw [abs_le]; exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      exact (hcompat (idx t) n (Nat.ceil_le.mpr ht_le) t (hmem_idx t)).symm
    have hd := hdθ.congr_of_eventuallyEq hev.symm
    have hxn : θn n x = θ x := hev.self_of_nhds
    rwa [hxn] at hd
  refine ⟨θ, ⟨hθ0, hderiv_all⟩, ?_⟩
  rintro θ' ⟨hθ'0, hderiv'⟩
  ext x
  set n := idx x + 1
  have hx_Icc : x ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) := by
    have hle : |x| ≤ (idx x : ℝ) := Nat.le_ceil |x|
    rw [abs_le] at hle
    dsimp [n]; push_cast; constructor <;> linarith
  have hM_cont : Continuous (fun s ↦ 2 * (|p s| + |q s|)) :=
    continuous_const.mul (hp.abs.add hq.abs)
  obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : -(n + 1 : ℝ) ≤ n + 1)) hM_cont.continuousOn
  set K := Real.toNNReal (max (2 * (|p s_max| + |q s_max|)) 0)
  have hlip : ∀ s ∈ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ),
      LipschitzOnWith K (pruferAngleField p q lam s) univ := fun s hs ↦
    (lipschitzWith_pruferAngleField p q lam s).lipschitzOnWith.weaken
      (Real.toNNReal_mono ((hs_max (Ioo_subset_Icc_self hs)).trans (le_max_left _ _)))
  exact ODE_solution_unique_of_mem_Icc hlip
    (⟨by linarith, by positivity⟩ : (0 : ℝ) ∈ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ))
    (fun s _ ↦ (hderiv' s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hderiv' s)
    (fun _ _ ↦ trivial)
    (fun s _ ↦ (hderiv_all s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hderiv_all s)
    (fun _ _ ↦ trivial)
    (hθ'0.trans hθ0.symm) hx_Icc

/-- Shifted global existence and uniqueness of the Prüfer angular ODE with initial value
$\theta(x_0) = \theta_0$ at an arbitrary point $x_0 \in \mathbb{R}$. -/
theorem existsUnique_pruferAngle_at {p q : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q) (lam x₀ θ₀ : ℝ) :
    ∃! θ : ℝ → ℝ,
      θ x₀ = θ₀ ∧
      ∀ x : ℝ, HasDerivAt θ (-lam + q x * Real.sin (2 * θ x) - p x * Real.cos (2 * θ x)) x := by
  obtain ⟨θ_s, ⟨hθ0, hderiv_s⟩, huniq_s⟩ :=
    existsUnique_pruferAngle (hp.comp (continuous_add_const x₀))
      (hq.comp (continuous_add_const x₀)) lam θ₀
  refine ⟨fun x ↦ θ_s (x - x₀), ⟨by simpa using hθ0, fun x ↦ ?_⟩, ?_⟩
  · have hd := (hderiv_s (x - x₀)).comp x ((hasDerivAt_id x).sub_const x₀)
    simp only [Function.comp_def, id_eq, sub_add_cancel, mul_one] at hd
    exact hd
  · rintro θ' ⟨hθ'0, hderiv'⟩
    have hshift : (fun t ↦ θ' (t + x₀)) = θ_s := by
      refine huniq_s (fun t ↦ θ' (t + x₀)) ⟨by simpa using hθ'0, fun t ↦ ?_⟩
      have hd := (hderiv' (t + x₀)).comp t ((hasDerivAt_id t).add_const x₀)
      simp only [Function.comp_def, id_eq, mul_one] at hd
      exact hd
    ext x
    have h := congrFun hshift (x - x₀)
    simpa [sub_add_cancel] using h

/-- Given a classical Dirac solution $(u, v)$ on $\mathbb{R}$ with continuous potentials $p, q$
and initial polar representation $(u(x_0), v(x_0)) = r_0 (\cos \theta_0, \sin \theta_0)$ with
$r_0 > 0$, there exist global Prüfer coordinates $(R, \theta)$ on $\mathbb{R}$ satisfying
`θ x₀ = θ₀`, `R x₀ = r₀`, $0 < R(x)$, $u = R\cos\theta$, $v = R\sin\theta$, and the Prüfer
ODEs `(r)` and `(t)`. -/
theorem pruferVars_of_classicalDiracSol_with_angle {p q u v : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q) {lam x₀ r₀ θ₀ : ℝ}
    (hsol : ∀ x : ℝ,
      HasDerivAt u ((lam - p x) * v x - q x * u x) x ∧
      HasDerivAt v (-(lam + p x) * u x + q x * v x) x)
    (hr₀ : 0 < r₀) (hu₀ : u x₀ = r₀ * Real.cos θ₀) (hv₀ : v x₀ = r₀ * Real.sin θ₀) :
    ∃ R θ : ℝ → ℝ,
      R x₀ = r₀ ∧ θ x₀ = θ₀ ∧
      (∀ x : ℝ, 0 < R x ∧ u x = R x * Real.cos (θ x) ∧ v x = R x * Real.sin (θ x)) ∧
      (∀ x : ℝ, HasDerivAt R ((-q x * Real.cos (2 * θ x) - p x * Real.sin (2 * θ x)) * R x) x) ∧
      (∀ x : ℝ, HasDerivAt θ (-lam + q x * Real.sin (2 * θ x) - p x * Real.cos (2 * θ x)) x) := by
  obtain ⟨θ, ⟨hθ_init, hθ_deriv⟩, _⟩ := existsUnique_pruferAngle_at hp hq lam x₀ θ₀
  have hθ_cont : Continuous θ := continuous_iff_continuousAt.mpr fun x ↦ (hθ_deriv x).continuousAt
  set g : ℝ → ℝ := fun t ↦ -q t * Real.cos (2 * θ t) - p t * Real.sin (2 * θ t)
  have hg_cont : Continuous g :=
    ((hq.neg).mul (Real.continuous_cos.comp (continuous_const.mul hθ_cont))).sub
      (hp.mul (Real.continuous_sin.comp (continuous_const.mul hθ_cont)))
  set R : ℝ → ℝ := fun x ↦ r₀ * Real.exp (∫ t in x₀..x, g t)
  have hR_deriv : ∀ x : ℝ, HasDerivAt R (g x * R x) x := by
    intro x
    have hint_g : ∀ a b : ℝ, IntervalIntegrable g volume a b :=
      fun a b ↦ hg_cont.intervalIntegrable a b
    have hI : HasDerivAt (fun y ↦ ∫ t in x₀..y, g t) (g x) x :=
      intervalIntegral.integral_hasDerivAt_right (hint_g x₀ x)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hg_cont.continuousAt
    have hE := hI.exp.const_mul r₀
    dsimp [R]
    convert hE using 1
    ring
  have hdirac_pair := fun x ↦ prufer_hasDerivAt_dirac (hR_deriv x) (hθ_deriv x) rfl rfl
  obtain ⟨_, _, huniq⟩ := existsUnique_classicalDiracSol_at hp hq lam x₀ (u x₀) (v x₀)
  have hR0 : R x₀ = r₀ := by simp [R]
  have heq_u : (fun x ↦ R x * Real.cos (θ x), fun x ↦ R x * Real.sin (θ x)) = (u, v) := by
    have h1 := huniq (fun x ↦ R x * Real.cos (θ x), fun x ↦ R x * Real.sin (θ x))
      ⟨by simp [hR0, hθ_init, hu₀], by simp [hR0, hθ_init, hv₀], fun x ↦ hdirac_pair x⟩
    have h2 := huniq (u, v) ⟨rfl, rfl, hsol⟩
    exact h1.trans h2.symm
  rcases Prod.mk.inj heq_u with ⟨hu_eq, hv_eq⟩
  refine ⟨R, θ, hR0, hθ_init, fun x ↦ ⟨mul_pos hr₀ (Real.exp_pos _), ?_, ?_⟩, hR_deriv, hθ_deriv⟩
  · exact (congrFun hu_eq x).symm
  · exact (congrFun hv_eq x).symm

/-- Given any non-trivial classical Dirac solution $(u, v)$ on $\mathbb{R}$ with continuous
potentials $p, q$, there exist global Prüfer coordinates $(R, \theta)$ on $\mathbb{R}$ with
$0 < R(x)$, $u = R\cos\theta$, $v = R\sin\theta$, and the Prüfer ODEs `(r)` and `(t)`. -/
theorem pruferVars_of_classicalDiracSol_at {p q u v : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q) {lam x₀ : ℝ}
    (hsol : ∀ x : ℝ,
      HasDerivAt u ((lam - p x) * v x - q x * u x) x ∧
      HasDerivAt v (-(lam + p x) * u x + q x * v x) x)
    (hne : u x₀ ≠ 0 ∨ v x₀ ≠ 0) :
    ∃ R θ : ℝ → ℝ,
      (∀ x : ℝ, 0 < R x ∧ u x = R x * Real.cos (θ x) ∧ v x = R x * Real.sin (θ x)) ∧
      (∀ x : ℝ, HasDerivAt R ((-q x * Real.cos (2 * θ x) - p x * Real.sin (2 * θ x)) * R x) x) ∧
      (∀ x : ℝ, HasDerivAt θ (-lam + q x * Real.sin (2 * θ x) - p x * Real.cos (2 * θ x)) x) := by
  set z : ℂ := ⟨u x₀, v x₀⟩
  have hz_ne : z ≠ 0 := by
    intro hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [Complex.zero_re, Complex.zero_im, z] at hre him
    exact hne.elim (fun h ↦ h hre) (fun h ↦ h him)
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hu₀ : u x₀ = ‖z‖ * Real.cos (Complex.arg z) :=
    (Complex.norm_mul_cos_arg z).symm
  have hv₀ : v x₀ = ‖z‖ * Real.sin (Complex.arg z) :=
    (Complex.norm_mul_sin_arg z).symm
  obtain ⟨R, θ, _, _, hrepr, hR_d, hθ_d⟩ :=
    pruferVars_of_classicalDiracSol_with_angle hp hq hsol hnorm_pos hu₀ hv₀
  exact ⟨R, θ, hrepr, hR_d, hθ_d⟩

end Papers.arxiv_2312_15866
