module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Barret, Niccolò Torri,
   "Hydrodynamic limit of the Schelling model with spontaneous Glauber and Kawasaki dynamics",
   arXiv:2302.09866v4, https://arxiv.org/abs/2302.09866, DOI: https://doi.org/10.1214/24-ejp1078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2302_09866.TorusDampedSemigroup

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Duhamel Operator, Damping-Shift Identity, and Modulus of Continuity for Mild Solutions

Develops the Duhamel mild-solution integral operator `torusDuhamel` on `UnitAddTorus (Fin d)`, its
Fubini damping-shift equivalence `torusDuhamel_shift_eq` / `torusDuhamel_shift_iff`, uniform `L^∞`
bounds, the sharp logarithmic-linear spacetime modulus of continuity
`exists_abs_torusDuhamel_sub_le`, and joint continuity on `(0, τ] × 𝕋^d` and `[0, τ] × 𝕋^d` for
`arXiv:2302.09866v4`. All results are proved under standard Lean axioms.

## Main declarations

* `torusDuhamel`: Duhamel integral operator for mild solutions of damped reaction-
  diffusion equations on `UnitAddTorus (Fin d)`.
* `intervalIntegrable_torusDampedSemigroup`: interval integrability of the Duhamel
  integrand `s ↦ S_{t - s}^{λ, γ}(g s)(x)` for bounded jointly measurable forcing `g`.
* `torusDuhamel_shift_eq`, `torusDuhamel_shift_iff`: Fubini
  damping-shift identity equating mild solutions with damping `λ + μ` and forcing `g + μ v` to mild
  solutions with damping `λ` and forcing `g`.
* `abs_torusDuhamel_le`, `abs_torusDuhamel_le_add_div`: sharp
  exponential-decay and time-independent `L^∞` bounds for mild solutions.
* `exists_abs_torusDuhamel_sub_le`: repaired spacetime modulus of continuity on
  `[1 / τ, τ] × 𝕋^d`.
* `continuousOn_torusDuhamel_Ioc`, `continuousOn_torusDuhamel_Icc`:
  joint continuity of mild solutions on `(0, τ] × 𝕋^d` and `[0, τ] × 𝕋^d`.

## Source correspondence (`schelling_fin1_arxiv_fev2023_v2.tex`)

* `\label{eq:mild}`, `\label{prop:solK}`: `torusDuhamel`, `intervalIntegrable_torusDampedSemigroup`,
  `torusDuhamel_shift_eq`, `torusDuhamel_shift_iff`.
* `\label{prop:mildprop}`, `\label{eq:v_bonded}`, `\label{eq:modofcont}`:
  `abs_torusDuhamel_le`, `abs_torusDuhamel_le_add_div`, `exists_abs_torusDuhamel_sub_le`,
  `continuousOn_torusDuhamel_Ioc`, `continuousOn_torusDuhamel_Icc`.

## Formalization notes

* In `\label{eq:modofcont}`, the stated bound omits the linear `(t - s)` term (writing
  `(t - s) |log(t - s)| + ‖x - y‖`), which vanishes at `t - s = 1, x = y` even for non-constant
  solutions such as `v(t, x) = e^{-λ t}`. The source proof itself produces both `(t - s)` and
  `(t - s) |log(t - s)|`; `exists_abs_torusDuhamel_sub_le` formalizes the repaired bound with
  `(t - s) * (1 + |Real.log (t - s)|) + dist x y`.
-/

@[expose] public section

noncomputable section

open Filter Function Laplacian MeasureTheory Metric Real Set Topology WithLp
open scoped ContDiff

namespace Papers.arxiv_2302_09866

/-! ### 3. Duhamel Integral Operator and Fubini Shift Identity -/

/-- The **Duhamel (mild solution) operator** on `UnitAddTorus (Fin d)`:
`torusDuhamel lam γ v₀ g t x = S_t^{λ, γ} v₀(x) + ∫₀ᵗ S_{t-s}^{λ, γ}(g(s, ·))(x) ds`. -/
def torusDuhamel {d : ℕ} (lam γ : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ)
    (g : ℝ → UnitAddTorus (Fin d) → ℝ) (t : ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  torusDampedSemigroup lam γ t v₀ x +
    ∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (g s) x

/-- Unfolding formula for `torusDuhamel`. -/
theorem torusDuhamel_def {d : ℕ} (lam γ : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ)
    (g : ℝ → UnitAddTorus (Fin d) → ℝ) (t : ℝ) (x : UnitAddTorus (Fin d)) :
    torusDuhamel lam γ v₀ g t x =
      torusDampedSemigroup lam γ t v₀ x +
        ∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (g s) x := rfl

@[simp]
theorem torusDuhamel_zero {d : ℕ} (lam γ : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ)
    (g : ℝ → UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    torusDuhamel lam γ v₀ g 0 x = v₀ x := by simp [torusDuhamel_def]

private def repIoc {d : ℕ} (z : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  toLp 2 (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) z).1

private lemma measurable_repIoc (d : ℕ) : Measurable (repIoc (d := d)) :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
    (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)).measurable)

private lemma torusProj_repIoc {d : ℕ} (z : UnitAddTorus (Fin d)) : torusProj (repIoc z) = z := by
  ext i; exact AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := 0) (y := z i)

private lemma exists_stronglyMeasurable_torusDampedSemigroup {d : ℕ} (lam γ : ℝ) (hγ : 0 < γ)
    {g : ℝ → UnitAddTorus (Fin d) → ℝ} (hg : Measurable (Function.uncurry g)) :
    ∃ Φ : (ℝ × UnitAddTorus (Fin d)) × ℝ → ℝ, StronglyMeasurable Φ ∧
      ∀ {τ s M : ℝ} (z : UnitAddTorus (Fin d)), 0 < τ → (∀ y, |g s y| ≤ M) →
        Φ ((τ, z), s) = torusDampedSemigroup lam γ τ (g s) z := by
  set Ψ : ((ℝ × UnitAddTorus (Fin d)) × ℝ) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    TauCeti.heatKernel (γ * p.1.1.1 / 2) (repIoc p.1.1.2 - p.2) * g p.1.2 (torusProj p.2)
  have hΨ : StronglyMeasurable Ψ := by
    have hK : Measurable fun p : ((ℝ × UnitAddTorus (Fin d)) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
        TauCeti.heatKernel (γ * p.1.1.1 / 2) (repIoc p.1.1.2 - p.2) := by
      rw [show (fun p : ((ℝ × UnitAddTorus (Fin d)) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
          TauCeti.heatKernel (γ * p.1.1.1 / 2) (repIoc p.1.1.2 - p.2)) =
        fun p ↦ (4 * π * (γ * p.1.1.1 / 2)) ^
            (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) *
          Real.exp (-‖repIoc p.1.1.2 - p.2‖ ^ 2 / (4 * (γ * p.1.1.1 / 2))) from
        funext fun p ↦ TauCeti.heatKernel_apply _ _]
      have hrep : Measurable fun p : ((ℝ × UnitAddTorus (Fin d)) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
          repIoc p.1.1.2 - p.2 :=
        ((measurable_repIoc d).comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).sub
          measurable_snd
      have h1 : Measurable fun p : ((ℝ × UnitAddTorus (Fin d)) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
          γ * p.1.1.1 / 2 := by fun_prop
      exact ((h1.const_mul (4 * π)).pow_const _).mul
        ((((hrep.norm.pow_const 2).neg).div (h1.const_mul 4)).exp)
    have hg' : Measurable fun p : ((ℝ × UnitAddTorus (Fin d)) × ℝ) × EuclideanSpace ℝ (Fin d) ↦
        g p.1.2 (torusProj p.2) :=
      hg.comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_torusProj d).comp measurable_snd))
    exact (hK.mul hg').stronglyMeasurable
  refine ⟨fun q ↦ Real.exp (-lam * q.1.1) * ∫ y, Ψ (q, y),
    (by fun_prop : Measurable fun q : (ℝ × UnitAddTorus (Fin d)) × ℝ ↦
      Real.exp (-lam * q.1.1)).stronglyMeasurable.mul hΨ.integral_prod_right',
    fun {τ s M} z hτ hM ↦ ?_⟩
  have hgs_m : AEStronglyMeasurable (g s) :=
    (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have h := torusDampedSemigroup_eq_integral_heatKernel_sub (lam := lam) hγ hτ hgs_m
    (ae_of_all _ hM) (repIoc z)
  rw [torusProj_repIoc] at h
  exact h.symm

/-- For jointly measurable `g` uniformly bounded on `[0, t] × 𝕋^d`, the Duhamel integrand
`s ↦ S_{t - s}^{λ, γ}(g s)(x)` is interval integrable on `[0, t]`. -/
theorem intervalIntegrable_torusDampedSemigroup {d : ℕ} {lam γ t M_g : ℝ} (hγ : 0 < γ)
    (ht : 0 ≤ t) {g : ℝ → UnitAddTorus (Fin d) → ℝ} (hg : Measurable (Function.uncurry g))
    (hMg : ∀ s ∈ Icc 0 t, ∀ y, |g s y| ≤ M_g) (x : UnitAddTorus (Fin d)) :
    IntervalIntegrable (fun s ↦ torusDampedSemigroup lam γ (t - s) (g s) x) volume 0 t := by
  obtain ⟨Φ, hΦ, hΦeq⟩ := exists_stronglyMeasurable_torusDampedSemigroup lam γ hγ hg
  refine ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-lam * (t - s)) * M_g).intervalIntegrable
    0 t).mono_fun' ?_ ?_
  · rw [uIoc_of_le ht, ← restrict_Ioo_eq_restrict_Ioc]
    refine (hΦ.comp_measurable (by fun_prop : Measurable fun s : ℝ ↦ ((t - s, x), s))
      |>.aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hΦeq x (sub_pos.2 hs.2) (hMg s ⟨hs.1.le, hs.2.le⟩)
  · rw [uIoc_of_le ht, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs]
    exact abs_torusDampedSemigroup_le hγ (sub_nonneg.2 hs.2.le) (hMg s ⟨hs.1.le, hs.2.le⟩) x

private lemma integral_exp_mul_sub (μ a b : ℝ) :
    ∫ u in a..b, μ * Real.exp (-μ * (u - a)) = 1 - Real.exp (-μ * (b - a)) := by
  have hderiv (u : ℝ) :
      HasDerivAt (fun r ↦ -Real.exp (-μ * (r - a))) (μ * Real.exp (-μ * (u - a))) u := by
    have h1 : HasDerivAt (fun r ↦ -μ * (r - a)) (-μ) u := by
      simpa using ((hasDerivAt_id u).sub_const a).const_mul (-μ)
    exact h1.exp.neg.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
    ((by fun_prop : Continuous fun u ↦ μ * Real.exp (-μ * (u - a))).intervalIntegrable a b)]
  simp; ring

/-- **Fubini damping-shift identity**: if `v` satisfies the mild equation with shifted damping
`lam + μ` and forcing `g + μ v` on `[0, t] × 𝕋^d`, then `v` satisfies the mild equation with
damping `lam` and forcing `g` at `(t, x)`. -/
theorem torusDuhamel_shift_eq {d : ℕ} {lam μ γ t M₀ M_g M_v : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t)
    {v₀ : UnitAddTorus (Fin d) → ℝ} {g v : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hv₀_m : AEStronglyMeasurable v₀) (hv₀_b : ∀ y, |v₀ y| ≤ M₀)
    (hg_m : Measurable (Function.uncurry g)) (hg_b : ∀ s ∈ Icc 0 t, ∀ y, |g s y| ≤ M_g)
    (hv_m : Measurable (Function.uncurry v)) (hv_b : ∀ s ∈ Icc 0 t, ∀ y, |v s y| ≤ M_v)
    (hv : ∀ s ∈ Icc 0 t, ∀ y,
      v s y = torusDuhamel (lam + μ) γ v₀ (fun r z ↦ g r z + μ * v r z) s y)
    (x : UnitAddTorus (Fin d)) :
    v t x = torusDuhamel lam γ v₀ g t x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa using hv 0 ⟨le_rfl, le_rfl⟩ x
  set h : ℝ → UnitAddTorus (Fin d) → ℝ := fun r z ↦ g r z + μ * v r z
  set M_h : ℝ := M_g + |μ| * M_v
  have hh_m : Measurable (Function.uncurry h) :=
    hg_m.add (measurable_const.mul hv_m)
  have hh_b : ∀ s ∈ Icc 0 t, ∀ y, |h s y| ≤ M_h := fun s hs y ↦
    (abs_add_le _ _).trans (add_le_add (hg_b s hs y)
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_b s hs y) (abs_nonneg _)))
  have hv₀_int : Integrable v₀ :=
    (integrable_const M₀).mono' hv₀_m
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hv₀_b y)
  have hh_int (s : ℝ) (hs : s ∈ Icc 0 t) : Integrable (h s) :=
    (integrable_const M_h).mono'
      (hh_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hh_b s hs y)
  have hg_int (s : ℝ) (hs : s ∈ Icc 0 t) : Integrable (g s) :=
    (integrable_const M_g).mono'
      (hg_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hg_b s hs y)
  have hv_int (s : ℝ) (hs : s ∈ Icc 0 t) : Integrable (v s) :=
    (integrable_const M_v).mono'
      (hv_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hv_b s hs y)
  -- Step 1: expand `S_{t-u}^{λ,γ} (v u) x` for `u ∈ (0, t)` via `hv` and Fubini in `(y, s)`.
  obtain ⟨Φh, hΦh, hΦh_eq⟩ := exists_stronglyMeasurable_torusDampedSemigroup (lam + μ) γ hγ hh_m
  have hstep1 (u : ℝ) (hu : u ∈ Ioo 0 t) :
      torusDampedSemigroup lam γ (t - u) (v u) x =
        Real.exp (-μ * u) * torusDampedSemigroup lam γ t v₀ x +
          ∫ s in (0 : ℝ)..u,
            Real.exp (-μ * (u - s)) * torusDampedSemigroup lam γ (t - s) (h s) x := by
    have htu : 0 < t - u := sub_pos.2 hu.2
    have hvu_eq : v u = torusDampedSemigroup (lam + μ) γ u v₀ +
        fun y ↦ ∫ s in (0 : ℝ)..u, torusDampedSemigroup (lam + μ) γ (u - s) (h s) y :=
      funext fun y ↦ hv u ⟨hu.1.le, hu.2.le⟩ y
    have h1_int : Integrable (torusDampedSemigroup (lam + μ) γ u v₀) :=
      (continuous_torusDampedSemigroup_space hγ hu.1 hv₀_int).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have h2_int : Integrable fun y ↦
        ∫ s in (0 : ℝ)..u, torusDampedSemigroup (lam + μ) γ (u - s) (h s) y := by
      have hsub : (fun y ↦ ∫ s in (0 : ℝ)..u, torusDampedSemigroup (lam + μ) γ (u - s) (h s) y) =
          v u - torusDampedSemigroup (lam + μ) γ u v₀ := by
        funext y; simp [hvu_eq]
      rw [hsub]; exact (hv_int u ⟨hu.1.le, hu.2.le⟩).sub h1_int
    rw [hvu_eq, torusDampedSemigroup_add_fun hγ h1_int h2_int]
    congr 1
    · rw [show torusDampedSemigroup (lam + μ) γ u v₀ =
          Real.exp (-μ * u) • torusDampedSemigroup lam γ u v₀ from
        funext fun y ↦ torusDampedSemigroup_add_lam lam μ γ hu.1.le v₀ y,
        torusDampedSemigroup_smul, torusDampedSemigroup_add hγ htu.le hu.1.le hv₀_int,
        sub_add_cancel]
    · rw [torusDampedSemigroup_pos htu]
      set Ktu : C(UnitAddTorus (Fin d), ℝ) :=
        ⟨fun y ↦ UnitAddTorus.torusHeatKernel d (γ * (t - u) / 2) (x - y),
          (UnitAddTorus.continuous_torusHeatKernel (by positivity)).comp
            (continuous_const.sub continuous_id)⟩
      have hprod : Integrable (fun p : UnitAddTorus (Fin d) × ℝ ↦
          UnitAddTorus.torusHeatKernel d (γ * (t - u) / 2) (x - p.1) *
            torusDampedSemigroup (lam + μ) γ (u - p.2) (h p.2) p.1)
          (volume.prod (volume.restrict (Ioc 0 u))) := by
        have hmeas : AEStronglyMeasurable (fun p : UnitAddTorus (Fin d) × ℝ ↦
            UnitAddTorus.torusHeatKernel d (γ * (t - u) / 2) (x - p.1) *
              torusDampedSemigroup (lam + μ) γ (u - p.2) (h p.2) p.1)
            (volume.prod (volume.restrict (Ioc 0 u))) := by
          rw [← restrict_Ioo_eq_restrict_Ioc]
          refine ((Ktu.continuous.comp continuous_fst).aestronglyMeasurable.mul
            (hΦh.comp_measurable (by fun_prop : Measurable fun p : UnitAddTorus (Fin d) × ℝ ↦
              ((u - p.2, p.1), p.2))).aestronglyMeasurable).congr ?_
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae
            (ae_restrict_mem measurableSet_Ioo)] with ⟨y, s⟩ hs
          dsimp only at hs
          change Ktu y * Φh ((u - s, y), s) = _
          rw [hΦh_eq y (sub_pos.2 hs.2) (hh_b s ⟨hs.1.le, hs.2.le.trans hu.2.le⟩)]; rfl
        have hC : Integrable (fun _ : UnitAddTorus (Fin d) × ℝ ↦
            ‖Ktu‖ * (Real.exp (|lam + μ| * u) * M_h))
            (volume.prod (volume.restrict (Ioc 0 u))) := integrable_const _
        refine hC.mono' hmeas ?_
        rw [← restrict_Ioo_eq_restrict_Ioc]
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae
          (ae_restrict_mem measurableSet_Ioo)] with ⟨y, s⟩ hs
        dsimp only at hs
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul (Ktu.norm_coe_le_norm y) ?_ (abs_nonneg _) (norm_nonneg _)
        refine (abs_torusDampedSemigroup_le hγ (sub_nonneg.2 hs.2.le)
          (hh_b s ⟨hs.1.le, hs.2.le.trans hu.2.le⟩) y).trans ?_
        have hM_h0 : 0 ≤ M_h := (abs_nonneg _).trans (hh_b 0 ⟨le_rfl, ht_pos.le⟩ 0)
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hM_h0
        calc -(lam + μ) * (u - s) ≤ |-(lam + μ) * (u - s)| := le_abs_self _
          _ = |lam + μ| * (u - s) := by rw [abs_mul, abs_neg, abs_of_pos (sub_pos.2 hs.2)]
          _ ≤ |lam + μ| * u := mul_le_mul_of_nonneg_left (by linarith [hs.1]) (abs_nonneg _)
      have hswap : ∫ y : UnitAddTorus (Fin d), ∫ s in Ioc 0 u,
            UnitAddTorus.torusHeatKernel d (γ * (t - u) / 2) (x - y) *
              torusDampedSemigroup (lam + μ) γ (u - s) (h s) y =
          ∫ s in Ioc 0 u, ∫ y : UnitAddTorus (Fin d),
            UnitAddTorus.torusHeatKernel d (γ * (t - u) / 2) (x - y) *
              torusDampedSemigroup (lam + μ) γ (u - s) (h s) y :=
        integral_integral_swap hprod
      simp_rw [intervalIntegral.integral_of_le hu.1.le]
      rw [show (∫ y : UnitAddTorus (Fin d),
            UnitAddTorus.torusHeatKernel d (γ * (t - u) / 2) (x - y) *
              ∫ s in Ioc 0 u, torusDampedSemigroup (lam + μ) γ (u - s) (h s) y) =
          ∫ y : UnitAddTorus (Fin d), ∫ s in Ioc 0 u,
            UnitAddTorus.torusHeatKernel d (γ * (t - u) / 2) (x - y) *
              torusDampedSemigroup (lam + μ) γ (u - s) (h s) y from
        integral_congr_ae (ae_of_all _ fun y ↦ (integral_const_mul _ _).symm),
        hswap, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s ⟨hs0, hsu⟩ ↦ ?_
      have hs_mem : s ∈ Icc 0 t := ⟨hs0.le, hsu.trans hu.2.le⟩
      rw [← torusDampedSemigroup_pos htu,
        show torusDampedSemigroup (lam + μ) γ (u - s) (h s) =
          Real.exp (-μ * (u - s)) • torusDampedSemigroup lam γ (u - s) (h s) from
          funext fun y ↦ torusDampedSemigroup_add_lam lam μ γ (sub_nonneg.2 hsu) (h s) y,
        torusDampedSemigroup_smul, torusDampedSemigroup_add hγ htu.le (sub_nonneg.2 hsu)
          (hh_int s hs_mem), show t - u + (u - s) = t - s by ring]
  -- Step 2: integrate `μ * S_{t-u}^{λ,γ} (v u) x` over `u ∈ (0, t)` and swap `∫ du ∫ ds`.
  have hL_int := intervalIntegrable_torusDampedSemigroup (lam := lam) hγ ht_pos.le hv_m hv_b x
  have hR1_int : IntervalIntegrable (fun u : ℝ ↦
      Real.exp (-μ * u) * torusDampedSemigroup lam γ t v₀ x) volume 0 t :=
    (by fun_prop : Continuous _).intervalIntegrable 0 t
  have hS_h_int := intervalIntegrable_torusDampedSemigroup (lam := lam) hγ ht_pos.le hh_m hh_b x
  have htri_int : Integrable (fun p : ℝ × ℝ ↦
      if p.2 < p.1 then
        Real.exp (-μ * (p.1 - p.2)) * torusDampedSemigroup lam γ (t - p.2) (h p.2) x
      else 0) ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
    have hM_h0 : 0 ≤ M_h := (abs_nonneg _).trans (hh_b 0 ⟨le_rfl, ht_pos.le⟩ 0)
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        if p.2 < p.1 then
          Real.exp (-μ * (p.1 - p.2)) * torusDampedSemigroup lam γ (t - p.2) (h p.2) x
        else 0) ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
      have hopen : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
        (isOpen_lt continuous_snd continuous_fst).measurableSet
      have hfg : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
          Real.exp (-μ * (p.1 - p.2)) * torusDampedSemigroup lam γ (t - p.2) (h p.2) x)
          ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) :=
        (by fun_prop : Measurable fun p : ℝ × ℝ ↦
          Real.exp (-μ * (p.1 - p.2))).stronglyMeasurable.aestronglyMeasurable.mul
          (hS_h_int.1.aestronglyMeasurable.comp_snd)
      exact AEStronglyMeasurable.piecewise hopen.nullMeasurableSet hfg.restrict
        aestronglyMeasurable_const
    refine (integrable_const (Real.exp (|μ| * t) * (Real.exp (|lam| * t) * M_h))).mono' hmeas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with ⟨u, s⟩ hu hs
    dsimp only at hu hs ⊢
    split_ifs with hsu
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul (Real.exp_le_exp.2 ?_) ((abs_torusDampedSemigroup_le hγ
        (sub_nonneg.2 hs.2) (hh_b s ⟨hs.1.le, hs.2⟩) x).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hM_h0)) (abs_nonneg _) (by positivity)
      · calc -μ * (u - s) ≤ |-μ * (u - s)| := le_abs_self _
          _ = |μ| * (u - s) := by rw [abs_mul, abs_neg, abs_of_pos (sub_pos.2 hsu)]
          _ ≤ |μ| * t := mul_le_mul_of_nonneg_left (by linarith [hu.2, hs.1]) (abs_nonneg _)
      · calc -lam * (t - s) ≤ |-lam * (t - s)| := le_abs_self _
          _ = |lam| * (t - s) := by rw [abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.2 hs.2)]
          _ ≤ |lam| * t := mul_le_mul_of_nonneg_left (by linarith [hs.1]) (abs_nonneg _)
    · rw [norm_zero]; positivity
  have hdouble :
      ∫ u in (0 : ℝ)..t,
        ∫ s in (0 : ℝ)..u, Real.exp (-μ * (u - s)) * torusDampedSemigroup lam γ (t - s) (h s) x =
      ∫ s in (0 : ℝ)..t,
        (∫ u in s..t, Real.exp (-μ * (u - s))) * torusDampedSemigroup lam γ (t - s) (h s) x := by
    have hL : ∫ u in (0 : ℝ)..t,
        ∫ s in (0 : ℝ)..u, Real.exp (-μ * (u - s)) * torusDampedSemigroup lam γ (t - s) (h s) x =
      ∫ u in Ioc 0 t, ∫ s in Ioc 0 t,
        if s < u then Real.exp (-μ * (u - s)) * torusDampedSemigroup lam γ (t - s) (h s) x
        else 0 := by
      rw [intervalIntegral.integral_of_le ht_pos.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hset : Ioo 0 u = Ioc 0 t ∩ Iio u := by
        ext s
        simp only [mem_Ioo, mem_inter_iff, mem_Ioc, mem_Iio]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le.trans hu.2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [intervalIntegral.integral_of_le hu.1.le, ← restrict_Ioo_eq_restrict_Ioc, hset,
        ← setIntegral_indicator measurableSet_Iio]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      by_cases hsu : s < u <;> simp [hsu]
    have hR : ∫ s in Ioc 0 t, ∫ u in Ioc 0 t,
        (if s < u then Real.exp (-μ * (u - s)) * torusDampedSemigroup lam γ (t - s) (h s) x
        else 0) =
      ∫ s in (0 : ℝ)..t,
        (∫ u in s..t, Real.exp (-μ * (u - s))) * torusDampedSemigroup lam γ (t - s) (h s) x := by
      rw [intervalIntegral.integral_of_le ht_pos.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hset : Ioc s t = Ioc 0 t ∩ Ioi s := by
        ext u
        simp only [mem_Ioc, mem_inter_iff, mem_Ioi]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨hs.1.trans h1, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
      rw [intervalIntegral.integral_of_le hs.2, ← integral_mul_const, hset,
        ← setIntegral_indicator measurableSet_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      by_cases hsu : s < u <;> simp [hsu]
    rw [hL, integral_integral_swap htri_int, hR]
  have hR2_int : IntervalIntegrable (fun u : ℝ ↦
      ∫ s in (0 : ℝ)..u, Real.exp (-μ * (u - s)) * torusDampedSemigroup lam γ (t - s) (h s) x)
      volume 0 t := by
    have heq : (fun u ↦ torusDampedSemigroup lam γ (t - u) (v u) x -
        Real.exp (-μ * u) * torusDampedSemigroup lam γ t v₀ x) =ᵐ[volume.restrict (Ioc 0 t)]
      fun u ↦ ∫ s in (0 : ℝ)..u,
        Real.exp (-μ * (u - s)) * torusDampedSemigroup lam γ (t - s) (h s) x := by
      rw [← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      linarith [hstep1 u hu]
    exact (hL_int.sub hR1_int).congr_ae (by rwa [uIoc_of_le ht_pos.le])
  have hmain :
      μ * ∫ u in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - u) (v u) x =
        (torusDampedSemigroup lam γ t v₀ x - torusDampedSemigroup (lam + μ) γ t v₀ x) +
          ((∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (h s) x) -
            ∫ s in (0 : ℝ)..t, torusDampedSemigroup (lam + μ) γ (t - s) (h s) x) := by
    have hint_eq : ∫ u in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - u) (v u) x =
        (∫ u in (0 : ℝ)..t, Real.exp (-μ * u) * torusDampedSemigroup lam γ t v₀ x) +
          ∫ u in (0 : ℝ)..t,
            ∫ s in (0 : ℝ)..u,
              Real.exp (-μ * (u - s)) * torusDampedSemigroup lam γ (t - s) (h s) x := by
      rw [← intervalIntegral.integral_add hR1_int hR2_int]
      refine intervalIntegral.integral_congr_ae_restrict ?_
      rw [uIoc_of_le ht_pos.le, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu using hstep1 u hu
    rw [hint_eq, mul_add, hdouble]
    congr 1
    · rw [intervalIntegral.integral_mul_const, ← mul_assoc, ← intervalIntegral.integral_const_mul]
      have h0 : ∫ u in (0 : ℝ)..t, μ * Real.exp (-μ * u) = 1 - Real.exp (-μ * t) := by
        simpa using integral_exp_mul_sub μ 0 t
      rw [h0, torusDampedSemigroup_add_lam lam μ γ ht_pos.le v₀ x]; ring
    · have hS_h_shift :=
        intervalIntegrable_torusDampedSemigroup (lam := lam + μ) hγ ht_pos.le hh_m hh_b x
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hS_h_int hS_h_shift]
      refine intervalIntegral.integral_congr_ae_restrict ?_
      rw [uIoc_of_le ht_pos.le, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [← mul_assoc, ← intervalIntegral.integral_const_mul, integral_exp_mul_sub,
        torusDampedSemigroup_add_lam lam μ γ (sub_nonneg.2 hs.2.le) (h s) x]
      ring
  have hsplit_h :
      ∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (h s) x =
        (∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (g s) x) +
          μ * ∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (v s) x := by
    have hg_I := intervalIntegrable_torusDampedSemigroup (lam := lam) hγ ht_pos.le hg_m hg_b x
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hg_I (hL_int.const_mul μ)]
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le ht_pos.le, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsm : h s = g s + μ • v s := rfl
    rw [hsm, torusDampedSemigroup_add_fun hγ (hg_int s ⟨hs.1.le, hs.2.le⟩)
      ((hv_int s ⟨hs.1.le, hs.2.le⟩).smul μ), torusDampedSemigroup_smul]
  have hvt := hv t ⟨ht_pos.le, le_rfl⟩ x
  rw [torusDuhamel_def] at hvt ⊢
  linarith

/-- Equivalence form of the damping-shift identity on `[0, τ] × 𝕋^d`. -/
theorem torusDuhamel_shift_iff {d : ℕ} {lam μ γ τ M₀ M_g M_v : ℝ} (hγ : 0 < γ)
    {v₀ : UnitAddTorus (Fin d) → ℝ} {g v : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hv₀_m : AEStronglyMeasurable v₀) (hv₀_b : ∀ y, |v₀ y| ≤ M₀)
    (hg_m : Measurable (Function.uncurry g)) (hg_b : ∀ s ∈ Icc 0 τ, ∀ y, |g s y| ≤ M_g)
    (hv_m : Measurable (Function.uncurry v)) (hv_b : ∀ s ∈ Icc 0 τ, ∀ y, |v s y| ≤ M_v) :
    (∀ t ∈ Icc 0 τ, ∀ x, v t x = torusDuhamel (lam + μ) γ v₀ (fun r z ↦ g r z + μ * v r z) t x) ↔
      (∀ t ∈ Icc 0 τ, ∀ x, v t x = torusDuhamel lam γ v₀ g t x) := by
  constructor
  · intro h t ht x
    exact torusDuhamel_shift_eq hγ ht.1 hv₀_m hv₀_b hg_m
      (fun s hs ↦ hg_b s ⟨hs.1, hs.2.trans ht.2⟩) hv_m
      (fun s hs ↦ hv_b s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ h s ⟨hs.1, hs.2.trans ht.2⟩) x
  · intro h t ht x
    have hg'_m : Measurable (Function.uncurry fun r z ↦ g r z + μ * v r z) :=
      hg_m.add (hv_m.const_mul μ)
    have hg'_b : ∀ s ∈ Icc 0 t, ∀ y, |g s y + μ * v s y| ≤ M_g + |μ| * M_v :=
      fun s hs y ↦ (abs_add_le _ _).trans (add_le_add (hg_b s ⟨hs.1, hs.2.trans ht.2⟩ y)
        (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hv_b s ⟨hs.1, hs.2.trans ht.2⟩ y) (abs_nonneg _)))
    exact torusDuhamel_shift_eq (lam := lam + μ) (μ := -μ) hγ ht.1 hv₀_m hv₀_b hg'_m hg'_b
      hv_m (fun s hs ↦ hv_b s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs y ↦ by
        have := h s ⟨hs.1, hs.2.trans ht.2⟩ y
        simpa [add_assoc, add_neg_cancel, add_zero, neg_mul] using this) x

/-! ### 4. Uniform Bounds, Modulus of Continuity, and Joint Continuity of Mild Solutions -/

/-- Sharp exponential-decay uniform bound on `torusDuhamel lam γ v₀ g t x` for `lam > 0`, `γ > 0`,
and `t ≥ 0`. -/
theorem abs_torusDuhamel_le {d : ℕ} {lam γ t M₀ M_g : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    (ht : 0 ≤ t) {v₀ : UnitAddTorus (Fin d) → ℝ} {g : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hv₀ : ∀ y, |v₀ y| ≤ M₀) (hg : ∀ s ∈ Icc 0 t, ∀ y, |g s y| ≤ M_g)
    (x : UnitAddTorus (Fin d)) :
    |torusDuhamel lam γ v₀ g t x| ≤
      Real.exp (-lam * t) * M₀ + (1 - Real.exp (-lam * t)) / lam * M_g := by
  rw [torusDuhamel_def]
  refine (abs_add_le _ _).trans (add_le_add (abs_torusDampedSemigroup_le hγ ht hv₀ x) ?_)
  have hI : ‖∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (g s) x‖ ≤
      ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * M_g := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht ?_
      ((by fun_prop : Continuous fun s ↦ Real.exp (-lam * (t - s)) * M_g).intervalIntegrable 0 t)
    filter_upwards with s hs
    rw [Real.norm_eq_abs]
    exact abs_torusDampedSemigroup_le hγ (sub_nonneg.2 hs.2) (hg s ⟨hs.1.le, hs.2⟩) x
  have heval : ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) = (1 - Real.exp (-lam * t)) / lam := by
    have hderiv (s : ℝ) :
        HasDerivAt (fun r ↦ Real.exp (-lam * (t - r)) / lam) (Real.exp (-lam * (t - s))) s := by
      have h1 : HasDerivAt (fun r ↦ -lam * (t - r)) lam s := by
        simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-lam)
      exact (h1.exp.div_const lam).congr_deriv (by field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      ((by fun_prop : Continuous fun s ↦ Real.exp (-lam * (t - s))).intervalIntegrable 0 t)]
    simp [sub_div]
  rw [← Real.norm_eq_abs]
  exact hI.trans_eq (by rw [intervalIntegral.integral_mul_const, heval])

/-- Time-independent uniform bound `|torusDuhamel lam γ v₀ g t x| ≤ M₀ + M_g / lam`. -/
theorem abs_torusDuhamel_le_add_div {d : ℕ} {lam γ t M₀ M_g : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    (ht : 0 ≤ t) {v₀ : UnitAddTorus (Fin d) → ℝ} {g : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hv₀ : ∀ y, |v₀ y| ≤ M₀) (hg : ∀ s ∈ Icc 0 t, ∀ y, |g s y| ≤ M_g)
    (x : UnitAddTorus (Fin d)) :
    |torusDuhamel lam γ v₀ g t x| ≤ M₀ + M_g / lam := by
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hv₀ 0)
  have hMg : 0 ≤ M_g := (abs_nonneg _).trans (hg 0 ⟨le_rfl, ht⟩ 0)
  have hexp_le : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h1 : Real.exp (-lam * t) * M₀ ≤ M₀ := mul_le_of_le_one_left hM₀ hexp_le
  have h2 : (1 - Real.exp (-lam * t)) / lam * M_g ≤ M_g / lam := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left hMg (by linarith [Real.exp_pos (-lam * t)])) hlam.le
  exact (abs_torusDuhamel_le hlam hγ ht hv₀ hg x).trans (add_le_add h1 h2)

private lemma exists_integral_abs_heatKernel_sub_time_le (d : ℕ) :
    ∃ C > 0, ∀ a b : ℝ, 0 < a → a ≤ b →
      ∫ w : EuclideanSpace ℝ (Fin d), |TauCeti.heatKernel b w - TauCeti.heatKernel a w| ≤
        C * Real.log (b / a) := by
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    TauCeti.exists_norm_rpow_mul_heatKernel_le (E := EuclideanSpace ℝ (Fin d))
      (α := 2) (by norm_num)
  refine ⟨C₂ / 4 + (d : ℝ) / 2, by positivity, fun a b ha hab ↦ ?_⟩
  rcases hab.eq_or_lt with rfl | hab
  · simp [div_self ha.ne']
  set G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun r w ↦
    (C₂ / (4 * r)) * TauCeti.heatKernel (2 * r) w + ((d : ℝ) / (2 * r)) * TauCeti.heatKernel r w
  have hpt (w : EuclideanSpace ℝ (Fin d)) :
      |TauCeti.heatKernel b w - TauCeti.heatKernel a w| ≤ ∫ r in Ioc a b, G r w := by
    have hderiv (r : ℝ) (hr : r ∈ uIcc a b) :
        HasDerivAt (fun s ↦ TauCeti.heatKernel s w)
          (Δ (TauCeti.heatKernel r : EuclideanSpace ℝ (Fin d) → ℝ) w) r := by
      rw [uIcc_of_le hab.le] at hr
      exact TauCeti.hasDerivAt_heatKernel (ha.trans_le hr.1) w
    have hcont : ContinuousOn
        (fun r ↦ Δ (TauCeti.heatKernel r : EuclideanSpace ℝ (Fin d) → ℝ) w) (Icc a b) := by
      have heq : (fun r ↦ Δ (TauCeti.heatKernel r : EuclideanSpace ℝ (Fin d) → ℝ) w) =
          fun r ↦ (‖w‖ ^ 2 / (4 * r ^ 2) - (d : ℝ) / (2 * r)) *
            ((4 * π * r) ^ (-(d : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (4 * r))) := funext fun r ↦ by
        rw [TauCeti.laplacian_heatKernel, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
      rw [heq]
      refine ((ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ by
          have : 0 < r := ha.trans_le hr.1; positivity).sub
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ by
          have : 0 < r := ha.trans_le hr.1; positivity)).mul
        ((ContinuousOn.rpow_const (by fun_prop) fun r hr ↦ Or.inl (by
          have : 0 < r := ha.trans_le hr.1; positivity)).mul
          (Real.continuous_exp.comp_continuousOn
            (ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ by
              have : 0 < r := ha.trans_le hr.1; positivity)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc hab.le)
    rw [← hftc, intervalIntegral.integral_of_le hab.le, ← Real.norm_eq_abs]
    have hG_cont : ContinuousOn (fun r ↦ G r w) (Icc a b) := by
      have heq : (fun r ↦ G r w) = fun r ↦
          (C₂ / (4 * r)) *
            ((4 * π * (2 * r)) ^ (-(d : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (4 * (2 * r)))) +
          ((d : ℝ) / (2 * r)) *
            ((4 * π * r) ^ (-(d : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (4 * r))) :=
        funext fun r ↦ by simp only [G, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
      rw [heq]
      refine ((ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ by
          have : 0 < r := ha.trans_le hr.1; positivity).mul
        ((ContinuousOn.rpow_const (by fun_prop) fun r hr ↦ Or.inl (by
          have : 0 < r := ha.trans_le hr.1; positivity)).mul
          (Real.continuous_exp.comp_continuousOn
            (ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ by
              have : 0 < r := ha.trans_le hr.1; positivity)))).add
        ((ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ by
          have : 0 < r := ha.trans_le hr.1; positivity).mul
        ((ContinuousOn.rpow_const (by fun_prop) fun r hr ↦ Or.inl (by
          have : 0 < r := ha.trans_le hr.1; positivity)).mul
          (Real.continuous_exp.comp_continuousOn
            (ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦ by
              have : 0 < r := ha.trans_le hr.1; positivity))))
    refine norm_integral_le_of_norm_le (hG_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : 0 < r := ha.trans hr.1
    rw [Real.norm_eq_abs, TauCeti.laplacian_heatKernel, finrank_euclideanSpace_fin, abs_mul,
      abs_of_pos (TauCeti.heatKernel_pos hr0 w)]
    have h1 : |‖w‖ ^ 2 / (4 * r ^ 2) - (d : ℝ) / (2 * r)| ≤
        ‖w‖ ^ 2 / (4 * r ^ 2) + (d : ℝ) / (2 * r) :=
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
    have h2 : ‖w‖ ^ 2 * TauCeti.heatKernel r w ≤ C₂ * r * TauCeti.heatKernel (2 * r) w := by
      simpa [rpow_two] using hC₂ r hr0 w
    calc |‖w‖ ^ 2 / (4 * r ^ 2) - (d : ℝ) / (2 * r)| * TauCeti.heatKernel r w
        ≤ (‖w‖ ^ 2 / (4 * r ^ 2) + (d : ℝ) / (2 * r)) * TauCeti.heatKernel r w :=
          mul_le_mul_of_nonneg_right h1 (TauCeti.heatKernel_pos hr0 w).le
      _ = (‖w‖ ^ 2 * TauCeti.heatKernel r w) / (4 * r ^ 2) +
            ((d : ℝ) / (2 * r)) * TauCeti.heatKernel r w := by ring
      _ ≤ (C₂ * r * TauCeti.heatKernel (2 * r) w) / (4 * r ^ 2) +
            ((d : ℝ) / (2 * r)) * TauCeti.heatKernel r w := by gcongr
      _ = G r w := by simp only [G]; field_simp
  have hG_prod : Integrable (Function.uncurry G) ((volume.restrict (Ioc a b)).prod volume) := by
    have hmeas : Measurable (Function.uncurry G) := by
      have hK (c : ℝ) : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          TauCeti.heatKernel (c * p.1) p.2 := by
        rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel (c * p.1) p.2) =
            fun p ↦ (4 * π * (c * p.1)) ^ (-(d : ℝ) / 2) *
              Real.exp (-‖p.2‖ ^ 2 / (4 * (c * p.1))) from
          funext fun p ↦ by rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]]
        fun_prop
      exact ((by fun_prop : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ C₂ / (4 * p.1)).mul
        (hK 2)).add ((by fun_prop : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (d : ℝ) / (2 * p.1)).mul (by simpa using hK (1 : ℝ)))
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr0 : 0 < r := ha.trans hr.1
      have h2r : 0 < 2 * r := mul_pos zero_lt_two hr0
      exact ((TauCeti.integrable_heatKernel h2r).const_mul (C₂ / (4 * r))).add
        ((TauCeti.integrable_heatKernel hr0).const_mul ((d : ℝ) / (2 * r)))
    · have heq : (fun r ↦ ∫ w, ‖G r w‖) =ᵐ[volume.restrict (Ioc a b)]
          fun r ↦ (C₂ / 4 + (d : ℝ) / 2) * r⁻¹ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hr0 : 0 < r := ha.trans hr.1
        have h2r : 0 < 2 * r := mul_pos zero_lt_two hr0
        have hnn (w : EuclideanSpace ℝ (Fin d)) : ‖G r w‖ = G r w :=
          Real.norm_of_nonneg (add_nonneg
            (mul_nonneg (by positivity) (TauCeti.heatKernel_pos h2r w).le)
            (mul_nonneg (by positivity) (TauCeti.heatKernel_pos hr0 w).le))
        simp_rw [hnn, G]
        rw [integral_add ((TauCeti.integrable_heatKernel h2r).const_mul _)
            ((TauCeti.integrable_heatKernel hr0).const_mul _),
          integral_const_mul, integral_const_mul, TauCeti.integral_heatKernel h2r,
          TauCeti.integral_heatKernel hr0, mul_one, mul_one]
        ring
      refine (IntegrableOn.mono_set (ContinuousOn.integrableOn_Icc (by
        refine ContinuousOn.mul continuousOn_const
          (ContinuousOn.inv₀ continuousOn_id fun r hr ↦ ?_)
        exact (ha.trans_le hr.1).ne')) Ioc_subset_Icc_self).congr_fun_ae heq.symm
  calc ∫ w : EuclideanSpace ℝ (Fin d), |TauCeti.heatKernel b w - TauCeti.heatKernel a w|
      ≤ ∫ w : EuclideanSpace ℝ (Fin d), ∫ r in Ioc a b, G r w :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hG_prod.integral_prod_right
          (ae_of_all _ hpt)
    _ = ∫ r in Ioc a b, ∫ w : EuclideanSpace ℝ (Fin d), G r w :=
        (integral_integral_swap hG_prod).symm
    _ = ∫ r in a..b, (C₂ / 4 + (d : ℝ) / 2) * r⁻¹ := by
        rw [intervalIntegral.integral_of_le hab.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
        have hr0 : 0 < r := ha.trans hr.1
        have h2r : 0 < 2 * r := mul_pos zero_lt_two hr0
        simp only [G]
        rw [integral_add ((TauCeti.integrable_heatKernel h2r).const_mul _)
            ((TauCeti.integrable_heatKernel hr0).const_mul _),
          integral_const_mul, integral_const_mul, TauCeti.integral_heatKernel h2r,
          TauCeti.integral_heatKernel hr0, mul_one, mul_one]
        ring
    _ = (C₂ / 4 + (d : ℝ) / 2) * Real.log (b / a) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans hab)]

private lemma exists_integral_abs_heatKernel_sub_space_le (d : ℕ) :
    ∃ C > 0, ∀ r : ℝ, 0 < r → ∀ h : EuclideanSpace ℝ (Fin d),
      ∫ w : EuclideanSpace ℝ (Fin d), |TauCeti.heatKernel r (w + h) - TauCeti.heatKernel r w| ≤
        C * r ^ (-(1 / 2 : ℝ)) * ‖h‖ := by
  obtain ⟨C₁, hC₁⟩ :=
    TauCeti.exists_integral_norm_iteratedFDeriv_heatKernel_le (E := EuclideanSpace ℝ (Fin d)) 1
  refine ⟨max C₁ 1, by positivity, fun r hr h ↦ ?_⟩
  set G : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun q w ↦
    ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel r : EuclideanSpace ℝ (Fin d) → ℝ) (w + q • h)‖ * ‖h‖
  have hpt (w : EuclideanSpace ℝ (Fin d)) :
      |TauCeti.heatKernel r (w + h) - TauCeti.heatKernel r w| ≤ ∫ q in Ioc (0 : ℝ) 1, G q w := by
    have hK := TauCeti.contDiff_heatKernel (E := EuclideanSpace ℝ (Fin d)) r (k := ⊤)
    have hline (q : ℝ) : HasDerivAt (fun s : ℝ ↦ w + s • h) h q := by
      simpa using ((hasDerivAt_id q).smul_const h).const_add w
    have hderiv (q : ℝ) :
        HasDerivAt (fun s : ℝ ↦ TauCeti.heatKernel r (w + s • h))
          (fderiv ℝ (TauCeti.heatKernel r) (w + q • h) h) q :=
      (hK.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt q (hline q)
    have hcont : Continuous fun q : ℝ ↦ fderiv ℝ (TauCeti.heatKernel r) (w + q • h) h :=
      ((hK.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ ↦ hderiv q)
      (hcont.intervalIntegrable 0 1)
    simp only [one_smul, zero_smul, add_zero] at hftc
    rw [← hftc, intervalIntegral.integral_of_le zero_le_one, ← Real.norm_eq_abs]
    have hGc : Continuous fun q : ℝ ↦ G q w :=
      ((hK.continuous_iteratedFDeriv le_top).comp (by fun_prop)).norm.mul continuous_const
    refine norm_integral_le_of_norm_le (hGc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
    filter_upwards with q
    exact (ContinuousLinearMap.le_opNorm _ _).trans_eq
      (by dsimp only [G]; rw [norm_iteratedFDeriv_one])
  have hconst (q : ℝ) : ∫ w : EuclideanSpace ℝ (Fin d), G q w =
      (∫ w : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel r : EuclideanSpace ℝ (Fin d) → ℝ) w‖) * ‖h‖ := by
    simp only [G, integral_mul_const]
    exact congrArg (· * ‖h‖) (integral_add_right_eq_self
      (fun w : EuclideanSpace ℝ (Fin d) ↦
        ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel r : EuclideanSpace ℝ (Fin d) → ℝ) w‖) (q • h))
  have hG_prod :
      Integrable (Function.uncurry G) ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
    have hK := TauCeti.contDiff_heatKernel (E := EuclideanSpace ℝ (Fin d)) r (k := ⊤)
    have hcont : Continuous (Function.uncurry G) :=
      (((hK.continuous_iteratedFDeriv le_top).comp
        (continuous_snd.add (continuous_fst.smul continuous_const))).norm).mul continuous_const
    refine (integrable_prod_iff hcont.aestronglyMeasurable).2 ⟨ae_of_all _ fun q ↦ ?_, ?_⟩
    · exact ((TauCeti.integrable_iteratedFDeriv_heatKernel hr 1).norm.comp_add_right
        (q • h)).mul_const ‖h‖
    · have hconst_norm (q : ℝ) : ∫ w, ‖G q w‖ =
          (∫ w : EuclideanSpace ℝ (Fin d),
            ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel r : EuclideanSpace ℝ (Fin d) → ℝ) w‖) *
            ‖h‖ := by
        have hnn (w : EuclideanSpace ℝ (Fin d)) : ‖G q w‖ = G q w :=
          Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        simp_rw [hnn, hconst]
      simp_rw [Function.uncurry_apply_pair, hconst_norm]; exact integrable_const _
  calc ∫ w : EuclideanSpace ℝ (Fin d), |TauCeti.heatKernel r (w + h) - TauCeti.heatKernel r w|
      ≤ ∫ w : EuclideanSpace ℝ (Fin d), ∫ q in Ioc (0 : ℝ) 1, G q w :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hG_prod.integral_prod_right
          (ae_of_all _ hpt)
    _ = ∫ q in Ioc (0 : ℝ) 1, ∫ w : EuclideanSpace ℝ (Fin d), G q w :=
        (integral_integral_swap hG_prod).symm
    _ = (∫ w : EuclideanSpace ℝ (Fin d),
          ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel r : EuclideanSpace ℝ (Fin d) → ℝ) w‖) * ‖h‖ := by
        simp_rw [hconst]
        rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul]
    _ ≤ (max C₁ 1 * r ^ (-(1 / 2 : ℝ))) * ‖h‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h1 := hC₁ r hr
        rw [Nat.cast_one, neg_div] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

private lemma integral_log_div_sub_le {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∫ u in (0 : ℝ)..s, Real.log ((t - u) / (s - u)) ≤
      (1 + |Real.log t|) * (t - s) + (t - s) * |Real.log (t - s)| := by
  have h1 : IntervalIntegrable (fun u ↦ Real.log (t - u)) volume 0 s := by
    simpa only [sub_self, sub_sub_cancel] using
      (intervalIntegral.intervalIntegrable_log' (a := t) (b := t - s)).comp_sub_left t
  have h2 : IntervalIntegrable (fun u ↦ Real.log (s - u)) volume 0 s := by
    simpa only [sub_self, sub_zero] using
      (intervalIntegral.intervalIntegrable_log' (a := s) (b := 0)).comp_sub_left s
  have heq : ∫ u in (0 : ℝ)..s, Real.log ((t - u) / (s - u)) =
      (∫ u in (0 : ℝ)..s, Real.log (t - u)) - ∫ u in (0 : ℝ)..s, Real.log (s - u) := by
    rw [← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le hs.le, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact Real.log_div (by linarith [hu.2]) (by linarith [hu.2])
  rw [heq, intervalIntegral.integral_comp_sub_left Real.log t,
    intervalIntegral.integral_comp_sub_left Real.log s, integral_log, integral_log]
  simp only [sub_zero, sub_self]
  have hcalc : (t * Real.log t - (t - s) * Real.log (t - s) - t + (t - s)) -
      (s * Real.log s - 0 * Real.log 0 - s + 0) =
      s * Real.log (t / s) + (t - s) * (Real.log t - Real.log (t - s)) := by
    rw [Real.log_div (hs.trans hst).ne' hs.ne']; ring
  rw [hcalc]
  have hlog1 : s * Real.log (t / s) ≤ t - s := by
    have hle := Real.log_le_sub_one_of_pos (div_pos (hs.trans hst) hs)
    have := mul_le_mul_of_nonneg_left hle hs.le
    rw [mul_sub, mul_div_cancel₀ _ hs.ne', mul_one] at this
    exact this
  have hlog2 : Real.log t - Real.log (t - s) ≤ |Real.log t| + |Real.log (t - s)| := by
    linarith [le_abs_self (Real.log t), neg_le_abs (Real.log (t - s))]
  have hlog2' : (t - s) * (Real.log t - Real.log (t - s)) ≤
      (t - s) * (|Real.log t| + |Real.log (t - s)|) :=
    mul_le_mul_of_nonneg_left hlog2 (sub_pos.2 hst).le
  linarith

private lemma abs_torusDampedSemigroup_sub_le_of_lt {d : ℕ} {lam γ Ct Cs a b M : ℝ}
    (hlam : 0 < lam) (hγ : 0 < γ) (hCs0 : 0 < Cs)
    (hCt : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∫ w : EuclideanSpace ℝ (Fin d), |TauCeti.heatKernel b w - TauCeti.heatKernel a w| ≤
        Ct * Real.log (b / a))
    (hCs : ∀ r : ℝ, 0 < r → ∀ h : EuclideanSpace ℝ (Fin d),
      ∫ w : EuclideanSpace ℝ (Fin d), |TauCeti.heatKernel r (w + h) - TauCeti.heatKernel r w| ≤
        Cs * r ^ (-(1 / 2 : ℝ)) * ‖h‖)
    {f : UnitAddTorus (Fin d) → ℝ} (ha : 0 < a) (hab : a < b)
    (hf : AEStronglyMeasurable f) (hM : ∀ z, |f z| ≤ M) (x y : UnitAddTorus (Fin d)) :
    |torusDampedSemigroup lam γ b f x - torusDampedSemigroup lam γ a f y| ≤
      (lam * (b - a) + Ct * Real.log (b / a) +
        Cs * √(2 * d / γ) * a ^ (-(1 / 2 : ℝ)) * dist x y) * M := by
  have hb : 0 < b := ha.trans hab
  have hγa : 0 < γ * a / 2 := div_pos (mul_pos hγ ha) zero_lt_two
  have hγb : 0 < γ * b / 2 := div_pos (mul_pos hγ hb) zero_lt_two
  obtain ⟨x', y', rfl, rfl, hxy⟩ := exists_torusProj_eq_and_norm_sub_le x y
  rw [torusDampedSemigroup_eq_integral_heatKernel_sub hγ hb hf (ae_of_all _ hM) x',
    torusDampedSemigroup_eq_integral_heatKernel_sub hγ ha hf (ae_of_all _ hM) y']
  have hint_f (r : ℝ) (hr : 0 < r) (z₀ : EuclideanSpace ℝ (Fin d)) :
      Integrable fun z : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-lam * r) * (TauCeti.heatKernel (γ * r / 2) (z₀ - z) * f (torusProj z)) := by
    have hγr : 0 < γ * r / 2 := div_pos (mul_pos hγ hr) zero_lt_two
    have hfm : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦ f (torusProj z)) :=
      hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_torusProj d)
    refine (((TauCeti.integrable_heatKernel hγr).comp_sub_left z₀).mul_const M
      |>.const_mul (Real.exp (-lam * r))).mono'
      (aestronglyMeasurable_const.mul
        (((TauCeti.contDiff_heatKernel (γ * r / 2) (k := 0)).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hfm))
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (TauCeti.heatKernel_pos hγr _)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hM _) (TauCeti.heatKernel_pos hγr _).le)
          (Real.exp_pos _).le)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hint_f b hb x') (hint_f a ha y')]
  set Kdiff : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    Real.exp (-lam * b) * TauCeti.heatKernel (γ * b / 2) (x' - z) -
      Real.exp (-lam * a) * TauCeti.heatKernel (γ * a / 2) (y' - z)
  have hKdiff_int : Integrable (fun z ↦ |Kdiff z| * M) :=
    ((((TauCeti.integrable_heatKernel hγb).comp_sub_left x').const_mul _).sub
      (((TauCeti.integrable_heatKernel hγa).comp_sub_left y').const_mul _)).abs.mul_const M
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hbound1 : |∫ z, (Real.exp (-lam * b) * (TauCeti.heatKernel (γ * b / 2) (x' - z) *
      f (torusProj z)) - Real.exp (-lam * a) * (TauCeti.heatKernel (γ * a / 2) (y' - z) *
      f (torusProj z)))| ≤ (∫ z, |Kdiff z|) * M := by
    rw [← Real.norm_eq_abs, ← integral_mul_const]
    refine norm_integral_le_of_norm_le hKdiff_int (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs,
      show Real.exp (-lam * b) * (TauCeti.heatKernel (γ * b / 2) (x' - z) * f (torusProj z)) -
        Real.exp (-lam * a) * (TauCeti.heatKernel (γ * a / 2) (y' - z) * f (torusProj z)) =
        Kdiff z * f (torusProj z) by simp only [Kdiff]; ring, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
  refine hbound1.trans (mul_le_mul_of_nonneg_right ?_ hM0)
  set T1 : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    |Real.exp (-lam * b) - Real.exp (-lam * a)| * TauCeti.heatKernel (γ * b / 2) (x' - z)
  set T2 : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    Real.exp (-lam * a) * |TauCeti.heatKernel (γ * b / 2) (x' - z) -
      TauCeti.heatKernel (γ * a / 2) (x' - z)|
  set T3 : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    Real.exp (-lam * a) * |TauCeti.heatKernel (γ * a / 2) (x' - z) -
      TauCeti.heatKernel (γ * a / 2) (y' - z)|
  have hT1 : Integrable T1 :=
    ((TauCeti.integrable_heatKernel hγb).comp_sub_left x').const_mul _
  have hT2 : Integrable T2 :=
    (((TauCeti.integrable_heatKernel hγb).comp_sub_left x').sub
      ((TauCeti.integrable_heatKernel hγa).comp_sub_left x')).abs.const_mul _
  have hT3 : Integrable T3 :=
    (((TauCeti.integrable_heatKernel hγa).comp_sub_left x').sub
      ((TauCeti.integrable_heatKernel hγa).comp_sub_left y')).abs.const_mul _
  have hT12 : Integrable fun z ↦ T1 z + T2 z := hT1.add hT2
  have htri : ∫ z, |Kdiff z| ≤ (∫ z, T1 z) + (∫ z, T2 z) + ∫ z, T3 z := by
    rw [← integral_add hT1 hT2, ← integral_add hT12 hT3]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (hT12.add hT3)
      (ae_of_all _ fun z ↦ ?_)
    dsimp only
    have hsplit : Kdiff z =
        (Real.exp (-lam * b) - Real.exp (-lam * a)) * TauCeti.heatKernel (γ * b / 2) (x' - z) +
        Real.exp (-lam * a) * (TauCeti.heatKernel (γ * b / 2) (x' - z) -
          TauCeti.heatKernel (γ * a / 2) (x' - z)) +
        Real.exp (-lam * a) * (TauCeti.heatKernel (γ * a / 2) (x' - z) -
          TauCeti.heatKernel (γ * a / 2) (y' - z)) := by simp only [Kdiff]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_of_pos (TauCeti.heatKernel_pos hγb _)]
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hI1 : ∫ z, T1 z ≤ lam * (b - a) := by
    dsimp only [T1]
    rw [integral_const_mul, integral_sub_left_eq_self _ volume x',
      TauCeti.integral_heatKernel hγb, mul_one]
    have hle : Real.exp (-lam * b) ≤ Real.exp (-lam * a) := Real.exp_le_exp.2 (by nlinarith)
    rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub,
      show Real.exp (-lam * a) - Real.exp (-lam * b) =
        Real.exp (-lam * a) * (1 - Real.exp (-(lam * (b - a)))) by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring]
    have h1 : 1 - Real.exp (-(lam * (b - a))) ≤ lam * (b - a) := by
      linarith [Real.add_one_le_exp (-(lam * (b - a)))]
    have h0 : 0 ≤ 1 - Real.exp (-(lam * (b - a))) :=
      sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith))
    exact (mul_le_of_le_one_left h0 (Real.exp_le_one_iff.2 (by nlinarith))).trans h1
  have hI2 : ∫ z, T2 z ≤ Ct * Real.log (b / a) := by
    simp only [T2, integral_const_mul]
    have hsub := integral_sub_left_eq_self
      (fun w ↦ |TauCeti.heatKernel (γ * b / 2) w - TauCeti.heatKernel (γ * a / 2) w|) volume x'
    rw [hsub]
    refine (mul_le_of_le_one_left (integral_nonneg fun _ ↦ abs_nonneg _)
      (Real.exp_le_one_iff.2 (by nlinarith))).trans ?_
    have := hCt (γ * a / 2) (γ * b / 2) hγa
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab.le hγ.le) zero_le_two)
    rwa [show γ * b / 2 / (γ * a / 2) = b / a by field_simp] at this
  have hI3 : ∫ z, T3 z ≤
      Cs * √(2 * d / γ) * a ^ (-(1 / 2 : ℝ)) * dist (torusProj x') (torusProj y') := by
    simp only [T3, integral_const_mul]
    have hsub := integral_sub_left_eq_self
      (fun w ↦ |TauCeti.heatKernel (γ * a / 2) (w + (x' - y')) -
        TauCeti.heatKernel (γ * a / 2) w|) volume y'
    have heq_sub : (fun z ↦ |TauCeti.heatKernel (γ * a / 2) (x' - z) -
        TauCeti.heatKernel (γ * a / 2) (y' - z)|) =
        fun z ↦ |TauCeti.heatKernel (γ * a / 2) ((y' - z) + (x' - y')) -
          TauCeti.heatKernel (γ * a / 2) (y' - z)| := funext fun z ↦ by
      congr 3; abel
    rw [heq_sub, hsub]
    refine (mul_le_of_le_one_left (integral_nonneg fun _ ↦ abs_nonneg _)
      (Real.exp_le_one_iff.2 (by nlinarith))).trans ?_
    have h3 := (hCs (γ * a / 2) hγa (x' - y')).trans
      (mul_le_mul_of_nonneg_left hxy (by positivity))
    refine h3.trans_eq ?_
    have hrpow : (γ * a / 2) ^ (-(1 / 2 : ℝ)) * √d = √(2 * d / γ) * a ^ (-(1 / 2 : ℝ)) := by
      rw [show γ * a / 2 = (γ / 2) * a by ring, mul_rpow (by positivity) ha.le,
        show -(1 / 2 : ℝ) = -((1 : ℝ) / 2) by ring, rpow_neg (by positivity),
        ← sqrt_eq_rpow, ← sqrt_inv, inv_div, mul_right_comm, ← sqrt_mul (by positivity)]
      congr 2; ring
    calc Cs * (γ * a / 2) ^ (-(1 / 2 : ℝ)) * (√d * dist (torusProj x') (torusProj y'))
        = Cs * ((γ * a / 2) ^ (-(1 / 2 : ℝ)) * √d) * dist (torusProj x') (torusProj y') := by
            ring
      _ = _ := by rw [hrpow]; ring
  linarith

/-- **Modulus of continuity for mild solutions** (repaired with the linear `(t - s)` term):
for `lam > 0`, `γ > 0`, `τ ≥ 1`, there exists `C > 0` depending only on `d, τ, γ, lam` such that
for all bounded measurable data `v₀, g` and all `s, t ∈ [1 / τ, τ]` with `s < t`,
`|v t x - v s y| ≤ C * ((t - s) * (1 + |Real.log (t - s)|) + dist x y) * (M_g + M₀)`. -/
theorem exists_abs_torusDuhamel_sub_le (d : ℕ) {lam γ τ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    (hτ : 1 ≤ τ) :
    ∃ C > 0, ∀ {v₀ : UnitAddTorus (Fin d) → ℝ} {g : ℝ → UnitAddTorus (Fin d) → ℝ} {M₀ M_g : ℝ},
      AEStronglyMeasurable v₀ → (∀ z, |v₀ z| ≤ M₀) →
      Measurable (Function.uncurry g) → (∀ r ∈ Icc 0 τ, ∀ z, |g r z| ≤ M_g) →
      ∀ {s t : ℝ}, s ∈ Icc (1 / τ) τ → t ∈ Icc (1 / τ) τ → s < t →
      ∀ x y : UnitAddTorus (Fin d),
        |torusDuhamel lam γ v₀ g t x - torusDuhamel lam γ v₀ g s y| ≤
          C * ((t - s) * (1 + |Real.log (t - s)|) + dist x y) * (M_g + M₀) := by
  obtain ⟨Ct, hCt0, hCt⟩ := exists_integral_abs_heatKernel_sub_time_le d
  obtain ⟨Cs, hCs0, hCs⟩ := exists_integral_abs_heatKernel_sub_space_le d
  have hτ0 : 0 < τ := lt_of_lt_of_le zero_lt_one hτ
  have hlogτ : 0 ≤ Real.log τ := Real.log_nonneg hτ
  set C : ℝ := max (lam * τ + lam + Ct * (τ + 1 + Real.log τ) + 1)
    (2 * Cs * √(2 * d * τ / γ) + 1)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun {v₀ g M₀ M_g} hv₀_m hv₀_b hg_m hg_b {s t} hs ht hst x y ↦ ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs.1
  have ht0 : 0 < t := hs0.trans hst
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hv₀_b 0)
  have hMg : 0 ≤ M_g := (abs_nonneg _).trans (hg_b s ⟨hs0.le, hs.2⟩ 0)
  have hI_t := intervalIntegrable_torusDampedSemigroup (lam := lam) hγ ht0.le hg_m
    (fun r hr ↦ hg_b r ⟨hr.1, hr.2.trans ht.2⟩) x
  have hI_s := intervalIntegrable_torusDampedSemigroup (lam := lam) hγ hs0.le hg_m
    (fun r hr ↦ hg_b r ⟨hr.1, hr.2.trans hs.2⟩) y
  have hsub1 : uIcc 0 s ⊆ uIcc 0 t := by
    rw [uIcc_of_le hs0.le, uIcc_of_le ht0.le]; exact Icc_subset_Icc_right hst.le
  have hsub2 : uIcc s t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hst.le, uIcc_of_le ht0.le]; exact Icc_subset_Icc_left hs0.le
  have hsplit : torusDuhamel lam γ v₀ g t x - torusDuhamel lam γ v₀ g s y =
      (torusDampedSemigroup lam γ t v₀ x - torusDampedSemigroup lam γ s v₀ y) +
      (∫ u in (0 : ℝ)..s, (torusDampedSemigroup lam γ (t - u) (g u) x -
        torusDampedSemigroup lam γ (s - u) (g u) y)) +
      ∫ u in s..t, torusDampedSemigroup lam γ (t - u) (g u) x := by
    rw [torusDuhamel_def, torusDuhamel_def,
      ← intervalIntegral.integral_add_adjacent_intervals (hI_t.mono_set hsub1)
        (hI_t.mono_set hsub2),
      intervalIntegral.integral_sub (hI_t.mono_set hsub1) hI_s]
    ring
  rw [hsplit]
  -- Piece 1: initial datum term
  have hP1 : |torusDampedSemigroup lam γ t v₀ x - torusDampedSemigroup lam γ s v₀ y| ≤
      ((lam + Ct * τ) * (t - s) + Cs * √(2 * d * τ / γ) * dist x y) * M₀ := by
    refine (abs_torusDampedSemigroup_sub_le_of_lt hlam hγ hCs0 hCt hCs hs0 hst hv₀_m hv₀_b
      x y).trans (mul_le_mul_of_nonneg_right ?_ hM₀)
    have hlog_ts : Real.log (t / s) ≤ τ * (t - s) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos ht0 hs0)
      have h2 : t / s - 1 = (t - s) / s := by field_simp
      have h1s : 1 ≤ s * τ := (div_le_iff₀ hτ0).1 hs.1
      have h3 : (t - s) / s ≤ τ * (t - s) := by
        rw [div_le_iff₀ hs0]
        calc t - s = (t - s) * 1 := (mul_one _).symm
          _ ≤ (t - s) * (s * τ) := mul_le_mul_of_nonneg_left h1s (sub_pos.2 hst).le
          _ = τ * (t - s) * s := by ring
      linarith
    have hCt_log : Ct * Real.log (t / s) ≤ Ct * (τ * (t - s)) :=
      mul_le_mul_of_nonneg_left hlog_ts hCt0.le
    have hs_inv : s ^ (-(1 / 2 : ℝ)) ≤ √τ := by
      rw [show -(1 / 2 : ℝ) = -((1 : ℝ) / 2) by ring, rpow_neg hs0.le, ← sqrt_eq_rpow,
        ← sqrt_inv]
      refine Real.sqrt_le_sqrt ?_
      rw [inv_le_comm₀ hs0 hτ0, inv_eq_one_div]
      exact hs.1
    have hsqrt_mul : √(2 * d / γ) * √τ = √(2 * d * τ / γ) := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    have hsp : Cs * √(2 * d / γ) * s ^ (-(1 / 2 : ℝ)) * dist x y ≤
        Cs * √(2 * d * τ / γ) * dist x y := by
      calc Cs * √(2 * d / γ) * s ^ (-(1 / 2 : ℝ)) * dist x y
          ≤ Cs * √(2 * d / γ) * √τ * dist x y := by gcongr
        _ = Cs * (√(2 * d / γ) * √τ) * dist x y := by ring
        _ = Cs * √(2 * d * τ / γ) * dist x y := by rw [hsqrt_mul]
    linarith [show (lam + Ct * τ) * (t - s) = lam * (t - s) + Ct * (τ * (t - s)) by ring]
  -- Piece 2: Duhamel integral on `[0, s]`
  have hP2 : |∫ u in (0 : ℝ)..s, (torusDampedSemigroup lam γ (t - u) (g u) x -
      torusDampedSemigroup lam γ (s - u) (g u) y)| ≤
      ((lam * τ + Ct * (1 + Real.log τ)) * (t - s) + Ct * (t - s) * |Real.log (t - s)| +
        2 * Cs * √(2 * d * τ / γ) * dist x y) * M_g := by
    have hdom_log : IntervalIntegrable (fun u ↦ Real.log ((t - u) / (s - u))) volume 0 s := by
      have hlt : IntervalIntegrable (fun u ↦ Real.log (t - u)) volume 0 s := by
        simpa only [sub_self, sub_sub_cancel] using
          (intervalIntegral.intervalIntegrable_log' (a := t) (b := t - s)).comp_sub_left t
      have hls : IntervalIntegrable (fun u ↦ Real.log (s - u)) volume 0 s := by
        simpa only [sub_self, sub_zero] using
          (intervalIntegral.intervalIntegrable_log' (a := s) (b := 0)).comp_sub_left s
      refine (hlt.sub hls).congr_ae ?_
      rw [uIoc_of_le hs0.le, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact (Real.log_div (by linarith [hu.2]) (by linarith [hu.2])).symm
    have hdom_pow : IntervalIntegrable (fun u ↦ (s - u) ^ (-(1 / 2 : ℝ))) volume 0 s := by
      simpa only [sub_self, sub_zero] using
        (intervalIntegral.intervalIntegrable_rpow' (a := s) (b := 0)
          (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left s
    have hdom_int : IntervalIntegrable (fun u ↦
        (lam * (t - s) + Ct * Real.log ((t - u) / (s - u)) +
          Cs * √(2 * d / γ) * (s - u) ^ (-(1 / 2 : ℝ)) * dist x y) * M_g) volume 0 s :=
      ((intervalIntegrable_const.add (hdom_log.const_mul Ct)).add
        ((hdom_pow.const_mul (Cs * √(2 * d / γ))).mul_const (dist x y))).mul_const M_g
    have hI2 : |∫ u in (0 : ℝ)..s, (torusDampedSemigroup lam γ (t - u) (g u) x -
        torusDampedSemigroup lam γ (s - u) (g u) y)| ≤
        ∫ u in (0 : ℝ)..s, (lam * (t - s) + Ct * Real.log ((t - u) / (s - u)) +
          Cs * √(2 * d / γ) * (s - u) ^ (-(1 / 2 : ℝ)) * dist x y) * M_g := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hs0.le ?_ hdom_int
      rw [← ae_restrict_iff' measurableSet_Ioc, ← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.norm_eq_abs]
      have hgu_m : AEStronglyMeasurable (g u) :=
        (hg_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      have h := abs_torusDampedSemigroup_sub_le_of_lt hlam hγ hCs0 hCt hCs
        (sub_pos.2 hu.2) (by linarith : s - u < t - u) hgu_m
        (hg_b u ⟨hu.1.le, hu.2.le.trans hs.2⟩) x y
      rwa [show t - u - (s - u) = t - s by ring] at h
    refine hI2.trans ?_
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add (intervalIntegrable_const.add (hdom_log.const_mul Ct))
        ((hdom_pow.const_mul _).mul_const _),
      intervalIntegral.integral_add intervalIntegrable_const (hdom_log.const_mul Ct),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_right ?_ hMg
    have hpow_eval : ∫ u in (0 : ℝ)..s, (s - u) ^ (-(1 / 2 : ℝ)) = 2 * √s := by
      rw [intervalIntegral.integral_comp_sub_left (fun r ↦ r ^ (-(1 / 2 : ℝ))) s, sub_zero,
        sub_self, integral_rpow (Or.inl (by norm_num))]
      rw [zero_rpow (by norm_num), sub_zero, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        ← sqrt_eq_rpow]
      ring
    have hlogt : |Real.log t| ≤ Real.log τ := by
      rw [abs_le]
      exact ⟨by
        have := Real.log_le_log (by positivity) ht.1
        rwa [one_div, Real.log_inv] at this, Real.log_le_log ht0 ht.2⟩
    have hlog_est : Ct * ∫ u in (0 : ℝ)..s, Real.log ((t - u) / (s - u)) ≤
        Ct * ((1 + Real.log τ) * (t - s) + (t - s) * |Real.log (t - s)|) :=
      mul_le_mul_of_nonneg_left ((integral_log_div_sub_le hs0 hst).trans (by gcongr)) hCt0.le
    have hsp_est : Cs * √(2 * d / γ) * (∫ u in (0 : ℝ)..s, (s - u) ^ (-(1 / 2 : ℝ))) * dist x y ≤
        2 * Cs * √(2 * d * τ / γ) * dist x y := by
      rw [hpow_eval]
      have hsqrt_le : √(2 * d / γ) * √s ≤ √(2 * d * τ / γ) := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (by
          rw [show 2 * d / γ * s = 2 * d * s / γ by ring]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs.2 (by positivity)) hγ.le)
      calc Cs * √(2 * d / γ) * (2 * √s) * dist x y
          = 2 * Cs * (√(2 * d / γ) * √s) * dist x y := by ring
        _ ≤ 2 * Cs * √(2 * d * τ / γ) * dist x y := by gcongr
    have hlam_s : s * (lam * (t - s)) ≤ lam * τ * (t - s) := by
      rw [← mul_assoc, mul_comm s lam]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2 hlam.le) (sub_pos.2 hst).le
    linarith
  -- Piece 3: Duhamel integral on `[s, t]`
  have hP3 : |∫ u in s..t, torusDampedSemigroup lam γ (t - u) (g u) x| ≤ (t - s) * M_g := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le hst.le ?_
      (intervalIntegrable_const (c := M_g))).trans_eq (by simp)
    filter_upwards with u hu
    rw [Real.norm_eq_abs]
    exact (abs_torusDampedSemigroup_le hγ (sub_nonneg.2 hu.2)
      (hg_b u ⟨hs0.le.trans hu.1.le, hu.2.trans ht.2⟩) x).trans
      (mul_le_of_le_one_left hMg (Real.exp_le_one_iff.2 (by nlinarith [hu.2])))
  have hts0 : 0 ≤ t - s := (sub_pos.2 hst).le
  have hlog_ts0 : 0 ≤ |Real.log (t - s)| := abs_nonneg _
  have hC1 : lam * τ + lam + (Ct * τ + Ct + Ct * Real.log τ) + 1 ≤ C :=
    (show lam * τ + lam + (Ct * τ + Ct + Ct * Real.log τ) + 1 =
        lam * τ + lam + Ct * (τ + 1 + Real.log τ) + 1 by ring).trans_le (le_max_left _ _)
  have hC2 : 2 * Cs * √(2 * d * τ / γ) + 1 ≤ C := le_max_right _ _
  have hlamτ_nn : 0 ≤ lam * τ := by positivity
  have hCtτ_nn : 0 ≤ Ct * τ := by positivity
  have hCtlog_nn : 0 ≤ Ct * Real.log τ := mul_nonneg hCt0.le hlogτ
  have hCs_nn : 0 ≤ Cs * √(2 * d * τ / γ) := by positivity
  have hCt_le : Ct ≤ C := by linarith
  have h1_le : lam + Ct * τ ≤ C := by linarith
  have h2_le : lam * τ + Ct * (1 + Real.log τ) + 1 ≤ C := by
    linarith [show Ct * (1 + Real.log τ) = Ct + Ct * Real.log τ by ring]
  have h3_le : Cs * √(2 * d * τ / γ) ≤ C := by linarith
  have h4_le : 2 * Cs * √(2 * d * τ / γ) ≤ C := by linarith
  calc |((torusDampedSemigroup lam γ t v₀ x - torusDampedSemigroup lam γ s v₀ y) +
          ∫ u in (0 : ℝ)..s, (torusDampedSemigroup lam γ (t - u) (g u) x -
            torusDampedSemigroup lam γ (s - u) (g u) y)) +
          ∫ u in s..t, torusDampedSemigroup lam γ (t - u) (g u) x|
      ≤ |torusDampedSemigroup lam γ t v₀ x - torusDampedSemigroup lam γ s v₀ y| +
        |∫ u in (0 : ℝ)..s, (torusDampedSemigroup lam γ (t - u) (g u) x -
          torusDampedSemigroup lam γ (s - u) (g u) y)| +
        |∫ u in s..t, torusDampedSemigroup lam γ (t - u) (g u) x| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ((lam + Ct * τ) * (t - s) + Cs * √(2 * d * τ / γ) * dist x y) * M₀ +
        ((lam * τ + Ct * (1 + Real.log τ) + 1) * (t - s) + Ct * (t - s) * |Real.log (t - s)| +
          2 * Cs * √(2 * d * τ / γ) * dist x y) * M_g := by linarith
    _ ≤ (C * (t - s) + C * dist x y) * M₀ +
        (C * (t - s) + C * (t - s) * |Real.log (t - s)| + C * dist x y) * M_g := by
        refine add_le_add (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) hM₀)
          (mul_le_mul_of_nonneg_right (add_le_add (add_le_add ?_ ?_) ?_) hMg)
        · exact mul_le_mul_of_nonneg_right h1_le hts0
        · exact mul_le_mul_of_nonneg_right h3_le dist_nonneg
        · exact mul_le_mul_of_nonneg_right h2_le hts0
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCt_le hts0) hlog_ts0
        · exact mul_le_mul_of_nonneg_right h4_le dist_nonneg
    _ ≤ C * ((t - s) * (1 + |Real.log (t - s)|) + dist x y) * (M_g + M₀) := by
        have hnonneg : 0 ≤ C * (t - s) * |Real.log (t - s)| * M₀ := by positivity
        have hdiff : C * ((t - s) * (1 + |Real.log (t - s)|) + dist x y) * (M_g + M₀) -
            ((C * (t - s) + C * dist x y) * M₀ +
              (C * (t - s) + C * (t - s) * |Real.log (t - s)| + C * dist x y) * M_g) =
            C * (t - s) * |Real.log (t - s)| * M₀ := by ring
        linarith

/-- Joint continuity of mild solutions on `(0, τ] × 𝕋^d` for bounded measurable `v₀` and `g`. -/
theorem continuousOn_torusDuhamel_Ioc {d : ℕ} {lam γ τ M₀ M_g : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    {v₀ : UnitAddTorus (Fin d) → ℝ} {g : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hv₀_m : AEStronglyMeasurable v₀) (hv₀_b : ∀ z, |v₀ z| ≤ M₀)
    (hg_m : Measurable (Function.uncurry g)) (hg_b : ∀ r ∈ Icc 0 τ, ∀ z, |g r z| ≤ M_g) :
    ContinuousOn (fun p : ℝ × UnitAddTorus (Fin d) ↦ torusDuhamel lam γ v₀ g p.1 p.2)
      (Ioc (0 : ℝ) τ ×ˢ univ) := by
  rintro ⟨t₀, x₀⟩ ⟨⟨ht₀_pos, ht₀_le⟩, -⟩
  dsimp only at ht₀_pos ht₀_le
  set τ' : ℝ := max (max τ (2 / t₀)) 1
  have hτ'1 : 1 ≤ τ' := le_max_right _ _
  have hτ_le : τ ≤ τ' := (le_max_left _ _).trans (le_max_left _ _)
  have h2t₀ : 2 / t₀ ≤ τ' := (le_max_right _ _).trans (le_max_left _ _)
  have h1τ'_le : 1 / τ' ≤ t₀ / 2 := by
    rw [one_div_le (lt_of_lt_of_le zero_lt_one hτ'1) (half_pos ht₀_pos)]
    simpa [div_eq_mul_inv] using h2t₀
  set g' : ℝ → UnitAddTorus (Fin d) → ℝ := fun r z ↦ if r ≤ τ then g r z else 0
  have hg'_m : Measurable (Function.uncurry g') :=
    hg_m.ite (measurableSet_Iic.preimage measurable_fst) measurable_const
  have hMg_nn : 0 ≤ max M_g 0 := le_max_right _ _
  have hg'_b : ∀ r ∈ Icc 0 τ', ∀ z, |g' r z| ≤ max M_g 0 := fun r hr z ↦ by
    dsimp only [g']; split_ifs with h
    · exact (hg_b r ⟨hr.1, h⟩ z).trans (le_max_left _ _)
    · simp
  have heq_g' (t : ℝ) (ht : t ∈ Ioc 0 τ) (x : UnitAddTorus (Fin d)) :
      torusDuhamel lam γ v₀ g t x = torusDuhamel lam γ v₀ g' t x := by
    rw [torusDuhamel_def, torusDuhamel_def]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1.le] at hs
    have hsτ : s ≤ τ := hs.2.trans ht.2
    simp [g', hsτ]
  obtain ⟨C, hC0, hC⟩ := exists_abs_torusDuhamel_sub_le d hlam hγ hτ'1
  set φ : ℝ → ℝ := fun r ↦ C * (r * (1 + |Real.log r|)) * (max M_g 0 + M₀)
  have hφ0 : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    have hlog : Tendsto (fun r : ℝ ↦ r * |Real.log r|) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ |r * Real.log r|) (𝓝[>] 0) (𝓝 0) := by
        simpa only [ContinuousWithinAt, zero_mul, abs_zero] using
          (Real.continuous_mul_log.continuousWithinAt (s := Ioi 0) (x := 0)).abs
      refine h1.congr' (eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ ?_)
      rw [abs_mul, abs_of_pos hr]
    have h2 : Tendsto (fun r : ℝ ↦ r * (1 + |Real.log r|)) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
        continuous_id.continuousWithinAt
      simpa [mul_add] using hid.add hlog
    simpa [φ] using (h2.const_mul C).mul_const (max M_g 0 + M₀)
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hM0 : 0 ≤ M₀ := (abs_nonneg _).trans (hv₀_b 0)
  have hCM : 0 < C * (max M_g 0 + M₀) + 1 := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hφ0.eventually (gt_mem_nhds (half_pos hε))))
  set δ₂ : ℝ := ε / (2 * (C * (max M_g 0 + M₀) + 1))
  have hδ₂ : 0 < δ₂ := by positivity
  have hmem : (Ioo (t₀ / 2) (t₀ + δ₁) ∩ Ioo (t₀ - δ₁) (t₀ + δ₁)) ×ˢ ball x₀ δ₂ ∈
      𝓝 (t₀, x₀) :=
    prod_mem_nhds (Filter.inter_mem (Ioo_mem_nhds (by linarith) (by linarith))
      (Ioo_mem_nhds (by linarith) (by linarith))) (ball_mem_nhds x₀ hδ₂)
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with ⟨t, x⟩ ⟨⟨⟨ht_lo, ht_hi⟩,
    ⟨ht_lo', _⟩⟩, hx⟩ ⟨ht_Ioc, _⟩
  dsimp only at ht_lo ht_hi ht_lo' hx ht_Ioc ⊢
  rw [Real.dist_eq, heq_g' t ht_Ioc x, heq_g' t₀ ⟨ht₀_pos, ht₀_le⟩ x₀]
  have ht_mem : t ∈ Icc (1 / τ') τ' := ⟨h1τ'_le.trans ht_lo.le, ht_Ioc.2.trans hτ_le⟩
  have ht₀_mem : t₀ ∈ Icc (1 / τ') τ' := ⟨h1τ'_le.trans (by linarith), ht₀_le.trans hτ_le⟩
  have hx_bd : C * dist x x₀ * (max M_g 0 + M₀) < ε / 2 := by
    have hdx : dist x x₀ < δ₂ := mem_ball.1 hx
    calc C * dist x x₀ * (max M_g 0 + M₀)
        = (C * (max M_g 0 + M₀)) * dist x x₀ := by ring
      _ ≤ (C * (max M_g 0 + M₀) + 1) * dist x x₀ := by nlinarith [dist_nonneg (x := x) (y := x₀)]
      _ < (C * (max M_g 0 + M₀) + 1) * δ₂ := mul_lt_mul_of_pos_left hdx hCM
      _ = ε / 2 := by simp only [δ₂]; field_simp
  rcases lt_trichotomy t t₀ with hlt | heq | hgt
  · have hdt : 0 < t₀ - t := sub_pos.2 hlt
    have hdt_lt : dist (t₀ - t) 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hdt]; linarith
    have hφ_lt : φ (t₀ - t) < ε / 2 := by
      have := hδ₁_spec hdt_lt hdt; simpa [Real.dist_eq] using this
    rw [abs_sub_comm]
    refine (hC hv₀_m hv₀_b hg'_m hg'_b ht_mem ht₀_mem hlt x₀ x).trans_lt ?_
    rw [dist_comm x₀ x]
    have hsplit_eq : C * ((t₀ - t) * (1 + |Real.log (t₀ - t)|) + dist x x₀) * (max M_g 0 + M₀) =
        φ (t₀ - t) + C * dist x x₀ * (max M_g 0 + M₀) := by simp only [φ]; ring
    linarith
  · rw [heq]
    obtain ⟨η, hη0, hη1, hηφ⟩ : ∃ η > 0, t₀ - η ∈ Icc (1 / τ') τ' ∧ φ η < ε / 4 := by
      obtain ⟨δ₃, hδ₃, hδ₃_spec⟩ := Metric.eventually_nhds_iff.1
        (eventually_nhdsWithin_iff.1 (hφ0.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))))
      set η := min (min (t₀ / 2) (δ₃ / 2)) (t₀ / 4)
      have hη_pos : 0 < η := lt_min (lt_min (half_pos ht₀_pos) (half_pos hδ₃)) (by positivity)
      have hη_le : η ≤ t₀ / 4 := min_le_right _ _
      refine ⟨η, hη_pos, ⟨h1τ'_le.trans (by linarith), by linarith⟩, ?_⟩
      have hη_lt : dist η 0 < δ₃ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
        exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hδ₃)
      have := hδ₃_spec hη_lt hη_pos; simpa [Real.dist_eq] using this
    have h1 := hC hv₀_m hv₀_b hg'_m hg'_b hη1 ht₀_mem (by linarith) x x₀
    have h2 := hC hv₀_m hv₀_b hg'_m hg'_b hη1 ht₀_mem (by linarith) x₀ x₀
    simp only [sub_sub_cancel, dist_self, add_zero] at h1 h2
    have h1' : |torusDuhamel lam γ v₀ g' t₀ x - torusDuhamel lam γ v₀ g' (t₀ - η) x₀| ≤
        φ η + C * dist x x₀ * (max M_g 0 + M₀) :=
      h1.trans_eq (by simp only [φ]; ring)
    have h2' : |torusDuhamel lam γ v₀ g' t₀ x₀ - torusDuhamel lam γ v₀ g' (t₀ - η) x₀| ≤ φ η :=
      h2.trans_eq (by simp only [φ])
    calc |torusDuhamel lam γ v₀ g' t₀ x - torusDuhamel lam γ v₀ g' t₀ x₀|
        ≤ |torusDuhamel lam γ v₀ g' t₀ x - torusDuhamel lam γ v₀ g' (t₀ - η) x₀| +
          |torusDuhamel lam γ v₀ g' t₀ x₀ - torusDuhamel lam γ v₀ g' (t₀ - η) x₀| :=
            (abs_sub_le _ (torusDuhamel lam γ v₀ g' (t₀ - η) x₀) _).trans_eq
              (by rw [abs_sub_comm (torusDuhamel lam γ v₀ g' (t₀ - η) x₀)])
      _ < ε := by linarith
  · have hdt : 0 < t - t₀ := sub_pos.2 hgt
    have hdt_lt : dist (t - t₀) 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hdt]; linarith
    have hφ_lt : φ (t - t₀) < ε / 2 := by
      have := hδ₁_spec hdt_lt hdt; simpa [Real.dist_eq] using this
    refine (hC hv₀_m hv₀_b hg'_m hg'_b ht₀_mem ht_mem hgt x x₀).trans_lt ?_
    have hsplit_eq : C * ((t - t₀) * (1 + |Real.log (t - t₀)|) + dist x x₀) * (max M_g 0 + M₀) =
        φ (t - t₀) + C * dist x x₀ * (max M_g 0 + M₀) := by simp only [φ]; ring
    linarith

/-- Joint continuity of mild solutions on `[0, τ] × 𝕋^d` when the initial datum `v₀` is
continuous. -/
theorem continuousOn_torusDuhamel_Icc {d : ℕ} {lam γ τ M_g : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    {v₀ : UnitAddTorus (Fin d) → ℝ} {g : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hv₀ : Continuous v₀) (hg_m : Measurable (Function.uncurry g))
    (hg_b : ∀ r ∈ Icc 0 τ, ∀ z, |g r z| ≤ M_g) :
    ContinuousOn (fun p : ℝ × UnitAddTorus (Fin d) ↦ torusDuhamel lam γ v₀ g p.1 p.2)
      (Icc (0 : ℝ) τ ×ˢ univ) := by
  set M₀ : ℝ := ‖(⟨v₀, hv₀⟩ : C(UnitAddTorus (Fin d), ℝ))‖
  have hv₀_b : ∀ z, |v₀ z| ≤ M₀ := fun z ↦ (ContinuousMap.mk v₀ hv₀).norm_coe_le_norm z
  rintro ⟨t₀, x₀⟩ ⟨⟨ht₀_ge, ht₀_le⟩, -⟩
  dsimp only at ht₀_ge ht₀_le
  rcases eq_or_lt_of_le ht₀_ge with rfl | ht₀_pos
  · rw [ContinuousWithinAt, torusDuhamel_zero, Metric.tendsto_nhds]
    intro ε hε
    have hS_cont := (continuousOn_torusDampedSemigroup_Ici (lam := lam) hγ hv₀)
      (0, x₀) ⟨le_rfl, trivial⟩
    rw [ContinuousWithinAt, torusDampedSemigroup_zero, Metric.tendsto_nhds] at hS_cont
    have hsub_set : Icc (0 : ℝ) τ ×ˢ (univ : Set (UnitAddTorus (Fin d))) ⊆ Ici (0 : ℝ) ×ˢ univ :=
      Set.prod_mono Icc_subset_Ici_self Subset.rfl
    have h1 := nhdsWithin_mono (0, x₀) hsub_set (hS_cont (ε / 2) (half_pos hε))
    have hMg_nn : 0 ≤ max M_g 0 := le_max_right _ _
    set δ : ℝ := ε / (2 * (max M_g 0 + 1))
    have hδ : 0 < δ := by positivity
    have h2 : Iio δ ×ˢ (univ : Set (UnitAddTorus (Fin d))) ∈ 𝓝 ((0 : ℝ), x₀) :=
      prod_mem_nhds (Iio_mem_nhds hδ) univ_mem
    filter_upwards [h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with ⟨t, x⟩ hS ⟨ht_lt, _⟩
      ⟨⟨ht0, htτ⟩, _⟩
    dsimp only at ht_lt ht0 htτ ⊢
    rw [Real.dist_eq, torusDuhamel_def]
    have hI : |∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (g s) x| ≤
        t * max M_g 0 := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le ht0 ?_
        (intervalIntegrable_const (c := max M_g 0))).trans_eq (by simp)
      filter_upwards with s hs
      rw [Real.norm_eq_abs]
      exact (abs_torusDampedSemigroup_le hγ (sub_nonneg.2 hs.2)
        (fun z ↦ (hg_b s ⟨hs.1.le, hs.2.trans htτ⟩ z).trans (le_max_left _ _)) x).trans
        (mul_le_of_le_one_left hMg_nn (Real.exp_le_one_iff.2 (by nlinarith [hs.2])))
    have hI_lt : t * max M_g 0 < ε / 2 := by
      calc t * max M_g 0 ≤ t * (max M_g 0 + 1) := by nlinarith
        _ < δ * (max M_g 0 + 1) := mul_lt_mul_of_pos_right ht_lt (by positivity)
        _ = ε / 2 := by simp only [δ]; field_simp
    have hS' : |torusDampedSemigroup lam γ t v₀ x - v₀ x₀| < ε / 2 := by
      rwa [Real.dist_eq] at hS
    calc |torusDampedSemigroup lam γ t v₀ x +
            (∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (g s) x) - v₀ x₀|
        = |(torusDampedSemigroup lam γ t v₀ x - v₀ x₀) +
            ∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (g s) x| := by ring_nf
      _ ≤ |torusDampedSemigroup lam γ t v₀ x - v₀ x₀| +
            |∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (g s) x| := abs_add_le _ _
      _ < ε := by linarith
  · have hIoc := continuousOn_torusDuhamel_Ioc (lam := lam) hlam hγ hv₀.aestronglyMeasurable
      hv₀_b hg_m hg_b (t₀, x₀) ⟨⟨ht₀_pos, ht₀_le⟩, trivial⟩
    have hsub : (Ioc (0 : ℝ) τ ×ˢ (univ : Set (UnitAddTorus (Fin d)))) ∈
        𝓝[Icc (0 : ℝ) τ ×ˢ univ] (t₀, x₀) :=
      mem_nhdsWithin.2 ⟨Ioi (0 : ℝ) ×ˢ univ, isOpen_Ioi.prod isOpen_univ,
        ⟨ht₀_pos, trivial⟩, fun ⟨t, _⟩ ⟨⟨ht1, _⟩, ⟨⟨_, ht2⟩, _⟩⟩ ↦ ⟨⟨ht1, ht2⟩, trivial⟩⟩
    exact hIoc.mono_of_mem_nhdsWithin hsub

end Papers.arxiv_2302_09866
