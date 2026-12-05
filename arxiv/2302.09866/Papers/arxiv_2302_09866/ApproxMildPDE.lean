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

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2302_09866.DuhamelModulus
public import Papers.arxiv_2302_09866.Nonlinearities

/-!
# Regularized Mild PDE Existence, Uniqueness, and Damping-Shift Equivalence

Formalizes existence, uniqueness, Lipschitz initial-data stability, uniform `[-1, 1]` bounds,
joint continuity, and damping-shift equivalence for the regularized centered Schelling reaction-
diffusion mild equation (Section 6.1, `\label{prop:solK}`, `\label{eq:mildK}`, `\label{eq:mildK2}`),
together with the `[0, 1]`-density mild solution `schellingApproxDensitySol` for
`\label{eq:limitePDE-K}`, in `arXiv:2302.09866v4`.
All results are proved under standard Lean axioms.

## Main declarations

* `measurable_pos_time_ext`, `ae_prod_fst`, `torusDuhamel_congr_pos`, `abs_torusDuhamel_le_one`,
  `tendsto_torusDuhamel_of_weak_L2`: reusable spacetime measurability, comparison, and weak-`L²`
  forcing continuity helpers for mild solutions on `UnitAddTorus`.
* `IsApproxMildSolution`, `IsApproxMildSolution.abs_sub_le_of_init`: mild solution predicate and
  Bielecki-weighted Lipschitz dependence on initial data for `\label{eq:mildK}`.
* `schellingApproxSol`, `isApproxMildSolution_schellingApproxSol`,
  `eq_schellingApproxSol_of_isApproxMildSolution`, `abs_schellingApproxSol_le_one`,
  `continuousOn_schellingApproxSol_Ioi`, `continuousOn_schellingApproxSol_Ici`: existence,
  uniqueness, `[-1, 1]` bound, and continuity of the regularized centered mild solution.
* `isApproxMildSolution_rDeriv_iff`, `schellingApproxSol_eq_rDeriv_torusDuhamel`: equivalence with
  the `2β`-damped mild equation `\label{eq:mildK2}` with forcing `-r'_K(v)`.
* `schellingApproxDensitySol`, `schellingApproxDensitySol_mem_Icc`,
  `schellingApproxDensitySol_eq_torusDuhamel`: uncentered `[0, 1]`-density mild solution for
  `\label{eq:limitePDE-K}` and its `2β`-damped Duhamel equation with forcing `β + g_K(u)`.

## Source correspondence (`schelling_arxiv_jan2024.tex`)

* `\label{eq:limitePDE-K}`, `\label{eq:limitePDE-Kbis}`, `\label{eq:limitePDE-Kter}`:
  `IsApproxMildSolution`, `schellingApproxDensitySol`, `schellingApproxDensitySol_mem_Icc`,
  `schellingApproxDensitySol_eq_torusDuhamel`.
* `\label{prop:solK}`, `\label{eq:mildK}`, `\label{eq:mildK2}`: `schellingApproxSol`,
  `isApproxMildSolution_schellingApproxSol`, `eq_schellingApproxSol_of_isApproxMildSolution`,
  `IsApproxMildSolution.abs_sub_le_of_init`, `abs_schellingApproxSol_le_one`,
  `continuousOn_schellingApproxSol_Ioi`, `continuousOn_schellingApproxSol_Ici`,
  `isApproxMildSolution_rDeriv_iff`, `schellingApproxSol_eq_rDeriv_torusDuhamel`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Metric Real Set Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2302_09866

/-! ### 0. Shared Spacetime Measure & Duhamel Helpers -/

/-- Extending a function jointly continuous on `(0, ∞) × α` by `0` for `t ≤ 0` yields a Borel
measurable function on `ℝ × α`. -/
theorem measurable_pos_time_ext {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] {F : ℝ × α → ℝ} (hF : ContinuousOn F (Ioi (0 : ℝ) ×ˢ univ)) :
    Measurable fun p : ℝ × α ↦ if 0 < p.1 then F p else 0 := by
  set U : Set (ℝ × α) := Ioi (0 : ℝ) ×ˢ univ
  have hU : MeasurableSet U := (isOpen_Ioi.prod isOpen_univ).measurableSet
  have hFm : Measurable (U.domRestrict F) :=
    (continuousOn_iff_continuous_domRestrict.mp hF).measurable
  intro S hS
  have h1 : MeasurableSet (U ∩ F ⁻¹' S) := by
    convert hU.subtype_image (hFm hS) using 1
    ext p; exact ⟨fun ⟨a, b⟩ ↦ ⟨⟨p, a⟩, b, rfl⟩, fun ⟨⟨_, a⟩, b, h⟩ ↦ h ▸ ⟨a, b⟩⟩
  by_cases h0 : (0 : ℝ) ∈ S
  · convert h1.union hU.compl using 1; ext p
    simp only [U, mem_preimage, mem_prod, mem_Ioi, mem_univ, and_true, mem_union, mem_inter_iff,
      mem_compl_iff]
    split_ifs with hp <;> simp [hp, h0]
  · convert h1 using 1; ext p
    simp only [U, mem_preimage, mem_prod, mem_Ioi, mem_univ, and_true, mem_inter_iff]
    split_ifs with hp <;> simp [hp, h0]

/-- Lifting a one-dimensional almost-everywhere property on `ℝ` to `ℝ × 𝕋^d`. -/
theorem ae_prod_fst {d : ℕ} {μ₁ : Measure ℝ} {P : ℝ → Prop} (hP : ∀ᵐ s ∂μ₁, P s) :
    ∀ᵐ p : ℝ × UnitAddTorus (Fin d) ∂(μ₁.prod volume), P p.1 :=
  Measure.quasiMeasurePreserving_fst.ae hP

/-- An a.e. strongly measurable function on `UnitAddTorus (Fin d)` bounded pointwise is integrable
with respect to Haar measure. -/
theorem integrable_torus_of_bounded {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ} {M : ℝ}
    (hf : AEStronglyMeasurable f) (hb : ∀ x, |f x| ≤ M) : Integrable f :=
  (integrable_const M).mono' hf (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hb y)

/-- The restricted product measure `(volume.restrict (Icc 0 τ)).prod volume` on `ℝ × 𝕋^d` is a
finite measure. -/
theorem isFiniteMeasure_spacetime_Icc (d : ℕ) (τ : ℝ) :
    IsFiniteMeasure (((volume : Measure ℝ).restrict (Icc 0 τ)).prod
      (volume : Measure (UnitAddTorus (Fin d)))) := by
  have : Fact ((volume : Measure ℝ) (Icc 0 τ) < ⊤) := ⟨measure_Icc_lt_top⟩; infer_instance

/-- Almost every point under `(volume.restrict (Icc 0 τ)).prod volume` has time coordinate strictly
inside `Ioo 0 τ`. -/
theorem ae_fst_Ioo_prod {d : ℕ} (τ : ℝ) :
    ∀ᵐ p : ℝ × UnitAddTorus (Fin d) ∂((volume.restrict (Icc 0 τ)).prod volume), p.1 ∈ Ioo 0 τ :=
  ae_prod_fst (by rw [← restrict_Ioo_eq_restrict_Icc]; exact ae_restrict_mem measurableSet_Ioo)

/-- `torusDuhamel` at time `t ≥ 0` depends on the forcing only at strictly positive times
`s ∈ (0, t]`. -/
theorem torusDuhamel_congr_pos {d : ℕ} {lam γ : ℝ} {v₀ : UnitAddTorus (Fin d) → ℝ}
    {g₁ g₂ : ℝ → UnitAddTorus (Fin d) → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s, 0 < s → s ≤ t → ∀ y, g₁ s y = g₂ s y) (x : UnitAddTorus (Fin d)) :
    torusDuhamel lam γ v₀ g₁ t x = torusDuhamel lam γ v₀ g₂ t x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · rw [torusDuhamel_def, torusDuhamel_def]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ht_pos.le]; filter_upwards with s hs; rw [funext (h s hs.1 hs.2)]

/-- Unit `L^∞` bound `|torusDuhamel (2 * β + 1) (4 * α) v₀ g t x| ≤ 1` when `|v₀| ≤ 1`, `|g| ≤ 1`,
`0 < α`, and `0 ≤ β`. -/
theorem abs_torusDuhamel_le_one {d : ℕ} {α β t : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (ht : 0 ≤ t)
    {v₀ : UnitAddTorus (Fin d) → ℝ} (hv₀ : ∀ x, |v₀ x| ≤ 1)
    {g : ℝ → UnitAddTorus (Fin d) → ℝ} (hg : ∀ s ∈ Icc 0 t, ∀ y, |g s y| ≤ 1)
    (x : UnitAddTorus (Fin d)) : |torusDuhamel (2 * β + 1) (4 * α) v₀ g t x| ≤ 1 := by
  have hb := abs_torusDuhamel_le (by linarith : 0 < 2 * β + 1) (by positivity : 0 < 4 * α) ht
    hv₀ hg x
  have hexp : Real.exp (-(2 * β + 1) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hdiv : (1 - Real.exp (-(2 * β + 1) * t)) / (2 * β + 1) ≤
      1 - Real.exp (-(2 * β + 1) * t) := div_le_self (by linarith) (by linarith)
  linarith

/-- Evaluation of `torusDuhamel` on spatially homogeneous data and forcing. -/
theorem torusDuhamel_const_space {d : ℕ} {lam γ : ℝ} (hγ : 0 < γ)
    (c₀ : ℝ) (g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin d)) :
    torusDuhamel lam γ (fun _ ↦ c₀) (fun s _ ↦ g s) t x =
      Real.exp (-lam * t) * c₀ + ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * g s := by
  rw [torusDuhamel_def, torusDampedSemigroup_const hγ ht c₀ x]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs; exact torusDampedSemigroup_const hγ (sub_nonneg.mpr hs.2) (g s) x

/-- Closed form of the damped exponential kernel integral `∫₀ᵗ e^{-λ(t-s)} ds`. -/
theorem integral_exp_damped_const (lam t : ℝ) (hlam : lam ≠ 0) :
    ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) = (1 - Real.exp (-lam * t)) / lam := by
  have hd (s : ℝ) :
      HasDerivAt (fun r ↦ Real.exp (-lam * (t - r)) / lam) (Real.exp (-lam * (t - s))) s :=
    ((((((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-lam)).exp).div_const
      lam)).congr_deriv (by simp only [Pi.sub_apply, id_eq]; field_simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((by fun_prop : Continuous fun s ↦ Real.exp (-lam * (t - s))).intervalIntegrable 0 t)]
  simp [sub_div]

/-- Affine uncentering identity `(torusDuhamel lam γ (2u₀ - 1) g t x + 1) / 2 =
torusDuhamel lam γ u₀ ((lam + g) / 2) t x` relating centered (`v = 2u - 1`) and `[0, 1]`-density
(`u = (v + 1) / 2`) mild formulations. -/
theorem torusDuhamel_uncenter_eq {d : ℕ} {lam γ t M₀ M_g : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t)
    {u₀ : UnitAddTorus (Fin d) → ℝ} (hu₀_m : AEStronglyMeasurable u₀) (hu₀_b : ∀ y, |u₀ y| ≤ M₀)
    {g : ℝ → UnitAddTorus (Fin d) → ℝ} (hg_m : Measurable (Function.uncurry g))
    (hg_b : ∀ s ∈ Icc 0 t, ∀ y, |g s y| ≤ M_g) (x : UnitAddTorus (Fin d)) :
    (torusDuhamel lam γ (fun y ↦ 2 * u₀ y - 1) g t x + 1) / 2 =
      torusDuhamel lam γ u₀ (fun s y ↦ (lam + g s y) / 2) t x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  have hinit : torusDampedSemigroup lam γ t (fun y ↦ 2 * u₀ y - 1) x =
      2 * torusDampedSemigroup lam γ t u₀ x - Real.exp (-lam * t) := by
    have hsp : (fun y ↦ 2 * u₀ y - 1) = (2 : ℝ) • u₀ - fun _ ↦ (1 : ℝ) := by ext y; simp
    rw [hsp, torusDampedSemigroup_sub hγ ((integrable_torus_of_bounded hu₀_m hu₀_b).smul 2)
      (integrable_const 1), torusDampedSemigroup_smul, torusDampedSemigroup_const hγ ht 1 x,
      mul_one]
  have hIg := intervalIntegrable_torusDampedSemigroup (lam := lam) hγ ht hg_m hg_b x
  have hIc : IntervalIntegrable
      (fun s ↦ torusDampedSemigroup lam γ (t - s) (fun _ ↦ lam / 2) x) volume 0 t :=
    ((by fun_prop : Continuous fun s ↦ Real.exp (-lam * (t - s)) * (lam / 2)).intervalIntegrable
      0 t).congr fun s hs ↦ by
        rw [uIoc_of_le ht] at hs
        exact (torusDampedSemigroup_const hγ (sub_nonneg.mpr hs.2) (lam / 2) x).symm
  have hint_c : ∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (fun _ ↦ lam / 2) x =
      (1 - Real.exp (-lam * t)) / 2 := by
    have hcongr : ∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (fun _ ↦ lam / 2) x =
        ∫ s in (0 : ℝ)..t, (lam / 2) * Real.exp (-lam * (t - s)) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht] at hs
        rw [torusDampedSemigroup_const hγ (sub_nonneg.mpr hs.2) (lam / 2) x, mul_comm]
    rw [hcongr]
    have hd (s : ℝ) : HasDerivAt (fun r ↦ Real.exp (-lam * (t - r)) / 2)
        ((lam / 2) * Real.exp (-lam * (t - s))) s := by
      have h1 : HasDerivAt (fun r ↦ -lam * (t - r)) lam s := by
        simpa using (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-lam))
      exact (h1.exp.div_const 2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((by fun_prop : Continuous fun s ↦ (lam / 2) * Real.exp (-lam * (t - s))).intervalIntegrable
        0 t)]
    simp; ring
  have hint_rhs : ∫ s in (0 : ℝ)..t,
        torusDampedSemigroup lam γ (t - s) (fun y ↦ (lam + g s y) / 2) x =
      (1 - Real.exp (-lam * t)) / 2 +
        (1 / 2) * ∫ s in (0 : ℝ)..t, torusDampedSemigroup lam γ (t - s) (g s) x := by
    have hcongr : ∫ s in (0 : ℝ)..t,
          torusDampedSemigroup lam γ (t - s) (fun y ↦ (lam + g s y) / 2) x =
        ∫ s in (0 : ℝ)..t, (torusDampedSemigroup lam γ (t - s) (fun _ ↦ lam / 2) x +
          (1 / 2) * torusDampedSemigroup lam γ (t - s) (g s) x) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ht]; filter_upwards with s hs
      have hgs_int : Integrable (g s) := integrable_torus_of_bounded
        (hg_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (hg_b s ⟨hs.1.le, hs.2⟩)
      have hfeq : (fun y ↦ (lam + g s y) / 2) = (fun _ ↦ lam / 2) + (1 / 2 : ℝ) • g s := by
        ext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hfeq, torusDampedSemigroup_add_fun hγ (integrable_const _) (hgs_int.smul _),
        torusDampedSemigroup_smul]
    rw [hcongr, intervalIntegral.integral_add hIc (hIg.const_mul (1 / 2)),
      intervalIntegral.integral_const_mul, hint_c]
  rw [torusDuhamel_def, torusDuhamel_def, hinit, hint_rhs]; ring

/-- Pointwise monotonicity of `torusDuhamel` in the forcing term for a.e.-ordered bounded measurable
forcings on `[0, t] × 𝕋^d`. -/
theorem torusDuhamel_mono_forcing {d : ℕ} {lam γ t M_g : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t)
    {v₀ : UnitAddTorus (Fin d) → ℝ} {g₁ g₂ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hg₁_m : Measurable (Function.uncurry g₁)) (hg₁_b : ∀ s ∈ Icc 0 t, ∀ y, |g₁ s y| ≤ M_g)
    (hg₂_m : Measurable (Function.uncurry g₂)) (hg₂_b : ∀ s ∈ Icc 0 t, ∀ y, |g₂ s y| ≤ M_g)
    (hle : ∀ᵐ p : ℝ × UnitAddTorus (Fin d) ∂((volume.restrict (Icc 0 t)).prod volume),
      g₁ p.1 p.2 ≤ g₂ p.1 p.2) (x : UnitAddTorus (Fin d)) :
    torusDuhamel lam γ v₀ g₁ t x ≤ torusDuhamel lam γ v₀ g₂ t x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · rw [torusDuhamel_def, torusDuhamel_def]; gcongr
    have hI₁ := intervalIntegrable_torusDampedSemigroup (lam := lam) (γ := γ) hγ ht hg₁_m hg₁_b x
    have hI₂ := intervalIntegrable_torusDampedSemigroup (lam := lam) (γ := γ) hγ ht hg₂_m hg₂_b x
    have hslice : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), g₁ s ≤ᵐ[volume] g₂ s :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self (Measure.ae_ae_of_ae_prod hle)
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
      ← restrict_Ioo_eq_restrict_Ioc]
    refine integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp hI₁)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp hI₂) ?_
    filter_upwards [hslice, ae_restrict_mem measurableSet_Ioo] with s hs_le hs_mem
    exact torusDampedSemigroup_mono_ae hγ (sub_pos.mpr hs_mem.2)
      (integrable_torus_of_bounded
        (hg₁_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (hg₁_b s ⟨hs_mem.1.le, hs_mem.2.le⟩))
      (integrable_torus_of_bounded
        (hg₂_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (hg₂_b s ⟨hs_mem.1.le, hs_mem.2.le⟩)) hs_le x

private lemma truncatedKernel_props {d : ℕ} {lam γ τ t δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (x : UnitAddTorus (Fin d)) :
    Measurable (fun p : ℝ × UnitAddTorus (Fin d) ↦ if p.1 < t - δ then
        Real.exp (-lam * (t - p.1)) *
          UnitAddTorus.torusHeatKernel d (γ * (t - p.1) / 2) (x - p.2) else 0) ∧
      ∃ C ≥ 0, ∀ p : ℝ × UnitAddTorus (Fin d), p.1 ∈ Icc 0 τ →
        |if p.1 < t - δ then Real.exp (-lam * (t - p.1)) *
          UnitAddTorus.torusHeatKernel d (γ * (t - p.1) / 2) (x - p.2) else 0| ≤ C := by
  have hbase : ContinuousOn (fun q : ℝ × UnitAddTorus (Fin d) ↦ Real.exp (-lam * q.1) *
      UnitAddTorus.torusHeatKernel d (γ * q.1 / 2) (x - q.2)) (Ioi 0 ×ˢ univ) :=
    (by fun_prop : ContinuousOn (fun q : ℝ × UnitAddTorus (Fin d) ↦ Real.exp (-lam * q.1))
      (Ioi 0 ×ˢ univ)).mul ((continuousOn_torusHeatKernel d).comp
        (by fun_prop : ContinuousOn (fun q : ℝ × UnitAddTorus (Fin d) ↦
          (γ * q.1 / 2, x - q.2)) (Ioi 0 ×ˢ univ))
        (fun q hq ↦ ⟨div_pos (mul_pos hγ hq.1) two_pos, trivial⟩))
  have hcontF := hbase.comp (by fun_prop : ContinuousOn (fun p : ℝ × UnitAddTorus (Fin d) ↦
      (t - p.1, p.2)) (Icc 0 (t - δ) ×ˢ univ)) (fun p hp ↦ ⟨by
        have hle : p.1 ≤ t - δ := hp.1.2
        exact mem_Ioi.mpr (by linarith), trivial⟩)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hcontF
  have hK_m : Measurable (fun p : ℝ × UnitAddTorus (Fin d) ↦ if p.1 < t - δ then
      Real.exp (-lam * (t - p.1)) *
        UnitAddTorus.torusHeatKernel d (γ * (t - p.1) / 2) (x - p.2) else 0) := by
    have hcont := hbase.comp (by fun_prop : ContinuousOn (fun q : ℝ × UnitAddTorus (Fin d) ↦
        (q.1 + δ, q.2)) (Ioi 0 ×ˢ univ)) (fun q hq ↦ ⟨add_pos hq.1 hδ, trivial⟩)
    have hcomp := (measurable_pos_time_ext hcont).comp
      (by fun_prop : Measurable fun p : ℝ × UnitAddTorus (Fin d) ↦ (t - δ - p.1, p.2))
    convert hcomp using 1; ext ⟨s, y⟩
    have hiff : (s < t - δ) ↔ (0 < t - δ - s) := by constructor <;> intro h <;> linarith
    simp only [Function.comp_apply, hiff]; split_ifs <;> ring_nf
  refine ⟨hK_m, max C 0, le_max_right _ _, fun p hp ↦ ?_⟩
  split_ifs with hlt
  · exact (hC p ⟨⟨hp.1, hlt.le⟩, trivial⟩).trans (le_max_left _ _)
  · simp

/-- Pointwise convergence of `torusDuhamel` under weak-`L²([0, τ] × 𝕋^d)` convergence of uniformly
bounded measurable forcings. -/
theorem tendsto_torusDuhamel_of_weak_L2 {d : ℕ} {lam γ τ M_g : ℝ}
    (hγ : 0 < γ) (hτ : 0 ≤ τ) {v₀ : UnitAddTorus (Fin d) → ℝ}
    {wSeq : ℕ → ℝ → UnitAddTorus (Fin d) → ℝ} {w : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hwSeq_m : ∀ n, Measurable (Function.uncurry (wSeq n)))
    (hwSeq_b : ∀ n, ∀ s ∈ Icc 0 τ, ∀ y, |wSeq n s y| ≤ M_g)
    (hw_m : Measurable (Function.uncurry w)) (hw_b : ∀ s ∈ Icc 0 τ, ∀ y, |w s y| ≤ M_g)
    (hweak : ∀ g : Lp ℝ 2 ((volume.restrict (Icc 0 τ)).prod volume),
      Tendsto (fun n ↦ ∫ p, g p * wSeq n p.1 p.2 ∂((volume.restrict (Icc 0 τ)).prod volume))
        atTop (𝓝 (∫ p, g p * w p.1 p.2 ∂((volume.restrict (Icc 0 τ)).prod volume))))
    {t : ℝ} (ht : t ∈ Icc 0 τ) (x : UnitAddTorus (Fin d)) :
    Tendsto (fun n ↦ torusDuhamel lam γ v₀ (wSeq n) t x) atTop
      (𝓝 (torusDuhamel lam γ v₀ w t x)) := by
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp
  set μ : Measure (ℝ × UnitAddTorus (Fin d)) := (volume.restrict (Icc 0 τ)).prod volume
  have : IsFiniteMeasure μ := isFiniteMeasure_spacetime_Icc d τ
  have hMg : 0 ≤ M_g := (abs_nonneg _).trans (hw_b 0 ⟨le_rfl, hτ⟩ 0)
  rw [Metric.tendsto_atTop]; intro ε hε
  set E_lam : ℝ := max (Real.exp (-lam * t)) 1
  have hE_pos : 0 < E_lam := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set δ : ℝ := min (t / 2) (ε / (6 * E_lam * (M_g + 1)))
  have hδ : 0 < δ := lt_min (half_pos ht_pos) (by positivity)
  have hδt : δ ≤ t := (min_le_left _ _).trans (by linarith)
  have htail (f : ℝ → UnitAddTorus (Fin d) → ℝ) (hf_b : ∀ s ∈ Icc 0 τ, ∀ y, |f s y| ≤ M_g) :
      |∫ s in (t - δ)..t, torusDampedSemigroup lam γ (t - s) (f s) x| ≤ ε / 3 := by
    rw [← Real.norm_eq_abs]
    have hstep : ‖∫ s in (t - δ)..t, torusDampedSemigroup lam γ (t - s) (f s) x‖ ≤
        ∫ _s in (t - δ)..t, E_lam * M_g := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ intervalIntegrable_const
      filter_upwards with s hs; rw [Real.norm_eq_abs]
      refine (abs_torusDampedSemigroup_le hγ (sub_nonneg.mpr hs.2)
        (fun y ↦ hf_b s ⟨by linarith [hs.1], hs.2.trans ht.2⟩ y) x).trans ?_
      have hexp : Real.exp (-lam * (t - s)) ≤ E_lam := by
        rcases le_or_gt 0 lam with hlam | hlam
        · exact (Real.exp_le_one_iff.mpr (by nlinarith [hs.2])).trans (le_max_right _ _)
        · exact (Real.exp_le_exp.mpr (by nlinarith [hs.1, hδt])).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hexp hMg
    refine hstep.trans ?_; rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul]
    have h6 : 0 < 6 * E_lam * (M_g + 1) := by positivity
    calc δ * (E_lam * M_g)
        ≤ (ε / (6 * E_lam * (M_g + 1))) * (E_lam * (M_g + 1)) :=
          mul_le_mul (min_le_right _ _) (mul_le_mul_of_nonneg_left (by linarith) hE_pos.le)
            (by positivity) (by positivity)
      _ = ε / 6 := by field_simp
      _ ≤ ε / 3 := by linarith
  set kδ : ℝ × UnitAddTorus (Fin d) → ℝ := fun p ↦ if p.1 < t - δ then
    Real.exp (-lam * (t - p.1)) *
      UnitAddTorus.torusHeatKernel d (γ * (t - p.1) / 2) (x - p.2) else 0
  obtain ⟨hkδ_m, C, hC0, hkδ_b⟩ := truncatedKernel_props (lam := lam) (τ := τ) (t := t) hγ hδ x
  have hkδ_lp : MemLp kδ 2 μ := MemLp.of_bound hkδ_m.aestronglyMeasurable C
    ((ae_prod_fst (ae_restrict_mem measurableSet_Icc)).mono fun p hp ↦ by
      rw [Real.norm_eq_abs]; exact hkδ_b p hp)
  have hmain (f : ℝ → UnitAddTorus (Fin d) → ℝ) (hf_m : Measurable (Function.uncurry f))
      (hf_b : ∀ s ∈ Icc 0 τ, ∀ y, |f s y| ≤ M_g) :
      ∫ s in (0 : ℝ)..(t - δ), torusDampedSemigroup lam γ (t - s) (f s) x =
        ∫ p, hkδ_lp.toLp kδ p * f p.1 p.2 ∂μ := by
    have hKf_int : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦ kδ p * f p.1 p.2) μ := by
      refine (integrable_const (C * M_g)).mono' (hkδ_m.mul hf_m).aestronglyMeasurable ?_
      filter_upwards [ae_prod_fst (ae_restrict_mem measurableSet_Icc)] with p hp
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hkδ_b p hp) (hf_b p.1 hp p.2) (abs_nonneg _) hC0
    have hprod : ∫ s in (0 : ℝ)..(t - δ), torusDampedSemigroup lam γ (t - s) (f s) x =
        ∫ p, kδ p * f p.1 p.2 ∂μ := by
      rw [integral_prod _ hKf_int, intervalIntegral.integral_of_le (by linarith),
        ← restrict_Ioo_eq_restrict_Ioc]
      have hset_eq : ∫ s in Icc 0 τ, (∫ y : UnitAddTorus (Fin d), kδ (s, y) * f s y) =
          ∫ s in Ico 0 (t - δ), ∫ y : UnitAddTorus (Fin d), kδ (s, y) * f s y :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
          (fun s hs ↦ ⟨hs.1, by linarith [hs.2, ht.2]⟩) fun s hs ↦ by
            have hnt : ¬ s < t - δ := fun hlt ↦ hs.2 ⟨hs.1.1, hlt⟩; simp [kδ, hnt]
      rw [hset_eq, ← restrict_Ioo_eq_restrict_Ico]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [torusDampedSemigroup_pos (by linarith [hs.2]), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp only [kδ, hs.2, ↓reduceIte, mul_assoc])
    rw [hprod]; exact integral_congr_ae (hkδ_lp.coeFn_toLp.mono fun p hp ↦ by dsimp only; rw [hp])
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hweak (hkδ_lp.toLp kδ))) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, torusDuhamel_def, torusDuhamel_def, add_sub_add_left_eq_sub]
  have hsub_1 : uIcc 0 (t - δ) ⊆ uIcc 0 t := by
    rw [uIcc_of_le (by linarith), uIcc_of_le ht.1]; exact fun s hs ↦ ⟨hs.1, by linarith [hs.2]⟩
  have hsub_2 : uIcc (t - δ) t ⊆ uIcc 0 t := by
    rw [uIcc_of_le (by linarith), uIcc_of_le ht.1]; exact fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
  have hIn := intervalIntegrable_torusDampedSemigroup (lam := lam) (γ := γ) hγ ht.1 (hwSeq_m n)
    (fun s hs y ↦ hwSeq_b n s ⟨hs.1, hs.2.trans ht.2⟩ y) x
  have hIw := intervalIntegrable_torusDampedSemigroup (lam := lam) (γ := γ) hγ ht.1 hw_m
    (fun s hs y ↦ hw_b s ⟨hs.1, hs.2.trans ht.2⟩ y) x
  rw [← intervalIntegral.integral_add_adjacent_intervals (hIn.mono_set hsub_1)
      (hIn.mono_set hsub_2),
    ← intervalIntegral.integral_add_adjacent_intervals (hIw.mono_set hsub_1)
      (hIw.mono_set hsub_2), hmain (wSeq n) (hwSeq_m n) (hwSeq_b n), hmain w hw_m hw_b]
  have h1 : |∫ p, hkδ_lp.toLp kδ p * wSeq n p.1 p.2 ∂μ -
      ∫ p, hkδ_lp.toLp kδ p * w p.1 p.2 ∂μ| < ε / 3 := by simpa [Real.dist_eq] using hN n hn
  have h2 := htail (wSeq n) (hwSeq_b n); have h3 := htail w hw_b
  set A := ∫ p, hkδ_lp.toLp kδ p * wSeq n p.1 p.2 ∂μ
  set B := ∫ p, hkδ_lp.toLp kδ p * w p.1 p.2 ∂μ
  set C := ∫ s in (t - δ)..t, torusDampedSemigroup lam γ (t - s) (wSeq n s) x
  set D := ∫ s in (t - δ)..t, torusDampedSemigroup lam γ (t - s) (w s) x
  have htri : |(A + C) - (B + D)| ≤ |A - B| + |C| + |D| := by
    rw [show (A + C) - (B + D) = (A - B) + (C - D) by ring]
    linarith [abs_add_le (A - B) (C - D), abs_sub C D]
  linarith

private lemma abs_torusDuhamel_sub_le_bielecki {d : ℕ} {K : ℕ} (hK : 0 < K) (T : ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : -1 / 2 < β) {L : ℝ≥0} (hL : LipschitzWith L (schellingH K T))
    {v₀₁ v₀₂ : UnitAddTorus (Fin d) → ℝ} {C₀ M₁ M₂ : ℝ} (hinit : ∀ y, |v₀₁ y - v₀₂ y| ≤ C₀)
    (hv₀₁_m : AEStronglyMeasurable v₀₁) (hv₀₁_b : ∀ y, |v₀₁ y| ≤ M₁)
    (hv₀₂_m : AEStronglyMeasurable v₀₂) (hv₀₂_b : ∀ y, |v₀₂ y| ≤ M₂)
    {u₁ u₂ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hu₁_c : ContinuousOn (Function.uncurry u₁) (Ioi 0 ×ˢ univ))
    (hu₂_c : ContinuousOn (Function.uncurry u₂) (Ioi 0 ×ˢ univ))
    {S t : ℝ} (hS : 0 ≤ S) (ht : 0 ≤ t)
    (hbound : ∀ s ∈ Ioc 0 t, ∀ z, Real.exp (-(2 * (L : ℝ) + 1) * s) * |u₁ s z - u₂ s z| ≤ S)
    (x : UnitAddTorus (Fin d)) :
    Real.exp (-(2 * (L : ℝ) + 1) * t) *
      |torusDuhamel (2 * β + 1) (4 * α) v₀₁
          (fun s y ↦ if 0 < s then schellingH K T (u₁ s y) else 0) t x -
        torusDuhamel (2 * β + 1) (4 * α) v₀₂
          (fun s y ↦ if 0 < s then schellingH K T (u₂ s y) else 0) t x| ≤ C₀ + (1 / 2) * S := by
  set M : ℝ := 2 * (L : ℝ) + 1; have hM : 0 < M := by positivity
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (hinit 0)
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp; linarith [hinit x]
  set g₁ : ℝ → UnitAddTorus (Fin d) → ℝ := fun r z ↦ if 0 < r then schellingH K T (u₁ r z) else 0
  set g₂ : ℝ → UnitAddTorus (Fin d) → ℝ := fun r z ↦ if 0 < r then schellingH K T (u₂ r z) else 0
  have hg₁_m : Measurable (Function.uncurry g₁) :=
    measurable_pos_time_ext ((continuous_schellingH hK T).comp_continuousOn hu₁_c)
  have hg₂_m : Measurable (Function.uncurry g₂) :=
    measurable_pos_time_ext ((continuous_schellingH hK T).comp_continuousOn hu₂_c)
  have hg₁_b : ∀ r ∈ Icc 0 t, ∀ z, |g₁ r z| ≤ 1 := fun r _ z ↦ by
    simp only [g₁]; split_ifs <;> simp [abs_schellingH_le_one]
  have hg₂_b : ∀ r ∈ Icc 0 t, ∀ z, |g₂ r z| ≤ 1 := fun r _ z ↦ by
    simp only [g₂]; split_ifs <;> simp [abs_schellingH_le_one]
  have hI₁ := intervalIntegrable_torusDampedSemigroup (lam := 2 * β + 1) (γ := 4 * α)
    (by positivity) ht hg₁_m hg₁_b x
  have hI₂ := intervalIntegrable_torusDampedSemigroup (lam := 2 * β + 1) (γ := 4 * α)
    (by positivity) ht hg₂_m hg₂_b x
  have hsub : torusDuhamel (2 * β + 1) (4 * α) v₀₁ g₁ t x -
      torusDuhamel (2 * β + 1) (4 * α) v₀₂ g₂ t x =
      torusDampedSemigroup (2 * β + 1) (4 * α) t (v₀₁ - v₀₂) x +
      ∫ r in (0 : ℝ)..t, (torusDampedSemigroup (2 * β + 1) (4 * α) (t - r) (g₁ r) x -
        torusDampedSemigroup (2 * β + 1) (4 * α) (t - r) (g₂ r) x) := by
    rw [torusDuhamel_def, torusDuhamel_def, torusDampedSemigroup_sub (by positivity)
      (integrable_torus_of_bounded hv₀₁_m hv₀₁_b) (integrable_torus_of_bounded hv₀₂_m hv₀₂_b),
      intervalIntegral.integral_sub hI₁ hI₂]; ring
  rw [hsub]
  have hinit_bd : |torusDampedSemigroup (2 * β + 1) (4 * α) t (v₀₁ - v₀₂) x| ≤ C₀ :=
    (abs_torusDampedSemigroup_le (by positivity) ht hinit x).trans
      (mul_le_of_le_one_left hC₀ (Real.exp_le_one_iff.mpr (by nlinarith)))
  have hint_bd : |∫ r in (0 : ℝ)..t,
      (torusDampedSemigroup (2 * β + 1) (4 * α) (t - r) (g₁ r) x -
        torusDampedSemigroup (2 * β + 1) (4 * α) (t - r) (g₂ r) x)| ≤
      (1 / 2) * S * Real.exp (M * t) := by
    rw [← Real.norm_eq_abs]
    have hstep : ‖∫ r in (0 : ℝ)..t,
        (torusDampedSemigroup (2 * β + 1) (4 * α) (t - r) (g₁ r) x -
          torusDampedSemigroup (2 * β + 1) (4 * α) (t - r) (g₂ r) x)‖ ≤
        ∫ r in (0 : ℝ)..t, (L : ℝ) * S * Real.exp (M * r) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht ?_
        ((by fun_prop : Continuous fun r ↦ (L : ℝ) * S * Real.exp (M * r)).intervalIntegrable 0 t)
      filter_upwards with r hr
      have hg₁r : Integrable (g₁ r) := integrable_torus_of_bounded
        (hg₁_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (hg₁_b r ⟨hr.1.le, hr.2⟩)
      have hg₂r : Integrable (g₂ r) := integrable_torus_of_bounded
        (hg₂_m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (hg₂_b r ⟨hr.1.le, hr.2⟩)
      rw [Real.norm_eq_abs, ← torusDampedSemigroup_sub (by positivity) hg₁r hg₂r]
      have hpt (z : UnitAddTorus (Fin d)) :
          |(g₁ r - g₂ r) z| ≤ (L : ℝ) * S * Real.exp (M * r) := by
        simp only [Pi.sub_apply, g₁, g₂, hr.1, ↓reduceIte]
        have hu : |u₁ r z - u₂ r z| ≤ S * Real.exp (M * r) := by
          have := mul_le_mul_of_nonneg_left (hbound r hr z) (Real.exp_pos (M * r)).le
          rw [← mul_assoc, ← Real.exp_add] at this; simpa [mul_comm] using this
        have hL' : |schellingH K T (u₁ r z) - schellingH K T (u₂ r z)| ≤
            (L : ℝ) * |u₁ r z - u₂ r z| := by simpa [Real.dist_eq] using hL.dist_le_mul _ _
        exact (hL'.trans (mul_le_mul_of_nonneg_left hu L.coe_nonneg)).trans_eq (by ring)
      exact (abs_torusDampedSemigroup_le (by positivity) (sub_nonneg.mpr hr.2) hpt x).trans
        (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [hr.2])))
    have hint_exp : ∫ r in (0 : ℝ)..t, Real.exp (M * r) = (Real.exp (M * t) - 1) / M := by
      have hd (r : ℝ) : HasDerivAt (fun s ↦ Real.exp (M * s) / M) (Real.exp (M * r)) r :=
        ((((hasDerivAt_id r).const_mul M).exp).div_const M).congr_deriv
          (by simp only [id_eq]; field_simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hd r)
        ((by fun_prop : Continuous fun r ↦ Real.exp (M * r)).intervalIntegrable 0 t)]
      simp [sub_div]
    refine hstep.trans ?_; rw [intervalIntegral.integral_const_mul, hint_exp]
    have hLM : (L : ℝ) / M ≤ 1 / 2 := (div_le_div_iff₀ hM two_pos).mpr (by linarith)
    calc (L : ℝ) * S * ((Real.exp (M * t) - 1) / M)
        = ((L : ℝ) / M) * (S * (Real.exp (M * t) - 1)) := by ring
      _ ≤ ((L : ℝ) / M) * (S * Real.exp (M * t)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith) hS) (div_nonneg L.coe_nonneg hM.le)
      _ ≤ (1 / 2) * (S * Real.exp (M * t)) :=
          mul_le_mul_of_nonneg_right hLM (mul_nonneg hS (Real.exp_pos _).le)
      _ = (1 / 2) * S * Real.exp (M * t) := by ring
  have htot := (abs_add_le _ _).trans (add_le_add hinit_bd hint_bd)
  have hexp_le : Real.exp (-M * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hmul := mul_le_mul_of_nonneg_left htot (Real.exp_pos (-M * t)).le
  have hcancel : Real.exp (-M * t) * (C₀ + (1 / 2) * S * Real.exp (M * t)) =
      Real.exp (-M * t) * C₀ + (1 / 2) * S := by
    have : Real.exp (-M * t) * Real.exp (M * t) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (1 / 2) * S * this
  linarith [mul_le_of_le_one_left hC₀ hexp_le]

/-! ### 1. Regularized Mild Equation and Existence-Uniqueness (`prop:solK`) -/

/-- Mild solution predicate for the regularized centered Schelling PDE on `[0, ∞) × 𝕋^d`. -/
def IsApproxMildSolution {d : ℕ} (K : ℕ) (T α β : ℝ)
    (v₀ : UnitAddTorus (Fin d) → ℝ) (v : ℝ → UnitAddTorus (Fin d) → ℝ) : Prop :=
  ContinuousOn (Function.uncurry v) (Ioi 0 ×ˢ univ) ∧ (∃ M : ℝ, ∀ t ≥ 0, ∀ x, |v t x| ≤ M) ∧
    ∀ t ≥ 0, ∀ x,
      v t x = torusDuhamel (2 * β + 1) (4 * α) v₀ (fun s y ↦ schellingH K T (v s y)) t x

/-- Definitional expansion of `IsApproxMildSolution`. -/
theorem isApproxMildSolution_def {d : ℕ} (K : ℕ) (T α β : ℝ)
    (v₀ : UnitAddTorus (Fin d) → ℝ) (v : ℝ → UnitAddTorus (Fin d) → ℝ) :
    IsApproxMildSolution K T α β v₀ v = (ContinuousOn (Function.uncurry v) (Ioi 0 ×ˢ univ) ∧
      (∃ M : ℝ, ∀ t ≥ 0, ∀ x, |v t x| ≤ M) ∧ ∀ t ≥ 0, ∀ x,
        v t x = torusDuhamel (2 * β + 1) (4 * α) v₀ (fun s y ↦ schellingH K T (v s y)) t x) :=
  rfl

@[simp]
theorem isApproxMildSolution_iff {d : ℕ} {K : ℕ} {T α β : ℝ}
    {v₀ : UnitAddTorus (Fin d) → ℝ} {v : ℝ → UnitAddTorus (Fin d) → ℝ} :
    IsApproxMildSolution K T α β v₀ v ↔ ContinuousOn (Function.uncurry v) (Ioi 0 ×ˢ univ) ∧
      (∃ M : ℝ, ∀ t ≥ 0, ∀ x, |v t x| ≤ M) ∧ ∀ t ≥ 0, ∀ x,
        v t x = torusDuhamel (2 * β + 1) (4 * α) v₀ (fun s y ↦ schellingH K T (v s y)) t x :=
  Iff.rfl

/-- Every mild solution of the regularized equation equals `v₀` at `t = 0`. -/
theorem IsApproxMildSolution.zero_eq {d : ℕ} {K : ℕ} {T α β : ℝ}
    {v₀ : UnitAddTorus (Fin d) → ℝ} {v : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hv : IsApproxMildSolution K T α β v₀ v) (x : UnitAddTorus (Fin d)) : v 0 x = v₀ x := by
  simpa using hv.2.2 0 le_rfl x

/-- Every mild solution of the regularized equation with `|v₀| ≤ 1`, `0 < α`, and `0 ≤ β`
satisfies `|v t x| ≤ 1` for all `t ≥ 0` and `x ∈ 𝕋^d`. -/
theorem IsApproxMildSolution.abs_le_one {d : ℕ} {K : ℕ} {T α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    {v₀ : UnitAddTorus (Fin d) → ℝ} (hv₀_b : ∀ x, |v₀ x| ≤ 1)
    {v : ℝ → UnitAddTorus (Fin d) → ℝ} (hv : IsApproxMildSolution K T α β v₀ v)
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin d)) : |v t x| ≤ 1 := by
  rw [hv.2.2 t ht x]
  exact abs_torusDuhamel_le_one hα hβ ht hv₀_b (fun s _ y ↦ abs_schellingH_le_one K T (v s y)) x

/-- Bielecki-weighted Lipschitz stability in the initial datum on `[0, τ] × 𝕋^d`. -/
theorem IsApproxMildSolution.abs_sub_le_of_init {d : ℕ} {K : ℕ} (hK : 0 < K) (T : ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : -1 / 2 < β)
    {v₀₁ v₀₂ : UnitAddTorus (Fin d) → ℝ} {C₀ : ℝ} (hinit : ∀ y, |v₀₁ y - v₀₂ y| ≤ C₀)
    (hv₀₁_m : AEStronglyMeasurable v₀₁) (hv₀₁_b : ∃ M₁, ∀ y, |v₀₁ y| ≤ M₁)
    (hv₀₂_m : AEStronglyMeasurable v₀₂) (hv₀₂_b : ∃ M₂, ∀ y, |v₀₂ y| ≤ M₂)
    {v₁ v₂ : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hv₁ : IsApproxMildSolution K T α β v₀₁ v₁) (hv₂ : IsApproxMildSolution K T α β v₀₂ v₂) :
    ∃ M > 0, ∀ {τ t : ℝ}, 0 ≤ t → t ≤ τ → ∀ x,
      |v₁ t x - v₂ t x| ≤ 2 * Real.exp (M * τ) * C₀ := by
  obtain ⟨L, hL⟩ := lipschitzWith_schellingH hK T
  set M : ℝ := 2 * (L : ℝ) + 1; have hM : 0 < M := by positivity
  have hC₀ : 0 ≤ C₀ := (abs_nonneg _).trans (hinit 0)
  refine ⟨M, hM, fun {τ t} ht htτ x ↦ ?_⟩
  obtain ⟨B₁, hB₁⟩ := hv₁.2.1; obtain ⟨B₂, hB₂⟩ := hv₂.2.1
  obtain ⟨M₁, hM₁⟩ := hv₀₁_b; obtain ⟨M₂, hM₂⟩ := hv₀₂_b
  set W : Set ℝ :=
    (fun p : ℝ × UnitAddTorus (Fin d) ↦ Real.exp (-M * p.1) * |v₁ p.1 p.2 - v₂ p.1 p.2|) ''
      (Icc 0 τ ×ˢ univ)
  have hW_ne : W.Nonempty := ⟨_, ⟨(0, 0), ⟨⟨le_rfl, ht.trans htτ⟩, trivial⟩, rfl⟩⟩
  have hW_bdd : BddAbove W := ⟨max B₁ 0 + max B₂ 0, by
    rintro _ ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩
    refine (mul_le_of_le_one_left (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))).trans ?_
    exact (abs_sub _ _).trans (add_le_add ((hB₁ s hs.1 y).trans (le_max_left _ _))
      ((hB₂ s hs.1 y).trans (le_max_left _ _)))⟩
  set S : ℝ := sSup W
  have hS0 : 0 ≤ S :=
    le_csSup_of_le hW_bdd ⟨(0, 0), ⟨⟨le_rfl, ht.trans htτ⟩, trivial⟩, rfl⟩ (by positivity)
  have hS_le : S ≤ C₀ + (1 / 2) * S := by
    refine csSup_le hW_ne ?_; rintro _ ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩; dsimp only
    have h₁ : v₁ s y = torusDuhamel (2 * β + 1) (4 * α) v₀₁
        (fun r z ↦ if 0 < r then schellingH K T (v₁ r z) else 0) s y :=
      (hv₁.2.2 s hs.1 y).trans
        (torusDuhamel_congr_pos hs.1 (fun r hr _ _ ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hr h).symm)
          y)
    have h₂ : v₂ s y = torusDuhamel (2 * β + 1) (4 * α) v₀₂
        (fun r z ↦ if 0 < r then schellingH K T (v₂ r z) else 0) s y :=
      (hv₂.2.2 s hs.1 y).trans
        (torusDuhamel_congr_pos hs.1 (fun r hr _ _ ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hr h).symm)
          y)
    rw [h₁, h₂]
    exact abs_torusDuhamel_sub_le_bielecki hK T hα hβ hL hinit hv₀₁_m hM₁ hv₀₂_m hM₂
      hv₁.1 hv₂.1 hS0 hs.1 (fun r hr z ↦
        le_csSup hW_bdd ⟨(r, z), ⟨⟨hr.1.le, hr.2.trans hs.2⟩, trivial⟩, rfl⟩) y
  have hmem : Real.exp (-M * t) * |v₁ t x - v₂ t x| ≤ 2 * C₀ :=
    (le_csSup hW_bdd ⟨(t, x), ⟨⟨ht, htτ⟩, trivial⟩, rfl⟩).trans (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hmem (Real.exp_pos (M * t)).le
  rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul.trans ((mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htτ hM.le))
    (by positivity)).trans_eq (by ring))

/-- Picard-Duhamel iterates approximating the regularized mild solution on `[0, ∞) × 𝕋^d`. -/
def schellingPicard {d : ℕ} (K : ℕ) (T α β : ℝ)
    (v₀ : UnitAddTorus (Fin d) → ℝ) : ℕ → ℝ → UnitAddTorus (Fin d) → ℝ
  | 0 => fun t x ↦ if t ≤ 0 then v₀ x else 0
  | n + 1 => fun t x ↦ if t ≤ 0 then v₀ x else torusDuhamel (2 * β + 1) (4 * α) v₀
      (fun s y ↦ if 0 < s then schellingH K T (schellingPicard K T α β v₀ n s y) else 0) t x

private lemma schellingPicard_succ_of_pos {d : ℕ} (K : ℕ) (T α β : ℝ)
    (v₀ : UnitAddTorus (Fin d) → ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) (x : UnitAddTorus (Fin d)) :
    schellingPicard K T α β v₀ (n + 1) t x = torusDuhamel (2 * β + 1) (4 * α) v₀
      (fun s y ↦ if 0 < s then schellingH K T (schellingPicard K T α β v₀ n s y) else 0) t x := by
  simp [schellingPicard, not_le.mpr ht]

private lemma continuousOn_schellingPicard {d : ℕ} {K : ℕ} (hK : 0 < K) (T : ℝ)
    {α β M₀ : ℝ} (hα : 0 < α) (hβ : -1 / 2 < β)
    {v₀ : UnitAddTorus (Fin d) → ℝ} (hv₀_m : AEStronglyMeasurable v₀)
    (hv₀_b : ∀ x, |v₀ x| ≤ M₀) (n : ℕ) :
    ContinuousOn (Function.uncurry (schellingPicard K T α β v₀ n)) (Ioi 0 ×ˢ univ) := by
  induction n with
  | zero =>
    refine (continuousOn_const (c := (0 : ℝ))).congr ?_
    rintro ⟨t, x⟩ ⟨ht, -⟩; simp [Function.uncurry, schellingPicard, not_le.mpr ht]
  | succ n ih =>
    rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩; have ht₀_pos : 0 < t₀ := ht₀
    set g : ℝ → UnitAddTorus (Fin d) → ℝ :=
      fun s y ↦ if 0 < s then schellingH K T (schellingPicard K T α β v₀ n s y) else 0
    have hg_m : Measurable (Function.uncurry g) :=
      measurable_pos_time_ext ((continuous_schellingH hK T).comp_continuousOn ih)
    have hg_b : ∀ r ∈ Icc 0 (t₀ + 1), ∀ z, |g r z| ≤ 1 := fun r _ z ↦ by
      simp only [g]; split_ifs <;> simp [abs_schellingH_le_one]
    have hc := continuousOn_torusDuhamel_Ioc (lam := 2 * β + 1) (γ := 4 * α) (τ := t₀ + 1)
      (by linarith) (by positivity) hv₀_m hv₀_b hg_m hg_b
    refine (((hc (t₀, x₀) ⟨⟨ht₀_pos, by linarith⟩, trivial⟩).continuousAt
      (prod_mem_nhds (Ioc_mem_nhds ht₀_pos (by linarith)) univ_mem)).congr ?_).continuousWithinAt
    filter_upwards [prod_mem_nhds (Ioi_mem_nhds ht₀_pos) univ_mem] with ⟨t, x⟩ htx
    exact (schellingPicard_succ_of_pos K T α β v₀ n htx.1 x).symm

private lemma abs_schellingPicard_le {d : ℕ} (K : ℕ) (T : ℝ)
    {α β M₀ : ℝ} (hα : 0 < α) (hβ : -1 / 2 < β) {v₀ : UnitAddTorus (Fin d) → ℝ}
    (hv₀_b : ∀ x, |v₀ x| ≤ M₀) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin d)) :
    |schellingPicard K T α β v₀ n t x| ≤ M₀ + 1 / (2 * β + 1) := by
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hv₀_b 0); have hlam : 0 < 2 * β + 1 := by linarith
  cases n with
  | zero =>
    simp only [schellingPicard]; split_ifs
    · exact (hv₀_b x).trans (le_add_of_nonneg_right (by positivity))
    · simp only [abs_zero]; positivity
  | succ n =>
    simp only [schellingPicard]; split_ifs
    · exact (hv₀_b x).trans (le_add_of_nonneg_right (by positivity))
    · exact abs_torusDuhamel_le_add_div hlam (by positivity) ht hv₀_b
        (fun _ _ _ ↦ by split_ifs <;> simp [abs_schellingH_le_one]) x

/-- Global mild solution `v_K(t, x)` to the regularized centered Schelling reaction-diffusion
equation. -/
def schellingApproxSol {d : ℕ} (K : ℕ) (T α β : ℝ)
    (v₀ : UnitAddTorus (Fin d) → ℝ) (t : ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  limUnder atTop fun n ↦ schellingPicard K T α β v₀ n t x

/-- Definitional expansion of `schellingApproxSol`. -/
theorem schellingApproxSol_def {d : ℕ} (K : ℕ) (T α β : ℝ)
    (v₀ : UnitAddTorus (Fin d) → ℝ) (t : ℝ) (x : UnitAddTorus (Fin d)) :
    schellingApproxSol K T α β v₀ t x =
      limUnder atTop fun n ↦ schellingPicard K T α β v₀ n t x := rfl

@[simp]
theorem schellingApproxSol_zero {d : ℕ} (K : ℕ) (T α β : ℝ) (v₀ : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) : schellingApproxSol K T α β v₀ 0 x = v₀ x := by
  have hc : (fun n ↦ schellingPicard K T α β v₀ n 0 x) = fun _ ↦ v₀ x := by
    ext n; cases n <;> simp [schellingPicard]
  simp only [schellingApproxSol, hc, tendsto_const_nhds.limUnder_eq]

private lemma tendstoUniformlyOn_schellingPicard {d : ℕ} {K : ℕ} (hK : 0 < K) (T : ℝ)
    {α β M₀ τ : ℝ} (hα : 0 < α) (hβ : -1 / 2 < β)
    {v₀ : UnitAddTorus (Fin d) → ℝ} (hv₀_m : AEStronglyMeasurable v₀) (hv₀_b : ∀ x, |v₀ x| ≤ M₀) :
    TendstoUniformlyOn
      (fun n (p : ℝ × UnitAddTorus (Fin d)) ↦ schellingPicard K T α β v₀ n p.1 p.2)
      (Function.uncurry (schellingApproxSol K T α β v₀)) atTop (Icc 0 τ ×ˢ univ) := by
  obtain ⟨L, hL⟩ := lipschitzWith_schellingH hK T
  set M : ℝ := 2 * (L : ℝ) + 1; set C₀ : ℝ := M₀ + 1 / (2 * β + 1)
  have hM : 0 < M := by positivity
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hv₀_b 0)
  have hlam : 0 < 2 * β + 1 := by linarith
  have hC₀ : 0 ≤ C₀ := by positivity
  have hbielecki : ∀ n : ℕ, ∀ {t : ℝ}, 0 ≤ t → ∀ x,
      Real.exp (-M * t) *
        |schellingPicard K T α β v₀ (n + 1) t x - schellingPicard K T α β v₀ n t x| ≤
        C₀ * (1 / 2) ^ n := by
    intro n; induction n with
    | zero =>
      intro t ht x; rcases ht.eq_or_lt with rfl | ht_pos
      · have : schellingPicard K T α β v₀ 1 0 x - schellingPicard K T α β v₀ 0 0 x = 0 := by
          simp [schellingPicard]
        rw [this, abs_zero, mul_zero]; positivity
      · have h0 : schellingPicard K T α β v₀ 0 t x = 0 := by
          simp [schellingPicard, not_le.mpr ht_pos]
        rw [h0, sub_zero, pow_zero, mul_one]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith))).trans
          (abs_schellingPicard_le K T hα hβ hv₀_b 1 ht x)
    | succ n ih =>
      intro t ht x; rcases ht.eq_or_lt with rfl | ht_pos
      · have : schellingPicard K T α β v₀ (n + 2) 0 x -
            schellingPicard K T α β v₀ (n + 1) 0 x = 0 := by simp [schellingPicard]
        rw [this, abs_zero, mul_zero]; positivity
      · rw [schellingPicard_succ_of_pos K T α β v₀ (n + 1) ht_pos x,
          schellingPicard_succ_of_pos K T α β v₀ n ht_pos x]
        have hb := abs_torusDuhamel_sub_le_bielecki hK T hα hβ hL (C₀ := 0) (fun y ↦ by simp)
          hv₀_m hv₀_b hv₀_m hv₀_b
          (continuousOn_schellingPicard hK T hα hβ hv₀_m hv₀_b (n + 1))
          (continuousOn_schellingPicard hK T hα hβ hv₀_m hv₀_b n)
          (by positivity : 0 ≤ C₀ * (1 / 2) ^ n) ht (fun s hs z ↦ ih hs.1.le z) x
        exact hb.trans_eq (by rw [pow_succ]; ring)
  set B : ℝ := C₀ * Real.exp (M * τ); have hB : 0 ≤ B := by positivity
  have hcauchy : UniformCauchySeqOn
      (fun n (p : ℝ × UnitAddTorus (Fin d)) ↦ schellingPicard K T α β v₀ n p.1 p.2)
      atTop (Icc 0 τ ×ˢ univ) := by
    rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
    have hlim : Tendsto (fun N : ℕ ↦ 2 * B * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul (2 * B)
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn p hp ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hstep (i : ℕ) : dist (schellingPicard K T α β v₀ i p.1 p.2)
        (schellingPicard K T α β v₀ (i + 1) p.1 p.2) ≤ B * (1 / 2) ^ i := by
      rw [dist_comm, Real.dist_eq]
      have h1 := mul_le_mul_of_nonneg_left (hbielecki i hp.1.1 p.2) (Real.exp_pos (M * p.1)).le
      rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul] at h1
      have hexp : Real.exp (M * p.1) ≤ Real.exp (M * τ) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp.1.2 hM.le)
      exact h1.trans ((mul_le_mul_of_nonneg_right hexp (by positivity)).trans_eq
        (by simp only [B]; ring))
    have htel : dist (schellingPicard K T α β v₀ m p.1 p.2)
        (schellingPicard K T α β v₀ (m + k) p.1 p.2) ≤ 2 * B * (1 / 2) ^ m := by
      refine (dist_le_range_sum_dist
        (fun i ↦ schellingPicard K T α β v₀ (m + i) p.1 p.2) k).trans
        ((Finset.sum_le_sum fun i _ ↦ hstep (m + i)).trans ?_)
      have h1 : ∑ i ∈ Finset.range k, B * (1 / 2 : ℝ) ^ (m + i) =
          B * (1 / 2) ^ m * ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring
      rw [h1, geom_sum_eq (by norm_num)]
      have hgeom : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) ≤ 2 := by
        rw [show ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2) ^ k) by ring]
        have hk0 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
        linarith
      exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (by ring)
    exact htel.trans_lt (hN m hm)
  refine hcauchy.tendstoUniformlyOn_of_tendsto fun p hp ↦ ?_
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hcauchy.cauchySeq hp)
  have hlim_eq : schellingApproxSol K T α β v₀ p.1 p.2 = y := hy.limUnder_eq
  simpa [Function.uncurry, hlim_eq] using hy

/-- Existence of a global mild solution to the regularized centered Schelling PDE. -/
theorem isApproxMildSolution_schellingApproxSol {d : ℕ} {K : ℕ} (hK : 0 < K) (T : ℝ)
    {α β M₀ : ℝ} (hα : 0 < α) (hβ : -1 / 2 < β)
    {v₀ : UnitAddTorus (Fin d) → ℝ} (hv₀_m : AEStronglyMeasurable v₀) (hv₀_b : ∀ x, |v₀ x| ≤ M₀) :
    IsApproxMildSolution K T α β v₀ (schellingApproxSol K T α β v₀) := by
  have hcont :
      ContinuousOn (Function.uncurry (schellingApproxSol K T α β v₀)) (Ioi 0 ×ˢ univ) := by
    rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩; have ht₀_pos : 0 < t₀ := ht₀
    have hunif := (tendstoUniformlyOn_schellingPicard (τ := t₀ + 1) hK T hα hβ hv₀_m hv₀_b).mono
      (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
    have hc := hunif.continuousOn ((Filter.Eventually.of_forall fun n ↦
      (continuousOn_schellingPicard hK T hα hβ hv₀_m hv₀_b n).mono
        (Set.prod_mono Ioc_subset_Ioi_self Subset.rfl)).frequently)
    exact ((hc (t₀, x₀) ⟨⟨ht₀_pos, by linarith⟩, trivial⟩).continuousAt
      (prod_mem_nhds (Ioc_mem_nhds ht₀_pos (by linarith)) univ_mem)).continuousWithinAt
  have hbdd : ∃ M : ℝ, ∀ t ≥ 0, ∀ x, |schellingApproxSol K T α β v₀ t x| ≤ M :=
    ⟨M₀ + 1 / (2 * β + 1), fun t ht x ↦ le_of_tendsto
      ((tendstoUniformlyOn_schellingPicard (τ := t) hK T hα hβ hv₀_m hv₀_b).tendsto_at
        (x := (t, x)) ⟨⟨ht, le_rfl⟩, trivial⟩).abs
      (Filter.Eventually.of_forall fun n ↦ abs_schellingPicard_le K T hα hβ hv₀_b n ht x)⟩
  refine ⟨hcont, hbdd, fun t ht x ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · obtain ⟨L, hL⟩ := lipschitzWith_schellingH hK T
    have hunif := tendstoUniformlyOn_schellingPicard (τ := t) hK T hα hβ hv₀_m hv₀_b
    have hpt_lhs : Tendsto (fun n ↦ schellingPicard K T α β v₀ (n + 1) t x)
        atTop (𝓝 (schellingApproxSol K T α β v₀ t x)) :=
      (hunif.tendsto_at (x := (t, x)) ⟨⟨ht, le_rfl⟩, trivial⟩).comp (tendsto_add_atTop_nat 1)
    set g : ℝ → UnitAddTorus (Fin d) → ℝ :=
      fun s y ↦ if 0 < s then schellingH K T (schellingApproxSol K T α β v₀ s y) else 0
    have hpt_rhs : Tendsto (fun n ↦ schellingPicard K T α β v₀ (n + 1) t x)
        atTop (𝓝 (torusDuhamel (2 * β + 1) (4 * α) v₀ g t x)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      set M : ℝ := 2 * (L : ℝ) + 1; have hM : 0 < M := by positivity
      have hδ : 0 < ε / (Real.exp (M * t) + 1) := by positivity
      obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif) _ hδ |>.exists_forall_of_atTop
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, schellingPicard_succ_of_pos K T α β v₀ n ht_pos x]
      set gn : ℝ → UnitAddTorus (Fin d) → ℝ :=
        fun s y ↦ if 0 < s then schellingH K T (schellingPicard K T α β v₀ n s y) else 0
      have hb : Real.exp (-M * t) * |torusDuhamel (2 * β + 1) (4 * α) v₀ gn t x -
            torusDuhamel (2 * β + 1) (4 * α) v₀ g t x| ≤
          0 + (1 / 2) * (ε / (Real.exp (M * t) + 1)) :=
        abs_torusDuhamel_sub_le_bielecki hK T hα hβ hL (C₀ := 0) (fun y ↦ by simp)
          hv₀_m hv₀_b hv₀_m hv₀_b (continuousOn_schellingPicard hK T hα hβ hv₀_m hv₀_b n) hcont
          hδ.le ht (fun s hs z ↦ by
            have := hN n hn (s, z) ⟨⟨hs.1.le, hs.2⟩, trivial⟩
            rw [Real.dist_eq, abs_sub_comm] at this
            exact (mul_le_of_le_one_left (abs_nonneg _)
              (Real.exp_le_one_iff.mpr (by nlinarith [hs.1]))).trans this.le) x
      have hmul := mul_le_mul_of_nonneg_left hb (Real.exp_pos (M * t)).le
      rw [← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul,
        zero_add] at hmul
      refine hmul.trans_lt ?_
      have hlt : Real.exp (M * t) / (Real.exp (M * t) + 1) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      have heq : Real.exp (M * t) * ((1 / 2) * (ε / (Real.exp (M * t) + 1))) =
          (Real.exp (M * t) / (Real.exp (M * t) + 1)) * (ε / 2) := by ring
      rw [heq]; nlinarith
    exact (tendsto_nhds_unique hpt_lhs hpt_rhs).trans
      (torusDuhamel_congr_pos ht (fun s hs _ _ ↦ by simp [g, hs]) x)

/-- Uniqueness of the regularized mild solution on `[0, ∞) × 𝕋^d`. -/
theorem eq_schellingApproxSol_of_isApproxMildSolution {d : ℕ} {K : ℕ} (hK : 0 < K) (T : ℝ)
    {α β M₀ : ℝ} (hα : 0 < α) (hβ : -1 / 2 < β)
    {v₀ : UnitAddTorus (Fin d) → ℝ} (hv₀_m : AEStronglyMeasurable v₀) (hv₀_b : ∀ x, |v₀ x| ≤ M₀)
    {v : ℝ → UnitAddTorus (Fin d) → ℝ} (hv : IsApproxMildSolution K T α β v₀ v)
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin d)) :
    v t x = schellingApproxSol K T α β v₀ t x := by
  obtain ⟨M, _, hlip⟩ := hv.abs_sub_le_of_init hK T hα hβ (C₀ := 0) (fun y ↦ by simp)
    hv₀_m ⟨M₀, hv₀_b⟩ hv₀_m ⟨M₀, hv₀_b⟩
    (isApproxMildSolution_schellingApproxSol hK T hα hβ hv₀_m hv₀_b)
  have hb := hlip ht le_rfl x; simp only [mul_zero, abs_nonpos_iff, sub_eq_zero] at hb; exact hb

/-- Uniform bound `|schellingApproxSol K T α β v₀ t x| ≤ 1` for `|v₀| ≤ 1`, `0 < K, α`, `0 ≤ β`. -/
theorem abs_schellingApproxSol_le_one {d : ℕ} {K : ℕ} (hK : 0 < K) (T : ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) {v₀ : UnitAddTorus (Fin d) → ℝ}
    (hv₀_m : AEStronglyMeasurable v₀) (hv₀_b : ∀ x, |v₀ x| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin d)) : |schellingApproxSol K T α β v₀ t x| ≤ 1 :=
  (isApproxMildSolution_schellingApproxSol hK T hα (by linarith) hv₀_m hv₀_b).abs_le_one
    hα hβ hv₀_b ht x

/-- Joint continuity of `schellingApproxSol` on `(0, ∞) × 𝕋^d`. -/
theorem continuousOn_schellingApproxSol_Ioi {d : ℕ} {K : ℕ} (hK : 0 < K) (T : ℝ)
    {α β M₀ : ℝ} (hα : 0 < α) (hβ : -1 / 2 < β)
    {v₀ : UnitAddTorus (Fin d) → ℝ} (hv₀_m : AEStronglyMeasurable v₀) (hv₀_b : ∀ x, |v₀ x| ≤ M₀) :
    ContinuousOn (Function.uncurry (schellingApproxSol K T α β v₀)) (Ioi 0 ×ˢ univ) :=
  (isApproxMildSolution_schellingApproxSol hK T hα hβ hv₀_m hv₀_b).1

/-- Joint continuity of `schellingApproxSol` on `[0, ∞) × 𝕋^d` when `v₀` is continuous. -/
theorem continuousOn_schellingApproxSol_Ici {d : ℕ} {K : ℕ} (hK : 0 < K) (T : ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : -1 / 2 < β) {v₀ : UnitAddTorus (Fin d) → ℝ}
    (hv₀ : Continuous v₀) :
    ContinuousOn (Function.uncurry (schellingApproxSol K T α β v₀)) (Ici 0 ×ˢ univ) := by
  have hsol := isApproxMildSolution_schellingApproxSol hK T hα hβ hv₀.aestronglyMeasurable
    (fun x ↦ (ContinuousMap.mk v₀ hv₀).norm_coe_le_norm x)
  rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩; have ht₀_ge : 0 ≤ t₀ := ht₀
  set g : ℝ → UnitAddTorus (Fin d) → ℝ :=
    fun s y ↦ if 0 < s then schellingH K T (schellingApproxSol K T α β v₀ s y) else 0
  have hg_m : Measurable (Function.uncurry g) :=
    measurable_pos_time_ext ((continuous_schellingH hK T).comp_continuousOn hsol.1)
  have hg_b : ∀ r ∈ Icc 0 (t₀ + 1), ∀ z, |g r z| ≤ 1 := fun r _ z ↦ by
    simp only [g]; split_ifs <;> simp [abs_schellingH_le_one]
  have hc : ContinuousOn (Function.uncurry (schellingApproxSol K T α β v₀))
      (Icc 0 (t₀ + 1) ×ˢ univ) :=
    (continuousOn_torusDuhamel_Icc (lam := 2 * β + 1) (γ := 4 * α) (τ := t₀ + 1)
      (by linarith) (by positivity) hv₀ hg_m hg_b).congr (by
        rintro ⟨t, x⟩ ⟨ht, -⟩
        exact (hsol.2.2 t ht.1 x).trans
          (torusDuhamel_congr_pos ht.1 (fun s hs _ _ ↦ by simp [g, hs]) x))
  have hnhds : Icc (0 : ℝ) (t₀ + 1) ×ˢ (univ : Set (UnitAddTorus (Fin d))) ∈
      𝓝[Ici 0 ×ˢ univ] (t₀, x₀) :=
    mem_nhdsWithin.mpr ⟨Iio (t₀ + 1) ×ˢ univ, isOpen_Iio.prod isOpen_univ,
      ⟨lt_add_one t₀, trivial⟩, fun p ⟨⟨ht_lt, _⟩, ⟨ht_ge, _⟩⟩ ↦ ⟨⟨ht_ge, ht_lt.le⟩, trivial⟩⟩
  exact (hc (t₀, x₀) ⟨⟨ht₀_ge, (lt_add_one t₀).le⟩, trivial⟩).mono_of_mem_nhdsWithin hnhds

/-- Equivalence between the `(2β + 1)`-damped mild equation and the `2β`-damped mild equation
with forcing `-r'_K(v)` for bounded solutions with `|v| ≤ 1`. -/
theorem isApproxMildSolution_rDeriv_iff {d : ℕ} (K : ℕ) (T : ℝ)
    {α β : ℝ} (hα : 0 < α) {v₀ : UnitAddTorus (Fin d) → ℝ} (hv₀_m : AEStronglyMeasurable v₀)
    (hv₀_b : ∀ x, |v₀ x| ≤ 1) {v : ℝ → UnitAddTorus (Fin d) → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Ioi 0 ×ˢ univ))
    (hv_b : ∀ t ≥ 0, ∀ x, |v t x| ≤ 1) :
    (∀ t ≥ 0, ∀ x,
      v t x = torusDuhamel (2 * β + 1) (4 * α) v₀ (fun s y ↦ schellingH K T (v s y)) t x) ↔
    (∀ t ≥ 0, ∀ x,
      v t x = torusDuhamel (2 * β) (4 * α) v₀ (fun s y ↦ -schellingRDeriv K T (v s y)) t x) := by
  set v₀' : UnitAddTorus (Fin d) → ℝ := fun x ↦ max (-1) (min 1 (hv₀_m.mk v₀ x))
  have hv₀'_m : Measurable v₀' :=
    measurable_const.max (measurable_const.min hv₀_m.stronglyMeasurable_mk.measurable)
  have hv₀'_b : ∀ x, |v₀' x| ≤ 1 := fun x ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hv₀'_ae : v₀' =ᵐ[volume] v₀ := by
    filter_upwards [hv₀_m.ae_eq_mk] with x hx
    have hb := abs_le.mp (hv₀_b x); simp only [v₀', ← hx, min_eq_right hb.2, max_eq_right hb.1]
  set v' : ℝ → UnitAddTorus (Fin d) → ℝ := fun t x ↦ if 0 < t then v t x else v₀' x
  have hv'_m : Measurable (Function.uncurry v') := by
    have hsum : Function.uncurry v' =
        (fun p : ℝ × UnitAddTorus (Fin d) ↦ if 0 < p.1 then v p.1 p.2 else 0) +
        (fun p : ℝ × UnitAddTorus (Fin d) ↦ if 0 < p.1 then (0 : ℝ) else v₀' p.2) := by
      ext ⟨t, x⟩; dsimp only [Function.uncurry, Pi.add_apply, v']; split_ifs <;> simp
    rw [hsum]; exact (measurable_pos_time_ext hv_cont).add
      (Measurable.ite (measurableSet_Ioi.preimage measurable_fst) measurable_const
        (hv₀'_m.comp measurable_snd))
  have hv'_b : ∀ t x, |v' t x| ≤ 1 := fun t x ↦ by
    simp only [v']; split_ifs with ht; exacts [hv_b t ht.le x, hv₀'_b x]
  have hcont_r : Continuous (schellingRDeriv K T) := by
    have h1 : schellingRDeriv K T = fun q ↦ -2 * ((1 - (q + 1) / 2) *
        (∑ k ∈ (Finset.range (K + 1)).filter (fun k : ℕ ↦ (k : ℤ) ≤ schellingKappa K T),
          (Nat.choose K k : ℝ) * (1 - (q + 1) / 2) ^ k * (1 - (1 - (q + 1) / 2)) ^ (K - k)) -
        ((q + 1) / 2) * (∑ k ∈ (Finset.range (K + 1)).filter
          (fun k : ℕ ↦ (k : ℤ) ≤ schellingKappa K T),
          (Nat.choose K k : ℝ) * ((q + 1) / 2) ^ k * (1 - (q + 1) / 2) ^ (K - k))) := by
      ext q; simp only [schellingRDeriv_def, schellingG_def, binomCdf_def]
    rw [h1]; fun_prop
  set g' : ℝ → UnitAddTorus (Fin d) → ℝ := fun s y ↦ -schellingRDeriv K T (v' s y)
  have hg'_m : Measurable (Function.uncurry g') := (hcont_r.measurable.comp hv'_m).neg
  have hg'_b : ∀ s y, |g' s y| ≤ 2 := fun s y ↦ by
    simp only [g', abs_neg, schellingRDeriv_def]; have hq := abs_le.mp (hv'_b s y)
    have hgb := schellingG_bounds K T (⟨by linarith, by linarith⟩ : (v' s y + 1) / 2 ∈ Icc 0 1)
    rw [abs_le]; constructor <;> linarith [hgb.1, hgb.2]
  have hH_eq : ∀ s y, schellingH K T (v' s y) = g' s y + 1 * v' s y := fun s y ↦ by
    have hq := abs_le.mp (hv'_b s y); have hg'e : g' s y = -schellingRDeriv K T (v' s y) := rfl
    rw [schellingH_def]; split_ifs <;> linarith
  have hduh (lam : ℝ) (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (x : UnitAddTorus (Fin d)) :
      torusDuhamel lam (4 * α) v₀' (fun s y ↦ f (v' s y)) t x =
        torusDuhamel lam (4 * α) v₀ (fun s y ↦ f (v s y)) t x := by
    rw [torusDuhamel_def, torusDuhamel_def, torusDampedSemigroup_congr_ae ht hv₀'_ae x]; congr 1
    refine intervalIntegral.integral_congr_ae ?_; rw [uIoc_of_le ht.le]
    filter_upwards with s hs; rw [show (fun y ↦ f (v' s y)) = fun y ↦ f (v s y) from
      funext fun y ↦ by simp [v', hs.1]]
  have hsh (t : ℝ) := torusDuhamel_shift_iff (lam := 2 * β) (μ := 1) (γ := 4 * α) (τ := t)
    (M₀ := 1) (M_g := 2) (M_v := 1) (by positivity) hv₀'_m.aestronglyMeasurable hv₀'_b
    hg'_m (fun s _ y ↦ hg'_b s y) hv'_m (fun s _ y ↦ hv'_b s y)
  constructor
  · intro hv t ht x; rcases ht.eq_or_lt with rfl | ht_pos
    · simpa using hv 0 le_rfl x
    · have hs := (hsh t).mp (fun s hs y ↦ by
        rcases hs.1.eq_or_lt with rfl | hs_pos
        · simp [v']
        · simp only [v', hs_pos, ↓reduceIte, ← hH_eq]
          rw [hduh (2 * β + 1) (schellingH K T) hs_pos y]; exact hv s hs.1 y) t ⟨ht, le_rfl⟩ x
      simp only [v', ht_pos, ↓reduceIte] at hs
      exact hs.trans (hduh (2 * β) (fun q ↦ -schellingRDeriv K T q) ht_pos x)
  · intro hv t ht x; rcases ht.eq_or_lt with rfl | ht_pos
    · simpa using hv 0 le_rfl x
    · have hs := (hsh t).mpr (fun s hs y ↦ by
        rcases hs.1.eq_or_lt with rfl | hs_pos
        · simp [v']
        · simp only [v', hs_pos, ↓reduceIte, g']
          rw [hduh (2 * β) (fun q ↦ -schellingRDeriv K T q) hs_pos y]; exact hv s hs.1 y) t
        ⟨ht, le_rfl⟩ x
      simp only [v', ht_pos, ↓reduceIte, ← hH_eq] at hs
      exact hs.trans (hduh (2 * β + 1) (schellingH K T) ht_pos x)

/-- `schellingApproxSol` satisfies the `2β`-damped mild equation with forcing `-r'_K(v)`. -/
theorem schellingApproxSol_eq_rDeriv_torusDuhamel {d : ℕ} {K : ℕ} (hK : 0 < K) (T : ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) {v₀ : UnitAddTorus (Fin d) → ℝ}
    (hv₀_m : AEStronglyMeasurable v₀) (hv₀_b : ∀ x, |v₀ x| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin d)) :
    schellingApproxSol K T α β v₀ t x = torusDuhamel (2 * β) (4 * α) v₀
      (fun s y ↦ -schellingRDeriv K T (schellingApproxSol K T α β v₀ s y)) t x := by
  have hβ' : -1 / 2 < β := by linarith
  have hsol := isApproxMildSolution_schellingApproxSol hK T hα hβ' hv₀_m hv₀_b
  exact (isApproxMildSolution_rDeriv_iff K T hα hv₀_m hv₀_b hsol.1
    (fun s hs y ↦ abs_schellingApproxSol_le_one hK T hα hβ hv₀_m hv₀_b hs y)).mp hsol.2.2 t ht x

/-! ### 2. Uncentered `[0, 1]`-Density Mild Solution (`eq:limitePDE-K`) -/

/-- Uncentered `[0, 1]`-density mild solution `u_K(t, x) = (v_K(t, x) + 1) / 2` to the finite-`K`
Schelling reaction-diffusion PDE with initial density `u₀`. -/
def schellingApproxDensitySol {d : ℕ} (K : ℕ) (T α β : ℝ)
    (u₀ : UnitAddTorus (Fin d) → ℝ) (t : ℝ) (x : UnitAddTorus (Fin d)) : ℝ :=
  (schellingApproxSol K T α β (fun y ↦ 2 * u₀ y - 1) t x + 1) / 2

/-- Definitional expansion of `schellingApproxDensitySol`. -/
theorem schellingApproxDensitySol_def {d : ℕ} (K : ℕ) (T α β : ℝ)
    (u₀ : UnitAddTorus (Fin d) → ℝ) (t : ℝ) (x : UnitAddTorus (Fin d)) :
    schellingApproxDensitySol K T α β u₀ t x =
      (schellingApproxSol K T α β (fun y ↦ 2 * u₀ y - 1) t x + 1) / 2 := rfl

@[simp]
theorem schellingApproxDensitySol_zero {d : ℕ} (K : ℕ) (T α β : ℝ)
    (u₀ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    schellingApproxDensitySol K T α β u₀ 0 x = u₀ x := by
  rw [schellingApproxDensitySol_def, schellingApproxSol_zero]; ring

/-- Centering recovery `2 * u_K(t, x) - 1 = v_K(t, x)`. -/
theorem two_mul_schellingApproxDensitySol_sub_one {d : ℕ} (K : ℕ) (T α β : ℝ)
    (u₀ : UnitAddTorus (Fin d) → ℝ) (t : ℝ) (x : UnitAddTorus (Fin d)) :
    2 * schellingApproxDensitySol K T α β u₀ t x - 1 =
      schellingApproxSol K T α β (fun y ↦ 2 * u₀ y - 1) t x := by
  rw [schellingApproxDensitySol_def]; ring

/-- Density bounds `schellingApproxDensitySol K T α β u₀ t x ∈ [0, 1]` when `u₀` takes values in
`[0, 1]`, `0 < K, α`, and `0 ≤ β`. -/
theorem schellingApproxDensitySol_mem_Icc {d : ℕ} {K : ℕ} (hK : 0 < K) (T : ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) {u₀ : UnitAddTorus (Fin d) → ℝ}
    (hu₀_m : AEStronglyMeasurable u₀) (hu₀_b : ∀ x, u₀ x ∈ Icc 0 1)
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin d)) :
    schellingApproxDensitySol K T α β u₀ t x ∈ Icc 0 1 := by
  have hv₀_m : AEStronglyMeasurable (fun y ↦ 2 * u₀ y - 1) :=
    (hu₀_m.const_mul 2).sub aestronglyMeasurable_const
  have hv₀_b : ∀ y, |2 * u₀ y - 1| ≤ 1 := fun y ↦
    abs_le.mpr ⟨by linarith [(hu₀_b y).1], by linarith [(hu₀_b y).2]⟩
  have hv := abs_le.mp (abs_schellingApproxSol_le_one hK T hα hβ hv₀_m hv₀_b ht x)
  rw [schellingApproxDensitySol_def]; exact ⟨by linarith, by linarith⟩

/-- Joint continuity of `schellingApproxDensitySol` on `(0, ∞) × 𝕋^d`. -/
theorem continuousOn_schellingApproxDensitySol_Ioi {d : ℕ} {K : ℕ} (hK : 0 < K) (T : ℝ)
    {α β M₀ : ℝ} (hα : 0 < α) (hβ : -1 / 2 < β)
    {u₀ : UnitAddTorus (Fin d) → ℝ} (hu₀_m : AEStronglyMeasurable u₀) (hu₀_b : ∀ x, |u₀ x| ≤ M₀) :
    ContinuousOn (Function.uncurry (schellingApproxDensitySol K T α β u₀)) (Ioi 0 ×ˢ univ) := by
  have hc := continuousOn_schellingApproxSol_Ioi hK T hα hβ
    (v₀ := fun y ↦ 2 * u₀ y - 1) ((hu₀_m.const_mul 2).sub aestronglyMeasurable_const)
    (M₀ := 2 * |M₀| + 1) (fun x ↦ (abs_sub _ _).trans (by
      rw [abs_mul, abs_of_pos two_pos, abs_one]
      linarith [(hu₀_b x).trans (le_abs_self M₀)]))
  exact ((hc.add (continuousOn_const (c := (1 : ℝ)))).div_const 2).congr fun ⟨t, x⟩ _ ↦
    schellingApproxDensitySol_def K T α β u₀ t x

/-- `schellingApproxDensitySol` satisfies the `2β`-damped mild equation with forcing
`β + g_K(u_K)`. -/
theorem schellingApproxDensitySol_eq_torusDuhamel {d : ℕ} {K : ℕ} (hK : 0 < K) (T : ℝ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) {u₀ : UnitAddTorus (Fin d) → ℝ}
    (hu₀_m : AEStronglyMeasurable u₀) (hu₀_b : ∀ x, u₀ x ∈ Icc 0 1)
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin d)) :
    schellingApproxDensitySol K T α β u₀ t x = torusDuhamel (2 * β) (4 * α) u₀
      (fun s y ↦ β + schellingG K T (schellingApproxDensitySol K T α β u₀ s y)) t x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  have hv₀_m : AEStronglyMeasurable (fun y ↦ 2 * u₀ y - 1) :=
    (hu₀_m.const_mul 2).sub aestronglyMeasurable_const
  have hv₀_b : ∀ y, |2 * u₀ y - 1| ≤ 1 := fun y ↦
    abs_le.mpr ⟨by linarith [(hu₀_b y).1], by linarith [(hu₀_b y).2]⟩
  have hu₀_abs : ∀ y, |u₀ y| ≤ 1 := fun y ↦ abs_le.mpr ⟨by linarith [(hu₀_b y).1], (hu₀_b y).2⟩
  set u := schellingApproxDensitySol K T α β u₀
  have hu_cont : ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ univ) :=
    continuousOn_schellingApproxDensitySol_Ioi hK T hα (by linarith) hu₀_m hu₀_abs
  have hcont_g : Continuous (schellingG K T) := by
    have h1 : schellingG K T = fun p ↦ (1 - p) *
        (∑ k ∈ (Finset.range (K + 1)).filter (fun k : ℕ ↦ (k : ℤ) ≤ schellingKappa K T),
          (Nat.choose K k : ℝ) * (1 - p) ^ k * (1 - (1 - p)) ^ (K - k)) -
        p * (∑ k ∈ (Finset.range (K + 1)).filter (fun k : ℕ ↦ (k : ℤ) ≤ schellingKappa K T),
          (Nat.choose K k : ℝ) * p ^ k * (1 - p) ^ (K - k)) := by
      ext p; simp only [schellingG_def, binomCdf_def]
    rw [h1]; fun_prop
  set g₂ : ℝ → UnitAddTorus (Fin d) → ℝ :=
    fun s y ↦ if 0 < s then 2 * schellingG K T (u s y) else 0
  have hg₂_m : Measurable (Function.uncurry g₂) :=
    measurable_pos_time_ext ((continuous_const.mul hcont_g).comp_continuousOn hu_cont)
  have hg₂_b : ∀ s ∈ Icc 0 t, ∀ y, |g₂ s y| ≤ 2 := fun s _ y ↦ by
    simp only [g₂]; split_ifs with hs0
    · have hum := schellingApproxDensitySol_mem_Icc hK T hα hβ hu₀_m hu₀_b hs0.le y
      have hgb := schellingG_bounds K T hum
      rw [abs_mul, abs_of_pos two_pos]
      exact mul_le_of_le_one_right zero_le_two
        (abs_le.mpr ⟨by linarith [hum.2, hgb.1], by linarith [hum.1, hgb.2]⟩)
    · norm_num
  have hv_eq : schellingApproxSol K T α β (fun y ↦ 2 * u₀ y - 1) t x =
      torusDuhamel (2 * β) (4 * α) (fun y ↦ 2 * u₀ y - 1) g₂ t x :=
    (schellingApproxSol_eq_rDeriv_torusDuhamel hK T hα hβ hv₀_m hv₀_b ht x).trans
      (torusDuhamel_congr_pos ht (fun s hs _ y ↦ by
        simp only [g₂, hs, ↓reduceIte, schellingRDeriv_def, u, schellingApproxDensitySol_def]
        ring) x)
  change (schellingApproxSol K T α β (fun y ↦ 2 * u₀ y - 1) t x + 1) / 2 = _
  rw [hv_eq, torusDuhamel_uncenter_eq (by positivity) ht hu₀_m hu₀_abs hg₂_m hg₂_b x]
  exact torusDuhamel_congr_pos ht (fun s hs _ y ↦ by simp only [g₂, hs, ↓reduceIte]; ring) x

end Papers.arxiv_2302_09866
