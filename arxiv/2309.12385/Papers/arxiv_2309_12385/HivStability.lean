module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhoana P. Romero-Leiton, Idriss Sekkak,
   Julien Arino, Bouchra Nasri, "Mathematical modelling of the first HIV/ZIKV co-infection cases
   in Colombia and Brazil", arXiv:2309.12385 (v1), https://arxiv.org/abs/2309.12385v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12385.HivModel

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Local and Global Stability of the HIV/AIDS Submodel

Complete stability classification for the three-compartment HIV/AIDS submodel `(S, I_h, A)` on
`EuclideanSpace ℝ (Fin 3)` under standard Lean axioms:
- When `hivRh < 1`, the disease-free equilibrium `hivDFE` is locally asymptotically stable and
  globally asymptotically stable in `hivOmega`, while the algebraic endemic point `hivEndemic` is
  not Lyapunov stable.
- When `1 < hivRh`, `hivDFE` is not Lyapunov stable and `hivEndemic` is locally asymptotically
  stable and globally asymptotically stable in `{x ∈ hivOmega Λ μ | 0 < x 1}`.
- Formal refutation (Erratum 1) of the paper's claim that `hivEndemic` is globally asymptotically
  stable on all of `hivOmega`: `hivDFE ∈ hivOmega` is an invariant boundary equilibrium whose
  constant trajectory fails to converge to `hivEndemic`.

## Main declarations

* **Subcritical regime (`hivRh < 1`)**: `hiv_dfe_las_of_Rh_lt_one`, `hiv_dfe_gas_of_Rh_lt_one`,
  `not_isLyapunovStable_hivEndemic_of_Rh_lt_one`.
* **Supercritical regime (`1 < hivRh`)**: `not_isLyapunovStable_hivDFE_of_one_lt_Rh`,
  `hiv_endemic_las_of_one_lt_Rh`, `hiv_endemic_gas_of_one_lt_Rh`.
* **Invariant-boundary erratum witness**:
  `not_isGloballyAsymptoticallyStableIn_hivOmega_hivEndemic_of_one_lt_Rh`,
  `exists_hivEndemic_not_gas_on_hivOmega`.

## Source correspondence

* Paper: `arXiv:2309.12385v1` (`Template3.tex`).
* Proposition `\label{lemma_hiv}` (`Template3.tex:407-413`) and Section `\label{sec-hiv-only}`.
* Appendices `\label{appendix:A1}` and `\label{appendix:A2}` (`Template3.tex:1300-1369`).

## Formalization Notes

* In `\label{lemma_hiv}` item ii (`Template3.tex:411`) and `\label{appendix:A2}`
  (`Template3.tex:1367-1368`), `E_h*` is stated to be GAS in `Ω_h`, overlooking the invariant
  disease-free equilibrium `E_{h_0} ∈ Ω_h`. We prove GAS on `{x ∈ hivOmega Λ μ | 0 < x 1}` and
  refute GAS on `hivOmega` in `exists_hivEndemic_not_gas_on_hivOmega`.
-/

public section

namespace Papers.arxiv_2309_12385

open Filter Matrix Metric Set Topology
open scoped NNReal

/-! ### 1. Shared Analytical Helpers -/

private lemma hasDerivAt_coord {y : ℝ → EuclideanSpace ℝ (Fin 3)} {y' : EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} (hy : HasDerivAt y y' t) (i : Fin 3) :
    HasDerivAt (fun r ↦ y r i) (y' i) t :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t
    hy.hasDerivWithinAt).hasDerivAt univ_mem

private lemma hasDerivWithinAt_coord_Ici_of_global {Λ β_h σ₁ μ μ_h : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsGlobalForwardODESol (hivField Λ β_h σ₁ μ μ_h) univ (x 0) x)
    (i : Fin 3) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun r ↦ x r i) (hivField Λ β_h σ₁ μ μ_h (x s) i) (Ici s) s :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt s
    (hx.hasDerivWithinAt_Ici hs)

private lemma continuousOn_coord_Ici_of_global {Λ β_h σ₁ μ μ_h : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsGlobalForwardODESol (hivField Λ β_h σ₁ μ μ_h) univ (x 0) x) (i : Fin 3) :
    ContinuousOn (fun r ↦ x r i) (Ici 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx.continuousOn

private lemma tendsto_const_of_hasDerivWithinAt_linear {a r L : ℝ} {y y' f : ℝ → ℝ}
    (hr : 0 < r) (hy_cont : ContinuousOn y (Ici a))
    (hy_deriv : ∀ s ∈ Ici a, HasDerivWithinAt y (y' s) (Ici s) s)
    (hy_eq : ∀ s ∈ Ici a, y' s = -r * (y s - L) + f s)
    (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := (r * ε) / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨T_f, hT_f⟩ := Metric.tendsto_atTop.mp hf δ hδ
  let T₀ : ℝ := max a T_f
  have hT₀ : ∀ s ≥ T₀, |f s| ≤ δ ∧ a ≤ s := fun s hs ↦ by
    have hdist := hT_f s ((le_max_right a T_f).trans hs)
    rw [Real.dist_eq, sub_zero] at hdist
    exact ⟨hdist.le, (le_max_left a T_f).trans hs⟩
  let z : ℝ → ℝ := fun s ↦ y s - L
  let negz : ℝ → ℝ := fun s ↦ -z s
  have hz_cont : ContinuousOn z (Ici T₀) :=
    (hy_cont.mono (Ici_subset_Ici.mpr (hT₀ T₀ le_rfl).2)).sub continuousOn_const
  have hz_pos_deriv : ∀ s ∈ Ici T₀, HasDerivWithinAt z (y' s) (Ici s) s := fun s hs ↦
    (hy_deriv s ((hT₀ s hs).2)).sub_const L
  have hz_neg_deriv : ∀ s ∈ Ici T₀, HasDerivWithinAt negz (-y' s) (Ici s) s :=
    fun s hs ↦ (hz_pos_deriv s hs).neg
  have hz_pos_le : ∀ s ∈ Ici T₀, y' s ≤ -r * z s + δ := fun s hs ↦ by
    have hbd := (abs_le.mp (hT₀ s hs).1).2
    rw [hy_eq s (hT₀ s hs).2]
    dsimp [z]
    linarith
  have hz_neg_le : ∀ s ∈ Ici T₀, -y' s ≤ -r * negz s + δ := fun s hs ↦ by
    have hbd := (abs_le.mp (hT₀ s hs).1).1
    rw [hy_eq s (hT₀ s hs).2]
    dsimp [negz, z]
    linarith
  have hexp_lim : Tendsto (fun t : ℝ ↦ |z T₀| * Real.exp (-r * (t - T₀))) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun t : ℝ ↦ Real.exp (-r * (t - T₀))) atTop (𝓝 0) := by
      have ht : Tendsto (fun t : ℝ ↦ r * (t - T₀)) atTop atTop :=
        ((tendsto_atTop_add_const_right atTop (-T₀) tendsto_id).const_mul_atTop hr).congr
          fun t ↦ by simp only [id_eq]; ring
      simpa only [Function.comp_def, neg_mul] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
    simpa only [mul_zero] using hcomp.const_mul |z T₀|
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hexp_lim (ε / 2) (half_pos hε)
  refine ⟨max T₀ T₁, fun t ht ↦ ?_⟩
  have ht₀ : T₀ ≤ t := (le_max_left _ _).trans ht
  have ht₁ : T₁ ≤ t := (le_max_right _ _).trans ht
  have hup := ODE.le_affine_exp_of_hasDerivWithinAt_le hr hz_cont hz_pos_deriv hz_pos_le ht₀
  have hdn := ODE.le_affine_exp_of_hasDerivWithinAt_le
    (V := negz) hr hz_cont.neg hz_neg_deriv hz_neg_le ht₀
  dsimp only [negz] at hdn
  have hexp_pos : 0 < Real.exp (-r * (t - T₀)) := Real.exp_pos _
  have hone_sub : 1 - Real.exp (-r * (t - T₀)) ≤ 1 := by linarith
  have hcoeff : δ / r = ε / 2 := by dsimp [δ]; field_simp [hr.ne']
  have hterm_up : z T₀ * Real.exp (-r * (t - T₀)) ≤ |z T₀| * Real.exp (-r * (t - T₀)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hexp_pos.le
  have hterm_dn : -z T₀ * Real.exp (-r * (t - T₀)) ≤ |z T₀| * Real.exp (-r * (t - T₀)) :=
    mul_le_mul_of_nonneg_right (neg_le_abs _) hexp_pos.le
  have htail_le : (δ / r) * (1 - Real.exp (-r * (t - T₀))) ≤ ε / 2 := by
    rw [hcoeff]
    nlinarith
  have hexp_lt : |z T₀| * Real.exp (-r * (t - T₀)) < ε / 2 := by
    have hdist := hT₁ t ht₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (abs_nonneg _) hexp_pos.le)] at hdist
    exact hdist
  have habs_lt : |z t| < ε := abs_lt.mpr ⟨by linarith, by linarith⟩
  simpa only [Real.dist_eq, z] using habs_lt

private lemma tendsto_euclidean3_of_coords {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    {e : EuclideanSpace ℝ (Fin 3)}
    (h0 : Tendsto (fun t ↦ x t 0) atTop (𝓝 (e 0)))
    (h1 : Tendsto (fun t ↦ x t 1) atTop (𝓝 (e 1)))
    (h2 : Tendsto (fun t ↦ x t 2) atTop (𝓝 (e 2))) :
    Tendsto x atTop (𝓝 e) := by
  let eqv := (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hfun : Tendsto (fun t ↦ (fun i : Fin 3 ↦ x t i)) atTop (𝓝 (fun i : Fin 3 ↦ e i)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have heq : x = fun t ↦ eqv (fun i : Fin 3 ↦ x t i) := by
    ext t i; rfl
  have hee : e = eqv (fun i : Fin 3 ↦ e i) := by
    ext i; rfl
  rw [heq, hee]
  exact (eqv.continuous.tendsto _).comp hfun

private lemma not_isLyapunovStable_hivField_of_planar_det_neg
    {Λ β_h σ₁ μ μ_h : ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hx₀ : hivField Λ β_h σ₁ μ μ_h x₀ = 0)
    (hM : M = Matrix.of
      ![![-(β_h * x₀ 1 + μ), -β_h * x₀ 0], ![β_h * x₀ 1, β_h * x₀ 0 - (σ₁ + μ)]])
    (hdet : M.det < 0) :
    ¬ ODE.IsLyapunovStable (hivField Λ β_h σ₁ μ μ_h) x₀ := by
  let g : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (Λ - β_h * p.2 * p.1 - μ * p.1, β_h * p.2 * p.1 - (σ₁ + μ) * p.2)
  let p₀ : ℝ × ℝ := (x₀ 0, x₀ 1)
  have hg0 : g p₀ = (0, 0) := by
    have h0 : hivField Λ β_h σ₁ μ μ_h x₀ 0 = 0 := by rw [hx₀]; rfl
    have h1 : hivField Λ β_h σ₁ μ μ_h x₀ 1 = 0 := by rw [hx₀]; rfl
    rw [hivField_apply_zero] at h0
    rw [hivField_apply_one] at h1
    exact Prod.ext h0 h1
  have hg_smooth : ContDiff ℝ ⊤ g := by
    have h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.1) := (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff
    have h2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2) := (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff
    fun_prop
  have hg_fderiv : HasFDerivAt g (ODE.prodMatrixCLM M) p₀ := by
    let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
    let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hp1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) fst p₀ := fst.hasFDerivAt
    have hp2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) snd p₀ := snd.hasFDerivAt
    have hprod : HasFDerivAt (fun p : ℝ × ℝ ↦ β_h * p.2 * p.1)
        ((β_h * p₀.2) • fst + (β_h * p₀.1) • snd) p₀ := by
      refine ((hp2.const_mul β_h).mul hp1).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [fst, snd]
      ring
    have hg1 := ((hasFDerivAt_const Λ p₀).sub hprod).sub (hp1.const_mul μ)
    have hg2 := hprod.sub (hp2.const_mul (σ₁ + μ))
    refine (hg1.prodMk hg2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ Prod.ext ?_ ?_
    · simp [ODE.prodMatrixCLM_apply, hM, fst, snd, p₀]; ring
    · simp [ODE.prodMatrixCLM_apply, hM, fst, snd, p₀]; ring
  have hnot : ¬ ODE.IsLyapunovStable g p₀ :=
    ODE.not_isLyapunovStable_of_contDiffAt_det_neg hg0 (hg_smooth.contDiffAt.of_le le_top)
      hg_fderiv hdet
  intro hstab
  apply hnot
  refine ODE.isLyapunovStable_iff.mpr ⟨hg0, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, h3d⟩ := (ODE.isLyapunovStable_iff.mp hstab).2 ε hε
  refine ⟨δ / 2, half_pos hδ, fun T hT p hp hp0 t ht ↦ ?_⟩
  let vf : ℝ → ℝ → ℝ := fun s a ↦ σ₁ * (p s).2 - (μ_h + μ) * a
  have hvf_cont : ∀ a : ℝ, ContinuousOn (fun s ↦ vf s a) (Icc 0 T) := fun a ↦ by
    have hp2_cont : ContinuousOn (fun s ↦ (p s).2) (Icc 0 T) :=
      continuous_snd.comp_continuousOn hp.continuousOn
    fun_prop
  have hvf_lip : ∀ s ∈ Icc 0 T, LipschitzWith ‖μ_h + μ‖₊ (vf s) := fun s _ ↦
    LipschitzWith.of_dist_le_mul fun a₁ a₂ ↦ by
      simp only [vf, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs]
      rw [show σ₁ * (p s).2 - (μ_h + μ) * a₁ - (σ₁ * (p s).2 - (μ_h + μ) * a₂) =
          -(μ_h + μ) * (a₁ - a₂) by ring, abs_mul, abs_neg]
  obtain ⟨a, _, ha0, ha_deriv, _⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz hT hvf_cont hvf_lip (x₀ 2)
  let x : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ WithLp.toLp 2 ![(p s).1, (p s).2, a s]
  have hx_eq_sum : ∀ s : ℝ, x s =
      (p s).1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      (p s).2 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      a s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := fun s ↦ by
    ext i
    fin_cases i <;> simp [x, EuclideanSpace.single]
  have hx_sol : ODE.IsLocalForwardODESol (hivField Λ β_h σ₁ μ μ_h) univ (x 0) T x := by
    refine ODE.isLocalForwardODESol_iff.mpr ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
    have hp_d := hp.hasDerivWithinAt hs
    have hp1_d : HasDerivWithinAt (fun r ↦ (p r).1) (g (p s)).1 (Icc 0 T) s :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hp_d
    have hp2_d : HasDerivWithinAt (fun r ↦ (p r).2) (g (p s)).2 (Icc 0 T) s :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hp_d
    have hcomb :=
      ((hp1_d.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
        (hp2_d.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
        ((ha_deriv s hs).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
    rw [show x = fun s ↦
        (p s).1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (p s).2 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        a s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) from funext hx_eq_sum]
    refine hcomb.congr_deriv ?_
    ext i
    fin_cases i
    · simp [hivField_apply_zero, g, EuclideanSpace.single]
    · simp [hivField_apply_one, g, EuclideanSpace.single]
    · simp [hivField_apply_two, vf, EuclideanSpace.single]
  have hx0_lt : ‖x 0 - x₀‖ < δ := by
    have h0_lt : |(p 0).1 - p₀.1| < δ / 2 :=
      (norm_fst_le (p 0 - p₀)).trans_lt hp0
    have h1_lt : |(p 0).2 - p₀.2| < δ / 2 :=
      (norm_snd_le (p 0 - p₀)).trans_lt hp0
    have hsq_lt : ‖x 0 - x₀‖ ^ 2 < δ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have hc0 : (x 0 - x₀) 0 = (p 0).1 - p₀.1 := by simp [x, p₀]
      have hc1 : (x 0 - x₀) 1 = (p 0).2 - p₀.2 := by simp [x, p₀]
      have hc2 : (x 0 - x₀) 2 = 0 := by simp [x, ha0]
      rw [hc0, hc1, hc2, zero_pow two_ne_zero, add_zero]
      have hsq0 : ((p 0).1 - p₀.1) ^ 2 < (δ / 2) ^ 2 := by
        rw [← sq_abs]
        exact (sq_lt_sq₀ (abs_nonneg _) (half_pos hδ).le).mpr h0_lt
      have hsq1 : ((p 0).2 - p₀.2) ^ 2 < (δ / 2) ^ 2 := by
        rw [← sq_abs]
        exact (sq_lt_sq₀ (abs_nonneg _) (half_pos hδ).le).mpr h1_lt
      nlinarith
    exact (sq_lt_sq₀ (norm_nonneg _) hδ.le).mp hsq_lt
  have hxt_lt : ‖x t - x₀‖ < ε := h3d T hT x hx_sol hx0_lt t ht
  have hpt0 : ‖(p t - p₀).1‖ < ε := by
    have hc : ‖(p t - p₀).1‖ = ‖(x t - x₀) 0‖ := by simp [x, p₀]
    rw [hc]
    exact (PiLp.norm_apply_le (x t - x₀) 0).trans_lt hxt_lt
  have hpt1 : ‖(p t - p₀).2‖ < ε := by
    have hc : ‖(p t - p₀).2‖ = ‖(x t - x₀) 1‖ := by simp [x, p₀]
    rw [hc]
    exact (PiLp.norm_apply_le (x t - x₀) 1).trans_lt hxt_lt
  simpa only [Prod.norm_def, max_lt_iff] using ⟨hpt0, hpt1⟩

/-! ### 2. Subcritical Regime (`hivRh < 1`) -/

/-- When `hivRh Λ β_h σ₁ μ < 1`, the disease-free equilibrium `hivDFE Λ μ` is locally
asymptotically stable (`\label{lemma_hiv}` item i). -/
theorem hiv_dfe_las_of_Rh_lt_one {Λ β_h σ₁ μ μ_h : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hμ : 0 < μ) (hμ_h : 0 ≤ μ_h) (hRh : hivRh Λ β_h σ₁ μ < 1) :
    ODE.IsLocallyAsymptoticallyStable (hivField Λ β_h σ₁ μ μ_h) (hivDFE Λ μ) :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitzMatrix
    (hivField_hivDFE hμ.ne')
    (hasFDerivAt_hivField Λ β_h σ₁ μ μ_h (hivDFE Λ μ))
    (isHurwitzStable_hivJacobian_hivDFE hσ₁ hμ hμ_h hRh)

/-- When `hivRh Λ β_h σ₁ μ < 1`, the disease-free equilibrium `hivDFE Λ μ` is globally
asymptotically stable in `hivOmega Λ μ`
(`\label{lemma_hiv}` item i, Appendix `\label{appendix:A1}`). -/
theorem hiv_dfe_gas_of_Rh_lt_one {Λ β_h σ₁ μ μ_h : ℝ}
    (hΛ : 0 ≤ Λ) (hβ : 0 ≤ β_h) (hσ₁ : 0 ≤ σ₁) (hμ : 0 < μ) (hμ_h : 0 ≤ μ_h)
    (hRh : hivRh Λ β_h σ₁ μ < 1) :
    ODE.IsGloballyAsymptoticallyStableIn (hivField Λ β_h σ₁ μ μ_h) (hivOmega Λ μ)
      (hivDFE Λ μ) := by
  refine ODE.isGloballyAsymptoticallyStableIn_iff.mpr ⟨hivDFE_mem_hivOmega hΛ hμ,
    (hiv_dfe_las_of_Rh_lt_one hσ₁ hμ hμ_h hRh).isLyapunovStable, fun x hx hx0 ↦ ?_⟩
  have hxΩ : ∀ t ≥ 0, x t ∈ hivOmega Λ μ :=
    isPositivelyInvariant_hivOmega hΛ hσ₁ hμ hμ_h x hx hx0
  have hσμ : 0 < σ₁ + μ := by linarith
  let lam : ℝ := (σ₁ + μ) * (1 - hivRh Λ β_h σ₁ μ)
  have hlam : 0 < lam := mul_pos hσμ (sub_pos.mpr hRh)
  have hx1_le : ∀ t ≥ 0, x t 1 ≤ x 0 1 * Real.exp (-lam * t) := fun t ht ↦ by
    have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (a := 0) (lam := lam)
      (continuousOn_coord_Ici_of_global hx 1)
      (fun s hs ↦ hasDerivWithinAt_coord_Ici_of_global hx 1 hs)
      (fun s hs ↦ by
        have hbd := (hivField_one_div_le_of_mem_hivOmega (μ_h := μ_h) hβ hσ₁ hμ hRh.le
          (hxΩ s hs)).1
        have hmul := (div_le_iff₀ hσμ).mp hbd
        calc hivField Λ β_h σ₁ μ μ_h (x s) 1
            ≤ (hivRh Λ β_h σ₁ μ - 1) * x s 1 * (σ₁ + μ) := hmul
          _ = -lam * x s 1 := by dsimp [lam]; ring)
      ht
    simpa only [sub_zero] using hcomp
  have hx1_lim : Tendsto (fun t ↦ x t 1) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun t ↦ x 0 1 * Real.exp (-lam * t)) ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (mem_hivOmega_iff.mp (hxΩ t ht)).1 1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hx1_le t ht
    · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, id_eq, neg_mul] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hlam)
      simpa only [mul_zero] using hexp.const_mul (x 0 1)
  have hx0_lim : Tendsto (fun t ↦ x t 0) atTop (𝓝 (Λ / μ)) := by
    refine tendsto_const_of_hasDerivWithinAt_linear (f := fun s ↦ -β_h * x s 1 * x s 0) hμ
      (continuousOn_coord_Ici_of_global hx 0)
      (fun s hs ↦ hasDerivWithinAt_coord_Ici_of_global hx 0 hs)
      (fun s _ ↦ by
        rw [hivField_apply_zero]
        field_simp [hμ.ne']
        ring)
      ?_
    have hf_lim : Tendsto (fun t ↦ -β_h * x t 1 * x t 0) atTop (𝓝 0) := by
      have hbound : ∀ᶠ t in atTop, ‖-β_h * x t 1 * x t 0‖ ≤ β_h * (Λ / μ) * x t 1 := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hmem := mem_hivOmega_iff.mp (hxΩ t ht)
        have h0_nn : 0 ≤ x t 0 := hmem.1 0
        have h1_nn : 0 ≤ x t 1 := hmem.1 1
        have h2_nn : 0 ≤ x t 2 := hmem.1 2
        have h0_le : x t 0 ≤ Λ / μ := by linarith [hmem.2]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg hβ,
          abs_of_nonneg h1_nn, abs_of_nonneg h0_nn]
        calc β_h * x t 1 * x t 0 ≤ β_h * x t 1 * (Λ / μ) :=
            mul_le_mul_of_nonneg_left h0_le (mul_nonneg hβ h1_nn)
          _ = β_h * (Λ / μ) * x t 1 := by ring
      exact squeeze_zero_norm' hbound
        (by simpa only [mul_zero] using hx1_lim.const_mul (β_h * (Λ / μ)))
    exact hf_lim
  have hx2_lim : Tendsto (fun t ↦ x t 2) atTop (𝓝 0) :=
    tendsto_const_of_hasDerivWithinAt_linear (r := μ_h + μ) (f := fun s ↦ σ₁ * x s 1)
      (by linarith)
      (continuousOn_coord_Ici_of_global hx 2)
      (fun s hs ↦ hasDerivWithinAt_coord_Ici_of_global hx 2 hs)
      (fun s _ ↦ by rw [hivField_apply_two]; ring)
      (by simpa only [mul_zero] using hx1_lim.const_mul σ₁)
  refine tendsto_euclidean3_of_coords ?_ ?_ ?_
  · simpa only [hivDFE_apply_zero] using hx0_lim
  · simpa only [hivDFE_apply_one] using hx1_lim
  · simpa only [hivDFE_apply_two] using hx2_lim

/-- When `hivRh Λ β_h σ₁ μ < 1`, the algebraic endemic point `hivEndemic` is not Lyapunov stable
(`\label{lemma_hiv}` item i). -/
theorem not_isLyapunovStable_hivEndemic_of_Rh_lt_one {Λ β_h σ₁ μ μ_h : ℝ}
    (hβ : β_h ≠ 0) (hσ₁ : 0 ≤ σ₁) (hμ : 0 < μ) (hμ_h : 0 ≤ μ_h)
    (hRh : hivRh Λ β_h σ₁ μ < 1) :
    ¬ ODE.IsLyapunovStable (hivField Λ β_h σ₁ μ μ_h) (hivEndemic Λ β_h σ₁ μ μ_h) := by
  have hσμ : σ₁ + μ ≠ 0 := by linarith
  have hμh : μ_h + μ ≠ 0 := by linarith
  let e := hivEndemic Λ β_h σ₁ μ μ_h
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of
    ![![-(β_h * e 1 + μ), -β_h * e 0], ![β_h * e 1, β_h * e 0 - (σ₁ + μ)]]
  have hdet : M.det < 0 := by
    have he0 : β_h * e 0 = σ₁ + μ := by
      dsimp [e]; rw [hivEndemic_apply_zero]; exact mul_div_cancel₀ _ hβ
    have he1 : β_h * e 1 = μ * (hivRh Λ β_h σ₁ μ - 1) := by
      dsimp [e]; rw [hivEndemic_apply_one]; field_simp [hβ]
    have hdet_eq : M.det = μ * (σ₁ + μ) * (hivRh Λ β_h σ₁ μ - 1) := by
      rw [Matrix.det_fin_two]
      simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show -(β_h * e 1 + μ) * (β_h * e 0 - (σ₁ + μ)) - -β_h * e 0 * (β_h * e 1) =
        -(β_h * e 1 + μ) * (β_h * e 0 - (σ₁ + μ)) + (β_h * e 0) * (β_h * e 1) by ring]
      rw [he0, he1]
      ring
    rw [hdet_eq]
    exact mul_neg_of_pos_of_neg (mul_pos hμ (by linarith)) (sub_neg.mpr hRh)
  exact not_isLyapunovStable_hivField_of_planar_det_neg
    (hivField_hivEndemic hβ hσμ hμ.ne' hμh) rfl hdet

/-! ### 3. Supercritical Regime (`1 < hivRh`) -/

/-- When `1 < hivRh Λ β_h σ₁ μ`, the disease-free equilibrium `hivDFE Λ μ` is not Lyapunov stable
(`\label{lemma_hiv}` item ii). -/
theorem not_isLyapunovStable_hivDFE_of_one_lt_Rh {Λ β_h σ₁ μ μ_h : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hμ : 0 < μ) (hRh : 1 < hivRh Λ β_h σ₁ μ) :
    ¬ ODE.IsLyapunovStable (hivField Λ β_h σ₁ μ μ_h) (hivDFE Λ μ) := by
  let d := hivDFE Λ μ
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of
    ![![-(β_h * d 1 + μ), -β_h * d 0], ![β_h * d 1, β_h * d 0 - (σ₁ + μ)]]
  have hdet : M.det < 0 := by
    rw [Matrix.det_fin_two]
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      d, hivDFE_apply_zero, hivDFE_apply_one, mul_zero, zero_add, sub_zero]
    have hσμ : σ₁ + μ ≠ 0 := by linarith
    have hfac : β_h * (Λ / μ) - (σ₁ + μ) = (σ₁ + μ) * (hivRh Λ β_h σ₁ μ - 1) := by
      rw [hivRh_def]; field_simp [hσμ]
    rw [hfac]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hμ)
      (mul_pos (by linarith) (sub_pos.mpr hRh))
  exact not_isLyapunovStable_hivField_of_planar_det_neg (hivField_hivDFE hμ.ne') rfl hdet

/-- When `1 < hivRh Λ β_h σ₁ μ`, the endemic equilibrium `hivEndemic` is locally asymptotically
stable (`\label{lemma_hiv}` item ii). -/
theorem hiv_endemic_las_of_one_lt_Rh {Λ β_h σ₁ μ μ_h : ℝ}
    (hβ : 0 < β_h) (hσ₁ : 0 ≤ σ₁) (hμ : 0 < μ) (hμ_h : 0 ≤ μ_h)
    (hRh : 1 < hivRh Λ β_h σ₁ μ) :
    ODE.IsLocallyAsymptoticallyStable (hivField Λ β_h σ₁ μ μ_h)
      (hivEndemic Λ β_h σ₁ μ μ_h) :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitzMatrix
    (hivField_hivEndemic hβ.ne' (by linarith) hμ.ne' (by linarith))
    (hasFDerivAt_hivField Λ β_h σ₁ μ μ_h (hivEndemic Λ β_h σ₁ μ μ_h))
    (isHurwitzStable_hivJacobian_hivEndemic hβ hσ₁ hμ hμ_h hRh)

private lemma exp_sub_one_sub_nonneg (r : ℝ) : 0 ≤ Real.exp r - 1 - r := by
  linarith [Real.add_one_le_exp r]

private lemma abs_sub_five_le_exp_sub_one_sub (r : ℝ) : |r| - 5 ≤ Real.exp r - 1 - r := by
  rcases le_or_gt r 0 with hr0 | hr0
  · rw [abs_of_nonpos hr0]
    linarith [Real.exp_pos r]
  · rw [abs_of_pos hr0]
    rcases le_or_gt r 2 with hr2 | hr2
    · linarith [exp_sub_one_sub_nonneg r]
    · have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      have hexp_rem : r - 1 ≤ Real.exp (r - 2) := by linarith [Real.add_one_le_exp (r - 2)]
      have hexp_r : 4 * (r - 1) ≤ Real.exp r := by
        rw [show r = 2 + (r - 2) by ring, Real.exp_add]
        nlinarith [Real.exp_pos (r - 2)]
      linarith

/-- When `1 < hivRh Λ β_h σ₁ μ`, the endemic equilibrium `hivEndemic` is globally asymptotically
stable in the positive-infectious invariant region `{x ∈ hivOmega Λ μ | 0 < x 1}`
(`\label{lemma_hiv}` item ii, Appendix `\label{appendix:A2}`). -/
theorem hiv_endemic_gas_of_one_lt_Rh {Λ β_h σ₁ μ μ_h : ℝ}
    (hβ : 0 < β_h) (hσ₁ : 0 ≤ σ₁) (hμ : 0 < μ) (hμ_h : 0 ≤ μ_h)
    (hRh : 1 < hivRh Λ β_h σ₁ μ) :
    ODE.IsGloballyAsymptoticallyStableIn (hivField Λ β_h σ₁ μ μ_h)
      {x ∈ hivOmega Λ μ | 0 < x 1} (hivEndemic Λ β_h σ₁ μ μ_h) := by
  let e := hivEndemic Λ β_h σ₁ μ μ_h
  let Sstar : ℝ := e 0
  let Istar : ℝ := e 1
  let Astar : ℝ := e 2
  have hσμ : 0 < σ₁ + μ := by linarith
  have hΛ_pos : 0 < Λ := by
    have hRh_pos : 0 < (β_h / (σ₁ + μ)) * (Λ / μ) := by
      rw [← hivRh_def]
      exact zero_lt_one.trans hRh
    have hdiv : 0 < Λ / μ := pos_of_mul_pos_right hRh_pos (div_pos hβ hσμ).le
    exact (div_pos_iff_of_pos_right hμ).mp hdiv
  have hSstar : 0 < Sstar := by
    dsimp [Sstar, e]; rw [hivEndemic_apply_zero]; positivity
  have hIstar : 0 < Istar := by
    dsimp [Istar, e]; rw [hivEndemic_apply_one]
    exact mul_pos (div_pos hμ hβ) (sub_pos.mpr hRh)
  have hAstar_nn : 0 ≤ Astar := by
    dsimp [Astar, e]; rw [hivEndemic_apply_two]
    exact mul_nonneg (div_nonneg (mul_nonneg hμ.le hσ₁) (mul_nonneg hβ.le (by linarith)))
      (sub_pos.mpr hRh).le
  have he_eq := hivField_hivEndemic (Λ := Λ) (σ₁ := σ₁) (μ_h := μ_h)
    hβ.ne' hσμ.ne' hμ.ne' (by linarith)
  have he0_eq : Λ - β_h * Istar * Sstar - μ * Sstar = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) he_eq
    simpa only [hivField_apply_zero, PiLp.zero_apply] using h
  have he1_eq : β_h * Istar * Sstar - (σ₁ + μ) * Istar = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) he_eq
    simpa only [hivField_apply_one, PiLp.zero_apply] using h
  have he2_eq : σ₁ * Istar - (μ_h + μ) * Astar = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) he_eq
    simpa only [hivField_apply_two, PiLp.zero_apply] using h
  have he_mem : e ∈ {x ∈ hivOmega Λ μ | 0 < x 1} := by
    refine ⟨mem_hivOmega_iff.mpr ⟨fun i ↦ ?_, ?_⟩, hIstar⟩
    · fin_cases i
      · exact hSstar.le
      · exact hIstar.le
      · exact hAstar_nn
    · have hsum : μ * (Sstar + Istar + Astar) = Λ - μ_h * Astar := by linarith
      have hle : μ * (Sstar + Istar + Astar) ≤ Λ := by linarith [mul_nonneg hμ_h hAstar_nn]
      exact (le_div_iff₀ hμ).mpr (by linarith)
  refine ODE.isGloballyAsymptoticallyStableIn_iff.mpr ⟨he_mem,
    (hiv_endemic_las_of_one_lt_Rh hβ hσ₁ hμ hμ_h hRh).isLyapunovStable, fun x hx hx0 ↦ ?_⟩
  rcases hx0 with ⟨hx0Ω, hx0_1⟩
  have hxΩ : ∀ t ≥ 0, x t ∈ hivOmega Λ μ :=
    isPositivelyInvariant_hivOmega hΛ_pos.le hσ₁ hμ hμ_h x hx hx0Ω
  have hx1_pos : ∀ t ≥ 0, 0 < x t 1 := fun t ht ↦ by
    let negI : ℝ → ℝ := fun r ↦ -x r 1
    have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := negI) (a := 0) (lam := σ₁ + μ)
      (continuousOn_coord_Ici_of_global hx 1).neg
      (fun s hs ↦ (hasDerivWithinAt_coord_Ici_of_global hx 1 hs).neg)
      (fun s hs ↦ by
        dsimp only [negI]
        rw [hivField_apply_one]
        have hmem := mem_hivOmega_iff.mp (hxΩ s hs)
        have hmul : 0 ≤ β_h * x s 1 * x s 0 := mul_nonneg (mul_nonneg hβ.le (hmem.1 1)) (hmem.1 0)
        linarith)
      ht
    dsimp only [negI] at hcomp
    have hexp : 0 < x 0 1 * Real.exp (-(σ₁ + μ) * (t - 0)) :=
      mul_pos hx0_1 (Real.exp_pos _)
    linarith
  have hx0_pos : ∀ t ≥ 1, 0 < x t 0 := fun t ht ↦ by
    let k : ℝ := β_h * (Λ / μ) + μ
    have hk : 0 < k := by positivity
    let negS : ℝ → ℝ := fun r ↦ -x r 0
    have hcomp := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg
      (V := negS) (μ := k) (c := -Λ) hk
      (continuousOn_coord_Ici_of_global hx 0).neg
      (fun s hs ↦ (hasDerivWithinAt_coord_Ici_of_global hx 0 hs).neg)
      (fun s hs ↦ by
        dsimp only [negS]
        rw [hivField_apply_zero]
        have hmem := mem_hivOmega_iff.mp (hxΩ s hs)
        have hx1_le : x s 1 ≤ Λ / μ := by linarith [hmem.1 0, hmem.1 2, hmem.2]
        have hmul : β_h * x s 1 * x s 0 ≤ β_h * (Λ / μ) * x s 0 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx1_le hβ.le) (hmem.1 0)
        dsimp [k]
        linarith)
      (by linarith : (0 : ℝ) ≤ t)
    dsimp only [negS] at hcomp
    have ht_pos : 0 < t := by linarith
    have hkt_neg : -k * t < 0 := by nlinarith
    have hexp_lt : Real.exp (-k * t) < 1 := Real.exp_lt_one_iff.mpr hkt_neg
    have hterm1 : -x 0 0 * Real.exp (-k * t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ((mem_hivOmega_iff.mp hx0Ω).1 0))
        (Real.exp_pos _).le
    have hterm2 : (-Λ / k) * (1 - Real.exp (-k * t)) < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos hΛ_pos) hk)
        (sub_pos.mpr hexp_lt)
    linarith
  let y : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ x (t + 1)
  have hy_deriv : ∀ t ≥ 0, HasDerivAt y (hivField Λ β_h σ₁ μ μ_h (y t)) t := fun t _ ↦ by
    have hdx : HasDerivAt x (hivField Λ β_h σ₁ μ μ_h (x (t + 1))) (t + 1) :=
      hx.hasDerivAt (by linarith : 0 < t + 1)
    have hadd : HasDerivAt (fun r : ℝ ↦ r + 1) 1 t := (hasDerivAt_id' t).add_const 1
    simpa only [Function.comp_def, one_smul] using hdx.scomp t hadd
  have hy0_pos : ∀ t ≥ 0, 0 < y t 0 := fun t ht ↦ hx0_pos (t + 1) (by linarith)
  have hy1_pos : ∀ t ≥ 0, 0 < y t 1 := fun t ht ↦ hx1_pos (t + 1) (by linarith)
  let u : ℝ → ℝ × ℝ := fun t ↦ (Real.log (y t 0 / Sstar), Real.log (y t 1 / Istar))
  let fuv : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (Λ / (Sstar * Real.exp p.1) - β_h * Istar * Real.exp p.2 - μ,
     β_h * Sstar * Real.exp p.1 - (σ₁ + μ))
  have hfuv_cont : Continuous fuv := by
    have hden : ∀ p : ℝ × ℝ, Sstar * Real.exp p.1 ≠ 0 :=
      fun p ↦ mul_ne_zero hSstar.ne' (Real.exp_ne_zero _)
    refine Continuous.prodMk ?_ (by fun_prop)
    refine (((continuous_const.div ?_ hden).sub ?_).sub continuous_const)
    · fun_prop
    · fun_prop
  have hu_deriv : ∀ t ≥ 0, HasDerivAt u (fuv (u t)) t := fun t ht ↦ by
    have h0_pos := hy0_pos t ht
    have h1_pos := hy1_pos t ht
    have hq0_pos : 0 < y t 0 / Sstar := div_pos h0_pos hSstar
    have hq1_pos : 0 < y t 1 / Istar := div_pos h1_pos hIstar
    have hd0 : HasDerivAt (fun r ↦ y r 0) (hivField Λ β_h σ₁ μ μ_h (y t) 0) t :=
      hasDerivAt_coord (hy_deriv t ht) 0
    have hd1 : HasDerivAt (fun r ↦ y r 1) (hivField Λ β_h σ₁ μ μ_h (y t) 1) t :=
      hasDerivAt_coord (hy_deriv t ht) 1
    have hlog0 : HasDerivAt (fun r ↦ Real.log (y r 0 / Sstar)) (fuv (u t)).1 t := by
      refine ((hd0.div_const Sstar).log hq0_pos.ne').congr_deriv ?_
      have hexp0 : Sstar * Real.exp (u t).1 = y t 0 := by
        dsimp [u]; rw [Real.exp_log hq0_pos]; exact mul_div_cancel₀ _ hSstar.ne'
      have hexp1 : Istar * Real.exp (u t).2 = y t 1 := by
        dsimp [u]; rw [Real.exp_log hq1_pos]; exact mul_div_cancel₀ _ hIstar.ne'
      dsimp [fuv]
      rw [hivField_apply_zero, mul_assoc β_h Istar _, hexp0, hexp1]
      field_simp [hSstar.ne', h0_pos.ne']
    have hlog1 : HasDerivAt (fun r ↦ Real.log (y r 1 / Istar)) (fuv (u t)).2 t := by
      refine ((hd1.div_const Istar).log hq1_pos.ne').congr_deriv ?_
      have hexp0 : Sstar * Real.exp (u t).1 = y t 0 := by
        dsimp [u]; rw [Real.exp_log hq0_pos]; exact mul_div_cancel₀ _ hSstar.ne'
      dsimp [fuv]
      rw [hivField_apply_one, mul_assoc β_h Sstar _, hexp0]
      field_simp [hIstar.ne', h1_pos.ne']
    exact hlog0.prodMk hlog1
  let V : ℝ × ℝ → ℝ := fun p ↦
    Sstar * (Real.exp p.1 - 1 - p.1) + Istar * (Real.exp p.2 - 1 - p.2)
  let W : ℝ × ℝ → ℝ := fun p ↦ μ * Sstar * (Real.exp p.1 - 1) ^ 2 / Real.exp p.1
  let vd : ℝ → ℝ := fun t ↦
    -(μ + β_h * Istar) * Sstar * (Real.exp (u t).1 - 1) ^ 2 / Real.exp (u t).1
  have hV_cont : Continuous V := by dsimp [V]; fun_prop
  have hW_cont : Continuous W := by
    dsimp [W]
    exact Continuous.div (by fun_prop) (by fun_prop) (fun p ↦ Real.exp_ne_zero p.1)
  have hW_nn : ∀ p : ℝ × ℝ, 0 ≤ W p := fun p ↦ by
    dsimp [W]; positivity
  have hV_bdd : Bornology.IsBounded {p : ℝ × ℝ | V p ≤ V (u 0)} := by
    let B : ℝ := max (V (u 0) / Sstar + 5) (V (u 0) / Istar + 5)
    refine isBounded_iff_forall_norm_le.mpr ⟨B, fun p hp ↦ ?_⟩
    have hp1_le : Sstar * (Real.exp p.1 - 1 - p.1) ≤ V (u 0) := by
      have h2 := mul_nonneg hIstar.le (exp_sub_one_sub_nonneg p.2)
      dsimp [V] at hp; linarith
    have hp2_le : Istar * (Real.exp p.2 - 1 - p.2) ≤ V (u 0) := by
      have h1 := mul_nonneg hSstar.le (exp_sub_one_sub_nonneg p.1)
      dsimp [V] at hp; linarith
    have h1_bound : |p.1| ≤ V (u 0) / Sstar + 5 := by
      have hm := (le_div_iff₀' hSstar).mpr hp1_le
      linarith [abs_sub_five_le_exp_sub_one_sub p.1]
    have h2_bound : |p.2| ≤ V (u 0) / Istar + 5 := by
      have hm := (le_div_iff₀' hIstar).mpr hp2_le
      linarith [abs_sub_five_le_exp_sub_one_sub p.2]
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (h1_bound.trans (le_max_left _ _)) (h2_bound.trans (le_max_right _ _))
  have hVd : ∀ t ≥ 0, HasDerivWithinAt (V ∘ u) (vd t) (Ici t) t := fun t ht ↦ by
    have hud := hu_deriv t ht
    have hd1 : HasDerivAt (fun r ↦ (u r).1) (fuv (u t)).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hud
    have hd2 : HasDerivAt (fun r ↦ (u r).2) (fuv (u t)).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hud
    have hterm1 : HasDerivAt (fun r ↦ Sstar * (Real.exp (u r).1 - 1 - (u r).1))
        (Sstar * ((Real.exp (u t).1 - 1) * (fuv (u t)).1)) t := by
      have hlexp : HasDerivAt (fun r ↦ Real.exp (u r).1 - 1 - (u r).1)
          (Real.exp (u t).1 * (fuv (u t)).1 - (fuv (u t)).1) t :=
        ((hd1.exp).sub_const 1).sub hd1
      exact (hlexp.const_mul Sstar).congr_deriv (by ring)
    have hterm2 : HasDerivAt (fun r ↦ Istar * (Real.exp (u r).2 - 1 - (u r).2))
        (Istar * ((Real.exp (u t).2 - 1) * (fuv (u t)).2)) t := by
      have hlexp : HasDerivAt (fun r ↦ Real.exp (u r).2 - 1 - (u r).2)
          (Real.exp (u t).2 * (fuv (u t)).2 - (fuv (u t)).2) t :=
        ((hd2.exp).sub_const 1).sub hd2
      exact (hlexp.const_mul Istar).congr_deriv (by ring)
    refine ((hterm1.add hterm2).congr_deriv ?_).hasDerivWithinAt
    dsimp [fuv, vd]
    have ha_ne : Real.exp (u t).1 ≠ 0 := Real.exp_ne_zero _
    have hΛ_eq : Λ = β_h * Istar * Sstar + μ * Sstar := by linarith
    have hσ_eq : σ₁ + μ = β_h * Sstar := by
      have h1 : (β_h * Sstar - (σ₁ + μ)) * Istar = 0 := by linarith
      linarith [(mul_eq_zero.mp h1).resolve_right hIstar.ne']
    rw [hΛ_eq, hσ_eq]
    field_simp [hSstar.ne', ha_ne]
    ring
  have hVd_le : ∀ t ≥ 0, vd t ≤ -W (u t) := fun t _ ↦ by
    dsimp [vd, W]
    have hnonneg : 0 ≤ β_h * Istar * Sstar * (Real.exp (u t).1 - 1) ^ 2 / Real.exp (u t).1 := by
      positivity
    linarith [show -(μ + β_h * Istar) * Sstar * (Real.exp (u t).1 - 1) ^ 2 / Real.exp (u t).1 =
      -(μ * Sstar * (Real.exp (u t).1 - 1) ^ 2 / Real.exp (u t).1) -
      β_h * Istar * Sstar * (Real.exp (u t).1 - 1) ^ 2 / Real.exp (u t).1 by ring]
  have hinv : ∀ z : ℝ → ℝ × ℝ, (∀ t ≥ 0, HasDerivAt z (fuv (z t)) t) →
      (∀ t ≥ 0, z t ∈ {p : ℝ × ℝ | V p ≤ V (u 0) ∧ W p = 0}) →
      ∀ t ≥ 0, z t = (0, 0) := fun z hz hz_in t ht ↦ by
    have hz1_all : ∀ s ≥ 0, (z s).1 = 0 := fun s hs ↦ by
      have hW0 : W (z s) = 0 := (hz_in s hs).2
      dsimp [W] at hW0
      have hnum : μ * Sstar * (Real.exp (z s).1 - 1) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hW0).resolve_right (Real.exp_ne_zero _)
      have hsq : (Real.exp (z s).1 - 1) ^ 2 = 0 :=
        (mul_eq_zero.mp hnum).resolve_left (mul_pos hμ hSstar).ne'
      have hexp : Real.exp (z s).1 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      simpa only [Real.log_exp, Real.log_one] using congrArg Real.log hexp
    have hz1_zero_deriv : HasDerivWithinAt (fun s ↦ (z s).1) 0 (Ici 0) t := by
      refine (hasDerivWithinAt_const t (Ici 0) (0 : ℝ)).congr ?_ (hz1_all t ht)
      intro s hs
      exact hz1_all s hs
    have hz1_ode_deriv : HasDerivWithinAt (fun s ↦ (z s).1) (fuv (z t)).1 (Ici 0) t :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz t ht)).hasDerivWithinAt
    have hf1_zero : (fuv (z t)).1 = 0 :=
      (uniqueDiffOn_Ici 0 t ht).eq_deriv _ hz1_ode_deriv hz1_zero_deriv
    have hz1_t : (z t).1 = 0 := hz1_all t ht
    dsimp [fuv] at hf1_zero
    rw [hz1_t, Real.exp_zero, mul_one] at hf1_zero
    have hΛ_eq : Λ = β_h * Istar * Sstar + μ * Sstar := by linarith
    rw [hΛ_eq] at hf1_zero
    have hexp2 : Real.exp (z t).2 = 1 := by
      have hmul : β_h * Istar * (1 - Real.exp (z t).2) = 0 := by
        field_simp [hSstar.ne'] at hf1_zero
        linarith
      linarith [(mul_eq_zero.mp hmul).resolve_left (mul_pos hβ hIstar).ne']
    have hz2_t : (z t).2 = 0 := by
      simpa only [Real.log_exp, Real.log_one] using congrArg Real.log hexp2
    exact Prod.ext hz1_t hz2_t
  have hu_lim : Tendsto u atTop (𝓝 (0, 0)) :=
    ODE.tendsto_of_lasalle_of_isBounded hfuv_cont hu_deriv hV_cont hV_bdd hW_cont hW_nn
      hVd hVd_le hinv
  have hy0_lim : Tendsto (fun t ↦ y t 0) atTop (𝓝 Sstar) := by
    have heq : EqOn (fun t ↦ Sstar * Real.exp (u t).1) (fun t ↦ y t 0) (Ici 0) := fun t ht ↦ by
      dsimp [u]
      rw [Real.exp_log (div_pos (hy0_pos t ht) hSstar)]
      exact mul_div_cancel₀ _ hSstar.ne'
    have hlim : Tendsto (fun t ↦ Sstar * Real.exp (u t).1) atTop (𝓝 Sstar) := by
      have h1 : Tendsto (fun t ↦ Sstar * Real.exp (u t).1) atTop (𝓝 (Sstar * Real.exp 0)) :=
        ((Real.continuous_exp.tendsto 0).comp
          ((continuous_fst.tendsto (0, 0)).comp hu_lim)).const_mul Sstar
      simpa only [Real.exp_zero, mul_one] using h1
    exact hlim.congr' (Eventually.mp (eventually_ge_atTop (0 : ℝ)) (Eventually.of_forall heq))
  have hy1_lim : Tendsto (fun t ↦ y t 1) atTop (𝓝 Istar) := by
    have heq : EqOn (fun t ↦ Istar * Real.exp (u t).2) (fun t ↦ y t 1) (Ici 0) := fun t ht ↦ by
      dsimp [u]
      rw [Real.exp_log (div_pos (hy1_pos t ht) hIstar)]
      exact mul_div_cancel₀ _ hIstar.ne'
    have hlim : Tendsto (fun t ↦ Istar * Real.exp (u t).2) atTop (𝓝 Istar) := by
      have h2 : Tendsto (fun t ↦ Istar * Real.exp (u t).2) atTop (𝓝 (Istar * Real.exp 0)) :=
        ((Real.continuous_exp.tendsto 0).comp
          ((continuous_snd.tendsto (0, 0)).comp hu_lim)).const_mul Istar
      simpa only [Real.exp_zero, mul_one] using h2
    exact hlim.congr' (Eventually.mp (eventually_ge_atTop (0 : ℝ)) (Eventually.of_forall heq))
  have hy2_lim : Tendsto (fun t ↦ y t 2) atTop (𝓝 Astar) := by
    have hy2_cont : ContinuousOn (fun t ↦ y t 2) (Ici 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp_continuousOn fun t ht ↦
        (hy_deriv t ht).continuousAt.continuousWithinAt
    have hy2_deriv : ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun r ↦ y r 2) (hivField Λ β_h σ₁ μ μ_h (y s) 2) (Ici s) s :=
      fun s hs ↦ (hasDerivAt_coord (hy_deriv s hs) 2).hasDerivWithinAt
    refine tendsto_const_of_hasDerivWithinAt_linear (r := μ_h + μ)
      (f := fun s ↦ σ₁ * (y s 1 - Istar)) (by linarith)
      hy2_cont hy2_deriv (fun s _ ↦ by rw [hivField_apply_two]; linarith) ?_
    simpa only [sub_self, mul_zero] using (hy1_lim.sub_const Istar).const_mul σ₁
  have hy_lim : Tendsto y atTop (𝓝 e) := tendsto_euclidean3_of_coords hy0_lim hy1_lim hy2_lim
  have hx_eq_y : x = fun t ↦ y (t - 1) := by
    ext t i; simp [y]
  rw [hx_eq_y]
  exact hy_lim.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)

/-! ### 4. Invariant-Boundary Erratum Witness (Erratum 1) -/

/-- Whenever `0 ≤ Λ`, `0 < β_h`, `0 < μ`, and `1 < hivRh Λ β_h σ₁ μ`, `hivEndemic`
is **not** globally asymptotically stable on all of `hivOmega Λ μ` because `hivDFE ∈ hivOmega Λ μ`
is an invariant equilibrium not converging to `hivEndemic` (`\label{lemma_hiv}` item ii erratum).
-/
theorem not_isGloballyAsymptoticallyStableIn_hivOmega_hivEndemic_of_one_lt_Rh
    {Λ β_h σ₁ μ μ_h : ℝ} (hΛ : 0 ≤ Λ) (hβ : 0 < β_h) (hμ : 0 < μ)
    (hRh : 1 < hivRh Λ β_h σ₁ μ) :
    ¬ ODE.IsGloballyAsymptoticallyStableIn (hivField Λ β_h σ₁ μ μ_h) (hivOmega Λ μ)
      (hivEndemic Λ β_h σ₁ μ μ_h) := by
  intro hgas
  have hsol : ODE.IsGlobalForwardODESol (hivField Λ β_h σ₁ μ μ_h) univ (hivDFE Λ μ)
      (fun _ ↦ hivDFE Λ μ) :=
    ODE.isGlobalForwardODESol_iff.mpr ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ by
      rw [hivField_hivDFE hμ.ne']; exact hasDerivWithinAt_const t _ _⟩
  have hlim := (ODE.isGloballyAsymptoticallyStableIn_iff.mp hgas).2.2
    (fun _ ↦ hivDFE Λ μ) hsol (hivDFE_mem_hivOmega hΛ hμ)
  have heq : hivDFE Λ μ = hivEndemic Λ β_h σ₁ μ μ_h :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
  rw [hivDFE_apply_one, hivEndemic_apply_one] at h1
  have hpos : 0 < (μ / β_h) * (hivRh Λ β_h σ₁ μ - 1) :=
    mul_pos (div_pos hμ hβ) (sub_pos.mpr hRh)
  linarith

/-- Strictly positive parameter witness with `1 < hivRh` confirming Erratum 1: `hivDFE ∈ hivOmega`
generates a constant global trajectory in `hivOmega` not converging to `hivEndemic`. -/
theorem exists_hivEndemic_not_gas_on_hivOmega :
    ∃ Λ β_h σ₁ μ μ_h : ℝ,
      0 < Λ ∧ 0 < β_h ∧ 0 < σ₁ ∧ 0 < μ ∧ 0 < μ_h ∧
      1 < hivRh Λ β_h σ₁ μ ∧
      hivDFE Λ μ ∈ hivOmega Λ μ ∧
      ODE.IsGlobalForwardODESol (hivField Λ β_h σ₁ μ μ_h) univ (hivDFE Λ μ)
        (fun _ ↦ hivDFE Λ μ) ∧
      ¬ Tendsto (fun _ : ℝ ↦ hivDFE Λ μ) atTop (𝓝 (hivEndemic Λ β_h σ₁ μ μ_h)) ∧
      ¬ ODE.IsGloballyAsymptoticallyStableIn (hivField Λ β_h σ₁ μ μ_h) (hivOmega Λ μ)
        (hivEndemic Λ β_h σ₁ μ μ_h) := by
  have hRh : (1 : ℝ) < hivRh 2 2 1 1 := by
    rw [hivRh_def]; norm_num
  have hsol : ODE.IsGlobalForwardODESol (hivField 2 2 1 1 1) univ (hivDFE 2 1)
      (fun _ ↦ hivDFE 2 1) :=
    ODE.isGlobalForwardODESol_iff.mpr ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ by
      rw [hivField_hivDFE one_ne_zero]; exact hasDerivWithinAt_const t _ _⟩
  have hnot_lim : ¬ Tendsto (fun _ : ℝ ↦ hivDFE 2 1) atTop (𝓝 (hivEndemic 2 2 1 1 1)) := by
    intro hlim
    have heq := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1)
      (tendsto_nhds_unique tendsto_const_nhds hlim)
    rw [hivDFE_apply_one, hivEndemic_apply_one, hivRh_def] at heq
    norm_num at heq
  exact ⟨2, 2, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hRh, hivDFE_mem_hivOmega (by norm_num) one_pos, hsol, hnot_lim,
    not_isGloballyAsymptoticallyStableIn_hivOmega_hivEndemic_of_one_lt_Rh
      (by norm_num) (by norm_num) one_pos hRh⟩

end Papers.arxiv_2309_12385
