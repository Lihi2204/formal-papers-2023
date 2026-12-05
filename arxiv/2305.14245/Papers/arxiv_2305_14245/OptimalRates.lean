module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregorio García-Valladares, Carlos A.
   Plata, Antonio Prados, Alessandro Manacorda, "Optimal resetting strategies for search
   processes in heterogeneous environments", arXiv:2305.14245 (v2),
   https://arxiv.org/abs/2305.14245v2, DOI: https://doi.org/10.1088/1367-2630/ad06da. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14245.Defs
public import Papers.arxiv_2305_14245.PolesAndMoments
public import Papers.arxiv_2305_14245.Optimisation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Global Uniqueness of Optimal MFPT Rates and Standard Deviation Minimisation

Strengthened optimisation results for Sections 4.1–4.3 and Appendix E of
García-Valladares et al. (`arXiv:2305.14245v2`):

- `eq_optimalHomogeneousRate_iff`, `mfptSymm_unique_globalMin`, `grad_mfptSymm_at_opt`,
  `hessian_mfptSymm_posDef`: fixed-point equivalence, unique global optimality of
  $(\widetilde{\alpha}_{\mathrm{h}}, \widetilde{\alpha}_{\mathrm{h}})$ for $F_s$ on all of
  $(0, \infty)^2$, vanishing gradient, and positive-definiteness of $\mathbb{H}_s$.
- `strictMin_of_criticalPoint_mfptEnsemble`, `existsUnique_criticalPoint_mfptEnsemble`,
  `optimalMfptAlphaPlus`, `optimalMfptAlphaMinus`, `optimalMfpt`, `stdAtOptimalMfpt`:
  strict log-convexity of $\tau^{(1)}(p; e^u, e^v)$, global uniqueness of the critical point and
  minimizer $(\widetilde{\alpha}_+(p), \widetilde{\alpha}_-(p)) \in (0, \infty)^2$ for every
  $p \in (0, 1)$, reflection symmetry $p \leftrightarrow 1 - p$, ordering
  $\widetilde{\alpha}_-(p) < \widetilde{\alpha}_+(p)$ for $0 < p < 1/2$, and strict reduction
  $\widetilde{\tau}^{(1)}(p) <
  F_s(\widetilde{\alpha}_{\mathrm{h}}, \widetilde{\alpha}_{\mathrm{h}})$ for $p \ne 1/2$.
- `tendsto_stdEnsemble_boundary`, `exists_globalMin_stdEnsemble`,
  `stdEnsemble_gt_sqrt_one_sub_div_six`: boundary divergence, existence of an interior global
  minimizer $(\widehat{\alpha}_+, \widehat{\alpha}_-) \in (0, \infty)^2$ satisfying
  Eq. (`eq:STD-opt`), and universal lower bound $\sigma_\tau > \sqrt{(1 - p)/6}$.

## Source correspondence

- `draft-njp-3.tex` (`arXiv:2305.14245v2`), Sections 4.1–4.3
  (`eq:MFPT-opt`, `eq:STD-opt`) and Appendix E (`ap:asymp-MFPT`,
  `eq:alpha-sym`–`eq:tau-near12-coeffs`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_14245

open Asymptotics Filter Set
open scoped Topology

/-! ### 1. Global optimality of $(\widetilde{\alpha}_{\mathrm{h}}, \widetilde{\alpha}_{\mathrm{h}})$
on $(0, \infty)^2$ -/

private lemma strictMonoOn_sinh_div_self :
    StrictMonoOn (fun x : ℝ ↦ Real.sinh x / x) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ fun x hx ↦ ?_
  · intro x hx
    exact ((Real.hasDerivAt_sinh x).div (hasDerivAt_id' x)
      (mem_Ioi.mp hx).ne').continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hx
    have hx0 : x ≠ 0 := (mem_Ioi.mp hx).ne'
    have hd : HasDerivAt (fun u ↦ Real.sinh u / u)
        ((x * Real.cosh x - Real.sinh x) / x ^ 2) x := by
      refine ((Real.hasDerivAt_sinh x).div (hasDerivAt_id' x) hx0).congr_deriv ?_
      ring
    rw [hd.deriv]
    have hmono : StrictMonoOn (fun t ↦ t * Real.cosh t - Real.sinh t) (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
      rw [interior_Ici] at ht
      have ht' : HasDerivAt (fun u ↦ u * Real.cosh u - Real.sinh u) (t * Real.sinh t) t := by
        convert ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
          using 1
        ring
      rw [ht'.deriv]
      exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
    have h0 : (0 : ℝ) * Real.cosh 0 - Real.sinh 0 = 0 := by simp
    have hnum : 0 < x * Real.cosh x - Real.sinh x := by
      linarith [hmono self_mem_Ici (mem_Ioi.mp hx).le (mem_Ioi.mp hx)]
    exact div_pos hnum (sq_pos_of_pos hx)

/-- Fixed-point characterization of $\widetilde{\alpha}_{\mathrm{h}}$ on $(0, \infty)$:
$\alpha = 2(1 - e^{-\alpha}) \iff \alpha = 2 + W_0(-2 e^{-2})$ (`eq:alpha-sym`). -/
theorem eq_optimalHomogeneousRate_iff {α : ℝ} (hα : 0 < α) :
    α = 2 * (1 - Real.exp (-α)) ↔ α = optimalHomogeneousRate := by
  constructor
  · intro h
    by_contra hne
    have hg0 : (α - 2) * Real.exp α + 2 = 0 := by
      have hm : α * Real.exp α = 2 * (1 - Real.exp (-α)) * Real.exp α :=
        congrArg (· * Real.exp α) h
      have hexp : Real.exp (-α) * Real.exp α = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith [show 2 * (1 - Real.exp (-α)) * Real.exp α =
        2 * Real.exp α - 2 * (Real.exp (-α) * Real.exp α) by ring]
    let g : ℝ → ℝ := fun t ↦ (t - 2) * Real.exp t + 2
    have hg_deriv : ∀ t : ℝ, HasDerivAt g ((t - 1) * Real.exp t) t := by
      intro t
      convert (((hasDerivAt_id' t).sub_const 2).mul (Real.hasDerivAt_exp t)).add_const 2 using 1
      ring
    have hg_anti : StrictAntiOn g (Icc 0 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (by fun_prop) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hg_deriv t).deriv]
      exact mul_neg_of_neg_of_pos (by linarith [ht.2]) (Real.exp_pos t)
    have hg_mono : StrictMonoOn g (Ici 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 1) (by fun_prop) fun t ht ↦ ?_
      rw [interior_Ici] at ht
      rw [(hg_deriv t).deriv]
      exact mul_pos (by linarith [mem_Ioi.mp ht]) (Real.exp_pos t)
    have hα_gt1 : 1 < α := by
      by_contra hle1
      push Not at hle1
      have h0 : g 0 = 0 := by simp [g]
      have hlt : g α < g 0 := hg_anti ⟨le_rfl, zero_le_one⟩ ⟨hα.le, hle1⟩ hα
      dsimp only [g] at hlt
      linarith
    obtain ⟨hαh1, _⟩ := optimalHomogeneousRate_mem_Ioo
    have hg_αh : g optimalHomogeneousRate = 0 := by
      have heq := optimalHomogeneousRate_eq
      have hm := congrArg (· * Real.exp optimalHomogeneousRate) heq
      have hexp : Real.exp (-optimalHomogeneousRate) * Real.exp optimalHomogeneousRate = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      dsimp only [g]
      linarith [show 2 * (1 - Real.exp (-optimalHomogeneousRate)) *
        Real.exp optimalHomogeneousRate = 2 * Real.exp optimalHomogeneousRate -
        2 * (Real.exp (-optimalHomogeneousRate) * Real.exp optimalHomogeneousRate) by ring]
    have hinj := hg_mono.injOn hα_gt1.le hαh1.le (by dsimp only [g]; linarith)
    exact hne hinj
  · rintro rfl
    exact optimalHomogeneousRate_eq

/-- Exact algebraic comparison $F_s(\alpha_+, \alpha_-) \ge
\frac{1}{2}(\tau^{(1)}_{\mathrm{h}}(\alpha_+) + \tau^{(1)}_{\mathrm{h}}(\alpha_-))$ on
$(0, \infty)^2$, with strict inequality whenever $\alpha_+ \ne \alpha_-$. -/
theorem mfptSymm_ge_avg_mfptHomogeneous {αPlus αMinus : ℝ}
    (hPlus : 0 < αPlus) (hMinus : 0 < αMinus) :
    (mfptHomogeneous αPlus + mfptHomogeneous αMinus) / 2 ≤ mfptSymm αPlus αMinus := by
  have hid : mfptSymm αPlus αMinus - (mfptHomogeneous αPlus + mfptHomogeneous αMinus) / 2 =
      ((Real.sinh αMinus / αMinus - Real.sinh αPlus / αPlus) * (αMinus - αPlus)) /
        (2 * αPlus * αMinus) := by
    rw [mfptSymm_def, mfptPlus_def, mfptPlus_def, mfptHomogeneous_def, mfptHomogeneous_def,
      ← Real.sinh_add_cosh αPlus, ← Real.sinh_add_cosh αMinus]
    field_simp [hPlus.ne', hMinus.ne']
    ring
  rw [← sub_nonneg, hid]
  refine div_nonneg ?_ (by positivity)
  rcases lt_trichotomy αPlus αMinus with hlt | rfl | hgt
  · have hm : Real.sinh αPlus / αPlus < Real.sinh αMinus / αMinus :=
      strictMonoOn_sinh_div_self hPlus hMinus hlt
    exact mul_nonneg (by linarith) (by linarith)
  · simp
  · have hm : Real.sinh αMinus / αMinus < Real.sinh αPlus / αPlus :=
      strictMonoOn_sinh_div_self hMinus hPlus hgt
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-- Unique global optimality of $(\widetilde{\alpha}_{\mathrm{h}}, \widetilde{\alpha}_{\mathrm{h}})$
for the symmetric MFPT $F_s(\alpha_+, \alpha_-) = \tau^{(1)}(1/2; \alpha_+, \alpha_-)$ over all of
$(0, \infty)^2$. -/
theorem mfptSymm_unique_globalMin {αPlus αMinus : ℝ}
    (hPlus : 0 < αPlus) (hMinus : 0 < αMinus)
    (hne : (αPlus, αMinus) ≠ (optimalHomogeneousRate, optimalHomogeneousRate)) :
    mfptSymm optimalHomogeneousRate optimalHomogeneousRate < mfptSymm αPlus αMinus := by
  have hαh_pos : 0 < optimalHomogeneousRate := by linarith [optimalHomogeneousRate_mem_Ioo.1]
  have hdiag : mfptSymm optimalHomogeneousRate optimalHomogeneousRate =
      mfptHomogeneous optimalHomogeneousRate := by
    have hd := mfptEnsemble_diag hαh_pos (1 / 2)
    rw [mfptEnsemble_apply] at hd
    rw [mfptSymm_def]
    linarith
  rw [hdiag]
  have havg := mfptSymm_ge_avg_mfptHomogeneous hPlus hMinus
  have h1 : mfptHomogeneous optimalHomogeneousRate ≤ mfptHomogeneous αPlus := by
    by_cases h : αPlus = optimalHomogeneousRate
    · rw [h]
    · exact (optimalHomogeneousRate_unique_min hPlus h).le
  have h2 : mfptHomogeneous optimalHomogeneousRate ≤ mfptHomogeneous αMinus := by
    by_cases h : αMinus = optimalHomogeneousRate
    · rw [h]
    · exact (optimalHomogeneousRate_unique_min hMinus h).le
  by_cases hp : αPlus = optimalHomogeneousRate
  · have hm : αMinus ≠ optimalHomogeneousRate := fun hm ↦ hne (Prod.ext hp hm)
    have h2' := optimalHomogeneousRate_unique_min hMinus hm
    linarith
  · have h1' := optimalHomogeneousRate_unique_min hPlus hp
    linarith

/-- Vanishing gradient $\nabla F_s(\widetilde{\alpha}_{\mathrm{h}}, \widetilde{\alpha}_{\mathrm{h}})
= (0, 0)$ at the homogeneous optimum (Appendix E, `ap:asymp-MFPT`). -/
theorem grad_mfptSymm_at_opt :
    let αh := optimalHomogeneousRate
    deriv (fun x ↦ mfptSymm x αh) αh = 0 ∧
      deriv (fun y ↦ mfptSymm αh y) αh = 0 := by
  intro αh
  have hαh_pos : 0 < αh := by linarith [optimalHomogeneousRate_mem_Ioo.1]
  have hmin : IsMinOn (fun q : ℝ × ℝ ↦ mfptEnsemble (1 / 2) q.1 q.2)
      (Ioi 0 ×ˢ Ioi 0) (αh, αh) := by
    intro q hq
    change mfptEnsemble (1 / 2) αh αh ≤ mfptEnsemble (1 / 2) q.1 q.2
    have heq : ∀ x y, mfptEnsemble (1 / 2) x y = mfptSymm x y := fun x y ↦ by
      rw [mfptEnsemble_apply, mfptSymm_def]; ring
    rw [heq, heq]
    by_cases h : (q.1, q.2) = (αh, αh)
    · rw [(Prod.ext_iff.mp h).1, (Prod.ext_iff.mp h).2]
    · exact (mfptSymm_unique_globalMin hq.1 hq.2 h).le
  obtain ⟨h1, h2⟩ := mfptEnsemble_firstOrder_of_isMinOn hαh_pos hαh_pos hmin
  have heq1 : (fun x ↦ mfptEnsemble (1 / 2) x αh) = fun x ↦ mfptSymm x αh := by
    ext x; rw [mfptEnsemble_apply, mfptSymm_def]; ring
  have heq2 : (fun y ↦ mfptEnsemble (1 / 2) αh y) = fun y ↦ mfptSymm αh y := by
    ext y; rw [mfptEnsemble_apply, mfptSymm_def]; ring
  rw [← heq1, ← heq2]
  exact ⟨h1, h2⟩

/-- Strict positive-definiteness of the symmetric Hessian $\mathbb{H}_s$ at
$(\widetilde{\alpha}_{\mathrm{h}}, \widetilde{\alpha}_{\mathrm{h}})$: $H_{11} > 0$ and
$\det \mathbb{H}_s = H_{11}^2 - H_{12}^2 > 0$. -/
theorem hessian_mfptSymm_posDef :
    let αh := optimalHomogeneousRate
    let H₁₁ := αh * (1 + αh) / (4 * αh ^ 3 * (2 - αh))
    let H₁₂ := (-4 + αh * (3 - αh)) / (4 * αh ^ 3 * (2 - αh))
    0 < H₁₁ ∧ 0 < H₁₁ ^ 2 - H₁₂ ^ 2 := by
  intro αh H₁₁ H₁₂
  obtain ⟨hαh1, hαh2⟩ := optimalHomogeneousRate_mem_Ioo
  have hαh_pos : 0 < αh := by linarith
  have h2αh : 0 < 2 - αh := by linarith
  refine ⟨by positivity, ?_⟩
  have hsum : H₁₁ + H₁₂ = (αh - 1) / (αh ^ 3 * (2 - αh)) := by
    dsimp only [H₁₁, H₁₂]
    field_simp [hαh_pos.ne', h2αh.ne']
    ring
  have hdiff : H₁₁ - H₁₂ = (2 + αh * (αh - 1)) / (2 * αh ^ 3 * (2 - αh)) := by
    dsimp only [H₁₁, H₁₂]
    field_simp [hαh_pos.ne', h2αh.ne']
    ring
  have hfac : H₁₁ ^ 2 - H₁₂ ^ 2 = (H₁₁ + H₁₂) * (H₁₁ - H₁₂) := by ring
  rw [hfac, hsum, hdiff]
  have h1 : 0 < αh - 1 := by linarith
  have h2 : 0 < 2 + αh * (αh - 1) := by nlinarith
  positivity

/-! ### 2. Strict log-convexity and global uniqueness of $(\widetilde{\alpha}_+,
\widetilde{\alpha}_-)$ -/

private lemma cosh_log_second_deriv_pos {a : ℝ} (ha : 0 < a) :
    0 < (a ^ 2 + 4) * Real.cosh a - 3 * a * Real.sinh a - 4 := by
  let g₁ : ℝ → ℝ := fun t ↦ (t ^ 2 + 1) * Real.sinh t - t * Real.cosh t
  have hg₁ : StrictMonoOn g₁ (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt g₁ (t ^ 2 * Real.cosh t + t * Real.sinh t) t := by
      have hp : HasDerivAt (fun u ↦ u ^ 2 + 1) (2 * t) t := by
        convert (hasDerivAt_pow 2 t).add_const 1 using 1; ring
      convert (hp.mul (Real.hasDerivAt_sinh t)).sub
        ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)) using 1
      ring
    rw [hd.deriv]
    exact add_pos (mul_pos (sq_pos_of_pos ht) (Real.cosh_pos t))
      (mul_pos ht (Real.sinh_pos_iff.mpr ht))
  have hg₁_pos : ∀ t > 0, 0 < g₁ t := fun t ht ↦ by
    have h0 : g₁ 0 = 0 := by simp [g₁]
    linarith [hg₁ self_mem_Ici ht.le ht]
  let g₀ : ℝ → ℝ := fun t ↦ (t ^ 2 + 4) * Real.cosh t - 3 * t * Real.sinh t - 4
  have hg₀ : StrictMonoOn g₀ (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt g₀ (g₁ t) t := by
      have hp : HasDerivAt (fun u ↦ u ^ 2 + 4) (2 * t) t := by
        convert (hasDerivAt_pow 2 t).add_const 4 using 1; ring
      have hm : HasDerivAt (fun u ↦ 3 * u) 3 t := by
        convert (hasDerivAt_id' t).const_mul 3 using 1; ring
      convert ((hp.mul (Real.hasDerivAt_cosh t)).sub
        (hm.mul (Real.hasDerivAt_sinh t))).sub_const 4 using 1
      dsimp only [g₁]
      ring
    rw [hd.deriv]
    exact hg₁_pos t ht
  have h0 : g₀ 0 = 0 := by simp [g₀]
  linarith [hg₀ self_mem_Ici ha.le ha]

private lemma log_mfptPlus_ray_second_deriv_pos {u₀ v₀ ξ η t : ℝ}
    (hdir : ξ ≠ 0 ∨ η ≠ 0) :
    let a := Real.exp (u₀ + ξ * t)
    let b := Real.exp (v₀ + η * t)
    0 < ξ ^ 2 * (((a ^ 2 + 4) * Real.cosh a - 3 * a * Real.sinh a - 4) / a ^ 2) +
      b⁻¹ * (ξ ^ 2 * ((a ^ 2 * Real.sinh a - a * Real.cosh a + Real.sinh a) / a) -
        2 * ξ * η * ((a * Real.cosh a - Real.sinh a) / a) +
        η ^ 2 * (Real.sinh a / a)) := by
  intro a b
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hsinh : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have ht1 : 0 ≤ ξ ^ 2 * (((a ^ 2 + 4) * Real.cosh a - 3 * a * Real.sinh a - 4) / a ^ 2) :=
    mul_nonneg (sq_nonneg ξ) (div_pos (cosh_log_second_deriv_pos ha) (sq_pos_of_pos ha)).le
  set q := ξ ^ 2 * ((a ^ 2 * Real.sinh a - a * Real.cosh a + Real.sinh a) / a) -
    2 * ξ * η * ((a * Real.cosh a - Real.sinh a) / a) + η ^ 2 * (Real.sinh a / a)
  have hq_id : (Real.sinh a / a) * q =
      (η * (Real.sinh a / a) - ξ * ((a * Real.cosh a - Real.sinh a) / a)) ^ 2 +
        ξ ^ 2 * ((Real.sinh (2 * a) - 2 * a) / (2 * a)) := by
    dsimp only [q]
    rw [Real.sinh_two_mul]
    have hsc := Real.cosh_sq_sub_sinh_sq a
    field_simp [ha.ne']
    linear_combination -(ξ ^ 2 * a ^ 2) * hsc
  have h2a : 2 * a < Real.sinh (2 * a) := Real.self_lt_sinh_iff.mpr (by positivity)
  have hq_pos : 0 < q := by
    have hprod_pos : 0 < (Real.sinh a / a) * q := by
      rw [hq_id]
      rcases hdir with hξ | hη
      · have hsq_pos : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ
        have hrem_pos : 0 < (Real.sinh (2 * a) - 2 * a) / (2 * a) :=
          div_pos (sub_pos.mpr h2a) (by positivity)
        exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hsq_pos hrem_pos)
      · by_cases hξ0 : ξ = 0
        · subst hξ0
          have hnz : η * (Real.sinh a / a) ≠ 0 :=
            mul_ne_zero hη (div_pos hsinh ha).ne'
          have hsq0 : (η * (Real.sinh a / a) - 0 * ((a * Real.cosh a - Real.sinh a) / a)) ^ 2 +
              0 ^ 2 * ((Real.sinh (2 * a) - 2 * a) / (2 * a)) =
              (η * (Real.sinh a / a)) ^ 2 := by ring
          rw [hsq0]
          exact sq_pos_of_ne_zero hnz
        · have hsq_pos : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ0
          have hrem_pos : 0 < (Real.sinh (2 * a) - 2 * a) / (2 * a) :=
            div_pos (sub_pos.mpr h2a) (by positivity)
          exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hsq_pos hrem_pos)
    exact (mul_pos_iff_of_pos_left (div_pos hsinh ha)).mp hprod_pos
  exact add_pos_of_nonneg_of_pos ht1 (mul_pos (inv_pos.mpr hb) hq_pos)

private lemma hasDerivAt_log_mfptPlus_ray1 (u₀ v₀ ξ η t : ℝ) :
    let a := Real.exp (u₀ + ξ * t)
    let b := Real.exp (v₀ + η * t)
    HasDerivAt (fun s ↦ mfptPlus (Real.exp (u₀ + ξ * s)) (Real.exp (v₀ + η * s)))
      (ξ * ((a * Real.sinh a - 2 * (Real.cosh a - 1)) / a ^ 2) +
        b⁻¹ * (ξ * ((a * Real.cosh a - Real.sinh a) / a) -
          η * (Real.sinh a / a))) t := by
  intro a b
  have hu : HasDerivAt (fun s ↦ Real.exp (u₀ + ξ * s)) (a * ξ) t := by
    have hl : HasDerivAt (fun s ↦ u₀ + ξ * s) ξ t := by
      convert (hasDerivAt_const t u₀).add ((hasDerivAt_id' t).const_mul ξ) using 1; ring
    exact (Real.hasDerivAt_exp _).comp t hl
  have hv : HasDerivAt (fun s ↦ Real.exp (v₀ + η * s)) (b * η) t := by
    have hl : HasDerivAt (fun s ↦ v₀ + η * s) η t := by
      convert (hasDerivAt_const t v₀).add ((hasDerivAt_id' t).const_mul η) using 1; ring
    exact (Real.hasDerivAt_exp _).comp t hl
  have ha0 : a ≠ 0 := Real.exp_ne_zero _
  have hb0 : b ≠ 0 := Real.exp_ne_zero _
  have h1 : HasDerivAt (fun s ↦ (Real.cosh (Real.exp (u₀ + ξ * s)) - 1) /
      (Real.exp (u₀ + ξ * s)) ^ 2)
      ((Real.sinh a * (a * ξ) * a ^ 2 - (Real.cosh a - 1) * (2 * a * (a * ξ))) /
        (a ^ 2) ^ 2) t := by
    have hp2 : HasDerivAt (fun s ↦ (Real.exp (u₀ + ξ * s)) ^ 2) (2 * a * (a * ξ)) t := by
      refine (hu.pow 2).congr_deriv ?_
      dsimp only [a]; ring
    refine ((((Real.hasDerivAt_cosh a).comp t hu).sub_const 1).div hp2
      (pow_ne_zero 2 ha0)).congr_deriv ?_
    dsimp only [Function.comp_apply, Pi.sub_apply, a]
  have h2 : HasDerivAt (fun s ↦ Real.sinh (Real.exp (u₀ + ξ * s)) /
      (Real.exp (u₀ + ξ * s) * Real.exp (v₀ + η * s)))
      ((Real.cosh a * (a * ξ) * (a * b) - Real.sinh a * (a * ξ * b + a * (b * η))) /
        (a * b) ^ 2) t := by
    refine (((Real.hasDerivAt_sinh a).comp t hu).div (hu.mul hv)
      (mul_ne_zero ha0 hb0)).congr_deriv ?_
    dsimp only [Function.comp_apply, Pi.mul_apply, a, b]
  have heq : (fun s ↦ mfptPlus (Real.exp (u₀ + ξ * s)) (Real.exp (v₀ + η * s))) =
      fun s ↦ (Real.cosh (Real.exp (u₀ + ξ * s)) - 1) / (Real.exp (u₀ + ξ * s)) ^ 2 +
        Real.sinh (Real.exp (u₀ + ξ * s)) /
          (Real.exp (u₀ + ξ * s) * Real.exp (v₀ + η * s)) := by
    ext s
    rw [mfptPlus_def]
    have hs : Real.exp (u₀ + ξ * s) ≠ 0 := Real.exp_ne_zero _
    field_simp [hs]
    ring
  rw [heq]
  refine (h1.add h2).congr_deriv ?_
  field_simp [ha0, hb0]
  ring

private lemma hasDerivAt_log_mfptPlus_ray2 (u₀ v₀ ξ η t : ℝ) :
    let a := Real.exp (u₀ + ξ * t)
    let b := Real.exp (v₀ + η * t)
    HasDerivAt
      (fun s ↦
        let as := Real.exp (u₀ + ξ * s)
        let bs := Real.exp (v₀ + η * s)
        ξ * ((as * Real.sinh as - 2 * (Real.cosh as - 1)) / as ^ 2) +
          bs⁻¹ * (ξ * ((as * Real.cosh as - Real.sinh as) / as) -
            η * (Real.sinh as / as)))
      (ξ ^ 2 * (((a ^ 2 + 4) * Real.cosh a - 3 * a * Real.sinh a - 4) / a ^ 2) +
        b⁻¹ * (ξ ^ 2 * ((a ^ 2 * Real.sinh a - a * Real.cosh a + Real.sinh a) / a) -
          2 * ξ * η * ((a * Real.cosh a - Real.sinh a) / a) +
          η ^ 2 * (Real.sinh a / a))) t := by
  intro a b
  have hu : HasDerivAt (fun s ↦ Real.exp (u₀ + ξ * s)) (a * ξ) t := by
    have hl : HasDerivAt (fun s ↦ u₀ + ξ * s) ξ t := by
      convert (hasDerivAt_const t u₀).add ((hasDerivAt_id' t).const_mul ξ) using 1; ring
    exact (Real.hasDerivAt_exp _).comp t hl
  have hvinv : HasDerivAt (fun s ↦ (Real.exp (v₀ + η * s))⁻¹) (-b⁻¹ * η) t := by
    have hl : HasDerivAt (fun s ↦ -v₀ - η * s) (-η) t := by
      convert (hasDerivAt_const t (-v₀)).sub ((hasDerivAt_id' t).const_mul η) using 1; ring
    have heq : (fun s ↦ (Real.exp (v₀ + η * s))⁻¹) = fun s ↦ Real.exp (-v₀ - η * s) := by
      ext s; rw [← Real.exp_neg]; ring_nf
    rw [heq]
    refine ((Real.hasDerivAt_exp _).comp t hl).congr_deriv ?_
    have hb_eq : Real.exp (-v₀ - η * t) = b⁻¹ := by
      dsimp only [b]; rw [← Real.exp_neg]; ring_nf
    rw [hb_eq]; ring
  have ha0 : a ≠ 0 := Real.exp_ne_zero _
  have hb0 : b ≠ 0 := Real.exp_ne_zero _
  have hn1 : HasDerivAt
      (fun s ↦ Real.exp (u₀ + ξ * s) * Real.sinh (Real.exp (u₀ + ξ * s)) -
        2 * (Real.cosh (Real.exp (u₀ + ξ * s)) - 1))
      ((a * Real.cosh a - Real.sinh a) * (a * ξ)) t := by
    refine ((hu.mul ((Real.hasDerivAt_sinh a).comp t hu)).sub
      ((((Real.hasDerivAt_cosh a).comp t hu).sub_const 1).const_mul 2)).congr_deriv ?_
    dsimp only [Function.comp_apply, a]; ring
  have hp2 : HasDerivAt (fun s ↦ (Real.exp (u₀ + ξ * s)) ^ 2) (2 * a * (a * ξ)) t := by
    refine (hu.pow 2).congr_deriv ?_
    dsimp only [a]; ring
  have hq1 := (hn1.div hp2 (pow_ne_zero 2 ha0)).const_mul ξ
  have hn2 : HasDerivAt
      (fun s ↦ Real.exp (u₀ + ξ * s) * Real.cosh (Real.exp (u₀ + ξ * s)) -
        Real.sinh (Real.exp (u₀ + ξ * s)))
      (a * Real.sinh a * (a * ξ)) t := by
    refine ((hu.mul ((Real.hasDerivAt_cosh a).comp t hu)).sub
      ((Real.hasDerivAt_sinh a).comp t hu)).congr_deriv ?_
    dsimp only [Function.comp_apply, a]; ring
  have hq2 := (hn2.div hu ha0).const_mul ξ
  have hq3 := (((Real.hasDerivAt_sinh a).comp t hu).div hu ha0).const_mul η
  refine (hq1.add (hvinv.mul (hq2.sub hq3))).congr_deriv ?_
  dsimp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, a, b]
  field_simp [ha0, hb0]
  ring

/-- Every critical point $(\alpha_+, \alpha_-) \in (0, \infty)^2$ of the ensemble MFPT
$\tau^{(1)}(p; \cdot, \cdot)$ ($p \in (0, 1)$) is the strict global minimizer on $(0, \infty)^2$. -/
theorem strictMin_of_criticalPoint_mfptEnsemble {p α₀ β₀ α₁ β₁ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁)
    (hcrit1 : deriv (fun x ↦ mfptEnsemble p x β₀) α₀ = 0)
    (hcrit2 : deriv (fun y ↦ mfptEnsemble p α₀ y) β₀ = 0)
    (hne : (α₁, β₁) ≠ (α₀, β₀)) :
    mfptEnsemble p α₀ β₀ < mfptEnsemble p α₁ β₁ := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  set u₀ := Real.log α₀
  set v₀ := Real.log β₀
  set ξ := Real.log α₁ - u₀
  set η := Real.log β₁ - v₀
  have hdir : ξ ≠ 0 ∨ η ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hu : Real.log α₁ = Real.log α₀ := by linarith [hboth.1]
    have hv : Real.log β₁ = Real.log β₀ := by linarith [hboth.2]
    exact hne (Prod.ext (Real.log_injOn_pos hα₁ hα₀ hu) (Real.log_injOn_pos hβ₁ hβ₀ hv))
  let γ : ℝ → ℝ := fun t ↦
    mfptEnsemble p (Real.exp (u₀ + ξ * t)) (Real.exp (v₀ + η * t))
  let γ' : ℝ → ℝ := fun t ↦
    let a := Real.exp (u₀ + ξ * t)
    let b := Real.exp (v₀ + η * t)
    p * (ξ * ((a * Real.sinh a - 2 * (Real.cosh a - 1)) / a ^ 2) +
      b⁻¹ * (ξ * ((a * Real.cosh a - Real.sinh a) / a) - η * (Real.sinh a / a))) +
    (1 - p) * (η * ((b * Real.sinh b - 2 * (Real.cosh b - 1)) / b ^ 2) +
      a⁻¹ * (η * ((b * Real.cosh b - Real.sinh b) / b) - ξ * (Real.sinh b / b)))
  have hγ_deriv : ∀ t, HasDerivAt γ (γ' t) t := fun t ↦ by
    have hdP := hasDerivAt_log_mfptPlus_ray1 u₀ v₀ ξ η t
    have hdM := hasDerivAt_log_mfptPlus_ray1 v₀ u₀ η ξ t
    have hfun : γ = fun s ↦ p * mfptPlus (Real.exp (u₀ + ξ * s)) (Real.exp (v₀ + η * s)) +
        (1 - p) * mfptPlus (Real.exp (v₀ + η * s)) (Real.exp (u₀ + ξ * s)) := by
      ext s; exact mfptEnsemble_apply p _ _
    rw [hfun]
    exact (hdP.const_mul p).add (hdM.const_mul (1 - p))
  have hγ'_strictMono : StrictMono γ' := by
    refine strictMono_of_deriv_pos fun t ↦ ?_
    have hdP2 := hasDerivAt_log_mfptPlus_ray2 u₀ v₀ ξ η t
    have hdM2 := hasDerivAt_log_mfptPlus_ray2 v₀ u₀ η ξ t
    have hd := (hdP2.const_mul p).add (hdM2.const_mul (1 - p))
    change HasDerivAt γ' _ t at hd
    rw [hd.deriv]
    exact add_pos
      (mul_pos hp0 (log_mfptPlus_ray_second_deriv_pos hdir))
      (mul_pos h1p (log_mfptPlus_ray_second_deriv_pos hdir.symm))
  have hγ'0 : γ' 0 = 0 := by
    have hexp_u : Real.exp u₀ = α₀ := Real.exp_log hα₀
    have hexp_v : Real.exp v₀ = β₀ := Real.exp_log hβ₀
    have hd1 : deriv (fun x ↦ mfptEnsemble p x β₀) α₀ =
        p * (((α₀ * Real.sinh α₀ - 2 * (Real.cosh α₀ - 1)) / α₀ ^ 3 +
          (α₀ * Real.cosh α₀ - Real.sinh α₀) / (α₀ ^ 2 * β₀))) +
        (1 - p) * (-Real.sinh β₀ / (β₀ * α₀ ^ 2)) := by
      have hfun : (fun x ↦ mfptEnsemble p x β₀) =
          fun x ↦ p * mfptPlus x β₀ + (1 - p) * mfptPlus β₀ x := by
        ext x; exact mfptEnsemble_apply p x β₀
      rw [hfun]
      exact (((hasDerivAt_mfptPlus_left hα₀.ne' hβ₀.ne').const_mul p).add
        ((hasDerivAt_mfptPlus_right hβ₀.ne' hα₀.ne').const_mul (1 - p))).deriv
    have hd2 : deriv (fun y ↦ mfptEnsemble p α₀ y) β₀ =
        p * (-Real.sinh α₀ / (α₀ * β₀ ^ 2)) +
        (1 - p) * (((β₀ * Real.sinh β₀ - 2 * (Real.cosh β₀ - 1)) / β₀ ^ 3 +
          (β₀ * Real.cosh β₀ - Real.sinh β₀) / (β₀ ^ 2 * α₀))) := by
      have hfun : (fun y ↦ mfptEnsemble p α₀ y) =
          fun y ↦ p * mfptPlus α₀ y + (1 - p) * mfptPlus y α₀ := by
        ext y; exact mfptEnsemble_apply p α₀ y
      rw [hfun]
      exact (((hasDerivAt_mfptPlus_right hα₀.ne' hβ₀.ne').const_mul p).add
        ((hasDerivAt_mfptPlus_left hβ₀.ne' hα₀.ne').const_mul (1 - p))).deriv
    rw [hcrit1] at hd1
    rw [hcrit2] at hd2
    have hcomb : γ' 0 = ξ * α₀ * (p * (((α₀ * Real.sinh α₀ - 2 * (Real.cosh α₀ - 1)) / α₀ ^ 3 +
          (α₀ * Real.cosh α₀ - Real.sinh α₀) / (α₀ ^ 2 * β₀))) +
          (1 - p) * (-Real.sinh β₀ / (β₀ * α₀ ^ 2))) +
        η * β₀ * (p * (-Real.sinh α₀ / (α₀ * β₀ ^ 2)) +
          (1 - p) * (((β₀ * Real.sinh β₀ - 2 * (Real.cosh β₀ - 1)) / β₀ ^ 3 +
            (β₀ * Real.cosh β₀ - Real.sinh β₀) / (β₀ ^ 2 * α₀)))) := by
      dsimp only [γ']
      simp only [mul_zero, add_zero, hexp_u, hexp_v]
      field_simp [hα₀.ne', hβ₀.ne']
      ring
    rw [hcomb, ← hd1, ← hd2, mul_zero, mul_zero, add_zero]
  have hγ_mono : StrictMonoOn γ (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hγ_deriv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hγ_deriv t).deriv, ← hγ'0]
    exact hγ'_strictMono ht
  have hlt := hγ_mono self_mem_Ici zero_le_one zero_lt_one
  have h0 : γ 0 = mfptEnsemble p α₀ β₀ := by
    dsimp only [γ, u₀, v₀]
    rw [mul_zero, add_zero, mul_zero, add_zero, Real.exp_log hα₀, Real.exp_log hβ₀]
  have h1 : γ 1 = mfptEnsemble p α₁ β₁ := by
    dsimp only [γ]
    have hu1 : u₀ + ξ * 1 = Real.log α₁ := by dsimp only [ξ]; ring
    have hv1 : v₀ + η * 1 = Real.log β₁ := by dsimp only [η]; ring
    rw [hu1, hv1, Real.exp_log hα₁, Real.exp_log hβ₁]
  rwa [h0, h1] at hlt

/-- Existence and global uniqueness of the positive solution $(\widetilde{\alpha}_+,
\widetilde{\alpha}_-) \in (0, \infty)^2$ to the MFPT optimality system (`eq:MFPT-opt`) for every
$p \in (0, 1)$ (Section 4.1, line 400). -/
theorem existsUnique_criticalPoint_mfptEnsemble {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃! q : ℝ × ℝ, 0 < q.1 ∧ 0 < q.2 ∧
      deriv (fun x ↦ mfptEnsemble p x q.2) q.1 = 0 ∧
      deriv (fun y ↦ mfptEnsemble p q.1 y) q.2 = 0 := by
  obtain ⟨a, ha, b, hb, _, hd1, hd2⟩ := exists_globalMin_mfptEnsemble hp0 hp1
  refine ⟨(a, b), ⟨ha, hb, hd1, hd2⟩, fun q ⟨hq1, hq2, hqd1, hqd2⟩ ↦ ?_⟩
  by_contra hne
  have hlt1 := strictMin_of_criticalPoint_mfptEnsemble hp0 hp1 ha hb hq1 hq2 hd1 hd2 hne
  have hlt2 := strictMin_of_criticalPoint_mfptEnsemble hp0 hp1 hq1 hq2 ha hb hqd1 hqd2
    (Ne.symm hne)
  linarith

/-- Optimal right-half-line resetting inverse length scale $\widetilde{\alpha}_+(p)$ minimizing
the ensemble MFPT for $p \in (0, 1)$ (and $0$ outside $(0, 1)$). -/
def optimalMfptAlphaPlus (p : ℝ) : ℝ :=
  if h : 0 < p ∧ p < 1 then
    (existsUnique_criticalPoint_mfptEnsemble h.1 h.2).choose.1
  else 0

/-- Optimal left-half-line resetting inverse length scale $\widetilde{\alpha}_-(p)$ minimizing
the ensemble MFPT for $p \in (0, 1)$ (and $0$ outside $(0, 1)$). -/
def optimalMfptAlphaMinus (p : ℝ) : ℝ :=
  if h : 0 < p ∧ p < 1 then
    (existsUnique_criticalPoint_mfptEnsemble h.1 h.2).choose.2
  else 0

/-- Minimum ensemble mean first passage time $\widetilde{\tau}^{(1)}(p)$ evaluated at
$(\widetilde{\alpha}_+(p), \widetilde{\alpha}_-(p))$. -/
def optimalMfpt (p : ℝ) : ℝ :=
  mfptEnsemble p (optimalMfptAlphaPlus p) (optimalMfptAlphaMinus p)

/-- Ensemble first passage time standard deviation $\widetilde{\sigma}_\tau(p)$ evaluated at the
MFPT-minimizing rates $(\widetilde{\alpha}_+(p), \widetilde{\alpha}_-(p))$. -/
def stdAtOptimalMfpt (p : ℝ) : ℝ :=
  stdEnsemble p (optimalMfptAlphaPlus p) (optimalMfptAlphaMinus p)

theorem optimalMfpt_def (p : ℝ) :
    optimalMfpt p = mfptEnsemble p (optimalMfptAlphaPlus p) (optimalMfptAlphaMinus p) := by
  rfl

theorem stdAtOptimalMfpt_def (p : ℝ) :
    stdAtOptimalMfpt p = stdEnsemble p (optimalMfptAlphaPlus p) (optimalMfptAlphaMinus p) := by
  rfl

/-- Positivity and first-order stationarity of $(\widetilde{\alpha}_+(p),
\widetilde{\alpha}_-(p))$ for $p \in (0, 1)$. -/
theorem optimalMfptRates_spec {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < optimalMfptAlphaPlus p ∧ 0 < optimalMfptAlphaMinus p ∧
      deriv (fun x ↦ mfptEnsemble p x (optimalMfptAlphaMinus p)) (optimalMfptAlphaPlus p) = 0 ∧
      deriv (fun y ↦ mfptEnsemble p (optimalMfptAlphaPlus p) y) (optimalMfptAlphaMinus p) = 0 := by
  have ha : optimalMfptAlphaPlus p =
      (existsUnique_criticalPoint_mfptEnsemble hp0 hp1).choose.1 := by
    rw [optimalMfptAlphaPlus]
    split_ifs with h
    · rfl
    · exfalso; exact h ⟨hp0, hp1⟩
  have hb : optimalMfptAlphaMinus p =
      (existsUnique_criticalPoint_mfptEnsemble hp0 hp1).choose.2 := by
    rw [optimalMfptAlphaMinus]
    split_ifs with h
    · rfl
    · exfalso; exact h ⟨hp0, hp1⟩
  rw [ha, hb]
  exact (existsUnique_criticalPoint_mfptEnsemble hp0 hp1).choose_spec.1

/-- Constructive uniqueness characterization of $(\widetilde{\alpha}_+(p),
\widetilde{\alpha}_-(p))$ by the stationarity equations (`eq:MFPT-opt`) on $(0, \infty)^2$. -/
theorem eq_optimalMfptRates_iff {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (a = optimalMfptAlphaPlus p ∧ b = optimalMfptAlphaMinus p) ↔
      (0 < a ∧ 0 < b ∧
        deriv (fun x ↦ mfptEnsemble p x b) a = 0 ∧
        deriv (fun y ↦ mfptEnsemble p a y) b = 0) := by
  obtain ⟨ha0, hb0, hd1, hd2⟩ := optimalMfptRates_spec hp0 hp1
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨ha0, hb0, hd1, hd2⟩
  · rintro ⟨ha, hb, h1, h2⟩
    have huniq := (existsUnique_criticalPoint_mfptEnsemble hp0 hp1).unique
      (y₁ := (a, b)) (y₂ := (optimalMfptAlphaPlus p, optimalMfptAlphaMinus p))
      ⟨ha, hb, h1, h2⟩ ⟨ha0, hb0, hd1, hd2⟩
    exact Prod.ext_iff.mp huniq

/-- Strict global optimality of $(\widetilde{\alpha}_+(p), \widetilde{\alpha}_-(p))$ for
$\tau^{(1)}(p; \cdot, \cdot)$ on $(0, \infty)^2$. -/
theorem optimalMfpt_lt_of_ne {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ha : 0 < a) (hb : 0 < b)
    (hne : (a, b) ≠ (optimalMfptAlphaPlus p, optimalMfptAlphaMinus p)) :
    optimalMfpt p < mfptEnsemble p a b := by
  obtain ⟨ha0, hb0, hd1, hd2⟩ := optimalMfptRates_spec hp0 hp1
  exact strictMin_of_criticalPoint_mfptEnsemble hp0 hp1 ha0 hb0 ha hb hd1 hd2 hne

/-- Global lower bound $\widetilde{\tau}^{(1)}(p) \le \tau^{(1)}(p; a, b)$ for all $a, b > 0$ and
$p \in (0, 1)$. -/
theorem optimalMfpt_le {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha : 0 < a) (hb : 0 < b) :
    optimalMfpt p ≤ mfptEnsemble p a b := by
  by_cases h : (a, b) = (optimalMfptAlphaPlus p, optimalMfptAlphaMinus p)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    rw [optimalMfpt_def]
  · exact (optimalMfpt_lt_of_ne hp0 hp1 ha hb h).le

/-- Left-right disorder symmetry of the optimal rates under $p \leftrightarrow 1 - p$:
$\widetilde{\alpha}_+(1 - p) = \widetilde{\alpha}_-(p)$ and
$\widetilde{\alpha}_-(1 - p) = \widetilde{\alpha}_+(p)$ (Section 4.1, line 400). -/
theorem optimalMfptRates_symm {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    optimalMfptAlphaPlus (1 - p) = optimalMfptAlphaMinus p ∧
      optimalMfptAlphaMinus (1 - p) = optimalMfptAlphaPlus p := by
  obtain ⟨ha, hb, hd1, hd2⟩ := optimalMfptRates_spec hp0 hp1
  have h1p0 : 0 < 1 - p := sub_pos.mpr hp1
  have h1p1 : 1 - p < 1 := by linarith
  rw [eq_comm (a := optimalMfptAlphaPlus (1 - p)),
    eq_comm (a := optimalMfptAlphaMinus (1 - p)),
    eq_optimalMfptRates_iff h1p0 h1p1]
  refine ⟨hb, ha, ?_, ?_⟩
  · have heq : (fun x ↦ mfptEnsemble (1 - p) x (optimalMfptAlphaPlus p)) =
        fun x ↦ mfptEnsemble p (optimalMfptAlphaPlus p) x := by
      ext x; exact mfptEnsemble_symm p (optimalMfptAlphaPlus p) x
    rw [heq]; exact hd2
  · have heq : (fun y ↦ mfptEnsemble (1 - p) (optimalMfptAlphaMinus p) y) =
        fun y ↦ mfptEnsemble p y (optimalMfptAlphaMinus p) := by
      ext y; exact mfptEnsemble_symm p y (optimalMfptAlphaMinus p)
    rw [heq]; exact hd1

/-- Symmetry of the minimum MFPT $\widetilde{\tau}^{(1)}(1 - p) = \widetilde{\tau}^{(1)}(p)$
with respect to $p = 1/2$ (Section 4.1, line 400). -/
theorem optimalMfpt_symm {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    optimalMfpt (1 - p) = optimalMfpt p := by
  obtain ⟨h1, h2⟩ := optimalMfptRates_symm hp0 hp1
  rw [optimalMfpt_def, h1, h2, mfptEnsemble_symm, ← optimalMfpt_def]

/-- At maximum uncertainty $p = 1/2$, both optimal rates coincide with
$\widetilde{\alpha}_{\mathrm{h}} = 2 + W_0(-2e^{-2})$. -/
theorem optimalMfptRates_half :
    optimalMfptAlphaPlus (1 / 2) = optimalHomogeneousRate ∧
      optimalMfptAlphaMinus (1 / 2) = optimalHomogeneousRate := by
  have hαh : 0 < optimalHomogeneousRate := by linarith [optimalHomogeneousRate_mem_Ioo.1]
  obtain ⟨hg1, hg2⟩ := grad_mfptSymm_at_opt
  rw [eq_comm (a := optimalMfptAlphaPlus (1 / 2)),
    eq_comm (a := optimalMfptAlphaMinus (1 / 2)),
    eq_optimalMfptRates_iff (by norm_num) (by norm_num)]
  have heq1 : (fun x ↦ mfptEnsemble (1 / 2) x optimalHomogeneousRate) =
      fun x ↦ mfptSymm x optimalHomogeneousRate := by
    ext x; rw [mfptEnsemble_apply, mfptSymm_def]; ring
  have heq2 : (fun y ↦ mfptEnsemble (1 / 2) optimalHomogeneousRate y) =
      fun y ↦ mfptSymm optimalHomogeneousRate y := by
    ext y; rw [mfptEnsemble_apply, mfptSymm_def]; ring
  rw [heq1, heq2]
  exact ⟨hαh, hαh, hg1, hg2⟩

/-- For $0 < p < 1/2$ (target more likely on the left), the optimal resetting rates satisfy
$0 < \widetilde{\alpha}_-(p) < \widetilde{\alpha}_+(p)$. -/
theorem optimalMfptAlphaMinus_lt_optimalMfptAlphaPlus {p : ℝ}
    (hp0 : 0 < p) (hphalf : p < 1 / 2) :
    optimalMfptAlphaMinus p < optimalMfptAlphaPlus p := by
  have hp1 : p < 1 := by linarith
  obtain ⟨ha, hb, hd1, hd2⟩ := optimalMfptRates_spec hp0 hp1
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hF1 : mfptPlus (optimalMfptAlphaPlus p) (optimalMfptAlphaMinus p) <
        mfptPlus (optimalMfptAlphaMinus p) (optimalMfptAlphaPlus p) :=
      lt_trans (strictMonoOn_mfptPlus_left hb ha hb hlt)
        (strictAntiOn_mfptPlus_right hb ha hb hlt)
    have hswap : mfptEnsemble p (optimalMfptAlphaMinus p) (optimalMfptAlphaPlus p) <
        optimalMfpt p := by
      rw [optimalMfpt_def, mfptEnsemble_apply, mfptEnsemble_apply]
      nlinarith
    have hmin := optimalMfpt_le hp0 hp1 hb ha
    linarith
  · have hd_plus : deriv (fun x ↦ mfptEnsemble p x (optimalMfptAlphaPlus p))
        (optimalMfptAlphaPlus p) = 0 := heq ▸ hd1
    have hd_minus : deriv (fun y ↦ mfptEnsemble p (optimalMfptAlphaPlus p) y)
        (optimalMfptAlphaPlus p) = 0 := heq ▸ hd2
    have hpos1 := deriv_mfptPlus_left_pos ha ha
    have hneg2 := deriv_mfptPlus_right_neg ha ha
    have hexp1 : deriv (fun x ↦ mfptEnsemble p x (optimalMfptAlphaPlus p))
        (optimalMfptAlphaPlus p) =
        p * deriv (fun x ↦ mfptPlus x (optimalMfptAlphaPlus p)) (optimalMfptAlphaPlus p) +
        (1 - p) * deriv (fun x ↦ mfptPlus (optimalMfptAlphaPlus p) x)
          (optimalMfptAlphaPlus p) := by
      have h1 := hasDerivAt_mfptPlus_left ha.ne' ha.ne'
      have h2 := hasDerivAt_mfptPlus_right ha.ne' ha.ne'
      have hfun : (fun x ↦ mfptEnsemble p x (optimalMfptAlphaPlus p)) =
          fun x ↦ p * mfptPlus x (optimalMfptAlphaPlus p) +
            (1 - p) * mfptPlus (optimalMfptAlphaPlus p) x := by
        ext x; exact mfptEnsemble_apply p x (optimalMfptAlphaPlus p)
      have h : HasDerivAt (fun x ↦ mfptEnsemble p x (optimalMfptAlphaPlus p))
          (p * deriv (fun x ↦ mfptPlus x (optimalMfptAlphaPlus p)) (optimalMfptAlphaPlus p) +
            (1 - p) * deriv (fun x ↦ mfptPlus (optimalMfptAlphaPlus p) x)
              (optimalMfptAlphaPlus p))
          (optimalMfptAlphaPlus p) := by
        rw [hfun]
        have hc := (h1.const_mul p).add (h2.const_mul (1 - p))
        rwa [← h1.deriv, ← h2.deriv] at hc
      exact h.deriv
    have hexp2 : deriv (fun y ↦ mfptEnsemble p (optimalMfptAlphaPlus p) y)
        (optimalMfptAlphaPlus p) =
        p * deriv (fun y ↦ mfptPlus (optimalMfptAlphaPlus p) y) (optimalMfptAlphaPlus p) +
        (1 - p) * deriv (fun y ↦ mfptPlus y (optimalMfptAlphaPlus p))
          (optimalMfptAlphaPlus p) := by
      have h1 := hasDerivAt_mfptPlus_right ha.ne' ha.ne'
      have h2 := hasDerivAt_mfptPlus_left ha.ne' ha.ne'
      have hfun : (fun y ↦ mfptEnsemble p (optimalMfptAlphaPlus p) y) =
          fun y ↦ p * mfptPlus (optimalMfptAlphaPlus p) y +
            (1 - p) * mfptPlus y (optimalMfptAlphaPlus p) := by
        ext y; exact mfptEnsemble_apply p (optimalMfptAlphaPlus p) y
      have h : HasDerivAt (fun y ↦ mfptEnsemble p (optimalMfptAlphaPlus p) y)
          (p * deriv (fun y ↦ mfptPlus (optimalMfptAlphaPlus p) y) (optimalMfptAlphaPlus p) +
            (1 - p) * deriv (fun y ↦ mfptPlus y (optimalMfptAlphaPlus p))
              (optimalMfptAlphaPlus p))
          (optimalMfptAlphaPlus p) := by
        rw [hfun]
        have hc := (h1.const_mul p).add (h2.const_mul (1 - p))
        rwa [← h1.deriv, ← h2.deriv] at hc
      exact h.deriv
    rw [hd_plus] at hexp1
    rw [hd_minus] at hexp2
    have hdiff : (2 * p - 1) *
        (deriv (fun x ↦ mfptPlus x (optimalMfptAlphaPlus p)) (optimalMfptAlphaPlus p) -
          deriv (fun y ↦ mfptPlus (optimalMfptAlphaPlus p) y) (optimalMfptAlphaPlus p)) = 0 := by
      linarith
    rcases mul_eq_zero.mp hdiff with hp_eq | hd_eq <;> linarith

/-- Strict reduction of the optimal MFPT below the optimal homogeneous MFPT whenever $p \ne 1/2$
(`eq:tau-near12`). -/
theorem optimalMfpt_lt_homogeneous {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hne : p ≠ 1 / 2) :
    optimalMfpt p < mfptSymm optimalHomogeneousRate optimalHomogeneousRate := by
  set αh := optimalHomogeneousRate
  have hαh : 0 < αh := by linarith [optimalHomogeneousRate_mem_Ioo.1]
  have heq : mfptEnsemble p αh αh = mfptSymm αh αh := by
    rw [mfptEnsemble_apply, mfptSymm_def]; ring
  rw [← heq]
  refine optimalMfpt_lt_of_ne hp0 hp1 hαh hαh fun h ↦ ?_
  obtain ⟨hp_eq, hm_eq⟩ := Prod.ext_iff.mp h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := optimalMfptAlphaMinus_lt_optimalMfptAlphaPlus hp0 hlt
    linarith
  · have h1p0 : 0 < 1 - p := sub_pos.mpr hp1
    have h1phalf : 1 - p < 1 / 2 := by linarith
    have hlt' := optimalMfptAlphaMinus_lt_optimalMfptAlphaPlus h1p0 h1phalf
    obtain ⟨hs1, hs2⟩ := optimalMfptRates_symm hp0 hp1
    linarith

/-! ### 3. Section 4.2: Minimisation and Regularisation of the Standard Deviation $\sigma_\tau$ -/

/-- Uniform quenched variance lower bounds: for all $\alpha_+, \alpha_- > 0$,
$\tau_+^{(2)} - (\tau_+^{(1)})^2 > 1 / 6$,
$\tau_+^{(2)} - (\tau_+^{(1)})^2 > \alpha_-^{-2}$, and
$\tau_+^{(2)} - (\tau_+^{(1)})^2 > \sinh\alpha_+(\sinh\alpha_+ - \alpha_+) / \alpha_+^4$. -/
theorem quenched_variance_lower_bounds {αPlus αMinus : ℝ}
    (hPlus : 0 < αPlus) (hMinus : 0 < αMinus) :
    (1 / 6 : ℝ) < secondMomentPlus αPlus αMinus - mfptPlus αPlus αMinus ^ 2 ∧
      (αMinus ^ 2)⁻¹ < secondMomentPlus αPlus αMinus - mfptPlus αPlus αMinus ^ 2 ∧
      (Real.sinh αPlus * (Real.sinh αPlus - αPlus)) / αPlus ^ 4 <
        secondMomentPlus αPlus αMinus - mfptPlus αPlus αMinus ^ 2 := by
  have hcosh1 := Real.one_lt_cosh.mpr hPlus.ne'
  have hsinh_gt := Real.self_lt_sinh_iff.mpr hPlus
  have hsinh0 : 0 < Real.sinh αPlus := lt_trans hPlus hsinh_gt
  have hsc := Real.cosh_sq_sub_sinh_sq αPlus
  have hid : secondMomentPlus αPlus αMinus - mfptPlus αPlus αMinus ^ 2 =
      (Real.sinh αPlus * (Real.sinh αPlus - αPlus)) / αPlus ^ 4 +
        (Real.sinh αPlus * (2 * Real.cosh αPlus - 1) - αPlus * Real.cosh αPlus) /
          (αMinus * αPlus ^ 3) +
        Real.sinh αPlus ^ 2 / (αMinus ^ 2 * αPlus ^ 2) +
        Real.sinh αPlus / (αMinus ^ 3 * αPlus) := by
    rw [secondMomentPlus_def, mfptPlus_def, Real.cosh_two_mul]
    field_simp [hPlus.ne', hMinus.ne']
    linear_combination (αMinus * αPlus ^ 2) * hsc
  have ht1_pos : 0 < (Real.sinh αPlus * (Real.sinh αPlus - αPlus)) / αPlus ^ 4 := by
    have : 0 < Real.sinh αPlus - αPlus := sub_pos.mpr hsinh_gt
    positivity
  have ht2_pos : 0 < (Real.sinh αPlus * (2 * Real.cosh αPlus - 1) - αPlus * Real.cosh αPlus) /
      (αMinus * αPlus ^ 3) := by
    have hnum : 0 < Real.sinh αPlus * (2 * Real.cosh αPlus - 1) - αPlus * Real.cosh αPlus := by
      nlinarith
    positivity
  have ht3_gt : (αMinus ^ 2)⁻¹ < Real.sinh αPlus ^ 2 / (αMinus ^ 2 * αPlus ^ 2) := by
    rw [inv_eq_one_div, div_lt_div_iff₀ (sq_pos_of_pos hMinus)
      (mul_pos (sq_pos_of_pos hMinus) (sq_pos_of_pos hPlus)), one_mul]
    have hsq : αPlus ^ 2 < Real.sinh αPlus ^ 2 :=
      pow_lt_pow_left₀ hsinh_gt hPlus.le (by norm_num)
    nlinarith [sq_pos_of_pos hMinus]
  have ht3_pos : 0 < Real.sinh αPlus ^ 2 / (αMinus ^ 2 * αPlus ^ 2) := by positivity
  have ht4_pos : 0 < Real.sinh αPlus / (αMinus ^ 3 * αPlus) := by positivity
  have hcubic : αPlus ^ 3 / 6 < Real.sinh αPlus - αPlus := by
    have hmono : StrictMonoOn (fun t ↦ Real.sinh t - t - t ^ 3 / 6) (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
      rw [interior_Ici] at ht
      have hd1 : HasDerivAt (fun u ↦ Real.sinh u - u - u ^ 3 / 6)
          (Real.cosh t - 1 - t ^ 2 / 2) t := by
        convert ((Real.hasDerivAt_sinh t).sub (hasDerivAt_id' t)).sub
          ((hasDerivAt_pow 3 t).div_const 6) using 1
        ring
      rw [hd1.deriv]
      have hm2 : StrictMonoOn (fun u ↦ Real.cosh u - 1 - u ^ 2 / 2) (Ici 0) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun u hu ↦ ?_
        rw [interior_Ici] at hu
        have hd2 : HasDerivAt (fun w ↦ Real.cosh w - 1 - w ^ 2 / 2) (Real.sinh u - u) u := by
          convert ((Real.hasDerivAt_cosh u).sub_const 1).sub
            ((hasDerivAt_pow 2 u).div_const 2) using 1
          ring
        rw [hd2.deriv]
        exact sub_pos.mpr (Real.self_lt_sinh_iff.mpr hu)
      have h02 : Real.cosh 0 - 1 - (0 : ℝ) ^ 2 / 2 = 0 := by simp
      linarith [hm2 self_mem_Ici (mem_Ioi.mp ht).le (mem_Ioi.mp ht)]
    have h0 : Real.sinh 0 - 0 - (0 : ℝ) ^ 3 / 6 = 0 := by simp
    linarith [hmono self_mem_Ici hPlus.le hPlus]
  have ht1_gt_sixth : (1 / 6 : ℝ) <
      (Real.sinh αPlus * (Real.sinh αPlus - αPlus)) / αPlus ^ 4 := by
    rw [div_lt_div_iff₀ (by norm_num) (pow_pos hPlus 4)]
    have hprod : αPlus * (αPlus ^ 3 / 6) < Real.sinh αPlus * (Real.sinh αPlus - αPlus) :=
      mul_lt_mul hsinh_gt hcubic.le (by positivity) hsinh0.le
    linarith [show αPlus * (αPlus ^ 3 / 6) * 6 = 1 * αPlus ^ 4 by ring]
  rw [hid]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Strict positivity of the ensemble variance for all $p \in [0, 1]$ and $\alpha_+, \alpha_- > 0$.
-/
theorem varianceEnsemble_pos {p αPlus αMinus : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hPlus : 0 < αPlus) (hMinus : 0 < αMinus) :
    0 < varianceEnsemble p αPlus αMinus := by
  have hdecomp : varianceEnsemble p αPlus αMinus =
      p * (secondMomentPlus αPlus αMinus - mfptPlus αPlus αMinus ^ 2) +
      (1 - p) * (secondMomentPlus αMinus αPlus - mfptPlus αMinus αPlus ^ 2) +
      p * (1 - p) * (mfptPlus αPlus αMinus - mfptPlus αMinus αPlus) ^ 2 := by
    rw [varianceEnsemble_def, secondMomentEnsemble_apply, mfptEnsemble_apply]
    ring
  rw [hdecomp]
  have h1 := (quenched_variance_lower_bounds hPlus hMinus).1
  have h2 := (quenched_variance_lower_bounds hMinus hPlus).1
  have hp1' : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h3 : 0 ≤ p * (1 - p) * (mfptPlus αPlus αMinus - mfptPlus αMinus αPlus) ^ 2 := by positivity
  nlinarith

/-- Reflection symmetry of the ensemble standard deviation under $p \leftrightarrow 1 - p$ and
$\alpha_+ \leftrightarrow \alpha_-$ (Section 3, line 366). -/
theorem stdEnsemble_symm (p αPlus αMinus : ℝ) :
    stdEnsemble (1 - p) αMinus αPlus = stdEnsemble p αPlus αMinus := by
  rw [stdEnsemble_def, stdEnsemble_def]
  congr 1
  rw [varianceEnsemble_def, varianceEnsemble_def, secondMomentEnsemble_apply,
    secondMomentEnsemble_apply, mfptEnsemble_apply, mfptEnsemble_apply]
  ring_nf

/-- Boundary divergence of the ensemble standard deviation $\sigma_\tau(p; \alpha_+, \alpha_-) \to
+\infty$ as $\alpha_+ \to 0^+$, $\alpha_- \to 0^+$, or $\max(\alpha_+, \alpha_-) \to +\infty$
within $(0, \infty)^2$ for $p \in (0, 1)$ (Section 3, line 366). -/
theorem tendsto_stdEnsemble_boundary {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun q : ℝ × ℝ ↦ stdEnsemble p q.1 q.2)
      ((comap Prod.fst (𝓝[>] 0) ⊔ comap Prod.snd (𝓝[>] 0) ⊔
        comap (fun q : ℝ × ℝ ↦ max q.1 q.2) atTop) ⊓ principal (Ioi 0 ×ˢ Ioi 0)) atTop := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
    tendsto_atTop_atTop_of_monotone Real.sqrt_monotone fun b ↦
      ⟨max 0 b ^ 2, by rw [Real.sqrt_sq (le_max_left 0 b)]; exact le_max_right 0 b⟩
  suffices hvar : Tendsto (fun q : ℝ × ℝ ↦ varianceEnsemble p q.1 q.2)
      ((comap Prod.fst (𝓝[>] 0) ⊔ comap Prod.snd (𝓝[>] 0) ⊔
        comap (fun q : ℝ × ℝ ↦ max q.1 q.2) atTop) ⊓ principal (Ioi 0 ×ˢ Ioi 0)) atTop from
    (hsqrt_top.comp hvar).congr fun _ ↦ (stdEnsemble_def _ _ _).symm
  have hvar_lb : ∀ a > 0, ∀ b > 0,
      p * (secondMomentPlus a b - mfptPlus a b ^ 2) +
        (1 - p) * (secondMomentPlus b a - mfptPlus b a ^ 2) ≤
        varianceEnsemble p a b := fun a _ b _ ↦ by
    have hdecomp : varianceEnsemble p a b -
        (p * (secondMomentPlus a b - mfptPlus a b ^ 2) +
          (1 - p) * (secondMomentPlus b a - mfptPlus b a ^ 2)) =
        p * (1 - p) * (mfptPlus a b - mfptPlus b a) ^ 2 := by
      rw [varianceEnsemble_def, secondMomentEnsemble_apply, mfptEnsemble_apply]; ring
    linarith [show 0 ≤ p * (1 - p) * (mfptPlus a b - mfptPlus b a) ^ 2 by positivity]
  have hleft : Tendsto (fun q : ℝ × ℝ ↦ varianceEnsemble p q.1 q.2)
      (comap Prod.fst (𝓝[>] 0) ⊓ principal (Ioi 0 ×ˢ Ioi 0)) atTop := by
    have hfst : Tendsto (Prod.fst : ℝ × ℝ → ℝ)
        (comap Prod.fst (𝓝[>] 0) ⊓ principal (Ioi 0 ×ˢ Ioi 0)) (𝓝[>] 0) :=
      tendsto_comap.comp (tendsto_id.mono_left inf_le_left)
    have hsq0 : Tendsto (fun q : ℝ × ℝ ↦ q.1 ^ 2)
        (comap Prod.fst (𝓝[>] 0) ⊓ principal (Ioi 0 ×ˢ Ioi 0)) (𝓝[>] 0) := by
      have h0 : Tendsto (fun q : ℝ × ℝ ↦ q.1 ^ 2)
          (comap Prod.fst (𝓝[>] 0) ⊓ principal (Ioi 0 ×ˢ Ioi 0)) (𝓝 ((0 : ℝ) ^ 2)) :=
        ((continuous_pow 2).tendsto 0).comp (hfst.mono_right nhdsWithin_le_nhds)
      rw [zero_pow two_ne_zero] at h0
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 ?_
      filter_upwards [hfst self_mem_nhdsWithin] with q hq
      exact sq_pos_of_pos hq
    have hinv : Tendsto (fun q : ℝ × ℝ ↦ (1 - p) * (q.1 ^ 2)⁻¹)
        (comap Prod.fst (𝓝[>] 0) ⊓ principal (Ioi 0 ×ˢ Ioi 0)) atTop :=
      (tendsto_inv_nhdsGT_zero.comp hsq0).const_mul_atTop h1p
    refine tendsto_atTop_mono' _ ?_ hinv
    filter_upwards [mem_inf_of_right (mem_principal_self (Ioi 0 ×ˢ Ioi 0))] with q hq
    have hb1 := (quenched_variance_lower_bounds hq.1 hq.2).1
    have hb2 := (quenched_variance_lower_bounds hq.2 hq.1).2.1
    have hlb := hvar_lb q.1 hq.1 q.2 hq.2
    nlinarith
  have hright : Tendsto (fun q : ℝ × ℝ ↦ varianceEnsemble p q.1 q.2)
      (comap Prod.snd (𝓝[>] 0) ⊓ principal (Ioi 0 ×ˢ Ioi 0)) atTop := by
    have hsnd : Tendsto (Prod.snd : ℝ × ℝ → ℝ)
        (comap Prod.snd (𝓝[>] 0) ⊓ principal (Ioi 0 ×ˢ Ioi 0)) (𝓝[>] 0) :=
      tendsto_comap.comp (tendsto_id.mono_left inf_le_left)
    have hsq0 : Tendsto (fun q : ℝ × ℝ ↦ q.2 ^ 2)
        (comap Prod.snd (𝓝[>] 0) ⊓ principal (Ioi 0 ×ˢ Ioi 0)) (𝓝[>] 0) := by
      have h0 : Tendsto (fun q : ℝ × ℝ ↦ q.2 ^ 2)
          (comap Prod.snd (𝓝[>] 0) ⊓ principal (Ioi 0 ×ˢ Ioi 0)) (𝓝 ((0 : ℝ) ^ 2)) :=
        ((continuous_pow 2).tendsto 0).comp (hsnd.mono_right nhdsWithin_le_nhds)
      rw [zero_pow two_ne_zero] at h0
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 ?_
      filter_upwards [hsnd self_mem_nhdsWithin] with q hq
      exact sq_pos_of_pos hq
    have hinv : Tendsto (fun q : ℝ × ℝ ↦ p * (q.2 ^ 2)⁻¹)
        (comap Prod.snd (𝓝[>] 0) ⊓ principal (Ioi 0 ×ˢ Ioi 0)) atTop :=
      (tendsto_inv_nhdsGT_zero.comp hsq0).const_mul_atTop hp0
    refine tendsto_atTop_mono' _ ?_ hinv
    filter_upwards [mem_inf_of_right (mem_principal_self (Ioi 0 ×ˢ Ioi 0))] with q hq
    have hb1 := (quenched_variance_lower_bounds hq.1 hq.2).2.1
    have hb2 := (quenched_variance_lower_bounds hq.2 hq.1).1
    have hlb := hvar_lb q.1 hq.1 q.2 hq.2
    nlinarith
  have hsinh_growth : Tendsto (fun x : ℝ ↦ (Real.sinh x * (Real.sinh x - x)) / x ^ 4)
      atTop atTop := by
    have hexp_top : Tendsto (fun x : ℝ ↦ (Real.exp x / x ^ 4) / 8) atTop atTop :=
      (Real.tendsto_exp_div_pow_atTop 4).atTop_div_const (by norm_num)
    refine tendsto_atTop_mono' _ ?_ hexp_top
    filter_upwards [eventually_ge_atTop (8 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hx_quad : 4 * x ≤ x ^ 2 / 2 := by nlinarith
    have hexp_ge : x ^ 2 / 2 + x + 1 ≤ Real.exp x := by
      have hs := Real.sum_le_exp_of_nonneg hx_pos.le 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hs
      linarith
    have hsinh_ge : Real.exp x / 4 ≤ Real.sinh x - x := by
      rw [Real.sinh_eq]
      have he_neg : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hsinh_ge1 : 1 ≤ Real.sinh x := by linarith [Real.self_lt_sinh_iff.mpr hx_pos]
    have hprod : Real.exp x / 8 ≤ Real.sinh x * (Real.sinh x - x) := by nlinarith [Real.exp_pos x]
    calc (Real.exp x / x ^ 4) / 8 = (Real.exp x / 8) / x ^ 4 := by ring
      _ ≤ (Real.sinh x * (Real.sinh x - x)) / x ^ 4 :=
          div_le_div_of_nonneg_right hprod (by positivity)
  have htop : Tendsto (fun q : ℝ × ℝ ↦ varianceEnsemble p q.1 q.2)
      (comap (fun q : ℝ × ℝ ↦ max q.1 q.2) atTop ⊓ principal (Ioi 0 ×ˢ Ioi 0)) atTop := by
    rw [tendsto_atTop]
    intro B
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      ((hsinh_growth.const_mul_atTop (lt_min hp0 h1p)).eventually_gt_atTop B)
    have hmem1 : {q : ℝ × ℝ | max (1 : ℝ) R ≤ max q.1 q.2} ∈
        comap (fun q : ℝ × ℝ ↦ max q.1 q.2) atTop :=
      ⟨Ici (max 1 R), eventually_ge_atTop (max 1 R), fun _ h ↦ h⟩
    filter_upwards [inter_mem_inf hmem1 (mem_principal_self (Ioi 0 ×ˢ Ioi 0))] with q hq
    rcases hq with ⟨hmax, hpos⟩
    have hlb := hvar_lb q.1 hpos.1 q.2 hpos.2
    have hq1_pos := (quenched_variance_lower_bounds hpos.1 hpos.2).1
    have hq2_pos := (quenched_variance_lower_bounds hpos.2 hpos.1).1
    have hmax' : max (1 : ℝ) R ≤ max q.1 q.2 := hmax
    rcases le_max_iff.mp hmax' with hq1R | hq2R
    · have hB := hR q.1 ((le_max_right 1 R).trans hq1R)
      have hb3 := (quenched_variance_lower_bounds hpos.1 hpos.2).2.2
      have hnn : 0 ≤ (Real.sinh q.1 * (Real.sinh q.1 - q.1)) / q.1 ^ 4 := by
        have := Real.self_lt_sinh_iff.mpr hpos.1
        have : 0 < Real.sinh q.1 := Real.sinh_pos_iff.mpr hpos.1
        have : 0 < Real.sinh q.1 - q.1 := by linarith
        positivity
      have hstep : min p (1 - p) * ((Real.sinh q.1 * (Real.sinh q.1 - q.1)) / q.1 ^ 4) ≤
          p * (secondMomentPlus q.1 q.2 - mfptPlus q.1 q.2 ^ 2) :=
        (mul_le_mul_of_nonneg_right (min_le_left p (1 - p)) hnn).trans
          (mul_le_mul_of_nonneg_left hb3.le hp0.le)
      nlinarith
    · have hB := hR q.2 ((le_max_right 1 R).trans hq2R)
      have hb3 := (quenched_variance_lower_bounds hpos.2 hpos.1).2.2
      have hnn : 0 ≤ (Real.sinh q.2 * (Real.sinh q.2 - q.2)) / q.2 ^ 4 := by
        have := Real.self_lt_sinh_iff.mpr hpos.2
        have : 0 < Real.sinh q.2 := Real.sinh_pos_iff.mpr hpos.2
        have : 0 < Real.sinh q.2 - q.2 := by linarith
        positivity
      have hstep : min p (1 - p) * ((Real.sinh q.2 * (Real.sinh q.2 - q.2)) / q.2 ^ 4) ≤
          (1 - p) * (secondMomentPlus q.2 q.1 - mfptPlus q.2 q.1 ^ 2) :=
        (mul_le_mul_of_nonneg_right (min_le_right p (1 - p)) hnn).trans
          (mul_le_mul_of_nonneg_left hb3.le h1p.le)
      nlinarith
  simp only [inf_sup_right]
  exact (hleft.sup hright).sup htop

/-- Existence of an interior global minimizer $(\widehat{\alpha}_+, \widehat{\alpha}_-) \in
(0, \infty)^2$ of the ensemble standard deviation $\sigma_\tau(p; \alpha_+, \alpha_-)$ for every
$p \in (0, 1)$, satisfying Eq. (`eq:STD-opt`). -/
theorem exists_globalMin_stdEnsemble {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ αHatPlus > 0, ∃ αHatMinus > 0,
      (∀ a > 0, ∀ b > 0, stdEnsemble p αHatPlus αHatMinus ≤ stdEnsemble p a b) ∧
      deriv (fun x ↦ stdEnsemble p x αHatMinus) αHatPlus = 0 ∧
      deriv (fun y ↦ stdEnsemble p αHatPlus y) αHatMinus = 0 := by
  set S₀ : ℝ := stdEnsemble p 1 1 + 1
  have hcoerc := (tendsto_stdEnsemble_boundary hp0 hp1).eventually_gt_atTop S₀
  rw [Filter.eventually_inf_principal, Filter.eventually_sup, Filter.eventually_sup,
    Filter.eventually_comap, Filter.eventually_comap, Filter.eventually_comap] at hcoerc
  obtain ⟨⟨hU₁, hU₂⟩, hU₃⟩ := hcoerc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp hU₁
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhdsWithin_iff.mp hU₂
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hU₃
  set δ : ℝ := min 1 (min (δ₁ / 2) (δ₂ / 2))
  have hδ_pos : 0 < δ := by positivity
  set R : ℝ := max 1 R₀
  have hδ_le_1 : δ ≤ 1 := min_le_left _ _
  have h1_le_R : 1 ≤ R := le_max_left 1 R₀
  set K : Set (ℝ × ℝ) := Icc δ R ×ˢ Icc δ R
  have h11_mem : ((1 : ℝ), (1 : ℝ)) ∈ K := ⟨⟨hδ_le_1, h1_le_R⟩, ⟨hδ_le_1, h1_le_R⟩⟩
  have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ stdEnsemble p q.1 q.2) K := by
    intro q hq
    have hq1 : 0 < q.1 := lt_of_lt_of_le hδ_pos hq.1.1
    have hq2 : 0 < q.2 := lt_of_lt_of_le hδ_pos hq.2.1
    have hc_var : ContinuousAt (fun z : ℝ × ℝ ↦ varianceEnsemble p z.1 z.2) q := by
      simp only [varianceEnsemble_def, secondMomentEnsemble_apply, mfptEnsemble_apply,
        secondMomentPlus_def, mfptPlus_def]
      fun_prop (disch := positivity)
    have hfun : (fun z : ℝ × ℝ ↦ stdEnsemble p z.1 z.2) =
        fun z : ℝ × ℝ ↦ Real.sqrt (varianceEnsemble p z.1 z.2) := by
      ext z; exact stdEnsemble_def p z.1 z.2
    rw [hfun]
    exact (Real.continuous_sqrt.continuousAt.comp hc_var).continuousWithinAt
  obtain ⟨⟨a, b⟩, hmemK, hminK⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ⟨(1, 1), h11_mem⟩ hcont
  have ha_pos : 0 < a := lt_of_lt_of_le hδ_pos hmemK.1.1
  have hb_pos : 0 < b := lt_of_lt_of_le hδ_pos hmemK.2.1
  have hglobal : ∀ x > 0, ∀ y > 0, stdEnsemble p a b ≤ stdEnsemble p x y := by
    intro x hx y hy
    by_cases hxy : (x, y) ∈ K
    · exact hminK hxy
    · have hab_le : stdEnsemble p a b ≤ S₀ :=
        (hminK h11_mem).trans (by linarith : stdEnsemble p 1 1 ≤ S₀)
      have hS₀_lt : S₀ < stdEnsemble p x y := by
        by_cases hxδ : x < δ
        · have hx_ball : x ∈ Metric.ball (0 : ℝ) δ₁ ∩ Ioi 0 := by
            refine ⟨?_, hx⟩
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx]
            have : δ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
            linarith
          exact hδ₁ hx_ball (x, y) rfl ⟨hx, hy⟩
        · by_cases hyδ : y < δ
          · have hy_ball : y ∈ Metric.ball (0 : ℝ) δ₂ ∩ Ioi 0 := by
              refine ⟨?_, hy⟩
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy]
              have : δ ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
              linarith
            exact hδ₂ hy_ball (x, y) rfl ⟨hx, hy⟩
          · push Not at hxδ hyδ
            have hmax : R < max x y := by
              by_contra hleR
              push Not at hleR
              exact hxy ⟨⟨hxδ, (le_max_left x y).trans hleR⟩,
                ⟨hyδ, (le_max_right x y).trans hleR⟩⟩
            exact hR₀ (max x y) ((le_max_right 1 R₀).trans hmax.le) (x, y) rfl ⟨hx, hy⟩
      exact hab_le.trans hS₀_lt.le
  refine ⟨a, ha_pos, b, hb_pos, hglobal, IsLocalMin.deriv_eq_zero ?_, IsLocalMin.deriv_eq_zero ?_⟩
  · filter_upwards [Ioi_mem_nhds ha_pos] with x hx
    exact hglobal x hx b hb_pos
  · filter_upwards [Ioi_mem_nhds hb_pos] with y hy
    exact hglobal a ha_pos y hy

/-- Strict universal lower bound $\sigma_\tau(p; \alpha_+, \alpha_-) > \sqrt{(1 - p)/6}$ on
$(0, \infty)^2$ for $p \in [0, 1)$, showing that any minimizer satisfies
$\liminf_{p \to 0^+} \widehat{\sigma}_\tau(p) \ge 1 / \sqrt{6}$. -/
theorem stdEnsemble_gt_sqrt_one_sub_div_six {p αPlus αMinus : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hPlus : 0 < αPlus) (hMinus : 0 < αMinus) :
    Real.sqrt ((1 - p) / 6) < stdEnsemble p αPlus αMinus := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hvar : (1 - p) / 6 < varianceEnsemble p αPlus αMinus := by
    have hdecomp : varianceEnsemble p αPlus αMinus =
        p * (secondMomentPlus αPlus αMinus - mfptPlus αPlus αMinus ^ 2) +
        (1 - p) * (secondMomentPlus αMinus αPlus - mfptPlus αMinus αPlus ^ 2) +
        p * (1 - p) * (mfptPlus αPlus αMinus - mfptPlus αMinus αPlus) ^ 2 := by
      rw [varianceEnsemble_def, secondMomentEnsemble_apply, mfptEnsemble_apply]; ring
    rw [hdecomp]
    have hb1 := (quenched_variance_lower_bounds hPlus hMinus).1
    have hb2 := (quenched_variance_lower_bounds hMinus hPlus).1
    have h3 : 0 ≤ p * (1 - p) * (mfptPlus αPlus αMinus - mfptPlus αMinus αPlus) ^ 2 := by
      positivity
    nlinarith
  rw [stdEnsemble_def]
  exact Real.sqrt_lt_sqrt (by positivity) hvar

end Papers.arxiv_2305_14245
