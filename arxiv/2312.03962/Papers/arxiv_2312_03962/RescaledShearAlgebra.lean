module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter H. Baxendale, "Lyapunov exponents and
   shear-induced chaos for a Hopf bifurcation with additive noise", arXiv:2312.03962,
   https://arxiv.org/abs/2312.03962, DOI: https://doi.org/10.1007/s00440-024-01301-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03962.RiccatiAlgebra

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Rescaled Shear Generator, Intertwining, and Chemnitz–Engel Operator Hierarchy

Formalizes the rescaled shear (`w = z / A(r)`) differential operators `shearM1`, `shearM2`, and
`shearM`, the exact generator intertwining identity `hopfLrz_comp_div_hopfScaleA`, the radial
comparison `abs_rescaled_shearPhi_sub_imkellerPhi_le`, the Chemnitz–Engel operator decomposition
`ceM4`–`ceM7` (`shearM_eq_ce_decomp`), and uniform compact-cutoff product bounds
(`arXiv:2312.03962`, Sections 6.2–6.3 and 8).

## Main declarations
- `Papers.«arxiv-2312.03962».shearM1`, `Papers.«arxiv-2312.03962».shearM2`,
  `Papers.«arxiv-2312.03962».shearM`, `Papers.«arxiv-2312.03962».hopfLrz_comp_div_hopfScaleA`.
- `Papers.«arxiv-2312.03962».abs_rescaled_shearPhi_sub_imkellerPhi_le`,
  `Papers.«arxiv-2312.03962».ceM4`, `Papers.«arxiv-2312.03962».ceM5`,
  `Papers.«arxiv-2312.03962».ceM6`, `Papers.«arxiv-2312.03962».ceM7`,
  `Papers.«arxiv-2312.03962».shearM_eq_ce_decomp`,
  `Papers.«arxiv-2312.03962».exists_bound_shearM1_shearM2_cutoff_mul`,
  `Papers.«arxiv-2312.03962».exists_bound_ceM_cutoff_mul`.

## Source correspondence
- Lemma `\ref{lem w}` (`\eqref{w}`), Corollary `\ref{cor lam}` (`\eqref{M}`), Lemmas
  `\ref{lem Phi zeta}` and `\ref{lem M CE}` (`\eqref{M CE}`), Propositions `\ref{prop Phi}` and
  `\ref{prop Phi CE}`.

## Formalization notes
None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2312_03962

/-! ### 3. Rescaled shear operators, intertwining, Chemnitz–Engel decomposition, and cutoffs -/

/-- Order-`1` radial-shear coupling operator `M₁ H(r, w)` in the rescaled generator `M`. -/
def shearM1 (μ a σ : ℝ) (H : ℝ → ℝ → ℝ) (r w : ℝ) : ℝ :=
  (μ * r - a * r ^ 3 + σ ^ 2 / (2 * r)) * deriv (fun r' ↦ H r' w) r +
    (-(4 * μ) / 3 + 10 * a * r ^ 2 / 3 + 17 * σ ^ 2 / (9 * r ^ 2)) * w * deriv (H r) w +
    (σ ^ 2 / 2) * deriv (deriv (fun r' ↦ H r' w)) r -
    (4 * σ ^ 2 * w / (3 * r)) * deriv (fun r' ↦ deriv (H r') w) r +
    (17 * σ ^ 2 * w ^ 2 / (9 * r ^ 2)) * deriv (deriv (H r)) w

/-- Definitional expansion of `shearM1`. -/
theorem shearM1_def (μ a σ : ℝ) (H : ℝ → ℝ → ℝ) (r w : ℝ) :
    shearM1 μ a σ H r w = (μ * r - a * r ^ 3 + σ ^ 2 / (2 * r)) * deriv (fun r' ↦ H r' w) r +
      (-(4 * μ) / 3 + 10 * a * r ^ 2 / 3 + 17 * σ ^ 2 / (9 * r ^ 2)) * w * deriv (H r) w +
      (σ ^ 2 / 2) * deriv (deriv (fun r' ↦ H r' w)) r -
      (4 * σ ^ 2 * w / (3 * r)) * deriv (fun r' ↦ deriv (H r') w) r +
      (17 * σ ^ 2 * w ^ 2 / (9 * r ^ 2)) * deriv (deriv (H r)) w := rfl

@[simp, grind =]
theorem shearM1_apply (μ a σ : ℝ) (H : ℝ → ℝ → ℝ) (r w : ℝ) :
    shearM1 μ a σ H r w = (μ * r - a * r ^ 3 + σ ^ 2 / (2 * r)) * deriv (fun r' ↦ H r' w) r +
      (-(4 * μ) / 3 + 10 * a * r ^ 2 / 3 + 17 * σ ^ 2 / (9 * r ^ 2)) * w * deriv (H r) w +
      (σ ^ 2 / 2) * deriv (deriv (fun r' ↦ H r' w)) r -
      (4 * σ ^ 2 * w / (3 * r)) * deriv (fun r' ↦ deriv (H r') w) r +
      (17 * σ ^ 2 * w ^ 2 / (9 * r ^ 2)) * deriv (deriv (H r)) w := rfl

/-- High-order angular diffusion operator `M₂ H(r, w) = (σ⁴ / (2 r⁴)) ∂²_w H(r, w)`. -/
def shearM2 (σ : ℝ) (H : ℝ → ℝ → ℝ) (r w : ℝ) : ℝ :=
  (σ ^ 4 / (2 * r ^ 4)) * deriv (deriv (H r)) w

/-- Definitional expansion of `shearM2`. -/
theorem shearM2_def (σ : ℝ) (H : ℝ → ℝ → ℝ) (r w : ℝ) :
    shearM2 σ H r w = (σ ^ 4 / (2 * r ^ 4)) * deriv (deriv (H r)) w := rfl

@[simp, grind =]
theorem shearM2_apply (σ : ℝ) (H : ℝ → ℝ → ℝ) (r w : ℝ) :
    shearM2 σ H r w = (σ ^ 4 / (2 * r ^ 4)) * deriv (deriv (H r)) w := rfl

/-- Full rescaled `(r, w)` diffusion generator
`M = (2 b σ r)^{2/3} M₀ + M₁ + (2 b σ r)^{-2/3} M₂`. -/
def shearM (μ a b σ : ℝ) (H : ℝ → ℝ → ℝ) (r w : ℝ) : ℝ :=
  (2 * b * σ * r) ^ ((2 : ℝ) / 3) * shearM0 (H r) w + shearM1 μ a σ H r w +
    (2 * b * σ * r) ^ (-(2 : ℝ) / 3) * shearM2 σ H r w

/-- Definitional expansion of `shearM`. -/
theorem shearM_def (μ a b σ : ℝ) (H : ℝ → ℝ → ℝ) (r w : ℝ) :
    shearM μ a b σ H r w = (2 * b * σ * r) ^ ((2 : ℝ) / 3) * shearM0 (H r) w +
      shearM1 μ a σ H r w + (2 * b * σ * r) ^ (-(2 : ℝ) / 3) * shearM2 σ H r w := rfl

@[simp, grind =]
theorem shearM_apply (μ a b σ : ℝ) (H : ℝ → ℝ → ℝ) (r w : ℝ) :
    shearM μ a b σ H r w = (2 * b * σ * r) ^ ((2 : ℝ) / 3) * shearM0 (H r) w +
      shearM1 μ a σ H r w + (2 * b * σ * r) ^ (-(2 : ℝ) / 3) * shearM2 σ H r w := rfl

private lemma clm_prod_apply (L : ℝ × ℝ →L[ℝ] ℝ) (x y : ℝ) :
    L (x, y) = x * L (1, 0) + y * L (0, 1) := by
  have hxy : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hxy, L.map_add, L.map_smul, L.map_smul]; rfl

private lemma deriv_comp_right_of_contDiffOn {H : ℝ → ℝ → ℝ}
    (hH : ContDiffOn ℝ 2 (Function.uncurry H) (Set.Ioi (0 : ℝ) ×ˢ Set.univ))
    {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hg1 : ∀ᶠ s in 𝓝 r, HasDerivAt g (deriv g s) s)
    (hg2 : HasDerivAt (deriv g) (deriv (deriv g) r) r) :
    deriv (fun s ↦ H s (g s)) r =
      deriv (fun s ↦ H s (g r)) r + deriv g r * deriv (H r) (g r) ∧
    deriv (deriv (fun s ↦ H s (g s))) r =
      deriv (deriv (fun s ↦ H s (g r))) r +
        2 * deriv g r * deriv (fun s ↦ deriv (H s) (g r)) r +
        (deriv g r) ^ 2 * deriv (deriv (H r)) (g r) + deriv (deriv g) r * deriv (H r) (g r) := by
  set U : ℝ × ℝ → ℝ := Function.uncurry H
  set w : ℝ := g r
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hU_at : ∀ {s : ℝ} (y : ℝ), 0 < s → ContDiffAt ℝ 2 U (s, y) := fun {s} y hs ↦
    (hH (s, y) ⟨hs, trivial⟩).contDiffAt (hopen.mem_nhds ⟨hs, trivial⟩)
  have hHr : ∀ {s : ℝ} (y : ℝ), 0 < s →
      HasDerivAt (fun s' ↦ H s' y) (fderiv ℝ U (s, y) (1, 0)) s := fun {s} y hs ↦ by
    have hfU := ((hU_at y hs).differentiableAt (by simp)).hasFDerivAt
    exact hfU.comp_hasDerivAt s (HasDerivAt.prodMk (hasDerivAt_id' s) (hasDerivAt_const s y))
  have hHw : ∀ {s : ℝ} (y : ℝ), 0 < s →
      HasDerivAt (H s) (fderiv ℝ U (s, y) (0, 1)) y := fun {s} y hs ↦ by
    have hfU := ((hU_at y hs).differentiableAt (by simp)).hasFDerivAt
    exact hfU.comp_hasDerivAt y (HasDerivAt.prodMk (hasDerivAt_const y s) (hasDerivAt_id' y))
  have hcomp_at : ∀ {s : ℝ}, 0 < s → HasDerivAt g (deriv g s) s →
      HasDerivAt (fun s' ↦ H s' (g s'))
        (fderiv ℝ U (s, g s) (1, 0) + deriv g s * fderiv ℝ U (s, g s) (0, 1)) s := by
    intro s hs hgs
    have hfU := ((hU_at (g s) hs).differentiableAt (by simp)).hasFDerivAt
    refine (hfU.comp_hasDerivAt s (HasDerivAt.prodMk (hasDerivAt_id' s) hgs)).congr_deriv ?_
    simpa using clm_prod_apply (fderiv ℝ U (s, g s)) 1 (deriv g s)
  have hgr : HasDerivAt g (deriv g r) r := hg1.self_of_nhds
  refine ⟨by rw [(hcomp_at hr hgr).deriv, (hHr w hr).deriv, (hHw w hr).deriv], ?_⟩
  set D2U := fderiv ℝ (fderiv ℝ U) (r, w)
  have hU_rw : ContDiffAt ℝ 2 U (r, w) := hU_at w hr
  have hd_fU : HasFDerivAt (fderiv ℝ U) D2U (r, w) :=
    ((hU_rw.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hsymm : D2U (0, 1) (1, 0) = D2U (1, 0) (0, 1) :=
    (hU_rw.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hev_deriv : ∀ (v γ' : ℝ × ℝ) {γ : ℝ → ℝ × ℝ} {t₀ : ℝ},
      HasDerivAt γ γ' t₀ → γ t₀ = (r, w) →
      HasDerivAt (fun t ↦ fderiv ℝ U (γ t) v) (D2U γ' v) t₀ := by
    intro v γ' γ t₀ hγ hγ0
    have hclm := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt (x := fderiv ℝ U (r, w))
    rw [← hγ0] at hd_fU hclm
    exact (hclm.comp (γ t₀) hd_fU).comp_hasDerivAt t₀ hγ
  have hγ_r := HasDerivAt.prodMk (hasDerivAt_id' r) (hasDerivAt_const r w)
  have h_rr : deriv (deriv (fun s ↦ H s w)) r = D2U (1, 0) (1, 0) := by
    have hev : deriv (fun s ↦ H s w) =ᶠ[𝓝 r] fun s ↦ fderiv ℝ U (s, w) (1, 0) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs using (hHr w hs).deriv
    rw [hev.deriv_eq]; exact (hev_deriv (1, 0) (1, 0) hγ_r rfl).deriv
  have h_rw : deriv (fun s ↦ deriv (H s) w) r = D2U (1, 0) (0, 1) := by
    have hev : (fun s ↦ deriv (H s) w) =ᶠ[𝓝 r] fun s ↦ fderiv ℝ U (s, w) (0, 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs using (hHw w hs).deriv
    rw [hev.deriv_eq]; exact (hev_deriv (0, 1) (1, 0) hγ_r rfl).deriv
  have h_ww : deriv (deriv (H r)) w = D2U (0, 1) (0, 1) := by
    rw [show deriv (H r) = fun y ↦ fderiv ℝ U (r, y) (0, 1) from funext fun y ↦ (hHw y hr).deriv]
    exact (hev_deriv (0, 1) (0, 1)
      (HasDerivAt.prodMk (hasDerivAt_const w r) (hasDerivAt_id' w)) rfl).deriv
  have hd_comp_ev : deriv (fun s ↦ H s (g s)) =ᶠ[𝓝 r]
      fun s ↦ fderiv ℝ U (s, g s) (1, 0) + deriv g s * fderiv ℝ U (s, g s) (0, 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr, hg1] with s hs hgs using (hcomp_at hs hgs).deriv
  have hγg := HasDerivAt.prodMk (hasDerivAt_id' r) hgr
  have hs1 := hev_deriv (1, 0) (1, deriv g r) hγg rfl
  have hs2 := hev_deriv (0, 1) (1, deriv g r) hγg rfl
  have hcomb : HasDerivAt
      (fun s ↦ fderiv ℝ U (s, g s) (1, 0) + deriv g s * fderiv ℝ U (s, g s) (0, 1))
      (D2U (1, deriv g r) (1, 0) +
        (deriv (deriv g) r * fderiv ℝ U (r, w) (0, 1) +
          deriv g r * D2U (1, deriv g r) (0, 1))) r :=
    hs1.add (hg2.mul hs2)
  have hd1_vec : D2U (1, deriv g r) = D2U (1, 0) + deriv g r • D2U (0, 1) := by
    have hxy : ((1 : ℝ), deriv g r) =
        (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + deriv g r • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hxy, D2U.map_add, D2U.map_smul, D2U.map_smul, one_smul]
  rw [hd_comp_ev.deriv_eq, hcomb.deriv, (hHw w hr).deriv, h_rr, h_rw, h_ww, hd1_vec]
  simp only [add_apply, smul_apply, smul_eq_mul, hsymm]
  ring

private lemma hasDerivAt_div_hopfScaleA {b σ r : ℝ} (hb : 0 < b) (hσ : 0 < σ) (hr : 0 < r)
    (z : ℝ) :
    HasDerivAt (fun s ↦ z / hopfScaleA b σ s) (-(4 / 3) * (z / hopfScaleA b σ r) / r) r := by
  have hA : hopfScaleA b σ r ≠ 0 := (hopfScaleA_pos hb hσ hr).ne'
  refine ((hasDerivAt_const r z).div (hasDerivAt_hopfScaleA hb.le σ hr) hA).congr_deriv ?_
  field_simp [hA, hr.ne']; ring

private lemma hasDerivAt_deriv_div_hopfScaleA {b σ r : ℝ} (hb : 0 < b) (hσ : 0 < σ) (hr : 0 < r)
    (z : ℝ) :
    HasDerivAt (deriv (fun s ↦ z / hopfScaleA b σ s))
      ((28 / 9) * (z / hopfScaleA b σ r) / r ^ 2) r := by
  have hev : deriv (fun s ↦ z / hopfScaleA b σ s) =ᶠ[𝓝 r]
      fun s ↦ -(4 / 3) * (z / hopfScaleA b σ s) / s := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
      using (hasDerivAt_div_hopfScaleA hb hσ hs z).deriv
  refine ((((hasDerivAt_div_hopfScaleA hb hσ hr z).const_mul (-(4 / 3))).div
    (hasDerivAt_id' r) hr.ne').congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hr.ne']; ring

private lemma sq_div_two_mul_sq_mul_hopfScaleA_sq {b σ r : ℝ}
    (hb : 0 < b) (hσ : 0 < σ) (hr : 0 < r) :
    σ ^ 2 / (2 * r ^ 2 * hopfScaleA b σ r ^ 2) =
      (2 * b * σ * r) ^ (-(2 : ℝ) / 3) * (σ ^ 4 / (2 * r ^ 4)) := by
  have hA : hopfScaleA b σ r ≠ 0 := (hopfScaleA_pos hb hσ hr).ne'
  rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg (by positivity),
    ← sq_mul_hopfScaleA_sq_div_sq hb hσ hr]
  field_simp [hA, hσ.ne', hr.ne']

/-- Generator intertwining under the rescaled shear substitution `w = z / A(r)` (`0 < b`,
`0 < σ`, `0 < r`): for any `C²` function `H` on `(0, ∞) × ℝ`,
`L (H(r, z / A(r))) = (M H)(r, z / A(r))`. -/
theorem hopfLrz_comp_div_hopfScaleA (μ a : ℝ) {b σ r : ℝ}
    (hb : 0 < b) (hσ : 0 < σ) (hr : 0 < r) (z : ℝ) {H : ℝ → ℝ → ℝ}
    (hH : ContDiffOn ℝ 2 (Function.uncurry H) (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) :
    hopfLrz μ a b σ (fun r' z' ↦ H r' (z' / hopfScaleA b σ r')) r z =
      shearM μ a b σ H r (z / hopfScaleA b σ r) := by
  set g : ℝ → ℝ := fun s ↦ z / hopfScaleA b σ s
  set A : ℝ := hopfScaleA b σ r
  set w : ℝ := g r
  have hA : 0 < A := hopfScaleA_pos hb hσ hr
  have hg1 : ∀ᶠ s in 𝓝 r, HasDerivAt g (deriv g s) s := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    have hd := hasDerivAt_div_hopfScaleA hb hσ hs z; rwa [hd.deriv]
  have hd2g : HasDerivAt (deriv g) (deriv (deriv g) r) r := by
    have hd := hasDerivAt_deriv_div_hopfScaleA hb hσ hr z; rwa [hd.deriv]
  obtain ⟨hFr, hFrr⟩ := deriv_comp_right_of_contDiffOn hH hr hg1 hd2g
  have hFz_fun : ∀ y : ℝ, deriv (fun z' ↦ H r (z' / A)) y = A⁻¹ * deriv (H r) (y / A) := fun y ↦ by
    simp only [div_eq_inv_mul, deriv_comp_mul_left, smul_eq_mul]
  have hFzz : deriv (deriv (fun z' ↦ H r (z' / A))) z = A⁻¹ ^ 2 * deriv (deriv (H r)) w := by
    rw [funext hFz_fun, deriv_const_mul_field]
    have h2 : deriv (fun y : ℝ ↦ deriv (H r) (y / A)) z = A⁻¹ * deriv (deriv (H r)) (z / A) := by
      simp only [div_eq_inv_mul, deriv_comp_mul_left, smul_eq_mul]
    rw [h2]; dsimp only [w, g, A]; ring
  rw [hopfLrz_apply, hopfLr_apply, hopfLz_apply]
  change (μ * r - a * r ^ 3 + σ ^ 2 / (2 * r)) * deriv (fun s ↦ H s (g s)) r +
      (σ ^ 2 / 2) * deriv (deriv (fun s ↦ H s (g s))) r +
      ((r ^ 2 * (2 * b + 2 * a * z) + (σ ^ 2 / r ^ 2) * (1 + z ^ 2) * z) *
        deriv (fun z' ↦ H r (z' / A)) z +
      (σ ^ 2 / (2 * r ^ 2)) * (1 + z ^ 2) ^ 2 * deriv (deriv (fun z' ↦ H r (z' / A))) z) =
      shearM μ a b σ H r w
  rw [hFr, hFrr, (hasDerivAt_div_hopfScaleA hb hσ hr z).deriv,
    (hasDerivAt_deriv_div_hopfScaleA hb hσ hr z).deriv, hFz_fun z, hFzz,
    shearM_apply, shearM0_apply, shearM1_apply, shearM2_apply]
  have hz : z = A * w := by dsimp only [w, g]; exact (mul_div_cancel₀ z hA.ne').symm
  have hc_w1 : (r ^ 2 * (2 * b + 2 * a * z) + (σ ^ 2 / r ^ 2) * (1 + z ^ 2) * z) * A⁻¹ =
      (2 * b * r ^ 2 / A) + (σ ^ 2 * A ^ 2 / r ^ 2) * w ^ 3 +
        (2 * a * r ^ 2 + σ ^ 2 / r ^ 2) * w := by rw [hz]; field_simp [hA.ne', hr.ne']; ring
  have hc_w2 : (σ ^ 2 / (2 * r ^ 2)) * (1 + z ^ 2) ^ 2 * A⁻¹ ^ 2 =
      σ ^ 2 / (2 * r ^ 2 * A ^ 2) + (σ ^ 2 * w ^ 2 / r ^ 2) +
        (σ ^ 2 * A ^ 2 / r ^ 2) * (w ^ 4 / 2) := by rw [hz]; field_simp [hA.ne', hr.ne']; ring
  rw [show (r ^ 2 * (2 * b + 2 * a * z) + (σ ^ 2 / r ^ 2) * (1 + z ^ 2) * z) *
        (A⁻¹ * deriv (H r) w) =
        ((r ^ 2 * (2 * b + 2 * a * z) + (σ ^ 2 / r ^ 2) * (1 + z ^ 2) * z) * A⁻¹) *
          deriv (H r) w by ring,
      show (σ ^ 2 / (2 * r ^ 2)) * (1 + z ^ 2) ^ 2 * (A⁻¹ ^ 2 * deriv (deriv (H r)) w) =
        ((σ ^ 2 / (2 * r ^ 2)) * (1 + z ^ 2) ^ 2 * A⁻¹ ^ 2) * deriv (deriv (H r)) w by ring,
      hc_w1, hc_w2]
  dsimp only [A]
  rw [two_mul_div_hopfScaleA hb hσ hr, sq_mul_hopfScaleA_sq_div_sq hb hσ hr,
    sq_div_two_mul_sq_mul_hopfScaleA_sq hb hσ hr]
  set P := (2 * b * σ * r) ^ ((2 : ℝ) / 3)
  set Q := (2 * b * σ * r) ^ (-(2 : ℝ) / 3)
  set dHr := deriv (fun s ↦ H s w) r
  set dHrr := deriv (deriv (fun s ↦ H s w)) r
  set dHrw := deriv (fun s ↦ deriv (H s) w) r
  set dHw := deriv (H r) w
  set dHww := deriv (deriv (H r)) w
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp [hr_ne]; ring

private lemma two_mul_mu_mul_zeta_rpow_third {μ a b σ : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) :
    2 * μ * (b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)) ^ ((1 : ℝ) / 3) =
      (2 * b * σ) ^ ((2 : ℝ) / 3) * (Real.sqrt (μ / a)) ^ ((2 : ℝ) / 3) := by
  have hbs : 0 < b * σ := mul_pos hb hσ
  have hma : 0 < μ / a := div_pos hμ ha
  refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp ?_
  rw [mul_pow, mul_pow, mul_pow,
    ← Real.rpow_natCast ((b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)) ^ ((1 : ℝ) / 3)) 3,
    ← Real.rpow_mul (by positivity), show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num, Real.rpow_one,
    ← Real.rpow_natCast ((2 * b * σ) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul (by positivity),
    show (2 : ℝ) / 3 * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
    ← Real.rpow_natCast ((Real.sqrt (μ / a)) ^ ((2 : ℝ) / 3)) 3,
    ← Real.rpow_mul (Real.sqrt_nonneg _), show (2 : ℝ) / 3 * (3 : ℕ) = (2 : ℕ) by norm_num,
    Real.rpow_natCast, Real.sq_sqrt hma.le]
  field_simp [hμ.ne', ha.ne']

/-- Pointwise intermediate-regime error bound around `r₀ = √(μ / a)` with
`ζ = b² σ² / (2 a μ²)` (`0 < μ`, `0 < a`, `0 < b`, `0 < σ`). -/
theorem abs_rescaled_shearPhi_sub_imkellerPhi_le {μ a b σ : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) (r w : ℝ) :
    let r₀ := Real.sqrt (μ / a)
    let ζ := b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)
    |(2 * b * σ) ^ ((2 : ℝ) / 3) * r ^ ((2 : ℝ) / 3) * shearPhi w -
        2 * a * r ^ 2 / (1 + w ^ 2) - 2 * μ * imkellerPhi ζ w| ≤
      (2 * b * σ) ^ ((2 : ℝ) / 3) * |r ^ ((2 : ℝ) / 3) - r₀ ^ ((2 : ℝ) / 3)| +
        2 * a * |r ^ 2 - r₀ ^ 2| := by
  dsimp only
  set r₀ := Real.sqrt (μ / a)
  set ζ := b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)
  have hr₀_sq : a * r₀ ^ 2 = μ := by
    dsimp [r₀]; rw [Real.sq_sqrt (div_nonneg hμ.le ha.le), mul_div_cancel₀ μ ha.ne']
  have hζ_eq := two_mul_mu_mul_zeta_rpow_third hμ ha hb hσ
  rw [imkellerPhi_apply, show (2 * b * σ) ^ ((2 : ℝ) / 3) * r ^ ((2 : ℝ) / 3) * shearPhi w -
        2 * a * r ^ 2 / (1 + w ^ 2) - 2 * μ * (ζ ^ ((1 : ℝ) / 3) * shearPhi w - 1 / (1 + w ^ 2)) =
      (2 * b * σ) ^ ((2 : ℝ) / 3) * (r ^ ((2 : ℝ) / 3) - r₀ ^ ((2 : ℝ) / 3)) * shearPhi w -
        2 * a * (r ^ 2 - r₀ ^ 2) / (1 + w ^ 2) by
    have h1 : 2 * μ * (1 / (1 + w ^ 2)) = 2 * a * r₀ ^ 2 / (1 + w ^ 2) := by rw [← hr₀_sq]; ring
    linear_combination -shearPhi w * hζ_eq + h1]
  have hbs_nn : 0 ≤ (2 * b * σ) ^ ((2 : ℝ) / 3) := by
    have : 0 < b * σ := mul_pos hb hσ; positivity
  have ht1 : |(2 * b * σ) ^ ((2 : ℝ) / 3) * (r ^ ((2 : ℝ) / 3) - r₀ ^ ((2 : ℝ) / 3)) *
        shearPhi w| ≤
      (2 * b * σ) ^ ((2 : ℝ) / 3) * |r ^ ((2 : ℝ) / 3) - r₀ ^ ((2 : ℝ) / 3)| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hbs_nn]
    exact mul_le_of_le_one_right (by positivity) (abs_shearPhi_le_one w)
  have ht2 : |2 * a * (r ^ 2 - r₀ ^ 2) / (1 + w ^ 2)| ≤ 2 * a * |r ^ 2 - r₀ ^ 2| := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos ha,
      abs_of_pos (by positivity : 0 < 1 + w ^ 2)]
    exact div_le_self (by positivity) (by linarith [sq_nonneg w])
  linarith [abs_sub
    ((2 * b * σ) ^ ((2 : ℝ) / 3) * (r ^ ((2 : ℝ) / 3) - r₀ ^ ((2 : ℝ) / 3)) * shearPhi w)
    (2 * a * (r ^ 2 - r₀ ^ 2) / (1 + w ^ 2))]

/-- Chemnitz–Engel remainder operator
`M₄ H(r, w) = (1 + w³) ∂_w H(r, w) + (w⁴ / 2) ∂²_w H(r, w)`. -/
def ceM4 (H : ℝ → ℝ → ℝ) (r w : ℝ) : ℝ :=
  (1 + w ^ 3) * deriv (H r) w + (w ^ 4 / 2) * deriv (deriv (H r)) w

/-- Definitional expansion of `ceM4`. -/
theorem ceM4_def (H : ℝ → ℝ → ℝ) (r w : ℝ) :
    ceM4 H r w = (1 + w ^ 3) * deriv (H r) w + (w ^ 4 / 2) * deriv (deriv (H r)) w := rfl

@[simp, grind =]
theorem ceM4_apply (H : ℝ → ℝ → ℝ) (r w : ℝ) :
    ceM4 H r w = (1 + w ^ 3) * deriv (H r) w + (w ^ 4 / 2) * deriv (deriv (H r)) w := rfl

/-- Agreement `ceM4 H r w = shearM0 (H r) w`. -/
theorem ceM4_eq_shearM0 (H : ℝ → ℝ → ℝ) (r w : ℝ) :
    ceM4 H r w = shearM0 (H r) w := by rw [ceM4_apply, shearM0_apply]

/-- Chemnitz–Engel radial-drift remainder operator
`M₅ H(r, w) = -r ∂_r H(r, w) + (10 w / 3) ∂_w H(r, w)`. -/
def ceM5 (H : ℝ → ℝ → ℝ) (r w : ℝ) : ℝ :=
  -r * deriv (fun r' ↦ H r' w) r + (10 * w / 3) * deriv (H r) w

/-- Definitional expansion of `ceM5`. -/
theorem ceM5_def (H : ℝ → ℝ → ℝ) (r w : ℝ) :
    ceM5 H r w = -r * deriv (fun r' ↦ H r' w) r + (10 * w / 3) * deriv (H r) w := rfl

@[simp, grind =]
theorem ceM5_apply (H : ℝ → ℝ → ℝ) (r w : ℝ) :
    ceM5 H r w = -r * deriv (fun r' ↦ H r' w) r + (10 * w / 3) * deriv (H r) w := rfl

/-- Chemnitz–Engel `O(σ²)` diffusion operator `M₆ H(r, w)`. -/
def ceM6 (H : ℝ → ℝ → ℝ) (r w : ℝ) : ℝ :=
  (1 / (2 * r)) * deriv (fun r' ↦ H r' w) r + (17 * w / (9 * r ^ 2)) * deriv (H r) w +
    (1 / 2) * deriv (deriv (fun r' ↦ H r' w)) r -
    (4 * w / (3 * r)) * deriv (fun r' ↦ deriv (H r') w) r +
    (17 * w ^ 2 / (9 * r ^ 2)) * deriv (deriv (H r)) w

/-- Definitional expansion of `ceM6`. -/
theorem ceM6_def (H : ℝ → ℝ → ℝ) (r w : ℝ) :
    ceM6 H r w = (1 / (2 * r)) * deriv (fun r' ↦ H r' w) r +
      (17 * w / (9 * r ^ 2)) * deriv (H r) w + (1 / 2) * deriv (deriv (fun r' ↦ H r' w)) r -
      (4 * w / (3 * r)) * deriv (fun r' ↦ deriv (H r') w) r +
      (17 * w ^ 2 / (9 * r ^ 2)) * deriv (deriv (H r)) w := rfl

@[simp, grind =]
theorem ceM6_apply (H : ℝ → ℝ → ℝ) (r w : ℝ) :
    ceM6 H r w = (1 / (2 * r)) * deriv (fun r' ↦ H r' w) r +
      (17 * w / (9 * r ^ 2)) * deriv (H r) w + (1 / 2) * deriv (deriv (fun r' ↦ H r' w)) r -
      (4 * w / (3 * r)) * deriv (fun r' ↦ deriv (H r') w) r +
      (17 * w ^ 2 / (9 * r ^ 2)) * deriv (deriv (H r)) w := rfl

/-- Chemnitz–Engel high-order angular operator
`M₇ H(r, w) = (1 / (2 r^{14/3})) ∂²_w H(r, w)`. -/
def ceM7 (H : ℝ → ℝ → ℝ) (r w : ℝ) : ℝ :=
  (1 / (2 * r ^ ((14 : ℝ) / 3))) * deriv (deriv (H r)) w

/-- Definitional expansion of `ceM7`. -/
theorem ceM7_def (H : ℝ → ℝ → ℝ) (r w : ℝ) :
    ceM7 H r w = (1 / (2 * r ^ ((14 : ℝ) / 3))) * deriv (deriv (H r)) w := rfl

@[simp, grind =]
theorem ceM7_apply (H : ℝ → ℝ → ℝ) (r w : ℝ) :
    ceM7 H r w = (1 / (2 * r ^ ((14 : ℝ) / 3))) * deriv (deriv (H r)) w := rfl

/-- Five-piece Chemnitz–Engel decomposition of the rescaled generator `shearM` around
`r₀ = √(μ / a)` with `ζ = b² σ² / (2 a μ²)` (`0 < μ`, `0 < a`, `0 < b`, `0 < σ`, `0 < r`). -/
theorem shearM_eq_ce_decomp {μ a b σ r : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) (hr : 0 < r)
    (H : ℝ → ℝ → ℝ) (w : ℝ) :
    let r₀ := Real.sqrt (μ / a)
    let ζ := b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)
    shearM μ a b σ H r w =
      2 * μ * imkellerM3 ζ (H r) w +
        (2 * b * σ) ^ ((2 : ℝ) / 3) * (r ^ ((2 : ℝ) / 3) - r₀ ^ ((2 : ℝ) / 3)) * ceM4 H r w +
        a * (r ^ 2 - r₀ ^ 2) * ceM5 H r w + σ ^ 2 * ceM6 H r w +
        (σ ^ 4 / (2 * b * σ) ^ ((2 : ℝ) / 3)) * ceM7 H r w := by
  dsimp only
  set r₀ := Real.sqrt (μ / a)
  set ζ := b ^ 2 * σ ^ 2 / (2 * a * μ ^ 2)
  have hr₀_sq : a * r₀ ^ 2 = μ := by
    dsimp [r₀]; rw [Real.sq_sqrt (div_nonneg hμ.le ha.le), mul_div_cancel₀ μ ha.ne']
  have hζ_eq := two_mul_mu_mul_zeta_rpow_third hμ ha hb hσ
  have hm_pos : (2 * b * σ * r) ^ ((2 : ℝ) / 3) =
      (2 * b * σ) ^ ((2 : ℝ) / 3) * r ^ ((2 : ℝ) / 3) := Real.mul_rpow (by positivity) hr.le
  have hm_neg : (2 * b * σ * r) ^ (-(2 : ℝ) / 3) * (σ ^ 4 / (2 * r ^ 4)) =
      (σ ^ 4 / (2 * b * σ) ^ ((2 : ℝ) / 3)) * (1 / (2 * r ^ ((14 : ℝ) / 3))) := by
    rw [Real.mul_rpow (by positivity) hr.le, show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring,
      Real.rpow_neg (by positivity)]
    have hr14 : r ^ (-((2 : ℝ) / 3)) / r ^ 4 = (r ^ ((14 : ℝ) / 3))⁻¹ := by
      have hp : r ^ (-((2 : ℝ) / 3)) * r ^ ((14 : ℝ) / 3) = r ^ 4 := by
        rw [← Real.rpow_add hr, show -((2 : ℝ) / 3) + 14 / 3 = (4 : ℕ) by norm_num,
          Real.rpow_natCast]
      have h14_ne : r ^ ((14 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      have h4_ne : r ^ 4 ≠ 0 := pow_ne_zero 4 hr.ne'
      field_simp [h14_ne, h4_ne]; linarith
    calc ((2 * b * σ) ^ ((2 : ℝ) / 3))⁻¹ * r ^ (-((2 : ℝ) / 3)) * (σ ^ 4 / (2 * r ^ 4))
        = (σ ^ 4 / (2 * b * σ) ^ ((2 : ℝ) / 3)) * ((r ^ (-((2 : ℝ) / 3)) / r ^ 4) / 2) := by ring
      _ = (σ ^ 4 / (2 * b * σ) ^ ((2 : ℝ) / 3)) * (1 / (2 * r ^ ((14 : ℝ) / 3))) := by
          rw [hr14]; ring
  rw [shearM_apply, imkellerM3_apply, ceM4_eq_shearM0, shearM0_apply, shearM1_apply,
    shearM2_apply, ceM5_apply, ceM6_apply, ceM7_apply, hm_pos,
    show (2 * b * σ * r) ^ (-(2 : ℝ) / 3) * (σ ^ 4 / (2 * r ^ 4) * deriv (deriv (H r)) w) =
      (σ ^ 4 / (2 * b * σ) ^ ((2 : ℝ) / 3)) *
        (1 / (2 * r ^ ((14 : ℝ) / 3)) * deriv (deriv (H r)) w) by
      linear_combination deriv (deriv (H r)) w * hm_neg]
  linear_combination
    -((1 + w ^ 3) * deriv (H r) w + (w ^ 4 / 2) * deriv (deriv (H r)) w) * hζ_eq +
      (-r * deriv (fun r' ↦ H r' w) r + (10 * w / 3) * deriv (H r) w) * hr₀_sq

/-- Scalar homogeneity `shearM0 (fun w' ↦ c * G w') w = c * shearM0 G w`. -/
theorem shearM0_const_mul (c : ℝ) (G : ℝ → ℝ) (w : ℝ) :
    shearM0 (fun w' ↦ c * G w') w = c * shearM0 G w := by
  simp only [shearM0_apply, deriv_const_mul_field', deriv_const_mul_field]; ring

/-- Scalar homogeneity `imkellerM3 ζ (fun w' ↦ c * G w') w = c * imkellerM3 ζ G w`. -/
theorem imkellerM3_const_mul (ζ c : ℝ) (G : ℝ → ℝ) (w : ℝ) :
    imkellerM3 ζ (fun w' ↦ c * G w') w = c * imkellerM3 ζ G w := by
  rw [imkellerM3_apply, imkellerM3_apply, shearM0_const_mul, deriv_const_mul_field]; ring

private lemma cutoff_derivs_zero_of_notMem {h : ℝ → ℝ} {κ₁ κ₂ r : ℝ}
    (hsupp : tsupport h ⊆ Set.Icc κ₁ κ₂) (hr : r ∉ Set.Icc κ₁ κ₂) :
    h r = 0 ∧ deriv h r = 0 ∧ deriv (deriv h) r = 0 := by
  have hr_compl : r ∈ (tsupport h)ᶜ := fun hm ↦ hr (hsupp hm)
  have hev0 : h =ᶠ[𝓝 r] 0 := by
    filter_upwards [isClosed_tsupport h |>.isOpen_compl.mem_nhds hr_compl] with s hs
      using image_eq_zero_of_notMem_tsupport hs
  have hd1 : deriv h =ᶠ[𝓝 r] 0 := by simpa [deriv_const'] using hev0.deriv
  exact ⟨image_eq_zero_of_notMem_tsupport hr_compl, by simpa using hd1.self_of_nhds,
    by rw [hd1.deriv_eq]; simp⟩

private lemma cont_cutoff_derivs {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) :
    Continuous h ∧ Continuous (deriv h) ∧ Continuous (deriv (deriv h)) := by
  have hd1 : ContDiff ℝ 1 (deriv h) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ∞ω) + 1) h from hh)).2.2
  exact ⟨hh.continuous, hh.continuous_deriv (by norm_num), hd1.continuous_deriv le_rfl⟩

private lemma adjoint_w_factor_bounds {G : ℝ → ℝ} {C w : ℝ}
    (hG : |G w| ≤ C ∧ |(1 + w ^ 2) * deriv G w| ≤ C ∧ |(1 + w ^ 2) * deriv (deriv G) w| ≤ C) :
    0 ≤ C ∧ |G w| ≤ C ∧ |w * deriv G w| ≤ C ∧ |deriv (deriv G) w| ≤ C ∧
      |w ^ 2 * deriv (deriv G) w| ≤ C := by
  obtain ⟨h0, h1, h2⟩ := hG
  have hC : 0 ≤ C := (abs_nonneg _).trans h0
  have hw_pos : 0 < 1 + w ^ 2 := by positivity
  rw [abs_mul, abs_of_pos hw_pos] at h1 h2
  have hwd1 : |w * deriv G w| ≤ C := by
    rw [abs_mul]
    have h2w : 2 * |w| ≤ 1 + w ^ 2 := by nlinarith [sq_nonneg (|w| - 1), sq_abs w]
    nlinarith [mul_le_mul_of_nonneg_right h2w (abs_nonneg (deriv G w)),
      abs_nonneg (|w| * |deriv G w|)]
  have hw2d2 : |w ^ 2 * deriv (deriv G) w| ≤ C := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg w)]
    linarith [mul_le_mul_of_nonneg_right (by linarith : w ^ 2 ≤ 1 + w ^ 2)
      (abs_nonneg (deriv (deriv G) w))]
  exact ⟨hC, h0, hwd1, by nlinarith [abs_nonneg (deriv (deriv G) w)], hw2d2⟩

private lemma product_partials_eq (h G : ℝ → ℝ) (r w : ℝ) :
    deriv (fun r' ↦ h r' * G w) r = deriv h r * G w ∧
    deriv (deriv (fun r' ↦ h r' * G w)) r = deriv (deriv h) r * G w ∧
    deriv (fun w' ↦ h r * G w') w = h r * deriv G w ∧
    deriv (deriv (fun w' ↦ h r * G w')) w = h r * deriv (deriv G) w ∧
    deriv (fun r' ↦ deriv (fun w' ↦ h r' * G w') w) r = deriv h r * deriv G w :=
  ⟨deriv_mul_const_field _, by rw [deriv_mul_const_field', deriv_mul_const_field],
    deriv_const_mul_field _, by rw [deriv_const_mul_field', deriv_const_mul_field],
    by simp only [deriv_const_mul_field, deriv_mul_const_field]⟩

/-- Uniform bound on `|shearM1 μ a σ (h ⊗ G) r w|` and
`|r^{-2/3} shearM2 σ (h ⊗ G) r w|` for a `C²` radial cutoff `h` supported in `[κ₁, κ₂] ⊂ (0, ∞)`
and a projective profile `G` with bounded `|G|`, `|(1 + w²) G'|`, `|(1 + w²) G''|`. -/
theorem exists_bound_shearM1_shearM2_cutoff_mul {h : ℝ → ℝ} {κ₁ : ℝ} (κ₂ M_P : ℝ)
    (hh : ContDiff ℝ 2 h) (hsupp : tsupport h ⊆ Set.Icc κ₁ κ₂) (hκ₁ : 0 < κ₁)
    {G : ℝ → ℝ} {C : ℝ}
    (hG : ∀ w : ℝ, |G w| ≤ C ∧ |(1 + w ^ 2) * deriv G w| ≤ C ∧
      |(1 + w ^ 2) * deriv (deriv G) w| ≤ C) :
    ∃ B ≥ 0, ∀ (μ a σ : ℝ), |μ| ≤ M_P → |a| ≤ M_P → 0 < σ → σ ≤ M_P →
      ∀ r > 0, ∀ w : ℝ,
        |shearM1 μ a σ (fun r' w' ↦ h r' * G w') r w| ≤ B ∧
        |r ^ (-(2 : ℝ) / 3) * shearM2 σ (fun r' w' ↦ h r' * G w') r w| ≤ B := by
  obtain ⟨hc0, hc1, hc2⟩ := cont_cutoff_derivs hh
  obtain ⟨hC_nn, _, _, _, _⟩ := adjoint_w_factor_bounds (hG 0)
  set P := max 0 M_P
  set K_box : Set (ℝ × ℝ × ℝ × ℝ) :=
    Set.Icc (-P) P ×ˢ Set.Icc (-P) P ×ˢ Set.Icc 0 P ×ˢ Set.Icc κ₁ κ₂
  have hK_comp : IsCompact K_box :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  set F_env : ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦
    let μ := q.1; let a := q.2.1; let σ := q.2.2.1; let r := q.2.2.2
    |(μ * r - a * r ^ 3 + σ ^ 2 / (2 * r)) * deriv h r| +
      |(-(4 * μ) / 3 + 10 * a * r ^ 2 / 3 + 17 * σ ^ 2 / (9 * r ^ 2)) * h r| +
      |(σ ^ 2 / 2) * deriv (deriv h) r| + |(4 * σ ^ 2 / (3 * r)) * deriv h r| +
      |(17 * σ ^ 2 / (9 * r ^ 2)) * h r| + |(σ ^ 4 / (2 * r ^ ((14 : ℝ) / 3))) * h r|
  have hF_cont : ContinuousOn F_env K_box := by
    have hr_pos_on : ∀ q ∈ K_box, 0 < q.2.2.2 := fun q hq ↦ lt_of_lt_of_le hκ₁ hq.2.2.2.1
    have h2r : ∀ q ∈ K_box, 2 * q.2.2.2 ≠ 0 := fun q hq ↦ by linarith [hr_pos_on q hq]
    have h3r : ∀ q ∈ K_box, 3 * q.2.2.2 ≠ 0 := fun q hq ↦ by linarith [hr_pos_on q hq]
    have h9r2 : ∀ q ∈ K_box, 9 * q.2.2.2 ^ 2 ≠ 0 := fun q hq ↦ by
      have := hr_pos_on q hq; positivity
    have h14r : ∀ q ∈ K_box, 2 * q.2.2.2 ^ ((14 : ℝ) / 3) ≠ 0 := fun q hq ↦ by
      have := hr_pos_on q hq; positivity
    have hcrpow : Continuous (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2 ^ ((14 : ℝ) / 3)) :=
      (Real.continuous_rpow_const (by norm_num)).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))
    dsimp only [F_env]
    fun_prop (disch := assumption)
  obtain ⟨MF₀, hMF₀⟩ := hK_comp.exists_bound_of_continuousOn hF_cont
  set B := max 0 MF₀ * C
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨B, hB_nn, fun μ a σ hμ ha hσ_pos hσ_le r hr_pos w ↦ ?_⟩
  obtain ⟨hp_r, hp_rr, hp_w, hp_ww, hp_rw⟩ := product_partials_eq h G r w
  by_cases hr_mem : r ∈ Set.Icc κ₁ κ₂
  · obtain ⟨_, hg0, hgw1, hg2, hgw2⟩ := adjoint_w_factor_bounds (hG w)
    have hq_mem : (μ, a, σ, r) ∈ K_box :=
      ⟨abs_le.mp (hμ.trans (le_max_right 0 M_P)), abs_le.mp (ha.trans (le_max_right 0 M_P)),
        ⟨hσ_pos.le, hσ_le.trans (le_max_right 0 M_P)⟩, hr_mem⟩
    have hF_le : F_env (μ, a, σ, r) ≤ max 0 MF₀ := by
      have hm := Real.norm_eq_abs _ ▸ hMF₀ (μ, a, σ, r) hq_mem
      exact (le_abs_self _).trans (hm.trans (le_max_right 0 MF₀))
    set A₁ := |(μ * r - a * r ^ 3 + σ ^ 2 / (2 * r)) * deriv h r|
    set A₂ := |(-(4 * μ) / 3 + 10 * a * r ^ 2 / 3 + 17 * σ ^ 2 / (9 * r ^ 2)) * h r|
    set A₃ := |(σ ^ 2 / 2) * deriv (deriv h) r|
    set A₄ := |(4 * σ ^ 2 / (3 * r)) * deriv h r|
    set A₅ := |(17 * σ ^ 2 / (9 * r ^ 2)) * h r|
    set A₆ := |(σ ^ 4 / (2 * r ^ ((14 : ℝ) / 3))) * h r|
    refine ⟨?_, ?_⟩
    · rw [shearM1_apply, hp_r, hp_rr, hp_w, hp_ww, hp_rw]
      have h1 : |(μ * r - a * r ^ 3 + σ ^ 2 / (2 * r)) * (deriv h r * G w)| ≤ A₁ * C := by
        rw [← mul_assoc, abs_mul]; exact mul_le_mul_of_nonneg_left hg0 (abs_nonneg _)
      have h2 : |(-(4 * μ) / 3 + 10 * a * r ^ 2 / 3 + 17 * σ ^ 2 / (9 * r ^ 2)) * w *
            (h r * deriv G w)| ≤ A₂ * C := by
        rw [show (-(4 * μ) / 3 + 10 * a * r ^ 2 / 3 + 17 * σ ^ 2 / (9 * r ^ 2)) * w *
            (h r * deriv G w) =
            ((-(4 * μ) / 3 + 10 * a * r ^ 2 / 3 + 17 * σ ^ 2 / (9 * r ^ 2)) * h r) *
              (w * deriv G w) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_left hgw1 (abs_nonneg _)
      have h3 : |(σ ^ 2 / 2) * (deriv (deriv h) r * G w)| ≤ A₃ * C := by
        rw [← mul_assoc, abs_mul]; exact mul_le_mul_of_nonneg_left hg0 (abs_nonneg _)
      have h4 : |(4 * σ ^ 2 * w / (3 * r)) * (deriv h r * deriv G w)| ≤ A₄ * C := by
        rw [show (4 * σ ^ 2 * w / (3 * r)) * (deriv h r * deriv G w) =
            ((4 * σ ^ 2 / (3 * r)) * deriv h r) * (w * deriv G w) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_left hgw1 (abs_nonneg _)
      have h5 : |(17 * σ ^ 2 * w ^ 2 / (9 * r ^ 2)) * (h r * deriv (deriv G) w)| ≤ A₅ * C := by
        rw [show (17 * σ ^ 2 * w ^ 2 / (9 * r ^ 2)) * (h r * deriv (deriv G) w) =
            ((17 * σ ^ 2 / (9 * r ^ 2)) * h r) * (w ^ 2 * deriv (deriv G) w) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_left hgw2 (abs_nonneg _)
      set T₁ := (μ * r - a * r ^ 3 + σ ^ 2 / (2 * r)) * (deriv h r * G w)
      set T₂ := (-(4 * μ) / 3 + 10 * a * r ^ 2 / 3 + 17 * σ ^ 2 / (9 * r ^ 2)) * w *
        (h r * deriv G w)
      set T₃ := (σ ^ 2 / 2) * (deriv (deriv h) r * G w)
      set T₄ := (4 * σ ^ 2 * w / (3 * r)) * (deriv h r * deriv G w)
      set T₅ := (17 * σ ^ 2 * w ^ 2 / (9 * r ^ 2)) * (h r * deriv (deriv G) w)
      have hsum : |T₁ + T₂ + T₃ - T₄ + T₅| ≤ |T₁| + |T₂| + |T₃| + |T₄| + |T₅| := by
        linarith [abs_add_le (T₁ + T₂ + T₃ - T₄) T₅, abs_sub (T₁ + T₂ + T₃) T₄,
          abs_add_le (T₁ + T₂) T₃, abs_add_le T₁ T₂]
      have hA6 : 0 ≤ A₆ := abs_nonneg _
      have hFC : (A₁ + A₂ + A₃ + A₄ + A₅) * C ≤ B :=
        mul_le_mul_of_nonneg_right (by dsimp [F_env] at hF_le; linarith) hC_nn
      linarith
    · rw [shearM2_apply, hp_ww]
      have hrp : r ^ (-(2 : ℝ) / 3) * (σ ^ 4 / (2 * r ^ 4) * (h r * deriv (deriv G) w)) =
          ((σ ^ 4 / (2 * r ^ ((14 : ℝ) / 3))) * h r) * deriv (deriv G) w := by
        have hr14 : r ^ (-(2 : ℝ) / 3) / r ^ 4 = (r ^ ((14 : ℝ) / 3))⁻¹ := by
          have hp : r ^ (-(2 : ℝ) / 3) * r ^ ((14 : ℝ) / 3) = r ^ 4 := by
            rw [← Real.rpow_add hr_pos, show -(2 : ℝ) / 3 + 14 / 3 = (4 : ℕ) by norm_num,
              Real.rpow_natCast]
          have h14_ne : r ^ ((14 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
          have h4_ne : r ^ 4 ≠ 0 := pow_ne_zero 4 hr_pos.ne'
          field_simp [h14_ne, h4_ne]; linarith
        calc r ^ (-(2 : ℝ) / 3) * (σ ^ 4 / (2 * r ^ 4) * (h r * deriv (deriv G) w))
            = (r ^ (-(2 : ℝ) / 3) / r ^ 4) * (σ ^ 4 / 2 * h r * deriv (deriv G) w) := by ring
          _ = ((σ ^ 4 / (2 * r ^ ((14 : ℝ) / 3))) * h r) * deriv (deriv G) w := by
              rw [hr14]; ring
      rw [hrp, abs_mul]
      have h6 : A₆ * |deriv (deriv G) w| ≤ A₆ * C := mul_le_mul_of_nonneg_left hg2 (abs_nonneg _)
      have hA_nn : 0 ≤ A₁ + A₂ + A₃ + A₄ + A₅ := by positivity
      have hFC : A₆ * C ≤ B :=
        mul_le_mul_of_nonneg_right (by dsimp [F_env] at hF_le; linarith) hC_nn
      linarith
  · obtain ⟨hz0, hz1, hz2⟩ := cutoff_derivs_zero_of_notMem hsupp hr_mem
    rw [shearM1_apply, shearM2_apply, hp_r, hp_rr, hp_w, hp_ww, hp_rw, hz0, hz1, hz2]
    simp [hB_nn]

/-- Uniform bound on `|ceM4|`, `|ceM5|`, `|ceM6|`, `|ceM7|` applied to `h(r) G_ζ(w)` over any
compact parameter set `D₁ ⊆ (0, ∞)` when `h` is a `C²` cutoff supported in `[κ₁, κ₂] ⊂ (0, ∞)`
and `(G_ζ)_{ζ ∈ D₁}` solves `imkellerM3 ζ (G ζ) w = imkellerPhi ζ w - imkellerPsi ζ` with
uniform projective derivative bounds. -/
theorem exists_bound_ceM_cutoff_mul {h : ℝ → ℝ} {κ₁ : ℝ} (κ₂ : ℝ)
    (hh : ContDiff ℝ 2 h) (hsupp : tsupport h ⊆ Set.Icc κ₁ κ₂) (hκ₁ : 0 < κ₁)
    {D₁ : Set ℝ} (hD₁_comp : IsCompact D₁) (hD₁_pos : D₁ ⊆ Set.Ioi 0)
    {G : ℝ → ℝ → ℝ} {C : ℝ}
    (hode : ∀ ζ ∈ D₁, ∀ w : ℝ, imkellerM3 ζ (G ζ) w = imkellerPhi ζ w - imkellerPsi ζ)
    (hG : ∀ ζ ∈ D₁, ∀ w : ℝ, |G ζ w| ≤ C ∧ |(1 + w ^ 2) * deriv (G ζ) w| ≤ C ∧
      |(1 + w ^ 2) * deriv (deriv (G ζ)) w| ≤ C) :
    ∃ K ≥ 0, ∀ ζ ∈ D₁, ∀ r > 0, ∀ w : ℝ,
      |ceM4 (fun r' w' ↦ h r' * G ζ w') r w| ≤ K ∧
      |ceM5 (fun r' w' ↦ h r' * G ζ w') r w| ≤ K ∧
      |ceM6 (fun r' w' ↦ h r' * G ζ w') r w| ≤ K ∧
      |ceM7 (fun r' w' ↦ h r' * G ζ w') r w| ≤ K := by
  obtain ⟨hc0, hc1, hc2⟩ := cont_cutoff_derivs hh
  have hζ_cont : ContinuousOn (fun ζ : ℝ ↦ ζ ^ (-(1 : ℝ) / 3)) D₁ := fun ζ hζ ↦
    (Real.continuousAt_rpow_const ζ (-(1 : ℝ) / 3) (Or.inl (hD₁_pos hζ).ne')).continuousWithinAt
  obtain ⟨Mζ₀, hMζ₀⟩ := hD₁_comp.exists_bound_of_continuousOn hζ_cont
  set f_env : ℝ → ℝ := fun r ↦
    |h r| + |r * deriv h r| + |(10 / 3) * h r| + |(1 / (2 * r)) * deriv h r| +
      |(17 / (9 * r ^ 2)) * h r| + |(1 / 2) * deriv (deriv h) r| +
      |(4 / (3 * r)) * deriv h r| + |(17 / (9 * r ^ 2)) * h r| +
      |(1 / (2 * r ^ ((14 : ℝ) / 3))) * h r|
  have hf_cont : ContinuousOn f_env (Set.Icc κ₁ κ₂) := by
    have hr_pos_on : ∀ r ∈ Set.Icc κ₁ κ₂, 0 < r := fun r hr ↦ lt_of_lt_of_le hκ₁ hr.1
    have h2r : ∀ r ∈ Set.Icc κ₁ κ₂, 2 * r ≠ 0 := fun r hr ↦ by linarith [hr_pos_on r hr]
    have h3r : ∀ r ∈ Set.Icc κ₁ κ₂, 3 * r ≠ 0 := fun r hr ↦ by linarith [hr_pos_on r hr]
    have h9r2 : ∀ r ∈ Set.Icc κ₁ κ₂, 9 * r ^ 2 ≠ 0 := fun r hr ↦ by
      have := hr_pos_on r hr; positivity
    have h14r : ∀ r ∈ Set.Icc κ₁ κ₂, 2 * r ^ ((14 : ℝ) / 3) ≠ 0 := fun r hr ↦ by
      have := hr_pos_on r hr; positivity
    have hcrpow : Continuous (fun r : ℝ ↦ r ^ ((14 : ℝ) / 3)) :=
      Real.continuous_rpow_const (by norm_num)
    dsimp only [f_env]
    fun_prop (disch := assumption)
  obtain ⟨Mr₀, hMr₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  set Mr := max 0 Mr₀
  set Mζ := max 0 Mζ₀
  set C₀ := max 0 C
  have hMr_nn : 0 ≤ Mr := le_max_left _ _
  have hMζ_nn : 0 ≤ Mζ := le_max_left _ _
  have hC₀_nn : 0 ≤ C₀ := le_max_left _ _
  set K : ℝ := Mr * (1 + C₀ + Mζ * (1 + C₀))
  have hK_nn : 0 ≤ K := by positivity
  refine ⟨K, hK_nn, fun ζ hζ_mem r hr_pos w ↦ ?_⟩
  obtain ⟨hp_r, hp_rr, hp_w, hp_ww, hp_rw⟩ := product_partials_eq h (G ζ) r w
  by_cases hr_mem : r ∈ Set.Icc κ₁ κ₂
  · have hζ_pos : 0 < ζ := hD₁_pos hζ_mem
    have hf_le : f_env r ≤ Mr :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMr₀ r hr_mem).trans (le_max_right 0 Mr₀))
    have hG_C₀ : |G ζ w| ≤ C₀ ∧ |(1 + w ^ 2) * deriv (G ζ) w| ≤ C₀ ∧
        |(1 + w ^ 2) * deriv (deriv (G ζ)) w| ≤ C₀ := by
      obtain ⟨b0, b1, b2⟩ := hG ζ hζ_mem w
      exact ⟨b0.trans (le_max_right 0 C), b1.trans (le_max_right 0 C),
        b2.trans (le_max_right 0 C)⟩
    obtain ⟨_, hg0, hgw1, hg2, hgw2⟩ := adjoint_w_factor_bounds hG_C₀
    have hg_zero : |deriv (G ζ) 0| ≤ C₀ := by
      have b1 := (hG ζ hζ_mem 0).2.1
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_mul] at b1
      exact b1.trans (le_max_right 0 C)
    have hC₀_le_K : Mr * C₀ ≤ K := by
      have h1 : 0 ≤ Mζ * (1 + C₀) := mul_nonneg hMζ_nn (by linarith)
      exact mul_le_mul_of_nonneg_left (by linarith) hMr_nn
    set B₀ := |h r|; set B₁ := |r * deriv h r|; set B₂ := |(10 / 3) * h r|
    set B₃ := |(1 / (2 * r)) * deriv h r|; set B₄ := |(17 / (9 * r ^ 2)) * h r|
    set B₅ := |(1 / 2) * deriv (deriv h) r|; set B₆ := |(4 / (3 * r)) * deriv h r|
    set B₇ := |(1 / (2 * r ^ ((14 : ℝ) / 3))) * h r|
    have hB_sum : B₀ + B₁ + B₂ + B₃ + B₄ + B₅ + B₆ + B₄ + B₇ ≤ Mr := hf_le
    have hb_ceM4 : |ceM4 (fun r' w' ↦ h r' * G ζ w') r w| ≤ K := by
      rw [ceM4_eq_shearM0, shearM0_const_mul]
      have hode0 := hode ζ hζ_mem 0
      simp only [imkellerM3_apply, shearM0_apply, zero_pow (by norm_num : 3 ≠ 0),
        zero_pow (by norm_num : 4 ≠ 0), add_zero, zero_div, zero_mul, one_mul,
        imkellerPhi_zero] at hode0
      have hodew := hode ζ hζ_mem w
      rw [imkellerM3_apply, imkellerPhi_apply] at hodew
      have h13 : ζ ^ ((1 : ℝ) / 3) * ζ ^ (-(1 : ℝ) / 3) = 1 := by
        rw [← Real.rpow_add hζ_pos]; norm_num
      have hM0_eq : shearM0 (G ζ) w = shearPhi w + deriv (G ζ) 0 +
          ζ ^ (-(1 : ℝ) / 3) * (1 - 1 / (1 + w ^ 2) - w * deriv (G ζ) w) := by
        apply mul_left_cancel₀ (Real.rpow_pos_of_pos hζ_pos ((1 : ℝ) / 3)).ne'
        linear_combination hodew - hode0 -
          (1 - 1 / (1 + w ^ 2) - w * deriv (G ζ) w) * h13
      have hζ_le : ζ ^ (-(1 : ℝ) / 3) ≤ Mζ := by
        have hm := Real.norm_eq_abs _ ▸ hMζ₀ ζ hζ_mem
        rw [abs_of_pos (Real.rpow_pos_of_pos hζ_pos _)] at hm
        exact hm.trans (le_max_right 0 Mζ₀)
      have h1w : |1 - 1 / (1 + w ^ 2)| ≤ 1 := by
        rw [show 1 - 1 / (1 + w ^ 2) = w ^ 2 / (1 + w ^ 2) by
          have hd : 1 + w ^ 2 ≠ 0 := by positivity
          field_simp [hd]; ring, abs_of_nonneg (by positivity)]
        exact (div_le_one (by positivity)).mpr (by linarith)
      have hM0_bd : |shearM0 (G ζ) w| ≤ 1 + C₀ + Mζ * (1 + C₀) := by
        rw [hM0_eq]
        have s1 := abs_add_le (shearPhi w + deriv (G ζ) 0)
          (ζ ^ (-(1 : ℝ) / 3) * (1 - 1 / (1 + w ^ 2) - w * deriv (G ζ) w))
        have s2 := abs_add_le (shearPhi w) (deriv (G ζ) 0)
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hζ_pos _)] at s1
        have sm := mul_le_mul hζ_le ((abs_sub _ _).trans (add_le_add h1w hgw1))
          (abs_nonneg _) hMζ_nn
        linarith [abs_shearPhi_le_one w]
      have hB0_le : B₀ ≤ Mr := by
        have : 0 ≤ B₁ + B₂ + B₃ + B₄ + B₅ + B₆ + B₄ + B₇ := by positivity
        linarith
      rw [abs_mul]
      exact mul_le_mul hB0_le hM0_bd (abs_nonneg _) hMr_nn
    have hb_ceM5 : |ceM5 (fun r' w' ↦ h r' * G ζ w') r w| ≤ K := by
      rw [ceM5_apply, hp_r, hp_w]
      have t1 : |-r * (deriv h r * G ζ w)| ≤ B₁ * C₀ := by
        rw [show -r * (deriv h r * G ζ w) = -(r * deriv h r) * G ζ w by ring, abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left hg0 (abs_nonneg _)
      have t2 : |(10 * w / 3) * (h r * deriv (G ζ) w)| ≤ B₂ * C₀ := by
        rw [show (10 * w / 3) * (h r * deriv (G ζ) w) = ((10 / 3) * h r) * (w * deriv (G ζ) w)
          by ring, abs_mul]
        exact mul_le_mul_of_nonneg_left hgw1 (abs_nonneg _)
      have h12 : B₁ + B₂ ≤ Mr := by
        have : 0 ≤ B₀ + B₃ + B₄ + B₅ + B₆ + B₄ + B₇ := by positivity
        linarith
      have hmul : B₁ * C₀ + B₂ * C₀ ≤ Mr * C₀ := by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right h12 hC₀_nn
      exact ((abs_add_le _ _).trans (add_le_add t1 t2)).trans (hmul.trans hC₀_le_K)
    have hb_ceM6 : |ceM6 (fun r' w' ↦ h r' * G ζ w') r w| ≤ K := by
      rw [ceM6_apply, hp_r, hp_rr, hp_w, hp_ww, hp_rw]
      have t1 : |(1 / (2 * r)) * (deriv h r * G ζ w)| ≤ B₃ * C₀ := by
        rw [← mul_assoc, abs_mul]; exact mul_le_mul_of_nonneg_left hg0 (abs_nonneg _)
      have t2 : |(17 * w / (9 * r ^ 2)) * (h r * deriv (G ζ) w)| ≤ B₄ * C₀ := by
        rw [show (17 * w / (9 * r ^ 2)) * (h r * deriv (G ζ) w) =
            ((17 / (9 * r ^ 2)) * h r) * (w * deriv (G ζ) w) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_left hgw1 (abs_nonneg _)
      have t3 : |(1 / 2) * (deriv (deriv h) r * G ζ w)| ≤ B₅ * C₀ := by
        rw [← mul_assoc, abs_mul]; exact mul_le_mul_of_nonneg_left hg0 (abs_nonneg _)
      have t4 : |(4 * w / (3 * r)) * (deriv h r * deriv (G ζ) w)| ≤ B₆ * C₀ := by
        rw [show (4 * w / (3 * r)) * (deriv h r * deriv (G ζ) w) =
            ((4 / (3 * r)) * deriv h r) * (w * deriv (G ζ) w) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_left hgw1 (abs_nonneg _)
      have t5 : |(17 * w ^ 2 / (9 * r ^ 2)) * (h r * deriv (deriv (G ζ)) w)| ≤ B₄ * C₀ := by
        rw [show (17 * w ^ 2 / (9 * r ^ 2)) * (h r * deriv (deriv (G ζ)) w) =
            ((17 / (9 * r ^ 2)) * h r) * (w ^ 2 * deriv (deriv (G ζ)) w) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_left hgw2 (abs_nonneg _)
      set U₁ := (1 / (2 * r)) * (deriv h r * G ζ w)
      set U₂ := (17 * w / (9 * r ^ 2)) * (h r * deriv (G ζ) w)
      set U₃ := (1 / 2) * (deriv (deriv h) r * G ζ w)
      set U₄ := (4 * w / (3 * r)) * (deriv h r * deriv (G ζ) w)
      set U₅ := (17 * w ^ 2 / (9 * r ^ 2)) * (h r * deriv (deriv (G ζ)) w)
      have hsum : |U₁ + U₂ + U₃ - U₄ + U₅| ≤ |U₁| + |U₂| + |U₃| + |U₄| + |U₅| := by
        linarith [abs_add_le (U₁ + U₂ + U₃ - U₄) U₅, abs_sub (U₁ + U₂ + U₃) U₄,
          abs_add_le (U₁ + U₂) U₃, abs_add_le U₁ U₂]
      have h36 : B₃ + B₄ + B₅ + B₆ + B₄ ≤ Mr := by
        have : 0 ≤ B₀ + B₁ + B₂ + B₇ := by positivity
        linarith
      have hmul : (B₃ + B₄ + B₅ + B₆ + B₄) * C₀ ≤ Mr * C₀ :=
        mul_le_mul_of_nonneg_right h36 hC₀_nn
      linarith
    have hb_ceM7 : |ceM7 (fun r' w' ↦ h r' * G ζ w') r w| ≤ K := by
      rw [ceM7_apply, hp_ww, ← mul_assoc, abs_mul]
      have h7 : B₇ ≤ Mr := by
        have : 0 ≤ B₀ + B₁ + B₂ + B₃ + B₄ + B₅ + B₆ + B₄ := by positivity
        linarith
      exact (mul_le_mul h7 hg2 (abs_nonneg _) hMr_nn).trans hC₀_le_K
    exact ⟨hb_ceM4, hb_ceM5, hb_ceM6, hb_ceM7⟩
  · obtain ⟨hz0, hz1, hz2⟩ := cutoff_derivs_zero_of_notMem hsupp hr_mem
    rw [ceM4_apply, ceM5_apply, ceM6_apply, ceM7_apply, hp_r, hp_rr, hp_w, hp_ww, hp_rw,
      hz0, hz1, hz2]
    simp [hK_nn]

end Papers.arxiv_2312_03962
