module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On the structure of
   entropy solutions to the Riemann problem for a degenerate nonlinear parabolic equation",
   arXiv:2301.13292, https://arxiv.org/abs/2301.13292, DOI:
   https://doi.org/10.1007/s10884-024-10361-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13292.RankineHugoniot

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Oleinik Entropy Jump Conditions and Geometric Chord Interpretation

Formalizes the remainder of Section 1 (`NonltDiff.tex:98-127`, Figure 1) of Panov
(arXiv:2301.13292) for the degenerate nonlinear parabolic equation
$$\partial_t u + v(u)\,\partial_x u - t\,\partial_x(a^2(u)\,\partial_x u) = 0$$
across a $C^1$ discontinuity curve $x = \gamma(t)$ inside $\Pi = \{(t, x) \mid t > 0\}$, under
standard Lean axioms. Note that `monotone_diffusionPotential` is proved and exported by
`Papers/arxiv_2301_13292/EntropySolution.lean` and reused directly here.

## Main declarations

- Diffusion potential constancy across jumps: `diffusionPotential_eq_sides_along_curve`.
- Entropy jump inequalities:
  `parabolicEntropy_jump_integral_ineq`, `entropy_jump_ineq_of_ne`, `entropy_jump_ineq_of_lt`,
  `entropy_jump_ineq_of_gt`, `entropy_jump_eq_zero_of_lt_min`, `entropy_jump_eq_zero_of_max_lt`,
  and `entropy_jump_ineq_of_isParabolicEntropySolution`.
- Oleinik jump conditions:
  `oleinik_of_isParabolicEntropySolution`, `oleinik_rev_of_isParabolicEntropySolution`,
  `oleinik_of_smooth`, and `oleinik_rev_of_smooth`.
- Diffusion flux derivative sign laws and Figure 1 chord-normal geometry (`NonltDiff.tex:120`):
  `deriv_diffFlux_sides_nonneg_of_lt`, `deriv_diffFlux_sides_nonpos_of_gt`,
  `chord_normal_orthogonal`, `oleinik_chord_le`, and `oleinik_rev_le_chord`.
- Concrete Burgers shock non-vacuity and selectivity witnesses:
  `burgers_shock_isParabolicEntropySolution`, `burgers_shock_oleinik_rev`,
  `burgers_shock_oleinik_ineq`, and `not_burgers_nonentropic_shock_isParabolicEntropySolution`.

## Source correspondence

- `NonltDiff.tex`:
  - L98--105, `\label{disc2}`: `parabolicEntropy_jump_integral_ineq`,
    `diffusionPotential_eq_sides_along_curve`, `entropy_jump_ineq_of_isParabolicEntropySolution`.
  - L106--110: `entropy_jump_eq_zero_of_lt_min`, `entropy_jump_eq_zero_of_max_lt`,
    `entropy_jump_ineq_of_lt`, `entropy_jump_ineq_of_gt`.
  - L111--119, `\label{Ol-}`: `oleinik_of_isParabolicEntropySolution`,
    `oleinik_rev_of_isParabolicEntropySolution`, `oleinik_of_smooth`, `oleinik_rev_of_smooth`.
  - L120, Figure 1 (`figure1.pdf`): `chord_normal_orthogonal`, `oleinik_chord_le`,
    `oleinik_rev_le_chord`, `deriv_diffFlux_sides_nonneg_of_lt`,
    `deriv_diffFlux_sides_nonpos_of_gt`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_13292

open Filter MeasureTheory TopologicalSpace
open scoped Distributions Topology

/-! ### Auxiliary Calculus and Diffusion Constancy Helpers -/

section Helpers

private lemma pde_affine_res_eq_zero {U V : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hVU : V ⊆ U)
    {g q B : ℝ × ℝ → ℝ} (hg_cd : ContDiffOn ℝ 1 g U) (hq_cd : ContDiffOn ℝ 1 q U)
    (hB_cd : ContDiffOn ℝ 2 B U) {S : Set (ℝ × ℝ)}
    (hpde : ∀ p ∈ U ∩ S,
      deriv (fun s ↦ g (s, p.2)) p.1 + deriv (fun y ↦ q (p.1, y)) p.2 -
        p.1 * deriv (fun y ↦ deriv (fun z ↦ B (p.1, z)) y) p.2 = 0)
    (c₁ c₂ c₃ s₀ : ℝ) :
    ∀ p ∈ V ∩ S,
      deriv (fun s ↦ s₀ * (g (s, p.2) - c₁)) p.1 +
        deriv (fun y ↦ s₀ * (q (p.1, y) - c₂)) p.2 -
        p.1 * deriv (fun y ↦ deriv (fun z ↦ s₀ * (B (p.1, z) - c₃)) y) p.2 = 0 := by
  intro p hp
  have hpU : p ∈ U := hVU hp.1
  have hg1 : DifferentiableAt ℝ (fun s ↦ g (s, p.2)) p.1 :=
    ((hg_cd.contDiffAt (hU_open.mem_nhds hpU)).differentiableAt one_ne_zero).comp p.1
      (differentiableAt_id.prodMk (differentiableAt_const p.2))
  have hq1 : DifferentiableAt ℝ (fun y ↦ q (p.1, y)) p.2 :=
    ((hq_cd.contDiffAt (hU_open.mem_nhds hpU)).differentiableAt one_ne_zero).comp p.2
      ((differentiableAt_const p.1).prodMk differentiableAt_id)
  have hB2 : ContDiffAt ℝ 2 (fun y ↦ B (p.1, y)) p.2 :=
    (hB_cd.contDiffAt (hU_open.mem_nhds hpU)).comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hBx_diff : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ B (p.1, z)) y) p.2 :=
    ((hB2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (1 : ℝ))
  have hdt : deriv (fun s ↦ s₀ * (g (s, p.2) - c₁)) p.1 = s₀ * deriv (fun s ↦ g (s, p.2)) p.1 :=
    ((hg1.hasDerivAt.sub_const c₁).const_mul s₀).deriv
  have hdx : deriv (fun y ↦ s₀ * (q (p.1, y) - c₂)) p.2 = s₀ * deriv (fun y ↦ q (p.1, y)) p.2 :=
    ((hq1.hasDerivAt.sub_const c₂).const_mul s₀).deriv
  have hev_Bx : (fun y ↦ deriv (fun z ↦ s₀ * (B (p.1, z) - c₃)) y) =ᶠ[𝓝 p.2]
      fun y ↦ s₀ * deriv (fun z ↦ B (p.1, z)) y := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hU_open.mem_nhds hpU)] with y hy
    have hBy : DifferentiableAt ℝ (fun z ↦ B (p.1, z)) y :=
      (((hB_cd.contDiffAt (hU_open.mem_nhds hy)).of_le (by norm_num)).differentiableAt
        one_ne_zero).comp y ((differentiableAt_const p.1).prodMk differentiableAt_id)
    exact ((hBy.hasDerivAt.sub_const c₃).const_mul s₀).deriv
  have hdxx : deriv (fun y ↦ deriv (fun z ↦ s₀ * (B (p.1, z) - c₃)) y) p.2 =
      s₀ * deriv (fun y ↦ deriv (fun z ↦ B (p.1, z)) y) p.2 := by
    rw [hev_Bx.deriv_eq, (hBx_diff.hasDerivAt.const_mul s₀).deriv, hBx_diff.hasDerivAt.deriv]
  rw [hdt, hdx, hdxx]
  have hpde0 := hpde p ⟨hpU, hp.2⟩
  linear_combination s₀ * hpde0

private lemma deriv_snd_const_mul_sub {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) {B : ℝ × ℝ → ℝ}
    (hB_cd : ContDiffOn ℝ 2 B U) {p : ℝ × ℝ} (hp : p ∈ U) (c s₀ : ℝ) :
    deriv (fun y ↦ s₀ * (B (p.1, y) - c)) p.2 = s₀ * deriv (fun y ↦ B (p.1, y)) p.2 := by
  have hB1 : DifferentiableAt ℝ (fun y ↦ B (p.1, y)) p.2 :=
    (((hB_cd.contDiffAt (hU_open.mem_nhds hp)).of_le (by norm_num)).differentiableAt
      one_ne_zero).comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)
  exact ((hB1.hasDerivAt.sub_const c).const_mul s₀).deriv

private lemma real_sign_eq_one_or_neg_one {x : ℝ} (hx : x ≠ 0) :
    Real.sign x = 1 ∨ Real.sign x = -1 := by
  rcases hx.lt_or_gt with hlt | hgt
  · exact Or.inr (Real.sign_of_neg hlt)
  · exact Or.inl (Real.sign_of_pos hgt)

private lemma mul_eq_abs_of_sign {x s₀ : ℝ} (hs : s₀ = 1 ∨ s₀ = -1)
    (hsign : Real.sign x = s₀) : s₀ * x = |x| := by
  rcases hs with rfl | rfl
  · have hpos : 0 < x := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hneg
      · simp at hsign
      · rw [Real.sign_of_neg hneg] at hsign; norm_num at hsign
    rw [one_mul, abs_of_pos hpos]
  · have hneg : x < 0 := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hpos
      · simp at hsign
      · rw [Real.sign_of_pos hpos] at hsign; norm_num at hsign
    rw [abs_of_neg hneg]; ring

/-- Constancy of the diffusion potential `A` across a discontinuity curve (`NonltDiff.tex:101`):
if $A_L$ and $A_R$ are continuous side extensions of $A(u)$ along $x = \gamma(t)$ and
$A_R(t_0, \gamma(t_0)) = A_L(t_0, \gamma(t_0))$ (from `\label{RG1}`), then monotonicity of $A$
forces $A(k) = A_L(t_0, \gamma(t_0)) = A_R(t_0, \gamma(t_0))$ for every $k$ between
$u_L(t_0, \gamma(t_0))$ and $u_R(t_0, \gamma(t_0))$. -/
theorem diffusionPotential_eq_sides_along_curve {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicWeakSolution v a u₀ u)
    (ha_loc : LocallyIntegrable (fun s ↦ a s ^ 2) volume)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    {uL phiL AL uR phiR AR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 1 uL U) (hphiL_cd : ContDiffOn ℝ 1 phiL U)
    (hAL_cd : ContDiffOn ℝ 2 AL U)
    (huR_cd : ContDiffOn ℝ 1 uR U) (hphiR_cd : ContDiffOn ℝ 1 phiR U)
    (hAR_cd : ContDiffOn ℝ 2 AR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hphiL_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hAL_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hphiR_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hAR_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ k : ℝ} (ht₀ : (t₀, γ t₀) ∈ U)
    (hk : k ∈ Set.uIcc (uL (t₀, γ t₀)) (uR (t₀, γ t₀))) :
    diffusionPotential a k = AL (t₀, γ t₀) ∧ diffusionPotential a k = AR (t₀, γ t₀) := by
  have hjump : AR (t₀, γ t₀) = AL (t₀, γ t₀) := sub_eq_zero.mp
    (diffFlux_jump_eq_zero_of_isParabolicWeakSolution hu hU_open hU_sub hγ huL_cd hphiL_cd hAL_cd
      huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq ht₀)
  obtain ⟨hAL_val, hAR_val⟩ := diffFlux_eq_diffusionPotential_of_eqOn_sides ha_loc hU_open
    huL_cd.continuousOn (hAL_cd.continuousOn) huR_cd.continuousOn (hAR_cd.continuousOn)
    huL_eq hAL_eq huR_eq hAR_eq ht₀
  have hmono := monotone_diffusionPotential ha_loc
  rcases hk with ⟨hk1, hk2⟩
  rcases le_total (uL (t₀, γ t₀)) (uR (t₀, γ t₀)) with hle | hle
  · rw [min_eq_left hle] at hk1
    rw [max_eq_right hle] at hk2
    have h1 : AL (t₀, γ t₀) ≤ diffusionPotential a k := hAL_val ▸ hmono hk1
    have h2 : diffusionPotential a k ≤ AL (t₀, γ t₀) := hjump ▸ hAR_val ▸ hmono hk2
    have heq := le_antisymm h2 h1
    exact ⟨heq, heq.trans hjump.symm⟩
  · rw [min_eq_right hle] at hk1
    rw [max_eq_left hle] at hk2
    have h1 : AR (t₀, γ t₀) ≤ diffusionPotential a k := hAR_val ▸ hmono hk1
    have h2 : diffusionPotential a k ≤ AR (t₀, γ t₀) := hjump.symm ▸ hAL_val ▸ hmono hk2
    have heq := le_antisymm h2 h1
    exact ⟨heq.trans hjump, heq⟩

end Helpers

/-! ### Section 1: Entropy Jump Inequalities -/

section EntropyJumpInequality

/-- Integral entropy jump inequality (`\label{disc1}`, `NonltDiff.tex:99-100`) on an open
neighborhood $V \subseteq U$ where $u_L - k$ and $u_R - k$ keep constant nonzero signs $s_L, s_R
\in \{1, -1\}$. -/
theorem parabolicEntropy_jump_integral_ineq {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicEntropySolution v a u₀ u)
    (hv_loc : LocallyIntegrable v volume)
    (ha_loc : LocallyIntegrable (fun s ↦ a s ^ 2) volume)
    {U V : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    (hV_open : IsOpen V) (hVU : V ⊆ U)
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    {uL phiL AL uR phiR AR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 1 uL U) (hphiL_cd : ContDiffOn ℝ 1 phiL U)
    (hAL_cd : ContDiffOn ℝ 2 AL U)
    (huR_cd : ContDiffOn ℝ 1 uR U) (hphiR_cd : ContDiffOn ℝ 1 phiR U)
    (hAR_cd : ContDiffOn ℝ 2 AR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hphiL_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hAL_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hphiR_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hAR_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {k sL sR : ℝ} (hsL : sL = 1 ∨ sL = -1) (hsR : sR = 1 ∨ sR = -1)
    (hsL_V : ∀ p ∈ V, Real.sign (uL p - k) = sL)
    (hsR_V : ∀ p ∈ V, Real.sign (uR p - k) = sR)
    {f : TestFunction upperHalfPlanePi ℝ 2}
    (hf_nn : ∀ p, 0 ≤ f p) (hf_sub : tsupport (f : ℝ × ℝ → ℝ) ⊆ V) :
    ∫ t : ℝ,
      ((-deriv γ t * (|uR (t, γ t) - k| - |uL (t, γ t) - k|) +
          (Real.sign (uR (t, γ t) - k) * (phiR (t, γ t) - advectiveFlux v k) -
            Real.sign (uL (t, γ t) - k) * (phiL (t, γ t) - advectiveFlux v k)) -
          t * (Real.sign (uR (t, γ t) - k) * deriv (fun y ↦ AR (t, y)) (γ t) -
            Real.sign (uL (t, γ t) - k) * deriv (fun y ↦ AL (t, y)) (γ t))) *
        f (t, γ t) +
        t * (Real.sign (uR (t, γ t) - k) * (AR (t, γ t) - diffusionPotential a k) -
          Real.sign (uL (t, γ t) - k) * (AL (t, γ t) - diffusionPotential a k)) *
          dx f (t, γ t)) ≤ 0 := by
  have hw := hu.isParabolicWeakSolution hv_loc ha_loc
  let Um : Set (ℝ × ℝ) := U ∩ {p : ℝ × ℝ | p.2 < γ p.1}
  let Up : Set (ℝ × ℝ) := U ∩ {p : ℝ × ℝ | γ p.1 < p.2}
  have hpdeL_U := hw.conservative_pde_on
    (hU_open.inter (isOpen_lt continuous_snd (hγ.continuous.comp continuous_fst)))
    (Set.inter_subset_left.trans hU_sub)
    (huL_cd.mono Set.inter_subset_left) (hphiL_cd.mono Set.inter_subset_left)
    (hAL_cd.mono Set.inter_subset_left) huL_eq hphiL_eq hAL_eq
  have hpdeR_U := hw.conservative_pde_on
    (hU_open.inter (isOpen_lt (hγ.continuous.comp continuous_fst) continuous_snd))
    (Set.inter_subset_left.trans hU_sub)
    (huR_cd.mono Set.inter_subset_left) (hphiR_cd.mono Set.inter_subset_left)
    (hAR_cd.mono Set.inter_subset_left) huR_eq hphiR_eq hAR_eq
  let eL : ℝ × ℝ → ℝ := fun p ↦ sL * (uL p - k)
  let qL : ℝ × ℝ → ℝ := fun p ↦ sL * (phiL p - advectiveFlux v k)
  let BL : ℝ × ℝ → ℝ := fun p ↦ sL * (AL p - diffusionPotential a k)
  let eR : ℝ × ℝ → ℝ := fun p ↦ sR * (uR p - k)
  let qR : ℝ × ℝ → ℝ := fun p ↦ sR * (phiR p - advectiveFlux v k)
  let BR : ℝ × ℝ → ℝ := fun p ↦ sR * (AR p - diffusionPotential a k)
  have heL_cd : ContDiffOn ℝ 1 eL V :=
    contDiffOn_const.mul ((huL_cd.mono hVU).sub contDiffOn_const)
  have hqL_cd : ContDiffOn ℝ 1 qL V :=
    contDiffOn_const.mul ((hphiL_cd.mono hVU).sub contDiffOn_const)
  have hBL_cd : ContDiffOn ℝ 2 BL V :=
    contDiffOn_const.mul ((hAL_cd.mono hVU).sub contDiffOn_const)
  have heR_cd : ContDiffOn ℝ 1 eR V :=
    contDiffOn_const.mul ((huR_cd.mono hVU).sub contDiffOn_const)
  have hqR_cd : ContDiffOn ℝ 1 qR V :=
    contDiffOn_const.mul ((hphiR_cd.mono hVU).sub contDiffOn_const)
  have hBR_cd : ContDiffOn ℝ 2 BR V :=
    contDiffOn_const.mul ((hAR_cd.mono hVU).sub contDiffOn_const)
  have hpdeL : ∀ p ∈ V ∩ {p : ℝ × ℝ | p.2 < γ p.1},
      deriv (fun s ↦ eL (s, p.2)) p.1 + deriv (fun y ↦ qL (p.1, y)) p.2 -
        p.1 * deriv (fun y ↦ deriv (fun z ↦ BL (p.1, z)) y) p.2 = 0 :=
    pde_affine_res_eq_zero hU_open hVU huL_cd hphiL_cd hAL_cd
      (fun p hp ↦ hpdeL_U p hp) k (advectiveFlux v k) (diffusionPotential a k) sL
  have hpdeR : ∀ p ∈ V ∩ {p : ℝ × ℝ | γ p.1 < p.2},
      deriv (fun s ↦ eR (s, p.2)) p.1 + deriv (fun y ↦ qR (p.1, y)) p.2 -
        p.1 * deriv (fun y ↦ deriv (fun z ↦ BR (p.1, z)) y) p.2 = 0 :=
    pde_affine_res_eq_zero hU_open hVU huR_cd hphiR_cd hAR_cd
      (fun p hp ↦ hpdeR_U p hp) k (advectiveFlux v k) (diffusionPotential a k) sR
  have hae : (fun p : ℝ × ℝ ↦
        (if p.2 < γ p.1 then eL p else eR p) * dt f p +
          (if p.2 < γ p.1 then qL p else qR p) * dx f p +
          p.1 * (if p.2 < γ p.1 then BL p else BR p) * dxx f p)
      =ᵐ[volume.restrict upperHalfPlanePi] fun p : ℝ × ℝ ↦
        |u p - k| * dt f p + Real.sign (u p - k) *
          ((advectiveFlux v (u p) - advectiveFlux v k) * dx f p +
            p.1 * (diffusionPotential a (u p) - diffusionPotential a k) * dxx f p) := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr
      (volume_curve_graph_eq_zero hγ.continuous))] with p hp
    by_cases hpV : p ∈ V
    · have hpU : p ∈ U := hVU hpV
      rcases lt_trichotomy p.2 (γ p.1) with h1 | h2 | h3
      · have h_u := huL_eq ⟨hpU, h1⟩
        have h_phi := hphiL_eq ⟨hpU, h1⟩
        have h_A := hAL_eq ⟨hpU, h1⟩
        dsimp only at h_phi h_A
        have hs : Real.sign (u p - k) = sL := by rw [h_u]; exact hsL_V p hpV
        have habs : eL p = |u p - k| := by
          rw [h_u]; dsimp only [eL]
          exact mul_eq_abs_of_sign hsL (hsL_V p hpV)
        simp only [h1, ↓reduceIte]
        rw [habs, hs]; dsimp only [qL, BL]; rw [← h_phi, ← h_A]; ring
      · exact absurd h2 hp
      · have h_u := huR_eq ⟨hpU, h3⟩
        have h_phi := hphiR_eq ⟨hpU, h3⟩
        have h_A := hAR_eq ⟨hpU, h3⟩
        dsimp only at h_phi h_A
        have hs : Real.sign (u p - k) = sR := by rw [h_u]; exact hsR_V p hpV
        have habs : eR p = |u p - k| := by
          rw [h_u]; dsimp only [eR]
          exact mul_eq_abs_of_sign hsR (hsR_V p hpV)
        simp only [h3.not_gt, ↓reduceIte]
        rw [habs, hs]; dsimp only [qR, BR]; rw [← h_phi, ← h_A]; ring
    · have hnt : p ∉ tsupport (f : ℝ × ℝ → ℝ) := fun hm ↦ hpV (hf_sub hm)
      simp only [dt_eq_zero_of_notMem_tsupport f hnt, dx_eq_zero_of_notMem_tsupport f hnt,
        dxx_eq_zero_of_notMem_tsupport f hnt, mul_zero, add_zero]
  have hge : 0 ≤ ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)),
      ((if p.2 < γ p.1 then eL p else eR p) * dt f p +
        (if p.2 < γ p.1 then qL p else qR p) * dx f p +
        p.1 * (if p.2 < γ p.1 then BL p else BR p) * dxx f p) := by
    rw [integral_congr_ae hae]; exact hu.entropy_ineq k hf_nn
  have hibp := jump_ibp_ineq_of_pde hV_open hγ heL_cd hqL_cd hBL_cd heR_cd hqR_cd hBR_cd
    hpdeL hpdeR hf_sub hge
  refine le_of_eq_of_le (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)) hibp
  dsimp only
  by_cases htV : (t, γ t) ∈ V
  · have htU : (t, γ t) ∈ U := hVU htV
    have hAL_d : deriv (fun y ↦ BL (t, y)) (γ t) = sL * deriv (fun y ↦ AL (t, y)) (γ t) :=
      deriv_snd_const_mul_sub hU_open hAL_cd htU (diffusionPotential a k) sL
    have hAR_d : deriv (fun y ↦ BR (t, y)) (γ t) = sR * deriv (fun y ↦ AR (t, y)) (γ t) :=
      deriv_snd_const_mul_sub hU_open hAR_cd htU (diffusionPotential a k) sR
    have hsLt := hsL_V (t, γ t) htV
    have hsRt := hsR_V (t, γ t) htV
    have heL_abs : |uL (t, γ t) - k| = eL (t, γ t) := (mul_eq_abs_of_sign hsL hsLt).symm
    have heR_abs : |uR (t, γ t) - k| = eR (t, γ t) := (mul_eq_abs_of_sign hsR hsRt).symm
    rw [hsLt, hsRt, heL_abs, heR_abs, hAL_d, hAR_d]
  · have hnt : (t, γ t) ∉ tsupport (f : ℝ × ℝ → ℝ) := fun hm ↦ htV (hf_sub hm)
    rw [image_eq_zero_of_notMem_tsupport hnt, dx_eq_zero_of_notMem_tsupport f hnt]; simp

/-- Pointwise entropy jump inequality (`\label{disc2}`, `NonltDiff.tex:104`) at any level
$k \notin \{u_L(t_0, \gamma(t_0)), u_R(t_0, \gamma(t_0))\}$. -/
theorem entropy_jump_ineq_of_ne {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicEntropySolution v a u₀ u)
    (hv_loc : LocallyIntegrable v volume)
    (ha_loc : LocallyIntegrable (fun s ↦ a s ^ 2) volume)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    {uL phiL AL uR phiR AR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 1 uL U) (hphiL_cd : ContDiffOn ℝ 1 phiL U)
    (hAL_cd : ContDiffOn ℝ 2 AL U)
    (huR_cd : ContDiffOn ℝ 1 uR U) (hphiR_cd : ContDiffOn ℝ 1 phiR U)
    (hAR_cd : ContDiffOn ℝ 2 AR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hphiL_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hAL_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hphiR_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hAR_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ k : ℝ} (ht₀ : (t₀, γ t₀) ∈ U)
    (hkL : k ≠ uL (t₀, γ t₀)) (hkR : k ≠ uR (t₀, γ t₀)) :
    -deriv γ t₀ * (|uR (t₀, γ t₀) - k| - |uL (t₀, γ t₀) - k|) +
      (Real.sign (uR (t₀, γ t₀) - k) * (phiR (t₀, γ t₀) - advectiveFlux v k) -
        Real.sign (uL (t₀, γ t₀) - k) * (phiL (t₀, γ t₀) - advectiveFlux v k)) -
      t₀ * (Real.sign (uR (t₀, γ t₀) - k) * deriv (fun y ↦ AR (t₀, y)) (γ t₀) -
        Real.sign (uL (t₀, γ t₀) - k) * deriv (fun y ↦ AL (t₀, y)) (γ t₀)) ≤ 0 := by
  have hw := hu.isParabolicWeakSolution hv_loc ha_loc
  let sL : ℝ := Real.sign (uL (t₀, γ t₀) - k)
  let sR : ℝ := Real.sign (uR (t₀, γ t₀) - k)
  have hsL : sL = 1 ∨ sL = -1 := real_sign_eq_one_or_neg_one (sub_ne_zero.mpr hkL.symm)
  have hsR : sR = 1 ∨ sR = -1 := real_sign_eq_one_or_neg_one (sub_ne_zero.mpr hkR.symm)
  let I_of : ℝ → Set ℝ := fun s₀ ↦ if s₀ = 1 then Set.Ioi k else Set.Iio k
  have hI_open : ∀ s₀, IsOpen (I_of s₀) := fun s₀ ↦ by
    dsimp only [I_of]; split_ifs <;> [exact isOpen_Ioi; exact isOpen_Iio]
  have hI_mem : ∀ {s₀ y : ℝ}, s₀ = 1 ∨ s₀ = -1 → (y ∈ I_of s₀ ↔ Real.sign (y - k) = s₀) := by
    intro s₀ y hs
    rcases hs with rfl | rfl
    · simp only [I_of, ↓reduceIte, Set.mem_Ioi]
      exact ⟨fun hy ↦ Real.sign_of_pos (sub_pos.mpr hy), fun h ↦ by
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hlt
        · simp at h
        · rw [Real.sign_of_neg (sub_neg.mpr hlt)] at h; norm_num at h⟩
    · simp only [I_of, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, Set.mem_Iio]
      exact ⟨fun hy ↦ Real.sign_of_neg (sub_neg.mpr hy), fun h ↦ by
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
        · simp at h
        · rw [Real.sign_of_pos (sub_pos.mpr hgt)] at h; norm_num at h⟩
  let VL : Set (ℝ × ℝ) := U ∩ uL ⁻¹' I_of sL
  let VR : Set (ℝ × ℝ) := U ∩ uR ⁻¹' I_of sR
  let V : Set (ℝ × ℝ) := VL ∩ VR
  have hVL_open : IsOpen VL := huL_cd.continuousOn.isOpen_inter_preimage hU_open (hI_open sL)
  have hVR_open : IsOpen VR := huR_cd.continuousOn.isOpen_inter_preimage hU_open (hI_open sR)
  have hV_open : IsOpen V := hVL_open.inter hVR_open
  have hVU : V ⊆ U := Set.inter_subset_left.trans Set.inter_subset_left
  have hsL_V : ∀ p ∈ V, Real.sign (uL p - k) = sL :=
    fun p hp ↦ (hI_mem hsL).mp hp.1.2
  have hsR_V : ∀ p ∈ V, Real.sign (uR p - k) = sR :=
    fun p hp ↦ (hI_mem hsR).mp hp.2.2
  have ht₀_V : (t₀, γ t₀) ∈ V :=
    ⟨⟨ht₀, (hI_mem hsL).mpr rfl⟩, ⟨ht₀, (hI_mem hsR).mpr rfl⟩⟩
  let J : ℝ → ℝ := fun t ↦
    -deriv γ t * (|uR (t, γ t) - k| - |uL (t, γ t) - k|) +
      (Real.sign (uR (t, γ t) - k) * (phiR (t, γ t) - advectiveFlux v k) -
        Real.sign (uL (t, γ t) - k) * (phiL (t, γ t) - advectiveFlux v k)) -
      t * (Real.sign (uR (t, γ t) - k) * deriv (fun y ↦ AR (t, y)) (γ t) -
        Real.sign (uL (t, γ t) - k) * deriv (fun y ↦ AL (t, y)) (γ t))
  let Js : ℝ → ℝ := fun t ↦
    -deriv γ t * (sR * (uR (t, γ t) - k) - sL * (uL (t, γ t) - k)) +
      (sR * (phiR (t, γ t) - advectiveFlux v k) - sL * (phiL (t, γ t) - advectiveFlux v k)) -
      t * (sR * deriv (fun y ↦ AR (t, y)) (γ t) - sL * deriv (fun y ↦ AL (t, y)) (γ t))
  have hSV : {t : ℝ | (t, γ t) ∈ V} ⊆ {t : ℝ | (t, γ t) ∈ U} := fun _ ht ↦ hVU ht
  have hmaps : Set.MapsTo (fun t : ℝ ↦ (t, γ t)) {t : ℝ | (t, γ t) ∈ U} U := fun _ ht ↦ ht
  have hcurve : Continuous (fun t : ℝ ↦ (t, γ t)) := continuous_id.prodMk hγ.continuous
  have hJs_cont : ContinuousOn Js {t : ℝ | (t, γ t) ∈ U} := by
    dsimp only [Js]
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_
    · exact ((hγ.continuous_deriv le_rfl).neg.continuousOn).mul
        (((continuousOn_const (c := sR)).mul
            ((huR_cd.continuousOn.comp hcurve.continuousOn hmaps).sub
              (continuousOn_const (c := k)))).sub
          ((continuousOn_const (c := sL)).mul
            ((huL_cd.continuousOn.comp hcurve.continuousOn hmaps).sub
              (continuousOn_const (c := k)))))
    · exact ((continuousOn_const (c := sR)).mul
          ((hphiR_cd.continuousOn.comp hcurve.continuousOn hmaps).sub
            (continuousOn_const (c := advectiveFlux v k)))).sub
        ((continuousOn_const (c := sL)).mul
          ((hphiL_cd.continuousOn.comp hcurve.continuousOn hmaps).sub
            (continuousOn_const (c := advectiveFlux v k))))
    · exact continuousOn_id.mul
        (((continuousOn_const (c := sR)).mul
            (continuousOn_sndDeriv_along hU_open hAR_cd hγ.continuous)).sub
          ((continuousOn_const (c := sL)).mul
            (continuousOn_sndDeriv_along hU_open hAL_cd hγ.continuous)))
  have hJ_cont : ContinuousOn J {t : ℝ | (t, γ t) ∈ V} := (hJs_cont.mono hSV).congr fun t ht ↦ by
    dsimp only [J, Js]
    have hsLt := hsL_V (t, γ t) ht
    have hsRt := hsR_V (t, γ t) ht
    have heL : |uL (t, γ t) - k| = sL * (uL (t, γ t) - k) := (mul_eq_abs_of_sign hsL hsLt).symm
    have heR : |uR (t, γ t) - k| = sR * (uR (t, γ t) - k) := (mul_eq_abs_of_sign hsR hsRt).symm
    rw [heL, heR, hsLt, hsRt]
  refine extract_pointwise_jump_le_zero (J := J) hV_open (hVU.trans hU_sub) hγ.continuous ht₀_V
    hJ_cont ?_
  intro f hf_nn hf_sub
  have hdisc1 := parabolicEntropy_jump_integral_ineq hu hv_loc ha_loc hU_open hU_sub hV_open hVU
    hγ huL_cd hphiL_cd hAL_cd huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq
    hAR_eq hsL hsR hsL_V hsR_V hf_nn hf_sub
  refine le_of_eq_of_le (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)) hdisc1
  by_cases htV : (t, γ t) ∈ V
  · have htU : (t, γ t) ∈ U := hVU htV
    have hjump : AR (t, γ t) = AL (t, γ t) := sub_eq_zero.mp
      (diffFlux_jump_eq_zero_of_isParabolicWeakSolution hw hU_open hU_sub hγ huL_cd hphiL_cd hAL_cd
        huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq htU)
    have hdiff_zero :
        Real.sign (uR (t, γ t) - k) * (AR (t, γ t) - diffusionPotential a k) -
          Real.sign (uL (t, γ t) - k) * (AL (t, γ t) - diffusionPotential a k) = 0 := by
      rw [hsL_V (t, γ t) htV, hsR_V (t, γ t) htV]
      by_cases hL1 : sL = 1 <;> by_cases hR1 : sR = 1
      · rw [hL1, hR1, hjump]; ring
      · have hlt_R : uR (t, γ t) < k := by simpa [I_of, hR1] using htV.2.2
        have hlt_L : k < uL (t, γ t) := by simpa [I_of, hL1] using htV.1.2
        obtain ⟨hAkL, hAkR⟩ := diffusionPotential_eq_sides_along_curve hw ha_loc hU_open hU_sub hγ
          huL_cd hphiL_cd hAL_cd huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq
          hAR_eq htU ⟨min_le_of_right_le hlt_R.le, le_max_of_le_left hlt_L.le⟩
        rw [← hAkL, ← hAkR, sub_self, mul_zero, mul_zero, sub_self]
      · have hlt_L : uL (t, γ t) < k := by simpa [I_of, hL1] using htV.1.2
        have hlt_R : k < uR (t, γ t) := by simpa [I_of, hR1] using htV.2.2
        obtain ⟨hAkL, hAkR⟩ := diffusionPotential_eq_sides_along_curve hw ha_loc hU_open hU_sub hγ
          huL_cd hphiL_cd hAL_cd huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq
          hAR_eq htU ⟨min_le_of_left_le hlt_L.le, le_max_of_le_right hlt_R.le⟩
        rw [← hAkL, ← hAkR, sub_self, mul_zero, mul_zero, sub_self]
      · rw [hsL.resolve_left hL1, hsR.resolve_left hR1, hjump]; ring
    dsimp only [J]; rw [hdiff_zero, mul_zero, zero_mul, add_zero]
  · have hnt : (t, γ t) ∉ tsupport (f : ℝ × ℝ → ℝ) := fun hm ↦ htV (hf_sub hm)
    dsimp only [J]; rw [image_eq_zero_of_notMem_tsupport hnt, dx_eq_zero_of_notMem_tsupport f hnt]
    simp

/-- Entropy jump inequality in the interior range
$u_L(t_0, \gamma(t_0)) < k < u_R(t_0, \gamma(t_0))$ (`NonltDiff.tex:107-109`):
$-x'(t_0)(u^+ + u^- - 2k) + \varphi^+ + \varphi^- - 2\varphi(k) - t_0(A_x^+ + A_x^-) \le 0$. -/
theorem entropy_jump_ineq_of_lt {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicEntropySolution v a u₀ u)
    (hv_loc : LocallyIntegrable v volume)
    (ha_loc : LocallyIntegrable (fun s ↦ a s ^ 2) volume)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    {uL phiL AL uR phiR AR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 1 uL U) (hphiL_cd : ContDiffOn ℝ 1 phiL U)
    (hAL_cd : ContDiffOn ℝ 2 AL U)
    (huR_cd : ContDiffOn ℝ 1 uR U) (hphiR_cd : ContDiffOn ℝ 1 phiR U)
    (hAR_cd : ContDiffOn ℝ 2 AR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hphiL_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hAL_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hphiR_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hAR_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ k : ℝ} (ht₀ : (t₀, γ t₀) ∈ U)
    (hLk : uL (t₀, γ t₀) < k) (hkR : k < uR (t₀, γ t₀)) :
    -deriv γ t₀ * (uR (t₀, γ t₀) + uL (t₀, γ t₀) - 2 * k) +
      (phiR (t₀, γ t₀) + phiL (t₀, γ t₀) - 2 * advectiveFlux v k) -
      t₀ * (deriv (fun y ↦ AR (t₀, y)) (γ t₀) + deriv (fun y ↦ AL (t₀, y)) (γ t₀)) ≤ 0 := by
  have hne := entropy_jump_ineq_of_ne hu hv_loc ha_loc hU_open hU_sub hγ huL_cd hphiL_cd hAL_cd
    huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq ht₀ hLk.ne' hkR.ne
  rw [abs_of_pos (sub_pos.mpr hkR), abs_of_neg (sub_neg.mpr hLk),
    Real.sign_of_pos (sub_pos.mpr hkR), Real.sign_of_neg (sub_neg.mpr hLk)] at hne
  linarith

/-- Symmetric entropy jump inequality in the decreasing-jump range
$u_R(t_0, \gamma(t_0)) < k < u_L(t_0, \gamma(t_0))$:
$0 \le -x'(t_0)(u^+ + u^- - 2k) + \varphi^+ + \varphi^- - 2\varphi(k) - t_0(A_x^+ + A_x^-)$. -/
theorem entropy_jump_ineq_of_gt {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicEntropySolution v a u₀ u)
    (hv_loc : LocallyIntegrable v volume)
    (ha_loc : LocallyIntegrable (fun s ↦ a s ^ 2) volume)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    {uL phiL AL uR phiR AR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 1 uL U) (hphiL_cd : ContDiffOn ℝ 1 phiL U)
    (hAL_cd : ContDiffOn ℝ 2 AL U)
    (huR_cd : ContDiffOn ℝ 1 uR U) (hphiR_cd : ContDiffOn ℝ 1 phiR U)
    (hAR_cd : ContDiffOn ℝ 2 AR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hphiL_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hAL_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hphiR_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hAR_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ k : ℝ} (ht₀ : (t₀, γ t₀) ∈ U)
    (hRk : uR (t₀, γ t₀) < k) (hkL : k < uL (t₀, γ t₀)) :
    0 ≤ -deriv γ t₀ * (uR (t₀, γ t₀) + uL (t₀, γ t₀) - 2 * k) +
      (phiR (t₀, γ t₀) + phiL (t₀, γ t₀) - 2 * advectiveFlux v k) -
      t₀ * (deriv (fun y ↦ AR (t₀, y)) (γ t₀) + deriv (fun y ↦ AL (t₀, y)) (γ t₀)) := by
  have hne := entropy_jump_ineq_of_ne hu hv_loc ha_loc hU_open hU_sub hγ huL_cd hphiL_cd hAL_cd
    huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq ht₀ hkL.ne hRk.ne'
  rw [abs_of_neg (sub_neg.mpr hRk), abs_of_pos (sub_pos.mpr hkL),
    Real.sign_of_neg (sub_neg.mpr hRk), Real.sign_of_pos (sub_pos.mpr hkL)] at hne
  linarith

/-- Outside-interval equality (`NonltDiff.tex:106-107`): when $k < \min(u^-, u^+)$, the left-hand
side of `\label{disc2}` vanishes identically by Rankine–Hugoniot `\label{RG}`. -/
theorem entropy_jump_eq_zero_of_lt_min {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicWeakSolution v a u₀ u)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    {uL phiL AL uR phiR AR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 1 uL U) (hphiL_cd : ContDiffOn ℝ 1 phiL U)
    (hAL_cd : ContDiffOn ℝ 2 AL U)
    (huR_cd : ContDiffOn ℝ 1 uR U) (hphiR_cd : ContDiffOn ℝ 1 phiR U)
    (hAR_cd : ContDiffOn ℝ 2 AR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hphiL_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hAL_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hphiR_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hAR_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ k : ℝ} (ht₀ : (t₀, γ t₀) ∈ U)
    (hkL : k < uL (t₀, γ t₀)) (hkR : k < uR (t₀, γ t₀)) :
    -deriv γ t₀ * (|uR (t₀, γ t₀) - k| - |uL (t₀, γ t₀) - k|) +
      (Real.sign (uR (t₀, γ t₀) - k) * (phiR (t₀, γ t₀) - advectiveFlux v k) -
        Real.sign (uL (t₀, γ t₀) - k) * (phiL (t₀, γ t₀) - advectiveFlux v k)) -
      t₀ * (Real.sign (uR (t₀, γ t₀) - k) * deriv (fun y ↦ AR (t₀, y)) (γ t₀) -
        Real.sign (uL (t₀, γ t₀) - k) * deriv (fun y ↦ AL (t₀, y)) (γ t₀)) = 0 := by
  have hrg := rankineHugoniot_of_isParabolicWeakSolution hu hU_open hU_sub hγ huL_cd hphiL_cd hAL_cd
    huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq ht₀
  rw [abs_of_pos (sub_pos.mpr hkR), abs_of_pos (sub_pos.mpr hkL),
    Real.sign_of_pos (sub_pos.mpr hkR), Real.sign_of_pos (sub_pos.mpr hkL)]
  linear_combination hrg

/-- Outside-interval equality (`NonltDiff.tex:106-107`): when $\max(u^-, u^+) < k$, the
left-hand side of `\label{disc2}` vanishes identically by Rankine–Hugoniot `\label{RG}`. -/
theorem entropy_jump_eq_zero_of_max_lt {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicWeakSolution v a u₀ u)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    {uL phiL AL uR phiR AR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 1 uL U) (hphiL_cd : ContDiffOn ℝ 1 phiL U)
    (hAL_cd : ContDiffOn ℝ 2 AL U)
    (huR_cd : ContDiffOn ℝ 1 uR U) (hphiR_cd : ContDiffOn ℝ 1 phiR U)
    (hAR_cd : ContDiffOn ℝ 2 AR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hphiL_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hAL_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hphiR_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hAR_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ k : ℝ} (ht₀ : (t₀, γ t₀) ∈ U)
    (hLk : uL (t₀, γ t₀) < k) (hRk : uR (t₀, γ t₀) < k) :
    -deriv γ t₀ * (|uR (t₀, γ t₀) - k| - |uL (t₀, γ t₀) - k|) +
      (Real.sign (uR (t₀, γ t₀) - k) * (phiR (t₀, γ t₀) - advectiveFlux v k) -
        Real.sign (uL (t₀, γ t₀) - k) * (phiL (t₀, γ t₀) - advectiveFlux v k)) -
      t₀ * (Real.sign (uR (t₀, γ t₀) - k) * deriv (fun y ↦ AR (t₀, y)) (γ t₀) -
        Real.sign (uL (t₀, γ t₀) - k) * deriv (fun y ↦ AL (t₀, y)) (γ t₀)) = 0 := by
  have hrg := rankineHugoniot_of_isParabolicWeakSolution hu hU_open hU_sub hγ huL_cd hphiL_cd hAL_cd
    huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq ht₀
  rw [abs_of_neg (sub_neg.mpr hRk), abs_of_neg (sub_neg.mpr hLk),
    Real.sign_of_neg (sub_neg.mpr hRk), Real.sign_of_neg (sub_neg.mpr hLk)]
  linear_combination -hrg

end EntropyJumpInequality

/-! ### Section 1 (cont.): Oleinik Conditions and Geometry -/

section OleinikConditions

/-- Oleinik entropy jump condition (`\label{Ol}`, `NonltDiff.tex:111-114`): when
$u_L(t_0, \gamma(t_0)) < u_R(t_0, \gamma(t_0))$, for every
$k \in [u_L(t_0, \gamma(t_0)), u_R(t_0, \gamma(t_0))]$,
$-x'(t_0)(u^+ - k) + \varphi^+ - t_0 A_x^+ - \varphi(k) \le 0$. -/
theorem oleinik_of_isParabolicEntropySolution {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicEntropySolution v a u₀ u)
    (hv_loc : LocallyIntegrable v volume)
    (ha_loc : LocallyIntegrable (fun s ↦ a s ^ 2) volume)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    {uL phiL AL uR phiR AR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 1 uL U) (hphiL_cd : ContDiffOn ℝ 1 phiL U)
    (hAL_cd : ContDiffOn ℝ 2 AL U)
    (huR_cd : ContDiffOn ℝ 1 uR U) (hphiR_cd : ContDiffOn ℝ 1 phiR U)
    (hAR_cd : ContDiffOn ℝ 2 AR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hphiL_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hAL_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hphiR_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hAR_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ : ℝ} (ht₀ : (t₀, γ t₀) ∈ U) (hlt : uL (t₀, γ t₀) < uR (t₀, γ t₀)) :
    ∀ k ∈ Set.Icc (uL (t₀, γ t₀)) (uR (t₀, γ t₀)),
      -deriv γ t₀ * (uR (t₀, γ t₀) - k) + phiR (t₀, γ t₀) -
        t₀ * deriv (fun y ↦ AR (t₀, y)) (γ t₀) - advectiveFlux v k ≤ 0 := by
  have hw := hu.isParabolicWeakSolution hv_loc ha_loc
  have hrg := rankineHugoniot_of_isParabolicWeakSolution hw hU_open hU_sub hγ huL_cd hphiL_cd hAL_cd
    huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq ht₀
  let F : ℝ → ℝ := fun k ↦
    -deriv γ t₀ * (uR (t₀, γ t₀) - k) + phiR (t₀, γ t₀) -
      t₀ * deriv (fun y ↦ AR (t₀, y)) (γ t₀) - advectiveFlux v k
  have hF_Ioo : ∀ k ∈ Set.Ioo (uL (t₀, γ t₀)) (uR (t₀, γ t₀)), F k ≤ 0 := fun k hk ↦ by
    have hlt_ineq := entropy_jump_ineq_of_lt hu hv_loc ha_loc hU_open hU_sub hγ huL_cd hphiL_cd
      hAL_cd huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq ht₀ hk.1 hk.2
    dsimp only [F]; linarith
  have hF_cont : Continuous F :=
    (((continuous_const.mul (continuous_const.sub continuous_id)).add continuous_const).sub
      continuous_const).sub (continuous_advectiveFlux hv_loc)
  have hclosed : IsClosed {k : ℝ | F k ≤ 0} := isClosed_le hF_cont continuous_const
  rw [← closure_Ioo hlt.ne]
  exact hclosed.closure_subset_iff.mpr hF_Ioo

/-- Reversed Oleinik entropy jump condition (`\label{Ol-}`, `NonltDiff.tex:115-119`): when
$u_R(t_0, \gamma(t_0)) < u_L(t_0, \gamma(t_0))$, for every
$k \in [u_R(t_0, \gamma(t_0)), u_L(t_0, \gamma(t_0))]$,
$0 \le -x'(t_0)(u^+ - k) + \varphi^+ - t_0 A_x^+ - \varphi(k)$. -/
theorem oleinik_rev_of_isParabolicEntropySolution {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicEntropySolution v a u₀ u)
    (hv_loc : LocallyIntegrable v volume)
    (ha_loc : LocallyIntegrable (fun s ↦ a s ^ 2) volume)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    {uL phiL AL uR phiR AR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 1 uL U) (hphiL_cd : ContDiffOn ℝ 1 phiL U)
    (hAL_cd : ContDiffOn ℝ 2 AL U)
    (huR_cd : ContDiffOn ℝ 1 uR U) (hphiR_cd : ContDiffOn ℝ 1 phiR U)
    (hAR_cd : ContDiffOn ℝ 2 AR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hphiL_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hAL_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hphiR_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hAR_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ : ℝ} (ht₀ : (t₀, γ t₀) ∈ U) (hlt : uR (t₀, γ t₀) < uL (t₀, γ t₀)) :
    ∀ k ∈ Set.Icc (uR (t₀, γ t₀)) (uL (t₀, γ t₀)),
      0 ≤ -deriv γ t₀ * (uR (t₀, γ t₀) - k) + phiR (t₀, γ t₀) -
        t₀ * deriv (fun y ↦ AR (t₀, y)) (γ t₀) - advectiveFlux v k := by
  have hw := hu.isParabolicWeakSolution hv_loc ha_loc
  have hrg := rankineHugoniot_of_isParabolicWeakSolution hw hU_open hU_sub hγ huL_cd hphiL_cd hAL_cd
    huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq ht₀
  let F : ℝ → ℝ := fun k ↦
    -deriv γ t₀ * (uR (t₀, γ t₀) - k) + phiR (t₀, γ t₀) -
      t₀ * deriv (fun y ↦ AR (t₀, y)) (γ t₀) - advectiveFlux v k
  have hF_Ioo : ∀ k ∈ Set.Ioo (uR (t₀, γ t₀)) (uL (t₀, γ t₀)), 0 ≤ F k := fun k hk ↦ by
    have hgt_ineq := entropy_jump_ineq_of_gt hu hv_loc ha_loc hU_open hU_sub hγ huL_cd hphiL_cd
      hAL_cd huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq ht₀ hk.1 hk.2
    dsimp only [F]; linarith
  have hF_cont : Continuous F :=
    (((continuous_const.mul (continuous_const.sub continuous_id)).add continuous_const).sub
      continuous_const).sub (continuous_advectiveFlux hv_loc)
  have hclosed : IsClosed {k : ℝ | 0 ≤ F k} := isClosed_le continuous_const hF_cont
  rw [← closure_Ioo hlt.ne]
  exact hclosed.closure_subset_iff.mpr hF_Ioo

/-- Smooth specialization of `oleinik_of_isParabolicEntropySolution` for
piecewise $C^2$ side extensions $(u_L, u_R)$ and smooth coefficients ($v \in C^0$,
$a^2 \in C^1$). -/
theorem oleinik_of_smooth {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicEntropySolution v a u₀ u)
    (hv : Continuous v) (ha : ContDiff ℝ 1 (fun s ↦ a s ^ 2))
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ) {uL uR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 2 uL U) (huR_cd : ContDiffOn ℝ 2 uR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ : ℝ} (ht₀ : (t₀, γ t₀) ∈ U) (hlt : uL (t₀, γ t₀) < uR (t₀, γ t₀)) :
    ∀ k ∈ Set.Icc (uL (t₀, γ t₀)) (uR (t₀, γ t₀)),
      -deriv γ t₀ * (uR (t₀, γ t₀) - k) + advectiveFlux v (uR (t₀, γ t₀)) -
        t₀ * deriv (fun y ↦ diffusionPotential a (uR (t₀, y))) (γ t₀) -
        advectiveFlux v k ≤ 0 :=
  have hphi_cd := contDiff_advectiveFlux_of_continuous hv
  have hA_cd := contDiff_diffusionPotential_of_contDiff ha
  oleinik_of_isParabolicEntropySolution hu hv.locallyIntegrable ha.continuous.locallyIntegrable
    hU_open hU_sub hγ (huL_cd.of_le (by norm_num))
    (hphi_cd.comp_contDiffOn (huL_cd.of_le (by norm_num))) (hA_cd.comp_contDiffOn huL_cd)
    (huR_cd.of_le (by norm_num)) (hphi_cd.comp_contDiffOn (huR_cd.of_le (by norm_num)))
    (hA_cd.comp_contDiffOn huR_cd) huL_eq (fun _ hp ↦ congr_arg _ (huL_eq hp))
    (fun _ hp ↦ congr_arg _ (huL_eq hp)) huR_eq (fun _ hp ↦ congr_arg _ (huR_eq hp))
    (fun _ hp ↦ congr_arg _ (huR_eq hp)) ht₀ hlt

/-- Smooth specialization of `oleinik_rev_of_isParabolicEntropySolution` for
piecewise $C^2$ side extensions $(u_L, u_R)$ and smooth coefficients ($v \in C^0$,
$a^2 \in C^1$). -/
theorem oleinik_rev_of_smooth {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicEntropySolution v a u₀ u)
    (hv : Continuous v) (ha : ContDiff ℝ 1 (fun s ↦ a s ^ 2))
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ) {uL uR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 2 uL U) (huR_cd : ContDiffOn ℝ 2 uR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ : ℝ} (ht₀ : (t₀, γ t₀) ∈ U) (hlt : uR (t₀, γ t₀) < uL (t₀, γ t₀)) :
    ∀ k ∈ Set.Icc (uR (t₀, γ t₀)) (uL (t₀, γ t₀)),
      0 ≤ -deriv γ t₀ * (uR (t₀, γ t₀) - k) + advectiveFlux v (uR (t₀, γ t₀)) -
        t₀ * deriv (fun y ↦ diffusionPotential a (uR (t₀, y))) (γ t₀) -
        advectiveFlux v k :=
  have hphi_cd := contDiff_advectiveFlux_of_continuous hv
  have hA_cd := contDiff_diffusionPotential_of_contDiff ha
  oleinik_rev_of_isParabolicEntropySolution hu hv.locallyIntegrable ha.continuous.locallyIntegrable
    hU_open hU_sub hγ (huL_cd.of_le (by norm_num))
    (hphi_cd.comp_contDiffOn (huL_cd.of_le (by norm_num))) (hA_cd.comp_contDiffOn huL_cd)
    (huR_cd.of_le (by norm_num)) (hphi_cd.comp_contDiffOn (huR_cd.of_le (by norm_num)))
    (hA_cd.comp_contDiffOn huR_cd) huL_eq (fun _ hp ↦ congr_arg _ (huL_eq hp))
    (fun _ hp ↦ congr_arg _ (huL_eq hp)) huR_eq (fun _ hp ↦ congr_arg _ (huR_eq hp))
    (fun _ hp ↦ congr_arg _ (huR_eq hp)) ht₀ hlt

/-- Diffusion-flux spatial derivative sign law (`NonltDiff.tex:120`): when
$u_L(t_0, \gamma(t_0)) < u_R(t_0, \gamma(t_0))$, both one-sided diffusion derivatives satisfy
$A(u)_x^+ \ge 0$ and $A(u)_x^- \ge 0$. -/
theorem deriv_diffFlux_sides_nonneg_of_lt {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicEntropySolution v a u₀ u)
    (hv_loc : LocallyIntegrable v volume)
    (ha_loc : LocallyIntegrable (fun s ↦ a s ^ 2) volume)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    {uL phiL AL uR phiR AR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 1 uL U) (hphiL_cd : ContDiffOn ℝ 1 phiL U)
    (hAL_cd : ContDiffOn ℝ 2 AL U)
    (huR_cd : ContDiffOn ℝ 1 uR U) (hphiR_cd : ContDiffOn ℝ 1 phiR U)
    (hAR_cd : ContDiffOn ℝ 2 AR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hphiL_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hAL_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hphiR_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hAR_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ : ℝ} (ht₀ : (t₀, γ t₀) ∈ U) (hlt : uL (t₀, γ t₀) < uR (t₀, γ t₀)) :
    0 ≤ deriv (fun y ↦ AR (t₀, y)) (γ t₀) ∧ 0 ≤ deriv (fun y ↦ AL (t₀, y)) (γ t₀) := by
  have hw := hu.isParabolicWeakSolution hv_loc ha_loc
  have hrg := rankineHugoniot_of_isParabolicWeakSolution hw hU_open hU_sub hγ huL_cd hphiL_cd hAL_cd
    huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq ht₀
  obtain ⟨hphiL_val, hphiR_val⟩ := phi_eq_advectiveFlux_of_eqOn_sides hv_loc hU_open
    huL_cd.continuousOn hphiL_cd.continuousOn huR_cd.continuousOn hphiR_cd.continuousOn
    huL_eq hphiL_eq huR_eq hphiR_eq ht₀
  have hol := oleinik_of_isParabolicEntropySolution hu hv_loc ha_loc hU_open hU_sub hγ huL_cd
    hphiL_cd hAL_cd huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq ht₀ hlt
  have ht₀_pos : 0 < t₀ := (mem_coe_upperHalfPlanePi (t₀, γ t₀)).mp (hU_sub ht₀)
  have hR_ineq := hol (uR (t₀, γ t₀)) ⟨hlt.le, le_rfl⟩
  have hL_ineq := hol (uL (t₀, γ t₀)) ⟨le_rfl, hlt.le⟩
  rw [← hphiR_val] at hR_ineq
  rw [← hphiL_val] at hL_ineq
  have htR : 0 ≤ t₀ * deriv (fun y ↦ AR (t₀, y)) (γ t₀) := by linarith
  have htL : 0 ≤ t₀ * deriv (fun y ↦ AL (t₀, y)) (γ t₀) := by linarith
  exact ⟨nonneg_of_mul_nonneg_right htR ht₀_pos, nonneg_of_mul_nonneg_right htL ht₀_pos⟩

/-- Reversed diffusion-flux spatial derivative sign law (`NonltDiff.tex:120`): when
$u_R(t_0, \gamma(t_0)) < u_L(t_0, \gamma(t_0))$, both one-sided diffusion derivatives satisfy
$A(u)_x^+ \le 0$ and $A(u)_x^- \le 0$. -/
theorem deriv_diffFlux_sides_nonpos_of_gt {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicEntropySolution v a u₀ u)
    (hv_loc : LocallyIntegrable v volume)
    (ha_loc : LocallyIntegrable (fun s ↦ a s ^ 2) volume)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    {uL phiL AL uR phiR AR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 1 uL U) (hphiL_cd : ContDiffOn ℝ 1 phiL U)
    (hAL_cd : ContDiffOn ℝ 2 AL U)
    (huR_cd : ContDiffOn ℝ 1 uR U) (hphiR_cd : ContDiffOn ℝ 1 phiR U)
    (hAR_cd : ContDiffOn ℝ 2 AR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hphiL_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hAL_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hphiR_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hAR_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ : ℝ} (ht₀ : (t₀, γ t₀) ∈ U) (hlt : uR (t₀, γ t₀) < uL (t₀, γ t₀)) :
    deriv (fun y ↦ AR (t₀, y)) (γ t₀) ≤ 0 ∧ deriv (fun y ↦ AL (t₀, y)) (γ t₀) ≤ 0 := by
  have hw := hu.isParabolicWeakSolution hv_loc ha_loc
  have hrg := rankineHugoniot_of_isParabolicWeakSolution hw hU_open hU_sub hγ huL_cd hphiL_cd hAL_cd
    huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq ht₀
  obtain ⟨hphiL_val, hphiR_val⟩ := phi_eq_advectiveFlux_of_eqOn_sides hv_loc hU_open
    huL_cd.continuousOn hphiL_cd.continuousOn huR_cd.continuousOn hphiR_cd.continuousOn
    huL_eq hphiL_eq huR_eq hphiR_eq ht₀
  have hol := oleinik_rev_of_isParabolicEntropySolution hu hv_loc ha_loc hU_open hU_sub hγ huL_cd
    hphiL_cd hAL_cd huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq ht₀ hlt
  have ht₀_pos : 0 < t₀ := (mem_coe_upperHalfPlanePi (t₀, γ t₀)).mp (hU_sub ht₀)
  have hR_ineq := hol (uR (t₀, γ t₀)) ⟨le_rfl, hlt.le⟩
  have hL_ineq := hol (uL (t₀, γ t₀)) ⟨hlt.le, le_rfl⟩
  rw [← hphiR_val] at hR_ineq
  rw [← hphiL_val] at hL_ineq
  have htR : t₀ * deriv (fun y ↦ AR (t₀, y)) (γ t₀) ≤ 0 := by linarith
  have htL : t₀ * deriv (fun y ↦ AL (t₀, y)) (γ t₀) ≤ 0 := by linarith
  exact ⟨nonpos_of_mul_nonpos_right htR ht₀_pos, nonpos_of_mul_nonpos_right htL ht₀_pos⟩

/-- Full pointwise entropy jump inequality (`\label{disc2}`, `NonltDiff.tex:104`) for every
$k \in \mathbb{R}$, including the boundary endpoints $k = u^\pm$. -/
theorem entropy_jump_ineq_of_isParabolicEntropySolution {v a : ℝ → ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} (hu : IsParabolicEntropySolution v a u₀ u)
    (hv_loc : LocallyIntegrable v volume)
    (ha_loc : LocallyIntegrable (fun s ↦ a s ^ 2) volume)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    {uL phiL AL uR phiR AR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 1 uL U) (hphiL_cd : ContDiffOn ℝ 1 phiL U)
    (hAL_cd : ContDiffOn ℝ 2 AL U)
    (huR_cd : ContDiffOn ℝ 1 uR U) (hphiR_cd : ContDiffOn ℝ 1 phiR U)
    (hAR_cd : ContDiffOn ℝ 2 AR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hphiL_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hAL_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hphiR_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hAR_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ : ℝ} (ht₀ : (t₀, γ t₀) ∈ U) (k : ℝ) :
    -deriv γ t₀ * (|uR (t₀, γ t₀) - k| - |uL (t₀, γ t₀) - k|) +
      (Real.sign (uR (t₀, γ t₀) - k) * (phiR (t₀, γ t₀) - advectiveFlux v k) -
        Real.sign (uL (t₀, γ t₀) - k) * (phiL (t₀, γ t₀) - advectiveFlux v k)) -
      t₀ * (Real.sign (uR (t₀, γ t₀) - k) * deriv (fun y ↦ AR (t₀, y)) (γ t₀) -
        Real.sign (uL (t₀, γ t₀) - k) * deriv (fun y ↦ AL (t₀, y)) (γ t₀)) ≤ 0 := by
  by_cases hkL : k = uL (t₀, γ t₀)
  · subst hkL
    have hw := hu.isParabolicWeakSolution hv_loc ha_loc
    have hrg := rankineHugoniot_of_isParabolicWeakSolution hw hU_open hU_sub hγ huL_cd hphiL_cd
      hAL_cd huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq ht₀
    obtain ⟨hphiL_val, _⟩ := phi_eq_advectiveFlux_of_eqOn_sides hv_loc hU_open huL_cd.continuousOn
      hphiL_cd.continuousOn huR_cd.continuousOn hphiR_cd.continuousOn huL_eq hphiL_eq huR_eq
      hphiR_eq ht₀
    have ht₀_pos : 0 < t₀ := (mem_coe_upperHalfPlanePi (t₀, γ t₀)).mp (hU_sub ht₀)
    rcases lt_trichotomy (uL (t₀, γ t₀)) (uR (t₀, γ t₀)) with hlt | heq | hgt
    · have ⟨_, hAL_nn⟩ := deriv_diffFlux_sides_nonneg_of_lt hu hv_loc ha_loc hU_open hU_sub hγ
        huL_cd hphiL_cd hAL_cd huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq
        hAR_eq ht₀ hlt
      rw [sub_self, abs_zero, Real.sign_zero, abs_of_pos (sub_pos.mpr hlt),
        Real.sign_of_pos (sub_pos.mpr hlt), ← hphiL_val]
      have hpos : 0 ≤ t₀ * deriv (fun y ↦ AL (t₀, y)) (γ t₀) := mul_nonneg ht₀_pos.le hAL_nn
      linarith
    · simp [heq]
    · have ⟨_, hAL_np⟩ := deriv_diffFlux_sides_nonpos_of_gt hu hv_loc ha_loc hU_open hU_sub hγ
        huL_cd hphiL_cd hAL_cd huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq
        hAR_eq ht₀ hgt
      rw [sub_self, abs_zero, Real.sign_zero, abs_of_neg (sub_neg.mpr hgt),
        Real.sign_of_neg (sub_neg.mpr hgt), ← hphiL_val]
      have hneg : t₀ * deriv (fun y ↦ AL (t₀, y)) (γ t₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
        ht₀_pos.le hAL_np
      linarith
  · by_cases hkR : k = uR (t₀, γ t₀)
    · subst hkR
      have hw := hu.isParabolicWeakSolution hv_loc ha_loc
      have hrg := rankineHugoniot_of_isParabolicWeakSolution hw hU_open hU_sub hγ huL_cd hphiL_cd
        hAL_cd huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq ht₀
      obtain ⟨_, hphiR_val⟩ := phi_eq_advectiveFlux_of_eqOn_sides hv_loc hU_open huL_cd.continuousOn
        hphiL_cd.continuousOn huR_cd.continuousOn hphiR_cd.continuousOn huL_eq hphiL_eq huR_eq
        hphiR_eq ht₀
      have ht₀_pos : 0 < t₀ := (mem_coe_upperHalfPlanePi (t₀, γ t₀)).mp (hU_sub ht₀)
      rcases lt_trichotomy (uL (t₀, γ t₀)) (uR (t₀, γ t₀)) with hlt | heq | hgt
      · have ⟨hAR_nn, _⟩ := deriv_diffFlux_sides_nonneg_of_lt hu hv_loc ha_loc hU_open hU_sub hγ
          huL_cd hphiL_cd hAL_cd huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq
          hAR_eq ht₀ hlt
        rw [sub_self, abs_zero, Real.sign_zero, abs_of_neg (sub_neg.mpr hlt),
          Real.sign_of_neg (sub_neg.mpr hlt), ← hphiR_val]
        have hpos : 0 ≤ t₀ * deriv (fun y ↦ AR (t₀, y)) (γ t₀) := mul_nonneg ht₀_pos.le hAR_nn
        linarith
      · simp [heq]
      · have ⟨hAR_np, _⟩ := deriv_diffFlux_sides_nonpos_of_gt hu hv_loc ha_loc hU_open hU_sub hγ
          huL_cd hphiL_cd hAL_cd huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq
          hAR_eq ht₀ hgt
        rw [sub_self, abs_zero, Real.sign_zero, abs_of_pos (sub_pos.mpr hgt),
          Real.sign_of_pos (sub_pos.mpr hgt), ← hphiR_val]
        have hneg : t₀ * deriv (fun y ↦ AR (t₀, y)) (γ t₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          ht₀_pos.le hAR_np
        linarith
    · exact entropy_jump_ineq_of_ne hu hv_loc ha_loc hU_open hU_sub hγ huL_cd hphiL_cd hAL_cd
        huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq ht₀ hkL hkR

/-- Figure 1 normal orthogonality (`NonltDiff.tex:120`): the vector $(-x'(t_0), 1)$ is orthogonal
to the chord vector $(u^+ - u^-, (\varphi^+ - t_0 A_x^+) - (\varphi^- - t_0 A_x^-))$ by
`\label{RG}`. -/
theorem chord_normal_orthogonal {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicWeakSolution v a u₀ u)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    {uL phiL AL uR phiR AR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 1 uL U) (hphiL_cd : ContDiffOn ℝ 1 phiL U)
    (hAL_cd : ContDiffOn ℝ 2 AL U)
    (huR_cd : ContDiffOn ℝ 1 uR U) (hphiR_cd : ContDiffOn ℝ 1 phiR U)
    (hAR_cd : ContDiffOn ℝ 2 AR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hphiL_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hAL_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hphiR_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hAR_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ : ℝ} (ht₀ : (t₀, γ t₀) ∈ U) :
    (-deriv γ t₀) * (uR (t₀, γ t₀) - uL (t₀, γ t₀)) +
      1 * ((phiR (t₀, γ t₀) - t₀ * deriv (fun y ↦ AR (t₀, y)) (γ t₀)) -
        (phiL (t₀, γ t₀) - t₀ * deriv (fun y ↦ AL (t₀, y)) (γ t₀))) = 0 := by
  have hrg := rankineHugoniot_of_isParabolicWeakSolution hu hU_open hU_sub hγ huL_cd hphiL_cd hAL_cd
    huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq ht₀
  linarith

/-- Figure 1 chord-above-flux geometry (`NonltDiff.tex:120`): when
$u_L(t_0, \gamma(t_0)) < u_R(t_0, \gamma(t_0))$, the graph $k \mapsto \varphi(k)$ on $[u^-, u^+]$
lies not below the chord connecting $(u^-, \varphi^- - t_0 A_x^-)$ and
$(u^+, \varphi^+ - t_0 A_x^+)$. -/
theorem oleinik_chord_le {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicEntropySolution v a u₀ u)
    (hv_loc : LocallyIntegrable v volume)
    (ha_loc : LocallyIntegrable (fun s ↦ a s ^ 2) volume)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    {uL phiL AL uR phiR AR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 1 uL U) (hphiL_cd : ContDiffOn ℝ 1 phiL U)
    (hAL_cd : ContDiffOn ℝ 2 AL U)
    (huR_cd : ContDiffOn ℝ 1 uR U) (hphiR_cd : ContDiffOn ℝ 1 phiR U)
    (hAR_cd : ContDiffOn ℝ 2 AR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hphiL_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hAL_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hphiR_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hAR_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ : ℝ} (ht₀ : (t₀, γ t₀) ∈ U) (hlt : uL (t₀, γ t₀) < uR (t₀, γ t₀)) :
    ∀ k ∈ Set.Icc (uL (t₀, γ t₀)) (uR (t₀, γ t₀)),
      (phiL (t₀, γ t₀) - t₀ * deriv (fun y ↦ AL (t₀, y)) (γ t₀)) +
        ((phiR (t₀, γ t₀) - t₀ * deriv (fun y ↦ AR (t₀, y)) (γ t₀)) -
          (phiL (t₀, γ t₀) - t₀ * deriv (fun y ↦ AL (t₀, y)) (γ t₀))) /
          (uR (t₀, γ t₀) - uL (t₀, γ t₀)) * (k - uL (t₀, γ t₀)) ≤
        advectiveFlux v k := by
  intro k hk
  have hw := hu.isParabolicWeakSolution hv_loc ha_loc
  have hrg := rankineHugoniot_of_isParabolicWeakSolution hw hU_open hU_sub hγ huL_cd hphiL_cd hAL_cd
    huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq ht₀
  have hol := oleinik_of_isParabolicEntropySolution hu hv_loc ha_loc hU_open hU_sub hγ huL_cd
    hphiL_cd hAL_cd huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq
    ht₀ hlt k hk
  have hne : uR (t₀, γ t₀) - uL (t₀, γ t₀) ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hslope : ((phiR (t₀, γ t₀) - t₀ * deriv (fun y ↦ AR (t₀, y)) (γ t₀)) -
      (phiL (t₀, γ t₀) - t₀ * deriv (fun y ↦ AL (t₀, y)) (γ t₀))) /
      (uR (t₀, γ t₀) - uL (t₀, γ t₀)) = deriv γ t₀ := by
    rw [div_eq_iff hne]; linarith
  rw [hslope]; linarith

/-- Figure 1 chord-below-flux geometry (`NonltDiff.tex:120`): when
$u_R(t_0, \gamma(t_0)) < u_L(t_0, \gamma(t_0))$, the graph $k \mapsto \varphi(k)$ on $[u^+, u^-]$
lies not above the chord connecting $(u^-, \varphi^- - t_0 A_x^-)$ and
$(u^+, \varphi^+ - t_0 A_x^+)$. -/
theorem oleinik_rev_le_chord {v a : ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsParabolicEntropySolution v a u₀ u)
    (hv_loc : LocallyIntegrable v volume)
    (ha_loc : LocallyIntegrable (fun s ↦ a s ^ 2) volume)
    {U : Set (ℝ × ℝ)} (hU_open : IsOpen U)
    (hU_sub : U ⊆ (upperHalfPlanePi : Set (ℝ × ℝ)))
    {γ : ℝ → ℝ} (hγ : ContDiff ℝ 1 γ)
    {uL phiL AL uR phiR AR : ℝ × ℝ → ℝ}
    (huL_cd : ContDiffOn ℝ 1 uL U) (hphiL_cd : ContDiffOn ℝ 1 phiL U)
    (hAL_cd : ContDiffOn ℝ 2 AL U)
    (huR_cd : ContDiffOn ℝ 1 uR U) (hphiR_cd : ContDiffOn ℝ 1 phiR U)
    (hAR_cd : ContDiffOn ℝ 2 AR U)
    (huL_eq : Set.EqOn u uL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hphiL_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (hAL_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AL (U ∩ {p : ℝ × ℝ | p.2 < γ p.1}))
    (huR_eq : Set.EqOn u uR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hphiR_eq : Set.EqOn (fun p ↦ advectiveFlux v (u p)) phiR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    (hAR_eq : Set.EqOn (fun p ↦ diffusionPotential a (u p)) AR (U ∩ {p : ℝ × ℝ | γ p.1 < p.2}))
    {t₀ : ℝ} (ht₀ : (t₀, γ t₀) ∈ U) (hlt : uR (t₀, γ t₀) < uL (t₀, γ t₀)) :
    ∀ k ∈ Set.Icc (uR (t₀, γ t₀)) (uL (t₀, γ t₀)),
      advectiveFlux v k ≤
        (phiL (t₀, γ t₀) - t₀ * deriv (fun y ↦ AL (t₀, y)) (γ t₀)) +
          ((phiR (t₀, γ t₀) - t₀ * deriv (fun y ↦ AR (t₀, y)) (γ t₀)) -
            (phiL (t₀, γ t₀) - t₀ * deriv (fun y ↦ AL (t₀, y)) (γ t₀))) /
            (uR (t₀, γ t₀) - uL (t₀, γ t₀)) * (k - uL (t₀, γ t₀)) := by
  intro k hk
  have hw := hu.isParabolicWeakSolution hv_loc ha_loc
  have hrg := rankineHugoniot_of_isParabolicWeakSolution hw hU_open hU_sub hγ huL_cd hphiL_cd hAL_cd
    huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq ht₀
  have hol := oleinik_rev_of_isParabolicEntropySolution hu hv_loc ha_loc hU_open hU_sub hγ huL_cd
    hphiL_cd hAL_cd huR_cd hphiR_cd hAR_cd huL_eq hphiL_eq hAL_eq huR_eq hphiR_eq hAR_eq
    ht₀ hlt k hk
  have hne : uR (t₀, γ t₀) - uL (t₀, γ t₀) ≠ 0 := sub_ne_zero.mpr hlt.ne
  have hslope : ((phiR (t₀, γ t₀) - t₀ * deriv (fun y ↦ AR (t₀, y)) (γ t₀)) -
      (phiL (t₀, γ t₀) - t₀ * deriv (fun y ↦ AL (t₀, y)) (γ t₀))) /
      (uR (t₀, γ t₀) - uL (t₀, γ t₀)) = deriv γ t₀ := by
    rw [div_eq_iff hne]; linarith
  rw [hslope]; linarith

end OleinikConditions

/-! ### Concrete Burgers Shock Non-Vacuity and Selectivity Witnesses -/

section BurgersShockWitness

private lemma advectiveFlux_id_eq (k : ℝ) : advectiveFlux (fun s : ℝ ↦ s) k = k ^ 2 / 2 := by
  rw [advectiveFlux_apply]
  have hd : ∀ s : ℝ, HasDerivAt (fun x : ℝ ↦ x * x / 2) s s := fun s ↦
    (((hasDerivAt_id' s).mul (hasDerivAt_id' s)).div_const 2).congr_deriv (by ring)
  have h := intervalIntegral.integral_deriv_eq_sub
    (f := fun x : ℝ ↦ x * x / 2) (a := 0) (b := k)
    (fun s _ ↦ (hd s).differentiableAt)
    ((continuous_id : Continuous fun s : ℝ ↦ s).intervalIntegrable 0 k |>.congr
      (fun s _ ↦ (hd s).deriv.symm))
  have h' : (∫ s in (0 : ℝ)..k, deriv (fun x : ℝ ↦ x * x / 2) s) = ∫ s in (0 : ℝ)..k, s :=
    intervalIntegral.integral_congr fun s _ ↦ (hd s).deriv
  rw [← h', h]; ring

/-- Non-vacuity witness: for the inviscid Burgers velocity $v(u) = u$ and $a \equiv 0$, the
traveling shock wave $u(t, x) = \mathbf{1}_{x < t / 2}$ is a parabolic entropy solution for initial
datum $u_0(x) = \mathbf{1}_{x < 0}$. -/
theorem burgers_shock_isParabolicEntropySolution :
    IsParabolicEntropySolution (fun s : ℝ ↦ s) (fun _ ↦ 0)
      (fun x : ℝ ↦ if x < 0 then 1 else 0)
      (fun p : ℝ × ℝ ↦ if p.2 < p.1 / 2 then 1 else 0) := by
  rw [isParabolicEntropySolution_iff]
  have hm : Measurable (fun p : ℝ × ℝ ↦ if p.2 < p.1 / 2 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_snd (measurable_fst.div_const 2))
      measurable_const measurable_const
  refine ⟨memLp_top_of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p ↦ ?_),
    ?_, ?_, ?_⟩
  · split_ifs <;> norm_num
  · simp only [diffusionPotential_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero]
    exact (locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn _
  · intro k f hf_nn
    let eL : ℝ × ℝ → ℝ := fun _ ↦ |1 - k|
    let qL : ℝ × ℝ → ℝ := fun _ ↦ Real.sign (1 - k) * (1 / 2 - k ^ 2 / 2)
    let eR : ℝ × ℝ → ℝ := fun _ ↦ |0 - k|
    let qR : ℝ × ℝ → ℝ := fun _ ↦ Real.sign (0 - k) * (0 - k ^ 2 / 2)
    have hibp := integral_jump_ibp_of_pde upperHalfPlanePi.isOpen
      (γ := fun t : ℝ ↦ t / 2) (by fun_prop : ContDiff ℝ 1 (fun t : ℝ ↦ t / 2))
      (eL := eL) (qL := qL) (BL := fun _ ↦ (0 : ℝ))
      (eR := eR) (qR := qR) (BR := fun _ ↦ (0 : ℝ))
      contDiffOn_const contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const contDiffOn_const
      (fun p _ ↦ by dsimp only [eL, qL]; simp)
      (fun p _ ↦ by dsimp only [eR, qR]; simp) f.tsupport_subset
    have hbulk : ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)),
        (|(if p.2 < p.1 / 2 then (1 : ℝ) else 0) - k| * dt f p +
          Real.sign ((if p.2 < p.1 / 2 then (1 : ℝ) else 0) - k) *
            ((advectiveFlux (fun s ↦ s) (if p.2 < p.1 / 2 then (1 : ℝ) else 0) -
                advectiveFlux (fun s ↦ s) k) * dx f p +
              p.1 * (diffusionPotential (fun _ ↦ 0) (if p.2 < p.1 / 2 then (1 : ℝ) else 0) -
                diffusionPotential (fun _ ↦ 0) k) * dxx f p)) =
        ∫ p in (upperHalfPlanePi : Set (ℝ × ℝ)),
          ((if p.2 < p.1 / 2 then eL p else eR p) * dt f p +
            (if p.2 < p.1 / 2 then qL p else qR p) * dx f p +
            p.1 * (if p.2 < p.1 / 2 then (0 : ℝ) else 0) * dxx f p) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      simp only [diffusionPotential_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        intervalIntegral.integral_zero, sub_self, mul_zero, advectiveFlux_id_eq]
      split_ifs <;> simp only [eL, qL, eR, qR] <;> ring
    let c : ℝ := -(1 / 2 : ℝ) * (|0 - k| - |1 - k|) +
      (Real.sign (0 - k) * (0 - k ^ 2 / 2) - Real.sign (1 - k) * (1 / 2 - k ^ 2 / 2))
    have hc_le : c ≤ 0 := by
      dsimp only [c]
      rcases lt_trichotomy k 0 with hk0 | rfl | hk0
      · rw [zero_sub, abs_of_pos (neg_pos.mpr hk0), abs_of_pos (by linarith),
          Real.sign_of_pos (neg_pos.mpr hk0), Real.sign_of_pos (by linarith)]; ring_nf; exact le_rfl
      · simp
      · rcases lt_trichotomy k 1 with hk1 | rfl | hk1
        · rw [zero_sub, abs_of_neg (neg_neg_of_pos hk0), abs_of_pos (sub_pos.mpr hk1),
            Real.sign_of_neg (neg_neg_of_pos hk0), Real.sign_of_pos (sub_pos.mpr hk1)]
          nlinarith
        · rw [zero_sub, sub_self, abs_zero, Real.sign_zero, abs_neg, abs_one,
            Real.sign_of_neg (by norm_num)]
          norm_num
        · rw [zero_sub, abs_of_neg (neg_neg_of_pos hk0), abs_of_neg (sub_neg.mpr hk1),
            Real.sign_of_neg (neg_neg_of_pos hk0), Real.sign_of_neg (sub_neg.mpr hk1)]
          ring_nf; exact le_rfl
    have hrhs_le : ∫ t : ℝ, c * f (t, t / 2) ≤ 0 :=
      integral_nonpos_of_ae (Filter.Eventually.of_forall fun t ↦
        mul_nonpos_of_nonpos_of_nonneg hc_le (hf_nn (t, t / 2)))
    have hderiv_γ : ∀ t : ℝ, deriv (fun s : ℝ ↦ s / 2) t = 1 / 2 := fun t ↦
      ((hasDerivAt_id t).div_const 2).deriv
    rw [hbulk, hibp]
    have hcongr_c : (fun t : ℝ ↦ (-deriv (fun s : ℝ ↦ s / 2) t * (eR (t, t / 2) - eL (t, t / 2)) +
          (qR (t, t / 2) - qL (t, t / 2)) -
          t * (deriv (fun _ : ℝ ↦ (0 : ℝ)) (t / 2) - deriv (fun _ : ℝ ↦ (0 : ℝ)) (t / 2))) *
          f (t, t / 2) + t * (0 - 0) * dx f (t, t / 2)) = fun t ↦ c * f (t, t / 2) :=
      funext fun t ↦ by
        simp only [hderiv_γ t, deriv_const, eL, qL, eR, qR, c]
        ring
    rw [hcongr_c]
    linarith
  · intro c₁ c₂
    have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0 ⊓ ae volume,
        0 ≤ (∫ x in Set.Icc c₁ c₂,
          |(if x < t / 2 then (1 : ℝ) else 0) - (if x < 0 then 1 else 0)|) ∧
        (∫ x in Set.Icc c₁ c₂,
          |(if x < t / 2 then (1 : ℝ) else 0) - (if x < 0 then 1 else 0)|) ≤ t / 2 := by
      filter_upwards [Filter.mem_inf_of_left (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦
        ht)] with t ht
      refine ⟨integral_nonneg fun _ ↦ abs_nonneg _, ?_⟩
      have heq_ind : (fun x : ℝ ↦
          |(if x < t / 2 then (1 : ℝ) else 0) - (if x < 0 then 1 else 0)|) =
          (Set.Ico 0 (t / 2)).indicator (fun _ ↦ (1 : ℝ)) := funext fun x ↦ by
        by_cases hx0 : x < 0
        · have hx1 : x < t / 2 := hx0.trans (half_pos ht)
          simp [hx0, hx1]
        · have hx0_le : 0 ≤ x := not_lt.mp hx0
          by_cases hxt : x < t / 2
          · simp [hx0, hxt, Set.indicator_of_mem (Set.mem_Ico.mpr ⟨hx0_le, hxt⟩)]
          · simp [hx0, hxt]
      have hint_ind : Integrable ((Set.Ico 0 (t / 2)).indicator (fun _ ↦ (1 : ℝ))) volume :=
        (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator
          measurableSet_Ico
      rw [heq_ind]
      refine (setIntegral_le_integral hint_ind
        (Filter.Eventually.of_forall fun _ ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)).trans (le_of_eq ?_)
      rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ico_of_le (half_pos ht).le, sub_zero]
    have ht2 : Tendsto (fun t : ℝ ↦ t / 2) (𝓝[>] 0 ⊓ ae volume) (𝓝 (0 / 2)) :=
      (tendsto_id.mono_left (inf_le_left.trans nhdsWithin_le_nhds)).div_const 2
    rw [zero_div] at ht2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht2
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Application of `oleinik_rev_of_smooth` along $\gamma(t) = t / 2$ to the Burgers shock
solution `burgers_shock_isParabolicEntropySolution`. -/
theorem burgers_shock_oleinik_rev {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∀ k ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ -deriv (fun t : ℝ ↦ t / 2) t₀ * (0 - k) + advectiveFlux (fun s : ℝ ↦ s) 0 -
        t₀ * deriv (fun _ : ℝ ↦ diffusionPotential (fun _ ↦ 0) 0) (t₀ / 2) -
        advectiveFlux (fun s : ℝ ↦ s) k :=
  oleinik_rev_of_smooth burgers_shock_isParabolicEntropySolution continuous_id
    (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; exact contDiff_const)
    upperHalfPlanePi.isOpen Set.Subset.rfl (by fun_prop : ContDiff ℝ 1 (fun t : ℝ ↦ t / 2))
    contDiffOn_const contDiffOn_const
    (fun _ hp ↦ ite_eq_left_iff.mpr fun h ↦ absurd hp.2 h)
    (fun _ hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp.2.not_gt)
    ((mem_coe_upperHalfPlanePi _).mpr ht₀) zero_lt_one

/-- Simplified quadratic Oleinik chord inequality $0 \le \frac{k(1 - k)}{2}$ on $[0, 1]$ for the
Burgers shock along $x = t / 2$. -/
theorem burgers_shock_oleinik_ineq : ∀ k ∈ Set.Icc (0 : ℝ) 1, 0 ≤ k * (1 - k) / 2 := by
  intro k hk
  have h := burgers_shock_oleinik_rev zero_lt_one k hk
  have hd : deriv (fun t : ℝ ↦ t / 2) 1 = 1 / 2 := ((hasDerivAt_id (1 : ℝ)).div_const 2).deriv
  have hd0 : deriv (fun _ : ℝ ↦ diffusionPotential (fun _ ↦ 0) 0) (1 / 2 : ℝ) = 0 :=
    deriv_const _ _
  rw [hd, hd0, advectiveFlux_id_eq, advectiveFlux_id_eq] at h
  linarith

/-- Selectivity witness via `oleinik_of_smooth`: the upward jump
$u(t, x) = \mathbf{1}_{x \ge t / 2}$ cannot be a parabolic entropy solution for Burgers advection
$v(u) = u$, $a \equiv 0$, as Oleinik's condition at $k = 1 / 2$ fails. -/
theorem not_burgers_nonentropic_shock_isParabolicEntropySolution :
    ¬ IsParabolicEntropySolution (fun s : ℝ ↦ s) (fun _ ↦ 0)
      (fun x : ℝ ↦ if x < 0 then 0 else 1)
      (fun p : ℝ × ℝ ↦ if p.2 < p.1 / 2 then 0 else 1) := by
  intro hu
  have hol := oleinik_of_smooth hu continuous_id
    (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; exact contDiff_const)
    upperHalfPlanePi.isOpen Set.Subset.rfl (by fun_prop : ContDiff ℝ 1 (fun t : ℝ ↦ t / 2))
    contDiffOn_const contDiffOn_const
    (fun _ hp ↦ ite_eq_left_iff.mpr fun h ↦ absurd hp.2 h)
    (fun _ hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hp.2.not_gt)
    (t₀ := 1) ((mem_coe_upperHalfPlanePi _).mpr zero_lt_one) zero_lt_one (1 / 2) (by norm_num)
  have hd : deriv (fun t : ℝ ↦ t / 2) 1 = 1 / 2 := ((hasDerivAt_id (1 : ℝ)).div_const 2).deriv
  have hd0 : deriv (fun _ : ℝ ↦ diffusionPotential (fun _ ↦ 0) 1) (1 / 2 : ℝ) = 0 :=
    deriv_const _ _
  rw [hd, hd0, advectiveFlux_id_eq, advectiveFlux_id_eq] at hol
  norm_num at hol

end BurgersShockWitness

end Papers.arxiv_2301_13292
