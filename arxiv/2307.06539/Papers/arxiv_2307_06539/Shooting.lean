module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Cao, Xiao Chen, "Domain Wall Solution
   Arising in Abelian Higgs Model Subject to Born-Infeld Theory of Electrodynamics",
   arXiv:2307.06539 (v1), https://arxiv.org/abs/2307.06539v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06539.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Shooting Method and Existence-Uniqueness for Higgs-to-Magnetic Domain Walls

Formalization of Section 2 (a priori sign and parameter constraints, forward initial-value
problem analysis, Lemmas d.1–d.5, Proposition 2.1, and asymptotic behavior at $\pm\infty$) of
`arXiv:2307.06539v1`.

## Main declarations

- A priori bounds and energy conservation: `nonpos_of_isHiggsToMagneticWall`,
  `nonpos_of_isMagneticToMagneticWall`, `lt_four_of_isHiggsToMagneticWall`,
  `lt_four_of_isMagneticToMagneticWall`, `neg_of_isHiggsToMagneticWall`,
  `deriv_neg_of_isHiggsToMagneticWall`, `domainWallPotential_pos_of_neg`,
  `domainWallEnergy_const_of_isLocalForwardODESol`, `domainWallEnergy_const_of_isDomainWallODE`,
  `existsUnique_globalForwardODESol_of_nonpos`.
- Shooting Lemmas d.1–d.5: `shootingPos_disjoint_shootingNeg`, `shootingPos_disjoint_shootingZero`,
  `shootingNeg_disjoint_shootingZero`, `shooting_union_eq_Ici`, `isOpen_shootingPos`,
  `nonempty_shootingPos`, `zero_mem_shootingNeg`, `isOpen_shootingNeg_Ici`, `isClosed_shootingZero`,
  `nonempty_shootingZero`, `tendsto_fst_zero_of_mem_shootingZero`,
  `sq_eq_domainWallPotential_of_mem_shootingZero`, `tendsto_snd_zero_of_mem_shootingZero`,
  `subsingleton_shootingZero`, `eq_sqrt_domainWallPotential_of_mem_shootingZero`,
  `existsUnique_mem_shootingZero`.
- Proposition 2.1 and asymptotics: `existsUnique_shooting_slope_ivp`,
  `prop_2_1_shooting_existence_uniqueness`, `exists_isHiggsToMagneticWall`,
  `eq_of_isHiggsToMagneticWall_of_apply_eq`, `existsUnique_shift_of_isHiggsToMagneticWall`,
  `tendsto_deriv_atBot_of_isHiggsToMagneticWall`, `tendsto_deriv_atTop_of_isHiggsToMagneticWall`,
  `tendsto_second_deriv_atTop_of_isHiggsToMagneticWall`.

## Source correspondence

- `main.tex` (`arXiv:2307.06539v1`), Section 2:
  equations (2.4)–(2.8), Lemmas d.1–d.5, and Proposition 2.1.

## Formalization Notes

- In equations (2.4) and (2.5), the initial condition is printed as $u(0) = a > 0$ rather than
  $u(0) = -a < 0$; this formalization uses $u(0) = -a < 0$.
- In equation (2.8), $\lim_{x \to \infty} u''(x)$ is written as $-\infty$, whereas
  $\lim_{x \to \infty} u''(x) = -2 / \sqrt{4 - \beta}$.
-/

public section

namespace Papers.arxiv_2307_06539

open Set Filter Topology MeasureTheory intervalIntegral
open scoped NNReal

/-! ### 0. Internal Calculus and Trajectory Helpers -/

private lemma linear_upper_of_hasDerivWithinAt_le {f f' : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hle : ∀ t ∈ Ioo a b, f' t ≤ c) : f b ≤ f a + c * (b - a) := by
  have h0 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (hcont.sub (continuous_id.const_mul c).continuousOn)
    (fun t ht ↦ by
      rw [interior_Icc] at ht
      exact ((hderiv t ht).mono interior_subset).sub
        (by simpa using ((hasDerivAt_id' t).const_mul c).hasDerivWithinAt))
    (fun t ht ↦ by rw [interior_Icc] at ht; linarith [hle t ht])
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only [Pi.sub_apply, id_eq] at h0; linarith

private lemma linear_lower_of_hasDerivWithinAt_ge {f f' : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hge : ∀ t ∈ Ioo a b, c ≤ f' t) : f a + c * (b - a) ≤ f b := by
  have h0 := linear_upper_of_hasDerivWithinAt_le (f := fun t ↦ -f t) (f' := fun t ↦ -f' t)
    (c := -c) hab hcont.neg (fun t ht ↦ (hderiv t ht).neg) (fun t ht ↦ by linarith [hge t ht])
  linarith

private lemma tendsto_atBot_of_linear_upper {f : ℝ → ℝ} (a c : ℝ) (hc : 0 < c)
    (hle : ∀ t ≥ (0 : ℝ), f t ≤ a - c * t) : Tendsto f atTop atBot := by
  rw [tendsto_atBot]; intro R; rw [eventually_atTop]
  refine ⟨max 0 ((max (a - R) 0 + 1) / c), fun t ht ↦ ?_⟩
  have hm := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans ht) hc.le
  rw [mul_div_cancel₀ _ hc.ne'] at hm
  linarith [hle t ((le_max_left _ _).trans ht), le_max_left (a - R) 0]

private lemma exists_gt_of_hasDerivWithinAt_Ici_pos {f : ℝ → ℝ} {t T' d : ℝ}
    (htT' : t < T') (hd : HasDerivWithinAt f d (Ici t) t) (hd_pos : 0 < d) :
    ∃ s ∈ Ioo t T', f t < f s := by
  have hsl : Tendsto (slope f t) (𝓝[>] t) (𝓝 d) := by
    have hdiff : Ici t \ {t} = Ioi t := by ext; simp [lt_iff_le_and_ne]
    simpa [hdiff] using hasDerivWithinAt_iff_tendsto_slope.mp hd
  obtain ⟨s, hsl_s, hs_mem⟩ :=
    ((hsl.eventually (Ioi_mem_nhds hd_pos)).and (Ioo_mem_nhdsGT htT')).exists
  rw [slope_def_field] at hsl_s
  have hnum := (div_pos_iff_of_pos_right (sub_pos.mpr hs_mem.1)).mp hsl_s
  exact ⟨s, hs_mem, by linarith⟩

private lemma exists_lt_of_hasDerivWithinAt_Ici_neg {f : ℝ → ℝ} {t T' d : ℝ}
    (htT' : t < T') (hd : HasDerivWithinAt f d (Ici t) t) (hd_neg : d < 0) :
    ∃ s ∈ Ioo t T', f s < f t := by
  obtain ⟨s, hs, hlt⟩ := exists_gt_of_hasDerivWithinAt_Ici_pos htT' hd.neg (neg_pos.mpr hd_neg)
  exact ⟨s, hs, neg_lt_neg_iff.mp hlt⟩

private lemma hasDerivWithinAt_fst_of_sol {β : ℝ} {x₀ : ℝ × ℝ} {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (domainWallField β) (domainWallPhaseDomain β) x₀ T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ (x s).1) (x t).2 (Icc 0 T) t := by
  have h := hx.hasDerivWithinAt ht; rw [domainWallField_apply] at h
  simpa using h.hasFDerivWithinAt.fst.hasDerivWithinAt

private lemma hasDerivWithinAt_snd_of_sol {β : ℝ} {x₀ : ℝ × ℝ} {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (domainWallField β) (domainWallPhaseDomain β) x₀ T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s ↦ (x s).2) (domainWallRHS β (x t).1) (Icc 0 T) t := by
  have h := hx.hasDerivWithinAt ht; rw [domainWallField_apply] at h
  simpa using h.hasFDerivWithinAt.snd.hasDerivWithinAt

private lemma isClosed_Icc_inter_le {g : ℝ → ℝ} {a b c : ℝ} (hg : ContinuousOn g (Icc a b)) :
    IsClosed {t ∈ Icc a b | g t ≤ c} :=
  hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic

private lemma isClosed_Icc_inter_ge {g : ℝ → ℝ} {a b c : ℝ} (hg : ContinuousOn g (Icc a b)) :
    IsClosed {t ∈ Icc a b | c ≤ g t} :=
  hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici

private lemma exists_min_of_isClosed_Icc {a b : ℝ} {P : ℝ → Prop}
    (hclosed : IsClosed {t ∈ Icc a b | P t}) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc a b) (hPs₀ : P s₀) :
    ∃ tstar ∈ Icc a b, P tstar ∧ ∀ t ∈ Ico a tstar, ¬ P t := by
  have hmem := hclosed.csInf_mem ⟨s₀, hs₀, hPs₀⟩ ⟨a, fun _ h ↦ h.1.1⟩
  exact ⟨sInf {t ∈ Icc a b | P t}, hmem.1, hmem.2, fun t ht hPt ↦
    (not_le_of_gt ht.2) (csInf_le ⟨a, fun _ h ↦ h.1.1⟩ ⟨⟨ht.1, ht.2.le.trans hmem.1.2⟩, hPt⟩)⟩

private lemma sol_fst_le_of_snd_le {β : ℝ} {x₀ : ℝ × ℝ} {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (domainWallField β) (domainWallPhaseDomain β) x₀ T x)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hle : ∀ s ∈ Ioo a b, (x s).2 ≤ c) : (x b).1 ≤ (x a).1 + c * (b - a) :=
  linear_upper_of_hasDerivWithinAt_le hab
    (continuous_fst.comp_continuousOn (hx.continuousOn.mono (Icc_subset_Icc ha hb)))
    (fun _ hs ↦ (hasDerivWithinAt_fst_of_sol hx ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩).mono
      (Icc_subset_Icc ha hb)) hle

private lemma sol_fst_ge_of_snd_ge {β : ℝ} {x₀ : ℝ × ℝ} {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (domainWallField β) (domainWallPhaseDomain β) x₀ T x)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hge : ∀ s ∈ Ioo a b, c ≤ (x s).2) : (x a).1 + c * (b - a) ≤ (x b).1 :=
  linear_lower_of_hasDerivWithinAt_ge hab
    (continuous_fst.comp_continuousOn (hx.continuousOn.mono (Icc_subset_Icc ha hb)))
    (fun _ hs ↦ (hasDerivWithinAt_fst_of_sol hx ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩).mono
      (Icc_subset_Icc ha hb)) hge

private lemma sol_snd_le_of_rhs_le {β : ℝ} {x₀ : ℝ × ℝ} {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (domainWallField β) (domainWallPhaseDomain β) x₀ T x)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hle : ∀ s ∈ Ioo a b, domainWallRHS β (x s).1 ≤ c) : (x b).2 ≤ (x a).2 + c * (b - a) :=
  linear_upper_of_hasDerivWithinAt_le hab
    (continuous_snd.comp_continuousOn (hx.continuousOn.mono (Icc_subset_Icc ha hb)))
    (fun _ hs ↦ (hasDerivWithinAt_snd_of_sol hx ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩).mono
      (Icc_subset_Icc ha hb)) hle

private lemma sol_snd_ge_of_rhs_ge {β : ℝ} {x₀ : ℝ × ℝ} {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (domainWallField β) (domainWallPhaseDomain β) x₀ T x)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hge : ∀ s ∈ Ioo a b, c ≤ domainWallRHS β (x s).1) : (x a).2 + c * (b - a) ≤ (x b).2 :=
  linear_lower_of_hasDerivWithinAt_ge hab
    (continuous_snd.comp_continuousOn (hx.continuousOn.mono (Icc_subset_Icc ha hb)))
    (fun _ hs ↦ (hasDerivWithinAt_snd_of_sol hx ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩).mono
      (Icc_subset_Icc ha hb)) hge

private lemma hasDerivAt_second_deriv_nonpos_of_isLocalMax {f f' f'' : ℝ → ℝ} {x₀ : ℝ}
    (hmax : IsLocalMax f x₀) (hf : ∀ᶠ x in 𝓝 x₀, HasDerivAt f (f' x) x)
    (hf' : HasDerivAt f' (f'' x₀) x₀) : f'' x₀ ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hf'_zero : f' x₀ = 0 := hmax.hasDerivAt_eq_zero hf.self_of_nhds
  have hsl : Tendsto (slope f' x₀) (𝓝[>] x₀) (𝓝 (f'' x₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hf').mono_left
      (nhdsWithin_mono x₀ (s := Ioi x₀) fun _ h ↦ ne_of_gt h)
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (((hsl.eventually (Ioi_mem_nhds hpos)).and (nhdsWithin_le_nhds hf)).and
      (nhdsWithin_le_nhds hmax))
  have hxb : x₀ < b := hb
  let x₁ : ℝ := (x₀ + b) / 2
  have hx₁_mem : x₁ ∈ Ioo x₀ b := ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hx₁_mem.1
    (fun y hy ↦ (eq_or_lt_of_le hy.1).elim
      (fun h ↦ h ▸ hf.self_of_nhds.continuousAt.continuousWithinAt)
      (fun h ↦ (hsub ⟨h, hy.2.trans_lt hx₁_mem.2⟩).1.2.continuousAt.continuousWithinAt))
    (fun y hy ↦ (hsub ⟨hy.1, hy.2.trans hx₁_mem.2⟩).1.2)
  have hc_sl := (hsub ⟨hc.1, hc.2.trans hx₁_mem.2⟩).1.1
  rw [slope_def_field, hf'_zero, sub_zero] at hc_sl
  have hfc_pos : 0 < f' c := (div_pos_iff_of_pos_right (sub_pos.mpr hc.1)).mp hc_sl
  have hnum := (div_pos_iff_of_pos_right (sub_pos.mpr hx₁_mem.1)).mp (hslope ▸ hfc_pos)
  linarith [(hsub hx₁_mem).2]

private lemma tendsto_bornInfeldRadical_atBot (β : ℝ) :
    Tendsto (bornInfeldRadical β) atBot (𝓝 (1 - β / 4)) := by
  have hnum : Tendsto (fun s : ℝ ↦ Real.exp s - 1) atBot (𝓝 (-1)) := by
    simpa using Real.tendsto_exp_atBot.sub tendsto_const_nhds
  have h1 : Tendsto (fun s : ℝ ↦ 1 - (β / 4) * (Real.exp s - 1) ^ 2) atBot
      (𝓝 (1 - (β / 4) * (-1) ^ 2)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (hnum.pow 2))
  rw [show (1 : ℝ) - (β / 4) * (-1 : ℝ) ^ 2 = 1 - β / 4 by ring] at h1
  exact h1.congr fun s ↦ (bornInfeldRadical_apply β s).symm

private lemma tendsto_domainWallRHS_atBot {β : ℝ} (hβ : β < 4) :
    Tendsto (domainWallRHS β) atBot (𝓝 (-2 / Real.sqrt (4 - β))) := by
  have hnum : Tendsto (fun s : ℝ ↦ Real.exp s - 1) atBot (𝓝 (-1)) := by
    simpa using Real.tendsto_exp_atBot.sub tendsto_const_nhds
  have hdiv := hnum.div (Real.continuous_sqrt.tendsto _ |>.comp (tendsto_bornInfeldRadical_atBot β))
    (Real.sqrt_pos.mpr (by linarith : 0 < 1 - β / 4)).ne'
  have hlim_eq : (-1 : ℝ) / Real.sqrt (1 - β / 4) = -2 / Real.sqrt (4 - β) := by
    rw [show (1 : ℝ) - β / 4 = (4 - β) / 4 by ring, Real.sqrt_div (by linarith),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < 4 - β)).ne']
  rw [hlim_eq] at hdiv
  exact hdiv.congr fun s ↦ (domainWallRHS_apply β s).symm

private lemma isDomainWallODE_shift {β : ℝ} {u : ℝ → ℝ} (hode : IsDomainWallODE β u) (τ : ℝ) :
    IsDomainWallODE β (fun t ↦ u (t + τ)) := by
  rw [isDomainWallODE_def] at hode ⊢
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s ↦ u (s + τ)) (deriv u (t + τ)) t := fun t ↦ by
    simpa [Function.comp_def] using ((hode (t + τ)).2.1).comp t ((hasDerivAt_id' t).add_const τ)
  have hdu : deriv (fun s ↦ u (s + τ)) = fun s ↦ deriv u (s + τ) := funext fun t ↦ (hd1 t).deriv
  refine fun t ↦ ⟨(hode (t + τ)).1, by rw [hdu]; exact hd1 t, ?_⟩
  rw [hdu]
  simpa [Function.comp_def] using ((hode (t + τ)).2.2).comp t ((hasDerivAt_id' t).add_const τ)

private lemma isHiggsToMagneticWall_shift {β : ℝ} {u : ℝ → ℝ}
    (hu : IsHiggsToMagneticWall β u) (τ : ℝ) :
    IsHiggsToMagneticWall β (fun t ↦ u (t + τ)) := by
  rw [isHiggsToMagneticWall_def] at hu ⊢
  exact ⟨isDomainWallODE_shift hu.1 τ,
    hu.2.1.comp (tendsto_id.atBot_add tendsto_const_nhds),
    hu.2.2.comp (tendsto_id.atTop_add tendsto_const_nhds)⟩

/-! ### 1. A Priori Sign Bounds, Parameter Necessity, and First-Integral Conservation -/

private lemma pos_diverge_forward_of_isDomainWallODE {β : ℝ} {u : ℝ → ℝ}
    (hode : IsDomainWallODE β u) (hu0 : 0 < u 0) (hdu0 : 0 ≤ deriv u 0)
    (t : ℝ) (ht : 0 ≤ t) : u 0 ≤ u t := by
  rw [isDomainWallODE_def] at hode
  have hstep : ∀ s ≥ (0 : ℝ), (∀ r ∈ Ioo 0 s, 0 < u r) → u 0 ≤ u s := fun s hs hpos ↦ by
    have hdu : ∀ r ∈ Ioo 0 s, 0 ≤ deriv u r := fun r hr ↦ by
      have h0 := linear_lower_of_hasDerivWithinAt_ge (f' := fun z ↦ domainWallRHS β (u z))
        (c := 0) hr.1.le (fun z _ ↦ (hode z).2.2.continuousAt.continuousWithinAt)
        (fun z _ ↦ (hode z).2.2.hasDerivWithinAt)
        (fun z hz ↦ (domainWallRHS_pos (hode z).1 (hpos z ⟨hz.1, hz.2.trans hr.2⟩)).le)
      linarith
    have h0 := linear_lower_of_hasDerivWithinAt_ge (f' := deriv u) (c := 0) hs
      (fun z _ ↦ (hode z).2.1.continuousAt.continuousWithinAt)
      (fun z _ ↦ (hode z).2.1.hasDerivWithinAt) hdu
    linarith
  refine hstep t ht fun s hs ↦ ?_
  by_contra hle; push Not at hle
  obtain ⟨tstar, htstar_mem, htstar_le, hlt_star⟩ := exists_min_of_isClosed_Icc
    (isClosed_Icc_inter_le fun z _ ↦ (hode z).2.1.continuousAt.continuousWithinAt)
    (Ioo_subset_Icc_self hs) hle
  have h1 := hstep tstar htstar_mem.1 fun r hr ↦ not_le.mp (hlt_star r ⟨hr.1.le, hr.2⟩)
  linarith

private lemma nonpos_of_isDomainWallODE_eventually_le {β : ℝ} {u : ℝ → ℝ}
    (hode : IsDomainWallODE β u)
    (hbot : ∀ ε > (0 : ℝ), ∀ᶠ x in atBot, u x < ε)
    (htop : ∀ ε > (0 : ℝ), ∀ᶠ x in atTop, u x < ε) (x : ℝ) : u x ≤ 0 := by
  by_contra hpos; push Not at hpos
  let v : ℝ → ℝ := fun t ↦ u (t + x)
  have hv_ode : IsDomainWallODE β v := isDomainWallODE_shift hode x
  have hv0 : 0 < v 0 := by simpa [v] using hpos
  rcases le_total 0 (deriv v 0) with hdu_nn | hdu_neg
  · obtain ⟨R, hR⟩ := eventually_atTop.mp
      ((tendsto_id.atTop_add (tendsto_const_nhds (x := x))).eventually (htop (v 0) hv0))
    have hge := pos_diverge_forward_of_isDomainWallODE hv_ode hv0 hdu_nn
      (max R 0) (le_max_right _ _)
    have hlt : v (max R 0) < v 0 := by simpa [v] using hR (max R 0) (le_max_left _ _)
    linarith
  · let w : ℝ → ℝ := fun t ↦ v (-t)
    have hode' := (isDomainWallODE_def β v).mp hv_ode
    have hd1 : ∀ t : ℝ, HasDerivAt w (-deriv v (-t)) t := fun t ↦ by
      simpa [w, Function.comp_def] using ((hode' (-t)).2.1).comp t (hasDerivAt_neg t)
    have hdw : deriv w = fun t ↦ -deriv v (-t) := funext fun t ↦ (hd1 t).deriv
    have hw_ode : IsDomainWallODE β w := by
      rw [isDomainWallODE_def]; intro t
      refine ⟨(hode' (-t)).1, by rw [hdw]; exact hd1 t, ?_⟩
      rw [hdw]
      have h : HasDerivAt (fun s ↦ deriv v (-s)) (-domainWallRHS β (v (-t))) t := by
        simpa [Function.comp_def] using ((hode' (-t)).2.2).comp t (hasDerivAt_neg t)
      exact h.neg.congr_deriv (by ring)
    have hdw0 : 0 ≤ deriv w 0 := by rw [hdw]; simp only [neg_zero]; linarith
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      (((tendsto_id.atBot_add (tendsto_const_nhds (x := x))).comp
        tendsto_neg_atTop_atBot).eventually (hbot (v 0) hv0))
    have hge := pos_diverge_forward_of_isDomainWallODE hw_ode (by simpa [w] using hv0) hdw0
      (max R 0) (le_max_right _ _)
    have hlt : u (-max R 0 + x) < u x := by simpa [v] using hR (max R 0) (le_max_left _ _)
    dsimp only [w, v] at hge; simp only [neg_zero, zero_add] at hge; linarith

/-- Any global solution of (2.1) with Higgs-to-magnetic boundary conditions (2.2) satisfies
$u(x) \le 0$ for all $x \in \mathbb{R}$. -/
theorem nonpos_of_isHiggsToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hu : IsHiggsToMagneticWall β u) (x : ℝ) : u x ≤ 0 := by
  rw [isHiggsToMagneticWall_def] at hu
  exact nonpos_of_isDomainWallODE_eventually_le hu.1
    (fun _ hε ↦ hu.2.1.eventually (Iio_mem_nhds hε))
    (fun ε _ ↦ hu.2.2.eventually (eventually_lt_atBot ε)) x

/-- Any global solution of (2.1) with magnetic-to-magnetic boundary conditions (2.3) satisfies
$u(x) \le 0$ for all $x \in \mathbb{R}$. -/
theorem nonpos_of_isMagneticToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hu : IsMagneticToMagneticWall β u) (x : ℝ) : u x ≤ 0 := by
  rw [isMagneticToMagneticWall_def] at hu
  exact nonpos_of_isDomainWallODE_eventually_le hu.1
    (fun ε _ ↦ hu.2.1.eventually (eventually_lt_atBot ε))
    (fun ε _ ↦ hu.2.2.eventually (eventually_lt_atBot ε)) x

private lemma not_isDomainWallODE_four_of_tendsto_atTop_atBot {u : ℝ → ℝ}
    (hode : IsDomainWallODE 4 u) (htop : Tendsto u atTop atBot) : False := by
  rw [isDomainWallODE_def] at hode
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (htop.eventually (eventually_le_atBot (-Real.log 2)))
  have hRHS_bound : ∀ x ≥ R₁, domainWallRHS 4 (u x) ≤ -(1 / 4 : ℝ) * Real.exp (-u x / 2) := by
    intro x hx; set s := u x
    have hexp_le : Real.exp s ≤ 1 / 2 := by
      have h1 := Real.exp_le_exp.mpr (hR₁ x hx)
      rw [Real.exp_neg, Real.exp_log zero_lt_two] at h1; linarith
    have hrad_pos : 0 < bornInfeldRadical 4 s := (hode x).1
    have hrad_le : bornInfeldRadical 4 s ≤ 2 * Real.exp s := by
      rw [bornInfeldRadical_apply]; have := Real.exp_pos s; nlinarith
    have hsqrt_le : Real.sqrt (bornInfeldRadical 4 s) ≤ 2 * Real.exp (s / 2) := by
      have hsq : Real.sqrt (bornInfeldRadical 4 s) ^ 2 ≤ (2 * Real.exp (s / 2)) ^ 2 := by
        rw [Real.sq_sqrt hrad_pos.le, mul_pow, ← Real.exp_nat_mul]; ring_nf; linarith
      have h1 := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by positivity)] at h1
    have hsqrt_pos : 0 < Real.sqrt (bornInfeldRadical 4 s) := Real.sqrt_pos.mpr hrad_pos
    rw [domainWallRHS_apply]
    have h1 := div_le_div_of_nonneg_right (by linarith : Real.exp s - 1 ≤ -(1 / 2)) hsqrt_pos.le
    have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 2) hsqrt_pos hsqrt_le
    have h3 : (1 / 2 : ℝ) / (2 * Real.exp (s / 2)) = (1 / 4 : ℝ) * Real.exp (-s / 2) := by
      rw [show Real.exp (-s / 2) = (Real.exp (s / 2))⁻¹ by rw [← Real.exp_neg]; ring_nf]; ring
    linarith [neg_div (Real.sqrt (bornInfeldRadical 4 s)) (1 / 2 : ℝ)]
  obtain ⟨x₁, hx₁R, hdu₁⟩ : ∃ x₁ ≥ R₁, deriv u x₁ < 0 := by
    by_contra hall; push Not at hall
    have hmono : MonotoneOn u (Ici R₁) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici R₁)
      (fun y _ ↦ (hode y).2.1.continuousAt.continuousWithinAt)
      (fun y _ ↦ (hode y).2.1.hasDerivWithinAt) (fun y hy ↦ hall y (interior_Ici.subset hy).le)
    obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp (htop.eventually (eventually_le_atBot (u R₁ - 1)))
    linarith [hmono le_rfl (le_max_left R₁ R₂) (le_max_left R₁ R₂),
      hR₂ (max R₁ R₂) (le_max_right R₁ R₂)]
  have hdu_neg : ∀ x ≥ x₁, deriv u x < 0 := fun x hx ↦ (eq_or_lt_of_le hx).elim
    (fun h ↦ h ▸ hdu₁) fun hlt ↦ by
      have h0 := linear_upper_of_hasDerivWithinAt_le (f' := fun y ↦ domainWallRHS 4 (u y))
        (c := 0) hlt.le (fun y _ ↦ (hode y).2.2.continuousAt.continuousWithinAt)
        (fun y _ ↦ (hode y).2.2.hasDerivWithinAt) (fun y hy ↦
          (hRHS_bound y (hx₁R.trans hy.1.le)).trans
            (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le))
      linarith
  let G : ℝ → ℝ := fun x ↦ (deriv u x) ^ 2 - Real.exp (-u x / 2)
  have hG_deriv : ∀ x : ℝ, HasDerivAt G
      (2 * deriv u x * domainWallRHS 4 (u x) +
        (1 / 2 : ℝ) * deriv u x * Real.exp (-u x / 2)) x := fun x ↦ by
    have hsq_fn : (fun y ↦ (deriv u y) ^ 2) = deriv u ^ 2 := rfl
    have hd1 : HasDerivAt (fun y ↦ (deriv u y) ^ 2) (2 * deriv u x * domainWallRHS 4 (u x)) x := by
      rw [hsq_fn]; simpa [mul_assoc] using (hode x).2.2.pow 2
    have hd2 : HasDerivAt (fun y ↦ Real.exp (-u y / 2))
        (-(1 / 2 : ℝ) * deriv u x * Real.exp (-u x / 2)) x :=
      (by simpa [neg_div] using (hode x).2.1.neg.div_const 2 :
        HasDerivAt (fun y ↦ -u y / 2) (-deriv u x / 2) x).exp.congr_deriv (by ring)
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hG_mono : MonotoneOn G (Ici x₁) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici x₁)
    (fun y _ ↦ (hG_deriv y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (hG_deriv y).hasDerivWithinAt) (fun y hy ↦ by
      have hyx₁ : x₁ ≤ y := (interior_Ici.subset hy).le
      nlinarith [hdu_neg y hyx₁, hRHS_bound y (hx₁R.trans hyx₁)])
  let B : ℝ := max (|G x₁| + 1) 1
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp
    (htop.eventually (eventually_le_atBot (-2 * Real.log (2 * B))))
  let x₃ : ℝ := max x₁ x₂
  have hx₃_ge : x₁ ≤ x₃ := le_max_left _ _
  have hexp_ge : 2 * B ≤ Real.exp (-u x₃ / 2) := by
    have h1 := Real.exp_le_exp.mpr
      (by linarith [hx₂ x₃ (le_max_right _ _)] : Real.log (2 * B) ≤ -u x₃ / 2)
    rwa [Real.exp_log (by positivity)] at h1
  have hsq_ge : ∀ x ≥ x₃, (1 / 2 : ℝ) * Real.exp (-u x / 2) ≤ (deriv u x) ^ 2 := fun x hx ↦ by
    have hGx : G x₃ ≤ G x := hG_mono hx₃_ge (hx₃_ge.trans hx) hx
    have hG13 : G x₁ ≤ G x₃ := hG_mono le_rfl hx₃_ge hx₃_ge
    have hux : u x ≤ u x₃ := (eq_or_lt_of_le hx).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ by
      have h0 := linear_upper_of_hasDerivWithinAt_le (f' := deriv u) (c := 0) hlt.le
        (fun y _ ↦ (hode y).2.1.continuousAt.continuousWithinAt)
        (fun y _ ↦ (hode y).2.1.hasDerivWithinAt)
        (fun y hy ↦ (hdu_neg y (hx₃_ge.trans hy.1.le)).le)
      linarith
    have hexpx : 2 * B ≤ Real.exp (-u x / 2) := hexp_ge.trans (Real.exp_le_exp.mpr (by linarith))
    dsimp only [G] at hGx hG13; linarith [neg_abs_le (G x₁), le_max_left (|G x₁| + 1) 1]
  let H : ℝ → ℝ := fun x ↦ Real.exp (u x / 4)
  let c₀ : ℝ := Real.sqrt (1 / 2) / 4
  have hc₀_pos : 0 < c₀ := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  let x₄ : ℝ := x₃ + H x₃ / c₀ + 1
  have hHx₄ : H x₄ ≤ H x₃ + (-c₀) * (x₄ - x₃) := by
    refine linear_upper_of_hasDerivWithinAt_le
      (by have := div_pos (Real.exp_pos (u x₃ / 4)) hc₀_pos; linarith)
      (fun y _ ↦ ((hode y).2.1.div_const 4).exp.continuousAt.continuousWithinAt)
      (fun y _ ↦ ((hode y).2.1.div_const 4).exp.hasDerivWithinAt) (fun y hy ↦ ?_)
    have hduy : deriv u y < 0 := hdu_neg y (hx₃_ge.trans hy.1.le)
    have hsq := hsq_ge y hy.1.le
    rw [show (1 / 2 : ℝ) * Real.exp (-u y / 2) = (Real.sqrt (1 / 2) * Real.exp (-u y / 4)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]; ring_nf] at hsq
    have hneg_le : Real.sqrt (1 / 2) * Real.exp (-u y / 4) ≤ -deriv u y := by
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_pos (by positivity), abs_of_neg hduy] at habs
    have hprod := mul_le_mul_of_nonneg_left hneg_le (Real.exp_pos (u y / 4)).le
    have hsimp : Real.exp (u y / 4) * (Real.sqrt (1 / 2) * Real.exp (-u y / 4)) =
        Real.sqrt (1 / 2) := by
      rw [mul_left_comm, ← Real.exp_add]; ring_nf; simp
    rw [hsimp] at hprod; dsimp only [c₀]; linarith
  have hmul : (-c₀) * (x₄ - x₃) = -H x₃ - c₀ := by
    dsimp only [x₄]; rw [show -c₀ * (x₃ + H x₃ / c₀ + 1 - x₃) = -(c₀ * (H x₃ / c₀)) - c₀ by ring,
      mul_div_cancel₀ _ hc₀_pos.ne']
  linarith [Real.exp_pos (u x₄ / 4)]

/-- Any global solution of (2.1) with $u(+\infty) = -\infty$ requires $\beta < 4$. -/
theorem lt_four_of_isDomainWallODE_tendsto_atBot {β : ℝ} {u : ℝ → ℝ}
    (hode : IsDomainWallODE β u) (htop : Tendsto u atTop atBot) : β < 4 := by
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with rfl | hgt
  · exact not_isDomainWallODE_four_of_tendsto_atTop_atBot hode htop
  · rw [isDomainWallODE_def] at hode
    have hlim := (tendsto_bornInfeldRadical_atBot β).comp htop
    have hnonneg : 0 ≤ 1 - β / 4 := ge_of_tendsto' hlim fun x ↦ (hode x).1.le
    linarith

/-- Every Higgs-to-magnetic domain wall requires $\beta < 4$. -/
theorem lt_four_of_isHiggsToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hu : IsHiggsToMagneticWall β u) : β < 4 := by
  rw [isHiggsToMagneticWall_def] at hu
  exact lt_four_of_isDomainWallODE_tendsto_atBot hu.1 hu.2.2

/-- Every magnetic-to-magnetic domain wall requires $\beta < 4$. -/
theorem lt_four_of_isMagneticToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hu : IsMagneticToMagneticWall β u) : β < 4 := by
  rw [isMagneticToMagneticWall_def] at hu
  exact lt_four_of_isDomainWallODE_tendsto_atBot hu.1 hu.2.2

/-- Every Higgs-to-magnetic domain wall satisfies $u(x) < 0$ for all $x \in \mathbb{R}$. -/
theorem neg_of_isHiggsToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hu : IsHiggsToMagneticWall β u) (x : ℝ) : u x < 0 := by
  refine lt_of_le_of_ne (nonpos_of_isHiggsToMagneticWall hu x) ?_
  intro hux0
  have hu_copy := hu; rw [isHiggsToMagneticWall_def, isDomainWallODE_def] at hu
  have hmax : IsMaxOn u univ x := fun y _ ↦ by
    rw [hux0]; exact nonpos_of_isHiggsToMagneticWall hu_copy y
  have hdu0 : deriv u x = 0 := (hmax.isLocalMax univ_mem).hasDerivAt_eq_zero (hu.1 x).2.1
  let X : ℝ → ℝ × ℝ := fun t ↦ (u (t + x), deriv u (t + x))
  have hX : ODE.IsGlobalODESol (domainWallField β) (domainWallPhaseDomain β) (0, 0) X := by
    refine ⟨by simp [X, hux0, hdu0],
      fun t ↦ mem_domainWallPhaseDomain_iff.mpr (hu.1 (t + x)).1, fun t ↦ ?_⟩
    rw [domainWallField_apply]
    have h1 : HasDerivAt (fun s ↦ u (s + x)) (deriv u (t + x)) t := by
      simpa [Function.comp_def] using ((hu.1 (t + x)).2.1).comp t ((hasDerivAt_id' t).add_const x)
    have h2 : HasDerivAt (fun s ↦ deriv u (s + x)) (domainWallRHS β (u (t + x))) t := by
      simpa [Function.comp_def] using ((hu.1 (t + x)).2.2).comp t ((hasDerivAt_id' t).add_const x)
    exact h1.prodMk h2
  have h0 : ODE.IsGlobalODESol (domainWallField β) (domainWallPhaseDomain β) (0, 0)
      (fun _ ↦ (0, 0)) :=
    ⟨rfl, fun _ ↦ by simp [mem_domainWallPhaseDomain_iff], fun _ ↦ by
      rw [domainWallField_apply, show domainWallRHS β 0 = 0 by simp]
      exact hasDerivAt_const _ ((0 : ℝ), (0 : ℝ))⟩
  have heq := ODE.eqOn_univ_of_locallyLipschitzOn (locallyLipschitzOn_domainWallField β) hX h0
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hu.2.2.eventually (eventually_le_atBot (-1)))
  have h0_eq : u ((R - x) + x) = 0 := congrArg Prod.fst (heq (mem_univ (R - x)))
  rw [sub_add_cancel] at h0_eq; linarith [hR R le_rfl]

/-- Every Higgs-to-magnetic domain wall is strictly decreasing
($u'(x) < 0$ for all $x \in \mathbb{R}$). -/
theorem deriv_neg_of_isHiggsToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hu : IsHiggsToMagneticWall β u) (x : ℝ) : deriv u x < 0 := by
  have hβ : β < 4 := lt_four_of_isHiggsToMagneticWall hu
  have huneg := neg_of_isHiggsToMagneticWall hu
  rw [isHiggsToMagneticWall_def, isDomainWallODE_def] at hu
  have hanti : StrictAnti (deriv u) := strictAnti_of_deriv_neg fun y ↦ by
    rw [(hu.1 y).2.2.deriv]; exact domainWallRHS_neg hβ (huneg y)
  by_contra hnonneg; push Not at hnonneg
  obtain ⟨R, hR⟩ := eventually_atBot.mp (hu.2.1.eventually (Ioi_mem_nhds (huneg x)))
  let y : ℝ := min R (x - 1)
  have hyx : y < x := (min_le_right _ _).trans_lt (by linarith)
  have h0 := linear_lower_of_hasDerivWithinAt_ge (f' := deriv u) (c := 0) hyx.le
    (fun z _ ↦ (hu.1 z).2.1.continuousAt.continuousWithinAt)
    (fun z _ ↦ (hu.1 z).2.1.hasDerivWithinAt)
    (fun z hz ↦ (hnonneg.trans_lt (hanti hz.2)).le)
  linarith [hR y (min_le_left _ _)]

/-- Uniform bound on $|F_\beta(u)|$ across $\{u \le 0\}$ for $\beta < 4$. -/
theorem abs_domainWallRHS_le_of_nonpos {β u : ℝ} (hβ : β < 4) (hu : u ≤ 0) :
    |domainWallRHS β u| ≤ (Real.sqrt (min 1 (1 - β / 4)))⁻¹ := by
  rw [domainWallRHS_apply, abs_div,
    abs_of_pos (Real.sqrt_pos.mpr (bornInfeldRadical_pos_of_nonpos hβ hu))]
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hexp_le : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu
  have habs_num : |Real.exp u - 1| ≤ 1 := by rw [abs_of_nonpos (by linarith)]; linarith
  have hmin_pos : 0 < Real.sqrt (min 1 (1 - β / 4)) :=
    Real.sqrt_pos.mpr (lt_min zero_lt_one (by linarith))
  calc |Real.exp u - 1| / Real.sqrt (bornInfeldRadical β u)
    _ ≤ 1 / Real.sqrt (bornInfeldRadical β u) :=
        div_le_div_of_nonneg_right habs_num (Real.sqrt_nonneg _)
    _ ≤ 1 / Real.sqrt (min 1 (1 - β / 4)) :=
        div_le_div_of_nonneg_left zero_le_one hmin_pos
          (Real.sqrt_le_sqrt (bornInfeldRadical_ge_min hu))
    _ = (Real.sqrt (min 1 (1 - β / 4)))⁻¹ := one_div _

private lemma continuousOn_domainWallRHS_Iic {β : ℝ} (hβ : β < 4) :
    ContinuousOn (domainWallRHS β) (Iic 0) :=
  fun _ hs ↦ (hasDerivAt_domainWallRHS (bornInfeldRadical_pos_of_nonpos hβ hs)).continuousAt
    |>.continuousWithinAt

/-- Strict positivity of $W_\beta(u) = \int_0^u 2 F_\beta(s)\,ds$ for $\beta < 4$ and $u < 0$. -/
theorem domainWallPotential_pos_of_neg {β u : ℝ} (hβ : β < 4) (hu : u < 0) :
    0 < domainWallPotential β u := by
  rw [domainWallPotential_def, intervalIntegral.integral_symm, neg_pos, ← neg_pos,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_pos hu
    (((continuousOn_domainWallRHS_Iic hβ).const_mul 2).neg.mono fun _ hs ↦ hs.2) (fun s hs ↦ ?_)
    ⟨u / 2, ⟨by linarith, by linarith⟩,
      by linarith [domainWallRHS_neg hβ (by linarith : u / 2 < 0)]⟩
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · simp
  · exact neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two (domainWallRHS_neg hβ hlt).le)

/-- Nonnegativity of $W_\beta(u) = \int_0^u 2 F_\beta(s)\,ds$ for $\beta < 4$ and $u \le 0$. -/
theorem domainWallPotential_nonneg_of_nonpos {β u : ℝ} (hβ : β < 4) (hu : u ≤ 0) :
    0 ≤ domainWallPotential β u :=
  (eq_or_lt_of_le hu).elim (fun h ↦ by subst h; simp)
    (fun h ↦ (domainWallPotential_pos_of_neg hβ h).le)

/-- Conservation of mechanical energy $w(t)^2 - W_\beta(u(t))$ along any local forward solution
remaining in $\{u \le 0\}$. -/
theorem domainWallEnergy_const_of_isLocalForwardODESol {β : ℝ} {x₀ : ℝ × ℝ} {T : ℝ}
    {x : ℝ → ℝ × ℝ} (hβ : β < 4)
    (hx : ODE.IsLocalForwardODESol (domainWallField β) (domainWallPhaseDomain β) x₀ T x)
    (hnonpos : ∀ t ∈ Icc 0 T, (x t).1 ≤ 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (x t).2 ^ 2 - domainWallPotential β (x t).1 = x₀.2 ^ 2 - domainWallPotential β x₀.1 := by
  let E : ℝ → ℝ := fun s ↦ (x s).2 ^ 2 - domainWallPotential β (x s).1
  have hEd : ∀ s ∈ Icc 0 T, HasDerivWithinAt E 0 (Icc 0 T) s := fun s hs ↦ by
    have hsq_fn : (fun r ↦ (x r).2 ^ 2) = (fun r ↦ (x r).2) ^ 2 := rfl
    have hw2_d : HasDerivWithinAt (fun r ↦ (x r).2 ^ 2)
        (2 * (x s).2 * domainWallRHS β (x s).1) (Icc 0 T) s := by
      rw [hsq_fn]; simpa [mul_assoc] using (hasDerivWithinAt_snd_of_sol hx hs).pow 2
    have hpot_d : HasDerivWithinAt (fun r ↦ domainWallPotential β (x r).1)
        ((2 * domainWallRHS β (x s).1) * (x s).2) (Icc 0 T) s :=
      (hasDerivAt_domainWallPotential hβ (hnonpos s hs)).comp_hasDerivWithinAt s
        (hasDerivWithinAt_fst_of_sol hx hs)
    exact (hw2_d.sub hpot_d).congr_deriv (by ring)
  have hcont : ContinuousOn E (Icc 0 T) := fun s hs ↦ (hEd s hs).continuousWithinAt
  have hlo := linear_lower_of_hasDerivWithinAt_ge ht.1 (hcont.mono (Icc_subset_Icc_right ht.2))
    (fun s hs ↦ (hEd s ⟨hs.1.le, hs.2.le.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2))
    (fun _ _ ↦ le_rfl)
  have hhi := linear_upper_of_hasDerivWithinAt_le ht.1 (hcont.mono (Icc_subset_Icc_right ht.2))
    (fun s hs ↦ (hEd s ⟨hs.1.le, hs.2.le.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2))
    (fun _ _ ↦ le_rfl)
  simpa [E, hx.apply_zero] using (by linarith : E t = E 0)

/-- Conservation of mechanical energy $u'(x)^2 - W_\beta(u(x))$ for any global solution of (2.1)
with $u \le 0$. -/
theorem domainWallEnergy_const_of_isDomainWallODE {β : ℝ} {u : ℝ → ℝ}
    (hβ : β < 4) (hode : IsDomainWallODE β u) (hnonpos : ∀ x : ℝ, u x ≤ 0) (x y : ℝ) :
    (deriv u x) ^ 2 - domainWallPotential β (u x) =
      (deriv u y) ^ 2 - domainWallPotential β (u y) := by
  rw [isDomainWallODE_def] at hode
  let E : ℝ → ℝ := fun z ↦ (deriv u z) ^ 2 - domainWallPotential β (u z)
  have hEd : ∀ z : ℝ, HasDerivAt E 0 z := fun z ↦ by
    have hsq_fn : (fun r ↦ (deriv u r) ^ 2) = deriv u ^ 2 := rfl
    have hw2_d : HasDerivAt (fun r ↦ (deriv u r) ^ 2)
        (2 * deriv u z * domainWallRHS β (u z)) z := by
      rw [hsq_fn]; simpa [mul_assoc] using (hode z).2.2.pow 2
    exact (hw2_d.sub ((hasDerivAt_domainWallPotential hβ (hnonpos z)).comp z
      (hode z).2.1)).congr_deriv (by ring)
  have hmono : Monotone E := monotone_of_deriv_nonneg
    (fun z ↦ (hEd z).differentiableAt) (fun z ↦ by rw [(hEd z).deriv])
  have hanti : Antitone E := antitone_of_deriv_nonpos
    (fun z ↦ (hEd z).differentiableAt) (fun z ↦ by rw [(hEd z).deriv])
  rcases le_total x y with hxy | hyx
  · exact le_antisymm (hmono hxy) (hanti hxy)
  · exact le_antisymm (hanti hyx) (hmono hyx)

/-! ### 2. Global Forward Existence in $\{u \le 0\}$ via Compact-Exit -/

private noncomputable def domainWallRHSBound (β : ℝ) : ℝ :=
  (Real.sqrt (min 1 (1 - β / 4)))⁻¹

private lemma domainWallRHSBound_pos {β : ℝ} (hβ : β < 4) : 0 < domainWallRHSBound β :=
  inv_pos.mpr (Real.sqrt_pos.mpr (lt_min zero_lt_one (by linarith)))

/-- Any initial state in $\{u \le 0\}$ whose local forward trajectories all remain in $\{u \le 0\}$
admits a unique global forward solution on $[0, \infty)$. -/
theorem existsUnique_globalForwardODESol_of_nonpos {β : ℝ} {x₀ : ℝ × ℝ}
    (hβ : β < 4) (hx₀ : x₀.1 ≤ 0)
    (htrap : ∀ T ≥ (0 : ℝ), ∀ x : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol (domainWallField β) (domainWallPhaseDomain β) x₀ T x →
      ∀ t ∈ Icc 0 T, (x t).1 ≤ 0) :
    ∃ x : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (domainWallField β) (domainWallPhaseDomain β) x₀ x ∧
      ∀ y : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (domainWallField β) (domainWallPhaseDomain β) x₀ y →
        EqOn y x (Ici 0) := by
  rcases ODE.exists_globalForwardODESol_or_compact_exit
      (isOpen_domainWallPhaseDomain β) (locallyLipschitzOn_domainWallField β)
      (mem_domainWallPhaseDomain_of_nonpos hβ hx₀ x₀.2) with hglob | hce
  · exact hglob
  · exfalso
    obtain ⟨T_max, _, x, _, hx_ico, _, hexit⟩ := hce
    let M : ℝ := domainWallRHSBound β
    have hM_nn : 0 ≤ M := (domainWallRHSBound_pos hβ).le
    let K : Set (ℝ × ℝ) :=
      Icc (x₀.1 - (|x₀.2| + M * T_max) * T_max) 0 ×ˢ
        Icc (-(|x₀.2| + M * T_max)) (|x₀.2| + M * T_max)
    obtain ⟨t₀, ht₀, hout⟩ := hexit K (isCompact_Icc.prod isCompact_Icc)
      (fun p hp ↦ mem_domainWallPhaseDomain_of_nonpos hβ hp.1.2 p.2)
    have hx_t₀ := hx_ico.restrict_Icc ht₀.1 ht₀.2
    have hnp : ∀ s ∈ Icc 0 t₀, (x s).1 ≤ 0 := fun s hs ↦ htrap t₀ ht₀.1 x hx_t₀ s hs
    have hw_bound : ∀ s ∈ Icc 0 t₀, |(x s).2| ≤ |x₀.2| + M * T_max := fun s hs ↦ by
      have hhi := sol_snd_le_of_rhs_le hx_t₀ (c := M) le_rfl hs.1 hs.2 (fun r hr ↦
        (abs_le.mp (abs_domainWallRHS_le_of_nonpos hβ (hnp r ⟨hr.1.le, hr.2.le.trans hs.2⟩))).2)
      have hlo := sol_snd_ge_of_rhs_ge hx_t₀ (c := -M) le_rfl hs.1 hs.2 (fun r hr ↦
        (abs_le.mp (abs_domainWallRHS_le_of_nonpos hβ (hnp r ⟨hr.1.le, hr.2.le.trans hs.2⟩))).1)
      rw [hx_t₀.apply_zero, sub_zero] at hhi hlo; dsimp only at hhi hlo
      have hMs : M * s ≤ M * T_max := mul_le_mul_of_nonneg_left (hs.2.trans ht₀.2.le) hM_nn
      have h0 := abs_le.mp (le_rfl : |x₀.2| ≤ |x₀.2|)
      rw [abs_le]; exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
    have hu_lo := sol_fst_ge_of_snd_ge hx_t₀ le_rfl ht₀.1 le_rfl
      (fun r hr ↦ (abs_le.mp (hw_bound r (Ioo_subset_Icc_self hr))).1)
    rw [hx_t₀.apply_zero, sub_zero] at hu_lo
    have ht_le : (|x₀.2| + M * T_max) * t₀ ≤ (|x₀.2| + M * T_max) * T_max :=
      mul_le_mul_of_nonneg_left ht₀.2.le
        (add_nonneg (abs_nonneg _) (mul_nonneg hM_nn (ht₀.1.trans ht₀.2.le)))
    have hwt := abs_le.mp (hw_bound t₀ ⟨ht₀.1, le_rfl⟩)
    exact hout t₀ ⟨le_rfl, ht₀.2⟩ ⟨⟨by linarith, hnp t₀ ⟨ht₀.1, le_rfl⟩⟩, hwt.1, hwt.2⟩

/-! ### 3. Forward Trajectory Invariants and Shooting Lemmas d.1–d.5 -/

private lemma ne_zero_of_isLocalForwardODESol {β a b T : ℝ} {x : ℝ → ℝ × ℝ} (ha : 0 < a)
    (hx : ODE.IsLocalForwardODESol (domainWallField β) (domainWallPhaseDomain β) (-a, b) T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) : x t ≠ (0, 0) := fun hxt ↦ by
  have hy : ODE.IsLocalODESolIcc (domainWallField β) (domainWallPhaseDomain β) 0 t
      (fun _ ↦ (0, 0)) :=
    ⟨ht.1, fun _ _ ↦ by simp [mem_domainWallPhaseDomain_iff], fun s _ ↦ by
      rw [domainWallField_apply, show domainWallRHS β 0 = 0 by simp]
      exact hasDerivWithinAt_const s (Icc 0 t) ((0 : ℝ), (0 : ℝ))⟩
  have h0 := ODE.eqOn_Icc_of_locallyLipschitzOn_right (locallyLipschitzOn_domainWallField β)
    (hx.restrict_Icc ht.1 ht.2).to_isLocalODESolIcc hy hxt ⟨le_rfl, ht.1⟩
  rw [hx.apply_zero] at h0; linarith [congrArg Prod.fst h0]

private lemma pos_of_isLocalForwardODESol_of_pos {β : ℝ} {x₀ : ℝ × ℝ} {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol (domainWallField β) (domainWallPhaseDomain β) x₀ T x)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (hu₁ : 0 < (x t₁).1) (hw₁ : 0 < (x t₁).2)
    {t : ℝ} (ht : t ∈ Icc t₁ T) : 0 < (x t).1 ∧ 0 < (x t).2 := by
  by_contra hnot; push Not at hnot
  have hS_closed : IsClosed {s ∈ Icc t₁ T | (x s).1 ≤ 0 ∨ (x s).2 ≤ 0} := by
    rw [show {s ∈ Icc t₁ T | (x s).1 ≤ 0 ∨ (x s).2 ≤ 0} =
      {s ∈ Icc t₁ T | (x s).1 ≤ 0} ∪ {s ∈ Icc t₁ T | (x s).2 ≤ 0} by
      ext s; simp only [mem_ofPred_eq, mem_union]; tauto]
    exact (isClosed_Icc_inter_le (continuous_fst.comp_continuousOn
      (hx.continuousOn.mono (Icc_subset_Icc_left ht₁.1)))).union
      (isClosed_Icc_inter_le (continuous_snd.comp_continuousOn
        (hx.continuousOn.mono (Icc_subset_Icc_left ht₁.1))))
  obtain ⟨tstar, htstar_mem, htstar_P, hlt_star⟩ := exists_min_of_isClosed_Icc hS_closed ht
    (if h1 : (x t).1 ≤ 0 then Or.inl h1 else Or.inr (hnot (not_le.mp h1)))
  have ht₁_lt : t₁ < tstar := lt_of_le_of_ne htstar_mem.1 (by
    rintro rfl; rcases htstar_P with h1 | h2 <;> linarith)
  have hu_pos_all : ∀ s ∈ Icc t₁ tstar, 0 < (x s).1 := fun s hs ↦ by
    have h0 := sol_fst_ge_of_snd_ge hx ht₁.1 hs.1 (hs.2.trans htstar_mem.2)
      (fun r hr ↦ by
        have hnr := hlt_star r ⟨hr.1.le, hr.2.trans_le hs.2⟩; push Not at hnr; exact hnr.2.le)
    linarith
  have hw_star : 0 < (x tstar).2 := by
    have h0 := sol_snd_ge_of_rhs_ge hx ht₁.1 ht₁_lt.le htstar_mem.2
      (fun r hr ↦ (domainWallRHS_pos (mem_domainWallPhaseDomain_iff.mp
        (hx.mem_domain ⟨ht₁.1.trans hr.1.le, hr.2.le.trans htstar_mem.2⟩))
        (hu_pos_all r (Ioo_subset_Icc_self hr))).le)
    linarith
  have hu_star : 0 < (x tstar).1 := hu_pos_all tstar ⟨ht₁_lt.le, le_rfl⟩
  rcases htstar_P with h1 | h2 <;> linarith

/-- **Lemma d.1 (disjointness of $\mathcal{B}^+$ and $\mathcal{B}^-$)**:
$\mathcal{B}^+ \cap \mathcal{B}^- = \varnothing$. -/
theorem shootingPos_disjoint_shootingNeg {β a : ℝ} :
    Disjoint (shootingPos β a) (shootingNeg β a) := by
  rw [Set.disjoint_left, shootingPos_def, shootingNeg_def]
  rintro b ⟨_, T₁, _, x₁, hx₁, hw₁, t₁, ht₁, hu₁⟩ ⟨_, T₂, _, x₂, hx₂, t₂, ht₂, hw₂⟩
  have heq := ODE.eqOn_Icc_min_of_locallyLipschitzOn (locallyLipschitzOn_domainWallField β) hx₁ hx₂
  rcases le_total t₂ T₁ with hle | hge
  · have hpos : 0 < (x₁ t₂).2 := hw₁ t₂ ⟨ht₂.1, hle⟩
    rw [heq ⟨ht₂.1, le_min hle ht₂.2⟩] at hpos; linarith
  · have ht₁_T₂ : t₁ ≤ T₂ := ht₁.2.trans (hge.trans ht₂.2)
    have hx_eq : x₁ t₁ = x₂ t₁ := heq ⟨ht₁.1, le_min ht₁.2 ht₁_T₂⟩
    have hpos := (pos_of_isLocalForwardODESol_of_pos hx₂ ⟨ht₁.1, ht₁_T₂⟩
      (by rw [← hx_eq]; exact hu₁) (by rw [← hx_eq]; exact hw₁ t₁ ht₁)
      ⟨ht₁.2.trans hge, ht₂.2⟩).2
    linarith

/-- **Lemma d.1 (disjointness of $\mathcal{B}^+$ and $\mathcal{B}^0$)**:
$\mathcal{B}^+ \cap \mathcal{B}^0 = \varnothing$. -/
theorem shootingPos_disjoint_shootingZero {β a : ℝ} :
    Disjoint (shootingPos β a) (shootingZero β a) := by
  rw [Set.disjoint_left, shootingPos_def, shootingZero_def]
  rintro b ⟨_, T₁, hT₁, x₁, hx₁, _, t₁, ht₁, hu₁⟩ ⟨_, x₂, hx₂, hzero⟩
  have hneg : (x₂ t₁).1 < 0 := (hzero t₁ ht₁.1).2
  rw [← ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_domainWallField β)
    hx₁ (hx₂.restrict_Icc hT₁) ht₁] at hneg
  linarith

/-- **Lemma d.1 (disjointness of $\mathcal{B}^-$ and $\mathcal{B}^0$)**:
$\mathcal{B}^- \cap \mathcal{B}^0 = \varnothing$. -/
theorem shootingNeg_disjoint_shootingZero {β a : ℝ} :
    Disjoint (shootingNeg β a) (shootingZero β a) := by
  rw [Set.disjoint_left, shootingNeg_def, shootingZero_def]
  rintro b ⟨_, T₁, hT₁, x₁, hx₁, t₁, ht₁, hw₁⟩ ⟨_, x₂, hx₂, hzero⟩
  have hpos : 0 < (x₂ t₁).2 := (hzero t₁ ht₁.1).1
  rw [← ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_domainWallField β)
    hx₁ (hx₂.restrict_Icc hT₁) ht₁] at hpos
  linarith

/-- **Lemma d.1 (trichotomy partition)**: for $\beta < 4$ and $a > 0$,
$[0, \infty) = \mathcal{B}^+ \cup \mathcal{B}^0 \cup \mathcal{B}^-$. -/
theorem shooting_union_eq_Ici {β a : ℝ} (hβ : β < 4) (ha : 0 < a) :
    shootingPos β a ∪ shootingZero β a ∪ shootingNeg β a = Ici 0 := by
  apply Subset.antisymm
  · rw [shootingPos_def, shootingZero_def, shootingNeg_def]
    rintro b ((hb | hb) | hb) <;> exact hb.1
  · intro b hb
    by_cases hneg : b ∈ shootingNeg β a
    · exact Or.inr hneg
    · by_cases hpos : b ∈ shootingPos β a
      · exact Or.inl (Or.inl hpos)
      · rw [shootingZero_def]; refine Or.inl (Or.inr ⟨hb, ?_⟩)
        have hstep1 : ∀ T ≥ (0 : ℝ), ∀ x : ℝ → ℝ × ℝ,
            ODE.IsLocalForwardODESol (domainWallField β) (domainWallPhaseDomain β) (-a, b) T x →
            ∀ t ∈ Icc 0 T, 0 < (x t).2 := by
          intro T hT x hx t ht
          by_contra hw_le; push Not at hw_le
          rcases eq_or_lt_of_le hw_le with hw_eq | hw_lt
          · obtain ⟨T', hTT', x', hx'⟩ := ODE.exists_gt_mem_forwardExistenceSet
              (isOpen_domainWallPhaseDomain β) (locallyLipschitzOn_domainWallField β)
              (⟨x, hx⟩ : T ∈ ODE.forwardExistenceSet _ _ _)
            have hxt : x t = x' t := ODE.eqOn_Icc_min_of_locallyLipschitzOn
              (locallyLipschitzOn_domainWallField β) hx hx' ⟨ht.1, le_min ht.2 (ht.2.trans hTT'.le)⟩
            have hwt' : (x' t).2 = 0 := by rw [← hxt]; exact hw_eq
            have htT' : t ∈ Icc 0 T' := ⟨ht.1, ht.2.trans hTT'.le⟩
            rcases lt_or_gt_of_ne (fun hu0 ↦ ne_zero_of_isLocalForwardODESol ha hx' htT'
              (Prod.ext hu0 hwt')) with hu_lt | hu_gt
            · have hd_r : HasDerivWithinAt (fun s ↦ (x' s).2)
                  (domainWallRHS β (x' t).1) (Ici t) t := by
                have h := hx'.hasDerivWithinAt_Ici ⟨ht.1, ht.2.trans_lt hTT'⟩
                rw [domainWallField_apply] at h
                simpa using h.hasFDerivWithinAt.snd.hasDerivWithinAt
              obtain ⟨s, hs_mem, hws⟩ := exists_lt_of_hasDerivWithinAt_Ici_neg (ht.2.trans_lt hTT')
                hd_r (domainWallRHS_neg hβ hu_lt)
              rw [shootingNeg_def] at hneg
              exact hneg ⟨hb, T', hT.trans hTT'.le, x', hx', s,
                ⟨ht.1.trans hs_mem.1.le, hs_mem.2.le⟩, by linarith⟩
            · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (fun h0 ↦ by
                rw [← h0, hx'.apply_zero] at hu_gt; linarith)
              have hd_t : HasDerivAt (fun s ↦ (x' s).2) (domainWallRHS β (x' t).1) t := by
                simpa [domainWallField_apply] using
                  (hx'.hasDerivAt ⟨ht_pos, ht.2.trans_lt hTT'⟩).hasFDerivAt.snd.hasDerivAt
              have hsl := (hasDerivAt_iff_tendsto_slope.mp hd_t).mono_left
                (nhdsWithin_mono t (s := Iio t) fun _ h ↦ ne_of_lt h)
              obtain ⟨s, hsl_pos, hs_mem⟩ :=
                ((hsl.eventually (Ioi_mem_nhds (domainWallRHS_pos
                  (mem_domainWallPhaseDomain_iff.mp (hx'.mem_domain htT')) hu_gt))).and
                  (Ioo_mem_nhdsLT ht_pos)).exists
              rw [slope_def_field, hwt', sub_zero] at hsl_pos
              rw [shootingNeg_def] at hneg
              exact hneg ⟨hb, T', hT.trans hTT'.le, x', hx', s,
                ⟨hs_mem.1.le, hs_mem.2.le.trans (ht.2.trans hTT'.le)⟩,
                (div_pos_iff.mp hsl_pos).elim (fun h ↦ by linarith [hs_mem.2]) (fun h ↦ h.1)⟩
          · rw [shootingNeg_def] at hneg; exact hneg ⟨hb, T, hT, x, hx, t, ht, hw_lt⟩
        have hstep2 : ∀ T ≥ (0 : ℝ), ∀ x : ℝ → ℝ × ℝ,
            ODE.IsLocalForwardODESol (domainWallField β) (domainWallPhaseDomain β) (-a, b) T x →
            ∀ t ∈ Icc 0 T, (x t).1 < 0 := by
          intro T hT x hx t ht
          by_contra hu_ge; push Not at hu_ge
          rcases eq_or_lt_of_le hu_ge with hu_eq | hu_gt
          · obtain ⟨T', hTT', x', hx'⟩ := ODE.exists_gt_mem_forwardExistenceSet
              (isOpen_domainWallPhaseDomain β) (locallyLipschitzOn_domainWallField β)
              (⟨x, hx⟩ : T ∈ ODE.forwardExistenceSet _ _ _)
            have hT'_nn : 0 ≤ T' := hT.trans hTT'.le
            have hxt : x t = x' t := ODE.eqOn_Icc_min_of_locallyLipschitzOn
              (locallyLipschitzOn_domainWallField β) hx hx' ⟨ht.1, le_min ht.2 (ht.2.trans hTT'.le)⟩
            have hut' : (x' t).1 = 0 := by rw [← hxt]; exact hu_eq.symm
            have hd_r : HasDerivWithinAt (fun s ↦ (x' s).1) (x' t).2 (Ici t) t := by
              have h := hx'.hasDerivWithinAt_Ici ⟨ht.1, ht.2.trans_lt hTT'⟩
              rw [domainWallField_apply] at h; simpa using h.hasFDerivWithinAt.fst.hasDerivWithinAt
            obtain ⟨s, hs_mem, hus⟩ := exists_gt_of_hasDerivWithinAt_Ici_pos (ht.2.trans_lt hTT')
              hd_r (hstep1 T' hT'_nn x' hx' t ⟨ht.1, ht.2.trans hTT'.le⟩)
            rw [shootingPos_def] at hpos
            exact hpos ⟨hb, T', hT'_nn, x', hx', hstep1 T' hT'_nn x' hx', s,
              ⟨ht.1.trans hs_mem.1.le, hs_mem.2.le⟩, by linarith⟩
          · rw [shootingPos_def] at hpos
            exact hpos ⟨hb, T, hT, x, hx, hstep1 T hT x hx, t, ht, hu_gt⟩
        obtain ⟨x_glob, hx_glob, _⟩ := existsUnique_globalForwardODESol_of_nonpos hβ
          (by linarith : ((-a, b) : ℝ × ℝ).1 ≤ 0)
          (fun T hT x hx t ht ↦ (hstep2 T hT x hx t ht).le)
        exact ⟨x_glob, hx_glob, fun t ht ↦
          ⟨hstep1 t ht x_glob (hx_glob.restrict_Icc ht) t ⟨ht, le_rfl⟩,
            hstep2 t ht x_glob (hx_glob.restrict_Icc ht) t ⟨ht, le_rfl⟩⟩⟩

/-- **Lemma d.2 (openness of $\mathcal{B}^+$)**: $\mathcal{B}^+$ is open in $\mathbb{R}$. -/
theorem isOpen_shootingPos {β a : ℝ} : IsOpen (shootingPos β a) := by
  rw [shootingPos_def, Metric.isOpen_iff]
  rintro b₀ ⟨_, T, hT, x₀, hx₀, hw₀, t₁, ht₁, hu₁⟩
  have hb₀_pos : 0 < b₀ := by have h0 := hw₀ 0 ⟨le_rfl, hT⟩; rwa [hx₀.apply_zero] at h0
  obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hT⟩
    (continuous_snd.comp_continuousOn hx₀.continuousOn)
  have hm_pos : 0 < (x₀ t_min).2 := hw₀ t_min ht_min_mem
  obtain ⟨δ₀, hδ₀, _, hdep⟩ := ODE.exists_isLocalForwardODESol_dist_le_exp
    (isOpen_domainWallPhaseDomain β) (locallyLipschitzOn_domainWallField β) hx₀
    (lt_min (half_pos hm_pos) (half_pos hu₁))
  refine ⟨min δ₀ b₀, lt_min hδ₀ hb₀_pos, fun b hb ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
  have hb_pos : 0 < b := by linarith [hb.1, lt_min hδ₀ hb₀_pos, min_le_right δ₀ b₀]
  have hdist : dist ((-a, b) : ℝ × ℝ) (-a, b₀) < δ₀ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, max_eq_right (abs_nonneg _),
      abs_lt]
    exact ⟨by linarith [hb.1, min_le_left δ₀ b₀], by linarith [hb.2, min_le_left δ₀ b₀]⟩
  obtain ⟨y, hy, hclose⟩ := hdep (-a, b) hdist
  refine ⟨hb_pos.le, T, hT, y, hy, fun t ht ↦ ?_, t₁, ht₁, ?_⟩
  · have hd2 : |(y t).2 - (x₀ t).2| < min ((x₀ t_min).2 / 2) ((x₀ t₁).1 / 2) := by
      rw [← Real.dist_eq]; exact (le_max_right _ _ : _ ≤ dist (y t) (x₀ t)).trans_lt (hclose t ht).2
    have hwt_ge : (x₀ t_min).2 ≤ (x₀ t).2 := ht_min ht
    linarith [(abs_lt.mp hd2).1, min_le_left ((x₀ t_min).2 / 2) ((x₀ t₁).1 / 2)]
  · have hd1 : |(y t₁).1 - (x₀ t₁).1| < min ((x₀ t_min).2 / 2) ((x₀ t₁).1 / 2) := by
      rw [← Real.dist_eq]
      exact (le_max_left _ _ : _ ≤ dist (y t₁) (x₀ t₁)).trans_lt (hclose t₁ ht₁).2
    linarith [(abs_lt.mp hd1).1, min_le_right ((x₀ t_min).2 / 2) ((x₀ t₁).1 / 2)]

/-- **Lemma d.2 (nonemptiness of $\mathcal{B}^+$)**: for $\beta < 4$ and $a > 0$,
$\mathcal{B}^+$ is nonempty. -/
theorem nonempty_shootingPos {β a : ℝ} (hβ : β < 4) (ha : 0 < a) :
    (shootingPos β a).Nonempty := by
  let M : ℝ := domainWallRHSBound β
  have hM_pos : 0 < M := domainWallRHSBound_pos hβ
  let b : ℝ := a + M + 1
  have hb_pos : 0 < b := by positivity
  refine ⟨b, ?_⟩
  have hpart : b ∈ shootingPos β a ∪ shootingZero β a ∪ shootingNeg β a := by
    rw [shooting_union_eq_Ici hβ ha]; exact hb_pos.le
  rcases hpart with (hpos | hzero_mem) | hneg_mem
  · exact hpos
  · exfalso
    rw [shootingZero_def] at hzero_mem
    obtain ⟨_, x, hx, hzero⟩ := hzero_mem
    have hx1 := hx.restrict_Icc zero_le_one
    have hw_ge : ∀ t ∈ Icc (0 : ℝ) 1, a + 1 ≤ (x t).2 := fun t ht ↦ by
      have h0 := sol_snd_ge_of_rhs_ge hx1 le_rfl ht.1 ht.2
        (fun s hs ↦ (abs_le.mp (abs_domainWallRHS_le_of_nonpos hβ (hzero s hs.1.le).2.le)).1)
      rw [hx1.apply_zero, sub_zero] at h0
      have hMt : M * t ≤ M * 1 := mul_le_mul_of_nonneg_left ht.2 hM_pos.le
      dsimp only [b, M, domainWallRHSBound] at h0 hMt; linarith
    have hu1 := sol_fst_ge_of_snd_ge hx1 le_rfl zero_le_one le_rfl
      (fun s hs ↦ hw_ge s (Ioo_subset_Icc_self hs))
    rw [hx1.apply_zero, sub_zero] at hu1; linarith [(hzero 1 zero_le_one).2]
  · exfalso
    have hneg_copy := hneg_mem; rw [shootingNeg_def] at hneg_copy
    obtain ⟨_, T, hT, x, hx, t₂, ht₂, hw₂⟩ := hneg_copy
    obtain ⟨tstar, htstar_mem, htstar_le, hlt_star⟩ := exists_min_of_isClosed_Icc
      (isClosed_Icc_inter_le (continuous_snd.comp_continuousOn hx.continuousOn)) ht₂ hw₂.le
    have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1 (by
      rintro rfl; dsimp only [Function.comp_apply] at htstar_le
      rw [hx.apply_zero] at htstar_le; linarith)
    have hw_pos_before : ∀ t ∈ Ico 0 tstar, 0 < (x t).2 := fun t ht ↦ not_le.mp (hlt_star t ht)
    let T₀ : ℝ := min tstar 1
    have hT₀_pos : 0 < T₀ := lt_min htstar_pos zero_lt_one
    have hT₀_le : T₀ ≤ T := (min_le_left _ _).trans htstar_mem.2
    have hx₀ := hx.restrict_Icc hT₀_pos.le hT₀_le
    by_cases hcross : ∃ t₁ ∈ Icc 0 T₀, 0 < (x t₁).1
    · obtain ⟨t₁, ht₁, hu₁⟩ := hcross
      have ht₁_lt : t₁ < tstar := lt_of_le_of_ne (ht₁.2.trans (min_le_left _ _)) (fun h0 ↦ by
        rw [h0] at hu₁
        have hcont_lt : ContinuousWithinAt (fun t ↦ (x t).1) (Iio tstar) tstar :=
          ((continuous_fst.comp_continuousOn
            (hx.continuousOn.mono (Icc_subset_Icc_right htstar_mem.2))).continuousWithinAt
            ⟨htstar_pos.le, le_rfl⟩).mono_of_mem_nhdsWithin
            (mem_of_superset (Ioo_mem_nhdsLT htstar_pos) Ioo_subset_Icc_self)
        obtain ⟨s, hus, hs_mem⟩ :=
          ((hcont_lt.eventually (Ioi_mem_nhds hu₁)).and (Ioo_mem_nhdsLT htstar_pos)).exists
        have hs_pos : b ∈ shootingPos β a := by
          rw [shootingPos_def]
          exact ⟨hb_pos.le, s, hs_mem.1.le, x,
            hx.restrict_Icc hs_mem.1.le (hs_mem.2.le.trans htstar_mem.2),
            fun r hr ↦ hw_pos_before r ⟨hr.1, hr.2.trans_lt hs_mem.2⟩,
            s, ⟨hs_mem.1.le, le_rfl⟩, hus⟩
        exact Set.disjoint_left.mp shootingPos_disjoint_shootingNeg hs_pos hneg_mem)
      have hb_pos_mem : b ∈ shootingPos β a := by
        rw [shootingPos_def]
        exact ⟨hb_pos.le, t₁, ht₁.1, x, hx.restrict_Icc ht₁.1 (ht₁.2.trans hT₀_le),
          fun r hr ↦ hw_pos_before r ⟨hr.1, hr.2.trans_lt ht₁_lt⟩,
          t₁, ⟨ht₁.1, le_rfl⟩, hu₁⟩
      exact Set.disjoint_left.mp shootingPos_disjoint_shootingNeg hb_pos_mem hneg_mem
    · push Not at hcross
      have hw_ge_T₀ : ∀ s ∈ Icc 0 T₀, a + 1 ≤ (x s).2 := fun s hs ↦ by
        have h0 := sol_snd_ge_of_rhs_ge hx₀ le_rfl hs.1 hs.2
          (fun r hr ↦ (abs_le.mp (abs_domainWallRHS_le_of_nonpos hβ
            (hcross r ⟨hr.1.le, hr.2.le.trans hs.2⟩))).1)
        rw [hx₀.apply_zero, sub_zero] at h0
        have hMs : M * s ≤ M * 1 :=
          mul_le_mul_of_nonneg_left (hs.2.trans (min_le_right _ _)) hM_pos.le
        dsimp only [b, M, domainWallRHSBound] at h0 hMs; linarith
      rcases le_total tstar 1 with hle1 | hgt1
      · have h0 := hw_ge_T₀ tstar ⟨htstar_pos.le, le_min le_rfl hle1⟩
        dsimp only [Function.comp_apply] at htstar_le; linarith
      · have hT₀_eq : T₀ = 1 := min_eq_right hgt1
        rw [hT₀_eq] at hx₀ hcross hw_ge_T₀
        have hu1 := sol_fst_ge_of_snd_ge hx₀ le_rfl zero_le_one le_rfl
          (fun s hs ↦ hw_ge_T₀ s (Ioo_subset_Icc_self hs))
        rw [hx₀.apply_zero, sub_zero] at hu1; linarith [hcross 1 ⟨zero_le_one, le_rfl⟩]

/-- **Lemma d.2 ($0 \in \mathcal{B}^-$)**: for $\beta < 4$ and $a > 0$, $0 \in \mathcal{B}^-$. -/
theorem zero_mem_shootingNeg {β a : ℝ} (hβ : β < 4) (ha : 0 < a) :
    (0 : ℝ) ∈ shootingNeg β a := by
  rw [shootingNeg_def]
  obtain ⟨δ, hδ, x, hx⟩ := ODE.exists_localForwardODESol
    (isOpen_domainWallPhaseDomain β) (locallyLipschitzOn_domainWallField β)
    (mem_domainWallPhaseDomain_of_nonpos hβ (by linarith : -a ≤ 0) 0)
  have hd_right : HasDerivWithinAt (fun s ↦ (x s).2) (domainWallRHS β (-a)) (Ici 0) 0 := by
    have h1 := hx.hasDerivWithinAt_Ici ⟨le_rfl, hδ⟩
    rw [hx.apply_zero, domainWallField_apply] at h1
    simpa using h1.hasFDerivWithinAt.snd.hasDerivWithinAt
  obtain ⟨t, ht_mem, hwt⟩ := exists_lt_of_hasDerivWithinAt_Ici_neg hδ hd_right
    (domainWallRHS_neg hβ (by linarith))
  have hx0_2 : (x 0).2 = 0 := congrArg Prod.snd hx.apply_zero
  exact ⟨le_rfl, δ, hδ.le, x, hx, t, ⟨ht_mem.1.le, ht_mem.2.le⟩, by linarith⟩

/-- **Lemma d.2 (nonemptiness of $\mathcal{B}^-$)**: for $\beta < 4$ and $a > 0$,
$\mathcal{B}^-$ is nonempty. -/
theorem nonempty_shootingNeg {β a : ℝ} (hβ : β < 4) (ha : 0 < a) :
    (shootingNeg β a).Nonempty := ⟨0, zero_mem_shootingNeg hβ ha⟩

private lemma shootingNeg_eq_inter_Ici {β a : ℝ} :
    ∃ U : Set ℝ, IsOpen U ∧ shootingNeg β a = U ∩ Ici 0 := by
  refine ⟨{b : ℝ | ∃ T ≥ (0 : ℝ), ∃ x : ℝ → ℝ × ℝ,
    ODE.IsLocalForwardODESol (domainWallField β) (domainWallPhaseDomain β) (-a, b) T x ∧
    ∃ t ∈ Icc 0 T, (x t).2 < 0}, ?_, ?_⟩
  · rw [Metric.isOpen_iff]
    rintro b₀ ⟨T, hT, x₀, hx₀, t₁, ht₁, hw₁⟩
    obtain ⟨δ, hδ, _, hdep⟩ := ODE.exists_isLocalForwardODESol_dist_le_exp
      (isOpen_domainWallPhaseDomain β) (locallyLipschitzOn_domainWallField β) hx₀
      (half_pos (neg_pos.mpr hw₁))
    refine ⟨δ, hδ, fun b hb ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hb
    obtain ⟨y, hy, hclose⟩ := hdep (-a, b) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, max_eq_right (abs_nonneg _)]
      exact hb)
    have hd2 : |(y t₁).2 - (x₀ t₁).2| < -(x₀ t₁).2 / 2 := by
      rw [← Real.dist_eq]
      exact (le_max_right _ _ : _ ≤ dist (y t₁) (x₀ t₁)).trans_lt (hclose t₁ ht₁).2
    exact ⟨T, hT, y, hy, t₁, ht₁, by linarith [(abs_lt.mp hd2).2]⟩
  · ext b; rw [shootingNeg_def]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h1, h0⟩, fun ⟨h1, h0⟩ ↦ ⟨h0, h1⟩⟩

/-- **Lemma d.2 (relative openness of $\mathcal{B}^-$ in $[0, \infty)$)**: $\mathcal{B}^-$ is open
in the subspace topology on $[0, \infty)$. -/
theorem isOpen_shootingNeg_Ici {β a : ℝ} :
    IsOpen ((↑) ⁻¹' shootingNeg β a : Set (Ici (0 : ℝ))) := by
  rw [isOpen_induced_iff]
  obtain ⟨U, hU_open, hU_eq⟩ := shootingNeg_eq_inter_Ici (β := β) (a := a)
  exact ⟨U, hU_open, by ext ⟨b, _⟩; simp [hU_eq]⟩

/-- **Lemma d.3 (closedness of $\mathcal{B}^0$)**: for $\beta < 4$ and $a > 0$, $\mathcal{B}^0$ is
closed in $\mathbb{R}$. -/
theorem isClosed_shootingZero {β a : ℝ} (hβ : β < 4) (ha : 0 < a) :
    IsClosed (shootingZero β a) := by
  obtain ⟨U, hU_open, hneg_eq⟩ := shootingNeg_eq_inter_Ici (β := β) (a := a)
  have hzero_eq : shootingZero β a = Ici 0 \ (shootingPos β a ∪ U) := by
    ext b; constructor
    · intro hb
      have hb0 : 0 ≤ b := by rw [shootingZero_def] at hb; exact hb.1
      refine ⟨hb0, fun h ↦ h.elim (fun hp ↦ Set.disjoint_left.mp shootingPos_disjoint_shootingZero
        hp hb) (fun hU ↦ Set.disjoint_left.mp shootingNeg_disjoint_shootingZero
          (by rw [hneg_eq]; exact ⟨hU, hb0⟩) hb)⟩
    · rintro ⟨hb0, hnot⟩
      have hb_mem : b ∈ shootingPos β a ∪ shootingZero β a ∪ shootingNeg β a := by
        rw [shooting_union_eq_Ici hβ ha]; exact hb0
      rcases hb_mem with (hp | hz) | hn
      · exact (hnot (Or.inl hp)).elim
      · exact hz
      · rw [hneg_eq] at hn; exact (hnot (Or.inr hn.1)).elim
  rw [hzero_eq]; exact isClosed_Ici.sdiff (isOpen_shootingPos.union hU_open)

/-- **Lemma d.3 (nonemptiness of $\mathcal{B}^0$)**: for $\beta < 4$ and $a > 0$,
$\mathcal{B}^0$ is nonempty. -/
theorem nonempty_shootingZero {β a : ℝ} (hβ : β < 4) (ha : 0 < a) :
    (shootingZero β a).Nonempty := by
  by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
  obtain ⟨U, hU_open, hneg_eq⟩ := shootingNeg_eq_inter_Ici (β := β) (a := a)
  have hcov : Ici (0 : ℝ) ⊆ shootingPos β a ∪ U := fun b hb ↦ by
    have hb_mem : b ∈ shootingPos β a ∪ shootingZero β a ∪ shootingNeg β a := by
      rw [shooting_union_eq_Ici hβ ha]; exact hb
    rw [hempty] at hb_mem
    rcases hb_mem with (hp | h) | hn
    · exact Or.inl hp
    · exact h.elim
    · rw [hneg_eq] at hn; exact Or.inr hn.1
  obtain ⟨b₁, hb₁⟩ := nonempty_shootingPos hβ ha; obtain ⟨b₂, hb₂⟩ := nonempty_shootingNeg hβ ha
  obtain ⟨b, hb0, hb_pos, hb_U⟩ := isConnected_Ici.2 (shootingPos β a) U
    isOpen_shootingPos hU_open hcov
    ⟨b₁, (by rw [shootingPos_def] at hb₁; exact hb₁.1), hb₁⟩
    ⟨b₂, (by rw [shootingNeg_def] at hb₂; exact hb₂.1), by rw [hneg_eq] at hb₂; exact hb₂.1⟩
  exact Set.disjoint_left.mp shootingPos_disjoint_shootingNeg hb_pos
    (by rw [hneg_eq]; exact ⟨hb_U, hb0⟩)

private lemma strictMonoOn_domainWallRHS_Iic {β : ℝ} (hβ : β < 4) :
    StrictMonoOn (domainWallRHS β) (Iic 0) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Iic 0) (continuousOn_domainWallRHS_Iic hβ)
    (fun _ hu ↦ (hasDerivAt_domainWallRHS
      (bornInfeldRadical_pos_of_nonpos hβ (interior_Iic.subset hu).le)).hasDerivWithinAt)
    (fun u hu ↦
      have hr := bornInfeldRadical_pos_of_nonpos hβ (interior_Iic.subset hu).le
      div_pos (Real.exp_pos u) (mul_pos hr (Real.sqrt_pos.mpr hr)))

/-- **Lemma d.5 (asymptotic convergence of $u(t)$)**: for $\beta < 4$, $a > 0$, and
$b \in \mathcal{B}^0$, the forward solution satisfies $\lim_{t \to \infty} u(t) = 0$. -/
theorem tendsto_fst_zero_of_mem_shootingZero {β a b : ℝ} {x : ℝ → ℝ × ℝ}
    (hβ : β < 4) (hb : b ∈ shootingZero β a)
    (hx : ODE.IsGlobalForwardODESol (domainWallField β) (domainWallPhaseDomain β) (-a, b) x) :
    Tendsto (fun t ↦ (x t).1) atTop (𝓝 0) := by
  rw [shootingZero_def] at hb; obtain ⟨_, x₀, hx₀, hzero⟩ := hb
  have heq := ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_domainWallField β) hx hx₀
  have hpos_w : ∀ t ≥ (0 : ℝ), 0 < (x t).2 := fun t ht ↦ by rw [heq ht]; exact (hzero t ht).1
  have hneg_u : ∀ t ≥ (0 : ℝ), (x t).1 < 0 := fun t ht ↦ by rw [heq ht]; exact (hzero t ht).2
  have hu_mono_Ici : MonotoneOn (fun t ↦ (x t).1) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (continuous_fst.comp_continuousOn hx.continuousOn)
      (fun t ht ↦ by
        simpa using ((hx.hasDerivWithinAt (interior_subset ht)).mono
          interior_subset).hasFDerivWithinAt.fst.hasDerivWithinAt)
      (fun t ht ↦ (hpos_w t (interior_Ici.subset ht).le).le)
  let g : ℝ → ℝ := fun t ↦ (x (max t 0)).1
  have hg_mono : Monotone g := fun s t hst ↦
    hu_mono_Ici (le_max_right s 0) (le_max_right t 0) (max_le_max_right 0 hst)
  have hg_bdd : BddAbove (range g) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact (hneg_u _ (le_max_right t 0)).le⟩
  let u₀ : ℝ := ⨆ t : ℝ, g t
  have hlim_u : Tendsto (fun t ↦ (x t).1) atTop (𝓝 u₀) :=
    (tendsto_atTop_ciSup hg_mono hg_bdd).congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; simp [g, max_eq_left ht])
  have hu₀_zero : u₀ = 0 := by
    refine le_antisymm (ciSup_le fun t ↦ (hneg_u _ (le_max_right t 0)).le) ?_
    by_contra hlt; push Not at hlt
    have hrhs_neg : domainWallRHS β u₀ < 0 := domainWallRHS_neg hβ hlt
    have hw_le : ∀ t ≥ (0 : ℝ), (x t).2 ≤ b + domainWallRHS β u₀ * t := fun t ht ↦ by
      have h0 := sol_snd_le_of_rhs_le (hx.restrict_Icc ht) le_rfl ht le_rfl (fun s hs ↦
        (strictMonoOn_domainWallRHS_Iic hβ).monotoneOn (hneg_u s hs.1.le).le hlt.le
          (by simpa [g, max_eq_left hs.1.le] using le_ciSup hg_bdd s))
      rwa [hx.apply_zero, sub_zero] at h0
    let t₁ : ℝ := max 0 ((-b / domainWallRHS β u₀) + 1)
    have hprod_lt : domainWallRHS β u₀ * t₁ < -b := by
      have h1 := mul_lt_mul_of_neg_left
        (by linarith [le_max_right (0 : ℝ) ((-b / domainWallRHS β u₀) + 1)] :
          -b / domainWallRHS β u₀ < t₁) hrhs_neg
      rwa [mul_div_cancel₀ (-b) hrhs_neg.ne] at h1
    linarith [hw_le t₁ (le_max_left _ _), hpos_w t₁ (le_max_left _ _)]
  rwa [hu₀_zero] at hlim_u

/-- **Lemma d.5 (energy identity $b^2 = W_\beta(-a)$)**: for $\beta < 4$, $a > 0$, and
$b \in \mathcal{B}^0$, $b^2 = W_\beta(-a)$. -/
theorem sq_eq_domainWallPotential_of_mem_shootingZero {β a b : ℝ}
    (hβ : β < 4) (ha : 0 < a) (hb : b ∈ shootingZero β a) :
    b ^ 2 = domainWallPotential β (-a) := by
  have hb_copy := hb; rw [shootingZero_def] at hb_copy; obtain ⟨_, x, hx, hzero⟩ := hb_copy
  have hlim_pot : Tendsto (fun t ↦ domainWallPotential β (x t).1) atTop (𝓝 0) := by
    have h1 := (hasDerivAt_domainWallPotential hβ le_rfl).continuousAt.tendsto.comp
      (tendsto_fst_zero_of_mem_shootingZero hβ hb hx)
    rwa [domainWallPotential_zero] at h1
  let L : ℝ := b ^ 2 - domainWallPotential β (-a)
  have hlim_sum : Tendsto (fun t ↦ domainWallPotential β (x t).1 + L) atTop (𝓝 L) := by
    simpa using hlim_pot.add (tendsto_const_nhds (x := L))
  have hlim_w2 : Tendsto (fun t ↦ (x t).2 ^ 2) atTop (𝓝 L) := hlim_sum.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h1 := domainWallEnergy_const_of_isLocalForwardODESol hβ (hx.restrict_Icc ht)
      (fun s hs ↦ (hzero s hs.1).2.le) ⟨ht, le_rfl⟩
    dsimp only [L]; linarith)
  have hL_zero : L = 0 := by
    refine le_antisymm ?_ (ge_of_tendsto' hlim_w2 fun _ ↦ sq_nonneg _)
    by_contra hL_pos; push Not at hL_pos
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
      (hlim_w2.eventually (Ioi_mem_nhds (half_lt_self hL_pos)))
    let c : ℝ := Real.sqrt (L / 2); have hc_pos : 0 < c := Real.sqrt_pos.mpr (half_pos hL_pos)
    let T₁ : ℝ := max T₀ 0; have hT₁_nn : 0 ≤ T₁ := le_max_right _ _
    let t₁ : ℝ := T₁ + (a + 1) / c
    have hT₁_lt : T₁ < t₁ := by have := div_pos (by linarith : 0 < a + 1) hc_pos; linarith
    have hu_t₁ := sol_fst_ge_of_snd_ge (hx.restrict_Icc (hT₁_nn.trans hT₁_lt.le))
      (c := c) hT₁_nn hT₁_lt.le le_rfl (fun s hs ↦ by
        have hlt_sq : c ^ 2 < (x s).2 ^ 2 := by
          rw [Real.sq_sqrt (half_pos hL_pos).le]; exact hT₀ s ((le_max_left T₀ 0).trans hs.1.le)
        nlinarith [(hzero s (hT₁_nn.trans hs.1.le)).1, hc_pos])
    have hu_T₁ := sol_fst_ge_of_snd_ge (hx.restrict_Icc hT₁_nn) (c := 0) le_rfl hT₁_nn le_rfl
      (fun s hs ↦ (hzero s hs.1.le).1.le)
    rw [hx.apply_zero, sub_zero] at hu_T₁
    have hmul : c * (t₁ - T₁) = a + 1 := by
      dsimp only [t₁]; rw [add_sub_cancel_left, mul_div_cancel₀ _ hc_pos.ne']
    linarith [(hzero t₁ (hT₁_nn.trans hT₁_lt.le)).2]
  dsimp only [L] at hL_zero; linarith

/-- **Lemma d.5 (asymptotic convergence of $u'(t)$)**: for $\beta < 4$, $a > 0$, and
$b \in \mathcal{B}^0$, $\lim_{t \to \infty} u'(t) = 0$. -/
theorem tendsto_snd_zero_of_mem_shootingZero {β a b : ℝ} {x : ℝ → ℝ × ℝ}
    (hβ : β < 4) (ha : 0 < a) (hb : b ∈ shootingZero β a)
    (hx : ODE.IsGlobalForwardODESol (domainWallField β) (domainWallPhaseDomain β) (-a, b) x) :
    Tendsto (fun t ↦ (x t).2) atTop (𝓝 0) := by
  have hlim_pot : Tendsto (fun t ↦ domainWallPotential β (x t).1) atTop (𝓝 0) := by
    have h1 := (hasDerivAt_domainWallPotential hβ le_rfl).continuousAt.tendsto.comp
      (tendsto_fst_zero_of_mem_shootingZero hβ hb hx)
    rwa [domainWallPotential_zero] at h1
  have hsq_b := sq_eq_domainWallPotential_of_mem_shootingZero hβ ha hb
  rw [shootingZero_def] at hb; obtain ⟨_, x₀, hx₀, hzero⟩ := hb
  have heq := ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_domainWallField β) hx hx₀
  have hlim_w2 : Tendsto (fun t ↦ (x t).2 ^ 2) atTop (𝓝 0) := hlim_pot.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hE := domainWallEnergy_const_of_isLocalForwardODESol hβ (hx.restrict_Icc ht)
      (fun s hs ↦ by rw [heq hs.1]; exact (hzero s hs.1).2.le) ⟨ht, le_rfl⟩
    linarith)
  rw [Metric.tendsto_atTop] at hlim_w2 ⊢; intro ε hε
  obtain ⟨N, hN⟩ := hlim_w2 (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨max N 0, fun t ht ↦ ?_⟩
  have hw_pos : 0 < (x t).2 := by
    rw [heq ((le_max_right N 0).trans ht)]; exact (hzero t ((le_max_right N 0).trans ht)).1
  have h1 := hN t ((le_max_left N 0).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
  rw [Real.dist_eq, sub_zero, abs_of_pos hw_pos]; nlinarith

private lemma le_zero_of_mem_shootingZero {β a b₁ b₂ : ℝ} {x₁ x₂ : ℝ → ℝ × ℝ}
    (hβ : β < 4) (hb₁ : b₁ ∈ shootingZero β a) (hb₂ : b₂ ∈ shootingZero β a)
    (hx₁ : ODE.IsGlobalForwardODESol (domainWallField β) (domainWallPhaseDomain β) (-a, b₁) x₁)
    (hx₂ : ODE.IsGlobalForwardODESol (domainWallField β) (domainWallPhaseDomain β) (-a, b₂) x₂)
    (t : ℝ) (ht : 0 ≤ t) : (x₁ t).1 ≤ (x₂ t).1 := by
  by_contra hgt; push Not at hgt
  let w : ℝ → ℝ := fun s ↦ (x₁ s).1 - (x₂ s).1
  have hw0 : w 0 = 0 := by simp [w, hx₁.apply_zero, hx₂.apply_zero]
  have hlim_w : Tendsto w atTop (𝓝 0) := by
    simpa [w] using (tendsto_fst_zero_of_mem_shootingZero hβ hb₁ hx₁).sub
      (tendsto_fst_zero_of_mem_shootingZero hβ hb₂ hx₂)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim_w.eventually (Iio_mem_nhds (sub_pos.mpr hgt)))
  let B : ℝ := max (max R t) 1
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, le_rfl, zero_le_one.trans (le_max_right _ _)⟩
    ((continuous_fst.comp_continuousOn (hx₁.continuousOn.mono Icc_subset_Ici_self)).sub
      (continuous_fst.comp_continuousOn (hx₂.continuousOn.mono Icc_subset_Ici_self)))
  have hwt_le : w t ≤ w t₀ := ht₀_max ⟨ht, (le_max_right R t).trans (le_max_left _ _)⟩
  have hwt₀_pos : 0 < w t₀ := (sub_pos.mpr hgt).trans_le hwt_le
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 (fun h0 ↦ by rw [← h0] at hwt₀_pos; linarith)
  have ht₀_lt : t₀ < B := lt_of_le_of_ne ht₀_mem.2 (fun hB ↦ by
    have h1 := hR B ((le_max_left R t).trans (le_max_left _ _))
    rw [hB] at hwt_le; dsimp only [w] at hwt_le h1; linarith)
  have hw'_d : ∀ s > (0 : ℝ), HasDerivAt w ((x₁ s).2 - (x₂ s).2) s := fun s hs ↦
    (by simpa using (hx₁.hasDerivAt hs).hasFDerivAt.fst.hasDerivAt :
      HasDerivAt (fun r ↦ (x₁ r).1) (x₁ s).2 s).sub
      (by simpa using (hx₂.hasDerivAt hs).hasFDerivAt.fst.hasDerivAt :
        HasDerivAt (fun r ↦ (x₂ r).1) (x₂ s).2 s)
  have hw''_d : HasDerivAt (fun s ↦ (x₁ s).2 - (x₂ s).2)
      (domainWallRHS β (x₁ t₀).1 - domainWallRHS β (x₂ t₀).1) t₀ :=
    (by simpa [domainWallField_apply] using (hx₁.hasDerivAt ht₀_pos).hasFDerivAt.snd.hasDerivAt :
      HasDerivAt (fun r ↦ (x₁ r).2) (domainWallRHS β (x₁ t₀).1) t₀).sub
      (by simpa [domainWallField_apply] using (hx₂.hasDerivAt ht₀_pos).hasFDerivAt.snd.hasDerivAt :
        HasDerivAt (fun r ↦ (x₂ r).2) (domainWallRHS β (x₂ t₀).1) t₀)
  have h2_nonpos := hasDerivAt_second_deriv_nonpos_of_isLocalMax
    (f'' := fun s ↦ domainWallRHS β (x₁ s).1 - domainWallRHS β (x₂ s).1)
    (Filter.mem_of_superset (Icc_mem_nhds ht₀_pos ht₀_lt) fun s hs ↦ ht₀_max hs)
    (Filter.mem_of_superset (Ioi_mem_nhds ht₀_pos) fun s hs ↦ hw'_d s hs) hw''_d
  rw [shootingZero_def] at hb₁; obtain ⟨_, y₁, hy₁, hz₁⟩ := hb₁
  have hu₁_neg : (x₁ t₀).1 < 0 := by
    rw [ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_domainWallField β) hx₁ hy₁ ht₀_mem.1]
    exact (hz₁ t₀ ht₀_mem.1).2
  have hu₂_lt : (x₂ t₀).1 < (x₁ t₀).1 := sub_pos.mp hwt₀_pos
  linarith [strictMonoOn_domainWallRHS_Iic hβ (hu₂_lt.trans hu₁_neg).le hu₁_neg.le hu₂_lt]

/-- **Lemma d.4 (uniqueness of $b \in \mathcal{B}^0$)**: for $\beta < 4$ and $a > 0$,
$\mathcal{B}^0$ contains at most one point. -/
theorem subsingleton_shootingZero {β a : ℝ} (hβ : β < 4) :
    (shootingZero β a).Subsingleton := by
  intro b₁ hb₁ b₂ hb₂
  have hb₁' := hb₁; have hb₂' := hb₂; rw [shootingZero_def] at hb₁' hb₂'
  obtain ⟨_, x₁, hx₁, _⟩ := hb₁'; obtain ⟨_, x₂, hx₂, _⟩ := hb₂'
  have heq_u : ∀ t ≥ (0 : ℝ), (x₁ t).1 = (x₂ t).1 := fun t ht ↦
    le_antisymm (le_zero_of_mem_shootingZero hβ hb₁ hb₂ hx₁ hx₂ t ht)
      (le_zero_of_mem_shootingZero hβ hb₂ hb₁ hx₂ hx₁ t ht)
  have hd1 : HasDerivWithinAt (fun t ↦ (x₁ t).1) b₁ (Ici 0) 0 := by
    have h1 := hx₁.hasDerivWithinAt le_rfl; rw [hx₁.apply_zero, domainWallField_apply] at h1
    simpa using h1.hasFDerivWithinAt.fst.hasDerivWithinAt
  have hd2 : HasDerivWithinAt (fun t ↦ (x₂ t).1) b₂ (Ici 0) 0 := by
    have h2 := hx₂.hasDerivWithinAt le_rfl; rw [hx₂.apply_zero, domainWallField_apply] at h2
    simpa using h2.hasFDerivWithinAt.fst.hasDerivWithinAt
  exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Ici 0) hd1 (hd2.congr heq_u (heq_u 0 le_rfl))

/-- Energy formula $b = \sqrt{W_\beta(-a)}$ for the unique element $b \in \mathcal{B}^0$. -/
theorem eq_sqrt_domainWallPotential_of_mem_shootingZero {β a b : ℝ}
    (hβ : β < 4) (ha : 0 < a) (hb : b ∈ shootingZero β a) :
    b = Real.sqrt (domainWallPotential β (-a)) := by
  have hb0 : 0 ≤ b := by rw [shootingZero_def] at hb; exact hb.1
  rw [← sq_eq_domainWallPotential_of_mem_shootingZero hβ ha hb, Real.sqrt_sq hb0]

/-- **Lemma d.3 & Lemma d.4 combined**: for $\beta < 4$ and $a > 0$, there exists a unique
$b \in \mathcal{B}^0$, and it satisfies $b > 0$ and $b = \sqrt{W_\beta(-a)}$. -/
theorem existsUnique_mem_shootingZero {β a : ℝ} (hβ : β < 4) (ha : 0 < a) :
    ∃! b : ℝ, b ∈ shootingZero β a :=
  let ⟨b, hb⟩ := nonempty_shootingZero hβ ha
  ⟨b, hb, fun _ hb' ↦ subsingleton_shootingZero hβ hb' hb⟩

/-! ### 4. Proposition 2.1: Existence, Uniqueness, and Translation Uniqueness -/

private lemma existsUnique_right_branch_ivp {β a b : ℝ} (hβ : β < 4) (ha : 0 < a) (hb : 0 < b) :
    ∃ Xp : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (domainWallField β) (domainWallPhaseDomain β) (-a, -b) Xp ∧
      (∀ t ≥ (0 : ℝ), (Xp t).1 ≤ -a ∧ (Xp t).2 ≤ -b) ∧
      Tendsto (fun t ↦ (Xp t).1) atTop atBot ∧
      Tendsto (fun t ↦ (Xp t).2) atTop atBot := by
  have htrap : ∀ T ≥ (0 : ℝ), ∀ x : ℝ → ℝ × ℝ,
      ODE.IsLocalForwardODESol (domainWallField β) (domainWallPhaseDomain β) (-a, -b) T x →
      ∀ t ∈ Icc 0 T, (x t).1 ≤ -a ∧ (x t).2 ≤ -b := by
    intro T hT x hx
    have hS_closed : IsClosed {t ∈ Icc 0 T | 0 ≤ (x t).1 ∨ 0 ≤ (x t).2} := by
      rw [show {t ∈ Icc 0 T | 0 ≤ (x t).1 ∨ 0 ≤ (x t).2} =
        {t ∈ Icc 0 T | 0 ≤ (x t).1} ∪ {t ∈ Icc 0 T | 0 ≤ (x t).2} by
        ext t; simp only [mem_ofPred_eq, mem_union]; tauto]
      exact (isClosed_Icc_inter_ge (continuous_fst.comp_continuousOn hx.continuousOn)).union
        (isClosed_Icc_inter_ge (continuous_snd.comp_continuousOn hx.continuousOn))
    have hall_neg : ∀ t ∈ Icc 0 T, (x t).1 < 0 ∧ (x t).2 < 0 := fun t ht ↦ by
      by_contra hnot; push Not at hnot
      obtain ⟨tstar, htstar_mem, htstar_P, hlt_star⟩ := exists_min_of_isClosed_Icc hS_closed ht
        (if h1 : 0 ≤ (x t).1 then Or.inl h1 else Or.inr (hnot (not_le.mp h1)))
      have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1 (by
        rintro rfl; have h0' := hx.apply_zero
        rcases htstar_P with h1 | h2 <;> (rw [h0'] at *; linarith))
      have hu_neg_all : ∀ s ∈ Icc 0 tstar, (x s).1 < 0 := fun s hs ↦ by
        have h0 := sol_fst_le_of_snd_le hx le_rfl hs.1 (hs.2.trans htstar_mem.2) (fun r hr ↦ by
          have hnr := hlt_star r ⟨hr.1.le, hr.2.trans_le hs.2⟩; push Not at hnr; exact hnr.2.le)
        rw [hx.apply_zero] at h0; linarith
      have hw_star : (x tstar).2 < 0 := by
        have h0 := sol_snd_le_of_rhs_le hx le_rfl htstar_pos.le htstar_mem.2
          (fun r hr ↦ (domainWallRHS_neg hβ (hu_neg_all r (Ioo_subset_Icc_self hr))).le)
        rw [hx.apply_zero] at h0; linarith
      have hu_star : (x tstar).1 < 0 := hu_neg_all tstar ⟨htstar_pos.le, le_rfl⟩
      rcases htstar_P with h1 | h2 <;> linarith
    intro t ht
    have h1 := sol_fst_le_of_snd_le hx le_rfl ht.1 ht.2
      (fun r hr ↦ (hall_neg r ⟨hr.1.le, hr.2.le.trans ht.2⟩).2.le)
    have h2 := sol_snd_le_of_rhs_le hx le_rfl ht.1 ht.2
      (fun r hr ↦ (domainWallRHS_neg hβ (hall_neg r ⟨hr.1.le, hr.2.le.trans ht.2⟩).1).le)
    rw [hx.apply_zero] at h1 h2; exact ⟨by linarith, by linarith⟩
  obtain ⟨Xp, hXp, _⟩ := existsUnique_globalForwardODESol_of_nonpos hβ
    (by linarith : ((-a, -b) : ℝ × ℝ).1 ≤ 0)
    (fun T hT x hx t ht ↦ (htrap T hT x hx t ht).1.trans (by linarith))
  have hbounds : ∀ t ≥ (0 : ℝ), (Xp t).1 ≤ -a ∧ (Xp t).2 ≤ -b := fun t ht ↦
    htrap t ht Xp (hXp.restrict_Icc ht) t ⟨ht, le_rfl⟩
  refine ⟨Xp, hXp, hbounds, tendsto_atBot_of_linear_upper (-a) b hb fun t ht ↦ ?_,
    tendsto_atBot_of_linear_upper (-b) (-domainWallRHS β (-a))
      (neg_pos.mpr (domainWallRHS_neg hβ (by linarith))) fun t ht ↦ ?_⟩
  · have h0 := sol_fst_le_of_snd_le (hXp.restrict_Icc ht) le_rfl ht le_rfl
      (fun s hs ↦ (hbounds s hs.1.le).2)
    rw [hXp.apply_zero, sub_zero] at h0; linarith
  · have h0 := sol_snd_le_of_rhs_le (hXp.restrict_Icc ht) (c := domainWallRHS β (-a)) le_rfl ht
      le_rfl (fun s hs ↦ (strictMonoOn_domainWallRHS_Iic hβ).monotoneOn
        ((hbounds s hs.1.le).1.trans (by linarith)) (by linarith : -a ≤ 0) (hbounds s hs.1.le).1)
    rw [hXp.apply_zero, sub_zero] at h0; rw [neg_mul, sub_neg_eq_add]; exact h0

private lemma exists_wall_of_mem_shootingZero {β a b : ℝ}
    (hβ : β < 4) (ha : 0 < a) (hb : b ∈ shootingZero β a) :
    0 < b ∧ ∃ u : ℝ → ℝ, IsHiggsToMagneticWall β u ∧ u 0 = -a ∧ deriv u 0 = -b := by
  have hb_copy := hb; rw [shootingZero_def] at hb_copy
  have hb_pos : 0 < b := lt_of_le_of_ne hb_copy.1 (by
    rintro rfl
    exact Set.disjoint_left.mp shootingNeg_disjoint_shootingZero (zero_mem_shootingNeg hβ ha) hb)
  obtain ⟨_, Xm, hXm, hzero⟩ := hb_copy
  obtain ⟨Xp, hXp, _, hlim_up, _⟩ := existsUnique_right_branch_ivp hβ ha hb_pos
  let X : ℝ → ℝ × ℝ := fun x ↦ if x ≤ 0 then ((Xm (-x)).1, -(Xm (-x)).2) else Xp x
  have hX0 : X 0 = (-a, -b) := by simp [X, hXm.apply_zero]
  have hX_left : EqOn X (fun x ↦ ((Xm (-x)).1, -(Xm (-x)).2)) (Iic 0) := fun _ hx ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iic.mp hx) h
  have hX_right : EqOn X Xp (Ici 0) := fun x hx ↦
    (eq_or_lt_of_le hx).elim (fun h ↦ by subst h; simp [X, hXm.apply_zero, hXp.apply_zero])
      (fun h ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h' (not_le.mpr h))
  have hd_left : ∀ x ∈ Iic (0 : ℝ), HasDerivWithinAt X (domainWallField β (X x)) (Iic 0) x := by
    intro x hx
    have hmaps : MapsTo (fun t : ℝ ↦ -t) (Iic 0) (Ici 0) := fun _ ht ↦ neg_nonneg.mpr ht
    have hd_neg : HasDerivWithinAt (fun t : ℝ ↦ Xm (-t))
        (-(domainWallField β (Xm (-x)))) (Iic 0) x := by
      simpa only [Function.comp_def, neg_one_smul] using
        (hXm.hasDerivWithinAt (hmaps hx)).scomp x (hasDerivAt_neg x).hasDerivWithinAt hmaps
    rw [hX_left hx]
    have h1 : HasDerivWithinAt (fun t ↦ (Xm (-t)).1) (-(Xm (-x)).2) (Iic 0) x := by
      simpa [domainWallField_apply] using hd_neg.hasFDerivWithinAt.fst.hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun t ↦ -(Xm (-t)).2) (domainWallRHS β (Xm (-x)).1) (Iic 0) x := by
      have hsnd := hd_neg.hasFDerivWithinAt.snd.hasDerivWithinAt
      rw [domainWallField_apply] at hsnd; exact hsnd.neg.congr_deriv (by simp)
    have h12 : HasDerivWithinAt (fun t ↦ ((Xm (-t)).1, -(Xm (-t)).2))
        (domainWallField β ((Xm (-x)).1, -(Xm (-x)).2)) (Iic 0) x := by
      rw [domainWallField_apply]; exact h1.prodMk h2
    exact h12.congr hX_left (hX_left hx)
  have hd_right : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt X (domainWallField β (X x)) (Ici 0) x :=
    fun x hx ↦ by rw [hX_right hx]; exact (hXp.hasDerivWithinAt hx).congr hX_right (hX_right hx)
  have hX_sol : ODE.IsGlobalODESol (domainWallField β) (domainWallPhaseDomain β) (-a, -b) X :=
    ⟨hX0, fun x ↦ if hx : x ≤ 0 then by
        rw [hX_left hx]
        exact mem_domainWallPhaseDomain_of_nonpos hβ (hzero (-x) (neg_nonneg.mpr hx)).2.le _
      else by rw [hX_right (not_le.mp hx).le]; exact hXp.mem_domain (not_le.mp hx).le,
      fun x ↦ by
        rcases lt_trichotomy x 0 with hlt | rfl | hgt
        · exact (hd_left x hlt.le).hasDerivAt (Iic_mem_nhds hlt)
        · have hu := (hd_left 0 le_rfl).union (hd_right 0 le_rfl)
          rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
        · exact (hd_right x hgt.le).hasDerivAt (Ici_mem_nhds hgt)⟩
  let u : ℝ → ℝ := fun x ↦ (X x).1
  have hdu : ∀ x : ℝ, HasDerivAt u (X x).2 x := fun x ↦ by
    simpa [u] using (hX_sol.hasDerivAt x).hasFDerivAt.fst.hasDerivAt
  have hdu_eq : deriv u = fun x ↦ (X x).2 := funext fun x ↦ (hdu x).deriv
  have hode : IsDomainWallODE β u := (isDomainWallODE_def β u).mpr fun x ↦
    ⟨mem_domainWallPhaseDomain_iff.mp (hX_sol.mem_domain x), by rw [hdu_eq]; exact hdu x, by
      rw [hdu_eq]
      simpa [u, domainWallField_apply] using (hX_sol.hasDerivAt x).hasFDerivAt.snd.hasDerivAt⟩
  exact ⟨hb_pos, u, (isHiggsToMagneticWall_def β u).mpr ⟨hode,
    ((tendsto_fst_zero_of_mem_shootingZero hβ hb hXm).comp tendsto_neg_atBot_atTop).congr' (by
      filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx; simp [u, X, hx]),
    hlim_up.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; simp [u, X, not_le.mpr hx])⟩,
    congrArg Prod.fst hX0, by rw [hdu_eq]; exact congrArg Prod.snd hX0⟩

private lemma mem_shootingZero_of_isHiggsToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hu : IsHiggsToMagneticWall β u) : -deriv u 0 ∈ shootingZero β (-u 0) := by
  have huneg := neg_of_isHiggsToMagneticWall hu
  have hdu_neg := deriv_neg_of_isHiggsToMagneticWall hu
  rw [isHiggsToMagneticWall_def, isDomainWallODE_def] at hu; rw [shootingZero_def]
  refine ⟨neg_nonneg.mpr (hdu_neg 0).le, fun t ↦ (u (-t), -deriv u (-t)),
    ⟨by simp, fun t _ ↦ mem_domainWallPhaseDomain_iff.mpr (hu.1 (-t)).1, fun t _ ↦ ?_⟩,
    fun t _ ↦ ⟨neg_pos.mpr (hdu_neg (-t)), huneg (-t)⟩⟩
  rw [domainWallField_apply]
  exact ((by simpa [Function.comp_def] using ((hu.1 (-t)).2.1).comp t (hasDerivAt_neg t) :
    HasDerivAt (fun s ↦ u (-s)) (-deriv u (-t)) t).prodMk
    ((by simpa [Function.comp_def] using ((hu.1 (-t)).2.2).comp t (hasDerivAt_neg t) :
      HasDerivAt (fun s ↦ deriv u (-s)) (-domainWallRHS β (u (-t))) t).neg.congr_deriv
      (by ring))).hasDerivWithinAt

/-- **Proposition 2.1 (existence and uniqueness of shooting slope $b > 0$)**: for any $\beta < 4$
and $a > 0$, there exists a unique $b > 0$ such that the initial value problem (2.4) with
$u(0) = -a$, $u'(0) = -b$ admits a global solution $u$ solving the Higgs-to-magnetic boundary value
problem (2.1)–(2.2). -/
theorem existsUnique_shooting_slope_ivp {β a : ℝ} (hβ : β < 4) (ha : 0 < a) :
    ∃! b : ℝ, 0 < b ∧ ∃ u : ℝ → ℝ,
      IsHiggsToMagneticWall β u ∧ u 0 = -a ∧ deriv u 0 = -b := by
  obtain ⟨b, hb_mem, hb_uniq⟩ := existsUnique_mem_shootingZero hβ ha
  obtain ⟨hb_pos, u, hu, hu0, hdu0⟩ := exists_wall_of_mem_shootingZero hβ ha hb_mem
  refine ⟨b, ⟨hb_pos, u, hu, hu0, hdu0⟩, fun b' ⟨_, u', hu', hu'0, hdu'0⟩ ↦ ?_⟩
  have hm := mem_shootingZero_of_isHiggsToMagneticWall hu'
  rw [hu'0, neg_neg, hdu'0, neg_neg] at hm; exact hb_uniq b' hm

/-- **Proposition 2.1 (full IVP existence and uniqueness)**: combines unique shooting slope $b > 0$
with global ODE uniqueness of $u$ for fixed $(a, b)$. -/
theorem prop_2_1_shooting_existence_uniqueness {β a : ℝ} (hβ : β < 4) (ha : 0 < a) :
    (∃! b : ℝ, 0 < b ∧ ∃ u : ℝ → ℝ,
      IsHiggsToMagneticWall β u ∧ u 0 = -a ∧ deriv u 0 = -b) ∧
    (∀ b : ℝ, ∀ u₁ u₂ : ℝ → ℝ,
      IsDomainWallODE β u₁ → u₁ 0 = -a → deriv u₁ 0 = -b →
      IsDomainWallODE β u₂ → u₂ 0 = -a → deriv u₂ 0 = -b → u₁ = u₂) := by
  refine ⟨existsUnique_shooting_slope_ivp hβ ha, fun b u₁ u₂ h1 hu1 hdu1 h2 hu2 hdu2 ↦ ?_⟩
  have hsol1 := (isDomainWallODE_iff_isGlobalODESol β u₁).mp h1
  have hsol2 := (isDomainWallODE_iff_isGlobalODESol β u₂).mp h2
  rw [hu1, hdu1] at hsol1; rw [hu2, hdu2] at hsol2
  ext x; exact congrArg Prod.fst
    (ODE.eqOn_univ_of_locallyLipschitzOn (locallyLipschitzOn_domainWallField β) hsol1 hsol2
      (mem_univ x))

/-- Existence of a Higgs-to-magnetic domain wall for every $\beta < 4$. -/
theorem exists_isHiggsToMagneticWall {β : ℝ} (hβ : β < 4) :
    ∃ u : ℝ → ℝ, IsHiggsToMagneticWall β u := by
  obtain ⟨_, ⟨_, u, hu, _, _⟩, _⟩ := existsUnique_shooting_slope_ivp hβ zero_lt_one; exact ⟨u, hu⟩

/-- Any two Higgs-to-magnetic domain walls agreeing at a single point $x_0 \in \mathbb{R}$ are
identical everywhere. -/
theorem eq_of_isHiggsToMagneticWall_of_apply_eq {β : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsHiggsToMagneticWall β u₁) (hu₂ : IsHiggsToMagneticWall β u₂)
    {x₀ : ℝ} (heq : u₁ x₀ = u₂ x₀) : u₁ = u₂ := by
  have hβ : β < 4 := lt_four_of_isHiggsToMagneticWall hu₁
  let v₁ : ℝ → ℝ := fun t ↦ u₁ (t + x₀); let v₂ : ℝ → ℝ := fun t ↦ u₂ (t + x₀)
  have hv₁ : IsHiggsToMagneticWall β v₁ := isHiggsToMagneticWall_shift hu₁ x₀
  have hv₂ : IsHiggsToMagneticWall β v₂ := isHiggsToMagneticWall_shift hu₂ x₀
  have hv0 : v₁ 0 = v₂ 0 := by simp [v₁, v₂, heq]
  have hdv0 : deriv v₁ 0 = deriv v₂ 0 := by
    have h1 := mem_shootingZero_of_isHiggsToMagneticWall hv₁
    have h2 := mem_shootingZero_of_isHiggsToMagneticWall hv₂
    rw [← hv0] at h2; linarith [subsingleton_shootingZero hβ h1 h2]
  have hsol₁ := (isDomainWallODE_iff_isGlobalODESol β v₁).mp
    ((isHiggsToMagneticWall_def β v₁).mp hv₁).1
  have hsol₂ := (isDomainWallODE_iff_isGlobalODESol β v₂).mp
    ((isHiggsToMagneticWall_def β v₂).mp hv₂).1
  rw [hv0, hdv0] at hsol₁
  ext x; simpa [v₁, v₂] using congrArg Prod.fst
    (ODE.eqOn_univ_of_locallyLipschitzOn (locallyLipschitzOn_domainWallField β) hsol₁ hsol₂
      (mem_univ (x - x₀)))

/-- **Uniqueness up to spatial translation**: any two Higgs-to-magnetic domain walls $u_1, u_2$
differ by a unique spatial shift $\tau \in \mathbb{R}$, i.e., $u_2(x) = u_1(x + \tau)$. -/
theorem existsUnique_shift_of_isHiggsToMagneticWall {β : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsHiggsToMagneticWall β u₁) (hu₂ : IsHiggsToMagneticWall β u₂) :
    ∃! τ : ℝ, ∀ x : ℝ, u₂ x = u₁ (x + τ) := by
  have hu₁' := (isHiggsToMagneticWall_def β u₁).mp hu₁; rw [isDomainWallODE_def] at hu₁'
  obtain ⟨x₁, hx₁⟩ := eventually_atBot.mp
    (hu₁'.2.1.eventually (Ioi_mem_nhds (neg_of_isHiggsToMagneticWall hu₂ 0)))
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp (hu₁'.2.2.eventually (eventually_lt_atBot (u₂ 0)))
  let b : ℝ := max x₂ (x₁ + 1)
  obtain ⟨τ, _, hτ⟩ := intermediate_value_Icc'
    ((by linarith : x₁ ≤ x₁ + 1).trans (le_max_right x₂ (x₁ + 1)))
    (fun y _ ↦ (hu₁'.1 y).2.1.continuousAt.continuousWithinAt)
    ⟨(hx₂ b (le_max_left _ _)).le, (hx₁ x₁ le_rfl).le⟩
  have heq_w : u₂ = fun x ↦ u₁ (x + τ) := eq_of_isHiggsToMagneticWall_of_apply_eq hu₂
    (isHiggsToMagneticWall_shift hu₁ τ) (x₀ := 0) (by rw [zero_add, hτ])
  refine ⟨τ, fun x ↦ congrFun heq_w x, fun τ' hτ' ↦ ?_⟩
  have h0 : u₁ τ' = u₁ τ := by
    have h1 := hτ' 0; rw [zero_add] at h1; exact h1.symm.trans hτ.symm
  exact (strictAnti_of_deriv_neg (deriv_neg_of_isHiggsToMagneticWall hu₁)).injective h0

/-! ### 5. Asymptotic Limits of $u'(x)$ and $u''(x)$ as $x \to \pm\infty$ -/

/-- For every Higgs-to-magnetic domain wall, $\lim_{x \to -\infty} u'(x) = 0$. -/
theorem tendsto_deriv_atBot_of_isHiggsToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hu : IsHiggsToMagneticWall β u) : Tendsto (deriv u) atBot (𝓝 0) := by
  have hβ : β < 4 := lt_four_of_isHiggsToMagneticWall hu
  have huneg := neg_of_isHiggsToMagneticWall hu
  have hdu_neg := deriv_neg_of_isHiggsToMagneticWall hu
  have hu' := (isHiggsToMagneticWall_def β u).mp hu; rw [isDomainWallODE_def] at hu'
  have hdu_anti : StrictAnti (deriv u) := strictAnti_of_deriv_neg fun x ↦ by
    rw [(hu'.1 x).2.2.deriv]; exact domainWallRHS_neg hβ (huneg x)
  have hmono_neg : Monotone (fun t : ℝ ↦ deriv u (-t)) := fun _ _ hst ↦
    hdu_anti.antitone (neg_le_neg hst)
  have hbdd : BddAbove (range (fun t : ℝ ↦ deriv u (-t))) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact (hdu_neg _).le⟩
  let L : ℝ := ⨆ t : ℝ, deriv u (-t)
  have hlim_bot : Tendsto (deriv u) atBot (𝓝 L) := by
    simpa [Function.comp_def] using
      (tendsto_atTop_ciSup hmono_neg hbdd).comp tendsto_neg_atBot_atTop
  have hL_zero : L = 0 := by
    refine le_antisymm (ciSup_le fun t ↦ (hdu_neg _).le) ?_
    by_contra hlt; push Not at hlt
    let x : ℝ := min (-1) (u 0 / (-L) - 1)
    have hx_le : x ≤ u 0 / (-L) - 1 := min_le_right _ _
    have h0 := linear_upper_of_hasDerivWithinAt_le (f' := deriv u) (c := L)
      (show x ≤ 0 from (min_le_left _ _).trans (by norm_num))
      (fun y _ ↦ (hu'.1 y).2.1.continuousAt.continuousWithinAt)
      (fun y _ ↦ (hu'.1 y).2.1.hasDerivWithinAt) (fun y _ ↦ by simpa using le_ciSup hbdd (-y))
    have h2 := mul_le_mul_of_nonneg_left (by linarith : -(u 0 / (-L)) + 1 ≤ -x) (neg_pos.mpr hlt).le
    have h3 : (-L) * (-(u 0 / (-L)) + 1) = -u 0 + (-L) := by
      rw [mul_add, mul_neg, mul_div_cancel₀ _ (neg_pos.mpr hlt).ne', mul_one]
    linarith [huneg x]
  rwa [hL_zero] at hlim_bot

/-- For every Higgs-to-magnetic domain wall, $\lim_{x \to +\infty} u'(x) = -\infty$. -/
theorem tendsto_deriv_atTop_of_isHiggsToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hu : IsHiggsToMagneticWall β u) : Tendsto (deriv u) atTop atBot := by
  have hβ : β < 4 := lt_four_of_isHiggsToMagneticWall hu
  have huneg := neg_of_isHiggsToMagneticWall hu
  have hu' := (isHiggsToMagneticWall_def β u).mp hu; rw [isDomainWallODE_def] at hu'
  have hu_anti : Antitone u := antitone_of_deriv_nonpos
    (fun x ↦ (hu'.1 x).2.1.differentiableAt)
    (fun x ↦ (deriv_neg_of_isHiggsToMagneticWall hu x).le)
  refine tendsto_atBot_of_linear_upper (deriv u 0) (-domainWallRHS β (u 0))
    (neg_pos.mpr (domainWallRHS_neg hβ (huneg 0))) fun x hx ↦ ?_
  have h0 := linear_upper_of_hasDerivWithinAt_le (f' := fun y ↦ domainWallRHS β (u y))
    (c := domainWallRHS β (u 0)) hx (fun y _ ↦ (hu'.1 y).2.2.continuousAt.continuousWithinAt)
    (fun y _ ↦ (hu'.1 y).2.2.hasDerivWithinAt) (fun y hy ↦
      (strictMonoOn_domainWallRHS_Iic hβ).monotoneOn (huneg y).le (huneg 0).le (hu_anti hy.1.le))
  rw [sub_zero] at h0; rw [neg_mul, sub_neg_eq_add]; exact h0

/-- Repaired equation (2.8): for every Higgs-to-magnetic domain wall,
$\lim_{x \to +\infty} u''(x) = -\frac{2}{\sqrt{4 - \beta}}$. -/
theorem tendsto_second_deriv_atTop_of_isHiggsToMagneticWall {β : ℝ} {u : ℝ → ℝ}
    (hu : IsHiggsToMagneticWall β u) :
    Tendsto (fun x ↦ deriv (deriv u) x) atTop (𝓝 (-2 / Real.sqrt (4 - β))) := by
  have hβ : β < 4 := lt_four_of_isHiggsToMagneticWall hu
  have hu' := (isHiggsToMagneticWall_def β u).mp hu; rw [isDomainWallODE_def] at hu'
  exact ((tendsto_domainWallRHS_atBot hβ).comp hu'.2.2).congr fun x ↦ ((hu'.1 x).2.2.deriv).symm

end Papers.arxiv_2307_06539
