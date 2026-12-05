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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2307_06539.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Counterexamples for Source Statement Discrepancies in the Born-Infeld Domain-Wall Problem

Counterexamples and sharpness witnesses on the domain-wall ODE and boundary-value predicates from
`Papers.arxiv_2307_06539.Defs`, proved under standard Lean axioms.

## Main declarations

- `exists_even_magneticToMagneticWall`, `exists_magneticToMagneticWall_zero`,
  `exists_magneticToMagneticWall_three`: construction of even magnetic-to-magnetic domain-wall
  solutions for every admissible $\beta < 4$ and peak value $u_0 < 0$ via compact-exit exclusion.
- `errata_ivp_positive_initial_value_no_wall`: nonexistence of Higgs-to-magnetic or
  magnetic-to-magnetic domain-wall solutions with positive initial value $u(0) = a > 0$, contrasted
  with existence at $u(0) = -a < 0$.
- `errata_second_deriv_not_tendsto_atBot`, `errata_second_deriv_witness_zero`: convergence of
  $u''(x)$ to the finite limit $-2 / \sqrt{4 - \beta}$ as $x \to +\infty$, refuting
  $\lim_{x \to \infty} u''(x) = -\infty$.
- `errata_magneticToMagnetic_zero_max_impossible`, `errata_magneticToMagnetic_zero_max_witness`:
  global maximum $u(x_0) = 0$ forces $u \equiv 0$ by ODE uniqueness, refuting
  `IsMagneticToMagneticWall β u`, whereas every $u_0 < 0$ admits a magnetic-to-magnetic wall.
- `errata_quadratic_coeff_beta_nonzero`, `errata_quadratic_coeff_witness_three`,
  `errata_linear_drift_witness_beta_zero`, `errata_higgsToMagnetic_shift_not_neg_half_sq_plus_O1`:
  failure of $u(x) = -x^2 / 2 + O(1)$ both for $\beta \in (-\infty, 4) \setminus \{0\}$ (exemplified
  at $\beta = 3$, where $u(x) / x^2 \to -1$) and at $\beta = 0, x_0 = 0$ for
  $u_0 = -(\cosh 2)^{-1} < 0$ (strictly positive linear drift $\ge 2 e^{-1} x + (1 - 4 e^{-1})$).
- `errata_ineq_2_10_eq_at_beta_zero`, `errata_ineq_2_10_reverses_for_neg_beta`,
  `errata_ineq_2_10_witness_neg_five`: equality at $\beta = 0$ and strict reversal for $\beta < 0$
  of the comparison inequalities for $F_\beta(u)$.

## Source correspondence

- `main.tex` (`arXiv:2307.06539v1`), Section 2: Theorem 2.1, Proposition 2.1, Proposition 2.2, and
  equations (2.4), (2.5), (2.8), (2.10), and (2.15).

## Formalization Notes

- Equations (2.4) and (2.5) print $u(0) = a > 0$ rather than $u(0) = -a < 0$.
- Equation (2.8) states $\lim_{x \to \infty} u''(x) = -\infty$, whereas
  $\lim_{x \to \infty} u''(x) = -2 / \sqrt{4 - \beta}$.
- Theorem 2.1(ii) allows $u(x_0) = u_0 \le 0$, whereas $u_0 = 0$ yields $u \equiv 0$; strict
  negativity $u_0 < 0$ is required.
- Theorem 2.1(i)-(ii), equation (2.15), and Proposition 2.2 write $u(x) = -x^2 / 2 + O(1)$, omitting
  both the $\beta$-dependent leading coefficient $-1 / \sqrt{4 - \beta}$ for $\beta \ne 0$ and the
  linear drift term $c_1 x$ (nonzero even at $\beta = 0, x_0 = 0$).
- Equation (2.10) states strict inequalities requiring $0 < \beta < 4$; equality holds at
  $\beta = 0$ and both inequalities reverse for $\beta < 0$.
-/

public section

namespace Papers.arxiv_2307_06539

open Set Filter Topology Asymptotics

/-! ### 1. Differential-Inequality Helpers and Symmetric Domain-Wall Construction -/

private theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem ge_of_hasDerivAt_nonneg_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Ioo a b, 0 ≤ f' x) : f a ≤ f b := by
  have hmono : MonotoneOn f (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc a b) hf ?_ ?_
    · intro x hx; rw [interior_Icc] at hx; exact (hf' x hx).hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx; exact hnn x hx
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

private theorem le_of_hasDerivAt_nonpos_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hnp : ∀ x ∈ Ioo a b, f' x ≤ 0) : f b ≤ f a := by
  have h := ge_of_hasDerivAt_nonneg_Icc hab hf.neg (fun x hx ↦ (hf' x hx).neg)
    (fun x hx ↦ neg_nonneg.mpr (hnp x hx))
  simp only [Pi.neg_apply] at h
  linarith

private theorem quad_lower_of_second_deriv_ge {f f' f'' : ℝ → ℝ} {x₀ c : ℝ}
    (hf : ∀ x ≥ x₀, HasDerivAt f (f' x) x) (hf' : ∀ x ≥ x₀, HasDerivAt f' (f'' x) x)
    (hge : ∀ x ≥ x₀, c ≤ f'' x) {x : ℝ} (hx : x₀ ≤ x) :
    f x₀ + f' x₀ * (x - x₀) + (c / 2) * (x - x₀) ^ 2 ≤ f x := by
  have hg₁ : ∀ s ≥ x₀, HasDerivAt (fun t ↦ f' t - f' x₀ - c * (t - x₀)) (f'' s - c) s := by
    intro s hs
    have hlin : HasDerivAt (fun t ↦ c * (t - x₀)) c s :=
      (((hasDerivAt_id s).sub_const x₀).const_mul c).congr_deriv (mul_one c)
    exact ((hf' s hs).sub_const (f' x₀)).sub hlin
  have hf'_lb : ∀ s ≥ x₀, 0 ≤ f' s - f' x₀ - c * (s - x₀) := by
    intro s hs
    have h0 := ge_of_hasDerivAt_nonneg_Icc hs
      (fun t ht ↦ (hg₁ t ht.1).continuousAt.continuousWithinAt)
      (fun t ht ↦ hg₁ t ht.1.le) (fun t ht ↦ sub_nonneg.mpr (hge t ht.1.le))
    linarith [show f' x₀ - f' x₀ - c * (x₀ - x₀) = 0 by ring]
  have hg₂ : ∀ s ≥ x₀,
      HasDerivAt (fun t ↦ f t - f x₀ - f' x₀ * (t - x₀) - (c / 2) * (t - x₀) ^ 2)
        (f' s - f' x₀ - c * (s - x₀)) s := by
    intro s hs
    have hd : HasDerivAt (fun t : ℝ ↦ t - x₀) 1 s := (hasDerivAt_id s).sub_const x₀
    have h1 : HasDerivAt (fun t ↦ f' x₀ * (t - x₀)) (f' x₀) s :=
      (hd.const_mul (f' x₀)).congr_deriv (mul_one _)
    have hsq : HasDerivAt (fun t ↦ (t - x₀) ^ 2) (2 * (s - x₀)) s := by
      have hm := hd.mul hd
      have hfn : (fun t ↦ (t - x₀) ^ 2) = ((fun t ↦ t - x₀) * (fun t ↦ t - x₀)) := by
        ext t; simp [sq]
      rw [hfn]; exact hm.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t ↦ (c / 2) * (t - x₀) ^ 2) (c * (s - x₀)) s :=
      (hsq.const_mul (c / 2)).congr_deriv (by ring)
    exact (((hf s hs).sub_const (f x₀)).sub h1).sub h2
  have h0 := ge_of_hasDerivAt_nonneg_Icc hx
    (fun t ht ↦ (hg₂ t ht.1).continuousAt.continuousWithinAt)
    (fun t ht ↦ hg₂ t ht.1.le) (fun t ht ↦ hf'_lb t ht.1.le)
  linarith [show f x₀ - f x₀ - f' x₀ * (x₀ - x₀) - (c / 2) * (x₀ - x₀) ^ 2 = 0 by ring]

private theorem quad_upper_of_second_deriv_le {f f' f'' : ℝ → ℝ} {x₀ c : ℝ}
    (hf : ∀ x ≥ x₀, HasDerivAt f (f' x) x) (hf' : ∀ x ≥ x₀, HasDerivAt f' (f'' x) x)
    (hle : ∀ x ≥ x₀, f'' x ≤ c) {x : ℝ} (hx : x₀ ≤ x) :
    f x ≤ f x₀ + f' x₀ * (x - x₀) + (c / 2) * (x - x₀) ^ 2 := by
  have h := quad_lower_of_second_deriv_ge (f := fun t ↦ -f t) (f' := fun t ↦ -f' t)
    (f'' := fun t ↦ -f'' t) (x₀ := x₀) (c := -c)
    (fun s hs ↦ (hf s hs).neg) (fun s hs ↦ (hf' s hs).neg) (fun s hs ↦ neg_le_neg (hle s hs)) hx
  linarith

private theorem tendsto_sub_const_atTop (c : ℝ) : Tendsto (fun x : ℝ ↦ x - c) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (b + c)] with x hx
  linarith

private theorem tendsto_sub_const_atBot (c : ℝ) : Tendsto (fun x : ℝ ↦ x - c) atBot atBot := by
  rw [Filter.tendsto_atBot]
  intro b
  filter_upwards [eventually_le_atBot (b + c)] with x hx
  linarith

private theorem not_tendsto_atBot_of_tendsto_nhds {l : Filter ℝ} [NeBot l] {f : ℝ → ℝ} {L : ℝ}
    (hL : Tendsto f l (𝓝 L)) : ¬ Tendsto f l atBot := by
  intro hbot
  obtain ⟨x, hx1, hx2⟩ := ((hL.eventually (Ioi_mem_nhds (by linarith : L - 1 < L))).and
    (hbot.eventually (eventually_lt_atBot (L - 1)))).exists
  linarith

private theorem not_isBigO_one_of_tendsto_norm_atTop {l : Filter ℝ} [NeBot l] {f : ℝ → ℝ}
    (htend : Tendsto (fun x ↦ ‖f x‖) l atTop) :
    ¬ IsBigO l f (fun _ : ℝ ↦ (1 : ℝ)) := by
  intro hO
  obtain ⟨C, hC⟩ := isBigO_iff.mp hO
  obtain ⟨x, hx1, hx2⟩ := (hC.and (htend.eventually (eventually_ge_atTop (max C 0 + 1)))).exists
  simp only [norm_one, mul_one] at hx1
  linarith [le_max_left C 0]

private theorem local_trap_of_zero_slope {β u₀ T : ℝ} (hβ : β < 4) (hu₀ : u₀ < 0) {X : ℝ → ℝ × ℝ}
    (hX : ODE.IsLocalForwardODESol (domainWallField β) (domainWallPhaseDomain β) (u₀, 0) T X) :
    let m := Real.sqrt (min 1 (1 - β / 4))
    ∀ t ∈ Icc 0 T,
      u₀ - T ^ 2 / m ≤ (X t).1 ∧ (X t).1 ≤ u₀ ∧ -(T / m) ≤ (X t).2 ∧ (X t).2 ≤ 0 := by
  intro m
  have hm_pos : 0 < m := Real.sqrt_pos.mpr (lt_min zero_lt_one (by linarith))
  have hX_cont : ContinuousOn X (Icc 0 T) := hX.continuousOn
  have hu0 : (X 0).1 = u₀ := congrArg Prod.fst hX.apply_zero
  have hw0 : (X 0).2 = 0 := congrArg Prod.snd hX.apply_zero
  have hderiv : ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ (X s).1) (X t).2 t ∧
      HasDerivAt (fun s ↦ (X s).2) (domainWallRHS β (X t).1) t := by
    intro t ht
    have hd := hX.hasDerivAt ht
    rw [domainWallField_apply] at hd
    exact ⟨by simpa using hd.hasFDerivAt.fst.hasDerivAt,
      by simpa using hd.hasFDerivAt.snd.hasDerivAt⟩
  have hu_neg : ∀ t ∈ Icc 0 T, (X t).1 < 0 := by
    by_contra! hbad
    let clamp : ℝ → ℝ := fun t ↦ max 0 (min T t)
    have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc 0 T := fun t ↦
      ⟨le_max_left _ _, max_le hX.nonneg (min_le_left _ _)⟩
    have hclamp_cont : Continuous clamp :=
      continuous_const.max (continuous_const.min continuous_id)
    have hg_cont : Continuous (fun t ↦ (X (clamp t)).1) :=
      continuous_fst.comp (hX_cont.comp_continuous hclamp_cont hclamp_mem)
    let S : Set ℝ := Icc 0 T ∩ (fun t ↦ (X (clamp t)).1) ⁻¹' Ici 0
    have hclamp_eq : ∀ t ∈ Icc 0 T, clamp t = t := fun t ht ↦ by
      dsimp [clamp]; rw [min_eq_right ht.2, max_eq_right ht.1]
    have hS_ne : S.Nonempty := by
      obtain ⟨t, ht, h0⟩ := hbad
      exact ⟨t, ht, by change 0 ≤ (X (clamp t)).1; rwa [hclamp_eq t ht]⟩
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_Ici.preimage hg_cont)
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    let t₁ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₁_ge : 0 ≤ (X t₁).1 := by
      have h : 0 ≤ (X (clamp t₁)).1 := ht₁_mem.2
      rwa [hclamp_eq t₁ ht₁_mem.1] at h
    have ht₁_pos : 0 < t₁ := by
      rcases ht₁_mem.1.1.eq_or_lt with heq | hlt
      · exfalso; linarith [show (X t₁).1 = u₀ by rw [← heq, hu0]]
      · exact hlt
    have hw_np : ∀ s ∈ Icc 0 t₁, (X s).2 ≤ 0 := by
      intro s hs
      have h := le_of_hasDerivAt_nonpos_Icc (f := fun r ↦ (X r).2) hs.1
        ((continuous_snd.comp_continuousOn hX_cont).mono
          (Icc_subset_Icc_right (hs.2.trans ht₁_mem.1.2)))
        (fun r hr ↦ (hderiv r ⟨hr.1, hr.2.trans_le (hs.2.trans ht₁_mem.1.2)⟩).2)
        (fun r hr ↦ by
          have hr_neg : (X r).1 < 0 := by
            by_contra hge; push Not at hge
            have hr_icc : r ∈ Icc 0 T := ⟨hr.1.le, (hr.2.le.trans hs.2).trans ht₁_mem.1.2⟩
            have hrS : r ∈ S := ⟨hr_icc, by change 0 ≤ (X (clamp r)).1; rwa [hclamp_eq r hr_icc]⟩
            linarith [csInf_le hS_bdd hrS, hr.2, hs.2]
          exact (domainWallRHS_neg hβ hr_neg).le)
      linarith
    have hu_le_t₁ := le_of_hasDerivAt_nonpos_Icc (f := fun r ↦ (X r).1) ht₁_pos.le
      ((continuous_fst.comp_continuousOn hX_cont).mono (Icc_subset_Icc_right ht₁_mem.1.2))
      (fun r hr ↦ (hderiv r ⟨hr.1, hr.2.trans_le ht₁_mem.1.2⟩).1)
      (fun r hr ↦ hw_np r (Ioo_subset_Icc_self hr))
    linarith
  have hw_np : ∀ s ∈ Icc 0 T, (X s).2 ≤ 0 := by
    intro s hs
    have h := le_of_hasDerivAt_nonpos_Icc (f := fun r ↦ (X r).2) hs.1
      ((continuous_snd.comp_continuousOn hX_cont).mono (Icc_subset_Icc_right hs.2))
      (fun r hr ↦ (hderiv r ⟨hr.1, hr.2.trans_le hs.2⟩).2)
      (fun r hr ↦ (domainWallRHS_neg hβ (hu_neg r ⟨hr.1.le, hr.2.le.trans hs.2⟩)).le)
    linarith
  have hu_le : ∀ s ∈ Icc 0 T, (X s).1 ≤ u₀ := by
    intro s hs
    have h := le_of_hasDerivAt_nonpos_Icc (f := fun r ↦ (X r).1) hs.1
      ((continuous_fst.comp_continuousOn hX_cont).mono (Icc_subset_Icc_right hs.2))
      (fun r hr ↦ (hderiv r ⟨hr.1, hr.2.trans_le hs.2⟩).1)
      (fun r hr ↦ hw_np r ⟨hr.1.le, hr.2.le.trans hs.2⟩)
    linarith
  have hw_lb : ∀ s ∈ Icc 0 T, -(T / m) ≤ (X s).2 := by
    intro s hs
    have h := ge_of_hasDerivAt_nonneg_Icc (f := fun r ↦ (X r).2 + (1 / m) * r) hs.1
      (((continuous_snd.comp_continuousOn hX_cont).add
        (continuous_const.mul continuous_id).continuousOn).mono (Icc_subset_Icc_right hs.2))
      (fun r hr ↦ (hderiv r ⟨hr.1, hr.2.trans_le hs.2⟩).2.add
        (((hasDerivAt_id r).const_mul (1 / m)).congr_deriv (mul_one _)))
      (fun r hr ↦ by
        have hur : (X r).1 ≤ 0 := (hu_neg r ⟨hr.1.le, hr.2.le.trans hs.2⟩).le
        have hrad_ge : m ≤ Real.sqrt (bornInfeldRadical β (X r).1) :=
          Real.sqrt_le_sqrt (bornInfeldRadical_ge_min hur)
        have h1 : (1 - Real.exp (X r).1) / Real.sqrt (bornInfeldRadical β (X r).1) ≤ 1 / m :=
          (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (X r).1])
            (Real.sqrt_nonneg _)).trans (one_div_le_one_div_of_le hm_pos hrad_ge)
        rw [domainWallRHS_apply]
        linarith [show (Real.exp (X r).1 - 1) / Real.sqrt (bornInfeldRadical β (X r).1) =
          -((1 - Real.exp (X r).1) / Real.sqrt (bornInfeldRadical β (X r).1)) by ring])
    have hsm : (1 / m) * s ≤ T / m := by
      have hm_inv := mul_le_mul_of_nonneg_right hs.2 (inv_nonneg.mpr hm_pos.le)
      linarith [show (1 / m) * s = s * m⁻¹ by ring, show T / m = T * m⁻¹ by ring]
    linarith [show (X 0).2 + (1 / m) * 0 = 0 by rw [hw0]; ring]
  intro t ht
  have hu_lb := ge_of_hasDerivAt_nonneg_Icc (f := fun r ↦ (X r).1 + (T / m) * r) ht.1
    (((continuous_fst.comp_continuousOn hX_cont).add
      (continuous_const.mul continuous_id).continuousOn).mono (Icc_subset_Icc_right ht.2))
    (fun r hr ↦ (hderiv r ⟨hr.1, hr.2.trans_le ht.2⟩).1.add
      (((hasDerivAt_id r).const_mul (T / m)).congr_deriv (mul_one _)))
    (fun r hr ↦ by linarith [hw_lb r ⟨hr.1.le, hr.2.le.trans ht.2⟩])
  have htm : (T / m) * t ≤ T ^ 2 / m := by
    calc (T / m) * t ≤ (T / m) * T :=
        mul_le_mul_of_nonneg_left ht.2 (div_nonneg hX.nonneg hm_pos.le)
      _ = T ^ 2 / m := by ring
  refine ⟨?_, hu_le t ht, hw_lb t ht, hw_np t ht⟩
  linarith [show (X 0).1 + (T / m) * 0 = u₀ by rw [hu0]; ring]

private theorem exists_globalForward_of_zero_slope {β u₀ : ℝ} (hβ : β < 4) (hu₀ : u₀ < 0) :
    ∃ X : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (domainWallField β) (domainWallPhaseDomain β) (u₀, 0) X ∧
      ∀ t ≥ (0 : ℝ), (X t).1 ≤ u₀ ∧ (X t).2 ≤ 0 := by
  have hx₀_mem : (u₀, (0 : ℝ)) ∈ domainWallPhaseDomain β :=
    mem_domainWallPhaseDomain_of_nonpos hβ hu₀.le 0
  rcases ODE.exists_globalForwardODESol_or_compact_exit (isOpen_domainWallPhaseDomain β)
      (locallyLipschitzOn_domainWallField β) hx₀_mem with ⟨X, hX, _⟩ |
      ⟨T_max, _, X, _, hX_ico, _, hexit⟩
  · refine ⟨X, hX, fun t ht ↦ ?_⟩
    have hbds := local_trap_of_zero_slope hβ hu₀ (hX.restrict_Icc ht) t ⟨ht, le_rfl⟩
    exact ⟨hbds.2.1, hbds.2.2.2⟩
  · exfalso
    let m := Real.sqrt (min 1 (1 - β / 4))
    let K : Set (ℝ × ℝ) := Icc (u₀ - T_max ^ 2 / m) u₀ ×ˢ Icc (-(T_max / m)) 0
    obtain ⟨t₀, ht₀, hout⟩ := hexit K (isCompact_Icc.prod isCompact_Icc)
      (fun p hp ↦ mem_domainWallPhaseDomain_of_nonpos hβ (hp.1.2.trans hu₀.le) p.2)
    have hbds := local_trap_of_zero_slope hβ hu₀ (hX_ico.restrict_Icc ht₀.1 ht₀.2)
      t₀ ⟨ht₀.1, le_rfl⟩
    have hm_pos : 0 < m := Real.sqrt_pos.mpr (lt_min zero_lt_one (by linarith))
    have hsq_le : t₀ ^ 2 / m ≤ T_max ^ 2 / m :=
      div_le_div_of_nonneg_right (by nlinarith [ht₀.1, ht₀.2]) hm_pos.le
    have hdiv_le : t₀ / m ≤ T_max / m := div_le_div_of_nonneg_right ht₀.2.le hm_pos.le
    exact hout t₀ ⟨le_rfl, ht₀.2⟩ ⟨⟨by linarith, hbds.2.1⟩, ⟨by linarith, hbds.2.2.2⟩⟩

/-- For every admissible parameter $\beta < 4$ and every strictly negative peak value $u_0 < 0$,
there exists an even magnetic-to-magnetic domain-wall solution $u$ with $u(0) = u_0$, $u'(0) = 0$,
and global maximum $u_0$. -/
theorem exists_even_magneticToMagneticWall {β u₀ : ℝ} (hβ : IsAdmissibleBornParam β)
    (hu₀ : u₀ < 0) :
    ∃ u : ℝ → ℝ,
      IsMagneticToMagneticWall β u ∧
      u 0 = u₀ ∧
      deriv u 0 = 0 ∧
      (∀ x : ℝ, u (-x) = u x) ∧
      ∀ x : ℝ, u x ≤ u₀ := by
  rw [isAdmissibleBornParam_iff] at hβ
  obtain ⟨X, hX, hX_le⟩ := exists_globalForward_of_zero_slope hβ hu₀
  let u : ℝ → ℝ := fun x ↦ if 0 ≤ x then (X x).1 else (X (-x)).1
  let w : ℝ → ℝ := fun x ↦ if 0 ≤ x then (X x).2 else -(X (-x)).2
  have hu0 : u 0 = u₀ := by simp [u, hX.apply_zero]
  have hw0 : w 0 = 0 := by simp [w, hX.apply_zero]
  have heven : ∀ x : ℝ, u (-x) = u x := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [u, not_le.mpr hx, (neg_pos.mpr hx).le]
    · simp [u]
    · simp [u, hx.le, not_le.mpr (neg_neg_of_pos hx)]
  have hu_le_all : ∀ x : ℝ, u x ≤ u₀ := by
    intro x
    dsimp only [u]
    split_ifs with hx
    · exact (hX_le x hx).1
    · exact (hX_le (-x) (by linarith)).1
  have hX_pos_deriv : ∀ t > (0 : ℝ),
      HasDerivAt (fun s ↦ (X s).1) (X t).2 t ∧
      HasDerivAt (fun s ↦ (X s).2) (domainWallRHS β (X t).1) t := by
    intro t ht
    have hd := hX.hasDerivAt ht
    rw [domainWallField_apply] at hd
    exact ⟨by simpa using hd.hasFDerivAt.fst.hasDerivAt,
      by simpa using hd.hasFDerivAt.snd.hasDerivAt⟩
  have hX0_within :
      HasDerivWithinAt (fun s ↦ (X s).1) 0 (Ici 0) 0 ∧
      HasDerivWithinAt (fun s ↦ (X s).2) (domainWallRHS β u₀) (Ici 0) 0 := by
    have hd := hX.hasDerivWithinAt le_rfl
    rw [hX.apply_zero, domainWallField_apply] at hd
    exact ⟨by simpa using hd.hasFDerivWithinAt.fst.hasDerivWithinAt,
      by simpa using hd.hasFDerivWithinAt.snd.hasDerivWithinAt⟩
  have huw_deriv : ∀ x : ℝ, HasDerivAt u (w x) x ∧ HasDerivAt w (domainWallRHS β (u x)) x := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hnhds : Iio (0 : ℝ) ∈ 𝓝 x := Iio_mem_nhds hx
      have heq_u : u =ᶠ[𝓝 x] fun y ↦ (X (-y)).1 :=
        Filter.eventually_of_mem hnhds fun y (hy : y < 0) ↦
          ite_eq_right_iff.mpr fun h ↦ absurd hy (not_lt.mpr h)
      have heq_w : w =ᶠ[𝓝 x] fun y ↦ -(X (-y)).2 :=
        Filter.eventually_of_mem hnhds fun y (hy : y < 0) ↦
          ite_eq_right_iff.mpr fun h ↦ absurd hy (not_lt.mpr h)
      obtain ⟨hd1, hd2⟩ := hX_pos_deriv (-x) (neg_pos.mpr hx)
      have hwx : w x = -(X (-x)).2 := ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)
      have hux : u x = (X (-x)).1 := ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)
      have hdu : HasDerivAt (fun y ↦ (X (-y)).1) (w x) x :=
        (hd1.comp x (hasDerivAt_neg x)).congr_deriv (by rw [hwx]; ring)
      have hdw : HasDerivAt (fun y ↦ -(X (-y)).2) (domainWallRHS β (u x)) x :=
        ((hd2.comp x (hasDerivAt_neg x)).neg).congr_deriv (by rw [hux]; ring)
      exact ⟨hdu.congr_of_eventuallyEq heq_u, hdw.congr_of_eventuallyEq heq_w⟩
    · have huniv : Ici (0 : ℝ) ∪ Iic 0 = univ := by ext y; simp
      have heq_u_pos : EqOn u (fun y ↦ (X y).1) (Ici 0) :=
        fun y (hy : 0 ≤ y) ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h
      have heq_w_pos : EqOn w (fun y ↦ (X y).2) (Ici 0) :=
        fun y (hy : 0 ≤ y) ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h
      have heq_u_neg : EqOn u (fun y ↦ (X (-y)).1) (Iic 0) := by
        intro y hy; rcases hy.eq_or_lt with rfl | hlt
        · simp [u]
        · exact ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h)
      have heq_w_neg : EqOn w (fun y ↦ -(X (-y)).2) (Iic 0) := by
        intro y hy; rcases hy.eq_or_lt with rfl | hlt
        · simp [w, hX.apply_zero]
        · exact ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h)
      have hu_ici : HasDerivWithinAt u (w 0) (Ici 0) 0 := by
        rw [hw0]; exact hX0_within.1.congr heq_u_pos (by simp [u])
      have hu_iic : HasDerivWithinAt u (w 0) (Iic 0) 0 := by
        rw [hw0]
        have h0 : HasDerivWithinAt (fun s ↦ (X s).1) 0 (Ici 0) (-(0 : ℝ)) := by
          rw [neg_zero]; exact hX0_within.1
        have hc : HasDerivWithinAt (fun y ↦ (X (-y)).1) 0 (Iic 0) 0 :=
          (h0.comp (0 : ℝ) ((hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt (s := Iic 0))
            (fun _ (hy : _ ≤ 0) ↦ neg_nonneg.mpr hy)).congr_deriv (zero_mul (-1))
        exact hc.congr heq_u_neg (by simp [u])
      have hw_ici : HasDerivWithinAt w (domainWallRHS β (u 0)) (Ici 0) 0 := by
        rw [hu0]; exact hX0_within.2.congr heq_w_pos (by simp [w])
      have hw_iic : HasDerivWithinAt w (domainWallRHS β (u 0)) (Iic 0) 0 := by
        rw [hu0]
        have h0 : HasDerivWithinAt (fun s ↦ (X s).2) (domainWallRHS β u₀) (Ici 0) (-(0 : ℝ)) := by
          rw [neg_zero]; exact hX0_within.2
        have hc : HasDerivWithinAt (fun y ↦ -(X (-y)).2) (domainWallRHS β u₀) (Iic 0) 0 :=
          ((h0.comp (0 : ℝ) ((hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt (s := Iic 0))
            (fun _ (hy : _ ≤ 0) ↦ neg_nonneg.mpr hy)).neg).congr_deriv (by ring)
        exact hc.congr heq_w_neg (by simp [w, hX.apply_zero])
      exact ⟨hasDerivWithinAt_univ.mp (huniv ▸ hu_ici.union hu_iic),
        hasDerivWithinAt_univ.mp (huniv ▸ hw_ici.union hw_iic)⟩
    · have hnhds : Ioi (0 : ℝ) ∈ 𝓝 x := Ioi_mem_nhds hx
      have heq_u : u =ᶠ[𝓝 x] fun y ↦ (X y).1 :=
        Filter.eventually_of_mem hnhds fun y (hy : 0 < y) ↦
          ite_eq_left_iff.mpr fun h ↦ absurd hy.le h
      have heq_w : w =ᶠ[𝓝 x] fun y ↦ (X y).2 :=
        Filter.eventually_of_mem hnhds fun y (hy : 0 < y) ↦
          ite_eq_left_iff.mpr fun h ↦ absurd hy.le h
      obtain ⟨hd1, hd2⟩ := hX_pos_deriv x hx
      have hux : u x = (X x).1 := ite_eq_left_iff.mpr fun h ↦ absurd hx.le h
      have hwx : w x = (X x).2 := ite_eq_left_iff.mpr fun h ↦ absurd hx.le h
      rw [hux, hwx]
      exact ⟨hd1.congr_of_eventuallyEq heq_u, hd2.congr_of_eventuallyEq heq_w⟩
  have hderiv_eq : deriv u = w := funext fun x ↦ (huw_deriv x).1.deriv
  have hode : IsDomainWallODE β u := by
    rw [isDomainWallODE_def]
    intro x
    refine ⟨bornInfeldRadical_pos_of_nonpos hβ ((hu_le_all x).trans hu₀.le), ?_, ?_⟩
    · rw [hderiv_eq]; exact (huw_deriv x).1
    · rw [hderiv_eq]; exact (huw_deriv x).2
  let M := Real.sqrt (max 1 (1 - β / 4))
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let c := (1 - Real.exp u₀) / M
  have hc_pos : 0 < c := div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr hu₀)) hM_pos
  have hrhs_le_neg_c : ∀ x ≥ (0 : ℝ), domainWallRHS β (u x) ≤ -c := by
    intro x _
    have hux : u x ≤ u₀ := hu_le_all x
    have hux0 : u x ≤ 0 := hux.trans hu₀.le
    have hrad_pos : 0 < Real.sqrt (bornInfeldRadical β (u x)) :=
      Real.sqrt_pos.mpr (bornInfeldRadical_pos_of_nonpos hβ hux0)
    have hdiv_ge : c ≤ (1 - Real.exp (u x)) / Real.sqrt (bornInfeldRadical β (u x)) :=
      (div_le_div_of_nonneg_left (sub_pos.mpr (Real.exp_lt_one_iff.mpr hu₀)).le hrad_pos
        (Real.sqrt_le_sqrt (bornInfeldRadical_le_max hux0))).trans
        (div_le_div_of_nonneg_right (by linarith [Real.exp_le_exp.mpr hux]) hrad_pos.le)
    rw [domainWallRHS_apply]
    linarith [show (Real.exp (u x) - 1) / Real.sqrt (bornInfeldRadical β (u x)) =
      -((1 - Real.exp (u x)) / Real.sqrt (bornInfeldRadical β (u x))) by ring]
  have htop : Tendsto u atTop atBot := by
    rw [Filter.tendsto_atBot]
    intro B
    let R := max 1 ((2 * (|u₀| + |B| + 1)) / c)
    filter_upwards [eventually_ge_atTop R] with x hxR
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hxR
    have hx0 : 0 ≤ x := zero_le_one.trans hx1
    have hq := quad_upper_of_second_deriv_le
      (fun s _ ↦ (huw_deriv s).1) (fun s _ ↦ (huw_deriv s).2) hrhs_le_neg_c hx0
    rw [hu0, hw0] at hq
    have hxR2 : (2 * (|u₀| + |B| + 1)) / c ≤ x := (le_max_right _ _).trans hxR
    have hcx : 2 * (|u₀| + |B| + 1) ≤ c * x := by linarith [(div_le_iff₀ hc_pos).mp hxR2]
    have hsq_ge : x ≤ x ^ 2 := by nlinarith
    have hcx2 : 2 * (|u₀| + |B| + 1) ≤ c * x ^ 2 :=
      hcx.trans (mul_le_mul_of_nonneg_left hsq_ge hc_pos.le)
    linarith [le_abs_self u₀, neg_abs_le B,
      show u₀ + 0 * (x - 0) + (-c / 2) * (x - 0) ^ 2 = u₀ - (c / 2) * x ^ 2 by ring]
  have hbot : Tendsto u atBot atBot :=
    (htop.comp tendsto_neg_atBot_atTop).congr fun x ↦ heven x
  refine ⟨u, ?_, hu0, ?_, heven, hu_le_all⟩
  · rw [isMagneticToMagneticWall_def]; exact ⟨hode, hbot, htop⟩
  · rw [hderiv_eq, hw0]

/-- Existence of a magnetic-to-magnetic domain-wall solution at $\beta = 0$ with $u(0) = -1$,
$u'(0) = 0$, and $u(x) \le -1$ for all $x \in \mathbb{R}$. -/
theorem exists_magneticToMagneticWall_zero :
    ∃ u : ℝ → ℝ,
      IsMagneticToMagneticWall 0 u ∧ u 0 = -1 ∧ deriv u 0 = 0 ∧ ∀ x : ℝ, u x ≤ -1 := by
  have hβ : IsAdmissibleBornParam 0 := isAdmissibleBornParam_iff.mpr (by norm_num)
  obtain ⟨u, hwall, hu0, hdu0, _, hle⟩ :=
    exists_even_magneticToMagneticWall (u₀ := -1) hβ (by norm_num)
  exact ⟨u, hwall, hu0, hdu0, hle⟩

/-- Existence of a magnetic-to-magnetic domain-wall solution at $\beta = 3 < 4$ with $u(0) = -1$,
$u'(0) = 0$, and $u(x) \le -1$ for all $x \in \mathbb{R}$. -/
theorem exists_magneticToMagneticWall_three :
    ∃ u : ℝ → ℝ,
      IsMagneticToMagneticWall 3 u ∧ u 0 = -1 ∧ deriv u 0 = 0 ∧ ∀ x : ℝ, u x ≤ -1 := by
  have hβ : IsAdmissibleBornParam 3 := isAdmissibleBornParam_iff.mpr (by norm_num)
  obtain ⟨u, hwall, hu0, hdu0, _, hle⟩ :=
    exists_even_magneticToMagneticWall (u₀ := -1) hβ (by norm_num)
  exact ⟨u, hwall, hu0, hdu0, hle⟩

/-! ### 2. Positive Initial Value vs. Negative Initial Value -/

private theorem nonpos_of_isDomainWallODE_boundary {β : ℝ} {u : ℝ → ℝ} (hu : IsDomainWallODE β u)
    (hleft : Tendsto u atBot (𝓝 0) ∨ Tendsto u atBot atBot) (hright : Tendsto u atTop atBot) :
    ∀ x : ℝ, u x ≤ 0 := by
  rw [isDomainWallODE_def] at hu
  intro x₁
  by_contra hpos
  push Not at hpos
  let δ := u x₁ / 2
  have hδ : 0 < δ := by positivity
  have hδ_lt : δ < u x₁ := half_lt_self hpos
  have hbot_lt : ∀ᶠ x in atBot, u x < δ :=
    hleft.elim (fun h0 ↦ h0.eventually (Iio_mem_nhds hδ))
      (fun hb ↦ hb.eventually (eventually_lt_atBot δ))
  obtain ⟨A, hA⟩ := Filter.eventually_atBot.mp hbot_lt
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (hright.eventually (eventually_lt_atBot δ))
  let L := min A (x₁ - 1)
  let R := max B (x₁ + 1)
  have hLx₁ : L < x₁ := (min_le_right _ _).trans_lt (by linarith)
  have hx₁R : x₁ < R := (by linarith : x₁ < x₁ + 1).trans_le (le_max_right _ _)
  have hcont : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hu x).2.1.continuousAt
  obtain ⟨xm, hxm_mem, hxm_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨x₁, hLx₁.le, hx₁R.le⟩ hcont.continuousOn
  have hux₁_le : u x₁ ≤ u xm := hxm_max ⟨hLx₁.le, hx₁R.le⟩
  have hL_lt : u L < u xm := (hA L (min_le_left _ _)).trans_le (hδ_lt.le.trans hux₁_le)
  have hR_lt : u R < u xm := (hB R (le_max_left _ _)).trans_le (hδ_lt.le.trans hux₁_le)
  have hxm_ioo : xm ∈ Ioo L R :=
    ⟨lt_of_le_of_ne hxm_mem.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hxm_mem.2 (by rintro rfl; linarith)⟩
  have hloc_max : IsLocalMax u xm :=
    Filter.eventually_of_mem (Icc_mem_nhds hxm_ioo.1 hxm_ioo.2) fun y hy ↦ hxm_max hy
  have hdu_zero : deriv u xm = 0 := hloc_max.deriv_eq_zero
  have hrhs_pos : 0 < domainWallRHS β (u xm) :=
    domainWallRHS_pos (hu xm).1 (hpos.trans_le hux₁_le)
  have hsl_right : Tendsto (slope (deriv u) xm) (𝓝[>] xm) (𝓝 (domainWallRHS β (u xm))) :=
    (hasDerivAt_iff_tendsto_slope.mp (hu xm).2.2).mono_left
      (nhdsWithin_mono xm fun _ (hy : xm < _) ↦ hy.ne')
  have hev : ∀ᶠ y in 𝓝[>] xm, 0 < slope (deriv u) xm y ∧ u y ≤ u xm :=
    (hsl_right.eventually (Ioi_mem_nhds hrhs_pos)).and (nhdsWithin_le_nhds hloc_max)
  obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hV
  let y := xm + r / 2
  have hy_gt : xm < y := by dsimp [y]; linarith
  have hy_in : y ∈ V ∩ Ioi xm := by
    refine ⟨hr_ball ?_, hy_gt⟩
    rw [Metric.mem_ball, Real.dist_eq, show y - xm = r / 2 by ring, abs_of_pos (half_pos hr_pos)]
    linarith
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope u (deriv u) hy_gt
    hcont.continuousOn (fun s _ ↦ (hu s).2.1)
  have hξ_in : ξ ∈ V ∩ Ioi xm := by
    refine ⟨hr_ball ?_, hξ.1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
    have hξy : ξ < xm + r / 2 := hξ.2
    linarith
  have hslξ : 0 < slope (deriv u) xm ξ := (hVsub hξ_in).1
  rw [slope_def_field, hdu_zero, sub_zero] at hslξ
  have hξ_pos : 0 < deriv u ξ := (div_pos_iff.mp hslξ).resolve_right
    (fun h ↦ by linarith [h.2, hξ.1]) |>.1
  have hdiv_np : (u y - u xm) / (y - xm) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hVsub hy_in).2) (sub_pos.mpr hy_gt).le
  linarith

/-- For every admissible parameter $\beta < 4$ and every $a > 0$, neither a Higgs-to-magnetic nor a
magnetic-to-magnetic domain-wall solution can satisfy $u(0) = a$, whereas the initial value
$u(0) = -a < 0$ admits a magnetic-to-magnetic domain-wall solution. -/
theorem errata_ivp_positive_initial_value_no_wall {β a : ℝ} (hβ : IsAdmissibleBornParam β)
    (ha : 0 < a) :
    (¬ ∃ u : ℝ → ℝ, IsHiggsToMagneticWall β u ∧ u 0 = a) ∧
    (¬ ∃ u : ℝ → ℝ, IsMagneticToMagneticWall β u ∧ u 0 = a) ∧
    (∃ u : ℝ → ℝ, IsMagneticToMagneticWall β u ∧ u 0 = -a) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, hwall, hu0⟩
    rw [isHiggsToMagneticWall_def] at hwall
    linarith [nonpos_of_isDomainWallODE_boundary hwall.1 (Or.inl hwall.2.1) hwall.2.2 0]
  · rintro ⟨u, hwall, hu0⟩
    rw [isMagneticToMagneticWall_def] at hwall
    linarith [nonpos_of_isDomainWallODE_boundary hwall.1 (Or.inr hwall.2.1) hwall.2.2 0]
  · obtain ⟨u, hwall, hu0, _, _, _⟩ := exists_even_magneticToMagneticWall hβ (neg_neg_of_pos ha)
    exact ⟨u, hwall, hu0⟩

/-! ### 3. Finite Second-Derivative Limit at $+\infty$ -/

private theorem tendsto_domainWallRHS_atBot {β : ℝ} (hβ : β < 4) :
    Tendsto (domainWallRHS β) atBot (𝓝 (-2 / Real.sqrt (4 - β))) := by
  have hsub : Tendsto (fun s : ℝ ↦ Real.exp s - 1) atBot (𝓝 (-1)) := by
    simpa using Real.tendsto_exp_atBot.sub_const (1 : ℝ)
  have hrad : Tendsto (bornInfeldRadical β) atBot (𝓝 ((4 - β) / 4)) := by
    have hfn : bornInfeldRadical β = fun s ↦ 1 - (β / 4) * (Real.exp s - 1) ^ 2 :=
      funext (bornInfeldRadical_apply β)
    rw [hfn]
    have h1 : Tendsto (fun s : ℝ ↦ 1 - (β / 4) * (Real.exp s - 1) ^ 2) atBot
        (𝓝 (1 - (β / 4) * (-1) ^ 2)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub ((hsub.pow 2).const_mul (β / 4))
    have hlim_eq : (1 : ℝ) - (β / 4) * (-1) ^ 2 = (4 - β) / 4 := by ring
    rwa [hlim_eq] at h1
  have hsqrt : Tendsto (fun s ↦ Real.sqrt (bornInfeldRadical β s)) atBot
      (𝓝 (Real.sqrt (4 - β) / 2)) := by
    have h1 := (Real.continuous_sqrt.tendsto ((4 - β) / 4)).comp hrad
    have heq : Real.sqrt ((4 - β) / 4) = Real.sqrt (4 - β) / 2 := by
      rw [Real.sqrt_div (by linarith : 0 ≤ 4 - β), sqrt_four]
    rwa [heq] at h1
  have hne : Real.sqrt (4 - β) / 2 ≠ 0 := by
    have : 0 < Real.sqrt (4 - β) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hdiv := hsub.div hsqrt hne
  have hfn : domainWallRHS β = fun s ↦ (Real.exp s - 1) / Real.sqrt (bornInfeldRadical β s) :=
    funext (domainWallRHS_apply β)
  rw [hfn]
  have hlim : (-1 : ℝ) / (Real.sqrt (4 - β) / 2) = -2 / Real.sqrt (4 - β) := by ring
  rwa [hlim] at hdiv

/-- For every admissible parameter $\beta < 4$ and every global solution $u$ of the domain-wall ODE
with $\lim_{x \to +\infty} u(x) = -\infty$, the second derivative $u''(x)$ converges to the finite
limit $-2 / \sqrt{4 - \beta}$ as $x \to +\infty$ and therefore does not diverge to $-\infty$. -/
theorem errata_second_deriv_not_tendsto_atBot {β : ℝ} {u : ℝ → ℝ}
    (hβ : IsAdmissibleBornParam β) (hu : IsDomainWallODE β u) (htop : Tendsto u atTop atBot) :
    Tendsto (deriv (deriv u)) atTop (𝓝 (-2 / Real.sqrt (4 - β))) ∧
    ¬ Tendsto (deriv (deriv u)) atTop atBot := by
  rw [isAdmissibleBornParam_iff] at hβ
  rw [isDomainWallODE_def] at hu
  have hd2 : deriv (deriv u) = fun x ↦ domainWallRHS β (u x) :=
    funext fun x ↦ (hu x).2.2.deriv
  have htend : Tendsto (deriv (deriv u)) atTop (𝓝 (-2 / Real.sqrt (4 - β))) := by
    rw [hd2]; exact (tendsto_domainWallRHS_atBot hβ).comp htop
  exact ⟨htend, not_tendsto_atBot_of_tendsto_nhds htend⟩

/-- At $\beta = 0$, there exists a magnetic-to-magnetic domain-wall solution $u$ whose second
derivative satisfies $\lim_{x \to +\infty} u''(x) = -1$ and does not diverge to $-\infty$. -/
theorem errata_second_deriv_witness_zero :
    ∃ u : ℝ → ℝ,
      IsMagneticToMagneticWall 0 u ∧
      Tendsto (deriv (deriv u)) atTop (𝓝 (-1)) ∧
      ¬ Tendsto (deriv (deriv u)) atTop atBot := by
  obtain ⟨u, hwall, _, _, _⟩ := exists_magneticToMagneticWall_zero
  have hβ : IsAdmissibleBornParam 0 := isAdmissibleBornParam_iff.mpr (by norm_num)
  have hwall' := hwall
  rw [isMagneticToMagneticWall_def] at hwall'
  obtain ⟨htend, hnot⟩ := errata_second_deriv_not_tendsto_atBot hβ hwall'.1 hwall'.2.2
  have hval : (-2 : ℝ) / Real.sqrt (4 - 0) = -1 := by
    rw [sub_zero, sqrt_four]; norm_num
  rw [hval] at htend
  exact ⟨u, hwall, htend, hnot⟩

/-! ### 4. Exclusion of Zero Global Maximum -/

private theorem isDomainWallODE_shift {β : ℝ} {u : ℝ → ℝ} (hu : IsDomainWallODE β u) (c : ℝ) :
    IsDomainWallODE β (fun x ↦ u (x - c)) := by
  rw [isDomainWallODE_def] at hu ⊢
  have hd1 : ∀ x : ℝ, HasDerivAt (fun y ↦ u (y - c)) (deriv u (x - c)) x := fun x ↦
    ((hu (x - c)).2.1.comp x ((hasDerivAt_id x).sub_const c)).congr_deriv (mul_one _)
  have hdeq : deriv (fun y ↦ u (y - c)) = fun x ↦ deriv u (x - c) :=
    funext fun x ↦ (hd1 x).deriv
  refine fun x ↦ ⟨(hu (x - c)).1, ?_, ?_⟩
  · rw [hdeq]; exact hd1 x
  · rw [hdeq]
    exact ((hu (x - c)).2.2.comp x ((hasDerivAt_id x).sub_const c)).congr_deriv (mul_one _)

/-- Any global solution $u$ of `IsDomainWallODE β u` attaining a global maximum $u(x_0) = 0$ is
identically zero on $\mathbb{R}$ and therefore does not satisfy `IsMagneticToMagneticWall β u`. -/
theorem errata_magneticToMagnetic_zero_max_impossible (β x₀ : ℝ) {u : ℝ → ℝ}
    (hu : IsDomainWallODE β u) (hmax : ∀ x : ℝ, u x ≤ u x₀) (hzero : u x₀ = 0) :
    (∀ x : ℝ, u x = 0) ∧ ¬ IsMagneticToMagneticWall β u := by
  have hloc : IsLocalMax u x₀ := Filter.Eventually.of_forall hmax
  have hdu0 : deriv u x₀ = 0 := hloc.deriv_eq_zero
  have hshift := ((isDomainWallODE_iff_isGlobalODESol β u).mp hu).shift x₀
  rw [hzero, hdu0] at hshift
  have hconst : ODE.IsGlobalODESol (domainWallField β) (domainWallPhaseDomain β)
      (0, 0) (fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))) := by
    rw [ODE.isGlobalODESol_iff]
    refine ⟨rfl, fun _ ↦ ?_, fun t ↦ ?_⟩
    · rw [mem_domainWallPhaseDomain_iff, bornInfeldRadical_zero]; exact zero_lt_one
    · rw [domainWallField_apply, domainWallRHS_zero]; exact hasDerivAt_const t ((0 : ℝ), (0 : ℝ))
  have heq := ODE.eqOn_univ_of_locallyLipschitzOn (locallyLipschitzOn_domainWallField β)
    hshift hconst
  have hu_all : ∀ x : ℝ, u x = 0 := fun x ↦ by
    have hpt : (u ((x - x₀) + x₀), deriv u ((x - x₀) + x₀)) = (0, 0) := heq trivial
    simpa [sub_add_cancel] using congrArg Prod.fst hpt
  refine ⟨hu_all, fun hwall ↦ ?_⟩
  rw [isMagneticToMagneticWall_def] at hwall
  have hconst_tend : Tendsto u atTop (𝓝 0) := by rw [funext hu_all]; exact tendsto_const_nhds
  exact not_tendsto_atBot_of_tendsto_nhds hconst_tend hwall.2.2

/-- For every admissible parameter $\beta < 4$ and $x_0 \in \mathbb{R}$, there exists a global
solution of `IsDomainWallODE β` with global maximum $u(x_0) = 0$ that fails
`IsMagneticToMagneticWall β`, whereas every strictly negative $u_0 < 0$ admits a
magnetic-to-magnetic domain wall attaining its global maximum $u_0$ at $x_0$. -/
theorem errata_magneticToMagnetic_zero_max_witness {β : ℝ} (hβ : IsAdmissibleBornParam β)
    (x₀ : ℝ) :
    (∃ u : ℝ → ℝ, IsDomainWallODE β u ∧ u x₀ = 0 ∧ (∀ x : ℝ, u x ≤ u x₀) ∧
      ¬ IsMagneticToMagneticWall β u) ∧
    (∀ u₀ < (0 : ℝ), ∃ u : ℝ → ℝ, IsMagneticToMagneticWall β u ∧
      u x₀ = u₀ ∧ ∀ x : ℝ, u x ≤ u x₀) := by
  refine ⟨⟨fun _ ↦ 0, ?_, rfl, fun _ ↦ le_rfl, ?_⟩, ?_⟩
  · rw [isDomainWallODE_def]
    refine fun x ↦ ⟨by rw [bornInfeldRadical_zero]; exact zero_lt_one, ?_, ?_⟩
    · rw [deriv_const]; exact hasDerivAt_const x 0
    · rw [show deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ 0,
        domainWallRHS_zero]
      exact hasDerivAt_const x 0
  · intro hwall
    rw [isMagneticToMagneticWall_def] at hwall
    exact not_tendsto_atBot_of_tendsto_nhds (tendsto_const_nhds (x := (0 : ℝ))) hwall.2.2
  · intro u₀ hu₀
    obtain ⟨v, hv_wall, hv0, _, _, hv_le⟩ := exists_even_magneticToMagneticWall hβ hu₀
    rw [isMagneticToMagneticWall_def] at hv_wall
    refine ⟨fun x ↦ v (x - x₀), ?_, by simpa using hv0,
      fun x ↦ by simpa [hv0] using hv_le (x - x₀)⟩
    rw [isMagneticToMagneticWall_def]
    exact ⟨isDomainWallODE_shift hv_wall.1 x₀,
      hv_wall.2.1.comp (tendsto_sub_const_atBot x₀),
      hv_wall.2.2.comp (tendsto_sub_const_atTop x₀)⟩

/-! ### 5. Quadratic Coefficient and Linear Drift in the Asymptotic Expansion at Infinity -/

/-- For every admissible parameter $\beta \in (-\infty, 4) \setminus \{0\}$ and every global
solution $u$ of `IsDomainWallODE β u` with $\lim_{x \to +\infty} u(x) = -\infty$, the quadratic
ratio satisfies $\lim_{x \to +\infty} u(x) / x^2 = -1 / \sqrt{4 - \beta} \ne -1 / 2$, so
$u(x) - (-x^2 / 2)$ is not $O(1)$ as $x \to +\infty$. -/
theorem errata_quadratic_coeff_beta_nonzero {β : ℝ} {u : ℝ → ℝ}
    (hβ : IsAdmissibleBornParam β) (hβ0 : β ≠ 0)
    (hu : IsDomainWallODE β u) (htop : Tendsto u atTop atBot) :
    Tendsto (fun x ↦ u x / x ^ 2) atTop (𝓝 (-1 / Real.sqrt (4 - β))) ∧
    ¬ IsBigO atTop (fun x ↦ u x - (-x ^ 2 / 2)) (fun _ : ℝ ↦ (1 : ℝ)) := by
  obtain ⟨hd2_tend, _⟩ := errata_second_deriv_not_tendsto_atBot hβ hu htop
  rw [isAdmissibleBornParam_iff] at hβ
  have hu_def := hu
  rw [isDomainWallODE_def] at hu_def
  let α := -2 / Real.sqrt (4 - β)
  have hinv1 : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hinv2 : Tendsto (fun x : ℝ ↦ (x ^ 2)⁻¹) atTop (𝓝 0) := by
    have hp := hinv1.pow 2
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num] at hp
    exact hp.congr fun x ↦ inv_pow x 2
  have hquad_lim : Tendsto (fun x ↦ u x / x ^ 2) atTop (𝓝 (α / 2)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
      ((Metric.tendsto_nhds.mp hd2_tend (ε / 2) (half_pos hε)).and (eventually_ge_atTop (1 : ℝ)))
    have h1_sub : Tendsto (fun x : ℝ ↦ (1 - X₀ * x⁻¹) ^ 2) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hinv1.const_mul X₀)).pow 2
    have hlin_zero : Tendsto (fun x : ℝ ↦ u X₀ * (x ^ 2)⁻¹ +
        deriv u X₀ * (x⁻¹ - X₀ * (x ^ 2)⁻¹)) atTop (𝓝 0) := by
      simpa using (hinv2.const_mul (u X₀)).add
        ((hinv1.sub (hinv2.const_mul X₀)).const_mul (deriv u X₀))
    have hlo_lim : Tendsto (fun x : ℝ ↦ u X₀ * (x ^ 2)⁻¹ +
        deriv u X₀ * (x⁻¹ - X₀ * (x ^ 2)⁻¹) +
        ((α - ε / 2) / 2) * (1 - X₀ * x⁻¹) ^ 2) atTop (𝓝 ((α - ε / 2) / 2)) := by
      simpa using hlin_zero.add (h1_sub.const_mul ((α - ε / 2) / 2))
    have hhi_lim : Tendsto (fun x : ℝ ↦ u X₀ * (x ^ 2)⁻¹ +
        deriv u X₀ * (x⁻¹ - X₀ * (x ^ 2)⁻¹) +
        ((α + ε / 2) / 2) * (1 - X₀ * x⁻¹) ^ 2) atTop (𝓝 ((α + ε / 2) / 2)) := by
      simpa using hlin_zero.add (h1_sub.const_mul ((α + ε / 2) / 2))
    filter_upwards [eventually_ge_atTop X₀,
      hlo_lim.eventually (Ioi_mem_nhds (by linarith : α / 2 - ε < (α - ε / 2) / 2)),
      hhi_lim.eventually (Iio_mem_nhds (by linarith : (α + ε / 2) / 2 < α / 2 + ε))]
      with x hx hlo_gt hhi_lt
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one ((hX₀ X₀ le_rfl).2.trans hx)
    have hlb : u X₀ + deriv u X₀ * (x - X₀) + ((α - ε / 2) / 2) * (x - X₀) ^ 2 ≤ u x := by
      refine quad_lower_of_second_deriv_ge (fun s _ ↦ (hu_def s).2.1)
        (fun s _ ↦ (hu_def s).2.2.congr_deriv (hu_def s).2.2.deriv.symm) (fun s hs ↦ ?_) hx
      have hd := (hX₀ s hs).1; rw [Real.dist_eq, abs_lt] at hd; linarith
    have hub : u x ≤ u X₀ + deriv u X₀ * (x - X₀) + ((α + ε / 2) / 2) * (x - X₀) ^ 2 := by
      refine quad_upper_of_second_deriv_le (fun s _ ↦ (hu_def s).2.1)
        (fun s _ ↦ (hu_def s).2.2.congr_deriv (hu_def s).2.2.deriv.symm) (fun s hs ↦ ?_) hx
      have hd := (hX₀ s hs).1; rw [Real.dist_eq, abs_lt] at hd; linarith
    have hlo_div := div_le_div_of_nonneg_right hlb (sq_pos_of_pos hx_pos).le
    have hhi_div := div_le_div_of_nonneg_right hub (sq_pos_of_pos hx_pos).le
    have hid (γ : ℝ) : (u X₀ + deriv u X₀ * (x - X₀) + γ * (x - X₀) ^ 2) / x ^ 2 =
        u X₀ * (x ^ 2)⁻¹ + deriv u X₀ * (x⁻¹ - X₀ * (x ^ 2)⁻¹) + γ * (1 - X₀ * x⁻¹) ^ 2 := by
      field_simp [hx_pos.ne']
    rw [hid ((α - ε / 2) / 2)] at hlo_div
    rw [hid ((α + ε / 2) / 2)] at hhi_div
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hα_half : α / 2 = -1 / Real.sqrt (4 - β) := by dsimp [α]; ring
  rw [hα_half] at hquad_lim
  refine ⟨hquad_lim, fun hO ↦ ?_⟩
  obtain ⟨C, hC⟩ := isBigO_iff.mp hO
  have hrem_tend : Tendsto (fun x : ℝ ↦ (u x - (-x ^ 2 / 2)) / x ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hinv2.const_mul (max C 0))
    filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with x hxC hx_pos
    simp only [Real.norm_eq_abs, norm_one, mul_one] at hxC ⊢
    rw [abs_div, abs_of_pos (sq_pos_of_pos hx_pos), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hxC.trans (le_max_left C 0)) (inv_nonneg.mpr (sq_nonneg x))
  have hsum_lim : Tendsto (fun x : ℝ ↦ (u x - (-x ^ 2 / 2)) / x ^ 2) atTop
      (𝓝 (-1 / Real.sqrt (4 - β) + 1 / 2)) := by
    refine (hquad_lim.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx_pos
    field_simp [hx_pos.ne']; ring
  have heq_lim : -1 / Real.sqrt (4 - β) + 1 / 2 = 0 := tendsto_nhds_unique hsum_lim hrem_tend
  have hsqrt_pos : 0 < Real.sqrt (4 - β) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_eq : Real.sqrt (4 - β) = 2 := by field_simp [hsqrt_pos.ne'] at heq_lim; linarith
  have hsq : 4 - β = 2 ^ 2 := by rw [← Real.sq_sqrt (by linarith : 0 ≤ 4 - β), hsqrt_eq]
  exact hβ0 (by linarith)

/-- At the admissible parameter $\beta = 3 < 4$, there exists a magnetic-to-magnetic domain-wall
solution $u$ satisfying $\lim_{x \to +\infty} u(x) / x^2 = -1$, so $u(x) - (-x^2 / 2)$ is neither
$O(1)$ as $x \to +\infty$ nor $O(1)$ as $x \to -\infty$. -/
theorem errata_quadratic_coeff_witness_three :
    IsAdmissibleBornParam 3 ∧
    ∃ u : ℝ → ℝ,
      IsMagneticToMagneticWall 3 u ∧
      Tendsto (fun x ↦ u x / x ^ 2) atTop (𝓝 (-1)) ∧
      ¬ IsBigO atTop (fun x ↦ u x - (-x ^ 2 / 2)) (fun _ : ℝ ↦ (1 : ℝ)) ∧
      ¬ IsBigO atBot (fun x ↦ u x - (-x ^ 2 / 2)) (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hβ : IsAdmissibleBornParam 3 := isAdmissibleBornParam_iff.mpr (by norm_num)
  obtain ⟨u, hwall, _, _, heven, _⟩ :=
    exists_even_magneticToMagneticWall (u₀ := -1) hβ (by norm_num)
  have hwall' := hwall
  rw [isMagneticToMagneticWall_def] at hwall'
  obtain ⟨hquad, hnot_top⟩ :=
    errata_quadratic_coeff_beta_nonzero hβ (by norm_num) hwall'.1 hwall'.2.2
  have hval : (-1 : ℝ) / Real.sqrt (4 - 3) = -1 := by norm_num
  rw [hval] at hquad
  refine ⟨hβ, u, hwall, hquad, hnot_top, fun hbot ↦ hnot_top ?_⟩
  have hcomp : IsBigO atTop (fun x ↦ u (-x) - (-(-x) ^ 2 / 2)) (fun _ : ℝ ↦ (1 : ℝ)) :=
    hbot.comp_tendsto tendsto_neg_atTop_atBot
  have hcongr : (fun x ↦ u (-x) - (-(-x) ^ 2 / 2)) = fun x ↦ u x - (-x ^ 2 / 2) := by
    ext x; simp [heven x]
  rwa [hcongr] at hcomp

/-- At $\beta = 0$, there exists an even magnetic-to-magnetic domain-wall solution $u$ attaining
its global maximum $u(0) = -(\cosh 2)^{-1} < 0$ at $x_0 = 0$ such that
$u(x) - (-x^2 / 2) \ge 2 e^{-1} x + (1 - 4 e^{-1})$ for all $x \ge 2$, so $u(x) - (-x^2 / 2)$ is
neither $O(1)$ at $+\infty$ nor $O(1)$ at $-\infty$. -/
theorem errata_linear_drift_witness_beta_zero :
    ∃ u : ℝ → ℝ,
      IsMagneticToMagneticWall 0 u ∧
      u 0 = -(Real.cosh 2)⁻¹ ∧
      deriv u 0 = 0 ∧
      (∀ x : ℝ, u (-x) = u x) ∧
      (∀ x : ℝ, u x ≤ u 0) ∧
      (∀ x ≥ (2 : ℝ),
        2 * Real.exp (-1) * x + (1 - 4 * Real.exp (-1)) ≤ u x - (-x ^ 2 / 2)) ∧
      ¬ IsBigO atTop (fun x ↦ u x - (-x ^ 2 / 2)) (fun _ : ℝ ↦ (1 : ℝ)) ∧
      ¬ IsBigO atBot (fun x ↦ u x - (-x ^ 2 / 2)) (fun _ : ℝ ↦ (1 : ℝ)) := by
  let a := (Real.cosh 2)⁻¹
  have ha_pos : 0 < a := inv_pos.mpr (Real.cosh_pos 2)
  have hβ : IsAdmissibleBornParam 0 := isAdmissibleBornParam_iff.mpr (by norm_num)
  obtain ⟨u, hwall, hu0, hdu0, heven, hle⟩ :=
    exists_even_magneticToMagneticWall hβ (neg_neg_of_pos ha_pos)
  have hwall_def := hwall
  rw [isMagneticToMagneticWall_def] at hwall_def
  have hode := hwall_def.1
  rw [isDomainWallODE_def] at hode
  have hrhs0 : ∀ s : ℝ, domainWallRHS 0 s = Real.exp s - 1 := fun s ↦ by
    rw [domainWallRHS_apply, bornInfeldRadical_apply]; norm_num
  let h : ℝ → ℝ := fun x ↦ u x + a * Real.cosh x
  let h' : ℝ → ℝ := fun x ↦ deriv u x + a * Real.sinh x
  let h'' : ℝ → ℝ := fun x ↦ (Real.exp (u x) - 1) + a * Real.cosh x
  have hh0 : h 0 = 0 := by simp [h, hu0, a]
  have hh'0 : h' 0 = 0 := by simp [h', hdu0]
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (h' x) x := fun x ↦
    (hode x).2.1.add ((Real.hasDerivAt_cosh x).const_mul a)
  have hh'_deriv : ∀ x : ℝ, HasDerivAt h' (h'' x) x := fun x ↦ by
    have hd2 := (hode x).2.2; rw [hrhs0 (u x)] at hd2
    exact hd2.add ((Real.hasDerivAt_sinh x).const_mul a)
  have hφ₁ : ∀ x : ℝ,
      HasDerivAt (fun t ↦ Real.exp t * (h' t - h t)) (Real.exp x * (h'' x - h x)) x := fun x ↦
    (((Real.hasDerivAt_exp x).mul ((hh'_deriv x).sub (hh_deriv x)))).congr_deriv
      (by simp only [Pi.sub_apply]; ring)
  have hh'_ge_h : ∀ x ≥ (0 : ℝ), 0 ≤ h' x - h x := fun x hx ↦ by
    have hcmp := ge_of_hasDerivAt_nonneg_Icc hx
      (fun t _ ↦ (hφ₁ t).continuousAt.continuousWithinAt) (fun t _ ↦ hφ₁ t)
      (fun t _ ↦ mul_nonneg (Real.exp_pos t).le
        (by dsimp [h, h'']; linarith [Real.add_one_le_exp (u t)]))
    simp only [Real.exp_zero, hh'0, hh0, sub_self, mul_zero] at hcmp
    exact nonneg_of_mul_nonneg_right hcmp (Real.exp_pos x)
  have hφ₂ : ∀ x : ℝ,
      HasDerivAt (fun t ↦ Real.exp (-t) * h t) (Real.exp (-x) * (h' x - h x)) x := fun x ↦ by
    have hexp_neg : HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-x)) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    exact (hexp_neg.mul (hh_deriv x)).congr_deriv (by ring)
  have hh_nonneg : ∀ x ≥ (0 : ℝ), 0 ≤ h x := fun x hx ↦ by
    have hcmp := ge_of_hasDerivAt_nonneg_Icc hx
      (fun t _ ↦ (hφ₂ t).continuousAt.continuousWithinAt) (fun t _ ↦ hφ₂ t)
      (fun t ht ↦ mul_nonneg (Real.exp_pos (-t)).le (hh'_ge_h t ht.1.le))
    simp only [neg_zero, Real.exp_zero, hh0, mul_zero] at hcmp
    exact nonneg_of_mul_nonneg_right hcmp (Real.exp_pos (-x))
  have hu_ge_neg_one : ∀ x ∈ Icc (0 : ℝ) 2, -1 ≤ u x := fun x hx ↦ by
    have hcosh_le : Real.cosh x ≤ Real.cosh 2 := by
      rw [Real.cosh_le_cosh, abs_of_nonneg hx.1, abs_of_pos zero_lt_two]; exact hx.2
    have hprod_le : a * Real.cosh x ≤ 1 :=
      (mul_le_mul_of_nonneg_left hcosh_le ha_pos.le).trans
        (inv_mul_cancel₀ (Real.cosh_pos 2).ne').le
    have hhx := hh_nonneg x hx.1; dsimp [h] at hhx; linarith
  have hdu2_ge : 2 * Real.exp (-1) - 2 ≤ deriv u 2 := by
    let ψ : ℝ → ℝ := fun x ↦ deriv u x - (Real.exp (-1) - 1) * x
    have hψ : ∀ x : ℝ, HasDerivAt ψ ((Real.exp (u x) - 1) - (Real.exp (-1) - 1)) x := fun x ↦ by
      have hd2 := (hode x).2.2; rw [hrhs0 (u x)] at hd2
      exact hd2.sub (((hasDerivAt_id x).const_mul (Real.exp (-1) - 1)).congr_deriv (mul_one _))
    have hcmp := ge_of_hasDerivAt_nonneg_Icc zero_le_two
      (fun x _ ↦ (hψ x).continuousAt.continuousWithinAt) (fun x _ ↦ hψ x)
      (fun x hx ↦ by linarith [Real.exp_le_exp.mpr (hu_ge_neg_one x (Ioo_subset_Icc_self hx))])
    dsimp [ψ] at hcmp; rw [hdu0] at hcmp; linarith
  have hdrift : ∀ x ≥ (2 : ℝ),
      2 * Real.exp (-1) * x + (1 - 4 * Real.exp (-1)) ≤ u x - (-x ^ 2 / 2) := fun x hx ↦ by
    have hu2_ge : -1 ≤ u 2 := hu_ge_neg_one 2 ⟨zero_le_two, le_rfl⟩
    have hquad := quad_lower_of_second_deriv_ge (x₀ := 2) (c := -1)
      (fun s _ ↦ (hode s).2.1)
      (fun s _ ↦ by have hd2 := (hode s).2.2; rwa [hrhs0 (u s)] at hd2)
      (fun s _ ↦ by linarith [Real.exp_pos (u s)]) hx
    have hlin_mul := mul_le_mul_of_nonneg_right hdu2_ge (sub_nonneg.mpr hx)
    nlinarith
  have hnot_top : ¬ IsBigO atTop (fun x ↦ u x - (-x ^ 2 / 2)) (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine not_isBigO_one_of_tendsto_norm_atTop ?_
    rw [Filter.tendsto_atTop]; intro B
    have hlin_top : Tendsto (fun x : ℝ ↦ 2 * Real.exp (-1) * x + (1 - 4 * Real.exp (-1)))
        atTop atTop :=
      (Tendsto.const_mul_atTop (by positivity) tendsto_id).atTop_add tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      hlin_top.eventually (eventually_ge_atTop (max B 0))] with x hx2 hxB
    have hdr := hdrift x hx2
    rw [Real.norm_eq_abs, abs_of_nonneg ((le_max_right B 0).trans (hxB.trans hdr))]
    exact (le_max_left B 0).trans (hxB.trans hdr)
  refine ⟨u, hwall, hu0, hdu0, heven, fun x ↦ by rw [hu0]; exact hle x, hdrift, hnot_top, ?_⟩
  intro hbot
  have hcomp : IsBigO atTop (fun x ↦ u (-x) - (-(-x) ^ 2 / 2)) (fun _ : ℝ ↦ (1 : ℝ)) :=
    hbot.comp_tendsto tendsto_neg_atTop_atBot
  have hcongr : (fun x ↦ u (-x) - (-(-x) ^ 2 / 2)) = fun x ↦ u x - (-x ^ 2 / 2) := by
    ext x; simp [heven x]
  rw [hcongr] at hcomp; exact hnot_top hcomp

/-- For every nonzero shift $\tau \ne 0$ and every Higgs-to-magnetic domain-wall solution $u$, its
translate $x \mapsto u(x - \tau)$ also solves `IsHiggsToMagneticWall β`, and $u$ and its
$\tau$-translate cannot both satisfy $u(x) - (-x^2 / 2) = O(1)$ as $x \to +\infty$. -/
theorem errata_higgsToMagnetic_shift_not_neg_half_sq_plus_O1 {β τ : ℝ} {u : ℝ → ℝ}
    (hτ : τ ≠ 0) (hu : IsHiggsToMagneticWall β u) :
    IsHiggsToMagneticWall β (fun x ↦ u (x - τ)) ∧
    ¬ (IsBigO atTop (fun x ↦ u x - (-x ^ 2 / 2)) (fun _ : ℝ ↦ (1 : ℝ)) ∧
      IsBigO atTop (fun x ↦ u (x - τ) - (-x ^ 2 / 2)) (fun _ : ℝ ↦ (1 : ℝ))) := by
  rw [isHiggsToMagneticWall_def] at hu ⊢
  refine ⟨⟨isDomainWallODE_shift hu.1 τ,
    hu.2.1.comp (tendsto_sub_const_atBot τ),
    hu.2.2.comp (tendsto_sub_const_atTop τ)⟩, ?_⟩
  rintro ⟨hO1, hO2⟩
  have hdiff : IsBigO atTop
      (fun x ↦ (u (x - τ) - (-x ^ 2 / 2)) - (u (x - τ) - (-(x - τ) ^ 2 / 2)))
      (fun _ : ℝ ↦ (1 : ℝ)) :=
    hO2.sub (hO1.comp_tendsto (tendsto_sub_const_atTop τ))
  have hid : (fun x ↦ (u (x - τ) - (-x ^ 2 / 2)) - (u (x - τ) - (-(x - τ) ^ 2 / 2))) =
      fun x ↦ τ * x - τ ^ 2 / 2 := by ext x; ring
  rw [hid] at hdiff
  refine not_isBigO_one_of_tendsto_norm_atTop ?_ hdiff
  rw [Filter.tendsto_atTop]; intro B
  have hmul : Tendsto (fun x : ℝ ↦ |τ| * x - τ ^ 2 / 2) atTop atTop :=
    (Tendsto.const_mul_atTop (abs_pos.mpr hτ) tendsto_id).atTop_add tendsto_const_nhds
  filter_upwards [eventually_ge_atTop (0 : ℝ), hmul.eventually (eventually_ge_atTop B)]
    with x hx0 hxB
  rw [Real.norm_eq_abs]
  have h5 := abs_add_le (τ * x - τ ^ 2 / 2) (τ ^ 2 / 2)
  rw [show τ * x - τ ^ 2 / 2 + τ ^ 2 / 2 = τ * x by ring,
    abs_mul, abs_of_nonneg hx0, abs_of_nonneg (by positivity : 0 ≤ τ ^ 2 / 2)] at h5
  linarith

/-! ### 6. Equality at $\beta = 0$ and Reversal for $\beta < 0$ of Right-Hand-Side Bounds -/

/-- At $\beta = 0$, for every $u \in \mathbb{R}$, both $2(e^u - 1) / \sqrt{4 - 0}$ and
`domainWallRHS 0 u` equal $e^u - 1$, so neither strict inequality holds. -/
theorem errata_ineq_2_10_eq_at_beta_zero (u : ℝ) :
    2 * (Real.exp u - 1) / Real.sqrt (4 - (0 : ℝ)) = domainWallRHS 0 u ∧
    domainWallRHS 0 u = Real.exp u - 1 ∧
    ¬ (2 * (Real.exp u - 1) / Real.sqrt (4 - (0 : ℝ)) < domainWallRHS 0 u) ∧
    ¬ (domainWallRHS 0 u < Real.exp u - 1) := by
  have hrhs : domainWallRHS 0 u = Real.exp u - 1 := by
    rw [domainWallRHS_apply, bornInfeldRadical_apply]; norm_num
  have hlhs : 2 * (Real.exp u - 1) / Real.sqrt (4 - (0 : ℝ)) = Real.exp u - 1 := by
    rw [sub_zero, sqrt_four]; ring
  exact ⟨hlhs.trans hrhs.symm, hrhs, by linarith, by linarith⟩

/-- For every $\beta < 0$ and $u < 0$, the strict bounds
$e^u - 1 < F_\beta(u) < 2(e^u - 1) / \sqrt{4 - \beta}$ hold, reversing both strict inequalities
from the $0 < \beta < 4$ regime. -/
theorem errata_ineq_2_10_reverses_for_neg_beta {β u : ℝ} (hβ : β < 0) (hu : u < 0) :
    Real.exp u - 1 < domainWallRHS β u ∧
    domainWallRHS β u < 2 * (Real.exp u - 1) / Real.sqrt (4 - β) ∧
    ¬ (2 * (Real.exp u - 1) / Real.sqrt (4 - β) < domainWallRHS β u) ∧
    ¬ (domainWallRHS β u < Real.exp u - 1) := by
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hexp_lt : Real.exp u < 1 := Real.exp_lt_one_iff.mpr hu
  have hsub_neg : Real.exp u - 1 < 0 := by linarith
  have hsq_pos : 0 < (Real.exp u - 1) ^ 2 := sq_pos_of_neg hsub_neg
  have hsq_lt : (Real.exp u - 1) ^ 2 < 1 := by nlinarith
  have hrad_gt : 1 < bornInfeldRadical β u := by rw [bornInfeldRadical_apply]; nlinarith
  have hrad_lt : bornInfeldRadical β u < (4 - β) / 4 := by rw [bornInfeldRadical_apply]; nlinarith
  have hsqrt_gt : 1 < Real.sqrt (bornInfeldRadical β u) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one hrad_gt
  have hsqrt_lt : Real.sqrt (bornInfeldRadical β u) < Real.sqrt (4 - β) / 2 := by
    have h := Real.sqrt_lt_sqrt (by linarith : 0 ≤ bornInfeldRadical β u) hrad_lt
    rwa [Real.sqrt_div (by linarith : 0 ≤ 4 - β), sqrt_four] at h
  have hinv_lt_one : 1 / Real.sqrt (bornInfeldRadical β u) < 1 := by
    simpa using one_div_lt_one_div_of_lt zero_lt_one hsqrt_gt
  have hinv_gt : 2 / Real.sqrt (4 - β) < 1 / Real.sqrt (bornInfeldRadical β u) := by
    have h := one_div_lt_one_div_of_lt (by linarith : 0 < Real.sqrt (bornInfeldRadical β u))
      hsqrt_lt
    rwa [show 1 / (Real.sqrt (4 - β) / 2) = 2 / Real.sqrt (4 - β) by ring] at h
  have h1 : Real.exp u - 1 < domainWallRHS β u := by
    rw [domainWallRHS_apply, div_eq_mul_one_div]
    simpa using mul_lt_mul_of_neg_left hinv_lt_one hsub_neg
  have h2 : domainWallRHS β u < 2 * (Real.exp u - 1) / Real.sqrt (4 - β) := by
    rw [domainWallRHS_apply, div_eq_mul_one_div]
    have hm := mul_lt_mul_of_neg_left hinv_gt hsub_neg
    rwa [show (Real.exp u - 1) * (2 / Real.sqrt (4 - β)) =
      2 * (Real.exp u - 1) / Real.sqrt (4 - β) by ring] at hm
  exact ⟨h1, h2, by linarith, by linarith⟩

/-- At the admissible parameter $\beta = -5 < 0$, both strict bounds reverse at $u = -1$ and along
every point $x \in \mathbb{R}$ of a magnetic-to-magnetic domain-wall solution. -/
theorem errata_ineq_2_10_witness_neg_five :
    IsAdmissibleBornParam (-5) ∧
    Real.exp (-1) - 1 < domainWallRHS (-5) (-1) ∧
    domainWallRHS (-5) (-1) < 2 * (Real.exp (-1) - 1) / Real.sqrt (4 - (-5 : ℝ)) ∧
    ∃ u : ℝ → ℝ,
      IsMagneticToMagneticWall (-5) u ∧
      ∀ x : ℝ,
        Real.exp (u x) - 1 < domainWallRHS (-5) (u x) ∧
        domainWallRHS (-5) (u x) < 2 * (Real.exp (u x) - 1) / Real.sqrt (4 - (-5 : ℝ)) := by
  have hβ : IsAdmissibleBornParam (-5) := isAdmissibleBornParam_iff.mpr (by norm_num)
  obtain ⟨h1, h2, _, _⟩ := errata_ineq_2_10_reverses_for_neg_beta (by norm_num : (-5 : ℝ) < 0)
    (by norm_num : (-1 : ℝ) < 0)
  obtain ⟨u, hwall, _, _, _, hle⟩ :=
    exists_even_magneticToMagneticWall (u₀ := -1) hβ (by norm_num)
  refine ⟨hβ, h1, h2, u, hwall, fun x ↦ ?_⟩
  have hux : u x < 0 := (hle x).trans_lt (by norm_num)
  obtain ⟨hx1, hx2, _, _⟩ := errata_ineq_2_10_reverses_for_neg_beta (by norm_num : (-5 : ℝ) < 0) hux
  exact ⟨hx1, hx2⟩

end Papers.arxiv_2307_06539
