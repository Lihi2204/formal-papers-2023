module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giancarlo Benettin, Giuseppe Orsatti,
   Antonio Ponno, "On the role of the Integrable Toda model in one-dimensional molecular
   dynamics", arXiv:2307.00596 (v1), https://arxiv.org/abs/2307.00596v1, DOI:
   https://doi.org/10.1007/s10955-023-03147-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2307_00596.Defs

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2307_00596.PotentialNormalForm
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Toda Exponential Potential, Dubrovin's ODE Characterization, and FPU Contact Identities

Formalization of the Toda exponential potential `\mathcal{T}` and its polynomial truncations
`\mathcal{T}_j`, Dubrovin's differential-equation characterization `k_4(r) = 1`, and the
Fermi–Pasta–Ulam (FPU) contact and Taylor-invariant formulas from Giancarlo Benettin, Giuseppe
Orsatti, and Antonio Ponno, *On the role of the integrable Toda model in one-dimensional molecular
dynamics* (`arXiv:2307.00596v1`), Sections 1, 2.1, and 3A.

## Main declarations

- **Toda potential**: `todaPotential`, `todaTrunc`, `analyticAt_todaPotential`,
  `contDiff_todaPotential`, `deriv_todaPotential`, `iteratedDeriv_todaPotential`,
  `isLambdaNormalForm_todaPotential`, `isGenericMinimumAt_todaPotential`, `todaPotential_nonneg`,
  `todaPotential_eq_zero_iff`, `lambdaNormalForm_todaPotential`,
  `potentialInvariantCoeff_todaPotential`.
- **Dubrovin's ODE characterization**: `dubrovinInvariant`, `dubrovinInvariant_todaPotential`,
  `dubrovinInvariant_smul`, `dubrovinInvariant_eq_one_iff_exp_add_affine`,
  `dubrovinInvariant_eq_one_iff_affine_toda`, `eqOn_todaPotential_of_dubrovinInvariant`.
- **FPU contact and invariant formulas**: `fpuQuarticPotential`, `fpuTodaBeta`, `fpuTodaGamma`,
  `isGenericMinimumAt_fpuQuarticPotential`, `iteratedDeriv_fpuQuarticPotential_sub_toda`,
  `fpuQuarticPotential_sub_toda_isBigO`, `fpu_quartic_contact_omitted_fourth_counterexample`,
  `potentialInvariantCoeff_fpuQuarticPotential_four_sub_one`,
  `potentialInvariantCoeff_fpuQuarticPotential_five_sub_one`,
  `fpu_original_beta_zero_delta_four_witness`.

## Source correspondence (`role_of_toda.tex`, `arXiv:2307.00596v1`)

- Section 1 (, , lines 180–204, 238–241): `todaPotential`,
  `fpuQuarticPotential`, `fpuTodaBeta`, `fpuTodaGamma`,
  `iteratedDeriv_fpuQuarticPotential_sub_toda`, `fpuQuarticPotential_sub_toda_isBigO`.
- Section 2.1 Remark (lines 408–419): `potentialInvariantCoeff_todaPotential`, `dubrovinInvariant`,
  `dubrovinInvariant_todaPotential`, `dubrovinInvariant_eq_one_iff_exp_add_affine`,
  `dubrovinInvariant_eq_one_iff_affine_toda`, `eqOn_todaPotential_of_dubrovinInvariant`.
- Section 3A (lines 595–598, 620–633): `todaTrunc`,
  `potentialInvariantCoeff_fpuQuarticPotential_four_sub_one`,
  `potentialInvariantCoeff_fpuQuarticPotential_five_sub_one`,
  `fpu_original_beta_zero_delta_four_witness`.

## Formalization Notes

1. Section 1 quartic remainder display (lines 199–200) omits the `1 / 4` factor on
   `(\beta - \beta_T) \xi^4` (`fpu_quartic_contact_omitted_fourth_counterexample`,
   `fpuQuarticPotential_sub_toda_isBigO`).
2. Section 3A parenthetical remark (lines 629–630) writes `\Delta_4 = -2 / 3` for original FPU
   (`\beta = 0`) instead of `-1` (`fpu_original_beta_zero_delta_four_witness`,
   `potentialInvariantCoeff_fpuQuarticPotential_four_sub_one`).
-/

public section

open Filter Metric Set Topology
open scoped ContDiff BigOperators

namespace Papers.arxiv_2307_00596

/-! ### 4. Toda Potential, Equivalence Characterization, and Dubrovin's ODE Theorem -/

section TodaAndDubrovin

/-- The Toda exponential potential `\mathcal{T}(ξ) = (e^{λ ξ} - λ ξ - 1) / λ^2`. -/
noncomputable def todaPotential (lam ξ : ℝ) : ℝ :=
  (Real.exp (lam * ξ) - lam * ξ - 1) / lam ^ 2

theorem todaPotential_def (lam ξ : ℝ) :
    todaPotential lam ξ = (Real.exp (lam * ξ) - lam * ξ - 1) / lam ^ 2 := by rfl

/-- Polynomial Taylor truncation `\mathcal{T}_j(ξ) = ∑_{k=2}^j λ^{k-2} ξ^k / k!` of the Toda
potential. -/
noncomputable def todaTrunc (lam : ℝ) (j : ℕ) (ξ : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 j, lam ^ (k - 2) * ξ ^ k / (k.factorial : ℝ)

theorem todaTrunc_def (lam : ℝ) (j : ℕ) (ξ : ℝ) :
    todaTrunc lam j ξ = ∑ k ∈ Finset.Icc 2 j, lam ^ (k - 2) * ξ ^ k / (k.factorial : ℝ) := by rfl

/-- `todaPotential lam` is real-analytic everywhere on `ℝ`. -/
theorem analyticAt_todaPotential (lam ξ : ℝ) : AnalyticAt ℝ (todaPotential lam) ξ := by
  unfold todaPotential
  exact ((((analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)).sub
    (analyticAt_const.mul analyticAt_id)).sub analyticAt_const).div_const)

/-- `todaPotential lam` is `C^∞` on `ℝ`. -/
theorem contDiff_todaPotential (lam : ℝ) (n : ℕ∞ω) : ContDiff ℝ n (todaPotential lam) :=
  (contDiff_iff_contDiffAt.mpr fun ξ ↦ (analyticAt_todaPotential lam ξ).contDiffAt)

@[simp]
theorem todaPotential_zero (lam : ℝ) : todaPotential lam 0 = 0 := by
  simp [todaPotential]

/-- First derivative of `todaPotential lam` (`(e^{\lambda \xi} - 1) / \lambda` for `lam ≠ 0`). -/
theorem deriv_todaPotential {lam : ℝ} (hlam : lam ≠ 0) (ξ : ℝ) :
    deriv (todaPotential lam) ξ = (Real.exp (lam * ξ) - 1) / lam := by
  have hd : HasDerivAt (todaPotential lam) ((Real.exp (lam * ξ) - 1) / lam) ξ := by
    have h1 : HasDerivAt (fun t ↦ Real.exp (lam * t) - lam * t - 1)
        (Real.exp (lam * ξ) * lam - lam) ξ := by
      have hexp : HasDerivAt (fun t ↦ Real.exp (lam * t)) (Real.exp (lam * ξ) * lam) ξ :=
        (Real.hasDerivAt_exp (lam * ξ)).comp ξ
          (by simpa using (hasDerivAt_id ξ).const_mul lam)
      exact (hexp.sub (by simpa using (hasDerivAt_id ξ).const_mul lam)).sub_const 1
    have hdiv := h1.div_const (lam ^ 2)
    have hfn : (fun t ↦ (Real.exp (lam * t) - lam * t - 1) / lam ^ 2) = todaPotential lam := by rfl
    rw [hfn] at hdiv
    convert hdiv using 1
    field_simp [hlam]
  exact hd.deriv

/-- Iterated derivative of `todaPotential lam` for `j ≥ 2`: `λ^{j-2} e^{λ ξ}`. -/
theorem iteratedDeriv_todaPotential {lam : ℝ} (hlam : lam ≠ 0) {j : ℕ} (hj : 2 ≤ j) (ξ : ℝ) :
    iteratedDeriv j (todaPotential lam) ξ = lam ^ (j - 2) * Real.exp (lam * ξ) := by
  have h2 : iteratedDeriv 2 (todaPotential lam) = fun t ↦ Real.exp (lam * t) := by
    ext t
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (todaPotential lam) = fun s ↦ (Real.exp (lam * s) - 1) / lam :=
      funext (deriv_todaPotential hlam)
    rw [hev]
    have hd : HasDerivAt (fun s ↦ (Real.exp (lam * s) - 1) / lam) (Real.exp (lam * t)) t := by
      have hexp : HasDerivAt (fun s ↦ Real.exp (lam * s)) (Real.exp (lam * t) * lam) t :=
        (Real.hasDerivAt_exp (lam * t)).comp t
          (by simpa using (hasDerivAt_id t).const_mul lam)
      convert (hexp.sub_const 1).div_const lam using 1
      field_simp [hlam]
    exact hd.deriv
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [Nat.add_sub_cancel]
  have hiter : ∀ m : ℕ, iteratedDeriv (m + 2) (todaPotential lam) =
      iteratedDeriv m (iteratedDeriv 2 (todaPotential lam)) := by
    intro m
    induction m with
    | zero => simp
    | succ m hm =>
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, iteratedDeriv_succ, hm, ← iteratedDeriv_succ]
  rw [hiter k, h2, iteratedDeriv_exp_const_mul]

/-- `todaPotential lam` is in $\lambda$-normal form at `0` when `lam ≠ 0`. -/
theorem isLambdaNormalForm_todaPotential {lam : ℝ} (hlam : lam ≠ 0) :
    IsLambdaNormalForm (todaPotential lam) lam :=
  ⟨todaPotential_zero lam, by simp [deriv_todaPotential hlam],
    by simp [iteratedDeriv_todaPotential hlam (j := 2) le_rfl],
    by simp [iteratedDeriv_todaPotential hlam (j := 3) (by decide)]⟩

/-- `todaPotential lam` has a generic minimum at `0` when `lam ≠ 0`. -/
theorem isGenericMinimumAt_todaPotential {lam : ℝ} (hlam : lam ≠ 0) :
    IsGenericMinimumAt (todaPotential lam) 0 :=
  { analyticAt := analyticAt_todaPotential lam 0
    deriv_eq_zero := by simp [deriv_todaPotential hlam]
    iteratedDeriv_two_pos := by simp [iteratedDeriv_todaPotential hlam (j := 2) le_rfl]
    iteratedDeriv_three_ne_zero := by
      simpa [iteratedDeriv_todaPotential hlam (j := 3) (by decide)] using hlam }

/-- Global nonnegativity of the Toda potential: `0 ≤ todaPotential lam ξ`. -/
theorem todaPotential_nonneg (lam ξ : ℝ) : 0 ≤ todaPotential lam ξ := by
  rw [todaPotential_def]
  exact div_nonneg (by linarith [Real.add_one_le_exp (lam * ξ)]) (sq_nonneg lam)

/-- `0` is the unique global minimum of `todaPotential lam` when `lam ≠ 0`. -/
theorem todaPotential_eq_zero_iff {lam : ℝ} (hlam : lam ≠ 0) (ξ : ℝ) :
    todaPotential lam ξ = 0 ↔ ξ = 0 := by
  constructor
  · intro h
    rw [todaPotential_def, div_eq_zero_iff] at h
    rcases h with hnum | hden
    · have hle : Real.exp (lam * ξ) ≤ lam * ξ + 1 := by linarith
      by_contra hξ
      have hne : lam * ξ ≠ 0 := mul_ne_zero hlam hξ
      linarith [Real.add_one_lt_exp hne]
    · exact absurd (sq_eq_zero_iff.mp hden) hlam
  · rintro rfl
    exact todaPotential_zero lam

/-- `todaPotential lam` is fixed by the $\lambda$-normal-form reduction at `0`. -/
theorem lambdaNormalForm_todaPotential {lam : ℝ} (hlam : lam ≠ 0) :
    lambdaNormalForm lam (todaPotential lam) 0 = todaPotential lam := by
  ext ξ
  have h2 : iteratedDeriv 2 (todaPotential lam) 0 = 1 :=
    (isLambdaNormalForm_todaPotential hlam).iteratedDeriv_two_zero
  have h3 : iteratedDeriv 3 (todaPotential lam) 0 = lam :=
    (isLambdaNormalForm_todaPotential hlam).iteratedDeriv_three_zero
  simp [lambdaNormalForm_def, h2, h3, hlam]

/-- Every invariant coefficient `k_j` (`j ≥ 2`) of `todaPotential lam` at any `r : ℝ` equals `1`. -/
theorem potentialInvariantCoeff_todaPotential {lam : ℝ} (hlam : lam ≠ 0) (r : ℝ)
    {j : ℕ} (hj : 2 ≤ j) :
    potentialInvariantCoeff (todaPotential lam) r j = 1 := by
  rw [potentialInvariantCoeff_def,
    iteratedDeriv_todaPotential hlam (j := 2) le_rfl r,
    iteratedDeriv_todaPotential hlam (j := 3) (by decide) r,
    iteratedDeriv_todaPotential hlam hj r]
  have hexp_ne : Real.exp (lam * r) ≠ 0 := (Real.exp_pos _).ne'
  simp only [Nat.sub_self, pow_zero, one_mul, show (3 - 2 : ℕ) = 1 from rfl, pow_one]
  rw [← zpow_natCast lam (j - 2), Int.ofNat_sub hj]
  push_cast
  rw [mul_zpow,
    show Real.exp (lam * r) ^ ((j : ℤ) - 3) /
      (lam ^ ((j : ℤ) - 2) * Real.exp (lam * r) ^ ((j : ℤ) - 2)) *
      (lam ^ ((j : ℤ) - 2) * Real.exp (lam * r)) =
      (lam ^ ((j : ℤ) - 2) / lam ^ ((j : ℤ) - 2)) *
      (Real.exp (lam * r) ^ ((j : ℤ) - 3) * Real.exp (lam * r) /
        Real.exp (lam * r) ^ ((j : ℤ) - 2)) by ring,
    div_self (zpow_ne_zero _ hlam), one_mul, ← zpow_add_one₀ hexp_ne,
    show ((j : ℤ) - 3) + 1 = (j : ℤ) - 2 by ring, div_self (zpow_ne_zero _ hexp_ne)]


/-- Dubrovin's invariant `k_4(r) = f''(r) f^{(4)}(r) / (f'''(r))^2`. -/
noncomputable def dubrovinInvariant (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  iteratedDeriv 2 f r * iteratedDeriv 4 f r / (iteratedDeriv 3 f r) ^ 2

theorem dubrovinInvariant_def (f : ℝ → ℝ) (r : ℝ) :
    dubrovinInvariant f r =
      iteratedDeriv 2 f r * iteratedDeriv 4 f r / (iteratedDeriv 3 f r) ^ 2 := by rfl

/-- `dubrovinInvariant f r` equals `potentialInvariantCoeff f r 4`. -/
theorem dubrovinInvariant_eq_potentialInvariantCoeff (f : ℝ → ℝ) (r : ℝ) :
    dubrovinInvariant f r = potentialInvariantCoeff f r 4 := by
  rw [dubrovinInvariant_def, potentialInvariantCoeff_eq_pow (by decide)]
  norm_num
  ring

/-- `dubrovinInvariant (todaPotential lam) r = 1` identically for `lam ≠ 0`. -/
theorem dubrovinInvariant_todaPotential {lam : ℝ} (hlam : lam ≠ 0) (r : ℝ) :
    dubrovinInvariant (todaPotential lam) r = 1 := by
  rw [dubrovinInvariant_eq_potentialInvariantCoeff]
  exact potentialInvariantCoeff_todaPotential hlam r (by decide)

/-- `dubrovinInvariant` is invariant under positive-scale affine potential transformations. -/
theorem dubrovinInvariant_smul (g : AffinePotentialTransform) (f : ℝ → ℝ) (r : ℝ) :
    dubrovinInvariant (g • f) r = dubrovinInvariant f (g.argScale * r + g.argShift) := by
  rw [dubrovinInvariant_def, dubrovinInvariant_def,
    iteratedDeriv_smul_affinePotentialTransform (by decide),
    iteratedDeriv_smul_affinePotentialTransform (by decide),
    iteratedDeriv_smul_affinePotentialTransform (by decide)]
  have hA : g.scale ≠ 0 := g.scale_pos.ne'
  have hC : g.argScale ≠ 0 := g.argScale_ne_zero
  field_simp [hA, hC]

private theorem hasDerivAt_iteratedDeriv_of_contDiffOn {f : ℝ → ℝ} {U : Set ℝ} {m n : ℕ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) (hmn : m < n) {r : ℝ} (hr : r ∈ U) :
    HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f r) r := by
  have hd : DifferentiableOn ℝ (iteratedDerivWithin m f U) U :=
    hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hmn) hU.uniqueDiffOn
  have heq : iteratedDerivWithin m f U =ᶠ[𝓝 r] iteratedDeriv m f :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨U, hU.mem_nhds hr, fun y hy ↦ iteratedDerivWithin_of_isOpen hU hy⟩
  have hder : HasDerivAt (iteratedDerivWithin m f U)
      (deriv (iteratedDerivWithin m f U) r) r :=
    (hd.differentiableAt (hU.mem_nhds hr)).hasDerivAt
  have hder_eq : deriv (iteratedDerivWithin m f U) r = iteratedDeriv (m + 1) f r := by
    rw [heq.deriv_eq, ← iteratedDeriv_succ]
  rw [hder_eq] at hder
  exact hder.congr_of_eventuallyEq heq.symm

/-- **Dubrovin's exponential integration theorem**: on any convex open set `U ⊆ ℝ`, a `C⁴`
potential with `f'' > 0` and `f''' ≠ 0` satisfies `k_4(r) = 1` identically on `U` if and only if
either `U = ∅` or `f(r) = A e^{κ r} + c₁ r + c₀` on `U` with `A > 0` and `κ ≠ 0`. -/
theorem dubrovinInvariant_eq_one_iff_exp_add_affine {U : Set ℝ} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f U)
    (hf2 : ∀ r ∈ U, 0 < iteratedDeriv 2 f r) (hf3 : ∀ r ∈ U, iteratedDeriv 3 f r ≠ 0) :
    (∀ r ∈ U, dubrovinInvariant f r = 1) ↔
      (U = ∅ ∨ ∃ A > 0, ∃ κ ≠ 0, ∃ c₁ c₀ : ℝ,
        ∀ r ∈ U, f r = A * Real.exp (κ * r) + c₁ * r + c₀) := by
  constructor
  · intro hk4
    by_cases hUne : U = ∅
    · exact Or.inl hUne
    refine Or.inr ?_
    obtain ⟨r₀, hr₀⟩ := Set.nonempty_iff_ne_empty.mpr hUne
    have hpre : IsPreconnected U := Real.convex_iff_isPreconnected.mp hU_conv
    have hdiff2 : DifferentiableOn ℝ (iteratedDeriv 2 f) U := fun r hr ↦
      (hasDerivAt_iteratedDeriv_of_contDiffOn hU_open hf (m := 2) (n := 4)
        (by decide) hr).differentiableAt.differentiableWithinAt
    have hdiff3 : DifferentiableOn ℝ (iteratedDeriv 3 f) U := fun r hr ↦
      (hasDerivAt_iteratedDeriv_of_contDiffOn hU_open hf (m := 3) (n := 4)
        (by decide) hr).differentiableAt.differentiableWithinAt
    have hratio_const : ∃ κ : ℝ, ∀ r ∈ U,
        iteratedDeriv 3 f r / iteratedDeriv 2 f r = κ := by
      refine ⟨iteratedDeriv 3 f r₀ / iteratedDeriv 2 f r₀, fun r hr ↦ ?_⟩
      refine hU_open.is_const_of_deriv_eq_zero hpre
        (hdiff3.div hdiff2 fun x hx ↦ (hf2 x hx).ne') ?_ hr hr₀
      intro x hx
      have hd2 := hasDerivAt_iteratedDeriv_of_contDiffOn hU_open hf (m := 2) (n := 4)
        (by decide) hx
      have hd3 := hasDerivAt_iteratedDeriv_of_contDiffOn hU_open hf (m := 3) (n := 4)
        (by decide) hx
      have hd_div := hd3.div hd2 (hf2 x hx).ne'
      rw [hd_div.deriv]
      have hk := hk4 x hx
      rw [dubrovinInvariant_def] at hk
      have h3ne := hf3 x hx
      have hmul : iteratedDeriv 2 f x * iteratedDeriv 4 f x = (iteratedDeriv 3 f x) ^ 2 :=
        (div_eq_one_iff_eq (pow_ne_zero 2 h3ne)).mp hk
      have hnum : iteratedDeriv 4 f x * iteratedDeriv 2 f x -
          iteratedDeriv 3 f x * iteratedDeriv 3 f x = 0 := by linarith
      simp [hnum]
    obtain ⟨κ, hκ⟩ := hratio_const
    have hκ_ne : κ ≠ 0 := by
      rw [← hκ r₀ hr₀]
      exact div_ne_zero (hf3 r₀ hr₀) (hf2 r₀ hr₀).ne'
    have hlog_deriv : ∀ r ∈ U,
        HasDerivAt (fun x ↦ Real.log (iteratedDeriv 2 f x) - κ * x) 0 r := by
      intro r hr
      have hd2 := hasDerivAt_iteratedDeriv_of_contDiffOn hU_open hf (m := 2) (n := 4)
        (by decide) hr
      have hlog := hd2.log (hf2 r hr).ne'
      have hlin := (hasDerivAt_id r).const_mul κ
      have hd := hlog.sub hlin
      have hval : iteratedDeriv (2 + 1) f r / iteratedDeriv 2 f r - κ * 1 = 0 := by
        have h3 := hκ r hr
        linarith
      exact hval ▸ hd
    have hlog_const : ∃ C : ℝ, ∀ r ∈ U,
        Real.log (iteratedDeriv 2 f r) - κ * r = C := by
      refine ⟨Real.log (iteratedDeriv 2 f r₀) - κ * r₀, fun r hr ↦ ?_⟩
      refine hU_open.is_const_of_deriv_eq_zero hpre
        ((hdiff2.log fun x hx ↦ (hf2 x hx).ne').sub (by fun_prop))
        (fun x hx ↦ (hlog_deriv x hx).deriv) hr hr₀
    obtain ⟨C, hC⟩ := hlog_const
    have hf2_exp : ∀ r ∈ U, iteratedDeriv 2 f r = Real.exp C * Real.exp (κ * r) := by
      intro r hr
      have hlog : Real.log (iteratedDeriv 2 f r) = C + κ * r := by linarith [hC r hr]
      calc
        iteratedDeriv 2 f r = Real.exp (Real.log (iteratedDeriv 2 f r)) :=
          (Real.exp_log (hf2 r hr)).symm
        _ = Real.exp (C + κ * r) := by rw [hlog]
        _ = Real.exp C * Real.exp (κ * r) := Real.exp_add C (κ * r)
    set A : ℝ := Real.exp C / κ ^ 2
    have hA_pos : 0 < A := div_pos (Real.exp_pos C) (sq_pos_of_ne_zero hκ_ne)
    have hdiff0 : DifferentiableOn ℝ f U := fun r hr ↦
      (hasDerivAt_iteratedDeriv_of_contDiffOn hU_open hf (m := 0) (n := 4)
        (by decide) hr).differentiableAt.differentiableWithinAt
    have hdiff1 : DifferentiableOn ℝ (deriv f) U := fun r hr ↦ by
      simpa [iteratedDeriv_one] using
        (hasDerivAt_iteratedDeriv_of_contDiffOn hU_open hf (m := 1) (n := 4)
          (by decide) hr).differentiableAt.differentiableWithinAt
    have hd_diff1 : U.EqOn (deriv (deriv f))
        (deriv (fun r ↦ A * κ * Real.exp (κ * r))) := by
      intro r hr
      have hd1 : HasDerivAt (deriv f) (iteratedDeriv 2 f r) r := by
        simpa [iteratedDeriv_one] using
          hasDerivAt_iteratedDeriv_of_contDiffOn hU_open hf (m := 1) (n := 4) (by decide) hr
      have hd_exp : HasDerivAt (fun t ↦ A * κ * Real.exp (κ * t))
          (A * κ * (Real.exp (κ * r) * κ)) r := by
        have h := (Real.hasDerivAt_exp (κ * r)).comp r
          (by simpa using (hasDerivAt_id r).const_mul κ)
        exact h.const_mul (A * κ)
      rw [hd1.deriv, hd_exp.deriv, hf2_exp r hr]
      simp only [A]
      field_simp [hκ_ne]
    obtain ⟨c₁, hc₁⟩ := hU_open.exists_eq_add_of_deriv_eq hpre hdiff1
      (by fun_prop : DifferentiableOn ℝ (fun r ↦ A * κ * Real.exp (κ * r)) U) hd_diff1
    have hd_diff0 : U.EqOn (deriv f) (deriv (fun r ↦ A * Real.exp (κ * r) + c₁ * r)) := by
      intro r hr
      have hlin : HasDerivAt (fun t ↦ A * Real.exp (κ * t) + c₁ * t)
          (A * (Real.exp (κ * r) * κ) + c₁) r := by
        have hexp : HasDerivAt (fun t ↦ A * Real.exp (κ * t))
            (A * (Real.exp (κ * r) * κ)) r :=
          ((Real.hasDerivAt_exp (κ * r)).comp r
            (by simpa using (hasDerivAt_id r).const_mul κ)).const_mul A
        exact hexp.add (by simpa using (hasDerivAt_id r).const_mul c₁)
      rw [hc₁ hr, hlin.deriv]
      ring
    obtain ⟨c₀, hc₀⟩ := hU_open.exists_eq_add_of_deriv_eq hpre hdiff0
      (by fun_prop : DifferentiableOn ℝ (fun r ↦ A * Real.exp (κ * r) + c₁ * r) U) hd_diff0
    refine ⟨A, hA_pos, κ, hκ_ne, c₁, c₀, fun r hr ↦ ?_⟩
    simpa [add_assoc] using hc₀ hr
  · rintro (rfl | ⟨A, hA, κ, hκ, c₁, c₀, hfeq⟩)
    · intro r hr; exact False.elim hr
    · intro r hr
      have hev : f =ᶠ[𝓝 r] fun t ↦ A * Real.exp (κ * t) + c₁ * t + c₀ :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hr, fun t ht ↦ hfeq t ht⟩
      have hlin2 : iteratedDeriv 2 (fun t : ℝ ↦ c₁ * t + c₀) = 0 := by
        have : (fun t : ℝ ↦ c₁ * t + c₀) = fun t ↦ c₀ + t • c₁ := by ext t; ring
        rw [this, TauCeti.iteratedDeriv_two_const_add_smul]
      have cd_exp : ∀ k : ℕ, ContDiffAt ℝ k (fun t : ℝ ↦ A * Real.exp (κ * t)) r := fun k ↦ by
        fun_prop
      have cd_lin : ∀ k : ℕ, ContDiffAt ℝ k (fun t : ℝ ↦ c₁ * t + c₀) r := fun k ↦ by fun_prop
      have hfn : (fun t : ℝ ↦ A * Real.exp (κ * t) + c₁ * t + c₀) =
          fun t ↦ A * Real.exp (κ * t) + (c₁ * t + c₀) := by ext t; ring
      have hdk (k : ℕ) (hk : 2 ≤ k) : iteratedDeriv k f r = A * κ ^ k * Real.exp (κ * r) := by
        have hlink : iteratedDeriv k (fun t : ℝ ↦ c₁ * t + c₀) = 0 := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
          have hadd (n : ℕ) : iteratedDeriv (n + 2) (fun t : ℝ ↦ c₁ * t + c₀) = 0 := by
            induction n with
            | zero => exact hlin2
            | succ n hn => rw [show n + 1 + 2 = (n + 2) + 1 by omega, iteratedDeriv_succ, hn]; simp
          exact hadd m
        rw [hev.iteratedDeriv_eq k, hfn, iteratedDeriv_fun_add (cd_exp k) (cd_lin k),
          iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul, hlink, Pi.zero_apply,
          add_zero]
        ring
      rw [dubrovinInvariant_def, hdk 2 le_rfl, hdk 3 (by decide), hdk 4 (by decide)]
      have hexp : Real.exp (κ * r) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hA.ne', hκ, hexp]

/-- **Affine Toda characterization around a critical point**: on a convex open set `U` containing
a critical point `a`, a `C⁴` potential with `f'' > 0` and `f''' ≠ 0` satisfies `k_4(r) = 1`
identically on `U` if and only if `f` agrees on `U` with an affine transform of
`todaPotential lam`. -/
theorem dubrovinInvariant_eq_one_iff_affine_toda {U : Set ℝ} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f U)
    (hf2 : ∀ r ∈ U, 0 < iteratedDeriv 2 f r) (hf3 : ∀ r ∈ U, iteratedDeriv 3 f r ≠ 0)
    {a : ℝ} (ha : a ∈ U) (hfa : deriv f a = 0) {lam : ℝ} (hlam : lam ≠ 0) :
    (∀ r ∈ U, dubrovinInvariant f r = 1) ↔
      ∃ g : AffinePotentialTransform, Set.EqOn f (g • todaPotential lam) U := by
  constructor
  · intro hk4
    rcases (dubrovinInvariant_eq_one_iff_exp_add_affine hU_open hU_conv hf hf2 hf3).mp hk4 with
      rfl | ⟨A, hA, κ, hκ, c₁, c₀, hfeq⟩
    · exact False.elim ha
    · have hev : f =ᶠ[𝓝 a] fun r ↦ A * Real.exp (κ * r) + c₁ * r + c₀ :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds ha, fun r hr ↦ hfeq r hr⟩
      have hd_a : HasDerivAt (fun r ↦ A * Real.exp (κ * r) + c₁ * r + c₀)
          (A * κ * Real.exp (κ * a) + c₁) a := by
        have h1 : HasDerivAt (fun r ↦ A * Real.exp (κ * r)) (A * (Real.exp (κ * a) * κ)) a :=
          ((Real.hasDerivAt_exp (κ * a)).comp a
            (by simpa using (hasDerivAt_id a).const_mul κ)).const_mul A
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          (h1.add (by simpa using (hasDerivAt_id a).const_mul c₁)).add_const c₀
      have hc1 : c₁ = -(A * κ * Real.exp (κ * a)) := by
        have h0 : deriv (fun r ↦ A * Real.exp (κ * r) + c₁ * r + c₀) a = 0 := by
          rw [← hev.deriv_eq]; exact hfa
        rw [hd_a.deriv] at h0
        linarith
      let g : AffinePotentialTransform :=
        { scale := A * Real.exp (κ * a) * lam ^ 2
          shift := A * Real.exp (κ * a) - A * κ * a * Real.exp (κ * a) + c₀
          argScale := κ / lam
          argShift := -(κ / lam) * a
          scale_pos := mul_pos (mul_pos hA (Real.exp_pos _)) (sq_pos_of_ne_zero hlam)
          argScale_ne_zero := div_ne_zero hκ hlam }
      refine ⟨g, fun r hr ↦ ?_⟩
      rw [hfeq r hr, affinePotentialTransform_smul_apply]
      simp only [g, todaPotential_def]
      have harg : lam * (κ / lam * r + -(κ / lam) * a) = κ * (r - a) := by
        field_simp [hlam]
        ring
      rw [harg, hc1]
      have hexp_eq : Real.exp (κ * a) * Real.exp (κ * (r - a)) = Real.exp (κ * r) := by
        rw [← Real.exp_add]
        congr 1
        ring
      field_simp [hlam]
      calc
        A * (Real.exp (κ * r) + -(κ * r * Real.exp (κ * a))) + c₀
            = A * (Real.exp (κ * a) * Real.exp (κ * (r - a))) -
              A * κ * Real.exp (κ * a) * r + c₀ := by
              rw [hexp_eq]; ring
        _ = A * Real.exp (κ * a) * (Real.exp (κ * (r - a)) - κ * (r - a) - 1) +
              (A * Real.exp (κ * a) * (1 - κ * a) + c₀) := by ring
  · rintro ⟨g, hfg⟩ r hr
    have hev : f =ᶠ[𝓝 r] (g • todaPotential lam) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds hr, fun t ht ↦ hfg ht⟩
    have h2 : iteratedDeriv 2 f r = iteratedDeriv 2 (g • todaPotential lam) r :=
      hev.iteratedDeriv_eq 2
    have h3 : iteratedDeriv 3 f r = iteratedDeriv 3 (g • todaPotential lam) r :=
      hev.iteratedDeriv_eq 3
    have h4 : iteratedDeriv 4 f r = iteratedDeriv 4 (g • todaPotential lam) r :=
      hev.iteratedDeriv_eq 4
    rw [dubrovinInvariant_def, h2, h3, h4, ← dubrovinInvariant_def, dubrovinInvariant_smul]
    exact dubrovinInvariant_todaPotential hlam (g.argScale * r + g.argShift)

/-- **Normalized Toda uniqueness**: if `0 ∈ U`, `f` is in $\lambda$-normal form at `0`, and
`k_4(r) = 1` identically on `U`, then `f` equals `todaPotential lam` on `U`. -/
theorem eqOn_todaPotential_of_dubrovinInvariant {U : Set ℝ} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) (h0 : (0 : ℝ) ∈ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f U)
    (hf2 : ∀ r ∈ U, 0 < iteratedDeriv 2 f r) (hf3 : ∀ r ∈ U, iteratedDeriv 3 f r ≠ 0)
    {lam : ℝ} (hlam : lam ≠ 0) (hnorm : IsLambdaNormalForm f lam)
    (hk4 : ∀ r ∈ U, dubrovinInvariant f r = 1) :
    Set.EqOn f (todaPotential lam) U := by
  obtain ⟨g, hg⟩ := (dubrovinInvariant_eq_one_iff_affine_toda hU_open hU_conv hf hf2 hf3
    h0 hnorm.deriv_zero hlam).mp hk4
  have hev : f =ᶠ[𝓝 (0 : ℝ)] (g • todaPotential lam) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds h0, fun r hr ↦ hg hr⟩
  have hg_norm : IsLambdaNormalForm (g • todaPotential lam) lam :=
    ⟨by rw [← hev.eq_of_nhds, hnorm.apply_zero],
      by rw [← hev.deriv_eq, hnorm.deriv_zero],
      by rw [← hev.iteratedDeriv_eq 2, hnorm.iteratedDeriv_two_zero],
      by rw [← hev.iteratedDeriv_eq 3, hnorm.iteratedDeriv_three_zero]⟩
  have h2_eq : g.scale * g.argScale ^ 2 * Real.exp (lam * g.argShift) = 1 := by
    have h := hg_norm.iteratedDeriv_two_zero
    rw [iteratedDeriv_smul_affinePotentialTransform (by decide), mul_zero, zero_add,
      iteratedDeriv_todaPotential hlam (j := 2) le_rfl] at h
    simpa using h
  have h3_eq : g.scale * g.argScale ^ 3 * (lam * Real.exp (lam * g.argShift)) = lam := by
    have h := hg_norm.iteratedDeriv_three_zero
    rw [iteratedDeriv_smul_affinePotentialTransform (by decide), mul_zero, zero_add,
      iteratedDeriv_todaPotential hlam (j := 3) (by decide)] at h
    simpa using h
  have h1_eq : g.scale * g.argScale * ((Real.exp (lam * g.argShift) - 1) / lam) = 0 := by
    have h := hg_norm.deriv_zero
    rw [deriv_smul_affinePotentialTransform, mul_zero, zero_add, deriv_todaPotential hlam] at h
    exact h
  have h0_eq : g.scale * todaPotential lam g.argShift + g.shift = 0 := by
    have h := hg_norm.apply_zero
    rwa [affinePotentialTransform_smul_apply, mul_zero, zero_add] at h
  have hD : g.argShift = 0 := by
    have hmul : g.scale * g.argScale ≠ 0 := mul_ne_zero g.scale_pos.ne' g.argScale_ne_zero
    rw [mul_eq_zero, div_eq_zero_iff] at h1_eq
    rcases h1_eq with hzero | hnum | hden
    · exact absurd hzero hmul
    · have hexp : Real.exp (lam * g.argShift) = 1 := sub_eq_zero.mp hnum
      have harg : lam * g.argShift = 0 := Real.exp_injective (by simpa [Real.exp_zero] using hexp)
      exact (mul_eq_zero.mp harg).resolve_left hlam
    · exact absurd hden hlam
  rw [hD, mul_zero, Real.exp_zero, mul_one] at h2_eq h3_eq
  rw [hD, todaPotential_zero, mul_zero, zero_add] at h0_eq
  have hC : g.argScale = 1 := by
    have hmul : (g.scale * g.argScale ^ 2) * (g.argScale * lam) =
        g.scale * g.argScale ^ 3 * lam := by ring
    rw [h2_eq, one_mul, h3_eq] at hmul
    exact mul_right_cancel₀ hlam (by simpa using hmul)
  have hA : g.scale = 1 := by simpa [hC] using h2_eq
  have hg_one : g = 1 := by ext <;> simp [hA, h0_eq, hC, hD]
  intro r hr
  simpa [hg_one] using hg hr

end TodaAndDubrovin

/-! ### 5. FPU Pair Potential Contact and Section 1 / 3A Coefficient Identities -/

section FPUComparison

/-- FPU polynomial potential
`\phi(\xi) = \xi^2/2 + \alpha \xi^3/3 + \beta \xi^4/4 + \gamma \xi^5/5`. -/
noncomputable def fpuQuarticPotential (α β γ ξ : ℝ) : ℝ :=
  ξ ^ 2 / 2 + α * ξ ^ 3 / 3 + β * ξ ^ 4 / 4 + γ * ξ ^ 5 / 5

theorem fpuQuarticPotential_def (α β γ ξ : ℝ) :
    fpuQuarticPotential α β γ ξ =
      ξ ^ 2 / 2 + α * ξ ^ 3 / 3 + β * ξ ^ 4 / 4 + γ * ξ ^ 5 / 5 := by rfl

/-- Matching Toda quartic coefficient `\beta_T = \frac{2}{3}\alpha^2`. -/
noncomputable def fpuTodaBeta (α : ℝ) : ℝ := 2 / 3 * α ^ 2

theorem fpuTodaBeta_def (α : ℝ) : fpuTodaBeta α = 2 / 3 * α ^ 2 := by rfl

/-- Matching Toda quintic coefficient `\gamma_T = \frac{1}{3}\alpha^3`. -/
noncomputable def fpuTodaGamma (α : ℝ) : ℝ := α ^ 3 / 3

theorem fpuTodaGamma_def (α : ℝ) : fpuTodaGamma α = α ^ 3 / 3 := by rfl

/-- `fpuTodaBeta α` equals `(2 * α) ^ 2 / 6`. -/
theorem fpuTodaBeta_eq_sq_div_six (α : ℝ) : fpuTodaBeta α = (2 * α) ^ 2 / 6 := by
  rw [fpuTodaBeta_def]; ring

/-- `fpuQuarticPotential α β γ` is real-analytic everywhere. -/
theorem analyticAt_fpuQuarticPotential (α β γ ξ : ℝ) :
    AnalyticAt ℝ (fpuQuarticPotential α β γ) ξ := by unfold fpuQuarticPotential; fun_prop

/-- `fpuQuarticPotential α β γ` is `C^∞` everywhere. -/
theorem contDiff_fpuQuarticPotential (α β γ : ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (fpuQuarticPotential α β γ) := by unfold fpuQuarticPotential; fun_prop

private lemma iteratedDeriv_fpuQuarticPotential_zero (α β γ : ℝ) :
    iteratedDeriv 0 (fpuQuarticPotential α β γ) 0 = 0 ∧
    iteratedDeriv 1 (fpuQuarticPotential α β γ) 0 = 0 ∧
    iteratedDeriv 2 (fpuQuarticPotential α β γ) 0 = 1 ∧
    iteratedDeriv 3 (fpuQuarticPotential α β γ) 0 = 2 * α ∧
    iteratedDeriv 4 (fpuQuarticPotential α β γ) 0 = 6 * β ∧
    iteratedDeriv 5 (fpuQuarticPotential α β γ) 0 = 24 * γ := by
  have hterm (k : ℕ) (c : ℝ) (m : ℕ) :
      iteratedDeriv k (fun t : ℝ ↦ c * t ^ m) 0 =
        c * (if k = m then (m.factorial : ℝ) else 0) := by
    rw [iteratedDeriv_const_mul_field]
    simpa using congrArg (c * ·) (iteratedDeriv_fun_pow_zero (𝕜 := ℝ) (n := k) (m := m))
  have hsplit : fpuQuarticPotential α β γ =
      fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 + (α / 3) * t ^ 3 + (β / 4) * t ^ 4 + (γ / 5) * t ^ 5 := by
    ext t; simp [fpuQuarticPotential]; ring
  have hderiv (k : ℕ) : iteratedDeriv k (fpuQuarticPotential α β γ) 0 =
      (1 / 2 : ℝ) * (if k = 2 then (Nat.factorial 2 : ℝ) else 0) +
      (α / 3) * (if k = 3 then (Nat.factorial 3 : ℝ) else 0) +
      (β / 4) * (if k = 4 then (Nat.factorial 4 : ℝ) else 0) +
      (γ / 5) * (if k = 5 then (Nat.factorial 5 : ℝ) else 0) := by
    rw [hsplit]
    have cd2 : ContDiffAt ℝ k (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) 0 := by fun_prop
    have cd3 : ContDiffAt ℝ k (fun t : ℝ ↦ (α / 3) * t ^ 3) 0 := by fun_prop
    have cd4 : ContDiffAt ℝ k (fun t : ℝ ↦ (β / 4) * t ^ 4) 0 := by fun_prop
    have cd5 : ContDiffAt ℝ k (fun t : ℝ ↦ (γ / 5) * t ^ 5) 0 := by fun_prop
    rw [iteratedDeriv_fun_add ((cd2.add cd3).add cd4) cd5,
      iteratedDeriv_fun_add (cd2.add cd3) cd4,
      iteratedDeriv_fun_add cd2 cd3,
      hterm k (1 / 2) 2, hterm k (α / 3) 3, hterm k (β / 4) 4, hterm k (γ / 5) 5]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hderiv] <;> ring

/-- `fpuQuarticPotential α β γ` has a generic minimum at `0` whenever `α ≠ 0`. -/
theorem isGenericMinimumAt_fpuQuarticPotential {α : ℝ} (hα : α ≠ 0) (β γ : ℝ) :
    IsGenericMinimumAt (fpuQuarticPotential α β γ) 0 := by
  have hd := iteratedDeriv_fpuQuarticPotential_zero α β γ
  refine
    { analyticAt := analyticAt_fpuQuarticPotential α β γ 0
      deriv_eq_zero := by simpa [iteratedDeriv_one] using hd.2.1
      iteratedDeriv_two_pos := by rw [hd.2.2.1]; exact zero_lt_one
      iteratedDeriv_three_ne_zero := by
        rw [hd.2.2.2.1]
        exact mul_ne_zero two_ne_zero hα }

/-- `todaPotential (2 * α)` has order-3 contact with `fpuQuarticPotential α β γ` at `ξ = 0`. -/
theorem iteratedDeriv_fpuQuarticPotential_sub_toda {α : ℝ} (hα : α ≠ 0) (β γ : ℝ)
    {k : ℕ} (hk : k ≤ 3) :
    iteratedDeriv k (fun ξ ↦ fpuQuarticPotential α β γ ξ - todaPotential (2 * α) ξ) 0 = 0 := by
  have cd1 : ContDiffAt ℝ k (fpuQuarticPotential α β γ) 0 :=
    (contDiff_fpuQuarticPotential α β γ k).contDiffAt
  have cd2 : ContDiffAt ℝ k (todaPotential (2 * α)) 0 :=
    (contDiff_todaPotential (2 * α) k).contDiffAt
  rw [iteratedDeriv_fun_sub cd1 cd2]
  have hd := iteratedDeriv_fpuQuarticPotential_zero α β γ
  have htoda := isLambdaNormalForm_todaPotential (mul_ne_zero two_ne_zero hα)
  interval_cases k
  · simp [hd.1, htoda.apply_zero]
  · simp [iteratedDeriv_one, hd.2.1, htoda.deriv_zero]
  · simp [hd.2.2.1, htoda.iteratedDeriv_two_zero]
  · simp [hd.2.2.2.1, htoda.iteratedDeriv_three_zero]

/-- Sharp remainder estimate for `fpuQuarticPotential α β γ - todaPotential (2 * α)`:
the remainder after subtracting `(β - β_T)/4 * ξ^4 + (γ - γ_T)/5 * ξ^5` is `O(ξ^6)` near `0`. -/
theorem fpuQuarticPotential_sub_toda_isBigO {α : ℝ} (hα : α ≠ 0) (β γ : ℝ) :
    (fun ξ ↦ fpuQuarticPotential α β γ ξ - todaPotential (2 * α) ξ -
      ((β - fpuTodaBeta α) / 4 * ξ ^ 4 + (γ - fpuTodaGamma α) / 5 * ξ ^ 5))
      =O[𝓝 (0 : ℝ)] (fun ξ ↦ ξ ^ 6) := by
  let R : ℝ → ℝ := fun ξ ↦
    fpuQuarticPotential α β γ ξ - todaPotential (2 * α) ξ -
      ((β - fpuTodaBeta α) / 4 * ξ ^ 4 + (γ - fpuTodaGamma α) / 5 * ξ ^ 5)
  have hR_cd : ContDiff ℝ 6 R := by
    have cd1 := contDiff_fpuQuarticPotential α β γ 6
    have cd2 := contDiff_todaPotential (2 * α) 6
    have cd3 : ContDiff ℝ 6 (fun ξ ↦ (β - fpuTodaBeta α) / 4 * ξ ^ 4 +
        (γ - fpuTodaGamma α) / 5 * ξ ^ 5) := by fun_prop
    exact (cd1.sub cd2).sub cd3
  have hlam : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα
  have hpoly_der (k : ℕ) :
      iteratedDeriv k (fun ξ : ℝ ↦
        (β - fpuTodaBeta α) / 4 * ξ ^ 4 + (γ - fpuTodaGamma α) / 5 * ξ ^ 5) 0 =
        (β - fpuTodaBeta α) / 4 * (if k = 4 then (Nat.factorial 4 : ℝ) else 0) +
        (γ - fpuTodaGamma α) / 5 * (if k = 5 then (Nat.factorial 5 : ℝ) else 0) := by
    have c4 : ContDiffAt ℝ k (fun ξ : ℝ ↦ (β - fpuTodaBeta α) / 4 * ξ ^ 4) 0 := by fun_prop
    have c5 : ContDiffAt ℝ k (fun ξ : ℝ ↦ (γ - fpuTodaGamma α) / 5 * ξ ^ 5) 0 := by fun_prop
    rw [iteratedDeriv_fun_add c4 c5, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero]
    simp
  have hR_zero : ∀ k ≤ 5, iteratedDeriv k R 0 = 0 := by
    intro k hk
    have cd12 : ContDiffAt ℝ k (fun ξ ↦ fpuQuarticPotential α β γ ξ - todaPotential (2 * α) ξ) 0 :=
      ((contDiff_fpuQuarticPotential α β γ k).sub (contDiff_todaPotential (2 * α) k)).contDiffAt
    have cd3 : ContDiffAt ℝ k (fun ξ ↦ (β - fpuTodaBeta α) / 4 * ξ ^ 4 +
        (γ - fpuTodaGamma α) / 5 * ξ ^ 5) 0 := by fun_prop
    have hsub : iteratedDeriv k R 0 =
        iteratedDeriv k (fun ξ ↦ fpuQuarticPotential α β γ ξ - todaPotential (2 * α) ξ) 0 -
        iteratedDeriv k (fun ξ ↦ (β - fpuTodaBeta α) / 4 * ξ ^ 4 +
          (γ - fpuTodaGamma α) / 5 * ξ ^ 5) 0 :=
      iteratedDeriv_fun_sub cd12 cd3
    rw [hsub]
    rcases le_or_gt k 3 with hk3 | hk4
    · rw [iteratedDeriv_fpuQuarticPotential_sub_toda hα β γ hk3, hpoly_der k]
      interval_cases k <;> simp
    · have hk45 : k = 4 ∨ k = 5 := by omega
      have cd_fpu : ContDiffAt ℝ k (fpuQuarticPotential α β γ) 0 :=
        (contDiff_fpuQuarticPotential α β γ k).contDiffAt
      have cd_toda : ContDiffAt ℝ k (todaPotential (2 * α)) 0 :=
        (contDiff_todaPotential (2 * α) k).contDiffAt
      rw [iteratedDeriv_fun_sub cd_fpu cd_toda, hpoly_der k]
      have hd := iteratedDeriv_fpuQuarticPotential_zero α β γ
      rcases hk45 with rfl | rfl
      · rw [hd.2.2.2.2.1, iteratedDeriv_todaPotential hlam (j := 4) (by decide) 0, mul_zero,
          Real.exp_zero, mul_one, fpuTodaBeta_def]
        norm_num
        ring
      · rw [hd.2.2.2.2.2, iteratedDeriv_todaPotential hlam (j := 5) (by decide) 0, mul_zero,
          Real.exp_zero, mul_one, fpuTodaGamma_def]
        norm_num
        ring
  have hlo := taylor_isLittleO_univ (n := 6) hR_cd (x₀ := 0)
  have htaylor0 : (fun ξ : ℝ ↦ taylorWithinEval R 6 Set.univ 0 ξ) =
      fun ξ ↦ ((Nat.factorial 6 : ℝ)⁻¹ * ξ ^ 6) * iteratedDeriv 6 R 0 := by
    ext ξ
    rw [taylor_within_apply, Finset.sum_range_succ]
    have hsum5 : ∑ k ∈ Finset.range 6,
        ((k.factorial : ℝ)⁻¹ * (ξ - 0) ^ k) • iteratedDerivWithin k R Set.univ 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk5 : k ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [iteratedDerivWithin_univ, hR_zero k hk5]
    rw [hsum5, zero_add]
    simp [iteratedDerivWithin_univ, smul_eq_mul]
  have hlo_sub : (fun ξ : ℝ ↦ R ξ - ((Nat.factorial 6 : ℝ)⁻¹ * ξ ^ 6) * iteratedDeriv 6 R 0)
      =o[𝓝 (0 : ℝ)] (fun ξ ↦ ξ ^ 6) := by
    refine hlo.congr' (EventuallyEq.of_eq ?_) (EventuallyEq.of_eq ?_)
    · ext ξ; rw [congrFun htaylor0 ξ]
    · ext ξ; simp only [sub_zero]
  have hbig_tail : (fun ξ : ℝ ↦ ((Nat.factorial 6 : ℝ)⁻¹ * ξ ^ 6) * iteratedDeriv 6 R 0)
      =O[𝓝 (0 : ℝ)] (fun ξ ↦ ξ ^ 6) := by
    have hfun : (fun ξ : ℝ ↦ ((Nat.factorial 6 : ℝ)⁻¹ * ξ ^ 6) * iteratedDeriv 6 R 0) =
        fun ξ ↦ ((Nat.factorial 6 : ℝ)⁻¹ * iteratedDeriv 6 R 0) * ξ ^ 6 := by
      ext ξ; ring
    rw [hfun]
    exact (Asymptotics.isBigO_refl (fun ξ : ℝ ↦ ξ ^ 6) (𝓝 0)).const_mul_left _
  simpa [sub_add_cancel] using hlo_sub.isBigO.add hbig_tail

/-- Compiling witness showing that omitting the `1/4` factor on `(\beta - \beta_T) \xi^4`
leaves a non-vanishing 4th derivative `12` at `0` when `α = -1, β = 0, γ = 0`. -/
theorem fpu_quartic_contact_omitted_fourth_counterexample :
    iteratedDeriv 4
      (fun ξ ↦ fpuQuarticPotential (-1) 0 0 ξ - todaPotential (-2) ξ -
        (0 - fpuTodaBeta (-1)) * ξ ^ 4) 0 = 12 := by
  have cd1 : ContDiffAt ℝ 4 (fpuQuarticPotential (-1) 0 0) 0 :=
    (contDiff_fpuQuarticPotential (-1) 0 0 4).contDiffAt
  have cd2 : ContDiffAt ℝ 4 (todaPotential (-2)) 0 :=
    (contDiff_todaPotential (-2) 4).contDiffAt
  have cd12 : ContDiffAt ℝ 4 (fun ξ ↦ fpuQuarticPotential (-1) 0 0 ξ - todaPotential (-2) ξ) 0 :=
    cd1.sub cd2
  have cd3 : ContDiffAt ℝ 4 (fun ξ : ℝ ↦ (0 - fpuTodaBeta (-1)) * ξ ^ 4) 0 := by fun_prop
  rw [iteratedDeriv_fun_sub cd12 cd3, iteratedDeriv_fun_sub cd1 cd2,
    iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  have hd := iteratedDeriv_fpuQuarticPotential_zero (-1) 0 0
  rw [hd.2.2.2.2.1, iteratedDeriv_todaPotential (j := 4) (by norm_num) (by decide) 0,
    fpuTodaBeta_def]
  norm_num

/-- Exact formula for `\Delta_4 = k_4 - 1` of the FPU potential (`α ≠ 0`). -/
theorem potentialInvariantCoeff_fpuQuarticPotential_four_sub_one {α : ℝ} (hα : α ≠ 0)
    (β γ : ℝ) :
    potentialInvariantCoeff (fpuQuarticPotential α β γ) 0 4 - 1 = β / fpuTodaBeta α - 1 ∧
      potentialInvariantCoeff (fpuQuarticPotential α β γ) 0 4 - 1 = 3 * β / (2 * α ^ 2) - 1 := by
  have hd := iteratedDeriv_fpuQuarticPotential_zero α β γ
  rw [potentialInvariantCoeff_eq_pow (by decide), hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1,
    fpuTodaBeta_def]
  have hk : (1 : ℝ) ^ (4 - 3) / (2 * α) ^ (4 - 2) * (6 * β) = 3 * β / (2 * α ^ 2) := by
    field_simp [hα]; ring
  rw [hk]
  exact ⟨by field_simp [hα], rfl⟩

/-- Exact formula for `\Delta_5 = k_5 - 1` of the FPU potential (`α ≠ 0`). -/
theorem potentialInvariantCoeff_fpuQuarticPotential_five_sub_one {α : ℝ} (hα : α ≠ 0)
    (β γ : ℝ) :
    potentialInvariantCoeff (fpuQuarticPotential α β γ) 0 5 - 1 = γ / fpuTodaGamma α - 1 ∧
      potentialInvariantCoeff (fpuQuarticPotential α β γ) 0 5 - 1 = 3 * γ / α ^ 3 - 1 := by
  have hd := iteratedDeriv_fpuQuarticPotential_zero α β γ
  rw [potentialInvariantCoeff_eq_pow (by decide), hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.2,
    fpuTodaGamma_def]
  have hk : (1 : ℝ) ^ (5 - 3) / (2 * α) ^ (5 - 2) * (24 * γ) = 3 * γ / α ^ 3 := by
    field_simp [hα]; ring
  rw [hk]
  exact ⟨by field_simp [hα], rfl⟩

/-- Compiling witness showing that the original FPU potential (`α = -1, β = 0, γ = 0`) satisfies
`IsGenericMinimumAt` at `0` and has `\Delta_4 = k_4 - 1 = -1` (rather than `-2/3`). -/
theorem fpu_original_beta_zero_delta_four_witness :
    IsGenericMinimumAt (fpuQuarticPotential (-1) 0 0) 0 ∧
      potentialInvariantCoeff (fpuQuarticPotential (-1) 0 0) 0 4 - 1 = -1 :=
  ⟨isGenericMinimumAt_fpuQuarticPotential (by norm_num) 0 0,
    by simpa using (potentialInvariantCoeff_fpuQuarticPotential_four_sub_one
      (α := -1) (by norm_num) 0 0).2⟩

end FPUComparison

end Papers.arxiv_2307_00596
