module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Dahlenburg, G. Pagnini, "Sturm-Liouville
   systems for the survival probability in first-passage time problems", arXiv:2311.12240 (v1),
   https://arxiv.org/abs/2311.12240v1, DOI: https://doi.org/10.1098/rspa.2023.0485. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12240.SparreAndersen
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Associated Sturm--Liouville System for the Wiener--Hopf Survival Equation

Formalization of Section 2 of Dahlenburg & Pagnini
(`arXiv:2311.12240v1`):
- Symmetric jump kernels `k(z, \xi) = \kappa(|z - \xi|)` and their diagonal derivative jump
  discontinuity `k'_z(\xi^+, \xi) - k'_z(\xi^-, \xi) = -1/p(\xi)`
  (`\eqref{kdev}`–`\eqref{discontinuity}`).
- The Sturm--Liouville differential operator `\mathcal{L}[f](z) = (p(z) f'(z))' + q(z) f(z)` and
  potential elimination (`\eqref{Lk}`–`\eqref{SL}`).
- Green's identity across the diagonal jump at `z = \xi` (`\eqref{I}`–`\eqref{I2}`) and the
  equivalence between the Wiener--Hopf integral equation (`\eqref{WH}`) and the Lagrange
  boundary condition (`\eqref{BC}`).

## Main declarations

- `Papers.arxiv_2311_12240.symmKernel`: symmetric difference kernel
  `(z, \xi) \mapsto \kappa(|z - \xi|)`.
- `Papers.arxiv_2311_12240.hasDerivAt_symmKernel_of_gt` and
  `Papers.arxiv_2311_12240.hasDerivAt_symmKernel_of_lt`: off-diagonal derivative formula
  (`\eqref{kdev}`).
- `Papers.arxiv_2311_12240.HasKernelDerivJump`: derivative jump discontinuity condition
  `k'_z(\xi^+, \xi) - k'_z(\xi^-, \xi) = -1/p(\xi)` (`\eqref{discontinuity}`).
- `Papers.arxiv_2311_12240.sturmLiouvilleOp`: Sturm--Liouville operator `\mathcal{L}[f]`.
- `Papers.arxiv_2311_12240.lagrangeBoundaryForm`: Lagrange/Wronskian boundary expression
  `p(z)(k(z,\xi)\phi'(z) - \phi(z)k'_z(z,\xi))`.
- `Papers.arxiv_2311_12240.sturmLiouville_elim_potential`: elimination of `q(z)` (`\eqref{SL}`).
- `Papers.arxiv_2311_12240.integral_kernel_mul_sturmLiouvilleOp_eq`: Green's identity across the
  jump at `z = \xi` (`\eqref{I}`–`\eqref{I2}`).
- `Papers.arxiv_2311_12240.wienerHopf_iff_boundaryCond`: equivalence between `\eqref{WH}` and
  `\eqref{BC}`.

## Source correspondence

`manuscript.tex`:
- `\eqref{kdev}`: `symmKernel`, `hasDerivAt_symmKernel_of_gt`, `hasDerivAt_symmKernel_of_lt`.
- `\eqref{discontinuity}`: `HasKernelDerivJump`, `symmKernel_hasKernelDerivJump`.
- `\eqref{Lk}`, `\eqref{Lphi}`, `\eqref{SL}`: `sturmLiouvilleOp`,
  `sturmLiouville_elim_potential`.
- `\eqref{I}`, `\eqref{I0}`, `\eqref{IRHS}`, `\eqref{I02}`, `\eqref{I2}`, `\eqref{BC}`:
  `lagrangeBoundaryForm`, `integral_kernel_mul_sturmLiouvilleOp_eq`,
  `wienerHopf_iff_boundaryCond`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2311_12240

section Definitions

/-- Symmetric difference kernel `k(z, \xi) = \kappa(|z - \xi|)` (`\eqref{kdev}`). -/
def symmKernel (κ : ℝ → ℝ) (z ξ : ℝ) : ℝ :=
  κ |z - ξ|

/-- Definitional expansion of `symmKernel`. -/
theorem symmKernel_def (κ : ℝ → ℝ) (z ξ : ℝ) :
    symmKernel κ z ξ = κ |z - ξ| :=
  rfl

@[simp, grind =]
theorem symmKernel_self (κ : ℝ → ℝ) (ξ : ℝ) :
    symmKernel κ ξ ξ = κ 0 := by
  simp [symmKernel]

theorem symmKernel_comm (κ : ℝ → ℝ) (z ξ : ℝ) :
    symmKernel κ z ξ = symmKernel κ ξ z := by
  simp [symmKernel, abs_sub_comm]

/-- Sturm--Liouville differential operator `\mathcal{L}[f](z) = (p(z) f'(z))' + q(z) f(z)`
(`\eqref{Lk}`–`\eqref{Lphi}`). -/
noncomputable def sturmLiouvilleOp (p q f : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv (fun x ↦ p x * deriv f x) z + q z * f z

/-- Definitional expansion of `sturmLiouvilleOp`. -/
theorem sturmLiouvilleOp_def (p q f : ℝ → ℝ) (z : ℝ) :
    sturmLiouvilleOp p q f z = deriv (fun x ↦ p x * deriv f x) z + q z * f z :=
  rfl

/-- Lagrange/Wronskian boundary form `p(z)(k(z,\xi)\phi'(z) - \phi(z)k'_z(z,\xi))` appearing in
`\eqref{BC}`. -/
def lagrangeBoundaryForm (p k_ξ k'_ξ ϕ ϕ' : ℝ → ℝ) (z : ℝ) : ℝ :=
  p z * (k_ξ z * ϕ' z - ϕ z * k'_ξ z)

/-- Definitional expansion of `lagrangeBoundaryForm`. -/
theorem lagrangeBoundaryForm_def (p k_ξ k'_ξ ϕ ϕ' : ℝ → ℝ) (z : ℝ) :
    lagrangeBoundaryForm p k_ξ k'_ξ ϕ ϕ' z = p z * (k_ξ z * ϕ' z - ϕ z * k'_ξ z) :=
  rfl

/-- Diagonal derivative jump discontinuity condition (`\eqref{discontinuity}`) for a kernel
`k(z, \xi)` on `[0, \infty)` at `\xi > 0`: `k(\cdot, \xi)` is continuous on `[0, \infty)`,
differentiable on `(0, \xi) \cup (\xi, \infty)` with derivative `k'_ξ`, and the one-sided limits
`k'_z(\xi^+, \xi)` and `k'_z(\xi^-, \xi)` satisfy `k'_z(\xi^+, \xi) - k'_z(\xi^-, \xi) = -1/p(\xi)`.
-/
structure HasKernelDerivJump (k : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (ξ : ℝ) where
  /-- Pointwise derivative `k'_z(\cdot, \xi)` away from `z = \xi`. -/
  k'_ξ : ℝ → ℝ
  /-- Right-hand limit `k'_z(\xi^+, \xi)`. -/
  k'_right : ℝ
  /-- Left-hand limit `k'_z(\xi^-, \xi)`. -/
  k'_left : ℝ
  /-- Continuity of `z \mapsto k(z, \xi)` on `[0, \infty)`. -/
  cont_k : ContinuousOn (fun z ↦ k z ξ) (Ici 0)
  /-- Continuity of `k'_z(\cdot, \xi)` on `[0, \infty) \setminus \{\xi\}`. -/
  cont_k' : ContinuousOn k'_ξ (Ici 0 \ {ξ})
  /-- Off-diagonal differentiability of `z \mapsto k(z, \xi)`. -/
  hasDeriv_k : ∀ z ∈ Ioi (0 : ℝ), z ≠ ξ → HasDerivAt (fun x ↦ k x ξ) (k'_ξ z) z
  /-- Right-hand limit of `k'_z(\cdot, \xi)` at `\xi`. -/
  tendsto_right : Tendsto k'_ξ (𝓝[>] ξ) (𝓝 k'_right)
  /-- Left-hand limit of `k'_z(\cdot, \xi)` at `\xi`. -/
  tendsto_left : Tendsto k'_ξ (𝓝[<] ξ) (𝓝 k'_left)
  /-- Non-vanishing of `p(\xi)`. -/
  p_ne_zero : p ξ ≠ 0
  /-- Jump relation `k'_z(\xi^+, \xi) - k'_z(\xi^-, \xi) = -1/p(\xi)` (`\eqref{discontinuity}`). -/
  jump_eq : k'_right - k'_left = -(p ξ)⁻¹

end Definitions

/-! ### 1. Off-diagonal derivative and jump discontinuity of symmetric kernels -/

section SymmetricKernel

/-- Off-diagonal derivative formula (`\eqref{kdev}`) for `z > \xi`:
`\frac{\partial}{\partial z} \kappa(|z - \xi|) = \kappa'(z - \xi)`. -/
theorem hasDerivAt_symmKernel_of_gt {κ : ℝ → ℝ} {z ξ d : ℝ} (hz : ξ < z)
    (hκ : HasDerivAt κ d (z - ξ)) :
    HasDerivAt (fun x ↦ symmKernel κ x ξ) d z := by
  have hsub : HasDerivAt (fun x : ℝ ↦ x - ξ) 1 z := (hasDerivAt_id' z).sub_const ξ
  have hcomp : HasDerivAt (fun x : ℝ ↦ κ (x - ξ)) (d * 1) z := hκ.comp z hsub
  rw [mul_one] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hz] with x hx
  simp [symmKernel, abs_of_pos (sub_pos.mpr hx)]

/-- Off-diagonal derivative formula (`\eqref{kdev}`) for `z < \xi`:
`\frac{\partial}{\partial z} \kappa(|z - \xi|) = -\kappa'(\xi - z)`. -/
theorem hasDerivAt_symmKernel_of_lt {κ : ℝ → ℝ} {z ξ d : ℝ} (hz : z < ξ)
    (hκ : HasDerivAt κ d (ξ - z)) :
    HasDerivAt (fun x ↦ symmKernel κ x ξ) (-d) z := by
  have hsub : HasDerivAt (fun x : ℝ ↦ ξ - x) (-1) z := by
    simpa only [zero_sub] using (hasDerivAt_id' z).const_sub ξ
  have hcomp : HasDerivAt (fun x : ℝ ↦ κ (ξ - x)) (d * (-1)) z := hκ.comp z hsub
  rw [mul_neg_one] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [eventually_lt_nhds hz] with x hx
  simp [symmKernel, abs_sub_comm, abs_of_pos (sub_pos.mpr hx)]

/-- Unified sign-derivative formula (`\eqref{kdev}`) for `z \ne \xi`:
`\frac{\partial}{\partial z} \kappa(|z - \xi|) = \mathrm{sgn}(z - \xi) \, \kappa'(|z - \xi|)`.
-/
theorem hasDerivAt_symmKernel_of_ne {κ κ' : ℝ → ℝ} {z ξ : ℝ} (hne : z ≠ ξ)
    (hκ : HasDerivAt κ (κ' |z - ξ|) |z - ξ|) :
    HasDerivAt (fun x ↦ symmKernel κ x ξ) (Real.sign (z - ξ) * κ' |z - ξ|) z := by
  rcases lt_trichotomy z ξ with hlt | rfl | hgt
  · have habs : |z - ξ| = ξ - z := by rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    rw [habs] at hκ ⊢
    rw [Real.sign_of_neg (sub_neg.mpr hlt), neg_one_mul]
    exact hasDerivAt_symmKernel_of_lt hlt hκ
  · exact (hne rfl).elim
  · have habs : |z - ξ| = z - ξ := abs_of_pos (sub_pos.mpr hgt)
    rw [habs] at hκ ⊢
    rw [Real.sign_of_pos (sub_pos.mpr hgt), one_mul]
    exact hasDerivAt_symmKernel_of_gt hgt hκ

/-- A symmetric kernel `k(z, \xi) = \kappa(|z - \xi|)` with continuous `\kappa` on `[0, \infty)`,
continuous `\kappa'` on `(0, \infty)`, and right-derivative `\kappa'(0^+) \ne 0` satisfies
`HasKernelDerivJump` with constant Sturm--Liouville coefficient `p(\xi) = -(2 \kappa'(0^+))⁻¹`
(`\eqref{discontinuity}`). -/
noncomputable def symmKernel_hasKernelDerivJump {κ κ' : ℝ → ℝ} {κ'₀ : ℝ}
    (hκ_cont : ContinuousOn κ (Ici 0))
    (hκ'_cont : ContinuousOn κ' (Ioi 0))
    (hκ_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt κ (κ' r) r)
    (hκ'_lim : Tendsto κ' (𝓝[>] 0) (𝓝 κ'₀))
    (hκ'₀ : κ'₀ ≠ 0) (ξ : ℝ) :
    HasKernelDerivJump (symmKernel κ) (fun _ ↦ -(2 * κ'₀)⁻¹) ξ where
  k'_ξ z := Real.sign (z - ξ) * κ' |z - ξ|
  k'_right := κ'₀
  k'_left := -κ'₀
  cont_k := hκ_cont.comp (continuous_id.sub continuous_const).abs.continuousOn
    (fun _ _ ↦ abs_nonneg _)
  cont_k' z hz := by
    have hne : z ≠ ξ := hz.2
    have hpos : 0 < |z - ξ| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hκ'_at : ContinuousAt κ' |z - ξ| :=
      (hκ'_cont |z - ξ| hpos).continuousAt (isOpen_Ioi.mem_nhds hpos)
    have hcomp : ContinuousAt (fun x : ℝ ↦ κ' |x - ξ|) z :=
      ContinuousAt.comp (g := κ') (f := fun x : ℝ ↦ |x - ξ|) hκ'_at
        (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt
    rcases lt_trichotomy z ξ with hlt | rfl | hgt
    · have hsign : ContinuousAt (fun x : ℝ ↦ Real.sign (x - ξ)) z := by
        refine ContinuousAt.congr (continuousAt_const (y := (-1 : ℝ))) ?_
        filter_upwards [eventually_lt_nhds hlt] with x hx
        exact (Real.sign_of_neg (sub_neg.mpr hx)).symm
      exact (hsign.mul hcomp).continuousWithinAt
    · exact (hne rfl).elim
    · have hsign : ContinuousAt (fun x : ℝ ↦ Real.sign (x - ξ)) z := by
        refine ContinuousAt.congr (continuousAt_const (y := (1 : ℝ))) ?_
        filter_upwards [eventually_gt_nhds hgt] with x hx
        exact (Real.sign_of_pos (sub_pos.mpr hx)).symm
      exact (hsign.mul hcomp).continuousWithinAt
  hasDeriv_k z _ hne :=
    hasDerivAt_symmKernel_of_ne hne (hκ_deriv |z - ξ| (abs_pos.mpr (sub_ne_zero.mpr hne)))
  tendsto_right := by
    have hsub : Tendsto (fun z : ℝ ↦ z - ξ) (𝓝[>] ξ) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun z hz ↦ sub_pos.mpr hz⟩
      have h0 : Tendsto (fun z : ℝ ↦ z - ξ) (𝓝 ξ) (𝓝 (ξ - ξ)) :=
        tendsto_id.sub_const ξ
      rw [sub_self] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hcomp := hκ'_lim.comp hsub
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hpos : 0 < z - ξ := sub_pos.mpr hz
    simp [Real.sign_of_pos hpos, abs_of_pos hpos]
  tendsto_left := by
    have hsub : Tendsto (fun z : ℝ ↦ ξ - z) (𝓝[<] ξ) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun z hz ↦ sub_pos.mpr hz⟩
      have h0 : Tendsto (fun z : ℝ ↦ ξ - z) (𝓝 ξ) (𝓝 (ξ - ξ)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hcomp := hκ'_lim.neg.comp hsub
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hneg : z - ξ < 0 := sub_neg.mpr hz
    simp [Real.sign_of_neg hneg, abs_sub_comm, abs_of_pos (sub_pos.mpr hz)]
  p_ne_zero := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero hκ'₀))
  jump_eq := by
    field_simp [hκ'₀]
    ring

end SymmetricKernel

/-! ### 2. Potential elimination and Green's identity across the diagonal jump -/

section GreenEquivalence

/-- **Elimination of `q(z)` (`\eqref{SL}`)**: if `\mathcal{L}[k(\cdot,\xi)](z) = 0` (`\eqref{Lk}`),
`\mathcal{L}[\phi_{n+1}](z) = -\phi_n(z)` (`\eqref{Lphi}`), and `k(z, \xi) \ne 0`, then
`(p(z)\phi'_{n+1}(z))' = \frac{\phi_{n+1}(z)}{k(z,\xi)} (p(z)k'_z(z,\xi))' - \phi_n(z)`. -/
theorem sturmLiouville_elim_potential {p q k_ξ ϕ_next ϕ_curr : ℝ → ℝ} {z : ℝ}
    (hk_ne : k_ξ z ≠ 0)
    (hLk : sturmLiouvilleOp p q k_ξ z = 0)
    (hLϕ : sturmLiouvilleOp p q ϕ_next z = -ϕ_curr z) :
    deriv (fun x ↦ p x * deriv ϕ_next x) z =
      (ϕ_next z / k_ξ z) * deriv (fun x ↦ p x * deriv k_ξ x) z - ϕ_curr z := by
  rw [sturmLiouvilleOp_def] at hLk hLϕ
  have h1 : q z * k_ξ z = -deriv (fun x ↦ p x * deriv k_ξ x) z := by linarith
  have h2 : deriv (fun x ↦ p x * deriv ϕ_next x) z = -q z * ϕ_next z - ϕ_curr z := by linarith
  rw [h2]
  have hq : q z = -deriv (fun x ↦ p x * deriv k_ξ x) z / k_ξ z := by
    rw [eq_div_iff hk_ne]; linarith
  rw [hq]
  field_simp [hk_ne]

private lemma hasDerivAt_lagrangeBoundaryForm {p q k_ξ k'_ξ ϕ ϕ' : ℝ → ℝ} {z : ℝ}
    (hk_deriv : HasDerivAt k_ξ (k'_ξ z) z)
    (hk'_deriv : DifferentiableAt ℝ (fun x ↦ p x * k'_ξ x) z)
    (hϕ_deriv : HasDerivAt ϕ (ϕ' z) z)
    (hϕ'_deriv : DifferentiableAt ℝ (fun x ↦ p x * ϕ' x) z)
    (hLk : deriv (fun x ↦ p x * k'_ξ x) z + q z * k_ξ z = 0) :
    HasDerivAt (lagrangeBoundaryForm p k_ξ k'_ξ ϕ ϕ')
      (k_ξ z * (deriv (fun x ↦ p x * ϕ' x) z + q z * ϕ z)) z := by
  have hrewrite : lagrangeBoundaryForm p k_ξ k'_ξ ϕ ϕ' =
      fun x ↦ k_ξ x * (p x * ϕ' x) - ϕ x * (p x * k'_ξ x) := by
    ext x; simp [lagrangeBoundaryForm]; ring
  rw [hrewrite]
  have h1 : HasDerivAt (fun x ↦ k_ξ x * (p x * ϕ' x))
      (k'_ξ z * (p z * ϕ' z) + k_ξ z * deriv (fun x ↦ p x * ϕ' x) z) z :=
    hk_deriv.mul hϕ'_deriv.hasDerivAt
  have h2 : HasDerivAt (fun x ↦ ϕ x * (p x * k'_ξ x))
      (ϕ' z * (p z * k'_ξ z) + ϕ z * deriv (fun x ↦ p x * k'_ξ x) z) z :=
    hϕ_deriv.mul hk'_deriv.hasDerivAt
  refine (h1.sub h2).congr_deriv ?_
  have hq : deriv (fun x ↦ p x * k'_ξ x) z = -q z * k_ξ z := by linarith
  rw [hq]
  ring

/-- **Green's identity across the diagonal jump (`\eqref{I}`–`\eqref{I2}`)**: for `\xi > 0`, if
`k(z, \xi)` satisfies the jump discontinuity condition (`\eqref{discontinuity}`) and
`\mathcal{L}[k(\cdot, \xi)](z) = 0` away from `z = \xi` (`\eqref{Lk}`), while `\phi` is twice
differentiable on `(0, \infty)` with continuous derivative on `[0, \infty)`, then
`\int_0^\infty k(z, \xi) \mathcal{L}[\phi](z) \, dz = (W_\infty - W(0)) - \phi(\xi)`. -/
theorem integral_kernel_mul_sturmLiouvilleOp_eq {k : ℝ → ℝ → ℝ} {p q ϕ : ℝ → ℝ} {ξ W_inf : ℝ}
    (hξ : 0 < ξ)
    (hjump : HasKernelDerivJump k p ξ)
    (hp_cont : ContinuousOn p (Ici 0))
    (hk'_diff : ∀ z ∈ Ioi (0 : ℝ), z ≠ ξ → DifferentiableAt ℝ (fun x ↦ p x * hjump.k'_ξ x) z)
    (hLk : ∀ z ∈ Ioi (0 : ℝ), z ≠ ξ →
      deriv (fun x ↦ p x * hjump.k'_ξ x) z + q z * k z ξ = 0)
    (hϕ_cont : ContinuousOn ϕ (Ici 0))
    (hϕ'_cont : ContinuousOn (deriv ϕ) (Ici 0))
    (hϕ_diff : ∀ z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ ϕ z)
    (hϕ'_diff : ∀ z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (fun x ↦ p x * deriv ϕ x) z)
    (hint : IntegrableOn (fun z ↦ k z ξ * sturmLiouvilleOp p q ϕ z) (Ioi 0) volume)
    (hW_inf : Tendsto (lagrangeBoundaryForm p (fun z ↦ k z ξ) hjump.k'_ξ ϕ (deriv ϕ))
      atTop (𝓝 W_inf)) :
    (∫ z in Ioi (0 : ℝ), k z ξ * sturmLiouvilleOp p q ϕ z) =
      (W_inf - lagrangeBoundaryForm p (fun z ↦ k z ξ) hjump.k'_ξ ϕ (deriv ϕ) 0) - ϕ ξ := by
  let W := lagrangeBoundaryForm p (fun z ↦ k z ξ) hjump.k'_ξ ϕ (deriv ϕ)
  let F_left : ℝ → ℝ := fun z ↦
    if z < ξ then W z else p ξ * (k ξ ξ * deriv ϕ ξ - ϕ ξ * hjump.k'_left)
  let F_right : ℝ → ℝ := fun z ↦
    if ξ < z then W z else p ξ * (k ξ ξ * deriv ϕ ξ - ϕ ξ * hjump.k'_right)
  have hW_cont_off : ∀ z ∈ Ici (0 : ℝ), z ≠ ξ → ContinuousWithinAt W (Ici 0) z := fun z hz hne ↦ by
    dsimp only [W, lagrangeBoundaryForm]
    have hk'_c : ContinuousWithinAt hjump.k'_ξ (Ici 0) z := by
      have hnh : 𝓝[Ici (0 : ℝ) \ {ξ}] z = 𝓝[Ici (0 : ℝ)] z := by
        rw [Set.sdiff_eq, Set.inter_comm]
        exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hne))
      rw [ContinuousWithinAt, ← hnh]
      exact hjump.cont_k' z ⟨hz, hne⟩
    exact (hp_cont z hz).mul (((hjump.cont_k z hz).mul (hϕ'_cont z hz)).sub
      ((hϕ_cont z hz).mul hk'_c))
  have hF_left_cont : ContinuousOn F_left (Icc 0 ξ) := by
    intro z hz
    rcases lt_or_eq_of_le hz.2 with hlt | hz_eq
    · have hev : F_left =ᶠ[𝓝[Icc 0 ξ] z] W := by
        filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hlt)] with x hx
        simp [F_left, hx]
      have hWc : ContinuousWithinAt W (Icc 0 ξ) z :=
        (hW_cont_off z (Icc_subset_Ici_self hz) hlt.ne).mono Icc_subset_Ici_self
      exact hWc.congr_of_eventuallyEq hev (by simp [F_left, hlt])
    · subst hz_eq
      rw [ContinuousWithinAt,
        show F_left z = p z * (k z z * deriv ϕ z - ϕ z * hjump.k'_left) by simp [F_left]]
      have hsplit : Icc (0 : ℝ) z = insert z (Ico 0 z) := by
        ext x; simp only [mem_Icc, mem_insert_iff, mem_Ico]; constructor
        · rintro ⟨hx0, hxz⟩
          rcases eq_or_lt_of_le hxz with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hx0, hlt⟩
        · rintro (rfl | ⟨hx0, hlt⟩)
          · exact ⟨hξ.le, le_rfl⟩
          · exact ⟨hx0, hlt.le⟩
      rw [hsplit, nhdsWithin_insert, tendsto_sup]
      refine ⟨?_, ?_⟩
      · exact (tendsto_pure_nhds F_left z).congr' (Eventually.of_forall fun _ ↦ rfl) |> fun _ ↦
          by simpa [F_left] using tendsto_pure_nhds F_left z
      · have hp_lim : Tendsto p (𝓝[Ico 0 z] z) (𝓝 (p z)) :=
          (hp_cont z hξ.le).mono_left (nhdsWithin_mono _ (Ico_subset_Ici_self))
        have hk_lim : Tendsto (fun x ↦ k x z) (𝓝[Ico 0 z] z) (𝓝 (k z z)) :=
          (hjump.cont_k z hξ.le).mono_left (nhdsWithin_mono _ (Ico_subset_Ici_self))
        have hϕ_lim : Tendsto ϕ (𝓝[Ico 0 z] z) (𝓝 (ϕ z)) :=
          (hϕ_cont z hξ.le).mono_left (nhdsWithin_mono _ (Ico_subset_Ici_self))
        have hϕ'_lim : Tendsto (deriv ϕ) (𝓝[Ico 0 z] z) (𝓝 (deriv ϕ z)) :=
          (hϕ'_cont z hξ.le).mono_left (nhdsWithin_mono _ (Ico_subset_Ici_self))
        have hk'_lim : Tendsto hjump.k'_ξ (𝓝[Ico 0 z] z) (𝓝 hjump.k'_left) :=
          hjump.tendsto_left.mono_left (nhdsWithin_mono _ fun x hx ↦ hx.2)
        have hW_lim := hp_lim.mul ((hk_lim.mul hϕ'_lim).sub (hϕ_lim.mul hk'_lim))
        refine hW_lim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp [F_left, W, lagrangeBoundaryForm, hx.2]
  have hF_right_cont : ∀ R : ℝ, ξ < R → ContinuousOn F_right (Icc ξ R) := fun R hR z hz ↦ by
    rcases lt_or_eq_of_le hz.1 with hgt | hz_eq
    · have hev : F_right =ᶠ[𝓝[Icc ξ R] z] W := by
        filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hgt)] with x hx
        simp [F_right, hx]
      have hz0 : z ∈ Ici (0 : ℝ) := le_trans hξ.le hz.1
      have hWc : ContinuousWithinAt W (Icc ξ R) z :=
        (hW_cont_off z hz0 hgt.ne').mono (fun (x : ℝ) (hx : x ∈ Icc ξ R) ↦ le_trans hξ.le hx.1)
      exact hWc.congr_of_eventuallyEq hev (by simp [F_right, hgt])
    · rw [← hz_eq, ContinuousWithinAt,
        show F_right ξ = p ξ * (k ξ ξ * deriv ϕ ξ - ϕ ξ * hjump.k'_right) by simp [F_right]]
      have hsplit : Icc ξ R = insert ξ (Ioc ξ R) := by
        ext x; simp only [mem_Icc, mem_insert_iff, mem_Ioc]; constructor
        · rintro ⟨hξx, hxR⟩
          rcases eq_or_lt_of_le hξx with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hlt, hxR⟩
        · rintro (rfl | ⟨hlt, hxR⟩)
          · exact ⟨le_rfl, hR.le⟩
          · exact ⟨hlt.le, hxR⟩
      rw [hsplit, nhdsWithin_insert, tendsto_sup]
      refine ⟨?_, ?_⟩
      · simpa [F_right] using tendsto_pure_nhds F_right ξ
      · have hp_lim : Tendsto p (𝓝[Ioc ξ R] ξ) (𝓝 (p ξ)) :=
          (hp_cont ξ hξ.le).mono_left
            (nhdsWithin_mono _ fun (x : ℝ) (hx : x ∈ Ioc ξ R) ↦ le_trans hξ.le hx.1.le)
        have hk_lim : Tendsto (fun x ↦ k x ξ) (𝓝[Ioc ξ R] ξ) (𝓝 (k ξ ξ)) :=
          (hjump.cont_k ξ hξ.le).mono_left
            (nhdsWithin_mono _ fun (x : ℝ) (hx : x ∈ Ioc ξ R) ↦ le_trans hξ.le hx.1.le)
        have hϕ_lim : Tendsto ϕ (𝓝[Ioc ξ R] ξ) (𝓝 (ϕ ξ)) :=
          (hϕ_cont ξ hξ.le).mono_left
            (nhdsWithin_mono _ fun (x : ℝ) (hx : x ∈ Ioc ξ R) ↦ le_trans hξ.le hx.1.le)
        have hϕ'_lim : Tendsto (deriv ϕ) (𝓝[Ioc ξ R] ξ) (𝓝 (deriv ϕ ξ)) :=
          (hϕ'_cont ξ hξ.le).mono_left
            (nhdsWithin_mono _ fun (x : ℝ) (hx : x ∈ Ioc ξ R) ↦ le_trans hξ.le hx.1.le)
        have hk'_lim : Tendsto hjump.k'_ξ (𝓝[Ioc ξ R] ξ) (𝓝 hjump.k'_right) :=
          hjump.tendsto_right.mono_left (nhdsWithin_mono _ fun _ hx ↦ hx.1)
        have hW_lim := hp_lim.mul ((hk_lim.mul hϕ'_lim).sub (hϕ_lim.mul hk'_lim))
        refine hW_lim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp [F_right, W, lagrangeBoundaryForm, hx.1]
  have h_int_piece1 : IntervalIntegrable (fun z ↦ k z ξ * sturmLiouvilleOp p q ϕ z) volume 0 ξ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hξ.le).2 (hint.mono_set Ioc_subset_Ioi_self)
  have h_int_left : ∫ z in (0 : ℝ)..ξ, k z ξ * sturmLiouvilleOp p q ϕ z =
      F_left ξ - F_left 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ.le hF_left_cont
      (fun z hz ↦ ?_) h_int_piece1
    have hderiv_W := hasDerivAt_lagrangeBoundaryForm
      (hjump.hasDeriv_k z hz.1 hz.2.ne) (hk'_diff z hz.1 hz.2.ne)
      (hϕ_diff z hz.1).hasDerivAt (hϕ'_diff z hz.1) (hLk z hz.1 hz.2.ne)
    refine hderiv_W.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hz.2] with x hx
    simp [F_left, W, hx]
  have h_int_R : ∀ R : ℝ, ξ < R → ∫ z in (0 : ℝ)..R, k z ξ * sturmLiouvilleOp p q ϕ z =
      (W R - W 0) - ϕ ξ := fun R hR ↦ by
    have h_int_piece2 :
        IntervalIntegrable (fun z ↦ k z ξ * sturmLiouvilleOp p q ϕ z) volume ξ R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2
        (hint.mono_set ((Ioc_subset_Ioc_left hξ.le).trans Ioc_subset_Ioi_self))
    have h_int_right : ∫ z in ξ..R, k z ξ * sturmLiouvilleOp p q ϕ z =
        F_right R - F_right ξ := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le (hF_right_cont R hR)
        (fun z hz ↦ ?_) h_int_piece2
      have hz_pos : 0 < z := hξ.trans hz.1
      have hderiv_W := hasDerivAt_lagrangeBoundaryForm
        (hjump.hasDeriv_k z hz_pos hz.1.ne') (hk'_diff z hz_pos hz.1.ne')
        (hϕ_diff z hz_pos).hasDerivAt (hϕ'_diff z hz_pos) (hLk z hz_pos hz.1.ne')
      refine hderiv_W.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hz.1] with x hx
      simp [F_right, W, hx]
    rw [← intervalIntegral.integral_add_adjacent_intervals h_int_piece1 h_int_piece2,
      h_int_left, h_int_right]
    have hF0 : F_left 0 = W 0 := by simp [F_left, hξ]
    have hFR : F_right R = W R := by simp [F_right, hR]
    have hjump_term : F_left ξ - F_right ξ = -ϕ ξ := by
      simp only [F_left, F_right, lt_irrefl, ↓reduceIte]
      have h1 : p ξ * (k ξ ξ * deriv ϕ ξ - ϕ ξ * hjump.k'_left) -
          p ξ * (k ξ ξ * deriv ϕ ξ - ϕ ξ * hjump.k'_right) =
          p ξ * ϕ ξ * (hjump.k'_right - hjump.k'_left) := by ring
      rw [h1, hjump.jump_eq]
      field_simp [hjump.p_ne_zero]
    rw [hF0, hFR]
    linarith
  have ht1 : Tendsto (fun R : ℝ ↦ ∫ z in (0 : ℝ)..R, k z ξ * sturmLiouvilleOp p q ϕ z)
      atTop (𝓝 (∫ z in Ioi (0 : ℝ), k z ξ * sturmLiouvilleOp p q ϕ z)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have ht2 : Tendsto (fun R : ℝ ↦ (W R - W 0) - ϕ ξ) atTop (𝓝 ((W_inf - W 0) - ϕ ξ)) :=
    ((hW_inf.sub tendsto_const_nhds).sub tendsto_const_nhds)
  have ht2' : Tendsto (fun R : ℝ ↦ ∫ z in (0 : ℝ)..R, k z ξ * sturmLiouvilleOp p q ϕ z)
      atTop (𝓝 ((W_inf - W 0) - ϕ ξ)) := by
    refine ht2.congr' (eventually_gt_atTop ξ |>.mono fun R hR ↦ ?_)
    exact (h_int_R R hR).symm
  exact tendsto_nhds_unique ht1 ht2'

/-- **Main Sturm--Liouville / Wiener--Hopf equivalence
(`\eqref{WH}` `\leftrightarrow` `\eqref{BC}`)**:
under the kernel jump condition (`\eqref{discontinuity}`) and Sturm--Liouville equations
`\mathcal{L}[k(\cdot,\xi)](z) = 0` (`\eqref{Lk}`) and `\mathcal{L}[\phi_{n+1}](z) = -\phi_n(z)`
(`\eqref{Lphi}`), the survival probability `\phi_{n+1}` solves the Wiener--Hopf integral equation
`\int_0^\infty k(z,\xi)\phi_n(z)\,dz = \phi_{n+1}(\xi)` if and only if the Lagrange boundary
condition `W_\infty - W(0) = 0` (`\eqref{BC}`) holds. -/
theorem wienerHopf_iff_boundaryCond {k : ℝ → ℝ → ℝ} {p q ϕ_next ϕ_curr : ℝ → ℝ} {ξ W_inf : ℝ}
    (hξ : 0 < ξ)
    (hjump : HasKernelDerivJump k p ξ)
    (hp_cont : ContinuousOn p (Ici 0))
    (hk'_diff : ∀ z ∈ Ioi (0 : ℝ), z ≠ ξ → DifferentiableAt ℝ (fun x ↦ p x * hjump.k'_ξ x) z)
    (hLk : ∀ z ∈ Ioi (0 : ℝ), z ≠ ξ →
      deriv (fun x ↦ p x * hjump.k'_ξ x) z + q z * k z ξ = 0)
    (hLϕ : ∀ z ∈ Ioi (0 : ℝ), sturmLiouvilleOp p q ϕ_next z = -ϕ_curr z)
    (hϕ_cont : ContinuousOn ϕ_next (Ici 0))
    (hϕ'_cont : ContinuousOn (deriv ϕ_next) (Ici 0))
    (hϕ_diff : ∀ z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ ϕ_next z)
    (hϕ'_diff : ∀ z ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (fun x ↦ p x * deriv ϕ_next x) z)
    (hint : IntegrableOn (fun z ↦ k z ξ * ϕ_curr z) (Ioi 0) volume)
    (hW_inf : Tendsto (lagrangeBoundaryForm p (fun z ↦ k z ξ) hjump.k'_ξ ϕ_next (deriv ϕ_next))
      atTop (𝓝 W_inf)) :
    (∫ z in Ioi (0 : ℝ), k z ξ * ϕ_curr z) = ϕ_next ξ ↔
      W_inf - lagrangeBoundaryForm p (fun z ↦ k z ξ) hjump.k'_ξ ϕ_next (deriv ϕ_next) 0 = 0 := by
  have hint_L : IntegrableOn (fun z ↦ k z ξ * sturmLiouvilleOp p q ϕ_next z) (Ioi 0) volume := by
    refine hint.neg.congr_fun (fun z hz ↦ ?_) measurableSet_Ioi
    rw [Pi.neg_apply, hLϕ z hz]; ring
  have hgreen := integral_kernel_mul_sturmLiouvilleOp_eq hξ hjump hp_cont hk'_diff hLk
    hϕ_cont hϕ'_cont hϕ_diff hϕ'_diff hint_L hW_inf
  have hneg_int : (∫ z in Ioi (0 : ℝ), k z ξ * sturmLiouvilleOp p q ϕ_next z) =
      -(∫ z in Ioi (0 : ℝ), k z ξ * ϕ_curr z) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    rw [hLϕ z hz]; ring
  rw [hneg_int] at hgreen
  constructor
  · intro hwh; linarith
  · intro hbc; linarith

end GreenEquivalence

end Papers.arxiv_2311_12240
