/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung-Hsu Chou, Holger Rauhut, Rachel Ward,
   "Robust Implicit Regularization via Weight Normalization", arXiv:2305.05448 (v4),
   https://arxiv.org/abs/2305.05448, DOI: https://doi.org/10.1093/imaiai/iaae022. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05448.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Flow Invariants, Comparison, Boundedness, and Uniqueness

This module formalizes Section 3.2 of *Robust Implicit Regularization via Weight Normalization*
(`arXiv:2305.05448v4`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Conservation of $(\mathbf{I} - \mathbf{A}^\dagger\mathbf{A})\log(\mathbf{x}(t))$ ($L = 2$) and
  $(\mathbf{I} - \mathbf{A}^\dagger\mathbf{A})\mathbf{x}(t)^{\odot (2 - L)}$ ($L \neq 2$) along
  positive unnormalized gradient flows, together with strict
  positivity preservation for $L \ge 2$.
- Conservation of the weight-normalized flow invariant $h_{\tilde{\eta}}(t)$ under constant
  learning rates $(\eta_r, \eta_{\mathbf{u}}) = (\tilde{\eta}, 1)$, via conservation of
  $\|\mathbf{u}(t)\|_2 = 1$ and
  strict positivity preservation for $L \ge 2$.
- Finite-time and asymptotic comparison between the unnormalized and weight-normalized flow
  invariants via the rescaling factor $\gamma(r_0, r)$.
- Uniform lower bounds away from zero for bounded trajectories when $\ker(\mathbf{A})$ contains a
  strictly positive vector.
- Asymptotic uniqueness of uniformly bounded positive trajectories whose projections under
  $\mathbf{A}$ and $(\mathbf{I} - \mathcal{P}_{\mathbf{A}}) \circ g$ agree in the limit.

## Main declarations

- `Papers.arxiv_2305_05448.unnormInvariant`, `isPosVec_of_isUnnormGradientFlow`,
  `inv_proj_original`.
- `Papers.arxiv_2305_05448.wnInvariant`, `inv_proj_constant_rate`.
- `Papers.arxiv_2305_05448.sub_projA_vecLog_polarParam_eq`,
  `sub_projA_hadamardPowReal_polarParam_eq`, `invariant_compare_1`.
- `Papers.arxiv_2305_05448.bounded_above_implies_bounded_below_unnorm`,
  `bounded_above_implies_bounded_below`.
- `Papers.arxiv_2305_05448.unique_limit_of_proj_agree`.

## Source correspondence

- `\label{lemma:inv_proj_original}`, `\eqref{eq:inv_proj_original}` (`main.tex:623-633`):
  `unnormInvariant`, `inv_proj_original`.
- `\label{lemma:inv_proj_constant_rate}`, `\eqref{eq:inv_proj_constant_rate}`
  (`main.tex:647-657`): `wnInvariant`, `inv_proj_constant_rate`.
- `\label{lemma:invariant_compare_1}` (`main.tex:730-746`): `sub_projA_vecLog_polarParam_eq`,
  `sub_projA_hadamardPowReal_polarParam_eq`, `invariant_compare_1`.
- `\label{lemma:Bounded above implies bounded below}` (`main.tex:778-780`, `1457-1479`):
  `bounded_above_implies_bounded_below_unnorm`, `bounded_above_implies_bounded_below`.
- `\label{lemma:unique}` (`main.tex:785-800`, `1481-1547`): `unique_limit_of_proj_agree`.

## Formalization notes

- In `\label{lemma:invariant_compare_1}` (`main.tex:739`), the display for $L \neq 2$ writes
  $\mathbf{x}_{\mathrm{WN}}^{\odot L}(0)$ inside the right-hand side instead of
  $\mathbf{x}_{\mathrm{WN}}(0)$; the proof immediately below (`main.tex:770`) establishes the
  identity with $\mathbf{x}_{\mathrm{WN}}(0)$, which is formalized here in `invariant_compare_1`
  for all $1 \le L$ (with `2 ≤ L → isPosVec (x 0)` only required when $L \ge 2$).
- `bounded_above_implies_bounded_below` retains `(hL : 2 ≤ L)` as a sharp repair of
  `\label{lemma:Bounded above implies bounded below}` (`main.tex:778-780`, `1457-1479`), since
  the literal $L = 1$ case is false (refuted by `bounded_above_implies_bounded_below_literal_false`
  in `Refutations.lean`).
- `unique_limit_of_proj_agree` (`\label{lemma:unique}`, `main.tex:785-800`) holds and is
  formalized for all $1 \le L$.
-/

public section

noncomputable section

open Filter Set Topology Real
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2305_05448

/-! ### Private Calculus, Continuity, and Integrating-Factor Helpers -/

section Helpers

private abbrev subProjA {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.id - projA A

private lemma hasDerivAt_euclidean_coord {N : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin N)}
    {x' : EuclideanSpace ℝ (Fin N)} {t : ℝ} (hx : HasDerivAt x x' t) (i : Fin N) :
    HasDerivAt (fun s ↦ x s i) (x' i) t :=
  ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hx)

private lemma hasDerivAt_euclidean {N : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin N)}
    {x' : EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hx : ∀ i : Fin N, HasDerivAt (fun s ↦ x s i) (x' i) t) :
    HasDerivAt x x' t := by
  let e : (Fin N → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm
  have hpi : HasFDerivAt (fun s i ↦ x s i)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (x' i)) t := by
    rw [hasFDerivAt_pi]
    exact fun i ↦ (hx i).hasFDerivAt
  have hcomp := (e.hasFDerivAt.comp t hpi).hasDerivAt
  have hfn : (⇑e ∘ fun s i ↦ x s i) = x := funext fun s ↦ rfl
  have hderiv : (e.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (x' i))) 1 =
      x' := by
    ext i
    simp [e]
  rwa [hfn, hderiv] at hcomp

private lemma continuousOn_euclidean_coord {N : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin N)}
    {s : Set ℝ} (hg : ContinuousOn g s) (i : Fin N) :
    ContinuousOn (fun t ↦ g t i) s :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous.comp_continuousOn hg

private lemma continuousOn_euclidean {N : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin N)}
    {s : Set ℝ} (hg : ∀ i : Fin N, ContinuousOn (fun t ↦ g t i) s) :
    ContinuousOn g s := by
  have hpi : ContinuousOn (fun t i ↦ g t i) s := continuousOn_pi.mpr hg
  let e : (Fin N → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm
  exact e.continuous.comp_continuousOn hpi

private lemma continuousOn_hadamardPowNat {N : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin N)}
    {s : Set ℝ} (hg : ContinuousOn g s) (L : ℕ) :
    ContinuousOn (fun t ↦ hadamardPowNat (g t) L) s :=
  continuousOn_euclidean fun j ↦
    ContinuousOn.congr (fun t ht ↦ (continuousOn_euclidean_coord hg j t ht).pow L)
      fun t _ ↦ hadamardPowNat_apply (g t) L j

private lemma continuousOn_hadamardPowReal {N : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin N)}
    {s : Set ℝ} (hg : ContinuousOn g s) (hpos : ∀ t ∈ s, ∀ i : Fin N, 0 < g t i) (p : ℝ) :
    ContinuousOn (fun t ↦ hadamardPowReal (g t) p) s :=
  continuousOn_euclidean fun j ↦
    ContinuousOn.congr
      (fun t ht ↦ (continuousOn_euclidean_coord hg j t ht).rpow_const
        (Or.inl (ne_of_gt (hpos t ht j))))
      fun t _ ↦ hadamardPowReal_apply (g t) p j

private lemma continuousOn_vecLog {N : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin N)}
    {s : Set ℝ} (hg : ContinuousOn g s) (hpos : ∀ t ∈ s, ∀ i : Fin N, 0 < g t i) :
    ContinuousOn (fun t ↦ vecLog (g t)) s :=
  continuousOn_euclidean fun j ↦
    ContinuousOn.congr
      (fun t ht ↦ (continuousOn_euclidean_coord hg j t ht).log (ne_of_gt (hpos t ht j)))
      fun t _ ↦ vecLog_apply (g t) j

private lemma tendsto_euclidean {N : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin N)}
    {v : EuclideanSpace ℝ (Fin N)}
    (hg : ∀ i : Fin N, Filter.Tendsto (fun t ↦ g t i) Filter.atTop (nhds (v i))) :
    Filter.Tendsto g Filter.atTop (nhds v) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.continuous.tendsto _).comp
    (tendsto_pi_nhds.mpr hg)

private lemma hasDerivAt_sub_projA_comp {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {g : ℝ → EuclideanSpace ℝ (Fin N)} {g' : EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ subProjA A (g s)) (subProjA A g') t :=
  (subProjA A).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hg

private lemma sub_projA_smul_eq_zero {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (c : ℝ) (w : EuclideanSpace ℝ (Fin M)) :
    subProjA A (c • Aᵀ.toEuclideanLin w) = 0 := by
  rw [map_smul, LinearMap.sub_apply, LinearMap.id_apply,
    sub_projA_transpose_mulVec_eq_zero, smul_zero]

private lemma eq_of_continuousOn_of_hasDerivAt_Ioo {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn f (Icc 0 t)) (hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt f 0 s) :
    f t = f 0 := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ (0 : ℝ)) hpos hcont hderiv
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hpos.ne'))

private lemma eq_of_continuousOn_of_hasDerivAt_Ioo_vec {N : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousOn f (Icc 0 t)) (hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt f 0 s) :
    f t = f 0 := by
  ext i
  exact eq_of_continuousOn_of_hasDerivAt_Ioo (f := fun s ↦ f s i) ht
    (continuousOn_euclidean_coord hcont i) fun s hs ↦ by
      simpa using hasDerivAt_euclidean_coord (hderiv s hs) i

private lemma pos_of_hasDerivAt_linear {f φ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf0 : 0 < f 0) (hcont : ContinuousOn φ (Icc 0 t))
    (hderiv : ∀ s ∈ Icc 0 t, HasDerivAt f (-φ s * f s) s) :
    0 < f t := by
  let g : ℝ → ℝ := fun s ↦ f s * Real.exp (∫ u in (0 : ℝ)..s, φ u)
  have hint : IntervalIntegrable φ MeasureTheory.volume 0 t := hcont.intervalIntegrable_of_Icc ht
  have hf_cont : ContinuousOn f (Icc 0 t) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    hf_cont.mul (Real.continuous_exp.comp_continuousOn
      ((intervalIntegral.continuousOn_primitive_interval
        (hcont.integrableOn_Icc.mono_set (uIcc_of_le ht).subset)).mono (uIcc_of_le ht).ge))
  have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g 0 s := fun s hs ↦ by
    have hs_uIcc : s ∈ uIcc 0 t := by rw [uIcc_of_le ht]; exact Ioo_subset_Icc_self hs
    have hint_s : HasDerivAt (fun u ↦ ∫ r in (0 : ℝ)..u, φ r) (φ s) s :=
      intervalIntegral.integral_hasDerivAt_right
        (hint.mono_set (uIcc_subset_uIcc_left hs_uIcc))
        ((hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hcont.continuousAt (Icc_mem_nhds hs.1 hs.2))
    convert (hderiv s (Ioo_subset_Icc_self hs)).mul hint_s.exp using 1; ring
  have hgt : g t = f 0 :=
    (eq_of_continuousOn_of_hasDerivAt_Ioo ht hg_cont hg_deriv).trans (by simp [g])
  exact pos_of_mul_pos_left
    (by dsimp only [g] at hgt; rw [hgt]; exact hf0) (le_of_lt (Real.exp_pos _))

private lemma mul_sub_ge_of_hasDerivAt_ge {f f' : ℝ → ℝ} {c B κ : ℝ}
    (hcont : ContinuousOn f (Icc c B)) (hderiv : ∀ s ∈ Ioo c B, HasDerivAt f (f' s) s)
    (hbound : ∀ s ∈ Ioo c B, κ ≤ f' s) {a b : ℝ} (ha : a ∈ Icc c B) (hb : b ∈ Icc c B) :
    κ * (a - b) ^ 2 ≤ (a - b) * (f a - f b) := by
  suffices hle : ∀ {u v : ℝ}, u ∈ Icc c B → v ∈ Icc c B → v ≤ u →
      κ * (u - v) ^ 2 ≤ (u - v) * (f u - f v) by
    rcases le_total b a with hba | hab
    · exact hle ha hb hba
    · calc κ * (a - b) ^ 2 = κ * (b - a) ^ 2 := by ring
        _ ≤ (b - a) * (f b - f a) := hle hb ha hab
        _ = (a - b) * (f a - f b) := by ring
  intro u v hu hv hvu
  rcases eq_or_lt_of_le hvu with rfl | hvlt
  · simp
  · obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope f f' hvlt
      (hcont.mono (Icc_subset_Icc hv.1 hu.2))
      (fun s hs ↦ hderiv s (Ioo_subset_Ioo hv.1 hu.2 hs))
    have hdiff : f u - f v = f' s * (u - v) :=
      (div_eq_iff (sub_ne_zero.mpr hvlt.ne')).mp hslope.symm
    have hnn : 0 ≤ u - v := sub_nonneg.mpr hvu
    rw [hdiff]
    calc κ * (u - v) ^ 2 = (κ * (u - v)) * (u - v) := by ring
      _ ≤ (f' s * (u - v)) * (u - v) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hbound s (Ioo_subset_Ioo hv.1 hu.2 hs)) hnn) hnn
      _ = (u - v) * (f' s * (u - v)) := by ring

private lemma norm_le_sum_abs {N : ℕ} (z : EuclideanSpace ℝ (Fin N)) :
    ‖z‖ ≤ ∑ i : Fin N, |z i| := by
  have hsq : ‖z‖ ^ 2 ≤ (∑ i : Fin N, |z i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin N, ‖z i‖ ^ 2 = ∑ i : Fin N, |z i| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ (∑ i : Fin N, |z i|) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith [norm_nonneg z,
    Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (z i))]

private lemma continuousOn_adj {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (b : EuclideanSpace ℝ (Fin M)) {L : ℕ} {z : ℝ → EuclideanSpace ℝ (Fin N)}
    {s : Set ℝ} (hz : ContinuousOn z s) :
    ContinuousOn (fun t ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (z t) L) - b)) s :=
  Aᵀ.toEuclideanLin.continuous_of_finiteDimensional.comp_continuousOn
    ((A.toEuclideanLin.continuous_of_finiteDimensional.comp_continuousOn
      (continuousOn_hadamardPowNat hz L)).sub (continuousOn_const (c := b)))

private lemma rescalingFactor_tendsto {ηtilde r₀ rinf : ℝ} (hr₀ : 0 < r₀) (hrinf : 0 < rinf)
    {r : ℝ → ℝ} (hr_lim : Filter.Tendsto r Filter.atTop (nhds rinf)) :
    Filter.Tendsto (fun t ↦ rescalingFactor ηtilde r₀ (r t)) Filter.atTop
      (nhds (rescalingFactor ηtilde r₀ rinf)) ∧ 0 < rescalingFactor ηtilde r₀ rinf := by
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun y : ℝ ↦ rescalingFactor ηtilde r₀ y) := by
      simp only [rescalingFactor_def]; fun_prop
    exact hcont.continuousAt.tendsto.comp hr_lim
  · rw [rescalingFactor_def]; exact mul_pos (div_pos hrinf hr₀) (Real.exp_pos _)

end Helpers

/-! ### Unnormalized Gradient Flow Invariant -/

section UnnormInvariant

/-- Unnormalized flow invariant $h_0(\mathbf{x}) := (\mathbf{I} - \mathbf{A}^\dagger\mathbf{A})
\log(\mathbf{x})$ for $L = 2$ and $(\mathbf{I} - \mathbf{A}^\dagger\mathbf{A})
\mathbf{x}^{\odot (2 - L)}$ for $L \neq 2$ (`\eqref{eq:inv_proj_original}`). -/
def unnormInvariant {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (L : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
    (if L = 2 then vecLog x else hadamardPowReal x ((2 : ℝ) - (L : ℝ)))

theorem unnormInvariant_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (L : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) :
    unnormInvariant A L x =
      ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
        (if L = 2 then vecLog x else hadamardPowReal x ((2 : ℝ) - (L : ℝ))) := by
  unfold unnormInvariant; rfl

@[simp]
theorem unnormInvariant_two {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    unnormInvariant A 2 x =
      ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
        (vecLog x) := by
  simp [unnormInvariant]

@[simp]
theorem unnormInvariant_ne_two {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {L : ℕ} (hL : L ≠ 2)
    (x : EuclideanSpace ℝ (Fin N)) :
    unnormInvariant A L x =
      ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
        (hadamardPowReal x ((2 : ℝ) - (L : ℝ))) := by
  simp [unnormInvariant, hL]

/-- Strict positivity is preserved for all $t \ge 0$ along an unnormalized gradient flow when
$L \ge 2$. -/
theorem isPosVec_of_isUnnormGradientFlow {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {L : ℕ} (hL : 2 ≤ L)
    {x : ℝ → EuclideanSpace ℝ (Fin N)} (hx : IsUnnormGradientFlow A b L x)
    (hx0 : isPosVec (x 0)) :
    ∀ t ≥ (0 : ℝ), isPosVec (x t) := by
  rw [isUnnormGradientFlow_def] at hx; rw [isPosVec_iff] at hx0
  intro t ht; rw [isPosVec_iff]; intro i
  let ψ : ℝ → ℝ := fun s ↦
    (Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x s) L) - b)) i * x s i ^ (L - 2)
  have hx_cont : ContinuousOn x (Icc 0 t) := fun s hs ↦ (hx s hs.1).continuousAt.continuousWithinAt
  have hψ_cont : ContinuousOn ψ (Icc 0 t) :=
    (continuousOn_euclidean_coord (continuousOn_adj A b hx_cont) i).mul
      ((continuousOn_euclidean_coord hx_cont i).pow (L - 2))
  refine pos_of_hasDerivAt_linear (f := fun s ↦ x s i) ht (hx0 i) hψ_cont fun s hs ↦ ?_
  have heq : (-gradFactorizedLoss A b L (x s) i) = -ψ s * x s i := by
    simp only [gradFactorizedLoss_apply, ψ]
    rw [show L - 1 = (L - 2) + 1 by omega, pow_succ]; ring
  rw [← heq]; exact hasDerivAt_euclidean_coord (hx s hs.1) i

/-- Conservation of the unnormalized flow invariant $h_0(\mathbf{x}(t)) = h_0(\mathbf{x}(0))$ for
all $t \ge 0$. -/
theorem inv_proj_original {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {L : ℕ} (hL : 1 ≤ L)
    {x : ℝ → EuclideanSpace ℝ (Fin N)} (hx : IsUnnormGradientFlow A b L x)
    (hpos : ∀ t ≥ (0 : ℝ), isPosVec (x t)) :
    ∀ t ≥ (0 : ℝ), unnormInvariant A L (x t) = unnormInvariant A L (x 0) := by
  rw [isUnnormGradientFlow_def] at hx; simp only [isPosVec_iff] at hpos
  intro t ht
  have hx_cont : ContinuousOn x (Icc 0 t) := fun s hs ↦ (hx s hs.1).continuousAt.continuousWithinAt
  by_cases hL2 : L = 2
  · subst hL2
    have hcont : ContinuousOn (fun s ↦ unnormInvariant A 2 (x s)) (Icc 0 t) := by
      simp only [unnormInvariant_two]
      exact (subProjA A).continuous_of_finiteDimensional.comp_continuousOn
        (continuousOn_vecLog hx_cont fun s hs ↦ hpos s hs.1)
    refine eq_of_continuousOn_of_hasDerivAt_Ioo_vec ht hcont fun s hs ↦ ?_
    let w := Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x s) 2) - b)
    have hlog_deriv : HasDerivAt (fun r ↦ vecLog (x r)) ((-1 : ℝ) • w) s := by
      refine hasDerivAt_euclidean fun i ↦ ?_
      have hfun : (fun r ↦ vecLog (x r) i) = (fun r ↦ Real.log (x r i)) := by ext r; simp
      rw [hfun]
      have hd := (hasDerivAt_euclidean_coord (hx s (le_of_lt hs.1)) i).log
        (ne_of_gt (hpos s (le_of_lt hs.1) i))
      have heq : (-gradFactorizedLoss A b 2 (x s) i) / x s i = ((-1 : ℝ) • w) i := by
        simp only [gradFactorizedLoss_apply, PiLp.smul_apply, smul_eq_mul, w]
        have hne : x s i ≠ 0 := ne_of_gt (hpos s (le_of_lt hs.1) i)
        change -(w i * x s i ^ (1 : ℕ)) / x s i = -1 * w i
        rw [pow_one]; field_simp [hne]
      rw [← heq]; exact hd
    have hsub := hasDerivAt_sub_projA_comp A hlog_deriv
    rw [sub_projA_smul_eq_zero] at hsub
    simpa only [unnormInvariant_two] using hsub
  · let p : ℝ := (2 : ℝ) - (L : ℝ)
    have hcont : ContinuousOn (fun s ↦ unnormInvariant A L (x s)) (Icc 0 t) := by
      simp only [unnormInvariant_ne_two A hL2]
      exact (subProjA A).continuous_of_finiteDimensional.comp_continuousOn
        (continuousOn_hadamardPowReal hx_cont (fun s hs ↦ hpos s hs.1) p)
    refine eq_of_continuousOn_of_hasDerivAt_Ioo_vec ht hcont fun s hs ↦ ?_
    let w := Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x s) L) - b)
    have hpow_deriv : HasDerivAt (fun r ↦ hadamardPowReal (x r) p) ((-p) • w) s := by
      refine hasDerivAt_euclidean fun i ↦ ?_
      have hx_pos_s : 0 < x s i := hpos s (le_of_lt hs.1) i
      have hfun : (fun r ↦ hadamardPowReal (x r) p i) = (fun r ↦ x r i ^ p) := by ext r; simp
      rw [hfun]
      have hrpow : HasDerivAt (fun z : ℝ ↦ z ^ p) (p * x s i ^ (p - 1)) (x s i) :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx_pos_s))
      have hd := hrpow.comp s (hasDerivAt_euclidean_coord (hx s (le_of_lt hs.1)) i)
      have heq : p * x s i ^ (p - 1) * (-gradFactorizedLoss A b L (x s) i) = ((-p) • w) i := by
        simp only [gradFactorizedLoss_apply, PiLp.smul_apply, smul_eq_mul, w]
        rw [← Real.rpow_natCast (x s i), Nat.cast_sub hL, Nat.cast_one]
        have hcancel : x s i ^ (p - 1) * x s i ^ ((L : ℝ) - 1) = 1 := by
          rw [← Real.rpow_add hx_pos_s, show (p - 1) + ((L : ℝ) - 1) = 0 by simp only [p]; ring,
            Real.rpow_zero]
        calc p * x s i ^ (p - 1) * -(w i * x s i ^ ((L : ℝ) - 1))
            = (-p) * w i * (x s i ^ (p - 1) * x s i ^ ((L : ℝ) - 1)) := by ring
          _ = (-p) * w i := by rw [hcancel, mul_one]
      rw [← heq]; exact hd
    have hsub := hasDerivAt_sub_projA_comp A hpow_deriv
    rw [sub_projA_smul_eq_zero] at hsub
    simpa only [unnormInvariant_ne_two A hL2] using hsub

end UnnormInvariant

/-! ### Weight-Normalized Gradient Flow Invariant -/

section WnInvariant

/-- Weight-normalized flow invariant $h_{\tilde{\eta}}(r, \mathbf{u})$ under constant learning
rates $(\eta_r, \eta_{\mathbf{u}}) = (\tilde{\eta}, 1)$ (`\eqref{eq:inv_proj_constant_rate}`). -/
def wnInvariant {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (L : ℕ) (ηtilde r : ℝ)
    (u : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
    (if L = 2 then vecLog (Real.exp (r ^ 2 / (2 * ηtilde)) • u)
     else Real.exp (((2 : ℝ) - (L : ℝ)) * r ^ 2 / (2 * ηtilde)) •
       hadamardPowReal u ((2 : ℝ) - (L : ℝ)))

theorem wnInvariant_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (L : ℕ) (ηtilde r : ℝ)
    (u : EuclideanSpace ℝ (Fin N)) :
    wnInvariant A L ηtilde r u =
      ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
        (if L = 2 then vecLog (Real.exp (r ^ 2 / (2 * ηtilde)) • u)
         else Real.exp (((2 : ℝ) - (L : ℝ)) * r ^ 2 / (2 * ηtilde)) •
           hadamardPowReal u ((2 : ℝ) - (L : ℝ))) := by
  unfold wnInvariant; rfl

@[simp]
theorem wnInvariant_two {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) (ηtilde r : ℝ)
    (u : EuclideanSpace ℝ (Fin N)) :
    wnInvariant A 2 ηtilde r u =
      ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
        (vecLog (Real.exp (r ^ 2 / (2 * ηtilde)) • u)) := by
  simp [wnInvariant]

@[simp]
theorem wnInvariant_ne_two {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) {L : ℕ} (hL : L ≠ 2)
    (ηtilde r : ℝ) (u : EuclideanSpace ℝ (Fin N)) :
    wnInvariant A L ηtilde r u =
      ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
        (Real.exp (((2 : ℝ) - (L : ℝ)) * r ^ 2 / (2 * ηtilde)) •
          hadamardPowReal u ((2 : ℝ) - (L : ℝ))) := by
  simp [wnInvariant, hL]

private lemma norm_eq_one_of_isWnGradientFlow {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {L : ℕ} {ηr ηu r : ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin N)} (hflow : IsWnGradientFlow A b L ηr ηu r u)
    (hu0 : ‖u 0‖ = 1) :
    ∀ t ≥ (0 : ℝ), ‖u t‖ = 1 := by
  rw [isWnGradientFlow_def] at hflow
  intro t ht
  have hu_cont : ContinuousOn u (Icc 0 t) :=
    fun s hs ↦ (hflow s hs.1).2.continuousAt.continuousWithinAt
  have hsq_eq : ‖u t‖ ^ 2 = ‖u 0‖ ^ 2 := by
    refine eq_of_continuousOn_of_hasDerivAt_Ioo ht (fun s hs ↦ (hu_cont.norm s hs).pow 2) ?_
    intro s hs
    have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin N, u τ i ^ 2)
        (∑ i : Fin N, 2 * u s i * (-ηu s • gradWnLossU A b L (r s) (u s)) i) s := by
      simpa [Nat.add_sub_cancel, mul_assoc] using HasDerivAt.fun_sum fun i _ ↦
        (hasDerivAt_euclidean_coord (hflow s (le_of_lt hs.1)).2 i).fun_pow 2
    have hfun : (fun τ ↦ ‖u τ‖ ^ 2) = (fun τ ↦ ∑ i : Fin N, u τ i ^ 2) := by
      ext τ; simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
    have horth : ⟪u s, gradWnLossU A b L (r s) (u s)⟫_ℝ = 0 := by
      by_cases hus : u s = 0
      · simp [hus]
      · rw [gradWnLossU_def, inner_smul_right, inner_self_sub_projU hus, mul_zero]
    have hinner : ⟪u s, -ηu s • gradWnLossU A b L (r s) (u s)⟫_ℝ = 0 := by
      rw [inner_smul_right, horth, mul_zero]
    rw [PiLp.inner_apply] at hinner
    have hzero : ∑ i : Fin N, 2 * u s i * (-ηu s • gradWnLossU A b L (r s) (u s)) i = 0 := by
      calc ∑ i : Fin N, 2 * u s i * (-ηu s • gradWnLossU A b L (r s) (u s)) i
          = 2 * ∑ i : Fin N, u s i * (-ηu s • gradWnLossU A b L (r s) (u s)) i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 0 := by simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hinner
    have hsum' : HasDerivAt (fun τ ↦ ‖u τ‖ ^ 2) 0 s := by
      rw [← hzero]; exact hfun.symm ▸ hsum
    exact hsum'
  rw [hu0, one_pow] at hsq_eq; nlinarith [norm_nonneg (u t)]

private lemma pos_r_and_isPosVec_u_of_isWnGradientFlow {M N : ℕ}
    {A : Matrix (Fin M) (Fin N) ℝ} {b : EuclideanSpace ℝ (Fin M)} {L : ℕ} (hL : 2 ≤ L)
    {ηtilde : ℝ} {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L (fun _ ↦ ηtilde) (fun _ ↦ 1) r u)
    (hr0 : 0 < r 0) (hu0 : isPosVec (u 0)) (hu0_norm : ‖u 0‖ = 1) :
    ∀ t ≥ (0 : ℝ), 0 < r t ∧ isPosVec (u t) := by
  have hunorm := norm_eq_one_of_isWnGradientFlow hflow hu0_norm
  rw [isWnGradientFlow_def] at hflow; rw [isPosVec_iff] at hu0
  intro t ht
  have hr_cont : ContinuousOn r (Icc 0 t) :=
    fun s hs ↦ (hflow s hs.1).1.continuousAt.continuousWithinAt
  have hu_cont : ContinuousOn u (Icc 0 t) :=
    fun s hs ↦ (hflow s hs.1).2.continuousAt.continuousWithinAt
  have hpol_cont : ContinuousOn (fun s ↦ polarParam (r s) (u s)) (Icc 0 t) :=
    (hr_cont.smul hu_cont).congr fun s hs ↦ by simp [polarParam_def, hunorm s hs.1]
  have hw_cont := continuousOn_adj A b (L := L) hpol_cont
  have hr_pos : 0 < r t := by
    let φr : ℝ → ℝ := fun s ↦ ηtilde * ∑ j : Fin N,
      (Aᵀ.toEuclideanLin
        (A.toEuclideanLin (hadamardPowNat (polarParam (r s) (u s)) L) - b)) j *
        r s ^ (L - 2) * u s j ^ L
    have hφr_cont : ContinuousOn φr (Icc 0 t) := by
      have hwj := fun j ↦ continuousOn_euclidean_coord hw_cont j
      have huj := fun j ↦ continuousOn_euclidean_coord hu_cont j
      dsimp only [φr]; fun_prop
    refine pos_of_hasDerivAt_linear (f := r) ht hr0 hφr_cont fun s hs ↦ ?_
    have heq : -ηtilde * gradWnLossR A b L (r s) (u s) = -φr s * r s := by
      simp only [gradWnLossR_def, hunorm s hs.1, div_one, one_mul, PiLp.inner_apply,
        gradFactorizedLoss_apply, polarParam_apply, RCLike.inner_apply, conj_trivial, φr]
      rw [neg_mul_eq_neg_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, show L - 1 = (L - 2) + 1 by omega, pow_succ,
        show u s j ^ L = u s j ^ (L - 2) * u s j ^ 2 by
          conv_lhs => rw [show L = (L - 2) + 2 by omega, pow_add]]
      ring
    rw [← heq]; exact (hflow s hs.1).1
  refine ⟨hr_pos, isPosVec_iff.mpr fun i ↦ ?_⟩
  let φu : ℝ → ℝ := fun s ↦
    r s * (Aᵀ.toEuclideanLin
      (A.toEuclideanLin (hadamardPowNat (polarParam (r s) (u s)) L) - b)) i *
      r s ^ (L - 1) * u s i ^ (L - 2) -
    r s * ⟪u s, gradFactorizedLoss A b L (polarParam (r s) (u s))⟫_ℝ
  have hφu_cont : ContinuousOn φu (Icc 0 t) := by
    have hgrad_cont : ContinuousOn
        (fun s ↦ gradFactorizedLoss A b L (polarParam (r s) (u s))) (Icc 0 t) :=
      continuousOn_euclidean fun j ↦
        ((continuousOn_euclidean_coord hw_cont j).mul
          ((continuousOn_euclidean_coord hpol_cont j).pow (L - 1))).congr
          fun s _ ↦ gradFactorizedLoss_apply A b L (polarParam (r s) (u s)) j
    exact (((hr_cont.mul (continuousOn_euclidean_coord hw_cont i)).mul
      (hr_cont.pow (L - 1))).mul ((continuousOn_euclidean_coord hu_cont i).pow (L - 2))).sub
      (hr_cont.mul (hu_cont.inner hgrad_cont))
  refine pos_of_hasDerivAt_linear (f := fun s ↦ u s i) ht (hu0 i) hφu_cont fun s hs ↦ ?_
  have heq : (-(1 : ℝ) • gradWnLossU A b L (r s) (u s)) i = -φu s * u s i := by
    simp only [PiLp.smul_apply, smul_eq_mul, neg_mul, one_mul, gradWnLossU_def, projU_apply,
      hunorm s hs.1, div_one, one_pow, PiLp.sub_apply, gradFactorizedLoss_apply,
      polarParam_apply, φu]
    rw [mul_pow, show L - 1 = (L - 2) + 1 by omega, pow_succ]; ring
  rw [← heq]; exact hasDerivAt_euclidean_coord (hflow s hs.1).2 i

/-- Conservation of the weight-normalized flow invariant
$h_{\tilde{\eta}}(r(t), \mathbf{u}(t)) = h_{\tilde{\eta}}(r(0), \mathbf{u}(0))$ for all $t \ge 0$
under constant learning rates $(\eta_r, \eta_{\mathbf{u}}) = (\tilde{\eta}, 1)$. -/
theorem inv_proj_constant_rate {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {L : ℕ} (hL : 1 ≤ L)
    {ηtilde : ℝ} (hη : 0 < ηtilde)
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L (fun _ ↦ ηtilde) (fun _ ↦ 1) r u)
    (hu0 : ‖u 0‖ = 1)
    (hu : ∀ t ≥ (0 : ℝ), isPosVec (u t)) :
    ∀ t ≥ (0 : ℝ), wnInvariant A L ηtilde (r t) (u t) = wnInvariant A L ηtilde (r 0) (u 0) := by
  have hunorm := norm_eq_one_of_isWnGradientFlow hflow hu0
  rw [isWnGradientFlow_def] at hflow; simp only [isPosVec_iff] at hu
  have hη_ne : ηtilde ≠ 0 := ne_of_gt hη
  intro t ht
  have hr_cont : ContinuousOn r (Icc 0 t) :=
    fun s hs ↦ (hflow s hs.1).1.continuousAt.continuousWithinAt
  have hu_cont : ContinuousOn u (Icc 0 t) :=
    fun s hs ↦ (hflow s hs.1).2.continuousAt.continuousWithinAt
  by_cases hL2 : L = 2
  · subst hL2
    have hcont : ContinuousOn (fun s ↦ wnInvariant A 2 ηtilde (r s) (u s)) (Icc 0 t) := by
      simp only [wnInvariant_two]
      exact (subProjA A).continuous_of_finiteDimensional.comp_continuousOn
        (continuousOn_vecLog
          ((Real.continuous_exp.comp_continuousOn ((hr_cont.pow 2).div_const _)).smul hu_cont)
          fun s hs i ↦ mul_pos (Real.exp_pos _) (hu s hs.1 i))
    refine eq_of_continuousOn_of_hasDerivAt_Ioo_vec ht hcont fun s hs ↦ ?_
    have hs0 : 0 ≤ s := le_of_lt hs.1
    let g_s := gradFactorizedLoss A b 2 (polarParam (r s) (u s))
    let w_s := Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (polarParam (r s) (u s)) 2) - b)
    have hr_d : HasDerivAt r (-ηtilde * ⟪u s, g_s⟫_ℝ) s := by
      simpa [gradWnLossR_def, hunorm s hs0, g_s] using (hflow s hs0).1
    have hu_d : HasDerivAt u (-r s • g_s + (r s * ⟪u s, g_s⟫_ℝ) • u s) s := by
      convert (hflow s hs0).2 using 1
      simp only [gradWnLossU_def, projU_apply, hunorm s hs0, div_one, one_pow, g_s]; module
    have hinner_d : HasDerivAt
        (fun τ ↦ vecLog (Real.exp (r τ ^ 2 / (2 * ηtilde)) • u τ)) ((-r s ^ 2) • w_s) s := by
      refine hasDerivAt_euclidean fun i ↦ ?_
      have husi : 0 < u s i := hu s hs0 i
      have hfun : (fun τ ↦ vecLog (Real.exp (r τ ^ 2 / (2 * ηtilde)) • u τ) i) =
          (fun τ ↦ Real.log (Real.exp (r τ ^ 2 / (2 * ηtilde)) * u τ i)) := by ext τ; simp
      rw [hfun]
      have hsq : HasDerivAt (fun τ ↦ r τ ^ 2 / (2 * ηtilde))
          (2 * r s * (-ηtilde * ⟪u s, g_s⟫_ℝ) / (2 * ηtilde)) s := by
        simpa [Nat.add_sub_cancel] using (hr_d.fun_pow 2).div_const (2 * ηtilde)
      have heq : (Real.exp (r s ^ 2 / (2 * ηtilde)) *
          (2 * r s * (-ηtilde * ⟪u s, g_s⟫_ℝ) / (2 * ηtilde)) * u s i +
          Real.exp (r s ^ 2 / (2 * ηtilde)) *
          (-r s * g_s i + r s * ⟪u s, g_s⟫_ℝ * u s i)) /
          (Real.exp (r s ^ 2 / (2 * ηtilde)) * u s i) = ((-r s ^ 2) • w_s) i := by
        simp only [PiLp.smul_apply, smul_eq_mul, g_s, gradFactorizedLoss_apply, polarParam_apply,
          hunorm s hs0, div_one, w_s]
        have hexp_ne : Real.exp (r s ^ 2 / (2 * ηtilde)) ≠ 0 := Real.exp_ne_zero _
        have hui_ne : u s i ≠ 0 := ne_of_gt husi
        change (Real.exp (r s ^ 2 / (2 * ηtilde)) *
            (2 * r s * (-ηtilde * ⟪u s, g_s⟫_ℝ) / (2 * ηtilde)) * u s i +
            Real.exp (r s ^ 2 / (2 * ηtilde)) *
            (-r s * (w_s i * (r s * u s i) ^ (1 : ℕ)) + r s * ⟪u s, g_s⟫_ℝ * u s i)) /
            (Real.exp (r s ^ 2 / (2 * ηtilde)) * u s i) = -r s ^ 2 * w_s i
        rw [pow_one]; field_simp [hη_ne, hexp_ne, hui_ne]; ring
      rw [← heq]
      exact (hsq.exp.mul (hasDerivAt_euclidean_coord hu_d i)).log
        (ne_of_gt (mul_pos (Real.exp_pos _) husi))
    have hsub := hasDerivAt_sub_projA_comp A hinner_d
    rw [sub_projA_smul_eq_zero] at hsub; simpa only [wnInvariant_two] using hsub
  · let p : ℝ := (2 : ℝ) - (L : ℝ)
    have hcont : ContinuousOn (fun s ↦ wnInvariant A L ηtilde (r s) (u s)) (Icc 0 t) := by
      simp only [wnInvariant_ne_two A hL2]
      exact (subProjA A).continuous_of_finiteDimensional.comp_continuousOn
        ((Real.continuous_exp.comp_continuousOn
          ((continuousOn_const.mul (hr_cont.pow 2)).div_const _)).smul
          (continuousOn_hadamardPowReal hu_cont (fun s hs ↦ hu s hs.1) p))
    refine eq_of_continuousOn_of_hasDerivAt_Ioo_vec ht hcont fun s hs ↦ ?_
    have hs0 : 0 ≤ s := le_of_lt hs.1
    let g_s := gradFactorizedLoss A b L (polarParam (r s) (u s))
    let w_s := Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (polarParam (r s) (u s)) L) - b)
    have hr_d : HasDerivAt r (-ηtilde * ⟪u s, g_s⟫_ℝ) s := by
      simpa [gradWnLossR_def, hunorm s hs0, g_s] using (hflow s hs0).1
    have hu_d : HasDerivAt u (-r s • g_s + (r s * ⟪u s, g_s⟫_ℝ) • u s) s := by
      convert (hflow s hs0).2 using 1
      simp only [gradWnLossU_def, projU_apply, hunorm s hs0, div_one, one_pow, g_s]; module
    let E_s := Real.exp (p * r s ^ 2 / (2 * ηtilde))
    have hinner_d : HasDerivAt
        (fun τ ↦ Real.exp (p * r τ ^ 2 / (2 * ηtilde)) • hadamardPowReal (u τ) p)
        ((-E_s * p * r s * r s ^ (L - 1)) • w_s) s := by
      refine hasDerivAt_euclidean fun i ↦ ?_
      have husi : 0 < u s i := hu s hs0 i
      have hfun : (fun τ ↦
            (Real.exp (p * r τ ^ 2 / (2 * ηtilde)) • hadamardPowReal (u τ) p) i) =
          (fun τ ↦ Real.exp (p * r τ ^ 2 / (2 * ηtilde)) * u τ i ^ p) := by ext τ; simp
      rw [hfun]
      have harg : HasDerivAt (fun τ ↦ p * r τ ^ 2 / (2 * ηtilde))
          (p * (2 * r s * (-ηtilde * ⟪u s, g_s⟫_ℝ)) / (2 * ηtilde)) s := by
        simpa [Nat.add_sub_cancel] using ((hr_d.fun_pow 2).const_mul p).div_const (2 * ηtilde)
      have heq : E_s * (p * (2 * r s * (-ηtilde * ⟪u s, g_s⟫_ℝ)) / (2 * ηtilde)) * u s i ^ p +
          E_s * (p * u s i ^ (p - 1) * (-r s * g_s i + r s * ⟪u s, g_s⟫_ℝ * u s i)) =
          ((-E_s * p * r s * r s ^ (L - 1)) • w_s) i := by
        simp only [PiLp.smul_apply, smul_eq_mul, g_s, gradFactorizedLoss_apply, polarParam_apply,
          hunorm s hs0, div_one, w_s]
        rw [mul_pow, ← Real.rpow_natCast (u s i), Nat.cast_sub hL, Nat.cast_one]
        have hcancel0 : u s i ^ (p - 1) * u s i ^ ((L : ℝ) - 1) = 1 := by
          rw [← Real.rpow_add husi, show (p - 1) + ((L : ℝ) - 1) = 0 by simp only [p]; ring,
            Real.rpow_zero]
        have hcancel1 : u s i ^ (p - 1) * u s i = u s i ^ p := by
          conv_lhs => rhs; rw [← Real.rpow_one (u s i)]
          rw [← Real.rpow_add husi, show (p - 1) + (1 : ℝ) = p by ring]
        calc E_s * (p * (2 * r s * (-ηtilde * ⟪u s, g_s⟫_ℝ)) / (2 * ηtilde)) * u s i ^ p +
              E_s * (p * u s i ^ (p - 1) *
                (-r s * (w_s i * (r s ^ (L - 1) * u s i ^ ((L : ℝ) - 1))) +
                  r s * ⟪u s, g_s⟫_ℝ * u s i))
            = E_s * (p * (2 * r s * (-ηtilde * ⟪u s, g_s⟫_ℝ)) / (2 * ηtilde)) * u s i ^ p +
                E_s * (-p * r s * r s ^ (L - 1) * w_s i *
                  (u s i ^ (p - 1) * u s i ^ ((L : ℝ) - 1)) +
                  p * r s * ⟪u s, g_s⟫_ℝ * (u s i ^ (p - 1) * u s i)) := by ring
          _ = E_s * (p * (2 * r s * (-ηtilde * ⟪u s, g_s⟫_ℝ)) / (2 * ηtilde)) * u s i ^ p +
                E_s * (-p * r s * r s ^ (L - 1) * w_s i +
                  p * r s * ⟪u s, g_s⟫_ℝ * u s i ^ p) := by rw [hcancel0, hcancel1, mul_one]
          _ = -E_s * p * r s * r s ^ (L - 1) * w_s i := by field_simp [hη_ne]; ring
      rw [← heq]
      have hu_d_i : HasDerivAt (fun τ ↦ u τ i) (-r s * g_s i + r s * ⟪u s, g_s⟫_ℝ * u s i) s := by
        simpa using hasDerivAt_euclidean_coord hu_d i
      exact harg.exp.mul ((hu_d_i.rpow_const (Or.inl (ne_of_gt husi))).congr_deriv (by ring))
    have hsub := hasDerivAt_sub_projA_comp A hinner_d
    rw [sub_projA_smul_eq_zero] at hsub; simpa only [wnInvariant_ne_two A hL2] using hsub

private lemma wnInvariant_one_eq_init {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {ηtilde : ℝ} (hη : 0 < ηtilde)
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b 1 (fun _ ↦ ηtilde) (fun _ ↦ 1) r u)
    (hu0 : ‖u 0‖ = 1) :
    ∀ t ≥ (0 : ℝ),
      subProjA A (Real.exp (r t ^ 2 / (2 * ηtilde)) • u t) =
        subProjA A (Real.exp (r 0 ^ 2 / (2 * ηtilde)) • u 0) := by
  have hunorm := norm_eq_one_of_isWnGradientFlow hflow hu0
  rw [isWnGradientFlow_def] at hflow
  intro t ht
  have hr_cont : ContinuousOn r (Icc 0 t) :=
    fun s hs ↦ (hflow s hs.1).1.continuousAt.continuousWithinAt
  have hu_cont : ContinuousOn u (Icc 0 t) :=
    fun s hs ↦ (hflow s hs.1).2.continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun s ↦ subProjA A (Real.exp (r s ^ 2 / (2 * ηtilde)) • u s))
      (Icc 0 t) :=
    (subProjA A).continuous_of_finiteDimensional.comp_continuousOn
      ((Real.continuous_exp.comp_continuousOn ((hr_cont.pow 2).div_const _)).smul hu_cont)
  refine eq_of_continuousOn_of_hasDerivAt_Ioo_vec ht hcont fun s hs ↦ ?_
  have hs0 : 0 ≤ s := le_of_lt hs.1
  let w_s :=
    Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (polarParam (r s) (u s)) 1) - b)
  have hgw : gradFactorizedLoss A b 1 (polarParam (r s) (u s)) = w_s := by
    ext i
    dsimp only [w_s]
    rw [gradFactorizedLoss_apply, Nat.sub_self, pow_zero, mul_one]
  have hr_d : HasDerivAt r (-ηtilde * ⟪u s, w_s⟫_ℝ) s := by
    simpa [gradWnLossR_def, hunorm s hs0, hgw] using (hflow s hs0).1
  have hu_d : HasDerivAt u (-r s • w_s + (r s * ⟪u s, w_s⟫_ℝ) • u s) s := by
    convert (hflow s hs0).2 using 1
    simp only [gradWnLossU_def, projU_apply, hunorm s hs0, div_one, one_pow, hgw]
    module
  let E_s : ℝ := Real.exp (r s ^ 2 / (2 * ηtilde))
  have hE_d : HasDerivAt (fun τ ↦ Real.exp (r τ ^ 2 / (2 * ηtilde)))
      (E_s * (2 * r s * (-ηtilde * ⟪u s, w_s⟫_ℝ) / (2 * ηtilde))) s := by
    have hsq : HasDerivAt (fun τ ↦ r τ ^ 2 / (2 * ηtilde))
        (2 * r s * (-ηtilde * ⟪u s, w_s⟫_ℝ) / (2 * ηtilde)) s := by
      simpa [Nat.add_sub_cancel] using (hr_d.fun_pow 2).div_const (2 * ηtilde)
    exact hsq.exp
  have hsmul_d : HasDerivAt (fun τ ↦ Real.exp (r τ ^ 2 / (2 * ηtilde)) • u τ)
      ((-E_s * r s) • w_s) s := by
    have hm := hE_d.smul hu_d
    convert hm using 1
    have hcoeff : E_s * (2 * r s * (-ηtilde * ⟪u s, w_s⟫_ℝ) / (2 * ηtilde)) =
        -E_s * r s * ⟪u s, w_s⟫_ℝ := by
      field_simp [hη.ne']
    rw [hcoeff]
    module
  have hsub := hasDerivAt_sub_projA_comp A hsmul_d
  rwa [sub_projA_smul_eq_zero] at hsub

end WnInvariant

/-! ### Comparison Between Unnormalized and Weight-Normalized Invariants -/

section InvariantComparison

/-- Finite-time identity expressing
$(\mathbf{I} - \mathbf{A}^\dagger\mathbf{A})\log(\mathbf{x}_{\mathrm{WN}})$ for $L = 2$ in terms
of the conserved quantity $h_{\tilde{\eta}}$ and the rescaling factor $\gamma(r_0, r)$. -/
theorem sub_projA_vecLog_polarParam_eq {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {ηtilde r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r)
    {u₀ u : EuclideanSpace ℝ (Fin N)} (hu₀ : isPosVec u₀) (hu : isPosVec u)
    (hu₀_norm : ‖u₀‖ = 1) (hu_norm : ‖u‖ = 1)
    (hinv : wnInvariant A 2 ηtilde r u = wnInvariant A 2 ηtilde r₀ u₀) :
    ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
        (vecLog (polarParam r u)) =
      ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
        (vecLog (rescalingFactor ηtilde r₀ r • polarParam r₀ u₀)) := by
  rw [isPosVec_iff] at hu₀ hu
  have hvec_r : vecLog (polarParam r u) =
      vecLog (Real.exp (r ^ 2 / (2 * ηtilde)) • u) +
        (Real.log r - r ^ 2 / (2 * ηtilde)) • onesVec N := by
    ext i
    simp only [vecLog_apply, polarParam_apply, hu_norm, div_one, PiLp.add_apply, PiLp.smul_apply,
      onesVec_apply, smul_eq_mul, mul_one]
    rw [Real.log_mul (ne_of_gt hr) (ne_of_gt (hu i)),
      Real.log_mul (Real.exp_ne_zero _) (ne_of_gt (hu i)), Real.log_exp]; ring
  have hvec_r₀ : vecLog (Real.exp (r₀ ^ 2 / (2 * ηtilde)) • u₀) +
      (Real.log r - r ^ 2 / (2 * ηtilde)) • onesVec N =
      vecLog (rescalingFactor ηtilde r₀ r • polarParam r₀ u₀) := by
    ext i
    simp only [vecLog_apply, polarParam_apply, hu₀_norm, div_one, PiLp.add_apply, PiLp.smul_apply,
      onesVec_apply, smul_eq_mul, mul_one, rescalingFactor_def]
    rw [show (r / r₀) * Real.exp ((r₀ ^ 2 - r ^ 2) / (2 * ηtilde)) * (r₀ * u₀ i) =
          r * Real.exp ((r₀ ^ 2 - r ^ 2) / (2 * ηtilde)) * u₀ i by field_simp [ne_of_gt hr₀],
      Real.log_mul (Real.exp_ne_zero _) (ne_of_gt (hu₀ i)),
      Real.log_mul (mul_ne_zero (ne_of_gt hr) (Real.exp_ne_zero _)) (ne_of_gt (hu₀ i)),
      Real.log_mul (ne_of_gt hr) (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]; ring
  rw [hvec_r, map_add, ← wnInvariant_two, hinv, wnInvariant_two, ← map_add, hvec_r₀]

/-- Finite-time identity expressing
$(\mathbf{I} - \mathbf{A}^\dagger\mathbf{A})\mathbf{x}_{\mathrm{WN}}^{\odot (2 - L)}$ for
$L \neq 2$ in terms of the conserved quantity $h_{\tilde{\eta}}$ and the rescaling factor
$\gamma(r_0, r)$. -/
theorem sub_projA_hadamardPowReal_polarParam_eq {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {L : ℕ} (hL : L ≠ 2) {ηtilde r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r)
    {u₀ u : EuclideanSpace ℝ (Fin N)} (hu₀ : isPosVec u₀) (hu : isPosVec u)
    (hu₀_norm : ‖u₀‖ = 1) (hu_norm : ‖u‖ = 1)
    (hinv : wnInvariant A L ηtilde r u = wnInvariant A L ηtilde r₀ u₀) :
    ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
        (hadamardPowReal (polarParam r u) ((2 : ℝ) - (L : ℝ))) =
      ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
        (hadamardPowReal (rescalingFactor ηtilde r₀ r • polarParam r₀ u₀) ((2 : ℝ) - (L : ℝ))) := by
  rw [isPosVec_iff] at hu₀ hu; let p : ℝ := (2 : ℝ) - (L : ℝ)
  have hvec_r : hadamardPowReal (polarParam r u) p =
      (r ^ p * Real.exp (-p * r ^ 2 / (2 * ηtilde))) •
        (Real.exp (p * r ^ 2 / (2 * ηtilde)) • hadamardPowReal u p) := by
    ext i
    simp only [hadamardPowReal_apply, polarParam_apply, hu_norm, div_one, PiLp.smul_apply,
      smul_eq_mul]
    rw [Real.mul_rpow (le_of_lt hr) (le_of_lt (hu i))]
    have hexp : Real.exp (-p * r ^ 2 / (2 * ηtilde)) * Real.exp (p * r ^ 2 / (2 * ηtilde)) = 1 := by
      rw [← Real.exp_add, show (-p * r ^ 2 / (2 * ηtilde)) + (p * r ^ 2 / (2 * ηtilde)) = 0 by ring,
        Real.exp_zero]
    calc r ^ p * u i ^ p = r ^ p * (Real.exp (-p * r ^ 2 / (2 * ηtilde)) *
          Real.exp (p * r ^ 2 / (2 * ηtilde))) * u i ^ p := by rw [hexp, mul_one]
      _ = r ^ p * Real.exp (-p * r ^ 2 / (2 * ηtilde)) *
            (Real.exp (p * r ^ 2 / (2 * ηtilde)) * u i ^ p) := by ring
  have hvec_r₀ : (r ^ p * Real.exp (-p * r ^ 2 / (2 * ηtilde))) •
      (Real.exp (p * r₀ ^ 2 / (2 * ηtilde)) • hadamardPowReal u₀ p) =
      hadamardPowReal (rescalingFactor ηtilde r₀ r • polarParam r₀ u₀) p := by
    ext i
    simp only [hadamardPowReal_apply, polarParam_apply, hu₀_norm, div_one, PiLp.smul_apply,
      smul_eq_mul, rescalingFactor_def]
    rw [Real.mul_rpow (le_of_lt (mul_pos (div_pos hr hr₀) (Real.exp_pos _)))
        (le_of_lt (mul_pos hr₀ (hu₀ i))),
      Real.mul_rpow (le_of_lt (div_pos hr hr₀)) (le_of_lt (Real.exp_pos _)),
      Real.div_rpow (le_of_lt hr) (le_of_lt hr₀), Real.mul_rpow (le_of_lt hr₀) (le_of_lt (hu₀ i)),
      ← Real.exp_mul]
    have hr₀p_ne : r₀ ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr₀ p)
    have hexp_eq : Real.exp (-p * r ^ 2 / (2 * ηtilde)) * Real.exp (p * r₀ ^ 2 / (2 * ηtilde)) =
        Real.exp ((r₀ ^ 2 - r ^ 2) / (2 * ηtilde) * p) := by rw [← Real.exp_add]; congr 1; ring
    calc r ^ p * Real.exp (-p * r ^ 2 / (2 * ηtilde)) *
          (Real.exp (p * r₀ ^ 2 / (2 * ηtilde)) * u₀ i ^ p)
        = r ^ p * Real.exp ((r₀ ^ 2 - r ^ 2) / (2 * ηtilde) * p) * u₀ i ^ p := by
          rw [mul_assoc (r ^ p), ← mul_assoc (Real.exp _), hexp_eq]; ring
      _ = r ^ p / r₀ ^ p * Real.exp ((r₀ ^ 2 - r ^ 2) / (2 * ηtilde) * p) *
            (r₀ ^ p * u₀ i ^ p) := by field_simp [hr₀p_ne]
  rw [hvec_r, map_smul, ← wnInvariant_ne_two A hL, hinv, wnInvariant_ne_two A hL, ← map_smul,
    hvec_r₀]

/-- Invariant comparison between unnormalized gradient flow $\mathbf{x}(t)$ and
weight-normalized gradient flow $\mathbf{x}_{\mathrm{WN}}(t) =
\frac{r(t)}{\|\mathbf{u}(t)\|_2}\mathbf{u}(t)$ as $t \to \infty$. -/
theorem invariant_compare_1 {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {L : ℕ} (hL : 1 ≤ L)
    {ηtilde : ℝ} (hη : 0 < ηtilde)
    {x : ℝ → EuclideanSpace ℝ (Fin N)} (hx : IsUnnormGradientFlow A b L x)
    (hx0 : 2 ≤ L → isPosVec (x 0))
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L (fun _ ↦ ηtilde) (fun _ ↦ 1) r u)
    (hr0 : 0 < r 0) (hu0 : isPosVec (u 0)) (hu0_norm : ‖u 0‖ = 1)
    {rinf : ℝ} (hr_lim : Filter.Tendsto r Filter.atTop (nhds rinf)) (hrinf : rinf ≠ 0) :
    (L = 2 →
      Filter.Tendsto
        (fun t ↦
          ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
            (vecLog (x t)))
        Filter.atTop
        (nhds
          (((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
            (vecLog (x 0)))) ∧
      Filter.Tendsto
        (fun t ↦
          ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
            (vecLog (polarParam (r t) (u t))))
        Filter.atTop
        (nhds
          (((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
            (vecLog (rescalingFactor ηtilde (r 0) rinf • polarParam (r 0) (u 0)))))) ∧
    (L ≠ 2 →
      Filter.Tendsto
        (fun t ↦
          ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
            (hadamardPowReal (x t) ((2 : ℝ) - (L : ℝ))))
        Filter.atTop
        (nhds
          (((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
            (hadamardPowReal (x 0) ((2 : ℝ) - (L : ℝ))))) ∧
      Filter.Tendsto
        (fun t ↦
          ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
            (hadamardPowReal (polarParam (r t) (u t)) ((2 : ℝ) - (L : ℝ))))
        Filter.atTop
        (nhds
          (((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
            (hadamardPowReal (rescalingFactor ηtilde (r 0) rinf • polarParam (r 0) (u 0))
              ((2 : ℝ) - (L : ℝ)))))) := by
  by_cases hL1 : L = 1
  · subst hL1
    have hunorm := norm_eq_one_of_isWnGradientFlow hflow hu0_norm
    have hwn_one := wnInvariant_one_eq_init hη hflow hu0_norm
    have hx_sub : ∀ t ≥ (0 : ℝ), subProjA A (x t) = subProjA A (x 0) := by
      rw [isUnnormGradientFlow_def] at hx
      intro t ht
      have hx_cont : ContinuousOn x (Icc 0 t) :=
        fun s hs ↦ (hx s hs.1).continuousAt.continuousWithinAt
      have hcont : ContinuousOn (fun s ↦ subProjA A (x s)) (Icc 0 t) :=
        (subProjA A).continuous_of_finiteDimensional.comp_continuousOn hx_cont
      refine eq_of_continuousOn_of_hasDerivAt_Ioo_vec ht hcont fun s hs ↦ ?_
      have hs0 : 0 ≤ s := le_of_lt hs.1
      have hgrad : -gradFactorizedLoss A b 1 (x s) =
          (-1 : ℝ) •
            Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x s) 1) - b) := by
        ext i
        rw [PiLp.neg_apply, gradFactorizedLoss_apply, Nat.sub_self, pow_zero, mul_one,
          PiLp.smul_apply, smul_eq_mul, neg_one_mul]
      have hderiv : HasDerivAt x
          ((-1 : ℝ) •
            Aᵀ.toEuclideanLin (A.toEuclideanLin (hadamardPowNat (x s) 1) - b)) s :=
        hgrad ▸ hx s hs0
      have hsub := hasDerivAt_sub_projA_comp A hderiv
      rwa [sub_projA_smul_eq_zero] at hsub
    have heq_pol : ∀ t ≥ (0 : ℝ),
        subProjA A (polarParam (r t) (u t)) =
          subProjA A (rescalingFactor ηtilde (r 0) (r t) • polarParam (r 0) (u 0)) := by
      intro t ht
      have hvec_t : polarParam (r t) (u t) =
          (r t * Real.exp (-r t ^ 2 / (2 * ηtilde))) •
            (Real.exp (r t ^ 2 / (2 * ηtilde)) • u t) := by
        rw [polarParam_def, hunorm t ht, div_one, smul_smul]
        congr 1
        rw [mul_assoc, ← Real.exp_add]
        have hexp0 : -r t ^ 2 / (2 * ηtilde) + r t ^ 2 / (2 * ηtilde) = 0 := by ring
        rw [hexp0, Real.exp_zero, mul_one]
      have hvec_0 :
          (r t * Real.exp (-r t ^ 2 / (2 * ηtilde))) •
            (Real.exp (r 0 ^ 2 / (2 * ηtilde)) • u 0) =
            rescalingFactor ηtilde (r 0) (r t) • polarParam (r 0) (u 0) := by
        rw [polarParam_def, hu0_norm, div_one, rescalingFactor_def, smul_smul, smul_smul]
        congr 1
        rw [mul_assoc, ← Real.exp_add]
        have hexp_eq : -r t ^ 2 / (2 * ηtilde) + r 0 ^ 2 / (2 * ηtilde) =
            (r 0 ^ 2 - r t ^ 2) / (2 * ηtilde) := by ring
        rw [hexp_eq]
        calc r t * Real.exp ((r 0 ^ 2 - r t ^ 2) / (2 * ηtilde))
            = (r t / r 0 * r 0) * Real.exp ((r 0 ^ 2 - r t ^ 2) / (2 * ηtilde)) := by
              rw [div_mul_cancel₀ _ hr0.ne']
          _ = ((r t / r 0) * Real.exp ((r 0 ^ 2 - r t ^ 2) / (2 * ηtilde))) * r 0 := by ring
      rw [hvec_t, map_smul, hwn_one t ht, ← map_smul, hvec_0]
    have hpow1 : ∀ z : EuclideanSpace ℝ (Fin N),
        hadamardPowReal z ((2 : ℝ) - ((1 : ℕ) : ℝ)) = z := fun z ↦ by
      rw [Nat.cast_one, show (2 : ℝ) - (1 : ℝ) = 1 by ring]
      ext i
      rw [hadamardPowReal_apply, Real.rpow_one]
    constructor
    · intro h12; exact absurd h12 (by decide)
    · intro _
      simp_rw [hpow1]
      refine ⟨?_, ?_⟩
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
        exact (hx_sub t ht).symm
      · have hγ_cont : Continuous (fun y : ℝ ↦ rescalingFactor ηtilde (r 0) y) := by
          simp only [rescalingFactor_def]; fun_prop
        have hcont_pol : Continuous (fun y : ℝ ↦
            subProjA A (rescalingFactor ηtilde (r 0) y • polarParam (r 0) (u 0))) :=
          (subProjA A).continuous_of_finiteDimensional.comp (hγ_cont.smul continuous_const)
        refine ((hcont_pol.tendsto rinf).comp hr_lim).congr' ?_
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
        exact (heq_pol t ht).symm
  · have hL2' : 2 ≤ L := by omega
    have hx_inv := inv_proj_original hL hx (isPosVec_of_isUnnormGradientFlow hL2' hx (hx0 hL2'))
    have hunorm := norm_eq_one_of_isWnGradientFlow hflow hu0_norm
    have hru_pos := pos_r_and_isPosVec_u_of_isWnGradientFlow hL2' hflow hr0 hu0 hu0_norm
    have hwn_inv := inv_proj_constant_rate hL hη hflow hu0_norm
      (fun t ht ↦ (hru_pos t ht).2)
    have hrinf_pos : 0 < rinf := lt_of_le_of_ne (ge_of_tendsto hr_lim
      (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht; exact le_of_lt (hru_pos t ht).1))
      hrinf.symm
    obtain ⟨hγ_tendsto, hγinf_pos⟩ :=
      rescalingFactor_tendsto (ηtilde := ηtilde) hr0 hrinf_pos hr_lim
    have hpol0_pos : ∀ i, 0 < polarParam (r 0) (u 0) i := fun i ↦ by
      simp [polarParam_apply, hu0_norm, mul_pos hr0 (isPosVec_iff.mp hu0 i)]
    constructor
    · intro hL2; subst hL2
      have h1 : Filter.Tendsto (fun t ↦ subProjA A (vecLog (x t))) Filter.atTop
          (nhds (subProjA A (vecLog (x 0)))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
        simpa [unnormInvariant_two] using (hx_inv t ht).symm
      refine ⟨h1, ?_⟩
      have hev : ∀ᶠ t in Filter.atTop, subProjA A (vecLog (polarParam (r t) (u t))) =
          subProjA A (vecLog (rescalingFactor ηtilde (r 0) (r t) • polarParam (r 0) (u 0))) := by
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
        exact sub_projA_vecLog_polarParam_eq A hr0 (hru_pos t ht).1 hu0 (hru_pos t ht).2
          hu0_norm (hunorm t ht) (hwn_inv t ht)
      refine Filter.Tendsto.congr' (hev.mono fun _ h ↦ h.symm)
        (((subProjA A).continuous_of_finiteDimensional.tendsto _).comp
          (tendsto_euclidean fun i ↦ ?_))
      simpa only [Function.comp_def, vecLog_apply, PiLp.smul_apply, smul_eq_mul] using
        (Real.continuousAt_log (ne_of_gt (mul_pos hγinf_pos (hpol0_pos i)))).tendsto.comp
          (hγ_tendsto.mul_const _)
    · intro hL2; let p : ℝ := (2 : ℝ) - (L : ℝ)
      have h1 : Filter.Tendsto (fun t ↦ subProjA A (hadamardPowReal (x t) p)) Filter.atTop
          (nhds (subProjA A (hadamardPowReal (x 0) p))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
        simpa [unnormInvariant_ne_two A hL2, p] using (hx_inv t ht).symm
      refine ⟨h1, ?_⟩
      have hev : ∀ᶠ t in Filter.atTop,
          subProjA A (hadamardPowReal (polarParam (r t) (u t)) p) =
          subProjA A
            (hadamardPowReal
              (rescalingFactor ηtilde (r 0) (r t) • polarParam (r 0) (u 0)) p) := by
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
        exact sub_projA_hadamardPowReal_polarParam_eq A hL2 hr0 (hru_pos t ht).1 hu0
          (hru_pos t ht).2 hu0_norm (hunorm t ht) (hwn_inv t ht)
      refine Filter.Tendsto.congr' (hev.mono fun _ h ↦ h.symm)
        (((subProjA A).continuous_of_finiteDimensional.tendsto _).comp
          (tendsto_euclidean fun i ↦ ?_))
      simpa only [Function.comp_def, hadamardPowReal_apply, PiLp.smul_apply, smul_eq_mul, p] using
        (Real.continuousAt_rpow_const _ _
          (Or.inl (ne_of_gt (mul_pos hγinf_pos (hpol0_pos i))))).tendsto.comp
          (hγ_tendsto.mul_const _)

end InvariantComparison

/-! ### Bounded Above Implies Bounded Below -/

section BoundedBelow

private lemma bounded_below_of_inner_invariant {N : ℕ} {L : ℕ} (hL : 2 ≤ L)
    {z : ℝ → EuclideanSpace ℝ (Fin N)} (hz_pos : ∀ t ≥ (0 : ℝ), isPosVec (z t))
    {B : ℝ} (hz_ub : ∀ t ≥ (0 : ℝ), ∀ i, z t i ≤ B) {v : EuclideanSpace ℝ (Fin N)}
    (hv_pos : isPosVec v)
    (hinner :
      (L = 2 → ∃ C : ℝ, ∀ t ≥ (0 : ℝ), C ≤ ⟪vecLog (z t), v⟫_ℝ) ∧
      (L ≠ 2 → ∃ C : ℝ, ∀ t ≥ (0 : ℝ),
        ⟪hadamardPowReal (z t) ((2 : ℝ) - (L : ℝ)), v⟫_ℝ ≤ C)) :
    ∃ c > 0, ∀ t ≥ (0 : ℝ), ∀ i, c ≤ z t i := by
  simp only [isPosVec_iff] at hz_pos hv_pos
  by_cases hN : Nonempty (Fin N)
  · have : Nonempty (Fin N) := hN
    by_cases hL2 : L = 2
    · subst hL2; obtain ⟨C, hC⟩ := hinner.1 rfl
      let c_coord : Fin N → ℝ := fun i ↦
        Real.exp ((C - ∑ j ∈ Finset.univ.erase i, Real.log B * v j) / v i)
      refine ⟨Finset.univ.inf' Finset.univ_nonempty c_coord,
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ Real.exp_pos _,
        fun t ht i ↦ (Finset.inf'_le c_coord (Finset.mem_univ i)).trans ?_⟩
      have hsum_ge : C ≤ Real.log (z t i) * v i +
          ∑ j ∈ Finset.univ.erase i, Real.log (z t j) * v j := by
        have h := hC t ht
        rw [PiLp.inner_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
        simpa [vecLog_apply, RCLike.inner_apply, conj_trivial, mul_comm] using h
      have hrest_le : ∑ j ∈ Finset.univ.erase i, Real.log (z t j) * v j ≤
          ∑ j ∈ Finset.univ.erase i, Real.log B * v j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (Real.log_le_log (hz_pos t ht j) (hz_ub t ht j)) (le_of_lt (hv_pos j))
      have hdiv_le :
          (C - ∑ j ∈ Finset.univ.erase i, Real.log B * v j) / v i ≤ Real.log (z t i) := by
        rw [div_le_iff₀ (hv_pos i)]; linarith
      exact (Real.exp_le_exp.mpr hdiv_le).trans_eq (Real.exp_log (hz_pos t ht i))
    · obtain ⟨C, hC⟩ := hinner.2 hL2
      let p : ℝ := (2 : ℝ) - (L : ℝ)
      have hp_neg : p < 0 := by
        have : (2 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 2 < L)
        simp only [p]; linarith
      let c_coord : Fin N → ℝ := fun i ↦
        (max 1 ((C - ∑ j ∈ Finset.univ.erase i, B ^ p * v j) / v i)) ^ (1 / p)
      refine ⟨Finset.univ.inf' Finset.univ_nonempty c_coord,
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
          Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _,
        fun t ht i ↦ (Finset.inf'_le c_coord (Finset.mem_univ i)).trans ?_⟩
      have hsum_le : z t i ^ p * v i + ∑ j ∈ Finset.univ.erase i, z t j ^ p * v j ≤ C := by
        have h := hC t ht
        rw [PiLp.inner_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
        simpa [hadamardPowReal_apply, RCLike.inner_apply, conj_trivial, mul_comm, p] using h
      have hrest_ge : ∑ j ∈ Finset.univ.erase i, B ^ p * v j ≤
          ∑ j ∈ Finset.univ.erase i, z t j ^ p * v j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (hz_pos t ht j) (hz_ub t ht j) (le_of_lt hp_neg))
          (le_of_lt (hv_pos j))
      have hdiv_le : z t i ^ p ≤ (C - ∑ j ∈ Finset.univ.erase i, B ^ p * v j) / v i := by
        rw [le_div_iff₀ (hv_pos i)]; linarith
      have hpow_le := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (hz_pos t ht i) p)
        (hdiv_le.trans (le_max_right (1 : ℝ) _)) (one_div_nonpos.mpr (le_of_lt hp_neg))
      rwa [← Real.rpow_mul (le_of_lt (hz_pos t ht i)), mul_one_div_cancel (ne_of_lt hp_neg),
        Real.rpow_one] at hpow_le
  · exact ⟨1, zero_lt_one, fun _ _ i ↦ False.elim (hN ⟨i⟩)⟩

/-- Uniform upper bounds on a positive unnormalized gradient flow trajectory imply uniform lower
bounds away from zero when $\ker(\mathbf{A})$ contains a strictly positive vector. -/
theorem bounded_above_implies_bounded_below_unnorm {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {L : ℕ} (hL : 2 ≤ L)
    {x : ℝ → EuclideanSpace ℝ (Fin N)} (hx : IsUnnormGradientFlow A b L x)
    (hx0 : isPosVec (x 0))
    (hv : ∃ v, isPosVec v ∧ A.toEuclideanLin v = 0)
    (hB : ∃ B > 0, ∀ t ≥ (0 : ℝ), ∀ i, x t i ≤ B) :
    ∃ c > 0, ∀ t ≥ (0 : ℝ), ∀ i, c ≤ x t i := by
  obtain ⟨v, hv_pos, hvA⟩ := hv; obtain ⟨B, _, hxB⟩ := hB
  have hx_pos := isPosVec_of_isUnnormGradientFlow hL hx hx0
  have hx_inv := inv_proj_original (by omega) hx hx_pos
  refine bounded_below_of_inner_invariant hL hx_pos hxB hv_pos ⟨?_, ?_⟩
  · intro hL2; subst hL2
    refine ⟨⟪vecLog (x 0), v⟫_ℝ, fun t ht ↦ ?_⟩
    have h := congrArg (fun z ↦ ⟪z, v⟫_ℝ) (hx_inv t ht)
    simp only [unnormInvariant_two, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left,
      inner_projA_eq_zero_of_mulVec_eq_zero A hvA, sub_zero] at h
    exact h.symm.le
  · intro hL2
    refine ⟨⟪hadamardPowReal (x 0) ((2 : ℝ) - (L : ℝ)), v⟫_ℝ, fun t ht ↦ ?_⟩
    have h := congrArg (fun z ↦ ⟪z, v⟫_ℝ) (hx_inv t ht)
    simp only [unnormInvariant_ne_two A hL2, LinearMap.sub_apply, LinearMap.id_apply,
      inner_sub_left, inner_projA_eq_zero_of_mulVec_eq_zero A hvA, sub_zero] at h
    exact h.le

/-- Uniform upper bounds on $\mathbf{x}(t)$ and $\mathbf{x}_{\mathrm{WN}}(t) =
\frac{r(t)}{\|\mathbf{u}(t)\|_2}\mathbf{u}(t)$ imply uniform lower bounds away from zero for
both trajectories when $\ker(\mathbf{A})$ contains a strictly positive vector. -/
theorem bounded_above_implies_bounded_below {M N : ℕ} {A : Matrix (Fin M) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin M)} {L : ℕ} (hL : 2 ≤ L)
    {ηtilde : ℝ} (hη : 0 < ηtilde)
    {x : ℝ → EuclideanSpace ℝ (Fin N)} (hx : IsUnnormGradientFlow A b L x)
    (hx0 : isPosVec (x 0))
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ (Fin N)}
    (hflow : IsWnGradientFlow A b L (fun _ ↦ ηtilde) (fun _ ↦ 1) r u)
    (hr0 : 0 < r 0) (hu0 : isPosVec (u 0)) (hu0_norm : ‖u 0‖ = 1)
    {rinf : ℝ} (hr_lim : Filter.Tendsto r Filter.atTop (nhds rinf)) (hrinf : rinf ≠ 0)
    (hv : ∃ v, isPosVec v ∧ A.toEuclideanLin v = 0)
    (hB : ∃ B > 0, ∀ t ≥ (0 : ℝ), (∀ i, x t i ≤ B) ∧ (∀ i, polarParam (r t) (u t) i ≤ B)) :
    ∃ c > 0, ∀ t ≥ (0 : ℝ), ∀ i, c ≤ x t i ∧ c ≤ polarParam (r t) (u t) i := by
  obtain ⟨v, hv_pos, hvA⟩ := hv; obtain ⟨B, hB_pos, hB_all⟩ := hB
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := bounded_above_implies_bounded_below_unnorm hL hx hx0
    ⟨v, hv_pos, hvA⟩ ⟨B, hB_pos, fun t ht i ↦ (hB_all t ht).1 i⟩
  have hunorm := norm_eq_one_of_isWnGradientFlow hflow hu0_norm
  have hru_pos := pos_r_and_isPosVec_u_of_isWnGradientFlow hL hflow hr0 hu0 hu0_norm
  have hwn_inv := inv_proj_constant_rate (by omega) hη hflow hu0_norm
    (fun t ht ↦ (hru_pos t ht).2)
  have hrinf_pos : 0 < rinf := lt_of_le_of_ne (ge_of_tendsto hr_lim
    (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht; exact le_of_lt (hru_pos t ht).1))
    hrinf.symm
  obtain ⟨hγ_tendsto, hγinf_pos⟩ := rescalingFactor_tendsto (ηtilde := ηtilde) hr0 hrinf_pos hr_lim
  obtain ⟨γmin, hγmin_pos, hγmin⟩ :
      ∃ γmin > 0, ∀ t ≥ (0 : ℝ), γmin ≤ rescalingFactor ηtilde (r 0) (r t) := by
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
      (hγ_tendsto.eventually (Ici_mem_nhds (half_lt_self hγinf_pos)))
    let T : ℝ := max 0 T₀
    have hγ_cont : ContinuousOn (fun t ↦ rescalingFactor ηtilde (r 0) (r t)) (Icc 0 T) := by
      have hr_cont : ContinuousOn r (Icc 0 T) :=
        fun s hs ↦ ((isWnGradientFlow_def A b L (fun _ ↦ ηtilde) (fun _ ↦ 1) r u).mp
          hflow s hs.1).1.continuousAt.continuousWithinAt
      have hcont : Continuous (fun y : ℝ ↦ rescalingFactor ηtilde (r 0) y) := by
        simp only [rescalingFactor_def]; fun_prop
      exact hcont.comp_continuousOn hr_cont
    obtain ⟨tstar, htstar, htstar_min⟩ :=
      (isCompact_Icc : IsCompact (Icc (0 : ℝ) T)).exists_isMinOn
        ⟨0, left_mem_Icc.mpr (le_max_left 0 T₀)⟩ hγ_cont
    have htstar_pos : 0 < rescalingFactor ηtilde (r 0) (r tstar) := by
      rw [rescalingFactor_def]
      exact mul_pos (div_pos (hru_pos tstar htstar.1).1 hr0) (Real.exp_pos _)
    refine ⟨min (rescalingFactor ηtilde (r 0) rinf / 2)
      (rescalingFactor ηtilde (r 0) (r tstar)),
      lt_min (half_pos hγinf_pos) htstar_pos, fun t ht ↦ ?_⟩
    rcases le_or_gt t T with htT | htT
    · exact (min_le_right _ _).trans (htstar_min ⟨ht, htT⟩)
    · exact (min_le_left _ _).trans (hT₀ t ((le_max_right 0 T₀).trans (le_of_lt htT)))
  have hxwn_pos : ∀ t ≥ (0 : ℝ), isPosVec (polarParam (r t) (u t)) := fun t ht ↦
    isPosVec_iff.mpr fun i ↦ by
      simp [polarParam_apply, hunorm t ht,
        mul_pos (hru_pos t ht).1 (isPosVec_iff.mp (hru_pos t ht).2 i)]
  have hv_pos' := isPosVec_iff.mp hv_pos
  have hxwn0_pos := isPosVec_iff.mp (hxwn_pos 0 le_rfl)
  have hinner_wn :
      (L = 2 → ∃ C : ℝ, ∀ t ≥ (0 : ℝ), C ≤ ⟪vecLog (polarParam (r t) (u t)), v⟫_ℝ) ∧
      (L ≠ 2 → ∃ C : ℝ, ∀ t ≥ (0 : ℝ),
        ⟪hadamardPowReal (polarParam (r t) (u t)) ((2 : ℝ) - (L : ℝ)), v⟫_ℝ ≤ C) := by
    refine ⟨fun hL2 ↦ ?_, fun hL2 ↦ ?_⟩
    · subst hL2
      refine ⟨⟪vecLog (γmin • polarParam (r 0) (u 0)), v⟫_ℝ, fun t ht ↦ ?_⟩
      have h := congrArg (fun z ↦ ⟪z, v⟫_ℝ)
        (sub_projA_vecLog_polarParam_eq A hr0 (hru_pos t ht).1 hu0 (hru_pos t ht).2
          hu0_norm (hunorm t ht) (hwn_inv t ht))
      simp only [LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left,
        inner_projA_eq_zero_of_mulVec_eq_zero A hvA, sub_zero] at h
      rw [h, PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [vecLog_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos hγmin_pos (hxwn0_pos i))
        (mul_le_mul_of_nonneg_right (hγmin t ht) (le_of_lt (hxwn0_pos i))))
        (le_of_lt (hv_pos' i))
    · let p : ℝ := (2 : ℝ) - (L : ℝ)
      have hp_neg : p < 0 := by
        have : (2 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 2 < L)
        simp only [p]; linarith
      refine ⟨⟪hadamardPowReal (γmin • polarParam (r 0) (u 0)) p, v⟫_ℝ, fun t ht ↦ ?_⟩
      have h := congrArg (fun z ↦ ⟪z, v⟫_ℝ)
        (sub_projA_hadamardPowReal_polarParam_eq A hL2 hr0 (hru_pos t ht).1 hu0 (hru_pos t ht).2
          hu0_norm (hunorm t ht) (hwn_inv t ht))
      simp only [LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left,
        inner_projA_eq_zero_of_mulVec_eq_zero A hvA, sub_zero] at h
      rw [h, PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [hadamardPowReal_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply,
        conj_trivial, p]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
        (mul_pos hγmin_pos (hxwn0_pos i))
        (mul_le_mul_of_nonneg_right (hγmin t ht) (le_of_lt (hxwn0_pos i))) (le_of_lt hp_neg))
        (le_of_lt (hv_pos' i))
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := bounded_below_of_inner_invariant hL hxwn_pos
    (fun t ht i ↦ (hB_all t ht).2 i) hv_pos hinner_wn
  exact ⟨min c₁ c₂, lt_min hc₁_pos hc₂_pos, fun t ht i ↦
    ⟨(min_le_left _ _).trans (hc₁ t ht i), (min_le_right _ _).trans (hc₂ t ht i)⟩⟩

end BoundedBelow

/-! ### Asymptotic Uniqueness -/

section Uniqueness

private lemma tendsto_inner_of_proj_agree {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin N)} {M_u M_w : ℝ}
    (hu_ub : ∀ t ≥ (0 : ℝ), ‖u t‖ ≤ M_u)
    (hPA : Filter.Tendsto (fun t ↦ projA A (u t)) Filter.atTop (nhds 0))
    {w : ℝ → EuclideanSpace ℝ (Fin N)} (hw_ub : ∀ t ≥ (0 : ℝ), ‖w t‖ ≤ M_w)
    (hproj_w : Filter.Tendsto (fun t ↦ subProjA A (w t)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t ↦ ⟪u t, w t⟫_ℝ) Filter.atTop (nhds 0) := by
  have hdecomp : ∀ t : ℝ, ⟪u t, w t⟫_ℝ = ⟪projA A (u t), w t⟫_ℝ + ⟪u t, subProjA A (w t)⟫_ℝ := by
    intro t
    conv_lhs => rw [show u t = projA A (u t) + (u t - projA A (u t)) by abel]
    rw [inner_add_left, inner_sub_left, inner_projA_eq, ← inner_sub_right]; rfl
  simp_rw [hdecomp]
  have ht1 : Filter.Tendsto (fun t ↦ ⟪projA A (u t), w t⟫_ℝ) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmul := (tendsto_zero_iff_norm_tendsto_zero.mp hPA).mul_const M_w
    rw [zero_mul] at hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hw_ub t ht) (norm_nonneg _))
  have ht2 : Filter.Tendsto (fun t ↦ ⟪u t, subProjA A (w t)⟫_ℝ) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmul := (tendsto_zero_iff_norm_tendsto_zero.mp hproj_w).const_mul M_u
    rw [mul_zero] at hmul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hu_ub t ht) (norm_nonneg _))
  simpa using ht1.add ht2

/-- Two strictly positive, uniformly bounded above and away from zero trajectories whose
projections under $\mathbf{A}$ and $(\mathbf{I} - \mathcal{P}_{\mathbf{A}}) \circ g$ agree
asymptotically must converge to one another. -/
theorem unique_limit_of_proj_agree {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {L : ℕ} (hL : 1 ≤ L)
    {z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hbdd : ∃ c B, 0 < c ∧ c ≤ B ∧
      ∀ t ≥ (0 : ℝ), ∀ i, c ≤ z₁ t i ∧ z₁ t i ≤ B ∧ c ≤ z₂ t i ∧ z₂ t i ≤ B)
    (hA : Filter.Tendsto (fun t ↦ A.toEuclideanLin (z₁ t - z₂ t)) Filter.atTop (nhds 0))
    (hproj :
      (L = 2 →
        Filter.Tendsto
          (fun t ↦
            ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
              (vecLog (z₁ t) - vecLog (z₂ t)))
          Filter.atTop (nhds 0)) ∧
      (L ≠ 2 →
        Filter.Tendsto
          (fun t ↦
            ((LinearMap.id : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) - projA A)
              (hadamardPowReal (z₁ t) ((2 : ℝ) / (L : ℝ) - 1) -
                hadamardPowReal (z₂ t) ((2 : ℝ) / (L : ℝ) - 1)))
          Filter.atTop (nhds 0))) :
    Filter.Tendsto (fun t ↦ z₁ t - z₂ t) Filter.atTop (nhds 0) := by
  have hPA_tendsto : Filter.Tendsto (fun t ↦ projA A (z₁ t - z₂ t)) Filter.atTop (nhds 0) := by
    have hcomp := ((LinearMap.continuous_of_finiteDimensional
      (LinearMap.moorePenroseInverse A.toEuclideanLin)).tendsto 0).comp hA
    rw [map_zero] at hcomp
    exact hcomp.congr fun t ↦ (projA_apply A (z₁ t - z₂ t)).symm
  by_cases hL1 : L = 1
  · subst hL1
    have hpow1 : ∀ z : EuclideanSpace ℝ (Fin N),
        hadamardPowReal z ((2 : ℝ) / ((1 : ℕ) : ℝ) - 1) = z := fun z ↦ by
      rw [Nat.cast_one, show (2 : ℝ) / (1 : ℝ) - 1 = 1 by ring]
      ext i
      rw [hadamardPowReal_apply, Real.rpow_one]
    have hsub_tendsto :
        Filter.Tendsto (fun t ↦ subProjA A (z₁ t - z₂ t)) Filter.atTop (nhds 0) := by
      have h := hproj.2 (by decide)
      simp_rw [hpow1] at h
      exact h
    have hadd := hPA_tendsto.add hsub_tendsto
    rw [add_zero] at hadd
    refine hadd.congr fun t ↦ ?_
    rw [LinearMap.sub_apply, LinearMap.id_apply]
    abel
  · obtain ⟨c, B, hc_pos, hcB, hbounds⟩ := hbdd
    have hB_pos : 0 < B := lt_of_lt_of_le hc_pos hcB
    have hu_ub : ∀ t ≥ (0 : ℝ), ‖z₁ t - z₂ t‖ ≤ (N : ℝ) * (B - c) := by
      intro t ht
      refine (norm_le_sum_abs _).trans ?_
      have hsum : ∑ i : Fin N, |(z₁ t - z₂ t) i| ≤ ∑ _i : Fin N, (B - c) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        obtain ⟨h1c, h1B, h2c, h2B⟩ := hbounds t ht i
        rw [PiLp.sub_apply, abs_le]; constructor <;> linarith
      simpa [Finset.sum_const, nsmul_eq_mul, mul_sub] using hsum
    have hκ_inner : ∃ (κ : ℝ) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
        0 < κ ∧
        (∀ t ≥ (0 : ℝ), κ * ‖z₁ t - z₂ t‖ ^ 2 ≤ ⟪z₁ t - z₂ t, g (z₁ t) - g (z₂ t)⟫_ℝ) ∧
        Filter.Tendsto (fun t ↦ ⟪z₁ t - z₂ t, g (z₁ t) - g (z₂ t)⟫_ℝ) Filter.atTop (nhds 0) := by
      by_cases hL2 : L = 2
      · subst hL2
        refine ⟨B⁻¹, vecLog, inv_pos.mpr hB_pos, fun t ht ↦ ?_, ?_⟩
        · rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, PiLp.inner_apply]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          obtain ⟨h1c, h1B, h2c, h2B⟩ := hbounds t ht i
          have h1d := mul_sub_ge_of_hasDerivAt_ge (f := Real.log) (f' := fun s ↦ s⁻¹)
            (Real.continuousOn_log.mono fun s hs ↦ ne_of_gt (lt_of_lt_of_le hc_pos hs.1))
            (fun s hs ↦
              Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le hc_pos (le_of_lt hs.1))))
            (fun s hs ↦ by simpa only [one_div] using
              one_div_le_one_div_of_le (lt_of_lt_of_le hc_pos (le_of_lt hs.1)) (le_of_lt hs.2))
            ⟨h1c, h1B⟩ ⟨h2c, h2B⟩
          simpa [Real.norm_eq_abs, sq_abs, vecLog_apply, RCLike.inner_apply, conj_trivial,
            mul_comm] using h1d
        · refine tendsto_inner_of_proj_agree A hu_ub hPA_tendsto
            (M_w := (N : ℝ) * (Real.log B - Real.log c)) (fun t ht ↦ ?_) (hproj.1 rfl)
          refine (norm_le_sum_abs _).trans ?_
          have hsum : ∑ i : Fin N, |(vecLog (z₁ t) - vecLog (z₂ t)) i| ≤
              ∑ _i : Fin N, (Real.log B - Real.log c) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            obtain ⟨h1c, h1B, h2c, h2B⟩ := hbounds t ht i
            have h1 := Real.log_le_log hc_pos h1c
            have h2 := Real.log_le_log (lt_of_lt_of_le hc_pos h1c) h1B
            have h3 := Real.log_le_log hc_pos h2c
            have h4 := Real.log_le_log (lt_of_lt_of_le hc_pos h2c) h2B
            simp only [PiLp.sub_apply, vecLog_apply, abs_le]; constructor <;> linarith
          simpa [Finset.sum_const, nsmul_eq_mul, mul_sub] using hsum
      · let p : ℝ := (2 : ℝ) / (L : ℝ) - 1
        have hp_neg : p < 0 := by
          have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
          have hL2' : (2 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 2 < L)
          dsimp only [p]
          rw [sub_neg, div_lt_one hL_pos]
          exact hL2'
        let κ : ℝ := (-p) * B ^ (p - 1)
        let g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
          fun z ↦ -hadamardPowReal z p
        refine ⟨κ, g, mul_pos (neg_pos.mpr hp_neg) (Real.rpow_pos_of_pos hB_pos _),
          fun t ht ↦ ?_, ?_⟩
        · rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, PiLp.inner_apply]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          obtain ⟨h1c, h1B, h2c, h2B⟩ := hbounds t ht i
          have h1d := mul_sub_ge_of_hasDerivAt_ge (f := fun s : ℝ ↦ -(s ^ p))
            (f' := fun s : ℝ ↦ -(p * s ^ (p - 1)))
            (ContinuousOn.neg fun s hs ↦ (Real.continuousAt_rpow_const s p
              (Or.inl (ne_of_gt (lt_of_lt_of_le hc_pos hs.1)))).continuousWithinAt)
            (fun s hs ↦ (Real.hasDerivAt_rpow_const
              (Or.inl (ne_of_gt (lt_of_lt_of_le hc_pos (le_of_lt hs.1))))).neg)
            (fun s hs ↦ by
              calc κ = (-p) * B ^ (p - 1) := rfl
                _ ≤ (-p) * s ^ (p - 1) := mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hc_pos (le_of_lt hs.1))
                      (le_of_lt hs.2) (by linarith)) (le_of_lt (neg_pos.mpr hp_neg))
                _ = -(p * s ^ (p - 1)) := by ring)
            ⟨h1c, h1B⟩ ⟨h2c, h2B⟩
          simpa [Real.norm_eq_abs, sq_abs, g, hadamardPowReal_apply, RCLike.inner_apply,
            conj_trivial, mul_comm] using h1d
        · have hproj_g : Filter.Tendsto (fun t ↦ subProjA A (g (z₁ t) - g (z₂ t)))
              Filter.atTop (nhds 0) := by
            have heq : (fun t ↦ subProjA A (g (z₁ t) - g (z₂ t))) =
                (fun t ↦
                  -(subProjA A (hadamardPowReal (z₁ t) p - hadamardPowReal (z₂ t) p))) := by
              ext t
              rw [show g (z₁ t) - g (z₂ t) =
                -(hadamardPowReal (z₁ t) p - hadamardPowReal (z₂ t) p) by simp only [g]; abel,
                map_neg]
            rw [heq]; simpa using (hproj.2 hL2).neg
          refine tendsto_inner_of_proj_agree A hu_ub hPA_tendsto
            (M_w := (N : ℝ) * (c ^ p - B ^ p)) (fun t ht ↦ ?_) hproj_g
          refine (norm_le_sum_abs _).trans ?_
          have hsum : ∑ i : Fin N, |(g (z₁ t) - g (z₂ t)) i| ≤
              ∑ _i : Fin N, (c ^ p - B ^ p) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            obtain ⟨h1c, h1B, h2c, h2B⟩ := hbounds t ht i
            have h1 := Real.rpow_le_rpow_of_nonpos hc_pos h1c (le_of_lt hp_neg)
            have h2 :=
              Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hc_pos h1c) h1B (le_of_lt hp_neg)
            have h3 := Real.rpow_le_rpow_of_nonpos hc_pos h2c (le_of_lt hp_neg)
            have h4 :=
              Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hc_pos h2c) h2B (le_of_lt hp_neg)
            simp only [PiLp.sub_apply, PiLp.neg_apply, g, hadamardPowReal_apply, abs_le]
            constructor <;> linarith
          simpa [Finset.sum_const, nsmul_eq_mul, mul_sub] using hsum
    obtain ⟨κ, g, hκ_pos, hκ_le, hinner_lim⟩ := hκ_inner
    have hsq_lim : Filter.Tendsto (fun t ↦ ‖z₁ t - z₂ t‖ ^ 2) Filter.atTop (nhds 0) := by
      have hκ_sq : Filter.Tendsto (fun t ↦ κ * ‖z₁ t - z₂ t‖ ^ 2) Filter.atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinner_lim
          (Eventually.of_forall fun _ ↦ mul_nonneg (le_of_lt hκ_pos) (sq_nonneg _))
          (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht; exact hκ_le t ht)
      simpa [ne_of_gt hκ_pos] using hκ_sq.const_mul κ⁻¹
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt :
        Filter.Tendsto (fun t ↦ Real.sqrt (‖z₁ t - z₂ t‖ ^ 2)) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    exact Filter.Tendsto.congr (fun t ↦ Real.sqrt_sq (norm_nonneg _)) hsqrt

end Uniqueness

end Papers.arxiv_2305_05448
