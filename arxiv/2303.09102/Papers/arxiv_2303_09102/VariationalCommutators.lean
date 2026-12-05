module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Dorodnitsyn, R. V. Kozlov, S. V.
   Meleshko, "Symmetries and first integrals for variational ODEs with delay", arXiv:2303.09102
   (v1), https://arxiv.org/abs/2303.09102v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Papers.arxiv_2303_09102.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Variational Commutator Identities for Delay Lagrangians

Intrinsic Fréchet-derivative proofs of the three fundamental commutation identities relating
infinitesimal Lagrangian variations `X(L) + L D_t(ξ)` to the Elsgolts variational derivative
`δL/δu_{(E)}`, the horizontally variational derivative `δL/δt`, and the locally extremal operator
`ξ δL/δt + η δL/δu_{(E)}` for projectable uniform-delay point symmetries.

## Main declarations

- `uniformDelay_of_affine_add_periodic`, `uniformDelay_iff_affine_add_periodic`: equivalence
  between the constant-difference delay condition `ξ(t) - ξ(t - τ) = const` and the decomposition
  `ξ(t) = α t + f(t)` with `τ`-periodic `f`.
- `elsgoltsDeriv_congr_nhds`, `elsgoltsDeriv_eq_zero_of_eventuallyEq_zero`,
  `horizVarDeriv_congr_nhds`, `horizVarDeriv_eq_zero_of_eventuallyEq_zero`: local neighborhood
  congruence and vanishing of variational derivatives.
- `differentiableAt_lagInvarianceExpr`, `differentiableAt_lagPartialV_lagInvarianceExpr`,
  `differentiableAt_lagPartialVm_lagInvarianceExpr`: regularity of `X(L) + L D_t(ξ)` and its
  velocity partials.
- `elsgoltsDeriv_lagInvarianceExpr`: commutator identity for the Elsgolts operator.
- `horizVarDeriv_lagInvarianceExpr`: commutator identity for the horizontally variational operator.
- `locallyExtremalExpr_lagInvarianceExpr`: commutator identity for the locally extremal operator.

## Source correspondence

`arxiv2.tex` (`arXiv:2303.09102v1`):
- ,
- , ,

## Formalization Notes

None for the commutator identities.
-/

public section

open Filter Topology
open ContinuousLinearMap (fst snd prod comp flip compL comp_apply flip_apply
  coe_fst' coe_snd' id_apply toSpanSingleton_apply)
open scoped ContDiff

namespace Papers.arxiv_2303_09102

/-! ### 1. Uniform-delay time components and periodicity -/

/-- Any `ξ(t) = α t + f(t)` with `τ`-periodic `f` satisfies the uniform-delay condition
`ξ(t) - ξ(t - τ) = ξ(s) - ξ(s - τ)`. -/
theorem uniformDelay_of_affine_add_periodic {τ α : ℝ} {f ξ : ℝ → ℝ}
    (hf : Function.Periodic f τ) (hξ : ∀ t, ξ t = α * t + f t) :
    ∀ t s : ℝ, ξ t - ξ (t - τ) = ξ s - ξ (s - τ) := by
  intro t s
  have hper : ∀ x, f (x - τ) = f x := fun x ↦ by
    have := hf (x - τ); rw [sub_add_cancel] at this; exact this.symm
  rw [hξ t, hξ (t - τ), hξ s, hξ (s - τ), hper t, hper s]; ring

/-- For nonzero delay `τ ≠ 0`, the uniform-delay condition `ξ(t) - ξ(t - τ) = ξ(s) - ξ(s - τ)` is
equivalent to `ξ(t) = α t + f(t)` for some constant `α` and `τ`-periodic function `f`. -/
theorem uniformDelay_iff_affine_add_periodic {τ : ℝ} (hτ : τ ≠ 0) (ξ : ℝ → ℝ) :
    (∀ t s : ℝ, ξ t - ξ (t - τ) = ξ s - ξ (s - τ)) ↔
      ∃ α : ℝ, ∃ f : ℝ → ℝ, Function.Periodic f τ ∧ ∀ t, ξ t = α * t + f t := by
  constructor
  · intro hunif
    refine ⟨(ξ 0 - ξ (-τ)) / τ, fun t ↦ ξ t - ((ξ 0 - ξ (-τ)) / τ) * t, ?_, fun t ↦ by ring⟩
    intro t
    have h := hunif (t + τ) 0
    simp only [add_sub_cancel_right, zero_sub] at h
    have hmul : (ξ 0 - ξ (-τ)) / τ * (t + τ) =
        (ξ 0 - ξ (-τ)) / τ * t + (ξ 0 - ξ (-τ)) := by field_simp
    linarith
  · rintro ⟨α, f, hf, hξ⟩; exact uniformDelay_of_affine_add_periodic hf hξ

private lemma uniformDelay_shift_sub {τ : ℝ} {ξ : ℝ → ℝ}
    (hunif : ∀ t s : ℝ, ξ t - ξ (t - τ) = ξ s - ξ (s - τ)) (t : ℝ) :
    ξ (t - τ) = ξ t - (ξ 0 - ξ (-τ)) := by
  have h := hunif t 0; simp only [zero_sub] at h; linarith

private lemma uniformDelay_shift_add {τ : ℝ} {ξ : ℝ → ℝ}
    (hunif : ∀ t s : ℝ, ξ t - ξ (t - τ) = ξ s - ξ (s - τ)) (t : ℝ) :
    ξ (t + τ) = ξ t + (ξ 0 - ξ (-τ)) := by
  have h := hunif (t + τ) 0; simp only [add_sub_cancel_right, zero_sub] at h; linarith

private lemma uniformDelay_deriv_sub {τ : ℝ} {ξ : ℝ → ℝ}
    (hunif : ∀ t s : ℝ, ξ t - ξ (t - τ) = ξ s - ξ (s - τ)) (t : ℝ) :
    deriv ξ (t - τ) = deriv ξ t := by
  have heq : (fun s ↦ ξ (s - τ)) = fun s ↦ ξ s - (ξ 0 - ξ (-τ)) :=
    funext fun s ↦ uniformDelay_shift_sub hunif s
  rw [← deriv_comp_sub_const ξ τ t, heq, deriv_sub_const]

private lemma uniformDelay_deriv_add {τ : ℝ} {ξ : ℝ → ℝ}
    (hunif : ∀ t s : ℝ, ξ t - ξ (t - τ) = ξ s - ξ (s - τ)) (t : ℝ) :
    deriv ξ (t + τ) = deriv ξ t := by
  simpa [add_sub_cancel_right] using (uniformDelay_deriv_sub hunif (t + τ)).symm

private lemma uniformDelay_deriv2_sub {τ : ℝ} {ξ : ℝ → ℝ}
    (hunif : ∀ t s : ℝ, ξ t - ξ (t - τ) = ξ s - ξ (s - τ)) (t : ℝ) :
    deriv (deriv ξ) (t - τ) = deriv (deriv ξ) t := by
  have heq : (fun s ↦ deriv ξ (s - τ)) = deriv ξ := funext fun s ↦ uniformDelay_deriv_sub hunif s
  rw [← deriv_comp_sub_const (deriv ξ) τ t, heq]

private lemma uniformDelay_deriv2_add {τ : ℝ} {ξ : ℝ → ℝ}
    (hunif : ∀ t s : ℝ, ξ t - ξ (t - τ) = ξ s - ξ (s - τ)) (t : ℝ) :
    deriv (deriv ξ) (t + τ) = deriv (deriv ξ) t := by
  simpa [add_sub_cancel_right] using (uniformDelay_deriv2_sub hunif (t + τ)).symm

private lemma uniformDelay_contDiffAt_sub {τ : ℝ} {ξ : ℝ → ℝ} {n : WithTop ℕ∞} {t : ℝ}
    (hunif : ∀ a b : ℝ, ξ a - ξ (a - τ) = ξ b - ξ (b - τ)) (hξ : ContDiffAt ℝ n ξ t) :
    ContDiffAt ℝ n ξ (t - τ) := by
  have heq : ξ = fun s ↦ ξ (s + τ) - (ξ 0 - ξ (-τ)) :=
    funext fun s ↦ by linarith [uniformDelay_shift_add hunif s]
  rw [heq]
  have hξ' : ContDiffAt ℝ n ξ (t - τ + τ) := by simpa [sub_add_cancel] using hξ
  exact (hξ'.comp (t - τ) (contDiffAt_id.add contDiffAt_const)).sub contDiffAt_const

private lemma uniformDelay_contDiffAt_add {τ : ℝ} {ξ : ℝ → ℝ} {n : WithTop ℕ∞} {t : ℝ}
    (hunif : ∀ a b : ℝ, ξ a - ξ (a - τ) = ξ b - ξ (b - τ)) (hξ : ContDiffAt ℝ n ξ t) :
    ContDiffAt ℝ n ξ (t + τ) := by
  have heq : ξ = fun s ↦ ξ (s - τ) + (ξ 0 - ξ (-τ)) :=
    funext fun s ↦ by linarith [uniformDelay_shift_sub hunif s]
  rw [heq]
  have hξ' : ContDiffAt ℝ n ξ (t + τ - τ) := by simpa [add_sub_cancel_right] using hξ
  exact (hξ'.comp (t + τ) (contDiffAt_id.sub contDiffAt_const)).add contDiffAt_const

/-! ### 2. Intrinsic Fréchet-derivative combinators and jet projections -/

private abbrev lagET : LagJet := ((1, 0, 0), (0, 0, 0))
private abbrev lagEU : LagJet := ((0, 1, 0), (0, 0, 0))
private abbrev lagEV : LagJet := ((0, 0, 1), (0, 0, 0))
private abbrev lagETm : LagJet := ((0, 0, 0), (1, 0, 0))
private abbrev lagEUm : LagJet := ((0, 0, 0), (0, 1, 0))
private abbrev lagEVm : LagJet := ((0, 0, 0), (0, 0, 1))

private lemma contDiffAt_two_deriv_diff {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    DifferentiableAt ℝ (deriv f) t :=
  ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
    (by norm_num)

private lemma d2_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → ℝ} {p : E} (hL : ContDiffAt ℝ 2 L p) (v₁ v₂ : E) :
    fderiv ℝ (fderiv ℝ L) p v₁ v₂ = fderiv ℝ (fderiv ℝ L) p v₂ v₁ :=
  (hL.isSymmSndFDerivAt (by simp)).eq v₁ v₂

private lemma d3_symm_12 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → ℝ} {p : E} (hL : ContDiffAt ℝ 3 L p) (v₁ v₂ v₃ : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ L)) p v₁ v₂ v₃ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ L)) p v₂ v₁ v₃ :=
  congrArg (· v₃) (((hL.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp)).eq v₁ v₂)

private lemma hasFDerivAt_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : F → ℝ} {g w : E → F} {z : E}
    {g' w' : E →L[ℝ] F} (hL : ContDiffAt ℝ 2 L (g z)) (hg : HasFDerivAt g g' z)
    (hw : HasFDerivAt w w' z) :
    ∃ A : E →L[ℝ] ℝ, HasFDerivAt (fun x ↦ fderiv ℝ L (g x) (w x)) A z ∧
      ∀ dz, A dz = fderiv ℝ (fderiv ℝ L) (g z) (g' dz) (w z) + fderiv ℝ L (g z) (w' dz) := by
  have hD1 : DifferentiableAt ℝ (fderiv ℝ L) (g z) :=
    (hL.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine ⟨_, (hD1.hasFDerivAt.comp z hg).clm_apply hw, fun dz ↦ ?_⟩
  simp [comp_apply, flip_apply, add_comm]

private lemma hasFDerivAt_fderiv2_apply_const {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {L : F → ℝ} {g w : E → F} {z : E}
    {g' w' : E →L[ℝ] F} (e : F) (hL : ContDiffAt ℝ 3 L (g z)) (hg : HasFDerivAt g g' z)
    (hw : HasFDerivAt w w' z) :
    ∃ A : E →L[ℝ] ℝ, HasFDerivAt (fun x ↦ fderiv ℝ (fderiv ℝ L) (g x) (w x) e) A z ∧
      ∀ dz, A dz = fderiv ℝ (fderiv ℝ (fderiv ℝ L)) (g z) (g' dz) (w z) e +
        fderiv ℝ (fderiv ℝ L) (g z) (w' dz) e := by
  have hD2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ L)) (g z) :=
    ((hL.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  refine ⟨_, ((hD2.hasFDerivAt.comp z hg).clm_apply hw).clm_apply (hasFDerivAt_const e z),
    fun dz ↦ ?_⟩
  simp [comp_apply, flip_apply, add_comm]

private noncomputable def pt1BaseCLM : PtJet1 →L[ℝ] ℝ × ℝ :=
  (fst ℝ ℝ (ℝ × ℝ)).prod ((fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ)))
private noncomputable def pt1VCLM : PtJet1 →L[ℝ] ℝ :=
  (snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))
private noncomputable def diffToLag0CLM : DiffIntJet →L[ℝ] LagJet :=
  ((fst ℝ PtJet1 PtJet1).comp (snd ℝ PtJet1 _)).prod
    ((snd ℝ PtJet1 PtJet1).comp (snd ℝ PtJet1 _))
private noncomputable def diffToLagPlusCLM : DiffIntJet →L[ℝ] LagJet :=
  (fst ℝ PtJet1 _).prod ((fst ℝ PtJet1 PtJet1).comp (snd ℝ PtJet1 _))
private noncomputable def diffVCLM : DiffIntJet →L[ℝ] ℝ :=
  pt1VCLM.comp ((fst ℝ PtJet1 PtJet1).comp (snd ℝ PtJet1 _))
private noncomputable def ptJet2To1CLM : PtJet2 →L[ℝ] PtJet1 :=
  (fst ℝ ℝ _).prod (((fst ℝ ℝ _).comp (snd ℝ ℝ _)).prod
    (((fst ℝ ℝ ℝ).comp (snd ℝ ℝ _)).comp (snd ℝ ℝ _)))
private noncomputable def dtTangent1Lin : PtJet2 →L[ℝ] PtJet1 :=
  (0 : PtJet2 →L[ℝ] ℝ).prod ((((fst ℝ ℝ ℝ).comp (snd ℝ ℝ _)).comp (snd ℝ ℝ _)).prod
    (((snd ℝ ℝ ℝ).comp (snd ℝ ℝ _)).comp (snd ℝ ℝ _)))
private noncomputable def dodeToLagCLM : DODEJet →L[ℝ] LagJet :=
  (ptJet2To1CLM.comp ((fst ℝ PtJet2 PtJet2).comp (snd ℝ PtJet2 _))).prod
    (ptJet2To1CLM.comp ((snd ℝ PtJet2 PtJet2).comp (snd ℝ PtJet2 _)))
private noncomputable def dodeToLagPlusCLM : DODEJet →L[ℝ] LagJet :=
  (ptJet2To1CLM.comp (fst ℝ PtJet2 _)).prod
    (ptJet2To1CLM.comp ((fst ℝ PtJet2 PtJet2).comp (snd ℝ PtJet2 _)))
private noncomputable def dodeW0Lin : DODEJet →L[ℝ] LagJet :=
  (dtTangent1Lin.comp ((fst ℝ PtJet2 PtJet2).comp (snd ℝ PtJet2 _))).prod
    (dtTangent1Lin.comp ((snd ℝ PtJet2 PtJet2).comp (snd ℝ PtJet2 _)))
private noncomputable def dodeWpLin : DODEJet →L[ℝ] LagJet :=
  (dtTangent1Lin.comp (fst ℝ PtJet2 _)).prod
    (dtTangent1Lin.comp ((fst ℝ PtJet2 PtJet2).comp (snd ℝ PtJet2 _)))
private noncomputable def dodeVCLM : DODEJet →L[ℝ] ℝ :=
  ((fst ℝ ℝ ℝ).comp ((snd ℝ ℝ _).comp (snd ℝ ℝ _))).comp
    ((fst ℝ PtJet2 PtJet2).comp (snd ℝ PtJet2 _))
private noncomputable def dodeACLM : DODEJet →L[ℝ] ℝ :=
  ((snd ℝ ℝ ℝ).comp ((snd ℝ ℝ _).comp (snd ℝ ℝ _))).comp
    ((fst ℝ PtJet2 PtJet2).comp (snd ℝ PtJet2 _))
private noncomputable def dodeBaseCLM : DODEJet →L[ℝ] ℝ × ℝ :=
  ((fst ℝ ℝ _).prod ((fst ℝ ℝ _).comp (snd ℝ ℝ _))).comp
    ((fst ℝ PtJet2 PtJet2).comp (snd ℝ PtJet2 _))

private lemma dodeToLag_eq_clm : dodeToLag = dodeToLagCLM := by
  ext z <;> simp [dodeToLag_def, dodeToLagCLM, ptJet2To1_def, ptJet2To1CLM]

private lemma dodeToLagPlus_eq_clm : dodeToLagPlus = dodeToLagPlusCLM := by
  ext z <;> simp [dodeToLagPlus_def, dodeToLagPlusCLM, ptJet2To1_def, ptJet2To1CLM]

private lemma diffToLag0_dodeToDiffInt (z : DODEJet) :
    diffToLag0CLM (dodeToDiffInt z) = dodeToLag z := by
  simp [diffToLag0CLM, dodeToDiffInt_def, dodeToLag_def]

private lemma diffToLagPlus_dodeToDiffInt (z : DODEJet) :
    diffToLagPlusCLM (dodeToDiffInt z) = dodeToLagPlus z := by
  simp [diffToLagPlusCLM, dodeToDiffInt_def, dodeToLagPlus_def]

private lemma hasFDerivAt_dtTangent1 (q : PtJet2) :
    HasFDerivAt dtTangent1 dtTangent1Lin q := by
  have heq : dtTangent1 = fun r : PtJet2 ↦ ((1, 0, 0) : PtJet1) + dtTangent1Lin r := by
    ext r <;> simp [dtTangent1_def, dtTangent1Lin]
  rw [heq]
  simpa using (hasFDerivAt_const ((1, 0, 0) : PtJet1) q).fun_add dtTangent1Lin.hasFDerivAt

private lemma hasFDerivAt_dodeW0 (z : DODEJet) :
    HasFDerivAt (fun r : DODEJet ↦ (dtTangent1 r.2.1, dtTangent1 r.2.2)) dodeW0Lin z :=
  ((hasFDerivAt_dtTangent1 z.2.1).comp z (hasFDerivAt_fst.comp z hasFDerivAt_snd)).prodMk
    ((hasFDerivAt_dtTangent1 z.2.2).comp z (hasFDerivAt_snd.comp z hasFDerivAt_snd))

private lemma hasFDerivAt_dodeWp (z : DODEJet) :
    HasFDerivAt (fun r : DODEJet ↦ (dtTangent1 r.1, dtTangent1 r.2.1)) dodeWpLin z :=
  ((hasFDerivAt_dtTangent1 z.1).comp z hasFDerivAt_fst).prodMk
    ((hasFDerivAt_dtTangent1 z.2.1).comp z (hasFDerivAt_fst.comp z hasFDerivAt_snd))

/-! ### 3. Local congruence of `elsgoltsDeriv` and `horizVarDeriv` -/

private lemma lagPartialT_congr_nhds {M₁ M₂ : LagJet → ℝ} {p : LagJet}
    (h : M₁ =ᶠ[𝓝 p] M₂) : lagPartialT M₁ p = lagPartialT M₂ p := by
  rcases p with ⟨⟨t, u, v⟩, qm⟩
  rw [lagPartialT_def, lagPartialT_def]
  exact (h.comp_tendsto (show ContinuousAt (fun s : ℝ ↦ (((s, u, v) : PtJet1), qm)) t by
    fun_prop).tendsto).deriv_eq

private lemma lagPartialU_congr_nhds {M₁ M₂ : LagJet → ℝ} {p : LagJet}
    (h : M₁ =ᶠ[𝓝 p] M₂) : lagPartialU M₁ p = lagPartialU M₂ p := by
  rcases p with ⟨⟨t, u, v⟩, qm⟩
  rw [lagPartialU_def, lagPartialU_def]
  exact (h.comp_tendsto (show ContinuousAt (fun y : ℝ ↦ (((t, y, v) : PtJet1), qm)) u by
    fun_prop).tendsto).deriv_eq

private lemma lagPartialV_congr_nhds {M₁ M₂ : LagJet → ℝ} {p : LagJet}
    (h : M₁ =ᶠ[𝓝 p] M₂) : lagPartialV M₁ p = lagPartialV M₂ p := by
  rcases p with ⟨⟨t, u, v⟩, qm⟩
  rw [lagPartialV_def, lagPartialV_def]
  exact (h.comp_tendsto (show ContinuousAt (fun w : ℝ ↦ (((t, u, w) : PtJet1), qm)) v by
    fun_prop).tendsto).deriv_eq

private lemma lagPartialTm_congr_nhds {M₁ M₂ : LagJet → ℝ} {p : LagJet}
    (h : M₁ =ᶠ[𝓝 p] M₂) : lagPartialTm M₁ p = lagPartialTm M₂ p := by
  rcases p with ⟨q, ⟨tm, um, vm⟩⟩
  rw [lagPartialTm_def, lagPartialTm_def]
  exact (h.comp_tendsto (show ContinuousAt (fun s : ℝ ↦ (q, ((s, um, vm) : PtJet1))) tm by
    fun_prop).tendsto).deriv_eq

private lemma lagPartialUm_congr_nhds {M₁ M₂ : LagJet → ℝ} {p : LagJet}
    (h : M₁ =ᶠ[𝓝 p] M₂) : lagPartialUm M₁ p = lagPartialUm M₂ p := by
  rcases p with ⟨q, ⟨tm, um, vm⟩⟩
  rw [lagPartialUm_def, lagPartialUm_def]
  exact (h.comp_tendsto (show ContinuousAt (fun y : ℝ ↦ (q, ((tm, y, vm) : PtJet1))) um by
    fun_prop).tendsto).deriv_eq

private lemma lagPartialVm_congr_nhds {M₁ M₂ : LagJet → ℝ} {p : LagJet}
    (h : M₁ =ᶠ[𝓝 p] M₂) : lagPartialVm M₁ p = lagPartialVm M₂ p := by
  rcases p with ⟨q, ⟨tm, um, vm⟩⟩
  rw [lagPartialVm_def, lagPartialVm_def]
  exact (h.comp_tendsto (show ContinuousAt (fun w : ℝ ↦ (q, ((tm, um, w) : PtJet1))) vm by
    fun_prop).tendsto).deriv_eq

/-- If two delay Lagrangians agree near both `dodeToLag z` and `dodeToLagPlus z`, then their
Elsgolts variational derivatives agree at `z`. -/
theorem elsgoltsDeriv_congr_nhds {M₁ M₂ : LagJet → ℝ} {z : DODEJet}
    (h0 : M₁ =ᶠ[𝓝 (dodeToLag z)] M₂) (hp : M₁ =ᶠ[𝓝 (dodeToLagPlus z)] M₂) :
    elsgoltsDeriv M₁ z = elsgoltsDeriv M₂ z := by
  have h0' : (fun p ↦ lagPartialV M₁ p) =ᶠ[𝓝 (diffToLag0CLM (dodeToDiffInt z))]
      (fun p ↦ lagPartialV M₂ p) := by
    rw [diffToLag0_dodeToDiffInt]
    exact h0.eventuallyEq_nhds.mono fun _ h ↦ lagPartialV_congr_nhds h
  have hp' : (fun p ↦ lagPartialVm M₁ p) =ᶠ[𝓝 (diffToLagPlusCLM (dodeToDiffInt z))]
      (fun p ↦ lagPartialVm M₂ p) := by
    rw [diffToLagPlus_dodeToDiffInt]
    exact hp.eventuallyEq_nhds.mono fun _ h ↦ lagPartialVm_congr_nhds h
  have hV : (fun r : DiffIntJet ↦ lagPartialV M₁ (r.2.1, r.2.2) + lagPartialVm M₁ (r.1, r.2.1))
      =ᶠ[𝓝 (dodeToDiffInt z)]
      (fun r : DiffIntJet ↦ lagPartialV M₂ (r.2.1, r.2.2) + lagPartialVm M₂ (r.1, r.2.1)) := by
    filter_upwards [h0'.comp_tendsto diffToLag0CLM.continuous.continuousAt,
      hp'.comp_tendsto diffToLagPlusCLM.continuous.continuousAt] with r hr0 hrp
    exact congrArg₂ (· + ·) hr0 hrp
  rw [elsgoltsDeriv_def, elsgoltsDeriv_def, lagPartialU_congr_nhds h0, lagPartialUm_congr_nhds hp,
    totalDerivBar_def, totalDerivBar_def, hV.fderiv_eq]

/-- If a delay Lagrangian vanishes near `dodeToLag z` and `dodeToLagPlus z`, then its Elsgolts
variational derivative vanishes at `z`. -/
theorem elsgoltsDeriv_eq_zero_of_eventuallyEq_zero {M : LagJet → ℝ} {z : DODEJet}
    (h0 : M =ᶠ[𝓝 (dodeToLag z)] 0) (hp : M =ᶠ[𝓝 (dodeToLagPlus z)] 0) :
    elsgoltsDeriv M z = 0 := by
  rw [elsgoltsDeriv_congr_nhds h0 hp, elsgoltsDeriv_def]
  have h3 : (fun r : DiffIntJet ↦
      lagPartialV (0 : LagJet → ℝ) (r.2.1, r.2.2) +
        lagPartialVm (0 : LagJet → ℝ) (r.1, r.2.1)) = 0 := by
    ext r; simp [lagPartialV_def, lagPartialVm_def]
  rw [h3, totalDerivBar_zero]; simp [lagPartialU_def, lagPartialUm_def]

/-- If two delay Lagrangians agree near both `dodeToLag z` and `dodeToLagPlus z`, then their
horizontally variational derivatives agree at `z`. -/
theorem horizVarDeriv_congr_nhds {M₁ M₂ : LagJet → ℝ} {z : DODEJet}
    (h0 : M₁ =ᶠ[𝓝 (dodeToLag z)] M₂) (hp : M₁ =ᶠ[𝓝 (dodeToLagPlus z)] M₂) :
    horizVarDeriv M₁ z = horizVarDeriv M₂ z := by
  have hm0 : M₁ =ᶠ[𝓝 (diffToLag0CLM (dodeToDiffInt z))] M₂ := by
    rwa [diffToLag0_dodeToDiffInt]
  have h0' : (fun p ↦ lagPartialV M₁ p) =ᶠ[𝓝 (diffToLag0CLM (dodeToDiffInt z))]
      (fun p ↦ lagPartialV M₂ p) := by
    rw [diffToLag0_dodeToDiffInt]
    exact h0.eventuallyEq_nhds.mono fun _ h ↦ lagPartialV_congr_nhds h
  have hp' : (fun p ↦ lagPartialVm M₁ p) =ᶠ[𝓝 (diffToLagPlusCLM (dodeToDiffInt z))]
      (fun p ↦ lagPartialVm M₂ p) := by
    rw [diffToLagPlus_dodeToDiffInt]
    exact hp.eventuallyEq_nhds.mono fun _ h ↦ lagPartialVm_congr_nhds h
  have hH : (fun r : DiffIntJet ↦
        r.2.1.2.2 * (lagPartialV M₁ (r.2.1, r.2.2) + lagPartialVm M₁ (r.1, r.2.1)) -
          M₁ (r.2.1, r.2.2)) =ᶠ[𝓝 (dodeToDiffInt z)]
      (fun r : DiffIntJet ↦
        r.2.1.2.2 * (lagPartialV M₂ (r.2.1, r.2.2) + lagPartialVm M₂ (r.1, r.2.1)) -
          M₂ (r.2.1, r.2.2)) := by
    filter_upwards [hm0.comp_tendsto diffToLag0CLM.continuous.continuousAt,
      h0'.comp_tendsto diffToLag0CLM.continuous.continuousAt,
      hp'.comp_tendsto diffToLagPlusCLM.continuous.continuousAt] with r hm hr0 hrp
    exact congrArg₂ (· - ·) (congrArg (r.2.1.2.2 * ·) (congrArg₂ (· + ·) hr0 hrp)) hm
  rw [horizVarDeriv_def, horizVarDeriv_def, lagPartialT_congr_nhds h0, lagPartialTm_congr_nhds hp,
    totalDerivBar_def, totalDerivBar_def, hH.fderiv_eq]

/-- If a delay Lagrangian vanishes near `dodeToLag z` and `dodeToLagPlus z`, then its horizontally
variational derivative vanishes at `z`. -/
theorem horizVarDeriv_eq_zero_of_eventuallyEq_zero {M : LagJet → ℝ} {z : DODEJet}
    (h0 : M =ᶠ[𝓝 (dodeToLag z)] 0) (hp : M =ᶠ[𝓝 (dodeToLagPlus z)] 0) :
    horizVarDeriv M z = 0 := by
  rw [horizVarDeriv_congr_nhds h0 hp, horizVarDeriv_def]
  have h3 : (fun r : DiffIntJet ↦
      r.2.1.2.2 * (lagPartialV (0 : LagJet → ℝ) (r.2.1, r.2.2) +
        lagPartialVm (0 : LagJet → ℝ) (r.1, r.2.1)) - (0 : LagJet → ℝ) (r.2.1, r.2.2)) = 0 := by
    ext r; simp [lagPartialV_def, lagPartialVm_def]
  rw [h3, totalDerivBar_zero]; simp [lagPartialT_def, lagPartialTm_def]

/-! ### 4. Fréchet derivatives of `chi1`, `lagInvarianceExpr`, and velocity partials -/

private lemma totalDerivPt1_xi_of_projectable {X : Manifold.PointVectorField 1}
    (hproj : IsProjectableSymmetry X) {t u v : ℝ}
    (hξ : DifferentiableAt ℝ (fun s ↦ xiCoeff X s 0) t) :
    totalDerivPt1 (fun s ↦ xiCoeff X s.1 s.2) t u v = deriv (fun s ↦ xiCoeff X s 0) t := by
  have heq : (fun s : ℝ × ℝ ↦ xiCoeff X s.1 s.2) = fun s ↦ xiCoeff X s.1 0 :=
    funext fun s ↦ (isProjectableSymmetry_iff X).mp hproj s.1 s.2 0
  rw [totalDerivPt1_def, heq]
  have hf := hξ.hasDerivAt.hasFDerivAt.comp (t, u) (fst ℝ ℝ ℝ).hasFDerivAt
  simpa [Function.comp_def] using congrArg (· (1, v)) hf.fderiv

private lemma zeta1_of_projectable {X : Manifold.PointVectorField 1}
    (hproj : IsProjectableSymmetry X) {t u v : ℝ}
    (hξ : DifferentiableAt ℝ (fun s ↦ xiCoeff X s 0) t) :
    zeta1 X t u v =
      fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (t, u) (1, v) -
        v * deriv (fun s ↦ xiCoeff X s 0) t := by
  rw [zeta1_eq_totalDerivPt1, totalDerivPt1_def, totalDerivPt1_xi_of_projectable hproj hξ]

private noncomputable def fin1BaseEquiv : (ℝ × (Fin 1 → ℝ)) ≃L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

private lemma fderiv_comp_fin1 (f : ℝ × ℝ → ℝ) (t u dt du : ℝ) :
    fderiv ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ f (p.1, p.2 0)) (t, fun _ ↦ u) (dt, fun _ ↦ du) =
      fderiv ℝ f (t, u) (dt, du) := by
  have hcomp : (fun p : ℝ × (Fin 1 → ℝ) ↦ f (p.1, p.2 0)) = f ∘ fin1BaseEquiv := rfl
  rw [hcomp, fin1BaseEquiv.comp_right_fderiv (x := (t, fun _ ↦ u))]; rfl

private lemma fderiv2_comp_fin1 (f : ℝ × ℝ → ℝ) (t u dt₁ du₁ dt₂ du₂ : ℝ)
    (hf : ContDiffAt ℝ 2 f (t, u)) :
    fderiv ℝ (fderiv ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ f (p.1, p.2 0))) (t, fun _ ↦ u)
        (dt₁, fun _ ↦ du₁) (dt₂, fun _ ↦ du₂) =
      fderiv ℝ (fderiv ℝ f) (t, u) (dt₁, du₁) (dt₂, du₂) := by
  have hcomp : (fun p : ℝ × (Fin 1 → ℝ) ↦ f (p.1, p.2 0)) = f ∘ fin1BaseEquiv := rfl
  let post : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] (ℝ × (Fin 1 → ℝ) →L[ℝ] ℝ) :=
    (compL ℝ (ℝ × (Fin 1 → ℝ)) (ℝ × ℝ) ℝ).flip (fin1BaseEquiv : _ →L[ℝ] _)
  have hf1 : fderiv ℝ (f ∘ fin1BaseEquiv) = (post ∘ fderiv ℝ f) ∘ fin1BaseEquiv :=
    funext fun x ↦ fin1BaseEquiv.comp_right_fderiv (x := x)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (t, u) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 := (post.hasFDerivAt.comp (t, u) hd.hasFDerivAt).comp (t, fun _ ↦ u)
    fin1BaseEquiv.hasFDerivAt
  rw [hcomp, hf1, h1.fderiv]; rfl

private lemma zeta2_of_projectable {X : Manifold.PointVectorField 1}
    (hproj : IsProjectableSymmetry X) {t u v a : ℝ}
    (hξ : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) t)
    (hη : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (t, u)) :
    zeta2 X t u v a =
      fderiv ℝ (fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2)) (t, u) (1, v) (1, v) +
        fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (t, u) (0, a) -
        v * deriv (deriv (fun s ↦ xiCoeff X s 0)) t -
        2 * a * deriv (fun s ↦ xiCoeff X s 0) t := by
  let fξ : ℝ × ℝ → ℝ := fun s ↦ xiCoeff X s.1 0
  let fη : ℝ × ℝ → ℝ := fun s ↦ etaCoeff X s.1 s.2
  have hxi_eq : (fun p : ℝ × (Fin 1 → ℝ) ↦ X.xi p.1 p.2) = fun p ↦ fξ (p.1, p.2 0) := by
    ext p
    have hfin : p.2 = fun _ ↦ p.2 0 := funext fun i ↦ congrArg p.2 (Subsingleton.elim i 0)
    have h1 : X.xi p.1 p.2 = xiCoeff X p.1 (p.2 0) := by rw [xiCoeff_def, ← hfin]
    exact h1.trans ((isProjectableSymmetry_iff X).mp hproj p.1 (p.2 0) 0)
  have heta_eq : (fun p : ℝ × (Fin 1 → ℝ) ↦ X.eta p.1 p.2 0) = fun p ↦ fη (p.1, p.2 0) := by
    ext p
    have hfin : p.2 = fun _ ↦ p.2 0 := funext fun i ↦ congrArg p.2 (Subsingleton.elim i 0)
    change X.eta p.1 p.2 0 = etaCoeff X p.1 (p.2 0); rw [etaCoeff_def, ← hfin]
  have hξ2 : ContDiffAt ℝ 2 fξ (t, u) := hξ.comp (t, u) contDiffAt_fst
  have hxi_cd : ContDiffAt ℝ 2 (fun p : ℝ × (Fin 1 → ℝ) ↦ X.xi p.1 p.2) (t, fun _ ↦ u) := by
    rw [hxi_eq]; exact hξ2.comp (t, fun _ ↦ u) fin1BaseEquiv.contDiff.contDiffAt
  have heta_cd : ContDiffAt ℝ 2 (fun p : ℝ × (Fin 1 → ℝ) ↦ X.eta p.1 p.2 0) (t, fun _ ↦ u) := by
    rw [heta_eq]; exact hη.comp (t, fun _ ↦ u) fin1BaseEquiv.contDiff.contDiffAt
  rw [zeta2_def, X.prolong2Coeff_eq_of_contDiffAt 0 hxi_cd heta_cd, hxi_eq, heta_eq,
    fderiv2_comp_fin1 fη t u 1 v 1 v hη, fderiv_comp_fin1 fη t u 0 a,
    fderiv2_comp_fin1 fξ t u 1 v 1 v hξ2, fderiv_comp_fin1 fξ t u 0 a,
    fderiv_comp_fin1 fξ t u 1 v]
  have hd1 : ∀ dt du, fderiv ℝ fξ (t, u) (dt, du) = dt * deriv (fun s ↦ xiCoeff X s 0) t := by
    intro dt du
    have h := (hξ.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt.comp (t, u)
      (fst ℝ ℝ ℝ).hasFDerivAt
    simpa [fξ, Function.comp_def] using congrArg (· (dt, du)) h.fderiv
  have hd2 : fderiv ℝ (fderiv ℝ fξ) (t, u) (1, v) (1, v) =
      deriv (deriv (fun s ↦ xiCoeff X s 0)) t := by
    have hev : fderiv ℝ fξ =ᶠ[𝓝 (t, u)]
        fun s ↦ (deriv (fun r ↦ xiCoeff X r 0) s.1) • (fst ℝ ℝ ℝ) := by
      filter_upwards [continuousAt_fst.tendsto.eventually (hξ.eventually (by norm_num))] with s hs
      have h := (hs.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt.comp s
        (fst ℝ ℝ ℝ).hasFDerivAt
      rw [show fξ = (fun r ↦ xiCoeff X r 0) ∘ Prod.fst from rfl, h.fderiv]
      ext <;> simp [mul_comm]
    have hξ' := contDiffAt_two_deriv_diff hξ
    have hfd := (hξ'.hasDerivAt.hasFDerivAt.comp (t, u) (fst ℝ ℝ ℝ).hasFDerivAt).smul_const
      (fst ℝ ℝ ℝ)
    rw [hev.fderiv_eq,
      show (fun s : ℝ × ℝ ↦ (deriv (fun r ↦ xiCoeff X r 0) s.1) • (fst ℝ ℝ ℝ)) =
        fun s ↦ ((deriv (fun r ↦ xiCoeff X r 0) ∘ ⇑(fst ℝ ℝ ℝ)) s) • (fst ℝ ℝ ℝ) from rfl,
      hfd.fderiv]
    simp
  rw [hd1 0 a, hd1 1 v, hd2]; ring

private lemma hasFDerivAt_chi1 {X : Manifold.PointVectorField 1}
    (hproj : IsProjectableSymmetry X) {q₁ : PtJet1}
    (hξ : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) q₁.1)
    (hη : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (q₁.1, q₁.2.1)) :
    ∃ Lχ : PtJet1 →L[ℝ] PtJet1, HasFDerivAt (chi1 X) Lχ q₁ ∧
      ∀ d : PtJet1, Lχ d =
        (d.1 * deriv (fun s ↦ xiCoeff X s 0) q₁.1,
         fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (q₁.1, q₁.2.1) (d.1, d.2.1),
         fderiv ℝ (fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2)) (q₁.1, q₁.2.1)
             (d.1, d.2.1) (1, q₁.2.2) +
           fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (q₁.1, q₁.2.1) (0, d.2.2) -
           d.2.2 * deriv (fun s ↦ xiCoeff X s 0) q₁.1 -
           q₁.2.2 * d.1 * deriv (deriv (fun s ↦ xiCoeff X s 0)) q₁.1) := by
  let ξ := fun s ↦ xiCoeff X s 0
  let η := fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2
  have h1v : HasFDerivAt (fun r : PtJet1 ↦ ((1 : ℝ), r.2.2)) ((0 : PtJet1 →L[ℝ] ℝ).prod pt1VCLM)
      q₁ := (hasFDerivAt_const (1 : ℝ) q₁).prodMk pt1VCLM.hasFDerivAt
  have hξ1 := (hξ.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt.comp q₁
    (fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  have hη1 := (hη.differentiableAt (by norm_num)).hasFDerivAt.comp q₁ pt1BaseCLM.hasFDerivAt
  obtain ⟨Aη, hAη, hAη_eq⟩ := hasFDerivAt_fderiv_apply (g := pt1BaseCLM) hη
    pt1BaseCLM.hasFDerivAt h1v
  have hξ'c := (contDiffAt_two_deriv_diff hξ).hasDerivAt.hasFDerivAt.comp q₁
    (fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  have hprod := hξ1.prodMk (hη1.prodMk (hAη.fun_sub (pt1VCLM.hasFDerivAt.fun_mul hξ'c)))
  have hev : chi1 X =ᶠ[𝓝 q₁] fun r : PtJet1 ↦
      (ξ r.1, η (r.1, r.2.1), fderiv ℝ η (r.1, r.2.1) (1, r.2.2) - r.2.2 * deriv ξ r.1) := by
    filter_upwards [continuousAt_fst.tendsto.eventually (hξ.eventually (by norm_num))] with r hr
    rw [chi1_def, (isProjectableSymmetry_iff X).mp hproj r.1 r.2.1 0,
      zeta1_of_projectable hproj (hr.differentiableAt (by norm_num))]
  refine ⟨_, hprod.congr_of_eventuallyEq hev, fun d ↦ ?_⟩
  have hA := hAη_eq d
  simp only [pt1BaseCLM, pt1VCLM, ContinuousLinearMap.prod_apply, comp_apply, coe_fst', coe_snd',
    zero_apply] at hA
  refine Prod.ext (by simp [mul_comm]) (Prod.ext (by simp [pt1BaseCLM]) ?_)
  simp only [ContinuousLinearMap.prod_apply, sub_apply, add_apply, smul_apply, comp_apply,
    coe_fst', coe_snd', smul_eq_mul, pt1VCLM, toSpanSingleton_apply, Function.comp_apply, hA]; ring

private lemma chi1_fderiv_dtTangent1 {X : Manifold.PointVectorField 1}
    (hproj : IsProjectableSymmetry X) {q : PtJet2}
    (hξ : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) q.1)
    (hη : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (q.1, q.2.1))
    {Lχ : PtJet1 →L[ℝ] PtJet1} (hLχ : HasFDerivAt (chi1 X) Lχ (ptJet2To1 q)) :
    Lχ (dtTangent1 q) =
      (0, zeta1 X q.1 q.2.1 q.2.2.1, zeta2 X q.1 q.2.1 q.2.2.1 q.2.2.2) +
        deriv (fun s ↦ xiCoeff X s 0) q.1 • dtTangent1 q := by
  have hξ' : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) (ptJet2To1 q).1 := by
    simpa [ptJet2To1_def] using hξ
  have hη' : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2)
      ((ptJet2To1 q).1, (ptJet2To1 q).2.1) := by simpa [ptJet2To1_def] using hη
  obtain ⟨Lχ', hLχ', hEq⟩ := hasFDerivAt_chi1 hproj (q₁ := ptJet2To1 q) hξ' hη'
  rw [hLχ.unique hLχ', hEq (dtTangent1 q),
    zeta1_of_projectable hproj (hξ.differentiableAt (by norm_num)),
    zeta2_of_projectable hproj hξ hη, dtTangent1_def, ptJet2To1_def]
  ext <;> simp <;> ring

private lemma hasFDerivAt_lagInvarianceExpr {X : Manifold.PointVectorField 1} {L : LagJet → ℝ}
    (hproj : IsProjectableSymmetry X) {p : LagJet} (hL : ContDiffAt ℝ 2 L p)
    (hξ1 : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) p.1.1)
    (hξ2 : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) p.2.1)
    (hη1 : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.1.1, p.1.2.1))
    (hη2 : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.2.1, p.2.2.1)) :
    ∃ (Lχ₁ Lχ₂ : PtJet1 →L[ℝ] PtJet1) (LM : LagJet →L[ℝ] ℝ),
      HasFDerivAt (chi1 X) Lχ₁ p.1 ∧ HasFDerivAt (chi1 X) Lχ₂ p.2 ∧
      HasFDerivAt (lagInvarianceExpr X L) LM p ∧
      ∀ dp : LagJet, LM dp =
        fderiv ℝ (fderiv ℝ L) p dp (chi1 X p.1, chi1 X p.2) +
          fderiv ℝ L p (Lχ₁ dp.1, Lχ₂ dp.2) +
          fderiv ℝ L p dp * deriv (fun s ↦ xiCoeff X s 0) p.1.1 +
          L p * (dp.1.1 * deriv (deriv (fun s ↦ xiCoeff X s 0)) p.1.1) := by
  obtain ⟨Lχ₁, hLχ₁, _⟩ := hasFDerivAt_chi1 hproj hξ1 hη1
  obtain ⟨Lχ₂, hLχ₂, _⟩ := hasFDerivAt_chi1 hproj hξ2 hη2
  have hχ := (hLχ₁.comp p (fst ℝ PtJet1 PtJet1).hasFDerivAt).prodMk
    (hLχ₂.comp p (snd ℝ PtJet1 PtJet1).hasFDerivAt)
  obtain ⟨A1, hA1, hA1_eq⟩ := hasFDerivAt_fderiv_apply hL (hasFDerivAt_id p) hχ
  have hξ'c := ((contDiffAt_two_deriv_diff hξ1).hasDerivAt.hasFDerivAt.comp p.1
    (fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt).comp p (fst ℝ PtJet1 PtJet1).hasFDerivAt
  have h2 := (hL.differentiableAt (by norm_num)).hasFDerivAt.fun_mul hξ'c
  have hev : lagInvarianceExpr X L =ᶠ[𝓝 p] fun r : LagJet ↦
      fderiv ℝ L r (chi1 X r.1, chi1 X r.2) + L r * deriv (fun s ↦ xiCoeff X s 0) r.1.1 := by
    have hc : ContinuousAt (fun r : LagJet ↦ r.1.1) p := by fun_prop
    filter_upwards [hc.tendsto.eventually (hξ1.eventually (by norm_num))] with r hr
    rw [lagInvarianceExpr_def, prolongLag_def,
      totalDerivPt1_xi_of_projectable hproj (hr.differentiableAt (by norm_num))]
  refine ⟨Lχ₁, Lχ₂, _, hLχ₁, hLχ₂, (hA1.fun_add h2).congr_of_eventuallyEq hev, fun dp ↦ ?_⟩
  have hA := hA1_eq dp
  simp only [add_apply, smul_apply, ContinuousLinearMap.prod_apply, comp_apply, id_apply,
    coe_fst', coe_snd', smul_eq_mul, toSpanSingleton_apply, id_eq, Function.comp_apply] at hA ⊢
  rw [hA]; ring

/-- Pointwise differentiability of `lagInvarianceExpr X L` under `C²` regularity of `L`, `ξ`,
and `η`. -/
theorem differentiableAt_lagInvarianceExpr {X : Manifold.PointVectorField 1} {L : LagJet → ℝ}
    (hproj : IsProjectableSymmetry X) {p : LagJet} (hL : ContDiffAt ℝ 2 L p)
    (hξ1 : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) p.1.1)
    (hξ2 : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) p.2.1)
    (hη1 : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.1.1, p.1.2.1))
    (hη2 : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.2.1, p.2.2.1)) :
    DifferentiableAt ℝ (lagInvarianceExpr X L) p := by
  obtain ⟨_, _, _, _, _, hM, _⟩ := hasFDerivAt_lagInvarianceExpr hproj hL hξ1 hξ2 hη1 hη2
  exact hM.differentiableAt

private lemma lagPartialV_lagInvarianceExpr_eq {X : Manifold.PointVectorField 1} {L : LagJet → ℝ}
    (hproj : IsProjectableSymmetry X) {p : LagJet} (hL : ContDiffAt ℝ 2 L p)
    (hξ1 : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) p.1.1)
    (hξ2 : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) p.2.1)
    (hη1 : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.1.1, p.1.2.1))
    (hη2 : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.2.1, p.2.2.1)) :
    lagPartialV (lagInvarianceExpr X L) p =
      fderiv ℝ (fderiv ℝ L) p (chi1 X p.1, chi1 X p.2) lagEV +
        fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.1.1, p.1.2.1) (0, 1) *
          fderiv ℝ L p lagEV := by
  obtain ⟨Lχ₁, Lχ₂, _, hLχ₁, hLχ₂, hM, hM_eq⟩ :=
    hasFDerivAt_lagInvarianceExpr hproj hL hξ1 hξ2 hη1 hη2
  obtain ⟨Lχ₁', hLχ₁', hEq₁⟩ := hasFDerivAt_chi1 hproj hξ1 hη1
  obtain ⟨Lχ₂', hLχ₂', hEq₂⟩ := hasFDerivAt_chi1 hproj hξ2 hη2
  have hv : (Lχ₁' (0, 0, 1), Lχ₂' (0, 0, 0)) =
      (fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.1.1, p.1.2.1) (0, 1) -
        deriv (fun s ↦ xiCoeff X s 0) p.1.1) • lagEV := by
    rw [hEq₁ (0, 0, 1), hEq₂ (0, 0, 0)]
    have hz : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
    ext <;> simp [hz]
  rw [lagPartialV_eq_fderiv hM.differentiableAt, hM.fderiv, hM_eq lagEV,
    hLχ₁.unique hLχ₁', hLχ₂.unique hLχ₂', hv, map_smul, smul_eq_mul, d2_symm hL lagEV]
  simp only [zero_mul, mul_zero, add_zero]; ring

private lemma lagPartialVm_lagInvarianceExpr_eq {X : Manifold.PointVectorField 1} {L : LagJet → ℝ}
    (hproj : IsProjectableSymmetry X) {p : LagJet} (hL : ContDiffAt ℝ 2 L p)
    (hξ1 : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) p.1.1)
    (hξ2 : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) p.2.1)
    (hη1 : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.1.1, p.1.2.1))
    (hη2 : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.2.1, p.2.2.1)) :
    lagPartialVm (lagInvarianceExpr X L) p =
      fderiv ℝ (fderiv ℝ L) p (chi1 X p.1, chi1 X p.2) lagEVm +
        (fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.2.1, p.2.2.1) (0, 1) +
          deriv (fun s ↦ xiCoeff X s 0) p.1.1 - deriv (fun s ↦ xiCoeff X s 0) p.2.1) *
          fderiv ℝ L p lagEVm := by
  obtain ⟨Lχ₁, Lχ₂, _, hLχ₁, hLχ₂, hM, hM_eq⟩ :=
    hasFDerivAt_lagInvarianceExpr hproj hL hξ1 hξ2 hη1 hη2
  obtain ⟨Lχ₁', hLχ₁', hEq₁⟩ := hasFDerivAt_chi1 hproj hξ1 hη1
  obtain ⟨Lχ₂', hLχ₂', hEq₂⟩ := hasFDerivAt_chi1 hproj hξ2 hη2
  have hv : (Lχ₁' (0, 0, 0), Lχ₂' (0, 0, 1)) =
      (fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.2.1, p.2.2.1) (0, 1) -
        deriv (fun s ↦ xiCoeff X s 0) p.2.1) • lagEVm := by
    rw [hEq₁ (0, 0, 0), hEq₂ (0, 0, 1)]
    have hz : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
    ext <;> simp [hz]
  rw [lagPartialVm_eq_fderiv hM.differentiableAt, hM.fderiv, hM_eq lagEVm,
    hLχ₁.unique hLχ₁', hLχ₂.unique hLχ₂', hv, map_smul, smul_eq_mul, d2_symm hL lagEVm]
  simp only [zero_mul, mul_zero, add_zero]; ring

private lemma hasFDerivAt_lagPartialV_lagInvarianceExpr {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} (hproj : IsProjectableSymmetry X) {p : LagJet} (hL : ContDiffAt ℝ 3 L p)
    (hξ1 : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) p.1.1)
    (hξ2 : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) p.2.1)
    (hη1 : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.1.1, p.1.2.1))
    (hη2 : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.2.1, p.2.2.1)) :
    ∃ (Lχ₁ Lχ₂ : PtJet1 →L[ℝ] PtJet1) (A : LagJet →L[ℝ] ℝ),
      HasFDerivAt (chi1 X) Lχ₁ p.1 ∧ HasFDerivAt (chi1 X) Lχ₂ p.2 ∧
      HasFDerivAt (lagPartialV (lagInvarianceExpr X L)) A p ∧
      ∀ dp : LagJet, A dp =
        fderiv ℝ (fderiv ℝ (fderiv ℝ L)) p dp (chi1 X p.1, chi1 X p.2) lagEV +
          fderiv ℝ (fderiv ℝ L) p (Lχ₁ dp.1, Lχ₂ dp.2) lagEV +
          fderiv ℝ (fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2)) (p.1.1, p.1.2.1)
              (dp.1.1, dp.1.2.1) (0, 1) * fderiv ℝ L p lagEV +
          fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.1.1, p.1.2.1) (0, 1) *
            fderiv ℝ (fderiv ℝ L) p dp lagEV := by
  obtain ⟨Lχ₁, hLχ₁, _⟩ := hasFDerivAt_chi1 hproj hξ1 hη1
  obtain ⟨Lχ₂, hLχ₂, _⟩ := hasFDerivAt_chi1 hproj hξ2 hη2
  have hχ := (hLχ₁.comp p (fst ℝ PtJet1 PtJet1).hasFDerivAt).prodMk
    (hLχ₂.comp p (snd ℝ PtJet1 PtJet1).hasFDerivAt)
  obtain ⟨A1, hA1, hA1_eq⟩ := hasFDerivAt_fderiv2_apply_const lagEV hL (hasFDerivAt_id p) hχ
  have hbase : HasFDerivAt (pt1BaseCLM.comp (fst ℝ PtJet1 PtJet1))
      (pt1BaseCLM.comp (fst ℝ PtJet1 PtJet1)) p := ContinuousLinearMap.hasFDerivAt _
  obtain ⟨Aη, hAη, hAη_eq⟩ := hasFDerivAt_fderiv_apply (g := pt1BaseCLM.comp (fst ℝ PtJet1 PtJet1))
    hη1 hbase (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) p)
  obtain ⟨AL, hAL, hAL_eq⟩ :=
    hasFDerivAt_fderiv_apply (hL.of_le (by norm_num)) (hasFDerivAt_id p)
      (hasFDerivAt_const lagEV p)
  have hev : lagPartialV (lagInvarianceExpr X L) =ᶠ[𝓝 p] fun r : LagJet ↦
      fderiv ℝ (fderiv ℝ L) r (chi1 X r.1, chi1 X r.2) lagEV +
        fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (r.1.1, r.1.2.1) (0, 1) *
          fderiv ℝ L r lagEV := by
    filter_upwards [hL.eventually (by norm_num),
      (show ContinuousAt (fun r : LagJet ↦ r.1.1) p by fun_prop).tendsto.eventually
        (hξ1.eventually (by norm_num)),
      (show ContinuousAt (fun r : LagJet ↦ r.2.1) p by fun_prop).tendsto.eventually
        (hξ2.eventually (by norm_num)),
      (show ContinuousAt (fun r : LagJet ↦ (r.1.1, r.1.2.1)) p by fun_prop).tendsto.eventually
        (hη1.eventually (by norm_num)),
      (show ContinuousAt (fun r : LagJet ↦ (r.2.1, r.2.2.1)) p by fun_prop).tendsto.eventually
        (hη2.eventually (by norm_num))] with r hrL hrξ1 hrξ2 hrη1 hrη2
    exact lagPartialV_lagInvarianceExpr_eq hproj (hrL.of_le (by norm_num)) hrξ1 hrξ2 hrη1 hrη2
  refine ⟨Lχ₁, Lχ₂, _, hLχ₁, hLχ₂, (hA1.fun_add (hAη.fun_mul hAL)).congr_of_eventuallyEq hev,
    fun dp ↦ ?_⟩
  have h1 := hA1_eq dp; have h2 := hAη_eq dp; have h3 := hAL_eq dp
  simp only [pt1BaseCLM, add_apply, smul_apply, ContinuousLinearMap.prod_apply, comp_apply,
    id_apply, coe_fst', coe_snd', zero_apply, map_zero, add_zero, smul_eq_mul, id_eq,
    Function.comp_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3]; ring

private lemma hasFDerivAt_lagPartialVm_lagInvarianceExpr {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} (hproj : IsProjectableSymmetry X) {p : LagJet} (hL : ContDiffAt ℝ 3 L p)
    (hξ1 : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) p.1.1)
    (hξ2 : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) p.2.1)
    (hη1 : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.1.1, p.1.2.1))
    (hη2 : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.2.1, p.2.2.1)) :
    ∃ (Lχ₁ Lχ₂ : PtJet1 →L[ℝ] PtJet1) (A : LagJet →L[ℝ] ℝ),
      HasFDerivAt (chi1 X) Lχ₁ p.1 ∧ HasFDerivAt (chi1 X) Lχ₂ p.2 ∧
      HasFDerivAt (lagPartialVm (lagInvarianceExpr X L)) A p ∧
      ∀ dp : LagJet, A dp =
        fderiv ℝ (fderiv ℝ (fderiv ℝ L)) p dp (chi1 X p.1, chi1 X p.2) lagEVm +
          fderiv ℝ (fderiv ℝ L) p (Lχ₁ dp.1, Lχ₂ dp.2) lagEVm +
          (fderiv ℝ (fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2)) (p.2.1, p.2.2.1)
              (dp.2.1, dp.2.2.1) (0, 1) +
            dp.1.1 * deriv (deriv (fun s ↦ xiCoeff X s 0)) p.1.1 -
            dp.2.1 * deriv (deriv (fun s ↦ xiCoeff X s 0)) p.2.1) * fderiv ℝ L p lagEVm +
          (fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.2.1, p.2.2.1) (0, 1) +
            deriv (fun s ↦ xiCoeff X s 0) p.1.1 - deriv (fun s ↦ xiCoeff X s 0) p.2.1) *
            fderiv ℝ (fderiv ℝ L) p dp lagEVm := by
  obtain ⟨Lχ₁, hLχ₁, _⟩ := hasFDerivAt_chi1 hproj hξ1 hη1
  obtain ⟨Lχ₂, hLχ₂, _⟩ := hasFDerivAt_chi1 hproj hξ2 hη2
  have hχ := (hLχ₁.comp p (fst ℝ PtJet1 PtJet1).hasFDerivAt).prodMk
    (hLχ₂.comp p (snd ℝ PtJet1 PtJet1).hasFDerivAt)
  obtain ⟨A1, hA1, hA1_eq⟩ := hasFDerivAt_fderiv2_apply_const lagEVm hL (hasFDerivAt_id p) hχ
  have hbase : HasFDerivAt (pt1BaseCLM.comp (snd ℝ PtJet1 PtJet1))
      (pt1BaseCLM.comp (snd ℝ PtJet1 PtJet1)) p := ContinuousLinearMap.hasFDerivAt _
  obtain ⟨Aη, hAη, hAη_eq⟩ := hasFDerivAt_fderiv_apply (g := pt1BaseCLM.comp (snd ℝ PtJet1 PtJet1))
    hη2 hbase (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) p)
  have hξ1'c := ((contDiffAt_two_deriv_diff hξ1).hasDerivAt.hasFDerivAt.comp p.1
    (fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt).comp p (fst ℝ PtJet1 PtJet1).hasFDerivAt
  have hξ2'c := ((contDiffAt_two_deriv_diff hξ2).hasDerivAt.hasFDerivAt.comp p.2
    (fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt).comp p (snd ℝ PtJet1 PtJet1).hasFDerivAt
  obtain ⟨AL, hAL, hAL_eq⟩ :=
    hasFDerivAt_fderiv_apply (hL.of_le (by norm_num)) (hasFDerivAt_id p)
      (hasFDerivAt_const lagEVm p)
  have hev : lagPartialVm (lagInvarianceExpr X L) =ᶠ[𝓝 p] fun r : LagJet ↦
      fderiv ℝ (fderiv ℝ L) r (chi1 X r.1, chi1 X r.2) lagEVm +
        (fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (r.2.1, r.2.2.1) (0, 1) +
          deriv (fun s ↦ xiCoeff X s 0) r.1.1 - deriv (fun s ↦ xiCoeff X s 0) r.2.1) *
          fderiv ℝ L r lagEVm := by
    filter_upwards [hL.eventually (by norm_num),
      (show ContinuousAt (fun r : LagJet ↦ r.1.1) p by fun_prop).tendsto.eventually
        (hξ1.eventually (by norm_num)),
      (show ContinuousAt (fun r : LagJet ↦ r.2.1) p by fun_prop).tendsto.eventually
        (hξ2.eventually (by norm_num)),
      (show ContinuousAt (fun r : LagJet ↦ (r.1.1, r.1.2.1)) p by fun_prop).tendsto.eventually
        (hη1.eventually (by norm_num)),
      (show ContinuousAt (fun r : LagJet ↦ (r.2.1, r.2.2.1)) p by fun_prop).tendsto.eventually
        (hη2.eventually (by norm_num))] with r hrL hrξ1 hrξ2 hrη1 hrη2
    exact lagPartialVm_lagInvarianceExpr_eq hproj (hrL.of_le (by norm_num)) hrξ1 hrξ2 hrη1 hrη2
  refine ⟨Lχ₁, Lχ₂, _, hLχ₁, hLχ₂,
    (hA1.fun_add (((hAη.fun_add hξ1'c).fun_sub hξ2'c).fun_mul hAL)).congr_of_eventuallyEq hev,
    fun dp ↦ ?_⟩
  have h1 := hA1_eq dp; have h2 := hAη_eq dp; have h3 := hAL_eq dp
  simp only [pt1BaseCLM, add_apply, sub_apply, smul_apply, ContinuousLinearMap.prod_apply,
    comp_apply, id_apply, coe_fst', coe_snd', zero_apply, toSpanSingleton_apply, map_zero,
    add_zero, smul_eq_mul, id_eq, Function.comp_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3]; ring

/-- Differentiability of `lagPartialV (lagInvarianceExpr X L)` at `p`. -/
theorem differentiableAt_lagPartialV_lagInvarianceExpr {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} (hproj : IsProjectableSymmetry X) {p : LagJet} (hL : ContDiffAt ℝ 3 L p)
    (hξ1 : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) p.1.1)
    (hξ2 : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) p.2.1)
    (hη1 : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.1.1, p.1.2.1))
    (hη2 : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.2.1, p.2.2.1)) :
    DifferentiableAt ℝ (lagPartialV (lagInvarianceExpr X L)) p := by
  obtain ⟨_, _, _, _, _, hA, _⟩ :=
    hasFDerivAt_lagPartialV_lagInvarianceExpr hproj hL hξ1 hξ2 hη1 hη2
  exact hA.differentiableAt

/-- Differentiability of `lagPartialVm (lagInvarianceExpr X L)` at `p`. -/
theorem differentiableAt_lagPartialVm_lagInvarianceExpr {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} (hproj : IsProjectableSymmetry X) {p : LagJet} (hL : ContDiffAt ℝ 3 L p)
    (hξ1 : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) p.1.1)
    (hξ2 : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) p.2.1)
    (hη1 : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.1.1, p.1.2.1))
    (hη2 : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (p.2.1, p.2.2.1)) :
    DifferentiableAt ℝ (lagPartialVm (lagInvarianceExpr X L)) p := by
  obtain ⟨_, _, _, _, _, hA, _⟩ :=
    hasFDerivAt_lagPartialVm_lagInvarianceExpr hproj hL hξ1 hξ2 hη1 hη2
  exact hA.differentiableAt

/-! ### 5. Fréchet formulas for `elsgoltsDeriv` and `horizVarDeriv` -/

private lemma elsgoltsDeriv_eq_fderiv {L : LagJet → ℝ} {z : DODEJet}
    (hL0 : ContDiffAt ℝ 2 L (dodeToLag z)) (hLp : ContDiffAt ℝ 2 L (dodeToLagPlus z)) :
    elsgoltsDeriv L z =
      fderiv ℝ L (dodeToLag z) lagEU + fderiv ℝ L (dodeToLagPlus z) lagEUm -
        fderiv ℝ (fderiv ℝ L) (dodeToLag z) (dtTangent1 z.2.1, dtTangent1 z.2.2) lagEV -
        fderiv ℝ (fderiv ℝ L) (dodeToLagPlus z) (dtTangent1 z.1, dtTangent1 z.2.1) lagEVm := by
  have hL0' : ContDiffAt ℝ 2 L (diffToLag0CLM (dodeToDiffInt z)) := by
    rwa [diffToLag0_dodeToDiffInt]
  have hLp' : ContDiffAt ℝ 2 L (diffToLagPlusCLM (dodeToDiffInt z)) := by
    rwa [diffToLagPlus_dodeToDiffInt]
  obtain ⟨Av, hAv, hAv_eq⟩ := hasFDerivAt_fderiv_apply (g := diffToLag0CLM) hL0'
    diffToLag0CLM.hasFDerivAt (hasFDerivAt_const lagEV (dodeToDiffInt z))
  obtain ⟨Avm, hAvm, hAvm_eq⟩ := hasFDerivAt_fderiv_apply (g := diffToLagPlusCLM) hLp'
    diffToLagPlusCLM.hasFDerivAt (hasFDerivAt_const lagEVm (dodeToDiffInt z))
  have hev0 : (fun r : DiffIntJet ↦ lagPartialV L (r.2.1, r.2.2)) =ᶠ[𝓝 (dodeToDiffInt z)]
      fun r : DiffIntJet ↦ fderiv ℝ L (diffToLag0CLM r) lagEV := by
    filter_upwards [diffToLag0CLM.continuous.continuousAt.tendsto.eventually
      (hL0'.eventually (by norm_num))] with r hr
    exact lagPartialV_eq_fderiv (hr.differentiableAt (by norm_num))
  have hevp : (fun r : DiffIntJet ↦ lagPartialVm L (r.1, r.2.1)) =ᶠ[𝓝 (dodeToDiffInt z)]
      fun r : DiffIntJet ↦ fderiv ℝ L (diffToLagPlusCLM r) lagEVm := by
    filter_upwards [diffToLagPlusCLM.continuous.continuousAt.tendsto.eventually
      (hLp'.eventually (by norm_num))] with r hr
    exact lagPartialVm_eq_fderiv (hr.differentiableAt (by norm_num))
  have hsum := (hAv.congr_of_eventuallyEq hev0).fun_add (hAvm.congr_of_eventuallyEq hevp)
  rw [elsgoltsDeriv_def, lagPartialU_eq_fderiv (hL0.differentiableAt (by norm_num)),
    lagPartialUm_eq_fderiv (hLp.differentiableAt (by norm_num)), totalDerivBar_def, hsum.fderiv,
    add_apply, hAv_eq, hAvm_eq, diffToLag0_dodeToDiffInt, diffToLagPlus_dodeToDiffInt]
  simp only [diffToLag0CLM, diffToLagPlusCLM, ContinuousLinearMap.prod_apply, comp_apply, coe_fst',
    coe_snd', zero_apply, map_zero, add_zero]; ring

private lemma hasFDerivAt_elsgoltsDeriv {L : LagJet → ℝ} {z : DODEJet}
    (hL0 : ContDiffAt ℝ 3 L (dodeToLag z)) (hLp : ContDiffAt ℝ 3 L (dodeToLagPlus z)) :
    ∃ A : DODEJet →L[ℝ] ℝ, HasFDerivAt (elsgoltsDeriv L) A z ∧
      ∀ dz : DODEJet, A dz =
        fderiv ℝ (fderiv ℝ L) (dodeToLag z) (dodeToLag dz) lagEU +
          fderiv ℝ (fderiv ℝ L) (dodeToLagPlus z) (dodeToLagPlus dz) lagEUm -
          fderiv ℝ (fderiv ℝ (fderiv ℝ L)) (dodeToLag z) (dodeToLag dz)
            (dtTangent1 z.2.1, dtTangent1 z.2.2) lagEV -
          fderiv ℝ (fderiv ℝ L) (dodeToLag z) (dtTangent1Lin dz.2.1, dtTangent1Lin dz.2.2) lagEV -
          fderiv ℝ (fderiv ℝ (fderiv ℝ L)) (dodeToLagPlus z) (dodeToLagPlus dz)
            (dtTangent1 z.1, dtTangent1 z.2.1) lagEVm -
          fderiv ℝ (fderiv ℝ L) (dodeToLagPlus z)
            (dtTangent1Lin dz.1, dtTangent1Lin dz.2.1) lagEVm := by
  have hg0 : HasFDerivAt dodeToLag dodeToLagCLM z := dodeToLag_eq_clm ▸ dodeToLagCLM.hasFDerivAt
  have hgp : HasFDerivAt dodeToLagPlus dodeToLagPlusCLM z :=
    dodeToLagPlus_eq_clm ▸ dodeToLagPlusCLM.hasFDerivAt
  obtain ⟨A1, hA1, hA1_eq⟩ :=
    hasFDerivAt_fderiv_apply (hL0.of_le (by norm_num)) hg0 (hasFDerivAt_const lagEU z)
  obtain ⟨A2, hA2, hA2_eq⟩ :=
    hasFDerivAt_fderiv_apply (hLp.of_le (by norm_num)) hgp (hasFDerivAt_const lagEUm z)
  obtain ⟨A3, hA3, hA3_eq⟩ := hasFDerivAt_fderiv2_apply_const lagEV hL0 hg0 (hasFDerivAt_dodeW0 z)
  obtain ⟨A4, hA4, hA4_eq⟩ := hasFDerivAt_fderiv2_apply_const lagEVm hLp hgp (hasFDerivAt_dodeWp z)
  have hev : elsgoltsDeriv L =ᶠ[𝓝 z] fun r : DODEJet ↦
      fderiv ℝ L (dodeToLag r) lagEU + fderiv ℝ L (dodeToLagPlus r) lagEUm -
        fderiv ℝ (fderiv ℝ L) (dodeToLag r) (dtTangent1 r.2.1, dtTangent1 r.2.2) lagEV -
        fderiv ℝ (fderiv ℝ L) (dodeToLagPlus r) (dtTangent1 r.1, dtTangent1 r.2.1) lagEVm := by
    have hc0 : ContinuousAt dodeToLag z := dodeToLag_eq_clm ▸ dodeToLagCLM.continuous.continuousAt
    have hcp : ContinuousAt dodeToLagPlus z :=
      dodeToLagPlus_eq_clm ▸ dodeToLagPlusCLM.continuous.continuousAt
    filter_upwards [hc0.tendsto.eventually (hL0.eventually (by norm_num)),
      hcp.tendsto.eventually (hLp.eventually (by norm_num))] with r hr0 hrp
    exact elsgoltsDeriv_eq_fderiv (hr0.of_le (by norm_num)) (hrp.of_le (by norm_num))
  refine ⟨_, (((hA1.fun_add hA2).fun_sub hA3).fun_sub hA4).congr_of_eventuallyEq hev, fun dz ↦ ?_⟩
  have h1 := hA1_eq dz; have h2 := hA2_eq dz; have h3 := hA3_eq dz; have h4 := hA4_eq dz
  simp only [dodeW0Lin, dodeWpLin, add_apply, sub_apply, ContinuousLinearMap.prod_apply, comp_apply,
    coe_fst', coe_snd', zero_apply, map_zero, add_zero, ← dodeToLag_eq_clm,
    ← dodeToLagPlus_eq_clm] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]; ring

private lemma horizVarDeriv_eq_fderiv {L : LagJet → ℝ} {z : DODEJet}
    (hL0 : ContDiffAt ℝ 2 L (dodeToLag z)) (hLp : ContDiffAt ℝ 2 L (dodeToLagPlus z)) :
    horizVarDeriv L z =
      fderiv ℝ L (dodeToLag z) lagET + fderiv ℝ L (dodeToLagPlus z) lagETm +
        z.2.1.2.2.2 * (fderiv ℝ L (dodeToLag z) lagEV + fderiv ℝ L (dodeToLagPlus z) lagEVm) +
        z.2.1.2.2.1 * (fderiv ℝ (fderiv ℝ L) (dodeToLag z)
            (dtTangent1 z.2.1, dtTangent1 z.2.2) lagEV +
          fderiv ℝ (fderiv ℝ L) (dodeToLagPlus z)
            (dtTangent1 z.1, dtTangent1 z.2.1) lagEVm) -
        fderiv ℝ L (dodeToLag z) (dtTangent1 z.2.1, dtTangent1 z.2.2) := by
  have hL0' : ContDiffAt ℝ 2 L (diffToLag0CLM (dodeToDiffInt z)) := by
    rwa [diffToLag0_dodeToDiffInt]
  have hLp' : ContDiffAt ℝ 2 L (diffToLagPlusCLM (dodeToDiffInt z)) := by
    rwa [diffToLagPlus_dodeToDiffInt]
  obtain ⟨Av, hAv, hAv_eq⟩ := hasFDerivAt_fderiv_apply (g := diffToLag0CLM) hL0'
    diffToLag0CLM.hasFDerivAt (hasFDerivAt_const lagEV (dodeToDiffInt z))
  obtain ⟨Avm, hAvm, hAvm_eq⟩ := hasFDerivAt_fderiv_apply (g := diffToLagPlusCLM) hLp'
    diffToLagPlusCLM.hasFDerivAt (hasFDerivAt_const lagEVm (dodeToDiffInt z))
  have hL0c := (hL0'.differentiableAt (by norm_num)).hasFDerivAt.comp (dodeToDiffInt z)
    diffToLag0CLM.hasFDerivAt
  have hev : (fun r : DiffIntJet ↦
      r.2.1.2.2 * (lagPartialV L (r.2.1, r.2.2) + lagPartialVm L (r.1, r.2.1)) -
        L (r.2.1, r.2.2)) =ᶠ[𝓝 (dodeToDiffInt z)]
      fun r : DiffIntJet ↦
        diffVCLM r * (fderiv ℝ L (diffToLag0CLM r) lagEV +
          fderiv ℝ L (diffToLagPlusCLM r) lagEVm) - L (diffToLag0CLM r) := by
    filter_upwards [diffToLag0CLM.continuous.continuousAt.tendsto.eventually
        (hL0'.eventually (by norm_num)),
      diffToLagPlusCLM.continuous.continuousAt.tendsto.eventually
        (hLp'.eventually (by norm_num))] with r hr0 hrp
    have hr0' : ContDiffAt ℝ 2 L (r.2.1, r.2.2) := hr0
    have hrp' : ContDiffAt ℝ 2 L (r.1, r.2.1) := hrp
    rw [lagPartialV_eq_fderiv (hr0'.differentiableAt (by norm_num)),
      lagPartialVm_eq_fderiv (hrp'.differentiableAt (by norm_num))]; rfl
  have htot :=
    ((diffVCLM.hasFDerivAt.fun_mul (hAv.fun_add hAvm)).fun_sub hL0c).congr_of_eventuallyEq hev
  rw [horizVarDeriv_def, lagPartialT_eq_fderiv (hL0.differentiableAt (by norm_num)),
    lagPartialTm_eq_fderiv (hLp.differentiableAt (by norm_num)), totalDerivBar_def, htot.fderiv]
  simp only [sub_apply, add_apply, smul_apply, comp_apply, smul_eq_mul, hAv_eq, hAvm_eq,
    diffToLag0_dodeToDiffInt, diffToLagPlus_dodeToDiffInt, zero_apply, map_zero, add_zero]
  simp only [diffToLag0CLM, diffToLagPlusCLM, diffVCLM, pt1VCLM, ContinuousLinearMap.prod_apply,
    comp_apply, coe_fst', coe_snd', dodeToDiffInt_def, ptJet2To1_def, dtTangent1_def]
  ring

private lemma hasFDerivAt_horizVarDeriv {L : LagJet → ℝ} {z : DODEJet}
    (hL0 : ContDiffAt ℝ 3 L (dodeToLag z)) (hLp : ContDiffAt ℝ 3 L (dodeToLagPlus z)) :
    ∃ A : DODEJet →L[ℝ] ℝ, HasFDerivAt (horizVarDeriv L) A z ∧
      ∀ dz : DODEJet, A dz =
        fderiv ℝ (fderiv ℝ L) (dodeToLag z) (dodeToLag dz) lagET +
          fderiv ℝ (fderiv ℝ L) (dodeToLagPlus z) (dodeToLagPlus dz) lagETm +
          dz.2.1.2.2.2 *
            (fderiv ℝ L (dodeToLag z) lagEV + fderiv ℝ L (dodeToLagPlus z) lagEVm) +
          z.2.1.2.2.2 * (fderiv ℝ (fderiv ℝ L) (dodeToLag z) (dodeToLag dz) lagEV +
            fderiv ℝ (fderiv ℝ L) (dodeToLagPlus z) (dodeToLagPlus dz) lagEVm) +
          dz.2.1.2.2.1 * (fderiv ℝ (fderiv ℝ L) (dodeToLag z)
              (dtTangent1 z.2.1, dtTangent1 z.2.2) lagEV +
            fderiv ℝ (fderiv ℝ L) (dodeToLagPlus z)
              (dtTangent1 z.1, dtTangent1 z.2.1) lagEVm) +
          z.2.1.2.2.1 * (fderiv ℝ (fderiv ℝ (fderiv ℝ L)) (dodeToLag z) (dodeToLag dz)
              (dtTangent1 z.2.1, dtTangent1 z.2.2) lagEV +
            fderiv ℝ (fderiv ℝ L) (dodeToLag z)
              (dtTangent1Lin dz.2.1, dtTangent1Lin dz.2.2) lagEV +
            fderiv ℝ (fderiv ℝ (fderiv ℝ L)) (dodeToLagPlus z) (dodeToLagPlus dz)
              (dtTangent1 z.1, dtTangent1 z.2.1) lagEVm +
            fderiv ℝ (fderiv ℝ L) (dodeToLagPlus z)
              (dtTangent1Lin dz.1, dtTangent1Lin dz.2.1) lagEVm) -
          fderiv ℝ (fderiv ℝ L) (dodeToLag z) (dodeToLag dz)
            (dtTangent1 z.2.1, dtTangent1 z.2.2) -
          fderiv ℝ L (dodeToLag z) (dtTangent1Lin dz.2.1, dtTangent1Lin dz.2.2) := by
  have hg0 : HasFDerivAt dodeToLag dodeToLagCLM z := dodeToLag_eq_clm ▸ dodeToLagCLM.hasFDerivAt
  have hgp : HasFDerivAt dodeToLagPlus dodeToLagPlusCLM z :=
    dodeToLagPlus_eq_clm ▸ dodeToLagPlusCLM.hasFDerivAt
  obtain ⟨At0, hAt0, hAt0_eq⟩ :=
    hasFDerivAt_fderiv_apply (hL0.of_le (by norm_num)) hg0 (hasFDerivAt_const lagET z)
  obtain ⟨Atp, hAtp, hAtp_eq⟩ :=
    hasFDerivAt_fderiv_apply (hLp.of_le (by norm_num)) hgp (hasFDerivAt_const lagETm z)
  obtain ⟨Av0, hAv0, hAv0_eq⟩ :=
    hasFDerivAt_fderiv_apply (hL0.of_le (by norm_num)) hg0 (hasFDerivAt_const lagEV z)
  obtain ⟨Avp, hAvp, hAvp_eq⟩ :=
    hasFDerivAt_fderiv_apply (hLp.of_le (by norm_num)) hgp (hasFDerivAt_const lagEVm z)
  obtain ⟨Ad0, hAd0, hAd0_eq⟩ :=
    hasFDerivAt_fderiv2_apply_const lagEV hL0 hg0 (hasFDerivAt_dodeW0 z)
  obtain ⟨Adp, hAdp, hAdp_eq⟩ :=
    hasFDerivAt_fderiv2_apply_const lagEVm hLp hgp (hasFDerivAt_dodeWp z)
  obtain ⟨Aw0, hAw0, hAw0_eq⟩ :=
    hasFDerivAt_fderiv_apply (hL0.of_le (by norm_num)) hg0 (hasFDerivAt_dodeW0 z)
  have hev : horizVarDeriv L =ᶠ[𝓝 z] fun r : DODEJet ↦
      fderiv ℝ L (dodeToLag r) lagET + fderiv ℝ L (dodeToLagPlus r) lagETm +
        dodeACLM r * (fderiv ℝ L (dodeToLag r) lagEV + fderiv ℝ L (dodeToLagPlus r) lagEVm) +
        dodeVCLM r * (fderiv ℝ (fderiv ℝ L) (dodeToLag r)
            (dtTangent1 r.2.1, dtTangent1 r.2.2) lagEV +
          fderiv ℝ (fderiv ℝ L) (dodeToLagPlus r)
            (dtTangent1 r.1, dtTangent1 r.2.1) lagEVm) -
        fderiv ℝ L (dodeToLag r) (dtTangent1 r.2.1, dtTangent1 r.2.2) := by
    have hc0 : ContinuousAt dodeToLag z := dodeToLag_eq_clm ▸ dodeToLagCLM.continuous.continuousAt
    have hcp : ContinuousAt dodeToLagPlus z :=
      dodeToLagPlus_eq_clm ▸ dodeToLagPlusCLM.continuous.continuousAt
    filter_upwards [hc0.tendsto.eventually (hL0.eventually (by norm_num)),
      hcp.tendsto.eventually (hLp.eventually (by norm_num))] with r hr0 hrp
    exact horizVarDeriv_eq_fderiv (hr0.of_le (by norm_num)) (hrp.of_le (by norm_num))
  have h123 := (hAt0.fun_add hAtp).fun_add (dodeACLM.hasFDerivAt.fun_mul (hAv0.fun_add hAvp))
  have h1234 := h123.fun_add (dodeVCLM.hasFDerivAt.fun_mul (hAd0.fun_add hAdp))
  refine ⟨_, (h1234.fun_sub hAw0).congr_of_eventuallyEq hev, fun dz ↦ ?_⟩
  have h1 := hAt0_eq dz; have h2 := hAtp_eq dz; have h3 := hAv0_eq dz; have h4 := hAvp_eq dz
  have h5 := hAd0_eq dz; have h6 := hAdp_eq dz; have h7 := hAw0_eq dz
  simp only [dodeW0Lin, dodeWpLin, dodeVCLM, dodeACLM, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.prod_apply, comp_apply, coe_fst', coe_snd', zero_apply, smul_eq_mul,
    map_zero, add_zero, ← dodeToLag_eq_clm, ← dodeToLagPlus_eq_clm] at h1 h2 h3 h4 h5 h6 h7 ⊢
  rw [h1, h2, h3, h4, h5, h6, h7]; ring

/-! ### 6. Commutator identities for Elsgolts, horizontal, and locally extremal operators -/

private lemma uniformDelay_jet_xi {X : Manifold.PointVectorField 1} {τ : ℝ} {z : DODEJet}
    (hunif : ∀ t s : ℝ, xiCoeff X t 0 - xiCoeff X (t - τ) 0 = xiCoeff X s 0 - xiCoeff X (s - τ) 0)
    (hp_t : z.1.1 = z.2.1.1 + τ) (hm_t : z.2.2.1 = z.2.1.1 - τ)
    (hξ : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) z.2.1.1) :
    ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) z.1.1 ∧
      ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) z.2.2.1 ∧
      deriv (fun s ↦ xiCoeff X s 0) z.1.1 = deriv (fun s ↦ xiCoeff X s 0) z.2.1.1 ∧
      deriv (fun s ↦ xiCoeff X s 0) z.2.2.1 = deriv (fun s ↦ xiCoeff X s 0) z.2.1.1 ∧
      deriv (deriv (fun s ↦ xiCoeff X s 0)) z.1.1 =
        deriv (deriv (fun s ↦ xiCoeff X s 0)) z.2.1.1 :=
  ⟨hp_t ▸ uniformDelay_contDiffAt_add hunif hξ,
    hm_t ▸ uniformDelay_contDiffAt_sub hunif hξ,
    hp_t ▸ uniformDelay_deriv_add hunif z.2.1.1,
    hm_t ▸ uniformDelay_deriv_sub hunif z.2.1.1,
    hp_t ▸ uniformDelay_deriv2_add hunif z.2.1.1⟩

private lemma totalDerivBar_lagPartials_lagInvarianceExpr {X : Manifold.PointVectorField 1}
    {L : LagJet → ℝ} {τ : ℝ} {z : DODEJet} (hproj : IsProjectableSymmetry X)
    (hunif : ∀ t s : ℝ, xiCoeff X t 0 - xiCoeff X (t - τ) 0 = xiCoeff X s 0 - xiCoeff X (s - τ) 0)
    (hp_t : z.1.1 = z.2.1.1 + τ) (hm_t : z.2.2.1 = z.2.1.1 - τ)
    (hL0 : ContDiffAt ℝ 3 L (dodeToLag z)) (hLp : ContDiffAt ℝ 3 L (dodeToLagPlus z))
    (hξ : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) z.2.1.1)
    (hηp : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.1.1, z.1.2.1))
    (hη0 : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1))
    (hηm : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.2.1, z.2.2.2.1)) :
    totalDerivBar (fun r ↦ lagPartialV (lagInvarianceExpr X L) (r.2.1, r.2.2) +
        lagPartialVm (lagInvarianceExpr X L) (r.1, r.2.1)) z =
      fderiv ℝ (fderiv ℝ (fderiv ℝ L)) (dodeToLag z)
          (dodeToLag (chi2 X z.1, chi2 X z.2.1, chi2 X z.2.2))
          (dtTangent1 z.2.1, dtTangent1 z.2.2) lagEV +
        fderiv ℝ (fderiv ℝ L) (dodeToLag z) (dtTangent1Lin (chi2 X z.2.1),
          dtTangent1Lin (chi2 X z.2.2)) lagEV +
        (deriv (fun s ↦ xiCoeff X s 0) z.2.1.1 +
          fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1) (0, 1)) *
          fderiv ℝ (fderiv ℝ L) (dodeToLag z) (dtTangent1 z.2.1, dtTangent1 z.2.2) lagEV +
        fderiv ℝ (fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2)) (z.2.1.1, z.2.1.2.1)
            (1, z.2.1.2.2.1) (0, 1) * fderiv ℝ L (dodeToLag z) lagEV +
        fderiv ℝ (fderiv ℝ (fderiv ℝ L)) (dodeToLagPlus z) (dodeToLagPlus (chi2 X z.1,
          chi2 X z.2.1, chi2 X z.2.2)) (dtTangent1 z.1, dtTangent1 z.2.1) lagEVm +
        fderiv ℝ (fderiv ℝ L) (dodeToLagPlus z) (dtTangent1Lin (chi2 X z.1),
          dtTangent1Lin (chi2 X z.2.1)) lagEVm +
        (deriv (fun s ↦ xiCoeff X s 0) z.2.1.1 +
          fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1) (0, 1)) *
          fderiv ℝ (fderiv ℝ L) (dodeToLagPlus z) (dtTangent1 z.1, dtTangent1 z.2.1) lagEVm +
        fderiv ℝ (fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2)) (z.2.1.1, z.2.1.2.1)
            (1, z.2.1.2.2.1) (0, 1) * fderiv ℝ L (dodeToLagPlus z) lagEVm := by
  obtain ⟨hξp, hξm, hdξp, hdξm, hd2ξp⟩ := uniformDelay_jet_xi hunif hp_t hm_t hξ
  obtain ⟨Lχ0, Lχm, A0, hLχ0, hLχm, hA0, hA0_eq⟩ :=
    hasFDerivAt_lagPartialV_lagInvarianceExpr hproj hL0
      (by simpa [dodeToLag_def, ptJet2To1_def] using hξ)
      (by simpa [dodeToLag_def, ptJet2To1_def] using hξm)
      (by simpa [dodeToLag_def, ptJet2To1_def] using hη0)
      (by simpa [dodeToLag_def, ptJet2To1_def] using hηm)
  obtain ⟨Lχp, Lχ0', Ap, hLχp, hLχ0', hAp, hAp_eq⟩ :=
    hasFDerivAt_lagPartialVm_lagInvarianceExpr hproj hLp
      (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hξp)
      (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hξ)
      (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hηp)
      (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hη0)
  have hA0' : HasFDerivAt (lagPartialV (lagInvarianceExpr X L)) A0
      (diffToLag0CLM (dodeToDiffInt z)) := by rwa [diffToLag0_dodeToDiffInt]
  have hAp' : HasFDerivAt (lagPartialVm (lagInvarianceExpr X L)) Ap
      (diffToLagPlusCLM (dodeToDiffInt z)) := by rwa [diffToLagPlus_dodeToDiffInt]
  have hsum := (hA0'.comp (dodeToDiffInt z) diffToLag0CLM.hasFDerivAt).fun_add
    (hAp'.comp (dodeToDiffInt z) diffToLagPlusCLM.hasFDerivAt)
  rw [totalDerivBar_def, show (fun r : DiffIntJet ↦
      lagPartialV (lagInvarianceExpr X L) (r.2.1, r.2.2) +
        lagPartialVm (lagInvarianceExpr X L) (r.1, r.2.1)) =
      fun i ↦ (lagPartialV (lagInvarianceExpr X L) ∘ ⇑diffToLag0CLM) i +
        (lagPartialVm (lagInvarianceExpr X L) ∘ ⇑diffToLagPlusCLM) i from rfl, hsum.fderiv]
  simp only [add_apply, comp_apply, diffToLag0CLM, diffToLagPlusCLM, ContinuousLinearMap.prod_apply,
    coe_fst', coe_snd']
  change A0 (dtTangent1 z.2.1, dtTangent1 z.2.2) + Ap (dtTangent1 z.1, dtTangent1 z.2.1) = _
  rw [hA0_eq, hAp_eq]
  have hχ0 := chi1_fderiv_dtTangent1 hproj hξ hη0 (by simpa [dodeToLag_def] using hLχ0)
  have hχm := chi1_fderiv_dtTangent1 hproj hξm hηm (by simpa [dodeToLag_def] using hLχm)
  have hχp := chi1_fderiv_dtTangent1 hproj hξp hηp (by simpa [dodeToLagPlus_def] using hLχp)
  have hχ0' := chi1_fderiv_dtTangent1 hproj hξ hη0 (by simpa [dodeToLagPlus_def] using hLχ0')
  have hlin0 : (Lχ0 (dtTangent1 z.2.1), Lχm (dtTangent1 z.2.2)) =
      (dtTangent1Lin (chi2 X z.2.1), dtTangent1Lin (chi2 X z.2.2)) +
        deriv (fun s ↦ xiCoeff X s 0) z.2.1.1 • (dtTangent1 z.2.1, dtTangent1 z.2.2) := by
    rw [hχ0, hχm, hdξm]; ext <;> simp [dtTangent1Lin, chi2_def]
  have hlinp : (Lχp (dtTangent1 z.1), Lχ0' (dtTangent1 z.2.1)) =
      (dtTangent1Lin (chi2 X z.1), dtTangent1Lin (chi2 X z.2.1)) +
        deriv (fun s ↦ xiCoeff X s 0) z.2.1.1 • (dtTangent1 z.1, dtTangent1 z.2.1) := by
    rw [hχp, hχ0', hdξp]; ext <;> simp [dtTangent1Lin, chi2_def]
  rw [hlin0, hlinp, map_add, map_add, map_smul, map_smul, add_apply, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul]
  have h30 : fderiv ℝ (fderiv ℝ (fderiv ℝ L)) (dodeToLag z) (dtTangent1 z.2.1, dtTangent1 z.2.2)
      (chi1 X (dodeToLag z).1, chi1 X (dodeToLag z).2) lagEV =
      fderiv ℝ (fderiv ℝ (fderiv ℝ L)) (dodeToLag z)
        (dodeToLag (chi2 X z.1, chi2 X z.2.1, chi2 X z.2.2))
        (dtTangent1 z.2.1, dtTangent1 z.2.2) lagEV := by
    rw [d3_symm_12 hL0]; simp [dodeToLag_def]
  have h3p : fderiv ℝ (fderiv ℝ (fderiv ℝ L)) (dodeToLagPlus z)
      (dtTangent1 z.1, dtTangent1 z.2.1)
      (chi1 X (dodeToLagPlus z).1, chi1 X (dodeToLagPlus z).2) lagEVm =
      fderiv ℝ (fderiv ℝ (fderiv ℝ L)) (dodeToLagPlus z)
        (dodeToLagPlus (chi2 X z.1, chi2 X z.2.1, chi2 X z.2.2))
        (dtTangent1 z.1, dtTangent1 z.2.1) lagEVm := by
    rw [d3_symm_12 hLp]; simp [dodeToLagPlus_def]
  rw [h30, h3p]
  simp only [dodeToLag_def, dodeToLagPlus_def, ptJet2To1_def, dtTangent1_def] at hdξp hd2ξp ⊢
  rw [hdξp, hd2ξp]; ring

/-- Commutator identity for the Elsgolts variational derivative and infinitesimal Lagrangian
variation under a projectable uniform-delay point symmetry. -/
theorem elsgoltsDeriv_lagInvarianceExpr {X : Manifold.PointVectorField 1} {L : LagJet → ℝ}
    {τ : ℝ} {z : DODEJet} (hproj : IsProjectableSymmetry X)
    (hunif : ∀ t s : ℝ, xiCoeff X t 0 - xiCoeff X (t - τ) 0 = xiCoeff X s 0 - xiCoeff X (s - τ) 0)
    (hp_t : z.1.1 = z.2.1.1 + τ) (hm_t : z.2.2.1 = z.2.1.1 - τ)
    (hL0 : ContDiffAt ℝ 3 L (dodeToLag z)) (hLp : ContDiffAt ℝ 3 L (dodeToLagPlus z))
    (hξ : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) z.2.1.1)
    (hηp : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.1.1, z.1.2.1))
    (hη0 : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1))
    (hηm : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.2.1, z.2.2.2.1)) :
    elsgoltsDeriv (lagInvarianceExpr X L) z =
      prolongDODE X (elsgoltsDeriv L) z +
        (deriv (fun s ↦ xiCoeff X s z.2.1.2.1) z.2.1.1 +
          deriv (fun y ↦ etaCoeff X z.2.1.1 y) z.2.1.2.1) * elsgoltsDeriv L z := by
  obtain ⟨hξp, hξm, hdξp, _, _⟩ := uniformDelay_jet_xi hunif hp_t hm_t hξ
  have hξu : deriv (fun s ↦ xiCoeff X s z.2.1.2.1) z.2.1.1 =
      deriv (fun s ↦ xiCoeff X s 0) z.2.1.1 := by
    congr 1; ext s; exact (isProjectableSymmetry_iff X).mp hproj s z.2.1.2.1 0
  have hηu : deriv (fun y ↦ etaCoeff X z.2.1.1 y) z.2.1.2.1 =
      fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1) (0, 1) := by
    have hm : HasDerivAt (fun y : ℝ ↦ (z.2.1.1, y)) (0, 1) z.2.1.2.1 :=
      HasDerivAt.prodMk (hasDerivAt_const z.2.1.2.1 z.2.1.1) (hasDerivAt_id z.2.1.2.1)
    exact ((hη0.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt z.2.1.2.1 hm).deriv
  obtain ⟨Lχ0, Lχm, LM0, hLχ0, hLχm, hM0, hM0_eq⟩ :=
    hasFDerivAt_lagInvarianceExpr hproj (hL0.of_le (by norm_num))
      (by simpa [dodeToLag_def, ptJet2To1_def] using hξ)
      (by simpa [dodeToLag_def, ptJet2To1_def] using hξm)
      (by simpa [dodeToLag_def, ptJet2To1_def] using hη0)
      (by simpa [dodeToLag_def, ptJet2To1_def] using hηm)
  obtain ⟨Lχp, Lχ0', LMp, hLχp, hLχ0', hMp, hMp_eq⟩ :=
    hasFDerivAt_lagInvarianceExpr hproj (hLp.of_le (by norm_num))
      (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hξp)
      (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hξ)
      (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hηp)
      (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hη0)
  obtain ⟨Lχ0a, hLχ0a, hEq0⟩ := hasFDerivAt_chi1 hproj (q₁ := ptJet2To1 z.2.1)
    (by simpa [ptJet2To1_def] using hξ) (by simpa [ptJet2To1_def] using hη0)
  obtain ⟨Lχma, hLχma, hEqm⟩ := hasFDerivAt_chi1 hproj (q₁ := ptJet2To1 z.2.2)
    (by simpa [ptJet2To1_def] using hξm) (by simpa [ptJet2To1_def] using hηm)
  obtain ⟨Lχpa, hLχpa, hEqp⟩ := hasFDerivAt_chi1 hproj (q₁ := ptJet2To1 z.1)
    (by simpa [ptJet2To1_def] using hξp) (by simpa [ptJet2To1_def] using hηp)
  have hLχ0_eq : Lχ0 = Lχ0a :=
    (show HasFDerivAt (chi1 X) Lχ0 (ptJet2To1 z.2.1) by simpa [dodeToLag_def] using hLχ0).unique
      hLχ0a
  have hLχm_eq : Lχm = Lχma :=
    (show HasFDerivAt (chi1 X) Lχm (ptJet2To1 z.2.2) by simpa [dodeToLag_def] using hLχm).unique
      hLχma
  have hLχp_eq : Lχp = Lχpa :=
    (show HasFDerivAt (chi1 X) Lχp (ptJet2To1 z.1) by simpa [dodeToLagPlus_def] using hLχp).unique
      hLχpa
  have hLχ0'_eq : Lχ0' = Lχ0a :=
    (show HasFDerivAt (chi1 X) Lχ0' (ptJet2To1 z.2.1) by
      simpa [dodeToLagPlus_def] using hLχ0').unique hLχ0a
  obtain ⟨AE, hAE, hAE_eq⟩ := hasFDerivAt_elsgoltsDeriv hL0 hLp
  have hz : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
  have hpu : lagPartialU (lagInvarianceExpr X L) (dodeToLag z) =
      fderiv ℝ (fderiv ℝ L) (dodeToLag z)
          (dodeToLag (chi2 X z.1, chi2 X z.2.1, chi2 X z.2.2)) lagEU +
        (deriv (fun s ↦ xiCoeff X s 0) z.2.1.1 +
          fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1) (0, 1)) *
          fderiv ℝ L (dodeToLag z) lagEU +
        fderiv ℝ (fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2)) (z.2.1.1, z.2.1.2.1)
            (1, z.2.1.2.2.1) (0, 1) * fderiv ℝ L (dodeToLag z) lagEV := by
    have hvec : (Lχ0a (0, 1, 0), Lχma (0, 0, 0)) =
        fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1) (0, 1) • lagEU +
        fderiv ℝ (fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2)) (z.2.1.1, z.2.1.2.1)
            (1, z.2.1.2.2.1) (0, 1) • lagEV := by
      rw [hEq0 (0, 1, 0), hEqm (0, 0, 0)]
      simp only [ptJet2To1_def]
      rw [d2_symm hη0 (0, 1) (1, z.2.1.2.2.1)]
      ext <;> simp [hz]
    rw [lagPartialU_eq_fderiv hM0.differentiableAt, hM0.fderiv, hM0_eq lagEU, hLχ0_eq, hLχm_eq,
      hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      d2_symm (hL0.of_le (by norm_num)) lagEU]
    simp only [dodeToLag_mk, ptJet2To1_chi2]
    simp only [dodeToLag_def, ptJet2To1_def, zero_mul, mul_zero, add_zero]; ring
  have hpum : lagPartialUm (lagInvarianceExpr X L) (dodeToLagPlus z) =
      fderiv ℝ (fderiv ℝ L) (dodeToLagPlus z)
          (dodeToLagPlus (chi2 X z.1, chi2 X z.2.1, chi2 X z.2.2)) lagEUm +
        (deriv (fun s ↦ xiCoeff X s 0) z.2.1.1 +
          fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1) (0, 1)) *
          fderiv ℝ L (dodeToLagPlus z) lagEUm +
        fderiv ℝ (fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2)) (z.2.1.1, z.2.1.2.1)
            (1, z.2.1.2.2.1) (0, 1) * fderiv ℝ L (dodeToLagPlus z) lagEVm := by
    have hvec : (Lχpa (0, 0, 0), Lχ0a (0, 1, 0)) =
        fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1) (0, 1) • lagEUm +
        fderiv ℝ (fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2)) (z.2.1.1, z.2.1.2.1)
            (1, z.2.1.2.2.1) (0, 1) • lagEVm := by
      rw [hEqp (0, 0, 0), hEq0 (0, 1, 0)]
      simp only [ptJet2To1_def]
      rw [d2_symm hη0 (0, 1) (1, z.2.1.2.2.1)]
      ext <;> simp [hz]
    rw [lagPartialUm_eq_fderiv hMp.differentiableAt, hMp.fderiv, hMp_eq lagEUm, hLχp_eq, hLχ0'_eq,
      hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      d2_symm (hLp.of_le (by norm_num)) lagEUm]
    simp only [dodeToLagPlus_mk, ptJet2To1_chi2]
    simp only [dodeToLagPlus_def, ptJet2To1_def, hdξp, zero_mul, mul_zero, add_zero]
    ring
  rw [elsgoltsDeriv_def, hpu, hpum,
    totalDerivBar_lagPartials_lagInvarianceExpr hproj hunif hp_t hm_t hL0 hLp hξ hηp hη0 hηm,
    prolongDODE_def, hAE.fderiv, hAE_eq, hξu, hηu,
    elsgoltsDeriv_eq_fderiv (hL0.of_le (by norm_num)) (hLp.of_le (by norm_num))]
  ring

/-- Commutator identity for the horizontally variational derivative and infinitesimal Lagrangian
variation under a projectable uniform-delay point symmetry. -/
theorem horizVarDeriv_lagInvarianceExpr {X : Manifold.PointVectorField 1} {L : LagJet → ℝ}
    {τ : ℝ} {z : DODEJet} (hproj : IsProjectableSymmetry X)
    (hunif : ∀ t s : ℝ, xiCoeff X t 0 - xiCoeff X (t - τ) 0 = xiCoeff X s 0 - xiCoeff X (s - τ) 0)
    (hp_t : z.1.1 = z.2.1.1 + τ) (hm_t : z.2.2.1 = z.2.1.1 - τ)
    (hL0 : ContDiffAt ℝ 3 L (dodeToLag z)) (hLp : ContDiffAt ℝ 3 L (dodeToLagPlus z))
    (hξ : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) z.2.1.1)
    (hηp : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.1.1, z.1.2.1))
    (hη0 : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1))
    (hηm : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.2.1, z.2.2.2.1)) :
    horizVarDeriv (lagInvarianceExpr X L) z =
      prolongDODE X (horizVarDeriv L) z +
        2 * deriv (fun s ↦ xiCoeff X s z.2.1.2.1) z.2.1.1 * horizVarDeriv L z +
        deriv (fun s ↦ etaCoeff X s z.2.1.2.1) z.2.1.1 * elsgoltsDeriv L z := by
  obtain ⟨hξp, hξm, hdξp, hdξm, _⟩ := uniformDelay_jet_xi hunif hp_t hm_t hξ
  have hξu : deriv (fun s ↦ xiCoeff X s z.2.1.2.1) z.2.1.1 =
      deriv (fun s ↦ xiCoeff X s 0) z.2.1.1 := by
    congr 1; ext s; exact (isProjectableSymmetry_iff X).mp hproj s z.2.1.2.1 0
  have hηt : deriv (fun s ↦ etaCoeff X s z.2.1.2.1) z.2.1.1 =
      fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1) (1, 0) := by
    have hm : HasDerivAt (fun s : ℝ ↦ (s, z.2.1.2.1)) (1, 0) z.2.1.1 :=
      HasDerivAt.prodMk (hasDerivAt_id z.2.1.1) (hasDerivAt_const z.2.1.1 z.2.1.2.1)
    exact ((hη0.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt z.2.1.1 hm).deriv
  obtain ⟨Lχ0, Lχm, LM0, hLχ0, hLχm, hM0, hM0_eq⟩ :=
    hasFDerivAt_lagInvarianceExpr hproj (hL0.of_le (by norm_num))
      (by simpa [dodeToLag_def, ptJet2To1_def] using hξ)
      (by simpa [dodeToLag_def, ptJet2To1_def] using hξm)
      (by simpa [dodeToLag_def, ptJet2To1_def] using hη0)
      (by simpa [dodeToLag_def, ptJet2To1_def] using hηm)
  obtain ⟨Lχp, Lχ0', LMp, hLχp, hLχ0', hMp, hMp_eq⟩ :=
    hasFDerivAt_lagInvarianceExpr hproj (hLp.of_le (by norm_num))
      (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hξp)
      (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hξ)
      (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hηp)
      (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hη0)
  obtain ⟨Lχ0a, hLχ0a, hEq0⟩ := hasFDerivAt_chi1 hproj (q₁ := ptJet2To1 z.2.1)
    (by simpa [ptJet2To1_def] using hξ) (by simpa [ptJet2To1_def] using hη0)
  obtain ⟨Lχma, hLχma, hEqm⟩ := hasFDerivAt_chi1 hproj (q₁ := ptJet2To1 z.2.2)
    (by simpa [ptJet2To1_def] using hξm) (by simpa [ptJet2To1_def] using hηm)
  obtain ⟨Lχpa, hLχpa, hEqp⟩ := hasFDerivAt_chi1 hproj (q₁ := ptJet2To1 z.1)
    (by simpa [ptJet2To1_def] using hξp) (by simpa [ptJet2To1_def] using hηp)
  have hLχ0_eq : Lχ0 = Lχ0a :=
    (show HasFDerivAt (chi1 X) Lχ0 (ptJet2To1 z.2.1) by simpa [dodeToLag_def] using hLχ0).unique
      hLχ0a
  have hLχm_eq : Lχm = Lχma :=
    (show HasFDerivAt (chi1 X) Lχm (ptJet2To1 z.2.2) by simpa [dodeToLag_def] using hLχm).unique
      hLχma
  have hLχp_eq : Lχp = Lχpa :=
    (show HasFDerivAt (chi1 X) Lχp (ptJet2To1 z.1) by simpa [dodeToLagPlus_def] using hLχp).unique
      hLχpa
  have hLχ0'_eq : Lχ0' = Lχ0a :=
    (show HasFDerivAt (chi1 X) Lχ0' (ptJet2To1 z.2.1) by
      simpa [dodeToLagPlus_def] using hLχ0').unique hLχ0a
  obtain ⟨AH, hAH, hAH_eq⟩ := hasFDerivAt_horizVarDeriv hL0 hLp
  have hz : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
  have hpt : lagPartialT (lagInvarianceExpr X L) (dodeToLag z) =
      fderiv ℝ (fderiv ℝ L) (dodeToLag z)
          (dodeToLag (chi2 X z.1, chi2 X z.2.1, chi2 X z.2.2)) lagET +
        2 * deriv (fun s ↦ xiCoeff X s 0) z.2.1.1 * fderiv ℝ L (dodeToLag z) lagET +
        fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1) (1, 0) *
          fderiv ℝ L (dodeToLag z) lagEU +
        (fderiv ℝ (fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2)) (z.2.1.1, z.2.1.2.1)
            (1, z.2.1.2.2.1) (1, 0) -
          z.2.1.2.2.1 * deriv (deriv (fun s ↦ xiCoeff X s 0)) z.2.1.1) *
          fderiv ℝ L (dodeToLag z) lagEV +
        L (dodeToLag z) * deriv (deriv (fun s ↦ xiCoeff X s 0)) z.2.1.1 := by
    have hvec : (Lχ0a (1, 0, 0), Lχma (0, 0, 0)) =
        deriv (fun s ↦ xiCoeff X s 0) z.2.1.1 • lagET +
        fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1) (1, 0) • lagEU +
        (fderiv ℝ (fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2)) (z.2.1.1, z.2.1.2.1)
            (1, z.2.1.2.2.1) (1, 0) -
          z.2.1.2.2.1 * deriv (deriv (fun s ↦ xiCoeff X s 0)) z.2.1.1) • lagEV := by
      rw [hEq0 (1, 0, 0), hEqm (0, 0, 0)]
      simp only [ptJet2To1_def]
      rw [d2_symm hη0 (1, 0) (1, z.2.1.2.2.1)]
      ext <;> simp [hz]
    rw [lagPartialT_eq_fderiv hM0.differentiableAt, hM0.fderiv, hM0_eq lagET, hLχ0_eq, hLχm_eq,
      hvec, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      d2_symm (hL0.of_le (by norm_num)) lagET]
    simp only [dodeToLag_mk, ptJet2To1_chi2]
    simp only [dodeToLag_def, ptJet2To1_def, one_mul]; ring
  have hptm : lagPartialTm (lagInvarianceExpr X L) (dodeToLagPlus z) =
      fderiv ℝ (fderiv ℝ L) (dodeToLagPlus z)
          (dodeToLagPlus (chi2 X z.1, chi2 X z.2.1, chi2 X z.2.2)) lagETm +
        2 * deriv (fun s ↦ xiCoeff X s 0) z.2.1.1 * fderiv ℝ L (dodeToLagPlus z) lagETm +
        fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1) (1, 0) *
          fderiv ℝ L (dodeToLagPlus z) lagEUm +
        (fderiv ℝ (fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2)) (z.2.1.1, z.2.1.2.1)
            (1, z.2.1.2.2.1) (1, 0) -
          z.2.1.2.2.1 * deriv (deriv (fun s ↦ xiCoeff X s 0)) z.2.1.1) *
          fderiv ℝ L (dodeToLagPlus z) lagEVm := by
    have hvec : (Lχpa (0, 0, 0), Lχ0a (1, 0, 0)) =
        deriv (fun s ↦ xiCoeff X s 0) z.2.1.1 • lagETm +
        fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1) (1, 0) • lagEUm +
        (fderiv ℝ (fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2)) (z.2.1.1, z.2.1.2.1)
            (1, z.2.1.2.2.1) (1, 0) -
          z.2.1.2.2.1 * deriv (deriv (fun s ↦ xiCoeff X s 0)) z.2.1.1) • lagEVm := by
      rw [hEqp (0, 0, 0), hEq0 (1, 0, 0)]
      simp only [ptJet2To1_def]
      rw [d2_symm hη0 (1, 0) (1, z.2.1.2.2.1)]
      ext <;> simp [hz]
    rw [lagPartialTm_eq_fderiv hMp.differentiableAt, hMp.fderiv, hMp_eq lagETm, hLχp_eq, hLχ0'_eq,
      hvec, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      d2_symm (hLp.of_le (by norm_num)) lagETm]
    simp only [dodeToLagPlus_mk, ptJet2To1_chi2]
    simp only [dodeToLagPlus_def, ptJet2To1_def, hdξp, zero_mul, mul_zero, add_zero]
    ring
  have hV_diff : DifferentiableAt ℝ (fun r : DiffIntJet ↦
      lagPartialV (lagInvarianceExpr X L) (r.2.1, r.2.2) +
        lagPartialVm (lagInvarianceExpr X L) (r.1, r.2.1)) (dodeToDiffInt z) := by
    have h1 : DifferentiableAt ℝ (lagPartialV (lagInvarianceExpr X L))
        (diffToLag0CLM (dodeToDiffInt z)) := by
      rw [diffToLag0_dodeToDiffInt]
      exact differentiableAt_lagPartialV_lagInvarianceExpr hproj hL0
        (by simpa [dodeToLag_def, ptJet2To1_def] using hξ)
        (by simpa [dodeToLag_def, ptJet2To1_def] using hξm)
        (by simpa [dodeToLag_def, ptJet2To1_def] using hη0)
        (by simpa [dodeToLag_def, ptJet2To1_def] using hηm)
    have h2 : DifferentiableAt ℝ (lagPartialVm (lagInvarianceExpr X L))
        (diffToLagPlusCLM (dodeToDiffInt z)) := by
      rw [diffToLagPlus_dodeToDiffInt]
      exact differentiableAt_lagPartialVm_lagInvarianceExpr hproj hLp
        (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hξp)
        (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hξ)
        (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hηp)
        (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hη0)
    exact (h1.comp (dodeToDiffInt z) diffToLag0CLM.differentiableAt).add
      (h2.comp (dodeToDiffInt z) diffToLagPlusCLM.differentiableAt)
  have hM0' : HasFDerivAt (lagInvarianceExpr X L) LM0 (diffToLag0CLM (dodeToDiffInt z)) := by
    rwa [diffToLag0_dodeToDiffInt]
  have htot : totalDerivBar (fun r : DiffIntJet ↦
      r.2.1.2.2 * (lagPartialV (lagInvarianceExpr X L) (r.2.1, r.2.2) +
          lagPartialVm (lagInvarianceExpr X L) (r.1, r.2.1)) -
        lagInvarianceExpr X L (r.2.1, r.2.2)) z =
      z.2.1.2.2.2 * (lagPartialV (lagInvarianceExpr X L) (dodeToLag z) +
          lagPartialVm (lagInvarianceExpr X L) (dodeToLagPlus z)) +
        z.2.1.2.2.1 * totalDerivBar (fun r : DiffIntJet ↦
          lagPartialV (lagInvarianceExpr X L) (r.2.1, r.2.2) +
            lagPartialVm (lagInvarianceExpr X L) (r.1, r.2.1)) z -
        LM0 (dtTangent1 z.2.1, dtTangent1 z.2.2) := by
    have hprod := (diffVCLM.hasFDerivAt.fun_mul hV_diff.hasFDerivAt).fun_sub
      (hM0'.comp (dodeToDiffInt z) diffToLag0CLM.hasFDerivAt)
    rw [totalDerivBar_def, show (fun r : DiffIntJet ↦ r.2.1.2.2 *
      (lagPartialV (lagInvarianceExpr X L) (r.2.1, r.2.2) +
        lagPartialVm (lagInvarianceExpr X L) (r.1, r.2.1)) -
      lagInvarianceExpr X L (r.2.1, r.2.2)) = fun r ↦ diffVCLM r *
        (lagPartialV (lagInvarianceExpr X L) (r.2.1, r.2.2) +
          lagPartialVm (lagInvarianceExpr X L) (r.1, r.2.1)) -
        (lagInvarianceExpr X L ∘ ⇑diffToLag0CLM) r from rfl, hprod.fderiv]
    simp only [sub_apply, add_apply, smul_apply, comp_apply, smul_eq_mul]
    rw [← totalDerivBar_def]
    simp only [diffVCLM, pt1VCLM, diffToLag0CLM, ContinuousLinearMap.prod_apply, comp_apply,
      coe_fst', coe_snd', dodeToDiffInt_def, dodeToLag_def, dodeToLagPlus_def, ptJet2To1_def,
      dtTangent1_def]
    ring
  have hLM0_w : LM0 (dtTangent1 z.2.1, dtTangent1 z.2.2) =
      fderiv ℝ (fderiv ℝ L) (dodeToLag z)
          (dodeToLag (chi2 X z.1, chi2 X z.2.1, chi2 X z.2.2))
          (dtTangent1 z.2.1, dtTangent1 z.2.2) +
        fderiv ℝ L (dodeToLag z) (dtTangent1Lin (chi2 X z.2.1), dtTangent1Lin (chi2 X z.2.2)) +
        2 * deriv (fun s ↦ xiCoeff X s 0) z.2.1.1 *
          fderiv ℝ L (dodeToLag z) (dtTangent1 z.2.1, dtTangent1 z.2.2) +
        L (dodeToLag z) * deriv (deriv (fun s ↦ xiCoeff X s 0)) z.2.1.1 := by
    rw [hM0_eq (dtTangent1 z.2.1, dtTangent1 z.2.2)]
    have hχ0 := chi1_fderiv_dtTangent1 hproj hξ hη0 (by simpa [dodeToLag_def] using hLχ0)
    have hχm := chi1_fderiv_dtTangent1 hproj hξm hηm (by simpa [dodeToLag_def] using hLχm)
    have hlin0 : (Lχ0 (dtTangent1 z.2.1), Lχm (dtTangent1 z.2.2)) =
        (dtTangent1Lin (chi2 X z.2.1), dtTangent1Lin (chi2 X z.2.2)) +
          deriv (fun s ↦ xiCoeff X s 0) z.2.1.1 • (dtTangent1 z.2.1, dtTangent1 z.2.2) := by
      rw [hχ0, hχm, hdξm]; ext <;> simp [dtTangent1Lin, chi2_def]
    rw [hlin0, map_add, map_smul, smul_eq_mul, d2_symm (hL0.of_le (by norm_num))]
    simp only [dodeToLag_mk, ptJet2To1_chi2]
    simp only [dodeToLag_def, ptJet2To1_def, dtTangent1_def, one_mul]; ring
  have hζ1 : zeta1 X z.2.1.1 z.2.1.2.1 z.2.1.2.2.1 =
      fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1) (1, 0) +
        z.2.1.2.2.1 * fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1) (0, 1) -
        z.2.1.2.2.1 * deriv (fun s ↦ xiCoeff X s 0) z.2.1.1 := by
    rw [zeta1_of_projectable hproj (hξ.differentiableAt (by norm_num))]
    have hd : ((1 : ℝ), z.2.1.2.2.1) = (1, 0) + z.2.1.2.2.1 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hd]
    rw [map_add, map_smul, smul_eq_mul]
  have hζ2 : zeta2 X z.2.1.1 z.2.1.2.1 z.2.1.2.2.1 z.2.1.2.2.2 =
      fderiv ℝ (fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2)) (z.2.1.1, z.2.1.2.1)
          (1, z.2.1.2.2.1) (1, 0) +
        z.2.1.2.2.1 * fderiv ℝ (fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2))
            (z.2.1.1, z.2.1.2.1) (1, z.2.1.2.2.1) (0, 1) +
        z.2.1.2.2.2 * fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1) (0, 1) -
        z.2.1.2.2.1 * deriv (deriv (fun s ↦ xiCoeff X s 0)) z.2.1.1 -
        2 * z.2.1.2.2.2 * deriv (fun s ↦ xiCoeff X s 0) z.2.1.1 := by
    rw [zeta2_of_projectable hproj hξ hη0]
    have hd : ((1 : ℝ), z.2.1.2.2.1) = (1, 0) + z.2.1.2.2.1 • (0, 1) := by ext <;> simp
    have ha_dec : ((0 : ℝ), z.2.1.2.2.2) = z.2.1.2.2.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [ha_dec]; arg 1; arg 1; arg 1; arg 2; rw [hd]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hpv0 := lagPartialV_lagInvarianceExpr_eq hproj (hL0.of_le (by norm_num))
    (by simpa [dodeToLag_def, ptJet2To1_def] using hξ)
    (by simpa [dodeToLag_def, ptJet2To1_def] using hξm)
    (by simpa [dodeToLag_def, ptJet2To1_def] using hη0)
    (by simpa [dodeToLag_def, ptJet2To1_def] using hηm)
  have hpvm := lagPartialVm_lagInvarianceExpr_eq hproj (hLp.of_le (by norm_num))
    (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hξp)
    (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hξ)
    (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hηp)
    (by simpa [dodeToLagPlus_def, ptJet2To1_def] using hη0)
  have hpv0' : lagPartialV (lagInvarianceExpr X L) (dodeToLag z) =
      fderiv ℝ (fderiv ℝ L) (dodeToLag z)
          (dodeToLag (chi2 X z.1, chi2 X z.2.1, chi2 X z.2.2)) lagEV +
        fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1) (0, 1) *
          fderiv ℝ L (dodeToLag z) lagEV := by
    simp only [dodeToLag_mk, ptJet2To1_chi2]
    simpa only [dodeToLag_def, ptJet2To1_def] using hpv0
  have hpvm' : lagPartialVm (lagInvarianceExpr X L) (dodeToLagPlus z) =
      fderiv ℝ (fderiv ℝ L) (dodeToLagPlus z)
          (dodeToLagPlus (chi2 X z.1, chi2 X z.2.1, chi2 X z.2.2)) lagEVm +
        fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1) (0, 1) *
          fderiv ℝ L (dodeToLagPlus z) lagEVm := by
    simp only [dodeToLagPlus_mk, ptJet2To1_chi2]
    simp only [dodeToLagPlus_def, ptJet2To1_def] at hpvm ⊢
    rwa [hdξp, add_sub_cancel_right] at hpvm
  rw [horizVarDeriv_def, hpt, hptm, htot, hpv0', hpvm', hLM0_w,
    totalDerivBar_lagPartials_lagInvarianceExpr hproj hunif hp_t hm_t hL0 hLp hξ hηp hη0 hηm,
    prolongDODE_def, hAH.fderiv, hAH_eq, hξu, hηt,
    horizVarDeriv_eq_fderiv (hL0.of_le (by norm_num)) (hLp.of_le (by norm_num)),
    elsgoltsDeriv_eq_fderiv (hL0.of_le (by norm_num)) (hLp.of_le (by norm_num))]
  simp only [chi2_def]; rw [hζ1, hζ2]; ring

/-- Commutator identity for the locally extremal operator `ξ δL/δt + η δL/δu_{(E)}` and
infinitesimal Lagrangian variation under a projectable uniform-delay point symmetry. -/
theorem locallyExtremalExpr_lagInvarianceExpr {X : Manifold.PointVectorField 1} {L : LagJet → ℝ}
    {τ : ℝ} {z : DODEJet} (hproj : IsProjectableSymmetry X)
    (hunif : ∀ t s : ℝ, xiCoeff X t 0 - xiCoeff X (t - τ) 0 = xiCoeff X s 0 - xiCoeff X (s - τ) 0)
    (hp_t : z.1.1 = z.2.1.1 + τ) (hm_t : z.2.2.1 = z.2.1.1 - τ)
    (hL0 : ContDiffAt ℝ 3 L (dodeToLag z)) (hLp : ContDiffAt ℝ 3 L (dodeToLagPlus z))
    (hξ : ContDiffAt ℝ 2 (fun s ↦ xiCoeff X s 0) z.2.1.1)
    (hηp : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.1.1, z.1.2.1))
    (hη0 : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1))
    (hηm : ContDiffAt ℝ 2 (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.2.1, z.2.2.2.1)) :
    locallyExtremalExpr X (lagInvarianceExpr X L) z =
      prolongDODE X (locallyExtremalExpr X L) z +
        deriv (fun s ↦ xiCoeff X s z.2.1.2.1) z.2.1.1 * locallyExtremalExpr X L z := by
  obtain ⟨AE, hAE, _⟩ := hasFDerivAt_elsgoltsDeriv hL0 hLp
  obtain ⟨AH, hAH, _⟩ := hasFDerivAt_horizVarDeriv hL0 hLp
  have hξ_d := ((hξ.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt.comp z.2.1
    hasFDerivAt_fst).comp z (hasFDerivAt_fst.comp z hasFDerivAt_snd)
  have hξ_eq : (fun r : DODEJet ↦ xiCoeff X r.2.1.1 r.2.1.2.1) =
      ((fun s ↦ xiCoeff X s 0) ∘ Prod.fst) ∘ (Prod.fst ∘ Prod.snd) :=
    funext fun r ↦ (isProjectableSymmetry_iff X).mp hproj r.2.1.1 r.2.1.2.1 0
  have hη_d := (hη0.differentiableAt (by norm_num)).hasFDerivAt.comp z dodeBaseCLM.hasFDerivAt
  have hLE := ((hξ_eq.symm ▸ hξ_d).fun_mul hAH).fun_add (hη_d.fun_mul hAE)
  have hξu : deriv (fun s ↦ xiCoeff X s z.2.1.2.1) z.2.1.1 =
      deriv (fun s ↦ xiCoeff X s 0) z.2.1.1 := by
    congr 1; ext s; exact (isProjectableSymmetry_iff X).mp hproj s z.2.1.2.1 0
  have hηt : deriv (fun s ↦ etaCoeff X s z.2.1.2.1) z.2.1.1 =
      fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1) (1, 0) := by
    have hm : HasDerivAt (fun s : ℝ ↦ (s, z.2.1.2.1)) (1, 0) z.2.1.1 :=
      HasDerivAt.prodMk (hasDerivAt_id z.2.1.1) (hasDerivAt_const z.2.1.1 z.2.1.2.1)
    exact ((hη0.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt z.2.1.1 hm).deriv
  have hηu : deriv (fun y ↦ etaCoeff X z.2.1.1 y) z.2.1.2.1 =
      fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1) (0, 1) := by
    have hm : HasDerivAt (fun y : ℝ ↦ (z.2.1.1, y)) (0, 1) z.2.1.2.1 :=
      HasDerivAt.prodMk (hasDerivAt_const z.2.1.2.1 z.2.1.1) (hasDerivAt_id z.2.1.2.1)
    exact ((hη0.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt z.2.1.2.1 hm).deriv
  have hdη : fderiv ℝ (fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) (z.2.1.1, z.2.1.2.1)
      (xiCoeff X z.2.1.1 z.2.1.2.1, etaCoeff X z.2.1.1 z.2.1.2.1) =
      xiCoeff X z.2.1.1 z.2.1.2.1 * deriv (fun s ↦ etaCoeff X s z.2.1.2.1) z.2.1.1 +
        etaCoeff X z.2.1.1 z.2.1.2.1 * deriv (fun y ↦ etaCoeff X z.2.1.1 y) z.2.1.2.1 := by
    have hd : (xiCoeff X z.2.1.1 z.2.1.2.1, etaCoeff X z.2.1.1 z.2.1.2.1) =
        xiCoeff X z.2.1.1 z.2.1.2.1 • (1, 0) + etaCoeff X z.2.1.1 z.2.1.2.1 • (0, 1) := by
      ext <;> simp
    conv_lhs => rw [hd]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hηt, hηu]
  have hPL : prolongDODE X (locallyExtremalExpr X L) z =
      fderiv ℝ (fun i : DODEJet ↦ xiCoeff X i.2.1.1 i.2.1.2.1 * horizVarDeriv L i +
          ((fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) ∘ ⇑dodeBaseCLM) i * elsgoltsDeriv L i) z
        (chi2 X z.1, chi2 X z.2.1, chi2 X z.2.2) := by
    rw [prolongDODE_def, show locallyExtremalExpr X L = fun i : DODEJet ↦
      xiCoeff X i.2.1.1 i.2.1.2.1 * horizVarDeriv L i +
        ((fun s : ℝ × ℝ ↦ etaCoeff X s.1 s.2) ∘ ⇑dodeBaseCLM) i * elsgoltsDeriv L i from
      funext (locallyExtremalExpr_def X L)]
  rw [locallyExtremalExpr_def,
    horizVarDeriv_lagInvarianceExpr hproj hunif hp_t hm_t hL0 hLp hξ hηp hη0 hηm,
    elsgoltsDeriv_lagInvarianceExpr hproj hunif hp_t hm_t hL0 hLp hξ hηp hη0 hηm,
    hPL, hLE.fderiv, locallyExtremalExpr_def]
  simp only [add_apply, smul_apply, comp_apply, toSpanSingleton_apply, smul_eq_mul,
    Function.comp_apply]
  rw [← hAH.fderiv, ← hAE.fderiv, ← prolongDODE_def, ← prolongDODE_def]
  simp only [dodeBaseCLM, ContinuousLinearMap.prod_apply, comp_apply, coe_fst', coe_snd', chi2_def]
  rw [hdη, hξu]; ring

end Papers.arxiv_2303_09102
