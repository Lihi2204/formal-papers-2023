module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir A. Dorodnitsyn, Roman V. Kozlov,
   Sergey V. Meleshko, "Lagrangian formalism and Noether-type theorems for second-order delay
   ODEs", arXiv:2302.05589 (arXiv:2302.05589v1), https://arxiv.org/abs/2302.05589v1, DOI:
   https://doi.org/10.1088/1751-8121/ace5f6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2302_05589.ElsgoltsInvariance

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Lie Algebra `L_{4.13}` Benchmark and Invariants for Delay Elsgolts Equations

The four-dimensional delay-preserving Lie algebra `L_{4.13}` (`X₁ = ∂_u`, `X₂ = ∂_t`,
`X₃ = t ∂_t`, `X₄ = u ∂_u`), its commutator table and Lie-bracket closure, its complete set of
first- and second-order differential invariants `(I₁, I₂, I₃)`, invariance of the Elsgolts
equation of `L = Φ(I₁, I₂)` under the full algebra despite non-invariance of `L` under `X₃`, and
an explicit `u(t) = exp(t)` witness, proved under standard Lean axioms.

## Main declarations

- **Lie algebra `L_{4.13}`**: `l413X1`, `l413X2`, `l413X3`, `l413X4`, `l413LieSpan`,
  `mem_l413LieSpan_iff`, `l413_commutator_table`, `lieBracket_mem_l413LieSpan`,
  `isDelayUniform_of_mem_l413LieSpan`, `deriv_xi_periodic_of_mem_l413LieSpan`.
- **Differential invariants**: `l413Inv1`, `l413Inv2`, `l413Inv3`,
  `PlanarVectorField.prolongDelayJet2`, `prolongDelayLag_l413Inv1_eq_zero`,
  `prolongDelayLag_l413Inv2_eq_zero`, `prolongJet2_l413Inv3_eq_zero`,
  `l413Invariants_joint_surjective`.
- **Invariant Elsgolts equation and non-vacuity**: `l413Lag`, `delayLagInvarianceExpr_l413Lag_x1`,
  `delayLagInvarianceExpr_l413Lag_x2`, `delayLagInvarianceExpr_l413Lag_x4`,
  `delayLagInvarianceExpr_l413Lag_x3`, `delayLagInvarianceExpr_l413Lag_of_mem`,
  `elsgoltsJet_delayLagInvarianceExpr_l413Lag_x3`,
  `elsgoltsJet_l413Lag_invariant_of_mem_l413LieSpan`, `l413_exp_elsgolts_benchmark`.

## Source correspondence

All results are proved under standard Lean axioms (`main.tex`,
`arXiv:2302.05589v1`, Section 5):
- `\label{eq:ex1.may29}` (lines 829–851): `l413X1`–`l413X4`, `l413LieSpan`,
  `l413_commutator_table`, `l413Inv1`–`l413Inv3`, `l413Lag`, `delayLagInvarianceExpr_l413Lag_x1`,
  `delayLagInvarianceExpr_l413Lag_x2`, `delayLagInvarianceExpr_l413Lag_x4`,
  `delayLagInvarianceExpr_l413Lag_x3`, `elsgoltsJet_delayLagInvarianceExpr_l413Lag_x3`,
  `elsgoltsJet_l413Lag_invariant_of_mem_l413LieSpan`, `l413_exp_elsgolts_benchmark`.

## Formalization notes

None.
-/

public section

open Filter Manifold Set Topology
open scoped ContDiff

namespace Papers.arxiv_2302_05589

section PrivateHelpers

private abbrev TriJet9 := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
private abbrev Jet6 := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

private def triS1 : TriJet9 →L[ℝ] ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := ContinuousLinearMap.snd ℝ ℝ _
private def triS2 : TriJet9 →L[ℝ] ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ _).comp triS1
private def triS3 : TriJet9 →L[ℝ] Jet6 := (ContinuousLinearMap.snd ℝ ℝ _).comp triS2
private def triS4 : TriJet9 →L[ℝ] ℝ × ℝ × ℝ × ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ _).comp triS3
private def triS5 : TriJet9 →L[ℝ] ℝ × ℝ × ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ _).comp triS4
private def triS6 : TriJet9 →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ _).comp triS5
private def triS7 : TriJet9 →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ _).comp triS6
private def triC1 : TriJet9 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
private def triC2 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp triS1
private def triC3 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp triS2
private def triC4 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp triS3
private def triC5 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp triS4
private def triC6 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp triS5
private def triC7 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp triS6
private def triC8 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).comp triS7
private def triC9 : TriJet9 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ _).comp triS7
private def triProjCurr : TriJet9 →L[ℝ] Jet6 :=
  triC2.prod (triC3.prod (triC5.prod (triC6.prod (triC8.prod triC9))))
private def triProjPlus : TriJet9 →L[ℝ] Jet6 :=
  triC1.prod (triC2.prod (triC4.prod (triC5.prod (triC7.prod triC8))))

private lemma actionPlanar_fst (X : PlanarVectorField) (t u : ℝ) :
    X.actionPlanar (fun p ↦ p.1) t u = X.xi t u := by
  have h : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (t, u) :=
    hasFDerivAt_fst
  rw [PlanarVectorField.actionPlanar_def, h.fderiv]; rfl

private lemma actionPlanar_snd (X : PlanarVectorField) (t u : ℝ) :
    X.actionPlanar (fun p ↦ p.2) t u = X.eta t u := by
  have h : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (t, u) :=
    hasFDerivAt_snd
  rw [PlanarVectorField.actionPlanar_def, h.fderiv]; rfl

private lemma actionPlanar_const (X : PlanarVectorField) (c t u : ℝ) :
    X.actionPlanar (fun _ ↦ c) t u = 0 := by
  rw [PlanarVectorField.actionPlanar_def, fderiv_const_apply, zero_apply]

end PrivateHelpers

/-! ### 1. Lie algebra `L_{4.13}`, commutator table, and delay preservation -/

/-- First generator `X₁ = ∂_u` of the four-dimensional delay-preserving Lie algebra. -/
def l413X1 : PlanarVectorField := PlanarVectorField.stateTrans

/-- Second generator `X₂ = ∂_t` of the four-dimensional delay-preserving Lie algebra. -/
def l413X2 : PlanarVectorField := PlanarVectorField.paramTrans

/-- Third generator `X₃ = t ∂_t` of the four-dimensional delay-preserving Lie algebra. -/
def l413X3 : PlanarVectorField := PlanarVectorField.paramScale

/-- Fourth generator `X₄ = u ∂_u` of the four-dimensional delay-preserving Lie algebra. -/
def l413X4 : PlanarVectorField := PlanarVectorField.stateScale

/-- Four-dimensional `ℝ`-linear span of `{X₁, X₂, X₃, X₄}`. -/
def l413LieSpan : Submodule ℝ PlanarVectorField :=
  Submodule.span ℝ {l413X1, l413X2, l413X3, l413X4}

lemma l413X1_def : l413X1 = PlanarVectorField.stateTrans := by rfl
lemma l413X2_def : l413X2 = PlanarVectorField.paramTrans := by rfl
lemma l413X3_def : l413X3 = PlanarVectorField.paramScale := by rfl
lemma l413X4_def : l413X4 = PlanarVectorField.stateScale := by rfl

/-- Explicit coordinate characterization of membership in `l413LieSpan`. -/
theorem mem_l413LieSpan_iff (X : PlanarVectorField) :
    X ∈ l413LieSpan ↔
      ∃ c₁ c₂ c₃ c₄ : ℝ, X = c₁ • l413X1 + c₂ • l413X2 + c₃ • l413X3 + c₄ • l413X4 := by
  constructor
  · intro hX
    refine Submodule.span_induction
      (p := fun Y _ ↦ ∃ c₁ c₂ c₃ c₄ : ℝ, Y = c₁ • l413X1 + c₂ • l413X2 + c₃ • l413X3 + c₄ • l413X4)
      ?_ ⟨0, 0, 0, 0, by simp⟩ ?_ ?_ hX
    · rintro Y (rfl | rfl | rfl | rfl)
      · exact ⟨1, 0, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, 0, by simp⟩
      · exact ⟨0, 0, 1, 0, by simp⟩
      · exact ⟨0, 0, 0, 1, by simp⟩
    · rintro _ _ _ _ ⟨a₁, a₂, a₃, a₄, rfl⟩ ⟨b₁, b₂, b₃, b₄, rfl⟩
      exact ⟨a₁ + b₁, a₂ + b₂, a₃ + b₃, a₄ + b₄, by ext <;> simp <;> ring⟩
    · rintro a _ _ ⟨b₁, b₂, b₃, b₄, rfl⟩
      exact ⟨a * b₁, a * b₂, a * b₃, a * b₄, by ext <;> simp <;> ring⟩
  · rintro ⟨c₁, c₂, c₃, c₄, rfl⟩
    have m1 : l413X1 ∈ l413LieSpan := Submodule.subset_span (by simp)
    have m2 : l413X2 ∈ l413LieSpan := Submodule.subset_span (by simp)
    have m3 : l413X3 ∈ l413LieSpan := Submodule.subset_span (by simp)
    have m4 : l413X4 ∈ l413LieSpan := Submodule.subset_span (by simp)
    exact l413LieSpan.add_mem (l413LieSpan.add_mem
      (l413LieSpan.add_mem (l413LieSpan.smul_mem c₁ m1) (l413LieSpan.smul_mem c₂ m2))
      (l413LieSpan.smul_mem c₃ m3)) (l413LieSpan.smul_mem c₄ m4)

/-- Complete commutator table of `{X₁, X₂, X₃, X₄}`: `[X₁, X₄] = X₁`, `[X₂, X₃] = X₂`, and all
other off-diagonal brackets vanish. -/
theorem l413_commutator_table :
    l413X1.lieBracket l413X2 = 0 ∧ l413X1.lieBracket l413X3 = 0 ∧
    l413X1.lieBracket l413X4 = l413X1 ∧ l413X2.lieBracket l413X3 = l413X2 ∧
    l413X2.lieBracket l413X4 = 0 ∧ l413X3.lieBracket l413X4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext t u <;>
    simp [l413X1, l413X2, l413X3, l413X4, actionPlanar_fst, actionPlanar_snd, actionPlanar_const]

/-- Closure of `l413LieSpan` under the planar Lie bracket `PlanarVectorField.lieBracket`. -/
theorem lieBracket_mem_l413LieSpan {X Y : PlanarVectorField}
    (hX : X ∈ l413LieSpan) (hY : Y ∈ l413LieSpan) : X.lieBracket Y ∈ l413LieSpan := by
  rcases (mem_l413LieSpan_iff X).mp hX with ⟨a₁, a₂, a₃, a₄, rfl⟩
  rcases (mem_l413LieSpan_iff Y).mp hY with ⟨b₁, b₂, b₃, b₄, rfl⟩
  rw [mem_l413LieSpan_iff]
  refine ⟨a₁ * b₄ - a₄ * b₁, a₂ * b₃ - a₃ * b₂, 0, 0, ?_⟩
  have hxi : ∀ c₂ c₃ : ℝ, Differentiable ℝ (fun p : ℝ × ℝ ↦ c₂ * 1 + c₃ * p.1) :=
    fun _ _ ↦ (contDiff_const.add (contDiff_const.mul contDiff_fst)).differentiable one_ne_zero
  have heta : ∀ c₁ c₄ : ℝ, Differentiable ℝ (fun p : ℝ × ℝ ↦ c₁ * 1 + c₄ * p.2) :=
    fun _ _ ↦ (contDiff_const.add (contDiff_const.mul contDiff_snd)).differentiable one_ne_zero
  ext t u
  · simp only [PlanarVectorField.lieBracket_xi, PlanarVectorField.add_xi, PlanarVectorField.smul_xi,
      l413X1, l413X2, l413X3, l413X4, PlanarVectorField.stateTrans_xi,
      PlanarVectorField.paramTrans_xi, PlanarVectorField.paramScale_xi,
      PlanarVectorField.stateScale_xi, mul_zero, zero_add, add_zero]
    rw [PlanarVectorField.actionPlanar_eq _ t u (hxi b₂ b₃ (t, u)),
      PlanarVectorField.actionPlanar_eq _ t u (hxi a₂ a₃ (t, u))]
    simp [planarPartialT_def, planarPartialU_def]; ring
  · simp only [PlanarVectorField.lieBracket_eta, PlanarVectorField.add_eta,
      PlanarVectorField.smul_eta, l413X1, l413X2, l413X3, l413X4,
      PlanarVectorField.stateTrans_eta, PlanarVectorField.paramTrans_eta,
      PlanarVectorField.paramScale_eta, PlanarVectorField.stateScale_eta, mul_zero, add_zero]
    rw [PlanarVectorField.actionPlanar_eq _ t u (heta b₁ b₄ (t, u)),
      PlanarVectorField.actionPlanar_eq _ t u (heta a₁ a₄ (t, u))]
    simp [planarPartialT_def, planarPartialU_def]; ring

/-- Every element of `l413LieSpan` preserves constant delay `τ` (`IsDelayUniform τ X`). -/
theorem isDelayUniform_of_mem_l413LieSpan (τ : ℝ) {X : PlanarVectorField} (hX : X ∈ l413LieSpan) :
    IsDelayUniform τ X := by
  rcases (mem_l413LieSpan_iff X).mp hX with ⟨c₁, c₂, c₃, c₄, rfl⟩
  intro t u_p u um
  simp [l413X1, l413X2, l413X3, l413X4]; ring

/-- Every element of `l413LieSpan` has constant time-scaling rate (`ξ'(s + τ) = ξ'(s)`). -/
theorem deriv_xi_periodic_of_mem_l413LieSpan (τ : ℝ) {X : PlanarVectorField}
    (hX : X ∈ l413LieSpan) (s : ℝ) :
    deriv (fun r ↦ X.xi r 0) (s + τ) = deriv (fun r ↦ X.xi r 0) s := by
  rcases (mem_l413LieSpan_iff X).mp hX with ⟨c₁, c₂, c₃, c₄, rfl⟩
  have heq : (fun r ↦ (c₁ • l413X1 + c₂ • l413X2 + c₃ • l413X3 + c₄ • l413X4).xi r 0) =
      fun r ↦ c₂ + c₃ * r := funext fun r ↦ by simp [l413X1, l413X2, l413X3, l413X4]
  rw [heq]; simp

/-! ### 2. First- and second-order differential invariants `(I₁, I₂, I₃)` -/

/-- First differential invariant `I₁ = (u - u⁻) / (u̇ (t - t⁻))` on the delay 1-jet space. -/
noncomputable def l413Inv1 (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (q.2.2.1 - q.2.2.2.1) / (q.2.2.2.2.1 * (q.1 - q.2.1))

/-- Second differential invariant `I₂ = u̇⁻ / u̇` on the delay 1-jet space. -/
noncomputable def l413Inv2 (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ := q.2.2.2.2.2 / q.2.2.2.2.1

/-- Third differential invariant `I₃ = (t - t⁻) ü / u̇` on the second-order delay jet space. -/
noncomputable def l413Inv3 (t tm _u v a : ℝ) : ℝ := (t - tm) * a / v

lemma l413Inv1_def (t tm u um v vm : ℝ) :
    l413Inv1 (t, tm, u, um, v, vm) = (u - um) / (v * (t - tm)) := by rfl

lemma l413Inv2_def (t tm u um v vm : ℝ) : l413Inv2 (t, tm, u, um, v, vm) = vm / v := by rfl

lemma l413Inv3_def (t tm u v a : ℝ) : l413Inv3 t tm u v a = (t - tm) * a / v := by rfl

/-- Second-order prolonged generator action on `(t, t⁻, u, u̇, ü)`. -/
noncomputable def PlanarVectorField.prolongDelayJet2 (X : PlanarVectorField)
    (F : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (t tm u v a : ℝ) : ℝ :=
  fderiv ℝ F (t, tm, u, v, a)
    (X.xi t u, X.xi tm 0, X.eta t u, X.prolong1 t u v, X.prolong2 t u v a)

private lemma contDiffAt_l413Inv1 {q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ} {n : WithTop ℕ∞}
    (hv : q.2.2.2.2.1 ≠ 0) (ht : q.1 ≠ q.2.1) : ContDiffAt ℝ n l413Inv1 q := by
  have c1 : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.1) := contDiff_fst
  have c2 : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have c3 : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have c4 : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  have c5 : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  exact (c3.sub c4).contDiffAt.div (c5.mul (c1.sub c2)).contDiffAt
    (mul_ne_zero hv (sub_ne_zero.mpr ht))

private lemma contDiffAt_l413Inv2 {q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ} {n : WithTop ℕ∞}
    (hv : q.2.2.2.2.1 ≠ 0) : ContDiffAt ℝ n l413Inv2 q := by
  have c5 : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  have c6 : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
  exact c6.contDiffAt.div c5.contDiffAt hv

private lemma fderiv_l413Inv1_eq {t tm u um v vm : ℝ} (hv : v ≠ 0) (ht : t ≠ tm)
    (δt δtm δu δum δv δvm : ℝ) :
    fderiv ℝ l413Inv1 (t, tm, u, um, v, vm) (δt, δtm, δu, δum, δv, δvm) =
      ((δu - δum) * (v * (t - tm)) - (u - um) * (δv * (t - tm) + v * (δt - δtm))) /
        (v * (t - tm)) ^ 2 := by
  have hl : ∀ x d : ℝ, HasDerivAt (fun s : ℝ ↦ x + s * d) d 0 := fun x d ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add x
  have hγ := (hl t δt).prodMk ((hl tm δtm).prodMk ((hl u δu).prodMk
    ((hl um δum).prodMk ((hl v δv).prodMk (hl vm δvm)))))
  have h1 := ((contDiffAt_l413Inv1 (q := (t, tm, u, um, v, vm)) (n := 1) hv ht).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)
  have h2 := ((hl u δu).fun_sub (hl um δum)).fun_div
    ((hl v δv).fun_mul ((hl t δt).fun_sub (hl tm δtm)))
    (by simpa using mul_ne_zero hv (sub_ne_zero.mpr ht))
  exact h1.unique (by simpa [l413Inv1, Function.comp_def] using h2)

private lemma fderiv_l413Inv2_eq {t tm u um v vm : ℝ} (hv : v ≠ 0)
    (δt δtm δu δum δv δvm : ℝ) :
    fderiv ℝ l413Inv2 (t, tm, u, um, v, vm) (δt, δtm, δu, δum, δv, δvm) =
      (δvm * v - vm * δv) / v ^ 2 := by
  have hl : ∀ x d : ℝ, HasDerivAt (fun s : ℝ ↦ x + s * d) d 0 := fun x d ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add x
  have hγ := (hl t δt).prodMk ((hl tm δtm).prodMk ((hl u δu).prodMk
    ((hl um δum).prodMk ((hl v δv).prodMk (hl vm δvm)))))
  have h1 := ((contDiffAt_l413Inv2 (q := (t, tm, u, um, v, vm)) (n := 1) hv).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)
  exact h1.unique (by simpa [l413Inv2, Function.comp_def] using
    (hl vm δvm).fun_div (hl v δv) (by simpa using hv))

private lemma prolongDelayLag_eq_fderiv {X : PlanarVectorField}
    {F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {t tm u um v vm : ℝ}
    (hF : DifferentiableAt ℝ F (t, tm, u, um, v, vm)) :
    X.prolongDelayLag F (t, tm, u, um, v, vm) =
      fderiv ℝ F (t, tm, u, um, v, vm)
        (X.xi t u, X.xi tm um, X.eta t u, X.eta tm um,
         X.prolong1 t u v, X.prolong1 tm um vm) := by
  rw [fderiv_delayLag_eq hF, PlanarVectorField.prolongDelayLag_def]; ring

private lemma prolong1_l413_comb (c₁ c₂ c₃ c₄ s w vel : ℝ) :
    (c₁ • l413X1 + c₂ • l413X2 + c₃ • l413X3 + c₄ • l413X4).prolong1 s w vel =
      (c₄ - c₃) * vel := by
  set Y := c₁ • l413X1 + c₂ • l413X2 + c₃ • l413X3 + c₄ • l413X4
  have hxi : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Y.xi p.1 p.2) (s, w) := by
    change DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ c₁ * 0 + c₂ * 1 + c₃ * p.1 + c₄ * 0) (s, w)
    exact (((contDiff_const.add contDiff_const).add (contDiff_const.mul contDiff_fst)).add
      contDiff_const).differentiable one_ne_zero (s, w)
  have heta : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Y.eta p.1 p.2) (s, w) := by
    change DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ c₁ * 1 + c₂ * 0 + c₃ * 0 + c₄ * p.2) (s, w)
    exact (((contDiff_const.add contDiff_const).add contDiff_const).add
      (contDiff_const.mul contDiff_snd)).differentiable one_ne_zero (s, w)
  rw [Y.prolong1_eq s w vel hxi heta]
  simp [Y, l413X1, l413X2, l413X3, l413X4, planarPartialT_def, planarPartialU_def]; ring

/-- Exact prolonged invariance of `l413Inv1` under every element of `l413LieSpan` on
`v ≠ 0 ∧ t ≠ tm`. -/
theorem prolongDelayLag_l413Inv1_eq_zero {X : PlanarVectorField} (hX : X ∈ l413LieSpan)
    {t tm u um v vm : ℝ} (hv : v ≠ 0) (ht : t ≠ tm) :
    X.prolongDelayLag l413Inv1 (t, tm, u, um, v, vm) = 0 := by
  rcases (mem_l413LieSpan_iff X).mp hX with ⟨c₁, c₂, c₃, c₄, rfl⟩
  rw [prolongDelayLag_eq_fderiv ((contDiffAt_l413Inv1 (n := 1) hv ht).differentiableAt one_ne_zero),
    fderiv_l413Inv1_eq hv ht, prolong1_l413_comb]
  simp only [l413X1, l413X2, l413X3, l413X4, PlanarVectorField.add_xi, PlanarVectorField.smul_xi,
    PlanarVectorField.add_eta, PlanarVectorField.smul_eta, PlanarVectorField.stateTrans_xi,
    PlanarVectorField.paramTrans_xi, PlanarVectorField.paramScale_xi,
    PlanarVectorField.stateScale_xi, PlanarVectorField.stateTrans_eta,
    PlanarVectorField.paramTrans_eta, PlanarVectorField.paramScale_eta,
    PlanarVectorField.stateScale_eta]
  field_simp [hv, sub_ne_zero.mpr ht]; ring

/-- Exact prolonged invariance of `l413Inv2` under every element of `l413LieSpan` on `v ≠ 0`. -/
theorem prolongDelayLag_l413Inv2_eq_zero {X : PlanarVectorField} (hX : X ∈ l413LieSpan)
    {t tm u um v vm : ℝ} (hv : v ≠ 0) :
    X.prolongDelayLag l413Inv2 (t, tm, u, um, v, vm) = 0 := by
  rcases (mem_l413LieSpan_iff X).mp hX with ⟨c₁, c₂, c₃, c₄, rfl⟩
  rw [prolongDelayLag_eq_fderiv ((contDiffAt_l413Inv2 (n := 1) hv).differentiableAt one_ne_zero),
    fderiv_l413Inv2_eq hv, prolong1_l413_comb, prolong1_l413_comb]
  field_simp [hv]; ring

/-- Exact second-order prolonged invariance of `l413Inv3` under all four generators `X₁, X₂, X₃, X₄`
on the guarded domain `v ≠ 0`. -/
theorem prolongJet2_l413Inv3_eq_zero {t tm u v a : ℝ} (hv : v ≠ 0) :
    l413X1.prolongDelayJet2
      (fun z ↦ l413Inv3 z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) t tm u v a = 0 ∧
    l413X2.prolongDelayJet2
      (fun z ↦ l413Inv3 z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) t tm u v a = 0 ∧
    l413X3.prolongDelayJet2
      (fun z ↦ l413Inv3 z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) t tm u v a = 0 ∧
    l413X4.prolongDelayJet2
      (fun z ↦ l413Inv3 z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) t tm u v a = 0 := by
  have hf : ∀ δt δtm δu δv δa : ℝ,
      fderiv ℝ (fun z : ℝ × ℝ × ℝ × ℝ × ℝ ↦ l413Inv3 z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
        (t, tm, u, v, a) (δt, δtm, δu, δv, δa) =
      (((δt - δtm) * a + (t - tm) * δa) * v - (t - tm) * a * δv) / v ^ 2 := fun δt δtm δu δv δa ↦ by
    have hcd : ContDiffAt ℝ 1
        (fun z : ℝ × ℝ × ℝ × ℝ × ℝ ↦ ((z.1 - z.2.1) * z.2.2.2.2) / z.2.2.2.1) (t, tm, u, v, a) := by
      have c1 : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ × ℝ ↦ z.1) := contDiff_fst
      have c2 : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ × ℝ ↦ z.2.1) := contDiff_fst.comp contDiff_snd
      have c4 : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ × ℝ ↦ z.2.2.2.1) :=
        contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
      have c5 : ContDiff ℝ 1 (fun z : ℝ × ℝ × ℝ × ℝ × ℝ ↦ z.2.2.2.2) :=
        contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
      exact ((c1.sub c2).mul c5).contDiffAt.div c4.contDiffAt hv
    have hl : ∀ x d : ℝ, HasDerivAt (fun s : ℝ ↦ x + s * d) d 0 := fun x d ↦ by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add x
    have hγ := (hl t δt).prodMk ((hl tm δtm).prodMk ((hl u δu).prodMk ((hl v δv).prodMk (hl a δa))))
    have h1 := (hcd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)
    have h2 := (((hl t δt).fun_sub (hl tm δtm)).fun_mul (hl a δa)).fun_div (hl v δv)
      (by simpa using hv)
    exact h1.unique (by simpa [l413Inv3, Function.comp_def] using h2)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> {
    simp only [PlanarVectorField.prolongDelayJet2, l413X1, l413X2, l413X3, l413X4,
      PlanarVectorField.stateTrans_xi, PlanarVectorField.paramTrans_xi,
      PlanarVectorField.paramScale_xi, PlanarVectorField.stateScale_xi,
      PlanarVectorField.stateTrans_eta, PlanarVectorField.paramTrans_eta,
      PlanarVectorField.paramScale_eta, PlanarVectorField.stateScale_eta,
      PlanarVectorField.prolong1_stateTrans, PlanarVectorField.prolong1_paramTrans,
      PlanarVectorField.prolong1_paramScale, PlanarVectorField.prolong1_stateScale,
      PlanarVectorField.prolong2_stateTrans, PlanarVectorField.prolong2_paramTrans,
      PlanarVectorField.prolong2_paramScale, PlanarVectorField.prolong2_stateScale, hf]
    field_simp [hv]; ring }

/-- Joint surjectivity of `(I₁, I₂, I₃)` on the guarded domain `v ≠ 0 ∧ t ≠ tm`. -/
theorem l413Invariants_joint_surjective (c₁ c₂ c₃ : ℝ) :
    ∃ t tm u um v vm a : ℝ, v ≠ 0 ∧ t ≠ tm ∧ l413Inv1 (t, tm, u, um, v, vm) = c₁ ∧
      l413Inv2 (t, tm, u, um, v, vm) = c₂ ∧ l413Inv3 t tm u v a = c₃ :=
  ⟨1, 0, c₁, 0, 1, c₂, c₃, one_ne_zero, one_ne_zero, by simp [l413Inv1], by simp [l413Inv2],
    by simp [l413Inv3]⟩

/-! ### 3. Invariant Elsgolts equation from `L(I₁, I₂)` and `u(t) = exp(t)` witness -/

/-- Delay Lagrangian `L(q) = Φ(I₁(q), I₂(q))` built from a profile `Φ` of `(I₁, I₂)`. -/
noncomputable def l413Lag (Φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  Φ (l413Inv1 q, l413Inv2 q)

lemma l413Lag_def (Φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :
    l413Lag Φ q = Φ (l413Inv1 q, l413Inv2 q) := by rfl

private lemma prolongDelayLag_l413Lag_eq_zero {Φ : ℝ × ℝ → ℝ} {X : PlanarVectorField}
    (hX : X ∈ l413LieSpan) {t tm u um v vm : ℝ} (hv : v ≠ 0) (ht : t ≠ tm)
    (hΦ : DifferentiableAt ℝ Φ (l413Inv1 (t, tm, u, um, v, vm), l413Inv2 (t, tm, u, um, v, vm))) :
    X.prolongDelayLag (l413Lag Φ) (t, tm, u, um, v, vm) = 0 := by
  set q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := (t, tm, u, um, v, vm)
  have hi1 := (contDiffAt_l413Inv1 (q := q) (n := 1) hv ht).differentiableAt one_ne_zero
  have hi2 := (contDiffAt_l413Inv2 (q := q) (n := 1) hv).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (l413Lag Φ)
      ((fderiv ℝ Φ (l413Inv1 q, l413Inv2 q)).comp
        ((fderiv ℝ l413Inv1 q).prod (fderiv ℝ l413Inv2 q))) q :=
    hΦ.hasFDerivAt.comp q (hi1.hasFDerivAt.prodMk hi2.hasFDerivAt)
  rw [prolongDelayLag_eq_fderiv hcomp.differentiableAt, hcomp.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    show fderiv ℝ l413Inv1 q _ = 0 by
      rw [← prolongDelayLag_eq_fderiv hi1]; exact prolongDelayLag_l413Inv1_eq_zero hX hv ht,
    show fderiv ℝ l413Inv2 q _ = 0 by
      rw [← prolongDelayLag_eq_fderiv hi2]; exact prolongDelayLag_l413Inv2_eq_zero hX hv]
  exact (fderiv ℝ Φ (l413Inv1 q, l413Inv2 q)).map_zero

/-- Strict Lagrangian invariance of `l413Lag Φ` under `X₁ = ∂_u` on `v ≠ 0 ∧ t ≠ tm`. -/
theorem delayLagInvarianceExpr_l413Lag_x1 {Φ : ℝ × ℝ → ℝ} {t tm u um v vm : ℝ}
    (hv : v ≠ 0) (ht : t ≠ tm)
    (hΦ : DifferentiableAt ℝ Φ (l413Inv1 (t, tm, u, um, v, vm), l413Inv2 (t, tm, u, um, v, vm))) :
    l413X1.delayLagInvarianceExpr (l413Lag Φ) (t, tm, u, um, v, vm) = 0 := by
  rw [PlanarVectorField.delayLagInvarianceExpr_def,
    prolongDelayLag_l413Lag_eq_zero (Submodule.subset_span (by simp)) hv ht hΦ]; simp [l413X1]

/-- Strict Lagrangian invariance of `l413Lag Φ` under `X₂ = ∂_t` on `v ≠ 0 ∧ t ≠ tm`. -/
theorem delayLagInvarianceExpr_l413Lag_x2 {Φ : ℝ × ℝ → ℝ} {t tm u um v vm : ℝ}
    (hv : v ≠ 0) (ht : t ≠ tm)
    (hΦ : DifferentiableAt ℝ Φ (l413Inv1 (t, tm, u, um, v, vm), l413Inv2 (t, tm, u, um, v, vm))) :
    l413X2.delayLagInvarianceExpr (l413Lag Φ) (t, tm, u, um, v, vm) = 0 := by
  rw [PlanarVectorField.delayLagInvarianceExpr_def,
    prolongDelayLag_l413Lag_eq_zero (Submodule.subset_span (by simp)) hv ht hΦ]; simp [l413X2]

/-- Strict Lagrangian invariance of `l413Lag Φ` under `X₄ = u ∂_u` on `v ≠ 0 ∧ t ≠ tm`. -/
theorem delayLagInvarianceExpr_l413Lag_x4 {Φ : ℝ × ℝ → ℝ} {t tm u um v vm : ℝ}
    (hv : v ≠ 0) (ht : t ≠ tm)
    (hΦ : DifferentiableAt ℝ Φ (l413Inv1 (t, tm, u, um, v, vm), l413Inv2 (t, tm, u, um, v, vm))) :
    l413X4.delayLagInvarianceExpr (l413Lag Φ) (t, tm, u, um, v, vm) = 0 := by
  rw [PlanarVectorField.delayLagInvarianceExpr_def,
    prolongDelayLag_l413Lag_eq_zero (Submodule.subset_span (by simp)) hv ht hΦ]; simp [l413X4]

/-- Non-invariance of `l413Lag Φ` under `X₃ = t ∂_t`: on `v ≠ 0 ∧ t ≠ tm`,
`X₃.delayLagInvarianceExpr (l413Lag Φ) q = l413Lag Φ q`. -/
theorem delayLagInvarianceExpr_l413Lag_x3 {Φ : ℝ × ℝ → ℝ} {t tm u um v vm : ℝ}
    (hv : v ≠ 0) (ht : t ≠ tm)
    (hΦ : DifferentiableAt ℝ Φ (l413Inv1 (t, tm, u, um, v, vm), l413Inv2 (t, tm, u, um, v, vm))) :
    l413X3.delayLagInvarianceExpr (l413Lag Φ) (t, tm, u, um, v, vm) =
      l413Lag Φ (t, tm, u, um, v, vm) := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (t, u) :=
    hasFDerivAt_fst
  rw [PlanarVectorField.delayLagInvarianceExpr_def,
    prolongDelayLag_l413Lag_eq_zero (Submodule.subset_span (by simp)) hv ht hΦ, zero_add]
  simp [l413X3, planarTotalDeriv1_def, hfst.fderiv]

/-- General `L_{4.13}` invariance expression: for `X = c₁ X₁ + c₂ X₂ + c₃ X₃ + c₄ X₄`,
`X.delayLagInvarianceExpr (l413Lag Φ) q = c₃ * l413Lag Φ q` on `v ≠ 0 ∧ t ≠ tm`. -/
theorem delayLagInvarianceExpr_l413Lag_of_mem {Φ : ℝ × ℝ → ℝ} {c₁ c₂ c₃ c₄ t tm u um v vm : ℝ}
    (hv : v ≠ 0) (ht : t ≠ tm)
    (hΦ : DifferentiableAt ℝ Φ (l413Inv1 (t, tm, u, um, v, vm), l413Inv2 (t, tm, u, um, v, vm))) :
    (c₁ • l413X1 + c₂ • l413X2 + c₃ • l413X3 + c₄ • l413X4).delayLagInvarianceExpr
        (l413Lag Φ) (t, tm, u, um, v, vm) = c₃ * l413Lag Φ (t, tm, u, um, v, vm) := by
  set Y := c₁ • l413X1 + c₂ • l413X2 + c₃ • l413X3 + c₄ • l413X4
  have hmem : Y ∈ l413LieSpan := (mem_l413LieSpan_iff Y).mpr ⟨c₁, c₂, c₃, c₄, rfl⟩
  have hxi : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ Y.xi p.1 p.2) (t, u) := by
    change DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ c₁ * 0 + c₂ * 1 + c₃ * p.1 + c₄ * 0) (t, u)
    exact (((contDiff_const.add contDiff_const).add (contDiff_const.mul contDiff_fst)).add
      contDiff_const).differentiable one_ne_zero (t, u)
  rw [PlanarVectorField.delayLagInvarianceExpr_def,
    prolongDelayLag_l413Lag_eq_zero hmem hv ht hΦ, zero_add,
    planarTotalDeriv1_eq hxi]
  simp only [Y, l413X1, l413X2, l413X3, l413X4, PlanarVectorField.add_xi,
    PlanarVectorField.smul_xi, PlanarVectorField.stateTrans_xi, PlanarVectorField.paramTrans_xi,
    PlanarVectorField.paramScale_xi, PlanarVectorField.stateScale_xi, planarPartialT_def,
    planarPartialU_def]
  simp; ring

/-- Elsgolts operator identity for `X₃ = t ∂_t` on `l413Lag Φ`: `elsgoltsJet` of
`X₃.delayLagInvarianceExpr (l413Lag Φ)` equals `elsgoltsJet (l413Lag Φ)` on the guarded domain, so
`X₃` is admitted by the Elsgolts equation of `l413Lag Φ`. -/
theorem elsgoltsJet_delayLagInvarianceExpr_l413Lag_x3 {Φ : ℝ × ℝ → ℝ}
    {t tm tp u_p u um vp v vm ap a am : ℝ} (hΦ : ContDiff ℝ 3 Φ)
    (hv : v ≠ 0) (hvp : vp ≠ 0) (ht : t ≠ tm) (htp : tp ≠ t) :
    elsgoltsJet (l413X3.delayLagInvarianceExpr (l413Lag Φ))
        (t, tm, u, um, v, vm) (tp, t, u_p, u, vp, v) ap a am =
      elsgoltsJet (l413Lag Φ) (t, tm, u, um, v, vm) (tp, t, u_p, u, vp, v) ap a am ∧
    (elsgoltsJet (l413Lag Φ) (t, tm, u, um, v, vm) (tp, t, u_p, u, vp, v) ap a am = 0 →
      tp - t = t - tm →
      l413X3.prolongElsgoltsJet (l413Lag Φ) (tp, t, tm, u_p, u, um, vp, v, vm) ap a am = 0) := by
  have cv : Continuous (fun r : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ r.2.2.2.2.1) :=
    continuous_fst.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hopen : IsOpen {r : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ | r.2.2.2.2.1 ≠ 0 ∧ r.1 - r.2.1 ≠ 0} :=
    (isOpen_ne.preimage cv).inter
      (isOpen_ne.preimage (continuous_fst.sub (continuous_fst.comp continuous_snd)))
  have hev_eq : ∀ {r : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ}, r.2.2.2.2.1 ≠ 0 → r.1 ≠ r.2.1 →
      l413X3.delayLagInvarianceExpr (l413Lag Φ) =ᶠ[𝓝 r] l413Lag Φ := fun {r} hrv hrt ↦
    Filter.eventually_of_mem (hopen.mem_nhds ⟨hrv, sub_ne_zero.mpr hrt⟩) fun z ⟨hzv, hzt⟩ ↦ by
      rcases z with ⟨zt, ztm, zu, zum, zv, zvm⟩
      exact delayLagInvarianceExpr_l413Lag_x3 hzv (sub_ne_zero.mp hzt)
        ((hΦ.of_le (by norm_num)).differentiable one_ne_zero _)
  have hL_cd : ∀ {r : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ}, r.2.2.2.2.1 ≠ 0 → r.1 ≠ r.2.1 →
      ContDiffAt ℝ 3 (l413Lag Φ) r := fun {r} hrv hrt ↦
    hΦ.contDiffAt.comp r ((contDiffAt_l413Inv1 hrv hrt).prodMk (contDiffAt_l413Inv2 hrv))
  let q3 : TriJet9 := (tp, t, tm, u_p, u, um, vp, v, vm)
  have hev_sum : triLagSum (l413X3.delayLagInvarianceExpr (l413Lag Φ)) =ᶠ[𝓝 q3]
      triLagSum (l413Lag Φ) :=
    (((triProjCurr.continuous.continuousAt (x := q3)).eventually
        (hev_eq (r := (t, tm, u, um, v, vm)) hv ht)).and
      ((triProjPlus.continuous.continuousAt (x := q3)).eventually
        (hev_eq (r := (tp, t, u_p, u, vp, v)) hvp htp))).mono
      fun r ⟨hr1, hr2⟩ ↦ by
        rcases r with ⟨rp, rt, rtm, rup, ru, rum, rvp, rv, rvm⟩
        simp only [triLagSum_def]; exact congrArg₂ (· + ·) hr1 hr2
  have hcd_curr := hL_cd (r := (t, tm, u, um, v, vm)) hv ht
  have hcd_plus := hL_cd (r := (tp, t, u_p, u, vp, v)) hvp htp
  have hj_eq : elsgoltsJet (l413X3.delayLagInvarianceExpr (l413Lag Φ))
      (t, tm, u, um, v, vm) (tp, t, u_p, u, vp, v) ap a am =
      elsgoltsJet (l413Lag Φ) (t, tm, u, um, v, vm) (tp, t, u_p, u, vp, v) ap a am := by
    rw [← triMidEulerLagrange_triLagSum
        (contDiffAt_delayLagInvarianceExpr contDiff_fst contDiff_const hcd_curr)
        (contDiffAt_delayLagInvarianceExpr contDiff_fst contDiff_const hcd_plus) ap a am,
      triMidEulerLagrange_congr_of_eventuallyEq hev_sum ap a am,
      triMidEulerLagrange_triLagSum (hcd_curr.of_le (by norm_num))
        (hcd_plus.of_le (by norm_num)) ap a am]
  refine ⟨hj_eq, fun hshell htau ↦ ?_⟩
  set τ := t - tm
  have htp_eq : tp = t + τ := by linarith
  have htm_eq : tm = t - τ := by ring
  subst htp_eq
  rw [htm_eq] at hshell hcd_curr hj_eq ⊢
  have hmem : l413X3 ∈ l413LieSpan := Submodule.subset_span (by simp)
  rw [← elsgoltsJet_delayLagInvarianceExpr_eq_of_eq_zero (isDelayUniform_of_mem_l413LieSpan τ hmem)
    contDiff_fst contDiff_const (deriv_xi_periodic_of_mem_l413LieSpan τ hmem) hcd_curr hcd_plus
    hshell, hj_eq, hshell]

private lemma delayTotalDeriv_const_mul (c : ℝ) (G : Jet6 → ℝ) (q : Jet6) (a am : ℝ) :
    delayTotalDeriv (fun w ↦ c * G w) q a am = c * delayTotalDeriv G q a am := by
  rcases q with ⟨t, tm, u, um, v, vm⟩
  rw [delayTotalDeriv_def, delayTotalDeriv_def, delayTotalDerivCurr_def, delayTotalDerivCurr_def,
    delayTotalDerivMinus_def, delayTotalDerivMinus_def]
  simp only [lagPartialT_def, lagPartialTm_def, lagPartialU_def, lagPartialUm_def,
    lagPartialV_def, lagPartialVm_def, deriv_const_mul_field]; ring

private lemma elsgoltsJet_const_mul (c : ℝ) (G : Jet6 → ℝ) (q qp : Jet6) (ap a am : ℝ) :
    elsgoltsJet (fun w ↦ c * G w) q qp ap a am = c * elsgoltsJet G q qp ap a am := by
  have hv : lagPartialV (fun w ↦ c * G w) = fun w ↦ c * lagPartialV G w := by
    ext ⟨t, tm, u, um, v, vm⟩; rw [lagPartialV_def, lagPartialV_def, deriv_const_mul_field]
  have hvm : lagPartialVm (fun w ↦ c * G w) = fun w ↦ c * lagPartialVm G w := by
    ext ⟨t, tm, u, um, v, vm⟩; rw [lagPartialVm_def, lagPartialVm_def, deriv_const_mul_field]
  rcases q with ⟨t, tm, u, um, v, vm⟩; rcases qp with ⟨tp, t', u_p, u', vp, v'⟩
  rw [elsgoltsJet_def, elsgoltsJet_def, hv, hvm, delayTotalDeriv_const_mul,
    delayTotalDeriv_const_mul, lagPartialU_def, lagPartialU_def, lagPartialUm_def, lagPartialUm_def,
    deriv_const_mul_field, deriv_const_mul_field]
  ring

/-- Full `L_{4.13}` Elsgolts invariance: every generator combination `X ∈ l413LieSpan` is admitted
by the Elsgolts equation of `l413Lag Φ` on the guarded domain `v ≠ 0 ∧ vp ≠ 0 ∧ t ≠ tm ∧ tp ≠ t`. -/
theorem elsgoltsJet_l413Lag_invariant_of_mem_l413LieSpan {Φ : ℝ × ℝ → ℝ}
    {X : PlanarVectorField} (hX : X ∈ l413LieSpan) {t tm tp u_p u um vp v vm ap a am : ℝ}
    (hΦ : ContDiff ℝ 3 Φ) (hv : v ≠ 0) (hvp : vp ≠ 0) (ht : t ≠ tm) (htp : tp ≠ t)
    (htau : tp - t = t - tm)
    (hshell : elsgoltsJet (l413Lag Φ) (t, tm, u, um, v, vm) (tp, t, u_p, u, vp, v) ap a am = 0) :
    X.prolongElsgoltsJet (l413Lag Φ) (tp, t, tm, u_p, u, um, vp, v, vm) ap a am = 0 := by
  rcases (mem_l413LieSpan_iff X).mp hX with ⟨c₁, c₂, c₃, c₄, rfl⟩
  set Y := c₁ • l413X1 + c₂ • l413X2 + c₃ • l413X3 + c₄ • l413X4
  have hmem : Y ∈ l413LieSpan := (mem_l413LieSpan_iff Y).mpr ⟨c₁, c₂, c₃, c₄, rfl⟩
  have cv : Continuous (fun r : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ r.2.2.2.2.1) :=
    continuous_fst.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hopen : IsOpen {r : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ | r.2.2.2.2.1 ≠ 0 ∧ r.1 - r.2.1 ≠ 0} :=
    (isOpen_ne.preimage cv).inter
      (isOpen_ne.preimage (continuous_fst.sub (continuous_fst.comp continuous_snd)))
  have hev_eq : ∀ {r : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ}, r.2.2.2.2.1 ≠ 0 → r.1 ≠ r.2.1 →
      Y.delayLagInvarianceExpr (l413Lag Φ) =ᶠ[𝓝 r] fun w ↦ c₃ * l413Lag Φ w :=
    fun {r} hrv hrt ↦ Filter.eventually_of_mem (hopen.mem_nhds ⟨hrv, sub_ne_zero.mpr hrt⟩)
      fun z ⟨hzv, hzt⟩ ↦ by
        rcases z with ⟨zt, ztm, zu, zum, zv, zvm⟩
        exact delayLagInvarianceExpr_l413Lag_of_mem hzv (sub_ne_zero.mp hzt)
          ((hΦ.of_le (by norm_num)).differentiable one_ne_zero _)
  have hL_cd : ∀ {r : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ}, r.2.2.2.2.1 ≠ 0 → r.1 ≠ r.2.1 →
      ContDiffAt ℝ 3 (l413Lag Φ) r := fun {r} hrv hrt ↦
    hΦ.contDiffAt.comp r ((contDiffAt_l413Inv1 hrv hrt).prodMk (contDiffAt_l413Inv2 hrv))
  have hxi3 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ Y.xi p.1 p.2) := by
    change ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ c₁ * 0 + c₂ * 1 + c₃ * p.1 + c₄ * 0)
    exact (((contDiff_const.add contDiff_const).add (contDiff_const.mul contDiff_fst)).add
      contDiff_const)
  have heta3 : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ Y.eta p.1 p.2) := by
    change ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ c₁ * 1 + c₂ * 0 + c₃ * 0 + c₄ * p.2)
    exact (((contDiff_const.add contDiff_const).add contDiff_const).add
      (contDiff_const.mul contDiff_snd))
  let q3 : TriJet9 := (tp, t, tm, u_p, u, um, vp, v, vm)
  have hev_sum : triLagSum (Y.delayLagInvarianceExpr (l413Lag Φ)) =ᶠ[𝓝 q3]
      triLagSum (fun w ↦ c₃ * l413Lag Φ w) :=
    (((triProjCurr.continuous.continuousAt (x := q3)).eventually
        (hev_eq (r := (t, tm, u, um, v, vm)) hv ht)).and
      ((triProjPlus.continuous.continuousAt (x := q3)).eventually
        (hev_eq (r := (tp, t, u_p, u, vp, v)) hvp htp))).mono
      fun r ⟨hr1, hr2⟩ ↦ by
        rcases r with ⟨rp, rt, rtm, rup, ru, rum, rvp, rv, rvm⟩
        simp only [triLagSum_def]; exact congrArg₂ (· + ·) hr1 hr2
  have hcd_curr := hL_cd (r := (t, tm, u, um, v, vm)) hv ht
  have hcd_plus := hL_cd (r := (tp, t, u_p, u, vp, v)) hvp htp
  have hj_eq : elsgoltsJet (Y.delayLagInvarianceExpr (l413Lag Φ))
      (t, tm, u, um, v, vm) (tp, t, u_p, u, vp, v) ap a am =
      c₃ * elsgoltsJet (l413Lag Φ) (t, tm, u, um, v, vm) (tp, t, u_p, u, vp, v) ap a am := by
    rw [← triMidEulerLagrange_triLagSum (contDiffAt_delayLagInvarianceExpr hxi3 heta3 hcd_curr)
        (contDiffAt_delayLagInvarianceExpr hxi3 heta3 hcd_plus) ap a am,
      triMidEulerLagrange_congr_of_eventuallyEq hev_sum ap a am,
      triMidEulerLagrange_triLagSum (contDiffAt_const.mul (hcd_curr.of_le (by norm_num)))
        (contDiffAt_const.mul (hcd_plus.of_le (by norm_num))) ap a am,
      elsgoltsJet_const_mul]
  set τ := t - tm
  have htp_eq : tp = t + τ := by linarith
  have htm_eq : tm = t - τ := by ring
  subst htp_eq
  rw [htm_eq] at hshell hcd_curr hj_eq ⊢
  rw [← elsgoltsJet_delayLagInvarianceExpr_eq_of_eq_zero (isDelayUniform_of_mem_l413LieSpan τ hmem)
    hxi3 heta3 (deriv_xi_periodic_of_mem_l413LieSpan τ hmem) hcd_curr hcd_plus hshell,
    hj_eq, hshell, mul_zero]

/-- Concrete joint non-vacuity benchmark on `u(t) = exp(t)` with delay `τ = 1` and `Φ(x, y) = x`:
`u` is `C³` with positive velocity, solves `elsgoltsCurve (l413Lag Φ) 1 u = 0`, makes `X₃ = t ∂_t`
strictly non-invariant on the Lagrangian, yet satisfies `X₃.prolongElsgoltsCurve = 0`. -/
theorem l413_exp_elsgolts_benchmark (t : ℝ) :
    ContDiff ℝ 3 Real.exp ∧ deriv Real.exp t > 0 ∧
    elsgoltsCurve (l413Lag (fun p ↦ p.1)) 1 Real.exp t = 0 ∧
    l413X3.delayLagInvarianceExpr (l413Lag (fun p ↦ p.1)) (delayJet1 Real.exp 1 t) ≠ 0 ∧
    l413X3.prolongElsgoltsCurve (l413Lag (fun p ↦ p.1)) 1 Real.exp t = 0 := by
  have hexp3 : ContDiff ℝ 3 Real.exp := Real.contDiff_exp
  have hd1 : deriv Real.exp = Real.exp := Real.deriv_exp
  have hpos : ∀ s, Real.exp s ≠ 0 := Real.exp_ne_zero
  have hΦ : ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ p.1) := contDiff_fst
  have hL_cd : ∀ s, ContDiffAt ℝ 3 (l413Lag (fun p ↦ p.1)) (delayJet1 Real.exp 1 s) := fun s ↦ by
    have hv : (delayJet1 Real.exp 1 s).2.2.2.2.1 ≠ 0 := by simp [delayJet1_def, hd1, hpos]
    have ht : (delayJet1 Real.exp 1 s).1 ≠ (delayJet1 Real.exp 1 s).2.1 := by
      simp only [delayJet1_def]; linarith
    exact hΦ.contDiffAt.comp _ ((contDiffAt_l413Inv1 hv ht).prodMk (contDiffAt_l413Inv2 hv))
  have hels : ∀ s, elsgoltsCurve (l413Lag (fun p ↦ p.1)) 1 Real.exp s = 0 := fun s ↦ by
    have hpu : lagPartialU l413Inv1 (delayJet1 Real.exp 1 s) = (Real.exp s)⁻¹ := by
      simp only [delayJet1_def, hd1, lagPartialU_def, l413Inv1, sub_sub_cancel, mul_one]
      exact (((hasDerivAt_id' (Real.exp s)).sub_const (Real.exp (s - 1))).div_const
        (Real.exp s)).deriv.trans (one_div _)
    have hpum : lagPartialUm l413Inv1 (delayJet1 Real.exp 1 (s + 1)) = -(Real.exp (s + 1))⁻¹ := by
      simp only [delayJet1_def, hd1, lagPartialUm_def, l413Inv1, add_sub_cancel_right]
      rw [show s + 1 - s = 1 by ring, mul_one,
        (((hasDerivAt_const (Real.exp s) (Real.exp (s + 1))).fun_sub
          (hasDerivAt_id' (Real.exp s))).div_const (Real.exp (s + 1))).deriv, zero_sub, neg_div,
        one_div]
    have hm_eq : delayMomentumSum l413Inv1 1 Real.exp =
        fun x ↦ (Real.exp (-1) - 1) * Real.exp (-x) := funext fun x ↦ by
      simp only [delayMomentumSum_def, delayJet1_def, hd1, lagPartialV_def, lagPartialVm_def,
        l413Inv1, sub_sub_cancel, add_sub_cancel_right, mul_one, deriv_const, add_zero]
      have hd : HasDerivAt (fun z ↦ (Real.exp x - Real.exp (x - 1)) / z)
          (-((Real.exp x - Real.exp (x - 1)) / Real.exp x ^ 2)) (Real.exp x) := by
        simpa [div_eq_mul_inv] using
          (hasDerivAt_inv (hpos x)).const_mul (Real.exp x - Real.exp (x - 1))
      rw [hd.deriv, show Real.exp (x - 1) = Real.exp x * Real.exp (-1) by
        rw [sub_eq_add_neg, Real.exp_add], Real.exp_neg x]
      field_simp [hpos x]; ring
    have hm_deriv : deriv (delayMomentumSum l413Inv1 1 Real.exp) s =
        (Real.exp s)⁻¹ - (Real.exp (s + 1))⁻¹ := by
      have hd : HasDerivAt (fun x ↦ (Real.exp (-1) - 1) * Real.exp (-x))
          ((Real.exp (-1) - 1) * (Real.exp (-s) * (-1))) s := by
        simpa [Function.comp_def] using
          (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id' s).neg)).const_mul
            (Real.exp (-1) - 1)
      rw [hm_eq, hd.deriv, Real.exp_add s 1, Real.exp_neg 1, Real.exp_neg s]
      field_simp [hpos s, hpos 1]; ring
    change elsgoltsCurve l413Inv1 1 Real.exp s = 0
    rw [elsgoltsCurve_def, hpu, hpum, hm_deriv]; ring
  have hnoninv : l413X3.delayLagInvarianceExpr (l413Lag (fun p ↦ p.1))
      (delayJet1 Real.exp 1 t) ≠ 0 := by
    have hv_jet : (delayJet1 Real.exp 1 t).2.2.2.2.1 ≠ 0 := by simp [delayJet1_def, hd1, hpos]
    have ht_jet : (delayJet1 Real.exp 1 t).1 ≠ (delayJet1 Real.exp 1 t).2.1 := by
      simp only [delayJet1_def]; linarith
    rw [delayLagInvarianceExpr_l413Lag_x3 hv_jet ht_jet differentiableAt_fst]
    simp only [l413Lag, l413Inv1, delayJet1_def, hd1, sub_sub_cancel, mul_one]
    exact div_ne_zero (sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_exp.mpr (by linarith)))) (hpos t)
  have hprol0 : l413X3.prolongElsgoltsCurve (l413Lag (fun p ↦ p.1)) 1 Real.exp t = 0 := by
    have hmem : l413X3 ∈ l413LieSpan := Submodule.subset_span (by simp)
    have hu_d : Differentiable ℝ Real.exp := Real.differentiable_exp
    have hv_d : Differentiable ℝ (deriv Real.exp) := by rw [hd1]; exact Real.differentiable_exp
    rw [← elsgoltsCurve_delayLagInvarianceExpr_eq_of_eq_zero
      (isDelayUniform_of_mem_l413LieSpan 1 hmem) contDiff_fst contDiff_const
      (deriv_xi_periodic_of_mem_l413LieSpan 1 hmem) (hL_cd t) (hL_cd (t + 1)) hexp3 (hels t),
      elsgoltsCurve_eq_elsgoltsJet
        (contDiffAt_delayLagInvarianceExpr contDiff_fst contDiff_const (hL_cd t))
        (contDiffAt_delayLagInvarianceExpr contDiff_fst contDiff_const (hL_cd (t + 1)))
        (hu_d _) (hu_d _) (hu_d _) (hv_d _) (hv_d _) (hv_d _)]
    have hj := (elsgoltsJet_delayLagInvarianceExpr_l413Lag_x3 hΦ
      (t := t) (tm := t - 1) (tp := t + 1) (u_p := Real.exp (t + 1)) (u := Real.exp t)
      (um := Real.exp (t - 1)) (vp := deriv Real.exp (t + 1)) (v := deriv Real.exp t)
      (vm := deriv Real.exp (t - 1)) (ap := deriv (deriv Real.exp) (t + 1))
      (a := deriv (deriv Real.exp) t) (am := deriv (deriv Real.exp) (t - 1))
      (by rw [hd1]; exact hpos t) (by rw [hd1]; exact hpos (t + 1)) (by linarith) (by linarith)).1
    have hdjeq : delayJet1 Real.exp 1 (t + 1) =
        (t + 1, t, Real.exp (t + 1), Real.exp t, deriv Real.exp (t + 1), deriv Real.exp t) := by
      simp [delayJet1_def]
    rw [delayJet1_def, hdjeq, hj, ← hdjeq, ← delayJet1_def,
      ← elsgoltsCurve_eq_elsgoltsJet ((hL_cd t).of_le (by norm_num))
        ((hL_cd (t + 1)).of_le (by norm_num)) (hu_d _) (hu_d _) (hu_d _) (hv_d _) (hv_d _)
        (hv_d _), hels t]
  exact ⟨hexp3, by rw [hd1]; exact Real.exp_pos t, hels t, hnoninv, hprol0⟩

end Papers.arxiv_2302_05589
