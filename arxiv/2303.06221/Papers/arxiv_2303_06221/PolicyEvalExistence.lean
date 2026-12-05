module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunbochen Tang, Anuradha M. Annaswamy,
   "Indirect Adaptive Optimal Control in the Presence of Input Saturation", arXiv:2303.06221,
   https://arxiv.org/abs/2303.06221. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06221.ProblemFormulation

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Existence of Policy-Evaluation and Unconstrained Optimal LQT Solutions

Existence and symmetry of solutions to the finite-horizon backward policy-evaluation differential
equations (`exists_isPolicyEvalSol`) and the unconstrained optimal linear-quadratic tracking
Riccati/adjoint system (`exists_isUnconstrainedLQTSol`) for Section III.A of Sunbochen Tang and
Anuradha M. Annaswamy, *Indirect Adaptive Optimal Control in the Presence of Input Saturation*,
`arXiv:2303.06221`:

1. `Papers.arxiv_2303_06221.exists_isPolicyEvalSol`: global existence and symmetry of
   `(S₂, S₁, S₀)` solving `IsPolicyEvalSol` on `Set.Icc t₀ t₁` for any continuous feedback
   gains `(K₁, K₀)` and desired trajectory `x_d`, via Carathéodory linear ODE well-posedness
   and backward uniqueness.
2. `Papers.arxiv_2303_06221.exists_isUnconstrainedLQTSol`: global existence of `(S₂, S₁, S₀)`
   solving `IsUnconstrainedLQTSol` on `Set.Icc t₀ t₁` under `Q_f ≥ 0`, `Q ≥ 0`, and `R > 0`, via a
   self-contained Radon Hamiltonian flow `S₂(τ) = Y(τ) X(τ)⁻¹` on `exists_linear_ode_sol_Icc` and
   linear backward adjoint existence.

## Main declarations

- `Papers.arxiv_2303_06221.exists_isPolicyEvalSol`
- `Papers.arxiv_2303_06221.exists_isUnconstrainedLQTSol`

## Source correspondence

Anchored to `main.tex` (lines 158–185, Proposition 1 and
unconstrained LQT Riccati/adjoint well-posedness).

## Formalization notes

None (uses the corrected `B_p Λ K₀` coupling from `ProblemFormulation.lean`).
-/

public section

open Filter MeasureTheory Matrix Set
open scoped InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2303_06221

section ODEExistenceHelpers

private noncomputable def extendIcc {E : Type*} (t₀ t₁ : ℝ) (ht : t₀ ≤ t₁) (f : ℝ → E) :
    ℝ → E :=
  IccExtend ht (fun t : Icc t₀ t₁ ↦ f t)

private theorem extendIcc_of_mem {E : Type*} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (f : ℝ → E)
    {t : ℝ} (h : t ∈ Icc t₀ t₁) : extendIcc t₀ t₁ ht f t = f t :=
  IccExtend_of_mem ht _ h

private theorem continuous_extendIcc {E : Type*} [TopologicalSpace E] {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {f : ℝ → E} (hf : ContinuousOn f (Icc t₀ t₁)) : Continuous (extendIcc t₀ t₁ ht f) :=
  (continuousOn_iff_continuous_domRestrict.mp hf).Icc_extend'

private theorem exists_linear_ode_sol_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (A : ℝ → E →L[ℝ] E) (g : ℝ → E) (hA : Continuous A) (hg : Continuous g) (p₁ : E) :
    ∃ p : ℝ → E,
      ContinuousOn p (Icc (t₀ - 1) t₁) ∧
      (∀ t ∈ Icc (t₀ - 1) t₁, p t = p₁ - ∫ s in t..t₁, (A s (p s) + g s)) ∧
      (∀ τ ∈ Icc t₀ t₁, HasDerivAt p (A τ (p τ) + g τ) τ) ∧
      p t₁ = p₁ := by
  let f : ℝ → E → E := fun t x ↦ A t x + g t
  have ha1 : t₀ - 1 ≤ t₁ := by linarith
  have hb1 : t₁ ≤ t₁ + 1 := by linarith
  have hA_int1 : IntegrableOn (fun t ↦ ‖A t‖) (Icc (t₀ - 1) t₁) :=
    hA.norm.continuousOn.integrableOn_Icc
  have hg_int1 : IntegrableOn g (Icc (t₀ - 1) t₁) := hg.continuousOn.integrableOn_Icc
  have hf1 : ODE.IsCaratheodoryLipschitzOn f (t₀ - 1) t₁ (fun t ↦ ‖A t‖) :=
    ODE.isCaratheodoryLipschitzOn_linear ha1
      (hA.aestronglyMeasurable.mono_measure Measure.restrict_le_self) hA_int1 hg_int1
  have hA_int2 : IntegrableOn (fun t ↦ ‖A t‖) (Icc t₁ (t₁ + 1)) :=
    hA.norm.continuousOn.integrableOn_Icc
  have hg_int2 : IntegrableOn g (Icc t₁ (t₁ + 1)) := hg.continuousOn.integrableOn_Icc
  have hf2 : ODE.IsCaratheodoryLipschitzOn f t₁ (t₁ + 1) (fun t ↦ ‖A t‖) :=
    ODE.isCaratheodoryLipschitzOn_linear hb1
      (hA.aestronglyMeasurable.mono_measure Measure.restrict_le_self) hA_int2 hg_int2
  let pBwd : ℝ → E := hf1.backwardSol p₁
  let pFwd : ℝ → E := hf2.forwardSol p₁
  let p : ℝ → E := fun t ↦ if t ≤ t₁ then pBwd t else pFwd t
  have hp_bwd_eq : EqOn p pBwd (Icc (t₀ - 1) t₁) := fun t h ↦ ite_eq_left h.2
  have hp_fwd_eq : EqOn p pFwd (Icc t₁ (t₁ + 1)) := by
    intro t h
    rcases eq_or_lt_of_le h.1 with heq | hlt
    · rw [← heq]
      change (if t₁ ≤ t₁ then hf1.backwardSol p₁ t₁ else hf2.forwardSol p₁ t₁) =
        hf2.forwardSol p₁ t₁
      rw [ite_eq_left le_rfl, hf1.backwardSol_terminal p₁, hf2.forwardSol_initial p₁]
    · exact ite_eq_right (not_le.mpr hlt)
  have hp_cont1 : ContinuousOn p (Icc (t₀ - 1) t₁) :=
    (hf1.continuousOn_backwardSol p₁).congr hp_bwd_eq
  have hp_cont2 : ContinuousOn p (Icc t₁ (t₁ + 1)) :=
    (hf2.continuousOn_forwardSol p₁).congr hp_fwd_eq
  have hp_cont_all : ContinuousOn p (Icc (t₀ - 1) (t₁ + 1)) := by
    rw [← Icc_union_Icc_eq_Icc ha1 hb1]
    exact hp_cont1.union_of_isClosed hp_cont2 isClosed_Icc isClosed_Icc
  have hp_int_eq1 : ∀ t ∈ Icc (t₀ - 1) t₁, p t = p₁ - ∫ s in t..t₁, f s (p s) := by
    intro t h
    rw [hp_bwd_eq h]
    dsimp only [pBwd]
    rw [hf1.backwardSol_eq_sub_intervalIntegral p₁ t h]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le h.2] at hs
    rw [hp_bwd_eq ⟨h.1.trans hs.1, hs.2⟩]
  have hp_int_eq2 : ∀ t ∈ Icc t₁ (t₁ + 1), p t = p₁ + ∫ s in t₁..t, f s (p s) := by
    intro t h
    rw [hp_fwd_eq h]
    dsimp only [pFwd]
    rw [hf2.forwardSol_eq_add_intervalIntegral p₁ t h]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le h.1] at hs
    rw [hp_fwd_eq ⟨hs.1, hs.2.trans h.2⟩]
  refine ⟨p, hp_cont1, hp_int_eq1, ?_, by simp [p, pBwd]⟩
  intro τ hτ
  have hf_cont_on : ContinuousOn (fun s ↦ f s (p s)) (Icc (t₀ - 1) (t₁ + 1)) :=
    (hA.continuousOn.clm_apply hp_cont_all).add hg.continuousOn
  have hint_all : IntervalIntegrable (fun s ↦ f s (p s)) volume (t₀ - 1) (t₁ + 1) :=
    ((uIcc_of_le (ha1.trans hb1)).symm ▸ hf_cont_on).intervalIntegrable
  have huIcc_eq : uIcc (t₀ - 1) (t₁ + 1) = Icc (t₀ - 1) (t₁ + 1) := uIcc_of_le (ha1.trans hb1)
  have ht₁_mem : t₁ ∈ uIcc (t₀ - 1) (t₁ + 1) := huIcc_eq ▸ ⟨ha1, hb1⟩
  have hp_fwd_all : ∀ t ∈ Icc (t₀ - 1) (t₁ + 1),
      p t = p (t₀ - 1) + ∫ s in (t₀ - 1)..t, f s (p s) := by
    intro t h
    have h0 := hp_int_eq1 (t₀ - 1) ⟨le_rfl, ha1⟩
    rcases le_total t t₁ with ht1 | ht1
    · have ht_sub := hp_int_eq1 t ⟨h.1, ht1⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc (huIcc_eq ▸ h)))
        (hint_all.mono_set (uIcc_subset_uIcc (huIcc_eq ▸ h) ht₁_mem))
      rw [h0, ht_sub, ← hadj]
      abel
    · have ht_sub := hp_int_eq2 t ⟨ht1, h.2⟩
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc ht₁_mem))
        (hint_all.mono_set (uIcc_subset_uIcc ht₁_mem (huIcc_eq ▸ h)))
      rw [h0, ht_sub, ← hadj1]
      abel
  have hτ_int : τ ∈ Ioo (t₀ - 1) (t₁ + 1) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hF_deriv : HasDerivAt (fun t ↦ p (t₀ - 1) + ∫ s in (t₀ - 1)..t, f s (p s))
      (f τ (p τ)) τ := by
    have hcont_at : ContinuousAt (fun s ↦ f s (p s)) τ :=
      (hf_cont_on τ (Ioo_subset_Icc_self hτ_int)).continuousAt
        (mem_of_superset (Ioo_mem_nhds hτ_int.1 hτ_int.2) Ioo_subset_Icc_self)
    have hstrong : StronglyMeasurableAtFilter (fun s ↦ f s (p s)) (𝓝 τ) volume :=
      ⟨Ioo (t₀ - 1) (t₁ + 1), Ioo_mem_nhds hτ_int.1 hτ_int.2,
        (hf_cont_on.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    have hint_τ : IntervalIntegrable (fun s ↦ f s (p s)) volume (t₀ - 1) τ :=
      hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc (huIcc_eq ▸ Ioo_subset_Icc_self hτ_int))
    simpa using (intervalIntegral.integral_hasDerivAt_right hint_τ hstrong hcont_at).const_add
      (p (t₀ - 1))
  refine hF_deriv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hτ_int.1 hτ_int.2] with t ht_mem
  exact hp_fwd_all t (Ioo_subset_Icc_self ht_mem)

private theorem eqOn_linear_backward_ode_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (A : ℝ → E →L[ℝ] E) (g : ℝ → E) (hA : Continuous A) (hg : Continuous g) (p₁ : E)
    {p q : ℝ → E} (hp : ContinuousOn p (Icc (t₀ - 1) t₁))
    (hq : ContinuousOn q (Icc (t₀ - 1) t₁))
    (hp_sol : ∀ t ∈ Icc (t₀ - 1) t₁, p t = p₁ - ∫ s in t..t₁, (A s (p s) + g s))
    (hq_sol : ∀ t ∈ Icc (t₀ - 1) t₁, q t = p₁ - ∫ s in t..t₁, (A s (q s) + g s)) :
    EqOn p q (Icc t₀ t₁) := by
  have ha1 : t₀ - 1 ≤ t₁ := by linarith
  have hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ A t x + g t) (t₀ - 1) t₁ (fun t ↦ ‖A t‖) :=
    ODE.isCaratheodoryLipschitzOn_linear ha1
      (hA.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      hA.norm.continuousOn.integrableOn_Icc hg.continuousOn.integrableOn_Icc
  have hp_eq := hf.eqOn_backwardSol_of_eq_sub_intervalIntegral hp hp_sol
  have hq_eq := hf.eqOn_backwardSol_of_eq_sub_intervalIntegral hq hq_sol
  intro t h
  have ht' : t ∈ Icc (t₀ - 1) t₁ := ⟨by linarith [h.1], h.2⟩
  exact (hp_eq ht').trans (hq_eq ht').symm

private theorem exists_scalar_backward_integral {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc t₀ t₁)) (s₁ : ℝ) :
    ∃ S₀ : ℝ → ℝ,
      (∀ τ ∈ Icc t₀ t₁, HasDerivAt S₀ (g τ) τ) ∧ S₀ t₁ = s₁ := by
  let gExt := extendIcc t₀ t₁ ht g
  have hgExt : Continuous gExt := continuous_extendIcc ht hg
  let S₀ : ℝ → ℝ := fun τ ↦ s₁ - ∫ s in τ..t₁, gExt s
  refine ⟨S₀, fun τ hτ ↦ ?_, by simp [S₀]⟩
  have hS₀_eq : ∀ t ∈ Icc (t₀ - 1) (t₁ + 1),
      S₀ t = S₀ (t₀ - 1) + ∫ s in (t₀ - 1)..t, gExt s := by
    intro t _
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hgExt.intervalIntegrable (μ := volume) (t₀ - 1) t)
      (hgExt.intervalIntegrable (μ := volume) t t₁)
    dsimp [S₀]
    rw [← hadj]
    abel
  have hτ_int : τ ∈ Ioo (t₀ - 1) (t₁ + 1) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hF_deriv : HasDerivAt (fun t ↦ S₀ (t₀ - 1) + ∫ s in (t₀ - 1)..t, gExt s) (gExt τ) τ := by
    simpa using (intervalIntegral.integral_hasDerivAt_right
      (hgExt.intervalIntegrable (μ := volume) (t₀ - 1) τ)
      (hgExt.stronglyMeasurableAtFilter volume (𝓝 τ)) hgExt.continuousAt).const_add
      (S₀ (t₀ - 1))
  rw [show gExt τ = g τ from extendIcc_of_mem ht g hτ] at hF_deriv
  refine hF_deriv.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hτ_int.1 hτ_int.2] with t ht_mem
  exact hS₀_eq t (Ioo_subset_Icc_self ht_mem)

end ODEExistenceHelpers

private noncomputable def matToEuclid {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin m × Fin n) :=
  WithLp.toLp 2 (fun p : Fin m × Fin n ↦ M p.1 p.2)

private noncomputable def euclidToMat {m n : ℕ} (v : EuclideanSpace ℝ (Fin m × Fin n)) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ v (i, j)

@[simp]
private theorem matToEuclid_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m × Fin n) : matToEuclid M p = M p.1 p.2 := rfl

@[simp]
private theorem euclidToMat_apply {m n : ℕ} (v : EuclideanSpace ℝ (Fin m × Fin n))
    (i : Fin m) (j : Fin n) : euclidToMat v i j = v (i, j) := rfl

private theorem continuous_matToEuclid {m n : ℕ} :
    Continuous (matToEuclid (m := m) (n := n)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin m × Fin n ↦ ℝ)).comp
    (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1))

private noncomputable def lyapEuclidMap {n_x : ℕ} (A : Matrix (Fin n_x) (Fin n_x) ℝ) :
    EuclideanSpace ℝ (Fin n_x × Fin n_x) →ₗ[ℝ] EuclideanSpace ℝ (Fin n_x × Fin n_x) :=
  { toFun := fun v ↦ matToEuclid (-(euclidToMat v * A + Aᵀ * euclidToMat v))
    map_add' := fun v₁ v₂ ↦ by
      change matToEuclid (-((euclidToMat v₁ + euclidToMat v₂) * A +
        Aᵀ * (euclidToMat v₁ + euclidToMat v₂))) =
        matToEuclid (-(euclidToMat v₁ * A + Aᵀ * euclidToMat v₁)) +
        matToEuclid (-(euclidToMat v₂ * A + Aᵀ * euclidToMat v₂))
      rw [Matrix.add_mul, Matrix.mul_add]
      ext ⟨i, j⟩
      simp only [PiLp.add_apply, matToEuclid_apply, Matrix.neg_apply, Matrix.add_apply]
      ring
    map_smul' := fun c v ↦ by
      change matToEuclid (-((c • euclidToMat v) * A + Aᵀ * (c • euclidToMat v))) =
        c • matToEuclid (-(euclidToMat v * A + Aᵀ * euclidToMat v))
      rw [Matrix.smul_mul, Matrix.mul_smul]
      ext ⟨i, j⟩
      simp only [PiLp.smul_apply, matToEuclid_apply, Matrix.neg_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring }

private noncomputable def lyapEuclidCLM {n_x : ℕ} (Acl : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ) :
    ℝ → (EuclideanSpace ℝ (Fin n_x × Fin n_x) →L[ℝ] EuclideanSpace ℝ (Fin n_x × Fin n_x)) :=
  fun t ↦ (lyapEuclidMap (Acl t)).toContinuousLinearMap

private theorem continuous_lyapEuclidCLM {n_x : ℕ} {Acl : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ}
    (hAcl : Continuous Acl) : Continuous (lyapEuclidCLM Acl) := by
  let L : Matrix (Fin n_x) (Fin n_x) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin n_x × Fin n_x) →L[ℝ] EuclideanSpace ℝ (Fin n_x × Fin n_x)) :=
    { toFun := fun A ↦ (lyapEuclidMap A).toContinuousLinearMap
      map_add' := fun A₁ A₂ ↦ by
        ext v ⟨i, j⟩
        change matToEuclid (-(euclidToMat v * (A₁ + A₂) + (A₁ + A₂)ᵀ * euclidToMat v)) (i, j) =
          (matToEuclid (-(euclidToMat v * A₁ + A₁ᵀ * euclidToMat v)) +
            matToEuclid (-(euclidToMat v * A₂ + A₂ᵀ * euclidToMat v))) (i, j)
        rw [Matrix.mul_add, Matrix.transpose_add, Matrix.add_mul]
        simp only [PiLp.add_apply, matToEuclid_apply, Matrix.neg_apply, Matrix.add_apply]
        ring
      map_smul' := fun c A ↦ by
        ext v ⟨i, j⟩
        change matToEuclid (-(euclidToMat v * (c • A) + (c • A)ᵀ * euclidToMat v)) (i, j) =
          (c • matToEuclid (-(euclidToMat v * A + Aᵀ * euclidToMat v))) (i, j)
        rw [Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul]
        simp only [PiLp.smul_apply, matToEuclid_apply, Matrix.neg_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul]
        ring }
  exact L.continuous_of_finiteDimensional.comp hAcl

private theorem exists_matrix_lyap_ode_sol_Icc {n_x : ℕ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (Acl g₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ)
    (hAcl : Continuous Acl) (hg₂ : Continuous g₂)
    (hg₂_symm : ∀ s, (g₂ s).IsSymm) (Q_f : Matrix (Fin n_x) (Fin n_x) ℝ) (hQf : Q_f.IsSymm) :
    ∃ S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ,
      ContinuousOn S₂ (Icc (t₀ - 1) t₁) ∧
      (∀ τ ∈ Icc t₀ t₁, (S₂ τ).IsSymm) ∧
      (∀ τ ∈ Icc t₀ t₁, HasDerivAt S₂ (-(S₂ τ * Acl τ + (Acl τ)ᵀ * S₂ τ) + g₂ τ) τ) ∧
      S₂ t₁ = Q_f := by
  let g₂E : ℝ → EuclideanSpace ℝ (Fin n_x × Fin n_x) := fun t ↦ matToEuclid (g₂ t)
  have hg₂E : Continuous g₂E := continuous_matToEuclid.comp hg₂
  obtain ⟨p, hp_cont, hp_int, hp_deriv, hp_term⟩ :=
    exists_linear_ode_sol_Icc ht (lyapEuclidCLM Acl) g₂E (continuous_lyapEuclidCLM hAcl) hg₂E
      (matToEuclid Q_f)
  let Tmap : EuclideanSpace ℝ (Fin n_x × Fin n_x) →L[ℝ] EuclideanSpace ℝ (Fin n_x × Fin n_x) :=
    ({ toFun := fun v ↦ WithLp.toLp 2 (fun ij : Fin n_x × Fin n_x ↦ v (ij.2, ij.1))
       map_add' := fun u v ↦ by ext ⟨i, j⟩; rfl
       map_smul' := fun c v ↦ by ext ⟨i, j⟩; rfl } :
      EuclideanSpace ℝ (Fin n_x × Fin n_x) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n_x × Fin n_x)).toContinuousLinearMap
  have hp_symm : ∀ τ ∈ Icc t₀ t₁, Tmap (p τ) = p τ := by
    have hT_cont : ContinuousOn (fun t ↦ Tmap (p t)) (Icc (t₀ - 1) t₁) :=
      Tmap.continuous.comp_continuousOn hp_cont
    have hT_sol : ∀ t ∈ Icc (t₀ - 1) t₁,
        Tmap (p t) = matToEuclid Q_f - ∫ s in t..t₁, (lyapEuclidCLM Acl s (Tmap (p s)) +
          g₂E s) := by
      intro t h
      have horig := congrArg Tmap (hp_int t h)
      have hint_s : IntervalIntegrable (fun s ↦ lyapEuclidCLM Acl s (p s) + g₂E s) volume t t₁ := by
        have hsub : uIcc t t₁ ⊆ Icc (t₀ - 1) t₁ := by
          rw [uIcc_of_le h.2]
          exact Icc_subset_Icc_left h.1
        have hcont_on :
            ContinuousOn (fun s ↦ lyapEuclidCLM Acl s (p s) + g₂E s) (uIcc t t₁) :=
          (((continuous_lyapEuclidCLM hAcl).continuousOn.clm_apply hp_cont).add
            hg₂E.continuousOn).mono hsub
        exact hcont_on.intervalIntegrable
      have hcomm : Tmap (∫ s in t..t₁, (lyapEuclidCLM Acl s (p s) + g₂E s)) =
          ∫ s in t..t₁, (lyapEuclidCLM Acl s (Tmap (p s)) + g₂E s) := by
        rw [← Tmap.intervalIntegral_comp_comm hint_s]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        change matToEuclid
            (-(euclidToMat (p s) * Acl s + (Acl s)ᵀ * euclidToMat (p s))ᵀ + (g₂ s)ᵀ) =
          matToEuclid
            (-((euclidToMat (p s))ᵀ * Acl s + (Acl s)ᵀ * (euclidToMat (p s))ᵀ) + g₂ s)
        rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, (hg₂_symm s).eq]
        ext ⟨i, j⟩
        simp only [matToEuclid_apply, Matrix.add_apply, Matrix.neg_apply]
        ring
      have hQfT : Tmap (matToEuclid Q_f) = matToEuclid Q_f := by
        ext ⟨i, j⟩
        exact congrFun (congrFun hQf.eq i) j
      rw [map_sub, hQfT, hcomm] at horig
      exact horig
    exact fun τ hτ ↦ eqOn_linear_backward_ode_Icc ht (lyapEuclidCLM Acl) g₂E
      (continuous_lyapEuclidCLM hAcl) hg₂E (matToEuclid Q_f) hT_cont hp_cont hT_sol hp_int hτ
  let S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ := fun t ↦ euclidToMat (p t)
  refine ⟨S₂, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (EuclideanSpace.proj (i, j)).continuous.comp_continuousOn hp_cont
  · intro τ hτ
    ext i j
    have hT := congrArg (fun v : EuclideanSpace ℝ (Fin n_x × Fin n_x) ↦ v (i, j)) (hp_symm τ hτ)
    simpa [S₂, euclidToMat, Tmap] using hT
  · intro τ hτ
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    have hd := (EuclideanSpace.proj (i, j)).hasFDerivAt.comp_hasDerivAt τ (hp_deriv τ hτ)
    refine hd.congr_deriv ?_
    simp [S₂, lyapEuclidCLM, lyapEuclidMap, matToEuclid_apply, g₂E]
  · ext i j
    have ht1 := congrArg (fun v : EuclideanSpace ℝ (Fin n_x × Fin n_x) ↦ v (i, j)) hp_term
    simpa [S₂, euclidToMat, matToEuclid] using ht1

private noncomputable def closedLoopTransCLM {n_x : ℕ}
    (Acl : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ) :
    ℝ → (EuclideanSpace ℝ (Fin n_x) →L[ℝ] EuclideanSpace ℝ (Fin n_x)) :=
  fun t ↦ -(matCLM (Acl t)ᵀ)

private theorem continuous_closedLoopTransCLM {n_x : ℕ}
    {Acl : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ} (hAcl : Continuous Acl) :
    Continuous (closedLoopTransCLM Acl) :=
  (continuous_matCLM.comp hAcl.matrix_transpose).neg

/-- Global existence and symmetry of solutions `(S₂, S₁, S₀)` to the finite-horizon backward
policy-evaluation differential equations `IsPolicyEvalSol` on `Set.Icc t₀ t₁` for any continuous
feedback gains `(K₁, K₀)` and desired reference `x_d`. -/
theorem exists_isPolicyEvalSol {n_x n_u : ℕ}
    {Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A_p : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {x_d : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {K₁ : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ} {K₀ : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hQf : Q_f.IsSymm) (hQ : Q.IsSymm) (hR : R.IsSymm)
    (hx_d : ContinuousOn x_d (Icc t₀ t₁)) (hK₁ : ContinuousOn K₁ (Icc t₀ t₁))
    (hK₀ : ContinuousOn K₀ (Icc t₀ t₁)) :
    ∃ S₂ S₁ S₀,
      (∀ τ ∈ Icc t₀ t₁, (S₂ τ).IsSymm) ∧
      IsPolicyEvalSol Q_f Q R A_p B_p lam x_d t₀ t₁ K₁ K₀ S₂ S₁ S₀ := by
  let x_dE := extendIcc t₀ t₁ ht x_d
  let K₁E := extendIcc t₀ t₁ ht K₁
  let K₀E := extendIcc t₀ t₁ ht K₀
  have hx_dE : Continuous x_dE := continuous_extendIcc ht hx_d
  have hK₁E : Continuous K₁E := continuous_extendIcc ht hK₁
  have hK₀E : Continuous K₀E := continuous_extendIcc ht hK₀
  let B_eff := effInputMatrix B_p lam
  let AclE : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ := fun t ↦ A_p + B_eff * K₁E t
  have hAclE : Continuous AclE := continuous_const.add (continuous_const.matrix_mul hK₁E)
  let g₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ := fun t ↦ -Q - (K₁E t)ᵀ * R * K₁E t
  have hg₂ : Continuous g₂ :=
    continuous_const.sub ((hK₁E.matrix_transpose.matrix_mul continuous_const).matrix_mul hK₁E)
  have hg₂_symm : ∀ s, (g₂ s).IsSymm := fun s ↦ by
    rw [Matrix.IsSymm]
    simp only [g₂, Matrix.transpose_sub, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.transpose_transpose, hQ.eq, hR.eq, Matrix.mul_assoc]
  obtain ⟨S₂, hS₂_cont, hS₂_symm, hS₂_deriv, hS₂_term⟩ :=
    exists_matrix_lyap_ode_sol_Icc ht AclE g₂ hAclE hg₂ hg₂_symm Q_f hQf
  let S₂E := extendIcc t₀ t₁ ht S₂
  have hS₂E : Continuous S₂E :=
    continuous_extendIcc ht (hS₂_cont.mono (Icc_subset_Icc_left (by linarith)))
  let g₁ : ℝ → EuclideanSpace ℝ (Fin n_x) := fun t ↦
    Q.toEuclideanLin (x_dE t) -
      ((S₂E t * B_eff).toEuclideanLin (K₀E t) + ((K₁E t)ᵀ * R).toEuclideanLin (K₀E t))
  have hg₁ : Continuous g₁ := by
    have h1 : Continuous (fun t ↦ Q.toEuclideanLin (x_dE t)) :=
      (continuous_matCLM.comp continuous_const).clm_apply hx_dE
    have h2 : Continuous (fun t ↦ (S₂E t * B_eff).toEuclideanLin (K₀E t)) :=
      (continuous_matCLM.comp (hS₂E.matrix_mul continuous_const)).clm_apply hK₀E
    have h3 : Continuous (fun t ↦ ((K₁E t)ᵀ * R).toEuclideanLin (K₀E t)) :=
      (continuous_matCLM.comp (hK₁E.matrix_transpose.matrix_mul continuous_const)).clm_apply hK₀E
    exact h1.sub (h2.add h3)
  obtain ⟨S₁, hS₁_cont, _, hS₁_deriv, hS₁_term⟩ :=
    exists_linear_ode_sol_Icc ht (closedLoopTransCLM AclE) g₁
      (continuous_closedLoopTransCLM hAclE) hg₁ (-(Q_f.toEuclideanLin (x_d t₁)))
  have hS₀_cont : ContinuousOn (policyEvalS0RHS Q R B_p lam x_d K₀ S₁) (Icc t₀ t₁) := by
    have h1 : ContinuousOn (fun τ ↦ -Optimization.weightedNormSq Q (x_d τ)) (Icc t₀ t₁) :=
      (hx_d.inner ((continuous_matCLM.comp continuous_const).continuousOn.clm_apply hx_d)).neg
    have hS₁_on : ContinuousOn S₁ (Icc t₀ t₁) :=
      hS₁_cont.mono (Icc_subset_Icc_left (by linarith))
    have h2 : ContinuousOn
        (fun τ ↦ 2 * ⟪S₁ τ, (effInputMatrix B_p lam).toEuclideanLin (K₀ τ)⟫_ℝ) (Icc t₀ t₁) :=
      continuousOn_const.mul
        (hS₁_on.inner ((continuous_matCLM.comp continuous_const).continuousOn.clm_apply hK₀))
    have h3 : ContinuousOn (fun τ ↦ Optimization.weightedNormSq R (K₀ τ)) (Icc t₀ t₁) :=
      hK₀.inner ((continuous_matCLM.comp continuous_const).continuousOn.clm_apply hK₀)
    exact fun τ hτ ↦ (((h1 τ hτ).sub (h2 τ hτ)).sub (h3 τ hτ))
  obtain ⟨S₀, hS₀_deriv, hS₀_term⟩ :=
    exists_scalar_backward_integral ht hS₀_cont (Optimization.weightedNormSq Q_f (x_d t₁))
  refine ⟨S₂, S₁, S₀, hS₂_symm, hS₂_symm, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_, hS₀_deriv, hS₂_term,
    hS₁_term, hS₀_term⟩
  · have hderiv_eq : policyEvalS2RHS Q R A_p B_p lam K₁ S₂ τ =
        -(S₂ τ * AclE τ + (AclE τ)ᵀ * S₂ τ) + g₂ τ := by
      rw [policyEvalS2RHS_def, closedLoopMatrix_def]
      simp only [AclE, B_eff, g₂, K₁E, extendIcc_of_mem ht K₁ hτ, (hS₂_symm τ hτ).eq,
        neg_add, sub_eq_add_neg]
      abel
    rw [hderiv_eq]
    exact hS₂_deriv τ hτ
  · refine (hS₁_deriv τ hτ).congr_deriv ?_
    rw [policyEvalS1RHS_def, closedLoopMatrix_def]
    simp only [closedLoopTransCLM, neg_apply, matCLM_apply, AclE, B_eff, g₁, x_dE, K₁E, K₀E, S₂E,
      extendIcc_of_mem ht x_d hτ, extendIcc_of_mem ht K₁ hτ, extendIcc_of_mem ht K₀ hτ,
      extendIcc_of_mem ht S₂ hτ]
    abel

section RadonHamiltonianHelpers

private theorem hasDerivAt_matrix_congr_deriv {m n : ℕ} {f : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {d₁ d₂ : Matrix (Fin m) (Fin n) ℝ} {τ : ℝ} (h : HasDerivAt f d₁ τ) (heq : d₁ = d₂) :
    HasDerivAt f d₂ τ :=
  heq ▸ h

private theorem hasDerivAt_matrix_sub {m n : ℕ}
    {A B : ℝ → Matrix (Fin m) (Fin n) ℝ} {dA dB : Matrix (Fin m) (Fin n) ℝ} {τ : ℝ}
    (hA : HasDerivAt A dA τ) (hB : HasDerivAt B dB τ) :
    HasDerivAt (fun s ↦ A s - B s) (dA - dB) τ :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j).sub
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hB i) j)

private theorem hasDerivAt_matrix_mul {l m n : ℕ}
    {A : ℝ → Matrix (Fin l) (Fin m) ℝ} {dA : Matrix (Fin l) (Fin m) ℝ}
    {B : ℝ → Matrix (Fin m) (Fin n) ℝ} {dB : Matrix (Fin m) (Fin n) ℝ} {τ : ℝ}
    (hA : HasDerivAt A dA τ) (hB : HasDerivAt B dB τ) :
    HasDerivAt (fun s ↦ A s * B s) (dA * B τ + A τ * dB) τ := by
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  have hsum : HasDerivAt (fun s ↦ ∑ k : Fin m, A s i k * B s k j)
      (∑ k : Fin m, (dA i k * B τ k j + A τ i k * dB k j)) τ :=
    HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) k).mul
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hB k) j)
  refine hsum.congr_deriv ?_
  simp only [Finset.sum_add_distrib, Matrix.add_apply, Matrix.mul_apply]

private theorem hasDerivAt_matrix_transpose {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} {dA : Matrix (Fin m) (Fin n) ℝ} {τ : ℝ}
    (hA : HasDerivAt A dA τ) : HasDerivAt (fun s ↦ (A s)ᵀ) dAᵀ τ :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hA j) i

private theorem hasDerivAt_matrix_mulVec_const {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} {dA : Matrix (Fin m) (Fin n) ℝ}
    (v : Fin n → ℝ) {τ : ℝ} (hA : HasDerivAt A dA τ) :
    HasDerivAt (fun s ↦ A s *ᵥ v) (dA *ᵥ v) τ := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  have hsum : HasDerivAt (fun s ↦ ∑ j : Fin n, A s i j * v j)
      (∑ j : Fin n, dA i j * v j) τ :=
    HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j).mul_const (v j)
  exact hsum.congr_deriv rfl

private theorem hasDerivAt_dotProduct {n : ℕ}
    {x y : ℝ → Fin n → ℝ} {dx dy : Fin n → ℝ} {τ : ℝ}
    (hx : HasDerivAt x dx τ) (hy : HasDerivAt y dy τ) :
    HasDerivAt (fun s ↦ x s ⬝ᵥ y s) (dx ⬝ᵥ y τ + x τ ⬝ᵥ dy) τ := by
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin n, x s i * y s i)
      (∑ i : Fin n, (dx i * y τ i + x τ i * dy i)) τ :=
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hx i).mul (hasDerivAt_pi.mp hy i)
  refine hsum.congr_deriv ?_
  simp only [Finset.sum_add_distrib, dotProduct]

private theorem continuousOn_mulVec_const {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {x : ℝ → Fin n → ℝ} {s : Set ℝ} (hx : ContinuousOn x s) :
    ContinuousOn (fun t ↦ M *ᵥ x t) s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
    (continuousOn_const (c := M i j)).mul ((continuousOn_pi.mp hx) j)

private theorem hasDerivAt_matrix_nonsing_inv {n : ℕ}
    {X : ℝ → Matrix (Fin n) (Fin n) ℝ} {dX : Matrix (Fin n) (Fin n) ℝ} {τ : ℝ}
    (hX : HasDerivAt X dX τ) (hunit : IsUnit (X τ).det) :
    HasDerivAt (fun s ↦ (X s)⁻¹) (-(X τ)⁻¹ * dX * (X τ)⁻¹) τ := by
  have hX_cont : ContinuousAt X τ := continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hX i) j).continuousAt
  have hdet_cont : ContinuousAt (fun s ↦ (X s).det) τ :=
    continuous_id.matrix_det.continuousAt.comp hX_cont
  have hunit_ev : ∀ᶠ s in 𝓝 τ, IsUnit (X s).det :=
    (hdet_cont.eventually_ne hunit.ne_zero).mono fun _ hs ↦ IsUnit.mk0 _ hs
  have heq_inv : (fun s ↦ (X s)⁻¹) =ᶠ[𝓝 τ] fun s ↦ ((X s).det)⁻¹ • (X s).adjugate :=
    hunit_ev.mono fun s hs ↦ by
      simp only [Matrix.nonsing_inv_apply _ hs, Units.val_inv_eq_inv_val, IsUnit.unit_spec]
  have hinv_cont : ContinuousAt (fun s ↦ (X s)⁻¹) τ :=
    ((hdet_cont.inv₀ hunit.ne_zero).smul
      (continuous_id.matrix_adjugate.continuousAt.comp hX_cont)).congr heq_inv.symm
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim0 : Tendsto
      (fun s ↦ (((X s)⁻¹ * (Matrix.of fun a b ↦ slope (fun r ↦ X r a b) τ s) * (X τ)⁻¹)) i j)
      (𝓝[≠] τ) (𝓝 (((X τ)⁻¹ * dX * (X τ)⁻¹) i j)) := by
    simp only [Matrix.mul_apply, Matrix.of_apply]
    refine tendsto_finsetSum Finset.univ fun k _ ↦
      (tendsto_finsetSum Finset.univ fun a _ ↦
        (((continuousAt_pi.mp (continuousAt_pi.mp hinv_cont i) a).tendsto).mono_left
          nhdsWithin_le_nhds).mul
          (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_pi.mp (hasDerivAt_pi.mp hX a) k))).mul_const
        ((X τ)⁻¹ k j)
  refine (by simpa only [Matrix.neg_mul, Matrix.neg_apply] using hlim0.neg :
    Tendsto (fun s ↦ (-((X s)⁻¹ * (Matrix.of fun a b ↦ slope (fun r ↦ X r a b) τ s) *
      (X τ)⁻¹)) i j) (𝓝[≠] τ) (𝓝 ((-(X τ)⁻¹ * dX * (X τ)⁻¹) i j))).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hunit_ev] with s hs
  have heq_mat : (X s)⁻¹ - (X τ)⁻¹ = -((X s)⁻¹ * (X s - X τ) * (X τ)⁻¹) := by
    rw [Matrix.inv_sub_inv (iff_of_true ((Matrix.isUnit_iff_isUnit_det _).mpr hs)
      ((Matrix.isUnit_iff_isUnit_det _).mpr hunit))]
    simp only [Matrix.neg_mul, Matrix.mul_neg, sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul]
    abel
  have hslope_mat : (s - τ)⁻¹ • (X s - X τ) =
      Matrix.of fun a b ↦ slope (fun r ↦ X r a b) τ s := by
    ext a b; simp [slope_def_field, smul_eq_mul, div_eq_inv_mul]
  calc (-((X s)⁻¹ * (Matrix.of fun a b ↦ slope (fun r ↦ X r a b) τ s) * (X τ)⁻¹)) i j
      = ((s - τ)⁻¹ • ((X s)⁻¹ - (X τ)⁻¹)) i j := by
        rw [← hslope_mat, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg, ← heq_mat]
    _ = slope (fun r ↦ (X r)⁻¹ i j) τ s := by
        simp [slope_def_field, smul_eq_mul, div_eq_inv_mul]

private theorem eqOn_zero_of_continuousOn_nonneg_integral_le_zero
    {g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hg_cont : ContinuousOn g (Icc a b))
    (hg_nn : ∀ s ∈ Icc a b, 0 ≤ g s) (hg_int : ∫ s in a..b, g s ≤ 0) :
    ∀ s ∈ Icc a b, g s = 0 := by
  intro s₀ hs₀; by_contra hne
  have hpos : 0 < g s₀ := lt_of_le_of_ne (hg_nn s₀ hs₀) (Ne.symm hne)
  obtain ⟨δ, _, hδ⟩ := Metric.continuousOn_iff.mp hg_cont s₀ hs₀ (g s₀ / 2) (half_pos hpos)
  let a' := max a (s₀ - δ / 2); let b' := min b (s₀ + δ / 2)
  have ha_le : a ≤ a' := le_max_left _ _
  have hb_le : b' ≤ b := min_le_left _ _
  have ha'_lt : a' < b' :=
    lt_min (max_lt hab (by linarith [hs₀.2])) (max_lt (by linarith [hs₀.1]) (by linarith))
  have hsub_mid : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha_le hb_le
  have hIntOf : ∀ {u v : ℝ}, u ≤ v → Icc u v ⊆ Icc a b → IntervalIntegrable g volume u v :=
    fun huv hsub ↦ ((uIcc_of_le huv).symm ▸ (hg_cont.mono hsub)).intervalIntegrable
  have hsplit : ∫ s in a..b, g s =
      (∫ s in a..a', g s) + (∫ s in a'..b', g s) + ∫ s in b'..b, g s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hIntOf ha_le (Icc_subset_Icc_right (ha'_lt.le.trans hb_le)))
        (hIntOf (ha'_lt.le.trans hb_le) (Icc_subset_Icc_left ha_le)),
      ← intervalIntegral.integral_add_adjacent_intervals (hIntOf ha'_lt.le hsub_mid)
        (hIntOf hb_le (Icc_subset_Icc_left (ha_le.trans ha'_lt.le)))]
    ring
  have hnn1 : 0 ≤ ∫ s in a..a', g s :=
    intervalIntegral.integral_nonneg ha_le fun s hs ↦ hg_nn s ⟨hs.1,
      hs.2.trans (ha'_lt.le.trans hb_le)⟩
  have hnn3 : 0 ≤ ∫ s in b'..b, g s :=
    intervalIntegral.integral_nonneg hb_le fun s hs ↦ hg_nn s ⟨(ha_le.trans ha'_lt.le).trans hs.1,
      hs.2⟩
  have hmid_lb : ∀ s ∈ Icc a' b', g s₀ / 2 ≤ g s := fun s hs ↦ by
    have hdg := hδ s (hsub_mid hs) (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [(le_max_right a (s₀ - δ / 2)).trans hs.1,
        hs.2.trans (min_le_right b (s₀ + δ / 2))])
    rw [Real.dist_eq, abs_lt] at hdg; linarith
  have hmid_int : (b' - a') * (g s₀ / 2) ≤ ∫ s in a'..b', g s := by
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc] using
      intervalIntegral.integral_mono_on ha'_lt.le intervalIntegrable_const
        (hIntOf ha'_lt.le hsub_mid) hmid_lb
  have hpos_int : 0 < (b' - a') * (g s₀ / 2) := mul_pos (sub_pos.mpr ha'_lt) (half_pos hpos)
  linarith

private noncomputable def hamiltonianCLM {n_x : ℕ}
    (A_p W Q : Matrix (Fin n_x) (Fin n_x) ℝ) :
    ((Fin n_x → Fin n_x → ℝ) × (Fin n_x → Fin n_x → ℝ)) →L[ℝ]
      ((Fin n_x → Fin n_x → ℝ) × (Fin n_x → Fin n_x → ℝ)) :=
  ({ toFun := fun p ↦
      (fun i j ↦ (A_p * Matrix.of p.1 - W * Matrix.of p.2) i j,
       fun i j ↦ (-Q * Matrix.of p.1 - A_pᵀ * Matrix.of p.2) i j)
     map_add' := fun p₁ p₂ ↦ by
       ext i j <;>
         simp only [Prod.fst_add, Prod.snd_add, Matrix.sub_apply, Matrix.mul_apply,
           Matrix.of_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib] <;>
         ring
     map_smul' := fun c p ↦ Prod.ext
       (by
         ext i j; change (A_p * (c • Matrix.of p.1) - W * (c • Matrix.of p.2)) i j = _
         rw [Matrix.mul_smul, Matrix.mul_smul, ← smul_sub]; rfl)
       (by
         ext i j; change (-Q * (c • Matrix.of p.1) - A_pᵀ * (c • Matrix.of p.2)) i j = _
         rw [Matrix.mul_smul, Matrix.mul_smul, ← smul_sub]; rfl) } :
    ((Fin n_x → Fin n_x → ℝ) × (Fin n_x → Fin n_x → ℝ)) →ₗ[ℝ]
      ((Fin n_x → Fin n_x → ℝ) × (Fin n_x → Fin n_x → ℝ))).toContinuousLinearMap

private theorem hamiltonian_flow_symm_and_inv {n_x n_u : ℕ} {t₀ t₁ : ℝ}
    {Q_f Q A_p : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {B_eff : Matrix (Fin n_x) (Fin n_u) ℝ}
    (hQf : Q_f.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef)
    {X Y : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ}
    (hX_deriv : ∀ τ ∈ Icc t₀ t₁,
      HasDerivAt X (A_p * X τ - (B_eff * R⁻¹ * B_effᵀ) * Y τ) τ)
    (hY_deriv : ∀ τ ∈ Icc t₀ t₁, HasDerivAt Y (-Q * X τ - A_pᵀ * Y τ) τ)
    (hX_term : X t₁ = 1) (hY_term : Y t₁ = Q_f) :
    (∀ τ ∈ Icc t₀ t₁, (X τ)ᵀ * Y τ = (Y τ)ᵀ * X τ) ∧
      (∀ τ ∈ Icc t₀ t₁, IsUnit (X τ).det) := by
  let W : Matrix (Fin n_x) (Fin n_x) ℝ := B_eff * R⁻¹ * B_effᵀ
  have hQf_sym : Q_fᵀ = Q_f := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hQf.isHermitian.eq
  have hQ_sym : Qᵀ = Q := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq
  have hRinv_pd : R⁻¹.PosDef := hR.inv
  have hRinv_sym : R⁻¹ᵀ = R⁻¹ := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hRinv_pd.isHermitian.eq
  have hW_sym : Wᵀ = W := by
    simp only [W, Matrix.transpose_mul, Matrix.transpose_transpose, hRinv_sym, Matrix.mul_assoc]
  have hXY_symm : ∀ τ ∈ Icc t₀ t₁, (X τ)ᵀ * Y τ = (Y τ)ᵀ * X τ := fun τ hτ ↦ by
    let Z : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ := fun s ↦ (X s)ᵀ * Y s - (Y s)ᵀ * X s
    have hZ_deriv : ∀ s ∈ uIcc τ t₁, HasDerivAt Z 0 s := fun s hs ↦ by
      rw [uIcc_of_le hτ.2] at hs
      have hs_all : s ∈ Icc t₀ t₁ := ⟨hτ.1.trans hs.1, hs.2⟩
      have h1 : HasDerivAt (fun r ↦ (X r)ᵀ * Y r)
          (-(X s)ᵀ * Q * X s - (Y s)ᵀ * W * Y s) s := by
        refine hasDerivAt_matrix_congr_deriv (hasDerivAt_matrix_mul
          (hasDerivAt_matrix_transpose (hX_deriv s hs_all)) (hY_deriv s hs_all)) ?_
        simp only [W, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
          hRinv_sym, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg, Matrix.neg_mul,
          Matrix.mul_assoc]
        abel
      have h2 : HasDerivAt (fun r ↦ (Y r)ᵀ * X r)
          (-(X s)ᵀ * Q * X s - (Y s)ᵀ * W * Y s) s := by
        have ht1 := hasDerivAt_matrix_transpose h1
        have hsym_d : (-(X s)ᵀ * Q * X s - (Y s)ᵀ * W * Y s)ᵀ =
            -(X s)ᵀ * Q * X s - (Y s)ᵀ * W * Y s := by
          simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_neg,
            Matrix.transpose_transpose, hQ_sym, hW_sym, Matrix.neg_mul, Matrix.mul_assoc]
        have heq_f : (fun r ↦ ((X r)ᵀ * Y r)ᵀ) = fun r ↦ (Y r)ᵀ * X r :=
          funext fun r ↦ by simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
        exact hasDerivAt_matrix_congr_deriv (heq_f ▸ ht1) hsym_d
      exact hasDerivAt_matrix_congr_deriv (hasDerivAt_matrix_sub h1 h2) (sub_self _)
    have hZ_term : Z t₁ = 0 := by simp [Z, hX_term, hY_term, hQf_sym]
    have hZ_zero : Z τ = 0 := by
      ext i j
      have hentry : ∀ s ∈ uIcc τ t₁, HasDerivAt (fun r ↦ Z r i j) (0 : ℝ) s :=
        fun s hs ↦ (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hZ_deriv s hs) i) j).congr_deriv rfl
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hentry intervalIntegrable_const
      rw [intervalIntegral.integral_zero] at hftc
      have hZt : Z t₁ i j = 0 := by simpa using congrFun (congrFun hZ_term i) j
      rw [Matrix.zero_apply]; linarith
    exact sub_eq_zero.mp hZ_zero
  refine ⟨hXY_symm, fun τ hτ ↦ ?_⟩
  suffices hker : ∀ v : Fin n_x → ℝ, X τ *ᵥ v = 0 → v = 0 by
    refine IsUnit.mk0 _ fun hdet0 ↦ ?_
    obtain ⟨v, hv_ne, hv_mul⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := X τ)).mpr hdet0
    exact hv_ne (hker v hv_mul)
  intro v hv
  rcases eq_or_lt_of_le hτ.2 with rfl | hτ_lt
  · simpa [hX_term] using hv
  · let x : ℝ → Fin n_x → ℝ := fun s ↦ X s *ᵥ v
    let y : ℝ → Fin n_x → ℝ := fun s ↦ Y s *ᵥ v
    let f : ℝ → ℝ := fun s ↦ x s ⬝ᵥ y s
    let g : ℝ → ℝ := fun s ↦
      x s ⬝ᵥ (Q *ᵥ x s) + (B_effᵀ *ᵥ y s) ⬝ᵥ (R⁻¹ *ᵥ (B_effᵀ *ᵥ y s))
    have hsub : Icc τ t₁ ⊆ Icc t₀ t₁ := Icc_subset_Icc_left hτ.1
    have hx_deriv : ∀ s ∈ Icc τ t₁, HasDerivAt x (A_p *ᵥ x s - W *ᵥ y s) s := fun s hs ↦
      (hasDerivAt_matrix_mulVec_const v (hX_deriv s (hsub hs))).congr_deriv (by
        simp [x, y, W, Matrix.sub_mulVec, Matrix.mulVec_mulVec])
    have hy_deriv : ∀ s ∈ Icc τ t₁, HasDerivAt y (-Q *ᵥ x s - A_pᵀ *ᵥ y s) s := fun s hs ↦
      (hasDerivAt_matrix_mulVec_const v (hY_deriv s (hsub hs))).congr_deriv (by
        simp [x, y, Matrix.sub_mulVec, Matrix.mulVec_mulVec])
    have hf_deriv : ∀ s ∈ Icc τ t₁, HasDerivAt f (-g s) s := fun s hs ↦ by
      refine (hasDerivAt_dotProduct (hx_deriv s hs) (hy_deriv s hs)).congr_deriv ?_
      have hcross : (A_p *ᵥ x s) ⬝ᵥ y s = x s ⬝ᵥ (A_pᵀ *ᵥ y s) := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
      have hW_quad : (W *ᵥ y s) ⬝ᵥ y s = (B_effᵀ *ᵥ y s) ⬝ᵥ (R⁻¹ *ᵥ (B_effᵀ *ᵥ y s)) := by
        calc (W *ᵥ y s) ⬝ᵥ y s = (B_eff *ᵥ (R⁻¹ *ᵥ (B_effᵀ *ᵥ y s))) ⬝ᵥ y s := by
              simp only [W, Matrix.mul_assoc, Matrix.mulVec_mulVec]
          _ = (y s ᵥ* B_eff) ⬝ᵥ (R⁻¹ *ᵥ (B_effᵀ *ᵥ y s)) := by
              rw [dotProduct_comm, ← Matrix.dotProduct_mulVec]
          _ = (B_effᵀ *ᵥ y s) ⬝ᵥ (R⁻¹ *ᵥ (B_effᵀ *ᵥ y s)) := by rw [Matrix.mulVec_transpose]
      simp only [g, dotProduct_sub, sub_dotProduct, Matrix.neg_mulVec, dotProduct_neg,
        hcross, hW_quad]
      ring
    have hx_cont : ContinuousOn x (Icc τ t₁) :=
      fun s hs ↦ (hx_deriv s hs).continuousAt.continuousWithinAt
    have hy_cont : ContinuousOn y (Icc τ t₁) :=
      fun s hs ↦ (hy_deriv s hs).continuousAt.continuousWithinAt
    have hg_cont : ContinuousOn g (Icc τ t₁) :=
      (continuousOn_finsetSum Finset.univ fun i _ ↦ ((continuousOn_pi.mp hx_cont) i).mul
        ((continuousOn_pi.mp (continuousOn_mulVec_const Q hx_cont)) i)).add
      (continuousOn_finsetSum Finset.univ fun i _ ↦
        ((continuousOn_pi.mp (continuousOn_mulVec_const B_effᵀ hy_cont)) i).mul
          ((continuousOn_pi.mp (continuousOn_mulVec_const R⁻¹
            (continuousOn_mulVec_const B_effᵀ hy_cont))) i))
    have hg_nn : ∀ s ∈ Icc τ t₁, 0 ≤ g s := fun s _ ↦
      add_nonneg (by simpa using hQ.dotProduct_mulVec_nonneg (x s))
        (by simpa using hRinv_pd.posSemidef.dotProduct_mulVec_nonneg (B_effᵀ *ᵥ y s))
    have hg_int_le : ∫ s in τ..t₁, g s ≤ 0 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (by rw [uIcc_of_le hτ_lt.le]; exact hf_deriv)
        ((uIcc_of_le hτ_lt.le).symm ▸ hg_cont.neg).intervalIntegrable
      change ∫ s in τ..t₁, -g s = f t₁ - f τ at hftc
      rw [intervalIntegral.integral_neg] at hftc
      have hfτ : f τ = 0 := by simp [f, x, hv]
      have hft1 : 0 ≤ f t₁ := by
        simpa [f, x, y, hX_term, hY_term] using hQf.dotProduct_mulVec_nonneg v
      linarith
    have hg_zero := eqOn_zero_of_continuousOn_nonneg_integral_le_zero hτ_lt hg_cont hg_nn hg_int_le
    have hW_zero : ∀ s ∈ Icc τ t₁, W *ᵥ y s = 0 := fun s hs ↦ by
      have h1 : 0 ≤ x s ⬝ᵥ (Q *ᵥ x s) := by simpa using hQ.dotProduct_mulVec_nonneg (x s)
      have h2 : 0 ≤ (B_effᵀ *ᵥ y s) ⬝ᵥ (R⁻¹ *ᵥ (B_effᵀ *ᵥ y s)) := by
        simpa using hRinv_pd.posSemidef.dotProduct_mulVec_nonneg (B_effᵀ *ᵥ y s)
      have hR_zero : (B_effᵀ *ᵥ y s) ⬝ᵥ (R⁻¹ *ᵥ (B_effᵀ *ᵥ y s)) = 0 := by linarith [hg_zero s hs]
      have hBy_zero : B_effᵀ *ᵥ y s = 0 := by
        by_contra hne
        linarith [show 0 < (B_effᵀ *ᵥ y s) ⬝ᵥ (R⁻¹ *ᵥ (B_effᵀ *ᵥ y s)) by
          simpa using hRinv_pd.dotProduct_mulVec_pos hne]
      calc W *ᵥ y s = B_eff *ᵥ (R⁻¹ *ᵥ (B_effᵀ *ᵥ y s)) := by
            simp only [W, Matrix.mul_assoc, Matrix.mulVec_mulVec]
        _ = 0 := by rw [hBy_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
    let K : ℝ := ∑ i : Fin n_x, ∑ j : Fin n_x, |A_p i j|
    have hK_nn : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hx_bound : ∀ u : Fin n_x → ℝ, ‖A_p *ᵥ u‖ ≤ K * ‖u‖ := fun u ↦ by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK_nn (norm_nonneg u))]
      intro i
      have hsum_abs : |(A_p *ᵥ u) i| ≤ ∑ j : Fin n_x, |A_p i j| * ‖u‖ := by
        calc |(A_p *ᵥ u) i| = |∑ j : Fin n_x, A_p i j * u j| := rfl
          _ ≤ ∑ j : Fin n_x, |A_p i j * u j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin n_x, |A_p i j| * ‖u‖ := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u j) (abs_nonneg _)
      rw [← Finset.sum_mul] at hsum_abs
      exact hsum_abs.trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun a ↦ ∑ b : Fin n_x, |A_p a b|)
          (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _) (Finset.mem_univ i))
        (norm_nonneg u))
    have hx_gronwall : ∀ s ∈ Icc τ t₁, ‖x s‖ ≤ 0 + ∫ r in τ..s, K * ‖x r‖ := fun s hs ↦ by
      have hInt_s : IntervalIntegrable (fun r ↦ A_p *ᵥ x r) volume τ s :=
        ((uIcc_of_le hs.1).symm ▸
          ((continuousOn_mulVec_const A_p hx_cont).mono
            (Icc_subset_Icc_right hs.2))).intervalIntegrable
      have hx_homog : ∀ r ∈ uIcc τ s, HasDerivAt x (A_p *ᵥ x r) r := by
        rw [uIcc_of_le hs.1]
        intro r hr
        simpa [hW_zero r ⟨hr.1, hr.2.trans hs.2⟩] using hx_deriv r ⟨hr.1, hr.2.trans hs.2⟩
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hx_homog hInt_s
      have hxs : x s = ∫ r in τ..s, A_p *ᵥ x r := by
        rw [hftc, show x τ = 0 by simp [x, hv], sub_zero]
      rw [hxs, zero_add]
      exact (intervalIntegral.norm_integral_le_integral_norm hs.1).trans
        (intervalIntegral.integral_mono_on hs.1 hInt_s.norm
          ((uIcc_of_le hs.1).symm ▸ ((continuousOn_const.mul hx_cont.norm).mono
            (Icc_subset_Icc_right hs.2))).intervalIntegrable fun r _ ↦ hx_bound (x r))
    have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hx_cont.norm
      continuousOn_const.integrableOn_Icc (Eventually.of_forall fun _ ↦ hK_nn)
      hx_gronwall t₁ ⟨hτ_lt.le, le_rfl⟩
    simp only [zero_mul] at hgron
    simpa [x, hX_term] using norm_eq_zero.mp (le_antisymm hgron (norm_nonneg _))

private theorem exists_radon_hamiltonian_riccati_Icc {n_x n_u : ℕ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (Q_f Q A_p : Matrix (Fin n_x) (Fin n_x) ℝ) (R : Matrix (Fin n_u) (Fin n_u) ℝ)
    (B_eff : Matrix (Fin n_x) (Fin n_u) ℝ)
    (hQf : Q_f.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef) :
    ∃ S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ,
      (∀ τ ∈ Icc t₀ t₁, (S₂ τ).IsSymm) ∧
      (∀ τ ∈ Icc t₀ t₁,
        HasDerivAt S₂ (-Q - S₂ τ * A_p - A_pᵀ * S₂ τ + S₂ τ * (B_eff * R⁻¹ * B_effᵀ) * S₂ τ)
          τ) ∧
      S₂ t₁ = Q_f := by
  let W : Matrix (Fin n_x) (Fin n_x) ℝ := B_eff * R⁻¹ * B_effᵀ
  obtain ⟨p, _, _, hp_deriv, hp_term⟩ :=
    exists_linear_ode_sol_Icc ht (fun _ ↦ hamiltonianCLM A_p W Q) (fun _ ↦ 0)
      continuous_const continuous_const
      (fun i j ↦ (1 : Matrix (Fin n_x) (Fin n_x) ℝ) i j, fun i j ↦ Q_f i j)
  let X : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ := fun τ ↦ Matrix.of (p τ).1
  let Y : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ := fun τ ↦ Matrix.of (p τ).2
  have hX_term : X t₁ = 1 := by ext i j; exact congrFun (congrFun (congrArg Prod.fst hp_term) i) j
  have hY_term : Y t₁ = Q_f := by ext i j; exact congrFun (congrFun (congrArg Prod.snd hp_term) i) j
  have hX_deriv : ∀ τ ∈ Icc t₀ t₁, HasDerivAt X (A_p * X τ - W * Y τ) τ := fun τ hτ ↦ by
    have hd1 := (ContinuousLinearMap.fst ℝ (Fin n_x → Fin n_x → ℝ)
      (Fin n_x → Fin n_x → ℝ)).hasFDerivAt.comp_hasDerivAt τ (hp_deriv τ hτ)
    exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd1 i) j).congr_deriv (by simp [hamiltonianCLM, X, Y])
  have hY_deriv : ∀ τ ∈ Icc t₀ t₁, HasDerivAt Y (-Q * X τ - A_pᵀ * Y τ) τ := fun τ hτ ↦ by
    have hd2 := (ContinuousLinearMap.snd ℝ (Fin n_x → Fin n_x → ℝ)
      (Fin n_x → Fin n_x → ℝ)).hasFDerivAt.comp_hasDerivAt τ (hp_deriv τ hτ)
    exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd2 i) j).congr_deriv (by simp [hamiltonianCLM, X, Y])
  obtain ⟨hXY_symm, hX_unit⟩ :=
    hamiltonian_flow_symm_and_inv hQf hQ hR hX_deriv hY_deriv hX_term hY_term
  let S₂ : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ := fun τ ↦ Y τ * (X τ)⁻¹
  refine ⟨S₂, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_, by simp [S₂, hX_term, hY_term]⟩
  · have hmul1 : X τ * (X τ)⁻¹ = 1 := Matrix.mul_nonsing_inv (X τ) (hX_unit τ hτ)
    have hmul1T : (X τ)⁻¹ᵀ * (X τ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hmul1, Matrix.transpose_one]
    rw [Matrix.IsSymm]
    calc (S₂ τ)ᵀ = (X τ)⁻¹ᵀ * (Y τ)ᵀ * 1 := by simp [S₂, Matrix.transpose_mul]
      _ = (X τ)⁻¹ᵀ * ((Y τ)ᵀ * X τ) * (X τ)⁻¹ := by
          rw [← hmul1]; simp only [Matrix.mul_assoc]
      _ = ((X τ)⁻¹ᵀ * (X τ)ᵀ) * Y τ * (X τ)⁻¹ := by
          rw [← hXY_symm τ hτ]; simp only [Matrix.mul_assoc]
      _ = S₂ τ := by rw [hmul1T, Matrix.one_mul]
  · refine hasDerivAt_matrix_congr_deriv
      (hasDerivAt_matrix_mul (hY_deriv τ hτ)
        (hasDerivAt_matrix_nonsing_inv (hX_deriv τ hτ) (hX_unit τ hτ))) ?_
    have hmul1 : X τ * (X τ)⁻¹ = 1 := Matrix.mul_nonsing_inv (X τ) (hX_unit τ hτ)
    calc (-Q * X τ - A_pᵀ * Y τ) * (X τ)⁻¹ +
          Y τ * (-(X τ)⁻¹ * (A_p * X τ - W * Y τ) * (X τ)⁻¹)
        = -Q * (X τ * (X τ)⁻¹) - A_pᵀ * (Y τ * (X τ)⁻¹) -
            (Y τ * (X τ)⁻¹) * (A_p * X τ * (X τ)⁻¹ - W * (Y τ * (X τ)⁻¹)) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg,
            Matrix.mul_assoc]
          abel
      _ = -Q - S₂ τ * A_p - A_pᵀ * S₂ τ + S₂ τ * W * S₂ τ := by
          simp only [S₂, hmul1, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_assoc]
          abel

end RadonHamiltonianHelpers

/-- Global existence of solutions `(S₂, S₁, S₀)` to the unconstrained optimal LQT Riccati and
adjoint differential equations `IsUnconstrainedLQTSol` on `Set.Icc t₀ t₁` whenever `Q_f ≥ 0`,
`Q ≥ 0`, `R > 0`, and `x_d` is continuous on `Set.Icc t₀ t₁`. -/
theorem exists_isUnconstrainedLQTSol {n_x n_u : ℕ}
    {Q_f Q : Matrix (Fin n_x) (Fin n_x) ℝ} {R : Matrix (Fin n_u) (Fin n_u) ℝ}
    {A_p : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {lam : Fin n_u → ℝ} {x_d : ℝ → EuclideanSpace ℝ (Fin n_x)} {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hQf : Q_f.PosSemidef) (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hx_d : ContinuousOn x_d (Icc t₀ t₁)) :
    ∃ S₂ S₁ S₀, IsUnconstrainedLQTSol Q_f Q R A_p B_p lam x_d t₀ t₁ S₂ S₁ S₀ := by
  let B_eff := effInputMatrix B_p lam
  obtain ⟨S₂, hS₂_symm, hS₂_riccati, hS₂_term⟩ :=
    exists_radon_hamiltonian_riccati_Icc ht Q_f Q A_p R B_eff hQf hQ hR
  have hRinv_sym : R⁻¹ᵀ = R⁻¹ := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hR.inv.isHermitian.eq
  have hR_unit : IsUnit R.det := IsUnit.mk0 R.det hR.det_pos.ne'
  have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_unit
  have hS₂_deriv : ∀ τ ∈ Icc t₀ t₁,
      HasDerivAt S₂ (policyEvalS2RHS Q R A_p B_p lam (ucGainK1 R B_p lam S₂) S₂ τ) τ := by
    intro τ hτ
    have hSym : (S₂ τ)ᵀ = S₂ τ := (hS₂_symm τ hτ).eq
    have hderiv_eq : policyEvalS2RHS Q R A_p B_p lam (ucGainK1 R B_p lam S₂) S₂ τ =
        -Q - S₂ τ * A_p - A_pᵀ * S₂ τ + S₂ τ * (B_eff * R⁻¹ * B_effᵀ) * S₂ τ := by
      rw [policyEvalS2RHS_def, closedLoopMatrix_def, ucGainK1_def]
      simp only [B_eff, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_neg,
        Matrix.transpose_transpose, hRinv_sym, hSym, Matrix.add_mul, Matrix.mul_add,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, neg_add, sub_eq_add_neg]
      rw [← Matrix.mul_assoc R R⁻¹, hRRinv, Matrix.one_mul]
      abel
    rw [hderiv_eq]
    exact hS₂_riccati τ hτ
  have hS₂_cont : ContinuousOn S₂ (Icc t₀ t₁) :=
    continuousOn_matrix_of_hasDerivAt hS₂_deriv
  let x_dE := extendIcc t₀ t₁ ht x_d
  let S₂E := extendIcc t₀ t₁ ht S₂
  have hx_dE : Continuous x_dE := continuous_extendIcc ht hx_d
  have hS₂E : Continuous S₂E := continuous_extendIcc ht hS₂_cont
  let K₁E := ucGainK1 R B_p lam S₂E
  have hK₁E : Continuous K₁E := by
    have heq : K₁E = fun t ↦ -(R⁻¹ * (effInputMatrix B_p lam)ᵀ * S₂E t) :=
      funext fun t ↦ ucGainK1_def R B_p lam S₂E t
    rw [heq]
    exact (continuous_const.matrix_mul hS₂E).neg
  let AclE : ℝ → Matrix (Fin n_x) (Fin n_x) ℝ := fun t ↦ A_p + B_eff * K₁E t
  have hAclE : Continuous AclE := continuous_const.add (continuous_const.matrix_mul hK₁E)
  let M : Matrix (Fin n_x) (Fin n_x) ℝ := B_eff * R⁻¹ * B_effᵀ
  let g₁ : ℝ → EuclideanSpace ℝ (Fin n_x) := fun t ↦ Q.toEuclideanLin (x_dE t)
  have hg₁ : Continuous g₁ :=
    (continuous_matCLM.comp continuous_const).clm_apply hx_dE
  let A₁ : ℝ → (EuclideanSpace ℝ (Fin n_x) →L[ℝ] EuclideanSpace ℝ (Fin n_x)) :=
    fun t ↦ -(matCLM ((AclE t)ᵀ - (S₂E t * M + (K₁E t)ᵀ * R * R⁻¹ * B_effᵀ)))
  have hA₁ : Continuous A₁ := by
    have hM_cont : Continuous (fun t ↦ (AclE t)ᵀ - (S₂E t * M + (K₁E t)ᵀ * R * R⁻¹ * B_effᵀ)) :=
      hAclE.matrix_transpose.sub ((hS₂E.matrix_mul continuous_const).add
        (((hK₁E.matrix_transpose.matrix_mul continuous_const).matrix_mul
          continuous_const).matrix_mul continuous_const))
    exact (continuous_matCLM.comp hM_cont).neg
  obtain ⟨S₁, hS₁_cont, _, hS₁_deriv, hS₁_term⟩ :=
    exists_linear_ode_sol_Icc ht A₁ g₁ hA₁ hg₁ (-(Q_f.toEuclideanLin (x_d t₁)))
  have hS₀_cont : ContinuousOn
      (policyEvalS0RHS Q R B_p lam x_d (ucGainK0 R B_p lam S₁) S₁) (Icc t₀ t₁) := by
    have h1 : ContinuousOn (fun τ ↦ -Optimization.weightedNormSq Q (x_d τ)) (Icc t₀ t₁) :=
      (hx_d.inner ((continuous_matCLM.comp continuous_const).continuousOn.clm_apply hx_d)).neg
    have hS₁_on : ContinuousOn S₁ (Icc t₀ t₁) :=
      hS₁_cont.mono (Icc_subset_Icc_left (by linarith))
    have hK₀_on : ContinuousOn (ucGainK0 R B_p lam S₁) (Icc t₀ t₁) := by
      have heq : ucGainK0 R B_p lam S₁ =
          fun τ ↦ -((R⁻¹ * (effInputMatrix B_p lam)ᵀ).toEuclideanLin (S₁ τ)) :=
        funext fun τ ↦ ucGainK0_def R B_p lam S₁ τ
      rw [heq]
      exact ((continuous_matCLM.comp continuous_const).continuousOn.clm_apply hS₁_on).neg
    have h2 : ContinuousOn
        (fun τ ↦ 2 * ⟪S₁ τ, (effInputMatrix B_p lam).toEuclideanLin
          (ucGainK0 R B_p lam S₁ τ)⟫_ℝ) (Icc t₀ t₁) :=
      continuousOn_const.mul
        (hS₁_on.inner ((continuous_matCLM.comp continuous_const).continuousOn.clm_apply hK₀_on))
    have h3 : ContinuousOn
        (fun τ ↦ Optimization.weightedNormSq R (ucGainK0 R B_p lam S₁ τ)) (Icc t₀ t₁) :=
      hK₀_on.inner ((continuous_matCLM.comp continuous_const).continuousOn.clm_apply hK₀_on)
    exact fun τ hτ ↦ (((h1 τ hτ).sub (h2 τ hτ)).sub (h3 τ hτ))
  obtain ⟨S₀, hS₀_deriv, hS₀_term⟩ :=
    exists_scalar_backward_integral ht hS₀_cont (Optimization.weightedNormSq Q_f (x_d t₁))
  refine ⟨S₂, S₁, S₀, hS₂_symm, hS₂_deriv, fun τ hτ ↦ ?_, hS₀_deriv, hS₂_term,
    hS₁_term, hS₀_term⟩
  refine (hS₁_deriv τ hτ).congr_deriv ?_
  have hS₂_eq : S₂E τ = S₂ τ := extendIcc_of_mem ht S₂ hτ
  have hK₁_eq : K₁E τ = ucGainK1 R B_p lam S₂ τ := by simp [K₁E, ucGainK1_def, hS₂_eq]
  have hAcl_eq : AclE τ = closedLoopMatrix A_p B_p lam (ucGainK1 R B_p lam S₂) τ := by
    simp [AclE, closedLoopMatrix_def, B_eff, hK₁_eq]
  have hxd_eq : x_dE τ = x_d τ := extendIcc_of_mem ht x_d hτ
  rw [policyEvalS1RHS_def, ucGainK0_def]
  simp only [A₁, g₁, neg_apply, matCLM_apply, hxd_eq, hS₂_eq, hK₁_eq, hAcl_eq, M, B_eff]
  have hlin_sub : ∀ (X Y : Matrix (Fin n_x) (Fin n_x) ℝ) (v : EuclideanSpace ℝ (Fin n_x)),
      (X - Y).toEuclideanLin v = X.toEuclideanLin v - Y.toEuclideanLin v :=
    fun X Y v ↦ DFunLike.congr_fun (map_sub Matrix.toEuclideanLin X Y) v
  have hlin_add : ∀ (X Y : Matrix (Fin n_x) (Fin n_x) ℝ) (v : EuclideanSpace ℝ (Fin n_x)),
      (X + Y).toEuclideanLin v = X.toEuclideanLin v + Y.toEuclideanLin v :=
    fun X Y v ↦ DFunLike.congr_fun (map_add Matrix.toEuclideanLin X Y) v
  have hlin_mul : ∀ {l m n : ℕ} (X : Matrix (Fin l) (Fin m) ℝ) (Y : Matrix (Fin m) (Fin n) ℝ)
      (v : EuclideanSpace ℝ (Fin n)),
      (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) := by
    intro l m n X Y v
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [map_neg, map_neg, hlin_sub, hlin_add]
  simp only [Matrix.mul_assoc]
  simp_rw [hlin_mul]
  abel

end Papers.arxiv_2303_06221
