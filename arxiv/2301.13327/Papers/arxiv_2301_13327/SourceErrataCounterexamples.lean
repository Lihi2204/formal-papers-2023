module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, Helmut Maurer,
   "Optimization Over the Pareto Front of Nonconvex Multi-objective Optimal Control Problems",
   arXiv:2301.13327, https://arxiv.org/abs/2301.13327. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2301_13327.ProblemFormulation
public import Papers.arxiv_2301_13327.RayleighOscillator

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2301_13327.EssentialIntervalAndBisection

/-!
# Counterexamples for Source Discrepancies in `arXiv:2301.13327`

This module formalizes counterexamples on genuine carriers satisfying all standing assumptions of
`arXiv:2301.13327` (`optim_over_PF.tex`) for the source discrepancies documented in
`README.md` (`## Formalization Notes`):

1. **Theorem 1 (`\label{scalar_theorem}`, lines 177 & 227–229)**: under the paper's standing
   assumption $\varphi_i(z) \ge 0$, a weak Pareto minimum $z^*$ need not solve the unshifted
   Chebyshev scalarization $(P_w)$ for any $w \in (0, 1)$ when $\varphi_1(z^*) = 0$.
2. **Remark 1 (`\label{rem:surjection}`, lines 231–234)**: the correspondence from positive
   simplex weights $w \in (0, 1)$ to Pareto minima of `(OCP)` is not injective in general; on
   `[0, w₀]`, distinct weights yield the same unique boundary Pareto trajectory in
   $W^{1,\infty} \times L^\infty \times \mathbb{R}_+$.
3. **Fact 1 (`\label{loc_min}`, lines 432–450)**: for a $C^1$ function $F$, being a strict local
   minimizer (either in the interior $(w_0, w_f)$ or at an endpoint $w_0$) does not imply that
   $F'$ has strict sign at the endpoint (`0 < F'(0)`) or on a punctured neighborhood
   $(w^*, w^* + \delta)$.
4. **Rayleigh interior control law (`\eqref{gen_opt_cont1}`, lines 615–622)**: without the
   Legendre–Clebsch condition $\overline\lambda_3^w > 0$, the stationary point
   $u = -2\lambda_2 / \overline\lambda_3^w$ can maximize rather than minimize the Hamiltonian on
   $[-1, 1]$.
-/

@[expose] public section

namespace Papers.arxiv_2301_13327

open MeasureTheory Set Filter
open scoped Topology

section BoxControlHelpers

private noncomputable def boxState (c t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  t • WithLp.toLp 2 ![c]

private noncomputable def boxControl (c _ : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![c]

private noncomputable def boxTraj (c : ℝ) : Trajectory 1 1 :=
  (boxState c, boxControl c, 1)

private noncomputable def boxFeasibleSet (a b : ℝ) : Set (Trajectory 1 1) :=
  undelayedFeasibleSet 1
    (fun _ u _ ↦ u)
    0
    (fun _ _ t_f ↦ ![t_f - 1])
    (fun _ _ _ ↦ Fin.elim0)
    (fun _ u _ ↦ ![a - u 0, u 0 - b])
    (fun _ _ ↦ Fin.elim0)

private lemma boxState_apply_zero (c t : ℝ) : boxState c t 0 = c * t := by
  simp [boxState, mul_comm]

private lemma boxState_hasDerivAt (c t : ℝ) :
    HasDerivAt (boxState c) (WithLp.toLp 2 ![c]) t :=
  ((hasDerivAt_id t).smul_const (WithLp.toLp 2 ![c] : EuclideanSpace ℝ (Fin 1))).congr_deriv
    (one_smul ℝ _)

private lemma boxTraj_mem_boxFeasibleSet {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    boxTraj c ∈ boxFeasibleSet a b := by
  rw [boxFeasibleSet, mem_undelayedFeasibleSet_iff]
  dsimp [boxTraj]
  refine ⟨zero_le_one, le_rfl,
    (contDiff_id.smul contDiff_const).contDiffOn.absolutelyContinuousOnInterval, ?_,
    (continuous_id.smul continuous_const).continuousOn, memLp_const _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hderiv : deriv (boxState c) = boxControl c :=
      funext fun t ↦ (boxState_hasDerivAt c t).deriv
    rw [hderiv]
    exact memLp_const _
  · exact Filter.Eventually.of_forall fun t ↦ boxState_hasDerivAt c t
  · simp [boxState]
  · intro k
    fin_cases k
    norm_num
  · intro k
    exact Fin.elim0 k
  · refine Filter.Eventually.of_forall fun t k ↦ ?_
    fin_cases k
    · simp [boxControl]
      linarith
    · simp [boxControl]
      linarith
  · intro _ _ k
    exact Fin.elim0 k

private lemma boxFeasibleSet_state_bounds {a b : ℝ} {z : Trajectory 1 1}
    (hz : z ∈ boxFeasibleSet a b) :
    z.2.2 = 1 ∧ a ≤ z.1 1 0 ∧ z.1 1 0 ≤ b := by
  rw [boxFeasibleSet, mem_undelayedFeasibleSet_iff] at hz
  rcases hz with ⟨_, _, hx_ac, hdx, _, _, hode, hx_init, hθ, _, hC, _⟩
  have htf1 : z.2.2 = 1 := sub_eq_zero.mp (hθ 0)
  rw [htf1] at hx_ac hdx hode hC
  refine ⟨htf1, ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hdx_int : Integrable (deriv z.1) (volume.restrict (Icc 0 1)) := hdx.integrable le_top
  have hint : IntervalIntegrable (deriv z.1) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (IntegrableOn.mono_set hdx_int Ioc_subset_Icc_self)
  have hdx0_int : IntegrableOn (fun t ↦ deriv z.1 t 0) (Ioc 0 1) volume :=
    IntegrableOn.mono_set ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp hdx_int)
      Ioc_subset_Icc_self
  have hftc : ∫ t in (0 : ℝ)..1, deriv z.1 t = z.1 1 - z.1 0 :=
    hx_ac.integral_deriv_eq_sub_of_finiteDimensional
  have hx1_eq : z.1 1 0 = ∫ t in (0 : ℝ)..1, deriv z.1 t 0 := by
    have hproj := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) hftc
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).intervalIntegral_comp_comm hint
    simp only [EuclideanSpace.coe_proj] at hcomm hproj
    rw [← hcomm, hx_init] at hproj
    simpa only [PiLp.sub_apply, PiLp.zero_apply, sub_zero] using hproj.symm
  have hae_ioc : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      a ≤ deriv z.1 t 0 ∧ deriv z.1 t 0 ≤ b := by
    refine ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self ?_
    filter_upwards [hode, hC] with t ht_deriv ht_C
    have hd0 : deriv z.1 t 0 = z.2.1 t 0 := by rw [ht_deriv.deriv]
    have h0 := ht_C 0
    have h1 := ht_C 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    rw [hd0]
    exact ⟨by linarith, by linarith⟩
  rw [hx1_eq, intervalIntegral.integral_of_le zero_le_one]
  refine ⟨?_, ?_⟩
  · have hmono := integral_mono_ae (integrableOn_const (hs := by simp)) hdx0_int
      (hae_ioc.mono fun _ h ↦ h.1)
    simpa [Measure.real_def] using hmono
  · have hmono := integral_mono_ae hdx0_int (integrableOn_const (hs := by simp))
      (hae_ioc.mono fun _ h ↦ h.2)
    simpa [Measure.real_def] using hmono

private lemma boxFeasibleSet_unique_upper {a b : ℝ} {z : Trajectory 1 1}
    (hz : z ∈ boxFeasibleSet a b) (hz1 : z.1 1 0 = b) :
    Set.EqOn z.1 (boxState b) (Icc 0 1) ∧
      z.2.1 =ᵐ[volume.restrict (Icc 0 1)] boxControl b := by
  rw [boxFeasibleSet, mem_undelayedFeasibleSet_iff] at hz
  rcases hz with ⟨_, _, hx_ac, hdx, _, _, hode, hx_init, hθ, _, hC, _⟩
  have htf1 : z.2.2 = 1 := sub_eq_zero.mp (hθ 0)
  rw [htf1] at hx_ac hdx hode hC
  have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hdx_int : Integrable (deriv z.1) (volume.restrict (Icc 0 1)) := hdx.integrable le_top
  have hint : IntervalIntegrable (deriv z.1) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (IntegrableOn.mono_set hdx_int Ioc_subset_Icc_self)
  have hdx0_int : IntegrableOn (fun t ↦ deriv z.1 t 0) (Ioc 0 1) volume :=
    IntegrableOn.mono_set ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp hdx_int)
      Ioc_subset_Icc_self
  have hftc : ∫ t in (0 : ℝ)..1, deriv z.1 t = z.1 1 - z.1 0 :=
    hx_ac.integral_deriv_eq_sub_of_finiteDimensional
  have hx1_eq : ∫ t in (0 : ℝ)..1, deriv z.1 t 0 = b := by
    have hproj := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) hftc
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).intervalIntegral_comp_comm hint
    simp only [EuclideanSpace.coe_proj] at hcomm hproj
    rw [← hcomm, hx_init, sub_zero, hz1] at hproj
    exact hproj
  have hae_icc : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      deriv z.1 t 0 = z.2.1 t 0 ∧ z.2.1 t 0 ≤ b := by
    filter_upwards [hode, hC] with t ht_deriv ht_C
    have hd0 : deriv z.1 t 0 = z.2.1 t 0 := by rw [ht_deriv.deriv]
    have h1 := ht_C 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    exact ⟨hd0, by linarith⟩
  have hae_ioc_nonneg : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun t ↦ b - deriv z.1 t 0 := by
    refine ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self ?_
    filter_upwards [hae_icc] with t ht
    change 0 ≤ b - deriv z.1 t 0
    linarith [ht.1, ht.2]
  have hint_zero : ∫ t in Ioc (0 : ℝ) 1, (b - deriv z.1 t 0) = 0 := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ b) (Ioc 0 1) volume :=
      integrableOn_const (hs := by simp)
    rw [integral_sub hconst hdx0_int]
    have hcb : ∫ _ in Ioc (0 : ℝ) 1, b = b := by simp [Measure.real_def]
    have hdz : ∫ t in Ioc (0 : ℝ) 1, deriv z.1 t 0 = b := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      exact hx1_eq
    linarith
  have hae_diff_zero :
      (fun t ↦ b - deriv z.1 t 0) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hae_ioc_nonneg
      ((integrableOn_const (hs := by simp)).sub hdx0_int)).mp hint_zero
  have hae_deriv_ioc : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), deriv z.1 t 0 = b := by
    filter_upwards [hae_diff_zero] with t ht
    change b - deriv z.1 t 0 = 0 at ht
    linarith
  have hae_deriv_icc : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), deriv z.1 t 0 = b := by
    rwa [← MeasureTheory.restrict_Ioc_eq_restrict_Icc]
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hx_ac_t : AbsolutelyContinuousOnInterval z.1 0 t :=
      hx_ac.mono (by rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2)
    have hint_t : IntervalIntegrable (deriv z.1) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (IntegrableOn.mono_set hdx_int (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))
    have hftc_t : ∫ s in (0 : ℝ)..t, deriv z.1 s = z.1 t - z.1 0 :=
      hx_ac_t.integral_deriv_eq_sub_of_finiteDimensional
    have hxt0 : z.1 t 0 = ∫ s in (0 : ℝ)..t, deriv z.1 s 0 := by
      have hproj := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) hftc_t
      have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).intervalIntegral_comp_comm hint_t
      simp only [EuclideanSpace.coe_proj] at hcomm hproj
      rw [← hcomm, hx_init] at hproj
      simpa only [PiLp.sub_apply, PiLp.zero_apply, sub_zero] using hproj.symm
    have hae_sub : ∀ᵐ s ∂volume.restrict (Ioc 0 t), deriv z.1 s 0 = b :=
      ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hae_deriv_icc
    have heq_b : z.1 t 0 = b * t := by
      rw [hxt0, intervalIntegral.integral_of_le ht.1, integral_congr_ae hae_sub,
        ← intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, mul_comm]
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    change z.1 t 0 = boxState b t 0
    rw [heq_b, boxState_apply_zero]
  · filter_upwards [hae_icc, hae_deriv_icc] with t ht_ode ht_b
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    simp [boxControl, ← ht_ode.1, ht_b]

end BoxControlHelpers

section Erratum1

private noncomputable def erratum1Obj : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
  ![fun _ _ ↦ 0, fun x _ ↦ x 0]

/-- **Counterexample to Theorem 1 (`\label{scalar_theorem}`, `arXiv:2301.13327`, lines 177 &
227–229) under $\varphi_i(z) \ge 0$ on Problem `(OCP)`**:
on the genuine `undelayedFeasibleSet` `X` with $\dot x(t) = u(t)$, $x(0) = 0$, $t_f = 1$,
$u(t) \in [1/2, 1]$, and Mayer objectives $\varphi(x(t_f), t_f) = (0, x(t_f))$ (so
$0 \le \varphi_i(x(t_f), t_f)$ for all $z \in X$ and $i \in \{0, 1\}$), the trajectory
$z^* = (t \mapsto t, t \mapsto 1, 1)$ is a weak Pareto minimum of `(OCP)` on `X`, yet for every
positive weight vector $w \in \mathrm{posSimplexSet}(\mathrm{Fin}\,2)$ ($w_0, w_1 > 0$,
$w_0 + w_1 = 1$), $z^*$ fails to minimize the unshifted Chebyshev scalarization
`chebyshevScalarObj φ w` over `X`. -/
theorem erratum1_weakPareto_not_chebyshevMin :
    ∃ (t_f_max : ℝ)
      (f₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (x_init : EuclideanSpace ℝ (Fin 1))
      (θ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → Fin 1 → ℝ)
      (C : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → Fin 2 → ℝ)
      (φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (z_star z_alt : Trajectory 1 1),
      let X := undelayedFeasibleSet t_f_max f₀ x_init θ (fun _ _ _ ↦ Fin.elim0) C
        (fun _ _ ↦ Fin.elim0)
      0 < t_f_max ∧
      z_star ∈ X ∧
      z_alt ∈ X ∧
      z_star ≠ z_alt ∧
      (∀ z ∈ X, ∀ i : Fin 2, 0 ≤ mayerObj φ z i) ∧
      Multiobjective.IsWeaklyEfficient X (mayerObj φ) z_star ∧
      ∀ w ∈ Multiobjective.posSimplexSet (Fin 2),
        ¬ IsMinOn (chebyshevScalarObj φ w) X z_star := by
  let z_star : Trajectory 1 1 := boxTraj 1
  let z_alt : Trajectory 1 1 := boxTraj (1 / 2)
  have hz_star : z_star ∈ boxFeasibleSet (1 / 2) 1 :=
    boxTraj_mem_boxFeasibleSet (by norm_num) le_rfl
  have hz_alt : z_alt ∈ boxFeasibleSet (1 / 2) 1 :=
    boxTraj_mem_boxFeasibleSet le_rfl (by norm_num)
  have hne : z_star ≠ z_alt := by
    intro hEq
    have hval := congrArg (fun z : Trajectory 1 1 ↦ z.1 1 0) hEq
    simp [z_star, z_alt, boxTraj, boxState_apply_zero] at hval
  refine ⟨1, fun _ u _ ↦ u, 0, fun _ _ t_f ↦ ![t_f - 1], fun _ u _ ↦ ![1 / 2 - u 0, u 0 - 1],
    erratum1Obj, z_star, z_alt, zero_lt_one, hz_star, hz_alt, hne, ?_, ⟨hz_star, ?_⟩, ?_⟩
  · intro z hz i
    obtain ⟨htf, hlo, _⟩ := boxFeasibleSet_state_bounds hz
    fin_cases i
    · simp [erratum1Obj]
    · simp [erratum1Obj, htf]
      linarith
  · intro _ _ hdom
    have h0 := hdom 0
    simp [erratum1Obj] at h0
  · intro w hw hmin
    rcases hw with ⟨hwpos, _⟩
    have hw1 : 0 < w 1 := hwpos 1
    have hle : chebyshevScalarObj erratum1Obj w z_star ≤
        chebyshevScalarObj erratum1Obj w z_alt := hmin hz_alt
    have hlow : w 1 ≤ chebyshevScalarObj erratum1Obj w z_star := by
      rw [chebyshevScalarObj_def, Multiobjective.chebyshevObj_apply]
      calc w 1 = w 1 * |mayerObj erratum1Obj z_star 1 - (0 : Fin 2 → ℝ) 1| := by
            simp [z_star, boxTraj, boxState_apply_zero, erratum1Obj]
        _ ≤ Finset.univ.sup' Finset.univ_nonempty
              (fun i : Fin 2 ↦ w i * |mayerObj erratum1Obj z_star i - (0 : Fin 2 → ℝ) i|) :=
            Finset.le_sup'
              (fun i : Fin 2 ↦ w i * |mayerObj erratum1Obj z_star i - (0 : Fin 2 → ℝ) i|)
              (Finset.mem_univ (1 : Fin 2))
    have hhigh : chebyshevScalarObj erratum1Obj w z_alt ≤ w 1 * (1 / 2) := by
      rw [chebyshevScalarObj_def, Multiobjective.chebyshevObj_apply, Finset.sup'_le_iff]
      intro i _
      fin_cases i
      · change w 0 * |mayerObj erratum1Obj z_alt 0 - (0 : Fin 2 → ℝ) 0| ≤ w 1 * (1 / 2)
        have h0 : w 0 * |mayerObj erratum1Obj z_alt 0 - (0 : Fin 2 → ℝ) 0| = 0 := by
          simp [erratum1Obj]
        rw [h0]
        positivity
      · simp [z_alt, boxTraj, boxState_apply_zero, erratum1Obj]
    linarith

end Erratum1

section Remark1

private noncomputable def remark1Obj : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
  ![fun x _ ↦ 1 + x 0, fun x _ ↦ 3 - x 0]

private lemma remark1_unique_min_at_boundary {w : ℝ} (hw_nonneg : 0 ≤ w) (hw_le : w ≤ 1 / 4) :
    let X := boxFeasibleSet 1 2
    let βStar : Fin 2 → ℝ := ![0, 0]
    let z₂ : Trajectory 1 1 := boxTraj 2
    IsMinOn (utopiaChebyshevScalarObj remark1Obj βStar ![w, 1 - w]) X z₂ ∧
      ∀ z ∈ X, IsMinOn (utopiaChebyshevScalarObj remark1Obj βStar ![w, 1 - w]) X z →
        Set.EqOn z.1 z₂.1 (Icc 0 z₂.2.2) ∧
          z.2.1 =ᵐ[volume.restrict (Icc 0 z₂.2.2)] z₂.2.1 ∧
          z.2.2 = z₂.2.2 ∧
          mayerObj remark1Obj z = mayerObj remark1Obj z₂ := by
  intro X βStar z₂
  have hz₂ : z₂ ∈ X := boxTraj_mem_boxFeasibleSet (by norm_num) le_rfl
  have hval₂₀ : mayerObj remark1Obj z₂ 0 = 3 := by
    simp [z₂, boxTraj, boxState_apply_zero, remark1Obj]
    norm_num
  have hval₂₁ : mayerObj remark1Obj z₂ 1 = 1 := by
    simp [z₂, boxTraj, boxState_apply_zero, remark1Obj]
    norm_num
  have hideal₂ : ∀ z ∈ X, (1 : ℝ) ≤ mayerObj remark1Obj z 1 := by
    intro z hz
    obtain ⟨htf, _, hhi⟩ := boxFeasibleSet_state_bounds hz
    simp [remark1Obj, htf]
    linarith
  have hβ_all : ∀ z ∈ X, ∀ i : Fin 2, ![0, 0] i ≤ mayerObj remark1Obj z i := by
    intro z hz i
    obtain ⟨htf, hlo, hhi⟩ := boxFeasibleSet_state_bounds hz
    fin_cases i <;> simp [remark1Obj, htf] <;> linarith
  have hw₀ : essentialWeightStart 1 3 0 0 = 1 / 4 := by
    rw [essentialWeightStart_def]
    norm_num
  have hβ_eq : (![(0 : ℝ), 0]) = βStar := rfl
  have hmin : IsMinOn (utopiaChebyshevScalarObj remark1Obj βStar ![w, 1 - w]) X z₂ := by
    rw [← hβ_eq]
    exact boundaryPointTwo_isChebyshevMin_of_le_w0 hz₂ hval₂₀ hval₂₁
      (by norm_num) (by norm_num) hideal₂ hβ_all (by rw [hw₀]; exact ⟨hw_nonneg, hw_le⟩)
  refine ⟨hmin, fun z hz hzmin ↦ ?_⟩
  obtain ⟨htf, _, hhi⟩ := boxFeasibleSet_state_bounds hz
  have hle : utopiaChebyshevScalarObj remark1Obj βStar ![w, 1 - w] z ≤
      utopiaChebyshevScalarObj remark1Obj βStar ![w, 1 - w] z₂ := hzmin hz₂
  rw [utopiaChebyshevScalarObj_def, Multiobjective.chebyshevObj_eq_sup'_sub (hβ_all z hz),
    utopiaChebyshevScalarObj_def, Multiobjective.chebyshevObj_eq_sup'_sub (hβ_all z₂ hz₂)] at hle
  have hsup_z₂ :
      (Finset.univ.sup' Finset.univ_nonempty
          fun i : Fin 2 ↦ ![w, 1 - w] i * (mayerObj remark1Obj z₂ i - ![0, 0] i)) =
        1 - w := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
    · fin_cases i
      · simp [remark1Obj, z₂, boxTraj, boxState_apply_zero]
        linarith
      · simp [remark1Obj, z₂, boxTraj, boxState_apply_zero]
        linarith
    · have h1_eq : 1 - w =
          ![w, 1 - w] 1 * (mayerObj remark1Obj z₂ 1 - ![0, 0] 1) := by
        simp [remark1Obj, z₂, boxTraj, boxState_apply_zero]
        linarith
      exact h1_eq.trans_le
        (Finset.le_sup'
          (fun i : Fin 2 ↦ ![w, 1 - w] i * (mayerObj remark1Obj z₂ i - ![0, 0] i))
          (Finset.mem_univ 1))
  rw [hsup_z₂] at hle
  have h1_le : (1 - w) * (3 - z.1 1 0) ≤ 1 - w := by
    have hsup1 : ![w, 1 - w] 1 * (mayerObj remark1Obj z 1 - ![0, 0] 1) ≤
        Finset.univ.sup' Finset.univ_nonempty
          fun i : Fin 2 ↦ ![w, 1 - w] i * (mayerObj remark1Obj z i - ![0, 0] i) :=
      Finset.le_sup'
        (fun i : Fin 2 ↦ ![w, 1 - w] i * (mayerObj remark1Obj z i - ![0, 0] i))
        (Finset.mem_univ 1)
    have h1 := hsup1.trans hle
    simpa [mayerObj_apply, remark1Obj, htf] using h1
  have h1w_pos : 0 < 1 - w := by linarith
  have hz1_ge : 2 ≤ z.1 1 0 := by nlinarith
  have hz1_eq : z.1 1 0 = 2 := le_antisymm hhi hz1_ge
  obtain ⟨hstate, hctrl⟩ := boxFeasibleSet_unique_upper hz hz1_eq
  refine ⟨hstate, hctrl, htf, ?_⟩
  ext i
  fin_cases i
  · simp [mayerObj_apply, remark1Obj, htf, hz1_eq, z₂, boxTraj, boxState_apply_zero]
  · simp [mayerObj_apply, remark1Obj, htf, hz1_eq, z₂, boxTraj, boxState_apply_zero]

/-- **Counterexample to the "bijection" wording in Remark 1 (`\label{rem:surjection}`,
`arXiv:2301.13327`, lines 231–234)**:
on the non-degenerate `undelayedFeasibleSet` `X` with $\dot x(t) = u(t)$, $x(0) = 0$, $t_f = 1$,
$u(t) \in [1, 2]$, competing strictly positive objectives $\varphi_1 = 1 + x(1)$ and
$\varphi_2 = 3 - x(1)$, and utopian vector $\beta^* = (0, 0)$, the distinct positive simplex
weights $w_1 = (1/8, 7/8)$ and $w_2 = (1/4, 3/4)$ in `[0, w₀] = [0, 1/4]` both share the same
unique Pareto-efficient minimizer $z_2 = (t \mapsto 2t, t \mapsto 2, 1)$ (uniquely determined in
$W^{1,\infty}(0, 1) \times L^\infty(0, 1) \times \mathbb{R}_+$ and in objective value). -/
theorem remark1_weights_not_injective :
    ∃ (t_f_max : ℝ)
      (f₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (x_init : EuclideanSpace ℝ (Fin 1))
      (θ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → Fin 1 → ℝ)
      (C : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → Fin 2 → ℝ)
      (φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (βStar w₁ w₂ : Fin 2 → ℝ)
      (z₁ z₂ : Trajectory 1 1),
      let X := undelayedFeasibleSet t_f_max f₀ x_init θ (fun _ _ _ ↦ Fin.elim0) C
        (fun _ _ ↦ Fin.elim0)
      0 < t_f_max ∧
      z₁ ∈ X ∧ z₂ ∈ X ∧ z₁ ≠ z₂ ∧
      (∀ z ∈ X, ∀ i : Fin 2, βStar i < mayerObj φ z i) ∧
      w₁ ∈ Multiobjective.posSimplexSet (Fin 2) ∧
      w₂ ∈ Multiobjective.posSimplexSet (Fin 2) ∧
      w₁ ≠ w₂ ∧
      Multiobjective.IsEfficient X (mayerObj φ) z₂ ∧
      IsMinOn (utopiaChebyshevScalarObj φ βStar w₁) X z₂ ∧
      IsMinOn (utopiaChebyshevScalarObj φ βStar w₂) X z₂ ∧
      (∀ z ∈ X, IsMinOn (utopiaChebyshevScalarObj φ βStar w₁) X z →
        Set.EqOn z.1 z₂.1 (Icc 0 z₂.2.2) ∧
          z.2.1 =ᵐ[volume.restrict (Icc 0 z₂.2.2)] z₂.2.1 ∧
          z.2.2 = z₂.2.2 ∧
          mayerObj φ z = mayerObj φ z₂) ∧
      (∀ z ∈ X, IsMinOn (utopiaChebyshevScalarObj φ βStar w₂) X z →
        Set.EqOn z.1 z₂.1 (Icc 0 z₂.2.2) ∧
          z.2.1 =ᵐ[volume.restrict (Icc 0 z₂.2.2)] z₂.2.1 ∧
          z.2.2 = z₂.2.2 ∧
          mayerObj φ z = mayerObj φ z₂) := by
  let βStar : Fin 2 → ℝ := ![0, 0]
  let w₁ : Fin 2 → ℝ := ![1 / 8, 1 - 1 / 8]
  let w₂ : Fin 2 → ℝ := ![1 / 4, 1 - 1 / 4]
  let z₁ : Trajectory 1 1 := boxTraj 1
  let z₂ : Trajectory 1 1 := boxTraj 2
  have hz₁ : z₁ ∈ boxFeasibleSet 1 2 := boxTraj_mem_boxFeasibleSet le_rfl (by norm_num)
  have hz₂ : z₂ ∈ boxFeasibleSet 1 2 := boxTraj_mem_boxFeasibleSet (by norm_num) le_rfl
  have hne_z : z₁ ≠ z₂ := by
    intro hEq
    have hval := congrArg (fun z : Trajectory 1 1 ↦ z.1 1 0) hEq
    simp [z₁, z₂, boxTraj, boxState_apply_zero] at hval
  have hw₁_mem : w₁ ∈ Multiobjective.posSimplexSet (Fin 2) := by
    rw [Multiobjective.mem_posSimplexSet_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [w₁]
    · simp [w₁, Fin.sum_univ_two]
  have hw₂_mem : w₂ ∈ Multiobjective.posSimplexSet (Fin 2) := by
    rw [Multiobjective.mem_posSimplexSet_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [w₂]
    · simp [w₂, Fin.sum_univ_two]
  have hw_ne : w₁ ≠ w₂ := by
    intro hEq
    have h0 := congrArg (fun w : Fin 2 → ℝ ↦ w 0) hEq
    norm_num [w₁, w₂] at h0
  obtain ⟨hmin₁, huniq₁⟩ := remark1_unique_min_at_boundary (w := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨hmin₂, huniq₂⟩ := remark1_unique_min_at_boundary (w := 1 / 4) (by norm_num) le_rfl
  refine ⟨1, fun _ u _ ↦ u, 0, fun _ _ t_f ↦ ![t_f - 1], fun _ u _ ↦ ![1 - u 0, u 0 - 2],
    remark1Obj, βStar, w₁, w₂, z₁, z₂, zero_lt_one, hz₁, hz₂, hne_z, ?_,
    hw₁_mem, hw₂_mem, hw_ne, ?_, hmin₁, hmin₂, huniq₁, huniq₂⟩
  · intro z hz i
    obtain ⟨htf, hlo, hhi⟩ := boxFeasibleSet_state_bounds hz
    fin_cases i <;> simp [remark1Obj, βStar, htf] <;> linarith
  · refine ⟨hz₂, fun z hz hlt ↦ ?_⟩
    obtain ⟨htf, _, hhi⟩ := boxFeasibleSet_state_bounds hz
    rw [Pi.lt_def] at hlt
    rcases hlt with ⟨hle, i, hi⟩
    have hle0 := hle 0
    have hle1 := hle 1
    simp only [mayerObj_apply, remark1Obj, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, htf, z₂, boxTraj, boxState_apply_zero] at hle0 hle1 hi
    fin_cases i
    · simp [boxState_apply_zero] at hi
      linarith
    · simp [boxState_apply_zero] at hi
      linarith

end Remark1

section Erratum2

private noncomputable def oscFun (w : ℝ) : ℝ :=
  if w = 0 then 0 else w ^ 4 * (2 + Real.sin (1 / w))

private noncomputable def oscDeriv (w : ℝ) : ℝ :=
  if w = 0 then 0 else 4 * w ^ 3 * (2 + Real.sin (1 / w)) - w ^ 2 * Real.cos (1 / w)

private lemma oscFun_zero : oscFun 0 = 0 := ite_eq_left rfl

private lemma oscFun_of_ne {w : ℝ} (hw : w ≠ 0) :
    oscFun w = w ^ 4 * (2 + Real.sin (1 / w)) := ite_eq_right hw

private lemma oscDeriv_zero : oscDeriv 0 = 0 := ite_eq_left rfl

private lemma oscDeriv_of_ne {w : ℝ} (hw : w ≠ 0) :
    oscDeriv w = 4 * w ^ 3 * (2 + Real.sin (1 / w)) - w ^ 2 * Real.cos (1 / w) := ite_eq_right hw

private lemma oscFun_pos_of_ne {w : ℝ} (hw : w ≠ 0) : 0 < oscFun w := by
  rw [oscFun_of_ne hw]
  have hsin : -1 ≤ Real.sin (1 / w) := Real.neg_one_le_sin (1 / w)
  have hw4 : 0 < w ^ 4 := by positivity
  nlinarith

private lemma hasDerivAt_oscFun_of_ne {w : ℝ} (hw : w ≠ 0) :
    HasDerivAt oscFun (oscDeriv w) w := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * w ^ 3) w := by
    simpa using hasDerivAt_pow 4 w
  have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x) (-(1 / w ^ 2)) w := by
    simpa [one_div] using hasDerivAt_inv hw
  have hsin : HasDerivAt (fun x : ℝ ↦ 2 + Real.sin (1 / x))
      (Real.cos (1 / w) * (-(1 / w ^ 2))) w :=
    ((Real.hasDerivAt_sin (1 / w)).comp w hinv).const_add 2
  have hprod :
      HasDerivAt (fun x : ℝ ↦ x ^ 4 * (2 + Real.sin (1 / x)))
        (4 * w ^ 3 * (2 + Real.sin (1 / w)) +
          w ^ 4 * (Real.cos (1 / w) * (-(1 / w ^ 2)))) w :=
    h1.mul hsin
  have hval :
      4 * w ^ 3 * (2 + Real.sin (1 / w)) +
          w ^ 4 * (Real.cos (1 / w) * (-(1 / w ^ 2))) =
        oscDeriv w := by
    rw [oscDeriv_of_ne hw]
    field_simp [hw]
    ring
  rw [hval] at hprod
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hw] with x hx
  exact oscFun_of_ne hx

private lemma hasDerivAt_oscFun_zero : HasDerivAt oscFun (oscDeriv 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, oscFun_zero, oscDeriv_zero]
  refine squeeze_zero_norm (a := fun t : ℝ ↦ 3 * |t| ^ 3) ?_ ?_
  · intro t
    by_cases ht : t = 0
    · simp [ht]
    · rw [zero_add, smul_eq_mul, oscFun_of_ne ht, sub_zero, Real.norm_eq_abs]
      have hdiv : t⁻¹ * (t ^ 4 * (2 + Real.sin (1 / t))) = t ^ 3 * (2 + Real.sin (1 / t)) := by
        field_simp [ht]
      rw [hdiv, abs_mul, abs_pow]
      have hsin1 : |Real.sin (1 / t)| ≤ 1 := Real.abs_sin_le_one (1 / t)
      have h2 : |(2 : ℝ)| = 2 := by norm_num
      have habs2 : |2 + Real.sin (1 / t)| ≤ 3 := by
        calc |2 + Real.sin (1 / t)| ≤ |(2 : ℝ)| + |Real.sin (1 / t)| := abs_add_le _ _
          _ ≤ 3 := by linarith
      have hnonneg : 0 ≤ |t| ^ 3 := pow_nonneg (abs_nonneg t) 3
      calc |t| ^ 3 * |2 + Real.sin (1 / t)| ≤ |t| ^ 3 * 3 :=
            mul_le_mul_of_nonneg_left habs2 hnonneg
        _ = 3 * |t| ^ 3 := by ring
  · have ht0 : Tendsto (fun t : ℝ ↦ 3 * |t| ^ 3) (𝓝[≠] 0) (𝓝 (3 * |(0 : ℝ)| ^ 3)) :=
      ((continuous_abs.pow 3).const_mul 3).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using ht0

private lemma hasDerivAt_oscFun (w : ℝ) : HasDerivAt oscFun (oscDeriv w) w := by
  by_cases hw : w = 0
  · subst hw; exact hasDerivAt_oscFun_zero
  · exact hasDerivAt_oscFun_of_ne hw

private lemma continuous_oscDeriv : Continuous oscDeriv := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [ContinuousAt, oscDeriv_zero]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (g := fun x : ℝ ↦ 12 * |x| ^ 3 + |x| ^ 2)
      (fun _ ↦ norm_nonneg _) ?_ ?_
    · intro x
      rw [Real.norm_eq_abs]
      by_cases hx : x = 0
      · simp [hx, oscDeriv_zero]
      · rw [oscDeriv_of_ne hx]
        have hsin1 : |Real.sin (1 / x)| ≤ 1 := Real.abs_sin_le_one (1 / x)
        have hsin : |2 + Real.sin (1 / x)| ≤ 3 := by
          calc |2 + Real.sin (1 / x)| ≤ |(2 : ℝ)| + |Real.sin (1 / x)| := abs_add_le _ _
            _ ≤ 3 := by
              have h2 : |(2 : ℝ)| = 2 := by norm_num
              linarith
        have hcos : |Real.cos (1 / x)| ≤ 1 := Real.abs_cos_le_one (1 / x)
        calc |4 * x ^ 3 * (2 + Real.sin (1 / x)) - x ^ 2 * Real.cos (1 / x)|
            ≤ |4 * x ^ 3 * (2 + Real.sin (1 / x))| + |x ^ 2 * Real.cos (1 / x)| :=
              abs_sub _ _
          _ = 4 * |x| ^ 3 * |2 + Real.sin (1 / x)| + |x| ^ 2 * |Real.cos (1 / x)| := by
              simp only [abs_mul, abs_pow, Nat.abs_ofNat]
          _ ≤ 4 * |x| ^ 3 * 3 + |x| ^ 2 * 1 := by
              gcongr
          _ = 12 * |x| ^ 3 + |x| ^ 2 := by ring
    · have hlim :
          Tendsto (fun x : ℝ ↦ 12 * |x| ^ 3 + |x| ^ 2) (𝓝 0)
            (𝓝 (12 * |(0 : ℝ)| ^ 3 + |(0 : ℝ)| ^ 2)) :=
        (((continuous_abs.pow 3).const_mul 12).add (continuous_abs.pow 2)).continuousAt.tendsto
      simpa using hlim
  · have hcont_ne :
        ContinuousAt
          (fun x : ℝ ↦ 4 * x ^ 3 * (2 + Real.sin (1 / x)) - x ^ 2 * Real.cos (1 / x)) w := by
      have hinv : ContinuousAt (fun x : ℝ ↦ 1 / x) w :=
        continuousAt_const.div continuousAt_id hw
      exact (((continuousAt_id.pow 3).const_mul 4).mul
        (continuousAt_const.add (Real.continuous_sin.continuousAt.comp hinv))).sub
        ((continuousAt_id.pow 2).mul (Real.continuous_cos.continuousAt.comp hinv))
    refine hcont_ne.congr ?_
    filter_upwards [eventually_ne_nhds hw] with x hx
    exact (oscDeriv_of_ne hx).symm

private lemma contDiff_oscFun : ContDiff ℝ 1 oscFun := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun w ↦ (hasDerivAt_oscFun w).differentiableAt, ?_⟩
  have hderiv_eq : deriv oscFun = oscDeriv := funext fun w ↦ (hasDerivAt_oscFun w).deriv
  rw [hderiv_eq]
  exact continuous_oscDeriv

private lemma oscFun_strictLocalMin_Icc {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    IsStrictLocalMinOn oscFun (Icc a b) 0 := by
  refine ⟨⟨ha, hb⟩, 1, zero_lt_one, fun w hw hne ↦ ?_⟩
  rw [oscFun_zero]
  exact oscFun_pos_of_ne hne

private lemma sin_nat_mul_two_pi (k : ℕ) : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
  induction k with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add_two_pi, ih]

private lemma cos_nat_mul_two_pi (k : ℕ) : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
  induction k with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, Real.cos_add_two_pi, ih]

private lemma exists_right_neg_deriv_oscFun {δ : ℝ} (hδ : 0 < δ) :
    ∃ w ∈ Ioo (0 : ℝ) δ, deriv oscFun w < 0 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * Real.pi * δ) + 2)
  have hk_pos : (0 : ℝ) < k := by
    have : 0 < 1 / (2 * Real.pi * δ) + 2 := by positivity
    linarith
  have hk2 : (2 : ℝ) < k := by
    have : 0 < 1 / (2 * Real.pi * δ) := by positivity
    linarith
  let w : ℝ := 1 / (2 * Real.pi * k)
  have hw_pos : 0 < w := by
    dsimp [w]
    positivity
  have hw_lt : w < δ := by
    dsimp [w]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 / (2 * Real.pi * δ) < k := by linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  refine ⟨w, ⟨hw_pos, hw_lt⟩, ?_⟩
  rw [(hasDerivAt_oscFun w).deriv, oscDeriv_of_ne hw_pos.ne']
  have hinv : 1 / w = (k : ℝ) * (2 * Real.pi) := by
    dsimp [w]
    field_simp [hw_pos.ne', Real.pi_ne_zero, hk_pos.ne']
  rw [hinv, sin_nat_mul_two_pi, cos_nat_mul_two_pi]
  have hw_small : 8 * w < 1 := by
    dsimp [w]
    rw [mul_one_div, div_lt_one (by positivity)]
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    nlinarith
  have hw2_pos : 0 < w ^ 2 := sq_pos_of_pos hw_pos
  have hfac : 4 * w ^ 3 * (2 + 0) - w ^ 2 * 1 = w ^ 2 * (8 * w - 1) := by ring
  rw [hfac]
  nlinarith

/-- **Counterexample to Fact 1(i) (`\label{loc_min}`, `arXiv:2301.13327`, lines 432–442)**:
there exists a $C^1$ function $F : \mathbb{R} \to \mathbb{R}$ (namely
$F(w) = w^4(2 + \sin(1/w))$ for $w \neq 0$, $F(0) = 0$) whose interior point $0 \in (-1, 1)$
is a strict local minimizer of $F$ on $[-1, 1]$, yet for every $\delta > 0$ there exists
$w \in (0, \delta)$ with $F'(w) < 0$. -/
theorem erratum2_strictLocalMin_interior_oscillatory :
    ∃ F : ℝ → ℝ,
      ContDiff ℝ 1 F ∧
      IsStrictLocalMinOn F (Icc (-1) 1) 0 ∧
      ∀ δ > 0, ∃ w ∈ Ioo (0 : ℝ) δ, deriv F w < 0 :=
  ⟨oscFun, contDiff_oscFun, oscFun_strictLocalMin_Icc (by norm_num) (by norm_num),
    fun _ hδ ↦ exists_right_neg_deriv_oscFun hδ⟩

/-- **Counterexample to Fact 1(b) (`\label{loc_min}`, `arXiv:2301.13327`, lines 443–450)**:
the same $C^1$ function $F$ has its left endpoint $0 \in [0, 1]$ as a strict local minimizer of
$F$ on $[0, 1]$, yet $F'(0) = 0$ (both globally and within $[0, 1]$, refuting Fact 1(b)(i)) and
for every $\delta > 0$ there exists $w \in (0, \delta)$ with $F'(w) < 0$ (refuting
Fact 1(b)(ii)). -/
theorem erratum2_strictLocalMin_endpoint_oscillatory :
    ∃ F : ℝ → ℝ,
      ContDiff ℝ 1 F ∧
      IsStrictLocalMinOn F (Icc 0 1) 0 ∧
      deriv F 0 = 0 ∧
      HasDerivWithinAt F 0 (Icc 0 1) 0 ∧
      ∀ δ > 0, ∃ w ∈ Ioo (0 : ℝ) δ, deriv F w < 0 :=
  ⟨oscFun, contDiff_oscFun, oscFun_strictLocalMin_Icc le_rfl zero_le_one,
    (hasDerivAt_oscFun_zero.congr_deriv oscDeriv_zero).deriv,
    (hasDerivAt_oscFun_zero.congr_deriv oscDeriv_zero).hasDerivWithinAt,
    fun _ hδ ↦ exists_right_neg_deriv_oscFun hδ⟩

end Erratum2

section Erratum3

/-- **Counterexample to the sign-free interior Rayleigh control formula (`\eqref{gen_opt_cont1}`,
`arXiv:2301.13327`, lines 615–622)**:
when $\overline\lambda_3^w = \lambda_3 = -3 < 0$ and $\lambda_2 = 1$, both the stationary point
$u_{\mathrm{stat}} = -2\lambda_2 / \overline\lambda_3^w = 2/3 \in [-1, 1]$ and the clamped
candidate `rayleighInteriorControl (lam 1) (-3) = 1` belong to $[-1, 1]$ yet fail to minimize
$u \mapsto H(x, u, \lambda)$ over $[-1, 1]$ (since
$H(x, 2/3, \lambda) = H(x, -1, \lambda) + 25/3$ and $H(x, 1, \lambda) = H(x, -1, \lambda) + 8$). -/
theorem erratum3_rayleigh_negative_lambda3_counterexample
    (x : EuclideanSpace ℝ (Fin 3)) :
    let lam : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, -3]
    let uStat : ℝ := -2 * lam 1 / (-3)
    uStat ∈ Icc (-1 : ℝ) 1 ∧
      ¬ IsMinOn (fun u : ℝ ↦ rayleighHamiltonian x u lam) (Icc (-1 : ℝ) 1) uStat ∧
      rayleighInteriorControl (lam 1) (-3) ∈ Icc (-1 : ℝ) 1 ∧
      ¬ IsMinOn (fun u : ℝ ↦ rayleighHamiltonian x u lam) (Icc (-1 : ℝ) 1)
          (rayleighInteriorControl (lam 1) (-3)) := by
  intro lam uStat
  have hlam1 : lam 1 = 1 := by simp [lam]
  have hlam2 : lam 2 = -3 := by simp [lam]
  have huStat : uStat = 2 / 3 := by
    dsimp [uStat]
    rw [hlam1]
    norm_num
  have hctrl : rayleighInteriorControl (lam 1) (-3) = 1 := by
    rw [hlam1, rayleighInteriorControl_def]
    split_ifs <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [huStat]
    exact ⟨by norm_num, by norm_num⟩
  · rw [huStat]
    intro hmin
    have hle :
        rayleighHamiltonian x (2 / 3) lam ≤ rayleighHamiltonian x (-1) lam :=
      hmin ⟨le_rfl, by norm_num⟩
    simp only [rayleighHamiltonian_def, hlam1, hlam2] at hle
    linarith
  · rw [hctrl]
    exact ⟨by norm_num, le_rfl⟩
  · rw [hctrl]
    intro hmin
    have hle :
        rayleighHamiltonian x 1 lam ≤ rayleighHamiltonian x (-1) lam :=
      hmin ⟨le_rfl, by norm_num⟩
    simp only [rayleighHamiltonian_def, hlam1, hlam2] at hle
    linarith

end Erratum3

end Papers.arxiv_2301_13327
