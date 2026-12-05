module

/- Source paper attribution (adapted work):
   Adapted from: Ashutosh Bijalwan and José J Muñoz,
   "On the numerical stability of discretised Optimal Control Problems",
   arXiv:2302.02464 (v1), https://arxiv.org/abs/2302.02464v1,
   DOI: 10.1007/978-3-031-50000-8_13. Copyright (c) 2023 Ashutosh Bijalwan
   and José J Muñoz, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2302_02464.IndirectMethod

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First-Variation Stationarity and Autonomous Hamiltonian Conservation

Lean 4 formalization (under standard Lean axioms) of the variational derivation of the
Euler–Lagrange Hamiltonian boundary-value problem (HBVP) and autonomous control Hamiltonian
conservation in Section 2 ("Optimal Control Problem: Indirect Method") of Ashutosh Bijalwan and
José J Muñoz, *On the numerical stability of discretised Optimal Control Problems*
(`arXiv:2302.02464v1`).

Building on `Papers.arxiv_2302_02464.IndirectMethod`, this module establishes:

1. **Exact first variation of the augmented Lagrangian**: for any `C¹` state/costate pair
   `(x, λ)` and continuous control `u` on `[0, T]` (`0 ≤ T`), the directional derivative of
   `augmentedLagrangian` along smooth perturbations `(dx, du, dλ, dξ)`
   (`Papers.arxiv_2302_02464.hasDerivAt_augmentedLagrangian_perturbation`).
2. **Sufficiency and necessity of the Euler–Lagrange HBVP**: vanishing of the first variation at
   `ξ = -λ(0)` for every `IsContinuousHBVP` solution
   (`Papers.arxiv_2302_02464.hasDerivAt_augmentedLagrangian_perturbation_zero`), derivation of
   `IsContinuousHBVP` and `ξ = -λ(0)` from vanishing first variations on `[0, T]` with `0 < T`
   (`Papers.arxiv_2302_02464.isContinuousHBVP_and_initMultiplier_of_firstVariation_zero`), and
   their combined equivalence
   (`Papers.arxiv_2302_02464.isContinuousHBVP_and_initMultiplier_iff_firstVariation_zero`).
3. **Autonomous control Hamiltonian conservation**: vanishing time derivative and constancy of
   `controlHamiltonian` along solutions of `IsContinuousHBVP`
   (`Papers.arxiv_2302_02464.hasDerivAt_controlHamiltonian_zero`,
   `Papers.arxiv_2302_02464.controlHamiltonian_eq_const_of_isContinuousHBVP`) and joint
   non-vacuity (`Papers.arxiv_2302_02464.variationalStationarity_nonvacuity_witness`).

## Source correspondence

* First-order optimality derivation of the Euler–Lagrange HBVP (`\label{e:5}`,
  line 123–135): `Papers.arxiv_2302_02464.hasDerivAt_augmentedLagrangian_perturbation`,
  `Papers.arxiv_2302_02464.hasDerivAt_augmentedLagrangian_perturbation_zero`,
  `Papers.arxiv_2302_02464.isContinuousHBVP_and_initMultiplier_of_firstVariation_zero`,
  `Papers.arxiv_2302_02464.isContinuousHBVP_and_initMultiplier_iff_firstVariation_zero`.
* Autonomous control Hamiltonian conservation (line 123):
  `Papers.arxiv_2302_02464.hasDerivAt_controlHamiltonian_zero`,
  `Papers.arxiv_2302_02464.controlHamiltonian_eq_const_of_isContinuousHBVP`,
  `Papers.arxiv_2302_02464.variationalStationarity_nonvacuity_witness`.
-/

public section

namespace Papers.arxiv_2302_02464

/-! ### Private Continuity and Differentiation Helpers -/

section PrivateCalculus

private lemma continuousOn_dotProduct {k : ℕ} {X : Type*} [TopologicalSpace X]
    {s : Set X} {g h : X → Fin k → ℝ}
    (hg : ContinuousOn g s) (hh : ContinuousOn h s) :
    ContinuousOn (fun z ↦ dotProduct (g z) (h z)) s := by
  classical
  suffices ∀ u : Finset (Fin k), ContinuousOn (fun z ↦ ∑ i ∈ u, g z i * h z i) s by
    simpa only [dotProduct] using this Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuousOn_const (c := (0 : ℝ))
  | @insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (((continuous_apply a).comp_continuousOn hg).fun_mul
      ((continuous_apply a).comp_continuousOn hh)).fun_add ih

private lemma continuousOn_mulVec {k l : ℕ} {X : Type*} [TopologicalSpace X]
    {s : Set X} (M : Matrix (Fin l) (Fin k) ℝ) {g : X → Fin k → ℝ}
    (hg : ContinuousOn g s) :
    ContinuousOn (fun z ↦ M.mulVec (g z)) s := by
  rw [continuousOn_pi]
  intro i
  simp only [Matrix.mulVec]
  exact continuousOn_dotProduct (continuousOn_const (c := M i)) hg

private lemma continuousOn_quadraticRunningCost {d m : ℕ} {X : Type*} [TopologicalSpace X]
    {s : Set X} (R : Matrix (Fin d) (Fin d) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (x_t : Fin d → ℝ) (α : ℝ) {g : X → Fin d → ℝ} {h : X → Fin m → ℝ}
    (hg : ContinuousOn g s) (hh : ContinuousOn h s) :
    ContinuousOn (fun z ↦ quadraticRunningCost R Q x_t α (g z) (h z)) s := by
  simp_rw [quadraticRunningCost_def]
  have hsub : ContinuousOn (fun z ↦ g z - x_t) s :=
    hg.fun_sub (continuousOn_const (c := x_t))
  exact ((continuousOn_const (c := (1 / 2 : ℝ))).fun_mul
    (continuousOn_dotProduct hsub (continuousOn_mulVec R hsub))).fun_add
    ((continuousOn_const (c := α / 2)).fun_mul
      (continuousOn_dotProduct hh (continuousOn_mulVec Q hh)))

private lemma hasDerivAt_dotProduct {k : ℕ} {g h : ℝ → Fin k → ℝ}
    {g' h' : Fin k → ℝ} {t : ℝ}
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s ↦ dotProduct (g s) (h s))
      (dotProduct g' (h t) + dotProduct (g t) h') t := by
  have hg_i := hasDerivAt_pi.mp hg
  have hh_i := hasDerivAt_pi.mp hh
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ ↦ (hg_i i).fun_mul (hh_i i)

private noncomputable abbrev coordProj {k : ℕ} (i : Fin k) : (Fin k → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i

private noncomputable def dotProductLeftCLM {k : ℕ} (p : Fin k → ℝ) : (Fin k → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin k, p i • coordProj i

private lemma dotProductLeftCLM_apply {k : ℕ} (p v : Fin k → ℝ) :
    dotProductLeftCLM p v = dotProduct p v := by
  simp only [dotProductLeftCLM, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, dotProduct]

private noncomputable def mulVecCLM {k l : ℕ} (M : Matrix (Fin l) (Fin k) ℝ) :
    (Fin k → ℝ) →L[ℝ] (Fin l → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ dotProductLeftCLM (M i)

private lemma mulVecCLM_apply {k l : ℕ} (M : Matrix (Fin l) (Fin k) ℝ) (v : Fin k → ℝ) :
    mulVecCLM M v = M.mulVec v := by
  ext i
  simp only [mulVecCLM, ContinuousLinearMap.pi_apply, dotProductLeftCLM_apply, Matrix.mulVec]

private lemma hasFDerivAt_dotProduct_fun {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g h : E → Fin k → ℝ} {g' h' : E →L[ℝ] Fin k → ℝ} {z : E}
    (hg : HasFDerivAt g g' z) (hh : HasFDerivAt h h' z) :
    HasFDerivAt (fun y ↦ dotProduct (g y) (h y))
      ((dotProductLeftCLM (g z)).comp h' + (dotProductLeftCLM (h z)).comp g') z := by
  simp only [dotProduct]
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin k, g y i * h y i)
      (∑ i : Fin k, ((g z i) • (coordProj i).comp h' + (h z i) • (coordProj i).comp g')) z := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hgi : HasFDerivAt (fun y ↦ g y i) ((coordProj i).comp g') z :=
      (coordProj i).hasFDerivAt.comp (𝕜 := ℝ) z hg
    have hhi : HasFDerivAt (fun y ↦ h y i) ((coordProj i).comp h') z :=
      (coordProj i).hasFDerivAt.comp (𝕜 := ℝ) z hh
    simpa only [add_comm] using hgi.fun_mul hhi
  convert hsum using 1
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply, dotProductLeftCLM_apply, sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib, dotProduct]

private noncomputable def halfQuadFormDerivCLM {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (c : ℝ) (x₀ x : Fin k → ℝ) : (Fin k → ℝ) →L[ℝ] ℝ :=
  (c / 2) • ((dotProductLeftCLM (x - x₀)).comp (mulVecCLM M) +
    dotProductLeftCLM (M.mulVec (x - x₀)))

private lemma halfQuadFormDerivCLM_apply {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (c : ℝ) (x₀ x v : Fin k → ℝ) :
    halfQuadFormDerivCLM M c x₀ x v =
      (c / 2) * (dotProduct (x - x₀) (M.mulVec v) + dotProduct (M.mulVec (x - x₀)) v) := by
  simp only [halfQuadFormDerivCLM, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    dotProductLeftCLM_apply, mulVecCLM_apply, smul_eq_mul]

private lemma hasFDerivAt_half_quadForm_sub {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (c : ℝ) (x₀ x : Fin k → ℝ) :
    HasFDerivAt (fun y ↦ (c / 2) * dotProduct (y - x₀) (M.mulVec (y - x₀)))
      (halfQuadFormDerivCLM M c x₀ x) x := by
  have hsub : HasFDerivAt (fun y : Fin k → ℝ ↦ y - x₀)
      (ContinuousLinearMap.id ℝ (Fin k → ℝ)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀
  have hmul : HasFDerivAt (fun y : Fin k → ℝ ↦ M.mulVec (y - x₀)) (mulVecCLM M) x := by
    have h1 := ((mulVecCLM M).hasFDerivAt).comp (𝕜 := ℝ) x hsub
    simpa only [Function.comp_def, mulVecCLM_apply, ContinuousLinearMap.comp_id] using h1
  have hdot := hasFDerivAt_dotProduct_fun hsub hmul
  simpa only [halfQuadFormDerivCLM, ContinuousLinearMap.comp_id] using hdot.const_mul (c / 2)

private lemma hasFDerivAt_quadraticRunningCost_state {d m : ℕ}
    (R : Matrix (Fin d) (Fin d) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (x_t : Fin d → ℝ) (α : ℝ) (x : Fin d → ℝ) (u : Fin m → ℝ) :
    HasFDerivAt (fun y ↦ quadraticRunningCost R Q x_t α y u)
      (halfQuadFormDerivCLM R 1 x_t x) x := by
  simp_rw [quadraticRunningCost_def]
  exact (hasFDerivAt_half_quadForm_sub R 1 x_t x).add_const ((α / 2) * dotProduct u (Q.mulVec u))

private lemma hasFDerivAt_quadraticRunningCost_control {d m : ℕ}
    (R : Matrix (Fin d) (Fin d) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (x_t : Fin d → ℝ) (α : ℝ) (x : Fin d → ℝ) (u : Fin m → ℝ) :
    HasFDerivAt (fun w ↦ quadraticRunningCost R Q x_t α x w)
      (halfQuadFormDerivCLM Q α 0 u) u := by
  simp_rw [quadraticRunningCost_def]
  have hq0 := hasFDerivAt_half_quadForm_sub Q α 0 u
  simp only [sub_zero] at hq0
  exact hq0.const_add ((1 / 2 : ℝ) * dotProduct (x - x_t) (R.mulVec (x - x_t)))

private lemma hasFDerivAt_partial_fst {d m : ℕ}
    {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)}
    {x₀ : Fin d → ℝ} {u₀ : Fin m → ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x₀, u₀)) :
    HasFDerivAt (fun y : Fin d → ℝ ↦ f y u₀)
      ((fderiv ℝ (Function.uncurry f) (x₀, u₀)).comp
        (ContinuousLinearMap.inl ℝ (Fin d → ℝ) (Fin m → ℝ))) x₀ := by
  have h1 : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (x₀, u₀))
      ((fun y : Fin d → ℝ ↦ (y, u₀)) x₀) := hf.hasFDerivAt
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using
    HasFDerivAt.comp x₀ h1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) x₀ u₀)

private lemma hasFDerivAt_partial_snd {d m : ℕ}
    {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)}
    {x₀ : Fin d → ℝ} {u₀ : Fin m → ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x₀, u₀)) :
    HasFDerivAt (fun w : Fin m → ℝ ↦ f x₀ w)
      ((fderiv ℝ (Function.uncurry f) (x₀, u₀)).comp
        (ContinuousLinearMap.inr ℝ (Fin d → ℝ) (Fin m → ℝ))) u₀ := by
  have h1 : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (x₀, u₀))
      ((fun w : Fin m → ℝ ↦ (x₀, w)) u₀) := hf.hasFDerivAt
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using
    HasFDerivAt.comp u₀ h1 (hasFDerivAt_prodMk_right (𝕜 := ℝ) x₀ u₀)

private lemma fderiv_uncurry_decomp {d m : ℕ}
    {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)}
    {x₀ : Fin d → ℝ} {u₀ : Fin m → ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x₀, u₀))
    (dx₀ : Fin d → ℝ) (du₀ : Fin m → ℝ) :
    fderiv ℝ (Function.uncurry f) (x₀, u₀) (dx₀, du₀) =
      fderiv ℝ (fun y ↦ f y u₀) x₀ dx₀ + fderiv ℝ (fun w ↦ f x₀ w) u₀ du₀ := by
  rw [(hasFDerivAt_partial_fst hf).fderiv, (hasFDerivAt_partial_snd hf).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← map_add]
  congr 1
  ext <;> simp

private lemma hasDerivAt_quadraticRunningCost_along {d m : ℕ}
    (R : Matrix (Fin d) (Fin d) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (x_t : Fin d → ℝ) (α : ℝ) {x : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ}
    {x' : Fin d → ℝ} {u' : Fin m → ℝ} {t : ℝ}
    (hx : HasDerivAt x x' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ quadraticRunningCost R Q x_t α (x s) (u s))
      (fderiv ℝ (fun y ↦ quadraticRunningCost R Q x_t α y (u t)) (x t) x' +
        fderiv ℝ (fun w ↦ quadraticRunningCost R Q x_t α (x t) w) (u t) u') t := by
  simp_rw [quadraticRunningCost_def]
  have hsubx : HasDerivAt (fun s ↦ x s - x_t) x' t := hx.sub_const x_t
  have hmulx : HasDerivAt (fun s ↦ R.mulVec (x s - x_t)) (R.mulVec x') t := by
    have h1 := ((mulVecCLM R).hasFDerivAt).comp_hasDerivAt (𝕜 := ℝ) t hsubx
    simpa only [Function.comp_def, mulVecCLM_apply] using h1
  have hdotx := hasDerivAt_dotProduct hsubx hmulx
  have hmulu : HasDerivAt (fun s ↦ Q.mulVec (u s)) (Q.mulVec u') t := by
    have h1 := ((mulVecCLM Q).hasFDerivAt).comp_hasDerivAt (𝕜 := ℝ) t hu
    simpa only [Function.comp_def, mulVecCLM_apply] using h1
  have hdotu := hasDerivAt_dotProduct hu hmulu
  have hqx := (hasFDerivAt_quadraticRunningCost_state R Q x_t α (x t) (u t)).fderiv
  have hqu := (hasFDerivAt_quadraticRunningCost_control R Q x_t α (x t) (u t)).fderiv
  simp_rw [quadraticRunningCost_def] at hqx hqu
  refine ((hdotx.const_mul (1 / 2 : ℝ)).fun_add (hdotu.const_mul (α / 2))).congr_deriv ?_
  rw [hqx, hqu, halfQuadFormDerivCLM_apply, halfQuadFormDerivCLM_apply, sub_zero,
    dotProduct_comm x' (R.mulVec (x t - x_t)), dotProduct_comm u' (Q.mulVec (u t))]
  ring

private lemma fderiv_controlHamiltonian_state_apply {d m : ℕ}
    (R : Matrix (Fin d) (Fin d) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (x_t : Fin d → ℝ) (α : ℝ) {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)}
    {x : Fin d → ℝ} {u : Fin m → ℝ} (lam : Fin d → ℝ)
    (hf : DifferentiableAt ℝ (fun y ↦ f y u) x) (v : Fin d → ℝ) :
    fderiv ℝ (fun y ↦ controlHamiltonian R Q x_t α f y u lam) x v =
      fderiv ℝ (fun y ↦ quadraticRunningCost R Q x_t α y u) x v +
        dotProduct lam (fderiv ℝ (fun y ↦ f y u) x v) := by
  have hq := hasFDerivAt_quadraticRunningCost_state R Q x_t α x u
  have hlf : HasFDerivAt (fun y ↦ dotProduct lam (f y u))
      ((dotProductLeftCLM lam).comp (fderiv ℝ (fun y ↦ f y u) x)) x := by
    simpa only [Function.comp_def, dotProductLeftCLM_apply] using
      ((dotProductLeftCLM lam).hasFDerivAt).comp (𝕜 := ℝ) x hf.hasFDerivAt
  simp_rw [controlHamiltonian_def]
  rw [(hq.fun_add hlf).fderiv, add_apply, hq.fderiv,
    ContinuousLinearMap.comp_apply, dotProductLeftCLM_apply]

private lemma fderiv_controlHamiltonian_control_apply {d m : ℕ}
    (R : Matrix (Fin d) (Fin d) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (x_t : Fin d → ℝ) (α : ℝ) {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)}
    (x : Fin d → ℝ) {u : Fin m → ℝ} (lam : Fin d → ℝ)
    (hf : DifferentiableAt ℝ (fun w ↦ f x w) u) (v : Fin m → ℝ) :
    fderiv ℝ (fun w ↦ controlHamiltonian R Q x_t α f x w lam) u v =
      fderiv ℝ (fun w ↦ quadraticRunningCost R Q x_t α x w) u v +
        dotProduct lam (fderiv ℝ (fun w ↦ f x w) u v) := by
  have hq := hasFDerivAt_quadraticRunningCost_control R Q x_t α x u
  have hlf : HasFDerivAt (fun w ↦ dotProduct lam (f x w))
      ((dotProductLeftCLM lam).comp (fderiv ℝ (fun w ↦ f x w) u)) u := by
    simpa only [Function.comp_def, dotProductLeftCLM_apply] using
      ((dotProductLeftCLM lam).hasFDerivAt).comp (𝕜 := ℝ) u hf.hasFDerivAt
  simp_rw [controlHamiltonian_def]
  rw [(hq.fun_add hlf).fderiv, add_apply, hq.fderiv,
    ContinuousLinearMap.comp_apply, dotProductLeftCLM_apply]

private lemma continuousOn_coordGrad_controlHamiltonian_state {d m : ℕ}
    (R : Matrix (Fin d) (Fin d) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (x_t : Fin d → ℝ) (α : ℝ) {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) {s : Set ℝ}
    {x : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ} {lam : ℝ → Fin d → ℝ}
    (hx : ContinuousOn x s) (hu : ContinuousOn u s) (hlam : ContinuousOn lam s) :
    ContinuousOn
      (fun t ↦ coordGrad (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t)) s := by
  have hf_diff : Differentiable ℝ (Function.uncurry f) := hf.differentiable one_ne_zero
  rw [continuousOn_pi]
  intro i
  let e : Fin d → ℝ := Pi.single i (1 : ℝ)
  have h_eq : ∀ t : ℝ,
      coordGrad (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t) i =
        (1 / 2 : ℝ) * (dotProduct (x t - x_t) (R.mulVec e) +
          dotProduct (R.mulVec (x t - x_t)) e) +
        dotProduct (lam t)
          (fderiv ℝ (Function.uncurry f) (x t, u t) (e, 0)) := fun t ↦ by
    have hfx := hasFDerivAt_partial_fst (hf_diff (x t, u t))
    rw [coordGrad_apply, fderiv_controlHamiltonian_state_apply R Q x_t α (lam t)
      hfx.differentiableAt (Pi.single i 1),
      (hasFDerivAt_quadraticRunningCost_state R Q x_t α (x t) (u t)).fderiv,
      halfQuadFormDerivCLM_apply, hfx.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]
  simp_rw [h_eq]
  have hx_sub : ContinuousOn (fun t ↦ x t - x_t) s := hx.fun_sub (continuousOn_const (c := x_t))
  have hq_cont : ContinuousOn (fun t ↦
      (1 / 2 : ℝ) * (dotProduct (x t - x_t) (R.mulVec e) +
        dotProduct (R.mulVec (x t - x_t)) e)) s :=
    (continuousOn_const (c := (1 / 2 : ℝ))).fun_mul
      ((continuousOn_dotProduct hx_sub (continuousOn_const (c := R.mulVec e))).fun_add
        (continuousOn_dotProduct (continuousOn_mulVec R hx_sub) (continuousOn_const (c := e))))
  have hdf_cont : ContinuousOn (fun t ↦
      fderiv ℝ (Function.uncurry f) (x t, u t) (e, (0 : Fin m → ℝ))) s :=
    ((hf.continuous_fderiv one_ne_zero).comp_continuousOn (hx.prodMk hu)).clm_apply
      (continuousOn_const (c := (e, (0 : Fin m → ℝ))))
  exact hq_cont.fun_add (continuousOn_dotProduct hlam hdf_cont)

private lemma continuousOn_coordGrad_controlHamiltonian_control {d m : ℕ}
    (R : Matrix (Fin d) (Fin d) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (x_t : Fin d → ℝ) (α : ℝ) {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) {s : Set ℝ}
    {x : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ} {lam : ℝ → Fin d → ℝ}
    (hx : ContinuousOn x s) (hu : ContinuousOn u s) (hlam : ContinuousOn lam s) :
    ContinuousOn
      (fun t ↦ coordGrad (fun w ↦ controlHamiltonian R Q x_t α f (x t) w (lam t)) (u t)) s := by
  have hf_diff : Differentiable ℝ (Function.uncurry f) := hf.differentiable one_ne_zero
  rw [continuousOn_pi]
  intro i
  let e : Fin m → ℝ := Pi.single i (1 : ℝ)
  have h_eq : ∀ t : ℝ,
      coordGrad (fun w ↦ controlHamiltonian R Q x_t α f (x t) w (lam t)) (u t) i =
        (α / 2) * (dotProduct (u t) (Q.mulVec e) +
          dotProduct (Q.mulVec (u t)) e) +
        dotProduct (lam t)
          (fderiv ℝ (Function.uncurry f) (x t, u t) (0, e)) := fun t ↦ by
    have hfu := hasFDerivAt_partial_snd (hf_diff (x t, u t))
    rw [coordGrad_apply, fderiv_controlHamiltonian_control_apply R Q x_t α (x t) (lam t)
      hfu.differentiableAt (Pi.single i 1),
      (hasFDerivAt_quadraticRunningCost_control R Q x_t α (x t) (u t)).fderiv,
      halfQuadFormDerivCLM_apply, sub_zero, hfu.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply]
  simp_rw [h_eq]
  have hq_cont : ContinuousOn (fun t ↦
      (α / 2) * (dotProduct (u t) (Q.mulVec e) +
        dotProduct (Q.mulVec (u t)) e)) s :=
    (continuousOn_const (c := α / 2)).fun_mul
      ((continuousOn_dotProduct hu (continuousOn_const (c := Q.mulVec e))).fun_add
        (continuousOn_dotProduct (continuousOn_mulVec Q hu) (continuousOn_const (c := e))))
  have hdf_cont : ContinuousOn (fun t ↦
      fderiv ℝ (Function.uncurry f) (x t, u t) ((0 : Fin d → ℝ), e)) s :=
    ((hf.continuous_fderiv one_ne_zero).comp_continuousOn (hx.prodMk hu)).clm_apply
      (continuousOn_const (c := ((0 : Fin d → ℝ), e)))
  exact hq_cont.fun_add (continuousOn_dotProduct hlam hdf_cont)

end PrivateCalculus

/-! ### General First Variation of the Augmented Lagrangian -/

section FirstVariation

private noncomputable def lagrangianPerturbIntegrand {d m : ℕ}
    (R : Matrix (Fin d) (Fin d) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (x_t : Fin d → ℝ) (α : ℝ) (f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ))
    (x x' dx dx' : ℝ → Fin d → ℝ)
    (u du : ℝ → Fin m → ℝ) (lam dlam : ℝ → Fin d → ℝ) (ε t : ℝ) : ℝ :=
  quadraticRunningCost R Q x_t α (x t + ε • dx t) (u t + ε • du t) +
    dotProduct (lam t + ε • dlam t)
      (f (x t + ε • dx t) (u t + ε • du t) - (x' t + ε • dx' t))

private noncomputable def lagrangianPerturbIntegrandDeriv {d m : ℕ}
    (R : Matrix (Fin d) (Fin d) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (x_t : Fin d → ℝ) (α : ℝ) (f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ))
    (x x' dx dx' : ℝ → Fin d → ℝ) (u du : ℝ → Fin m → ℝ)
    (lam dlam : ℝ → Fin d → ℝ) (ε t : ℝ) : ℝ :=
  (fderiv ℝ (fun y ↦ quadraticRunningCost R Q x_t α y (u t + ε • du t))
      (x t + ε • dx t) (dx t) +
    fderiv ℝ (fun w ↦ quadraticRunningCost R Q x_t α (x t + ε • dx t) w)
      (u t + ε • du t) (du t)) +
    (dotProduct (dlam t)
        (f (x t + ε • dx t) (u t + ε • du t) - (x' t + ε • dx' t)) +
      dotProduct (lam t + ε • dlam t)
        (fderiv ℝ (Function.uncurry f) (x t + ε • dx t, u t + ε • du t) (dx t, du t) - dx' t))

private lemma hasDerivAt_lagrangianPerturbIntegrand {d m : ℕ}
    (R : Matrix (Fin d) (Fin d) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (x_t : Fin d → ℝ) (α : ℝ) {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)}
    (hf_diff : Differentiable ℝ (Function.uncurry f))
    (x x' dx dx' : ℝ → Fin d → ℝ) (u du : ℝ → Fin m → ℝ)
    (lam dlam : ℝ → Fin d → ℝ) (t ε : ℝ) :
    HasDerivAt (fun s ↦ lagrangianPerturbIntegrand R Q x_t α f x x' dx dx' u du lam dlam s t)
      (lagrangianPerturbIntegrandDeriv R Q x_t α f x x' dx dx' u du lam dlam ε t) ε := by
  have hlin_x : HasDerivAt (fun s : ℝ ↦ x t + s • dx t) (dx t) ε := by
    simpa using ((hasDerivAt_id ε).smul_const (dx t)).const_add (x t)
  have hlin_u : HasDerivAt (fun s : ℝ ↦ u t + s • du t) (du t) ε := by
    simpa using ((hasDerivAt_id ε).smul_const (du t)).const_add (u t)
  have hlin_l : HasDerivAt (fun s : ℝ ↦ lam t + s • dlam t) (dlam t) ε := by
    simpa using ((hasDerivAt_id ε).smul_const (dlam t)).const_add (lam t)
  have hq_d := hasDerivAt_quadraticRunningCost_along R Q x_t α hlin_x hlin_u
  have hf_d : HasDerivAt (fun s : ℝ ↦ f (x t + s • dx t) (u t + s • du t))
      (fderiv ℝ (Function.uncurry f) (x t + ε • dx t, u t + ε • du t) (dx t, du t)) ε := by
    have hp := hlin_x.prodMk hlin_u
    exact (hf_diff (x t + ε • dx t, u t + ε • du t)).hasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) ε hp
  have hbase_d : HasDerivAt (fun s : ℝ ↦ x' t + s • dx' t) (dx' t) ε := by
    simpa using ((hasDerivAt_id ε).smul_const (dx' t)).const_add (x' t)
  have hdot_d := hasDerivAt_dotProduct hlin_l (hf_d.fun_sub hbase_d)
  exact hq_d.fun_add hdot_d

private lemma continuousOn_lagrangianPerturbIntegrandDeriv {d m : ℕ}
    (R : Matrix (Fin d) (Fin d) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (x_t : Fin d → ℝ) (α : ℝ) {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) {T : ℝ}
    {x x' dx dx' : ℝ → Fin d → ℝ} {u du : ℝ → Fin m → ℝ} {lam dlam : ℝ → Fin d → ℝ}
    (hx : ContinuousOn x (Set.Icc 0 T)) (hx' : ContinuousOn x' (Set.Icc 0 T))
    (hdx : ContinuousOn dx (Set.Icc 0 T)) (hdx' : ContinuousOn dx' (Set.Icc 0 T))
    (hu : ContinuousOn u (Set.Icc 0 T)) (hdu : ContinuousOn du (Set.Icc 0 T))
    (hlam : ContinuousOn lam (Set.Icc 0 T)) (hdlam : ContinuousOn dlam (Set.Icc 0 T)) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦
        lagrangianPerturbIntegrandDeriv R Q x_t α f x x' dx dx' u du lam dlam p.1 p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc 0 T) := by
  let K : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc 0 T
  have hmaps : Set.MapsTo Prod.snd K (Set.Icc 0 T) := fun _ hp ↦ hp.2
  have hp_x : ContinuousOn (fun p : ℝ × ℝ ↦ x p.2 + p.1 • dx p.2) K :=
    (hx.comp continuousOn_snd hmaps).fun_add
      (continuousOn_fst.fun_smul (hdx.comp continuousOn_snd hmaps))
  have hp_u : ContinuousOn (fun p : ℝ × ℝ ↦ u p.2 + p.1 • du p.2) K :=
    (hu.comp continuousOn_snd hmaps).fun_add
      (continuousOn_fst.fun_smul (hdu.comp continuousOn_snd hmaps))
  have hp_l : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.2 + p.1 • dlam p.2) K :=
    (hlam.comp continuousOn_snd hmaps).fun_add
      (continuousOn_fst.fun_smul (hdlam.comp continuousOn_snd hmaps))
  have hp_dx : ContinuousOn (fun p : ℝ × ℝ ↦ dx p.2) K := hdx.comp continuousOn_snd hmaps
  have hp_du : ContinuousOn (fun p : ℝ × ℝ ↦ du p.2) K := hdu.comp continuousOn_snd hmaps
  have hp_dl : ContinuousOn (fun p : ℝ × ℝ ↦ dlam p.2) K := hdlam.comp continuousOn_snd hmaps
  have hp_x' : ContinuousOn (fun p : ℝ × ℝ ↦ x' p.2) K := hx'.comp continuousOn_snd hmaps
  have hp_dx' : ContinuousOn (fun p : ℝ × ℝ ↦ dx' p.2) K := hdx'.comp continuousOn_snd hmaps
  have hqx_eq : ∀ p : ℝ × ℝ,
      fderiv ℝ (fun y ↦ quadraticRunningCost R Q x_t α y (u p.2 + p.1 • du p.2))
          (x p.2 + p.1 • dx p.2) (dx p.2) =
        (1 / 2 : ℝ) * (dotProduct (x p.2 + p.1 • dx p.2 - x_t) (R.mulVec (dx p.2)) +
          dotProduct (R.mulVec (x p.2 + p.1 • dx p.2 - x_t)) (dx p.2)) := fun p ↦ by
    rw [(hasFDerivAt_quadraticRunningCost_state R Q x_t α
      (x p.2 + p.1 • dx p.2) (u p.2 + p.1 • du p.2)).fderiv, halfQuadFormDerivCLM_apply]
  have hqu_eq : ∀ p : ℝ × ℝ,
      fderiv ℝ (fun w ↦ quadraticRunningCost R Q x_t α (x p.2 + p.1 • dx p.2) w)
          (u p.2 + p.1 • du p.2) (du p.2) =
        (α / 2) * (dotProduct (u p.2 + p.1 • du p.2) (Q.mulVec (du p.2)) +
          dotProduct (Q.mulVec (u p.2 + p.1 • du p.2)) (du p.2)) := fun p ↦ by
    rw [(hasFDerivAt_quadraticRunningCost_control R Q x_t α
      (x p.2 + p.1 • dx p.2) (u p.2 + p.1 • du p.2)).fderiv, halfQuadFormDerivCLM_apply, sub_zero]
  have hp_x_sub : ContinuousOn (fun p : ℝ × ℝ ↦ x p.2 + p.1 • dx p.2 - x_t) K :=
    hp_x.fun_sub (continuousOn_const (c := x_t))
  have hqx_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      fderiv ℝ (fun y ↦ quadraticRunningCost R Q x_t α y (u p.2 + p.1 • du p.2))
        (x p.2 + p.1 • dx p.2) (dx p.2)) K := by
    simp_rw [hqx_eq]
    exact (continuousOn_const (c := (1 / 2 : ℝ))).fun_mul
      ((continuousOn_dotProduct hp_x_sub (continuousOn_mulVec R hp_dx)).fun_add
        (continuousOn_dotProduct (continuousOn_mulVec R hp_x_sub) hp_dx))
  have hqu_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      fderiv ℝ (fun w ↦ quadraticRunningCost R Q x_t α (x p.2 + p.1 • dx p.2) w)
        (u p.2 + p.1 • du p.2) (du p.2)) K := by
    simp_rw [hqu_eq]
    exact (continuousOn_const (c := α / 2)).fun_mul
      ((continuousOn_dotProduct hp_u (continuousOn_mulVec Q hp_du)).fun_add
        (continuousOn_dotProduct (continuousOn_mulVec Q hp_u) hp_du))
  have hres_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      f (x p.2 + p.1 • dx p.2) (u p.2 + p.1 • du p.2) - (x' p.2 + p.1 • dx' p.2)) K :=
    (hf.continuous.comp_continuousOn (hp_x.prodMk hp_u)).fun_sub
      (hp_x'.fun_add (continuousOn_fst.fun_smul hp_dx'))
  have hdf_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      fderiv ℝ (Function.uncurry f) (x p.2 + p.1 • dx p.2, u p.2 + p.1 • du p.2)
        (dx p.2, du p.2)) K :=
    ((hf.continuous_fderiv one_ne_zero).comp_continuousOn (hp_x.prodMk hp_u)).clm_apply
      (hp_dx.prodMk hp_du)
  exact (hqx_cont.fun_add hqu_cont).fun_add
    ((continuousOn_dotProduct hp_dl hres_cont).fun_add
      (continuousOn_dotProduct hp_l (hdf_cont.fun_sub hp_dx')))

private lemma integral_lagrangianPerturbIntegrandDeriv_eq {d m : ℕ}
    (R : Matrix (Fin d) (Fin d) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (x_t : Fin d → ℝ) (α : ℝ) {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)}
    {T : ℝ} (hT : 0 ≤ T)
    {x x' lam lam' : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hx_cont : ContinuousOn x (Set.Icc 0 T)) (hx' : ContinuousOn x' (Set.Icc 0 T))
    (hu : ContinuousOn u (Set.Icc 0 T))
    (hlam : ∀ t ∈ Set.Icc 0 T, HasDerivAt lam (lam' t) t)
    (hlam' : ContinuousOn lam' (Set.Icc 0 T))
    {dx dx' : ℝ → Fin d → ℝ} (hdx : ∀ t ∈ Set.Icc 0 T, HasDerivAt dx (dx' t) t)
    (hdx' : ContinuousOn dx' (Set.Icc 0 T))
    {du : ℝ → Fin m → ℝ} (hdu : ContinuousOn du (Set.Icc 0 T))
    {dlam : ℝ → Fin d → ℝ} (hdlam : ContinuousOn dlam (Set.Icc 0 T)) :
    (∫ t in (0 : ℝ)..T,
        lagrangianPerturbIntegrandDeriv R Q x_t α f x x' dx dx' u du lam dlam 0 t) =
      (∫ t in (0 : ℝ)..T,
          (dotProduct (coordGrad (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t) +
              lam' t) (dx t) +
            dotProduct (coordGrad (fun w ↦ controlHamiltonian R Q x_t α f (x t) w (lam t)) (u t))
              (du t) +
            dotProduct (dlam t) (f (x t) (u t) - x' t))) -
        dotProduct (lam T) (dx T) + dotProduct (lam 0) (dx 0) := by
  have hf_diff : Differentiable ℝ (Function.uncurry f) := hf.differentiable one_ne_zero
  have hlam_cont : ContinuousOn lam (Set.Icc 0 T) := fun t ht ↦
    (hlam t ht).continuousAt.continuousWithinAt
  have hdx_cont : ContinuousOn dx (Set.Icc 0 T) := fun t ht ↦
    (hdx t ht).continuousAt.continuousWithinAt
  have hF'0_eq : ∀ t ∈ Set.Icc 0 T,
      lagrangianPerturbIntegrandDeriv R Q x_t α f x x' dx dx' u du lam dlam 0 t =
        (dotProduct (coordGrad (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t) +
            lam' t) (dx t) +
          dotProduct (coordGrad (fun w ↦ controlHamiltonian R Q x_t α f (x t) w (lam t)) (u t))
            (du t) +
          dotProduct (dlam t) (f (x t) (u t) - x' t)) -
        (dotProduct (lam' t) (dx t) + dotProduct (lam t) (dx' t)) := by
    intro t _
    have hfx_t := (hasFDerivAt_partial_fst (hf_diff (x t, u t))).differentiableAt
    have hfu_t := (hasFDerivAt_partial_snd (hf_diff (x t, u t))).differentiableAt
    have hdecomp := fderiv_uncurry_decomp (hf_diff (x t, u t)) (dx t) (du t)
    have hHx := fderiv_controlHamiltonian_state_apply R Q x_t α (lam t) hfx_t (dx t)
    have hHu := fderiv_controlHamiltonian_control_apply R Q x_t α (x t) (lam t) hfu_t (du t)
    have hgx := dotProduct_coordGrad
      (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t) (dx t)
    have hgu := dotProduct_coordGrad
      (fun w ↦ controlHamiltonian R Q x_t α f (x t) w (lam t)) (u t) (du t)
    simp only [lagrangianPerturbIntegrandDeriv, zero_smul, add_zero]
    rw [hdecomp]
    simp only [dotProduct_sub, dotProduct_add, add_dotProduct]
    linarith [hHx, hHu, hgx, hgu]
  have hmain_int : IntervalIntegrable (fun t ↦
      dotProduct (coordGrad (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t) +
          lam' t) (dx t) +
        dotProduct (coordGrad (fun w ↦ controlHamiltonian R Q x_t α f (x t) w (lam t)) (u t))
          (du t) +
        dotProduct (dlam t) (f (x t) (u t) - x' t)) MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT]
    have hgx_c := continuousOn_coordGrad_controlHamiltonian_state R Q x_t α hf hx_cont hu hlam_cont
    have hgu_c :=
      continuousOn_coordGrad_controlHamiltonian_control R Q x_t α hf hx_cont hu hlam_cont
    have hf_c := hf.continuous.comp_continuousOn (hx_cont.prodMk hu)
    exact ((continuousOn_dotProduct (hgx_c.fun_add hlam') hdx_cont).fun_add
      (continuousOn_dotProduct hgu_c hdu)).fun_add
      (continuousOn_dotProduct hdlam (hf_c.fun_sub hx'))
  have hprod_int : IntervalIntegrable
      (fun t ↦ dotProduct (lam' t) (dx t) + dotProduct (lam t) (dx' t))
      MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT]
    exact (continuousOn_dotProduct hlam' hdx_cont).fun_add (continuousOn_dotProduct hlam_cont hdx')
  have hprod_deriv : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt (fun s ↦ dotProduct (lam s) (dx s))
        (dotProduct (lam' t) (dx t) + dotProduct (lam t) (dx' t)) t := by
    rw [Set.uIcc_of_le hT]
    exact fun t ht ↦ hasDerivAt_dotProduct (hlam t ht) (hdx t ht)
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv hprod_int
  have hcongr :
      (∫ t in (0 : ℝ)..T,
          lagrangianPerturbIntegrandDeriv R Q x_t α f x x' dx dx' u du lam dlam 0 t) =
        ∫ t in (0 : ℝ)..T,
          ((dotProduct (coordGrad (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t) +
              lam' t) (dx t) +
            dotProduct (coordGrad (fun w ↦ controlHamiltonian R Q x_t α f (x t) w (lam t)) (u t))
              (du t) +
            dotProduct (dlam t) (f (x t) (u t) - x' t)) -
          (dotProduct (lam' t) (dx t) + dotProduct (lam t) (dx' t))) := by
    refine intervalIntegral.integral_congr ?_
    rw [Set.uIcc_of_le hT]
    exact fun t ht ↦ hF'0_eq t ht
  rw [hcongr, intervalIntegral.integral_sub hmain_int hprod_int, hibp]
  ring

/-- Exact first-variation formula for `Papers.arxiv_2302_02464.augmentedLagrangian` on `[0, T]`
(`0 ≤ T`): for any `C¹` state/costate pair `(x, lam)`, continuous control `u`, and `C¹` vector
field `f`, the directional derivative of
`ε ↦ augmentedLagrangian R Q x_t α f x_0 T (x + ε • dx) (u + ε • du) (lam + ε • dlam)`
`(xi + ε • dxi)` at `ε = 0` splits cleanly into the interior Euler–Lagrange residual integral plus
terminal and initial boundary pairings. -/
theorem hasDerivAt_augmentedLagrangian_perturbation {d m : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} {Q : Matrix (Fin m) (Fin m) ℝ}
    {x_t : Fin d → ℝ} {α : ℝ} {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)}
    {x_0 : Fin d → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {x x' lam lam' : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ} {xi : Fin d → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (x' t) t)
    (hx' : ContinuousOn x' (Set.Icc 0 T))
    (hu : ContinuousOn u (Set.Icc 0 T))
    (hlam : ∀ t ∈ Set.Icc 0 T, HasDerivAt lam (lam' t) t)
    (hlam' : ContinuousOn lam' (Set.Icc 0 T))
    {dx dx' : ℝ → Fin d → ℝ} (hdx : ∀ t ∈ Set.Icc 0 T, HasDerivAt dx (dx' t) t)
    (hdx' : ContinuousOn dx' (Set.Icc 0 T))
    {du : ℝ → Fin m → ℝ} (hdu : ContinuousOn du (Set.Icc 0 T))
    {dlam : ℝ → Fin d → ℝ} (hdlam : ContinuousOn dlam (Set.Icc 0 T))
    (dxi : Fin d → ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦
        augmentedLagrangian R Q x_t α f x_0 T
          (x + ε • dx) (u + ε • du) (lam + ε • dlam) (xi + ε • dxi))
      ((∫ t in (0 : ℝ)..T,
          (dotProduct (coordGrad (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t) +
              lam' t) (dx t) +
            dotProduct (coordGrad (fun w ↦ controlHamiltonian R Q x_t α f (x t) w (lam t)) (u t))
              (du t) +
            dotProduct (dlam t) (f (x t) (u t) - x' t))) -
        dotProduct (lam T) (dx T) +
        dotProduct (lam 0 + xi) (dx 0) +
        dotProduct dxi (x 0 - x_0))
      0 := by
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := fun t ht ↦
    (hx t ht).continuousAt.continuousWithinAt
  have hlam_cont : ContinuousOn lam (Set.Icc 0 T) := fun t ht ↦
    (hlam t ht).continuousAt.continuousWithinAt
  have hdx_cont : ContinuousOn dx (Set.Icc 0 T) := fun t ht ↦
    (hdx t ht).continuousAt.continuousWithinAt
  have hf_diff : Differentiable ℝ (Function.uncurry f) := hf.differentiable one_ne_zero
  have h_cont1 : ∀ ε : ℝ, ContinuousOn
      (fun t ↦ quadraticRunningCost R Q x_t α (x t + ε • dx t) (u t + ε • du t))
      (Set.Icc 0 T) := fun ε ↦
    continuousOn_quadraticRunningCost R Q x_t α
      (hx_cont.fun_add (hdx_cont.const_smul ε)) (hu.fun_add (hdu.const_smul ε))
  have h_cont2 : ∀ ε : ℝ, ContinuousOn
      (fun t ↦ dotProduct (lam t + ε • dlam t)
        (f (x t + ε • dx t) (u t + ε • du t) - (x' t + ε • dx' t)))
      (Set.Icc 0 T) := fun ε ↦ by
    have hfε := hf.continuous.comp_continuousOn
      ((hx_cont.fun_add (hdx_cont.const_smul ε)).prodMk (hu.fun_add (hdu.const_smul ε)))
    exact continuousOn_dotProduct (hlam_cont.fun_add (hdlam.const_smul ε))
      (hfε.fun_sub (hx'.fun_add (hdx'.const_smul ε)))
  have h_part1 : ∀ ε : ℝ, IntervalIntegrable
      (fun t ↦ quadraticRunningCost R Q x_t α (x t + ε • dx t) (u t + ε • du t))
      MeasureTheory.volume 0 T := fun ε ↦ by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hT]; exact h_cont1 ε
  have h_part2 : ∀ ε : ℝ, IntervalIntegrable
      (fun t ↦ dotProduct (lam t + ε • dlam t)
        (f (x t + ε • dx t) (u t + ε • du t) - (x' t + ε • dx' t)))
      MeasureTheory.volume 0 T := fun ε ↦ by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hT]; exact h_cont2 ε
  have hL_eq : ∀ ε : ℝ,
      augmentedLagrangian R Q x_t α f x_0 T
          (x + ε • dx) (u + ε • du) (lam + ε • dlam) (xi + ε • dxi) =
        (∫ t in (0 : ℝ)..T,
            lagrangianPerturbIntegrand R Q x_t α f x x' dx dx' u du lam dlam ε t) +
          dotProduct (xi + ε • dxi) (x 0 + ε • dx 0 - x_0) := fun ε ↦ by
    rw [augmentedLagrangian_def, quadraticObjective_def]
    have hderiv_eq :
        (∫ t in (0 : ℝ)..T,
            dotProduct ((lam + ε • dlam) t)
              (f ((x + ε • dx) t) ((u + ε • du) t) - deriv (x + ε • dx) t)) =
          ∫ t in (0 : ℝ)..T,
            dotProduct (lam t + ε • dlam t)
              (f (x t + ε • dx t) (u t + ε • du t) - (x' t + ε • dx' t)) := by
      refine intervalIntegral.integral_congr ?_
      rw [Set.uIcc_of_le hT]
      intro t ht
      have hdε : HasDerivAt (x + ε • dx) (x' t + ε • dx' t) t :=
        (hx t ht).add ((hdx t ht).const_smul ε)
      dsimp only
      simp only [Pi.add_apply, Pi.smul_apply, hdε.deriv]
    rw [hderiv_eq]
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [← intervalIntegral.integral_add (h_part1 ε) (h_part2 ε)]
    rfl
  have hF'_cont := continuousOn_lagrangianPerturbIntegrandDeriv R Q x_t α hf
    hx_cont hx' hdx_cont hdx' hu hdu hlam_cont hdlam
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont
  have hF_int_all : ∀ ε : ℝ, IntervalIntegrable
      (lagrangianPerturbIntegrand R Q x_t α f x x' dx dx' u du lam dlam ε)
      MeasureTheory.volume 0 T := fun ε ↦ by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hT]
    exact (h_cont1 ε).fun_add (h_cont2 ε)
  have hF'0_int : IntervalIntegrable
      (lagrangianPerturbIntegrandDeriv R Q x_t α f x x' dx dx' u du lam dlam 0)
      MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hT]
    have hinj : ContinuousOn (fun t : ℝ ↦ ((0 : ℝ), t)) (Set.Icc 0 T) :=
      (continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id
    have hmaps0 : Set.MapsTo (fun t : ℝ ↦ ((0 : ℝ), t)) (Set.Icc 0 T)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc 0 T) :=
      fun _ ht ↦ ⟨⟨by norm_num, by norm_num⟩, ht⟩
    exact (hF'_cont.comp hinj hmaps0).congr fun _ _ ↦ rfl
  have hparam := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := T) (s := Set.Icc (-1 : ℝ) 1) (x₀ := 0)
    (F := lagrangianPerturbIntegrand R Q x_t α f x x' dx dx' u du lam dlam)
    (F' := lagrangianPerturbIntegrandDeriv R Q x_t α f x x' dx dx' u du lam dlam)
    (bound := fun _ : ℝ ↦ M) (Icc_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun ε ↦ by
      rw [Set.uIoc_of_le hT]; exact (hF_int_all ε).1.aestronglyMeasurable)
    (hF_int_all 0)
    (by rw [Set.uIoc_of_le hT]; exact hF'0_int.1.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ht ε hε ↦ by
      rw [Set.uIoc_of_le hT] at ht
      exact hM (ε, t) ⟨hε, Set.Ioc_subset_Icc_self ht⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht ε _ ↦ by
      rw [Set.uIoc_of_le hT] at ht
      exact hasDerivAt_lagrangianPerturbIntegrand R Q x_t α hf_diff
        x x' dx dx' u du lam dlam t ε)).2
  have hint_F'0 := integral_lagrangianPerturbIntegrandDeriv_eq R Q x_t α hT hf
    hx_cont hx' hu hlam hlam' hdx hdx' hdu hdlam
  have hbnd : HasDerivAt
      (fun ε : ℝ ↦ dotProduct (xi + ε • dxi) (x 0 + ε • dx 0 - x_0))
      (dotProduct dxi (x 0 - x_0) + dotProduct xi (dx 0)) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ xi + ε • dxi) dxi 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dxi).const_add xi
    have h2 : HasDerivAt (fun ε : ℝ ↦ x 0 + ε • dx 0 - x_0) (dx 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (dx 0)).const_add (x 0)).sub_const x_0
    simpa only [zero_smul, add_zero] using hasDerivAt_dotProduct h1 h2
  have hsum : HasDerivAt
      (fun ε : ℝ ↦
        (∫ t in (0 : ℝ)..T,
            lagrangianPerturbIntegrand R Q x_t α f x x' dx dx' u du lam dlam ε t) +
          dotProduct (xi + ε • dxi) (x 0 + ε • dx 0 - x_0))
      ((∫ t in (0 : ℝ)..T,
          (dotProduct (coordGrad (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t) +
              lam' t) (dx t) +
            dotProduct (coordGrad (fun w ↦ controlHamiltonian R Q x_t α f (x t) w (lam t)) (u t))
              (du t) +
            dotProduct (dlam t) (f (x t) (u t) - x' t))) -
        dotProduct (lam T) (dx T) +
        dotProduct (lam 0 + xi) (dx 0) +
        dotProduct dxi (x 0 - x_0)) 0 := by
    refine (hparam.fun_add hbnd).congr_deriv ?_
    rw [hint_F'0, add_dotProduct]
    ring
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall hL_eq)

/-- First-variation stationarity of `Papers.arxiv_2302_02464.augmentedLagrangian`: if
`(x, u, lam)` solves `Papers.arxiv_2302_02464.IsContinuousHBVP` on `[0, T]` (`0 ≤ T`) with
initial multiplier `xi = -lam 0` and `C¹` vector field `f`, then for every perturbation
`(dx, du, dlam, dxi)` with `C¹` state variation `dx` and continuous `(du, dlam)` on `[0, T]`, the
directional derivative of
`ε ↦ augmentedLagrangian R Q x_t α f x_0 T (x + ε • dx) (u + ε • du) (lam + ε • dlam)`
`(xi + ε • dxi)` at `ε = 0` vanishes. -/
theorem hasDerivAt_augmentedLagrangian_perturbation_zero {d m : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} {Q : Matrix (Fin m) (Fin m) ℝ}
    {x_t : Fin d → ℝ} {α : ℝ} {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)}
    {x_0 : Fin d → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ} {lam : ℝ → Fin d → ℝ} {xi : Fin d → ℝ}
    (hHBVP : IsContinuousHBVP R Q x_t α f x_0 T x u lam)
    (hxi : xi = -lam 0) (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hu : ContinuousOn u (Set.Icc 0 T))
    {dx dx' : ℝ → Fin d → ℝ} (hdx : ∀ t ∈ Set.Icc 0 T, HasDerivAt dx (dx' t) t)
    (hdx' : ContinuousOn dx' (Set.Icc 0 T))
    {du : ℝ → Fin m → ℝ} (hdu : ContinuousOn du (Set.Icc 0 T))
    {dlam : ℝ → Fin d → ℝ} (hdlam : ContinuousOn dlam (Set.Icc 0 T))
    (dxi : Fin d → ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦
        augmentedLagrangian R Q x_t α f x_0 T
          (x + ε • dx) (u + ε • du) (lam + ε • dlam) (xi + ε • dxi))
      0 0 := by
  have hxIVP := hHBVP.isStateIVP
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := fun t ht ↦
    (hxIVP.hasDerivAt ht).continuousAt.continuousWithinAt
  have hlam_cont : ContinuousOn lam (Set.Icc 0 T) := fun t ht ↦
    (hHBVP.hasDerivAt_adjoint ht).continuousAt.continuousWithinAt
  have hx' : ContinuousOn (fun t ↦ f (x t) (u t)) (Set.Icc 0 T) :=
    hf.continuous.comp_continuousOn (hx_cont.prodMk hu)
  have hlam' : ContinuousOn
      (fun t ↦ -coordGrad (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t))
      (Set.Icc 0 T) :=
    (continuousOn_coordGrad_controlHamiltonian_state R Q x_t α hf hx_cont hu hlam_cont).neg
  have hgen := hasDerivAt_augmentedLagrangian_perturbation
    (R := R) (Q := Q) (x_t := x_t) (α := α) (x_0 := x_0) (xi := xi) hT hf
    (fun t ht ↦ hxIVP.hasDerivAt ht) hx' hu
    (fun t ht ↦ hHBVP.hasDerivAt_adjoint ht) hlam' hdx hdx' hdu hdlam dxi
  refine hgen.congr_deriv ?_
  have hint :
      (∫ t in (0 : ℝ)..T,
          (dotProduct (coordGrad (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t) +
              -coordGrad (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t)) (dx t) +
            dotProduct (coordGrad (fun w ↦ controlHamiltonian R Q x_t α f (x t) w (lam t)) (u t))
              (du t) +
            dotProduct (dlam t) (f (x t) (u t) - f (x t) (u t)))) = 0 := by
    have hcongr :
        (∫ t in (0 : ℝ)..T,
            (dotProduct
                (coordGrad (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t) +
                  -coordGrad (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t))
                (dx t) +
              dotProduct (coordGrad (fun w ↦ controlHamiltonian R Q x_t α f (x t) w (lam t)) (u t))
                (du t) +
              dotProduct (dlam t) (f (x t) (u t) - f (x t) (u t)))) =
          ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
      refine intervalIntegral.integral_congr ?_
      rw [Set.uIcc_of_le hT]
      intro t ht
      simp only [add_neg_cancel, zero_dotProduct, hHBVP.control_stationary ht, sub_self,
        dotProduct_zero, add_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hint, hHBVP.terminal_adjoint_eq_zero, hxi, add_neg_cancel, hHBVP.init_eq, sub_self]
  simp only [zero_dotProduct, dotProduct_zero]
  ring

end FirstVariation

/-! ### Necessity of the Continuous Euler–Lagrange HBVP -/

section VariationalNecessity

private lemma eq_zero_of_dotProduct_self_eq_zero {k : ℕ} {v : Fin k → ℝ}
    (h : dotProduct v v = 0) : v = 0 := by
  ext i
  have hsq : ∀ j ∈ Finset.univ, 0 ≤ v j * v j := fun j _ ↦ mul_self_nonneg (v j)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hsq).mp h i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hi

private lemma eq_zero_on_Icc_of_integral_nonneg_eq_zero {T : ℝ} (hT : 0 < T) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc 0 T))
    (hφ_nonneg : ∀ t ∈ Set.Icc 0 T, 0 ≤ φ t)
    (hint : (∫ t in (0 : ℝ)..T, φ t) = 0) :
    ∀ t ∈ Set.Icc 0 T, φ t = 0 := by
  intro t₀ ht₀
  by_contra hne
  have hpos := intervalIntegral.integral_pos hT hφ_cont
    (fun t ht ↦ hφ_nonneg t (Set.Ioc_subset_Icc_self ht))
    ⟨t₀, ht₀, lt_of_le_of_ne (hφ_nonneg t₀ ht₀) (Ne.symm hne)⟩
  linarith

private lemma eq_zero_on_Icc_of_integral_dotProduct_self_eq_zero {k : ℕ} {T : ℝ} (hT : 0 < T)
    {g : ℝ → Fin k → ℝ} (hg : ContinuousOn g (Set.Icc 0 T))
    (hint : (∫ t in (0 : ℝ)..T, dotProduct (g t) (g t)) = 0) :
    ∀ t ∈ Set.Icc 0 T, g t = 0 := by
  have h0 := eq_zero_on_Icc_of_integral_nonneg_eq_zero hT
    (continuousOn_dotProduct hg hg)
    (fun t _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (g t i)) hint
  exact fun t ht ↦ eq_zero_of_dotProduct_self_eq_zero (h0 t ht)

private noncomputable def sqBump (a b t : ℝ) : ℝ :=
  if a ≤ t ∧ t ≤ b then ((t - a) * (b - t)) ^ 2 else 0

private noncomputable def sqBumpDeriv (a b t : ℝ) : ℝ :=
  if a ≤ t ∧ t ≤ b then 2 * ((t - a) * (b - t)) * (a + b - 2 * t) else 0

private lemma hasDerivAt_sqBump_poly (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((s - a) * (b - s)) ^ 2)
      (2 * ((t - a) * (b - t)) * (a + b - 2 * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := (hasDerivAt_id t).sub_const a
  have h2 : HasDerivAt (fun s : ℝ ↦ b - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub b
  have hprod : HasDerivAt (fun s : ℝ ↦ (s - a) * (b - s)) (a + b - 2 * t) t := by
    refine (h1.mul h2).congr_deriv ?_
    ring
  refine (hprod.pow 2).congr_deriv ?_
  ring

private lemma hasDerivAt_sqBump {a b : ℝ} (hab : a < b) (t : ℝ) :
    HasDerivAt (sqBump a b) (sqBumpDeriv a b t) t := by
  by_cases hlt : t < a
  · have hev : sqBump a b =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      simp only [sqBump, ite_eq_right_iff]
      intro h; linarith [h.1, Set.mem_Iio.mp hs]
    have hd0 : sqBumpDeriv a b t = 0 := by
      simp only [sqBumpDeriv, ite_eq_right_iff]
      intro h; linarith [h.1]
    rw [hd0]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · by_cases hgt : b < t
    · have hev : sqBump a b =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        simp only [sqBump, ite_eq_right_iff]
        intro h; linarith [h.2, Set.mem_Ioi.mp hs]
      have hd0 : sqBumpDeriv a b t = 0 := by
        simp only [sqBumpDeriv, ite_eq_right_iff]
        intro h; linarith [h.2]
      rw [hd0]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases ha : t = a
      · subst t
        have hd0 : sqBumpDeriv a b a = 0 := by
          simp only [sqBumpDeriv]
          split_ifs <;> ring
        rw [hd0]
        have hleft : HasDerivWithinAt (sqBump a b) 0 (Set.Iic a) a := by
          refine (hasDerivAt_const a (0 : ℝ)).hasDerivWithinAt.congr ?_ ?_
          · intro s hs
            simp only [sqBump]
            split_ifs with h
            · have hsa : s = a := le_antisymm hs h.1
              subst hsa; ring
            · rfl
          · simp only [sqBump]; split_ifs <;> ring
        have hright : HasDerivWithinAt (sqBump a b) 0 (Set.Ici a) a := by
          have hp := (hasDerivAt_sqBump_poly a b a).hasDerivWithinAt (s := Set.Ici a)
          have hp0 : 2 * ((a - a) * (b - a)) * (a + b - 2 * a) = 0 := by ring
          rw [hp0] at hp
          refine hp.congr_of_eventuallyEq_of_mem ?_ le_rfl
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hab), self_mem_nhdsWithin] with s hs1 hs2
          simp only [sqBump, ite_eq_left_iff]
          intro hnot; exact absurd ⟨hs2, hs1.le⟩ hnot
        have hunion := hleft.union hright
        rw [Set.Iic_union_Ici] at hunion
        exact hasDerivWithinAt_univ.mp hunion
      · by_cases hb : t = b
        · subst t
          have hd0 : sqBumpDeriv a b b = 0 := by
            simp only [sqBumpDeriv]
            split_ifs <;> ring
          rw [hd0]
          have hright : HasDerivWithinAt (sqBump a b) 0 (Set.Ici b) b := by
            refine (hasDerivAt_const b (0 : ℝ)).hasDerivWithinAt.congr ?_ ?_
            · intro s hs
              simp only [sqBump]
              split_ifs with h
              · have hsb : s = b := le_antisymm h.2 hs
                subst hsb; ring
              · rfl
            · simp only [sqBump]; split_ifs <;> ring
          have hleft : HasDerivWithinAt (sqBump a b) 0 (Set.Iic b) b := by
            have hp := (hasDerivAt_sqBump_poly a b b).hasDerivWithinAt (s := Set.Iic b)
            have hp0 : 2 * ((b - a) * (b - b)) * (a + b - 2 * b) = 0 := by ring
            rw [hp0] at hp
            refine hp.congr_of_eventuallyEq_of_mem ?_ le_rfl
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hab), self_mem_nhdsWithin]
              with s hs1 hs2
            simp only [sqBump, ite_eq_left_iff]
            intro hnot; exact absurd ⟨hs1.le, hs2⟩ hnot
          have hunion := hleft.union hright
          rw [Set.Iic_union_Ici] at hunion
          exact hasDerivWithinAt_univ.mp hunion
        · have hat : a < t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm ha)
          have htb : t < b := lt_of_le_of_ne (not_lt.mp hgt) hb
          have hev : sqBump a b =ᶠ[nhds t] fun s ↦ ((s - a) * (b - s)) ^ 2 := by
            filter_upwards [Ioo_mem_nhds hat htb] with s hs
            simp only [sqBump, ite_eq_left_iff]
            intro hnot; exact absurd ⟨hs.1.le, hs.2.le⟩ hnot
          have hdt : sqBumpDeriv a b t = 2 * ((t - a) * (b - t)) * (a + b - 2 * t) := by
            simp only [sqBumpDeriv, ite_eq_left_iff]
            intro hnot; exact absurd ⟨hat.le, htb.le⟩ hnot
          rw [hdt]
          exact (hasDerivAt_sqBump_poly a b t).congr_of_eventuallyEq hev

private lemma continuous_sqBumpDeriv (a b : ℝ) : Continuous (sqBumpDeriv a b) := by
  have hpoly : Continuous (fun t : ℝ ↦ 2 * ((t - a) * (b - t)) * (a + b - 2 * t)) := by
    fun_prop
  have h1 : Continuous (fun t : ℝ ↦
      if a ≤ t then (if t ≤ b then 2 * ((t - a) * (b - t)) * (a + b - 2 * t) else 0) else 0) := by
    refine Continuous.if_le ?_ continuous_const continuous_const continuous_id ?_
    · refine Continuous.if_le hpoly continuous_const continuous_id continuous_const ?_
      intro t ht; subst ht; ring
    · intro t ht; subst ht
      split_ifs <;> ring
  refine h1.congr fun t ↦ ?_
  simp only [sqBumpDeriv]
  split_ifs <;> tauto

private lemma eq_zero_on_Icc_of_integral_test_zero {d : ℕ} {T : ℝ} (hT : 0 < T)
    {g : ℝ → Fin d → ℝ} (hg : ContinuousOn g (Set.Icc 0 T))
    (htest : ∀ (dx dx' : ℝ → Fin d → ℝ),
      (∀ t ∈ Set.Icc 0 T, HasDerivAt dx (dx' t) t) →
      ContinuousOn dx' (Set.Icc 0 T) →
      dx 0 = 0 → dx T = 0 →
      (∫ t in (0 : ℝ)..T, dotProduct (g t) (dx t)) = 0) :
    ∀ t ∈ Set.Icc 0 T, g t = 0 := by
  have hIoo : Set.EqOn g (fun _ ↦ (0 : Fin d → ℝ)) (Set.Ioo 0 T) := by
    intro t₀ ht₀
    ext i
    by_contra hne
    have hg_i : ContinuousAt (fun t ↦ g t i) t₀ :=
      ((continuous_apply i).comp_continuousOn hg).continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
    have hprod_pos : 0 < g t₀ i * g t₀ i := mul_self_pos.mpr hne
    have hmem : {t : ℝ | 0 < g t i * g t₀ i} ∈ nhds t₀ :=
      (hg_i.mul continuousAt_const).preimage_mem_nhds (Ioi_mem_nhds hprod_pos)
    rw [Metric.mem_nhds_iff] at hmem
    obtain ⟨δ, hδ_pos, hδ⟩ := hmem
    let r : ℝ := min (δ / 2) (min (t₀ / 2) ((T - t₀) / 2))
    have hr_pos : 0 < r := by
      simp only [r, lt_min_iff]
      exact ⟨half_pos hδ_pos, half_pos ht₀.1, half_pos (sub_pos.mpr ht₀.2)⟩
    let a : ℝ := t₀ - r
    let b : ℝ := t₀ + r
    have ha0 : 0 < a := by
      have : r ≤ t₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [ht₀.1]
    have hbT : b < T := by
      have : r ≤ (T - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith [ht₀.2]
    have hab : a < b := by linarith
    let e : Fin d → ℝ := Pi.single i (1 : ℝ)
    let dx : ℝ → Fin d → ℝ := fun t ↦ (sqBump a b t * g t₀ i) • e
    let dx' : ℝ → Fin d → ℝ := fun t ↦ (sqBumpDeriv a b t * g t₀ i) • e
    have hdx_d : ∀ t ∈ Set.Icc 0 T, HasDerivAt dx (dx' t) t := fun t _ ↦
      ((hasDerivAt_sqBump hab t).mul_const (g t₀ i)).smul_const e
    have hdx'_c : ContinuousOn dx' (Set.Icc 0 T) :=
      (((continuous_sqBumpDeriv a b).mul continuous_const).smul continuous_const).continuousOn
    have hdx0 : dx 0 = 0 := by
      have : sqBump a b 0 = 0 := by
        simp only [sqBump, ite_eq_right_iff]; intro h; linarith [h.1]
      simp [dx, this]
    have hdxT : dx T = 0 := by
      have : sqBump a b T = 0 := by
        simp only [sqBump, ite_eq_right_iff]; intro h; linarith [h.2]
      simp [dx, this]
    have hint0 := htest dx dx' hdx_d hdx'_c hdx0 hdxT
    have hdx_c : ContinuousOn dx (Set.Icc 0 T) := fun t ht ↦
      (hdx_d t ht).continuousAt.continuousWithinAt
    have hφ_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ dotProduct (g t) (dx t) := by
      intro t _
      simp only [dx, e, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
      by_cases hmem_ab : a ≤ t ∧ t ≤ b
      · have hball : t ∈ Metric.ball t₀ δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have hrδ : r ≤ δ / 2 := min_le_left _ _
          constructor <;> linarith [hmem_ab.1, hmem_ab.2]
        have hsign : 0 < g t i * g t₀ i := hδ hball
        have hb_nn : 0 ≤ sqBump a b t := by
          simp only [sqBump, hmem_ab, and_self, ite_true]
          exact sq_nonneg _
        nlinarith
      · have hb0 : sqBump a b t = 0 := by simp only [sqBump, hmem_ab, ite_false]
        rw [hb0, zero_mul, zero_mul]
    have hφ_zero := eq_zero_on_Icc_of_integral_nonneg_eq_zero hT
      (continuousOn_dotProduct hg hdx_c) hφ_nn hint0 t₀ ⟨ht₀.1.le, ht₀.2.le⟩
    simp only [dx, e, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at hφ_zero
    have hb_pos : 0 < sqBump a b t₀ := by
      have hmem0 : a ≤ t₀ ∧ t₀ ≤ b := ⟨by linarith, by linarith⟩
      simp only [sqBump, hmem0, and_self, ite_true]
      exact sq_pos_of_pos (mul_pos (by linarith) (by linarith))
    nlinarith
  intro t ht
  have ht_cl : t ∈ closure (Set.Ioo 0 T) := by rwa [closure_Ioo hT.ne]
  have _ : (nhdsWithin t (Set.Ioo 0 T)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht_cl
  have h1 : Filter.Tendsto g (nhdsWithin t (Set.Ioo 0 T)) (nhds (g t)) :=
    (hg t ht).mono_left (nhdsWithin_mono t Set.Ioo_subset_Icc_self)
  have h2 : Filter.Tendsto g (nhdsWithin t (Set.Ioo 0 T)) (nhds 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hIoo hs).symm)
  exact tendsto_nhds_unique h1 h2

/-- Necessity of the continuous Euler–Lagrange HBVP: on `[0, T]` with `0 < T`, if `(x, lam)` is
`C¹`, `u` is continuous, `f` is `C¹`, and the first variation of
`Papers.arxiv_2302_02464.augmentedLagrangian` vanishes along all admissible perturbations
`(dx, du, dlam, dxi)`, then `(x, u, lam)` solves `Papers.arxiv_2302_02464.IsContinuousHBVP` and
the initial multiplier satisfies `xi = -lam 0`. -/
theorem isContinuousHBVP_and_initMultiplier_of_firstVariation_zero {d m : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} {Q : Matrix (Fin m) (Fin m) ℝ}
    {x_t : Fin d → ℝ} {α : ℝ} {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)}
    {x_0 : Fin d → ℝ} {T : ℝ} (hT : 0 < T)
    {x x' lam lam' : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ} {xi : Fin d → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (x' t) t)
    (hx' : ContinuousOn x' (Set.Icc 0 T))
    (hlam : ∀ t ∈ Set.Icc 0 T, HasDerivAt lam (lam' t) t)
    (hlam' : ContinuousOn lam' (Set.Icc 0 T))
    (hu : ContinuousOn u (Set.Icc 0 T))
    (hstat : ∀ (dx dx' : ℝ → Fin d → ℝ) (du : ℝ → Fin m → ℝ) (dlam : ℝ → Fin d → ℝ)
      (dxi : Fin d → ℝ),
      (∀ t ∈ Set.Icc 0 T, HasDerivAt dx (dx' t) t) →
      ContinuousOn dx' (Set.Icc 0 T) →
      ContinuousOn du (Set.Icc 0 T) →
      ContinuousOn dlam (Set.Icc 0 T) →
      HasDerivAt
        (fun ε : ℝ ↦
          augmentedLagrangian R Q x_t α f x_0 T
            (x + ε • dx) (u + ε • du) (lam + ε • dlam) (xi + ε • dxi))
        0 0) :
    IsContinuousHBVP R Q x_t α f x_0 T x u lam ∧ xi = -lam 0 := by
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := fun t ht ↦
    (hx t ht).continuousAt.continuousWithinAt
  have hlam_cont : ContinuousOn lam (Set.Icc 0 T) := fun t ht ↦
    (hlam t ht).continuousAt.continuousWithinAt
  have hvar : ∀ (dx dx' : ℝ → Fin d → ℝ) (du : ℝ → Fin m → ℝ) (dlam : ℝ → Fin d → ℝ)
      (dxi : Fin d → ℝ),
      (∀ t ∈ Set.Icc 0 T, HasDerivAt dx (dx' t) t) →
      ContinuousOn dx' (Set.Icc 0 T) →
      ContinuousOn du (Set.Icc 0 T) →
      ContinuousOn dlam (Set.Icc 0 T) →
      (∫ t in (0 : ℝ)..T,
          (dotProduct (coordGrad (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t) +
              lam' t) (dx t) +
            dotProduct (coordGrad (fun w ↦ controlHamiltonian R Q x_t α f (x t) w (lam t)) (u t))
              (du t) +
            dotProduct (dlam t) (f (x t) (u t) - x' t))) -
        dotProduct (lam T) (dx T) +
        dotProduct (lam 0 + xi) (dx 0) +
        dotProduct dxi (x 0 - x_0) = 0 := fun dx dx' du dlam dxi hdx hdx' hdu hdlam ↦
    (hasDerivAt_augmentedLagrangian_perturbation hT.le hf hx hx' hu hlam hlam'
      hdx hdx' hdu hdlam dxi).unique (hstat dx dx' du dlam dxi hdx hdx' hdu hdlam)
  have h0d : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun _ : ℝ ↦ (0 : Fin d → ℝ)) (0 : Fin d → ℝ) t :=
    fun t _ ↦ hasDerivAt_const t (0 : Fin d → ℝ)
  -- 1. Initial condition `x 0 = x_0`
  have hx0 : x 0 = x_0 := by
    have h := hvar (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (x 0 - x_0)
      h0d continuousOn_const continuousOn_const continuousOn_const
    simp only [dotProduct_zero, zero_dotProduct, add_zero, intervalIntegral.integral_zero,
      sub_zero, zero_add] at h
    exact sub_eq_zero.mp (eq_zero_of_dotProduct_self_eq_zero h)
  -- 2. State ODE `f (x t) (u t) = x' t`
  have hstate : ∀ t ∈ Set.Icc 0 T, f (x t) (u t) = x' t := by
    let g : ℝ → Fin d → ℝ := fun t ↦ f (x t) (u t) - x' t
    have hg : ContinuousOn g (Set.Icc 0 T) :=
      (hf.continuous.comp_continuousOn (hx_cont.prodMk hu)).fun_sub hx'
    have h := hvar (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) g 0
      h0d continuousOn_const continuousOn_const hg
    simp only [dotProduct_zero, zero_dotProduct, add_zero, zero_add, sub_zero] at h
    have h0 := eq_zero_on_Icc_of_integral_dotProduct_self_eq_zero hT hg h
    exact fun t ht ↦ sub_eq_zero.mp (h0 t ht)
  -- 3. Control stationarity `∇_u H = 0`
  have hctrl : ∀ t ∈ Set.Icc 0 T,
      coordGrad (fun w ↦ controlHamiltonian R Q x_t α f (x t) w (lam t)) (u t) = 0 := by
    let gu : ℝ → Fin m → ℝ :=
      fun t ↦ coordGrad (fun w ↦ controlHamiltonian R Q x_t α f (x t) w (lam t)) (u t)
    have hgu : ContinuousOn gu (Set.Icc 0 T) :=
      continuousOn_coordGrad_controlHamiltonian_control R Q x_t α hf hx_cont hu hlam_cont
    have h := hvar (fun _ ↦ 0) (fun _ ↦ 0) gu (fun _ ↦ 0) 0
      h0d continuousOn_const hgu continuousOn_const
    simp only [dotProduct_zero, zero_dotProduct, add_zero, zero_add, sub_zero] at h
    exact eq_zero_on_Icc_of_integral_dotProduct_self_eq_zero hT hgu h
  -- 4. Adjoint ODE `lam' t = -∇_x H`
  let gx : ℝ → Fin d → ℝ := fun t ↦
    coordGrad (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t) + lam' t
  have hgx_cont : ContinuousOn gx (Set.Icc 0 T) :=
    (continuousOn_coordGrad_controlHamiltonian_state R Q x_t α hf hx_cont hu hlam_cont).fun_add
      hlam'
  have hvar_x : ∀ (dx dx' : ℝ → Fin d → ℝ),
      (∀ t ∈ Set.Icc 0 T, HasDerivAt dx (dx' t) t) →
      ContinuousOn dx' (Set.Icc 0 T) →
      (∫ t in (0 : ℝ)..T, dotProduct (gx t) (dx t)) -
        dotProduct (lam T) (dx T) + dotProduct (lam 0 + xi) (dx 0) = 0 := by
    intro dx dx' hdx hdx'
    have h := hvar dx dx' (fun _ ↦ 0) (fun _ ↦ 0) 0 hdx hdx' continuousOn_const continuousOn_const
    simpa only [gx, dotProduct_zero, zero_dotProduct, add_zero] using h
  have hgx0 : ∀ t ∈ Set.Icc 0 T, gx t = 0 := by
    refine eq_zero_on_Icc_of_integral_test_zero hT hgx_cont fun dx dx' hdx hdx' hdx0 hdxT ↦ ?_
    have h := hvar_x dx dx' hdx hdx'
    rw [hdx0, hdxT, dotProduct_zero, dotProduct_zero, sub_zero, add_zero] at h
    exact h
  have hadj : ∀ t ∈ Set.Icc 0 T,
      lam' t = -coordGrad (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t) := by
    intro t ht
    exact eq_neg_of_add_eq_zero_right (hgx0 t ht)
  -- 5. Boundary conditions `lam T = 0` and `xi = -lam 0`
  have hvar_bnd : ∀ (dx dx' : ℝ → Fin d → ℝ),
      (∀ t ∈ Set.Icc 0 T, HasDerivAt dx (dx' t) t) →
      ContinuousOn dx' (Set.Icc 0 T) →
      -dotProduct (lam T) (dx T) + dotProduct (lam 0 + xi) (dx 0) = 0 := by
    intro dx dx' hdx hdx'
    have h := hvar_x dx dx' hdx hdx'
    have hint0 : (∫ t in (0 : ℝ)..T, dotProduct (gx t) (dx t)) = 0 := by
      calc (∫ t in (0 : ℝ)..T, dotProduct (gx t) (dx t))
          = ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
            refine intervalIntegral.integral_congr ?_
            rw [Set.uIcc_of_le hT.le]
            intro t ht; simp only [hgx0 t ht, zero_dotProduct]
        _ = 0 := intervalIntegral.integral_zero
    rw [hint0, zero_sub] at h
    exact h
  have hlamT : lam T = 0 := by
    have h := hvar_bnd (fun t ↦ t • lam T) (fun _ ↦ lam T)
      (fun t _ ↦ by simpa using (hasDerivAt_id t).smul_const (lam T)) continuousOn_const
    simp only [zero_smul, dotProduct_zero, add_zero, dotProduct_smul, smul_eq_mul,
      neg_eq_zero, mul_eq_zero] at h
    exact eq_zero_of_dotProduct_self_eq_zero (h.resolve_left hT.ne')
  have hxi : xi = -lam 0 := by
    have h := hvar_bnd (fun t ↦ (T - t) • (lam 0 + xi)) (fun _ ↦ -(lam 0 + xi))
      (fun t _ ↦ by
        have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub T
        simpa only [neg_one_smul] using hsub.smul_const (lam 0 + xi))
      continuousOn_const
    simp only [sub_self, zero_smul, dotProduct_zero, neg_zero, zero_add, sub_zero,
      dotProduct_smul, smul_eq_mul, mul_eq_zero] at h
    exact eq_neg_of_add_eq_zero_right (eq_zero_of_dotProduct_self_eq_zero (h.resolve_left hT.ne'))
  refine ⟨?_, hxi⟩
  rw [isContinuousHBVP_iff]
  refine ⟨hx0, hlamT, fun t ht ↦ ⟨?_, ?_, hctrl t ht⟩⟩
  · rw [← hadj t ht]; exact hlam t ht
  · rw [coordGrad_controlHamiltonian_adjoint, hstate t ht]; exact hx t ht

/-- Equivalence between the continuous Euler–Lagrange HBVP (with `xi = -lam 0`) and vanishing
first variation of `Papers.arxiv_2302_02464.augmentedLagrangian` on `[0, T]` (`0 < T`) for `C¹`
state/costate `(x, lam)`, continuous control `u`, and `C¹` vector field `f`. -/
theorem isContinuousHBVP_and_initMultiplier_iff_firstVariation_zero {d m : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} {Q : Matrix (Fin m) (Fin m) ℝ}
    {x_t : Fin d → ℝ} {α : ℝ} {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)}
    {x_0 : Fin d → ℝ} {T : ℝ} (hT : 0 < T)
    {x x' lam lam' : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ} {xi : Fin d → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (x' t) t)
    (hx' : ContinuousOn x' (Set.Icc 0 T))
    (hlam : ∀ t ∈ Set.Icc 0 T, HasDerivAt lam (lam' t) t)
    (hlam' : ContinuousOn lam' (Set.Icc 0 T))
    (hu : ContinuousOn u (Set.Icc 0 T)) :
    (IsContinuousHBVP R Q x_t α f x_0 T x u lam ∧ xi = -lam 0) ↔
      ∀ (dx dx' : ℝ → Fin d → ℝ) (du : ℝ → Fin m → ℝ) (dlam : ℝ → Fin d → ℝ)
        (dxi : Fin d → ℝ),
        (∀ t ∈ Set.Icc 0 T, HasDerivAt dx (dx' t) t) →
        ContinuousOn dx' (Set.Icc 0 T) →
        ContinuousOn du (Set.Icc 0 T) →
        ContinuousOn dlam (Set.Icc 0 T) →
        HasDerivAt
          (fun ε : ℝ ↦
            augmentedLagrangian R Q x_t α f x_0 T
              (x + ε • dx) (u + ε • du) (lam + ε • dlam) (xi + ε • dxi))
          0 0 := by
  constructor
  · rintro ⟨hHBVP, hxi⟩ dx dx' du dlam dxi hdx hdx' hdu hdlam
    exact hasDerivAt_augmentedLagrangian_perturbation_zero hT.le hHBVP hxi hf hu
      hdx hdx' hdu hdlam dxi
  · exact isContinuousHBVP_and_initMultiplier_of_firstVariation_zero hT hf hx hx' hlam hlam' hu

end VariationalNecessity

/-! ### Autonomous Control Hamiltonian Conservation -/

section HamiltonianConservation

/-- Time derivative of the autonomous `Papers.arxiv_2302_02464.controlHamiltonian` vanishes along
any solution `(x, u, lam)` of `Papers.arxiv_2302_02464.IsContinuousHBVP` when `f` is jointly
differentiable at `(x t, u t)` and `u` is differentiable at `t`. -/
theorem hasDerivAt_controlHamiltonian_zero {d m : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} {Q : Matrix (Fin m) (Fin m) ℝ}
    {x_t : Fin d → ℝ} {α : ℝ} {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)}
    {x_0 : Fin d → ℝ} {T : ℝ}
    {x : ℝ → Fin d → ℝ} {u u' : ℝ → Fin m → ℝ} {lam : ℝ → Fin d → ℝ}
    (hHBVP : IsContinuousHBVP R Q x_t α f x_0 T x u lam)
    (hf : ∀ t ∈ Set.Icc 0 T,
      DifferentiableAt ℝ (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ f p.1 p.2) (x t, u t))
    (hu : ∀ t ∈ Set.Icc 0 T, HasDerivAt u (u' t) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun s ↦ controlHamiltonian R Q x_t α f (x s) (u s) (lam s)) 0 t := by
  simp_rw [controlHamiltonian_def]
  have hx_t : HasDerivAt x (f (x t) (u t)) t := hHBVP.isStateIVP.hasDerivAt ht
  have hl_t := hHBVP.hasDerivAt_adjoint ht
  have hu_t := hu t ht
  have hq_d := hasDerivAt_quadraticRunningCost_along R Q x_t α hx_t hu_t
  have hf_unc : DifferentiableAt ℝ (Function.uncurry f) (x t, u t) := hf t ht
  have hf_d : HasDerivAt (fun s ↦ f (x s) (u s))
      (fderiv ℝ (Function.uncurry f) (x t, u t) (f (x t) (u t), u' t)) t := by
    have h1 : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (x t, u t))
        ((fun s : ℝ ↦ (x s, u s)) t) := hf_unc.hasFDerivAt
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      HasFDerivAt.comp_hasDerivAt t h1 (hx_t.prodMk hu_t)
  have hdot_d := hasDerivAt_dotProduct hl_t hf_d
  have hfx_t := (hasFDerivAt_partial_fst hf_unc).differentiableAt
  have hfu_t := (hasFDerivAt_partial_snd hf_unc).differentiableAt
  have hdecomp := fderiv_uncurry_decomp hf_unc (f (x t) (u t)) (u' t)
  have hHx := fderiv_controlHamiltonian_state_apply R Q x_t α (lam t) hfx_t (f (x t) (u t))
  have hHu := fderiv_controlHamiltonian_control_apply R Q x_t α (x t) (lam t) hfu_t (u' t)
  have hstat_u : fderiv ℝ (fun w ↦ controlHamiltonian R Q x_t α f (x t) w (lam t))
      (u t) (u' t) = 0 := by
    rw [← dotProduct_coordGrad, hHBVP.control_stationary ht, zero_dotProduct]
  have hstat_x := (dotProduct_coordGrad
    (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t) (f (x t) (u t))).symm
  refine (hq_d.fun_add hdot_d).congr_deriv ?_
  rw [hdecomp, dotProduct_add, neg_dotProduct]
  linarith [hHx, hHu, hstat_u, hstat_x]

/-- Conservation of the autonomous `Papers.arxiv_2302_02464.controlHamiltonian` along any solution
`(x, u, lam)` of `Papers.arxiv_2302_02464.IsContinuousHBVP` on `[0, T]`: for all `t ∈ [0, T]`,
`H(x(t), u(t); λ(t)) = H(x(0), u(0); λ(0))`. -/
theorem controlHamiltonian_eq_const_of_isContinuousHBVP {d m : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} {Q : Matrix (Fin m) (Fin m) ℝ}
    {x_t : Fin d → ℝ} {α : ℝ} {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)}
    {x_0 : Fin d → ℝ} {T : ℝ}
    {x : ℝ → Fin d → ℝ} {u u' : ℝ → Fin m → ℝ} {lam : ℝ → Fin d → ℝ}
    (hHBVP : IsContinuousHBVP R Q x_t α f x_0 T x u lam)
    (hf : ∀ t ∈ Set.Icc 0 T,
      DifferentiableAt ℝ (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ f p.1 p.2) (x t, u t))
    (hu : ∀ t ∈ Set.Icc 0 T, HasDerivAt u (u' t) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    controlHamiltonian R Q x_t α f (x t) (u t) (lam t) =
      controlHamiltonian R Q x_t α f (x 0) (u 0) (lam 0) := by
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 T := by
    rw [Set.uIcc_of_le ht.1]
    exact fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ controlHamiltonian R Q x_t α f (x s) (u s) (lam s))
    (f' := fun _ ↦ (0 : ℝ))
    (fun s hs ↦ hasDerivAt_controlHamiltonian_zero hHBVP hf hu (hsub hs))
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  linarith

private lemma contDiff_quadControlDrift :
    ContDiff ℝ 1 (Function.uncurry
      (fun (_ : Fin 1 → ℝ) (u : Fin 1 → ℝ) (i : Fin 1) ↦ (1 / 2 : ℝ) * (u i) ^ 2)) := by
  rw [contDiff_pi]
  intro i
  have hcoord : ContDiff ℝ 1 (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.2 i) :=
    (coordProj i).contDiff.comp contDiff_snd
  exact contDiff_const.mul (hcoord.pow 2)

private lemma hasFDerivAt_quadControlDrift_zero :
    HasFDerivAt
      (fun w : Fin 1 → ℝ ↦ fun i : Fin 1 ↦ (1 / 2 : ℝ) * (w i) ^ 2)
      (0 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) 0 := by
  have hzero : (ContinuousLinearMap.pi fun _ : Fin 1 ↦ (0 : (Fin 1 → ℝ) →L[ℝ] ℝ)) = 0 :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [← hzero]
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  have h1 : HasFDerivAt (fun w : Fin 1 → ℝ ↦ w i) (coordProj i) 0 :=
    (coordProj i).hasFDerivAt
  refine ((h1.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, Pi.zero_apply, smul_eq_mul, zero_apply, nsmul_eq_mul, Nat.cast_ofNat]
  norm_num

private lemma coordJacobian_quadControlDrift_zero :
    coordJacobian (fun w : Fin 1 → ℝ ↦ fun i : Fin 1 ↦ (1 / 2 : ℝ) * (w i) ^ 2) 0 = 0 := by
  ext i j
  rw [coordJacobian_apply_eq_fderiv hasFDerivAt_quadControlDrift_zero.differentiableAt,
    hasFDerivAt_quadControlDrift_zero.fderiv]
  rfl

/-- Joint non-vacuity witness for `Papers.arxiv_2302_02464.IsContinuousHBVP`,
`Papers.arxiv_2302_02464.hasDerivAt_augmentedLagrangian_perturbation_zero`, and
`Papers.arxiv_2302_02464.controlHamiltonian_eq_const_of_isContinuousHBVP` with `d = 1`, `m = 1`,
`x_t = fun _ ↦ 1`, `T = 1 > 0`, `lam 0 = fun _ ↦ -1`, `lam 1 = fun _ ↦ 0`, `xi = fun _ ↦ 1 ≠ 0`,
non-zero perturbation `(dx, du, dlam, dxi)`, and non-zero conserved Hamiltonian `1 / 2`. -/
theorem variationalStationarity_nonvacuity_witness :
    ∃ (R : Matrix (Fin 1) (Fin 1) ℝ) (Q : Matrix (Fin 1) (Fin 1) ℝ)
      (x_t : Fin 1 → ℝ) (α : ℝ) (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (x_0 : Fin 1 → ℝ) (T : ℝ)
      (x u lam : ℝ → Fin 1 → ℝ) (xi : Fin 1 → ℝ)
      (dx : ℝ → Fin 1 → ℝ) (du : ℝ → Fin 1 → ℝ) (dlam : ℝ → Fin 1 → ℝ) (dxi : Fin 1 → ℝ),
      0 < T ∧
        ContDiff ℝ 1 x ∧
        ContDiff ℝ 1 lam ∧
        x_t = (fun _ ↦ 1) ∧
        lam 0 = (fun _ ↦ -1) ∧
        lam 1 = (fun _ ↦ 0) ∧
        lam 0 ≠ lam 1 ∧
        xi = (fun _ ↦ 1) ∧
        xi ≠ 0 ∧
        xi = -lam 0 ∧
        dx ≠ 0 ∧ du ≠ 0 ∧ dlam ≠ 0 ∧ dxi ≠ 0 ∧
        IsContinuousHBVP R Q x_t α f x_0 T x u lam ∧
        HasDerivAt
          (fun ε : ℝ ↦
            augmentedLagrangian R Q x_t α f x_0 T
              (x + ε • dx) (u + ε • du) (lam + ε • dlam) (xi + ε • dxi))
          0 0 ∧
        ∀ t ∈ Set.Icc 0 T,
          controlHamiltonian R Q x_t α f (x t) (u t) (lam t) = 1 / 2 := by
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x_t : Fin 1 → ℝ := fun _ ↦ 1
  let α : ℝ := 1
  let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
    fun _ u i ↦ (1 / 2 : ℝ) * (u i) ^ 2
  let x_0 : Fin 1 → ℝ := 0
  let T : ℝ := 1
  let x : ℝ → Fin 1 → ℝ := fun _ ↦ 0
  let u : ℝ → Fin 1 → ℝ := fun _ ↦ 0
  let lam : ℝ → Fin 1 → ℝ := fun t _ ↦ t - 1
  let xi : Fin 1 → ℝ := fun _ ↦ 1
  let dx : ℝ → Fin 1 → ℝ := fun t _ ↦ t
  let du : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
  let dlam : ℝ → Fin 1 → ℝ := fun t _ ↦ 1 - t
  let dxi : Fin 1 → ℝ := fun _ ↦ 1
  refine ⟨R, Q, x_t, α, f, x_0, T, x, u, lam, xi, dx, du, dlam, dxi, ?_⟩
  have hT_pos : (0 : ℝ) < T := zero_lt_one
  have hx_c1 : ContDiff ℝ 1 x := contDiff_const
  have hlam_c1 : ContDiff ℝ 1 lam := by
    rw [contDiff_pi]
    intro _
    exact contDiff_id.sub contDiff_const
  have hlam0 : lam 0 = (fun _ ↦ -1) := by ext i; simp only [lam, zero_sub]
  have hlam1 : lam 1 = (fun _ ↦ 0) := by ext i; simp only [lam, sub_self]
  have hlam_ne : lam 0 ≠ lam 1 := fun h ↦ by
    have h0 := congr_fun h 0; simp only [lam] at h0; norm_num at h0
  have hxi_ne : xi ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0; simp only [xi, Pi.zero_apply] at h0; norm_num at h0
  have hxi_eq : xi = -lam 0 := by ext i; simp only [xi, lam, Pi.neg_apply, zero_sub, neg_neg]
  have hdx_ne : dx ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_fun h 1) 0; simp only [dx, Pi.zero_apply] at h0; norm_num at h0
  have hdu_ne : du ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_fun h 0) 0; simp only [du, Pi.zero_apply] at h0; norm_num at h0
  have hdlam_ne : dlam ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_fun h 0) 0; simp only [dlam, Pi.zero_apply] at h0; norm_num at h0
  have hdxi_ne : dxi ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0; simp only [dxi, Pi.zero_apply] at h0; norm_num at h0
  have hfx : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ (fun y ↦ f y (u t)) (x t) := fun _ _ ↦
    differentiableAt_const (fun i : Fin 1 ↦ (1 / 2 : ℝ) * ((0 : Fin 1 → ℝ) i) ^ 2)
  have hfu : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ (fun w ↦ f (x t) w) (u t) := fun _ _ ↦
    hasFDerivAt_quadControlDrift_zero.differentiableAt
  have hHBVP : IsContinuousHBVP R Q x_t α f x_0 T x u lam := by
    rw [isContinuousHBVP_iff_explicit Matrix.isSymm_one Matrix.isSymm_one hfx hfu]
    refine ⟨rfl, hlam1, fun t _ ↦ ?_⟩
    have hJx : coordJacobian (fun y ↦ f y (u t)) (x t) = 0 := by
      ext i j
      rw [coordJacobian_apply]
      have hconst : (fun z' : Fin 1 → ℝ ↦ f z' (u t) i) = fun _ ↦ (0 : ℝ) := by
        ext z'
        simp only [f, u, Pi.zero_apply]
        norm_num
      rw [hconst, (hasFDerivAt_const (0 : ℝ) (x t)).fderiv]
      rfl
    have hJu : coordJacobian (fun w ↦ f (x t) w) (u t) = 0 :=
      coordJacobian_quadControlDrift_zero
    have hlam_d : HasDerivAt lam
        (-(R.mulVec (x t - x_t) +
          (coordJacobian (fun y ↦ f y (u t)) (x t)).transpose.mulVec (lam t))) t := by
      have h1 : HasDerivAt lam (fun _ : Fin 1 ↦ 1) t :=
        hasDerivAt_pi.mpr fun _ ↦ (hasDerivAt_id t).sub_const 1
      refine h1.congr_deriv ?_
      rw [hJx]
      ext i
      simp only [R, x, x_t, Matrix.transpose_zero, Matrix.zero_mulVec, add_zero,
        Matrix.one_mulVec, Pi.neg_apply, zero_sub, neg_neg]
    have hx_d : HasDerivAt x (f (x t) (u t)) t := by
      have h1 : HasDerivAt x (0 : Fin 1 → ℝ) t := hasDerivAt_const t (0 : Fin 1 → ℝ)
      refine h1.congr_deriv ?_
      ext i
      simp only [f, u, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]
    have hctrl : α • Q.mulVec (u t) +
        (coordJacobian (fun w ↦ f (x t) w) (u t)).transpose.mulVec (lam t) = 0 := by
      rw [hJu]
      simp only [α, Q, u, Matrix.one_mulVec, smul_zero, Matrix.transpose_zero,
        Matrix.zero_mulVec, add_zero]
    exact ⟨hlam_d, hx_d, hctrl⟩
  have hdx_d : ∀ t ∈ Set.Icc 0 T, HasDerivAt dx (fun _ : Fin 1 ↦ 1) t := fun t _ ↦
    hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_id t
  have hdu_c : ContinuousOn du (Set.Icc 0 T) := continuousOn_const
  have hdlam_c : ContinuousOn dlam (Set.Icc 0 T) :=
    continuousOn_pi.mpr fun _ ↦ continuousOn_const.sub continuousOn_id
  have hvar0 := hasDerivAt_augmentedLagrangian_perturbation_zero
    hT_pos.le hHBVP hxi_eq contDiff_quadControlDrift continuousOn_const
    hdx_d continuousOn_const (du := du) hdu_c (dlam := dlam) hdlam_c dxi
  have hf_unc_diff : ∀ t ∈ Set.Icc 0 T,
      DifferentiableAt ℝ (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ f p.1 p.2) (x t, u t) :=
    fun t _ ↦ (contDiff_quadControlDrift.differentiable one_ne_zero) (x t, u t)
  have hu_d : ∀ t ∈ Set.Icc 0 T, HasDerivAt u (0 : Fin 1 → ℝ) t := fun t _ ↦
    hasDerivAt_const t (0 : Fin 1 → ℝ)
  have hH_const : ∀ t ∈ Set.Icc 0 T,
      controlHamiltonian R Q x_t α f (x t) (u t) (lam t) = 1 / 2 := fun t ht ↦ by
    rw [controlHamiltonian_eq_const_of_isContinuousHBVP hHBVP hf_unc_diff hu_d ht]
    simp only [controlHamiltonian_apply, quadraticRunningCost_apply, R, Q, x_t, α, f, x, u, lam,
      Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Pi.sub_apply, Pi.zero_apply,
      zero_sub, mul_neg, neg_mul, one_mul, mul_zero, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    norm_num
  exact ⟨hT_pos, hx_c1, hlam_c1, rfl, hlam0, hlam1, hlam_ne, rfl, hxi_ne, hxi_eq,
    hdx_ne, hdu_ne, hdlam_ne, hdxi_ne, hHBVP, hvar0, hH_const⟩

end HamiltonianConservation

end Papers.arxiv_2302_02464

end
