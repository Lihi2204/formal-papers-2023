module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Fernanda Torres, "A
   nonautonomous $C^r-$topological equivalence involving contractions and unbounded
   nonlinearities", arXiv:2310.09936v1, https://arxiv.org/abs/2310.09936. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2310_09936.Defs
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2: Bounded Solutions and Grönwall Estimates

This module formalizes the preliminary results of Section 2 of Álvaro Castañeda and Fernanda Torres,
*A nonautonomous $C^r-$topological equivalence involving contractions and unbounded
nonlinearities* (`arXiv:2310.09936v1`, `main.tex:90-224`).

## Main declarations

* `Papers.arxiv_2310_09936.variation_of_constants`: variation-of-constants formula
  `u(t) = Φ(t, s) u(s) + ∫_s^t Φ(t, r) h(r) dr` for solutions of `u' = A(t) u + h(t)`.
* `Papers.arxiv_2310_09936.hasDerivWithinAt_duhamelIntegral`: Duhamel integral differentiation
  `(d/dt) ∫_0^t Φ(t, s) h(s) ds = A(t) (∫_0^t Φ(t, s) h(s) ds) + h(t)` on `ℝ⁺`.
* `Papers.arxiv_2310_09936.norm_duhamelIntegral_le`: exponential decay bound
  `‖∫_0^t Φ(t, s) h(s) ds‖ ≤ K B / α` under **(P1)**.
* `Papers.arxiv_2310_09936.volterraOp`, `Papers.arxiv_2310_09936.contractingWith_volterraOp`,
  and `Papers.arxiv_2310_09936.proposition_2_2`: Proposition 2.2 (`\label{10}`,
  `main.tex:166-189`) establishing existence and uniqueness of the bounded solution
  `X(t, η) = ∫_0^t Φ(t, s) g(s, X(s, η), η) ds` (uniquely determined by `X(0, η) = 0`).
* `Papers.arxiv_2310_09936.remark_2_3_nonlinear_sol_bounded`: Remark 2.3
  (`\label{para los betas}`, `main.tex:195-197`) proving that all solutions `y(t, τ, η)` of (2.2)
  are bounded on `ℝ⁺`.
* `Papers.arxiv_2310_09936.proposition_2_4_repaired_gronwall`,
  `Papers.arxiv_2310_09936.proposition_2_4_repaired_p1_upper`, and
  `Papers.arxiv_2310_09936.proposition_2_4_repaired_p1_lower`: sharp repaired forms of
  Proposition 2.4 (`\label{1}`, `main.tex:201-207`) correcting the inverted exponent signs.
* `Papers.arxiv_2310_09936.corollary_2_5`, `Papers.arxiv_2310_09936.corollary_2_5_zero`, and
  `Papers.arxiv_2310_09936.linearSol_bounded_on_Ici`: Corollary 2.5 (`\label{100}`,
  `main.tex:211-222`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace Papers.arxiv_2310_09936

/-- Operator norm bound by sum of norms on the standard orthonormal basis of `Vec n`. -/
private theorem opNorm_le_sum_basis {n : ℕ} (L : LinOp n) :
    ‖L‖ ≤ ∑ i : Fin n, ‖L (EuclideanSpace.basisFun (Fin n) ℝ i)‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    fun v ↦ ?_
  have hv : v = ∑ i : Fin n, (v i) • b i := by
    have h1 := ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' v).symm
    simpa [b, EuclideanSpace.inner_single_left] using h1
  calc ‖L v‖ = ‖∑ i : Fin n, (v i) • L (b i)‖ := by
        conv_lhs => rw [hv]
        simp [map_sum, map_smul]
    _ ≤ ∑ i : Fin n, ‖(v i) • L (b i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, ‖v i‖ * ‖L (b i)‖ := by simp [norm_smul]
    _ ≤ ∑ i : Fin n, ‖v‖ * ‖L (b i)‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (norm_nonneg _)
    _ = (∑ i : Fin n, ‖L (b i)‖) * ‖v‖ := by
        rw [← Finset.mul_sum, mul_comm]

/-- A curve `F : ℝ → LinOp n` has derivative `F'` within `s` at `t` if `u ↦ F u (b i)` has
derivative `F' (b i)` within `s` at `t` for every standard basis vector `b i`. -/
private theorem hasDerivWithinAt_linOp_of_basis {n : ℕ} {F : ℝ → LinOp n} {F' : LinOp n}
    {s : Set ℝ} {t : ℝ}
    (hcoord : ∀ i : Fin n, HasDerivWithinAt (fun u ↦ F u (EuclideanSpace.basisFun (Fin n) ℝ i))
      (F' (EuclideanSpace.basisFun (Fin n) ℝ i)) s t) :
    HasDerivWithinAt F F' s t := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  have hε' : ∀ i : Fin n, ∃ U ∈ 𝓝[s \ {t}] t,
      ∀ u ∈ U, dist (slope (fun u ↦ F u (b i)) t u) (F' (b i)) < ε / (n + 1 : ℝ) := by
    intro i
    have hi := hasDerivWithinAt_iff_tendsto_slope.mp (hcoord i)
    exact ⟨_, Metric.tendsto_nhds.mp hi (ε / (n + 1 : ℝ)) (by positivity), fun u hu ↦ hu⟩
  choose U hU_mem hU_bound using hε'
  have hI : (⋂ i : Fin n, U i) ∈ 𝓝[s \ {t}] t := Filter.iInter_mem.mpr hU_mem
  refine Filter.mem_of_superset hI fun u hu ↦ ?_
  change dist (slope F t u) F' < ε
  rw [dist_eq_norm]
  set L : LinOp n := slope F t u - F'
  have hle : ‖L‖ ≤ ∑ i : Fin n, ‖L (b i)‖ := opNorm_le_sum_basis L
  have hsum_lt : ∑ i : Fin n, ‖L (b i)‖ < ε := by
    calc ∑ i : Fin n, ‖L (b i)‖
        ≤ ∑ _i : Fin n, (ε / (n + 1 : ℝ)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hb := hU_bound i u (Set.mem_iInter.mp hu i)
          rw [dist_eq_norm] at hb
          have heq : L (b i) = slope (fun u ↦ F u (b i)) t u - F' (b i) := by
            simp [L, slope_def_module]
          rw [heq]
          exact hb.le
      _ = (n : ℝ) * (ε / (n + 1 : ℝ)) := by simp
      _ < (n + 1 : ℝ) * (ε / (n + 1 : ℝ)) := by gcongr; linarith
      _ = ε := by
          have hne : (n + 1 : ℝ) ≠ 0 := by positivity
          field_simp
  exact lt_of_le_of_lt hle hsum_lt

/-- Helper: `s ↦ Φ t s (h s)` is continuous on `[0, ∞)` when `h` is continuous on `[0, ∞)`. -/
private theorem continuousOn_phi_apply {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    (hΦ : IsTransitionMatrix A Φ) {h : ℝ → Vec n} (hh : ContinuousOn h (Ici (0 : ℝ))) (t : ℝ) :
    ContinuousOn (fun s ↦ Φ t s (h s)) (Ici (0 : ℝ)) := by
  have h1 : ContinuousOn (fun s : ℝ ↦ Φ t s) (Ici (0 : ℝ)) :=
    (hΦ.continuous_phi.comp (continuous_const.prodMk continuous_id)).continuousOn
  exact h1.clm_apply hh

/-- Helper: `s ↦ Φ t s (h s)` is interval-integrable on `a..b` for `a, b ≥ 0`. -/
theorem intervalIntegrable_phi_apply {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    (hΦ : IsTransitionMatrix A Φ) {h : ℝ → Vec n} (hh : ContinuousOn h (Ici (0 : ℝ)))
    {t a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s ↦ Φ t s (h s)) volume a b := by
  refine ((continuousOn_phi_apply hΦ hh t).mono ?_).intervalIntegrable
  intro x hx
  exact le_trans (le_min ha hb) hx.1

/-- Exponential decay bound for the Duhamel integral under **(P1)**: if `‖h s‖ ≤ B` for
`s ∈ [0, t]`, then `‖∫_0^t Φ(t, s) h(s) ds‖ ≤ K * B / α`. -/
theorem norm_duhamelIntegral_le {n : ℕ} {Φ : ℝ → ℝ → LinOp n} {K α B : ℝ}
    (hP1 : SatisfiesP1 Φ K α) {h : ℝ → Vec n} {t : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hhB : ∀ s ∈ Icc (0 : ℝ) t, ‖h s‖ ≤ B) :
    ‖∫ s in (0 : ℝ)..t, Φ t s (h s)‖ ≤ K * B / α := by
  obtain ⟨hK, hα, hΦb⟩ := (satisfiesP1_iff Φ K α).mp hP1
  have hint : IntervalIntegrable (fun s : ℝ ↦ K * B * Real.exp (-α * (t - s))) volume 0 t := by
    have hc : Continuous (fun s : ℝ ↦ K * B * Real.exp (-α * (t - s))) := by fun_prop
    exact hc.intervalIntegrable 0 t
  have h1 : ‖∫ s in (0 : ℝ)..t, Φ t s (h s)‖ ≤
      ∫ s in (0 : ℝ)..t, K * B * Real.exp (-α * (t - s)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun s hs ↦ ?_) hint
    have hs0 : 0 ≤ s := hs.1.le
    have hst : s ≤ t := hs.2
    calc ‖Φ t s (h s)‖ ≤ ‖Φ t s‖ * ‖h s‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * Real.exp (-α * (t - s))) * B :=
        mul_le_mul (hΦb t s hs0 hst) (hhB s ⟨hs0, hst⟩) (norm_nonneg _) (by positivity)
      _ = K * B * Real.exp (-α * (t - s)) := by ring
  have hsplit : (fun s : ℝ ↦ K * B * Real.exp (-α * (t - s))) =
      fun s : ℝ ↦ (K * B * Real.exp (-α * t)) * Real.exp (α * s) := by
    ext s
    have hexp : Real.exp (-α * (t - s)) = Real.exp (-α * t) * Real.exp (α * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have h2 : (∫ s in (0 : ℝ)..t, K * B * Real.exp (-α * (t - s))) =
      K * B / α * (1 - Real.exp (-α * t)) := by
    have hexp_int : (∫ s in (0 : ℝ)..t, Real.exp (α * s)) = (Real.exp (α * t) - 1) / α := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ Real.exp (α * s) / α) (f' := fun s ↦ Real.exp (α * s))
        (fun s _ ↦ by
          have hd := (Real.hasDerivAt_exp (α * s)).comp s
            (by simpa using (hasDerivAt_id s).const_mul α)
          have hdiv := hd.div_const α
          refine hdiv.congr_deriv ?_
          field_simp)
        ((by fun_prop : Continuous fun s ↦ Real.exp (α * s)).intervalIntegrable 0 t)
      simpa [mul_zero, Real.exp_zero, sub_div] using hftc
    rw [hsplit, intervalIntegral.integral_const_mul, hexp_int]
    have hmul : Real.exp (-α * t) * (Real.exp (α * t) - 1) = 1 - Real.exp (-α * t) := by
      rw [mul_sub, ← Real.exp_add, mul_one]
      have : -α * t + α * t = 0 := by ring
      rw [this, Real.exp_zero]
    calc K * B * Real.exp (-α * t) * ((Real.exp (α * t) - 1) / α)
        = K * B / α * (Real.exp (-α * t) * (Real.exp (α * t) - 1)) := by ring
      _ = K * B / α * (1 - Real.exp (-α * t)) := by rw [hmul]
  calc ‖∫ s in (0 : ℝ)..t, Φ t s (h s)‖
      ≤ K * B / α * (1 - Real.exp (-α * t)) := h2 ▸ h1
    _ ≤ K * B / α * 1 := by
      have hexp : 0 < Real.exp (-α * t) := Real.exp_pos _
      gcongr
      linarith
    _ = K * B / α := mul_one _

/-- **Duhamel differentiation**: for continuous `h : ℝ → Vec n` on `[0, ∞)` and `t ≥ 0`, the
integral `u(t) = ∫_0^t Φ(t, s) h(s) ds` satisfies `u'(t) = A(t) u(t) + h(t)` within `Ici 0`. -/
theorem hasDerivWithinAt_duhamelIntegral {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    (hΦ : IsTransitionMatrix A Φ) {h : ℝ → Vec n} (hh : ContinuousOn h (Ici (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, Φ u s (h s))
      (A t (∫ s in (0 : ℝ)..t, Φ t s (h s)) + h t) (Ici (0 : ℝ)) t := by
  set g : ℝ → Vec n := fun s ↦ Φ 0 (max s 0) (h (max s 0)) with hg_def
  have hg_cont : Continuous g := by
    have hmax : Continuous (fun s : ℝ ↦ max s 0) := continuous_id.max continuous_const
    have hphi : Continuous (fun s : ℝ ↦ Φ 0 (max s 0)) :=
      hΦ.continuous_phi.comp (continuous_const.prodMk hmax)
    have hh' : Continuous (fun s : ℝ ↦ h (max s 0)) :=
      hh.comp_continuous hmax fun s ↦ le_max_right s 0
    exact hphi.clm_apply hh'
  have hfactor : ∀ u ∈ Ici (0 : ℝ),
      (∫ s in (0 : ℝ)..u, Φ u s (h s)) = Φ u 0 (∫ s in (0 : ℝ)..u, g s) := by
    intro u hu
    have hint : IntervalIntegrable g volume 0 u := hg_cont.intervalIntegrable 0 u
    rw [← (Φ u 0).intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs0 : 0 ≤ s := by
      rw [uIcc_of_le hu] at hs
      exact hs.1
    have hcomp := congr_arg (fun L : LinOp n ↦ L (h s)) (hΦ.phi_comp u 0 s hu le_rfl hs0)
    simpa [hg_def, max_eq_left hs0] using hcomp.symm
  have hphi_deriv : HasDerivWithinAt (fun u ↦ Φ u 0) ((A t).comp (Φ t 0)) (Ici (0 : ℝ)) t :=
    hasDerivWithinAt_linOp_of_basis fun i ↦ by
      simpa using (hΦ.hasDerivAt_left t 0 ht le_rfl
        (EuclideanSpace.basisFun (Fin n) ℝ i)).hasDerivWithinAt (s := Ici (0 : ℝ))
  have hint_deriv : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g t) (Ici (0 : ℝ)) t :=
    (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).hasDerivWithinAt
  have hprod := hphi_deriv.clm_apply hint_deriv
  have hsimp : Φ t 0 (g t) = h t := by
    have hcomp := congr_arg (fun L : LinOp n ↦ L (h t)) (hΦ.phi_comp t 0 t ht le_rfl ht)
    rw [hΦ.phi_self t ht] at hcomp
    simpa [hg_def, max_eq_left ht] using hcomp
  refine (hprod.congr hfactor (hfactor t ht)).congr_deriv ?_
  rw [ContinuousLinearMap.comp_apply, ← hfactor t ht, hsimp]

/-- **Variation of constants** (`main.tex:185, 256, 318`): if `u : ℝ → Vec n` solves
`u'(r) = A(r) u(r) + h(r)` on `[0, ∞)` with `h` continuous on `[0, ∞)`, then for all `t, s ≥ 0`,
`u(t) = Φ(t, s) u(s) + ∫_s^t Φ(t, r) h(r) dr`. -/
theorem variation_of_constants {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    (hΦ : IsTransitionMatrix A Φ) {u h : ℝ → Vec n}
    (hh : ContinuousOn h (Ici (0 : ℝ)))
    (hu : ∀ r : ℝ, 0 ≤ r → HasDerivAt u (A r (u r) + h r) r)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    u t = Φ t s (u s) + ∫ r in s..t, Φ t r (h r) := by
  have hderiv : ∀ r ∈ uIcc s t, HasDerivAt (fun σ ↦ Φ t σ (u σ)) (Φ t r (h r)) r := by
    intro r hr
    have hr0 : 0 ≤ r := le_trans (le_min hs ht) hr.1
    have hphi_r : HasDerivAt (fun σ ↦ Φ t σ) (-(Φ t r).comp (A r)) r := by
      rw [← hasDerivWithinAt_univ]
      exact hasDerivWithinAt_linOp_of_basis fun i ↦ by
        simpa using (hΦ.hasDerivAt_right t r ht hr0
          (EuclideanSpace.basisFun (Fin n) ℝ i)).hasDerivWithinAt (s := univ)
    have hprod := hphi_r.clm_apply (hu r hr0)
    refine hprod.congr_deriv ?_
    simp [map_add]
  have hint : IntervalIntegrable (fun r ↦ Φ t r (h r)) volume s t :=
    intervalIntegrable_phi_apply hΦ hh hs ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hΦ.phi_self t ht, ContinuousLinearMap.id_apply] at hftc
  exact eq_add_of_sub_eq' hftc.symm

/-- Variation-of-constants integral operator on `ℝ≥0 →ᵇ Vec n` for the parameterized nonlinear
system (2.4) `x' = A(t) x + g(t, x, η)` with initial value `x₀`:
`(volterraOp Φ g x₀ η φ)(t) = Φ(t, 0) x₀ + ∫_0^t Φ(t, s) g(s, φ(s), η) ds`. -/
def volterraOp {n : ℕ} {B : Type*} [TopologicalSpace B]
    {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n} {K α γ_g K₀ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hP1 : SatisfiesP1 Φ K α)
    (g : ℝ → Vec n → B → Vec n)
    (hg_cont : Continuous (fun p : ℝ × Vec n × B ↦ g p.1 p.2.1 p.2.2))
    (hγ_g : 0 ≤ γ_g)
    (hg_lip : ∀ t : ℝ, 0 ≤ t → ∀ η : B, ∀ x₁ x₂ : Vec n,
      ‖g t x₁ η - g t x₂ η‖ ≤ γ_g * ‖x₁ - x₂‖)
    (hK₀ : 0 ≤ K₀) (hg0 : ∀ t : ℝ, 0 ≤ t → ∀ η : B, ‖g t 0 η‖ ≤ K₀)
    (x₀ : Vec n) (η : B) (φ : ℝ≥0 →ᵇ Vec n) : ℝ≥0 →ᵇ Vec n :=
  have hcont_g : ContinuousOn (fun s : ℝ ↦ g s (φ s.toNNReal) η) (Ici (0 : ℝ)) := by
    have h1 : Continuous (fun s : ℝ ↦ (s, φ s.toNNReal, η)) :=
      continuous_id.prodMk ((φ.continuous.comp continuous_real_toNNReal).prodMk continuous_const)
    exact (hg_cont.comp h1).continuousOn
  have hcont_int : ContinuousOn (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, Φ u s (g s (φ s.toNNReal) η))
      (Ici (0 : ℝ)) := fun t ht ↦
    (hasDerivWithinAt_duhamelIntegral hΦ hcont_g ht).continuousWithinAt
  have hcont_all : Continuous (fun t : ℝ≥0 ↦
      Φ (t : ℝ) 0 x₀ + ∫ s in (0 : ℝ)..(t : ℝ), Φ (t : ℝ) s (g s (φ s.toNNReal) η)) := by
    have h1 : Continuous (fun t : ℝ≥0 ↦ Φ (t : ℝ) 0 x₀) :=
      (hΦ.continuous_phi.comp (NNReal.continuous_coe.prodMk continuous_const)).clm_apply
        continuous_const
    have h2 : Continuous (fun t : ℝ≥0 ↦
        ∫ s in (0 : ℝ)..(t : ℝ), Φ (t : ℝ) s (g s (φ s.toNNReal) η)) :=
      hcont_int.comp_continuous NNReal.continuous_coe fun t ↦ t.2
    exact h1.add h2
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : ℝ≥0 ↦ Φ (t : ℝ) 0 x₀ + ∫ s in (0 : ℝ)..(t : ℝ), Φ (t : ℝ) s (g s (φ s.toNNReal) η))
    hcont_all
    (K * ‖x₀‖ + K * (γ_g * ‖φ‖ + K₀) / α)
    fun t ↦ by
      obtain ⟨hK, hα, hΦb⟩ := (satisfiesP1_iff Φ K α).mp hP1
      have h1 : ‖Φ (t : ℝ) 0 x₀‖ ≤ K * ‖x₀‖ := by
        calc ‖Φ (t : ℝ) 0 x₀‖ ≤ ‖Φ (t : ℝ) 0‖ * ‖x₀‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (K * Real.exp (-α * ((t : ℝ) - 0))) * ‖x₀‖ :=
            mul_le_mul_of_nonneg_right (hΦb t 0 le_rfl t.2) (norm_nonneg _)
          _ ≤ (K * 1) * ‖x₀‖ := by
            have hexp : Real.exp (-α * ((t : ℝ) - 0)) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              have ht0 : (0 : ℝ) ≤ t := t.2
              nlinarith
            gcongr
          _ = K * ‖x₀‖ := by ring
      have h2 : ‖∫ s in (0 : ℝ)..(t : ℝ), Φ (t : ℝ) s (g s (φ s.toNNReal) η)‖ ≤
          K * (γ_g * ‖φ‖ + K₀) / α := by
        refine norm_duhamelIntegral_le hP1 t.2 (by positivity) fun s hs ↦ ?_
        have hsub := hg_lip s hs.1 η (φ s.toNNReal) 0
        rw [sub_zero] at hsub
        calc ‖g s (φ s.toNNReal) η‖
            = ‖(g s (φ s.toNNReal) η - g s 0 η) + g s 0 η‖ := by rw [sub_add_cancel]
          _ ≤ ‖g s (φ s.toNNReal) η - g s 0 η‖ + ‖g s 0 η‖ := norm_add_le _ _
          _ ≤ γ_g * ‖φ s.toNNReal‖ + K₀ := add_le_add hsub (hg0 s hs.1 η)
          _ ≤ γ_g * ‖φ‖ + K₀ := by
            gcongr
            exact BoundedContinuousFunction.norm_coe_le_norm φ s.toNNReal
      exact (norm_add_le _ _).trans (add_le_add h1 h2)

@[simp]
theorem volterraOp_apply {n : ℕ} {B : Type*} [TopologicalSpace B]
    {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n} {K α γ_g K₀ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hP1 : SatisfiesP1 Φ K α)
    (g : ℝ → Vec n → B → Vec n)
    (hg_cont : Continuous (fun p : ℝ × Vec n × B ↦ g p.1 p.2.1 p.2.2))
    (hγ_g : 0 ≤ γ_g)
    (hg_lip : ∀ t : ℝ, 0 ≤ t → ∀ η : B, ∀ x₁ x₂ : Vec n,
      ‖g t x₁ η - g t x₂ η‖ ≤ γ_g * ‖x₁ - x₂‖)
    (hK₀ : 0 ≤ K₀) (hg0 : ∀ t : ℝ, 0 ≤ t → ∀ η : B, ‖g t 0 η‖ ≤ K₀)
    (x₀ : Vec n) (η : B) (φ : ℝ≥0 →ᵇ Vec n) (t : ℝ≥0) :
    volterraOp hΦ hP1 g hg_cont hγ_g hg_lip hK₀ hg0 x₀ η φ t =
      Φ (t : ℝ) 0 x₀ + ∫ s in (0 : ℝ)..(t : ℝ), Φ (t : ℝ) s (g s (φ s.toNNReal) η) := by
  rfl

/-- Contraction estimate for `volterraOp` when `K * γ_g < α`. -/
theorem contractingWith_volterraOp {n : ℕ} {B : Type*} [TopologicalSpace B]
    {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n} {K α γ_g K₀ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hP1 : SatisfiesP1 Φ K α)
    (g : ℝ → Vec n → B → Vec n)
    (hg_cont : Continuous (fun p : ℝ × Vec n × B ↦ g p.1 p.2.1 p.2.2))
    (hγ_g : 0 ≤ γ_g)
    (hg_lip : ∀ t : ℝ, 0 ≤ t → ∀ η : B, ∀ x₁ x₂ : Vec n,
      ‖g t x₁ η - g t x₂ η‖ ≤ γ_g * ‖x₁ - x₂‖)
    (hK₀ : 0 ≤ K₀) (hg0 : ∀ t : ℝ, 0 ≤ t → ∀ η : B, ‖g t 0 η‖ ≤ K₀)
    (hsmall : K * γ_g < α) (x₀ : Vec n) (η : B) :
    ContractingWith (Real.toNNReal (K * γ_g / α))
      (volterraOp hΦ hP1 g hg_cont hγ_g hg_lip hK₀ hg0 x₀ η) := by
  obtain ⟨hK, hα, _⟩ := (satisfiesP1_iff Φ K α).mp hP1
  have hnonneg : 0 ≤ K * γ_g / α := by positivity
  have hlt1 : K * γ_g / α < 1 := (div_lt_one hα).mpr hsmall
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun φ₁ φ₂ ↦ ?_⟩
  · exact NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal _ hnonneg, NNReal.coe_one]; exact hlt1)
  · refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t ↦ ?_
    rw [volterraOp_apply, volterraOp_apply, dist_eq_norm, add_sub_add_left_eq_sub]
    have hc1 : ContinuousOn (fun s : ℝ ↦ g s (φ₁ s.toNNReal) η) (Ici (0 : ℝ)) :=
      (hg_cont.comp (continuous_id.prodMk
        ((φ₁.continuous.comp continuous_real_toNNReal).prodMk continuous_const))).continuousOn
    have hc2 : ContinuousOn (fun s : ℝ ↦ g s (φ₂ s.toNNReal) η) (Ici (0 : ℝ)) :=
      (hg_cont.comp (continuous_id.prodMk
        ((φ₂.continuous.comp continuous_real_toNNReal).prodMk continuous_const))).continuousOn
    have hsub : (∫ s in (0 : ℝ)..(t : ℝ), Φ (t : ℝ) s (g s (φ₁ s.toNNReal) η)) -
        (∫ s in (0 : ℝ)..(t : ℝ), Φ (t : ℝ) s (g s (φ₂ s.toNNReal) η)) =
        ∫ s in (0 : ℝ)..(t : ℝ), Φ (t : ℝ) s (g s (φ₁ s.toNNReal) η - g s (φ₂ s.toNNReal) η) := by
      have hi1 := intervalIntegrable_phi_apply hΦ hc1 le_rfl t.2 (t := (t : ℝ))
      have hi2 := intervalIntegrable_phi_apply hΦ hc2 le_rfl t.2 (t := (t : ℝ))
      exact (intervalIntegral.integral_sub hi1 hi2).symm.trans
        (intervalIntegral.integral_congr fun s _ ↦ (map_sub _ _ _).symm)
    rw [hsub]
    calc ‖∫ s in (0 : ℝ)..(t : ℝ),
            Φ (t : ℝ) s (g s (φ₁ s.toNNReal) η - g s (φ₂ s.toNNReal) η)‖
        ≤ K * (γ_g * dist φ₁ φ₂) / α := by
          refine norm_duhamelIntegral_le hP1 t.2 (by positivity) fun s hs ↦ ?_
          calc ‖g s (φ₁ s.toNNReal) η - g s (φ₂ s.toNNReal) η‖
              ≤ γ_g * ‖φ₁ s.toNNReal - φ₂ s.toNNReal‖ := hg_lip s hs.1 η _ _
            _ = γ_g * dist (φ₁ s.toNNReal) (φ₂ s.toNNReal) := by rw [dist_eq_norm]
            _ ≤ γ_g * dist φ₁ φ₂ :=
              mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist _) hγ_g
      _ = (Real.toNNReal (K * γ_g / α) : ℝ) * dist φ₁ φ₂ := by
          rw [Real.coe_toNNReal _ hnonneg]
          ring

/-- **Proposition 2.2** (`\label{10}`, `main.tex:166-189`, with `X(0, η) = 0`):
Under **(P1)** and hypotheses (2)--(3) with `K * γ_g < α` (note that hypothesis (1), boundedness
of `t ↦ g(t, x, η)` for fixed `(x, η)`, follows immediately from (2) and (3)), for any fixed `η`
in a topological parameter space `B` (in particular, any Banach space `B`), there exists a unique
bounded continuous function `X : ℝ≥0 →ᵇ Vec n` solving the Volterra integral equation
`X(t) = ∫_0^t Φ(t, s) g(s, X(s), η) ds`. Moreover, `t ↦ X(t)` solves `x' = A(t) x + g(t, x, η)`
on `ℝ⁺` with `X(0) = 0`. -/
theorem proposition_2_2 {n : ℕ} {B : Type*} [TopologicalSpace B]
    {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n} {K α γ_g K₀ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hP1 : SatisfiesP1 Φ K α)
    (g : ℝ → Vec n → B → Vec n)
    (hg_cont : Continuous (fun p : ℝ × Vec n × B ↦ g p.1 p.2.1 p.2.2))
    (hγ_g : 0 < γ_g)
    (hg_lip : ∀ t : ℝ, 0 ≤ t → ∀ η : B, ∀ x₁ x₂ : Vec n,
      ‖g t x₁ η - g t x₂ η‖ ≤ γ_g * ‖x₁ - x₂‖)
    (hK₀ : 0 ≤ K₀) (hg0 : ∀ t : ℝ, 0 ≤ t → ∀ η : B, ‖g t 0 η‖ ≤ K₀)
    (hsmall : K * γ_g < α) (η : B) :
    ∃! X : ℝ≥0 →ᵇ Vec n,
      (∀ t : ℝ≥0, X t = ∫ s in (0 : ℝ)..(t : ℝ), Φ (t : ℝ) s (g s (X s.toNNReal) η)) ∧
      (∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt (fun u ↦ X u.toNNReal)
          (A t (X t.toNNReal) + g t (X t.toNNReal) η) (Ici (0 : ℝ)) t) := by
  have hcontr := contractingWith_volterraOp hΦ hP1 g hg_cont hγ_g.le hg_lip hK₀ hg0 hsmall 0 η
  let X := hcontr.fixedPoint _
  have hfix : ∀ t : ℝ≥0, X t = ∫ s in (0 : ℝ)..(t : ℝ), Φ (t : ℝ) s (g s (X s.toNNReal) η) := by
    intro t
    have h := congr_arg (fun φ : ℝ≥0 →ᵇ Vec n ↦ φ t) hcontr.fixedPoint_isFixedPt
    simpa [volterraOp_apply] using h.symm
  refine ⟨X, ⟨hfix, ?_⟩, ?_⟩
  · intro t ht
    have hc : ContinuousOn (fun s : ℝ ↦ g s (X s.toNNReal) η) (Ici (0 : ℝ)) :=
      (hg_cont.comp (continuous_id.prodMk
        ((X.continuous.comp continuous_real_toNNReal).prodMk continuous_const))).continuousOn
    have hd := hasDerivWithinAt_duhamelIntegral hΦ hc ht
    have heq : ∀ u ∈ Ici (0 : ℝ),
        X u.toNNReal = ∫ s in (0 : ℝ)..u, Φ u s (g s (X s.toNNReal) η) := by
      intro u hu
      simpa [Real.coe_toNNReal u hu] using hfix u.toNNReal
    refine (hd.congr heq (heq t ht)).congr_deriv ?_
    rw [← heq t ht]
  · intro Y ⟨hY, _⟩
    refine hcontr.fixedPoint_unique ?_
    exact BoundedContinuousFunction.ext fun t ↦ by
      simpa [volterraOp_apply] using (hY t).symm

/-- **General Grönwall comparison** (sharp repair of Proposition 2.4 `\label{1}`,
`main.tex:201-207`, for all `t, s ≥ 0` using `‖A(u)‖ ≤ M` and Lipschitz constant `γ_h`):
`‖η - η̄‖ * e^{-(M + γ_h)|t - s|} ≤ ‖y(t, s, η) - y(t, s, η̄)‖` and
`‖y(t, s, η) - y(t, s, η̄)‖ ≤ ‖η - η̄‖ * e^{(M + γ_h)|t - s|}`. -/
theorem proposition_2_4_repaired_gronwall {n : ℕ} {A : ℝ → LinOp n} {h : ℝ → Vec n → Vec n}
    {y : ℝ → ℝ → Vec n → Vec n} {M γ_h : ℝ}
    (hy : IsNonlinearFlow A h y)
    (hA : ∀ u : ℝ, 0 ≤ u → ‖A u‖ ≤ M)
    (hh_lip : ∀ u : ℝ, 0 ≤ u → ∀ v₁ v₂ : Vec n, ‖h u v₁ - h u v₂‖ ≤ γ_h * ‖v₁ - v₂‖)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (η ηbar : Vec n) :
    ‖η - ηbar‖ * Real.exp (-(M + γ_h) * |t - s|) ≤ ‖y t s η - y t s ηbar‖ ∧
    ‖y t s η - y t s ηbar‖ ≤ ‖η - ηbar‖ * Real.exp ((M + γ_h) * |t - s|) := by
  have hcont_y_fst : ∀ a : ℝ, ∀ v : Vec n, Continuous (fun u ↦ y u a v) := fun a v ↦
    hy.continuous_y.comp (continuous_id.prodMk (continuous_const (y := (a, v))))
  have hfwd : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ v₁ v₂ : Vec n,
      ‖y b a v₁ - y b a v₂‖ ≤ ‖v₁ - v₂‖ * Real.exp ((M + γ_h) * (b - a)) := by
    intro a b ha hab v₁ v₂
    set d : ℝ → Vec n := fun u ↦ y u a v₁ - y u a v₂
    set d' : ℝ → Vec n := fun u ↦ (A u (y u a v₁) + h u (y u a v₁)) -
      (A u (y u a v₂) + h u (y u a v₂))
    have hd_cont : ContinuousOn d (Icc a b) :=
      ((hcont_y_fst a v₁).sub (hcont_y_fst a v₂)).continuousOn
    have hd_deriv : ∀ u ∈ Ico a b, HasDerivWithinAt d (d' u) (Ici u) u := by
      intro u hu
      have hu0 : 0 ≤ u := le_trans ha hu.1
      exact ((hy.hasDerivAt_y u a hu0 ha v₁).sub (hy.hasDerivAt_y u a hu0 ha v₂)).hasDerivWithinAt
    have hd_init : ‖d a‖ ≤ ‖v₁ - v₂‖ := by simp [d, hy.y_self a ha]
    have hd_bound : ∀ u ∈ Ico a b, ‖d' u‖ ≤ (M + γ_h) * ‖d u‖ + 0 := by
      intro u hu
      have hu0 : 0 ≤ u := le_trans ha hu.1
      rw [add_zero]
      have hrew : d' u = A u (d u) + (h u (y u a v₁) - h u (y u a v₂)) := by
        simp only [d', d, map_sub]; abel
      rw [hrew]
      calc ‖A u (d u) + (h u (y u a v₁) - h u (y u a v₂))‖
          ≤ ‖A u (d u)‖ + ‖h u (y u a v₁) - h u (y u a v₂)‖ := norm_add_le _ _
        _ ≤ ‖A u‖ * ‖d u‖ + γ_h * ‖d u‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (hh_lip u hu0 _ _)
        _ ≤ M * ‖d u‖ + γ_h * ‖d u‖ := by gcongr; exact hA u hu0
        _ = (M + γ_h) * ‖d u‖ := by ring
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hd_cont hd_deriv hd_init hd_bound b
      ⟨hab, le_rfl⟩
    simpa [gronwallBound_ε0] using hgr
  have hbwd : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ v₁ v₂ : Vec n,
      ‖y a b v₁ - y a b v₂‖ ≤ ‖v₁ - v₂‖ * Real.exp ((M + γ_h) * (b - a)) := by
    intro a b ha hab v₁ v₂
    set d : ℝ → Vec n := fun τ ↦ y (b - τ) b v₁ - y (b - τ) b v₂
    set d' : ℝ → Vec n := fun τ ↦ -((A (b - τ) (y (b - τ) b v₁) + h (b - τ) (y (b - τ) b v₁)) -
      (A (b - τ) (y (b - τ) b v₂) + h (b - τ) (y (b - τ) b v₂)))
    have hd_cont : ContinuousOn d (Icc 0 (b - a)) :=
      (((hcont_y_fst b v₁).comp (continuous_const.sub continuous_id)).sub
        ((hcont_y_fst b v₂).comp (continuous_const.sub continuous_id))).continuousOn
    have hd_deriv : ∀ τ ∈ Ico 0 (b - a), HasDerivWithinAt d (d' τ) (Ici τ) τ := by
      intro τ hτ
      have hu0 : 0 ≤ b - τ := by linarith [hτ.2]
      have hb0 : 0 ≤ b := le_trans ha hab
      have hsub_d : HasDerivAt (fun x : ℝ ↦ b - x) (-1) τ := by
        simpa using (hasDerivAt_id τ).const_sub b
      have h1 := (hy.hasDerivAt_y (b - τ) b hu0 hb0 v₁).scomp τ hsub_d
      have h2 := (hy.hasDerivAt_y (b - τ) b hu0 hb0 v₂).scomp τ hsub_d
      refine (h1.sub h2).hasDerivWithinAt.congr_deriv ?_
      simp only [d', neg_smul, one_smul]
      abel
    have hd_init : ‖d 0‖ ≤ ‖v₁ - v₂‖ := by simp [d, hy.y_self b (le_trans ha hab)]
    have hd_bound : ∀ τ ∈ Ico 0 (b - a), ‖d' τ‖ ≤ (M + γ_h) * ‖d τ‖ + 0 := by
      intro τ hτ
      have hu0 : 0 ≤ b - τ := by linarith [hτ.2]
      rw [add_zero, norm_neg]
      have hrew : (A (b - τ) (y (b - τ) b v₁) + h (b - τ) (y (b - τ) b v₁)) -
          (A (b - τ) (y (b - τ) b v₂) + h (b - τ) (y (b - τ) b v₂)) =
          A (b - τ) (d τ) + (h (b - τ) (y (b - τ) b v₁) - h (b - τ) (y (b - τ) b v₂)) := by
        simp only [d, map_sub]; abel
      rw [hrew]
      calc ‖A (b - τ) (d τ) + (h (b - τ) (y (b - τ) b v₁) - h (b - τ) (y (b - τ) b v₂))‖
          ≤ ‖A (b - τ) (d τ)‖ + ‖h (b - τ) (y (b - τ) b v₁) - h (b - τ) (y (b - τ) b v₂)‖ :=
            norm_add_le _ _
        _ ≤ ‖A (b - τ)‖ * ‖d τ‖ + γ_h * ‖d τ‖ :=
            add_le_add (ContinuousLinearMap.le_opNorm _ _) (hh_lip (b - τ) hu0 _ _)
        _ ≤ M * ‖d τ‖ + γ_h * ‖d τ‖ := by gcongr; exact hA (b - τ) hu0
        _ = (M + γ_h) * ‖d τ‖ := by ring
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hd_cont hd_deriv hd_init hd_bound
      (b - a) ⟨sub_nonneg.mpr hab, le_rfl⟩
    simpa [d, gronwallBound_ε0] using hgr
  have hupper : ∀ t' s' : ℝ, 0 ≤ t' → 0 ≤ s' → ∀ v₁ v₂ : Vec n,
      ‖y t' s' v₁ - y t' s' v₂‖ ≤ ‖v₁ - v₂‖ * Real.exp ((M + γ_h) * |t' - s'|) := by
    intro t' s' ht' hs' v₁ v₂
    rcases le_total s' t' with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hfwd s' t' hs' hle v₁ v₂
    · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact hbwd t' s' ht' hle v₁ v₂
  refine ⟨?_, hupper t s ht hs η ηbar⟩
  have hrev := hupper s t hs ht (y t s η) (y t s ηbar)
  rw [hy.y_comp s t s hs ht hs η, hy.y_comp s t s hs ht hs ηbar,
    hy.y_self s hs η, hy.y_self s hs ηbar, abs_sub_comm] at hrev
  have hexp_pos : 0 < Real.exp ((M + γ_h) * |t - s|) := Real.exp_pos _
  have hmul : ‖η - ηbar‖ * Real.exp (-(M + γ_h) * |t - s|) =
      ‖η - ηbar‖ / Real.exp ((M + γ_h) * |t - s|) := by
    rw [neg_mul, Real.exp_neg, div_eq_mul_inv]
  rw [hmul, div_le_iff₀ hexp_pos]
  exact hrev

/-- **Sharp `(P1)`-based forward upper bound** (repair of the forward upper bound of
Proposition 2.4 `\label{1}`, `main.tex:201-207`): for `t ≥ s ≥ 0`, under **(P1)** and Lipschitz
perturbation `h` with constant `γ_h`,
`‖y(t, s, η) - y(t, s, η̄)‖ ≤ K * ‖η - η̄‖ * e^{(-α + K * γ_h) * (t - s)}`. -/
theorem proposition_2_4_repaired_p1_upper {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {h : ℝ → Vec n → Vec n} {y : ℝ → ℝ → Vec n → Vec n} {K α γ_h : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hP1 : SatisfiesP1 Φ K α) (hy : IsNonlinearFlow A h y)
    (hh_cont : Continuous (Function.uncurry h))
    (hγ : 0 ≤ γ_h) (hh_lip : ∀ u : ℝ, 0 ≤ u → ∀ v₁ v₂ : Vec n, ‖h u v₁ - h u v₂‖ ≤ γ_h * ‖v₁ - v₂‖)
    {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (η ηbar : Vec n) :
    ‖y t s η - y t s ηbar‖ ≤ K * ‖η - ηbar‖ * Real.exp ((-α + K * γ_h) * (t - s)) := by
  obtain ⟨hK, _, hΦb⟩ := (satisfiesP1_iff Φ K α).mp hP1
  have hcont_y_fst : ∀ v : Vec n, Continuous (fun u ↦ y u s v) := fun v ↦
    hy.continuous_y.comp (continuous_id.prodMk (continuous_const (y := (s, v))))
  set Δ : ℝ → Vec n := fun u ↦ y u s η - y u s ηbar
  set w : ℝ → ℝ := fun u ↦ Real.exp (α * u) * ‖Δ u‖
  have hΔ_cont : Continuous Δ := (hcont_y_fst η).sub (hcont_y_fst ηbar)
  have hw_cont : Continuous w :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hΔ_cont.norm
  have hint_ineq : ∀ u : ℝ, s ≤ u →
      w u ≤ K * Real.exp (α * s) * ‖η - ηbar‖ + K * γ_h * ∫ r in s..u, w r := by
    intro u hsu
    have hu0 : 0 ≤ u := le_trans hs hsu
    have hc1 : ContinuousOn (fun r ↦ h r (y r s η)) (Ici (0 : ℝ)) :=
      (hh_cont.comp (continuous_id.prodMk (hcont_y_fst η))).continuousOn
    have hc2 : ContinuousOn (fun r ↦ h r (y r s ηbar)) (Ici (0 : ℝ)) :=
      (hh_cont.comp (continuous_id.prodMk (hcont_y_fst ηbar))).continuousOn
    have hv1 := variation_of_constants hΦ hc1 (fun r hr ↦ hy.hasDerivAt_y r s hr hs η) hu0 hs
    have hv2 := variation_of_constants hΦ hc2 (fun r hr ↦ hy.hasDerivAt_y r s hr hs ηbar) hu0 hs
    rw [hy.y_self s hs η] at hv1
    rw [hy.y_self s hs ηbar] at hv2
    have hsub : Δ u = Φ u s (η - ηbar) +
        ∫ r in s..u, Φ u r (h r (y r s η) - h r (y r s ηbar)) := by
      have hi1 := intervalIntegrable_phi_apply hΦ hc1 hs hu0 (t := u)
      have hi2 := intervalIntegrable_phi_apply hΦ hc2 hs hu0 (t := u)
      calc Δ u = (Φ u s η - Φ u s ηbar) +
            ((∫ r in s..u, Φ u r (h r (y r s η))) - ∫ r in s..u, Φ u r (h r (y r s ηbar))) := by
            dsimp [Δ]; rw [hv1, hv2]; abel
        _ = Φ u s (η - ηbar) +
            ∫ r in s..u, (Φ u r (h r (y r s η)) - Φ u r (h r (y r s ηbar))) := by
            rw [map_sub, intervalIntegral.integral_sub hi1 hi2]
        _ = Φ u s (η - ηbar) + ∫ r in s..u, Φ u r (h r (y r s η) - h r (y r s ηbar)) := by
            congr 1
            refine intervalIntegral.integral_congr fun r _ ↦ (map_sub _ _ _).symm
    have hterm1 : ‖Φ u s (η - ηbar)‖ ≤ K * Real.exp (-α * (u - s)) * ‖η - ηbar‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hΦb u s hs hsu) (norm_nonneg _))
    have hterm2 : ‖∫ r in s..u, Φ u r (h r (y r s η) - h r (y r s ηbar))‖ ≤
        ∫ r in s..u, K * γ_h * Real.exp (-α * u) * w r := by
      have hiw : IntervalIntegrable (fun r ↦ K * γ_h * Real.exp (-α * u) * w r) volume s u :=
        (continuous_const.mul hw_cont).intervalIntegrable s u
      refine intervalIntegral.norm_integral_le_of_norm_le hsu (ae_of_all _ fun r hr ↦ ?_) hiw
      have hr0 : 0 ≤ r := le_trans hs hr.1.le
      calc ‖Φ u r (h r (y r s η) - h r (y r s ηbar))‖
          ≤ ‖Φ u r‖ * ‖h r (y r s η) - h r (y r s ηbar)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * Real.exp (-α * (u - r))) * (γ_h * ‖Δ r‖) :=
            mul_le_mul (hΦb u r hr0 hr.2) (hh_lip r hr0 _ _) (norm_nonneg _) (by positivity)
        _ = K * γ_h * Real.exp (-α * u) * w r := by
            dsimp [w]
            have hexp : Real.exp (-α * (u - r)) = Real.exp (-α * u) * Real.exp (α * r) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp]; ring
    have hnorm : ‖Δ u‖ ≤ K * Real.exp (-α * (u - s)) * ‖η - ηbar‖ +
        K * γ_h * Real.exp (-α * u) * ∫ r in s..u, w r := by
      rw [hsub]
      calc ‖Φ u s (η - ηbar) + ∫ r in s..u, Φ u r (h r (y r s η) - h r (y r s ηbar))‖
          ≤ ‖Φ u s (η - ηbar)‖ + ‖∫ r in s..u, Φ u r (h r (y r s η) - h r (y r s ηbar))‖ :=
            norm_add_le _ _
        _ ≤ K * Real.exp (-α * (u - s)) * ‖η - ηbar‖ +
            ∫ r in s..u, K * γ_h * Real.exp (-α * u) * w r := add_le_add hterm1 hterm2
        _ = K * Real.exp (-α * (u - s)) * ‖η - ηbar‖ +
            K * γ_h * Real.exp (-α * u) * ∫ r in s..u, w r := by
            rw [intervalIntegral.integral_const_mul]
    calc w u = Real.exp (α * u) * ‖Δ u‖ := rfl
      _ ≤ Real.exp (α * u) * (K * Real.exp (-α * (u - s)) * ‖η - ηbar‖ +
          K * γ_h * Real.exp (-α * u) * ∫ r in s..u, w r) :=
          mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
      _ = K * Real.exp (α * s) * ‖η - ηbar‖ + K * γ_h * ∫ r in s..u, w r := by
          have h1 : Real.exp (α * u) * Real.exp (-α * (u - s)) = Real.exp (α * s) := by
            rw [← Real.exp_add]; congr 1; ring
          have h2 : Real.exp (α * u) * Real.exp (-α * u) = 1 := by
            rw [← Real.exp_add]; simp
          calc Real.exp (α * u) * (K * Real.exp (-α * (u - s)) * ‖η - ηbar‖ +
                K * γ_h * Real.exp (-α * u) * ∫ r in s..u, w r)
              = K * (Real.exp (α * u) * Real.exp (-α * (u - s))) * ‖η - ηbar‖ +
                K * γ_h * (Real.exp (α * u) * Real.exp (-α * u)) * ∫ r in s..u, w r := by ring
            _ = K * Real.exp (α * s) * ‖η - ηbar‖ + K * γ_h * ∫ r in s..u, w r := by
                rw [h1, h2, mul_one]
  set C₀ : ℝ := K * Real.exp (α * s) * ‖η - ηbar‖
  set F : ℝ → ℝ := fun u ↦ C₀ + K * γ_h * ∫ r in s..u, w r
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (K * γ_h * w u) u := fun u ↦ by
    have hI := intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable s u)
      (hw_cont.stronglyMeasurableAtFilter _ _) hw_cont.continuousAt
    have h2 : HasDerivAt (fun x ↦ C₀ + K * γ_h * ∫ r in s..x, w r) (0 + K * γ_h * w u) u :=
      (hasDerivAt_const u C₀).add (hI.const_mul (K * γ_h))
    simpa [F] using h2
  have hF_nonneg : ∀ u : ℝ, s ≤ u → 0 ≤ F u := fun u hsu ↦
    le_trans (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (hint_ineq u hsu)
  have hF_gr : ∀ u ∈ Icc s t, ‖F u‖ ≤ gronwallBound C₀ (K * γ_h) 0 (u - s) := by
    refine norm_le_gronwallBound_of_norm_deriv_right_le
      (fun u _ ↦ (hF_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hF_deriv u).hasDerivWithinAt)
      ?_ (fun u hu ↦ ?_)
    · rw [Real.norm_of_nonneg (hF_nonneg s le_rfl)]
      simp [F]
    · rw [add_zero, Real.norm_of_nonneg (mul_nonneg (mul_nonneg hK hγ)
        (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))),
        Real.norm_of_nonneg (hF_nonneg u hu.1)]
      exact mul_le_mul_of_nonneg_left (hint_ineq u hu.1) (mul_nonneg hK hγ)
  have hwt : w t ≤ C₀ * Real.exp (K * γ_h * (t - s)) := by
    have hFt := hF_gr t ⟨hst, le_rfl⟩
    rw [Real.norm_of_nonneg (hF_nonneg t hst), gronwallBound_ε0] at hFt
    exact (hint_ineq t hst).trans hFt
  have hfinal : ‖Δ t‖ ≤ Real.exp (-α * t) * (C₀ * Real.exp (K * γ_h * (t - s))) := by
    have hmul := mul_le_mul_of_nonneg_left hwt (Real.exp_pos (-α * t)).le
    have hcancel : Real.exp (-α * t) * w t = ‖Δ t‖ := by
      dsimp [w]
      rw [← mul_assoc, ← Real.exp_add]
      simp
    rwa [hcancel] at hmul
  calc ‖Δ t‖ ≤ Real.exp (-α * t) * (C₀ * Real.exp (K * γ_h * (t - s))) := hfinal
    _ = K * ‖η - ηbar‖ * Real.exp ((-α + K * γ_h) * (t - s)) := by
      dsimp [C₀]
      have hexp : Real.exp (-α * t) * Real.exp (α * s) * Real.exp (K * γ_h * (t - s)) =
          Real.exp ((-α + K * γ_h) * (t - s)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      calc Real.exp (-α * t) * (K * Real.exp (α * s) * ‖η - ηbar‖ *
            Real.exp (K * γ_h * (t - s)))
          = K * ‖η - ηbar‖ *
            (Real.exp (-α * t) * Real.exp (α * s) * Real.exp (K * γ_h * (t - s))) := by ring
        _ = K * ‖η - ηbar‖ * Real.exp ((-α + K * γ_h) * (t - s)) := by rw [hexp]

/-- **Sharp `(P1)`-based backward lower bound** (repair of the backward lower bound of
Proposition 2.4 `\label{1}`, `main.tex:201-207`): for `0 ≤ t ≤ s` and `K > 0`,
`(1 / K) * ‖η - η̄‖ * e^{(-α + K * γ_h) * (t - s)} ≤ ‖y(t, s, η) - y(t, s, η̄)‖`. -/
theorem proposition_2_4_repaired_p1_lower {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {h : ℝ → Vec n → Vec n} {y : ℝ → ℝ → Vec n → Vec n} {K α γ_h : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hP1 : SatisfiesP1 Φ K α) (hK : 0 < K)
    (hy : IsNonlinearFlow A h y) (hh_cont : Continuous (Function.uncurry h))
    (hγ : 0 ≤ γ_h) (hh_lip : ∀ u : ℝ, 0 ≤ u → ∀ v₁ v₂ : Vec n, ‖h u v₁ - h u v₂‖ ≤ γ_h * ‖v₁ - v₂‖)
    {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (η ηbar : Vec n) :
    (1 / K) * ‖η - ηbar‖ * Real.exp ((-α + K * γ_h) * (t - s)) ≤ ‖y t s η - y t s ηbar‖ := by
  have hup := proposition_2_4_repaired_p1_upper hΦ hP1 hy hh_cont hγ hh_lip ht hts
    (y t s η) (y t s ηbar)
  have hs : 0 ≤ s := le_trans ht hts
  rw [hy.y_comp s t s hs ht hs η, hy.y_comp s t s hs ht hs ηbar,
    hy.y_self s hs η, hy.y_self s hs ηbar] at hup
  have hexp_pos : 0 < Real.exp ((-α + K * γ_h) * (s - t)) := Real.exp_pos _
  have hKexp_pos : 0 < K * Real.exp ((-α + K * γ_h) * (s - t)) := mul_pos hK hexp_pos
  have hrew : (1 / K) * ‖η - ηbar‖ * Real.exp ((-α + K * γ_h) * (t - s)) =
      ‖η - ηbar‖ / (K * Real.exp ((-α + K * γ_h) * (s - t))) := by
    have hneg : (-α + K * γ_h) * (t - s) = -((-α + K * γ_h) * (s - t)) := by ring
    rw [hneg, Real.exp_neg]
    field_simp
  rw [hrew, div_le_iff₀ hKexp_pos]
  linarith

/-- **Remark 2.3** (`\label{para los betas}`, `main.tex:195-197`):
Under **(P1)--(P3)** and `K * γ < α`, every solution `t ↦ y(t, τ, η)` of the nonlinear system
(2.2) is bounded on `ℝ⁺`, i.e., `∃ C : ℝ, ∀ t ≥ 0, ‖y(t, τ, η)‖ ≤ C`. -/
theorem remark_2_3_nonlinear_sol_bounded {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {y : ℝ → ℝ → Vec n → Vec n} {K α γ μ : ℝ}
    (hA_cont : Continuous A) (hΦ : IsTransitionMatrix A Φ) (hy : IsNonlinearFlow A f y)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) {τ : ℝ} (hτ : 0 ≤ τ) (η : Vec n) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ‖y t τ η‖ ≤ C := by
  obtain ⟨hf_cont, hγ, hf_lip⟩ := (satisfiesP2_iff f γ).mp hP2
  obtain ⟨hμ, hf0, _⟩ := (satisfiesP3_iff f μ).mp hP3
  let g : ℝ → Vec n → ℝ → Vec n := fun t x _ ↦ f t x
  have hg_cont : Continuous (fun p : ℝ × Vec n × ℝ ↦ g p.1 p.2.1 p.2.2) :=
    hf_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hcontr := contractingWith_volterraOp hΦ hP1 g hg_cont hγ
    (fun t ht _ x₁ x₂ ↦ hf_lip t ht x₁ x₂) hμ (fun t ht _ ↦ hf0 t ht) hsmall
    (y 0 τ η) (0 : ℝ)
  let Y : ℝ≥0 →ᵇ Vec n := hcontr.fixedPoint _
  have hY_eq : ∀ t : ℝ, 0 ≤ t →
      Y t.toNNReal = Φ t 0 (y 0 τ η) + ∫ s in (0 : ℝ)..t, Φ t s (f s (Y s.toNNReal)) := by
    intro t ht
    have h := congr_arg (fun φ : ℝ≥0 →ᵇ Vec n ↦ φ t.toNNReal) hcontr.fixedPoint_isFixedPt
    simpa [volterraOp_apply, Real.coe_toNNReal t ht, g] using h.symm
  have hY_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun u ↦ Y u.toNNReal) (A t (Y t.toNNReal) + f t (Y t.toNNReal))
        (Ici (0 : ℝ)) t := by
    intro t ht
    have hc : ContinuousOn (fun s : ℝ ↦ f s (Y s.toNNReal)) (Ici (0 : ℝ)) :=
      (hf_cont.comp (continuous_id.prodMk
        (Y.continuous.comp continuous_real_toNNReal))).continuousOn
    have h1 := (hΦ.hasDerivAt_left t 0 ht le_rfl (y 0 τ η)).hasDerivWithinAt (s := Ici (0 : ℝ))
    have h2 := hasDerivWithinAt_duhamelIntegral hΦ hc ht
    refine ((h1.add h2).congr (fun u hu ↦ hY_eq u hu) (hY_eq t ht)).congr_deriv ?_
    rw [hY_eq t ht, map_add]
    abel
  refine ⟨‖Y‖, fun t ht ↦ ?_⟩
  have hyeq : y t τ η = Y t.toNNReal := by
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hA_cont.continuousOn (s := Icc (0 : ℝ) t))
    let M_t : ℝ := max M₁ 0
    have hMt : ∀ u ∈ Icc (0 : ℝ) t, ‖A u‖ ≤ M_t := fun u hu ↦
      (hM₁ u hu).trans (le_max_left _ _)
    set d : ℝ → Vec n := fun u ↦ y u τ η - Y u.toNNReal
    set d' : ℝ → Vec n := fun u ↦ (A u (y u τ η) + f u (y u τ η)) -
      (A u (Y u.toNNReal) + f u (Y u.toNNReal))
    have hd_cont : ContinuousOn d (Icc 0 t) :=
      ((hy.continuous_y.comp (continuous_id.prodMk (continuous_const (y := (τ, η))))).sub
        (Y.continuous.comp continuous_real_toNNReal)).continuousOn
    have hd_deriv : ∀ u ∈ Ico (0 : ℝ) t, HasDerivWithinAt d (d' u) (Ici u) u := by
      intro u hu
      have h1 := (hy.hasDerivAt_y u τ hu.1 hτ η).hasDerivWithinAt (s := Ici u)
      have h2 := (hY_deriv u hu.1).mono (Ici_subset_Ici.mpr hu.1)
      exact h1.sub h2
    have hd_zero : d 0 = 0 := by
      have h0 := hY_eq 0 le_rfl
      rw [hΦ.phi_self 0 le_rfl, ContinuousLinearMap.id_apply, intervalIntegral.integral_same,
        add_zero] at h0
      simp only [d]
      rw [h0, sub_self]
    have hd_bound : ∀ u ∈ Ico (0 : ℝ) t, ‖d' u‖ ≤ (M_t + γ) * ‖d u‖ := by
      intro u hu
      have hrew : d' u = A u (d u) + (f u (y u τ η) - f u (Y u.toNNReal)) := by
        simp only [d', d, map_sub]; abel
      rw [hrew]
      calc ‖A u (d u) + (f u (y u τ η) - f u (Y u.toNNReal))‖
          ≤ ‖A u (d u)‖ + ‖f u (y u τ η) - f u (Y u.toNNReal)‖ := norm_add_le _ _
        _ ≤ ‖A u‖ * ‖d u‖ + γ * ‖d u‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (hf_lip u hu.1 _ _)
        _ ≤ M_t * ‖d u‖ + γ * ‖d u‖ := by gcongr; exact hMt u ⟨hu.1, hu.2.le⟩
        _ = (M_t + γ) * ‖d u‖ := by ring
    have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hd_cont hd_deriv hd_zero
      hd_bound t ⟨ht, le_rfl⟩
    exact sub_eq_zero.mp hzero
  rw [hyeq]
  exact BoundedContinuousFunction.norm_coe_le_norm Y t.toNNReal

/-- **Corollary 2.5** (`\label{100}`, `main.tex:211-222`):
Under the uniform bound (2.3) `‖A(s)‖ ≤ M`, the solutions `x(t, s, ξ) = Φ(t, s) ξ` of the linear
system (2.1) satisfy for all `t, s ≥ 0` and `ξ, ξ̄ ∈ ℝ^n`:
`‖ξ - ξ̄‖ * e^{-M |t - s|} ≤ ‖x(t, s, ξ) - x(t, s, ξ̄)‖ ≤ ‖ξ - ξ̄‖ * e^{M |t - s|}`. -/
theorem corollary_2_5 {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n} {M : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (ξ ξbar : Vec n) :
    ‖ξ - ξbar‖ * Real.exp (-M * |t - s|) ≤ ‖linearSol Φ t s ξ - linearSol Φ t s ξbar‖ ∧
    ‖linearSol Φ t s ξ - linearSol Φ t s ξbar‖ ≤ ‖ξ - ξbar‖ * Real.exp (M * |t - s|) := by
  have hy : IsNonlinearFlow A (fun _ _ ↦ 0) (linearSol Φ) :=
    { continuous_y := by
        have hc : Continuous (fun p : ℝ × ℝ × Vec n ↦ Φ p.1 p.2.1 p.2.2) :=
          (hΦ.continuous_phi.comp
            (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).clm_apply
            (continuous_snd.comp continuous_snd)
        simpa only [linearSol_apply] using hc
      y_self := fun τ hτ ξ ↦ linearSol_self hΦ hτ ξ
      y_comp := fun t s τ ht hs hτ ξ ↦ linearSol_comp hΦ ht hs hτ ξ
      hasDerivAt_y := fun t τ ht hτ ξ ↦ by
        simpa only [linearSol_apply, add_zero] using hΦ.hasDerivAt_left t τ ht hτ ξ }
  have h := proposition_2_4_repaired_gronwall (γ_h := 0) hy (fun u hu ↦ hA.norm_le hu)
    (fun _ _ _ _ ↦ by simp) ht hs ξ ξbar
  simpa using h

/-- Special case `ξ̄ = 0` of **Corollary 2.5** (`main.tex:219-221`):
`‖ξ‖ * e^{-M |t - s|} ≤ ‖x(t, s, ξ)‖ ≤ ‖ξ‖ * e^{M |t - s|}` for all `t, s ≥ 0`. -/
theorem corollary_2_5_zero {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n} {M : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (ξ : Vec n) :
    ‖ξ‖ * Real.exp (-M * |t - s|) ≤ ‖linearSol Φ t s ξ‖ ∧
    ‖linearSol Φ t s ξ‖ ≤ ‖ξ‖ * Real.exp (M * |t - s|) := by
  simpa [linearSol_zero] using corollary_2_5 hΦ hA ht hs ξ 0

/-- Corollary 2.5 implies that every linear solution `s ↦ x(s, τ, ξ)` is bounded on `ℝ⁺`
under **(P1)** and (2.3) (used in Lemma 3.4, `main.tex:462`). -/
theorem linearSol_bounded_on_Ici {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n} {K α M : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) {τ : ℝ} (hτ : 0 ≤ τ) (ξ : Vec n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → ‖linearSol Φ s τ ξ‖ ≤ C := by
  obtain ⟨hK, hα, hΦb⟩ := (satisfiesP1_iff Φ K α).mp hP1
  refine ⟨max 1 K * (‖ξ‖ * Real.exp (M * τ)), by positivity, fun s hs ↦ ?_⟩
  rcases le_total s τ with hle | hle
  · have h1 := (corollary_2_5_zero hΦ hA hs hτ ξ).2
    have habs : |s - τ| = τ - s := by rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    rw [habs] at h1
    have hexp : Real.exp (M * (τ - s)) ≤ Real.exp (M * τ) := by
      apply Real.exp_le_exp.mpr
      have hM : 0 ≤ M := hA.M_pos.le
      nlinarith
    calc ‖linearSol Φ s τ ξ‖ ≤ ‖ξ‖ * Real.exp (M * (τ - s)) := h1
      _ ≤ ‖ξ‖ * Real.exp (M * τ) := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
      _ = 1 * (‖ξ‖ * Real.exp (M * τ)) := (one_mul _).symm
      _ ≤ max 1 K * (‖ξ‖ * Real.exp (M * τ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have h1 : ‖linearSol Φ s τ ξ‖ ≤ K * Real.exp (-α * (s - τ)) * ‖ξ‖ := by
      rw [linearSol_apply]
      exact (ContinuousLinearMap.le_opNorm (Φ s τ) ξ).trans
        (mul_le_mul_of_nonneg_right (hΦb s τ hτ hle) (norm_nonneg _))
    have hexp1 : Real.exp (-α * (s - τ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith
    have hexp2 : 1 ≤ Real.exp (M * τ) := Real.one_le_exp (mul_nonneg hA.M_pos.le hτ)
    calc ‖linearSol Φ s τ ξ‖ ≤ K * Real.exp (-α * (s - τ)) * ‖ξ‖ := h1
      _ ≤ K * 1 * ‖ξ‖ := by gcongr
      _ = K * (‖ξ‖ * 1) := by ring
      _ ≤ K * (‖ξ‖ * Real.exp (M * τ)) := by gcongr
      _ ≤ max 1 K * (‖ξ‖ * Real.exp (M * τ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Papers.arxiv_2310_09936

end
