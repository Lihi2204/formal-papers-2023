/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk A Lorenz, Felix Schneppe, Lionel
   Tondji, "Linearly convergent adjoint free solution of least squares problems by random
   descent", arXiv:2306.01946v2, https://arxiv.org/abs/2306.01946, DOI:
   https://doi.org/10.1088/1361-6420/ad08ed. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_01946/README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Sequential Markov Random Iterations: Independence, Disintegration, and Recurrence Tools

Reusable stochastic-iteration infrastructure for random-direction iterative methods with i.i.d.
random directions `X : ℕ → Ω → E` (`iIndepFun X P` and `∀ k, HasLaw (X k) μ P`):

1. **Deterministic prefix trajectory & stochastic iterates**: `trajRec` and `seqIter` realize
   random updates `v^{k+1} = step k v^k (X k)` as measurable functions of finite prefixes
   `(X 0, …, X (k - 1))`.
2. **Independence and Fubini disintegration**: `indepFun_seqIter_next`,
   `hasLaw_seqIter_prod_next`, and `integral_seqIter_step_eq` disintegrate one-step expectations
   `E[φ (v^k, X k)] = E_P[∫ x, φ (v^k, x) ∂μ]`.
3. **Inductive product integrability & `L²` moment propagation**:
   `integrable_prod_seqIter_of_mul_bound`, `integrable_sq_seqIter_of_sq_bound`, and
   `memLp_two_seqIter_of_sq_bound` propagate second moments inductively under factorized growth
   bounds `‖step k v x‖² ≤ (C₁ * ‖v‖² + C₂) * g x` with `g ∈ L¹(μ)`.
4. **Scalar convergence & rate helpers**: `tendsto_of_antitone_nonneg`,
   `inf'_range_le_of_telescoping`, `le_pow_mul_of_step_le`, and `affine_contraction_le`.

## Main declarations

- `Papers.arxiv_2306_01946.trajRec`, `Papers.arxiv_2306_01946.trajRec_def`,
  `Papers.arxiv_2306_01946.trajRec_zero`, `Papers.arxiv_2306_01946.trajRec_succ`,
  `Papers.arxiv_2306_01946.measurable_trajRec`.
- `Papers.arxiv_2306_01946.seqIter`, `Papers.arxiv_2306_01946.seqIter_def`,
  `Papers.arxiv_2306_01946.seqIter_zero`, `Papers.arxiv_2306_01946.seqIter_succ`,
  `Papers.arxiv_2306_01946.seqIter_eq_trajRec`,
  `Papers.arxiv_2306_01946.aemeasurable_seqIter`.
- `Papers.arxiv_2306_01946.indepFun_seqIter_next`,
  `Papers.arxiv_2306_01946.hasLaw_seqIter_prod_next`,
  `Papers.arxiv_2306_01946.integral_seqIter_step_eq`.
- `Papers.arxiv_2306_01946.integrable_prod_seqIter_of_mul_bound`,
  `Papers.arxiv_2306_01946.integrable_sq_seqIter_of_sq_bound`,
  `Papers.arxiv_2306_01946.memLp_two_seqIter_of_sq_bound`.
- `Papers.arxiv_2306_01946.tendsto_of_antitone_nonneg`,
  `Papers.arxiv_2306_01946.inf'_range_le_of_telescoping`,
  `Papers.arxiv_2306_01946.le_pow_mul_of_step_le`,
  `Papers.arxiv_2306_01946.affine_contraction_le`.

## Source correspondence

Supports `ip_article.tex`:
- Section `\label{sec:sgd}`;
- Section `\label{sec:residual}`;
- Section `\label{sec:rd-convergence}`;
- Section `\label{sec:illposed}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_01946

open Filter MeasureTheory ProbabilityTheory

/-! ### Deterministic Prefix Trajectory and Random Sequential Iteration -/

section TrajectoryAndIter

variable {Ω E F : Type*}

/-- Deterministic `k`-step prefix evaluation of a time-dependent update rule
`step : ℕ → F → E → F` initialized at `v₀` on a prefix tuple `p : Fin k → E`. -/
def trajRec (step : ℕ → F → E → F) (v₀ : F) : (k : ℕ) → (Fin k → E) → F
  | 0, _ => v₀
  | k + 1, p =>
      step k (trajRec step v₀ k fun i : Fin k ↦ p i.castSucc) (p ⟨k, Nat.lt_succ_self k⟩)

/-- Definitional expansion of `trajRec`. -/
theorem trajRec_def (step : ℕ → F → E → F) (v₀ : F) (k : ℕ) (p : Fin k → E) :
    trajRec step v₀ k p = match k, p with
      | 0, _ => v₀
      | k + 1, p =>
          step k (trajRec step v₀ k fun i : Fin k ↦ p i.castSucc) (p ⟨k, Nat.lt_succ_self k⟩) := by
  cases k <;> rfl

@[simp, grind =]
theorem trajRec_zero (step : ℕ → F → E → F) (v₀ : F) (p : Fin 0 → E) :
    trajRec step v₀ 0 p = v₀ := by rfl

@[simp, grind =]
theorem trajRec_succ (step : ℕ → F → E → F) (v₀ : F) (k : ℕ) (p : Fin (k + 1) → E) :
    trajRec step v₀ (k + 1) p =
      step k (trajRec step v₀ k fun i : Fin k ↦ p i.castSucc) (p ⟨k, Nat.lt_succ_self k⟩) := by
  rfl

/-- Borel measurability of the deterministic prefix map `trajRec step v₀ k` whenever every
step map `Function.uncurry (step k)` is measurable. -/
theorem measurable_trajRec [MeasurableSpace E] [MeasurableSpace F]
    {step : ℕ → F → E → F} (hstep : ∀ k, Measurable (Function.uncurry (step k)))
    (v₀ : F) (k : ℕ) : Measurable (trajRec step v₀ k) := by
  induction k with
  | zero =>
      change Measurable (fun _ : Fin 0 → E ↦ v₀)
      exact measurable_const
  | succ k ih =>
      change Measurable (fun p : Fin (k + 1) → E ↦
        step k (trajRec step v₀ k fun i : Fin k ↦ p i.castSucc) (p ⟨k, Nat.lt_succ_self k⟩))
      have hpref : Measurable (fun p : Fin (k + 1) → E ↦
          trajRec step v₀ k fun i : Fin k ↦ p i.castSucc) :=
        ih.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc)
      have hlast : Measurable (fun p : Fin (k + 1) → E ↦ p ⟨k, Nat.lt_succ_self k⟩) :=
        measurable_pi_apply (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))
      exact (hstep k).comp (hpref.prodMk hlast)

/-- Random `k`-th iterate produced by applying `step k · (X k ω)` sequentially from `v₀`. -/
def seqIter (step : ℕ → F → E → F) (v₀ : F) (X : ℕ → Ω → E) : ℕ → Ω → F
  | 0, _ => v₀
  | k + 1, ω => step k (seqIter step v₀ X k ω) (X k ω)

/-- Definitional expansion of `seqIter`. -/
theorem seqIter_def (step : ℕ → F → E → F) (v₀ : F) (X : ℕ → Ω → E) (k : ℕ) (ω : Ω) :
    seqIter step v₀ X k ω = match k with
      | 0 => v₀
      | k + 1 => step k (seqIter step v₀ X k ω) (X k ω) := by
  cases k <;> rfl

@[simp, grind =]
theorem seqIter_zero (step : ℕ → F → E → F) (v₀ : F) (X : ℕ → Ω → E) (ω : Ω) :
    seqIter step v₀ X 0 ω = v₀ := by rfl

@[simp, grind =]
theorem seqIter_succ (step : ℕ → F → E → F) (v₀ : F) (X : ℕ → Ω → E) (k : ℕ) (ω : Ω) :
    seqIter step v₀ X (k + 1) ω = step k (seqIter step v₀ X k ω) (X k ω) := by rfl

/-- Representation of `seqIter step v₀ X k ω` via the deterministic prefix map `trajRec`. -/
theorem seqIter_eq_trajRec (step : ℕ → F → E → F) (v₀ : F) (X : ℕ → Ω → E) (k : ℕ) (ω : Ω) :
    seqIter step v₀ X k ω = trajRec step v₀ k fun i : Fin k ↦ X i.1 ω := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [seqIter_succ, trajRec_succ, ih]
      rfl

end TrajectoryAndIter

/-! ### Measurability, Prefix Independence, and Fubini Disintegration -/

section IndependenceAndDisintegration

variable {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
  {μ : Measure E} {P : Measure Ω} {X : ℕ → Ω → E}

/-- Almost-everywhere measurability of `seqIter step v₀ X k` when every `X i` has law `μ`
under `P` and every update `step i` is measurable. -/
theorem aemeasurable_seqIter (hX : ∀ i, HasLaw (X i) μ P)
    {step : ℕ → F → E → F} (hstep : ∀ k, Measurable (Function.uncurry (step k)))
    (v₀ : F) (k : ℕ) :
    AEMeasurable (seqIter step v₀ X k) P := by
  induction k with
  | zero => exact aemeasurable_const
  | succ k ih =>
      have hpair : AEMeasurable (fun ω ↦ (seqIter step v₀ X k ω, X k ω)) P :=
        ih.prodMk (hX k).aemeasurable
      exact (hstep k).comp_aemeasurable hpair

/-- Under mutually independent increments `iIndepFun X P` with `HasLaw (X i) μ P`, the
`k`-th iterate `seqIter step v₀ X k` is independent of the next sample `X k`. -/
theorem indepFun_seqIter_next (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    {step : ℕ → F → E → F} (hstep : ∀ k, Measurable (Function.uncurry (step k)))
    (v₀ : F) (k : ℕ) :
    seqIter step v₀ X k ⟂ᵢ[P] X k := by
  have hdisj : Disjoint (Finset.range k) {k} :=
    Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
  have hind_blocks :
      IndepFun (fun ω (i : ↑(Finset.range k)) ↦ X i.1 ω)
        (fun ω (j : ↑({k} : Finset ℕ)) ↦ X j.1 ω) P :=
    hind.indepFun_finset₀ (Finset.range k) {k} hdisj fun i ↦ (hX i).aemeasurable
  let g₁ : (↑(Finset.range k) → E) → F := fun p ↦
    trajRec step v₀ k fun i : Fin k ↦ p ⟨i.1, Finset.mem_range.mpr i.2⟩
  let g₂ : (↑({k} : Finset ℕ) → E) → E := fun q ↦ q ⟨k, Finset.mem_singleton_self k⟩
  have hg₁ : Measurable g₁ :=
    (measurable_trajRec hstep v₀ k).comp
      (measurable_pi_iff.mpr fun i ↦
        measurable_pi_apply (⟨i.1, Finset.mem_range.mpr i.2⟩ : ↑(Finset.range k)))
  have hg₂ : Measurable g₂ :=
    measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : ↑({k} : Finset ℕ))
  have hcomp := hind_blocks.comp hg₁ hg₂
  have hleft : (g₁ ∘ fun ω (i : ↑(Finset.range k)) ↦ X i.1 ω) = seqIter step v₀ X k := by
    ext ω
    exact (seqIter_eq_trajRec step v₀ X k ω).symm
  have hright : (g₂ ∘ fun ω (j : ↑({k} : Finset ℕ)) ↦ X j.1 ω) = X k := rfl
  rwa [hleft, hright] at hcomp

/-- The joint pair `(seqIter step v₀ X k, X k)` has product law
`(P.map (seqIter step v₀ X k)).prod μ`. -/
theorem hasLaw_seqIter_prod_next (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    {step : ℕ → F → E → F} (hstep : ∀ k, Measurable (Function.uncurry (step k)))
    (v₀ : F) (k : ℕ) :
    HasLaw (fun ω ↦ (seqIter step v₀ X k ω, X k ω))
      ((P.map (seqIter step v₀ X k)).prod μ) P := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hind_k := indepFun_seqIter_next hind hX hstep v₀ k
  have hV_law : HasLaw (seqIter step v₀ X k) (P.map (seqIter step v₀ X k)) P :=
    hasLaw_map (aemeasurable_seqIter hX hstep v₀ k)
  exact hind_k.hasLaw_prod hV_law (hX k)

/-- Fubini disintegration of a one-step observable `φ (seqIter step v₀ X k ω) (X k ω)` into
the iterated expectation over `P` and `μ`. -/
theorem integral_seqIter_step_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    {step : ℕ → F → E → F} (hstep : ∀ k, Measurable (Function.uncurry (step k)))
    (v₀ : F) (k : ℕ) {φ : F → E → G}
    (hφ : Integrable (Function.uncurry φ) ((P.map (seqIter step v₀ X k)).prod μ)) :
    ∫ ω, φ (seqIter step v₀ X k ω) (X k ω) ∂P =
      ∫ ω, ∫ x, φ (seqIter step v₀ X k ω) x ∂μ ∂P := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let _ : IsProbabilityMeasure μ := (hX k).isProbabilityMeasure_iff.mp inferInstance
  have hV := aemeasurable_seqIter hX hstep v₀ k
  have hlaw_prod := hasLaw_seqIter_prod_next hind hX hstep v₀ k
  have hcomp1 : (fun ω ↦ φ (seqIter step v₀ X k ω) (X k ω)) =
      Function.uncurry φ ∘ fun ω ↦ (seqIter step v₀ X k ω, X k ω) := rfl
  rw [hcomp1, hlaw_prod.integral_comp hφ.aestronglyMeasurable, integral_prod _ hφ]
  exact ((hasLaw_map hV).integral_comp hφ.aestronglyMeasurable.integral_prod_right').symm

/-- Product integrability criterion for `(v, x) ↦ φ v x` under
`(P.map (seqIter step v₀ X k)).prod μ` from a factorized bound `‖φ v x‖ ≤ f v * g x` with
`f (V k) ∈ L¹(P)` and `g ∈ L¹(μ)`. -/
theorem integrable_prod_seqIter_of_mul_bound {G : Type*} [NormedAddCommGroup G]
    (hX : ∀ i, HasLaw (X i) μ P)
    {step : ℕ → F → E → F} (hstep : ∀ k, Measurable (Function.uncurry (step k)))
    (v₀ : F) (k : ℕ) {φ : F → E → G}
    (hφ_meas : AEStronglyMeasurable (Function.uncurry φ)
      ((P.map (seqIter step v₀ X k)).prod μ))
    {f : F → ℝ} (hf_meas : AEStronglyMeasurable f (P.map (seqIter step v₀ X k)))
    (hf_int : Integrable (fun ω ↦ f (seqIter step v₀ X k ω)) P)
    {g : E → ℝ} (hg_int : Integrable g μ)
    (hbound : ∀ v x, ‖φ v x‖ ≤ f v * g x) :
    Integrable (Function.uncurry φ) ((P.map (seqIter step v₀ X k)).prod μ) := by
  have hV := aemeasurable_seqIter hX hstep v₀ k
  have hf_map : Integrable f (P.map (seqIter step v₀ X k)) :=
    (integrable_map_measure hf_meas hV).mpr hf_int
  refine (hf_map.mul_prod hg_int).mono' hφ_meas (Eventually.of_forall fun p ↦ ?_)
  exact hbound p.1 p.2

/-- Inductive `L²` integrability of `seqIter step v₀ X k` under a uniform quadratic growth bound
`‖step k v x‖ ^ 2 ≤ (C₁ * ‖v‖ ^ 2 + C₂) * g x` with `g ∈ L¹(μ)`. -/
theorem integrable_sq_seqIter_of_sq_bound
    [NormedAddCommGroup F] [BorelSpace F]
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    {step : ℕ → F → E → F} (hstep : ∀ k, Measurable (Function.uncurry (step k)))
    (v₀ : F) {g : E → ℝ} (hg_int : Integrable g μ)
    (hbound : ∀ k : ℕ, ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ v x, ‖step k v x‖ ^ 2 ≤ (C₁ * ‖v‖ ^ 2 + C₂) * g x) :
    ∀ k : ℕ, Integrable (fun ω ↦ ‖seqIter step v₀ X k ω‖ ^ 2) P := by
  let _ : IsProbabilityMeasure P := hind.isProbabilityMeasure
  intro k
  induction k with
  | zero => simp only [seqIter_zero]; exact integrable_const (μ := P) _
  | succ k ih =>
      obtain ⟨C₁, C₂, _, _, hk⟩ := hbound k
      let f : F → ℝ := fun v ↦ C₁ * ‖v‖ ^ 2 + C₂
      have hf_meas : AEStronglyMeasurable f (P.map (seqIter step v₀ X k)) := by
        have hm : Continuous f := by fun_prop
        exact hm.aestronglyMeasurable
      have hf_int : Integrable (fun ω ↦ f (seqIter step v₀ X k ω)) P :=
        (ih.const_mul C₁).add (integrable_const (μ := P) C₂)
      let φ : F → E → ℝ := fun v x ↦ ‖step k v x‖ ^ 2
      have hφ_meas : Measurable (Function.uncurry φ) :=
        ((continuous_norm.pow 2).measurable).comp (hstep k)
      have hφ_bound : ∀ v x, ‖φ v x‖ ≤ f v * g x := fun v x ↦ by
        change ‖‖step k v x‖ ^ 2‖ ≤ (C₁ * ‖v‖ ^ 2 + C₂) * g x
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hk v x
      have hprod_int : Integrable (Function.uncurry φ)
          ((P.map (seqIter step v₀ X k)).prod μ) :=
        integrable_prod_seqIter_of_mul_bound hX hstep v₀ k hφ_meas.aestronglyMeasurable
          hf_meas hf_int hg_int hφ_bound
      have hlaw := hasLaw_seqIter_prod_next hind hX hstep v₀ k
      exact hlaw.integrable_fun_comp hprod_int

/-- Inductive `MemLp (seqIter step v₀ X k) 2 P` under a uniform quadratic growth bound
`‖step k v x‖ ^ 2 ≤ (C₁ * ‖v‖ ^ 2 + C₂) * g x` with `g ∈ L¹(μ)`. -/
theorem memLp_two_seqIter_of_sq_bound
    [NormedAddCommGroup F] [BorelSpace F] [SecondCountableTopology F]
    (hind : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    {step : ℕ → F → E → F} (hstep : ∀ k, Measurable (Function.uncurry (step k)))
    (v₀ : F) {g : E → ℝ} (hg_int : Integrable g μ)
    (hbound : ∀ k : ℕ, ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ v x, ‖step k v x‖ ^ 2 ≤ (C₁ * ‖v‖ ^ 2 + C₂) * g x) (k : ℕ) :
    MemLp (seqIter step v₀ X k) 2 P :=
  (memLp_two_iff_integrable_sq_norm
    (aemeasurable_seqIter hX hstep v₀ k).aestronglyMeasurable).mpr
    (integrable_sq_seqIter_of_sq_bound hind hX hstep v₀ hg_int hbound k)

end IndependenceAndDisintegration

/-! ### Scalar Sequence Convergence, Telescoping, and Contraction Helpers -/

section ScalarRecurrences

/-- Any antitone sequence of nonnegative reals converges to a nonnegative limit `L`. -/
theorem tendsto_of_antitone_nonneg {f : ℕ → ℝ} (hant : Antitone f) (hnn : ∀ k, 0 ≤ f k) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto f atTop (nhds L) := by
  have hbdd : BddBelow (Set.range f) := ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ hnn k⟩
  have hlim : Tendsto f atTop (nhds (iInf f)) := tendsto_atTop_ciInf hant hbdd
  exact ⟨iInf f, le_ciInf hnn, hlim⟩

/-- Telescoping minimum estimate: if `0 ≤ b k`, `0 ≤ C`, and `a k ≤ C * (b k - b (k + 1))` for
all `k`, then for every `N ≥ 1`, `inf_{k < N} a k ≤ C * b 0 / N` and some index `k < N` attains
`a k ≤ C * b 0 / N`. -/
theorem inf'_range_le_of_telescoping {a b : ℕ → ℝ} {C : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hC : 0 ≤ C) (hb : ∀ k, 0 ≤ b k)
    (hstep : ∀ k, a k ≤ C * (b k - b (k + 1))) :
    (Finset.range N).inf' (Finset.nonempty_range_iff.mpr (by omega)) a ≤ C * b 0 / N ∧
      ∃ k < N, a k ≤ C * b 0 / N := by
  have hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsum_le : ∑ k ∈ Finset.range N, a k ≤ C * b 0 := by
    calc ∑ k ∈ Finset.range N, a k
        ≤ ∑ k ∈ Finset.range N, C * (b k - b (k + 1)) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = C * ∑ k ∈ Finset.range N, (b k - b (k + 1)) := by rw [← Finset.mul_sum]
      _ = C * (b 0 - b N) := by rw [Finset.sum_range_sub']
      _ ≤ C * b 0 := mul_le_mul_of_nonneg_left (sub_le_self _ (hb N)) hC
  have hmin_sum :
      (N : ℝ) * (Finset.range N).inf' hne a ≤ ∑ k ∈ Finset.range N, a k := by
    have hcard : (N : ℝ) * (Finset.range N).inf' hne a =
        ∑ _ ∈ Finset.range N, (Finset.range N).inf' hne a := by
      simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hcard]
    exact Finset.sum_le_sum fun k hk ↦ Finset.inf'_le a hk
  have hinf_le : (Finset.range N).inf' hne a ≤ C * b 0 / N :=
    (le_div_iff₀' hN_pos).mpr (hmin_sum.trans hsum_le)
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_inf' hne a
  exact ⟨hinf_le, k, Finset.mem_range.mp hk_mem, hk_eq ▸ hinf_le⟩

/-- Geometric bound `a k ≤ ρ ^ k * a 0` from `0 ≤ ρ` and `a (k + 1) ≤ ρ * a k`. -/
theorem le_pow_mul_of_step_le {a : ℕ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ k, a (k + 1) ≤ ρ * a k) (k : ℕ) :
    a k ≤ ρ ^ k * a 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc a (k + 1) ≤ ρ * a k := hstep k
        _ ≤ ρ * (ρ ^ k * a 0) := mul_le_mul_of_nonneg_left ih hρ
        _ = ρ ^ (k + 1) * a 0 := by rw [pow_succ']; ring

/-- Affine contraction bound `a k ≤ r ^ k * a 0 + C / (1 - r)` from `0 ≤ r < 1`, `0 ≤ C`, and
`a (k + 1) ≤ r * a k + C`. -/
theorem affine_contraction_le {a : ℕ → ℝ} {r C : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hC : 0 ≤ C) (hstep : ∀ k, a (k + 1) ≤ r * a k + C) (k : ℕ) :
    a k ≤ r ^ k * a 0 + C / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  induction k with
  | zero =>
      simp only [pow_zero, one_mul, le_add_iff_nonneg_right]
      exact div_nonneg hC h1r.le
  | succ k ih =>
      calc a (k + 1) ≤ r * a k + C := hstep k
        _ ≤ r * (r ^ k * a 0 + C / (1 - r)) + C :=
          add_le_add (mul_le_mul_of_nonneg_left ih hr0) le_rfl
        _ = r ^ (k + 1) * a 0 + C / (1 - r) := by
          rw [pow_succ']
          field_simp [h1r.ne']
          ring

end ScalarRecurrences

end Papers.arxiv_2306_01946

end
