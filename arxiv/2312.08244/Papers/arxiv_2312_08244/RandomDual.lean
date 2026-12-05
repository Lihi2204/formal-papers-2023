module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Capacity of the treelike
   sign perceptrons neural networks with one hidden layer – RDT based upper bounds",
   arXiv:2312.08244, https://arxiv.org/abs/2312.08244, DOI:
   https://doi.org/10.1109/tit.2026.3732615. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08244.Defs

import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Matrix.MeasurableSpace
import Papers.arxiv_2312_08244.RandomDualComparison
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Lipschitz
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Random Dual Concentration, Variance Bounds, and Theorem 1

Lipschitz continuity, Gaussian Poincaré variance bound, Gaussian log-Sobolev sub-Gaussian tail
concentration, finite-scale exponential upper bound on memorization probability, and asymptotic
memorization failure (**Theorem 1**, including the binary-label corollary) for `randomDual`, all
proved under standard Lean axioms.

## Main declarations

* `integrable_randomDual`, `variance_randomDual_le`,
  `measureReal_abs_randomDual_sub_integral_ge_le`.
* `integral_norm_pi_gaussianReal_bounds`, `variance_norm_pi_gaussianReal_le_one`.
* `measureReal_memorizesAllOnes_le_exp_of_integral_randomDual_ge`.
* `theorem_one_random_dual`, `theorem_one_random_dual_binary_labels`.

## Source correspondence

* `nncapsph2lay.tex` (`arXiv:2312.08244v1`):
  `\label{sec:ubrdt}`, `\label{eq:ta15}`, `\label{eq:ta16}`, `\label{eq:ta17}`,
  `\label{thm:thm1}`, `\label{eq:proofthm1eq2}`.
-/

public section

namespace Papers.arxiv_2312_08244

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix NNReal Topology

local instance instSecondCountableMatrixRD (m k : ℕ) :
    SecondCountableTopology (Matrix (Fin m) (Fin k) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin k → ℝ))

private lemma probReal_compl_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  rw [measureReal_compl hs]; simp [Measure.real]

private def pairToEuclidean (m δ d : ℕ) :
    (Matrix (Fin m) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ) ≃ᵐ
      EuclideanSpace ℝ ((Fin m × Fin d) ⊕ (Fin δ × Fin d)) where
  toFun p := WithLp.toLp 2 (Sum.elim (fun q ↦ p.1 q.1 q.2) (fun q ↦ p.2 q.1 q.2))
  invFun v := (Matrix.of fun i j ↦ v.ofLp (.inl (i, j)), Matrix.of fun u j ↦ v.ofLp (.inr (u, j)))
  left_inv p := by rcases p with ⟨G, H⟩; ext <;> rfl
  right_inv v := by ext b; cases b <;> rfl
  measurable_toFun := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun b ↦ ?_)
    cases b <;> [exact Matrix.measurable_apply.comp measurable_fst;
      exact Matrix.measurable_apply.comp measurable_snd]
  measurable_invFun := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
        (EuclideanSpace.proj (Sum.inl (i, j) : (Fin m × Fin d) ⊕ (Fin δ × Fin d))
          ).continuous.measurable
    · exact measurable_pi_iff.mpr fun u ↦ measurable_pi_iff.mpr fun j ↦
        (EuclideanSpace.proj (Sum.inr (u, j) : (Fin m × Fin d) ⊕ (Fin δ × Fin d))
          ).continuous.measurable

private lemma measurePreserving_pairToEuclidean (m δ d : ℕ) :
    MeasurePreserving (pairToEuclidean m δ d)
      ((TauCeti.Probability.stdGaussianMatrix m d).prod
        (TauCeti.Probability.stdGaussianMatrix δ d))
      (stdGaussian (EuclideanSpace ℝ ((Fin m × Fin d) ⊕ (Fin δ × Fin d)))) := by
  let ι := (Fin m × Fin d) ⊕ (Fin δ × Fin d)
  have h1 := (MeasureTheory.measurePreserving_sumPiEquivProdPi
    (fun _ : ι ↦ gaussianReal 0 1)).symm.comp
    ((TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix m d).prod
      (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix δ d))
  have h2 : MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ ι)) :=
    ⟨(PiLp.continuous_toLp 2 _).measurable, ProbabilityTheory.map_pi_eq_stdGaussian⟩
  have hfn : (pairToEuclidean m δ d : _ → EuclideanSpace ℝ ι) = (WithLp.toLp 2) ∘
      ((MeasurableEquiv.sumPiEquivProdPi fun _ : ι ↦ ℝ).symm ∘
        Prod.map (fun G (q : Fin m × Fin d) ↦ G q.1 q.2)
          (fun H (q : Fin δ × Fin d) ↦ H q.1 q.2)) := by ext ⟨G, H⟩ b; cases b <;> rfl
  rw [hfn]; exact h2.comp h1

private lemma memLp_two_stdGaussian_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) : MemLp f 2 (stdGaussian E) := by
  have h := ((ProbabilityTheory.hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith
    hf).memLp 2).add (memLp_const (∫ y, f y ∂stdGaussian E))
  have hfn : (fun x : E ↦ f x - ∫ y, f y ∂stdGaussian E) +
      (fun _ : E ↦ ∫ y, f y ∂stdGaussian E) = f := by
    ext x; simp [Pi.add_apply]
  exact hfn ▸ h

private lemma memLp_two_randomDual (d δ m : ℕ) :
    MemLp (fun p : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ ↦
      randomDual d δ m p.1 p.2) 2
      ((TauCeti.Probability.stdGaussianMatrix m d).prod
        (TauCeti.Probability.stdGaussianMatrix δ d)) := by
  by_cases hdeg : d = 0 ∨ δ = 0 ∨ m = 0
  · simp_rw [randomDual_eq_zero_of_degenerate hdeg]; exact memLp_const 0
  · push Not at hdeg; rcases hdeg with ⟨hd0, hδ0, _⟩
    have hsqrt_ne : √(d * δ : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr
      (by exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero hd0) (Nat.pos_of_ne_zero hδ0)))
    let g : EuclideanSpace ℝ ((Fin m × Fin d) ⊕ (Fin δ × Fin d)) → ℝ := fun v ↦
      √(d * δ : ℝ) * randomDual d δ m
        (Matrix.of fun i j ↦ v.ofLp (.inl (i, j))) (Matrix.of fun u j ↦ v.ofLp (.inr (u, j)))
    have hcomp := (memLp_two_stdGaussian_of_lipschitz
      (lipschitzWith_scaled_randomDual_euclidean d δ m)).comp_measurePreserving
        (measurePreserving_pairToEuclidean m δ d)
    have hfn : (fun p : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ ↦
        randomDual d δ m p.1 p.2) = fun p ↦ (√(d * δ : ℝ))⁻¹ * (g ∘ pairToEuclidean m δ d) p := by
      ext ⟨G, H⟩; dsimp [g, pairToEuclidean]
      rw [show (Matrix.of fun i j ↦ G i j) = G from rfl,
        show (Matrix.of fun u j ↦ H u j) = H from rfl, inv_mul_cancel_left₀ hsqrt_ne]
    rw [hfn]; exact hcomp.const_mul _

/-- The random dual functional `randomDual d δ m` is Bochner integrable with respect to the
product standard Gaussian matrix law. -/
theorem integrable_randomDual (d δ m : ℕ) :
    Integrable (fun p : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ ↦
      randomDual d δ m p.1 p.2)
      ((TauCeti.Probability.stdGaussianMatrix m d).prod
        (TauCeti.Probability.stdGaussianMatrix δ d)) :=
  (memLp_two_randomDual d δ m).integrable one_le_two

/-- Gaussian Poincaré variance bound for `randomDual`: its variance under independent standard
Gaussian matrices `(G, H)` is at most `2 / (d * δ)`. -/
theorem variance_randomDual_le (d δ m : ℕ) :
    Var[fun p : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ ↦
      randomDual d δ m p.1 p.2;
      (TauCeti.Probability.stdGaussianMatrix m d).prod
        (TauCeti.Probability.stdGaussianMatrix δ d)] ≤ 2 / (d * δ : ℝ) := by
  by_cases hdeg : d = 0 ∨ δ = 0 ∨ m = 0
  · simp_rw [randomDual_eq_zero_of_degenerate hdeg]
    have hzero : (fun _ : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ ↦ (0 : ℝ)) = 0 :=
      rfl
    rw [hzero, variance_zero]; positivity
  · push Not at hdeg; rcases hdeg with ⟨hd0, hδ0, _⟩
    have hdd_pos : (0 : ℝ) < (d * δ : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero hd0) (Nat.pos_of_ne_zero hδ0)
    have hsqrt_ne : √(d * δ : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdd_pos)
    let ι := (Fin m × Fin d) ⊕ (Fin δ × Fin d)
    let g : EuclideanSpace ℝ ι → ℝ := fun v ↦
      √(d * δ : ℝ) * randomDual d δ m
        (Matrix.of fun i j ↦ v.ofLp (.inl (i, j))) (Matrix.of fun u j ↦ v.ofLp (.inr (u, j)))
    have hgL2 := memLp_two_stdGaussian_of_lipschitz
      (lipschitzWith_scaled_randomDual_euclidean d δ m)
    have h2 : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) ^ 2 = 2 := by exact_mod_cast NNReal.sq_sqrt 2
    have hvar_g : Var[g; stdGaussian (EuclideanSpace ℝ ι)] ≤ 2 :=
      (MeasureTheory.Measure.PoincareInequality.variance_le_of_lipschitzWith
        (TauCeti.Probability.poincareInequality_stdGaussian (EuclideanSpace ℝ ι)) zero_le_one
        (lipschitzWith_scaled_randomDual_euclidean d δ m) hgL2).trans_eq
        (by rw [one_mul, h2])
    have hmp := measurePreserving_pairToEuclidean m δ d
    have hvar_comp : Var[g ∘ pairToEuclidean m δ d;
        (TauCeti.Probability.stdGaussianMatrix m d).prod
          (TauCeti.Probability.stdGaussianMatrix δ d)] =
        Var[g; stdGaussian (EuclideanSpace ℝ ι)] := by
      have hm := variance_map (μ := (TauCeti.Probability.stdGaussianMatrix m d).prod
          (TauCeti.Probability.stdGaussianMatrix δ d)) (Y := pairToEuclidean m δ d) (X := g)
        (by rw [hmp.map_eq]; exact hgL2.aemeasurable) hmp.measurable.aemeasurable
      rw [hmp.map_eq] at hm; exact hm.symm
    have hfn : (fun p : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ ↦
        randomDual d δ m p.1 p.2) = fun p ↦ (√(d * δ : ℝ))⁻¹ * (g ∘ pairToEuclidean m δ d) p := by
      ext ⟨G, H⟩; dsimp [g, pairToEuclidean]
      rw [show (Matrix.of fun i j ↦ G i j) = G from rfl,
        show (Matrix.of fun u j ↦ H u j) = H from rfl, inv_mul_cancel_left₀ hsqrt_ne]
    rw [hfn, variance_const_mul, hvar_comp, inv_pow, Real.sq_sqrt hdd_pos.le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hvar_g (inv_nonneg.mpr hdd_pos.le)

/-- Sub-Gaussian two-sided tail concentration of `randomDual` around its mean at rate
`2 * exp(-(d * δ) * u^2 / 4)` via the Gaussian logarithmic Sobolev inequality. -/
theorem measureReal_abs_randomDual_sub_integral_ge_le
    {d δ m : ℕ} (hd : 1 ≤ d) (hδ : 1 ≤ δ) {u : ℝ} (hu : 0 ≤ u) :
    let μ := (TauCeti.Probability.stdGaussianMatrix m d).prod
      (TauCeti.Probability.stdGaussianMatrix δ d)
    μ.real {p | u ≤ |randomDual d δ m p.1 p.2 - ∫ q, randomDual d δ m q.1 q.2 ∂μ|} ≤
      2 * Real.exp (-(d * δ : ℝ) * u ^ 2 / 4) := by
  intro μ
  have hdd_pos : (0 : ℝ) < (d * δ : ℝ) := by exact_mod_cast Nat.mul_pos hd hδ
  have hsqrt_pos : 0 < √(d * δ : ℝ) := Real.sqrt_pos.mpr hdd_pos
  let g : EuclideanSpace ℝ ((Fin m × Fin d) ⊕ (Fin δ × Fin d)) → ℝ := fun v ↦
    √(d * δ : ℝ) * randomDual d δ m
      (Matrix.of fun i j ↦ v.ofLp (.inl (i, j))) (Matrix.of fun u j ↦ v.ofLp (.inr (u, j)))
  have hmp := measurePreserving_pairToEuclidean m δ d
  have hg_pt (p : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ) :
      g (pairToEuclidean m δ d p) = √(d * δ : ℝ) * randomDual d δ m p.1 p.2 := by
    rcases p with ⟨G, H⟩; dsimp [g, pairToEuclidean]; rfl
  have hint : ∫ y, g y ∂stdGaussian _ = √(d * δ : ℝ) * ∫ q, randomDual d δ m q.1 q.2 ∂μ := by
    rw [← hmp.integral_comp' g]
    simp_rw [hg_pt]; exact integral_const_mul _ _
  have hlsi := ProbabilityTheory.measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith
    (lipschitzWith_scaled_randomDual_euclidean d δ m) (mul_nonneg hu hsqrt_pos.le)
  have hpull : (stdGaussian _).real {x | u * √(d * δ : ℝ) ≤ |g x - ∫ y, g y ∂stdGaussian _|} =
      μ.real {p | u ≤ |randomDual d δ m p.1 p.2 - ∫ q, randomDual d δ m q.1 q.2 ∂μ|} := by
    have hset : (pairToEuclidean m δ d) ⁻¹'
        {x | u * √(d * δ : ℝ) ≤ |g x - ∫ y, g y ∂stdGaussian _|} =
        {p | u ≤ |randomDual d δ m p.1 p.2 - ∫ q, randomDual d δ m q.1 q.2 ∂μ|} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hg_pt, hint]
      rw [← mul_sub, abs_mul, abs_of_pos hsqrt_pos, mul_comm (√(d * δ : ℝ)),
        mul_le_mul_iff_left₀ hsqrt_pos]
    rw [← hset, ← hmp.map_eq, Measure.real, Measure.real, (pairToEuclidean m δ d).map_apply]
  rw [← hpull]; refine hlsi.trans_eq ?_
  have h2 : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) ^ 2 = 2 := by exact_mod_cast NNReal.sq_sqrt 2
  congr 2; rw [h2, mul_pow, Real.sq_sqrt hdd_pos.le]; ring

/-- Gaussian Poincaré variance bound for the Euclidean norm of an `n`-dimensional standard
Gaussian vector: `Var[‖g‖₂] ≤ 1`. -/
theorem variance_norm_pi_gaussianReal_le_one (n : ℕ) :
    Var[fun g : Fin n → ℝ ↦ ‖WithLp.toLp 2 g‖;
      Measure.pi fun _ : Fin n ↦ gaussianReal 0 1] ≤ 1 := by
  let μ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      μ (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ⟨(PiLp.continuous_toLp 2 _).measurable, ProbabilityTheory.map_pi_eq_stdGaussian⟩
  have hlip : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v‖) := lipschitzWith_one_norm
  have hmem2_std := memLp_two_stdGaussian_of_lipschitz hlip
  have hm := variance_map (μ := μ) (Y := (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)))
    (X := fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v‖)
    (by rw [hmp.map_eq]; exact hmem2_std.aemeasurable) hmp.measurable.aemeasurable
  have hcomp : (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v‖) ∘
      (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) =
      fun g : Fin n → ℝ ↦ ‖WithLp.toLp 2 g‖ := rfl
  rw [hmp.map_eq, hcomp] at hm
  rw [← hm]
  exact (MeasureTheory.Measure.PoincareInequality.variance_le_of_lipschitzWith
    (TauCeti.Probability.poincareInequality_stdGaussian (EuclideanSpace ℝ (Fin n))) zero_le_one
    hlip hmem2_std).trans_eq (by simp)

/-- Upper and lower bounds on the expected Euclidean norm of an `n`-dimensional standard
Gaussian vector: `√(max 0 (n - 1)) ≤ 𝔼[‖g‖₂] ≤ √n`. -/
theorem integral_norm_pi_gaussianReal_bounds (n : ℕ) :
    let μ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    √(max 0 ((n : ℝ) - 1)) ≤ ∫ g, ‖WithLp.toLp 2 g‖ ∂μ ∧
      ∫ g, ‖WithLp.toLp 2 g‖ ∂μ ≤ √(n : ℝ) := by
  intro μ
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      μ (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ⟨(PiLp.continuous_toLp 2 _).measurable, ProbabilityTheory.map_pi_eq_stdGaussian⟩
  have hlip : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v‖) := lipschitzWith_one_norm
  have hmem2_std := memLp_two_stdGaussian_of_lipschitz hlip
  have hmem2 : MemLp (fun g : Fin n → ℝ ↦ ‖WithLp.toLp 2 g‖) 2 μ :=
    hmem2_std.comp_measurePreserving hmp
  have hvar_le : Var[fun g : Fin n → ℝ ↦ ‖WithLp.toLp 2 g‖; μ] ≤ 1 :=
    variance_norm_pi_gaussianReal_le_one n
  have hsq_int : ∫ g, ‖WithLp.toLp 2 g‖ ^ 2 ∂μ = (n : ℝ) := by
    have heq : (fun g : Fin n → ℝ ↦ ‖WithLp.toLp 2 g‖ ^ 2) = fun g ↦ ∑ i : Fin n, (g i) ^ 2 := by
      ext g; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
      (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
    have hint_i (i : Fin n) : Integrable (fun g : Fin n → ℝ ↦ (g i) ^ 2) μ := by
      have hmp_i := measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i
      exact hmp_i.integrable_comp_of_integrable hint_sq
    rw [heq, integral_finsetSum _ fun i _ ↦ hint_i i]
    have hi (i : Fin n) : ∫ g : Fin n → ℝ, (g i) ^ 2 ∂μ = 1 := by
      have hmap := (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).map_eq
      have hint_g : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
        simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
      rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _)] at hint_g
      exact hint_g
    simp [hi]
  have hvar_sub := variance_eq_sub hmem2
  change Var[fun g : Fin n → ℝ ↦ ‖WithLp.toLp 2 g‖; μ] =
    (∫ g, ‖WithLp.toLp 2 g‖ ^ 2 ∂μ) - (∫ g, ‖WithLp.toLp 2 g‖ ∂μ) ^ 2 at hvar_sub
  rw [hsq_int] at hvar_sub
  have hvar_nn := variance_nonneg (fun g : Fin n → ℝ ↦ ‖WithLp.toLp 2 g‖) μ
  have hint_nn : 0 ≤ ∫ g, ‖WithLp.toLp 2 g‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  exact ⟨(Real.sqrt_sq hint_nn) ▸ Real.sqrt_le_sqrt (max_le (sq_nonneg _) (by linarith)),
    (Real.sqrt_sq hint_nn) ▸ Real.sqrt_le_sqrt (by linarith)⟩

/-- Explicit finite-scale exponential upper bound on the all-ones memorization probability whenever
the expected random dual is at least `η > 0` and `16 / η^2 ≤ δ`. -/
theorem measureReal_memorizesAllOnes_le_exp_of_integral_randomDual_ge
    {d δ m : ℕ} (hd : 1 ≤ d) (hδ : 1 ≤ δ) (hm : 1 ≤ m) {η : ℝ} (hη : 0 < η)
    (hmean : η ≤ ∫ p, randomDual d δ m p.1 p.2
      ∂((TauCeti.Probability.stdGaussianMatrix m d).prod
        (TauCeti.Probability.stdGaussianMatrix δ d)))
    (hδ_ge : 16 / η ^ 2 ≤ (δ : ℝ)) :
    (TauCeti.Probability.stdGaussianMatrix m (d * δ)).real {X | MemorizesAllOnes d δ m X} ≤
      3 * Real.exp (-η ^ 2 * (d * δ : ℝ) / 32) := by
  let μGH := (TauCeti.Probability.stdGaussianMatrix m d).prod
    (TauCeti.Probability.stdGaussianMatrix δ d)
  let μX := TauCeti.Probability.stdGaussianMatrix m (d * δ)
  let μg := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  have hmean' : η ≤ ∫ p, randomDual d δ m p.1 p.2 ∂μGH := hmean
  have hdd_pos : (0 : ℝ) < (d * δ : ℝ) := by exact_mod_cast Nat.mul_pos hd hδ
  have hsqrt_pos : 0 < √(d * δ : ℝ) := Real.sqrt_pos.mpr hdd_pos
  have hcomp := measureReal_randomDual_gt_le_randomPrimal_pos_add hd hδ hm (η / 2)
  have hX_compl : μX.real {X | MemorizesAllOnes d δ m X} =
      1 - μX.real {X | 0 < randomPrimal d δ m X} := by
    have heq : {X | 0 < randomPrimal d δ m X} = {X | MemorizesAllOnes d δ m X}ᶜ := by
      ext X; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff,
        memorizesAllOnes_iff_randomPrimal_eq_zero hd hδ X]
      exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (randomPrimal_nonneg hd hδ X) (Ne.symm hne)⟩
    rw [heq, probReal_compl_eq μX (measurableSet_memorizesAllOnes d δ m)]; ring
  have hGH_compl : 1 - μGH.real {p | η / 2 < randomDual d δ m p.1 p.2} =
      μGH.real {p | randomDual d δ m p.1 p.2 ≤ η / 2} := by
    have heq : {p : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ |
        randomDual d δ m p.1 p.2 ≤ η / 2} = {p | η / 2 < randomDual d δ m p.1 p.2}ᶜ := by
      ext p; simp [not_lt]
    rw [heq, probReal_compl_eq μGH
      (isOpen_lt continuous_const (continuous_randomDual d δ m)).measurableSet]
  have hGH_le : μGH.real {p | randomDual d δ m p.1 p.2 ≤ η / 2} ≤
      2 * Real.exp (-η ^ 2 * (d * δ : ℝ) / 32) := by
    have hsub : {p : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ |
        randomDual d δ m p.1 p.2 ≤ η / 2} ⊆
        {p | η / 2 ≤ |randomDual d δ m p.1 p.2 - ∫ q, randomDual d δ m q.1 q.2 ∂μGH|} := by
      intro p hp
      simp only [Set.mem_ofPred_eq] at hp ⊢
      exact le_trans (by linarith [hmean'])
        (neg_le_abs (randomDual d δ m p.1 p.2 - ∫ q, randomDual d δ m q.1 q.2 ∂μGH))
    refine (measureReal_mono hsub).trans
      ((measureReal_abs_randomDual_sub_integral_ge_le hd hδ (half_pos hη).le).trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hnn : 0 ≤ η ^ 2 * (d * δ : ℝ) := by positivity
    have heq : -(d * δ : ℝ) * (η / 2) ^ 2 / 4 = -η ^ 2 * (d * δ : ℝ) / 16 := by ring
    rw [heq]; linarith
  have hg_le : μg.real {g | η / 2 < ‖WithLp.toLp 2 g‖ / √(d * δ : ℝ)} ≤
      Real.exp (-η ^ 2 * (d * δ : ℝ) / 32) := by
    have hsqrt_δ : 4 / η ≤ √(δ : ℝ) := by
      rw [← Real.sqrt_sq (show 0 ≤ 4 / η by positivity)]
      exact Real.sqrt_le_sqrt (by rwa [div_pow, show (4 : ℝ) ^ 2 = 16 by norm_num])
    have hgap : √(d : ℝ) ≤ (η / 4) * √(d * δ : ℝ) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg d)]
      have h1 : 1 ≤ (η / 4) * √(δ : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hsqrt_δ (show 0 ≤ η / 4 by positivity)
        rwa [show (η / 4) * (4 / η) = 1 by field_simp] at h
      calc √(d : ℝ) = √(d : ℝ) * 1 := (mul_one _).symm
        _ ≤ √(d : ℝ) * ((η / 4) * √(δ : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ = (η / 4) * (√(d : ℝ) * √(δ : ℝ)) := by ring
    have hint_le := (integral_norm_pi_gaussianReal_bounds d).2
    have hsub : {g : Fin d → ℝ | η / 2 < ‖WithLp.toLp 2 g‖ / √(d * δ : ℝ)} ⊆
        {g | (η / 4) * √(d * δ : ℝ) ≤ ‖WithLp.toLp 2 g‖ - ∫ y, ‖WithLp.toLp 2 y‖ ∂μg} := by
      intro g hg; simp only [Set.mem_ofPred_eq, lt_div_iff₀ hsqrt_pos] at hg ⊢; linarith
    have hlip : LipschitzWith 1 (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖WithLp.toLp 2 v.ofLp‖) :=
      lipschitzWith_one_norm
    refine (measureReal_mono hsub).trans
      ((ProbabilityTheory.measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith
        hlip (by positivity)).trans_eq ?_)
    congr 1; rw [NNReal.coe_one, one_pow, mul_one, mul_pow, Real.sq_sqrt hdd_pos.le]; ring
  linarith

/-! ### 4. Asymptotic memorization failure from positive limiting expected random dual -/

/-- If `d` is odd and the expected random dual along a sample-size sequence `m : ℕ → ℕ` converges
as `δ → ∞` to a strictly positive limit `φ₀ > 0`, then as `δ → ∞`:
(1) `randomDual > 0` holds with probability tending to `1`,
(2) `randomPrimal > 0` holds with probability tending to `1`, and
(3) the spherical treelike committee machine fails to memorize `(X, 1)` with probability tending
to `1`. -/
theorem theorem_one_random_dual {d : ℕ} (hd : Odd d) {m : ℕ → ℕ} {φ₀ : ℝ}
    (hlim : Tendsto (fun δ : ℕ ↦ ∫ p, randomDual d δ (m δ) p.1 p.2
      ∂((TauCeti.Probability.stdGaussianMatrix (m δ) d).prod
        (TauCeti.Probability.stdGaussianMatrix δ d))) atTop (𝓝 φ₀))
    (hφ₀ : 0 < φ₀) :
    Tendsto (fun δ : ℕ ↦ ((TauCeti.Probability.stdGaussianMatrix (m δ) d).prod
        (TauCeti.Probability.stdGaussianMatrix δ d)).real
      {p | 0 < randomDual d δ (m δ) p.1 p.2}) atTop (𝓝 1) ∧
    Tendsto (fun δ : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (m δ) (d * δ)).real
      {X | 0 < randomPrimal d δ (m δ) X}) atTop (𝓝 1) ∧
    Tendsto (fun δ : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (m δ) (d * δ)).real
      {X | ¬ MemorizesAllOnes d δ (m δ) X}) atTop (𝓝 1) := by
  have hd1 : 1 ≤ d := hd.pos
  let η : ℝ := φ₀ / 2; have hη : 0 < η := half_pos hφ₀
  have hev_mean : ∀ᶠ δ : ℕ in atTop, η ≤ ∫ p, randomDual d δ (m δ) p.1 p.2
      ∂((TauCeti.Probability.stdGaussianMatrix (m δ) d).prod
        (TauCeti.Probability.stdGaussianMatrix δ d)) :=
    ((tendsto_order.mp hlim).1 η (half_lt_self hφ₀)).mono fun _ ↦ le_of_lt
  have hev_δ1 : ∀ᶠ δ : ℕ in atTop, 1 ≤ δ := eventually_ge_atTop 1
  have hev_m1 : ∀ᶠ δ : ℕ in atTop, 1 ≤ m δ := by
    filter_upwards [hev_mean] with δ hδ_mean
    by_contra! hm0; rw [Nat.lt_one_iff.mp hm0] at hδ_mean
    simp_rw [randomDual_eq_zero_of_degenerate (Or.inr (Or.inr rfl)), integral_zero] at hδ_mean
    linarith
  have hexp_zero (c : ℝ) (hc : 0 < c) :
      Tendsto (fun δ : ℕ ↦ Real.exp (-c * (d * δ : ℝ))) atTop (𝓝 0) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hmul : Tendsto (fun δ : ℕ ↦ (c * (d : ℝ)) * (δ : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (mul_pos hc hd_pos) tendsto_natCast_atTop_atTop
    have hneg : Tendsto (fun δ : ℕ ↦ -((c * (d : ℝ)) * (δ : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hmul
    exact Real.tendsto_exp_atBot.comp (hneg.congr fun δ ↦ by ring)
  have h1 : Tendsto (fun δ : ℕ ↦ ((TauCeti.Probability.stdGaussianMatrix (m δ) d).prod
        (TauCeti.Probability.stdGaussianMatrix δ d)).real
      {p | 0 < randomDual d δ (m δ) p.1 p.2}) atTop (𝓝 1) := by
    have hlow : ∀ᶠ δ : ℕ in atTop,
        1 - 2 * Real.exp (-(d * δ : ℝ) * (η / 2) ^ 2 / 4) ≤
          ((TauCeti.Probability.stdGaussianMatrix (m δ) d).prod
            (TauCeti.Probability.stdGaussianMatrix δ d)).real
          {p | 0 < randomDual d δ (m δ) p.1 p.2} := by
      filter_upwards [hev_mean, hev_δ1] with δ hδ_mean hδ1
      let μ := (TauCeti.Probability.stdGaussianMatrix (m δ) d).prod
        (TauCeti.Probability.stdGaussianMatrix δ d)
      have hsub : {p : Matrix (Fin (m δ)) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ |
          |randomDual d δ (m δ) p.1 p.2 - ∫ q, randomDual d δ (m δ) q.1 q.2 ∂μ| < η / 2} ⊆
          {p | 0 < randomDual d δ (m δ) p.1 p.2} := fun p hp ↦ by
        simp only [Set.mem_ofPred_eq, abs_lt] at hp ⊢; linarith
      have hmeas : MeasurableSet {p : Matrix (Fin (m δ)) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ |
          η / 2 ≤ |randomDual d δ (m δ) p.1 p.2 - ∫ q, randomDual d δ (m δ) q.1 q.2 ∂μ|} :=
        (isClosed_le continuous_const
          (continuous_abs.comp ((continuous_randomDual d δ (m δ)).sub continuous_const))
          ).measurableSet
      have hcompl : μ.real {p |
          |randomDual d δ (m δ) p.1 p.2 - ∫ q, randomDual d δ (m δ) q.1 q.2 ∂μ| < η / 2} =
          1 - μ.real {p |
            η / 2 ≤ |randomDual d δ (m δ) p.1 p.2 - ∫ q, randomDual d δ (m δ) q.1 q.2 ∂μ|} := by
        have heq : {p : Matrix (Fin (m δ)) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ |
            |randomDual d δ (m δ) p.1 p.2 - ∫ q, randomDual d δ (m δ) q.1 q.2 ∂μ| < η / 2} =
            {p | η / 2 ≤
              |randomDual d δ (m δ) p.1 p.2 - ∫ q, randomDual d δ (m δ) q.1 q.2 ∂μ|}ᶜ := by
          ext p; simp [not_le]
        rw [heq, probReal_compl_eq μ hmeas]
      have htail : μ.real {p |
          η / 2 ≤ |randomDual d δ (m δ) p.1 p.2 - ∫ q, randomDual d δ (m δ) q.1 q.2 ∂μ|} ≤
          2 * Real.exp (-(d * δ : ℝ) * (η / 2) ^ 2 / 4) :=
        measureReal_abs_randomDual_sub_integral_ge_le hd1 hδ1 (half_pos hη).le
      have hmono := measureReal_mono (μ := μ) hsub
      linarith
    have htend : Tendsto (fun δ : ℕ ↦ 1 - 2 * Real.exp (-(d * δ : ℝ) * (η / 2) ^ 2 / 4))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (((hexp_zero ((η / 2) ^ 2 / 4) (by positivity)).const_mul 2).congr fun δ ↦ by
          congr 2; ring)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend tendsto_const_nhds hlow
      (Eventually.of_forall fun _ ↦ measureReal_le_one)
  have h3 : Tendsto (fun δ : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (m δ) (d * δ)).real
      {X | ¬ MemorizesAllOnes d δ (m δ) X}) atTop (𝓝 1) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (16 / η ^ 2)
    have hlow : ∀ᶠ δ : ℕ in atTop,
        1 - 3 * Real.exp (-η ^ 2 * (d * δ : ℝ) / 32) ≤
          (TauCeti.Probability.stdGaussianMatrix (m δ) (d * δ)).real
            {X | ¬ MemorizesAllOnes d δ (m δ) X} := by
      filter_upwards [hev_mean, hev_δ1, hev_m1, eventually_ge_atTop N] with δ hδ_mean hδ1 hm1 hδN
      have hexp := measureReal_memorizesAllOnes_le_exp_of_integral_randomDual_ge
        hd1 hδ1 hm1 hη hδ_mean (hN.trans (by exact_mod_cast hδN))
      have hcompl := probReal_compl_eq (TauCeti.Probability.stdGaussianMatrix (m δ) (d * δ))
        (measurableSet_memorizesAllOnes d δ (m δ))
      change (TauCeti.Probability.stdGaussianMatrix (m δ) (d * δ)).real
        {X | ¬ MemorizesAllOnes d δ (m δ) X} = _ at hcompl
      linarith
    have htend : Tendsto (fun δ : ℕ ↦ 1 - 3 * Real.exp (-η ^ 2 * (d * δ : ℝ) / 32))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (((hexp_zero (η ^ 2 / 32) (by positivity)).const_mul 3).congr fun δ ↦ by
          congr 2; ring)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend tendsto_const_nhds hlow
      (Eventually.of_forall fun _ ↦ measureReal_le_one)
  have h2 : Tendsto (fun δ : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (m δ) (d * δ)).real
      {X | 0 < randomPrimal d δ (m δ) X}) atTop (𝓝 1) := by
    refine h3.congr' ?_
    filter_upwards [hev_δ1] with δ hδ1
    congr 1; ext X
    simp only [Set.mem_ofPred_eq, memorizesAllOnes_iff_randomPrimal_eq_zero hd1 hδ1 X]
    exact ⟨fun hne ↦ lt_of_le_of_ne (randomPrimal_nonneg hd1 hδ1 X) (Ne.symm hne), ne_of_gt⟩
  exact ⟨h1, h2, h3⟩

/-- Binary-label corollary of `theorem_one_random_dual`: for any odd `d` and any sequence of
binary label vectors `y δ : Fin (m δ) → ℝ` with entries in `{1, -1}`, positive limiting expected
random dual implies asymptotic failure of `MemorizesData` with probability tending to `1`. -/
theorem theorem_one_random_dual_binary_labels {d : ℕ} (hd : Odd d) {m : ℕ → ℕ}
    (y : (δ : ℕ) → Fin (m δ) → ℝ) (hy : ∀ δ k, y δ k = 1 ∨ y δ k = -1) {φ₀ : ℝ}
    (hlim : Tendsto (fun δ : ℕ ↦ ∫ p, randomDual d δ (m δ) p.1 p.2
      ∂((TauCeti.Probability.stdGaussianMatrix (m δ) d).prod
        (TauCeti.Probability.stdGaussianMatrix δ d))) atTop (𝓝 φ₀))
    (hφ₀ : 0 < φ₀) :
    Tendsto (fun δ : ℕ ↦ (TauCeti.Probability.stdGaussianMatrix (m δ) (d * δ)).real
      {X | ¬ MemorizesData d δ (m δ) X (y δ)}) atTop (𝓝 1) :=
  (theorem_one_random_dual hd hlim hφ₀).2.2.congr fun δ ↦
    (measureReal_memorizesData_eq_memorizesAllOnes (hy δ)).2.symm

end Papers.arxiv_2312_08244
