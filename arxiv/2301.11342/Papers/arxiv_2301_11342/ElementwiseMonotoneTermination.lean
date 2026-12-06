module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Boetius, Stefan Leue, Tobias Sutter,
   "A Robust Optimisation Perspective on Counterexample-Guided Repair of Neural Networks",
   arXiv:2301.11342 (v1), https://arxiv.org/abs/2301.11342v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2301_11342.ProblemFormulation

import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.Polyhedron.Pi.Basic

/-!
# Termination for Element-Wise Monotone Constraints

This module formalizes Section 4.4 and Appendix A.4 of Boetius, Leue, and Sutter
(`arXiv:2301.11342v1`), establishing finite-step termination and optimality of counterexample-guided
repair (Algorithm 1) when the constraint function `x ↦ fSat (net θ x)` is element-wise monotone
and continuous on a hyper-rectangle and the verifier prefers extreme-point (vertex) global
minimisers.

## Main declarations

* `Papers.arxiv_2301_11342.IsElementwiseMonotoneOn`,
  `Papers.arxiv_2301_11342.isElementwiseMonotoneOn_iff`: coordinate-wise monotonicity on slices
  of a domain `X ⊆ ℝ^n` and its closure under monotone, antitone, and affine compositions.
* `Papers.arxiv_2301_11342.singleNeuronAffine`, `Papers.arxiv_2301_11342.reluNeuron`,
  `Papers.arxiv_2301_11342.sigmoidNeuron`, `Papers.arxiv_2301_11342.singleLinearSpec`,
  `Papers.arxiv_2301_11342.singleReluNeuronSpec`,
  `Papers.arxiv_2301_11342.singleSigmoidNeuronSpec`: single ReLU, sigmoid, and affine neurons
  and their `TauCeti.Neuromanifold.MLPSpec` realizations, proved continuous and element-wise
  monotone.
* `Papers.arxiv_2301_11342.hyperRectangle`,
  `Papers.arxiv_2301_11342.isConvexPolyhedron_hyperRectangle`,
  `Papers.arxiv_2301_11342.isCompact_hyperRectangle`,
  `Papers.arxiv_2301_11342.extremePoints_hyperRectangle`,
  `Papers.arxiv_2301_11342.card_extremePoints_hyperRectangle_le`: closed hyper-rectangles as
  compact convex polyhedra with at most `2 ^ n` extreme points.
* `Papers.arxiv_2301_11342.elem_monot_exists_global_min`,
  `Papers.arxiv_2301_11342.elem_monot_exists_vertex_minimiser_of_minimiser`,
  `Papers.arxiv_2301_11342.elem_monot_exists_vertex_global_min`: existence of extreme-point
  global minimisers for continuous element-wise monotone functions on hyper-rectangles.
* `Papers.arxiv_2301_11342.PrefersVertexGlobalMinV`,
  `Papers.arxiv_2301_11342.elem_monot_hyperrect_step_bound`,
  `Papers.arxiv_2301_11342.elem_monot_hyperrect_no_infinite_run`,
* `Papers.arxiv_2301_11342.elem_monot_hyperrect_terminating_run`: finite termination
  (`≤ 2 ^ n + 1` repair steps) and optimality of counterexample-guided repair, with
  specializations to single ReLU neurons, single sigmoid neurons, and depth-1 linear classifiers.

## Source correspondence

* Section 3.2 (hyper-rectangle input sets): `hyperRectangle`, `isCompact_hyperRectangle`,
  `isConvexPolyhedron_hyperRectangle`.
* Section 4.1, Proposition 4.1: `cgr_terminating_run_modelsProperty`,
  `cgr_terminating_run_local_optimal`, `cgr_terminating_run_global_optimal`.
* Appendix A.4, Definition A.4: `IsElementwiseMonotoneOn`, `isElementwiseMonotoneOn_iff`.
* Appendix A.4, Remark A.5: `IsElementwiseMonotoneOn.comp_monotone`,
  `IsElementwiseMonotoneOn.comp_antitone`, `IsElementwiseMonotoneOn.comp_affine_scalar`,
  `IsElementwiseMonotoneOn.comp_isAffineReal_unit`.
* Section 4.4 and Appendix A.4 (single neurons): `singleNeuronAffine`, `reluNeuron`,
  `sigmoidNeuron`, `singleLinearSpec`, `singleReluNeuronSpec`, `singleSigmoidNeuronSpec`.
* Appendix A.4, Lemma A.6: `extremePoints_hyperRectangle`, `finite_extremePoints_hyperRectangle`,
  `card_extremePoints_hyperRectangle_le`, `elem_monot_exists_global_min`,
  `elem_monot_exists_vertex_minimiser_of_minimiser`, `elem_monot_exists_vertex_global_min`.
* Section 4.4 and Appendix A.4, Theorem 4.4: `PrefersVertexGlobalMinV`,
  `elem_monot_hyperrect_step_bound`, `elem_monot_hyperrect_no_infinite_run`,
  `elem_monot_hyperrect_terminating_run`, and single-neuron / linear-classifier specializations.

## Formalization Notes

* Section 4.4 (`main.tex:1148-1164`): `elem_monot_hyperrect_exists_terminating_run` explicitly
  assumes `l ≤ u` (non-emptiness of the hyper-rectangle), feasibility of `R`, and existence of
  `CR_k` local minimisers on feasible steps (implicitly assumed by Algorithm 1), whereas
  `elem_monot_hyperrect_no_infinite_run_of_prefersVertex` and
  `elem_monot_hyperrect_terminating_run_of_prefersVertex` require none of these existence
  hypotheses (sharpness witnesses in `SpecificationsAndErrata.lean`).
-/

public section

namespace Papers.arxiv_2301_11342

/-! ### Appendix A.4, Definition A.4 and Remark A.5: Element-Wise Monotone Functions -/

/-- A function `f : ℝ^n → ℝ` is element-wise monotone on `X ⊆ ℝ^n` if for every coordinate
`i : Fin n` and every base point `x ∈ X`, restricting `f` to the coordinate slice
`{t | Function.update x i t ∈ X}` yields either a monotone or an antitone function of `t`. -/
def IsElementwiseMonotoneOn {n : ℕ} (X : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (i : Fin n) (x : Fin n → ℝ), x ∈ X →
    (MonotoneOn (fun t : ℝ => f (Function.update x i t))
      {t | Function.update x i t ∈ X} ∨
     AntitoneOn (fun t : ℝ => f (Function.update x i t))
      {t | Function.update x i t ∈ X})

/-- Unfolding lemma for `IsElementwiseMonotoneOn`. -/
theorem isElementwiseMonotoneOn_iff {n : ℕ} {X : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} :
    IsElementwiseMonotoneOn X f ↔
      ∀ (i : Fin n) (x : Fin n → ℝ), x ∈ X →
        (MonotoneOn (fun t : ℝ => f (Function.update x i t))
          {t | Function.update x i t ∈ X} ∨
         AntitoneOn (fun t : ℝ => f (Function.update x i t))
          {t | Function.update x i t ∈ X}) :=
  Iff.rfl

/-- Constant functions are element-wise monotone on any set. -/
theorem isElementwiseMonotoneOn_const {n : ℕ} (X : Set (Fin n → ℝ)) (c : ℝ) :
    IsElementwiseMonotoneOn X (fun _ => c) :=
  fun _ _ _ => Or.inl fun _ _ _ _ _ => le_rfl

/-- Post-composing an element-wise monotone function with a monotone scalar function preserves
element-wise monotonicity. -/
theorem IsElementwiseMonotoneOn.comp_monotone {n : ℕ} {X : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {φ : ℝ → ℝ}
    (hf : IsElementwiseMonotoneOn X f) (hφ : Monotone φ) :
    IsElementwiseMonotoneOn X (φ ∘ f) := by
  intro i x hx
  rcases hf i x hx with hmono | hanti
  · exact Or.inl fun a ha b hb hab => hφ (hmono ha hb hab)
  · exact Or.inr fun a ha b hb hab => hφ (hanti ha hb hab)

/-- Post-composing an element-wise monotone function with an antitone scalar function preserves
element-wise monotonicity (reversing slice directions). -/
theorem IsElementwiseMonotoneOn.comp_antitone {n : ℕ} {X : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {φ : ℝ → ℝ}
    (hf : IsElementwiseMonotoneOn X f) (hφ : Antitone φ) :
    IsElementwiseMonotoneOn X (φ ∘ f) := by
  intro i x hx
  rcases hf i x hx with hmono | hanti
  · exact Or.inr fun a ha b hb hab => hφ (hmono ha hb hab)
  · exact Or.inl fun a ha b hb hab => hφ (hanti ha hb hab)

/-- Post-composing an element-wise monotone function with a scalar affine map `t ↦ a * t + b`
preserves element-wise monotonicity. -/
theorem IsElementwiseMonotoneOn.comp_affine_scalar {n : ℕ} {X : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : IsElementwiseMonotoneOn X f) (a b : ℝ) :
    IsElementwiseMonotoneOn X (fun x => a * f x + b) := by
  rcases le_total 0 a with ha | ha
  · exact hf.comp_monotone (φ := fun t => a * t + b) fun _ _ ht =>
      add_le_add_left (mul_le_mul_of_nonneg_left ht ha) b
  · exact hf.comp_antitone (φ := fun t => a * t + b) fun _ _ ht =>
      add_le_add_left (mul_le_mul_of_nonpos_left ht ha) b

/-- Any real-valued affine functional on `ℝ^1` has the explicit form `y ↦ a * y 0 + b`. -/
theorem isAffineReal_fin_one_eq {f : (Fin 1 → ℝ) → ℝ} (hf : IsAffineReal f) :
    ∃ a b : ℝ, ∀ y : Fin 1 → ℝ, f y = a * y 0 + b := by
  obtain ⟨L, b, hLb⟩ := isAffineReal_iff.1 hf
  refine ⟨L (Pi.single 0 1), b, fun y => ?_⟩
  have hy : y = y 0 • Pi.single 0 1 := by
    ext i
    rw [Fin.eq_zero i]
    simp
  calc f y = L y + b := hLb y
    _ = L (y 0 • Pi.single 0 1) + b := congrArg (fun z => L z + b) hy
    _ = L (Pi.single 0 1) * y 0 + b := by rw [map_smul, smul_eq_mul, mul_comm]

/-- Every real-valued affine functional on `ℝ^m` is continuous. -/
theorem IsAffineReal.continuous_fin {m : ℕ} {f : (Fin m → ℝ) → ℝ} (hf : IsAffineReal f) :
    Continuous f := by
  obtain ⟨L, c, hLc⟩ := isAffineReal_iff.1 hf
  have hsum : ∀ y : Fin m → ℝ, f y = (∑ i : Fin m, y i * L (Pi.single i 1)) + c := by
    intro y
    have hy : y = ∑ i : Fin m, y i • Pi.single i (1 : ℝ) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne hij.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    calc f y = L y + c := hLc y
      _ = L (∑ i : Fin m, y i • Pi.single i (1 : ℝ)) + c := congrArg (fun z => L z + c) hy
      _ = (∑ i : Fin m, y i * L (Pi.single i 1)) + c := by
        rw [map_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
  have heq : f = fun y => (∑ i : Fin m, y i * L (Pi.single i 1)) + c := funext hsum
  rw [heq]
  exact (continuous_finsetSum Finset.univ fun i _ =>
    (continuous_apply i).mul continuous_const).add continuous_const

/-- Composing a scalar-output network `net : ℝ^n → ℝ^1` whose output coordinate is element-wise
monotone on `X` with any affine satisfaction function `fSat : ℝ^1 → ℝ` preserves element-wise
monotonicity on `X`. -/
theorem IsElementwiseMonotoneOn.comp_isAffineReal_unit {n : ℕ} {X : Set (Fin n → ℝ)}
    {net : (Fin n → ℝ) → (Fin 1 → ℝ)} (hf : IsElementwiseMonotoneOn X (fun x => net x 0))
    {fSat : (Fin 1 → ℝ) → ℝ} (hfSat : IsAffineReal fSat) :
    IsElementwiseMonotoneOn X (fun x => fSat (net x)) := by
  obtain ⟨a, b, hab⟩ := isAffineReal_fin_one_eq hfSat
  simpa only [hab] using hf.comp_affine_scalar a b

/-! ### Section 4.4 and Appendix A.4: Single ReLU, Sigmoid, and Affine Neurons -/

/-- The affine pre-activation `x ↦ (∑ i, w i * x i) + b` of a single neuron with weights `w` and
bias `b`. -/
def singleNeuronAffine {n : ℕ} (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i, w i * x i) + b

/-- Unfolding lemma for `singleNeuronAffine`. -/
theorem singleNeuronAffine_def {n : ℕ} (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    singleNeuronAffine w b x = (∑ i, w i * x i) + b := by
  rfl

/-- Evaluating `singleNeuronAffine w b` along a single coordinate update separates the `i`-th
term `w i * t` from the remaining coordinates. -/
theorem singleNeuronAffine_update {n : ℕ} (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ)
    (i : Fin n) (t : ℝ) :
    singleNeuronAffine w b (Function.update x i t) =
      w i * t + ((∑ j ∈ Finset.univ.erase i, w j * x j) + b) := by
  simp only [singleNeuronAffine]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  have hsum : ∑ j ∈ Finset.univ.erase i, w j * Function.update x i t j =
      ∑ j ∈ Finset.univ.erase i, w j * x j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hsum, add_assoc]

/-- The affine pre-activation `singleNeuronAffine w b` is element-wise monotone on every set `X`. -/
theorem isElementwiseMonotoneOn_singleNeuronAffine {n : ℕ} (X : Set (Fin n → ℝ))
    (w : Fin n → ℝ) (b : ℝ) :
    IsElementwiseMonotoneOn X (singleNeuronAffine w b) := by
  intro i x _
  simp_rw [singleNeuronAffine_update]
  rcases le_total 0 (w i) with hw | hw
  · exact Or.inl fun _ _ _ _ ht => by
      dsimp only
      linarith [mul_le_mul_of_nonneg_left ht hw]
  · exact Or.inr fun _ _ _ _ ht => by
      dsimp only
      linarith [mul_le_mul_of_nonpos_left ht hw]

/-- The affine pre-activation `singleNeuronAffine w b` is continuous on `ℝ^n`. -/
theorem continuous_singleNeuronAffine {n : ℕ} (w : Fin n → ℝ) (b : ℝ) :
    Continuous (singleNeuronAffine w b) :=
  (continuous_finsetSum Finset.univ fun i _ =>
    continuous_const.mul (continuous_apply i)).add continuous_const

/-- A single ReLU neuron `x ↦ max 0 ((∑ i, w i * x i) + b)`. -/
def reluNeuron {n : ℕ} (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) : ℝ :=
  reluScalar (singleNeuronAffine w b x)

/-- Unfolding lemma for `reluNeuron`. -/
theorem reluNeuron_def {n : ℕ} (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    reluNeuron w b x = reluScalar (singleNeuronAffine w b x) := by
  rfl

/-- A single ReLU neuron is element-wise monotone on every set `X`. -/
theorem isElementwiseMonotoneOn_reluNeuron {n : ℕ} (X : Set (Fin n → ℝ))
    (w : Fin n → ℝ) (b : ℝ) :
    IsElementwiseMonotoneOn X (reluNeuron w b) :=
  (isElementwiseMonotoneOn_singleNeuronAffine X w b).comp_monotone monotone_reluScalar

/-- A single ReLU neuron is continuous on `ℝ^n`. -/
theorem continuous_reluNeuron {n : ℕ} (w : Fin n → ℝ) (b : ℝ) :
    Continuous (reluNeuron w b) :=
  continuous_reluScalar.comp (continuous_singleNeuronAffine w b)

/-- A single logistic sigmoid neuron `x ↦ (1 + exp (-((∑ i, w i * x i) + b)))⁻¹`. -/
noncomputable def sigmoidNeuron {n : ℕ} (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) : ℝ :=
  sigmoidScalar (singleNeuronAffine w b x)

/-- Unfolding lemma for `sigmoidNeuron`. -/
theorem sigmoidNeuron_def {n : ℕ} (w : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    sigmoidNeuron w b x = sigmoidScalar (singleNeuronAffine w b x) := by
  rfl

/-- A single sigmoid neuron is element-wise monotone on every set `X`. -/
theorem isElementwiseMonotoneOn_sigmoidNeuron {n : ℕ} (X : Set (Fin n → ℝ))
    (w : Fin n → ℝ) (b : ℝ) :
    IsElementwiseMonotoneOn X (sigmoidNeuron w b) :=
  (isElementwiseMonotoneOn_singleNeuronAffine X w b).comp_monotone monotone_sigmoidScalar

/-- A single sigmoid neuron is continuous on `ℝ^n`. -/
theorem continuous_sigmoidNeuron {n : ℕ} (w : Fin n → ℝ) (b : ℝ) :
    Continuous (sigmoidNeuron w b) :=
  continuous_sigmoidScalar.comp (continuous_singleNeuronAffine w b)

/-- Depth-1 `TauCeti.Neuromanifold.MLPSpec` with widths `![n, 1]`, representing a single affine
output unit (linear regression or linear classifier pre-activation). -/
abbrev singleLinearSpec (n : ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ 1 where
  width := ![n, 1]
  activation := Fin.elim0

/-- Depth-2 `TauCeti.Neuromanifold.MLPSpec` with widths `![n, 1, 1]` and ReLU hidden activation. -/
abbrev singleReluNeuronSpec (n : ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ 2 where
  width := ![n, 1, 1]
  activation := fun _ => reluScalar

/-- Depth-2 `TauCeti.Neuromanifold.MLPSpec` with widths `![n, 1, 1]` and sigmoid hidden
activation. -/
noncomputable abbrev singleSigmoidNeuronSpec (n : ℕ) : TauCeti.Neuromanifold.MLPSpec ℝ 2 where
  width := ![n, 1, 1]
  activation := fun _ => sigmoidScalar

private theorem fcnnRealize_apply_zero {L n : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ (L + 1))
    (hn : A.width 0 = n) (hm : A.width (Fin.last (L + 1)) = 1)
    (θ : A.Parameters) (x : Fin n → ℝ) :
    fcnnRealize A hn hm θ x 0 =
      A.realize θ (fun i : Fin (A.width 0) => x (Fin.cast hn i))
        ⟨0, by rw [hm]; exact Nat.zero_lt_one⟩ := by
  suffices hgen : ∀ {m : ℕ} (hm' : A.width (Fin.last (L + 1)) = m) (hm1 : m = 1)
      (j : Fin m) (hj : j.val = 0),
      fcnnRealize A hn hm' θ x j =
        A.realize θ (fun i : Fin (A.width 0) => x (Fin.cast hn i)) ⟨0, by rw [hm']; omega⟩ from
    hgen hm rfl 0 rfl
  intro m hm' hm1 j hj
  subst hm'
  subst hn
  have hcast : (fun i : Fin (A.width 0) => x (Fin.cast rfl i)) = x := by
    ext i
    simp
  rw [hcast, fcnnRealize_rfl]
  congr 1
  ext
  exact hj

private theorem depth_one_realize_eq_affine {A : TauCeti.Neuromanifold.MLPSpec ℝ 1}
    (hm1 : A.width (Fin.last 1) = 1) (θ : A.Parameters) (x : Fin (A.width 0) → ℝ) :
    A.realize θ x ⟨0, by rw [hm1]; exact Nat.zero_lt_one⟩ =
      singleNeuronAffine
        (fun i => (θ 0).1
          ⟨0, by change 0 < A.width (Fin.last 1); rw [hm1]; exact Nat.zero_lt_one⟩ i)
        ((θ 0).2 ⟨0, by change 0 < A.width (Fin.last 1); rw [hm1]; exact Nat.zero_lt_one⟩) x := by
  rw [TauCeti.Neuromanifold.MLPSpec.realize_depth_one]
  simp [singleNeuronAffine, Matrix.mulVec, dotProduct]

private theorem isAffineReal_of_dim_one {m : ℕ} (hm1 : m = 1) {f : (Fin m → ℝ) → ℝ}
    (hf : IsAffineReal f) :
    ∃ a b : ℝ, ∀ y : Fin m → ℝ, f y = a * y ⟨0, by omega⟩ + b := by
  subst hm1
  exact isAffineReal_fin_one_eq hf

/-- Any depth-1 MLP with input width `n` and output width `1`, composed with an affine
satisfaction function `fSat : ℝ^1 → ℝ`, is element-wise monotone on every set `X`. -/
theorem isElementwiseMonotoneOn_fSat_fcnnRealize_depth_one {n : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ 1) (hn : A.width 0 = n)
    (hm : A.width (Fin.last 1) = 1) (θ : A.Parameters)
    (X : Set (Fin n → ℝ)) {fSat : (Fin 1 → ℝ) → ℝ} (hfSat : IsAffineReal fSat) :
    IsElementwiseMonotoneOn X (fun x => fSat (fcnnRealize A hn hm θ x)) := by
  suffices hgen : ∀ {m : ℕ} (hm' : A.width (Fin.last 1) = m) (hm1 : m = 1)
      (fSat' : (Fin m → ℝ) → ℝ), IsAffineReal fSat' →
      IsElementwiseMonotoneOn X (fun x => fSat' (fcnnRealize A hn hm' θ x)) from
    hgen hm rfl fSat hfSat
  intro m hm' hm1 fSat' hfSat'
  subst hn
  subst hm'
  obtain ⟨a, b, hab⟩ := isAffineReal_of_dim_one hm1 hfSat'
  have hpos : 0 < A.width (Fin.last 1) := by rw [hm1]; exact Nat.zero_lt_one
  have hrew : (fun x => fSat' (fcnnRealize A rfl rfl θ x)) =
      fun x => a * singleNeuronAffine (fun i => (θ 0).1 ⟨0, hpos⟩ i)
        ((θ 0).2 ⟨0, hpos⟩) x + b := by
    ext x
    rw [hab, fcnnRealize_rfl, depth_one_realize_eq_affine hm1]
  rw [hrew]
  exact (isElementwiseMonotoneOn_singleNeuronAffine X _ _).comp_affine_scalar a b

/-- Any depth-1 MLP with input width `n` and output width `1`, composed with an affine
satisfaction function `fSat : ℝ^1 → ℝ`, is continuous on `ℝ^n`. -/
theorem continuous_fSat_fcnnRealize_depth_one {n : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ 1) (hn : A.width 0 = n)
    (hm : A.width (Fin.last 1) = 1) (θ : A.Parameters)
    {fSat : (Fin 1 → ℝ) → ℝ} (hfSat : IsAffineReal fSat) :
    Continuous (fun x => fSat (fcnnRealize A hn hm θ x)) := by
  suffices hgen : ∀ {m : ℕ} (hm' : A.width (Fin.last 1) = m) (hm1 : m = 1)
      (fSat' : (Fin m → ℝ) → ℝ), IsAffineReal fSat' →
      Continuous (fun x => fSat' (fcnnRealize A hn hm' θ x)) from
    hgen hm rfl fSat hfSat
  intro m hm' hm1 fSat' hfSat'
  subst hn
  subst hm'
  obtain ⟨a, b, hab⟩ := isAffineReal_of_dim_one hm1 hfSat'
  have hpos : 0 < A.width (Fin.last 1) := by rw [hm1]; exact Nat.zero_lt_one
  have hrew : (fun x => fSat' (fcnnRealize A rfl rfl θ x)) =
      fun x => a * singleNeuronAffine (fun i => (θ 0).1 ⟨0, hpos⟩ i)
        ((θ 0).2 ⟨0, hpos⟩) x + b := by
    ext x
    rw [hab, fcnnRealize_rfl, depth_one_realize_eq_affine hm1]
  rw [hrew]
  exact (continuous_const.mul (continuous_singleNeuronAffine _ _)).add continuous_const

/-- Evaluation formula for `singleLinearSpec n`: its realization at `x` is the affine map
`singleNeuronAffine` determined by its weight row and bias. -/
theorem fcnnRealize_singleLinearSpec_apply {n : ℕ}
    (θ : (singleLinearSpec n).Parameters) (x : Fin n → ℝ) :
    fcnnRealize (m := 1) (singleLinearSpec n) rfl rfl θ x 0 =
      singleNeuronAffine (fun i => (θ 0).1 ⟨0, (Nat.zero_lt_one : 0 < _)⟩ i)
        ((θ 0).2 ⟨0, (Nat.zero_lt_one : 0 < _)⟩) x :=
  (fcnnRealize_apply_zero (singleLinearSpec n) rfl rfl θ x).trans
    (depth_one_realize_eq_affine rfl θ x)

/-- `singleLinearSpec n` composed with any affine satisfaction function is element-wise monotone
on every set `X`. -/
theorem isElementwiseMonotoneOn_fSat_fcnnRealize_singleLinearSpec {n : ℕ}
    (θ : (singleLinearSpec n).Parameters) (X : Set (Fin n → ℝ))
    {fSat : (Fin 1 → ℝ) → ℝ} (hfSat : IsAffineReal fSat) :
    IsElementwiseMonotoneOn X (fun x => fSat (fcnnRealize (singleLinearSpec n) rfl rfl θ x)) :=
  isElementwiseMonotoneOn_fSat_fcnnRealize_depth_one (singleLinearSpec n) rfl rfl θ X hfSat

/-- `singleLinearSpec n` composed with any affine satisfaction function is continuous on `ℝ^n`. -/
theorem continuous_fSat_fcnnRealize_singleLinearSpec {n : ℕ}
    (θ : (singleLinearSpec n).Parameters)
    {fSat : (Fin 1 → ℝ) → ℝ} (hfSat : IsAffineReal fSat) :
    Continuous (fun x => fSat (fcnnRealize (singleLinearSpec n) rfl rfl θ x)) :=
  continuous_fSat_fcnnRealize_depth_one (singleLinearSpec n) rfl rfl θ hfSat

private theorem depth_two_unit_realize_eq {A : TauCeti.Neuromanifold.MLPSpec ℝ 2}
    (hhid : A.width 1 = 1) (hm1 : A.width (Fin.last 2) = 1)
    (θ : A.Parameters) (x : Fin (A.width 0) → ℝ) :
    A.realize θ x ⟨0, by rw [hm1]; exact Nat.zero_lt_one⟩ =
      (θ (Fin.last 1)).1 ⟨0, by change 0 < A.width (Fin.last 2); rw [hm1]; exact Nat.zero_lt_one⟩
        ⟨0, by change 0 < A.width 1; rw [hhid]; exact Nat.zero_lt_one⟩ *
        A.activation 0 (singleNeuronAffine
          (fun i => (θ 0).1 ⟨0, by change 0 < A.width 1; rw [hhid]; exact Nat.zero_lt_one⟩ i)
          ((θ 0).2 ⟨0, by change 0 < A.width 1; rw [hhid]; exact Nat.zero_lt_one⟩) x) +
      (θ (Fin.last 1)).2
        ⟨0, by change 0 < A.width (Fin.last 2); rw [hm1]; exact Nat.zero_lt_one⟩ := by
  have heval : A.evalPrefix θ x (Fin.last 1).castSucc =
      fun j => A.activation 0 (((θ 0).1.mulVec x) j + (θ 0).2 j) := by
    have hstep := TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ A θ x 0
    have hzero : A.evalPrefix θ x (Fin.castSucc 0) = x :=
      TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero A θ x
    have hact : A.layerActivation 0 = A.activation 0 :=
      A.layerActivation_castSucc 0
    rw [hzero, hact] at hstep
    exact hstep
  rw [TauCeti.Neuromanifold.MLPSpec.realize_succ, heval]
  have hpos1 : 0 < A.width 1 := by rw [hhid]; exact Nat.zero_lt_one
  have huniq : (Finset.univ : Finset (Fin (A.width 1))) = {⟨0, hpos1⟩} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext
    exact Nat.lt_one_iff.1 (lt_of_lt_of_eq k.isLt hhid)
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, huniq, Finset.sum_singleton,
    singleNeuronAffine]

/-- Evaluation formula for `singleReluNeuronSpec n`: its realization at `x` is an affine scaling
of `reluNeuron`. -/
theorem fcnnRealize_singleReluNeuronSpec_apply {n : ℕ}
    (θ : (singleReluNeuronSpec n).Parameters) (x : Fin n → ℝ) :
    fcnnRealize (m := 1) (singleReluNeuronSpec n) rfl rfl θ x 0 =
      (θ 1).1 ⟨0, (Nat.zero_lt_one : 0 < _)⟩ ⟨0, (Nat.zero_lt_one : 0 < _)⟩ *
        reluNeuron (fun i => (θ 0).1 ⟨0, (Nat.zero_lt_one : 0 < _)⟩ i)
          ((θ 0).2 ⟨0, (Nat.zero_lt_one : 0 < _)⟩) x +
      (θ 1).2 ⟨0, (Nat.zero_lt_one : 0 < _)⟩ :=
  (fcnnRealize_apply_zero (singleReluNeuronSpec n) rfl rfl θ x).trans
    (depth_two_unit_realize_eq rfl rfl θ x)

/-- `singleReluNeuronSpec n` has element-wise monotone output coordinate on every set `X`. -/
theorem isElementwiseMonotoneOn_fcnnRealize_singleReluNeuronSpec {n : ℕ}
    (θ : (singleReluNeuronSpec n).Parameters) (X : Set (Fin n → ℝ)) :
    IsElementwiseMonotoneOn X
      (fun x => fcnnRealize (m := 1) (singleReluNeuronSpec n) rfl rfl θ x 0) := by
  have heq : (fun x => fcnnRealize (m := 1) (singleReluNeuronSpec n) rfl rfl θ x 0) =
      fun x => (θ 1).1 ⟨0, (Nat.zero_lt_one : 0 < _)⟩ ⟨0, (Nat.zero_lt_one : 0 < _)⟩ *
        reluNeuron (fun i => (θ 0).1 ⟨0, (Nat.zero_lt_one : 0 < _)⟩ i)
          ((θ 0).2 ⟨0, (Nat.zero_lt_one : 0 < _)⟩) x +
        (θ 1).2 ⟨0, (Nat.zero_lt_one : 0 < _)⟩ :=
    funext (fcnnRealize_singleReluNeuronSpec_apply θ)
  exact heq ▸ (isElementwiseMonotoneOn_reluNeuron X _ _).comp_affine_scalar _ _

/-- `singleReluNeuronSpec n` has continuous realization on `ℝ^n`. -/
theorem continuous_fcnnRealize_singleReluNeuronSpec {n : ℕ}
    (θ : (singleReluNeuronSpec n).Parameters) :
    Continuous (fcnnRealize (m := 1) (singleReluNeuronSpec n) rfl rfl θ) := by
  refine continuous_pi_iff.2 fun j => ?_
  rw [Fin.eq_zero j]
  have heq : (fun x => fcnnRealize (m := 1) (singleReluNeuronSpec n) rfl rfl θ x 0) =
      fun x => (θ 1).1 ⟨0, (Nat.zero_lt_one : 0 < _)⟩ ⟨0, (Nat.zero_lt_one : 0 < _)⟩ *
        reluNeuron (fun i => (θ 0).1 ⟨0, (Nat.zero_lt_one : 0 < _)⟩ i)
          ((θ 0).2 ⟨0, (Nat.zero_lt_one : 0 < _)⟩) x +
        (θ 1).2 ⟨0, (Nat.zero_lt_one : 0 < _)⟩ :=
    funext (fcnnRealize_singleReluNeuronSpec_apply θ)
  rw [heq]
  exact (continuous_const.mul (continuous_reluNeuron _ _)).add continuous_const

/-- `singleReluNeuronSpec n` composed with any affine satisfaction function `fSat : ℝ^1 → ℝ`
is element-wise monotone on every set `X`. -/
theorem isElementwiseMonotoneOn_fSat_fcnnRealize_singleReluNeuronSpec {n : ℕ}
    (θ : (singleReluNeuronSpec n).Parameters) (X : Set (Fin n → ℝ))
    {fSat : (Fin 1 → ℝ) → ℝ} (hfSat : IsAffineReal fSat) :
    IsElementwiseMonotoneOn X
      (fun x => fSat (fcnnRealize (singleReluNeuronSpec n) rfl rfl θ x)) :=
  (isElementwiseMonotoneOn_fcnnRealize_singleReluNeuronSpec θ X).comp_isAffineReal_unit hfSat

/-- `singleReluNeuronSpec n` composed with any affine satisfaction function `fSat : ℝ^1 → ℝ`
is continuous on `ℝ^n`. -/
theorem continuous_fSat_fcnnRealize_singleReluNeuronSpec {n : ℕ}
    (θ : (singleReluNeuronSpec n).Parameters)
    {fSat : (Fin 1 → ℝ) → ℝ} (hfSat : IsAffineReal fSat) :
    Continuous (fun x => fSat (fcnnRealize (singleReluNeuronSpec n) rfl rfl θ x)) :=
  hfSat.continuous_fin.comp (continuous_fcnnRealize_singleReluNeuronSpec θ)

/-- Evaluation formula for `singleSigmoidNeuronSpec n`: its realization at `x` is an affine
scaling of `sigmoidNeuron`. -/
theorem fcnnRealize_singleSigmoidNeuronSpec_apply {n : ℕ}
    (θ : (singleSigmoidNeuronSpec n).Parameters) (x : Fin n → ℝ) :
    fcnnRealize (m := 1) (singleSigmoidNeuronSpec n) rfl rfl θ x 0 =
      (θ 1).1 ⟨0, (Nat.zero_lt_one : 0 < _)⟩ ⟨0, (Nat.zero_lt_one : 0 < _)⟩ *
        sigmoidNeuron (fun i => (θ 0).1 ⟨0, (Nat.zero_lt_one : 0 < _)⟩ i)
          ((θ 0).2 ⟨0, (Nat.zero_lt_one : 0 < _)⟩) x +
      (θ 1).2 ⟨0, (Nat.zero_lt_one : 0 < _)⟩ :=
  (fcnnRealize_apply_zero (singleSigmoidNeuronSpec n) rfl rfl θ x).trans
    (depth_two_unit_realize_eq rfl rfl θ x)

/-- `singleSigmoidNeuronSpec n` has element-wise monotone output coordinate on every set `X`. -/
theorem isElementwiseMonotoneOn_fcnnRealize_singleSigmoidNeuronSpec {n : ℕ}
    (θ : (singleSigmoidNeuronSpec n).Parameters) (X : Set (Fin n → ℝ)) :
    IsElementwiseMonotoneOn X
      (fun x => fcnnRealize (m := 1) (singleSigmoidNeuronSpec n) rfl rfl θ x 0) := by
  have heq : (fun x => fcnnRealize (m := 1) (singleSigmoidNeuronSpec n) rfl rfl θ x 0) =
      fun x => (θ 1).1 ⟨0, (Nat.zero_lt_one : 0 < _)⟩ ⟨0, (Nat.zero_lt_one : 0 < _)⟩ *
        sigmoidNeuron (fun i => (θ 0).1 ⟨0, (Nat.zero_lt_one : 0 < _)⟩ i)
          ((θ 0).2 ⟨0, (Nat.zero_lt_one : 0 < _)⟩) x +
        (θ 1).2 ⟨0, (Nat.zero_lt_one : 0 < _)⟩ :=
    funext (fcnnRealize_singleSigmoidNeuronSpec_apply θ)
  exact heq ▸ (isElementwiseMonotoneOn_sigmoidNeuron X _ _).comp_affine_scalar _ _

/-- `singleSigmoidNeuronSpec n` has continuous realization on `ℝ^n`. -/
theorem continuous_fcnnRealize_singleSigmoidNeuronSpec {n : ℕ}
    (θ : (singleSigmoidNeuronSpec n).Parameters) :
    Continuous (fcnnRealize (m := 1) (singleSigmoidNeuronSpec n) rfl rfl θ) := by
  refine continuous_pi_iff.2 fun j => ?_
  rw [Fin.eq_zero j]
  have heq : (fun x => fcnnRealize (m := 1) (singleSigmoidNeuronSpec n) rfl rfl θ x 0) =
      fun x => (θ 1).1 ⟨0, (Nat.zero_lt_one : 0 < _)⟩ ⟨0, (Nat.zero_lt_one : 0 < _)⟩ *
        sigmoidNeuron (fun i => (θ 0).1 ⟨0, (Nat.zero_lt_one : 0 < _)⟩ i)
          ((θ 0).2 ⟨0, (Nat.zero_lt_one : 0 < _)⟩) x +
        (θ 1).2 ⟨0, (Nat.zero_lt_one : 0 < _)⟩ :=
    funext (fcnnRealize_singleSigmoidNeuronSpec_apply θ)
  rw [heq]
  exact (continuous_const.mul (continuous_sigmoidNeuron _ _)).add continuous_const

/-- `singleSigmoidNeuronSpec n` composed with any affine satisfaction function `fSat : ℝ^1 → ℝ`
is element-wise monotone on every set `X`. -/
theorem isElementwiseMonotoneOn_fSat_fcnnRealize_singleSigmoidNeuronSpec {n : ℕ}
    (θ : (singleSigmoidNeuronSpec n).Parameters) (X : Set (Fin n → ℝ))
    {fSat : (Fin 1 → ℝ) → ℝ} (hfSat : IsAffineReal fSat) :
    IsElementwiseMonotoneOn X
      (fun x => fSat (fcnnRealize (singleSigmoidNeuronSpec n) rfl rfl θ x)) :=
  (isElementwiseMonotoneOn_fcnnRealize_singleSigmoidNeuronSpec θ X).comp_isAffineReal_unit hfSat

/-- `singleSigmoidNeuronSpec n` composed with any affine satisfaction function `fSat : ℝ^1 → ℝ`
is continuous on `ℝ^n`. -/
theorem continuous_fSat_fcnnRealize_singleSigmoidNeuronSpec {n : ℕ}
    (θ : (singleSigmoidNeuronSpec n).Parameters)
    {fSat : (Fin 1 → ℝ) → ℝ} (hfSat : IsAffineReal fSat) :
    Continuous (fun x => fSat (fcnnRealize (singleSigmoidNeuronSpec n) rfl rfl θ x)) :=
  hfSat.continuous_fin.comp (continuous_fcnnRealize_singleSigmoidNeuronSpec θ)

/-! ### Section 3.2 and Appendix A.4, Lemma A.6: Hyper-Rectangles and Optimal Vertices -/

/-- The closed hyper-rectangle `∏_{i} [l i, u i]` in `ℝ^n`. -/
@[expose] def hyperRectangle {n : ℕ} (l u : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun i => Set.Icc (l i) (u i))

/-- Unfolding lemma for `hyperRectangle`. -/
theorem hyperRectangle_def {n : ℕ} (l u : Fin n → ℝ) :
    hyperRectangle l u = Set.univ.pi (fun i => Set.Icc (l i) (u i)) := by
  rfl

/-- Membership characterization for `hyperRectangle`. -/
theorem mem_hyperRectangle_iff {n : ℕ} {l u : Fin n → ℝ} {x : Fin n → ℝ} :
    x ∈ hyperRectangle l u ↔ ∀ i : Fin n, l i ≤ x i ∧ x i ≤ u i := by
  simp only [hyperRectangle, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]

/-- A hyper-rectangle `∏_{i} [l i, u i]` is non-empty if and only if `l i ≤ u i` for all `i`. -/
theorem nonempty_hyperRectangle_iff {n : ℕ} (l u : Fin n → ℝ) :
    (hyperRectangle l u).Nonempty ↔ ∀ i : Fin n, l i ≤ u i := by
  constructor
  · rintro ⟨x, hx⟩ i
    have hi := mem_hyperRectangle_iff.1 hx i
    exact hi.1.trans hi.2
  · intro h
    exact ⟨l, mem_hyperRectangle_iff.2 fun i => ⟨le_rfl, h i⟩⟩

/-- Every hyper-rectangle in `ℝ^n` is compact. -/
theorem isCompact_hyperRectangle {n : ℕ} (l u : Fin n → ℝ) :
    IsCompact (hyperRectangle l u) :=
  isCompact_univ_pi fun _ => isCompact_Icc

/-- Every hyper-rectangle in `ℝ^n` is a convex polyhedron. -/
theorem isConvexPolyhedron_hyperRectangle {n : ℕ} (l u : Fin n → ℝ) :
    TauCeti.IsConvexPolyhedron (hyperRectangle l u) :=
  TauCeti.isConvexPolyhedron_pi_Icc l u

/-- Every hyper-rectangle in `ℝ^n` is closed. -/
theorem isClosed_hyperRectangle {n : ℕ} (l u : Fin n → ℝ) :
    IsClosed (hyperRectangle l u) :=
  (isConvexPolyhedron_hyperRectangle l u).isClosed

/-- Every hyper-rectangle in `ℝ^n` is convex. -/
theorem convex_hyperRectangle {n : ℕ} (l u : Fin n → ℝ) :
    Convex ℝ (hyperRectangle l u) :=
  (isConvexPolyhedron_hyperRectangle l u).convex

/-- The extreme points (vertices) of a non-empty hyper-rectangle `∏_i [l i, u i]` are the
Cartesian product of the endpoint pairs `{l i, u i}`. -/
theorem extremePoints_hyperRectangle {n : ℕ} (l u : Fin n → ℝ) (hlu : ∀ i, l i ≤ u i) :
    Set.extremePoints ℝ (hyperRectangle l u) = Set.univ.pi (fun i => {l i, u i}) := by
  rw [hyperRectangle, extremePoints_pi]
  congr 1
  funext i
  exact Set.extremePoints_Icc (hlu i)

/-- Coordinate-wise characterization of extreme points of a non-empty hyper-rectangle. -/
theorem mem_extremePoints_hyperRectangle_iff {n : ℕ} {l u : Fin n → ℝ}
    (hlu : ∀ i, l i ≤ u i) {x : Fin n → ℝ} :
    x ∈ Set.extremePoints ℝ (hyperRectangle l u) ↔ ∀ i : Fin n, x i = l i ∨ x i = u i := by
  rw [extremePoints_hyperRectangle l u hlu]
  simp

/-- A non-empty hyper-rectangle in `ℝ^n` has finitely many extreme points. -/
theorem finite_extremePoints_hyperRectangle {n : ℕ} (l u : Fin n → ℝ)
    (hlu : ∀ i, l i ≤ u i) :
    (Set.extremePoints ℝ (hyperRectangle l u)).Finite := by
  rw [extremePoints_hyperRectangle l u hlu]
  exact Set.Finite.pi fun _ => (Set.finite_singleton _).insert _

private theorem toFinset_extremePoints_hyperRectangle_eq_piFinset {n : ℕ} (l u : Fin n → ℝ)
    (hlu : ∀ i, l i ≤ u i) [DecidableEq ℝ] :
    (finite_extremePoints_hyperRectangle l u hlu).toFinset =
      Fintype.piFinset (fun i : Fin n => ({l i, u i} : Finset ℝ)) := by
  apply Finset.coe_injective
  rw [Set.Finite.coe_toFinset, extremePoints_hyperRectangle l u hlu, Fintype.coe_piFinset]
  congr 1
  ext i x
  simp

/-- A non-empty hyper-rectangle in `ℝ^n` has at most `2 ^ n` extreme points. -/
theorem card_extremePoints_hyperRectangle_le {n : ℕ} (l u : Fin n → ℝ)
    (hlu : ∀ i, l i ≤ u i) :
    (finite_extremePoints_hyperRectangle l u hlu).toFinset.card ≤ 2 ^ n := by
  classical
  rw [toFinset_extremePoints_hyperRectangle_eq_piFinset l u hlu, Fintype.card_piFinset]
  calc ∏ i : Fin n, ({l i, u i} : Finset ℝ).card
      ≤ ∏ _i : Fin n, 2 := Finset.prod_le_prod fun i _ =>
        le_trans (Finset.card_insert_le _ _) (by simp)
    _ = 2 ^ n := by simp

/-- A full-dimensional hyper-rectangle in `ℝ^n` (with `l i < u i` for all `i`) has exact
extreme-point count `2 ^ n`. -/
theorem card_extremePoints_hyperRectangle_eq {n : ℕ} (l u : Fin n → ℝ)
    (hlu : ∀ i, l i < u i) :
    (finite_extremePoints_hyperRectangle l u (fun i => (hlu i).le)).toFinset.card = 2 ^ n := by
  classical
  rw [toFinset_extremePoints_hyperRectangle_eq_piFinset l u (fun i => (hlu i).le),
    Fintype.card_piFinset]
  have hcard : ∀ i : Fin n, ({l i, u i} : Finset ℝ).card = 2 :=
    fun i => Finset.card_pair (hlu i).ne
  simp [hcard]

/-- Any continuous real-valued function on a non-empty hyper-rectangle attains its global
minimum on the hyper-rectangle. -/
theorem elem_monot_exists_global_min {n : ℕ} (l u : Fin n → ℝ)
    (hlu : ∀ i, l i ≤ u i) {h : (Fin n → ℝ) → ℝ}
    (hh : ContinuousOn h (hyperRectangle l u)) :
    ∃ xStar ∈ hyperRectangle l u, IsMinOn h (hyperRectangle l u) xStar :=
  (isCompact_hyperRectangle l u).exists_isMinOn
    ((nonempty_hyperRectangle_iff l u).2 hlu) hh

private theorem update_mem_hyperRectangle {n : ℕ} {l u : Fin n → ℝ} {y : Fin n → ℝ}
    (hy : y ∈ hyperRectangle l u) (i : Fin n) {t : ℝ} (ht : l i ≤ t ∧ t ≤ u i) :
    Function.update y i t ∈ hyperRectangle l u := by
  rw [mem_hyperRectangle_iff] at hy ⊢
  intro j
  rcases eq_or_ne j i with rfl | hji
  · simpa using ht
  · simpa [Function.update_of_ne hji] using hy j

/-- Given any global minimiser `xStar` of an element-wise monotone function `h` on a
hyper-rectangle `∏_i [l i, u i]`, there exists an extreme point `v` of the hyper-rectangle that
also globally minimises `h` and achieves `h v = h xStar`. -/
theorem elem_monot_exists_vertex_minimiser_of_minimiser {n : ℕ} (l u : Fin n → ℝ)
    (hlu : ∀ i, l i ≤ u i) {h : (Fin n → ℝ) → ℝ}
    (hmon : IsElementwiseMonotoneOn (hyperRectangle l u) h)
    {xStar : Fin n → ℝ} (hxStar : xStar ∈ hyperRectangle l u)
    (hmin : IsMinOn h (hyperRectangle l u) xStar) :
    ∃ v ∈ Set.extremePoints ℝ (hyperRectangle l u),
      IsMinOn h (hyperRectangle l u) v ∧ h v = h xStar := by
  have hind : ∀ k : ℕ, k ≤ n →
      ∃ y ∈ hyperRectangle l u, h y ≤ h xStar ∧
        ∀ i : Fin n, i.val < k → y i = l i ∨ y i = u i := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨xStar, hxStar, le_rfl, fun i hi => by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨y, hy, hy_le, hy_vert⟩ := ih (by omega)
      let idx : Fin n := ⟨k, by omega⟩
      have hidx_bounds := mem_hyperRectangle_iff.1 hy idx
      have hy_slice : y idx ∈ {t | Function.update y idx t ∈ hyperRectangle l u} := by
        simpa [Function.update_eq_self] using hy
      rcases hmon idx y hy with hinc | hdec
      · let y' := Function.update y idx (l idx)
        have hy'_mem : y' ∈ hyperRectangle l u :=
          update_mem_hyperRectangle hy idx ⟨le_rfl, hlu idx⟩
        have hy'_le : h y' ≤ h xStar := by
          have hstep : h y' ≤ h (Function.update y idx (y idx)) :=
            hinc hy'_mem hy_slice hidx_bounds.1
          rw [Function.update_eq_self] at hstep
          exact hstep.trans hy_le
        refine ⟨y', hy'_mem, hy'_le, fun i hi => ?_⟩
        rcases eq_or_ne i idx with rfl | hne
        · exact Or.inl (by simp [y'])
        · have hik : i.val < k := by
            have hne_val : i.val ≠ k := fun hval => hne (Fin.ext hval)
            omega
          simpa [y', Function.update_of_ne hne] using hy_vert i hik
      · let y' := Function.update y idx (u idx)
        have hy'_mem : y' ∈ hyperRectangle l u :=
          update_mem_hyperRectangle hy idx ⟨hlu idx, le_rfl⟩
        have hy'_le : h y' ≤ h xStar := by
          have hstep : h y' ≤ h (Function.update y idx (y idx)) :=
            hdec hy_slice hy'_mem hidx_bounds.2
          rw [Function.update_eq_self] at hstep
          exact hstep.trans hy_le
        refine ⟨y', hy'_mem, hy'_le, fun i hi => ?_⟩
        rcases eq_or_ne i idx with rfl | hne
        · exact Or.inr (by simp [y'])
        · have hik : i.val < k := by
            have hne_val : i.val ≠ k := fun hval => hne (Fin.ext hval)
            omega
          simpa [y', Function.update_of_ne hne] using hy_vert i hik
  obtain ⟨v, hv_mem, hv_le, hv_vert⟩ := hind n le_rfl
  have hv_ext : v ∈ Set.extremePoints ℝ (hyperRectangle l u) :=
    (mem_extremePoints_hyperRectangle_iff hlu).2 fun i => hv_vert i i.isLt
  have hv_eq : h v = h xStar := le_antisymm hv_le (hmin hv_mem)
  refine ⟨v, hv_ext, fun z hz => ?_, hv_eq⟩
  rw [hv_eq]
  exact hmin hz

/-- Every continuous, element-wise monotone function on a non-empty hyper-rectangle attains its
global minimum at an extreme point (vertex) of the hyper-rectangle. -/
theorem elem_monot_exists_vertex_global_min {n : ℕ} (l u : Fin n → ℝ)
    (hlu : ∀ i, l i ≤ u i) {h : (Fin n → ℝ) → ℝ}
    (hh : ContinuousOn h (hyperRectangle l u))
    (hmon : IsElementwiseMonotoneOn (hyperRectangle l u) h) :
    ∃ v ∈ Set.extremePoints ℝ (hyperRectangle l u), IsMinOn h (hyperRectangle l u) v := by
  obtain ⟨xStar, hxStar, hmin⟩ := elem_monot_exists_global_min l u hlu hh
  obtain ⟨v, hv, hvmin, _⟩ :=
    elem_monot_exists_vertex_minimiser_of_minimiser l u hlu hmon hxStar hmin
  exact ⟨v, hv, hvmin⟩

/-- When the property input set `φ.inputSet` is a non-empty hyper-rectangle and `x ↦ fSat (net x)`
is continuous and element-wise monotone on it, the verification problem `V` attains a global
minimum at an extreme point of `φ.inputSet`. -/
theorem exists_vertex_isGlobalMinV_of_elem_monot {n m : ℕ}
    {net : (Fin n → ℝ) → (Fin m → ℝ)} {φ : Property n m} {fSat : (Fin m → ℝ) → ℝ}
    {l u : Fin n → ℝ} (hrect : φ.inputSet = hyperRectangle l u) (hlu : ∀ i, l i ≤ u i)
    (hcont : ContinuousOn (fun x => fSat (net x)) (hyperRectangle l u))
    (hmon : IsElementwiseMonotoneOn (hyperRectangle l u) (fun x => fSat (net x))) :
    ∃ v ∈ Set.extremePoints ℝ φ.inputSet, IsGlobalMinV net φ fSat v := by
  obtain ⟨v, hv, hvmin⟩ := elem_monot_exists_vertex_global_min l u hlu hcont hmon
  rw [← hrect] at hv hvmin
  exact ⟨v, hv, isGlobalMinV_iff.2 ⟨hv.1, hvmin⟩⟩

/-! ### Section 4.4 and Appendix A.4, Theorem 4.4: Termination and Optimality -/

/-- Upon termination of counterexample-guided repair after `nBar` steps, the final parameter
`θ (nBar - 1)` is feasible for the repair problem `R`. -/
theorem cgr_terminating_run_feasible {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    (hterm : IsCgrTerminatingRun R θ x nBar) :
    θ (nBar - 1) ∈ repairFeasibleSet R := by
  obtain ⟨hnBar, hseq, _, hnonneg⟩ := isCgrTerminatingRun_iff.1 hterm
  have hminV : IsGlobalMinV (R.net (θ (nBar - 1))) R.property R.fSat (x (nBar - 1)) :=
    (isCgrStepSequence_iff.1 hseq (nBar - 1) (by omega)).2
  rw [mem_repairFeasibleSet_iff]
  exact fun z hz => hnonneg.trans ((isGlobalMinV_iff.1 hminV).2 hz)

/-- Upon termination of counterexample-guided repair after `nBar` steps, the repaired network
`R.net (θ (nBar - 1))` models `R.property`. -/
theorem cgr_terminating_run_modelsProperty {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    (hf : IsSatisfactionFunction R.property R.fSat)
    (hterm : IsCgrTerminatingRun R θ x nBar) :
    ModelsProperty (R.net (θ (nBar - 1))) R.property :=
  (mem_repairFeasibleSet_iff_modelsProperty hf).1 (cgr_terminating_run_feasible hterm)

/-- Upon termination of counterexample-guided repair after `nBar` steps, the final parameter
`θ (nBar - 1)` is a local minimiser of the repair problem `R`. -/
theorem cgr_terminating_run_local_optimal {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    (hterm : IsCgrTerminatingRun R θ x nBar) :
    IsRepairLocalMin R (θ (nBar - 1)) := by
  have hfeas : θ (nBar - 1) ∈ repairFeasibleSet R := cgr_terminating_run_feasible hterm
  obtain ⟨hnBar, hseq, _, _⟩ := isCgrTerminatingRun_iff.1 hterm
  have hcr : IsLocalMinCR R (fun i : Fin (nBar - 1) => x i.1) (θ (nBar - 1)) :=
    (isCgrStepSequence_iff.1 hseq (nBar - 1) (by omega)).1
  have hsub : repairFeasibleSet R ⊆ crFeasibleSet R (fun i : Fin (nBar - 1) => x i.1) := by
    refine repairFeasibleSet_subset_crFeasibleSet R fun i => ?_
    exact (isGlobalMinV_iff.1 (isCgrStepSequence_iff.1 hseq i.1 (by omega)).2).1
  exact isRepairLocalMin_iff.2 ⟨hfeas, (isLocalMinCR_iff.1 hcr).2.mono hsub⟩

/-- Upon termination of global counterexample-guided repair after `nBar` steps, the final
parameter `θ (nBar - 1)` is a global minimiser of the repair problem `R`. -/
theorem cgr_terminating_run_global_optimal {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    (hterm : IsCgrGlobalTerminatingRun R θ x nBar) :
    IsRepairGlobalMin R (θ (nBar - 1)) := by
  have hfeas : θ (nBar - 1) ∈ repairFeasibleSet R :=
    cgr_terminating_run_feasible hterm.isCgrTerminatingRun
  obtain ⟨hnBar, hseq, _, _⟩ := hterm
  have hcr : IsGlobalMinCR R (fun i : Fin (nBar - 1) => x i.1) (θ (nBar - 1)) :=
    (hseq (nBar - 1) (by omega)).1
  have hsub : repairFeasibleSet R ⊆ crFeasibleSet R (fun i : Fin (nBar - 1) => x i.1) := by
    refine repairFeasibleSet_subset_crFeasibleSet R fun i => ?_
    exact (isGlobalMinV_iff.1 (hseq i.1 (by omega)).2).1
  exact isRepairGlobalMin_iff.2 ⟨hfeas, (isGlobalMinCR_iff.1 hcr).2.of_subset hsub⟩

/-- A verifier choice `x` at parameter `θ` prefers vertex global minimisers of `V` when it selects
an extreme point of `R.property.inputSet` whenever `V` attains a global minimum at an extreme
point. -/
def PrefersVertexGlobalMinV {Θ : Type*} {n m : ℕ} (R : RepairProblem Θ n m)
    (θ : Θ) (x : Fin n → ℝ) : Prop :=
  (∃ v ∈ Set.extremePoints ℝ R.property.inputSet, IsGlobalMinV (R.net θ) R.property R.fSat v) →
    x ∈ Set.extremePoints ℝ R.property.inputSet

/-- Unfolding lemma for `PrefersVertexGlobalMinV`. -/
theorem prefersVertexGlobalMinV_iff {Θ : Type*} {n m : ℕ} {R : RepairProblem Θ n m}
    {θ : Θ} {x : Fin n → ℝ} :
    PrefersVertexGlobalMinV R θ x ↔
      ((∃ v ∈ Set.extremePoints ℝ R.property.inputSet,
        IsGlobalMinV (R.net θ) R.property R.fSat v) →
        x ∈ Set.extremePoints ℝ R.property.inputSet) :=
  Iff.rfl

/-- Under continuity and element-wise monotonicity on a non-empty hyper-rectangle, a
vertex-preferring verifier choice always lies in `Set.extremePoints ℝ R.property.inputSet`. -/
theorem PrefersVertexGlobalMinV.mem_extremePoints_of_elem_monot {Θ : Type*} {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : Θ} {x : Fin n → ℝ} {l u : Fin n → ℝ}
    (hrect : R.property.inputSet = hyperRectangle l u) (hlu : ∀ i, l i ≤ u i)
    (hcont : ContinuousOn (fun z => R.fSat (R.net θ z)) (hyperRectangle l u))
    (hmon : IsElementwiseMonotoneOn (hyperRectangle l u) (fun z => R.fSat (R.net θ z)))
    (hpref : PrefersVertexGlobalMinV R θ x) :
    x ∈ Set.extremePoints ℝ R.property.inputSet :=
  hpref (exists_vertex_isGlobalMinV_of_elem_monot hrect hlu hcont hmon)

/-- Any `K`-step non-terminating CGR sequence on a hyper-rectangle choosing extreme-point
counterexamples has at most `2 ^ n` steps. -/
theorem elem_monot_hyperrect_step_bound {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {K : ℕ}
    {l u : Fin n → ℝ} (hrect : R.property.inputSet = hyperRectangle l u)
    (hlu : ∀ i, l i ≤ u i) (hseq : IsCgrStepSequence R θ x K)
    (hneg : ∀ k < K, R.fSat (R.net (θ k) (x k)) < 0)
    (hvert : ∀ k < K, x k ∈ Set.extremePoints ℝ R.property.inputSet) :
    K ≤ 2 ^ n := by
  classical
  have hlt_ne : ∀ j k : ℕ, j < k → k < K → x j ≠ x k := by
    intro j k hjk hk heq
    have hcr : IsLocalMinCR R (fun i : Fin k => x i.1) (θ k) :=
      (isCgrStepSequence_iff.1 hseq k hk).1
    have hfeas : 0 ≤ R.fSat (R.net (θ k) (x j)) :=
      mem_crFeasibleSet_iff.1 (isLocalMinCR_iff.1 hcr).1 ⟨j, hjk⟩
    rw [heq] at hfeas
    exact not_lt.2 hfeas (hneg k hk)
  have hinj : Function.Injective (fun i : Fin K => x i.1) := by
    intro a b hab
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact absurd hab (hlt_ne a.1 b.1 hlt b.2)
    · exact Fin.ext heq
    · exact absurd hab.symm (hlt_ne b.1 a.1 hgt a.2)
  let Vfin : Finset (Fin n → ℝ) := (finite_extremePoints_hyperRectangle l u hlu).toFinset
  have himg_sub : Finset.univ.image (fun i : Fin K => x i.1) ⊆ Vfin := by
    intro v hv
    rcases Finset.mem_image.1 hv with ⟨i, -, rfl⟩
    rw [Set.Finite.mem_toFinset, ← hrect]
    exact hvert i.1 i.2
  calc K = (Finset.univ : Finset (Fin K)).card := by simp
    _ = (Finset.univ.image (fun i : Fin K => x i.1)).card :=
      (Finset.card_image_of_injective Finset.univ hinj).symm
    _ ≤ Vfin.card := Finset.card_le_card himg_sub
    _ ≤ 2 ^ n := card_extremePoints_hyperRectangle_le l u hlu

/-- Any `K`-step non-terminating CGR sequence on a hyper-rectangle with continuous, element-wise
monotone constraints and vertex-preferring verifier choices has at most `2 ^ n` steps. -/
theorem elem_monot_hyperrect_step_bound_of_prefersVertex {Θ : Type*} [TopologicalSpace Θ]
    {n m : ℕ} {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {K : ℕ}
    {l u : Fin n → ℝ} (hrect : R.property.inputSet = hyperRectangle l u)
    (hlu : ∀ i, l i ≤ u i)
    (hcont : ∀ θ', ContinuousOn (fun z => R.fSat (R.net θ' z)) (hyperRectangle l u))
    (hmon : ∀ θ', IsElementwiseMonotoneOn (hyperRectangle l u) (fun z => R.fSat (R.net θ' z)))
    (hseq : IsCgrStepSequence R θ x K)
    (hneg : ∀ k < K, R.fSat (R.net (θ k) (x k)) < 0)
    (hpref : ∀ k < K, PrefersVertexGlobalMinV R (θ k) (x k)) :
    K ≤ 2 ^ n :=
  elem_monot_hyperrect_step_bound hrect hlu hseq hneg fun k hk =>
    (hpref k hk).mem_extremePoints_of_elem_monot hrect hlu (hcont (θ k)) (hmon (θ k))

/-- Counterexample-guided repair on a hyper-rectangle admits no infinite execution choosing
extreme-point counterexamples. -/
theorem elem_monot_hyperrect_no_infinite_run {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {l u : Fin n → ℝ}
    (hrect : R.property.inputSet = hyperRectangle l u) (hlu : ∀ i, l i ≤ u i) :
    ¬ ∃ θ x, IsCgrInfiniteRun R θ x ∧ ∀ k, x k ∈ Set.extremePoints ℝ R.property.inputSet := by
  rintro ⟨θ, x, hinf, hvert⟩
  have hbound : 2 ^ n + 1 ≤ 2 ^ n :=
    elem_monot_hyperrect_step_bound hrect hlu (hinf.isCgrStepSequence (2 ^ n + 1))
      (fun k _ => (isCgrInfiniteRun_iff.1 hinf k).2.2) (fun k _ => hvert k)
  omega

/-- Counterexample-guided repair on a hyper-rectangle with continuous, element-wise monotone
constraints admits no infinite vertex-preferring execution. -/
theorem elem_monot_hyperrect_no_infinite_run_of_prefersVertex {Θ : Type*} [TopologicalSpace Θ]
    {n m : ℕ} {R : RepairProblem Θ n m} {l u : Fin n → ℝ}
    (hrect : R.property.inputSet = hyperRectangle l u) (hlu : ∀ i, l i ≤ u i)
    (hcont : ∀ θ, ContinuousOn (fun z => R.fSat (R.net θ z)) (hyperRectangle l u))
    (hmon : ∀ θ, IsElementwiseMonotoneOn (hyperRectangle l u) (fun z => R.fSat (R.net θ z))) :
    ¬ ∃ θ x, IsCgrInfiniteRun R θ x ∧ ∀ k, PrefersVertexGlobalMinV R (θ k) (x k) := by
  rintro ⟨θ, x, hinf, hpref⟩
  exact elem_monot_hyperrect_no_infinite_run hrect hlu
    ⟨θ, x, hinf, fun k =>
      (hpref k).mem_extremePoints_of_elem_monot hrect hlu (hcont (θ k)) (hmon (θ k))⟩

/-- Any terminating CGR run on a hyper-rectangle choosing extreme-point counterexamples terminates
in at most `2 ^ n + 1` steps, satisfies `R.property`, and returns a local minimiser of `R`. -/
theorem elem_monot_hyperrect_terminating_run {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    {l u : Fin n → ℝ} (hrect : R.property.inputSet = hyperRectangle l u)
    (hlu : ∀ i, l i ≤ u i) (hf : IsSatisfactionFunction R.property R.fSat)
    (hterm : IsCgrTerminatingRun R θ x nBar)
    (hvert : ∀ k < nBar, x k ∈ Set.extremePoints ℝ R.property.inputSet) :
    nBar ≤ 2 ^ n + 1 ∧ ModelsProperty (R.net (θ (nBar - 1))) R.property ∧
      IsRepairLocalMin R (θ (nBar - 1)) := by
  obtain ⟨hnBar, hseq, hneg, _⟩ := isCgrTerminatingRun_iff.1 hterm
  have hseq' : IsCgrStepSequence R θ x (nBar - 1) :=
    isCgrStepSequence_iff.2 fun k hk => isCgrStepSequence_iff.1 hseq k (by omega)
  have hbound : nBar - 1 ≤ 2 ^ n :=
    elem_monot_hyperrect_step_bound hrect hlu hseq'
      (fun k hk => hneg k (by omega)) (fun k hk => hvert k (by omega))
  exact ⟨by omega, cgr_terminating_run_modelsProperty hf hterm,
    cgr_terminating_run_local_optimal hterm⟩

/-- Any vertex-preferring terminating CGR run on a hyper-rectangle with continuous, element-wise
monotone constraints terminates in at most `2 ^ n + 1` steps, satisfies `R.property`, and returns
a local minimiser of `R`. -/
theorem elem_monot_hyperrect_terminating_run_of_prefersVertex {Θ : Type*} [TopologicalSpace Θ]
    {n m : ℕ} {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    {l u : Fin n → ℝ} (hrect : R.property.inputSet = hyperRectangle l u)
    (hlu : ∀ i, l i ≤ u i)
    (hcont : ∀ θ', ContinuousOn (fun z => R.fSat (R.net θ' z)) (hyperRectangle l u))
    (hmon : ∀ θ', IsElementwiseMonotoneOn (hyperRectangle l u) (fun z => R.fSat (R.net θ' z)))
    (hf : IsSatisfactionFunction R.property R.fSat)
    (hterm : IsCgrTerminatingRun R θ x nBar)
    (hpref : ∀ k < nBar, PrefersVertexGlobalMinV R (θ k) (x k)) :
    nBar ≤ 2 ^ n + 1 ∧ ModelsProperty (R.net (θ (nBar - 1))) R.property ∧
      IsRepairLocalMin R (θ (nBar - 1)) :=
  elem_monot_hyperrect_terminating_run hrect hlu hf hterm fun k hk =>
    (hpref k hk).mem_extremePoints_of_elem_monot hrect hlu (hcont (θ k)) (hmon (θ k))

/-- Any global terminating CGR run on a hyper-rectangle choosing extreme-point counterexamples
terminates in at most `2 ^ n + 1` steps, satisfies `R.property`, and returns a global minimiser
of `R`. -/
theorem elem_monot_hyperrect_global_terminating_run {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    {l u : Fin n → ℝ} (hrect : R.property.inputSet = hyperRectangle l u)
    (hlu : ∀ i, l i ≤ u i) (hf : IsSatisfactionFunction R.property R.fSat)
    (hterm : IsCgrGlobalTerminatingRun R θ x nBar)
    (hvert : ∀ k < nBar, x k ∈ Set.extremePoints ℝ R.property.inputSet) :
    nBar ≤ 2 ^ n + 1 ∧ ModelsProperty (R.net (θ (nBar - 1))) R.property ∧
      IsRepairGlobalMin R (θ (nBar - 1)) := by
  have hloc := elem_monot_hyperrect_terminating_run hrect hlu hf hterm.isCgrTerminatingRun hvert
  exact ⟨hloc.1, hloc.2.1, cgr_terminating_run_global_optimal hterm⟩

/-- Any vertex-preferring global terminating CGR run on a hyper-rectangle with continuous,
element-wise monotone constraints terminates in at most `2 ^ n + 1` steps, satisfies `R.property`,
and returns a global minimiser of `R`. -/
theorem elem_monot_hyperrect_global_terminating_run_of_prefersVertex {Θ : Type*}
    [TopologicalSpace Θ] {n m : ℕ} {R : RepairProblem Θ n m} {θ : ℕ → Θ} {x : ℕ → (Fin n → ℝ)}
    {nBar : ℕ} {l u : Fin n → ℝ} (hrect : R.property.inputSet = hyperRectangle l u)
    (hlu : ∀ i, l i ≤ u i)
    (hcont : ∀ θ', ContinuousOn (fun z => R.fSat (R.net θ' z)) (hyperRectangle l u))
    (hmon : ∀ θ', IsElementwiseMonotoneOn (hyperRectangle l u) (fun z => R.fSat (R.net θ' z)))
    (hf : IsSatisfactionFunction R.property R.fSat)
    (hterm : IsCgrGlobalTerminatingRun R θ x nBar)
    (hpref : ∀ k < nBar, PrefersVertexGlobalMinV R (θ k) (x k)) :
    nBar ≤ 2 ^ n + 1 ∧ ModelsProperty (R.net (θ (nBar - 1))) R.property ∧
      IsRepairGlobalMin R (θ (nBar - 1)) :=
  elem_monot_hyperrect_global_terminating_run hrect hlu hf hterm fun k hk =>
    (hpref k hk).mem_extremePoints_of_elem_monot hrect hlu (hcont (θ k)) (hmon (θ k))

/-- Under feasibility of `R` and solvability of each counterexample-removal subproblem `CR_k`,
there exists a vertex-preferring terminating CGR run on a hyper-rectangle with continuous,
element-wise monotone constraints, terminating in at most `2 ^ n + 1` steps with a feasible
local minimiser. -/
theorem elem_monot_hyperrect_exists_terminating_run {Θ : Type*} [TopologicalSpace Θ] {n m : ℕ}
    {R : RepairProblem Θ n m} {l u : Fin n → ℝ}
    (hrect : R.property.inputSet = hyperRectangle l u) (hlu : ∀ i, l i ≤ u i)
    (hf : IsSatisfactionFunction R.property R.fSat)
    (hcont : ∀ θ', ContinuousOn (fun z => R.fSat (R.net θ' z)) (hyperRectangle l u))
    (hmon : ∀ θ', IsElementwiseMonotoneOn (hyperRectangle l u) (fun z => R.fSat (R.net θ' z)))
    (hfeas : (repairFeasibleSet R).Nonempty)
    (hmin_cr : ∀ (k : ℕ) (xs : Fin k → (Fin n → ℝ)),
      (∀ i, xs i ∈ R.property.inputSet) → (crFeasibleSet R xs).Nonempty →
      ∃ θ₀, IsLocalMinCR R xs θ₀) :
    ∃ nBar ≤ 2 ^ n + 1, ∃ θ x, IsCgrTerminatingRun R θ x nBar ∧
      (∀ k < nBar, PrefersVertexGlobalMinV R (θ k) (x k)) ∧
      ModelsProperty (R.net (θ (nBar - 1))) R.property ∧
      IsRepairLocalMin R (θ (nBar - 1)) := by
  classical
  let pickθ : ∀ (k : ℕ) (xs : Fin k → (Fin n → ℝ)),
      (∀ i, xs i ∈ R.property.inputSet) → Θ := fun k xs hxs =>
    (hmin_cr k xs hxs (hfeas.mono (repairFeasibleSet_subset_crFeasibleSet R hxs))).choose
  have hpickθ : ∀ (k : ℕ) (xs : Fin k → (Fin n → ℝ)) (hxs : ∀ i, xs i ∈ R.property.inputSet),
      IsLocalMinCR R xs (pickθ k xs hxs) := fun k xs hxs =>
    (hmin_cr k xs hxs (hfeas.mono (repairFeasibleSet_subset_crFeasibleSet R hxs))).choose_spec
  let seq : ℕ → {p : Θ × (Fin n → ℝ) //
      p.2 ∈ Set.extremePoints ℝ R.property.inputSet ∧
      IsGlobalMinV (R.net p.1) R.property R.fSat p.2} :=
    WellFounded.fix Nat.lt_wfRel.wf fun k prev =>
      let θk := pickθ k (fun i => (prev i.1 i.2).1.2) (fun i => (prev i.1 i.2).2.1.1)
      have hv := exists_vertex_isGlobalMinV_of_elem_monot hrect hlu (hcont θk) (hmon θk)
      ⟨(θk, hv.choose), hv.choose_spec⟩
  let θ : ℕ → Θ := fun k => (seq k).1.1
  let x : ℕ → (Fin n → ℝ) := fun k => (seq k).1.2
  have hcr : ∀ k, IsLocalMinCR R (fun i : Fin k => x i.1) (θ k) := fun k => by
    have heq : θ k = pickθ k (fun i => x i.1) (fun i => (seq i.1).2.1.1) := by
      simp only [θ, x, seq]
      rw [WellFounded.fix_eq]
    rw [heq]
    exact hpickθ k (fun i => x i.1) (fun i => (seq i.1).2.1.1)
  have hpref : ∀ k, PrefersVertexGlobalMinV R (θ k) (x k) := fun k _ => (seq k).2.1
  have hex : ∃ k, 0 ≤ R.fSat (R.net (θ k) (x k)) := by
    by_contra hnot
    push Not at hnot
    exact elem_monot_hyperrect_no_infinite_run_of_prefersVertex hrect hlu hcont hmon
      ⟨θ, x, fun k => ⟨hcr k, (seq k).2.2, hnot k⟩, hpref⟩
  let kStar := Nat.find hex
  have hterm : IsCgrTerminatingRun R θ x (kStar + 1) :=
    isCgrTerminatingRun_iff.2 ⟨Nat.succ_pos _, fun k _ => ⟨hcr k, (seq k).2.2⟩,
      fun k hk => lt_of_not_ge (Nat.find_min hex (by omega)), Nat.find_spec hex⟩
  obtain ⟨hle, hmod, hloc⟩ :=
    elem_monot_hyperrect_terminating_run_of_prefersVertex hrect hlu hcont hmon hf hterm
      fun k _ => hpref k
  exact ⟨kStar + 1, hle, θ, x, hterm, fun k _ => hpref k, hmod, hloc⟩

/-! ### Specializations: Single ReLU Neuron, Single Sigmoid Neuron, and Linear Classifier -/

/-- The repair problem for a single ReLU neuron (`singleReluNeuronSpec n`) with property `φ`,
satisfaction function `fSat`, and objective `J`. -/
@[expose] def singleReluRepairProblem (n : ℕ) (φ : Property n 1) (fSat : (Fin 1 → ℝ) → ℝ)
    (J : (singleReluNeuronSpec n).Parameters → ℝ) :
    RepairProblem (singleReluNeuronSpec n).Parameters n 1 where
  net := fcnnRealize (m := 1) (singleReluNeuronSpec n) rfl rfl
  property := φ
  fSat := fSat
  objective := J

@[simp]
theorem singleReluRepairProblem_net (n : ℕ) (φ : Property n 1) (fSat : (Fin 1 → ℝ) → ℝ)
    (J : (singleReluNeuronSpec n).Parameters → ℝ) :
    (singleReluRepairProblem n φ fSat J).net =
      fcnnRealize (m := 1) (singleReluNeuronSpec n) rfl rfl := by rfl

@[simp]
theorem singleReluRepairProblem_property (n : ℕ) (φ : Property n 1) (fSat : (Fin 1 → ℝ) → ℝ)
    (J : (singleReluNeuronSpec n).Parameters → ℝ) :
    (singleReluRepairProblem n φ fSat J).property = φ := by rfl

@[simp]
theorem singleReluRepairProblem_fSat (n : ℕ) (φ : Property n 1) (fSat : (Fin 1 → ℝ) → ℝ)
    (J : (singleReluNeuronSpec n).Parameters → ℝ) :
    (singleReluRepairProblem n φ fSat J).fSat = fSat := by rfl

@[simp]
theorem singleReluRepairProblem_objective (n : ℕ) (φ : Property n 1) (fSat : (Fin 1 → ℝ) → ℝ)
    (J : (singleReluNeuronSpec n).Parameters → ℝ) :
    (singleReluRepairProblem n φ fSat J).objective = J := by rfl

/-- For a single ReLU neuron with an affine satisfaction function on a non-empty hyper-rectangle,
every verification subproblem `V` admits a global minimiser at an extreme point of `φ.inputSet`. -/
theorem singleReluRepairProblem_exists_vertex_min_V {n : ℕ} {φ : Property n 1}
    {fSat : (Fin 1 → ℝ) → ℝ} {J : (singleReluNeuronSpec n).Parameters → ℝ}
    {l u : Fin n → ℝ} (hrect : φ.inputSet = hyperRectangle l u) (hlu : ∀ i, l i ≤ u i)
    (haff : IsAffineReal fSat) (θ : (singleReluNeuronSpec n).Parameters) :
    ∃ v ∈ Set.extremePoints ℝ φ.inputSet,
      IsGlobalMinV ((singleReluRepairProblem n φ fSat J).net θ) φ fSat v :=
  exists_vertex_isGlobalMinV_of_elem_monot hrect hlu
    (continuous_fSat_fcnnRealize_singleReluNeuronSpec θ haff).continuousOn
    (isElementwiseMonotoneOn_fSat_fcnnRealize_singleReluNeuronSpec θ (hyperRectangle l u) haff)

/-- Counterexample-guided repair of a single ReLU neuron for a linear property on a
hyper-rectangle admits no infinite vertex-preferring execution. -/
theorem singleReluRepairProblem_no_infinite_run {n : ℕ} {φ : Property n 1}
    {fSat : (Fin 1 → ℝ) → ℝ} {J : (singleReluNeuronSpec n).Parameters → ℝ}
    {l u : Fin n → ℝ} (hrect : φ.inputSet = hyperRectangle l u) (hlu : ∀ i, l i ≤ u i)
    (haff : IsAffineReal fSat) :
    ¬ ∃ θ x, IsCgrInfiniteRun (singleReluRepairProblem n φ fSat J) θ x ∧
      ∀ k, PrefersVertexGlobalMinV (singleReluRepairProblem n φ fSat J) (θ k) (x k) :=
  elem_monot_hyperrect_no_infinite_run_of_prefersVertex hrect hlu
    (fun θ => (continuous_fSat_fcnnRealize_singleReluNeuronSpec θ haff).continuousOn)
    (fun θ => isElementwiseMonotoneOn_fSat_fcnnRealize_singleReluNeuronSpec θ
      (hyperRectangle l u) haff)

/-- Counterexample-guided repair of a single ReLU neuron for a linear property on a
hyper-rectangle terminates in at most `2 ^ n + 1` steps with a feasible local minimiser. -/
theorem singleReluRepairProblem_terminating_run {n : ℕ} {φ : Property n 1}
    {fSat : (Fin 1 → ℝ) → ℝ} {J : (singleReluNeuronSpec n).Parameters → ℝ}
    {θ : ℕ → (singleReluNeuronSpec n).Parameters} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    {l u : Fin n → ℝ} (hrect : φ.inputSet = hyperRectangle l u) (hlu : ∀ i, l i ≤ u i)
    (hlin : IsLinearProperty φ fSat)
    (hterm : IsCgrTerminatingRun (singleReluRepairProblem n φ fSat J) θ x nBar)
    (hpref : ∀ k < nBar,
      PrefersVertexGlobalMinV (singleReluRepairProblem n φ fSat J) (θ k) (x k)) :
    nBar ≤ 2 ^ n + 1 ∧
      ModelsProperty ((singleReluRepairProblem n φ fSat J).net (θ (nBar - 1))) φ ∧
      IsRepairLocalMin (singleReluRepairProblem n φ fSat J) (θ (nBar - 1)) := by
  obtain ⟨hf, _, haff⟩ := isLinearProperty_iff.1 hlin
  exact elem_monot_hyperrect_terminating_run_of_prefersVertex hrect hlu
    (fun θ' => (continuous_fSat_fcnnRealize_singleReluNeuronSpec θ' haff).continuousOn)
    (fun θ' => isElementwiseMonotoneOn_fSat_fcnnRealize_singleReluNeuronSpec θ'
      (hyperRectangle l u) haff)
    hf hterm hpref

/-- The repair problem for a single sigmoid neuron (`singleSigmoidNeuronSpec n`) with property `φ`,
satisfaction function `fSat`, and objective `J`. -/
@[expose] noncomputable def singleSigmoidRepairProblem (n : ℕ) (φ : Property n 1)
    (fSat : (Fin 1 → ℝ) → ℝ) (J : (singleSigmoidNeuronSpec n).Parameters → ℝ) :
    RepairProblem (singleSigmoidNeuronSpec n).Parameters n 1 where
  net := fcnnRealize (singleSigmoidNeuronSpec n) rfl rfl
  property := φ
  fSat := fSat
  objective := J

/-- For a single sigmoid neuron with an affine satisfaction function on a non-empty
hyper-rectangle, every verification subproblem `V` admits a global minimiser at an extreme point
of `φ.inputSet`. -/
theorem singleSigmoidRepairProblem_exists_vertex_min_V {n : ℕ} {φ : Property n 1}
    {fSat : (Fin 1 → ℝ) → ℝ} {J : (singleSigmoidNeuronSpec n).Parameters → ℝ}
    {l u : Fin n → ℝ} (hrect : φ.inputSet = hyperRectangle l u) (hlu : ∀ i, l i ≤ u i)
    (haff : IsAffineReal fSat) (θ : (singleSigmoidNeuronSpec n).Parameters) :
    ∃ v ∈ Set.extremePoints ℝ φ.inputSet,
      IsGlobalMinV ((singleSigmoidRepairProblem n φ fSat J).net θ) φ fSat v :=
  exists_vertex_isGlobalMinV_of_elem_monot hrect hlu
    (continuous_fSat_fcnnRealize_singleSigmoidNeuronSpec θ haff).continuousOn
    (isElementwiseMonotoneOn_fSat_fcnnRealize_singleSigmoidNeuronSpec θ (hyperRectangle l u) haff)

/-- Counterexample-guided repair of a single sigmoid neuron for a linear property on a
hyper-rectangle admits no infinite vertex-preferring execution. -/
theorem singleSigmoidRepairProblem_no_infinite_run {n : ℕ} {φ : Property n 1}
    {fSat : (Fin 1 → ℝ) → ℝ} {J : (singleSigmoidNeuronSpec n).Parameters → ℝ}
    {l u : Fin n → ℝ} (hrect : φ.inputSet = hyperRectangle l u) (hlu : ∀ i, l i ≤ u i)
    (haff : IsAffineReal fSat) :
    ¬ ∃ θ x, IsCgrInfiniteRun (singleSigmoidRepairProblem n φ fSat J) θ x ∧
      ∀ k, PrefersVertexGlobalMinV (singleSigmoidRepairProblem n φ fSat J) (θ k) (x k) :=
  elem_monot_hyperrect_no_infinite_run_of_prefersVertex hrect hlu
    (fun θ => (continuous_fSat_fcnnRealize_singleSigmoidNeuronSpec θ haff).continuousOn)
    (fun θ => isElementwiseMonotoneOn_fSat_fcnnRealize_singleSigmoidNeuronSpec θ
      (hyperRectangle l u) haff)

/-- Counterexample-guided repair of a single sigmoid neuron for a linear property on a
hyper-rectangle terminates in at most `2 ^ n + 1` steps with a feasible local minimiser. -/
theorem singleSigmoidRepairProblem_terminating_run {n : ℕ} {φ : Property n 1}
    {fSat : (Fin 1 → ℝ) → ℝ} {J : (singleSigmoidNeuronSpec n).Parameters → ℝ}
    {θ : ℕ → (singleSigmoidNeuronSpec n).Parameters} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    {l u : Fin n → ℝ} (hrect : φ.inputSet = hyperRectangle l u) (hlu : ∀ i, l i ≤ u i)
    (hlin : IsLinearProperty φ fSat)
    (hterm : IsCgrTerminatingRun (singleSigmoidRepairProblem n φ fSat J) θ x nBar)
    (hpref : ∀ k < nBar,
      PrefersVertexGlobalMinV (singleSigmoidRepairProblem n φ fSat J) (θ k) (x k)) :
    nBar ≤ 2 ^ n + 1 ∧
      ModelsProperty ((singleSigmoidRepairProblem n φ fSat J).net (θ (nBar - 1))) φ ∧
      IsRepairLocalMin (singleSigmoidRepairProblem n φ fSat J) (θ (nBar - 1)) := by
  obtain ⟨hf, _, haff⟩ := isLinearProperty_iff.1 hlin
  exact elem_monot_hyperrect_terminating_run_of_prefersVertex hrect hlu
    (fun θ' => (continuous_fSat_fcnnRealize_singleSigmoidNeuronSpec θ' haff).continuousOn)
    (fun θ' => isElementwiseMonotoneOn_fSat_fcnnRealize_singleSigmoidNeuronSpec θ'
      (hyperRectangle l u) haff)
    hf hterm hpref

/-- The repair problem for a depth-1 linear classifier `A : TauCeti.Neuromanifold.MLPSpec ℝ 1`
with input width `n` and output width `1`, property `φ`, satisfaction function `fSat`, and
objective `J`. -/
@[expose] def linearClassifierRepairProblem {n : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ 1)
    (hn : A.width 0 = n) (hm : A.width (Fin.last 1) = 1)
    (φ : Property n 1) (fSat : (Fin 1 → ℝ) → ℝ)
    (J : A.Parameters → ℝ) : RepairProblem A.Parameters n 1 where
  net := fcnnRealize A hn hm
  property := φ
  fSat := fSat
  objective := J

/-- For a depth-1 linear classifier with an affine satisfaction function on a non-empty
hyper-rectangle, every verification subproblem `V` admits a global minimiser at an extreme point
of `φ.inputSet`. -/
theorem linearClassifierRepairProblem_exists_vertex_min_V {n : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ 1) (hn : A.width 0 = n)
    (hm : A.width (Fin.last 1) = 1) {φ : Property n 1} {fSat : (Fin 1 → ℝ) → ℝ}
    {J : A.Parameters → ℝ} {l u : Fin n → ℝ}
    (hrect : φ.inputSet = hyperRectangle l u) (hlu : ∀ i, l i ≤ u i)
    (haff : IsAffineReal fSat) (θ : A.Parameters) :
    ∃ v ∈ Set.extremePoints ℝ φ.inputSet,
      IsGlobalMinV ((linearClassifierRepairProblem A hn hm φ fSat J).net θ) φ fSat v :=
  exists_vertex_isGlobalMinV_of_elem_monot hrect hlu
    (continuous_fSat_fcnnRealize_depth_one A hn hm θ haff).continuousOn
    (isElementwiseMonotoneOn_fSat_fcnnRealize_depth_one A hn hm θ (hyperRectangle l u) haff)

/-- Counterexample-guided repair of a depth-1 linear classifier for a linear property on a
hyper-rectangle admits no infinite vertex-preferring execution. -/
theorem linearClassifierRepairProblem_no_infinite_run {n : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ 1) (hn : A.width 0 = n)
    (hm : A.width (Fin.last 1) = 1) {φ : Property n 1} {fSat : (Fin 1 → ℝ) → ℝ}
    {J : A.Parameters → ℝ} {l u : Fin n → ℝ}
    (hrect : φ.inputSet = hyperRectangle l u) (hlu : ∀ i, l i ≤ u i)
    (haff : IsAffineReal fSat) :
    ¬ ∃ θ x, IsCgrInfiniteRun (linearClassifierRepairProblem A hn hm φ fSat J) θ x ∧
      ∀ k, PrefersVertexGlobalMinV (linearClassifierRepairProblem A hn hm φ fSat J) (θ k) (x k) :=
  elem_monot_hyperrect_no_infinite_run_of_prefersVertex hrect hlu
    (fun θ => (continuous_fSat_fcnnRealize_depth_one A hn hm θ haff).continuousOn)
    (fun θ => isElementwiseMonotoneOn_fSat_fcnnRealize_depth_one A hn hm θ
      (hyperRectangle l u) haff)

/-- Counterexample-guided repair of a depth-1 linear classifier for a linear property on a
hyper-rectangle terminates in at most `2 ^ n + 1` steps with a feasible local minimiser. -/
theorem linearClassifierRepairProblem_terminating_run {n : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ 1) (hn : A.width 0 = n)
    (hm : A.width (Fin.last 1) = 1) {φ : Property n 1} {fSat : (Fin 1 → ℝ) → ℝ}
    {J : A.Parameters → ℝ} {θ : ℕ → A.Parameters} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    {l u : Fin n → ℝ} (hrect : φ.inputSet = hyperRectangle l u) (hlu : ∀ i, l i ≤ u i)
    (hlin : IsLinearProperty φ fSat)
    (hterm : IsCgrTerminatingRun (linearClassifierRepairProblem A hn hm φ fSat J) θ x nBar)
    (hpref : ∀ k < nBar,
      PrefersVertexGlobalMinV (linearClassifierRepairProblem A hn hm φ fSat J) (θ k) (x k)) :
    nBar ≤ 2 ^ n + 1 ∧
      ModelsProperty ((linearClassifierRepairProblem A hn hm φ fSat J).net (θ (nBar - 1))) φ ∧
      IsRepairLocalMin (linearClassifierRepairProblem A hn hm φ fSat J) (θ (nBar - 1)) := by
  obtain ⟨hf, _, haff⟩ := isLinearProperty_iff.1 hlin
  exact elem_monot_hyperrect_terminating_run_of_prefersVertex hrect hlu
    (fun θ' => (continuous_fSat_fcnnRealize_depth_one A hn hm θ' haff).continuousOn)
    (fun θ' => isElementwiseMonotoneOn_fSat_fcnnRealize_depth_one A hn hm θ'
      (hyperRectangle l u) haff)
    hf hterm hpref

/-- Global counterexample-guided repair of a single ReLU neuron for a linear property on a
hyper-rectangle terminates in at most `2 ^ n + 1` steps with a feasible global minimiser. -/
theorem singleReluRepairProblem_global_terminating_run {n : ℕ} {φ : Property n 1}
    {fSat : (Fin 1 → ℝ) → ℝ} {J : (singleReluNeuronSpec n).Parameters → ℝ}
    {θ : ℕ → (singleReluNeuronSpec n).Parameters} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    {l u : Fin n → ℝ} (hrect : φ.inputSet = hyperRectangle l u) (hlu : ∀ i, l i ≤ u i)
    (hlin : IsLinearProperty φ fSat)
    (hterm : IsCgrGlobalTerminatingRun (singleReluRepairProblem n φ fSat J) θ x nBar)
    (hpref : ∀ k < nBar,
      PrefersVertexGlobalMinV (singleReluRepairProblem n φ fSat J) (θ k) (x k)) :
    nBar ≤ 2 ^ n + 1 ∧
      ModelsProperty ((singleReluRepairProblem n φ fSat J).net (θ (nBar - 1))) φ ∧
      IsRepairGlobalMin (singleReluRepairProblem n φ fSat J) (θ (nBar - 1)) := by
  obtain ⟨hf, _, haff⟩ := isLinearProperty_iff.1 hlin
  exact elem_monot_hyperrect_global_terminating_run_of_prefersVertex hrect hlu
    (fun θ' => (continuous_fSat_fcnnRealize_singleReluNeuronSpec θ' haff).continuousOn)
    (fun θ' => isElementwiseMonotoneOn_fSat_fcnnRealize_singleReluNeuronSpec θ'
      (hyperRectangle l u) haff)
    hf hterm hpref

/-- Global counterexample-guided repair of a single sigmoid neuron for a linear property on a
hyper-rectangle terminates in at most `2 ^ n + 1` steps with a feasible global minimiser. -/
theorem singleSigmoidRepairProblem_global_terminating_run {n : ℕ} {φ : Property n 1}
    {fSat : (Fin 1 → ℝ) → ℝ} {J : (singleSigmoidNeuronSpec n).Parameters → ℝ}
    {θ : ℕ → (singleSigmoidNeuronSpec n).Parameters} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    {l u : Fin n → ℝ} (hrect : φ.inputSet = hyperRectangle l u) (hlu : ∀ i, l i ≤ u i)
    (hlin : IsLinearProperty φ fSat)
    (hterm : IsCgrGlobalTerminatingRun (singleSigmoidRepairProblem n φ fSat J) θ x nBar)
    (hpref : ∀ k < nBar,
      PrefersVertexGlobalMinV (singleSigmoidRepairProblem n φ fSat J) (θ k) (x k)) :
    nBar ≤ 2 ^ n + 1 ∧
      ModelsProperty ((singleSigmoidRepairProblem n φ fSat J).net (θ (nBar - 1))) φ ∧
      IsRepairGlobalMin (singleSigmoidRepairProblem n φ fSat J) (θ (nBar - 1)) := by
  obtain ⟨hf, _, haff⟩ := isLinearProperty_iff.1 hlin
  exact elem_monot_hyperrect_global_terminating_run_of_prefersVertex hrect hlu
    (fun θ' => (continuous_fSat_fcnnRealize_singleSigmoidNeuronSpec θ' haff).continuousOn)
    (fun θ' => isElementwiseMonotoneOn_fSat_fcnnRealize_singleSigmoidNeuronSpec θ'
      (hyperRectangle l u) haff)
    hf hterm hpref

/-- Global counterexample-guided repair of a depth-1 linear classifier for a linear property on a
hyper-rectangle terminates in at most `2 ^ n + 1` steps with a feasible global minimiser. -/
theorem linearClassifierRepairProblem_global_terminating_run {n : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ 1) (hn : A.width 0 = n)
    (hm : A.width (Fin.last 1) = 1) {φ : Property n 1} {fSat : (Fin 1 → ℝ) → ℝ}
    {J : A.Parameters → ℝ} {θ : ℕ → A.Parameters} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ}
    {l u : Fin n → ℝ} (hrect : φ.inputSet = hyperRectangle l u) (hlu : ∀ i, l i ≤ u i)
    (hlin : IsLinearProperty φ fSat)
    (hterm : IsCgrGlobalTerminatingRun (linearClassifierRepairProblem A hn hm φ fSat J) θ x nBar)
    (hpref : ∀ k < nBar,
      PrefersVertexGlobalMinV (linearClassifierRepairProblem A hn hm φ fSat J) (θ k) (x k)) :
    nBar ≤ 2 ^ n + 1 ∧
      ModelsProperty ((linearClassifierRepairProblem A hn hm φ fSat J).net (θ (nBar - 1))) φ ∧
      IsRepairGlobalMin (linearClassifierRepairProblem A hn hm φ fSat J) (θ (nBar - 1)) := by
  obtain ⟨hf, _, haff⟩ := isLinearProperty_iff.1 hlin
  exact elem_monot_hyperrect_global_terminating_run_of_prefersVertex hrect hlu
    (fun θ' => (continuous_fSat_fcnnRealize_depth_one A hn hm θ' haff).continuousOn)
    (fun θ' => isElementwiseMonotoneOn_fSat_fcnnRealize_depth_one A hn hm θ'
      (hyperRectangle l u) haff)
    hf hterm hpref

/-- Direct single ReLU neuron repair problem with parameters `(w, b) ∈ ℝ^n × ℝ` and network
`x ↦ (fun _ => reluNeuron w b x)`. -/
@[expose] def directSingleReluRepairProblem (n : ℕ) (φ : Property n 1) (fSat : (Fin 1 → ℝ) → ℝ)
    (J : ((Fin n → ℝ) × ℝ) → ℝ) : RepairProblem ((Fin n → ℝ) × ℝ) n 1 where
  net := fun p x _ => reluNeuron p.1 p.2 x
  property := φ
  fSat := fSat
  objective := J

/-- Counterexample-guided repair of a direct single ReLU neuron for a linear property on a
hyper-rectangle admits no infinite vertex-preferring execution. -/
theorem directSingleReluRepairProblem_no_infinite_run {n : ℕ} {φ : Property n 1}
    {fSat : (Fin 1 → ℝ) → ℝ} {J : ((Fin n → ℝ) × ℝ) → ℝ} {l u : Fin n → ℝ}
    (hrect : φ.inputSet = hyperRectangle l u) (hlu : ∀ i, l i ≤ u i)
    (haff : IsAffineReal fSat) :
    ¬ ∃ θ x, IsCgrInfiniteRun (directSingleReluRepairProblem n φ fSat J) θ x ∧
      ∀ k, PrefersVertexGlobalMinV (directSingleReluRepairProblem n φ fSat J) (θ k) (x k) :=
  elem_monot_hyperrect_no_infinite_run_of_prefersVertex hrect hlu
    (fun p => (haff.continuous_fin.comp
      (continuous_pi fun _ => continuous_reluNeuron p.1 p.2)).continuousOn)
    (fun p => (isElementwiseMonotoneOn_reluNeuron (hyperRectangle l u) p.1 p.2)
      |>.comp_isAffineReal_unit (net := fun z _ => reluNeuron p.1 p.2 z) haff)

/-- Counterexample-guided repair of a direct single ReLU neuron for a linear property on a
hyper-rectangle terminates in at most `2 ^ n + 1` steps with a feasible local minimiser. -/
theorem directSingleReluRepairProblem_terminating_run {n : ℕ} {φ : Property n 1}
    {fSat : (Fin 1 → ℝ) → ℝ} {J : ((Fin n → ℝ) × ℝ) → ℝ}
    {θ : ℕ → ((Fin n → ℝ) × ℝ)} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ} {l u : Fin n → ℝ}
    (hrect : φ.inputSet = hyperRectangle l u) (hlu : ∀ i, l i ≤ u i)
    (hlin : IsLinearProperty φ fSat)
    (hterm : IsCgrTerminatingRun (directSingleReluRepairProblem n φ fSat J) θ x nBar)
    (hpref : ∀ k < nBar,
      PrefersVertexGlobalMinV (directSingleReluRepairProblem n φ fSat J) (θ k) (x k)) :
    nBar ≤ 2 ^ n + 1 ∧
      ModelsProperty ((directSingleReluRepairProblem n φ fSat J).net (θ (nBar - 1))) φ ∧
      IsRepairLocalMin (directSingleReluRepairProblem n φ fSat J) (θ (nBar - 1)) := by
  obtain ⟨hf, _, haff⟩ := isLinearProperty_iff.1 hlin
  exact elem_monot_hyperrect_terminating_run_of_prefersVertex hrect hlu
    (fun p => (haff.continuous_fin.comp
      (continuous_pi fun _ => continuous_reluNeuron p.1 p.2)).continuousOn)
    (fun p => (isElementwiseMonotoneOn_reluNeuron (hyperRectangle l u) p.1 p.2)
      |>.comp_isAffineReal_unit (net := fun z _ => reluNeuron p.1 p.2 z) haff)
    hf hterm hpref

/-- Direct single sigmoid neuron repair problem with parameters `(w, b) ∈ ℝ^n × ℝ` and network
`x ↦ (fun _ => sigmoidNeuron w b x)`. -/
@[expose] noncomputable def directSingleSigmoidRepairProblem (n : ℕ) (φ : Property n 1)
    (fSat : (Fin 1 → ℝ) → ℝ) (J : ((Fin n → ℝ) × ℝ) → ℝ) :
    RepairProblem ((Fin n → ℝ) × ℝ) n 1 where
  net := fun p x _ => sigmoidNeuron p.1 p.2 x
  property := φ
  fSat := fSat
  objective := J

/-- Counterexample-guided repair of a direct single sigmoid neuron for a linear property on a
hyper-rectangle admits no infinite vertex-preferring execution. -/
theorem directSingleSigmoidRepairProblem_no_infinite_run {n : ℕ} {φ : Property n 1}
    {fSat : (Fin 1 → ℝ) → ℝ} {J : ((Fin n → ℝ) × ℝ) → ℝ} {l u : Fin n → ℝ}
    (hrect : φ.inputSet = hyperRectangle l u) (hlu : ∀ i, l i ≤ u i)
    (haff : IsAffineReal fSat) :
    ¬ ∃ θ x, IsCgrInfiniteRun (directSingleSigmoidRepairProblem n φ fSat J) θ x ∧
      ∀ k, PrefersVertexGlobalMinV (directSingleSigmoidRepairProblem n φ fSat J) (θ k) (x k) :=
  elem_monot_hyperrect_no_infinite_run_of_prefersVertex hrect hlu
    (fun p => (haff.continuous_fin.comp
      (continuous_pi fun _ => continuous_sigmoidNeuron p.1 p.2)).continuousOn)
    (fun p => (isElementwiseMonotoneOn_sigmoidNeuron (hyperRectangle l u) p.1 p.2)
      |>.comp_isAffineReal_unit (net := fun z _ => sigmoidNeuron p.1 p.2 z) haff)

/-- Counterexample-guided repair of a direct single sigmoid neuron for a linear property on a
hyper-rectangle terminates in at most `2 ^ n + 1` steps with a feasible local minimiser. -/
theorem directSingleSigmoidRepairProblem_terminating_run {n : ℕ} {φ : Property n 1}
    {fSat : (Fin 1 → ℝ) → ℝ} {J : ((Fin n → ℝ) × ℝ) → ℝ}
    {θ : ℕ → ((Fin n → ℝ) × ℝ)} {x : ℕ → (Fin n → ℝ)} {nBar : ℕ} {l u : Fin n → ℝ}
    (hrect : φ.inputSet = hyperRectangle l u) (hlu : ∀ i, l i ≤ u i)
    (hlin : IsLinearProperty φ fSat)
    (hterm : IsCgrTerminatingRun (directSingleSigmoidRepairProblem n φ fSat J) θ x nBar)
    (hpref : ∀ k < nBar,
      PrefersVertexGlobalMinV (directSingleSigmoidRepairProblem n φ fSat J) (θ k) (x k)) :
    nBar ≤ 2 ^ n + 1 ∧
      ModelsProperty ((directSingleSigmoidRepairProblem n φ fSat J).net (θ (nBar - 1))) φ ∧
      IsRepairLocalMin (directSingleSigmoidRepairProblem n φ fSat J) (θ (nBar - 1)) := by
  obtain ⟨hf, _, haff⟩ := isLinearProperty_iff.1 hlin
  exact elem_monot_hyperrect_terminating_run_of_prefersVertex hrect hlu
    (fun p => (haff.continuous_fin.comp
      (continuous_pi fun _ => continuous_sigmoidNeuron p.1 p.2)).continuousOn)
    (fun p => (isElementwiseMonotoneOn_sigmoidNeuron (hyperRectangle l u) p.1 p.2)
      |>.comp_isAffineReal_unit (net := fun z _ => sigmoidNeuron p.1 p.2 z) haff)
    hf hterm hpref

/-! ### Non-Degenerate Two-Dimensional Benchmark Instantiation -/

/-- Lower corner `(-1, -1)` of the two-dimensional benchmark hyper-rectangle. -/
@[expose] def benchmarkBoxLower : Fin 2 → ℝ := ![-1, -1]

/-- Upper corner `(1, 1)` of the two-dimensional benchmark hyper-rectangle. -/
@[expose] def benchmarkBoxUpper : Fin 2 → ℝ := ![1, 1]

/-- Strict coordinate ordering `-1 < 1` on the two-dimensional benchmark hyper-rectangle. -/
theorem benchmarkBox_lt : ∀ i : Fin 2, benchmarkBoxLower i < benchmarkBoxUpper i := by
  intro i
  fin_cases i <;> norm_num [benchmarkBoxLower, benchmarkBoxUpper]

/-- Two-dimensional output-nonnegativity property on `[-1, 1]^2`. -/
@[expose] def benchmarkProperty : Property 2 1 where
  inputSet := hyperRectangle benchmarkBoxLower benchmarkBoxUpper
  outputSet := {y | 0 ≤ y 0}

private theorem benchmark_isLinearProperty :
    IsLinearProperty benchmarkProperty (fun y : Fin 1 → ℝ => y 0) := by
  refine isLinearProperty_iff.2 ⟨fun _ => Iff.rfl,
    isConvexPolyhedron_hyperRectangle benchmarkBoxLower benchmarkBoxUpper, ?_⟩
  refine isAffineReal_iff.2 ⟨LinearMap.proj (R := ℝ) (0 : Fin 1), 0, fun y => ?_⟩
  simp

/-- Non-degenerate 2D sanity check: on `[-1, 1]^2` (which has `2 ^ 2 = 4` extreme points), any
vertex-preferring CGR execution for a 2D single ReLU neuron with non-negativity output
specification terminates in at most `5` repair steps with a feasible local minimiser. -/
theorem benchmark_singleRelu_hyperrect_termination
    (J : (singleReluNeuronSpec 2).Parameters → ℝ)
    (θ : ℕ → (singleReluNeuronSpec 2).Parameters) (x : ℕ → (Fin 2 → ℝ)) (nBar : ℕ)
    (hterm : IsCgrTerminatingRun
      (singleReluRepairProblem 2 benchmarkProperty (fun y => y 0) J) θ x nBar)
    (hpref : ∀ k < nBar, PrefersVertexGlobalMinV
      (singleReluRepairProblem 2 benchmarkProperty (fun y => y 0) J) (θ k) (x k)) :
    (finite_extremePoints_hyperRectangle benchmarkBoxLower benchmarkBoxUpper
      (fun i => (benchmarkBox_lt i).le)).toFinset.card = 4 ∧
      nBar ≤ 5 ∧
      ModelsProperty
        ((singleReluRepairProblem 2 benchmarkProperty (fun y => y 0) J).net (θ (nBar - 1)))
        benchmarkProperty ∧
      IsRepairLocalMin
        (singleReluRepairProblem 2 benchmarkProperty (fun y => y 0) J) (θ (nBar - 1)) := by
  have hcard : (finite_extremePoints_hyperRectangle benchmarkBoxLower benchmarkBoxUpper
      (fun i => (benchmarkBox_lt i).le)).toFinset.card = 4 := by
    simpa using card_extremePoints_hyperRectangle_eq benchmarkBoxLower benchmarkBoxUpper
      benchmarkBox_lt
  have hrun := singleReluRepairProblem_terminating_run (n := 2) rfl
    (fun i => (benchmarkBox_lt i).le) benchmark_isLinearProperty hterm hpref
  exact ⟨hcard, by omega, hrun.2⟩

end Papers.arxiv_2301_11342
