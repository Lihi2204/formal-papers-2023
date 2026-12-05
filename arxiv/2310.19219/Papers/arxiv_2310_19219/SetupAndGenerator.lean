module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Khodabandehlou, Christian Maes,
   Karel Netočný, "On the Poisson equation for nonreversible Markov jump processes",
   arXiv:2310.19219 (v1), https://arxiv.org/abs/2310.19219, DOI:
   https://doi.org/10.1063/5.0184909. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.MatrixUniformization

import PaperLib.Probability.MarkovChain.OcinneidePerturbation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.Normed

/-!
# Finite Irreducible Markov Jump Processes, Backward Generator, and Semigroup Mixing

This module formalizes the standing setup for finite-state irreducible continuous-time Markov jump
processes (without assuming detailed balance / reversibility):

## Main declarations

1. **Support digraph and irreducible jump rates**: `supportDigraph`, `IsIrreducibleJumpRates`.
2. **Backward generator, action on observables, semigroup, and maximum principle**:
   `backwardGenerator`, `applyGenerator`, `generatorSemigroup`,
   `eq_const_of_applyGenerator_eq_zero`.
3. **Unique positive stationary distribution, stationary expectation, and exponential mixing**:
   `existsUnique_stationaryDist`, `stationaryDist`, `stationaryMean`, `IsCentered`,
   `generatorSemigroup_pos_of_pos`, `exists_exp_decay_generatorSemigroup`,
   `tendsto_generatorSemigroup_stationaryMean`.
4. **Intended-domain witnesses (including non-reversible biased cycle rates)**:
   `biasedCycleRatesFin3`, `not_detailedBalance_biasedCycleRatesFin3`, `unitCompleteRates`.

All results are proved under standard Lean axioms.

## Source correspondence

`version1.tex` (`arXiv:2310.19219v1`), Section II (`\label{mar}`,
lines 356–381):
- Induced support digraph and irreducibility (lines 357–360): `supportDigraph`,
  `IsIrreducibleJumpRates`.
- Unique positive stationary distribution and stationary expectation (lines 364–367):
  `existsUnique_stationaryDist`, `stationaryDist`, `stationaryMean`, `IsCentered`.
- Backward generator matrix elements `\eqref{Lel}` and action `\eqref{Lf}` (lines 368–375):
  `backwardGenerator`, `backwardGenerator_apply_of_ne`, `backwardGenerator_apply_diag`,
  `applyGenerator`, `applyGenerator_apply`, `backwardGenerator_mulVec`.
- Exponential semigroup `\eqref{Lsemi}` and exponentially fast convergence `\eqref{cu}`
  (lines 360–380): `generatorSemigroup`, `stationaryMean_generatorSemigroup_mulVec`,
  `generatorSemigroup_pos_of_pos`, `exists_exp_decay_generatorSemigroup`,
  `tendsto_generatorSemigroup_stationaryMean`.
-/

public section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2310_19219

/-! ### 1. Induced support digraph and irreducible jump rate systems -/

section SupportDigraph

variable {K : Type*}

/-- The loopless directed graph induced on state space `K` by positive off-diagonal transition
rates `0 < k x y` (`x ≠ y`). -/
def supportDigraph (k : K → K → ℝ) : Digraph K where
  Adj x y := x ≠ y ∧ 0 < k x y

/-- Definitional expansion of `supportDigraph`. -/
theorem supportDigraph_def (k : K → K → ℝ) :
    supportDigraph k = ⟨fun x y ↦ x ≠ y ∧ 0 < k x y⟩ := by rfl

/-- Arc membership in `supportDigraph k` holds iff the endpoints are distinct and `0 < k x y`. -/
@[simp, grind =] theorem supportDigraph_adj (k : K → K → ℝ) (x y : K) :
    (supportDigraph k).Adj x y ↔ x ≠ y ∧ 0 < k x y := by rfl

/-- The support digraph of any transition rate kernel is loopless. -/
theorem isLoopless_supportDigraph (k : K → K → ℝ) : (supportDigraph k).IsLoopless := by
  exact fun _ h ↦ h.1 rfl

/-- Standing assumption on jump rates `k : K → K → ℝ`: entrywise nonnegativity, vanishing diagonal
`k x x = 0`, and strong connectivity of `supportDigraph k` via reflexive-transitive directed
paths. -/
def IsIrreducibleJumpRates (k : K → K → ℝ) : Prop :=
  (∀ x y : K, 0 ≤ k x y) ∧ (∀ x : K, k x x = 0) ∧
    ∀ x y : K, Relation.ReflTransGen (supportDigraph k).Adj x y

/-- Definitional expansion of `IsIrreducibleJumpRates`. -/
theorem isIrreducibleJumpRates_def (k : K → K → ℝ) :
    IsIrreducibleJumpRates k =
      ((∀ x y : K, 0 ≤ k x y) ∧ (∀ x : K, k x x = 0) ∧
        ∀ x y : K, Relation.ReflTransGen (supportDigraph k).Adj x y) := by rfl

/-- Unfolding equivalence for `IsIrreducibleJumpRates`. -/
@[simp, grind =] theorem isIrreducibleJumpRates_iff {k : K → K → ℝ} :
    IsIrreducibleJumpRates k ↔
      (∀ x y : K, 0 ≤ k x y) ∧ (∀ x : K, k x x = 0) ∧
        ∀ x y : K, Relation.ReflTransGen (supportDigraph k).Adj x y := by rfl

/-- Entrywise nonnegativity `0 ≤ k x y` of irreducible jump rates. -/
theorem IsIrreducibleJumpRates.nonneg {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (x y : K) :
    0 ≤ k x y := by exact hk.1 x y

/-- Off-diagonal nonnegativity `ProbabilityTheory.HasNonnegOffDiag k` of irreducible jump rates. -/
theorem IsIrreducibleJumpRates.hasNonnegOffDiag {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) :
    ProbabilityTheory.HasNonnegOffDiag k := by
  exact ProbabilityTheory.hasNonnegOffDiag_of_nonneg hk.nonneg

/-- Diagonal vanishing `k x x = 0` of irreducible jump rates. -/
theorem IsIrreducibleJumpRates.diag_zero {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (x : K) : k x x = 0 := by exact hk.2.1 x

/-- Strong connectivity of `supportDigraph k` for irreducible jump rates. -/
theorem IsIrreducibleJumpRates.stronglyConnected {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (x y : K) : Relation.ReflTransGen (supportDigraph k).Adj x y := by exact hk.2.2 x y

/-- When `x ≠ y`, strong connectivity produces an outgoing arc from `x` in `supportDigraph k`. -/
theorem IsIrreducibleJumpRates.exists_adj_of_ne {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    {x y : K} (hxy : x ≠ y) : ∃ z : K, (supportDigraph k).Adj x z := by
  have hpath := hk.stronglyConnected x y
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hxy
  | @head a b hab _ _ => exact ⟨b, hab⟩

end SupportDigraph

/-! ### 2. Backward generator, semigroup, and maximum principle -/

section BackwardGenerator

variable {K : Type*} [Fintype K]

/-- Conservative backward Markov generator matrix `L` associated with jump rates `k`. -/
noncomputable def backwardGenerator (k : K → K → ℝ) : Matrix K K ℝ :=
  ProbabilityTheory.jumpRateMatrix k

/-- Definitional expansion of `backwardGenerator`. -/
theorem backwardGenerator_def (k : K → K → ℝ) :
    backwardGenerator k = ProbabilityTheory.jumpRateMatrix k := by rfl

/-- Off-diagonal entries of `backwardGenerator k` equal the jump rates `k x y` (`x ≠ y`). -/
theorem backwardGenerator_apply_of_ne {k : K → K → ℝ} {x y : K} (hxy : x ≠ y) :
    backwardGenerator k x y = k x y := by
  exact ProbabilityTheory.jumpRateMatrix_of_ne k hxy

/-- Off-diagonal negated sum formula for the diagonal of `backwardGenerator k`. -/
theorem backwardGenerator_apply_diag_erase [DecidableEq K] (k : K → K → ℝ) (x : K) :
    backwardGenerator k x x = -∑ y ∈ Finset.univ.erase x, k x y := by
  exact ProbabilityTheory.jumpRateMatrix_diag k x

/-- For irreducible jump rates (`k x x = 0`), the diagonal of `backwardGenerator k` equals
`-∑ y, k x y`. -/
theorem backwardGenerator_apply_diag {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (x : K) :
    backwardGenerator k x x = -∑ y : K, k x y := by
  classical
  rw [backwardGenerator_def, ProbabilityTheory.jumpRateMatrix_diag,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ x), hk.diag_zero x, zero_add]

/-- Every row of `backwardGenerator k` sums to zero. -/
theorem sum_backwardGenerator_row (k : K → K → ℝ) (x : K) :
    ∑ y : K, backwardGenerator k x y = 0 := by
  exact ProbabilityTheory.sum_jumpRateMatrix_row k x

/-- For irreducible jump rates `k`, `backwardGenerator k` is a conservative Markov generator. -/
theorem isMarkovGenerator_backwardGenerator {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) :
    (backwardGenerator k).IsMarkovGenerator := by
  exact (Matrix.isMarkovGenerator_jumpRateMatrix_iff k).mpr hk.hasNonnegOffDiag

/-- Action `(L h)(x) = ∑ y, k x y * (h y - h x)` of the backward generator on `h : K → ℝ`. -/
noncomputable def applyGenerator (k : K → K → ℝ) (h : K → ℝ) (x : K) : ℝ :=
  ProbabilityTheory.jumpGenerator k h x

/-- Unapplied definitional expansion of `applyGenerator`. -/
theorem applyGenerator_def (k : K → K → ℝ) (h : K → ℝ) :
    applyGenerator k h = ProbabilityTheory.jumpGenerator k h := by rfl

/-- Pointwise evaluation `(L h)(x) = ∑ y, k x y * (h y - h x)`. -/
@[simp, grind =] theorem applyGenerator_apply (k : K → K → ℝ) (h : K → ℝ) (x : K) :
    applyGenerator k h x = ∑ y : K, k x y * (h y - h x) := by rfl

/-- Off-diagonal sum representation of `applyGenerator k h x` omitting `y = x`. -/
theorem applyGenerator_eq_sum_erase [DecidableEq K] (k : K → K → ℝ) (h : K → ℝ) (x : K) :
    applyGenerator k h x = ∑ y ∈ Finset.univ.erase x, k x y * (h y - h x) := by
  exact ProbabilityTheory.jumpGenerator_eq_sum_erase k h x

/-- Matrix-vector multiplication by `backwardGenerator k` equals `applyGenerator k`. -/
theorem backwardGenerator_mulVec (k : K → K → ℝ) (h : K → ℝ) :
    backwardGenerator k *ᵥ h = applyGenerator k h := by
  exact ProbabilityTheory.jumpRateMatrix_mulVec k h

/-- Pointwise matrix-vector evaluation of `backwardGenerator k *ᵥ h`. -/
@[simp, grind =] theorem backwardGenerator_mulVec_apply (k : K → K → ℝ) (h : K → ℝ) (x : K) :
    (backwardGenerator k *ᵥ h) x = applyGenerator k h x := by
  rw [backwardGenerator_mulVec]

/-- Additivity of `applyGenerator k` in the observable argument. -/
theorem applyGenerator_add (k : K → K → ℝ) (f g : K → ℝ) :
    applyGenerator k (f + g) = applyGenerator k f + applyGenerator k g := by
  exact ProbabilityTheory.jumpGenerator_add k f g

/-- Subtraction linearity of `applyGenerator k` in the observable argument. -/
theorem applyGenerator_sub (k : K → K → ℝ) (f g : K → ℝ) :
    applyGenerator k (f - g) = applyGenerator k f - applyGenerator k g := by
  exact ProbabilityTheory.jumpGenerator_sub k f g

/-- Scalar homogeneity of `applyGenerator k` in the observable argument. -/
theorem applyGenerator_smul (k : K → K → ℝ) (c : ℝ) (h : K → ℝ) :
    applyGenerator k (c • h) = c • applyGenerator k h := by
  exact ProbabilityTheory.jumpGenerator_smul k c h

/-- Negation equivariance of `applyGenerator k` in the observable argument. -/
theorem applyGenerator_neg (k : K → K → ℝ) (h : K → ℝ) :
    applyGenerator k (-h) = -applyGenerator k h := by
  exact ProbabilityTheory.jumpGenerator_neg k h

/-- `applyGenerator k` vanishes identically on constant observables. -/
@[simp] theorem applyGenerator_const (k : K → K → ℝ) (c : ℝ) :
    applyGenerator k (fun _ ↦ c) = 0 := by
  exact ProbabilityTheory.jumpGenerator_const k c

/-- `applyGenerator k` maps the zero observable to zero. -/
@[simp] theorem applyGenerator_zero (k : K → K → ℝ) :
    applyGenerator k 0 = 0 := by
  exact ProbabilityTheory.jumpGenerator_zero k

/-- Adding a constant to an observable leaves `applyGenerator k` invariant. -/
theorem applyGenerator_add_const (k : K → K → ℝ) (h : K → ℝ) (c : ℝ) :
    applyGenerator k (fun x ↦ h x + c) = applyGenerator k h := by
  exact ProbabilityTheory.jumpGenerator_add_const k h c

/-- Subtracting a constant from an observable leaves `applyGenerator k` invariant. -/
theorem applyGenerator_sub_const (k : K → K → ℝ) (h : K → ℝ) (c : ℝ) :
    applyGenerator k (fun x ↦ h x - c) = applyGenerator k h := by
  exact ProbabilityTheory.jumpGenerator_sub_const k h c

/-- Continuous-time matrix exponential semigroup `exp (t • L)` of `backwardGenerator k`. -/
noncomputable def generatorSemigroup (k : K → K → ℝ) (t : ℝ) : Matrix K K ℝ := by
  classical exact NormedSpace.exp (t • backwardGenerator k)

/-- Definitional expansion of `generatorSemigroup`. -/
theorem generatorSemigroup_def [inst : DecidableEq K] (k : K → K → ℝ) (t : ℝ) :
    generatorSemigroup k t = NormedSpace.exp (t • backwardGenerator k) := by
  have hdec : inst = Classical.decEq K :=
    funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  cases hdec
  rfl

/-- At `t = 0`, `generatorSemigroup k 0` is the identity matrix. -/
@[simp] theorem generatorSemigroup_zero [DecidableEq K] (k : K → K → ℝ) :
    generatorSemigroup k 0 = 1 := by
  open scoped Matrix.Norms.Operator in
  rw [generatorSemigroup_def, zero_smul, NormedSpace.exp_zero]

/-- Semigroup multiplication law `exp ((s + t) • L) = exp (s • L) * exp (t • L)`. -/
theorem generatorSemigroup_add (k : K → K → ℝ) (s t : ℝ) :
    generatorSemigroup k (s + t) = generatorSemigroup k s * generatorSemigroup k t := by
  classical
  simpa only [generatorSemigroup_def] using Matrix.exp_add_smul (backwardGenerator k) s t

/-- Action of `generatorSemigroup k t` on `h` coincides with `ProbabilityTheory.jumpSemigroup`. -/
theorem generatorSemigroup_mulVec_eq_jumpSemigroup (k : K → K → ℝ) (t : ℝ) (h : K → ℝ) :
    generatorSemigroup k t *ᵥ h = ProbabilityTheory.jumpSemigroup k t h := by
  classical
  rw [generatorSemigroup_def, backwardGenerator_def]
  exact Matrix.exp_smul_jumpRateMatrix_mulVec k t h

/-- Action of `generatorSemigroup k 0` leaves every observable unchanged. -/
@[simp] theorem generatorSemigroup_zero_mulVec (k : K → K → ℝ) (h : K → ℝ) :
    generatorSemigroup k 0 *ᵥ h = h := by
  rw [generatorSemigroup_mulVec_eq_jumpSemigroup, ProbabilityTheory.jumpSemigroup_zero_apply]

/-- Action form of the semigroup composition law on observables. -/
theorem generatorSemigroup_add_mulVec (k : K → K → ℝ) (s t : ℝ) (h : K → ℝ) :
    generatorSemigroup k (s + t) *ᵥ h =
      generatorSemigroup k s *ᵥ (generatorSemigroup k t *ᵥ h) := by
  simp only [generatorSemigroup_mulVec_eq_jumpSemigroup, ProbabilityTheory.jumpSemigroup_apply_add]

/-- For irreducible jump rates and `0 ≤ t`, `generatorSemigroup k t` is row-stochastic. -/
theorem isStochasticMatrix_generatorSemigroup {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    {t : ℝ} (ht : 0 ≤ t) : ProbabilityTheory.IsStochasticMatrix (generatorSemigroup k t) := by
  classical
  rw [generatorSemigroup_def]
  exact Matrix.isStochasticMatrix_exp_smul (isMarkovGenerator_backwardGenerator hk) ht

/-- `generatorSemigroup k t` preserves constant observables at every time `t : ℝ`. -/
@[simp] theorem generatorSemigroup_mulVec_const (k : K → K → ℝ) (t : ℝ) (c : ℝ) :
    generatorSemigroup k t *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  rw [generatorSemigroup_mulVec_eq_jumpSemigroup, ProbabilityTheory.jumpSemigroup_const]

/-- `backwardGenerator k` commutes with `generatorSemigroup k t`. -/
theorem backwardGenerator_mul_generatorSemigroup_comm (k : K → K → ℝ) (t : ℝ) :
    backwardGenerator k * generatorSemigroup k t =
      generatorSemigroup k t * backwardGenerator k := by
  classical
  rw [generatorSemigroup_def]
  exact (Matrix.exp_smul_mul_self (backwardGenerator k) t).symm

/-- Operator-level commutation of `applyGenerator k` and `generatorSemigroup k t`. -/
theorem applyGenerator_generatorSemigroup_mulVec_comm (k : K → K → ℝ) (t : ℝ) (h : K → ℝ) :
    applyGenerator k (generatorSemigroup k t *ᵥ h) =
      generatorSemigroup k t *ᵥ applyGenerator k h := by
  simp only [applyGenerator_def, generatorSemigroup_mulVec_eq_jumpSemigroup,
    ProbabilityTheory.jumpGenerator_jumpSemigroup_comm]

/-- Continuity of the coordinate trajectory `t ↦ (generatorSemigroup k t *ᵥ h) x`. -/
theorem continuous_generatorSemigroup_mulVec_apply (k : K → K → ℝ) (h : K → ℝ) (x : K) :
    Continuous (fun t : ℝ ↦ (generatorSemigroup k t *ᵥ h) x) := by
  simp only [generatorSemigroup_mulVec_eq_jumpSemigroup]
  exact ProbabilityTheory.continuous_jumpSemigroup_eval k h x

/-- Pointwise Kolmogorov derivative `d/dt (e^{t L} h)(x) = (L e^{t L} h)(x)`. -/
theorem hasDerivAt_generatorSemigroup_mulVec_apply (k : K → K → ℝ) (h : K → ℝ) (x : K) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (generatorSemigroup k s *ᵥ h) x)
      (applyGenerator k (generatorSemigroup k t *ᵥ h) x) t := by
  simp only [generatorSemigroup_mulVec_eq_jumpSemigroup, applyGenerator_def]
  exact ProbabilityTheory.hasDerivAt_jumpSemigroup k h x t

/-- Pointwise backward Kolmogorov derivative `d/dt (e^{t L} h)(x) = (e^{t L} L h)(x)`. -/
theorem hasDerivAt_generatorSemigroup_mulVec_apply_backward (k : K → K → ℝ) (h : K → ℝ) (x : K)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (generatorSemigroup k s *ᵥ h) x)
      ((generatorSemigroup k t *ᵥ applyGenerator k h) x) t := by
  rw [← applyGenerator_generatorSemigroup_mulVec_comm]
  exact hasDerivAt_generatorSemigroup_mulVec_apply k h x t

/-- Maximum-principle characterization of the kernel of `applyGenerator k`: for irreducible jump
rates, any harmonic observable `applyGenerator k u = 0` is constant across `K`. -/
theorem eq_const_of_applyGenerator_eq_zero {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    {u : K → ℝ} (hu : applyGenerator k u = 0) (x y : K) : u x = u y := by
  obtain ⟨x₀, -, hx₀_max⟩ := Finset.exists_max_image Finset.univ u ⟨x, Finset.mem_univ x⟩
  have hstep : ∀ {v z : K}, u v = u x₀ → (supportDigraph k).Adj v z → u z = u x₀ := by
    intro v z hv hvz
    have hsum0 : ∑ w : K, k v w * (u w - u v) = 0 := by
      simpa [applyGenerator_apply] using congr_fun hu v
    have hnonpos : ∀ w ∈ (Finset.univ : Finset K), k v w * (u w - u v) ≤ 0 := fun w hw ↦
      mul_nonpos_of_nonneg_of_nonpos (hk.nonneg v w)
        (sub_nonpos.mpr ((hx₀_max w hw).trans_eq hv.symm))
    have hterm0 : k v z * (u z - u v) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsum0 z (Finset.mem_univ z)
    rcases mul_eq_zero.mp hterm0 with hkvz | hdiff
    · exact absurd hkvz hvz.2.ne'
    · linarith [sub_eq_zero.mp hdiff]
  have hall : ∀ z : K, u z = u x₀ := by
    intro z
    have hpath := hk.stronglyConnected x₀ z
    induction hpath with
    | refl => rfl
    | @tail b c _ hbc ih => exact hstep ih hbc
  exact (hall x).trans (hall y).symm

end BackwardGenerator

/-! ### 3. Unique positive stationary distribution and exponential convergence -/

section StationaryAndMixing

variable {K : Type*} [Fintype K]

private noncomputable def unifChain [DecidableEq K] (k : K → K → ℝ) : Matrix K K ℝ :=
  Matrix.uniformizedChain (backwardGenerator k) (ProbabilityTheory.unifClockRate k)

private lemma departureRate_backwardGenerator_lt_unifClockRate [DecidableEq K] (k : K → K → ℝ)
    (x : K) :
    Matrix.departureRate (backwardGenerator k) x < ProbabilityTheory.unifClockRate k := by
  rw [Matrix.departureRate_def, ProbabilityTheory.unifClockRate_def]
  have h1 : ∑ j ∈ Finset.univ.erase x, backwardGenerator k x j =
      ∑ j ∈ Finset.univ.erase x, k x j :=
    Finset.sum_congr rfl fun j hj ↦ backwardGenerator_apply_of_ne (Finset.ne_of_mem_erase hj).symm
  have h2 : ∑ j ∈ Finset.univ.erase x, k x j ≤ ∑ j : K, |k x j| :=
    calc ∑ j ∈ Finset.univ.erase x, k x j
        ≤ ∑ j ∈ Finset.univ.erase x, |k x j| := Finset.sum_le_sum fun j _ ↦ le_abs_self _
      _ ≤ ∑ j : K, |k x j| := Finset.sum_le_univ_sum_of_nonneg fun j ↦ abs_nonneg (k x j)
  have h3 : ∑ j : K, |k x j| ≤ ∑ i : K, ∑ j : K, |k i j| :=
    Finset.single_le_sum (f := fun i : K ↦ ∑ j : K, |k i j|)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ x)
  linarith

private lemma isStochasticMatrix_unifChain [DecidableEq K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) : ProbabilityTheory.IsStochasticMatrix (unifChain k) :=
  Matrix.isStochasticMatrix_uniformizedChain (isMarkovGenerator_backwardGenerator hk)
    (ProbabilityTheory.unifClockRate_pos k) fun x ↦
      (departureRate_backwardGenerator_lt_unifClockRate k x).le

private lemma unifChain_diag_pos [DecidableEq K] {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (x : K) : 0 < unifChain k x x := by
  have hΛ : 0 < ProbabilityTheory.unifClockRate k := ProbabilityTheory.unifClockRate_pos k
  have hlt := departureRate_backwardGenerator_lt_unifClockRate k x
  rw [unifChain, Matrix.uniformizedChain_diag,
    (isMarkovGenerator_backwardGenerator hk).diag_eq_neg_departureRate x]
  have hdiv : Matrix.departureRate (backwardGenerator k) x / ProbabilityTheory.unifClockRate k <
      1 := (div_lt_one hΛ).mpr hlt
  linarith [show (ProbabilityTheory.unifClockRate k)⁻¹ *
      -Matrix.departureRate (backwardGenerator k) x =
      -(Matrix.departureRate (backwardGenerator k) x / ProbabilityTheory.unifClockRate k) by ring]

private lemma unifChain_pos_of_adj [DecidableEq K] (k : K → K → ℝ) {x y : K}
    (hadj : (supportDigraph k).Adj x y) : 0 < unifChain k x y := by
  rw [unifChain, Matrix.uniformizedChain_of_ne _ _ hadj.1, backwardGenerator_apply_of_ne hadj.1]
  exact mul_pos (inv_pos.mpr (ProbabilityTheory.unifClockRate_pos k)) hadj.2

private lemma unifChain_pow_nonneg [DecidableEq K] {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (m : ℕ) (x y : K) : 0 ≤ (unifChain k ^ m) x y :=
  ((isStochasticMatrix_unifChain hk).pow m).nonneg x y

private lemma exists_unifChain_pow_pos [DecidableEq K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (x y : K) : ∃ m > 0, 0 < (unifChain k ^ m) x y := by
  have hpath := hk.stronglyConnected x y
  induction hpath with
  | refl => exact ⟨1, Nat.one_pos, by simpa using unifChain_diag_pos hk x⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m, _, hm⟩ := ih
    refine ⟨m + 1, Nat.succ_pos m, ?_⟩
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos'
      (fun w _ ↦ mul_nonneg (unifChain_pow_nonneg hk m x w)
        ((isStochasticMatrix_unifChain hk).nonneg w c))
      ⟨b, Finset.mem_univ b, mul_pos hm (unifChain_pos_of_adj k hbc)⟩

private lemma isIrreducible_unifChain [DecidableEq K] {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) : (unifChain k).IsIrreducible :=
  (Matrix.isIrreducible_iff_exists_pow_pos (isStochasticMatrix_unifChain hk).nonneg).mpr
    (exists_unifChain_pow_pos hk)

variable [Nonempty K]

/-- Every finite irreducible jump rate system admits a unique stationary probability distribution
`ρ` solving the Master Equation `ρ ᵥ* backwardGenerator k = 0`. -/
theorem existsUnique_stationaryDist {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) :
    ∃! ρ : K → ℝ, ProbabilityTheory.IsProbDist ρ ∧ ρ ᵥ* backwardGenerator k = 0 := by
  classical
  let P : Matrix K K ℝ := unifChain k
  have hP_stoch : ProbabilityTheory.IsStochasticMatrix P := isStochasticMatrix_unifChain hk
  have hP_irr : P.IsIrreducible := isIrreducible_unifChain hk
  have hΛ_ne : ProbabilityTheory.unifClockRate k ≠ 0 := ProbabilityTheory.unifClockRate_ne_zero k
  set Z : ℝ := ∑ s : K, Matrix.treeWeightSum P s
  have hZpos : 0 < Z := Finset.sum_pos
    (fun s _ ↦ Matrix.treeWeightSum_pos_of_isIrreducible hP_irr s) Finset.univ_nonempty
  let π : K → ℝ := fun r ↦ Matrix.treeWeightSum P r / Z
  have hπ_prob : ProbabilityTheory.IsProbDist π := by
    rw [ProbabilityTheory.isProbDist_def]
    refine ⟨fun r ↦ div_nonneg (Matrix.treeWeightSum_nonneg hP_stoch.nonneg r) hZpos.le, ?_⟩
    simp only [π, ← Finset.sum_div]
    exact div_self hZpos.ne'
  have hπ_statP : ProbabilityTheory.IsStationaryMeasure P π := by
    have hsmul : π = Z⁻¹ • Matrix.treeWeightSum P := by ext r; simp [π, div_eq_inv_mul]
    rw [ProbabilityTheory.isStationaryMeasure_iff, hsmul, Matrix.smul_vecMul,
      (ProbabilityTheory.isStationaryMeasure_iff P _).mp
        (Matrix.isStationaryMeasure_treeWeightSum hP_stoch)]
  have hπ_gen : π ᵥ* backwardGenerator k = 0 :=
    (Matrix.isStationaryMeasure_uniformizedChain_iff (backwardGenerator k) hΛ_ne π).mp hπ_statP
  refine ⟨π, ⟨hπ_prob, hπ_gen⟩, fun ρ ⟨hρ_prob, hρ_gen⟩ ↦ ?_⟩
  have hρ_statP : ProbabilityTheory.IsStationaryMeasure P ρ :=
    (Matrix.isStationaryMeasure_uniformizedChain_iff (backwardGenerator k) hΛ_ne ρ).mpr hρ_gen
  exact Matrix.eq_of_isIrreducible_isStationaryMeasure_isProbDist hP_irr
    hρ_statP hρ_prob hπ_statP hπ_prob

/-- Stationary probability distribution `ρ^s` of `k` (choosing the unique stationary distribution
when `IsIrreducibleJumpRates k`, and the uniform distribution on `K` otherwise). -/
noncomputable def stationaryDist (k : K → K → ℝ) : K → ℝ := by
  classical
  exact if hk : IsIrreducibleJumpRates k then (existsUnique_stationaryDist hk).choose
    else fun _ ↦ (1 : ℝ) / (Fintype.card K : ℝ)

/-- Fallback value of `stationaryDist k` when `k` is not an irreducible jump rate system. -/
theorem stationaryDist_of_not_isIrreducibleJumpRates {k : K → K → ℝ}
    (hk : ¬ IsIrreducibleJumpRates k) :
    stationaryDist k = fun _ ↦ (1 : ℝ) / (Fintype.card K : ℝ) := by
  classical
  simp only [stationaryDist]; split_ifs; rfl

/-- `stationaryDist k` is a probability distribution on `K`. -/
theorem isProbDist_stationaryDist {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) :
    ProbabilityTheory.IsProbDist (stationaryDist k) := by
  classical
  have h : stationaryDist k = (existsUnique_stationaryDist hk).choose := by
    simp only [stationaryDist]; split_ifs; rfl
  rw [h]
  exact (existsUnique_stationaryDist hk).choose_spec.1.1

/-- `stationaryDist k` satisfies the stationary Master Equation `ρ^s L = 0`. -/
theorem stationaryDist_vecMul_backwardGenerator {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) :
    stationaryDist k ᵥ* backwardGenerator k = 0 := by
  classical
  have h : stationaryDist k = (existsUnique_stationaryDist hk).choose := by
    simp only [stationaryDist]; split_ifs; rfl
  rw [h]
  exact (existsUnique_stationaryDist hk).choose_spec.1.2

/-- Coordinate form `∑ x, stationaryDist k x * backwardGenerator k x y = 0` of `ρ^s L = 0`. -/
theorem sum_stationaryDist_mul_backwardGenerator {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (y : K) : ∑ x : K, stationaryDist k x * backwardGenerator k x y = 0 := by
  simpa [Matrix.vecMul, dotProduct] using congr_fun (stationaryDist_vecMul_backwardGenerator hk) y

/-- Uniqueness characterization: any probability distribution `ρ` solving `ρ ᵥ* L = 0` equals
`stationaryDist k`. -/
theorem eq_stationaryDist_of_isProbDist_of_vecMul {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    {ρ : K → ℝ} (hprob : ProbabilityTheory.IsProbDist ρ) (hstat : ρ ᵥ* backwardGenerator k = 0) :
    ρ = stationaryDist k := by
  classical
  have h : stationaryDist k = (existsUnique_stationaryDist hk).choose := by
    simp only [stationaryDist]; split_ifs; rfl
  rw [h]
  exact (existsUnique_stationaryDist hk).choose_spec.2 ρ ⟨hprob, hstat⟩

/-- Strict positivity `0 < stationaryDist k x` at every state `x : K`. -/
theorem stationaryDist_pos {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (x : K) :
    0 < stationaryDist k x := by
  classical
  have hstatP : ProbabilityTheory.IsStationaryMeasure (unifChain k) (stationaryDist k) :=
    (Matrix.isStationaryMeasure_uniformizedChain_iff (backwardGenerator k)
      (ProbabilityTheory.unifClockRate_ne_zero k) (stationaryDist k)).mpr
      (stationaryDist_vecMul_backwardGenerator hk)
  exact Matrix.pos_of_isIrreducible_isStationaryMeasure_isProbDist (isIrreducible_unifChain hk)
    hstatP (isProbDist_stationaryDist hk) x

/-- Pointwise nonnegativity `0 ≤ stationaryDist k x`. -/
theorem stationaryDist_nonneg {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (x : K) :
    0 ≤ stationaryDist k x :=
  (stationaryDist_pos hk x).le

/-- Every coordinate of `stationaryDist k` is nonzero. -/
theorem stationaryDist_ne_zero {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (x : K) :
    stationaryDist k x ≠ 0 :=
  (stationaryDist_pos hk x).ne'

/-- Normalization `∑ x, stationaryDist k x = 1`. -/
theorem sum_stationaryDist_eq_one {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) :
    ∑ x : K, stationaryDist k x = 1 :=
  ((ProbabilityTheory.isProbDist_def (stationaryDist k)) ▸ isProbDist_stationaryDist hk).2

/-- Invariance of `stationaryDist k` under `generatorSemigroup k t` for all `t : ℝ`. -/
theorem stationaryDist_vecMul_generatorSemigroup {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (t : ℝ) : stationaryDist k ᵥ* generatorSemigroup k t = stationaryDist k := by
  classical
  rw [generatorSemigroup_def]
  exact Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero
    (stationaryDist_vecMul_backwardGenerator hk) t

/-- Stationary expectation `⟨h⟩^s = ∑ x, h x * stationaryDist k x` of an observable `h : K → ℝ`. -/
noncomputable def stationaryMean (k : K → K → ℝ) (h : K → ℝ) : ℝ :=
  ∑ x : K, h x * stationaryDist k x

/-- Unapplied definitional expansion of `stationaryMean`. -/
theorem stationaryMean_def (k : K → K → ℝ) :
    stationaryMean k = fun h ↦ ∑ x : K, h x * stationaryDist k x := by rfl

/-- Evaluation formula `⟨h⟩^s = ∑ x, h x * stationaryDist k x`. -/
@[simp, grind =] theorem stationaryMean_apply (k : K → K → ℝ) (h : K → ℝ) :
    stationaryMean k h = ∑ x : K, h x * stationaryDist k x := by rfl

/-- Additivity of `stationaryMean k`. -/
theorem stationaryMean_add (k : K → K → ℝ) (f g : K → ℝ) :
    stationaryMean k (f + g) = stationaryMean k f + stationaryMean k g := by
  simp only [stationaryMean_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Negation linearity of `stationaryMean k`. -/
theorem stationaryMean_neg (k : K → K → ℝ) (h : K → ℝ) :
    stationaryMean k (-h) = -stationaryMean k h := by
  simp only [stationaryMean_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Subtraction linearity of `stationaryMean k`. -/
theorem stationaryMean_sub (k : K → K → ℝ) (f g : K → ℝ) :
    stationaryMean k (f - g) = stationaryMean k f - stationaryMean k g := by
  rw [sub_eq_add_neg, stationaryMean_add, stationaryMean_neg, sub_eq_add_neg]

/-- Scalar homogeneity of `stationaryMean k`. -/
theorem stationaryMean_smul (k : K → K → ℝ) (c : ℝ) (h : K → ℝ) :
    stationaryMean k (c • h) = c * stationaryMean k h := by
  simp only [stationaryMean_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- `stationaryMean k` vanishes on the zero observable. -/
theorem stationaryMean_zero (k : K → K → ℝ) :
    stationaryMean k 0 = 0 := by simp

/-- For irreducible jump rates, the stationary expectation of a constant `c` equals `c`. -/
theorem stationaryMean_const {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (c : ℝ) :
    stationaryMean k (fun _ ↦ c) = c := by
  rw [stationaryMean_apply, ← Finset.mul_sum, sum_stationaryDist_eq_one hk, mul_one]

/-- Monotonicity/nonnegativity of `stationaryMean k` on nonnegative observables. -/
theorem stationaryMean_nonneg {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) {h : K → ℝ}
    (hh : ∀ x, 0 ≤ h x) : 0 ≤ stationaryMean k h :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hh x) (stationaryDist_nonneg hk x)

/-- Every observable in the range of `applyGenerator k` has zero stationary mean:
`⟨L h⟩^s = 0`. -/
theorem stationaryMean_applyGenerator_eq_zero {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (h : K → ℝ) : stationaryMean k (applyGenerator k h) = 0 := by
  have hdot : stationaryMean k (applyGenerator k h) =
      (stationaryDist k ᵥ* backwardGenerator k) ⬝ᵥ h := by
    rw [← backwardGenerator_mulVec, stationaryMean_apply]
    change (backwardGenerator k *ᵥ h) ⬝ᵥ stationaryDist k = _
    rw [dotProduct_comm, Matrix.dotProduct_mulVec]
  rw [hdot, stationaryDist_vecMul_backwardGenerator hk, zero_dotProduct]

/-- Semigroup invariance of stationary expectation: `⟨e^{t L} h⟩^s = ⟨h⟩^s`. -/
theorem stationaryMean_generatorSemigroup_mulVec {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (t : ℝ) (h : K → ℝ) :
    stationaryMean k (generatorSemigroup k t *ᵥ h) = stationaryMean k h := by
  have hdot : stationaryMean k (generatorSemigroup k t *ᵥ h) =
      (stationaryDist k ᵥ* generatorSemigroup k t) ⬝ᵥ h := by
    rw [stationaryMean_apply]
    change (generatorSemigroup k t *ᵥ h) ⬝ᵥ stationaryDist k = _
    rw [dotProduct_comm, Matrix.dotProduct_mulVec]
  rw [hdot, stationaryDist_vecMul_generatorSemigroup hk t, dotProduct_comm]
  exact (stationaryMean_apply k h).symm

/-- An observable `f : K → ℝ` is centered under `k` if its stationary expectation vanishes
(`⟨f⟩^s = 0`). -/
def IsCentered (k : K → K → ℝ) (f : K → ℝ) : Prop :=
  stationaryMean k f = 0

/-- Definitional expansion of `IsCentered`. -/
theorem isCentered_def (k : K → K → ℝ) (f : K → ℝ) :
    IsCentered k f = (stationaryMean k f = 0) := by rfl

/-- Unfolding equivalence for `IsCentered`. -/
@[simp, grind =] theorem isCentered_iff {k : K → K → ℝ} {f : K → ℝ} :
    IsCentered k f ↔ stationaryMean k f = 0 := by rfl

/-- Extract `stationaryMean k f = 0` from `IsCentered k f`. -/
theorem IsCentered.stationaryMean_eq_zero {k : K → K → ℝ} {f : K → ℝ} (hf : IsCentered k f) :
    stationaryMean k f = 0 := by exact hf

/-- The zero observable is centered. -/
theorem isCentered_zero (k : K → K → ℝ) : IsCentered k 0 := by simp

/-- Centered observables are closed under addition. -/
theorem IsCentered.add {k : K → K → ℝ} {f g : K → ℝ} (hf : IsCentered k f)
    (hg : IsCentered k g) : IsCentered k (f + g) := by
  rw [isCentered_iff, stationaryMean_add, hf.stationaryMean_eq_zero, hg.stationaryMean_eq_zero,
    add_zero]

/-- Centered observables are closed under negation. -/
theorem IsCentered.neg {k : K → K → ℝ} {f : K → ℝ} (hf : IsCentered k f) :
    IsCentered k (-f) := by
  rw [isCentered_iff, stationaryMean_neg, hf.stationaryMean_eq_zero, neg_zero]

/-- Centered observables are closed under subtraction. -/
theorem IsCentered.sub {k : K → K → ℝ} {f g : K → ℝ} (hf : IsCentered k f)
    (hg : IsCentered k g) : IsCentered k (f - g) := by
  rw [isCentered_iff, stationaryMean_sub, hf.stationaryMean_eq_zero, hg.stationaryMean_eq_zero,
    sub_zero]

/-- Centered observables are closed under scalar multiplication. -/
theorem IsCentered.smul {k : K → K → ℝ} {f : K → ℝ} (hf : IsCentered k f) (c : ℝ) :
    IsCentered k (c • f) := by
  rw [isCentered_iff, stationaryMean_smul, hf.stationaryMean_eq_zero, mul_zero]

/-- Subtracting `stationaryMean k h` centers any observable `h : K → ℝ`. -/
theorem isCentered_sub_stationaryMean {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    (h : K → ℝ) : IsCentered k (fun x ↦ h x - stationaryMean k h) := by
  change IsCentered k (h - fun _ ↦ stationaryMean k h)
  rw [isCentered_iff, stationaryMean_sub, stationaryMean_const hk, sub_self]

/-- Every observable of the form `applyGenerator k h` is centered. -/
theorem isCentered_applyGenerator {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (h : K → ℝ) :
    IsCentered k (applyGenerator k h) := by
  rw [isCentered_iff]
  exact stationaryMean_applyGenerator_eq_zero hk h

/-- `generatorSemigroup k t` preserves centeredness for all `t : ℝ`. -/
theorem IsCentered.generatorSemigroup_mulVec {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    {f : K → ℝ} (hf : IsCentered k f) (t : ℝ) :
    IsCentered k (generatorSemigroup k t *ᵥ f) := by
  rw [isCentered_iff, stationaryMean_generatorSemigroup_mulVec hk t f]
  exact hf.stationaryMean_eq_zero

omit [Nonempty K] in
/-- Strict entrywise positivity of `generatorSemigroup k t` at every positive time `0 < t`. -/
theorem generatorSemigroup_pos_of_pos {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k)
    {t : ℝ} (ht : 0 < t) (x y : K) : 0 < generatorSemigroup k t x y := by
  classical
  let Λ : ℝ := ProbabilityTheory.unifClockRate k
  have hΛ : 0 < Λ := ProbabilityTheory.unifClockRate_pos k
  obtain ⟨m, -, hm_pos⟩ := exists_unifChain_pow_pos hk x y
  have hsum := Matrix.hasSum_exp_smul_uniformizedChain_apply (backwardGenerator k) hΛ.ne' t x y
  have hnonneg : ∀ n : ℕ, 0 ≤ Real.exp (-(Λ * t)) * ((Λ * t) ^ n / (n.factorial : ℝ)) *
      (unifChain k ^ n) x y := fun n ↦
    mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (div_nonneg (pow_nonneg (mul_pos hΛ ht).le n) (Nat.cast_nonneg _)))
      (unifChain_pow_nonneg hk n x y)
  have hm_term : 0 < Real.exp (-(Λ * t)) * ((Λ * t) ^ m / (m.factorial : ℝ)) *
      (unifChain k ^ m) x y :=
    mul_pos (mul_pos (Real.exp_pos _)
      (div_pos (pow_pos (mul_pos hΛ ht) m) (Nat.cast_pos.mpr (Nat.factorial_pos m)))) hm_pos
  have hle : Real.exp (-(Λ * t)) * ((Λ * t) ^ m / (m.factorial : ℝ)) *
      (unifChain k ^ m) x y ≤ generatorSemigroup k t x y := by
    rw [generatorSemigroup_def, ← hsum.tsum_eq]
    exact hsum.summable.le_tsum m fun n _ ↦ hnonneg n
  exact hm_term.trans_le hle

/-- Strict Doeblin `L∞` contraction of the unit-time semigroup `generatorSemigroup k 1` on centered
observables. -/
theorem exists_doeblin_contraction_generatorSemigroup_one {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ f : K → ℝ, IsCentered k f → ‖generatorSemigroup k 1 *ᵥ f‖ ≤ (1 - δ) * ‖f‖ := by
  let S₁ : Matrix K K ℝ := generatorSemigroup k 1
  have hS₁_stoch : ProbabilityTheory.IsStochasticMatrix S₁ :=
    isStochasticMatrix_generatorSemigroup hk zero_le_one
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : K × K ↦ S₁ p.1 p.2)
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦
      generatorSemigroup_pos_of_pos hk zero_lt_one p.1 p.2
  obtain ⟨x₀⟩ := ‹Nonempty K›
  have hm_le_one : m ≤ 1 := by
    have h1 : m ≤ S₁ x₀ x₀ :=
      Finset.inf'_le (fun p : K × K ↦ S₁ p.1 p.2) (Finset.mem_univ (x₀, x₀))
    have h2 : S₁ x₀ x₀ ≤ ∑ y : K, S₁ x₀ y :=
      Finset.single_le_sum (fun y _ ↦ hS₁_stoch.nonneg x₀ y) (Finset.mem_univ x₀)
    linarith [hS₁_stoch.row_sum x₀]
  refine ⟨m / 2, by linarith, by linarith, fun f hf ↦ ?_⟩
  have hρ_le_one : ∀ y : K, stationaryDist k y ≤ 1 := fun y ↦ by
    calc stationaryDist k y
        ≤ ∑ z : K, stationaryDist k z :=
          Finset.single_le_sum (fun z _ ↦ stationaryDist_nonneg hk z) (Finset.mem_univ y)
      _ = 1 := sum_stationaryDist_eq_one hk
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg f))).mpr fun x ↦ ?_
  have hshift : (S₁ *ᵥ f) x = ∑ y : K, (S₁ x y - (m / 2) * stationaryDist k y) * f y := by
    have h0 : ∑ y : K, stationaryDist k y * f y = 0 := by
      simpa [stationaryMean_apply, mul_comm] using hf.stationaryMean_eq_zero
    calc (S₁ *ᵥ f) x
        = ∑ y : K, S₁ x y * f y - (m / 2) * ∑ y : K, stationaryDist k y * f y := by
          rw [h0, mul_zero, sub_zero]; rfl
      _ = ∑ y : K, (S₁ x y - (m / 2) * stationaryDist k y) * f y := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hcoef_nonneg : ∀ y : K, 0 ≤ S₁ x y - (m / 2) * stationaryDist k y := fun y ↦ by
    have hle : m ≤ S₁ x y :=
      Finset.inf'_le (fun p : K × K ↦ S₁ p.1 p.2) (Finset.mem_univ (x, y))
    have hmul : (m / 2) * stationaryDist k y ≤ (m / 2) * 1 :=
      mul_le_mul_of_nonneg_left (hρ_le_one y) (by linarith)
    linarith
  rw [Real.norm_eq_abs, hshift]
  calc |∑ y : K, (S₁ x y - (m / 2) * stationaryDist k y) * f y|
      ≤ ∑ y : K, |(S₁ x y - (m / 2) * stationaryDist k y) * f y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y : K, (S₁ x y - (m / 2) * stationaryDist k y) * |f y| :=
        Finset.sum_congr rfl fun y _ ↦ by rw [abs_mul, abs_of_nonneg (hcoef_nonneg y)]
    _ ≤ ∑ y : K, (S₁ x y - (m / 2) * stationaryDist k y) * ‖f‖ :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm f y) (hcoef_nonneg y)
    _ = (∑ y : K, S₁ x y - (m / 2) * ∑ y : K, stationaryDist k y) * ‖f‖ := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (1 - m / 2) * ‖f‖ := by
        rw [hS₁_stoch.row_sum x, sum_stationaryDist_eq_one hk, mul_one]

/-- Pointwise `L¹` Doeblin contraction of `generatorSemigroup k 1` on centered observables. -/
theorem exists_doeblin_l1_contraction_generatorSemigroup_one {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ f : K → ℝ, IsCentered k f →
        ∀ x : K, |(generatorSemigroup k 1 *ᵥ f) x| ≤ (1 - δ) * ∑ y : K, |f y| := by
  obtain ⟨δ, hδ0, hδ1, hcontr⟩ := exists_doeblin_contraction_generatorSemigroup_one hk
  refine ⟨δ, hδ0, hδ1, fun f hf x ↦ ?_⟩
  have hnorm_le_l1 : ‖f‖ ≤ ∑ y : K, |f y| :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun y _ ↦ abs_nonneg (f y))).mpr fun z ↦ by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun y _ ↦ abs_nonneg (f y)) (Finset.mem_univ z)
  calc |(generatorSemigroup k 1 *ᵥ f) x|
      ≤ ‖generatorSemigroup k 1 *ᵥ f‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (generatorSemigroup k 1 *ᵥ f) x
    _ ≤ (1 - δ) * ‖f‖ := hcontr f hf
    _ ≤ (1 - δ) * ∑ y : K, |f y| := mul_le_mul_of_nonneg_left hnorm_le_l1 (by linarith)

/-- Uniform exponential decay of `(generatorSemigroup k t *ᵥ h) x` toward `stationaryMean k h`
for all observables `h : K → ℝ`, times `0 ≤ t`, and initial states `x : K`. -/
theorem exists_exp_decay_generatorSemigroup {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) :
    ∃ C ≥ 0, ∃ c > 0, ∀ (h : K → ℝ) (t : ℝ), 0 ≤ t → ∀ x : K,
      |(generatorSemigroup k t *ᵥ h) x - stationaryMean k h| ≤
        C * (∑ y : K, |h y - stationaryMean k h|) * Real.exp (-c * t) := by
  classical
  obtain ⟨δ, hδ0, hδ1, hcontr⟩ := exists_doeblin_contraction_generatorSemigroup_one hk
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have h1mδ_lt : 1 - δ < 1 := by linarith
  let c : ℝ := -Real.log (1 - δ)
  have hc_pos : 0 < c := neg_pos.mpr (Real.log_neg h1mδ_pos h1mδ_lt)
  have hexp_neg_c : Real.exp (-c) = 1 - δ := by
    simp [c, Real.exp_log h1mδ_pos]
  have hnat : ∀ (n : ℕ) (f : K → ℝ), IsCentered k f →
      ‖generatorSemigroup k (n : ℝ) *ᵥ f‖ ≤ (1 - δ) ^ n * ‖f‖ := by
    intro n
    induction n with
    | zero =>
      intro f _
      simp
    | succ n ih =>
      intro f hf
      have hsplit : ((n + 1 : ℕ) : ℝ) = (1 : ℝ) + (n : ℝ) := by push_cast; ring
      rw [hsplit, generatorSemigroup_add_mulVec, pow_succ', mul_assoc]
      exact (hcontr _ (hf.generatorSemigroup_mulVec hk (n : ℝ))).trans
        (mul_le_mul_of_nonneg_left (ih f hf) h1mδ_pos.le)
  refine ⟨Real.exp c, (Real.exp_pos c).le, c, hc_pos, fun h t ht x ↦ ?_⟩
  let f : K → ℝ := fun y ↦ h y - stationaryMean k h
  have hf_cent : IsCentered k f := isCentered_sub_stationaryMean hk h
  have hdiff_eq : (generatorSemigroup k t *ᵥ h) x - stationaryMean k h =
      (generatorSemigroup k t *ᵥ f) x := by
    have hf_sub : f = h - fun _ ↦ stationaryMean k h := rfl
    rw [hf_sub, Matrix.mulVec_sub, generatorSemigroup_mulVec_const, Pi.sub_apply]
  let n : ℕ := ⌊t⌋₊
  let r : ℝ := t - (n : ℝ)
  have hr_nonneg : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le ht)
  have ht_decomp : t = r + (n : ℝ) := by simp [r]
  have hstep_r : ‖generatorSemigroup k t *ᵥ f‖ ≤ (1 - δ) ^ n * ‖f‖ := by
    rw [ht_decomp, generatorSemigroup_add_mulVec, generatorSemigroup_def]
    exact (Matrix.norm_exp_smul_mulVec_le
      (isMarkovGenerator_backwardGenerator hk) hr_nonneg _).trans (hnat n f hf_cent)
  have hpow_le : (1 - δ) ^ n ≤ Real.exp c * Real.exp (-c * t) := by
    have hlt_n : t - 1 < (n : ℝ) := sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one t)
    have hmul_c : c * (t - 1) < c * (n : ℝ) := mul_lt_mul_of_pos_left hlt_n hc_pos
    calc (1 - δ) ^ n
        = (Real.exp (-c)) ^ n := by rw [hexp_neg_c]
      _ = Real.exp (-c * (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (c + -c * t) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp c * Real.exp (-c * t) := Real.exp_add c (-c * t)
  have hnorm_le_l1 : ‖f‖ ≤ ∑ y : K, |h y - stationaryMean k h| :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun y _ ↦ abs_nonneg _)).mpr fun z ↦ by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun y _ ↦ abs_nonneg (f y)) (Finset.mem_univ z)
  rw [hdiff_eq]
  calc |(generatorSemigroup k t *ᵥ f) x|
      ≤ ‖generatorSemigroup k t *ᵥ f‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (generatorSemigroup k t *ᵥ f) x
    _ ≤ (1 - δ) ^ n * ‖f‖ := hstep_r
    _ ≤ (Real.exp c * Real.exp (-c * t)) * ∑ y : K, |h y - stationaryMean k h| :=
        mul_le_mul hpow_le hnorm_le_l1 (norm_nonneg f)
          (mul_nonneg (Real.exp_pos c).le (Real.exp_pos _).le)
    _ = Real.exp c * (∑ y : K, |h y - stationaryMean k h|) * Real.exp (-c * t) := by ring

/-- Uniform exponential decay of `generatorSemigroup k t *ᵥ f` for centered observables `f`. -/
theorem exists_exp_decay_generatorSemigroup_of_isCentered {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) :
    ∃ C ≥ 0, ∃ c > 0, ∀ (f : K → ℝ), IsCentered k f → ∀ (t : ℝ), 0 ≤ t → ∀ x : K,
      |(generatorSemigroup k t *ᵥ f) x| ≤ C * (∑ y : K, |f y|) * Real.exp (-c * t) := by
  obtain ⟨C, hC, c, hc, hdecay⟩ := exists_exp_decay_generatorSemigroup hk
  refine ⟨C, hC, c, hc, fun f hf t ht x ↦ ?_⟩
  have h := hdecay f t ht x
  rwa [hf.stationaryMean_eq_zero, sub_zero, Finset.sum_congr rfl fun y _ ↦ by rw [sub_zero]] at h

/-- For every observable `h : K → ℝ` and initial state `x : K`, `(generatorSemigroup k t *ᵥ h) x`
converges to `stationaryMean k h` as `t → ∞`. -/
theorem tendsto_generatorSemigroup_stationaryMean {k : K → K → ℝ}
    (hk : IsIrreducibleJumpRates k) (h : K → ℝ) (x : K) :
    Tendsto (fun t : ℝ ↦ (generatorSemigroup k t *ᵥ h) x) atTop
      (nhds (stationaryMean k h)) := by
  obtain ⟨C, _, c, hc, hdecay⟩ := exists_exp_decay_generatorSemigroup hk
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun t : ℝ ↦
      C * (∑ y : K, |h y - stationaryMean k h|) * Real.exp (-c * t)) atTop (nhds 0) := by
    simpa [mul_zero] using
      ((Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id)).const_mul
          (C * ∑ y : K, |h y - stationaryMean k h|))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs]
  exact hdecay h t ht x

end StationaryAndMixing

/-! ### 4. Intended-domain witnesses and non-reversibility -/

section Witnesses

/-- Non-reversible 3-state biased cycle jump rates on `Fin 3`, with rate `2` along
`0 → 1 → 2 → 0`, rate `1` along `0 → 2 → 1 → 0`, and `0` on the diagonal. -/
def biasedCycleRatesFin3 (x y : Fin 3) : ℝ :=
  if x = y then 0 else if y = x + 1 then 2 else 1

/-- Unapplied definitional expansion of `biasedCycleRatesFin3`. -/
theorem biasedCycleRatesFin3_def :
    biasedCycleRatesFin3 =
      fun x y : Fin 3 ↦ if x = y then 0 else if y = x + 1 then 2 else 1 := by rfl

/-- Pointwise evaluation of `biasedCycleRatesFin3`. -/
@[simp, grind =] theorem biasedCycleRatesFin3_apply (x y : Fin 3) :
    biasedCycleRatesFin3 x y = if x = y then 0 else if y = x + 1 then 2 else 1 := by rfl

/-- `biasedCycleRatesFin3` satisfies `IsIrreducibleJumpRates` on `Fin 3`. -/
theorem isIrreducibleJumpRates_biasedCycleRatesFin3 :
    IsIrreducibleJumpRates biasedCycleRatesFin3 := by
  refine ⟨fun x y ↦ ?_, fun x ↦ by simp, fun x y ↦ ?_⟩
  · simp only [biasedCycleRatesFin3_apply]
    split_ifs <;> norm_num
  · by_cases hxy : x = y
    · subst hxy; exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.single ⟨hxy, ?_⟩
      simp only [biasedCycleRatesFin3_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hxy]
      split_ifs <;> norm_num

/-- By cyclic symmetry, the unique stationary distribution of `biasedCycleRatesFin3` is the
uniform distribution `1 / 3` on `Fin 3`. -/
theorem stationaryDist_biasedCycleRatesFin3 :
    stationaryDist biasedCycleRatesFin3 = fun _ : Fin 3 ↦ (1 / 3 : ℝ) := by
  symm
  refine eq_stationaryDist_of_isProbDist_of_vecMul isIrreducibleJumpRates_biasedCycleRatesFin3
    ?_ ?_
  · rw [ProbabilityTheory.isProbDist_def]
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    norm_num [Fin.sum_univ_three]
  · ext y
    fin_cases y <;>
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three,
        backwardGenerator_apply_diag isIrreducibleJumpRates_biasedCycleRatesFin3,
        backwardGenerator_apply_of_ne] <;>
      norm_num

/-- `biasedCycleRatesFin3` violates detailed balance under its stationary distribution,
confirming genuine non-reversibility in the standing setup. -/
theorem not_detailedBalance_biasedCycleRatesFin3 :
    ¬ ∀ x y : Fin 3,
      stationaryDist biasedCycleRatesFin3 x * biasedCycleRatesFin3 x y =
        stationaryDist biasedCycleRatesFin3 y * biasedCycleRatesFin3 y x := by
  intro h
  have h01 := h 0 1
  rw [stationaryDist_biasedCycleRatesFin3] at h01
  norm_num [biasedCycleRatesFin3_apply] at h01

/-- Equivalently, `backwardGenerator biasedCycleRatesFin3` is not reversible with respect to
`stationaryDist biasedCycleRatesFin3`. -/
theorem not_isReversibleMeasure_biasedCycleRatesFin3 :
    ¬ ProbabilityTheory.IsReversibleMeasure (backwardGenerator biasedCycleRatesFin3)
        (stationaryDist biasedCycleRatesFin3) := by
  rw [ProbabilityTheory.isReversibleMeasure_iff]
  intro h
  have h01 := h 0 1
  have hne01 : (0 : Fin 3) ≠ 1 := by decide
  rw [backwardGenerator_apply_of_ne hne01, backwardGenerator_apply_of_ne hne01.symm,
    stationaryDist_biasedCycleRatesFin3] at h01
  norm_num [biasedCycleRatesFin3_apply] at h01

/-- All-to-all unit transition rates `k(x, y) = 1` (`x ≠ y`) with `k(x, x) = 0`. -/
def unitCompleteRates (K : Type*) [DecidableEq K] (x y : K) : ℝ :=
  if x = y then 0 else 1

/-- Unapplied definitional expansion of `unitCompleteRates`. -/
theorem unitCompleteRates_def (K : Type*) [DecidableEq K] :
    unitCompleteRates K = fun x y : K ↦ if x = y then 0 else 1 := by rfl

/-- Pointwise evaluation of `unitCompleteRates`. -/
@[simp, grind =] theorem unitCompleteRates_apply (K : Type*) [DecidableEq K] (x y : K) :
    unitCompleteRates K x y = if x = y then 0 else 1 := by rfl

/-- Diagonal vanishing of `unitCompleteRates`. -/
theorem unitCompleteRates_self (K : Type*) [DecidableEq K] (x : K) :
    unitCompleteRates K x x = 0 := by simp

/-- Off-diagonal evaluation `unitCompleteRates K x y = 1` (`x ≠ y`). -/
theorem unitCompleteRates_of_ne (K : Type*) [DecidableEq K] {x y : K} (hxy : x ≠ y) :
    unitCompleteRates K x y = 1 := by
  simp [unitCompleteRates_apply, hxy]

/-- `unitCompleteRates K` satisfies `IsIrreducibleJumpRates` on every type `K` with decidable
equality. -/
theorem isIrreducibleJumpRates_unitCompleteRates {K : Type*} [DecidableEq K] :
    IsIrreducibleJumpRates (unitCompleteRates K) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ by simp, fun x y ↦ ?_⟩
  · simp only [unitCompleteRates_apply]
    split_ifs <;> norm_num
  · by_cases hxy : x = y
    · subst hxy; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨hxy, by simp [hxy]⟩

/-- The unique stationary distribution of `unitCompleteRates K` on any finite nonempty state space
is the uniform distribution `1 / card K`. -/
theorem stationaryDist_unitCompleteRates {K : Type*} [Fintype K] [Nonempty K] [DecidableEq K] :
    stationaryDist (unitCompleteRates K) = fun _ : K ↦ (1 : ℝ) / (Fintype.card K : ℝ) := by
  symm
  refine eq_stationaryDist_of_isProbDist_of_vecMul isIrreducibleJumpRates_unitCompleteRates ?_ ?_
  · rw [ProbabilityTheory.isProbDist_def]
    have hpos : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨fun _ ↦ div_nonneg zero_le_one hpos.le, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ 1 hpos.ne']
  · ext y
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, ← Finset.mul_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y), backwardGenerator_apply_diag_erase]
    have herase1 : ∑ x ∈ Finset.univ.erase y, unitCompleteRates K y x =
        ((Fintype.card K : ℝ) - 1) := by
      have hcongr : ∑ x ∈ Finset.univ.erase y, unitCompleteRates K y x =
          ∑ _x ∈ Finset.univ.erase y, (1 : ℝ) :=
        Finset.sum_congr rfl fun x hx ↦
          unitCompleteRates_of_ne K (Finset.ne_of_mem_erase hx).symm
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y),
        Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    have herase2 : ∑ x ∈ Finset.univ.erase y, backwardGenerator (unitCompleteRates K) x y =
        ((Fintype.card K : ℝ) - 1) := by
      have hcongr : ∑ x ∈ Finset.univ.erase y, backwardGenerator (unitCompleteRates K) x y =
          ∑ _x ∈ Finset.univ.erase y, (1 : ℝ) :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [backwardGenerator_apply_of_ne (Finset.ne_of_mem_erase hx),
            unitCompleteRates_of_ne K (Finset.ne_of_mem_erase hx)]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ y),
        Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    rw [herase1, herase2, neg_add_cancel, mul_zero]

end Witnesses

end Papers.arxiv_2310_19219
