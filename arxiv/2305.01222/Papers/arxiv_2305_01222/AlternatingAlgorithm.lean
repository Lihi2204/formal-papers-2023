module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Schneeberger, Florian Dörfler,
   Silvia Mastellone, "SOS Construction of Compatible Control Lyapunov and Barrier Functions",
   arXiv:2305.01222 (v1), https://arxiv.org/abs/2305.01222v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01222.CBFCompatibility

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Alternating Bilinear SOS Algorithm, Operating Region, and Simulation Benchmark

This module formalizes Sections 6 and 7 of Schneeberger, Dörfler, and Mastellone, *"SOS
Construction of Compatible Control Lyapunov and Barrier Functions"* (`arXiv:2305.01222v1`):

1. **Alternating bilinear SOS optimization algorithm (Section 6.1)**: `BilinearSOSProblem`,
   Step-1 and Step-2 optimality predicates `IsStep1Solution` and `IsStep2Solution`,
   `AlternatingSequence`, `AlternatingSequence.feasible` / `AlternatingSequence.antitone_cost`
   (Lemma 4: recursive feasibility and monotone cost decay), and the non-vacuity witness
   `exists_alternatingSequence_witness`.
2. **Main algorithm on an operating region $\mathcal{X}_{op}$ (Section 6.2)**: `operatingRegion`,
   `OperatingRegionSOSProgram`, `OperatingRegionSOSProgram.Feasible`, dissipation, forward
   invariance, and domain-relative safety `OperatingRegionSOSProgram.Feasible.isSafeOn` on
   `operatingRegion r`, instantiation into `BilinearSOSProblem`, and the non-vacuity witness
   `exists_operatingRegionSOSProgram_feasible_witness`.
3. **DC/AC power converter simulation benchmark (Section 7)**: `dcAcAllowablePoly`,
   `dcAcOperatingRegionPoly`, `dcAcCenterPoint`, `dcAcCenterValue`, compactness of the allowable
   set `isCompact_dcAcAllowableSet`, the corrected circumscribing ellipsoid bound
   `dcAcAllowableSet_subset_ellipsoid`, and `dcAcAllowableSet_not_subset_dcAcOperatingRegion`.

## Main declarations

- `Papers.arxiv_2305_01222.BilinearSOSProblem`,
  `Papers.arxiv_2305_01222.BilinearSOSProblem.IsFeasible`,
  `Papers.arxiv_2305_01222.BilinearSOSProblem.IsStep1Solution`,
  `Papers.arxiv_2305_01222.BilinearSOSProblem.IsStep2Solution`,
  `Papers.arxiv_2305_01222.AlternatingSequence`,
  `Papers.arxiv_2305_01222.AlternatingSequence.feasible`,
  `Papers.arxiv_2305_01222.AlternatingSequence.antitone_cost`,
  `Papers.arxiv_2305_01222.exists_alternatingSequence_witness`.
- `Papers.arxiv_2305_01222.operatingRegion`,
  `Papers.arxiv_2305_01222.OperatingRegionSOSProgram`,
  `Papers.arxiv_2305_01222.OperatingRegionSOSProgram.Feasible`,
  `Papers.arxiv_2305_01222.OperatingRegionSOSProgram.Feasible.isForwardInvariantOn_safeSet`,
  `Papers.arxiv_2305_01222.OperatingRegionSOSProgram.Feasible.isSafeOn`,
  `Papers.arxiv_2305_01222.OperatingRegionSOSProgram.toBilinearSOSProblem`,
  `Papers.arxiv_2305_01222.OperatingRegionSOSProgram.isFeasible_toBilinearSOSProblem_iff`,
  `Papers.arxiv_2305_01222.exists_operatingRegionSOSProgram_feasible_witness`.
- `Papers.arxiv_2305_01222.dcAcAllowablePoly`,
  `Papers.arxiv_2305_01222.dcAcOperatingRegionPoly`,
  `Papers.arxiv_2305_01222.isCompact_dcAcAllowableSet`,
  `Papers.arxiv_2305_01222.dcAcAllowableSet_subset_ellipsoid`,
  `Papers.arxiv_2305_01222.dcAcAllowableSet_not_subset_dcAcOperatingRegion`.

## Source correspondence

Corresponds to `ifacconf.tex`:
- Section 6.1 (Eqs. (31)–(33), Lemma at `ifacconf.tex:762`): `BilinearSOSProblem`,
  `BilinearSOSProblem.IsStep1Solution`, `BilinearSOSProblem.IsStep2Solution`,
  `AlternatingSequence`, `AlternatingSequence.eps_nonpos`, `AlternatingSequence.feasible`,
  `AlternatingSequence.antitone_cost`, `exists_alternatingSequence_witness`.
- Section 6.2 (Eq. (34) and Main Algorithm): `operatingRegion`, `OperatingRegionSOSProgram`,
  `OperatingRegionSOSProgram.Feasible`, `OperatingRegionSOSProgram.Feasible.clf_dissipation_on`,
  `OperatingRegionSOSProgram.Feasible.isForwardInvariantOn_safeSet`,
  `OperatingRegionSOSProgram.Feasible.isSafeOn`,
  `OperatingRegionSOSProgram.toBilinearSOSProblem`,
  `OperatingRegionSOSProgram.isFeasible_toBilinearSOSProblem_iff`,
  `exists_operatingRegionSOSProgram_feasible_witness`.
- Section 7 (Simulation, Eqs. (35)–(38)): `dcAcAllowablePoly`, `dcAcOperatingRegionPoly`,
  `dcAcCenterPoint`, `dcAcCenterValue`, `isCompact_dcAcAllowableSet`,
  `dcAcAllowableSet_subset_ellipsoid`, `dcAcAllowableSet_not_subset_dcAcOperatingRegion`.

## Formalization notes

See `Papers/arxiv_2305_01222/README.md` (`## Formalization Notes`, Note 3): in Section 7 Eq. (38),
the constant `1.8` in `r(x) = (x₀ / 0.8)² + (x₁ / 1.2)² + (x₂ / 1.2)² - 1.8` misses the cylinder
rim `(-0.79, 1.19, 0)` (`dcAcAllowableSet_not_subset_dcAcOperatingRegion`), whereas `r(x) ≤ 0.2`
(constant `2.0`) holds on the entire allowable set (`dcAcAllowableSet_subset_ellipsoid`).
-/

public section

namespace Papers.arxiv_2305_01222

open Filter Metric MvPolynomial Set Topology
open scoped Matrix

/-! ### Alternating bilinear SOS optimization algorithm (Section 6.1) -/

section Alternating

/-- Abstract bilinear SOS optimization problem (Eq. (31)): minimize `f₀(v₁)` subject to
`f₁(v₁, v₂) ∈ (Σ[x])^{nc}`, equipped with Step-2 SOS slack weights `s(v₁) ∈ (Σ[x])^{nc}`. -/
@[ext] structure BilinearSOSProblem (n n₁ n₂ nc : ℕ) where
  /-- Objective function `f₀(v₁)` depending only on the first decision block `v₁`. -/
  f₀ : (Fin n₁ → ℝ) → ℝ
  /-- Bilinear polynomial constraint vector `f₁(v₁, v₂) ∈ (ℝ[x])^{nc}`. -/
  f₁ : (Fin n₁ → ℝ) → (Fin n₂ → ℝ) → Fin nc → MvPolynomial (Fin n) ℝ
  /-- Step-2 slack multiplier vector `s(v₁) ∈ (Σ[x])^{nc}`. -/
  s : (Fin n₁ → ℝ) → Fin nc → MvPolynomial (Fin n) ℝ
  /-- Sum-of-squares certificate for each Step-2 slack polynomial `s(v₁)_c`. -/
  hs_sos : ∀ (v₁ : Fin n₁ → ℝ) (c : Fin nc), IsSumSq (s v₁ c)

namespace BilinearSOSProblem

/-- Joint feasibility `f₁(v₁, v₂) ∈ (Σ[x])^{nc}` for the bilinear SOS problem (Eq. (31)). -/
@[expose] def IsFeasible {n n₁ n₂ nc : ℕ} (prob : BilinearSOSProblem n n₁ n₂ nc)
    (v₁ : Fin n₁ → ℝ) (v₂ : Fin n₂ → ℝ) : Prop :=
  ∀ c : Fin nc, IsSumSq (prob.f₁ v₁ v₂ c)

/-- Explicit definitional formula for `BilinearSOSProblem.IsFeasible`. -/
theorem isFeasible_def {n n₁ n₂ nc : ℕ} (prob : BilinearSOSProblem n n₁ n₂ nc)
    (v₁ : Fin n₁ → ℝ) (v₂ : Fin n₂ → ℝ) :
    prob.IsFeasible v₁ v₂ = (∀ c : Fin nc, IsSumSq (prob.f₁ v₁ v₂ c)) := rfl

/-- Characterization of `BilinearSOSProblem.IsFeasible`. -/
@[grind =] theorem isFeasible_iff {n n₁ n₂ nc : ℕ} (prob : BilinearSOSProblem n n₁ n₂ nc)
    (v₁ : Fin n₁ → ℝ) (v₂ : Fin n₂ → ℝ) :
    prob.IsFeasible v₁ v₂ ↔ ∀ c : Fin nc, IsSumSq (prob.f₁ v₁ v₂ c) := Iff.rfl

/-- Optimality of `v₁Curr` in Step 1 (Eq. (32)) with `v₂ = v₂Prev` held fixed. -/
@[expose] def IsStep1Solution {n n₁ n₂ nc : ℕ} (prob : BilinearSOSProblem n n₁ n₂ nc)
    (v₂Prev : Fin n₂ → ℝ) (v₁Curr : Fin n₁ → ℝ) : Prop :=
  prob.IsFeasible v₁Curr v₂Prev ∧
  ∀ v₁ : Fin n₁ → ℝ, prob.IsFeasible v₁ v₂Prev → prob.f₀ v₁Curr ≤ prob.f₀ v₁

/-- Explicit definitional formula for `BilinearSOSProblem.IsStep1Solution`. -/
theorem isStep1Solution_def {n n₁ n₂ nc : ℕ} (prob : BilinearSOSProblem n n₁ n₂ nc)
    (v₂Prev : Fin n₂ → ℝ) (v₁Curr : Fin n₁ → ℝ) :
    prob.IsStep1Solution v₂Prev v₁Curr =
      (prob.IsFeasible v₁Curr v₂Prev ∧
      ∀ v₁ : Fin n₁ → ℝ, prob.IsFeasible v₁ v₂Prev → prob.f₀ v₁Curr ≤ prob.f₀ v₁) := rfl

/-- Characterization of `BilinearSOSProblem.IsStep1Solution`. -/
@[grind =] theorem isStep1Solution_iff {n n₁ n₂ nc : ℕ} (prob : BilinearSOSProblem n n₁ n₂ nc)
    (v₂Prev : Fin n₂ → ℝ) (v₁Curr : Fin n₁ → ℝ) :
    prob.IsStep1Solution v₂Prev v₁Curr ↔
      prob.IsFeasible v₁Curr v₂Prev ∧
      ∀ v₁ : Fin n₁ → ℝ, prob.IsFeasible v₁ v₂Prev → prob.f₀ v₁Curr ≤ prob.f₀ v₁ := Iff.rfl

/-- Feasibility of `(ε, v₂)` in Step 2 (Eq. (33)) with `v₁ = v₁Curr` held fixed. -/
@[expose] def IsStep2Feasible {n n₁ n₂ nc : ℕ} (prob : BilinearSOSProblem n n₁ n₂ nc)
    (v₁Curr : Fin n₁ → ℝ) (eps : ℝ) (v₂ : Fin n₂ → ℝ) : Prop :=
  ∀ c : Fin nc, IsSumSq (prob.f₁ v₁Curr v₂ c + MvPolynomial.C eps * prob.s v₁Curr c)

/-- Explicit definitional formula for `BilinearSOSProblem.IsStep2Feasible`. -/
theorem isStep2Feasible_def {n n₁ n₂ nc : ℕ} (prob : BilinearSOSProblem n n₁ n₂ nc)
    (v₁Curr : Fin n₁ → ℝ) (eps : ℝ) (v₂ : Fin n₂ → ℝ) :
    prob.IsStep2Feasible v₁Curr eps v₂ =
      (∀ c : Fin nc, IsSumSq (prob.f₁ v₁Curr v₂ c + MvPolynomial.C eps * prob.s v₁Curr c)) :=
  rfl

/-- Characterization of `BilinearSOSProblem.IsStep2Feasible`. -/
@[grind =] theorem isStep2Feasible_iff {n n₁ n₂ nc : ℕ} (prob : BilinearSOSProblem n n₁ n₂ nc)
    (v₁Curr : Fin n₁ → ℝ) (eps : ℝ) (v₂ : Fin n₂ → ℝ) :
    prob.IsStep2Feasible v₁Curr eps v₂ ↔
      ∀ c : Fin nc, IsSumSq (prob.f₁ v₁Curr v₂ c + MvPolynomial.C eps * prob.s v₁Curr c) :=
  Iff.rfl

/-- Optimality of `(epsCurr, v₂Curr)` in Step 2 (Eq. (33)) with `v₁ = v₁Curr` held fixed. -/
@[expose] def IsStep2Solution {n n₁ n₂ nc : ℕ} (prob : BilinearSOSProblem n n₁ n₂ nc)
    (v₁Curr : Fin n₁ → ℝ) (epsCurr : ℝ) (v₂Curr : Fin n₂ → ℝ) : Prop :=
  prob.IsStep2Feasible v₁Curr epsCurr v₂Curr ∧
  ∀ (eps : ℝ) (v₂ : Fin n₂ → ℝ), prob.IsStep2Feasible v₁Curr eps v₂ → epsCurr ≤ eps

/-- Explicit definitional formula for `BilinearSOSProblem.IsStep2Solution`. -/
theorem isStep2Solution_def {n n₁ n₂ nc : ℕ} (prob : BilinearSOSProblem n n₁ n₂ nc)
    (v₁Curr : Fin n₁ → ℝ) (epsCurr : ℝ) (v₂Curr : Fin n₂ → ℝ) :
    prob.IsStep2Solution v₁Curr epsCurr v₂Curr =
      (prob.IsStep2Feasible v₁Curr epsCurr v₂Curr ∧
      ∀ (eps : ℝ) (v₂ : Fin n₂ → ℝ), prob.IsStep2Feasible v₁Curr eps v₂ → epsCurr ≤ eps) := rfl

/-- Characterization of `BilinearSOSProblem.IsStep2Solution`. -/
@[grind =] theorem isStep2Solution_iff {n n₁ n₂ nc : ℕ} (prob : BilinearSOSProblem n n₁ n₂ nc)
    (v₁Curr : Fin n₁ → ℝ) (epsCurr : ℝ) (v₂Curr : Fin n₂ → ℝ) :
    prob.IsStep2Solution v₁Curr epsCurr v₂Curr ↔
      prob.IsStep2Feasible v₁Curr epsCurr v₂Curr ∧
      ∀ (eps : ℝ) (v₂ : Fin n₂ → ℝ), prob.IsStep2Feasible v₁Curr eps v₂ → epsCurr ≤ eps :=
  Iff.rfl

/-- Every feasible pair `(v₁, v₂)` induces a Step-2 feasible pair `(0, v₂)`. -/
theorem IsFeasible.isStep2Feasible_zero {n n₁ n₂ nc : ℕ} {prob : BilinearSOSProblem n n₁ n₂ nc}
    {v₁ : Fin n₁ → ℝ} {v₂ : Fin n₂ → ℝ} (h : prob.IsFeasible v₁ v₂) :
    prob.IsStep2Feasible v₁ 0 v₂ := by
  intro c
  simpa using h c

/-- Any Step-2 feasible pair `(eps, v₂)` with `eps ≤ 0` satisfies `prob.IsFeasible v₁ v₂`. -/
theorem IsStep2Feasible.isFeasible_of_nonpos {n n₁ n₂ nc : ℕ}
    {prob : BilinearSOSProblem n n₁ n₂ nc} {v₁ : Fin n₁ → ℝ} {eps : ℝ} {v₂ : Fin n₂ → ℝ}
    (h : prob.IsStep2Feasible v₁ eps v₂) (heps : eps ≤ 0) :
    prob.IsFeasible v₁ v₂ := by
  intro c
  have hneg : IsSumSq (MvPolynomial.C (-eps) * prob.s v₁ c) := by
    have hc : IsSumSq (MvPolynomial.C (-eps) : MvPolynomial (Fin n) ℝ) :=
      (show (MvPolynomial.C (-eps) : MvPolynomial (Fin n) ℝ) =
        MvPolynomial.C (Real.sqrt (-eps)) ^ 2 by
        rw [← map_pow, Real.sq_sqrt (neg_nonneg.mpr heps)]) ▸ (IsSquare.sq _).isSumSq
    exact hc.mul (prob.hs_sos v₁ c)
  have hrew : prob.f₁ v₁ v₂ c =
      (prob.f₁ v₁ v₂ c + MvPolynomial.C eps * prob.s v₁ c) +
        MvPolynomial.C (-eps) * prob.s v₁ c := by
    rw [map_neg]
    ring
  rw [hrew]
  exact (h c).add hneg

end BilinearSOSProblem

/-- Sequence of iterates `(v₁^(k), v₂^(k), ε^(k))` generated by the alternating bilinear SOS
algorithm (Section 6.1) starting from an initial feasible pair `(v₁^(0), v₂^(0))`. -/
structure AlternatingSequence {n n₁ n₂ nc : ℕ} (prob : BilinearSOSProblem n n₁ n₂ nc) where
  /-- First decision block iterates `v₁^(k)`. -/
  v₁ : ℕ → Fin n₁ → ℝ
  /-- Second decision block iterates `v₂^(k)`. -/
  v₂ : ℕ → Fin n₂ → ℝ
  /-- Step-2 slack values `ε^(k)` (`k ≥ 1`). -/
  eps : ℕ → ℝ
  /-- Initial joint feasibility of `(v₁^(0), v₂^(0))`. -/
  hInit : prob.IsFeasible (v₁ 0) (v₂ 0)
  /-- Step 1 optimality at every iteration `k + 1`. -/
  hStep1 : ∀ k : ℕ, prob.IsStep1Solution (v₂ k) (v₁ (k + 1))
  /-- Step 2 optimality at every iteration `k + 1`. -/
  hStep2 : ∀ k : ℕ, prob.IsStep2Solution (v₁ (k + 1)) (eps (k + 1)) (v₂ (k + 1))

namespace AlternatingSequence

/-- At every iteration `k + 1`, the optimal Step-2 slack satisfies `ε^(k + 1) ≤ 0`. -/
theorem eps_nonpos {n n₁ n₂ nc : ℕ} {prob : BilinearSOSProblem n n₁ n₂ nc}
    (seq : AlternatingSequence prob) (k : ℕ) :
    seq.eps (k + 1) ≤ 0 :=
  (seq.hStep2 k).2 0 (seq.v₂ k) (seq.hStep1 k).1.isStep2Feasible_zero

/-- **Recursive feasibility step (Lemma 4, part 1)**: `(v₁^(k + 1), v₂^(k + 1))` is jointly
feasible for the bilinear SOS problem at every iteration `k + 1`. -/
theorem feasible_succ {n n₁ n₂ nc : ℕ} {prob : BilinearSOSProblem n n₁ n₂ nc}
    (seq : AlternatingSequence prob) (k : ℕ) :
    prob.IsFeasible (seq.v₁ (k + 1)) (seq.v₂ (k + 1)) :=
  (seq.hStep2 k).1.isFeasible_of_nonpos (seq.eps_nonpos k)

/-- **Recursive feasibility for all iterations (Lemma 4, part 2)**: `(v₁^(k), v₂^(k))` remains
jointly feasible for `prob` for all `k : ℕ`. -/
theorem feasible {n n₁ n₂ nc : ℕ} {prob : BilinearSOSProblem n n₁ n₂ nc}
    (seq : AlternatingSequence prob) :
    ∀ k : ℕ, prob.IsFeasible (seq.v₁ k) (seq.v₂ k)
  | 0 => seq.hInit
  | k + 1 => seq.feasible_succ k

/-- **One-step cost monotonicity (Lemma 4, part 3)**: `f₀(v₁^(k + 1)) ≤ f₀(v₁^(k))` for all
`k : ℕ`. -/
theorem cost_succ_le {n n₁ n₂ nc : ℕ} {prob : BilinearSOSProblem n n₁ n₂ nc}
    (seq : AlternatingSequence prob) (k : ℕ) :
    prob.f₀ (seq.v₁ (k + 1)) ≤ prob.f₀ (seq.v₁ k) :=
  (seq.hStep1 k).2 (seq.v₁ k) (seq.feasible k)

/-- **Global cost monotonicity (Lemma 4, part 4)**: the cost sequence `k ↦ f₀(v₁^(k))` is
antitone (non-increasing) along the alternating algorithm. -/
theorem antitone_cost {n n₁ n₂ nc : ℕ} {prob : BilinearSOSProblem n n₁ n₂ nc}
    (seq : AlternatingSequence prob) :
    Antitone (fun k : ℕ ↦ prob.f₀ (seq.v₁ k)) :=
  antitone_nat_of_succ_le seq.cost_succ_le

end AlternatingSequence

end Alternating

/-! ### Main algorithm on an operating region (Section 6.2) -/

section MainAlgorithm

/-- Compact operating region `X_op = {x : EuclideanSpace ℝ (Fin n) | polyEval r x ≤ 0}`
(Eq. (34)). -/
@[expose] def operatingRegion {n : ℕ} (r : MvPolynomial (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | polyEval r x ≤ 0}

/-- Explicit definitional formula for `operatingRegion`. -/
theorem operatingRegion_def {n : ℕ} (r : MvPolynomial (Fin n) ℝ) :
    operatingRegion r = {x | polyEval r x ≤ 0} := rfl

/-- Membership characterization for `operatingRegion`. -/
@[simp, grind =] theorem mem_operatingRegion_iff {n : ℕ} {r : MvPolynomial (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ operatingRegion r ↔ polyEval r x ≤ 0 := Iff.rfl

/-- Operating-region SOS program from Section 6.2, extending `UnifiedSOSProgram` with the
operating-region defining polynomial `r(x)`. -/
@[ext] structure OperatingRegionSOSProgram (n m t d k : ℕ)
    extends UnifiedSOSProgram n m t d k where
  /-- Operating-region defining polynomial `r(x)` with `X_op = {x | r(x) ≤ 0}`. -/
  r : MvPolynomial (Fin n) ℝ

namespace OperatingRegionSOSProgram

/-- Joint feasibility predicate for the operating-region SOS constraints in Section 6.2. -/
@[expose] def Feasible {n m t d k : ℕ} (prog : OperatingRegionSOSProgram n m t d k)
    (v : Fin k → ℝ) (V s₁ s₂ : MvPolynomial (Fin n) ℝ)
    (s₃ s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ)
    (p : Fin m → MvPolynomial (Fin n) ℝ) : Prop :=
  IsSumSq (-∑ i, MvPolynomial.pderiv i V *
    (s₁ * prog.sys.f i + ∑ j, prog.sys.G i j * p j) - prog.l ^ 2 + s₂ * prog.r) ∧
  (∀ i : Fin t,
    IsSumSq (-∑ q, MvPolynomial.pderiv q (prog.barrierPoly v i) *
      (s₁ * prog.sys.f q + ∑ j, prog.sys.G q j * p j) -
      pTop i * prog.barrierPoly v i + s₃ i * prog.r)) ∧
  (∀ i : Fin t, IsSumSq (prog.barrierPoly v i - s₄ i * prog.w i)) ∧
  IsSumSq (s₁ - MvPolynomial.C prog.ε₁) ∧
  IsSumSq s₂ ∧
  (∀ i : Fin t, IsSumSq (s₃ i)) ∧
  (∀ i : Fin t, IsSumSq (s₄ i)) ∧
  IsSumSq V ∧
  polyEval V prog.xStar = 0

/-- Explicit definitional formula for `OperatingRegionSOSProgram.Feasible`. -/
theorem feasible_def {n m t d k : ℕ} (prog : OperatingRegionSOSProgram n m t d k)
    (v : Fin k → ℝ) (V s₁ s₂ : MvPolynomial (Fin n) ℝ)
    (s₃ s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ)
    (p : Fin m → MvPolynomial (Fin n) ℝ) :
    prog.Feasible v V s₁ s₂ s₃ s₄ pTop p =
      (IsSumSq (-∑ i, MvPolynomial.pderiv i V *
        (s₁ * prog.sys.f i + ∑ j, prog.sys.G i j * p j) - prog.l ^ 2 + s₂ * prog.r) ∧
      (∀ i : Fin t,
        IsSumSq (-∑ q, MvPolynomial.pderiv q (prog.barrierPoly v i) *
          (s₁ * prog.sys.f q + ∑ j, prog.sys.G q j * p j) -
          pTop i * prog.barrierPoly v i + s₃ i * prog.r)) ∧
      (∀ i : Fin t, IsSumSq (prog.barrierPoly v i - s₄ i * prog.w i)) ∧
      IsSumSq (s₁ - MvPolynomial.C prog.ε₁) ∧
      IsSumSq s₂ ∧
      (∀ i : Fin t, IsSumSq (s₃ i)) ∧
      (∀ i : Fin t, IsSumSq (s₄ i)) ∧
      IsSumSq V ∧
      polyEval V prog.xStar = 0) := rfl

/-- Any feasible solution of `OperatingRegionSOSProgram` enforces strict Lyapunov decrease on
`operatingRegion prog.r \ {prog.xStar}` when `prog.l` vanishes only at `prog.xStar`. -/
theorem Feasible.clf_dissipation_on {n m t d k : ℕ}
    {prog : OperatingRegionSOSProgram n m t d k} {v : Fin k → ℝ}
    {V s₁ s₂ : MvPolynomial (Fin n) ℝ} {s₃ s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ}
    {p : Fin m → MvPolynomial (Fin n) ℝ}
    (h : prog.Feasible v V s₁ s₂ s₃ s₄ pTop p)
    (hl_ne : ∀ x, x ≠ prog.xStar → polyEval prog.l x ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx_op : x ∈ operatingRegion prog.r) (hx : x ≠ prog.xStar) :
    fderiv ℝ (polyEval V) x (prog.sys.closedLoop (rationalController s₁ p) x) < 0 := by
  have hs₁_pos : 0 < polyEval s₁ x := by
    have hev := polyEval_nonneg_of_isSumSq h.2.2.2.1 x
    simp only [polyEval_apply] at hev ⊢
    simp only [map_sub, eval_C] at hev
    linarith [prog.hε₁]
  have hev := polyEval_nonneg_of_isSumSq h.1 x
  simp only [polyEval_apply] at hev
  simp only [map_add, map_sub, map_neg, map_sum, map_mul, map_pow] at hev
  have hs₂r_nonpos : MvPolynomial.eval x s₂ * MvPolynomial.eval x prog.r ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (polyEval_nonneg_of_isSumSq h.2.2.2.2.1 x) hx_op
  have hl_pos : 0 < (MvPolynomial.eval x prog.l) ^ 2 := pow_two_pos_of_ne_zero (hl_ne x hx)
  have hprod :
      polyEval s₁ x *
        fderiv ℝ (polyEval V) x (prog.sys.closedLoop (rationalController s₁ p) x) < 0 := by
    rw [fderiv_polyEval_apply]
    have hclear :
        polyEval s₁ x *
          ∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i V) *
            (prog.sys.closedLoop (rationalController s₁ p) x) i =
        ∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i V) *
          (MvPolynomial.eval x s₁ * MvPolynomial.eval x (prog.sys.f i) +
            ∑ j : Fin m, MvPolynomial.eval x (prog.sys.G i j) * MvPolynomial.eval x (p j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show polyEval s₁ x * (MvPolynomial.eval x (MvPolynomial.pderiv i V) *
          (prog.sys.closedLoop (rationalController s₁ p) x) i) =
        MvPolynomial.eval x (MvPolynomial.pderiv i V) *
          (polyEval s₁ x * (prog.sys.closedLoop (rationalController s₁ p) x) i) by ring]
      rw [polyEval_s₁_mul_closedLoop_rationalController prog.sys s₁ p hs₁_pos.ne' i]
      simp only [polyEval_apply]
    rw [hclear]
    linarith
  exact neg_of_mul_neg_right hprod hs₁_pos.le

/-- Any feasible solution of `OperatingRegionSOSProgram` renders each barrier sublevel set
`barrierSublevelSet (prog.barrierPoly v i)` forward invariant on `operatingRegion prog.r`. -/
theorem Feasible.isForwardInvariantOn_barrierSublevelSet {n m t d k : ℕ}
    {prog : OperatingRegionSOSProgram n m t d k} {v : Fin k → ℝ}
    {V s₁ s₂ : MvPolynomial (Fin n) ℝ} {s₃ s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ}
    {p : Fin m → MvPolynomial (Fin n) ℝ}
    (h : prog.Feasible v V s₁ s₂ s₃ s₄ pTop p) (i : Fin t) :
    ODE.IsForwardInvariantOn (prog.sys.closedLoop (rationalController s₁ p))
      (operatingRegion prog.r) (barrierSublevelSet (prog.barrierPoly v i)) := by
  intro x₀ hx₀ x hx T hT
  by_contra hnot
  rw [mem_barrierSublevelSet_iff, not_le] at hnot
  have hcont_B : ContinuousOn (polyEval (prog.barrierPoly v i) ∘ x) (Icc 0 T) :=
    (continuous_polyEval _).comp_continuousOn (hx.continuousOn.mono Icc_subset_Ici_self)
  let A : Set ℝ := {s ∈ Icc 0 T | polyEval (prog.barrierPoly v i) (x s) ≤ 0}
  let tstar := sSup A
  have hA_bdd : BddAbove A := ⟨T, fun _ hs ↦ hs.1.2⟩
  have hA_ne : A.Nonempty := ⟨0, ⟨le_rfl, hT⟩, hx.apply_zero ▸ hx₀⟩
  have hA_closed : IsClosed A :=
    hcont_B.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hmem : tstar ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
  have hlt_T : tstar < T := lt_of_le_of_ne hmem.1.2 fun heq ↦ by linarith [heq ▸ hmem.2]
  have hpos : ∀ s ∈ Ioc tstar T, 0 < polyEval (prog.barrierPoly v i) (x s) := fun s hs ↦ by
    by_contra hnot'
    exact not_le_of_gt hs.1 (le_csSup hA_bdd ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hnot'⟩)
  have htstar_zero : polyEval (prog.barrierPoly v i) (x tstar) = 0 := by
    have hne : (𝓝[Ioc tstar T] tstar).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hlt_T]; infer_instance
    have hge : 0 ≤ polyEval (prog.barrierPoly v i) (x tstar) :=
      ge_of_tendsto ((hcont_B tstar hmem.1).mono fun s (hs : s ∈ Ioc tstar T) ↦
        ⟨hmem.1.1.trans hs.1.le, hs.2⟩) (eventually_nhdsWithin_of_forall fun s hs ↦ (hpos s hs).le)
    exact le_antisymm hmem.2 hge
  have hs₁_pos : ∀ z : EuclideanSpace ℝ (Fin n), 0 < polyEval s₁ z := fun z ↦ by
    have hev := polyEval_nonneg_of_isSumSq h.2.2.2.1 z
    simp only [polyEval_apply] at hev ⊢
    simp only [map_sub, eval_C] at hev
    linarith [prog.hε₁]
  let α : ℝ → ℝ := fun s ↦ -polyEval (pTop i) (x s) / polyEval s₁ (x s)
  have hα_cont : ContinuousOn α (Icc tstar T) := by
    refine ((continuous_polyEval (pTop i)).neg.comp_continuousOn
      (hx.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hmem.1.1)))).div
      ((continuous_polyEval s₁).comp_continuousOn
        (hx.continuousOn.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hmem.1.1))))
      fun s _ ↦ (hs₁_pos (x s)).ne'
  obtain ⟨zMax, _, hzMax⟩ := isCompact_Icc.exists_isMaxOn ⟨tstar, le_rfl, hlt_T.le⟩ hα_cont.norm
  let M : ℝ := max ‖α zMax‖ 0
  have hα_le : ∀ s ∈ Icc tstar T, α s ≤ M := fun s hs ↦
    (le_abs_self _).trans ((hzMax hs).trans (le_max_left _ _))
  have hderiv : ∀ s ∈ Ico tstar T,
      HasDerivWithinAt (polyEval (prog.barrierPoly v i) ∘ x)
        (fderiv ℝ (polyEval (prog.barrierPoly v i)) (x s)
          (prog.sys.closedLoop (rationalController s₁ p) (x s)))
        (Ici s) s := fun s hs ↦
    (hasFDerivAt_polyEval (prog.barrierPoly v i) (x s)).fderiv ▸
      (hasFDerivAt_polyEval (prog.barrierPoly v i) (x s)).comp_hasDerivWithinAt s
        (hx.hasDerivWithinAt_Ici (hmem.1.1.trans hs.1))
  have hgron : ∀ s ∈ Ico tstar T,
      fderiv ℝ (polyEval (prog.barrierPoly v i)) (x s)
        (prog.sys.closedLoop (rationalController s₁ p) (x s)) ≤
      -(-M) * polyEval (prog.barrierPoly v i) (x s) := by
    intro s hs
    have hs₁_s : 0 < polyEval s₁ (x s) := hs₁_pos (x s)
    have hev := polyEval_nonneg_of_isSumSq (h.2.1 i) (x s)
    simp only [polyEval_apply] at hev
    simp only [map_add, map_sub, map_neg, map_sum, map_mul] at hev
    have hs₃r : MvPolynomial.eval (x s) (s₃ i) * MvPolynomial.eval (x s) prog.r ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (polyEval_nonneg_of_isSumSq (h.2.2.2.2.2.1 i) (x s))
        (hx.mem_domain (hmem.1.1.trans hs.1))
    have hprod :
        polyEval s₁ (x s) *
          fderiv ℝ (polyEval (prog.barrierPoly v i)) (x s)
            (prog.sys.closedLoop (rationalController s₁ p) (x s)) ≤
        -polyEval (pTop i) (x s) * polyEval (prog.barrierPoly v i) (x s) := by
      rw [fderiv_polyEval_apply]
      have hclear :
          polyEval s₁ (x s) *
            ∑ q : Fin n, MvPolynomial.eval (x s) (MvPolynomial.pderiv q (prog.barrierPoly v i)) *
              (prog.sys.closedLoop (rationalController s₁ p) (x s)) q =
          ∑ q : Fin n, MvPolynomial.eval (x s) (MvPolynomial.pderiv q (prog.barrierPoly v i)) *
            (MvPolynomial.eval (x s) s₁ * MvPolynomial.eval (x s) (prog.sys.f q) +
              ∑ j : Fin m,
                MvPolynomial.eval (x s) (prog.sys.G q j) * MvPolynomial.eval (x s) (p j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [show polyEval s₁ (x s) *
            (MvPolynomial.eval (x s) (MvPolynomial.pderiv q (prog.barrierPoly v i)) *
              (prog.sys.closedLoop (rationalController s₁ p) (x s)) q) =
          MvPolynomial.eval (x s) (MvPolynomial.pderiv q (prog.barrierPoly v i)) *
            (polyEval s₁ (x s) * (prog.sys.closedLoop (rationalController s₁ p) (x s)) q) by ring]
        rw [polyEval_s₁_mul_closedLoop_rationalController prog.sys s₁ p hs₁_s.ne' q]
        simp only [polyEval_apply]
      rw [hclear]
      simp only [polyEval_apply]
      linarith
    have hdiv :
        fderiv ℝ (polyEval (prog.barrierPoly v i)) (x s)
          (prog.sys.closedLoop (rationalController s₁ p) (x s)) ≤
        α s * polyEval (prog.barrierPoly v i) (x s) := by
      have h1 := (le_div_iff₀' hs₁_s).mpr hprod
      have h2 : (-polyEval (pTop i) (x s) * polyEval (prog.barrierPoly v i) (x s)) /
          polyEval s₁ (x s) = α s * polyEval (prog.barrierPoly v i) (x s) := by
        dsimp [α]; ring
      linarith
    have hB_nonneg : 0 ≤ polyEval (prog.barrierPoly v i) (x s) := by
      rcases eq_or_lt_of_le hs.1 with rfl | hgt
      · exact htstar_zero.ge
      · exact (hpos s ⟨hgt, hs.2.le⟩).le
    have hmul := mul_le_mul_of_nonneg_right (hα_le s (Ico_subset_Icc_self hs)) hB_nonneg
    linarith
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := polyEval (prog.barrierPoly v i) ∘ x)
    (V' := fun s ↦ fderiv ℝ (polyEval (prog.barrierPoly v i)) (x s)
      (prog.sys.closedLoop (rationalController s₁ p) (x s)))
    (lam := -M) (hcont_B.mono (Icc_subset_Icc hmem.1.1 le_rfl)) hderiv hgron ⟨hlt_T.le, le_rfl⟩
  simp only [Function.comp_def, htstar_zero, zero_mul] at hle
  linarith

/-- Any feasible solution of `OperatingRegionSOSProgram` renders the intersection safe set
`multiBarrierSafeSet (prog.barrierPoly v)` forward invariant on `operatingRegion prog.r`. -/
theorem Feasible.isForwardInvariantOn_safeSet {n m t d k : ℕ}
    {prog : OperatingRegionSOSProgram n m t d k} {v : Fin k → ℝ}
    {V s₁ s₂ : MvPolynomial (Fin n) ℝ} {s₃ s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ}
    {p : Fin m → MvPolynomial (Fin n) ℝ}
    (h : prog.Feasible v V s₁ s₂ s₃ s₄ pTop p) :
    ODE.IsForwardInvariantOn (prog.sys.closedLoop (rationalController s₁ p))
      (operatingRegion prog.r) (multiBarrierSafeSet (prog.barrierPoly v)) :=
  ODE.isForwardInvariantOn_iInter fun i ↦ h.isForwardInvariantOn_barrierSublevelSet i

/-- Any feasible solution of `OperatingRegionSOSProgram` with boundary-positive `s₄` establishes
domain-relative safety `IsSafeOn` on `operatingRegion prog.r` with respect to
`multiBarrierSafeSet (prog.barrierPoly v)` and `allowableSet prog.w`. -/
theorem Feasible.isSafeOn {n m t d k : ℕ}
    {prog : OperatingRegionSOSProgram n m t d k} {v : Fin k → ℝ}
    {V s₁ s₂ : MvPolynomial (Fin n) ℝ} {s₃ s₄ pTop : Fin t → MvPolynomial (Fin n) ℝ}
    {p : Fin m → MvPolynomial (Fin n) ℝ}
    (h : prog.Feasible v V s₁ s₂ s₃ s₄ pTop p)
    (hs₄_pos : ∀ i x, polyEval (prog.barrierPoly v i) x = 0 → 0 < polyEval (s₄ i) x) :
    IsSafeOn (prog.sys.closedLoop (rationalController s₁ p)) (operatingRegion prog.r)
      (multiBarrierSafeSet (prog.barrierPoly v)) (allowableSet prog.w) :=
  ⟨h.isForwardInvariantOn_safeSet,
    multiBarrierSafeSet_subset_allowableSet fun i ↦
      barrierSublevelSet_subset_of_sos (h.2.2.2.2.2.2.1 i) (h.2.2.1 i) (hs₄_pos i)⟩

/-- Instantiation of `OperatingRegionSOSProgram` (given linear parameterizations of the Step-1
and Step-2 polynomial blocks) into `BilinearSOSProblem`, showing that the Main Algorithm in
Section 6.2 is an instance of the Alternating Algorithm in Section 6.1 and inherits recursive
feasibility and monotone cost decay from `AlternatingSequence`. -/
@[expose] noncomputable def toBilinearSOSProblem {n m t d k n₁ n₂ : ℕ}
    (prog : OperatingRegionSOSProgram n m t d k)
    (projV : (Fin n₁ → ℝ) → (Fin k → ℝ))
    (VMap : (Fin n₁ → ℝ) → MvPolynomial (Fin n) ℝ)
    (s₂Map : (Fin n₁ → ℝ) → MvPolynomial (Fin n) ℝ)
    (s₃Map : (Fin n₁ → ℝ) → Fin t → MvPolynomial (Fin n) ℝ)
    (s₄Map : (Fin n₁ → ℝ) → Fin t → MvPolynomial (Fin n) ℝ)
    (s₁Map : (Fin n₂ → ℝ) → MvPolynomial (Fin n) ℝ)
    (pMap : (Fin n₂ → ℝ) → Fin m → MvPolynomial (Fin n) ℝ)
    (pTopMap : (Fin n₂ → ℝ) → Fin t → MvPolynomial (Fin n) ℝ) :
    BilinearSOSProblem n n₁ n₂ (1 + t + t + 1 + 1 + t + t + 1) where
  f₀ v₁ := prog.cost (projV v₁)
  f₁ v₁ v₂ c :=
    match c with
    | ⟨0, _⟩ =>
        -∑ i, MvPolynomial.pderiv i (VMap v₁) *
          (s₁Map v₂ * prog.sys.f i + ∑ j, prog.sys.G i j * pMap v₂ j) -
        prog.l ^ 2 + s₂Map v₁ * prog.r
    | ⟨idx + 1, _⟩ =>
        if h1 : idx < t then
          (let i : Fin t := ⟨idx, h1⟩;
          -∑ q, MvPolynomial.pderiv q (prog.barrierPoly (projV v₁) i) *
            (s₁Map v₂ * prog.sys.f q + ∑ j, prog.sys.G q j * pMap v₂ j) -
            pTopMap v₂ i * prog.barrierPoly (projV v₁) i + s₃Map v₁ i * prog.r)
        else
          if h2 : idx - t < t then
            (let i : Fin t := ⟨idx - t, h2⟩;
            prog.barrierPoly (projV v₁) i - s₄Map v₁ i * prog.w i)
          else
            (if idx = 2 * t then
              s₁Map v₂ - MvPolynomial.C prog.ε₁
            else if idx = 2 * t + 1 then
              s₂Map v₁
            else
              if h3 : idx - (2 * t + 2) < t then
                s₃Map v₁ ⟨idx - (2 * t + 2), h3⟩
              else
                if h4 : idx - (3 * t + 2) < t then
                  s₄Map v₁ ⟨idx - (3 * t + 2), h4⟩
                else
                  VMap v₁)
  s _ c :=
    match c with
    | ⟨0, _⟩ => 0
    | ⟨idx + 1, _⟩ => if idx < t then 1 else 0
  hs_sos _ c := by
    rcases c with ⟨_ | idx, _⟩
    · exact IsSumSq.zero
    · dsimp only
      split_ifs
      · exact IsSumSq.one
      · exact IsSumSq.zero

/-- Joint feasibility of `prog.toBilinearSOSProblem` together with
`polyEval (VMap v₁) prog.xStar = 0` is equivalent to `prog.Feasible` at `projV v₁`. -/
theorem isFeasible_toBilinearSOSProblem_iff {n m t d k n₁ n₂ : ℕ}
    (prog : OperatingRegionSOSProgram n m t d k)
    (projV : (Fin n₁ → ℝ) → (Fin k → ℝ))
    (VMap : (Fin n₁ → ℝ) → MvPolynomial (Fin n) ℝ)
    (s₂Map : (Fin n₁ → ℝ) → MvPolynomial (Fin n) ℝ)
    (s₃Map : (Fin n₁ → ℝ) → Fin t → MvPolynomial (Fin n) ℝ)
    (s₄Map : (Fin n₁ → ℝ) → Fin t → MvPolynomial (Fin n) ℝ)
    (s₁Map : (Fin n₂ → ℝ) → MvPolynomial (Fin n) ℝ)
    (pMap : (Fin n₂ → ℝ) → Fin m → MvPolynomial (Fin n) ℝ)
    (pTopMap : (Fin n₂ → ℝ) → Fin t → MvPolynomial (Fin n) ℝ)
    (v₁ : Fin n₁ → ℝ) (v₂ : Fin n₂ → ℝ) :
    (prog.toBilinearSOSProblem projV VMap s₂Map s₃Map s₄Map s₁Map pMap pTopMap).IsFeasible v₁ v₂ ∧
      polyEval (VMap v₁) prog.xStar = 0 ↔
      prog.Feasible (projV v₁) (VMap v₁) (s₁Map v₂) (s₂Map v₁) (s₃Map v₁) (s₄Map v₁)
        (pTopMap v₂) (pMap v₂) := by
  constructor
  · rintro ⟨hF, hV0⟩
    refine ⟨hF ⟨0, by omega⟩, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, hV0⟩
    · have hc := hF ⟨i.1 + 1, by omega⟩
      dsimp only [toBilinearSOSProblem] at hc
      rw [dite_eq_left i.isLt] at hc
      exact hc
    · have hc := hF ⟨t + i.1 + 1, by omega⟩
      dsimp only [toBilinearSOSProblem] at hc
      have h1 : ¬ (t + i.1 < t) := by omega
      have h2 : t + i.1 - t < t := by omega
      rw [dite_eq_right h1, dite_eq_left h2] at hc
      have hi : (⟨t + i.1 - t, h2⟩ : Fin t) = i := Fin.ext (by dsimp; omega)
      rwa [hi] at hc
    · have hc := hF ⟨2 * t + 1, by omega⟩
      dsimp only [toBilinearSOSProblem] at hc
      have h1 : ¬ (2 * t < t) := by omega
      have h2 : ¬ (2 * t - t < t) := by omega
      rwa [dite_eq_right h1, dite_eq_right h2, ite_eq_left rfl] at hc
    · have hc := hF ⟨2 * t + 2, by omega⟩
      dsimp only [toBilinearSOSProblem] at hc
      have h1 : ¬ (2 * t + 1 < t) := by omega
      have h2 : ¬ (2 * t + 1 - t < t) := by omega
      have h3 : 2 * t + 1 ≠ 2 * t := by omega
      rwa [dite_eq_right h1, dite_eq_right h2, ite_eq_right h3, ite_eq_left rfl] at hc
    · have hc := hF ⟨2 * t + 2 + i.1 + 1, by omega⟩
      dsimp only [toBilinearSOSProblem] at hc
      have h1 : ¬ (2 * t + 2 + i.1 < t) := by omega
      have h2 : ¬ (2 * t + 2 + i.1 - t < t) := by omega
      have h3 : 2 * t + 2 + i.1 ≠ 2 * t := by omega
      have h4 : 2 * t + 2 + i.1 ≠ 2 * t + 1 := by omega
      have h5 : 2 * t + 2 + i.1 - (2 * t + 2) < t := by omega
      rw [dite_eq_right h1, dite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
        dite_eq_left h5] at hc
      have hi : (⟨2 * t + 2 + i.1 - (2 * t + 2), h5⟩ : Fin t) = i :=
        Fin.ext (by dsimp; omega)
      rwa [hi] at hc
    · have hc := hF ⟨3 * t + 2 + i.1 + 1, by omega⟩
      dsimp only [toBilinearSOSProblem] at hc
      have h1 : ¬ (3 * t + 2 + i.1 < t) := by omega
      have h2 : ¬ (3 * t + 2 + i.1 - t < t) := by omega
      have h3 : 3 * t + 2 + i.1 ≠ 2 * t := by omega
      have h4 : 3 * t + 2 + i.1 ≠ 2 * t + 1 := by omega
      have h5 : ¬ (3 * t + 2 + i.1 - (2 * t + 2) < t) := by omega
      have h6 : 3 * t + 2 + i.1 - (3 * t + 2) < t := by omega
      rw [dite_eq_right h1, dite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
        dite_eq_right h5, dite_eq_left h6] at hc
      have hi : (⟨3 * t + 2 + i.1 - (3 * t + 2), h6⟩ : Fin t) = i :=
        Fin.ext (by dsimp; omega)
      rwa [hi] at hc
    · have hc := hF ⟨4 * t + 3, by omega⟩
      dsimp only [toBilinearSOSProblem] at hc
      have h1 : ¬ (4 * t + 2 < t) := by omega
      have h2 : ¬ (4 * t + 2 - t < t) := by omega
      have h3 : 4 * t + 2 ≠ 2 * t := by omega
      have h4 : 4 * t + 2 ≠ 2 * t + 1 := by omega
      have h5 : ¬ (4 * t + 2 - (2 * t + 2) < t) := by omega
      have h6 : ¬ (4 * t + 2 - (3 * t + 2) < t) := by omega
      rwa [dite_eq_right h1, dite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
        dite_eq_right h5, dite_eq_right h6] at hc
  · intro hP
    refine ⟨fun c ↦ ?_, hP.2.2.2.2.2.2.2.2⟩
    rcases c with ⟨_ | idx, hlt⟩
    · exact hP.1
    · dsimp only [toBilinearSOSProblem]
      split_ifs with h1 h2 h3 h4 h5 h6
      · exact hP.2.1 ⟨idx, h1⟩
      · exact hP.2.2.1 ⟨idx - t, h2⟩
      · exact hP.2.2.2.1
      · exact hP.2.2.2.2.1
      · exact hP.2.2.2.2.2.1 ⟨idx - (2 * t + 2), h5⟩
      · exact hP.2.2.2.2.2.2.1 ⟨idx - (3 * t + 2), h6⟩
      · exact hP.2.2.2.2.2.2.2.1

end OperatingRegionSOSProgram

end MainAlgorithm

/-! ### DC/AC power converter simulation benchmark (Section 7) -/

section Simulation

/-- First allowable-set polynomial `w₁(x) = (x₀ + 0.3)² + (x₁ / 20)² + (x₂ / 20)² - 0.5²` encoding
the DC voltage constraint in Section 7 (Eq. (37)). -/
@[expose] noncomputable def dcAcAllowableW1 : MvPolynomial (Fin 3) ℝ :=
  (X 0 + C 0.3) ^ 2 + (C (1 / 20) * X 1) ^ 2 + (C (1 / 20) * X 2) ^ 2 - C (0.5 ^ 2)

/-- Second allowable-set polynomial `w₂(x) = (x₀ / 20)² + x₁² + x₂² - 1.2²` encoding the AC
current constraint in Section 7 (Eq. (37)). -/
@[expose] noncomputable def dcAcAllowableW2 : MvPolynomial (Fin 3) ℝ :=
  (C (1 / 20) * X 0) ^ 2 + X 1 ^ 2 + X 2 ^ 2 - C (1.2 ^ 2)

/-- Allowable-set polynomial pair `w = ![dcAcAllowableW1, dcAcAllowableW2]` for the DC/AC power
converter simulation benchmark (Eq. (37)). -/
@[expose] noncomputable def dcAcAllowablePoly : Fin 2 → MvPolynomial (Fin 3) ℝ :=
  ![dcAcAllowableW1, dcAcAllowableW2]

/-- Operating-region polynomial `r(x) = (x₀ / 0.8)² + (x₁ / 1.2)² + (x₂ / 1.2)² - 1.8` in
Section 7 (Eq. (38)). -/
@[expose] noncomputable def dcAcOperatingRegionPoly : MvPolynomial (Fin 3) ℝ :=
  (C (1 / 0.8) * X 0) ^ 2 + (C (1 / 1.2) * X 1) ^ 2 + (C (1 / 1.2) * X 2) ^ 2 - C 1.8

/-- Predefined CBF center points `x_{c,i} = (-0.3, 0, 0)ᵀ` for `i : Fin 2` in Section 7. -/
@[expose] noncomputable def dcAcCenterPoint : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
  fun _ ↦ WithLp.toLp 2 ![-0.3, 0, 0]

/-- Predefined CBF center values `B_{c,i} = -10` for `i : Fin 2` in Section 7. -/
@[expose] def dcAcCenterValue : Fin 2 → ℝ := fun _ ↦ -10

/-- Evaluation formula for `dcAcAllowableW1`. -/
theorem polyEval_dcAcAllowableW1 (x : EuclideanSpace ℝ (Fin 3)) :
    polyEval dcAcAllowableW1 x =
      (x 0 + 0.3) ^ 2 + (x 1 / 20) ^ 2 + (x 2 / 20) ^ 2 - 0.5 ^ 2 := by
  simp [polyEval_apply, dcAcAllowableW1, div_eq_inv_mul]

/-- Evaluation formula for `dcAcAllowableW2`. -/
theorem polyEval_dcAcAllowableW2 (x : EuclideanSpace ℝ (Fin 3)) :
    polyEval dcAcAllowableW2 x =
      (x 0 / 20) ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1.2 ^ 2 := by
  simp [polyEval_apply, dcAcAllowableW2, div_eq_inv_mul]

/-- Evaluation formula for `dcAcOperatingRegionPoly`. -/
theorem polyEval_dcAcOperatingRegionPoly (x : EuclideanSpace ℝ (Fin 3)) :
    polyEval dcAcOperatingRegionPoly x =
      (x 0 / 0.8) ^ 2 + (x 1 / 1.2) ^ 2 + (x 2 / 1.2) ^ 2 - 1.8 := by
  simp [polyEval_apply, dcAcOperatingRegionPoly, div_eq_inv_mul]

/-- The allowable set `allowableSet dcAcAllowablePoly` of the DC/AC power converter benchmark is
compact (verifying Assumption 2 on the simulation example). -/
theorem isCompact_dcAcAllowableSet :
    IsCompact (allowableSet dcAcAllowablePoly) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_allowableSet dcAcAllowablePoly) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨3, fun x hx ↦ ?_⟩
  have hw1 : polyEval dcAcAllowableW1 x ≤ 0 := by
    simpa [dcAcAllowablePoly] using hx 0
  have hw2 : polyEval dcAcAllowableW2 x ≤ 0 := by
    simpa [dcAcAllowablePoly] using hx 1
  rw [polyEval_dcAcAllowableW1] at hw1
  rw [polyEval_dcAcAllowableW2] at hw2
  have hx0_sq : (x 0 + 0.3) ^ 2 ≤ 0.25 := by nlinarith [sq_nonneg (x 1 / 20), sq_nonneg (x 2 / 20)]
  have hx12_sq : x 1 ^ 2 + x 2 ^ 2 ≤ 1.44 := by nlinarith [sq_nonneg (x 0 / 20)]
  have hx0_abs : |x 0 + 0.3| ≤ 0.5 := by
    have h1 := Real.sqrt_le_sqrt hx0_sq
    rw [Real.sqrt_sq_eq_abs] at h1
    have h2 : Real.sqrt 0.25 = 0.5 := by
      rw [show (0.25 : ℝ) = 0.5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hx0_bound : x 0 ^ 2 ≤ 1 := by
    have hlo : -0.8 ≤ x 0 := by linarith [(abs_le.mp hx0_abs).1]
    have hhi : x 0 ≤ 0.2 := by linarith [(abs_le.mp hx0_abs).2]
    nlinarith
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 9 := by linarith
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact (Real.sqrt_le_sqrt hsum).trans_eq h9

/-- Every allowable state of the DC/AC power converter benchmark satisfies
`(x₀ / 0.8)² + (x₁ / 1.2)² + (x₂ / 1.2)² ≤ 2.0`, i.e.,
`polyEval dcAcOperatingRegionPoly x ≤ 0.2` (the corrected circumscribing ellipsoid around the
allowable cylinder in Section 7, Eq. (38); see `README.md` `## Formalization Notes`). -/
theorem dcAcAllowableSet_subset_ellipsoid :
    allowableSet dcAcAllowablePoly ⊆
      {x : EuclideanSpace ℝ (Fin 3) | polyEval dcAcOperatingRegionPoly x ≤ 0.2} := by
  intro x hx
  have hw1 : polyEval dcAcAllowableW1 x ≤ 0 := by
    simpa [dcAcAllowablePoly] using hx 0
  have hw2 : polyEval dcAcAllowableW2 x ≤ 0 := by
    simpa [dcAcAllowablePoly] using hx 1
  rw [polyEval_dcAcAllowableW1] at hw1
  rw [polyEval_dcAcAllowableW2] at hw2
  have hx0_sq : (x 0 + 0.3) ^ 2 ≤ 0.25 := by nlinarith [sq_nonneg (x 1 / 20), sq_nonneg (x 2 / 20)]
  have hx12_sq : x 1 ^ 2 + x 2 ^ 2 ≤ 1.44 := by nlinarith [sq_nonneg (x 0 / 20)]
  have hx0_abs : |x 0 + 0.3| ≤ 0.5 := by
    have h1 := Real.sqrt_le_sqrt hx0_sq
    rw [Real.sqrt_sq_eq_abs] at h1
    have h2 : Real.sqrt 0.25 = 0.5 := by
      rw [show (0.25 : ℝ) = 0.5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hx0_lo : -0.8 ≤ x 0 := by linarith [(abs_le.mp hx0_abs).1]
  have hx0_hi : x 0 ≤ 0.2 := by linarith [(abs_le.mp hx0_abs).2]
  have hx0_sq_le : x 0 ^ 2 ≤ 0.64 := by nlinarith
  have hx0_div : (x 0 / 0.8) ^ 2 ≤ 1 := by
    rw [div_pow]
    norm_num
    linarith
  have hx12_div : (x 1 / 1.2) ^ 2 + (x 2 / 1.2) ^ 2 ≤ 1 := by
    rw [div_pow, div_pow]
    norm_num
    linarith
  rw [Set.mem_ofPred_eq, polyEval_dcAcOperatingRegionPoly]
  linarith

/-- The corner state `(-0.79, 1.19, 0)` belongs to `allowableSet dcAcAllowablePoly` yet lies
strictly outside `{x | polyEval dcAcOperatingRegionPoly x ≤ 0}`, showing that Eq. (38) in
Section 7 requires the constant `2.0` (`polyEval dcAcOperatingRegionPoly x ≤ 0.2`) rather than
`1.8` to contain the full allowable set. -/
theorem dcAcAllowableSet_not_subset_dcAcOperatingRegion :
    ¬ (allowableSet dcAcAllowablePoly ⊆ operatingRegion dcAcOperatingRegionPoly) := by
  intro hsub
  let xCorner : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-0.79, 1.19, 0]
  have hx0 : xCorner 0 = -0.79 := rfl
  have hx1 : xCorner 1 = 1.19 := rfl
  have hx2 : xCorner 2 = 0 := rfl
  have hx_mem : xCorner ∈ allowableSet dcAcAllowablePoly := by
    intro i
    fin_cases i
    · change polyEval dcAcAllowableW1 xCorner ≤ 0
      rw [polyEval_dcAcAllowableW1, hx0, hx1, hx2]
      norm_num
    · change polyEval dcAcAllowableW2 xCorner ≤ 0
      rw [polyEval_dcAcAllowableW2, hx0, hx1, hx2]
      norm_num
  have hrop := hsub hx_mem
  rw [mem_operatingRegion_iff, polyEval_dcAcOperatingRegionPoly, hx0, hx1, hx2] at hrop
  norm_num at hrop

end Simulation

/-! ### Non-vacuity witnesses for Sections 6.1 and 6.2 -/

section Witnesses

open Optimization.SumOfSquares

private lemma isSumSq_C_nonneg_aa {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    IsSumSq (MvPolynomial.C r : MvPolynomial (Fin n) ℝ) :=
  (show (MvPolynomial.C r : MvPolynomial (Fin n) ℝ) = MvPolynomial.C (Real.sqrt r) ^ 2 by
    rw [← map_pow, Real.sq_sqrt hr]) ▸ (IsSquare.sq _).isSumSq

private lemma linQuad_sos_bounds {c e : ℝ}
    (h : IsSumSq (MvPolynomial.C c * ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + 1) +
      MvPolynomial.C e * 1)) :
    0 ≤ c ∧ 0 ≤ c + e := by
  have heval : ∀ r : ℝ, 0 ≤ c * (r ^ 2 + 1) + e := fun r ↦ by
    have hev := polyEval_nonneg_of_isSumSq h (WithLp.toLp 2 ![r, 0])
    simp only [polyEval_apply, map_add, map_mul, map_pow, map_one, eval_C, eval_X,
      mul_one] at hev
    exact hev
  have hc_nonneg : 0 ≤ c := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((e + 1) / (-c)))
    have hN1 : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
    have hNe : (e + 1) / (-c) < N := lt_of_le_of_lt (le_max_right _ _) hN
    have hNegC : 0 < -c := neg_pos.mpr hlt
    have hmul1 : e + 1 < (N : ℝ) * (-c) := (div_lt_iff₀ hNegC).mp hNe
    have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 + 1 := by nlinarith
    have hmul2 : (-c) * (N : ℝ) ≤ (-c) * ((N : ℝ) ^ 2 + 1) :=
      mul_le_mul_of_nonneg_left hN_sq hNegC.le
    linarith [heval N]
  have h0 := heval 0
  norm_num at h0
  exact ⟨hc_nonneg, h0⟩

private lemma quad_const_sos_ge_neg_one {v : ℝ}
    (h : IsSumSq (MvPolynomial.C (1 - v ^ 2) : MvPolynomial (Fin 2) ℝ)) :
    -1 ≤ v := by
  have hev := polyEval_nonneg_of_isSumSq h 0
  simp only [polyEval_apply, eval_C] at hev
  by_contra hlt
  rw [not_le] at hlt
  nlinarith

private noncomputable def altWitnessProb : BilinearSOSProblem 2 1 1 2 where
  f₀ v₁ := v₁ 0
  f₁ v₁ v₂ c := match c with
    | ⟨0, _⟩ => MvPolynomial.C (v₁ 0 - v₂ 0) * (X 0 ^ 2 + 1)
    | ⟨1, _⟩ => MvPolynomial.C (1 - v₂ 0 ^ 2)
  s _ c := match c with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 0
  hs_sos _ c := by
    fin_cases c
    · exact IsSumSq.one
    · exact IsSumSq.zero

private def altWitnessV₁ : ℕ → Fin 1 → ℝ
  | 0 => fun _ ↦ 1
  | k + 1 => fun _ ↦ if k = 0 then 0 else -1

private def altWitnessV₂ : ℕ → Fin 1 → ℝ
  | 0 => fun _ ↦ 0
  | _ + 1 => fun _ ↦ -1

private def altWitnessEps : ℕ → ℝ
  | 0 => 0
  | k + 1 => if k = 0 then -1 else 0

private lemma altWitnessInit : altWitnessProb.IsFeasible (altWitnessV₁ 0) (altWitnessV₂ 0) := by
  intro c
  fin_cases c
  · dsimp [altWitnessProb, altWitnessV₁, altWitnessV₂]
    simp only [sub_zero, map_one, one_mul]
    exact (IsSquare.sq (X 0)).isSumSq.add IsSumSq.one
  · dsimp [altWitnessProb, altWitnessV₂]
    have hrew : (1 : ℝ) - 0 ^ 2 = 1 := by norm_num
    rw [hrew, map_one]
    exact IsSumSq.one

private lemma altWitnessStep1 (k : ℕ) :
    altWitnessProb.IsStep1Solution (altWitnessV₂ k) (altWitnessV₁ (k + 1)) := by
  rcases k with _ | k
  · refine ⟨fun c ↦ ?_, fun v₁ hv₁ ↦ ?_⟩
    · fin_cases c
      · dsimp [altWitnessProb, altWitnessV₁, altWitnessV₂]
        simp only [sub_self, map_zero, zero_mul]
        exact IsSumSq.zero
      · dsimp [altWitnessProb, altWitnessV₂]
        have hrew : (1 : ℝ) - 0 ^ 2 = 1 := by norm_num
        rw [hrew, map_one]
        exact IsSumSq.one
    · have hb := linQuad_sos_bounds (c := v₁ 0 - 0) (e := 0) (by
        simpa [altWitnessProb, altWitnessV₂] using hv₁ ⟨0, by decide⟩)
      dsimp [altWitnessProb, altWitnessV₁]
      linarith [hb.1]
  · refine ⟨fun c ↦ ?_, fun v₁ hv₁ ↦ ?_⟩
    · fin_cases c
      · dsimp [altWitnessProb, altWitnessV₁, altWitnessV₂]
        simp only [sub_self, map_zero, zero_mul]
        exact IsSumSq.zero
      · dsimp [altWitnessProb, altWitnessV₂]
        have hrew : (1 : ℝ) - (-1) ^ 2 = 0 := by norm_num
        rw [hrew, map_zero]
        exact IsSumSq.zero
    · have hb := linQuad_sos_bounds (c := v₁ 0 - (-1)) (e := 0) (by
        simpa [altWitnessProb, altWitnessV₂] using hv₁ ⟨0, by decide⟩)
      dsimp [altWitnessProb, altWitnessV₁]
      linarith [hb.1]

private lemma altWitnessStep2 (k : ℕ) :
    altWitnessProb.IsStep2Solution (altWitnessV₁ (k + 1)) (altWitnessEps (k + 1))
      (altWitnessV₂ (k + 1)) := by
  rcases k with _ | k
  · refine ⟨fun c ↦ ?_, fun eps v₂ h2 ↦ ?_⟩
    · fin_cases c
      · dsimp [altWitnessProb, altWitnessV₁, altWitnessV₂, altWitnessEps]
        have hrew : MvPolynomial.C ((0 : ℝ) - (-1)) *
            ((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + 1) + MvPolynomial.C (-1) * 1 =
            X 0 ^ 2 := by
          simp only [sub_neg_eq_add, zero_add, map_one, one_mul, map_neg, mul_one]
          ring
        rw [hrew]
        exact (IsSquare.sq (X 0)).isSumSq
      · dsimp [altWitnessProb, altWitnessV₁, altWitnessV₂, altWitnessEps]
        have hrew : (1 : ℝ) - (-1) ^ 2 = 0 := by norm_num
        rw [hrew, map_zero, mul_zero, add_zero]
        exact IsSumSq.zero
    · have hb0 := linQuad_sos_bounds (c := 0 - v₂ 0) (e := eps) (by
        simpa [altWitnessProb, altWitnessV₁] using h2 ⟨0, by decide⟩)
      have hb1 := quad_const_sos_ge_neg_one (v := v₂ 0) (by
        simpa [altWitnessProb] using h2 ⟨1, by decide⟩)
      dsimp [altWitnessEps]
      linarith [hb0.2]
  · refine ⟨fun c ↦ ?_, fun eps v₂ h2 ↦ ?_⟩
    · fin_cases c
      · dsimp [altWitnessProb, altWitnessV₁, altWitnessV₂, altWitnessEps]
        simp only [sub_self, map_zero, zero_mul, add_zero]
        exact IsSumSq.zero
      · dsimp [altWitnessProb, altWitnessV₁, altWitnessV₂, altWitnessEps]
        have hrew : (1 : ℝ) - (-1) ^ 2 = 0 := by norm_num
        rw [hrew, map_zero, mul_zero, add_zero]
        exact IsSumSq.zero
    · have hb0 := linQuad_sos_bounds (c := -1 - v₂ 0) (e := eps) (by
        simpa [altWitnessProb, altWitnessV₁] using h2 ⟨0, by decide⟩)
      have hb1 := quad_const_sos_ge_neg_one (v := v₂ 0) (by
        simpa [altWitnessProb] using h2 ⟨1, by decide⟩)
      dsimp [altWitnessEps]
      linarith [hb0.2]

private noncomputable def altWitnessSeq : AlternatingSequence altWitnessProb where
  v₁ := altWitnessV₁
  v₂ := altWitnessV₂
  eps := altWitnessEps
  hInit := altWitnessInit
  hStep1 := altWitnessStep1
  hStep2 := altWitnessStep2

/-- Non-degenerate joint-hypothesis witness for `AlternatingSequence` (Lemma 4): constructs a
concrete `BilinearSOSProblem 2 1 1 2` and an alternating sequence `(v₁^(k), v₂^(k), ε^(k))`
exhibiting strict slack negativity `ε^(1) < 0` and two strict cost decreases
`f₀(v₁^(2)) < f₀(v₁^(1)) < f₀(v₁^(0))`. -/
theorem exists_alternatingSequence_witness :
    ∃ (prob : BilinearSOSProblem 2 1 1 2) (seq : AlternatingSequence prob),
      prob.IsFeasible (seq.v₁ 0) (seq.v₂ 0) ∧
      (∀ k, prob.IsStep1Solution (seq.v₂ k) (seq.v₁ (k + 1))) ∧
      (∀ k, prob.IsStep2Solution (seq.v₁ (k + 1)) (seq.eps (k + 1)) (seq.v₂ (k + 1))) ∧
      seq.eps 1 < 0 ∧
      prob.f₀ (seq.v₁ 1) < prob.f₀ (seq.v₁ 0) ∧
      prob.f₀ (seq.v₁ 2) < prob.f₀ (seq.v₁ 1) := by
  refine ⟨altWitnessProb, altWitnessSeq, altWitnessInit, altWitnessStep1, altWitnessStep2,
    ?_, ?_, ?_⟩
  · dsimp [altWitnessSeq, altWitnessEps]; norm_num
  · dsimp [altWitnessProb, altWitnessSeq, altWitnessV₁]; norm_num
  · dsimp [altWitnessProb, altWitnessSeq, altWitnessV₁]; norm_num

private def idx2Zero : BoundedDegreeIndex (Fin 2) 1 := ⟨0, by simp⟩

private noncomputable def idx2X0 : BoundedDegreeIndex (Fin 2) 1 := ⟨Finsupp.single 0 1, by simp⟩

private noncomputable def idx2X1 : BoundedDegreeIndex (Fin 2) 1 := ⟨Finsupp.single 1 1, by simp⟩

private lemma boundedDegreeIndex_fin2_one_eq (α : BoundedDegreeIndex (Fin 2) 1) :
    α = idx2Zero ∨ α = idx2X0 ∨ α = idx2X1 := by
  have hdeg : α.1 0 + α.1 1 ≤ 1 := by
    have h : α.1.degree ≤ 1 := α.2
    simp only [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, smul_eq_mul, mul_one] at h
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    exact h
  have h01 : α.1 0 ≤ 1 := by omega
  have h11 : α.1 1 ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h01 with h0 | h0 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h11 with h1 | h1
  · left; ext i; fin_cases i <;> simp [idx2Zero, h0, h1]
  · right; right; ext i; fin_cases i <;> simp [idx2X1, h0, h1]
  · right; left; ext i; fin_cases i <;> simp [idx2X0, h0, h1]
  · omega

private lemma univ_boundedDegreeIndex_fin2_one :
    (Finset.univ : Finset (BoundedDegreeIndex (Fin 2) 1)) =
      {idx2Zero, idx2X0, idx2X1} := by
  ext α
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact boundedDegreeIndex_fin2_one_eq α

private lemma idx2_ne : idx2Zero ≠ idx2X0 ∧ idx2Zero ≠ idx2X1 ∧ idx2X0 ≠ idx2X1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; have := DFunLike.congr_fun (congrArg Subtype.val h) 0; simp [idx2Zero, idx2X0] at this
  · intro h; have := DFunLike.congr_fun (congrArg Subtype.val h) 1; simp [idx2Zero, idx2X1] at this
  · intro h; have := DFunLike.congr_fun (congrArg Subtype.val h) 0; simp [idx2X0, idx2X1] at this

private noncomputable def idx2DiagQ₀ (c : ℝ) :
    Matrix (BoundedDegreeIndex (Fin 2) 1) (BoundedDegreeIndex (Fin 2) 1) ℝ :=
  Matrix.of fun α β ↦
    if α = β then (if α = idx2Zero then c else 1) else 0

private lemma gramPoly_idx2DiagQ₀ (c : ℝ) :
    gramPoly (idx2DiagQ₀ c) = (X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2 + MvPolynomial.C c := by
  classical
  rw [gramPoly_def]
  have hdiag : ∀ α : BoundedDegreeIndex (Fin 2) 1,
      (∑ β : BoundedDegreeIndex (Fin 2) 1,
        C (idx2DiagQ₀ c α β) * monomial (α.1 + β.1) 1) =
      C (idx2DiagQ₀ c α α) * monomial (α.1 + α.1) 1 := fun α ↦ by
    refine Finset.sum_eq_single α (fun β _ hβα ↦ ?_) (fun h ↦ absurd (Finset.mem_univ α) h)
    simp [idx2DiagQ₀, hβα.symm]
  simp_rw [hdiag, univ_boundedDegreeIndex_fin2_one]
  obtain ⟨h01, h02, h12⟩ := idx2_ne
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton]
  have hq0 : idx2DiagQ₀ c idx2Zero idx2Zero = c := by simp [idx2DiagQ₀]
  have hq1 : idx2DiagQ₀ c idx2X0 idx2X0 = 1 := by simp [idx2DiagQ₀, h01.symm]
  have hq2 : idx2DiagQ₀ c idx2X1 idx2X1 = 1 := by simp [idx2DiagQ₀, h02.symm]
  rw [hq0, hq1, hq2]
  have hm0 : monomial (idx2Zero.1 + idx2Zero.1) (1 : ℝ) = 1 := by
    simp [idx2Zero, monomial_zero']
  have hm1 : monomial (idx2X0.1 + idx2X0.1) (1 : ℝ) = X 0 ^ 2 := by
    simp [idx2X0, ← Finsupp.single_add, ← X_pow_eq_monomial]
  have hm2 : monomial (idx2X1.1 + idx2X1.1) (1 : ℝ) = X 1 ^ 2 := by
    simp [idx2X1, ← Finsupp.single_add, ← X_pow_eq_monomial]
  rw [hm0, hm1, hm2]
  simp only [map_one, mul_one]
  ring

private noncomputable def opWitnessSys : PolyControlSystem 2 1 where
  f i := match i with
    | ⟨0, _⟩ => -X 0 + X 1
    | ⟨1, _⟩ => -X 0
  G := Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => 1

private noncomputable def opWitnessProg : OperatingRegionSOSProgram 2 1 2 1 1 where
  sys := opWitnessSys
  xStar := 0
  l := X 0 ^ 2 + X 1 ^ 2
  w := ![X 0 ^ 2 + X 1 ^ 2 - 4, X 0 ^ 2 + X 1 ^ 2 - 9]
  ε₁ := 1 / 2
  hε₁ := by norm_num
  Q_B := ![{ Q₀ := idx2DiagQ₀ (-1), Qdir := 0 }, { Q₀ := idx2DiagQ₀ (-2), Qdir := 0 }]
  xCenter := fun _ ↦ 0
  bCenter := ![-1, -2]
  r := X 0 ^ 2 + X 1 ^ 2 - 4

private lemma opWitness_barrierPoly_zero :
    opWitnessProg.barrierPoly 0 0 = X 0 ^ 2 + X 1 ^ 2 - 1 := by
  change (opWitnessProg.Q_B 0).poly 0 = X 0 ^ 2 + X 1 ^ 2 - 1
  rw [LinearParamGramMatrix.poly_eq_add_sum]
  dsimp [opWitnessProg]
  simp only [zero_smul, Finset.sum_const_zero, add_zero, gramPoly_idx2DiagQ₀,
    map_neg, map_one]
  ring

private lemma opWitness_barrierPoly_one :
    opWitnessProg.barrierPoly 0 1 = X 0 ^ 2 + X 1 ^ 2 - 2 := by
  change (opWitnessProg.Q_B 1).poly 0 = X 0 ^ 2 + X 1 ^ 2 - 2
  rw [LinearParamGramMatrix.poly_eq_add_sum]
  dsimp [opWitnessProg]
  simp only [zero_smul, Finset.sum_const_zero, add_zero, gramPoly_idx2DiagQ₀,
    map_neg, map_ofNat]
  ring

private lemma opWitness_clf_sos :
    IsSumSq (-∑ i, MvPolynomial.pderiv i (((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ^ 2) *
      (1 * opWitnessProg.sys.f i + ∑ j, opWitnessProg.sys.G i j * (-X 1)) -
      opWitnessProg.l ^ 2 + 0 * opWitnessProg.r) := by
  have hp0 : MvPolynomial.pderiv 0 (((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ^ 2) =
      4 * X 0 * (X 0 ^ 2 + X 1 ^ 2) := by
    rw [MvPolynomial.pderiv_pow]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, map_add, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      mul_one, mul_zero, add_zero]
    ring
  have hp1 : MvPolynomial.pderiv 1 (((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ^ 2) =
      4 * X 1 * (X 0 ^ 2 + X 1 ^ 2) := by
    rw [MvPolynomial.pderiv_pow]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, map_add, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      mul_one, mul_zero, zero_add]
    ring
  have hrew : -∑ i, MvPolynomial.pderiv i (((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ^ 2) *
      (1 * opWitnessProg.sys.f i + ∑ j, opWitnessProg.sys.G i j * (-X 1)) -
      opWitnessProg.l ^ 2 + 0 * opWitnessProg.r =
      MvPolynomial.C 3 * (X 0 ^ 2 + X 1 ^ 2) ^ 2 := by
    rw [Fin.sum_univ_two, hp0, hp1]
    dsimp [opWitnessProg, opWitnessSys]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [map_ofNat C 3]
    ring
  rw [hrew]
  exact (isSumSq_C_nonneg_aa (by norm_num)).mul (IsSquare.sq (X 0 ^ 2 + X 1 ^ 2)).isSumSq

private lemma opWitness_cbf_sos (i : Fin 2) :
    IsSumSq (-∑ q, MvPolynomial.pderiv q (opWitnessProg.barrierPoly 0 i) *
      (1 * opWitnessProg.sys.f q + ∑ j, opWitnessProg.sys.G q j * (-X 1)) -
      2 * opWitnessProg.barrierPoly 0 i + (0 : Fin 2 → MvPolynomial (Fin 2) ℝ) i *
      opWitnessProg.r) := by
  have hp0_B : ∀ k : Fin 2, MvPolynomial.pderiv 0 (opWitnessProg.barrierPoly 0 k) = 2 * X 0 :=
    fun k ↦ by
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
      · rw [opWitness_barrierPoly_zero]
        simp [MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      · rw [opWitness_barrierPoly_one]
        simp [MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), ← map_ofNat C 2]
  have hp1_B : ∀ k : Fin 2, MvPolynomial.pderiv 1 (opWitnessProg.barrierPoly 0 k) = 2 * X 1 :=
    fun k ↦ by
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
      · rw [opWitness_barrierPoly_zero]
        simp [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      · rw [opWitness_barrierPoly_one]
        simp [MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), ← map_ofNat C 2]
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · have hrew : -∑ q, MvPolynomial.pderiv q (opWitnessProg.barrierPoly 0 0) *
        (1 * opWitnessProg.sys.f q + ∑ j, opWitnessProg.sys.G q j * (-X 1)) -
        2 * opWitnessProg.barrierPoly 0 0 + (0 : Fin 2 → MvPolynomial (Fin 2) ℝ) 0 *
        opWitnessProg.r = MvPolynomial.C 2 := by
      rw [Fin.sum_univ_two, hp0_B 0, hp1_B 0, opWitness_barrierPoly_zero]
      dsimp [opWitnessProg, opWitnessSys]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [map_ofNat C 2]
      ring
    rw [hrew]
    exact isSumSq_C_nonneg_aa (by norm_num)
  · have hrew : -∑ q, MvPolynomial.pderiv q (opWitnessProg.barrierPoly 0 1) *
        (1 * opWitnessProg.sys.f q + ∑ j, opWitnessProg.sys.G q j * (-X 1)) -
        2 * opWitnessProg.barrierPoly 0 1 + (0 : Fin 2 → MvPolynomial (Fin 2) ℝ) 1 *
        opWitnessProg.r = MvPolynomial.C 4 := by
      rw [Fin.sum_univ_two, hp0_B 1, hp1_B 1, opWitness_barrierPoly_one]
      dsimp [opWitnessProg, opWitnessSys]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rw [map_ofNat C 4]
      ring
    rw [hrew]
    exact isSumSq_C_nonneg_aa (by norm_num)

private lemma opWitness_w_sos (i : Fin 2) :
    IsSumSq (opWitnessProg.barrierPoly 0 i - 1 * opWitnessProg.w i) := by
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
  · have hrew : opWitnessProg.barrierPoly 0 0 - 1 * opWitnessProg.w 0 = MvPolynomial.C 3 := by
      rw [opWitness_barrierPoly_zero]
      dsimp [opWitnessProg]
      rw [map_ofNat C 3]
      ring
    rw [hrew]
    exact isSumSq_C_nonneg_aa (by norm_num)
  · have hrew : opWitnessProg.barrierPoly 0 1 - 1 * opWitnessProg.w 1 = MvPolynomial.C 7 := by
      rw [opWitness_barrierPoly_one]
      dsimp [opWitnessProg]
      rw [map_ofNat C 7]
      ring
    rw [hrew]
    exact isSumSq_C_nonneg_aa (by norm_num)

private lemma opWitness_feasible :
    opWitnessProg.Feasible 0 ((X 0 ^ 2 + X 1 ^ 2) ^ 2) 1 0 0 (fun _ ↦ 1) (fun _ ↦ 2)
      (fun _ ↦ -X 1) := by
  have hs₁_sos : IsSumSq ((1 : MvPolynomial (Fin 2) ℝ) - MvPolynomial.C opWitnessProg.ε₁) := by
    have hrew : (1 : MvPolynomial (Fin 2) ℝ) - MvPolynomial.C opWitnessProg.ε₁ =
        MvPolynomial.C (1 / 2 : ℝ) := by
      dsimp [opWitnessProg]
      rw [← map_one MvPolynomial.C, ← map_sub]
      norm_num
    rw [hrew]
    exact isSumSq_C_nonneg_aa (by norm_num)
  have hV_sos : IsSumSq (((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ^ 2) :=
    (IsSquare.sq (X 0 ^ 2 + X 1 ^ 2)).isSumSq
  have hV0 : polyEval (((X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ^ 2) opWitnessProg.xStar =
      0 := by
    simp [polyEval_apply, opWitnessProg]
  exact ⟨opWitness_clf_sos, opWitness_cbf_sos, opWitness_w_sos, hs₁_sos, IsSumSq.zero,
    fun _ ↦ IsSumSq.zero, fun _ ↦ IsSumSq.one, hV_sos, hV0⟩

/-- Non-degenerate joint-hypothesis witness for `OperatingRegionSOSProgram.Feasible`:
constructs a concrete 2-state, 1-input, 2-barrier operating-region SOS program `prog` with
distinct barrier polynomials `B₀ = x₀² + x₁² - 1` and `B₁ = x₀² + x₁² - 2`, verifying
`prog.Feasible`, `IsSafeOn`, `prog.barrierPoly v 0 ≠ prog.barrierPoly v 1`, and
`0 ∈ operatingRegion prog.r`. -/
theorem exists_operatingRegionSOSProgram_feasible_witness :
    ∃ (prog : OperatingRegionSOSProgram 2 1 2 1 1)
      (v : Fin 1 → ℝ) (V s₁ s₂ : MvPolynomial (Fin 2) ℝ)
      (s₃ s₄ pTop : Fin 2 → MvPolynomial (Fin 2) ℝ)
      (p : Fin 1 → MvPolynomial (Fin 2) ℝ),
      prog.Feasible v V s₁ s₂ s₃ s₄ pTop p ∧
      IsSafeOn (prog.sys.closedLoop (rationalController s₁ p)) (operatingRegion prog.r)
        (multiBarrierSafeSet (prog.barrierPoly v)) (allowableSet prog.w) ∧
      prog.barrierPoly v 0 ≠ prog.barrierPoly v 1 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ operatingRegion prog.r := by
  refine ⟨opWitnessProg, 0, ((X 0 ^ 2 + X 1 ^ 2) ^ 2), 1, 0, 0, fun _ ↦ 1, fun _ ↦ 2,
    fun _ ↦ -X 1, opWitness_feasible, ?_, ?_, ?_⟩
  · exact opWitness_feasible.isSafeOn fun _ _ _ ↦ by simp [polyEval_apply]
  · intro h
    rw [opWitness_barrierPoly_zero, opWitness_barrierPoly_one] at h
    have hev := congrArg (MvPolynomial.eval (0 : Fin 2 → ℝ)) h
    simp only [map_sub, map_add, map_pow, eval_X, Pi.zero_apply,
      zero_pow (by decide : 2 ≠ 0), add_zero, map_one, map_ofNat] at hev
    linarith
  · rw [mem_operatingRegion_iff]
    simp only [opWitnessProg, polyEval_apply, map_sub, map_add, map_pow, eval_X, map_ofNat]
    norm_num

end Witnesses

end Papers.arxiv_2305_01222
