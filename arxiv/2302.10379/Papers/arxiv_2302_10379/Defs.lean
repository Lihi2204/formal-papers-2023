module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Junjie Shi, "An
   exponentially shrinking problem", arXiv:2302.10379, https://arxiv.org/abs/2302.10379v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs

import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Definitions and Foundational Calculus for the Exponentially Shrinking Problem

This module formalizes the Diophantine shrinking-target sets, asymptotic growth exponents,
simultaneous Dirichlet approximation bounds, shifted-rational counting estimates, and
growth/nonemptiness calculus for *An exponentially shrinking problem* by Mumtaz Hussain and
Junjie Shi (`arXiv:2302.10379v1`).

## Main declarations

- `Papers.arxiv_2302_10379.distInt_lt_iff`, `Papers.arxiv_2302_10379.distInt_le_iff`,
  `Papers.arxiv_2302_10379.distInt_eq_ciInf_abs_sub`: upper-bound and infimum
  characterizations of the nearest-integer distance `Real.distInt`.
- `Papers.arxiv_2302_10379.unitHalfOpenCube`, `Papers.arxiv_2302_10379.psiApproxCubeSet`,
  `Papers.arxiv_2302_10379.expShrinkingSet`,
  `Papers.arxiv_2302_10379.weightedExpShrinkingSet`,
  `Papers.arxiv_2302_10379.psiShrinkingSet`, `Papers.arxiv_2302_10379.multShrinkingSet`:
  the ambient cube $[0, 1)^d$ in `EuclideanSpace ℝ (Fin d)` and the classical, inhomogeneous
  exponentially shrinking, weighted, general $\psi$-shrinking, and multiplicative shrinking
  Diophantine sets.
- `Papers.arxiv_2302_10379.logGrowthLiminf`, `Papers.arxiv_2302_10379.cumLogRatio`,
  `Papers.arxiv_2302_10379.cumLogRatioLiminf`, `Papers.arxiv_2302_10379.cumLogRatioLimsup`:
  consecutive and cumulative logarithmic denominator-growth exponents.
- `Papers.arxiv_2302_10379.exists_nat_le_distInt_le_rpow_neg_inv`,
  `Papers.arxiv_2302_10379.infinite_nat_distInt_le_rpow_neg_inv`: finite-horizon and infinite
  simultaneous Dirichlet approximation in $\mathbb{R}^d$.
- `Papers.arxiv_2302_10379.shiftedRatSet`, `Papers.arxiv_2302_10379.finite_shiftedRatSet`,
  `Papers.arxiv_2302_10379.sub_two_le_ncard_shiftedRatSet`,
  `Papers.arxiv_2302_10379.ncard_shiftedRatSet_le_add_two`,
  `Papers.arxiv_2302_10379.shiftedRatSet_ncard_bounds`: cardinality bounds
  $(b - a)q - 2 \le \# \le (b - a)q + 2$ for shifted rationals $(p + \theta)/q \in (a, b)$.
- `Papers.arxiv_2302_10379.exists_gt_of_lt_logGrowthLiminf`,
  `Papers.arxiv_2302_10379.eventually_rpow_lt_of_lt_logGrowthLiminf`,
  `Papers.arxiv_2302_10379.tendsto_log_atTop_of_one_lt_logGrowthLiminf`,
  `Papers.arxiv_2302_10379.tendsto_nat_atTop_of_one_lt_logGrowthLiminf`,
  `Papers.arxiv_2302_10379.tendsto_div_log_atTop_zero`,
  `Papers.arxiv_2302_10379.cumLogRatio_nonneg`,
  `Papers.arxiv_2302_10379.isBoundedUnder_ge_cumLogRatio`,
  `Papers.arxiv_2302_10379.isBoundedUnder_le_cumLogRatio`,
  `Papers.arxiv_2302_10379.isCoboundedUnder_ge_cumLogRatio`,
  `Papers.arxiv_2302_10379.isCoboundedUnder_le_cumLogRatio`,
  `Papers.arxiv_2302_10379.cumLogRatioLiminf_nonneg`,
  `Papers.arxiv_2302_10379.cumLogRatioLiminf_le_cumLogRatioLimsup`,
  `Papers.arxiv_2302_10379.cumLogRatioLimsup_lt_inv`,
  `Papers.arxiv_2302_10379.pos_one_sub_mul_cumLogRatioLimsup`,
  `Papers.arxiv_2302_10379.cumLogRatioLiminf_eq_cumLogRatioLimsup_of_tendsto`: asymptotic
  growth and filter boundedness calculus for `logGrowthLiminf` and `cumLogRatio`.
- `Papers.arxiv_2302_10379.zero_mem_expShrinkingSet`,
  `Papers.arxiv_2302_10379.expShrinkingSet_zero_nonempty`,
  `Papers.arxiv_2302_10379.multShrinkingSet_zero_nonempty`,
  `Papers.arxiv_2302_10379.expShrinkingSet_nonempty_of_growth`: homogeneous and inhomogeneous
  nonemptiness witnesses for shrinking-target sets.

## Source correspondence

- `main.tex`:
  `Papers.arxiv_2302_10379.unitHalfOpenCube`,
  `Papers.arxiv_2302_10379.exists_nat_le_distInt_le_rpow_neg_inv`,
  `Papers.arxiv_2302_10379.infinite_nat_distInt_le_rpow_neg_inv`,
  `Papers.arxiv_2302_10379.psiApproxCubeSet`, `Papers.arxiv_2302_10379.expShrinkingSet`.
- `main.tex`:
  `Papers.arxiv_2302_10379.logGrowthLiminf`, `Papers.arxiv_2302_10379.cumLogRatio`,
  `Papers.arxiv_2302_10379.cumLogRatioLiminf`, `Papers.arxiv_2302_10379.cumLogRatioLimsup`,
  and their asymptotic growth and boundedness properties.
- `main.tex` (Section 2 `Fact`, lines 643--645):
  `Papers.arxiv_2302_10379.shiftedRatSet`, `Papers.arxiv_2302_10379.finite_shiftedRatSet`,
  `Papers.arxiv_2302_10379.sub_two_le_ncard_shiftedRatSet`,
  `Papers.arxiv_2302_10379.ncard_shiftedRatSet_le_add_two`,
  `Papers.arxiv_2302_10379.shiftedRatSet_ncard_bounds`.
- `main.tex` (Section 3, lines 771--787, ):
  `Papers.arxiv_2302_10379.weightedExpShrinkingSet`,
  `Papers.arxiv_2302_10379.psiShrinkingSet`, `Papers.arxiv_2302_10379.multShrinkingSet`,
  `Papers.arxiv_2302_10379.multShrinkingSet_one_eq_expShrinkingSet`,
  `Papers.arxiv_2302_10379.expShrinkingSet_subset_multShrinkingSet`.

## Formalization Notes

None in the definitions and foundational lemmas formalized in this module. Both the literal
growth exponent `Papers.arxiv_2302_10379.cumLogRatioLiminf` from  and the
companion exponent `Papers.arxiv_2302_10379.cumLogRatioLimsup` are provided for downstream
Hausdorff-dimension theorems.
-/

@[expose] public section

namespace Papers.arxiv_2302_10379

/-! ### Characterizations of the nearest-integer distance -/

/-- Strict upper-bound characterization of `Real.distInt`: $\|y\| < r$ holds if and only if
$|y - p| < r$ for some integer $p \in \mathbb{Z}$. -/
theorem distInt_lt_iff {y r : ℝ} : Real.distInt y < r ↔ ∃ p : ℤ, |y - p| < r := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp⟩ ↦ (Real.distInt_le_abs_sub_int y p).trans_lt hp⟩
  obtain ⟨p, hp⟩ := Real.exists_int_distInt_eq y
  exact ⟨p, hp ▸ h⟩

/-- Non-strict upper-bound characterization of `Real.distInt`: $\|y\| \le r$ holds if and only if
$|y - p| \le r$ for some integer $p \in \mathbb{Z}$. -/
theorem distInt_le_iff {y r : ℝ} : Real.distInt y ≤ r ↔ ∃ p : ℤ, |y - p| ≤ r := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp⟩ ↦ (Real.distInt_le_abs_sub_int y p).trans hp⟩
  obtain ⟨p, hp⟩ := Real.exists_int_distInt_eq y
  exact ⟨p, hp ▸ h⟩

/-- Infimum representation $\|y\| = \inf_{p \in \mathbb{Z}} |y - p|$ of the nearest-integer
distance. -/
theorem distInt_eq_ciInf_abs_sub (y : ℝ) : Real.distInt y = ⨅ p : ℤ, |y - p| := by
  refine le_antisymm (le_ciInf (Real.distInt_le_abs_sub_int y)) ?_
  obtain ⟨p, hp⟩ := Real.exists_int_distInt_eq y
  have hbdd : BddBelow (Set.range fun p : ℤ ↦ |y - p|) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact abs_nonneg _⟩
  rw [hp]
  exact ciInf_le hbdd p

/-! ### Canonical Diophantine sets in $[0, 1)^d$ -/

/-- The half-open unit cube $[0, 1)^d$ inside $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`). -/
def unitHalfOpenCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Ico (0 : ℝ) 1}

/-- Definitional equality for `Papers.arxiv_2302_10379.unitHalfOpenCube`. -/
theorem unitHalfOpenCube_def (d : ℕ) :
    unitHalfOpenCube d = {x | ∀ i : Fin d, x i ∈ Set.Ico (0 : ℝ) 1} := rfl

/-- Coordinatewise membership characterization for
`Papers.arxiv_2302_10379.unitHalfOpenCube`. -/
@[simp, grind =]
theorem mem_unitHalfOpenCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitHalfOpenCube d ↔ ∀ i : Fin d, x i ∈ Set.Ico (0 : ℝ) 1 := Iff.rfl

/-- The origin belongs to the half-open unit cube $[0, 1)^d$ in every dimension $d$. -/
theorem zero_mem_unitHalfOpenCube {d : ℕ} :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ unitHalfOpenCube d :=
  fun _ ↦ ⟨le_rfl, zero_lt_one⟩

/-- The classical simultaneous $\psi$-approximable set
$W_d(\psi) = \{x \in [0, 1)^d : \|q x_i\| < \psi(q) \text{ for all } i \text{ for infinitely many }
q \ge 1\}$. -/
def psiApproxCubeSet (d : ℕ) (ψ : ℕ → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x ∈ unitHalfOpenCube d ∧
    {q : ℕ | 1 ≤ q ∧ ∀ i : Fin d, Real.distInt ((q : ℝ) * x i) < ψ q}.Infinite}

/-- Definitional equality for `Papers.arxiv_2302_10379.psiApproxCubeSet`. -/
theorem psiApproxCubeSet_def (d : ℕ) (ψ : ℕ → ℝ) :
    psiApproxCubeSet d ψ =
      {x | x ∈ unitHalfOpenCube d ∧
        {q : ℕ | 1 ≤ q ∧ ∀ i : Fin d, Real.distInt ((q : ℝ) * x i) < ψ q}.Infinite} := rfl

/-- Membership characterization for `Papers.arxiv_2302_10379.psiApproxCubeSet`. -/
@[simp, grind =]
theorem mem_psiApproxCubeSet {d : ℕ} {ψ : ℕ → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ psiApproxCubeSet d ψ ↔
      x ∈ unitHalfOpenCube d ∧
        {q : ℕ | 1 ≤ q ∧ ∀ i : Fin d, Real.distInt ((q : ℝ) * x i) < ψ q}.Infinite := Iff.rfl

/-- The inhomogeneous exponentially shrinking set
$\Lambda_d^{\boldsymbol{\theta}}(\tau) = \{x \in [0, 1)^d :
\|q_j x_i - \theta_i\| < q_j^{-\tau} \text{ for all } j \ge 1, \, 1 \le i \le d\}$. -/
def expShrinkingSet (d : ℕ) (q : ℕ → ℕ) (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x ∈ unitHalfOpenCube d ∧
    ∀ j : ℕ, 1 ≤ j → ∀ i : Fin d, Real.distInt ((q j : ℝ) * x i - θ i) < (q j : ℝ) ^ (-τ)}

/-- Definitional equality for `Papers.arxiv_2302_10379.expShrinkingSet`. -/
theorem expShrinkingSet_def (d : ℕ) (q : ℕ → ℕ) (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    expShrinkingSet d q θ τ =
      {x | x ∈ unitHalfOpenCube d ∧
        ∀ j : ℕ, 1 ≤ j →
          ∀ i : Fin d, Real.distInt ((q j : ℝ) * x i - θ i) < (q j : ℝ) ^ (-τ)} := rfl

/-- Membership characterization for `Papers.arxiv_2302_10379.expShrinkingSet`. -/
@[simp, grind =]
theorem mem_expShrinkingSet {d : ℕ} {q : ℕ → ℕ} {θ : EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ expShrinkingSet d q θ τ ↔
      x ∈ unitHalfOpenCube d ∧
        ∀ j : ℕ, 1 ≤ j →
          ∀ i : Fin d, Real.distInt ((q j : ℝ) * x i - θ i) < (q j : ℝ) ^ (-τ) := Iff.rfl

/-- Every point of `Papers.arxiv_2302_10379.expShrinkingSet` lies in the ambient cube
$[0, 1)^d$. -/
theorem expShrinkingSet_subset_unitHalfOpenCube {d : ℕ} {q : ℕ → ℕ}
    {θ : EuclideanSpace ℝ (Fin d)} {τ : ℝ} :
    expShrinkingSet d q θ τ ⊆ unitHalfOpenCube d :=
  fun _ hx ↦ hx.1

/-- The weighted inhomogeneous exponentially shrinking set
$\Lambda_d^{\boldsymbol{\theta}}(\boldsymbol{\tau}) = \{x \in [0, 1)^d :
\|q_j x_i - \theta_i\| < q_j^{-\tau_i} \text{ for all } j \ge 1, \, 1 \le i \le d\}$. -/
def weightedExpShrinkingSet (d : ℕ) (q : ℕ → ℕ) (θ τ : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x ∈ unitHalfOpenCube d ∧
    ∀ j : ℕ, 1 ≤ j → ∀ i : Fin d, Real.distInt ((q j : ℝ) * x i - θ i) < (q j : ℝ) ^ (-τ i)}

/-- Definitional equality for `Papers.arxiv_2302_10379.weightedExpShrinkingSet`. -/
theorem weightedExpShrinkingSet_def (d : ℕ) (q : ℕ → ℕ) (θ τ : EuclideanSpace ℝ (Fin d)) :
    weightedExpShrinkingSet d q θ τ =
      {x | x ∈ unitHalfOpenCube d ∧
        ∀ j : ℕ, 1 ≤ j →
          ∀ i : Fin d, Real.distInt ((q j : ℝ) * x i - θ i) < (q j : ℝ) ^ (-τ i)} := rfl

/-- Membership characterization for `Papers.arxiv_2302_10379.weightedExpShrinkingSet`. -/
@[simp, grind =]
theorem mem_weightedExpShrinkingSet {d : ℕ} {q : ℕ → ℕ} {θ τ : EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ weightedExpShrinkingSet d q θ τ ↔
      x ∈ unitHalfOpenCube d ∧
        ∀ j : ℕ, 1 ≤ j →
          ∀ i : Fin d, Real.distInt ((q j : ℝ) * x i - θ i) < (q j : ℝ) ^ (-τ i) := Iff.rfl

/-- At a constant weight vector $(\tau, \dots, \tau)$,
`Papers.arxiv_2302_10379.weightedExpShrinkingSet` reduces to
`Papers.arxiv_2302_10379.expShrinkingSet`. -/
@[simp]
theorem weightedExpShrinkingSet_const (d : ℕ) (q : ℕ → ℕ) (θ : EuclideanSpace ℝ (Fin d))
    (τ : ℝ) :
    weightedExpShrinkingSet d q θ (WithLp.toLp 2 fun _ ↦ τ) = expShrinkingSet d q θ τ := rfl

/-- The general $\psi$-shrinking set
$\Lambda_d^{\boldsymbol{\theta}}(\psi) = \{x \in [0, 1)^d :
\|q_j x_i - \theta_i\| < \psi(q_j) \text{ for all } j \ge 1, \, 1 \le i \le d\}$. -/
def psiShrinkingSet (d : ℕ) (q : ℕ → ℕ) (θ : EuclideanSpace ℝ (Fin d)) (ψ : ℕ → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x ∈ unitHalfOpenCube d ∧
    ∀ j : ℕ, 1 ≤ j → ∀ i : Fin d, Real.distInt ((q j : ℝ) * x i - θ i) < ψ (q j)}

/-- Definitional equality for `Papers.arxiv_2302_10379.psiShrinkingSet`. -/
theorem psiShrinkingSet_def (d : ℕ) (q : ℕ → ℕ) (θ : EuclideanSpace ℝ (Fin d)) (ψ : ℕ → ℝ) :
    psiShrinkingSet d q θ ψ =
      {x | x ∈ unitHalfOpenCube d ∧
        ∀ j : ℕ, 1 ≤ j → ∀ i : Fin d, Real.distInt ((q j : ℝ) * x i - θ i) < ψ (q j)} := rfl

/-- Membership characterization for `Papers.arxiv_2302_10379.psiShrinkingSet`. -/
@[simp, grind =]
theorem mem_psiShrinkingSet {d : ℕ} {q : ℕ → ℕ} {θ : EuclideanSpace ℝ (Fin d)} {ψ : ℕ → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ psiShrinkingSet d q θ ψ ↔
      x ∈ unitHalfOpenCube d ∧
        ∀ j : ℕ, 1 ≤ j → ∀ i : Fin d, Real.distInt ((q j : ℝ) * x i - θ i) < ψ (q j) := Iff.rfl

/-- For the power approximation function $n \mapsto n^{-\tau}$,
`Papers.arxiv_2302_10379.psiShrinkingSet` reduces to
`Papers.arxiv_2302_10379.expShrinkingSet`. -/
@[simp]
theorem psiShrinkingSet_rpow_neg (d : ℕ) (q : ℕ → ℕ) (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    psiShrinkingSet d q θ (fun n : ℕ ↦ (n : ℝ) ^ (-τ)) = expShrinkingSet d q θ τ := rfl

/-- The multiplicative inhomogeneous exponentially shrinking set
$\mathcal{M}_d^{\boldsymbol{\theta}}(\tau) = \{x \in [0, 1)^d :
\prod_{i=1}^d \|q_j x_i - \theta_i\| < q_j^{-\tau} \text{ for all } j \ge 1\}$. -/
def multShrinkingSet (d : ℕ) (q : ℕ → ℕ) (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x ∈ unitHalfOpenCube d ∧
    ∀ j : ℕ, 1 ≤ j →
      (∏ i : Fin d, Real.distInt ((q j : ℝ) * x i - θ i)) < (q j : ℝ) ^ (-τ)}

/-- Definitional equality for `Papers.arxiv_2302_10379.multShrinkingSet`. -/
theorem multShrinkingSet_def (d : ℕ) (q : ℕ → ℕ) (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    multShrinkingSet d q θ τ =
      {x | x ∈ unitHalfOpenCube d ∧
        ∀ j : ℕ, 1 ≤ j →
          (∏ i : Fin d, Real.distInt ((q j : ℝ) * x i - θ i)) < (q j : ℝ) ^ (-τ)} := rfl

/-- Membership characterization for `Papers.arxiv_2302_10379.multShrinkingSet`. -/
@[simp, grind =]
theorem mem_multShrinkingSet {d : ℕ} {q : ℕ → ℕ} {θ : EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ multShrinkingSet d q θ τ ↔
      x ∈ unitHalfOpenCube d ∧
        ∀ j : ℕ, 1 ≤ j →
          (∏ i : Fin d, Real.distInt ((q j : ℝ) * x i - θ i)) < (q j : ℝ) ^ (-τ) := Iff.rfl

/-- Every point of `Papers.arxiv_2302_10379.multShrinkingSet` lies in the ambient cube
$[0, 1)^d$. -/
theorem multShrinkingSet_subset_unitHalfOpenCube {d : ℕ} {q : ℕ → ℕ}
    {θ : EuclideanSpace ℝ (Fin d)} {τ : ℝ} :
    multShrinkingSet d q θ τ ⊆ unitHalfOpenCube d :=
  fun _ hx ↦ hx.1

/-- In dimension $d = 1$, the multiplicative shrinking set coincides with the simultaneous
exponentially shrinking set. -/
@[simp]
theorem multShrinkingSet_one_eq_expShrinkingSet (q : ℕ → ℕ) (θ : EuclideanSpace ℝ (Fin 1))
    (τ : ℝ) :
    multShrinkingSet 1 q θ τ = expShrinkingSet 1 q θ τ := by
  ext x
  simp only [mem_multShrinkingSet, mem_expShrinkingSet, Fin.prod_univ_one, Fin.forall_fin_one]

/-- For every dimension $d \ge 1$, the simultaneous exponentially shrinking set is contained in
the multiplicative shrinking set because each nearest-integer factor lies in $[0, 1/2] \subseteq
[0, 1]$. -/
theorem expShrinkingSet_subset_multShrinkingSet {d : ℕ} {q : ℕ → ℕ}
    {θ : EuclideanSpace ℝ (Fin d)} {τ : ℝ} (hd : 1 ≤ d) :
    expShrinkingSet d q θ τ ⊆ multShrinkingSet d q θ τ := by
  intro x hx
  refine ⟨hx.1, fun j hj ↦ ?_⟩
  let i₀ : Fin d := ⟨0, hd⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hprod_le :
      (∏ i ∈ Finset.univ.erase i₀, Real.distInt ((q j : ℝ) * x i - θ i)) ≤ 1 :=
    (Finset.prod_induction _ (fun z : ℝ ↦ 0 ≤ z ∧ z ≤ 1)
      (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩)
      ⟨zero_le_one, le_rfl⟩
      fun i _ ↦ ⟨Real.distInt_nonneg _, (Real.distInt_le_half _).trans (by norm_num)⟩).2
  exact (mul_le_of_le_one_right (Real.distInt_nonneg _) hprod_le).trans_lt (hx.2 j hj i₀)

/-! ### Consecutive and cumulative logarithmic growth exponents -/

/-- Extended-real lower limit
$h = \liminf_{j \to \infty} \frac{\log q_{j+1}}{\log q_j} \in [-\infty, +\infty]$ of consecutive
logarithmic denominator ratios. -/
noncomputable def logGrowthLiminf (q : ℕ → ℕ) : EReal :=
  Filter.liminf (fun j : ℕ ↦ ((Real.log (q (j + 1)) / Real.log (q j) : ℝ) : EReal)) Filter.atTop

/-- Definitional equality for `Papers.arxiv_2302_10379.logGrowthLiminf`. -/
theorem logGrowthLiminf_def (q : ℕ → ℕ) :
    logGrowthLiminf q =
      Filter.liminf (fun j : ℕ ↦ ((Real.log (q (j + 1)) / Real.log (q j) : ℝ) : EReal))
        Filter.atTop := rfl

/-- Cumulative logarithmic ratio
$\frac{\sum_{i=1}^{j-1} \log q_i}{\log q_j}$ at index $j$. -/
noncomputable def cumLogRatio (q : ℕ → ℕ) (j : ℕ) : ℝ :=
  (∑ i ∈ Finset.Ico 1 j, Real.log (q i)) / Real.log (q j)

/-- Definitional equality for `Papers.arxiv_2302_10379.cumLogRatio`. -/
theorem cumLogRatio_def (q : ℕ → ℕ) (j : ℕ) :
    cumLogRatio q j = (∑ i ∈ Finset.Ico 1 j, Real.log (q i)) / Real.log (q j) := rfl

/-- Lower limit $\liminf_{j \to \infty} \frac{\sum_{i=1}^{j-1} \log q_i}{\log q_j}$ of the
cumulative logarithmic denominator ratios. -/
noncomputable def cumLogRatioLiminf (q : ℕ → ℕ) : ℝ :=
  Filter.liminf (cumLogRatio q) Filter.atTop

/-- Definitional equality for `Papers.arxiv_2302_10379.cumLogRatioLiminf`. -/
theorem cumLogRatioLiminf_def (q : ℕ → ℕ) :
    cumLogRatioLiminf q = Filter.liminf (cumLogRatio q) Filter.atTop := rfl

/-- Upper limit $\limsup_{j \to \infty} \frac{\sum_{i=1}^{j-1} \log q_i}{\log q_j}$ of the
cumulative logarithmic denominator ratios. -/
noncomputable def cumLogRatioLimsup (q : ℕ → ℕ) : ℝ :=
  Filter.limsup (cumLogRatio q) Filter.atTop

/-- Definitional equality for `Papers.arxiv_2302_10379.cumLogRatioLimsup`. -/
theorem cumLogRatioLimsup_def (q : ℕ → ℕ) :
    cumLogRatioLimsup q = Filter.limsup (cumLogRatio q) Filter.atTop := rfl

/-! ### Simultaneous Dirichlet approximation -/

/-- Simultaneous Dirichlet approximation on a finite denominator horizon: for $d \ge 1$,
$Q \ge 1$, and $x \in \mathbb{R}^d$, there exists $1 \le q \le Q$ such that
$\|q x_i\| \le Q^{-1/d}$ for all $1 \le i \le d$. -/
theorem exists_nat_le_distInt_le_rpow_neg_inv {d Q : ℕ} (hd : 1 ≤ d) (hQ : 1 ≤ Q)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧
      ∀ i : Fin d, Real.distInt ((q : ℝ) * x i) ≤ (Q : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
  rcases eq_or_lt_of_le hQ with rfl | hQ2
  · refine ⟨1, le_rfl, le_rfl, fun i ↦ ?_⟩
    rw [Nat.cast_one, Real.one_rpow]
    exact (Real.distInt_le_half _).trans (by norm_num)
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hQ_pos : (0 : ℝ) < Q := by positivity
    let Q' : ℝ := (Q : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    have hQ' : 1 < Q' := Real.one_lt_rpow (by exact_mod_cast hQ2) (by positivity)
    obtain ⟨p, y, hy_pos, hy_le, happrox⟩ :=
      TauCeti.simultaneous_dirichlet (fun i : Fin d ↦ x i) hQ'
    have hpow : Q' ^ Fintype.card (Fin d) = (Q : ℝ) := by
      rw [Fintype.card_fin, ← Real.rpow_mul_natCast hQ_pos.le, one_div_mul_cancel hd_pos.ne',
        Real.rpow_one]
    have hinv : Q'⁻¹ = (Q : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
      rw [← Real.rpow_neg hQ_pos.le, neg_div]
    let q : ℕ := y.toNat
    have hqy : (q : ℤ) = y := Int.toNat_of_nonneg hy_pos.le
    have hqyR : (q : ℝ) = (y : ℝ) := by exact_mod_cast hqy
    have hq1 : 1 ≤ q := by omega
    have hqQ : q ≤ Q := by
      exact_mod_cast (hqyR.trans_le (hy_le.trans_eq hpow))
    refine ⟨q, hq1, hqQ, fun i ↦ ?_⟩
    calc Real.distInt ((q : ℝ) * x i)
        ≤ |(q : ℝ) * x i - p i| := Real.distInt_le_abs_sub_int _ (p i)
      _ = |p i - x i * (y : ℝ)| := by rw [abs_sub_comm, hqyR, mul_comm]
      _ ≤ Q'⁻¹ := happrox i
      _ = (Q : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := hinv

/-- Consequence of simultaneous Dirichlet approximation: for every $d \ge 1$ and every
$x \in \mathbb{R}^d$, infinitely many positive integers $q \ge 1$ satisfy
$\|q x_i\| \le q^{-1/d}$ for all $1 \le i \le d$. -/
theorem infinite_nat_distInt_le_rpow_neg_inv {d : ℕ} (hd : 1 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    {q : ℕ | 1 ≤ q ∧
      ∀ i : Fin d, Real.distInt ((q : ℝ) * x i) ≤ (q : ℝ) ^ (-(1 : ℝ) / (d : ℝ))}.Infinite := by
  classical
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  by_cases hirr : ∃ i₀ : Fin d, Irrational (x i₀)
  · obtain ⟨i₀, hi₀⟩ := hirr
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hpos : ∀ k ∈ Finset.Icc 1 N, 0 < Real.distInt ((k : ℝ) * x i₀) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      refine (Real.distInt_nonneg _).lt_of_ne' fun h0 ↦ ?_
      obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp h0
      exact (hi₀.natCast_mul (by omega)).ne_int m hm
    have htend : Filter.Tendsto (fun Q : ℕ ↦ (Q : ℝ) ^ (-(1 : ℝ) / (d : ℝ)))
        Filter.atTop (nhds 0) := by
      rw [neg_div]
      exact (tendsto_rpow_neg_atTop (div_pos one_pos hd_pos)).comp tendsto_natCast_atTop_atTop
    have hev : ∀ᶠ Q : ℕ in Filter.atTop, 1 ≤ Q ∧
        ∀ k ∈ Finset.Icc 1 N, (Q : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) < Real.distInt ((k : ℝ) * x i₀) :=
      (Filter.eventually_ge_atTop 1).and <| (Filter.eventually_all_finset _).mpr fun k hk ↦
        htend.eventually (gt_mem_nhds (hpos k hk))
    obtain ⟨Q, hQ1, hQN⟩ := hev.exists
    obtain ⟨q, hq1, hqQ, hq_approx⟩ := exists_nat_le_distInt_le_rpow_neg_inv hd hQ1 x
    have hNq : N < q := by
      by_contra hle
      exact (hQN q (Finset.mem_Icc.mpr ⟨hq1, not_lt.mp hle⟩)).not_ge (hq_approx i₀)
    have hmono : (Q : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤ (q : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hqQ)
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hd_pos.le)
    exact ⟨q, ⟨hq1, fun i ↦ (hq_approx i).trans hmono⟩, hNq⟩
  · push Not at hirr
    have hrat : ∀ i : Fin d, ∃ r : ℚ, (r : ℝ) = x i := fun i ↦ Set.not_notMem.mp (hirr i)
    choose r hr using hrat
    let D : ℕ := ∏ i : Fin d, (r i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (r i).den_pos
    let q : ℕ := (N + 1) * D
    refine ⟨q, ⟨Nat.mul_pos N.succ_pos hD_pos, fun i ↦ ?_⟩, ?_⟩
    · obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun j : Fin d ↦ (r j).den) (Finset.mem_univ i)
      have hmul : (q : ℝ) * x i = ((((N + 1) * m : ℕ) * (r i).num : ℤ) : ℝ) := by
        have hq_eq : q = ((N + 1) * m) * (r i).den := by
          dsimp [q, D]
          rw [hm, mul_comm (r i).den m, mul_assoc]
        rw [← hr i, hq_eq]
        push_cast
        rw [mul_assoc]
        exact congrArg _ (by exact_mod_cast (r i).den_mul_eq_num)
      rw [hmul, Real.distInt_intCast]
      exact Real.rpow_nonneg (Nat.cast_nonneg q) _
    · exact (Nat.lt_succ_self N).trans_le (Nat.le_mul_of_pos_right (N + 1) hD_pos)

/-! ### Counting shifted rationals in an open interval -/

/-- The set of integer numerators $p \in \mathbb{Z}$ for which the shifted rational
$(p + \theta) / q$ lies in the open interval $(a, b)$. -/
def shiftedRatSet (θ : ℝ) (q : ℕ) (a b : ℝ) : Set ℤ :=
  {p : ℤ | ((p : ℝ) + θ) / (q : ℝ) ∈ Set.Ioo a b}

/-- Definitional equality for `Papers.arxiv_2302_10379.shiftedRatSet`. -/
theorem shiftedRatSet_def (θ : ℝ) (q : ℕ) (a b : ℝ) :
    shiftedRatSet θ q a b = {p : ℤ | ((p : ℝ) + θ) / (q : ℝ) ∈ Set.Ioo a b} := rfl

/-- Membership characterization for `Papers.arxiv_2302_10379.shiftedRatSet`. -/
@[simp, grind =]
theorem mem_shiftedRatSet {θ : ℝ} {q : ℕ} {a b : ℝ} {p : ℤ} :
    p ∈ shiftedRatSet θ q a b ↔ ((p : ℝ) + θ) / (q : ℝ) ∈ Set.Ioo a b := Iff.rfl

private lemma shiftedRatSet_eq_coe_Ioo {q : ℕ} (hq : 1 ≤ q) (θ a b : ℝ) :
    shiftedRatSet θ q a b = ↑(Finset.Ioo ⌊a * (q : ℝ) - θ⌋ ⌈b * (q : ℝ) - θ⌉) := by
  have hq_pos : (0 : ℝ) < q := by positivity
  ext p
  simp only [mem_shiftedRatSet, Set.mem_Ioo, Finset.mem_coe, Finset.mem_Ioo, Int.floor_lt,
    Int.lt_ceil, lt_div_iff₀ hq_pos, div_lt_iff₀ hq_pos]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- For every $q \ge 1$ and $\theta, a, b \in \mathbb{R}$, the set
`Papers.arxiv_2302_10379.shiftedRatSet` is finite. -/
theorem finite_shiftedRatSet {q : ℕ} (hq : 1 ≤ q) (θ a b : ℝ) :
    (shiftedRatSet θ q a b).Finite := by
  rw [shiftedRatSet_eq_coe_Ioo hq θ a b]
  exact Finset.finite_toSet _

/-- Two-sided cardinality bounds for shifted rationals in $(a, b)$: for $q \ge 1$,
$\theta \in \mathbb{R}$, and $a \le b$, the number of $p \in \mathbb{Z}$ with
$(p + \theta) / q \in (a, b)$ lies in $[(b - a)q - 2, \, (b - a)q + 2]$. -/
theorem shiftedRatSet_ncard_bounds {q : ℕ} (hq : 1 ≤ q) (θ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (b - a) * (q : ℝ) - 2 ≤ ((shiftedRatSet θ q a b).ncard : ℝ) ∧
      ((shiftedRatSet θ q a b).ncard : ℝ) ≤ (b - a) * (q : ℝ) + 2 := by
  have hq_pos : (0 : ℝ) < q := by positivity
  let α : ℝ := a * (q : ℝ) - θ
  let β : ℝ := b * (q : ℝ) - θ
  have hαβ : α ≤ β := sub_le_sub_right (mul_le_mul_of_nonneg_right hab hq_pos.le) θ
  have hdiff : β - α = (b - a) * (q : ℝ) := by dsimp [α, β]; ring
  rw [shiftedRatSet_eq_coe_Ioo hq θ a b, Set.ncard_coe_finset, Int.card_Ioo]
  change (b - a) * (q : ℝ) - 2 ≤ (((⌈β⌉ - ⌊α⌋ - 1).toNat : ℕ) : ℝ) ∧
    (((⌈β⌉ - ⌊α⌋ - 1).toNat : ℕ) : ℝ) ≤ (b - a) * (q : ℝ) + 2
  have hfl_le : (⌊α⌋ : ℝ) ≤ α := Int.floor_le α
  have hfl_gt : α - 1 < (⌊α⌋ : ℝ) := Int.sub_one_lt_floor α
  have hcl_ge : β ≤ (⌈β⌉ : ℝ) := Int.le_ceil β
  have hcl_lt : (⌈β⌉ : ℝ) < β + 1 := Int.ceil_lt_add_one β
  have hle_int : ⌊α⌋ ≤ ⌈β⌉ := by exact_mod_cast (hfl_le.trans (hαβ.trans hcl_ge))
  rcases eq_or_lt_of_le hle_int with heq | hlt
  · have heqR : (⌊α⌋ : ℝ) = (⌈β⌉ : ℝ) := by exact_mod_cast heq
    have hzero : (b - a) * (q : ℝ) = 0 := by linarith
    have hcard : (⌈β⌉ - ⌊α⌋ - 1).toNat = 0 := by omega
    rw [hcard, Nat.cast_zero, hzero]
    exact ⟨by norm_num, by norm_num⟩
  · have hnonneg : 0 ≤ ⌈β⌉ - ⌊α⌋ - 1 := by omega
    have hcast : (((⌈β⌉ - ⌊α⌋ - 1).toNat : ℕ) : ℝ) = (⌈β⌉ : ℝ) - (⌊α⌋ : ℝ) - 1 := by
      have htoNat : ((⌈β⌉ - ⌊α⌋ - 1).toNat : ℤ) = ⌈β⌉ - ⌊α⌋ - 1 := Int.toNat_of_nonneg hnonneg
      exact_mod_cast htoNat
    rw [hcast]
    exact ⟨by linarith, by linarith⟩

/-- Lower bound on the number of shifted rationals $(p + \theta) / q \in (a, b)$: for $q \ge 1$
and $a \le b$, the open interval $(a, b)$ contains at least $(b - a) q - 2$ shifted rationals. -/
theorem sub_two_le_ncard_shiftedRatSet {q : ℕ} (hq : 1 ≤ q) (θ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (b - a) * (q : ℝ) - 2 ≤ ((shiftedRatSet θ q a b).ncard : ℝ) :=
  (shiftedRatSet_ncard_bounds hq θ hab).1

/-- Upper bound on the number of shifted rationals $(p + \theta) / q \in (a, b)$: for $q \ge 1$
and $a \le b$, the open interval $(a, b)$ contains at most $(b - a) q + 2$ shifted rationals. -/
theorem ncard_shiftedRatSet_le_add_two {q : ℕ} (hq : 1 ≤ q) (θ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ((shiftedRatSet θ q a b).ncard : ℝ) ≤ (b - a) * (q : ℝ) + 2 :=
  (shiftedRatSet_ncard_bounds hq θ hab).2

/-! ### Asymptotic growth and boundedness calculus -/

private lemma exists_real_between_of_lt_ereal {c : ℝ} {z : EReal} (h : (c : EReal) < z) :
    ∃ γ : ℝ, c < γ ∧ (γ : EReal) < z := by
  induction z using EReal.rec with
  | bot => exact absurd h not_lt_bot
  | coe r =>
    have hcr : c < r := EReal.coe_lt_coe_iff.mp h
    exact ⟨(c + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  | top => exact ⟨c + 1, by linarith, EReal.coe_lt_top (c + 1)⟩

/-- If $q_j \ge 1$ for $j \ge 1$ and $1 < c < \mathrm{logGrowthLiminf}(q)$, there exists
$\gamma > c$ such that eventually $q_j \ge 2$ and $\gamma \log q_j < \log q_{j+1}$. -/
theorem exists_gt_of_lt_logGrowthLiminf {q : ℕ → ℕ} (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    {c : ℝ} (hc : 1 < c) (hh : (c : EReal) < logGrowthLiminf q) :
    ∃ γ : ℝ, c < γ ∧
      ∀ᶠ j : ℕ in Filter.atTop, 2 ≤ q j ∧ γ * Real.log (q j) < Real.log (q (j + 1)) := by
  obtain ⟨γ, hcγ, hγ⟩ := exists_real_between_of_lt_ereal hh
  have hev := Filter.eventually_lt_of_lt_liminf hγ
  refine ⟨γ, hcγ, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1, hev] with j hj hlt
  rw [EReal.coe_lt_coe_iff] at hlt
  have hqj1 : 1 ≤ q j := hq j hj
  have hqj2 : 2 ≤ q j := by
    by_contra hlt2
    have hq_eq : q j = 1 := by omega
    rw [hq_eq, Nat.cast_one, Real.log_one, div_zero] at hlt
    linarith
  have hlog_pos : 0 < Real.log (q j) :=
    Real.log_pos (by exact_mod_cast (show 1 < q j by omega))
  exact ⟨hqj2, (lt_div_iff₀ hlog_pos).mp hlt⟩

/-- Power-growth reformulation of `exists_gt_of_lt_logGrowthLiminf`: if $q_j \ge 1$ for $j \ge 1$
and $1 < c < \mathrm{logGrowthLiminf}(q)$, there exists $\gamma > c$ such that eventually
$q_j \ge 2$ and $q_j^\gamma < q_{j+1}$. -/
theorem eventually_rpow_lt_of_lt_logGrowthLiminf {q : ℕ → ℕ} (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    {c : ℝ} (hc : 1 < c) (hh : (c : EReal) < logGrowthLiminf q) :
    ∃ γ : ℝ, c < γ ∧
      ∀ᶠ j : ℕ in Filter.atTop, 2 ≤ q j ∧ (q j : ℝ) ^ γ < (q (j + 1) : ℝ) := by
  obtain ⟨γ, hcγ, hev⟩ := exists_gt_of_lt_logGrowthLiminf hq hc hh
  refine ⟨γ, hcγ, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1, hev] with j hj ⟨hqj2, hlog⟩
  have hqj_pos : (0 : ℝ) < q j := by positivity
  have hqj1_pos : (0 : ℝ) < q (j + 1) := Nat.cast_pos.mpr (hq (j + 1) (by omega))
  refine ⟨hqj2, ?_⟩
  rw [Real.rpow_def_of_pos hqj_pos, mul_comm (Real.log _) γ, ← Real.exp_log hqj1_pos]
  exact Real.exp_lt_exp.mpr hlog

private lemma exists_geometric_lower_bound_log {q : ℕ → ℕ}
    (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j) (hh : (1 : EReal) < logGrowthLiminf q) :
    ∃ (γ : ℝ) (N : ℕ), 1 < γ ∧ 1 ≤ N ∧ 2 ≤ q N ∧
      (∀ j : ℕ, N ≤ j → 2 ≤ q j ∧ γ * Real.log (q j) < Real.log (q (j + 1))) ∧
      ∀ k : ℕ, γ ^ k * Real.log (q N) ≤ Real.log (q (N + k)) := by
  have hh' : ((1 : ℝ) : EReal) < logGrowthLiminf q := by simpa only [EReal.coe_one] using hh
  obtain ⟨c, hc1, hc⟩ := exists_real_between_of_lt_ereal hh'
  obtain ⟨γ, hcγ, hev⟩ := exists_gt_of_lt_logGrowthLiminf hq hc1 hc
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  let N : ℕ := max 1 M
  have hN1 : 1 ≤ N := le_max_left 1 M
  have hNM : M ≤ N := le_max_right 1 M
  have hstep : ∀ j : ℕ, N ≤ j → 2 ≤ q j ∧ γ * Real.log (q j) < Real.log (q (j + 1)) :=
    fun j hj ↦ hM j (hNM.trans hj)
  have hγ1 : 1 < γ := hc1.trans hcγ
  refine ⟨γ, N, hγ1, hN1, (hstep N le_rfl).1, hstep, fun k ↦ ?_⟩
  induction k with
  | zero => simp only [pow_zero, one_mul, Nat.add_zero, le_rfl]
  | succ k ih =>
    have hstep_k := (hstep (N + k) (Nat.le_add_right N k)).2
    calc γ ^ (k + 1) * Real.log (q N)
        = γ * (γ ^ k * Real.log (q N)) := by ring
      _ ≤ γ * Real.log (q (N + k)) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ ≤ Real.log (q (N + (k + 1))) := by rw [← Nat.add_assoc]; exact hstep_k.le

/-- When $q_j \ge 1$ for $j \ge 1$ and $1 < \mathrm{logGrowthLiminf}(q)$, the sequence
$\log q_j$ tends to $+\infty$ as $j \to \infty$. -/
theorem tendsto_log_atTop_of_one_lt_logGrowthLiminf {q : ℕ → ℕ}
    (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j) (hh : (1 : EReal) < logGrowthLiminf q) :
    Filter.Tendsto (fun j : ℕ ↦ Real.log (q j)) Filter.atTop Filter.atTop := by
  obtain ⟨γ, N, hγ1, _, hqN2, _, hgeom⟩ := exists_geometric_lower_bound_log hq hh
  have hlogN_pos : 0 < Real.log (q N) :=
    Real.log_pos (by exact_mod_cast (show 1 < q N by omega))
  have hpow : Filter.Tendsto (fun j : ℕ ↦ γ ^ (j - N) * Real.log (q N))
      Filter.atTop Filter.atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt hγ1).atTop_mul_const hlogN_pos).comp
      (Filter.tendsto_sub_atTop_nat N)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hpow
  filter_upwards [Filter.eventually_ge_atTop N] with j hj
  simpa only [Nat.add_sub_of_le hj] using hgeom (j - N)

/-- When $q_j \ge 1$ for $j \ge 1$ and $1 < \mathrm{logGrowthLiminf}(q)$, the integer sequence
$q_j$ tends to $+\infty$ as $j \to \infty$. -/
theorem tendsto_nat_atTop_of_one_lt_logGrowthLiminf {q : ℕ → ℕ}
    (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j) (hh : (1 : EReal) < logGrowthLiminf q) :
    Filter.Tendsto q Filter.atTop Filter.atTop := by
  have hlog := tendsto_log_atTop_of_one_lt_logGrowthLiminf hq hh
  rw [Filter.tendsto_atTop]
  intro M
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · exact Filter.Eventually.of_forall fun _ ↦ Nat.zero_le _
  · filter_upwards [Filter.eventually_ge_atTop 1,
      hlog.eventually_gt_atTop (Real.log (M : ℝ))] with j hj hlt
    have hqj_pos : (0 : ℝ) < q j := Nat.cast_pos.mpr (hq j hj)
    have hMR_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    have hltR : (M : ℝ) < (q j : ℝ) := (Real.log_lt_log_iff hMR_pos hqj_pos).mp hlt
    exact le_of_lt (by exact_mod_cast hltR)

/-- Super-exponential growth of $q_j$ forces $j / \log q_j \to 0$ as $j \to \infty$. -/
theorem tendsto_div_log_atTop_zero {q : ℕ → ℕ} (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (hh : (1 : EReal) < logGrowthLiminf q) :
    Filter.Tendsto (fun j : ℕ ↦ (j : ℝ) / Real.log (q j)) Filter.atTop (nhds 0) := by
  obtain ⟨γ, N, hγ1, _, hqN2, hstep, hgeom⟩ := exists_geometric_lower_bound_log hq hh
  have hlogN_pos : 0 < Real.log (q N) :=
    Real.log_pos (by exact_mod_cast (show 1 < q N by omega))
  have hk1 : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) / γ ^ k) Filter.atTop (nhds 0) := by
    simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 hγ1
  have hk2 : Filter.Tendsto (fun k : ℕ ↦ (N : ℝ) / γ ^ k) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hγ1)
  have hupper_k : Filter.Tendsto
      (fun k : ℕ ↦ ((k : ℝ) / γ ^ k + (N : ℝ) / γ ^ k) / Real.log (q N))
      Filter.atTop (nhds 0) := by
    simpa only [add_zero, zero_div] using (hk1.add hk2).div_const (Real.log (q N))
  have hupper : Filter.Tendsto
      (fun j : ℕ ↦ (((j - N : ℕ) : ℝ) / γ ^ (j - N) + (N : ℝ) / γ ^ (j - N)) / Real.log (q N))
      Filter.atTop (nhds 0) :=
    hupper_k.comp (Filter.tendsto_sub_atTop_nat N)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop N] with j hj
    have hqj2 : 2 ≤ q j := (hstep j hj).1
    have hlogj_pos : 0 < Real.log (q j) :=
      Real.log_pos (by exact_mod_cast (show 1 < q j by omega))
    exact div_nonneg (Nat.cast_nonneg j) hlogj_pos.le
  · filter_upwards [Filter.eventually_ge_atTop N] with j hj
    have hlow : γ ^ (j - N) * Real.log (q N) ≤ Real.log (q j) := by
      simpa only [Nat.add_sub_of_le hj] using hgeom (j - N)
    have hden_pos : 0 < γ ^ (j - N) * Real.log (q N) :=
      mul_pos (pow_pos (by linarith) _) hlogN_pos
    have hj_split : (j : ℝ) = ((j - N : ℕ) : ℝ) + (N : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel hj).symm
    calc (j : ℝ) / Real.log (q j)
        ≤ (j : ℝ) / (γ ^ (j - N) * Real.log (q N)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg j) hden_pos hlow
      _ = (((j - N : ℕ) : ℝ) / γ ^ (j - N) + (N : ℝ) / γ ^ (j - N)) / Real.log (q N) := by
          rw [hj_split, add_div, ← div_div, ← div_div, add_div]

/-- Nonnegativity of `Papers.arxiv_2302_10379.cumLogRatio` when $q_i \ge 1$ for all
$i \ge 1$. -/
theorem cumLogRatio_nonneg {q : ℕ → ℕ} (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j) (j : ℕ) :
    0 ≤ cumLogRatio q j := by
  rw [cumLogRatio_def]
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp only [Finset.Ico_eq_empty_of_le (Nat.zero_le 1), Finset.sum_empty, zero_div, le_rfl]
  · refine div_nonneg (Finset.sum_nonneg fun i hi ↦ ?_) ?_
    · exact Real.log_nonneg (by exact_mod_cast hq i (Finset.mem_Ico.mp hi).1)
    · exact Real.log_nonneg (by exact_mod_cast hq j hj_pos)

private lemma sum_Ico_log_le_of_step {q : ℕ → ℕ} {γ : ℝ} {N : ℕ} (hγ1 : 1 < γ)
    (hstep : ∀ j : ℕ, N ≤ j → 2 ≤ q j ∧ γ * Real.log (q j) < Real.log (q (j + 1)))
    {j : ℕ} (hj : N ≤ j) :
    (∑ i ∈ Finset.Ico N j, Real.log (q i)) ≤ 1 / (γ - 1) * Real.log (q j) := by
  induction j, hj using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty]
    have hqN2 : 2 ≤ q N := (hstep N le_rfl).1
    have hlogN_pos : 0 < Real.log (q N) :=
      Real.log_pos (by exact_mod_cast (show 1 < q N by omega))
    exact mul_nonneg (one_div_nonneg.mpr (by linarith)) hlogN_pos.le
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]
    have hsub_pos : 0 < γ - 1 := by linarith
    have halg : 1 / (γ - 1) * Real.log (q k) + Real.log (q k) =
        1 / (γ - 1) * (γ * Real.log (q k)) := by
      field_simp [hsub_pos.ne']
      ring
    calc (∑ i ∈ Finset.Ico N k, Real.log (q i)) + Real.log (q k)
        ≤ 1 / (γ - 1) * Real.log (q k) + Real.log (q k) := by gcongr
      _ = 1 / (γ - 1) * (γ * Real.log (q k)) := halg
      _ ≤ 1 / (γ - 1) * Real.log (q (k + 1)) :=
          mul_le_mul_of_nonneg_left (hstep k hk).2.le (one_div_nonneg.mpr hsub_pos.le)

private lemma cumLogRatio_eventually_le_add {q : ℕ → ℕ} {γ : ℝ} {N : ℕ} (hγ1 : 1 < γ)
    (hN1 : 1 ≤ N)
    (hstep : ∀ j : ℕ, N ≤ j → 2 ≤ q j ∧ γ * Real.log (q j) < Real.log (q (j + 1)))
    (hlog : Filter.Tendsto (fun j : ℕ ↦ Real.log (q j)) Filter.atTop Filter.atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in Filter.atTop, cumLogRatio q j ≤ 1 / (γ - 1) + ε := by
  let C : ℝ := ∑ i ∈ Finset.Ico 1 N, Real.log (q i)
  have hC_tend : Filter.Tendsto (fun j : ℕ ↦ C / Real.log (q j)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog
  filter_upwards [Filter.eventually_ge_atTop N,
    hC_tend.eventually (gt_mem_nhds hε)] with j hj hC_lt
  have hqj2 : 2 ≤ q j := (hstep j hj).1
  have hlogj_pos : 0 < Real.log (q j) :=
    Real.log_pos (by exact_mod_cast (show 1 < q j by omega))
  rw [cumLogRatio_def, ← Finset.sum_Ico_consecutive _ hN1 hj, add_div]
  have htail : (∑ i ∈ Finset.Ico N j, Real.log (q i)) / Real.log (q j) ≤ 1 / (γ - 1) := by
    rw [div_le_iff₀ hlogj_pos]
    exact sum_Ico_log_le_of_step hγ1 hstep hj
  linarith [show (∑ i ∈ Finset.Ico 1 N, Real.log (q i)) / Real.log (q j) < ε from hC_lt]

/-- For $q_j \ge 1$ ($j \ge 1$), `Papers.arxiv_2302_10379.cumLogRatio` is bounded below along
`Filter.atTop`. -/
theorem isBoundedUnder_ge_cumLogRatio {q : ℕ → ℕ} (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (cumLogRatio q) :=
  Filter.isBoundedUnder_of ⟨0, fun j ↦ cumLogRatio_nonneg hq j⟩

/-- For $q_j \ge 1$ ($j \ge 1$) and $1 < \mathrm{logGrowthLiminf}(q)$,
`Papers.arxiv_2302_10379.cumLogRatio` is bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_le_cumLogRatio {q : ℕ → ℕ} (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (hh : (1 : EReal) < logGrowthLiminf q) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (cumLogRatio q) := by
  obtain ⟨γ, N, hγ1, hN1, _, hstep, _⟩ := exists_geometric_lower_bound_log hq hh
  have hlog := tendsto_log_atTop_of_one_lt_logGrowthLiminf hq hh
  exact ⟨1 / (γ - 1) + 1, cumLogRatio_eventually_le_add hγ1 hN1 hstep hlog one_pos⟩

/-- For $q_j \ge 1$ ($j \ge 1$) and $1 < \mathrm{logGrowthLiminf}(q)$,
`Papers.arxiv_2302_10379.cumLogRatio` is cobounded with respect to `≥` along
`Filter.atTop`. -/
theorem isCoboundedUnder_ge_cumLogRatio {q : ℕ → ℕ} (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (hh : (1 : EReal) < logGrowthLiminf q) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (cumLogRatio q) :=
  (isBoundedUnder_le_cumLogRatio hq hh).isCobounded_ge

/-- For $q_j \ge 1$ ($j \ge 1$), `Papers.arxiv_2302_10379.cumLogRatio` is cobounded with
respect to `≤` along `Filter.atTop`. -/
theorem isCoboundedUnder_le_cumLogRatio {q : ℕ → ℕ} (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (cumLogRatio q) :=
  (isBoundedUnder_ge_cumLogRatio hq).isCobounded_le

/-- Nonnegativity of `Papers.arxiv_2302_10379.cumLogRatioLiminf` when $q_j \ge 1$ ($j \ge 1$)
and $1 < \mathrm{logGrowthLiminf}(q)$. -/
theorem cumLogRatioLiminf_nonneg {q : ℕ → ℕ} (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (hh : (1 : EReal) < logGrowthLiminf q) :
    0 ≤ cumLogRatioLiminf q :=
  Filter.le_liminf_of_le (isCoboundedUnder_ge_cumLogRatio hq hh)
    (Filter.Eventually.of_forall (cumLogRatio_nonneg hq))

/-- Comparison $\mathrm{cumLogRatioLiminf}(q) \le \mathrm{cumLogRatioLimsup}(q)$ when $q_j \ge 1$
($j \ge 1$) and $1 < \mathrm{logGrowthLiminf}(q)$. -/
theorem cumLogRatioLiminf_le_cumLogRatioLimsup {q : ℕ → ℕ} (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (hh : (1 : EReal) < logGrowthLiminf q) :
    cumLogRatioLiminf q ≤ cumLogRatioLimsup q :=
  Filter.liminf_le_limsup (isBoundedUnder_le_cumLogRatio hq hh) (isBoundedUnder_ge_cumLogRatio hq)

/-- When $\tau > 0$, $q_j \ge 1$ ($j \ge 1$), and $\tau + 1 < \mathrm{logGrowthLiminf}(q)$, the
upper cumulative logarithmic ratio satisfies $\mathrm{cumLogRatioLimsup}(q) < 1 / \tau$. -/
theorem cumLogRatioLimsup_lt_inv {q : ℕ → ℕ} {τ : ℝ} (hτ : 0 < τ)
    (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j) (hh : ((τ + 1 : ℝ) : EReal) < logGrowthLiminf q) :
    cumLogRatioLimsup q < 1 / τ := by
  have hc : 1 < τ + 1 := by linarith
  obtain ⟨γ, hcγ, hev⟩ := exists_gt_of_lt_logGrowthLiminf hq hc hh
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  let N : ℕ := max 1 M
  have hN1 : 1 ≤ N := le_max_left 1 M
  have hNM : M ≤ N := le_max_right 1 M
  have hstep : ∀ j : ℕ, N ≤ j → 2 ≤ q j ∧ γ * Real.log (q j) < Real.log (q (j + 1)) :=
    fun j hj ↦ hM j (hNM.trans hj)
  have hh1 : (1 : EReal) < logGrowthLiminf q := by
    have h1c : (1 : EReal) < ((τ + 1 : ℝ) : EReal) := by
      exact_mod_cast hc
    exact h1c.trans hh
  have hlog := tendsto_log_atTop_of_one_lt_logGrowthLiminf hq hh1
  have hγ1 : 1 < γ := hc.trans hcγ
  have hinv_lt : 1 / (γ - 1) < 1 / τ :=
    (one_div_lt_one_div (by linarith) hτ).mpr (by linarith)
  let ε : ℝ := (1 / τ - 1 / (γ - 1)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hlim_le : cumLogRatioLimsup q ≤ 1 / (γ - 1) + ε :=
    Filter.limsup_le_of_le (isCoboundedUnder_le_cumLogRatio hq)
      (cumLogRatio_eventually_le_add hγ1 hN1 hstep hlog hε)
  dsimp [ε] at hlim_le
  linarith

/-- Strict positivity $0 < 1 - \tau \cdot \mathrm{cumLogRatioLimsup}(q)$ under
$\tau > 0$, $q_j \ge 1$ ($j \ge 1$), and $\tau + 1 < \mathrm{logGrowthLiminf}(q)$. -/
theorem pos_one_sub_mul_cumLogRatioLimsup {q : ℕ → ℕ} {τ : ℝ} (hτ : 0 < τ)
    (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j) (hh : ((τ + 1 : ℝ) : EReal) < logGrowthLiminf q) :
    0 < 1 - τ * cumLogRatioLimsup q := by
  have hlt := cumLogRatioLimsup_lt_inv hτ hq hh
  have hmul : τ * cumLogRatioLimsup q < 1 := by
    calc τ * cumLogRatioLimsup q < τ * (1 / τ) := mul_lt_mul_of_pos_left hlt hτ
      _ = 1 := mul_one_div_cancel hτ.ne'
  linarith

/-- Whenever `Papers.arxiv_2302_10379.cumLogRatio` converges to $a \in \mathbb{R}$, both
`Papers.arxiv_2302_10379.cumLogRatioLiminf` and `Papers.arxiv_2302_10379.cumLogRatioLimsup`
equal $a$. -/
theorem cumLogRatioLiminf_eq_cumLogRatioLimsup_of_tendsto {q : ℕ → ℕ} {a : ℝ}
    (h : Filter.Tendsto (cumLogRatio q) Filter.atTop (nhds a)) :
    cumLogRatioLiminf q = a ∧ cumLogRatioLimsup q = a :=
  ⟨h.liminf_eq, h.limsup_eq⟩

/-! ### Nonemptiness criteria for shrinking-target sets -/

/-- When $q_j \ge 1$ for all $j \ge 1$, the origin belongs to the homogeneous exponentially
shrinking set $\Lambda_d^{\mathbf{0}}(\tau)$ for every $\tau \in \mathbb{R}$. -/
theorem zero_mem_expShrinkingSet {d : ℕ} {q : ℕ → ℕ} {τ : ℝ}
    (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ expShrinkingSet d q 0 τ := by
  refine ⟨zero_mem_unitHalfOpenCube, fun j hj i ↦ ?_⟩
  have hqj_pos : (0 : ℝ) < q j := Nat.cast_pos.mpr (hq j hj)
  have hzero : (q j : ℝ) * (0 : EuclideanSpace ℝ (Fin d)) i -
      (0 : EuclideanSpace ℝ (Fin d)) i = 0 := by simp
  rw [hzero, Real.distInt_zero]
  exact Real.rpow_pos_of_pos hqj_pos (-τ)

/-- Nonemptiness of the homogeneous exponentially shrinking set $\Lambda_d^{\mathbf{0}}(\tau)$
whenever $q_j \ge 1$ for all $j \ge 1$. -/
theorem expShrinkingSet_zero_nonempty {d : ℕ} {q : ℕ → ℕ} {τ : ℝ}
    (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j) :
    (expShrinkingSet d q 0 τ).Nonempty :=
  ⟨0, zero_mem_expShrinkingSet hq⟩

/-- Nonemptiness of the homogeneous multiplicative shrinking set $\mathcal{M}_d^{\mathbf{0}}(\tau)$
for $d \ge 1$ whenever $q_j \ge 1$ for all $j \ge 1$. -/
theorem multShrinkingSet_zero_nonempty {d : ℕ} {q : ℕ → ℕ} {τ : ℝ} (hd : 1 ≤ d)
    (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j) :
    (multShrinkingSet d q 0 τ).Nonempty :=
  (expShrinkingSet_zero_nonempty hq).mono (expShrinkingSet_subset_multShrinkingSet hd)

private lemma exists_coord_in_Ico_distInt_lt_of_growth {q : ℕ → ℕ} {ϑ τ : ℝ}
    (hq1 : 4 ≤ q 1) (hq1τ : 2 < (q 1 : ℝ) ^ τ) (hϑ : ϑ ∈ Set.Ico (0 : ℝ) 1) (hτ : 0 < τ)
    (hstep : ∀ j : ℕ, 1 ≤ j → 4 * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ)) :
    ∃ y : ℝ, y ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ j : ℕ, 1 ≤ j → Real.distInt ((q j : ℝ) * y - ϑ) < (q j : ℝ) ^ (-τ) := by
  have hq_bounds : ∀ n : ℕ, 4 ≤ q (n + 1) ∧ 2 < (q (n + 1) : ℝ) ^ τ := by
    intro n
    induction n with
    | zero => exact ⟨hq1, hq1τ⟩
    | succ n ih =>
      have hqn_pos : (0 : ℝ) < q (n + 1) := Nat.cast_pos.mpr (by omega)
      have hpow_gt : 8 < (q (n + 1) : ℝ) ^ (τ + 1) := by
        rw [Real.rpow_add_one hqn_pos.ne' τ]
        have hqn4 : (4 : ℝ) ≤ q (n + 1) := by exact_mod_cast ih.1
        nlinarith [ih.2]
      have hstep_n := hstep (n + 1) (Nat.succ_pos n)
      have hnext4R : (4 : ℝ) ≤ q (n + 2) := by linarith
      have hnext4 : 4 ≤ q (n + 2) := by exact_mod_cast hnext4R
      have hle_next : (q (n + 1) : ℝ) ≤ q (n + 2) := by
        rw [Real.rpow_add_one hqn_pos.ne' τ] at hstep_n
        nlinarith [ih.2]
      exact ⟨hnext4, ih.2.trans_le (Real.rpow_le_rpow hqn_pos.le hle_next hτ.le)⟩
  let r : ℕ → ℝ := fun n ↦ 1 / (2 * (q (n + 1) : ℝ) ^ (τ + 1))
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by
    have hqn_pos : (0 : ℝ) < q (n + 1) := Nat.cast_pos.mpr (by have := (hq_bounds n).1; omega)
    exact one_div_pos.mpr (mul_pos two_pos (Real.rpow_pos_of_pos hqn_pos (τ + 1)))
  let p : ℕ → ℤ := fun n ↦
    Nat.rec (motive := fun _ ↦ ℤ) (1 : ℤ)
      (fun k pk ↦
        ⌈(q (k + 2) : ℝ) * ((Int.cast pk + ϑ) / (q (k + 1) : ℝ) - r k + r (k + 1)) - ϑ⌉)
      n
  let c : ℕ → ℝ := fun n ↦ (Int.cast (p n) + ϑ) / (q (n + 1) : ℝ)
  let a : ℕ → ℝ := fun n ↦ c n - r n
  let b : ℕ → ℝ := fun n ↦ c n + r n
  have hab_self : ∀ n : ℕ, a n ≤ b n := fun n ↦ by dsimp [a, b]; linarith [hr_pos n]
  have hnest : ∀ n : ℕ, a n ≤ a (n + 1) ∧ b (n + 1) ≤ b n := by
    intro n
    have hqn1_pos : (0 : ℝ) < q (n + 2) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by omega) (hq_bounds (n + 1)).1)
    have hqn0_pos : (0 : ℝ) < q (n + 1) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by omega) (hq_bounds n).1)
    have hprod_prev : 2 ≤ (q (n + 2) : ℝ) * r n := by
      dsimp [r]
      have hstep_n := hstep (n + 1) (Nat.succ_pos n)
      have hpow_pos : 0 < (q (n + 1) : ℝ) ^ (τ + 1) := Real.rpow_pos_of_pos hqn0_pos (τ + 1)
      rw [mul_one_div, le_div_iff₀ (mul_pos two_pos hpow_pos)]
      linarith
    have hprod_curr : (q (n + 2) : ℝ) * r (n + 1) < 1 / 2 := by
      dsimp [r]
      have hτ_gt2 := (hq_bounds (n + 1)).2
      have hpow_eq : (q (n + 2) : ℝ) ^ (τ + 1) = (q (n + 2) : ℝ) ^ τ * (q (n + 2) : ℝ) :=
        Real.rpow_add_one hqn1_pos.ne' τ
      have hτ_pos : 0 < (q (n + 2) : ℝ) ^ τ := Real.rpow_pos_of_pos hqn1_pos τ
      rw [hpow_eq, mul_one_div, div_lt_iff₀ (mul_pos two_pos (mul_pos hτ_pos hqn1_pos))]
      nlinarith
    let A : ℝ := (q (n + 2) : ℝ) * (c n - r n + r (n + 1)) - ϑ
    let B : ℝ := (q (n + 2) : ℝ) * (c n + r n - r (n + 1)) - ϑ
    have hBA : A + 1 ≤ B := by
      have hdiff : B - A = 2 * ((q (n + 2) : ℝ) * r n - (q (n + 2) : ℝ) * r (n + 1)) := by
        dsimp [A, B]; ring
      linarith
    have hp_next : p (n + 1) = ⌈A⌉ := rfl
    have hp_lo : A ≤ Int.cast (p (n + 1)) := by rw [hp_next]; exact Int.le_ceil A
    have hp_hi : Int.cast (p (n + 1)) ≤ B := by
      rw [hp_next]
      exact (Int.ceil_lt_add_one A).le.trans hBA
    have hc_lo : c n - r n + r (n + 1) ≤ c (n + 1) := by
      dsimp [c]
      rw [le_div_iff₀ hqn1_pos]
      dsimp [A] at hp_lo
      linarith
    have hc_hi : c (n + 1) ≤ c n + r n - r (n + 1) := by
      dsimp [c]
      rw [div_le_iff₀ hqn1_pos]
      dsimp [B] at hp_hi
      linarith
    exact ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun n ↦ (hnest n).1
  have hb_anti : Antitone b := antitone_nat_of_succ_le fun n ↦ (hnest n).2
  have hab_all : ∀ m n : ℕ, a m ≤ b n := fun m n ↦
    (ha_mono (le_max_left m n)).trans
      ((hab_self (max m n)).trans (hb_anti (le_max_right m n)))
  have hbdd : BddAbove (Set.range a) := ⟨b 0, by rintro _ ⟨m, rfl⟩; exact hab_all m 0⟩
  let y : ℝ := ⨆ n : ℕ, a n
  have hy_in : ∀ n : ℕ, a n ≤ y ∧ y ≤ b n := fun n ↦
    ⟨le_ciSup hbdd n, ciSup_le fun m ↦ hab_all m n⟩
  have hq1_pos : (0 : ℝ) < q 1 := Nat.cast_pos.mpr (by omega)
  have hq1_r : (q 1 : ℝ) * r 0 < 1 / 4 := by
    dsimp [r]
    have hpow_eq : (q 1 : ℝ) ^ (τ + 1) = (q 1 : ℝ) ^ τ * (q 1 : ℝ) :=
      Real.rpow_add_one hq1_pos.ne' τ
    have hτ_pos : 0 < (q 1 : ℝ) ^ τ := Real.rpow_pos_of_pos hq1_pos τ
    rw [hpow_eq, mul_one_div, div_lt_iff₀ (mul_pos two_pos (mul_pos hτ_pos hq1_pos))]
    nlinarith
  have ha0_nonneg : 0 ≤ a 0 := by
    dsimp [a, c, p]
    rw [Int.cast_one]
    have hnum : 0 ≤ ((1 : ℝ) + ϑ) - (q 1 : ℝ) * r 0 := by linarith [hϑ.1]
    have halg : ((1 : ℝ) + ϑ) / (q 1 : ℝ) - r 0 =
        (((1 : ℝ) + ϑ) - (q 1 : ℝ) * r 0) / (q 1 : ℝ) := by field_simp [hq1_pos.ne']
    rw [halg]
    exact div_nonneg hnum hq1_pos.le
  have hb0_lt_one : b 0 < 1 := by
    dsimp [b, c, p]
    rw [Int.cast_one]
    have hq1R : (4 : ℝ) ≤ q 1 := by exact_mod_cast hq1
    have hnum : ((1 : ℝ) + ϑ) + (q 1 : ℝ) * r 0 < q 1 := by linarith [hϑ.2]
    have halg : ((1 : ℝ) + ϑ) / (q 1 : ℝ) + r 0 =
        (((1 : ℝ) + ϑ) + (q 1 : ℝ) * r 0) / (q 1 : ℝ) := by field_simp [hq1_pos.ne']
    rw [halg, div_lt_one hq1_pos]
    exact hnum
  refine ⟨y, ⟨ha0_nonneg.trans (hy_in 0).1, (hy_in 0).2.trans_lt hb0_lt_one⟩, fun j hj ↦ ?_⟩
  let n : ℕ := j - 1
  have hnj : n + 1 = j := Nat.sub_add_cancel hj
  have hqj_pos : (0 : ℝ) < q j := by
    rw [← hnj]
    exact Nat.cast_pos.mpr (by have := (hq_bounds n).1; omega)
  have hy_abs : |y - c n| ≤ r n := by
    rw [abs_le]
    have ⟨hlo, hhi⟩ := hy_in n
    dsimp [a, b] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  have hmul_eq : (q j : ℝ) * y - ϑ - Int.cast (p n) = (q j : ℝ) * (y - c n) := by
    dsimp [c]
    rw [hnj]
    field_simp [hqj_pos.ne']
    ring
  have hr_mul : (q j : ℝ) * r n = (1 / 2) * (q j : ℝ) ^ (-τ) := by
    dsimp [r]
    rw [hnj, Real.rpow_add_one hqj_pos.ne' τ, Real.rpow_neg hqj_pos.le]
    have hpow_ne : (q j : ℝ) ^ τ ≠ 0 := (Real.rpow_pos_of_pos hqj_pos τ).ne'
    field_simp [hqj_pos.ne', hpow_ne]
  have hrpow_pos : 0 < (q j : ℝ) ^ (-τ) := Real.rpow_pos_of_pos hqj_pos (-τ)
  calc Real.distInt ((q j : ℝ) * y - ϑ)
      ≤ |(q j : ℝ) * y - ϑ - Int.cast (p n)| := Real.distInt_le_abs_sub_int _ (p n)
    _ = (q j : ℝ) * |y - c n| := by rw [hmul_eq, abs_mul, abs_of_pos hqj_pos]
    _ ≤ (q j : ℝ) * r n := mul_le_mul_of_nonneg_left hy_abs hqj_pos.le
    _ = (1 / 2) * (q j : ℝ) ^ (-τ) := hr_mul
    _ < (q j : ℝ) ^ (-τ) := by linarith

/-- Nonemptiness of the inhomogeneous exponentially shrinking set
$\Lambda_d^{\boldsymbol{\theta}}(\tau)$ under explicit rapid denominator growth
$q_1 \ge 4$, $q_1^\tau > 2$, $\theta_i \in [0, 1)$, $\tau > 0$, and
$4 q_j^{\tau + 1} \le q_{j+1}$ for all $j \ge 1$. -/
theorem expShrinkingSet_nonempty_of_growth {d : ℕ} {q : ℕ → ℕ}
    {θ : EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    (hq1 : 4 ≤ q 1) (hq1τ : 2 < (q 1 : ℝ) ^ τ)
    (hθ : ∀ i : Fin d, θ i ∈ Set.Ico (0 : ℝ) 1) (hτ : 0 < τ)
    (hstep : ∀ j : ℕ, 1 ≤ j → 4 * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ)) :
    (expShrinkingSet d q θ τ).Nonempty := by
  have hex : ∀ i : Fin d, ∃ y : ℝ, y ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ j : ℕ, 1 ≤ j → Real.distInt ((q j : ℝ) * y - θ i) < (q j : ℝ) ^ (-τ) :=
    fun i ↦ exists_coord_in_Ico_distInt_lt_of_growth hq1 hq1τ (hθ i) hτ hstep
  choose y hy_mem hy_dist using hex
  exact ⟨WithLp.toLp 2 y, hy_mem, fun j hj i ↦ hy_dist i j hj⟩

end Papers.arxiv_2302_10379
