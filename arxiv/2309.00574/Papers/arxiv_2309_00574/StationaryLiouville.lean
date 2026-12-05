module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On blow-up
   conditions for nonlinear higher order evolution inequalities", arXiv:2309.00574,
   https://arxiv.org/abs/2309.00574, DOI: https://doi.org/10.1007/s00028-024-01027-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00574.MainResults

/-!
# Positive-at-Zero Blow-Up, Evolution Equations, and Stationary Liouville Theorems

Complete non-existence of global weak solutions when $f(0) > 0$, concentric open-ball initial-trace
generalizations, evolution-equation specializations, finite-time blow-up corollaries for nonzero or
ball-integral-positive initial traces, and stationary $m$-th order Liouville consequences under
standard Lean axioms for A. A. Kon'kov and A. E. Shishkov, *On blow-up conditions for nonlinear
higher order evolution inequalities* (`sn-konkov-shishkov.tex`,
`arXiv:2309.00574`).

## Main declarations
- **Non-existence when $f(0) > 0$**: `not_isGlobalWeakSolution_of_pos_zero`,
  `not_exists_globalWeakSolution_of_pos_zero` (plus `*_of_monotone_ballIntegral` and
  `*_of_eventually_ballIntegral_nonneg`).
- **Evolution-equation specializations**: `globalWeakEquationSolution_trivial_low_dim`,
  `globalWeakEquationSolution_trivial_supercritical`,
  `globalWeakEquationSolution_trivial_subcritical`,
  `not_isGlobalWeakEquationSolution_of_pos_zero`,
  `not_exists_globalWeakEquationSolution_of_pos_zero`.
- **Nonzero-initial-trace and ball-integral finite-time blow-up**:
  `not_exists_globalWeakSolution_low_dim_of_ne_zero`,
  `not_exists_globalWeakSolution_supercritical_of_ne_zero`,
  `not_exists_globalWeakSolution_subcritical_of_ne_zero`,
  `not_exists_globalWeakSolution_low_dim_of_ballIntegral_pos`,
  `not_exists_globalWeakSolution_supercritical_of_ballIntegral_pos`.
- **Stationary Liouville theorems**: `stationaryWeakSolution_ae_eq_zero_low_dim`,
  `stationaryWeakSolution_ae_eq_zero_supercritical`,
  `stationaryWeakSolution_ae_eq_zero_subcritical`,
  `not_exists_stationaryWeakSolution_of_pos_zero`.

## Source correspondence (`sn-konkov-shishkov.tex`)
- Section 1 (`\label{sec1}`, lines 273–339, 386–399): evolution
  equations, nonzero initial-trace blow-up, and stationary differential inequality consequences.
- Section 2 (`\label{main}`, lines 551–553) & Section 4 (`\label{proof}`, lines
  4006–4010): `not_isGlobalWeakSolution_of_pos_zero`, `not_exists_globalWeakSolution_of_pos_zero`.
- Section 4, Remark 3 (`\label{R3.1}`, lines 4012–4035): `*_of_monotone_ballIntegral`,
  `*_of_eventually_ballIntegral_nonneg`, `*_of_ballIntegral_pos`.

## Formalization Notes
None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2309_00574

/-! ### 1. Complete Non-Existence When $f(0) > 0$ -/

section NonExistencePosZero

/-- If the upper temporal and spatial Kiguradze–Kvinikadze integrals converge, $f(0) > 0$, and
$u_{k-1}$ has eventually nonnegative concentric open-ball integrals, then no function $u$ can be a
global weak solution of the higher-order evolution inequality on $\mathbb{R}_+^{n+1}$. -/
theorem not_isGlobalWeakSolution_of_pos_zero_of_eventually_ballIntegral_nonneg
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (hball : HasEventuallyNonnegBallIntegral n (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩))
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hf0 : 0 < f 0) :
    ¬ IsGlobalWeakSolution n k m p a uInit f u := by
  intro hu
  have htriv : IsTrivialOnHalfSpace n u := by
    rcases le_or_gt (n : ℝ) ((m : ℝ) * (1 - 1 / (k : ℝ))) with hdim | hdim
    · exact globalWeakSolution_trivial_low_dim_of_eventually_ballIntegral_nonneg
        hn hk hm hA hp hdim ha huInit hball hf ht hsp hu
    · rcases lt_or_ge (1 - (m : ℝ) / n) p with hp_gt | hp_le
      · have hγ_pos : 0 < criticalExponent n k m p := by
          rw [← generalizedCriticalExponent_one]
          exact generalizedCriticalExponent_pos hk hm hp zero_lt_one hdim
        exact globalWeakSolution_trivial_supercritical_of_eventually_ballIntegral_nonneg
          hn hk hm hA hp hdim hp_gt ha huInit hball hf ht hsp
          (hasInfiniteLowerIntegral_of_pos_zero hf hf0 hγ_pos) hu
      · exact globalWeakSolution_trivial_subcritical_of_eventually_ballIntegral_nonneg
          hn hk hm hA hp hdim hp_le ha huInit hball hf ht hsp
          (hasSubcriticalLowerLimit_of_pos_zero hf hf0 hp (hp.trans_le hp_le)) hu
  exact not_isGlobalWeakSolution_of_isTrivialOnHalfSpace_of_pos_zero hp ha hf hf0 htriv hu

/-- If the upper temporal and spatial Kiguradze–Kvinikadze integrals converge, $f(0) > 0$, and
$u_{k-1}$ has eventually nonnegative concentric open-ball integrals, then the higher-order
evolution inequality admits no global weak solutions on $\mathbb{R}_+^{n+1}$. -/
theorem not_exists_globalWeakSolution_of_pos_zero_of_eventually_ballIntegral_nonneg
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (hball : HasEventuallyNonnegBallIntegral n (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩))
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hf0 : 0 < f 0) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, IsGlobalWeakSolution n k m p a uInit f u := by
  rintro ⟨u, hu⟩
  exact not_isGlobalWeakSolution_of_pos_zero_of_eventually_ballIntegral_nonneg
    hn hk hm hA hp ha huInit hball hf ht hsp hf0 hu

/-- If the upper temporal and spatial Kiguradze–Kvinikadze integrals converge, $f(0) > 0$, and
$r \mapsto \int_{B_r(0)} u_{k-1}(x) \, dx$ is nondecreasing and nonnegative near infinity, then no
function $u$ can be a global weak solution of the higher-order evolution inequality on
$\mathbb{R}_+^{n+1}$. -/
theorem not_isGlobalWeakSolution_of_pos_zero_of_monotone_ballIntegral
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (hball : HasEventuallyMonotoneNonnegBallIntegral n (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩))
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hf0 : 0 < f 0) :
    ¬ IsGlobalWeakSolution n k m p a uInit f u :=
  not_isGlobalWeakSolution_of_pos_zero_of_eventually_ballIntegral_nonneg hn hk hm hA hp ha huInit
    hball.hasEventuallyNonnegBallIntegral hf ht hsp hf0

/-- If the upper temporal and spatial Kiguradze–Kvinikadze integrals converge, $f(0) > 0$, and
$r \mapsto \int_{B_r(0)} u_{k-1}(x) \, dx$ is nondecreasing and nonnegative near infinity, then the
higher-order evolution inequality admits no global weak solutions on $\mathbb{R}_+^{n+1}$. -/
theorem not_exists_globalWeakSolution_of_pos_zero_of_monotone_ballIntegral
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (hball : HasEventuallyMonotoneNonnegBallIntegral n (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩))
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hf0 : 0 < f 0) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, IsGlobalWeakSolution n k m p a uInit f u :=
  not_exists_globalWeakSolution_of_pos_zero_of_eventually_ballIntegral_nonneg hn hk hm hA hp ha
    huInit hball.hasEventuallyNonnegBallIntegral hf ht hsp hf0

/-- If the upper temporal and spatial Kiguradze–Kvinikadze integrals converge, $f(0) > 0$, and the
highest-order initial trace $u_{k-1}$ is a.e. nonnegative on $\mathbb{R}^n$, then no function $u$
can be a global weak solution of the higher-order evolution inequality on $\mathbb{R}_+^{n+1}$. -/
theorem not_isGlobalWeakSolution_of_pos_zero
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x)
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hf0 : 0 < f 0) :
    ¬ IsGlobalWeakSolution n k m p a uInit f u :=
  not_isGlobalWeakSolution_of_pos_zero_of_monotone_ballIntegral hn hk hm hA hp ha huInit
    (hasEventuallyMonotoneNonnegBallIntegral_of_ae_nonneg
      (huInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) huInit_nn) hf ht hsp hf0

/-- If the upper temporal and spatial Kiguradze–Kvinikadze integrals converge, $f(0) > 0$, and the
highest-order initial trace $u_{k-1}$ is a.e. nonnegative on $\mathbb{R}^n$, then the higher-order
evolution inequality admits no global weak solutions on $\mathbb{R}_+^{n+1}$. -/
theorem not_exists_globalWeakSolution_of_pos_zero
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x)
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hf0 : 0 < f 0) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, IsGlobalWeakSolution n k m p a uInit f u :=
  not_exists_globalWeakSolution_of_pos_zero_of_monotone_ballIntegral hn hk hm hA hp ha huInit
    (hasEventuallyMonotoneNonnegBallIntegral_of_ae_nonneg
      (huInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) huInit_nn) hf ht hsp hf0

end NonExistencePosZero

/-! ### 2. Evolution-Equation, Nonzero-Initial-Data, and Stationary Liouville Consequences -/

section DirectConsequences

/-- In low spatial dimensions $n \le m (1 - 1 / k)$, every global weak solution of the higher-order
evolution equation with a.e. nonnegative highest-order initial trace $u_{k-1}$ under convergent
upper temporal and spatial Kiguradze–Kvinikadze integrals is a.e. zero on $\mathbb{R}_+^{n+1}$. -/
theorem globalWeakEquationSolution_trivial_low_dim
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (hdim : (n : ℝ) ≤ (m : ℝ) * (1 - 1 / (k : ℝ)))
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x)
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hu : IsGlobalWeakEquationSolution n k m p a uInit f u) :
    IsTrivialOnHalfSpace n u :=
  globalWeakSolution_trivial_low_dim hn hk hm hA hp hdim ha huInit huInit_nn hf ht hsp
    hu.isGlobalWeakSolution

/-- In supercritical spatial dimensions $n > m (1 - 1 / k)$ with $p > \max(0, 1 - m / n)$, every
global weak solution of the higher-order evolution equation with a.e. nonnegative $u_{k-1}$ under
convergent upper Kiguradze–Kvinikadze integrals and divergent critical lower integral is a.e. zero
on $\mathbb{R}_+^{n+1}$. -/
theorem globalWeakEquationSolution_trivial_supercritical
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n)
    (hp_gt : 1 - (m : ℝ) / n < p)
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x)
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hlow : HasInfiniteLowerIntegral (criticalExponent n k m p) f)
    (hu : IsGlobalWeakEquationSolution n k m p a uInit f u) :
    IsTrivialOnHalfSpace n u :=
  globalWeakSolution_trivial_supercritical hn hk hm hA hp hdim hp_gt ha huInit huInit_nn hf ht hsp
    hlow hu.isGlobalWeakSolution

/-- In the subcritical fast-diffusion regime $n > m (1 - 1 / k)$ and $0 < p \le 1 - m / n$, every
global weak solution of the higher-order evolution equation with a.e. nonnegative $u_{k-1}$ under
convergent upper Kiguradze–Kvinikadze integrals and the subcritical lower-limit condition is a.e.
zero on $\mathbb{R}_+^{n+1}$. -/
theorem globalWeakEquationSolution_trivial_subcritical
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n)
    (hp_le : p ≤ 1 - (m : ℝ) / n)
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x)
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hlim : HasSubcriticalLowerLimit n m p f)
    (hu : IsGlobalWeakEquationSolution n k m p a uInit f u) :
    IsTrivialOnHalfSpace n u :=
  globalWeakSolution_trivial_subcritical hn hk hm hA hp hdim hp_le ha huInit huInit_nn hf ht hsp
    hlim hu.isGlobalWeakSolution

/-- When $f(0) > 0$, the upper temporal and spatial Kiguradze–Kvinikadze integrals converge, and
$u_{k-1}$ is a.e. nonnegative on $\mathbb{R}^n$, no function $u$ can be a global weak solution of
the higher-order evolution equation on $\mathbb{R}_+^{n+1}$. -/
theorem not_isGlobalWeakEquationSolution_of_pos_zero
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x)
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hf0 : 0 < f 0) :
    ¬ IsGlobalWeakEquationSolution n k m p a uInit f u :=
  fun hu ↦ not_isGlobalWeakSolution_of_pos_zero hn hk hm hA hp ha huInit huInit_nn hf ht hsp hf0
    hu.isGlobalWeakSolution

/-- When $f(0) > 0$, the upper temporal and spatial Kiguradze–Kvinikadze integrals converge, and
$u_{k-1}$ is a.e. nonnegative on $\mathbb{R}^n$, the higher-order evolution equation admits no
global weak solutions on $\mathbb{R}_+^{n+1}$. -/
theorem not_exists_globalWeakEquationSolution_of_pos_zero
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x)
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hf0 : 0 < f 0) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      IsGlobalWeakEquationSolution n k m p a uInit f u := by
  rintro ⟨u, hu⟩
  exact not_isGlobalWeakEquationSolution_of_pos_zero hn hk hm hA hp ha huInit huInit_nn hf ht hsp
    hf0 hu

/-- Non-existence (finite-time blow-up) of global weak solutions in low dimensions
$n \le m (1 - 1 / k)$ whenever $u_{k-1}$ has eventually nonnegative concentric ball integrals and a
strictly positive ball integral bounded away from zero on some dyadic shell $(R, 2 R)$. -/
theorem not_exists_globalWeakSolution_low_dim_of_ballIntegral_pos
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (hdim : (n : ℝ) ≤ (m : ℝ) * (1 - 1 / (k : ℝ)))
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (hball : HasEventuallyNonnegBallIntegral n (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩))
    (hball_pos : ∃ R c : ℝ, 0 < R ∧ 0 < c ∧
      ∀ ρ ∈ Set.Ioo R (2 * R), c ≤ ballIntegral n (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) ρ)
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, IsGlobalWeakSolution n k m p a uInit f u := by
  rintro ⟨u, hu⟩
  exact not_isGlobalWeakSolution_of_isTrivialOnHalfSpace_of_ballIntegral_pos hk hp ha huInit hf
    hball_pos (globalWeakSolution_trivial_low_dim_of_eventually_ballIntegral_nonneg
      hn hk hm hA hp hdim ha huInit hball hf ht hsp hu) hu

/-- Non-existence (finite-time blow-up) of global weak solutions in supercritical dimensions
$n > m (1 - 1 / k)$ with $p > \max(0, 1 - m / n)$ under divergent critical lower integral whenever
$u_{k-1}$ has eventually nonnegative concentric ball integrals and a strictly positive ball integral
bounded away from zero on some dyadic shell $(R, 2 R)$. -/
theorem not_exists_globalWeakSolution_supercritical_of_ballIntegral_pos
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n)
    (hp_gt : 1 - (m : ℝ) / n < p)
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (hball : HasEventuallyNonnegBallIntegral n (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩))
    (hball_pos : ∃ R c : ℝ, 0 < R ∧ 0 < c ∧
      ∀ ρ ∈ Set.Ioo R (2 * R), c ≤ ballIntegral n (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) ρ)
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hlow : HasInfiniteLowerIntegral (criticalExponent n k m p) f) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, IsGlobalWeakSolution n k m p a uInit f u := by
  rintro ⟨u, hu⟩
  exact not_isGlobalWeakSolution_of_isTrivialOnHalfSpace_of_ballIntegral_pos hk hp ha huInit hf
    hball_pos (globalWeakSolution_trivial_supercritical_of_eventually_ballIntegral_nonneg
      hn hk hm hA hp hdim hp_gt ha huInit hball hf ht hsp hlow hu) hu

/-- Non-existence (finite-time blow-up) of global weak solutions in low dimensions
$n \le m (1 - 1 / k)$ whenever the highest-order initial trace $u_{k-1}$ is a.e. nonnegative and
not a.e. zero on $\mathbb{R}^n$. -/
theorem not_exists_globalWeakSolution_low_dim_of_ne_zero
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (hdim : (n : ℝ) ≤ (m : ℝ) * (1 - 1 / (k : ℝ)))
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x)
    (huInit_ne : ¬ (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ =ᵐ[volume] 0))
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, IsGlobalWeakSolution n k m p a uInit f u := by
  rintro ⟨u, hu⟩
  exact not_isGlobalWeakSolution_of_isTrivialOnHalfSpace_of_ae_nonneg_ne_zero hk hp ha huInit hf
    huInit_nn huInit_ne
    (globalWeakSolution_trivial_low_dim hn hk hm hA hp hdim ha huInit huInit_nn hf ht hsp hu) hu

/-- Non-existence (finite-time blow-up) of global weak solutions in supercritical dimensions
$n > m (1 - 1 / k)$ with $p > \max(0, 1 - m / n)$ under divergent critical lower integral whenever
$u_{k-1}$ is a.e. nonnegative and not a.e. zero on $\mathbb{R}^n$. -/
theorem not_exists_globalWeakSolution_supercritical_of_ne_zero
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n)
    (hp_gt : 1 - (m : ℝ) / n < p)
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x)
    (huInit_ne : ¬ (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ =ᵐ[volume] 0))
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hlow : HasInfiniteLowerIntegral (criticalExponent n k m p) f) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, IsGlobalWeakSolution n k m p a uInit f u := by
  rintro ⟨u, hu⟩
  exact not_isGlobalWeakSolution_of_isTrivialOnHalfSpace_of_ae_nonneg_ne_zero hk hp ha huInit hf
    huInit_nn huInit_ne (globalWeakSolution_trivial_supercritical hn hk hm hA hp hdim hp_gt ha
      huInit huInit_nn hf ht hsp hlow hu) hu

/-- Non-existence (finite-time blow-up) of global weak solutions in the subcritical fast-diffusion
regime $n > m (1 - 1 / k)$ and $0 < p \le 1 - m / n$ under the subcritical lower-limit condition
whenever $u_{k-1}$ is a.e. nonnegative and not a.e. zero on $\mathbb{R}^n$. -/
theorem not_exists_globalWeakSolution_subcritical_of_ne_zero
    {n k m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n)
    (hp_le : p ≤ 1 - (m : ℝ) / n)
    (ha : IsAdmissibleOperator n m A p a)
    (huInit : ∀ i : Fin k, MemLocLpSpace n 1 (uInit i))
    (huInit_nn : ∀ᵐ x ∂volume, 0 ≤ uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ x)
    (huInit_ne : ¬ (uInit ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ =ᵐ[volume] 0))
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hlim : HasSubcriticalLowerLimit n m p f) :
    ¬ ∃ u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, IsGlobalWeakSolution n k m p a uInit f u := by
  rintro ⟨u, hu⟩
  exact not_isGlobalWeakSolution_of_isTrivialOnHalfSpace_of_ae_nonneg_ne_zero hk hp ha huInit hf
    huInit_nn huInit_ne (globalWeakSolution_trivial_subcritical hn hk hm hA hp hdim hp_le ha
      huInit huInit_nn hf ht hsp hlim hu) hu

/-- Stationary Liouville theorem in low dimensions via time-independent lifting of order
$k \ge 2$ (without any sign restriction on $v$): if $n \le m (1 - 1 / k)$ and the upper temporal
and spatial Kiguradze–Kvinikadze integrals converge, then every weak solution $v$ of the stationary
$m$-th order differential inequality on $\mathbb{R}^n$ is a.e. zero. -/
theorem stationaryWeakSolution_ae_eq_zero_low_dim
    {n k m : ℕ} {A p : ℝ}
    {a₀ : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {f : ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 1 ≤ n) (hk : 2 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (hdim : (n : ℝ) ≤ (m : ℝ) * (1 - 1 / (k : ℝ)))
    (ha₀ : IsAdmissibleStationaryOperator n m A p a₀)
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hv : IsStationaryWeakSolution n m p a₀ f v) :
    v =ᵐ[volume] 0 := by
  have hk1 : 1 ≤ k := by omega
  have hk_ne : k - 1 ≠ 0 := by omega
  have htriv := globalWeakSolution_trivial_low_dim hn hk1 hm hA hp hdim ha₀.isAdmissibleOperator
    (hv.memLocLpSpace_const_time_init (k := k))
    (Filter.Eventually.of_forall fun _ ↦ by simp [hk_ne]) hf ht hsp
    (hv.isGlobalWeakSolution_const_time hk1 hp ha₀)
  exact isTrivialOnHalfSpace_const_time_iff.mp htriv

/-- Stationary Liouville theorem in supercritical dimensions via time-independent lifting of order
$k \ge 2$ (without any sign restriction on $v$): if $n > m (1 - 1 / k)$,
$p > \max(0, 1 - m / n)$, the upper temporal and spatial Kiguradze–Kvinikadze integrals converge,
and the critical lower integral diverges, then every weak solution $v$ of the stationary $m$-th
order differential inequality on $\mathbb{R}^n$ is a.e. zero. -/
theorem stationaryWeakSolution_ae_eq_zero_supercritical
    {n k m : ℕ} {A p : ℝ}
    {a₀ : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {f : ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 1 ≤ n) (hk : 2 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n)
    (hp_gt : 1 - (m : ℝ) / n < p)
    (ha₀ : IsAdmissibleStationaryOperator n m A p a₀)
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hlow : HasInfiniteLowerIntegral (criticalExponent n k m p) f)
    (hv : IsStationaryWeakSolution n m p a₀ f v) :
    v =ᵐ[volume] 0 := by
  have hk1 : 1 ≤ k := by omega
  have hk_ne : k - 1 ≠ 0 := by omega
  have htriv := globalWeakSolution_trivial_supercritical hn hk1 hm hA hp hdim hp_gt
    ha₀.isAdmissibleOperator (hv.memLocLpSpace_const_time_init (k := k))
    (Filter.Eventually.of_forall fun _ ↦ by simp [hk_ne]) hf ht hsp hlow
    (hv.isGlobalWeakSolution_const_time hk1 hp ha₀)
  exact isTrivialOnHalfSpace_const_time_iff.mp htriv

/-- Stationary Liouville theorem in the subcritical fast-diffusion regime via time-independent
lifting of order $k \ge 2$ (without any sign restriction on $v$): if $n > m (1 - 1 / k)$,
$0 < p \le 1 - m / n$, the upper temporal and spatial Kiguradze–Kvinikadze integrals converge, and
the subcritical lower-limit condition holds, then every weak solution $v$ of the stationary $m$-th
order differential inequality on $\mathbb{R}^n$ is a.e. zero. -/
theorem stationaryWeakSolution_ae_eq_zero_subcritical
    {n k m : ℕ} {A p : ℝ}
    {a₀ : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {f : ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 1 ≤ n) (hk : 2 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (hdim : (m : ℝ) * (1 - 1 / (k : ℝ)) < n)
    (hp_le : p ≤ 1 - (m : ℝ) / n)
    (ha₀ : IsAdmissibleStationaryOperator n m A p a₀)
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hlim : HasSubcriticalLowerLimit n m p f)
    (hv : IsStationaryWeakSolution n m p a₀ f v) :
    v =ᵐ[volume] 0 := by
  have hk1 : 1 ≤ k := by omega
  have hk_ne : k - 1 ≠ 0 := by omega
  have htriv := globalWeakSolution_trivial_subcritical hn hk1 hm hA hp hdim hp_le
    ha₀.isAdmissibleOperator (hv.memLocLpSpace_const_time_init (k := k))
    (Filter.Eventually.of_forall fun _ ↦ by simp [hk_ne]) hf ht hsp hlim
    (hv.isGlobalWeakSolution_const_time hk1 hp ha₀)
  exact isTrivialOnHalfSpace_const_time_iff.mp htriv

/-- When $f(0) > 0$ and the upper temporal (of some order $k \ge 2$) and spatial
Kiguradze–Kvinikadze integrals converge, the stationary $m$-th order differential inequality admits
no weak solutions on $\mathbb{R}^n$. -/
theorem not_exists_stationaryWeakSolution_of_pos_zero
    {n k m : ℕ} {A p : ℝ}
    {a₀ : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {f : ℝ → ℝ}
    (hn : 1 ≤ n) (hk : 2 ≤ k) (hm : 1 ≤ m) (hA : 0 < A) (hp : 0 < p)
    (ha₀ : IsAdmissibleStationaryOperator n m A p a₀)
    (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f)
    (hsp : HasFiniteUpperSpaceIntegral m p f)
    (hf0 : 0 < f 0) :
    ¬ ∃ v : EuclideanSpace ℝ (Fin n) → ℝ, IsStationaryWeakSolution n m p a₀ f v := by
  rintro ⟨v, hv⟩
  have hk1 : 1 ≤ k := by omega
  have hk_ne : k - 1 ≠ 0 := by omega
  exact not_isGlobalWeakSolution_of_pos_zero hn hk1 hm hA hp ha₀.isAdmissibleOperator
    (hv.memLocLpSpace_const_time_init (k := k))
    (Filter.Eventually.of_forall fun _ ↦ by simp [hk_ne]) hf ht hsp hf0
    (hv.isGlobalWeakSolution_const_time hk1 hp ha₀)

end DirectConsequences

end Papers.arxiv_2309_00574
