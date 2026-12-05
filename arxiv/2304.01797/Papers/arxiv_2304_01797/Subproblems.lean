module

public import PaperLib.Optimization.SparseSphere.Basic
public import Papers.arxiv_2304_01797.Defs

/-!
# Finite-Difference Gradient Estimators, Local Feasible Sets, and LP Subproblems

Subproblem primitives and topological/convexity properties for `SZO-LP`:

1. **Forward finite-difference gradient estimators**: standard basis vectors `coordVec`,
   `gradApprox`, and `gradError`.
2. **Lipschitz aggregates and step-size radii**: `lMax`, repaired `mMax` (including $M_0$),
   constraint-only `mMaxConstraints`, finite-difference radius `nuStep`, safety-ball radius
   `lStar`, safe finite-difference radius `nuStar`, and constant step length `stepGamma`.
3. **Quadratic local feasible sets and LP subproblems**: `localFeasibleSet` (convexity,
   closedness, and compactness), `lpFeasibleSet` (closedness and compactness), `IsLPOpt`,
   `HasLPDescent`, and deterministic subproblem solver `lpSolve`.

## Main declarations

- `Papers.arxiv_2304_01797.coordVec`, `Papers.arxiv_2304_01797.gradApprox`,
  `Papers.arxiv_2304_01797.gradError`.
- `Papers.arxiv_2304_01797.lMax`, `Papers.arxiv_2304_01797.mMax`,
  `Papers.arxiv_2304_01797.mMaxConstraints`, `Papers.arxiv_2304_01797.nuStep`,
  `Papers.arxiv_2304_01797.lStar`, `Papers.arxiv_2304_01797.nuStar`,
  `Papers.arxiv_2304_01797.stepGamma`.
- `Papers.arxiv_2304_01797.localFeasibleSet`,
  `Papers.arxiv_2304_01797.convex_localFeasibleSet`,
  `Papers.arxiv_2304_01797.isCompact_localFeasibleSet`,
  `Papers.arxiv_2304_01797.lpFeasibleSet`, `Papers.arxiv_2304_01797.IsLPOpt`,
  `Papers.arxiv_2304_01797.HasLPDescent`, `Papers.arxiv_2304_01797.lpSolve`.

## Source correspondence

Corresponds to Sections 2 and 3.1–3.2 of Baiwei Guo, Yang Wang, Yuning Jiang, Maryam Kamgarpour,
and Giancarlo Ferrari-Trecate, *Safe Zeroth-Order Optimization Using Linear Programs*
(`root.tex`, `arXiv:2304.01797`):
- Section 2 (`L_{\max}`, `M_{\max}`): `lMax`, `mMax`, `mMaxConstraints`.
- Equations `(4)`, `(6)`, `(7)`, `(10)`: `gradApprox`,
  `gradError`, `nuStep`, `lStar`, `nuStar`, `localFeasibleSet`, `stepGamma`, `lpFeasibleSet`,
  `IsLPOpt`, `HasLPDescent`, `lpSolve`.

## Formalization Notes

Section 2 defines $M_{\max} = \max_{i \ge 1} M_i$ omitting $M_0$. Here `mMax` includes $M_0$
($\max_{0 \le i \le m} M_i$), while `mMaxConstraints` retains $\max_{1 \le i \le m} M_i$ to record
the counterexamples where omission of $M_0$ breaks Lemma 1, Proposition 1, Lemma 2, and Theorem 2.
-/

@[expose] public section

open Filter Set Metric
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2304_01797

section Subproblems

variable {d m : ℕ}

/-- The $j$-th standard coordinate basis vector $e_j \in \mathbb{R}^d$. -/
noncomputable def coordVec (j : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single j (1 : ℝ)

/-- Definitional unfolding of `coordVec`. -/
theorem coordVec_def (j : Fin d) :
    coordVec j = EuclideanSpace.single j (1 : ℝ) := rfl

@[simp, grind =]
theorem coordVec_apply (j k : Fin d) :
    coordVec j k = if k = j then 1 else 0 := by
  simp [coordVec_def, PiLp.single_apply]

@[simp, grind =]
theorem norm_coordVec (j : Fin d) : ‖coordVec j‖ = 1 := by
  simp [coordVec_def]

@[simp, grind =]
theorem inner_coordVec_right (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ⟪v, coordVec j⟫_ℝ = v j := by
  simp [coordVec_def, EuclideanSpace.inner_single_right]

/-- Forward coordinate finite-difference gradient estimator
$\nabla^\nu g(x) = \sum_{j=1}^d \frac{g(x + \nu e_j) - g(x)}{\nu} e_j$. -/
noncomputable def gradApprox (g : EuclideanSpace ℝ (Fin d) → ℝ) (ν : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin d, ((g (x + ν • coordVec j) - g x) / ν) • coordVec j

/-- Definitional unfolding of `gradApprox`. -/
theorem gradApprox_def (g : EuclideanSpace ℝ (Fin d) → ℝ) (ν : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradApprox g ν x = ∑ j : Fin d, ((g (x + ν • coordVec j) - g x) / ν) • coordVec j := rfl

@[simp, grind =]
theorem gradApprox_apply (g : EuclideanSpace ℝ (Fin d) → ℝ) (ν : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    gradApprox g ν x k = (g (x + ν • coordVec k) - g x) / ν := by
  rw [← inner_coordVec_right, gradApprox_def, sum_inner, Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- Finite-difference gradient estimation error
$\Delta^\nu_g(x) = \nabla^\nu g(x) - \nabla g(x)$. -/
noncomputable def gradError (g : EuclideanSpace ℝ (Fin d) → ℝ) (ν : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  gradApprox g ν x - ∇ g x

/-- Definitional unfolding of `gradError`. -/
theorem gradError_def (g : EuclideanSpace ℝ (Fin d) → ℝ) (ν : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradError g ν x = gradApprox g ν x - ∇ g x := rfl

/-- Maximum constraint value-Lipschitz constant $L_{\max} = \max_{1 \le i \le m} L_i$. -/
noncomputable def lMax [NeZero m] (L : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty L

/-- Definitional unfolding of `lMax`. -/
theorem lMax_def [NeZero m] (L : Fin m → ℝ) :
    lMax L = Finset.univ.sup' Finset.univ_nonempty L := rfl

/-- Each constraint constant `L i` is bounded above by `lMax L`. -/
theorem le_lMax [NeZero m] (L : Fin m → ℝ) (i : Fin m) : L i ≤ lMax L :=
  Finset.le_sup' L (Finset.mem_univ i)

/-- Positivity of `lMax L` when all constraint constants `L i` are positive. -/
theorem lMax_pos [NeZero m] {L : Fin m → ℝ} (hL : ∀ i : Fin m, 0 < L i) : 0 < lMax L :=
  lt_of_lt_of_le (hL 0) (le_lMax L 0)

/-- Maximum gradient-Lipschitz constant
$M_{\max} = \max(M_0, \max_{1 \le i \le m} M_i)$ across both the objective and constraints. -/
noncomputable def mMax [NeZero m] (M₀ : ℝ) (M : Fin m → ℝ) : ℝ :=
  max M₀ (Finset.univ.sup' Finset.univ_nonempty M)

/-- Definitional unfolding of `mMax`. -/
theorem mMax_def [NeZero m] (M₀ : ℝ) (M : Fin m → ℝ) :
    mMax M₀ M = max M₀ (Finset.univ.sup' Finset.univ_nonempty M) := rfl

/-- The objective gradient-Lipschitz constant `M₀` is bounded above by `mMax M₀ M`. -/
theorem le_mMax_obj [NeZero m] (M₀ : ℝ) (M : Fin m → ℝ) : M₀ ≤ mMax M₀ M :=
  le_max_left _ _

/-- Each constraint gradient-Lipschitz constant `M i` is bounded above by `mMax M₀ M`. -/
theorem le_mMax [NeZero m] (M₀ : ℝ) (M : Fin m → ℝ) (i : Fin m) : M i ≤ mMax M₀ M :=
  le_trans (Finset.le_sup' M (Finset.mem_univ i)) (le_max_right _ _)

/-- Positivity of `mMax M₀ M` when `0 < M₀`. -/
theorem mMax_pos [NeZero m] {M₀ : ℝ} (hM₀ : 0 < M₀) (M : Fin m → ℝ) : 0 < mMax M₀ M :=
  lt_of_lt_of_le hM₀ (le_mMax_obj M₀ M)

/-- Constraint-only maximum gradient-Lipschitz constant
$M_{\max}^{\mathrm{con}} = \max_{1 \le i \le m} M_i$. -/
noncomputable def mMaxConstraints [NeZero m] (M : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty M

/-- Definitional unfolding of `mMaxConstraints`. -/
theorem mMaxConstraints_def [NeZero m] (M : Fin m → ℝ) :
    mMaxConstraints M = Finset.univ.sup' Finset.univ_nonempty M := rfl

/-- Each constraint constant `M i` is bounded above by `mMaxConstraints M`. -/
theorem le_mMaxConstraints [NeZero m] (M : Fin m → ℝ) (i : Fin m) :
    M i ≤ mMaxConstraints M :=
  Finset.le_sup' M (Finset.mem_univ i)

/-- Positivity of `mMaxConstraints M` when all `M i` are positive. -/
theorem mMaxConstraints_pos [NeZero m] {M : Fin m → ℝ} (hM : ∀ i : Fin m, 0 < M i) :
    0 < mMaxConstraints M :=
  lt_of_lt_of_le (hM 0) (le_mMaxConstraints M 0)

/-- Finite-difference radius $\nu(\epsilon) = \frac{2\epsilon}{\sqrt{d}\,M_{\max}}$. -/
noncomputable def nuStep (d : ℕ) (Mmax ε : ℝ) : ℝ :=
  2 * ε / (Real.sqrt d * Mmax)

/-- Definitional unfolding of `nuStep`. -/
theorem nuStep_def (d : ℕ) (Mmax ε : ℝ) :
    nuStep d Mmax ε = 2 * ε / (Real.sqrt d * Mmax) := rfl

/-- Strict positivity of `nuStep d Mmax ε` when `d ≠ 0`, `0 < Mmax`, and `0 < ε`. -/
theorem nuStep_pos [NeZero d] {Mmax ε : ℝ} (hM : 0 < Mmax) (hε : 0 < ε) :
    0 < nuStep d Mmax ε := by
  have hd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  exact div_pos (by linarith) (mul_pos hd hM)

/-- Monotonicity of `nuStep d Mmax` in $\epsilon$. -/
theorem nuStep_mono (d : ℕ) {Mmax ε₁ ε₂ : ℝ} (hM : 0 ≤ Mmax) (hε : ε₁ ≤ ε₂) :
    nuStep d Mmax ε₁ ≤ nuStep d Mmax ε₂ := by
  rw [nuStep_def, nuStep_def]
  exact div_le_div_of_nonneg_right (by linarith) (mul_nonneg (Real.sqrt_nonneg d) hM)

/-- Strict-feasibility radius $l^*(x) = \min_{1 \le i \le m} (-f_i(x)) / L_{\max}$. -/
noncomputable def lStar [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Lmax : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ -f i x / Lmax

/-- Definitional unfolding of `lStar`. -/
theorem lStar_def [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Lmax : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lStar f Lmax x = Finset.univ.inf' Finset.univ_nonempty fun i ↦ -f i x / Lmax := rfl

/-- Every constraint satisfies `lStar f Lmax x ≤ -f i x / Lmax`. -/
theorem lStar_le [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Lmax : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    lStar f Lmax x ≤ -f i x / Lmax :=
  Finset.inf'_le (fun i ↦ -f i x / Lmax) (Finset.mem_univ i)

/-- If `0 < Lmax`, then `lStar f Lmax x * Lmax ≤ -f i x` for every `i`. -/
theorem lStar_mul_le [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    {Lmax : ℝ} (hL : 0 < Lmax) (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    lStar f Lmax x * Lmax ≤ -f i x :=
  (le_div_iff₀ hL).mp (lStar_le f Lmax x i)

/-- Positivity of `lStar f Lmax x` when `x` is strictly feasible and `0 < Lmax`. -/
theorem lStar_pos [NeZero m] {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Lmax : ℝ} (hL : 0 < Lmax) {x : EuclideanSpace ℝ (Fin d)} (hx : IsStrictlyFeasible f x) :
    0 < lStar f Lmax x := by
  rw [lStar_def, Finset.lt_inf'_iff]
  intro i _
  exact div_pos (neg_pos.mpr (hx i)) hL

/-- Safe finite-difference radius
$\nu^*(x, \epsilon) = \min\{l^*(x) / \sqrt{d},\, \nu(\epsilon)\}$. -/
noncomputable def nuStar [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Lmax Mmax : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : ℝ :=
  min (lStar f Lmax x / Real.sqrt d) (nuStep d Mmax ε)

/-- Definitional unfolding of `nuStar`. -/
theorem nuStar_def [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Lmax Mmax : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    nuStar f Lmax Mmax x ε = min (lStar f Lmax x / Real.sqrt d) (nuStep d Mmax ε) := rfl

/-- Bound `nuStar f Lmax Mmax x ε ≤ lStar f Lmax x / Real.sqrt d`. -/
theorem nuStar_le_lStar_div_sqrt [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Lmax Mmax : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    nuStar f Lmax Mmax x ε ≤ lStar f Lmax x / Real.sqrt d :=
  min_le_left _ _

/-- Bound `nuStar f Lmax Mmax x ε ≤ nuStep d Mmax ε`. -/
theorem nuStar_le_nuStep [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Lmax Mmax : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    nuStar f Lmax Mmax x ε ≤ nuStep d Mmax ε :=
  min_le_right _ _

/-- Bound `nuStar f Lmax Mmax x ε ≤ lStar f Lmax x` when `d ≠ 0`, `0 < Lmax`, and `x` is
strictly feasible (since `1 ≤ Real.sqrt d`). -/
theorem nuStar_le_lStar [NeZero d] [NeZero m] {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Lmax : ℝ} (hL : 0 < Lmax) (Mmax : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : IsStrictlyFeasible f x) (ε : ℝ) :
    nuStar f Lmax Mmax x ε ≤ lStar f Lmax x := by
  have hd1 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos d))
  have hl0 : 0 ≤ lStar f Lmax x := (lStar_pos hL hx).le
  exact (nuStar_le_lStar_div_sqrt f Lmax Mmax x ε).trans (div_le_self hl0 hd1)

/-- Positivity of `nuStar` when `d ≠ 0`, `0 < Lmax`, `0 < Mmax`, `0 < ε`, and `x` is strictly
feasible. -/
theorem nuStar_pos [NeZero d] [NeZero m] {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Lmax Mmax ε : ℝ} (hL : 0 < Lmax) (hM : 0 < Mmax) (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin d)} (hx : IsStrictlyFeasible f x) :
    0 < nuStar f Lmax Mmax x ε := by
  have hd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  exact lt_min (div_pos (lStar_pos hL hx) hd) (nuStep_pos hM hε)

/-- Quadratic local feasible set $\mathcal{S}(x, \epsilon) = \bigcap_{i=1}^m \{y : f_i(x) +
\langle \nabla^{\nu^*(x,\epsilon)} f_i(x), y - x \rangle + 2 M_i \|y - x\|^2 \le 0\}$. -/
def localFeasibleSet [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Lmax Mmax : ℝ) (M : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i : Fin m,
    f i x + ⟪gradApprox (f i) (nuStar f Lmax Mmax x ε) x, y - x⟫_ℝ +
      2 * M i * ‖y - x‖ ^ 2 ≤ 0}

/-- Definitional unfolding of `localFeasibleSet`. -/
theorem localFeasibleSet_def [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Lmax Mmax : ℝ) (M : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    localFeasibleSet f Lmax Mmax M x ε =
      {y | ∀ i : Fin m,
        f i x + ⟪gradApprox (f i) (nuStar f Lmax Mmax x ε) x, y - x⟫_ℝ +
          2 * M i * ‖y - x‖ ^ 2 ≤ 0} := rfl

@[simp, grind =]
theorem mem_localFeasibleSet_iff [NeZero m] {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Lmax Mmax : ℝ} {M : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ localFeasibleSet f Lmax Mmax M x ε ↔
      ∀ i : Fin m, f i x + ⟪gradApprox (f i) (nuStar f Lmax Mmax x ε) x, y - x⟫_ℝ +
        2 * M i * ‖y - x‖ ^ 2 ≤ 0 := Iff.rfl

/-- Every feasible center `x ∈ feasibleSet f` belongs to `localFeasibleSet f Lmax Mmax M x ε`. -/
theorem self_mem_localFeasibleSet [NeZero m] {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (Lmax Mmax : ℝ) (M : Fin m → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ feasibleSet f)
    (ε : ℝ) : x ∈ localFeasibleSet f Lmax Mmax M x ε := fun i ↦ by
  simpa [mem_feasibleSet_iff] using hx i

/-- Convexity of `localFeasibleSet` when all quadratic coefficients `M i` are nonnegative. -/
theorem convex_localFeasibleSet [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Lmax Mmax : ℝ) {M : Fin m → ℝ} (hM : ∀ i : Fin m, 0 ≤ M i)
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Convex ℝ (localFeasibleSet f Lmax Mmax M x ε) := by
  intro y hy z hz a b ha hb hab i
  simp only [mem_localFeasibleSet_iff] at hy hz ⊢
  set g := gradApprox (f i) (nuStar f Lmax Mmax x ε) x
  have hdiff : (a • y + b • z) - x = a • (y - x) + b • (z - x) := by
    calc (a • y + b • z) - x
        = (a • y + b • z) - (a + b) • x := by rw [hab, one_smul]
      _ = a • (y - x) + b • (z - x) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hnorm_le : ‖(a • y + b • z) - x‖ ≤ a * ‖y - x‖ + b * ‖z - x‖ := by
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖(a • y + b • z) - x‖ ^ 2 ≤ a * ‖y - x‖ ^ 2 + b * ‖z - x‖ ^ 2 := by
    have hsq1 : ‖(a • y + b • z) - x‖ ^ 2 ≤ (a * ‖y - x‖ + b * ‖z - x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hsq2 : (a * ‖y - x‖ + b * ‖z - x‖) ^ 2 ≤ a * ‖y - x‖ ^ 2 + b * ‖z - x‖ ^ 2 := by
      have hid : a * ‖y - x‖ ^ 2 + b * ‖z - x‖ ^ 2 - (a * ‖y - x‖ + b * ‖z - x‖) ^ 2 =
          a * b * (‖y - x‖ - ‖z - x‖) ^ 2 := by
        calc a * ‖y - x‖ ^ 2 + b * ‖z - x‖ ^ 2 - (a * ‖y - x‖ + b * ‖z - x‖) ^ 2
            = (a + b) * (a * ‖y - x‖ ^ 2 + b * ‖z - x‖ ^ 2) -
                (a * ‖y - x‖ + b * ‖z - x‖) ^ 2 := by rw [hab, one_mul]
          _ = a * b * (‖y - x‖ - ‖z - x‖) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖y - x‖ - ‖z - x‖))]
    exact hsq1.trans hsq2
  have hinner : ⟪g, (a • y + b • z) - x⟫_ℝ = a * ⟪g, y - x⟫_ℝ + b * ⟪g, z - x⟫_ℝ := by
    rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hquad : 2 * M i * ‖(a • y + b • z) - x‖ ^ 2 ≤
      a * (2 * M i * ‖y - x‖ ^ 2) + b * (2 * M i * ‖z - x‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hsq (by linarith [hM i] : 0 ≤ 2 * M i)
    linarith
  have hval : f i x = a * f i x + b * f i x := by
    rw [← add_mul, hab, one_mul]
  nlinarith [hy i, hz i]

/-- Closedness of `localFeasibleSet`. -/
theorem isClosed_localFeasibleSet [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Lmax Mmax : ℝ) (M : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    IsClosed (localFeasibleSet f Lmax Mmax M x ε) := by
  have heq : localFeasibleSet f Lmax Mmax M x ε = ⋂ i : Fin m,
      {y | f i x + ⟪gradApprox (f i) (nuStar f Lmax Mmax x ε) x, y - x⟫_ℝ +
        2 * M i * ‖y - x‖ ^ 2 ≤ 0} := by
    ext y; simp [mem_localFeasibleSet_iff]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  fun_prop

/-- Compactness of `localFeasibleSet` when all `M i > 0`. -/
theorem isCompact_localFeasibleSet [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Lmax Mmax : ℝ) {M : Fin m → ℝ} (hM : ∀ i : Fin m, 0 < M i)
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    IsCompact (localFeasibleSet f Lmax Mmax M x ε) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_localFeasibleSet f Lmax Mmax M x ε) ?_
  let g := gradApprox (f 0) (nuStar f Lmax Mmax x ε) x
  let R : ℝ := max 1 ((|f 0 x| + ‖g‖) / (2 * M 0))
  refine isBounded_iff_subset_closedBall x |>.mpr ⟨R, fun y hy ↦ ?_⟩
  have h0 := (mem_localFeasibleSet_iff.mp hy) 0
  have hcs : -⟪g, y - x⟫_ℝ ≤ ‖g‖ * ‖y - x‖ := by
    calc -⟪g, y - x⟫_ℝ ≤ |⟪g, y - x⟫_ℝ| := neg_le_abs _
      _ ≤ ‖g‖ * ‖y - x‖ := abs_real_inner_le_norm g (y - x)
  have hquad : 2 * M 0 * ‖y - x‖ ^ 2 ≤ |f 0 x| + ‖g‖ * ‖y - x‖ := by
    have hf : -f 0 x ≤ |f 0 x| := neg_le_abs _
    linarith
  rw [mem_closedBall, dist_eq_norm]
  by_cases h1 : ‖y - x‖ ≤ 1
  · exact h1.trans (le_max_left _ _)
  · push Not at h1
    have hpos : 0 < ‖y - x‖ := by linarith
    have hdiv : 2 * M 0 * ‖y - x‖ ≤ |f 0 x| + ‖g‖ := by
      have hmul : 2 * M 0 * ‖y - x‖ ^ 2 ≤ (|f 0 x| + ‖g‖) * ‖y - x‖ := by
        nlinarith [abs_nonneg (f 0 x)]
      nlinarith
    have hbound : ‖y - x‖ ≤ (|f 0 x| + ‖g‖) / (2 * M 0) :=
      (le_div_iff₀ (by linarith [hM 0])).mpr (by linarith)
    exact hbound.trans (le_max_right _ _)

/-- Safe constant step length $\gamma(\epsilon) = \frac{\epsilon}{4(M_{\max} + L_{\max})}$. -/
noncomputable def stepGamma (Lmax Mmax ε : ℝ) : ℝ :=
  ε / (4 * (Mmax + Lmax))

/-- Definitional unfolding of `stepGamma`. -/
theorem stepGamma_def (Lmax Mmax ε : ℝ) :
    stepGamma Lmax Mmax ε = ε / (4 * (Mmax + Lmax)) := rfl

/-- Positivity of `stepGamma Lmax Mmax ε` when `0 < Lmax`, `0 < Mmax`, and `0 < ε`. -/
theorem stepGamma_pos {Lmax Mmax ε : ℝ} (hL : 0 < Lmax) (hM : 0 < Mmax) (hε : 0 < ε) :
    0 < stepGamma Lmax Mmax ε :=
  div_pos hε (by linarith)

/-- Feasible set of the LP subproblem `LP(x, ε)`:
$\{s \in \mathbb{R}^d : \|s\|_1 \le 1,\; \forall i \in \mathcal{A}(x, \epsilon),\,
\langle \nabla^{\nu^*(x,\epsilon)} f_i(x), s \rangle + 2\epsilon \le 0\}$. -/
def lpFeasibleSet [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Lmax Mmax : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {s | EuclideanSpace.l1Norm s ≤ 1 ∧
    ∀ i ∈ nearActiveSet f x ε,
      ⟪gradApprox (f i) (nuStar f Lmax Mmax x ε) x, s⟫_ℝ + 2 * ε ≤ 0}

/-- Definitional unfolding of `lpFeasibleSet`. -/
theorem lpFeasibleSet_def [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Lmax Mmax : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    lpFeasibleSet f Lmax Mmax x ε =
      {s | EuclideanSpace.l1Norm s ≤ 1 ∧
        ∀ i ∈ nearActiveSet f x ε,
          ⟪gradApprox (f i) (nuStar f Lmax Mmax x ε) x, s⟫_ℝ + 2 * ε ≤ 0} := rfl

@[simp, grind =]
theorem mem_lpFeasibleSet_iff [NeZero m] {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Lmax Mmax : ℝ} {x : EuclideanSpace ℝ (Fin d)} {ε : ℝ} {s : EuclideanSpace ℝ (Fin d)} :
    s ∈ lpFeasibleSet f Lmax Mmax x ε ↔
      EuclideanSpace.l1Norm s ≤ 1 ∧
      ∀ i ∈ nearActiveSet f x ε,
        ⟪gradApprox (f i) (nuStar f Lmax Mmax x ε) x, s⟫_ℝ + 2 * ε ≤ 0 := Iff.rfl

/-- Every vector in `lpFeasibleSet` has Euclidean norm at most `1`. -/
theorem norm_le_one_of_mem_lpFeasibleSet [NeZero m] {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {Lmax Mmax : ℝ} {x : EuclideanSpace ℝ (Fin d)} {ε : ℝ} {s : EuclideanSpace ℝ (Fin d)}
    (hs : s ∈ lpFeasibleSet f Lmax Mmax x ε) : ‖s‖ ≤ 1 :=
  (EuclideanSpace.norm_le_l1Norm s).trans hs.1

/-- Closedness of `lpFeasibleSet`. -/
theorem isClosed_lpFeasibleSet [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Lmax Mmax : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    IsClosed (lpFeasibleSet f Lmax Mmax x ε) := by
  have h1 : IsClosed {s : EuclideanSpace ℝ (Fin d) | EuclideanSpace.l1Norm s ≤ 1} :=
    isClosed_le EuclideanSpace.continuous_l1Norm continuous_const
  have h2 : IsClosed (⋂ i ∈ nearActiveSet f x ε,
      {s : EuclideanSpace ℝ (Fin d) |
        ⟪gradApprox (f i) (nuStar f Lmax Mmax x ε) x, s⟫_ℝ + 2 * ε ≤ 0}) := by
    refine isClosed_biInter fun i _ ↦ isClosed_le ?_ continuous_const
    fun_prop
  have heq : lpFeasibleSet f Lmax Mmax x ε =
      {s | EuclideanSpace.l1Norm s ≤ 1} ∩
        ⋂ i ∈ nearActiveSet f x ε,
          {s | ⟪gradApprox (f i) (nuStar f Lmax Mmax x ε) x, s⟫_ℝ + 2 * ε ≤ 0} := by
    ext s; simp [mem_lpFeasibleSet_iff]
  rw [heq]
  exact h1.inter h2

/-- Compactness of `lpFeasibleSet` inside `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_lpFeasibleSet [NeZero m] (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (Lmax Mmax : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    IsCompact (lpFeasibleSet f Lmax Mmax x ε) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_lpFeasibleSet f Lmax Mmax x ε) ?_
  refine isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d)) |>.mpr ⟨1, fun s hs ↦ ?_⟩
  simpa [mem_closedBall, dist_zero_right] using norm_le_one_of_mem_lpFeasibleSet hs

/-- Optimality predicate for a solution `s` of the LP subproblem `LP(x, ε)`. -/
def IsLPOpt [NeZero m] (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (Lmax Mmax : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (s : EuclideanSpace ℝ (Fin d)) : Prop :=
  s ∈ lpFeasibleSet f Lmax Mmax x ε ∧
    IsMinOn (fun s' ↦ ⟪gradApprox f₀ (nuStar f Lmax Mmax x ε) x, s'⟫_ℝ)
      (lpFeasibleSet f Lmax Mmax x ε) s

/-- Definitional unfolding of `IsLPOpt`. -/
theorem isLPOpt_def [NeZero m] (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (Lmax Mmax : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    IsLPOpt f₀ f Lmax Mmax x ε s = (s ∈ lpFeasibleSet f Lmax Mmax x ε ∧
      IsMinOn (fun s' ↦ ⟪gradApprox f₀ (nuStar f Lmax Mmax x ε) x, s'⟫_ℝ)
        (lpFeasibleSet f Lmax Mmax x ε) s) := rfl

@[simp, grind =]
theorem isLPOpt_iff [NeZero m] {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {Lmax Mmax : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {ε : ℝ} {s : EuclideanSpace ℝ (Fin d)} :
    IsLPOpt f₀ f Lmax Mmax x ε s ↔
      s ∈ lpFeasibleSet f Lmax Mmax x ε ∧
        IsMinOn (fun s' ↦ ⟪gradApprox f₀ (nuStar f Lmax Mmax x ε) x, s'⟫_ℝ)
          (lpFeasibleSet f Lmax Mmax x ε) s := Iff.rfl

/-- Sufficient-descent predicate for `LP(x, ε)`: there exists a feasible `s ∈ lpFeasibleSet`
with $\langle \nabla^{\nu^*(x,\epsilon)} f_0(x), s \rangle \le -2\epsilon$. -/
def HasLPDescent [NeZero m] (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (Lmax Mmax : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : Prop :=
  ∃ s ∈ lpFeasibleSet f Lmax Mmax x ε,
    ⟪gradApprox f₀ (nuStar f Lmax Mmax x ε) x, s⟫_ℝ ≤ -2 * ε

/-- Definitional unfolding of `HasLPDescent`. -/
theorem hasLPDescent_def [NeZero m] (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (Lmax Mmax : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    HasLPDescent f₀ f Lmax Mmax x ε =
      (∃ s ∈ lpFeasibleSet f Lmax Mmax x ε,
        ⟪gradApprox f₀ (nuStar f Lmax Mmax x ε) x, s⟫_ℝ ≤ -2 * ε) := rfl

@[simp, grind =]
theorem hasLPDescent_iff [NeZero m] {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {Lmax Mmax : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {ε : ℝ} :
    HasLPDescent f₀ f Lmax Mmax x ε ↔
      ∃ s ∈ lpFeasibleSet f Lmax Mmax x ε,
        ⟪gradApprox f₀ (nuStar f Lmax Mmax x ε) x, s⟫_ℝ ≤ -2 * ε := Iff.rfl

/-- Deterministic solver for `LP(x, ε)`: returns an optimal vector `some s` whenever
`lpFeasibleSet` is nonempty, and `none` when infeasible. -/
noncomputable def lpSolve [NeZero m] (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (Lmax Mmax : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : Option (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if h : (lpFeasibleSet f Lmax Mmax x ε).Nonempty then
    some <| Classical.choose <|
      (isCompact_lpFeasibleSet f Lmax Mmax x ε).exists_isMinOn h
        (Continuous.inner continuous_const continuous_id :
          Continuous fun s' ↦ ⟪gradApprox f₀ (nuStar f Lmax Mmax x ε) x, s'⟫_ℝ).continuousOn
  else none

/-- `lpSolve` returns `none` iff `lpFeasibleSet` is empty. -/
theorem lpSolve_eq_none_iff [NeZero m] (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (Lmax Mmax : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    lpSolve f₀ f Lmax Mmax x ε = none ↔ ¬ (lpFeasibleSet f Lmax Mmax x ε).Nonempty := by
  classical
  unfold lpSolve
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Whenever `lpSolve` returns `some s`, `s` is an optimal solution of the LP subproblem. -/
theorem lpSolve_eq_some_spec [NeZero m] {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {Lmax Mmax : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {ε : ℝ} {s : EuclideanSpace ℝ (Fin d)}
    (hs : lpSolve f₀ f Lmax Mmax x ε = some s) :
    IsLPOpt f₀ f Lmax Mmax x ε s := by
  classical
  unfold lpSolve at hs
  split_ifs at hs with h
  obtain rfl : s = Classical.choose _ := Option.some.inj hs.symm
  exact Classical.choose_spec _

/-- If `lpFeasibleSet` is nonempty, `lpSolve` returns `some s` with `IsLPOpt ... s`. -/
theorem exists_lpSolve_eq_some [NeZero m] {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {Lmax Mmax : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {ε : ℝ} (h : (lpFeasibleSet f Lmax Mmax x ε).Nonempty) :
    ∃ s, lpSolve f₀ f Lmax Mmax x ε = some s ∧ IsLPOpt f₀ f Lmax Mmax x ε s := by
  classical
  rcases hopt : lpSolve f₀ f Lmax Mmax x ε with _ | s
  · exfalso; exact ((lpSolve_eq_none_iff f₀ f Lmax Mmax x ε).mp hopt) h
  · exact ⟨s, rfl, lpSolve_eq_some_spec hopt⟩

/-- An LP optimal direction `s` achieves `-2ε` descent iff `HasLPDescent` holds. -/
theorem IsLPOpt.descent_iff_hasLPDescent [NeZero m] {f₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {Lmax Mmax : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {ε : ℝ} {s : EuclideanSpace ℝ (Fin d)}
    (hs : IsLPOpt f₀ f Lmax Mmax x ε s) :
    ⟪gradApprox f₀ (nuStar f Lmax Mmax x ε) x, s⟫_ℝ ≤ -2 * ε ↔
      HasLPDescent f₀ f Lmax Mmax x ε :=
  ⟨fun hle ↦ ⟨s, hs.1, hle⟩, fun ⟨_, hs'_mem, hs'_le⟩ ↦ (hs.2 hs'_mem).trans hs'_le⟩

/-- `lpSolve` returns a `-2ε`-descent direction iff `HasLPDescent` holds. -/
theorem lpSolve_descent_iff [NeZero m] (f₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (Lmax Mmax : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    (∃ s, lpSolve f₀ f Lmax Mmax x ε = some s ∧
      ⟪gradApprox f₀ (nuStar f Lmax Mmax x ε) x, s⟫_ℝ ≤ -2 * ε) ↔
      HasLPDescent f₀ f Lmax Mmax x ε := by
  constructor
  · rintro ⟨s, hs, hle⟩
    exact ⟨s, (lpSolve_eq_some_spec hs).1, hle⟩
  · intro ⟨s, hs_mem, hle⟩
    obtain ⟨s', hs', hs'_opt⟩ := exists_lpSolve_eq_some (f₀ := f₀) ⟨s, hs_mem⟩
    exact ⟨s', hs', (hs'_opt.descent_iff_hasLPDescent).mpr ⟨s, hs_mem, hle⟩⟩

end Subproblems

end Papers.arxiv_2304_01797
