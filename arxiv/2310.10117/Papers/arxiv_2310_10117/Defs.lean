module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, Le Peng, Ju Sun, "Federated
   Learning with Convex Global and Local Constraints", arXiv:2310.10117 (v1),
   https://arxiv.org/abs/2310.10117. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Definitions for Federated Learning with Convex Global and Local Constraints

Core canonical-carrier definitions, problem formulations, optimality notions, subproblem merits,
maximal monotone KKT operator, and algorithm orbits for `arXiv:2310.10117v1` ("Federated Learning
with Convex Global and Local Constraints" by Chuan He, Le Peng, and Ju Sun).

## Main declarations

- `PrimalSpace`, `DualBlockSpace`, `PrimalDualSpace`: canonical Euclidean `L²` carriers.
- `linfNorm`, `linfNormM`, `posPart`, `posPartM`, `dualNonnegCone`, `linfEDist`, `linfEDistM`:
  `ℓ_∞` norms, orthant projections via `ProperCone.nonnegOrthant`, and junk-free `ℓ_∞` distances.
- `ConstrainedFLProblem`, `ConstrainedFLProblem.SatisfiesStandingConvex`,
  `ConstrainedFLProblem.IsStrongDualPair`, `ConstrainedFLProblem.HasLocallyLipschitzGrads`,
  `ConstrainedFLProblem.IsKKTPair`, `ConstrainedFLProblem.IsEpsOptimal`,
  `ConstrainedFLProblem.kktOperator`, `ConstrainedFLProblem.resolventOp`,
  `ConstrainedFLProblem.IsProxALOrbit`, `ConstrainedFLProblem.outerStopCond`.
- `FiniteSumComposite`, `FiniteSumComposite.IsRegular`, `FiniteSumComposite.IsInexactADMMOrbit`,
  `FiniteSumComposite.innerStopCond`.

## Source correspondence

- `main.tex:132-145`: `ConstrainedFLProblem`,
  `ConstrainedFLProblem.SatisfiesStandingConvex`.
- `main.tex:184-206`: `ConstrainedFLProblem.IsStrongDualPair`,
  `ConstrainedFLProblem.IsKKTPair`, `ConstrainedFLProblem.IsEpsOptimal`.
- `main.tex:212-266`: `ConstrainedFLProblem.HasLocallyLipschitzGrads`,
  `ConstrainedFLProblem.merit`, `ConstrainedFLProblem.proxALSub`,
  `ConstrainedFLProblem.IsProxALOrbit`, `ConstrainedFLProblem.outerStopCond`.
- `main.tex:339-387`:
  `FiniteSumComposite`, `FiniteSumComposite.IsRegular`, `FiniteSumComposite.IsInexactADMMOrbit`,
  `FiniteSumComposite.innerStopCond`.
- `main.tex:625-657`:
  `ConstrainedFLProblem.kktOperator`, `ConstrainedFLProblem.resolventOp`.
- `main.tex:1162-1193`:
  `ConstrainedFLProblem.IsCentralizedProxALOrbit`.

## Formalization Notes

None in definitions; norm-equivalence lemmas here explicitly track ambient dimension `d` rather
than client count `n` for downstream repairs (`README.md`, `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2310_10117

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Canonical spaces, norms, orthant projection, and `ℓ_∞` distances -/

/-- Ambient primal Euclidean space $\mathbb{R}^d$. -/
abbrev PrimalSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Stacked constraint/multiplier Hilbert space $\prod_{i=0}^n \mathbb{R}^{m_i} \cong
\mathbb{R}^m$. -/
abbrev DualBlockSpace (n : ℕ) (m : Fin (n + 1) → ℕ) :=
  PiLp 2 (fun i : Fin (n + 1) ↦ EuclideanSpace ℝ (Fin (m i)))

/-- Joint primal-dual Euclidean product space $\mathbb{R}^d \times \mathbb{R}^m$. -/
abbrev PrimalDualSpace (d n : ℕ) (m : Fin (n + 1) → ℕ) :=
  WithLp 2 (PrimalSpace d × DualBlockSpace n m)

section NormAndOrthant

/-- The $\ell_\infty$-norm on $\mathbb{R}^d$. -/
noncomputable def linfNorm {d : ℕ} (w : PrimalSpace d) : ℝ := ‖w.ofLp‖

/-- Definitional unfolding of `linfNorm`. -/
theorem linfNorm_def {d : ℕ} (w : PrimalSpace d) : linfNorm w = ‖w.ofLp‖ := (rfl)

@[simp, grind =] theorem linfNorm_zero (d : ℕ) : linfNorm (0 : PrimalSpace d) = 0 := by
  simp [linfNorm_def]

@[simp, grind =] theorem linfNorm_neg {d : ℕ} (w : PrimalSpace d) :
    linfNorm (-w) = linfNorm w := by
  simp [linfNorm_def]

theorem linfNorm_nonneg {d : ℕ} (w : PrimalSpace d) : 0 ≤ linfNorm w := by
  rw [linfNorm_def]; exact norm_nonneg _

theorem linfNorm_sub_comm {d : ℕ} (u v : PrimalSpace d) :
    linfNorm (u - v) = linfNorm (v - u) := by
  rw [linfNorm_def, linfNorm_def]; exact norm_sub_rev _ _

theorem linfNorm_add_le {d : ℕ} (u v : PrimalSpace d) :
    linfNorm (u + v) ≤ linfNorm u + linfNorm v := by
  rw [linfNorm_def, linfNorm_def, linfNorm_def]; exact norm_add_le _ _

theorem linfNorm_smul {d : ℕ} (c : ℝ) (w : PrimalSpace d) :
    linfNorm (c • w) = |c| * linfNorm w := by
  rw [linfNorm_def, linfNorm_def]
  change ‖c • w.ofLp‖ = |c| * ‖w.ofLp‖
  rw [norm_smul, Real.norm_eq_abs]

@[simp, grind =] theorem linfNorm_eq_zero {d : ℕ} {w : PrimalSpace d} :
    linfNorm w = 0 ↔ w = 0 := by
  rw [linfNorm_def, norm_eq_zero]
  exact ⟨fun h ↦ by ext j; exact congr_fun h j, fun h ↦ by subst h; rfl⟩

theorem linfNorm_apply_le {d : ℕ} (w : PrimalSpace d) (j : Fin d) :
    |w.ofLp j| ≤ linfNorm w := by
  rw [linfNorm_def]; simpa [Real.norm_eq_abs] using norm_le_pi_norm w.ofLp j

theorem linfNorm_le_iff {d : ℕ} {w : PrimalSpace d} {r : ℝ} (hr : 0 ≤ r) :
    linfNorm w ≤ r ↔ ∀ j : Fin d, |w.ofLp j| ≤ r := by
  rw [linfNorm_def, pi_norm_le_iff_of_nonneg hr]
  simp only [Real.norm_eq_abs]

theorem linfNorm_le_norm {d : ℕ} (w : PrimalSpace d) : linfNorm w ≤ ‖w‖ := by
  rw [linfNorm_le_iff (norm_nonneg w)]
  intro j
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j

theorem norm_sq_le_mul_linfNorm_sq {d : ℕ} (w : PrimalSpace d) :
    ‖w‖ ^ 2 ≤ (d : ℝ) * (linfNorm w) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ j : Fin d, ‖w j‖ ^ 2
      ≤ ∑ _j : Fin d, (linfNorm w) ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj : ‖w j‖ ≤ linfNorm w := by
          simpa [Real.norm_eq_abs] using linfNorm_apply_le w j
        nlinarith [norm_nonneg (w j), linfNorm_nonneg w]
    _ = (d : ℝ) * (linfNorm w) ^ 2 := by simp

theorem norm_le_sqrt_mul_linfNorm {d : ℕ} (w : PrimalSpace d) :
    ‖w‖ ≤ Real.sqrt d * linfNorm w := by
  have hsq : ‖w‖ ^ 2 ≤ (Real.sqrt d * linfNorm w) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    exact norm_sq_le_mul_linfNorm_sq w
  nlinarith [norm_nonneg w, mul_nonneg (Real.sqrt_nonneg d) (linfNorm_nonneg w)]

/-- The $\ell_\infty$-norm on the stacked dual/constraint space `DualBlockSpace n m`, equal to
$\max_{0 \le i \le n} \|\mu_i\|_\infty$. -/
noncomputable def linfNormM {n : ℕ} {m : Fin (n + 1) → ℕ} (μ : DualBlockSpace n m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖(μ i).ofLp‖)

/-- Definitional unfolding of `linfNormM`. -/
theorem linfNormM_def {n : ℕ} {m : Fin (n + 1) → ℕ} (μ : DualBlockSpace n m) :
    linfNormM μ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖(μ i).ofLp‖) := (rfl)

@[simp, grind =] theorem linfNormM_zero (n : ℕ) (m : Fin (n + 1) → ℕ) :
    linfNormM (0 : DualBlockSpace n m) = 0 := by
  rw [linfNormM_def]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ ↦ by simp
  · exact le_trans (by simp)
      (Finset.le_sup' (fun i : Fin (n + 1) ↦ ‖((0 : DualBlockSpace n m) i).ofLp‖)
        (Finset.mem_univ (0 : Fin (n + 1))))

theorem linfNormM_nonneg {n : ℕ} {m : Fin (n + 1) → ℕ} (μ : DualBlockSpace n m) :
    0 ≤ linfNormM μ := by
  rw [linfNormM_def]
  exact le_trans (norm_nonneg _) (Finset.le_sup' (fun i ↦ ‖(μ i).ofLp‖) (Finset.mem_univ 0))

theorem linfNormM_apply_le {n : ℕ} {m : Fin (n + 1) → ℕ} (μ : DualBlockSpace n m)
    (i : Fin (n + 1)) : ‖(μ i).ofLp‖ ≤ linfNormM μ := by
  rw [linfNormM_def]
  exact Finset.le_sup' (fun j ↦ ‖(μ j).ofLp‖) (Finset.mem_univ i)

theorem linfNormM_le_iff {n : ℕ} {m : Fin (n + 1) → ℕ} (μ : DualBlockSpace n m) (r : ℝ) :
    linfNormM μ ≤ r ↔ ∀ i : Fin (n + 1), ‖(μ i).ofLp‖ ≤ r := by
  rw [linfNormM_def, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_true_left]

@[simp, grind =] theorem linfNormM_neg {n : ℕ} {m : Fin (n + 1) → ℕ} (μ : DualBlockSpace n m) :
    linfNormM (-μ) = linfNormM μ := by
  rw [linfNormM_def, linfNormM_def]
  congr 1; ext i; change ‖-(μ i).ofLp‖ = ‖(μ i).ofLp‖; exact norm_neg _

theorem linfNormM_sub_comm {n : ℕ} {m : Fin (n + 1) → ℕ} (μ ν : DualBlockSpace n m) :
    linfNormM (μ - ν) = linfNormM (ν - μ) := by
  rw [← linfNormM_neg (μ - ν), neg_sub]

theorem linfNormM_add_le {n : ℕ} {m : Fin (n + 1) → ℕ} (μ ν : DualBlockSpace n m) :
    linfNormM (μ + ν) ≤ linfNormM μ + linfNormM ν := by
  rw [linfNormM_le_iff]
  intro i
  calc ‖((μ + ν) i).ofLp‖ = ‖(μ i).ofLp + (ν i).ofLp‖ := rfl
    _ ≤ ‖(μ i).ofLp‖ + ‖(ν i).ofLp‖ := norm_add_le _ _
    _ ≤ linfNormM μ + linfNormM ν :=
      add_le_add (linfNormM_apply_le μ i) (linfNormM_apply_le ν i)

theorem linfNormM_le_norm {n : ℕ} {m : Fin (n + 1) → ℕ} (μ : DualBlockSpace n m) :
    linfNormM μ ≤ ‖μ‖ := by
  rw [linfNormM_le_iff]
  intro i
  exact (linfNorm_le_norm (μ i)).trans (PiLp.norm_apply_le μ i)

theorem continuous_linfNormM {n : ℕ} {m : Fin (n + 1) → ℕ} :
    Continuous (linfNormM (n := n) (m := m)) := by
  rw [Metric.continuous_iff]
  intro μ ε hε
  refine ⟨ε, hε, fun ν hν ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 : linfNormM ν ≤ linfNormM μ + linfNormM (ν - μ) := by
    simpa [sub_add_cancel, add_comm] using linfNormM_add_le (ν - μ) μ
  have h2 : linfNormM μ ≤ linfNormM ν + linfNormM (μ - ν) := by
    simpa [sub_add_cancel, add_comm] using linfNormM_add_le (μ - ν) ν
  rw [linfNormM_sub_comm] at h2
  have hd : linfNormM (ν - μ) < ε :=
    (linfNormM_le_norm (ν - μ)).trans_lt (by simpa [dist_eq_norm] using hν)
  exact ⟨by linarith, by linarith⟩

theorem primalDual_norm_sq {d n : ℕ} {m : Fin (n + 1) → ℕ}
    (z : PrimalDualSpace d n m) : ‖z‖ ^ 2 = ‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem primal_norm_le_primalDual {d n : ℕ} {m : Fin (n + 1) → ℕ}
    (z : PrimalDualSpace d n m) : ‖z.ofLp.1‖ ≤ ‖z‖ := by
  have hsq : ‖z.ofLp.1‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [primalDual_norm_sq]; linarith [sq_nonneg ‖z.ofLp.2‖]
  nlinarith [norm_nonneg z.ofLp.1, norm_nonneg z]

theorem dual_norm_le_primalDual {d n : ℕ} {m : Fin (n + 1) → ℕ}
    (z : PrimalDualSpace d n m) : ‖z.ofLp.2‖ ≤ ‖z‖ := by
  have hsq : ‖z.ofLp.2‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [primalDual_norm_sq]; linarith [sq_nonneg ‖z.ofLp.1‖]
  nlinarith [norm_nonneg z.ofLp.2, norm_nonneg z]

/-- Coordinatewise nonnegative projection $[v]_+$ on `PrimalSpace d`, given by projecting onto
`ProperCone.nonnegOrthant (Fin d)`. -/
noncomputable def posPart {d : ℕ} (v : PrimalSpace d) : PrimalSpace d :=
  (ProperCone.nonnegOrthant (Fin d)).proj v

/-- Definitional unfolding of `posPart`. -/
theorem posPart_def {d : ℕ} (v : PrimalSpace d) :
    posPart v = (ProperCone.nonnegOrthant (Fin d)).proj v := (rfl)

@[simp, grind =] theorem posPart_apply {d : ℕ} (v : PrimalSpace d) (j : Fin d) :
    (posPart v).ofLp j = max (v.ofLp j) 0 := by
  rw [posPart_def, ProperCone.nonnegOrthant_proj_apply]

@[simp, grind =] theorem posPart_zero (d : ℕ) : posPart (0 : PrimalSpace d) = 0 := by
  rw [posPart_def, ProperCone.proj_zero]

theorem posPart_nonneg {d : ℕ} (v : PrimalSpace d) (j : Fin d) : 0 ≤ (posPart v).ofLp j := by
  rw [posPart_apply]; exact le_max_right _ _

theorem norm_posPart_sub_le {d : ℕ} (u v : PrimalSpace d) :
    ‖posPart u - posPart v‖ ≤ ‖u - v‖ := by
  simpa only [posPart_def, NNReal.coe_one, one_mul] using
    (ProperCone.lipschitzWith_one_proj (ProperCone.nonnegOrthant (Fin d))).norm_sub_le u v

theorem norm_posPart_le {d : ℕ} (v : PrimalSpace d) : ‖posPart v‖ ≤ ‖v‖ := by
  simpa using norm_posPart_sub_le v 0

/-- Coordinatewise nonnegative projection $[\mu]_+$ on `DualBlockSpace n m`. -/
noncomputable def posPartM {n : ℕ} {m : Fin (n + 1) → ℕ}
    (μ : DualBlockSpace n m) : DualBlockSpace n m :=
  WithLp.toLp 2 (fun i ↦ posPart (μ i))

/-- Definitional unfolding of `posPartM`. -/
theorem posPartM_def {n : ℕ} {m : Fin (n + 1) → ℕ} (μ : DualBlockSpace n m) :
    posPartM μ = WithLp.toLp 2 (fun i ↦ posPart (μ i)) := (rfl)

@[simp, grind =] theorem posPartM_apply {n : ℕ} {m : Fin (n + 1) → ℕ}
    (μ : DualBlockSpace n m) (i : Fin (n + 1)) :
    posPartM μ i = posPart (μ i) := (rfl)

@[simp, grind =] theorem posPartM_zero (n : ℕ) (m : Fin (n + 1) → ℕ) :
    posPartM (0 : DualBlockSpace n m) = 0 := by
  ext i j; simp

theorem norm_posPartM_sub_le {n : ℕ} {m : Fin (n + 1) → ℕ} (μ ν : DualBlockSpace n m) :
    ‖posPartM μ - posPartM ν‖ ≤ ‖μ - ν‖ := by
  have hsq : ‖posPartM μ - posPartM ν‖ ^ 2 ≤ ‖μ - ν‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : ‖(posPartM μ - posPartM ν) i‖ ≤ ‖(μ - ν) i‖ := by
      simpa only [PiLp.sub_apply, posPartM_apply] using norm_posPart_sub_le (μ i) (ν i)
    nlinarith [norm_nonneg ((posPartM μ - posPartM ν) i), norm_nonneg ((μ - ν) i)]
  nlinarith [norm_nonneg (posPartM μ - posPartM ν), norm_nonneg (μ - ν)]

/-- The nonnegative orthant $\mathbb{R}^m_+ \subseteq \prod_{i=0}^n \mathbb{R}^{m_i}$. -/
def dualNonnegCone (n : ℕ) (m : Fin (n + 1) → ℕ) : Set (DualBlockSpace n m) :=
  {μ | ∀ (i : Fin (n + 1)) (j : Fin (m i)), 0 ≤ (μ i).ofLp j}

/-- Definitional unfolding of `dualNonnegCone`. -/
theorem dualNonnegCone_def (n : ℕ) (m : Fin (n + 1) → ℕ) :
    dualNonnegCone n m = {μ | ∀ (i : Fin (n + 1)) (j : Fin (m i)), 0 ≤ (μ i).ofLp j} := (rfl)

@[simp, grind =] theorem mem_dualNonnegCone_iff {n : ℕ} {m : Fin (n + 1) → ℕ}
    {μ : DualBlockSpace n m} :
    μ ∈ dualNonnegCone n m ↔ ∀ (i : Fin (n + 1)) (j : Fin (m i)), 0 ≤ (μ i).ofLp j := by
  rw [dualNonnegCone_def]; rfl

theorem zero_mem_dualNonnegCone (n : ℕ) (m : Fin (n + 1) → ℕ) :
    (0 : DualBlockSpace n m) ∈ dualNonnegCone n m := by
  rw [mem_dualNonnegCone_iff]; intro i j; simp

theorem nonempty_dualNonnegCone (n : ℕ) (m : Fin (n + 1) → ℕ) :
    (dualNonnegCone n m).Nonempty := ⟨0, zero_mem_dualNonnegCone n m⟩

theorem isClosed_dualNonnegCone (n : ℕ) (m : Fin (n + 1) → ℕ) :
    IsClosed (dualNonnegCone n m) := by
  rw [show dualNonnegCone n m =
      ⋂ (i : Fin (n + 1)) (j : Fin (m i)), {μ : DualBlockSpace n m | 0 ≤ (μ i).ofLp j} by
    ext μ; simp]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
  have hcont : Continuous (fun μ : DualBlockSpace n m ↦ (μ i).ofLp j) := by
    rw [Metric.continuous_iff]
    intro μ ε hε
    refine ⟨ε, hε, fun ν hν ↦ ?_⟩
    have hle : |((ν - μ) i).ofLp j| ≤ ‖ν - μ‖ :=
      (linfNorm_apply_le ((ν - μ) i) j).trans ((linfNorm_le_norm _).trans (PiLp.norm_apply_le _ i))
    rw [Real.dist_eq]
    change |((ν - μ) i).ofLp j| < ε
    exact hle.trans_lt (by simpa [dist_eq_norm] using hν)
  exact isClosed_le continuous_const hcont

theorem convex_dualNonnegCone (n : ℕ) (m : Fin (n + 1) → ℕ) :
    Convex ℝ (dualNonnegCone n m) := by
  intro μ hμ ν hν a b ha hb _
  rw [mem_dualNonnegCone_iff] at hμ hν ⊢
  intro i j
  change 0 ≤ a * (μ i).ofLp j + b * (ν i).ofLp j
  exact add_nonneg (mul_nonneg ha (hμ i j)) (mul_nonneg hb (hν i j))

theorem posPartM_mem_dualNonnegCone {n : ℕ} {m : Fin (n + 1) → ℕ}
    (μ : DualBlockSpace n m) : posPartM μ ∈ dualNonnegCone n m := by
  rw [mem_dualNonnegCone_iff]
  intro i j
  rw [posPartM_apply, posPart_apply]; exact le_max_right _ _

theorem sub_posPartM_mem_convexNormalCone {n : ℕ} {m : Fin (n + 1) → ℕ}
    (z : DualBlockSpace n m) :
    z - posPartM z ∈ VariationalAnalysis.convexNormalCone (dualNonnegCone n m) (posPartM z) := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  refine ⟨posPartM_mem_dualNonnegCone z, fun η hη ↦ ?_⟩
  rw [mem_dualNonnegCone_iff] at hη
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hmem : η i ∈ ProperCone.nonnegOrthant (Fin (m i)) := by
    rw [ProperCone.mem_nonnegOrthant_iff]; exact hη i
  simpa only [posPartM_apply, posPart_def, PiLp.sub_apply] using
    ProperCone.inner_sub_proj_le_zero (K := ProperCone.nonnegOrthant (Fin (m i))) hmem

theorem eq_posPartM_iff_mem_convexNormalCone {n : ℕ} {m : Fin (n + 1) → ℕ}
    {z μ : DualBlockSpace n m} :
    μ = posPartM z ↔
      μ ∈ dualNonnegCone n m ∧
        z - μ ∈ VariationalAnalysis.convexNormalCone (dualNonnegCone n m) μ := by
  constructor
  · rintro rfl; exact ⟨posPartM_mem_dualNonnegCone z, sub_posPartM_mem_convexNormalCone z⟩
  · rintro ⟨hμ, hzμ⟩
    have hmono := MonotoneOperator.isSetMonotone_convexNormalCone (dualNonnegCone n m)
      hzμ (sub_posPartM_mem_convexNormalCone z)
    rw [show (z - μ) - (z - posPartM z) = -(μ - posPartM z) by abel,
      inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hmono
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (μ - posPartM z)]))

/-- Extended-real $\ell_\infty$-distance $\mathrm{dist}_\infty(u, S)$ on `PrimalSpace d`, equal to
$\top$ when $S = \emptyset$. -/
noncomputable def linfEDist {d : ℕ} (u : PrimalSpace d) (S : Set (PrimalSpace d)) : ℝ≥0∞ :=
  ⨅ v ∈ S, ENNReal.ofReal (linfNorm (u - v))

/-- Definitional unfolding of `linfEDist`. -/
theorem linfEDist_def {d : ℕ} (u : PrimalSpace d) (S : Set (PrimalSpace d)) :
    linfEDist u S = ⨅ v ∈ S, ENNReal.ofReal (linfNorm (u - v)) := (rfl)

@[simp] theorem linfEDist_empty {d : ℕ} (u : PrimalSpace d) : linfEDist u ∅ = ⊤ := by
  simp [linfEDist_def]

theorem linfEDist_le_of_mem {d : ℕ} {u v : PrimalSpace d} {S : Set (PrimalSpace d)}
    (hv : v ∈ S) {ε : ℝ} (hle : linfNorm (u - v) ≤ ε) :
    linfEDist u S ≤ ENNReal.ofReal ε := by
  rw [linfEDist_def]
  exact iInf₂_le_of_le v hv (ENNReal.ofReal_le_ofReal hle)

theorem linfEDist_le_iff_exists_of_isClosed {d : ℕ} {u : PrimalSpace d} {S : Set (PrimalSpace d)}
    (hS : IsClosed S) {ε : ℝ} (hε : 0 ≤ ε) :
    linfEDist u S ≤ ENNReal.ofReal ε ↔ ∃ v ∈ S, linfNorm (u - v) ≤ ε := by
  constructor
  · intro hle
    by_cases hne : S.Nonempty
    · have hcont : Continuous (fun v : PrimalSpace d ↦ linfNorm (u - v)) := by
        have hcomp : Continuous (fun v : PrimalSpace d ↦ ‖(u - v).ofLp‖) := by
          refine Continuous.norm ?_
          rw [continuous_pi_iff]
          intro j
          exact (EuclideanSpace.proj j).continuous.comp (continuous_const.sub continuous_id)
        simpa [linfNorm_def] using hcomp
      let B : Set (PrimalSpace d) :=
        S ∩ Metric.closedBall u (Real.sqrt d * (ε + 1))
      have hB_comp : IsCompact B :=
        (isCompact_closedBall u (Real.sqrt d * (ε + 1))).of_isClosed_subset
          (hS.inter Metric.isClosed_closedBall) Set.inter_subset_right
      have hlt : linfEDist u S < ENNReal.ofReal (ε + 1) :=
        hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
      rw [linfEDist_def] at hlt
      simp_rw [iInf_lt_iff] at hlt
      obtain ⟨v₀, hv₀S, hv₀⟩ := hlt
      have hv₀_le : linfNorm (u - v₀) < ε + 1 :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hv₀
      have hv₀_B : v₀ ∈ B := by
        refine ⟨hv₀S, ?_⟩
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
        calc ‖u - v₀‖ ≤ Real.sqrt d * linfNorm (u - v₀) := norm_le_sqrt_mul_linfNorm _
          _ ≤ Real.sqrt d * (ε + 1) :=
            mul_le_mul_of_nonneg_left hv₀_le.le (Real.sqrt_nonneg d)
      obtain ⟨v, hvB, hvmin⟩ := hB_comp.exists_isMinOn ⟨v₀, hv₀_B⟩ hcont.continuousOn
      refine ⟨v, hvB.1, ?_⟩
      by_contra! hgt
      have hε_lt : ENNReal.ofReal ε < ENNReal.ofReal (linfNorm (u - v)) :=
        (ENNReal.ofReal_lt_ofReal_iff (hε.trans_lt hgt)).mpr hgt
      have hinf_le : ENNReal.ofReal (linfNorm (u - v)) ≤ linfEDist u S := by
        rw [linfEDist_def]
        refine le_iInf₂ fun w hwS ↦ ?_
        by_cases hwB : w ∈ B
        · exact ENNReal.ofReal_le_ofReal (hvmin hwB)
        · have hnot : ¬ linfNorm (u - w) ≤ ε + 1 := fun hwl ↦ hwB ⟨hwS, by
            rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
            exact (norm_le_sqrt_mul_linfNorm _).trans
              (mul_le_mul_of_nonneg_left hwl (Real.sqrt_nonneg d))⟩
          push Not at hnot
          have hvw : linfNorm (u - v) ≤ ε + 1 :=
            (hvmin hv₀_B).trans hv₀_le.le
          exact ENNReal.ofReal_le_ofReal (hvw.trans hnot.le)
      exact not_lt_of_ge hle (hε_lt.trans_le hinf_le)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, linfEDist_empty] at hle
      exact absurd hle (not_le_of_gt ENNReal.ofReal_lt_top)
  · rintro ⟨v, hv, hle⟩; exact linfEDist_le_of_mem hv hle

/-- Extended-real $\ell_\infty$-distance $\mathrm{dist}_\infty(\mu, S)$ on `DualBlockSpace n m`,
equal to $\top$ when $S = \emptyset$. -/
noncomputable def linfEDistM {n : ℕ} {m : Fin (n + 1) → ℕ}
    (μ : DualBlockSpace n m) (S : Set (DualBlockSpace n m)) : ℝ≥0∞ :=
  ⨅ ν ∈ S, ENNReal.ofReal (linfNormM (μ - ν))

/-- Definitional unfolding of `linfEDistM`. -/
theorem linfEDistM_def {n : ℕ} {m : Fin (n + 1) → ℕ}
    (μ : DualBlockSpace n m) (S : Set (DualBlockSpace n m)) :
    linfEDistM μ S = ⨅ ν ∈ S, ENNReal.ofReal (linfNormM (μ - ν)) := (rfl)

@[simp] theorem linfEDistM_empty {n : ℕ} {m : Fin (n + 1) → ℕ} (μ : DualBlockSpace n m) :
    linfEDistM μ ∅ = ⊤ := by
  simp [linfEDistM_def]

theorem linfEDistM_le_of_mem {n : ℕ} {m : Fin (n + 1) → ℕ}
    {μ ν : DualBlockSpace n m} {S : Set (DualBlockSpace n m)}
    (hν : ν ∈ S) {ε : ℝ} (hle : linfNormM (μ - ν) ≤ ε) :
    linfEDistM μ S ≤ ENNReal.ofReal ε := by
  rw [linfEDistM_def]; exact iInf₂_le_of_le ν hν (ENNReal.ofReal_le_ofReal hle)

theorem linfEDistM_le_iff_exists_of_isClosed {n : ℕ} {m : Fin (n + 1) → ℕ}
    {μ : DualBlockSpace n m} {S : Set (DualBlockSpace n m)}
    (hS : IsClosed S) {ε : ℝ} (hε : 0 ≤ ε) :
    linfEDistM μ S ≤ ENNReal.ofReal ε ↔ ∃ ν ∈ S, linfNormM (μ - ν) ≤ ε := by
  constructor
  · intro hle
    by_cases hne : S.Nonempty
    · have hcont : Continuous (fun ν : DualBlockSpace n m ↦ linfNormM (μ - ν)) :=
        continuous_linfNormM.comp (continuous_const.sub continuous_id)
      have hnorm_le_M : ∀ ν : DualBlockSpace n m,
          ‖μ - ν‖ ≤ Real.sqrt (∑ i : Fin (n + 1), m i) * linfNormM (μ - ν) := by
        intro ν
        have hsq : ‖μ - ν‖ ^ 2 ≤
            (∑ i : Fin (n + 1), (m i : ℝ)) * (linfNormM (μ - ν)) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : ‖(μ - ν) i‖ ^ 2 ≤ (m i : ℝ) * (linfNorm ((μ - ν) i)) ^ 2 :=
            norm_sq_le_mul_linfNorm_sq _
          have h2 : linfNorm ((μ - ν) i) ≤ linfNormM (μ - ν) := by
            rw [linfNorm_def]; exact linfNormM_apply_le (μ - ν) i
          have h3 : (linfNorm ((μ - ν) i)) ^ 2 ≤ (linfNormM (μ - ν)) ^ 2 := by
            nlinarith [linfNorm_nonneg ((μ - ν) i), linfNormM_nonneg (μ - ν)]
          exact h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
        have hsum_nn : 0 ≤ ∑ i : Fin (n + 1), (m i : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        have hsq' : ‖μ - ν‖ ^ 2 ≤
            (Real.sqrt (∑ i : Fin (n + 1), m i) * linfNormM (μ - ν)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hsum_nn]; exact hsq
        nlinarith [norm_nonneg (μ - ν),
          show 0 ≤ Real.sqrt (∑ i : Fin (n + 1), m i) * linfNormM (μ - ν) from
            mul_nonneg (Real.sqrt_nonneg _) (linfNormM_nonneg (μ - ν))]
      let R : ℝ := Real.sqrt (∑ i : Fin (n + 1), m i) * (ε + 1)
      let B : Set (DualBlockSpace n m) := S ∩ Metric.closedBall μ R
      have hB_comp : IsCompact B :=
        (isCompact_closedBall μ R).of_isClosed_subset
          (hS.inter Metric.isClosed_closedBall) Set.inter_subset_right
      have hlt : linfEDistM μ S < ENNReal.ofReal (ε + 1) :=
        hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
      rw [linfEDistM_def] at hlt
      simp_rw [iInf_lt_iff] at hlt
      obtain ⟨ν₀, hν₀S, hν₀⟩ := hlt
      have hν₀_le : linfNormM (μ - ν₀) < ε + 1 :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hν₀
      have hν₀_B : ν₀ ∈ B := ⟨hν₀S, by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
        exact (hnorm_le_M ν₀).trans
          (mul_le_mul_of_nonneg_left hν₀_le.le (Real.sqrt_nonneg _))⟩
      obtain ⟨ν, hνB, hνmin⟩ := hB_comp.exists_isMinOn ⟨ν₀, hν₀_B⟩ hcont.continuousOn
      refine ⟨ν, hνB.1, ?_⟩
      by_contra! hgt
      have hε_lt : ENNReal.ofReal ε < ENNReal.ofReal (linfNormM (μ - ν)) :=
        (ENNReal.ofReal_lt_ofReal_iff (hε.trans_lt hgt)).mpr hgt
      have hinf_le : ENNReal.ofReal (linfNormM (μ - ν)) ≤ linfEDistM μ S := by
        rw [linfEDistM_def]
        refine le_iInf₂ fun η hηS ↦ ?_
        by_cases hηB : η ∈ B
        · exact ENNReal.ofReal_le_ofReal (hνmin hηB)
        · have hnot : ¬ linfNormM (μ - η) ≤ ε + 1 := fun hηl ↦ hηB ⟨hηS, by
            rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
            exact (hnorm_le_M η).trans
              (mul_le_mul_of_nonneg_left hηl (Real.sqrt_nonneg _))⟩
          push Not at hnot
          exact ENNReal.ofReal_le_ofReal ((hνmin hν₀_B).trans (hν₀_le.le.trans hnot.le))
      exact not_lt_of_ge hle (hε_lt.trans_le hinf_le)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, linfEDistM_empty] at hle
      exact absurd hle (not_le_of_gt ENNReal.ofReal_lt_top)
  · rintro ⟨ν, hν, hle⟩; exact linfEDistM_le_of_mem hν hle

end NormAndOrthant

/-! ### Constrained FL problem `(FL-gl-cone)` and KKT / proximal AL definitions -/

/-- Federated learning problem with convex global constraint `c 0` and local
objectives/constraints `(f i, c (i.succ))`, plus composite regularizer `h`. -/
@[ext]
structure ConstrainedFLProblem (d n : ℕ) (m : Fin (n + 1) → ℕ) where
  /-- Local objective functions $f_1, \dots, f_n : \mathbb{R}^d \to \mathbb{R}$. -/
  f : Fin n → PrimalSpace d → ℝ
  /-- Global constraint $c_0 : \mathbb{R}^d \to \mathbb{R}^{m_0}$ and local constraints
  $c_1, \dots, c_n : \mathbb{R}^d \to \mathbb{R}^{m_i}$. -/
  c : ∀ i : Fin (n + 1), PrimalSpace d → EuclideanSpace ℝ (Fin (m i))
  /-- Nonsmooth closed convex composite term $h : \mathbb{R}^d \to (-\infty, \infty]$. -/
  h : PrimalSpace d → EReal

namespace ConstrainedFLProblem

section BasicFuns

variable {d n : ℕ} {m : Fin (n + 1) → ℕ} (P : ConstrainedFLProblem d n m)

/-- Aggregate smooth objective $f(w) = \sum_{i=1}^n f_i(w)$. -/
def totalObj (w : PrimalSpace d) : ℝ := ∑ i : Fin n, P.f i w

theorem totalObj_def (w : PrimalSpace d) : P.totalObj w = ∑ i : Fin n, P.f i w := (rfl)

/-- Total extended-real primal objective $f(w) + h(w)$. -/
noncomputable def totalCost (w : PrimalSpace d) : EReal := (P.totalObj w : EReal) + P.h w

theorem totalCost_def (w : PrimalSpace d) :
    P.totalCost w = (P.totalObj w : EReal) + P.h w := (rfl)

/-- Stacked constraint vector $c(w) = (c_0(w), \dots, c_n(w)) \in \prod_{i=0}^n \mathbb{R}^{m_i}$.
-/
noncomputable def totalConstraint (w : PrimalSpace d) : DualBlockSpace n m :=
  WithLp.toLp 2 (fun i ↦ P.c i w)

theorem totalConstraint_def (w : PrimalSpace d) :
    P.totalConstraint w = WithLp.toLp 2 (fun i ↦ P.c i w) := (rfl)

@[simp, grind =] theorem totalConstraint_apply (w : PrimalSpace d) (i : Fin (n + 1)) :
    P.totalConstraint w i = P.c i w := (rfl)

/-- Primal feasibility predicate $w \in \mathrm{dom}(h)$ and $c_i(w) \le 0$ for all
$0 \le i \le n$. -/
def IsFeasible (w : PrimalSpace d) : Prop :=
  P.h w ≠ ⊤ ∧ ∀ (i : Fin (n + 1)) (j : Fin (m i)), (P.c i w).ofLp j ≤ 0

theorem isFeasible_def (w : PrimalSpace d) :
    P.IsFeasible w =
      (P.h w ≠ ⊤ ∧ ∀ (i : Fin (n + 1)) (j : Fin (m i)), (P.c i w).ofLp j ≤ 0) :=
  (rfl)

@[simp, grind =] theorem isFeasible_iff (w : PrimalSpace d) :
    P.IsFeasible w ↔
      P.h w ≠ ⊤ ∧ ∀ (i : Fin (n + 1)) (j : Fin (m i)), (P.c i w).ofLp j ≤ 0 := by
  rw [isFeasible_def]

/-- Standing convexity and $C^1$ regularity assumptions on `(f, c, h)` (`asp:cvx-lclc`(a)). -/
def SatisfiesStandingConvex : Prop :=
  (∀ i : Fin n, ConvexOn ℝ Set.univ (P.f i) ∧ ContDiff ℝ 1 (P.f i)) ∧
  (∀ (i : Fin (n + 1)) (j : Fin (m i)),
    ConvexOn ℝ Set.univ (fun w ↦ (P.c i w).ofLp j) ∧
      ContDiff ℝ 1 (fun w ↦ (P.c i w).ofLp j)) ∧
  VariationalAnalysis.IsProperPotential P.h ∧
  LowerSemicontinuous P.h ∧
  Convex ℝ {p : PrimalSpace d × ℝ | P.h p.1 ≤ (p.2 : EReal)}

theorem satisfiesStandingConvex_def :
    P.SatisfiesStandingConvex =
      ((∀ i : Fin n, ConvexOn ℝ Set.univ (P.f i) ∧ ContDiff ℝ 1 (P.f i)) ∧
      (∀ (i : Fin (n + 1)) (j : Fin (m i)),
        ConvexOn ℝ Set.univ (fun w ↦ (P.c i w).ofLp j) ∧
          ContDiff ℝ 1 (fun w ↦ (P.c i w).ofLp j)) ∧
      VariationalAnalysis.IsProperPotential P.h ∧
      LowerSemicontinuous P.h ∧
      Convex ℝ {p : PrimalSpace d × ℝ | P.h p.1 ≤ (p.2 : EReal)}) := (rfl)

@[simp, grind =] theorem satisfiesStandingConvex_iff :
    P.SatisfiesStandingConvex ↔
      (∀ i : Fin n, ConvexOn ℝ Set.univ (P.f i) ∧ ContDiff ℝ 1 (P.f i)) ∧
      (∀ (i : Fin (n + 1)) (j : Fin (m i)),
        ConvexOn ℝ Set.univ (fun w ↦ (P.c i w).ofLp j) ∧
          ContDiff ℝ 1 (fun w ↦ (P.c i w).ofLp j)) ∧
      VariationalAnalysis.IsProperPotential P.h ∧
      LowerSemicontinuous P.h ∧
      Convex ℝ {p : PrimalSpace d × ℝ | P.h p.1 ≤ (p.2 : EReal)} := by
  rw [satisfiesStandingConvex_def]

/-- Smooth Lagrangian coupling $f(w) + \langle \mu, c(w) \rangle$. -/
noncomputable def lagrangian (w : PrimalSpace d) (μ : DualBlockSpace n m) : ℝ :=
  P.totalObj w + ⟪μ, P.totalConstraint w⟫_ℝ

theorem lagrangian_def (w : PrimalSpace d) (μ : DualBlockSpace n m) :
    P.lagrangian w μ = P.totalObj w + ⟪μ, P.totalConstraint w⟫_ℝ := (rfl)

/-- Extended-real Lagrangian $l(w, \mu)$ on `dom(h) × ℝ^m_+` (extended as $\pm\infty$ outside).
-/
noncomputable def extLagrangian (w : PrimalSpace d) (μ : DualBlockSpace n m) : EReal := by
  classical
  exact if P.h w = ⊤ then ⊤ else
    if μ ∈ dualNonnegCone n m then (P.lagrangian w μ : EReal) + P.h w else ⊥

theorem extLagrangian_def (w : PrimalSpace d) (μ : DualBlockSpace n m) :
    P.extLagrangian w μ = by
      classical
      exact if P.h w = ⊤ then ⊤ else
        if μ ∈ dualNonnegCone n m then (P.lagrangian w μ : EReal) + P.h w else ⊥ := (rfl)

/-- Primal optimality for `(FL-gl-cone)`. -/
def IsPrimalOptimal (wStar : PrimalSpace d) : Prop :=
  P.IsFeasible wStar ∧ ∀ w, P.IsFeasible w → P.totalCost wStar ≤ P.totalCost w

theorem isPrimalOptimal_def (wStar : PrimalSpace d) :
    P.IsPrimalOptimal wStar =
      (P.IsFeasible wStar ∧ ∀ w, P.IsFeasible w → P.totalCost wStar ≤ P.totalCost w) := (rfl)

@[simp, grind =] theorem isPrimalOptimal_iff (wStar : PrimalSpace d) :
    P.IsPrimalOptimal wStar ↔
      P.IsFeasible wStar ∧ ∀ w, P.IsFeasible w → P.totalCost wStar ≤ P.totalCost w := by
  rw [isPrimalOptimal_def]

/-- Dual problem value $d(\mu) = \inf_w (f(w) + h(w) + \langle \mu, c(w) \rangle)$. -/
noncomputable def dualObjective (μ : DualBlockSpace n m) : EReal :=
  ⨅ w : PrimalSpace d, (P.lagrangian w μ : EReal) + P.h w

theorem dualObjective_def (μ : DualBlockSpace n m) :
    P.dualObjective μ = ⨅ w : PrimalSpace d, (P.lagrangian w μ : EReal) + P.h w := (rfl)

/-- Dual optimality for `(FL-cons-dual)`. -/
def IsDualOptimal (μStar : DualBlockSpace n m) : Prop :=
  μStar ∈ dualNonnegCone n m ∧ ∀ μ ∈ dualNonnegCone n m, P.dualObjective μ ≤ P.dualObjective μStar

theorem isDualOptimal_def (μStar : DualBlockSpace n m) :
    P.IsDualOptimal μStar =
      (μStar ∈ dualNonnegCone n m ∧
        ∀ μ ∈ dualNonnegCone n m, P.dualObjective μ ≤ P.dualObjective μStar) := (rfl)

@[simp, grind =] theorem isDualOptimal_iff (μStar : DualBlockSpace n m) :
    P.IsDualOptimal μStar ↔
      μStar ∈ dualNonnegCone n m ∧
        ∀ μ ∈ dualNonnegCone n m, P.dualObjective μ ≤ P.dualObjective μStar := by
  rw [isDualOptimal_def]

/-- Strong duality and optimal-solution attainment pair (`asp:basic`). -/
def IsStrongDualPair (wStar : PrimalSpace d) (μStar : DualBlockSpace n m) : Prop :=
  P.IsPrimalOptimal wStar ∧ P.IsDualOptimal μStar ∧ P.totalCost wStar = P.dualObjective μStar

theorem isStrongDualPair_def (wStar : PrimalSpace d) (μStar : DualBlockSpace n m) :
    P.IsStrongDualPair wStar μStar =
      (P.IsPrimalOptimal wStar ∧ P.IsDualOptimal μStar ∧
        P.totalCost wStar = P.dualObjective μStar) := (rfl)

@[simp, grind =] theorem isStrongDualPair_iff (wStar : PrimalSpace d)
    (μStar : DualBlockSpace n m) :
    P.IsStrongDualPair wStar μStar ↔
      P.IsPrimalOptimal wStar ∧ P.IsDualOptimal μStar ∧
        P.totalCost wStar = P.dualObjective μStar := by
  rw [isStrongDualPair_def]

/-- Adjoint Jacobian action $\nabla c(w) \mu = \sum_{i=0}^n (Dc_i(w))^\dagger \mu_i$. -/
noncomputable def constraintAdjointMul (w : PrimalSpace d) (μ : DualBlockSpace n m) :
    PrimalSpace d :=
  ∑ i : Fin (n + 1), (fderiv ℝ (P.c i) w).adjoint (μ i)

theorem constraintAdjointMul_def (w : PrimalSpace d) (μ : DualBlockSpace n m) :
    P.constraintAdjointMul w μ = ∑ i : Fin (n + 1), (fderiv ℝ (P.c i) w).adjoint (μ i) := (rfl)

/-- Exact KKT condition (`def:kkt`) for `(FL-gl-cone)` and `(FL-cons-dual)`. -/
def IsKKTPair (w : PrimalSpace d) (μ : DualBlockSpace n m) : Prop :=
  P.h w ≠ ⊤ ∧ μ ∈ dualNonnegCone n m ∧
    -(gradient P.totalObj w + P.constraintAdjointMul w μ) ∈
      TauCeti.subdifferential (innerₗ (PrimalSpace d)) P.h w ∧
    P.totalConstraint w ∈ VariationalAnalysis.convexNormalCone (dualNonnegCone n m) μ

theorem isKKTPair_def (w : PrimalSpace d) (μ : DualBlockSpace n m) :
    P.IsKKTPair w μ =
      (P.h w ≠ ⊤ ∧ μ ∈ dualNonnegCone n m ∧
        -(gradient P.totalObj w + P.constraintAdjointMul w μ) ∈
          TauCeti.subdifferential (innerₗ (PrimalSpace d)) P.h w ∧
        P.totalConstraint w ∈ VariationalAnalysis.convexNormalCone (dualNonnegCone n m) μ) := (rfl)

@[simp, grind =] theorem isKKTPair_iff (w : PrimalSpace d) (μ : DualBlockSpace n m) :
    P.IsKKTPair w μ ↔
      P.h w ≠ ⊤ ∧ μ ∈ dualNonnegCone n m ∧
        -(gradient P.totalObj w + P.constraintAdjointMul w μ) ∈
          TauCeti.subdifferential (innerₗ (PrimalSpace d)) P.h w ∧
        P.totalConstraint w ∈ VariationalAnalysis.convexNormalCone (dualNonnegCone n m) μ := by
  rw [isKKTPair_def]

/-- Approximate $(\epsilon_1, \epsilon_2)$-KKT solution (`def:eps-KKT`). -/
noncomputable def IsEpsOptimal (ε₁ ε₂ : ℝ) (w : PrimalSpace d)
    (μ : DualBlockSpace n m) : Prop :=
  P.h w ≠ ⊤ ∧ μ ∈ dualNonnegCone n m ∧
    linfEDist 0 ((fun v ↦ gradient P.totalObj w + v + P.constraintAdjointMul w μ) ''
      TauCeti.subdifferential (innerₗ (PrimalSpace d)) P.h w) ≤ ENNReal.ofReal ε₁ ∧
    linfEDistM (P.totalConstraint w)
      (VariationalAnalysis.convexNormalCone (dualNonnegCone n m) μ) ≤ ENNReal.ofReal ε₂

theorem isEpsOptimal_def (ε₁ ε₂ : ℝ) (w : PrimalSpace d) (μ : DualBlockSpace n m) :
    P.IsEpsOptimal ε₁ ε₂ w μ =
      (P.h w ≠ ⊤ ∧ μ ∈ dualNonnegCone n m ∧
        linfEDist 0 ((fun v ↦ gradient P.totalObj w + v + P.constraintAdjointMul w μ) ''
          TauCeti.subdifferential (innerₗ (PrimalSpace d)) P.h w) ≤ ENNReal.ofReal ε₁ ∧
        linfEDistM (P.totalConstraint w)
          (VariationalAnalysis.convexNormalCone (dualNonnegCone n m) μ) ≤ ENNReal.ofReal ε₂) :=
  (rfl)

@[simp, grind =] theorem isEpsOptimal_iff (ε₁ ε₂ : ℝ) (w : PrimalSpace d)
    (μ : DualBlockSpace n m) :
    P.IsEpsOptimal ε₁ ε₂ w μ ↔
      P.h w ≠ ⊤ ∧ μ ∈ dualNonnegCone n m ∧
        linfEDist 0 ((fun v ↦ gradient P.totalObj w + v + P.constraintAdjointMul w μ) ''
          TauCeti.subdifferential (innerₗ (PrimalSpace d)) P.h w) ≤ ENNReal.ofReal ε₁ ∧
        linfEDistM (P.totalConstraint w)
          (VariationalAnalysis.convexNormalCone (dualNonnegCone n m) μ) ≤ ENNReal.ofReal ε₂ := by
  rw [isEpsOptimal_def]

/-- Local Lipschitz continuity of $\nabla f_i$ ($1 \le i \le n$) and $\nabla c_i$ ($0 \le i \le n$)
(`asp:out-analysis`(b)). -/
def HasLocallyLipschitzGrads : Prop :=
  (∀ i : Fin n, LocallyLipschitz (gradient (P.f i))) ∧
  (∀ i : Fin (n + 1), LocallyLipschitz (fderiv ℝ (P.c i)))

theorem hasLocallyLipschitzGrads_def :
    P.HasLocallyLipschitzGrads =
      ((∀ i : Fin n, LocallyLipschitz (gradient (P.f i))) ∧
       (∀ i : Fin (n + 1), LocallyLipschitz (fderiv ℝ (P.c i)))) := (rfl)

@[simp, grind =] theorem hasLocallyLipschitzGrads_iff :
    P.HasLocallyLipschitzGrads ↔
      (∀ i : Fin n, LocallyLipschitz (gradient (P.f i))) ∧
      (∀ i : Fin (n + 1), LocallyLipschitz (fderiv ℝ (P.c i))) := by
  rw [hasLocallyLipschitzGrads_def]

/-- Server local merit function $P_{0,k}$ in `(def:P0k)`. -/
noncomputable def meritServer (β : ℝ) (wPrev : PrimalSpace d)
    (μPrev0 : EuclideanSpace ℝ (Fin (m 0))) (w : PrimalSpace d) : ℝ :=
  PaperLib.Optimization.moreauIneqPenalty (m 0) (fun j z ↦ (P.c 0 z).ofLp j) β μPrev0.ofLp w +
    (1 / (2 * (n + 1 : ℝ) * β)) * ‖w - wPrev‖ ^ 2

theorem meritServer_def (β : ℝ) (wPrev : PrimalSpace d)
    (μPrev0 : EuclideanSpace ℝ (Fin (m 0))) (w : PrimalSpace d) :
    P.meritServer β wPrev μPrev0 w =
      PaperLib.Optimization.moreauIneqPenalty (m 0) (fun j z ↦ (P.c 0 z).ofLp j) β μPrev0.ofLp w +
        (1 / (2 * (n + 1 : ℝ) * β)) * ‖w - wPrev‖ ^ 2 := (rfl)

/-- Client local merit function $P_{i,k}$ ($1 \le i \le n$) in `(def:Pik)`. -/
noncomputable def meritClient (β : ℝ) (wPrev : PrimalSpace d) (i : Fin n)
    (μPrevI : EuclideanSpace ℝ (Fin (m i.succ))) (w : PrimalSpace d) : ℝ :=
  P.f i w +
    PaperLib.Optimization.moreauIneqPenalty (m i.succ)
      (fun j z ↦ (P.c i.succ z).ofLp j) β μPrevI.ofLp w +
    (1 / (2 * (n + 1 : ℝ) * β)) * ‖w - wPrev‖ ^ 2

theorem meritClient_def (β : ℝ) (wPrev : PrimalSpace d) (i : Fin n)
    (μPrevI : EuclideanSpace ℝ (Fin (m i.succ))) (w : PrimalSpace d) :
    P.meritClient β wPrev i μPrevI w =
      P.f i w +
        PaperLib.Optimization.moreauIneqPenalty (m i.succ)
          (fun j z ↦ (P.c i.succ z).ofLp j) β μPrevI.ofLp w +
        (1 / (2 * (n + 1 : ℝ) * β)) * ‖w - wPrev‖ ^ 2 := (rfl)

/-- Indexed family $P_{i,k}$ ($0 \le i \le n$) combining `meritServer` and `meritClient`. -/
noncomputable def merit (β : ℝ) (wPrev : PrimalSpace d) (μPrev : DualBlockSpace n m)
    (i : Fin (n + 1)) (w : PrimalSpace d) : ℝ :=
  Fin.cases (P.meritServer β wPrev (μPrev 0))
    (fun j ↦ P.meritClient β wPrev j (μPrev j.succ)) i w

theorem merit_def (β : ℝ) (wPrev : PrimalSpace d) (μPrev : DualBlockSpace n m)
    (i : Fin (n + 1)) (w : PrimalSpace d) :
    P.merit β wPrev μPrev i w =
      Fin.cases (P.meritServer β wPrev (μPrev 0))
        (fun j ↦ P.meritClient β wPrev j (μPrev j.succ)) i w := (rfl)

@[simp, grind =] theorem merit_zero (β : ℝ) (wPrev : PrimalSpace d) (μPrev : DualBlockSpace n m)
    (w : PrimalSpace d) : P.merit β wPrev μPrev 0 w = P.meritServer β wPrev (μPrev 0) w := (rfl)

@[simp, grind =] theorem merit_succ (β : ℝ) (wPrev : PrimalSpace d) (μPrev : DualBlockSpace n m)
    (j : Fin n) (w : PrimalSpace d) :
    P.merit β wPrev μPrev j.succ w = P.meritClient β wPrev j (μPrev j.succ) w := (rfl)

/-- Smooth proximal augmented Lagrangian part of $\ell_k(w)$. -/
noncomputable def proxALSmooth (β : ℝ) (wPrev : PrimalSpace d)
    (μPrev : DualBlockSpace n m) (w : PrimalSpace d) : ℝ :=
  P.totalObj w +
    (∑ i : Fin (n + 1),
      PaperLib.Optimization.moreauIneqPenalty (m i)
        (fun j z ↦ (P.c i z).ofLp j) β (μPrev i).ofLp w) +
    (1 / (2 * β)) * ‖w - wPrev‖ ^ 2

theorem proxALSmooth_def (β : ℝ) (wPrev : PrimalSpace d) (μPrev : DualBlockSpace n m)
    (w : PrimalSpace d) :
    P.proxALSmooth β wPrev μPrev w =
      P.totalObj w +
        (∑ i : Fin (n + 1),
          PaperLib.Optimization.moreauIneqPenalty (m i)
            (fun j z ↦ (P.c i z).ofLp j) β (μPrev i).ofLp w) +
        (1 / (2 * β)) * ‖w - wPrev‖ ^ 2 := (rfl)

/-- Full proximal augmented Lagrangian subproblem objective $\ell_k(w) = \mathrm{proxALSmooth}(w) +
h(w)$ (`prox-AL-pb`). -/
noncomputable def proxALSub (β : ℝ) (wPrev : PrimalSpace d)
    (μPrev : DualBlockSpace n m) (w : PrimalSpace d) : EReal :=
  (P.proxALSmooth β wPrev μPrev w : EReal) + P.h w

theorem proxALSub_def (β : ℝ) (wPrev : PrimalSpace d) (μPrev : DualBlockSpace n m)
    (w : PrimalSpace d) :
    P.proxALSub β wPrev μPrev w = (P.proxALSmooth β wPrev μPrev w : EReal) + P.h w := (rfl)

theorem sum_merit_eq_proxALSmooth (β : ℝ) (wPrev : PrimalSpace d)
    (μPrev : DualBlockSpace n m) (w : PrimalSpace d) :
    ∑ i : Fin (n + 1), P.merit β wPrev μPrev i w = P.proxALSmooth β wPrev μPrev w := by
  rw [Fin.sum_univ_succ]
  simp only [merit_zero, merit_succ, meritServer_def, meritClient_def, Finset.sum_add_distrib,
    totalObj_def, proxALSmooth_def]
  have hprox : (1 / (2 * (n + 1 : ℝ) * β)) * ‖w - wPrev‖ ^ 2 +
      ∑ _j : Fin n, (1 / (2 * (n + 1 : ℝ) * β)) * ‖w - wPrev‖ ^ 2 =
      (1 / (2 * β)) * ‖w - wPrev‖ ^ 2 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    by_cases hβ : β = 0
    · subst hβ; simp
    · field_simp [hβ, (show (n : ℝ) + 1 ≠ 0 by positivity)]
      ring
  have hpen : ∑ i : Fin (n + 1),
      PaperLib.Optimization.moreauIneqPenalty (m i)
        (fun j z ↦ (P.c i z).ofLp j) β (μPrev i).ofLp w =
      PaperLib.Optimization.moreauIneqPenalty (m 0)
        (fun j z ↦ (P.c 0 z).ofLp j) β (μPrev 0).ofLp w +
      ∑ i : Fin n,
        PaperLib.Optimization.moreauIneqPenalty (m i.succ) (fun j z ↦ (P.c i.succ z).ofLp j) β
          (μPrev i.succ).ofLp w := by
    rw [Fin.sum_univ_succ]
  linarith

/-- Saddle-point monotone operator $\mathcal{T}$ associated with `l(w, μ)` (`Tlwmu`). -/
noncomputable def kktOperator : PrimalDualSpace d n m → Set (PrimalDualSpace d n m) :=
  fun z ↦ {y | ∃ g ∈ TauCeti.subdifferential (innerₗ (PrimalSpace d)) P.h z.ofLp.1,
    ∃ η ∈ VariationalAnalysis.convexNormalCone (dualNonnegCone n m) z.ofLp.2,
    y.ofLp.1 = gradient P.totalObj z.ofLp.1 + g + P.constraintAdjointMul z.ofLp.1 z.ofLp.2 ∧
    y.ofLp.2 = η - P.totalConstraint z.ofLp.1}

theorem kktOperator_def (z : PrimalDualSpace d n m) :
    P.kktOperator z = {y | ∃ g ∈ TauCeti.subdifferential (innerₗ (PrimalSpace d)) P.h z.ofLp.1,
      ∃ η ∈ VariationalAnalysis.convexNormalCone (dualNonnegCone n m) z.ofLp.2,
      y.ofLp.1 = gradient P.totalObj z.ofLp.1 + g + P.constraintAdjointMul z.ofLp.1 z.ofLp.2 ∧
      y.ofLp.2 = η - P.totalConstraint z.ofLp.1} := (rfl)

@[simp, grind =] theorem mem_kktOperator_iff {z y : PrimalDualSpace d n m} :
    y ∈ P.kktOperator z ↔
      ∃ g ∈ TauCeti.subdifferential (innerₗ (PrimalSpace d)) P.h z.ofLp.1,
      ∃ η ∈ VariationalAnalysis.convexNormalCone (dualNonnegCone n m) z.ofLp.2,
      y.ofLp.1 = gradient P.totalObj z.ofLp.1 + g + P.constraintAdjointMul z.ofLp.1 z.ofLp.2 ∧
      y.ofLp.2 = η - P.totalConstraint z.ofLp.1 := by
  rw [kktOperator_def]; rfl

/-- Resolvent operator $\mathcal{J} = (\mathcal{I} + \beta \mathcal{T})^{-1}$ (`reso`). -/
noncomputable def resolventOp (β : ℝ) : PrimalDualSpace d n m → PrimalDualSpace d n m :=
  MonotoneOperator.resolvent P.kktOperator β

theorem resolventOp_def (β : ℝ) :
    P.resolventOp β = MonotoneOperator.resolvent P.kktOperator β := (rfl)

/-- Outer subproblem tolerance sequence $\tau_k = \bar{s} / (k + 1)^2$. -/
noncomputable def outerStepTol (sBar : ℝ) (k : ℕ) : ℝ := sBar / (k + 1 : ℝ) ^ 2

theorem outerStepTol_def (sBar : ℝ) (k : ℕ) :
    outerStepTol sBar k = sBar / (k + 1 : ℝ) ^ 2 := (rfl)

theorem outerStepTol_pos {sBar : ℝ} (hs : 0 < sBar) (k : ℕ) : 0 < outerStepTol sBar k := by
  rw [outerStepTol_def]; positivity

/-- Valid trajectory of Algorithm 1 (`alg:g-admm-cvx`) for solving `(FL-gl-cone)`. -/
def IsProxALOrbit (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m) (sBar β : ℝ)
    (w : ℕ → PrimalSpace d) (μ : ℕ → DualBlockSpace n m) : Prop :=
  w 0 = w0 ∧ μ 0 = μ0 ∧ ∀ k : ℕ,
    linfEDist 0 (TauCeti.subdifferential (innerₗ (PrimalSpace d))
      (P.proxALSub β (w k) (μ k)) (w (k + 1))) ≤ ENNReal.ofReal (outerStepTol sBar k) ∧
    μ (k + 1) = posPartM (μ k + β • P.totalConstraint (w (k + 1)))

theorem isProxALOrbit_def (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m) (sBar β : ℝ)
    (w : ℕ → PrimalSpace d) (μ : ℕ → DualBlockSpace n m) :
    P.IsProxALOrbit w0 μ0 sBar β w μ =
      (w 0 = w0 ∧ μ 0 = μ0 ∧ ∀ k : ℕ,
        linfEDist 0 (TauCeti.subdifferential (innerₗ (PrimalSpace d))
          (P.proxALSub β (w k) (μ k)) (w (k + 1))) ≤ ENNReal.ofReal (outerStepTol sBar k) ∧
        μ (k + 1) = posPartM (μ k + β • P.totalConstraint (w (k + 1)))) := (rfl)

@[simp, grind =] theorem isProxALOrbit_iff (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (sBar β : ℝ) (w : ℕ → PrimalSpace d) (μ : ℕ → DualBlockSpace n m) :
    P.IsProxALOrbit w0 μ0 sBar β w μ ↔
      w 0 = w0 ∧ μ 0 = μ0 ∧ ∀ k : ℕ,
        linfEDist 0 (TauCeti.subdifferential (innerₗ (PrimalSpace d))
          (P.proxALSub β (w k) (μ k)) (w (k + 1))) ≤ ENNReal.ofReal (outerStepTol sBar k) ∧
        μ (k + 1) = posPartM (μ k + β • P.totalConstraint (w (k + 1))) := by
  rw [isProxALOrbit_def]

/-- Termination criterion `(stop-alg)` of Algorithm 1 at outer iteration $k$. -/
def outerStopCond (w : ℕ → PrimalSpace d) (μ : ℕ → DualBlockSpace n m)
    (sBar β ε₁ ε₂ : ℝ) (k : ℕ) : Prop :=
  linfNorm (w (k + 1) - w k) + β * outerStepTol sBar k ≤ β * ε₁ ∧
    linfNormM (μ (k + 1) - μ k) ≤ β * ε₂

theorem outerStopCond_def (w : ℕ → PrimalSpace d) (μ : ℕ → DualBlockSpace n m)
    (sBar β ε₁ ε₂ : ℝ) (k : ℕ) :
    outerStopCond w μ sBar β ε₁ ε₂ k =
      (linfNorm (w (k + 1) - w k) + β * outerStepTol sBar k ≤ β * ε₁ ∧
        linfNormM (μ (k + 1) - μ k) ≤ β * ε₂) := (rfl)

@[simp, grind =] theorem outerStopCond_iff (w : ℕ → PrimalSpace d) (μ : ℕ → DualBlockSpace n m)
    (sBar β ε₁ ε₂ : ℝ) (k : ℕ) :
    outerStopCond w μ sBar β ε₁ ε₂ k ↔
      linfNorm (w (k + 1) - w k) + β * outerStepTol sBar k ≤ β * ε₁ ∧
        linfNormM (μ (k + 1) - μ k) ≤ β * ε₂ := by
  rw [outerStopCond_def]

/-- Valid trajectory of centralized proximal AL (`alg:c-prox-AL`) with arbitrary positive tolerance
sequence `τ : ℕ → ℝ`. -/
def IsCentralizedProxALOrbit (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (τ : ℕ → ℝ) (β : ℝ) (w : ℕ → PrimalSpace d) (μ : ℕ → DualBlockSpace n m) : Prop :=
  w 0 = w0 ∧ μ 0 = μ0 ∧ ∀ k : ℕ,
    linfEDist 0 (TauCeti.subdifferential (innerₗ (PrimalSpace d))
      (P.proxALSub β (w k) (μ k)) (w (k + 1))) ≤ ENNReal.ofReal (τ k) ∧
    μ (k + 1) = posPartM (μ k + β • P.totalConstraint (w (k + 1)))

theorem isCentralizedProxALOrbit_def (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (τ : ℕ → ℝ) (β : ℝ) (w : ℕ → PrimalSpace d) (μ : ℕ → DualBlockSpace n m) :
    P.IsCentralizedProxALOrbit w0 μ0 τ β w μ =
      (w 0 = w0 ∧ μ 0 = μ0 ∧ ∀ k : ℕ,
        linfEDist 0 (TauCeti.subdifferential (innerₗ (PrimalSpace d))
          (P.proxALSub β (w k) (μ k)) (w (k + 1))) ≤ ENNReal.ofReal (τ k) ∧
        μ (k + 1) = posPartM (μ k + β • P.totalConstraint (w (k + 1)))) := (rfl)

@[simp, grind =] theorem isCentralizedProxALOrbit_iff (w0 : PrimalSpace d)
    (μ0 : DualBlockSpace n m) (τ : ℕ → ℝ) (β : ℝ) (w : ℕ → PrimalSpace d)
    (μ : ℕ → DualBlockSpace n m) :
    P.IsCentralizedProxALOrbit w0 μ0 τ β w μ ↔
      w 0 = w0 ∧ μ 0 = μ0 ∧ ∀ k : ℕ,
        linfEDist 0 (TauCeti.subdifferential (innerₗ (PrimalSpace d))
          (P.proxALSub β (w k) (μ k)) (w (k + 1))) ≤ ENNReal.ofReal (τ k) ∧
        μ (k + 1) = posPartM (μ k + β • P.totalConstraint (w (k + 1))) := by
  rw [isCentralizedProxALOrbit_def]

/-- Termination criterion of centralized proximal AL (`alg:c-prox-AL`) at iteration $k$. -/
def centralizedStopCond (w : ℕ → PrimalSpace d) (μ : ℕ → DualBlockSpace n m)
    (τ : ℕ → ℝ) (β ε₁ ε₂ : ℝ) (k : ℕ) : Prop :=
  linfNorm (w (k + 1) - w k) + β * τ k ≤ β * ε₁ ∧
    linfNormM (μ (k + 1) - μ k) ≤ β * ε₂

theorem centralizedStopCond_def (w : ℕ → PrimalSpace d) (μ : ℕ → DualBlockSpace n m)
    (τ : ℕ → ℝ) (β ε₁ ε₂ : ℝ) (k : ℕ) :
    centralizedStopCond w μ τ β ε₁ ε₂ k =
      (linfNorm (w (k + 1) - w k) + β * τ k ≤ β * ε₁ ∧
        linfNormM (μ (k + 1) - μ k) ≤ β * ε₂) := (rfl)

@[simp, grind =] theorem centralizedStopCond_iff (w : ℕ → PrimalSpace d)
    (μ : ℕ → DualBlockSpace n m) (τ : ℕ → ℝ) (β ε₁ ε₂ : ℝ) (k : ℕ) :
    centralizedStopCond w μ τ β ε₁ ε₂ k ↔
      linfNorm (w (k + 1) - w k) + β * τ k ≤ β * ε₁ ∧
        linfNormM (μ (k + 1) - μ k) ≤ β * ε₂ := by
  rw [centralizedStopCond_def]

end BasicFuns

end ConstrainedFLProblem

/-! ### Finite-sum strongly convex composite problem `(pb:fs-gl)` and Algorithm 2 -/

/-- Federated finite-sum composite problem $\min_w \sum_{i=0}^n P_i(w) + h(w)$ (`pb:fs-gl`). -/
@[ext]
structure FiniteSumComposite (d n : ℕ) where
  /-- Server smooth term $P_0$ (`P 0`) and local client smooth terms $P_1, \dots, P_n$. -/
  P : Fin (n + 1) → PrimalSpace d → ℝ
  /-- Nonsmooth closed convex composite term $h : \mathbb{R}^d \to (-\infty, \infty]$. -/
  h : PrimalSpace d → EReal

namespace FiniteSumComposite

section InnerDefs

variable {d n : ℕ} (F : FiniteSumComposite d n)

/-- Smooth finite-sum part $\sum_{i=0}^n P_i(w)$. -/
def totalSmooth (w : PrimalSpace d) : ℝ := ∑ i : Fin (n + 1), F.P i w

theorem totalSmooth_def (w : PrimalSpace d) :
    F.totalSmooth w = ∑ i : Fin (n + 1), F.P i w := (rfl)

/-- Composite objective $\ell(w) = \sum_{i=0}^n P_i(w) + h(w)$ (`pb:fs-gl`). -/
noncomputable def totalObj (w : PrimalSpace d) : EReal := (F.totalSmooth w : EReal) + F.h w

theorem totalObj_def (w : PrimalSpace d) :
    F.totalObj w = (F.totalSmooth w : EReal) + F.h w := (rfl)

/-- Strong convexity ($\sigma > 0$) and local Lipschitz gradient conditions on `F`
(`Pi-s-convex`). -/
def IsRegular (σ : ℝ) : Prop :=
  0 < σ ∧
  (∀ i : Fin (n + 1), ContDiff ℝ 1 (F.P i) ∧
    LocallyLipschitz (gradient (F.P i)) ∧ StrongConvexOn Set.univ σ (F.P i)) ∧
  VariationalAnalysis.IsProperPotential F.h ∧
  LowerSemicontinuous F.h ∧
  Convex ℝ {p : PrimalSpace d × ℝ | F.h p.1 ≤ (p.2 : EReal)}

theorem isRegular_def (σ : ℝ) :
    F.IsRegular σ =
      (0 < σ ∧
      (∀ i : Fin (n + 1), ContDiff ℝ 1 (F.P i) ∧
        LocallyLipschitz (gradient (F.P i)) ∧ StrongConvexOn Set.univ σ (F.P i)) ∧
      VariationalAnalysis.IsProperPotential F.h ∧
      LowerSemicontinuous F.h ∧
      Convex ℝ {p : PrimalSpace d × ℝ | F.h p.1 ≤ (p.2 : EReal)}) := (rfl)

@[simp, grind =] theorem isRegular_iff (σ : ℝ) :
    F.IsRegular σ ↔
      0 < σ ∧
      (∀ i : Fin (n + 1), ContDiff ℝ 1 (F.P i) ∧
        LocallyLipschitz (gradient (F.P i)) ∧ StrongConvexOn Set.univ σ (F.P i)) ∧
      VariationalAnalysis.IsProperPotential F.h ∧
      LowerSemicontinuous F.h ∧
      Convex ℝ {p : PrimalSpace d × ℝ | F.h p.1 ≤ (p.2 : EReal)} := by
  rw [isRegular_def]

/-- Server ADMM subproblem $\varphi_{0,t}(w)$ (`sbpb:phi-gt`). -/
noncomputable def admmServerSub (ρ : Fin n → ℝ) (uTilde : Fin n → PrimalSpace d)
    (w : PrimalSpace d) : EReal :=
  ((F.P 0 w + ∑ i : Fin n, (ρ i / 2) * ‖uTilde i - w‖ ^ 2 : ℝ) : EReal) + F.h w

theorem admmServerSub_def (ρ : Fin n → ℝ) (uTilde : Fin n → PrimalSpace d)
    (w : PrimalSpace d) :
    F.admmServerSub ρ uTilde w =
      ((F.P 0 w + ∑ i : Fin n, (ρ i / 2) * ‖uTilde i - w‖ ^ 2 : ℝ) : EReal) + F.h w := (rfl)

/-- Smooth part of the server ADMM subproblem $\varphi_{0,t}$. -/
noncomputable def admmServerSmooth (ρ : Fin n → ℝ) (uTilde : Fin n → PrimalSpace d)
    (w : PrimalSpace d) : ℝ :=
  F.P 0 w + ∑ i : Fin n, (ρ i / 2) * ‖uTilde i - w‖ ^ 2

theorem admmServerSmooth_def (ρ : Fin n → ℝ) (uTilde : Fin n → PrimalSpace d)
    (w : PrimalSpace d) :
    F.admmServerSmooth ρ uTilde w =
      F.P 0 w + ∑ i : Fin n, (ρ i / 2) * ‖uTilde i - w‖ ^ 2 := (rfl)

/-- Local client ADMM subproblem $\varphi_{i,t}(u_i)$ (`sbpb:phi-it`). -/
noncomputable def admmClientSub (ρ : Fin n → ℝ) (wNext : PrimalSpace d)
    (lam : Fin n → PrimalSpace d) (i : Fin n) (u : PrimalSpace d) : ℝ :=
  F.P i.succ u + ⟪lam i, u - wNext⟫_ℝ + (ρ i / 2) * ‖u - wNext‖ ^ 2

theorem admmClientSub_def (ρ : Fin n → ℝ) (wNext : PrimalSpace d)
    (lam : Fin n → PrimalSpace d) (i : Fin n) (u : PrimalSpace d) :
    F.admmClientSub ρ wNext lam i u =
      F.P i.succ u + ⟪lam i, u - wNext⟫_ℝ + (ρ i / 2) * ‖u - wNext‖ ^ 2 := (rfl)

/-- Decoupled reference point $\tilde{u}_i^t = u_i^t + \lambda_i^t / \rho_i$ (`def:tuit`). -/
noncomputable def admmUTilde (ρ : Fin n → ℝ) (u lam : Fin n → PrimalSpace d)
    (i : Fin n) : PrimalSpace d :=
  u i + (ρ i)⁻¹ • lam i

theorem admmUTilde_def (ρ : Fin n → ℝ) (u lam : Fin n → PrimalSpace d) (i : Fin n) :
    admmUTilde ρ u lam i = u i + (ρ i)⁻¹ • lam i := (rfl)

/-- Inner tolerance sequence $\varepsilon_{t+1} = q^t$. -/
def innerStepTol (q : ℝ) (t : ℕ) : ℝ := q ^ t

theorem innerStepTol_def (q : ℝ) (t : ℕ) : innerStepTol q t = q ^ t := (rfl)

/-- Local optimality/consensus residual $\tilde{\varepsilon}_{i,t+1}$ (`vareps-gt`). -/
noncomputable def admmLocalErr (ρ : Fin n → ℝ) (wNext : PrimalSpace d)
    (lamPrev uPrev : Fin n → PrimalSpace d) (i : Fin n) : ℝ :=
  linfNorm (gradient (F.admmClientSub ρ wNext lamPrev i) wNext - ρ i • (wNext - uPrev i))

theorem admmLocalErr_def (ρ : Fin n → ℝ) (wNext : PrimalSpace d)
    (lamPrev uPrev : Fin n → PrimalSpace d) (i : Fin n) :
    F.admmLocalErr ρ wNext lamPrev uPrev i =
      linfNorm (gradient (F.admmClientSub ρ wNext lamPrev i) wNext -
        ρ i • (wNext - uPrev i)) := (rfl)

/-- Valid trajectory of Algorithm 2 (`alg:admm-cvx-1`) for solving `(pb:fs-gl)`. -/
def IsInexactADMMOrbit (wTilde0 : PrimalSpace d) (q : ℝ) (ρ : Fin n → ℝ)
    (w : ℕ → PrimalSpace d) (u lam : ℕ → Fin n → PrimalSpace d) : Prop :=
  w 0 = wTilde0 ∧
  (∀ i : Fin n, u 0 i = wTilde0) ∧
  (∀ i : Fin n, lam 0 i = -gradient (F.P i.succ) wTilde0) ∧
  ∀ t : ℕ,
    linfEDist 0 (TauCeti.subdifferential (innerₗ (PrimalSpace d))
      (F.admmServerSub ρ (admmUTilde ρ (u t) (lam t))) (w (t + 1))) ≤
      ENNReal.ofReal (innerStepTol q t) ∧
    (∀ i : Fin n,
      linfNorm (gradient (F.admmClientSub ρ (w (t + 1)) (lam t) i) (u (t + 1) i)) ≤
        innerStepTol q t) ∧
    (∀ i : Fin n, lam (t + 1) i = lam t i + ρ i • (u (t + 1) i - w (t + 1)))

theorem isInexactADMMOrbit_def (wTilde0 : PrimalSpace d) (q : ℝ) (ρ : Fin n → ℝ)
    (w : ℕ → PrimalSpace d) (u lam : ℕ → Fin n → PrimalSpace d) :
    F.IsInexactADMMOrbit wTilde0 q ρ w u lam =
      (w 0 = wTilde0 ∧
      (∀ i : Fin n, u 0 i = wTilde0) ∧
      (∀ i : Fin n, lam 0 i = -gradient (F.P i.succ) wTilde0) ∧
      ∀ t : ℕ,
        linfEDist 0 (TauCeti.subdifferential (innerₗ (PrimalSpace d))
          (F.admmServerSub ρ (admmUTilde ρ (u t) (lam t))) (w (t + 1))) ≤
           ENNReal.ofReal (innerStepTol q t) ∧
        (∀ i : Fin n,
          linfNorm (gradient (F.admmClientSub ρ (w (t + 1)) (lam t) i) (u (t + 1) i)) ≤
            innerStepTol q t) ∧
        (∀ i : Fin n, lam (t + 1) i = lam t i + ρ i • (u (t + 1) i - w (t + 1)))) := (rfl)

@[simp, grind =] theorem isInexactADMMOrbit_iff (wTilde0 : PrimalSpace d) (q : ℝ)
    (ρ : Fin n → ℝ) (w : ℕ → PrimalSpace d) (u lam : ℕ → Fin n → PrimalSpace d) :
    F.IsInexactADMMOrbit wTilde0 q ρ w u lam ↔
      w 0 = wTilde0 ∧
      (∀ i : Fin n, u 0 i = wTilde0) ∧
      (∀ i : Fin n, lam 0 i = -gradient (F.P i.succ) wTilde0) ∧
      ∀ t : ℕ,
        linfEDist 0 (TauCeti.subdifferential (innerₗ (PrimalSpace d))
          (F.admmServerSub ρ (admmUTilde ρ (u t) (lam t))) (w (t + 1))) ≤
          ENNReal.ofReal (innerStepTol q t) ∧
        (∀ i : Fin n,
          linfNorm (gradient (F.admmClientSub ρ (w (t + 1)) (lam t) i) (u (t + 1) i)) ≤
            innerStepTol q t) ∧
        (∀ i : Fin n, lam (t + 1) i = lam t i + ρ i • (u (t + 1) i - w (t + 1))) := by
  rw [isInexactADMMOrbit_def]

/-- Termination criterion `(sbpb:stop)` of Algorithm 2 at inner iteration $t$. -/
noncomputable def innerStopCond (q : ℝ) (ρ : Fin n → ℝ) (w : ℕ → PrimalSpace d)
    (u lam : ℕ → Fin n → PrimalSpace d) (τ : ℝ) (t : ℕ) : Prop :=
  innerStepTol q t + ∑ i : Fin n, F.admmLocalErr ρ (w (t + 1)) (lam t) (u t) i ≤ τ

theorem innerStopCond_def (q : ℝ) (ρ : Fin n → ℝ) (w : ℕ → PrimalSpace d)
    (u lam : ℕ → Fin n → PrimalSpace d) (τ : ℝ) (t : ℕ) :
    F.innerStopCond q ρ w u lam τ t =
      (innerStepTol q t + ∑ i : Fin n, F.admmLocalErr ρ (w (t + 1)) (lam t) (u t) i ≤ τ) :=
  (rfl)

@[simp, grind =] theorem innerStopCond_iff (q : ℝ) (ρ : Fin n → ℝ) (w : ℕ → PrimalSpace d)
    (u lam : ℕ → Fin n → PrimalSpace d) (τ : ℝ) (t : ℕ) :
    F.innerStopCond q ρ w u lam τ t ↔
      innerStepTol q t + ∑ i : Fin n, F.admmLocalErr ρ (w (t + 1)) (lam t) (u t) i ≤ τ := by
  rw [innerStopCond_def]

end InnerDefs

/-- Convert an outer subproblem of `ConstrainedFLProblem` into a `FiniteSumComposite`. -/
noncomputable def ofConstrainedFL {d n : ℕ} {m : Fin (n + 1) → ℕ}
    (P : ConstrainedFLProblem d n m) (β : ℝ) (wPrev : PrimalSpace d)
    (μPrev : DualBlockSpace n m) : FiniteSumComposite d n where
  P := P.merit β wPrev μPrev
  h := P.h

theorem ofConstrainedFL_def {d n : ℕ} {m : Fin (n + 1) → ℕ}
    (P : ConstrainedFLProblem d n m) (β : ℝ) (wPrev : PrimalSpace d)
    (μPrev : DualBlockSpace n m) :
    ofConstrainedFL P β wPrev μPrev =
      ⟨P.merit β wPrev μPrev, P.h⟩ := (rfl)

@[simp, grind =] theorem ofConstrainedFL_P {d n : ℕ} {m : Fin (n + 1) → ℕ}
    (P : ConstrainedFLProblem d n m) (β : ℝ) (wPrev : PrimalSpace d)
    (μPrev : DualBlockSpace n m) :
    (ofConstrainedFL P β wPrev μPrev).P = P.merit β wPrev μPrev := (rfl)

@[simp, grind =] theorem ofConstrainedFL_h {d n : ℕ} {m : Fin (n + 1) → ℕ}
    (P : ConstrainedFLProblem d n m) (β : ℝ) (wPrev : PrimalSpace d)
    (μPrev : DualBlockSpace n m) :
    (ofConstrainedFL P β wPrev μPrev).h = P.h := (rfl)

theorem ofConstrainedFL_totalObj {d n : ℕ} {m : Fin (n + 1) → ℕ}
    (P : ConstrainedFLProblem d n m) (β : ℝ) (wPrev : PrimalSpace d)
    (μPrev : DualBlockSpace n m) (w : PrimalSpace d) :
    (ofConstrainedFL P β wPrev μPrev).totalObj w = P.proxALSub β wPrev μPrev w := by
  rw [totalObj_def, totalSmooth_def, ofConstrainedFL_P, ofConstrainedFL_h,
    P.sum_merit_eq_proxALSmooth, P.proxALSub_def]

end FiniteSumComposite

end Papers.arxiv_2310_10117
