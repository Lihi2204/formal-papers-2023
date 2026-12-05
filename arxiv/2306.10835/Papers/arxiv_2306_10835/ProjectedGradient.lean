module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lesage-Landry, Julien Pallage,
   "Online Dynamic Submodular Optimization", arXiv:2306.10835 (v3),
   https://arxiv.org/abs/2306.10835.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2306_10835.Preliminaries

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.SubGaussian

/-!
# Online Submodular Projected Gradient Descent

This module formalizes Section 4 of *Online Dynamic Submodular Optimization*
(`arXiv:2306.10835v3` by Antoine Lesage-Landry and Julien Pallage):

* **Feasible convex hull and projection (`feasibleHull`, `ospgdProjStep`)**: the convex hull
  $\mathrm{conv}(\mathcal{S}) \subseteq \mathbb{R}^V$ of characteristic vectors of feasible
  subsets, together with the Hilbert metric projection step
  $\mathbf{x}_{t+1} =
    \mathrm{proj}_{\mathrm{conv}(\mathcal{S})}(\mathbf{x}_t - \eta \mathbf{g}_t)$
  for $\mathbf{g}_t \in \partial \hat{f}_t(\mathbf{x}_t)$ (Eq. (9)).
* **`OSPGD` iterates and $\alpha$-approximation rounding (`ospgdIterates`, `IsAlphaRounding`)**:
  iterated projected subgradient steps (Eqs. (9)–(10)) and deterministic $\alpha$-rounding
  maps on $\mathrm{conv}(\mathcal{S})$.
* **Lovász-extension and dynamic $\alpha$-regret bounds (`ospgd_lovaszExtension_regret_le`,
  `ospgd_dynamicAlphaRegret_le`, `ospgd_sublinear`)**: repaired Theorem 4.1 establishing the
  $O(\sqrt{T}(1 + V_T))$ dynamic $\alpha$-regret bound
  $$\mathcal{R}_\alpha^{\mathrm{d}}(T) \leq \alpha \left(\frac{\sqrt{n}}{\delta} V_T +
    \frac{5n}{2\delta} + 8 M^2 \delta\right)\sqrt{T}$$
  for step size $\eta = \delta / \sqrt{T}$, and Hannan consistency (`IsSublinear`) whenever
  $V_T / \sqrt{T} \to 0$.
* **Randomized rounding and unconstrained threshold rounding (`ospgd_expected_dynamicRegret_le`,
  `ospgd_highProb_dynamicRegret_le`, `ospgd_threshold_expected_dynamicRegret_le`,
  `ospgd_threshold_highProb_dynamicRegret_le`)**: repaired Corollary 4.2 giving expected and
  high-probability dynamic $1$-regret bounds for unbiased randomized rounding, together with an
  unconditional specialization to independent $\mathrm{Uniform}[0, 1]$ threshold rounding
  $\{e \in V \mid x_e \geq p\}$ in the unconstrained setting $\mathcal{S} = 2^V$.

## Main declarations

* `feasibleHull`, `feasibleHull_def`, `feasibleHull_nonempty`, `convex_feasibleHull`,
  `feasibleHull_isComplete`, `indicatorVec_mem_feasibleHull`, `zero_mem_feasibleHull_univ`,
  `mem_Icc_of_mem_feasibleHull`, `norm_le_sqrt_card_of_mem_feasibleHull`.
* `ospgdProjStep`, `ospgdProjStep_def`, `ospgdProjStep_mem`, `ospgdIterates`,
  `ospgdIterates_zero`, `ospgdIterates_succ_of_lt`, `ospgdIterates_mem`, `IsAlphaRounding`,
  `isAlphaRounding_def`, `isAlphaRounding_iff`, `IsAlphaRounding.mem`, `IsAlphaRounding.le`.
* `ospgd_lovaszExtension_regret_le`, `ospgd_dynamicAlphaRegret_le`, `ospgd_sublinear`.
* `ospgd_expected_dynamicRegret_le`, `ospgd_highProb_dynamicRegret_le`,
  `ospgd_threshold_expected_dynamicRegret_le`, `ospgd_threshold_highProb_dynamicRegret_le`.
* `exists_ospgd_witness_fin_two`.

## Source correspondence

* Section 4 (`Projected gradient descent-based approach`): `ospgdProjStep`, `ospgdIterates`
  (Eqs. (9)–(10)), `ospgd_dynamicAlphaRegret_le`, `ospgd_sublinear` (repaired Theorem 4.1,
  Eqs. (11)–(13)), `ospgd_expected_dynamicRegret_le`, `ospgd_highProb_dynamicRegret_le`,
  `ospgd_threshold_expected_dynamicRegret_le`, `ospgd_threshold_highProb_dynamicRegret_le`
  (repaired Corollary 4.2, Eqs. (14)–(16), and unconstrained threshold rounding specialization).

## Formalization notes

* Section 4 (Theorem 4.1, Eqs. (9)–(13), Assumption 3.2): the proof squares
  $\|\mathbf{g}_t\|_2 \leq 4M$ as $8M$ instead of $(4M)^2 = 16M^2$ inside
  $\frac{\eta}{2}\|\mathbf{g}_t\|_2^2$, yielding $4M\delta$ instead of $8M^2\delta$, writes
  $\sqrt{n}\,\delta\, V_T$ instead of $\frac{\sqrt{n}}{\delta} V_T$ when substituting
  $\eta = \delta / \sqrt{T}$ into $\frac{\sqrt{n}}{\eta} V_T$, and bounds $|f_t(S)| \leq M$
  only on $S \in \mathcal{S}$ in Assumption 3.2 whereas the Lovász subgradient norm bound
  requires global boundedness on all $S \subseteq V$ (along with $f_t(\emptyset) = 0$,
  $\alpha \geq 0$, and $\mathbf{x}_0 \in \mathrm{conv}(\mathcal{S})$).
* Section 4 (Corollary 4.2, Eqs. (14)–(16)): replaces $M\sqrt{2T\log(1/\epsilon)}$ from
  Hoeffding's inequality (Eq. (16)) by $2M\delta\log(1/\epsilon)\sqrt{T}$ in the
  high-probability dynamic regret bound and inherits the two Theorem 4.1 coefficient errors.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2306_10835

open Optimization

/-! ### Feasible convex hull and projection geometry -/

section FeasibleHull

variable {V : Type*} [DecidableEq V]

/-- Convex hull `conv(Sset) ⊆ EuclideanSpace ℝ V` of the `{0, 1}`-indicator vectors of
feasible subsets `S ∈ Sset`. -/
def feasibleHull (Sset : Set (Finset V)) : Set (EuclideanSpace ℝ V) :=
  convexHull ℝ (indicatorVec '' Sset)

/-- Definitional formula for `feasibleHull`. -/
theorem feasibleHull_def (Sset : Set (Finset V)) :
    feasibleHull Sset = convexHull ℝ (indicatorVec '' Sset) :=
  rfl

/-- Whenever `Sset` is nonempty, `feasibleHull Sset` is nonempty. -/
theorem feasibleHull_nonempty {Sset : Set (Finset V)} (hne : Sset.Nonempty) :
    (feasibleHull Sset).Nonempty :=
  let ⟨S, hS⟩ := hne
  ⟨indicatorVec S, subset_convexHull ℝ (indicatorVec '' Sset) ⟨S, hS, rfl⟩⟩

/-- `feasibleHull Sset` is convex in `EuclideanSpace ℝ V`. -/
theorem convex_feasibleHull (Sset : Set (Finset V)) : Convex ℝ (feasibleHull Sset) :=
  convex_convexHull ℝ (indicatorVec '' Sset)

/-- `feasibleHull Sset` is complete in `EuclideanSpace ℝ V` when `V` is finite. -/
theorem feasibleHull_isComplete [Finite V] (Sset : Set (Finset V)) :
    IsComplete (feasibleHull Sset) := by
  have : Fintype V := Fintype.ofFinite V
  exact (subset_closedBall_and_isCompact_convexHull_indicatorVec Sset).2.isComplete

/-- Every feasible subset `S ∈ Sset` embeds into `feasibleHull Sset` via `indicatorVec`. -/
theorem indicatorVec_mem_feasibleHull {Sset : Set (Finset V)} {S : Finset V} (hS : S ∈ Sset) :
    indicatorVec S ∈ feasibleHull Sset :=
  subset_convexHull ℝ (indicatorVec '' Sset) ⟨S, hS, rfl⟩

/-- The origin `0 : EuclideanSpace ℝ V` belongs to `feasibleHull (Set.univ : Set (Finset V))`. -/
theorem zero_mem_feasibleHull_univ :
    (0 : EuclideanSpace ℝ V) ∈ feasibleHull (Set.univ : Set (Finset V)) := by
  have hzero : indicatorVec (∅ : Finset V) = 0 := by
    ext e
    simp
  rw [← hzero]
  exact indicatorVec_mem_feasibleHull (Set.mem_univ ∅)

/-- Every point in `feasibleHull Sset` has coordinates in `[0, 1]`. -/
theorem mem_Icc_of_mem_feasibleHull {Sset : Set (Finset V)} {x : EuclideanSpace ℝ V}
    (hx : x ∈ feasibleHull Sset) (e : V) :
    0 ≤ x e ∧ x e ≤ 1 :=
  mem_Icc_of_mem_convexHull_indicatorVec hx e

/-- Every point in `feasibleHull Sset` has Euclidean norm at most `√(card V)`. -/
theorem norm_le_sqrt_card_of_mem_feasibleHull [Fintype V] {Sset : Set (Finset V)}
    {x : EuclideanSpace ℝ V} (hx : x ∈ feasibleHull Sset) :
    ‖x‖ ≤ Real.sqrt (Fintype.card V : ℝ) :=
  norm_le_sqrt_card_of_mem_convexHull_indicatorVec hx

end FeasibleHull

/-! ### `OSPGD` projection step, iterates, and $\alpha$-approximation rounding -/

section Algorithm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single projected subgradient step
`proj_{feasibleHull Sset} (x - η • lovaszSubgradient f x)`. -/
noncomputable def ospgdProjStep (Sset : Set (Finset V)) (hne : (feasibleHull Sset).Nonempty)
    (f : Finset V → ℝ) (η : ℝ) (x : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  GameTheory.hilbertProjection (feasibleHull Sset) hne (feasibleHull_isComplete Sset)
    (convex_feasibleHull Sset) (x - η • lovaszSubgradient f x)

/-- Definitional formula for `ospgdProjStep`. -/
theorem ospgdProjStep_def (Sset : Set (Finset V)) (hne : (feasibleHull Sset).Nonempty)
    (f : Finset V → ℝ) (η : ℝ) (x : EuclideanSpace ℝ V) :
    ospgdProjStep Sset hne f η x =
      GameTheory.hilbertProjection (feasibleHull Sset) hne (feasibleHull_isComplete Sset)
        (convex_feasibleHull Sset) (x - η • lovaszSubgradient f x) :=
  rfl

/-- Every output of `ospgdProjStep` lies in `feasibleHull Sset`. -/
theorem ospgdProjStep_mem (Sset : Set (Finset V)) (hne : (feasibleHull Sset).Nonempty)
    (f : Finset V → ℝ) (η : ℝ) (x : EuclideanSpace ℝ V) :
    ospgdProjStep Sset hne f η x ∈ feasibleHull Sset :=
  GameTheory.hilbertProjection_mem (feasibleHull Sset) hne (feasibleHull_isComplete Sset)
    (convex_feasibleHull Sset) (x - η • lovaszSubgradient f x)

/-- Sequence of continuous iterates produced by `OSPGD` with step size `η` starting from `x₀`.
For `t ≥ T`, iterates stay constant at the horizon-`T` iterate. -/
noncomputable def ospgdIterates (Sset : Set (Finset V)) (hne : (feasibleHull Sset).Nonempty)
    (T : ℕ) (f : Fin T → Finset V → ℝ) (η : ℝ) (x₀ : EuclideanSpace ℝ V) :
    ℕ → EuclideanSpace ℝ V
  | 0 => x₀
  | t + 1 =>
      if ht : t < T then
        ospgdProjStep Sset hne (f ⟨t, ht⟩) η (ospgdIterates Sset hne T f η x₀ t)
      else
        ospgdIterates Sset hne T f η x₀ t

/-- Initial iterate of `ospgdIterates` at `t = 0`. -/
@[simp]
theorem ospgdIterates_zero (Sset : Set (Finset V)) (hne : (feasibleHull Sset).Nonempty)
    (T : ℕ) (f : Fin T → Finset V → ℝ) (η : ℝ) (x₀ : EuclideanSpace ℝ V) :
    ospgdIterates Sset hne T f η x₀ 0 = x₀ :=
  rfl

/-- One-step recursion for `ospgdIterates` at round `t < T`. -/
theorem ospgdIterates_succ_of_lt (Sset : Set (Finset V)) (hne : (feasibleHull Sset).Nonempty)
    (T : ℕ) (f : Fin T → Finset V → ℝ) (η : ℝ) (x₀ : EuclideanSpace ℝ V)
    {t : ℕ} (ht : t < T) :
    ospgdIterates Sset hne T f η x₀ (t + 1) =
      ospgdProjStep Sset hne (f ⟨t, ht⟩) η (ospgdIterates Sset hne T f η x₀ t) :=
  dite_eq_left ht

/-- All iterates of `ospgdIterates` lie in `feasibleHull Sset` whenever
`x₀ ∈ feasibleHull Sset`. -/
theorem ospgdIterates_mem (Sset : Set (Finset V)) (hne : (feasibleHull Sset).Nonempty)
    (T : ℕ) (f : Fin T → Finset V → ℝ) (η : ℝ) {x₀ : EuclideanSpace ℝ V}
    (hx₀ : x₀ ∈ feasibleHull Sset) (t : ℕ) :
    ospgdIterates Sset hne T f η x₀ t ∈ feasibleHull Sset := by
  induction t with
  | zero => exact hx₀
  | succ t ih =>
    by_cases ht : t < T
    · rw [ospgdIterates_succ_of_lt Sset hne T f η x₀ ht]
      exact ospgdProjStep_mem Sset hne (f ⟨t, ht⟩) η _
    · change (if ht' : t < T then _ else ospgdIterates Sset hne T f η x₀ t) ∈ feasibleHull Sset
      rw [dite_eq_right ht]
      exact ih

/-- Deterministic `α`-approximation rounding predicate on `feasibleHull Sset`: for every
fractional vector `x ∈ feasibleHull Sset`, `round x ∈ Sset` and
`f (round x) ≤ α * lovaszExtension f x`. -/
def IsAlphaRounding (Sset : Set (Finset V)) (α : ℝ) (f : Finset V → ℝ)
    (round : EuclideanSpace ℝ V → Finset V) : Prop :=
  ∀ x ∈ feasibleHull Sset, round x ∈ Sset ∧ f (round x) ≤ α * lovaszExtension f x

/-- Definitional formula for `IsAlphaRounding`. -/
theorem isAlphaRounding_def (Sset : Set (Finset V)) (α : ℝ) (f : Finset V → ℝ)
    (round : EuclideanSpace ℝ V → Finset V) :
    IsAlphaRounding Sset α f round =
      (∀ x ∈ feasibleHull Sset, round x ∈ Sset ∧ f (round x) ≤ α * lovaszExtension f x) :=
  rfl

/-- Logical equivalence unfolding `IsAlphaRounding`. -/
@[simp, grind =]
theorem isAlphaRounding_iff {Sset : Set (Finset V)} {α : ℝ} {f : Finset V → ℝ}
    {round : EuclideanSpace ℝ V → Finset V} :
    IsAlphaRounding Sset α f round ↔
      ∀ x ∈ feasibleHull Sset, round x ∈ Sset ∧ f (round x) ≤ α * lovaszExtension f x :=
  Iff.rfl

/-- Feasibility of the rounded subset for an `α`-approximation rounding map. -/
theorem IsAlphaRounding.mem {Sset : Set (Finset V)} {α : ℝ} {f : Finset V → ℝ}
    {round : EuclideanSpace ℝ V → Finset V} (h : IsAlphaRounding Sset α f round)
    {x : EuclideanSpace ℝ V} (hx : x ∈ feasibleHull Sset) :
    round x ∈ Sset :=
  (h x hx).1

/-- Objective bound `f (round x) ≤ α * lovaszExtension f x` for an
`α`-approximation rounding map. -/
theorem IsAlphaRounding.le {Sset : Set (Finset V)} {α : ℝ} {f : Finset V → ℝ}
    {round : EuclideanSpace ℝ V → Finset V} (h : IsAlphaRounding Sset α f round)
    {x : EuclideanSpace ℝ V} (hx : x ∈ feasibleHull Sset) :
    f (round x) ≤ α * lovaszExtension f x :=
  (h x hx).2

end Algorithm

/-! ### Core Lovász-extension dynamic regret bound -/

section CoreRegretBound

private lemma lovaszExtension_indicatorVec_of_map_empty {V : Type*} [Fintype V] [DecidableEq V]
    {f : Finset V → ℝ} (h0 : f ∅ = 0) (S : Finset V) :
    lovaszExtension f (indicatorVec S) = f S := by
  have hfun : (indicatorVec S : V → ℝ) = fun e ↦ if e ∈ S then (1 : ℝ) else 0 :=
    funext (indicatorVec_apply S)
  rw [hfun, lovaszExtension_indicator_of_map_empty h0 S]

private lemma inner_lovaszSubgradient_le_of_ospgdProjStep {V : Type*} [Fintype V] [DecidableEq V]
    {Sset : Set (Finset V)} (hne : (feasibleHull Sset).Nonempty) (f : Finset V → ℝ)
    {η : ℝ} (hη : 0 < η) {x y : EuclideanSpace ℝ V} (hy : y ∈ feasibleHull Sset) :
    inner ℝ (lovaszSubgradient f x) (x - y) ≤
      (1 / (2 * η)) * (‖x - y‖ ^ 2 - ‖ospgdProjStep Sset hne f η x - y‖ ^ 2) +
        (η / 2) * ‖lovaszSubgradient f x‖ ^ 2 := by
  let g := lovaszSubgradient f x
  let p := ospgdProjStep Sset hne f η x
  have hproj_y :
      GameTheory.hilbertProjection (feasibleHull Sset) hne (feasibleHull_isComplete Sset)
        (convex_feasibleHull Sset) y = y :=
    GameTheory.hilbertProjection_eq_self hne (feasibleHull_isComplete Sset)
      (convex_feasibleHull Sset) hy
  have hlip := (GameTheory.lipschitzWith_one_hilbertProjection (feasibleHull Sset) hne
    (feasibleHull_isComplete Sset) (convex_feasibleHull Sset)).dist_le_mul (x - η • g) y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← ospgdProjStep_def, hproj_y] at hlip
  have hrew : (x - η • g) - y = (x - y) - η • g := by abel
  rw [hrew] at hlip
  have hsq_le : ‖p - y‖ ^ 2 ≤ ‖(x - y) - η • g‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hlip 2
  have hexp :
      ‖(x - y) - η • g‖ ^ 2 =
        ‖x - y‖ ^ 2 - 2 * η * inner ℝ g (x - y) + η ^ 2 * ‖g‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x - y) g, norm_smul,
      Real.norm_of_nonneg hη.le, mul_pow]
    ring
  have h2η : 2 * η ≠ 0 := by positivity
  have hmul :
      2 * η * inner ℝ g (x - y) ≤ (‖x - y‖ ^ 2 - ‖p - y‖ ^ 2) + η ^ 2 * ‖g‖ ^ 2 := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 2 * η)
  have hcalc :
      ((‖x - y‖ ^ 2 - ‖p - y‖ ^ 2) + η ^ 2 * ‖g‖ ^ 2) / (2 * η) =
        (1 / (2 * η)) * (‖x - y‖ ^ 2 - ‖p - y‖ ^ 2) + (η / 2) * ‖g‖ ^ 2 := by
    field_simp [h2η]
  rwa [mul_div_cancel_left₀ _ h2η, hcalc] at hdiv

private lemma norm_sub_sq_sub_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x p y : E) :
    ‖x - y‖ ^ 2 - ‖p - y‖ ^ 2 = (‖x‖ ^ 2 - ‖p‖ ^ 2) + 2 * (inner ℝ p y - inner ℝ x y) := by
  rw [norm_sub_sq_real x y, norm_sub_sq_real p y]
  ring

private lemma sum_norm_sq_sub_succ {E : Type*} [NormedAddCommGroup E] (T : ℕ) (x : ℕ → E) :
    ∑ t : Fin T, (‖x t.1‖ ^ 2 - ‖x (t.1 + 1)‖ ^ 2) = ‖x 0‖ ^ 2 - ‖x T‖ ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

private lemma sum_inner_succ_sub_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : ℕ) (x : ℕ → E) (y : Fin (m + 1) → E) :
    ∑ t : Fin (m + 1), (inner ℝ (x (t.1 + 1)) (y t) - inner ℝ (x t.1) (y t)) =
      inner ℝ (x (m + 1)) (y (Fin.last m)) - inner ℝ (x 0) (y 0) +
        ∑ k : Fin m, inner ℝ (x (k.1 + 1)) (y k.castSucc - y k.succ) := by
  induction m with
  | zero =>
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rfl
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc]
    rw [ih (fun t : Fin (m + 1) ↦ y t.castSucc)]
    have hsplit :
        (∑ k : Fin (m + 1), inner ℝ (x (k.1 + 1)) (y k.castSucc - y k.succ)) =
          (∑ k : Fin m, inner ℝ (x (k.1 + 1)) (y k.castSucc.castSucc - y k.succ.castSucc)) +
            inner ℝ (x (m + 1))
              (y (Fin.last m : Fin (m + 1)).castSucc - y (Fin.last (m + 1))) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rfl
    rw [hsplit, inner_sub_right]
    simp only [Fin.val_last, Fin.castSucc_zero]
    ring

/-- **Core Lovász-extension dynamic regret bound for `OSPGD`**: for any submodular cost
sequence `(f_t)_{t < T}` bounded by `M`, comparator sequence `Sstar t ∈ Sset`, initial point
`x₀ ∈ feasibleHull Sset`, and step size `η = δ / √T` (`0 < δ`),
`∑ t, (lovaszExtension (f t) (x t) - lovaszExtension (f t) (indicatorVec (Sstar t)))` is at most
`((√n / δ) * pathVariation T Sstar + (5 * n) / (2 * δ) + 8 * M ^ 2 * δ) * √T`. -/
theorem ospgd_lovaszExtension_regret_le {V : Type*} [Fintype V] [DecidableEq V]
    {Sset : Set (Finset V)} {T : ℕ} {f : Fin T → Finset V → ℝ}
    {Sstar : Fin T → Finset V} {x₀ : EuclideanSpace ℝ V} {M δ : ℝ}
    (hf : ∀ t : Fin T, TauCeti.IsSubmodular (f t))
    (hM : ∀ (t : Fin T) (S : Finset V), |f t S| ≤ M)
    (hSstar : ∀ t : Fin T, Sstar t ∈ Sset)
    (hx₀ : x₀ ∈ feasibleHull Sset) (hδ : 0 < δ) :
    ∑ t : Fin T,
        (lovaszExtension (f t)
            (ospgdIterates Sset ⟨x₀, hx₀⟩ T f (δ / Real.sqrt (T : ℝ)) x₀ t.1) -
          lovaszExtension (f t) (indicatorVec (Sstar t))) ≤
      ((Real.sqrt (Fintype.card V : ℝ) / δ) * pathVariation T Sstar +
        (5 * (Fintype.card V : ℝ)) / (2 * δ) + 8 * M ^ 2 * δ) * Real.sqrt (T : ℝ) := by
  cases T with
  | zero => simp
  | succ m =>
    let T : ℕ := m + 1
    let hne : (feasibleHull Sset).Nonempty := ⟨x₀, hx₀⟩
    let η : ℝ := δ / Real.sqrt (T : ℝ)
    let x : ℕ → EuclideanSpace ℝ V := ospgdIterates Sset hne T f η x₀
    let y : Fin T → EuclideanSpace ℝ V := fun t ↦ indicatorVec (Sstar t)
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
    have hη_pos : 0 < η := div_pos hδ hsqrtT_pos
    have hx_mem : ∀ k : ℕ, x k ∈ feasibleHull Sset :=
      ospgdIterates_mem Sset hne T f η hx₀
    have hx_norm : ∀ k : ℕ, ‖x k‖ ≤ Real.sqrt (Fintype.card V : ℝ) := fun k ↦
      norm_le_sqrt_card_of_mem_feasibleHull (hx_mem k)
    have hy_mem : ∀ t : Fin T, y t ∈ feasibleHull Sset := fun t ↦
      indicatorVec_mem_feasibleHull (hSstar t)
    have hy_norm : ∀ t : Fin T, ‖y t‖ ≤ Real.sqrt (Fintype.card V : ℝ) := fun t ↦
      norm_le_sqrt_card_of_mem_feasibleHull (hy_mem t)
    have hstep_le :
        ∀ t : Fin T,
          lovaszExtension (f t) (x t.1) - lovaszExtension (f t) (y t) ≤
            (1 / (2 * η)) * (‖x t.1‖ ^ 2 - ‖x (t.1 + 1)‖ ^ 2) +
              (1 / η) * (inner ℝ (x (t.1 + 1)) (y t) - inner ℝ (x t.1) (y t)) +
              8 * M ^ 2 * η := by
      intro t
      have hsubg := lovaszExtension_sub_le_inner_lovaszSubgradient (hf t) (x t.1) (y t)
      have hproj := inner_lovaszSubgradient_le_of_ospgdProjStep hne (f t) hη_pos (hy_mem t)
        (x := x t.1)
      have hsucc : ospgdProjStep Sset hne (f t) η (x t.1) = x (t.1 + 1) := by
        have ht : t.1 < T := t.isLt
        have heq := ospgdIterates_succ_of_lt Sset hne T f η x₀ ht
        simpa [x] using heq.symm
      rw [hsucc, norm_sub_sq_sub_norm_sub_sq] at hproj
      have hg_norm : ‖lovaszSubgradient (f t) (x t.1)‖ ≤ 4 * M :=
        norm_lovaszSubgradient_le (hf t) (hM t) (x t.1)
      have hg_sq : ‖lovaszSubgradient (f t) (x t.1)‖ ^ 2 ≤ (4 * M) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hg_norm 2
      have hgrad_term : (η / 2) * ‖lovaszSubgradient (f t) (x t.1)‖ ^ 2 ≤ 8 * M ^ 2 * η := by
        have hmul := mul_le_mul_of_nonneg_left hg_sq (by positivity : 0 ≤ η / 2)
        have hring : (η / 2) * (4 * M) ^ 2 = 8 * M ^ 2 * η := by ring
        exact hmul.trans_eq hring
      have hsplit :
          (1 / (2 * η)) *
              ((‖x t.1‖ ^ 2 - ‖x (t.1 + 1)‖ ^ 2) +
                2 * (inner ℝ (x (t.1 + 1)) (y t) - inner ℝ (x t.1) (y t))) =
            (1 / (2 * η)) * (‖x t.1‖ ^ 2 - ‖x (t.1 + 1)‖ ^ 2) +
              (1 / η) * (inner ℝ (x (t.1 + 1)) (y t) - inner ℝ (x t.1) (y t)) := by
        have hηne : η ≠ 0 := hη_pos.ne'
        field_simp [hηne]
      linarith
    have hsum_le :
        (∑ t : Fin T, (lovaszExtension (f t) (x t.1) - lovaszExtension (f t) (y t))) ≤
          (1 / (2 * η)) * (‖x 0‖ ^ 2 - ‖x T‖ ^ 2) +
            (1 / η) *
              (inner ℝ (x (m + 1)) (y (Fin.last m)) - inner ℝ (x 0) (y 0) +
                ∑ k : Fin m, inner ℝ (x (k.1 + 1)) (y k.castSucc - y k.succ)) +
            (T : ℝ) * (8 * M ^ 2 * η) := by
      calc
        ∑ t : Fin T, (lovaszExtension (f t) (x t.1) - lovaszExtension (f t) (y t))
            ≤ ∑ t : Fin T,
                ((1 / (2 * η)) * (‖x t.1‖ ^ 2 - ‖x (t.1 + 1)‖ ^ 2) +
                  (1 / η) * (inner ℝ (x (t.1 + 1)) (y t) - inner ℝ (x t.1) (y t)) +
                  8 * M ^ 2 * η) :=
              Finset.sum_le_sum fun t _ ↦ hstep_le t
        _ = (1 / (2 * η)) * (∑ t : Fin T, (‖x t.1‖ ^ 2 - ‖x (t.1 + 1)‖ ^ 2)) +
              (1 / η) *
                (∑ t : Fin T, (inner ℝ (x (t.1 + 1)) (y t) - inner ℝ (x t.1) (y t))) +
              (T : ℝ) * (8 * M ^ 2 * η) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ = _ := by
            rw [sum_norm_sq_sub_succ T x, sum_inner_succ_sub_inner m x y]
    set n : ℕ := Fintype.card V
    have hcard_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hx0_sq : ‖x 0‖ ^ 2 - ‖x T‖ ^ 2 ≤ (n : ℝ) := by
      have h0 := pow_le_pow_left₀ (norm_nonneg _) (hx_norm 0) 2
      rw [Real.sq_sqrt hcard_nonneg] at h0
      linarith [sq_nonneg ‖x T‖]
    have hinner_end : inner ℝ (x (m + 1)) (y (Fin.last m)) ≤ (n : ℝ) := by
      have hcs := real_inner_le_norm (x (m + 1)) (y (Fin.last m))
      have hmul :
          ‖x (m + 1)‖ * ‖y (Fin.last m)‖ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        mul_le_mul (hx_norm (m + 1)) (hy_norm (Fin.last m)) (norm_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt hcard_nonneg] at hmul
      exact hcs.trans hmul
    have hinner_start : -inner ℝ (x 0) (y 0) ≤ (n : ℝ) := by
      have hcs := neg_le_abs (inner ℝ (x 0) (y 0))
      have habs := abs_real_inner_le_norm (x 0) (y 0)
      have hmul : ‖x 0‖ * ‖y 0‖ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        mul_le_mul (hx_norm 0) (hy_norm 0) (norm_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt hcard_nonneg] at hmul
      exact hcs.trans (habs.trans hmul)
    have hvar_sum :
        (∑ k : Fin m, inner ℝ (x (k.1 + 1)) (y k.castSucc - y k.succ)) ≤
          Real.sqrt (n : ℝ) * pathVariation T Sstar := by
      have hpath :
          pathVariation T Sstar =
            ∑ k : Fin m, Real.sqrt (symmDiffCard (Sstar k.succ) (Sstar k.castSucc) : ℝ) :=
        pathVariation_succ m Sstar
      rw [hpath, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hcs := real_inner_le_norm (x (k.1 + 1)) (y k.castSucc - y k.succ)
      have hdist :
          ‖y k.castSucc - y k.succ‖ =
            Real.sqrt (symmDiffCard (Sstar k.succ) (Sstar k.castSucc) : ℝ) := by
        rw [norm_sub_rev]
        exact norm_indicatorVec_sub_indicatorVec (Sstar k.succ) (Sstar k.castSucc)
      rw [hdist] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right (hx_norm (k.1 + 1)) (Real.sqrt_nonneg _))
    have hterm1 : (1 / (2 * η)) * (‖x 0‖ ^ 2 - ‖x T‖ ^ 2) ≤ (1 / (2 * η)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hx0_sq (by positivity)
    have hterm2 :
        (1 / η) *
            (inner ℝ (x (m + 1)) (y (Fin.last m)) - inner ℝ (x 0) (y 0) +
              ∑ k : Fin m, inner ℝ (x (k.1 + 1)) (y k.castSucc - y k.succ)) ≤
          (1 / η) * (2 * (n : ℝ) + Real.sqrt (n : ℝ) * pathVariation T Sstar) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    have hrhs_eq :
        (1 / (2 * η)) * (n : ℝ) +
            (1 / η) * (2 * (n : ℝ) + Real.sqrt (n : ℝ) * pathVariation T Sstar) +
            (T : ℝ) * (8 * M ^ 2 * η) =
          ((Real.sqrt (n : ℝ) / δ) * pathVariation T Sstar +
            (5 * (n : ℝ)) / (2 * δ) + 8 * M ^ 2 * δ) * Real.sqrt (T : ℝ) := by
      have hδne : δ ≠ 0 := hδ.ne'
      have hsqT : Real.sqrt (T : ℝ) ≠ 0 := hsqrtT_pos.ne'
      have hsq_sq : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hT_pos.le
      dsimp only [η]
      field_simp [hδne, hsqT]
      rw [hsq_sq]
      ring
    linarith

end CoreRegretBound

/-! ### Dynamic $\alpha$-regret bound and Hannan consistency -/

section DeterministicRegret

/-- **Dynamic $\alpha$-regret bound for `OSPGD`**: under normalized submodular cost functions
`(f_t)_{t < T}` bounded by `M`, comparator sequence `Sstar t ∈ Sset`, initial point
`x₀ ∈ feasibleHull Sset`, step size `η = δ / √T` (`0 < δ`), and deterministic `α`-approximation
rounding maps `round t` (`0 ≤ α`),
`dynamicAlphaRegret T α f (fun t ↦ round t (x t)) Sstar ≤
  α * ((√n / δ) * pathVariation T Sstar + (5 * n) / (2 * δ) + 8 * M ^ 2 * δ) * √T`. -/
theorem ospgd_dynamicAlphaRegret_le {V : Type*} [Fintype V] [DecidableEq V]
    {Sset : Set (Finset V)} {T : ℕ} {f : Fin T → Finset V → ℝ}
    {Sstar : Fin T → Finset V} {x₀ : EuclideanSpace ℝ V} {M δ α : ℝ}
    {round : Fin T → EuclideanSpace ℝ V → Finset V}
    (h0 : ∀ t : Fin T, f t ∅ = 0)
    (hf : ∀ t : Fin T, TauCeti.IsSubmodular (f t))
    (hM : ∀ (t : Fin T) (S : Finset V), |f t S| ≤ M)
    (hSstar : ∀ t : Fin T, Sstar t ∈ Sset)
    (hx₀ : x₀ ∈ feasibleHull Sset) (hδ : 0 < δ) (hα : 0 ≤ α)
    (hround : ∀ t : Fin T, IsAlphaRounding Sset α (f t) (round t)) :
    dynamicAlphaRegret T α f
        (fun t ↦ round t (ospgdIterates Sset ⟨x₀, hx₀⟩ T f (δ / Real.sqrt (T : ℝ)) x₀ t.1))
        Sstar ≤
      α * ((Real.sqrt (Fintype.card V : ℝ) / δ) * pathVariation T Sstar +
        (5 * (Fintype.card V : ℝ)) / (2 * δ) + 8 * M ^ 2 * δ) * Real.sqrt (T : ℝ) := by
  let x := ospgdIterates Sset ⟨x₀, hx₀⟩ T f (δ / Real.sqrt (T : ℝ)) x₀
  have hx_mem : ∀ t : Fin T, x t.1 ∈ feasibleHull Sset := fun t ↦
    ospgdIterates_mem Sset ⟨x₀, hx₀⟩ T f (δ / Real.sqrt (T : ℝ)) hx₀ t.1
  have hsum_le :
      dynamicAlphaRegret T α f (fun t ↦ round t (x t.1)) Sstar ≤
        α * ∑ t : Fin T,
          (lovaszExtension (f t) (x t.1) - lovaszExtension (f t) (indicatorVec (Sstar t))) := by
    rw [dynamicAlphaRegret_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hround_t := (hround t).le (hx_mem t)
    have hind_t := lovaszExtension_indicatorVec_of_map_empty (h0 t) (Sstar t)
    rw [hind_t]
    linarith
  have hcore := mul_le_mul_of_nonneg_left
    (ospgd_lovaszExtension_regret_le hf hM hSstar hx₀ hδ) hα
  have hassoc :
      α * (((Real.sqrt (Fintype.card V : ℝ) / δ) * pathVariation T Sstar +
          (5 * (Fintype.card V : ℝ)) / (2 * δ) + 8 * M ^ 2 * δ) * Real.sqrt (T : ℝ)) =
        α * ((Real.sqrt (Fintype.card V : ℝ) / δ) * pathVariation T Sstar +
          (5 * (Fintype.card V : ℝ)) / (2 * δ) + 8 * M ^ 2 * δ) * Real.sqrt (T : ℝ) := by
    ring
  exact hsum_le.trans (hcore.trans_eq hassoc)

/-- **Hannan consistency (`IsSublinear`) of `OSPGD`**: when the cumulative round-optimum path
variation satisfies `pathVariation T (Sstar T) / √T → 0` as `T → ∞`, the positive part of the
dynamic `α`-regret of `OSPGD` is sublinear in `T`. -/
theorem ospgd_sublinear {V : Type*} [Fintype V] [DecidableEq V]
    {Sset : Set (Finset V)} {f : (T : ℕ) → Fin T → Finset V → ℝ}
    {Sstar : (T : ℕ) → Fin T → Finset V} {x₀ : EuclideanSpace ℝ V} {M δ α : ℝ}
    {round : (T : ℕ) → Fin T → EuclideanSpace ℝ V → Finset V}
    (h0 : ∀ (T : ℕ) (t : Fin T), f T t ∅ = 0)
    (hf : ∀ (T : ℕ) (t : Fin T), TauCeti.IsSubmodular (f T t))
    (hM : ∀ (T : ℕ) (t : Fin T) (S : Finset V), |f T t S| ≤ M)
    (hSstar : ∀ (T : ℕ) (t : Fin T), Sstar T t ∈ Sset)
    (hx₀ : x₀ ∈ feasibleHull Sset) (hδ : 0 < δ) (hα : 0 ≤ α)
    (hround : ∀ (T : ℕ) (t : Fin T), IsAlphaRounding Sset α (f T t) (round T t))
    (hV : Filter.Tendsto (fun T : ℕ ↦ pathVariation T (Sstar T) / Real.sqrt (T : ℝ))
      Filter.atTop (nhds 0)) :
    IsSublinear (fun T : ℕ ↦
      max (dynamicAlphaRegret T α (f T)
        (fun t ↦ round T t
          (ospgdIterates Sset ⟨x₀, hx₀⟩ T (f T) (δ / Real.sqrt (T : ℝ)) x₀ t.1))
        (Sstar T)) 0) := by
  let a : ℝ := α * (Real.sqrt (Fintype.card V : ℝ) / δ)
  let b : ℝ := α * ((5 * (Fintype.card V : ℝ)) / (2 * δ) + 8 * M ^ 2 * δ)
  refine isSublinear_of_le_sqrt_mul a b (fun T _ ↦ le_max_right _ 0) (fun T _ ↦ ?_) hV
  have hreg := ospgd_dynamicAlphaRegret_le (h0 T) (hf T) (hM T) (hSstar T) hx₀ hδ hα (hround T)
  have hring :
      α * ((Real.sqrt (Fintype.card V : ℝ) / δ) * pathVariation T (Sstar T) +
          (5 * (Fintype.card V : ℝ)) / (2 * δ) + 8 * M ^ 2 * δ) * Real.sqrt (T : ℝ) =
        (a * pathVariation T (Sstar T) + b) * Real.sqrt (T : ℝ) := by
    dsimp only [a, b]
    ring
  rw [hring] at hreg
  have ha0 : 0 ≤ a := mul_nonneg hα (div_nonneg (Real.sqrt_nonneg _) hδ.le)
  have hb0 : 0 ≤ b := mul_nonneg hα (by positivity)
  have hrhs0 : 0 ≤ (a * pathVariation T (Sstar T) + b) * Real.sqrt (T : ℝ) :=
    mul_nonneg (add_nonneg (mul_nonneg ha0 (pathVariation_nonneg T (Sstar T))) hb0)
      (Real.sqrt_nonneg _)
  exact max_le hreg hrhs0

end DeterministicRegret

/-! ### Expected and high-probability dynamic regret for randomized rounding -/

section RandomizedRegret

private lemma dynamicRegret_eq_lovasz_sum_of_unbiased {V : Type*} [Fintype V] [DecidableEq V]
    {Sset : Set (Finset V)} {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    {f : Fin T → Finset V → ℝ} {Sstar : Fin T → Finset V}
    {x₀ : EuclideanSpace ℝ V} {δ : ℝ}
    {round : Fin T → EuclideanSpace ℝ V → Ω → Finset V}
    (h0 : ∀ t : Fin T, f t ∅ = 0)
    (hx₀ : x₀ ∈ feasibleHull Sset)
    (hunbiased : ∀ (t : Fin T), ∀ x ∈ feasibleHull Sset,
      (∫ ω, f t (round t x ω) ∂μ) = lovaszExtension (f t) x) :
    (∑ t : Fin T,
        ∫ ω, f t (round t
          (ospgdIterates Sset ⟨x₀, hx₀⟩ T f (δ / Real.sqrt (T : ℝ)) x₀ t.1) ω) ∂μ) -
      (∑ t : Fin T, f t (Sstar t)) =
      ∑ t : Fin T,
        (lovaszExtension (f t)
            (ospgdIterates Sset ⟨x₀, hx₀⟩ T f (δ / Real.sqrt (T : ℝ)) x₀ t.1) -
          lovaszExtension (f t) (indicatorVec (Sstar t))) := by
  let x := ospgdIterates Sset ⟨x₀, hx₀⟩ T f (δ / Real.sqrt (T : ℝ)) x₀
  have hx_mem : ∀ t : Fin T, x t.1 ∈ feasibleHull Sset := fun t ↦
    ospgdIterates_mem Sset ⟨x₀, hx₀⟩ T f (δ / Real.sqrt (T : ℝ)) hx₀ t.1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [hunbiased t (x t.1) (hx_mem t), lovaszExtension_indicatorVec_of_map_empty (h0 t) (Sstar t)]

/-- **Expected dynamic regret bound for `OSPGD` with unbiased randomized rounding**: on a
probability space `(Ω, μ)`, whenever `round t x` is measurable and unbiased
(`∫ ω, f t (round t x ω) ∂μ = lovaszExtension (f t) x` for all `x ∈ feasibleHull Sset`), the
expected dynamic `1`-regret of `OSPGD` with step size `η = δ / √T` satisfies
`∫ ω, dynamicRegret T f (fun t ↦ round t (x t) ω) Sstar ∂μ ≤
  ((√n / δ) * pathVariation T Sstar + (5 * n) / (2 * δ) + 8 * M ^ 2 * δ) * √T`. -/
theorem ospgd_expected_dynamicRegret_le {V : Type*} [Fintype V] [DecidableEq V]
    {Sset : Set (Finset V)} {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {f : Fin T → Finset V → ℝ} {Sstar : Fin T → Finset V}
    {x₀ : EuclideanSpace ℝ V} {M δ : ℝ}
    {round : Fin T → EuclideanSpace ℝ V → Ω → Finset V}
    (h0 : ∀ t : Fin T, f t ∅ = 0)
    (hf : ∀ t : Fin T, TauCeti.IsSubmodular (f t))
    (hM : ∀ (t : Fin T) (S : Finset V), |f t S| ≤ M)
    (hSstar : ∀ t : Fin T, Sstar t ∈ Sset)
    (hx₀ : x₀ ∈ feasibleHull Sset) (hδ : 0 < δ)
    (hmeas_round : ∀ (t : Fin T) (x : EuclideanSpace ℝ V), Measurable (fun ω ↦ f t (round t x ω)))
    (hunbiased : ∀ (t : Fin T), ∀ x ∈ feasibleHull Sset,
      (∫ ω, f t (round t x ω) ∂μ) = lovaszExtension (f t) x) :
    (∫ ω,
        dynamicRegret T f
          (fun t ↦ round t
            (ospgdIterates Sset ⟨x₀, hx₀⟩ T f (δ / Real.sqrt (T : ℝ)) x₀ t.1) ω)
          Sstar ∂μ) ≤
      ((Real.sqrt (Fintype.card V : ℝ) / δ) * pathVariation T Sstar +
        (5 * (Fintype.card V : ℝ)) / (2 * δ) + 8 * M ^ 2 * δ) * Real.sqrt (T : ℝ) := by
  let x := ospgdIterates Sset ⟨x₀, hx₀⟩ T f (δ / Real.sqrt (T : ℝ)) x₀
  have hint_round :
      ∀ t : Fin T, MeasureTheory.Integrable (fun ω ↦ f t (round t (x t.1) ω)) μ :=
    fun t ↦ MeasureTheory.Integrable.of_bound (hmeas_round t (x t.1)).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using hM t (round t (x t.1) ω))
  have hint_term :
      ∀ t ∈ (Finset.univ : Finset (Fin T)),
        MeasureTheory.Integrable (fun ω ↦ f t (round t (x t.1) ω) - f t (Sstar t)) μ :=
    fun t _ ↦ (hint_round t).sub (MeasureTheory.integrable_const _)
  have hexp_eq :
      (∫ ω, dynamicRegret T f (fun t ↦ round t (x t.1) ω) Sstar ∂μ) =
        ∑ t : Fin T,
          (lovaszExtension (f t) (x t.1) - lovaszExtension (f t) (indicatorVec (Sstar t))) := by
    simp_rw [dynamicRegret_eq_sum]
    rw [MeasureTheory.integral_finsetSum Finset.univ hint_term]
    have hsplit :
        (∑ t : Fin T, ∫ ω, (f t (round t (x t.1) ω) - f t (Sstar t)) ∂μ) =
          (∑ t : Fin T, ∫ ω, f t (round t (x t.1) ω) ∂μ) - ∑ t : Fin T, f t (Sstar t) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [MeasureTheory.integral_sub (hint_round t) (MeasureTheory.integrable_const _),
        MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    rw [hsplit]
    exact dynamicRegret_eq_lovasz_sum_of_unbiased μ h0 hx₀ hunbiased
  rw [hexp_eq]
  exact ospgd_lovaszExtension_regret_le hf hM hSstar hx₀ hδ

private lemma measure_sum_sub_integral_ge_le_of_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {X : ι → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    {M : ℝ} (hM : 0 < M) (h_bound : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-M) M)
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | u ≤ ∑ i : ι, (X i ω - ∫ x, X i x ∂μ)} ≤
      Real.exp (-u ^ 2 / (2 * (Fintype.card ι : ℝ) * M ^ 2)) := by
  let Y : ι → Ω → ℝ := fun i ω ↦ X i ω - ∫ x, X i x ∂μ
  have h_indep_Y : ProbabilityTheory.iIndepFun Y μ :=
    h_indep.comp (fun i r ↦ r - ∫ x, X i x ∂μ) fun i ↦ measurable_id.sub_const _
  let mNN : NNReal := ⟨M, hM.le⟩
  let c : NNReal := mNN ^ 2
  have h_subG :
      ∀ i ∈ (Finset.univ : Finset ι), ProbabilityTheory.HasSubgaussianMGF (Y i) c μ := by
    intro i _
    have hsg :=
      ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (h_meas i).aemeasurable (h_bound i)
    have hc : (‖M - -M‖₊ / 2) ^ 2 = c := by
      ext
      dsimp only [c]
      push_cast
      rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
      change ((M - -M) / 2) ^ 2 = M ^ 2
      ring
    exact hc ▸ hsg
  have htail :=
    ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun h_indep_Y h_subG hu
  have hden :
      (2 * ↑(∑ _i : ι, c) : ℝ) = 2 * (Fintype.card ι : ℝ) * M ^ 2 := by
    dsimp only [c]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    change 2 * ((Fintype.card ι : ℝ) * M ^ 2) = 2 * (Fintype.card ι : ℝ) * M ^ 2
    ring
  rwa [hden] at htail

private lemma measure_sum_le_sum_integral_add_hoeffding {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {X : ι → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun X μ)
    (h_meas : ∀ i, AEMeasurable (X i) μ)
    {M : ℝ} (hM : 0 ≤ M) (h_bound : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-M) M)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 - ε ≤
      μ.real {ω | ∑ i : ι, X i ω ≤
        (∑ i : ι, ∫ x, X i x ∂μ) +
          M * Real.sqrt (2 * (Fintype.card ι : ℝ) * Real.log (1 / ε))} := by
  let u : ℝ := M * Real.sqrt (2 * (Fintype.card ι : ℝ) * Real.log (1 / ε))
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
  have hu : 0 ≤ u := mul_nonneg hM (Real.sqrt_nonneg _)
  let X' : ι → Ω → ℝ := fun i ↦ (h_meas i).mk (X i)
  have h_ae : ∀ i, X i =ᵐ[μ] X' i := fun i ↦ (h_meas i).ae_eq_mk
  have h_int_eq : ∑ i : ι, ∫ x, X i x ∂μ = ∑ i : ι, ∫ x, X' i x ∂μ :=
    Finset.sum_congr rfl fun i _ ↦ MeasureTheory.integral_congr_ae (h_ae i)
  have h_sum_ae : ∀ᵐ ω ∂μ, ∑ i : ι, X i ω = ∑ i : ι, X' i ω :=
    (MeasureTheory.ae_all_iff.mpr h_ae).mono fun ω hω ↦ Finset.sum_congr rfl fun i _ ↦ hω i
  have h_set_eq :
      {ω | ∑ i : ι, X i ω ≤ (∑ i : ι, ∫ x, X i x ∂μ) + u} =ᵐ[μ]
        {ω | ∑ i : ι, X' i ω ≤ (∑ i : ι, ∫ x, X' i x ∂μ) + u} := by
    filter_upwards [h_sum_ae] with ω hω
    simp [hω, h_int_eq]
  rw [MeasureTheory.measureReal_congr h_set_eq]
  have h_meas' : ∀ i, Measurable (X' i) := fun i ↦ (h_meas i).measurable_mk
  have h_indep' : ProbabilityTheory.iIndepFun X' μ := h_indep.congr h_ae
  have h_bound' : ∀ i, ∀ᵐ ω ∂μ, X' i ω ∈ Set.Icc (-M) M := by
    intro i
    filter_upwards [h_bound i, h_ae i] with ω hω hω'
    exact hω' ▸ hω
  by_cases hM0 : M = 0
  · subst hM0
    have hzero : ∀ i, ∀ᵐ ω ∂μ, X' i ω = 0 := by
      intro i
      filter_upwards [h_bound' i] with ω hω
      have h1 : (-0 : ℝ) ≤ X' i ω := hω.1
      have h2 : X' i ω ≤ 0 := hω.2
      linarith
    have hint0 : ∀ i, ∫ x, X' i x ∂μ = 0 :=
      fun i ↦ MeasureTheory.integral_eq_zero_of_ae (hzero i)
    have hfull :
        {ω | ∑ i : ι, X' i ω ≤ (∑ i : ι, ∫ x, X' i x ∂μ) + u} =ᵐ[μ] (Set.univ : Set Ω) := by
      have hsum0 : ∀ᵐ ω ∂μ, ∑ i : ι, X' i ω = 0 :=
        (MeasureTheory.ae_all_iff.mpr hzero).mono fun ω hω ↦ by simp [hω]
      filter_upwards [hsum0] with ω hω
      simp [u, hω, hint0]
    rw [MeasureTheory.measureReal_congr hfull, MeasureTheory.measureReal_def,
      MeasureTheory.measure_univ]
    norm_num
    exact hε0.le
  · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    by_cases hT0 : Fintype.card ι = 0
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hT0
      have hfull :
          {ω | ∑ i : ι, X' i ω ≤ (∑ i : ι, ∫ x, X' i x ∂μ) + u} = (Set.univ : Set Ω) := by
        ext ω
        simp [u]
      rw [hfull, MeasureTheory.measureReal_def, MeasureTheory.measure_univ]
      norm_num
      exact hε0.le
    · have hTpos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)
      have htail := measure_sum_sub_integral_ge_le_of_mem_Icc μ h_indep' h_meas' hMpos h_bound' hu
      have hexp_eq :
          Real.exp (-u ^ 2 / (2 * (Fintype.card ι : ℝ) * M ^ 2)) = ε := by
        have hsq : u ^ 2 = M ^ 2 * (2 * (Fintype.card ι : ℝ) * Real.log (1 / ε)) := by
          dsimp only [u]
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) hlog)]
        have hne : (2 * (Fintype.card ι : ℝ) * M ^ 2 : ℝ) ≠ 0 := by positivity
        have hdiv :
            -u ^ 2 / (2 * (Fintype.card ι : ℝ) * M ^ 2) = Real.log ε := by
          rw [hsq]
          have hcalc :
              -(M ^ 2 * (2 * (Fintype.card ι : ℝ) * Real.log (1 / ε))) /
                  (2 * (Fintype.card ι : ℝ) * M ^ 2) =
                -Real.log (1 / ε) := by
            field_simp [hne]
          rw [hcalc, one_div, Real.log_inv, neg_neg]
        rw [hdiv, Real.exp_log hε0]
      rw [hexp_eq] at htail
      let S_bad : Set Ω := {ω | u ≤ ∑ i : ι, (X' i ω - ∫ x, X' i x ∂μ)}
      let S_good : Set Ω := {ω | ∑ i : ι, X' i ω ≤ (∑ i : ι, ∫ x, X' i x ∂μ) + u}
      have hmeas_bad : MeasurableSet S_bad := by
        refine measurableSet_le measurable_const ?_
        exact Finset.measurable_sum Finset.univ fun i _ ↦ (h_meas' i).sub_const _
      have hsub_compl : S_badᶜ ⊆ S_good := by
        intro ω hω
        simp only [S_bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
        simp only [S_good, Set.mem_ofPred_eq]
        have hsum_sub :
            (∑ i : ι, X' i ω) - (∑ i : ι, ∫ x, X' i x ∂μ) =
              ∑ i : ι, (X' i ω - ∫ x, X' i x ∂μ) :=
          (Finset.sum_sub_distrib _ _).symm
        linarith
      have hmono := MeasureTheory.measureReal_mono hsub_compl
        (MeasureTheory.measure_ne_top μ S_good)
      rw [MeasureTheory.measureReal_compl hmeas_bad, MeasureTheory.measureReal_def,
        MeasureTheory.measure_univ] at hmono
      norm_num at hmono
      linarith

/-- **High-probability dynamic regret bound for `OSPGD` with unbiased independent randomized
rounding**: when the randomized rounding outcomes across rounds `t : Fin T` are independent,
for every `0 < ε ≤ 1`, with probability at least `1 - ε`,
`dynamicRegret T f (fun t ↦ round t (x t) ω) Sstar ≤
  ((√n / δ) * pathVariation T Sstar + (5 * n) / (2 * δ) + 8 * M ^ 2 * δ) * √T +
    M * √(2 * T * log (1 / ε))`. -/
theorem ospgd_highProb_dynamicRegret_le {V : Type*} [Fintype V] [DecidableEq V]
    {Sset : Set (Finset V)} {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {f : Fin T → Finset V → ℝ} {Sstar : Fin T → Finset V}
    {x₀ : EuclideanSpace ℝ V} {M δ ε : ℝ}
    {round : Fin T → EuclideanSpace ℝ V → Ω → Finset V}
    (h0 : ∀ t : Fin T, f t ∅ = 0)
    (hf : ∀ t : Fin T, TauCeti.IsSubmodular (f t))
    (hM : ∀ (t : Fin T) (S : Finset V), |f t S| ≤ M)
    (hSstar : ∀ t : Fin T, Sstar t ∈ Sset)
    (hx₀ : x₀ ∈ feasibleHull Sset) (hδ : 0 < δ)
    (hmeas_round : ∀ (t : Fin T) (x : EuclideanSpace ℝ V), Measurable (fun ω ↦ f t (round t x ω)))
    (hunbiased : ∀ (t : Fin T), ∀ x ∈ feasibleHull Sset,
      (∫ ω, f t (round t x ω) ∂μ) = lovaszExtension (f t) x)
    (hindep : ProbabilityTheory.iIndepFun
      (fun (t : Fin T) (ω : Ω) ↦
        f t (round t (ospgdIterates Sset ⟨x₀, hx₀⟩ T f (δ / Real.sqrt (T : ℝ)) x₀ t.1) ω))
      μ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 - ε ≤
      μ.real
        {ω : Ω |
          dynamicRegret T f
            (fun t ↦ round t
              (ospgdIterates Sset ⟨x₀, hx₀⟩ T f (δ / Real.sqrt (T : ℝ)) x₀ t.1) ω)
            Sstar ≤
            ((Real.sqrt (Fintype.card V : ℝ) / δ) * pathVariation T Sstar +
              (5 * (Fintype.card V : ℝ)) / (2 * δ) + 8 * M ^ 2 * δ) * Real.sqrt (T : ℝ) +
              M * Real.sqrt (2 * (T : ℝ) * Real.log (1 / ε))} := by
  cases T with
  | zero =>
    have huniv :
        (Set.univ : Set Ω) ⊆
          {ω : Ω |
            dynamicRegret 0 f
                (fun t ↦ round t
                  (ospgdIterates Sset ⟨x₀, hx₀⟩ 0 f (δ / Real.sqrt (0 : ℝ)) x₀ t.1) ω)
                Sstar ≤
              ((Real.sqrt (Fintype.card V : ℝ) / δ) * pathVariation 0 Sstar +
                (5 * (Fintype.card V : ℝ)) / (2 * δ) + 8 * M ^ 2 * δ) * Real.sqrt (0 : ℝ) +
                M * Real.sqrt (2 * (0 : ℝ) * Real.log (1 / ε))} := by
      intro ω _
      dsimp only [Set.mem_ofPred_eq]
      rw [dynamicRegret_def, dynamicAlphaRegret_zero]
      simp
    have hmono := MeasureTheory.measureReal_mono huniv (MeasureTheory.measure_ne_top μ _)
    rw [MeasureTheory.probReal_univ] at hmono
    linarith
  | succ m =>
    let T : ℕ := m + 1
    let x := ospgdIterates Sset ⟨x₀, hx₀⟩ T f (δ / Real.sqrt (T : ℝ)) x₀
    let X : Fin T → Ω → ℝ := fun t ω ↦ f t (round t (x t.1) ω)
    have hM0 : 0 ≤ M := (abs_nonneg (f 0 ∅)).trans (hM 0 ∅)
    have hmeas_X : ∀ t : Fin T, AEMeasurable (X t) μ :=
      fun t ↦ (hmeas_round t (x t.1)).aemeasurable
    have hbound_X : ∀ t : Fin T, ∀ᵐ ω ∂μ, X t ω ∈ Set.Icc (-M) M :=
      fun t ↦ Filter.Eventually.of_forall fun ω ↦ abs_le.mp (hM t (round t (x t.1) ω))
    have hhoeff := measure_sum_le_sum_integral_add_hoeffding
      μ hindep hmeas_X hM0 hbound_X hε0 hε1
    have hcard_fin : (Fintype.card (Fin T) : ℝ) = (T : ℝ) := by simp
    rw [hcard_fin] at hhoeff
    have hlov_le := ospgd_lovaszExtension_regret_le hf hM hSstar hx₀ hδ
    have hexp_eq :=
      dynamicRegret_eq_lovasz_sum_of_unbiased μ (Sstar := Sstar) (δ := δ) h0 hx₀ hunbiased
    have hsub :
        {ω : Ω |
          ∑ t : Fin T, X t ω ≤
            (∑ t : Fin T, ∫ ω', X t ω' ∂μ) +
              M * Real.sqrt (2 * (T : ℝ) * Real.log (1 / ε))} ⊆
        {ω : Ω |
          dynamicRegret T f (fun t ↦ round t (x t.1) ω) Sstar ≤
            ((Real.sqrt (Fintype.card V : ℝ) / δ) * pathVariation T Sstar +
              (5 * (Fintype.card V : ℝ)) / (2 * δ) + 8 * M ^ 2 * δ) * Real.sqrt (T : ℝ) +
              M * Real.sqrt (2 * (T : ℝ) * Real.log (1 / ε))} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [dynamicRegret_eq_sum, Finset.sum_sub_distrib]
      change (∑ t : Fin T, X t ω) - ∑ t : Fin T, f t (Sstar t) ≤ _
      linarith
    exact hhoeff.trans (MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top μ _))

end RandomizedRegret

/-! ### Unconditional specialization to unconstrained `Uniform[0, 1]` threshold rounding -/

section UnconstrainedThresholdRounding

private lemma isProbabilityMeasure_uniformIcc :
    MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp⟩

private lemma measurable_thresholdSet_pi {V : Type*} [Fintype V] {T : ℕ}
    (f : Finset V → ℝ) (x : EuclideanSpace ℝ V) (t : Fin T) :
    Measurable (fun ω : Fin T → ℝ ↦ f (thresholdSet (x : V → ℝ) (ω t))) :=
  (measurable_apply_thresholdSet f (x : V → ℝ)).comp (measurable_pi_apply t)

private lemma integral_thresholdSet_pi {V : Type*} [Fintype V] [DecidableEq V] {T : ℕ}
    {f : Finset V → ℝ} (h0 : f ∅ = 0) {x : EuclideanSpace ℝ V}
    (hx : x ∈ feasibleHull (Set.univ : Set (Finset V))) (t : Fin T) :
    (∫ ω : Fin T → ℝ, f (thresholdSet (x : V → ℝ) (ω t))
      ∂(MeasureTheory.Measure.pi fun _ : Fin T ↦
          MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) =
      lovaszExtension f x := by
  have : MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_uniformIcc
  have hcomp := MeasureTheory.integral_comp_eval
    (μ := fun _ : Fin T ↦ MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
    (i := t) (measurable_apply_thresholdSet f (x : V → ℝ)).aestronglyMeasurable
  rw [hcomp]
  exact integral_uniformIcc_thresholdSet_eq_lovaszExtension h0
    (fun e ↦ (mem_Icc_of_mem_feasibleHull hx e).1)
    (fun e ↦ (mem_Icc_of_mem_feasibleHull hx e).2)

/-- **Expected dynamic regret of `OSPGD` under unconstrained `Uniform[0, 1]` threshold
rounding**: for `Sset = Set.univ` and independent `Uniform[0, 1]` thresholds
`ω : Fin T → ℝ` under `Measure.pi (fun _ : Fin T ↦ volume.restrict (Set.Icc 0 1))`, the
expected dynamic `1`-regret of `OSPGD` with `round t x ω = thresholdSet (x : V → ℝ) (ω t)`
satisfies
`∫ ω, dynamicRegret T f (fun t ↦ thresholdSet (x t : V → ℝ) (ω t)) Sstar ∂μ ≤
  ((√n / δ) * pathVariation T Sstar + (5 * n) / (2 * δ) + 8 * M ^ 2 * δ) * √T`. -/
theorem ospgd_threshold_expected_dynamicRegret_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : ℕ} {f : Fin T → Finset V → ℝ} {Sstar : Fin T → Finset V}
    {x₀ : EuclideanSpace ℝ V} {M δ : ℝ}
    (h0 : ∀ t : Fin T, f t ∅ = 0)
    (hf : ∀ t : Fin T, TauCeti.IsSubmodular (f t))
    (hM : ∀ (t : Fin T) (S : Finset V), |f t S| ≤ M)
    (hx₀ : x₀ ∈ feasibleHull (Set.univ : Set (Finset V)))
    (hδ : 0 < δ) :
    (∫ ω : Fin T → ℝ,
        dynamicRegret T f
          (fun t ↦ thresholdSet
            (ospgdIterates (Set.univ : Set (Finset V)) ⟨x₀, hx₀⟩ T f
              (δ / Real.sqrt (T : ℝ)) x₀ t.1 : V → ℝ)
            (ω t))
          Sstar
      ∂(MeasureTheory.Measure.pi fun _ : Fin T ↦
          MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) ≤
      ((Real.sqrt (Fintype.card V : ℝ) / δ) * pathVariation T Sstar +
        (5 * (Fintype.card V : ℝ)) / (2 * δ) + 8 * M ^ 2 * δ) * Real.sqrt (T : ℝ) := by
  have : MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_uniformIcc
  let μ : MeasureTheory.Measure (Fin T → ℝ) :=
    MeasureTheory.Measure.pi fun _ : Fin T ↦ MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  exact ospgd_expected_dynamicRegret_le (Sset := (Set.univ : Set (Finset V))) (μ := μ)
    (round := fun t x ω ↦ thresholdSet (x : V → ℝ) (ω t)) h0 hf hM
    (fun _ ↦ Set.mem_univ _) hx₀ hδ
    (fun t x ↦ measurable_thresholdSet_pi (f t) x t)
    (fun t x hx ↦ integral_thresholdSet_pi (h0 t) hx t)

/-- **High-probability dynamic regret of `OSPGD` under unconstrained `Uniform[0, 1]` threshold
rounding**: for `Sset = Set.univ`, independent `Uniform[0, 1]` thresholds `ω : Fin T → ℝ` under
`Measure.pi (fun _ : Fin T ↦ volume.restrict (Set.Icc 0 1))`, and any `0 < ε ≤ 1`, with
probability at least `1 - ε`,
`dynamicRegret T f (fun t ↦ thresholdSet (x t : V → ℝ) (ω t)) Sstar ≤
  ((√n / δ) * pathVariation T Sstar + (5 * n) / (2 * δ) + 8 * M ^ 2 * δ) * √T +
    M * √(2 * T * log (1 / ε))`. -/
theorem ospgd_threshold_highProb_dynamicRegret_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : ℕ} {f : Fin T → Finset V → ℝ} {Sstar : Fin T → Finset V}
    {x₀ : EuclideanSpace ℝ V} {M δ ε : ℝ}
    (h0 : ∀ t : Fin T, f t ∅ = 0)
    (hf : ∀ t : Fin T, TauCeti.IsSubmodular (f t))
    (hM : ∀ (t : Fin T) (S : Finset V), |f t S| ≤ M)
    (hx₀ : x₀ ∈ feasibleHull (Set.univ : Set (Finset V)))
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 - ε ≤
      (MeasureTheory.Measure.pi fun _ : Fin T ↦
          MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).real
        {ω : Fin T → ℝ |
          dynamicRegret T f
            (fun t ↦ thresholdSet
              (ospgdIterates (Set.univ : Set (Finset V)) ⟨x₀, hx₀⟩ T f
                (δ / Real.sqrt (T : ℝ)) x₀ t.1 : V → ℝ)
              (ω t))
            Sstar ≤
            ((Real.sqrt (Fintype.card V : ℝ) / δ) * pathVariation T Sstar +
              (5 * (Fintype.card V : ℝ)) / (2 * δ) + 8 * M ^ 2 * δ) * Real.sqrt (T : ℝ) +
              M * Real.sqrt (2 * (T : ℝ) * Real.log (1 / ε))} := by
  have : MeasureTheory.IsProbabilityMeasure
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_uniformIcc
  let μ : MeasureTheory.Measure (Fin T → ℝ) :=
    MeasureTheory.Measure.pi fun _ : Fin T ↦ MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have hindep_coord :
      ProbabilityTheory.iIndepFun (fun (t : Fin T) (ω : Fin T → ℝ) ↦ ω t) μ :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ : Fin T ↦ (id : ℝ → ℝ))
      fun _ ↦ aemeasurable_id
  have hindep :
      ProbabilityTheory.iIndepFun
        (fun (t : Fin T) (ω : Fin T → ℝ) ↦
          f t (thresholdSet
            (ospgdIterates (Set.univ : Set (Finset V)) ⟨x₀, hx₀⟩ T f
              (δ / Real.sqrt (T : ℝ)) x₀ t.1 : V → ℝ)
            (ω t)))
        μ :=
    hindep_coord.comp
      (fun t p ↦ f t (thresholdSet
        (ospgdIterates (Set.univ : Set (Finset V)) ⟨x₀, hx₀⟩ T f
          (δ / Real.sqrt (T : ℝ)) x₀ t.1 : V → ℝ)
        p))
      fun t ↦ measurable_apply_thresholdSet (f t)
        (ospgdIterates (Set.univ : Set (Finset V)) ⟨x₀, hx₀⟩ T f
          (δ / Real.sqrt (T : ℝ)) x₀ t.1 : V → ℝ)
  exact ospgd_highProb_dynamicRegret_le (Sset := (Set.univ : Set (Finset V))) (μ := μ)
    (round := fun t y ω ↦ thresholdSet (y : V → ℝ) (ω t)) h0 hf hM
    (fun _ ↦ Set.mem_univ _) hx₀ hδ
    (fun t y ↦ measurable_thresholdSet_pi (f t) y t)
    (fun t y hy ↦ integral_thresholdSet_pi (h0 t) hy t)
    hindep hε0 hε1

end UnconstrainedThresholdRounding

/-! ### Non-vacuity witness on `Fin 2` -/

section Witness

/-- Concrete `Fin 2` witness verifying that all hypotheses of `ospgd_dynamicAlphaRegret_le`,
`ospgd_threshold_expected_dynamicRegret_le`, and `ospgd_threshold_highProb_dynamicRegret_le`
are jointly inhabited by a nontrivial submodular objective on `Fin 2`. -/
theorem exists_ospgd_witness_fin_two :
    ∃ (f : Fin 2 → Finset (Fin 2) → ℝ) (Sstar : Fin 2 → Finset (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      (∀ t : Fin 2, f t ∅ = 0) ∧
      (∀ t : Fin 2, TauCeti.IsSubmodular (f t)) ∧
      (∀ (t : Fin 2) (S : Finset (Fin 2)), |f t S| ≤ 1) ∧
      (∀ t : Fin 2, Sstar t ∈ (Set.univ : Set (Finset (Fin 2)))) ∧
      x₀ ∈ feasibleHull (Set.univ : Set (Finset (Fin 2))) ∧
      (∀ t : Fin 2, IsAlphaRounding (Set.univ : Set (Finset (Fin 2))) 1 (f t) fun _ ↦ ∅) := by
  let f : Fin 2 → Finset (Fin 2) → ℝ := fun _ S ↦ if S.Nonempty then 1 else 0
  have h0 : ∀ t : Fin 2, f t ∅ = 0 := fun _ ↦ by simp [f]
  have hf : ∀ t : Fin 2, TauCeti.IsSubmodular (f t) := by
    intro _
    rw [isSubmodular_iff_marginalReturn_antitone]
    intro S T hST _ _
    by_cases hS : S.Nonempty
    · have hT : T.Nonempty := hS.mono hST
      simp [f, marginalReturn_def, hS, hT, Finset.insert_nonempty]
    · by_cases hT : T.Nonempty <;>
        simp [f, marginalReturn_def, hS, hT, Finset.insert_nonempty]
  have hM : ∀ (t : Fin 2) (S : Finset (Fin 2)), |f t S| ≤ 1 := fun _ S ↦ by
    by_cases hS : S.Nonempty <;> simp [f, hS]
  have hx₀ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleHull (Set.univ : Set (Finset (Fin 2))) :=
    zero_mem_feasibleHull_univ
  refine ⟨f, fun _ ↦ ∅, 0, h0, hf, hM, fun _ ↦ Set.mem_univ _, hx₀,
    fun t x hx ↦ ⟨Set.mem_univ _, ?_⟩⟩
  rw [h0 t, one_mul]
  classical
  obtain ⟨σ, hxσ⟩ := exists_equiv_antitone (x : Fin 2 → ℝ)
  rw [lovaszExtension_eq_sum_greedyVec (f t) hxσ]
  refine Finset.sum_nonneg fun e _ ↦ mul_nonneg (mem_Icc_of_mem_feasibleHull hx e).1 ?_
  obtain ⟨i, rfl⟩ := σ.surjective e
  rw [greedyVec_sigma]
  have hsub : chainPrefix σ i.castSucc ⊆ chainPrefix σ i.succ :=
    chainPrefix_mono σ (Fin.castSucc_le_succ i)
  by_cases hne : (chainPrefix σ i.castSucc).Nonempty
  · simp only [f, ite_eq_left hne, ite_eq_left (hne.mono hsub), sub_self, le_refl]
  · by_cases hne' : (chainPrefix σ i.succ).Nonempty
    · simp only [f, ite_eq_right hne, ite_eq_left hne', sub_zero, zero_le_one]
    · simp only [f, ite_eq_right hne, ite_eq_right hne', sub_self, le_refl]

end Witness

end Papers.arxiv_2306_10835

end
