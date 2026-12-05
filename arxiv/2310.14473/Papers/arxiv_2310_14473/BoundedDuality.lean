module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongseok Lim,
   "Optimal exercise decision of American options under model uncertainty",
   arXiv:2310.14473 (v2), https://arxiv.org/abs/2310.14473. Original paper copyright (c) 2023
   the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2310_14473.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Cost-Shift Invariance and Approximate Martingale Plans for Bounded Payoffs

Cost-shift invariance of the vectorial relaxed primal and dual problems under continuous `L¹`
marginal potentials and Hahn–Banach / Riesz–Markov–Kakutani construction of asymptotically
martingale sub-probability tuples for bounded nonnegative continuous payoffs
(Section 2, Proposition 2.1, `\label{duality2}` of Tongseok Lim, *Optimal exercise decision of
American options under model uncertainty*, `arXiv:2310.14473v2`).

## Main declarations

* `Papers.arxiv_2310_14473.addMarginalsCost`: marginal-potential cost shift
  `c̃ l (x, y) = c l (x, y) + v x + w y`.
* `Papers.arxiv_2310_14473.relaxedPrimalValue_add_marginals`,
  `Papers.arxiv_2310_14473.relaxedDualValue_add_marginals`,
  `Papers.arxiv_2310_14473.exists_isRelaxedPrimalOptimizer_iff_add_marginals`,
  `Papers.arxiv_2310_14473.relaxedPrimalValue_eq_relaxedDualValue_iff_add_marginals`:
  invariance of relaxed primal/dual values, primal optimizer existence, and duality gap under
  adding integrable continuous marginal potentials `v x + w y`.
* `Papers.arxiv_2310_14473.exists_approx_martingale_plan_of_bounded`: existence of finite
  measure tuples `(γn n l)` with sub-marginal bounds, approximate payoff `α + n - εn`, and
  `O((n + 1)⁻²)` martingale defect for bounded nonnegative continuous costs.

## Source correspondence

* Section 2 (`arXiv:2310.14473v2`, Proposition 2.1 `\label{duality2}`):
  `Papers.arxiv_2310_14473.addMarginalsCost`,
  `Papers.arxiv_2310_14473.relaxedPrimalValue_add_marginals`,
  `Papers.arxiv_2310_14473.relaxedDualValue_add_marginals`,
  `Papers.arxiv_2310_14473.exists_isRelaxedPrimalOptimizer_iff_add_marginals`,
  `Papers.arxiv_2310_14473.relaxedPrimalValue_eq_relaxedDualValue_iff_add_marginals`,
  `Papers.arxiv_2310_14473.exists_approx_martingale_plan_of_bounded`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported

namespace Papers.arxiv_2310_14473

/-! ### Cost-shift invariance under continuous `L¹` marginal potentials -/

/-- Marginal-potential shift `c̃ l (x, y) = c l (x, y) + v x + w y`. -/
def addMarginalsCost {L : ℕ} (c : Fin L → ℝ × ℝ → ℝ) (v w : ℝ → ℝ) :
    Fin L → ℝ × ℝ → ℝ :=
  fun l p ↦ c l p + v p.1 + w p.2
lemma addMarginalsCost_def {L : ℕ} (c : Fin L → ℝ × ℝ → ℝ) (v w : ℝ → ℝ) :
    addMarginalsCost c v w = fun l p ↦ c l p + v p.1 + w p.2 := by rfl
@[simp, grind =]
lemma addMarginalsCost_apply {L : ℕ} (c : Fin L → ℝ × ℝ → ℝ) (v w : ℝ → ℝ)
    (l : Fin L) (p : ℝ × ℝ) : addMarginalsCost c v w l p = c l p + v p.1 + w p.2 := by rfl

private lemma exists_dom_addMarginalsCost {L : ℕ} {c : Fin L → ℝ × ℝ → ℝ}
    {v w : ℝ → ℝ} {μ ν : Measure ℝ} (hv_c : Continuous v) (hw_c : Continuous w)
    (hv_i : Integrable v μ) (hw_i : Integrable w ν)
    (hdom : ∃ v₀ w₀ : ℝ → ℝ, Continuous v₀ ∧ Continuous w₀ ∧ Integrable v₀ μ ∧ Integrable w₀ ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v₀ x + w₀ y) :
    ∃ v₁ w₁ : ℝ → ℝ, Continuous v₁ ∧ Continuous w₁ ∧ Integrable v₁ μ ∧ Integrable w₁ ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |addMarginalsCost c v w l (x, y)| ≤ v₁ x + w₁ y := by
  obtain ⟨v₀, w₀, hv₀_c, hw₀_c, hv₀_i, hw₀_i, hle⟩ := hdom
  refine ⟨fun x ↦ v₀ x + (L : ℝ) * |v x|, fun y ↦ w₀ y + (L : ℝ) * |w y|,
    hv₀_c.add (continuous_const.mul hv_c.abs), hw₀_c.add (continuous_const.mul hw_c.abs),
    hv₀_i.add (hv_i.abs.const_mul _), hw₀_i.add (hw_i.abs.const_mul _), fun x y ↦ ?_⟩
  have hp : ∀ l : Fin L, |addMarginalsCost c v w l (x, y)| ≤ |c l (x, y)| + |v x| + |w y| :=
    fun l ↦ (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
  calc ∑ l : Fin L, |addMarginalsCost c v w l (x, y)|
      ≤ ∑ l : Fin L, (|c l (x, y)| + |v x| + |w y|) := Finset.sum_le_sum fun l _ ↦ hp l
    _ = (∑ l : Fin L, |c l (x, y)|) + (L : ℝ) * |v x| + (L : ℝ) * |w y| := by
        simp [Finset.sum_add_distrib, add_assoc]
    _ ≤ (v₀ x + w₀ y) + (L : ℝ) * |v x| + (L : ℝ) * |w y| := by linarith [hle x y]
    _ = (v₀ x + (L : ℝ) * |v x|) + (w₀ y + (L : ℝ) * |w y|) := by ring

/-- Shifting `c` by continuous `L¹` marginal potentials shifts `relaxedPrimalPayoff c γ` by
`(∫ x, v x ∂μ) + (∫ y, w y ∂ν)` for every `γ ∈ \mathcal{M}_L(\mu, \nu)`. -/
theorem relaxedPrimalPayoff_add_marginals {L : ℕ} {c : Fin L → ℝ × ℝ → ℝ}
    {v w : ℝ → ℝ} {μ ν : Measure ℝ} {γ : Fin L → Measure (ℝ × ℝ)}
    (hc : ∀ l : Fin L, Continuous (c l)) (hv_c : Continuous v) (hw_c : Continuous w)
    (hv_i : Integrable v μ) (hw_i : Integrable w ν)
    (hdom : ∃ v₀ w₀ : ℝ → ℝ, Continuous v₀ ∧ Continuous w₀ ∧ Integrable v₀ μ ∧ Integrable w₀ ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v₀ x + w₀ y)
    (hγ : IsRelaxedMartingalePlan μ ν γ) :
    relaxedPrimalPayoff (addMarginalsCost c v w) γ =
      relaxedPrimalPayoff c γ + ((∫ x, v x ∂μ) + (∫ y, w y ∂ν)) := by
  have hcomp : ∀ l : Fin L,
      ∫ p, addMarginalsCost c v w l p ∂(γ l) =
        (∫ p, c l p ∂(γ l)) + (∫ x, v x ∂(γ l).fst) + (∫ y, w y ∂(γ l).snd) := fun l ↦ by
    have hcoup : TauCeti.IsCoupling (γ l) (γ l).fst (γ l).snd := ⟨rfl, rfl⟩
    have hcl := hγ.integrable_of_exists_dom hc hdom l
    have hvl : Integrable (fun p : ℝ × ℝ ↦ v p.1) (γ l) :=
      hcoup.integrable_comp_fst (hv_i.mono_measure (hγ.fst_le l))
    have hwl : Integrable (fun p : ℝ × ℝ ↦ w p.2) (γ l) :=
      hcoup.integrable_comp_snd (hw_i.mono_measure (hγ.snd_le l))
    simp only [addMarginalsCost_apply]
    rw [integral_add (f := fun p : ℝ × ℝ ↦ c l p + v p.1) (g := fun p : ℝ × ℝ ↦ w p.2)
        (hcl.add hvl) hwl,
      integral_add (f := c l) (g := fun p : ℝ × ℝ ↦ v p.1) hcl hvl,
      hcoup.integral_comp_fst hv_c.aestronglyMeasurable,
      hcoup.integral_comp_snd hw_c.aestronglyMeasurable]
  rw [relaxedPrimalPayoff_apply, relaxedPrimalPayoff_apply]
  calc ∑ l : Fin L, ∫ p, addMarginalsCost c v w l p ∂(γ l)
      = ∑ l : Fin L, ((∫ p, c l p ∂(γ l)) + (∫ x, v x ∂(γ l).fst) + (∫ y, w y ∂(γ l).snd)) :=
        Finset.sum_congr rfl fun l _ ↦ hcomp l
    _ = (∑ l : Fin L, ∫ p, c l p ∂(γ l)) +
          ((∑ l : Fin L, ∫ x, v x ∂(γ l).fst) + (∑ l : Fin L, ∫ y, w y ∂(γ l).snd)) := by
        simp only [Finset.sum_add_distrib]; ring
    _ = (∑ l : Fin L, ∫ p, c l p ∂(γ l)) + ((∫ x, v x ∂μ) + (∫ y, w y ∂ν)) := by
        rw [← integral_finsetSum_measure (fun l _ ↦ hv_i.mono_measure (hγ.fst_le l)),
          ← integral_finsetSum_measure (fun l _ ↦ hw_i.mono_measure (hγ.snd_le l)),
          hγ.fst_sum_eq, hγ.snd_sum_eq]

/-- Cost-shift invariance of `relaxedPrimalValue`:
`\overline{P}_{c + v + w} = \overline{P}_c + \mu(v) + \nu(w)`. -/
theorem relaxedPrimalValue_add_marginals {L : ℕ} [NeZero L] {c : Fin L → ℝ × ℝ → ℝ}
    {v w : ℝ → ℝ} {μ ν : Measure ℝ} (hc : ∀ l : Fin L, Continuous (c l))
    (hμν : ConvexOrder μ ν) (hv_c : Continuous v) (hw_c : Continuous w)
    (hv_i : Integrable v μ) (hw_i : Integrable w ν)
    (hdom : ∃ v₀ w₀ : ℝ → ℝ, Continuous v₀ ∧ Continuous w₀ ∧ Integrable v₀ μ ∧ Integrable w₀ ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v₀ x + w₀ y) :
    relaxedPrimalValue (addMarginalsCost c v w) μ ν =
      relaxedPrimalValue c μ ν + ((∫ x, v x ∂μ) + (∫ y, w y ∂ν)) := by
  have hshift : ∀ {γ : Fin L → Measure (ℝ × ℝ)}, IsRelaxedMartingalePlan μ ν γ →
      relaxedPrimalPayoff (addMarginalsCost c v w) γ =
        relaxedPrimalPayoff c γ + ((∫ x, v x ∂μ) + (∫ y, w y ∂ν)) :=
    fun hγ ↦ relaxedPrimalPayoff_add_marginals hc hv_c hw_c hv_i hw_i hdom hγ
  refine le_antisymm (relaxedPrimalValue_le hμν fun γ hγ ↦ ?_) ?_
  · rw [hshift hγ]
    exact add_le_add_left (le_relaxedPrimalValue hc hdom hγ) _
  · rw [← le_sub_iff_add_le]
    refine relaxedPrimalValue_le hμν fun γ hγ ↦ ?_
    rw [le_sub_iff_add_le, ← hshift hγ]
    exact le_relaxedPrimalValue (fun l ↦ (hc l).add (hv_c.comp continuous_fst)
      |>.add (hw_c.comp continuous_snd)) (exists_dom_addMarginalsCost hv_c hw_c hv_i hw_i hdom) hγ

/-- Dual feasibility equivalence under adding continuous `L¹` marginal potentials `v x + w y`. -/
theorem isRelaxedDualFeasible_add_marginals_iff {L : ℕ} {c : Fin L → ℝ × ℝ → ℝ}
    {v w : ℝ → ℝ} {μ ν : Measure ℝ} {φ ψ : ℝ → ℝ} {θ : Fin L → ℝ → ℝ}
    (hv_c : Continuous v) (hw_c : Continuous w) (hv_i : Integrable v μ) (hw_i : Integrable w ν) :
    IsRelaxedDualFeasible (addMarginalsCost c v w) μ ν φ ψ θ ↔
      IsRelaxedDualFeasible c μ ν (fun x ↦ φ x - v x) (fun y ↦ ψ y - w y) θ := by
  rw [isRelaxedDualFeasible_iff, isRelaxedDualFeasible_iff]
  refine ⟨fun ⟨hφc, hφi, hψc, hψi, hθ, hpw⟩ ↦
    ⟨hφc.sub hv_c, hφi.sub hv_i, hψc.sub hw_c, hψi.sub hw_i, hθ, fun l x y ↦ ?_⟩,
    fun ⟨hφc, hφi, hψc, hψi, hθ, hpw⟩ ↦ ⟨?_, ?_, ?_, ?_, hθ, fun l x y ↦ ?_⟩⟩
  · have h := hpw l x y; simp only [addMarginalsCost_apply] at h; linarith
  · exact (hφc.add hv_c).congr fun x ↦ sub_add_cancel _ _
  · exact (hφi.add hv_i).congr (ae_of_all _ fun x ↦ sub_add_cancel _ _)
  · exact (hψc.add hw_c).congr fun y ↦ sub_add_cancel _ _
  · exact (hψi.add hw_i).congr (ae_of_all _ fun y ↦ sub_add_cancel _ _)
  · have h := hpw l x y; simp only [addMarginalsCost_apply]; linarith

/-- Cost-shift invariance of `relaxedDualValue`:
`\overline{D}_{c + v + w} = \overline{D}_c + \mu(v) + \nu(w)`. -/
theorem relaxedDualValue_add_marginals {L : ℕ} [NeZero L] {c : Fin L → ℝ × ℝ → ℝ}
    {v w : ℝ → ℝ} {μ ν : Measure ℝ} (hc : ∀ l : Fin L, Continuous (c l))
    (hμν : ConvexOrder μ ν) (hv_c : Continuous v) (hw_c : Continuous w)
    (hv_i : Integrable v μ) (hw_i : Integrable w ν)
    (hdom : ∃ v₀ w₀ : ℝ → ℝ, Continuous v₀ ∧ Continuous w₀ ∧ Integrable v₀ μ ∧ Integrable w₀ ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v₀ x + w₀ y) :
    relaxedDualValue (addMarginalsCost c v w) μ ν =
      relaxedDualValue c μ ν + ((∫ x, v x ∂μ) + (∫ y, w y ∂ν)) := by
  have hc_add : ∀ l : Fin L, Continuous (addMarginalsCost c v w l) := fun l ↦
    ((hc l).add (hv_c.comp continuous_fst)).add (hw_c.comp continuous_snd)
  have hdom_add := exists_dom_addMarginalsCost hv_c hw_c hv_i hw_i hdom
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    conv_rhs => rw [relaxedDualValue_def]
    refine le_csInf (nonempty_relaxedDualValue_set hdom) ?_
    rintro r ⟨φ, ψ, θ, hdual, rfl⟩
    rw [sub_le_iff_le_add]
    have hdual' : IsRelaxedDualFeasible (addMarginalsCost c v w) μ ν
        (fun x ↦ φ x + v x) (fun y ↦ ψ y + w y) θ :=
      (isRelaxedDualFeasible_add_marginals_iff hv_c hw_c hv_i hw_i).mpr (by simpa using hdual)
    calc relaxedDualValue (addMarginalsCost c v w) μ ν
        ≤ (∫ x, (φ x + v x) ∂μ) + (∫ y, (ψ y + w y) ∂ν) :=
          relaxedDualValue_le hc_add hμν hdom_add hdual'
      _ = ((∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν)) + ((∫ x, v x ∂μ) + (∫ y, w y ∂ν)) := by
          rw [integral_add (isRelaxedDualFeasible_iff.mp hdual).2.1 hv_i,
            integral_add (isRelaxedDualFeasible_iff.mp hdual).2.2.2.1 hw_i]; ring
  · conv_rhs => rw [relaxedDualValue_def]
    refine le_csInf (nonempty_relaxedDualValue_set hdom_add) ?_
    rintro r ⟨φ, ψ, θ, hdual, rfl⟩
    have hdual' := (isRelaxedDualFeasible_add_marginals_iff hv_c hw_c hv_i hw_i).mp hdual
    have hint_eq : (∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν) =
        ((∫ x, (φ x - v x) ∂μ) + (∫ y, (ψ y - w y) ∂ν)) +
          ((∫ x, v x ∂μ) + (∫ y, w y ∂ν)) := by
      rw [integral_sub (isRelaxedDualFeasible_iff.mp hdual).2.1 hv_i,
        integral_sub (isRelaxedDualFeasible_iff.mp hdual).2.2.2.1 hw_i]; ring
    rw [hint_eq]
    exact add_le_add_left (relaxedDualValue_le hc hμν hdom hdual') _

/-- Relaxed primal optimizer equivalence under adding continuous `L¹` marginal potentials. -/
theorem isRelaxedPrimalOptimizer_iff_add_marginals {L : ℕ} [NeZero L]
    {c : Fin L → ℝ × ℝ → ℝ} {v w : ℝ → ℝ} {μ ν : Measure ℝ} {γ : Fin L → Measure (ℝ × ℝ)}
    (hc : ∀ l : Fin L, Continuous (c l)) (hμν : ConvexOrder μ ν)
    (hv_c : Continuous v) (hw_c : Continuous w) (hv_i : Integrable v μ) (hw_i : Integrable w ν)
    (hdom : ∃ v₀ w₀ : ℝ → ℝ, Continuous v₀ ∧ Continuous w₀ ∧ Integrable v₀ μ ∧ Integrable w₀ ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v₀ x + w₀ y) :
    IsRelaxedPrimalOptimizer (addMarginalsCost c v w) μ ν γ ↔
      IsRelaxedPrimalOptimizer c μ ν γ := by
  rw [isRelaxedPrimalOptimizer_iff, isRelaxedPrimalOptimizer_iff]
  refine ⟨fun ⟨hγ, heq⟩ ↦ ⟨hγ, ?_⟩, fun ⟨hγ, heq⟩ ↦ ⟨hγ, ?_⟩⟩
  · rw [relaxedPrimalPayoff_add_marginals hc hv_c hw_c hv_i hw_i hdom hγ,
      relaxedPrimalValue_add_marginals hc hμν hv_c hw_c hv_i hw_i hdom] at heq
    exact add_right_cancel heq
  · rw [relaxedPrimalPayoff_add_marginals hc hv_c hw_c hv_i hw_i hdom hγ,
      relaxedPrimalValue_add_marginals hc hμν hv_c hw_c hv_i hw_i hdom, heq]

/-- Existence of a relaxed primal optimizer is invariant under adding continuous `L¹` marginal
potentials. -/
theorem exists_isRelaxedPrimalOptimizer_iff_add_marginals {L : ℕ} [NeZero L]
    {c : Fin L → ℝ × ℝ → ℝ} {v w : ℝ → ℝ} {μ ν : Measure ℝ}
    (hc : ∀ l : Fin L, Continuous (c l)) (hμν : ConvexOrder μ ν)
    (hv_c : Continuous v) (hw_c : Continuous w) (hv_i : Integrable v μ) (hw_i : Integrable w ν)
    (hdom : ∃ v₀ w₀ : ℝ → ℝ, Continuous v₀ ∧ Continuous w₀ ∧ Integrable v₀ μ ∧ Integrable w₀ ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v₀ x + w₀ y) :
    (∃ γ, IsRelaxedPrimalOptimizer (addMarginalsCost c v w) μ ν γ) ↔
      ∃ γ, IsRelaxedPrimalOptimizer c μ ν γ :=
  exists_congr fun _ ↦
    isRelaxedPrimalOptimizer_iff_add_marginals hc hμν hv_c hw_c hv_i hw_i hdom

/-- Strong duality `\overline{P}_c = \overline{D}_c` is invariant under adding continuous `L¹`
marginal potentials. -/
theorem relaxedPrimalValue_eq_relaxedDualValue_iff_add_marginals {L : ℕ} [NeZero L]
    {c : Fin L → ℝ × ℝ → ℝ} {v w : ℝ → ℝ} {μ ν : Measure ℝ}
    (hc : ∀ l : Fin L, Continuous (c l)) (hμν : ConvexOrder μ ν)
    (hv_c : Continuous v) (hw_c : Continuous w) (hv_i : Integrable v μ) (hw_i : Integrable w ν)
    (hdom : ∃ v₀ w₀ : ℝ → ℝ, Continuous v₀ ∧ Continuous w₀ ∧ Integrable v₀ μ ∧ Integrable w₀ ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v₀ x + w₀ y) :
    relaxedPrimalValue (addMarginalsCost c v w) μ ν =
        relaxedDualValue (addMarginalsCost c v w) μ ν ↔
      relaxedPrimalValue c μ ν = relaxedDualValue c μ ν := by
  rw [relaxedPrimalValue_add_marginals hc hμν hv_c hw_c hv_i hw_i hdom,
    relaxedDualValue_add_marginals hc hμν hv_c hw_c hv_i hw_i hdom]
  exact add_left_inj _

/-! ### Strong duality for bounded continuous nonnegative costs (Hahn–Banach + RMK + Prokhorov) -/

private def boxSet (R : ℝ) : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R

private lemma isCompact_boxSet (R : ℝ) : IsCompact (boxSet R) :=
  isCompact_Icc.prod isCompact_Icc

private lemma nonempty_boxSet {R : ℝ} (hR : 0 ≤ R) : (boxSet R).Nonempty :=
  ⟨(0, 0), by simp [boxSet, hR]⟩

private def boxNegOpenCone (L : ℕ) (R : ℝ) : Set (Fin L → C(boxSet R, ℝ)) :=
  {u | ∀ (l : Fin L) (p : boxSet R), u l p < 0}

private lemma isOpen_boxNegOpenCone (L : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    IsOpen (boxNegOpenCone L R) := by
  have : CompactSpace (boxSet R) := isCompact_iff_compactSpace.mp (isCompact_boxSet R)
  have : Nonempty (boxSet R) := (nonempty_boxSet hR).to_subtype
  have hcoord : ∀ l : Fin L, IsOpen {u : Fin L → C(boxSet R, ℝ) | ∀ p : boxSet R, u l p < 0} := by
    intro l
    have hopen_f : IsOpen {f : C(boxSet R, ℝ) | ∀ p : boxSet R, f p < 0} := by
      rw [Metric.isOpen_iff]
      intro f hf
      obtain ⟨p₀, _, hp₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
        f.continuous.continuousOn
      refine ⟨(-f p₀) / 2, half_pos (neg_pos.mpr (hf p₀)), fun g hg p ↦ ?_⟩
      rw [Metric.mem_ball, dist_eq_norm,
        ContinuousMap.norm_lt_iff _ (half_pos (neg_pos.mpr (hf p₀)))] at hg
      have h2 : g p - f p < (-f p₀) / 2 := (le_abs_self _).trans_lt (hg p)
      have hp_le : f p ≤ f p₀ := hp₀ (Set.mem_univ p)
      linarith [hf p₀]
    have hcont_l : Continuous (fun u : Fin L → C(boxSet R, ℝ) ↦ u l) := continuous_apply l
    exact hopen_f.preimage hcont_l
  have heq : boxNegOpenCone L R =
      ⋂ l : Fin L, {u : Fin L → C(boxSet R, ℝ) | ∀ p : boxSet R, u l p < 0} := by
    ext u; simp [boxNegOpenCone]
  rw [heq]; exact isOpen_iInter_of_finite hcoord

private lemma convex_boxNegOpenCone (L : ℕ) (R : ℝ) : Convex ℝ (boxNegOpenCone L R) := by
  intro u hu v hv a b ha hb hab l p
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simp [hv l p]
  · nlinarith [hu l p, hv l p]

private def boxDualGapSet {L : ℕ} (c : Fin L → ℝ × ℝ → ℝ) (μ ν : Measure ℝ) (α R : ℝ) :
    Set (Fin L → C(boxSet R, ℝ)) :=
  {u | ∃ (φ ψ : ℝ → ℝ) (θ : Fin L → ℝ → ℝ),
    Continuous φ ∧ Integrable φ μ ∧ Continuous ψ ∧ Integrable ψ ν ∧
    (∀ l : Fin L, Continuous (θ l) ∧ Bornology.IsBounded (Set.range (θ l))) ∧
    (∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν) ≤ α ∧
    (∀ (l : Fin L) (p : ℝ × ℝ), p ∉ boxSet R → c l p ≤ φ p.1 + ψ p.2 + θ l p.1 * (p.2 - p.1)) ∧
    ∀ (l : Fin L) (p : boxSet R),
      u l p = c l p.1 - φ p.1.1 - ψ p.1.2 - θ l p.1.1 * (p.1.2 - p.1.1)}

private lemma convex_boxDualGapSet {L : ℕ} (c : Fin L → ℝ × ℝ → ℝ) (μ ν : Measure ℝ) (α R : ℝ) :
    Convex ℝ (boxDualGapSet c μ ν α R) := by
  rintro u₁ ⟨φ₁, ψ₁, θ₁, hφ₁c, hφ₁i, hψ₁c, hψ₁i, hθ₁, hint₁, hout₁, hin₁⟩
    u₂ ⟨φ₂, ψ₂, θ₂, hφ₂c, hφ₂i, hψ₂c, hψ₂i, hθ₂, hint₂, hout₂, hin₂⟩ a b ha hb hab
  refine ⟨fun x ↦ a * φ₁ x + b * φ₂ x, fun y ↦ a * ψ₁ y + b * ψ₂ y,
    fun l x ↦ a * θ₁ l x + b * θ₂ l x,
    (continuous_const.mul hφ₁c).add (continuous_const.mul hφ₂c),
    (hφ₁i.const_mul a).add (hφ₂i.const_mul b),
    (continuous_const.mul hψ₁c).add (continuous_const.mul hψ₂c),
    (hψ₁i.const_mul a).add (hψ₂i.const_mul b), fun l ↦ ?_, ?_, fun l p hp ↦ ?_, fun l p ↦ ?_⟩
  · obtain ⟨C₁, hC₁⟩ := isBounded_iff_forall_norm_le.mp (hθ₁ l).2
    obtain ⟨C₂, hC₂⟩ := isBounded_iff_forall_norm_le.mp (hθ₂ l).2
    refine ⟨(continuous_const.mul (hθ₁ l).1).add (continuous_const.mul (hθ₂ l).1),
      isBounded_iff_forall_norm_le.mpr ⟨|a| * C₁ + |b| * C₂, ?_⟩⟩
    rintro _ ⟨x, rfl⟩
    rw [Real.norm_eq_abs]
    calc |a * θ₁ l x + b * θ₂ l x| ≤ |a * θ₁ l x| + |b * θ₂ l x| := abs_add_le _ _
      _ = |a| * |θ₁ l x| + |b| * |θ₂ l x| := by rw [abs_mul, abs_mul]
      _ ≤ |a| * C₁ + |b| * C₂ := by
          gcongr
          · exact hC₁ _ ⟨x, rfl⟩
          · exact hC₂ _ ⟨x, rfl⟩
  · rw [integral_add (hφ₁i.const_mul a) (hφ₂i.const_mul b),
      integral_add (hψ₁i.const_mul a) (hψ₂i.const_mul b),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    have ha1 := mul_le_mul_of_nonneg_left hint₁ ha
    have hb1 := mul_le_mul_of_nonneg_left hint₂ hb
    have hab1 : a * α + b * α = α := by linear_combination hab * α
    linarith
  · have h1 := hout₁ l p hp
    have h2 := hout₂ l p hp
    have hcomb : a * c l p + b * c l p = c l p := by linear_combination hab * c l p
    nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, hin₁ l p, hin₂ l p]
    have hcomb : a * c l p.1 + b * c l p.1 = c l p.1 := by linear_combination hab * c l p.1
    linarith

private lemma disjoint_boxNegOpenCone_boxDualGapSet {L : ℕ} [NeZero L]
    {c : Fin L → ℝ × ℝ → ℝ} {μ ν : Measure ℝ} {α R : ℝ}
    (hc : ∀ l : Fin L, Continuous (c l)) (hμν : ConvexOrder μ ν)
    (hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v x + w y)
    (hα : α < relaxedDualValue c μ ν) :
    Disjoint (boxNegOpenCone L R) (boxDualGapSet c μ ν α R) := by
  rw [Set.disjoint_left]
  rintro u hu ⟨φ, ψ, θ, hφc, hφi, hψc, hψi, hθ, hint, hout, hin⟩
  have hfeas : IsRelaxedDualFeasible c μ ν φ ψ θ := by
    rw [isRelaxedDualFeasible_iff]
    refine ⟨hφc, hφi, hψc, hψi, hθ, fun l x y ↦ ?_⟩
    by_cases hp : (x, y) ∈ boxSet R
    · have hlt := hu l ⟨(x, y), hp⟩
      rw [hin l ⟨(x, y), hp⟩] at hlt
      linarith
    · exact hout l (x, y) hp
  linarith [relaxedDualValue_le hc hμν hdom hfeas]

private noncomputable def rieszPosLinear {L : ℕ} {R : ℝ}
    (Φ : StrongDual ℝ (Fin L → C(boxSet R, ℝ))) (u₀ : ℝ)
    (hU : ∀ v ∈ boxNegOpenCone L R, Φ v < u₀) (l : Fin L) :
    C_c(boxSet R, ℝ) →ₚ[ℝ] ℝ :=
  { toFun := fun g ↦ Φ (Pi.single (M := fun _ : Fin L ↦ C(boxSet R, ℝ)) l g.toContinuousMap)
    map_add' := fun g₁ g₂ ↦ by
      have : (g₁ + g₂).toContinuousMap = g₁.toContinuousMap + g₂.toContinuousMap := rfl
      rw [this, Pi.single_add, map_add]
    map_smul' := fun r g ↦ by
      have : (r • g).toContinuousMap = r • g.toContinuousMap := rfl
      simp [this, Pi.single_smul]
    monotone' := fun g₁ g₂ hgg ↦ by
      let f : C(boxSet R, ℝ) := g₂.toContinuousMap - g₁.toContinuousMap
      have hf_nn : ∀ p : boxSet R, 0 ≤ f p := fun p ↦ sub_nonneg.mpr (hgg p)
      let oneVec : Fin L → C(boxSet R, ℝ) := fun _ ↦ 1
      have hbound : ∀ (ε t : ℝ), 0 < ε → 0 < t →
          -ε * Φ oneVec - t * Φ (Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l f) < u₀ :=
        fun ε t hε ht ↦ by
          let w : Fin L → C(boxSet R, ℝ) :=
            (-ε) • oneVec - Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l (t • f)
          have hw_mem : w ∈ boxNegOpenCone L R := fun k p ↦ by
            dsimp only [w, oneVec, Pi.sub_apply, Pi.smul_apply, ContinuousMap.sub_apply,
              ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul]
            by_cases hkl : k = l
            · subst hkl; rw [Pi.single_eq_same, ContinuousMap.smul_apply, smul_eq_mul]
              nlinarith [hf_nn p]
            · rw [Pi.single_eq_of_ne hkl, ContinuousMap.zero_apply]; linarith
          have hlt := hU w hw_mem
          have hlin : Φ w =
              -ε * Φ oneVec - t * Φ (Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l f) := by
            dsimp only [w]
            rw [map_sub, map_smul, Pi.single_smul, map_smul, smul_eq_mul, smul_eq_mul]
          rwa [hlin] at hlt
      have hnonpos : ∀ t : ℝ, 0 < t →
          -t * Φ (Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l f) ≤ u₀ := fun t ht ↦ by
        have hc : Continuous fun ε : ℝ ↦
            -ε * Φ oneVec - t * Φ (Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l f) := by fun_prop
        have ht_lim : Tendsto (fun ε : ℝ ↦
            -ε * Φ oneVec - t * Φ (Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l f))
            (𝓝[>] 0) (𝓝 (-t * Φ (Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l f))) := by
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        exact le_of_tendsto ht_lim (eventually_nhdsWithin_of_forall fun ε hε ↦
          (hbound ε t hε ht).le)
      have hle0 : 0 ≤ Φ (Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l f) := by
        by_contra hneg; push Not at hneg
        let t : ℝ := (|u₀| + 1) / (-Φ (Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l f))
        have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hneg)
        have h1 := hnonpos t ht_pos
        have h2 : -t * Φ (Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l f) = |u₀| + 1 := by
          dsimp only [t]; field_simp [hneg.ne]
        linarith [le_abs_self u₀]
      have hsub : Φ (Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l f) =
          Φ (Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l g₂.toContinuousMap) -
            Φ (Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l g₁.toContinuousMap) := by
        dsimp only [f]; rw [Pi.single_sub, map_sub]
      linarith }

private noncomputable def rieszTupleOfFunctional {L : ℕ} {R : ℝ}
    (Φ : StrongDual ℝ (Fin L → C(boxSet R, ℝ))) (u₀ : ℝ)
    (hU : ∀ v ∈ boxNegOpenCone L R, Φ v < u₀) : Fin L → Measure (ℝ × ℝ) :=
  have : CompactSpace (boxSet R) := isCompact_iff_compactSpace.mp (isCompact_boxSet R)
  fun l ↦ (RealRMK.rieszMeasure (rieszPosLinear Φ u₀ hU l)).map Subtype.val

private lemma rieszTupleOfFunctional_isFiniteMeasure {L : ℕ} {R : ℝ}
    (Φ : StrongDual ℝ (Fin L → C(boxSet R, ℝ))) (u₀ : ℝ)
    (hU : ∀ v ∈ boxNegOpenCone L R, Φ v < u₀) (l : Fin L) :
    IsFiniteMeasure (rieszTupleOfFunctional Φ u₀ hU l) := by
  have : CompactSpace (boxSet R) := isCompact_iff_compactSpace.mp (isCompact_boxSet R)
  dsimp only [rieszTupleOfFunctional]
  exact Measure.isFiniteMeasure_map (RealRMK.rieszMeasure (rieszPosLinear Φ u₀ hU l)) Subtype.val

private lemma integral_rieszTupleOfFunctional {L : ℕ} {R : ℝ}
    (Φ : StrongDual ℝ (Fin L → C(boxSet R, ℝ))) (u₀ : ℝ)
    (hU : ∀ v ∈ boxNegOpenCone L R, Φ v < u₀) (l : Fin L)
    {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    ∫ p, F p ∂(rieszTupleOfFunctional Φ u₀ hU l) =
      Φ (Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l
        ⟨fun p : boxSet R ↦ F p.1, hF.comp continuous_subtype_val⟩) := by
  have : CompactSpace (boxSet R) := isCompact_iff_compactSpace.mp (isCompact_boxSet R)
  dsimp only [rieszTupleOfFunctional]
  rw [integral_map measurable_subtype_coe.aemeasurable hF.aestronglyMeasurable]
  let g : C_c(boxSet R, ℝ) :=
    { toFun := fun p : boxSet R ↦ F p.1
      hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
  exact RealRMK.integral_rieszMeasure (rieszPosLinear Φ u₀ hU l) g

private lemma rieszTupleOfFunctional_sep_le {L : ℕ} {R : ℝ}
    (Φ : StrongDual ℝ (Fin L → C(boxSet R, ℝ))) (u₀ : ℝ)
    (hU : ∀ v ∈ boxNegOpenCone L R, Φ v < u₀)
    {u : Fin L → C(boxSet R, ℝ)} (hu : u₀ ≤ Φ u)
    {c : Fin L → ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ} {θ : Fin L → ℝ → ℝ}
    (hc : ∀ l : Fin L, Continuous (c l)) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hθ : ∀ l : Fin L, Continuous (θ l))
    (hu_eq : ∀ (l : Fin L) (p : boxSet R),
      u l p = c l p.1 - φ p.1.1 - ψ p.1.2 - θ l p.1.1 * (p.1.2 - p.1.1)) :
    u₀ ≤ ∑ l : Fin L,
      ((∫ p, c l p ∂(rieszTupleOfFunctional Φ u₀ hU l)) -
       (∫ x, φ x ∂(rieszTupleOfFunctional Φ u₀ hU l).fst) -
       (∫ y, ψ y ∂(rieszTupleOfFunctional Φ u₀ hU l).snd) -
       (∫ p, θ l p.1 * (p.2 - p.1) ∂(rieszTupleOfFunctional Φ u₀ hU l))) := by
  have hsum_single : Φ u =
      ∑ l : Fin L, Φ (Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l (u l)) := by
    conv_lhs => rw [← Finset.univ_sum_single u]
    exact map_sum Φ _ _
  have hterm : ∀ l : Fin L,
      Φ (Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l (u l)) =
        (∫ p, c l p ∂(rieszTupleOfFunctional Φ u₀ hU l)) -
        (∫ x, φ x ∂(rieszTupleOfFunctional Φ u₀ hU l).fst) -
        (∫ y, ψ y ∂(rieszTupleOfFunctional Φ u₀ hU l).snd) -
        (∫ p, θ l p.1 * (p.2 - p.1) ∂(rieszTupleOfFunctional Φ u₀ hU l)) := fun l ↦ by
    have : IsFiniteMeasure (rieszTupleOfFunctional Φ u₀ hU l) :=
      rieszTupleOfFunctional_isFiniteMeasure Φ u₀ hU l
    let F : ℝ × ℝ → ℝ := fun p ↦ c l p - φ p.1 - ψ p.2 - θ l p.1 * (p.2 - p.1)
    have hF_cont : Continuous F :=
      (((hc l).sub (hφ.comp continuous_fst)).sub (hψ.comp continuous_snd)).sub
        (((hθ l).comp continuous_fst).mul (continuous_snd.sub continuous_fst))
    let fbox : C(boxSet R, ℝ) := ⟨fun p : boxSet R ↦ F p.1, hF_cont.comp continuous_subtype_val⟩
    have hsingle : Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l (u l) =
        Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l fbox := by
      congr 1; ext p; exact hu_eq l p
    rw [hsingle, ← integral_rieszTupleOfFunctional Φ u₀ hU l hF_cont]
    have : CompactSpace (boxSet R) := isCompact_iff_compactSpace.mp (isCompact_boxSet R)
    let m := RealRMK.rieszMeasure (rieszPosLinear Φ u₀ hU l)
    have hmap_val : ∀ (G : ℝ × ℝ → ℝ), Continuous G →
        ∫ p, G p ∂(rieszTupleOfFunctional Φ u₀ hU l) = ∫ p : boxSet R, G p.1 ∂m := by
      intro G hG
      dsimp only [rieszTupleOfFunctional]
      exact integral_map measurable_subtype_coe.aemeasurable hG.aestronglyMeasurable
    rw [hmap_val F hF_cont, hmap_val (c l) (hc l),
      Measure.fst, integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable,
      hmap_val (fun p : ℝ × ℝ ↦ φ p.1) (hφ.comp continuous_fst),
      Measure.snd, integral_map measurable_snd.aemeasurable hψ.aestronglyMeasurable,
      hmap_val (fun p : ℝ × ℝ ↦ ψ p.2) (hψ.comp continuous_snd),
      hmap_val (fun p : ℝ × ℝ ↦ θ l p.1 * (p.2 - p.1))
        (((hθ l).comp continuous_fst).mul (continuous_snd.sub continuous_fst))]
    have h1 : Integrable (fun p : boxSet R ↦ c l p.1) m :=
      ((hc l).comp continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun p : boxSet R ↦ φ p.1.1) m :=
      (hφ.comp (continuous_fst.comp continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h3 : Integrable (fun p : boxSet R ↦ ψ p.1.2) m :=
      (hψ.comp (continuous_snd.comp continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h4 : Integrable (fun p : boxSet R ↦ θ l p.1.1 * (p.1.2 - p.1.1)) m :=
      (((hθ l).comp (continuous_fst.comp continuous_subtype_val)).mul
        ((continuous_snd.comp continuous_subtype_val).sub
          (continuous_fst.comp continuous_subtype_val))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h12 : Integrable (fun p : boxSet R ↦ c l p.1 - φ p.1.1) m := h1.sub h2
    have h123 : Integrable (fun p : boxSet R ↦ c l p.1 - φ p.1.1 - ψ p.1.2) m := h12.sub h3
    simp only [F]
    rw [integral_sub h123 h4, integral_sub h12 h3, integral_sub h1 h2]
  calc u₀ ≤ Φ u := hu
    _ = ∑ l : Fin L, Φ (Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l (u l)) := hsum_single
    _ = ∑ l : Fin L,
          ((∫ p, c l p ∂(rieszTupleOfFunctional Φ u₀ hU l)) -
           (∫ x, φ x ∂(rieszTupleOfFunctional Φ u₀ hU l).fst) -
           (∫ y, ψ y ∂(rieszTupleOfFunctional Φ u₀ hU l).snd) -
           (∫ p, θ l p.1 * (p.2 - p.1) ∂(rieszTupleOfFunctional Φ u₀ hU l))) :=
        Finset.sum_congr rfl fun l _ ↦ hterm l

private lemma rieszTupleOfFunctional_sep_ineq {L : ℕ} {R : ℝ}
    (Φ : StrongDual ℝ (Fin L → C(boxSet R, ℝ))) (u₀ : ℝ)
    (hU : ∀ v ∈ boxNegOpenCone L R, Φ v < u₀)
    {u : Fin L → C(boxSet R, ℝ)} (hu : u₀ ≤ Φ u)
    {c : Fin L → ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ} {θ : Fin L → ℝ → ℝ}
    (hc : ∀ l : Fin L, Continuous (c l)) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hθ : ∀ l : Fin L, Continuous (θ l))
    (hu_eq : ∀ (l : Fin L) (p : boxSet R),
      u l p = c l p.1 - φ p.1.1 - ψ p.1.2 - θ l p.1.1 * (p.1.2 - p.1.1)) :
    0 ≤ ∑ l : Fin L,
      ((∫ p, c l p ∂(rieszTupleOfFunctional Φ u₀ hU l)) -
       (∫ x, φ x ∂(rieszTupleOfFunctional Φ u₀ hU l).fst) -
       (∫ y, ψ y ∂(rieszTupleOfFunctional Φ u₀ hU l).snd) -
       (∫ p, θ l p.1 * (p.2 - p.1) ∂(rieszTupleOfFunctional Φ u₀ hU l))) := by
  have hu₀_nn : 0 ≤ u₀ := by
    let oneVec : Fin L → C(boxSet R, ℝ) := fun _ ↦ 1
    have hc0 : Continuous fun ε : ℝ ↦ -ε * Φ oneVec := by fun_prop
    have hlim : Tendsto (fun ε : ℝ ↦ -ε * Φ oneVec) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hc0.tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    have hv : (-ε) • oneVec ∈ boxNegOpenCone L R := fun _ _ ↦ by
      simp [oneVec, neg_lt_zero.mpr hε]
    have hlt := hU ((-ε) • oneVec) hv
    rw [map_smul, smul_eq_mul] at hlt
    exact hlt.le
  exact hu₀_nn.trans (rieszTupleOfFunctional_sep_le Φ u₀ hU hu hc hφ hψ hθ hu_eq)

private noncomputable def outerCutoff (R z : ℝ) : ℝ := min (max (|z| - (R - 1)) 0) 1

private lemma continuous_outerCutoff (R : ℝ) : Continuous (outerCutoff R) := by
  unfold outerCutoff; fun_prop

private lemma outerCutoff_nonneg (R z : ℝ) : 0 ≤ outerCutoff R z :=
  le_min (le_max_right _ _) zero_le_one

private lemma outerCutoff_le_one (R z : ℝ) : outerCutoff R z ≤ 1 :=
  min_le_right _ _

private lemma outerCutoff_eq_one_of_le {R z : ℝ} (hz : R ≤ |z|) : outerCutoff R z = 1 :=
  min_eq_right (le_max_of_le_left (by linarith))

private lemma outerCutoff_eq_zero_of_le {R z : ℝ} (hz : |z| ≤ R - 1) : outerCutoff R z = 0 := by
  rw [outerCutoff, max_eq_right (sub_nonpos.mpr hz), min_eq_left zero_le_one]

private lemma integrable_outerCutoff (R : ℝ) (ξ : Measure ℝ) [IsFiniteMeasure ξ] :
    Integrable (outerCutoff R) ξ :=
  Integrable.of_bound (continuous_outerCutoff R).aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (outerCutoff_nonneg R z)]
      exact outerCutoff_le_one R z)

private lemma tendsto_outerCutoff (z : ℝ) :
    Tendsto (fun n : ℕ ↦ outerCutoff ((n : ℝ) + 1) z) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |z|
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  refine (outerCutoff_eq_zero_of_le ?_).symm
  have : |z| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  linarith

private lemma le_outerCutoff_add_of_not_mem_boxSet {R C v : ℝ} (hC : 0 ≤ C) (hv : v ≤ C)
    {p : ℝ × ℝ} (hp : p ∉ boxSet R) :
    v ≤ C * outerCutoff R p.1 + C * outerCutoff R p.2 := by
  have hnot : ¬ (-R ≤ p.1 ∧ p.1 ≤ R) ∨ ¬ (-R ≤ p.2 ∧ p.2 ≤ R) := by
    by_contra hall; push Not at hall
    exact hp ⟨⟨hall.1.1, hall.1.2⟩, ⟨hall.2.1, hall.2.2⟩⟩
  rcases hnot with hx | hy
  · have hxR : R ≤ |p.1| := by
      by_contra hlt; push Not at hlt
      exact hx (abs_le.mp hlt.le)
    rw [outerCutoff_eq_one_of_le hxR, mul_one]
    linarith [mul_nonneg hC (outerCutoff_nonneg R p.2)]
  · have hyR : R ≤ |p.2| := by
      by_contra hlt; push Not at hlt
      exact hy (abs_le.mp hlt.le)
    rw [outerCutoff_eq_one_of_le hyR, mul_one]
    linarith [mul_nonneg hC (outerCutoff_nonneg R p.1)]

private noncomputable def innerCutoff (R z : ℝ) : ℝ := max (min (R + 1 - |z|) 1) 0

private lemma continuous_innerCutoff (R : ℝ) : Continuous (innerCutoff R) := by
  unfold innerCutoff; fun_prop

private lemma innerCutoff_nonneg (R z : ℝ) : 0 ≤ innerCutoff R z :=
  le_max_right _ _

private lemma innerCutoff_le_one (R z : ℝ) : innerCutoff R z ≤ 1 :=
  max_le (min_le_right _ _) zero_le_one

private lemma innerCutoff_eq_one_of_le {R z : ℝ} (hz : |z| ≤ R) : innerCutoff R z = 1 := by
  rw [innerCutoff, min_eq_right (by linarith), max_eq_left zero_le_one]

private lemma innerCutoff_eq_zero_of_le {R z : ℝ} (hz : R + 1 ≤ |z|) : innerCutoff R z = 0 :=
  max_eq_right (min_le_of_left_le (by linarith))

private lemma tendsto_integral_outerCutoff {ξ : Measure ℝ} [IsFiniteMeasure ξ] :
    Tendsto (fun n : ℕ ↦ ∫ z, outerCutoff ((n : ℝ) + 1) z ∂ξ) atTop (𝓝 0) := by
  simpa using tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
    (fun n ↦ (continuous_outerCutoff _).aestronglyMeasurable) (integrable_const 1)
    (fun n ↦ ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (outerCutoff_nonneg _ z)]
      exact outerCutoff_le_one _ z)
    (ae_of_all _ tendsto_outerCutoff)

private lemma tendsto_mul_integral_outerCutoff {ξ : Measure ℝ} [IsFiniteMeasure ξ]
    (hξ : Integrable id ξ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ∫ z, outerCutoff ((n : ℝ) + 1) z ∂ξ) atTop (𝓝 0) := by
  have hdom : Tendsto (fun n : ℕ ↦ ∫ z, 2 * |z| * outerCutoff ((n : ℝ) + 1) z ∂ξ) atTop (𝓝 0) := by
    have h0 := tendsto_integral_of_dominated_convergence (fun z : ℝ ↦ 2 * |z|)
      (fun n ↦ (by
        have hcont : Continuous fun z : ℝ ↦ 2 * |z| * outerCutoff ((n : ℝ) + 1) z :=
          (continuous_const.mul continuous_abs).mul (continuous_outerCutoff _)
        exact hcont.aestronglyMeasurable))
      (hξ.abs.const_mul 2)
      (fun n ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (by positivity) (outerCutoff_nonneg _ z))]
        exact mul_le_of_le_one_right (by positivity) (outerCutoff_le_one _ z))
      (ae_of_all _ fun z ↦ by
        simpa using (tendsto_outerCutoff z).const_mul (2 * |z|))
    rwa [integral_zero] at h0
  refine squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) hdom
  have hpos1 : 0 ≤ ((n : ℝ) + 1) * ∫ z, outerCutoff ((n : ℝ) + 1) z ∂ξ :=
    mul_nonneg (by positivity) (integral_nonneg fun z ↦ outerCutoff_nonneg _ z)
  rw [Real.norm_eq_abs, abs_of_nonneg hpos1, ← integral_const_mul]
  have hint2 : Integrable (fun z : ℝ ↦ 2 * |z| * outerCutoff ((n : ℝ) + 1) z) ξ :=
    ((hξ.abs.const_mul 2).bdd_mul (continuous_outerCutoff ((n : ℝ) + 1)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (outerCutoff_nonneg _ z)]
        exact outerCutoff_le_one _ z)).congr (ae_of_all _ fun z ↦ by dsimp; ring)
  refine integral_mono ((integrable_outerCutoff _ ξ).const_mul _) hint2 fun z ↦ ?_
  rcases le_or_gt |z| (n : ℝ) with hz | hz
  · have h0 : outerCutoff ((n : ℝ) + 1) z = 0 := outerCutoff_eq_zero_of_le (by linarith)
    simp [h0]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hnn : 0 ≤ outerCutoff ((n : ℝ) + 1) z := outerCutoff_nonneg _ z
    nlinarith

private lemma tendsto_integral_abs_mul_outerCutoff {ξ : Measure ℝ}
    (hξ : Integrable id ξ) :
    Tendsto (fun n : ℕ ↦ ∫ z, |z| * outerCutoff ((n : ℝ) + 1) z ∂ξ) atTop (𝓝 0) := by
  have h0 := tendsto_integral_of_dominated_convergence (fun z : ℝ ↦ |z|)
    (fun n ↦ (by
      have hcont : Continuous fun z : ℝ ↦ |z| * outerCutoff ((n : ℝ) + 1) z :=
        continuous_abs.mul (continuous_outerCutoff _)
      exact hcont.aestronglyMeasurable))
    hξ.abs
    (fun n ↦ ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg z) (outerCutoff_nonneg _ z))]
      exact mul_le_of_le_one_right (abs_nonneg z) (outerCutoff_le_one _ z))
    (ae_of_all _ fun z ↦ by simpa using (tendsto_outerCutoff z).const_mul |z|)
  rwa [integral_zero] at h0

private lemma measure_le_of_forall_boundedContinuous_nonneg_integral_le
    {m μ : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure μ]
    (h : ∀ f : ℝ →ᵇ ℝ, (∀ x, 0 ≤ f x) → ∫ x, f x ∂m ≤ ∫ x, f x ∂μ) :
    m ≤ μ := by
  have hcomp : ∀ K : Set ℝ, IsCompact K → m K ≤ μ K := fun K hK ↦ by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨V, hKV, hV_open, hV_le⟩ :=
      exists_isOpen_le_add K μ (ne_of_gt (ENNReal.coe_lt_coe.mpr hε))
    obtain ⟨f, hfK, _, hfV, hf01⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK hV_open hKV
    let fb : ℝ →ᵇ ℝ :=
      { toFun := f
        continuous_toFun := f.continuous
        map_bounded' := ⟨1, fun x y ↦ by
          rw [Real.dist_eq, abs_le]
          exact ⟨by linarith [(hf01 x).1, (hf01 y).2], by linarith [(hf01 x).2, (hf01 y).1]⟩⟩ }
    have hK_le : m.real K ≤ ∫ x, fb x ∂m := by
      rw [← integral_indicator_one hK.measurableSet]
      refine integral_mono
        ((continuousOn_const.integrableOn_compact hK).integrable_indicator hK.measurableSet)
        (fb.integrable m) fun x ↦ ?_
      by_cases hx : x ∈ K
      · simp [fb, hx, hfK hx]
      · simp [fb, hx, (hf01 x).1]
    have hV_int : ∫ x, fb x ∂μ ≤ μ.real V := by
      rw [← integral_indicator_one hV_open.measurableSet]
      refine integral_mono (fb.integrable μ)
        (IntegrableOn.integrable_indicator integrableOn_const hV_open.measurableSet) fun x ↦ ?_
      by_cases hx : x ∈ tsupport f
      · simp [fb, hfV hx, (hf01 x).2]
      · have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [fb, h0, Set.indicator_nonneg]
    have hreal : m.real K ≤ μ.real K + (ε : ℝ) := by
      have h1 : μ.real V ≤ μ.real K + (ε : ℝ) := by
        rw [measureReal_def, measureReal_def, ← ENNReal.coe_toReal,
          ← ENNReal.toReal_add (measure_ne_top μ K) ENNReal.coe_ne_top]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ K, ENNReal.coe_ne_top⟩)
          hV_le
      linarith [hK_le, h fb (fun x ↦ (hf01 x).1), hV_int, h1]
    rwa [← ENNReal.toReal_le_toReal (measure_ne_top m K)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ K, ENNReal.coe_ne_top⟩),
      ENNReal.toReal_add (measure_ne_top μ K) ENNReal.coe_ne_top, ENNReal.coe_toReal]
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨K, hKs, hK_comp, hK_lt⟩ := hs.exists_isCompact_lt_add (measure_ne_top m s)
    (ne_of_gt (ENNReal.coe_lt_coe.mpr hε))
  exact hK_lt.le.trans (add_le_add_left ((hcomp K hK_comp).trans (measure_mono hKs)) _)

private lemma marginal_dom_of_sep {L : ℕ} {c : Fin L → ℝ × ℝ → ℝ} {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {M₀ R αn : ℝ} (hM₀ : 0 ≤ M₀) (hαn : 0 < αn)
    (hc : ∀ l : Fin L, Continuous (c l)) (hc_bdd : ∀ (l : Fin L) (p : ℝ × ℝ), c l p ≤ M₀)
    {Φ : StrongDual ℝ (Fin L → C(boxSet R, ℝ))} {u₀ : ℝ}
    (hU : ∀ v ∈ boxNegOpenCone L R, Φ v < u₀)
    (hS : ∀ w ∈ boxDualGapSet c μ ν
      (αn + M₀ * ((∫ x, outerCutoff R x ∂μ) + (∫ y, outerCutoff R y ∂ν))) R, u₀ ≤ Φ w)
    (f : ℝ →ᵇ ℝ) (hf_nn : ∀ x, 0 ≤ f x) :
    let γR := rieszTupleOfFunctional Φ u₀ hU
    let Pn := ∑ l : Fin L, ∫ p, c l p ∂(γR l)
    (∑ l : Fin L, ∫ x, f x ∂(γR l).fst ≤ (Pn / αn) * ∫ x, f x ∂μ) ∧
    (∑ l : Fin L, ∫ y, f y ∂(γR l).snd ≤ (Pn / αn) * ∫ y, f y ∂ν) := by
  intro γR Pn
  have hγR_fin : ∀ l : Fin L, IsFiniteMeasure (γR l) :=
    rieszTupleOfFunctional_isFiniteMeasure Φ u₀ hU
  let αtot := αn + M₀ * ((∫ x, outerCutoff R x ∂μ) + (∫ y, outerCutoff R y ∂ν))
  have hout_ge : ∀ (l : Fin L) (p : ℝ × ℝ), p ∉ boxSet R →
      c l p ≤ M₀ * outerCutoff R p.1 + M₀ * outerCutoff R p.2 := fun l p hp ↦
    le_outerCutoff_add_of_not_mem_boxSet hM₀ (hc_bdd l p) hp
  have hgen : ∀ (s₁ s₂ : ℝ) (ξ : Measure ℝ) [IsFiniteMeasure ξ],
      0 ≤ s₁ → 0 ≤ s₂ → s₁ + s₂ = 1 →
      s₁ * (∫ x, f x ∂μ) + s₂ * (∫ y, f y ∂ν) = ∫ z, f z ∂ξ →
      ∑ l : Fin L, (s₁ * (∫ x, f x ∂(γR l).fst) + s₂ * (∫ y, f y ∂(γR l).snd)) ≤
        (Pn / αn) * ∫ z, f z ∂ξ := by
    intro s₁ s₂ ξ _ hs₁ hs₂ _ hξ_eq
    have hIf_nn : 0 ≤ ∫ z, f z ∂ξ := integral_nonneg hf_nn
    have htest : ∀ t : ℝ, 0 ≤ t → t * ∫ z, f z ∂ξ ≤ αn →
        t * ∑ l : Fin L, (s₁ * (∫ x, f x ∂(γR l).fst) + s₂ * (∫ y, f y ∂(γR l).snd)) ≤ Pn := by
      intro t ht ht_le
      have hmem : (fun (l : Fin L) ↦
          (⟨fun p : boxSet R ↦ c l p.1 - (M₀ * outerCutoff R p.1.1 + t * s₁ * f p.1.1) -
            (M₀ * outerCutoff R p.1.2 + t * s₂ * f p.1.2),
            (((hc l).comp continuous_subtype_val).sub
              (((continuous_const.mul (continuous_outerCutoff R)).add
                (continuous_const.mul f.continuous)).comp
                (continuous_fst.comp continuous_subtype_val))).sub
              (((continuous_const.mul (continuous_outerCutoff R)).add
                (continuous_const.mul f.continuous)).comp
                (continuous_snd.comp continuous_subtype_val))⟩ :
            C(boxSet R, ℝ))) ∈ boxDualGapSet c μ ν αtot R := by
        refine ⟨fun x ↦ M₀ * outerCutoff R x + t * s₁ * f x,
          fun y ↦ M₀ * outerCutoff R y + t * s₂ * f y, fun _ _ ↦ 0,
          (continuous_const.mul (continuous_outerCutoff R)).add (continuous_const.mul f.continuous),
          ((integrable_outerCutoff R μ).const_mul M₀).add ((f.integrable μ).const_mul (t * s₁)),
          (continuous_const.mul (continuous_outerCutoff R)).add (continuous_const.mul f.continuous),
          ((integrable_outerCutoff R ν).const_mul M₀).add ((f.integrable ν).const_mul (t * s₂)),
          fun _ ↦ ⟨continuous_const, isBounded_iff_forall_norm_le.mpr
            ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩⟩, ?_, fun l p hp ↦ ?_, fun l p ↦ by simp⟩
        · rw [integral_add ((integrable_outerCutoff R μ).const_mul M₀)
              ((f.integrable μ).const_mul (t * s₁)),
            integral_add ((integrable_outerCutoff R ν).const_mul M₀)
              ((f.integrable ν).const_mul (t * s₂)),
            integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
          have hlin : (t * s₁) * ∫ x, f x ∂μ + (t * s₂) * ∫ y, f y ∂ν = t * ∫ z, f z ∂ξ := by
            rw [← hξ_eq]; ring
          dsimp only [αtot]; linarith
        · simp only [zero_mul, add_zero]
          have h0 := hout_ge l p hp
          have h1 : 0 ≤ t * s₁ * f p.1 := mul_nonneg (mul_nonneg ht hs₁) (hf_nn p.1)
          have h2 : 0 ≤ t * s₂ * f p.2 := mul_nonneg (mul_nonneg ht hs₂) (hf_nn p.2)
          linarith
      have hineq := rieszTupleOfFunctional_sep_ineq
        (φ := fun x ↦ M₀ * outerCutoff R x + t * s₁ * f x)
        (ψ := fun y ↦ M₀ * outerCutoff R y + t * s₂ * f y)
        (θ := fun _ _ ↦ (0 : ℝ)) Φ u₀ hU (hS _ hmem) hc
        ((continuous_const.mul (continuous_outerCutoff R)).add (continuous_const.mul f.continuous))
        ((continuous_const.mul (continuous_outerCutoff R)).add (continuous_const.mul f.continuous))
        (fun _ ↦ continuous_const) (fun _ _ ↦ by simp)
      have hterm_le : ∀ l : Fin L,
          (∫ p, c l p ∂(γR l)) -
          (∫ x, (M₀ * outerCutoff R x + t * s₁ * f x) ∂(γR l).fst) -
          (∫ y, (M₀ * outerCutoff R y + t * s₂ * f y) ∂(γR l).snd) -
          (∫ p, (0 : ℝ) * (p.2 - p.1) ∂(γR l)) ≤
          (∫ p, c l p ∂(γR l)) -
          t * (s₁ * (∫ x, f x ∂(γR l).fst) + s₂ * (∫ y, f y ∂(γR l).snd)) := fun l ↦ by
        have : IsFiniteMeasure (γR l) := hγR_fin l
        have : IsFiniteMeasure (γR l).fst := Measure.isFiniteMeasure_map _ Prod.fst
        have : IsFiniteMeasure (γR l).snd := Measure.isFiniteMeasure_map _ Prod.snd
        rw [integral_add ((integrable_outerCutoff R (γR l).fst).const_mul M₀)
              ((f.integrable _).const_mul (t * s₁)),
            integral_add ((integrable_outerCutoff R (γR l).snd).const_mul M₀)
              ((f.integrable _).const_mul (t * s₂)),
            integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
        simp only [zero_mul, integral_const, smul_eq_mul, mul_zero, sub_zero]
        have hnn1 : 0 ≤ M₀ * ∫ x, outerCutoff R x ∂(γR l).fst :=
          mul_nonneg hM₀ (integral_nonneg fun x ↦ outerCutoff_nonneg R x)
        have hnn2 : 0 ≤ M₀ * ∫ y, outerCutoff R y ∂(γR l).snd :=
          mul_nonneg hM₀ (integral_nonneg fun y ↦ outerCutoff_nonneg R y)
        linarith [show (t * s₁) * ∫ x, f x ∂(γR l).fst + (t * s₂) * ∫ y, f y ∂(γR l).snd =
          t * (s₁ * ∫ x, f x ∂(γR l).fst + s₂ * ∫ y, f y ∂(γR l).snd) by ring]
      have hsum_le := hineq.trans (Finset.sum_le_sum fun l _ ↦ hterm_le l)
      simpa [Pn, Finset.sum_sub_distrib, Finset.mul_sum] using hsum_le
    rcases eq_or_lt_of_le hIf_nn with hIf0 | hIf_pos
    · have hle0 : ∑ l : Fin L, (s₁ * (∫ x, f x ∂(γR l).fst) + s₂ * (∫ y, f y ∂(γR l).snd)) ≤ 0 := by
        by_contra hpos; push Not at hpos
        let t := (|Pn| + 1) /
          ∑ l : Fin L, (s₁ * (∫ x, f x ∂(γR l).fst) + s₂ * (∫ y, f y ∂(γR l).snd))
        have ht_pos : 0 < t := div_pos (by positivity) hpos
        have h1 := htest t ht_pos.le (by rw [← hIf0, mul_zero]; exact hαn.le)
        have h2 : t * ∑ l : Fin L, (s₁ * (∫ x, f x ∂(γR l).fst) + s₂ * (∫ y, f y ∂(γR l).snd)) =
            |Pn| + 1 := by dsimp only [t]; field_simp [hpos.ne]
        linarith [le_abs_self Pn]
      rw [← hIf0, mul_zero]; exact hle0
    · let t := αn / ∫ z, f z ∂ξ
      have ht_pos : 0 < t := div_pos hαn hIf_pos
      have h1 := htest t ht_pos.le (by dsimp only [t]; field_simp [hIf_pos.ne]; rfl)
      have hmul : (αn / ∫ z, f z ∂ξ) *
          ∑ l : Fin L, (s₁ * (∫ x, f x ∂(γR l).fst) + s₂ * (∫ y, f y ∂(γR l).snd)) ≤ Pn := h1
      rw [div_mul_eq_mul_div, div_le_iff₀ hIf_pos] at hmul
      rw [div_mul_eq_mul_div, le_div_iff₀ hαn]
      linarith
  exact ⟨by simpa using hgen 1 0 μ zero_le_one le_rfl (add_zero 1) (by simp),
    by simpa using hgen 0 1 ν le_rfl zero_le_one (zero_add 1) (by simp)⟩

private noncomputable def clampCoord (M z : ℝ) : ℝ := max (min z M) (-M)

private lemma continuous_clampCoord (M : ℝ) : Continuous (clampCoord M) := by
  unfold clampCoord; fun_prop

private lemma abs_clampCoord_le {M : ℝ} (hM : 0 ≤ M) (z : ℝ) : |clampCoord M z| ≤ M := by
  unfold clampCoord; rw [abs_le]
  exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩

private lemma abs_sub_clampCoord_le {M : ℝ} (hM : 0 ≤ M) (z : ℝ) :
    |z - clampCoord M z| ≤ max (|z| - M) 0 := by
  unfold clampCoord
  rcases lt_trichotomy z (-M) with hz1 | rfl | hz2
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), abs_of_neg (by linarith),
      abs_of_neg (by linarith), max_eq_left (by linarith)]
    linarith
  · rw [min_eq_left (by linarith), max_self, sub_self, abs_zero, abs_neg, abs_of_nonneg hM,
      sub_self, max_self]
  · rcases le_or_gt z M with hz3 | hz4
    · rw [min_eq_left hz3, max_eq_left (by linarith), sub_self, abs_zero]
      exact le_max_right _ _
    · rw [min_eq_right hz4.le, max_eq_left (by linarith), abs_of_pos (sub_pos.mpr hz4),
        abs_of_pos (hM.trans_lt hz4), max_eq_left (by linarith)]

private lemma tendsto_integral_tailHinge_real {ξ : Measure ℝ}
    (hξ : Integrable id ξ) :
    Tendsto (fun M : ℕ ↦ ∫ z, max (|z| - (M : ℝ)) 0 ∂ξ) atTop (𝓝 0) := by
  have hlim : ∀ z : ℝ, Tendsto (fun M : ℕ ↦ max (|z| - (M : ℝ)) 0) atTop (𝓝 0) := fun z ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge |z|
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun M hM ↦ ?_⟩)
    exact (max_eq_right (sub_nonpos.mpr (hN.trans (Nat.cast_le.mpr hM)))).symm
  simpa using tendsto_integral_of_dominated_convergence (fun z : ℝ ↦ |z|)
    (fun M ↦ (by fun_prop : Continuous fun z : ℝ ↦ max (|z| - (M : ℝ)) 0).aestronglyMeasurable)
    hξ.abs
    (fun M ↦ ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (abs_nonneg z))
    (ae_of_all _ hlim)

private lemma setIntegral_fst_eq_snd_of_forall_boundedContinuous_mul_eq_zero
    {π : Measure (ℝ × ℝ)}
    (hfst_int : Integrable (Prod.fst : ℝ × ℝ → ℝ) π)
    (hsnd_int : Integrable (Prod.snd : ℝ × ℝ → ℝ) π)
    (hmart : ∀ h : ℝ →ᵇ ℝ, ∫ p, h p.1 * (p.2 - p.1) ∂π = 0)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ p in s ×ˢ Set.univ, p.2 ∂π = ∫ x in s, x ∂π.fst := by
  let posPart : ℝ × ℝ → ℝ := fun p ↦ max (p.2 - p.1) 0
  let negPart : ℝ × ℝ → ℝ := fun p ↦ max (p.1 - p.2) 0
  have hdiff_int : Integrable (fun p : ℝ × ℝ ↦ p.2 - p.1) π := hsnd_int.sub hfst_int
  have hpos_int : Integrable posPart π := hdiff_int.pos_part
  have hneg_int : Integrable negPart π := hdiff_int.neg.pos_part.congr
    (ae_of_all _ fun p ↦ by dsimp only [negPart, Pi.neg_apply]; rw [neg_sub])
  let ν₁ : Measure ℝ := (π.withDensity fun p ↦ ENNReal.ofReal (posPart p)).map Prod.fst
  let ν₂ : Measure ℝ := (π.withDensity fun p ↦ ENNReal.ofReal (negPart p)).map Prod.fst
  have : IsFiniteMeasure (π.withDensity fun p ↦ ENNReal.ofReal (posPart p)) :=
    isFiniteMeasure_withDensity_ofReal hpos_int.hasFiniteIntegral
  have : IsFiniteMeasure (π.withDensity fun p ↦ ENNReal.ofReal (negPart p)) :=
    isFiniteMeasure_withDensity_ofReal hneg_int.hasFiniteIntegral
  have : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map _ Prod.fst
  have : IsFiniteMeasure ν₂ := Measure.isFiniteMeasure_map _ Prod.fst
  have h_wd_int : ∀ (g : ℝ × ℝ → ℝ) (hg_cont : Continuous g) (hg_nn : ∀ p, 0 ≤ g p) (h : ℝ →ᵇ ℝ),
      ∫ x, h x ∂((π.withDensity fun p ↦ ENNReal.ofReal (g p)).map Prod.fst) =
        ∫ p, h p.1 * g p ∂π := fun g hg_cont hg_nn h ↦ by
    rw [integral_map measurable_fst.aemeasurable h.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hg_cont.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hg_nn p), smul_eq_mul, mul_comm])
  have hsplit : (fun p : ℝ × ℝ ↦ p.2 - p.1) = fun p ↦ posPart p - negPart p := by
    ext p; dsimp only [posPart, negPart]
    rcases le_total p.1 p.2 with h12 | h21
    · rw [max_eq_left (sub_nonneg.mpr h12), max_eq_right (sub_nonpos.mpr h12)]; ring
    · rw [max_eq_right (sub_nonpos.mpr h21), max_eq_left (sub_nonneg.mpr h21)]; ring
  have hν_eq : ν₁ = ν₂ := ext_of_forall_integral_eq_of_IsFiniteMeasure fun h ↦ by
    have hmul_pos : Integrable (fun p : ℝ × ℝ ↦ h p.1 * posPart p) π :=
      (hpos_int.bdd_mul (h.continuous.comp continuous_fst).aestronglyMeasurable
        (ae_of_all _ fun p ↦ h.norm_coe_le_norm p.1)).congr (ae_of_all _ fun _ ↦ rfl)
    have hmul_neg : Integrable (fun p : ℝ × ℝ ↦ h p.1 * negPart p) π :=
      (hneg_int.bdd_mul (h.continuous.comp continuous_fst).aestronglyMeasurable
        (ae_of_all _ fun p ↦ h.norm_coe_le_norm p.1)).congr (ae_of_all _ fun _ ↦ rfl)
    rw [h_wd_int posPart (by dsimp only [posPart]; fun_prop) (fun _ ↦ le_max_right _ _) h,
      h_wd_int negPart (by dsimp only [negPart]; fun_prop) (fun _ ↦ le_max_right _ _) h,
      ← sub_eq_zero, ← integral_sub hmul_pos hmul_neg, ← hmart h]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      simpa only [mul_sub] using congrArg (h p.1 * ·) (congrFun hsplit p).symm)
  have hset_eq : ν₁ s = ν₂ s := congrArg (fun m : Measure ℝ ↦ m s) hν_eq
  have hlint_eq : ∀ (g : ℝ × ℝ → ℝ) (hg_nn : ∀ p, 0 ≤ g p) (hg_int : Integrable g π),
      ((π.withDensity fun p ↦ ENNReal.ofReal (g p)).map Prod.fst) s =
        ENNReal.ofReal (∫ p in Prod.fst ⁻¹' s, g p ∂π) := fun g hg_nn hg_int ↦ by
    rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
      ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ fun _ ↦ hg_nn _)]
  rw [hlint_eq posPart (fun _ ↦ le_max_right _ _) hpos_int,
    hlint_eq negPart (fun _ ↦ le_max_right _ _) hneg_int] at hset_eq
  have heq_real := congrArg ENNReal.toReal hset_eq
  have hs_prod : MeasurableSet (Prod.fst ⁻¹' s : Set (ℝ × ℝ)) := measurable_fst hs
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg hs_prod fun _ _ ↦ le_max_right _ _),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs_prod fun _ _ ↦ le_max_right _ _)] at heq_real
  have hsub_eq : ∫ p in Prod.fst ⁻¹' s, (p.2 - p.1) ∂π = 0 := by
    rw [hsplit, integral_sub hpos_int.integrableOn hneg_int.integrableOn, heq_real, sub_self]
  rw [integral_sub hsnd_int.integrableOn hfst_int.integrableOn] at hsub_eq
  have hpre_eq : (Prod.fst ⁻¹' s : Set (ℝ × ℝ)) = s ×ˢ Set.univ := by ext p; simp
  have hfst_map : ∫ x in s, x ∂π.fst = ∫ p in Prod.fst ⁻¹' s, p.1 ∂π := by
    rw [Measure.fst]
    exact (setIntegral_map hs measurable_id.aestronglyMeasurable measurable_fst.aemeasurable).trans
      rfl
  rw [hfst_map, ← hpre_eq]
  exact sub_eq_zero.mp hsub_eq


private lemma abs_integral_mul_sub_le_of_sep {L : ℕ} {cn : Fin L → ℝ × ℝ → ℝ}
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ_int : Integrable id μ) (hν_int : Integrable id ν)
    {M n : ℕ} {R α εn αn : ℝ}
    (hcn_cont : ∀ l : Fin L, Continuous (cn l))
    (hcn_bdd : ∀ (l : Fin L) (p : ℝ × ℝ), cn l p ≤ (M : ℝ) + (n : ℝ))
    (hα_pos : 0 < α) (hεn_nn : 0 ≤ εn) (hεn_le : εn ≤ α / 2)
    (hεn_def : εn = ((M : ℝ) + (n : ℝ)) * ((∫ x, outerCutoff R x ∂μ) + (∫ y, outerCutoff R y ∂ν)))
    (htail_le : 2 * (∫ x, |x| * outerCutoff R x ∂μ) +
      2 * (∫ y, |y| * outerCutoff R y ∂ν) ≤ 1 / ((n : ℝ) + 1) ^ 2)
    (hαn_def : αn = α + (n : ℝ) - εn) (hαn_pos : 0 < αn)
    {Φ : StrongDual ℝ (Fin L → C(boxSet R, ℝ))} {u₀ : ℝ}
    (hU : ∀ v ∈ boxNegOpenCone L R, Φ v < u₀)
    (hS : ∀ w ∈ boxDualGapSet cn μ ν (α + (n : ℝ)) R, u₀ ≤ Φ w)
    (hPn_pos : 0 < ∑ l : Fin L, ∫ p, cn l p ∂(rieszTupleOfFunctional Φ u₀ hU l))
    (l₀ : Fin L) (h : ℝ →ᵇ ℝ) :
    let γR := rieszTupleOfFunctional Φ u₀ hU
    let Pn := ∑ l : Fin L, ∫ p, cn l p ∂(γR l)
    let lam := Pn / αn
    |∫ p, h p.1 * (p.2 - p.1) ∂((ENNReal.ofReal lam)⁻¹ • γR l₀)| ≤
      2 * ‖h‖ * (α + (n : ℝ)) / (α * ((n : ℝ) + 1) ^ 2) := by
  intro γR Pn lam
  have hγR_fin : ∀ l : Fin L, IsFiniteMeasure (γR l) :=
    rieszTupleOfFunctional_isFiniteMeasure Φ u₀ hU
  have hlam_pos : 0 < lam := div_pos hPn_pos hαn_pos
  rcases eq_or_lt_of_le (norm_nonneg h) with h0 | hh_pos
  · have hzero : ∀ x : ℝ, h x = 0 := fun x ↦ by
      have h1 := h.norm_coe_le_norm x
      rw [← h0, Real.norm_eq_abs, abs_nonpos_iff] at h1; exact h1
    simp only [hzero, zero_mul, integral_zero, abs_zero]; positivity
  · have hdir : ∀ (s : ℝ), |s| = 1 →
        s * ∫ p, h p.1 * (p.2 - p.1) ∂((ENNReal.ofReal lam)⁻¹ • γR l₀) ≤
          2 * ‖h‖ * (α + (n : ℝ)) / (α * ((n : ℝ) + 1) ^ 2) := by
      intro s hs_abs
      let t : ℝ := s * (α / 2) * ((n : ℝ) + 1) ^ 2 / ‖h‖
      have ht_abs : |t| = (α / 2) * ((n : ℝ) + 1) ^ 2 / ‖h‖ := by
        dsimp only [t]
        rw [abs_div, abs_mul, abs_mul, hs_abs, one_mul,
          abs_of_pos (half_pos hα_pos), abs_of_pos (by positivity), abs_of_pos hh_pos]
      let θ : Fin L → ℝ → ℝ := Pi.single (M := fun _ ↦ ℝ → ℝ) l₀ (fun x ↦ t * h x)
      let φ : ℝ → ℝ := fun x ↦
        ((M : ℝ) + (n : ℝ)) * outerCutoff R x + |t| * ‖h‖ * (2 * |x| * outerCutoff R x)
      let ψ : ℝ → ℝ := fun y ↦
        ((M : ℝ) + (n : ℝ)) * outerCutoff R y + |t| * ‖h‖ * (2 * |y| * outerCutoff R y)
      have habs_outer : ∀ (ξ : Measure ℝ) [IsFiniteMeasure ξ], Integrable id ξ →
          Integrable (fun x : ℝ ↦ 2 * |x| * outerCutoff R x) ξ := fun ξ _ hξ ↦
        ((hξ.abs.bdd_mul (continuous_outerCutoff R).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (outerCutoff_nonneg R x)]
            exact outerCutoff_le_one R x)).const_mul 2).congr
          (ae_of_all _ fun x ↦ by dsimp; ring)
      have h2abs_μ := habs_outer μ hμ_int
      have h2abs_ν := habs_outer ν hν_int
      have hφ_int : Integrable φ μ :=
        ((integrable_outerCutoff R μ).const_mul _).add (h2abs_μ.const_mul _)
      have hψ_int : Integrable ψ ν :=
        ((integrable_outerCutoff R ν).const_mul _).add (h2abs_ν.const_mul _)
      have hφ_cont : Continuous φ := by
        have := continuous_outerCutoff R; fun_prop
      have hψ_cont : Continuous ψ := by
        have := continuous_outerCutoff R; fun_prop
      have hθ_cont : ∀ l : Fin L, Continuous (θ l) := fun l ↦ by
        by_cases hll : l = l₀
        · subst hll; simp only [θ, Pi.single_eq_same]; exact continuous_const.mul h.continuous
        · simp only [θ, Pi.single_eq_of_ne hll]; exact continuous_const
      have hmem : (fun l : Fin L ↦
          (⟨fun p : boxSet R ↦ cn l p.1 - φ p.1.1 - ψ p.1.2 - θ l p.1.1 * (p.1.2 - p.1.1),
            by have := hcn_cont l; have := hθ_cont l; fun_prop⟩ : C(boxSet R, ℝ))) ∈
          boxDualGapSet cn μ ν (α + (n : ℝ)) R := by
        refine ⟨φ, ψ, θ, hφ_cont, hφ_int, hψ_cont, hψ_int, fun l ↦ ?_, ?_, fun l p hp ↦ ?_,
          fun l p ↦ rfl⟩
        · by_cases hll : l = l₀
          · subst hll; refine ⟨hθ_cont l, isBounded_iff_forall_norm_le.mpr ⟨|t| * ‖h‖, ?_⟩⟩
            rintro _ ⟨x, rfl⟩
            simp only [θ, Pi.single_eq_same, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (h.norm_coe_le_norm x) (abs_nonneg t)
          · refine ⟨hθ_cont l, isBounded_iff_forall_norm_le.mpr ⟨0, ?_⟩⟩
            rintro _ ⟨x, rfl⟩; simp [θ, Pi.single_eq_of_ne hll]
        · dsimp only [φ, ψ]
          rw [integral_add ((integrable_outerCutoff R μ).const_mul _) (h2abs_μ.const_mul _),
            integral_add ((integrable_outerCutoff R ν).const_mul _) (h2abs_ν.const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
          have h2_eq : ∀ ξ : Measure ℝ,
              (∫ x : ℝ, 2 * |x| * outerCutoff R x ∂ξ) = 2 * ∫ x : ℝ, |x| * outerCutoff R x ∂ξ :=
            fun ξ ↦ by
              rw [← integral_const_mul]
              exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
          rw [h2_eq μ, h2_eq ν]
          have hprod_le : |t| * ‖h‖ * (2 * ∫ x, |x| * outerCutoff R x ∂μ +
              2 * ∫ y, |y| * outerCutoff R y ∂ν) ≤ α / 2 := by
            have h1 : |t| * ‖h‖ = (α / 2) * ((n : ℝ) + 1) ^ 2 := by
              rw [ht_abs]; field_simp [hh_pos.ne']
            calc |t| * ‖h‖ * (2 * ∫ x, |x| * outerCutoff R x ∂μ +
                  2 * ∫ y, |y| * outerCutoff R y ∂ν)
                ≤ ((α / 2) * ((n : ℝ) + 1) ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
                  rw [h1]; exact mul_le_mul_of_nonneg_left htail_le (by positivity)
              _ = α / 2 := by field_simp [show ((n : ℝ) + 1) ^ 2 ≠ 0 by positivity]
          linarith
        · have hθ_bound : |θ l p.1 * (p.2 - p.1)| ≤
              |t| * ‖h‖ * (2 * |p.1| * outerCutoff R p.1 + 2 * |p.2| * outerCutoff R p.2) := by
            dsimp only [θ]
            by_cases hll : l = l₀
            · subst hll; rw [Pi.single_eq_same, abs_mul, abs_mul]
              have hdiff_le : |p.2 - p.1| ≤
                  2 * |p.1| * outerCutoff R p.1 + 2 * |p.2| * outerCutoff R p.2 := by
                rcases le_or_gt |p.1| R with hx_le | hx_gt
                · have hy_gt : R < |p.2| := by
                    by_contra hle; push Not at hle
                    exact hp ⟨abs_le.mp hx_le, abs_le.mp hle⟩
                  rw [outerCutoff_eq_one_of_le hy_gt.le]
                  have hsub : |p.2 - p.1| ≤ 2 * |p.2| := (abs_sub _ _).trans (by linarith)
                  nlinarith [abs_nonneg p.1, outerCutoff_nonneg R p.1]
                · rw [outerCutoff_eq_one_of_le hx_gt.le]
                  rcases le_or_gt |p.2| R with hy_le | hy_gt
                  · have hsub : |p.2 - p.1| ≤ 2 * |p.1| := (abs_sub _ _).trans (by linarith)
                    nlinarith [abs_nonneg p.2, outerCutoff_nonneg R p.2]
                  · rw [outerCutoff_eq_one_of_le hy_gt.le]
                    have hsub : |p.2 - p.1| ≤ |p.2| + |p.1| := abs_sub _ _
                    linarith [abs_nonneg p.1, abs_nonneg p.2]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm p.1) (abs_nonneg t))
                hdiff_le (abs_nonneg _) (by positivity)
            · rw [Pi.single_eq_of_ne hll, Pi.zero_apply, zero_mul, abs_zero]
              have h1 := outerCutoff_nonneg R p.1
              have h2 := outerCutoff_nonneg R p.2
              positivity
          have h0 := le_outerCutoff_add_of_not_mem_boxSet
            (by positivity : 0 ≤ (M : ℝ) + (n : ℝ)) (hcn_bdd l p) hp
          dsimp only [φ, ψ]
          linarith [neg_abs_le (θ l p.1 * (p.2 - p.1))]
      have hineq := rieszTupleOfFunctional_sep_ineq Φ u₀ hU (hS _ hmem) hcn_cont
        hφ_cont hψ_cont hθ_cont (fun _ _ ↦ rfl)
      have hterm_le : ∀ l : Fin L,
          (∫ p, cn l p ∂(γR l)) - (∫ x, φ x ∂(γR l).fst) - (∫ y, ψ y ∂(γR l).snd) -
          (∫ p, θ l p.1 * (p.2 - p.1) ∂(γR l)) ≤
          (∫ p, cn l p ∂(γR l)) -
          (if l = l₀ then t * ∫ p, h p.1 * (p.2 - p.1) ∂(γR l₀) else 0) := fun l ↦ by
        have hφ_nn : 0 ≤ ∫ x, φ x ∂(γR l).fst := integral_nonneg fun x ↦ by
          have := outerCutoff_nonneg R x; positivity
        have hψ_nn : 0 ≤ ∫ y, ψ y ∂(γR l).snd := integral_nonneg fun y ↦ by
          have := outerCutoff_nonneg R y; positivity
        by_cases hll : l = l₀
        · subst hll; simp only [↓reduceIte]
          have hθ_eq : ∫ p, θ l p.1 * (p.2 - p.1) ∂(γR l) =
              t * ∫ p, h p.1 * (p.2 - p.1) ∂(γR l) := by
            rw [← integral_const_mul]
            refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
            dsimp only [θ]; rw [Pi.single_eq_same]; ring
          rw [hθ_eq]; linarith
        · simp only [hll, ↓reduceIte]
          have hθ_eq : ∫ p, θ l p.1 * (p.2 - p.1) ∂(γR l) = 0 := by
            have : (fun p : ℝ × ℝ ↦ θ l p.1 * (p.2 - p.1)) = 0 := by
              ext p; dsimp only [θ]
              rw [Pi.single_eq_of_ne hll, Pi.zero_apply, zero_mul, Pi.zero_apply]
            simp [this]
          rw [hθ_eq]; linarith
      have hsum_le : t * ∫ p, h p.1 * (p.2 - p.1) ∂(γR l₀) ≤ Pn := by
        have h0 := hineq.trans (Finset.sum_le_sum fun l _ ↦ hterm_le l)
        simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte] at h0
        linarith
      have hdiv : t * ∫ p, h p.1 * (p.2 - p.1) ∂((ENNReal.ofReal lam)⁻¹ • γR l₀) ≤ αn := by
        have heq_γn : ∫ p, h p.1 * (p.2 - p.1) ∂((ENNReal.ofReal lam)⁻¹ • γR l₀) =
            lam⁻¹ * ∫ p, h p.1 * (p.2 - p.1) ∂(γR l₀) := by
          rw [integral_smul_measure, ENNReal.toReal_inv,
            ENNReal.toReal_ofReal hlam_pos.le, smul_eq_mul]
        rw [heq_γn, show t * (lam⁻¹ * ∫ p, h p.1 * (p.2 - p.1) ∂(γR l₀)) =
          lam⁻¹ * (t * ∫ p, h p.1 * (p.2 - p.1) ∂(γR l₀)) by ring]
        calc lam⁻¹ * (t * ∫ p, h p.1 * (p.2 - p.1) ∂(γR l₀))
            ≤ lam⁻¹ * Pn := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hlam_pos.le)
          _ = αn := by
              dsimp only [lam]
              rw [inv_div, div_mul_cancel₀ _ hPn_pos.ne']
      have hc_pos : 0 < (α / 2) * ((n : ℝ) + 1) ^ 2 / ‖h‖ := by positivity
      have hmul : ((α / 2) * ((n : ℝ) + 1) ^ 2 / ‖h‖) *
          (s * ∫ p, h p.1 * (p.2 - p.1) ∂((ENNReal.ofReal lam)⁻¹ • γR l₀)) ≤ α + (n : ℝ) := by
        rw [show ((α / 2) * ((n : ℝ) + 1) ^ 2 / ‖h‖) *
            (s * ∫ p, h p.1 * (p.2 - p.1) ∂((ENNReal.ofReal lam)⁻¹ • γR l₀)) =
            t * ∫ p, h p.1 * (p.2 - p.1) ∂((ENNReal.ofReal lam)⁻¹ • γR l₀) by
              dsimp only [t]; ring]
        linarith
      rw [← le_div_iff₀' hc_pos] at hmul
      convert hmul using 1
      field_simp [hα_pos.ne', show ((n : ℝ) + 1) ^ 2 ≠ 0 by positivity, hh_pos.ne']
    rw [abs_le]
    exact ⟨by linarith [hdir (-1) (by norm_num)], by linarith [hdir 1 (by norm_num)]⟩

/-- For bounded nonnegative continuous cost vectors `0 ≤ c l p ≤ M` and any
`0 < α < \overline{D}_c`, Hahn–Banach separation on compact boxes `[-R, R]^2` combined with
Riesz–Markov–Kakutani produces a sequence of finite measure tuples `(γn n l)_{l : Fin L}` with
sub-marginals `≤ μ, ν`, total mass `≤ 1`, shifted payoff `α + n - εn`, and `O((n + 1)⁻²)`
martingale defect. -/
theorem exists_approx_martingale_plan_of_bounded {L : ℕ} [NeZero L]
    {c : Fin L → ℝ × ℝ → ℝ} {μ ν : Measure ℝ} {M α : ℝ}
    (hc : ∀ l : Fin L, Continuous (c l)) (hμν : ConvexOrder μ ν)
    (hc_nn : ∀ (l : Fin L) (p : ℝ × ℝ), 0 ≤ c l p)
    (hc_bdd : ∀ (l : Fin L) (p : ℝ × ℝ), c l p ≤ M) (_hM : 0 ≤ M)
    (hα_pos : 0 < α) (hα_lt : α < relaxedDualValue c μ ν) :
    ∃ (γn : ℕ → Fin L → Measure (ℝ × ℝ)) (εn : ℕ → ℝ),
      (∀ n : ℕ, 0 ≤ εn n) ∧
      (∀ n : ℕ, εn n ≤ α / 2) ∧
      (∀ n : ℕ, εn n ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ (n : ℕ) (l : Fin L), IsFiniteMeasure (γn n l)) ∧
      (∀ n : ℕ, ∑ l : Fin L, (γn n l).fst ≤ μ) ∧
      (∀ n : ℕ, ∑ l : Fin L, (γn n l).snd ≤ ν) ∧
      (∀ n : ℕ, ∑ l : Fin L, ((γn n l) Set.univ).toReal ≤ 1) ∧
      (∀ n : ℕ, ∑ l : Fin L, ∫ p, (c l p + (n : ℝ)) ∂(γn n l) = α + (n : ℝ) - εn n) ∧
      (∀ (n : ℕ) (l₀ : Fin L) (h : ℝ →ᵇ ℝ),
        |∫ p, h p.1 * (p.2 - p.1) ∂(γn n l₀)| ≤
          2 * ‖h‖ * (α + (n : ℝ)) / (α * ((n : ℝ) + 1) ^ 2)) := by
  have hμ_prob : IsProbabilityMeasure μ := hμν.hasFiniteFirstMoment_left.isProbabilityMeasure
  have hν_prob : IsProbabilityMeasure ν := hμν.hasFiniteFirstMoment_right.isProbabilityMeasure
  have hμ_int : Integrable id μ := hμν.hasFiniteFirstMoment_left.integrable_id
  have hν_int : Integrable id ν := hμν.hasFiniteFirstMoment_right.integrable_id
  obtain ⟨M₀, hM₀_ge⟩ := exists_nat_ge M
  have hc_bdd₀ : ∀ (l : Fin L) (p : ℝ × ℝ), c l p ≤ (M₀ : ℝ) := fun l p ↦
    (hc_bdd l p).trans hM₀_ge
  have hdom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
      ∀ x y : ℝ, ∑ l : Fin L, |c l (x, y)| ≤ v x + w y :=
    ⟨fun _ ↦ (L : ℝ) * (M₀ : ℝ), 0, continuous_const, continuous_const,
      integrable_const _, integrable_zero _ _ _, fun x y ↦ by
        calc ∑ l : Fin L, |c l (x, y)|
            = ∑ l : Fin L, c l (x, y) :=
              Finset.sum_congr rfl fun l _ ↦ abs_of_nonneg (hc_nn l (x, y))
          _ ≤ ∑ _ : Fin L, (M₀ : ℝ) := Finset.sum_le_sum fun l _ ↦ hc_bdd₀ l (x, y)
          _ = (L : ℝ) * (M₀ : ℝ) + (0 : ℝ → ℝ) y := by simp⟩
  have hstep : ∀ n : ℕ, ∃ (γn : Fin L → Measure (ℝ × ℝ)) (εn : ℝ),
      0 ≤ εn ∧ εn ≤ α / 2 ∧ εn ≤ 1 / ((n : ℝ) + 1) ∧
      (∀ l : Fin L, IsFiniteMeasure (γn l)) ∧
      (∑ l : Fin L, (γn l).fst ≤ μ) ∧
      (∑ l : Fin L, (γn l).snd ≤ ν) ∧
      (∑ l : Fin L, ((γn l) Set.univ).toReal ≤ 1) ∧
      (∑ l : Fin L, ∫ p, (c l p + (n : ℝ)) ∂(γn l) = α + (n : ℝ) - εn) ∧
      (∀ (l₀ : Fin L) (h : ℝ →ᵇ ℝ),
        |∫ p, h p.1 * (p.2 - p.1) ∂(γn l₀)| ≤
          2 * ‖h‖ * (α + (n : ℝ)) / (α * ((n : ℝ) + 1) ^ 2)) := by
    intro n
    let cn : Fin L → ℝ × ℝ → ℝ := addMarginalsCost c (fun _ ↦ (n : ℝ)) (fun _ ↦ (0 : ℝ))
    have hcn_cont : ∀ l : Fin L, Continuous (cn l) := fun l ↦
      ((hc l).add continuous_const).add continuous_const
    have hcn_nn : ∀ (l : Fin L) (p : ℝ × ℝ), 0 ≤ cn l p := fun l p ↦ by
      simp only [cn, addMarginalsCost_apply, add_zero]
      linarith [hc_nn l p, Nat.cast_nonneg (α := ℝ) n]
    have hcn_bdd : ∀ (l : Fin L) (p : ℝ × ℝ), cn l p ≤ (M₀ : ℝ) + (n : ℝ) := fun l p ↦ by
      simp only [cn, addMarginalsCost_apply, add_zero]
      linarith [hc_bdd₀ l p]
    have hcn_dom : ∃ v w : ℝ → ℝ, Continuous v ∧ Continuous w ∧ Integrable v μ ∧ Integrable w ν ∧
        ∀ x y : ℝ, ∑ l : Fin L, |cn l (x, y)| ≤ v x + w y :=
      exists_dom_addMarginalsCost continuous_const continuous_const
        (integrable_const _) (integrable_zero _ _ _) hdom
    have hcn_dual : α + (n : ℝ) < relaxedDualValue cn μ ν := by
      have heq := relaxedDualValue_add_marginals hc hμν
        (continuous_const : Continuous fun _ : ℝ ↦ (n : ℝ))
        (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
        (integrable_const (n : ℝ)) (integrable_const (0 : ℝ)) hdom
      simp only [integral_const, probReal_univ, one_smul] at heq
      linarith
    have hlim1 : Tendsto (fun N : ℕ ↦ ((M₀ : ℝ) + (n : ℝ)) *
        ((∫ x, outerCutoff ((N : ℝ) + 1) x ∂μ) + (∫ y, outerCutoff ((N : ℝ) + 1) y ∂ν)))
        atTop (𝓝 0) := by
      simpa using (tendsto_integral_outerCutoff (ξ := μ) |>.add
        (tendsto_integral_outerCutoff (ξ := ν))).const_mul ((M₀ : ℝ) + (n : ℝ))
    have hlim2 : Tendsto (fun N : ℕ ↦
        2 * ∫ x, |x| * outerCutoff ((N : ℝ) + 1) x ∂μ +
        2 * ∫ y, |y| * outerCutoff ((N : ℝ) + 1) y ∂ν) atTop (𝓝 0) := by
      simpa using ((tendsto_integral_abs_mul_outerCutoff hμ_int).const_mul 2).add
        ((tendsto_integral_abs_mul_outerCutoff hν_int).const_mul 2)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim1.eventually
      (gt_mem_nhds (lt_min (half_pos hα_pos) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (hlim2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 2)))
    let N : ℕ := max (max N₁ N₂) 1
    let R : ℝ := (N : ℝ) + 1
    have hR0 : 0 ≤ R := by dsimp only [R]; positivity
    let εn : ℝ := ((M₀ : ℝ) + (n : ℝ)) * ((∫ x, outerCutoff R x ∂μ) + (∫ y, outerCutoff R y ∂ν))
    have hεn_nn : 0 ≤ εn := mul_nonneg (by positivity)
      (add_nonneg (integral_nonneg fun x ↦ outerCutoff_nonneg R x)
        (integral_nonneg fun y ↦ outerCutoff_nonneg R y))
    have hεn_lt := hN₁ N ((le_max_left _ _).trans (le_max_left _ _))
    have hεn_le : εn ≤ α / 2 := (lt_min_iff.mp hεn_lt).1.le
    have hεn_inv : εn ≤ 1 / ((n : ℝ) + 1) := (lt_min_iff.mp hεn_lt).2.le
    have htail_le : 2 * (∫ x, |x| * outerCutoff R x ∂μ) +
        2 * (∫ y, |y| * outerCutoff R y ∂ν) ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
      have h0 := (hN₂ N ((le_max_right _ _).trans (le_max_left _ _))).le
      dsimp only [R]; linarith
    let αn : ℝ := α + (n : ℝ) - εn
    have hαn_pos : 0 < αn := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      dsimp only [αn]; linarith
    obtain ⟨Φ, u₀, hU, hS⟩ := geometric_hahn_banach_open (convex_boxNegOpenCone L R)
      (isOpen_boxNegOpenCone L hR0) (convex_boxDualGapSet cn μ ν (α + (n : ℝ)) R)
      (disjoint_boxNegOpenCone_boxDualGapSet hcn_cont hμν hcn_dom hcn_dual)
    let γR : Fin L → Measure (ℝ × ℝ) := rieszTupleOfFunctional Φ u₀ hU
    have hγR_fin : ∀ l : Fin L, IsFiniteMeasure (γR l) :=
      rieszTupleOfFunctional_isFiniteMeasure Φ u₀ hU
    have hS' : ∀ w ∈ boxDualGapSet cn μ ν
        (αn + ((M₀ : ℝ) + (n : ℝ)) * ((∫ x, outerCutoff R x ∂μ) + (∫ y, outerCutoff R y ∂ν))) R,
        u₀ ≤ Φ w := by
      have heq : αn + ((M₀ : ℝ) + (n : ℝ)) *
          ((∫ x, outerCutoff R x ∂μ) + (∫ y, outerCutoff R y ∂ν)) =
          α + (n : ℝ) := by dsimp only [αn, εn]; ring
      rwa [heq]
    have hdom_pair := fun (f : ℝ →ᵇ ℝ) (hf_nn : ∀ x, 0 ≤ f x) ↦
      marginal_dom_of_sep (by positivity) hαn_pos hcn_cont hcn_bdd hU hS' f hf_nn
    let Pn : ℝ := ∑ l : Fin L, ∫ p, cn l p ∂(γR l)
    have hbase_mem : (fun l : Fin L ↦
        (⟨fun p : boxSet R ↦ cn l p.1 - ((M₀ : ℝ) + (n : ℝ)) * outerCutoff R p.1.1 -
          ((M₀ : ℝ) + (n : ℝ)) * outerCutoff R p.1.2,
          (((hcn_cont l).comp continuous_subtype_val).sub
            ((continuous_const.mul (continuous_outerCutoff R)).comp
              (continuous_fst.comp continuous_subtype_val))).sub
            ((continuous_const.mul (continuous_outerCutoff R)).comp
              (continuous_snd.comp continuous_subtype_val))⟩ : C(boxSet R, ℝ))) ∈
        boxDualGapSet cn μ ν (α + (n : ℝ)) R := by
      refine ⟨fun x ↦ ((M₀ : ℝ) + (n : ℝ)) * outerCutoff R x,
        fun y ↦ ((M₀ : ℝ) + (n : ℝ)) * outerCutoff R y, fun _ _ ↦ 0,
        continuous_const.mul (continuous_outerCutoff R), (integrable_outerCutoff R μ).const_mul _,
        continuous_const.mul (continuous_outerCutoff R), (integrable_outerCutoff R ν).const_mul _,
        fun _ ↦ ⟨continuous_const, isBounded_iff_forall_norm_le.mpr
          ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩⟩, ?_, fun l p hp ↦ ?_, fun l p ↦ by simp⟩
      · rw [integral_const_mul, integral_const_mul, ← mul_add]
        dsimp only [εn] at hεn_le; linarith
      · simp only [zero_mul, add_zero]
        exact le_outerCutoff_add_of_not_mem_boxSet
          (by positivity : 0 ≤ (M₀ : ℝ) + (n : ℝ)) (hcn_bdd l p) hp
    have hu₀_le_Pn : u₀ ≤ Pn := by
      have hsep := rieszTupleOfFunctional_sep_le Φ u₀ hU (hS _ hbase_mem)
        (φ := fun x ↦ ((M₀ : ℝ) + (n : ℝ)) * outerCutoff R x)
        (ψ := fun y ↦ ((M₀ : ℝ) + (n : ℝ)) * outerCutoff R y)
        (θ := fun _ _ ↦ 0) hcn_cont
        (continuous_const.mul (continuous_outerCutoff R))
        (continuous_const.mul (continuous_outerCutoff R))
        (fun _ ↦ continuous_const) (fun _ _ ↦ by simp)
      refine hsep.trans (Finset.sum_le_sum fun l _ ↦ ?_)
      have h1 : 0 ≤ ∫ x, ((M₀ : ℝ) + (n : ℝ)) * outerCutoff R x ∂(γR l).fst :=
        integral_nonneg fun x ↦ mul_nonneg (by positivity) (outerCutoff_nonneg R x)
      have h2 : 0 ≤ ∫ y, ((M₀ : ℝ) + (n : ℝ)) * outerCutoff R y ∂(γR l).snd :=
        integral_nonneg fun y ↦ mul_nonneg (by positivity) (outerCutoff_nonneg R y)
      simp only [zero_mul, integral_zero]
      linarith
    have hPn_pos : 0 < Pn := by
      rcases lt_or_ge 0 u₀ with hu₀_pos | hu₀_le
      · exact hu₀_pos.trans_le hu₀_le_Pn
      · let oneVec : Fin L → C(boxSet R, ℝ) := fun _ ↦ 1
        have hneg : Φ ((-1 : ℝ) • oneVec) < u₀ := hU ((-1 : ℝ) • oneVec) (fun _ _ ↦ by
          simp [oneVec])
        rw [map_smul, smul_eq_mul, neg_one_mul] at hneg
        have hone_eq : Φ oneVec = ∑ l : Fin L, ((γR l) Set.univ).toReal := by
          have hsum_single : Φ oneVec =
              ∑ l : Fin L, Φ (Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l (oneVec l)) := by
            conv_lhs => rw [← Finset.univ_sum_single oneVec]
            exact map_sum Φ _ _
          rw [hsum_single]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have : IsFiniteMeasure (γR l) := hγR_fin l
          have hsingle : Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l (oneVec l) =
              Pi.single (M := fun _ ↦ C(boxSet R, ℝ)) l
                (⟨fun _ : boxSet R ↦ (1 : ℝ), continuous_const⟩ : C(boxSet R, ℝ)) := by
            congr 1
          rw [hsingle, ← integral_rieszTupleOfFunctional Φ u₀ hU l continuous_const,
            integral_const, smul_eq_mul, mul_one, Measure.real_def]
        have h1 := (hdom_pair 1 (fun _ ↦ zero_le_one)).1
        simp only [FunLike.coe_one, Pi.one_apply] at h1
        have h1_lhs : ∑ l : Fin L, ∫ _ : ℝ, (1 : ℝ) ∂(γR l).fst =
            ∑ l : Fin L, ((γR l) Set.univ).toReal := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have : IsFiniteMeasure (γR l) := hγR_fin l
          rw [integral_const, Measure.real_def, Measure.fst_apply MeasurableSet.univ,
            Set.preimage_univ, smul_eq_mul, mul_one]
        rw [h1_lhs, integral_const, probReal_univ, one_smul, mul_one] at h1
        have hmR_pos : 0 < ∑ l : Fin L, ((γR l) Set.univ).toReal := by linarith
        exact (div_pos_iff_of_pos_right hαn_pos).mp (hmR_pos.trans_le h1)
    let lam : ℝ := Pn / αn
    have hlam_pos : 0 < lam := div_pos hPn_pos hαn_pos
    let γn : Fin L → Measure (ℝ × ℝ) := fun l ↦ (ENNReal.ofReal lam)⁻¹ • γR l
    have hγn_fin : ∀ l : Fin L, IsFiniteMeasure (γn l) := fun l ↦ by
      have : IsFiniteMeasure (γR l) := hγR_fin l
      exact ⟨by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr
          (ENNReal.ofReal_pos.mpr hlam_pos).ne').lt_top (measure_lt_top _ _)⟩
    have hγn_fst_le : ∑ l : Fin L, (γn l).fst ≤ μ := by
      refine measure_le_of_forall_boundedContinuous_nonneg_integral_le fun f hf_nn ↦ ?_
      rw [integral_finsetSum_measure fun l _ ↦ by
        have : IsFiniteMeasure (γn l) := hγn_fin l
        have : IsFiniteMeasure (γn l).fst := Measure.isFiniteMeasure_map _ Prod.fst
        exact f.integrable _]
      have hterm : ∀ l : Fin L, ∫ x, f x ∂(γn l).fst = lam⁻¹ * ∫ x, f x ∂(γR l).fst := fun l ↦ by
        dsimp only [γn]
        rw [Measure.fst, Measure.map_smul, integral_smul_measure, ENNReal.toReal_inv,
          ENNReal.toReal_ofReal hlam_pos.le, smul_eq_mul]
        · rfl
        · exact measurable_fst.aemeasurable
      simp_rw [hterm, ← Finset.mul_sum]
      calc lam⁻¹ * ∑ l : Fin L, ∫ x, f x ∂(γR l).fst
          ≤ lam⁻¹ * (lam * ∫ x, f x ∂μ) :=
            mul_le_mul_of_nonneg_left (hdom_pair f hf_nn).1 (inv_nonneg.mpr hlam_pos.le)
        _ = ∫ x, f x ∂μ := inv_mul_cancel_left₀ hlam_pos.ne' _
    have hγn_snd_le : ∑ l : Fin L, (γn l).snd ≤ ν := by
      refine measure_le_of_forall_boundedContinuous_nonneg_integral_le fun g hg_nn ↦ ?_
      rw [integral_finsetSum_measure fun l _ ↦ by
        have : IsFiniteMeasure (γn l) := hγn_fin l
        have : IsFiniteMeasure (γn l).snd := Measure.isFiniteMeasure_map _ Prod.snd
        exact g.integrable _]
      have hterm : ∀ l : Fin L, ∫ y, g y ∂(γn l).snd = lam⁻¹ * ∫ y, g y ∂(γR l).snd := fun l ↦ by
        dsimp only [γn]
        rw [Measure.snd, Measure.map_smul, integral_smul_measure, ENNReal.toReal_inv,
          ENNReal.toReal_ofReal hlam_pos.le, smul_eq_mul]
        · rfl
        · exact measurable_snd.aemeasurable
      simp_rw [hterm, ← Finset.mul_sum]
      calc lam⁻¹ * ∑ l : Fin L, ∫ y, g y ∂(γR l).snd
          ≤ lam⁻¹ * (lam * ∫ y, g y ∂ν) :=
            mul_le_mul_of_nonneg_left (hdom_pair g hg_nn).2 (inv_nonneg.mpr hlam_pos.le)
        _ = ∫ y, g y ∂ν := inv_mul_cancel_left₀ hlam_pos.ne' _
    have hγn_mass : ∑ l : Fin L, ((γn l) Set.univ).toReal ≤ 1 := by
      have hle_univ := Measure.le_iff.mp hγn_fst_le Set.univ MeasurableSet.univ
      have hsum_univ : (∑ l : Fin L, (γn l).fst) Set.univ = ∑ l : Fin L, (γn l).fst Set.univ := by
        refine Finset.induction_on Finset.univ (by simp) fun l s hls ih ↦ ?_
        simp [Finset.sum_insert hls, ih]
      rw [hsum_univ, measure_univ] at hle_univ
      rw [← ENNReal.toReal_sum fun l _ ↦ by
        have : IsFiniteMeasure (γn l) := hγn_fin l; exact measure_ne_top _ _]
      have hfst_eq : ∀ l : Fin L, (γn l) Set.univ = (γn l).fst Set.univ := fun l ↦ by
        rw [Measure.fst_apply MeasurableSet.univ, Set.preimage_univ]
      simp_rw [hfst_eq]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top hle_univ).trans_eq ENNReal.toReal_one
    have hγn_payoff : ∑ l : Fin L, ∫ p, (c l p + (n : ℝ)) ∂(γn l) = α + (n : ℝ) - εn := by
      have hterm : ∀ l : Fin L,
          ∫ p, (c l p + (n : ℝ)) ∂(γn l) = lam⁻¹ * ∫ p, cn l p ∂(γR l) := fun l ↦ by
        dsimp only [γn, cn]
        simp only [addMarginalsCost_apply, add_zero]
        rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hlam_pos.le,
          smul_eq_mul]
      simp_rw [hterm, ← Finset.mul_sum]
      change lam⁻¹ * Pn = αn
      dsimp only [lam]; field_simp [hPn_pos.ne', hαn_pos.ne']
    have hγn_mart : ∀ (l₀ : Fin L) (h : ℝ →ᵇ ℝ),
        |∫ p, h p.1 * (p.2 - p.1) ∂(γn l₀)| ≤
          2 * ‖h‖ * (α + (n : ℝ)) / (α * ((n : ℝ) + 1) ^ 2) :=
      abs_integral_mul_sub_le_of_sep hμ_int hν_int hcn_cont hcn_bdd hα_pos hεn_nn hεn_le rfl
        htail_le rfl hαn_pos hU hS hPn_pos
    exact ⟨γn, εn, hεn_nn, hεn_le, hεn_inv, hγn_fin, hγn_fst_le, hγn_snd_le,
      hγn_mass, hγn_payoff, hγn_mart⟩
  choose γn εn hεn_nn hεn_le hεn_inv hγn_fin hγn_fst_le hγn_snd_le hγn_mass hγn_payoff hγn_mart
    using hstep
  exact ⟨γn, εn, hεn_nn, hεn_le, hεn_inv, hγn_fin, hγn_fst_le, hγn_snd_le,
    hγn_mass, hγn_payoff, hγn_mart⟩

end Papers.arxiv_2310_14473
