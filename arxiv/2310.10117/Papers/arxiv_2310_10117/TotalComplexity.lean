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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2310_10117.OuterProxAL
public import Papers.arxiv_2310_10117.InexactADMMComplexity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Total Inner Complexity and Coupled Proximal AL–ADMM Soundness

Coupled Algorithm 1 + Algorithm 2 soundness (`isProxALOrbit_of_coupledOrbit`), uniform compact
enclosure of all inner ADMM iterates across all outer iterations (`lem:bd-iters-sbsolver`,
`def:tcQ`), uniform subproblem gradient Lipschitz bounds (`def:tLip-gradP-Q1`, `def:tLip-gradP`),
and explicit plus asymptotic $\widetilde{\mathcal{O}}(\max\{\epsilon_1^{-2}, \epsilon_2^{-2}\})$
total inner-iteration complexity (`thm:outer-complex`(b), `def:specific-total-inner`), together with
a `d = 5, n = 1` counterexample showing why the ambient-dimension factor `d` is required in
`def:tcQ`. Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ConstrainedFLProblem.IsCoupledProxALADMMOrbit`,
  `ConstrainedFLProblem.isProxALOrbit_of_coupledOrbit`: coupled outer/inner execution and
  verification that Algorithm 2 subproblem outputs satisfy `IsProxALOrbit`.
- `totalInnerDeltaSq`, `totalInnerCompactSet`, `isCompact_totalInnerCompactSet`,
  `convex_totalInnerCompactSet`: compact convex enclosure $\mathcal{Q}_2$ (`def:tcQ`, repaired
  with ambient dimension `d`).
- `ConstrainedFLProblem.meritLipConst`, `ConstrainedFLProblem.totalInner_iterates_bound`:
  uniform subproblem Lipschitz bounds and boundedness of all inner iterates inside $\mathcal{Q}_2$
  (`lem:bd-iters-sbsolver`).
- `totalInnerStopConst`, `totalInnerPerRoundBound`, `totalInnerComplexBound`,
  `ConstrainedFLProblem.total_inner_complexity_bound`,
  `ConstrainedFLProblem.total_inner_complexity_bigO`,
  `ConstrainedFLProblem.coupledOrbit_total_inner_complexity_bigO`: explicit and asymptotic
  $\widetilde{\mathcal{O}}(\max\{\epsilon_1^{-2}, \epsilon_2^{-2}\})$ total inner complexity
  (`thm:outer-complex`(b)).
- `ConstrainedFLProblem.exists_coupledOrbit_not_bounded_without_dim`: explicit `d = 5, n = 1`
  coupled counterexample refuting the literal dimension-free `def:tcQ` radius.

## Source correspondence

- `main.tex:233-256, 426-428`:
  `IsCoupledProxALADMMOrbit`, `isProxALOrbit_of_coupledOrbit`.
- `main.tex:1080-1120`: `totalInnerDeltaSq`, `totalInnerCompactSet`, `meritLipConst`,
  `totalInner_iterates_bound`.
- `main.tex:310-316, 1122-1160`:
  `totalInnerStopConst`, `totalInnerPerRoundBound`, `totalInnerComplexBound`,
  `total_inner_complexity_bound`, `total_inner_complexity_bigO`.

## Formalization Notes

See `README.md#formalization-notes`: missing ambient-dimension factors `d` and `√d` in
`def:tcQ`, `L_{∇P,1}`, `b_k`, and `b̄` (`main.tex:1095, 1101, 1144, 1149`), plus outer stopping
index `k ≤ 2 ⌈K_{ε₁,ε₂}⌉` (`main.tex:1151`).
-/

public section

namespace Papers.arxiv_2310_10117

open Filter PaperLib.Optimization.FirstOrder Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Coupled Algorithm 1 + Algorithm 2 Trajectories -/

namespace ConstrainedFLProblem

section CoupledOrbit

variable {d n : ℕ} {m : Fin (n + 1) → ℕ} (P : ConstrainedFLProblem d n m)

/-- Coupled execution trajectory of Algorithm 1 (outer proximal AL) calling Algorithm 2 (inner
inexact ADMM) at every outer iteration `k`, terminating at inner index `T k` with tolerance
`outerStepTol sBar k` and updating `(w (k + 1), μ (k + 1))`. -/
def IsCoupledProxALADMMOrbit (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (sBar β q : ℝ) (ρ : Fin n → ℝ) (w : ℕ → PrimalSpace d)
    (μ : ℕ → DualBlockSpace n m) (wInner : ℕ → ℕ → PrimalSpace d)
    (uInner lamInner : ℕ → ℕ → Fin n → PrimalSpace d) (T : ℕ → ℕ) : Prop :=
  w 0 = w0 ∧ μ 0 = μ0 ∧
  ∀ k : ℕ,
    (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).IsInexactADMMOrbit
      (w k) q ρ (wInner k) (uInner k) (lamInner k) ∧
    (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).innerStopCond
      q ρ (wInner k) (uInner k) (lamInner k) (outerStepTol sBar k) (T k) ∧
    w (k + 1) = wInner k (T k + 1) ∧
    μ (k + 1) = posPartM (μ k + β • P.totalConstraint (w (k + 1)))

theorem isCoupledProxALADMMOrbit_def (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (sBar β q : ℝ) (ρ : Fin n → ℝ) (w : ℕ → PrimalSpace d)
    (μ : ℕ → DualBlockSpace n m) (wInner : ℕ → ℕ → PrimalSpace d)
    (uInner lamInner : ℕ → ℕ → Fin n → PrimalSpace d) (T : ℕ → ℕ) :
    P.IsCoupledProxALADMMOrbit w0 μ0 sBar β q ρ w μ wInner uInner lamInner T =
      (w 0 = w0 ∧ μ 0 = μ0 ∧
      ∀ k : ℕ,
        (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).IsInexactADMMOrbit
          (w k) q ρ (wInner k) (uInner k) (lamInner k) ∧
        (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).innerStopCond
          q ρ (wInner k) (uInner k) (lamInner k) (outerStepTol sBar k) (T k) ∧
        w (k + 1) = wInner k (T k + 1) ∧
        μ (k + 1) = posPartM (μ k + β • P.totalConstraint (w (k + 1)))) := (rfl)

@[simp, grind =] theorem isCoupledProxALADMMOrbit_iff (w0 : PrimalSpace d)
    (μ0 : DualBlockSpace n m) (sBar β q : ℝ) (ρ : Fin n → ℝ) (w : ℕ → PrimalSpace d)
    (μ : ℕ → DualBlockSpace n m) (wInner : ℕ → ℕ → PrimalSpace d)
    (uInner lamInner : ℕ → ℕ → Fin n → PrimalSpace d) (T : ℕ → ℕ) :
    P.IsCoupledProxALADMMOrbit w0 μ0 sBar β q ρ w μ wInner uInner lamInner T ↔
      w 0 = w0 ∧ μ 0 = μ0 ∧
      ∀ k : ℕ,
        (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).IsInexactADMMOrbit
          (w k) q ρ (wInner k) (uInner k) (lamInner k) ∧
        (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).innerStopCond
          q ρ (wInner k) (uInner k) (lamInner k) (outerStepTol sBar k) (T k) ∧
        w (k + 1) = wInner k (T k + 1) ∧
        μ (k + 1) = posPartM (μ k + β • P.totalConstraint (w (k + 1))) := by
  rw [isCoupledProxALADMMOrbit_def]

/-- Soundness of coupling Algorithm 2 into Algorithm 1 (`main.tex:238-254, 426-428`): every valid
`IsCoupledProxALADMMOrbit` induces an `IsProxALOrbit`. -/
theorem isProxALOrbit_of_coupledOrbit (hP : P.SatisfiesStandingConvex)
    (hLip : P.HasLocallyLipschitzGrads) {sBar β q : ℝ} (hβ : 0 < β) (hq : 0 ≤ q)
    {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    {w0 : PrimalSpace d} {μ0 : DualBlockSpace n m}
    {w : ℕ → PrimalSpace d} {μ : ℕ → DualBlockSpace n m}
    {wInner : ℕ → ℕ → PrimalSpace d} {uInner lamInner : ℕ → ℕ → Fin n → PrimalSpace d}
    {T : ℕ → ℕ}
    (horb : P.IsCoupledProxALADMMOrbit w0 μ0 sBar β q ρ w μ wInner uInner lamInner T) :
    P.IsProxALOrbit w0 μ0 sBar β w μ := by
  obtain ⟨hw0, hμ0, hstep⟩ := (P.isCoupledProxALADMMOrbit_iff _ _ _ _ _ _ _ _ _ _ _ _).mp horb
  refine (P.isProxALOrbit_iff w0 μ0 sBar β w μ).mpr ⟨hw0, hμ0, fun k ↦ ?_⟩
  obtain ⟨hin_orb, hstop, hw_eq, hμ_eq⟩ := hstep k
  have hreg := FiniteSumComposite.ofConstrainedFL_isRegular P hP hLip hβ (w k) (μ k)
  have hstat := (FiniteSumComposite.ofConstrainedFL P β (w k)
    (μ k)).linfEDist_subdifferential_totalObj_le_of_innerStopCond hreg hρ hq hin_orb hstop
  rw [← hw_eq, show (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).totalObj =
      P.proxALSub β (w k) (μ k) from
    funext (FiniteSumComposite.ofConstrainedFL_totalObj P β (w k) (μ k))] at hstat
  exact ⟨hstat, hμ_eq⟩

end CoupledOrbit

end ConstrainedFLProblem

/-! ### Uniform Compact Enclosure $\mathcal{Q}_2$ and Lipschitz Constants (`def:tcQ`) -/

section TotalInnerEnclosure

/-- Dimension-repaired squared offset radius for $\mathcal{Q}_2$ (`def:tcQ`), tracking the
ambient dimension factor `d` in `(n + 1)^3 * d * β^2 / (1 - q^2)`. -/
noncomputable def totalInnerDeltaSq (d n : ℕ) (β q : ℝ) (ρ : Fin n → ℝ)
    (R₁ L₁ : ℝ) : ℝ :=
  ((n + 1 : ℝ) ^ 3 * d * β ^ 2) / (1 - q ^ 2) +
    (n + 1 : ℝ) * β * ∑ i : Fin n, ((ρ i + L₁ ^ 2 / ρ i) * R₁ ^ 2)

theorem totalInnerDeltaSq_def (d n : ℕ) (β q : ℝ) (ρ : Fin n → ℝ) (R₁ L₁ : ℝ) :
    totalInnerDeltaSq d n β q ρ R₁ L₁ =
      ((n + 1 : ℝ) ^ 3 * d * β ^ 2) / (1 - q ^ 2) +
        (n + 1 : ℝ) * β * ∑ i : Fin n, ((ρ i + L₁ ^ 2 / ρ i) * R₁ ^ 2) := (rfl)

theorem totalInnerDeltaSq_nonneg (d n : ℕ) {β q : ℝ} (hβ : 0 ≤ β) (hq : q ^ 2 < 1)
    {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) (R₁ L₁ : ℝ) :
    0 ≤ totalInnerDeltaSq d n β q ρ R₁ L₁ := by
  rw [totalInnerDeltaSq_def]
  exact add_nonneg (div_nonneg (by positivity) (by linarith))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (add_nonneg (hρ i).le (div_nonneg (sq_nonneg _) (hρ i).le)) (sq_nonneg _)))

/-- Uniform compact convex enclosure $\mathcal{Q}_2$ for all inner ADMM iterates across all
outer rounds (`def:tcQ`, `main.tex:1101`). -/
noncomputable def totalInnerCompactSet (d : ℕ) {n : ℕ} {m : Fin (n + 1) → ℕ}
    (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (wStar : PrimalSpace d) (μStar : DualBlockSpace n m)
    (sBar β q : ℝ) (ρ : Fin n → ℝ) (L₁ : ℝ) : Set (PrimalSpace d) :=
  {v : PrimalSpace d |
    ∃ u ∈ outerCompactSet d w0 μ0 wStar μStar sBar β,
      ‖v - u‖ ^ 2 ≤
        totalInnerDeltaSq d n β q ρ (outerBoundRadius d w0 μ0 wStar μStar sBar β) L₁}

theorem totalInnerCompactSet_def (d : ℕ) {n : ℕ} {m : Fin (n + 1) → ℕ}
    (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (wStar : PrimalSpace d) (μStar : DualBlockSpace n m)
    (sBar β q : ℝ) (ρ : Fin n → ℝ) (L₁ : ℝ) :
    totalInnerCompactSet d w0 μ0 wStar μStar sBar β q ρ L₁ =
      {v : PrimalSpace d |
        ∃ u ∈ outerCompactSet d w0 μ0 wStar μStar sBar β,
          ‖v - u‖ ^ 2 ≤
            totalInnerDeltaSq d n β q ρ (outerBoundRadius d w0 μ0 wStar μStar sBar β) L₁} := (rfl)

@[simp, grind =] theorem mem_totalInnerCompactSet_iff (d : ℕ) {n : ℕ} {m : Fin (n + 1) → ℕ}
    (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (wStar : PrimalSpace d) (μStar : DualBlockSpace n m)
    (sBar β q : ℝ) (ρ : Fin n → ℝ) (L₁ : ℝ) (v : PrimalSpace d) :
    v ∈ totalInnerCompactSet d w0 μ0 wStar μStar sBar β q ρ L₁ ↔
      ∃ u ∈ outerCompactSet d w0 μ0 wStar μStar sBar β,
        ‖v - u‖ ^ 2 ≤
          totalInnerDeltaSq d n β q ρ (outerBoundRadius d w0 μ0 wStar μStar sBar β) L₁ := by
  rw [totalInnerCompactSet_def]; rfl

theorem outerCompactSet_subset_totalInnerCompactSet (d : ℕ) {n : ℕ} {m : Fin (n + 1) → ℕ}
    (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (wStar : PrimalSpace d) (μStar : DualBlockSpace n m)
    (sBar : ℝ) {β q : ℝ} (hβ : 0 ≤ β) (hq : q ^ 2 < 1) {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    (L₁ : ℝ) :
    outerCompactSet d w0 μ0 wStar μStar sBar β ⊆
      totalInnerCompactSet d w0 μ0 wStar μStar sBar β q ρ L₁ := fun u hu ↦ by
  refine (mem_totalInnerCompactSet_iff _ _ _ _ _ _ _ _ _ _ _).mpr ⟨u, hu, ?_⟩
  rw [sub_self, norm_zero, zero_pow two_ne_zero]
  exact totalInnerDeltaSq_nonneg d n hβ hq hρ _ _

private lemma totalInnerCompactSet_eq_image_add_of_nonneg (d : ℕ) {n : ℕ} {m : Fin (n + 1) → ℕ}
    (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (wStar : PrimalSpace d) (μStar : DualBlockSpace n m)
    (sBar β q : ℝ) (ρ : Fin n → ℝ) (L₁ : ℝ)
    (hR : 0 ≤ totalInnerDeltaSq d n β q ρ (outerBoundRadius d w0 μ0 wStar μStar sBar β) L₁) :
    totalInnerCompactSet d w0 μ0 wStar μStar sBar β q ρ L₁ =
      (fun p : PrimalSpace d × PrimalSpace d ↦ p.1 + p.2) ''
        (outerCompactSet d w0 μ0 wStar μStar sBar β ×ˢ
          Metric.closedBall (0 : PrimalSpace d)
            (Real.sqrt (totalInnerDeltaSq d n β q ρ
              (outerBoundRadius d w0 μ0 wStar μStar sBar β) L₁))) := by
  ext v
  simp only [mem_totalInnerCompactSet_iff, Set.mem_image, Set.mem_prod, Metric.mem_closedBall,
    dist_zero_right, Prod.exists]
  constructor
  · rintro ⟨u, hu, hnorm⟩
    exact ⟨u, v - u, ⟨hu, Real.le_sqrt_of_sq_le hnorm⟩, add_sub_cancel u v⟩
  · rintro ⟨u, z, ⟨hu, hz⟩, rfl⟩
    refine ⟨u, hu, ?_⟩
    rw [add_sub_cancel_left]
    have hsq := pow_le_pow_left₀ (norm_nonneg z) hz 2
    rwa [Real.sq_sqrt hR] at hsq

/-- Compactness of `totalInnerCompactSet`. -/
theorem isCompact_totalInnerCompactSet (d : ℕ) {n : ℕ} {m : Fin (n + 1) → ℕ}
    (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (wStar : PrimalSpace d) (μStar : DualBlockSpace n m)
    (sBar β q : ℝ) (ρ : Fin n → ℝ) (L₁ : ℝ) :
    IsCompact (totalInnerCompactSet d w0 μ0 wStar μStar sBar β q ρ L₁) := by
  by_cases hR :
      0 ≤ totalInnerDeltaSq d n β q ρ (outerBoundRadius d w0 μ0 wStar μStar sBar β) L₁
  · rw [totalInnerCompactSet_eq_image_add_of_nonneg _ _ _ _ _ _ _ _ _ _ hR]
    exact ((isCompact_outerCompactSet d w0 μ0 wStar μStar sBar β).prod
      (isCompact_closedBall _ _)).image (continuous_fst.add continuous_snd)
  · have hempty : totalInnerCompactSet d w0 μ0 wStar μStar sBar β q ρ L₁ = ∅ := by
      ext v
      simp only [mem_totalInnerCompactSet_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, _, hle⟩
      exact hR ((sq_nonneg ‖v - u‖).trans hle)
    rw [hempty]; exact isCompact_empty

/-- Convexity of `totalInnerCompactSet`. -/
theorem convex_totalInnerCompactSet (d : ℕ) {n : ℕ} {m : Fin (n + 1) → ℕ}
    (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m)
    (wStar : PrimalSpace d) (μStar : DualBlockSpace n m)
    (sBar β q : ℝ) (ρ : Fin n → ℝ) (L₁ : ℝ) :
    Convex ℝ (totalInnerCompactSet d w0 μ0 wStar μStar sBar β q ρ L₁) := by
  by_cases hR :
      0 ≤ totalInnerDeltaSq d n β q ρ (outerBoundRadius d w0 μ0 wStar μStar sBar β) L₁
  · rw [totalInnerCompactSet_eq_image_add_of_nonneg _ _ _ _ _ _ _ _ _ _ hR]
    let addLM : PrimalSpace d × PrimalSpace d →ₗ[ℝ] PrimalSpace d :=
      LinearMap.fst ℝ (PrimalSpace d) (PrimalSpace d) +
        LinearMap.snd ℝ (PrimalSpace d) (PrimalSpace d)
    simpa [addLM] using
      ((convex_outerCompactSet d w0 μ0 wStar μStar sBar β).prod
        (convex_closedBall _ _)).linear_image addLM
  · have hempty : totalInnerCompactSet d w0 μ0 wStar μStar sBar β q ρ L₁ = ∅ := by
      ext v
      simp only [mem_totalInnerCompactSet_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, _, hle⟩
      exact hR ((sq_nonneg ‖v - u‖).trans hle)
    rw [hempty]; exact convex_empty

end TotalInnerEnclosure

namespace ConstrainedFLProblem

section UniformLipschitzAndBoundedness

variable {d n : ℕ} {m : Fin (n + 1) → ℕ} (P : ConstrainedFLProblem d n m)

/-- Uniform Lipschitz bound formula for `gradient (P.merit β wPrev μPrev i)` over a convex
compact set `K` when `‖μPrev - μStar‖ ≤ R₁` (`def:tLip-gradP-Q1`, `def:tLip-gradP`). -/
noncomputable def meritLipConst (n : ℕ) (β : ℝ) {m : Fin (n + 1) → ℕ}
    (μStar : DualBlockSpace n m) (R₁ Lf Lc Uc Udc : ℝ) : ℝ :=
  Lf + (‖μStar‖ + R₁ + β * Uc) * Lc + β * Udc ^ 2 + 1 / ((n + 1 : ℝ) * β)

theorem meritLipConst_def (n : ℕ) (β : ℝ) {m : Fin (n + 1) → ℕ}
    (μStar : DualBlockSpace n m) (R₁ Lf Lc Uc Udc : ℝ) :
    meritLipConst n β μStar R₁ Lf Lc Uc Udc =
      Lf + (‖μStar‖ + R₁ + β * Uc) * Lc + β * Udc ^ 2 + 1 / ((n + 1 : ℝ) * β) := (rfl)

private lemma exists_uniform_merit_lip_on_compact_convex
    {K : Set (PrimalSpace d)} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hP : P.SatisfiesStandingConvex) (hLip : P.HasLocallyLipschitzGrads)
    {β : ℝ} (hβ : 0 < β) (μStar : DualBlockSpace n m) {R₁ : ℝ} (hR₁ : 0 ≤ R₁) :
    ∃ L > 0, ∀ {wPrev : PrimalSpace d} {μPrev : DualBlockSpace n m},
      ‖μPrev - μStar‖ ≤ R₁ →
      ∀ (i : Fin (n + 1)), ∀ u ∈ K, ∀ v ∈ K,
        ‖gradient (P.merit β wPrev μPrev i) u - gradient (P.merit β wPrev μPrev i) v‖ ≤
          L * ‖u - v‖ := by
  classical
  obtain ⟨x₀, hx₀_mem⟩ := hK_ne
  obtain ⟨hLip_f_all, hLip_c_all⟩ := P.hasLocallyLipschitzGrads_iff.mp hLip
  obtain ⟨Lf, hLf_nn, hLf⟩ : ∃ Lf ≥ 0, ∀ j : Fin n, ∀ u ∈ K, ∀ v ∈ K,
      ‖gradient (P.f j) u - gradient (P.f j) v‖ ≤ Lf * ‖u - v‖ := by
    choose M _ hM using fun j ↦
      exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact (hLip_f_all j) hK_comp
    refine ⟨∑ j, (M j : ℝ), Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _, fun j u hu v hv ↦ ?_⟩
    have hj := (hM j).dist_le_mul u hu v hv
    rw [dist_eq_norm, dist_eq_norm] at hj
    exact hj.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ j)) (norm_nonneg _))
  obtain ⟨Lc, hLc_nn, hLc⟩ : ∃ Lc ≥ 0, ∀ k : Fin (n + 1), ∀ u ∈ K, ∀ v ∈ K,
      ‖fderiv ℝ (P.c k) u - fderiv ℝ (P.c k) v‖ ≤ Lc * ‖u - v‖ := by
    choose M _ hM using fun k ↦
      exists_lipschitzOnWith_of_locallyLipschitz_of_isCompact (hLip_c_all k) hK_comp
    refine ⟨∑ k, (M k : ℝ), Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _, fun k u hu v hv ↦ ?_⟩
    have hk := (hM k).dist_le_mul u hu v hv
    rw [dist_eq_norm, dist_eq_norm] at hk
    exact hk.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ k)) (norm_nonneg _))
  obtain ⟨Uc, hUc_nn, hUc⟩ : ∃ Uc ≥ 0, ∀ k : Fin (n + 1), ∀ w ∈ K, ‖P.c k w‖ ≤ Uc := by
    choose U hU using fun k ↦
      hK_comp.bddAbove_image (P.differentiable_c hP k).continuous.norm.continuousOn
    refine ⟨Finset.univ.sup' Finset.univ_nonempty U,
      ((norm_nonneg _).trans (hU 0 (mem_image_of_mem _ hx₀_mem))).trans
        (Finset.le_sup' U (Finset.mem_univ 0)),
      fun k w hw ↦ (hU k (mem_image_of_mem _ hw)).trans (Finset.le_sup' U (Finset.mem_univ k))⟩
  obtain ⟨Udc, hUdc⟩ : ∃ Udc : ℝ, ∀ k : Fin (n + 1), ∀ w ∈ K, ‖fderiv ℝ (P.c k) w‖ ≤ Udc := by
    choose U hU using fun k ↦
      hK_comp.bddAbove_image (hLip_c_all k).continuous.norm.continuousOn
    exact ⟨Finset.univ.sup' Finset.univ_nonempty U,
      fun k w hw ↦ (hU k (mem_image_of_mem _ hw)).trans (Finset.le_sup' U (Finset.mem_univ k))⟩
  refine ⟨meritLipConst n β μStar R₁ Lf Lc Uc Udc, ?_, fun {wPrev μPrev} hμ_bd i u hu v hv ↦ ?_⟩
  · rw [meritLipConst_def]; positivity
  · have hμ_norm : ‖μPrev‖ ≤ ‖μStar‖ + R₁ := by
      have htri : ‖μPrev‖ ≤ ‖μStar‖ + ‖μPrev - μStar‖ := by
        simpa [add_sub_cancel] using norm_add_le μStar (μPrev - μStar)
      linarith
    have hbound := P.norm_gradient_merit_sub_le_of_bounds hK_conv hP hβ hLf_nn hLf hLc hUc hUdc
      wPrev μPrev i hu hv
    have hcoef : Lf + (‖μPrev‖ + β * Uc) * Lc + β * Udc ^ 2 + 1 / ((n + 1 : ℝ) * β) ≤
        meritLipConst n β μStar R₁ Lf Lc Uc Udc := by
      rw [meritLipConst_def]
      nlinarith [mul_le_mul_of_nonneg_right hμ_norm hLc_nn]
    exact hbound.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))

private lemma outerBoundRadius_nonneg (d : ℕ) {n : ℕ} {m : Fin (n + 1) → ℕ}
    (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m) (wStar : PrimalSpace d)
    (μStar : DualBlockSpace n m) {sBar β : ℝ} (hsBar : 0 ≤ sBar) (hβ : 0 ≤ β) :
    0 ≤ outerBoundRadius d w0 μ0 wStar μStar sBar β := by
  rw [outerBoundRadius_def, outerInitDist_def]
  exact add_nonneg (norm_nonneg _) (by positivity)

private lemma wStar_mem_outerCompactSet (d : ℕ) {n : ℕ} {m : Fin (n + 1) → ℕ}
    (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m) (wStar : PrimalSpace d)
    (μStar : DualBlockSpace n m) {sBar β : ℝ} (hsBar : 0 ≤ sBar) (hβ : 0 ≤ β) :
    wStar ∈ outerCompactSet d w0 μ0 wStar μStar sBar β := by
  rw [outerCompactSet_def, Metric.mem_closedBall, dist_self]
  exact outerBoundRadius_nonneg d w0 μ0 wStar μStar hsBar hβ

/-- Key `k`-independent squared-radius bound for the subproblem ADMM enclosure (`eq:bounded_Q2_key`,
`main.tex:1107-1118`): `innerBoundRadiusSq` for `ofConstrainedFL P β (w k) (μ k)` is at most
`totalInnerDeltaSq d n β q ρ R₁ L₁`. -/
theorem innerBoundRadiusSq_ofConstrainedFL_le (hP : P.SatisfiesStandingConvex)
    {wStar : PrimalSpace d} {μStar : DualBlockSpace n m} (hSD : P.IsStrongDualPair wStar μStar)
    {sBar β q : ℝ} (hsBar : 0 ≤ sBar) (hβ : 0 < β) (hq : q ^ 2 < 1) {ρ : Fin n → ℝ}
    (hρ : ∀ i, 0 < ρ i) {w0 : PrimalSpace d} {μ0 : DualBlockSpace n m}
    {w : ℕ → PrimalSpace d} {μ : ℕ → DualBlockSpace n m}
    (horb : P.IsProxALOrbit w0 μ0 sBar β w μ) {L₁ : ℝ} (hL₁ : 0 ≤ L₁)
    (hL₁_lip : ∀ k : ℕ, ∀ i : Fin (n + 1),
      ∀ x ∈ outerCompactSet d w0 μ0 wStar μStar sBar β,
      ∀ y ∈ outerCompactSet d w0 μ0 wStar μStar sBar β,
        ‖gradient (P.merit β (w k) (μ k) i) x - gradient (P.merit β (w k) (μ k) i) y‖ ≤
          L₁ * ‖x - y‖)
    (k : ℕ) :
    innerBoundRadiusSq (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k))
        (1 / ((n + 1 : ℝ) * β)) q ρ (w k) (P.exactSubMinimizer β (w k) (μ k)) ≤
      totalInnerDeltaSq d n β q ρ (outerBoundRadius d w0 μ0 wStar μStar sBar β) L₁ := by
  let R₁ := outerBoundRadius d w0 μ0 wStar μStar sBar β
  let σ : ℝ := 1 / ((n + 1 : ℝ) * β)
  have hb := P.outerIterates_bound hP hSD hsBar hβ horb k
  have hw_mem : w k ∈ outerCompactSet d w0 μ0 wStar μStar sBar β := hb.2.1
  have hex_mem : P.exactSubMinimizer β (w k) (μ k) ∈
      outerCompactSet d w0 μ0 wStar μStar sBar β := hb.2.2.2.2
  have hdiff_le : ‖P.exactSubMinimizer β (w k) (μ k) - w k‖ ≤ R₁ := by
    rw [norm_sub_rev]; exact hb.2.2.2.1
  have hfirst : ((n + 1 : ℝ) * d) / (σ ^ 2 * (1 - q ^ 2)) =
      ((n + 1 : ℝ) ^ 3 * d * β ^ 2) / (1 - q ^ 2) := by
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    dsimp [σ]; field_simp [hn1, hβ.ne']
  have hterm : ∀ i : Fin n,
      ρ i * ‖P.exactSubMinimizer β (w k) (μ k) - w k‖ ^ 2 +
        (ρ i)⁻¹ * ‖gradient ((FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).P i.succ)
            (P.exactSubMinimizer β (w k) (μ k)) -
          gradient ((FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).P i.succ) (w k)‖ ^ 2 ≤
        (ρ i + L₁ ^ 2 / ρ i) * R₁ ^ 2 := fun i ↦ by
    have hdiff_sq : ‖P.exactSubMinimizer β (w k) (μ k) - w k‖ ^ 2 ≤ R₁ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdiff_le 2
    have hglip := hL₁_lip k i.succ (P.exactSubMinimizer β (w k) (μ k)) hex_mem (w k) hw_mem
    have hgrad_le : ‖gradient (P.merit β (w k) (μ k) i.succ)
          (P.exactSubMinimizer β (w k) (μ k)) -
        gradient (P.merit β (w k) (μ k) i.succ) (w k)‖ ≤ L₁ * R₁ :=
      hglip.trans (mul_le_mul_of_nonneg_left hdiff_le hL₁)
    have hgrad_sq : ‖gradient (P.merit β (w k) (μ k) i.succ)
          (P.exactSubMinimizer β (w k) (μ k)) -
        gradient (P.merit β (w k) (μ k) i.succ) (w k)‖ ^ 2 ≤ (L₁ * R₁) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2
    simp only [FiniteSumComposite.ofConstrainedFL_P]
    have h1 := mul_le_mul_of_nonneg_left hdiff_sq (hρ i).le
    have h2 := mul_le_mul_of_nonneg_left hgrad_sq (inv_nonneg.mpr (hρ i).le)
    have hrhs : ρ i * R₁ ^ 2 + (ρ i)⁻¹ * (L₁ * R₁) ^ 2 = (ρ i + L₁ ^ 2 / ρ i) * R₁ ^ 2 := by
      field_simp [(hρ i).ne']
    linarith
  have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hinv_σ : (1 / σ) = (n + 1 : ℝ) * β := by
    dsimp [σ]; rw [one_div_one_div]
  rw [innerBoundRadiusSq_def, totalInnerDeltaSq_def, ← show σ = 1 / ((n + 1 : ℝ) * β) from rfl,
    hfirst, hinv_σ]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le (by positivity))

/-- Each subproblem's ADMM enclosure `innerCompactSet` lies inside `totalInnerCompactSet`
(`Q₂`). -/
theorem innerCompactSet_ofConstrainedFL_subset (hP : P.SatisfiesStandingConvex)
    {wStar : PrimalSpace d} {μStar : DualBlockSpace n m} (hSD : P.IsStrongDualPair wStar μStar)
    {sBar β q : ℝ} (hsBar : 0 ≤ sBar) (hβ : 0 < β) (hq : q ^ 2 < 1) {ρ : Fin n → ℝ}
    (hρ : ∀ i, 0 < ρ i) {w0 : PrimalSpace d} {μ0 : DualBlockSpace n m}
    {w : ℕ → PrimalSpace d} {μ : ℕ → DualBlockSpace n m}
    (horb : P.IsProxALOrbit w0 μ0 sBar β w μ) {L₁ : ℝ} (hL₁ : 0 ≤ L₁)
    (hL₁_lip : ∀ k : ℕ, ∀ i : Fin (n + 1),
      ∀ x ∈ outerCompactSet d w0 μ0 wStar μStar sBar β,
      ∀ y ∈ outerCompactSet d w0 μ0 wStar μStar sBar β,
        ‖gradient (P.merit β (w k) (μ k) i) x - gradient (P.merit β (w k) (μ k) i) y‖ ≤
          L₁ * ‖x - y‖)
    (k : ℕ) :
    innerCompactSet (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k))
        (1 / ((n + 1 : ℝ) * β)) q ρ (w k) (P.exactSubMinimizer β (w k) (μ k)) ⊆
      totalInnerCompactSet d w0 μ0 wStar μStar sBar β q ρ L₁ := fun v hv ↦ by
  rw [innerCompactSet_def, Metric.mem_closedBall, dist_eq_norm] at hv
  have hR_nn : 0 ≤ innerBoundRadiusSq (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k))
      (1 / ((n + 1 : ℝ) * β)) q ρ (w k) (P.exactSubMinimizer β (w k) (μ k)) :=
    innerBoundRadiusSq_nonneg _ (by positivity) hq.le (fun i ↦ (hρ i).le) _ _
  have hsq : ‖v - P.exactSubMinimizer β (w k) (μ k)‖ ^ 2 ≤
      innerBoundRadiusSq (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k))
        (1 / ((n + 1 : ℝ) * β)) q ρ (w k) (P.exactSubMinimizer β (w k) (μ k)) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hv 2
    rwa [Real.sq_sqrt hR_nn] at h1
  have hrad := P.innerBoundRadiusSq_ofConstrainedFL_le hP hSD hsBar hβ hq hρ horb hL₁ hL₁_lip k
  have hex_mem := (P.outerIterates_bound hP hSD hsBar hβ horb k).2.2.2.2
  exact (mem_totalInnerCompactSet_iff _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨P.exactSubMinimizer β (w k) (μ k), hex_mem, hsq.trans hrad⟩

private lemma isMinOn_ofConstrainedFL_exactSubMinimizer (hP : P.SatisfiesStandingConvex)
    {β : ℝ} (hβ : 0 < β) (wPrev : PrimalSpace d) (μPrev : DualBlockSpace n m) :
    IsMinOn (FiniteSumComposite.ofConstrainedFL P β wPrev μPrev).totalObj
      Set.univ (P.exactSubMinimizer β wPrev μPrev) := by
  rw [show (FiniteSumComposite.ofConstrainedFL P β wPrev μPrev).totalObj =
      P.proxALSub β wPrev μPrev from
    funext (FiniteSumComposite.ofConstrainedFL_totalObj P β wPrev μPrev)]
  exact P.isMinOn_exactSubMinimizer hP hβ wPrev μPrev

/-- Uniform enclosure of all inner ADMM iterates inside `totalInnerCompactSet` for any explicit
uniform Lipschitz constant `L₁ ≥ 0` on `outerCompactSet`. -/
theorem totalInner_iterates_bound_of_lip (hP : P.SatisfiesStandingConvex)
    (hLip : P.HasLocallyLipschitzGrads)
    {wStar : PrimalSpace d} {μStar : DualBlockSpace n m} (hSD : P.IsStrongDualPair wStar μStar)
    {sBar β q : ℝ} (hsBar : 0 ≤ sBar) (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q < 1)
    {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    {w0 : PrimalSpace d} {μ0 : DualBlockSpace n m}
    {w : ℕ → PrimalSpace d} {μ : ℕ → DualBlockSpace n m}
    (horb : P.IsProxALOrbit w0 μ0 sBar β w μ)
    {wInner : ℕ → ℕ → PrimalSpace d} {uInner lamInner : ℕ → ℕ → Fin n → PrimalSpace d}
    (hin_orb : ∀ k : ℕ, (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).IsInexactADMMOrbit
      (w k) q ρ (wInner k) (uInner k) (lamInner k))
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁)
    (hL₁_lip : ∀ k : ℕ, ∀ i : Fin (n + 1),
      ∀ x ∈ outerCompactSet d w0 μ0 wStar μStar sBar β,
      ∀ y ∈ outerCompactSet d w0 μ0 wStar μStar sBar β,
        ‖gradient (P.merit β (w k) (μ k) i) x - gradient (P.merit β (w k) (μ k) i) y‖ ≤
          L₁ * ‖x - y‖) :
    ∀ k t : ℕ,
      wInner k (t + 1) ∈ totalInnerCompactSet d w0 μ0 wStar μStar sBar β q ρ L₁ ∧
        ∀ i : Fin n,
          uInner k (t + 1) i ∈ totalInnerCompactSet d w0 μ0 wStar μStar sBar β q ρ L₁ := by
  intro k t
  have hreg := FiniteSumComposite.ofConstrainedFL_isRegular P hP hLip hβ (w k) (μ k)
  have hwStar_k := P.isMinOn_ofConstrainedFL_exactSubMinimizer hP hβ (w k) (μ k)
  have hbd := (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).admm_iterates_bound
    hreg hq0 hq1 hρ hwStar_k (hin_orb k) t
  have hsub := P.innerCompactSet_ofConstrainedFL_subset hP hSD hsBar hβ (q := q)
    (by nlinarith [hq0, hq1]) hρ horb hL₁ hL₁_lip k
  exact ⟨hsub hbd.2.2.1, fun i ↦ hsub (hbd.2.2.2 i)⟩

/-- Boundedness of all inner iterates generated by Algorithm 2 across all outer loops inside the
compact convex set $\mathcal{Q}_2$ (`lem:bd-iters-sbsolver`, `main.tex:1098-1120`). -/
theorem totalInner_iterates_bound (hP : P.SatisfiesStandingConvex)
    (hLip : P.HasLocallyLipschitzGrads)
    {wStar : PrimalSpace d} {μStar : DualBlockSpace n m} (hSD : P.IsStrongDualPair wStar μStar)
    {sBar β q : ℝ} (hsBar : 0 ≤ sBar) (hβ : 0 < β) (hq0 : 0 ≤ q) (hq1 : q < 1)
    {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    {w0 : PrimalSpace d} {μ0 : DualBlockSpace n m}
    {w : ℕ → PrimalSpace d} {μ : ℕ → DualBlockSpace n m}
    (horb : P.IsProxALOrbit w0 μ0 sBar β w μ)
    {wInner : ℕ → ℕ → PrimalSpace d} {uInner lamInner : ℕ → ℕ → Fin n → PrimalSpace d}
    (hin_orb : ∀ k : ℕ, (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).IsInexactADMMOrbit
      (w k) q ρ (wInner k) (uInner k) (lamInner k)) :
    ∃ L₁ > 0,
      (∀ k : ℕ, ∀ i : Fin (n + 1),
        ∀ x ∈ outerCompactSet d w0 μ0 wStar μStar sBar β,
        ∀ y ∈ outerCompactSet d w0 μ0 wStar μStar sBar β,
          ‖gradient (P.merit β (w k) (μ k) i) x - gradient (P.merit β (w k) (μ k) i) y‖ ≤
            L₁ * ‖x - y‖) ∧
      IsCompact (totalInnerCompactSet d w0 μ0 wStar μStar sBar β q ρ L₁) ∧
      Convex ℝ (totalInnerCompactSet d w0 μ0 wStar μStar sBar β q ρ L₁) ∧
      (∀ k t : ℕ,
        wInner k (t + 1) ∈ totalInnerCompactSet d w0 μ0 wStar μStar sBar β q ρ L₁ ∧
          ∀ i : Fin n,
            uInner k (t + 1) i ∈ totalInnerCompactSet d w0 μ0 wStar μStar sBar β q ρ L₁) := by
  let Q₁ := outerCompactSet d w0 μ0 wStar μStar sBar β
  have hR₁_nn := outerBoundRadius_nonneg d w0 μ0 wStar μStar hsBar hβ.le
  obtain ⟨L₁, hL₁_pos, hL₁⟩ := P.exists_uniform_merit_lip_on_compact_convex
    (convex_outerCompactSet d w0 μ0 wStar μStar sBar β)
    (isCompact_outerCompactSet d w0 μ0 wStar μStar sBar β)
    ⟨wStar, wStar_mem_outerCompactSet d w0 μ0 wStar μStar hsBar hβ.le⟩ hP hLip hβ μStar hR₁_nn
  have hL₁_lip : ∀ k : ℕ, ∀ i : Fin (n + 1), ∀ x ∈ Q₁, ∀ y ∈ Q₁,
      ‖gradient (P.merit β (w k) (μ k) i) x - gradient (P.merit β (w k) (μ k) i) y‖ ≤
        L₁ * ‖x - y‖ := fun k i x hx y hy ↦
    hL₁ (P.outerIterates_bound hP hSD hsBar hβ horb k).2.2.1 i x hx y hy
  exact ⟨L₁, hL₁_pos, hL₁_lip, isCompact_totalInnerCompactSet _ _ _ _ _ _ _ _ _ _,
    convex_totalInnerCompactSet _ _ _ _ _ _ _ _ _ _,
    P.totalInner_iterates_bound_of_lip hP hLip hSD hsBar hβ hq0 hq1 hρ horb hin_orb
      hL₁_pos.le hL₁_lip⟩

end UniformLipschitzAndBoundedness

end ConstrainedFLProblem

/-! ### Total Inner Iteration Complexity (`thm:outer-complex`(b)) -/

section TotalInnerComplexity

/-- Uniform inner-stopping prefactor $\bar{b}$ (`main.tex:1148-1149`), repaired with ambient
dimension factors `d` and `√d`. -/
noncomputable def totalInnerStopConst (d n : ℕ) (β q : ℝ) (ρ : Fin n → ℝ)
    (R₁ L₁ L₂ : ℝ) : ℝ :=
  (2 * Real.sqrt ((n + 1 : ℝ) * β) * ∑ i : Fin n, (L₂ + ρ i) +
      Real.sqrt (2 * ∑ i : Fin n, ρ i)) *
    (Real.sqrt (∑ i : Fin n, (((ρ i) ^ 2 + L₁ ^ 2) / (2 * ρ i)) * R₁ ^ 2 +
        ((d : ℝ) * ((n + 1 : ℝ) ^ 2 * β / 2 +
          (1 / ((n + 1 : ℝ) * β)) * ∑ i : Fin n, 1 / ((ρ i) ^ 2 + 2 * L₂ ^ 2))) / (1 - q)) +
      Real.sqrt ((n + 1 : ℝ) ^ 2 * d * β / 2))

theorem totalInnerStopConst_def (d n : ℕ) (β q : ℝ) (ρ : Fin n → ℝ) (R₁ L₁ L₂ : ℝ) :
    totalInnerStopConst d n β q ρ R₁ L₁ L₂ =
      (2 * Real.sqrt ((n + 1 : ℝ) * β) * ∑ i : Fin n, (L₂ + ρ i) +
          Real.sqrt (2 * ∑ i : Fin n, ρ i)) *
        (Real.sqrt (∑ i : Fin n, (((ρ i) ^ 2 + L₁ ^ 2) / (2 * ρ i)) * R₁ ^ 2 +
            ((d : ℝ) * ((n + 1 : ℝ) ^ 2 * β / 2 +
              (1 / ((n + 1 : ℝ) * β)) *
                ∑ i : Fin n, 1 / ((ρ i) ^ 2 + 2 * L₂ ^ 2))) / (1 - q)) +
          Real.sqrt ((n + 1 : ℝ) ^ 2 * d * β / 2)) := (rfl)

theorem totalInnerStopConst_nonneg (d n : ℕ) (β q : ℝ)
    {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) (R₁ L₁ : ℝ) {L₂ : ℝ} (hL₂ : 0 ≤ L₂) :
    0 ≤ totalInnerStopConst d n β q ρ R₁ L₁ L₂ := by
  rw [totalInnerStopConst_def]
  exact mul_nonneg (add_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ add_nonneg hL₂ (hρ i).le)) (Real.sqrt_nonneg _))
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Uniform upper bound on the inner stopping index `T_k` across all outer iterations
`k ≤ Kmax` (`main.tex:1153`). -/
noncomputable def totalInnerPerRoundBound (d n : ℕ) (sBar β q : ℝ) (ρ : Fin n → ℝ)
    (R₁ L₁ L₂ : ℝ) (Kmax : ℕ) : ℕ :=
  Nat.ceil (2 * Real.log (((n + 1 : ℝ) + totalInnerStopConst d n β q ρ R₁ L₁ L₂) *
      ((Kmax : ℝ) + 1) ^ 2 / sBar) /
    (-Real.log (admmContractFactor q (1 / ((n + 1 : ℝ) * β)) ρ L₂)))

theorem totalInnerPerRoundBound_def (d n : ℕ) (sBar β q : ℝ) (ρ : Fin n → ℝ)
    (R₁ L₁ L₂ : ℝ) (Kmax : ℕ) :
    totalInnerPerRoundBound d n sBar β q ρ R₁ L₁ L₂ Kmax =
      Nat.ceil (2 * Real.log (((n + 1 : ℝ) + totalInnerStopConst d n β q ρ R₁ L₁ L₂) *
          ((Kmax : ℝ) + 1) ^ 2 / sBar) /
        (-Real.log (admmContractFactor q (1 / ((n + 1 : ℝ) * β)) ρ L₂))) := (rfl)

/-- Explicit upper bound on the total number of inner ADMM iterations over `0 ≤ k ≤ Kmax`
(`def:specific-total-inner`, `main.tex:1157`). -/
noncomputable def totalInnerComplexBound (d n : ℕ) (sBar β q : ℝ) (ρ : Fin n → ℝ)
    (R₁ L₁ L₂ : ℝ) (Kmax : ℕ) : ℕ :=
  (Kmax + 1) * (totalInnerPerRoundBound d n sBar β q ρ R₁ L₁ L₂ Kmax + 1)

theorem totalInnerComplexBound_def (d n : ℕ) (sBar β q : ℝ) (ρ : Fin n → ℝ)
    (R₁ L₁ L₂ : ℝ) (Kmax : ℕ) :
    totalInnerComplexBound d n sBar β q ρ R₁ L₁ L₂ Kmax =
      (Kmax + 1) * (totalInnerPerRoundBound d n sBar β q ρ R₁ L₁ L₂ Kmax + 1) := (rfl)

end TotalInnerComplexity

namespace ConstrainedFLProblem

section TotalComplexityProofs

variable {d n : ℕ} {m : Fin (n + 1) → ℕ} (P : ConstrainedFLProblem d n m)

private lemma admmStopConst_ofConstrainedFL_le (hP : P.SatisfiesStandingConvex)
    {wStar : PrimalSpace d} {μStar : DualBlockSpace n m} (hSD : P.IsStrongDualPair wStar μStar)
    {sBar β : ℝ} (hsBar : 0 ≤ sBar) (hβ : 0 < β) (q : ℝ) {ρ : Fin n → ℝ}
    (hρ : ∀ i, 0 < ρ i) {w0 : PrimalSpace d} {μ0 : DualBlockSpace n m}
    {w : ℕ → PrimalSpace d} {μ : ℕ → DualBlockSpace n m}
    (horb : P.IsProxALOrbit w0 μ0 sBar β w μ) {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hL₁_lip : ∀ k : ℕ, ∀ i : Fin (n + 1),
      ∀ x ∈ outerCompactSet d w0 μ0 wStar μStar sBar β,
      ∀ y ∈ outerCompactSet d w0 μ0 wStar μStar sBar β,
        ‖gradient (P.merit β (w k) (μ k) i) x - gradient (P.merit β (w k) (μ k) i) y‖ ≤
          L₁ * ‖x - y‖)
    (k : ℕ) :
    admmStopConst (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k))
        (1 / ((n + 1 : ℝ) * β)) q ρ (w k) (P.exactSubMinimizer β (w k) (μ k)) L₂ ≤
      totalInnerStopConst d n β q ρ (outerBoundRadius d w0 μ0 wStar μStar sBar β) L₁ L₂ := by
  let F_k := FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)
  let σ : ℝ := 1 / ((n + 1 : ℝ) * β)
  let R₁ := outerBoundRadius d w0 μ0 wStar μStar sBar β
  let w_k := w k
  let wStarK := P.exactSubMinimizer β w_k (μ k)
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hb := P.outerIterates_bound hP hSD hsBar hβ horb k
  have hdiff_le : ‖wStarK - w_k‖ ≤ R₁ := by rw [norm_sub_rev]; exact hb.2.2.2.1
  have hpot_le : admmPotential ρ wStarK (fun i ↦ -gradient (F_k.P i.succ) wStarK)
      (fun _ ↦ w_k) (fun i ↦ -gradient (F_k.P i.succ) w_k) ≤
      ∑ i : Fin n, (((ρ i) ^ 2 + L₁ ^ 2) / (2 * ρ i)) * R₁ ^ 2 := by
    rw [admmPotential_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdiff_sq : ‖wStarK - w_k‖ ^ 2 ≤ R₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff_le 2
    have hglip := hL₁_lip k i.succ wStarK hb.2.2.2.2 w_k hb.2.1
    have hgrad_le : ‖-gradient (F_k.P i.succ) wStarK - (-gradient (F_k.P i.succ) w_k)‖ ≤
        L₁ * R₁ := by
      rw [neg_sub_neg, norm_sub_rev]
      simpa only [F_k, FiniteSumComposite.ofConstrainedFL_P] using
        hglip.trans (mul_le_mul_of_nonneg_left hdiff_le hL₁)
    have hgrad_sq := pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2
    have h1 := mul_le_mul_of_nonneg_left hdiff_sq (show (0 : ℝ) ≤ ρ i / 2 by linarith [hρ i])
    have h2 := mul_le_mul_of_nonneg_left hgrad_sq
      (div_pos zero_lt_one (mul_pos zero_lt_two (hρ i))).le
    have hrhs : (ρ i / 2) * R₁ ^ 2 + (1 / (2 * ρ i)) * (L₁ * R₁) ^ 2 =
        (((ρ i) ^ 2 + L₁ ^ 2) / (2 * ρ i)) * R₁ ^ 2 := by field_simp [(hρ i).ne']
    linarith
  have hsqrt_σ : 2 / Real.sqrt σ = 2 * Real.sqrt ((n + 1 : ℝ) * β) := by
    dsimp [σ]; rw [one_div, Real.sqrt_inv, div_inv_eq_mul]
  have herr_eq : admmPotentialErrCoeff d n σ ρ L₂ =
      (d : ℝ) * ((n + 1 : ℝ) ^ 2 * β / 2 +
        (1 / ((n + 1 : ℝ) * β)) * ∑ i : Fin n, 1 / ((ρ i) ^ 2 + 2 * L₂ ^ 2)) := by
    rw [admmPotentialErrCoeff_def]
    have hsum : ∑ i : Fin n, σ / ((ρ i) ^ 2 + 2 * L₂ ^ 2) =
        σ * ∑ i : Fin n, 1 / ((ρ i) ^ 2 + 2 * L₂ ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; dsimp [σ]
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    congr 2; field_simp [hn1, hβ.ne']
  have hlast_eq : ((n + 1 : ℝ) * d) / (2 * σ) = (n + 1 : ℝ) ^ 2 * d * β / 2 := by
    dsimp [σ]; have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hn1, hβ.ne']
  have hsqrt_pot : Real.sqrt (admmPotential ρ wStarK (fun i ↦ -gradient (F_k.P i.succ) wStarK)
        (fun _ ↦ w_k) (fun i ↦ -gradient (F_k.P i.succ) w_k) +
      admmPotentialErrCoeff d n σ ρ L₂ / (1 - q)) ≤
      Real.sqrt (∑ i : Fin n, (((ρ i) ^ 2 + L₁ ^ 2) / (2 * ρ i)) * R₁ ^ 2 +
        ((d : ℝ) * ((n + 1 : ℝ) ^ 2 * β / 2 +
          (1 / ((n + 1 : ℝ) * β)) * ∑ i : Fin n, 1 / ((ρ i) ^ 2 + 2 * L₂ ^ 2))) / (1 - q)) :=
    Real.sqrt_le_sqrt (add_le_add hpot_le (by rw [herr_eq]))
  have hfac_nn : 0 ≤ 2 * Real.sqrt ((n + 1 : ℝ) * β) * ∑ i : Fin n, (L₂ + ρ i) +
      Real.sqrt (2 * ∑ i : Fin n, ρ i) :=
    add_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ ↦ add_nonneg hL₂ (hρ i).le)) (Real.sqrt_nonneg _)
  rw [admmStopConst_def, totalInnerStopConst_def,
    ← show σ = 1 / ((n + 1 : ℝ) * β) from rfl, hsqrt_σ, hlast_eq]
  exact mul_le_mul_of_nonneg_left (add_le_add hsqrt_pot le_rfl) hfac_nn

private lemma admmIterBound_ofConstrainedFL_le (hP : P.SatisfiesStandingConvex)
    {wStar : PrimalSpace d} {μStar : DualBlockSpace n m} (hSD : P.IsStrongDualPair wStar μStar)
    {sBar β q : ℝ} (hsBar : 0 < sBar) (hβ : 0 < β) (hq : q < 1) {ρ : Fin n → ℝ}
    (hρ : ∀ i, 0 < ρ i) {w0 : PrimalSpace d} {μ0 : DualBlockSpace n m}
    {w : ℕ → PrimalSpace d} {μ : ℕ → DualBlockSpace n m}
    (horb : P.IsProxALOrbit w0 μ0 sBar β w μ) {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hL₁_lip : ∀ k : ℕ, ∀ i : Fin (n + 1),
      ∀ x ∈ outerCompactSet d w0 μ0 wStar μStar sBar β,
      ∀ y ∈ outerCompactSet d w0 μ0 wStar μStar sBar β,
        ‖gradient (P.merit β (w k) (μ k) i) x - gradient (P.merit β (w k) (μ k) i) y‖ ≤
          L₁ * ‖x - y‖)
    {Kmax k : ℕ} (hk : k ≤ Kmax) :
    admmIterBound (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k))
        (1 / ((n + 1 : ℝ) * β)) q ρ (w k) (P.exactSubMinimizer β (w k) (μ k)) L₂
        (outerStepTol sBar k) ≤
      totalInnerPerRoundBound d n sBar β q ρ
        (outerBoundRadius d w0 μ0 wStar μStar sBar β) L₁ L₂ Kmax := by
  let F_k := FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)
  let σ : ℝ := 1 / ((n + 1 : ℝ) * β)
  let R₁ := outerBoundRadius d w0 μ0 wStar μStar sBar β
  let A_k : ℝ :=
    (n + 1 : ℝ) + admmStopConst F_k σ q ρ (w k) (P.exactSubMinimizer β (w k) (μ k)) L₂
  let ABar : ℝ := (n + 1 : ℝ) + totalInnerStopConst d n β q ρ R₁ L₁ L₂
  let qr : ℝ := admmContractFactor q σ ρ L₂
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hb_k_nn : 0 ≤ admmStopConst F_k σ q ρ (w k) (P.exactSubMinimizer β (w k) (μ k)) L₂ :=
    admmStopConst_nonneg _ _ _ (fun i ↦ (hρ i).le) hL₂ _ _
  have hb_le := P.admmStopConst_ofConstrainedFL_le hP hSD hsBar.le hβ q hρ horb hL₁ hL₂
    hL₁_lip k
  have hAk_pos : 0 < A_k := by dsimp [A_k]; positivity
  have hAk_le : A_k ≤ ABar := add_le_add le_rfl hb_le
  have hABar_pos : 0 < ABar := lt_of_lt_of_le hAk_pos hAk_le
  have hk_sq : ((k : ℝ) + 1) ^ 2 ≤ ((Kmax : ℝ) + 1) ^ 2 := by
    have hk_r : (k : ℝ) + 1 ≤ (Kmax : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
    nlinarith [show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity]
  have harg_le : sBar / (ABar * ((Kmax : ℝ) + 1) ^ 2) ≤ outerStepTol sBar k / A_k := by
    rw [outerStepTol_def, div_div]
    have hden : ((k : ℝ) + 1) ^ 2 * A_k ≤ ABar * ((Kmax : ℝ) + 1) ^ 2 := by
      rw [mul_comm]
      exact mul_le_mul hAk_le hk_sq (by positivity) hABar_pos.le
    exact div_le_div_of_nonneg_left hsBar.le (by positivity) hden
  have hlog_neg : Real.log qr < 0 :=
    Real.log_neg (admmContractFactor_pos q hσ_pos hρ L₂) (admmContractFactor_lt_one hq hσ_pos hρ L₂)
  have hneg_log_pos : 0 < -Real.log qr := neg_pos.mpr hlog_neg
  have hlog_le : Real.log (sBar / (ABar * ((Kmax : ℝ) + 1) ^ 2)) ≤
      Real.log (outerStepTol sBar k / A_k) :=
    Real.log_le_log (by positivity) harg_le
  have hlog_inv : -Real.log (sBar / (ABar * ((Kmax : ℝ) + 1) ^ 2)) =
      Real.log (ABar * ((Kmax : ℝ) + 1) ^ 2 / sBar) := by
    rw [← Real.log_inv, inv_div]
  have hineq : 2 * Real.log (outerStepTol sBar k / A_k) / Real.log qr ≤
      2 * Real.log (ABar * ((Kmax : ℝ) + 1) ^ 2 / sBar) / (-Real.log qr) := by
    rw [show 2 * Real.log (outerStepTol sBar k / A_k) / Real.log qr =
        2 * (-Real.log (outerStepTol sBar k / A_k)) / (-Real.log qr) by
      field_simp [hneg_log_pos.ne', hlog_neg.ne']]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [hlog_le, hlog_inv]) zero_le_two)
      hneg_log_pos.le
  rw [admmIterBound_def, totalInnerPerRoundBound_def]
  exact Nat.ceil_mono hineq

private lemma exists_uniform_lipschitz_Q1_Q2 (hP : P.SatisfiesStandingConvex)
    (hLip : P.HasLocallyLipschitzGrads) {wStar : PrimalSpace d} {μStar : DualBlockSpace n m}
    (hSD : P.IsStrongDualPair wStar μStar) {sBar β q : ℝ} (hsBar : 0 ≤ sBar) (hβ : 0 < β)
    (hq0 : 0 ≤ q) (hq1 : q < 1) {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    {w0 : PrimalSpace d} {μ0 : DualBlockSpace n m}
    {w : ℕ → PrimalSpace d} {μ : ℕ → DualBlockSpace n m}
    (horb : P.IsProxALOrbit w0 μ0 sBar β w μ) :
    ∃ L₁ > 0, ∃ L₂ > 0,
      (∀ k : ℕ, ∀ i : Fin (n + 1),
        ∀ x ∈ outerCompactSet d w0 μ0 wStar μStar sBar β,
        ∀ y ∈ outerCompactSet d w0 μ0 wStar μStar sBar β,
          ‖gradient (P.merit β (w k) (μ k) i) x - gradient (P.merit β (w k) (μ k) i) y‖ ≤
            L₁ * ‖x - y‖) ∧
      (∀ k : ℕ, ∀ i : Fin (n + 1),
        ∀ x ∈ totalInnerCompactSet d w0 μ0 wStar μStar sBar β q ρ L₁,
        ∀ y ∈ totalInnerCompactSet d w0 μ0 wStar μStar sBar β q ρ L₁,
          ‖gradient (P.merit β (w k) (μ k) i) x - gradient (P.merit β (w k) (μ k) i) y‖ ≤
            L₂ * ‖x - y‖) := by
  have hR₁_nn := outerBoundRadius_nonneg d w0 μ0 wStar μStar hsBar hβ.le
  have hwStar_mem := wStar_mem_outerCompactSet d w0 μ0 wStar μStar hsBar hβ.le
  obtain ⟨L₁, hL₁_pos, hL₁⟩ := P.exists_uniform_merit_lip_on_compact_convex
    (convex_outerCompactSet d w0 μ0 wStar μStar sBar β)
    (isCompact_outerCompactSet d w0 μ0 wStar μStar sBar β)
    ⟨wStar, hwStar_mem⟩ hP hLip hβ μStar hR₁_nn
  have hwStar_mem2 : wStar ∈ totalInnerCompactSet d w0 μ0 wStar μStar sBar β q ρ L₁ :=
    outerCompactSet_subset_totalInnerCompactSet d w0 μ0 wStar μStar sBar hβ.le
      (by nlinarith) hρ L₁ hwStar_mem
  obtain ⟨L₂, hL₂_pos, hL₂⟩ := P.exists_uniform_merit_lip_on_compact_convex
    (convex_totalInnerCompactSet d w0 μ0 wStar μStar sBar β q ρ L₁)
    (isCompact_totalInnerCompactSet d w0 μ0 wStar μStar sBar β q ρ L₁)
    ⟨wStar, hwStar_mem2⟩ hP hLip hβ μStar hR₁_nn
  refine ⟨L₁, hL₁_pos, L₂, hL₂_pos, fun k i x hx y hy ↦ ?_, fun k i x hx y hy ↦ ?_⟩
  · exact hL₁ (P.outerIterates_bound hP hSD hsBar hβ horb k).2.2.1 i x hx y hy
  · exact hL₂ (P.outerIterates_bound hP hSD hsBar hβ horb k).2.2.1 i x hx y hy

/-- Explicit quantitative bound on the total number of inner ADMM iterations required before
Algorithm 1 reaches an `(ε₁, ε₂)`-optimal solution (`thm:outer-complex`(b),
`def:specific-total-inner`). -/
theorem total_inner_complexity_bound (hP : P.SatisfiesStandingConvex)
    (hLip : P.HasLocallyLipschitzGrads) {wStar : PrimalSpace d} {μStar : DualBlockSpace n m}
    (hSD : P.IsStrongDualPair wStar μStar) {sBar β q : ℝ} (hsBar : 0 < sBar) (hβ : 0 < β)
    (hq0 : 0 ≤ q) (hq1 : q < 1) {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    {w0 : PrimalSpace d} {μ0 : DualBlockSpace n m}
    {w : ℕ → PrimalSpace d} {μ : ℕ → DualBlockSpace n m}
    (horb : P.IsProxALOrbit w0 μ0 sBar β w μ)
    {wInner : ℕ → ℕ → PrimalSpace d} {uInner lamInner : ℕ → ℕ → Fin n → PrimalSpace d}
    (hin_orb : ∀ k : ℕ, (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).IsInexactADMMOrbit
      (w k) q ρ (wInner k) (uInner k) (lamInner k))
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ L₁ > 0, ∃ L₂ > 0,
      let Kmax := 2 * Nat.ceil (outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂)
      ∃ kStop ∈ Finset.Icc
          (Nat.ceil (outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂)) Kmax,
        ∃ T : ℕ → ℕ,
          outerStopCond w μ sBar β ε₁ ε₂ kStop ∧
          P.IsEpsOptimal ε₁ ε₂ (w (kStop + 1)) (μ (kStop + 1)) ∧
          (∀ k ≤ kStop,
            T k ≤ totalInnerPerRoundBound d n sBar β q ρ
                (outerBoundRadius d w0 μ0 wStar μStar sBar β) L₁ L₂ Kmax ∧
              (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).innerStopCond q ρ
                (wInner k) (uInner k) (lamInner k) (outerStepTol sBar k) (T k)) ∧
          ∑ k ∈ Finset.range (kStop + 1), (T k + 1) ≤
            totalInnerComplexBound d n sBar β q ρ
              (outerBoundRadius d w0 μ0 wStar μStar sBar β) L₁ L₂ Kmax := by
  obtain ⟨L₁, hL₁_pos, L₂, hL₂_pos, hL₁_lip, hL₂_lip⟩ :=
    P.exists_uniform_lipschitz_Q1_Q2 hP hLip hSD hsBar.le hβ hq0 hq1 hρ horb
  obtain ⟨kStop, hk_mem, hstop, hopt⟩ :=
    P.outer_complexity_bound hP hSD hsBar hβ horb hε₁ hε₂
  let Kmax := 2 * Nat.ceil (outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂)
  have hkStop_le : kStop ≤ Kmax := (Finset.mem_Icc.mp hk_mem).2
  let T : ℕ → ℕ := fun k ↦ admmIterBound (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k))
    (1 / ((n + 1 : ℝ) * β)) q ρ (w k) (P.exactSubMinimizer β (w k) (μ k)) L₂
    (outerStepTol sBar k)
  refine ⟨L₁, hL₁_pos, L₂, hL₂_pos, kStop, hk_mem, T, hstop, hopt, fun k hk ↦ ?_, ?_⟩
  · have hk_max : k ≤ Kmax := hk.trans hkStop_le
    have hT_le := P.admmIterBound_ofConstrainedFL_le hP hSD hsBar hβ hq1 hρ horb
      hL₁_pos.le hL₂_pos.le hL₁_lip hk_max
    have hreg := FiniteSumComposite.ofConstrainedFL_isRegular P hP hLip hβ (w k) (μ k)
    have hwStar_k := P.isMinOn_ofConstrainedFL_exactSubMinimizer hP hβ (w k) (μ k)
    have hsub := P.innerCompactSet_ofConstrainedFL_subset hP hSD hsBar.le hβ (q := q)
      (by nlinarith [hq0, hq1]) hρ horb hL₁_pos.le hL₁_lip k
    have hL₂_k : ∀ i : Fin (n + 1),
        ∀ x ∈ innerCompactSet (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k))
          (1 / ((n + 1 : ℝ) * β)) q ρ (w k) (P.exactSubMinimizer β (w k) (μ k)),
        ∀ y ∈ innerCompactSet (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k))
          (1 / ((n + 1 : ℝ) * β)) q ρ (w k) (P.exactSubMinimizer β (w k) (μ k)),
          ‖gradient ((FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).P i) x -
            gradient ((FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).P i) y‖ ≤
            L₂ * ‖x - y‖ := fun i x hx y hy ↦ by
      simpa only [FiniteSumComposite.ofConstrainedFL_P] using hL₂_lip k i x (hsub hx) y (hsub hy)
    exact ⟨hT_le, (FiniteSumComposite.ofConstrainedFL P β (w k)
      (μ k)).innerStopCond_admmIterBound_of_uniformLip hreg hq0 hq1 hρ hL₂_pos.le
      (outerStepTol_pos hsBar k) hwStar_k (hin_orb k) hL₂_k⟩
  · let B := totalInnerPerRoundBound d n sBar β q ρ
      (outerBoundRadius d w0 μ0 wStar μStar sBar β) L₁ L₂ Kmax
    have hsum_le : ∑ k ∈ Finset.range (kStop + 1), (T k + 1) ≤
        ∑ _k ∈ Finset.range (kStop + 1), (B + 1) := by
      refine Finset.sum_le_sum fun k hk ↦ Nat.succ_le_succ ?_
      exact P.admmIterBound_ofConstrainedFL_le hP hSD hsBar hβ hq1 hρ horb
        hL₁_pos.le hL₂_pos.le hL₁_lip
        ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hkStop_le)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum_le
    exact hsum_le.trans (Nat.mul_le_mul_right (B + 1) (Nat.succ_le_succ hkStop_le))

private lemma totalInnerComplexBound_bigO_aux {d n : ℕ} {m : Fin (n + 1) → ℕ}
    (w0 : PrimalSpace d) (μ0 : DualBlockSpace n m) (wStar : PrimalSpace d)
    (μStar : DualBlockSpace n m) {sBar β q : ℝ} (hsBar : 0 < sBar) (hβ : 0 < β) (hq1 : q < 1)
    {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) {L₁ L₂ : ℝ} (hL₂ : 0 < L₂) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      ∀ {ε₁ ε₂ : ℝ}, ε₁ ∈ Set.Ioo 0 1 → ε₂ ∈ Set.Ioo 0 1 →
        (totalInnerComplexBound d n sBar β q ρ
            (outerBoundRadius d w0 μ0 wStar μStar sBar β) L₁ L₂
            (2 * Nat.ceil (outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂)) : ℝ) ≤
          (C₁ + C₂ * |Real.log (min ε₁ ε₂)|) * max (ε₁⁻¹ ^ 2) (ε₂⁻¹ ^ 2) := by
  let R₁ := outerBoundRadius d w0 μ0 wStar μStar sBar β
  let A_out : ℝ := sBar +
    Real.sqrt 2 * (outerInitDist w0 μ0 wStar μStar + 4 * Real.sqrt d * sBar * β) / β
  let C_out : ℝ := 2 * A_out ^ 2 + 3
  let ABar : ℝ := (n + 1 : ℝ) + totalInnerStopConst d n β q ρ R₁ L₁ L₂
  let σ : ℝ := 1 / ((n + 1 : ℝ) * β)
  let qr : ℝ := admmContractFactor q σ ρ L₂
  have hσ_pos : 0 < σ := by dsimp [σ]; positivity
  have hb_nn := totalInnerStopConst_nonneg d n β q hρ R₁ L₁ hL₂.le
  have hABar_pos : 0 < ABar := by dsimp [ABar]; positivity
  have hden_pos : 0 < -Real.log qr := neg_pos.mpr
    (Real.log_neg (admmContractFactor_pos q hσ_pos hρ L₂)
      (admmContractFactor_lt_one hq1 hσ_pos hρ L₂))
  have hC_out_pos : 0 < C_out := by dsimp [C_out]; positivity
  let K_c : ℝ := max 1 (ABar * C_out ^ 2 / sBar)
  have hKc_ge1 : 1 ≤ K_c := le_max_left _ _
  have hKc_pos : 0 < K_c := lt_of_lt_of_le one_pos hKc_ge1
  have hlogKc_nn : 0 ≤ Real.log K_c := Real.log_nonneg hKc_ge1
  let D₁ : ℝ := 2 + 2 * Real.log K_c / (-Real.log qr)
  let D₂ : ℝ := 8 / (-Real.log qr)
  refine ⟨C_out * D₁, by dsimp [D₁]; positivity, C_out * D₂, by dsimp [D₂]; positivity, ?_⟩
  rintro ε₁ ε₂ hε₁ hε₂
  let M : ℝ := max (ε₁⁻¹ ^ 2) (ε₂⁻¹ ^ 2)
  let Kmax := 2 * Nat.ceil (outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂)
  have hM_ge1 : 1 ≤ M := by
    have h1 : 1 ≤ ε₁⁻¹ := (one_le_inv₀ hε₁.1).mpr hε₁.2.le
    exact le_trans (by nlinarith) (le_max_left (ε₁⁻¹ ^ 2) (ε₂⁻¹ ^ 2))
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM_ge1
  have hKmax_le : (Kmax : ℝ) + 1 ≤ C_out * M := by
    have hM_nn : 0 ≤ outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂ := by
      rw [outerComplexBound_def]; positivity
    have hceil := Nat.ceil_lt_add_one hM_nn
    have hMeq : outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂ = A_out ^ 2 * M := by
      rw [outerComplexBound_def]
    push_cast [Kmax]; nlinarith
  have hmin_pos : 0 < min ε₁ ε₂ := lt_min hε₁.1 hε₂.1
  have hmin_lt1 : min ε₁ ε₂ < 1 := lt_of_le_of_lt (min_le_left _ _) hε₁.2
  have hM_eq_min : M = (min ε₁ ε₂)⁻¹ ^ 2 := by
    dsimp [M]
    rcases le_total ε₁ ε₂ with h | h
    · rw [min_eq_left h]
      exact max_eq_left (pow_le_pow_left₀ (inv_nonneg.mpr hε₂.1.le)
        ((inv_le_inv₀ hε₂.1 hε₁.1).mpr h) 2)
    · rw [min_eq_right h]
      exact max_eq_right (pow_le_pow_left₀ (inv_nonneg.mpr hε₁.1.le)
        ((inv_le_inv₀ hε₁.1 hε₂.1).mpr h) 2)
  have hlogM : Real.log M = 2 * |Real.log (min ε₁ ε₂)| := by
    rw [hM_eq_min, Real.log_pow, Real.log_inv,
      abs_of_nonpos (Real.log_nonpos hmin_pos.le hmin_lt1.le)]
    ring
  have harg_le : ABar * ((Kmax : ℝ) + 1) ^ 2 / sBar ≤ K_c * M ^ 2 := by
    have hsq : ((Kmax : ℝ) + 1) ^ 2 ≤ (C_out * M) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hKmax_le 2
    calc ABar * ((Kmax : ℝ) + 1) ^ 2 / sBar
        ≤ ABar * (C_out * M) ^ 2 / sBar :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hABar_pos.le) hsBar.le
      _ = (ABar * C_out ^ 2 / sBar) * M ^ 2 := by ring
      _ ≤ K_c * M ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg M)
  let X : ℝ := 2 * Real.log (ABar * ((Kmax : ℝ) + 1) ^ 2 / sBar) / (-Real.log qr)
  have hX_le : X ≤ 2 * Real.log K_c / (-Real.log qr) + D₂ * |Real.log (min ε₁ ε₂)| := by
    have hlog_le : Real.log (ABar * ((Kmax : ℝ) + 1) ^ 2 / sBar) ≤ Real.log (K_c * M ^ 2) :=
      Real.log_le_log (by positivity) harg_le
    rw [Real.log_mul hKc_pos.ne' (pow_ne_zero 2 hM_pos.ne'), Real.log_pow, hlogM] at hlog_le
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog_le zero_le_two) hden_pos.le
    calc X ≤ 2 * (Real.log K_c + ↑2 * (2 * |Real.log (min ε₁ ε₂)|)) / (-Real.log qr) := hdiv
      _ = 2 * Real.log K_c / (-Real.log qr) + D₂ * |Real.log (min ε₁ ε₂)| := by
          dsimp [D₂]; ring
  have hmaxX_le : max X 0 ≤ 2 * Real.log K_c / (-Real.log qr) + D₂ * |Real.log (min ε₁ ε₂)| :=
    max_le hX_le (by dsimp [D₂]; positivity)
  have hTBar_le :
      (totalInnerPerRoundBound d n sBar β q ρ R₁ L₁ L₂ Kmax : ℝ) + 1 ≤
        D₁ + D₂ * |Real.log (min ε₁ ε₂)| := by
    have hceil : (Nat.ceil X : ℝ) ≤ (Nat.ceil (max X 0) : ℝ) :=
      Nat.cast_le.mpr (Nat.ceil_mono (le_max_left X 0))
    have hceil2 := Nat.ceil_lt_add_one (le_max_right X 0)
    rw [totalInnerPerRoundBound_def]
    change (Nat.ceil X : ℝ) + 1 ≤ D₁ + D₂ * |Real.log (min ε₁ ε₂)|
    dsimp [D₁]; linarith
  have hprod := mul_le_mul hKmax_le hTBar_le (by positivity) (by positivity)
  have hcast : (totalInnerComplexBound d n sBar β q ρ R₁ L₁ L₂ Kmax : ℝ) =
      ((Kmax : ℝ) + 1) *
        ((totalInnerPerRoundBound d n sBar β q ρ R₁ L₁ L₂ Kmax : ℝ) + 1) := by
    rw [totalInnerComplexBound_def, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    congr 1; rw [Nat.cast_add, Nat.cast_one]
  change (totalInnerComplexBound d n sBar β q ρ R₁ L₁ L₂ Kmax : ℝ) ≤ _
  rw [hcast]
  refine hprod.trans_eq ?_; ring

/-- Asymptotic $\widetilde{\mathcal{O}}(\max\{\epsilon_1^{-2}, \epsilon_2^{-2}\})$ total inner
iteration complexity of Algorithm 1 (`thm:outer-complex`(b)), with constants independent of
`ε₁, ε₂`. -/
theorem total_inner_complexity_bigO (hP : P.SatisfiesStandingConvex)
    (hLip : P.HasLocallyLipschitzGrads) {wStar : PrimalSpace d} {μStar : DualBlockSpace n m}
    (hSD : P.IsStrongDualPair wStar μStar) {sBar β q : ℝ} (hsBar : 0 < sBar) (hβ : 0 < β)
    (hq0 : 0 ≤ q) (hq1 : q < 1) {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    {w0 : PrimalSpace d} {μ0 : DualBlockSpace n m}
    {w : ℕ → PrimalSpace d} {μ : ℕ → DualBlockSpace n m}
    (horb : P.IsProxALOrbit w0 μ0 sBar β w μ)
    {wInner : ℕ → ℕ → PrimalSpace d} {uInner lamInner : ℕ → ℕ → Fin n → PrimalSpace d}
    (hin_orb : ∀ k : ℕ, (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).IsInexactADMMOrbit
      (w k) q ρ (wInner k) (uInner k) (lamInner k)) :
    (∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ {ε₁ ε₂ : ℝ}, ε₁ ∈ Set.Ioo 0 1 → ε₂ ∈ Set.Ioo 0 1 →
      ∃ kStop : ℕ, ∃ T : ℕ → ℕ,
        outerStopCond w μ sBar β ε₁ ε₂ kStop ∧
        P.IsEpsOptimal ε₁ ε₂ (w (kStop + 1)) (μ (kStop + 1)) ∧
        (∀ k ≤ kStop,
          (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).innerStopCond q ρ
            (wInner k) (uInner k) (lamInner k) (outerStepTol sBar k) (T k)) ∧
        ((∑ k ∈ Finset.range (kStop + 1), (T k + 1) : ℕ) : ℝ) ≤
          (C₁ + C₂ * |Real.log (min ε₁ ε₂)|) * max (ε₁⁻¹ ^ 2) (ε₂⁻¹ ^ 2)) ∧
    (∃ C > (0 : ℝ), ∀ {ε₁ ε₂ : ℝ},
      ε₁ ∈ Set.Ioc (0 : ℝ) (1 / 2 : ℝ) → ε₂ ∈ Set.Ioc (0 : ℝ) (1 / 2 : ℝ) →
      ∃ kStop : ℕ, ∃ T : ℕ → ℕ,
        outerStopCond w μ sBar β ε₁ ε₂ kStop ∧
        P.IsEpsOptimal ε₁ ε₂ (w (kStop + 1)) (μ (kStop + 1)) ∧
        (∀ k ≤ kStop,
          (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).innerStopCond q ρ
            (wInner k) (uInner k) (lamInner k) (outerStepTol sBar k) (T k)) ∧
        ((∑ k ∈ Finset.range (kStop + 1), (T k + 1) : ℕ) : ℝ) ≤
          C * |Real.log (min ε₁ ε₂)| * max (ε₁⁻¹ ^ 2) (ε₂⁻¹ ^ 2)) := by
  obtain ⟨L₁, hL₁_pos, L₂, hL₂_pos, hL₁_lip, hL₂_lip⟩ :=
    P.exists_uniform_lipschitz_Q1_Q2 hP hLip hSD hsBar.le hβ hq0 hq1 hρ horb
  obtain ⟨C₁, hC₁, C₂, hC₂, hbig⟩ := totalInnerComplexBound_bigO_aux w0 μ0 wStar μStar
    hsBar hβ hq1 hρ hL₂_pos (L₁ := L₁)
  have hpart1 : ∀ {ε₁ ε₂ : ℝ}, ε₁ ∈ Set.Ioo 0 1 → ε₂ ∈ Set.Ioo 0 1 →
      ∃ kStop : ℕ, ∃ T : ℕ → ℕ,
        outerStopCond w μ sBar β ε₁ ε₂ kStop ∧
        P.IsEpsOptimal ε₁ ε₂ (w (kStop + 1)) (μ (kStop + 1)) ∧
        (∀ k ≤ kStop,
          (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).innerStopCond q ρ
            (wInner k) (uInner k) (lamInner k) (outerStepTol sBar k) (T k)) ∧
        ((∑ k ∈ Finset.range (kStop + 1), (T k + 1) : ℕ) : ℝ) ≤
          (C₁ + C₂ * |Real.log (min ε₁ ε₂)|) * max (ε₁⁻¹ ^ 2) (ε₂⁻¹ ^ 2) := by
    intro ε₁ ε₂ hε₁ hε₂
    obtain ⟨kStop, hk_mem, hstop, hopt⟩ :=
      P.outer_complexity_bound hP hSD hsBar hβ horb hε₁.1 hε₂.1
    let Kmax := 2 * Nat.ceil (outerComplexBound d w0 μ0 wStar μStar sBar β ε₁ ε₂)
    have hkStop_le : kStop ≤ Kmax := (Finset.mem_Icc.mp hk_mem).2
    let T : ℕ → ℕ := fun k ↦ admmIterBound (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k))
      (1 / ((n + 1 : ℝ) * β)) q ρ (w k) (P.exactSubMinimizer β (w k) (μ k)) L₂
      (outerStepTol sBar k)
    refine ⟨kStop, T, hstop, hopt, fun k hk ↦ ?_, ?_⟩
    · have hreg := FiniteSumComposite.ofConstrainedFL_isRegular P hP hLip hβ (w k) (μ k)
      have hwStar_k := P.isMinOn_ofConstrainedFL_exactSubMinimizer hP hβ (w k) (μ k)
      have hsub := P.innerCompactSet_ofConstrainedFL_subset hP hSD hsBar.le hβ (q := q)
        (by nlinarith [hq0, hq1]) hρ horb hL₁_pos.le hL₁_lip k
      have hL₂_k : ∀ i : Fin (n + 1),
          ∀ x ∈ innerCompactSet (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k))
            (1 / ((n + 1 : ℝ) * β)) q ρ (w k) (P.exactSubMinimizer β (w k) (μ k)),
          ∀ y ∈ innerCompactSet (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k))
            (1 / ((n + 1 : ℝ) * β)) q ρ (w k) (P.exactSubMinimizer β (w k) (μ k)),
            ‖gradient ((FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).P i) x -
              gradient ((FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).P i) y‖ ≤
              L₂ * ‖x - y‖ := fun i x hx y hy ↦ by
        simpa only [FiniteSumComposite.ofConstrainedFL_P] using hL₂_lip k i x (hsub hx) y (hsub hy)
      exact (FiniteSumComposite.ofConstrainedFL P β (w k)
        (μ k)).innerStopCond_admmIterBound_of_uniformLip hreg hq0 hq1 hρ hL₂_pos.le
        (outerStepTol_pos hsBar k) hwStar_k (hin_orb k) hL₂_k
    · let B := totalInnerPerRoundBound d n sBar β q ρ
        (outerBoundRadius d w0 μ0 wStar μStar sBar β) L₁ L₂ Kmax
      have hsum_nat : ∑ k ∈ Finset.range (kStop + 1), (T k + 1) ≤
          totalInnerComplexBound d n sBar β q ρ
            (outerBoundRadius d w0 μ0 wStar μStar sBar β) L₁ L₂ Kmax := by
        have hs : ∑ k ∈ Finset.range (kStop + 1), (T k + 1) ≤
            ∑ _k ∈ Finset.range (kStop + 1), (B + 1) := by
          refine Finset.sum_le_sum fun k hk ↦ Nat.succ_le_succ ?_
          exact P.admmIterBound_ofConstrainedFL_le hP hSD hsBar hβ hq1 hρ horb
            hL₁_pos.le hL₂_pos.le hL₁_lip
            ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hkStop_le)
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs
        exact hs.trans (Nat.mul_le_mul_right (B + 1) (Nat.succ_le_succ hkStop_le))
      exact (Nat.cast_le (α := ℝ).mpr hsum_nat).trans (hbig hε₁ hε₂)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := C₁ / Real.log 2 + C₂
  refine ⟨⟨C₁, hC₁, C₂, hC₂, hpart1⟩, ⟨C, by dsimp [C]; positivity, ?_⟩⟩
  intro ε₁ ε₂ hε₁ hε₂
  obtain ⟨kStop, T, hstop, hopt, hT, hsum⟩ := hpart1
    ⟨hε₁.1, hε₁.2.trans_lt (by norm_num)⟩ ⟨hε₂.1, hε₂.2.trans_lt (by norm_num)⟩
  have hmin_pos : 0 < min ε₁ ε₂ := lt_min hε₁.1 hε₂.1
  have hmin_le : min ε₁ ε₂ ≤ 1 / 2 := le_trans (min_le_left _ _) hε₁.2
  have hlog_min_ge : Real.log 2 ≤ |Real.log (min ε₁ ε₂)| := by
    have hl := Real.log_le_log hmin_pos hmin_le
    have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [abs_of_nonpos (hl.trans (by linarith))]; linarith
  have hC₁_le : C₁ ≤ (C₁ / Real.log 2) * |Real.log (min ε₁ ε₂)| := by
    have hm := mul_le_mul_of_nonneg_left hlog_min_ge (show (0 : ℝ) ≤ C₁ / Real.log 2 by positivity)
    rwa [div_mul_cancel₀ _ hlog2_pos.ne'] at hm
  have hmax_nn : 0 ≤ max (ε₁⁻¹ ^ 2) (ε₂⁻¹ ^ 2) := le_max_of_le_left (sq_nonneg _)
  have hfac : C₁ + C₂ * |Real.log (min ε₁ ε₂)| ≤ C * |Real.log (min ε₁ ε₂)| := by
    dsimp [C]; linarith
  exact ⟨kStop, T, hstop, hopt, hT,
    hsum.trans (mul_le_mul_of_nonneg_right hfac hmax_nn)⟩

/-- End-to-end coupled complexity theorem (`thm:outer-complex`): for any coupled Algorithm 1 +
Algorithm 2 execution `IsCoupledProxALADMMOrbit` whose inner loop terminates at the first step `T k`
satisfying `(sbpb:stop)`, the algorithm produces an `(ε₁, ε₂)`-optimal solution using at most
$\widetilde{\mathcal{O}}(\max\{\epsilon_1^{-2}, \epsilon_2^{-2}\})$ total inner iterations. -/
theorem coupledOrbit_total_inner_complexity_bigO (hP : P.SatisfiesStandingConvex)
    (hLip : P.HasLocallyLipschitzGrads) {wStar : PrimalSpace d} {μStar : DualBlockSpace n m}
    (hSD : P.IsStrongDualPair wStar μStar) {sBar β q : ℝ} (hsBar : 0 < sBar) (hβ : 0 < β)
    (hq0 : 0 ≤ q) (hq1 : q < 1) {ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i)
    {w0 : PrimalSpace d} {μ0 : DualBlockSpace n m}
    {w : ℕ → PrimalSpace d} {μ : ℕ → DualBlockSpace n m}
    {wInner : ℕ → ℕ → PrimalSpace d} {uInner lamInner : ℕ → ℕ → Fin n → PrimalSpace d}
    {T : ℕ → ℕ}
    (horb : P.IsCoupledProxALADMMOrbit w0 μ0 sBar β q ρ w μ wInner uInner lamInner T)
    (hT_min : ∀ k t : ℕ, t < T k →
      ¬ (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).innerStopCond q ρ
        (wInner k) (uInner k) (lamInner k) (outerStepTol sBar k) t) :
    (∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ {ε₁ ε₂ : ℝ}, ε₁ ∈ Set.Ioo 0 1 → ε₂ ∈ Set.Ioo 0 1 →
      ∃ kStop : ℕ,
        outerStopCond w μ sBar β ε₁ ε₂ kStop ∧
        P.IsEpsOptimal ε₁ ε₂ (w (kStop + 1)) (μ (kStop + 1)) ∧
        ((∑ k ∈ Finset.range (kStop + 1), (T k + 1) : ℕ) : ℝ) ≤
          (C₁ + C₂ * |Real.log (min ε₁ ε₂)|) * max (ε₁⁻¹ ^ 2) (ε₂⁻¹ ^ 2)) ∧
    (∃ C > (0 : ℝ), ∀ {ε₁ ε₂ : ℝ},
      ε₁ ∈ Set.Ioc (0 : ℝ) (1 / 2 : ℝ) → ε₂ ∈ Set.Ioc (0 : ℝ) (1 / 2 : ℝ) →
      ∃ kStop : ℕ,
        outerStopCond w μ sBar β ε₁ ε₂ kStop ∧
        P.IsEpsOptimal ε₁ ε₂ (w (kStop + 1)) (μ (kStop + 1)) ∧
        ((∑ k ∈ Finset.range (kStop + 1), (T k + 1) : ℕ) : ℝ) ≤
          C * |Real.log (min ε₁ ε₂)| * max (ε₁⁻¹ ^ 2) (ε₂⁻¹ ^ 2)) := by
  have hprox := P.isProxALOrbit_of_coupledOrbit hP hLip hβ hq0 hρ horb
  have hin_orb : ∀ k : ℕ, (FiniteSumComposite.ofConstrainedFL P β (w k) (μ k)).IsInexactADMMOrbit
      (w k) q ρ (wInner k) (uInner k) (lamInner k) := fun k ↦
    ((P.isCoupledProxALADMMOrbit_iff _ _ _ _ _ _ _ _ _ _ _ _).mp horb).2.2 k |>.1
  obtain ⟨⟨C₁, hC₁, C₂, hC₂, hp1⟩, ⟨C, hC, hp2⟩⟩ :=
    P.total_inner_complexity_bigO hP hLip hSD hsBar hβ hq0 hq1 hρ hprox hin_orb
  refine ⟨⟨C₁, hC₁, C₂, hC₂, fun {ε₁ ε₂} hε₁ hε₂ ↦ ?_⟩, ⟨C, hC, fun {ε₁ ε₂} hε₁ hε₂ ↦ ?_⟩⟩
  · obtain ⟨kStop, T', hstop, hopt, hT', hsum⟩ := hp1 hε₁ hε₂
    have hT_le : ∀ k ∈ Finset.range (kStop + 1), T k ≤ T' k := fun k hk ↦ by
      by_contra! hlt
      exact hT_min k (T' k) hlt (hT' k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have hsum_nat : ∑ k ∈ Finset.range (kStop + 1), (T k + 1) ≤
        ∑ k ∈ Finset.range (kStop + 1), (T' k + 1) :=
      Finset.sum_le_sum fun k hk ↦ Nat.succ_le_succ (hT_le k hk)
    exact ⟨kStop, hstop, hopt, (Nat.cast_le (α := ℝ).mpr hsum_nat).trans hsum⟩
  · obtain ⟨kStop, T', hstop, hopt, hT', hsum⟩ := hp2 hε₁ hε₂
    have hT_le : ∀ k ∈ Finset.range (kStop + 1), T k ≤ T' k := fun k hk ↦ by
      by_contra! hlt
      exact hT_min k (T' k) hlt (hT' k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have hsum_nat : ∑ k ∈ Finset.range (kStop + 1), (T k + 1) ≤
        ∑ k ∈ Finset.range (kStop + 1), (T' k + 1) :=
      Finset.sum_le_sum fun k hk ↦ Nat.succ_le_succ (hT_le k hk)
    exact ⟨kStop, hstop, hopt, (Nat.cast_le (α := ℝ).mpr hsum_nat).trans hsum⟩

private noncomputable def ceCoupledInnerStep (v₁ : PrimalSpace 5) :
    ℕ → PrimalSpace 5 × (Fin 1 → PrimalSpace 5) × (Fin 1 → PrimalSpace 5)
  | 0 => (0, fun _ ↦ 0, fun _ ↦ 0)
  | 1 => ((1 / 2 : ℝ) • v₁, fun _ ↦ (3 / 4 : ℝ) • v₁, fun _ ↦ (1 / 4 : ℝ) • v₁)
  | 2 => ((1 / 2 : ℝ) • v₁, fun _ ↦ (1 / 8 : ℝ) • v₁, fun _ ↦ (-1 / 8 : ℝ) • v₁)
  | t + 3 =>
    let prev := ceCoupledInnerStep v₁ (t + 2)
    (0, fun _ ↦ (-1 / 2 : ℝ) • prev.2.2 0, fun _ ↦ (1 / 2 : ℝ) • prev.2.2 0)

private lemma ceCoupledInnerStep_cancel (v₁ : PrimalSpace 5) (t : ℕ) :
    (ceCoupledInnerStep v₁ (t + 2)).2.1 0 + (ceCoupledInnerStep v₁ (t + 2)).2.2 0 = 0 := by
  cases t with
  | zero => simp [ceCoupledInnerStep, ← add_smul]; norm_num
  | succ t' =>
    dsimp [ceCoupledInnerStep]
    rw [← add_smul, show (-1 / 2 + 1 / 2 : ℝ) = 0 by norm_num, zero_smul]

/-- Explicit `d = 5, n = 1` coupled counterexample refuting the literal dimension-free radius in
`(def:tcQ)` (`main.tex:1101`) when `d` is omitted from `(n + 1)^3 * d * β^2 / (1 - q^2)` and
`√n` replaces `√d` in `R₁`. -/
theorem exists_coupledOrbit_not_bounded_without_dim :
    ∃ (P : ConstrainedFLProblem 5 1 (fun _ ↦ 1))
      (w : ℕ → PrimalSpace 5) (μ : ℕ → DualBlockSpace 1 (fun _ ↦ 1))
      (wInner : ℕ → ℕ → PrimalSpace 5) (uInner lamInner : ℕ → ℕ → Fin 1 → PrimalSpace 5)
      (T : ℕ → ℕ),
      P.SatisfiesStandingConvex ∧
      P.HasLocallyLipschitzGrads ∧
      P.IsStrongDualPair 0 0 ∧
      P.IsCoupledProxALADMMOrbit 0 0 (1 / 100) (1 / 2) (1 / 2) (fun _ ↦ 1)
        w μ wInner uInner lamInner T ∧
      ∀ u ∈ Metric.closedBall (0 : PrimalSpace 5)
          (outerInitDist (0 : PrimalSpace 5) (0 : DualBlockSpace 1 (fun _ ↦ 1)) 0 0 +
            2 * Real.sqrt (1 : ℕ) * (1 / 100) * (1 / 2)),
        ((1 + 1 : ℝ) ^ 3 * (1 / 2 : ℝ) ^ 2) / (1 - (1 / 2 : ℝ) ^ 2) +
            (1 + 1 : ℝ) * (1 / 2 : ℝ) * ∑ _i : Fin 1,
              (((1 : ℝ) + (1 / ((1 + 1 : ℝ) * (1 / 2 : ℝ))) ^ 2 / 1) *
                (outerInitDist (0 : PrimalSpace 5) (0 : DualBlockSpace 1 (fun _ ↦ 1)) 0 0 +
                  2 * Real.sqrt (1 : ℕ) * (1 / 100) * (1 / 2)) ^ 2) <
          ‖uInner 0 1 0 - u‖ ^ 2 := by
  let P : ConstrainedFLProblem 5 1 (fun _ ↦ 1) :=
    { f := fun _ _ ↦ 0, c := fun _ _ ↦ 0, h := fun _ ↦ 0 }
  let v₁ : PrimalSpace 5 := WithLp.toLp 2 (fun _ : Fin 5 ↦ (1 : ℝ))
  let ρ : Fin 1 → ℝ := fun _ ↦ 1
  let w : ℕ → PrimalSpace 5 := fun _ ↦ 0
  let μ : ℕ → DualBlockSpace 1 (fun _ ↦ 1) := fun _ ↦ 0
  let wInner : ℕ → ℕ → PrimalSpace 5 := fun k t ↦
    if k = 0 then (ceCoupledInnerStep v₁ t).1 else 0
  let uInner : ℕ → ℕ → Fin 1 → PrimalSpace 5 := fun k t ↦
    if k = 0 then (ceCoupledInnerStep v₁ t).2.1 else fun _ ↦ 0
  let lamInner : ℕ → ℕ → Fin 1 → PrimalSpace 5 := fun k t ↦
    if k = 0 then (ceCoupledInnerStep v₁ t).2.2 else fun _ ↦ 0
  let T : ℕ → ℕ := fun k ↦ 2 * k + 7
  have hh_epi : Convex ℝ {p : PrimalSpace 5 × ℝ | P.h p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq a b ha hb _; rw [Set.mem_ofPred] at hp hq ⊢
    change (0 : EReal) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
    change (0 : EReal) ≤ (p.2 : EReal) at hp; change (0 : EReal) ≤ (q.2 : EReal) at hq
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hp hq ⊢; nlinarith
  have hP_conv : P.SatisfiesStandingConvex := by
    rw [P.satisfiesStandingConvex_iff]
    exact ⟨fun _ ↦ ⟨convexOn_const 0 convex_univ, contDiff_const⟩,
      fun _ _ ↦ ⟨convexOn_const 0 convex_univ, contDiff_const⟩,
      ⟨fun _ ↦ by simp [P], ⟨0, by simp [P]⟩⟩, continuous_const.lowerSemicontinuous, hh_epi⟩
  have hP_lip : P.HasLocallyLipschitzGrads := by
    rw [P.hasLocallyLipschitzGrads_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [show gradient (P.f i) = 0 from by ext z; simp [P]]
      exact (LipschitzWith.const (0 : PrimalSpace 5)).locallyLipschitz
    · rw [show fderiv ℝ (P.c i) = 0 from by ext z v; simp [P]]
      exact (LipschitzWith.const
        (0 : PrimalSpace 5 →L[ℝ] EuclideanSpace ℝ (Fin 1))).locallyLipschitz
  have hSD : P.IsStrongDualPair 0 0 := by
    rw [P.isStrongDualPair_iff, P.isPrimalOptimal_iff, P.isDualOptimal_iff]
    have hfeas : P.IsFeasible 0 :=
      (P.isFeasible_iff 0).mpr ⟨by simp [P], fun _ _ ↦ by simp [P]⟩
    have hcost : ∀ z : PrimalSpace 5, P.totalCost z = 0 := fun z ↦ by
      simp [P, totalCost_def, totalObj_def]
    have hdual : ∀ ν : DualBlockSpace 1 (fun _ ↦ 1), P.dualObjective ν = 0 := fun ν ↦ by
      rw [P.dualObjective_def]
      rw [show (fun z : PrimalSpace 5 ↦ (P.lagrangian z ν : EReal) + P.h z) = fun _ ↦ 0 by
        ext z; have htc : P.totalConstraint z = 0 := by ext i j; simp [P, totalConstraint_apply]
        simp [P, lagrangian_def, totalObj_def, htc]]
      exact iInf_const
    exact ⟨⟨hfeas, fun z _ ↦ by rw [hcost, hcost]⟩,
      ⟨zero_mem_dualNonnegCone _ _, fun ν _ ↦ by rw [hdual, hdual]⟩, by rw [hcost, hdual]⟩
  have hF0_eq : FiniteSumComposite.ofConstrainedFL P (1 / 2) 0 0 =
      { P := fun _ z ↦ ‖z‖ ^ 2 / 2, h := fun _ ↦ 0 } := by
    ext i z
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [FiniteSumComposite.ofConstrainedFL_P, merit_zero, meritServer_def,
          PaperLib.Optimization.moreauIneqPenalty_def, P]
        ring
      · simp [FiniteSumComposite.ofConstrainedFL_P, merit_succ, meritClient_def,
          PaperLib.Optimization.moreauIneqPenalty_def, P]
        ring
    · simp [P]
  let F₀ : FiniteSumComposite 5 1 := FiniteSumComposite.ofConstrainedFL P (1 / 2) 0 0
  have hgrad_half : ∀ x : PrimalSpace 5,
      HasGradientAt (fun z : PrimalSpace 5 ↦ ‖z‖ ^ 2 / 2) x x := fun x ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.mpr
      (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (E := PrimalSpace 5) x)
  have hP_half : ∀ i : Fin 2, F₀.P i = fun z ↦ ‖z‖ ^ 2 / 2 := fun i ↦ by
    funext z; rw [show F₀ = { P := fun _ z ↦ ‖z‖ ^ 2 / 2, h := fun _ ↦ 0 } from hF0_eq]
  have hF0_reg : F₀.IsRegular 1 :=
    by simpa only [show (1 / (((1 : ℕ) + 1 : ℝ) * (1 / 2 : ℝ)) : ℝ) = 1 by norm_num] using
      FiniteSumComposite.ofConstrainedFL_isRegular P (β := 1 / 2) hP_conv hP_lip (by norm_num) 0 0
  have hv₁_linf : linfNorm v₁ = 1 := by
    rw [linfNorm_def]; change ‖fun _ : Fin 5 ↦ (1 : ℝ)‖ = 1; rw [pi_norm_const]; norm_num
  have hserv_grad : ∀ (uTilde : Fin 1 → PrimalSpace 5) (z : PrimalSpace 5),
      ((2 : ℝ) • z - uTilde 0) ∈ TauCeti.subdifferential (innerₗ (PrimalSpace 5))
        (F₀.admmServerSub ρ uTilde) z := fun uTilde z ↦ by
    rw [F₀.admmServerSub_eq_smooth_add ρ uTilde, mem_subdifferential_add_coe_iff
        (F₀.convexOn_admmServerSmooth hF0_reg (fun _ ↦ zero_le_one) _)
        (fun y ↦ F₀.hasGradientAt_admmServerSmooth hF0_reg ρ uTilde y)
        (fun _ ↦ by simp [F₀, hF0_eq]) ⟨0, by simp [F₀, hF0_eq]⟩
        (by simpa [P, F₀, hF0_eq] using hh_epi),
      ← (F₀.hasGradientAt_admmServerSmooth hF0_reg ρ uTilde z).gradient]
    have hgrad_serv : gradient (F₀.admmServerSmooth ρ uTilde) z = (2 : ℝ) • z - uTilde 0 := by
      rw [(F₀.hasGradientAt_admmServerSmooth hF0_reg ρ uTilde z).gradient,
        hP_half 0, (hgrad_half z).gradient]
      simp [ρ, two_smul]; abel
    rw [hgrad_serv, show F₀.h = fun _ ↦ ((0 : ℝ) : EReal) by simp [F₀, hF0_eq],
      TauCeti.mem_subdifferential_coe_iff]
    intro x'; simp [sub_self]
  have hcli_grad : ∀ (wNext : PrimalSpace 5) (lamPrev : Fin 1 → PrimalSpace 5) (z : PrimalSpace 5),
      gradient (F₀.admmClientSub ρ wNext lamPrev 0) z = (2 : ℝ) • z + lamPrev 0 - wNext :=
    fun wNext lamPrev z ↦ by
      rw [F₀.gradient_admmClientSub hF0_reg ρ wNext lamPrev 0 z, hP_half (Fin.succ 0),
        (hgrad_half z).gradient]
      simp [ρ, two_smul]; abel
  have horb0 : F₀.IsInexactADMMOrbit 0 (1 / 2) ρ (wInner 0) (uInner 0) (lamInner 0) := by
    rw [F₀.isInexactADMMOrbit_iff]
    refine ⟨rfl, fun _ ↦ rfl, fun i ↦ by
      have h0 : gradient (F₀.P i.succ) 0 = 0 := by rw [hP_half]; exact (hgrad_half 0).gradient
      simp [lamInner, ceCoupledInnerStep, h0], fun t ↦ ?_⟩
    rcases t with _ | _ | t'
    · have huT0 : FiniteSumComposite.admmUTilde ρ (uInner 0 0) (lamInner 0 0) 0 = 0 := by
        rw [FiniteSumComposite.admmUTilde_def]
        change (0 : PrimalSpace 5) + (1 : ℝ)⁻¹ • 0 = 0
        simp
      have hw1 : wInner 0 1 = (1 / 2 : ℝ) • v₁ := rfl
      refine ⟨linfEDist_le_of_mem (hserv_grad _ (wInner 0 1)) ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [huT0, hw1, sub_zero, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul,
          zero_sub, linfNorm_neg, hv₁_linf, FiniteSumComposite.innerStepTol_def, pow_zero]
      · rw [Fin.eq_zero i, hcli_grad (wInner 0 1) (lamInner 0 0) (uInner 0 1 0),
          FiniteSumComposite.innerStepTol_def, pow_zero]
        have hlam0 : lamInner 0 0 0 = 0 := rfl
        have hu1 : uInner 0 1 0 = (3 / 4 : ℝ) • v₁ := rfl
        rw [hlam0, hw1, hu1, add_zero, smul_smul, show (2 : ℝ) * (3 / 4) = 3 / 2 by norm_num,
          ← sub_smul, show (3 / 2 - 1 / 2 : ℝ) = 1 by norm_num, one_smul, hv₁_linf]
      · rw [Fin.eq_zero i]
        dsimp [lamInner, uInner, wInner, ceCoupledInnerStep, ρ]
        rw [zero_add, one_smul, ← sub_smul]; norm_num
    · have huT1 : FiniteSumComposite.admmUTilde ρ (uInner 0 1) (lamInner 0 1) 0 = v₁ := by
        rw [FiniteSumComposite.admmUTilde_def]
        change (3 / 4 : ℝ) • v₁ + (1 : ℝ)⁻¹ • ((1 / 4 : ℝ) • v₁) = v₁
        rw [inv_one, one_smul, ← add_smul]
        norm_num
      have hw2 : wInner 0 2 = (1 / 2 : ℝ) • v₁ := rfl
      refine ⟨linfEDist_le_of_mem (hserv_grad _ (wInner 0 2)) ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [huT1, hw2, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, sub_self,
          sub_zero, linfNorm_zero, FiniteSumComposite.innerStepTol_def]
        positivity
      · rw [Fin.eq_zero i, hcli_grad (wInner 0 2) (lamInner 0 1) (uInner 0 2 0),
          FiniteSumComposite.innerStepTol_def]
        have hlam1 : lamInner 0 1 0 = (1 / 4 : ℝ) • v₁ := rfl
        have hu2 : uInner 0 2 0 = (1 / 8 : ℝ) • v₁ := rfl
        rw [hlam1, hw2, hu2, smul_smul, show (2 : ℝ) * (1 / 8) = 1 / 4 by norm_num,
          ← add_smul, ← sub_smul, show (1 / 4 + 1 / 4 - 1 / 2 : ℝ) = 0 by norm_num, zero_smul,
          linfNorm_zero]
        positivity
      · rw [Fin.eq_zero i]; dsimp [lamInner, uInner, wInner, ceCoupledInnerStep, ρ]
        rw [one_smul, ← sub_smul, ← add_smul]; norm_num
    · have hcan := ceCoupledInnerStep_cancel v₁ t'
      have huT : FiniteSumComposite.admmUTilde ρ
          (uInner 0 (t' + 2)) (lamInner 0 (t' + 2)) 0 = 0 := by
        rw [FiniteSumComposite.admmUTilde_def]
        change (ceCoupledInnerStep v₁ (t' + 2)).2.1 0 +
          (1 : ℝ)⁻¹ • (ceCoupledInnerStep v₁ (t' + 2)).2.2 0 = 0
        rw [inv_one, one_smul, hcan]
      have hw_next : wInner 0 (t' + 3) = 0 := rfl
      refine ⟨linfEDist_le_of_mem (hserv_grad _ (wInner 0 (t' + 3))) ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [huT, hw_next, smul_zero, sub_self, sub_zero, linfNorm_zero,
          FiniteSumComposite.innerStepTol_def]
        positivity
      · rw [Fin.eq_zero i, hcli_grad]
        have hu_n : uInner 0 (t' + 3) 0 = (-1 / 2 : ℝ) • lamInner 0 (t' + 2) 0 := rfl
        rw [hw_next, hu_n, smul_smul, show (2 : ℝ) * (-1 / 2) = -1 by norm_num, neg_one_smul,
          neg_add_cancel, sub_zero, linfNorm_zero, FiniteSumComposite.innerStepTol_def]
        positivity
      · rw [Fin.eq_zero i]
        change (1 / 2 : ℝ) • (ceCoupledInnerStep v₁ (t' + 2)).2.2 0 =
          (ceCoupledInnerStep v₁ (t' + 2)).2.2 0 +
            (1 : ℝ) • ((-1 / 2 : ℝ) • (ceCoupledInnerStep v₁ (t' + 2)).2.2 0 - 0)
        rw [sub_zero, one_smul]
        nth_rw 2 [← one_smul ℝ ((ceCoupledInnerStep v₁ (t' + 2)).2.2 0)]
        rw [← add_smul]
        norm_num
  have hpow4 : ∀ k : ℕ, ((k : ℝ) + 1) ^ 2 ≤ (4 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : ((k : ℝ) + 1 + 1) ^ 2 ≤ 4 * ((k : ℝ) + 1) ^ 2 := by nlinarith
      calc ((k + 1 : ℕ) + 1 : ℝ) ^ 2 = ((k : ℝ) + 1 + 1) ^ 2 := by push_cast; ring
        _ ≤ 4 * ((k : ℝ) + 1) ^ 2 := h1
        _ ≤ 4 * (4 : ℝ) ^ k := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (4 : ℝ) ^ (k + 1) := by rw [pow_succ']
  have hcoupled : P.IsCoupledProxALADMMOrbit 0 0 (1 / 100) (1 / 2) (1 / 2) ρ
      w μ wInner uInner lamInner T := by
    rw [P.isCoupledProxALADMMOrbit_iff]
    refine ⟨rfl, rfl, fun k ↦ ?_⟩
    rcases k with rfl | k'
    · refine ⟨horb0, ?_, rfl, by ext i j; simp [P, totalConstraint_apply, μ]⟩
      rw [F₀.innerStopCond_iff, FiniteSumComposite.innerStepTol_def, Fin.sum_univ_one,
        FiniteSumComposite.admmLocalErr_def]
      have hw8 : wInner 0 (T 0 + 1) = 0 := rfl
      have hcan := ceCoupledInnerStep_cancel v₁ 5
      have hcli0 : gradient (F₀.admmClientSub ρ (wInner 0 (T 0 + 1)) (lamInner 0 (T 0)) 0)
          (wInner 0 (T 0 + 1)) - ρ 0 • (wInner 0 (T 0 + 1) - uInner 0 (T 0) 0) = 0 := by
        rw [hcli_grad, hw8, smul_zero, zero_add, sub_zero, zero_sub, one_smul, sub_neg_eq_add,
          add_comm]
        simpa [lamInner, uInner] using hcan
      simp only [hcli0, linfNorm_zero, add_zero, outerStepTol_def]
      norm_num [T]
    · have hk0 : k' + 1 ≠ 0 := Nat.succ_ne_zero k'
      have hsub_orbit : F₀.IsInexactADMMOrbit 0 (1 / 2) ρ
          (wInner (k' + 1)) (uInner (k' + 1)) (lamInner (k' + 1)) := by
        rw [F₀.isInexactADMMOrbit_iff]
        refine ⟨by simp [wInner], fun _ ↦ by simp [uInner], fun i ↦ by
            have h0 : gradient (F₀.P i.succ) 0 = 0 := by rw [hP_half]; exact (hgrad_half 0).gradient
            simp [lamInner, h0], fun t ↦ ?_⟩
        refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_⟩
        · have huT0 : FiniteSumComposite.admmUTilde ρ
              (uInner (k' + 1) t) (lamInner (k' + 1) t) 0 = 0 := by
            rw [FiniteSumComposite.admmUTilde_def]
            change (if k' + 1 = 0 then (ceCoupledInnerStep v₁ t).2.1 else fun _ ↦ 0) 0 +
              (1 : ℝ)⁻¹ • (if k' + 1 = 0 then (ceCoupledInnerStep v₁ t).2.2 else fun _ ↦ 0) 0 = 0
            simp only [hk0, ↓reduceIte]; simp
          have hw_zt : wInner (k' + 1) (t + 1) = 0 := by simp [wInner]
          have hmem := hserv_grad
            (FiniteSumComposite.admmUTilde ρ (uInner (k' + 1) t) (lamInner (k' + 1) t)) 0
          rw [huT0, smul_zero, sub_self] at hmem
          rw [hw_zt, FiniteSumComposite.innerStepTol_def]
          exact linfEDist_le_of_mem hmem (by rw [sub_self, linfNorm_zero]; positivity)
        · rw [Fin.eq_zero i]; simp only [wInner, uInner, lamInner, hk0, ↓reduceIte]
          rw [hcli_grad]; simp [FiniteSumComposite.innerStepTol_def]
        · simp [lamInner, uInner, wInner]
      refine ⟨hsub_orbit, ?_, by simp [w, wInner],
        by ext i j; simp [P, totalConstraint_apply, μ]⟩
      have hw_z : wInner (k' + 1) (T (k' + 1) + 1) = 0 := by simp [wInner]
      have hu_z : uInner (k' + 1) (T (k' + 1)) 0 = 0 := by simp [uInner]
      have hlam_z : lamInner (k' + 1) (T (k' + 1)) = fun _ ↦ 0 := by simp [lamInner]
      rw [F₀.innerStopCond_iff, FiniteSumComposite.innerStepTol_def, Fin.sum_univ_one,
        FiniteSumComposite.admmLocalErr_def, hw_z, hu_z, hlam_z, hcli_grad]
      simp only [smul_zero, add_zero, sub_zero, linfNorm_zero, outerStepTol_def]
      have h4 : (((k' + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ (4 : ℝ) ^ (k' + 1) := hpow4 (k' + 1)
      have hpow_eq : (1 / 2 : ℝ) ^ (2 * (k' + 1) + 7) = (1 / 128 : ℝ) / (4 : ℝ) ^ (k' + 1) := by
        rw [pow_add, pow_mul, show (1 / 2 : ℝ) ^ 2 = (4 : ℝ)⁻¹ by norm_num, inv_pow,
          show (1 / 2 : ℝ) ^ 7 = 1 / 128 by norm_num, mul_comm, ← div_eq_mul_inv]
      rw [show T (k' + 1) = 2 * (k' + 1) + 7 from rfl, hpow_eq]
      calc (1 / 128 : ℝ) / (4 : ℝ) ^ (k' + 1)
          ≤ (1 / 100 : ℝ) / (4 : ℝ) ^ (k' + 1) :=
            div_le_div_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ (1 / 100 : ℝ) / (((k' + 1 : ℕ) : ℝ) + 1) ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) h4
  refine ⟨P, w, μ, wInner, uInner, lamInner, T, hP_conv, hP_lip, hSD, hcoupled, ?_⟩
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  have hr0 : outerInitDist (0 : PrimalSpace 5) (0 : DualBlockSpace 1 (fun _ ↦ 1)) 0 0 = 0 := by
    rw [outerInitDist_def]; simp
  rw [hr0] at hu ⊢
  have hu_le : ‖u‖ ≤ 1 / 100 := by
    rw [Nat.cast_one, Real.sqrt_one, zero_add] at hu; linarith
  have hu1_sq : ‖uInner 0 1 0‖ ^ 2 = 45 / 16 := by
    have hv₁_sq : ‖v₁‖ ^ 2 = 5 := by rw [EuclideanSpace.norm_sq_eq]; simp [v₁]
    have hu1 : uInner 0 1 0 = (3 / 4 : ℝ) • v₁ := rfl
    rw [hu1, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, hv₁_sq]; norm_num
  have hu1_ge : (33 / 20 : ℝ) < ‖uInner 0 1 0‖ := by
    nlinarith [norm_nonneg (uInner 0 1 0)]
  have hdiff_gt : (41 / 25 : ℝ) < ‖uInner 0 1 0 - u‖ := by
    have htri : ‖uInner 0 1 0‖ ≤ ‖uInner 0 1 0 - u‖ + ‖u‖ := by
      simpa [sub_add_cancel] using norm_add_le (uInner 0 1 0 - u) u
    linarith
  have hdiff_sq : (41 / 25 : ℝ) ^ 2 < ‖uInner 0 1 0 - u‖ ^ 2 := by
    nlinarith [norm_nonneg (uInner 0 1 0 - u)]
  simp only [Nat.cast_one, Real.sqrt_one, zero_add, Fin.sum_univ_one]
  linarith [show ((1 + 1 : ℝ) ^ 3 * (1 / 2 : ℝ) ^ 2) / (1 - (1 / 2 : ℝ) ^ 2) +
      (1 + 1 : ℝ) * (1 / 2 : ℝ) *
        (((1 : ℝ) + (1 / ((1 + 1 : ℝ) * (1 / 2 : ℝ))) ^ 2 / 1) *
          (2 * 1 * (1 / 100) * (1 / 2)) ^ 2) < (41 / 25 : ℝ) ^ 2 by norm_num]

end TotalComplexityProofs

end ConstrainedFLProblem

end Papers.arxiv_2310_10117
