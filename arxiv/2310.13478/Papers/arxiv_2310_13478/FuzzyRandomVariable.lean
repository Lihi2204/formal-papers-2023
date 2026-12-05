module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Gonz\'alez-De La Fuente, Alicia
   Nieto-Reyes, Pedro Ter\'an, "Statistical depth and support medians for fuzzy data",
   arXiv:2310.13478 (2023-10-20), https://arxiv.org/abs/2310.13478. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv-2310.13478/README.md.
-/

public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Probability.Concentration.TalagrandCorollaries
public import Papers.arxiv_2310_13478.FuzzyMetric

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.Affine

/-!
# Fuzzy Random Variables, Univariate Medians, and $L^1$ Optimality

This module formalizes Section 2.3, Section 2.4 univariate median/MAD conventions, and Lemma 5.1
of Luis González-De La Fuente, Alicia Nieto-Reyes, and Pedro Terán (*Statistical depth and support
medians for fuzzy data*, `arXiv:2310.13478v1`, 2023-10-20):

- **Fuzzy random variables (`IsRandomCompactBody`, `IsFuzzyRandomVar`, `MemFuzzyLp`,
  `IsContinuousFuzzyRandomVar`, `IsNonDegenerateFuzzyRV`)**: hitting-set measurability,
  support-function measurability and joint measurability (`measurable_supportFun_prod`),
  $L^1$-integrability, and Fubini identity for `E[ρ₁(U, X)]` (`integral_rhoMetric_one_eq`).
- **Univariate medians and MAD (`medianSet`, `lowerMedian`, `upperMedian`, `midpointMedian`,
  `mad`)**: Galois interval characterization (`medianSet_eq_Icc`), continuous-CDF equality
  (`mem_medianSet_iff_cdf_eq_half`), monotone convergence lemmas across $\alpha$-cuts, and
  $L^1$-minimization equivalence (`mem_medianSet_iff_integral_abs_sub_eq_iInf`, Lemma 5.1).

## Main declarations

- `IsRandomCompactBody`, `IsFuzzyRandomVar`, `MemFuzzyLp`,
  `IsContinuousFuzzyRandomVar`, `IsNonDegenerateFuzzyRV`,
  `measurable_supportFun_at`, `measurable_supportFun_prod`,
  `integral_rhoMetric_one_eq`.
- `medianSet`, `lowerMedian`, `upperMedian`, `midpointMedian`, `mad`,
  `medianSet_eq_Icc`, `mem_medianSet_iff_cdf_eq_half`,
  `mem_medianSet_iff_integral_abs_sub_eq_iInf`.

## Source correspondence

- `Median-20231020bis.tex`:
  - Section 2.3 (lines 211–223): `IsRandomCompactBody`,
    `IsFuzzyRandomVar`, `MemFuzzyLp`, `measurable_supportFun_at`,
    `measurable_supportFun_prod`.
  - Section 2.4 (lines 250–252) & Lemma 5.1 (lines 745–748): `medianSet`,
    `midpointMedian`, `mad`, `mem_medianSet_iff_integral_abs_sub_eq_iInf`.
  - Section 4 (lines 495, 531): `IsNonDegenerateFuzzyRV`,
    `IsContinuousFuzzyRandomVar`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2310_13478

section FuzzyRandomVariables

section FRVDefs

variable {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- A random compact convex body on a measurable space `Ω`: every compact convex test body
`K : ConvexBody E` has measurable hitting set `{ω | ((Γ ω : Set E) ∩ K).Nonempty}`. -/
def IsRandomCompactBody (Γ : Ω → ConvexBody E) : Prop :=
  ∀ K : ConvexBody E, MeasurableSet {ω : Ω | ((Γ ω : Set E) ∩ (K : Set E)).Nonempty}

/-- Definitional unfolding of `FuzzySet.IsRandomCompactBody`. -/
lemma isRandomCompactBody_def (Γ : Ω → ConvexBody E) :
    IsRandomCompactBody Γ ↔
      ∀ K : ConvexBody E, MeasurableSet {ω : Ω | ((Γ ω : Set E) ∩ (K : Set E)).Nonempty} :=
  Iff.rfl

/-- Characterization of `FuzzySet.IsRandomCompactBody`. -/
@[simp, grind =]
lemma isRandomCompactBody_iff {Γ : Ω → ConvexBody E} :
    IsRandomCompactBody Γ ↔
      ∀ K : ConvexBody E, MeasurableSet {ω : Ω | ((Γ ω : Set E) ∩ (K : Set E)).Nonempty} :=
  Iff.rfl

/-- A fuzzy random variable (`L^0[F_c(E)]`): a map `X : Ω → FuzzyConvexBody E` such that every
$\alpha$-level ($\alpha \in [0, 1]$) is a random compact convex body. -/
def IsFuzzyRandomVar (X : Ω → FuzzyConvexBody E) : Prop :=
  ∀ α : Set.Icc (0 : ℝ) 1, IsRandomCompactBody (fun ω ↦ (X ω).alphaCutBody α)

/-- Definitional unfolding of `FuzzySet.IsFuzzyRandomVar`. -/
lemma isFuzzyRandomVar_def (X : Ω → FuzzyConvexBody E) :
    IsFuzzyRandomVar X ↔
      ∀ α : Set.Icc (0 : ℝ) 1, IsRandomCompactBody (fun ω ↦ (X ω).alphaCutBody α) :=
  Iff.rfl

/-- Characterization of `FuzzySet.IsFuzzyRandomVar`. -/
@[simp, grind =]
lemma isFuzzyRandomVar_iff {X : Ω → FuzzyConvexBody E} :
    IsFuzzyRandomVar X ↔
      ∀ α : Set.Icc (0 : ℝ) 1, IsRandomCompactBody (fun ω ↦ (X ω).alphaCutBody α) :=
  Iff.rfl

end FRVDefs

section FRVPredicates

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Membership of a fuzzy random variable `X` in $L^r[\mathcal{F}_c(E)]$ (`1 ≤ r`):
`E[‖X_0‖^r] < ∞`. -/
def MemFuzzyLp (X : Ω → FuzzyConvexBody E) (P : Measure Ω) (r : ℝ) : Prop :=
  IsFuzzyRandomVar X ∧ Integrable (fun ω ↦ (X ω).zeroRadius ^ r) P

/-- Definitional unfolding of `FuzzySet.MemFuzzyLp`. -/
lemma memFuzzyLp_def (X : Ω → FuzzyConvexBody E) (P : Measure Ω) (r : ℝ) :
    MemFuzzyLp X P r ↔
      IsFuzzyRandomVar X ∧ Integrable (fun ω ↦ (X ω).zeroRadius ^ r) P :=
  Iff.rfl

/-- Characterization of `FuzzySet.MemFuzzyLp`. -/
@[simp, grind =]
lemma memFuzzyLp_iff {X : Ω → FuzzyConvexBody E} {P : Measure Ω} {r : ℝ} :
    MemFuzzyLp X P r ↔
      IsFuzzyRandomVar X ∧ Integrable (fun ω ↦ (X ω).zeroRadius ^ r) P :=
  Iff.rfl

/-- The class $C^0[\mathcal{F}_c(E)]$ of fuzzy random variables `X` whose support-function
projections `ω ↦ (X ω).supportFun u α` have continuous cumulative distribution functions for
every `(u, α) ∈ sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1`. -/
def IsContinuousFuzzyRandomVar (X : Ω → FuzzyConvexBody E) (P : Measure Ω) : Prop :=
  IsFuzzyRandomVar X ∧
    ∀ (u : Metric.sphere (0 : E) 1) (α : Set.Icc (0 : ℝ) 1),
      HasContinuousCDF (fun ω ↦ (X ω).supportFun u α) P

/-- Definitional unfolding of `FuzzySet.IsContinuousFuzzyRandomVar`. -/
lemma isContinuousFuzzyRandomVar_def (X : Ω → FuzzyConvexBody E) (P : Measure Ω) :
    IsContinuousFuzzyRandomVar X P ↔
      IsFuzzyRandomVar X ∧
        ∀ (u : Metric.sphere (0 : E) 1) (α : Set.Icc (0 : ℝ) 1),
          HasContinuousCDF (fun ω ↦ (X ω).supportFun u α) P :=
  Iff.rfl

/-- Characterization of `FuzzySet.IsContinuousFuzzyRandomVar`. -/
@[simp, grind =]
lemma isContinuousFuzzyRandomVar_iff {X : Ω → FuzzyConvexBody E} {P : Measure Ω} :
    IsContinuousFuzzyRandomVar X P ↔
      IsFuzzyRandomVar X ∧
        ∀ (u : Metric.sphere (0 : E) 1) (α : Set.Icc (0 : ℝ) 1),
          HasContinuousCDF (fun ω ↦ (X ω).supportFun u α) P :=
  Iff.rfl

/-- A fuzzy random variable `X` is non-degenerate under `P` if it is not `P`-almost surely equal
to any constant `A : FuzzyConvexBody E`. -/
def IsNonDegenerateFuzzyRV (X : Ω → FuzzyConvexBody E) (P : Measure Ω) : Prop :=
  IsFuzzyRandomVar X ∧ ¬ ∃ A : FuzzyConvexBody E, ∀ᵐ ω ∂P, X ω = A

/-- Definitional unfolding of `FuzzySet.IsNonDegenerateFuzzyRV`. -/
lemma isNonDegenerateFuzzyRV_def (X : Ω → FuzzyConvexBody E) (P : Measure Ω) :
    IsNonDegenerateFuzzyRV X P ↔
      IsFuzzyRandomVar X ∧ ¬ ∃ A : FuzzyConvexBody E, ∀ᵐ ω ∂P, X ω = A :=
  Iff.rfl

/-- Characterization of `FuzzySet.IsNonDegenerateFuzzyRV`. -/
@[simp, grind =]
lemma isNonDegenerateFuzzyRV_iff {X : Ω → FuzzyConvexBody E} {P : Measure Ω} :
    IsNonDegenerateFuzzyRV X P ↔
      IsFuzzyRandomVar X ∧ ¬ ∃ A : FuzzyConvexBody E, ∀ᵐ ω ∂P, X ω = A :=
  Iff.rfl

end FRVPredicates

section FRVMeasurability

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- For fixed `u : E` and `α : Set.Icc 0 1`, `ω ↦ (X ω).supportFun u α` is measurable whenever
`X` is a fuzzy random variable. -/
lemma measurable_supportFun_at {X : Ω → FuzzyConvexBody E} (hX : IsFuzzyRandomVar X)
    (u : E) (α : Set.Icc (0 : ℝ) 1) :
    Measurable (fun ω ↦ (X ω).supportFun u α) := by
  refine measurable_of_Ici fun c ↦ ?_
  let H : ℕ → Set E := fun r ↦
    Metric.closedBall (0 : E) (r : ℝ) ∩ {x : E | c ≤ inner ℝ x u}
  have hconv_half : Convex ℝ {x : E | c ≤ inner ℝ x u} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc c = (a + b) * c := by rw [hab, one_mul]
      _ = a * c + b * c := by ring
      _ ≤ a * inner ℝ x u + b * inner ℝ y u :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
  have hclosed_half : IsClosed {x : E | c ≤ inner ℝ x u} :=
    isClosed_le continuous_const (continuous_id.inner continuous_const)
  have hset_eq : (fun ω ↦ (X ω).supportFun u α) ⁻¹' Set.Ici c =
      ⋃ r : ℕ, {ω : Ω | (((X ω).alphaCutBody α : Set E) ∩ H r).Nonempty} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hle
      obtain ⟨x, hx_mem, hx_eq⟩ := (X ω).exists_mem_inner_eq_supportFun u α
      obtain ⟨r, hr⟩ := exists_nat_ge ‖x‖
      refine ⟨r, x, hx_mem, ?_, le_trans hle hx_eq.ge⟩
      rwa [Metric.mem_closedBall, dist_zero_right]
    · rintro ⟨r, x, hx_mem, _, hcx⟩
      exact hcx.trans ((X ω).inner_le_supportFun u hx_mem)
  rw [hset_eq]
  refine MeasurableSet.iUnion fun r ↦ ?_
  by_cases hne : (H r).Nonempty
  · let Kr : ConvexBody E :=
      ⟨H r, (convex_closedBall (0 : E) (r : ℝ)).inter hconv_half,
        (isCompact_closedBall (0 : E) (r : ℝ)).inter_right hclosed_half, hne⟩
    exact hX α Kr
  · have hemp : {ω : Ω | (((X ω).alphaCutBody α : Set E) ∩ H r).Nonempty} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, _, hxH⟩
      exact hne ⟨x, hxH⟩
    rw [hemp]
    exact MeasurableSet.empty

/-- The zero-cut radius `ω ↦ (X ω).zeroRadius` is measurable whenever `X` is a fuzzy random
variable. -/
lemma measurable_zeroRadius {X : Ω → FuzzyConvexBody E} (hX : IsFuzzyRandomVar X) :
    Measurable (fun ω ↦ (X ω).zeroRadius) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : (fun ω ↦ (X ω).zeroRadius) = 0 := by
      ext ω
      have heq : ((X ω).alphaCutBody ⟨0, le_rfl, zero_le_one⟩ : Set E) = {(0 : E)} := by
        ext x
        constructor
        · intro _; exact Subsingleton.elim x 0
        · intro _
          obtain ⟨y, hy⟩ := ((X ω).alphaCutBody ⟨0, le_rfl, zero_le_one⟩).nonempty
          exact (Subsingleton.elim x y) ▸ hy
      dsimp only [Pi.zero_apply]
      rw [FuzzyConvexBody.zeroRadius_def, heq, Set.image_singleton, norm_zero, csSup_singleton]
    rw [hzero]
    exact measurable_const
  · obtain ⟨e0, he0⟩ := exists_ne (0 : E)
    have : Nonempty (Metric.sphere (0 : E) 1) :=
      ⟨⟨‖e0‖⁻¹ • e0, mem_sphere_zero_iff_norm.mpr (by
        have hpos : 0 < ‖e0‖ := norm_pos_iff.mpr he0
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'])⟩⟩
    obtain ⟨s, hs_count, hs_dense⟩ :=
      TopologicalSpace.exists_countable_dense (Metric.sphere (0 : E) 1)
    have : Countable ↑s := hs_count.to_subtype
    obtain ⟨u₀, hu₀⟩ := hs_dense.nonempty
    have : Nonempty ↑s := ⟨⟨u₀, hu₀⟩⟩
    let α₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    have h_eq : (fun ω ↦ (X ω).zeroRadius) =
        fun ω ↦ ⨆ u : ↑s, (X ω).supportFun (u : E) α₀ := by
      ext ω
      have hbdd : BddAbove (Set.range fun u : ↑s ↦ (X ω).supportFun (u : E) α₀) := by
        refine ⟨(X ω).zeroRadius, ?_⟩
        rintro _ ⟨u, rfl⟩
        have hu : ‖((u : Metric.sphere (0 : E) 1) : E)‖ = 1 :=
          mem_sphere_zero_iff_norm.mp u.1.2
        have hle := (X ω).abs_supportFun_le (u : E) α₀
        rw [hu, mul_one] at hle
        exact (le_abs_self _).trans hle
      refine le_antisymm ?_ (ciSup_le fun u ↦ ?_)
      · let A := X ω
        have himg_ne : ((‖·‖) '' (A.alphaCutBody α₀ : Set E)).Nonempty :=
          (A.alphaCutBody α₀).nonempty.image _
        rw [FuzzyConvexBody.zeroRadius_def]
        refine csSup_le himg_ne ?_
        rintro _ ⟨x, hx, rfl⟩
        by_cases hx0 : x = 0
        · subst hx0
          have h0 : 0 ≤ A.supportFun (u₀ : E) α₀ := by
            simpa only [inner_zero_left] using A.inner_le_supportFun (u₀ : E) hx
          simpa only [norm_zero] using h0.trans (le_ciSup hbdd ⟨u₀, hu₀⟩)
        · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          let v : Metric.sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
              inv_mul_cancel₀ hx_pos.ne'])⟩
          have hv_norm : inner ℝ x (v : E) = ‖x‖ := by
            simp only [v, real_inner_smul_right, real_inner_self_eq_norm_sq]
            rw [sq, ← mul_assoc, inv_mul_cancel₀ hx_pos.ne', one_mul]
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨u, hu_mem, hu_dist⟩ :=
            Metric.mem_closure_iff.mp (hs_dense.closure_eq ▸ Set.mem_univ v)
              (ε / (‖x‖ + 1)) (div_pos hε (by positivity))
          rw [dist_comm] at hu_dist
          have hdiff : inner ℝ x (v : E) - inner ℝ x (u : E) ≤ ‖x‖ * dist u v := by
            rw [← inner_sub_right, Subtype.dist_eq, dist_comm, dist_eq_norm]
            exact (le_abs_self _).trans (abs_real_inner_le_norm x ((v : E) - (u : E)))
          have hu_le : inner ℝ x (u : E) ≤ ⨆ w : ↑s, A.supportFun (w : E) α₀ :=
            (A.inner_le_supportFun (u : E) hx).trans (le_ciSup hbdd ⟨u, hu_mem⟩)
          have herr : ‖x‖ * dist u v ≤ ε := by
            have h1 : ‖x‖ * dist u v ≤ ‖x‖ * (ε / (‖x‖ + 1)) :=
              mul_le_mul_of_nonneg_left hu_dist.le hx_pos.le
            have h2 : ‖x‖ * (ε / (‖x‖ + 1)) ≤ (‖x‖ + 1) * (ε / (‖x‖ + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            have h3 : (‖x‖ + 1) * (ε / (‖x‖ + 1)) = ε := mul_div_cancel₀ _ (by positivity)
            linarith
          linarith
      · have hu : ‖((u : Metric.sphere (0 : E) 1) : E)‖ = 1 :=
          mem_sphere_zero_iff_norm.mp u.1.2
        have hle := (X ω).abs_supportFun_le (u : E) α₀
        rw [hu, mul_one] at hle
        exact (le_abs_self _).trans hle
    rw [h_eq]
    exact Measurable.iSup fun u ↦ measurable_supportFun_at hX (u : E) α₀

variable [MeasurableSpace E] [OpensMeasurableSpace E]

omit [FiniteDimensional ℝ E] in
private lemma measurable_supportFun_sphere_at_radius_approx
    {X : Ω → FuzzyConvexBody E} (α : Set.Icc (0 : ℝ) 1)
    (hsupp : ∀ u : E, Measurable (fun ω ↦ (X ω).supportFun u α))
    (hr : Measurable (fun ω ↦ (X ω).zeroRadius))
    (s : Set (Metric.sphere (0 : E) 1)) (v : ↑s) (n : ℕ) :
    Measurable (fun p : Metric.sphere (0 : E) 1 × Ω ↦
      if dist p.1 v.1 < 1 / (n + 1 : ℝ) then (X p.2).supportFun (v.1 : E) α
      else -(X p.2).zeroRadius - 1) := by
  refine Measurable.ite ?_ ((hsupp (v.1 : E)).comp measurable_snd)
    ((hr.comp measurable_snd).neg.sub_const 1)
  exact measurableSet_lt ((continuous_id.dist continuous_const).measurable.comp measurable_fst)
    measurable_const

/-- For fixed `α`, `(u, ω) ↦ (X ω).supportFun u α` is jointly measurable on
`Metric.sphere (0 : E) 1 × Ω`. -/
lemma measurable_supportFun_sphere_prod {X : Ω → FuzzyConvexBody E}
    (hX : IsFuzzyRandomVar X) (α : Set.Icc (0 : ℝ) 1) :
    Measurable (fun p : Metric.sphere (0 : E) 1 × Ω ↦ (X p.2).supportFun p.1 α) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · intro t _
    have hemp : (fun p : Metric.sphere (0 : E) 1 × Ω ↦ (X p.2).supportFun p.1 α) ⁻¹' t = ∅ := by
      ext p
      have hn : ‖(p.1 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp p.1.2
      have h0 : (p.1 : E) = 0 := Subsingleton.elim _ _
      simp [h0] at hn
    rw [hemp]
    exact MeasurableSet.empty
  · obtain ⟨e0, he0⟩ := exists_ne (0 : E)
    have : Nonempty (Metric.sphere (0 : E) 1) :=
      ⟨⟨‖e0‖⁻¹ • e0, mem_sphere_zero_iff_norm.mpr (by
        have hpos : 0 < ‖e0‖ := norm_pos_iff.mpr he0
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'])⟩⟩
    obtain ⟨s, hs_count, hs_dense⟩ :=
      TopologicalSpace.exists_countable_dense (Metric.sphere (0 : E) 1)
    have : Countable ↑s := hs_count.to_subtype
    have : Nonempty ↑s := hs_dense.nonempty.to_subtype
    let term : ℕ → ↑s → Metric.sphere (0 : E) 1 × Ω → ℝ := fun n v p ↦
      if dist p.1 v.1 < 1 / (n + 1 : ℝ) then (X p.2).supportFun (v.1 : E) α
      else -(X p.2).zeroRadius - 1
    let approx : ℕ → Metric.sphere (0 : E) 1 × Ω → ℝ := fun n p ↦ ⨆ v : ↑s, term n v p
    have hmeas_approx : ∀ n, Measurable (approx n) := fun n ↦
      Measurable.iSup fun v ↦
        measurable_supportFun_sphere_at_radius_approx α
          (fun u ↦ measurable_supportFun_at hX u α) (measurable_zeroRadius hX) s v n
    refine measurable_of_tendsto_metrizable hmeas_approx ?_
    rw [tendsto_pi_nhds]
    rintro ⟨u, ω⟩
    have hrad_bound : ∀ v : Metric.sphere (0 : E) 1,
        |(X ω).supportFun v α| ≤ (X ω).zeroRadius := fun v ↦ by
      have hv := mem_sphere_zero_iff_norm.mp v.2
      simpa [hv] using (X ω).abs_supportFun_le (v : E) α
    have hterm_bdd : ∀ n, BddAbove (Set.range fun v : ↑s ↦ term n v (u, ω)) := fun n ↦ by
      refine ⟨(X ω).zeroRadius, ?_⟩
      rintro _ ⟨v, rfl⟩
      dsimp only [term]
      split_ifs
      · exact (le_abs_self _).trans (hrad_bound v.1)
      · linarith [(X ω).zeroRadius_nonneg]
    have hbound_n : ∀ n : ℕ, |approx n (u, ω) - (X ω).supportFun u α| ≤
        (X ω).zeroRadius * (1 / (n + 1 : ℝ)) := by
      intro n
      have hε_pos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      obtain ⟨v₀, hv₀_mem, hv₀_dist⟩ :=
        Metric.mem_closure_iff.mp (hs_dense.closure_eq ▸ Set.mem_univ u)
          (1 / (n + 1 : ℝ)) hε_pos
      have hv₀_dist' : dist u v₀ < 1 / (n + 1 : ℝ) := by simpa [dist_comm] using hv₀_dist
      have hv₀_val : term n ⟨v₀, hv₀_mem⟩ (u, ω) = (X ω).supportFun (v₀ : E) α :=
        ite_eq_left_of_eq_true _ _ (eq_true hv₀_dist')
      have hlower_term : (X ω).supportFun u α - (X ω).zeroRadius * (1 / (n + 1 : ℝ)) ≤
          approx n (u, ω) := by
        have hlip := (X ω).abs_supportFun_sub_le (u : E) (v₀ : E) α
        rw [← dist_eq_norm] at hlip
        have hdist_le : dist (u : E) (v₀ : E) ≤ 1 / (n + 1 : ℝ) := by
          simpa [Subtype.dist_eq] using hv₀_dist'.le
        have hmul : (X ω).zeroRadius * dist (u : E) (v₀ : E) ≤
            (X ω).zeroRadius * (1 / (n + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hdist_le (X ω).zeroRadius_nonneg
        have h1 : (X ω).supportFun u α - (X ω).supportFun v₀ α ≤
            (X ω).zeroRadius * (1 / (n + 1 : ℝ)) := (le_abs_self _).trans (hlip.trans hmul)
        have h2 : (X ω).supportFun v₀ α ≤ approx n (u, ω) :=
          hv₀_val ▸ le_ciSup (hterm_bdd n) ⟨v₀, hv₀_mem⟩
        linarith
      have hupper_term : approx n (u, ω) ≤
          (X ω).supportFun u α + (X ω).zeroRadius * (1 / (n + 1 : ℝ)) := by
        refine ciSup_le fun v ↦ ?_
        dsimp only [term]
        split_ifs with hdv
        · have hlip := (X ω).abs_supportFun_sub_le (v.1 : E) (u : E) α
          rw [← dist_eq_norm] at hlip
          have hdist_le : dist (v.1 : E) (u : E) ≤ 1 / (n + 1 : ℝ) := by
            rw [dist_comm]; simpa [Subtype.dist_eq] using hdv.le
          have hmul : (X ω).zeroRadius * dist (v.1 : E) (u : E) ≤
              (X ω).zeroRadius * (1 / (n + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hdist_le (X ω).zeroRadius_nonneg
          linarith [(le_abs_self _).trans (hlip.trans hmul)]
        · have hneg : -(X ω).zeroRadius ≤ (X ω).supportFun u α := (abs_le.mp (hrad_bound u)).1
          have hmul_nn : 0 ≤ (X ω).zeroRadius * (1 / (n + 1 : ℝ)) :=
            mul_nonneg (X ω).zeroRadius_nonneg hε_pos.le
          linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hrad1 : 0 < (X ω).zeroRadius + 1 := by linarith [(X ω).zeroRadius_nonneg]
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε hrad1)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    refine (hbound_n n).trans_lt ?_
    have h1 : 1 / (n + 1 : ℝ) < ε / ((X ω).zeroRadius + 1) :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hn)).trans_lt hN
    calc (X ω).zeroRadius * (1 / (n + 1 : ℝ))
        ≤ ((X ω).zeroRadius + 1) * (1 / (n + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < ((X ω).zeroRadius + 1) * (ε / ((X ω).zeroRadius + 1)) :=
          mul_lt_mul_of_pos_left h1 hrad1
      _ = ε := mul_div_cancel₀ _ hrad1.ne'

private def dyadicLeftCutFRV (n k : ℕ) : Set.Icc (0 : ℝ) 1 :=
  if k = 0 then ⟨0, le_rfl, zero_le_one⟩
  else
    let γ : ℝ := ((k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    ⟨min 1 (max 0 γ), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma dyadicLeftCutFRV_le (n : ℕ) (α : Set.Icc (0 : ℝ) 1) :
    dyadicLeftCutFRV n (Nat.floor (α.1 * (2 : ℝ) ^ n)) ≤ α := by
  change (dyadicLeftCutFRV n (Nat.floor (α.1 * (2 : ℝ) ^ n))).1 ≤ α.1
  by_cases hk0 : Nat.floor (α.1 * (2 : ℝ) ^ n) = 0
  · simp [dyadicLeftCutFRV, hk0, α.2.1]
  · simp only [dyadicLeftCutFRV, hk0, ↓reduceIte]
    refine (min_le_right _ _).trans (max_le α.2.1 ?_)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_le_iff₀ h2pos]
    have hfl : (Nat.floor (α.1 * (2 : ℝ) ^ n) : ℝ) ≤ α.1 * (2 : ℝ) ^ n :=
      Nat.floor_le (mul_nonneg α.2.1 h2pos.le)
    have hsub : ((Nat.floor (α.1 * (2 : ℝ) ^ n) - 1 : ℕ) : ℝ) ≤
        (Nat.floor (α.1 * (2 : ℝ) ^ n) : ℝ) := by
      exact_mod_cast Nat.sub_le _ 1
    exact hsub.trans hfl

private lemma tendsto_dyadicLeftCutFRV (α : Set.Icc (0 : ℝ) 1) (hα : 0 < α.1) :
    Tendsto (fun n : ℕ ↦ dyadicLeftCutFRV n (Nat.floor (α.1 * (2 : ℝ) ^ n))) atTop (nhds α) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / ε) (1 / α.1))
  refine ⟨N, fun n hn ↦ ?_⟩
  have h2n : (N : ℝ) < (2 : ℝ) ^ n := by
    have hN_lt : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
    exact hN_lt.trans_le (pow_le_pow_right₀ (by norm_num) hn)
  have hN_gt1 : 1 / α.1 < (N : ℝ) := (le_max_right _ _).trans_lt hN
  have h1_lt : 1 < α.1 * (2 : ℝ) ^ n := by
    have := (div_lt_iff₀ hα).mp (hN_gt1.trans h2n)
    linarith
  have hk_ne : Nat.floor (α.1 * (2 : ℝ) ^ n) ≠ 0 := by
    intro h0
    have hlt := Nat.lt_floor_add_one (α.1 * (2 : ℝ) ^ n)
    rw [h0, Nat.cast_zero, zero_add] at hlt
    linarith
  have hsub : (dyadicLeftCutFRV n (Nat.floor (α.1 * (2 : ℝ) ^ n))).1 ≤ α.1 :=
    dyadicLeftCutFRV_le n α
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsub), neg_sub]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h_num : α.1 * (2 : ℝ) ^ n - 2 < ((Nat.floor (α.1 * (2 : ℝ) ^ n) - 1 : ℕ) : ℝ) := by
    have h1 : (Nat.floor (α.1 * (2 : ℝ) ^ n) : ℝ) + 1 > α.1 * (2 : ℝ) ^ n :=
      Nat.lt_floor_add_one _
    have hk1 : 1 ≤ Nat.floor (α.1 * (2 : ℝ) ^ n) := Nat.pos_of_ne_zero hk_ne
    have hcast : ((Nat.floor (α.1 * (2 : ℝ) ^ n) - 1 : ℕ) : ℝ) =
        (Nat.floor (α.1 * (2 : ℝ) ^ n) : ℝ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    linarith
  have hγ_le1 : ((Nat.floor (α.1 * (2 : ℝ) ^ n) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
    rw [div_le_one h2pos]
    have hfl : (Nat.floor (α.1 * (2 : ℝ) ^ n) : ℝ) ≤ α.1 * (2 : ℝ) ^ n :=
      Nat.floor_le (mul_nonneg α.2.1 h2pos.le)
    have hcast : ((Nat.floor (α.1 * (2 : ℝ) ^ n) - 1 : ℕ) : ℝ) ≤
        (Nat.floor (α.1 * (2 : ℝ) ^ n) : ℝ) := by exact_mod_cast Nat.sub_le _ 1
    nlinarith [α.2.2]
  have hγ_nonneg : 0 ≤ ((Nat.floor (α.1 * (2 : ℝ) ^ n) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    positivity
  have hval : (dyadicLeftCutFRV n (Nat.floor (α.1 * (2 : ℝ) ^ n))).1 =
      ((Nat.floor (α.1 * (2 : ℝ) ^ n) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    simp only [dyadicLeftCutFRV, hk_ne, ↓reduceIte, max_eq_right hγ_nonneg, min_eq_right hγ_le1]
  rw [hval]
  have hdiff : α.1 - ((Nat.floor (α.1 * (2 : ℝ) ^ n) - 1 : ℕ) : ℝ) / (2 : ℝ) ^ n <
      2 / (2 : ℝ) ^ n := by
    rw [lt_div_iff₀ h2pos, sub_mul, div_mul_cancel₀ _ h2pos.ne']
    linarith
  have h2_div : 2 / (2 : ℝ) ^ n < ε := by
    have hN_gt2 : 2 / ε < (N : ℝ) := (le_max_left _ _).trans_lt hN
    rw [div_lt_iff₀ hε] at hN_gt2
    rw [div_lt_iff₀ h2pos]
    nlinarith [hN_gt2, h2n]
  exact hdiff.trans h2_div

/-- Joint measurability of `((u, α), ω) ↦ (X ω).supportFun u α` on
`(Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1) × Ω` (Alonso de la Fuente–Terán 2021 /
Krätschmer 2004). -/
theorem measurable_supportFun_prod {X : Ω → FuzzyConvexBody E} (hX : IsFuzzyRandomVar X) :
    Measurable (fun q : (Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1) × Ω ↦
      (X q.2).supportFun q.1.1 q.1.2) := by
  let approx : ℕ → (Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1) × Ω → ℝ := fun n q ↦
    (X q.2).supportFun q.1.1 (dyadicLeftCutFRV n (Nat.floor (q.1.2.1 * (2 : ℝ) ^ n)))
  have hmeas_approx : ∀ n, Measurable (approx n) := by
    intro n
    let kFn : (Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1) × Ω → ℕ :=
      fun q ↦ Nat.floor (q.1.2.1 * (2 : ℝ) ^ n)
    have hk_meas : Measurable kFn :=
      Measurable.nat_floor
        (((measurable_subtype_coe.comp measurable_snd).comp measurable_fst).mul_const _)
    have hk_bound : ∀ q : (Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1) × Ω, kFn q ≤ 2 ^ n := by
      intro q
      refine Nat.floor_le_of_le ?_
      have : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
      calc q.1.2.1 * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right q.1.2.2.2 this
        _ = ((2 ^ n : ℕ) : ℝ) := by simp
    have h_eq : approx n = fun q ↦
        ∑ j ∈ Finset.range (2 ^ n + 1),
          if kFn q = j then (X q.2).supportFun q.1.1 (dyadicLeftCutFRV n j) else 0 := by
      ext q
      have hmem : kFn q ∈ Finset.range (2 ^ n + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hk_bound q))
      rw [Finset.sum_eq_single (kFn q)
        (fun j _ hne ↦ by simp [Ne.symm hne])
        (fun hnot ↦ (hnot hmem).elim)]
      simp only [↓reduceIte, approx, kFn]
    rw [h_eq]
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    refine Measurable.ite (hk_meas (measurableSet_singleton j)) ?_ measurable_const
    exact (measurable_supportFun_sphere_prod hX (dyadicLeftCutFRV n j)).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  refine measurable_of_tendsto_metrizable hmeas_approx ?_
  rw [tendsto_pi_nhds]
  rintro ⟨⟨u, α⟩, ω⟩
  rcases eq_or_lt_of_le α.2.1 with hα0 | hα_pos
  · have hα_eq : α = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hα0.symm
    have hconst : ∀ n, approx n ((u, α), ω) = (X ω).supportFun u α := fun n ↦ by
      simp [approx, hα_eq, dyadicLeftCutFRV]
    simpa only [hconst] using tendsto_const_nhds
  · exact (X ω).tendsto_supportFun_seq_of_le u hα_pos (fun n ↦ dyadicLeftCutFRV_le n α)
      (tendsto_dyadicLeftCutFRV α hα_pos)

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- Support functions of an $L^1$ fuzzy random variable are integrable at every `(u, α)`. -/
lemma integrable_supportFun_at {X : Ω → FuzzyConvexBody E} {P : Measure Ω}
    (hX : MemFuzzyLp X P 1) {u : E} (α : Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω ↦ (X ω).supportFun u α) P := by
  have hmeas : Measurable (fun ω ↦ (X ω).supportFun u α) :=
    measurable_supportFun_at hX.1 u α
  have hbound : Integrable (fun ω ↦ (X ω).zeroRadius * ‖u‖) P := by
    simpa [Real.rpow_one] using hX.2.mul_const ‖u‖
  refine hbound.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  exact (X ω).abs_supportFun_le u α

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- For `U : FuzzyConvexBody E` and `X ∈ L¹[F_c(E)]`, `|s_U(u, α) - s_X(u, α)|` is `P`-integrable
at every `(u, α)`. -/
lemma integrable_abs_supportFun_sub {X : Ω → FuzzyConvexBody E} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemFuzzyLp X P 1)
    (U : FuzzyConvexBody E) (u : Metric.sphere (0 : E) 1) (α : Set.Icc (0 : ℝ) 1) :
    Integrable (fun ω ↦ |U.supportFun u α - (X ω).supportFun u α|) P :=
  ((integrable_const (U.supportFun u α)).sub (integrable_supportFun_at hX α)).abs

section RhoMetricFRV

variable [BorelSpace E]

/-- Measurability of `ω ↦ U.rhoMetric 1 (X ω)` when `X` is a fuzzy random variable. -/
lemma measurable_rhoMetric_one {X : Ω → FuzzyConvexBody E} (hX : IsFuzzyRandomVar X)
    (U : FuzzyConvexBody E) :
    Measurable (fun ω ↦ U.rhoMetric 1 (X ω)) := by
  let f : (Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1) × Ω → ℝ := fun q ↦
    |U.supportFun q.1.1 q.1.2 - (X q.2).supportFun q.1.1 q.1.2|
  have hf_meas : Measurable f :=
    continuous_abs.measurable.comp
      (((measurable_supportFun_pair U).comp measurable_fst).sub
        (measurable_supportFun_prod hX))
  have h_str : StronglyMeasurable (fun ω ↦
      ∫ p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1, f (p, ω) ∂rhoMeasure E) :=
    hf_meas.stronglyMeasurable.integral_prod_left'
  have h_eq : (fun ω ↦ U.rhoMetric 1 (X ω)) = fun ω ↦
      ∫ p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1, f (p, ω) ∂rhoMeasure E := by
    ext ω
    simp [FuzzyConvexBody.rhoMetric_def, Real.rpow_one, f]
  rw [h_eq]
  exact h_str.measurable

/-- Integrability of `ω ↦ U.rhoMetric 1 (X ω)` when `X ∈ L¹[F_c(E)]`. -/
lemma integrable_rhoMetric_one {X : Ω → FuzzyConvexBody E} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemFuzzyLp X P 1) (U : FuzzyConvexBody E) :
    Integrable (fun ω ↦ U.rhoMetric 1 (X ω)) P := by
  have hmeas := measurable_rhoMetric_one hX.1 U
  have hbound : Integrable (fun ω ↦ U.zeroRadius + (X ω).zeroRadius) P :=
    (integrable_const U.zeroRadius).add (by simpa [Real.rpow_one] using hX.2)
  refine hbound.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (FuzzyConvexBody.rhoMetric_nonneg 1 U (X ω))]
  simp only [FuzzyConvexBody.rhoMetric_def, div_one, Real.rpow_one]
  have hint_p := integrable_abs_supportFun_sub_rpow U (X ω) zero_le_one
  simp only [Real.rpow_one] at hint_p
  have hle_const : ∫ p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1,
      |U.supportFun p.1 p.2 - (X ω).supportFun p.1 p.2| ∂rhoMeasure E ≤
      ∫ _ : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1,
        (U.zeroRadius + (X ω).zeroRadius) ∂rhoMeasure E :=
    integral_mono hint_p (integrable_const _) fun p ↦
      abs_supportFun_sub_supportFun_le U (X ω) p.1 p.2
  refine hle_const.trans ?_
  rw [integral_const, smul_eq_mul]
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hzero : TauCeti.Probability.uniformSphereMeasure E = 0 := Subsingleton.elim _ _
    have hrzero : rhoMeasure E = 0 := by simp [rhoMeasure_def, hzero]
    simp [hrzero, add_nonneg U.zeroRadius_nonneg (X ω).zeroRadius_nonneg]
  · simp [Measure.real, measure_univ]

/-- Fubini identity for `E[ρ₁(U, X)]` (`X ∈ L¹[F_c(E)]`). -/
theorem integral_rhoMetric_one_eq {X : Ω → FuzzyConvexBody E} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemFuzzyLp X P 1) (U : FuzzyConvexBody E) :
    ∫ ω, U.rhoMetric 1 (X ω) ∂P =
      ∫ p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1,
        (∫ ω, |U.supportFun p.1 p.2 - (X ω).supportFun p.1 p.2| ∂P) ∂rhoMeasure E := by
  let f : Ω × (Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1) → ℝ := fun q ↦
    |U.supportFun q.2.1 q.2.2 - (X q.1).supportFun q.2.1 q.2.2|
  have hf_meas : Measurable f :=
    continuous_abs.measurable.comp
      (((measurable_supportFun_pair U).comp measurable_snd).sub
        ((measurable_supportFun_prod hX.1).comp (measurable_snd.prodMk measurable_fst)))
  have hf_int : Integrable f (P.prod (rhoMeasure E)) := by
    have hg : Integrable (fun q : Ω × (Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1) ↦
        U.zeroRadius + (X q.1).zeroRadius) (P.prod (rhoMeasure E)) :=
      ((integrable_const U.zeroRadius).add (by simpa [Real.rpow_one] using hX.2)).comp_fst
        (rhoMeasure E)
    refine hg.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards with q
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact abs_supportFun_sub_supportFun_le U (X q.1) q.2.1 q.2.2
  have h1 : ∫ ω, U.rhoMetric 1 (X ω) ∂P =
      ∫ ω, (∫ p : Metric.sphere (0 : E) 1 × Set.Icc (0 : ℝ) 1, f (ω, p) ∂rhoMeasure E) ∂P := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [FuzzyConvexBody.rhoMetric_def, Real.rpow_one, f]
  rw [h1]
  exact integral_integral_swap hf_int

end RhoMetricFRV

end FRVMeasurability

end FuzzyRandomVariables

namespace ProbabilityTheory

section UnivariateMedianAndMAD

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The set of all univariate medians of a measurable real random variable `Z` under `P`:
`{m : ℝ | 1 / 2 ≤ P.real {ω | Z ω ≤ m} ∧ 1 / 2 ≤ P.real {ω | m ≤ Z ω}}`
(`ProbabilityTheory.IsMedian`). -/
def medianSet (P : Measure Ω) (Z : Ω → ℝ) : Set ℝ :=
  {m : ℝ | IsMedian P Z m}

/-- Definitional unfolding of `ProbabilityTheory.medianSet`. -/
lemma medianSet_def (P : Measure Ω) (Z : Ω → ℝ) :
    medianSet P Z = {m : ℝ | IsMedian P Z m} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.medianSet`. -/
@[simp, grind =]
lemma mem_medianSet_iff {P : Measure Ω} {Z : Ω → ℝ} {m : ℝ} :
    m ∈ medianSet P Z ↔ IsMedian P Z m :=
  Iff.rfl

/-- Lower median of a real random variable `Z` under `P`: `sInf {m | 1 / 2 ≤ P(Z ≤ m)}`
(equals `(P.map Z).quantile (1 / 2)` when `Z` is measurable). -/
def lowerMedian (P : Measure Ω) (Z : Ω → ℝ) : ℝ :=
  (P.map Z).quantile (1 / 2)

/-- Definitional unfolding of `ProbabilityTheory.lowerMedian`. -/
lemma lowerMedian_def (P : Measure Ω) (Z : Ω → ℝ) :
    lowerMedian P Z = (P.map Z).quantile (1 / 2) :=
  rfl

/-- Upper median of a real random variable `Z` under `P`: `(P.map Z).upperQuantile (1 / 2)`. -/
def upperMedian (P : Measure Ω) (Z : Ω → ℝ) : ℝ :=
  (P.map Z).upperQuantile (1 / 2)

/-- Definitional unfolding of `ProbabilityTheory.upperMedian`. -/
lemma upperMedian_def (P : Measure Ω) (Z : Ω → ℝ) :
    upperMedian P Z = (P.map Z).upperQuantile (1 / 2) :=
  rfl

/-- Midpoint median convention `\med(Z) = (lowerMedian P Z + upperMedian P Z) / 2`
(Section 2.4, line 250). -/
def midpointMedian (P : Measure Ω) (Z : Ω → ℝ) : ℝ :=
  (lowerMedian P Z + upperMedian P Z) / 2

/-- Definitional unfolding of `ProbabilityTheory.midpointMedian`. -/
lemma midpointMedian_def (P : Measure Ω) (Z : Ω → ℝ) :
    midpointMedian P Z = (lowerMedian P Z + upperMedian P Z) / 2 :=
  rfl

/-- Median absolute deviation `\mathrm{MAD}(Z) = \med(|Z - \med(Z)|)`
(Section 2.4, line 250). -/
def mad (P : Measure Ω) (Z : Ω → ℝ) : ℝ :=
  midpointMedian P (fun ω ↦ |Z ω - midpointMedian P Z|)

/-- Definitional unfolding of `ProbabilityTheory.mad`. -/
lemma mad_def (P : Measure Ω) (Z : Ω → ℝ) :
    mad P Z = midpointMedian P (fun ω ↦ |Z ω - midpointMedian P Z|) :=
  rfl

/-- Negation invariance of `lowerMedian` / `upperMedian`: `lowerMedian P (-Z) = -upperMedian P Z`
and `upperMedian P (-Z) = -lowerMedian P Z`. -/
lemma lowerMedian_neg {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : Measurable Z) :
    lowerMedian P (fun ω ↦ -Z ω) = -upperMedian P Z := by
  rw [lowerMedian_def, upperMedian_def]
  have hmap : P.map (fun ω ↦ -Z ω) = (P.map Z).map (fun x : ℝ ↦ 0 + (-1 : ℝ) * x) := by
    rw [Measure.map_map (by fun_prop) hZ]
    congr 1; ext ω; simp
  rw [hmap, TauCeti.Probability.quantile_map_affine_neg (by norm_num : (-1 : ℝ) < 0)
    (by norm_num) (by norm_num)]
  norm_num

/-- Negation invariance of `upperMedian`: `upperMedian P (-Z) = -lowerMedian P Z`. -/
lemma upperMedian_neg {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : Measurable Z) :
    upperMedian P (fun ω ↦ -Z ω) = -lowerMedian P Z := by
  rw [upperMedian_def, lowerMedian_def]
  have hmap : P.map (fun ω ↦ -Z ω) = (P.map Z).map (fun x : ℝ ↦ 0 + (-1 : ℝ) * x) := by
    rw [Measure.map_map (by fun_prop) hZ]
    congr 1; ext ω; simp
  rw [hmap, TauCeti.Probability.upperQuantile_map_affine_neg (by norm_num : (-1 : ℝ) < 0)
    (by norm_num) (by norm_num)]
  norm_num

/-- Odd symmetry of `midpointMedian`: `midpointMedian P (-Z) = -midpointMedian P Z`. -/
lemma midpointMedian_neg {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : Measurable Z) :
    midpointMedian P (fun ω ↦ -Z ω) = -midpointMedian P Z := by
  rw [midpointMedian_def, midpointMedian_def, lowerMedian_neg hZ, upperMedian_neg hZ]
  ring

/-- Interval characterization of `medianSet P Z`: `medianSet P Z = Set.Icc (lowerMedian P Z)
(upperMedian P Z)` for any measurable `Z` on a probability space. -/
theorem medianSet_eq_Icc {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : Measurable Z) :
    medianSet P Z = Set.Icc (lowerMedian P Z) (upperMedian P Z) := by
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  ext m
  rw [mem_medianSet_iff, isMedian_iff, Set.mem_Icc, lowerMedian_def, upperMedian_def,
    Measure.quantile_le_iff _ (by norm_num) (by norm_num),
    Measure.le_upperQuantile_iff _ (by norm_num) (by norm_num),
    cdf_eq_real, map_measureReal_apply hZ measurableSet_Iic,
    map_measureReal_apply hZ measurableSet_Iio]
  have hpre1 : Z ⁻¹' Set.Iic m = {ω | Z ω ≤ m} := rfl
  have hpre2 : (Z ⁻¹' Set.Iio m)ᶜ = {ω | m ≤ Z ω} := by ext ω; simp
  rw [hpre1, ← hpre2, measureReal_compl (hZ measurableSet_Iio), probReal_univ]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩

/-- `lowerMedian P Z ≤ upperMedian P Z`. -/
lemma lowerMedian_le_upperMedian {P : Measure Ω} {Z : Ω → ℝ} :
    lowerMedian P Z ≤ upperMedian P Z := by
  rw [lowerMedian_def, upperMedian_def]
  exact Measure.quantile_le_upperQuantile (P.map Z) (by norm_num) (by norm_num)

/-- Both `lowerMedian P Z`, `upperMedian P Z`, and `midpointMedian P Z` belong to
`medianSet P Z`. -/
lemma lowerMedian_mem_medianSet {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : Measurable Z) : lowerMedian P Z ∈ medianSet P Z := by
  rw [medianSet_eq_Icc hZ]
  exact ⟨le_rfl, lowerMedian_le_upperMedian⟩

/-- `upperMedian P Z` belongs to `medianSet P Z`. -/
lemma upperMedian_mem_medianSet {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : Measurable Z) : upperMedian P Z ∈ medianSet P Z := by
  rw [medianSet_eq_Icc hZ]
  exact ⟨lowerMedian_le_upperMedian, le_rfl⟩

/-- `midpointMedian P Z` belongs to `medianSet P Z`. -/
lemma midpointMedian_mem_medianSet {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : Measurable Z) : midpointMedian P Z ∈ medianSet P Z := by
  rw [medianSet_eq_Icc hZ, midpointMedian_def]
  have h := lowerMedian_le_upperMedian (P := P) (Z := Z)
  exact ⟨by linarith, by linarith⟩

/-- CDF characterization of `medianSet`: `m ∈ medianSet P Z` implies `1 / 2 ≤ cdf (P.map Z) m`
and `P.real {ω | m ≤ Z ω} ≥ 1 / 2`, and conversely when `P.map Z` has continuous CDF,
`m ∈ medianSet P Z ↔ cdf (P.map Z) m = 1 / 2`. -/
theorem mem_medianSet_iff_cdf_eq_half {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : HasContinuousCDF Z P) (m : ℝ) :
    m ∈ medianSet P Z ↔ cdf (P.map Z) m = 1 / 2 := by
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hns : NullSingletonClass (P.map Z) := hZ.nullSingletonClass_map
  have hlt_eq : P.real {ω | Z ω < m} = cdf (P.map Z) m := by
    change P.real (Z ⁻¹' Set.Iio m) = _
    rw [← map_measureReal_apply_of_aemeasurable hZ.aemeasurable measurableSet_Iio,
      measureReal_congr (Iio_ae_eq_Iic' (hns.measure_singleton m)), cdf_eq_real]
  have hcompl' : P.real {ω | m ≤ Z ω} = 1 - cdf (P.map Z) m := by
    rw [← hlt_eq, show {ω | m ≤ Z ω} = (Z ⁻¹' Set.Iio m)ᶜ by ext ω; simp]
    rw [measureReal_compl₀ (hZ.aemeasurable.nullMeasurableSet_preimage measurableSet_Iio),
      probReal_univ]
    rfl
  have hle_eq : P.real {ω | Z ω ≤ m} = cdf (P.map Z) m := by
    change P.real (Z ⁻¹' Set.Iic m) = _
    rw [cdf_eq_real, ← map_measureReal_apply_of_aemeasurable hZ.aemeasurable
      measurableSet_Iic]
  rw [mem_medianSet_iff, isMedian_iff, hle_eq, hcompl']
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (by linarith) h1, fun h ↦ ⟨h.ge, by linarith⟩⟩

/-- Order preservation of `lowerMedian` and `upperMedian`: if `Y ≤ Z` pointwise, then
`lowerMedian P Y ≤ lowerMedian P Z` and `upperMedian P Y ≤ upperMedian P Z`. -/
lemma lowerMedian_mono {P : Measure Ω} [IsProbabilityMeasure P] {Y Z : Ω → ℝ}
    (hY : Measurable Y) (hZ : Measurable Z) (hle : ∀ ω, Y ω ≤ Z ω) :
    lowerMedian P Y ≤ lowerMedian P Z := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  rw [lowerMedian_def, lowerMedian_def]
  refine (Measure.cdf_le_iff_quantile_le (P.map Y) (P.map Z)).mp ?_ (1 / 2) (by norm_num)
    (by norm_num)
  intro x
  rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hY measurableSet_Iic,
    map_measureReal_apply hZ measurableSet_Iic]
  exact measureReal_mono fun ω hω ↦ (hle ω).trans hω

/-- Order preservation of `upperMedian`. -/
lemma upperMedian_mono {P : Measure Ω} [IsProbabilityMeasure P] {Y Z : Ω → ℝ}
    (hY : Measurable Y) (hZ : Measurable Z) (hle : ∀ ω, Y ω ≤ Z ω) :
    upperMedian P Y ≤ upperMedian P Z := by
  rw [← neg_le_neg_iff, ← lowerMedian_neg hY, ← lowerMedian_neg hZ]
  exact lowerMedian_mono hZ.neg hY.neg fun ω ↦ neg_le_neg (hle ω)

/-- Order preservation of `midpointMedian`. -/
lemma midpointMedian_mono {P : Measure Ω} [IsProbabilityMeasure P] {Y Z : Ω → ℝ}
    (hY : Measurable Y) (hZ : Measurable Z) (hle : ∀ ω, Y ω ≤ Z ω) :
    midpointMedian P Y ≤ midpointMedian P Z := by
  rw [midpointMedian_def, midpointMedian_def]
  exact div_le_div_of_nonneg_right
    (add_le_add (lowerMedian_mono hY hZ hle) (upperMedian_mono hY hZ hle)) (by norm_num)

/-- Monotone left/right limit continuity for `lowerMedian`: if `Y n` increases pointwise to `Z`,
then `Tendsto (fun n ↦ lowerMedian P (Y n)) atTop (nhds (lowerMedian P Z))`. -/
lemma tendsto_lowerMedian_of_monotone {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hY : ∀ n, Measurable (Y n)) (hZ : Measurable Z)
    (hmono : ∀ n ω, Y n ω ≤ Y (n + 1) ω) (hle : ∀ n ω, Y n ω ≤ Z ω)
    (hlim : ∀ ω, Tendsto (fun n ↦ Y n ω) atTop (nhds (Z ω))) :
    Tendsto (fun n ↦ lowerMedian P (Y n)) atTop (nhds (lowerMedian P Z)) := by
  have hseq_le : ∀ n, lowerMedian P (Y n) ≤ lowerMedian P Z := fun n ↦
    lowerMedian_mono (hY n) hZ (hle n)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ Filter.Eventually.of_forall fun n ↦
    (hseq_le n).trans_lt hb⟩
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have ha_lt : P.real {ω | Z ω ≤ a} < 1 / 2 := by
    have hcdf : cdf (P.map Z) a < 1 / 2 := by
      rw [← Measure.lt_quantile_iff (P.map Z) (by norm_num) (by norm_num)]
      exact ha
    rwa [cdf_eq_real, map_measureReal_apply hZ measurableSet_Iic] at hcdf
  let S : ℕ → Set Ω := fun n ↦ {ω | Y n ω ≤ a}
  have hS_anti : Antitone S := fun m n hmn ω hω ↦
    le_trans (monotone_nat_of_le_succ (fun k ↦ hmono k ω) hmn) hω
  have hS_inter : (⋂ n, S n) = {ω | Z ω ≤ a} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, S]
    exact ⟨fun h ↦ le_of_tendsto (hlim ω) (Filter.Eventually.of_forall h),
      fun h n ↦ (hle n ω).trans h⟩
  have ht := (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
    (tendsto_measure_iInter_atTop
      (fun n ↦ (measurableSet_le (hY n) measurable_const).nullMeasurableSet)
      hS_anti ⟨0, measure_ne_top P _⟩)
  rw [hS_inter] at ht
  obtain ⟨N, hN⟩ := (ht.eventually (Iio_mem_nhds ha_lt)).exists_forall_of_atTop
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have hP_lt : P.real (S n) < 1 / 2 := hN n hn
  have : IsProbabilityMeasure (P.map (Y n)) :=
    (Measure.isProbabilityMeasure_map_iff (hY n).aemeasurable).mpr inferInstance
  have hcdf_n : cdf (P.map (Y n)) a < 1 / 2 := by
    rwa [cdf_eq_real, map_measureReal_apply (hY n) measurableSet_Iic]
  rw [lowerMedian_def, Measure.lt_quantile_iff (P.map (Y n)) (by norm_num) (by norm_num)]
  exact hcdf_n

/-- Monotone limit continuity for `upperMedian` under decreasing sequences `Y n ↓ Z`. -/
lemma tendsto_upperMedian_of_antitone {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hY : ∀ n, Measurable (Y n)) (hZ : Measurable Z)
    (hanti : ∀ n ω, Y (n + 1) ω ≤ Y n ω) (hge : ∀ n ω, Z ω ≤ Y n ω)
    (hlim : ∀ ω, Tendsto (fun n ↦ Y n ω) atTop (nhds (Z ω))) :
    Tendsto (fun n ↦ upperMedian P (Y n)) atTop (nhds (upperMedian P Z)) := by
  have hneg := tendsto_lowerMedian_of_monotone (P := P) (fun n ↦ (hY n).neg) hZ.neg
    (fun n ω ↦ neg_le_neg (hanti n ω)) (fun n ω ↦ neg_le_neg (hge n ω))
    fun ω ↦ (hlim ω).neg
  have heq : (fun n ↦ upperMedian P (Y n)) = fun n ↦ -lowerMedian P (fun ω ↦ -Y n ω) := by
    ext n; rw [lowerMedian_neg (hY n), neg_neg]
  rw [heq, show upperMedian P Z = -lowerMedian P (fun ω ↦ -Z ω) by
    rw [lowerMedian_neg hZ, neg_neg]]
  exact hneg.neg

private lemma abs_sub_sub_abs_sub_of_le_of_mem {m x z : ℝ} (hmx : m ≤ x) :
    |z - x| - |z - m| =
      Set.indicator (Set.Iic m) (fun _ ↦ x - m) z +
      Set.indicator (Set.Ioc m x) (fun t ↦ x + m - 2 * t) z +
      Set.indicator (Set.Ioi x) (fun _ ↦ m - x) z := by
  rcases le_or_gt z m with hzm | hmz
  · have hzx : z ≤ x := hzm.trans hmx
    have h1 : z ∉ Set.Ioc m x := fun h ↦ hzm.not_gt h.1
    have h2 : z ∉ Set.Ioi x := fun h ↦ hzx.not_gt h
    rw [Set.indicator_of_mem hzm, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
      abs_of_nonpos (sub_nonpos.mpr hzx), abs_of_nonpos (sub_nonpos.mpr hzm)]
    ring
  · by_cases hzx : z ≤ x
    · have h1 : z ∉ Set.Iic m := fun h ↦ hmz.not_ge h
      have h2 : z ∉ Set.Ioi x := fun h ↦ hzx.not_gt h
      have hm_ioc : z ∈ Set.Ioc m x := ⟨hmz, hzx⟩
      rw [Set.indicator_of_notMem h1, Set.indicator_of_mem hm_ioc,
        Set.indicator_of_notMem h2, abs_of_nonpos (sub_nonpos.mpr hzx),
        abs_of_pos (sub_pos.mpr hmz)]
      ring
    · push Not at hzx
      have h1 : z ∉ Set.Iic m := fun h ↦ hmz.not_ge h
      have h2 : z ∉ Set.Ioc m x := fun h ↦ hzx.not_ge h.2
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem hzx,
        abs_of_pos (sub_pos.mpr hzx), abs_of_pos (sub_pos.mpr hmz)]
      ring

private lemma integral_abs_sub_le_of_isMedian_of_le {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_int : Integrable Z P)
    {m x : ℝ} (hm : IsMedian P Z m) (hmx : m ≤ x) :
    ∫ ω, |Z ω - m| ∂P ≤ ∫ ω, |Z ω - x| ∂P := by
  have hint_m : Integrable (fun ω ↦ |Z ω - m|) P := (hZ_int.sub (integrable_const m)).abs
  have hint_x : Integrable (fun ω ↦ |Z ω - x|) P := (hZ_int.sub (integrable_const x)).abs
  have hle_diff : 0 ≤ ∫ ω, (|Z ω - x| - |Z ω - m|) ∂P := by
    let f1 : Ω → ℝ := (Z ⁻¹' Set.Iic m).indicator (fun _ ↦ x - m)
    let f2 : Ω → ℝ := (Z ⁻¹' Set.Ioc m x).indicator (fun ω ↦ x + m - 2 * Z ω)
    let f3 : Ω → ℝ := (Z ⁻¹' Set.Ioi x).indicator (fun _ ↦ m - x)
    have hsplit : (fun ω ↦ |Z ω - x| - |Z ω - m|) = fun ω ↦ (f1 ω + f2 ω) + f3 ω := by
      ext ω
      dsimp only [f1, f2, f3]
      rcases le_or_gt (Z ω) m with h1 | h1 <;> by_cases h2 : Z ω ≤ x
      · have hm1 : ω ∈ Z ⁻¹' Set.Iic m := h1
        have hm2 : ω ∉ Z ⁻¹' Set.Ioc m x := fun h ↦ h1.not_gt h.1
        have hm3 : ω ∉ Z ⁻¹' Set.Ioi x := fun h ↦ h2.not_gt h
        rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, Set.indicator_of_notMem hm3,
          abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr h1)]
        ring
      · exact absurd (h1.trans hmx) h2
      · have hm1 : ω ∉ Z ⁻¹' Set.Iic m := fun h ↦ h1.not_ge h
        have hm2 : ω ∈ Z ⁻¹' Set.Ioc m x := ⟨h1, h2⟩
        have hm3 : ω ∉ Z ⁻¹' Set.Ioi x := fun h ↦ h2.not_gt h
        rw [Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2, Set.indicator_of_notMem hm3,
          abs_of_nonpos (sub_nonpos.mpr h2), abs_of_pos (sub_pos.mpr h1)]
        ring
      · push Not at h2
        have hm1 : ω ∉ Z ⁻¹' Set.Iic m := fun h ↦ h1.not_ge h
        have hm2 : ω ∉ Z ⁻¹' Set.Ioc m x := fun h ↦ h2.not_ge h.2
        have hm3 : ω ∈ Z ⁻¹' Set.Ioi x := h2
        rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2, Set.indicator_of_mem hm3,
          abs_of_pos (sub_pos.mpr h2), abs_of_pos (sub_pos.mpr h1)]
        ring
    have hf1_int : Integrable f1 P :=
      (integrable_const (x - m)).indicator (hZ_meas measurableSet_Iic)
    have hf2_int : Integrable f2 P :=
      (((integrable_const (x + m)).sub (hZ_int.const_mul 2)).congr
        (Filter.Eventually.of_forall fun ω ↦ rfl)).indicator
        (hZ_meas measurableSet_Ioc)
    have hf3_int : Integrable f3 P :=
      (integrable_const (m - x)).indicator (hZ_meas measurableSet_Ioi)
    rw [hsplit]
    have hadd12 : ∫ ω, ((f1 ω + f2 ω) + f3 ω) ∂P =
        ∫ ω, (f1 ω + f2 ω) ∂P + ∫ ω, f3 ω ∂P :=
      integral_add (hf1_int.add hf2_int) hf3_int
    rw [hadd12, integral_add hf1_int hf2_int]
    have h_f2_ge : (m - x) * P.real (Z ⁻¹' Set.Ioc m x) ≤ ∫ ω, f2 ω ∂P := by
      have hf2_low : Integrable (fun ω ↦ (Z ⁻¹' Set.Ioc m x).indicator (fun _ ↦ m - x) ω) P :=
        (integrable_const (m - x)).indicator (hZ_meas measurableSet_Ioc)
      have hmono : ∫ ω, (Z ⁻¹' Set.Ioc m x).indicator (fun _ ↦ m - x) ω ∂P ≤ ∫ ω, f2 ω ∂P := by
        refine integral_mono hf2_low hf2_int fun ω ↦ ?_
        by_cases hω : ω ∈ Z ⁻¹' Set.Ioc m x
        · rw [Set.indicator_of_mem hω]
          change m - x ≤ (Z ⁻¹' Set.Ioc m x).indicator (fun ω ↦ x + m - 2 * Z ω) ω
          rw [Set.indicator_of_mem hω]
          have hZx : Z ω ≤ x := hω.2
          linarith
        · simp [f2, hω]
      rwa [integral_indicator_const _ (hZ_meas measurableSet_Ioc), smul_eq_mul, mul_comm] at hmono
    have hI1 : ∫ ω, f1 ω ∂P = (x - m) * P.real (Z ⁻¹' Set.Iic m) := by
      rw [integral_indicator_const _ (hZ_meas measurableSet_Iic), smul_eq_mul, mul_comm]
    have hI3 : ∫ ω, f3 ω ∂P = (m - x) * P.real (Z ⁻¹' Set.Ioi x) := by
      rw [integral_indicator_const _ (hZ_meas measurableSet_Ioi), smul_eq_mul, mul_comm]
    have hdisj1 : Disjoint (Z ⁻¹' Set.Iic m) (Z ⁻¹' Set.Ioc m x) :=
      Set.disjoint_iff_forall_ne.mpr fun ω₁ h₁ ω₂ h₂ heq ↦ by
        subst heq; exact h₁.not_gt h₂.1
    have hdisj2 : Disjoint (Z ⁻¹' Set.Iic m ∪ Z ⁻¹' Set.Ioc m x) (Z ⁻¹' Set.Ioi x) :=
      Set.disjoint_iff_forall_ne.mpr fun ω₁ h₁ ω₂ h₂ heq ↦ by
        subst heq
        rcases h₁ with h₁ | h₁
        · exact (h₁.trans hmx).not_gt h₂
        · exact h₁.2.not_gt h₂
    have hunion : (Z ⁻¹' Set.Iic m ∪ Z ⁻¹' Set.Ioc m x) ∪ Z ⁻¹' Set.Ioi x = Set.univ := by
      ext ω
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi,
        Set.mem_univ, iff_true]
      rcases le_or_gt (Z ω) m with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases le_or_gt (Z ω) x with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr h2
    have hsum_meas : P.real (Z ⁻¹' Set.Iic m) + P.real (Z ⁻¹' Set.Ioc m x) +
        P.real (Z ⁻¹' Set.Ioi x) = 1 := by
      rw [← measureReal_union hdisj1 (hZ_meas measurableSet_Ioc),
        ← measureReal_union hdisj2 (hZ_meas measurableSet_Ioi), hunion, probReal_univ]
    have hm1 : (1 / 2 : ℝ) ≤ P.real (Z ⁻¹' Set.Iic m) := (isMedian_iff _ _ _).mp hm |>.1
    rw [hI1, hI3]
    nlinarith [sub_nonneg.mpr hmx, measureReal_nonneg (μ := P) (s := Z ⁻¹' Set.Ioc m x),
      measureReal_nonneg (μ := P) (s := Z ⁻¹' Set.Ioi x)]
  rw [integral_sub hint_x hint_m] at hle_diff
  linarith

private lemma integral_abs_sub_strict_of_lt_of_gt {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_int : Integrable Z P)
    {m x : ℝ} (hm : IsMedian P Z m) (hmx : m < x) (hx_lt : P.real {ω | x ≤ Z ω} < 1 / 2) :
    ∫ ω, |Z ω - m| ∂P < ∫ ω, |Z ω - x| ∂P := by
  have hint_m : Integrable (fun ω ↦ |Z ω - m|) P := (hZ_int.sub (integrable_const m)).abs
  have hint_x : Integrable (fun ω ↦ |Z ω - x|) P := (hZ_int.sub (integrable_const x)).abs
  let f1 : Ω → ℝ := (Z ⁻¹' Set.Iic m).indicator (fun _ ↦ x - m)
  let f2 : Ω → ℝ := (Z ⁻¹' Set.Ioc m x).indicator (fun ω ↦ x + m - 2 * Z ω)
  let f3 : Ω → ℝ := (Z ⁻¹' Set.Ioi x).indicator (fun _ ↦ m - x)
  have hsplit : (fun ω ↦ |Z ω - x| - |Z ω - m|) = fun ω ↦ (f1 ω + f2 ω) + f3 ω := by
    ext ω
    dsimp only [f1, f2, f3]
    rcases le_or_gt (Z ω) m with h1 | h1 <;> by_cases h2 : Z ω ≤ x
    · have hm1 : ω ∈ Z ⁻¹' Set.Iic m := h1
      have hm2 : ω ∉ Z ⁻¹' Set.Ioc m x := fun h ↦ h1.not_gt h.1
      have hm3 : ω ∉ Z ⁻¹' Set.Ioi x := fun h ↦ h2.not_gt h
      rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, Set.indicator_of_notMem hm3,
        abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr h1)]
      ring
    · exact absurd (h1.trans hmx.le) h2
    · have hm1 : ω ∉ Z ⁻¹' Set.Iic m := fun h ↦ h1.not_ge h
      have hm2 : ω ∈ Z ⁻¹' Set.Ioc m x := ⟨h1, h2⟩
      have hm3 : ω ∉ Z ⁻¹' Set.Ioi x := fun h ↦ h2.not_gt h
      rw [Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2, Set.indicator_of_notMem hm3,
        abs_of_nonpos (sub_nonpos.mpr h2), abs_of_pos (sub_pos.mpr h1)]
      ring
    · push Not at h2
      have hm1 : ω ∉ Z ⁻¹' Set.Iic m := fun h ↦ h1.not_ge h
      have hm2 : ω ∉ Z ⁻¹' Set.Ioc m x := fun h ↦ h2.not_ge h.2
      have hm3 : ω ∈ Z ⁻¹' Set.Ioi x := h2
      rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2, Set.indicator_of_mem hm3,
        abs_of_pos (sub_pos.mpr h2), abs_of_pos (sub_pos.mpr h1)]
      ring
  have hI1 : ∫ ω, f1 ω ∂P = (x - m) * P.real (Z ⁻¹' Set.Iic m) := by
    rw [integral_indicator_const _ (hZ_meas measurableSet_Iic), smul_eq_mul, mul_comm]
  have hI3 : ∫ ω, f3 ω ∂P = (m - x) * P.real (Z ⁻¹' Set.Ioi x) := by
    rw [integral_indicator_const _ (hZ_meas measurableSet_Ioi), smul_eq_mul, mul_comm]
  let g2 : Ω → ℝ := (Z ⁻¹' Set.Ioc m x).indicator (fun _ ↦ m - x)
  let exc : Ω → ℝ := (Z ⁻¹' Set.Ioc m x).indicator (fun ω ↦ 2 * (x - Z ω))
  have hf1_int : Integrable f1 P :=
    (integrable_const (x - m)).indicator (hZ_meas measurableSet_Iic)
  have hg2_int : Integrable g2 P :=
    (integrable_const (m - x)).indicator (hZ_meas measurableSet_Ioc)
  have hexc_int : Integrable exc P :=
    (((integrable_const x).sub hZ_int).const_mul 2).indicator (hZ_meas measurableSet_Ioc)
  have hf3_int : Integrable f3 P :=
    (integrable_const (m - x)).indicator (hZ_meas measurableSet_Ioi)
  have hf2_split : f2 = fun ω ↦ g2 ω + exc ω := by
    ext ω
    by_cases hω : ω ∈ Z ⁻¹' Set.Ioc m x
    · dsimp only [f2, g2, exc]; rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω,
        Set.indicator_of_mem hω]; ring
    · simp [f2, g2, exc, hω]
  have hI2 : ∫ ω, g2 ω ∂P = (m - x) * P.real (Z ⁻¹' Set.Ioc m x) := by
    rw [integral_indicator_const _ (hZ_meas measurableSet_Ioc), smul_eq_mul, mul_comm]
  have hdisj1 : Disjoint (Z ⁻¹' Set.Iic m) (Z ⁻¹' Set.Ioc m x) :=
    Set.disjoint_iff_forall_ne.mpr fun ω₁ h₁ ω₂ h₂ heq ↦ by
      subst heq; exact h₁.not_gt h₂.1
  have hdisj2 : Disjoint (Z ⁻¹' Set.Iic m ∪ Z ⁻¹' Set.Ioc m x) (Z ⁻¹' Set.Ioi x) :=
    Set.disjoint_iff_forall_ne.mpr fun ω₁ h₁ ω₂ h₂ heq ↦ by
      subst heq
      rcases h₁ with h₁ | h₁
      · exact (h₁.trans hmx.le).not_gt h₂
      · exact h₁.2.not_gt h₂
  have hunion : (Z ⁻¹' Set.Iic m ∪ Z ⁻¹' Set.Ioc m x) ∪ Z ⁻¹' Set.Ioi x = Set.univ := by
    ext ω
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi,
      Set.mem_univ, iff_true]
    rcases le_or_gt (Z ω) m with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt (Z ω) x with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  have hsum_meas : P.real (Z ⁻¹' Set.Iic m) + P.real (Z ⁻¹' Set.Ioc m x) +
      P.real (Z ⁻¹' Set.Ioi x) = 1 := by
    rw [← measureReal_union hdisj1 (hZ_meas measurableSet_Ioc),
      ← measureReal_union hdisj2 (hZ_meas measurableSet_Ioi), hunion, probReal_univ]
  have hexc_nonneg : ∀ ω, 0 ≤ exc ω := fun ω ↦ by
    by_cases hω : ω ∈ Z ⁻¹' Set.Ioc m x
    · dsimp only [exc]; rw [Set.indicator_of_mem hω]
      exact mul_nonneg zero_le_two (sub_nonneg.mpr hω.2)
    · simp [exc, hω]
  have hexc_int_nn : 0 ≤ ∫ ω, exc ω ∂P := integral_nonneg hexc_nonneg
  have h_core : 0 ≤ (x - m) * (2 * P.real (Z ⁻¹' Set.Iic m) - 1) := by
    have hm1 : (1 / 2 : ℝ) ≤ P.real (Z ⁻¹' Set.Iic m) := (isMedian_iff _ _ _).mp hm |>.1
    nlinarith [sub_pos.mpr hmx]
  have h_pos : 0 < (x - m) * (2 * P.real (Z ⁻¹' Set.Iic m) - 1) + ∫ ω, exc ω ∂P := by
    by_cases h0 : P (Z ⁻¹' Set.Ioc m x) = 0
    · have hreal0 : P.real (Z ⁻¹' Set.Ioc m x) = 0 := by simp [Measure.real, h0]
      have hIoi_le : P.real (Z ⁻¹' Set.Ioi x) ≤ P.real {ω | x ≤ Z ω} :=
        measureReal_mono fun ω (hω : x < Z ω) ↦ hω.le
      have hIic_gt : 1 / 2 < P.real (Z ⁻¹' Set.Iic m) := by linarith [hsum_meas, hx_lt, hIoi_le]
      have hcore_pos : 0 < (x - m) * (2 * P.real (Z ⁻¹' Set.Iic m) - 1) :=
        mul_pos (sub_pos.mpr hmx) (by linarith)
      linarith
    · by_cases h_strict : 0 < P.real (Z ⁻¹' Set.Ioo m x)
      · have hexc_oo : ∀ ω ∈ Z ⁻¹' Set.Ioo m x, 0 < exc ω := fun ω hω ↦ by
          have hmem : ω ∈ Z ⁻¹' Set.Ioc m x := ⟨hω.1, hω.2.le⟩
          dsimp only [exc]; rw [Set.indicator_of_mem hmem]
          have hZx : Z ω < x := hω.2
          linarith
        have h_int_pos : 0 < ∫ ω, exc ω ∂P := by
          by_contra! hle0
          have heq0 : ∫ ω, exc ω ∂P = 0 := le_antisymm hle0 hexc_int_nn
          rw [integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hexc_nonneg) hexc_int]
            at heq0
          have hsub : Z ⁻¹' Set.Ioo m x ⊆ {ω | exc ω ≠ 0} := fun ω hω ↦ (hexc_oo ω hω).ne'
          have hnull : P {ω | exc ω ≠ 0} = 0 := ae_iff.mp heq0
          have hzero : P.real (Z ⁻¹' Set.Ioo m x) = 0 := by
            simp [Measure.real, measure_mono_null hsub hnull]
          linarith
        linarith
      · push Not at h_strict
        have h0_oo : P (Z ⁻¹' Set.Ioo m x) = 0 := by
          have hnonneg := measureReal_nonneg (μ := P) (s := Z ⁻¹' Set.Ioo m x)
          have hr0 : P.real (Z ⁻¹' Set.Ioo m x) = 0 := le_antisymm h_strict hnonneg
          exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hr0
        have hIoc_eq : P.real (Z ⁻¹' Set.Ioc m x) ≤ P.real (Z ⁻¹' {x}) := by
          have hsub : Z ⁻¹' Set.Ioc m x ⊆ (Z ⁻¹' Set.Ioo m x) ∪ (Z ⁻¹' {x}) := fun ω hω ↦ by
            rcases eq_or_lt_of_le hω.2 with hEq | hLt
            · exact Or.inr hEq
            · exact Or.inl ⟨hω.1, hLt⟩
          have hu := measure_mono (μ := P) hsub
          have hadd := measure_union_le (μ := P) (Z ⁻¹' Set.Ioo m x) (Z ⁻¹' {x})
          rw [h0_oo, zero_add] at hadd
          exact ENNReal.toReal_mono (measure_ne_top _ _) (hu.trans hadd)
        have hIoi_union : Z ⁻¹' {x} ∪ Z ⁻¹' Set.Ioi x = {ω | x ≤ Z ω} := by
          ext ω; simp [le_iff_eq_or_lt, eq_comm]
        have hdisj_x : Disjoint (Z ⁻¹' {x}) (Z ⁻¹' Set.Ioi x) :=
          Set.disjoint_iff_forall_ne.mpr fun ω₁ h₁ ω₂ h₂ heq ↦ by
            subst heq; exact h₁.symm.not_lt h₂
        have hsum_ge : P.real (Z ⁻¹' {x}) + P.real (Z ⁻¹' Set.Ioi x) = P.real {ω | x ≤ Z ω} := by
          rw [← measureReal_union hdisj_x (hZ_meas measurableSet_Ioi), hIoi_union]
        have hIic_gt : 1 / 2 < P.real (Z ⁻¹' Set.Iic m) := by linarith
        have hcore_pos : 0 < (x - m) * (2 * P.real (Z ⁻¹' Set.Iic m) - 1) :=
          mul_pos (sub_pos.mpr hmx) (by linarith)
        linarith
  have hdiff_eq : ∫ ω, |Z ω - x| ∂P - ∫ ω, |Z ω - m| ∂P =
      (x - m) * (2 * P.real (Z ⁻¹' Set.Iic m) - 1) + ∫ ω, exc ω ∂P := by
    rw [← integral_sub hint_x hint_m]
    have hcongr : (fun ω ↦ |Z ω - x| - |Z ω - m|) =
        fun ω ↦ (f1 ω + g2 ω) + (f3 ω + exc ω) := by
      ext ω
      have h1 := congrFun hsplit ω
      have h2 := congrFun hf2_split ω
      linarith
    rw [hcongr]
    have hi1234 : ∫ ω, ((f1 ω + g2 ω) + (f3 ω + exc ω)) ∂P =
        ∫ ω, (f1 ω + g2 ω) ∂P + ∫ ω, (f3 ω + exc ω) ∂P :=
      integral_add (hf1_int.add hg2_int) (hf3_int.add hexc_int)
    rw [hi1234, integral_add hf1_int hg2_int, integral_add hf3_int hexc_int,
      hI1, hI2, hI3]
    have h_alg :
        (x - m) * P.real (Z ⁻¹' Set.Iic m) + (m - x) * P.real (Z ⁻¹' Set.Ioc m x) +
          (m - x) * P.real (Z ⁻¹' Set.Ioi x) =
        (x - m) * (2 * P.real (Z ⁻¹' Set.Iic m) - 1) := by
      calc (x - m) * P.real (Z ⁻¹' Set.Iic m) + (m - x) * P.real (Z ⁻¹' Set.Ioc m x) +
            (m - x) * P.real (Z ⁻¹' Set.Ioi x)
          = (x - m) * (P.real (Z ⁻¹' Set.Iic m) -
              (P.real (Z ⁻¹' Set.Ioc m x) + P.real (Z ⁻¹' Set.Ioi x))) := by ring
        _ = (x - m) * (2 * P.real (Z ⁻¹' Set.Iic m) - 1) := by
            congr 1; linarith [hsum_meas]
    linarith [h_alg]
  linarith

/-- **Lemma 5.1** (DeGroot 1970, lines 745–748):
For any measurable integrable real random variable `Z` on a probability space, `m ∈ medianSet P Z`
if and only if `∫ ω, |Z ω - m| ∂P = ⨅ z : ℝ, ∫ ω, |Z ω - z| ∂P`. -/
theorem mem_medianSet_iff_integral_abs_sub_eq_iInf {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ_meas : Measurable Z) (hZ_int : Integrable Z P) (x : ℝ) :
    x ∈ medianSet P Z ↔ ∫ ω, |Z ω - x| ∂P = ⨅ z : ℝ, ∫ ω, |Z ω - z| ∂P := by
  have hneg_meas : Measurable (fun ω ↦ -Z ω) := hZ_meas.neg
  have hneg_int : Integrable (fun ω ↦ -Z ω) P := hZ_int.neg
  have h_eq : ∀ y : ℝ, ∫ ω, |(fun ω ↦ -Z ω) ω - (-y)| ∂P = ∫ ω, |Z ω - y| ∂P := fun y ↦
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only
      rw [show -Z ω - (-y) = -(Z ω - y) by ring, abs_neg])
  have h_le_all : ∀ m ∈ medianSet P Z, ∀ z : ℝ,
      ∫ ω, |Z ω - m| ∂P ≤ ∫ ω, |Z ω - z| ∂P := by
    intro m hm z
    rcases le_or_gt m z with hmz | hzm
    · exact integral_abs_sub_le_of_isMedian_of_le hZ_meas hZ_int hm hmz
    · have hneg := integral_abs_sub_le_of_isMedian_of_le hneg_meas hneg_int
        ((isMedian_neg P Z m).mpr hm) (neg_le_neg hzm.le)
      rwa [h_eq m, h_eq z] at hneg
  have hbdd : BddBelow (Set.range fun z : ℝ ↦ ∫ ω, |Z ω - z| ∂P) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact integral_nonneg fun _ ↦ abs_nonneg _⟩
  constructor
  · intro hx
    exact le_antisymm (le_ciInf (h_le_all x hx)) (ciInf_le hbdd x)
  · intro hmin
    by_contra hx_not
    rw [mem_medianSet_iff, isMedian_iff, not_and_or, not_le, not_le] at hx_not
    have hm₀ : lowerMedian P Z ∈ medianSet P Z := lowerMedian_mem_medianSet hZ_meas
    have hm₁ : upperMedian P Z ∈ medianSet P Z := upperMedian_mem_medianSet hZ_meas
    have h_strict : ∃ m ∈ medianSet P Z, ∫ ω, |Z ω - m| ∂P < ∫ ω, |Z ω - x| ∂P := by
      rcases hx_not with h_left | h_right
      · have hm₀1 : 1 / 2 ≤ P.real {ω | Z ω ≤ lowerMedian P Z} :=
          ((isMedian_iff _ _ _).mp hm₀).1
        have hxm₀ : x < lowerMedian P Z := by
          by_contra! hm₀x
          have : P.real {ω | Z ω ≤ lowerMedian P Z} ≤ P.real {ω | Z ω ≤ x} :=
            measureReal_mono fun ω hω ↦ hω.trans hm₀x
          linarith
        have hneg := integral_abs_sub_strict_of_lt_of_gt hneg_meas hneg_int
          ((isMedian_neg P Z (lowerMedian P Z)).mpr hm₀) (neg_lt_neg hxm₀) (by
            have hset : {ω | -x ≤ (fun ω ↦ -Z ω) ω} = {ω | Z ω ≤ x} := by ext ω; simp
            rwa [hset])
        refine ⟨lowerMedian P Z, hm₀, ?_⟩
        rwa [h_eq (lowerMedian P Z), h_eq x] at hneg
      · have hm₁2 : 1 / 2 ≤ P.real {ω | upperMedian P Z ≤ Z ω} :=
          ((isMedian_iff _ _ _).mp hm₁).2
        have hm₁x : upperMedian P Z < x := by
          by_contra! hxm₁
          have : P.real {ω | upperMedian P Z ≤ Z ω} ≤ P.real {ω | x ≤ Z ω} :=
            measureReal_mono fun ω hω ↦ hxm₁.trans hω
          linarith
        exact ⟨upperMedian P Z, hm₁,
          integral_abs_sub_strict_of_lt_of_gt hZ_meas hZ_int hm₁ hm₁x h_right⟩
    obtain ⟨m, _, hlt⟩ := h_strict
    have hci : ⨅ z : ℝ, ∫ ω, |Z ω - z| ∂P ≤ ∫ ω, |Z ω - m| ∂P := ciInf_le hbdd m
    linarith

end UnivariateMedianAndMAD

end ProbabilityTheory

end Papers.arxiv_2310_13478
