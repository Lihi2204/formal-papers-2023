module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristina Topalova, Nadia Zlateva,
   "Perturbation Method in Orlicz Sequence Spaces", arXiv:2304.11647v1,
   https://arxiv.org/abs/2304.11647, DOI: https://doi.org/10.1007/s11228-024-00715-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.InfiniteDimensional.KuratowskiMeasure
public import Papers.arxiv_2304_11647.AbstractPerturbation

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Cantor Measures and Abstract Variational Principles

This module formalizes the second half of Section 2 of Hristina Topalova and Nadia Zlateva,
*Perturbation Method in Orlicz Sequence Spaces* (`arXiv:2304.11647v1`), under standard Lean
axioms:

* `Papers.arxiv_2304_11647.IsCantorMeasure`: Cantor measures `γ : Set X → ℝ≥0∞` on subsets `S` of
  a topological space, together with the three complete-metric examples `Metric.ediam`,
  `Papers.arxiv_2304_11647.eNetNoncompactness`, and `Metric.eKuratowskiMeasure`.
* `Papers.arxiv_2304_11647.IsGammaWellPosed`: `γ`-well-posed minimization problems, equivalence
  with `Papers.arxiv_2304_11647.IsWPMC` for `γ = eNetNoncompactness`, and nonemptiness of the
  exact minimizer set `epsArgmin f S 0`.
* Statement and proof-step counterexamples on genuine Banach and metric-cone carriers showing why
  the abstract semigroup variational principle requires nonempty closed `T`-level sets on `f + P`
  and difference-shift stability rather than forward ball translation in a positive cone, followed
  by the sharp repaired Baire dense-`Gδ` abstract variational theorem and the explicit recovery of
  `Papers.arxiv_2304_11647.PerturbationSpace.isGDelta_and_dense_wpmcSet` and
  `Papers.arxiv_2304_11647.PerturbationSpace.exists_lt_and_isWPMC`.

## Main declarations

* `Papers.arxiv_2304_11647.IsCantorMeasure`, `Papers.arxiv_2304_11647.isCantorMeasure_ediam`,
  `Papers.arxiv_2304_11647.isCantorMeasure_eNetNoncompactness`,
  `Papers.arxiv_2304_11647.isCantorMeasure_eKuratowskiMeasure`.
* `Papers.arxiv_2304_11647.IsGammaWellPosed`,
  `Papers.arxiv_2304_11647.isGammaWellPosed_eNetNoncompactness_iff_isWPMC`,
  `Papers.arxiv_2304_11647.IsGammaWellPosed.nonempty_epsArgmin_zero`.
* `Papers.arxiv_2304_11647.LpPosCone`, `Papers.arxiv_2304_11647.tailQuadPerturb`,
  `Papers.arxiv_2304_11647.gatedTailArgmin`,
  `Papers.arxiv_2304_11647.gatedTailArgmin_satisfies_printed_axioms_and_not_dense`,
  `Papers.arxiv_2304_11647.not_mem_nhds_add_ball_nonnegReal`.
* `Papers.arxiv_2304_11647.isGDelta_and_dense_cantorWellPosedSet`,
  `Papers.arxiv_2304_11647.cantorWellPosedSet_subset_nonempty_iInter`,
  `Papers.arxiv_2304_11647.PerturbationSpace.isGDelta_and_dense_wpmcSet_via_abstract`,
  `Papers.arxiv_2304_11647.PerturbationSpace.exists_lt_and_isWPMC_via_abstract`.

## Source correspondence

* `main.tex` (`arXiv:2304.11647v1`), Section 2, lines 213–280:
  * Definition 2.4 and classical examples (lines 218–232):
    `IsCantorMeasure`, `isCantorMeasure_ediam`, `isCantorMeasure_eNetNoncompactness`,
    `isCantorMeasure_eKuratowskiMeasure`.
  * `γ`-well-posedness and solution attainment (lines 233–237):
    `IsGammaWellPosed`, `isGammaWellPosed_eNetNoncompactness_iff_isWPMC`,
    `IsGammaWellPosed.nonempty_epsArgmin_zero`.
  * Theorem 2.5 (`\label{thm:min-abstract}`, equations
    `\label{eq:min-abs-1}`–`\label{eq:min-abs-4}`, lines 240–279):
    `gatedTailArgmin_satisfies_printed_axioms_and_not_dense`,
    `not_mem_nhds_add_ball_nonnegReal`,
    `isGDelta_and_dense_cantorWellPosedSet`,
    `cantorWellPosedSet_subset_nonempty_iInter`.
  * Deduction of Theorem 2.3 from the abstract variational theorem (line 273):
    `PerturbationSpace.isGDelta_and_dense_wpmcSet_via_abstract`,
    `PerturbationSpace.exists_lt_and_isWPMC_via_abstract`.

## Formalization Notes

* In Theorem 2.5 (`\label{thm:min-abstract}`, lines 240–279 of `arXiv:2304.11647v1`):
  1. As printed for arbitrary maps `T_ε : 𝒫₁ → 2^S` satisfying `(2.7)`–`(2.10)` without requiring
     nonempty closed values of `T_ε(f + g)` in `S` and difference-shift smallness around general
     `g ∈ 𝒫`, the set `U = {g ∈ 𝒫 | ⋂_{ε > 0} T_ε(f + g) ≠ ∅}` need not be dense in `𝒫`: on
     `X = ℓ₂`, `S = closedBall 0 1`, `γ = eNetNoncompactness`, and `𝒫 = ℓ_∞^+` with `f = 0`, the
     map `gatedTailArgmin` satisfies `(2.7)`–`(2.10)` verbatim while `U = {a ∈ ℓ_∞^+ | a_0 = 0}`
     has empty interior and is not dense
     (`gatedTailArgmin_satisfies_printed_axioms_and_not_dense`).
  2. Line 279 asserts that `{g + h : ρ(0, h) < δ}` is a neighbourhood of `g` in a metric semigroup
     `𝒫` with continuous addition; in a positive cone such as `𝒫 = ℝ≥0` (`{t : ℝ // 0 ≤ t}`),
     forward translates of `g = 1` lie in `[1, ∞)` and omit `(1 - ε, 1)`
     (`not_mem_nhds_add_ball_nonnegReal`).
  Replacing forward cone translation by the difference-perturbation hypothesis
  `(f + g) + w = f + g'` in the ambient semigroup `𝒫₁` together with nonempty closed subsets of `S`
  yields the sharp dense `Gδ` theorem (`isGDelta_and_dense_cantorWellPosedSet`,
  `cantorWellPosedSet_subset_nonempty_iInter`), which specializes directly to `PerturbationSpace`
  (`PerturbationSpace.isGDelta_and_dense_wpmcSet_via_abstract`).
-/

@[expose] public section

namespace Papers.arxiv_2304_11647

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Cantor Measures and Classical Complete-Metric Examples -/

section CantorMeasure

/-- A function `γ : Set X → ℝ≥0∞` is a *Cantor measure* on `S : Set X` if `γ` is monotone with
respect to inclusion on closed subsets of `S` and every antitone sequence of nonempty closed
subsets of `S` whose `γ`-values tend to `0` has nonempty intersection. -/
def IsCantorMeasure {X : Type*} [TopologicalSpace X] (S : Set X) (γ : Set X → ℝ≥0∞) : Prop :=
  (∀ {A B : Set X}, IsClosed A → IsClosed B → A ⊆ B → B ⊆ S → γ A ≤ γ B) ∧
    ∀ A : ℕ → Set X, (∀ n, (A n).Nonempty) → (∀ n, IsClosed (A n)) → (∀ n, A n ⊆ S) →
      Antitone A → Tendsto (fun n ↦ γ (A n)) atTop (𝓝 0) → (⋂ n, A n).Nonempty

/-- Definitional unfolding of `IsCantorMeasure`. -/
lemma isCantorMeasure_def {X : Type*} [TopologicalSpace X] (S : Set X) (γ : Set X → ℝ≥0∞) :
    IsCantorMeasure S γ =
      ((∀ {A B : Set X}, IsClosed A → IsClosed B → A ⊆ B → B ⊆ S → γ A ≤ γ B) ∧
        ∀ A : ℕ → Set X, (∀ n, (A n).Nonempty) → (∀ n, IsClosed (A n)) → (∀ n, A n ⊆ S) →
          Antitone A → Tendsto (fun n ↦ γ (A n)) atTop (𝓝 0) → (⋂ n, A n).Nonempty) :=
  rfl

@[simp, grind =]
theorem isCantorMeasure_iff {X : Type*} [TopologicalSpace X] {S : Set X} {γ : Set X → ℝ≥0∞} :
    IsCantorMeasure S γ ↔
      (∀ {A B : Set X}, IsClosed A → IsClosed B → A ⊆ B → B ⊆ S → γ A ≤ γ B) ∧
        ∀ A : ℕ → Set X, (∀ n, (A n).Nonempty) → (∀ n, IsClosed (A n)) → (∀ n, A n ⊆ S) →
          Antitone A → Tendsto (fun n ↦ γ (A n)) atTop (𝓝 0) → (⋂ n, A n).Nonempty :=
  Iff.rfl

/-- Extended metric diameter `Metric.ediam` is a Cantor measure on every subset `S` of a complete
metric space. -/
theorem isCantorMeasure_ediam {X : Type*} [MetricSpace X] [CompleteSpace X] (S : Set X) :
    IsCantorMeasure S Metric.ediam := by
  refine ⟨fun _ _ hAB _ ↦ Metric.ediam_mono hAB, fun A hne hcl _ hanti htend ↦ ?_⟩
  have hev : ∀ᶠ n in atTop, Metric.ediam (A n) < 1 :=
    htend.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let B : ℕ → Set X := fun k ↦ A (k + N)
  have hB_cl : ∀ k, IsClosed (B k) := fun k ↦ hcl (k + N)
  have hB_bdd : ∀ k, Bornology.IsBounded (B k) := fun k ↦
    Metric.isBounded_iff_ediam_ne_top.mpr ((hN (k + N) (Nat.le_add_left N k)).trans_le le_top).ne
  have hB_fin : ∀ M, (⋂ k ≤ M, B k).Nonempty := by
    intro M
    obtain ⟨x, hx⟩ := hne (M + N)
    refine ⟨x, mem_iInter₂.mpr fun k hk ↦ ?_⟩
    exact hanti (Nat.add_le_add_right hk N) hx
  have hB_ediam : Tendsto (fun k ↦ Metric.ediam (B k)) atTop (𝓝 0) :=
    htend.comp (tendsto_add_atTop_nat N)
  have hB_diam : Tendsto (fun k ↦ Metric.diam (B k)) atTop (𝓝 0) := by
    have htoReal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB_ediam
    rw [ENNReal.toReal_zero] at htoReal
    exact htoReal.congr fun _ ↦ rfl
  obtain ⟨x, hxB⟩ := Metric.nonempty_iInter_of_nonempty_biInter hB_cl hB_bdd hB_fin hB_diam
  refine ⟨x, mem_iInter.mpr fun n ↦ ?_⟩
  rcases le_or_gt n N with hn | hn
  · have hx0 : x ∈ A N := by simpa only [B, zero_add] using mem_iInter.mp hxB 0
    exact hanti hn hx0
  · have hmem : x ∈ B (n - N) := mem_iInter.mp hxB (n - N)
    simpa only [B, Nat.sub_add_cancel hn.le] using hmem

/-- The extended `ε`-net measure of noncompactness `eNetNoncompactness` is a Cantor measure on
every subset `S` of a complete metric space. -/
theorem isCantorMeasure_eNetNoncompactness {X : Type*} [MetricSpace X] [CompleteSpace X]
    (S : Set X) : IsCantorMeasure S eNetNoncompactness :=
  ⟨fun _ _ hAB _ ↦ eNetNoncompactness_mono hAB,
    fun _ hne hcl _ hanti htend ↦
      nonempty_iInter_of_eNetNoncompactness_tendsto_zero hanti hne hcl htend⟩

/-- The extended Kuratowski diameter-cover measure of noncompactness `Metric.eKuratowskiMeasure` is
a Cantor measure on every subset `S` of a complete metric space. -/
theorem isCantorMeasure_eKuratowskiMeasure {X : Type*} [MetricSpace X] [CompleteSpace X]
    (S : Set X) : IsCantorMeasure S Metric.eKuratowskiMeasure :=
  ⟨fun _ _ hAB _ ↦ Metric.eKuratowskiMeasure_mono hAB,
    fun _ hne hcl _ hanti htend ↦
      Metric.nonempty_iInter_of_tendsto_eKuratowskiMeasure_zero hanti hne hcl htend⟩

end CantorMeasure

/-! ### `γ`-Well-Posedness and Solution Attainment -/

section GammaWellPosed

/-- A minimization problem `(f, S)` is *`γ`-well-posed* (`IsGammaWellPosed γ f S`) if
`γ (epsArgmin f S ε) → 0` as `ε → 0⁺`. -/
def IsGammaWellPosed {X : Type*} (γ : Set X → ℝ≥0∞) (f : X → EReal) (S : Set X) : Prop :=
  Tendsto (fun ε : ℝ ↦ γ (epsArgmin f S ε)) (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `IsGammaWellPosed`. -/
lemma isGammaWellPosed_def {X : Type*} (γ : Set X → ℝ≥0∞) (f : X → EReal) (S : Set X) :
    IsGammaWellPosed γ f S = Tendsto (fun ε : ℝ ↦ γ (epsArgmin f S ε)) (𝓝[>] 0) (𝓝 0) :=
  rfl

@[simp, grind =]
theorem isGammaWellPosed_iff {X : Type*} {γ : Set X → ℝ≥0∞} {f : X → EReal} {S : Set X} :
    IsGammaWellPosed γ f S ↔ Tendsto (fun ε : ℝ ↦ γ (epsArgmin f S ε)) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- For `γ = eNetNoncompactness` on a complete metric space, `γ`-well-posedness of a proper lower
semicontinuous bounded-below minimization problem on a closed set `S` is equivalent to `IsWPMC`. -/
theorem isGammaWellPosed_eNetNoncompactness_iff_isWPMC {X : Type*} [MetricSpace X]
    [CompleteSpace X] {S : Set X} {f : X → EReal} (hS : IsClosed S) (hprop : IsProperOn S f)
    (hlsc : LowerSemicontinuousOn f S) (hbdd : IsBoundedBelowOn S f) :
    IsGammaWellPosed eNetNoncompactness f S ↔ IsWPMC f S :=
  (isWPMC_iff_tendsto_eNetNoncompactness hS hprop hlsc hbdd).symm

/-- Every `γ`-well-posed proper lower semicontinuous bounded-below minimization problem on a closed
set `S` with respect to a Cantor measure `γ` on `S` attains its minimum on `S`. -/
theorem IsGammaWellPosed.nonempty_epsArgmin_zero {X : Type*} [TopologicalSpace X] {S : Set X}
    {γ : Set X → ℝ≥0∞} {f : X → EReal} (hgwp : IsGammaWellPosed γ f S) (hS : IsClosed S)
    (hγ : IsCantorMeasure S γ) (hprop : IsProperOn S f) (hlsc : LowerSemicontinuousOn f S)
    (hbdd : IsBoundedBelowOn S f) :
    (epsArgmin f S 0).Nonempty := by
  let A : ℕ → Set X := fun n ↦ epsArgmin f S (1 / ((n : ℝ) + 1))
  have hne : ∀ n, (A n).Nonempty := fun n ↦ nonempty_epsArgmin hprop hbdd (by positivity)
  have hcl : ∀ n, IsClosed (A n) := fun n ↦ isClosed_epsArgmin hS hlsc _
  have hsub : ∀ n, A n ⊆ S := fun _ ↦ epsArgmin_subset
  have hanti : Antitone A := fun m n hmn ↦
    epsArgmin_mono (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1))
  have hseq_pos : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n : ℕ ↦ show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  have htend : Tendsto (fun n ↦ γ (A n)) atTop (𝓝 0) := hgwp.comp hseq_pos
  have hiInter := hγ.2 A hne hcl hsub hanti htend
  rwa [iInter_epsArgmin_one_div_nat_eq_zero] at hiInter

end GammaWellPosed

/-! ### Discrepancy Counterexamples for the Unrepaired Semigroup Statement -/

section Counterexamples

/-- The positive cone `ℓ_∞^+(ℕ, ℝ) = {a : lp (fun _ : ℕ ↦ ℝ) ⊤ // ∀ n, 0 ≤ a n}` equipped with its
complete metric and commutative monoid structure. -/
abbrev LpPosCone : Type :=
  {a : lp (fun _ : ℕ ↦ ℝ) ⊤ // ∀ n : ℕ, 0 ≤ a n}

/-- Commutative additive monoid structure on `LpPosCone`. -/
noncomputable instance instAddCommMonoidLpPosCone : AddCommMonoid LpPosCone where
  zero := ⟨0, fun _ ↦ le_rfl⟩
  add a b := ⟨a.1 + b.1, fun n ↦ add_nonneg (a.2 n) (b.2 n)⟩
  nsmul n a := ⟨n • a.1, fun k ↦ nsmul_nonneg (a.2 k) n⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  nsmul_zero a := Subtype.ext (zero_smul ℕ a.1)
  nsmul_succ n a := Subtype.ext (succ_nsmul a.1 n)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)

@[simp]
private lemma coe_zero_lpPosCone : ((0 : LpPosCone) : lp (fun _ : ℕ ↦ ℝ) ⊤) = 0 :=
  rfl

private lemma apply_le_norm_lpPosCone (a : LpPosCone) (k : ℕ) : a.1 k ≤ ‖a.1‖ := by
  have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero a.1 k
  rw [Real.norm_eq_abs] at hle
  exact (le_abs_self _).trans hle

/-- Continuity of addition on `LpPosCone`. -/
instance instContinuousAddLpPosCone : ContinuousAdd LpPosCone where
  continuous_add :=
    (continuous_subtype_val.fst'.add continuous_subtype_val.snd').subtype_mk
      fun (p : LpPosCone × LpPosCone) n ↦ add_nonneg (p.1.2 n) (p.2.2 n)

/-- Completeness of the closed positive cone `LpPosCone` in `ℓ_∞(ℕ, ℝ)`. -/
instance instCompleteSpaceLpPosCone : CompleteSpace LpPosCone := by
  refine completeSpace_coe_iff_isComplete
    (s := {a : lp (fun _ : ℕ ↦ ℝ) ⊤ | ∀ n : ℕ, 0 ≤ a n}).mpr ?_
  have hcl : IsClosed {a : lp (fun _ : ℕ ↦ ℝ) ⊤ | ∀ n : ℕ, 0 ≤ a n} := by
    have heq : {a : lp (fun _ : ℕ ↦ ℝ) ⊤ | ∀ n : ℕ, 0 ≤ a n} =
        ⋂ n : ℕ, (fun a : lp (fun _ : ℕ ↦ ℝ) ⊤ ↦ a n) ⁻¹' Ici 0 := by
      ext a
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ici]
    rw [heq]
    exact isClosed_iInter fun n ↦
      isClosed_Ici.preimage (lp.lipschitzWith_one_eval ⊤ n).continuous
  exact hcl.isComplete

/-- Weighted tail quadratic functional `∑' n, a_{n+1} x_{n+1}²` on `ℓ₂(ℕ, ℝ)` for `a ∈ LpPosCone`,
independent of the zeroth coordinate `a_0`. -/
noncomputable def tailQuadPerturb (a : LpPosCone) (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  ∑' n : ℕ, a.1 (n + 1) * (x (n + 1)) ^ 2

/-- Definitional unfolding of `tailQuadPerturb`. -/
lemma tailQuadPerturb_def (a : LpPosCone) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    tailQuadPerturb a x = ∑' n : ℕ, a.1 (n + 1) * (x (n + 1)) ^ 2 :=
  rfl

private lemma summable_sq_lp_two (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable fun k : ℕ ↦ (x k) ^ 2 := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hs := (lp.memℓp x).summable h2
  refine hs.congr fun k ↦ ?_
  have hpow : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  rw [hpow, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]

private lemma tsum_sq_eq_norm_sq_lp_two (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    (∑' k : ℕ, (x k) ^ 2) = ‖x‖ ^ 2 := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hpow : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
  have hrw : (fun k : ℕ ↦ (x k) ^ 2) = fun k : ℕ ↦ ‖x k‖ ^ (2 : ℝ≥0∞).toReal := by
    ext k
    rw [hpow, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
  rw [hrw, ← lp.norm_rpow_eq_tsum h2 x, hpow, Real.rpow_natCast]

private lemma summable_tailQuadPerturb (a : LpPosCone) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable fun n : ℕ ↦ a.1 (n + 1) * (x (n + 1)) ^ 2 := by
  have hs : Summable fun n : ℕ ↦ (x (n + 1)) ^ 2 :=
    (summable_nat_add_iff 1).mpr (summable_sq_lp_two x)
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (a.2 (n + 1)) (sq_nonneg _))
    (fun n ↦ mul_le_mul_of_nonneg_right (apply_le_norm_lpPosCone a (n + 1)) (sq_nonneg _))
    (hs.mul_left ‖a.1‖)

private lemma tailQuadPerturb_nonneg (a : LpPosCone) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    0 ≤ tailQuadPerturb a x :=
  tsum_nonneg fun n ↦ mul_nonneg (a.2 (n + 1)) (sq_nonneg _)

@[simp, grind =]
theorem tailQuadPerturb_zero (a : LpPosCone) :
    tailQuadPerturb a 0 = 0 := by
  simp [tailQuadPerturb_def]

private lemma tailQuadPerturb_add (a b : LpPosCone) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    tailQuadPerturb (a + b) x = tailQuadPerturb a x + tailQuadPerturb b x := by
  have heq : (fun n : ℕ ↦ (a + b).1 (n + 1) * (x (n + 1)) ^ 2) =
      fun n : ℕ ↦ a.1 (n + 1) * (x (n + 1)) ^ 2 + b.1 (n + 1) * (x (n + 1)) ^ 2 := by
    ext n
    change (a.1 (n + 1) + b.1 (n + 1)) * (x (n + 1)) ^ 2 = _
    ring
  rw [tailQuadPerturb, heq,
    (summable_tailQuadPerturb a x).tsum_add (summable_tailQuadPerturb b x)]
  rfl

private lemma tailQuadPerturb_le_norm_of_mem_closedBall (a : LpPosCone)
    {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : x ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :
    tailQuadPerturb a x ≤ ‖a.1‖ := by
  have hx_norm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have hs_shift : Summable fun n : ℕ ↦ (x (n + 1)) ^ 2 :=
    (summable_nat_add_iff 1).mpr (summable_sq_lp_two x)
  have hle_pt : ∀ n : ℕ, a.1 (n + 1) * (x (n + 1)) ^ 2 ≤ ‖a.1‖ * (x (n + 1)) ^ 2 := fun n ↦
    mul_le_mul_of_nonneg_right (apply_le_norm_lpPosCone a (n + 1)) (sq_nonneg _)
  have hshift_le : (∑' n : ℕ, (x (n + 1)) ^ 2) ≤ 1 := by
    have hsplit := (summable_sq_lp_two x).sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one] at hsplit
    have hsq_le : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    rw [tsum_sq_eq_norm_sq_lp_two x] at hsplit
    linarith [sq_nonneg (x 0)]
  calc
    tailQuadPerturb a x ≤ ∑' n : ℕ, ‖a.1‖ * (x (n + 1)) ^ 2 :=
      (summable_tailQuadPerturb a x).tsum_le_tsum hle_pt (hs_shift.mul_left ‖a.1‖)
    _ = ‖a.1‖ * ∑' n : ℕ, (x (n + 1)) ^ 2 := tsum_mul_left
    _ ≤ ‖a.1‖ * 1 := mul_le_mul_of_nonneg_left hshift_le (norm_nonneg a.1)
    _ = ‖a.1‖ := mul_one _

private lemma sInf_tailQuadPerturb_closedBall (a : LpPosCone) :
    sInf ((fun x ↦ (tailQuadPerturb a x : EReal)) ''
      Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) = 0 := by
  refine le_antisymm ?_ ?_
  · have h0_mem : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈
        Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 :=
      Metric.mem_closedBall_self zero_le_one
    exact (sInf_le (mem_image_of_mem _ h0_mem)).trans (by simp [tailQuadPerturb_zero])
  · refine le_sInf ?_
    rintro _ ⟨x, -, rfl⟩
    exact EReal.coe_nonneg.mpr (tailQuadPerturb_nonneg a x)

private lemma mem_epsArgmin_tailQuadPerturb_iff (a : LpPosCone) (ε : ℝ)
    {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ epsArgmin (fun y ↦ (tailQuadPerturb a y : EReal))
        (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ε ↔
      x ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ∧ tailQuadPerturb a x ≤ ε := by
  rw [mem_epsArgmin_iff, sInf_tailQuadPerturb_closedBall, zero_add, EReal.coe_le_coe_iff]

/-- Set-valued map `T ε a` on `LpPosCone` into subsets of the closed unit ball of `ℓ₂(ℕ, ℝ)` that
returns `epsArgmin (tailQuadPerturb a) (closedBall 0 1) ε` when `a_0 < ε` and `∅` otherwise. -/
noncomputable def gatedTailArgmin (ε : ℝ) (a : LpPosCone) : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  if a.1 0 < ε then
    epsArgmin (fun x ↦ (tailQuadPerturb a x : EReal))
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ε
  else ∅

/-- Definitional unfolding of `gatedTailArgmin`. -/
lemma gatedTailArgmin_def (ε : ℝ) (a : LpPosCone) :
    gatedTailArgmin ε a =
      if a.1 0 < ε then
        epsArgmin (fun x ↦ (tailQuadPerturb a x : EReal))
          (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ε
      else ∅ :=
  rfl

@[simp, grind =]
theorem gatedTailArgmin_of_lt {ε : ℝ} {a : LpPosCone} (h : a.1 0 < ε) :
    gatedTailArgmin ε a =
      epsArgmin (fun x ↦ (tailQuadPerturb a x : EReal))
        (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) ε := by
  simp [gatedTailArgmin_def, h]

@[simp, grind =]
theorem gatedTailArgmin_of_le {ε : ℝ} {a : LpPosCone} (h : ε ≤ a.1 0) :
    gatedTailArgmin ε a = ∅ := by
  simp [gatedTailArgmin_def, not_lt.mpr h]

private noncomputable def truncLpTwo (N : ℕ) (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    lp (fun _ : ℕ ↦ ℝ) 2 :=
  ∑ j : Fin (N + 1), y j.1 • lp.single 2 j.1 (1 : ℝ)

private lemma truncLpTwo_apply (N : ℕ) (y : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) :
    truncLpTwo N y k = if k < N + 1 then y k else 0 := by
  simp only [truncLpTwo, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    lp.single_apply, smul_eq_mul]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · rintro ⟨j, hj⟩ _ hne
      have hjk : j ≠ k := fun h ↦ hne (Fin.ext h)
      simp [Pi.single_eq_of_ne hjk.symm]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun ⟨j, hj⟩ _ ↦ ?_
    have hkj : k ≠ j := by omega
    simp [Pi.single_eq_of_ne hkj]

private lemma eNetNoncompactness_tail_closedBall_le (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    {A : Set (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hA_ball : A ⊆ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
    (hA_tail : ∀ y ∈ A, (∑' i : ℕ, (y (i + (N + 1))) ^ 2) ≤ ε ^ 2) :
    eNetNoncompactness A ≤ ENNReal.ofReal ε := by
  let X := lp (fun _ : ℕ ↦ ℝ) 2
  let basisSet : Set X := range fun j : Fin (N + 1) ↦ lp.single 2 j.1 (1 : ℝ)
  let F : Submodule ℝ X := Submodule.span ℝ basisSet
  have hbasis_fin : basisSet.Finite := finite_range _
  have hF_fin : Module.Finite ℝ F := Module.Finite.span_of_finite ℝ hbasis_fin
  have hF_prop : ProperSpace F := FiniteDimensional.proper ℝ F
  let K : Set X := Subtype.val '' Metric.closedBall (0 : F) 1
  have hK_ne : K.Nonempty :=
    ⟨0, ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩⟩
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : F) 1).image continuous_subtype_val
  refine eNetNoncompactness_le_of_exists_isCompact_infDist_le hK_ne hK_compact hε fun y hyA ↦ ?_
  have hy_norm : ‖y‖ ≤ 1 :=
    mem_closedBall_zero_iff.mp (hA_ball hyA)
  have htrunc_mem_F : truncLpTwo N y ∈ F := by
    refine Submodule.sum_mem F fun j _ ↦ Submodule.smul_mem F (y j.1) ?_
    exact Submodule.subset_span (mem_range_self j)
  have htrunc_norm : ‖truncLpTwo N y‖ ≤ 1 := by
    refine (lp.norm_mono (by norm_num) fun k ↦ ?_).trans hy_norm
    rw [truncLpTwo_apply]
    split_ifs
    · exact le_rfl
    · simp
  have htrunc_mem_K : truncLpTwo N y ∈ K := by
    refine ⟨⟨truncLpTwo N y, htrunc_mem_F⟩, ?_, rfl⟩
    exact mem_closedBall_zero_iff.mpr htrunc_norm
  have hdist_le : dist y (truncLpTwo N y) ≤ ε := by
    rw [dist_eq_norm]
    have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hpow : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
    refine lp.norm_le_of_tsum_le h2 hε ?_
    have hrw : (fun k : ℕ ↦ ‖(y - truncLpTwo N y) k‖ ^ (2 : ℝ≥0∞).toReal) =
        fun k : ℕ ↦ ((y - truncLpTwo N y) k) ^ 2 := by
      ext k
      rw [hpow, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
    rw [hrw]
    have hsum_diff : Summable fun k : ℕ ↦ ((y - truncLpTwo N y) k) ^ 2 :=
      summable_sq_lp_two (y - truncLpTwo N y)
    have hsplit := hsum_diff.sum_add_tsum_nat_add (N + 1)
    have hhead : ∑ k ∈ Finset.range (N + 1), ((y - truncLpTwo N y) k) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt : k < N + 1 := Finset.mem_range.mp hk
      simp [truncLpTwo_apply, hk_lt]
    have htail_eq : (∑' i : ℕ, ((y - truncLpTwo N y) (i + (N + 1))) ^ 2) =
        ∑' i : ℕ, (y (i + (N + 1))) ^ 2 := by
      refine tsum_congr fun i ↦ ?_
      have hnot : ¬ (i + (N + 1) < N + 1) := by omega
      simp [truncLpTwo_apply, hnot]
    rw [hhead, zero_add, htail_eq] at hsplit
    rw [← hsplit, hpow, Real.rpow_natCast]
    exact hA_tail y hyA
  exact (Metric.infDist_le_dist_of_mem htrunc_mem_K).trans hdist_le

/-- **Banach-space counterexample to the unrepaired semigroup variational statement**: on
`X = ℓ₂(ℕ, ℝ)`, `S = closedBall 0 1`, `γ = eNetNoncompactness`, and `P = LpPosCone` (`ℓ_∞^+`) with
`f = 0`, `gatedTailArgmin` satisfies monotonicity, sum-inclusion, small-norm full-domain equality,
and peaking with controlled noncompactness, yet the solution locus
`U = {a : LpPosCone | (⋂ ε > 0, gatedTailArgmin ε (0 + a)).Nonempty}` equals
`{a : LpPosCone | a_0 = 0}` and fails to be dense in `LpPosCone`. -/
theorem gatedTailArgmin_satisfies_printed_axioms_and_not_dense :
    let X := lp (fun _ : ℕ ↦ ℝ) 2
    let S : Set X := Metric.closedBall 0 1
    let γ : Set X → ℝ≥0∞ := eNetNoncompactness
    let f : LpPosCone := 0
    let U : Set LpPosCone :=
      {a : LpPosCone | (⋂ ε : {r : ℝ // 0 < r}, gatedTailArgmin ε.1 (f + a)).Nonempty}
    S.Nonempty ∧ IsClosed S ∧ IsCantorMeasure S γ ∧
      (∀ u : LpPosCone, ∀ {δ ε : ℝ}, 0 < δ → δ < ε →
        gatedTailArgmin δ u ⊆ gatedTailArgmin ε u) ∧
      (∀ u v : LpPosCone, ∀ {δ : ℝ}, 0 < δ →
        (gatedTailArgmin δ u ∩ gatedTailArgmin δ v).Nonempty →
        gatedTailArgmin δ (u + v) ⊆
          gatedTailArgmin (3 * δ) u ∩ gatedTailArgmin (3 * δ) v) ∧
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ g : LpPosCone,
        dist (0 : LpPosCone) g < δ → gatedTailArgmin ε g = S) ∧
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ S, ∃ g : LpPosCone,
        dist (0 : LpPosCone) g ≤ ε ∧ x ∈ gatedTailArgmin δ g ∧
        γ (gatedTailArgmin (3 * δ) g) ≤ ENNReal.ofReal ε) ∧
      U = {a : LpPosCone | a.1 0 = 0} ∧
      ¬ Dense U := by
  intro X S γ f U
  refine ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, Metric.isClosed_closedBall,
    isCantorMeasure_eNetNoncompactness S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (2.7): monotonicity in ε
    intro u δ ε _ hδε
    dsimp only [gatedTailArgmin]
    split_ifs with h1 h2
    · exact epsArgmin_mono hδε.le
    · linarith
    · exact empty_subset _
    · exact empty_subset _
  · -- (2.8): sum inclusion
    intro u v δ hδ hne
    obtain ⟨x₀, hx₀u, hx₀v⟩ := hne
    have hu0 : u.1 0 < δ := by
      by_contra hge
      simp only [gatedTailArgmin, hge, ↓reduceIte, mem_empty_iff_false] at hx₀u
    have hv0 : v.1 0 < δ := by
      by_contra hge
      simp only [gatedTailArgmin, hge, ↓reduceIte, mem_empty_iff_false] at hx₀v
    have hu3 : u.1 0 < 3 * δ := by linarith
    have hv3 : v.1 0 < 3 * δ := by linarith
    dsimp only [gatedTailArgmin]
    simp only [hu3, hv3, ↓reduceIte]
    split_ifs with huv
    · intro y hy
      rw [mem_epsArgmin_tailQuadPerturb_iff] at hy
      obtain ⟨hyS, hsum⟩ := hy
      rw [tailQuadPerturb_add] at hsum
      have hu_nn := tailQuadPerturb_nonneg u y
      have hv_nn := tailQuadPerturb_nonneg v y
      exact ⟨(mem_epsArgmin_tailQuadPerturb_iff u (3 * δ)).mpr ⟨hyS, by linarith⟩,
        (mem_epsArgmin_tailQuadPerturb_iff v (3 * δ)).mpr ⟨hyS, by linarith⟩⟩
    · exact empty_subset _
  · -- (2.9): small perturbation makes T_ε(g) = S
    intro ε hε
    refine ⟨ε, hε, fun g hg ↦ ?_⟩
    have hnorm : ‖g.1‖ < ε := by
      simpa only [Subtype.dist_eq, coe_zero_lpPosCone, dist_zero_left, norm_neg] using hg
    have hg0 : g.1 0 < ε := (apply_le_norm_lpPosCone g 0).trans_lt hnorm
    dsimp only [gatedTailArgmin]
    simp only [hg0, ↓reduceIte]
    refine Subset.antisymm epsArgmin_subset fun x hxS ↦ ?_
    exact (mem_epsArgmin_tailQuadPerturb_iff g ε).mpr
      ⟨hxS, (tailQuadPerturb_le_norm_of_mem_closedBall g hxS).trans hnorm.le⟩
  · -- (2.10): peaking with small noncompactness
    intro ε hε
    let δ : ℝ := ε ^ 3 / 16
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, fun x hxS ↦ ?_⟩
    have htail_lim : Tendsto (fun N : ℕ ↦ ∑' i : ℕ, (x (i + N + 1)) ^ 2) atTop (𝓝 0) := by
      simpa only [add_assoc] using tendsto_sum_nat_add (fun k : ℕ ↦ (x (k + 1)) ^ 2)
    have hdiv_pos : 0 < δ / ε := div_pos hδ_pos hε
    obtain ⟨N, hN⟩ := (htail_lim.eventually (Iio_mem_nhds hdiv_pos)).exists
    have hN_le : (∑' i : ℕ, (x (i + (N + 1))) ^ 2) ≤ δ / ε := by
      simpa only [add_assoc] using (mem_Iio.mp hN).le
    let seq : ℕ → ℝ := fun k ↦ if N + 1 ≤ k then ε else 0
    have hseq_mem : Memℓp seq ⊤ := by
      refine memℓp_infty ⟨ε, ?_⟩
      rintro _ ⟨k, rfl⟩
      dsimp only [seq]
      split_ifs <;> simp [abs_of_pos hε, hε.le]
    let g : LpPosCone := ⟨⟨seq, hseq_mem⟩, fun k ↦ by
      change 0 ≤ seq k
      dsimp only [seq]
      split_ifs <;> positivity⟩
    have hg_norm : dist (0 : LpPosCone) g ≤ ε := by
      have hd : dist (0 : LpPosCone) g = ‖g.1‖ := by
        simp only [Subtype.dist_eq, coe_zero_lpPosCone, dist_zero_left]
      rw [hd]
      refine lp.norm_le_of_forall_le hε.le fun k ↦ ?_
      change ‖seq k‖ ≤ ε
      dsimp only [seq]
      split_ifs <;> simp [abs_of_pos hε, hε.le]
    have hg0 : g.1 0 = 0 := by
      change seq 0 = 0
      simp [seq]
    have hPhi_eq : ∀ y : X,
        tailQuadPerturb g y = ε * ∑' i : ℕ, (y (i + (N + 1))) ^ 2 := by
      intro y
      have hsum_y : Summable fun n : ℕ ↦ g.1 (n + 1) * (y (n + 1)) ^ 2 :=
        summable_tailQuadPerturb g y
      have hsplit := hsum_y.sum_add_tsum_nat_add N
      have hhead : ∑ n ∈ Finset.range N, g.1 (n + 1) * (y (n + 1)) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hn_lt : n < N := Finset.mem_range.mp hn
        have hg_zero : g.1 (n + 1) = 0 := by
          change seq (n + 1) = 0
          simp [seq, not_le.mpr hn_lt]
        rw [hg_zero, zero_mul]
      have htail_g : (∑' i : ℕ, g.1 (i + N + 1) * (y (i + N + 1)) ^ 2) =
          ε * ∑' i : ℕ, (y (i + (N + 1))) ^ 2 := by
        rw [← tsum_mul_left]
        refine tsum_congr fun i ↦ ?_
        have hg_eps : g.1 (i + N + 1) = ε := by
          change seq (i + N + 1) = ε
          simp [seq]
        rw [hg_eps, add_assoc]
      rw [tailQuadPerturb, ← hsplit, hhead, zero_add]
      simpa only [add_assoc] using htail_g
    have hxg : x ∈ gatedTailArgmin δ g := by
      have hg0_lt : g.1 0 < δ := by linarith [hg0]
      dsimp only [gatedTailArgmin]
      simp only [hg0_lt, ↓reduceIte]
      refine (mem_epsArgmin_tailQuadPerturb_iff g δ).mpr ⟨hxS, ?_⟩
      rw [hPhi_eq x]
      calc
        ε * (∑' i : ℕ, (x (i + (N + 1))) ^ 2) ≤ ε * (δ / ε) :=
          mul_le_mul_of_nonneg_left hN_le hε.le
        _ = δ := mul_div_cancel₀ δ hε.ne'
    have hαg : γ (gatedTailArgmin (3 * δ) g) ≤ ENNReal.ofReal ε := by
      have hg0_lt3 : g.1 0 < 3 * δ := by linarith [hg0]
      dsimp only [gatedTailArgmin]
      simp only [hg0_lt3, ↓reduceIte]
      refine eNetNoncompactness_tail_closedBall_le N hε.le epsArgmin_subset fun y hy ↦ ?_
      obtain ⟨-, hy_le⟩ := (mem_epsArgmin_tailQuadPerturb_iff g (3 * δ)).mp hy
      rw [hPhi_eq y] at hy_le
      have hdiv : (∑' i : ℕ, (y (i + (N + 1))) ^ 2) ≤ 3 * δ / ε :=
        (le_div_iff₀' hε).mpr hy_le
      have hbound : 3 * δ / ε ≤ ε ^ 2 := by
        dsimp only [δ]
        have : 3 * (ε ^ 3 / 16) / ε = (3 / 16) * ε ^ 2 := by
          field_simp [hε.ne']
        rw [this]
        nlinarith [sq_nonneg ε]
      exact hdiv.trans hbound
    exact ⟨g, hg_norm, hxg, hαg⟩
  · -- U = {a | a_0 = 0}
    ext a
    simp only [U, f, zero_add, mem_ofPred_eq]
    constructor
    · intro hne
      refine le_antisymm (le_of_forall_pos_le_add fun r hr ↦ ?_) (a.2 0)
      rw [zero_add]
      obtain ⟨x, hx⟩ := hne
      have hxr := mem_iInter.mp hx ⟨r, hr⟩
      by_contra hge
      push Not at hge
      have hnot : ¬ (a.1 0 < r) := not_lt.mpr hge.le
      simp only [gatedTailArgmin, hnot, ↓reduceIte, mem_empty_iff_false] at hxr
    · intro ha0
      refine ⟨0, mem_iInter.mpr fun ⟨r, hr⟩ ↦ ?_⟩
      have ha0_lt : a.1 0 < r := ha0 ▸ hr
      dsimp only [gatedTailArgmin]
      simp only [ha0_lt, ↓reduceIte]
      exact (mem_epsArgmin_tailQuadPerturb_iff a r).mpr
        ⟨Metric.mem_closedBall_self zero_le_one, by simp [tailQuadPerturb_zero, hr.le]⟩
  · -- ¬ Dense U
    intro hdense
    let oneLp : LpPosCone := ⟨1, fun k ↦ by
      change (0 : ℝ) ≤ (1 : lp (fun _ : ℕ ↦ ℝ) ⊤) k
      simp⟩
    have hball_ne : (Metric.ball oneLp (1 / 2)).Nonempty :=
      ⟨oneLp, Metric.mem_ball_self (by norm_num)⟩
    obtain ⟨b, hb_ball, hb_U⟩ := hdense.inter_open_nonempty _ Metric.isOpen_ball hball_ne
    have hb_dist : ‖b.1 - (1 : lp (fun _ : ℕ ↦ ℝ) ⊤)‖ < 1 / 2 := by
      simpa only [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hb_ball
    have hb0_diff : |b.1 0 - 1| < 1 / 2 := by
      have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero (b.1 - 1) 0
      simpa only [lp.coeFn_sub, Pi.sub_apply, lp.infty_coeFn_one, Pi.one_apply,
        Real.norm_eq_abs] using hle.trans_lt hb_dist
    have hb0_pos : (1 / 2 : ℝ) < b.1 0 := by linarith [abs_lt.mp hb0_diff]
    have hx_quarter := mem_iInter.mp hb_U.some_mem ⟨1 / 4, by norm_num⟩
    have hnot : ¬ (b.1 0 < 1 / 4) := by linarith
    simp only [f, zero_add, gatedTailArgmin, hnot, ↓reduceIte, mem_empty_iff_false] at hx_quarter

/-- **Proof-step counterexample on the complete metric commutative monoid `{t : ℝ // 0 ≤ t}`**:
forward translates `{g + h | dist 0 h < 1 / 2}` of `g = 1` do not form a neighbourhood of `g`. -/
theorem not_mem_nhds_add_ball_nonnegReal :
    let g : {t : ℝ // 0 ≤ t} := ⟨1, zero_le_one⟩
    {u : {t : ℝ // 0 ≤ t} |
      ∃ h : {t : ℝ // 0 ≤ t}, dist (0 : {t : ℝ // 0 ≤ t}) h < 1 / 2 ∧ g + h = u} ∉ 𝓝 g := by
  intro g hnhds
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let s : ℝ := min (r / 2) (1 / 2)
  have hs_pos : 0 < s := lt_min (half_pos hr_pos) (by norm_num)
  have hs_le_one : s ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let u : {t : ℝ // 0 ≤ t} := ⟨1 - s, sub_nonneg.mpr hs_le_one⟩
  have hu_ball : u ∈ Metric.ball g r := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hval : |(1 - s) - 1| = s := by
      rw [show (1 - s) - 1 = -s by ring, abs_neg, abs_of_pos hs_pos]
    rw [hval]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  obtain ⟨h, -, hgh⟩ := hr_sub hu_ball
  have hval_eq : (1 : ℝ) + h.1 = 1 - s := congrArg Subtype.val hgh
  linarith [h.2, hs_pos]

end Counterexamples

/-! ### Repaired Abstract Variational Theorem and Recovery of `PerturbationSpace` -/

section RepairedCantorVariational

/-- **Sharp abstract Cantor-measure Baire variational theorem**: let `γ` be a Cantor measure on `S`,
`P` a complete metric additive monoid mapped homomorphically via `emb : P → P₁` into an additive
semigroup `P₁` with `dist (h + g) h ≤ dist 0 g`, `f : P₁`, and `T : ℝ → P₁ → Set X` a family of
level-set maps whose values on `f + emb P` (and `emb P`) are closed subsets of `S` with
`T ε (f + emb g)` nonempty for `ε > 0`. Under monotonicity, sum-inclusion, difference-shift
stability in `P₁`, and peaking with small `γ`-measure, the `γ`-well-posed perturbation locus
`W = {g : P | Tendsto (fun s ↦ γ (T s (f + emb g))) (𝓝[>] 0) (𝓝 0)}` is a dense `Gδ` subset of
`P`. -/
theorem isGDelta_and_dense_cantorWellPosedSet {X : Type*} [TopologicalSpace X] {S : Set X}
    {γ : Set X → ℝ≥0∞} {P₁ : Type*} [AddSemigroup P₁] {P : Type*} [MetricSpace P]
    [CompleteSpace P] [AddMonoid P] (emb : P → P₁) (f : P₁) (T : ℝ → P₁ → Set X)
    (hγ : IsCantorMeasure S γ)
    (hemb_add : ∀ h g : P, emb (h + g) = emb h + emb g)
    (hdist_add : ∀ h g : P, dist (h + g) h ≤ dist (0 : P) g)
    (hT_f_ne : ∀ g : P, ∀ {ε : ℝ}, 0 < ε → (T ε (f + emb g)).Nonempty)
    (hT_f_cl : ∀ g : P, ∀ {ε : ℝ}, 0 < ε → IsClosed (T ε (f + emb g)))
    (hT_f_sub : ∀ g : P, ∀ {ε : ℝ}, 0 < ε → T ε (f + emb g) ⊆ S)
    (hT_emb_cl : ∀ g : P, ∀ {ε : ℝ}, 0 < ε → IsClosed (T ε (emb g)) ∧ T ε (emb g) ⊆ S)
    (hT_mono : ∀ u : P₁, ∀ {δ ε : ℝ}, 0 < δ → δ ≤ ε → T δ u ⊆ T ε u)
    (hT_add : ∀ u v : P₁, ∀ {δ : ℝ}, 0 < δ → (T δ u ∩ T δ v).Nonempty →
      T δ (u + v) ⊆ T (3 * δ) u ∩ T (3 * δ) v)
    (hT_diff : ∀ g : P, ∀ {ε : ℝ}, 0 < ε → ∃ δ > (0 : ℝ), ∀ g' : P, dist g' g < δ →
      ∃ w : P₁, (f + emb g) + w = f + emb g' ∧ T ε w = S)
    (hT_small : ∀ {ε : ℝ}, 0 < ε → ∃ δ > (0 : ℝ), ∀ x ∈ S, ∃ g : P,
      dist (0 : P) g ≤ ε ∧ x ∈ T δ (emb g) ∧ γ (T (3 * δ) (emb g)) ≤ ENNReal.ofReal ε) :
    let W : Set P :=
      {g : P | Tendsto (fun s : ℝ ↦ γ (T s (f + emb g))) (𝓝[>] 0) (𝓝 0)}
    IsGδ W ∧ Dense W := by
  intro W
  let A : ℕ → Set P := fun k ↦
    {g : P | ∃ s > (0 : ℝ), γ (T s (f + emb g)) < ENNReal.ofReal (1 / ((k : ℝ) + 1))}
  have hW_eq : W = ⋂ k : ℕ, A k := by
    ext g
    simp only [W, A, mem_ofPred_eq, mem_iInter]
    constructor
    · intro htend k
      have hr_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.mem_nhdsWithin_iff.mp (htend.eventually (Iio_mem_nhds hr_pos))
      refine ⟨δ / 2, half_pos hδ_pos, hδ ⟨?_, half_pos hδ_pos⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos
    · intro hmem
      refine ENNReal.tendsto_nhds_zero.mpr fun r hr ↦ ?_
      obtain ⟨ε, hε_pos, hε_le⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ r := by
        rcases eq_or_ne r ⊤ with rfl | hr_top
        · exact ⟨1, zero_lt_one, le_top⟩
        · exact ⟨r.toReal, ENNReal.toReal_pos hr.ne' hr_top,
            (ENNReal.ofReal_toReal hr_top).le⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε_pos
      obtain ⟨s₀, hs₀_pos, hs₀⟩ := hmem k
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [Iio_mem_nhds hs₀_pos] with s hs_lt hs_pos
      calc
        γ (T s (f + emb g)) ≤ γ (T s₀ (f + emb g)) :=
          hγ.1 (hT_f_cl g hs_pos) (hT_f_cl g hs₀_pos)
            (hT_mono (f + emb g) hs_pos hs_lt.le) (hT_f_sub g hs₀_pos)
        _ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := hs₀.le
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hk.le
        _ ≤ r := hε_le
  have h_open : ∀ k : ℕ, IsOpen (A k) := by
    intro k
    refine Metric.isOpen_iff.mpr fun g hg ↦ ?_
    obtain ⟨s₀, hs₀_pos, hs₀_lt⟩ := hg
    let β : ℝ := s₀ / 3
    have hβ_pos : 0 < β := by positivity
    have h3β : 3 * β = s₀ := by dsimp only [β]; ring
    obtain ⟨δ, hδ_pos, hδ⟩ := hT_diff g hβ_pos
    refine ⟨δ, hδ_pos, fun g' hg' ↦ ?_⟩
    obtain ⟨w, hw_eq, hw_T⟩ := hδ g' (Metric.mem_ball.mp hg')
    obtain ⟨x₀, hx₀⟩ := hT_f_ne g hβ_pos
    have hne_inter : (T β (f + emb g) ∩ T β w).Nonempty :=
      ⟨x₀, hx₀, hw_T.symm ▸ hT_f_sub g hβ_pos hx₀⟩
    have hsub : T β (f + emb g') ⊆ T s₀ (f + emb g) := by
      rw [← hw_eq, ← h3β]
      exact (hT_add (f + emb g) w hβ_pos hne_inter).trans inter_subset_left
    have hγ_le : γ (T β (f + emb g')) ≤ γ (T s₀ (f + emb g)) :=
      hγ.1 (hT_f_cl g' hβ_pos) (hT_f_cl g hs₀_pos) hsub (hT_f_sub g hs₀_pos)
    exact ⟨β, hβ_pos, hγ_le.trans_lt hs₀_lt⟩
  have h_dense : ∀ k : ℕ, Dense (A k) := by
    intro k
    refine Metric.dense_iff.mpr fun h r hr_pos ↦ ?_
    let ε' : ℝ := min r (1 / ((k : ℝ) + 1)) / 2
    have hε'_pos : 0 < ε' := half_pos (lt_min hr_pos (by positivity))
    have hε'_lt_r : ε' < r :=
      (half_lt_self (lt_min hr_pos (by positivity))).trans_le (min_le_left _ _)
    have hε'_lt_k : ε' < 1 / ((k : ℝ) + 1) :=
      (half_lt_self (lt_min hr_pos (by positivity))).trans_le (min_le_right _ _)
    obtain ⟨δ, hδ_pos, hδ_ex⟩ := hT_small hε'_pos
    obtain ⟨x₀, hx₀⟩ := hT_f_ne h hδ_pos
    obtain ⟨g, hg_dist, hxg, hγg⟩ := hδ_ex x₀ (hT_f_sub h hδ_pos hx₀)
    let h' : P := h + g
    have hball : h' ∈ Metric.ball h r := by
      rw [Metric.mem_ball]
      exact (hdist_add h g).trans_lt (hg_dist.trans_lt hε'_lt_r)
    have hsum_eq : (f + emb h) + emb g = f + emb h' := by
      rw [add_assoc, ← hemb_add h g]
    have hsub : T δ (f + emb h') ⊆ T (3 * δ) (emb g) := by
      rw [← hsum_eq]
      exact (hT_add (f + emb h) (emb g) hδ_pos ⟨x₀, hx₀, hxg⟩).trans inter_subset_right
    have h3δ_pos : 0 < 3 * δ := by positivity
    obtain ⟨h3δ_cl, h3δ_sub⟩ := hT_emb_cl g h3δ_pos
    have hγ_lt : γ (T δ (f + emb h')) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      calc
        γ (T δ (f + emb h')) ≤ γ (T (3 * δ) (emb g)) :=
          hγ.1 (hT_f_cl h' hδ_pos) h3δ_cl hsub h3δ_sub
        _ ≤ ENNReal.ofReal ε' := hγg
        _ < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hε'_lt_k
    exact ⟨h', hball, δ, hδ_pos, hγ_lt⟩
  rw [hW_eq]
  exact ⟨IsGδ.iInter_of_isOpen h_open, dense_iInter_of_isOpen_nat h_open h_dense⟩

/-- Every `γ`-well-posed perturbation `g ∈ W` satisfies `(⋂ ε > 0, T ε (f + emb g)).Nonempty`; in
particular, under the hypotheses of `isGDelta_and_dense_cantorWellPosedSet`, the solution locus
`U = {g : P | (⋂ ε > 0, T ε (f + emb g)).Nonempty}` contains the dense `Gδ` set `W` (hence belongs
to `residual P`). -/
theorem cantorWellPosedSet_subset_nonempty_iInter {X : Type*} [TopologicalSpace X] {S : Set X}
    {γ : Set X → ℝ≥0∞} {P₁ : Type*} [Add P₁] {P : Type*} (emb : P → P₁) (f : P₁)
    (T : ℝ → P₁ → Set X) (hγ : IsCantorMeasure S γ)
    (hT_f_ne : ∀ g : P, ∀ {ε : ℝ}, 0 < ε → (T ε (f + emb g)).Nonempty)
    (hT_f_cl : ∀ g : P, ∀ {ε : ℝ}, 0 < ε → IsClosed (T ε (f + emb g)))
    (hT_f_sub : ∀ g : P, ∀ {ε : ℝ}, 0 < ε → T ε (f + emb g) ⊆ S)
    (hT_mono : ∀ u : P₁, ∀ {δ ε : ℝ}, 0 < δ → δ ≤ ε → T δ u ⊆ T ε u) :
    {g : P | Tendsto (fun s : ℝ ↦ γ (T s (f + emb g))) (𝓝[>] 0) (𝓝 0)} ⊆
      {g : P | (⋂ ε : {r : ℝ // 0 < r}, T ε.1 (f + emb g)).Nonempty} := by
  intro g hg
  let B : ℕ → Set X := fun n ↦ T (1 / ((n : ℝ) + 1)) (f + emb g)
  have hne : ∀ n, (B n).Nonempty := fun n ↦ hT_f_ne g (by positivity)
  have hcl : ∀ n, IsClosed (B n) := fun n ↦ hT_f_cl g (by positivity)
  have hsub : ∀ n, B n ⊆ S := fun n ↦ hT_f_sub g (by positivity)
  have hanti : Antitone B := fun m n hmn ↦
    hT_mono (f + emb g) (by positivity)
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 1))
  have hseq_pos : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun n : ℕ ↦ show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  obtain ⟨x, hx⟩ := hγ.2 B hne hcl hsub hanti (hg.comp hseq_pos)
  refine ⟨x, mem_iInter.mpr fun ⟨ε, hε⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact hT_mono (f + emb g) (by positivity) hn.le (mem_iInter.mp hx n)

end RepairedCantorVariational

/-! ### Explicit Deduction of the `PerturbationSpace` Variational Theorem -/

namespace PerturbationSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X}

private lemma ereal_add_coe_add' (z : EReal) (a b : ℝ) :
    z + ((a + b : ℝ) : EReal) = z + (a : EReal) + (b : EReal) := by
  induction z with
  | bot => simp
  | top => simp
  | coe r => simp only [← EReal.coe_add, add_assoc]

/-- Explicit derivation of `PerturbationSpace.isGDelta_and_dense_wpmcSet` as an instance of the
abstract Cantor-measure variational theorem `isGDelta_and_dense_cantorWellPosedSet` with
`γ = eNetNoncompactness` and `T ε u = epsArgmin u S ε`. -/
theorem isGDelta_and_dense_wpmcSet_via_abstract [CompleteSpace X] (P : PerturbationSpace X S)
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S) {f : X → EReal} (hf_prop : IsProperOn S f)
    (hf_lsc : LowerSemicontinuousOn f S) (hf_bdd : IsBoundedBelowOn S f) :
    IsGδ (P.wpmcSet f) ∧ Dense (P.wpmcSet f) := by
  obtain ⟨_, x₀, hx₀S, hfx₀_top⟩ := hf_prop
  obtain ⟨c, hc_pos, hc_sup⟩ := P.exists_sup_le
  -- Ambient semigroup P₁ of functions bounded below on S and finite at x₀ ∈ S
  let P₁ := {u : X → EReal // IsBoundedBelowOn S u ∧ u x₀ ≠ ⊤}
  let instAddSemigroupP₁ : AddSemigroup P₁ :=
    { add := fun u v ↦ ⟨u.1 + v.1, by
        obtain ⟨mu, hmu⟩ := u.2.1
        obtain ⟨mv, hmv⟩ := v.2.1
        refine ⟨⟨mu + mv, fun x hxS ↦ ?_⟩, ?_⟩
        · rw [EReal.coe_add]
          exact add_le_add (hmu x hxS) (hmv x hxS)
        · have hu_bot : u.1 x₀ ≠ ⊥ := ((EReal.bot_lt_coe mu).trans_le (hmu x₀ hx₀S)).ne'
          have hv_bot : v.1 x₀ ≠ ⊥ := ((EReal.bot_lt_coe mv).trans_le (hmv x₀ hx₀S)).ne'
          lift u.1 x₀ to ℝ using ⟨u.2.2, hu_bot⟩ with ru hru
          lift v.1 x₀ to ℝ using ⟨v.2.2, hv_bot⟩ with rv hrv
          change u.1 x₀ + v.1 x₀ ≠ ⊤
          rw [← hru, ← hrv, ← EReal.coe_add]
          exact EReal.coe_ne_top _⟩
      add_assoc := fun u v w ↦ Subtype.ext (add_assoc u.1 v.1 w.1) }
  have hP₁_prop : ∀ u : P₁, IsProperOn S u.1 := by
    intro u
    obtain ⟨m, hm⟩ := u.2.1
    exact ⟨fun x hxS ↦ ((EReal.bot_lt_coe m).trans_le (hm x hxS)).ne', x₀, hx₀S, u.2.2⟩
  let zeroCone : P.ConeType := ⟨0, P.zero_mem_cone hS_ne⟩
  let addCone : P.ConeType → P.ConeType → P.ConeType :=
    fun u v ↦ ⟨u.1 + v.1, P.cone.add_mem u.2 v.2⟩
  have hnsmul_cone : ∀ (n : ℕ) (u : P.ConeType), ((n • u.1 : P.Span) : X → ℝ) ∈ P.cone := by
    intro n u
    induction n with
    | zero => simpa only [zero_smul, Submodule.coe_zero] using P.zero_mem_cone hS_ne
    | succ k ih =>
      simpa only [succ_nsmul, Submodule.coe_add] using P.cone.add_mem ih u.2
  let instAddMonoidCone : AddMonoid P.ConeType :=
    { zero := zeroCone
      add := addCone
      nsmul := fun n u ↦ ⟨n • u.1, hnsmul_cone n u⟩
      nsmul_zero := fun u ↦ Subtype.ext (zero_smul ℕ u.1)
      nsmul_succ := fun n u ↦ Subtype.ext (succ_nsmul u.1 n)
      add_assoc := fun u v w ↦ Subtype.ext (add_assoc u.1 v.1 w.1)
      zero_add := fun u ↦ Subtype.ext (zero_add u.1)
      add_zero := fun u ↦ Subtype.ext (add_zero u.1) }
  let spanToP₁ : P.Span → P₁ := fun h ↦
    ⟨fun x ↦ ((h : X → ℝ) x : EReal),
      ⟨-(c * ‖h‖), fun x hxS ↦ EReal.coe_le_coe_iff.mpr (neg_le_of_abs_le (hc_sup h x hxS))⟩,
      EReal.coe_ne_top _⟩
  let emb : P.ConeType → P₁ := fun g ↦ spanToP₁ g.1
  let f₁ : P₁ := ⟨f, hf_bdd, hfx₀_top⟩
  let T : ℝ → P₁ → Set X := fun ε u ↦ epsArgmin u.1 S ε
  have hlsc_fg : ∀ g : P.ConeType, LowerSemicontinuousOn (f₁ + emb g).1 S := by
    intro g
    have hg_cont : ContinuousOn (fun x ↦ ((g.1 : X → ℝ) x : EReal)) S :=
      continuous_coe_real_ereal.comp_continuousOn (P.continuousOn_span g.1 g.1.2)
    exact hf_lsc.add' hg_cont.lowerSemicontinuousOn fun x _ ↦
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have hlsc_emb : ∀ g : P.ConeType, LowerSemicontinuousOn (emb g).1 S := fun g ↦
    (continuous_coe_real_ereal.comp_continuousOn
      (P.continuousOn_span g.1 g.1.2)).lowerSemicontinuousOn
  have habs := @isGDelta_and_dense_cantorWellPosedSet X _ S eNetNoncompactness P₁
    instAddSemigroupP₁ P.ConeType _ _ instAddMonoidCone emb f₁ T
    (isCantorMeasure_eNetNoncompactness S)
    (fun h g ↦ Subtype.ext (by
      ext x
      change (((h.1 + g.1 : P.Span) : X → ℝ) x : EReal) =
        ((h.1 : X → ℝ) x : EReal) + ((g.1 : X → ℝ) x : EReal)
      simp [EReal.coe_add]))
    (fun h g ↦ by
      change dist (addCone h g) h ≤ dist zeroCone g
      simp only [addCone, zeroCone, Subtype.dist_eq, dist_eq_norm, add_sub_cancel_left, zero_sub,
        norm_neg, le_rfl])
    (fun g _ hε ↦ nonempty_epsArgmin (hP₁_prop (f₁ + emb g)) (f₁ + emb g).2.1 hε)
    (fun g _ _ ↦ isClosed_epsArgmin hS_cl (hlsc_fg g) _)
    (fun _ _ _ ↦ epsArgmin_subset)
    (fun g _ _ ↦ ⟨isClosed_epsArgmin hS_cl (hlsc_emb g) _, epsArgmin_subset⟩)
    (fun _ _ _ _ hδε ↦ epsArgmin_mono hδε)
    (fun u v _ _ hne ↦ epsArgmin_add_subset (hP₁_prop u) (hP₁_prop v) u.2.1 v.2.1 hne)
    (fun g ε hε ↦ by
      refine ⟨ε / (2 * c), by positivity, fun g' hg' ↦ ?_⟩
      let h : P.Span := g'.1 - g.1
      have hh_norm : ‖h‖ < ε / (2 * c) := by
        simpa only [Subtype.dist_eq, dist_eq_norm] using hg'
      refine ⟨spanToP₁ h, Subtype.ext ?_, ?_⟩
      · ext x
        have hsub : (g'.1 : X → ℝ) x = (g.1 : X → ℝ) x + (h : X → ℝ) x := by simp [h]
        change (f x + ((g.1 : X → ℝ) x : EReal)) + ((h : X → ℝ) x : EReal) =
          f x + ((g'.1 : X → ℝ) x : EReal)
        rw [hsub, ereal_add_coe_add']
      · obtain ⟨vh, hvh⟩ := sInf_eq_coe_of_isProperOn_of_isBoundedBelowOn
          (hP₁_prop (spanToP₁ h)) (spanToP₁ h).2.1
        refine Subset.antisymm epsArgmin_subset fun x hxS ↦ ⟨hxS, ?_⟩
        change ((h : X → ℝ) x : EReal) ≤ sInf ((spanToP₁ h).1 '' S) + (ε : EReal)
        have hle_inf : (((h : X → ℝ) x - ε : ℝ) : EReal) ≤ sInf ((spanToP₁ h).1 '' S) := by
          refine le_sInf ?_
          rintro _ ⟨y, hyS, rfl⟩
          rw [EReal.coe_le_coe_iff]
          have h1 : |(h : X → ℝ) x| ≤ c * ‖h‖ := hc_sup h x hxS
          have h2 : |(h : X → ℝ) y| ≤ c * ‖h‖ := hc_sup h y hyS
          have h3 : 2 * c * ‖h‖ < ε := by
            have := mul_lt_mul_of_pos_left hh_norm (mul_pos zero_lt_two hc_pos)
            field_simp [hc_pos.ne'] at this
            linarith
          linarith [le_abs_self ((h : X → ℝ) x), neg_le_of_abs_le h2]
        rw [hvh, EReal.coe_le_coe_iff] at hle_inf
        rw [hvh, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith)
    (fun {ε} hε ↦ by
      obtain ⟨δ, hδ_pos, hδ⟩ := P.exists_small_alpha ε hε
      refine ⟨δ, hδ_pos, fun x hxS ↦ ?_⟩
      obtain ⟨g, hg_cone, hg_norm, hxg, hαg⟩ := hδ x hxS
      refine ⟨⟨g, hg_cone⟩, ?_, hxg, hαg⟩
      change dist zeroCone ⟨g, hg_cone⟩ ≤ ε
      simpa only [zeroCone, Subtype.dist_eq, dist_zero_left, norm_neg] using hg_norm)
  have hset_eq : P.wpmcSet f =
      {g : P.ConeType |
        Tendsto (fun s : ℝ ↦ eNetNoncompactness (T s (f₁ + emb g))) (𝓝[>] 0) (𝓝 0)} := by
    ext g
    rw [mem_wpmcSet_iff]
    exact isWPMC_iff_tendsto_eNetNoncompactness hS_cl (hP₁_prop (f₁ + emb g)) (hlsc_fg g)
      (f₁ + emb g).2.1
  rwa [hset_eq]

/-- Deduction of `PerturbationSpace.exists_lt_and_isWPMC` from the abstract Cantor-measure
variational theorem via `isGDelta_and_dense_wpmcSet_via_abstract`. -/
theorem exists_lt_and_isWPMC_via_abstract [CompleteSpace X] (P : PerturbationSpace X S)
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S) {f : X → EReal} (hf_prop : IsProperOn S f)
    (hf_lsc : LowerSemicontinuousOn f S) (hf_bdd : IsBoundedBelowOn S f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : P.Span, (g : X → ℝ) ∈ P.cone ∧ ‖g‖ < ε ∧
      IsWPMC (fun x ↦ f x + ((g : X → ℝ) x : EReal)) S ∧
      (epsArgmin (fun x ↦ f x + ((g : X → ℝ) x : EReal)) S 0).Nonempty := by
  have hdense := (P.isGDelta_and_dense_wpmcSet_via_abstract hS_ne hS_cl hf_prop hf_lsc hf_bdd).2
  let z₀ : P.ConeType := ⟨0, P.zero_mem_cone hS_ne⟩
  have hball_ne : (Metric.ball z₀ ε).Nonempty := ⟨z₀, Metric.mem_ball_self hε⟩
  obtain ⟨g, hg_ball, hg_wpmc⟩ := hdense.inter_open_nonempty _ Metric.isOpen_ball hball_ne
  rw [mem_wpmcSet_iff] at hg_wpmc
  have hg_norm : ‖g.1‖ < ε := by
    simpa only [Metric.mem_ball, Subtype.dist_eq, z₀, dist_zero_right] using hg_ball
  exact ⟨g.1, g.2, hg_norm, hg_wpmc, hg_wpmc.2.1⟩

end PerturbationSpace

end Papers.arxiv_2304_11647
