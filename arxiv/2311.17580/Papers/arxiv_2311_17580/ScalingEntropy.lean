module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev, "Scaling entropy growth
   gap", arXiv:2311.17580, https://arxiv.org/abs/2311.17580v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev,
"Scaling entropy growth gap", arXiv:2311.17580 (v1), https://arxiv.org/abs/2311.17580v1.
Original paper copyright (c) 2023 Georgii Veprev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/


public import PaperLib.Dynamics.OrbitEquivalence.Profinite
public import Papers.arxiv_2311_17580.ZatitskiyInvariance
public import TauCeti.GroupTheory.Amenable.Foelner

import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Scaling Entropy Invariant, Natural Bounds, and Scaling Entropy Growth Gap

This module defines the scaling entropy asymptotic class $\mathcal{H}(X, \mu, G, \lambda)$ of a
probability-measure-preserving action on a standard Borel probability space, proves the natural
lower and upper bounds $1 \precsim \mathcal{H}(\alpha, \lambda) \precsim |F_n|$, and defines the
scaling entropy growth gap property together with its independence of the choice of Følner
sequence.

## Main declarations

- `MeasureTheory.scalingEntropy`, `MeasureTheory.scalingEntropy_eq_scalingClassOf`,
  `MeasurableEquiv.scalingEntropy_eq`: the scaling entropy asymptotic class and its invariance
  under choice of summable admissible generating semimetric and equivariant measurable isomorphism.
- `MeasureTheory.zero_le_scalingEntropy`, `MeasureTheory.one_le_scalingEntropy`,
  `MeasureTheory.one_le_scalingEntropy_of_isEssentiallyFree`,
  `MeasureTheory.scalingDominates_scalingEntropyFun_card`, `MeasureTheory.scalingEntropy_le_card`:
  natural lower and upper bounds $1 \precsim \mathcal{H}(\alpha, \lambda) \precsim |F_n|$.
- `MeasureTheory.HasScalingEntropyGap`, `MeasureTheory.HasScalingEntropyGap.lower_bound`,
  `MeasureTheory.hasScalingEntropyGap_of_isFoelnerSeq_tendsto`,
  `MeasureTheory.hasScalingEntropyGap_iff_of_isFoelnerSeq`,
  `MeasureTheory.HasScalingEntropyGapGroup`,
  `MeasureTheory.hasScalingEntropyGapGroup_iff_of_isFoelnerSeq`,
  `MeasureTheory.hasScalingEntropyGapGroup_iff_forall_isFoelnerSeq`: the scaling entropy growth gap
  along a Følner sequence and for an amenable group, monotone divergent bound upgrade, and
  independence of the Følner sequence.

## Source correspondence

Coverage of `main.tex` (`arXiv:2311.17580v1`):
- Section 1.1 (lines 233–241):
  - Definition 5 (lines 233–236): `MeasureTheory.scalingEntropy`,
    `MeasureTheory.scalingEntropy_eq_scalingClassOf`.
  - Equation (5) (lines 238–241): `MeasureTheory.one_le_scalingEntropy`,
    `MeasureTheory.one_le_scalingEntropy_of_isEssentiallyFree`,
    `MeasureTheory.scalingDominates_scalingEntropyFun_card`, `MeasureTheory.scalingEntropy_le_card`.
- Section 1.2 (`lines 248–254`):
  - Definition 6 (lines 250–253) and Følner-sequence independence:
    `MeasureTheory.HasScalingEntropyGap`, `MeasureTheory.HasScalingEntropyGapGroup`,
    `MeasureTheory.hasScalingEntropyGap_iff_of_isFoelnerSeq`,
    `MeasureTheory.hasScalingEntropyGapGroup_iff_forall_isFoelnerSeq`.

## Formalization Notes

None.
-/

public section

open Set Filter Function MeasureTheory
open scoped ENNReal Pointwise Topology symmDiff

namespace Papers.arxiv_2311_17580

/-! ### Scaling entropy invariant and natural growth bounds -/

section ScalingEntropyDefAndBounds

/-- **Scaling entropy** $\mathcal{H}(X, \mu, G, \lambda)$ (Definition 5): the asymptotic class
`[scalingEntropyFun μ F (stdBorelMetric X)] : ScalingClass` of the scaling entropy function for a
canonical summable admissible generating semimetric (and hence for every summable admissible
generating semimetric by Zatitskiy's invariance theorem). -/
noncomputable def scalingEntropy (G : Type*) {X : Type*} [Group G] [MeasurableSpace X]
    [StandardBorelSpace X] (μ : Measure X) (F : ℕ → Finset G) [MulAction G X] : ScalingClass :=
  scalingClassOf (scalingEntropyFun μ F (stdBorelMetric X))

theorem scalingEntropy_def (G : Type*) {X : Type*} [Group G] [MeasurableSpace X]
    [StandardBorelSpace X] (μ : Measure X) (F : ℕ → Finset G) [MulAction G X] :
    scalingEntropy G μ F = scalingClassOf (scalingEntropyFun μ F (stdBorelMetric X)) := by rfl

/-- By Zatitskiy's invariance theorem, `scalingEntropy G μ F` equals `scalingClassOf` of
`scalingEntropyFun μ F ρ` for every summable admissible generating semimetric `ρ`. -/
theorem scalingEntropy_eq_scalingClassOf {G X : Type*} [Group G] [MeasurableSpace X]
    [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X]
    [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
    {F : ℕ → Finset G} (hF : Group.IsFoelnerSeq F) {ρ : X → X → ℝ}
    (hρ_sum : IsSummableSemimetric μ ρ) (hρ_adm : IsAdmissibleSemimetric μ ρ)
    (hρ_gen : IsGeneratingSemimetric G μ ρ) :
    scalingEntropy G μ F = scalingClassOf (scalingEntropyFun μ F ρ) := by
  rw [scalingEntropy_def, scalingClassOf_eq_scalingClassOf_iff]
  exact scalingEquiv_scalingEntropyFun μ hF
    (isSummableSemimetric_stdBorelMetric μ) (isAdmissibleSemimetric_stdBorelMetric μ)
    (isGeneratingSemimetric_stdBorelMetric G μ) hρ_sum hρ_adm hρ_gen

/-- Equivariant measure-preserving measurable equivalences preserve `scalingEntropy`. -/
theorem scalingEntropy_eq_of_measurableEquiv {G X Y : Type*} [Group G]
    [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (e : X ≃ᵐ Y) {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
    [MulAction G Y]
    (he : MeasurePreserving e μ ν) (heq : ∀ (g : G) (x : X), e (g • x) = g • e x)
    {F : ℕ → Finset G} (hF : Group.IsFoelnerSeq F) :
    scalingEntropy G μ F = scalingEntropy G ν F := by
  let ω : X → X → ℝ := fun x y ↦ stdBorelMetric Y (e x) (e y)
  have hω_meas : IsMeasurableSemimetric ω :=
    (isMeasurableSemimetric_stdBorelMetric Y).comp e.measurable
  have hω_sum : IsSummableSemimetric μ ω :=
    hω_meas.isSummableSemimetric_of_le fun _ _ ↦ stdBorelMetric_le_one Y _ _
  have hω_adm : IsAdmissibleSemimetric μ ω := by
    rw [isAdmissibleSemimetric_iff]
    refine ⟨hω_meas, fun ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := (isAdmissibleSemimetric_stdBorelMetric ν).exists_isEpsEntropyCover hε
    exact ⟨k, (isEpsEntropyCover_pullback_iff e he (stdBorelMetric Y) ε k).mpr hk⟩
  have hω_gen : IsGeneratingSemimetric G μ ω := by
    rw [isGeneratingSemimetric_iff]
    refine ⟨hω_meas, Set.univ, MeasurableSet.univ, by simp, fun x _ y _ hxy ↦ ?_⟩
    exact ⟨1, by simpa [ω, one_smul] using stdBorelMetric_pos_iff.mpr (e.injective.ne hxy)⟩
  rw [scalingEntropy_eq_scalingClassOf μ hF hω_sum hω_adm hω_gen, scalingEntropy_def,
    scalingClassOf_eq_scalingClassOf_iff]
  have heq_fun : scalingEntropyFun μ F ω = scalingEntropyFun ν F (stdBorelMetric Y) := by
    ext n ε
    exact scalingEntropyFun_pullback_eq e he heq F (stdBorelMetric Y) n ε
  rw [heq_fun]
  exact scalingEquiv_refl _

/-- Upper bound in Equation (5): for any `[0, 1]`-bounded admissible semimetric `ρ` and any nonempty
finite sets `F n`, `scalingEntropyFun μ F ρ` is dominated by `|F n|`. -/
private theorem scalingDominates_scalingEntropyFun_card_of_le_one
    {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
    (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    (F : ℕ → Finset G) (hF : ∀ n, (F n).Nonempty)
    {ρ : X → X → ℝ} (hadm : IsAdmissibleSemimetric μ ρ) (hle : ∀ x y, ρ x y ≤ 1) :
    scalingDominates (scalingEntropyFun μ F ρ) (fun n _ ↦ ((F n).card : ℝ)) := by
  rw [scalingDominates_iff]
  intro ε hε
  refine ⟨1, zero_lt_one, seqDominates_iff.mpr ?_⟩
  let η : ℝ := (min (ε / 3) (1 / 2)) ^ 2
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by
    have : min (ε / 3) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hnn : 0 ≤ min (ε / 3) (1 / 2) := by positivity
    nlinarith
  have h2sqrt : 2 * Real.sqrt η ≤ ε := by
    rw [Real.sqrt_sq (by positivity)]
    linarith [min_le_left (ε / 3) (1 / 2)]
  let C : ℝ := max 1 (2 * epsEntropy μ ρ η)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), Eventually.of_forall fun n ↦ ?_⟩
  have hanti := scalingEntropyFun_anti_eps F hadm n (by positivity) h2sqrt
  refine hanti.trans ?_
  rw [scalingEntropyFun_apply]
  let e : Fin (F n).card ≃ {g // g ∈ F n} := (F n).equivFin.symm
  let ρs : Fin (F n).card → X → X → ℝ := fun i x y ↦ ρ ((e i).1 • x) ((e i).1 • y)
  have hadm_i : ∀ i, IsAdmissibleSemimetric μ (ρs i) := fun i ↦ hadm.comp_smul (e i).1
  have hle_i : ∀ i, ∀ᵐ p ∂(μ.prod μ), ρs i p.1 p.2 ≤ 1 :=
    fun i ↦ Eventually.of_forall fun p ↦ hle _ _
  have havg_eq : groupAvgSemimetric (F n) ρ =
      fun x y ↦ ((F n).card : ℝ)⁻¹ * ∑ i : Fin (F n).card, ρs i x y := by
    ext x y
    simp only [groupAvgSemimetric_def]
    congr 1
    rw [← Finset.sum_coe_sort (F n) (fun g ↦ ρ (g • x) (g • y))]
    exact (e.sum_comp (fun g : {g // g ∈ F n} ↦ ρ (g.1 • x) (g.1 • y))).symm
  rw [havg_eq]
  have hent_i : ∀ i, epsEntropy μ (ρs i) η = epsEntropy μ ρ η :=
    fun i ↦ epsEntropy_comp_smul_eq μ ρ (e i).1 η
  by_cases hpos : 0 < epsEntropy μ ρ η
  · have hpos_i : ∀ i, 0 < epsEntropy μ (ρs i) η := fun i ↦ (hent_i i).symm ▸ hpos
    have hupper := epsEntropy_two_mul_sqrt_avg_le_two_mul_sum μ (hF n).card_pos ρs hadm_i hle_i
      ⟨hη0, hη1⟩ hpos_i
    have hsum_eq : 2 * ∑ i : Fin (F n).card, epsEntropy μ (ρs i) η =
        (2 * epsEntropy μ ρ η) * ((F n).card : ℝ) := by
      simp [hent_i]; ring
    refine hupper.trans ?_
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
  · have hzero : epsEntropy μ ρ η = 0 :=
      le_antisymm (not_lt.mp hpos) (epsEntropy_nonneg μ ρ η)
    have hmin_eq : ∀ i, minEpsEntropyCover μ (ρs i) η = 1 := fun i ↦ by
      have hi0 : epsEntropy μ (ρs i) η = 0 := (hent_i i).trans hzero
      have hex_i := (hadm_i i).exists_isEpsEntropyCover hη0
      have hpos_m := minEpsEntropyCover_pos hex_i
      by_contra hne1
      have h2m : 2 ≤ minEpsEntropyCover μ (ρs i) η := by omega
      have hpos' : 0 < epsEntropy μ (ρs i) η := by
        rw [epsEntropy_def]
        exact Real.logb_pos (by norm_num) (by exact_mod_cast (lt_of_lt_of_le (by norm_num) h2m))
      linarith
    have hcov_one : ∀ i, IsEpsEntropyCover μ (ρs i) η 1 := fun i ↦
      (hmin_eq i) ▸ isEpsEntropyCover_minEpsEntropyCover ((hadm_i i).exists_isEpsEntropyCover hη0)
    have hcov_avg : IsEpsEntropyCover μ (fun x y ↦ ((F n).card : ℝ)⁻¹ * ∑ i, ρs i x y)
        (2 * Real.sqrt η) (2 ^ (F n).card) := by
      have hcov_one_spec : ∀ i, ∃ (X₀ : Set X) (P₀ : Set X),
          MeasurableSet X₀ ∧ MeasurableSet P₀ ∧ X₀ ∪ P₀ = Set.univ ∧
          μ X₀ < ENNReal.ofReal η ∧ semimetricDiam (ρs i) P₀ < ENNReal.ofReal η := fun i ↦ by
        obtain ⟨_, X₀, P, hX₀, hP, huniv, hμX₀, hdiam⟩ := isEpsEntropyCover_iff.mp (hcov_one i)
        refine ⟨X₀, P 0, hX₀, hP 0, ?_, hμX₀, hdiam 0⟩
        have hU0 : (⋃ j : Fin 1, P j) = P 0 := by ext x; simp
        rwa [← hU0]
      choose X₀_i P₀_i hX₀_i hP₀_i huniv_i hμX₀_i hdiam_i using hcov_one_spec
      let k := (F n).card
      let s : ℝ := Real.sqrt η
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hη0
      have hs_lt_one : s < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt hη0.le hη1
      have hs_sq : s ^ 2 = η := Real.sq_sqrt hη0.le
      have h2s_pos : 0 < 2 * s := by positivity
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (hF n).card_pos
      let badInd : X → ℝ≥0∞ := fun x ↦ ∑ i : Fin k, (X₀_i i).indicator 1 x
      have hbadInd_meas : Measurable badInd :=
        Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator (hX₀_i i)
      let E : Set X := {x : X | ENNReal.ofReal (s * k) ≤ badInd x}
      have hE_meas : MeasurableSet E := hbadInd_meas measurableSet_Ici
      have hμE_le : μ E ≤ ENNReal.ofReal s := by
        have hmarkov := mul_meas_ge_le_lintegral (μ := μ) hbadInd_meas (ENNReal.ofReal (s * k))
        have hlint : ∫⁻ x, badInd x ∂μ ≤ ENNReal.ofReal ((k : ℝ) * η) := by
          calc ∫⁻ x, badInd x ∂μ
            _ = ∑ i : Fin k, ∫⁻ x, (X₀_i i).indicator 1 x ∂μ :=
              lintegral_finsetSum Finset.univ fun i _ ↦ measurable_const.indicator (hX₀_i i)
            _ = ∑ i : Fin k, μ (X₀_i i) :=
              Finset.sum_congr rfl fun i _ ↦ lintegral_indicator_one (hX₀_i i)
            _ ≤ ∑ _i : Fin k, ENNReal.ofReal η := Finset.sum_le_sum fun i _ ↦ (hμX₀_i i).le
            _ = (k : ℝ≥0∞) * ENNReal.ofReal η := by simp
            _ = ENNReal.ofReal ((k : ℝ) * η) := by
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
        have hprod_eq : ENNReal.ofReal ((k : ℝ) * η) =
            ENNReal.ofReal (s * k) * ENNReal.ofReal s := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hs_pos.le (Nat.cast_nonneg k))]
          congr 1; rw [← hs_sq]; ring
        have hc0 : ENNReal.ofReal (s * k) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (mul_pos hs_pos hk_pos)).ne'
        calc μ E = (ENNReal.ofReal (s * k))⁻¹ * (ENNReal.ofReal (s * k) * μ E) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
          _ ≤ (ENNReal.ofReal (s * k))⁻¹ * (ENNReal.ofReal (s * k) * ENNReal.ofReal s) := by
              refine mul_le_mul_right (hmarkov.trans (hprod_eq ▸ hlint)) _
          _ = ENNReal.ofReal s := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
      let evB : (Fin k → Bool) ≃ Fin (2 ^ k) :=
        Fintype.equivFinOfCardEq (by simp [Fintype.card_pi])
      let cell : (i : Fin k) → Bool → Set X
        | i, true => X₀_i i
        | i, false => P₀_i i
      let D : (Fin k → Bool) → Set X := fun f ↦ (⋂ i : Fin k, cell i (f i)) \ E
      refine isEpsEntropyCover_iff.mpr ⟨by positivity, E, fun c ↦ D (evB.symm c),
        hE_meas, fun c ↦ (MeasurableSet.iInter fun i ↦ by
          cases evB.symm c i <;> [exact hP₀_i i; exact hX₀_i i]).diff hE_meas, ?_, ?_, ?_⟩
      · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
        by_cases hxE : x ∈ E
        · exact Or.inl hxE
        · have hall : ∀ i : Fin k, ∃ b : Bool, x ∈ cell i b := fun i ↦ by
            by_cases hxi : x ∈ X₀_i i
            · exact ⟨true, hxi⟩
            · exact ⟨false, ((huniv_i i ▸ Set.mem_univ x : x ∈ X₀_i i ∪ P₀_i i).resolve_left hxi)⟩
          obtain ⟨f, hf⟩ := Classical.axiomOfChoice hall
          exact Or.inr (Set.mem_iUnion.mpr ⟨evB f,
            by simpa [D, evB.symm_apply_apply, hxE] using Set.mem_iInter.mpr hf⟩)
      · exact hμE_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff h2s_pos).mpr (by linarith))
      · intro c
        dsimp only
        let f := evB.symm c
        rcases (D f).eq_empty_or_nonempty with hempty | ⟨w, hwC, hwE⟩
        · rw [hempty, semimetricDiam_empty]
          exact ENNReal.ofReal_pos.mpr h2s_pos
        · let Nset : Finset (Fin k) := Finset.univ.filter fun i ↦ f i = true
          have hNset_card : (Nset.card : ℝ) < s * k := by
            have hle_ind : ENNReal.ofReal (Nset.card : ℝ) ≤ badInd w := by
              have h1 : ENNReal.ofReal (Nset.card : ℝ) = ∑ _i ∈ Nset, (1 : ℝ≥0∞) := by simp
              rw [h1]
              refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
                (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le)
              have hfi : f i = true := (Finset.mem_filter.mp hi).2
              have hw_i : w ∈ X₀_i i := by
                have hwi : w ∈ cell i (f i) := Set.mem_iInter.mp hwC i
                rw [hfi] at hwi; exact hwi
              simp [hw_i]
            by_contra hge
            push Not at hge
            exact hwE ((ENNReal.ofReal_le_ofReal hge).trans hle_ind)
          have hη_lt_s : η < s := by
            calc η = s * s := by rw [← hs_sq, sq]
              _ < 1 * s := mul_lt_mul_of_pos_right hs_lt_one hs_pos
              _ = s := one_mul s
          refine semimetricDiam_lt_ofReal_of_forall_le (δ := s + η) h2s_pos (by linarith)
            fun x hx y hy ↦ ?_
          have hsplit := (Finset.sum_add_sum_compl Nset (fun i ↦ ρs i x y)).symm
          have hsum1 : ∑ i ∈ Nset, ρs i x y ≤ (Nset.card : ℝ) := by
            simpa using Finset.sum_le_sum fun i _ ↦ hle _ _
          have hsum2 : ∑ i ∈ Nsetᶜ, ρs i x y ≤ (k : ℝ) * η := by
            calc ∑ i ∈ Nsetᶜ, ρs i x y
              _ ≤ ∑ _i ∈ Nsetᶜ, η := Finset.sum_le_sum fun i hi ↦ by
                have hfi : evB.symm c i = false := by
                  have hne : f i ≠ true := by simpa [Nset] using hi
                  cases h : f i <;> simp_all [f]
                have hx_i : x ∈ P₀_i i := by
                  have hxi := Set.mem_iInter.mp hx.1 i
                  rw [hfi] at hxi; exact hxi
                have hy_i : y ∈ P₀_i i := by
                  have hyi := Set.mem_iInter.mp hy.1 i
                  rw [hfi] at hyi; exact hyi
                exact (lt_of_semimetricDiam_lt_ofReal (hdiam_i i) hx_i hy_i).le
              _ = (Nsetᶜ.card : ℝ) * η := by simp
              _ ≤ (k : ℝ) * η := by
                have hcard_le : (Nsetᶜ.card : ℝ) ≤ k := by
                  exact_mod_cast (Finset.card_le_univ Nsetᶜ).trans (by simp)
                exact mul_le_mul_of_nonneg_right hcard_le hη0.le
          calc (k : ℝ)⁻¹ * ∑ i : Fin k, ρs i x y
            _ = (k : ℝ)⁻¹ * (∑ i ∈ Nset, ρs i x y + ∑ i ∈ Nsetᶜ, ρs i x y) := by rw [hsplit]
            _ ≤ (k : ℝ)⁻¹ * (s * k + (k : ℝ) * η) :=
              mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hk_pos.le)
            _ = s + η := by field_simp [hk_pos.ne']
    have hadm_avg := IsAdmissibleSemimetric.fin_avg (hF n).card_pos hadm_i
    have hlog_le := (epsEntropy_le_logb_iff hadm_avg (by positivity)
      (by positivity : 0 < 2 ^ (F n).card)).mpr hcov_avg
    have hlog_eq : Real.logb 2 ((2 ^ (F n).card : ℕ) : ℝ) = ((F n).card : ℝ) := by
      push_cast; rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    refine (hlog_le.trans_eq hlog_eq).trans ?_
    calc ((F n).card : ℝ) = 1 * ((F n).card : ℝ) := (one_mul _).symm
      _ ≤ C * ((F n).card : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)

/-- Upper bound in Equation (5): for any summable admissible semimetric `ρ` and any Følner
sequence `F`, $\Phi_\rho \precsim |F_n|$. -/
theorem scalingDominates_scalingEntropyFun_card
    {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]
    (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    (F : ℕ → Finset G) (hF : ∀ n, (F n).Nonempty)
    {ρ : X → X → ℝ} (hρ_sum : IsSummableSemimetric μ ρ) (hρ_adm : IsAdmissibleSemimetric μ ρ) :
    scalingDominates (scalingEntropyFun μ F ρ) (fun n _ ↦ ((F n).card : ℝ)) := by
  rw [scalingDominates_iff]
  intro ε hε
  obtain ⟨M, hM, hadmM, hcutoff⟩ :=
    exists_bounded_cutoff_scalingEntropyFun_le μ F hF hρ_sum hρ_adm hε
  let ρ_scaled : X → X → ℝ := fun x y ↦ (2 * M)⁻¹ * min (ρ x y) (2 * M)
  have hadm_s : IsAdmissibleSemimetric μ ρ_scaled := hadmM.const_mul (by positivity)
  have hle_s : ∀ x y, ρ_scaled x y ≤ 1 := fun x y ↦ by
    dsimp only [ρ_scaled]
    rw [← div_eq_inv_mul, div_le_one (by positivity)]
    exact min_le_right _ _
  let ε₀ : ℝ := min (ε / (8 * M)) (ε / 4)
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨δ, hδ, C, hC, hev⟩ := by
    simpa only [seqDominates_iff] using
      (scalingDominates_iff.mp
        (scalingDominates_scalingEntropyFun_card_of_le_one μ F hF hadm_s hle_s)) ε₀ hε₀
  refine ⟨δ, hδ, seqDominates_iff.mpr ⟨C, hC, hev.mono fun n hn ↦ ?_⟩⟩
  refine (hcutoff n).trans ?_
  have hscale_eq : scalingEntropyFun μ F (fun x y ↦ min (ρ x y) (2 * M)) n (ε / 4) ≤
      scalingEntropyFun μ F ρ_scaled n ε₀ := by
    rw [scalingEntropyFun_apply, scalingEntropyFun_apply]
    refine epsEntropy_le_of_perturbation (hadmM.groupAvgSemimetric (F n))
      (hadm_s.groupAvgSemimetric (F n)) MeasurableSet.univ (le_refl 0)
      (by positivity : 0 < 2 * M) (le_refl 0) hε₀ (by simp) (fun x _ y _ ↦ ?_) ?_ ?_
    · simp only [groupAvgSemimetric_def, ρ_scaled]
      have hcard_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF n).card_pos
      have h2M : (2 * M) * (((F n).card : ℝ)⁻¹ * ∑ g ∈ F n,
          (2 * M)⁻¹ * min (ρ (g • x) (g • y)) (2 * M)) =
          ((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, min (ρ (g • x) (g • y)) (2 * M) := by
        rw [← Finset.mul_sum, mul_left_comm]
        congr 1
        rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      linarith
    · have hle1 : ε₀ ≤ ε / (8 * M) := min_le_left _ _
      have hmul : 2 * M * ε₀ ≤ 2 * M * (ε / (8 * M)) :=
        mul_le_mul_of_nonneg_left hle1 (by positivity)
      have heq : 2 * M * (ε / (8 * M)) = ε / 4 := by
        field_simp [hM.ne']; ring
      linarith
    · have hle2 : ε₀ ≤ ε / 4 := min_le_right _ _
      linarith
  exact hscale_eq.trans hn

/-- Upper bound in Equation (5): $\mathcal{H}(X, \mu, G, \lambda) \precsim |F_n|$. -/
theorem scalingEntropy_le_card {G X : Type*} [Group G] [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
    [SMulInvariantMeasure G X μ] (F : ℕ → Finset G) (hF : ∀ n, (F n).Nonempty) :
    scalingEntropy G μ F ≤ scalingClassOf (fun n _ ↦ ((F n).card : ℝ)) := by
  rw [scalingEntropy_def, scalingClassOf_le_scalingClassOf_iff]
  exact scalingDominates_scalingEntropyFun_card_of_le_one μ F hF
    (isAdmissibleSemimetric_stdBorelMetric μ) (stdBorelMetric_le_one X)

/-- Lower bound in Equation (5): for any standard Borel probability space `(X, μ)`, the zero
function is always dominated by `scalingEntropy G μ F`. -/
theorem zero_le_scalingEntropy {G X : Type*} [Group G] [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) (F : ℕ → Finset G) [MulAction G X] :
    scalingClassOf (fun _ _ ↦ (0 : ℝ)) ≤ scalingEntropy G μ F := by
  rw [scalingEntropy_def, scalingClassOf_le_scalingClassOf_iff, scalingDominates_iff]
  intro _ _
  exact ⟨1, zero_lt_one, seqDominates_iff.mpr ⟨1, zero_lt_one, Eventually.of_forall fun n ↦
    by simpa using scalingEntropyFun_nonneg μ F (stdBorelMetric X) n 1⟩⟩

/-- Lower bound in Equation (5): whenever `μ` is not a point mass (`∀ x : X, μ {x} < 1`),
$1 \precsim \mathcal{H}(X, \mu, G, \lambda)$ for every measure-preserving action and sequence of
nonempty finite sets `F`. -/
theorem one_le_scalingEntropy {G X : Type*} [Group G] [MeasurableSpace X]
    [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X]
    [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
    (F : ℕ → Finset G) (hF : ∀ n, (F n).Nonempty) (hnot_dirac : ∀ x : X, μ {x} < 1) :
    scalingClassOf (fun _ _ ↦ (1 : ℝ)) ≤ scalingEntropy G μ F := by
  rw [scalingEntropy_def, scalingClassOf_le_scalingClassOf_iff, scalingDominates_iff]
  intro _ _
  have hpos_cover : ∃ ε₀ : ℝ, 0 < ε₀ ∧ 1 ≤ epsEntropy μ (stdBorelMetric X) ε₀ := by
    by_contra hnone
    push Not at hnone
    have hcov_n : ∀ n : ℕ, IsEpsEntropyCover μ (stdBorelMetric X) ((1 / 2 : ℝ) ^ (n + 1)) 1 := by
      intro n
      have hpos_n : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
      have hex_n := (isAdmissibleSemimetric_stdBorelMetric μ).exists_isEpsEntropyCover hpos_n
      have hlt1 : epsEntropy μ (stdBorelMetric X) ((1 / 2 : ℝ) ^ (n + 1)) < 1 :=
        hnone ((1 / 2 : ℝ) ^ (n + 1)) hpos_n
      have hmin1 : minEpsEntropyCover μ (stdBorelMetric X) ((1 / 2 : ℝ) ^ (n + 1)) = 1 := by
        have hpos_m := minEpsEntropyCover_pos hex_n
        by_contra hne1
        have h2m : 2 ≤ minEpsEntropyCover μ (stdBorelMetric X) ((1 / 2 : ℝ) ^ (n + 1)) := by omega
        have h1le : 1 ≤ epsEntropy μ (stdBorelMetric X) ((1 / 2 : ℝ) ^ (n + 1)) := by
          rw [epsEntropy_def]
          have hlog1 : (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
          have hcast :
              (2 : ℝ) ≤ (minEpsEntropyCover μ (stdBorelMetric X) ((1 / 2 : ℝ) ^ (n + 1)) : ℝ) := by
            exact_mod_cast h2m
          have hlog :=
            Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) hcast
          linarith
        linarith
      have hcov_min := isEpsEntropyCover_minEpsEntropyCover hex_n
      rwa [hmin1] at hcov_min
    have hcov_spec : ∀ n : ℕ, ∃ (X₀ P₀ : Set X),
        MeasurableSet X₀ ∧ MeasurableSet P₀ ∧ X₀ ∪ P₀ = Set.univ ∧
        μ X₀ < ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) ∧
        semimetricDiam (stdBorelMetric X) P₀ < ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := fun n ↦ by
      obtain ⟨_, X₀, P, hX₀, hP, huniv, hμX₀, hdiam⟩ := isEpsEntropyCover_iff.mp (hcov_n n)
      refine ⟨X₀, P 0, hX₀, hP 0, ?_, hμX₀, hdiam 0⟩
      have hU0 : (⋃ j : Fin 1, P j) = P 0 := by ext x; simp
      rwa [← hU0]
    choose X₀ P₀ hX₀_m hP₀_m huniv hμX₀ hdiam using hcov_spec
    let S : Set X := ⋃ N : ℕ, ⋂ n ≥ N, P₀ n
    have hS_meas : MeasurableSet S :=
      MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
        MeasurableSet.iInter fun _ ↦ hP₀_m n
    have hS_compl : μ Sᶜ = 0 := by
      have hcomp : Sᶜ = ⋂ N : ℕ, ⋃ n ≥ N, (P₀ n)ᶜ := by ext x; simp [S]
      rw [hcomp]
      refine le_antisymm ?_ zero_le
      have hle_N : ∀ N : ℕ, μ (⋂ M : ℕ, ⋃ n ≥ M, (P₀ n)ᶜ) ≤
          ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (N + k + 1)) := fun N ↦ by
        refine (measure_mono (Set.iInter_subset _ N)).trans ?_
        have hsub : (⋃ n ≥ N, (P₀ n)ᶜ) ⊆ ⋃ k : ℕ, X₀ (N + k) := by
          intro x hx
          rcases Set.mem_iUnion₂.mp hx with ⟨n, hn, hxn⟩
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
          exact Set.mem_iUnion.mpr ⟨k, ((huniv (N + k) ▸ Set.mem_univ x).resolve_right hxn)⟩
        refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
        exact tsum_le_tsum fun k ↦ (hμX₀ (N + k)).le
      have hsum_tendsto : Tendsto
          (fun N : ℕ ↦ ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (N + k + 1))) atTop (𝓝 0) := by
        have hsum_eq : ∀ N : ℕ, (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (N + k + 1))) =
            ENNReal.ofReal ((1 / 2 : ℝ) ^ N) := fun N ↦ by
          have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (N + k + 1)) ((1 / 2 : ℝ) ^ N) := by
            have h0 : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) 2 := by
              simpa [one_div] using hasSum_geometric_two
            have h1 := h0.mul_left ((1 / 2 : ℝ) ^ (N + 1))
            convert h1 using 1
            · ext k; ring
            · ring
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeom.summable, hgeom.tsum_eq]
        simp_rw [hsum_eq]
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by norm_num))
      exact ge_of_tendsto' hsum_tendsto hle_N
    have hS_subsingleton : S.Subsingleton := by
      intro x hx y hy
      rcases Set.mem_iUnion.mp hx with ⟨N₁, hx₁⟩
      rcases Set.mem_iUnion.mp hy with ⟨N₂, hy₂⟩
      have hle : ∀ n ≥ max N₁ N₂, stdBorelMetric X x y < (1 / 2 : ℝ) ^ (n + 1) := fun n hn ↦
        lt_of_semimetricDiam_lt_ofReal (hdiam n)
          (Set.mem_iInter₂.mp hx₁ n ((le_max_left N₁ N₂).trans hn))
          (Set.mem_iInter₂.mp hy₂ n ((le_max_right N₁ N₂).trans hn))
      have hzero : stdBorelMetric X x y = 0 := by
        refine le_antisymm ?_ (stdBorelMetric_nonneg X x y)
        by_contra hgt
        push Not at hgt
        obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)).eventually
          (gt_mem_nhds hgt) |>.exists
        have hlt_n : ((1 / 2 : ℝ) ^ (n + 1)) < stdBorelMetric X x y := hn
        have hle_pow : (1 / 2 : ℝ) ^ (max N₁ N₂ + n + 1) ≤ (1 / 2 : ℝ) ^ (n + 1) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        have hlt_pow := hle (max N₁ N₂ + n) le_self_add
        linarith
      exact stdBorelMetric_eq_zero_iff.mp hzero
    rcases hS_subsingleton.eq_empty_or_singleton with hS_empty | ⟨x₀, hS_eq⟩
    · have h0 : μ Set.univ = 0 := by
        have hsub : Set.univ ⊆ Sᶜ := by simp [hS_empty]
        exact measure_mono_null hsub hS_compl
      simp at h0
    · have h1 : μ {x₀} = 1 := by
        have hcomp : μ {x₀}ᶜ = 0 := hS_eq ▸ hS_compl
        have hadd := measure_compl (measurableSet_singleton x₀) (measure_ne_top μ _)
        rw [hcomp, measure_univ] at hadd
        exact ((tsub_eq_zero_iff_le.mp hadd.symm).antisymm prob_le_one).symm
      exact absurd h1 (hnot_dirac x₀).ne
  obtain ⟨ε₀, hε₀_pos, hε₀_le⟩ := hpos_cover
  let δ : ℝ := (min (ε₀ / 3) (1 / 2)) ^ 2
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    have : min (ε₀ / 3) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hnn : 0 ≤ min (ε₀ / 3) (1 / 2) := by positivity
    nlinarith
  have h2sqrt : 2 * Real.sqrt δ ≤ ε₀ := by
    rw [Real.sqrt_sq (by positivity)]
    linarith [min_le_left (ε₀ / 3) (1 / 2)]
  refine ⟨δ, hδ0, seqDominates_iff.mpr ⟨1, zero_lt_one, Eventually.of_forall fun n ↦ ?_⟩⟩
  rw [one_mul]
  rw [scalingEntropyFun_apply]
  let e : Fin (F n).card ≃ {g // g ∈ F n} := (F n).equivFin.symm
  let ρs : Fin (F n).card → X → X → ℝ :=
    fun i x y ↦ stdBorelMetric X ((e i).1 • x) ((e i).1 • y)
  have hadm_i : ∀ i, IsAdmissibleSemimetric μ (ρs i) :=
    fun i ↦ (isAdmissibleSemimetric_stdBorelMetric μ).comp_smul (e i).1
  have hle_i : ∀ i, ∀ᵐ p ∂(μ.prod μ), ρs i p.1 p.2 ≤ 1 :=
    fun i ↦ Eventually.of_forall fun _ ↦ stdBorelMetric_le_one X _ _
  have havg_eq : groupAvgSemimetric (F n) (stdBorelMetric X) =
      fun x y ↦ ((F n).card : ℝ)⁻¹ * ∑ i : Fin (F n).card, ρs i x y := by
    ext x y
    simp only [groupAvgSemimetric_def]
    congr 1
    rw [← Finset.sum_coe_sort (F n) (fun g ↦ stdBorelMetric X (g • x) (g • y))]
    exact (e.sum_comp (fun g : {g // g ∈ F n} ↦ stdBorelMetric X (g.1 • x) (g.1 • y))).symm
  rw [havg_eq]
  obtain ⟨m, hm⟩ := exists_epsEntropy_two_mul_sqrt_le_avg μ (hF n).card_pos ρs hadm_i hle_i
    ⟨hδ0, hδ1⟩
  have hm_eq : epsEntropy μ (ρs m) (2 * Real.sqrt δ) =
      epsEntropy μ (stdBorelMetric X) (2 * Real.sqrt δ) :=
    epsEntropy_comp_smul_eq μ (stdBorelMetric X) (e m).1 (2 * Real.sqrt δ)
  have hanti := epsEntropy_anti (isAdmissibleSemimetric_stdBorelMetric μ)
    (by positivity : 0 < 2 * Real.sqrt δ) h2sqrt
  exact (hε₀_le.trans hanti).trans (hm_eq ▸ hm)

/-- Lower bound in Equation (5) for essentially free actions of infinite groups. -/
theorem one_le_scalingEntropy_of_isEssentiallyFree {G X : Type*} [Group G] [Infinite G]
    [MeasurableSpace X] [StandardBorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [MulAction G X] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
    [MulAction.IsEssentiallyFree G X μ] (F : ℕ → Finset G) (hF : ∀ n, (F n).Nonempty) :
    scalingClassOf (fun _ _ ↦ (1 : ℝ)) ≤ scalingEntropy G μ F := by
  refine one_le_scalingEntropy μ F hF fun x ↦ ?_
  by_contra hge
  have hx1 : μ {x} = 1 := le_antisymm prob_le_one (not_lt.mp hge)
  have hnot_free : μ {y : X | MulAction.stabilizer G y = ⊥}ᶜ = 1 := by
    obtain ⟨g, hg1⟩ := exists_ne (1 : G)
    have hsmul : g • x = x := by
      by_contra hne
      have hdisj : Disjoint ({x} : Set X) ({g • x} : Set X) :=
        Set.disjoint_singleton.mpr (Ne.symm hne)
      have hgx : μ ({g • x} : Set X) = 1 := by
        have himg : ({g • x} : Set X) = (g⁻¹ • ·) ⁻¹' ({x} : Set X) := by
          ext y
          simp only [Set.mem_singleton_iff, Set.mem_preimage]
          exact ⟨fun h ↦ by simp [h], fun h ↦ by simp [← h]⟩
        rw [himg, measure_preimage_smul]
        exact hx1
      have hsum : μ ({x} ∪ {g • x} : Set X) = 2 := by
        rw [measure_union hdisj (measurableSet_singleton _), hx1, hgx]; norm_num
      have hle1 : μ ({x} ∪ {g • x} : Set X) ≤ 1 := prob_le_one
      rw [hsum] at hle1
      exact absurd hle1 (by norm_num)
    have hsub : ({x} : Set X) ⊆ {y : X | MulAction.stabilizer G y = ⊥}ᶜ := by
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      intro hbot
      have hmem : g ∈ MulAction.stabilizer G y := hsmul
      rw [hbot, Subgroup.mem_bot] at hmem
      exact hg1 hmem
    exact le_antisymm prob_le_one (hx1 ▸ measure_mono hsub)
  have h0 : μ {y : X | MulAction.stabilizer G y = ⊥}ᶜ = 0 :=
    MulAction.IsEssentiallyFree.measure_compl_stabilizer_eq_zero
  simp [h0] at hnot_free

/-- **Scaling entropy growth gap** (Definition 6): a group `G` has a
scaling entropy growth gap with respect to a Følner sequence `F : ℕ → Finset G` if there exists an
unbounded sequence `φ : ℕ → ℝ` such that for every essentially free p.m.p. action of `G` on a
standard Borel probability space `(X, μ)`, `scalingClassOf (fun n _ ↦ φ n) ≤ scalingEntropy G μ F`.
-/
def HasScalingEntropyGap (G : Type*) [Group G] (F : ℕ → Finset G) : Prop :=
  Group.IsFoelnerSeq F ∧
    ∃ φ : ℕ → ℝ, ¬ BddAbove (Set.range φ) ∧
      ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
        (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
        [SMulInvariantMeasure G X μ] [MulAction.IsEssentiallyFree G X μ],
        scalingClassOf (fun n _ ↦ φ n) ≤ scalingEntropy G μ F

theorem hasScalingEntropyGap_def (G : Type*) [Group G] (F : ℕ → Finset G) :
    HasScalingEntropyGap G F =
      (Group.IsFoelnerSeq F ∧
        ∃ φ : ℕ → ℝ, ¬ BddAbove (Set.range φ) ∧
          ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
            (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
            [SMulInvariantMeasure G X μ] [MulAction.IsEssentiallyFree G X μ],
            scalingClassOf (fun n _ ↦ φ n) ≤ scalingEntropy G μ F) := by rfl

/-- Universe-polymorphic elimination for `HasScalingEntropyGap`: if `G` has a scaling entropy
growth gap with witness `φ` along `F`, then the lower bound holds for actions on `Type u` in any
universe `u` (via `embeddingReal X`). -/
theorem HasScalingEntropyGap.lower_bound {G : Type*} [Group G] {F : ℕ → Finset G}
    (hgap : HasScalingEntropyGap G F) :
    ∃ φ : ℕ → ℝ, ¬ BddAbove (Set.range φ) ∧
      ∀ {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
        (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
        [SMulInvariantMeasure G X μ] [MulAction.IsEssentiallyFree G X μ],
        scalingClassOf (fun n _ ↦ φ n) ≤ scalingEntropy G μ F := by
  obtain ⟨hF, φ, hφ, hbound⟩ := hgap
  refine ⟨φ, hφ, fun {X} _ _ μ _ _ _ _ _ ↦ ?_⟩
  let emb := measurableEmbedding_embeddingReal X
  let Y : Set ℝ := Set.range (embeddingReal X)
  have hY_meas : MeasurableSet Y := emb.measurableSet_range
  have : StandardBorelSpace Y := hY_meas.standardBorel
  let e₀ : X ≃ Y := Equiv.ofInjective (embeddingReal X) emb.injective
  let e : X ≃ᵐ Y :=
    { toEquiv := e₀
      measurable_toFun := emb.measurable.subtype_mk
      measurable_invFun := fun s hs ↦ by
        have himg : (e₀.symm ⁻¹' s) = Subtype.val ⁻¹' (embeddingReal X '' s) := by
          ext ⟨y, x, rfl⟩
          simp only [Set.mem_preimage, Set.mem_image]
          constructor
          · intro hx
            refine ⟨e₀.symm ⟨embeddingReal X x, Set.mem_range_self x⟩, hx, ?_⟩
            have h1 : e₀ (e₀.symm ⟨embeddingReal X x, Set.mem_range_self x⟩) =
                ⟨embeddingReal X x, Set.mem_range_self x⟩ := e₀.apply_symm_apply _
            exact congrArg Subtype.val h1
          · rintro ⟨x', hx', hxx'⟩
            have heq : (⟨embeddingReal X x, Set.mem_range_self x⟩ : Y) = e₀ x' :=
              Subtype.ext hxx'.symm
            rw [heq, e₀.symm_apply_apply]
            exact hx'
        rw [himg]
        exact measurable_subtype_coe (emb.measurableSet_image.mpr hs) }
  let _instMul : MulAction G Y :=
    { smul := fun g y ↦ e (g • e.symm y)
      one_smul := fun y ↦ by
        change e ((1 : G) • e.symm y) = y
        simp
      mul_smul := fun g h y ↦ by
        change e ((g * h) • e.symm y) = e (g • e.symm (e (h • e.symm y)))
        simp [mul_smul] }
  have : MeasurableConstSMul G Y :=
    { measurable_const_smul := fun g ↦
        e.measurable.comp ((measurable_const_smul g).comp e.symm.measurable) }
  let ν : Measure Y := μ.map e
  have hmp : MeasurePreserving e μ ν := ⟨e.measurable, rfl⟩
  have : IsProbabilityMeasure ν := inferInstance
  have : SMulInvariantMeasure G Y ν :=
    { measure_preimage_smul := fun g s hs ↦ by
        rw [Measure.map_apply e.measurable ((measurable_const_smul g) hs),
          Measure.map_apply e.measurable hs]
        have hpre : e ⁻¹' ((g • ·) ⁻¹' s) = (g • ·) ⁻¹' (e ⁻¹' s) := by
          ext x
          change e (g • e.symm (e x)) ∈ s ↔ g • x ∈ e ⁻¹' s
          rw [e.symm_apply_apply]
          rfl
        rw [hpre, measure_preimage_smul] }
  have : MulAction.IsEssentiallyFree G Y ν := by
    have : Countable G := hF.countable
    have : MeasurableEq Y := inferInstance
    rw [MulAction.isEssentiallyFree_iff]
    have hpre : e ⁻¹' {y : Y | MulAction.stabilizer G y = ⊥}ᶜ =
        {x : X | MulAction.stabilizer G x = ⊥}ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
        Subgroup.eq_bot_iff_forall, MulAction.mem_stabilizer_iff]
      congr! 3 with g
      have hst : (g • e x = e x) ↔ (g • x = x) := by
        change (e (g • e.symm (e x)) = e x) ↔ (g • x = x)
        rw [e.symm_apply_apply, e.injective.eq_iff]
      exact ⟨fun h hg ↦ h (hst.mpr hg), fun h hg ↦ h (hst.mp hg)⟩
    have hcompl_eq : ({y : Y | MulAction.stabilizer G y = ⊥}ᶜ : Set Y) =
        ⋃ g ∈ {g : G | g ≠ 1}, MulAction.fixedBy Y g := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Subgroup.eq_bot_iff_forall,
        MulAction.mem_stabilizer_iff, Set.mem_iUnion, MulAction.mem_fixedBy, exists_prop]
      push Not
      exact exists_congr fun g ↦ and_comm
    have hmeas_compl : MeasurableSet ({y : Y | MulAction.stabilizer G y = ⊥}ᶜ : Set Y) := by
      rw [hcompl_eq]
      refine MeasurableSet.biUnion (Set.to_countable _) fun g _ ↦ ?_
      exact measurableSet_eq_fun (measurable_const_smul g) measurable_id
    rw [Measure.map_apply e.measurable hmeas_compl, hpre]
    exact MulAction.IsEssentiallyFree.measure_compl_stabilizer_eq_zero
  have heq : ∀ (g : G) (x : X), e (g • x) = g • e x := fun g x ↦ by
    change e (g • x) = e (g • e.symm (e x)); simp
  rw [scalingEntropy_eq_of_measurableEquiv e hmp heq hF]
  exact hbound Y ν

/-- **Følner-sequence independence of scaling entropy growth gap** (lines 250–253): if `G` has a
scaling entropy growth gap along a Følner sequence `F`, then it has a scaling entropy growth gap
along every Følner sequence `W`, with a monotone divergent lower-bound function `ψ : ℕ → ℝ`. -/
theorem hasScalingEntropyGap_of_isFoelnerSeq_tendsto {G : Type*} [Group G] {F W : ℕ → Finset G}
    (hgap : HasScalingEntropyGap G F) (hW : Group.IsFoelnerSeq W) :
    ∃ ψ : ℕ → ℝ, Monotone ψ ∧ Tendsto ψ atTop atTop ∧
      ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
        (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
        [SMulInvariantMeasure G X μ] [MulAction.IsEssentiallyFree G X μ],
        scalingClassOf (fun n _ ↦ ψ n) ≤ scalingEntropy G μ W := by
  classical
  have : Countable G := hW.countable
  obtain ⟨hF, φ, hφ_unb, hlower⟩ := hgap
  have hex_m : ∀ j : ℕ, ∃ m : ℕ, j ≤ m ∧ (j : ℝ) + 1 ≤ φ m := fun j ↦ by
    by_contra hnone
    push Not at hnone
    have hfin : (φ '' {n : ℕ | n < j}).Finite := (Set.finite_lt_nat j).image φ
    obtain ⟨B₀, hB₀⟩ := hfin.bddAbove
    refine hφ_unb ⟨max B₀ ((j : ℝ) + 1), ?_⟩
    rintro _ ⟨m, rfl⟩
    rcases lt_or_ge m j with hlt | hge
    · exact (hB₀ ⟨m, hlt, rfl⟩).trans (le_max_left _ _)
    · exact (hnone m hge).le.trans (le_max_right _ _)
  choose m hm_ge_idx hm_ge using hex_m
  have hex_K : ∀ j : ℕ, ∃ K : ℕ, ∀ r ≥ K, ∀ h ∈ F (m j),
      (((h • (W r : Set G)) ∆ (W r : Set G)).ncard : ℝ) / (W r).card <
        (1 / 2 : ℝ) ^ (j + 1) := fun j ↦ by
    have hev : ∀ᶠ r in atTop, ∀ h ∈ F (m j),
        (((h • (W r : Set G)) ∆ (W r : Set G)).ncard : ℝ) / (W r).card <
          (1 / 2 : ℝ) ^ (j + 1) :=
      (eventually_all_finset (F (m j))).mpr fun h _ ↦
        (hW.2 h).eventually (gt_mem_nhds (by positivity))
    exact eventually_atTop.mp hev
  choose K0 hK0 using hex_K
  let K : ℕ → ℕ := Nat.rec (K0 0) (fun j prev ↦ max (prev + 1) (K0 (j + 1)))
  have hK_mono : StrictMono K := strictMono_nat_of_lt_succ fun j ↦ by
    change K j < max (K j + 1) (K0 (j + 1))
    exact lt_max_of_lt_left (Nat.lt_succ_self _)
  have hK_ge : ∀ j : ℕ, K0 j ≤ K j := fun j ↦ by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  have hK_ge_id : ∀ j : ℕ, j ≤ K j := fun j ↦ by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have : K j < K (j + 1) := hK_mono (Nat.lt_succ_self j)
      omega
  let cand : ℕ → Finset ℕ := fun r ↦
    (Finset.range (r + 1)).filter (fun j ↦ @decide (K j ≤ r) (Nat.decLe (K j) r))
  let j_of : ℕ → ℕ := fun r ↦ Finset.sup (cand r) id
  have hj_mono : Monotone j_of := by
    intro a b hab
    refine Finset.sup_mono fun j hj ↦ ?_
    simp only [cand, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq] at hj ⊢
    exact ⟨lt_of_lt_of_le hj.1 (Nat.add_le_add_right hab 1), hj.2.trans hab⟩
  have hj_tendsto : Tendsto j_of atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro J
    refine ⟨K J, fun r hr ↦ ?_⟩
    have hJK : J ≤ K J := hK_ge_id J
    have hmem : J ∈ cand r := by
      simp only [cand, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
      exact ⟨by omega, hr⟩
    exact Finset.le_sup (f := id) hmem
  have hj_le_K : ∀ r, K 0 ≤ r → K (j_of r) ≤ r := fun r hr ↦ by
    have h0 : 0 ∈ cand r := by
      simp only [cand, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
      exact ⟨Nat.succ_pos r, hr⟩
    obtain ⟨j₀, hj₀, hsup⟩ := Finset.exists_mem_eq_sup (cand r) ⟨0, h0⟩ id
    dsimp only [j_of]
    rw [hsup]
    simp only [cand, Finset.mem_filter, decide_eq_true_eq] at hj₀
    exact hj₀.2
  let ψ : ℕ → ℝ := fun r ↦ (j_of r : ℝ) + 1
  have hψ_mono : Monotone ψ := fun a b hab ↦ by
    dsimp only [ψ]; linarith [Nat.cast_le (α := ℝ).mpr (hj_mono hab)]
  have hψ_tendsto : Tendsto ψ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨J, hJ⟩ := exists_nat_gt B
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hj_tendsto.eventually (eventually_ge_atTop J))
    refine ⟨R, fun r hr ↦ ?_⟩
    have : (J : ℝ) ≤ j_of r := Nat.cast_le.mpr (hR r hr)
    dsimp only [ψ]
    linarith
  refine ⟨ψ, hψ_mono, hψ_tendsto, fun X _ _ μ _ _ _ _ _ ↦ ?_⟩
  rw [scalingEntropy_def, scalingClassOf_le_scalingClassOf_iff, scalingDominates_iff]
  intro ε hε
  let d : X → X → ℝ := stdBorelMetric X
  have hd_adm := isAdmissibleSemimetric_stdBorelMetric μ
  have hdom_F := hlower X μ
  rw [scalingEntropy_def, scalingClassOf_le_scalingClassOf_iff, scalingDominates_iff] at hdom_F
  obtain ⟨δ', hδ', C, hC, hev_F⟩ := by simpa only [seqDominates_iff] using hdom_F 1 zero_lt_one
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_F
  let δ₀ : ℝ := min (min (ε / 4) (δ' / 4)) (1 / 2)
  let δ : ℝ := δ₀ ^ 2
  have hδ0 : 0 < δ₀ := by positivity
  have hδ : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    have : δ₀ ≤ 1 / 2 := min_le_right _ _
    nlinarith
  have h2sqrt_le_δ' : 2 * Real.sqrt δ ≤ δ' := by
    rw [Real.sqrt_sq hδ0.le]
    have h1 : δ₀ ≤ δ' / 4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨N₂, hN₂⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)).eventually
    (gt_mem_nhds (by positivity : 0 < δ / 2)) |>.exists
  let J₀ : ℕ := max N₁ N₂
  refine ⟨δ / 4, by positivity, seqDominates_iff.mpr ⟨C, hC, ?_⟩⟩
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hj_tendsto.eventually (eventually_ge_atTop J₀))
  refine eventually_atTop.mpr ⟨max (K 0) R₀, fun r hr ↦ ?_⟩
  have hrK0 : K 0 ≤ r := (le_max_left _ _).trans hr
  have hj_ge : J₀ ≤ j_of r := hR₀ r ((le_max_right _ _).trans hr)
  let j := j_of r
  let n := m j
  have hn_ge : N₁ ≤ n := (le_max_left N₁ N₂).trans (hj_ge.trans (hm_ge_idx j))
  have hφ_le : φ n ≤ C * scalingEntropyFun μ F d n δ' := hN₁ n hn_ge
  have hj_le_φ : ψ r ≤ φ n := hm_ge j
  have hN₂_le : N₂ ≤ j := (le_max_right N₁ N₂).trans hj_ge
  have hpow_le : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ (N₂ + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hN₂_le 1)
  have hfol_h : ∀ h ∈ F n,
      (((h • (W r : Set G)) ∆ (W r : Set G)).ncard : ℝ) / (W r).card < δ / 2 := fun h hh ↦ by
    have hKr : K0 j ≤ r := (hK_ge j).trans (hj_le_K r hrK0)
    exact (hK0 j r hKr h hh).trans (hpow_le.trans_lt hN₂)
  let avg_F : X → X → ℝ := groupAvgSemimetric (F n) d
  have havg_F_adm : IsAdmissibleSemimetric μ avg_F := hd_adm.groupAvgSemimetric (F n)
  have havg_F_le : ∀ x y, avg_F x y ≤ 1 := groupAvgSemimetric_le_one (F n) (stdBorelMetric_le_one X)
  let eW : Fin (W r).card ≃ {g // g ∈ W r} := (W r).equivFin.symm
  let ρW : Fin (W r).card → X → X → ℝ := fun i x y ↦ avg_F ((eW i).1 • x) ((eW i).1 • y)
  have hadm_W : ∀ i, IsAdmissibleSemimetric μ (ρW i) := fun i ↦ havg_F_adm.comp_smul (eW i).1
  have hle_W : ∀ i, ∀ᵐ p ∂(μ.prod μ), ρW i p.1 p.2 ≤ 1 :=
    fun i ↦ Eventually.of_forall fun p ↦ havg_F_le _ _
  have havg_WF : groupAvgSemimetric (W r) avg_F =
      fun x y ↦ ((W r).card : ℝ)⁻¹ * ∑ i : Fin (W r).card, ρW i x y := by
    ext x y
    simp only [groupAvgSemimetric_def]
    congr 1
    rw [← Finset.sum_coe_sort (W r) (fun g ↦ avg_F (g • x) (g • y))]
    exact (eW.sum_comp (fun g : {g // g ∈ W r} ↦ avg_F (g.1 • x) (g.1 • y))).symm
  obtain ⟨i₀, hi₀⟩ :=
    exists_epsEntropy_two_mul_sqrt_le_avg μ (hW.1 r).card_pos ρW hadm_W hle_W ⟨hδ, hδ1⟩
  have hi₀_eq : epsEntropy μ (ρW i₀) (2 * Real.sqrt δ) =
      epsEntropy μ avg_F (2 * Real.sqrt δ) :=
    epsEntropy_comp_smul_eq μ avg_F (eW i₀).1 (2 * Real.sqrt δ)
  have hle_WF : scalingEntropyFun μ F d n δ' ≤
      epsEntropy μ (groupAvgSemimetric (W r) avg_F) δ := by
    have hanti := scalingEntropyFun_anti_eps F hd_adm n (by positivity : 0 < 2 * Real.sqrt δ)
      h2sqrt_le_δ'
    refine hanti.trans ?_
    rw [scalingEntropyFun_apply, ← hi₀_eq, havg_WF]
    exact hi₀
  have hbound_WF : ∀ x ∈ (Set.univ : Set X), ∀ y ∈ (Set.univ : Set X),
      groupAvgSemimetric (W r) avg_F x y ≤ 1 * groupAvgSemimetric (W r) d x y + δ / 2 := by
    intro x _ y _
    have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF.1 n).card_pos
    have hswap : groupAvgSemimetric (W r) avg_F x y =
        ((F n).card : ℝ)⁻¹ * ∑ h ∈ F n, ((W r).card : ℝ)⁻¹ *
          ∑ g ∈ W r, d ((h * g) • x) ((h * g) • y) := by
      have hs1 : ∑ g ∈ W r, ((F n).card : ℝ)⁻¹ * ∑ h ∈ F n, d (h • (g • x)) (h • (g • y)) =
          ((F n).card : ℝ)⁻¹ * ∑ g ∈ W r, ∑ h ∈ F n, d (h • (g • x)) (h • (g • y)) :=
        (Finset.mul_sum _ _ _).symm
      have hs2 : ∑ g ∈ W r, ∑ h ∈ F n, d (h • (g • x)) (h • (g • y)) =
          ∑ h ∈ F n, ∑ g ∈ W r, d ((h * g) • x) ((h * g) • y) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
        simp [mul_smul]
      calc groupAvgSemimetric (W r) avg_F x y
        _ = ((W r).card : ℝ)⁻¹ *
            ∑ g ∈ W r, ((F n).card : ℝ)⁻¹ * ∑ h ∈ F n, d (h • (g • x)) (h • (g • y)) := by
          simp only [groupAvgSemimetric_apply, avg_F]
        _ = ((F n).card : ℝ)⁻¹ * (((W r).card : ℝ)⁻¹ *
            ∑ g ∈ W r, ∑ h ∈ F n, d (h • (g • x)) (h • (g • y))) := by
          rw [hs1, mul_left_comm]
        _ = ((F n).card : ℝ)⁻¹ * ∑ h ∈ F n, ((W r).card : ℝ)⁻¹ *
            ∑ g ∈ W r, d ((h * g) • x) ((h * g) • y) := by
          rw [hs2, Finset.mul_sum]
    rw [hswap]
    have hle_h : ∀ h ∈ F n, ((W r).card : ℝ)⁻¹ * ∑ g ∈ W r, d ((h * g) • x) ((h * g) • y) ≤
        groupAvgSemimetric (W r) d x y + δ / 2 := fun h hh ↦ by
      have hmin_eq : ∀ u v : X, min (d u v) 1 = d u v :=
        fun u v ↦ min_eq_left (stdBorelMetric_le_one X u v)
      have havg_tr := avg_translate_min_one_le_groupAvgSemimetric (W r) (hW.1 r) d
        (stdBorelMetric_nonneg X) h x y
      simp_rw [hmin_eq] at havg_tr
      exact havg_tr.trans (add_le_add le_rfl (hfol_h h hh).le)
    calc ((F n).card : ℝ)⁻¹ * ∑ h ∈ F n, ((W r).card : ℝ)⁻¹ *
          ∑ g ∈ W r, d ((h * g) • x) ((h * g) • y)
      _ ≤ ((F n).card : ℝ)⁻¹ * ∑ _h ∈ F n, (groupAvgSemimetric (W r) d x y + δ / 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hle_h) (inv_nonneg.mpr hFn_pos.le)
      _ = 1 * groupAvgSemimetric (W r) d x y + δ / 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hFn_pos.ne', one_mul]
  have hpert := epsEntropy_le_of_perturbation (ε' := δ)
    (havg_F_adm.groupAvgSemimetric (W r)) (hd_adm.groupAvgSemimetric (W r))
    MeasurableSet.univ (le_refl 0) zero_lt_one (by positivity)
    (by positivity : 0 < δ / 4) (by simp) hbound_WF (by linarith) (by linarith)
  have hchain : scalingEntropyFun μ F d n δ' ≤ scalingEntropyFun μ W d r (δ / 4) := by
    rw [scalingEntropyFun_apply] at hle_WF
    rw [scalingEntropyFun_apply, scalingEntropyFun_apply]
    exact hle_WF.trans hpert
  exact hj_le_φ.trans (hφ_le.trans (mul_le_mul_of_nonneg_left hchain hC.le))

/-- **Følner-sequence independence of scaling entropy growth gap** (lines 250–253): if `G` has a
scaling entropy growth gap along a Følner sequence `F`, then it has a scaling entropy growth gap
along every Følner sequence `W`. -/
theorem hasScalingEntropyGap_of_isFoelnerSeq {G : Type*} [Group G] {F W : ℕ → Finset G}
    (hgap : HasScalingEntropyGap G F) (hW : Group.IsFoelnerSeq W) :
    HasScalingEntropyGap G W := by
  obtain ⟨ψ, _, hψ_tendsto, hbound⟩ := hasScalingEntropyGap_of_isFoelnerSeq_tendsto hgap hW
  have hψ_unb : ¬ BddAbove (Set.range ψ) := by
    rintro ⟨B, hB⟩
    obtain ⟨r, hr⟩ := (hψ_tendsto.eventually (eventually_gt_atTop B)).exists
    exact hr.not_ge (hB ⟨r, rfl⟩)
  exact ⟨hW, ψ, hψ_unb, hbound⟩

/-- Characterization of `HasScalingEntropyGap G F` by existence of a monotone divergent lower
bound `ψ : ℕ → ℝ` (`Tendsto ψ atTop atTop`). -/
theorem hasScalingEntropyGap_iff_tendsto_atTop {G : Type*} [Group G] {F : ℕ → Finset G} :
    HasScalingEntropyGap G F ↔
      Group.IsFoelnerSeq F ∧
        ∃ ψ : ℕ → ℝ, Monotone ψ ∧ Tendsto ψ atTop atTop ∧
          ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
            (μ : Measure X) [IsProbabilityMeasure μ] [MulAction G X] [MeasurableConstSMul G X]
            [SMulInvariantMeasure G X μ] [MulAction.IsEssentiallyFree G X μ],
            scalingClassOf (fun n _ ↦ ψ n) ≤ scalingEntropy G μ F := by
  refine ⟨fun hgap ↦ ⟨hgap.1, hasScalingEntropyGap_of_isFoelnerSeq_tendsto hgap hgap.1⟩,
    fun ⟨hF, ψ, _, hψ_tendsto, hbound⟩ ↦ ?_⟩
  have hψ_unb : ¬ BddAbove (Set.range ψ) := by
    rintro ⟨B, hB⟩
    obtain ⟨r, hr⟩ := (hψ_tendsto.eventually (eventually_gt_atTop B)).exists
    exact hr.not_ge (hB ⟨r, rfl⟩)
  exact ⟨hF, ψ, hψ_unb, hbound⟩

/-- Two Følner sequences in `G` have a scaling entropy growth gap simultaneously. -/
theorem hasScalingEntropyGap_iff_of_isFoelnerSeq {G : Type*} [Group G] {F W : ℕ → Finset G}
    (hF : Group.IsFoelnerSeq F) (hW : Group.IsFoelnerSeq W) :
    HasScalingEntropyGap G F ↔ HasScalingEntropyGap G W :=
  ⟨fun h ↦ hasScalingEntropyGap_of_isFoelnerSeq h hW,
    fun h ↦ hasScalingEntropyGap_of_isFoelnerSeq h hF⟩

/-- A group `G` has a **scaling entropy growth gap** (Definition 6) if it admits a Følner
sequence `F` with `HasScalingEntropyGap G F` (equivalently, for every Følner sequence `F`). -/
def HasScalingEntropyGapGroup (G : Type*) [Group G] : Prop :=
  ∃ F : ℕ → Finset G, HasScalingEntropyGap G F

theorem hasScalingEntropyGapGroup_def (G : Type*) [Group G] :
    HasScalingEntropyGapGroup G = (∃ F : ℕ → Finset G, HasScalingEntropyGap G F) := by rfl

@[simp, grind =]
theorem hasScalingEntropyGapGroup_iff {G : Type*} [Group G] :
    HasScalingEntropyGapGroup G ↔ ∃ F : ℕ → Finset G, HasScalingEntropyGap G F := by rfl

/-- Characterization of `HasScalingEntropyGapGroup G` in terms of any fixed Følner sequence `F`. -/
theorem hasScalingEntropyGapGroup_iff_of_isFoelnerSeq {G : Type*} [Group G]
    {F : ℕ → Finset G} (hF : Group.IsFoelnerSeq F) :
    HasScalingEntropyGapGroup G ↔ HasScalingEntropyGap G F :=
  ⟨fun ⟨_, hW⟩ ↦ hasScalingEntropyGap_of_isFoelnerSeq hW hF, fun h ↦ ⟨F, h⟩⟩

/-- Characterization of `HasScalingEntropyGapGroup G` as holding for all Følner sequences
provided `G` is countable and amenable (`TauCeti.HasFoelnerSets G`). -/
theorem hasScalingEntropyGapGroup_iff_forall_isFoelnerSeq {G : Type*} [Group G] [Countable G]
    (hG : TauCeti.HasFoelnerSets G) :
    HasScalingEntropyGapGroup G ↔
      ∀ F : ℕ → Finset G, Group.IsFoelnerSeq F → HasScalingEntropyGap G F := by
  obtain ⟨F₀, hF₀⟩ := Group.exists_isFoelnerSeq_iff.mpr ⟨‹Countable G›, hG⟩
  exact ⟨fun ⟨_, hW⟩ F hF ↦ hasScalingEntropyGap_of_isFoelnerSeq hW hF,
    fun h ↦ ⟨F₀, h F₀ hF₀⟩⟩

end ScalingEntropyDefAndBounds

end Papers.arxiv_2311_17580
