module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04378.SmallExamplesCore

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Papers.arxiv_2305_04378.SetBernoulliTools

/-!
# Small Zero-Set Example $\ydiagram{2, 2, 3}$

This module proves `\label{prop-223}` for the zero-set `example223ZeroSet` (minimal counts
$(0, 3)$, $(2, 1)$, $(3, 0)$) under standard Lean axioms:

- **Lower bound (`stochGe_crossOriginHitTime_example223ZeroSet`)**: immediate by monotonicity from
  `bootstrapZeroSet_three_subset_example223ZeroSet` and `\label{thm-bp}` (`r = 3`,
  $\gamma_c = 5 / 3$).
- **Upper bound (`stochLe_crossOriginHitTime_example223ZeroSet`)**: faithful 4-quadrant
  $B_1, B_2, B_3, B_4$ construction inside $B_{2n}$ following `\label{fig-331}`:
  1. In $B_1$ (top left), a row with 3 contiguous black sites adjacent to a row with 2 contiguous
     black sites occupies two neighboring horizontal lines across $B_{2n}$ by time $4n$.
  2. In $B_2$ (top right), $V_1 \gep 2 / 3$ separated vertical lines with a black site directly
     below the pair become fully occupied across $B_{2n}$ by time $6n$.
  3. In $B_3$ (bottom right), $H_2 \gep 1 / 3$ separated neighboring horizontal pairs $(L_1, L_2)$
     with two non-collinear black sites adjacent to one of the $V_1$ vertical lines become fully
     occupied across $B_{2n}$ by time $8n$.
  4. In $B_4$ (bottom left), two contiguous black sites on a horizontal line adjacent to one of
     the $H_2$ pairs complete 3 neighboring full horizontal lines by time $10n$, which then span
     $B_{2n}$ by time $12n$.
  Concluding via `stochLe_crossOriginHitTime_of_isBoxSpannedAt_linear` (`\label{lemma-prelim-1}`
  and `\label{lemma-ub-easy}`).

## Main declarations

- `Papers.arxiv_2305_04378.stochLe_crossOriginHitTime_example223ZeroSet`,
- `Papers.arxiv_2305_04378.stochGe_crossOriginHitTime_example223ZeroSet`,
- `Papers.arxiv_2305_04378.stochAsymp_crossOriginHitTime_example223ZeroSet`,
- `Papers.arxiv_2305_04378.prop_223`,
- `Papers.arxiv_2305_04378.prop_223_of_isSupercriticalCrossRange`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- `\label{prop-223}` and `\label{fig-331}` (lines 755–847).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Asymptotics ENNReal Finset unitInterval

/-! ### 1. Elementary second-moment and filter-exact helpers -/

section SecondMomentHelpers

private lemma one_sub_exp_neg_ge_half_min {x : ℝ} (hx : 0 ≤ x) :
    min x 1 / 2 ≤ 1 - Real.exp (-x) := by
  let u : ℝ := min x 1
  have hu0 : 0 ≤ u := le_min hx zero_le_one
  have hu1 : u ≤ 1 := min_le_right x 1
  have h1u : (0 : ℝ) < 1 + u := by linarith
  have hexp_le : Real.exp (-x) ≤ (1 + u)⁻¹ := by
    calc
      Real.exp (-x) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (neg_le_neg (min_le_left x 1))
      _ = (Real.exp u)⁻¹ := Real.exp_neg u
      _ ≤ (1 + u)⁻¹ := inv_anti₀ h1u (by linarith [Real.add_one_le_exp u])
  have hfrac : u / 2 ≤ 1 - (1 + u)⁻¹ := by
    rw [show 1 - (1 + u)⁻¹ = u / (1 + u) by field_simp; ring]
    exact div_le_div_of_nonneg_left hu0 h1u (by linarith)
  exact hfrac.trans (by linarith)

/-- Second-moment (Chebyshev) lower tail bound for a count of independent events supported on
pairwise disjoint site sets under `setBer(Set.univ, p)`. -/
private lemma setBernoulli_real_sum_indicator_le_half_le {ι α : Type*}
    (p : unitInterval) (s : Finset α) {V : α → Set ι} {E : α → Set (Set ι)}
    (hdisj : (s : Set α).PairwiseDisjoint V) (hm : ∀ i ∈ s, MeasurableSet (E i))
    (hdep : ∀ i ∈ s, ∀ S : Set ι, S ∈ E i ↔ S ∩ V i ∈ E i)
    {q : ℝ} (hq_pos : 0 < q) (hs_pos : 0 < #s)
    (hq_le : ∀ i ∈ s, q ≤ (setBer((Set.univ : Set ι), p)).real (E i)) :
    (setBer((Set.univ : Set ι), p)).real
        {ξ₀ : Set ι | ∑ i ∈ s, (E i).indicator (1 : Set ι → ℝ) ξ₀ ≤ (#s : ℝ) * q / 2} ≤
      4 / ((#s : ℝ) * q) := by
  let μ := setBer((Set.univ : Set ι), p)
  let m : α → ℝ := fun i ↦ μ.real (E i)
  let M : ℝ := ∑ i ∈ s, m i
  let f : α → Set ι → ℝ := fun i ξ₀ ↦ (E i).indicator (1 : Set ι → ℝ) ξ₀ - m i
  let X : Set ι → ℝ := fun ξ₀ ↦ ∑ i ∈ s, (E i).indicator (1 : Set ι → ℝ) ξ₀
  have hM_ge : (#s : ℝ) * q ≤ M := by
    calc (#s : ℝ) * q = ∑ _i ∈ s, q := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ s, m i := Finset.sum_le_sum hq_le
  have hM_pos : 0 < M := lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hs_pos) hq_pos) hM_ge
  have hexpand : ∀ i j, (fun ξ₀ ↦ f i ξ₀ * f j ξ₀) = fun ξ₀ ↦
      (E i ∩ E j).indicator (1 : Set ι → ℝ) ξ₀ - m j * (E i).indicator (1 : Set ι → ℝ) ξ₀ -
      m i * (E j).indicator (1 : Set ι → ℝ) ξ₀ + m i * m j := fun i j ↦ by
    ext ξ₀; dsimp only [f]
    by_cases h1 : ξ₀ ∈ E i <;> by_cases h2 : ξ₀ ∈ E j <;> simp [h1, h2] <;> ring
  have hff_int : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ξ₀ ↦ f i ξ₀ * f j ξ₀) μ := fun i hi j hj ↦ by
    rw [hexpand]
    exact (((integrable_const (1 : ℝ)).indicator ((hm i hi).inter (hm j hj))).sub
      (((integrable_const (1 : ℝ)).indicator (hm i hi)).const_mul (m j))).sub
      (((integrable_const (1 : ℝ)).indicator (hm j hj)).const_mul (m i)) |>.add
      (integrable_const _)
  have hpair_int : ∀ i ∈ s, ∀ j ∈ s,
      ∫ ξ₀, f i ξ₀ * f j ξ₀ ∂μ = μ.real (E i ∩ E j) - m i * m j := by
    intro i hi j hj
    rw [hexpand]
    have h1 : Integrable (fun ξ₀ ↦ (E i ∩ E j).indicator (1 : Set ι → ℝ) ξ₀) μ :=
      (integrable_const (1 : ℝ)).indicator ((hm i hi).inter (hm j hj))
    have h2 : Integrable (fun ξ₀ ↦ m j * (E i).indicator (1 : Set ι → ℝ) ξ₀) μ :=
      ((integrable_const (1 : ℝ)).indicator (hm i hi)).const_mul (m j)
    have h3 : Integrable (fun ξ₀ ↦ m i * (E j).indicator (1 : Set ι → ℝ) ξ₀) μ :=
      ((integrable_const (1 : ℝ)).indicator (hm j hj)).const_mul (m i)
    have h12 : Integrable (fun ξ₀ ↦ (E i ∩ E j).indicator (1 : Set ι → ℝ) ξ₀ -
        m j * (E i).indicator (1 : Set ι → ℝ) ξ₀) μ := h1.sub h2
    have h123 : Integrable (fun ξ₀ ↦ (E i ∩ E j).indicator (1 : Set ι → ℝ) ξ₀ -
        m j * (E i).indicator (1 : Set ι → ℝ) ξ₀ -
        m i * (E j).indicator (1 : Set ι → ℝ) ξ₀) μ := h12.sub h3
    rw [integral_add h123 (integrable_const (m i * m j)),
      integral_sub h12 h3, integral_sub h1 h2,
      integral_indicator_one ((hm i hi).inter (hm j hj)),
      integral_const_mul, integral_indicator_one (hm i hi),
      integral_const_mul, integral_indicator_one (hm j hj),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    dsimp only [m]; ring
  have hsq_eq : ∀ ξ₀, (X ξ₀ - M) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, f i ξ₀ * f j ξ₀ := fun ξ₀ ↦ by
    have hdiff : X ξ₀ - M = ∑ i ∈ s, f i ξ₀ := by dsimp only [X, M, f]; rw [Finset.sum_sub_distrib]
    rw [hdiff, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum s (fun j ↦ f j ξ₀) (f i ξ₀)
  have hsq_int : Integrable (fun ξ₀ ↦ (X ξ₀ - M) ^ 2) μ := by
    simp_rw [hsq_eq]
    exact integrable_finsetSum s fun i hi ↦ integrable_finsetSum s fun j hj ↦ hff_int i hi j hj
  have hvar_le : ∫ ξ₀, (X ξ₀ - M) ^ 2 ∂μ ≤ M := by
    simp_rw [hsq_eq]
    rw [integral_finsetSum s fun i hi ↦ integrable_finsetSum s fun j hj ↦ hff_int i hi j hj]
    calc
      ∑ i ∈ s, ∫ ξ₀, (∑ j ∈ s, f i ξ₀ * f j ξ₀) ∂μ
        = ∑ i ∈ s, ∑ j ∈ s, (μ.real (E i ∩ E j) - m i * m j) :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [integral_finsetSum s fun j hj ↦ hff_int i hi j hj]
            exact Finset.sum_congr rfl fun j hj ↦ hpair_int i hi j hj
      _ = ∑ i ∈ s, (m i - m i * m i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.sum_eq_single i]
          · simp [m]
          · intro j hj hji
            have hmul := setBernoulli_real_inter_eq_mul_of_restrict Set.univ p
              (hdisj hi hj (Ne.symm hji)) (hm i hi) (hm j hj) (hdep i hi) (hdep j hj)
            dsimp only [μ, m]; linarith
          · intro hni; exact absurd hi hni
      _ ≤ ∑ i ∈ s, m i := Finset.sum_le_sum fun i _ ↦ by linarith [mul_self_nonneg (m i)]
  let F : Set (Set ι) := {ξ₀ : Set ι | X ξ₀ ≤ (#s : ℝ) * q / 2}
  have hmF : MeasurableSet F := by
    have hX_meas : Measurable X :=
      Finset.measurable_sum s fun i hi ↦ measurable_const.indicator (hm i hi)
    exact hX_meas measurableSet_Iic
  have hpt : ∀ ξ₀, (M ^ 2 / 4) * F.indicator (1 : Set ι → ℝ) ξ₀ ≤ (X ξ₀ - M) ^ 2 := fun ξ₀ ↦ by
    by_cases hξ : ξ₀ ∈ F
    · rw [Set.indicator_of_mem hξ, Pi.one_apply, mul_one]
      have hXle : X ξ₀ ≤ M / 2 := le_trans hξ (by linarith)
      nlinarith
    · rw [Set.indicator_of_notMem hξ, mul_zero]; exact sq_nonneg _
  have hmarkov : (M ^ 2 / 4) * μ.real F ≤ M := by
    calc
      (M ^ 2 / 4) * μ.real F
        = ∫ ξ₀, (M ^ 2 / 4) * F.indicator (1 : Set ι → ℝ) ξ₀ ∂μ := by
          rw [integral_const_mul, integral_indicator_one hmF]
      _ ≤ ∫ ξ₀, (X ξ₀ - M) ^ 2 ∂μ :=
          integral_mono (((integrable_const (1 : ℝ)).indicator hmF).const_mul _) hsq_int hpt
      _ ≤ M := hvar_le
  have hle_M : μ.real F ≤ 4 / M := (le_div_iff₀ hM_pos).mpr (by nlinarith)
  exact hle_M.trans (div_le_div_of_nonneg_left (by norm_num)
    (mul_pos (Nat.cast_pos.mpr hs_pos) hq_pos) hM_ge)

/-- Exact-filter event `{ξ₀ | s.filter (fun i ↦ ξ₀ ∈ E i) = S}` for a finite family of events. -/
private noncomputable def filterExact (s : Finset ℕ) (E : ℕ → Set (Set (ℤ × ℤ)))
    (S : Finset ℕ) : Set (Set (ℤ × ℤ)) := by
  classical
  exact {ξ₀ | s.filter (fun i ↦ ξ₀ ∈ E i) = S}

private lemma filterExact_eq_inter {s : Finset ℕ} {E : ℕ → Set (Set (ℤ × ℤ))}
    {S : Finset ℕ} (hS : S ⊆ s) :
    filterExact s E S = (⋂ i ∈ S, E i) ∩ (⋂ i ∈ s \ S, (E i)ᶜ) := by
  classical
  ext ξ₀
  simp only [filterExact, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
    Finset.mem_sdiff, Finset.ext_iff, Finset.mem_filter]
  constructor
  · intro h
    exact ⟨fun i hi ↦ ((h i).mpr hi).2, fun i ⟨hi1, hi2⟩ hmem ↦ hi2 ((h i).mp ⟨hi1, hmem⟩)⟩
  · rintro ⟨h1, h2⟩ i
    exact ⟨fun ⟨hi1, hmem⟩ ↦ by by_contra hi2; exact h2 i ⟨hi1, hi2⟩ hmem,
      fun hiS ↦ ⟨hS hiS, h1 i hiS⟩⟩

private lemma measurableSet_filterExact {s : Finset ℕ} {E : ℕ → Set (Set (ℤ × ℤ))}
    (hm : ∀ i ∈ s, MeasurableSet (E i)) {S : Finset ℕ} (hS : S ⊆ s) :
    MeasurableSet (filterExact s E S) := by
  rw [filterExact_eq_inter hS]
  exact (S.measurableSet_biInter fun i hi ↦ hm i (hS hi)).inter
    ((s \ S).measurableSet_biInter fun i hi ↦ (hm i (Finset.mem_sdiff.mp hi).1).compl)

private lemma filterExact_dependsOn {s : Finset ℕ} {E : ℕ → Set (Set (ℤ × ℤ))}
    {Q : Set (ℤ × ℤ)} (hdep : ∀ i ∈ s, ∀ A : Set (ℤ × ℤ), A ∈ E i ↔ A ∩ Q ∈ E i)
    {S : Finset ℕ} (hS : S ⊆ s) (A : Set (ℤ × ℤ)) :
    A ∈ filterExact s E S ↔ A ∩ Q ∈ filterExact s E S := by
  rw [filterExact_eq_inter hS]
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_sdiff]
  exact and_congr (forall₂_congr fun i hi ↦ hdep i (hS hi) A)
    (forall₂_congr fun i hi ↦ not_congr (hdep i hi.1 A))

private lemma sum_prob_filterExact_ge {s : Finset ℕ} {V : ℕ → Set (ℤ × ℤ)}
    {E : ℕ → Set (Set (ℤ × ℤ))} (hdisj : (s : Set ℕ).PairwiseDisjoint V)
    (hm : ∀ i ∈ s, MeasurableSet (E i))
    (hdep : ∀ i ∈ s, ∀ A : Set (ℤ × ℤ), A ∈ E i ↔ A ∩ V i ∈ E i)
    {M : ℕ} {p : unitInterval} {q : ℝ} (hq_pos : 0 < q) (hs_pos : 0 < #s)
    (hq_le : ∀ i ∈ s, q ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (E i))
    (hM : (M : ℝ) ≤ (#s : ℝ) * q / 2) :
    1 - 4 / ((#s : ℝ) * q) ≤
      ∑ S ∈ s.powerset.filter (fun S ↦ M ≤ #S),
        (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (filterExact s E S) := by
  classical
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p)
  let Iset := s.powerset.filter (fun S ↦ M ≤ #S)
  have hdisjI : (Iset : Set (Finset ℕ)).PairwiseDisjoint (filterExact s E) := by
    intro S1 _ S2 _ hne; rw [Function.onFun, Set.disjoint_left]; intro ξ₀ h1 h2
    exact hne (h1.symm.trans h2)
  have hmI : ∀ S ∈ Iset, MeasurableSet (filterExact s E S) := fun S hS ↦
    measurableSet_filterExact hm (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
  rw [← measureReal_biUnion_finset hdisjI hmI (fun _ _ ↦ measure_ne_top _ _)]
  have hunion : (⋃ S ∈ Iset, filterExact s E S) =
      {ξ₀ | M ≤ #(s.filter fun i ↦ ξ₀ ∈ E i)} := by
    ext ξ₀
    simp only [Iset, filterExact, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨S, ⟨_, h⟩, hS⟩ ↦ hS ▸ h, fun h ↦ ⟨_, ⟨Finset.filter_subset _ _, h⟩, rfl⟩⟩
  rw [hunion]
  have hmU : MeasurableSet {ξ₀ | M ≤ #(s.filter fun i ↦ ξ₀ ∈ E i)} := by
    rw [← hunion]; exact Iset.measurableSet_biUnion hmI
  rw [show μ.real {ξ₀ | M ≤ #(s.filter fun i ↦ ξ₀ ∈ E i)} =
      1 - μ.real ({ξ₀ | M ≤ #(s.filter fun i ↦ ξ₀ ∈ E i)})ᶜ by
    rw [probReal_compl_eq_one_sub hmU]; ring]
  refine sub_le_sub_left ?_ 1
  have hsub : ({ξ₀ | M ≤ #(s.filter fun i ↦ ξ₀ ∈ E i)})ᶜ ⊆
      {ξ₀ | ∑ i ∈ s, (E i).indicator (1 : Set (ℤ × ℤ) → ℝ) ξ₀ ≤ (#s : ℝ) * q / 2} := by
    intro ξ₀ hξ
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hξ
    have hlt : (#(s.filter fun i ↦ ξ₀ ∈ E i) : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hξ
    have hsum : ∑ i ∈ s, (E i).indicator (1 : Set (ℤ × ℤ) → ℝ) ξ₀ =
        (#(s.filter fun i ↦ ξ₀ ∈ E i) : ℝ) := by
      rw [Finset.sum_indicator_eq_sum_filter]; simp
    change ∑ i ∈ s, (E i).indicator (1 : Set (ℤ × ℤ) → ℝ) ξ₀ ≤ (#s : ℝ) * q / 2
    linarith
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
    (setBernoulli_real_sum_indicator_le_half_le p s hdisj hm hdep hq_pos hs_pos hq_le)

end SecondMomentHelpers

/-! ### 2. Deterministic 4-quadrant dynamics in $B_{2n}$ -/

section DeterministicDynamics

private lemma horizLine_filled_of_three_contig_223 {ρ N : ℕ} (hρ : 3 ≤ ρ) {x₀ : ℕ}
    {y : ℤ} (hy0 : 0 ≤ y) (hyn : y < (N : ℤ)) (hx₀ : x₀ + 3 ≤ N)
    {A : Set (ℤ × ℤ)} (hseg : ∀ j < 3, (((x₀ + j : ℕ) : ℤ), y) ∈ A) :
    ∀ (t : ℕ) (x : ℤ), 0 ≤ x → x < (N : ℤ) →
      (x₀ : ℤ) - (t : ℤ) ≤ x → x < (x₀ : ℤ) + 3 + (t : ℤ) →
      (x, y) ∈ crossGrowthOn example223ZeroSet ρ (latticeBox2D N : Set (ℤ × ℤ)) A t := by
  intro t; induction t with
  | zero =>
    intro x hx0 hxn hlx hrx
    rw [crossGrowthOn_zero]
    have hj : (x - (x₀ : ℤ)).toNat < 3 := by omega
    have hxeq : (((x₀ + (x - (x₀ : ℤ)).toNat : ℕ) : ℤ), y) = (x, y) := by ext <;> [omega; rfl]
    exact ⟨hxeq ▸ hseg _ hj, Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hx0, hxn⟩, hy0, hyn⟩)⟩
  | succ t ih =>
    intro x hx0 hxn hlx hrx
    by_cases hprev : (x₀ : ℤ) - (t : ℤ) ≤ x ∧ x < (x₀ : ℤ) + 3 + (t : ℤ)
    · exact crossGrowthOn_mono_time _ _ _ _ (Nat.le_succ t) (ih x hx0 hxn hprev.1 hprev.2)
    · rw [crossGrowthOn_succ]
      refine ⟨mem_crossStep.mpr (Or.inr ?_),
        Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hx0, hxn⟩, hy0, hyn⟩)⟩
      rw [mem_example223ZeroSet]; intro hmem
      let B := crossGrowthOn example223ZeroSet ρ (latticeBox2D N : Set (ℤ × ℤ)) A t
      suffices hu : 3 ≤ crossHorizCount ρ (x, y) B by dsimp only [B] at hu; omega
      rw [crossHorizCount_def]
      let step : ℤ := if x = (x₀ : ℤ) - ((t + 1 : ℕ) : ℤ) then 1 else -1
      let seg : Finset (ℤ × ℤ) := (Finset.range 3).image fun j : ℕ ↦ (x + step * (j + 1 : ℤ), y)
      have hsub : (seg : Set (ℤ × ℤ)) ⊆ (crossHorizNhd ρ (x, y) : Set (ℤ × ℤ)) ∩ B := by
        intro z hz; rw [Finset.mem_coe, Finset.mem_image] at hz; obtain ⟨j, hj, rfl⟩ := hz
        rw [Finset.mem_range] at hj
        dsimp only [step]; split_ifs
        · exact ⟨Finset.mem_coe.mpr (mem_crossHorizNhd.mpr ⟨by rw [abs_le]; omega, rfl⟩),
            ih (x + 1 * ((j : ℤ) + 1)) (by omega) (by omega) (by omega) (by omega)⟩
        · exact ⟨Finset.mem_coe.mpr (mem_crossHorizNhd.mpr ⟨by rw [abs_le]; omega, rfl⟩),
            ih (x + -1 * ((j : ℤ) + 1)) (by omega) (by omega) (by omega) (by omega)⟩
      have hcard : #seg = 3 := by
        rw [Finset.card_image_of_injective _ (fun a b h ↦ by
            injection h with h1 _; dsimp only [step] at h1; split_ifs at h1 <;> omega),
          Finset.card_range]
      have hle := Set.ncard_le_ncard hsub ((crossHorizNhd ρ (x, y)).finite_toSet.inter_of_left _)
      rwa [Set.ncard_coe_finset, hcard] at hle

private lemma horizLine_filled_of_two_contig_and_full_adj_223 {ρ N : ℕ} (hρ : 2 ≤ ρ)
    {x₀ : ℕ} {y y' : ℤ} (hy0 : 0 ≤ y) (hyn : y < (N : ℤ))
    (hdisty : |y - y'| ≤ (ρ : ℤ)) (hx₀ : x₀ + 2 ≤ N)
    {A : Set (ℤ × ℤ)} (hpair : ∀ j < 2, (((x₀ + j : ℕ) : ℤ), y) ∈ A)
    (hfull : ∀ x : ℤ, 0 ≤ x → x < (N : ℤ) → (x, y') ∈ A ∩ (latticeBox2D N : Set (ℤ × ℤ))) :
    ∀ (t : ℕ) (x : ℤ), 0 ≤ x → x < (N : ℤ) →
      (x₀ : ℤ) - (t : ℤ) ≤ x → x < (x₀ : ℤ) + 2 + (t : ℤ) →
      (x, y) ∈ crossGrowthOn example223ZeroSet ρ (latticeBox2D N : Set (ℤ × ℤ)) A t := by
  intro t; induction t with
  | zero =>
    intro x hx0 hxn hlx hrx
    rw [crossGrowthOn_zero]
    have hj : (x - (x₀ : ℤ)).toNat < 2 := by omega
    have hxeq : (((x₀ + (x - (x₀ : ℤ)).toNat : ℕ) : ℤ), y) = (x, y) := by ext <;> [omega; rfl]
    exact ⟨hxeq ▸ hpair _ hj, Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hx0, hxn⟩, hy0, hyn⟩)⟩
  | succ t ih =>
    intro x hx0 hxn hlx hrx
    by_cases hprev : (x₀ : ℤ) - (t : ℤ) ≤ x ∧ x < (x₀ : ℤ) + 2 + (t : ℤ)
    · exact crossGrowthOn_mono_time _ _ _ _ (Nat.le_succ t) (ih x hx0 hxn hprev.1 hprev.2)
    · rw [crossGrowthOn_succ]
      refine ⟨mem_crossStep.mpr (Or.inr ?_),
        Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hx0, hxn⟩, hy0, hyn⟩)⟩
      rw [mem_example223ZeroSet]; intro hmem
      let B := crossGrowthOn example223ZeroSet ρ (latticeBox2D N : Set (ℤ × ℤ)) A t
      have hy'_mem : (x, y') ∈ B := crossGrowthOn_mono_time _ _ _ _ (Nat.zero_le t)
        (by rw [crossGrowthOn_zero]; exact hfull x hx0 hxn)
      have hv_pos : 0 < crossVertCount ρ (x, y) B := by
        rw [crossVertCount_def]
        exact Set.Nonempty.ncard_pos ((crossVertNhd ρ (x, y)).finite_toSet.inter_of_left _)
          ⟨(x, y'), Finset.mem_coe.mpr (mem_crossVertNhd.mpr
            ⟨rfl, by rw [abs_le] at hdisty ⊢; omega⟩), hy'_mem⟩
      suffices hu : 2 ≤ crossHorizCount ρ (x, y) B by dsimp only [B] at hu hv_pos; omega
      rw [crossHorizCount_def]
      let step : ℤ := if x = (x₀ : ℤ) - ((t + 1 : ℕ) : ℤ) then 1 else -1
      let seg : Finset (ℤ × ℤ) := {(x + step, y), (x + 2 * step, y)}
      have hsub : (seg : Set (ℤ × ℤ)) ⊆ (crossHorizNhd ρ (x, y) : Set (ℤ × ℤ)) ∩ B := by
        intro z hz; simp only [seg, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> dsimp only [step] <;> split_ifs
        · exact ⟨Finset.mem_coe.mpr (mem_crossHorizNhd.mpr ⟨by rw [abs_le]; omega, rfl⟩),
            ih (x + 1) (by omega) (by omega) (by omega) (by omega)⟩
        · exact ⟨Finset.mem_coe.mpr (mem_crossHorizNhd.mpr ⟨by rw [abs_le]; omega, rfl⟩),
            ih (x + -1) (by omega) (by omega) (by omega) (by omega)⟩
        · exact ⟨Finset.mem_coe.mpr (mem_crossHorizNhd.mpr ⟨by rw [abs_le]; omega, rfl⟩),
            ih (x + 2 * 1) (by omega) (by omega) (by omega) (by omega)⟩
        · exact ⟨Finset.mem_coe.mpr (mem_crossHorizNhd.mpr ⟨by rw [abs_le]; omega, rfl⟩),
            ih (x + 2 * -1) (by omega) (by omega) (by omega) (by omega)⟩
      have hcard : #seg = 2 := Finset.card_pair (by
        intro h; injection h with h1 _; dsimp only [step] at h1; split_ifs at h1 <;> omega)
      have hle := Set.ncard_le_ncard hsub ((crossHorizNhd ρ (x, y)).finite_toSet.inter_of_left _)
      rwa [Set.ncard_coe_finset, hcard] at hle

private lemma vertLine_filled_of_three_contig_223 {ρ N : ℕ} (hρ : 3 ≤ ρ) {y₀ : ℕ}
    {x : ℤ} (hx0 : 0 ≤ x) (hxn : x < (N : ℤ)) (hy₀ : y₀ + 3 ≤ N)
    {A : Set (ℤ × ℤ)} (hseg : ∀ j < 3, (x, ((y₀ + j : ℕ) : ℤ)) ∈ A) :
    ∀ (t : ℕ) (y : ℤ), 0 ≤ y → y < (N : ℤ) →
      (y₀ : ℤ) - (t : ℤ) ≤ y → y < (y₀ : ℤ) + 3 + (t : ℤ) →
      (x, y) ∈ crossGrowthOn example223ZeroSet ρ (latticeBox2D N : Set (ℤ × ℤ)) A t := by
  intro t; induction t with
  | zero =>
    intro y hy0 hyn hly hry
    rw [crossGrowthOn_zero]
    have hj : (y - (y₀ : ℤ)).toNat < 3 := by omega
    have hyeq : (x, ((y₀ + (y - (y₀ : ℤ)).toNat : ℕ) : ℤ)) = (x, y) := by ext <;> [rfl; omega]
    exact ⟨hyeq ▸ hseg _ hj, Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hx0, hxn⟩, hy0, hyn⟩)⟩
  | succ t ih =>
    intro y hy0 hyn hly hry
    by_cases hprev : (y₀ : ℤ) - (t : ℤ) ≤ y ∧ y < (y₀ : ℤ) + 3 + (t : ℤ)
    · exact crossGrowthOn_mono_time _ _ _ _ (Nat.le_succ t) (ih y hy0 hyn hprev.1 hprev.2)
    · rw [crossGrowthOn_succ]
      refine ⟨mem_crossStep.mpr (Or.inr ?_),
        Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hx0, hxn⟩, hy0, hyn⟩)⟩
      rw [mem_example223ZeroSet]; intro hmem
      let B := crossGrowthOn example223ZeroSet ρ (latticeBox2D N : Set (ℤ × ℤ)) A t
      suffices hv : 3 ≤ crossVertCount ρ (x, y) B by dsimp only [B] at hv; omega
      rw [crossVertCount_def]
      let step : ℤ := if y = (y₀ : ℤ) - ((t + 1 : ℕ) : ℤ) then 1 else -1
      let seg : Finset (ℤ × ℤ) := (Finset.range 3).image fun j : ℕ ↦ (x, y + step * (j + 1 : ℤ))
      have hsub : (seg : Set (ℤ × ℤ)) ⊆ (crossVertNhd ρ (x, y) : Set (ℤ × ℤ)) ∩ B := by
        intro z hz; rw [Finset.mem_coe, Finset.mem_image] at hz; obtain ⟨j, hj, rfl⟩ := hz
        rw [Finset.mem_range] at hj
        dsimp only [step]; split_ifs
        · exact ⟨Finset.mem_coe.mpr (mem_crossVertNhd.mpr ⟨rfl, by rw [abs_le]; omega⟩),
            ih (y + 1 * ((j : ℤ) + 1)) (by omega) (by omega) (by omega) (by omega)⟩
        · exact ⟨Finset.mem_coe.mpr (mem_crossVertNhd.mpr ⟨rfl, by rw [abs_le]; omega⟩),
            ih (y + -1 * ((j : ℤ) + 1)) (by omega) (by omega) (by omega) (by omega)⟩
      have hcard : #seg = 3 := by
        rw [Finset.card_image_of_injective _ (fun a b h ↦ by
            injection h with _ h2; dsimp only [step] at h2; split_ifs at h2 <;> omega),
          Finset.card_range]
      have hle := Set.ncard_le_ncard hsub ((crossVertNhd ρ (x, y)).finite_toSet.inter_of_left _)
      rwa [Set.ncard_coe_finset, hcard] at hle

/-- Step 4+5 of `\label{fig-331}`: a full vertical line `x₁` plus the two non-collinear sites
`(x₁ - 1, y₁ + 1)` and `(x₁ - 2, y₁)` fill both horizontal lines `y₁` and `y₁ + 1` across
`latticeBox2D N` in time `N`. -/
private lemma pair_rows_filled_from_vert_and_diag_223 {ρ N x₁ y₁ : ℕ} (hρ : 3 ≤ ρ)
    (hx₁_lo : 2 ≤ x₁) (hx₁_hi : x₁ < N) (hy₁_hi : y₁ + 2 ≤ N) {A : Set (ℤ × ℤ)}
    (hvert : ∀ y : ℤ, 0 ≤ y → y < (N : ℤ) → ((x₁ : ℤ), y) ∈ A)
    (hp7 : (((x₁ : ℤ) - 1), ((y₁ + 1 : ℕ) : ℤ)) ∈ A)
    (hp8 : (((x₁ : ℤ) - 2), (y₁ : ℤ)) ∈ A) :
    ∀ x : ℤ, 0 ≤ x → x < (N : ℤ) →
      (x, (y₁ : ℤ)) ∈ crossGrowthOn example223ZeroSet ρ (latticeBox2D N : Set (ℤ × ℤ)) A N ∧
      (x, ((y₁ + 1 : ℕ) : ℤ)) ∈
        crossGrowthOn example223ZeroSet ρ (latticeBox2D N : Set (ℤ × ℤ)) A N := by
  let B0 := crossGrowthOn example223ZeroSet ρ (latticeBox2D N : Set (ℤ × ℤ)) A 0
  let B1 := crossGrowthOn example223ZeroSet ρ (latticeBox2D N : Set (ℤ × ℤ)) A 1
  have hB0 : ∀ z ∈ A, 0 ≤ z.1 → z.1 < (N : ℤ) → 0 ≤ z.2 → z.2 < (N : ℤ) → z ∈ B0 :=
    fun z hzA h1 h2 h3 h4 ↦ by
      rw [show B0 = A ∩ (latticeBox2D N : Set (ℤ × ℤ)) from crossGrowthOn_zero ..]
      exact ⟨hzA, Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨h1, h2⟩, h3, h4⟩)⟩
  have hx1_y1 : ((x₁ : ℤ), (y₁ : ℤ)) ∈ B0 :=
    hB0 _ (hvert _ (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  have hx1_y2 : ((x₁ : ℤ), ((y₁ + 1 : ℕ) : ℤ)) ∈ B0 :=
    hB0 _ (hvert _ (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)
  have hp7_0 : (((x₁ : ℤ) - 1), ((y₁ + 1 : ℕ) : ℤ)) ∈ B0 :=
    hB0 _ hp7 (by omega) (by omega) (by omega) (by omega)
  have hp8_0 : (((x₁ : ℤ) - 2), (y₁ : ℤ)) ∈ B0 :=
    hB0 _ hp8 (by omega) (by omega) (by omega) (by omega)
  have hfire : ∀ (x y x_a x_b y_v : ℤ), 0 ≤ x → x < (N : ℤ) → 0 ≤ y → y < (N : ℤ) →
      x_a ≠ x_b → |x_a - x| ≤ (ρ : ℤ) → |x_b - x| ≤ (ρ : ℤ) → |y_v - y| ≤ (ρ : ℤ) →
      (x_a, y) ∈ B0 → (x_b, y) ∈ B0 → (x, y_v) ∈ B0 → (x, y) ∈ B1 := by
    intro x y xa xb yv hx0 hxn hy0 hyn hne ha hb hv hma hmb hmv
    rw [show B1 = crossGrowthOn example223ZeroSet ρ (latticeBox2D N : Set (ℤ × ℤ)) A (0 + 1)
        from rfl, crossGrowthOn_succ]
    refine ⟨mem_crossStep.mpr (Or.inr ?_),
      Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hx0, hxn⟩, hy0, hyn⟩)⟩
    rw [mem_example223ZeroSet]; intro hmem
    have hv_pos : 0 < crossVertCount ρ (x, y) B0 := by
      rw [crossVertCount_def]
      exact Set.Nonempty.ncard_pos ((crossVertNhd ρ _).finite_toSet.inter_of_left _)
        ⟨(x, yv), Finset.mem_coe.mpr (mem_crossVertNhd.mpr ⟨rfl, hv⟩), hmv⟩
    have hu_ge : 2 ≤ crossHorizCount ρ (x, y) B0 := by
      rw [crossHorizCount_def]
      let seg : Finset (ℤ × ℤ) := {(xa, y), (xb, y)}
      have hsub : (seg : Set (ℤ × ℤ)) ⊆ (crossHorizNhd ρ (x, y) : Set (ℤ × ℤ)) ∩ B0 := by
        intro z hz; simp only [seg, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact ⟨Finset.mem_coe.mpr (mem_crossHorizNhd.mpr ⟨ha, rfl⟩), hma⟩
        · exact ⟨Finset.mem_coe.mpr (mem_crossHorizNhd.mpr ⟨hb, rfl⟩), hmb⟩
      have hcard : #seg = 2 := Finset.card_pair (fun h ↦ hne (Prod.mk.inj h).1)
      have hle := Set.ncard_le_ncard hsub ((crossHorizNhd ρ (x, y)).finite_toSet.inter_of_left _)
      rwa [Set.ncard_coe_finset, hcard] at hle
    dsimp only [B0] at hu_ge hv_pos; omega
  have hmid_y1 : (((x₁ : ℤ) - 1), (y₁ : ℤ)) ∈ B1 :=
    hfire _ _ ((x₁ : ℤ) - 2) (x₁ : ℤ) ((y₁ + 1 : ℕ) : ℤ) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
      (by rw [abs_le]; omega) hp8_0 hx1_y1 hp7_0
  have hleft_y2 : (((x₁ : ℤ) - 2), ((y₁ + 1 : ℕ) : ℤ)) ∈ B1 :=
    hfire _ _ ((x₁ : ℤ) - 1) (x₁ : ℤ) (y₁ : ℤ) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
      hp7_0 hx1_y2 hp8_0
  have hmono : ∀ z ∈ B0, z ∈ B1 := fun z hz ↦ crossGrowthOn_mono_time _ _ _ _ (Nat.zero_le 1) hz
  have hseg_y1 : ∀ j < 3, ((((x₁ - 2) + j : ℕ) : ℤ), (y₁ : ℤ)) ∈ B1 := by
    intro j hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · convert hmono _ hp8_0 using 2; omega
    · convert hmid_y1 using 2; omega
    · convert hmono _ hx1_y1 using 2; omega
  have hseg_y2 : ∀ j < 3, ((((x₁ - 2) + j : ℕ) : ℤ), ((y₁ + 1 : ℕ) : ℤ)) ∈ B1 := by
    intro j hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · convert hleft_y2 using 2; omega
    · convert hmono _ hp7_0 using 2; omega
    · convert hmono _ hx1_y2 using 2; omega
  intro x hx0 hxn
  have h1 := horizLine_filled_of_three_contig_223 hρ (N := N) (x₀ := x₁ - 2) (y := (y₁ : ℤ))
    (by omega) (by omega) (by omega) hseg_y1 (N - 1) x hx0 hxn (by omega) (by omega)
  have h2 := horizLine_filled_of_three_contig_223 hρ (N := N) (x₀ := x₁ - 2)
    (y := ((y₁ + 1 : ℕ) : ℤ)) (by omega) (by omega) (by omega) hseg_y2 (N - 1) x hx0 hxn
    (by omega) (by omega)
  rw [crossGrowthOn_add, show 1 + (N - 1) = N by omega] at h1 h2
  exact ⟨h1, h2⟩

/-- Deterministic spanning lemma for `\label{prop-223}`: a single 4-quadrant
witness in $B_{2n}$ spans `latticeBox2D (2 * n)` by time `12 * n`. -/
private lemma isBoxSpannedAt_example223_of_quadrant_witness {ρ n y₀ x₁ y₁ : ℕ}
    (hρ : 3 ≤ ρ) (hy₀_lo : n + 1 ≤ y₀) (hy₀_hi : y₀ + 1 < 2 * n)
    (hx₁_lo : n + 2 ≤ x₁) (hx₁_hi : x₁ < 2 * n) (hy₁_hi : y₁ + 2 < n)
    {ξ₀ : Set (ℤ × ℤ)}
    (hB1_top : HasContigIntervalIn (horizLineMap 0 ((y₀ + 1 : ℕ) : ℤ)) 3 n ξ₀)
    (hB1_bot : HasContigIntervalIn (horizLineMap 0 (y₀ : ℤ)) 2 n ξ₀)
    (hB2 : ((x₁ : ℤ), ((y₀ - 1 : ℕ) : ℤ)) ∈ ξ₀)
    (hB3_7 : (((x₁ : ℤ) - 1), ((y₁ + 1 : ℕ) : ℤ)) ∈ ξ₀)
    (hB3_8 : (((x₁ : ℤ) - 2), (y₁ : ℤ)) ∈ ξ₀)
    (hB4 : HasContigIntervalIn (horizLineMap 0 ((y₁ + 2 : ℕ) : ℤ)) 2 n ξ₀) :
    IsBoxSpannedAt example223ZeroSet ρ (2 * n) (12 * n) ξ₀ := by
  rw [isBoxSpannedAt_def]
  refine Set.Subset.antisymm (crossGrowthOn_subset _ _ _ _ _) fun z hz ↦ ?_
  rcases z with ⟨x, y⟩
  rw [Finset.mem_coe, mem_latticeBox2D] at hz
  have hinit : ∀ (t : ℕ) (w : ℤ × ℤ), w ∈ ξ₀ →
      0 ≤ w.1 → w.1 < ((2 * n : ℕ) : ℤ) → 0 ≤ w.2 → w.2 < ((2 * n : ℕ) : ℤ) →
      w ∈ crossGrowthOn example223ZeroSet ρ (latticeBox2D (2 * n) : Set (ℤ × ℤ)) ξ₀ t := by
    intro t w hw h1 h2 h3 h4
    refine crossGrowthOn_mono_time _ _ _ _ (Nat.zero_le t) ?_
    rw [crossGrowthOn_zero]
    exact ⟨hw, Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨h1, h2⟩, h3, h4⟩)⟩
  -- Step 1 (time 2n): horizontal line y₀ + 1 is full across B_{2n}
  obtain ⟨xa, hxa, hsa⟩ := (hasContigIntervalIn_def ..).mp hB1_top
  have hrow_top : ∀ x' : ℤ, 0 ≤ x' → x' < ((2 * n : ℕ) : ℤ) →
      (x', ((y₀ + 1 : ℕ) : ℤ)) ∈
        crossGrowthOn example223ZeroSet ρ (latticeBox2D (2 * n) : Set (ℤ × ℤ)) ξ₀ (2 * n) :=
    fun x' hx'0 hx'n ↦ horizLine_filled_of_three_contig_223 hρ (N := 2 * n) (x₀ := xa)
      (by omega) (by omega) (by omega) (fun j hj ↦ by simpa [horizLineMap_def] using hsa j hj)
      (2 * n) x' hx'0 hx'n (by omega) (by omega)
  -- Step 2 (time 4n): horizontal line y₀ is full across B_{2n}
  obtain ⟨xb, hxb, hsb⟩ := (hasContigIntervalIn_def ..).mp hB1_bot
  have hrow_bot : ∀ x' : ℤ, 0 ≤ x' → x' < ((2 * n : ℕ) : ℤ) →
      (x', (y₀ : ℤ)) ∈
        crossGrowthOn example223ZeroSet ρ (latticeBox2D (2 * n) : Set (ℤ × ℤ)) ξ₀ (4 * n) := by
    intro x' hx'0 hx'n
    have hfill := horizLine_filled_of_two_contig_and_full_adj_223 (ρ := ρ) (N := 2 * n)
      (by omega) (x₀ := xb) (y := (y₀ : ℤ)) (y' := ((y₀ + 1 : ℕ) : ℤ))
      (by omega) (by omega) (by rw [abs_le]; omega) (by omega)
      (fun j hj ↦ hinit (2 * n) _ (by simpa [horizLineMap_def] using hsb j hj)
        (by omega) (by omega) (by omega) (by omega))
      (fun w hw0 hwn ↦ ⟨hrow_top w hw0 hwn,
        Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hw0, hwn⟩, by omega, by omega⟩)⟩)
      (2 * n) x' hx'0 hx'n (by omega) (by omega)
    rwa [crossGrowthOn_add, show 2 * n + 2 * n = 4 * n by ring] at hfill
  -- Step 3 (time 6n): vertical line x₁ is full across B_{2n}
  have hcol_x1 : ∀ y' : ℤ, 0 ≤ y' → y' < ((2 * n : ℕ) : ℤ) →
      ((x₁ : ℤ), y') ∈
        crossGrowthOn example223ZeroSet ρ (latticeBox2D (2 * n) : Set (ℤ × ℤ)) ξ₀ (6 * n) := by
    intro y' hy'0 hy'n
    have hseg_4n : ∀ j < 3, ((x₁ : ℤ), (((y₀ - 1) + j : ℕ) : ℤ)) ∈
        crossGrowthOn example223ZeroSet ρ (latticeBox2D (2 * n) : Set (ℤ × ℤ)) ξ₀ (4 * n) := by
      intro j hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · exact hinit (4 * n) _ (by simpa using hB2) (by omega) (by omega) (by omega) (by omega)
      · rw [show (((y₀ - 1) + 1 : ℕ) : ℤ) = (y₀ : ℤ) by omega]
        exact hrow_bot (x₁ : ℤ) (by omega) (by omega)
      · rw [show (((y₀ - 1) + 2 : ℕ) : ℤ) = ((y₀ + 1 : ℕ) : ℤ) by omega]
        exact crossGrowthOn_mono_time _ _ _ _ (by omega : 2 * n ≤ 4 * n)
          (hrow_top (x₁ : ℤ) (by omega) (by omega))
    have hfill := vertLine_filled_of_three_contig_223 hρ (N := 2 * n) (y₀ := y₀ - 1)
      (x := (x₁ : ℤ)) (by omega) (by omega) (by omega) hseg_4n
      (2 * n) y' hy'0 hy'n (by omega) (by omega)
    rwa [crossGrowthOn_add, show 4 * n + 2 * n = 6 * n by ring] at hfill
  -- Step 4+5 (time 8n): horizontal lines y₁ and y₁ + 1 are full across B_{2n}
  have hrows_y1 : ∀ x' : ℤ, 0 ≤ x' → x' < ((2 * n : ℕ) : ℤ) →
      (x', (y₁ : ℤ)) ∈
        crossGrowthOn example223ZeroSet ρ (latticeBox2D (2 * n) : Set (ℤ × ℤ)) ξ₀ (8 * n) ∧
      (x', ((y₁ + 1 : ℕ) : ℤ)) ∈
        crossGrowthOn example223ZeroSet ρ (latticeBox2D (2 * n) : Set (ℤ × ℤ)) ξ₀ (8 * n) := by
    intro x' hx'0 hx'n
    have hpair := pair_rows_filled_from_vert_and_diag_223 hρ (N := 2 * n) (x₁ := x₁) (y₁ := y₁)
      (by omega) (by omega) (by omega) hcol_x1
      (hinit (6 * n) _ hB3_7 (by omega) (by omega) (by omega) (by omega))
      (hinit (6 * n) _ hB3_8 (by omega) (by omega) (by omega) (by omega)) x' hx'0 hx'n
    rwa [crossGrowthOn_add, show 6 * n + 2 * n = 8 * n by ring] at hpair
  -- Step 6 (time 10n): horizontal line y₁ + 2 is full across B_{2n}
  obtain ⟨xc, hxc, hsc⟩ := (hasContigIntervalIn_def ..).mp hB4
  have hrow_y3 : ∀ x' : ℤ, 0 ≤ x' → x' < ((2 * n : ℕ) : ℤ) →
      (x', ((y₁ + 2 : ℕ) : ℤ)) ∈
        crossGrowthOn example223ZeroSet ρ (latticeBox2D (2 * n) : Set (ℤ × ℤ)) ξ₀ (10 * n) := by
    intro x' hx'0 hx'n
    have hfill := horizLine_filled_of_two_contig_and_full_adj_223 (ρ := ρ) (N := 2 * n)
      (by omega) (x₀ := xc) (y := ((y₁ + 2 : ℕ) : ℤ)) (y' := ((y₁ + 1 : ℕ) : ℤ))
      (by omega) (by omega) (by rw [abs_le]; omega) (by omega)
      (fun j hj ↦ hinit (8 * n) _ (by simpa [horizLineMap_def] using hsc j hj)
        (by omega) (by omega) (by omega) (by omega))
      (fun w hw0 hwn ↦ ⟨(hrows_y1 w hw0 hwn).2,
        Finset.mem_coe.mpr (mem_latticeBox2D.mpr ⟨⟨hw0, hwn⟩, by omega, by omega⟩)⟩)
      (2 * n) x' hx'0 hx'n (by omega) (by omega)
    rwa [crossGrowthOn_add, show 8 * n + 2 * n = 10 * n by ring] at hfill
  -- Step 7 (time 12n): three full rows y₁, y₁ + 1, y₁ + 2 span all of B_{2n}
  have hseg_10n : ∀ j < 3, (x, ((y₁ + j : ℕ) : ℤ)) ∈
      crossGrowthOn example223ZeroSet ρ (latticeBox2D (2 * n) : Set (ℤ × ℤ)) ξ₀ (10 * n) := by
    intro j hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact crossGrowthOn_mono_time _ _ _ _ (by omega : 8 * n ≤ 10 * n)
        (hrows_y1 x hz.1.1 hz.1.2).1
    · exact crossGrowthOn_mono_time _ _ _ _ (by omega : 8 * n ≤ 10 * n)
        (hrows_y1 x hz.1.1 hz.1.2).2
    · exact hrow_y3 x hz.1.1 hz.1.2
  have hfinal := vertLine_filled_of_three_contig_223 hρ (N := 2 * n) (y₀ := y₁) (x := x)
    hz.1.1 hz.1.2 (by omega) hseg_10n (2 * n) y hz.2.1 hz.2.2 (by omega) (by omega)
  rwa [crossGrowthOn_add, show 10 * n + 2 * n = 12 * n by ring] at hfinal

end DeterministicDynamics

/-! ### 3. Four-quadrant events $B_1, B_2, B_3, B_4$ and probability bounds -/

section QuadrantEvents

private def quadB1 (n : ℕ) : Set (ℤ × ℤ) :=
  {z | 0 ≤ z.1 ∧ z.1 < (n : ℤ) ∧ (n : ℤ) ≤ z.2 ∧ z.2 < (2 * n : ℤ)}

private def quadB2 (n : ℕ) : Set (ℤ × ℤ) :=
  {z | (n : ℤ) ≤ z.1 ∧ z.1 < (2 * n : ℤ) ∧ (n : ℤ) ≤ z.2 ∧ z.2 < (2 * n : ℤ)}

private def quadB3 (n : ℕ) : Set (ℤ × ℤ) :=
  {z | (n : ℤ) ≤ z.1 ∧ z.1 < (2 * n : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (n : ℤ)}

private def quadB4 (n : ℕ) : Set (ℤ × ℤ) :=
  {z | 0 ≤ z.1 ∧ z.1 < (n : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (n : ℤ)}

private def m1 (n : ℕ) : ℕ := (n - 1) / 2
private def m2 (n : ℕ) : ℕ := (n - 2) / 3
private def m3 (n : ℕ) : ℕ := n / 3
private def yRow1 (n j : ℕ) : ℕ := n + 1 + 2 * j
private def xCol2 (n k : ℕ) : ℕ := n + 2 + 3 * k
private def yRow3 (i : ℕ) : ℕ := 3 * i

/-! #### Stage 1 ($B_1$) -/

private def eventB1Row (n j : ℕ) : Set (Set (ℤ × ℤ)) :=
  {ξ₀ | HasContigIntervalIn (horizLineMap 0 ((yRow1 n j + 1 : ℕ) : ℤ)) 3 n ξ₀ ∧
    HasContigIntervalIn (horizLineMap 0 (yRow1 n j : ℤ)) 2 n ξ₀}

private def eventB1First (n j : ℕ) : Set (Set (ℤ × ℤ)) :=
  eventB1Row n j \ ⋃ j' ∈ Finset.range j, eventB1Row n j'

private def eventB1 (n : ℕ) : Set (Set (ℤ × ℤ)) :=
  ⋃ j ∈ Finset.range (m1 n), eventB1Row n j

private lemma measurableSet_eventB1Row (n j : ℕ) : MeasurableSet (eventB1Row n j) :=
  (measurableSet_hasContigIntervalIn _ _ _).inter (measurableSet_hasContigIntervalIn _ _ _)

private lemma measurableSet_eventB1First (n j : ℕ) : MeasurableSet (eventB1First n j) :=
  (measurableSet_eventB1Row n j).diff
    ((Finset.range j).measurableSet_biUnion fun j' _ ↦ measurableSet_eventB1Row n j')

private lemma eventB1Row_dependsOn_quadB1 {n j : ℕ} (hj : j < m1 n) (S : Set (ℤ × ℤ)) :
    S ∈ eventB1Row n j ↔ S ∩ quadB1 n ∈ eventB1Row n j := by
  have hy_hi : yRow1 n j + 1 < 2 * n := by dsimp only [yRow1, m1] at hj ⊢; omega
  have hy_lo : n ≤ yRow1 n j := by dsimp only [yRow1]; omega
  simp only [eventB1Row, Set.mem_ofPred_eq, hasContigIntervalIn_def]
  exact ⟨fun ⟨⟨i1, hi1, h1⟩, ⟨i2, hi2, h2⟩⟩ ↦
      ⟨⟨i1, hi1, fun l hl ↦ ⟨h1 l hl, by
          rw [horizLineMap_def]; dsimp only [quadB1, Set.mem_ofPred_eq]; omega⟩⟩,
       ⟨i2, hi2, fun l hl ↦ ⟨h2 l hl, by
          rw [horizLineMap_def]; dsimp only [quadB1, Set.mem_ofPred_eq]; omega⟩⟩⟩,
    fun ⟨⟨i1, hi1, h1⟩, ⟨i2, hi2, h2⟩⟩ ↦
      ⟨⟨i1, hi1, fun l hl ↦ (h1 l hl).1⟩, ⟨i2, hi2, fun l hl ↦ (h2 l hl).1⟩⟩⟩

private lemma eventB1First_dependsOn_quadB1 {n j : ℕ} (hj : j < m1 n) (S : Set (ℤ × ℤ)) :
    S ∈ eventB1First n j ↔ S ∩ quadB1 n ∈ eventB1First n j := by
  simp only [eventB1First, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range]
  exact and_congr (eventB1Row_dependsOn_quadB1 hj S) (not_congr <|
    exists_congr fun j' ↦ exists_congr fun hj' ↦ eventB1Row_dependsOn_quadB1 (lt_trans hj' hj) S)

private lemma eventB1_eq_biUnion_first (n : ℕ) :
    eventB1 n = ⋃ j ∈ Finset.range (m1 n), eventB1First n j := by
  classical
  ext ξ₀
  simp only [eventB1, eventB1First, Set.mem_iUnion, Finset.mem_range, Set.mem_sdiff, not_exists]
  refine ⟨fun ⟨j, hj, hmem⟩ ↦ ?_, fun ⟨j, hj, hmem, _⟩ ↦ ⟨j, hj, hmem⟩⟩
  have hex : ∃ t, ξ₀ ∈ eventB1Row n t := ⟨j, hmem⟩
  exact ⟨Nat.find hex, lt_of_le_of_lt (Nat.find_min' hex hmem) hj,
    Nat.find_spec hex, fun j' hj' ↦ Nat.find_min hex hj'⟩

private lemma pairwiseDisjoint_eventB1First (n : ℕ) :
    (Finset.range (m1 n) : Set ℕ).PairwiseDisjoint (eventB1First n) := by
  intro a _ b _ hab; rw [Function.onFun, Set.disjoint_left]; intro ξ₀ ha hb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hb.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) ha.1)
  · exact ha.2 (Set.mem_biUnion (Finset.mem_range.mpr hgt) hb.1)

private lemma eventB1Row_prob_ge {n j : ℕ} (hn : 3 ≤ n) (p : unitInterval) :
    (min ((n : ℝ) * (p : ℝ) ^ 3) 1 / 12) * (min ((n : ℝ) * (p : ℝ) ^ 2) 1 / 8) ≤
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB1Row n j) := by
  let v1 : Set (ℤ × ℤ) := {z | z.2 = ((yRow1 n j + 1 : ℕ) : ℤ)}
  let v2 : Set (ℤ × ℤ) := {z | z.2 = (yRow1 n j : ℤ)}
  have hdisj : Disjoint v1 v2 := by
    rw [Set.disjoint_left]; intro z h1 h2; dsimp only [v1, v2, Set.mem_ofPred_eq] at h1 h2; omega
  have hdep : ∀ (y : ℤ) (k : ℕ) (S : Set (ℤ × ℤ)),
      S ∈ {ξ₀ | HasContigIntervalIn (horizLineMap 0 y) k n ξ₀} ↔
      S ∩ {z | z.2 = y} ∈ {ξ₀ | HasContigIntervalIn (horizLineMap 0 y) k n ξ₀} := by
    intro y k S; simp only [Set.mem_ofPred_eq, hasContigIntervalIn_def]
    exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun l hl ↦ ⟨h l hl, by rw [horizLineMap_def]; rfl⟩⟩,
      fun ⟨i, hi, h⟩ ↦ ⟨i, hi, fun l hl ↦ (h l hl).1⟩⟩
  rw [show eventB1Row n j =
      {ξ₀ | HasContigIntervalIn (horizLineMap 0 ((yRow1 n j + 1 : ℕ) : ℤ)) 3 n ξ₀} ∩
      {ξ₀ | HasContigIntervalIn (horizLineMap 0 (yRow1 n j : ℤ)) 2 n ξ₀} from rfl,
    setBernoulli_real_inter_eq_mul_of_restrict Set.univ p hdisj
      (measurableSet_hasContigIntervalIn _ _ _) (measurableSet_hasContigIntervalIn _ _ _)
      (hdep _ 3) (hdep _ 2)]
  have h1 := hasContigIntervalIn_prob_ge (k := 3) (by decide) hn
    ((horizLineMap_injective 0 ((yRow1 n j + 1 : ℕ) : ℤ)).injOn) p
  have h2 := hasContigIntervalIn_prob_ge (k := 2) (by decide) (by omega : 2 ≤ n)
    ((horizLineMap_injective 0 (yRow1 n j : ℤ)).injOn) p
  rw [show (4 : ℝ) * ((3 : ℕ) : ℝ) = 12 by norm_num] at h1
  rw [show (4 : ℝ) * ((2 : ℕ) : ℝ) = 8 by norm_num] at h2
  exact mul_le_mul h1 h2
    (div_nonneg (le_min (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (unitInterval.nonneg p) 2)) zero_le_one) (by norm_num))
    measureReal_nonneg

private lemma eventB1_prob_ge {n : ℕ} (hn : 3 ≤ n) (p : unitInterval) :
    1 - Real.exp (-((m1 n : ℝ) *
      ((min ((n : ℝ) * (p : ℝ) ^ 3) 1 / 12) * (min ((n : ℝ) * (p : ℝ) ^ 2) 1 / 8)))) ≤
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB1 n) := by
  let q1 : ℝ := (min ((n : ℝ) * (p : ℝ) ^ 3) 1 / 12) * (min ((n : ℝ) * (p : ℝ) ^ 2) 1 / 8)
  have hmE : MeasurableSet (eventB1 n) :=
    (Finset.range (m1 n)).measurableSet_biUnion fun j _ ↦ measurableSet_eventB1Row n j
  rw [show (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB1 n) =
      1 - (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB1 n)ᶜ by
    rw [probReal_compl_eq_one_sub hmE]; ring]
  refine sub_le_sub_left ?_ 1
  have hcompl : (eventB1 n)ᶜ = ⋂ j ∈ Finset.range (m1 n), (eventB1Row n j)ᶜ := by
    ext ξ₀; simp [eventB1]
  let strip : ℕ → Set (ℤ × ℤ) := fun j ↦
    {z | z.2 = (yRow1 n j : ℤ) ∨ z.2 = ((yRow1 n j + 1 : ℕ) : ℤ)}
  have hdisj : (Finset.range (m1 n) : Set ℕ).PairwiseDisjoint strip := by
    intro a _ b _ hab; rw [Function.onFun, Set.disjoint_left]; intro z ha hb
    dsimp only [strip, yRow1, Set.mem_ofPred_eq] at ha hb; omega
  have hdepC : ∀ j ∈ Finset.range (m1 n), ∀ S : Set (ℤ × ℤ),
      S ∈ (eventB1Row n j)ᶜ ↔ S ∩ strip j ∈ (eventB1Row n j)ᶜ := by
    intro j _ S; refine not_congr ?_
    simp only [eventB1Row, Set.mem_ofPred_eq, hasContigIntervalIn_def]
    exact ⟨fun ⟨⟨i1, hi1, h1⟩, ⟨i2, hi2, h2⟩⟩ ↦
        ⟨⟨i1, hi1, fun l hl ↦ ⟨h1 l hl, Or.inr (by rw [horizLineMap_def])⟩⟩,
         ⟨i2, hi2, fun l hl ↦ ⟨h2 l hl, Or.inl (by rw [horizLineMap_def])⟩⟩⟩,
      fun ⟨⟨i1, hi1, h1⟩, ⟨i2, hi2, h2⟩⟩ ↦
        ⟨⟨i1, hi1, fun l hl ↦ (h1 l hl).1⟩, ⟨i2, hi2, fun l hl ↦ (h2 l hl).1⟩⟩⟩
  rw [hcompl, setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p
    (Finset.range (m1 n)) hdisj (fun j _ ↦ (measurableSet_eventB1Row n j).compl) hdepC]
  have hfac : ∀ j ∈ Finset.range (m1 n),
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB1Row n j)ᶜ ≤ 1 - q1 := fun j _ ↦ by
    rw [probReal_compl_eq_one_sub (measurableSet_eventB1Row n j)]
    exact sub_le_sub_left (eventB1Row_prob_ge hn p) 1
  have h1q_nn : 0 ≤ 1 - q1 := by
    have hq1_le : q1 ≤ (1 / 12 : ℝ) * (1 / 8 : ℝ) :=
      mul_le_mul (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
        (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
        (div_nonneg (le_min (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (unitInterval.nonneg p) 2)) zero_le_one) (by norm_num)) (by norm_num)
    linarith
  calc
    ∏ j ∈ Finset.range (m1 n), (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB1Row n j)ᶜ
      ≤ ∏ _j ∈ Finset.range (m1 n), (1 - q1) := by gcongr with j hj; exact hfac j hj
    _ = (1 - q1) ^ (m1 n) := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ (Real.exp (-q1)) ^ (m1 n) := pow_le_pow_left₀ h1q_nn (Real.one_sub_le_exp_neg q1) _
    _ = Real.exp (-((m1 n : ℝ) * q1)) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-! #### Stage 2 ($B_2$) and Stage 3 ($B_3$) -/

private def eventB2Site (n j k : ℕ) : Set (Set (ℤ × ℤ)) :=
  {ξ₀ | ((xCol2 n k : ℤ), ((yRow1 n j - 1 : ℕ) : ℤ)) ∈ ξ₀}

private noncomputable def eventB2Exact (n j : ℕ) (S : Finset ℕ) : Set (Set (ℤ × ℤ)) :=
  filterExact (Finset.range (m2 n)) (eventB2Site n j) S

private def eventB3Pair (n k i : ℕ) : Set (Set (ℤ × ℤ)) :=
  {ξ₀ | (((xCol2 n k : ℤ) - 1), ((yRow3 i + 1 : ℕ) : ℤ)) ∈ ξ₀ ∧
    (((xCol2 n k : ℤ) - 2), (yRow3 i : ℤ)) ∈ ξ₀}

private def eventB3Row (n : ℕ) (S : Finset ℕ) (i : ℕ) : Set (Set (ℤ × ℤ)) :=
  ⋃ k ∈ S, eventB3Pair n k i

private noncomputable def eventB3Exact (n : ℕ) (S T : Finset ℕ) : Set (Set (ℤ × ℤ)) :=
  filterExact (Finset.range (m3 n)) (eventB3Row n S) T

private lemma measurableSet_eventB3Row (n : ℕ) (S : Finset ℕ) (i : ℕ) :
    MeasurableSet (eventB3Row n S i) :=
  S.measurableSet_biUnion fun _ _ ↦ (measurableSet_mem _).inter (measurableSet_mem _)

private lemma eventB2Exact_dependsOn_quadB2 {n j : ℕ} (hj : j < m1 n) {S : Finset ℕ}
    (hS : S ⊆ Finset.range (m2 n)) (A : Set (ℤ × ℤ)) :
    A ∈ eventB2Exact n j S ↔ A ∩ quadB2 n ∈ eventB2Exact n j S := by
  refine filterExact_dependsOn (fun k hk U ↦ ?_) hS A
  have hk' := Finset.mem_range.mp hk
  have hq : ((xCol2 n k : ℤ), ((yRow1 n j - 1 : ℕ) : ℤ)) ∈ quadB2 n := by
    dsimp only [quadB2, xCol2, m2, yRow1, m1, Set.mem_ofPred_eq] at hk' hj ⊢; omega
  exact ⟨fun h ↦ ⟨h, hq⟩, fun h ↦ h.1⟩

private lemma eventB3Exact_dependsOn_quadB3 {n : ℕ} {S T : Finset ℕ}
    (hS : S ⊆ Finset.range (m2 n)) (hT : T ⊆ Finset.range (m3 n)) (A : Set (ℤ × ℤ)) :
    A ∈ eventB3Exact n S T ↔ A ∩ quadB3 n ∈ eventB3Exact n S T := by
  refine filterExact_dependsOn (fun i hi U ↦ ?_) hT A
  have hi' := Finset.mem_range.mp hi
  simp only [eventB3Row, eventB3Pair, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_inter_iff]
  refine exists_congr fun k ↦ exists_congr fun hk ↦ ?_
  have hk' := Finset.mem_range.mp (hS hk)
  have hq1 : (((xCol2 n k : ℤ) - 1), ((yRow3 i + 1 : ℕ) : ℤ)) ∈ quadB3 n := by
    dsimp only [quadB3, xCol2, m2, yRow3, m3, Set.mem_ofPred_eq] at hk' hi' ⊢; omega
  have hq2 : (((xCol2 n k : ℤ) - 2), (yRow3 i : ℤ)) ∈ quadB3 n := by
    dsimp only [quadB3, xCol2, m2, yRow3, m3, Set.mem_ofPred_eq] at hk' hi' ⊢; omega
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hq1⟩, ⟨h2, hq2⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2.1⟩⟩

private lemma sum_prob_eventB2Exact_ge {n j M1 : ℕ} (hm2 : 0 < m2 n)
    {p : unitInterval} (hp : 0 < (p : ℝ))
    (hM1 : (M1 : ℝ) ≤ (m2 n : ℝ) * (p : ℝ) / 2) :
    1 - 4 / ((m2 n : ℝ) * (p : ℝ)) ≤
      ∑ S ∈ (Finset.range (m2 n)).powerset.filter (fun S ↦ M1 ≤ #S),
        (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB2Exact n j S) := by
  have h := sum_prob_filterExact_ge (s := Finset.range (m2 n))
    (V := fun k ↦ ({((xCol2 n k : ℤ), ((yRow1 n j - 1 : ℕ) : ℤ))} : Set (ℤ × ℤ)))
    (E := eventB2Site n j) (M := M1) (p := p) (q := (p : ℝ))
    (fun a _ b _ hab ↦ by
      rw [Function.onFun, Set.disjoint_singleton]
      intro h; injection h with h1 _; dsimp only [xCol2] at h1; omega)
    (fun k _ ↦ measurableSet_mem _)
    (fun k _ A ↦ by simp [eventB2Site])
    hp (by rwa [Finset.card_range])
    (fun k _ ↦ by
      have h1 := setBernoulli_real_subset_finset (u := Set.univ) p
        (B := {((xCol2 n k : ℤ), ((yRow1 n j - 1 : ℕ) : ℤ))}) (Set.subset_univ _)
      have hset : {A : Set (ℤ × ℤ) |
          (({((xCol2 n k : ℤ), ((yRow1 n j - 1 : ℕ) : ℤ))} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ A} =
          eventB2Site n j k := by ext A; simp [eventB2Site]
      rw [hset, Finset.card_singleton, pow_one] at h1; exact h1.symm.le)
    (by rwa [Finset.card_range])
  rwa [Finset.card_range] at h

private lemma eventB3Row_prob_ge {n i : ℕ} {S : Finset ℕ} (p : unitInterval) :
    min ((#S : ℝ) * (p : ℝ) ^ 2) 1 / 2 ≤
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB3Row n S i) := by
  rw [show (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB3Row n S i) =
      1 - (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB3Row n S i)ᶜ by
    rw [probReal_compl_eq_one_sub (measurableSet_eventB3Row n S i)]; ring]
  have hcompl : (eventB3Row n S i)ᶜ = ⋂ k ∈ S, (eventB3Pair n k i)ᶜ := by
    ext ξ₀; simp [eventB3Row]
  let V : ℕ → Set (ℤ × ℤ) := fun k ↦
    {(((xCol2 n k : ℤ) - 1), ((yRow3 i + 1 : ℕ) : ℤ)), (((xCol2 n k : ℤ) - 2), (yRow3 i : ℤ))}
  have hdisj : (S : Set ℕ).PairwiseDisjoint V := by
    intro a _ b _ hab; rw [Function.onFun, Set.disjoint_left]; intro z ha hb
    simp only [V, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with h | h <;>
      (injection h with h1 h2; dsimp only [xCol2, yRow3] at h1 h2; omega)
  rw [hcompl, setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p S hdisj
    (A := fun k ↦ (eventB3Pair n k i)ᶜ)
    (fun k _ ↦ ((measurableSet_mem _).inter (measurableSet_mem _)).compl)
    (fun k _ A ↦ not_congr (by simp [eventB3Pair, V]))]
  have hpair_prob : ∀ k ∈ S,
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB3Pair n k i) = (p : ℝ) ^ 2 := fun k _ ↦ by
    let B : Finset (ℤ × ℤ) :=
      {(((xCol2 n k : ℤ) - 1), ((yRow3 i + 1 : ℕ) : ℤ)), (((xCol2 n k : ℤ) - 2), (yRow3 i : ℤ))}
    have hcardB : #B = 2 := Finset.card_pair (by intro h; injection h with _ h2; omega)
    have hset : eventB3Pair n k i = {A : Set (ℤ × ℤ) | (B : Set (ℤ × ℤ)) ⊆ A} := by
      ext A; simp [eventB3Pair, B, Set.insert_subset_iff]
    rw [hset, setBernoulli_real_subset_finset p (Set.subset_univ _), hcardB]
  have hprod : ∏ k ∈ S, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB3Pair n k i)ᶜ =
      (1 - (p : ℝ) ^ 2) ^ #S := by
    calc
      ∏ k ∈ S, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB3Pair n k i)ᶜ
        = ∏ _k ∈ S, (1 - (p : ℝ) ^ 2) :=
          Finset.prod_congr rfl fun k hk ↦ by
            rw [probReal_compl_eq_one_sub (s := eventB3Pair n k i)
                ((measurableSet_mem _).inter (measurableSet_mem _)),
              hpair_prob k hk]
      _ = (1 - (p : ℝ) ^ 2) ^ #S := Finset.prod_const _
  rw [hprod]
  have h1p2 : 0 ≤ 1 - (p : ℝ) ^ 2 := by
    have := unitInterval.le_one p; have := unitInterval.nonneg p; nlinarith
  have hexp_le : (1 - (p : ℝ) ^ 2) ^ #S ≤ Real.exp (-((#S : ℝ) * (p : ℝ) ^ 2)) := by
    calc (1 - (p : ℝ) ^ 2) ^ #S ≤ (Real.exp (-((p : ℝ) ^ 2))) ^ #S :=
        pow_le_pow_left₀ h1p2 (Real.one_sub_le_exp_neg _) #S
      _ = Real.exp (-((#S : ℝ) * (p : ℝ) ^ 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hhalf := one_sub_exp_neg_ge_half_min (mul_nonneg (Nat.cast_nonneg #S) (sq_nonneg (p : ℝ)))
  linarith

private lemma sum_prob_eventB3Exact_ge {n M1 M2 : ℕ} {S : Finset ℕ} (hm3 : 0 < m3 n)
    (hM1_S : M1 ≤ #S) {p : unitInterval}
    {q3 : ℝ} (hq3_eq : q3 = min ((M1 : ℝ) * (p : ℝ) ^ 2) 1 / 2) (hq3_pos : 0 < q3)
    (hM2 : (M2 : ℝ) ≤ (m3 n : ℝ) * q3 / 2) :
    1 - 4 / ((m3 n : ℝ) * q3) ≤
      ∑ T ∈ (Finset.range (m3 n)).powerset.filter (fun T ↦ M2 ≤ #T),
        (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB3Exact n S T) := by
  let strip3 : ℕ → Set (ℤ × ℤ) := fun i ↦
    {z | z.2 = (yRow3 i : ℤ) ∨ z.2 = ((yRow3 i + 1 : ℕ) : ℤ)}
  have h := sum_prob_filterExact_ge (s := Finset.range (m3 n)) (V := strip3)
    (E := eventB3Row n S) (M := M2) (p := p) (q := q3)
    (fun a _ b _ hab ↦ by
      rw [Function.onFun, Set.disjoint_left]; intro z ha hb
      dsimp only [strip3, yRow3, Set.mem_ofPred_eq] at ha hb; omega)
    (fun i _ ↦ measurableSet_eventB3Row n S i)
    (fun i _ A ↦ by
      simp only [eventB3Row, eventB3Pair, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_inter_iff]
      refine exists_congr fun k ↦ exists_congr fun _ ↦ ?_
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, Or.inr rfl⟩, ⟨h2, Or.inl rfl⟩⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2.1⟩⟩)
    hq3_pos (by rwa [Finset.card_range])
    (fun i _ ↦ by
      have hmono : q3 ≤ min ((#S : ℝ) * (p : ℝ) ^ 2) 1 / 2 := by
        rw [hq3_eq]
        exact div_le_div_of_nonneg_right
          (min_le_min_right 1 (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hM1_S) (sq_nonneg _)))
          (by norm_num)
      exact hmono.trans (eventB3Row_prob_ge p))
    (by rwa [Finset.card_range])
  rwa [Finset.card_range] at h

/-! #### Stage 4 ($B_4$) -/

private def eventB4Row (n i : ℕ) : Set (Set (ℤ × ℤ)) :=
  {ξ₀ | HasContigIntervalIn (horizLineMap 0 ((yRow3 i + 2 : ℕ) : ℤ)) 2 n ξ₀}

private def eventB4 (n : ℕ) (T : Finset ℕ) : Set (Set (ℤ × ℤ)) :=
  ⋃ i ∈ T, eventB4Row n i

private lemma measurableSet_eventB4 (n : ℕ) (T : Finset ℕ) : MeasurableSet (eventB4 n T) :=
  T.measurableSet_biUnion fun _ _ ↦ measurableSet_hasContigIntervalIn _ _ _

private lemma eventB4_dependsOn_quadB4 {n : ℕ} {T : Finset ℕ} (hT : T ⊆ Finset.range (m3 n))
    (A : Set (ℤ × ℤ)) : A ∈ eventB4 n T ↔ A ∩ quadB4 n ∈ eventB4 n T := by
  simp only [eventB4, eventB4Row, Set.mem_iUnion, Set.mem_ofPred_eq, hasContigIntervalIn_def]
  refine exists_congr fun i ↦ exists_congr fun hi ↦ ?_
  have hi' := Finset.mem_range.mp (hT hi)
  have hy_hi : yRow3 i + 2 < n := by dsimp only [yRow3, m3] at hi' ⊢; omega
  exact ⟨fun ⟨x₀, hx₀, h⟩ ↦ ⟨x₀, hx₀, fun l hl ↦ ⟨h l hl, by
      rw [horizLineMap_def]; dsimp only [quadB4, Set.mem_ofPred_eq]; omega⟩⟩,
    fun ⟨x₀, hx₀, h⟩ ↦ ⟨x₀, hx₀, fun l hl ↦ (h l hl).1⟩⟩

private lemma eventB4_prob_ge {n M2 : ℕ} {T : Finset ℕ} (hn : 2 ≤ n) (hM2_T : M2 ≤ #T)
    (p : unitInterval) :
    1 - Real.exp (-((M2 : ℝ) * (min ((n : ℝ) * (p : ℝ) ^ 2) 1 / 8))) ≤
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB4 n T) := by
  let q4 : ℝ := min ((n : ℝ) * (p : ℝ) ^ 2) 1 / 8
  rw [show (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB4 n T) =
      1 - (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB4 n T)ᶜ by
    rw [probReal_compl_eq_one_sub (measurableSet_eventB4 n T)]; ring]
  refine sub_le_sub_left ?_ 1
  have hcompl : (eventB4 n T)ᶜ = ⋂ i ∈ T, (eventB4Row n i)ᶜ := by ext ξ₀; simp [eventB4]
  let rowSet : ℕ → Set (ℤ × ℤ) := fun i ↦ {z | z.2 = ((yRow3 i + 2 : ℕ) : ℤ)}
  have hdisj : (T : Set ℕ).PairwiseDisjoint rowSet := by
    intro a _ b _ hab; rw [Function.onFun, Set.disjoint_left]; intro z ha hb
    dsimp only [rowSet, yRow3, Set.mem_ofPred_eq] at ha hb; omega
  have hdep : ∀ i ∈ T, ∀ A : Set (ℤ × ℤ),
      A ∈ (eventB4Row n i)ᶜ ↔ A ∩ rowSet i ∈ (eventB4Row n i)ᶜ := fun i _ A ↦ not_congr <| by
    simp only [eventB4Row, Set.mem_ofPred_eq, hasContigIntervalIn_def]
    exact ⟨fun ⟨x₀, hx₀, h⟩ ↦ ⟨x₀, hx₀, fun l hl ↦ ⟨h l hl, by rw [horizLineMap_def]; rfl⟩⟩,
      fun ⟨x₀, hx₀, h⟩ ↦ ⟨x₀, hx₀, fun l hl ↦ (h l hl).1⟩⟩
  rw [hcompl, setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p T hdisj
    (A := fun i ↦ (eventB4Row n i)ᶜ)
    (fun i _ ↦ (measurableSet_hasContigIntervalIn _ _ _).compl) hdep]
  have hfac : ∀ i ∈ T, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB4Row n i)ᶜ ≤ 1 - q4 := by
    intro i _
    rw [probReal_compl_eq_one_sub (s := eventB4Row n i) (measurableSet_hasContigIntervalIn _ _ _)]
    have hge := hasContigIntervalIn_prob_ge (k := 2) (by decide) hn
      ((horizLineMap_injective 0 ((yRow3 i + 2 : ℕ) : ℤ)).injOn) p
    rw [show (4 : ℝ) * ((2 : ℕ) : ℝ) = 8 by norm_num] at hge
    exact sub_le_sub_left hge 1
  have hq4_nn : 0 ≤ q4 := div_nonneg (le_min (mul_nonneg (Nat.cast_nonneg _)
    (sq_nonneg (p : ℝ))) zero_le_one) (by norm_num)
  have h1q4_nn : 0 ≤ 1 - q4 := by
    have : q4 ≤ 1 / 8 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  calc
    ∏ i ∈ T, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB4Row n i)ᶜ
      ≤ ∏ _i ∈ T, (1 - q4) := by gcongr with i hi; exact hfac i hi
    _ = (1 - q4) ^ #T := Finset.prod_const _
    _ ≤ (Real.exp (-q4)) ^ #T := pow_le_pow_left₀ h1q4_nn (Real.one_sub_le_exp_neg q4) #T
    _ = Real.exp (-((#T : ℝ) * q4)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-((M2 : ℝ) * q4)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hM2_T) hq4_nn))

/-! #### Four-stage gluing across disjoint quadrants $B_1, B_2, B_3, B_4$ -/

private noncomputable def eventGood223 (n M1 M2 : ℕ) : Set (Set (ℤ × ℤ)) :=
  ⋃ j ∈ Finset.range (m1 n),
    ⋃ S ∈ (Finset.range (m2 n)).powerset.filter (fun S ↦ M1 ≤ #S),
      ⋃ T ∈ (Finset.range (m3 n)).powerset.filter (fun T ↦ M2 ≤ #T),
        eventB1First n j ∩ eventB2Exact n j S ∩ eventB3Exact n S T ∩ eventB4 n T

private lemma eventGood223_subset_isBoxSpannedAt {ρ n M1 M2 : ℕ} (hρ : 3 ≤ ρ) :
    eventGood223 n M1 M2 ⊆ {ξ₀ | IsBoxSpannedAt example223ZeroSet ρ (2 * n) (12 * n) ξ₀} := by
  classical
  intro ξ₀ hξ
  simp only [eventGood223, Set.mem_iUnion, Finset.mem_range, Finset.mem_filter,
    Finset.mem_powerset, Set.mem_inter_iff] at hξ
  obtain ⟨j, hj, S, ⟨hS, _⟩, T, ⟨hT, _⟩, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩ := hξ
  simp only [eventB4, Set.mem_iUnion] at h4
  obtain ⟨i, hiT, hB4⟩ := h4
  have hi_lt : i < m3 n := Finset.mem_range.mp (hT hiT)
  have hi_active : ξ₀ ∈ eventB3Row n S i := by
    rw [eventB3Exact, filterExact_eq_inter hT] at h3
    exact Set.mem_iInter₂.mp h3.1 i hiT
  simp only [eventB3Row, Set.mem_iUnion] at hi_active
  obtain ⟨k, hkS, hB3⟩ := hi_active
  have hk_lt : k < m2 n := Finset.mem_range.mp (hS hkS)
  have hB2 : ((xCol2 n k : ℤ), ((yRow1 n j - 1 : ℕ) : ℤ)) ∈ ξ₀ := by
    rw [eventB2Exact, filterExact_eq_inter hS] at h2
    exact Set.mem_iInter₂.mp h2.1 k hkS
  refine isBoxSpannedAt_example223_of_quadrant_witness hρ (y₀ := yRow1 n j) (x₁ := xCol2 n k)
    (y₁ := yRow3 i) (by dsimp only [yRow1]; omega) (by dsimp only [yRow1, m1] at hj ⊢; omega)
    (by dsimp only [xCol2]; omega) (by dsimp only [xCol2, m2] at hk_lt ⊢; omega)
    (by dsimp only [yRow3, m3] at hi_lt ⊢; omega) h1.1.1 h1.1.2 hB2 hB3.1 hB3.2 hB4

private lemma prob_eventGood223_ge {n M1 M2 : ℕ} {p : unitInterval} {p1 p2 p3 p4 : ℝ}
    (hp2_nn : 0 ≤ p2) (hp3_nn : 0 ≤ p3) (hp4_nn : 0 ≤ p4)
    (h1 : p1 ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB1 n))
    (h2 : ∀ j < m1 n, p2 ≤
      ∑ S ∈ (Finset.range (m2 n)).powerset.filter (fun S ↦ M1 ≤ #S),
        (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB2Exact n j S))
    (h3 : ∀ S ∈ (Finset.range (m2 n)).powerset.filter (fun S ↦ M1 ≤ #S), p3 ≤
      ∑ T ∈ (Finset.range (m3 n)).powerset.filter (fun T ↦ M2 ≤ #T),
        (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB3Exact n S T))
    (h4 : ∀ T ∈ (Finset.range (m3 n)).powerset.filter (fun T ↦ M2 ≤ #T), p4 ≤
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventB4 n T)) :
    p1 * p2 * p3 * p4 ≤ (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (eventGood223 n M1 M2) := by
  classical
  let μ := setBer((Set.univ : Set (ℤ × ℤ)), p)
  let I2 := (Finset.range (m2 n)).powerset.filter (fun S ↦ M1 ≤ #S)
  let I3 := (Finset.range (m3 n)).powerset.filter (fun T ↦ M2 ≤ #T)
  have hmCell : ∀ j S T, S ∈ I2 → T ∈ I3 → MeasurableSet
      (eventB1First n j ∩ eventB2Exact n j S ∩ eventB3Exact n S T ∩ eventB4 n T) := by
    intro j S T hS hT
    exact (((measurableSet_eventB1First n j).inter
      (measurableSet_filterExact (fun _ _ ↦ measurableSet_mem _)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1))).inter
      (measurableSet_filterExact (fun i _ ↦ measurableSet_eventB3Row n S i)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1))).inter (measurableSet_eventB4 n T)
  have hprod4 : ∀ j < m1 n, ∀ S ∈ I2, ∀ T ∈ I3,
      μ.real (eventB1First n j ∩ eventB2Exact n j S ∩ eventB3Exact n S T ∩ eventB4 n T) =
      μ.real (eventB1First n j) * μ.real (eventB2Exact n j S) *
        μ.real (eventB3Exact n S T) * μ.real (eventB4 n T) := by
    intro j hj S hS T hT
    have hSsub : S ⊆ Finset.range (m2 n) := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hTsub : T ⊆ Finset.range (m3 n) := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    let Q : Fin 4 → Set (ℤ × ℤ) := ![quadB1 n, quadB2 n, quadB3 n, quadB4 n]
    let A : Fin 4 → Set (Set (ℤ × ℤ)) :=
      ![eventB1First n j, eventB2Exact n j S, eventB3Exact n S T, eventB4 n T]
    have hQdisj : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint Q := by
      intro a _ b _ hab; rw [Function.onFun, Set.disjoint_left]; intro z ha hb
      fin_cases a <;> fin_cases b <;> (try exact hab rfl) <;>
        (simp [Q, quadB1, quadB2, quadB3, quadB4] at ha hb; omega)
    have hmA : ∀ r ∈ (Finset.univ : Finset (Fin 4)), MeasurableSet (A r) := by
      intro r _; fin_cases r
      · exact measurableSet_eventB1First n j
      · exact measurableSet_filterExact (fun _ _ ↦ measurableSet_mem _) hSsub
      · exact measurableSet_filterExact (fun i _ ↦ measurableSet_eventB3Row n S i) hTsub
      · exact measurableSet_eventB4 n T
    have hdepA : ∀ r ∈ (Finset.univ : Finset (Fin 4)), ∀ U : Set (ℤ × ℤ),
        U ∈ A r ↔ U ∩ Q r ∈ A r := by
      intro r _ U; fin_cases r
      · exact eventB1First_dependsOn_quadB1 hj U
      · exact eventB2Exact_dependsOn_quadB2 hj hSsub U
      · exact eventB3Exact_dependsOn_quadB3 hSsub hTsub U
      · exact eventB4_dependsOn_quadB4 hTsub U
    have hinter : eventB1First n j ∩ eventB2Exact n j S ∩ eventB3Exact n S T ∩ eventB4 n T =
        ⋂ r ∈ (Finset.univ : Finset (Fin 4)), A r := by
      ext ξ₀
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_univ, forall_const]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ r; fin_cases r <;> simpa [A]
      · intro h; exact ⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩
    rw [hinter, setBernoulli_real_biInter_eq_prod_of_pairwise_disjoint Set.univ p
      Finset.univ hQdisj hmA hdepA]
    simp only [Fin.prod_univ_four, A, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_assoc]
    rfl
  have hinner3 : ∀ j < m1 n, ∀ S ∈ I2,
      μ.real (eventB1First n j) * μ.real (eventB2Exact n j S) * p3 * p4 ≤
      μ.real (⋃ T ∈ I3,
        eventB1First n j ∩ eventB2Exact n j S ∩ eventB3Exact n S T ∩ eventB4 n T) := by
    intro j hj S hS
    rw [measureReal_biUnion_finset
      (fun T1 _ T2 _ hne ↦ by
        rw [Function.onFun, Set.disjoint_left]
        intro ξ₀ ha hb; exact hne (ha.1.2.symm.trans hb.1.2))
      (fun T hT ↦ hmCell j S T hS hT) (fun _ _ ↦ measure_ne_top _ _)]
    calc
      μ.real (eventB1First n j) * μ.real (eventB2Exact n j S) * p3 * p4
        ≤ μ.real (eventB1First n j) * μ.real (eventB2Exact n j S) *
            (∑ T ∈ I3, μ.real (eventB3Exact n S T)) * p4 := by gcongr; exact h3 S hS
      _ = ∑ T ∈ I3, μ.real (eventB1First n j) * μ.real (eventB2Exact n j S) *
            μ.real (eventB3Exact n S T) * p4 := by rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ T ∈ I3, μ.real (eventB1First n j) * μ.real (eventB2Exact n j S) *
            μ.real (eventB3Exact n S T) * μ.real (eventB4 n T) :=
          Finset.sum_le_sum fun T hT ↦ mul_le_mul_of_nonneg_left (h4 T hT)
            (mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg)
      _ = ∑ T ∈ I3, μ.real (eventB1First n j ∩ eventB2Exact n j S ∩
            eventB3Exact n S T ∩ eventB4 n T) :=
          Finset.sum_congr rfl fun T hT ↦ (hprod4 j hj S hS T hT).symm
  have hinner2 : ∀ j < m1 n,
      μ.real (eventB1First n j) * p2 * p3 * p4 ≤
      μ.real (⋃ S ∈ I2, ⋃ T ∈ I3,
        eventB1First n j ∩ eventB2Exact n j S ∩ eventB3Exact n S T ∩ eventB4 n T) := by
    intro j hj
    rw [measureReal_biUnion_finset
      (fun S1 _ S2 _ hne ↦ by
        rw [Function.onFun, Set.disjoint_left]; intro ξ₀ ha hb
        simp only [Set.mem_iUnion, Set.mem_inter_iff] at ha hb
        obtain ⟨_, _, ⟨⟨_, hS1⟩, _⟩, _⟩ := ha; obtain ⟨_, _, ⟨⟨_, hS2⟩, _⟩, _⟩ := hb
        exact hne (hS1.symm.trans hS2))
      (fun S hS ↦ I3.measurableSet_biUnion fun T hT ↦ hmCell j S T hS hT)
      (fun _ _ ↦ measure_ne_top _ _)]
    calc
      μ.real (eventB1First n j) * p2 * p3 * p4
        ≤ μ.real (eventB1First n j) * (∑ S ∈ I2, μ.real (eventB2Exact n j S)) * p3 * p4 := by
          gcongr; exact h2 j hj
      _ = ∑ S ∈ I2, μ.real (eventB1First n j) * μ.real (eventB2Exact n j S) * p3 * p4 := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      _ ≤ ∑ S ∈ I2, μ.real (⋃ T ∈ I3,
            eventB1First n j ∩ eventB2Exact n j S ∩ eventB3Exact n S T ∩ eventB4 n T) :=
          Finset.sum_le_sum fun S hS ↦ hinner3 j hj S hS
  have hB1_sum : μ.real (eventB1 n) =
      ∑ j ∈ Finset.range (m1 n), μ.real (eventB1First n j) := by
    rw [eventB1_eq_biUnion_first n, measureReal_biUnion_finset (pairwiseDisjoint_eventB1First n)
      (fun j _ ↦ measurableSet_eventB1First n j) (fun _ _ ↦ measure_ne_top _ _)]
  change p1 * p2 * p3 * p4 ≤ μ.real (eventGood223 n M1 M2)
  rw [show eventGood223 n M1 M2 = ⋃ j ∈ Finset.range (m1 n), ⋃ S ∈ I2, ⋃ T ∈ I3,
      eventB1First n j ∩ eventB2Exact n j S ∩ eventB3Exact n S T ∩ eventB4 n T from rfl,
    measureReal_biUnion_finset
      (fun j1 hj1 j2 hj2 hne ↦ by
        rw [Function.onFun, Set.disjoint_left]; intro ξ₀ ha hb
        simp only [Set.mem_iUnion, Set.mem_inter_iff] at ha hb
        obtain ⟨_, _, _, _, ⟨⟨h1a, _⟩, _⟩, _⟩ := ha; obtain ⟨_, _, _, _, ⟨⟨h1b, _⟩, _⟩, _⟩ := hb
        exact Set.disjoint_left.mp (pairwiseDisjoint_eventB1First n hj1 hj2 hne) h1a h1b)
      (fun j _ ↦ I2.measurableSet_biUnion fun S hS ↦
        I3.measurableSet_biUnion fun T hT ↦ hmCell j S T hS hT)
      (fun _ _ ↦ measure_ne_top _ _)]
  calc
    p1 * p2 * p3 * p4
      ≤ (∑ j ∈ Finset.range (m1 n), μ.real (eventB1First n j)) * p2 * p3 * p4 := by
        rw [← hB1_sum]; gcongr
    _ = ∑ j ∈ Finset.range (m1 n), μ.real (eventB1First n j) * p2 * p3 * p4 := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    _ ≤ ∑ j ∈ Finset.range (m1 n), μ.real (⋃ S ∈ I2, ⋃ T ∈ I3,
          eventB1First n j ∩ eventB2Exact n j S ∩ eventB3Exact n S T ∩ eventB4 n T) :=
        Finset.sum_le_sum fun j hj ↦ hinner2 j (Finset.mem_range.mp hj)

end QuadrantEvents

/-! ### 4. Asymptotic limits and `\label{prop-223}` -/

section Prop223

private lemma tendsto_min_atTop {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l atTop) (hg : Tendsto g l atTop) :
    Tendsto (fun x ↦ min (f x) (g x)) l atTop :=
  tendsto_atTop.mpr fun B ↦
    ((hf.eventually_ge_atTop B).and (hg.eventually_ge_atTop B)).mono fun _ ⟨h1, h2⟩ ↦ le_min h1 h2

private lemma withHighProb_isBoxSpannedAt_example223 {ρ : ℕ} (hρ : 3 ≤ ρ)
    {n : unitInterval → ℕ}
    (hn : (fun p : unitInterval ↦ (p : ℝ) ^ (-(5 / 3 : ℝ))) =o[smallProbFilter]
      (fun p ↦ (n p : ℝ))) :
    WithHighProb (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun p ↦ {ξ₀ | IsBoxSpannedAt example223ZeroSet ρ (2 * n p) (12 * n p) ξ₀}) := by
  let X : unitInterval → ℝ := fun p ↦ (n p : ℝ) * (p : ℝ) ^ (5 / 3 : ℝ)
  have hX_top : Tendsto X smallProbFilter atTop :=
    tendsto_mul_rpow_atTop_of_isLittleO_rpow (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) hn
  have hn_top : Tendsto (fun p : unitInterval ↦ (n p : ℝ)) smallProbFilter atTop :=
    tendsto_atTop_of_isLittleO_rpow_neg (by norm_num : (0 : ℝ) < 5 / 3)
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) hn
  have hn_ge8 : ∀ᶠ p in smallProbFilter, 8 ≤ n p := by
    filter_upwards [hn_top.eventually_ge_atTop 8] with p hp; exact_mod_cast hp
  have hm_ge : ∀ᶠ p in smallProbFilter,
      (n p : ℝ) / 4 ≤ (m1 (n p) : ℝ) ∧ (n p : ℝ) / 6 ≤ (m2 (n p) : ℝ) ∧
        (n p : ℝ) / 6 ≤ (m3 (n p) : ℝ) := by
    filter_upwards [hn_ge8] with p hn8
    have h1 : (n p : ℝ) ≤ 4 * (m1 (n p) : ℝ) := by
      exact_mod_cast (by dsimp only [m1]; omega : n p ≤ 4 * m1 (n p))
    have h2 : (n p : ℝ) ≤ 6 * (m2 (n p) : ℝ) := by
      exact_mod_cast (by dsimp only [m2]; omega : n p ≤ 6 * m2 (n p))
    have h3 : (n p : ℝ) ≤ 6 * (m3 (n p) : ℝ) := by
      exact_mod_cast (by dsimp only [m3]; omega : n p ≤ 6 * m3 (n p))
    exact ⟨by linarith, by linarith, by linarith⟩
  have hn3p5_eq : ∀ᶠ p : unitInterval in smallProbFilter,
      (n p : ℝ) ^ 3 * (p : ℝ) ^ 5 = (X p) ^ 3 := by
    filter_upwards [eventually_pos_smallProbFilter] with p hp
    dsimp only [X]
    rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (5 / 3 : ℝ)) 3, ← Real.rpow_mul hp.le]
    norm_num
  have hn2p3_ge : ∀ᶠ p : unitInterval in smallProbFilter,
      (X p) ^ 2 ≤ (n p : ℝ) ^ 2 * (p : ℝ) ^ 3 := by
    filter_upwards [eventually_pos_smallProbFilter] with p hp
    have hp13_le : (p : ℝ) ^ (1 / 3 : ℝ) ≤ 1 :=
      Real.rpow_le_one hp.le (unitInterval.le_one p) (by norm_num)
    have hX2 : (X p) ^ 2 = (n p : ℝ) ^ 2 * (p : ℝ) ^ (10 / 3 : ℝ) := by
      dsimp only [X]
      rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (5 / 3 : ℝ)) 2, ← Real.rpow_mul hp.le]
      norm_num
    have hpow : (p : ℝ) ^ (10 / 3 : ℝ) = (p : ℝ) ^ 3 * (p : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_add hp]; norm_num
    rw [hX2, hpow, ← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (pow_nonneg hp.le 3)) hp13_le
  have hnp_ge : ∀ᶠ p : unitInterval in smallProbFilter, X p ≤ (n p : ℝ) * (p : ℝ) := by
    filter_upwards [eventually_pos_smallProbFilter] with p hp
    have h23_le : (p : ℝ) ^ (2 / 3 : ℝ) ≤ 1 :=
      Real.rpow_le_one hp.le (unitInterval.le_one p) (by norm_num)
    have hpow : (p : ℝ) ^ (5 / 3 : ℝ) = (p : ℝ) * (p : ℝ) ^ (2 / 3 : ℝ) := by
      calc (p : ℝ) ^ (5 / 3 : ℝ) = (p : ℝ) ^ ((1 : ℝ) + 2 / 3) := by norm_num
        _ = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_add hp 1 (2 / 3)
        _ = (p : ℝ) * (p : ℝ) ^ (2 / 3 : ℝ) := by rw [Real.rpow_one]
    dsimp only [X]; rw [hpow, ← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hp.le) h23_le
  let M1 : unitInterval → ℕ := fun p ↦ ⌊(m2 (n p) : ℝ) * (p : ℝ) / 2⌋₊
  let q3 : unitInterval → ℝ := fun p ↦ min ((M1 p : ℝ) * (p : ℝ) ^ 2) 1 / 2
  let M2 : unitInterval → ℕ := fun p ↦ ⌊(m3 (n p) : ℝ) * q3 p / 2⌋₊
  let e1 : unitInterval → ℝ := fun p ↦
    Real.exp (-((m1 (n p) : ℝ) *
      ((min ((n p : ℝ) * (p : ℝ) ^ 3) 1 / 12) * (min ((n p : ℝ) * (p : ℝ) ^ 2) 1 / 8))))
  let e2 : unitInterval → ℝ := fun p ↦ 4 / ((m2 (n p) : ℝ) * (p : ℝ))
  let e3 : unitInterval → ℝ := fun p ↦ 4 / ((m3 (n p) : ℝ) * q3 p)
  let e4 : unitInterval → ℝ := fun p ↦
    Real.exp (-((M2 p : ℝ) * (min ((n p : ℝ) * (p : ℝ) ^ 2) 1 / 8)))
  let Z : unitInterval → ℝ := fun p ↦ min (min ((X p) ^ 3) ((X p) ^ 2)) (n p : ℝ)
  have hZ_top : Tendsto Z smallProbFilter atTop :=
    tendsto_min_atTop (tendsto_min_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hX_top)
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hX_top)) hn_top
  -- Error 1 → 0
  have he1_zero : Tendsto e1 smallProbFilter (nhds 0) := by
    have harg : Tendsto (fun p : unitInterval ↦ (m1 (n p) : ℝ) *
        ((min ((n p : ℝ) * (p : ℝ) ^ 3) 1 / 12) * (min ((n p : ℝ) * (p : ℝ) ^ 2) 1 / 8)))
        smallProbFilter atTop := by
      refine tendsto_atTop_mono' smallProbFilter ?_
        (hZ_top.atTop_div_const (by norm_num : (0 : ℝ) < 384))
      filter_upwards [eventually_pos_smallProbFilter, hm_ge, hn3p5_eq, hn2p3_ge] with
          p hp hmg h35 h23
      have hp1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
      have hnp3_le_np2 : (n p : ℝ) * (p : ℝ) ^ 3 ≤ (n p : ℝ) * (p : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      have hprod_ge : Z p ≤ (n p : ℝ) * (min ((n p : ℝ) * (p : ℝ) ^ 3) 1 *
          min ((n p : ℝ) * (p : ℝ) ^ 2) 1) := by
        rcases le_total ((n p : ℝ) * (p : ℝ) ^ 3) 1 with h3le | h3ge
        · rw [min_eq_left h3le]
          rcases le_total ((n p : ℝ) * (p : ℝ) ^ 2) 1 with h2le | h2ge
          · rw [min_eq_left h2le,
              show (n p : ℝ) * ((n p : ℝ) * (p : ℝ) ^ 3 * ((n p : ℝ) * (p : ℝ) ^ 2)) =
                (X p) ^ 3 by rw [← h35]; ring]
            exact (min_le_left _ _).trans (min_le_left _ _)
          · rw [min_eq_right h2ge, mul_one,
              show (n p : ℝ) * ((n p : ℝ) * (p : ℝ) ^ 3) = (n p : ℝ) ^ 2 * (p : ℝ) ^ 3 by ring]
            exact ((min_le_left _ _).trans (min_le_right _ _)).trans h23
        · rw [min_eq_right h3ge, min_eq_right (h3ge.trans hnp3_le_np2), mul_one, mul_one]
          exact min_le_right _ _
      calc
        Z p / 384 ≤ (n p : ℝ) * (min ((n p : ℝ) * (p : ℝ) ^ 3) 1 *
            min ((n p : ℝ) * (p : ℝ) ^ 2) 1) / 384 :=
          div_le_div_of_nonneg_right hprod_ge (by norm_num)
        _ = ((n p : ℝ) / 4) * ((min ((n p : ℝ) * (p : ℝ) ^ 3) 1 / 12) *
            (min ((n p : ℝ) * (p : ℝ) ^ 2) 1 / 8)) := by ring
        _ ≤ (m1 (n p) : ℝ) * ((min ((n p : ℝ) * (p : ℝ) ^ 3) 1 / 12) *
            (min ((n p : ℝ) * (p : ℝ) ^ 2) 1 / 8)) :=
          mul_le_mul_of_nonneg_right hmg.1 (by positivity)
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp harg)
  -- Error 2 → 0
  have hm2p_top : Tendsto (fun p : unitInterval ↦ (m2 (n p) : ℝ) * (p : ℝ))
      smallProbFilter atTop := by
    refine tendsto_atTop_mono' smallProbFilter ?_
      (hX_top.atTop_div_const (by norm_num : (0 : ℝ) < 6))
    filter_upwards [eventually_pos_smallProbFilter, hm_ge, hnp_ge] with p hp hmg hnp
    calc
      X p / 6 ≤ (n p : ℝ) * (p : ℝ) / 6 := div_le_div_of_nonneg_right hnp (by norm_num)
      _ = ((n p : ℝ) / 6) * (p : ℝ) := by ring
      _ ≤ (m2 (n p) : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hmg.2.1 hp.le
  have he2_zero : Tendsto e2 smallProbFilter (nhds 0) := by
    simpa [e2, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hm2p_top).const_mul (4 : ℝ)
  -- Error 3 → 0
  have hm3q3_ge : ∀ᶠ p : unitInterval in smallProbFilter,
      min ((n p : ℝ) ^ 2 * (p : ℝ) ^ 3 / 288) ((n p : ℝ) / 12) ≤ (m3 (n p) : ℝ) * q3 p := by
    filter_upwards [eventually_pos_smallProbFilter, hm_ge,
      hm2p_top.eventually_ge_atTop 4] with p hp hmg hm2p4
    have hM1_ge : (n p : ℝ) * (p : ℝ) / 24 ≤ (M1 p : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((m2 (n p) : ℝ) * (p : ℝ) / 2)
      have := mul_le_mul_of_nonneg_right hmg.2.1 hp.le
      change (n p : ℝ) * (p : ℝ) / 24 ≤ (⌊(m2 (n p) : ℝ) * (p : ℝ) / 2⌋₊ : ℝ); linarith
    have hq3_ge : min ((n p : ℝ) * (p : ℝ) ^ 3 / 24) 1 / 2 ≤ q3 p := by
      dsimp only [q3]
      refine div_le_div_of_nonneg_right (min_le_min_right 1 ?_) (by norm_num)
      have := mul_le_mul_of_nonneg_right hM1_ge (sq_nonneg (p : ℝ)); linarith
    have hmul := mul_le_mul hmg.2.2 hq3_ge
      (div_nonneg (le_min (by positivity) zero_le_one) (by norm_num)) (Nat.cast_nonneg _)
    refine le_trans ?_ hmul
    rcases le_total ((n p : ℝ) * (p : ℝ) ^ 3 / 24) 1 with hle | hge
    · rw [min_eq_left hle, show (n p : ℝ) / 6 * ((n p : ℝ) * (p : ℝ) ^ 3 / 24 / 2) =
          (n p : ℝ) ^ 2 * (p : ℝ) ^ 3 / 288 by ring]
      exact min_le_left _ _
    · rw [min_eq_right hge, show (n p : ℝ) / 6 * (1 / 2) = (n p : ℝ) / 12 by ring]
      exact min_le_right _ _
  have hm3q3_top : Tendsto (fun p : unitInterval ↦ (m3 (n p) : ℝ) * q3 p)
      smallProbFilter atTop := by
    refine tendsto_atTop_mono' smallProbFilter ?_
      (hZ_top.atTop_div_const (by norm_num : (0 : ℝ) < 288))
    filter_upwards [hm3q3_ge, hn2p3_ge] with p hge h23
    refine le_trans (le_min ?_ ?_) hge
    · exact div_le_div_of_nonneg_right
        (((min_le_left _ _).trans (min_le_right _ _)).trans h23) (by norm_num)
    · have := min_le_right (min ((X p) ^ 3) ((X p) ^ 2)) (n p : ℝ)
      have : (0 : ℝ) ≤ (n p : ℝ) := Nat.cast_nonneg _
      linarith
  have he3_zero : Tendsto e3 smallProbFilter (nhds 0) := by
    simpa [e3, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hm3q3_top).const_mul (4 : ℝ)
  -- Error 4 → 0
  have he4_zero : Tendsto e4 smallProbFilter (nhds 0) := by
    have harg : Tendsto (fun p : unitInterval ↦
        (M2 p : ℝ) * (min ((n p : ℝ) * (p : ℝ) ^ 2) 1 / 8)) smallProbFilter atTop := by
      refine tendsto_atTop_mono' smallProbFilter ?_
        (hZ_top.atTop_div_const (by norm_num : (0 : ℝ) < 9216))
      filter_upwards [eventually_pos_smallProbFilter, hn3p5_eq, hn2p3_ge, hm3q3_ge,
        hm3q3_top.eventually_ge_atTop 4] with p hp h35 h23 hm3_lb hm3_4
      have hM2_ge : min ((n p : ℝ) ^ 2 * (p : ℝ) ^ 3 / 1152) ((n p : ℝ) / 48) ≤ (M2 p : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((m3 (n p) : ℝ) * q3 p / 2)
        have h1 : (m3 (n p) : ℝ) * q3 p / 4 ≤ (M2 p : ℝ) := by
          change (m3 (n p) : ℝ) * q3 p / 4 ≤ (⌊(m3 (n p) : ℝ) * q3 p / 2⌋₊ : ℝ); linarith
        rcases le_total ((n p : ℝ) ^ 2 * (p : ℝ) ^ 3 / 288) ((n p : ℝ) / 12) with h | h
        · rw [min_eq_left h] at hm3_lb
          exact (min_le_left _ _).trans (by linarith)
        · rw [min_eq_right h] at hm3_lb
          exact (min_le_right _ _).trans (by linarith)
      have hp1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
      have hfac_nn : 0 ≤ min ((n p : ℝ) * (p : ℝ) ^ 2) 1 / 8 :=
        div_nonneg (le_min (by positivity) zero_le_one) (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right hM2_ge hfac_nn
      refine le_trans ?_ hmul
      rcases le_total ((n p : ℝ) ^ 2 * (p : ℝ) ^ 3 / 1152) ((n p : ℝ) / 48) with hle1 | hge1
      · rw [min_eq_left hle1]
        rcases le_total ((n p : ℝ) * (p : ℝ) ^ 2) 1 with hle2 | hge2
        · rw [min_eq_left hle2, show (n p : ℝ) ^ 2 * (p : ℝ) ^ 3 / 1152 *
              ((n p : ℝ) * (p : ℝ) ^ 2 / 8) = (X p) ^ 3 / 9216 by rw [← h35]; ring]
          exact div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
        · rw [min_eq_right hge2, show (n p : ℝ) ^ 2 * (p : ℝ) ^ 3 / 1152 * (1 / 8) =
              (n p : ℝ) ^ 2 * (p : ℝ) ^ 3 / 9216 by ring]
          exact div_le_div_of_nonneg_right
            (((min_le_left _ _).trans (min_le_right _ _)).trans h23) (by norm_num)
      · rw [min_eq_right hge1]
        rcases le_total ((n p : ℝ) * (p : ℝ) ^ 2) 1 with hle2 | hge2
        · rw [min_eq_left hle2, show (n p : ℝ) / 48 * ((n p : ℝ) * (p : ℝ) ^ 2 / 8) =
              (n p : ℝ) ^ 2 * (p : ℝ) ^ 2 / 384 by ring]
          have hzx : Z p ≤ (n p : ℝ) ^ 2 * (p : ℝ) ^ 2 :=
            ((min_le_left _ _).trans (min_le_right _ _)).trans
              (h23.trans (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)))
          have : 0 ≤ (n p : ℝ) ^ 2 * (p : ℝ) ^ 2 := by positivity
          linarith
        · rw [min_eq_right hge2]
          have := min_le_right (min ((X p) ^ 3) ((X p) ^ 2)) (n p : ℝ)
          have : (0 : ℝ) ≤ (n p : ℝ) := Nat.cast_nonneg _
          linarith
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp harg)
  -- Product (1 - e1)(1 - e2)(1 - e3)(1 - e4) → 1
  have hprod_one : Tendsto (fun p : unitInterval ↦
      (1 - e1 p) * (1 - e2 p) * (1 - e3 p) * (1 - e4 p)) smallProbFilter (nhds 1) := by
    have hsub : ∀ {f : unitInterval → ℝ}, Tendsto f smallProbFilter (nhds 0) →
        Tendsto (fun p ↦ 1 - f p) smallProbFilter (nhds 1) := fun hf ↦ by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hf
    simpa using (((hsub he1_zero).mul (hsub he2_zero)).mul (hsub he3_zero)).mul (hsub he4_zero)
  rw [withHighProb_def]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hprod_one tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_pos_smallProbFilter, hn_ge8, hm2p_top.eventually_ge_atTop 4,
    he2_zero.eventually (Iio_mem_nhds zero_lt_one),
    he3_zero.eventually (Iio_mem_nhds zero_lt_one), he4_zero.eventually (Iio_mem_nhds zero_lt_one)]
    with p hp hn8 hm2p4 he2_lt he3_lt he4_lt
  have hm2_pos : 0 < m2 (n p) := by dsimp only [m2]; omega
  have hm3_pos : 0 < m3 (n p) := by dsimp only [m3]; omega
  have hM1_pos : 0 < M1 p := Nat.floor_pos.mpr (by linarith)
  have hq3_pos : 0 < q3 p := div_pos
    (lt_min (mul_pos (Nat.cast_pos.mpr hM1_pos) (sq_pos_of_pos hp)) zero_lt_one) (by norm_num)
  have hgood := prob_eventGood223_ge (n := n p) (M1 := M1 p) (M2 := M2 p) (p := p)
    (p1 := 1 - e1 p) (p2 := 1 - e2 p) (p3 := 1 - e3 p) (p4 := 1 - e4 p)
    (by linarith) (by linarith) (by linarith)
    (eventB1_prob_ge (by omega) p)
    (fun j _ ↦ sum_prob_eventB2Exact_ge hm2_pos hp (Nat.floor_le (by positivity)))
    (fun S hS ↦ sum_prob_eventB3Exact_ge hm3_pos (Finset.mem_filter.mp hS).2 rfl hq3_pos
      (Nat.floor_le (by positivity)))
    (fun T hT ↦ eventB4_prob_ge (by omega) (Finset.mem_filter.mp hT).2 p)
  exact hgood.trans (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (eventGood223_subset_isBoxSpannedAt hρ)))

/-- Upper bound of `\label{prop-223}`: for `example223ZeroSet` and $3 \le \rho$,
$T \lesssim p^{-5 / 3}$. -/
theorem stochLe_crossOriginHitTime_example223ZeroSet {ρ : ℕ} (hρ : 3 ≤ ρ) :
    StochLe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime example223ZeroSet ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-(5 / 3 : ℝ))) :=
  stochLe_crossOriginHitTime_of_isBoxSpannedAt_linear isLowerSet_example223ZeroSet
    (a := 2) (b := 12) (by decide) (by decide) (by norm_num)
    fun _ hn ↦ withHighProb_isBoxSpannedAt_example223 hρ hn

/-- Lower bound of `\label{prop-223}`: by comparison with
`bootstrapZeroSet 3 ⊆ example223ZeroSet`, $T \gtrsim p^{-5 / 3}$ for every $3 \le \rho$. -/
theorem stochGe_crossOriginHitTime_example223ZeroSet {ρ : ℕ} (hρ : 3 ≤ ρ) :
    StochGe (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime example223ZeroSet ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-(5 / 3 : ℝ))) := by
  have hbp := ((stochAsymp_def _ _ _).mp
    (stochAsymp_crossOriginHitTime_bootstrapZeroSet (r := 3) (by decide) hρ)).2
  rw [bootstrapGamma_three] at hbp
  exact hbp.mono (Eventually.of_forall fun _ ξ₀ ↦
    ENat.toENNReal_mono (crossOriginHitTime_anti_zeroSet (isLowerSet_bootstrapZeroSet 3)
      bootstrapZeroSet_three_subset_example223ZeroSet ρ ξ₀))

/-- Tight hitting-time scaling $T \asymp p^{-5 / 3}$ for `example223ZeroSet` when $3 \le \rho$. -/
theorem stochAsymp_crossOriginHitTime_example223ZeroSet {ρ : ℕ} (hρ : 3 ≤ ρ) :
    StochAsymp (fun p ↦ setBer((Set.univ : Set (ℤ × ℤ)), p))
      (fun _ ξ₀ ↦ (crossOriginHitTime example223ZeroSet ρ ξ₀ : ℝ≥0∞))
      (fun p ↦ (p : ℝ) ^ (-(5 / 3 : ℝ))) :=
  (stochAsymp_def _ _ _).mpr
    ⟨stochLe_crossOriginHitTime_example223ZeroSet hρ,
      stochGe_crossOriginHitTime_example223ZeroSet hρ⟩

/-- **`\label{prop-223}`**: For the zero-set `example223ZeroSet` (minimal counts $(0, 3)$, $(2, 1)$,
$(3, 0)$) with $3 \le \rho$, $\gamma_c = 5 / 3$ is the pure critical power. -/
theorem prop_223 {ρ : ℕ} (hρ : 3 ≤ ρ) :
    IsPureCriticalPower example223ZeroSet ρ (5 / 3) :=
  isPureCriticalPower_of_stochAsymp (by norm_num)
    (stochAsymp_crossOriginHitTime_example223ZeroSet hρ)

/-- **`\label{prop-223}` (supercritical-range form)**: restated directly in terms of
`IsSupercriticalCrossRange example223ZeroSet ρ`. -/
theorem prop_223_of_isSupercriticalCrossRange {ρ : ℕ}
    (hρ : IsSupercriticalCrossRange example223ZeroSet ρ) :
    IsPureCriticalPower example223ZeroSet ρ (5 / 3) :=
  prop_223 (isSupercriticalCrossRange_example223ZeroSet.mp hρ)

end Prop223

end Papers.arxiv_2305_04378
