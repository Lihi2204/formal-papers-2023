module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Zargar, "The union-closed sets
   conjecture for non-uniform distributions", arXiv:2305.19338,
   https://arxiv.org/abs/2305.19338v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2305_19338.Functionals
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Finite-Combination Approximations in `M_φ`

This module provides finite-support probability measures on `[0, 1]`, their integrals, continuity
of convex combinations under the weak topology, and barycentric `M_φ`-preserving finite
approximations converging weakly to any `μ ∈ M_φ` (`arXiv:2305.19338v2`, Section 3).

## Main declarations

* `Papers.arxiv_2305_19338.finCombProb`: finite-support probability measure on `[0, 1]`.
* `Papers.arxiv_2305_19338.integral_finCombProb`: integration against `finCombProb`.
* `Papers.arxiv_2305_19338.integral_prod_finCombProb`: product integration for `finCombProb`.
* `Papers.arxiv_2305_19338.continuous_convexComb`: weak continuity of convex combinations.
* `Papers.arxiv_2305_19338.approxProb`: finite-support approximation preserving `M_φ`.
* `Papers.arxiv_2305_19338.approxProb_mem_M_phi`, `tendsto_approxProb`: moment preservation and
  weak convergence `approxProb μ n → μ`.

## Source correspondence

* Section 3 (`arXiv:2305.19338v2`, lines 438–548): finite-support approximation infrastructure
  for Proposition `\ref{concavity}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_19338

open MeasureTheory Filter Function
open scoped ENNReal NNReal Topology

section FiniteCombAndApproximation

/-- Unnormalized finite linear combination of Dirac measures on `[0, 1]`. -/
@[expose] noncomputable def finCombMeasure (s : Finset (Set.Icc (0 : ℝ) 1))
    (w : Set.Icc (0 : ℝ) 1 → ℝ) : Measure (Set.Icc (0 : ℝ) 1) :=
  ∑ x ∈ s, ENNReal.ofReal (w x) • Measure.dirac x

theorem finCombMeasure_def (s : Finset (Set.Icc (0 : ℝ) 1))
    (w : Set.Icc (0 : ℝ) 1 → ℝ) :
    finCombMeasure s w = ∑ x ∈ s, ENNReal.ofReal (w x) • Measure.dirac x := rfl

private lemma finCombMeasure_univ (s : Finset (Set.Icc (0 : ℝ) 1))
    (w : Set.Icc (0 : ℝ) 1 → ℝ) :
    finCombMeasure s w Set.univ = ∑ x ∈ s, ENNReal.ofReal (w x) := by
  classical
  rw [finCombMeasure_def]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, ih,
      Finset.sum_insert ha]

/-- Finite-support probability measure on `[0, 1]` with nonnegative weights summing to `1`. -/
@[expose] noncomputable def finCombProb (s : Finset (Set.Icc (0 : ℝ) 1))
    (w : Set.Icc (0 : ℝ) 1 → ℝ) (hw0 : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1) :
    ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
  ⟨finCombMeasure s w,
    ⟨by rw [finCombMeasure_univ, ← ENNReal.ofReal_sum_of_nonneg hw0, hw1, ENNReal.ofReal_one]⟩⟩

theorem toMeasure_finCombProb {s : Finset (Set.Icc (0 : ℝ) 1)}
    {w : Set.Icc (0 : ℝ) 1 → ℝ} (hw0 : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1) :
    ((finCombProb s w hw0 hw1 : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
      Measure (Set.Icc (0 : ℝ) 1)) = finCombMeasure s w := rfl

theorem finCombMeasure_subset {s t : Finset (Set.Icc (0 : ℝ) 1)}
    {w : Set.Icc (0 : ℝ) 1 → ℝ} (hst : s ⊆ t) (hz : ∀ x ∈ t, x ∉ s → w x = 0) :
    finCombMeasure s w = finCombMeasure t w := by
  classical
  rw [finCombMeasure_def, finCombMeasure_def]
  exact Finset.sum_subset (f := fun x ↦ ENNReal.ofReal (w x) • Measure.dirac x) hst
    fun x hx hxs ↦ by rw [hz x hx hxs, ENNReal.ofReal_zero, zero_smul]

private lemma integrable_finComb_dirac (u : Finset (Set.Icc (0 : ℝ) 1))
    (w : Set.Icc (0 : ℝ) 1 → ℝ) {f : Set.Icc (0 : ℝ) 1 → ℝ} (hf : Continuous f) :
    Integrable f (∑ x ∈ u, ENNReal.ofReal (w x) • Measure.dirac x) := by
  classical
  have hd : ∀ x : Set.Icc (0 : ℝ) 1, Integrable f (Measure.dirac x) := fun _ ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero_measure
  | insert a v ha ih =>
    rw [Finset.sum_insert ha]; exact ((hd a).smul_measure ENNReal.ofReal_ne_top).add_measure ih

/-- Integration of a continuous function against `finCombProb`. -/
theorem integral_finCombProb {s : Finset (Set.Icc (0 : ℝ) 1)}
    {w : Set.Icc (0 : ℝ) 1 → ℝ} (hw0 : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1)
    {f : Set.Icc (0 : ℝ) 1 → ℝ} (hf : Continuous f) :
    ∫ y : Set.Icc (0 : ℝ) 1, f y ∂(finCombProb s w hw0 hw1) = ∑ x ∈ s, w x * f x := by
  classical
  have hd : ∀ x : Set.Icc (0 : ℝ) 1, Integrable f (Measure.dirac x) := fun _ ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ∫ y, f y ∂(finCombMeasure s w) = _
  rw [finCombMeasure_def]
  suffices ∀ t : Finset (Set.Icc (0 : ℝ) 1), (∀ x ∈ t, 0 ≤ w x) →
      (∫ y, f y ∂(∑ x ∈ t, ENNReal.ofReal (w x) • Measure.dirac x)) = ∑ x ∈ t, w x * f x from
    this s hw0
  intro t ht
  induction t using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.sum_insert ha,
      integral_add_measure ((hd a).smul_measure ENNReal.ofReal_ne_top)
        (integrable_finComb_dirac u w hf),
      integral_smul_measure, integral_dirac f a, smul_eq_mul,
      ENNReal.toReal_ofReal (ht a (Finset.mem_insert_self a u)),
      ih fun x hx ↦ ht x (Finset.mem_insert_of_mem hx), Finset.sum_insert ha]

/-- Product integration of a jointly continuous function against two `finCombProb` measures. -/
theorem integral_prod_finCombProb {s₁ s₂ : Finset (Set.Icc (0 : ℝ) 1)}
    {w₁ w₂ : Set.Icc (0 : ℝ) 1 → ℝ}
    (hw10 : ∀ x ∈ s₁, 0 ≤ w₁ x) (hw11 : ∑ x ∈ s₁, w₁ x = 1)
    (hw20 : ∀ x ∈ s₂, 0 ≤ w₂ x) (hw21 : ∑ x ∈ s₂, w₂ x = 1)
    {G : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ}
    (hG : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 ↦ G p.1 p.2)) :
    (∫ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, G p.1 p.2
        ∂((finCombProb s₁ w₁ hw10 hw11).prod (finCombProb s₂ w₂ hw20 hw21))) =
      ∑ x ∈ s₁, ∑ y ∈ s₂, w₁ x * w₂ y * G x y := by
  classical
  rw [ProbabilityMeasure.toMeasure_prod,
    integral_prod _ (hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hinner : ∀ x : Set.Icc (0 : ℝ) 1,
      (∫ y : Set.Icc (0 : ℝ) 1, G x y
        ∂((finCombProb s₂ w₂ hw20 hw21 : ProbabilityMeasure _) : Measure _)) =
        ∑ y ∈ s₂, w₂ y * G x y := fun x ↦
    integral_finCombProb hw20 hw21 (hG.comp (continuous_const.prodMk continuous_id))
  simp_rw [hinner]
  have hcont : Continuous fun x : Set.Icc (0 : ℝ) 1 ↦ ∑ y ∈ s₂, w₂ y * G x y := by
    suffices ∀ t : Finset (Set.Icc (0 : ℝ) 1),
        Continuous fun x : Set.Icc (0 : ℝ) 1 ↦ ∑ y ∈ t, w₂ y * G x y from this s₂
    intro t
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | insert a u ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_const.mul (hG.comp (continuous_id.prodMk continuous_const))).add ih
  rw [integral_finCombProb hw10 hw11 hcont]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring

theorem finCombProb_mem_M_phi {s : Finset (Set.Icc (0 : ℝ) 1)}
    {w : Set.Icc (0 : ℝ) 1 → ℝ} (hw0 : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1)
    {φ : ℝ} (hmean : ∑ x ∈ s, w x * (x : ℝ) = φ) :
    finCombProb s w hw0 hw1 ∈ M_phi φ := by
  rw [mem_M_phi_iff, integral_finCombProb hw0 hw1 continuous_subtype_val]; exact hmean

/-- Weak continuity of `ProbabilityMeasure.convexComb` on `[0, 1]`. -/
theorem continuous_convexComb {a b : ℝ≥0∞} (hab : a + b = 1) :
    Continuous (fun p : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) ×
        ProbabilityMeasure (Set.Icc (0 : ℝ) 1) ↦
      ProbabilityMeasure.convexComb hab p.1 p.2) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
  intro f
  have ha_top : a ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hb_top : b ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  have heq : (fun p : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) ×
        ProbabilityMeasure (Set.Icc (0 : ℝ) 1) ↦
      ∫ x : Set.Icc (0 : ℝ) 1, f x ∂(ProbabilityMeasure.convexComb hab p.1 p.2)) =
      fun p ↦ a.toReal * (∫ x, f x ∂p.1) + b.toReal * (∫ x, f x ∂p.2) := by
    ext p
    have hint : ∀ μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1),
        Integrable (f : Set.Icc (0 : ℝ) 1 → ℝ) (μ : Measure _) := fun _ ↦
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change ∫ x, f x ∂((ProbabilityMeasure.convexComb hab p.1 p.2 : ProbabilityMeasure _) :
        Measure _) = _
    rw [ProbabilityMeasure.toMeasure_convexComb,
      integral_add_measure ((hint p.1).smul_measure ha_top) ((hint p.2).smul_measure hb_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]
  rw [heq]
  exact (continuous_const.mul ((ProbabilityMeasure.continuous_integral_continuousMap f).comp
    continuous_fst)).add
    (continuous_const.mul ((ProbabilityMeasure.continuous_integral_continuousMap f).comp
      continuous_snd))

private def approxCell (n : ℕ) (j : Fin (n + 1)) : Set (Set.Icc (0 : ℝ) 1) :=
  if j.1 = 0 then {x | (x : ℝ) ≤ 1 / ((n : ℝ) + 1)}
  else {x | (j : ℝ) / ((n : ℝ) + 1) < (x : ℝ) ∧ (x : ℝ) ≤ ((j : ℝ) + 1) / ((n : ℝ) + 1)}

private lemma measurableSet_approxCell (n : ℕ) (j : Fin (n + 1)) :
    MeasurableSet (approxCell n j) := by
  by_cases hj : j.1 = 0 <;> simp only [approxCell, hj, ↓reduceIte]
  · exact measurableSet_le measurable_subtype_coe measurable_const
  · exact (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_le measurable_subtype_coe measurable_const)

private lemma mem_approxCell_bounds {n : ℕ} {j : Fin (n + 1)} {x : Set.Icc (0 : ℝ) 1}
    (hx : x ∈ approxCell n j) :
    (j : ℝ) / ((n : ℝ) + 1) ≤ (x : ℝ) ∧ (x : ℝ) ≤ ((j : ℝ) + 1) / ((n : ℝ) + 1) := by
  by_cases hj : j.1 = 0
  · simp only [approxCell, hj, ↓reduceIte, Set.mem_ofPred_eq] at hx
    have hj0 : (j : ℝ) = 0 := by exact_mod_cast hj
    rw [hj0, zero_div, zero_add]; exact ⟨x.2.1, hx⟩
  · simp only [approxCell, hj, ↓reduceIte, Set.mem_ofPred_eq] at hx; exact ⟨hx.1.le, hx.2⟩

private lemma pairwiseDisjoint_approxCell (n : ℕ) : Pairwise (Disjoint on approxCell n) := by
  have hlt : ∀ i j : Fin (n + 1), i < j → Disjoint (approxCell n i) (approxCell n j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hj0 : j.1 ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hij)
    simp only [approxCell, hj0, ↓reduceIte, Set.mem_ofPred_eq] at hxj
    have h1 : ((i : ℝ) + 1) / ((n : ℝ) + 1) ≤ (j : ℝ) / ((n : ℝ) + 1) := by
      gcongr; exact_mod_cast Nat.succ_le_of_lt hij
    linarith [(mem_approxCell_bounds hxi).2, hxj.1, h1]
  intro i j hij; rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · exact (hlt j i h).symm

private lemma iUnion_approxCell_eq_univ (n : ℕ) :
    (⋃ j : Fin (n + 1), approxCell n j) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun x ↦ Set.mem_iUnion.mpr ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  by_cases h0 : (x : ℝ) ≤ 1 / ((n : ℝ) + 1)
  · exact ⟨0, by simpa [approxCell, one_div] using h0⟩
  · push Not at h0
    set m := ⌈(x : ℝ) * ((n : ℝ) + 1)⌉₊
    have hm_gt : 1 < m := by rw [Nat.lt_ceil, Nat.cast_one]; exact (div_lt_iff₀ hn).mp h0
    have hm_le : m ≤ n + 1 := by rw [Nat.ceil_le]; push_cast; nlinarith [x.2.2]
    set k := m - 1
    have hk_ne : k ≠ 0 := by omega
    have hk_add : (k : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm_gt.le
    have hlt_k : (k : ℝ) < (x : ℝ) * ((n : ℝ) + 1) := by
      have h1 : (k : ℝ) < (m : ℝ) := by exact_mod_cast Nat.sub_lt (by omega) zero_lt_one
      linarith [Nat.ceil_lt_add_one (mul_nonneg x.2.1 hn.le)]
    refine ⟨⟨k, Nat.lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one) hm_le⟩, ?_⟩
    simp only [approxCell, hk_ne, ↓reduceIte, Set.mem_ofPred_eq]
    exact ⟨(div_lt_iff₀ hn).mpr hlt_k, (le_div_iff₀ hn).mpr (hk_add ▸ Nat.le_ceil _)⟩

private noncomputable def approxPt (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    (n : ℕ) (j : Fin (n + 1)) : Set.Icc (0 : ℝ) 1 :=
  if h : 0 < (μ : Measure (Set.Icc (0 : ℝ) 1)).real (approxCell n j) then
    ⟨(∫ x in approxCell n j, (x : ℝ) ∂(μ : Measure _)) /
        (μ : Measure (Set.Icc (0 : ℝ) 1)).real (approxCell n j),
      ⟨div_nonneg (setIntegral_nonneg (measurableSet_approxCell n j) fun x _ ↦ x.2.1) h.le,
        (div_le_one h).mpr (by
          have hnn : 0 ≤ ∫ x in approxCell n j, (x : ℝ) ∂(μ : Measure _) :=
            setIntegral_nonneg (measurableSet_approxCell n j) fun x _ ↦ x.2.1
          have hle := norm_setIntegral_le_of_norm_le_const (μ := (μ : Measure _))
            (s := approxCell n j) (f := fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ))
            (C := (1 : ℝ)) (measure_lt_top _ _) fun x _ ↦ by
              rw [Real.norm_of_nonneg x.2.1]; exact x.2.2
          rw [Real.norm_of_nonneg hnn, one_mul] at hle
          exact hle)⟩⟩
  else ⟨(j : ℝ) / ((n : ℝ) + 1),
    ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast j.2.le)⟩⟩

private lemma approxPt_bounds (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    (n : ℕ) (j : Fin (n + 1)) :
    (j : ℝ) / ((n : ℝ) + 1) ≤ (approxPt μ n j : ℝ) ∧
      (approxPt μ n j : ℝ) ≤ ((j : ℝ) + 1) / ((n : ℝ) + 1) := by
  by_cases h : 0 < (μ : Measure (Set.Icc (0 : ℝ) 1)).real (approxCell n j)
  · simp only [approxPt, h, ↓reduceDIte]
    have hint : IntegrableOn (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ)) (approxCell n j)
        (μ : Measure _) :=
      (continuous_subtype_val.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
    have hlo : (j : ℝ) / ((n : ℝ) + 1) * (μ : Measure _).real (approxCell n j) ≤
        ∫ x in approxCell n j, (x : ℝ) ∂(μ : Measure _) := by
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using
        setIntegral_mono_on integrableOn_const hint (measurableSet_approxCell n j)
          fun x hx ↦ (mem_approxCell_bounds hx).1
    have hhi : (∫ x in approxCell n j, (x : ℝ) ∂(μ : Measure _)) ≤
        ((j : ℝ) + 1) / ((n : ℝ) + 1) * (μ : Measure _).real (approxCell n j) := by
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using
        setIntegral_mono_on hint integrableOn_const (measurableSet_approxCell n j)
          fun x hx ↦ (mem_approxCell_bounds hx).2
    exact ⟨(le_div_iff₀ h).mpr hlo, (div_le_iff₀ h).mpr hhi⟩
  · simp only [approxPt, h, ↓reduceDIte]; exact ⟨le_rfl, by gcongr; linarith⟩

/-- Finite support of the `(n + 1)`-cell barycentric approximation `approxProb μ n`. -/
noncomputable def approxSupport (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    (n : ℕ) : Finset (Set.Icc (0 : ℝ) 1) :=
  (Finset.univ : Finset (Fin (n + 1))).image (approxPt μ n)

/-- Cell-mass weights of `approxProb μ n` on `approxSupport μ n`. -/
noncomputable def approxWeight (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ approxPt μ n j = x),
    (μ : Measure (Set.Icc (0 : ℝ) 1)).real (approxCell n j)

theorem approxWeight_nonneg (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (n : ℕ)
    (x : Set.Icc (0 : ℝ) 1) : 0 ≤ approxWeight μ n x :=
  Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

theorem approxWeight_sum (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (n : ℕ) :
    ∑ x ∈ approxSupport μ n, approxWeight μ n x = 1 := by
  classical
  have hfib : (∑ x ∈ approxSupport μ n, approxWeight μ n x) =
      ∑ j : Fin (n + 1), (μ : Measure _).real (approxCell n j) :=
    Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := approxPt μ n)
      (fun j _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)) _
  rw [hfib, ← measureReal_biUnion_finset (μ := (μ : Measure _))
    (fun i _ j _ hij ↦ pairwiseDisjoint_approxCell n hij)
    (fun j _ ↦ measurableSet_approxCell n j) (fun _ _ ↦ measure_ne_top _ _),
    show (⋃ j ∈ (Finset.univ : Finset (Fin (n + 1))), approxCell n j) = Set.univ by
      simpa using iUnion_approxCell_eq_univ n]
  simp [Measure.real]

/-- Barycentric finite-support approximation of `μ : ProbabilityMeasure [0, 1]` on `n + 1` cells. -/
@[expose] noncomputable def approxProb (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    (n : ℕ) : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
  finCombProb (approxSupport μ n) (approxWeight μ n)
    (fun x _ ↦ approxWeight_nonneg μ n x) (approxWeight_sum μ n)

theorem approxProb_def (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (n : ℕ) :
    approxProb μ n = finCombProb (approxSupport μ n) (approxWeight μ n)
      (fun x _ ↦ approxWeight_nonneg μ n x) (approxWeight_sum μ n) := rfl

private lemma integral_approxProb (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) (n : ℕ)
    {f : Set.Icc (0 : ℝ) 1 → ℝ} (hf : Continuous f) :
    ∫ x : Set.Icc (0 : ℝ) 1, f x ∂(approxProb μ n) =
      ∑ j : Fin (n + 1), (μ : Measure _).real (approxCell n j) * f (approxPt μ n j) := by
  classical
  rw [approxProb_def, integral_finCombProb _ _ hf]
  have h1 : ∀ x ∈ approxSupport μ n,
      approxWeight μ n x * f x =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ approxPt μ n j = x),
          (μ : Measure _).real (approxCell n j) * f (approxPt μ n j) := fun x _ ↦ by
    rw [approxWeight, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  rw [Finset.sum_congr rfl h1]
  exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := approxPt μ n)
    (fun j _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j))
    (fun j ↦ (μ : Measure _).real (approxCell n j) * f (approxPt μ n j))

theorem approxProb_mem_M_phi {μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)} {φ : ℝ}
    (hμ : μ ∈ M_phi φ) (n : ℕ) : approxProb μ n ∈ M_phi φ := by
  rw [mem_M_phi_iff] at hμ ⊢
  rw [integral_approxProb μ n continuous_subtype_val]
  have hterm : ∀ j : Fin (n + 1),
      (μ : Measure _).real (approxCell n j) * (approxPt μ n j : ℝ) =
        ∫ x in approxCell n j, (x : ℝ) ∂(μ : Measure _) := fun j ↦ by
    by_cases hpos : 0 < (μ : Measure _).real (approxCell n j)
    · simp only [approxPt, hpos, ↓reduceDIte]; exact mul_div_cancel₀ _ hpos.ne'
    · have hz : (μ : Measure _).real (approxCell n j) = 0 :=
        le_antisymm (not_lt.mp hpos) measureReal_nonneg
      rw [hz, zero_mul, setIntegral_measure_zero _
        ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz)]
  simp_rw [hterm]
  rw [← integral_biUnion_finset (Finset.univ : Finset (Fin (n + 1)))
    (fun j _ ↦ measurableSet_approxCell n j)
    (fun i _ j _ hij ↦ pairwiseDisjoint_approxCell n hij)
    (fun _ _ ↦ (continuous_subtype_val.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn),
    show (⋃ j ∈ (Finset.univ : Finset (Fin (n + 1))), approxCell n j) = Set.univ by
      simpa using iUnion_approxCell_eq_univ n, setIntegral_univ]
  exact hμ

theorem tendsto_approxProb (μ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
    Tendsto (approxProb μ) atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hucδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, integral_approxProb μ n f.continuous]
  have hint_on : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
      IntegrableOn (f : Set.Icc (0 : ℝ) 1 → ℝ) (approxCell n j) (μ : Measure _) :=
    fun _ _ ↦ (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have huniv : (⋃ j ∈ (Finset.univ : Finset (Fin (n + 1))), approxCell n j) = Set.univ := by
    simpa using iUnion_approxCell_eq_univ n
  rw [show (∫ x, f x ∂(μ : Measure _)) =
      ∑ j : Fin (n + 1), ∫ x in approxCell n j, f x ∂(μ : Measure _) by
    rw [← setIntegral_univ, ← huniv]
    exact integral_biUnion_finset _ (fun j _ ↦ measurableSet_approxCell n j)
      (fun i _ j _ hij ↦ pairwiseDisjoint_approxCell n hij) hint_on, ← Finset.sum_sub_distrib]
  have hcell_le : ∀ j : Fin (n + 1),
      ‖(μ : Measure _).real (approxCell n j) * f (approxPt μ n j) -
        ∫ x in approxCell n j, f x ∂(μ : Measure _)‖ ≤
        (ε / 2) * (μ : Measure _).real (approxCell n j) := by
    intro j
    rw [show (μ : Measure _).real (approxCell n j) * f (approxPt μ n j) =
        ∫ _ in approxCell n j, f (approxPt μ n j) ∂(μ : Measure _) by
        rw [setIntegral_const, smul_eq_mul],
      ← integral_sub integrableOn_const (hint_on j (Finset.mem_univ j))]
    refine norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun x hx ↦ ?_
    have hbx := mem_approxCell_bounds hx; have hbp := approxPt_bounds μ n j
    have hstep : ((j : ℝ) + 1) / ((n : ℝ) + 1) - (j : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
      ring
    refine (hucδ ?_).le
    rw [Subtype.dist_eq, Real.dist_eq]
    exact (abs_sub_le_iff.mpr
      ⟨by linarith [hbp.2, hbx.1, hstep], by linarith [hbp.1, hbx.2, hstep]⟩).trans_lt
      ((one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN)
  have hsum_mass : ∑ j : Fin (n + 1), (μ : Measure _).real (approxCell n j) = 1 := by
    rw [← measureReal_biUnion_finset (μ := (μ : Measure _))
      (fun i _ j _ hij ↦ pairwiseDisjoint_approxCell n hij)
      (fun j _ ↦ measurableSet_approxCell n j) (fun _ _ ↦ measure_ne_top _ _), huniv]
    simp [Measure.real]
  calc |∑ j : Fin (n + 1), ((μ : Measure _).real (approxCell n j) * f (approxPt μ n j) -
        ∫ x in approxCell n j, f x ∂(μ : Measure _))|
      ≤ ∑ j : Fin (n + 1), (ε / 2) * (μ : Measure _).real (approxCell n j) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hcell_le j)
    _ = ε / 2 := by rw [← Finset.mul_sum, hsum_mass, mul_one]
    _ < ε := half_lt_self hε

end FiniteCombAndApproximation

end Papers.arxiv_2305_19338
