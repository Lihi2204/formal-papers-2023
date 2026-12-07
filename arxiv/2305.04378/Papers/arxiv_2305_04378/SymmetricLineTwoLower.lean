module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v2, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.SetBernoulli
public import Papers.arxiv_2305_04378.CrossDynamics
public import Papers.arxiv_2305_04378.SymmetricLineTwoCore
public import Papers.arxiv_2305_04378.SymmetricLineTwoProb
public import Papers.arxiv_2305_04378.ZeroSets

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2305_04378.GrowthProperties
import Papers.arxiv_2305_04378.SetBernoulliTools

/-!
# Symmetric Line Growth ($r = 2$): Distinct-Target Bound and Deterministic Dichotomy

This module establishes the distinct-site target probability bound and the complete deterministic
dichotomy for Steps 2–4 of `\label{lemma-line-lower-2}` in symmetric line growth
$\mathcal{Z} = [0, 1]^2$ (`lineGrowthZeroSet 2 2`) under standard Lean axioms:

1. **Distinct-site target lists (`ExistsDistinctInTargets`)**: measurability and product-of-sizes
   upper bound on `setBer(Set.univ, p)` by induction on the target list via site-exclusion
   factorization.
2. **Path reversal and suffix helpers**: reversal preserves unit steps, reversal-freeness, and
   turns; suffix extraction preserves saturated-line unit steps, reversal-freeness, and turns, and
   a turn-free suffix ending on an unsaturated horizontal line must be vertical.
3. **Deterministic dichotomy (`origin_mem_crossGrowth_dichotomy`)**: if $\mathbf{0}$ is occupied by
   time $t$ in symmetric line growth with $r = 2$, then either $\mathbf{0} \in \xi_0$, or
   `EventStep2` holds (a transmissive path ending at $\mathbf{0}$ of length $\le t\rho$), or
   `HorizCloseSatEvent` holds for $\xi_0$ or its transpose `Prod.swap '' ξ₀` (Steps 3–4,
   decomposed by maximal black-site overlap).

## Main declarations

- `Papers.arxiv_2305_04378.ExistsDistinctInTargets`,
  `Papers.arxiv_2305_04378.measurableSet_existsDistinctInTargets`,
  `Papers.arxiv_2305_04378.prob_existsDistinctInTargets_le`.
- `Papers.arxiv_2305_04378.EventStep2`, `Papers.arxiv_2305_04378.HorizCloseSatEvent`,
  `Papers.arxiv_2305_04378.measurableSet_horizCloseSatEvent`,
  `Papers.arxiv_2305_04378.origin_mem_crossGrowth_dichotomy`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v2`):
- `\label{sec-line-2}`, `\label{lemma-line-lower-2}` (Steps 2–4, lines 1673–1814).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

open MeasureTheory ProbabilityTheory Set
open scoped Finset unitInterval

/-! ### 1. Distinct black-site witnesses in finite target lists -/

section DistinctTargets

/-- Event that there exist pairwise distinct black sites `bs` in `ξ₀` with `bs[j] ∈ L[j]` for
every `j < L.length`. -/
def ExistsDistinctInTargets (L : List (Finset (ℤ × ℤ))) (ξ₀ : Set (ℤ × ℤ)) : Prop :=
  ∃ (bs : List (ℤ × ℤ)) (hlen : bs.length = L.length), bs.Nodup ∧
    (∀ b ∈ bs, b ∈ ξ₀) ∧ ∀ (j : ℕ) (hj : j < L.length), bs[j]'(hlen ▸ hj) ∈ L[j]'hj

theorem existsDistinctInTargets_def (L : List (Finset (ℤ × ℤ))) (ξ₀ : Set (ℤ × ℤ)) :
    ExistsDistinctInTargets L ξ₀ ↔
      ∃ (bs : List (ℤ × ℤ)) (hlen : bs.length = L.length), bs.Nodup ∧
        (∀ b ∈ bs, b ∈ ξ₀) ∧ ∀ (j : ℕ) (hj : j < L.length), bs[j]'(hlen ▸ hj) ∈ L[j]'hj :=
  Iff.rfl

private lemma existsDistinctInTargets_nil (ξ₀ : Set (ℤ × ℤ)) :
    ExistsDistinctInTargets [] ξ₀ :=
  ⟨[], rfl, List.nodup_nil, by simp, fun _ hj ↦ by simp at hj⟩

private lemma existsDistinctInTargets_cons_iff (A : Finset (ℤ × ℤ)) (L : List (Finset (ℤ × ℤ)))
    (ξ₀ : Set (ℤ × ℤ)) :
    ExistsDistinctInTargets (A :: L) ξ₀ ↔
      ∃ b ∈ A, b ∈ ξ₀ ∧ ExistsDistinctInTargets (L.map fun B ↦ B.erase b) ξ₀ := by
  classical
  rw [existsDistinctInTargets_def]
  constructor
  · rintro ⟨bs, hlen, hnd, hmem, htar⟩
    cases bs with
    | nil => simp at hlen
    | cons b bs' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.nodup_cons] at hnd
      have hbA : b ∈ A := by have h := htar 0 (by simp); simpa using h
      have hbξ : b ∈ ξ₀ := hmem b (List.mem_cons_self ..)
      refine ⟨b, hbA, hbξ, bs', by simpa using hlen, hnd.2,
        fun x hx ↦ hmem x (List.mem_cons_of_mem b hx), fun j hj ↦ ?_⟩
      have hjL : j < L.length := by simpa using hj
      have hmemj : bs'[j]'(hlen ▸ hjL) ∈ L[j]'hjL := by
        have h := htar (j + 1) (by simp; omega); simpa using h
      have hne : bs'[j]'(hlen ▸ hjL) ≠ b := fun heq ↦
        hnd.1 (heq ▸ List.getElem_mem (hlen ▸ hjL))
      simpa [hjL] using Finset.mem_erase.mpr ⟨hne, hmemj⟩
  · rintro ⟨b, hbA, hbξ, bs', hlen, hnd, hmem, htar⟩
    have hlen' : bs'.length = L.length := by simpa using hlen
    have hb_notMem : b ∉ bs' := by
      intro hb_in
      obtain ⟨j, hj, hb_eq⟩ := List.mem_iff_getElem.mp hb_in
      have hj' : j < (L.map fun B ↦ B.erase b).length := by simp; omega
      have hmemj := htar j hj'
      simp only [List.getElem_map, Finset.mem_erase, hb_eq, ne_eq, not_true_eq_false,
        false_and] at hmemj
    refine ⟨b :: bs', by simp [hlen'], List.nodup_cons.mpr ⟨hb_notMem, hnd⟩, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hbξ
      · exact hmem x hx'
    · intro j hj
      cases j with
      | zero => simpa using hbA
      | succ j' =>
        have hj' : j' < (L.map fun B ↦ B.erase b).length := by simp at hj ⊢; omega
        have hmemj := htar j' hj'
        simp only [List.getElem_map, Finset.mem_erase] at hmemj
        simpa using hmemj.2

private lemma existsDistinctInTargets_iff_inter_compl {L : List (Finset (ℤ × ℤ))}
    {b : ℤ × ℤ} (hb : ∀ B ∈ L, b ∉ B) (ξ₀ : Set (ℤ × ℤ)) :
    ExistsDistinctInTargets L ξ₀ ↔ ExistsDistinctInTargets L (ξ₀ ∩ ({b}ᶜ : Set (ℤ × ℤ))) := by
  simp only [existsDistinctInTargets_def]
  constructor
  · rintro ⟨bs, hlen, hnd, hmem, htar⟩
    refine ⟨bs, hlen, hnd, fun x hx ↦ ⟨hmem x hx, ?_⟩, htar⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hjL : j < L.length := by omega
    intro hxb
    have hxb' : bs[j]'hj = b := by simpa using hxb
    exact hb (L[j]'hjL) (List.getElem_mem hjL) (hxb' ▸ htar j hjL)
  · rintro ⟨bs, hlen, hnd, hmem, htar⟩
    exact ⟨bs, hlen, hnd, fun x hx ↦ (hmem x hx).1, htar⟩

private lemma existsDistinctInTargets_append {L₁ L₂ : List (Finset (ℤ × ℤ))} {ξ₀ : Set (ℤ × ℤ)}
    {bs₁ bs₂ : List (ℤ × ℤ)}
    (hlen₁ : bs₁.length = L₁.length) (hnd₁ : bs₁.Nodup) (hmem₁ : ∀ b ∈ bs₁, b ∈ ξ₀)
    (htar₁ : ∀ (j : ℕ) (hj : j < L₁.length), bs₁[j]'(hlen₁ ▸ hj) ∈ L₁[j]'hj)
    (hlen₂ : bs₂.length = L₂.length) (hnd₂ : bs₂.Nodup) (hmem₂ : ∀ b ∈ bs₂, b ∈ ξ₀)
    (htar₂ : ∀ (j : ℕ) (hj : j < L₂.length), bs₂[j]'(hlen₂ ▸ hj) ∈ L₂[j]'hj)
    (hdisj : ∀ x ∈ bs₁, ∀ y ∈ bs₂, x ≠ y) :
    ExistsDistinctInTargets (L₁ ++ L₂) ξ₀ := by
  refine ⟨bs₁ ++ bs₂, by simp [hlen₁, hlen₂], List.nodup_append.mpr ⟨hnd₁, hnd₂, hdisj⟩, ?_, ?_⟩
  · intro b hb
    rcases List.mem_append.mp hb with h1 | h2
    · exact hmem₁ b h1
    · exact hmem₂ b h2
  · intro j hj
    by_cases h1 : j < L₁.length
    · have hb1 : j < bs₁.length := by omega
      simp only [List.getElem_append_left hb1, List.getElem_append_left h1]
      exact htar₁ j h1
    · have hb1 : bs₁.length ≤ j := by omega
      have hL1 : L₁.length ≤ j := by omega
      simp only [List.getElem_append_right hb1, List.getElem_append_right hL1]
      have hj2 : j - L₁.length < L₂.length := by simp at hj; omega
      have heq : bs₂[j - bs₁.length]'(by omega) = bs₂[j - L₁.length]'(hlen₂ ▸ hj2) := by
        congr 1; omega
      rw [heq]
      exact htar₂ (j - L₁.length) hj2

/-- Finite union bound for `setBer(Set.univ, p).real` over a `Finset`. -/
theorem probReal_biUnion_finset_le {α : Type*} (p : unitInterval) (s : Finset α)
    (E : α → Set (Set (ℤ × ℤ))) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (⋃ a ∈ s, E a) ≤
      ∑ a ∈ s, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real (E a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

/-- Single-site occupation probability under `setBer(Set.univ, p)` equals `p`. -/
theorem probReal_mem_site (p : unitInterval) (b : ℤ × ℤ) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real {ξ₀ : Set (ℤ × ℤ) | b ∈ ξ₀} = (p : ℝ) := by
  have heq : {ξ₀ : Set (ℤ × ℤ) | b ∈ ξ₀} =
      {ξ₀ : Set (ℤ × ℤ) | (({b} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) ⊆ ξ₀} := by
    ext ξ₀; simp
  rw [heq, setBernoulli_real_subset_finset p (Set.subset_univ _)]
  simp

private lemma measurableSet_existsDistinctInTargets_of_len :
    ∀ (n : ℕ) (L : List (Finset (ℤ × ℤ))), L.length = n →
      MeasurableSet {ξ₀ : Set (ℤ × ℤ) | ExistsDistinctInTargets L ξ₀}
  | 0, L, hlen => by
    obtain rfl : L = [] := List.eq_nil_of_length_eq_zero hlen
    have heq : {ξ₀ : Set (ℤ × ℤ) | ExistsDistinctInTargets [] ξ₀} = Set.univ := by
      ext ξ₀; simp [existsDistinctInTargets_nil]
    rw [heq]; exact MeasurableSet.univ
  | n + 1, L, hlen => by
    classical
    cases L with
    | nil => simp at hlen
    | cons A L' =>
      have hlen' : L'.length = n := by simpa using hlen
      have heq : {ξ₀ : Set (ℤ × ℤ) | ExistsDistinctInTargets (A :: L') ξ₀} =
          ⋃ b ∈ A, ({ξ₀ : Set (ℤ × ℤ) | b ∈ ξ₀} ∩
            {ξ₀ : Set (ℤ × ℤ) | ExistsDistinctInTargets (L'.map fun B ↦ B.erase b) ξ₀}) := by
        ext ξ₀
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
        exact existsDistinctInTargets_cons_iff A L' ξ₀
      rw [heq]
      refine A.measurableSet_biUnion fun b _ ↦ (measurableSet_mem b).inter ?_
      exact measurableSet_existsDistinctInTargets_of_len n (L'.map fun B ↦ B.erase b)
        (by simp [hlen'])

/-- The distinct-target witness event is measurable for every finite list of target finsets. -/
theorem measurableSet_existsDistinctInTargets (L : List (Finset (ℤ × ℤ))) :
    MeasurableSet {ξ₀ : Set (ℤ × ℤ) | ExistsDistinctInTargets L ξ₀} :=
  measurableSet_existsDistinctInTargets_of_len L.length L rfl

private lemma prob_existsDistinctInTargets_le_of_len (p : unitInterval) :
    ∀ (n : ℕ) (L : List (Finset (ℤ × ℤ))), L.length = n →
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          {ξ₀ : Set (ℤ × ℤ) | ExistsDistinctInTargets L ξ₀} ≤
        (L.map fun A ↦ (#A : ℝ) * (p : ℝ)).prod
  | 0, L, hlen => by
    obtain rfl : L = [] := List.eq_nil_of_length_eq_zero hlen
    have heq : {ξ₀ : Set (ℤ × ℤ) | ExistsDistinctInTargets [] ξ₀} = Set.univ := by
      ext ξ₀; simp [existsDistinctInTargets_nil]
    rw [heq, probReal_univ]; simp
  | n + 1, L, hlen => by
    classical
    cases L with
    | nil => simp at hlen
    | cons A L' =>
      have hlen' : L'.length = n := by simpa using hlen
      have heq : {ξ₀ : Set (ℤ × ℤ) | ExistsDistinctInTargets (A :: L') ξ₀} =
          ⋃ b ∈ A, ({ξ₀ : Set (ℤ × ℤ) | b ∈ ξ₀} ∩
            {ξ₀ : Set (ℤ × ℤ) | ExistsDistinctInTargets (L'.map fun B ↦ B.erase b) ξ₀}) := by
        ext ξ₀
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
        exact existsDistinctInTargets_cons_iff A L' ξ₀
      rw [heq]
      have hterm : ∀ b ∈ A,
          (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
            ({ξ₀ : Set (ℤ × ℤ) | b ∈ ξ₀} ∩
              {ξ₀ : Set (ℤ × ℤ) | ExistsDistinctInTargets (L'.map fun B ↦ B.erase b) ξ₀}) ≤
            (p : ℝ) * (L'.map fun B ↦ (#B : ℝ) * (p : ℝ)).prod := by
        intro b _
        have hfac := setBernoulli_real_inter_eq_mul_of_restrict (Set.univ : Set (ℤ × ℤ)) p
          (v₁ := ({b} : Set (ℤ × ℤ))) (v₂ := ({b}ᶜ : Set (ℤ × ℤ))) disjoint_compl_right
          (measurableSet_mem b)
          (measurableSet_existsDistinctInTargets (L'.map fun B ↦ B.erase b))
          (fun ξ₀ ↦ by simp)
          (fun ξ₀ ↦ existsDistinctInTargets_iff_inter_compl (by
            intro C hC; obtain ⟨B, _, rfl⟩ := List.mem_map.mp hC; exact Finset.notMem_erase b B) ξ₀)
        rw [hfac, probReal_mem_site]
        have hih := prob_existsDistinctInTargets_le_of_len p n
          (L'.map fun B ↦ B.erase b) (by simp [hlen'])
        have hprod_le : ((L'.map fun B ↦ B.erase b).map fun C ↦ (#C : ℝ) * (p : ℝ)).prod ≤
            (L'.map fun B ↦ (#B : ℝ) * (p : ℝ)).prod := by
          clear hfac hih hlen hlen' heq
          induction L' with
          | nil => simp
          | cons C M ihM =>
            simp only [List.map_cons, List.prod_cons]
            have hp : 0 ≤ (p : ℝ) := unitInterval.nonneg p
            have h1 : (#(C.erase b) : ℝ) * (p : ℝ) ≤ (#C : ℝ) * (p : ℝ) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_erase_le)) hp
            exact mul_le_mul h1 ihM (List.prod_nonneg fun x hx ↦ by
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (hih.trans hprod_le) (unitInterval.nonneg p)
      calc
        (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
            (⋃ b ∈ A, ({ξ₀ : Set (ℤ × ℤ) | b ∈ ξ₀} ∩
              {ξ₀ : Set (ℤ × ℤ) | ExistsDistinctInTargets (L'.map fun B ↦ B.erase b) ξ₀}))
          ≤ ∑ b ∈ A, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
              ({ξ₀ : Set (ℤ × ℤ) | b ∈ ξ₀} ∩
                {ξ₀ : Set (ℤ × ℤ) | ExistsDistinctInTargets (L'.map fun B ↦ B.erase b) ξ₀}) :=
              probReal_biUnion_finset_le p A _
        _ ≤ ∑ _b ∈ A, (p : ℝ) * (L'.map fun B ↦ (#B : ℝ) * (p : ℝ)).prod :=
              Finset.sum_le_sum hterm
        _ = ((A :: L').map fun B ↦ (#B : ℝ) * (p : ℝ)).prod := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Product-of-sizes upper bound for `ExistsDistinctInTargets L` under `setBer(Set.univ, p)`. -/
theorem prob_existsDistinctInTargets_le (p : unitInterval) (L : List (Finset (ℤ × ℤ))) :
    (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ : Set (ℤ × ℤ) | ExistsDistinctInTargets L ξ₀} ≤
      (L.map fun A ↦ (#A : ℝ) * (p : ℝ)).prod :=
  prob_existsDistinctInTargets_le_of_len p L.length L rfl

end DistinctTargets

/-! ### 2. Path reversal, suffix extraction, and turn-free vertical alignment -/

section PathReversalAndSuffix

private lemma stepHoriz_symm {u v : ℤ × ℤ} : StepHoriz u v ↔ StepHoriz v u := by
  simp only [stepHoriz_def, eq_comm (a := v.2)]
  rw [abs_sub_comm]

private lemma stepVert_symm {u v : ℤ × ℤ} : StepVert u v ↔ StepVert v u := by
  simp only [stepVert_def, eq_comm (a := v.1)]
  rw [abs_sub_comm]

private lemma isUnitStep_symm {u v : ℤ × ℤ} : IsUnitStep u v ↔ IsUnitStep v u := by
  simp only [isUnitStep_def, stepHoriz_symm, stepVert_symm]

private lemma reverse_isUnitStep {p : List (ℤ × ℤ)}
    (hstep : ∀ k (hk : k + 1 < p.length), IsUnitStep (p[k]'(by omega)) (p[k + 1]'hk)) :
    ∀ k (hk : k + 1 < p.reverse.length),
      IsUnitStep (p.reverse[k]'(by omega)) (p.reverse[k + 1]'hk) := by
  intro k hk
  rw [List.length_reverse] at hk
  simp only [List.getElem_reverse]
  have h1 : p.length - 1 - (k + 1) + 1 = p.length - 1 - k := by omega
  have hs := hstep (p.length - 1 - (k + 1)) (by omega)
  have heq : p[p.length - 1 - (k + 1) + 1]'(by omega) = p[p.length - 1 - k]'(by omega) := by
    congr 1
  rw [heq] at hs
  exact isUnitStep_symm.mpr hs

private lemma reverse_hasNoReversal {p : List (ℤ × ℤ)} (h : HasNoReversal p) :
    HasNoReversal p.reverse := by
  rw [hasNoReversal_def] at h ⊢
  intro i h1 h2
  rw [List.length_reverse] at h2
  simp only [List.getElem_reverse]
  have hrev := h (p.length - 1 - i) (by omega) (by omega)
  have heq1 : p[p.length - 1 - i - 1]'(by omega) = p[p.length - 1 - (i + 1)]'(by omega) := by
    congr 1
  have heq2 : p[p.length - 1 - i + 1]'(by omega) = p[p.length - 1 - (i - 1)]'(by omega) := by
    congr 1; omega
  rw [heq1, heq2] at hrev
  exact hrev.symm

private lemma isTurnAt_reverse_mp {p : List (ℤ × ℤ)} {i : ℕ} (h : IsTurnAt p.reverse i) :
    IsTurnAt p (p.length - 1 - i) := by
  simp only [isTurnAt_def, List.length_reverse] at h ⊢
  obtain ⟨h1, h2, htr⟩ := h
  refine ⟨by omega, by omega, ?_⟩
  simp only [List.getElem_reverse] at htr
  have heq0 : p[p.length - 1 - i - 1]'(by omega) = p[p.length - 1 - (i + 1)]'(by omega) := by
    congr 1
  have heq2 : p[p.length - 1 - i + 1]'(by omega) = p[p.length - 1 - (i - 1)]'(by omega) := by
    congr 1; omega
  rw [heq0, heq2]
  exact htr.elim (fun ⟨hh, hv⟩ ↦ Or.inr ⟨stepVert_symm.mp hv, stepHoriz_symm.mp hh⟩)
    (fun ⟨hv, hh⟩ ↦ Or.inl ⟨stepHoriz_symm.mp hh, stepVert_symm.mp hv⟩)

private lemma isTurnAt_reverse_iff {p : List (ℤ × ℤ)} {i : ℕ} (hi : i < p.length) :
    IsTurnAt p.reverse i ↔ IsTurnAt p (p.length - 1 - i) :=
  ⟨isTurnAt_reverse_mp, fun h ↦ by
    have h' := isTurnAt_reverse_mp (p := p.reverse) (i := p.length - 1 - i) (by simpa using h)
    have heq : p.length - 1 - (p.length - 1 - i) = i := by omega
    rwa [List.length_reverse, heq] at h'⟩

private lemma drop_isUnitPathOnSat {ρ : ℕ} {S A : Set (ℤ × ℤ)} {p : List (ℤ × ℤ)}
    (h : IsUnitPathOnSat ρ S A p) (m : ℕ) : IsUnitPathOnSat ρ S A (p.drop m) := by
  rw [isUnitPathOnSat_def] at h ⊢
  intro k hk
  rw [List.length_drop] at hk
  simp only [List.getElem_drop]
  have hs := h (m + k) (by omega)
  have heq : p[m + (k + 1)]'(by omega) = p[m + k + 1]'(by omega) := by congr 1
  rw [heq]
  exact hs

private lemma drop_hasNoReversal {p : List (ℤ × ℤ)} (h : HasNoReversal p) (m : ℕ) :
    HasNoReversal (p.drop m) := by
  rw [hasNoReversal_def] at h ⊢
  intro i h1 h2
  rw [List.length_drop] at h2
  simp only [List.getElem_drop]
  have hs := h (m + i) (by omega) (by omega)
  have heq1 : p[m + (i - 1)]'(by omega) = p[m + i - 1]'(by omega) := by congr 1; omega
  have heq2 : p[m + (i + 1)]'(by omega) = p[m + i + 1]'(by omega) := by congr 1
  rw [heq1, heq2]
  exact hs

private lemma isTurnAt_drop_iff {p : List (ℤ × ℤ)} {m j : ℕ} :
    IsTurnAt (p.drop m) j ↔ 1 ≤ j ∧ IsTurnAt p (m + j) := by
  simp only [isTurnAt_def, List.length_drop]
  constructor
  · rintro ⟨h1, h2, htr⟩
    refine ⟨h1, by omega, by omega, ?_⟩
    simp only [List.getElem_drop] at htr
    have heq1 : p[m + j - 1]'(by omega) = p[m + (j - 1)]'(by omega) := by congr 1; omega
    have heq2 : p[m + j + 1]'(by omega) = p[m + (j + 1)]'(by omega) := by congr 1
    rw [heq1, heq2]
    exact htr
  · rintro ⟨h1, _, h2, htr⟩
    refine ⟨h1, by omega, ?_⟩
    simp only [List.getElem_drop]
    have heq1 : p[m + (j - 1)]'(by omega) = p[m + j - 1]'(by omega) := by congr 1; omega
    have heq2 : p[m + (j + 1)]'(by omega) = p[m + j + 1]'(by omega) := by congr 1
    rw [heq1, heq2]
    exact htr

/-- A unit-step path on saturated lines with no turns ending at a vertex on an unsaturated
horizontal line must stay on the vertical line through its endpoint. -/
private lemma head_fst_eq_last_fst_of_no_turn {ρ : ℕ} {S A : Set (ℤ × ℤ)} {q : List (ℤ × ℤ)}
    (hq : q ≠ []) (hsat : IsUnitPathOnSat ρ S A q) (hno : ∀ j, ¬ IsTurnAt q j)
    (hunsat : ¬ IsSatHoriz ρ S A (q.getLast hq).2) :
    (q.head hq).1 = (q.getLast hq).1 := by
  have hpos : 0 < q.length := List.length_pos_of_ne_nil hq
  rw [isUnitPathOnSat_def] at hsat
  have hall_vert : ∀ k (hk : k + 1 < q.length), StepVert (q[k]'(by omega)) (q[k + 1]'hk) := by
    suffices ∀ d (hd : d < q.length - 1),
        StepVert (q[q.length - 2 - d]'(by omega)) (q[q.length - 2 - d + 1]'(by omega)) by
      intro k hk
      have h := this (q.length - 2 - k) (by omega)
      have heq1 : q[q.length - 2 - (q.length - 2 - k)]'(by omega) = q[k]'(by omega) := by
        congr 1; omega
      have heq2 : q[q.length - 2 - (q.length - 2 - k) + 1]'(by omega) = q[k + 1]'hk := by
        congr 1; omega
      rwa [heq1, heq2] at h
    intro d
    induction d with
    | zero =>
      intro hd
      rcases hsat (q.length - 2) (by omega) with ⟨hh, hsh⟩ | ⟨hv, _⟩
      · exfalso
        have hy : (q[q.length - 2]'(by omega)).2 = (q.getLast hq).2 := by
          rw [List.getLast_eq_getElem]
          have h1 := ((stepHoriz_def _ _).mp hh).2
          have heq : q[q.length - 2 + 1]'(by omega) = q[q.length - 1]'(by omega) := by
            congr 1; omega
          rw [heq] at h1
          exact h1.symm
        exact hunsat (hy ▸ hsh)
      · exact hv
    | succ d ih =>
      intro hd
      have hv_next := ih (by omega)
      rcases hsat (q.length - 2 - (d + 1)) (by omega) with ⟨hh, _⟩ | ⟨hv, _⟩
      · exfalso
        apply hno (q.length - 2 - d)
        rw [isTurnAt_def]
        refine ⟨by omega, by omega, Or.inl ⟨?_, ?_⟩⟩
        · have heq1 : q[q.length - 2 - d - 1]'(by omega) =
              q[q.length - 2 - (d + 1)]'(by omega) := by congr 1
          have heq2 : q[q.length - 2 - (d + 1) + 1]'(by omega) =
              q[q.length - 2 - d]'(by omega) := by congr 1; omega
          rw [heq1]; rwa [heq2] at hh
        · exact hv_next
      · exact hv
  have hconst : ∀ k (hk : k < q.length), (q[k]'hk).1 = (q[0]'hpos).1 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hv := (stepVert_def _ _).mp (hall_vert k hk)
      exact hv.1.trans (ih (by omega))
  rw [List.head_eq_getElem_zero, List.getLast_eq_getElem]
  exact (hconst (q.length - 1) (by omega)).symm

end PathReversalAndSuffix

/-! ### 3. Deterministic witness events and origin-occupation dichotomy -/

section DeterministicDichotomy

/-- Horizontal row `[-M, M] × {y}` inside `symBox M`. -/
def rowBox (M : ℕ) (y : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(M : ℤ)) (M : ℤ)).image fun x ↦ (x, y)

private lemma mem_rowBox {M : ℕ} {y : ℤ} {u : ℤ × ℤ} :
    u ∈ rowBox M y ↔ |u.1| ≤ (M : ℤ) ∧ u.2 = y := by
  simp only [rowBox, Finset.mem_image, Finset.mem_Icc, ← abs_le]
  exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ ⟨hx, rfl⟩, fun ⟨h1, h2⟩ ↦ ⟨u.1, h1, Prod.ext rfl h2.symm⟩⟩

theorem card_rowBox (M : ℕ) (y : ℤ) : #(rowBox M y) = 2 * M + 1 := by
  rw [rowBox, Finset.card_image_of_injective _ (fun a b h ↦ by injection h), Int.card_Icc]
  omega

/-- Parallel coordinates distinct from `y` within distance `5 * ρ`. -/
def closePar (ρ : ℕ) (y : ℤ) : Finset ℤ :=
  (Finset.Icc (y - (5 * ρ : ℤ)) (y + (5 * ρ : ℤ))).erase y

private lemma mem_closePar {ρ : ℕ} {y₁ y₂ : ℤ} :
    y₂ ∈ closePar ρ y₁ ↔ y₂ ≠ y₁ ∧ |y₂ - y₁| ≤ (5 * ρ : ℤ) := by
  simp only [closePar, Finset.mem_erase, Finset.mem_Icc, abs_le]
  omega

theorem card_closePar_le (ρ : ℕ) (y : ℤ) : #(closePar ρ y) ≤ 10 * ρ + 1 := by
  refine Finset.card_erase_le.trans ?_
  rw [Int.card_Icc]; omega

/-- Axis-aligned `ℓ∞`-box of radius `R` centered at `x`. -/
def boxNhd (R : ℕ) (x : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (x.1 - (R : ℤ)) (x.1 + (R : ℤ)) ×ˢ Finset.Icc (x.2 - (R : ℤ)) (x.2 + (R : ℤ))

private lemma mem_boxNhd {R : ℕ} {x z : ℤ × ℤ} :
    z ∈ boxNhd R x ↔ |z.1 - x.1| ≤ (R : ℤ) ∧ |z.2 - x.2| ≤ (R : ℤ) := by
  simp only [boxNhd, Finset.mem_product, Finset.mem_Icc, abs_le]
  omega

theorem card_boxNhd (R : ℕ) (x : ℤ × ℤ) : #(boxNhd R x) = (2 * R + 1) ^ 2 := by
  rw [boxNhd, Finset.card_product, Int.card_Icc, Int.card_Icc]
  have h1 : (x.1 + (R : ℤ) + 1 - (x.1 - (R : ℤ))).toNat = 2 * R + 1 := by omega
  have h2 : (x.2 + (R : ℤ) + 1 - (x.2 - (R : ℤ))).toNat = 2 * R + 1 := by omega
  rw [h1, h2, sq]

/-- Candidate merge vertices within `ℓ∞`-distance `4 * ρ` of the endpoints or turn vertices of
walk code `c₁` starting at `u₁`. -/
noncomputable def mergeCands (ρ : ℕ) (u₁ : ℤ × ℤ)
    (c₁ : ℕ × Fin 4 × Finset ℕ × Finset ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact boxNhd (4 * ρ) u₁ ∪ boxNhd (4 * ρ) (codeEnd u₁ c₁) ∪
    (codeTurnVerts u₁ c₁).toFinset.biUnion (boxNhd (4 * ρ))

theorem card_mergeCands_le (ρ : ℕ) (u₁ : ℤ × ℤ)
    (c₁ : ℕ × Fin 4 × Finset ℕ × Finset ℕ) :
    #(mergeCands ρ u₁ c₁) ≤ (#c₁.2.2.1 + 2) * (8 * ρ + 1) ^ 2 := by
  classical
  have hmul : 2 * (4 * ρ) = 8 * ρ := by omega
  have h1 : #(boxNhd (4 * ρ) u₁) = (8 * ρ + 1) ^ 2 := by rw [card_boxNhd, hmul]
  have h2 : #(boxNhd (4 * ρ) (codeEnd u₁ c₁)) = (8 * ρ + 1) ^ 2 := by rw [card_boxNhd, hmul]
  have h3 : #((codeTurnVerts u₁ c₁).toFinset.biUnion (boxNhd (4 * ρ))) ≤
      #c₁.2.2.1 * (8 * ρ + 1) ^ 2 := by
    calc
      #((codeTurnVerts u₁ c₁).toFinset.biUnion (boxNhd (4 * ρ)))
        ≤ ∑ w ∈ (codeTurnVerts u₁ c₁).toFinset, #(boxNhd (4 * ρ) w) := Finset.card_biUnion_le
      _ = #((codeTurnVerts u₁ c₁).toFinset) * (8 * ρ + 1) ^ 2 := by
            simp [card_boxNhd, hmul]
      _ ≤ (codeTurnVerts u₁ c₁).length * (8 * ρ + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (List.toFinset_card_le _)
      _ = #c₁.2.2.1 * (8 * ρ + 1) ^ 2 := by rw [codeTurnVerts_length]
  calc
    #(mergeCands ρ u₁ c₁)
      ≤ #(boxNhd (4 * ρ) u₁ ∪ boxNhd (4 * ρ) (codeEnd u₁ c₁)) +
          #((codeTurnVerts u₁ c₁).toFinset.biUnion (boxNhd (4 * ρ))) := Finset.card_union_le _ _
    _ ≤ (#(boxNhd (4 * ρ) u₁) + #(boxNhd (4 * ρ) (codeEnd u₁ c₁))) +
          #((codeTurnVerts u₁ c₁).toFinset.biUnion (boxNhd (4 * ρ))) :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ ((8 * ρ + 1) ^ 2 + (8 * ρ + 1) ^ 2) + #c₁.2.2.1 * (8 * ρ + 1) ^ 2 := by
          rw [h1, h2]; exact Nat.add_le_add_left h3 _
    _ = (#c₁.2.2.1 + 2) * (8 * ρ + 1) ^ 2 := by ring

/-- Target list for a reversed transmissive path starting at `u` with walk code `c`. -/
noncomputable def transPathTargets (ρ : ℕ) (u : ℤ × ℤ)
    (c : ℕ × Fin 4 × Finset ℕ × Finset ℕ) : List (Finset (ℤ × ℤ)) :=
  crossNhd ρ (codeEnd u c) :: crossNhd ρ (codeEnd u c) :: suffixTargets ρ u c

theorem transPathTargets_def (ρ : ℕ) (u : ℤ × ℤ)
    (c : ℕ × Fin 4 × Finset ℕ × Finset ℕ) :
    transPathTargets ρ u c =
      crossNhd ρ (codeEnd u c) :: crossNhd ρ (codeEnd u c) :: suffixTargets ρ u c := by
  unfold transPathTargets; rfl

/-- Step 2 witness event: a transmissive path of length `≤ N` ending at `(0, 0)`. -/
def EventStep2 (ρ N : ℕ) : Set (Set (ℤ × ℤ)) :=
  ⋃ c ∈ allWalkCodes N, {ξ₀ | ExistsDistinctInTargets (transPathTargets ρ (0, 0) c) ξ₀}

theorem eventStep2_def (ρ N : ℕ) :
    EventStep2 ρ N =
      ⋃ c ∈ allWalkCodes N, {ξ₀ | ExistsDistinctInTargets (transPathTargets ρ (0, 0) c) ξ₀} := by
  unfold EventStep2; rfl

/-- Close horizontal saturation event: `(BB1) + (BB2)`. -/
def EventBB (ρ M : ℕ) : Set (Set (ℤ × ℤ)) :=
  ⋃ y₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ⋃ y₂ ∈ closePar ρ y₁,
    ⋃ u₁ ∈ rowBox M y₁, ⋃ u₂ ∈ rowBox M y₂,
      {ξ₀ | ExistsDistinctInTargets
        [{u₁}, crossHorizNhd (2 * ρ) u₁, {u₂}, crossHorizNhd (2 * ρ) u₂] ξ₀}

theorem eventBB_def (ρ M : ℕ) :
    EventBB ρ M = ⋃ y₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ⋃ y₂ ∈ closePar ρ y₁,
      ⋃ u₁ ∈ rowBox M y₁, ⋃ u₂ ∈ rowBox M y₂,
        {ξ₀ | ExistsDistinctInTargets
          [{u₁}, crossHorizNhd (2 * ρ) u₁, {u₂}, crossHorizNhd (2 * ρ) u₂] ξ₀} := by
  unfold EventBB; rfl

/-- Close horizontal saturation event: disjoint `(BB1) + (RB2)`. -/
def EventBBRBDisj (ρ M N : ℕ) : Set (Set (ℤ × ℤ)) :=
  ⋃ y₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ⋃ y₂ ∈ closePar ρ y₁,
    ⋃ u₁ ∈ rowBox M y₁, ⋃ u₂ ∈ rowBox M y₂, ⋃ c ∈ allWalkCodes N,
      {ξ₀ | ExistsDistinctInTargets
        ([{u₁}, crossHorizNhd (2 * ρ) u₁, crossHorizNhd (2 * ρ) u₂] ++
          transPathTargets ρ u₂ c) ξ₀}

theorem eventBBRBDisj_def (ρ M N : ℕ) :
    EventBBRBDisj ρ M N = ⋃ y₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ⋃ y₂ ∈ closePar ρ y₁,
      ⋃ u₁ ∈ rowBox M y₁, ⋃ u₂ ∈ rowBox M y₂, ⋃ c ∈ allWalkCodes N,
        {ξ₀ | ExistsDistinctInTargets
          ([{u₁}, crossHorizNhd (2 * ρ) u₁, crossHorizNhd (2 * ρ) u₂] ++
            transPathTargets ρ u₂ c) ξ₀} := by
  unfold EventBBRBDisj; rfl

/-- Close horizontal saturation event: overlapping `(BB1) + (RB2)` with turn-free suffix. -/
def EventBBRBHitStraight (ρ M : ℕ) : Set (Set (ℤ × ℤ)) :=
  ⋃ y₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ⋃ y₂ ∈ closePar ρ y₁,
    ⋃ u₁ ∈ rowBox M y₁, ⋃ z ∈ boxNhd (4 * ρ) u₁,
      {ξ₀ | ExistsDistinctInTargets
        [{u₁}, crossHorizNhd (2 * ρ) u₁, crossHorizNhd (2 * ρ) (z.1, y₂)] ξ₀}

theorem eventBBRBHitStraight_def (ρ M : ℕ) :
    EventBBRBHitStraight ρ M = ⋃ y₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ⋃ y₂ ∈ closePar ρ y₁,
      ⋃ u₁ ∈ rowBox M y₁, ⋃ z ∈ boxNhd (4 * ρ) u₁,
        {ξ₀ | ExistsDistinctInTargets
          [{u₁}, crossHorizNhd (2 * ρ) u₁, crossHorizNhd (2 * ρ) (z.1, y₂)] ξ₀} := by
  unfold EventBBRBHitStraight; rfl

/-- Close horizontal saturation event: overlapping `(BB1) + (RB2)` with turning suffix. -/
def EventBBRBHitTurn (ρ M N : ℕ) : Set (Set (ℤ × ℤ)) :=
  ⋃ y₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ⋃ y₂ ∈ closePar ρ y₁,
    ⋃ u₁ ∈ rowBox M y₁, ⋃ z ∈ boxNhd (4 * ρ) u₁,
      ⋃ u₂ ∈ rowBox M y₂, ⋃ c ∈ suffixCodes N z u₂,
        {ξ₀ | ExistsDistinctInTargets
          ([{u₁}, crossHorizNhd (2 * ρ) u₁, crossHorizNhd (2 * ρ) u₂] ++
            suffixTargets ρ z c) ξ₀}

theorem eventBBRBHitTurn_def (ρ M N : ℕ) :
    EventBBRBHitTurn ρ M N = ⋃ y₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ⋃ y₂ ∈ closePar ρ y₁,
      ⋃ u₁ ∈ rowBox M y₁, ⋃ z ∈ boxNhd (4 * ρ) u₁,
        ⋃ u₂ ∈ rowBox M y₂, ⋃ c ∈ suffixCodes N z u₂,
          {ξ₀ | ExistsDistinctInTargets
            ([{u₁}, crossHorizNhd (2 * ρ) u₁, crossHorizNhd (2 * ρ) u₂] ++
              suffixTargets ρ z c) ξ₀} := by
  unfold EventBBRBHitTurn; rfl

/-- Close horizontal saturation event: disjoint `(RB1) + (RB2)` (`G_1`). -/
def EventRBRBDisj (ρ M N : ℕ) : Set (Set (ℤ × ℤ)) :=
  ⋃ y₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ⋃ y₂ ∈ closePar ρ y₁,
    ⋃ u₁ ∈ rowBox M y₁, ⋃ u₂ ∈ rowBox M y₂, ⋃ c₁ ∈ allWalkCodes N, ⋃ c₂ ∈ allWalkCodes N,
      {ξ₀ | ExistsDistinctInTargets
        ((crossHorizNhd (2 * ρ) u₁ :: transPathTargets ρ u₁ c₁) ++
          (crossHorizNhd (2 * ρ) u₂ :: transPathTargets ρ u₂ c₂)) ξ₀}

theorem eventRBRBDisj_def (ρ M N : ℕ) :
    EventRBRBDisj ρ M N = ⋃ y₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ⋃ y₂ ∈ closePar ρ y₁,
      ⋃ u₁ ∈ rowBox M y₁, ⋃ u₂ ∈ rowBox M y₂, ⋃ c₁ ∈ allWalkCodes N, ⋃ c₂ ∈ allWalkCodes N,
        {ξ₀ | ExistsDistinctInTargets
          ((crossHorizNhd (2 * ρ) u₁ :: transPathTargets ρ u₁ c₁) ++
            (crossHorizNhd (2 * ρ) u₂ :: transPathTargets ρ u₂ c₂)) ξ₀} := by
  unfold EventRBRBDisj; rfl

/-- Close horizontal saturation event: merged `(RB1) + (RB2)/(BB2)` with turn-free suffix. -/
def EventMergeStraight (ρ M N : ℕ) : Set (Set (ℤ × ℤ)) :=
  ⋃ y₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ⋃ y₂ ∈ closePar ρ y₁,
    ⋃ u₁ ∈ rowBox M y₁, ⋃ c₁ ∈ allWalkCodes N, ⋃ z ∈ mergeCands ρ u₁ c₁,
      {ξ₀ | ExistsDistinctInTargets
        ((crossHorizNhd (2 * ρ) u₁ :: transPathTargets ρ u₁ c₁) ++
          [crossHorizNhd (2 * ρ) (z.1, y₂)]) ξ₀}

theorem eventMergeStraight_def (ρ M N : ℕ) :
    EventMergeStraight ρ M N = ⋃ y₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ⋃ y₂ ∈ closePar ρ y₁,
      ⋃ u₁ ∈ rowBox M y₁, ⋃ c₁ ∈ allWalkCodes N, ⋃ z ∈ mergeCands ρ u₁ c₁,
        {ξ₀ | ExistsDistinctInTargets
          ((crossHorizNhd (2 * ρ) u₁ :: transPathTargets ρ u₁ c₁) ++
            [crossHorizNhd (2 * ρ) (z.1, y₂)]) ξ₀} := by
  unfold EventMergeStraight; rfl

/-- Close horizontal saturation event: merged `(RB1) + (RB2)` with turning suffix (`G_2`). -/
def EventMergeTurn (ρ M N : ℕ) : Set (Set (ℤ × ℤ)) :=
  ⋃ y₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ⋃ y₂ ∈ closePar ρ y₁,
    ⋃ u₁ ∈ rowBox M y₁, ⋃ c₁ ∈ allWalkCodes N, ⋃ z ∈ mergeCands ρ u₁ c₁,
      ⋃ u₂ ∈ rowBox M y₂, ⋃ c₂ ∈ suffixCodes N z u₂,
        {ξ₀ | ExistsDistinctInTargets
          ((crossHorizNhd (2 * ρ) u₁ :: transPathTargets ρ u₁ c₁) ++
            (crossHorizNhd (2 * ρ) u₂ :: suffixTargets ρ z c₂)) ξ₀}

theorem eventMergeTurn_def (ρ M N : ℕ) :
    EventMergeTurn ρ M N = ⋃ y₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ⋃ y₂ ∈ closePar ρ y₁,
      ⋃ u₁ ∈ rowBox M y₁, ⋃ c₁ ∈ allWalkCodes N, ⋃ z ∈ mergeCands ρ u₁ c₁,
        ⋃ u₂ ∈ rowBox M y₂, ⋃ c₂ ∈ suffixCodes N z u₂,
          {ξ₀ | ExistsDistinctInTargets
            ((crossHorizNhd (2 * ρ) u₁ :: transPathTargets ρ u₁ c₁) ++
              (crossHorizNhd (2 * ρ) u₂ :: suffixTargets ρ z c₂)) ξ₀} := by
  unfold EventMergeTurn; rfl

/-- Union of all seven horizontal close-parallel-saturation witness events. -/
def HorizCloseSatEvent (ρ M N : ℕ) : Set (Set (ℤ × ℤ)) :=
  EventBB ρ M ∪ EventBBRBDisj ρ M N ∪ EventBBRBHitStraight ρ M ∪ EventBBRBHitTurn ρ M N ∪
    EventRBRBDisj ρ M N ∪ EventMergeStraight ρ M N ∪ EventMergeTurn ρ M N

theorem horizCloseSatEvent_def (ρ M N : ℕ) :
    HorizCloseSatEvent ρ M N =
      EventBB ρ M ∪ EventBBRBDisj ρ M N ∪ EventBBRBHitStraight ρ M ∪ EventBBRBHitTurn ρ M N ∪
        EventRBRBDisj ρ M N ∪ EventMergeStraight ρ M N ∪ EventMergeTurn ρ M N := by
  unfold HorizCloseSatEvent; rfl

/-- Measurability of `HorizCloseSatEvent ρ M N`. -/
theorem measurableSet_horizCloseSatEvent (ρ M N : ℕ) :
    MeasurableSet (HorizCloseSatEvent ρ M N) := by
  have hm := measurableSet_existsDistinctInTargets
  have hU {α : Type} (s : Finset α) (f : α → Set (Set (ℤ × ℤ)))
      (hf : ∀ a ∈ s, MeasurableSet (f a)) : MeasurableSet (⋃ a ∈ s, f a) :=
    Finset.measurableSet_biUnion s hf
  have h1 : MeasurableSet (EventBB ρ M) := by
    rw [eventBB_def]; exact hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hm _
  have h2 : MeasurableSet (EventBBRBDisj ρ M N) := by
    rw [eventBBRBDisj_def]
    exact hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hm _
  have h3 : MeasurableSet (EventBBRBHitStraight ρ M) := by
    rw [eventBBRBHitStraight_def]
    exact hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hm _
  have h4 : MeasurableSet (EventBBRBHitTurn ρ M N) := by
    rw [eventBBRBHitTurn_def]
    exact hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦
      hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hm _
  have h5 : MeasurableSet (EventRBRBDisj ρ M N) := by
    rw [eventRBRBDisj_def]
    exact hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦
      hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hm _
  have h6 : MeasurableSet (EventMergeStraight ρ M N) := by
    rw [eventMergeStraight_def]
    exact hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hm _
  have h7 : MeasurableSet (EventMergeTurn ρ M N) := by
    rw [eventMergeTurn_def]
    exact hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦
      hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hU _ _ fun _ _ ↦ hm _
  rw [horizCloseSatEvent_def]
  exact (((((h1.union h2).union h3).union h4).union h5).union h6).union h7

/-- Encode a transmissive path `p` ending at `u` into a reversed walk code `c ∈ allWalkCodes N`
together with its pairwise distinct list of black sites `bs` matching `transPathTargets ρ u c`. -/
private lemma encode_transmissive_path {ρ N : ℕ} {S A ξ₀ : Set (ℤ × ℤ)}
    {p : List (ℤ × ℤ)} {b₁ b₂ u : ℤ × ℤ} {turnB : ℕ → ℤ × ℤ}
    (ht : IsTransmissivePath ρ S A ξ₀ p b₁ b₂ turnB)
    (hlast : ∃ hp : p ≠ [], p.getLast hp = u) (hlen : p.length - 1 ≤ N) :
    ∃ c ∈ allWalkCodes N, ∃ (bs : List (ℤ × ℤ))
      (hlen_bs : bs.length = (transPathTargets ρ u c).length),
      bs.Nodup ∧
      (∀ b ∈ bs, b ∈ ξ₀ ∧ OnSatLine ρ S A b) ∧
      (∀ b ∈ bs, b = b₁ ∨ b = b₂ ∨ ∃ i, IsTurnAt p i ∧ b = turnB i) ∧
      (∀ (j : ℕ) (hj : j < (transPathTargets ρ u c).length),
        bs[j]'(hlen_bs ▸ hj) ∈ (transPathTargets ρ u c)[j]'hj) ∧
      (∀ b ∈ bs, ∀ z : ℤ × ℤ, b ∈ crossNhd (2 * ρ) z → z ∈ mergeCands ρ u c) := by
  classical
  obtain ⟨hp, hunit, hnorev, hb₁ξ, hb₂ξ, hb12, hb₁n, hb₂n, hb₁s, hb₂s, htb, htb_inj⟩ :=
    (isTransmissivePath_def ρ S A ξ₀ p b₁ b₂ turnB).mp ht
  obtain ⟨_, hlast_eq⟩ := hlast
  have hstep_p : ∀ k (hk : k + 1 < p.length), IsUnitStep (p[k]'(by omega)) (p[k + 1]'hk) := by
    rw [isUnitPathOnSat_def] at hunit
    intro k hk; rw [isUnitStep_def]
    exact (hunit k hk).imp And.left And.left
  let q := p.reverse
  have hq : q ≠ [] := by simp [q, hp]
  have hq_head : q.head hq = u := by simp [q, List.head_reverse, hlast_eq]
  have hq_last : q.getLast hq = p.head hp := by simp [q, List.getLast_reverse]
  obtain ⟨c, hc_mem, _, hc_end, tIdx, htIdx_nd, htIdx_iff, htlen, hverts⟩ :=
    exists_walkCode_of_unit_path (N := N) hq (reverse_isUnitStep hstep_p)
      (reverse_hasNoReversal hnorev) (by simpa [q] using hlen)
  generalize hw : q.head hq = w at hc_end htlen hverts
  rw [hq_head] at hw; subst hw
  rw [hq_last] at hc_end
  let turnSites : List (ℤ × ℤ) := tIdx.map fun idx ↦ turnB (p.length - 1 - idx)
  have htIdx_turn : ∀ idx ∈ tIdx, idx < p.length ∧ IsTurnAt p (p.length - 1 - idx) := by
    intro idx hidx
    have hqt : IsTurnAt q idx := (htIdx_iff idx).mpr hidx
    have hlt : idx < p.length := by
      have ⟨_, h2, _⟩ := (isTurnAt_def q idx).mp hqt
      simp only [q, List.length_reverse] at h2; omega
    exact ⟨hlt, (isTurnAt_reverse_iff hlt).mp hqt⟩
  have hturnSites_nd : turnSites.Nodup := by
    rw [List.nodup_map_iff_inj_on htIdx_nd]
    intro a ha b hb heq
    have ⟨ha_lt, ha_t⟩ := htIdx_turn a ha
    have ⟨hb_lt, hb_t⟩ := htIdx_turn b hb
    by_contra hne
    rcases lt_or_gt_of_ne (show p.length - 1 - a ≠ p.length - 1 - b by omega) with hlt | hgt
    · exact htb_inj _ _ hlt ha_t hb_t heq
    · exact htb_inj _ _ hgt hb_t ha_t heq.symm
  have hb₁_notMem : b₁ ∉ turnSites := by
    rintro hmem
    obtain ⟨idx, hidx, heq⟩ := List.mem_map.mp hmem
    exact (htb _ (htIdx_turn idx hidx).2).2.2.2.1 heq
  have hb₂_notMem : b₂ ∉ turnSites := by
    rintro hmem
    obtain ⟨idx, hidx, heq⟩ := List.mem_map.mp hmem
    exact (htb _ (htIdx_turn idx hidx).2).2.2.2.2 heq
  let bs : List (ℤ × ℤ) := b₁ :: b₂ :: turnSites
  have hbs_len : bs.length = (transPathTargets ρ u c).length := by
    simp [bs, turnSites, transPathTargets, suffixTargets_def, htlen]
  have hbs_nd : bs.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hb₂_notMem, hturnSites_nd⟩⟩
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hb12 rfl
    · exact hb₁_notMem hmem'
  refine ⟨c, hc_mem, bs, hbs_len, hbs_nd, ?_, ?_, ?_, ?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨hb₁ξ, hb₁s⟩
    · rcases List.mem_cons.mp hb' with rfl | hb''
      · exact ⟨hb₂ξ, hb₂s⟩
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hb''
        have h := htb _ (htIdx_turn idx hidx).2
        exact ⟨h.1, h.2.2.1⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact Or.inl rfl
    · rcases List.mem_cons.mp hb' with rfl | hb''
      · exact Or.inr (Or.inl rfl)
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hb''
        exact Or.inr (Or.inr ⟨p.length - 1 - idx, (htIdx_turn idx hidx).2, rfl⟩)
  · intro j hj
    cases j with
    | zero => simpa [bs, transPathTargets, hc_end] using hb₁n
    | succ j' =>
      cases j' with
      | zero => simpa [bs, transPathTargets, hc_end] using hb₂n
      | succ j'' =>
        have hj'' : j'' < tIdx.length := by
          simp only [transPathTargets, suffixTargets_def, List.length_cons, List.length_map] at hj
          omega
        obtain ⟨hqlt, hveq⟩ := hverts j'' hj''
        have hidx_mem : tIdx[j'']'hj'' ∈ tIdx := List.getElem_mem hj''
        have ⟨hlt, ht_p⟩ := htIdx_turn (tIdx[j'']'hj'') hidx_mem
        have hbn := (htb _ ht_p).2.1 (by omega)
        have hq_eq : q[tIdx[j'']'hj'']'hqlt = p[p.length - 1 - tIdx[j'']'hj'']'(by omega) := by
          simp [q, List.getElem_reverse]
        rw [hq_eq] at hveq
        have htar_eq : (transPathTargets ρ u c)[j'' + 2]'hj =
            crossNhd (2 * ρ) ((codeTurnVerts u c)[j'']'(htlen ▸ hj'')) := by
          simp [transPathTargets, suffixTargets_def]
        rw [htar_eq, hveq]
        simpa [bs, turnSites] using hbn
  · intro b hb z hbz
    have hdist_bz : |z.1 - b.1| ≤ (2 * ρ : ℤ) ∧ |z.2 - b.2| ≤ (2 * ρ : ℤ) := by
      rcases mem_crossNhd.mp hbz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by rw [abs_sub_comm]; exact h1, by rw [h2, sub_self, abs_zero]; omega⟩
      · exact ⟨by rw [h1, sub_self, abs_zero]; omega, by rw [abs_sub_comm]; exact h2⟩
    have htri : ∀ {r : ℕ} {v : ℤ × ℤ}, r ≤ 2 * ρ → b ∈ crossNhd r v → z ∈ boxNhd (4 * ρ) v := by
      intro r v hr hbv
      rw [mem_boxNhd]
      rcases hdist_bz with ⟨hd1, hd2⟩
      rcases mem_crossNhd.mp hbv with ⟨ha, hb2⟩ | ⟨ha, hb2⟩
      · rw [abs_le] at hd1 hd2 ha; rw [abs_le, abs_le]; exact ⟨by omega, by omega⟩
      · rw [abs_le] at hd1 hd2 hb2; rw [abs_le, abs_le]; exact ⟨by omega, by omega⟩
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hc_end ▸ htri (by omega) hb₁n))
    · rcases List.mem_cons.mp hb' with rfl | hb''
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hc_end ▸ htri (by omega) hb₂n))
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hb''
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hidx
        obtain ⟨hqlt, hveq⟩ := hverts j hj
        have ⟨hlt, ht_p⟩ := htIdx_turn (tIdx[j]'hj) (List.getElem_mem hj)
        have hq_eq : q[tIdx[j]'hj]'hqlt = p[p.length - 1 - tIdx[j]'hj]'(by omega) := by
          simp [q, List.getElem_reverse]
        rw [hq_eq] at hveq
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨(codeTurnVerts u c)[j]'(htlen ▸ hj), List.mem_toFinset.mpr (List.getElem_mem _),
            hveq ▸ htri le_rfl ((htb _ ht_p).2.1 (by omega))⟩)

/-- Saturation trichotomy at the first time `s` a horizontal line `y` becomes saturated in
`(symBox M, A_s)` while `NoCloseParallelSat` holds at `s - 1`: either `(BB)` (two close black
sites on `y`) or `(RB)` (a red site `u` with a transmissive path of length `≤ (s - 1) * ρ` plus a
close black site `v` on `y` not on any saturated line of `A_{s - 1}`). -/
private lemma first_horiz_sat_cases {ρ M s : ℕ} {ξ₀ : Set (ℤ × ℤ)} {y : ℤ}
    (hsat : IsSatHoriz ρ (symBox M : Set (ℤ × ℤ))
      (crossGrowthOn (lineGrowthZeroSet 2 2) ρ (symBox M : Set (ℤ × ℤ)) ξ₀ s) y)
    (hmin : ∀ s' < s, ¬ IsSatHoriz ρ (symBox M : Set (ℤ × ℤ))
      (crossGrowthOn (lineGrowthZeroSet 2 2) ρ (symBox M : Set (ℤ × ℤ)) ξ₀ s') y)
    (hno : 1 ≤ s → NoCloseParallelSat ρ (symBox M : Set (ℤ × ℤ))
      (crossGrowthOn (lineGrowthZeroSet 2 2) ρ (symBox M : Set (ℤ × ℤ)) ξ₀ (s - 1))) :
    |y| ≤ (M : ℤ) ∧
      ((∃ u ∈ rowBox M y, ∃ v ∈ crossHorizNhd (2 * ρ) u, u ≠ v ∧ u ∈ ξ₀ ∧ v ∈ ξ₀) ∨
       (1 ≤ s ∧ ∃ u ∈ rowBox M y, ∃ v ∈ crossHorizNhd (2 * ρ) u, u ≠ v ∧ v ∈ ξ₀ ∧
         ¬ OnSatLine ρ (symBox M : Set (ℤ × ℤ))
           (crossGrowthOn (lineGrowthZeroSet 2 2) ρ (symBox M : Set (ℤ × ℤ)) ξ₀ (s - 1)) v ∧
         ∃ p b₁ b₂ turnB,
           IsTransmissivePath ρ (symBox M : Set (ℤ × ℤ))
             (crossGrowthOn (lineGrowthZeroSet 2 2) ρ (symBox M : Set (ℤ × ℤ)) ξ₀ (s - 1)) ξ₀
             p b₁ b₂ turnB ∧
           (∃ hp : p ≠ [], p.getLast hp = u) ∧ p.length - 1 ≤ (s - 1) * ρ)) := by
  classical
  set S : Set (ℤ × ℤ) := (symBox M : Set (ℤ × ℤ))
  set A : ℕ → Set (ℤ × ℤ) := fun k ↦ crossGrowthOn (lineGrowthZeroSet 2 2) ρ S ξ₀ k
  obtain ⟨x, hxS, hcnt⟩ := (isSatHoriz_def ρ S (A s) y).mp hsat
  have hyM : |y| ≤ (M : ℤ) := (mem_symBox.mp (Finset.mem_coe.mp hxS)).2
  obtain ⟨u, huA, v, hvA, huv, hun, hvn⟩ := two_le_crossHorizCount_iff.mp hcnt
  have huS : u ∈ symBox M := Finset.mem_coe.mp (crossGrowthOn_subset _ _ _ _ _ huA)
  have hvS : v ∈ symBox M := Finset.mem_coe.mp (crossGrowthOn_subset _ _ _ _ _ hvA)
  have hu_n := mem_crossHorizNhd.mp hun
  have hv_n := mem_crossHorizNhd.mp hvn
  have huy : u.2 = y := hu_n.2
  have hvy : v.2 = y := hv_n.2
  have hu_row : u ∈ rowBox M y := mem_rowBox.mpr ⟨(mem_symBox.mp huS).1, huy⟩
  have hv_row : v ∈ rowBox M y := mem_rowBox.mpr ⟨(mem_symBox.mp hvS).1, hvy⟩
  have hv_nhd : v ∈ crossHorizNhd (2 * ρ) u := by
    rw [mem_crossHorizNhd]; rw [abs_le] at hu_n hv_n ⊢
    exact ⟨by omega, hvy.trans huy.symm⟩
  have hu_nhd : u ∈ crossHorizNhd (2 * ρ) v := by
    rw [mem_crossHorizNhd]; rw [abs_le] at hu_n hv_n ⊢
    exact ⟨by omega, huy.trans hvy.symm⟩
  refine ⟨hyM, ?_⟩
  cases s with
  | zero =>
    dsimp only [A] at huA hvA
    rw [crossGrowthOn_zero] at huA hvA
    exact Or.inl ⟨u, hu_row, v, hv_nhd, huv, huA.1, hvA.1⟩
  | succ s' =>
    have hs1 : 1 ≤ s' + 1 := Nat.succ_pos _
    have hno' := hno hs1
    simp only [Nat.add_sub_cancel] at hno'
    have hunsat : ¬ IsSatHoriz ρ S (A s') y := hmin s' (Nat.lt_succ_self s')
    have hred_vert : ∀ w ∈ A (s' + 1), w ∉ ξ₀ → w.2 = y → IsSatVert ρ S (A s') w.1 := by
      intro w hw hw0 hwy
      have hex : ∃ k, w ∈ A k := ⟨s' + 1, hw⟩
      let k₀ := Nat.find hex
      have hk₀ : w ∈ A k₀ := Nat.find_spec hex
      have hk₀_le : k₀ ≤ s' + 1 := Nat.find_min' hex hw
      have hk₀_pos : 1 ≤ k₀ := by
        by_contra h0
        have heq0 : k₀ = 0 := by omega
        dsimp only [A] at hk₀
        rw [heq0, crossGrowthOn_zero] at hk₀
        exact hw0 hk₀.1
      have hk₀_prev : w ∉ A (k₀ - 1) := Nat.find_min hex (by omega)
      have hk₀_succ : A k₀ = crossStep (lineGrowthZeroSet 2 2) ρ (A (k₀ - 1)) ∩ S := by
        have h := crossGrowthOn_succ (lineGrowthZeroSet 2 2) ρ S ξ₀ (k₀ - 1)
        simpa [A, Nat.sub_add_cancel hk₀_pos] using h
      rw [hk₀_succ] at hk₀
      have hstep := (mem_crossStep.mp hk₀.1).resolve_left hk₀_prev
      simp only [mem_lineGrowthZeroSet, not_and_or, not_lt] at hstep
      have hsub : A (k₀ - 1) ⊆ A s' := crossGrowthOn_mono_time _ _ _ _ (by omega)
      rcases hstep with hh | hv
      · exfalso
        have hw_eq : (w.1, y) = w := Prod.ext rfl hwy.symm
        exact hunsat ((isSatHoriz_def _ _ _ _).mpr
          ⟨w.1, hw_eq.symm ▸ hk₀.2, hw_eq.symm ▸ (hh.trans (crossHorizCount_mono ρ w hsub))⟩)
      · exact (isSatVert_def _ _ _ _).mpr
          ⟨w.2, hk₀.2, hv.trans (crossVertCount_mono ρ w hsub)⟩
    have hrb : ∀ {r b : ℤ × ℤ}, r ∈ A (s' + 1) → r ∉ ξ₀ → r ∈ rowBox M y → r.2 = y →
        b ∈ crossHorizNhd (2 * ρ) r → r ≠ b → b ∈ ξ₀ → b.2 = y →
        (1 ≤ s' + 1 ∧ ∃ u ∈ rowBox M y, ∃ v ∈ crossHorizNhd (2 * ρ) u, u ≠ v ∧ v ∈ ξ₀ ∧
          ¬ OnSatLine ρ S (A s') v ∧
          ∃ p b₁ b₂ turnB, IsTransmissivePath ρ S (A s') ξ₀ p b₁ b₂ turnB ∧
            (∃ hp : p ≠ [], p.getLast hp = u) ∧ p.length - 1 ≤ (s' + 1 - 1) * ρ) := by
      intro r b hrA hr0 hr_row hry hb_nhd hrb_ne hb0 hby
      have hr_satV : IsSatVert ρ S (A s') r.1 := hred_vert r hrA hr0 hry
      have hb_notOnSat : ¬ OnSatLine ρ S (A s') b := by
        rw [onSatLine_def]; rintro (hH | hV)
        · exact hunsat (hby ▸ hH)
        · have hne1 : b.1 ≠ r.1 := fun h1 ↦ hrb_ne.symm (Prod.ext h1 (hby.trans hry.symm))
          have hgt := ((noCloseParallelSat_def ρ S (A s')).mp hno').2 b.1 r.1 hV hr_satV hne1
          have hab := (mem_crossHorizNhd.mp hb_nhd).1
          omega
      obtain ⟨p, b₁, b₂, turnB, ht, hlast, hlen⟩ :=
        exists_isTransmissivePath_of_mem_crossGrowthOn (t := s' + 1) (s := s' + 1)
          hs1 le_rfl (by simpa using hno') hrA hr0
      exact ⟨hs1, r, hr_row, b, hb_nhd, hrb_ne, hb0, hb_notOnSat,
        p, b₁, b₂, turnB, ht, hlast, hlen⟩
    by_cases hu0 : u ∈ ξ₀
    · by_cases hv0 : v ∈ ξ₀
      · exact Or.inl ⟨u, hu_row, v, hv_nhd, huv, hu0, hv0⟩
      · exact Or.inr (hrb hvA hv0 hv_row hvy hu_nhd huv.symm hu0 huy)
    · by_cases hv0 : v ∈ ξ₀
      · exact Or.inr (hrb huA hu0 hu_row huy hv_nhd huv hv0 hvy)
      · exfalso
        have hu_satV : IsSatVert ρ S (A s') u.1 := hred_vert u huA hu0 huy
        have hv_satV : IsSatVert ρ S (A s') v.1 := hred_vert v hvA hv0 hvy
        have hne1 : u.1 ≠ v.1 := fun h1 ↦ huv (Prod.ext h1 (huy.trans hvy.symm))
        have hgt := ((noCloseParallelSat_def ρ S (A s')).mp hno').2 u.1 v.1 hu_satV hv_satV hne1
        have hab := (mem_crossHorizNhd.mp hu_nhd).1
        omega

/-- Maximal-overlap suffix extraction: given a forbidden set `U` of already-used black sites and a
transmissive path `p₂` ending at `u₂` (on an unsaturated horizontal line `y₂`) whose black sites
intersect `U`, we extract a merge vertex `z = p₂[m]` close to some `b* ∈ U` and either `u₂.1 = z.1`
(no turns after `m`) or a suffix code `c₂ ∈ suffixCodes N z u₂` whose turn black sites are disjoint
from `U ∪ {v₂}`. -/
private lemma suffix_split_of_overlap {ρ N : ℕ} {S A ξ₀ : Set (ℤ × ℤ)}
    {p₂ : List (ℤ × ℤ)} {b₂₁ b₂₂ u₂ v₂ : ℤ × ℤ} {turnB₂ : ℕ → ℤ × ℤ} {U : Set (ℤ × ℤ)}
    (ht₂ : IsTransmissivePath ρ S A ξ₀ p₂ b₂₁ b₂₂ turnB₂)
    (hlast₂ : ∃ hp₂ : p₂ ≠ [], p₂.getLast hp₂ = u₂) (hlen₂ : p₂.length - 1 ≤ N)
    (hunsat₂ : ¬ IsSatHoriz ρ S A u₂.2) (hv₂_notOn : ¬ OnSatLine ρ S A v₂)
    (hoverlap : b₂₁ ∈ U ∨ b₂₂ ∈ U ∨ ∃ i, IsTurnAt p₂ i ∧ turnB₂ i ∈ U) :
    ∃ (z : ℤ × ℤ) (bstar : ℤ × ℤ), bstar ∈ U ∧ bstar ∈ crossNhd (2 * ρ) z ∧
      (u₂.1 = z.1 ∨
        ∃ c₂ ∈ suffixCodes N z u₂, ∃ (bs₂ : List (ℤ × ℤ))
          (hlen_bs₂ : bs₂.length = (suffixTargets ρ z c₂).length), bs₂.Nodup ∧
          (∀ b ∈ bs₂, b ∈ ξ₀ ∧ b ∉ U ∧ b ≠ v₂) ∧
          ∀ (j : ℕ) (hj : j < (suffixTargets ρ z c₂).length),
            bs₂[j]'(hlen_bs₂ ▸ hj) ∈ (suffixTargets ρ z c₂)[j]'hj) := by
  classical
  obtain ⟨hp₂, hunit₂, hnorev₂, hb₂₁ξ, hb₂₂ξ, _, hb₂₁n, hb₂₂n, _, _, htb₂, htb₂_inj⟩ :=
    (isTransmissivePath_def ρ S A ξ₀ p₂ b₂₁ b₂₂ turnB₂).mp ht₂
  obtain ⟨_, hlast₂_eq⟩ := hlast₂
  let hitIdx : Finset ℕ := (Finset.range p₂.length).filter fun m ↦
    (m = 0 ∧ (b₂₁ ∈ U ∨ b₂₂ ∈ U)) ∨ (IsTurnAt p₂ m ∧ turnB₂ m ∈ U)
  have hhit_ne : hitIdx.Nonempty := by
    rcases hoverlap with h1 | h2 | ⟨i, hti, hiU⟩
    · exact ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (List.length_pos_of_ne_nil hp₂), Or.inl ⟨rfl, Or.inl h1⟩⟩⟩
    · exact ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (List.length_pos_of_ne_nil hp₂), Or.inl ⟨rfl, Or.inr h2⟩⟩⟩
    · have hi_lt : i < p₂.length := by have ⟨_, h2, _⟩ := (isTurnAt_def p₂ i).mp hti; omega
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, Or.inr ⟨hti, hiU⟩⟩⟩
  let m := hitIdx.max' hhit_ne
  have hm_mem : m ∈ hitIdx := Finset.max'_mem hitIdx hhit_ne
  have hm_lt : m < p₂.length := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
  have hm_prop := (Finset.mem_filter.mp hm_mem).2
  have hm_max : ∀ i, m < i → IsTurnAt p₂ i → turnB₂ i ∉ U := by
    intro i him hti hiU
    have hi_lt : i < p₂.length := by have ⟨_, h2, _⟩ := (isTurnAt_def p₂ i).mp hti; omega
    have hi_in : i ∈ hitIdx := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, Or.inr ⟨hti, hiU⟩⟩
    have hle := Finset.le_max' hitIdx i hi_in
    omega
  let z : ℤ × ℤ := p₂[m]'hm_lt
  have hcross_mono : ∀ {a v : ℤ × ℤ}, a ∈ crossNhd ρ v → a ∈ crossNhd (2 * ρ) v := fun h ↦ by
    rw [mem_crossNhd] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr ⟨h1, by omega⟩
  have hbstar : ∃ bstar ∈ U, bstar ∈ crossNhd (2 * ρ) z := by
    rcases hm_prop with ⟨hm0, h1 | h2⟩ | ⟨htm, hmU⟩
    · refine ⟨b₂₁, h1, ?_⟩
      have hhead : z = p₂.head hp₂ := by simp [z, hm0, List.head_eq_getElem_zero]
      exact hhead ▸ hcross_mono hb₂₁n
    · refine ⟨b₂₂, h2, ?_⟩
      have hhead : z = p₂.head hp₂ := by simp [z, hm0, List.head_eq_getElem_zero]
      exact hhead ▸ hcross_mono hb₂₂n
    · exact ⟨turnB₂ m, hmU, (htb₂ m htm).2.1 hm_lt⟩
  obtain ⟨bstar, hbstarU, hbstarN⟩ := hbstar
  refine ⟨z, bstar, hbstarU, hbstarN, ?_⟩
  let q := p₂.drop m
  have hq : q ≠ [] := by
    intro hnil
    have h0 := congrArg List.length hnil
    simp only [q, List.length_drop, List.length_nil] at h0
    omega
  have hq_head : q.head hq = z := by
    rw [List.head_eq_getElem_zero]; simp [q, z]
  have hq_last : q.getLast hq = u₂ := by
    rw [List.getLast_eq_getElem, ← hlast₂_eq, List.getLast_eq_getElem]
    simp only [q, List.length_drop, List.getElem_drop]
    congr 1; omega
  have hq_unit := drop_isUnitPathOnSat hunit₂ m
  have hq_norev := drop_hasNoReversal hnorev₂ m
  by_cases hturn_q : ∃ j, IsTurnAt q j
  · right
    have hq_step : ∀ k (hk : k + 1 < q.length), IsUnitStep (q[k]'(by omega)) (q[k + 1]'hk) := by
      rw [isUnitPathOnSat_def] at hq_unit
      intro k hk; rw [isUnitStep_def]
      exact (hq_unit k hk).imp And.left And.left
    obtain ⟨c₂, hc₂_mem, hc₂_len, hc₂_end, tIdx, htIdx_nd, htIdx_iff, htlen, hverts⟩ :=
      exists_walkCode_of_unit_path (N := N) hq hq_step hq_norev
        (by simp only [q, List.length_drop]; omega)
    generalize hw : q.head hq = w at hc₂_end htlen hverts
    rw [hq_head] at hw; subst hw
    rw [hq_last] at hc₂_end
    obtain ⟨j₀, hj₀⟩ := hturn_q
    have h1_le_len : 1 ≤ c₂.1 := by
      have ⟨h1, h2, _⟩ := (isTurnAt_def q j₀).mp hj₀; omega
    have h1_le_card : 1 ≤ #c₂.2.2.1 := by
      have hj0_mem : j₀ ∈ tIdx := (htIdx_iff j₀).mp hj₀
      have hpos : 0 < tIdx.length := List.length_pos_of_mem hj0_mem
      rw [htlen, codeTurnVerts_length] at hpos; omega
    have hc₂_suf : c₂ ∈ suffixCodes N z u₂ :=
      mem_suffixCodes.mpr ⟨hc₂_mem, h1_le_len, h1_le_card, hc₂_end⟩
    let bs₂ : List (ℤ × ℤ) := tIdx.map fun idx ↦ turnB₂ (m + idx)
    have htIdx_turn : ∀ idx ∈ tIdx, 1 ≤ idx ∧ IsTurnAt p₂ (m + idx) := fun idx hidx ↦
      isTurnAt_drop_iff.mp ((htIdx_iff idx).mpr hidx)
    have hbs₂_nd : bs₂.Nodup := by
      rw [List.nodup_map_iff_inj_on htIdx_nd]
      intro a ha b hb heq
      have ha_t := (htIdx_turn a ha).2
      have hb_t := (htIdx_turn b hb).2
      by_contra hne
      rcases lt_or_gt_of_ne (show m + a ≠ m + b by omega) with hlt | hgt
      · exact htb₂_inj _ _ hlt ha_t hb_t heq
      · exact htb₂_inj _ _ hgt hb_t ha_t heq.symm
    refine ⟨c₂, hc₂_suf, bs₂, by simp [bs₂, suffixTargets_def, htlen], hbs₂_nd, ?_, ?_⟩
    · intro b hb
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hb
      obtain ⟨hidx1, ht_p⟩ := htIdx_turn idx hidx
      have hspec := htb₂ (m + idx) ht_p
      exact ⟨hspec.1, hm_max (m + idx) (by omega) ht_p, fun heq ↦ hv₂_notOn (heq ▸ hspec.2.2.1)⟩
    · intro j hj
      have hj' : j < tIdx.length := by simp only [suffixTargets_def, List.length_map] at hj; omega
      obtain ⟨hqlt, hveq⟩ := hverts j hj'
      have ⟨_, ht_p⟩ := htIdx_turn (tIdx[j]'hj') (List.getElem_mem hj')
      have hmlt : m + tIdx[j]'hj' < p₂.length := by simp only [q, List.length_drop] at hqlt; omega
      have hbn := (htb₂ _ ht_p).2.1 hmlt
      have hq_eq : q[tIdx[j]'hj']'hqlt = p₂[m + tIdx[j]'hj']'hmlt := by simp [q]
      rw [hq_eq] at hveq
      have htar_eq : (suffixTargets ρ z c₂)[j]'hj =
          crossNhd (2 * ρ) ((codeTurnVerts z c₂)[j]'(htlen ▸ hj')) := by
        simp [suffixTargets_def]
      rw [htar_eq, hveq]
      simpa [bs₂] using hbn
  · left
    push Not at hturn_q
    have hfst := head_fst_eq_last_fst_of_no_turn hq hq_unit hturn_q (hq_last.symm ▸ hunsat₂)
    rw [hq_head, hq_last] at hfst
    exact hfst.symm

/-- If two distinct parallel horizontal lines within distance $5\rho$ become saturated by time
$s_0 \le t - 1$ while `NoCloseParallelSat` holds at $s_0 - 1$ (or at $s_0 = 0$), then
`HorizCloseSatEvent ρ M (t * ρ)` occurs. -/
private lemma mem_horizCloseSatEvent_of_first_horiz {ρ M N s₀ : ℕ} {ξ₀ : Set (ℤ × ℤ)}
    (hs₀N : s₀ * ρ ≤ N)
    (hpair : ∃ y₁ y₂ : ℤ, y₁ ≠ y₂ ∧ |y₁ - y₂| ≤ (5 * ρ : ℤ) ∧
      IsSatHoriz ρ (symBox M : Set (ℤ × ℤ))
        (crossGrowthOn (lineGrowthZeroSet 2 2) ρ (symBox M : Set (ℤ × ℤ)) ξ₀ s₀) y₁ ∧
      IsSatHoriz ρ (symBox M : Set (ℤ × ℤ))
        (crossGrowthOn (lineGrowthZeroSet 2 2) ρ (symBox M : Set (ℤ × ℤ)) ξ₀ s₀) y₂)
    (hno : 1 ≤ s₀ → NoCloseParallelSat ρ (symBox M : Set (ℤ × ℤ))
      (crossGrowthOn (lineGrowthZeroSet 2 2) ρ (symBox M : Set (ℤ × ℤ)) ξ₀ (s₀ - 1))) :
    ξ₀ ∈ HorizCloseSatEvent ρ M N := by
  classical
  set S : Set (ℤ × ℤ) := (symBox M : Set (ℤ × ℤ))
  set A : ℕ → Set (ℤ × ℤ) := fun k ↦ crossGrowthOn (lineGrowthZeroSet 2 2) ρ S ξ₀ k
  obtain ⟨y₁, y₂, hne12, hdist12, hsat1, hsat2⟩ := hpair
  have hex1 : ∃ k, IsSatHoriz ρ S (A k) y₁ := ⟨s₀, hsat1⟩
  have hex2 : ∃ k, IsSatHoriz ρ S (A k) y₂ := ⟨s₀, hsat2⟩
  let s₁ := Nat.find hex1
  let s₂ := Nat.find hex2
  have hs₁_sat : IsSatHoriz ρ S (A s₁) y₁ := Nat.find_spec hex1
  have hs₂_sat : IsSatHoriz ρ S (A s₂) y₂ := Nat.find_spec hex2
  have hs₁_le : s₁ ≤ s₀ := Nat.find_min' hex1 hsat1
  have hs₂_le : s₂ ≤ s₀ := Nat.find_min' hex2 hsat2
  have hs₁_min : ∀ k < s₁, ¬ IsSatHoriz ρ S (A k) y₁ := fun k hk ↦ Nat.find_min hex1 hk
  have hs₂_min : ∀ k < s₂, ¬ IsSatHoriz ρ S (A k) y₂ := fun k hk ↦ Nat.find_min hex2 hk
  -- Without loss of generality order the two lines so that `s₁ ≤ s₂`.
  suffices ∀ (y₁ y₂ : ℤ) (s₁ s₂ : ℕ), y₁ ≠ y₂ → |y₁ - y₂| ≤ (5 * ρ : ℤ) →
      s₁ ≤ s₂ → s₂ ≤ s₀ →
      IsSatHoriz ρ S (A s₁) y₁ → (∀ k < s₁, ¬ IsSatHoriz ρ S (A k) y₁) →
      IsSatHoriz ρ S (A s₂) y₂ → (∀ k < s₂, ¬ IsSatHoriz ρ S (A k) y₂) →
      ξ₀ ∈ HorizCloseSatEvent ρ M N by
    rcases le_total s₁ s₂ with h12 | h21
    · exact this y₁ y₂ s₁ s₂ hne12 hdist12 h12 hs₂_le hs₁_sat hs₁_min hs₂_sat hs₂_min
    · exact this y₂ y₁ s₂ s₁ hne12.symm (by rwa [abs_sub_comm]) h21 hs₁_le
        hs₂_sat hs₂_min hs₁_sat hs₁_min
  clear hs₁_sat hs₂_sat hs₁_le hs₂_le hs₁_min hs₂_min s₁ s₂
  clear hex1 hex2 hne12 hdist12 hsat1 hsat2 y₁ y₂
  intro y₁ y₂ s₁ s₂ hne12 hdist12 hs12 hs20 hsat1 hmin1 hsat2 hmin2
  have hno_at : ∀ s, 1 ≤ s → s ≤ s₀ → NoCloseParallelSat ρ S (A (s - 1)) := fun s hs1 hs0 ↦
    (hno (by omega)).anti (crossGrowthOn_mono_time _ _ _ _ (by omega))
  obtain ⟨hy₁M, hcase1⟩ := first_horiz_sat_cases hsat1 hmin1 (fun h ↦ hno_at s₁ h (by omega))
  obtain ⟨hy₂M, hcase2⟩ := first_horiz_sat_cases hsat2 hmin2 (fun h ↦ hno_at s₂ h hs20)
  have hy₁_in : y₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.mem_Icc.mpr (abs_le.mp hy₁M)
  have hy₂_in : y₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.mem_Icc.mpr (abs_le.mp hy₂M)
  have hy₂_cp : y₂ ∈ closePar ρ y₁ := mem_closePar.mpr ⟨hne12.symm, by rwa [abs_sub_comm]⟩
  have hy₁_cp : y₁ ∈ closePar ρ y₂ := mem_closePar.mpr ⟨hne12, hdist12⟩
  -- Helper: a `3`-element `[u, v, w]` prefix prepended to `bs₂`.
  have happ3 : ∀ {u v w : ℤ × ℤ} {L₂ : List (Finset (ℤ × ℤ))} {bs₂ : List (ℤ × ℤ)}
      {u₂ : ℤ × ℤ}, u ≠ v → w ≠ u → w ≠ v → u ∈ ξ₀ → v ∈ ξ₀ → w ∈ ξ₀ →
      v ∈ crossHorizNhd (2 * ρ) u → w ∈ crossHorizNhd (2 * ρ) u₂ →
      (hlen₂ : bs₂.length = L₂.length) → bs₂.Nodup → (∀ b ∈ bs₂, b ∈ ξ₀) →
      (∀ (j : ℕ) (hj : j < L₂.length), bs₂[j]'(hlen₂ ▸ hj) ∈ L₂[j]'hj) →
      (u ∉ bs₂ ∧ v ∉ bs₂ ∧ w ∉ bs₂) →
      ExistsDistinctInTargets ([{u}, crossHorizNhd (2 * ρ) u, crossHorizNhd (2 * ρ) u₂] ++ L₂)
        ξ₀ := by
    intro u v w L₂ bs₂ u₂ huv hwu hwv huξ hvξ hwξ hvn hwn hlen₂ hnd₂ hmem₂ htar₂ ⟨hu, hv, hw⟩
    refine existsDistinctInTargets_append (bs₁ := [u, v, w]) (bs₂ := bs₂)
      rfl (by simp [huv, hwu.symm, hwv.symm])
      (fun b hb ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl <;> assumption)
      (fun j hj ↦ by
        simp only [List.length_cons, List.length_nil] at hj
        interval_cases j <;> simp [hvn, hwn]) hlen₂ hnd₂ hmem₂ htar₂ ?_
    intro x hx y hy hxy; subst hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> tauto
  have hbox_tri : ∀ {z b u : ℤ × ℤ}, b ∈ crossNhd (2 * ρ) z →
      b ∈ crossHorizNhd (2 * ρ) u → z ∈ boxNhd (4 * ρ) u := by
    intro z b u hbz hbu
    rw [mem_boxNhd]
    rcases mem_crossHorizNhd.mp hbu with ⟨hbu1, hbu2⟩
    rcases mem_crossNhd.mp hbz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_le] at h1 hbu1; rw [abs_le, abs_le]; exact ⟨by omega, by omega⟩
    · rw [abs_le] at h2 hbu1; rw [abs_le, abs_le]; exact ⟨by omega, by omega⟩
  rcases hcase1 with ⟨u₁, hu₁_row, v₁, hv₁_nhd, huv₁, hu₁ξ, hv₁ξ⟩ |
      ⟨hs₁_pos, u₁, hu₁_row, v₁, hv₁_nhd, huv₁, hv₁ξ, hv₁_notOn, p₁, b₁₁, b₁₂, turnB₁, ht₁,
        hlast₁, hlen₁⟩
  · -- Line `y₁` is `(BB)`.
    have hu₁_y : u₁.2 = y₁ := (mem_rowBox.mp hu₁_row).2
    have hv₁_y : v₁.2 = y₁ := (mem_crossHorizNhd.mp hv₁_nhd).2.trans hu₁_y
    rcases hcase2 with ⟨u₂, hu₂_row, v₂, hv₂_nhd, huv₂, hu₂ξ, hv₂ξ⟩ |
        ⟨hs₂_pos, u₂, hu₂_row, v₂, hv₂_nhd, huv₂, hv₂ξ, hv₂_notOn, p₂, b₂₁, b₂₂, turnB₂, ht₂,
          hlast₂, hlen₂⟩
    · -- `(BB1) + (BB2)` -> `EventBB`
      have hu₂_y : u₂.2 = y₂ := (mem_rowBox.mp hu₂_row).2
      have hv₂_y : v₂.2 = y₂ := (mem_crossHorizNhd.mp hv₂_nhd).2.trans hu₂_y
      left; left; left; left; left; left
      refine Set.mem_iUnion₂.mpr ⟨y₁, hy₁_in, Set.mem_iUnion₂.mpr ⟨y₂, hy₂_cp,
        Set.mem_iUnion₂.mpr ⟨u₁, hu₁_row, Set.mem_iUnion₂.mpr ⟨u₂, hu₂_row, ?_⟩⟩⟩⟩
      refine ⟨[u₁, v₁, u₂, v₂], rfl, ?_, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        refine ⟨⟨huv₁, fun h ↦ hne12 (hu₁_y ▸ hu₂_y ▸ congrArg Prod.snd h),
          fun h ↦ hne12 (hu₁_y ▸ hv₂_y ▸ congrArg Prod.snd h)⟩,
          ⟨fun h ↦ hne12 (hv₁_y ▸ hu₂_y ▸ congrArg Prod.snd h),
          fun h ↦ hne12 (hv₁_y ▸ hv₂_y ▸ congrArg Prod.snd h)⟩, huv₂⟩
      · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> assumption
      · intro j hj
        simp only [List.length_cons, List.length_nil] at hj
        interval_cases j <;> simp [hv₁_nhd, hv₂_nhd]
    · -- `(BB1) + (RB2)`
      have hu₂_y : u₂.2 = y₂ := (mem_rowBox.mp hu₂_row).2
      have hv₂_y : v₂.2 = y₂ := (mem_crossHorizNhd.mp hv₂_nhd).2.trans hu₂_y
      have hlen₂N : p₂.length - 1 ≤ N :=
        hlen₂.trans ((Nat.mul_le_mul_right ρ (by omega : s₂ - 1 ≤ s₀)).trans hs₀N)
      have hv₂_ne_u₁ : v₂ ≠ u₁ := fun h ↦ hne12.symm (hv₂_y ▸ hu₁_y ▸ congrArg Prod.snd h)
      have hv₂_ne_v₁ : v₂ ≠ v₁ := fun h ↦ hne12.symm (hv₂_y ▸ hv₁_y ▸ congrArg Prod.snd h)
      let U : Set (ℤ × ℤ) := {u₁, v₁}
      by_cases hov : b₂₁ ∈ U ∨ b₂₂ ∈ U ∨ ∃ i, IsTurnAt p₂ i ∧ turnB₂ i ∈ U
      · have hunsat₂ : ¬ IsSatHoriz ρ S (A (s₂ - 1)) u₂.2 := by
          rw [hu₂_y]; exact hmin2 (s₂ - 1) (by omega)
        obtain ⟨z, bstar, hbstarU, hbstarN, hsplit⟩ :=
          suffix_split_of_overlap ht₂ hlast₂ hlen₂N hunsat₂ hv₂_notOn hov
        have hz_box : z ∈ boxNhd (4 * ρ) u₁ := by
          rcases hbstarU with rfl | rfl
          · exact hbox_tri hbstarN (mem_crossHorizNhd.mpr ⟨by simp, rfl⟩)
          · exact hbox_tri hbstarN hv₁_nhd
        rcases hsplit with hstraight | ⟨c₂, hc₂_suf, bs₂, hbs₂_len, hbs₂_nd, hbs₂_mem, hbs₂_tar⟩
        · -- `EventBBRBHitStraight`
          left; left; left; left; right
          refine Set.mem_iUnion₂.mpr ⟨y₁, hy₁_in, Set.mem_iUnion₂.mpr ⟨y₂, hy₂_cp,
            Set.mem_iUnion₂.mpr ⟨u₁, hu₁_row, Set.mem_iUnion₂.mpr ⟨z, hz_box, ?_⟩⟩⟩⟩
          have hv₂_nhd' : v₂ ∈ crossHorizNhd (2 * ρ) (z.1, y₂) :=
            (Prod.ext hstraight.symm hu₂_y.symm : (z.1, y₂) = u₂).symm ▸ hv₂_nhd
          refine ⟨[u₁, v₁, v₂], rfl, by simp [huv₁, hv₂_ne_u₁.symm, hv₂_ne_v₁.symm], ?_, ?_⟩
          · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl <;> assumption
          · intro j hj
            simp only [List.length_cons, List.length_nil] at hj
            interval_cases j <;> simp [hv₁_nhd, hv₂_nhd']
        · -- `EventBBRBHitTurn`
          left; left; left; right
          refine Set.mem_iUnion₂.mpr ⟨y₁, hy₁_in, Set.mem_iUnion₂.mpr ⟨y₂, hy₂_cp,
            Set.mem_iUnion₂.mpr ⟨u₁, hu₁_row, Set.mem_iUnion₂.mpr ⟨z, hz_box,
              Set.mem_iUnion₂.mpr ⟨u₂, hu₂_row, Set.mem_iUnion₂.mpr ⟨c₂, hc₂_suf, ?_⟩⟩⟩⟩⟩⟩
          exact happ3 huv₁ hv₂_ne_u₁ hv₂_ne_v₁ hu₁ξ hv₁ξ hv₂ξ hv₁_nhd hv₂_nhd hbs₂_len hbs₂_nd
            (fun b hb ↦ (hbs₂_mem b hb).1) hbs₂_tar
            ⟨fun h ↦ (hbs₂_mem u₁ h).2.1 (Or.inl rfl),
             fun h ↦ (hbs₂_mem v₁ h).2.1 (Or.inr rfl),
             fun h ↦ (hbs₂_mem v₂ h).2.2 rfl⟩
      · -- Disjoint -> `EventBBRBDisj`
        obtain ⟨c₂, hc₂_mem, bs₂, hbs₂_len, hbs₂_nd, hbs₂_mem, hbs₂_src, hbs₂_tar, _⟩ :=
          encode_transmissive_path ht₂ hlast₂ hlen₂N
        left; left; left; left; left; right
        refine Set.mem_iUnion₂.mpr ⟨y₁, hy₁_in, Set.mem_iUnion₂.mpr ⟨y₂, hy₂_cp,
          Set.mem_iUnion₂.mpr ⟨u₁, hu₁_row, Set.mem_iUnion₂.mpr ⟨u₂, hu₂_row,
            Set.mem_iUnion₂.mpr ⟨c₂, hc₂_mem, ?_⟩⟩⟩⟩⟩
        refine happ3 huv₁ hv₂_ne_u₁ hv₂_ne_v₁ hu₁ξ hv₁ξ hv₂ξ hv₁_nhd hv₂_nhd hbs₂_len hbs₂_nd
          (fun b hb ↦ (hbs₂_mem b hb).1) hbs₂_tar ⟨?_, ?_, fun h ↦ hv₂_notOn (hbs₂_mem v₂ h).2⟩
        · intro h; rcases hbs₂_src u₁ h with rfl | rfl | ⟨i, hti, rfl⟩
          · exact hov (Or.inl (Or.inl rfl))
          · exact hov (Or.inr (Or.inl (Or.inl rfl)))
          · exact hov (Or.inr (Or.inr ⟨i, hti, Or.inl rfl⟩))
        · intro h; rcases hbs₂_src v₁ h with rfl | rfl | ⟨i, hti, rfl⟩
          · exact hov (Or.inl (Or.inr rfl))
          · exact hov (Or.inr (Or.inl (Or.inr rfl)))
          · exact hov (Or.inr (Or.inr ⟨i, hti, Or.inr rfl⟩))
  · -- Line `y₁` is `(RB)`.
    have hu₁_y : u₁.2 = y₁ := (mem_rowBox.mp hu₁_row).2
    have hv₁_y : v₁.2 = y₁ := (mem_crossHorizNhd.mp hv₁_nhd).2.trans hu₁_y
    have hlen₁N : p₁.length - 1 ≤ N :=
      hlen₁.trans ((Nat.mul_le_mul_right ρ (by omega : s₁ - 1 ≤ s₀)).trans hs₀N)
    obtain ⟨c₁, hc₁_mem, bs₁, hbs₁_len, hbs₁_nd, hbs₁_mem, hbs₁_src, hbs₁_tar, hbs₁_cand⟩ :=
      encode_transmissive_path ht₁ hlast₁ hlen₁N
    have hv₁_notMem_bs₁ : v₁ ∉ bs₁ := fun h ↦ hv₁_notOn (hbs₁_mem v₁ h).2
    have hpref_len : (v₁ :: bs₁).length =
        (crossHorizNhd (2 * ρ) u₁ :: transPathTargets ρ u₁ c₁).length := by simp [hbs₁_len]
    have hpref_nd : (v₁ :: bs₁).Nodup := List.nodup_cons.mpr ⟨hv₁_notMem_bs₁, hbs₁_nd⟩
    have hpref_mem : ∀ b ∈ v₁ :: bs₁, b ∈ ξ₀ := fun b hb ↦
      (List.mem_cons.mp hb).elim (fun h ↦ h ▸ hv₁ξ) (fun hb' ↦ (hbs₁_mem b hb').1)
    have hpref_tar : ∀ (j : ℕ)
        (hj : j < (crossHorizNhd (2 * ρ) u₁ :: transPathTargets ρ u₁ c₁).length),
        (v₁ :: bs₁)[j]'(by omega) ∈
          (crossHorizNhd (2 * ρ) u₁ :: transPathTargets ρ u₁ c₁)[j]'hj := by
      intro j hj; cases j with
      | zero => simpa using hv₁_nhd
      | succ j' => simpa using hbs₁_tar j' (by simpa using hj)
    have hsub12 : A (s₁ - 1) ⊆ A (s₂ - 1) := crossGrowthOn_mono_time _ _ _ _ (by omega)
    have hbs₁_on2 : ∀ b ∈ bs₁, OnSatLine ρ S (A (s₂ - 1)) b := fun b hb ↦ by
      rcases (onSatLine_def _ _ _ _).mp (hbs₁_mem b hb).2 with hH | hV
      · exact (onSatLine_def _ _ _ _).mpr (Or.inl (hH.mono hsub12))
      · exact (onSatLine_def _ _ _ _).mpr (Or.inr (hV.mono hsub12))
    rcases hcase2 with ⟨u₂, hu₂_row, v₂, hv₂_nhd, huv₂, hu₂ξ, hv₂ξ⟩ |
        ⟨hs₂_pos, u₂, hu₂_row, v₂, hv₂_nhd, huv₂, hv₂ξ, hv₂_notOn, p₂, b₂₁, b₂₂, turnB₂, ht₂,
          hlast₂, hlen₂⟩
    · -- `(RB1) + (BB2)`: at least one of `u₂, v₂` is not on any saturated line of `A (s₂ - 1)`.
      have hs₂_pos : 1 ≤ s₂ := by omega
      have hunsat₂ : ¬ IsSatHoriz ρ S (A (s₂ - 1)) y₂ := hmin2 (s₂ - 1) (by omega)
      have hno₂ := hno_at s₂ hs₂_pos hs20
      have hu₂_y : u₂.2 = y₂ := (mem_rowBox.mp hu₂_row).2
      have hv₂_y : v₂.2 = y₂ := (mem_crossHorizNhd.mp hv₂_nhd).2.trans hu₂_y
      have hnot_both_on : ¬ (OnSatLine ρ S (A (s₂ - 1)) u₂ ∧ OnSatLine ρ S (A (s₂ - 1)) v₂) := by
        rintro ⟨h1, h2⟩
        have hV1 := ((onSatLine_def _ _ _ _).mp h1).resolve_left (hu₂_y.symm ▸ hunsat₂)
        have hV2 := ((onSatLine_def _ _ _ _).mp h2).resolve_left (hv₂_y.symm ▸ hunsat₂)
        have hne_x : u₂.1 ≠ v₂.1 := fun hx ↦ huv₂ (Prod.ext hx (hu₂_y.trans hv₂_y.symm))
        have hgt := ((noCloseParallelSat_def _ _ _).mp hno₂).2 u₂.1 v₂.1 hV1 hV2 hne_x
        have hdist := (mem_crossHorizNhd.mp hv₂_nhd).1
        rw [abs_sub_comm] at hdist; omega
      have hv₁_ne_u₂ : v₁ ≠ u₂ := fun h ↦ hne12 (hv₁_y ▸ hu₂_y ▸ congrArg Prod.snd h)
      have hv₁_ne_v₂ : v₁ ≠ v₂ := fun h ↦ hne12 (hv₁_y ▸ hv₂_y ▸ congrArg Prod.snd h)
      have hmerge : ∀ {a b : ℤ × ℤ}, a ∈ bs₁ → a.2 = y₂ → b ∈ ξ₀ → b ∉ bs₁ → v₁ ≠ b →
          b ∈ crossHorizNhd (2 * ρ) a → ξ₀ ∈ HorizCloseSatEvent ρ M N := by
        intro a b ha_in ha_y hbξ hb_not hvb hba
        have ha_cand : a ∈ mergeCands ρ u₁ c₁ :=
          hbs₁_cand a ha_in a (mem_crossNhd.mpr (Or.inl ⟨by simp, rfl⟩))
        left; right
        refine Set.mem_iUnion₂.mpr ⟨y₁, hy₁_in, Set.mem_iUnion₂.mpr ⟨y₂, hy₂_cp,
          Set.mem_iUnion₂.mpr ⟨u₁, hu₁_row, Set.mem_iUnion₂.mpr ⟨c₁, hc₁_mem,
            Set.mem_iUnion₂.mpr ⟨a, ha_cand, ?_⟩⟩⟩⟩⟩
        have hb_nhd' : b ∈ crossHorizNhd (2 * ρ) (a.1, y₂) :=
          (Prod.ext rfl ha_y.symm : (a.1, y₂) = a).symm ▸ hba
        refine existsDistinctInTargets_append (bs₁ := v₁ :: bs₁) (bs₂ := [b])
          hpref_len hpref_nd hpref_mem hpref_tar rfl (List.nodup_singleton b) (by simpa using hbξ)
          (fun j hj ↦ by
            simp only [List.length_cons, List.length_nil] at hj
            interval_cases j; simpa using hb_nhd') ?_
        intro x hx y hy hxy; subst hxy
        have hx' : x = b := by simpa using hy
        subst hx'; exact (List.mem_cons.mp hx).elim (fun h ↦ hvb h.symm) hb_not
      by_cases hu₂_in : u₂ ∈ bs₁
      · exact hmerge hu₂_in hu₂_y hv₂ξ
          (fun hv2 ↦ hnot_both_on ⟨hbs₁_on2 u₂ hu₂_in, hbs₁_on2 v₂ hv2⟩) hv₁_ne_v₂ hv₂_nhd
      · by_cases hv₂_in : v₂ ∈ bs₁
        · refine hmerge hv₂_in hv₂_y hu₂ξ hu₂_in hv₁_ne_u₂ ?_
          have h1 := mem_crossHorizNhd.mp hv₂_nhd
          rw [mem_crossHorizNhd, abs_sub_comm]; exact ⟨h1.1, h1.2.symm⟩
        · -- Both `u₂, v₂ ∉ bs₁` -> swap roles `(y₂, y₁)` into `EventBBRBDisj`!
          left; left; left; left; left; right
          refine Set.mem_iUnion₂.mpr ⟨y₂, hy₂_in, Set.mem_iUnion₂.mpr ⟨y₁, hy₁_cp,
            Set.mem_iUnion₂.mpr ⟨u₂, hu₂_row, Set.mem_iUnion₂.mpr ⟨u₁, hu₁_row,
              Set.mem_iUnion₂.mpr ⟨c₁, hc₁_mem, ?_⟩⟩⟩⟩⟩
          exact happ3 huv₂ hv₁_ne_u₂ hv₁_ne_v₂ hu₂ξ hv₂ξ hv₁ξ hv₂_nhd hv₁_nhd hbs₁_len hbs₁_nd
            (fun b hb ↦ (hbs₁_mem b hb).1) hbs₁_tar ⟨hu₂_in, hv₂_in, hv₁_notMem_bs₁⟩
    · -- `(RB1) + (RB2)` -> `EventRBRBDisj`, `EventMergeStraight`, or `EventMergeTurn`!
      have hu₂_y : u₂.2 = y₂ := (mem_rowBox.mp hu₂_row).2
      have hv₂_y : v₂.2 = y₂ := (mem_crossHorizNhd.mp hv₂_nhd).2.trans hu₂_y
      have hlen₂N : p₂.length - 1 ≤ N :=
        hlen₂.trans ((Nat.mul_le_mul_right ρ (by omega : s₂ - 1 ≤ s₀)).trans hs₀N)
      have hv₂_ne_v₁ : v₂ ≠ v₁ := fun h ↦ hne12.symm (hv₂_y ▸ hv₁_y ▸ congrArg Prod.snd h)
      have hv₂_notMem_bs₁ : v₂ ∉ bs₁ := fun h ↦ hv₂_notOn (hbs₁_on2 v₂ h)
      let U : Set (ℤ × ℤ) := {b | b ∈ v₁ :: bs₁}
      have happ_rb : ∀ {L₂ : List (Finset (ℤ × ℤ))} {bs₂ : List (ℤ × ℤ)},
          v₂ ∉ bs₂ → (hlen₂ : bs₂.length = L₂.length) → bs₂.Nodup →
          (∀ b ∈ bs₂, b ∈ ξ₀ ∧ b ∉ v₁ :: bs₁) →
          (∀ (j : ℕ) (hj : j < L₂.length), bs₂[j]'(hlen₂ ▸ hj) ∈ L₂[j]'hj) →
          ExistsDistinctInTargets ((crossHorizNhd (2 * ρ) u₁ :: transPathTargets ρ u₁ c₁) ++
            (crossHorizNhd (2 * ρ) u₂ :: L₂)) ξ₀ := by
        intro L₂ bs₂ hv2_not hlen₂ hnd₂ hmem₂ htar₂
        refine existsDistinctInTargets_append (bs₁ := v₁ :: bs₁) (bs₂ := v₂ :: bs₂)
          hpref_len hpref_nd hpref_mem hpref_tar (by simp [hlen₂])
          (List.nodup_cons.mpr ⟨hv2_not, hnd₂⟩)
          (fun b hb ↦ (List.mem_cons.mp hb).elim (fun h ↦ h ▸ hv₂ξ) (fun h ↦ (hmem₂ b h).1))
          (fun j hj ↦ by cases j with
            | zero => simpa using hv₂_nhd
            | succ j' => simpa using htar₂ j' (by simpa using hj)) ?_
        intro x hx y hy hxy; subst hxy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact (List.mem_cons.mp hx).elim hv₂_ne_v₁ hv₂_notMem_bs₁
        · exact (hmem₂ x hy').2 hx
      by_cases hov : b₂₁ ∈ U ∨ b₂₂ ∈ U ∨ ∃ i, IsTurnAt p₂ i ∧ turnB₂ i ∈ U
      · -- Overlap -> `suffix_split_of_overlap`
        have hunsat₂ : ¬ IsSatHoriz ρ S (A (s₂ - 1)) u₂.2 := by
          rw [hu₂_y]; exact hmin2 (s₂ - 1) (by omega)
        obtain ⟨z, bstar, hbstarU, hbstarN, hsplit⟩ :=
          suffix_split_of_overlap ht₂ hlast₂ hlen₂N hunsat₂ hv₂_notOn hov
        have hz_cand : z ∈ mergeCands ρ u₁ c₁ := by
          rcases List.mem_cons.mp hbstarU with rfl | hbs
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hbox_tri hbstarN hv₁_nhd))
          · exact hbs₁_cand bstar hbs z hbstarN
        rcases hsplit with hstraight | ⟨c₂, hc₂_suf, bs₂, hbs₂_len, hbs₂_nd, hbs₂_mem, hbs₂_tar⟩
        · -- `EventMergeStraight`
          left; right
          refine Set.mem_iUnion₂.mpr ⟨y₁, hy₁_in, Set.mem_iUnion₂.mpr ⟨y₂, hy₂_cp,
            Set.mem_iUnion₂.mpr ⟨u₁, hu₁_row, Set.mem_iUnion₂.mpr ⟨c₁, hc₁_mem,
              Set.mem_iUnion₂.mpr ⟨z, hz_cand, ?_⟩⟩⟩⟩⟩
          have hv₂_nhd' : v₂ ∈ crossHorizNhd (2 * ρ) (z.1, y₂) :=
            (Prod.ext hstraight.symm hu₂_y.symm : (z.1, y₂) = u₂).symm ▸ hv₂_nhd
          refine existsDistinctInTargets_append (bs₁ := v₁ :: bs₁) (bs₂ := [v₂])
            hpref_len hpref_nd hpref_mem hpref_tar rfl (List.nodup_singleton v₂)
            (by simpa using hv₂ξ)
            (fun j hj ↦ by
              simp only [List.length_cons, List.length_nil] at hj
              interval_cases j; simpa using hv₂_nhd') ?_
          intro x hx y hy hxy; subst hxy
          have hx' : x = v₂ := by simpa using hy
          subst hx'; exact (List.mem_cons.mp hx).elim hv₂_ne_v₁ hv₂_notMem_bs₁
        · -- `EventMergeTurn` (`G_2`)
          right
          refine Set.mem_iUnion₂.mpr ⟨y₁, hy₁_in, Set.mem_iUnion₂.mpr ⟨y₂, hy₂_cp,
            Set.mem_iUnion₂.mpr ⟨u₁, hu₁_row, Set.mem_iUnion₂.mpr ⟨c₁, hc₁_mem,
              Set.mem_iUnion₂.mpr ⟨z, hz_cand, Set.mem_iUnion₂.mpr ⟨u₂, hu₂_row,
                Set.mem_iUnion₂.mpr ⟨c₂, hc₂_suf, ?_⟩⟩⟩⟩⟩⟩⟩
          exact happ_rb (fun h ↦ (hbs₂_mem v₂ h).2.2 rfl) hbs₂_len hbs₂_nd
            (fun b hb ↦ ⟨(hbs₂_mem b hb).1, (hbs₂_mem b hb).2.1⟩) hbs₂_tar
      · -- Disjoint -> `EventRBRBDisj` (`G_1`)
        obtain ⟨c₂, hc₂_mem, bs₂, hbs₂_len, hbs₂_nd, hbs₂_mem, hbs₂_src, hbs₂_tar, _⟩ :=
          encode_transmissive_path ht₂ hlast₂ hlen₂N
        left; left; right
        refine Set.mem_iUnion₂.mpr ⟨y₁, hy₁_in, Set.mem_iUnion₂.mpr ⟨y₂, hy₂_cp,
          Set.mem_iUnion₂.mpr ⟨u₁, hu₁_row, Set.mem_iUnion₂.mpr ⟨u₂, hu₂_row,
            Set.mem_iUnion₂.mpr ⟨c₁, hc₁_mem, Set.mem_iUnion₂.mpr ⟨c₂, hc₂_mem, ?_⟩⟩⟩⟩⟩⟩
        refine happ_rb (fun h ↦ hv₂_notOn (hbs₂_mem v₂ h).2) hbs₂_len hbs₂_nd ?_ hbs₂_tar
        intro b hb
        refine ⟨(hbs₂_mem b hb).1, fun h ↦ ?_⟩
        rcases hbs₂_src b hb with rfl | rfl | ⟨i, hti, rfl⟩
        · exact hov (Or.inl h)
        · exact hov (Or.inr (Or.inl h))
        · exact hov (Or.inr (Or.inr ⟨i, hti, h⟩))

/-- Main deterministic dichotomy for `\label{lemma-line-lower-2}`: if `0` is occupied by time
`t ≥ 1` in symmetric line growth with `r = 2`, then either `0 ∈ ξ₀`, or `EventStep2` holds, or
`HorizCloseSatEvent` holds for `ξ₀` or its transpose `Prod.swap '' ξ₀`. -/
theorem origin_mem_crossGrowth_dichotomy {ρ t : ℕ} (ht : 1 ≤ t) {ξ₀ : Set (ℤ × ℤ)}
    (h0 : ((0 : ℤ), (0 : ℤ)) ∈ crossGrowth (lineGrowthZeroSet 2 2) ρ ξ₀ t) :
    ((0 : ℤ), (0 : ℤ)) ∈ ξ₀ ∨
      ξ₀ ∈ EventStep2 ρ (t * ρ) ∨
      ξ₀ ∈ HorizCloseSatEvent ρ (2 * ρ * t) (t * ρ) ∨
      Prod.swap '' ξ₀ ∈ HorizCloseSatEvent ρ (2 * ρ * t) (t * ρ) := by
  classical
  set M := 2 * ρ * t
  set N := t * ρ
  set S : Set (ℤ × ℤ) := (symBox M : Set (ℤ × ℤ))
  set A : ℕ → Set (ℤ × ℤ) := fun k ↦ crossGrowthOn (lineGrowthZeroSet 2 2) ρ S ξ₀ k
  by_cases h0ξ : ((0 : ℤ), (0 : ℤ)) ∈ ξ₀
  · exact Or.inl h0ξ
  have h0S : ((0 : ℤ), (0 : ℤ)) ∈ A t :=
    mem_crossGrowthOn_symBox_of_mem_crossGrowth
      (by
        dsimp [M]; rw [Nat.mul_assoc, Nat.mul_comm t ρ]
        exact Nat.le_mul_of_pos_left _ (by omega))
      h0
  by_cases hno : NoCloseParallelSat ρ S (A (t - 1))
  · -- Step 2: transmissive path ending at `(0, 0)`.
    right; left
    obtain ⟨p, b₁, b₂, turnB, htr, hlast, hlen⟩ :=
      exists_isTransmissivePath_of_mem_crossGrowthOn ht le_rfl hno h0S h0ξ
    have hlenN : p.length - 1 ≤ N :=
      hlen.trans (Nat.mul_le_mul_right ρ (Nat.sub_le t 1))
    obtain ⟨c, hc_mem, bs, hbs_len, hbs_nd, hbs_mem, _, hbs_tar, _⟩ :=
      encode_transmissive_path htr hlast hlenN
    exact Set.mem_iUnion₂.mpr ⟨c, hc_mem,
      ⟨bs, hbs_len, hbs_nd, fun b hb ↦ (hbs_mem b hb).1, hbs_tar⟩⟩
  · -- Steps 3 & 4: minimal `s₀ ≤ t - 1` where `NoCloseParallelSat ρ S (A s₀)` fails.
    right; right
    have hex : ∃ s, ¬ NoCloseParallelSat ρ S (A s) := ⟨t - 1, hno⟩
    let s₀ := Nat.find hex
    have hs₀_fail : ¬ NoCloseParallelSat ρ S (A s₀) := Nat.find_spec hex
    have hs₀_le : s₀ ≤ t - 1 := Nat.find_min' hex hno
    have hs₀_prev : 1 ≤ s₀ → NoCloseParallelSat ρ S (A (s₀ - 1)) := fun hs1 ↦
      by_contra fun hf ↦ Nat.find_min hex (by omega) hf
    have hs₀N : s₀ * ρ ≤ N := Nat.mul_le_mul_right ρ (by omega)
    rw [noCloseParallelSat_def, not_and_or] at hs₀_fail
    rcases hs₀_fail with hH | hV
    · left
      push Not at hH
      obtain ⟨y₁, y₂, h1, h2, hne, hle⟩ := hH
      exact mem_horizCloseSatEvent_of_first_horiz hs₀N ⟨y₁, y₂, hne, hle, h1, h2⟩ hs₀_prev
    · right
      push Not at hV
      obtain ⟨x₁, x₂, h1, h2, hne, hle⟩ := hV
      have hswapA : ∀ k, crossGrowthOn (lineGrowthZeroSet 2 2) ρ S (Prod.swap '' ξ₀) k =
          Prod.swap '' A k := fun k ↦
        crossGrowthOn_symBox_swap_image (preimage_swap_lineGrowthZeroSet_symm 2) ρ M ξ₀ k
      have h1' : IsSatHoriz ρ S (crossGrowthOn (lineGrowthZeroSet 2 2) ρ S (Prod.swap '' ξ₀) s₀)
          x₁ := by
        rw [hswapA s₀]; dsimp only [S]; rw [← image_swap_symBox M, isSatHoriz_swap_image]; exact h1
      have h2' : IsSatHoriz ρ S (crossGrowthOn (lineGrowthZeroSet 2 2) ρ S (Prod.swap '' ξ₀) s₀)
          x₂ := by
        rw [hswapA s₀]; dsimp only [S]; rw [← image_swap_symBox M, isSatHoriz_swap_image]; exact h2
      have hprev' : 1 ≤ s₀ → NoCloseParallelSat ρ S
          (crossGrowthOn (lineGrowthZeroSet 2 2) ρ S (Prod.swap '' ξ₀) (s₀ - 1)) := fun hs1 ↦ by
        rw [hswapA (s₀ - 1)]; dsimp only [S]
        rw [← image_swap_symBox M, noCloseParallelSat_swap_image]
        exact hs₀_prev hs1
      exact mem_horizCloseSatEvent_of_first_horiz hs₀N ⟨x₁, x₂, hne, hle, h1', h2'⟩ hprev'

end DeterministicDichotomy

end Papers.arxiv_2305_04378
