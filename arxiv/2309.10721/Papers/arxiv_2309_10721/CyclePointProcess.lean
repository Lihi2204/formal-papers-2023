module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksii Galganov, Andrii Ilienko, "Short
   cycles of random permutations with cycle weights: point processes approach",
   arXiv:2309.10721, https://arxiv.org/abs/2309.10721, DOI:
   https://doi.org/10.1016/j.spl.2024.110169. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2309_10721.CyclePointMeasure
public import TauCeti.MeasureTheory.Function.TendstoInDistribution

import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Positivity

/-!
# Vague Convergence of Cycle Point Processes

Joint falling-factorial moment calculations on single-level rectangular boxes and the proof of
Theorem `\ref{th:main}` of Galganov--Ilienko (2024): under the stability condition
`CycleWeightStable θ`, the finite-$n$ cycle point process $\Psi_n$
(`cyclePointMeasure n`) converges vaguely in distribution to the Poisson random measure
$\Psi$ (`cyclePoissonLaw θ`) on `CycleSpace`, together with explicit specializations to
uniform, Ewens, and fixed-point tilted random permutations.

## Main declarations

- `tendsto_cyclePointMeasure`,
  `tendstoInDistribution_cyclePointMeasure`,
  `tendsto_cyclePointMeasure_nat`,
  `tendstoInDistribution_cyclePointMeasure_nat`: Theorem `\ref{th:main}`
  ($\Psi_n \xrightarrow{vd} \Psi$).
- `tendsto_cyclePointMeasure_uniform`,
  `tendstoInDistribution_cyclePointMeasure_uniform`,
  `tendsto_cyclePointMeasure_ewens`,
  `tendstoInDistribution_cyclePointMeasure_ewens`,
  `tendsto_cyclePointMeasure_tilted_fixedPoints`,
  `tendstoInDistribution_cyclePointMeasure_tilted_fixedPoints`: instantiations on
  uniform, Ewens ($c > 0$), and fixed-point tilted cycle-weight models.

## Source correspondence

Source file: `Cycles.tex` (`arXiv:2309.10721`):

- Theorem `\ref{th:main}` (Section `\ref{sec:main}`):
  `tendsto_cyclePointMeasure`,
  `tendstoInDistribution_cyclePointMeasure`,
  `tendsto_cyclePointMeasure_nat`,
  `tendstoInDistribution_cyclePointMeasure_nat`.

-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal Nat NNReal Topology

namespace Papers.arxiv_2309_10721

open scoped CycleDiscrete

section FallingFactorialMoments

private lemma card_not_injective_le {I : Type*} [Fintype I] [DecidableEq I] (n : ℕ) :
    (#(Finset.univ.filter fun f : I → Fin n ↦ ¬ Function.Injective f) : ℝ) ≤
      (Fintype.card I : ℝ) ^ 2 * (n : ℝ) ^ (Fintype.card I - 1) := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card I) with hs0 | hspos
  · have : IsEmpty I := Fintype.card_eq_zero_iff.mp hs0
    have hemp : Finset.univ.filter (fun f : I → Fin n ↦ ¬ Function.Injective f) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro f _
      rw [not_not]
      exact Function.injective_of_subsingleton f
    rw [hemp]
    simp
  · let pairs := (Finset.univ : Finset (I × I)).filter fun p ↦ p.1 ≠ p.2
    have hsub : Finset.univ.filter (fun f : I → Fin n ↦ ¬ Function.Injective f) ⊆
        pairs.biUnion fun p ↦ Finset.univ.filter fun f : I → Fin n ↦ f p.1 = f p.2 := by
      intro f hf
      have hnot := (Finset.mem_filter.mp hf).2
      rw [Function.Injective] at hnot
      push Not at hnot
      obtain ⟨a, b, hab, hne⟩ := hnot
      exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
    have hpair_card (p : I × I) (hp : p ∈ pairs) :
        #(Finset.univ.filter fun f : I → Fin n ↦ f p.1 = f p.2) ≤ n ^ (Fintype.card I - 1) := by
      have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      let res : (I → Fin n) → ({q : I // q ≠ p.2} → Fin n) := fun f q ↦ f q.1
      have hinj : Set.InjOn res (Finset.univ.filter fun f : I → Fin n ↦ f p.1 = f p.2) := by
        intro f₁ hf₁ f₂ hf₂ heq
        funext q
        by_cases hq : q = p.2
        · subst hq
          have h1 := (Finset.mem_filter.mp hf₁).2
          have h2 := (Finset.mem_filter.mp hf₂).2
          rw [← h1, ← h2]
          exact congrFun heq ⟨p.1, hpne⟩
        · exact congrFun heq ⟨q, hq⟩
      calc #(Finset.univ.filter fun f : I → Fin n ↦ f p.1 = f p.2)
          ≤ Fintype.card ({q : I // q ≠ p.2} → Fin n) := by
            simpa using Finset.card_le_card_of_injOn res (fun _ _ ↦ Finset.mem_univ _) hinj
        _ = n ^ Fintype.card {q : I // q ≠ p.2} := by rw [Fintype.card_fun, Fintype.card_fin]
        _ = n ^ (Fintype.card I - 1) := by
            congr 1
            have hc := Fintype.card_subtype_compl (fun q : I ↦ q = p.2)
            simp [hc]
    have hcard_le : #(Finset.univ.filter fun f : I → Fin n ↦ ¬ Function.Injective f) ≤
        (Fintype.card I) ^ 2 * n ^ (Fintype.card I - 1) := by
      calc #(Finset.univ.filter fun f : I → Fin n ↦ ¬ Function.Injective f)
          ≤ #(pairs.biUnion fun p ↦ Finset.univ.filter fun f : I → Fin n ↦ f p.1 = f p.2) :=
            Finset.card_le_card hsub
        _ ≤ ∑ p ∈ pairs, #(Finset.univ.filter fun f : I → Fin n ↦ f p.1 = f p.2) :=
            Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ pairs, n ^ (Fintype.card I - 1) := Finset.sum_le_sum hpair_card
        _ = #pairs * n ^ (Fintype.card I - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (Fintype.card I) ^ 2 * n ^ (Fintype.card I - 1) := by
            gcongr
            calc #pairs ≤ Fintype.card (I × I) := Finset.card_filter_le _ _
              _ = (Fintype.card I) ^ 2 := by rw [Fintype.card_prod, sq]
    exact_mod_cast hcard_le

private lemma normCycleSpace_congr_sigma {n : ℕ} (hn : 0 < n) {k₁ k₂ : ℕ}
    {hk₁ : 0 < k₁} {hk₂ : 0 < k₂} {tup₁ : Fin k₁ → Fin n} {tup₂ : Fin k₂ → Fin n}
    (h₁ : ∀ a, tup₁ ⟨0, hk₁⟩ ≤ tup₁ a) (h₂ : ∀ a, tup₂ ⟨0, hk₂⟩ ≤ tup₂ a)
    (heq : (⟨k₁, tup₁⟩ : Σ l, Fin l → Fin n) = ⟨k₂, tup₂⟩) :
    normCycleSpace n hn hk₁ tup₁ h₁ = normCycleSpace n hn hk₂ tup₂ h₂ := by
  obtain ⟨rfl, h⟩ := Sigma.ext_iff.mp heq
  cases eq_of_heq h
  rfl

private lemma prod_descPochhammer_cyclePointMeasure_eq {n : ℕ} (hn : 0 < n)
    {m : ℕ} {B : Fin m → Set CycleSpace} (hB_disj : Pairwise (Disjoint on B))
    (k : Fin m → ℕ) (hk : ∀ j, 0 < k j) (c : ∀ j, Fin (k j) → Set ℝ)
    (hc : ∀ j a, IsCubeInterval (c j a))
    (hB_eq : ∀ j, B j = CycleSpace.levelEmbed (k j) (hk j) ''
      {u : CycleLevel (k j) | ∀ a, u.1 a ∈ c j a})
    (r : Fin m → ℕ) (σ : Equiv.Perm (Fin n)) :
    (∏ j : Fin m, (descPochhammer ℝ (r j)).eval
        ((⌊((cyclePointMeasure n σ : Measure CycleSpace) (B j)).toReal⌋₊ : ℕ) : ℝ)) =
      (Nat.card {tup : ∀ p : (j : Fin m) × Fin (r j), Fin (k p.1) → Fin n //
        ((∀ p a, tup p ⟨0, hk p.1⟩ ≤ tup p a) ∧
        (∀ p a, (((tup p a).val + 1 : ℕ) : ℝ) / (n : ℝ) ∈ c p.1 a) ∧
        Function.Injective (fun q : Σ p : (j : Fin m) × Fin (r j), Fin (k p.1) ↦ tup q.1 q.2)) ∧
        ∀ p : (j : Fin m) × Fin (r j), IsCycleTuple σ (hk p.1) (tup p)} : ℝ) := by
  classical
  let I := Σ (p : (j : Fin m) × Fin (r j)), Fin (k p.1)
  let GoodTuples : Finset (∀ p : (j : Fin m) × Fin (r j), Fin (k p.1) → Fin n) :=
    Finset.univ.filter fun tup ↦
      (∀ p a, tup p ⟨0, hk p.1⟩ ≤ tup p a) ∧
      (∀ p a, (((tup p a).val + 1 : ℕ) : ℝ) / (n : ℝ) ∈ c p.1 a) ∧
      Function.Injective (fun q : I ↦ tup q.1 q.2)
  have hB_meas (j : Fin m) : MeasurableSet (B j) :=
    measurableSet_of_isLevelBox ⟨k j, hk j, c j, hc j, hB_eq j⟩
  let canonInB (j : Fin m) : Finset (Fin (k j) → Fin n) :=
    (canonCycleTuples σ (hk j)).filter fun tup ↦
      ∃ hmin : ∀ a, tup ⟨0, hk j⟩ ≤ tup a, normCycleSpace n hn (hk j) tup hmin ∈ B j
  have hcount_eq (j : Fin m) :
      ⌊((cyclePointMeasure n σ : Measure CycleSpace) (B j)).toReal⌋₊ = #(canonInB j) := by
    rw [cyclePointMeasure_apply n σ (hB_meas j), dite_eq_left hn]
    have hzero {l : ℕ} (hl : 0 < l) (hlk : l ≠ k j) :
        ((canonCycleTuples σ hl).attach.filter fun tup ↦
          normCycleSpace n hn hl tup.1 ((mem_canonCycleTuples_iff σ hl tup.1).mp tup.2).2 ∈
            B j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro tup _ hmem
      have he := CycleSpace.mem_levelSet_iff.mp
        (hB_eq j ▸ subset_levelSet_of_isLevelBox <| hmem)
      exact hlk (by simpa [level_normCycleSpace] using he)
    have hm_count : (∑ l ∈ (Finset.Icc 1 n).attach,
        (#((canonCycleTuples σ (Finset.mem_Icc.mp l.2).1).attach.filter fun tup ↦
          normCycleSpace n hn (Finset.mem_Icc.mp l.2).1 tup.1
            ((mem_canonCycleTuples_iff σ (Finset.mem_Icc.mp l.2).1 tup.1).mp tup.2).2 ∈ B j) :
          ℝ≥0∞)) = (#(canonInB j) : ℝ≥0∞) := by
      by_cases hkn : k j ≤ n
      · have hk_mem : k j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hk j, hkn⟩
        rw [Finset.sum_eq_single ⟨k j, hk_mem⟩]
        · refine congrArg Nat.cast (Finset.card_bij (fun tup _ ↦ tup.1) (fun tup htup ↦ ?_)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun tup htup ↦ ?_))
          · obtain ⟨_, hB⟩ := Finset.mem_filter.mp htup
            exact Finset.mem_filter.mpr ⟨tup.2, _, hB⟩
          · obtain ⟨ht_mem, _, hB⟩ := Finset.mem_filter.mp htup
            exact ⟨⟨tup, ht_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hB⟩,
              rfl⟩
        · intro l _ hl
          rw [hzero (Finset.mem_Icc.mp l.2).1 (fun h ↦ hl (Subtype.ext h)), Finset.card_empty,
            Nat.cast_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_attach _ _))
      · have hgt : Fintype.card (Fin n) < k j := by rw [Fintype.card_fin]; omega
        have hc0 : canonCycleTuples σ (hk j) = ∅ := by
          rw [← Finset.card_eq_zero, card_canonCycleTuples σ (hk j), cycleCount_eq_zero_of_lt σ hgt]
        have hcan0 : canonInB j = ∅ := by simp [canonInB, hc0]
        rw [hcan0, Finset.card_empty, Nat.cast_zero]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hlk : l.1 ≠ k j := by have := (Finset.mem_Icc.mp l.2).2; omega
        rw [hzero (Finset.mem_Icc.mp l.2).1 hlk, Finset.card_empty, Nat.cast_zero]
    rw [hm_count]; simp
  have hpoch (j : Fin m) :
      (descPochhammer ℝ (r j)).eval
          ((⌊((cyclePointMeasure n σ : Measure CycleSpace) (B j)).toReal⌋₊ : ℕ) : ℝ) =
        (#(Finset.univ.filter fun f : Fin (r j) → canonInB j ↦ Function.Injective f) : ℝ) := by
    rw [hcount_eq j, descPochhammer_eval_eq_descFactorial]
    norm_cast
    have hcard : #(Finset.univ.filter fun f : Fin (r j) → canonInB j ↦
        Function.Injective f) = Fintype.card (Fin (r j) ↪ canonInB j) :=
      Finset.card_bij (fun f hf ↦ ⟨f, (Finset.mem_filter.mp hf).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using congrArg DFunLike.coe h)
        (fun e _ ↦ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩, rfl⟩)
    rw [hcard, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
  have hrhs_card : (Nat.card {tup : ∀ p : (j : Fin m) × Fin (r j), Fin (k p.1) → Fin n //
        ((∀ p a, tup p ⟨0, hk p.1⟩ ≤ tup p a) ∧
        (∀ p a, (((tup p a).val + 1 : ℕ) : ℝ) / (n : ℝ) ∈ c p.1 a) ∧
        Function.Injective (fun q : I ↦ tup q.1 q.2)) ∧
        ∀ p : (j : Fin m) × Fin (r j), IsCycleTuple σ (hk p.1) (tup p)} : ℝ) =
      (#(GoodTuples.filter fun tup ↦
        ∀ p : (j : Fin m) × Fin (r j), IsCycleTuple σ (hk p.1) (tup p)) : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
  rw [hrhs_card]
  simp_rw [hpoch]
  rw [← Nat.cast_prod, ← Fintype.card_piFinset]
  congr 1
  refine Finset.card_bij (fun f _ p ↦ (f p.1 p.2).1) (fun f hf ↦ ?_)
    (fun f₁ _ f₂ _ h ↦ by funext j a; exact Subtype.ext (congrFun h ⟨j, a⟩)) (fun tup htup ↦ ?_)
  · rw [Fintype.mem_piFinset] at hf
    have hf_inj (j : Fin m) : Function.Injective (fun a : Fin (r j) ↦ f j a) :=
      (Finset.mem_filter.mp (hf j)).2
    have hcan (p : (j : Fin m) × Fin (r j)) :
        IsCanonCycleTuple σ (hk p.1) (f p.1 p.2).1 ∧
        ∃ hmin : ∀ a, (f p.1 p.2).1 ⟨0, hk p.1⟩ ≤ (f p.1 p.2).1 a,
          normCycleSpace n hn (hk p.1) (f p.1 p.2).1 hmin ∈ B p.1 := by
      have hm := Finset.mem_filter.mp (f p.1 p.2).2
      exact ⟨(mem_canonCycleTuples_iff σ (hk p.1) _).mp hm.1, hm.2⟩
    have hdisj_p : Pairwise fun p₁ p₂ : (j : Fin m) × Fin (r j) ↦
        _root_.Disjoint (Set.range (f p₁.1 p₁.2).1) (Set.range (f p₂.1 p₂.2).1) := by
      rintro ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ hpne
      refine IsCanonCycleTuple.disjoint_of_ne (hcan ⟨j₁, a₁⟩).1 (hcan ⟨j₂, a₂⟩).1 ?_
      intro heq
      rcases eq_or_ne j₁ j₂ with rfl | hj
      · have heq_v : (f j₁ a₁).1 = (f j₁ a₂).1 := by
          simpa using eq_of_heq (Sigma.ext_iff.mp heq).2
        exact hpne (congrArg _ (hf_inj j₁ (Subtype.ext heq_v)))
      · obtain ⟨hmin₁, hB₁⟩ := (hcan ⟨j₁, a₁⟩).2
        obtain ⟨hmin₂, hB₂⟩ := (hcan ⟨j₂, a₂⟩).2
        exact Set.disjoint_left.mp (hB_disj hj) hB₁
          (normCycleSpace_congr_sigma hn hmin₁ hmin₂ heq ▸ hB₂)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun p a ↦ (hcan p).1.2 a, fun p a ↦ ?_, ?_⟩, fun p ↦ (hcan p).1.1⟩
    · obtain ⟨hmin, hB_mem⟩ := (hcan p).2
      rw [hB_eq p.1] at hB_mem; obtain ⟨u, hu, hu_eq⟩ := hB_mem
      simpa [CycleSpace.levelEmbed_injective (k p.1) (hk p.1) hu_eq] using hu a
    · rintro ⟨p₁, a₁⟩ ⟨p₂, a₂⟩ heq
      rcases eq_or_ne p₁ p₂ with rfl | hpne
      · congr 1; exact (hcan p₁).1.1.1 heq
      · exact False.elim (Set.disjoint_left.mp (hdisj_p hpne) ⟨a₁, rfl⟩ ⟨a₂, heq.symm⟩)
  · obtain ⟨ht_good, ht_cyc⟩ := Finset.mem_filter.mp htup
    obtain ⟨ht_min, ht_c, ht_inj⟩ := (Finset.mem_filter.mp ht_good).2
    have hcan_p (p : (j : Fin m) × Fin (r j)) : tup p ∈ canonInB p.1 := by
      refine Finset.mem_filter.mpr ⟨(mem_canonCycleTuples_iff σ (hk p.1) (tup p)).mpr
        ⟨ht_cyc p, ht_min p⟩, ht_min p, ?_⟩
      rw [hB_eq p.1]; exact ⟨normCyclePoint n hn (hk p.1) (tup p) (ht_min p), ht_c p, rfl⟩
    refine ⟨fun j a ↦ ⟨tup ⟨j, a⟩, hcan_p ⟨j, a⟩⟩, ?_, by funext p; rfl⟩
    rw [Fintype.mem_piFinset]; intro j
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a₁ a₂ ha ↦ ?_⟩
    have hinj := @ht_inj ⟨⟨j, a₁⟩, ⟨0, hk j⟩⟩ ⟨⟨j, a₂⟩, ⟨0, hk j⟩⟩
      (congrFun (congrArg Subtype.val ha) _)
    exact eq_of_heq (Sigma.ext_iff.mp (congrArg Sigma.fst hinj)).2

private lemma factorialMoment_cyclePointMeasure_eq {θ : ℕ → ℝ≥0} {n : ℕ} (hn : 0 < n)
    (hn_w : 0 < cycleWeightNorm θ n)
    {m : ℕ} {B : Fin m → Set CycleSpace} (hB_disj : Pairwise (Disjoint on B))
    (k : Fin m → ℕ) (hk : ∀ j, 0 < k j) (c : ∀ j, Fin (k j) → Set ℝ)
    (hc : ∀ j a, IsCubeInterval (c j a))
    (hB_eq : ∀ j, B j = CycleSpace.levelEmbed (k j) (hk j) ''
      {u : CycleLevel (k j) | ∀ a, u.1 a ∈ c j a})
    (r : Fin m → ℕ) :
    let P : Measure (Equiv.Perm (Fin n)) := cycleWeightedMeasure θ n
    let I := Σ (p : (j : Fin m) × Fin (r j)), Fin (k p.1)
    let goodCount : ℕ := Nat.card {tup : ∀ p : (j : Fin m) × Fin (r j), Fin (k p.1) → Fin n //
      (∀ p a, tup p ⟨0, hk p.1⟩ ≤ tup p a) ∧
      (∀ p a, (((tup p a).val + 1 : ℕ) : ℝ) / (n : ℝ) ∈ c p.1 a) ∧
      Function.Injective (fun q : I ↦ tup q.1 q.2)}
    ∫ σ, (∏ j : Fin m, (descPochhammer ℝ (r j)).eval
        ((⌊((cyclePointMeasure n σ : Measure CycleSpace) (B j)).toReal⌋₊ : ℕ) : ℝ)) ∂P =
      ((cycleWeightNorm θ (n - ∑ j : Fin m, r j * k j) : ℝ) *
          (((n - ∑ j : Fin m, r j * k j).factorial : ℝ) *
            (n : ℝ) ^ (∑ j : Fin m, r j * k j)) /
          ((cycleWeightNorm θ n : ℝ) * (n.factorial : ℝ))) *
        (∏ j : Fin m, (θ (k j) : ℝ) ^ (r j)) *
        ((goodCount : ℝ) / (n : ℝ) ^ (∑ j : Fin m, r j * k j)) := by
  classical
  intro P I goodCount
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_cycleWeightedMeasure hn_w
  let GoodTuples : Finset (∀ p : (j : Fin m) × Fin (r j), Fin (k p.1) → Fin n) :=
    Finset.univ.filter fun tup ↦
      (∀ p a, tup p ⟨0, hk p.1⟩ ≤ tup p a) ∧
      (∀ p a, (((tup p a).val + 1 : ℕ) : ℝ) / (n : ℝ) ∈ c p.1 a) ∧
      Function.Injective (fun q : I ↦ tup q.1 q.2)
  have hgoodCount : goodCount = #GoodTuples := by
    dsimp only [goodCount, GoodTuples]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let s : ℕ := ∑ j : Fin m, r j * k j
  have hprod_card (σ : Equiv.Perm (Fin n)) :
      (∏ j : Fin m, (descPochhammer ℝ (r j)).eval
          ((⌊((cyclePointMeasure n σ : Measure CycleSpace) (B j)).toReal⌋₊ : ℕ) : ℝ)) =
        (#(GoodTuples.filter fun tup ↦
          ∀ p : (j : Fin m) × Fin (r j), IsCycleTuple σ (hk p.1) (tup p)) : ℝ) := by
    rw [prod_descPochhammer_cyclePointMeasure_eq hn hB_disj k hk c hc hB_eq r σ,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
  simp_rw [hprod_card]
  have hsum_swap :
      ∫ σ, (#(GoodTuples.filter fun tup ↦
        ∀ p : (j : Fin m) × Fin (r j), IsCycleTuple σ (hk p.1) (tup p)) : ℝ) ∂P =
      ∑ tup ∈ GoodTuples,
        P.real {σ : Equiv.Perm (Fin n) |
          ∀ p : (j : Fin m) × Fin (r j), IsCycleTuple σ (hk p.1) (tup p)} := by
    have hfinite_int : ∫ σ, (#(GoodTuples.filter fun tup ↦
          ∀ p : (j : Fin m) × Fin (r j), IsCycleTuple σ (hk p.1) (tup p)) : ℝ) ∂P =
        ∑ tup ∈ GoodTuples,
          ∫ σ, (if ∀ p, IsCycleTuple σ (hk p.1) (tup p) then (1 : ℝ) else 0) ∂P := by
      have hsum_fn (σ : Equiv.Perm (Fin n)) :
          (#(GoodTuples.filter fun tup ↦
              ∀ p : (j : Fin m) × Fin (r j), IsCycleTuple σ (hk p.1) (tup p)) : ℝ) =
            ∑ tup ∈ GoodTuples, if ∀ p, IsCycleTuple σ (hk p.1) (tup p) then (1 : ℝ) else 0 := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> simp
      simp_rw [hsum_fn]
      exact integral_finsetSum _ fun _ _ ↦ Integrable.of_finite
    rw [hfinite_int]
    refine Finset.sum_congr rfl fun tup _ ↦ ?_
    have hm : MeasurableSet {σ : Equiv.Perm (Fin n) |
        ∀ p : (j : Fin m) × Fin (r j), IsCycleTuple σ (hk p.1) (tup p)} :=
      (Set.toFinite _).measurableSet
    rw [← MeasureTheory.integral_indicator_one hm]
    exact integral_congr_ae (ae_of_all _ fun σ ↦ by simp [Set.indicator_apply])
  rw [hsum_swap]
  have hs_eq : (∑ p : (j : Fin m) × Fin (r j), k p.1) = s := by
    rw [Fintype.sum_sigma]; simp [s, Finset.sum_const]
  have htheta_eq : (∏ p : (j : Fin m) × Fin (r j), (θ (k p.1) : ℝ)) =
      ∏ j : Fin m, (θ (k j) : ℝ) ^ (r j) := by
    rw [Fintype.prod_sigma]; simp [Finset.prod_const]
  have hterm (tup : ∀ p : (j : Fin m) × Fin (r j), Fin (k p.1) → Fin n)
      (htup : tup ∈ GoodTuples) :
      P.real {σ : Equiv.Perm (Fin n) |
        ∀ p : (j : Fin m) × Fin (r j), IsCycleTuple σ (hk p.1) (tup p)} =
        ((cycleWeightNorm θ (n - s) : ℝ) * (((n - s).factorial : ℝ) * (n : ℝ) ^ s) /
          ((cycleWeightNorm θ n : ℝ) * (n.factorial : ℝ))) *
          (∏ j : Fin m, (θ (k j) : ℝ) ^ (r j)) / (n : ℝ) ^ s := by
    have hinj_tot : Function.Injective (fun q : I ↦ tup q.1 q.2) :=
      (Finset.mem_filter.mp htup).2.2.2
    have hinj_p (p : (j : Fin m) × Fin (r j)) : Function.Injective (tup p) := fun a₁ a₂ h ↦
      eq_of_heq (Sigma.ext_iff.mp (hinj_tot (a₁ := ⟨p, a₁⟩) (a₂ := ⟨p, a₂⟩) h)).2
    have hdisj_p : Pairwise fun p₁ p₂ : (j : Fin m) × Fin (r j) ↦
        _root_.Disjoint (Set.range (tup p₁)) (Set.range (tup p₂)) := by
      intro p₁ p₂ hpne
      rw [_root_.Set.disjoint_left]
      rintro _ ⟨a₁, rfl⟩ ⟨a₂, ha₂⟩
      exact hpne (congrArg Sigma.fst (hinj_tot (a₁ := ⟨p₁, a₁⟩) (a₂ := ⟨p₂, a₂⟩) ha₂.symm))
    let eIdx := Fintype.equivFin ((j : Fin m) × Fin (r j))
    have hprob := cycleWeightedMeasure_real_contains_cycles θ n hn_w
      (fun l ↦ hk (eIdx.symm l).1) (fun l ↦ tup (eIdx.symm l))
      (fun l ↦ hinj_p (eIdx.symm l)) (fun l₁ l₂ hl ↦ hdisj_p (eIdx.symm.injective.ne hl))
    have hset_eq : {σ : Equiv.Perm (Fin n) | ∀ p : (j : Fin m) × Fin (r j),
          IsCycleTuple σ (hk p.1) (tup p)} =
        {σ : Equiv.Perm (Fin n) |
          ∀ l, IsCycleTuple σ (hk (eIdx.symm l).1) (tup (eIdx.symm l))} := by
      ext σ; exact eIdx.symm.forall_congr_right.symm
    have hs_e : ∑ l, k (eIdx.symm l).1 = s :=
      hs_eq ▸ Fintype.sum_equiv eIdx.symm _ _ fun _ ↦ rfl
    have htheta_e : (∏ l, (θ (k (eIdx.symm l).1) : ℝ)) = ∏ j : Fin m, (θ (k j) : ℝ) ^ (r j) :=
      htheta_eq ▸ Fintype.prod_equiv eIdx.symm _ _ fun _ ↦ rfl
    rw [hset_eq, hprob, hs_e, htheta_e]
    field_simp [show (n : ℝ) ≠ 0 by positivity]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hgoodCount]
  dsimp only [s]; ring

private lemma cycleSpaceIntensity_eq_mul_of_subset (θ : ℕ → ℝ≥0) {k : ℕ} (hk : 0 < k)
    {B : Set CycleSpace} (hBm : MeasurableSet B) (hB : B ⊆ CycleSpace.levelSet k) :
    cycleSpaceIntensity θ B = (θ k : ℝ≥0∞) * cycleLevelMeasure k hk B := by
  rw [cycleSpaceIntensity_def, Measure.sum_apply _ hBm]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [tsum_eq_single m]
  · simp [smul_apply]
  · intro t ht
    have hemp : CycleSpace.levelEmbed (t + 1) (Nat.succ_pos t) ⁻¹' B = ∅ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hmem
      have he : t + 1 = m + 1 := CycleSpace.mem_levelSet_iff.mp (hB hmem)
      omega
    rw [smul_apply, smul_eq_mul, cycleLevelMeasure_apply (Nat.succ_pos t) hBm, hemp,
      Set.image_empty, measure_empty, mul_zero]

private lemma tendsto_goodTuples_div_pow {m : ℕ} (k : Fin m → ℕ) (hk : ∀ j, 0 < k j)
    (c : ∀ j, Fin (k j) → Set ℝ) (hc : ∀ j a, IsCubeInterval (c j a)) (r : Fin m → ℕ) :
    Tendsto
      (fun n : ℕ ↦ if 0 < n then
        ((Nat.card {tup : ∀ p : (j : Fin m) × Fin (r j), Fin (k p.1) → Fin n //
          (∀ p a, tup p ⟨0, hk p.1⟩ ≤ tup p a) ∧
          (∀ p a, (((tup p a).val + 1 : ℕ) : ℝ) / (n : ℝ) ∈ c p.1 a) ∧
          Function.Injective
            (fun q : Σ p : (j : Fin m) × Fin (r j), Fin (k p.1) ↦ tup q.1 q.2)} : ℝ) /
          (n : ℝ) ^ (∑ j : Fin m, r j * k j))
        else 0)
      atTop
      (𝓝 (∏ j : Fin m,
        ((volume : Measure (Fin (k j) → ℝ)).real
          {x : Fin (k j) → ℝ | (∀ a, x a ∈ c j a) ∧ ∀ a, x ⟨0, hk j⟩ ≤ x a}) ^ (r j))) := by
  classical
  let s : ℕ := ∑ j : Fin m, r j * k j
  let I := Σ (p : (j : Fin m) × Fin (r j)), Fin (k p.1)
  have hI_card : Fintype.card I = s := by
    rw [Fintype.card_sigma, Fintype.sum_sigma]; simp [s, Finset.sum_const]
  let BoxTuples (n : ℕ) : Finset (∀ p : (j : Fin m) × Fin (r j), Fin (k p.1) → Fin n) :=
    Finset.univ.filter fun tup ↦
      (∀ p a, tup p ⟨0, hk p.1⟩ ≤ tup p a) ∧
      (∀ p a, (((tup p a).val + 1 : ℕ) : ℝ) / (n : ℝ) ∈ c p.1 a)
  let GoodTuples (n : ℕ) : Finset (∀ p : (j : Fin m) × Fin (r j), Fin (k p.1) → Fin n) :=
    Finset.univ.filter fun tup ↦
      (∀ p a, tup p ⟨0, hk p.1⟩ ≤ tup p a) ∧
      (∀ p a, (((tup p a).val + 1 : ℕ) : ℝ) / (n : ℝ) ∈ c p.1 a) ∧
      Function.Injective (fun q : I ↦ tup q.1 q.2)
  have hBox_card (n : ℕ) : (#(BoxTuples n) : ℝ) =
      ∏ p : (j : Fin m) × Fin (r j),
        (#(Finset.univ.filter fun tup : Fin (k p.1) → Fin n ↦
          (∀ a, tup ⟨0, hk p.1⟩ ≤ tup a) ∧
          ∀ a, (((tup a).val + 1 : ℕ) : ℝ) / (n : ℝ) ∈ c p.1 a) : ℝ) := by
    rw [← Nat.cast_prod, ← Fintype.card_piFinset]; congr 1
    refine Finset.card_bij (fun tup _ p ↦ tup p) (fun tup htup ↦ ?_)
      (fun _ _ _ _ h ↦ h) (fun tup htup ↦ ?_)
    · obtain ⟨hmin, hc_t⟩ := (Finset.mem_filter.mp htup).2
      exact Fintype.mem_piFinset.mpr fun p ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin p, hc_t p⟩
    · rw [Fintype.mem_piFinset] at htup
      exact ⟨tup, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun p ↦ (Finset.mem_filter.mp (htup p)).2.1,
        fun p ↦ (Finset.mem_filter.mp (htup p)).2.2⟩, rfl⟩
  have hBox_lim : Tendsto
      (fun n : ℕ ↦ if 0 < n then (#(BoxTuples n) : ℝ) / (n : ℝ) ^ s else 0)
      atTop
      (𝓝 (∏ j : Fin m,
        ((volume : Measure (Fin (k j) → ℝ)).real
          {x : Fin (k j) → ℝ | (∀ a, x a ∈ c j a) ∧ ∀ a, x ⟨0, hk j⟩ ≤ x a}) ^ (r j))) := by
    have hprod_p : Tendsto
        (fun n : ℕ ↦ ∏ p : (j : Fin m) × Fin (r j),
          if 0 < n then
            (#(Finset.univ.filter fun tup : Fin (k p.1) → Fin n ↦
              (∀ a, tup ⟨0, hk p.1⟩ ≤ tup a) ∧
              ∀ a, (((tup a).val + 1 : ℕ) : ℝ) / (n : ℝ) ∈ c p.1 a) : ℝ) / (n : ℝ) ^ (k p.1)
          else 0)
        atTop
        (𝓝 (∏ p : (j : Fin m) × Fin (r j),
          (volume : Measure (Fin (k p.1) → ℝ)).real
            {x : Fin (k p.1) → ℝ | (∀ a, x a ∈ c p.1 a) ∧ ∀ a, x ⟨0, hk p.1⟩ ≤ x a})) :=
      tendsto_finsetProd Finset.univ fun p _ ↦
        (tendsto_card_levelBox_div_pow (hk p.1) (c p.1) (hc p.1)).congr fun n ↦ by
          split_ifs <;> simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hrhs_p : (∏ p : (j : Fin m) × Fin (r j),
          (volume : Measure (Fin (k p.1) → ℝ)).real
            {x : Fin (k p.1) → ℝ | (∀ a, x a ∈ c p.1 a) ∧ ∀ a, x ⟨0, hk p.1⟩ ≤ x a}) =
        ∏ j : Fin m,
          ((volume : Measure (Fin (k j) → ℝ)).real
            {x : Fin (k j) → ℝ | (∀ a, x a ∈ c j a) ∧ ∀ a, x ⟨0, hk j⟩ ≤ x a}) ^ (r j) := by
      rw [Fintype.prod_sigma]
      exact Finset.prod_congr rfl fun j _ ↦ by
        change (∏ _y : Fin (r j), (volume : Measure (Fin (k j) → ℝ)).real
          {x : Fin (k j) → ℝ | (∀ a, x a ∈ c j a) ∧ ∀ a, x ⟨0, hk j⟩ ≤ x a}) = _
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hrhs_p] at hprod_p
    refine hprod_p.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : 0 < n := hn
    rw [ite_eq_left hn0, hBox_card n]
    simp_rw [ite_eq_left hn0, Finset.prod_div_distrib]; congr 1
    rw [Finset.prod_pow_eq_pow_sum]; congr 1; rw [Fintype.sum_sigma]; simp [s, Finset.sum_const]
  have hdiff_lim : Tendsto
      (fun n : ℕ ↦ (if 0 < n then (#(BoxTuples n) : ℝ) / (n : ℝ) ^ s else 0) -
        (if 0 < n then (#(GoodTuples n) : ℝ) / (n : ℝ) ^ s else 0)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr_dist ?_
    have hdiv : Tendsto (fun n : ℕ ↦ (s : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [eventually_ge_atTop 1, (Metric.tendsto_nhds.mp hdiv) ε hε] with n hn hns
    have hn0 : 0 < n := hn
    rw [Real.dist_eq, sub_zero, ite_eq_left hn0, ite_eq_left hn0, ← sub_div]
    have hGood_sub : GoodTuples n ⊆ BoxTuples n := fun tup htup ↦ by
      obtain ⟨-, h1, h2, -⟩ := Finset.mem_filter.mp htup
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
    have hsub_le : (#(BoxTuples n) : ℝ) - (#(GoodTuples n) : ℝ) ≤
        (s : ℝ) ^ 2 * (n : ℝ) ^ (s - 1) := by
      let eI : (∀ p : (j : Fin m) × Fin (r j), Fin (k p.1) → Fin n) ≃ (I → Fin n) :=
        { toFun := fun tup q ↦ tup q.1 q.2, invFun := fun f p a ↦ f ⟨p, a⟩,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      have hsdiff : BoxTuples n \ GoodTuples n ⊆
          Finset.univ.filter fun tup ↦ ¬ Function.Injective (fun q : I ↦ tup q.1 q.2) :=
        fun tup htup ↦ by
          obtain ⟨ht1, ht2⟩ := Finset.mem_sdiff.mp htup
          obtain ⟨hmin, hc_t⟩ := (Finset.mem_filter.mp ht1).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hinj ↦
            ht2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin, hc_t, hinj⟩)⟩
      have hinj_map : (#(Finset.univ.filter fun tup : ∀ p, Fin (k p.1) → Fin n ↦
          ¬ Function.Injective (fun q : I ↦ tup q.1 q.2)) : ℝ) =
          (#(Finset.univ.filter fun f : I → Fin n ↦ ¬ Function.Injective f) : ℝ) := by
        congr 1; exact Finset.card_bij (fun tup _ ↦ eI tup) (fun _ ht ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
          (fun _ _ _ _ h ↦ eI.injective h) (fun f hf ↦ ⟨eI.symm f, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩, eI.apply_symm_apply f⟩)
      rw [← Nat.cast_sub (Finset.card_le_card hGood_sub), ← Finset.card_sdiff_of_subset hGood_sub]
      calc (#(BoxTuples n \ GoodTuples n) : ℝ)
          ≤ (#(Finset.univ.filter fun tup : ∀ p, Fin (k p.1) → Fin n ↦
              ¬ Function.Injective (fun q : I ↦ tup q.1 q.2)) : ℝ) :=
            mod_cast Finset.card_le_card hsdiff
        _ = (#(Finset.univ.filter fun f : I → Fin n ↦ ¬ Function.Injective f) : ℝ) := hinj_map
        _ ≤ (Fintype.card I : ℝ) ^ 2 * (n : ℝ) ^ (Fintype.card I - 1) := card_not_injective_le n
        _ = (s : ℝ) ^ 2 * (n : ℝ) ^ (s - 1) := by rw [hI_card]
    have hnn : 0 ≤ ((#(BoxTuples n) : ℝ) - (#(GoodTuples n) : ℝ)) / (n : ℝ) ^ s :=
      div_nonneg (sub_nonneg.mpr (mod_cast Finset.card_le_card hGood_sub)) (by positivity)
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnn, abs_of_nonneg hnn]
    rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
    · have hemp : BoxTuples n \ GoodTuples n = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr
        fun tup htup ↦ by
          obtain ⟨hmin, hc_t⟩ := (Finset.mem_filter.mp htup).2
          have : IsEmpty I := Fintype.card_eq_zero_iff.mp (hI_card ▸ hs0)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin, hc_t,
            Function.injective_of_subsingleton _⟩
      rw [Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hGood_sub,
        sub_self, zero_div]; exact hε
    · have hpow : (s : ℝ) ^ 2 * (n : ℝ) ^ (s - 1) / (n : ℝ) ^ s = (s : ℝ) ^ 2 / (n : ℝ) := by
        have hs1 : s = (s - 1) + 1 := (Nat.sub_add_cancel hs_pos).symm
        conv_lhs => rhs; rw [hs1, pow_succ]
        field_simp [show (n : ℝ) ≠ 0 by positivity]
      calc ((#(BoxTuples n) : ℝ) - (#(GoodTuples n) : ℝ)) / (n : ℝ) ^ s
          ≤ (s : ℝ) ^ 2 * (n : ℝ) ^ (s - 1) / (n : ℝ) ^ s := by gcongr
        _ = (s : ℝ) ^ 2 / (n : ℝ) := hpow
        _ < ε := by rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hns
  have hGood_lim := hBox_lim.sub hdiff_lim
  rw [sub_zero] at hGood_lim
  refine hGood_lim.congr fun n ↦ ?_
  dsimp only [GoodTuples, s]
  split_ifs
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; ring
  · ring

private lemma tendsto_factorialMoment_cyclePointMeasure {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) {N₀ : ℕ}
    (hN₀ : ∀ n ≥ N₀, 0 < cycleWeightNorm θ n)
    (m : ℕ) (B : Fin m → Set CycleSpace) (hB_disj : Pairwise (Disjoint on B))
    (hB_good : ∀ j, IsLevelBox (B j) ∧ cycleSpaceIntensity θ (B j) < ∞) (r : Fin m → ℕ) :
    Tendsto
      (fun q : ℕ ↦ ∫ σ, (∏ j : Fin m, (descPochhammer ℝ (r j)).eval
          ((⌊((cyclePointMeasure (N₀ + q) σ : Measure CycleSpace) (B j)).toReal⌋₊ : ℕ) : ℝ))
          ∂(cycleWeightedMeasure θ (N₀ + q)))
      atTop
      (𝓝 (∏ j : Fin m, ((cycleSpaceIntensity θ).real (B j)) ^ (r j))) := by
  classical
  have hk_ex (j : Fin m) := (hB_good j).1
  choose k hk c hc hB_eq using hk_ex
  let s : ℕ := ∑ j : Fin m, r j * k j
  let I := Σ (p : (j : Fin m) × Fin (r j)), Fin (k p.1)
  let GoodTuples (n : ℕ) : Finset (∀ p : (j : Fin m) × Fin (r j), Fin (k p.1) → Fin n) :=
    Finset.univ.filter fun tup ↦
      (∀ p a, tup p ⟨0, hk p.1⟩ ≤ tup p a) ∧
      (∀ p a, (((tup p a).val + 1 : ℕ) : ℝ) / (n : ℝ) ∈ c p.1 a) ∧
      Function.Injective (fun q : I ↦ tup q.1 q.2)
  have hvol_eq (j : Fin m) :
      (cycleSpaceIntensity θ).real (B j) =
        (θ (k j) : ℝ) *
          (volume : Measure (Fin (k j) → ℝ)).real
            {x : Fin (k j) → ℝ | (∀ a, x a ∈ c j a) ∧ ∀ a, x ⟨0, hk j⟩ ≤ x a} := by
    have hlev : (cycleLevelMeasure (k j) (hk j)).real (B j) =
        (volume : Measure (Fin (k j) → ℝ)).real
          {x : Fin (k j) → ℝ | (∀ a, x a ∈ c j a) ∧ ∀ a, x ⟨0, hk j⟩ ≤ x a} := by
      rw [hB_eq j]
      exact cycleLevelMeasure_real_of_isLevelBox (hk j) (c j) (hc j)
    rw [← hlev]
    have hB_meas : MeasurableSet (B j) :=
      measurableSet_of_isLevelBox ⟨k j, hk j, c j, hc j, hB_eq j⟩
    have hB_sub : B j ⊆ CycleSpace.levelSet (k j) := by
      rw [hB_eq j]; exact subset_levelSet_of_isLevelBox
    rw [Measure.real, Measure.real,
      cycleSpaceIntensity_eq_mul_of_subset θ (hk j) hB_meas hB_sub,
      ENNReal.toReal_mul, ENNReal.coe_toReal]
  have hshift_good : Tendsto (fun q : ℕ ↦ (#(GoodTuples (N₀ + q)) : ℝ) / ((N₀ + q : ℕ) : ℝ) ^ s)
      atTop
      (𝓝 (∏ j : Fin m,
        ((volume : Measure (Fin (k j) → ℝ)).real
          {x : Fin (k j) → ℝ | (∀ a, x a ∈ c j a) ∧ ∀ a, x ⟨0, hk j⟩ ≤ x a}) ^ (r j))) := by
    have hcomp := (tendsto_goodTuples_div_pow k hk c hc r).comp (tendsto_add_atTop_nat N₀)
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hpos : 0 < q + N₀ := by omega
    rw [Function.comp_apply, ite_eq_left hpos, Nat.add_comm q N₀,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpref : Tendsto (fun q : ℕ ↦
      ((cycleWeightNorm θ ((N₀ + q) - s) : ℝ) *
        ((((N₀ + q) - s).factorial : ℝ) * ((N₀ + q : ℕ) : ℝ) ^ s) /
        ((cycleWeightNorm θ (N₀ + q) : ℝ) * (((N₀ + q).factorial : ℝ)))))
      atTop (𝓝 1) := by
    have ht1 := ((hθ.tendsto_div_sub s).mul
      (tendsto_sub_factorial_mul_pow_div_factorial s)).comp
      (tendsto_add_atTop_nat N₀)
    rw [one_mul] at ht1
    refine ht1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with q _
    have hq_pos : 0 < cycleWeightNorm θ (N₀ + q) := hN₀ (N₀ + q) (Nat.le_add_right N₀ q)
    have hwn : (cycleWeightNorm θ (N₀ + q) : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hq_pos.ne'
    have hnf : (((N₀ + q).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Function.comp_apply, Nat.add_comm q N₀]
    field_simp [hwn, hnf]
  have htot := (hpref.mul_const (∏ j : Fin m, (θ (k j) : ℝ) ^ (r j))).mul hshift_good
  have hlim_rhs : 1 * (∏ j : Fin m, (θ (k j) : ℝ) ^ (r j)) *
      (∏ j : Fin m, ((volume : Measure (Fin (k j) → ℝ)).real
        {x : Fin (k j) → ℝ | (∀ a, x a ∈ c j a) ∧ ∀ a, x ⟨0, hk j⟩ ≤ x a}) ^ (r j)) =
      ∏ j : Fin m, ((cycleSpaceIntensity θ).real (B j)) ^ (r j) := by
    rw [one_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hvol_eq j, mul_pow]
  rw [hlim_rhs] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with q _
  have hq_pos : 0 < N₀ + q := by omega
  have hqw : 0 < cycleWeightNorm θ (N₀ + q) := hN₀ (N₀ + q) (Nat.le_add_right N₀ q)
  have hfac := (factorialMoment_cyclePointMeasure_eq hq_pos hqw hB_disj k hk c hc hB_eq r).symm
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hfac
  exact hfac

end FallingFactorialMoments

section MainTheorem

private lemma map_cycleWeightedProbMeasure_congr {θ : ℕ → ℝ≥0} {x y : ℕ}
    (hxy : x = y) {hx : 0 < cycleWeightNorm θ x}
    {hy : 0 < cycleWeightNorm θ y} :
    ProbabilityMeasure.map (cycleWeightedProbMeasure θ x hx) (cyclePointMeasure x) =
      ProbabilityMeasure.map (cycleWeightedProbMeasure θ y hy) (cyclePointMeasure y) := by
  subst hxy
  rfl

/-- Under `CycleWeightStable θ`, the cycle point processes `cyclePointMeasure n`
converge vaguely in distribution to `cyclePoissonLaw θ` as `n → ∞` over all `n` with positive
normalization `0 < cycleWeightNorm θ n`. -/
theorem tendsto_cyclePointMeasure {θ : ℕ → ℝ≥0} (hθ : CycleWeightStable θ) :
    Tendsto
      (fun n : {k : ℕ // 0 < cycleWeightNorm θ k} ↦
        ProbabilityMeasure.map (cycleWeightedProbMeasure θ n.1 n.2) (cyclePointMeasure n.1))
      (Filter.comap Subtype.val atTop)
      (𝓝 (cyclePoissonLaw θ)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hθ.eventually_pos
  let P_shift (q : ℕ) : ProbabilityMeasure (Equiv.Perm (Fin (N₀ + q))) :=
    cycleWeightedProbMeasure θ (N₀ + q) (hN₀ (N₀ + q) (Nat.le_add_right N₀ q))
  have hlim_shift : Tendsto
      (fun q : ℕ ↦ ProbabilityMeasure.map (P_shift q) (cyclePointMeasure (N₀ + q)))
      atTop (𝓝 (cyclePoissonLaw θ)) := by
    rw [cyclePoissonLaw_def]
    refine tendsto_poissonLocallyFiniteLaw_of_tendsto_joint_factorialMoment
      (Λ := cycleSpaceIntensity θ) (P := fun q ↦ (P_shift q : Measure (Equiv.Perm (Fin (N₀ + q)))))
      (ξ := fun q ↦ cyclePointMeasure (N₀ + q))
      (fun q ↦ measurable_cyclePointMeasure (N₀ + q))
      (Good := IsLevelBox)
      (fun _ hB ↦ measurableSet_of_isLevelBox hB)
      (fun B hB _ q ↦ ae_of_all _ fun σ ↦
        cyclePointMeasure_exists_natCast (N₀ + q) σ (measurableSet_of_isLevelBox hB))
      (fun f _ ε hε ↦ exists_disjoint_isLevelBox_partition θ f hε)
      (fun _ _ _ _ _ ↦ Eventually.of_forall fun _ ↦ Integrable.of_finite)
      (fun m B hB_disj hB_good r ↦
        tendsto_factorialMoment_cyclePointMeasure hθ hN₀ m B hB_disj hB_good r)
  have hsub_tend : Tendsto (fun n : {k : ℕ // 0 < cycleWeightNorm θ k} ↦ n.1 - N₀)
      (Filter.comap Subtype.val atTop) atTop := by
    rw [tendsto_atTop]
    intro b
    rw [Filter.eventually_comap]
    filter_upwards [eventually_ge_atTop (N₀ + b)] with k hk _ _
    omega
  refine (hlim_shift.comp hsub_tend).congr' (Filter.eventually_comap.mpr ?_)
  filter_upwards [eventually_ge_atTop N₀] with k hk ⟨x, hx⟩ hxk
  subst hxk
  exact map_cycleWeightedProbMeasure_congr (Nat.add_sub_of_le hk)

/-- `TendstoInDistribution` formulation of vague convergence $\Psi_n \xrightarrow{vd} \Psi$ along
`Filter.comap Subtype.val atTop`. -/
theorem tendstoInDistribution_cyclePointMeasure {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) :
    TendstoInDistribution
      (fun (n : {k : ℕ // 0 < cycleWeightNorm θ k}) (σ : Equiv.Perm (Fin n.1)) ↦
        cyclePointMeasure n.1 σ)
      (Filter.comap Subtype.val atTop)
      (id : LocallyFiniteMeasure CycleSpace → LocallyFiniteMeasure CycleSpace)
      (fun n ↦ (cycleWeightedProbMeasure θ n.1 n.2 : Measure (Equiv.Perm (Fin n.1))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) where
  forall_aemeasurable n := (measurable_cyclePointMeasure n.1).aemeasurable
  aemeasurable_limit := measurable_id.aemeasurable
  tendsto := by
    have hlim : (⟨((cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace))).map id,
        inferInstance⟩ :
        ProbabilityMeasure (LocallyFiniteMeasure CycleSpace)) = cyclePoissonLaw θ :=
      ProbabilityMeasure.toMeasure_injective Measure.map_id
    rw [hlim]
    exact (tendsto_cyclePointMeasure hθ).congr fun n ↦
      ProbabilityMeasure.toMeasure_injective rfl

/-- Direct $\mathbb{N}$-indexed vague convergence in distribution of `cyclePointMeasure n` when
every normalization $h_n$ is positive. -/
theorem tendsto_cyclePointMeasure_nat {θ : ℕ → ℝ≥0} (hθ : CycleWeightStable θ)
    (hpos : ∀ n, 0 < cycleWeightNorm θ n) :
    Tendsto
      (fun n : ℕ ↦ ProbabilityMeasure.map (cycleWeightedProbMeasure θ n (hpos n))
        (cyclePointMeasure n))
      atTop (𝓝 (cyclePoissonLaw θ)) :=
  (tendsto_cyclePointMeasure hθ).comp
    ((tendsto_comap_iff (f := fun n : ℕ ↦
      (⟨n, hpos n⟩ : {k : ℕ // 0 < cycleWeightNorm θ k}))).mpr tendsto_id)

/-- Direct $\mathbb{N}$-indexed `TendstoInDistribution` form of vague convergence
$\Psi_n \xrightarrow{vd} \Psi$ when every $h_n > 0$. -/
theorem tendstoInDistribution_cyclePointMeasure_nat {θ : ℕ → ℝ≥0}
    (hθ : CycleWeightStable θ) (hpos : ∀ n, 0 < cycleWeightNorm θ n) :
    TendstoInDistribution
      (fun n : ℕ ↦ cyclePointMeasure n)
      atTop
      (id : LocallyFiniteMeasure CycleSpace → LocallyFiniteMeasure CycleSpace)
      (fun n ↦ (cycleWeightedProbMeasure θ n (hpos n) : Measure (Equiv.Perm (Fin n))))
      (cyclePoissonLaw θ : Measure (LocallyFiniteMeasure CycleSpace)) :=
  (tendstoInDistribution_cyclePointMeasure hθ).comp_tendsto
    ((tendsto_comap_iff (f := fun n : ℕ ↦
      (⟨n, hpos n⟩ : {k : ℕ // 0 < cycleWeightNorm θ k}))).mpr tendsto_id)

end MainTheorem

section ConcreteModels

/-- Vague convergence in distribution of `cyclePointMeasure n` for uniform random permutations
`Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem tendsto_cyclePointMeasure_uniform :
    Tendsto
      (fun n : ℕ ↦ ProbabilityMeasure.map
        (⟨Equiv.Perm.uniformMeasure (Fin n), inferInstance⟩ :
          ProbabilityMeasure (Equiv.Perm (Fin n)))
        (cyclePointMeasure n))
      atTop (𝓝 (cyclePoissonLaw (fun _ ↦ 1))) := by
  have h := tendsto_cyclePointMeasure_nat cycleWeightStable_const_one
    (fun n ↦ by simp)
  refine h.congr fun n ↦ ?_
  have heq : cycleWeightedProbMeasure (fun _ ↦ 1) n (by simp) =
      (⟨Equiv.Perm.uniformMeasure (Fin n), inferInstance⟩ :
        ProbabilityMeasure (Equiv.Perm (Fin n))) :=
    ProbabilityMeasure.toMeasure_injective (cycleWeightedMeasure_const_one n)
  rw [heq]

/-- `TendstoInDistribution` specialization to uniform random permutations
`Equiv.Perm.uniformMeasure (Fin n)`. -/
theorem tendstoInDistribution_cyclePointMeasure_uniform :
    TendstoInDistribution
      (fun n : ℕ ↦ cyclePointMeasure n)
      atTop
      (id : LocallyFiniteMeasure CycleSpace → LocallyFiniteMeasure CycleSpace)
      (fun n ↦ Equiv.Perm.uniformMeasure (Fin n))
      (cyclePoissonLaw (fun _ ↦ 1) : Measure (LocallyFiniteMeasure CycleSpace)) where
  forall_aemeasurable n := (measurable_cyclePointMeasure n).aemeasurable
  aemeasurable_limit := measurable_id.aemeasurable
  tendsto := by
    have hlim : (⟨((cyclePoissonLaw (fun _ ↦ 1) :
          Measure (LocallyFiniteMeasure CycleSpace))).map id,
        inferInstance⟩ :
        ProbabilityMeasure (LocallyFiniteMeasure CycleSpace)) =
        cyclePoissonLaw (fun _ ↦ 1) :=
      ProbabilityMeasure.toMeasure_injective Measure.map_id
    rw [hlim]
    exact tendsto_cyclePointMeasure_uniform.congr fun n ↦
      ProbabilityMeasure.toMeasure_injective rfl

/-- Vague convergence in distribution of `cyclePointMeasure n` for Ewens random permutations with
parameter `0 < c`. -/
theorem tendsto_cyclePointMeasure_ewens {c : ℝ≥0} (hc : 0 < c) :
    Tendsto
      (fun n : ℕ ↦ ProbabilityMeasure.map
        (cycleWeightedProbMeasure (fun _ ↦ c) n
          ((cycleWeightStable_ewens hc).1 n))
        (cyclePointMeasure n))
      atTop (𝓝 (cyclePoissonLaw (fun _ ↦ c))) :=
  tendsto_cyclePointMeasure_nat (cycleWeightStable_ewens hc).2
    (cycleWeightStable_ewens hc).1

/-- `TendstoInDistribution` specialization to Ewens random permutations with parameter `0 < c`. -/
theorem tendstoInDistribution_cyclePointMeasure_ewens {c : ℝ≥0} (hc : 0 < c) :
    TendstoInDistribution
      (fun n : ℕ ↦ cyclePointMeasure n)
      atTop
      (id : LocallyFiniteMeasure CycleSpace → LocallyFiniteMeasure CycleSpace)
      (fun n ↦ (cycleWeightedProbMeasure (fun _ ↦ c) n
        ((cycleWeightStable_ewens hc).1 n) : Measure (Equiv.Perm (Fin n))))
      (cyclePoissonLaw (fun _ ↦ c) : Measure (LocallyFiniteMeasure CycleSpace)) :=
  tendstoInDistribution_cyclePointMeasure_nat (cycleWeightStable_ewens hc).2
    (cycleWeightStable_ewens hc).1

/-- Vague convergence in distribution of `cyclePointMeasure n` for fixed-point tilted random
permutations ($\theta_1 = 2$, $\theta_k = 1$ for $k \ge 2$). -/
theorem tendsto_cyclePointMeasure_tilted_fixedPoints :
    Tendsto
      (fun n : ℕ ↦ ProbabilityMeasure.map
        (cycleWeightedProbMeasure (fun k ↦ if k = 1 then 2 else 1) n
          (cycleWeightStable_tilted_fixedPoints.1 n))
        (cyclePointMeasure n))
      atTop (𝓝 (cyclePoissonLaw (fun k ↦ if k = 1 then 2 else 1))) :=
  tendsto_cyclePointMeasure_nat cycleWeightStable_tilted_fixedPoints.2
    cycleWeightStable_tilted_fixedPoints.1

/-- `TendstoInDistribution` specialization to fixed-point tilted random permutations
($\theta_1 = 2$, $\theta_k = 1$ for $k \ge 2$). -/
theorem tendstoInDistribution_cyclePointMeasure_tilted_fixedPoints :
    TendstoInDistribution
      (fun n : ℕ ↦ cyclePointMeasure n)
      atTop
      (id : LocallyFiniteMeasure CycleSpace → LocallyFiniteMeasure CycleSpace)
      (fun n ↦ (cycleWeightedProbMeasure (fun k ↦ if k = 1 then 2 else 1) n
        (cycleWeightStable_tilted_fixedPoints.1 n) :
          Measure (Equiv.Perm (Fin n))))
      (cyclePoissonLaw (fun k ↦ if k = 1 then 2 else 1) :
        Measure (LocallyFiniteMeasure CycleSpace)) :=
  tendstoInDistribution_cyclePointMeasure_nat cycleWeightStable_tilted_fixedPoints.2
    cycleWeightStable_tilted_fixedPoints.1

end ConcreteModels

end Papers.arxiv_2309_10721
