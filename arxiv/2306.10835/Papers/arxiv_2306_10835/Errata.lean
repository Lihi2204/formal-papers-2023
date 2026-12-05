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

public import Papers.arxiv_2306_10835.Greedy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Data.Finset.SymmDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Formalization Counterexamples for arXiv:2306.10835v3

This module provides compiling Lean 4 counterexamples on canonical finite ground types and
probability spaces, satisfying all standing and local hypotheses of *Online Dynamic Submodular
Optimization* (`arXiv:2306.10835v3` by Antoine Lesage-Landry and Julien Pallage), documenting
the formalization adjustments in `Preliminaries`, `Greedy`, `ProjectedGradient`, and
`DemandResponse`:

1. **Section 2.2 (Unguarded diminishing marginal returns)**: the diminishing-returns inequality
   $f(A \cup \{i\}) - f(A) \geq f(B \cup \{i\}) - f(B)$ is stated for all
   $A \subseteq B \subseteq V$ and $i \in V$ without requiring $i \notin B$
   (`exists_counterexample_unguarded_diminishing_returns`).
2. **Theorem 3.4 (`OSGA` dynamic $\alpha$-regret bound, Eqs. (3)–(5))**:
   * omission of the round-`1` initial-decision regret term
     $\tilde{f}_1(S_1) - \frac{\alpha}{\beta}\tilde{f}_1(\tilde{S}_1^\star)$
     (`exists_counterexample_thm1_round1`);
   * invalid bound $\mathrm{card}(\tilde{S}_t^\star \ominus \tilde{S}_{t-1}^\star) \leq
     \sqrt{\mathrm{card}(\tilde{S}_t^\star \ominus \tilde{S}_{t-1}^\star)}$ omitting a
     $\sqrt{n}$ factor (`exists_counterexample_thm1_sqrt`);
   * omission of a nonnegativity hypothesis on $\tilde{f}_t$ when $\alpha > \beta$
     (`exists_counterexample_thm1_nonneg`).
3. **Corollary 3.5 (Unconstrained `OSGA` dynamic regret bound, Eq. (6))**: inherits the omitted
   round-`1` regret term and missing $\sqrt{n}$ factor from Theorem 3.4
   (`exists_counterexample_cor1_unconstrained`).
4. **Corollary 3.7 (`OSGGA` dynamic $\alpha$-regret bound, Eqs. (7)–(8))**:
   * reversed lower-bound inequality $\nu \geq \min_{t, S \in \mathcal{S}} f_t(S) > 0$ instead of
     $0 < \nu \leq \min_{t, S \in \mathcal{S}} f_t(S)$ (`exists_counterexample_cor2_reversed_nu`);
   * omission of the hypothesis $\alpha \geq \gamma$ (`exists_counterexample_cor2_gamma_gt_alpha`);
   * spurious Lipschitz factor $L$ in $\frac{4\alpha^2 \tilde{L}^g L}{(1+\alpha)\nu}$ and
     $\frac{\gamma^2 \tilde{L}^g L}{\nu}$ when $0 < L \ll 1$
     (`exists_counterexample_cor2_spurious_L`).
5. **Theorem 4.1 (`OSPGD` dynamic $\alpha$-regret bound, Eqs. (9)–(13) and Assumption 3.2)**:
   * linear $4M\delta\sqrt{T}$ term instead of quadratic $O(M^2 \delta \sqrt{T})$
     (`exists_counterexample_thm2_quadratic_M`);
   * typo $\sqrt{n}\delta V_T$ instead of $\frac{\sqrt{n}}{\delta} V_T$ for $0 < \delta < 1$
     (`exists_counterexample_thm2_inv_delta`);
   * Assumption 3.2 bounds $|f_t(S)| \leq M$ only on $S \in \mathcal{S}$ rather than on all
     $S \subseteq V$, which fails to bound subgradients of the Lovász extension
     (`exists_counterexample_thm2_domain_M`).
6. **Corollary 4.2 (High-probability `OSPGD` dynamic regret bound, Eqs. (14)–(16))**: replaces
   Hoeffding's $M\sqrt{2T \log(1/\epsilon)}$ deviation term (Eq. (16)) with
   $2M\delta\sqrt{T}\log(1/\epsilon)$ (`exists_counterexample_cor3_high_prob`).
7. **Section 5.1 (Eq. (17)) and historical `v1` note for Section 5.2**:
   * Section 5.1's demand-response objective $f_t^{\mathrm{DR}}$ (Eq. (17)) is supermodular in its
     quadratic load bracket term and fails submodularity even on feasible subsets
     (`exists_counterexample_demand_response_not_submodular`, see also
     `not_isSubmodular_demandResponseObj_on_feasible` in `DemandResponse`);
   * `exists_counterexample_wm_objective_constant` is retained as a historical note on the earlier
     `arXiv:2306.10835v1` preprint (whose $\mathcal{L}(S_t) \cup V$ sum was already corrected in
     `arXiv:2306.10835v3`, Eq. (19), to
     $\sum_{ij \in \overline{\mathcal{L}}} I_{ij,t} + \sum_{ij \in \mathcal{L}(S_t)} (-I_{ij,t})$).

## Main declarations

* `exists_counterexample_unguarded_diminishing_returns`
* `exists_counterexample_thm1_round1`, `exists_counterexample_thm1_sqrt`,
  `exists_counterexample_thm1_nonneg`
* `exists_counterexample_cor1_unconstrained`
* `exists_counterexample_cor2_reversed_nu`, `exists_counterexample_cor2_gamma_gt_alpha`,
  `exists_counterexample_cor2_spurious_L`
* `exists_counterexample_thm2_quadratic_M`, `exists_counterexample_thm2_inv_delta`,
  `exists_counterexample_thm2_domain_M`
* `exists_counterexample_cor3_high_prob`
* `exists_counterexample_demand_response_not_submodular`,
  `exists_counterexample_wm_objective_constant`

## Source correspondence

Counterexamples corresponding to `Submodular_v3_extended_arxiv.tex` (`arXiv:2306.10835v3`):
Section 2.2, Theorem 3.4, Corollary 3.5, Corollary 3.7, Theorem 4.1 (and Assumption 3.2),
Corollary 4.2, and Section 5.1 (Eq. (17)), plus one historical `v1` note for Section 5.2.

## Formalization notes

Thirteen counterexamples in this module target statements in `arXiv:2306.10835v3`;
`exists_counterexample_wm_objective_constant` records an earlier `arXiv:2306.10835v1` typo
already fixed in `arXiv:2306.10835v3` (Eq. (19)).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2306_10835

open Optimization

/-! ### Private combinatorial and analytic helper lemmas -/

section Helpers

private lemma fin2_cases (t : Fin 2) : t = 0 ∨ t = 1 := by
  fin_cases t <;> simp

private lemma symmDiff_empty_right {V : Type*} [DecidableEq V] (A : Finset V) :
    symmDiff A ∅ = A := by
  ext x
  simp [Finset.mem_symmDiff]

private lemma isSubmodular_const_add_finsetSum {V : Type*} [DecidableEq V]
    (c : ℝ) (w : V → ℝ) :
    TauCeti.IsSubmodular (fun S : Finset V ↦ c + ∑ e ∈ S, w e) := by
  have hsum : TauCeti.IsSubmodular (fun S : Finset V ↦ ∑ e ∈ S, w e) :=
    TauCeti.isSubmodular_finsetSum w
  rw [TauCeti.isSubmodular_def] at hsum ⊢
  intro A B
  linarith [hsum A B]

private lemma symmDiff_subset_symmDiff_union_symmDiff {V : Type*} [DecidableEq V]
    (A B C : Finset V) :
    symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C := by
  intro x hx
  simp only [Finset.mem_union, Finset.mem_symmDiff] at hx ⊢
  by_cases hxB : x ∈ B <;> rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hxB]

private lemma abs_symmDiffCard_sub_le {V : Type*} [DecidableEq V] (A B C : Finset V) :
    |(symmDiffCard A C : ℝ) - (symmDiffCard B C : ℝ)| ≤ (symmDiffCard A B : ℝ) := by
  have h1 : symmDiffCard A C ≤ symmDiffCard A B + symmDiffCard B C := by
    rw [symmDiffCard_def, symmDiffCard_def, symmDiffCard_def]
    exact (Finset.card_le_card (symmDiff_subset_symmDiff_union_symmDiff A B C)).trans
      (Finset.card_union_le _ _)
  have h2 : symmDiffCard B C ≤ symmDiffCard A B + symmDiffCard A C := by
    rw [symmDiffCard_comm A B, symmDiffCard_def, symmDiffCard_def, symmDiffCard_def]
    exact (Finset.card_le_card (symmDiff_subset_symmDiff_union_symmDiff B A C)).trans
      (Finset.card_union_le _ _)
  have h1R : (symmDiffCard A C : ℝ) ≤ (symmDiffCard A B : ℝ) + (symmDiffCard B C : ℝ) := by
    exact_mod_cast h1
  have h2R : (symmDiffCard B C : ℝ) ≤ (symmDiffCard A B : ℝ) + (symmDiffCard A C : ℝ) := by
    exact_mod_cast h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma abs_card_sub_card_le_symmDiffCard {V : Type*} [DecidableEq V] (A B : Finset V) :
    |(A.card : ℝ) - (B.card : ℝ)| ≤ (symmDiffCard A B : ℝ) := by
  have h := abs_symmDiffCard_sub_le A B ∅
  simpa only [symmDiffCard_def, symmDiff_empty_right] using h

private lemma symmDiffCard_univ_right {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (symmDiffCard S Finset.univ : ℝ) = (Fintype.card V : ℝ) + ∑ _e ∈ S, (-1 : ℝ) := by
  have huniv : symmDiff S (Finset.univ : Finset V) = Finset.univ \ S := by
    ext x
    simp [Finset.mem_symmDiff]
  have hadd : ((Finset.univ \ S).card : ℝ) + (S.card : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast
      (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)).trans Finset.card_univ
  rw [symmDiffCard_def, huniv]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  linarith

private lemma sum_inter_add_sum_sdiff_er {V : Type*} [DecidableEq V] (A B : Finset V) (w : V → ℝ) :
    (∑ e ∈ A ∩ B, w e) + ∑ e ∈ A \ B, w e = ∑ e ∈ A, w e := by
  have hdisj : Disjoint (A ∩ B) (A \ B) :=
    Finset.disjoint_left.mpr fun e h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hun : A ∩ B ∪ A \ B = A := by ext e; simp
  rw [← Finset.sum_union hdisj, hun]

private lemma isSymmDiffLipschitz_finsetSum_er {V : Type*} [DecidableEq V]
    (w : V → ℝ) (M : ℝ) (hw : ∀ e : V, |w e| ≤ M) :
    ∀ S₁ S₂ : Finset V, |(∑ e ∈ S₁, w e) - ∑ e ∈ S₂, w e| ≤ M * (symmDiffCard S₁ S₂ : ℝ) := by
  intro S₁ S₂
  have h1 : (∑ e ∈ S₁ ∩ S₂, w e) + ∑ e ∈ S₁ \ S₂, w e = ∑ e ∈ S₁, w e :=
    sum_inter_add_sum_sdiff_er S₁ S₂ w
  have h2 : (∑ e ∈ S₁ ∩ S₂, w e) + ∑ e ∈ S₂ \ S₁, w e = ∑ e ∈ S₂, w e := by
    rw [Finset.inter_comm]
    exact sum_inter_add_sum_sdiff_er S₂ S₁ w
  have hdiff :
      (∑ e ∈ S₁, w e) - ∑ e ∈ S₂, w e = (∑ e ∈ S₁ \ S₂, w e) - ∑ e ∈ S₂ \ S₁, w e := by
    rw [← h1, ← h2]
    ring
  have hdisj : Disjoint (S₁ \ S₂) (S₂ \ S₁) :=
    Finset.disjoint_left.mpr fun e hA hB ↦
      (Finset.mem_sdiff.mp hB).2 (Finset.mem_sdiff.mp hA).1
  calc
    |(∑ e ∈ S₁, w e) - ∑ e ∈ S₂, w e|
        = |(∑ e ∈ S₁ \ S₂, w e) - ∑ e ∈ S₂ \ S₁, w e| := by rw [hdiff]
    _ ≤ |∑ e ∈ S₁ \ S₂, w e| + |∑ e ∈ S₂ \ S₁, w e| := abs_sub _ _
    _ ≤ (∑ e ∈ S₁ \ S₂, |w e|) + (∑ e ∈ S₂ \ S₁, |w e|) :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ e ∈ symmDiff S₁ S₂, |w e| := by
        rw [Finset.symmDiff_def, Finset.sum_union hdisj]
    _ ≤ ∑ _e ∈ symmDiff S₁ S₂, M := Finset.sum_le_sum fun e _ ↦ hw e
    _ = M * (symmDiffCard S₁ S₂ : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, symmDiffCard_def, mul_comm]

private lemma twoRoundSymmDiff_witness_props :
    let C : Fin 2 → Finset (Fin 2) := fun t ↦ if t = 0 then ∅ else Finset.univ
    let f : Fin 2 → Finset (Fin 2) → ℝ := fun t A ↦ (symmDiffCard A (C t) : ℝ)
    let S : Fin 2 → Finset (Fin 2) := fun _ ↦ ∅
    let Sstar : Fin 2 → Finset (Fin 2) := C
    (∀ t, TauCeti.IsSubmodular (f t)) ∧
    (∀ t A, |f t A| ≤ 2) ∧
    (∀ t A₁ A₂, |f t A₁ - f t A₂| ≤ 1 * (symmDiffCard A₁ A₂ : ℝ)) ∧
    (∀ t, IsMinOn (f t) Set.univ (Sstar t)) ∧
    (∀ t : Fin 1, IsMinOn (f t.castSucc) Set.univ (S t.succ)) ∧
    S 0 = Sstar 0 ∧
    ¬ (dynamicRegret 2 f S Sstar ≤ (f 0 (S 0) - f 0 (Sstar 0)) + 1 * pathVariation 2 Sstar) := by
  intro C f S Sstar
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro t
    rcases fin2_cases t with rfl | rfl
    · have hfn : f 0 = fun A : Finset (Fin 2) ↦ 0 + ∑ _e ∈ A, (1 : ℝ) := by
        ext A
        simp [f, C, symmDiffCard_def, symmDiff_empty_right]
      rw [hfn]
      exact isSubmodular_const_add_finsetSum 0 _
    · have hfn : f 1 = fun A : Finset (Fin 2) ↦ (2 : ℝ) + ∑ _e ∈ A, (-1 : ℝ) := by
        ext A
        simpa [f, C] using symmDiffCard_univ_right A
      rw [hfn]
      exact isSubmodular_const_add_finsetSum 2 _
  · intro t A
    have hle : (symmDiffCard A (C t) : ℝ) ≤ 2 := by
      exact_mod_cast (symmDiffCard_le_card A (C t))
    dsimp only [f]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact hle
  · intro t A₁ A₂
    simpa [f, one_mul] using abs_symmDiffCard_sub_le A₁ A₂ (C t)
  · intro t A _
    simp [f, Sstar, symmDiffCard_self]
  · intro t A _
    fin_cases t
    simp [f, S, C]
  · rw [dynamicRegret_def, dynamicAlphaRegret_def, pathVariation_def, Fin.sum_univ_two,
      Fin.sum_univ_one]
    simp only [Fin.val_zero, one_mul, f, S, Sstar, C, symmDiffCard_self, CharP.cast_eq_zero,
      sub_zero, zero_add]
    have h01 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    have h00 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    rw [h01, h00, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_left (rfl : (0 : Fin 2) = 0)]
    simp only [symmDiffCard_def, symmDiff_empty_right, Finset.card_univ, Fintype.card_fin,
      Nat.cast_ofNat, not_le]
    have hempty : (symmDiff (∅ : Finset (Fin 2)) Finset.univ).card = 2 := by decide
    rw [hempty]
    norm_num

end Helpers

/-! ### Counterexample to unguarded diminishing marginal returns -/

section DiminishingReturnsCounterexample

/-- There exist a submodular set function `f : Finset (Fin 2) → ℝ` with `f ∅ = 0` (satisfying
`IsDiminishingReturns f` when `i ∉ B`), subsets `A ⊆ B`, and an element `i : Fin 2` violating
the unguarded diminishing-returns inequality `f (insert i B) - f B ≤ f (insert i A) - f A`. -/
theorem exists_counterexample_unguarded_diminishing_returns :
    ∃ (f : Finset (Fin 2) → ℝ) (A B : Finset (Fin 2)) (i : Fin 2),
      f ∅ = 0 ∧ TauCeti.IsSubmodular f ∧ IsDiminishingReturns f ∧ A ⊆ B ∧
        ¬ (f (insert i B) - f B ≤ f (insert i A) - f A) := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ 0 + ∑ _e ∈ S, (-1 : ℝ)
  have hf0 : f ∅ = 0 := by simp [f]
  have hf : TauCeti.IsSubmodular f := isSubmodular_const_add_finsetSum 0 (fun _ ↦ -1)
  have hdr : IsDiminishingReturns f := (isDiminishingReturns_iff_isSubmodular f).mpr hf
  refine ⟨f, ∅, {0}, 0, hf0, hf, hdr, Finset.empty_subset _, ?_⟩
  simp [f]

end DiminishingReturnsCounterexample

/-! ### Counterexamples to the greedy `α`-regret bound -/

section GreedyRegretCounterexamples

/-- There exists a single-round online submodular optimization instance satisfying all
approximation, boundedness, Lipschitz, optimality, and `α ≥ β` hypotheses whose dynamic
`α`-regret strictly exceeds `(α * L / β) * pathVariation 1 StildeStar` due to the unaccounted
round-`1` decision `S 0`. -/
theorem exists_counterexample_thm1_round1 :
    ∃ (Sset : Set (Finset (Fin 2))) (f ftilde : Fin 1 → Finset (Fin 2) → ℝ)
      (S Sstar StildeStar : Fin 1 → Finset (Fin 2)) (α β M L : ℝ),
      Sset.Nonempty ∧
      1 ≤ β ∧ β ≤ α ∧ 0 < M ∧ 0 < L ∧
      (∀ t, TauCeti.IsSubmodular (f t) ∧ TauCeti.IsSubmodular (ftilde t)) ∧
      (∀ t A, 0 ≤ f t A) ∧
      (∀ t A, f t A ≤ ftilde t A ∧ ftilde t A ≤ β * f t A) ∧
      (∀ t, ∀ A ∈ Sset, |ftilde t A| ≤ M) ∧
      (∀ t A₁ A₂, |ftilde t A₁ - ftilde t A₂| ≤ L * (symmDiffCard A₁ A₂ : ℝ)) ∧
      (∀ t, S t ∈ Sset ∧ Sstar t ∈ Sset ∧ StildeStar t ∈ Sset) ∧
      (∀ t, IsMinOn (f t) Sset (Sstar t) ∧ IsMinOn (ftilde t) Sset (StildeStar t)) ∧
      ¬ (dynamicAlphaRegret 1 α f S Sstar ≤ (α * L / β) * pathVariation 1 StildeStar) := by
  let f : Fin 1 → Finset (Fin 2) → ℝ := fun _ A ↦ 0 + ∑ _e ∈ A, (1 : ℝ)
  let S : Fin 1 → Finset (Fin 2) := fun _ ↦ Finset.univ
  let Sstar : Fin 1 → Finset (Fin 2) := fun _ ↦ ∅
  refine ⟨Set.univ, f, f, S, Sstar, Sstar, 1, 1, 2, 1,
    ⟨∅, Set.mem_univ _⟩, le_rfl, le_rfl, by norm_num, by norm_num,
    fun _ ↦ ⟨isSubmodular_const_add_finsetSum 0 _, isSubmodular_const_add_finsetSum 0 _⟩,
    fun _ A ↦ by simp [f],
    fun _ A ↦ ⟨le_rfl, by rw [one_mul]⟩, ?_, ?_,
    fun _ ↦ ⟨Set.mem_univ _, Set.mem_univ _, Set.mem_univ _⟩, ?_, ?_⟩
  · intro _ A _
    have hcard : (A.card : ℝ) ≤ 2 := by exact_mod_cast (Finset.card_le_univ A)
    simp only [f, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact hcard
  · intro _ A₁ A₂
    simpa [f, one_mul] using abs_card_sub_card_le_symmDiffCard A₁ A₂
  · intro _
    refine ⟨fun A _ ↦ ?_, fun A _ ↦ ?_⟩ <;> simp [f, Sstar]
  · rw [dynamicAlphaRegret_def, pathVariation_one]
    simp [f, S, Sstar]

/-- There exists a two-round online submodular optimization instance with zero round-`1` regret
(`S 0 = Sstar 0`), nonnegative objectives (`0 ≤ f t A`), and exact greedy update
`S 1 = StildeStar 0` whose dynamic `α`-regret strictly exceeds
`(f 0 (S 0) - α * f 0 (Sstar 0)) + (α * L / β) * pathVariation 2 StildeStar` (`2 > √2`). -/
theorem exists_counterexample_thm1_sqrt :
    ∃ (Sset : Set (Finset (Fin 2))) (f ftilde : Fin 2 → Finset (Fin 2) → ℝ)
      (S Sstar StildeStar : Fin 2 → Finset (Fin 2)) (α β M L : ℝ),
      Sset.Nonempty ∧
      1 ≤ β ∧ β ≤ α ∧ 0 < M ∧ 0 < L ∧
      (∀ t, TauCeti.IsSubmodular (f t) ∧ TauCeti.IsSubmodular (ftilde t)) ∧
      (∀ t A, 0 ≤ f t A) ∧
      (∀ t A, f t A ≤ ftilde t A ∧ ftilde t A ≤ β * f t A) ∧
      (∀ t, ∀ A ∈ Sset, |ftilde t A| ≤ M) ∧
      (∀ t A₁ A₂, |ftilde t A₁ - ftilde t A₂| ≤ L * (symmDiffCard A₁ A₂ : ℝ)) ∧
      (∀ t, S t ∈ Sset ∧ Sstar t ∈ Sset ∧ StildeStar t ∈ Sset) ∧
      (∀ t, IsMinOn (f t) Sset (Sstar t) ∧ IsMinOn (ftilde t) Sset (StildeStar t)) ∧
      (∀ t : Fin 1,
        IsMinOn (ftilde t.castSucc) Sset (S t.succ) ∧ S t.succ = StildeStar t.castSucc) ∧
      S 0 = Sstar 0 ∧
      ¬ (dynamicAlphaRegret 2 α f S Sstar ≤
        (f 0 (S 0) - α * f 0 (Sstar 0)) + (α * L / β) * pathVariation 2 StildeStar) := by
  obtain ⟨hsub, hM, hLip, hmin, hupd, hs0, hnot⟩ := twoRoundSymmDiff_witness_props
  let C : Fin 2 → Finset (Fin 2) := fun t ↦ if t = 0 then ∅ else Finset.univ
  let f : Fin 2 → Finset (Fin 2) → ℝ := fun t A ↦ (symmDiffCard A (C t) : ℝ)
  let S : Fin 2 → Finset (Fin 2) := fun _ ↦ ∅
  refine ⟨Set.univ, f, f, S, C, C, 1, 1, 2, 1,
    ⟨∅, Set.mem_univ _⟩, le_rfl, le_rfl, by norm_num, by norm_num,
    fun t ↦ ⟨hsub t, hsub t⟩, fun t A ↦ Nat.cast_nonneg _,
    fun _ _ ↦ ⟨le_rfl, by rw [one_mul]⟩,
    fun t A _ ↦ hM t A, hLip,
    fun _ ↦ ⟨Set.mem_univ _, Set.mem_univ _, Set.mem_univ _⟩,
    fun t ↦ ⟨hmin t, hmin t⟩, fun t ↦ ⟨hupd t, by fin_cases t; rfl⟩, hs0, ?_⟩
  rw [dynamicAlphaRegret_one, one_mul, show (1 : ℝ) * 1 / 1 = 1 by norm_num]
  exact hnot

/-- There exists a two-round online submodular optimization instance with `α > β`,
`S 0 = Sstar 0`, exact greedy update `S 1 = StildeStar 0`, and stationary negative-valued objectives
(`pathVariation 2 StildeStar = 0`) whose dynamic `α`-regret (`24`) strictly exceeds
`(f 0 (S 0) - α * f 0 (Sstar 0)) + (α * L * √n / β) * pathVariation 2 StildeStar` (`4`) due to
the unstated nonnegativity requirement when `α > β`. -/
theorem exists_counterexample_thm1_nonneg :
    ∃ (Sset : Set (Finset (Fin 2))) (f ftilde : Fin 2 → Finset (Fin 2) → ℝ)
      (S Sstar StildeStar : Fin 2 → Finset (Fin 2)) (α β M L : ℝ),
      Sset.Nonempty ∧
      1 ≤ β ∧ β < α ∧ 0 < M ∧ 0 < L ∧
      (∀ t, TauCeti.IsSubmodular (f t) ∧ TauCeti.IsSubmodular (ftilde t)) ∧
      (∀ t A, f t A ≤ ftilde t A ∧ ftilde t A ≤ β * f t A) ∧
      (∀ t, ∀ A ∈ Sset, |ftilde t A| ≤ M) ∧
      (∀ t A₁ A₂, |ftilde t A₁ - ftilde t A₂| ≤ L * (symmDiffCard A₁ A₂ : ℝ)) ∧
      (∀ t, S t ∈ Sset ∧ Sstar t ∈ Sset ∧ StildeStar t ∈ Sset) ∧
      (∀ t, IsMinOn (f t) Sset (Sstar t) ∧ IsMinOn (ftilde t) Sset (StildeStar t)) ∧
      (∀ t : Fin 1,
        IsMinOn (ftilde t.castSucc) Sset (S t.succ) ∧ S t.succ = StildeStar t.castSucc) ∧
      S 0 = Sstar 0 ∧
      ¬ (dynamicAlphaRegret 2 α f S Sstar ≤
        (f 0 (S 0) - α * f 0 (Sstar 0)) +
          (α * L * Real.sqrt (Fintype.card (Fin 2) : ℝ) / β) * pathVariation 2 StildeStar) := by
  let f : Fin 2 → Finset (Fin 2) → ℝ := fun t A ↦
    if t = 0 then (-2 : ℝ) + ∑ _e ∈ A, (0 : ℝ) else (-10 : ℝ) + ∑ _e ∈ A, (1 : ℝ)
  let S : Fin 2 → Finset (Fin 2) := fun _ ↦ ∅
  refine ⟨Set.univ, f, f, S, S, S, 3, 1, 10, 1,
    ⟨∅, Set.mem_univ _⟩, le_rfl, by norm_num, by norm_num, by norm_num,
    ?_, fun _ _ ↦ ⟨le_rfl, by rw [one_mul]⟩, ?_, ?_,
    fun _ ↦ ⟨Set.mem_univ _, Set.mem_univ _, Set.mem_univ _⟩, ?_, ?_, rfl, ?_⟩
  · intro t
    rcases fin2_cases t with rfl | rfl
    · have h0 : TauCeti.IsSubmodular (f 0) :=
        isSubmodular_const_add_finsetSum (-2 : ℝ) (fun _ : Fin 2 ↦ (0 : ℝ))
      exact ⟨h0, h0⟩
    · have h1 : TauCeti.IsSubmodular (f 1) :=
        isSubmodular_const_add_finsetSum (-10 : ℝ) (fun _ : Fin 2 ↦ (1 : ℝ))
      exact ⟨h1, h1⟩
  · intro t A _
    have hcard0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg A.card
    have hcard2 : (A.card : ℝ) ≤ 2 := by exact_mod_cast (Finset.card_le_univ A)
    rcases fin2_cases t with rfl | rfl
    · simp [f]
      norm_num
    · simp only [f]
      rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, abs_le]
      constructor <;> linarith
  · intro t A₁ A₂
    rcases fin2_cases t with rfl | rfl
    · simp [f]
    · have h := abs_card_sub_card_le_symmDiffCard A₁ A₂
      have heq : f 1 A₁ - f 1 A₂ = (A₁.card : ℝ) - (A₂.card : ℝ) := by simp [f]
      rw [heq, one_mul]
      exact h
  · intro t
    have hmin : IsMinOn (f t) Set.univ (S t) := fun A _ ↦ by
      rcases fin2_cases t with rfl | rfl <;> simp [f, S]
    exact ⟨hmin, hmin⟩
  · intro t
    fin_cases t
    refine ⟨fun A _ ↦ ?_, rfl⟩
    simp [f, S]
  · rw [dynamicAlphaRegret_def, pathVariation_def, Fin.sum_univ_two]
    simp [f, S]
    norm_num

/-- There exists a two-round unconstrained (`Sset = Set.univ`) online submodular optimization
instance with `α = β = 1`, zero round-`1` regret (`S 0 = Sstar 0`), and exact greedy update
`S 1 = Sstar 0` whose dynamic regret strictly exceeds
`(f 0 (S 0) - f 0 (Sstar 0)) + L * pathVariation 2 Sstar` (`2 > √2`). -/
theorem exists_counterexample_cor1_unconstrained :
    ∃ (f : Fin 2 → Finset (Fin 2) → ℝ) (S Sstar : Fin 2 → Finset (Fin 2)) (M L : ℝ),
      0 < M ∧ 0 < L ∧
      (∀ t, TauCeti.IsSubmodular (f t)) ∧
      (∀ t A, |f t A| ≤ M) ∧
      (∀ t A₁ A₂, |f t A₁ - f t A₂| ≤ L * (symmDiffCard A₁ A₂ : ℝ)) ∧
      (∀ t, IsMinOn (f t) Set.univ (Sstar t)) ∧
      (∀ t : Fin 1, IsMinOn (f t.castSucc) Set.univ (S t.succ) ∧ S t.succ = Sstar t.castSucc) ∧
      S 0 = Sstar 0 ∧
      ¬ (dynamicRegret 2 f S Sstar ≤
        (f 0 (S 0) - f 0 (Sstar 0)) + L * pathVariation 2 Sstar) := by
  obtain ⟨hsub, hM, hLip, hmin, hupd, hs0, hnot⟩ := twoRoundSymmDiff_witness_props
  let C : Fin 2 → Finset (Fin 2) := fun t ↦ if t = 0 then ∅ else Finset.univ
  let f : Fin 2 → Finset (Fin 2) → ℝ := fun t A ↦ (symmDiffCard A (C t) : ℝ)
  let S : Fin 2 → Finset (Fin 2) := fun _ ↦ ∅
  exact ⟨f, S, C, 2, 1, by norm_num, by norm_num, hsub, hM, hLip, hmin,
    fun t ↦ ⟨hupd t, by fin_cases t; rfl⟩, hs0, hnot⟩

end GreedyRegretCounterexamples

/-! ### Counterexamples to the generic-approximation greedy `α`-regret bound -/

section GenericGreedyCounterexamples

private def cor2GammaF1Int (A : Finset (Fin 2)) : ℤ :=
  if A = ∅ then 0 else if A = ({1} : Finset (Fin 2)) then 1 else 4

private lemma sq_sqrt_sum_nonneg {V : Type*} (c : V → ℝ) (hc : ∀ i, 0 ≤ c i) (A : Finset V) :
    (genericApprox c A) ^ 2 = ∑ i ∈ A, c i :=
  genericApprox_sq c A fun i _ ↦ hc i

private lemma pathVariation_fin2_zero_one :
    pathVariation 2 (fun t : Fin 2 ↦ if t = 0 then ({0} : Finset (Fin 2)) else {1}) =
      Real.sqrt 2 := by
  rw [pathVariation_succ, Fin.sum_univ_one]
  have hcard :
      symmDiffCard ((if ((0 : Fin 1).succ) = 0 then ({0} : Finset (Fin 2)) else {1}))
        ((if ((0 : Fin 1).castSucc) = 0 then ({0} : Finset (Fin 2)) else {1})) = 2 := by
    decide
  rw [hcard]
  norm_num

private lemma cor2_scaled_linear_witness_props (lam : ℝ) (hlam : 0 < lam) :
    let Sset : Set (Finset (Fin 2)) := {({0} : Finset (Fin 2)), {1}}
    let w : Fin 2 → Fin 2 → ℝ := fun t e ↦ lam * (if t = 0 then ![1, 3] else ![6, 1]) e
    let f : Fin 2 → Finset (Fin 2) → ℝ := fun t A ↦ ∑ e ∈ A, w t e
    let c : Fin 2 → Fin 2 → ℝ := fun t i ↦ lam ^ 2 * (if t = 0 then ![1, 4] else ![16, 1]) i
    let S : Fin 2 → Finset (Fin 2) := fun _ ↦ {0}
    let Sstar : Fin 2 → Finset (Fin 2) := fun t ↦ if t = 0 then {0} else {1}
    Sset.Nonempty ∧
    (∀ t i, 0 ≤ c t i) ∧
    (∀ t, TauCeti.IsSubmodular (f t)) ∧
    (∀ t A,
      (genericApprox (c t) A) ^ 2 ≤ (f t A) ^ 2 ∧
        (f t A) ^ 2 ≤ (2 : ℝ) ^ 2 * (genericApprox (c t) A) ^ 2) ∧
    (∀ t, ∀ A ∈ Sset, |f t A| ≤ 6 * lam) ∧
    (∀ t A₁ A₂, |f t A₁ - f t A₂| ≤ (6 * lam) * (symmDiffCard A₁ A₂ : ℝ)) ∧
    (∀ t A₁ A₂, |(genericApprox (c t) A₁) ^ 2 - (genericApprox (c t) A₂) ^ 2| ≤
      (16 * lam ^ 2) * (symmDiffCard A₁ A₂ : ℝ)) ∧
    (∀ t, ∀ A ∈ Sset, lam ≤ f t A) ∧
    (∀ t, S t ∈ Sset ∧ Sstar t ∈ Sset) ∧
    (∀ t, IsMinOn (f t) Sset (Sstar t) ∧
      IsMinOn (fun A ↦ (genericApprox (c t) A) ^ 2) Sset (Sstar t)) ∧
    (∀ t : Fin 1, IsMinOn (fun A ↦ (genericApprox (c t.castSucc) A) ^ 2) Sset (S t.succ) ∧
      S t.succ = Sstar t.castSucc) ∧
    S 0 = Sstar 0 ∧
    0 < pathVariation 2 Sstar ∧
    dynamicAlphaRegret 2 2 f S Sstar = 3 * lam ∧
    f 0 (S 0) - 2 * f 0 (Sstar 0) = -lam := by
  intro Sset w f c S Sstar
  have hw00 : w 0 0 = lam * 1 := by dsimp only [w]; norm_num
  have hw01 : w 0 1 = lam * 3 := by dsimp only [w]; norm_num
  have hw10 : w 1 0 = lam * 6 := by dsimp only [w]; norm_num
  have hw11 : w 1 1 = lam * 1 := by dsimp only [w]; norm_num
  have hc00 : c 0 0 = lam ^ 2 * 1 := by dsimp only [c]; norm_num
  have hc01 : c 0 1 = lam ^ 2 * 4 := by dsimp only [c]; norm_num
  have hc10 : c 1 0 = lam ^ 2 * 16 := by dsimp only [c]; norm_num
  have hc11 : c 1 1 = lam ^ 2 * 1 := by dsimp only [c]; norm_num
  have h10_ne : (1 : Fin 2) ≠ 0 := by decide
  have hc : ∀ t i, 0 ≤ c t i := by
    intro t i
    rcases fin2_cases t with rfl | rfl <;> rcases fin2_cases i with rfl | rfl
    · rw [hc00]; positivity
    · rw [hc01]; positivity
    · rw [hc10]; positivity
    · rw [hc11]; positivity
  refine ⟨⟨{0}, Set.mem_insert _ _⟩, hc, fun t ↦ TauCeti.isSubmodular_finsetSum (w t),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · intro t A
    rw [sq_sqrt_sum_nonneg (c t) (hc t) A]
    have hf_eq : f t A = lam * ∑ e ∈ A, (if t = 0 then ![1, 3] else ![6, 1]) e := by
      simp [f, w, Finset.mul_sum]
    have hc_eq : ∑ i ∈ A, c t i = lam ^ 2 * ∑ i ∈ A, (if t = 0 then ![1, 4] else ![16, 1]) i := by
      simp [c, Finset.mul_sum]
    rw [hf_eq, hc_eq, mul_pow]
    rcases fin2_cases t with rfl | rfl
    · have h0 :
          (∑ i ∈ A, (![1, 4] : Fin 2 → ℤ) i) ≤ (∑ e ∈ A, (![1, 3] : Fin 2 → ℤ) e) ^ 2 ∧
            (∑ e ∈ A, (![1, 3] : Fin 2 → ℤ) e) ^ 2 ≤
              (2 : ℤ) ^ 2 * ∑ i ∈ A, (![1, 4] : Fin 2 → ℤ) i :=
        (by decide : ∀ A : Finset (Fin 2),
          (∑ i ∈ A, (![1, 4] : Fin 2 → ℤ) i) ≤ (∑ e ∈ A, (![1, 3] : Fin 2 → ℤ) e) ^ 2 ∧
            (∑ e ∈ A, (![1, 3] : Fin 2 → ℤ) e) ^ 2 ≤
              (2 : ℤ) ^ 2 * ∑ i ∈ A, (![1, 4] : Fin 2 → ℤ) i) A
      have h0R :
          (∑ i ∈ A, ((![1, 4] : Fin 2 → ℝ) i)) ≤ (∑ e ∈ A, ((![1, 3] : Fin 2 → ℝ) e)) ^ 2 ∧
            (∑ e ∈ A, ((![1, 3] : Fin 2 → ℝ) e)) ^ 2 ≤
              (2 : ℝ) ^ 2 * ∑ i ∈ A, ((![1, 4] : Fin 2 → ℝ) i) := by
        have hcast1 : (∑ i ∈ A, (![1, 4] : Fin 2 → ℝ) i) =
            ((∑ i ∈ A, (![1, 4] : Fin 2 → ℤ) i : ℤ) : ℝ) := by
          push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_; fin_cases i <;> simp
        have hcast2 : (∑ e ∈ A, (![1, 3] : Fin 2 → ℝ) e) =
            ((∑ e ∈ A, (![1, 3] : Fin 2 → ℤ) e : ℤ) : ℝ) := by
          push_cast; refine Finset.sum_congr rfl fun e _ ↦ ?_; fin_cases e <;> simp
        rw [hcast1, hcast2]
        exact ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩
      simp only [ite_true]
      constructor
      · exact mul_le_mul_of_nonneg_left h0R.1 (sq_nonneg lam)
      · nlinarith [h0R.2, sq_nonneg lam]
    · have h1 :
          (∑ i ∈ A, (![16, 1] : Fin 2 → ℤ) i) ≤ (∑ e ∈ A, (![6, 1] : Fin 2 → ℤ) e) ^ 2 ∧
            (∑ e ∈ A, (![6, 1] : Fin 2 → ℤ) e) ^ 2 ≤
              (2 : ℤ) ^ 2 * ∑ i ∈ A, (![16, 1] : Fin 2 → ℤ) i :=
        (by decide : ∀ A : Finset (Fin 2),
          (∑ i ∈ A, (![16, 1] : Fin 2 → ℤ) i) ≤ (∑ e ∈ A, (![6, 1] : Fin 2 → ℤ) e) ^ 2 ∧
            (∑ e ∈ A, (![6, 1] : Fin 2 → ℤ) e) ^ 2 ≤
              (2 : ℤ) ^ 2 * ∑ i ∈ A, (![16, 1] : Fin 2 → ℤ) i) A
      have h1R :
          (∑ i ∈ A, ((![16, 1] : Fin 2 → ℝ) i)) ≤ (∑ e ∈ A, ((![6, 1] : Fin 2 → ℝ) e)) ^ 2 ∧
            (∑ e ∈ A, ((![6, 1] : Fin 2 → ℝ) e)) ^ 2 ≤
              (2 : ℝ) ^ 2 * ∑ i ∈ A, ((![16, 1] : Fin 2 → ℝ) i) := by
        have hcast1 : (∑ i ∈ A, (![16, 1] : Fin 2 → ℝ) i) =
            ((∑ i ∈ A, (![16, 1] : Fin 2 → ℤ) i : ℤ) : ℝ) := by
          push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_; fin_cases i <;> simp
        have hcast2 : (∑ e ∈ A, (![6, 1] : Fin 2 → ℝ) e) =
            ((∑ e ∈ A, (![6, 1] : Fin 2 → ℤ) e : ℤ) : ℝ) := by
          push_cast; refine Finset.sum_congr rfl fun e _ ↦ ?_; fin_cases e <;> simp
        rw [hcast1, hcast2]
        exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
      simp only [ite_false, h10_ne]
      constructor
      · exact mul_le_mul_of_nonneg_left h1R.1 (sq_nonneg lam)
      · nlinarith [h1R.2, sq_nonneg lam]
  · intro t A hA
    rcases hA with rfl | rfl <;> rcases fin2_cases t with rfl | rfl
    · dsimp only [f]; rw [Finset.sum_singleton, hw00, abs_of_pos (by linarith)]; linarith
    · dsimp only [f]; rw [Finset.sum_singleton, hw10, abs_of_pos (by linarith)]; linarith
    · dsimp only [f]; rw [Finset.sum_singleton, hw01, abs_of_pos (by linarith)]; linarith
    · dsimp only [f]; rw [Finset.sum_singleton, hw11, abs_of_pos (by linarith)]; linarith
  · intro t
    refine isSymmDiffLipschitz_finsetSum_er (w t) (6 * lam) fun e ↦ ?_
    rcases fin2_cases t with rfl | rfl <;> rcases fin2_cases e with rfl | rfl
    · rw [hw00, abs_of_pos (by linarith)]; linarith
    · rw [hw01, abs_of_pos (by linarith)]; linarith
    · rw [hw10, abs_of_pos (by linarith)]; linarith
    · rw [hw11, abs_of_pos (by linarith)]; linarith
  · intro t A₁ A₂
    rw [sq_sqrt_sum_nonneg (c t) (hc t) A₁, sq_sqrt_sum_nonneg (c t) (hc t) A₂]
    refine isSymmDiffLipschitz_finsetSum_er (c t) (16 * lam ^ 2) (fun i ↦ ?_) A₁ A₂
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
    rcases fin2_cases t with rfl | rfl <;> rcases fin2_cases i with rfl | rfl
    · rw [hc00, abs_of_pos (by linarith)]; linarith
    · rw [hc01, abs_of_pos (by linarith)]; linarith
    · rw [hc10, abs_of_pos (by linarith)]; linarith
    · rw [hc11, abs_of_pos (by linarith)]; linarith
  · intro t A hA
    rcases hA with rfl | rfl <;> rcases fin2_cases t with rfl | rfl
    · dsimp only [f]; rw [Finset.sum_singleton, hw00]; linarith
    · dsimp only [f]; rw [Finset.sum_singleton, hw10]; linarith
    · dsimp only [f]; rw [Finset.sum_singleton, hw01]; linarith
    · dsimp only [f]; rw [Finset.sum_singleton, hw11]; linarith
  · intro t
    rcases fin2_cases t with rfl | rfl
    · exact ⟨Set.mem_insert _ _, Set.mem_insert _ _⟩
    · exact ⟨Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
  · intro t
    refine ⟨fun A hA ↦ ?_, fun A hA ↦ ?_⟩
    · rw [Set.mem_ofPred_eq]
      rcases hA with rfl | rfl <;> rcases fin2_cases t with rfl | rfl
      · dsimp only [f, Sstar]; rw [ite_eq_left rfl]
      · dsimp only [f, Sstar]
        rw [ite_eq_right h10_ne, Finset.sum_singleton, Finset.sum_singleton, hw11, hw10]; linarith
      · dsimp only [f, Sstar]
        rw [ite_eq_left rfl, Finset.sum_singleton, Finset.sum_singleton, hw00, hw01]; linarith
      · dsimp only [f, Sstar]; rw [ite_eq_right h10_ne]
    · rw [Set.mem_ofPred_eq]
      dsimp only
      rw [sq_sqrt_sum_nonneg (c t) (hc t) _, sq_sqrt_sum_nonneg (c t) (hc t) _]
      have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
      rcases hA with rfl | rfl <;> rcases fin2_cases t with rfl | rfl
      · dsimp only [Sstar]; rw [ite_eq_left rfl]
      · dsimp only [Sstar]
        rw [ite_eq_right h10_ne, Finset.sum_singleton, Finset.sum_singleton, hc11, hc10]; linarith
      · dsimp only [Sstar]
        rw [ite_eq_left rfl, Finset.sum_singleton, Finset.sum_singleton, hc00, hc01]; linarith
      · dsimp only [Sstar]; rw [ite_eq_right h10_ne]
  · intro t
    obtain rfl : t = 0 := Subsingleton.elim t 0
    refine ⟨fun A hA ↦ ?_, rfl⟩
    rw [Set.mem_ofPred_eq]
    dsimp only
    rw [Fin.castSucc_zero, sq_sqrt_sum_nonneg (c 0) (hc 0) _, sq_sqrt_sum_nonneg (c 0) (hc 0) _]
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
    rcases hA with rfl | rfl
    · dsimp only [S]; exact le_rfl
    · dsimp only [S]; rw [Finset.sum_singleton, Finset.sum_singleton, hc00, hc01]; linarith
  · rw [pathVariation_fin2_zero_one]
    exact Real.sqrt_pos.mpr (by norm_num)
  · rw [dynamicAlphaRegret_def, Fin.sum_univ_two]
    dsimp only [f, S, Sstar]
    rw [ite_eq_left rfl, ite_eq_right h10_ne, Finset.sum_singleton, Finset.sum_singleton,
      Finset.sum_singleton, hw00, hw10, hw11]
    ring
  · dsimp only [f, S, Sstar]
    rw [ite_eq_left rfl, Finset.sum_singleton, hw00]
    ring

/-- There exists a two-round constrained online submodular optimization instance with generic
square-root approximations `genericApprox (c t)`, `γ ≤ α` (`γ = α = 2`), strictly
positive variation `0 < pathVariation 2 SgStar`, `S 0 = Sstar 0`, exact generic greedy updates, and
a reversed lower bound `ν ≥ min_{t, A ∈ Sset} f t A > 0` (`ν = 5000 ≥ 1`) whose dynamic
`α`-regret (`3`) strictly exceeds the source Corollary 3.7 bound both with and without the round-1
regret term. -/
theorem exists_counterexample_cor2_reversed_nu :
    ∃ (Sset : Set (Finset (Fin 2))) (f : Fin 2 → Finset (Fin 2) → ℝ)
      (c : Fin 2 → Fin 2 → ℝ) (S Sstar SgStar : Fin 2 → Finset (Fin 2))
      (α γ M L Ltilde ν : ℝ),
      Sset.Nonempty ∧
      1 ≤ γ ∧ γ ≤ α ∧ 0 < M ∧ 0 < L ∧ 0 < Ltilde ∧ 0 < ν ∧
      (∀ t i, 0 ≤ c t i) ∧
      (∀ t, TauCeti.IsSubmodular (f t)) ∧
      (∀ t A,
        (genericApprox (c t) A) ^ 2 ≤ (f t A) ^ 2 ∧
          (f t A) ^ 2 ≤ γ ^ 2 * (genericApprox (c t) A) ^ 2) ∧
      (∀ t, ∀ A ∈ Sset, |f t A| ≤ M) ∧
      (∀ t A₁ A₂, |f t A₁ - f t A₂| ≤ L * (symmDiffCard A₁ A₂ : ℝ)) ∧
      (∀ t A₁ A₂,
        |(genericApprox (c t) A₁) ^ 2 - (genericApprox (c t) A₂) ^ 2| ≤
          Ltilde * (symmDiffCard A₁ A₂ : ℝ)) ∧
      (∀ t, ∀ A ∈ Sset, 0 < f t A) ∧
      (∃ t, ∃ A ∈ Sset, f t A ≤ ν) ∧
      (∀ t, S t ∈ Sset ∧ Sstar t ∈ Sset ∧ SgStar t ∈ Sset) ∧
      (∀ t, IsMinOn (f t) Sset (Sstar t) ∧
        IsMinOn (fun A ↦ (genericApprox (c t) A) ^ 2) Sset (SgStar t)) ∧
      (∀ t : Fin 1, IsMinOn (fun A ↦ (genericApprox (c t.castSucc) A) ^ 2) Sset (S t.succ) ∧
        S t.succ = SgStar t.castSucc) ∧
      S 0 = Sstar 0 ∧
      0 < pathVariation 2 SgStar ∧
      ¬ (dynamicAlphaRegret 2 α f S Sstar ≤
        (f 0 (S 0) - α * f 0 (Sstar 0)) +
          (4 * α ^ 2 * Ltilde * L * Real.sqrt (Fintype.card (Fin 2) : ℝ) / ((1 + α) * ν)) *
            pathVariation 2 SgStar) ∧
      ¬ (dynamicAlphaRegret 2 α f S Sstar ≤
        (4 * α ^ 2 * Ltilde * L * Real.sqrt (Fintype.card (Fin 2) : ℝ) / ((1 + α) * ν)) *
          pathVariation 2 SgStar) := by
  obtain ⟨hSset, hc, hsub, hfg, hM, hL, hLg, hnu, hmem, hmin, hupd, hs0, hvar, hreg, hr0⟩ :=
    cor2_scaled_linear_witness_props 1 zero_lt_one
  let Sset : Set (Finset (Fin 2)) := {({0} : Finset (Fin 2)), {1}}
  let w : Fin 2 → Fin 2 → ℝ := fun t e ↦ 1 * (if t = 0 then ![1, 3] else ![6, 1]) e
  let f : Fin 2 → Finset (Fin 2) → ℝ := fun t A ↦ ∑ e ∈ A, w t e
  let c : Fin 2 → Fin 2 → ℝ := fun t i ↦ (1 : ℝ) ^ 2 * (if t = 0 then ![1, 4] else ![16, 1]) i
  let S : Fin 2 → Finset (Fin 2) := fun _ ↦ {0}
  let Sstar : Fin 2 → Finset (Fin 2) := fun t ↦ if t = 0 then {0} else {1}
  have hsqrt2_lt : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hf00 : f 0 {0} ≤ 6 := by
    have habs : |f 0 {0}| ≤ 6 * 1 := hM 0 {0} (Set.mem_insert _ _)
    linarith [le_abs_self (f 0 {0})]
  refine ⟨Sset, f, c, S, Sstar, Sstar, 2, 2, 6, 6, 16, 5000,
    hSset, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, hc,
    hsub, hfg,
    fun t A hA ↦ by simpa only [mul_one] using hM t A hA,
    fun t A₁ A₂ ↦ by simpa only [mul_one] using hL t A₁ A₂,
    fun t A₁ A₂ ↦ by
      have h := hLg t A₁ A₂
      rwa [show (16 : ℝ) * 1 ^ 2 = 16 by norm_num] at h,
    fun t A hA ↦ lt_of_lt_of_le (by norm_num) (hnu t A hA),
    ⟨0, {0}, Set.mem_insert _ _, by linarith⟩,
    fun t ↦ ⟨(hmem t).1, (hmem t).2, (hmem t).2⟩,
    hmin, hupd, hs0, hvar, ?_, ?_⟩
  · rw [hreg, hr0, pathVariation_fin2_zero_one]
    norm_num
    nlinarith [hsqrt2_lt, Real.sqrt_nonneg 2]
  · rw [hreg, pathVariation_fin2_zero_one]
    norm_num
    nlinarith [hsqrt2_lt, Real.sqrt_nonneg 2]

/-- There exists a two-round constrained online submodular optimization instance with generic
square-root approximations `genericApprox (c t)`, valid uniform lower bound
`0 < ν ≤ min_{t, A ∈ Sset} f t A` (`ν = 1`), `S 0 = Sstar 0`, exact generic greedy updates, and
`1 ≤ α < γ` (`α = 1 < 4 = γ`) whose dynamic `α`-regret strictly exceeds the source Corollary 3.7
bound. -/
theorem exists_counterexample_cor2_gamma_gt_alpha :
    ∃ (Sset : Set (Finset (Fin 2))) (f : Fin 2 → Finset (Fin 2) → ℝ)
      (c : Fin 2 → Fin 2 → ℝ) (S Sstar SgStar : Fin 2 → Finset (Fin 2))
      (α γ M L Ltilde ν : ℝ),
      Sset.Nonempty ∧
      1 ≤ α ∧ α < γ ∧ 0 < M ∧ 0 < L ∧ 0 < Ltilde ∧ 0 < ν ∧
      (∀ t i, 0 ≤ c t i) ∧
      (∀ t, TauCeti.IsSubmodular (f t)) ∧
      (∀ t A,
        (genericApprox (c t) A) ^ 2 ≤ (f t A) ^ 2 ∧
          (f t A) ^ 2 ≤ γ ^ 2 * (genericApprox (c t) A) ^ 2) ∧
      (∀ t, ∀ A ∈ Sset, |f t A| ≤ M) ∧
      (∀ t A₁ A₂, |f t A₁ - f t A₂| ≤ L * (symmDiffCard A₁ A₂ : ℝ)) ∧
      (∀ t A₁ A₂,
        |(genericApprox (c t) A₁) ^ 2 - (genericApprox (c t) A₂) ^ 2| ≤
          Ltilde * (symmDiffCard A₁ A₂ : ℝ)) ∧
      (∀ t, ∀ A ∈ Sset, ν ≤ f t A) ∧
      (∀ t, S t ∈ Sset ∧ Sstar t ∈ Sset ∧ SgStar t ∈ Sset) ∧
      (∀ t, IsMinOn (f t) Sset (Sstar t) ∧
        IsMinOn (fun A ↦ (genericApprox (c t) A) ^ 2) Sset (SgStar t)) ∧
      (∀ t : Fin 1, IsMinOn (fun A ↦ (genericApprox (c t.castSucc) A) ^ 2) Sset (S t.succ) ∧
        S t.succ = SgStar t.castSucc) ∧
      S 0 = Sstar 0 ∧
      ¬ (dynamicAlphaRegret 2 α f S Sstar ≤
        (f 0 (S 0) - α * f 0 (Sstar 0)) +
          (4 * α ^ 2 * Ltilde * L * Real.sqrt (Fintype.card (Fin 2) : ℝ) / ((1 + α) * ν)) *
            pathVariation 2 SgStar) := by
  let Sset : Set (Finset (Fin 2)) := {A | A.Nonempty}
  let f : Fin 2 → Finset (Fin 2) → ℝ := fun t A ↦
    if t = 0 then (0 : ℝ) + ∑ _e ∈ A, (1 : ℝ) else (cor2GammaF1Int A : ℝ)
  let c : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let S : Fin 2 → Finset (Fin 2) := fun _ ↦ {0}
  let Sstar : Fin 2 → Finset (Fin 2) := fun t ↦ if t = 0 then {0} else {1}
  have hc : ∀ t i, 0 ≤ c t i := fun _ _ ↦ zero_le_one
  refine ⟨Sset, f, c, S, Sstar, S, 1, 4, 4, 4, 1, 1,
    ⟨{0}, Finset.singleton_nonempty 0⟩, le_rfl, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro t
    rcases fin2_cases t with rfl | rfl
    · simpa [f] using isSubmodular_const_add_finsetSum (0 : ℝ) (fun _ : Fin 2 ↦ (1 : ℝ))
    · rw [TauCeti.isSubmodular_def]
      intro A B
      simp only [f, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      exact_mod_cast (by
        decide : ∀ A B : Finset (Fin 2),
          cor2GammaF1Int (A ∪ B) + cor2GammaF1Int (A ∩ B) ≤
            cor2GammaF1Int A + cor2GammaF1Int B) A B
  · intro t A
    rw [sq_sqrt_sum_nonneg (c t) (hc t)]
    rcases fin2_cases t with rfl | rfl
    · have h0 :
          (A.card : ℝ) ≤ (A.card : ℝ) ^ 2 ∧ (A.card : ℝ) ^ 2 ≤ 4 ^ 2 * (A.card : ℝ) := by
        exact_mod_cast (by
          decide : ∀ A : Finset (Fin 2),
            (A.card : ℤ) ≤ (A.card : ℤ) ^ 2 ∧ (A.card : ℤ) ^ 2 ≤ 4 ^ 2 * (A.card : ℤ)) A
      simpa [f, c] using h0
    · have h1 :
          (A.card : ℝ) ≤ (cor2GammaF1Int A : ℝ) ^ 2 ∧
            (cor2GammaF1Int A : ℝ) ^ 2 ≤ 4 ^ 2 * (A.card : ℝ) := by
        exact_mod_cast (by
          decide : ∀ A : Finset (Fin 2),
            (A.card : ℤ) ≤ cor2GammaF1Int A ^ 2 ∧
              cor2GammaF1Int A ^ 2 ≤ 4 ^ 2 * (A.card : ℤ)) A
      simpa [f, c] using h1
  · intro t A _
    rcases fin2_cases t with rfl | rfl
    · have hcard : (A.card : ℝ) ≤ 4 := by
        exact_mod_cast (le_trans (Finset.card_le_univ A) (by decide))
      simp only [f, ite_eq_left (rfl : (0 : Fin 2) = 0), zero_add, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact hcard
    · simp only [f, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      exact_mod_cast (by decide : ∀ A : Finset (Fin 2), |cor2GammaF1Int A| ≤ 4) A
  · intro t A₁ A₂
    rcases fin2_cases t with rfl | rfl
    · have h := abs_card_sub_card_le_symmDiffCard A₁ A₂
      have hcard : (symmDiffCard A₁ A₂ : ℝ) ≤ 4 * (symmDiffCard A₁ A₂ : ℝ) := by
        linarith [show (0 : ℝ) ≤ (symmDiffCard A₁ A₂ : ℝ) from Nat.cast_nonneg _]
      simpa [f] using h.trans hcard
    · rw [symmDiffCard_def]
      simp only [f, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      exact_mod_cast (by
        decide : ∀ A₁ A₂ : Finset (Fin 2),
          |cor2GammaF1Int A₁ - cor2GammaF1Int A₂| ≤ 4 * ((symmDiff A₁ A₂).card : ℤ)) A₁ A₂
  · intro t A₁ A₂
    rw [sq_sqrt_sum_nonneg (c t) (hc t), sq_sqrt_sum_nonneg (c t) (hc t)]
    simpa [c] using abs_card_sub_card_le_symmDiffCard A₁ A₂
  · intro t A hA
    rcases fin2_cases t with rfl | rfl
    · have h1 : (1 : ℝ) ≤ (A.card : ℝ) := Nat.one_le_cast.mpr hA.card_pos
      simp only [f, ite_eq_left (rfl : (0 : Fin 2) = 0), zero_add, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      exact h1
    · have hne : A ≠ ∅ := hA.ne_empty
      by_cases h1 : A = ({1} : Finset (Fin 2)) <;> simp [f, cor2GammaF1Int, hne, h1]
  · intro t
    rcases fin2_cases t with rfl | rfl <;>
      refine ⟨Finset.singleton_nonempty 0, ?_, Finset.singleton_nonempty 0⟩
    · exact Finset.singleton_nonempty 0
    · exact Finset.singleton_nonempty 1
  · intro t
    refine ⟨fun A hA ↦ ?_, fun A hA ↦ ?_⟩
    · rcases fin2_cases t with rfl | rfl
      · rw [Set.mem_ofPred_eq]
        have h1 : (1 : ℝ) ≤ (A.card : ℝ) := Nat.one_le_cast.mpr hA.card_pos
        simp only [f, Sstar, ite_eq_left (rfl : (0 : Fin 2) = 0), zero_add, Finset.sum_const,
          Finset.card_singleton, nsmul_eq_mul, mul_one, Nat.cast_one]
        exact h1
      · have hne : A ≠ ∅ := hA.ne_empty
        by_cases h1 : A = ({1} : Finset (Fin 2)) <;> simp [f, Sstar, cor2GammaF1Int, hne, h1]
    · rw [Set.mem_ofPred_eq]
      dsimp only
      rw [sq_sqrt_sum_nonneg (c t) (hc t), sq_sqrt_sum_nonneg (c t) (hc t)]
      have h1 : (1 : ℝ) ≤ (A.card : ℝ) := Nat.one_le_cast.mpr hA.card_pos
      simpa [c, S] using h1
  · intro t
    obtain rfl : t = 0 := Subsingleton.elim t 0
    refine ⟨fun A hA ↦ ?_, rfl⟩
    rw [Set.mem_ofPred_eq]
    dsimp only
    rw [Fin.castSucc_zero, sq_sqrt_sum_nonneg (c 0) (hc 0), sq_sqrt_sum_nonneg (c 0) (hc 0)]
    have h1 : (1 : ℝ) ≤ (A.card : ℝ) := Nat.one_le_cast.mpr hA.card_pos
    simpa [c, S] using h1
  · rw [dynamicAlphaRegret_def, pathVariation_def, Fin.sum_univ_two]
    simp [f, S, Sstar, cor2GammaF1Int]

/-- There exists a two-round constrained `OSGGA` instance satisfying **all** repaired hypotheses
(`1 ≤ γ ≤ α`, `0 < ν ≤ f t A`, `S 0 = Sstar 0`, `0 < pathVariation 2 SgStar`, exact `OSGGA`
updates) with small Lipschitz constant `L = 6 / 1000` where the source Corollary 3.7 expressions
with the spurious factor `L` (`4 * α^2 * Ltilde * L * √(card V) / ((1 + α) * ν)` and
`γ^2 * Ltilde * L * √(card V) / ν`, with or without the round-1 term) both fail. -/
theorem exists_counterexample_cor2_spurious_L :
    ∃ (Sset : Set (Finset (Fin 2))) (f : Fin 2 → Finset (Fin 2) → ℝ)
      (c : Fin 2 → Fin 2 → ℝ) (S Sstar SgStar : Fin 2 → Finset (Fin 2))
      (α γ M L Ltilde ν : ℝ),
      Sset.Nonempty ∧
      1 ≤ γ ∧ γ ≤ α ∧ 0 < M ∧ 0 < L ∧ 0 < Ltilde ∧ 0 < ν ∧
      (∀ t i, 0 ≤ c t i) ∧
      (∀ t, TauCeti.IsSubmodular (f t)) ∧
      (∀ t A,
        (genericApprox (c t) A) ^ 2 ≤ (f t A) ^ 2 ∧
          (f t A) ^ 2 ≤ γ ^ 2 * (genericApprox (c t) A) ^ 2) ∧
      (∀ t, ∀ A ∈ Sset, |f t A| ≤ M) ∧
      (∀ t A₁ A₂, |f t A₁ - f t A₂| ≤ L * (symmDiffCard A₁ A₂ : ℝ)) ∧
      (∀ t A₁ A₂,
        |(genericApprox (c t) A₁) ^ 2 - (genericApprox (c t) A₂) ^ 2| ≤
          Ltilde * (symmDiffCard A₁ A₂ : ℝ)) ∧
      (∀ t, ∀ A ∈ Sset, ν ≤ f t A) ∧
      (∀ t, S t ∈ Sset ∧ Sstar t ∈ Sset ∧ SgStar t ∈ Sset) ∧
      (∀ t, IsMinOn (f t) Sset (Sstar t) ∧
        IsMinOn (fun A ↦ (genericApprox (c t) A) ^ 2) Sset (SgStar t)) ∧
      (∀ t : Fin 1, IsMinOn (fun A ↦ (genericApprox (c t.castSucc) A) ^ 2) Sset (S t.succ) ∧
        S t.succ = SgStar t.castSucc) ∧
      S 0 = Sstar 0 ∧
      0 < pathVariation 2 SgStar ∧
      ¬ (dynamicAlphaRegret 2 α f S Sstar ≤
        (f 0 (S 0) - α * f 0 (Sstar 0)) +
          (4 * α ^ 2 * Ltilde * L * Real.sqrt (Fintype.card (Fin 2) : ℝ) / ((1 + α) * ν)) *
            pathVariation 2 SgStar) ∧
      ¬ (dynamicAlphaRegret 2 α f S Sstar ≤
        (γ ^ 2 * Ltilde * L * Real.sqrt (Fintype.card (Fin 2) : ℝ) / ν) *
          pathVariation 2 SgStar) := by
  let lam : ℝ := 1 / 1000
  have hlam : 0 < lam := by norm_num [lam]
  obtain ⟨hSset, hc, hsub, hfg, hM, hL, hLg, hnu, hmem, hmin, hupd, hs0, hvar, hreg, hr0⟩ :=
    cor2_scaled_linear_witness_props lam hlam
  let Sset : Set (Finset (Fin 2)) := {({0} : Finset (Fin 2)), {1}}
  let w : Fin 2 → Fin 2 → ℝ := fun t e ↦ lam * (if t = 0 then ![1, 3] else ![6, 1]) e
  let f : Fin 2 → Finset (Fin 2) → ℝ := fun t A ↦ ∑ e ∈ A, w t e
  let c : Fin 2 → Fin 2 → ℝ := fun t i ↦ lam ^ 2 * (if t = 0 then ![1, 4] else ![16, 1]) i
  let S : Fin 2 → Finset (Fin 2) := fun _ ↦ {0}
  let Sstar : Fin 2 → Finset (Fin 2) := fun t ↦ if t = 0 then {0} else {1}
  have hsqrt2_lt : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  refine ⟨Sset, f, c, S, Sstar, Sstar, 2, 2, 6 * lam, 6 * lam, 16 * lam ^ 2, lam,
    hSset, by norm_num, le_rfl, by norm_num [lam], by norm_num [lam], by norm_num [lam], hlam, hc,
    hsub, hfg, hM, hL, hLg, hnu,
    fun t ↦ ⟨(hmem t).1, (hmem t).2, (hmem t).2⟩,
    hmin, hupd, hs0, hvar, ?_, ?_⟩
  · rw [hreg, hr0, pathVariation_fin2_zero_one]
    dsimp only [lam]
    norm_num
    nlinarith [hsqrt2_lt, Real.sqrt_nonneg 2]
  · rw [hreg, pathVariation_fin2_zero_one]
    dsimp only [lam]
    norm_num
    nlinarith [hsqrt2_lt, Real.sqrt_nonneg 2]

end GenericGreedyCounterexamples

/-! ### Counterexamples to the projected gradient descent regret bound -/

section ProjectedGradientCounterexamples

private def thm2DomainFInt (S : Finset (Fin 2)) : ℤ :=
  if S = Finset.univ then -100 else (S.card : ℤ)

private lemma finset_fin1_cases (A : Finset (Fin 1)) : A = ∅ ∨ A = {0} := by
  revert A
  decide

private lemma abs_sum_neg_hundred_le (A : Finset (Fin 1)) :
    |(0 : ℝ) + ∑ _e ∈ A, (-100 : ℝ)| ≤ 100 := by
  rcases finset_fin1_cases A with rfl | rfl <;> norm_num

private lemma zero_mem_convexHull_univ_fin_one :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈
      convexHull ℝ (indicatorVec '' (Set.univ : Set (Finset (Fin 1)))) := by
  have hx₀ : (0 : EuclideanSpace ℝ (Fin 1)) = indicatorVec (∅ : Finset (Fin 1)) := by
    ext e
    simp [indicatorVec_apply]
  rw [hx₀]
  exact subset_convexHull ℝ _ ⟨∅, Set.mem_univ _, rfl⟩

private lemma isMinOn_sum_neg_hundred :
    IsMinOn (fun A : Finset (Fin 1) ↦ (0 : ℝ) + ∑ _e ∈ A, (-100 : ℝ)) Set.univ {0} := by
  intro A _
  rw [Set.mem_ofPred_eq]
  rcases finset_fin1_cases A with rfl | rfl <;> norm_num

private lemma sqrt_card_mul_lt_div {V : Type*} [Fintype V] (hV : 0 < Fintype.card V)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.sqrt (Fintype.card V : ℝ) * δ < Real.sqrt (Fintype.card V : ℝ) / δ := by
  have hsq_pos : 0 < Real.sqrt (Fintype.card V : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hV)
  have hlt_inv : δ < 1 / δ := by
    rw [lt_div_iff₀ hδ0]
    nlinarith
  rw [div_eq_mul_one_div]
  exact mul_lt_mul_of_pos_left hlt_inv hsq_pos

/-- There exists a single-round online submodular optimization instance satisfying all
normalization (`f t ∅ = 0`), submodularity, global boundedness (`|f t A| ≤ M` on all `A`),
feasible initialization, and `α`-approximation rounding hypotheses whose dynamic `α`-regret
(`100`) strictly exceeds `α * (√n * δ * V_T + 5 * n / (2 * δ) + 4 * M * δ) * √T` (`65`). -/
theorem exists_counterexample_thm2_quadratic_M :
    ∃ (Sset : Set (Finset (Fin 1))) (f : Fin 1 → Finset (Fin 1) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 1)) (round : EuclideanSpace ℝ (Fin 1) → Finset (Fin 1))
      (S Sstar : Fin 1 → Finset (Fin 1)) (α δ M : ℝ),
      Sset.Nonempty ∧ 1 ≤ α ∧ 0 < δ ∧ 0 < M ∧
      (∀ t, f t ∅ = 0) ∧
      (∀ t, TauCeti.IsSubmodular (f t)) ∧
      (∀ t A, |f t A| ≤ M) ∧
      x₀ ∈ convexHull ℝ (indicatorVec '' Sset) ∧
      (∀ x ∈ convexHull ℝ (indicatorVec '' Sset),
        round x ∈ Sset ∧ f 0 (round x) ≤ α * lovaszExtension (f 0) x) ∧
      S 0 = round x₀ ∧
      Sstar 0 ∈ Sset ∧ IsMinOn (f 0) Sset (Sstar 0) ∧
      ¬ (dynamicAlphaRegret 1 α f S Sstar ≤
        α * (Real.sqrt (Fintype.card (Fin 1) : ℝ) * δ * pathVariation 1 Sstar +
          5 * (Fintype.card (Fin 1) : ℝ) / (2 * δ) + 4 * M * δ) * Real.sqrt 1) := by
  let f : Fin 1 → Finset (Fin 1) → ℝ := fun _ A ↦ 0 + ∑ _e ∈ A, (-100 : ℝ)
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let round : EuclideanSpace ℝ (Fin 1) → Finset (Fin 1) := fun x ↦ if 0 < x 0 then {0} else ∅
  let S : Fin 1 → Finset (Fin 1) := fun _ ↦ round x₀
  let Sstar : Fin 1 → Finset (Fin 1) := fun _ ↦ {0}
  refine ⟨Set.univ, f, x₀, round, S, Sstar, 1, 1 / 10, 100,
    ⟨∅, Set.mem_univ _⟩, le_rfl, by norm_num, by norm_num, fun _ ↦ by simp [f],
    fun _ ↦ isSubmodular_const_add_finsetSum 0 _, fun _ A ↦ abs_sum_neg_hundred_le A,
    zero_mem_convexHull_univ_fin_one, ?_, rfl, Set.mem_univ _, isMinOn_sum_neg_hundred, ?_⟩
  · intro x hx
    refine ⟨Set.mem_univ _, ?_⟩
    have hxIcc := mem_Icc_of_mem_convexHull_indicatorVec hx 0
    have hant : Antitone ((x : Fin 1 → ℝ) ∘ Equiv.refl (Fin 1)) := fun i j _ ↦ by
      fin_cases i; fin_cases j; exact le_rfl
    have hlov : lovaszExtension (f 0) x = x 0 * (-100) := by
      rw [lovaszExtension_eq_sum_greedyVec (f 0) hant, Fin.sum_univ_one]
      have hg : greedyVec (f 0) (Equiv.refl (Fin 1)) 0 = -100 := by
        have h0 := greedyVec_sigma (f 0) (Equiv.refl (Fin 1)) (0 : Fin 1)
        simp only [Equiv.refl_apply] at h0
        rw [h0]
        simp [f]
      rw [hg]
    rw [hlov, one_mul]
    by_cases hpos : 0 < x 0
    · simp [round, hpos, f]
      linarith [hxIcc.2]
    · have hx0 : x 0 = 0 := le_antisymm (not_lt.mp hpos) hxIcc.1
      simp [round, hx0, f]
  · rw [dynamicAlphaRegret_def, pathVariation_one]
    simp [f, S, Sstar, round, x₀]
    norm_num

/-- For any positive ground-set cardinality `n = card V` and step-size scale `0 < δ < 1`,
the path-variation coefficient `√n · δ` is strictly smaller than `√n / δ`; in particular,
there exists a two-round instance with positive path variation where the bound using `√n · δ`
is strictly smaller than the bound using `√n / δ`. -/
theorem exists_counterexample_thm2_inv_delta :
    (∀ {V : Type*} [Fintype V], 0 < Fintype.card V → ∀ δ : ℝ, 0 < δ → δ < 1 →
      Real.sqrt (Fintype.card V : ℝ) * δ < Real.sqrt (Fintype.card V : ℝ) / δ) ∧
    (∃ (Sstar : Fin 2 → Finset (Fin 2)) (α M δ : ℝ),
      1 ≤ α ∧ 0 < M ∧ 0 < δ ∧ δ < 1 ∧ 0 < pathVariation 2 Sstar ∧
      α * (Real.sqrt (Fintype.card (Fin 2) : ℝ) * δ * pathVariation 2 Sstar +
        5 * (Fintype.card (Fin 2) : ℝ) / (2 * δ) + 4 * M * δ) * Real.sqrt 2 <
      α * ((Real.sqrt (Fintype.card (Fin 2) : ℝ) / δ) * pathVariation 2 Sstar +
        5 * (Fintype.card (Fin 2) : ℝ) / (2 * δ) + 4 * M * δ) * Real.sqrt 2) := by
  let Sstar2 : Fin 2 → Finset (Fin 2) := fun t ↦ if t = 0 then ∅ else Finset.univ
  have hVpos : 0 < pathVariation 2 Sstar2 := by
    rw [pathVariation_def]
    simp [Sstar2, symmDiffCard_def, symmDiff_empty_right]
  refine ⟨fun hV δ hδ0 hδ1 ↦ sqrt_card_mul_lt_div hV δ hδ0 hδ1,
    Sstar2, 1, 1, 1 / 2, le_rfl, by norm_num, by norm_num, by norm_num, hVpos, ?_⟩
  have hcoeff := sqrt_card_mul_lt_div (V := Fin 2) (by decide) (1 / 2) (by norm_num) (by norm_num)
  have hmul :
      Real.sqrt (Fintype.card (Fin 2) : ℝ) * (1 / 2 : ℝ) * pathVariation 2 Sstar2 <
        (Real.sqrt (Fintype.card (Fin 2) : ℝ) / (1 / 2 : ℝ)) * pathVariation 2 Sstar2 :=
    mul_lt_mul_of_pos_right hcoeff hVpos
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

/-- There exist a nonempty feasible set `Sset : Set (Finset (Fin 2))`, a normalized submodular
function `f : Finset (Fin 2) → ℝ` (`f ∅ = 0`) bounded by `M = 1` on `Sset`, and a point
`x ∈ convexHull ℝ (indicatorVec '' Sset)` such that `‖lovaszSubgradient f x‖ > 4 * M`. -/
theorem exists_counterexample_thm2_domain_M :
    ∃ (Sset : Set (Finset (Fin 2))) (f : Finset (Fin 2) → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)) (M : ℝ),
      Sset.Nonempty ∧ 0 < M ∧ f ∅ = 0 ∧ TauCeti.IsSubmodular f ∧
      (∀ S ∈ Sset, |f S| ≤ M) ∧
      x ∈ convexHull ℝ (indicatorVec '' Sset) ∧
      ¬ (‖lovaszSubgradient f x‖ ≤ 4 * M) := by
  let Sset : Set (Finset (Fin 2)) := {({0} : Finset (Fin 2)), {1}}
  let f : Finset (Fin 2) → ℝ := fun S ↦ (thm2DomainFInt S : ℝ)
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 1 / 4]
  have hemp0 : f ∅ = 0 := by
    have hemp_ne : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
    simp [f, thm2DomainFInt, hemp_ne]
  refine ⟨Sset, f, x, 1, ⟨{0}, Set.mem_insert _ _⟩, by norm_num, hemp0,
    ?_, ?_, ?_, ?_⟩
  · rw [TauCeti.isSubmodular_def]
    intro A B
    dsimp only [f]
    exact_mod_cast (by
      decide : ∀ A B : Finset (Fin 2),
        thm2DomainFInt (A ∪ B) + thm2DomainFInt (A ∩ B) ≤
          thm2DomainFInt A + thm2DomainFInt B) A B
  · rintro S (rfl | rfl) <;> norm_num [f, thm2DomainFInt]
  · have hv0 : indicatorVec ({0} : Finset (Fin 2)) ∈ convexHull ℝ (indicatorVec '' Sset) :=
      subset_convexHull ℝ _ ⟨{0}, Set.mem_insert _ _, rfl⟩
    have hv1 : indicatorVec ({1} : Finset (Fin 2)) ∈ convexHull ℝ (indicatorVec '' Sset) :=
      subset_convexHull ℝ _ ⟨{1}, Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl⟩
    have hx_eq :
        x = (3 / 4 : ℝ) • indicatorVec ({0} : Finset (Fin 2)) +
          (1 / 4 : ℝ) • indicatorVec ({1} : Finset (Fin 2)) := by
      ext i
      fin_cases i <;> simp [x, indicatorVec_apply]
    rw [hx_eq]
    refine convex_convexHull ℝ (indicatorVec '' Sset) hv0 hv1 ?_ ?_ ?_ <;> norm_num
  · classical
    let σ : Fin 2 ≃ Fin 2 := (exists_equiv_antitone (x : Fin 2 → ℝ)).choose
    have hσ : Antitone ((x : Fin 2 → ℝ) ∘ σ) :=
      (exists_equiv_antitone (x : Fin 2 → ℝ)).choose_spec
    have hσ0 : σ 0 = 0 := by
      rcases fin2_cases (σ 0) with h0 | h0
      · exact h0
      · have h1 : σ 1 = 0 := by
          rcases fin2_cases (σ 1) with h1 | h1
          · exact h1
          · exact absurd (h0.trans h1.symm) (σ.injective.ne (by decide : (0 : Fin 2) ≠ 1))
        have hant := hσ (by decide : (0 : Fin 2) ≤ 1)
        dsimp only [Function.comp_apply] at hant
        rw [h0, h1] at hant
        simp [x] at hant
        norm_num at hant
    have hσ1 : σ 1 = 1 := by
      rcases fin2_cases (σ 1) with h1 | h1
      · exact absurd (hσ0.trans h1.symm) (σ.injective.ne (by decide : (0 : Fin 2) ≠ 1))
      · exact h1
    have hσ_eq : σ = Equiv.refl (Fin 2) := by
      ext i
      fin_cases i <;> simp [hσ0, hσ1]
    have hemp_ne : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
    have h0_ne : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
    have hg0 : lovaszSubgradient f x 0 = 1 := by
      rw [lovaszSubgradient_def]
      change greedyVec f σ 0 = 1
      rw [hσ_eq]
      have h := greedyVec_sigma f (Equiv.refl (Fin 2)) (0 : Fin 2)
      simp only [Equiv.refl_apply] at h
      rw [h]
      have hp0 : chainPrefix (Equiv.refl (Fin 2)) (0 : Fin 2).castSucc = ∅ := by
        ext e; fin_cases e <;> simp
      have hp1 : chainPrefix (Equiv.refl (Fin 2)) (0 : Fin 2).succ = ({0} : Finset (Fin 2)) := by
        ext e; fin_cases e <;> simp
      rw [hp0, hp1]
      norm_num [f, thm2DomainFInt, hemp_ne, h0_ne]
    have hg1 : lovaszSubgradient f x 1 = -101 := by
      rw [lovaszSubgradient_def]
      change greedyVec f σ 1 = -101
      rw [hσ_eq]
      have h := greedyVec_sigma f (Equiv.refl (Fin 2)) (1 : Fin 2)
      simp only [Equiv.refl_apply] at h
      rw [h]
      have hp1 :
          chainPrefix (Equiv.refl (Fin 2)) (1 : Fin 2).castSucc = ({0} : Finset (Fin 2)) := by
        ext e; fin_cases e <;> simp
      have hp2 : chainPrefix (Equiv.refl (Fin 2)) (1 : Fin 2).succ = Finset.univ := by
        ext e; fin_cases e <;> simp
      rw [hp1, hp2]
      norm_num [f, thm2DomainFInt, h0_ne]
    have hnormSq : ‖lovaszSubgradient f x‖ ^ 2 = 10202 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hg0, hg1]
      norm_num
    intro hle
    have hsq : ‖lovaszSubgradient f x‖ ^ 2 ≤ (4 * (1 : ℝ)) ^ 2 := by
      nlinarith [norm_nonneg (lovaszSubgradient f x)]
    linarith

end ProjectedGradientCounterexamples

/-! ### Counterexample to the high-probability randomized rounding bound -/

section HighProbabilityCounterexample

/-- The high-probability deviation term `2 * M * δ * √T * log (1 / ε)` is strictly smaller
than Hoeffding's `M * √(2 * T * log (1 / ε))` (for instance at `M = 1, T = 1, δ = 1/2, ε = 1/2`),
and on `(ℝ, Uniform[0, 1])` with `f 0 ∅ = 0`, `M = 1`, `δ = 1/10`, `ε = 1/4`, `x₀ = 1/2`, and
independent unbiased threshold rounding (`iIndepFun`), Hoeffding's bound
`E[R^d(1)] + M * √(2 * T * log (1 / ε))` holds with probability at least `1 - ε = 3/4` whereas the
source's `E[R^d(1)] + 2 * M * δ * log (1 / ε) * √T` holds only on `[0, 1/2]` (`measure 1/2 < 3/4`).
-/
theorem exists_counterexample_cor3_high_prob :
    (∃ M T δ ε : ℝ, 0 < M ∧ 0 < T ∧ 0 < δ ∧ 0 < ε ∧ ε ≤ 1 ∧
      2 * M * δ * Real.sqrt T * Real.log (1 / ε) <
        M * Real.sqrt (2 * T * Real.log (1 / ε))) ∧
    (∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure μ)
      (Sset : Set (Finset (Fin 1))) (f : Fin 1 → Finset (Fin 1) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 1))
      (round : EuclideanSpace ℝ (Fin 1) → Ω → Finset (Fin 1))
      (Sstar : Fin 1 → Finset (Fin 1)) (δ M ε : ℝ),
      Sset.Nonempty ∧ 0 < δ ∧ 0 < M ∧ 0 < ε ∧ ε ≤ 1 ∧
      (∀ t, f t ∅ = 0) ∧
      (∀ t, TauCeti.IsSubmodular (f t)) ∧
      (∀ t A, |f t A| ≤ M) ∧
      x₀ ∈ convexHull ℝ (indicatorVec '' Sset) ∧
      (∀ t x, Measurable (fun ω ↦ f t (round x ω))) ∧
      (∀ x ∈ convexHull ℝ (indicatorVec '' Sset),
        (∀ ω, round x ω ∈ Sset) ∧
        (∫ ω, f 0 (round x ω) ∂μ) = lovaszExtension (f 0) x) ∧
      ProbabilityTheory.iIndepFun (fun (t : Fin 1) (ω : Ω) ↦ f t (round x₀ ω)) μ ∧
      Sstar 0 ∈ Sset ∧ IsMinOn (f 0) Sset (Sstar 0) ∧
      (1 - ε ≤ μ.real {ω |
        dynamicRegret 1 f (fun _ ↦ round x₀ ω) Sstar ≤
          (∫ ω', dynamicRegret 1 f (fun _ ↦ round x₀ ω') Sstar ∂μ) +
            M * Real.sqrt (2 * (1 : ℝ) * Real.log (1 / ε))}) ∧
      ¬ (1 - ε ≤ μ.real {ω |
        dynamicRegret 1 f (fun _ ↦ round x₀ ω) Sstar ≤
          (∫ ω', dynamicRegret 1 f (fun _ ↦ round x₀ ω') Sstar ∂μ) +
            2 * M * δ * Real.log (1 / ε) * Real.sqrt 1})) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine ⟨⟨1, 1, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩,
    ?_⟩
  · have hmul :
        2 * (1 : ℝ) * (1 / 2 : ℝ) * Real.sqrt 1 * Real.log (1 / (1 / 2 : ℝ)) = Real.log 2 := by
      simp
    have hrhs :
        (1 : ℝ) * Real.sqrt (2 * 1 * Real.log (1 / (1 / 2 : ℝ))) = Real.sqrt (2 * Real.log 2) := by
      simp
    rw [hmul, hrhs]
    exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  · let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
    let f : Fin 1 → Finset (Fin 1) → ℝ := fun _ A ↦ 0 + ∑ _e ∈ A, (-1 : ℝ)
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    let round : EuclideanSpace ℝ (Fin 1) → ℝ → Finset (Fin 1) := fun x p ↦ thresholdSet x p
    let Sstar : Fin 1 → Finset (Fin 1) := fun _ ↦ {0}
    have hx₀_mem : x₀ ∈ convexHull ℝ (indicatorVec '' (Set.univ : Set (Finset (Fin 1)))) := by
      have hv0 : indicatorVec (∅ : Finset (Fin 1)) ∈
          convexHull ℝ (indicatorVec '' (Set.univ : Set (Finset (Fin 1)))) :=
        subset_convexHull ℝ _ ⟨∅, Set.mem_univ _, rfl⟩
      have hv1 : indicatorVec ({0} : Finset (Fin 1)) ∈
          convexHull ℝ (indicatorVec '' (Set.univ : Set (Finset (Fin 1)))) :=
        subset_convexHull ℝ _ ⟨{0}, Set.mem_univ _, rfl⟩
      have hx_eq :
          x₀ = (1 / 2 : ℝ) • indicatorVec (∅ : Finset (Fin 1)) +
            (1 / 2 : ℝ) • indicatorVec ({0} : Finset (Fin 1)) := by
        ext i
        fin_cases i
        simp [x₀, indicatorVec_apply]
      rw [hx_eq]
      exact convex_convexHull ℝ _ hv0 hv1 (by norm_num) (by norm_num) (by norm_num)
    have hM : ∀ (t : Fin 1) (A : Finset (Fin 1)), |f t A| ≤ 1 := fun _ A ↦ by
      rcases finset_fin1_cases A with rfl | rfl <;> norm_num [f]
    have hmin : IsMinOn (f 0) Set.univ (Sstar 0) := fun A _ ↦ by
      rcases finset_fin1_cases A with rfl | rfl <;> norm_num [f, Sstar]
    have hprob : MeasureTheory.IsProbabilityMeasure μ := ⟨by simp [μ]⟩
    have hindep : ProbabilityTheory.iIndepFun (fun (t : Fin 1) (p : ℝ) ↦ f t (round x₀ p)) μ := by
      rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hS
      rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i, hi⟩
      · simp
      · have hS_eq : S = {i} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j _ ↦ Subsingleton.elim j i⟩
        rw [hS_eq]
        simp
    have hexp :
        (∫ p', dynamicRegret 1 f (fun _ ↦ round x₀ p') Sstar ∂μ) = 1 / 2 := by
      have hreg_eq :
          (fun p' : ℝ ↦ dynamicRegret 1 f (fun _ ↦ round x₀ p') Sstar) =
            fun p' ↦ f 0 (round x₀ p') + 1 := by
        ext p'
        rw [dynamicRegret_def, dynamicAlphaRegret_def, Fin.sum_univ_one]
        simp [f, Sstar]
      have hint : MeasureTheory.Integrable (fun p' : ℝ ↦ f 0 (round x₀ p')) μ :=
        MeasureTheory.Integrable.of_bound
          (measurable_apply_thresholdSet (f 0) (x₀ : Fin 1 → ℝ)).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun p' ↦ by simpa only [Real.norm_eq_abs] using hM 0 _)
      have hlov : (∫ p', f 0 (round x₀ p') ∂μ) = -(1 / 2 : ℝ) := by
        have h0 : f 0 ∅ = 0 := by simp [f]
        have hxIcc := mem_Icc_of_mem_convexHull_indicatorVec hx₀_mem
        rw [integral_uniformIcc_thresholdSet_eq_lovaszExtension h0
          (fun e ↦ (hxIcc e).1) (fun e ↦ (hxIcc e).2)]
        have hant : Antitone ((x₀ : Fin 1 → ℝ) ∘ Equiv.refl (Fin 1)) := fun i j _ ↦ by
          fin_cases i; fin_cases j; exact le_rfl
        rw [lovaszExtension_eq_sum_greedyVec (f 0) hant, Fin.sum_univ_one]
        have hg : greedyVec (f 0) (Equiv.refl (Fin 1)) 0 = -1 := by
          have h0g := greedyVec_sigma (f 0) (Equiv.refl (Fin 1)) (0 : Fin 1)
          simp only [Equiv.refl_apply] at h0g
          rw [h0g]
          simp [f]
        simp [hg, x₀]
      rw [hreg_eq, MeasureTheory.integral_add hint (MeasureTheory.integrable_const _),
        MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul, hlov]
      norm_num
    refine ⟨ℝ, inferInstance, μ, hprob, Set.univ, f, x₀, round, Sstar,
      1 / 10, 1, 1 / 4, ⟨∅, Set.mem_univ _⟩, by norm_num, by norm_num, by norm_num, by norm_num,
      fun _ ↦ by simp [f], fun _ ↦ isSubmodular_const_add_finsetSum 0 _, hM, hx₀_mem,
      fun t x ↦ measurable_apply_thresholdSet (f t) x, ?_, hindep, Set.mem_univ _, hmin, ?_, ?_⟩
    · intro x hx
      refine ⟨fun _ ↦ Set.mem_univ _, ?_⟩
      have hxIcc := mem_Icc_of_mem_convexHull_indicatorVec hx
      have h0 : f 0 ∅ = 0 := by simp [f]
      exact integral_uniformIcc_thresholdSet_eq_lovaszExtension h0
        (fun e ↦ (hxIcc e).1) (fun e ↦ (hxIcc e).2)
    · rw [hexp]
      have huniv :
          (Set.univ : Set ℝ) ⊆
            {ω : ℝ |
              dynamicRegret 1 f (fun _ ↦ round x₀ ω) Sstar ≤
                1 / 2 + 1 * Real.sqrt (2 * (1 : ℝ) * Real.log (1 / (1 / 4 : ℝ)))} := by
        intro p _
        dsimp only [Set.mem_ofPred_eq]
        have hreg_le1 : dynamicRegret 1 f (fun _ ↦ round x₀ p) Sstar ≤ 1 := by
          rw [dynamicRegret_def, dynamicAlphaRegret_def, Fin.sum_univ_one]
          rcases finset_fin1_cases (round x₀ p) with hE | hE <;> simp [hE, f, Sstar]
        have hlog4 : 1 ≤ Real.log 4 := by
          have hhalf : Real.log (1 / 2 : ℝ) ≤ -1 / 2 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          rw [one_div, Real.log_inv] at hhalf
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          norm_num
          linarith
        have hsq : 1 / 2 ≤ 1 * Real.sqrt (2 * (1 : ℝ) * Real.log (1 / (1 / 4 : ℝ))) := by
          rw [one_mul, show (1 / (1 / 4 : ℝ) : ℝ) = 4 by norm_num,
            show 2 * (1 : ℝ) * Real.log 4 = 2 * Real.log 4 by ring]
          exact Real.le_sqrt_of_sq_le (by nlinarith)
        linarith
      have h1 : 1 ≤ μ.real {ω |
          dynamicRegret 1 f (fun _ ↦ round x₀ ω) Sstar ≤
            1 / 2 + 1 * Real.sqrt (2 * (1 : ℝ) * Real.log (1 / (1 / 4 : ℝ)))} := by
        have hmono := MeasureTheory.measureReal_mono huniv (MeasureTheory.measure_ne_top μ _)
        rwa [MeasureTheory.probReal_univ] at hmono
      linarith
    · rw [hexp]
      let E : Set ℝ := {p |
        dynamicRegret 1 f (fun _ ↦ round x₀ p) Sstar ≤
          1 / 2 + 2 * 1 * (1 / 10 : ℝ) * Real.log (1 / (1 / 4 : ℝ)) * Real.sqrt 1}
      have hlog4_lt2 : Real.log (1 / (1 / 4 : ℝ)) ≤ 2 := by
        rw [show (1 / (1 / 4 : ℝ) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
        linarith
      have hsub : E ⊆ Set.Iic (1 / 2 : ℝ) := by
        intro p hpE
        change dynamicRegret 1 f (fun _ ↦ round x₀ p) Sstar ≤ _ at hpE
        by_contra hp_gt
        have hp_gt' : (1 / 2 : ℝ) < p := not_le.mp hp_gt
        have hround : round x₀ p = ∅ := by
          change thresholdSet (x₀ : Fin 1 → ℝ) p = ∅
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          obtain rfl : e = 0 := Subsingleton.elim e 0
          rw [mem_thresholdSet] at he
          change p ≤ 1 / 2 at he
          linarith
        have hreg : dynamicRegret 1 f (fun _ ↦ round x₀ p) Sstar = 1 := by
          rw [dynamicRegret_def, dynamicAlphaRegret_def, Fin.sum_univ_one]
          simp [hround, f, Sstar]
        rw [hreg] at hpE
        have hrhs :
            1 / 2 + 2 * 1 * (1 / 10 : ℝ) * Real.log (1 / (1 / 4 : ℝ)) * Real.sqrt 1 ≤ 9 / 10 := by
          rw [Real.sqrt_one, mul_one]
          nlinarith
        linarith
      have hIic : μ.real (Set.Iic (1 / 2 : ℝ)) = 1 / 2 := by
        have hinter : Set.Iic (1 / 2 : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (1 / 2) := by
          ext p
          simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
          constructor
          · intro ⟨hp1, hp2, _⟩; exact ⟨hp2, hp1⟩
          · intro ⟨hp1, hp2⟩; exact ⟨hp2, hp1, by linarith⟩
        rw [MeasureTheory.measureReal_def,
          MeasureTheory.Measure.restrict_apply measurableSet_Iic, hinter, Real.volume_Icc]
        norm_num
      have hle : μ.real E ≤ 1 / 2 :=
        (MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top μ _)).trans_eq hIic
      intro hmem
      change 1 - 1 / 4 ≤ μ.real E at hmem
      linarith

end HighProbabilityCounterexample

/-! ### Counterexamples in power-system applications -/

section PowerSystemCounterexamples

/-- For `u = ![1, 1]` and regulation setpoint `r = 1` on `Fin 2`, the demand-response
objective `fDR` fails submodularity (`fDR ({0} ∪ {1}) + fDR ({0} ∩ {1}) = 0 > -6 =
fDR {0} + fDR {1}`). -/
theorem exists_counterexample_demand_response_not_submodular :
    ∃ (u : Fin 2 → ℝ) (r : ℝ),
      (∀ i : Fin 2, 0 < u i) ∧ 0 < r ∧
      let fDR : Finset (Fin 2) → ℝ := fun S ↦
        ∑ A : Finset (Fin 2),
          ((∑ n ∈ A, u n) ^ 2 - (∑ n : Fin 2, u n) ^ 2) *
            max (0 : ℝ) (((S ∩ A).card : ℝ) - ((S ∪ A).card : ℝ) + 1) *
            (if r ≤ ∑ n ∈ A, u n then (1 : ℝ) else 0)
      ¬ TauCeti.IsSubmodular fDR := by
  let uInt : Fin 2 → ℤ := ![1, 1]
  let u : Fin 2 → ℝ := fun i ↦ (uInt i : ℝ)
  let fDRInt : Finset (Fin 2) → ℤ := fun S ↦
    ∑ A : Finset (Fin 2),
      ((∑ n ∈ A, uInt n) ^ 2 - (∑ n : Fin 2, uInt n) ^ 2) *
        max (0 : ℤ) (((S ∩ A).card : ℤ) - ((S ∪ A).card : ℤ) + 1) *
        (if (1 : ℤ) ≤ ∑ n ∈ A, uInt n then (1 : ℤ) else 0)
  refine ⟨u, 1, fun i ↦ by fin_cases i <;> norm_num [u, uInt], by norm_num, ?_⟩
  intro fDR hsub
  have hf_eq : ∀ S : Finset (Fin 2), fDR S = (fDRInt S : ℝ) := by
    intro S
    simp only [fDR, fDRInt, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_pow,
      Int.cast_max, Int.cast_zero, Int.cast_add, Int.cast_natCast, Int.cast_one, u]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    congr 1
    by_cases hle : (1 : ℤ) ≤ ∑ n ∈ A, uInt n
    · have hleR : (1 : ℝ) ≤ ∑ n ∈ A, (uInt n : ℝ) := by exact_mod_cast hle
      simp [hle, hleR]
    · have hltR : ¬ (1 : ℝ) ≤ ∑ n ∈ A, (uInt n : ℝ) := by exact_mod_cast hle
      simp [hle, hltR]
  rw [TauCeti.isSubmodular_def] at hsub
  have hbad := hsub ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
  rw [hf_eq, hf_eq, hf_eq, hf_eq] at hbad
  have hbadZ :
      fDRInt (({0} : Finset (Fin 2)) ∪ {1}) + fDRInt (({0} : Finset (Fin 2)) ∩ {1}) ≤
        fDRInt {0} + fDRInt {1} := by
    exact_mod_cast hbad
  exact absurd hbadZ (by decide)

/-- Historical `arXiv:2306.10835v1` note (already fixed in `arXiv:2306.10835v3`, Eq. (19)):
on `Fin 2` with static lines `Lbar = ∅` and positive line currents `I = ![5, 1]`, the earlier
`v1` expression `S ↦ ∑ e ∈ (Lbar ∪ S) ∪ Finset.univ, (-I e)` is constant across all switch
subsets `S`, whereas omitting `∪ Finset.univ` (as in `v3` Eq. (19)) strictly distinguishes
`{0}` from `{1}`. -/
theorem exists_counterexample_wm_objective_constant :
    ∃ (Lbar : Finset (Fin 2)) (I : Fin 2 → ℝ),
      (∀ e : Fin 2, 0 < I e) ∧
      let fWMLiteral : Finset (Fin 2) → ℝ := fun S ↦ ∑ e ∈ (Lbar ∪ S) ∪ Finset.univ, (-I e)
      let fWMRepaired : Finset (Fin 2) → ℝ := fun S ↦ ∑ e ∈ Lbar ∪ S, (-I e)
      (∀ S₁ S₂ : Finset (Fin 2), fWMLiteral S₁ = fWMLiteral S₂) ∧
      fWMRepaired ({0} : Finset (Fin 2)) < fWMRepaired ({1} : Finset (Fin 2)) := by
  refine ⟨∅, ![5, 1], fun e ↦ by fin_cases e <;> norm_num, ?_, ?_⟩
  · intro S₁ S₂
    simp
  · simp

end PowerSystemCounterexamples

end Papers.arxiv_2306_10835

end
