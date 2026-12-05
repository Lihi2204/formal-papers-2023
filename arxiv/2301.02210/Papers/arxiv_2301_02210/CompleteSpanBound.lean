module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kann and Michelle Feng, "A Repulsive
   Bounded-Confidence Model of Opinion Dynamics in Polarized Communities", arXiv:2301.02210 (v1),
   https://arxiv.org/abs/2301.02210v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2301_02210.Defs
public import Papers.arxiv_2301_02210.SpreadMetrics
public import Papers.arxiv_2301_02210.StepAveraging
public import Papers.arxiv_2301_02210.StepComparison
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Global Opinion-Span Bound on Complete Repulsive Networks

This module establishes the global `(n - 1) * c` opinion-span upper bound for the distance-scaled
repulsive model on `SignedOpinionNetwork.completeRepulsive V` (`arXiv:2301.02210v1`, Section 4,
supporting Theorem `thm:width` at `ex_article.tex:427–449`).

## Main declarations

- `Papers.arxiv_2301_02210.NoGapGt`: the no-gap predicate `NoGapGt c x`, asserting that whenever
  opinions lie on both sides of `[M, M + c]`, at least one opinion falls in `(M, M + c]`.
- `Papers.arxiv_2301_02210.noGapGt_of_forall_abs_sub_lt`: initial profiles with pairwise gaps
  `< c` satisfy `NoGapGt c x`.
- `Papers.arxiv_2301_02210.opinionSpan_le_of_noGapGt`: any profile satisfying `NoGapGt c x` on a
  finite nonempty vertex set has `opinionSpan x ≤ (|V| - 1) * c`.
- `Papers.arxiv_2301_02210.inf'_sub_sup'_le_of_noGapGt`: gap bound `≤ c` across any ordered
  bipartition `(R, S)` of `V` under `NoGapGt c x`.
- `Papers.arxiv_2301_02210.noGapGt_repulsiveStep_completeRepulsive`: one-step preservation of
  `NoGapGt c x` under `repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c`.
- `Papers.arxiv_2301_02210.completeRepulsive_trajectory_opinionSpan_le`: all-time span bound
  `opinionSpan (x t) ≤ (|V| - 1) * c` from `∀ i j, |x₀ i - x₀ j| < c`.

## Formalization Notes

None; the consecutive-gap lemma (`lemma:gapwidth`, `StepComparison.lean`) is extended across tied
opinions and exact distance-`c` steps to yield step-by-step preservation of `NoGapGt c`.
-/

public section

namespace Papers.arxiv_2301_02210

/-! ### Helper formulas on `SignedOpinionNetwork.completeRepulsive` -/

section CompleteRepulsiveHelpers

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Specialized step-averaging formula on `SignedOpinionNetwork.completeRepulsive V` for
`0 < c`. -/
theorem repulsiveStep_completeRepulsive_eq_average {c : ℝ} (hc : 0 < c) (x : V → ℝ) (i : V) :
    repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x i =
      (x i +
        ∑ k ∈ upperRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i, (x k - c) +
        ∑ k ∈ lowerRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i, (x k + c)) /
        (1 + ((upperRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i).card : ℝ) +
          ((lowerRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i).card : ℝ)) := by
  rw [repulsiveStep_eq_average _ hc x i, posNeighbors_completeRepulsive hc]
  simp

/-- Any node `k` in `upperRepNeighbors` on `completeRepulsive V` satisfies
`x i ≤ x k < x i + c`. -/
theorem mem_upperRep_completeRepulsive_bounds {c : ℝ} (hc : 0 < c) {x : V → ℝ} {i k : V}
    (hk : k ∈ upperRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i) :
    x i ≤ x k ∧ x k < x i + c := by
  rw [mem_upperRepNeighbors_completeRepulsive_iff] at hk
  rcases hk with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Any node `k` in `lowerRepNeighbors` on `completeRepulsive V` satisfies
`x i - c < x k ≤ x i`. -/
theorem mem_lowerRep_completeRepulsive_bounds {c : ℝ} (hc : 0 < c) {x : V → ℝ} {i k : V}
    (hk : k ∈ lowerRepNeighbors (SignedOpinionNetwork.completeRepulsive V) c x i) :
    x i - c < x k ∧ x k ≤ x i := by
  rw [mem_lowerRepNeighbors_completeRepulsive_iff] at hk
  rcases hk with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩

end CompleteRepulsiveHelpers

/-! ### No-gap predicate and span consequences -/

section NoGapPredicate

/-- `NoGapGt c x` holds if there is no empty gap of width `c` separating two nonempty parts of
the opinion profile `x`: whenever `∃ i, x i ≤ M` and `∃ j, M + c < x j`, some `k` satisfies
`M < x k ≤ M + c`. -/
def NoGapGt {V : Type*} (c : ℝ) (x : V → ℝ) : Prop :=
  ∀ M : ℝ, (∃ i : V, x i ≤ M) → (∃ j : V, M + c < x j) → ∃ k : V, M < x k ∧ x k ≤ M + c

/-- Definitional expansion of `NoGapGt`. -/
theorem noGapGt_def {V : Type*} (c : ℝ) (x : V → ℝ) :
    NoGapGt c x =
      (∀ M : ℝ, (∃ i : V, x i ≤ M) → (∃ j : V, M + c < x j) →
        ∃ k : V, M < x k ∧ x k ≤ M + c) := by
  unfold NoGapGt
  rfl

/-- Equivalence form of `NoGapGt`. -/
theorem noGapGt_iff {V : Type*} {c : ℝ} {x : V → ℝ} :
    NoGapGt c x ↔
      ∀ M : ℝ, (∃ i : V, x i ≤ M) → (∃ j : V, M + c < x j) →
        ∃ k : V, M < x k ∧ x k ≤ M + c := by
  rw [noGapGt_def]

/-- Pairwise closeness `∀ i j, |x i - x j| < c` on a nonempty type implies `0 < c`. -/
theorem pos_of_forall_abs_sub_lt {V : Type*} [Nonempty V] {c : ℝ} {x : V → ℝ}
    (h : ∀ i j : V, |x i - x j| < c) : 0 < c := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h0 := h v₀ v₀
  simpa using h0

/-- Any opinion profile whose pairwise distances are all strictly less than `c` satisfies
`NoGapGt c x`. -/
theorem noGapGt_of_forall_abs_sub_lt {V : Type*} {c : ℝ} {x : V → ℝ}
    (h : ∀ i j : V, |x i - x j| < c) : NoGapGt c x := by
  rw [noGapGt_iff]
  intro M ⟨i, hi⟩ ⟨j, hj⟩
  have hji : x j - x i < c := (le_abs_self _).trans_lt (h j i)
  exfalso
  linarith

/-- If `0 < c` and `NoGapGt c x` holds on a finite nonempty vertex set `V`, then the total opinion
span is at most `(|V| - 1) * c`. -/
theorem opinionSpan_le_of_noGapGt {V : Type*} [Fintype V] [Nonempty V] {c : ℝ} (hc : 0 < c)
    {x : V → ℝ} (hgap : NoGapGt c x) :
    opinionSpan x ≤ ((Fintype.card V : ℝ) - 1) * c := by
  classical
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  have ha_min : ∀ k : V, x a ≤ x k := fun k ↦
    ha.symm.le.trans (Finset.inf'_le x (Finset.mem_univ k))
  have hb_max : ∀ k : V, x k ≤ x b := fun k ↦
    (Finset.le_sup' x (Finset.mem_univ k)).trans_eq hb
  let B : ℕ → Finset V := fun t ↦ Finset.univ.filter (fun i ↦ x i ≤ x a + (t : ℝ) * c)
  have hB_mono : ∀ t : ℕ, B t ⊆ B (t + 1) := fun t i hi ↦ by
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, hi.2.trans ?_⟩
    push_cast
    linarith
  have ha_mem : a ∈ B 0 := by
    simp [B]
  have hcard_or : ∀ t : ℕ, b ∈ B t ∨ t + 1 ≤ (B t).card := by
    intro t
    induction t with
    | zero =>
      exact Or.inr (Finset.card_pos.mpr ⟨a, ha_mem⟩)
    | succ t ih =>
      by_cases hb_mem : b ∈ B (t + 1)
      · exact Or.inl hb_mem
      · rcases ih with hbt | hcard
        · exact (hb_mem (hB_mono t hbt)).elim
        · rw [Finset.mem_filter, not_and, not_le] at hb_mem
          have hgt : x a + (t : ℝ) * c + c < x b := by
            have hb' := hb_mem (Finset.mem_univ b)
            push_cast at hb'
            linarith
          have ha_le : x a ≤ x a + (t : ℝ) * c := by
            have ht0 : (0 : ℝ) ≤ (t : ℝ) * c := mul_nonneg (Nat.cast_nonneg t) hc.le
            linarith
          obtain ⟨k, hk1, hk2⟩ :=
            noGapGt_iff.mp hgap (x a + (t : ℝ) * c) ⟨a, ha_le⟩ ⟨b, hgt⟩
          have hk_nmem : k ∉ B t := by
            rw [Finset.mem_filter, not_and, not_le]
            exact fun _ ↦ hk1
          have hk_mem : k ∈ B (t + 1) := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ k, ?_⟩
            push_cast
            linarith
          have hssub : B t ⊂ B (t + 1) := Finset.ssubset_iff_subset_ne.mpr
            ⟨hB_mono t, fun heq ↦ hk_nmem (heq ▸ hk_mem)⟩
          have hlt := Finset.card_lt_card hssub
          exact Or.inr (by omega)
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hb_in : b ∈ B (Fintype.card V - 1) := by
    by_contra hb_nmem
    have hcard : Fintype.card V - 1 + 1 ≤ (B (Fintype.card V - 1)).card :=
      (hcard_or (Fintype.card V - 1)).resolve_left hb_nmem
    have hssub : B (Fintype.card V - 1) ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun heq ↦ hb_nmem (heq ▸ Finset.mem_univ b)⟩
    have hlt := Finset.card_lt_card hssub
    rw [Finset.card_univ] at hlt
    omega
  have hxb : x b ≤ x a + ((Fintype.card V - 1 : ℕ) : ℝ) * c := (Finset.mem_filter.mp hb_in).2
  have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  rw [opinionSpan_def, ha, hb]
  rw [hcast] at hxb
  linarith

/-- Under `NoGapGt c x`, any ordered bipartition `(R, S)` of `V` has inter-part gap at most `c`.
-/
theorem inf'_sub_sup'_le_of_noGapGt {V : Type*} [Fintype V] [DecidableEq V] {c : ℝ} {x : V → ℝ}
    {R S : Finset V} (hR : R.Nonempty) (hS : S.Nonempty) (huniv : R ∪ S = Finset.univ)
    (hsep : ∀ r ∈ R, ∀ s ∈ S, x r < x s) (hgap : NoGapGt c x) :
    S.inf' hS x - R.sup' hR x ≤ c := by
  by_contra! hgt
  let M : ℝ := R.sup' hR x
  have ⟨r₀, hr₀⟩ := hR
  have ⟨s₀, hs₀⟩ := hS
  have hr₀_le : x r₀ ≤ M := Finset.le_sup' x hr₀
  have hs₀_gt : M + c < x s₀ := lt_of_lt_of_le (by linarith) (Finset.inf'_le x hs₀)
  obtain ⟨k, hk1, hk2⟩ := noGapGt_iff.mp hgap M ⟨r₀, hr₀_le⟩ ⟨s₀, hs₀_gt⟩
  have hk_univ : k ∈ R ∪ S := huniv ▸ Finset.mem_univ k
  rcases Finset.mem_union.mp hk_univ with hkR | hkS
  · exact absurd (Finset.le_sup' x hkR) (not_le.mpr hk1)
  · have hS_le : S.inf' hS x ≤ x k := Finset.inf'_le x hkS
    have hlt_RS := hsep r₀ hr₀ s₀ hs₀
    linarith

end NoGapPredicate

/-! ### One-step preservation of `NoGapGt` on `completeRepulsive V` -/

section OneStepPreservation

private def lexLt {V : Type*} [LinearOrder V] (x : V → ℝ) (u v : V) : Prop :=
  x u < x v ∨ (x u = x v ∧ u < v)

private theorem lexLt_iff_toLex {V : Type*} [LinearOrder V] (x : V → ℝ) (u v : V) :
    lexLt x u v ↔ (toLex (x u, u) : ℝ ×ₗ V) < toLex (x v, v) := by
  unfold lexLt
  rw [Prod.Lex.toLex_lt_toLex]

private theorem exists_adjacent_lex_split {V : Type*} [LinearOrder V] [Fintype V]
    (x : V → ℝ) {A B : Finset V} (hA : A.Nonempty) (hB : B.Nonempty) (hdisj : Disjoint A B)
    (huniv : A ∪ B = Finset.univ) :
    ∃ u v : V,
      lexLt x u v ∧
      (¬∃ k : V, lexLt x u k ∧ lexLt x k v) ∧
      ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) := by
  classical
  let f : V → ℝ ×ₗ V := fun w ↦ toLex (x w, w)
  have hf_lt : ∀ a b : V, lexLt x a b ↔ f a < f b := fun a b ↦ lexLt_iff_toLex x a b
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have := congrArg (fun z : ℝ ×ₗ V ↦ (ofLex z).2) hab
    exact this
  have hneV : (Finset.univ : Finset V).Nonempty := ⟨hA.choose, Finset.mem_univ _⟩
  obtain ⟨w₀, _, hw₀⟩ := Finset.exists_min_image Finset.univ f hneV
  have hsplit : ∀ (P Q : Finset V), w₀ ∈ P → Q.Nonempty → Disjoint P Q →
      (∀ z : V, z ∈ P ∨ z ∈ Q) →
      ∃ u v : V, lexLt x u v ∧ (¬∃ k : V, lexLt x u k ∧ lexLt x k v) ∧ u ∈ P ∧ v ∈ Q := by
    intro P Q hwP hQ hPQ hcov
    obtain ⟨v, hvQ, hv⟩ := Finset.exists_min_image Q f hQ
    have hne_wv : w₀ ≠ v := fun heq ↦ Finset.disjoint_left.mp hPQ hwP (heq ▸ hvQ)
    have hfwv : f w₀ < f v := lt_of_le_of_ne (hw₀ v (Finset.mem_univ v))
      (fun heq ↦ hne_wv (hf_inj heq))
    let S : Finset V := Finset.univ.filter (fun w ↦ f w < f v)
    have hS : S.Nonempty := ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hfwv⟩⟩
    obtain ⟨u, huS, hu⟩ := Finset.exists_max_image S f hS
    have hfu_lt : f u < f v := (Finset.mem_filter.mp huS).2
    have hnobet : ¬∃ k : V, lexLt x u k ∧ lexLt x k v := by
      rintro ⟨k, huk, hkv⟩
      rw [hf_lt] at huk hkv
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkv⟩
      exact absurd (hu k hkS) (not_le.mpr huk)
    have hu_nQ : u ∉ Q := fun huQ ↦ absurd (hv u huQ) (not_le.mpr hfu_lt)
    have huP : u ∈ P := (hcov u).resolve_right hu_nQ
    exact ⟨u, v, (hf_lt u v).mpr hfu_lt, hnobet, huP, hvQ⟩
  have hcov : ∀ z : V, z ∈ A ∨ z ∈ B := fun z ↦
    Finset.mem_union.mp (huniv ▸ Finset.mem_univ z)
  rcases hcov w₀ with hwA | hwB
  · obtain ⟨u, v, huv, hnobet, huA, hvB⟩ := hsplit A B hwA hB hdisj hcov
    exact ⟨u, v, huv, hnobet, Or.inl ⟨huA, hvB⟩⟩
  · obtain ⟨u, v, huv, hnobet, huB, hvA⟩ :=
      hsplit B A hwB hA hdisj.symm (fun z ↦ (hcov z).symm)
    exact ⟨u, v, huv, hnobet, Or.inr ⟨huB, hvA⟩⟩

private theorem noGapGt_step_case_eq_gap {V : Type*} [LinearOrder V] [Fintype V] {c : ℝ}
    (hc : 0 < c) {x : V → ℝ} {u v : V} (hlt : x u < x v) (heq : x v - x u = c)
    (hnobet : ¬∃ k : V, lexLt x u k ∧ lexLt x k v) :
    |repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x v -
      repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x u| ≤ c := by
  let G := SignedOpinionNetwork.completeRepulsive V
  have hUu_empty : upperRepNeighbors G c x u = ∅ := by
    ext k
    simp only [G, mem_upperRepNeighbors_completeRepulsive_iff, Finset.notMem_empty, iff_false]
    rintro (⟨huk, hlt_c⟩ | ⟨hk_eq, huk⟩)
    · exact hnobet ⟨k, Or.inl huk, Or.inl (by linarith)⟩
    · exact hnobet ⟨k, Or.inr ⟨hk_eq.symm, huk⟩, Or.inl (by linarith)⟩
  have hLv_empty : lowerRepNeighbors G c x v = ∅ := by
    ext k
    simp only [G, mem_lowerRepNeighbors_completeRepulsive_iff, Finset.notMem_empty, iff_false]
    rintro (⟨hkv, hlt_c⟩ | ⟨hk_eq, hkv⟩)
    · exact hnobet ⟨k, Or.inl (by linarith), Or.inl hkv⟩
    · exact hnobet ⟨k, Or.inl (by linarith), Or.inr ⟨hk_eq, hkv⟩⟩
  have hu_ge : x u ≤ repulsiveStep G c x u := by
    rw [repulsiveStep_completeRepulsive_eq_average hc, hUu_empty, Finset.sum_empty,
      Finset.card_empty]
    simp only [CharP.cast_eq_zero, add_zero]
    rw [le_div_iff₀ (by positivity)]
    have hL := Finset.sum_le_sum (s := lowerRepNeighbors G c x u) (f := fun _ ↦ x u)
      (g := fun k ↦ x k + c)
      fun k hk ↦ by linarith [(mem_lowerRep_completeRepulsive_bounds hc hk).1]
    simp only [Finset.sum_const, nsmul_eq_mul] at hL
    linarith
  have hu_le : repulsiveStep G c x u ≤ x v := by
    rw [repulsiveStep_completeRepulsive_eq_average hc, hUu_empty, Finset.sum_empty,
      Finset.card_empty]
    simp only [CharP.cast_eq_zero, add_zero]
    rw [div_le_iff₀ (by positivity)]
    have hL := Finset.sum_le_sum (s := lowerRepNeighbors G c x u) (f := fun k ↦ x k + c)
      (g := fun _ ↦ x v) fun k hk ↦ by linarith [(mem_lowerRep_completeRepulsive_bounds hc hk).2]
    simp only [Finset.sum_const, nsmul_eq_mul] at hL
    linarith
  have hv_ge : x u ≤ repulsiveStep G c x v := by
    rw [repulsiveStep_completeRepulsive_eq_average hc, hLv_empty, Finset.sum_empty,
      Finset.card_empty]
    simp only [CharP.cast_eq_zero, add_zero]
    rw [le_div_iff₀ (by positivity)]
    have hU := Finset.sum_le_sum (s := upperRepNeighbors G c x v) (f := fun _ ↦ x u)
      (g := fun k ↦ x k - c)
      fun k hk ↦ by linarith [(mem_upperRep_completeRepulsive_bounds hc hk).1]
    simp only [Finset.sum_const, nsmul_eq_mul] at hU
    linarith
  have hv_le : repulsiveStep G c x v ≤ x v := by
    rw [repulsiveStep_completeRepulsive_eq_average hc, hLv_empty, Finset.sum_empty,
      Finset.card_empty]
    simp only [CharP.cast_eq_zero, add_zero]
    rw [div_le_iff₀ (by positivity)]
    have hU := Finset.sum_le_sum (s := upperRepNeighbors G c x v) (f := fun k ↦ x k - c)
      (g := fun _ ↦ x v)
      fun k hk ↦ by linarith [(mem_upperRep_completeRepulsive_bounds hc hk).2]
    simp only [Finset.sum_const, nsmul_eq_mul] at hU
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private theorem noGapGt_step_case_eq_opinion {V : Type*} [LinearOrder V] [Fintype V] {c : ℝ}
    (hc : 0 < c) {x : V → ℝ} {u v : V} (heq : x u = x v) (huv : u < v)
    (hnobet : ¬∃ k : V, lexLt x u k ∧ lexLt x k v) :
    |repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x v -
      repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x u| ≤ c := by
  let G := SignedOpinionNetwork.completeRepulsive V
  let U := upperRepNeighbors G c x v
  let L := lowerRepNeighbors G c x u
  have hv_nmem : v ∉ U := by
    simp only [U, G, mem_upperRepNeighbors_completeRepulsive_iff]
    rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact lt_irrefl _ h
  have hu_nmem : u ∉ L := by
    simp only [L, G, mem_lowerRepNeighbors_completeRepulsive_iff]
    rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact lt_irrefl _ h
  have hUu_eq : upperRepNeighbors G c x u = insert v U := by
    ext k
    simp only [U, G, Finset.mem_insert, mem_upperRepNeighbors_completeRepulsive_iff]
    constructor
    · rintro (⟨huk, hlt⟩ | ⟨hk_eq, huk⟩)
      · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      · by_cases hkv : k = v
        · exact Or.inl hkv
        · refine Or.inr (Or.inr ⟨by linarith, ?_⟩)
          by_contra! hle
          exact hnobet ⟨k, Or.inr ⟨hk_eq.symm, huk⟩, Or.inr ⟨by linarith, lt_of_le_of_ne hle hkv⟩⟩
    · rintro (rfl | (⟨hvk, hlt⟩ | ⟨hk_eq, hvk⟩))
      · exact Or.inr ⟨heq.symm, huv⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, huv.trans hvk⟩
  have hLv_eq : lowerRepNeighbors G c x v = insert u L := by
    ext k
    simp only [L, G, Finset.mem_insert, mem_lowerRepNeighbors_completeRepulsive_iff]
    constructor
    · rintro (⟨hkv, hlt⟩ | ⟨hk_eq, hkv⟩)
      · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      · by_cases hku : k = u
        · exact Or.inl hku
        · refine Or.inr (Or.inr ⟨by linarith, ?_⟩)
          by_contra! hle
          exact hnobet ⟨k, Or.inr ⟨by linarith, lt_of_le_of_ne hle (Ne.symm hku)⟩,
            Or.inr ⟨hk_eq, hkv⟩⟩
    · rintro (rfl | (⟨hku, hlt⟩ | ⟨hk_eq, hku⟩))
      · exact Or.inr ⟨heq, huv⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, hku.trans huv⟩
  let D : ℝ := 2 + (U.card : ℝ) + (L.card : ℝ)
  have hD_ge : 2 ≤ D := by
    have hU0 : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
    have hL0 : (0 : ℝ) ≤ (L.card : ℝ) := Nat.cast_nonneg _
    dsimp only [D]
    linarith
  have hv_step : repulsiveStep G c x v =
      (x v + ∑ k ∈ U, (x k - c) + (x u + c) + ∑ k ∈ L, (x k + c)) / D := by
    rw [repulsiveStep_completeRepulsive_eq_average hc, hLv_eq,
      Finset.card_insert_of_notMem hu_nmem, Finset.sum_insert hu_nmem]
    simp only [Nat.cast_add, Nat.cast_one]
    exact congr_arg₂ (· / ·) (by ring) (by dsimp only [D]; ring)
  have hu_step : repulsiveStep G c x u =
      (x u + (x v - c) + ∑ k ∈ U, (x k - c) + ∑ k ∈ L, (x k + c)) / D := by
    rw [repulsiveStep_completeRepulsive_eq_average hc, hUu_eq,
      Finset.card_insert_of_notMem hv_nmem, Finset.sum_insert hv_nmem]
    simp only [Nat.cast_add, Nat.cast_one]
    exact congr_arg₂ (· / ·) (by ring) (by dsimp only [D]; ring)
  have hdiff : repulsiveStep G c x v - repulsiveStep G c x u = 2 * c / D := by
    rw [hv_step, hu_step, div_sub_div_same]
    congr 1
    ring
  rw [hdiff, abs_of_pos (div_pos (by linarith) (by linarith)), div_le_iff₀ (by linarith)]
  nlinarith

/-- On `SignedOpinionNetwork.completeRepulsive V` with `0 < c`, one step of `repulsiveStep`
preserves `NoGapGt c`. -/
theorem noGapGt_repulsiveStep_completeRepulsive {V : Type*} [LinearOrder V] [Fintype V]
    {c : ℝ} (hc : 0 < c) {x : V → ℝ} (hgap : NoGapGt c x) :
    NoGapGt c (repulsiveStep (SignedOpinionNetwork.completeRepulsive V) c x) := by
  classical
  let G := SignedOpinionNetwork.completeRepulsive V
  let x' := repulsiveStep G c x
  by_contra hnot
  rw [noGapGt_iff] at hnot
  push Not at hnot
  obtain ⟨M, ⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩, hnone⟩ := hnot
  let A : Finset V := Finset.univ.filter (fun i ↦ x' i ≤ M)
  let B : Finset V := Finset.univ.filter (fun j ↦ M + c < x' j)
  have hA : A.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hB : B.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun k hkA hkB ↦ by
    have hk1 := (Finset.mem_filter.mp hkA).2
    have hk2 := (Finset.mem_filter.mp hkB).2
    linarith
  have huniv : A ∪ B = Finset.univ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
    by_cases hk : x' k ≤ M
    · exact Or.inl hk
    · exact Or.inr (hnone k (lt_of_not_ge hk))
  obtain ⟨u, v, huv, hnobet, hmem⟩ := exists_adjacent_lex_split x hA hB hdisj huniv
  have hgap_gt : c < |x' v - x' u| := by
    rcases hmem with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
    · have hu_le := (Finset.mem_filter.mp huA).2
      have hv_gt := (Finset.mem_filter.mp hvB).2
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · have hu_gt := (Finset.mem_filter.mp huB).2
      have hv_le := (Finset.mem_filter.mp hvA).2
      rw [abs_sub_comm]
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  have hxv_xu_le : x v - x u ≤ c := by
    by_contra! hgt
    obtain ⟨k, hk1, hk2⟩ :=
      noGapGt_iff.mp hgap (x u) ⟨u, le_rfl⟩ ⟨v, by linarith⟩
    exact hnobet ⟨k, Or.inl hk1, Or.inl (lt_of_le_of_lt hk2 (by linarith))⟩
  have hle_c : |x' v - x' u| ≤ c := by
    rcases huv with hlt | ⟨heq, huv_id⟩
    · rcases lt_or_eq_of_le hxv_xu_le with hclose | heq_c
      · refine completeRepulsive_step_gap_le hc hlt hclose ?_ ?_ ?_
        · rintro ⟨k, hk1, hk2⟩
          exact hnobet ⟨k, Or.inl hk1, Or.inl hk2⟩
        · intro k hk
          by_contra! hkv
          exact hnobet ⟨k, Or.inl (by linarith), Or.inr ⟨hk, hkv⟩⟩
        · intro k hk
          by_contra! huk
          exact hnobet ⟨k, Or.inr ⟨hk.symm, huk⟩, Or.inl (by linarith)⟩
      · exact noGapGt_step_case_eq_gap hc hlt heq_c hnobet
    · exact noGapGt_step_case_eq_opinion hc heq huv_id hnobet
  linarith

/-- All timesteps of the `completeRepulsive V` trajectory preserve `NoGapGt c` when `0 < c`. -/
theorem noGapGt_repulsiveTrajectory_completeRepulsive {V : Type*} [LinearOrder V] [Fintype V]
    {c : ℝ} (hc : 0 < c) {x₀ : V → ℝ} (hgap : NoGapGt c x₀) (t : ℕ) :
    NoGapGt c (repulsiveTrajectory (SignedOpinionNetwork.completeRepulsive V) c x₀ t) := by
  induction t with
  | zero => simpa using hgap
  | succ t ih =>
    rw [repulsiveTrajectory_succ]
    exact noGapGt_repulsiveStep_completeRepulsive hc ih

/-- On `SignedOpinionNetwork.completeRepulsive V`, if all initial pairwise distances satisfy
`|x₀ i - x₀ j| < c`, then `opinionSpan (x t) ≤ (|V| - 1) * c` for all `t : ℕ`. -/
theorem completeRepulsive_trajectory_opinionSpan_le {V : Type*} [LinearOrder V] [Fintype V]
    [Nonempty V] {c : ℝ} {x₀ : V → ℝ} (hinit : ∀ i j : V, |x₀ i - x₀ j| < c) (t : ℕ) :
    opinionSpan (repulsiveTrajectory (SignedOpinionNetwork.completeRepulsive V) c x₀ t) ≤
      ((Fintype.card V : ℝ) - 1) * c := by
  have hc : 0 < c := pos_of_forall_abs_sub_lt hinit
  have hgap : NoGapGt c (repulsiveTrajectory (SignedOpinionNetwork.completeRepulsive V) c x₀ t) :=
    noGapGt_repulsiveTrajectory_completeRepulsive hc (noGapGt_of_forall_abs_sub_lt hinit) t
  exact opinionSpan_le_of_noGapGt hc hgap

end OneStepPreservation

end Papers.arxiv_2301_02210
