module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, Rachel Yun Zhang, "A New
   Upper Bound on the Maximal Error Resilience of Interactive Error-Correcting Codes",
   arXiv:2305.04376, https://arxiv.org/abs/2305.04376. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2305_04376.Defs

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial and Concentration Preliminaries

This module proves the combinatorial and probabilistic building blocks of Gupta and Zhang
(`arXiv:2305.04376`, Section 3.2), reusing Mathlib's `SimpleGraph.Extremal.Turan` and
`hammingDist`, and CslibFrontier's `SimpleGraph.ramseyNumber` and finite-PMF Hoeffding
concentration (`Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul`).

## Main definitions

* `Papers.arxiv_2305_04376.closeGraph`: the graph on an indexed family of binary strings
  joining distinct indices whose Hamming distance is at most `(1 / 2 + ε) * ℓ`.
* `Papers.arxiv_2305_04376.causalXorEquiv`: the bijection `b ↦ xor (β b) b` induced by any
  strictly causal feedback function `β : (Fin B → Bool) → Fin B → Bool`.

## Main results

* `Papers.arxiv_2305_04376.exists_hammingDist_le_plotkin` (`lem:clique-dist-12`): Plotkin
  pairwise Hamming distance bound among `K ≥ 2` binary strings.
* `Papers.arxiv_2305_04376.exists_isNIndepSet_of_card_edgeFinset_lt_turan` (repaired
  `thm:turan`): Turán independent-set theorem with sharp lower bound `m * (m - 1) ≤ n`.
* `Papers.arxiv_2305_04376.card_close_pairs_ge` (repaired `cor:turan`): lower bound of
  `ε * K^2 / 2` close unordered pairs for `0 < ε ≤ 1 / 4` and `3 / ε ≤ K`.
* `Papers.arxiv_2305_04376.exists_isNIndepSet_of_triangles_lt` (repaired `thm:shearer`):
  triangle-supersaturation independent-set theorem proved unconditionally from Turán and
  Cauchy–Schwarz.
* `Papers.arxiv_2305_04376.card_close_triples_ge` (repaired `cor:shearer`): lower bound of
  `ε^3 * K^3 / 6` close unordered triples for `0 < ε ≤ 1 / 10` and `2 / ε^2 ≤ K`.
* `Papers.arxiv_2305_04376.ramsey_bound` (`thm:ramsey`): Ramsey upper bound via
  `SimpleGraph.ramseyNumber_succ_succ_le`.
* `Papers.arxiv_2305_04376.card_causal_hammingDist_gt_le_exp`: Hoeffding concentration bound
  for the Hamming distance between a uniform `b : Fin B → Bool` and a strictly causal response
  `β b`.
-/

public section

namespace Papers.arxiv_2305_04376

open Finset

/-! ### Lemma `lem:clique-dist-12`: Plotkin bound on binary strings -/

/-- Lemma `lem:clique-dist-12` (`arXiv:2305.04376`, main.tex:381): among any `K ≥ 2` binary
strings of length `ℓ`, there exist two distinct indices whose strings have Hamming distance
at most `(1 / 2 + 1 / (2 * (K - 1))) * ℓ`. -/
theorem exists_hammingDist_le_plotkin {ι : Type*} [Fintype ι] {ℓ : ℕ}
    (s : ι → Fin ℓ → Bool) (hK : 2 ≤ Fintype.card ι) :
    ∃ i j : ι, i ≠ j ∧
      (hammingDist (s i) (s j) : ℝ) ≤
        (1 / 2 + 1 / (2 * ((Fintype.card ι : ℝ) - 1))) * ℓ := by
  classical
  set K := Fintype.card ι
  have hK_real : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hsum_coord : ∀ t : Fin ℓ,
      (∑ i : ι, ∑ j : ι, if s i t ≠ s j t then (1 : ℝ) else 0) ≤ (K : ℝ) ^ 2 / 2 := by
    intro t
    set c : ℝ := (#{i : ι | s i t = false} : ℝ)
    set d : ℝ := (#{i : ι | s i t = true} : ℝ)
    have hcd : c + d = K := by
      have hdisj : Disjoint (univ.filter fun i : ι ↦ s i t = false)
          (univ.filter fun i : ι ↦ s i t = true) := by
        rw [Finset.disjoint_filter]
        intro i _ h1 h2
        rw [h1] at h2
        exact Bool.noConfusion h2
      have hunion : (univ.filter fun i : ι ↦ s i t = false) ∪
          (univ.filter fun i : ι ↦ s i t = true) = univ := by
        ext i
        simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
        cases s i t <;> simp
      have hnat : #{i : ι | s i t = false} + #{i : ι | s i t = true} = K := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, card_univ]
      dsimp only [c, d]
      exact_mod_cast hnat
    have heval : (∑ i : ι, ∑ j : ι, if s i t ≠ s j t then (1 : ℝ) else 0) = 2 * c * d := by
      have hinner : ∀ i : ι,
          (∑ j : ι, if s i t ≠ s j t then (1 : ℝ) else 0) =
            if s i t = false then d else c := by
        intro i
        cases hi : s i t
        · simp only [↓reduceIte, ne_eq]
          have hfilt : (∑ j : ι, if false ≠ s j t then (1 : ℝ) else 0) =
              (#{j : ι | s j t = true} : ℝ) := by
            rw [Finset.sum_boole]
            congr 2
            ext j
            simp only [mem_filter, mem_univ, true_and]
            cases s j t <;> decide
          simpa only [ne_eq] using hfilt
        · simp only [Bool.true_eq_false, ↓reduceIte, ne_eq]
          have hfilt : (∑ j : ι, if true ≠ s j t then (1 : ℝ) else 0) =
              (#{j : ι | s j t = false} : ℝ) := by
            rw [Finset.sum_boole]
            congr 2
            ext j
            simp only [mem_filter, mem_univ, true_and]
            cases s j t <;> decide
          simpa only [ne_eq] using hfilt
      simp_rw [hinner]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hcomp : #{i : ι | ¬ s i t = false} = #{i : ι | s i t = true} := by
        congr 1
        ext i
        simp only [mem_filter, mem_univ, true_and]
        cases s i t <;> decide
      rw [hcomp]
      dsimp only [c, d]
      ring
    rw [heval]
    nlinarith [sq_nonneg (c - d)]
  have hsum_total :
      (∑ i : ι, ∑ j : ι, (hammingDist (s i) (s j) : ℝ)) ≤ (K : ℝ) ^ 2 / 2 * ℓ := by
    have hhd : ∀ i j : ι, (hammingDist (s i) (s j) : ℝ) =
        ∑ t : Fin ℓ, if s i t ≠ s j t then (1 : ℝ) else 0 := by
      intro i j
      rw [hammingDist, Finset.sum_boole]
    simp_rw [hhd]
    have hinner_swap : ∀ i : ι,
        (∑ j : ι, ∑ t : Fin ℓ, if s i t ≠ s j t then (1 : ℝ) else 0) =
          ∑ t : Fin ℓ, ∑ j : ι, if s i t ≠ s j t then (1 : ℝ) else 0 := fun _ ↦ Finset.sum_comm
    have hrew : (∑ i : ι, ∑ j : ι, ∑ t : Fin ℓ, if s i t ≠ s j t then (1 : ℝ) else 0) =
        ∑ t : Fin ℓ, ∑ i : ι, ∑ j : ι, if s i t ≠ s j t then (1 : ℝ) else 0 := by
      simp_rw [hinner_swap]
      exact Finset.sum_comm
    rw [hrew]
    calc
      (∑ t : Fin ℓ, ∑ i : ι, ∑ j : ι, if s i t ≠ s j t then (1 : ℝ) else 0)
          ≤ ∑ _t : Fin ℓ, ((K : ℝ) ^ 2 / 2) := Finset.sum_le_sum fun t _ ↦ hsum_coord t
      _ = (K : ℝ) ^ 2 / 2 * ℓ := by
        rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  by_contra hno
  push Not at hno
  have hgt : (K : ℝ) ^ 2 / 2 * ℓ < ∑ i : ι, ∑ j : ι, (hammingDist (s i) (s j) : ℝ) := by
    have hpair : ∀ i : ι,
        ((K : ℝ) - 1) * ((1 / 2 + 1 / (2 * ((K : ℝ) - 1))) * ℓ) <
          ∑ j : ι, (hammingDist (s i) (s j) : ℝ) := by
      intro i
      have herase : (∑ j : ι, (hammingDist (s i) (s j) : ℝ)) =
          ∑ j ∈ univ.erase i, (hammingDist (s i) (s j) : ℝ) := by
        rw [← Finset.add_sum_erase _ _ (mem_univ i), hammingDist_self, Nat.cast_zero, zero_add]
      rw [herase]
      have hne_nonempty : (univ.erase i : Finset ι).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (mem_univ i), card_univ]
        omega
      have hlt := Finset.sum_lt_sum_of_nonempty hne_nonempty fun j hj ↦
        hno i j (Finset.ne_of_mem_erase hj).symm
      rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one] at hlt
      exact hlt
    have huniv_ne : (univ : Finset ι).Nonempty := by
      rw [← Finset.card_pos, card_univ]; omega
    have htot := Finset.sum_lt_sum_of_nonempty huniv_ne fun i _ ↦ hpair i
    rw [Finset.sum_const, card_univ, nsmul_eq_mul] at htot
    have halg : (K : ℝ) * (((K : ℝ) - 1) * ((1 / 2 + 1 / (2 * ((K : ℝ) - 1))) * ℓ)) =
        (K : ℝ) ^ 2 / 2 * ℓ := by
      field_simp
      ring
    linarith
  linarith

/-! ### Close-distance graph and Turán bounds (`thm:turan`, `cor:turan`) -/

/-- The simple graph on an indexed family `s : ι → Fin ℓ → Bool` in which distinct indices
`i ≠ j` are adjacent iff `hammingDist (s i) (s j) ≤ (1 / 2 + ε) * ℓ`. -/
def closeGraph {ι : Type*} {ℓ : ℕ} (s : ι → Fin ℓ → Bool) (ε : ℝ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ (hammingDist (s i) (s j) : ℝ) ≤ (1 / 2 + ε) * ℓ
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [hammingDist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Characterization of adjacency in `closeGraph`. -/
theorem closeGraph_adj {ι : Type*} {ℓ : ℕ} (s : ι → Fin ℓ → Bool) (ε : ℝ) {i j : ι} :
    (closeGraph s ε).Adj i j ↔ i ≠ j ∧ (hammingDist (s i) (s j) : ℝ) ≤ (1 / 2 + ε) * ℓ :=
  Iff.rfl

/-- By Plotkin's bound (`exists_hammingDist_le_plotkin`), `closeGraph s ε` has no independent
set of size `⌈1 / (2 * ε)⌉₊ + 1`. -/
theorem indepSetFree_closeGraph {ι : Type*} {ℓ : ℕ} (s : ι → Fin ℓ → Bool)
    {ε : ℝ} (hε : 0 < ε) :
    (closeGraph s ε).IndepSetFree (⌈1 / (2 * ε)⌉₊ + 1) := by
  intro t ht
  set r := ⌈1 / (2 * ε)⌉₊
  have hr_pos : 0 < r := Nat.ceil_pos.mpr (by positivity)
  have hr_ge : 1 / (2 * ε) ≤ (r : ℝ) := Nat.le_ceil _
  have hcard : Fintype.card t = r + 1 := by
    rw [Fintype.card_coe]
    exact ht.2
  have hcard_ge : 2 ≤ Fintype.card t := by omega
  obtain ⟨u, v, huv, hdist⟩ := exists_hammingDist_le_plotkin (fun x : t ↦ s x.1) hcard_ge
  have hu_ne_v : u.1 ≠ v.1 := fun heq ↦ huv (Subtype.ext heq)
  have hfrac : 1 / (2 * ((Fintype.card t : ℝ) - 1)) ≤ ε := by
    have hsub : (Fintype.card t : ℝ) - 1 = (r : ℝ) := by
      rw [hcard, Nat.cast_add, Nat.cast_one]; ring
    rw [hsub]
    have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hr_ge
    linarith
  have hle : (hammingDist (s u.1) (s v.1) : ℝ) ≤ (1 / 2 + ε) * ℓ := by
    have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    nlinarith
  exact ht.1 u.2 v.2 hu_ne_v ⟨hu_ne_v, hle⟩

/-- Exact Turán edge lower bound: if a simple graph `G` on `n` vertices has no independent set
of size `r + 1` (`r ≥ 1`), then `#G.edgeFinset ≥ n * (n - r) / (2 * r)`. Proved directly from
Mathlib's `SimpleGraph.CliqueFree.card_edgeFinset_le` and `SimpleGraph.mul_turanNumber_le`. -/
theorem card_edgeFinset_ge_of_indepSetFree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r)
    (hfree : G.IndepSetFree (r + 1)) :
    (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - r) / (2 * r) ≤ (G.edgeFinset.card : ℝ) := by
  classical
  set n := Fintype.card V
  have hcf : Gᶜ.CliqueFree (r + 1) := by
    intro s hs
    exact hfree s ((SimpleGraph.isNClique_compl G).mp hs)
  have hturan : Gᶜ.edgeFinset.card ≤ SimpleGraph.turanNumber n r :=
    hcf.card_edgeFinset_le
  have hmul : 2 * r * SimpleGraph.turanNumber n r ≤ (r - 1) * n ^ 2 :=
    SimpleGraph.mul_turanNumber_le
  have hcompl_sum : G.edgeFinset.card + Gᶜ.edgeFinset.card = n.choose 2 := by
    have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rw [SimpleGraph.mem_edgeFinset] at he1 he2
      induction e using Sym2.ind with
      | _ u v =>
        exact (SimpleGraph.compl_adj G u v).mp he2 |>.2 he1
    have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
      ext e
      simp only [mem_union, SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, SimpleGraph.compl_adj]
        by_cases huv : u = v
        · subst huv; simp
        · by_cases hadj : G.Adj u v <;> simp [huv, hadj]
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  have hchoose2 : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hnat : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    cases hn_eq : n with
    | zero => simp
    | succ k =>
      rw [hn_eq, Nat.add_sub_cancel] at hnat
      have hcast : (2 : ℝ) * ((k + 1).choose 2 : ℝ) = ((k + 1 : ℕ) : ℝ) * ((k : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast ⊢
      linarith
  have hmulR : (2 : ℝ) * r * (Gᶜ.edgeFinset.card : ℝ) ≤ ((r : ℝ) - 1) * (n : ℝ) ^ 2 := by
    have h1 : 2 * r * Gᶜ.edgeFinset.card ≤ (r - 1) * n ^ 2 :=
      (Nat.mul_le_mul_left (2 * r) hturan).trans hmul
    have h1R : ((2 * r * Gᶜ.edgeFinset.card : ℕ) : ℝ) ≤ (((r - 1) * n ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr h1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Nat.cast_sub hr, Nat.cast_one] at h1R
    exact h1R
  have hsumR : (G.edgeFinset.card : ℝ) + (Gᶜ.edgeFinset.card : ℝ) = (n.choose 2 : ℝ) := by
    exact_mod_cast hcompl_sum
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Theorem `thm:turan` (`arXiv:2305.04376`, main.tex:407 — repaired with the sharp lower bound
`m * (m - 1) ≤ Fintype.card V`): any graph on `n ≥ m * (m - 1)` vertices with strictly fewer
than `n^2 / (2 * m)` edges has an independent set of size `m`. -/
theorem exists_isNIndepSet_of_card_edgeFinset_lt_turan {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hm : 1 ≤ m)
    (hn : m * (m - 1) ≤ Fintype.card V)
    (hedge : (G.edgeFinset.card : ℝ) < (Fintype.card V : ℝ) ^ 2 / (2 * m)) :
    ∃ s : Finset V, G.IsNIndepSet m s := by
  classical
  by_cases hm1 : m = 1
  · subst hm1
    have hnpos : 0 < Fintype.card V := by
      by_contra h0
      have hcard0 : Fintype.card V = 0 := by omega
      simp only [hcard0, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div] at hedge
      have : (0 : ℝ) ≤ G.edgeFinset.card := Nat.cast_nonneg _
      linarith
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hnpos
    exact ⟨{v}, by simp [SimpleGraph.isNIndepSet_iff]⟩
  · by_contra hno
    have hfree : G.IndepSetFree ((m - 1) + 1) := by
      have hm_eq : m - 1 + 1 = m := by omega
      rw [hm_eq]
      intro s hs
      exact hno ⟨s, hs⟩
    have hr : 1 ≤ m - 1 := by omega
    have hge := card_edgeFinset_ge_of_indepSetFree G hr hfree
    set n := Fintype.card V
    have hlt : (n : ℝ) * ((n : ℝ) - (m - 1 : ℕ)) / (2 * (m - 1 : ℕ)) <
        (n : ℝ) ^ 2 / (2 * m) := lt_of_le_of_lt hge hedge
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hmr_pos : (0 : ℝ) < (m - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hmr_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
    rw [hmr_eq] at hlt hmr_pos
    have hcross : (n : ℝ) * ((n : ℝ) - ((m : ℝ) - 1)) * (2 * m) <
        (n : ℝ) ^ 2 * (2 * ((m : ℝ) - 1)) := by
      have h1 := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((m : ℝ) - 1))
        (by positivity : (0 : ℝ) < 2 * m)).mp hlt
      linarith
    have hn_pos : (0 : ℝ) < n := by
      have : 0 < m * (m - 1) := Nat.mul_pos (by omega) (by omega)
      exact Nat.cast_pos.mpr (lt_of_lt_of_le this hn)
    have hnR : (m : ℝ) * ((m : ℝ) - 1) ≤ (n : ℝ) := by
      have hcast : ((m * (m - 1) : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one] at hcast
      exact hcast
    nlinarith

/-- Corollary `cor:turan` (`arXiv:2305.04376`, main.tex:411 — repaired with `3 / ε ≤ K`):
for `0 < ε ≤ 1 / 4` and any `K ≥ 3 / ε` binary strings of length `ℓ`, at least `ε * K^2 / 2`
unordered pairs of distinct indices have Hamming distance at most `(1 / 2 + ε) * ℓ`. -/
theorem card_close_pairs_ge {ι : Type*} [Fintype ι] {ℓ : ℕ}
    (s : ι → Fin ℓ → Bool) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hK : 3 / ε ≤ (Fintype.card ι : ℝ))
    [DecidableRel (closeGraph s ε).Adj] :
    ε * (Fintype.card ι : ℝ) ^ 2 / 2 ≤ ((closeGraph s ε).edgeFinset.card : ℝ) := by
  set r := ⌈1 / (2 * ε)⌉₊
  have hr_pos : 1 ≤ r := Nat.ceil_pos.mpr (by positivity)
  have hfree : (closeGraph s ε).IndepSetFree (r + 1) := indepSetFree_closeGraph s hε0
  have hge := card_edgeFinset_ge_of_indepSetFree (closeGraph s ε) hr_pos hfree
  have hr_lt : (r : ℝ) < 1 / (2 * ε) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hr_le : (r : ℝ) ≤ 3 / (4 * ε) := by
    have : 1 ≤ 1 / (4 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have : 1 / (2 * ε) + 1 ≤ 3 / (4 * ε) := by
      have h1 : 1 / (2 * ε) + 1 / (4 * ε) = 3 / (4 * ε) := by field_simp; ring
      linarith
    linarith
  have hr_posR : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  set K : ℝ := (Fintype.card ι : ℝ)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hstep1 : ε * K ^ 2 / 2 ≤ K * (K - r) / (2 * r) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1 : (r : ℝ) ≤ K / 4 := by
      have h34 : 3 / (4 * ε) = (3 / ε) / 4 := by field_simp
      linarith
    have h2 : ε * (r : ℝ) ≤ 3 / 4 := by
      have hrε : (r : ℝ) * (4 * ε) ≤ 3 := (le_div_iff₀ (by positivity)).mp hr_le
      linarith
    nlinarith
  exact hstep1.trans hge

/-! ### Triangle supersaturation (`thm:shearer`, `cor:shearer` repaired) -/

/-- Double-counting identity for triangles: `3 * #(G.cliqueFinset 3)` equals the sum over all
vertices `v` of the number of edges inside the neighborhood of `v`. -/
theorem three_mul_card_triangles_eq_sum_neighbor_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    3 * (G.cliqueFinset 3).card =
      ∑ v : V, ((G.induce (G.neighborFinset v : Set V)).edgeFinset).card := by
  classical
  have hstep : ∀ v : V,
      ((G.induce (G.neighborFinset v : Set V)).edgeFinset).card =
        ((G.cliqueFinset 3).filter fun t ↦ v ∈ t).card := by
    intro v
    refine Finset.card_bij
      (fun e _ ↦ insert v (e.toFinset.map (Function.Embedding.subtype _))) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      rw [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff]
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a.1 b.1 := he
        have ha : G.Adj v a.1 := (SimpleGraph.mem_neighborFinset G v a.1).mp a.2
        have hb : G.Adj v b.1 := (SimpleGraph.mem_neighborFinset G v b.1).mp b.2
        have hne_ab : a.1 ≠ b.1 := G.ne_of_adj hab
        have hne_va : v ≠ a.1 := G.ne_of_adj ha
        have hne_vb : v ≠ b.1 := G.ne_of_adj hb
        have hset : insert v ((s(a, b) : Sym2 _).toFinset.map (Function.Embedding.subtype _)) =
            ({v, a.1, b.1} : Finset V) := by
          ext x
          simp only [mem_insert, mem_map, Sym2.mem_toFinset, Sym2.mem_iff,
            Function.Embedding.coe_subtype, Subtype.exists, mem_singleton]
          constructor
          · rintro (rfl | ⟨y, hy, rfl | rfl, rfl⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr ⟨a.1, a.2, Or.inl rfl, rfl⟩
            · exact Or.inr ⟨b.1, b.2, Or.inr rfl, rfl⟩
        rw [hset]
        refine ⟨⟨?_, ?_⟩, by simp⟩
        · intro x hx y hy hxy
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact (hxy rfl).elim
          · exact ha
          · exact hb
          · exact ha.symm
          · exact (hxy rfl).elim
          · exact hab
          · exact hb.symm
          · exact hab.symm
          · exact (hxy rfl).elim
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hne_ab]
          · simp [hne_va, hne_vb]
    · intro e₁ he₁ e₂ he₂ hEq
      rw [SimpleGraph.mem_edgeFinset] at he₁ he₂
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          have hv1 : v ∉ (s(a₁, b₁) : Sym2 _).toFinset.map (Function.Embedding.subtype _) := by
            simp only [mem_map, Sym2.mem_toFinset, Sym2.mem_iff, Function.Embedding.coe_subtype,
              Subtype.exists, not_exists]
            rintro x hx ⟨_, rfl⟩
            exact G.loopless.irrefl x ((SimpleGraph.mem_neighborFinset G x x).mp hx)
          have hv2 : v ∉ (s(a₂, b₂) : Sym2 _).toFinset.map (Function.Embedding.subtype _) := by
            simp only [mem_map, Sym2.mem_toFinset, Sym2.mem_iff, Function.Embedding.coe_subtype,
              Subtype.exists, not_exists]
            rintro x hx ⟨_, rfl⟩
            exact G.loopless.irrefl x ((SimpleGraph.mem_neighborFinset G x x).mp hx)
          have herase := congrArg (fun s ↦ s.erase v) hEq
          rw [Finset.erase_insert hv1, Finset.erase_insert hv2] at herase
          have hmem : ∀ z : G.neighborFinset v, z ∈ s(a₁, b₁) ↔ z ∈ s(a₂, b₂) := by
            intro z
            have h1 : z.1 ∈ (s(a₁, b₁) : Sym2 _).toFinset.map (Function.Embedding.subtype _) ↔
                z.1 ∈ (s(a₂, b₂) : Sym2 _).toFinset.map (Function.Embedding.subtype _) := by
              rw [herase]
            simp only [mem_map, Sym2.mem_toFinset, Function.Embedding.coe_subtype,
              Subtype.exists, exists_and_right, exists_eq_right] at h1
            exact ⟨fun h ↦ (h1.mp ⟨z.2, h⟩).2, fun h ↦ (h1.mpr ⟨z.2, h⟩).2⟩
          have hseteq : (s(a₁, b₁) : Sym2 _).toFinset = (s(a₂, b₂) : Sym2 _).toFinset := by
            ext z; simpa only [Sym2.mem_toFinset] using hmem z
          have hsub1 : a₁ ∈ s(a₂, b₂) := (hmem a₁).mp (Sym2.mem_mk_left _ _)
          have hsub2 : b₁ ∈ s(a₂, b₂) := (hmem b₁).mp (Sym2.mem_mk_right _ _)
          have hne1 : a₁ ≠ b₁ := fun h ↦ G.ne_of_adj he₁ (congrArg Subtype.val h)
          rw [Sym2.mem_iff] at hsub1 hsub2
          rcases hsub1 with rfl | rfl <;> rcases hsub2 with rfl | rfl
          · exact (hne1 rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (hne1 rfl).elim
    · intro t ht
      rw [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff] at ht
      rcases ht with ⟨htcl, hvt⟩
      have hcard_erase : (t.erase v).card = 2 := by
        rw [Finset.card_erase_of_mem hvt, htcl.2]
      obtain ⟨a, b, hab_ne, hpair⟩ := Finset.card_eq_two.mp hcard_erase
      have ha_mem : a ∈ t := Finset.mem_of_mem_erase (by rw [hpair]; simp)
      have hb_mem : b ∈ t := Finset.mem_of_mem_erase (by rw [hpair]; simp)
      have hva_ne : v ≠ a := (Finset.ne_of_mem_erase (by rw [hpair]; simp)).symm
      have hvb_ne : v ≠ b := (Finset.ne_of_mem_erase (by rw [hpair]; simp)).symm
      have ha_nb : a ∈ G.neighborFinset v :=
        (SimpleGraph.mem_neighborFinset G v a).mpr (htcl.1 hvt ha_mem hva_ne)
      have hb_nb : b ∈ G.neighborFinset v :=
        (SimpleGraph.mem_neighborFinset G v b).mpr (htcl.1 hvt hb_mem hvb_ne)
      refine ⟨s(⟨a, ha_nb⟩, ⟨b, hb_nb⟩), ?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset]
        exact htcl.1 ha_mem hb_mem hab_ne
      · ext x
        simp only [mem_insert, mem_map, Sym2.mem_toFinset, Sym2.mem_iff,
          Function.Embedding.coe_subtype, Subtype.exists]
        constructor
        · rintro (rfl | ⟨y, hy, h | h, rfl⟩)
          · exact hvt
          · have : y = a := congrArg Subtype.val h
            subst this; exact ha_mem
          · have : y = b := congrArg Subtype.val h
            subst this; exact hb_mem
        · intro hx
          by_cases hxv : x = v
          · exact Or.inl hxv
          · have hxe : x ∈ t.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
            rw [hpair, mem_insert, mem_singleton] at hxe
            rcases hxe with hxa | hxb
            · exact Or.inr ⟨a, ha_nb, Or.inl rfl, hxa.symm⟩
            · exact Or.inr ⟨b, hb_nb, Or.inr rfl, hxb.symm⟩
  simp_rw [hstep]
  have hdouble : (∑ v : V, ((G.cliqueFinset 3).filter fun t ↦ v ∈ t).card) =
      ∑ t ∈ G.cliqueFinset 3, t.card := by
    calc
      (∑ v : V, ((G.cliqueFinset 3).filter fun t ↦ v ∈ t).card)
          = ∑ v : V, ∑ t ∈ G.cliqueFinset 3, if v ∈ t then 1 else 0 := by
            congr 1; ext v; rw [Finset.card_filter]
      _ = ∑ t ∈ G.cliqueFinset 3, ∑ v : V, if v ∈ t then 1 else 0 := Finset.sum_comm
      _ = ∑ t ∈ G.cliqueFinset 3, t.card := by
            congr 1; ext t; rw [← Finset.card_filter]; simp
  rw [hdouble]
  have h3 : ∀ t ∈ G.cliqueFinset 3, t.card = 3 := fun t ht ↦
    (SimpleGraph.mem_cliqueFinset_iff.mp ht).2
  rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Cauchy–Schwarz on a finite sum of reals: `(∑ i, f i)^2 ≤ Fintype.card V * ∑ i, (f i)^2`. -/
private theorem sq_sum_le_card_mul_sum_sq {V : Type*} [Fintype V] (f : V → ℝ) :
    (∑ v : V, f v) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ v : V, (f v) ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ u : V, ∑ v : V, (f u - f v) ^ 2 :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ sq_nonneg _
  have hexpand : (∑ u : V, ∑ v : V, (f u - f v) ^ 2) =
      2 * ((Fintype.card V : ℝ) * ∑ v : V, (f v) ^ 2 - (∑ v : V, f v) ^ 2) := by
    have h1 : ∀ u v : V, (f u - f v) ^ 2 = f u ^ 2 - 2 * (f u * f v) + f v ^ 2 := fun _ _ ↦ by
      ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- Triangle supersaturation lower bound: if a simple graph `G` on `n` vertices has no
independent set of size `r + 1` (with `r ≥ 2` and `3 * r^2 ≤ n`), then `G` contains at least
`n^3 / (24 * r^3)` triangles. -/
theorem card_triangles_ge_of_indepSetFree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hn : 3 * r ^ 2 ≤ Fintype.card V) (hfree : G.IndepSetFree (r + 1)) :
    (Fintype.card V : ℝ) ^ 3 / (24 * (r : ℝ) ^ 3) ≤ ((G.cliqueFinset 3).card : ℝ) := by
  classical
  set n := Fintype.card V
  have hr1 : 1 ≤ r := by omega
  have hrR : (2 : ℝ) ≤ r := Nat.ofNat_le_cast.mpr hr
  have hr_pos : (0 : ℝ) < r := by linarith
  have hnR : (3 : ℝ) * (r : ℝ) ^ 2 ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by nlinarith
  have hnb_edge : ∀ v : V,
      (G.degree v : ℝ) * ((G.degree v : ℝ) - r) / (2 * r) ≤
        (((G.induce (G.neighborFinset v : Set V)).edgeFinset).card : ℝ) := by
    intro v
    have hfree_nb : (G.induce (G.neighborFinset v : Set V)).IndepSetFree (r + 1) := by
      intro s hs
      refine hfree (s.map (Function.Embedding.subtype _)) ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [coe_map, Function.Embedding.coe_subtype, Set.mem_image,
          Subtype.exists] at hx hy
        rcases hx with ⟨a, ha, has, rfl⟩
        rcases hy with ⟨b, hb, hbs, rfl⟩
        exact hs.1 has hbs (fun heq ↦ hxy (congrArg Subtype.val heq))
      · rw [Finset.card_map, hs.2]
    have hge := card_edgeFinset_ge_of_indepSetFree (G.induce (G.neighborFinset v : Set V))
      hr1 hfree_nb
    have hcard_nb : Fintype.card (G.neighborFinset v : Set V) = G.degree v := by
      rw [Fintype.card_subtype]
      have hfilt : (univ.filter fun x : V ↦ x ∈ (G.neighborFinset v : Set V)) =
          G.neighborFinset v := by
        ext x; simp
      rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree]
    simpa only [hcard_nb] using hge
  have h3T : (3 : ℝ) * ((G.cliqueFinset 3).card : ℝ) =
      ∑ v : V, (((G.induce (G.neighborFinset v : Set V)).edgeFinset).card : ℝ) := by
    exact_mod_cast three_mul_card_triangles_eq_sum_neighbor_edges G
  have hsum_deg_eq : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hS_ge : (n : ℝ) * ((n : ℝ) - r) / r ≤ ∑ v : V, (G.degree v : ℝ) := by
    rw [hsum_deg_eq]
    have hge := card_edgeFinset_ge_of_indepSetFree G hr1 hfree
    have hge2 : (n : ℝ) * ((n : ℝ) - r) / r = 2 * ((n : ℝ) * ((n : ℝ) - r) / (2 * r)) := by
      field_simp
    linarith
  set S : ℝ := ∑ v : V, (G.degree v : ℝ)
  set Q : ℝ := ∑ v : V, (G.degree v : ℝ) ^ 2
  have hCS : S ^ 2 ≤ (n : ℝ) * Q := sq_sum_le_card_mul_sum_sq (fun v ↦ (G.degree v : ℝ))
  have hsum_nb : (Q - (r : ℝ) * S) / (2 * r) ≤ (3 : ℝ) * ((G.cliqueFinset 3).card : ℝ) := by
    rw [h3T]
    calc
      (Q - (r : ℝ) * S) / (2 * r)
          = ∑ v : V, (G.degree v : ℝ) * ((G.degree v : ℝ) - r) / (2 * r) := by
            simp only [Q, S, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_div]
            congr 1
            exact Finset.sum_congr rfl fun v _ ↦ by ring
      _ ≤ ∑ v : V, (((G.induce (G.neighborFinset v : Set V)).edgeFinset).card : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ hnb_edge v
  have hQ_ge : S ^ 2 / n ≤ Q := (div_le_iff₀ hn_pos).mpr (by linarith)
  have hS_lower : (n : ℝ) ^ 2 / (2 * r) ≤ S := by
    have : (n : ℝ) * ((n : ℝ) - r) / r ≥ (n : ℝ) ^ 2 / (2 * r) := by
      rw [ge_iff_le, div_le_div_iff₀ (by positivity) hr_pos]
      nlinarith
    linarith
  have hquad_mono :
      ((n : ℝ) * ((n : ℝ) - r) / r) * (((n : ℝ) * ((n : ℝ) - r) / r) / n - r) ≤
        S * (S / n - r) := by
    have hdiff : S * (S / n - r) -
        ((n : ℝ) * ((n : ℝ) - r) / r) * (((n : ℝ) * ((n : ℝ) - r) / r) / n - r) =
        (S - (n : ℝ) * ((n : ℝ) - r) / r) *
          ((S + (n : ℝ) * ((n : ℝ) - r) / r) / n - r) := by ring
    have hfac1 : 0 ≤ S - (n : ℝ) * ((n : ℝ) - r) / r := by linarith
    have hfac2 : 0 ≤ (S + (n : ℝ) * ((n : ℝ) - r) / r) / n - r := by
      have h1 : (n : ℝ) * r ≤ S + (n : ℝ) * ((n : ℝ) - r) / r := by
        have h2 : (n : ℝ) * r ≤ 2 * ((n : ℝ) * ((n : ℝ) - r) / r) := by
          rw [mul_div_assoc', le_div_iff₀ hr_pos]
          have hlin : (r : ℝ) ^ 2 ≤ 2 * ((n : ℝ) - r) := by nlinarith
          nlinarith
        linarith
      rw [sub_nonneg, le_div_iff₀ hn_pos]
      linarith
    nlinarith
  have hquad_simp :
      ((n : ℝ) * ((n : ℝ) - r) / r) * (((n : ℝ) * ((n : ℝ) - r) / r) / n - r) =
        (n : ℝ) * ((n : ℝ) - r) * ((n : ℝ) - r - (r : ℝ) ^ 2) / (r : ℝ) ^ 2 := by
    field_simp
  have hquad_bound : (n : ℝ) ^ 3 / (4 * (r : ℝ) ^ 2) ≤
      (n : ℝ) * ((n : ℝ) - r) * ((n : ℝ) - r - (r : ℝ) ^ 2) / (r : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (n : ℝ) / 2 ≤ (n : ℝ) - r := by nlinarith
    have h2 : (n : ℝ) / 2 ≤ (n : ℝ) - r - (r : ℝ) ^ 2 := by nlinarith
    have hprod : (n : ℝ) ^ 2 / 4 ≤ ((n : ℝ) - r) * ((n : ℝ) - r - (r : ℝ) ^ 2) := by
      nlinarith
    have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := sq_pos_of_pos hr_pos
    have h3 : (n : ℝ) ^ 3 / 4 ≤ (n : ℝ) * ((n : ℝ) - r) * ((n : ℝ) - r - (r : ℝ) ^ 2) := by
      nlinarith
    nlinarith
  have hQS : S * (S / n - r) ≤ Q - (r : ℝ) * S := by
    have : S * (S / n - r) = S ^ 2 / n - (r : ℝ) * S := by ring
    linarith
  have h3T_ge : (n : ℝ) ^ 3 / (8 * (r : ℝ) ^ 3) ≤ (3 : ℝ) * ((G.cliqueFinset 3).card : ℝ) := by
    have hstep : (n : ℝ) ^ 3 / (8 * (r : ℝ) ^ 3) =
        ((n : ℝ) ^ 3 / (4 * (r : ℝ) ^ 2)) / (2 * r) := by field_simp; ring
    rw [hstep]
    have hnum : (n : ℝ) ^ 3 / (4 * (r : ℝ) ^ 2) ≤ Q - (r : ℝ) * S := by linarith
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans hsum_nb
  have hdiv3 : (n : ℝ) ^ 3 / (24 * (r : ℝ) ^ 3) = ((n : ℝ) ^ 3 / (8 * (r : ℝ) ^ 3)) / 3 := by
    field_simp; ring
  linarith

/-- Theorem `thm:shearer` (`arXiv:2305.04376`, main.tex:395 — repaired via unconditional
Turán + Cauchy–Schwarz triangle supersaturation): for any `r ≥ 2` and any graph on
`n ≥ 3 * r^2` vertices with fewer than `n^3 / (24 * r^3)` triangles, there exists an
independent set of size `r + 1`. -/
theorem exists_isNIndepSet_of_triangles_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hn : 3 * r ^ 2 ≤ Fintype.card V)
    (htri : ((G.cliqueFinset 3).card : ℝ) < (Fintype.card V : ℝ) ^ 3 / (24 * (r : ℝ) ^ 3)) :
    ∃ s : Finset V, G.IsNIndepSet (r + 1) s := by
  by_contra hno
  have hfree : G.IndepSetFree (r + 1) := fun s hs ↦ hno ⟨s, hs⟩
  have hge := card_triangles_ge_of_indepSetFree G hr hn hfree
  linarith

/-- Corollary `cor:shearer` (`arXiv:2305.04376`, main.tex:399 — repaired with `2 / ε^2 ≤ K`
and `ε^3 * K^3 / 6` triangles): for `0 < ε ≤ 1 / 10` and any `K ≥ 2 / ε^2` binary strings of
length `ℓ`, at least `ε^3 * K^3 / 6` (and hence at least `ε^3 * K.choose 3`) unordered triples
of distinct indices have diameter at most `(1 / 2 + ε) * ℓ`. -/
theorem card_close_triples_ge {ι : Type*} [Fintype ι] [DecidableEq ι] {ℓ : ℕ}
    (s : ι → Fin ℓ → Bool) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hK : 2 / ε ^ 2 ≤ (Fintype.card ι : ℝ))
    [DecidableRel (closeGraph s ε).Adj] :
    ε ^ 3 * (Fintype.card ι : ℝ) ^ 3 / 6 ≤ (((closeGraph s ε).cliqueFinset 3).card : ℝ) := by
  set r := ⌈1 / (2 * ε)⌉₊
  have hr_ge_5 : 5 ≤ r := by
    have : (5 : ℝ) ≤ 1 / (2 * ε) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    exact_mod_cast this.trans (Nat.le_ceil _)
  have hr2 : 2 ≤ r := by omega
  have hr_lt : (r : ℝ) < 1 / (2 * ε) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hr_le : (r : ℝ) ≤ 3 / (5 * ε) := by
    have h1 : 1 ≤ 1 / (10 * ε) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : 1 / (2 * ε) + 1 / (10 * ε) = 3 / (5 * ε) := by field_simp; ring
    linarith
  have h3r2 : 3 * r ^ 2 ≤ Fintype.card ι := by
    have hR : (3 : ℝ) * (r : ℝ) ^ 2 ≤ (Fintype.card ι : ℝ) := by
      have hsq : (r : ℝ) ^ 2 ≤ (3 / (5 * ε)) ^ 2 := by
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        nlinarith
      have hcmp : 3 * (3 / (5 * ε)) ^ 2 ≤ 2 / ε ^ 2 := by
        have : 3 * (3 / (5 * ε)) ^ 2 = 27 / (25 * ε ^ 2) := by field_simp; ring
        rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    exact_mod_cast hR
  have hfree : (closeGraph s ε).IndepSetFree (r + 1) := indepSetFree_closeGraph s hε0
  have hge := card_triangles_ge_of_indepSetFree (closeGraph s ε) hr2 h3r2 hfree
  have hstep : ε ^ 3 * (Fintype.card ι : ℝ) ^ 3 / 6 ≤
      (Fintype.card ι : ℝ) ^ 3 / (24 * (r : ℝ) ^ 3) := by
    have hcube : 24 * (r : ℝ) ^ 3 ≤ 6 / ε ^ 3 := by
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have h3 : (r : ℝ) ^ 3 ≤ (3 / (5 * ε)) ^ 3 := pow_le_pow_left₀ hr0 hr_le 3
      have hnum : 24 * (3 / (5 * ε)) ^ 3 ≤ 6 / ε ^ 3 := by
        have : 24 * (3 / (5 * ε)) ^ 3 = 648 / (125 * ε ^ 3) := by field_simp; ring
        rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos hε0 3]
      linarith
    have hK3 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) ^ 3 := by positivity
    have hpos_r : (0 : ℝ) < 24 * (r : ℝ) ^ 3 := by positivity
    rw [div_le_div_iff₀ (by norm_num) hpos_r]
    have hmul : 24 * (r : ℝ) ^ 3 * ε ^ 3 ≤ 6 := (le_div_iff₀ (by positivity)).mp hcube
    nlinarith
  exact hstep.trans hge

/-! ### Theorem `thm:ramsey`: Ramsey bound via `CslibFrontier` -/

/-- Theorem `thm:ramsey` (`arXiv:2305.04376`, main.tex:419): for all `m, n ∈ ℕ`, the Ramsey
number `R(m, n)` satisfies `R(m, n) ≤ (m + n - 2).choose (n - 1)`, and every simple graph on
at least `R(m, n)` vertices contains an `m`-clique or an `n`-independent set. Proved directly
from `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Basic`. -/
theorem ramsey_bound (m n : ℕ) :
    SimpleGraph.ramseyNumber m n ≤ (m + n - 2).choose (n - 1) ∧
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V),
        SimpleGraph.ramseyNumber m n ≤ Fintype.card V →
          (∃ s : Finset V, G.IsNClique m s) ∨ (∃ s : Finset V, G.IsNIndepSet n s) := by
  refine ⟨?_, fun G h ↦ G.exists_isNClique_or_isNIndepSet h⟩
  rcases m with _ | a
  · have h0 : SimpleGraph.ramseyNumber 0 n = 0 := by
      have hle : SimpleGraph.ramseyNumber 0 n ≤ Fintype.card (Fin 0) :=
        SimpleGraph.ramseyNumber_le_card_iff.mpr fun _ ↦ .inl ⟨∅, by simp⟩
      simpa using hle
    omega
  rcases n with _ | b
  · have h0 : SimpleGraph.ramseyNumber (a + 1) 0 = 0 := by
      have hle : SimpleGraph.ramseyNumber (a + 1) 0 ≤ Fintype.card (Fin 0) :=
        SimpleGraph.ramseyNumber_le_card_iff.mpr fun _ ↦
          .inr ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩
      simpa using hle
    omega
  have hle : SimpleGraph.ramseyNumber (a + 1) (b + 1) ≤ (b + a).choose b := by
    rw [SimpleGraph.ramseyNumber_comm]
    exact SimpleGraph.ramseyNumber_succ_succ_le b a
  have hidx1 : a + 1 + (b + 1) - 2 = b + a := by omega
  have hidx2 : b + 1 - 1 = b := by omega
  rw [hidx1, hidx2]
  exact hle

/-! ### Hoeffding concentration and causal bijection -/

/-- Recursive inverse of `b ↦ (fun j ↦ xor (β b j) (b j))` on prefixes of length `m ≤ B`. -/
private def causalXorInvPrefix {B : ℕ} (β : (Fin B → Bool) → Fin B → Bool) :
    (m : ℕ) → (Fin B → Bool) → (Fin B → Bool)
  | 0, _ => fun _ ↦ false
  | m + 1, f =>
    let prev := causalXorInvPrefix β m f
    fun j ↦ if j.1 = m then xor (β prev j) (f j) else prev j

private theorem causalXorInvPrefix_eq_of_lt {B : ℕ} (β : (Fin B → Bool) → Fin B → Bool)
    (f : Fin B → Bool) {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂) (j : Fin B) (hj : j.1 < m₁) :
    causalXorInvPrefix β m₂ f j = causalXorInvPrefix β m₁ f j := by
  induction m₂ with
  | zero => omega
  | succ k ih =>
    by_cases hlt : m₁ ≤ k
    · have hne : j.1 ≠ k := by omega
      simp only [causalXorInvPrefix, hne, ↓reduceIte]
      exact ih hlt
    · have heq : m₁ = k + 1 := by omega
      subst heq
      rfl

/-- Any strictly causal function `β : (Fin B → Bool) → Fin B → Bool` (where `β b j` depends
only on `b i` for `i < j`) induces a bijection `b ↦ (fun j ↦ xor (β b j) (b j))` on
`Fin B → Bool`. -/
def causalXorEquiv {B : ℕ} (β : (Fin B → Bool) → Fin B → Bool)
    (hcausal : ∀ (b₁ b₂ : Fin B → Bool) (j : Fin B),
      (∀ i : Fin B, i.1 < j.1 → b₁ i = b₂ i) → β b₁ j = β b₂ j) :
    (Fin B → Bool) ≃ (Fin B → Bool) where
  toFun b j := xor (β b j) (b j)
  invFun f := causalXorInvPrefix β B f
  left_inv b := by
    suffices hgen : ∀ (m : ℕ) (j : Fin B), j.1 < m →
        causalXorInvPrefix β m (fun i ↦ xor (β b i) (b i)) j = b j from
      funext fun j ↦ hgen B j j.2
    intro m
    induction m with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj
      by_cases hjk : j.1 = k
      · simp only [causalXorInvPrefix, hjk, ↓reduceIte]
        have hβ : β (causalXorInvPrefix β k fun i ↦ xor (β b i) (b i)) j = β b j :=
          hcausal _ b j fun i hi ↦ ih i (by omega)
        rw [hβ]
        cases β b j <;> cases b j <;> decide
      · simp only [causalXorInvPrefix, hjk, ↓reduceIte]
        exact ih j (by omega)
  right_inv f := by
    funext j
    have hpref : ∀ m : ℕ, j.1 < m →
        xor (β (causalXorInvPrefix β m f) j) (causalXorInvPrefix β m f j) = f j := by
      intro m hm
      have h1 : causalXorInvPrefix β m f j = causalXorInvPrefix β (j.1 + 1) f j :=
        causalXorInvPrefix_eq_of_lt β f hm j (Nat.lt_succ_self j.1)
      have hβ : β (causalXorInvPrefix β m f) j = β (causalXorInvPrefix β j.1 f) j :=
        hcausal _ _ j fun i hi ↦
          causalXorInvPrefix_eq_of_lt β f (by omega) i hi
      rw [h1, hβ]
      simp only [causalXorInvPrefix, ↓reduceIte]
      cases β (causalXorInvPrefix β j.1 f) j <;> cases f j <;> decide
    exact hpref B j.2

/-- Hoeffding upper-tail bound on the Hamming weight of a uniform `f : Fin B → Bool`,
proved via `Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul`. -/
theorem card_hammingWeight_gt_le_exp {B : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    (#{f : Fin B → Bool | ((1 / 2 + ε) * B : ℝ) < (hammingDist f (fun _ ↦ false) : ℝ)} : ℝ) ≤
      Real.exp (-2 * B * ε ^ 2) * (2 : ℝ) ^ B := by
  let p : Fin B → PMF Bool := fun _ ↦ Cslib.Probability.PMF.uniformOfFintype Bool
  let score : Fin B → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have hscore : ∀ (i : Fin B) (a : Bool), a ∈ (p i).support → score i a ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ a _
    cases a <;> simp [score]
  have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul p score hscore hε
  have hmean : ∀ i : Fin B, ∑ a : Bool, (p i a).toReal * score i a = (1 / 2 : ℝ) := by
    intro i
    simp [p, score, Cslib.Probability.PMF.uniformOfFintype_apply]
  simp only [hmean, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hhoeff
  have hsum_eq : ∀ f : Fin B → Bool,
      (∑ i : Fin B, score i (f i)) = (hammingDist f (fun _ ↦ false) : ℝ) := by
    intro f
    rw [hammingDist, Finset.sum_boole]
    congr 2
    ext i
    simp only [mem_filter, mem_univ, true_and]
    cases f i <;> decide
  simp_rw [hsum_eq] at hhoeff
  have hsub : {f : Fin B → Bool | ((1 / 2 + ε) * B : ℝ) < (hammingDist f (fun _ ↦ false) : ℝ)} ⊆
      {f : Fin B → Bool |
        (B : ℝ) * (1 / 2) + (B : ℝ) * ε ≤ (hammingDist f (fun _ ↦ false) : ℝ)} := by
    intro f hf
    simp only [Set.mem_ofPred_eq] at hf ⊢
    linarith
  have hmono : ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {f : Fin B → Bool |
          ((1 / 2 + ε) * B : ℝ) < (hammingDist f (fun _ ↦ false) : ℝ)}).toReal ≤
      Real.exp (-2 * B * ε ^ 2) := by
    refine le_trans ?_ hhoeff
    exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((Cslib.Probability.PMF.pi p).toOuterMeasure.mono hsub)
  have hcount := Cslib.Probability.PMF.card_filter_pi_le_of_toOuterMeasure_le
    (fun f : Fin B → Bool ↦ ((1 / 2 + ε) * B : ℝ) < (hammingDist f (fun _ ↦ false) : ℝ)) hmono
  simp only [Fintype.card_bool, Fintype.card_fin, Nat.cast_ofNat] at hcount
  linarith

/-- Hoeffding concentration bound for the Hamming distance between `b : Fin B → Bool` and a
strictly causal response `β b`: at most `exp (-2 * B * ε^2) * 2^B` strings `b` exceed
`(1 / 2 + ε) * B`. -/
theorem card_causal_hammingDist_gt_le_exp {B : ℕ} (β : (Fin B → Bool) → Fin B → Bool)
    (hcausal : ∀ (b₁ b₂ : Fin B → Bool) (j : Fin B),
      (∀ i : Fin B, i.1 < j.1 → b₁ i = b₂ i) → β b₁ j = β b₂ j)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (#{b : Fin B → Bool | ((1 / 2 + ε) * B : ℝ) < (hammingDist b (β b) : ℝ)} : ℝ) ≤
      Real.exp (-2 * B * ε ^ 2) * (2 : ℝ) ^ B := by
  let e := causalXorEquiv β hcausal
  have hdist : ∀ b : Fin B → Bool, hammingDist b (β b) = hammingDist (e b) (fun _ ↦ false) := by
    intro b
    simp only [hammingDist]
    congr 1; ext j
    simp only [mem_filter, mem_univ, true_and, e, causalXorEquiv, Equiv.coe_fn_mk]
    cases β b j <;> cases b j <;> decide
  have hcard : #{b : Fin B → Bool | ((1 / 2 + ε) * B : ℝ) < (hammingDist b (β b) : ℝ)} =
      #{f : Fin B → Bool | ((1 / 2 + ε) * B : ℝ) < (hammingDist f (fun _ ↦ false) : ℝ)} := by
    refine Finset.card_bij (fun b _ ↦ e b) ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_filter] at hb ⊢
      exact ⟨Finset.mem_univ _, by rw [← hdist b]; exact hb.2⟩
    · intro b₁ _ b₂ _ heq
      exact e.injective heq
    · intro f hf
      rw [Finset.mem_filter] at hf
      refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [hdist, e.apply_symm_apply]; exact hf.2⟩
  rw [hcard]
  exact card_hammingWeight_gt_le_exp hε

end Papers.arxiv_2305_04376

end
