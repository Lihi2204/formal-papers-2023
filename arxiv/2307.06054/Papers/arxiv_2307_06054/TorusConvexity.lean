module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ron Gray, J. Robert Johnson, "Asymmetry of
   2-step transit probabilities in 2-coloured regular graphs", arXiv:2307.06054,
   https://arxiv.org/abs/2307.06054, DOI: https://doi.org/10.1016/j.disc.2025.114645. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import Papers.arxiv_2307_06054.RandomWalk

import Mathlib.Data.Finset.SymmDiff

/-!
# Torus Covering Pullbacks, Convexity of Asymptotic Transit Sets, and Exact Covers

Coordinatewise modular covering pullbacks on discrete tori, equivalence of torus asymptotic
transit sets with `atTop` limits, convexity of the $t$-step and $2$-step torus asymptotic transit
sets, finite independent exact $r$-cover density and divisibility identities, and torus asymptotic
transit points constructed from integer-lattice independent exact $r$-covers, proved under
standard Lean axioms.

## Main declarations

* **Torus covering pullbacks and `atTop` equivalence**: `torusModProj`, `pullbackTorusFinset`,
  `isBalancedColoring_pullbackTorusFinset`, `stayProb_pullbackTorusFinset`,
  `mem_asymptoticStepTransitSet_torusSeq_iff_atTop`,
  `mem_asymptoticTransitSet_torusSeq_iff_atTop`.
* **Convexity of torus asymptotic transit sets**: `asymptoticStepTransitSet_torusSeq_zero`,
  `convex_asymptoticStepTransitSet_torusSeq`, `convex_asymptoticTransitSet_torusSeq`.
* **Finite independent exact $r$-cover density and divisibility**:
  `card_edgeBoundaryFinset_of_isIndepSet`, `add_mul_card_eq_of_isIndepExactCover`,
  `dvd_mul_card_of_isIndepExactCover`, `density_of_isIndepExactCover`.
* **Lattice exact $r$-covers and torus transit points**:
  `le_two_mul_of_isIndepExactCover_intLatticeGraph`,
  `mem_asymptoticStepTransitSet_torusSeq_of_isIndepExactCover`,
  `swap_mem_asymptoticStepTransitSet_torusSeq_of_isIndepExactCover`,
  `mem_asymptoticTransitSet_torusSeq_of_isIndepExactCover_of_one_le`,
  `mem_asymptoticTransitSet_torusSeq_of_isIndepExactCover`.

## Source correspondence

Corresponds to `asymmetry.tex` (`arXiv:2307.06054`):
* Section 5, `\label{convex:thm}` (lines 235--268) & Section 6 (line 583):
  `mem_asymptoticStepTransitSet_torusSeq_iff_atTop`, `convex_asymptoticStepTransitSet_torusSeq`,
  `convex_asymptoticTransitSet_torusSeq`.
* Section 5 (line 278) & Section 6 (line 575): `card_edgeBoundaryFinset_of_isIndepSet`,
  `add_mul_card_eq_of_isIndepExactCover`, `dvd_mul_card_of_isIndepExactCover`,
  `density_of_isIndepExactCover`.
* Section 5, `\label{cover}` (lines 284--322) & Section 6 (line 583):
  `le_two_mul_of_isIndepExactCover_intLatticeGraph`,
  `mem_asymptoticStepTransitSet_torusSeq_of_isIndepExactCover`,
  `mem_asymptoticTransitSet_torusSeq_of_isIndepExactCover`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_06054

open SimpleGraph Combinatorics.Grid
open scoped Finset BigOperators

/-! ### 1. Rooted Stay-Walk Recurrence, Stay-Probability Approximation, and Torus Interior -/

section Helpers

private def rootedStayWalkFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (S : Finset V) (u : V) :
    Finset (Fin (t + 1) → V) :=
  (stayWalkFinset G t S).filter fun w ↦ w 0 = u

private lemma card_stayWalkFinset_eq_sum_rooted {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (S : Finset V) :
    #(stayWalkFinset G t S) = ∑ u ∈ S, #(rootedStayWalkFinset G t S u) := by
  have hbi : S.biUnion (rootedStayWalkFinset G t S) = stayWalkFinset G t S := by
    ext w; simp only [Finset.mem_biUnion, rootedStayWalkFinset, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hw, _⟩ ↦ hw, fun hw ↦ ⟨w 0, (mem_stayWalkFinset.mp hw).1 0, hw, rfl⟩⟩
  rw [← hbi, Finset.card_biUnion]
  exact fun _ _ _ _ huv ↦ Finset.disjoint_left.mpr fun _ hwu hwv ↦
    huv (((Finset.mem_filter.mp hwu).2).symm.trans (Finset.mem_filter.mp hwv).2)

private lemma card_rootedStayWalkFinset_of_notMem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) {S : Finset V} {u : V} (hu : u ∉ S) :
    #(rootedStayWalkFinset G t S u) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro w hw
  obtain ⟨hwS, rfl⟩ := Finset.mem_filter.mp hw; exact hu ((mem_stayWalkFinset.mp hwS).1 0)

private lemma card_rootedStayWalkFinset_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {u : V} (hu : u ∈ S) :
    #(rootedStayWalkFinset G 0 S u) = 1 := by
  suffices rootedStayWalkFinset G 0 S u = {fun _ ↦ u} by rw [this, Finset.card_singleton]
  ext w; simp only [rootedStayWalkFinset, Finset.mem_filter, mem_stayWalkFinset,
    Finset.mem_singleton]
  exact ⟨fun ⟨_, hw0⟩ ↦ funext fun i ↦ by rw [Fin.eq_zero i, hw0],
    fun h ↦ h ▸ ⟨⟨fun _ ↦ hu, fun i ↦ i.elim0⟩, rfl⟩⟩

private lemma card_rootedStayWalkFinset_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) {S : Finset V} {u : V} (hu : u ∈ S) :
    #(rootedStayWalkFinset G (t + 1) S u) =
      ∑ v ∈ G.neighborFinset u ∩ S, #(rootedStayWalkFinset G t S v) := by
  rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne (((Finset.mem_filter.mp h₁).2).symm.trans (Finset.mem_filter.mp h₂).2))]
  refine Finset.card_bij (fun w _ ↦ Fin.tail w) (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ h ↦ ?_) ?_
  · obtain ⟨hwS, rfl⟩ := Finset.mem_filter.mp hw; obtain ⟨hm, ha⟩ := mem_stayWalkFinset.mp hwS
    exact Finset.mem_biUnion.mpr ⟨w 1, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr (ha 0), hm 1⟩, Finset.mem_filter.mpr
      ⟨mem_stayWalkFinset.mpr ⟨fun i ↦ hm i.succ, fun i ↦ ha i.succ⟩, rfl⟩⟩
  · rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂, (Finset.mem_filter.mp hw₁).2,
      (Finset.mem_filter.mp hw₂).2, h]
  · intro w' hw'; obtain ⟨v, hv, hw'v⟩ := Finset.mem_biUnion.mp hw'
    obtain ⟨hvN, _⟩ := Finset.mem_inter.mp hv; obtain ⟨hw'S, hw'0⟩ := Finset.mem_filter.mp hw'v
    obtain ⟨hm', ha'⟩ := mem_stayWalkFinset.mp hw'S
    refine ⟨Fin.cons u w', Finset.mem_filter.mpr ⟨mem_stayWalkFinset.mpr
      ⟨fun i ↦ Fin.cases hu (fun j ↦ hm' j) i, fun i ↦ Fin.cases ?_ (fun j ↦ ha' j) i⟩, rfl⟩,
      by simp⟩
    change G.Adj u (w' 0); rw [hw'0]; exact (G.mem_neighborFinset _ _).mp hvN

private lemma card_rootedStayWalkFinset_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (t : ℕ) (S : Finset V) (u : V) : #(rootedStayWalkFinset G t S u) ≤ d ^ t := by
  induction t generalizing u with
  | zero =>
    by_cases hu : u ∈ S <;>
      simp [hu, card_rootedStayWalkFinset_zero, card_rootedStayWalkFinset_of_notMem]
  | succ t ih =>
    by_cases hu : u ∈ S
    · rw [card_rootedStayWalkFinset_succ G t hu]
      refine (Finset.sum_le_sum fun v _ ↦ ih v).trans ?_
      rw [Finset.sum_const, smul_eq_mul, pow_succ', ← inducedDegree_def]
      exact Nat.mul_le_mul_right _ (inducedDegree_le_of_isRegularOfDegree hreg S u)
    · simp [card_rootedStayWalkFinset_of_notMem G (t + 1) hu]

private lemma abs_sum_sub_sum_le_of_eq_off {α : Type*} (A bad : Finset α) (f g : α → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x ∈ A, 0 ≤ f x ∧ f x ≤ M) (hg : ∀ x ∈ A, 0 ≤ g x ∧ g x ≤ M)
    (heq : ∀ x ∈ A, x ∉ bad → f x = g x) :
    |(∑ x ∈ A, f x) - ∑ x ∈ A, g x| ≤ (#bad : ℝ) * M := by
  classical
  rw [← Finset.sum_sub_distrib]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hle : ∑ x ∈ A, |f x - g x| ≤ ∑ _x ∈ A ∩ bad, M := by
    rw [← Finset.sum_subset Finset.inter_subset_left (fun x hx hnot ↦ by
      rw [heq x hx (fun hb ↦ hnot (Finset.mem_inter.mpr ⟨hx, hb⟩)), sub_self, abs_zero])]
    refine Finset.sum_le_sum fun x hx ↦ abs_sub_le_iff.mpr ?_
    obtain ⟨_, _⟩ := hf x (Finset.mem_inter.mp hx).1
    obtain ⟨_, _⟩ := hg x (Finset.mem_inter.mp hx).1; exact ⟨by linarith, by linarith⟩
  rw [Finset.sum_const, nsmul_eq_mul] at hle
  exact hle.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) hM)

private lemma abs_stayProb_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    {S : Finset V} (hS : S.Nonempty) (bad : Finset V) (t : ℕ) (f : V → ℝ)
    (hf : ∀ u ∈ S, 0 ≤ f u ∧ f u ≤ (d : ℝ) ^ t)
    (heq : ∀ u ∈ S, u ∉ bad → (#(rootedStayWalkFinset G t S u) : ℝ) = f u) :
    |stayProb G t S - (∑ u ∈ S, f u) / (#S * (d : ℝ) ^ t)| ≤ (#bad : ℝ) / #S := by
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ t := pow_pos (Nat.cast_pos.mpr hd) t
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  have hD_pos : (0 : ℝ) < #S * (d : ℝ) ^ t := mul_pos hS_pos hd_pos
  rw [stayProb_eq_card_stayWalkFinset hreg hd hS t, card_stayWalkFinset_eq_sum_rooted,
    Nat.cast_sum, ← sub_div, abs_div, abs_of_pos hD_pos, div_le_div_iff₀ hD_pos hS_pos]
  have hsum := abs_sum_sub_sum_le_of_eq_off S bad (fun u ↦ (#(rootedStayWalkFinset G t S u) : ℝ))
    f hd_pos.le (fun u _ ↦ ⟨Nat.cast_nonneg _,
      by exact_mod_cast card_rootedStayWalkFinset_le hreg t S u⟩) hf heq
  calc |(∑ x ∈ S, (#(rootedStayWalkFinset G t S x) : ℝ)) - ∑ u ∈ S, f u| * #S
      ≤ (#bad : ℝ) * (d : ℝ) ^ t * #S := mul_le_mul_of_nonneg_right hsum hS_pos.le
    _ = (#bad : ℝ) * (#S * (d : ℝ) ^ t) := by ring

private lemma card_filter_coord {m k : ℕ} (hm : 1 ≤ m) (i₀ : Fin m) (T : Finset (Fin k)) :
    #(Finset.univ.filter fun x : Fin m → Fin k ↦ x i₀ ∈ T) = #T * k ^ (m - 1) := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨c₀, _⟩
  · simp
  · have hk : 0 < k := c₀.pos
    let fib (a : Fin k) : Finset (Fin m → Fin k) := Finset.univ.filter fun x ↦ x i₀ = a
    have hfib_eq : ∀ a : Fin k, #(fib a) = #(fib c₀) := fun a ↦ by
      let σ := Equiv.swap a c₀
      refine Finset.card_bij (fun x _ ↦ Function.update x i₀ (σ (x i₀)))
        (fun x hx ↦ by simp [fib, σ, (Finset.mem_filter.mp hx).2])
        (fun x₁ _ x₂ _ h ↦ funext fun j ↦ ?_) (fun y hy ↦ ⟨Function.update y i₀ (σ (y i₀)),
          by simp [fib, σ, (Finset.mem_filter.mp hy).2],
          funext fun j ↦ by by_cases hj : j = i₀ <;> simp [hj, σ]⟩)
      by_cases hj : j = i₀
      · subst hj; exact σ.injective (by simpa using congrFun h j)
      · simpa [hj] using congrFun h j
    have hdisj : (Set.univ : Set (Fin k)).PairwiseDisjoint fib := fun _ _ _ _ hab ↦
      Finset.disjoint_left.mpr fun _ ha hb ↦
        hab (((Finset.mem_filter.mp ha).2).symm.trans (Finset.mem_filter.mp hb).2)
    have h1 :=
      Finset.card_biUnion (s := Finset.univ) (t := fib) (hdisj.subset (Set.subset_univ _))
    have huniv : (Finset.univ : Finset (Fin k)).biUnion fib = Finset.univ := by ext x; simp [fib]
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Finset.sum_congr rfl fun a _ ↦ hfib_eq a, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h1
    have hpow : k ^ m = k * k ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hc₀ : #(fib c₀) = k ^ (m - 1) := Nat.eq_of_mul_eq_mul_left hk (h1.symm.trans hpow)
    have hT : T.biUnion fib = Finset.univ.filter (fun x : Fin m → Fin k ↦ x i₀ ∈ T) := by
      ext x; simp [fib]
    rw [← hT, Finset.card_biUnion (hdisj.subset (Set.subset_univ _)),
      Finset.sum_congr rfl fun a _ ↦ (hfib_eq a).trans hc₀, Finset.sum_const, smul_eq_mul]

private lemma card_filter_lt_fin (k a : ℕ) (ha : a ≤ k) :
    #(Finset.univ.filter fun c : Fin k ↦ c.val < a) = a := by
  conv_rhs => rw [← Finset.card_range a]
  exact Finset.card_bij (fun c _ ↦ c.val)
    (fun _ hc ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hc).2) (fun _ _ _ _ ↦ Fin.ext)
    fun n hn ↦ ⟨⟨n, (Finset.mem_range.mp hn).trans_le ha⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩

private lemma card_filter_Ico_fin_le (k b r : ℕ) :
    #(Finset.univ.filter fun c : Fin k ↦ b ≤ c.val ∧ c.val < b + r) ≤ r := by
  conv_rhs => rw [← Finset.card_range r]
  refine Finset.card_le_card_of_injOn (fun c : Fin k ↦ c.val - b)
    (fun c hc ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)) (fun c₁ hc₁ c₂ hc₂ h ↦ Fin.ext ?_)
  · dsimp only; have := (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2; omega
  · dsimp only at h
    have := (Finset.mem_filter.mp (Finset.mem_coe.mp hc₁)).2
    have := (Finset.mem_filter.mp (Finset.mem_coe.mp hc₂)).2; omega

private def torusInteriorFinset (m k s : ℕ) : Finset (Fin m → Fin k) :=
  Finset.univ.filter fun x ↦ ∀ i : Fin m, s ≤ (x i).val ∧ (x i).val + s < k

private lemma card_compl_torusInteriorFinset_le {m k : ℕ} (hm : 1 ≤ m) (s : ℕ) :
    #((torusInteriorFinset m k s)ᶜ) ≤ 2 * m * s * k ^ (m - 1) := by
  have hbd : #(Finset.univ.filter fun c : Fin k ↦ c.val < s ∨ k ≤ c.val + s) ≤ 2 * s := by
    by_cases hsk : s ≤ k
    · have hsub : (Finset.univ.filter fun c : Fin k ↦ c.val < s ∨ k ≤ c.val + s) ⊆
          (Finset.univ.filter fun c : Fin k ↦ 0 ≤ c.val ∧ c.val < 0 + s) ∪
            (Finset.univ.filter fun c : Fin k ↦ k - s ≤ c.val ∧ c.val < (k - s) + s) := by
        intro c hc; have := c.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hc ⊢; omega
      have h1 := card_filter_Ico_fin_le k 0 s; have h2 := card_filter_Ico_fin_le k (k - s) s
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    · exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hsub : (torusInteriorFinset m k s)ᶜ ⊆ Finset.univ.biUnion fun i : Fin m ↦
      Finset.univ.filter fun x : Fin m → Fin k ↦
        x i ∈ Finset.univ.filter (fun c : Fin k ↦ c.val < s ∨ k ≤ c.val + s) := by
    intro x hx; simp only [Finset.mem_compl, torusInteriorFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, not_forall] at hx
    obtain ⟨i, _⟩ := hx; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by omega⟩⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum (g := fun _ ↦ 2 * s * k ^ (m - 1)) fun i _ ↦ ?_).trans ?_
  · rw [card_filter_coord hm i]; exact Nat.mul_le_mul_right _ hbd
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring_nf; rfl

private lemma cycleGraph_adj_of_interior {k : ℕ} {a b : Fin k} (ha1 : 1 ≤ a.val)
    (ha2 : a.val + 1 < k) : (cycleGraph k).Adj a b ↔ b.val + 1 = a.val ∨ a.val + 1 = b.val := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  rw [← mem_neighborFinset, cycleGraph_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  have hm1 : (a - 1).val = a.val - 1 := by
    have heq : (⟨a.val - 1, by omega⟩ : Fin (n + 3)) + 1 = a := Fin.ext (by
      change ((a.val - 1) + 1 % (n + 3)) % (n + 3) = a.val
      rw [Nat.mod_eq_of_lt (by omega : 1 < n + 3), Nat.sub_add_cancel ha1,
        Nat.mod_eq_of_lt a.isLt])
    rw [← eq_sub_of_add_eq heq]
  have hp1 : (a + 1).val = a.val + 1 := by
    change (a.val + 1 % (n + 3)) % (n + 3) = a.val + 1
    rw [Nat.mod_eq_of_lt (by omega : 1 < n + 3), Nat.mod_eq_of_lt ha2]
  exact ⟨by rintro (rfl | rfl) <;> omega,
    fun h ↦ h.elim (fun _ ↦ Or.inl (Fin.ext (by omega))) (fun _ ↦ Or.inr (Fin.ext (by omega)))⟩

private lemma torusGraph_adj_of_interior {m k : ℕ} {x y : Fin m → Fin k}
    (hx : x ∈ torusInteriorFinset m k 1) :
    (torusGraph m k).Adj x y ↔ ∃ i : Fin m,
      ((y i).val + 1 = (x i).val ∨ (x i).val + 1 = (y i).val) ∧
        ∀ j : Fin m, j ≠ i → x j = y j := by
  have hx' := (Finset.mem_filter.mp hx).2; rw [torusGraph_adj]
  exact exists_congr fun i ↦ and_congr (cycleGraph_adj_of_interior (hx' i).1 (hx' i).2) Iff.rfl

private lemma mem_torusInteriorFinset_of_adj {m k s : ℕ} {x y : Fin m → Fin k}
    (hx : x ∈ torusInteriorFinset m k (s + 1)) (hadj : (torusGraph m k).Adj x y) :
    y ∈ torusInteriorFinset m k s := by
  have hx' := (Finset.mem_filter.mp hx).2
  have hx1 : x ∈ torusInteriorFinset m k 1 := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun i ↦ ⟨by have := (hx' i).1; omega, by have := (hx' i).2; omega⟩⟩
  obtain ⟨i, _, heq⟩ := (torusGraph_adj_of_interior hx1).mp hadj
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj; have := (hx' j).1; have := (hx' j).2; omega
  · rw [← heq j hj]; have := (hx' j).1; have := (hx' j).2; omega

end Helpers

/-! ### 2. Torus Covering Pullbacks and `atTop` Equivalence -/

section TorusCoveringPullbacks

/-- Coordinatewise modulo-`k` projection `(Fin m → Fin n) → (Fin m → Fin k)` for `0 < k`. -/
def torusModProj {m n k : ℕ} (hk : 0 < k) (u : Fin m → Fin n) : Fin m → Fin k :=
  fun i ↦ ⟨(u i).val % k, Nat.mod_lt _ hk⟩

lemma torusModProj_def {m n k : ℕ} (hk : 0 < k) (u : Fin m → Fin n) :
    torusModProj hk u = fun i ↦ ⟨(u i).val % k, Nat.mod_lt _ hk⟩ := by rfl

@[simp, grind =] lemma torusModProj_apply {m n k : ℕ} (hk : 0 < k) (u : Fin m → Fin n)
    (i : Fin m) : (torusModProj hk u i).val = (u i).val % k := by rfl

/-- Pullback of a subset `S ⊆ Fin m → Fin k` along `torusModProj` to `Fin m → Fin n`. -/
def pullbackTorusFinset {m n k : ℕ} (hk : 0 < k) (S : Finset (Fin m → Fin k)) :
    Finset (Fin m → Fin n) :=
  Finset.univ.filter fun u ↦ torusModProj hk u ∈ S

lemma pullbackTorusFinset_def {m n k : ℕ} (hk : 0 < k) (S : Finset (Fin m → Fin k)) :
    pullbackTorusFinset (n := n) hk S =
      Finset.univ.filter fun u ↦ torusModProj hk u ∈ S := by rfl

@[simp, grind =] lemma mem_pullbackTorusFinset {m n k : ℕ} {hk : 0 < k}
    {S : Finset (Fin m → Fin k)} {u : Fin m → Fin n} :
    u ∈ pullbackTorusFinset (n := n) hk S ↔ torusModProj hk u ∈ S := by
  simp [pullbackTorusFinset_def]

private def torusDivModEquiv (m : ℕ) {q k : ℕ} (hq : 0 < q) (hk : 0 < k) :
    ((Fin m → Fin q) × (Fin m → Fin k)) ≃ (Fin m → Fin (q * k)) where
  toFun p i := ⟨(p.1 i).val * k + (p.2 i).val, by
    have h1 : (p.1 i).val * k + (p.2 i).val ≤ (q - 1) * k + (k - 1) :=
      Nat.add_le_add (Nat.mul_le_mul_right k (by have := (p.1 i).isLt; omega))
        (by have := (p.2 i).isLt; omega)
    have h2 : (q - 1) * k + k = q * k := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hq]
    omega⟩
  invFun u := (fun i ↦ ⟨(u i).val / k, Nat.div_lt_of_lt_mul (mul_comm q k ▸ (u i).isLt)⟩,
    torusModProj hk u)
  left_inv := fun ⟨_, x⟩ ↦ by
    ext i <;> dsimp [torusModProj]
    · rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt (x i).isLt, add_zero]
    · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (x i).isLt]
  right_inv u := funext fun i ↦ Fin.ext (by dsimp [torusModProj]; rw [mul_comm, Nat.div_add_mod])

private lemma torusModProj_torusDivModEquiv {m q k : ℕ} (hq : 0 < q) (hk : 0 < k)
    (b : Fin m → Fin q) (x : Fin m → Fin k) :
    torusModProj hk (torusDivModEquiv m hq hk (b, x)) = x :=
  congrArg Prod.snd ((torusDivModEquiv m hq hk).symm_apply_apply (b, x))

private lemma pullbackTorusFinset_eq_map {m q k : ℕ} (hq : 0 < q) (hk : 0 < k)
    (S : Finset (Fin m → Fin k)) :
    pullbackTorusFinset (n := q * k) hk S =
      ((Finset.univ : Finset (Fin m → Fin q)) ×ˢ S).map
        (torusDivModEquiv m hq hk).toEmbedding := by
  ext u; simp only [mem_pullbackTorusFinset, Finset.mem_map_equiv, Finset.mem_product,
    Finset.mem_univ, true_and]; rfl

private lemma card_pullbackTorusFinset_mul {m q k : ℕ} (hq : 0 < q) (hk : 0 < k)
    (S : Finset (Fin m → Fin k)) :
    #(pullbackTorusFinset (n := q * k) hk S) = q ^ m * #S := by
  rw [pullbackTorusFinset_eq_map hq hk, Finset.card_map, Finset.card_product, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Pulling back a balanced $2$-colouring of `Fin m → Fin k` to `Fin m → Fin n` (`0 < n`,
`k ∣ n`) yields a balanced $2$-colouring. -/
theorem isBalancedColoring_pullbackTorusFinset {m n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hdvd : k ∣ n) {R B : Finset (Fin m → Fin k)} (hbal : IsBalancedColoring R B) :
    IsBalancedColoring (pullbackTorusFinset (n := n) hk R)
      (pullbackTorusFinset (n := n) hk B) := by
  obtain ⟨q, hq_eq⟩ := hdvd; have hnq : n = q * k := hq_eq.trans (mul_comm k q); subst hnq
  have hq : 0 < q := Nat.pos_of_mul_pos_right hn
  exact isBalancedColoring_iff.mpr ⟨Finset.disjoint_left.mpr fun _ huR huB ↦
    hbal.not_mem_of_mem_left (mem_pullbackTorusFinset.mp huR) (mem_pullbackTorusFinset.mp huB),
    by ext u; simp [hbal.mem_or_mem (torusModProj hk u)],
    by rw [card_pullbackTorusFinset_mul hq hk, card_pullbackTorusFinset_mul hq hk, hbal.card_eq]⟩

private def modFin {N k : ℕ} (hk : 0 < k) (a : Fin N) : Fin k := ⟨a.val % k, Nat.mod_lt _ hk⟩

private lemma cycleGraph_neighborFinset_of_two_le {N : ℕ} [NeZero N] (hN : 2 ≤ N) (a : Fin N) :
    (cycleGraph N).neighborFinset a = {a - 1, a + 1} := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩; exact cycleGraph_neighborFinset

private lemma sub_one_ne_add_one_of_three_le {N : ℕ} [NeZero N] (hN : 3 ≤ N) (a : Fin N) :
    a - 1 ≠ a + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩; intro h
  have h1 := congrArg (· + 1) h; rw [sub_add_cancel, add_assoc] at h1
  have hval := congrArg Fin.val (show (1 + 1 : Fin (n + 3)) = 0 by
    simpa [add_sub_cancel_left] using (congrArg (fun x ↦ x - a) h1).symm)
  change 2 % (n + 3) = 0 at hval; rw [Nat.mod_eq_of_lt (by omega)] at hval; omega

private lemma cycleGraph_modFin_cover {q k : ℕ} (hk : 2 ≤ k) (hqk : 3 ≤ q * k) :
    ∃ c : ℕ, ((3 ≤ k ∧ c = 1) ∨ (k = 2 ∧ c = 2)) ∧
      (∀ a a' : Fin (q * k), (cycleGraph (q * k)).Adj a a' →
        (cycleGraph k).Adj (modFin (by omega) a) (modFin (by omega) a')) ∧
      (∀ a : Fin (q * k), ∀ b : Fin k, (cycleGraph k).Adj (modFin (by omega) a) b →
        #(((cycleGraph (q * k)).neighborFinset a).filter
          (fun a' ↦ modFin (by omega) a' = b)) = c) := by
  have : NeZero (q * k) := ⟨by omega⟩; have : NeZero k := ⟨by omega⟩
  have hk0 : 0 < k := by omega
  have hqk2 : 2 ≤ q * k := by omega
  have hadd : ∀ a b : Fin (q * k), modFin hk0 (a + b) = modFin hk0 a + modFin hk0 b := fun a b ↦
    Fin.ext (by change (a.val + b.val) % (q * k) % k = (a.val % k + b.val % k) % k
                rw [Nat.mod_mod_of_dvd _ ⟨q, mul_comm q k⟩, Nat.add_mod])
  have hone : modFin hk0 (1 : Fin (q * k)) = 1 := Fin.ext (by
    change (1 % (q * k)) % k = 1 % k; rw [Nat.mod_eq_of_lt hqk2, Nat.mod_eq_of_lt hk])
  have hp1 : ∀ a : Fin (q * k), modFin hk0 (a + 1) = modFin hk0 a + 1 := fun a ↦ by
    rw [hadd, hone]
  have hm1 : ∀ a : Fin (q * k), modFin hk0 (a - 1) = modFin hk0 a - 1 := fun a ↦
    eq_sub_of_add_eq (by simpa [sub_add_cancel] using (hp1 (a - 1)).symm)
  have hhom : ∀ a a' : Fin (q * k), (cycleGraph (q * k)).Adj a a' →
      (cycleGraph k).Adj (modFin hk0 a) (modFin hk0 a') := fun a a' hadj ↦ by
    have hmem : a' ∈ ({a - 1, a + 1} : Finset (Fin (q * k))) := by
      rw [← cycleGraph_neighborFinset_of_two_le hqk2 a, mem_neighborFinset]; exact hadj
    rw [← mem_neighborFinset, cycleGraph_neighborFinset_of_two_le hk]
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · exact Finset.mem_insert.mpr (Or.inl (hm1 a))
    · rw [Finset.mem_singleton.mp hmem']
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (hp1 a)))
  by_cases hk3 : 3 ≤ k
  · refine ⟨1, Or.inl ⟨hk3, rfl⟩, hhom, fun a b hadj ↦ ?_⟩
    have hne := sub_one_ne_add_one_of_three_le hk3 (modFin hk0 a)
    have hne_a := sub_one_ne_add_one_of_three_le hqk a
    have hb_mem : b = modFin hk0 a - 1 ∨ b = modFin hk0 a + 1 := by
      simpa [cycleGraph_neighborFinset_of_two_le hk] using (mem_neighborFinset _ _ _).mpr hadj
    rw [cycleGraph_neighborFinset_of_two_le hqk2 a, Finset.filter_insert, Finset.filter_singleton]
    rcases hb_mem with rfl | rfl <;> simp [hm1, hp1, hne, hne.symm]
  · obtain rfl : k = 2 := by omega
    have hf2 : ∀ x : Fin 2, x - 1 = x + 1 := fun x ↦ sub_eq_of_eq_add (Fin.ext (by
      change x.val = ((x.val + 1 % 2) % 2 + 1 % 2) % 2; omega))
    refine ⟨2, Or.inr ⟨rfl, rfl⟩, hhom, fun a b hadj ↦ ?_⟩
    have hb_mem : b = modFin hk0 a - 1 ∨ b = modFin hk0 a + 1 := by
      simpa [cycleGraph_neighborFinset_of_two_le hk] using (mem_neighborFinset _ _ _).mpr hadj
    obtain rfl : b = modFin hk0 a + 1 := hb_mem.elim (fun h ↦ h.trans (hf2 _)) id
    rw [cycleGraph_neighborFinset_of_two_le hqk2 a, Finset.filter_true_of_mem (fun x hx ↦ ?_),
      Finset.card_pair (sub_one_ne_add_one_of_three_le hqk a)]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rw [hm1 a, hf2]
    · rw [Finset.mem_singleton.mp hx', hp1 a]

private lemma boxPower_cover {m c : ℕ} {W' W : Type*} [Fintype W']
    [DecidableEq W'] [DecidableEq W] {H' : SimpleGraph W'} {H : SimpleGraph W}
    [DecidableRel H'.Adj] (π₁ : W' → W)
    (hhom : ∀ a a', H'.Adj a a' → H.Adj (π₁ a) (π₁ a'))
    (hdeg : ∀ a b, H.Adj (π₁ a) b → #((H'.neighborFinset a).filter (fun a' ↦ π₁ a' = b)) = c) :
    (∀ u u' : Fin m → W', (boxPower m H').Adj u u' →
      (boxPower m H).Adj (fun i ↦ π₁ (u i)) (fun i ↦ π₁ (u' i))) ∧
    (∀ u : Fin m → W', ∀ v : Fin m → W, (boxPower m H).Adj (fun i ↦ π₁ (u i)) v →
      #(((boxPower m H').neighborFinset u).filter (fun u' ↦ (fun i ↦ π₁ (u' i)) = v)) = c) := by
  refine ⟨fun u u' ⟨i, hadj, heq⟩ ↦ ⟨i, hhom _ _ hadj, fun j hj ↦ by dsimp; rw [heq j hj]⟩, ?_⟩
  intro u v ⟨i, hadj, heq⟩; rw [← hdeg (u i) (v i) hadj]
  refine (Finset.card_bij (fun a' _ ↦ Function.update u i a') ?_
    (fun _ _ _ _ h ↦ by simpa using congrFun h i) ?_).symm
  · intro a' ha'; obtain ⟨ha'N, ha'eq⟩ := Finset.mem_filter.mp ha'
    refine Finset.mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr
      ⟨i, by simpa using (mem_neighborFinset _ _ _).mp ha'N, fun j hj ↦ by simp [hj]⟩, ?_⟩
    ext j; by_cases hj : j = i
    · subst hj; simpa using ha'eq
    · simp [hj, heq j hj]
  · intro u' hu'; obtain ⟨hu'N, hu'eq⟩ := Finset.mem_filter.mp hu'
    obtain ⟨i', hadj', heq'⟩ := (mem_neighborFinset _ _ _).mp hu'N
    obtain rfl : i' = i := by
      by_contra hne; exact (hhom _ _ hadj').ne ((heq i' hne).trans (congrFun hu'eq i').symm)
    refine ⟨u' i', Finset.mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr hadj',
      congrFun hu'eq i'⟩, funext fun j ↦ ?_⟩
    by_cases hj : j = i' <;> simp [hj, heq']

private lemma card_rootedStayWalkFinset_cover {V' V : Type*} [Fintype V'] [Fintype V]
    [DecidableEq V'] [DecidableEq V] {G' : SimpleGraph V'} {G : SimpleGraph V}
    [DecidableRel G'.Adj] [DecidableRel G.Adj] (π : V' → V) {c : ℕ}
    (hhom : ∀ u' v', G'.Adj u' v' → G.Adj (π u') (π v'))
    (hdeg : ∀ u' v, G.Adj (π u') v → #((G'.neighborFinset u').filter (fun v' ↦ π v' = v)) = c)
    (t : ℕ) (S : Finset V) (u' : V') :
    #(rootedStayWalkFinset G' t (Finset.univ.filter fun x ↦ π x ∈ S) u') =
      c ^ t * #(rootedStayWalkFinset G t S (π u')) := by
  set S' := Finset.univ.filter fun x : V' ↦ π x ∈ S
  induction t generalizing u' with
  | zero =>
    by_cases hu : π u' ∈ S
    · rw [card_rootedStayWalkFinset_zero G' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩),
        card_rootedStayWalkFinset_zero G hu, pow_zero, one_mul]
    · rw [card_rootedStayWalkFinset_of_notMem G' 0 (fun h ↦ hu (Finset.mem_filter.mp h).2),
        card_rootedStayWalkFinset_of_notMem G 0 hu, mul_zero]
  | succ t ih =>
    by_cases hu : π u' ∈ S
    · rw [card_rootedStayWalkFinset_succ G' t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩),
        card_rootedStayWalkFinset_succ G t hu]
      have hbi : (G.neighborFinset (π u') ∩ S).biUnion
          (fun v ↦ (G'.neighborFinset u').filter (fun v' ↦ π v' = v)) =
          G'.neighborFinset u' ∩ S' := by
        ext v'; simp only [Finset.mem_biUnion, Finset.mem_inter, mem_neighborFinset,
          Finset.mem_filter, Finset.mem_univ, true_and, S']
        exact ⟨fun ⟨v, ⟨_, hvS⟩, hv'N, hπ⟩ ↦ ⟨hv'N, hπ ▸ hvS⟩,
          fun ⟨hv'N, hv'S⟩ ↦ ⟨π v', ⟨hhom _ _ hv'N, hv'S⟩, hv'N, rfl⟩⟩
      rw [← hbi, Finset.sum_biUnion, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [Finset.sum_congr rfl fun v' hv' ↦ by rw [ih v', (Finset.mem_filter.mp hv').2],
          Finset.sum_const, smul_eq_mul,
          hdeg u' v ((mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hv).1), pow_succ',
          mul_assoc]
      · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
          hne (((Finset.mem_filter.mp h₁).2).symm.trans (Finset.mem_filter.mp h₂).2)
    · rw [card_rootedStayWalkFinset_of_notMem G' (t + 1) (fun h ↦ hu (Finset.mem_filter.mp h).2),
        card_rootedStayWalkFinset_of_notMem G (t + 1) hu, mul_zero]

/-- Pulling back any subset `S ⊆ Fin m → Fin k` (`1 ≤ m`, `2 ≤ k`, `3 ≤ n`, `k ∣ n`) to
`Fin m → Fin n` preserves exact `t`-step stay probabilities on discrete tori. -/
theorem stayProb_pullbackTorusFinset {m n k : ℕ} (hm : 1 ≤ m) (hn : 3 ≤ n) (hk : 2 ≤ k)
    (hdvd : k ∣ n) (t : ℕ) (S : Finset (Fin m → Fin k)) :
    stayProb (torusGraph m n) t (pullbackTorusFinset (n := n) (by omega) S) =
      stayProb (torusGraph m k) t S := by
  obtain ⟨q, hq_eq⟩ := hdvd; have hnq : n = q * k := hq_eq.trans (mul_comm k q); subst hnq
  have hq0 : 0 < q := Nat.pos_of_mul_pos_right (by omega : 0 < q * k)
  have hk0 : 0 < k := by omega
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hemp : pullbackTorusFinset (m := m) (n := q * k) hk0 ∅ = ∅ := by ext u; simp
    simp [hemp]
  · have hcardS' := card_pullbackTorusFinset_mul hq0 hk0 S
    have hS' : (pullbackTorusFinset (n := q * k) hk0 S).Nonempty := by
      rw [← Finset.card_pos, hcardS']; exact Nat.mul_pos (Nat.pow_pos hq0) hS.card_pos
    obtain ⟨c, hc_cases, hhom1, hdeg1⟩ := cycleGraph_modFin_cover hk hn
    obtain ⟨hhom, hdeg⟩ := boxPower_cover (m := m) (modFin hk0) hhom1 hdeg1
    have hwalks : #(stayWalkFinset (torusGraph m (q * k)) t
        (pullbackTorusFinset (n := q * k) hk0 S)) =
        q ^ m * c ^ t * #(stayWalkFinset (torusGraph m k) t S) := by
      rw [card_stayWalkFinset_eq_sum_rooted, card_stayWalkFinset_eq_sum_rooted,
        Finset.sum_congr (pullbackTorusFinset_eq_map hq0 hk0 S) fun _ _ ↦ rfl,
        Finset.sum_map, Finset.sum_product]
      have hinner : ∀ b ∈ (Finset.univ : Finset (Fin m → Fin q)), ∑ x ∈ S,
          #(rootedStayWalkFinset (torusGraph m (q * k)) t
            (pullbackTorusFinset (n := q * k) hk0 S)
            ((torusDivModEquiv m hq0 hk0).toEmbedding (b, x))) =
          c ^ t * ∑ x ∈ S, #(rootedStayWalkFinset (torusGraph m k) t S x) := fun b _ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hcov := card_rootedStayWalkFinset_cover (G' := torusGraph m (q * k))
          (G := torusGraph m k) (torusModProj hk0) hhom hdeg t S
          (torusDivModEquiv m hq0 hk0 (b, x))
        rw [torusModProj_torusDivModEquiv] at hcov
        rw [pullbackTorusFinset_def, Equiv.coe_toEmbedding, ← hcov]; congr 1
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin, smul_eq_mul, mul_assoc]
    rw [stayProb_eq_card_stayWalkFinset (isRegularOfDegree_torusGraph hn) (by omega) hS' t,
      hwalks, hcardS']
    have hqm_ne : ((q : ℝ) ^ m) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hq0.ne')
    rcases hc_cases with ⟨hk3, rfl⟩ | ⟨rfl, rfl⟩
    · rw [stayProb_eq_card_stayWalkFinset (isRegularOfDegree_torusGraph hk3) (by omega) hS t]
      push_cast; rw [one_pow, mul_one, mul_assoc ((q : ℝ) ^ m), mul_div_mul_left _ _ hqm_ne]
    · rw [stayProb_eq_card_stayWalkFinset (isRegularOfDegree_torusGraph_two m) hm hS t]
      push_cast; rw [mul_pow 2 (m : ℝ) t]
      have hden : (q : ℝ) ^ m * (#S : ℝ) * ((2 : ℝ) ^ t * (m : ℝ) ^ t) =
          ((q : ℝ) ^ m * (2 : ℝ) ^ t) * ((#S : ℝ) * (m : ℝ) ^ t) := by ring
      rw [hden, mul_div_mul_left _ _ (mul_ne_zero hqm_ne (pow_ne_zero t two_ne_zero))]

private lemma two_le_of_isBalancedColoring_torus {m : ℕ} {k : ℕ+}
    {R B : Finset (Fin m → Fin k)} (hbal : IsBalancedColoring R B) : 2 ≤ (k : ℕ) := by
  by_contra! h; have hk1 : (k : ℕ) = 1 := by have := k.pos; omega
  have heven := hbal.even_card; simp [hk1] at heven

/-- On `torusSeq m` with `1 ≤ m`, membership in `asymptoticStepTransitSet t (torusSeq m)` is
equivalent to achieving `stayProbPair` arbitrarily close to `p` for arbitrarily large side lengths
`k ≥ K`. -/
theorem mem_asymptoticStepTransitSet_torusSeq_iff_atTop {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (p : ℝ × ℝ) :
    p ∈ asymptoticStepTransitSet t (torusSeq m) ↔
      ∀ ε > 0, ∀ K : ℕ+, ∃ k ≥ K, ∃ R B : Finset (Fin m → Fin k), IsBalancedColoring R B ∧
        |stayProb (torusSeq m k) t R - p.1| < ε ∧ |stayProb (torusSeq m k) t B - p.2| < ε := by
  refine ⟨fun hp ε hε K ↦ ?_, fun h ↦ mem_asymptoticStepTransitSet_iff.mpr fun ε hε ↦
    let ⟨k, _, R, B, hbal, hR, hB⟩ := h ε hε 1; ⟨k, R, B, hbal, hR, hB⟩⟩
  obtain ⟨k₀, R₀, B₀, hbal₀, hR₀, hB₀⟩ := mem_asymptoticStepTransitSet_iff.mp hp ε hε
  have hk₀_ge := two_le_of_isBalancedColoring_torus hbal₀
  let q : ℕ := max (K : ℕ) 2
  have hqk : 3 ≤ q * (k₀ : ℕ) := by have : 2 ≤ q := le_max_right _ _; nlinarith
  have hdvd : (k₀ : ℕ) ∣ q * (k₀ : ℕ) := ⟨q, mul_comm _ _⟩
  refine ⟨⟨q * k₀, by positivity⟩,
    (le_max_left (K : ℕ) 2).trans (Nat.le_mul_of_pos_right q k₀.pos),
    pullbackTorusFinset (n := q * k₀) k₀.pos R₀, pullbackTorusFinset (n := q * k₀) k₀.pos B₀,
    isBalancedColoring_pullbackTorusFinset (by positivity) k₀.pos hdvd hbal₀, ?_, ?_⟩
  · change |stayProb (torusGraph m (q * k₀)) t (pullbackTorusFinset k₀.pos R₀) - p.1| < ε
    rwa [stayProb_pullbackTorusFinset hm hqk hk₀_ge hdvd t R₀]
  · change |stayProb (torusGraph m (q * k₀)) t (pullbackTorusFinset k₀.pos B₀) - p.2| < ε
    rwa [stayProb_pullbackTorusFinset hm hqk hk₀_ge hdvd t B₀]

/-- Two-step specialization of `mem_asymptoticStepTransitSet_torusSeq_iff_atTop`. -/
theorem mem_asymptoticTransitSet_torusSeq_iff_atTop {m : ℕ} (hm : 1 ≤ m) (p : ℝ × ℝ) :
    p ∈ asymptoticTransitSet (torusSeq m) ↔
      ∀ ε > 0, ∀ K : ℕ+, ∃ k ≥ K, ∃ R B : Finset (Fin m → Fin k), IsBalancedColoring R B ∧
        |stayProb (torusSeq m k) 2 R - p.1| < ε ∧ |stayProb (torusSeq m k) 2 B - p.2| < ε := by
  rw [asymptoticTransitSet_def]; exact mem_asymptoticStepTransitSet_torusSeq_iff_atTop hm 2 p

end TorusCoveringPullbacks

/-! ### 3. Convexity of Torus Asymptotic Transit Sets -/

section TorusConvexity

/-- In dimension `m = 0`, `Fin 0 → Fin k` has odd cardinality `1`, so no balanced $2$-colouring
exists and `asymptoticStepTransitSet t (torusSeq 0)` is empty. -/
theorem asymptoticStepTransitSet_torusSeq_zero (t : ℕ) :
    asymptoticStepTransitSet t (torusSeq 0) = ∅ := by
  ext p; simp only [mem_asymptoticStepTransitSet_iff, Set.mem_empty_iff_false, iff_false,
    not_forall]
  refine ⟨1, zero_lt_one, ?_⟩; rintro ⟨_, _, _, hbal, _, _⟩
  have heven := hbal.even_card; simp at heven

private def blockGluedFinset {m N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (B_lt : Finset (Fin m → Fin N)) (S₁ S₂ : Finset (Fin m → Fin k)) :
    Finset (Fin m → Fin (N * k)) :=
  ((B_lt ×ˢ S₁) ∪ (B_ltᶜ ×ˢ S₂)).map (torusDivModEquiv m hN hk).toEmbedding

private lemma mem_blockGluedFinset_iff {m N k : ℕ} {hN : 0 < N} {hk : 0 < k}
    {B_lt : Finset (Fin m → Fin N)} {S₁ S₂ : Finset (Fin m → Fin k)} {u : Fin m → Fin (N * k)} :
    u ∈ blockGluedFinset hN hk B_lt S₁ S₂ ↔ ((torusDivModEquiv m hN hk).symm u).2 ∈
      if ((torusDivModEquiv m hN hk).symm u).1 ∈ B_lt then S₁ else S₂ := by
  simp only [blockGluedFinset, Finset.mem_map_equiv, Finset.mem_union, Finset.mem_product,
    Finset.mem_compl]; split_ifs with hb <;> simp [hb]

private lemma card_rootedStayWalkFinset_block_interior {m N k : ℕ} (hN : 0 < N) (hk : 3 ≤ k)
    (B_lt : Finset (Fin m → Fin N)) (S₁ S₂ : Finset (Fin m → Fin k)) :
    ∀ (s : ℕ) (b : Fin m → Fin N) {x : Fin m → Fin k}, x ∈ torusInteriorFinset m k s →
      #(rootedStayWalkFinset (torusGraph m (N * k)) s (blockGluedFinset hN (by omega) B_lt S₁ S₂)
        (torusDivModEquiv m hN (by omega) (b, x))) =
        #(rootedStayWalkFinset (torusGraph m k) s (if b ∈ B_lt then S₁ else S₂) x) := by
  let e := torusDivModEquiv m hN (by omega : 0 < k)
  let C (b : Fin m → Fin N) := if b ∈ B_lt then S₁ else S₂
  set S := blockGluedFinset hN (by omega : 0 < k) B_lt S₁ S₂
  have hmem_eb : ∀ b x, e (b, x) ∈ S ↔ x ∈ C b := fun b x ↦ by
    rw [mem_blockGluedFinset_iff, e.symm_apply_apply]
  intro s; induction s with
  | zero =>
    intro b x _; by_cases hxC : x ∈ C b
    · rw [card_rootedStayWalkFinset_zero _ ((hmem_eb b x).mpr hxC),
        card_rootedStayWalkFinset_zero _ hxC]
    · rw [card_rootedStayWalkFinset_of_notMem _ 0 (mt (hmem_eb b x).mp hxC),
        card_rootedStayWalkFinset_of_notMem _ 0 hxC]
  | succ s ih =>
    intro b x hx; by_cases hxC : x ∈ C b
    · rw [card_rootedStayWalkFinset_succ _ s ((hmem_eb b x).mpr hxC),
        card_rootedStayWalkFinset_succ _ s hxC]
      have hx_all := (Finset.mem_filter.mp hx).2
      have hx1 : x ∈ torusInteriorFinset m k 1 := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun i ↦ ⟨by have := (hx_all i).1; omega,
          by have := (hx_all i).2; omega⟩⟩
      have hu1 : e (b, x) ∈ torusInteriorFinset m (N * k) 1 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
        have hb_lt := (b i).isLt; have := hx_all i
        change 1 ≤ (b i).val * k + (x i).val ∧ (b i).val * k + (x i).val + 1 < N * k
        have : (b i).val * k + k ≤ N * k := by
          simpa [Nat.add_one_mul] using Nat.mul_le_mul_right k hb_lt
        omega
      refine (Finset.sum_bij (fun x' _ ↦ e (b, x')) ?_
        (fun _ _ _ _ h ↦ (Prod.mk.inj (e.injective h)).2) ?_ ?_).symm
      · intro x' hx'; obtain ⟨hx'N, hx'C⟩ := Finset.mem_inter.mp hx'
        obtain ⟨i, hstep, heq⟩ :=
          (torusGraph_adj_of_interior hx1).mp ((mem_neighborFinset _ _ _).mp hx'N)
        refine Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr
          ((torusGraph_adj_of_interior hu1).mpr ⟨i, ?_, fun j hj ↦ Fin.ext ?_⟩),
          (hmem_eb b x').mpr hx'C⟩
        · change ((b i).val * k + (x' i).val) + 1 = (b i).val * k + (x i).val ∨
            ((b i).val * k + (x i).val) + 1 = (b i).val * k + (x' i).val; omega
        · change (b j).val * k + (x j).val = (b j).val * k + (x' j).val; rw [heq j hj]
      · intro u' hu'; obtain ⟨hu'N, hu'S⟩ := Finset.mem_inter.mp hu'
        obtain ⟨i, hstep, heq⟩ :=
          (torusGraph_adj_of_interior hu1).mp ((mem_neighborFinset _ _ _).mp hu'N)
        have hbi : (e.symm u').1 = b := by
          ext j; change (u' j).val / k = (b j).val
          by_cases hj : j = i
          · subst hj; have := hx_all j
            change (u' j).val + 1 = (b j).val * k + (x j).val ∨
              (b j).val * k + (x j).val + 1 = (u' j).val at hstep
            have hdiv : (u' j).val = k * (b j).val + ((u' j).val - (b j).val * k) ∧
                (u' j).val - (b j).val * k < k :=
              ⟨by have := mul_comm (b j).val k; omega, by omega⟩
            rw [hdiv.1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hdiv.2, add_zero]
          · rw [← heq j hj]; exact congrArg (fun p ↦ (p.1 j).val) (e.symm_apply_apply (b, x))
        let x' := (e.symm u').2
        have hu'_eq : e (b, x') = u' := by
          rw [show (b, x') = e.symm u' from Prod.ext hbi.symm rfl, e.apply_symm_apply]
        refine ⟨x', Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr
          ((torusGraph_adj_of_interior hx1).mpr ⟨i, ?_, fun j hj ↦ Fin.ext ?_⟩),
          (hmem_eb b x').mp (hu'_eq ▸ hu'S)⟩, hu'_eq⟩
        · rw [← hu'_eq] at hstep
          change ((b i).val * k + (x' i).val) + 1 = (b i).val * k + (x i).val ∨
            ((b i).val * k + (x i).val) + 1 = (b i).val * k + (x' i).val at hstep; omega
        · rw [← hu'_eq] at heq; have hj_eq := congrArg Fin.val (heq j hj)
          change (b j).val * k + (x j).val = (b j).val * k + (x' j).val at hj_eq; omega
      · exact fun _ hx' ↦ (ih b (mem_torusInteriorFinset_of_adj hx
          ((mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hx').1))).symm
    · rw [card_rootedStayWalkFinset_of_notMem _ (s + 1) (mt (hmem_eb b x).mp hxC),
        card_rootedStayWalkFinset_of_notMem _ (s + 1) hxC]

private lemma stayProb_blockGluing_approx {m N k : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) (hk : 3 ≤ k)
    (t : ℕ) (B_lt : Finset (Fin m → Fin N)) (S₁ S₂ : Finset (Fin m → Fin k))
    (hS₁ : 2 * #S₁ = k ^ m) (hS₂ : 2 * #S₂ = k ^ m) :
    let S := blockGluedFinset (by omega : 0 < N) (by omega : 0 < k) B_lt S₁ S₂
    2 * #S = (N * k) ^ m ∧ |stayProb (torusGraph m (N * k)) t S -
      (((#B_lt : ℝ) / (N : ℝ) ^ m) * stayProb (torusGraph m k) t S₁ +
        (1 - (#B_lt : ℝ) / (N : ℝ) ^ m) * stayProb (torusGraph m k) t S₂)| ≤
      (4 * (m : ℝ) * t) / k := by
  dsimp only
  set S := blockGluedFinset (by omega : 0 < N) (by omega : 0 < k) B_lt S₁ S₂ with hS_def
  let e := torusDivModEquiv m (by omega : 0 < N) (by omega : 0 < k)
  have hS₁_pos : 0 < #S₁ := by have := Nat.pow_pos (by omega : 0 < k) (n := m); omega
  have hS₁₂ : #S₂ = #S₁ := by omega
  have hdisj : Disjoint (B_lt ×ˢ S₁) (B_ltᶜ ×ˢ S₂) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    Finset.mem_compl.mp (Finset.mem_product.mp h2).1 (Finset.mem_product.mp h1).1
  have hcardS : #S = N ^ m * #S₁ := by
    rw [hS_def, blockGluedFinset, Finset.card_map, Finset.card_union_of_disjoint hdisj,
      Finset.card_product, Finset.card_product, hS₁₂, ← Nat.add_mul, Finset.card_add_card_compl,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  refine ⟨by rw [hcardS, mul_pow, show 2 * (N ^ m * #S₁) = N ^ m * (2 * #S₁) by ring, hS₁], ?_⟩
  have hNk3 : 3 ≤ N * k := by nlinarith
  have hreg_Nk := isRegularOfDegree_torusGraph (m := m) hNk3
  have hreg_k := isRegularOfDegree_torusGraph (m := m) hk
  have hS_ne : S.Nonempty := Finset.card_pos.mp
    (by rw [hcardS]; exact Nat.mul_pos (Nat.pow_pos hN) hS₁_pos)
  let bad_big := ((Finset.univ : Finset (Fin m → Fin N)) ×ˢ
    (torusInteriorFinset m k t)ᶜ).map e.toEmbedding
  let f (u : Fin m → Fin (N * k)) : ℝ := (#(rootedStayWalkFinset (torusGraph m k) t
    (if (e.symm u).1 ∈ B_lt then S₁ else S₂) (e.symm u).2) : ℝ)
  have hprob := abs_stayProb_sub_le hreg_Nk (by omega) hS_ne bad_big t f
    (fun u _ ↦ ⟨Nat.cast_nonneg _, by
      rw [← Nat.cast_pow]; exact Nat.cast_le.mpr (card_rootedStayWalkFinset_le hreg_k t _ _)⟩)
    (fun u _ hnot ↦ by
      have hx_int : (e.symm u).2 ∈ torusInteriorFinset m k t := by
        simpa [bad_big, Finset.mem_map_equiv] using hnot
      have hblk := card_rootedStayWalkFinset_block_interior (by omega : 0 < N) hk B_lt S₁ S₂ t
        (e.symm u).1 hx_int
      rw [Prod.mk.eta, e.apply_symm_apply] at hblk; exact congrArg Nat.cast hblk)
  have hsum_f : ∑ u ∈ S, f u = (#B_lt : ℝ) * #(stayWalkFinset (torusGraph m k) t S₁) +
      (#(B_ltᶜ) : ℝ) * #(stayWalkFinset (torusGraph m k) t S₂) := by
    rw [hS_def, blockGluedFinset, Finset.sum_map, Finset.sum_union hdisj,
      Finset.sum_product, Finset.sum_product]
    have h1 : ∑ b ∈ B_lt, ∑ x ∈ S₁, f (e.toEmbedding (b, x)) =
        (#B_lt : ℝ) * #(stayWalkFinset (torusGraph m k) t S₁) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (#(stayWalkFinset (torusGraph m k) t S₁) : ℝ))
        fun b hb ↦ ?_, Finset.sum_const, nsmul_eq_mul]
      rw [card_stayWalkFinset_eq_sum_rooted, Nat.cast_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [f, e, hb]
    have h2 : ∑ b ∈ B_ltᶜ, ∑ x ∈ S₂, f (e.toEmbedding (b, x)) =
        (#(B_ltᶜ) : ℝ) * #(stayWalkFinset (torusGraph m k) t S₂) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (#(stayWalkFinset (torusGraph m k) t S₂) : ℝ))
        fun b hb ↦ ?_, Finset.sum_const, nsmul_eq_mul]
      rw [card_stayWalkFinset_eq_sum_rooted, Nat.cast_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [f, e, Finset.mem_compl.mp hb]
    rw [h1, h2]
  have hcompl_real : (#(B_ltᶜ) : ℝ) = (N : ℝ) ^ m - #B_lt := by
    have hle : #B_lt ≤ N ^ m := by
      simpa [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ B_lt
    rw [Finset.card_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_sub hle, Nat.cast_pow]
  have hNm_ne : (N : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega))
  have hideal : (∑ u ∈ S, f u) / (#S * ((2 * m : ℕ) : ℝ) ^ t) =
      ((#B_lt : ℝ) / (N : ℝ) ^ m) * stayProb (torusGraph m k) t S₁ +
        (1 - (#B_lt : ℝ) / (N : ℝ) ^ m) * stayProb (torusGraph m k) t S₂ := by
    rw [hsum_f, hcompl_real, hcardS,
      stayProb_eq_card_stayWalkFinset hreg_k (by omega) (Finset.card_pos.mp hS₁_pos) t,
      stayProb_eq_card_stayWalkFinset hreg_k (by omega) (Finset.card_pos.mp (hS₁₂ ▸ hS₁_pos)) t,
      hS₁₂, show 1 - (#B_lt : ℝ) / (N : ℝ) ^ m = ((N : ℝ) ^ m - #B_lt) / (N : ℝ) ^ m by
        rw [sub_div, div_self hNm_ne]]
    push_cast; ring
  rw [← hideal]; refine hprob.trans ?_
  have hbad_le : (#bad_big : ℝ) ≤ (N : ℝ) ^ m * (2 * (m : ℝ) * t * (k : ℝ) ^ (m - 1)) := by
    rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast card_compl_torusInteriorFinset_le hm t) (by positivity)
  have h2S₁_real : 2 * (#S₁ : ℝ) = (k : ℝ) * (k : ℝ) ^ (m - 1) := by
    have hk_pow : k ^ m = k * k ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    exact_mod_cast hS₁.trans hk_pow
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS_ne.card_pos
  rw [div_le_div_iff₀ hS_pos (by positivity : (0 : ℝ) < k)]
  calc (#bad_big : ℝ) * k ≤ (N : ℝ) ^ m * (2 * (m : ℝ) * t * (k : ℝ) ^ (m - 1)) * k := by gcongr
    _ = 4 * (m : ℝ) * t * #S := by
          rw [hcardS]; push_cast
          linear_combination 2 * (m : ℝ) * t * (N : ℝ) ^ m * h2S₁_real.symm

private lemma convex_approx_bound {P x₁ x₂ q₁ q₂ a b w δ ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hδ : δ = ε / 4) (hε : 0 < ε)
    (hx₁ : 0 ≤ x₁ ∧ x₁ ≤ 1) (hx₂ : 0 ≤ x₂ ∧ x₂ ≤ 1)
    (hq₁ : |x₁ - q₁| < δ) (hq₂ : |x₂ - q₂| < δ) (hw : |w - a| < δ)
    (hgl : |P - (w * x₁ + (1 - w) * x₂)| < δ) : |P - (a * q₁ + b * q₂)| < ε := by
  have hid : P - (a * q₁ + b * q₂) =
      (P - (w * x₁ + (1 - w) * x₂)) + a * (x₁ - q₁) + b * (x₂ - q₂) + (w - a) * (x₁ - x₂) := by
    linear_combination -x₂ * hab
  have hw_prod : |(w - a) * (x₁ - x₂)| ≤ δ := by
    rw [abs_mul]; have : |x₁ - x₂| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [hw.le, abs_nonneg (w - a)]
  obtain ⟨_, _⟩ := abs_lt.mp hq₁; obtain ⟨_, _⟩ := abs_lt.mp hq₂
  obtain ⟨_, _⟩ := abs_lt.mp hgl; obtain ⟨_, _⟩ := abs_le.mp hw_prod
  rw [hid, abs_lt]; exact ⟨by nlinarith, by nlinarith⟩

/-- For all `t, m : ℕ`, the `t`-step asymptotic transit set
`asymptoticStepTransitSet t (torusSeq m)` of the `m`-dimensional discrete torus sequence is convex
in $\mathbb{R}^2$. -/
theorem convex_asymptoticStepTransitSet_torusSeq (t m : ℕ) :
    Convex ℝ (asymptoticStepTransitSet t (torusSeq m)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [asymptoticStepTransitSet_torusSeq_zero]; exact convex_empty
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hp₂
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · rw [add_zero] at hab; subst hab; simpa using hp₁
      · refine mem_asymptoticStepTransitSet_iff.mpr fun ε hε ↦ ?_
        set δ : ℝ := ε / 4; have hδ : 0 < δ := by positivity
        obtain ⟨k₁, R₁, B₁, hbal₁, hR₁, hB₁⟩ := mem_asymptoticStepTransitSet_iff.mp hp₁ δ hδ
        obtain ⟨k₂, R₂, B₂, hbal₂, hR₂, hB₂⟩ := mem_asymptoticStepTransitSet_iff.mp hp₂ δ hδ
        have hk₁ := two_le_of_isBalancedColoring_torus hbal₁
        have hk₂ := two_le_of_isBalancedColoring_torus hbal₂
        obtain ⟨M₀, hM₀⟩ := exists_nat_gt (4 * (m : ℝ) * t / δ)
        let M : ℕ := M₀ + 1; let k : ℕ := 2 * M * k₁ * k₂
        have hk3 : 3 ≤ k := (by omega : 3 ≤ 2 * (M₀ + 1) * 2 * 2).trans
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ hk₁) hk₂)
        have hdvd₁ : (k₁ : ℕ) ∣ k := ⟨2 * M * k₂, by dsimp only [k]; ring⟩
        have hdvd₂ : (k₂ : ℕ) ∣ k := ⟨2 * M * k₁, by dsimp only [k]; ring⟩
        have herr_k : 4 * (m : ℝ) * t / k < δ := by
          have hM_le : M ≤ k := by
            calc M ≤ M * (2 * (k₁ : ℕ) * k₂) := Nat.le_mul_of_pos_right M (by positivity)
              _ = k := by dsimp only [k]; ring
          have hkM : 4 * (m : ℝ) * t / δ < k := hM₀.trans (Nat.cast_lt.mpr (by omega : M₀ < k))
          exact (div_lt_iff₀ (by positivity : (0 : ℝ) < k)).mpr
            (by linarith [(div_lt_iff₀ hδ).mp hkM])
        let R₁' := pullbackTorusFinset (n := k) k₁.pos R₁
        let B₁' := pullbackTorusFinset (n := k) k₁.pos B₁
        let R₂' := pullbackTorusFinset (n := k) k₂.pos R₂
        let B₂' := pullbackTorusFinset (n := k) k₂.pos B₂
        have hbal₁' := isBalancedColoring_pullbackTorusFinset (by omega) k₁.pos hdvd₁ hbal₁
        have hbal₂' := isBalancedColoring_pullbackTorusFinset (by omega) k₂.pos hdvd₂ hbal₂
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
        let N : ℕ := N₀ + 1; have hN_pos : 1 ≤ N := by omega
        let s : ℕ := ⌊a * ((N : ℝ) ^ m)⌋₊
        have hs_le : s ≤ N ^ m := Nat.floor_le_of_le (by
          calc a * (N : ℝ) ^ m ≤ 1 * (N : ℝ) ^ m := by gcongr; linarith
            _ = ((N ^ m : ℕ) : ℝ) := by push_cast; ring)
        let eN : (Fin m → Fin N) ≃ Fin (N ^ m) := (Fintype.equivFin (Fin m → Fin N)).trans
          (finCongr (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]))
        let B_lt : Finset (Fin m → Fin N) := Finset.univ.filter fun b₀ ↦ (eN b₀).val < s
        have hcard_lt : #B_lt = s := by
          rw [← card_filter_lt_fin (N ^ m) s hs_le]
          exact Finset.card_bij (fun b₀ _ ↦ eN b₀)
            (fun _ hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
            (fun _ _ _ _ h ↦ eN.injective h)
            fun j hj ↦ ⟨eN.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa using (Finset.mem_filter.mp hj).2⟩, eN.apply_symm_apply j⟩
        have hw_approx : |(#B_lt : ℝ) / (N : ℝ) ^ m - a| < δ := by
          rw [hcard_lt]
          have hNm_pos : (0 : ℝ) < (N : ℝ) ^ m := by positivity
          have hfl_le : (s : ℝ) ≤ a * (N : ℝ) ^ m := Nat.floor_le (by positivity)
          have hlt_fl : a * (N : ℝ) ^ m < (s : ℝ) + 1 := Nat.lt_floor_add_one _
          have hN_le_Nm : (N : ℝ) ≤ (N : ℝ) ^ m := by
            rw [← Nat.cast_pow]; exact Nat.cast_le.mpr (Nat.le_self_pow hm.ne' N)
          have h2 : 1 / δ < (N : ℝ) ^ m :=
            (hN₀.trans (Nat.cast_lt.mpr (Nat.lt_succ_self N₀))).trans_le hN_le_Nm
          have hinv : 1 / (N : ℝ) ^ m < δ :=
            (div_lt_iff₀ hNm_pos).mpr (by linarith [(div_lt_iff₀ hδ).mp h2])
          rw [abs_lt]; refine ⟨?_, by linarith [(div_le_iff₀ hNm_pos).mpr hfl_le]⟩
          have hsub : (a * (N : ℝ) ^ m - 1) / (N : ℝ) ^ m < (s : ℝ) / (N : ℝ) ^ m :=
            (div_lt_div_iff_of_pos_right hNm_pos).mpr (by linarith)
          rw [sub_div, mul_div_cancel_right₀ a hNm_pos.ne'] at hsub; linarith
        let R := blockGluedFinset (by omega : 0 < N) (by omega : 0 < k) B_lt R₁' R₂'
        let B := blockGluedFinset (by omega : 0 < N) (by omega : 0 < k) B_lt B₁' B₂'
        obtain ⟨h2R, hR_gl⟩ := stayProb_blockGluing_approx hm hN_pos hk3 t B_lt R₁' R₂'
          (by simpa using hbal₁'.two_mul_card_left) (by simpa using hbal₂'.two_mul_card_left)
        obtain ⟨h2B, hB_gl⟩ := stayProb_blockGluing_approx hm hN_pos hk3 t B_lt B₁' B₂'
          (by simpa using hbal₁'.two_mul_card_right) (by simpa using hbal₂'.two_mul_card_right)
        have hbal : IsBalancedColoring R B := by
          refine isBalancedColoring_iff.mpr ⟨Finset.disjoint_left.mpr fun u huR huB ↦ ?_,
            by ext u; simp only [Finset.mem_union, Finset.mem_univ, iff_true, R, B,
                 mem_blockGluedFinset_iff]; split_ifs
               · exact hbal₁'.mem_or_mem _
               · exact hbal₂'.mem_or_mem _,
            Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (h2R.trans h2B.symm)⟩
          rw [mem_blockGluedFinset_iff] at huR huB; split_ifs at huR huB
          · exact hbal₁'.not_mem_of_mem_left huR huB
          · exact hbal₂'.not_mem_of_mem_left huR huB
        refine ⟨⟨N * k, Nat.mul_pos (by omega) (by omega)⟩, R, B, hbal, ?_, ?_⟩
        · change |stayProb (torusGraph m (N * k)) t R - (a * p₁.1 + b * p₂.1)| < ε
          rw [stayProb_pullbackTorusFinset hm hk3 hk₁ hdvd₁ t R₁,
            stayProb_pullbackTorusFinset hm hk3 hk₂ hdvd₂ t R₂] at hR_gl
          exact convex_approx_bound ha hb hab rfl hε
            ⟨stayProb_nonneg _ t R₁, stayProb_le_one _ t R₁⟩
            ⟨stayProb_nonneg _ t R₂, stayProb_le_one _ t R₂⟩
            hR₁ hR₂ hw_approx (hR_gl.trans_lt herr_k)
        · change |stayProb (torusGraph m (N * k)) t B - (a * p₁.2 + b * p₂.2)| < ε
          rw [stayProb_pullbackTorusFinset hm hk3 hk₁ hdvd₁ t B₁,
            stayProb_pullbackTorusFinset hm hk3 hk₂ hdvd₂ t B₂] at hB_gl
          exact convex_approx_bound ha hb hab rfl hε
            ⟨stayProb_nonneg _ t B₁, stayProb_le_one _ t B₁⟩
            ⟨stayProb_nonneg _ t B₂, stayProb_le_one _ t B₂⟩
            hB₁ hB₂ hw_approx (hB_gl.trans_lt herr_k)

/-- For every dimension `m : ℕ`, the $2$-step asymptotic transit set
`asymptoticTransitSet (torusSeq m)` of the discrete torus sequence is convex in $\mathbb{R}^2$. -/
theorem convex_asymptoticTransitSet_torusSeq (m : ℕ) :
    Convex ℝ (asymptoticTransitSet (torusSeq m)) := by
  rw [asymptoticTransitSet_def]; exact convex_asymptoticStepTransitSet_torusSeq 2 m

end TorusConvexity

/-! ### 4. Finite Independent Exact $r$-Cover Density and Divisibility -/

section FiniteExactCovers

/-- On a finite `d`-regular graph, any independent subset `S` satisfies
`#(G.edgeBoundaryFinset S) = d * #S`. -/
theorem card_edgeBoundaryFinset_of_isIndepSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {S : Finset V} (hind : G.IsIndepSet (S : Set V)) :
    #(G.edgeBoundaryFinset S) = d * #S := by
  have hsum := internalDegreeSum_add_card_edgeBoundaryFinset hreg S
  have hzero : internalDegreeSum G S = 0 := by
    rw [internalDegreeSum_def]
    exact Finset.sum_eq_zero fun v hv ↦
      inducedDegree_eq_zero_iff.mpr fun u hu hadj ↦ hind hv hu hadj.ne hadj
  omega

/-- Double-counting identity `(d + r) * #S = r * Fintype.card V` for any finite independent exact
`r`-cover `S` of a `d`-regular graph `G`. -/
theorem add_mul_card_eq_of_isIndepExactCover {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d r : ℕ} (hreg : G.IsRegularOfDegree d)
    {S : Finset V} (hcov : IsIndepExactCover G r (S : Set V)) :
    (d + r) * #S = r * Fintype.card V := by
  classical
  obtain ⟨hind, hexact⟩ := isIndepExactCover_coe_iff.mp hcov
  have hbd_S := card_edgeBoundaryFinset_of_isIndepSet hreg hind
  have hbd_compl := sum_inducedDegree_compl_eq_card_edgeBoundaryFinset G Sᶜ
  rw [compl_compl, G.edgeBoundaryFinset_compl, hbd_S,
    Finset.sum_congr rfl fun v hv ↦ hexact v (Finset.mem_compl.mp hv), Finset.sum_const,
    Finset.card_compl, smul_eq_mul] at hbd_compl
  have hle : #S ≤ Fintype.card V := Finset.card_le_univ S
  calc (d + r) * #S = d * #S + r * #S := Nat.add_mul d r #S
    _ = (Fintype.card V - #S) * r + #S * r := by rw [← hbd_compl, mul_comm r #S]
    _ = r * Fintype.card V := by rw [← Nat.add_mul, Nat.sub_add_cancel hle, mul_comm]

/-- Divisibility condition `(d + r) ∣ r * Fintype.card V` forced by an independent exact `r`-cover
on a finite `d`-regular graph `G`. -/
theorem dvd_mul_card_of_isIndepExactCover {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d r : ℕ} (hreg : G.IsRegularOfDegree d)
    {S : Finset V} (hcov : IsIndepExactCover G r (S : Set V)) :
    d + r ∣ r * Fintype.card V :=
  ⟨#S, (add_mul_card_eq_of_isIndepExactCover hreg hcov).symm⟩

/-- Exact vertex density `#S / |V| = r / (d + r)` of an independent exact `r`-cover `S` on a
finite nonempty `d`-regular graph `G` with `0 < d + r`. -/
theorem density_of_isIndepExactCover {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d r : ℕ} (hreg : G.IsRegularOfDegree d)
    (hdr : 0 < d + r) {S : Finset V} (hcov : IsIndepExactCover G r (S : Set V)) :
    (#S : ℝ) / Fintype.card V = (r : ℝ) / (d + r) := by
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hdr_ne : (d : ℝ) + r ≠ 0 := by exact_mod_cast hdr.ne'
  have hid : ((d : ℝ) + r) * #S = r * Fintype.card V := by
    exact_mod_cast add_mul_card_eq_of_isIndepExactCover hreg hcov
  rw [div_eq_div_iff hcard_ne hdr_ne]; linarith

end FiniteExactCovers

/-! ### 5. Lattice Exact $r$-Covers and Torus Asymptotic Transit Points -/

section LatticeExactCoverTransit

/-- Any independent exact `r`-cover of `intLatticeGraph m` (`1 ≤ m`) satisfies `r ≤ 2 * m`. -/
theorem le_two_mul_of_isIndepExactCover_intLatticeGraph {m r : ℕ} (hm : 1 ≤ m)
    {S : Set (Fin m → ℤ)} (hcov : IsIndepExactCover (intLatticeGraph m) r S) :
    r ≤ 2 * m := by
  classical
  have hadj : (intLatticeGraph m).Adj 0 (intAxisPoint m ⟨0, hm⟩ 1) := by
    rw [intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_zero_left, intL1Norm_intAxisPoint]
    rfl
  obtain ⟨v, hv⟩ : ∃ v : Fin m → ℤ, v ∉ S := by
    by_cases hx₀ : (0 : Fin m → ℤ) ∈ S
    · exact ⟨intAxisPoint m ⟨0, hm⟩ 1, fun hx₁ ↦ hcov.isIndepSet hx₀ hx₁ hadj.ne hadj⟩
    · exact ⟨0, hx₀⟩
  calc r = #(((intLatticeGraph m).neighborFinset v).filter (· ∈ S)) :=
          ((isIndepExactCover_iff_card_filter.mp hcov).2 v hv).symm
    _ ≤ #((intLatticeGraph m).neighborFinset v) := Finset.card_filter_le _ _
    _ = 2 * m := by rw [card_neighborFinset_eq_degree, intLatticeGraph_degree]

private lemma sum_inducedDegree_comm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ u ∈ A, inducedDegree G B u = ∑ v ∈ B, inducedDegree G A v := by
  simp_rw [inducedDegree_eq_card_filter_adj, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]; simp_rw [G.adj_comm]

private lemma exists_card_eq_and_card_symmDiff {V : Type*} [Fintype V] [DecidableEq V]
    (B₀ : Finset V) {h : ℕ} (hh : h ≤ Fintype.card V) :
    ∃ B : Finset V, #B = h ∧ (#(symmDiff B B₀) : ℝ) = |(#B₀ : ℝ) - (h : ℝ)| := by
  by_cases hle : h ≤ #B₀
  · obtain ⟨B, hsub, hcard⟩ := Finset.exists_subset_card_eq hle
    have hsd : symmDiff B B₀ = B₀ \ B := by
      rw [Finset.symmDiff_def, Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.empty_union]
    exact ⟨B, hcard, by rw [hsd, Finset.card_sdiff_of_subset hsub, hcard, Nat.cast_sub hle,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]⟩
  · push Not at hle
    obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq
      (show h - #B₀ ≤ #(B₀ᶜ) by rw [Finset.card_compl]; omega)
    have hdisj : Disjoint B₀ D :=
      Finset.disjoint_left.mpr fun _ hx hD ↦ Finset.mem_compl.mp (hDsub hD) hx
    have hsd : symmDiff (B₀ ∪ D) B₀ = D := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_union]
      have : x ∈ D → x ∉ B₀ := fun hD ↦ Finset.mem_compl.mp (hDsub hD); tauto
    exact ⟨B₀ ∪ D, by rw [Finset.card_union_of_disjoint hdisj, hDcard]; omega,
      by rw [hsd, hDcard, Nat.cast_sub hle.le, abs_sub_comm,
           abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle.le))]⟩

private def avoidFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset V) : ℕ → Finset V
  | 0 => Eᶜ
  | s + 1 => (avoidFinset G E s).filter fun u ↦ ∀ v ∈ G.neighborFinset u, v ∈ avoidFinset G E s

private lemma avoidFinset_anti {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Finset V) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    avoidFinset G E s₂ ⊆ avoidFinset G E s₁ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact (Finset.filter_subset _ _).trans ih

private lemma card_compl_avoidFinset_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (E : Finset V) (s : ℕ) : #((avoidFinset G E s)ᶜ) ≤ (d + 1) ^ s * #E := by
  induction s with
  | zero => simp [avoidFinset]
  | succ s ih =>
    have hsub : (avoidFinset G E (s + 1))ᶜ ⊆
        (avoidFinset G E s)ᶜ ∪ ((avoidFinset G E s)ᶜ).biUnion (fun v ↦ G.neighborFinset v) := by
      intro u hu
      simp only [Finset.mem_compl, avoidFinset, Finset.mem_filter, not_and, not_forall] at hu
      by_cases hus : u ∈ avoidFinset G E s
      · obtain ⟨v, hvN, hv⟩ := hu hus
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_compl.mpr hv,
          (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hvN).symm⟩)
      · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hus)
    calc #((avoidFinset G E (s + 1))ᶜ)
        ≤ #((avoidFinset G E s)ᶜ) + ∑ v ∈ (avoidFinset G E s)ᶜ, #(G.neighborFinset v) :=
          (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_left Finset.card_biUnion_le _))
      _ = (d + 1) * #((avoidFinset G E s)ᶜ) := by
          simp [G.card_neighborFinset_eq_degree, hreg.degree_eq]; ring
      _ ≤ (d + 1) * ((d + 1) ^ s * #E) := Nat.mul_le_mul_left _ ih
      _ = (d + 1) ^ (s + 1) * #E := by rw [pow_succ', mul_assoc]

private def torusToInt {m k : ℕ} (x : Fin m → Fin k) : Fin m → ℤ := fun i ↦ (x i : ℤ)

private lemma torusToInt_injective {m k : ℕ} :
    Function.Injective (torusToInt (m := m) (k := k)) :=
  fun _ _ h ↦ funext fun i ↦ Fin.ext (Int.ofNat.inj (congrFun h i))

private lemma torusToInt_adj_of_torusGraph_adj {m k : ℕ} {u v : Fin m → Fin k}
    (hu : u ∈ torusInteriorFinset m k 1) (hadj : (torusGraph m k).Adj u v) :
    (intLatticeGraph m).Adj (torusToInt u) (torusToInt v) := by
  obtain ⟨i, hstep, heq⟩ := (torusGraph_adj_of_interior hu).mp hadj
  exact intLatticeGraph_adj_iff_exists_unique_coord.mpr ⟨i,
    fun j hj ↦ by simp [torusToInt, heq j hj],
    by simp only [torusToInt, ← Int.natCast_natAbs]; omega⟩

private lemma torusGraph_adj_iff_intLatticeGraph_adj {m k : ℕ} {u v : Fin m → Fin k}
    (hu : u ∈ torusInteriorFinset m k 1) :
    (torusGraph m k).Adj u v ↔ (intLatticeGraph m).Adj (torusToInt u) (torusToInt v) := by
  refine ⟨torusToInt_adj_of_torusGraph_adj hu, fun hadj ↦ ?_⟩
  obtain ⟨i, heq, habs⟩ := intLatticeGraph_adj_iff_exists_unique_coord.mp hadj
  refine (torusGraph_adj_of_interior hu).mpr ⟨i, ?_, fun j hj ↦ Fin.ext ?_⟩
  · simp only [torusToInt, ← Int.natCast_natAbs] at habs; omega
  · have h := heq j hj; simp only [torusToInt] at h; omega

private lemma torusToInt_neighbor_bij {m k : ℕ} {u : Fin m → Fin k}
    (hu : u ∈ torusInteriorFinset m k 1) (P : (Fin m → Fin k) → Prop) [DecidablePred P]
    (Q : (Fin m → ℤ) → Prop) [DecidablePred Q]
    (hPQ : ∀ v ∈ (torusGraph m k).neighborFinset u, P v ↔ Q (torusToInt v)) :
    #(((torusGraph m k).neighborFinset u).filter P) =
      #(((intLatticeGraph m).neighborFinset (torusToInt u)).filter Q) := by
  have hu_int := (Finset.mem_filter.mp hu).2
  refine Finset.card_bij (fun v _ ↦ torusToInt v) (fun v hv ↦ ?_)
    (fun _ _ _ _ h ↦ torusToInt_injective h) (fun z hz ↦ ?_)
  · obtain ⟨hvN, hvP⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr
      (torusToInt_adj_of_torusGraph_adj hu ((mem_neighborFinset _ _ _).mp hvN)),
      (hPQ v hvN).mp hvP⟩
  · obtain ⟨hzN, hzQ⟩ := Finset.mem_filter.mp hz
    obtain ⟨i, heq, habs⟩ :=
      intLatticeGraph_adj_iff_exists_unique_coord.mp ((mem_neighborFinset _ _ _).mp hzN)
    have hzb : ∀ j : Fin m, 0 ≤ z j ∧ z j < (k : ℤ) := fun j ↦ by
      by_cases hj : j = i
      · subst hj; have := hu_int j; simp only [torusToInt, ← Int.natCast_natAbs] at habs; omega
      · rw [← heq j hj]; exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (u j).isLt⟩
    let v : Fin m → Fin k := fun j ↦ ⟨(z j).toNat, by have := hzb j; omega⟩
    have hvz : torusToInt v = z := funext fun j ↦ by
      simp only [torusToInt, v]; have := hzb j; omega
    have hvN : v ∈ (torusGraph m k).neighborFinset u := (mem_neighborFinset _ _ _).mpr
      ((torusGraph_adj_iff_intLatticeGraph_adj hu).mpr
        (hvz.symm ▸ (mem_neighborFinset _ _ _).mp hzN))
    exact ⟨v, Finset.mem_filter.mpr ⟨hvN, (hPQ v hvN).mpr (hvz.symm ▸ hzQ)⟩, hvz⟩

/-- If `intLatticeGraph m` (`1 ≤ m`) admits an independent exact `r`-cover, then for every
`1 ≤ t`, `(((2m - r) / (2m)) ^ t, (2m - r) / (2m))` belongs to
`asymptoticStepTransitSet t (torusSeq m)`. -/
theorem mem_asymptoticStepTransitSet_torusSeq_of_isIndepExactCover {m r t : ℕ} (hm : 1 ≤ m)
    (ht : 1 ≤ t) (hcov : ∃ S : Set (Fin m → ℤ), IsIndepExactCover (intLatticeGraph m) r S) :
    (((2 * (m : ℝ) - (r : ℝ)) / (2 * (m : ℝ))) ^ t,
      (2 * (m : ℝ) - (r : ℝ)) / (2 * (m : ℝ))) ∈ asymptoticStepTransitSet t (torusSeq m) := by
  classical
  obtain ⟨S, hS⟩ := hcov
  have hr : r ≤ 2 * m := le_two_mul_of_isIndepExactCover_intLatticeGraph hm hS
  obtain ⟨hind, hexact⟩ := isIndepExactCover_iff_card_filter.mp hS
  refine mem_asymptoticStepTransitSet_iff.mpr fun ε hε ↦ ?_
  set C_err : ℝ := ((2 * (m : ℝ) + 1) ^ (t + 1)) * (6 * (m : ℝ) + 7)
  set C_tot : ℝ := 2 * C_err + 8 * (m : ℝ) + 12
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (C_tot / ε)
  let K : ℕ := K₀ + 2; let k : ℕ := 2 * K
  have hk3 : 3 ≤ k := by dsimp only [k, K]; omega
  have hreg := isRegularOfDegree_torusGraph (m := m) hk3
  let i₀ : Fin m := ⟨0, hm⟩; let a : ℕ := ((2 * m + r) * k + (4 * m - 1)) / (4 * m)
  have ha_bounds : (2 * m + r) * k ≤ 4 * m * a ∧ 4 * m * a ≤ (2 * m + r) * k + (4 * m - 1) := by
    have hdiv : 4 * m * a + ((2 * m + r) * k + (4 * m - 1)) % (4 * m) =
        (2 * m + r) * k + (4 * m - 1) := Nat.div_add_mod _ (4 * m)
    have hmod : ((2 * m + r) * k + (4 * m - 1)) % (4 * m) < 4 * m := Nat.mod_lt _ (by omega)
    exact ⟨by omega, by omega⟩
  have ha_pos : 1 ≤ a := (Nat.mul_le_mul_left_iff (by omega : 0 < 4 * m)).mp
    ((by nlinarith : 4 * m * 1 ≤ (2 * m + r) * k).trans ha_bounds.1)
  have ha_le_k : a ≤ k := Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_left (by omega : 0 < 4 * m)).mp
    (lt_of_le_of_lt ha_bounds.2 (calc
      (2 * m + r) * k + (4 * m - 1) < (2 * m + r) * k + 4 * m := by omega
      _ ≤ 4 * m * k + 4 * m := Nat.add_le_add_right (Nat.mul_le_mul_right k (by omega)) _
      _ = 4 * m * (k + 1) := by ring)))
  let X : Finset (Fin m → Fin k) := Finset.univ.filter fun x ↦ (x i₀).val < a
  let Y : Finset (Fin m → Fin k) := Xᶜ
  let S₀ : Finset (Fin m → Fin k) := X.filter fun x ↦ torusToInt x ∈ S
  let B₀ : Finset (Fin m → Fin k) := X.filter fun x ↦ torusToInt x ∉ S
  have hcardX : #X = a * k ^ (m - 1) := by
    rw [show X = Finset.univ.filter (fun x : Fin m → Fin k ↦
      x i₀ ∈ Finset.univ.filter (fun c : Fin k ↦ c.val < a)) by ext x; simp [X],
      card_filter_coord hm i₀, card_filter_lt_fin k a ha_le_k]
  have hpow_k : k ^ m = k * k ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hcardY : #Y = (k - a) * k ^ (m - 1) := by
    rw [Finset.card_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hpow_k, hcardX,
      ← Nat.sub_mul]
  have hS₀_add_B₀ : #S₀ + #B₀ = a * k ^ (m - 1) := by
    have hdisj : Disjoint S₀ B₀ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hun : S₀ ∪ B₀ = X := by
      ext x; simp only [Finset.mem_union, S₀, B₀, Finset.mem_filter]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hun, hcardX]
  let xBad : Finset (Fin m → Fin k) := (torusInteriorFinset m k 1)ᶜ ∪
    Finset.univ.filter (fun x ↦ x i₀ ∈ Finset.univ.filter
      (fun c : Fin k ↦ a - 1 ≤ c.val ∧ c.val < (a - 1) + 2))
  have hxBad_card : #xBad ≤ (2 * m + 2) * k ^ (m - 1) := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := card_compl_torusInteriorFinset_le (k := k) hm 1
    have h2 : #(Finset.univ.filter fun x : Fin m → Fin k ↦ x i₀ ∈ Finset.univ.filter
        (fun c : Fin k ↦ a - 1 ≤ c.val ∧ c.val < (a - 1) + 2)) ≤ 2 * k ^ (m - 1) := by
      rw [card_filter_coord hm i₀]
      exact Nat.mul_le_mul_right _ (card_filter_Ico_fin_le k (a - 1) 2)
    linarith [show 2 * m * 1 * k ^ (m - 1) + 2 * k ^ (m - 1) = (2 * m + 2) * k ^ (m - 1) by ring]
  have hx_side : ∀ u, u ∉ xBad → u ∈ torusInteriorFinset m k 1 ∧
      ∀ v ∈ (torusGraph m k).neighborFinset u, (u ∈ X → v ∈ X) ∧ (u ∈ Y → v ∈ Y) := by
    intro u hnot
    simp only [xBad, Finset.mem_union, Finset.mem_compl, Finset.mem_filter,
      Finset.mem_univ, true_and, not_or] at hnot
    have hu1 : u ∈ torusInteriorFinset m k 1 := not_not.mp hnot.1
    refine ⟨hu1, fun v hvN ↦ ?_⟩
    obtain ⟨i, hstep, heq⟩ :=
      (torusGraph_adj_of_interior hu1).mp ((mem_neighborFinset _ _ _).mp hvN)
    refine ⟨fun huX ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      fun huY ↦ Finset.mem_compl.mpr fun hvX ↦ ?_⟩
    · have := (Finset.mem_filter.mp huX).2
      by_cases hi : i = i₀
      · subst hi; omega
      · rw [← heq i₀ (Ne.symm hi)]; omega
    · have hv_lt := (Finset.mem_filter.mp hvX).2
      have hu_ge : ¬(u i₀).val < a := by simpa [Y, X] using huY
      by_cases hi : i = i₀
      · subst hi; omega
      · rw [← heq i₀ (Ne.symm hi)] at hv_lt; omega
  let M_ed : ℕ := ∑ u ∈ S₀, inducedDegree (torusGraph m k) B₀ u
  have hM_approx_S₀ : |(M_ed : ℝ) - (#S₀ : ℝ) * (2 * (m : ℝ))| ≤ (#xBad : ℝ) * (2 * (m : ℝ)) := by
    dsimp only [M_ed]; rw [Nat.cast_sum, show (#S₀ : ℝ) * (2 * (m : ℝ)) =
      ∑ _u ∈ S₀, (2 * (m : ℝ)) by rw [Finset.sum_const, nsmul_eq_mul]]
    refine abs_sum_sub_sum_le_of_eq_off S₀ xBad _ _ (by positivity)
      (fun u _ ↦ ⟨Nat.cast_nonneg _,
        by exact_mod_cast inducedDegree_le_of_isRegularOfDegree hreg B₀ u⟩)
      (fun _ _ ↦ ⟨by positivity, le_rfl⟩) fun u hu hnot ↦ ?_
    obtain ⟨huX, huS⟩ := Finset.mem_filter.mp hu; obtain ⟨hu1, hnb⟩ := hx_side u hnot
    have hsub : (torusGraph m k).neighborFinset u ⊆ B₀ := fun v hvN ↦ by
      have hadj := torusToInt_adj_of_torusGraph_adj hu1 ((mem_neighborFinset _ _ _).mp hvN)
      exact Finset.mem_filter.mpr ⟨(hnb v hvN).1 huX, fun hvS ↦ hind huS hvS hadj.ne hadj⟩
    exact_mod_cast (inducedDegree_eq_degree_iff.mpr hsub).trans (hreg.degree_eq u)
  have hM_approx_B₀ : |(M_ed : ℝ) - (#B₀ : ℝ) * (r : ℝ)| ≤ (#xBad : ℝ) * (2 * (m : ℝ)) := by
    rw [show M_ed = ∑ v ∈ B₀, inducedDegree (torusGraph m k) S₀ v from
      sum_inducedDegree_comm (torusGraph m k) S₀ B₀, Nat.cast_sum,
      show (#B₀ : ℝ) * (r : ℝ) = ∑ _v ∈ B₀, (r : ℝ) by rw [Finset.sum_const, nsmul_eq_mul]]
    refine abs_sum_sub_sum_le_of_eq_off B₀ xBad _ _ (by positivity)
      (fun v _ ↦ ⟨Nat.cast_nonneg _,
        by exact_mod_cast inducedDegree_le_of_isRegularOfDegree hreg S₀ v⟩)
      (fun _ _ ↦ ⟨Nat.cast_nonneg r, by exact_mod_cast hr⟩) fun v hv hnot ↦ ?_
    obtain ⟨hvX, hvnotS⟩ := Finset.mem_filter.mp hv; obtain ⟨hv1, hnb⟩ := hx_side v hnot
    have heq_f : (torusGraph m k).neighborFinset v ∩ S₀ =
        ((torusGraph m k).neighborFinset v).filter (fun u ↦ torusToInt u ∈ S) := by
      ext u; simp only [Finset.mem_inter, Finset.mem_filter, S₀]
      exact ⟨fun ⟨huN, _, huS⟩ ↦ ⟨huN, huS⟩, fun ⟨huN, huS⟩ ↦ ⟨huN, (hnb u huN).1 hvX, huS⟩⟩
    exact_mod_cast (by rw [inducedDegree_def, heq_f,
      torusToInt_neighbor_bij hv1 _ (· ∈ S) (fun _ _ ↦ Iff.rfl), hexact (torusToInt v) hvnotS])
  let halfCard : ℕ := K * k ^ (m - 1)
  have h2half : 2 * halfCard = Fintype.card (Fin m → Fin k) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hpow_k]
    dsimp only [halfCard, k]; ring
  have hB₀_diff : |(#B₀ : ℝ) - (halfCard : ℝ)| ≤ (4 * (m : ℝ) + 5) * (k : ℝ) ^ (m - 1) := by
    have hS₀_real : (#S₀ : ℝ) + (#B₀ : ℝ) = (a : ℝ) * (k : ℝ) ^ (m - 1) := by
      exact_mod_cast hS₀_add_B₀
    have ha_lo : (2 * (m : ℝ) + r) * (2 * (K : ℝ)) ≤ 4 * (m : ℝ) * a := by
      exact_mod_cast ha_bounds.1
    have ha_hi : 4 * (m : ℝ) * a ≤ (2 * (m : ℝ) + r) * (2 * (K : ℝ)) + 4 * (m : ℝ) := by
      exact_mod_cast ha_bounds.2.trans (by omega : (2 * m + r) * k + (4 * m - 1) ≤
        (2 * m + r) * k + 4 * m)
    have hxBad_real : (#xBad : ℝ) ≤ (2 * (m : ℝ) + 2) * (k : ℝ) ^ (m - 1) := by
      exact_mod_cast hxBad_card
    have hmr_pos : (0 : ℝ) < 2 * (m : ℝ) + r := by positivity
    have hmul_diff : |(2 * (m : ℝ) + r) * ((#B₀ : ℝ) - (halfCard : ℝ))| ≤
        (2 * (m : ℝ) + r) * ((4 * (m : ℝ) + 5) * (k : ℝ) ^ (m - 1)) := by
      obtain ⟨_, _⟩ := abs_le.mp hM_approx_S₀; obtain ⟨_, _⟩ := abs_le.mp hM_approx_B₀
      have hhc : (halfCard : ℝ) = (K : ℝ) * (k : ℝ) ^ (m - 1) := by push_cast [halfCard]; rfl
      have hkm_nn : (0 : ℝ) ≤ (k : ℝ) ^ (m - 1) := pow_nonneg (Nat.cast_nonneg k) _
      have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      rw [hhc, abs_le]; constructor <;> nlinarith
    rw [abs_mul, abs_of_pos hmr_pos] at hmul_diff; exact le_of_mul_le_mul_left hmul_diff hmr_pos
  obtain ⟨B, hcardB, hsd_eq⟩ := exists_card_eq_and_card_symmDiff B₀ (by omega : halfCard ≤ _)
  let R : Finset (Fin m → Fin k) := Bᶜ; let E : Finset (Fin m → Fin k) := symmDiff B B₀
  have hbal : IsBalancedColoring B R := isBalancedColoring_compl (by rw [hcardB]; exact h2half)
  have hcardR : #R = halfCard := hbal.card_eq.symm.trans hcardB
  have hE_le : (#E : ℝ) ≤ (4 * (m : ℝ) + 5) * (k : ℝ) ^ (m - 1) := hsd_eq.trans_le hB₀_diff
  have hmemB_iff : ∀ u, u ∉ E → (u ∈ B ↔ u ∈ B₀) := fun u hu ↦ by
    by_contra hiff; exact hu (Finset.mem_symmDiff.mpr (by tauto))
  let bad₀ := xBad ∪ E; let goodSet (s : ℕ) := avoidFinset (torusGraph m k) bad₀ (s + 1)
  have hgood1 : ∀ u ∈ goodSet 0,
      (u ∈ B → #((torusGraph m k).neighborFinset u ∩ B) = 2 * m - r) ∧
      (u ∈ R → u ∈ Y → ∀ v ∈ (torusGraph m k).neighborFinset u, v ∈ R ∧ v ∈ Y) ∧
      (u ∈ R → u ∉ Y → (torusGraph m k).neighborFinset u ∩ R = ∅) := by
    intro u hu0; obtain ⟨hu_c, hnb_c⟩ := Finset.mem_filter.mp hu0
    obtain ⟨hu_notXBad, hu_notE⟩ := Finset.notMem_union.mp (Finset.mem_compl.mp hu_c)
    obtain ⟨hu_int, hnb_side⟩ := hx_side u hu_notXBad
    have hnb_notE : ∀ v ∈ (torusGraph m k).neighborFinset u, v ∉ E := fun v hvN ↦
      (Finset.notMem_union.mp (Finset.mem_compl.mp (hnb_c v hvN))).2
    refine ⟨fun huB ↦ ?_, fun huR huY v hvN ↦ ?_, fun huR hu_notY ↦ ?_⟩
    · obtain ⟨huX, hu_notS⟩ := Finset.mem_filter.mp ((hmemB_iff u hu_notE).mp huB)
      have hinter : (torusGraph m k).neighborFinset u ∩ B =
          ((torusGraph m k).neighborFinset u).filter (fun v ↦ torusToInt v ∉ S) := by
        ext v; simp only [Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun ⟨hvN, hvB⟩ ↦ ⟨hvN, (Finset.mem_filter.mp
          ((hmemB_iff v (hnb_notE v hvN)).mp hvB)).2⟩, fun ⟨hvN, hv_notS⟩ ↦ ⟨hvN,
          (hmemB_iff v (hnb_notE v hvN)).mpr (Finset.mem_filter.mpr
            ⟨(hnb_side v hvN).1 huX, hv_notS⟩)⟩⟩
      rw [hinter, torusToInt_neighbor_bij hu_int _ (· ∉ S) (fun _ _ ↦ Iff.rfl)]
      let N_lat := (intLatticeGraph m).neighborFinset (torusToInt u)
      have hdisj_S : Disjoint (N_lat.filter (· ∈ S)) (N_lat.filter (· ∉ S)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hun_S : N_lat.filter (· ∈ S) ∪ N_lat.filter (· ∉ S) = N_lat := by
        ext z; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hsum_S : #(N_lat.filter (· ∈ S)) + #(N_lat.filter (· ∉ S)) = 2 * m := by
        rw [← Finset.card_union_of_disjoint hdisj_S, hun_S, card_neighborFinset_eq_degree,
          intLatticeGraph_degree]
      dsimp only [N_lat] at hsum_S; rw [hexact (torusToInt u) hu_notS] at hsum_S; omega
    · have hvY := (hnb_side v hvN).2 huY
      have hv_notB₀ : v ∉ B₀ := fun h ↦ Finset.mem_compl.mp hvY (Finset.mem_filter.mp h).1
      exact ⟨Finset.mem_compl.mpr (mt (hmemB_iff v (hnb_notE v hvN)).mp hv_notB₀), hvY⟩
    · have huX : u ∈ X := by simpa [Y] using hu_notY
      have hu_notB₀ : u ∉ B₀ := mt (hmemB_iff u hu_notE).mpr (Finset.mem_compl.mp huR)
      have huS : torusToInt u ∈ S := by
        by_contra hns; exact hu_notB₀ (Finset.mem_filter.mpr ⟨huX, hns⟩)
      refine Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
      obtain ⟨hvN, hvR⟩ := Finset.mem_inter.mp hv
      have hadj := torusToInt_adj_of_torusGraph_adj hu_int ((mem_neighborFinset _ _ _).mp hvN)
      exact Finset.mem_compl.mp hvR ((hmemB_iff v (hnb_notE v hvN)).mpr
        (Finset.mem_filter.mpr ⟨(hnb_side v hvN).1 huX, fun hvS ↦ hind huS hvS hadj.ne hadj⟩))
  have hwalk_B : ∀ s, ∀ u ∈ goodSet s, u ∈ B →
      #(rootedStayWalkFinset (torusGraph m k) s B u) = (2 * m - r) ^ s := by
    intro s; induction s with
    | zero => intro u _ huB; simp [card_rootedStayWalkFinset_zero _ huB]
    | succ s ih =>
      intro u hu huB
      have hu0 := avoidFinset_anti (torusGraph m k) bad₀ (Nat.succ_le_succ (Nat.zero_le _)) hu
      rw [card_rootedStayWalkFinset_succ _ s huB, Finset.sum_congr rfl fun v hv ↦
          ih v ((Finset.mem_filter.mp hu).2 v (Finset.mem_inter.mp hv).1)
            (Finset.mem_inter.mp hv).2,
        Finset.sum_const, smul_eq_mul, (hgood1 u hu0).1 huB, pow_succ']
  have hwalk_RY : ∀ s, ∀ u ∈ goodSet s, u ∈ R → u ∈ Y →
      #(rootedStayWalkFinset (torusGraph m k) s R u) = (2 * m) ^ s := by
    intro s; induction s with
    | zero => intro u _ huR _; simp [card_rootedStayWalkFinset_zero _ huR]
    | succ s ih =>
      intro u hu huR huY
      have hu0 := avoidFinset_anti (torusGraph m k) bad₀ (Nat.succ_le_succ (Nat.zero_le _)) hu
      have hnb_RY := (hgood1 u hu0).2.1 huR huY
      rw [card_rootedStayWalkFinset_succ _ s huR,
        Finset.inter_eq_left.mpr (fun v hvN ↦ (hnb_RY v hvN).1),
        Finset.sum_congr rfl fun v hvN ↦
          ih v ((Finset.mem_filter.mp hu).2 v hvN) (hnb_RY v hvN).1 (hnb_RY v hvN).2,
        Finset.sum_const, smul_eq_mul, card_neighborFinset_eq_degree, hreg.degree_eq u, pow_succ']
  have hwalk_RX : ∀ u ∈ goodSet t, u ∈ R → u ∉ Y →
      #(rootedStayWalkFinset (torusGraph m k) t R u) = 0 := by
    intro u hu huR hu_notY; obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hu0 := avoidFinset_anti (torusGraph m k) bad₀ (Nat.succ_le_succ (Nat.zero_le _)) hu
    rw [card_rootedStayWalkFinset_succ _ t' huR, (hgood1 u hu0).2.2 huR hu_notY, Finset.sum_empty]
  let bad := (goodSet t)ᶜ
  have hbad_le : (#bad : ℝ) ≤ C_err * (k : ℝ) ^ (m - 1) := by
    have hnat : #bad ≤ (2 * m + 1) ^ (t + 1) * (#xBad + #E) :=
      (card_compl_avoidFinset_le hreg bad₀ (t + 1)).trans
        (Nat.mul_le_mul_left _ (Finset.card_union_le xBad E))
    have hcast : (#bad : ℝ) ≤ ((2 * (m : ℝ) + 1) ^ (t + 1)) * ((#xBad : ℝ) + #E) := by
      exact_mod_cast hnat
    have hxBad_real : (#xBad : ℝ) ≤ (2 * (m : ℝ) + 2) * (k : ℝ) ^ (m - 1) := by
      exact_mod_cast hxBad_card
    calc (#bad : ℝ) ≤ ((2 * (m : ℝ) + 1) ^ (t + 1)) *
          ((2 * (m : ℝ) + 2) * (k : ℝ) ^ (m - 1) + (4 * (m : ℝ) + 5) * (k : ℝ) ^ (m - 1)) :=
            hcast.trans (mul_le_mul_of_nonneg_left (add_le_add hxBad_real hE_le) (by positivity))
      _ = C_err * (k : ℝ) ^ (m - 1) := by simp only [C_err]; ring
  have hhalf_pos : 0 < halfCard := Nat.mul_pos (by dsimp only [K]; omega) (Nat.pow_pos (by omega))
  have hB_ne : B.Nonempty := Finset.card_pos.mp (hcardB ▸ hhalf_pos)
  have hR_ne : R.Nonempty := Finset.card_pos.mp (hcardR ▸ hhalf_pos)
  have h2half_real : 2 * (halfCard : ℝ) = (k : ℝ) * (k : ℝ) ^ (m - 1) := by
    simp only [halfCard, k]; push_cast; ring
  have hk_pos_real : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hhc_pos : (0 : ℝ) < halfCard := Nat.cast_pos.mpr hhalf_pos
  have hbad_div : (#bad : ℝ) / (halfCard : ℝ) ≤ 2 * C_err / k := by
    rw [div_le_div_iff₀ hhc_pos hk_pos_real]
    calc (#bad : ℝ) * k ≤ C_err * (k : ℝ) ^ (m - 1) * k := by gcongr
      _ = 2 * C_err * halfCard := by linear_combination C_err * h2half_real.symm
  have hCtot_div_lt : C_tot / k < ε := by
    have hlt1 : C_tot / ε < k := hK₀.trans (Nat.cast_lt.mpr (by dsimp only [k, K]; omega))
    exact (div_lt_iff₀ hk_pos_real).mpr (by linarith [(div_lt_iff₀ hε).mp hlt1])
  refine ⟨⟨k, by dsimp only [k, K]; omega⟩, B, R, hbal, ?_, ?_⟩
  · change |stayProb (torusGraph m k) t B - ((2 * (m : ℝ) - r) / (2 * m)) ^ t| < ε
    have hmr_nn : 0 ≤ 2 * (m : ℝ) - r := by
      have : (r : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hr
      linarith
    have hsub_cast : (((2 * m - r : ℕ) : ℝ) ^ t) = (2 * (m : ℝ) - r) ^ t := by
      rw [Nat.cast_sub hr, Nat.cast_mul, Nat.cast_ofNat]
    have hprob := abs_stayProb_sub_le hreg (by omega) hB_ne bad t (fun _ ↦ (2 * (m : ℝ) - r) ^ t)
      (fun _ _ ↦ ⟨pow_nonneg hmr_nn t, by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        exact pow_le_pow_left₀ hmr_nn (sub_le_self _ (Nat.cast_nonneg r)) t⟩)
      (fun u huB hnot ↦ by
        rw [← hsub_cast]; exact_mod_cast hwalk_B t u (by simpa [bad] using hnot) huB)
    have hideal : (∑ _u ∈ B, (2 * (m : ℝ) - r) ^ t) / (#B * ((2 * m : ℕ) : ℝ) ^ t) =
        ((2 * (m : ℝ) - r) / (2 * m)) ^ t := by
      rw [Finset.sum_const, nsmul_eq_mul, hcardB,
        show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; rfl,
        mul_div_mul_left _ _ hhc_pos.ne', div_pow]
    rw [hideal, hcardB] at hprob
    exact (hprob.trans hbad_div).trans_lt ((div_le_div_of_nonneg_right
      (by simp only [C_tot]; linarith) hk_pos_real.le).trans_lt hCtot_div_lt)
  · change |stayProb (torusGraph m k) t R - (2 * (m : ℝ) - r) / (2 * m)| < ε
    let fR (u : Fin m → Fin k) : ℝ := if u ∈ Y then ((2 * m : ℕ) : ℝ) ^ t else 0
    have hprob := abs_stayProb_sub_le hreg (by omega) hR_ne bad t fR
      (fun _ _ ↦ by
        simp only [fR]; split_ifs
        · exact ⟨by positivity, le_rfl⟩
        · exact ⟨le_rfl, by positivity⟩)
      (fun u huR hnot ↦ by
        have hu_good : u ∈ goodSet t := by simpa [bad] using hnot
        simp only [fR]; split_ifs with huY
        · exact_mod_cast hwalk_RY t u hu_good huR huY
        · exact_mod_cast hwalk_RX u hu_good huR huY)
    have hideal : (∑ u ∈ R, fR u) / (#R * ((2 * m : ℕ) : ℝ) ^ t) =
        (#(R ∩ Y) : ℝ) / (halfCard : ℝ) := by
      simp only [fR, ← Finset.sum_filter]
      rw [Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul, hcardR,
        mul_div_mul_right _ _ (pow_ne_zero t (Nat.cast_ne_zero.mpr (by omega)))]
    rw [hideal, hcardR] at hprob
    have hstep1 : |stayProb (torusGraph m k) t R - (#(R ∩ Y) : ℝ) / (halfCard : ℝ)| ≤
        2 * C_err / k := hprob.trans hbad_div
    have hRY_diff_Y : |(#(R ∩ Y) : ℝ) - (#Y : ℝ)| ≤ #E := by
      have hsub_RY : R ∩ Y ⊆ Y := Finset.inter_subset_right
      have hsdiff_E : Y \ (R ∩ Y) ⊆ E := fun u hu ↦ by
        obtain ⟨huY, hu_notRY⟩ := Finset.mem_sdiff.mp hu
        have huB : u ∈ B := Finset.notMem_compl.mp
          (fun huR ↦ hu_notRY (Finset.mem_inter.mpr ⟨huR, huY⟩))
        have hu_notB₀ : u ∉ B₀ := fun h ↦ Finset.mem_compl.mp huY (Finset.mem_filter.mp h).1
        exact Finset.mem_symmDiff.mpr (Or.inl ⟨huB, hu_notB₀⟩)
      have hle_RY : #(R ∩ Y) ≤ #Y := Finset.card_le_card hsub_RY
      rw [abs_sub_comm, ← Nat.cast_sub hle_RY, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_le,
        ← Finset.card_sdiff_of_subset hsub_RY]
      exact Finset.card_le_card hsdiff_E
    have hm4_pos : (0 : ℝ) < 4 * (m : ℝ) := by positivity
    have hY_diff : |(#Y : ℝ) - ((2 * (m : ℝ) - r) / (4 * m)) * (k : ℝ) * (k : ℝ) ^ (m - 1)| ≤
        (k : ℝ) ^ (m - 1) := by
      rw [hcardY, Nat.cast_mul, Nat.cast_sub ha_le_k, Nat.cast_pow]
      have ha_lo : (2 * (m : ℝ) + r) * k ≤ 4 * (m : ℝ) * a := by exact_mod_cast ha_bounds.1
      have ha_hi : 4 * (m : ℝ) * a ≤ (2 * (m : ℝ) + r) * k + 4 * (m : ℝ) := by
        exact_mod_cast ha_bounds.2.trans (by omega : (2 * m + r) * k + (4 * m - 1) ≤
          (2 * m + r) * k + 4 * m)
      have hka : |(k : ℝ) - a - ((2 * (m : ℝ) - r) / (4 * m)) * k| ≤ 1 := by
        have hid_ka : ((2 * (m : ℝ) + r) * k - 4 * (m : ℝ) * a) / (4 * m) =
            (k : ℝ) - a - ((2 * (m : ℝ) - r) / (4 * m)) * k := by
          calc ((2 * (m : ℝ) + r) * k - 4 * (m : ℝ) * a) / (4 * m)
              = (4 * (m : ℝ) * (k - a) - (2 * (m : ℝ) - r) * k) / (4 * m) := by ring
            _ = (k : ℝ) - a - ((2 * (m : ℝ) - r) / (4 * m)) * k := by
                  rw [sub_div, mul_div_cancel_left₀ _ hm4_pos.ne', mul_div_right_comm]
        rw [← hid_ka, abs_div, abs_of_pos hm4_pos, div_le_one hm4_pos, abs_le]
        exact ⟨by linarith, by linarith⟩
      have hkm_nn : (0 : ℝ) ≤ (k : ℝ) ^ (m - 1) := pow_nonneg (Nat.cast_nonneg k) _
      calc |((k : ℝ) - a) * (k : ℝ) ^ (m - 1) -
            (2 * (m : ℝ) - r) / (4 * m) * k * (k : ℝ) ^ (m - 1)|
          = |(k : ℝ) - a - (2 * (m : ℝ) - r) / (4 * m) * k| * (k : ℝ) ^ (m - 1) := by
            rw [← sub_mul, abs_mul, abs_of_nonneg hkm_nn]
        _ ≤ 1 * (k : ℝ) ^ (m - 1) := mul_le_mul_of_nonneg_right hka hkm_nn
        _ = (k : ℝ) ^ (m - 1) := one_mul _
    have hstep2 : |(#(R ∩ Y) : ℝ) / (halfCard : ℝ) - (2 * (m : ℝ) - r) / (2 * m)| ≤
        (8 * (m : ℝ) + 12) / k := by
      have hrew : (2 * (m : ℝ) - r) / (2 * m) =
          (((2 * (m : ℝ) - r) / (4 * m)) * (k : ℝ) * (k : ℝ) ^ (m - 1)) / (halfCard : ℝ) := by
        rw [eq_div_iff hhc_pos.ne']
        calc (2 * (m : ℝ) - r) / (2 * m) * (halfCard : ℝ)
            = ((2 * (m : ℝ) - r) * 2) / (2 * m * 2) * (halfCard : ℝ) := by
                rw [mul_div_mul_right _ _ two_ne_zero]
          _ = ((2 * (m : ℝ) - r) / (4 * m)) * (2 * (halfCard : ℝ)) := by ring
          _ = ((2 * (m : ℝ) - r) / (4 * m)) * (k : ℝ) * (k : ℝ) ^ (m - 1) := by
                rw [h2half_real]; ring
      rw [hrew, ← sub_div, abs_div, abs_of_pos hhc_pos, div_le_iff₀ hhc_pos]
      obtain ⟨_, _⟩ := abs_le.mp (hRY_diff_Y.trans hE_le); obtain ⟨_, _⟩ := abs_le.mp hY_diff
      have htri : |(#(R ∩ Y) : ℝ) - (2 * (m : ℝ) - r) / (4 * m) * k * (k : ℝ) ^ (m - 1)| ≤
          (4 * (m : ℝ) + 6) * (k : ℝ) ^ (m - 1) := abs_le.mpr ⟨by linarith, by linarith⟩
      refine htri.trans (le_of_eq ?_)
      rw [div_mul_eq_mul_div, eq_div_iff hk_pos_real.ne']
      linear_combination (4 * (m : ℝ) + 6) * h2half_real.symm
    obtain ⟨_, _⟩ := abs_le.mp hstep1; obtain ⟨_, _⟩ := abs_le.mp hstep2
    have hsum_err : |stayProb (torusGraph m k) t R - (2 * (m : ℝ) - r) / (2 * m)| ≤
        C_tot / k := by
      rw [← show 2 * C_err / k + (8 * (m : ℝ) + 12) / k = C_tot / k by simp only [C_tot]; ring,
        abs_le]
      exact ⟨by linarith, by linarith⟩
    exact hsum_err.trans_lt hCtot_div_lt

/-- Coordinate-swapped counterpart of
`mem_asymptoticStepTransitSet_torusSeq_of_isIndepExactCover`: if `intLatticeGraph m` (`1 ≤ m`)
admits an independent exact `r`-cover, then for every `1 ≤ t`, `((2m - r) / (2m),
((2m - r) / (2m)) ^ t)` belongs to `asymptoticStepTransitSet t (torusSeq m)`. -/
theorem swap_mem_asymptoticStepTransitSet_torusSeq_of_isIndepExactCover {m r t : ℕ}
    (hm : 1 ≤ m) (ht : 1 ≤ t)
    (hcov : ∃ S : Set (Fin m → ℤ), IsIndepExactCover (intLatticeGraph m) r S) :
    ((2 * (m : ℝ) - (r : ℝ)) / (2 * (m : ℝ)),
      ((2 * (m : ℝ) - (r : ℝ)) / (2 * (m : ℝ))) ^ t) ∈
      asymptoticStepTransitSet t (torusSeq m) :=
  swap_mem_asymptoticStepTransitSet
    (mem_asymptoticStepTransitSet_torusSeq_of_isIndepExactCover hm ht hcov)

/-- Two-step specialization of `mem_asymptoticStepTransitSet_torusSeq_of_isIndepExactCover` for
`1 ≤ m`: an independent exact `r`-cover of `intLatticeGraph m` yields
`(((2m - r) / (2m)) ^ 2, (2m - r) / (2m)) ∈ asymptoticTransitSet (torusSeq m)`. -/
theorem mem_asymptoticTransitSet_torusSeq_of_isIndepExactCover_of_one_le {m r : ℕ}
    (hm : 1 ≤ m) (hcov : ∃ S : Set (Fin m → ℤ), IsIndepExactCover (intLatticeGraph m) r S) :
    (((2 * (m : ℝ) - (r : ℝ)) / (2 * (m : ℝ))) ^ 2,
      (2 * (m : ℝ) - (r : ℝ)) / (2 * (m : ℝ))) ∈
      asymptoticTransitSet (torusSeq m) := by
  rw [asymptoticTransitSet_def]
  exact mem_asymptoticStepTransitSet_torusSeq_of_isIndepExactCover hm (by decide) hcov

/-- If `intLatticeGraph m` (`2 ≤ m`) admits an independent exact `r`-cover, then
`(((2m - r) / (2m)) ^ 2, (2m - r) / (2m))` belongs to `asymptoticTransitSet (torusSeq m)`. -/
theorem mem_asymptoticTransitSet_torusSeq_of_isIndepExactCover {m r : ℕ}
    (hm : 2 ≤ m) (hcov : ∃ S : Set (Fin m → ℤ), IsIndepExactCover (intLatticeGraph m) r S) :
    (((2 * (m : ℝ) - (r : ℝ)) / (2 * (m : ℝ))) ^ 2,
      (2 * (m : ℝ) - (r : ℝ)) / (2 * (m : ℝ))) ∈
      asymptoticTransitSet (torusSeq m) :=
  mem_asymptoticTransitSet_torusSeq_of_isIndepExactCover_of_one_le (by omega) hcov

end LatticeExactCoverTransit

end Papers.arxiv_2307_06054
