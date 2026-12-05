module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiutao Zhu, Yaojun Chen, "Extremal Problems
   for a Matching and Any Other Graph", arXiv:2307.11983 (v1), https://arxiv.org/abs/2307.11983,
   DOI: https://doi.org/10.1002/jgt.23210. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_11983.Defs
public import Papers.arxiv_2307_11983.GeneralTheorem

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Counterexample to the Unsharpened Exact Formula for $r \ge 3$

This module constructs the concrete `9`-vertex graph $F = K_{1,3} \vee \overline{K_5}$ (`s = 4`,
`r = 3`) showing that maximizing $\mathcal{N}_{r-1}(H)$ and maximizing $\mathcal{N}_r(H)$ over
$\mathcal{F}[s]$-free $s$-vertex graphs $H$ need not occur simultaneously, proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2307_11983.clawFin4`, `Papers.arxiv_2307_11983.errataGraphF`
- `Papers.arxiv_2307_11983.five_le_minIndepCovering_errataGraphF`,
  `Papers.arxiv_2307_11983.coveringFamily_errataGraphF_four`,
  `Papers.arxiv_2307_11983.strict_max_at_four`
- `Papers.arxiv_2307_11983.errata_theorem3_exact_counterexample`

## Source correspondence

Corresponds to `arXiv:2307.11983v1` (`main.tex`):
- Theorem 4 (`\label{Thm3}`, `main.tex:126–128`; proof `main.tex:252–256`):
  `errata_theorem3_exact_counterexample` (paired with the sharp repair
  `Papers.arxiv_2307_11983.theorem3_exact_and_unique` in `GeneralTheorem.lean`).

## Formalization Notes

Demonstrates that for $F = K_{1,3} \vee \overline{K_5}$, $s = 4$, and $r = 3$, all hypotheses of
Theorem 4 hold (`p(F) = ⊤ ≥ 5` and strict maximum at `t = s = 4`), yet for all
sufficiently large $n$,
$\mathrm{ex}(n, K_3, \{M_5, F\}) = 4(n - 4) \neq 4(n - 4) + 1 =
\mathrm{ex}(4, K_2, \mathcal{F}[4])(n - 4) + \mathrm{ex}(4, K_3, \mathcal{F}[4])$.
See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2307_11983

open Finset SimpleGraph

/-! ### 1. The Claw Graph $K_{1,3}$ and $F = K_{1,3} \vee \overline{K_5}$ -/

section CounterexampleGraph

/-- The claw graph $K_{1,3}$ on `Fin 4`, with center `0` adjacent to leaves `1, 2, 3`. -/
def clawFin4 : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- Decidable adjacency instance for `clawFin4`. -/
local instance instDecidableRelClawFin4Adj : DecidableRel clawFin4.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

theorem clawFin4_def :
    clawFin4 =
      { Adj := fun u v ↦ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩ } :=
  rfl

@[simp, grind =]
theorem clawFin4_adj (u v : Fin 4) :
    clawFin4.Adj u v ↔ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) :=
  Iff.rfl

/-- The counterexample graph $F = K_{1,3} \vee \overline{K_5}$ on `Fin 4 ⊕ Fin 5`. -/
def errataGraphF : SimpleGraph (Fin 4 ⊕ Fin 5) :=
  clawFin4.join (⊥ : SimpleGraph (Fin 5))

theorem errataGraphF_def :
    errataGraphF = clawFin4.join (⊥ : SimpleGraph (Fin 5)) :=
  rfl

@[simp, grind =]
theorem errataGraphF_adj_inl (u v : Fin 4) :
    errataGraphF.Adj (Sum.inl u) (Sum.inl v) ↔ clawFin4.Adj u v :=
  Iff.rfl

@[simp]
theorem errataGraphF_adj_inr (u v : Fin 5) :
    ¬ errataGraphF.Adj (Sum.inr u) (Sum.inr v) :=
  id

@[simp, grind .]
theorem errataGraphF_adj_inl_inr (u : Fin 4) (w : Fin 5) :
    errataGraphF.Adj (Sum.inl u) (Sum.inr w) :=
  trivial

@[simp, grind .]
theorem errataGraphF_adj_inr_inl (w : Fin 5) (u : Fin 4) :
    errataGraphF.Adj (Sum.inr w) (Sum.inl u) :=
  trivial

/-- `errataGraphF` is not bipartite because `inl 0`, `inl 1`, and `inr 0` form a triangle. -/
theorem errataGraphF_not_isBipartite : ¬ errataGraphF.IsBipartite := by
  rintro ⟨c⟩
  have h01 : c (Sum.inl 0) ≠ c (Sum.inl 1) :=
    c.valid ((errataGraphF_adj_inl 0 1).mpr (by decide))
  have h0w : c (Sum.inl 0) ≠ c (Sum.inr 0) :=
    c.valid (errataGraphF_adj_inl_inr 0 0)
  have h1w : c (Sum.inl 1) ≠ c (Sum.inr 0) :=
    c.valid (errataGraphF_adj_inl_inr 1 0)
  have ha : (c (Sum.inl 0)).val < 2 := (c (Sum.inl 0)).isLt
  have hb : (c (Sum.inl 1)).val < 2 := (c (Sum.inl 1)).isLt
  have hc : (c (Sum.inr 0)).val < 2 := (c (Sum.inr 0)).isLt
  have h01' : (c (Sum.inl 0)).val ≠ (c (Sum.inl 1)).val := fun h ↦ h01 (Fin.ext h)
  have h0w' : (c (Sum.inl 0)).val ≠ (c (Sum.inr 0)).val := fun h ↦ h0w (Fin.ext h)
  have h1w' : (c (Sum.inl 1)).val ≠ (c (Sum.inr 0)).val := fun h ↦ h1w (Fin.ext h)
  omega

/-- Consequently, $p(F) = \top$. -/
theorem minIndepCovering_errataGraphF : minIndepCovering errataGraphF = ⊤ :=
  (minIndepCovering_eq_top_iff_not_isBipartite errataGraphF).mpr errataGraphF_not_isBipartite

/-- In particular, $p(F) \ge 4 + 1$. -/
theorem five_le_minIndepCovering_errataGraphF :
    ((4 + 1 : ℕ) : ℕ∞) ≤ minIndepCovering errataGraphF := by
  rw [minIndepCovering_errataGraphF]
  exact le_top

end CounterexampleGraph

/-! ### 2. The Covering Family $\mathcal{F}[4]$ and Its Extremal Numbers -/

section CoveringFamilyFour

/-- The `4`-vertex left part `Fin 4` inside `Fin 4 ⊕ Fin 5`. -/
def leftVerticesFinset : Finset (Fin 4 ⊕ Fin 5) :=
  Finset.univ.image Sum.inl

theorem leftVerticesFinset_def :
    leftVerticesFinset = Finset.univ.image Sum.inl :=
  rfl

private lemma card_leftVerticesFinset : leftVerticesFinset.card = 4 := by
  rw [leftVerticesFinset, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_univ, Fintype.card_fin]

private lemma isCovering_leftVerticesFinset : IsCovering errataGraphF leftVerticesFinset := by
  intro x y hxy
  cases x with
  | inl u =>
    exact Or.inl (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)
  | inr w =>
    cases y with
    | inl v =>
      exact Or.inr (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
    | inr w' =>
      exact (errataGraphF_adj_inr w w' hxy).elim

private lemma eq_leftVerticesFinset_of_isCovering_le_four {S : Finset (Fin 4 ⊕ Fin 5)}
    (hcov : IsCovering errataGraphF S) (hcard : S.card ≤ 4) :
    S = leftVerticesFinset := by
  classical
  have hnot_sub : ¬ (Finset.univ.image (Sum.inr : Fin 5 → Fin 4 ⊕ Fin 5) ⊆ S) := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
      Fintype.card_fin] at hle
    omega
  rw [Finset.not_subset] at hnot_sub
  obtain ⟨z, hzR, hzNotS⟩ := hnot_sub
  rcases Finset.mem_image.mp hzR with ⟨w, -, rfl⟩
  have hsub : leftVerticesFinset ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, -, rfl⟩
    rcases isCovering_iff.mp hcov (errataGraphF_adj_inl_inr u w) with hu | hw
    · exact hu
    · exact (hzNotS hw).elim
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_leftVerticesFinset]; exact hcard)).symm

private noncomputable def induceLeftIsoClawFin4 :
    errataGraphF.induce (leftVerticesFinset : Set (Fin 4 ⊕ Fin 5)) ≃g clawFin4 :=
  { toEquiv :=
      { toFun := fun x ↦ (Finset.mem_image.mp x.2).choose
        invFun := fun u ↦ ⟨Sum.inl u, Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩
        left_inv := fun x ↦ Subtype.ext (Finset.mem_image.mp x.2).choose_spec.2
        right_inv := fun u ↦
          Sum.inl_injective
            (Finset.mem_image.mp (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩)).choose_spec.2 }
    map_rel_iff' := by
      intro a b
      have ha : Sum.inl (Finset.mem_image.mp a.2).choose = a.1 :=
        (Finset.mem_image.mp a.2).choose_spec.2
      have hb : Sum.inl (Finset.mem_image.mp b.2).choose = b.1 :=
        (Finset.mem_image.mp b.2).choose_spec.2
      change clawFin4.Adj (Finset.mem_image.mp a.2).choose (Finset.mem_image.mp b.2).choose ↔
        errataGraphF.Adj a.1 b.1
      rw [← errataGraphF_adj_inl, ha, hb] }

/-- Every covering of `errataGraphF` of size at most `4` is the `4`-vertex left part, so
$\mathcal{F}[4]$ is the singleton consisting of the `Fin`-representative of $F[V_L] \cong K_{1,3}$.
-/
theorem coveringFamily_errataGraphF_four :
    coveringFamily errataGraphF 4 =
      {toFinGraph (errataGraphF.induce (leftVerticesFinset : Set (Fin 4 ⊕ Fin 5)))} := by
  have hex : ∃ S : Finset (Fin 4 ⊕ Fin 5), IsCovering errataGraphF S ∧ S.card ≤ 4 :=
    ⟨leftVerticesFinset, isCovering_leftVerticesFinset, by rw [card_leftVerticesFinset]⟩
  rw [coveringFamily_of_exists errataGraphF 4 hex]
  ext K
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨S, ⟨hcov, hcard⟩, rfl⟩
    obtain rfl := eq_leftVerticesFinset_of_isCovering_le_four hcov hcard
    rfl
  · rintro rfl
    exact ⟨leftVerticesFinset,
      ⟨isCovering_leftVerticesFinset, by rw [card_leftVerticesFinset]⟩, rfl⟩

/-- A graph `G` is $\mathcal{F}[4]$-free if and only if `G` is $K_{1,3}$-free. -/
theorem isFamilyFree_coveringFamily_errataGraphF_four_iff {V : Type*} (G : SimpleGraph V) :
    IsFamilyFree (coveringFamily errataGraphF 4) G ↔ clawFin4.Free G := by
  rw [coveringFamily_errataGraphF_four, isFamilyFree_singleton]
  have hiso :
      (toFinGraph (errataGraphF.induce (leftVerticesFinset : Set (Fin 4 ⊕ Fin 5)))).2 ≃g
        clawFin4 :=
    (toFinGraphIso _).symm.trans induceLeftIsoClawFin4
  exact free_congr hiso .refl

/-- A `clawFin4`-free graph `H` on `Fin 4` has maximum degree at most `2`. -/
private lemma degree_le_two_of_clawFin4_free {H : SimpleGraph (Fin 4)} [DecidableRel H.Adj]
    (hfree : clawFin4.Free H) (v : Fin 4) :
    H.degree v ≤ 2 := by
  by_contra hgt
  have hge3 : 3 ≤ (H.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]; omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset v).card)
  have hcard1 : 2 ≤ ((H.neighborFinset v).erase a).card := by
    rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < ((H.neighborFinset v).erase a).card)
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hbN : b ∈ H.neighborFinset v := (Finset.mem_erase.mp hb).2
  have hcard2 : 1 ≤ (((H.neighborFinset v).erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb]; omega
  obtain ⟨c, hc⟩ :=
    Finset.card_pos.mp (by omega : 0 < (((H.neighborFinset v).erase a).erase b).card)
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have hcN : c ∈ H.neighborFinset v := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
  have hva : H.Adj v a := (mem_neighborFinset H v a).mp ha
  have hvb : H.Adj v b := (mem_neighborFinset H v b).mp hbN
  have hvc : H.Adj v c := (mem_neighborFinset H v c).mp hcN
  let g : Fin 4 → Fin 4 := fun i ↦
    if i = 0 then v else if i = 1 then a else if i = 2 then b else c
  have hginj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [g] at hij <;>
      first
      | rfl
      | exact absurd hij hva.ne
      | exact absurd hij hva.ne'
      | exact absurd hij hvb.ne
      | exact absurd hij hvb.ne'
      | exact absurd hij hvc.ne
      | exact absurd hij hvc.ne'
      | exact absurd hij hba.symm
      | exact absurd hij hba
      | exact absurd hij hca.symm
      | exact absurd hij hca
      | exact absurd hij hcb.symm
      | exact absurd hij hcb
  refine hfree
    ⟨{ toHom :=
          { toFun := g
            map_rel' := fun {i j} hadj ↦ by
              fin_cases i <;> fin_cases j <;> simp only [clawFin4_adj] at hadj <;>
                first
                | exact False.elim (by revert hadj; decide)
                | exact hva
                | exact hva.symm
                | exact hvb
                | exact hvb.symm
                | exact hvc
                | exact hvc.symm },
        injective' := hginj }⟩

/-- Any `clawFin4`-free graph on `Fin 4` has at most `4` edges. -/
private lemma card_edgeFinset_le_four_of_clawFin4_free {H : SimpleGraph (Fin 4)}
    [DecidableRel H.Adj] (hfree : clawFin4.Free H) :
    #H.edgeFinset ≤ 4 := by
  have hsum : ∑ v : Fin 4, H.degree v ≤ ∑ _v : Fin 4, 2 :=
    Finset.sum_le_sum fun v _ ↦ degree_le_two_of_clawFin4_free hfree v
  rw [H.sum_degrees_eq_twice_card_edges, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    at hsum
  simp only [smul_eq_mul] at hsum
  omega

/-- If a `clawFin4`-free graph `H` on `Fin 4` contains a triangle, then `H` has at most `3`
edges. -/
private lemma card_edgeFinset_le_three_of_clawFin4_free_of_clique3 {H : SimpleGraph (Fin 4)}
    [DecidableRel H.Adj] (hfree : clawFin4.Free H) {T : Finset (Fin 4)}
    (hT : T ∈ H.cliqueFinset 3) :
    #H.edgeFinset ≤ 3 := by
  obtain ⟨hclq, hcard⟩ := mem_cliqueFinset_iff.mp hT
  have hdeg_le : ∀ v : Fin 4, H.degree v ≤ if v ∈ T then 2 else 0 := by
    intro v
    split_ifs with hvT
    · exact degree_le_two_of_clawFin4_free hfree v
    · rw [Nat.le_zero, ← card_neighborFinset_eq_degree, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro u huN
      have hvu : H.Adj v u := (mem_neighborFinset H v u).mp huN
      have huT : u ∈ T := by
        by_contra huNotT
        have hsub : insert v (insert u T) ⊆ (Finset.univ : Finset (Fin 4)) := Finset.subset_univ _
        have hv_not_ins : v ∉ insert u T := by simp [hvT, hvu.ne]
        have h5 : (insert v (insert u T)).card = 5 := by
          rw [Finset.card_insert_of_notMem hv_not_ins, Finset.card_insert_of_notMem huNotT, hcard]
        have hle4 := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at hle4
        omega
      have hsubN : insert v (T.erase u) ⊆ H.neighborFinset u := by
        intro x hx
        rw [mem_neighborFinset]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hvu.symm
        · obtain ⟨hxu, hxT⟩ := Finset.mem_erase.mp hx'
          exact hclq huT hxT hxu.symm
      have hv_not_erase : v ∉ T.erase u := fun h ↦ hvT (Finset.mem_of_mem_erase h)
      have hcardN : 3 ≤ (H.neighborFinset u).card := by
        have h1 : (insert v (T.erase u)).card = 3 := by
          rw [Finset.card_insert_of_notMem hv_not_erase, Finset.card_erase_of_mem huT, hcard]
        exact h1 ▸ Finset.card_le_card hsubN
      rw [card_neighborFinset_eq_degree] at hcardN
      have := degree_le_two_of_clawFin4_free hfree u
      omega
  have hsum : ∑ v : Fin 4, H.degree v ≤ ∑ v : Fin 4, if v ∈ T then 2 else 0 :=
    Finset.sum_le_sum fun v _ ↦ hdeg_le v
  have hsum_rhs : (∑ v : Fin 4, if v ∈ T then 2 else 0) = 6 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      hcard]
    rfl
  rw [H.sum_degrees_eq_twice_card_edges, hsum_rhs] at hsum
  omega

private lemma copyCount_top_fin_eq_card_cliqueFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    G.copyCount (⊤ : SimpleGraph (Fin r)) = #(G.cliqueFinset r) := by
  have hlab : G.labelledCopyCount (⊤ : SimpleGraph (Fin r)) =
      r.factorial * #(G.cliqueFinset r) := by
    simpa only [Fintype.card_fin] using G.labelledCopyCount_top (V := Fin r)
  have haut : Nat.card ((⊤ : SimpleGraph (Fin r)) ≃g (⊤ : SimpleGraph (Fin r))) =
      r.factorial := by
    let e : ((⊤ : SimpleGraph (Fin r)) ≃g (⊤ : SimpleGraph (Fin r))) ≃ Equiv.Perm (Fin r) :=
      { toFun := fun σ ↦ σ.toEquiv
        invFun := fun σ ↦ ⟨σ, fun {a b} ↦ by simp [σ.injective.eq_iff]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have horb := labelledCopyCount_eq_card_iso_mul_copyCount G (⊤ : SimpleGraph (Fin r))
  rw [hlab, haut] at horb
  exact Nat.mul_left_cancel (Nat.factorial_pos r) horb.symm

private lemma clawFin4_free_cycleGraph_four : clawFin4.Free (cycleGraph 4) := by
  rintro ⟨f⟩
  have h01 : (cycleGraph 4).Adj (f 0) (f 1) :=
    f.toHom.map_adj ((clawFin4_adj 0 1).mpr (by decide))
  have h02 : (cycleGraph 4).Adj (f 0) (f 2) :=
    f.toHom.map_adj ((clawFin4_adj 0 2).mpr (by decide))
  have h03 : (cycleGraph 4).Adj (f 0) (f 3) :=
    f.toHom.map_adj ((clawFin4_adj 0 3).mpr (by decide))
  have h12 : f 1 ≠ f 2 := f.injective.ne (by decide)
  have h13 : f 1 ≠ f 3 := f.injective.ne (by decide)
  have h23 : f 2 ≠ f 3 := f.injective.ne (by decide)
  generalize f 0 = x0, f 1 = x1, f 2 = x2, f 3 = x3 at h01 h02 h03 h12 h13 h23
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;>
    revert h01 h02 h03 h12 h13 h23 <;> decide

private lemma copyCount_cycleGraph_four_two :
    (cycleGraph 4).copyCount (⊤ : SimpleGraph (Fin 2)) = 4 := by
  rw [copyCount_top_fin_two]
  decide

private lemma copyCount_cycleGraph_four_three :
    (cycleGraph 4).copyCount (⊤ : SimpleGraph (Fin 3)) = 0 := by
  rw [copyCount_top_fin_eq_card_cliqueFinset]
  decide

/-- $\mathrm{ex}(4, K_2, \mathcal{F}[4]) = 4$, achieved by $C_4$ on `Fin 4`. -/
theorem familyGeneralizedExtremalNumber_errataGraphF_four_two :
    familyGeneralizedExtremalNumber 4 (⊤ : SimpleGraph (Fin 2))
        (coveringFamily errataGraphF 4) = 4 := by
  classical
  apply le_antisymm
  · rw [familyGeneralizedExtremalNumber_le_iff]
    intro H hH
    have hfree : clawFin4.Free H :=
      (isFamilyFree_coveringFamily_errataGraphF_four_iff H).mp hH
    rw [copyCount_top_fin_two]
    exact card_edgeFinset_le_four_of_clawFin4_free hfree
  · have hC4_fam : IsFamilyFree (coveringFamily errataGraphF 4) (cycleGraph 4) :=
      (isFamilyFree_coveringFamily_errataGraphF_four_iff (cycleGraph 4)).mpr
        clawFin4_free_cycleGraph_four
    calc
      4 = (cycleGraph 4).copyCount (⊤ : SimpleGraph (Fin 2)) :=
        copyCount_cycleGraph_four_two.symm
      _ ≤ familyGeneralizedExtremalNumber 4 (⊤ : SimpleGraph (Fin 2))
            (coveringFamily errataGraphF 4) :=
        copyCount_le_familyGeneralizedExtremalNumber (Fintype.card_fin 4) hC4_fam

private def trianglePlusIsolatedFin4 : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ u ≠ 3 ∧ v ≠ 3
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma clawFin4_free_trianglePlusIsolatedFin4 :
    clawFin4.Free trianglePlusIsolatedFin4 := by
  rintro ⟨f⟩
  have h01 : trianglePlusIsolatedFin4.Adj (f 0) (f 1) :=
    f.toHom.map_adj ((clawFin4_adj 0 1).mpr (by decide))
  have h02 : trianglePlusIsolatedFin4.Adj (f 0) (f 2) :=
    f.toHom.map_adj ((clawFin4_adj 0 2).mpr (by decide))
  have h03 : trianglePlusIsolatedFin4.Adj (f 0) (f 3) :=
    f.toHom.map_adj ((clawFin4_adj 0 3).mpr (by decide))
  have h12 : f 1 ≠ f 2 := f.injective.ne (by decide)
  have h13 : f 1 ≠ f 3 := f.injective.ne (by decide)
  have h23 : f 2 ≠ f 3 := f.injective.ne (by decide)
  simp only [trianglePlusIsolatedFin4] at h01 h02 h03
  generalize f 0 = x0, f 1 = x1, f 2 = x2, f 3 = x3 at h01 h02 h03 h12 h13 h23
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> simp_all

private lemma copyCount_trianglePlusIsolatedFin4_three :
    trianglePlusIsolatedFin4.copyCount (⊤ : SimpleGraph (Fin 3)) = 1 := by
  classical
  rw [copyCount_top_fin_eq_card_cliqueFinset]
  have heq : trianglePlusIsolatedFin4.cliqueFinset 3 = {({0, 1, 2} : Finset (Fin 4))} := by
    ext T
    simp only [mem_cliqueFinset_iff, Finset.mem_singleton]
    constructor
    · intro ⟨hclq, hcard⟩
      have h3notT : (3 : Fin 4) ∉ T := by
        intro h3
        obtain ⟨u, hu, hu3⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) 3
        exact (hclq h3 hu hu3.symm).2.1 rfl
      have hsub : T ⊆ ({0, 1, 2} : Finset (Fin 4)) := by
        intro x hx
        have hx3 : x ≠ 3 := fun h ↦ h3notT (h ▸ hx)
        fin_cases x <;> simp_all
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
    · rintro rfl
      refine ⟨?_, by decide⟩
      intro u hu v hv huv
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rw [trianglePlusIsolatedFin4]
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp_all
  rw [heq, Finset.card_singleton]

/-- $\mathrm{ex}(4, K_3, \mathcal{F}[4]) = 1$, achieved by $K_3 \sqcup K_1$ on `Fin 4`. -/
theorem familyGeneralizedExtremalNumber_errataGraphF_four_three :
    familyGeneralizedExtremalNumber 4 (⊤ : SimpleGraph (Fin 3))
        (coveringFamily errataGraphF 4) = 1 := by
  classical
  apply le_antisymm
  · rw [familyGeneralizedExtremalNumber_le_iff]
    intro H hH
    have hfree : clawFin4.Free H :=
      (isFamilyFree_coveringFamily_errataGraphF_four_iff H).mp hH
    rw [copyCount_top_fin_eq_card_cliqueFinset]
    by_contra hgt
    have hge2 : 2 ≤ #(H.cliqueFinset 3) := by omega
    obtain ⟨T₁, hT₁, T₂, hT₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < #(H.cliqueFinset 3))
    obtain ⟨hclq₁, hcard₁⟩ := mem_cliqueFinset_iff.mp hT₁
    obtain ⟨hclq₂, hcard₂⟩ := mem_cliqueFinset_iff.mp hT₂
    have hex_y : ∃ y ∈ T₂, y ∉ T₁ := by
      by_contra hall
      push Not at hall
      exact hne (Finset.eq_of_subset_of_card_le hall (by omega)).symm
    obtain ⟨y, hyT₂, hyNotT₁⟩ := hex_y
    have huniv : insert y T₁ = (Finset.univ : Finset (Fin 4)) := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_insert_of_notMem hyNotT₁, hcard₁, Fintype.card_fin]
    have hdisj_contra : ¬ Disjoint T₁ T₂ := by
      intro hdisj
      have hcard_union : (T₁ ∪ T₂).card = 6 := by
        rw [Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂]
      have hle4 := Finset.card_le_card (Finset.subset_univ (T₁ ∪ T₂))
      rw [Finset.card_univ, Fintype.card_fin] at hle4
      omega
    obtain ⟨v, hvT₁, hvT₂⟩ := Finset.not_disjoint_iff.mp hdisj_contra
    have hsubN : (Finset.univ : Finset (Fin 4)).erase v ⊆ H.neighborFinset v := by
      intro x hx
      obtain ⟨hxv, -⟩ := Finset.mem_erase.mp hx
      rw [mem_neighborFinset]
      have hx_ins : x ∈ insert y T₁ := by rw [huniv]; exact Finset.mem_univ x
      rcases Finset.mem_insert.mp hx_ins with rfl | hxT₁
      · exact hclq₂ hvT₂ hyT₂ hxv.symm
      · exact hclq₁ hvT₁ hxT₁ hxv.symm
    have hcardN : 3 ≤ (H.neighborFinset v).card := by
      have h1 : ((Finset.univ : Finset (Fin 4)).erase v).card = 3 := by
        simp [Finset.card_erase_of_mem]
      exact h1 ▸ Finset.card_le_card hsubN
    rw [card_neighborFinset_eq_degree] at hcardN
    have := degree_le_two_of_clawFin4_free hfree v
    omega
  · have hH₃_fam : IsFamilyFree (coveringFamily errataGraphF 4) trianglePlusIsolatedFin4 :=
      (isFamilyFree_coveringFamily_errataGraphF_four_iff trianglePlusIsolatedFin4).mpr
        clawFin4_free_trianglePlusIsolatedFin4
    calc
      1 = trianglePlusIsolatedFin4.copyCount (⊤ : SimpleGraph (Fin 3)) :=
        copyCount_trianglePlusIsolatedFin4_three.symm
      _ ≤ familyGeneralizedExtremalNumber 4 (⊤ : SimpleGraph (Fin 3))
            (coveringFamily errataGraphF 4) :=
        copyCount_le_familyGeneralizedExtremalNumber (Fintype.card_fin 4) hH₃_fam

/-- $\mathrm{ex}(p, K_2, \mathcal{F}[p])$ attains its strict maximum on $p < 4$ at $p = 4$. -/
theorem strict_max_at_four :
    ∀ p : ℕ, p < 4 →
      familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin 2)) (coveringFamily errataGraphF p) <
        familyGeneralizedExtremalNumber 4 (⊤ : SimpleGraph (Fin 2))
          (coveringFamily errataGraphF 4) := by
  intro p hp
  rw [familyGeneralizedExtremalNumber_errataGraphF_four_two]
  have hle3 :
      familyGeneralizedExtremalNumber p (⊤ : SimpleGraph (Fin 2))
        (coveringFamily errataGraphF p) ≤ 3 := by
    rw [familyGeneralizedExtremalNumber_le_iff]
    intro H _
    classical
    rw [copyCount_top_fin_two]
    have hsub : H.edgeFinset ⊆
        (Finset.univ : Finset (Fin p)).sym2.filter fun e ↦ ¬ e.IsDiag := by
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, H.not_isDiag_of_mem_edgeFinset he⟩
    have hle := Finset.card_le_card hsub
    interval_cases p
    · exact hle.trans (by decide)
    · exact hle.trans (by decide)
    · exact hle.trans (by decide)
    · exact hle.trans (by decide)
  omega

end CoveringFamilyFour

/-! ### 3. Counterexample to the Exact Formula in Theorem 3 ($r = 3$, $s = 4$) -/

section CounterexampleTheorem

/-- For `errataGraphF` ($F = K_{1,3} \vee \overline{K_5}$), $s = 4$, and $r = 3$ (where
$p(F) = \top \ge 5$ and $\mathrm{ex}(p, K_2, \mathcal{F}[p])$ attains its strict maximum on
$p \le 4$ at $p = 4$), for all sufficiently large $n$ we have
$\mathrm{ex}(n, K_3, \{M_5, F\}) = 4(n - 4)$ whereas
$\mathrm{ex}(4, K_2, \mathcal{F}[4])(n - 4) + \mathrm{ex}(4, K_3, \mathcal{F}[4]) = 4(n - 4) + 1$.
-/
theorem errata_theorem3_exact_counterexample :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin 3))
          {matchingGraph 5, toFinGraph errataGraphF} = 4 * (n - 4) ∧
        familyGeneralizedExtremalNumber 4 (⊤ : SimpleGraph (Fin 2))
            (coveringFamily errataGraphF 4) * (n - 4) +
          familyGeneralizedExtremalNumber 4 (⊤ : SimpleGraph (Fin 3))
            (coveringFamily errataGraphF 4) = 4 * (n - 4) + 1 ∧
        familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin 3))
            {matchingGraph 5, toFinGraph errataGraphF} ≠
          familyGeneralizedExtremalNumber 4 (⊤ : SimpleGraph (Fin 2))
              (coveringFamily errataGraphF 4) * (n - 4) +
            familyGeneralizedExtremalNumber 4 (⊤ : SimpleGraph (Fin 3))
              (coveringFamily errataGraphF 4) := by
  classical
  obtain ⟨N₀, hN₀⟩ := theorem3_exact_and_unique errataGraphF (s := 4) (r := 3) (by decide)
    five_le_minIndepCovering_errataGraphF strict_max_at_four
  refine ⟨max N₀ 6, fun n hn ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := (le_max_left N₀ 6).trans hn
  have hn6 : 6 ≤ n := (le_max_right N₀ 6).trans hn
  obtain ⟨hex_eq, -⟩ := hN₀ n hnN₀
  have hC4_fam : IsFamilyFree (coveringFamily errataGraphF 4) (cycleGraph 4) :=
    (isFamilyFree_coveringFamily_errataGraphF_four_iff (cycleGraph 4)).mpr
      clawFin4_free_cycleGraph_four
  let 𝒮 : Set ℕ := {k : ℕ | ∃ H : SimpleGraph (Fin 4),
    IsFamilyFree (coveringFamily errataGraphF 4) H ∧
      H.copyCount (⊤ : SimpleGraph (Fin (3 - 1))) * (n - 4) +
        H.copyCount (⊤ : SimpleGraph (Fin 3)) = k}
  have h𝒮_ne : 𝒮.Nonempty :=
    ⟨4 * (n - 4), cycleGraph 4, hC4_fam, by
      change (cycleGraph 4).copyCount (⊤ : SimpleGraph (Fin 2)) * (n - 4) +
        (cycleGraph 4).copyCount (⊤ : SimpleGraph (Fin 3)) = 4 * (n - 4)
      rw [copyCount_cycleGraph_four_two, copyCount_cycleGraph_four_three]; simp⟩
  have h𝒮_bdd : BddAbove 𝒮 :=
    ((Set.finite_range (fun H : SimpleGraph (Fin 4) ↦
      H.copyCount (⊤ : SimpleGraph (Fin (3 - 1))) * (n - 4) +
        H.copyCount (⊤ : SimpleGraph (Fin 3)))).subset
      (by rintro _ ⟨H, _, rfl⟩; exact ⟨H, rfl⟩)).bddAbove
  have hsSup_eq : sSup 𝒮 = 4 * (n - 4) := by
    apply le_antisymm
    · refine csSup_le h𝒮_ne ?_
      rintro _ ⟨H, hH, rfl⟩
      have hfree : clawFin4.Free H :=
        (isFamilyFree_coveringFamily_errataGraphF_four_iff H).mp hH
      have htri_le : H.copyCount (⊤ : SimpleGraph (Fin 3)) ≤ 1 := by
        rw [← familyGeneralizedExtremalNumber_errataGraphF_four_three]
        exact copyCount_le_familyGeneralizedExtremalNumber (Fintype.card_fin 4) hH
      by_cases htri0 : H.copyCount (⊤ : SimpleGraph (Fin 3)) = 0
      · have hedges_le : H.copyCount (⊤ : SimpleGraph (Fin (3 - 1))) ≤ 4 := by
          change H.copyCount (⊤ : SimpleGraph (Fin 2)) ≤ 4
          rw [copyCount_top_fin_two]
          exact card_edgeFinset_le_four_of_clawFin4_free hfree
        rw [htri0, Nat.add_zero]
        exact Nat.mul_le_mul_right (n - 4) hedges_le
      · have htri1 : H.copyCount (⊤ : SimpleGraph (Fin 3)) = 1 := by omega
        rw [copyCount_top_fin_eq_card_cliqueFinset, Finset.card_eq_one] at htri1
        obtain ⟨T, hTeq⟩ := htri1
        have hT : T ∈ H.cliqueFinset 3 := hTeq ▸ Finset.mem_singleton_self T
        have hedges_le3 : H.copyCount (⊤ : SimpleGraph (Fin (3 - 1))) ≤ 3 := by
          change H.copyCount (⊤ : SimpleGraph (Fin 2)) ≤ 3
          rw [copyCount_top_fin_two]
          exact card_edgeFinset_le_three_of_clawFin4_free_of_clique3 hfree hT
        have htri_eq1 : H.copyCount (⊤ : SimpleGraph (Fin 3)) = 1 := by omega
        rw [htri_eq1]
        have hmul : H.copyCount (⊤ : SimpleGraph (Fin (3 - 1))) * (n - 4) ≤ 3 * (n - 4) :=
          Nat.mul_le_mul_right (n - 4) hedges_le3
        omega
    · refine le_csSup h𝒮_bdd ⟨cycleGraph 4, hC4_fam, ?_⟩
      change (cycleGraph 4).copyCount (⊤ : SimpleGraph (Fin 2)) * (n - 4) +
        (cycleGraph 4).copyCount (⊤ : SimpleGraph (Fin 3)) = 4 * (n - 4)
      rw [copyCount_cycleGraph_four_two, copyCount_cycleGraph_four_three]; simp
  have hcand :
      familyGeneralizedExtremalNumber 4 (⊤ : SimpleGraph (Fin 2))
          (coveringFamily errataGraphF 4) * (n - 4) +
        familyGeneralizedExtremalNumber 4 (⊤ : SimpleGraph (Fin 3))
          (coveringFamily errataGraphF 4) = 4 * (n - 4) + 1 := by
    rw [familyGeneralizedExtremalNumber_errataGraphF_four_two,
      familyGeneralizedExtremalNumber_errataGraphF_four_three]
  have hex_val :
      familyGeneralizedExtremalNumber n (⊤ : SimpleGraph (Fin 3))
        {matchingGraph 5, toFinGraph errataGraphF} = 4 * (n - 4) :=
    hex_eq.trans hsSup_eq
  refine ⟨hex_val, hcand, ?_⟩
  rw [hex_val, hcand]
  omega

end CounterexampleTheorem

end Papers.arxiv_2307_11983

end
