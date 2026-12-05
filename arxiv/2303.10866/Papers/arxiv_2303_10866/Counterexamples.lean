module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajaykrishnan E S, Soumen Maity, Abhishek
   Sahu, Saket Saurabh, "An Improved Exact Algorithm for Knot-Free Vertex Deletion",
   arXiv:2303.10866, https://arxiv.org/abs/2303.10866. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_10866.LowerBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Compiled Counterexamples and Joint Non-Vacuity Witnesses (`arXiv:2303.10866`)

This module commits compiling, `0`-`sorry`, standard-Lean-axioms counterexample theorems for every
compiled source-statement discrepancy documented in `Papers/arxiv_2303_10866/README.md`
(`## Formalization Notes`), together with a non-degenerate intended-domain joint-hypothesis witness
for the headline theorems:

1. `counterexample_claim1_self_in_outReach`: Proposition 2 (`claim:1`, `main.tex:189`) requires
   self-exclusion `R⁺(x) \ {x}`.
2. `counterexample_rr2_semidecided`: Reduction Rule 2 (`rr2`, `main.tex:180`) can decrease
   `Definition 2` `kfvdOpt` when deleting a semi-decided source (`v ∉ U`).
3. `counterexample_rr3_semidecided`: Reduction Rule 3 (`rr3`, `main.tex:183`) can decrease
   `Definition 2` `kfvdOpt` when deleting a semi-decided sink (`v ∉ U`).
4. `counterexample_lemma2_two_cycle`: Lemma 2 (`lem:neighbourhood`, `main.tex:303`) fails on a
   6-vertex loopless digraph with a solitary semi-decided 2-cycle (`|𝒞₁| = 3 > 2`).
5. `counterexample_lemma4_semidecided_survivor`: Lemma 4 (`lem:subroutine3`, `main.tex:378-380`)
   fails for `Definition 2` `kfvdOpt` on a 5-vertex loopless digraph when `y ∈ 𝒮ₓ \ U`.
6. `counterexample_lemma4_symmetric_Dx`: Lemma 4 (`lem:subroutine3`, `main.tex:376`) fails even on
   a 5-vertex oriented (2-cycle-free) digraph under the symmetric definition of `Dₓ`.
7. `counterexample_subroutine3_arbitrary_y_bv`: Subroutine 3 Subcase 2.2 (`main.tex:476`) produces
   post-RR2/RR3 drops `[12, 10, 13]` (`(3.0, 2.5, 3.25)`) with `charSum > 1` at `1.4549^(1/4)` on
   a 6-vertex loopless digraph when an arbitrary `y ∈ 𝒮ₓ \ U` is chosen.
8. `nonvacuity_witness_main_theorems`: joint non-degenerate intended-domain witness (`6` vertices,
   `2` disjoint triangles, `9` minimal KFVDs, `kfvdNum = 2`).
-/

public section

namespace Papers.arxiv_2303_10866

open Cslib.BranchingVector

/-- Helper: if `A` is closed under outgoing arcs in `D[W]` and `u ∈ A`, then every vertex
reachable from `u` in `D[W]` stays in `A`. -/
private theorem reachesIn_mem_of_closed {V : Type*} {D : Digraph V}
    {W A : Finset V} (hclosed : ∀ a ∈ A, ∀ b ∈ W, D.Adj a b → b ∈ A)
    {u v : V} (hu : u ∈ A) (hr : ReachesIn D W u v) : v ∈ A := by
  induction hr with
  | refl => exact hu
  | tail _ hstep ih => exact hclosed _ ih _ hstep.2.1 hstep.2.2

/-- Helper evaluating `phi4 A U` via `3 * |U ∩ A| + |A|` (kernel-decidable on concrete sets). -/
private theorem phi4_eq_three_mul_inter_add {V : Type*} [DecidableEq V] (A U : Finset V) :
    phi4 A U = 3 * (U ∩ A).card + A.card := by
  rw [phi4_congr_inter, phi4_eq_three_mul_card_add Finset.inter_subset_right]

/-! ### 1. Proposition 2 (`claim:1`) self-exclusion counterexample -/

/-- The directed 2-cycle on `Fin 2`. -/
def twoCycleDigraph : Digraph (Fin 2) where
  Adj u v := u ≠ v

instance : Std.Irrefl twoCycleDigraph.Adj := ⟨fun _ h ↦ h rfl⟩
instance : DecidableRel twoCycleDigraph.Adj := fun u v ↦ inferInstanceAs (Decidable (u ≠ v))

/-- Counterexample to literal `Z_min ∩ R⁺(x) = ∅` in Proposition 2 (`claim:1`, `main.tex:189`):
on the 2-cycle `0 ↔ 1`, `S = {1}` is a minimal feasible solution with sink `0 ∈ Z_min ∩ R⁺(0)`. -/
theorem counterexample_claim1_self_in_outReach :
    ∃ (S : Finset (Fin 2)) (x : Fin 2),
      IsMinimalFeasible twoCycleDigraph Finset.univ Finset.univ S ∧
      IsSinkIn twoCycleDigraph (Finset.univ \ S) x ∧
      ¬ Disjoint (sinksIn twoCycleDigraph (Finset.univ \ S))
        (outReach twoCycleDigraph Finset.univ Finset.univ x) := by
  refine ⟨{1}, 0, ?_, ?_, ?_⟩
  · have hsink0 : IsSinkIn twoCycleDigraph (Finset.univ \ {1}) 0 := by
      refine ⟨by decide, fun w hw hadj ↦ ?_⟩
      fin_cases w
      · exact hadj rfl
      · simp at hw
    have hkf : IsKFVDIn twoCycleDigraph Finset.univ {1} := by
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [isKnotFreeIn_iff_forall_reaches_sink]
      intro u hu
      fin_cases u
      · exact ⟨0, hsink0, reachesIn_refl _ _ _⟩
      · simp at hu
    refine ⟨⟨hkf, fun _ _ ↦ Finset.mem_univ _⟩, fun S' hss hS' ↦ ?_⟩
    have hS'_empty : S' = ∅ := by
      have hcard : S'.card < ({1} : Finset (Fin 2)).card := Finset.card_lt_card hss
      rw [Finset.card_singleton] at hcard
      exact Finset.card_eq_zero.mp (by omega)
    rw [hS'_empty] at hS'
    have hkf0 := hS'.kfvd.knotFree
    rw [Finset.sdiff_empty] at hkf0
    apply hkf0 Finset.univ
    refine ⟨Finset.Subset.refl _, by decide, ?_, fun _ _ w _ _ ↦ Finset.mem_univ w⟩
    intro u _ v _
    fin_cases u <;> fin_cases v
    · exact stronglyConnectedIn_refl _ _ _
    · exact ⟨reachesIn_single (Finset.mem_univ _) (Finset.mem_univ _) (by decide),
        reachesIn_single (Finset.mem_univ _) (Finset.mem_univ _) (by decide)⟩
    · exact ⟨reachesIn_single (Finset.mem_univ _) (Finset.mem_univ _) (by decide),
        reachesIn_single (Finset.mem_univ _) (Finset.mem_univ _) (by decide)⟩
    · exact stronglyConnectedIn_refl _ _ _
  · refine ⟨by decide, fun w hw hadj ↦ ?_⟩
    fin_cases w
    · exact hadj rfl
    · simp at hw
  · rw [Finset.not_disjoint_iff]
    refine ⟨0, mem_sinksIn_iff.mpr ⟨by decide, fun w hw hadj ↦ ?_⟩,
      mem_outReach_iff.mpr ⟨Finset.mem_univ _, self_mem_inReach (Finset.mem_univ _)⟩⟩
    fin_cases w
    · exact hadj rfl
    · simp at hw

/-! ### 2. Reduction Rule 2 counterexample on a semi-decided source -/

/-- 3-vertex digraph `0 → 1`, `1 ↔ 2` witnessing failure of literal RR2 on semi-decided sources. -/
def rr2CounterDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)

instance : Std.Irrefl rr2CounterDigraph.Adj :=
  ⟨fun u h ↦ by fin_cases u <;> simp [rr2CounterDigraph] at h⟩

instance : DecidableRel rr2CounterDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))

/-- Counterexample to literal Reduction Rule 2 (`rr2`, `main.tex:180`) on `(D, φ)` with a
semi-decided source `v = 0 ∉ U = {2}`: `N⁻(0) = ∅`, yet `kfvdOpt(D, U) = 2 ≠ 1 = kfvdOpt(D-0, U)`.
-/
theorem counterexample_rr2_semidecided :
    inNbrs rr2CounterDigraph Finset.univ 0 = ∅ ∧
      (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) ∧
      kfvdOpt rr2CounterDigraph Finset.univ {2} = 2 ∧
      kfvdOpt rr2CounterDigraph (Finset.univ.erase 0) (({2} : Finset (Fin 3)).erase 0) ≤ 1 ∧
      kfvdOpt rr2CounterDigraph Finset.univ {2} ≠
        kfvdOpt rr2CounterDigraph (Finset.univ.erase 0) (({2} : Finset (Fin 3)).erase 0) := by
  have hin0 : inNbrs rr2CounterDigraph Finset.univ 0 = ∅ := by
    ext u
    rw [mem_inNbrs_iff]
    simp only [Finset.notMem_empty, iff_false]
    rintro ⟨_, hadj⟩
    fin_cases u <;> simp [rr2CounterDigraph] at hadj
  have hfeas01 : IsFeasible rr2CounterDigraph Finset.univ {2} {0, 1} := by
    have hsink2 : IsSinkIn rr2CounterDigraph (Finset.univ \ {0, 1}) 2 := by
      refine ⟨by decide, fun w hw hadj ↦ ?_⟩
      fin_cases w <;> simp [rr2CounterDigraph] at hw hadj
    refine ⟨⟨Finset.subset_univ _, ?_⟩, fun s hs ↦ ?_⟩
    · rw [isKnotFreeIn_iff_forall_reaches_sink]
      intro u hu
      fin_cases u
      · simp at hu
      · simp at hu
      · exact ⟨2, hsink2, reachesIn_refl _ _ _⟩
    · have hmem := hs.mem
      fin_cases s
      · simp at hmem
      · simp at hmem
      · exact Finset.mem_singleton_self 2
  have hge2 : 2 ≤ kfvdOpt rr2CounterDigraph Finset.univ {2} := by
    obtain ⟨S, hS, hcard⟩ := exists_isOptimalFeasible rr2CounterDigraph Finset.univ {2}
    rw [← hcard]
    have h1S : (1 : Fin 3) ∈ S := by
      by_contra h1not
      have hrem : (1 : Fin 3) ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1not⟩
      obtain ⟨s, hs, _⟩ :=
        isKnotFreeIn_iff_forall_reaches_sink.mp hS.feasible.kfvd.knotFree 1 hrem
      have hs2 : s = 2 := Finset.mem_singleton.mp (hS.feasible.sinks_mem s hs)
      subst hs2
      exact hs.no_out 1 hrem (by simp [rr2CounterDigraph])
    have h0S : (0 : Fin 3) ∈ S := by
      by_contra h0not
      have hsink0 : IsSinkIn rr2CounterDigraph (Finset.univ \ S) 0 := by
        refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0not⟩, fun w hw hadj ↦ ?_⟩
        fin_cases w
        · simp [rr2CounterDigraph] at hadj
        · exact (Finset.mem_sdiff.mp hw).2 h1S
        · simp [rr2CounterDigraph] at hadj
      have h02 := hS.feasible.sinks_mem 0 hsink0
      simp at h02
    have hsub : ({0, 1} : Finset (Fin 3)) ⊆ S := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> assumption
    exact (by decide : 2 ≤ ({0, 1} : Finset (Fin 3)).card).trans (Finset.card_le_card hsub)
  have hopt_eq : kfvdOpt rr2CounterDigraph Finset.univ {2} = 2 :=
    le_antisymm ((kfvdOpt_le_card hfeas01).trans (by decide)) hge2
  have hfeas1 : IsFeasible rr2CounterDigraph (Finset.univ.erase 0) (({2} : Finset (Fin 3)).erase 0)
      {1} := by
    have hsink2 : IsSinkIn rr2CounterDigraph (Finset.univ.erase 0 \ {1}) 2 := by
      refine ⟨by decide, fun w hw hadj ↦ ?_⟩
      fin_cases w <;> simp [rr2CounterDigraph] at hw hadj
    refine ⟨⟨by decide, ?_⟩, fun s hs ↦ ?_⟩
    · rw [isKnotFreeIn_iff_forall_reaches_sink]
      intro u hu
      fin_cases u
      · simp at hu
      · simp at hu
      · exact ⟨2, hsink2, reachesIn_refl _ _ _⟩
    · have hmem := hs.mem
      fin_cases s
      · simp at hmem
      · simp at hmem
      · decide
  have hle1 : kfvdOpt rr2CounterDigraph (Finset.univ.erase 0)
      (({2} : Finset (Fin 3)).erase 0) ≤ 1 :=
    (kfvdOpt_le_card hfeas1).trans (by decide)
  exact ⟨hin0, by decide, hopt_eq, hle1, by omega⟩

/-! ### 3. Reduction Rule 3 counterexample on a semi-decided sink -/

/-- 3-vertex digraph `0 ↔ 1`, `0 → 2` witnessing failure of literal RR3 on semi-decided sinks. -/
def rr3CounterDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2)

instance : Std.Irrefl rr3CounterDigraph.Adj :=
  ⟨fun u h ↦ by fin_cases u <;> simp [rr3CounterDigraph] at h⟩

instance : DecidableRel rr3CounterDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2)))

/-- Counterexample to literal Reduction Rule 3 (`rr3`, `main.tex:183`) on `(D, φ)` with a
semi-decided sink `v = 2 ∉ U = {0, 1}`: `N⁺(2) = ∅`, yet `kfvdOpt(D, U) ≥ 2` while
`kfvdOpt(D - R(2), U \ R(2)) = 0`. -/
theorem counterexample_rr3_semidecided :
    outNbrs rr3CounterDigraph Finset.univ 2 = ∅ ∧
      (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) ∧
      2 ≤ kfvdOpt rr3CounterDigraph Finset.univ {0, 1} ∧
      kfvdOpt rr3CounterDigraph (Finset.univ \ reachSet rr3CounterDigraph Finset.univ 2)
        (({0, 1} : Finset (Fin 3)) \ reachSet rr3CounterDigraph Finset.univ 2) = 0 ∧
      kfvdOpt rr3CounterDigraph Finset.univ {0, 1} ≠
        kfvdOpt rr3CounterDigraph (Finset.univ \ reachSet rr3CounterDigraph Finset.univ 2)
          (({0, 1} : Finset (Fin 3)) \ reachSet rr3CounterDigraph Finset.univ 2) := by
  have hout2 : outNbrs rr3CounterDigraph Finset.univ 2 = ∅ := by
    ext v
    rw [mem_outNbrs_iff]
    simp only [Finset.notMem_empty, iff_false]
    rintro ⟨_, hadj⟩
    fin_cases v <;> simp [rr3CounterDigraph] at hadj
  have hge2 : 2 ≤ kfvdOpt rr3CounterDigraph Finset.univ {0, 1} := by
    obtain ⟨S, hS, hcard⟩ := exists_isOptimalFeasible rr3CounterDigraph Finset.univ {0, 1}
    rw [← hcard]
    have h2S : (2 : Fin 3) ∈ S := by
      by_contra h2not
      have hsink2 : IsSinkIn rr3CounterDigraph (Finset.univ \ S) 2 := by
        refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2not⟩, fun w _ hadj ↦ ?_⟩
        fin_cases w <;> simp [rr3CounterDigraph] at hadj
      have h2U := hS.feasible.sinks_mem 2 hsink2
      simp at h2U
    have h01 : (0 : Fin 3) ∈ S ∨ (1 : Fin 3) ∈ S := by
      by_contra hno
      push Not at hno
      apply hS.feasible.kfvd.knotFree {0, 1}
      refine ⟨?_, by decide, ?_, ?_⟩
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by tauto⟩
      · intro u hu v hv
        have h0rem : (0 : Fin 3) ∈ Finset.univ \ S :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hno.1⟩
        have h1rem : (1 : Fin 3) ∈ Finset.univ \ S :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hno.2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact stronglyConnectedIn_refl _ _ _
        · exact ⟨reachesIn_single h0rem h1rem (by simp [rr3CounterDigraph]),
            reachesIn_single h1rem h0rem (by simp [rr3CounterDigraph])⟩
        · exact ⟨reachesIn_single h1rem h0rem (by simp [rr3CounterDigraph]),
            reachesIn_single h0rem h1rem (by simp [rr3CounterDigraph])⟩
        · exact stronglyConnectedIn_refl _ _ _
      · intro u hu w hw hadj
        have hw2 : w ≠ 2 := fun h ↦ (Finset.mem_sdiff.mp hw).2 (h ▸ h2S)
        fin_cases w
        · decide
        · decide
        · exact (hw2 rfl).elim
    rcases h01 with h0 | h1
    · have hsub : ({0, 2} : Finset (Fin 3)) ⊆ S := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> assumption
      exact (by decide : 2 ≤ ({0, 2} : Finset (Fin 3)).card).trans (Finset.card_le_card hsub)
    · have hsub : ({1, 2} : Finset (Fin 3)) ⊆ S := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> assumption
      exact (by decide : 2 ≤ ({1, 2} : Finset (Fin 3)).card).trans (Finset.card_le_card hsub)
  have hR2 : reachSet rr3CounterDigraph Finset.univ 2 = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true]
    refine inReach_subset_reachSet _ _ _ (mem_inReach_iff.mpr ⟨Finset.mem_univ _, ?_⟩)
    rw [hout2, Finset.sdiff_empty]
    fin_cases v
    · exact reachesIn_single (Finset.mem_univ _) (Finset.mem_univ _) (by simp [rr3CounterDigraph])
    · exact reachesIn_trans (v := (0 : Fin 3))
        (reachesIn_single (Finset.mem_univ _) (Finset.mem_univ _) (by simp [rr3CounterDigraph]))
        (reachesIn_single (Finset.mem_univ _) (Finset.mem_univ _) (by simp [rr3CounterDigraph]))
    · exact reachesIn_refl _ _ _
  have hopt0 : kfvdOpt rr3CounterDigraph (Finset.univ \ reachSet rr3CounterDigraph Finset.univ 2)
      (({0, 1} : Finset (Fin 3)) \ reachSet rr3CounterDigraph Finset.univ 2) = 0 := by
    rw [hR2, Finset.sdiff_self]
    have hfeas0 : IsFeasible rr3CounterDigraph ∅ ({0, 1} \ Finset.univ) ∅ :=
      ⟨isKFVDIn_self _ ∅, fun s hs ↦ (Finset.notMem_empty s (Finset.sdiff_subset hs.mem)).elim⟩
    exact Nat.eq_zero_of_le_zero ((kfvdOpt_le_card hfeas0).trans (by simp))
  exact ⟨hout2, by decide, hge2, hopt0, by omega⟩

/-! ### 4. Lemma 2 (`lem:neighbourhood`) solitary semi-decided 2-cycle counterexample -/

/-- 6-vertex loopless digraph with arcs `0→2, 1→4, 2→3, 3→2, 4→{0,1,5}, 5→3` and `U = {0,1,3,5}`. -/
def lem2CounterDigraph : Digraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 4 ∧ (v = 0 ∨ v = 1 ∨ v = 5)) ∨ (u = 5 ∧ v = 3)

instance : Std.Irrefl lem2CounterDigraph.Adj :=
  ⟨fun u h ↦ by fin_cases u <;> simp [lem2CounterDigraph] at h⟩

instance : DecidableRel lem2CounterDigraph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
     (u = 4 ∧ (v = 0 ∨ v = 1 ∨ v = 5)) ∨ (u = 5 ∧ v = 3)))

/-- Counterexample to literal Lemma 2 (`lem:neighbourhood`, `main.tex:303`): on the 6-vertex
loopless digraph `lem2CounterDigraph` with `U = {0, 1, 3, 5}`, `NoSourceSink` and `Sub1Done` hold,
yet `|𝒞₁| = 3 > 2`. -/
theorem counterexample_lemma2_two_cycle :
    let U : Finset (Fin 6) := {0, 1, 3, 5}
    NoSourceSink lem2CounterDigraph Finset.univ ∧
      Sub1Done lem2CounterDigraph Finset.univ U ∧
      (1 : Fin 6) ∈ U ∧
      ¬ (candSinkSet lem2CounterDigraph Finset.univ U 1).card ≤ 2 := by
  intro U
  have hnss : NoSourceSink lem2CounterDigraph Finset.univ := by
    refine ⟨fun v _ ↦ ?_, fun v _ ↦ ?_⟩
    · fin_cases v
      · exact ⟨4, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem2CounterDigraph]⟩⟩
      · exact ⟨4, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem2CounterDigraph]⟩⟩
      · exact ⟨0, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem2CounterDigraph]⟩⟩
      · exact ⟨2, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem2CounterDigraph]⟩⟩
      · exact ⟨1, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem2CounterDigraph]⟩⟩
      · exact ⟨4, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem2CounterDigraph]⟩⟩
    · fin_cases v
      · exact ⟨2, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem2CounterDigraph]⟩⟩
      · exact ⟨4, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem2CounterDigraph]⟩⟩
      · exact ⟨3, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem2CounterDigraph]⟩⟩
      · exact ⟨2, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem2CounterDigraph]⟩⟩
      · exact ⟨0, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem2CounterDigraph]⟩⟩
      · exact ⟨3, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem2CounterDigraph]⟩⟩
  have h4_in_0 : (4 : Fin 6) ∈ inReach lem2CounterDigraph Finset.univ 0 := by
    refine mem_inReach_iff.mpr
      ⟨Finset.mem_univ _, reachesIn_single ?_ ?_ (by simp [lem2CounterDigraph])⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        rw [mem_outNbrs_iff]; simp [lem2CounterDigraph]⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, not_mem_outNbrs_self _ _⟩
  have h4_in_5 : (4 : Fin 6) ∈ inReach lem2CounterDigraph Finset.univ 5 := by
    refine mem_inReach_iff.mpr
      ⟨Finset.mem_univ _, reachesIn_single ?_ ?_ (by simp [lem2CounterDigraph])⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        rw [mem_outNbrs_iff]; simp [lem2CounterDigraph]⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, not_mem_outNbrs_self _ _⟩
  have h4_in_3 : (4 : Fin 6) ∈ inReach lem2CounterDigraph Finset.univ 3 := by
    refine mem_inReach_iff.mpr ⟨Finset.mem_univ _, reachesIn_trans (v := (5 : Fin 6))
      (reachesIn_single ?_ ?_ (by simp [lem2CounterDigraph]))
      (reachesIn_single ?_ ?_ (by simp [lem2CounterDigraph]))⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        rw [mem_outNbrs_iff]; simp [lem2CounterDigraph]⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        rw [mem_outNbrs_iff]; simp [lem2CounterDigraph]⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        rw [mem_outNbrs_iff]; simp [lem2CounterDigraph]⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, not_mem_outNbrs_self _ _⟩
  have h3_le_C1 : 3 ≤ (candSinkSet lem2CounterDigraph Finset.univ U 1).card := by
    have hsub : ({0, 3, 5} : Finset (Fin 6)) ⊆ candSinkSet lem2CounterDigraph Finset.univ U 1 := by
      intro s hs
      have h4o : (4 : Fin 6) ∈ outNbrs lem2CounterDigraph Finset.univ 1 :=
        mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem2CounterDigraph]⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact mem_candSinkSet_iff.mpr ⟨4, h4o, mem_outReach_iff.mpr ⟨by decide, h4_in_0⟩⟩
      · exact mem_candSinkSet_iff.mpr ⟨4, h4o, mem_outReach_iff.mpr ⟨by decide, h4_in_3⟩⟩
      · exact mem_candSinkSet_iff.mpr ⟨4, h4o, mem_outReach_iff.mpr ⟨by decide, h4_in_5⟩⟩
    exact (by decide : 3 ≤ ({0, 3, 5} : Finset (Fin 6)).card).trans (Finset.card_le_card hsub)
  have hsub1 : Sub1Done lem2CounterDigraph Finset.univ U := by
    intro v hv
    have hclosed_23 : ∀ a ∈ ({2, 3} : Finset (Fin 6)), ∀ b ∈ (Finset.univ : Finset (Fin 6)),
        lem2CounterDigraph.Adj a b → b ∈ ({2, 3} : Finset (Fin 6)) := by
      intro a ha b _ hadj; fin_cases a <;> fin_cases b <;> simp [lem2CounterDigraph] at ha hadj ⊢
    have hclosed_023 : ∀ a ∈ ({0, 2, 3} : Finset (Fin 6)), ∀ b ∈ (Finset.univ : Finset (Fin 6)),
        lem2CounterDigraph.Adj a b → b ∈ ({0, 2, 3} : Finset (Fin 6)) := by
      intro a ha b _ hadj; fin_cases a <;> fin_cases b <;> simp [lem2CounterDigraph] at ha hadj ⊢
    have hclosed_235 : ∀ a ∈ ({2, 3, 5} : Finset (Fin 6)), ∀ b ∈ (Finset.univ : Finset (Fin 6)),
        lem2CounterDigraph.Adj a b → b ∈ ({2, 3, 5} : Finset (Fin 6)) := by
      intro a ha b _ hadj; fin_cases a <;> fin_cases b <;> simp [lem2CounterDigraph] at ha hadj ⊢
    have h1_not_or : ∀ u ∈ ({0, 2, 3, 5} : Finset (Fin 6)),
        (1 : Fin 6) ∉ outReach lem2CounterDigraph Finset.univ U u := by
      intro u hu hmem
      have hreach :=
        reachesIn_mono Finset.sdiff_subset (mem_inReach_iff.mp (mem_outReach_iff.mp hmem).2).2
      have hclosed : ∀ a ∈ ({0, 2, 3, 5} : Finset (Fin 6)), ∀ b ∈ (Finset.univ : Finset (Fin 6)),
          lem2CounterDigraph.Adj a b → b ∈ ({0, 2, 3, 5} : Finset (Fin 6)) := by
        intro a ha b _ hadj; fin_cases a <;> fin_cases b <;> simp [lem2CounterDigraph] at ha hadj ⊢
      have h1in := reachesIn_mem_of_closed hclosed hu hreach
      simp at h1in
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · -- `v = 0`: `R(0) ⊆ {0, 1, 2, 4}` (`phi4 ≤ 10`), `R⁺(0) \ R(0) = ∅`
      have hRsub : reachSet lem2CounterDigraph Finset.univ 0 ⊆ {0, 1, 2, 4} := by
        intro w hw
        rcases mem_reachSet_iff.mp hw with ho | hi
        · have hadj := (mem_outNbrs_iff.mp ho).2
          fin_cases w <;> simp [lem2CounterDigraph] at hadj ⊢
        · have hreach := reachesIn_mono Finset.sdiff_subset (mem_inReach_iff.mp hi).2
          fin_cases w
          · decide
          · decide
          · decide
          · exfalso; exact (by decide : (0 : Fin 6) ∉ ({2, 3} : Finset (Fin 6)))
              (reachesIn_mem_of_closed hclosed_23 (by decide) hreach)
          · decide
          · exfalso; exact (by decide : (0 : Fin 6) ∉ ({2, 3, 5} : Finset (Fin 6)))
              (reachesIn_mem_of_closed hclosed_235 (by decide) hreach)
      have hOR_empty : outReach lem2CounterDigraph Finset.univ U 0 \
          reachSet lem2CounterDigraph Finset.univ 0 = ∅ := by
        ext s
        simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
        intro hs_or hs_notR
        have hsU := (mem_outReach_iff.mp hs_or).1
        have h0_in := (mem_inReach_iff.mp (mem_outReach_iff.mp hs_or).2).2
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hsU
        rcases hsU with rfl | rfl | rfl | rfl
        · exact hs_notR (self_mem_reachSet (Finset.mem_univ _))
        · exact h1_not_or 0 (by decide) hs_or
        · obtain ⟨w, hw_sdiff, hadj, _⟩ := exists_step_of_reachesIn_ne h0_in (by decide)
          have hw2 : w = 2 := by fin_cases w <;> simp [lem2CounterDigraph] at hadj ⊢
          subst hw2
          exact (Finset.mem_sdiff.mp hw_sdiff).2
            (mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem2CounterDigraph]⟩)
        · exact (by decide : (5 : Fin 6) ∉ ({0, 2, 3} : Finset (Fin 6)))
            (reachesIn_mem_of_closed hclosed_023 (by decide)
              (reachesIn_mono Finset.sdiff_subset h0_in))
      rw [drop4_eq, hOR_empty, Finset.card_empty]
      have hphi := phi4_mono hRsub (Finset.Subset.refl U)
      have h10 : phi4 ({0, 1, 2, 4} : Finset (Fin 6)) U = 10 := by
        rw [phi4_eq_three_mul_inter_add]; decide
      omega
    · -- `v = 1`: `R(1) ⊆ {1, 4}` (`phi4 ≤ 5`), `|R⁺(1) \ R(1)| ≤ 3`
      have hRsub : reachSet lem2CounterDigraph Finset.univ 1 ⊆ {1, 4} := by
        intro w hw
        rcases mem_reachSet_iff.mp hw with ho | hi
        · have hadj := (mem_outNbrs_iff.mp ho).2
          fin_cases w <;> simp [lem2CounterDigraph] at hadj ⊢
        · by_cases hw1 : w = 1
          · subst hw1; decide
          · obtain ⟨u, hu_sdiff, _, hadj⟩ :=
              exists_prev_of_reachesIn_ne (mem_inReach_iff.mp hi).2 hw1
            have hu4 : u = 4 := by fin_cases u <;> simp [lem2CounterDigraph] at hadj ⊢
            subst hu4
            exact ((Finset.mem_sdiff.mp hu_sdiff).2
              (mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem2CounterDigraph]⟩)).elim
      have hORsub : outReach lem2CounterDigraph Finset.univ U 1 \
          reachSet lem2CounterDigraph Finset.univ 1 ⊆ {0, 3, 5} := by
        intro s hs
        have hsU := (mem_outReach_iff.mp (Finset.mem_sdiff.mp hs).1).1
        have hs_not1 : s ≠ 1 := fun h ↦
          (Finset.mem_sdiff.mp hs).2 (h ▸ self_mem_reachSet (Finset.mem_univ _))
        fin_cases s <;> simp [U] at hsU hs_not1 ⊢
      rw [drop4_eq]
      have hphi := phi4_mono hRsub (Finset.Subset.refl U)
      have h5 : phi4 ({1, 4} : Finset (Fin 6)) U = 5 := by
        rw [phi4_eq_three_mul_inter_add]; decide
      have hc3 : (outReach lem2CounterDigraph Finset.univ U 1 \
          reachSet lem2CounterDigraph Finset.univ 1).card ≤ 3 :=
        (Finset.card_le_card hORsub).trans (by decide)
      omega
    · -- `v = 3`: `R(3) ⊆ {1, 2, 3, 4, 5}` (`phi4 ≤ 14`), `R⁺(3) \ R(3) = ∅`
      have hRsub : reachSet lem2CounterDigraph Finset.univ 3 ⊆ {1, 2, 3, 4, 5} := by
        intro w hw
        rcases mem_reachSet_iff.mp hw with ho | hi
        · have hadj := (mem_outNbrs_iff.mp ho).2
          fin_cases w <;> simp [lem2CounterDigraph] at hadj ⊢
        · by_cases hw0 : w = 0
          · subst hw0
            obtain ⟨u, hu_sdiff, hadj, _⟩ :=
              exists_step_of_reachesIn_ne (mem_inReach_iff.mp hi).2 (by decide)
            have hu2 : u = 2 := by fin_cases u <;> simp [lem2CounterDigraph] at hadj ⊢
            subst hu2
            exact ((Finset.mem_sdiff.mp hu_sdiff).2
              (mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem2CounterDigraph]⟩)).elim
          · fin_cases w <;> simp at hw0 ⊢
      have hOR_empty : outReach lem2CounterDigraph Finset.univ U 3 \
          reachSet lem2CounterDigraph Finset.univ 3 = ∅ := by
        ext s
        simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
        intro hs_or hs_notR
        have hsU := (mem_outReach_iff.mp hs_or).1
        have h3_in := (mem_inReach_iff.mp (mem_outReach_iff.mp hs_or).2).2
        have h3_to_s := reachesIn_mem_of_closed hclosed_23 (by decide)
          (reachesIn_mono Finset.sdiff_subset h3_in)
        fin_cases s <;> simp [U] at hsU h3_to_s
        exact hs_notR (self_mem_reachSet (Finset.mem_univ _))
      rw [drop4_eq, hOR_empty, Finset.card_empty]
      have hphi := phi4_mono hRsub (Finset.Subset.refl U)
      have h14 : phi4 ({1, 2, 3, 4, 5} : Finset (Fin 6)) U = 14 := by
        rw [phi4_eq_three_mul_inter_add]; decide
      omega
    · -- `v = 5`: `R(5) ⊆ {1, 3, 4, 5}` (`phi4 ≤ 13`), `R⁺(5) \ R(5) = ∅`
      have hRsub : reachSet lem2CounterDigraph Finset.univ 5 ⊆ {1, 3, 4, 5} := by
        intro w hw
        rcases mem_reachSet_iff.mp hw with ho | hi
        · have hadj := (mem_outNbrs_iff.mp ho).2
          fin_cases w <;> simp [lem2CounterDigraph] at hadj ⊢
        · have hreach := reachesIn_mono Finset.sdiff_subset (mem_inReach_iff.mp hi).2
          fin_cases w
          · exfalso; exact (by decide : (5 : Fin 6) ∉ ({0, 2, 3} : Finset (Fin 6)))
              (reachesIn_mem_of_closed hclosed_023 (by decide) hreach)
          · decide
          · exfalso; exact (by decide : (5 : Fin 6) ∉ ({2, 3} : Finset (Fin 6)))
              (reachesIn_mem_of_closed hclosed_23 (by decide) hreach)
          · decide
          · decide
          · decide
      have hOR_empty : outReach lem2CounterDigraph Finset.univ U 5 \
          reachSet lem2CounterDigraph Finset.univ 5 = ∅ := by
        ext s
        simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
        intro hs_or hs_notR
        have hsU := (mem_outReach_iff.mp hs_or).1
        have h5_in := (mem_inReach_iff.mp (mem_outReach_iff.mp hs_or).2).2
        have h5_to_s := reachesIn_mem_of_closed hclosed_235 (by decide)
          (reachesIn_mono Finset.sdiff_subset h5_in)
        fin_cases s <;> simp [U] at hsU h5_to_s
        · exact hs_notR (outNbrs_subset_reachSet _ _ _
            (mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem2CounterDigraph]⟩))
        · exact hs_notR (self_mem_reachSet (Finset.mem_univ _))
      rw [drop4_eq, hOR_empty, Finset.card_empty]
      have hphi := phi4_mono hRsub (Finset.Subset.refl U)
      have h13 : phi4 ({1, 3, 4, 5} : Finset (Fin 6)) U = 13 := by
        rw [phi4_eq_three_mul_inter_add]; decide
      omega
  exact ⟨hnss, hsub1, by decide, by omega⟩

/-! ### 5. Lemma 4 (`lem:subroutine3`) counterexample for semi-decided `y ∈ 𝒮ₓ \ U` -/

/-- 5-vertex loopless digraph `0↔1, 0→2, 2→1, 0→3, 3↔4` with `U = {0, 1}`. -/
def lem4SemidecDigraph : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)

instance : Std.Irrefl lem4SemidecDigraph.Adj :=
  ⟨fun u h ↦ by fin_cases u <;> simp [lem4SemidecDigraph] at h⟩

instance : DecidableRel lem4SemidecDigraph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨
     (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)))

/-- Counterexample to literal Lemma 4 (`lem:subroutine3`, `main.tex:378-380`) for `Definition 2`
`kfvdOpt` when `y = 3 ∈ 𝒮₀ \ U`: `R⁺(3) = ∅`, so the RHS equals `kfvdOpt(updateSink 0) + |N⁺(0)|`
(`= 4`), whereas `S = {0, 3, 4}` is feasible with `kfvdOpt ≤ 3 < 4`. -/
theorem counterexample_lemma4_semidecided_survivor :
    let U : Finset (Fin 5) := {0, 1}
    NoSourceSink lem4SemidecDigraph Finset.univ ∧
      Sub1Done lem4SemidecDigraph Finset.univ U ∧
      (3 : Fin 5) ∈ survivingSet lem4SemidecDigraph Finset.univ U 0 ∧
      outReach lem4SemidecDigraph Finset.univ U 3 = ∅ ∧
      kfvdOpt lem4SemidecDigraph Finset.univ U ≤ 3 ∧
      4 ≤ kfvdOpt lem4SemidecDigraph
            (updateSink lem4SemidecDigraph Finset.univ U 0).1
            (updateSink lem4SemidecDigraph Finset.univ U 0).2 +
          (outNbrs lem4SemidecDigraph Finset.univ 0).card := by
  intro U
  have hnss : NoSourceSink lem4SemidecDigraph Finset.univ := by
    refine ⟨fun v _ ↦ ?_, fun v _ ↦ ?_⟩
    · fin_cases v
      · exact ⟨1, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SemidecDigraph]⟩⟩
      · exact ⟨0, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SemidecDigraph]⟩⟩
      · exact ⟨0, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SemidecDigraph]⟩⟩
      · exact ⟨0, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SemidecDigraph]⟩⟩
      · exact ⟨3, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SemidecDigraph]⟩⟩
    · fin_cases v
      · exact ⟨1, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SemidecDigraph]⟩⟩
      · exact ⟨0, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SemidecDigraph]⟩⟩
      · exact ⟨1, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SemidecDigraph]⟩⟩
      · exact ⟨4, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SemidecDigraph]⟩⟩
      · exact ⟨3, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SemidecDigraph]⟩⟩
  have hsub1 : Sub1Done lem4SemidecDigraph Finset.univ U := by
    intro v _
    have hadd := phi4_updateSink_add_drop4 (D := lem4SemidecDigraph) (W := Finset.univ) (U := U)
      (x := v) (Finset.subset_univ U)
    have hphi : phi4 (Finset.univ : Finset (Fin 5)) U = 11 := by
      rw [phi4_eq_three_mul_card_add (Finset.subset_univ U)]; decide
    omega
  have h3S : (3 : Fin 5) ∈ survivingSet lem4SemidecDigraph Finset.univ U 0 := by
    rw [mem_survivingSet_iff]
    refine ⟨mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SemidecDigraph]⟩, ?_⟩
    ext v
    simp only [Finset.mem_inter, mem_inNbrs_iff, Finset.mem_singleton]
    fin_cases v <;> simp [U, lem4SemidecDigraph]
  have h3_empty : outReach lem4SemidecDigraph Finset.univ U 3 = ∅ := by
    ext s
    simp only [Finset.notMem_empty, iff_false]
    intro hs
    have hclosed : ∀ a ∈ ({3, 4} : Finset (Fin 5)), ∀ b ∈ (Finset.univ : Finset (Fin 5)),
        lem4SemidecDigraph.Adj a b → b ∈ ({3, 4} : Finset (Fin 5)) := by
      intro a ha b _ hadj; fin_cases a <;> fin_cases b <;> simp [lem4SemidecDigraph] at ha hadj ⊢
    have hreach :=
      reachesIn_mono Finset.sdiff_subset (mem_inReach_iff.mp (mem_outReach_iff.mp hs).2).2
    have hsin := reachesIn_mem_of_closed hclosed (by decide) hreach
    have hsU := (mem_outReach_iff.mp hs).1
    fin_cases s <;> simp [U] at hsU hsin
  have hfeas3 : IsFeasible lem4SemidecDigraph Finset.univ U {0, 3, 4} := by
    have hsink1 : IsSinkIn lem4SemidecDigraph (Finset.univ \ {0, 3, 4}) 1 := by
      refine ⟨by decide, fun w hw hadj ↦ ?_⟩
      fin_cases w <;> simp [lem4SemidecDigraph] at hw hadj
    refine ⟨⟨Finset.subset_univ _, ?_⟩, fun s hs ↦ ?_⟩
    · rw [isKnotFreeIn_iff_forall_reaches_sink]
      intro u hu
      fin_cases u
      · simp at hu
      · exact ⟨1, hsink1, reachesIn_refl _ _ _⟩
      · exact ⟨1, hsink1, reachesIn_single hu hsink1.mem (by simp [lem4SemidecDigraph])⟩
      · simp at hu
      · simp at hu
    · have hmem := hs.mem
      fin_cases s
      · simp at hmem
      · decide
      · exact (hs.no_out 1 hsink1.mem (by simp [lem4SemidecDigraph])).elim
      · simp at hmem
      · simp at hmem
  have hle3 : kfvdOpt lem4SemidecDigraph Finset.univ U ≤ 3 :=
    (kfvdOpt_le_card hfeas3).trans (by decide)
  have hout0 : outNbrs lem4SemidecDigraph Finset.univ 0 = {1, 2, 3} := by
    ext v; rw [mem_outNbrs_iff]; fin_cases v <;> simp [lem4SemidecDigraph]
  have hR0 : reachSet lem4SemidecDigraph Finset.univ 0 = {0, 1, 2, 3} := by
    ext v
    rw [mem_reachSet_iff, hout0]
    fin_cases v
    · exact iff_of_true (Or.inr (self_mem_inReach (Finset.mem_univ _))) (by decide)
    · exact iff_of_true (Or.inl (by decide)) (by decide)
    · exact iff_of_true (Or.inl (by decide)) (by decide)
    · exact iff_of_true (Or.inl (by decide)) (by decide)
    · refine iff_of_false (fun h ↦ ?_) (by decide)
      rcases h with h | h
      · exact (by decide : (4 : Fin 5) ∉ ({1, 2, 3} : Finset (Fin 5))) h
      · obtain ⟨w, hw_sdiff, hadj, _⟩ :=
          exists_step_of_reachesIn_ne (mem_inReach_iff.mp h).2 (by decide)
        have hw3 : w = 3 := by fin_cases w <;> simp [lem4SemidecDigraph] at hadj ⊢
        subst hw3
        exact (Finset.mem_sdiff.mp hw_sdiff).2 (by rw [hout0]; decide)
  have hupd1 : (updateSink lem4SemidecDigraph Finset.univ U 0).1 = {4} := by
    rw [updateSink_fst, hR0]; decide
  have hupd2 : (updateSink lem4SemidecDigraph Finset.univ U 0).2 = ∅ := by
    rw [updateSink_snd, hR0]
    have hsub : U \ ({0, 1, 2, 3} : Finset (Fin 5)) = ∅ := by decide
    rw [hsub, Finset.empty_sdiff]
  have hrhs4 : 4 ≤ kfvdOpt lem4SemidecDigraph
      (updateSink lem4SemidecDigraph Finset.univ U 0).1
      (updateSink lem4SemidecDigraph Finset.univ U 0).2 +
      (outNbrs lem4SemidecDigraph Finset.univ 0).card := by
    rw [hupd1, hupd2, rr1_kfvdOpt_empty, hout0]
    decide
  exact ⟨hnss, hsub1, h3S, h3_empty, hle3, hrhs4⟩

/-! ### 6. Lemma 4 (`lem:subroutine3`) symmetric `Dₓ` counterexample (oriented digraph) -/

/-- 5-vertex oriented (2-cycle-free) digraph `0→{1,2}, 1→{3,4}, 2→3, 3→0, 4→0`, `U = {0, 3, 4}`. -/
def lem4SymDxDigraph : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 3 ∨ v = 4)) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 4 ∧ v = 0)

instance : Std.Irrefl lem4SymDxDigraph.Adj :=
  ⟨fun u h ↦ by fin_cases u <;> simp [lem4SymDxDigraph] at h⟩

instance : DecidableRel lem4SymDxDigraph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 3 ∨ v = 4)) ∨
     (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 4 ∧ v = 0)))

/-- Counterexample to the literal symmetric definition of `Dₓ` in Lemma 4 (`lem:subroutine3`,
`main.tex:376`) on a 2-cycle-free oriented digraph: `R⁺(1) = {3, 4}` with `N⁺(3) = N⁺(4) = {0}`,
so every `u ∈ R⁺(1)` is dominated by a distinct `v ∈ R⁺(1)`, leaving literal `Bₓ = ∅` and RHS ≥ 2,
whereas `{0}` is feasible (`kfvdOpt ≤ 1`). -/
theorem counterexample_lemma4_symmetric_Dx :
    let U : Finset (Fin 5) := {0, 3, 4}
    (∀ u v : Fin 5, lem4SymDxDigraph.Adj u v → ¬ lem4SymDxDigraph.Adj v u) ∧
      NoSourceSink lem4SymDxDigraph Finset.univ ∧
      Sub1Done lem4SymDxDigraph Finset.univ U ∧
      (1 : Fin 5) ∈ survivingSet lem4SymDxDigraph Finset.univ U 0 ∧
      outReach lem4SymDxDigraph Finset.univ U 1 = {3, 4} ∧
      (∀ u ∈ outReach lem4SymDxDigraph Finset.univ U 1,
        ∃ v ∈ outReach lem4SymDxDigraph Finset.univ U 1,
          v ≠ u ∧ outNbrs lem4SymDxDigraph Finset.univ v ⊆ outNbrs lem4SymDxDigraph Finset.univ u) ∧
      kfvdOpt lem4SymDxDigraph Finset.univ U ≤ 1 ∧
      2 ≤ kfvdOpt lem4SymDxDigraph
            (updateSink lem4SymDxDigraph Finset.univ U 0).1
            (updateSink lem4SymDxDigraph Finset.univ U 0).2 +
          (outNbrs lem4SymDxDigraph Finset.univ 0).card := by
  intro U
  have horient : ∀ u v : Fin 5, lem4SymDxDigraph.Adj u v → ¬ lem4SymDxDigraph.Adj v u := by
    intro u v h1 h2; fin_cases u <;> fin_cases v <;> simp [lem4SymDxDigraph] at h1 h2
  have hnss : NoSourceSink lem4SymDxDigraph Finset.univ := by
    refine ⟨fun v _ ↦ ?_, fun v _ ↦ ?_⟩
    · fin_cases v
      · exact ⟨3, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SymDxDigraph]⟩⟩
      · exact ⟨0, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SymDxDigraph]⟩⟩
      · exact ⟨0, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SymDxDigraph]⟩⟩
      · exact ⟨1, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SymDxDigraph]⟩⟩
      · exact ⟨1, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SymDxDigraph]⟩⟩
    · fin_cases v
      · exact ⟨1, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SymDxDigraph]⟩⟩
      · exact ⟨3, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SymDxDigraph]⟩⟩
      · exact ⟨3, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SymDxDigraph]⟩⟩
      · exact ⟨0, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SymDxDigraph]⟩⟩
      · exact ⟨0, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SymDxDigraph]⟩⟩
  have hsub1 : Sub1Done lem4SymDxDigraph Finset.univ U := by
    intro v _
    have hadd := phi4_updateSink_add_drop4 (D := lem4SymDxDigraph) (W := Finset.univ) (U := U)
      (x := v) (Finset.subset_univ U)
    have hphi : phi4 (Finset.univ : Finset (Fin 5)) U = 14 := by
      rw [phi4_eq_three_mul_card_add (Finset.subset_univ U)]; decide
    omega
  have h1S : (1 : Fin 5) ∈ survivingSet lem4SymDxDigraph Finset.univ U 0 := by
    rw [mem_survivingSet_iff]
    refine ⟨mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SymDxDigraph]⟩, ?_⟩
    ext v
    simp only [Finset.mem_inter, mem_inNbrs_iff, Finset.mem_singleton]
    fin_cases v <;> simp [U, lem4SymDxDigraph]
  have hOR1 : outReach lem4SymDxDigraph Finset.univ U 1 = {3, 4} := by
    ext s
    rw [mem_outReach_iff]
    fin_cases s
    · refine iff_of_false ?_ (by decide)
      rintro ⟨_, h1in0⟩
      exact Finset.disjoint_left.mp (inReach_disjoint_outNbrs Finset.univ 0) h1in0
        (mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [lem4SymDxDigraph]⟩)
    · exact iff_of_false (fun h ↦ (by decide : (1 : Fin 5) ∉ U) h.1) (by decide)
    · exact iff_of_false (fun h ↦ (by decide : (2 : Fin 5) ∉ U) h.1) (by decide)
    · refine iff_of_true ⟨by decide, mem_inReach_iff.mpr ⟨Finset.mem_univ _, reachesIn_single ?_ ?_
        (by simp [lem4SymDxDigraph])⟩⟩ (by decide)
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          rw [mem_outNbrs_iff]; simp [lem4SymDxDigraph]⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, not_mem_outNbrs_self _ _⟩
    · refine iff_of_true ⟨by decide, mem_inReach_iff.mpr ⟨Finset.mem_univ _, reachesIn_single ?_ ?_
        (by simp [lem4SymDxDigraph])⟩⟩ (by decide)
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          rw [mem_outNbrs_iff]; simp [lem4SymDxDigraph]⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, not_mem_outNbrs_self _ _⟩
  have hsym_dom : ∀ u ∈ outReach lem4SymDxDigraph Finset.univ U 1,
      ∃ v ∈ outReach lem4SymDxDigraph Finset.univ U 1,
        v ≠ u ∧ outNbrs lem4SymDxDigraph Finset.univ v ⊆
          outNbrs lem4SymDxDigraph Finset.univ u := by
    rw [hOR1]
    have h34 : outNbrs lem4SymDxDigraph Finset.univ 3 = outNbrs lem4SymDxDigraph Finset.univ 4 := by
      ext w; rw [mem_outNbrs_iff, mem_outNbrs_iff]; fin_cases w <;> simp [lem4SymDxDigraph]
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact ⟨4, by decide, by decide, h34.symm.subset⟩
    · exact ⟨3, by decide, by decide, h34.subset⟩
  have hfeas0 : IsFeasible lem4SymDxDigraph Finset.univ U {0} := by
    have hsink3 : IsSinkIn lem4SymDxDigraph (Finset.univ \ {0}) 3 := by
      refine ⟨by decide, fun w hw hadj ↦ ?_⟩
      fin_cases w <;> simp [lem4SymDxDigraph] at hw hadj
    have hsink4 : IsSinkIn lem4SymDxDigraph (Finset.univ \ {0}) 4 := by
      refine ⟨by decide, fun w hw hadj ↦ ?_⟩
      fin_cases w <;> simp [lem4SymDxDigraph] at hw hadj
    refine ⟨⟨Finset.subset_univ _, ?_⟩, fun s hs ↦ ?_⟩
    · rw [isKnotFreeIn_iff_forall_reaches_sink]
      intro u hu
      fin_cases u
      · simp at hu
      · exact ⟨3, hsink3, reachesIn_single hu hsink3.mem (by simp [lem4SymDxDigraph])⟩
      · exact ⟨3, hsink3, reachesIn_single hu hsink3.mem (by simp [lem4SymDxDigraph])⟩
      · exact ⟨3, hsink3, reachesIn_refl _ _ _⟩
      · exact ⟨4, hsink4, reachesIn_refl _ _ _⟩
    · have hmem := hs.mem
      fin_cases s
      · simp at hmem
      · exact (hs.no_out 3 hsink3.mem (by simp [lem4SymDxDigraph])).elim
      · exact (hs.no_out 3 hsink3.mem (by simp [lem4SymDxDigraph])).elim
      · decide
      · decide
  have hle1 : kfvdOpt lem4SymDxDigraph Finset.univ U ≤ 1 :=
    (kfvdOpt_le_card hfeas0).trans (by decide)
  have hout0 : outNbrs lem4SymDxDigraph Finset.univ 0 = {1, 2} := by
    ext v; rw [mem_outNbrs_iff]; fin_cases v <;> simp [lem4SymDxDigraph]
  have hrhs2 : 2 ≤ kfvdOpt lem4SymDxDigraph
      (updateSink lem4SymDxDigraph Finset.univ U 0).1
      (updateSink lem4SymDxDigraph Finset.univ U 0).2 +
      (outNbrs lem4SymDxDigraph Finset.univ 0).card := by
    rw [hout0]
    have h2 : ({1, 2} : Finset (Fin 5)).card = 2 := by decide
    omega
  exact ⟨horient, hnss, hsub1, h1S, hOR1, hsym_dom, hle1, hrhs2⟩

/-! ### 7. Subroutine 3 Subcase 2.2 arbitrary-`y` branching-vector counterexample -/

/-- 6-vertex loopless digraph `0→{1,2}, 1→{0,2,3}, 2→4, 3→5, 4→{2,5}, 5→{3,4}` with `U = {0,2,3}`.
-/
def sub3BadYDigraph : Digraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3)) ∨
    (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 5) ∨
    (u = 4 ∧ (v = 2 ∨ v = 5)) ∨ (u = 5 ∧ (v = 3 ∨ v = 4))

instance : Std.Irrefl sub3BadYDigraph.Adj :=
  ⟨fun u h ↦ by fin_cases u <;> simp [sub3BadYDigraph] at h⟩

instance : DecidableRel sub3BadYDigraph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (u = 1 ∧ (v = 0 ∨ v = 2 ∨ v = 3)) ∨
     (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 5) ∨
     (u = 4 ∧ (v = 2 ∨ v = 5)) ∨ (u = 5 ∧ (v = 3 ∨ v = 4))))

/-- Counterexample to Subroutine 3 Subcase 2.2 (`main.tex:476`) when an arbitrary `y ∈ 𝒮ₓ \ U` is
chosen: on the 6-vertex loopless digraph `sub3BadYDigraph` with `U = {0, 2, 3}`, all standing
preconditions of Subroutine 3 (`NoSourceSink`, `Sub1Done`, `∀ v ∈ U, (𝒮_v).Nonempty`, `x = 0`
maximizes `|N ∩ U| = 1`) hold, choosing `y = 1 ∈ 𝒮₀ \ U` produces `R⁺(1) = {2, 3}` with
incomparable out-neighborhoods and exact drop triple `[12, 10, 13]` (`(3.0, 2.5, 3.25)`), all three
children are already source- and sink-free (`NoSourceSink`), and
`1 < charSum [12, 10, 13] (kfvdBase ^ (1 / 4 : ℝ))`. -/
theorem counterexample_subroutine3_arbitrary_y_bv :
    let U : Finset (Fin 6) := {0, 2, 3}
    NoSourceSink sub3BadYDigraph Finset.univ ∧
      Sub1Done sub3BadYDigraph Finset.univ U ∧
      (∀ v ∈ U, (survivingSet sub3BadYDigraph Finset.univ U v).Nonempty) ∧
      (∀ v ∈ U, (nbrs sub3BadYDigraph Finset.univ v ∩ U).card ≤
        (nbrs sub3BadYDigraph Finset.univ 0 ∩ U).card) ∧
      (1 : Fin 6) ∈ survivingSet sub3BadYDigraph Finset.univ U 0 ∧
      outReach sub3BadYDigraph Finset.univ U 1 = {2, 3} ∧
      drop4 sub3BadYDigraph Finset.univ U 0 = 12 ∧
      drop4 sub3BadYDigraph Finset.univ U 2 = 10 ∧
      drop4 sub3BadYDigraph Finset.univ U 3 +
        3 * (({2} ∩ U) \ (reachSet sub3BadYDigraph Finset.univ 3 ∪
          outReach sub3BadYDigraph Finset.univ U 3)).card = 13 ∧
      NoSourceSink sub3BadYDigraph (updateSink sub3BadYDigraph Finset.univ U 0).1 ∧
      NoSourceSink sub3BadYDigraph (updateSink sub3BadYDigraph Finset.univ U 2).1 ∧
      NoSourceSink sub3BadYDigraph (updateInstance sub3BadYDigraph Finset.univ U (some 3) {2}).1 ∧
      1 < charSum [12, 10, 13] (kfvdBase ^ (1 / 4 : ℝ)) := by
  intro U
  have hnss : NoSourceSink sub3BadYDigraph Finset.univ := by
    refine ⟨fun v _ ↦ ?_, fun v _ ↦ ?_⟩
    · fin_cases v
      · exact ⟨1, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩⟩
      · exact ⟨0, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩⟩
      · exact ⟨0, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩⟩
      · exact ⟨1, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩⟩
      · exact ⟨2, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩⟩
      · exact ⟨3, mem_inNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩⟩
    · fin_cases v
      · exact ⟨1, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩⟩
      · exact ⟨0, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩⟩
      · exact ⟨4, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩⟩
      · exact ⟨5, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩⟩
      · exact ⟨2, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩⟩
      · exact ⟨3, mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩⟩
  have hclosed_2345 : ∀ a ∈ ({2, 3, 4, 5} : Finset (Fin 6)), ∀ b ∈ (Finset.univ : Finset (Fin 6)),
      sub3BadYDigraph.Adj a b → b ∈ ({2, 3, 4, 5} : Finset (Fin 6)) := by
    intro a ha b _ hadj; fin_cases a <;> fin_cases b <;> simp [sub3BadYDigraph] at ha hadj ⊢
  have hR0 : reachSet sub3BadYDigraph Finset.univ 0 = {0, 1, 2} := by
    ext v
    rw [mem_reachSet_iff]
    fin_cases v
    · exact iff_of_true (Or.inr (self_mem_inReach (Finset.mem_univ _))) (by decide)
    · exact iff_of_true
        (Or.inl (mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩)) (by decide)
    · exact iff_of_true
        (Or.inl (mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩)) (by decide)
    · refine iff_of_false (fun h ↦ ?_) (by decide)
      rcases h with ho | hi
      · rw [mem_outNbrs_iff] at ho; simp [sub3BadYDigraph] at ho
      · exact (by decide : (0 : Fin 6) ∉ ({2, 3, 4, 5} : Finset (Fin 6)))
          (reachesIn_mem_of_closed hclosed_2345 (by decide)
            (reachesIn_mono Finset.sdiff_subset (mem_inReach_iff.mp hi).2))
    · refine iff_of_false (fun h ↦ ?_) (by decide)
      rcases h with ho | hi
      · rw [mem_outNbrs_iff] at ho; simp [sub3BadYDigraph] at ho
      · exact (by decide : (0 : Fin 6) ∉ ({2, 3, 4, 5} : Finset (Fin 6)))
          (reachesIn_mem_of_closed hclosed_2345 (by decide)
            (reachesIn_mono Finset.sdiff_subset (mem_inReach_iff.mp hi).2))
    · refine iff_of_false (fun h ↦ ?_) (by decide)
      rcases h with ho | hi
      · rw [mem_outNbrs_iff] at ho; simp [sub3BadYDigraph] at ho
      · exact (by decide : (0 : Fin 6) ∉ ({2, 3, 4, 5} : Finset (Fin 6)))
          (reachesIn_mem_of_closed hclosed_2345 (by decide)
            (reachesIn_mono Finset.sdiff_subset (mem_inReach_iff.mp hi).2))
  have hR2 : reachSet sub3BadYDigraph Finset.univ 2 = {0, 1, 2, 4} := by
    have hclosed35 : ∀ a ∈ ({3, 5} : Finset (Fin 6)),
        ∀ b ∈ Finset.univ \ outNbrs sub3BadYDigraph Finset.univ 2,
        sub3BadYDigraph.Adj a b → b ∈ ({3, 5} : Finset (Fin 6)) := by
      intro a ha b hb hadj
      have hb4 : b ≠ 4 := fun h ↦ (Finset.mem_sdiff.mp hb).2
        (h ▸ mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩)
      fin_cases a <;> fin_cases b <;> simp [sub3BadYDigraph] at ha hb4 hadj ⊢
    ext v
    rw [mem_reachSet_iff]
    fin_cases v
    · refine iff_of_true (Or.inr (mem_inReach_iff.mpr ⟨Finset.mem_univ _, reachesIn_single ?_ ?_
        (by simp [sub3BadYDigraph])⟩)) (by decide)
      · exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, by rw [mem_outNbrs_iff]; simp [sub3BadYDigraph]⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, not_mem_outNbrs_self _ _⟩
    · refine iff_of_true (Or.inr (mem_inReach_iff.mpr ⟨Finset.mem_univ _, reachesIn_single ?_ ?_
        (by simp [sub3BadYDigraph])⟩)) (by decide)
      · exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, by rw [mem_outNbrs_iff]; simp [sub3BadYDigraph]⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, not_mem_outNbrs_self _ _⟩
    · exact iff_of_true (Or.inr (self_mem_inReach (Finset.mem_univ _))) (by decide)
    · refine iff_of_false (fun h ↦ ?_) (by decide)
      rcases h with ho | hi
      · rw [mem_outNbrs_iff] at ho; simp [sub3BadYDigraph] at ho
      · exact (by decide : (2 : Fin 6) ∉ ({3, 5} : Finset (Fin 6)))
          (reachesIn_mem_of_closed hclosed35 (by decide) (mem_inReach_iff.mp hi).2)
    · exact iff_of_true
        (Or.inl (mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩)) (by decide)
    · refine iff_of_false (fun h ↦ ?_) (by decide)
      rcases h with ho | hi
      · rw [mem_outNbrs_iff] at ho; simp [sub3BadYDigraph] at ho
      · exact (by decide : (2 : Fin 6) ∉ ({3, 5} : Finset (Fin 6)))
          (reachesIn_mem_of_closed hclosed35 (by decide) (mem_inReach_iff.mp hi).2)
  have hR3 : reachSet sub3BadYDigraph Finset.univ 3 = {0, 1, 3, 5} := by
    have hclosed24 : ∀ a ∈ ({2, 4} : Finset (Fin 6)),
        ∀ b ∈ Finset.univ \ outNbrs sub3BadYDigraph Finset.univ 3,
        sub3BadYDigraph.Adj a b → b ∈ ({2, 4} : Finset (Fin 6)) := by
      intro a ha b hb hadj
      have hb5 : b ≠ 5 := fun h ↦ (Finset.mem_sdiff.mp hb).2
        (h ▸ mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩)
      fin_cases a <;> fin_cases b <;> simp [sub3BadYDigraph] at ha hb5 hadj ⊢
    ext v
    rw [mem_reachSet_iff]
    fin_cases v
    · refine iff_of_true (Or.inr (mem_inReach_iff.mpr ⟨Finset.mem_univ _,
        reachesIn_trans (v := (1 : Fin 6))
          (reachesIn_single ?_ ?_ (by simp [sub3BadYDigraph]))
          (reachesIn_single ?_ ?_ (by simp [sub3BadYDigraph]))⟩)) (by decide)
      · exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, by rw [mem_outNbrs_iff]; simp [sub3BadYDigraph]⟩
      · exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, by rw [mem_outNbrs_iff]; simp [sub3BadYDigraph]⟩
      · exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, by rw [mem_outNbrs_iff]; simp [sub3BadYDigraph]⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, not_mem_outNbrs_self _ _⟩
    · refine iff_of_true (Or.inr (mem_inReach_iff.mpr ⟨Finset.mem_univ _, reachesIn_single ?_ ?_
        (by simp [sub3BadYDigraph])⟩)) (by decide)
      · exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, by rw [mem_outNbrs_iff]; simp [sub3BadYDigraph]⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, not_mem_outNbrs_self _ _⟩
    · refine iff_of_false (fun h ↦ ?_) (by decide)
      rcases h with ho | hi
      · rw [mem_outNbrs_iff] at ho; simp [sub3BadYDigraph] at ho
      · exact (by decide : (3 : Fin 6) ∉ ({2, 4} : Finset (Fin 6)))
          (reachesIn_mem_of_closed hclosed24 (by decide) (mem_inReach_iff.mp hi).2)
    · exact iff_of_true (Or.inr (self_mem_inReach (Finset.mem_univ _))) (by decide)
    · refine iff_of_false (fun h ↦ ?_) (by decide)
      rcases h with ho | hi
      · rw [mem_outNbrs_iff] at ho; simp [sub3BadYDigraph] at ho
      · exact (by decide : (3 : Fin 6) ∉ ({2, 4} : Finset (Fin 6)))
          (reachesIn_mem_of_closed hclosed24 (by decide) (mem_inReach_iff.mp hi).2)
    · exact iff_of_true
        (Or.inl (mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩)) (by decide)
  have hOR0_sdiff : outReach sub3BadYDigraph Finset.univ U 0 \
      reachSet sub3BadYDigraph Finset.univ 0 = {3} := by
    rw [hR0]
    ext s
    rw [Finset.mem_sdiff, mem_outReach_iff]
    fin_cases s
    · exact iff_of_false (fun h ↦ h.2 (by decide)) (by decide)
    · exact iff_of_false (fun h ↦ h.2 (by decide)) (by decide)
    · exact iff_of_false (fun h ↦ h.2 (by decide)) (by decide)
    · refine iff_of_true ⟨⟨by decide, ?_⟩, by decide⟩ (by decide)
      have h0R3 : (0 : Fin 6) ∈ reachSet sub3BadYDigraph Finset.univ 3 := by rw [hR3]; decide
      exact (mem_reachSet_iff.mp h0R3).resolve_left
        (by rw [mem_outNbrs_iff]; simp [sub3BadYDigraph])
    · exact iff_of_false (fun h ↦ (by decide : (4 : Fin 6) ∉ U) h.1.1) (by decide)
    · exact iff_of_false (fun h ↦ (by decide : (5 : Fin 6) ∉ U) h.1.1) (by decide)
  have hOR2_sdiff : outReach sub3BadYDigraph Finset.univ U 2 \
      reachSet sub3BadYDigraph Finset.univ 2 = ∅ := by
    rw [hR2]
    ext s
    simp only [Finset.mem_sdiff, mem_outReach_iff, Finset.notMem_empty, iff_false, not_and]
    intro ⟨hsU, h2in⟩ hnot
    fin_cases s <;> simp [U] at hsU hnot
    have h2R3 : (2 : Fin 6) ∈ reachSet sub3BadYDigraph Finset.univ 3 :=
      inReach_subset_reachSet _ _ _ h2in
    rw [hR3] at h2R3; simp at h2R3
  have hOR3_sdiff : outReach sub3BadYDigraph Finset.univ U 3 \
      reachSet sub3BadYDigraph Finset.univ 3 = ∅ := by
    rw [hR3]
    ext s
    simp only [Finset.mem_sdiff, mem_outReach_iff, Finset.notMem_empty, iff_false, not_and]
    intro ⟨hsU, h3in⟩ hnot
    fin_cases s <;> simp [U] at hsU hnot
    have h3R2 : (3 : Fin 6) ∈ reachSet sub3BadYDigraph Finset.univ 2 :=
      inReach_subset_reachSet _ _ _ h3in
    rw [hR2] at h3R2; simp at h3R2
  have hd0 : drop4 sub3BadYDigraph Finset.univ U 0 = 12 := by
    rw [drop4_eq, hOR0_sdiff, hR0, phi4_eq_three_mul_inter_add]; decide
  have hd2 : drop4 sub3BadYDigraph Finset.univ U 2 = 10 := by
    rw [drop4_eq, hOR2_sdiff, hR2, phi4_eq_three_mul_inter_add]; decide
  have hd3 : drop4 sub3BadYDigraph Finset.univ U 3 = 10 := by
    rw [drop4_eq, hOR3_sdiff, hR3, phi4_eq_three_mul_inter_add]; decide
  have hsub1 : Sub1Done sub3BadYDigraph Finset.univ U := by
    intro v hv
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> omega
  have h1S0 : (1 : Fin 6) ∈ survivingSet sub3BadYDigraph Finset.univ U 0 := by
    rw [mem_survivingSet_iff]
    refine ⟨mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩, ?_⟩
    ext v; simp only [Finset.mem_inter, mem_inNbrs_iff, Finset.mem_singleton]
    fin_cases v <;> simp [U, sub3BadYDigraph]
  have hS_ne : ∀ v ∈ U, (survivingSet sub3BadYDigraph Finset.univ U v).Nonempty := by
    intro v hv
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨1, h1S0⟩
    · refine ⟨4, mem_survivingSet_iff.mpr
        ⟨mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩, ?_⟩⟩
      ext w; simp only [Finset.mem_inter, mem_inNbrs_iff, Finset.mem_singleton]
      fin_cases w <;> simp [U, sub3BadYDigraph]
    · refine ⟨5, mem_survivingSet_iff.mpr
        ⟨mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩, ?_⟩⟩
      ext w; simp only [Finset.mem_inter, mem_inNbrs_iff, Finset.mem_singleton]
      fin_cases w <;> simp [U, sub3BadYDigraph]
  have hmax : ∀ v ∈ U, (nbrs sub3BadYDigraph Finset.univ v ∩ U).card ≤
      (nbrs sub3BadYDigraph Finset.univ 0 ∩ U).card := by
    have hn0 : nbrs sub3BadYDigraph Finset.univ 0 ∩ U = {2} := by
      ext w; simp only [Finset.mem_inter, mem_nbrs_iff, Finset.mem_singleton]
      fin_cases w <;> simp [U, sub3BadYDigraph]
    have hn2 : nbrs sub3BadYDigraph Finset.univ 2 ∩ U = {0} := by
      ext w; simp only [Finset.mem_inter, mem_nbrs_iff, Finset.mem_singleton]
      fin_cases w <;> simp [U, sub3BadYDigraph]
    have hn3 : nbrs sub3BadYDigraph Finset.univ 3 ∩ U = ∅ := by
      ext w; simp only [Finset.mem_inter, mem_nbrs_iff, Finset.notMem_empty]
      fin_cases w <;> simp [U, sub3BadYDigraph]
    intro v hv
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact le_rfl
    · rw [hn0, hn2]; decide
    · rw [hn0, hn3]; decide
  have hOR1 : outReach sub3BadYDigraph Finset.univ U 1 = {2, 3} := by
    ext s
    rw [mem_outReach_iff]
    fin_cases s
    · refine iff_of_false ?_ (by decide)
      rintro ⟨_, h1in0⟩
      exact Finset.disjoint_left.mp (inReach_disjoint_outNbrs Finset.univ 0) h1in0
        (mem_outNbrs_iff.mpr ⟨Finset.mem_univ _, by simp [sub3BadYDigraph]⟩)
    · exact iff_of_false (fun h ↦ (by decide : (1 : Fin 6) ∉ U) h.1) (by decide)
    · refine iff_of_true ⟨by decide, ?_⟩ (by decide)
      have h1R2 : (1 : Fin 6) ∈ reachSet sub3BadYDigraph Finset.univ 2 := by rw [hR2]; decide
      exact (mem_reachSet_iff.mp h1R2).resolve_left
        (by rw [mem_outNbrs_iff]; simp [sub3BadYDigraph])
    · refine iff_of_true ⟨by decide, ?_⟩ (by decide)
      have h1R3 : (1 : Fin 6) ∈ reachSet sub3BadYDigraph Finset.univ 3 := by rw [hR3]; decide
      exact (mem_reachSet_iff.mp h1R3).resolve_left
        (by rw [mem_outNbrs_iff]; simp [sub3BadYDigraph])
    · exact iff_of_false (fun h ↦ (by decide : (4 : Fin 6) ∉ U) h.1) (by decide)
    · exact iff_of_false (fun h ↦ (by decide : (5 : Fin 6) ∉ U) h.1) (by decide)
  have hd3_ns : drop4 sub3BadYDigraph Finset.univ U 3 +
      3 * (({2} ∩ U) \ (reachSet sub3BadYDigraph Finset.univ 3 ∪
        outReach sub3BadYDigraph Finset.univ U 3)).card = 13 := by
    have h2_notOR3 : (2 : Fin 6) ∉ outReach sub3BadYDigraph Finset.univ U 3 := by
      intro hmem
      have h3R2 : (3 : Fin 6) ∈ reachSet sub3BadYDigraph Finset.univ 2 :=
        inReach_subset_reachSet _ _ _ (mem_outReach_iff.mp hmem).2
      rw [hR2] at h3R2; simp at h3R2
    have hset : ({2} ∩ U) \ (reachSet sub3BadYDigraph Finset.univ 3 ∪
        outReach sub3BadYDigraph Finset.univ U 3) = {2} := by
      rw [hR3]
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨rfl, _⟩, _⟩; rfl
      · rintro rfl
        refine ⟨⟨rfl, by decide⟩, ?_⟩
        rintro (h | h)
        · simp at h
        · exact h2_notOR3 h
    rw [hd3, hset, Finset.card_singleton]
  have hnss0 : NoSourceSink sub3BadYDigraph (updateSink sub3BadYDigraph Finset.univ U 0).1 := by
    have hW0 : (updateSink sub3BadYDigraph Finset.univ U 0).1 = {3, 4, 5} := by
      rw [updateSink_fst, hR0]; decide
    rw [hW0]
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨5, mem_inNbrs_iff.mpr ⟨by decide, by simp [sub3BadYDigraph]⟩⟩
      · exact ⟨5, mem_inNbrs_iff.mpr ⟨by decide, by simp [sub3BadYDigraph]⟩⟩
      · exact ⟨3, mem_inNbrs_iff.mpr ⟨by decide, by simp [sub3BadYDigraph]⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨5, mem_outNbrs_iff.mpr ⟨by decide, by simp [sub3BadYDigraph]⟩⟩
      · exact ⟨5, mem_outNbrs_iff.mpr ⟨by decide, by simp [sub3BadYDigraph]⟩⟩
      · exact ⟨3, mem_outNbrs_iff.mpr ⟨by decide, by simp [sub3BadYDigraph]⟩⟩
  have hnss2 : NoSourceSink sub3BadYDigraph (updateSink sub3BadYDigraph Finset.univ U 2).1 := by
    have hW2 : (updateSink sub3BadYDigraph Finset.univ U 2).1 = {3, 5} := by
      rw [updateSink_fst, hR2]; decide
    rw [hW2]
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨5, mem_inNbrs_iff.mpr ⟨by decide, by simp [sub3BadYDigraph]⟩⟩
      · exact ⟨3, mem_inNbrs_iff.mpr ⟨by decide, by simp [sub3BadYDigraph]⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨5, mem_outNbrs_iff.mpr ⟨by decide, by simp [sub3BadYDigraph]⟩⟩
      · exact ⟨3, mem_outNbrs_iff.mpr ⟨by decide, by simp [sub3BadYDigraph]⟩⟩
  have hnss3 : NoSourceSink sub3BadYDigraph
      (updateInstance sub3BadYDigraph Finset.univ U (some 3) {2}).1 := by
    have hW3 : (updateInstance sub3BadYDigraph Finset.univ U (some 3) {2}).1 = {2, 4} := by
      rw [updateInstance_some_fst, updateSink_fst, hR3]; decide
    rw [hW3]
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨4, mem_inNbrs_iff.mpr ⟨by decide, by simp [sub3BadYDigraph]⟩⟩
      · exact ⟨2, mem_inNbrs_iff.mpr ⟨by decide, by simp [sub3BadYDigraph]⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨4, mem_outNbrs_iff.mpr ⟨by decide, by simp [sub3BadYDigraph]⟩⟩
      · exact ⟨2, mem_outNbrs_iff.mpr ⟨by decide, by simp [sub3BadYDigraph]⟩⟩
  exact ⟨hnss, hsub1, hS_ne, hmax, h1S0, hOR1, hd0, hd2, hd3_ns, hnss0, hnss2, hnss3,
    one_lt_charSum_12_10_13_at_kfvdBase⟩

/-! ### 8. Non-degenerate joint-hypothesis witness for the headline theorems -/

/-- Non-degenerate intended-domain witness on `disjointTriangles 2` (`6` vertices, `2` disjoint
directed triangles): verifies `¬ IsKnotFree`, `kfvdNum = 2`, exact `9` minimal KFVDs, exact
optimality of `kfvdAlgo`, and simultaneous satisfaction of the `1.4422^6` lower bound and
`1.4549^6` upper bound. -/
theorem nonvacuity_witness_main_theorems :
    let D := disjointTriangles 2
    ¬ IsKnotFree D ∧
      kfvdNum D = 2 ∧
      (kfvdAlgo D).val = 2 ∧
      IsKFVD D (kfvdAlgo D).sol ∧
      (minimalKFVDs D).card = 9 ∧
      kfvdLowerBase ^ 6 ≤ ((kfvdAlgo D).leaves.length : ℝ) ∧
      ((kfvdAlgo D).leaves.length : ℝ) ≤ kfvdBase ^ 6 := by
  have hnot_kf : ¬ IsKnotFree (disjointTriangles 2) := by
    intro hkf
    have hkf_empty : IsKFVD (disjointTriangles 2) ∅ := isKFVD_empty_iff_isKnotFree.mpr hkf
    have hle : kfvdNum (disjointTriangles 2) ≤ (∅ : Finset (Fin 6)).card :=
      kfvdNum_le_card hkf_empty
    have h2 := kfvdNum_disjointTriangles 2
    simp only [Finset.card_empty] at hle
    omega
  have hnum := kfvdNum_disjointTriangles 2
  have h3 := theorem3_algorithm_upper_bound (disjointTriangles 2)
  have h4 := theorem4_algorithm_lower_bound 2
  have h6 := theorem6_minimal_kfvd_lower_bound 2
  refine ⟨hnot_kf, hnum, h3.2.2.1.trans hnum, h3.1, ?_, ?_, ?_⟩
  · simpa using h6.1
  · simpa [Fintype.card_fin] using h4.2.1
  · simpa [Fintype.card_fin] using h3.2.2.2.1

end Papers.arxiv_2303_10866
