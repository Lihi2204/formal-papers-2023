module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joni Driessen, Joost de Kruijf, Joachim
   Arts, Geert-Jan van Houtum, "Optimal Design of Lines Replaceable Units", arXiv:2308.03388 (v1),
   https://arxiv.org/abs/2308.03388. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03388.CycleSplitting

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Network.MinimumCut.GomoryHu

/-!
# Total Balancedness of Cycle-Free Supports and Extreme-Point Integrality of `LPM`

This module formalizes Theorems 3 and 4 (`\label{thm:totally_balanced}`, `main4.tex:903–1030`)
of Driessen, de Kruijff, Arts, and van Houtum,
*Optimal Design of Line Replaceable Units* (`arXiv:2308.03388v1`):

1. **Theorem 3 (`\label{thm:totally_balanced}`, `main4.tex:903–936`)**:
   - `exists_lruCycle_of_not_isTotallyBalanced` extracts a minimal bipartite hole as an
     `IsLRUCycle` together with separating vertices `f i ∈ Q j ↔ j = i ∨ j = cycNext i`.
   - `isTotallyBalanced_lruIncidenceMatrix_submatrix_of_no_lruCycle` establishes total
     balancedness when `S` contains no LRU cycle.
2. **Theorem 4 (`\label{thm:integrality}`, `main4.tex:1017–1030`)**:
   - `isMasterFeasible_of_no_lruCycle_extreme` establishes `{0, 1}` integrality of extreme points
     whose connected active support contains no `IsLRUCycle`, via
     `Matrix.IsTotallyBalanced.extremePoints_setPartitionPolyhedron_subset_zeroOne`.
   - `isMasterFeasible_of_isLPMOptimal_extreme` proves Theorem 4 **unconditionally** for all finite
     instances (`IsAdjacentEdgePrecedence G D`, `0 ≤ w e`, `0 < ell v`, `IsFailureRateFn lam`):
     combining symmetric submodularity of `disassemblyCost` with a Gomory–Hu cut tree `T`
     (`TauCeti.TerminalCut.exists_isCutTree`), every nonempty supported LRU in an `LPM`-optimal
     solution induces a connected subtree of `T`, and leaf elimination on acyclic subtree
     incidence matrices rules out fractional extreme points.
   - `isMasterOptimal_of_isLPMOptimal_of_isMasterFeasible`,
     `isMasterOptimal_of_isLPMOptimal_extreme`, and
     `isOptimalLRUDesign_masterVecToFinpartition_of_isLPMOptimal` bridge extreme `LPM` optima to
     `M` and `LRU Design`.

## Main declarations

- `Papers.arxiv_2308_03388.exists_lruCycle_of_not_isTotallyBalanced`,
  `Papers.arxiv_2308_03388.isTotallyBalanced_lruIncidenceMatrix_submatrix_of_no_lruCycle`
- `Papers.arxiv_2308_03388.isMasterFeasible_of_no_lruCycle_extreme`,
  `Papers.arxiv_2308_03388.isMasterFeasible_of_isLPMOptimal_extreme`,
  `Papers.arxiv_2308_03388.isMasterOptimal_of_isLPMOptimal_of_isMasterFeasible`,
  `Papers.arxiv_2308_03388.isMasterOptimal_of_isLPMOptimal_extreme`,
  `Papers.arxiv_2308_03388.isOptimalLRUDesign_masterVecToFinpartition_of_isLPMOptimal`

## Source correspondence

- `main4.tex` (`arXiv:2308.03388v1`):
  - Section 3.1 (`\label{sec:relationship_M_LPM}`, lines 896–1030):
    `\label{def:totally_balanced}`, and lines 1027–1030.

## Formalization Notes

- Although Theorem 4's 4-line proof at `main4.tex:1022` (`arXiv:2308.03388v1`) appeals to Theorem 2
  (`main4.tex:691`) to assert that every optimal `LPM` solution `x*` is cycle-free and has totally
  balanced active support matrix `Z*` (a proof step refuted on `K_{1,3}` for non-extreme optima by
  `k13_optimal_has_lruCycle` in `ErrataCounterexamples.lean`), the **statement** of Theorem 4 holds
  unconditionally and is proved in full generality by `isMasterFeasible_of_isLPMOptimal_extreme`.
-/

@[expose] public section

namespace Papers.arxiv_2308_03388

open Finset Relation
open scoped Matrix

/-! ### Theorem 3: Totally Balanced Cycle-Free Supports -/

section TotallyBalancedSubmatrix

variable {V : Type*} [DecidableEq V]

private lemma exists_unique_other_of_zeroOne_sum_two {n : ℕ} {v : Fin n → ℤ}
    (hv : ∀ t, v t = 0 ∨ v t = 1) (hsum : ∑ t : Fin n, v t = 2) {a : Fin n} (ha : v a = 1) :
    ∃! b : Fin n, b ≠ a ∧ v b = 1 := by
  have hsub : ∑ t ∈ Finset.univ.erase a, v t = 1 := by
    have hs := Finset.add_sum_erase Finset.univ v (Finset.mem_univ a)
    omega
  have hnonneg : ∀ t, 0 ≤ v t := fun t ↦ by rcases hv t with h | h <;> omega
  have hex : ∃ b ∈ Finset.univ.erase a, v b = 1 := by
    by_contra hno
    push Not at hno
    have hz : ∑ t ∈ Finset.univ.erase a, v t = 0 := Finset.sum_eq_zero fun t ht ↦
      (hv t).resolve_right (hno t ht)
    omega
  obtain ⟨b, hb_mem, hb1⟩ := hex
  refine ⟨b, ⟨(Finset.mem_erase.mp hb_mem).1, hb1⟩, fun c ⟨hca, hc1⟩ ↦ ?_⟩
  by_contra hcb
  have hsum2 : ∑ t ∈ ({b, c} : Finset (Fin n)), v t = 2 := by
    rw [Finset.sum_pair (Ne.symm hcb), hb1, hc1]; norm_num
  have hle : ∑ t ∈ ({b, c} : Finset (Fin n)), v t ≤ ∑ t ∈ Finset.univ.erase a, v t :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ by
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact hb_mem
      · rw [Finset.mem_singleton.mp ht']; exact Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩)
      fun t _ _ ↦ hnonneg t
  omega

/-- Extracts a minimal bipartite cycle (`3 ≤ m`) inside any `k × k` (`3 ≤ k`) binary submatrix
of `lruIncidenceMatrix V` on a family `S` of connected sets with pairwise distinct columns and all
row and column sums equal to `2`, yielding an `IsLRUCycle` together with witness vertices
separating every consecutive pair. -/
theorem exists_lruCycle_of_not_isTotallyBalanced {G : SimpleGraph V} {S : Finset (Finset V)}
    (hconn : ∀ Q ∈ S, (G.induce (Q : Set V)).Connected)
    (hnot :
      ¬ ((lruIncidenceMatrix V).submatrix id (Subtype.val : S → Finset V)).IsTotallyBalanced) :
    ∃ (m : ℕ) (f : Fin m → V) (Q : Fin m → S),
      3 ≤ m ∧ Function.Injective f ∧ Function.Injective Q ∧
      IsLRUCycle G (fun i ↦ (Q i).1) ∧
      ∀ i j : Fin m, f i ∈ (Q j).1 ↔ j = i ∨ j = cycNext i := by
  classical
  have h01 : ((lruIncidenceMatrix V).submatrix id (Subtype.val : S → Finset V)).IsZeroOne :=
    isZeroOne_lruIncidenceMatrix.submatrix id Subtype.val
  rw [Matrix.isTotallyBalanced_iff] at hnot
  push Not at hnot
  obtain ⟨k, hk3, r0, c0, hr0_inj, hc0_inj, hdist, hrow, hcol, -⟩ := hnot h01
  let M : Matrix (Fin k) (Fin k) ℤ :=
    (lruIncidenceMatrix V).submatrix r0 (fun j ↦ (c0 j).1)
  have hrow_M : ∀ i : Fin k, ∑ j : Fin k, M i j = 2 := hrow
  have hcol_M : ∀ j : Fin k, ∑ i : Fin k, M i j = 2 := hcol
  have hM01 : M.IsZeroOne := fun i j ↦ isZeroOne_lruIncidenceMatrix (r0 i) (c0 j).1
  have hM1_iff (i j : Fin k) : M i j = 1 ↔ r0 i ∈ (c0 j).1 := by
    simp only [M, Matrix.submatrix_apply, lruIncidenceMatrix_apply]
    split_ifs with h <;> simp [h]
  let Flag := {p : Fin k × Fin k // M p.1 p.2 = 1}
  have otherCol_ex : ∀ (i j : Fin k), M i j = 1 → ∃! j' : Fin k, j' ≠ j ∧ M i j' = 1 :=
    fun i j hij ↦ exists_unique_other_of_zeroOne_sum_two (fun t ↦ hM01 i t) (hrow_M i) hij
  have otherRow_ex : ∀ (i j : Fin k), M i j = 1 → ∃! i' : Fin k, i' ≠ i ∧ M i' j = 1 :=
    fun i j hij ↦ exists_unique_other_of_zeroOne_sum_two (fun t ↦ hM01 t j) (hcol_M j) hij
  let otherCol (i j : Fin k) (hij : M i j = 1) : Fin k :=
    Classical.choose (otherCol_ex i j hij).exists
  have otherCol_spec (i j : Fin k) (hij : M i j = 1) :
      otherCol i j hij ≠ j ∧ M i (otherCol i j hij) = 1 :=
    Classical.choose_spec (otherCol_ex i j hij).exists
  have otherCol_uniq (i j : Fin k) (hij : M i j = 1) (j' : Fin k) (hne : j' ≠ j)
      (hj' : M i j' = 1) : j' = otherCol i j hij :=
    (otherCol_ex i j hij).unique ⟨hne, hj'⟩ (otherCol_spec i j hij)
  let otherRow (i j : Fin k) (hij : M i j = 1) : Fin k :=
    Classical.choose (otherRow_ex i j hij).exists
  have otherRow_spec (i j : Fin k) (hij : M i j = 1) :
      otherRow i j hij ≠ i ∧ M (otherRow i j hij) j = 1 :=
    Classical.choose_spec (otherRow_ex i j hij).exists
  have otherRow_uniq (i j : Fin k) (hij : M i j = 1) (i' : Fin k) (hne : i' ≠ i)
      (hi' : M i' j = 1) : i' = otherRow i j hij :=
    (otherRow_ex i j hij).unique ⟨hne, hi'⟩ (otherRow_spec i j hij)
  let nextFlag (p : Flag) : Flag :=
    let j' := otherCol p.1.1 p.1.2 p.2
    let hj' := (otherCol_spec p.1.1 p.1.2 p.2).2
    ⟨(otherRow p.1.1 j' hj', j'), (otherRow_spec p.1.1 j' hj').2⟩
  have hnextFlag_inj : Function.Injective nextFlag := fun p q hpq ↦ by
    let jp := otherCol p.1.1 p.1.2 p.2
    let jq := otherCol q.1.1 q.1.2 q.2
    have hjp_spec := otherCol_spec p.1.1 p.1.2 p.2
    have hjq_spec := otherCol_spec q.1.1 q.1.2 q.2
    have hc_eq : jp = jq := congrArg (fun z : Flag ↦ z.1.2) hpq
    have hr_eq : (nextFlag p).1.1 = (nextFlag q).1.1 :=
      congrArg (fun z : Flag ↦ z.1.1) hpq
    have hrp_spec := otherRow_spec p.1.1 jp hjp_spec.2
    have hrq_spec := otherRow_spec q.1.1 jq hjq_spec.2
    have hq_mem : M q.1.1 jp = 1 := hc_eq ▸ hjq_spec.2
    have h1p : p.1.1 ≠ (nextFlag p).1.1 := hrp_spec.1.symm
    have h2q : q.1.1 ≠ (nextFlag p).1.1 := hr_eq ▸ hrq_spec.1.symm
    have hp1 : p.1.1 = q.1.1 :=
      (otherRow_uniq (nextFlag p).1.1 jp hrp_spec.2 p.1.1 h1p hjp_spec.2).trans
        (otherRow_uniq (nextFlag p).1.1 jp hrp_spec.2 q.1.1 h2q hq_mem).symm
    have h2c : q.1.2 ≠ jp := hc_eq ▸ hjq_spec.1.symm
    have hq_mem0 : M p.1.1 q.1.2 = 1 := hp1 ▸ q.2
    have hp2 : p.1.2 = q.1.2 :=
      (otherCol_uniq p.1.1 jp hjp_spec.2 p.1.2 hjp_spec.1.symm p.2).trans
        (otherCol_uniq p.1.1 jp hjp_spec.2 q.1.2 h2c hq_mem0).symm
    exact Subtype.ext (Prod.ext hp1 hp2)
  let rInit : Fin k := ⟨0, by omega⟩
  have hrow0 : ∃ j : Fin k, M rInit j = 1 := by
    by_contra hno; push Not at hno
    have hz : ∑ j : Fin k, M rInit j = 0 := Finset.sum_eq_zero fun j _ ↦
      (hM01 rInit j).resolve_right (hno j)
    linarith [hrow_M rInit]
  let p0 : Flag := ⟨(rInit, Classical.choose hrow0), Classical.choose_spec hrow0⟩
  let orb : ℕ → Flag := fun t ↦ nextFlag^[t] p0
  let rr : ℕ → Fin k := fun t ↦ (orb t).1.1
  let cc : ℕ → Fin k := fun t ↦ (orb t).1.2
  have hM_rr_cc (t : ℕ) : M (rr t) (cc t) = 1 := (orb t).2
  have horb_succ (t : ℕ) : orb (t + 1) = nextFlag (orb t) :=
    Function.iterate_succ_apply' nextFlag t p0
  have hcc_step_ne (t : ℕ) : cc (t + 1) ≠ cc t := by
    have h1 : cc (t + 1) = otherCol (rr t) (cc t) (hM_rr_cc t) := by
      simpa [cc, rr] using congrArg (fun z : Flag ↦ z.1.2) (horb_succ t)
    rw [h1]
    exact (otherCol_spec (rr t) (cc t) (hM_rr_cc t)).1
  have hM_rr_cc1 (t : ℕ) : M (rr t) (cc (t + 1)) = 1 := by
    have h1 : cc (t + 1) = otherCol (rr t) (cc t) (hM_rr_cc t) := by
      simpa [cc, rr] using congrArg (fun z : Flag ↦ z.1.2) (horb_succ t)
    rw [h1]
    exact (otherCol_spec (rr t) (cc t) (hM_rr_cc t)).2
  have hrr_step_ne (t : ℕ) : rr (t + 1) ≠ rr t := by
    have horb := congrArg (fun z : Flag ↦ z.1.1) (horb_succ t)
    dsimp only [rr, cc, nextFlag] at horb ⊢
    rw [horb]
    exact (otherRow_spec (orb t).1.1 (otherCol (orb t).1.1 (orb t).1.2 (orb t).2)
      (otherCol_spec (orb t).1.1 (orb t).1.2 (orb t).2).2).1
  have hcol_step_uniq (t : ℕ) (j : Fin k) (hj : j ≠ cc t) (hMj : M (rr t) j = 1) :
      j = cc (t + 1) := by
    have h1 : cc (t + 1) = otherCol (rr t) (cc t) (hM_rr_cc t) := by
      simpa [cc, rr] using congrArg (fun z : Flag ↦ z.1.2) (horb_succ t)
    rw [h1]
    exact otherCol_uniq (rr t) (cc t) (hM_rr_cc t) j hj hMj
  have hrow_step_uniq (t : ℕ) (i : Fin k) (hi : i ≠ rr t) (hMi : M i (cc (t + 1)) = 1) :
      i = rr (t + 1) := by
    have h1 : cc (t + 1) = otherCol (rr t) (cc t) (hM_rr_cc t) := by
      simpa [cc, rr] using congrArg (fun z : Flag ↦ z.1.2) (horb_succ t)
    have horb := congrArg (fun z : Flag ↦ z.1.1) (horb_succ t)
    dsimp only [rr, cc, nextFlag] at horb ⊢
    rw [horb]
    exact otherRow_uniq (orb t).1.1 (otherCol (orb t).1.1 (orb t).1.2 (orb t).2)
      (otherCol_spec (orb t).1.1 (orb t).1.2 (orb t).2).2 i hi (by rwa [← h1])
  have hex_rep : ∃ d : ℕ, 0 < d ∧ orb d = p0 := by
    have hfin : Finite Flag := inferInstance
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite orb
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
    have hshift : nextFlag^[a] (nextFlag^[b - a] p0) = nextFlag^[a] p0 := by
      calc nextFlag^[a] (nextFlag^[b - a] p0)
          = nextFlag^[a + (b - a)] p0 := (Function.iterate_add_apply nextFlag a (b - a) p0).symm
        _ = nextFlag^[b] p0 := by rw [Nat.add_sub_of_le hlt.le]
        _ = nextFlag^[a] p0 := heq.symm
    exact ⟨b - a, Nat.sub_pos_of_lt hlt, (hnextFlag_inj.iterate a) hshift⟩
  let m : ℕ := Nat.find hex_rep
  have hm_spec : 0 < m ∧ orb m = p0 := Nat.find_spec hex_rep
  have hm_pos : 0 < m := hm_spec.1
  have hm_min : ∀ d, 0 < d → d < m → orb d ≠ p0 := fun d hd0 hdm hdeq ↦
    Nat.find_min hex_rep hdm ⟨hd0, hdeq⟩
  have horb_add : ∀ t : ℕ, orb (t + m) = orb t := fun t ↦ by
    simp only [orb, Function.iterate_add_apply, hm_spec.2]
  have horb_mod : ∀ t : ℕ, orb (t % m) = orb t := fun t ↦ by
    have hdiv := Nat.div_add_mod t m
    conv_rhs => rw [← hdiv]
    induction (t / m) with
    | zero => simp
    | succ q ihq =>
      rw [Nat.mul_succ, add_assoc, add_comm m _, ← add_assoc, horb_add]
      exact ihq
  have hm_ne_1 : m ≠ 1 := fun h1 ↦ hcc_step_ne 0
    (by simpa [cc, orb, h1] using congrArg (fun z : Flag ↦ z.1.2) hm_spec.2)
  have hm_ne_2 : m ≠ 2 := by
    intro h2
    have hm2 : orb 2 = p0 := h2 ▸ hm_spec.2
    have hcc2 : cc 2 = cc 0 := congrArg (fun z : Flag ↦ z.1.2) hm2
    have h01 : cc 1 ≠ cc 0 := hcc_step_ne 0
    have hr01 : rr 1 ≠ rr 0 := hrr_step_ne 0
    have hM00 : M (rr 0) (cc 0) = 1 := hM_rr_cc 0
    have hM01_e : M (rr 0) (cc 1) = 1 := hM_rr_cc1 0
    have hM11 : M (rr 1) (cc 1) = 1 := hM_rr_cc 1
    have hM10 : M (rr 1) (cc 0) = 1 := by rw [← hcc2]; exact hM_rr_cc1 1
    apply hdist (cc 0) (cc 1) h01.symm
    ext i
    have zero_of_ne (c : Fin k) (hc0 : M (rr 0) c = 1) (hc1 : M (rr 1) c = 1)
        (hi0 : i ≠ rr 0) (hi1 : i ≠ rr 1) : M i c = 0 := by
      by_contra hnz
      have hi1' : M i c = 1 := (hM01 i c).resolve_left hnz
      have hu := otherRow_uniq (rr 0) c hc0 i hi0 hi1'
      have hu1 := otherRow_uniq (rr 0) c hc0 (rr 1) hr01 hc1
      exact hi1 (hu.trans hu1.symm)
    have hval (c : Fin k) (hc0 : M (rr 0) c = 1) (hc1 : M (rr 1) c = 1) :
        M i c = if i = rr 0 ∨ i = rr 1 then 1 else 0 := by
      by_cases hi0 : i = rr 0
      · subst hi0; simp [hc0]
      · by_cases hi1 : i = rr 1
        · subst hi1; simp [hc1]
        · simp [hi0, hi1, zero_of_ne c hc0 hc1 hi0 hi1]
    have hcol0 := hval (cc 0) hM00 hM10
    have hcol1 := hval (cc 1) hM01_e hM11
    change M i (cc 0) = M i (cc 1)
    rw [hcol0, hcol1]
  have hm3 : 3 ≤ m := by omega
  have horb_inj : ∀ a b : ℕ, a < b → b < m → orb a ≠ orb b := by
    intro a b hab hbm heq
    have h1 : nextFlag^[a] (nextFlag^[b - a] p0) = nextFlag^[a] p0 := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hab.le]
      exact heq.symm
    exact hm_min (b - a) (Nat.sub_pos_of_lt hab) (by omega) ((hnextFlag_inj.iterate a) h1)
  have hrr_inj : ∀ a b : ℕ, a < b → b < m → rr a ≠ rr b := by
    have hgap : ∀ d : ℕ, 0 < d → ∀ a b : ℕ, b - a = d → a < b → b < m → rr a ≠ rr b := by
      intro d hd
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro a b hbd hab hbm hreq
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hab) with hba1 | hba2
        · exact hrr_step_ne a (by rw [show a + 1 = b by omega]; exact hreq.symm)
        · have hc_cases : cc b = cc a ∨ cc b = cc (a + 1) := by
            have hMb : M (rr a) (cc b) = 1 := hreq ▸ hM_rr_cc b
            by_cases hca : cc b = cc a
            · exact Or.inl hca
            · exact Or.inr (hcol_step_uniq a (cc b) hca hMb)
          rcases hc_cases with hca | hca1
          · exact horb_inj a b hab hbm (Subtype.ext (Prod.ext hreq hca.symm))
          · have hb1 : b - 1 + 1 = b := by omega
            have hMb1 : M (rr (b - 1)) (cc (a + 1)) = 1 := by
              rw [← hca1, ← hb1]; exact hM_rr_cc1 (b - 1)
            have hne1 : rr (b - 1) ≠ rr a := fun h ↦
              ih ((b - 1) - a) (by omega) (by omega) a (b - 1) rfl (by omega) (by omega) h.symm
            have hrb1 : rr (b - 1) = rr (a + 1) := hrow_step_uniq a (rr (b - 1)) hne1 hMb1
            by_cases hba2_eq : b = a + 2
            · have hcb_eq : cc (a + 1 + 1) = cc (a + 1) := by
                rw [show a + 1 + 1 = b by omega]; exact hca1
              exact hcc_step_ne (a + 1) hcb_eq
            · exact ih ((b - 1) - (a + 1)) (by omega) (by omega) (a + 1) (b - 1) rfl
                (by omega) (by omega) hrb1.symm
    intro a b hab hbm
    exact hgap (b - a) (by omega) a b rfl hab hbm
  have hcc_inj : ∀ a b : ℕ, a < b → b < m → cc a ≠ cc b := fun a b hab hbm hceq ↦ by
    let p : ℕ := (a + m - 1) % m
    have hp_lt : p < m := Nat.mod_lt _ (by omega)
    have hrr_p : rr p = rr (a + m - 1) := congrArg (fun z : Flag ↦ z.1.1) (horb_mod (a + m - 1))
    have hMp : M (rr p) (cc a) = 1 := by
      have h1 : M (rr (a + m - 1)) (cc (a + m)) = 1 := by
        rw [show a + m = (a + m - 1) + 1 by omega]; exact hM_rr_cc1 (a + m - 1)
      have hcc_am : cc (a + m) = cc a := congrArg (fun z : Flag ↦ z.1.2) (horb_add a)
      rw [hrr_p, ← hcc_am]; exact h1
    have hp_val : (a = 0 ∧ p = m - 1) ∨ (0 < a ∧ p = a - 1) := by
      rcases Nat.eq_zero_or_pos a with rfl | hap
      · refine Or.inl ⟨rfl, ?_⟩
        dsimp only [p]; rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      · refine Or.inr ⟨hap, ?_⟩
        dsimp only [p]
        rw [show a + m - 1 = m + (a - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hne_prev : rr p ≠ rr a := by
      rcases hp_val with ⟨rfl, hp⟩ | ⟨hap, hp⟩
      · rw [hp]; exact (hrr_inj 0 (m - 1) (by omega) (by omega)).symm
      · rw [hp]; exact hrr_inj (a - 1) a (by omega) (by omega)
    have hr_inj_a := hrr_inj a b hab hbm
    have hMb0 : M (rr b) (cc a) = 1 := hceq ▸ hM_rr_cc b
    have h1 := otherRow_uniq (rr a) (cc a) (hM_rr_cc a) (rr b) hr_inj_a.symm hMb0
    have h2 := otherRow_uniq (rr a) (cc a) (hM_rr_cc a) (rr p) hne_prev hMp
    have hbp : b = p := (Nat.lt_trichotomy b p).elim
      (fun hlt ↦ False.elim (hrr_inj b p hlt hp_lt (h1.trans h2.symm)))
      (fun hge ↦ hge.elim id fun hgt ↦ False.elim (hrr_inj p b hgt hbm (h2.trans h1.symm)))
    rcases hp_val with ⟨rfl, hp⟩ | ⟨_, hp⟩
    · have hbm1 : b = m - 1 := hbp.trans hp
      have hcm : cc m = cc 0 := congrArg (fun z : Flag ↦ z.1.2) hm_spec.2
      have hne := hcc_step_ne (m - 1)
      rw [show m - 1 + 1 = m by omega, hcm, ← hbm1] at hne
      exact hne hceq
    · rw [hp] at hbp; omega
  let f : Fin m → V := fun i ↦ r0 (rr i.1)
  let Q : Fin m → S := fun i ↦ c0 (cc i.1)
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact False.elim (hrr_inj a.1 b.1 h b.isLt (hr0_inj hab))
    · exact Fin.ext h
    · exact False.elim (hrr_inj b.1 a.1 h a.isLt (hr0_inj hab.symm))
  have hQ_inj : Function.Injective Q := fun a b hab ↦ by
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact False.elim (hcc_inj a.1 b.1 h b.isLt (hc0_inj hab))
    · exact Fin.ext h
    · exact False.elim (hcc_inj b.1 a.1 h a.isLt (hc0_inj hab.symm))
  have hmem_iff : ∀ i j : Fin m, f i ∈ (Q j).1 ↔ j = i ∨ j = cycNext i := by
    intro i j
    rw [← hM1_iff (rr i.1) (cc j.1)]
    have hcc_next : cc (cycNext i).1 = cc (i.1 + 1) :=
      congrArg (fun z : Flag ↦ z.1.2) (horb_mod (i.1 + 1))
    constructor
    · intro hMij
      by_cases hji : j = i
      · exact Or.inl hji
      · right
        have hcc_ne : cc j.1 ≠ cc i.1 := fun hce ↦ hji (hQ_inj (congrArg c0 hce))
        have heq_cc : cc j.1 = cc (cycNext i).1 :=
          (hcol_step_uniq i.1 (cc j.1) hcc_ne hMij).trans hcc_next.symm
        exact hQ_inj (congrArg c0 heq_cc)
    · rintro (h | h)
      · rw [h]; exact hM_rr_cc i.1
      · rw [h, hcc_next]; exact hM_rr_cc1 i.1
  have hC : IsLRUCycle G (fun i ↦ (Q i).1) := by
    refine ⟨hm3, fun a b hab ↦ hQ_inj (Subtype.ext hab), fun i ↦ hconn _ (Q i).2,
      fun i ↦ ⟨f i, Finset.mem_inter.mpr ⟨(hmem_iff i i).mpr (Or.inl rfl),
        (hmem_iff i (cycNext i)).mpr (Or.inr rfl)⟩⟩,
      fun i ↦ ⟨f i, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨(hmem_iff i i).mpr (Or.inl rfl),
        (hmem_iff i (cycNext i)).mpr (Or.inr rfl)⟩, fun hmem ↦ by
        rcases (hmem_iff i (cycNext (cycNext i))).mp (Finset.mem_inter.mp hmem).2 with h | h
        · exact cycNext_cycNext_ne_self hm3 i h
        · exact cycNext_ne_self (by omega) (cycNext i) h⟩⟩,
      fun i ↦ ⟨f (cycNext i), Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
        ⟨(hmem_iff (cycNext i) (cycNext i)).mpr (Or.inl rfl),
         (hmem_iff (cycNext i) (cycNext (cycNext i))).mpr (Or.inr rfl)⟩, fun hmem ↦ by
        rcases (hmem_iff (cycNext i) i).mp (Finset.mem_inter.mp hmem).1 with h | h
        · exact cycNext_ne_self (by omega) i h.symm
        · exact cycNext_cycNext_ne_self hm3 i h.symm⟩⟩⟩
  exact ⟨m, f, Q, hm3, hf_inj, hQ_inj, hC, hmem_iff⟩

/-- If `S : Finset (Finset V)` consists of induced-connected LRUs and contains no `IsLRUCycle`,
then the column-restricted incidence matrix
`(lruIncidenceMatrix V).submatrix id (Subtype.val : S → Finset V)` is totally balanced. -/
theorem isTotallyBalanced_lruIncidenceMatrix_submatrix_of_no_lruCycle {G : SimpleGraph V}
    {S : Finset (Finset V)} (hconn : ∀ Q ∈ S, (G.induce (Q : Set V)).Connected)
    (hno : ¬ ∃ (n : ℕ) (Q : Fin n → Finset V), IsLRUCycle G Q ∧ ∀ i, Q i ∈ S) :
    ((lruIncidenceMatrix V).submatrix id (Subtype.val : S → Finset V)).IsTotallyBalanced := by
  by_contra hnot
  obtain ⟨m, _, Q, _, _, _, hC, _⟩ := exists_lruCycle_of_not_isTotallyBalanced hconn hnot
  exact hno ⟨m, fun i ↦ (Q i).1, hC, fun i ↦ (Q i).2⟩

end TotallyBalancedSubmatrix

/-! ### Theorem 4: Integrality & `|V| ≤ 4` Unconditional Result -/

section Integrality

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma lpm_extreme_empty_zero_or_one {x : Finset V → ℝ}
    (hx : x ∈ Set.extremePoints ℝ {y : Finset V → ℝ | IsLPMFeasible y}) :
    x ∅ = 0 ∨ x ∅ = 1 := by
  by_contra hneither
  push Not at hneither
  have h0lt : 0 < x ∅ := lt_of_le_of_ne (hx.1.2 ∅).1 hneither.1.symm
  have hlt1 : x ∅ < 1 := lt_of_le_of_ne (hx.1.2 ∅).2 hneither.2
  let ε : ℝ := min (x ∅) (1 - x ∅)
  have hε : 0 < ε := lt_min h0lt (sub_pos.mpr hlt1)
  let y : Finset V → ℝ := fun R ↦ if R = ∅ then x ∅ + ε else x R
  let z : Finset V → ℝ := fun R ↦ if R = ∅ then x ∅ - ε else x R
  have hy_feas : IsLPMFeasible y := by
    refine ⟨fun v ↦ ?_, fun R ↦ ?_⟩
    · have hxv := hx.1.1 v
      rw [← hxv]
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      by_cases hR0 : R = ∅ <;> simp [y, hR0]
    · by_cases hR : R = ∅
      · subst hR; simp only [y, ↓reduceIte]
        exact ⟨by linarith [min_le_left (x ∅) (1 - x ∅)],
          by linarith [min_le_right (x ∅) (1 - x ∅)]⟩
      · simp [y, hR, hx.1.2 R]
  have hz_feas : IsLPMFeasible z := by
    refine ⟨fun v ↦ ?_, fun R ↦ ?_⟩
    · have hxv := hx.1.1 v
      rw [← hxv]
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      by_cases hR0 : R = ∅ <;> simp [z, hR0]
    · by_cases hR : R = ∅
      · subst hR; simp only [z, ↓reduceIte]
        exact ⟨by linarith [min_le_left (x ∅) (1 - x ∅)],
          by linarith [min_le_right (x ∅) (1 - x ∅)]⟩
      · simp [z, hR, hx.1.2 R]
  have hmid : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z = x := by
    ext R; by_cases hR : R = ∅ <;> simp [y, z, hR] <;> ring
  have hyx : y = x := hx.2 hy_feas hz_feas ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num,
    by norm_num, hmid⟩
  have h0 := congrFun hyx ∅
  simp only [y, ↓reduceIte] at h0
  linarith

private lemma mem_extremePoints_submatrix_setPartitionPolyhedron {x : Finset V → ℝ}
    (hx : x ∈ Set.extremePoints ℝ {y : Finset V → ℝ | IsLPMFeasible y}) :
    (fun q : ((lpmSupport x).erase ∅ : Finset (Finset V)) ↦ x q.1) ∈
      Set.extremePoints ℝ
        (((lruIncidenceMatrix V).submatrix id
          (Subtype.val : ((lpmSupport x).erase ∅ : Finset (Finset V)) → Finset V)
          ).setPartitionPolyhedron) := by
  let S := (lpmSupport x).erase ∅
  let Z_S := (lruIncidenceMatrix V).submatrix id (Subtype.val : S → Finset V)
  let xS : S → ℝ := fun q ↦ x q.1
  have hxS_in : xS ∈ Z_S.setPartitionPolyhedron := by
    rw [Matrix.mem_setPartitionPolyhedron_iff]
    refine ⟨fun q ↦ (hx.1.2 q.1).1, funext fun v ↦ ?_⟩
    simp only [Z_S, xS, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply,
      id_eq, lruIncidenceMatrix_apply, Pi.one_apply]
    have hmul : ∀ q : S, ((if v ∈ q.1 then (1 : ℤ) else 0 : ℤ) : ℝ) * x q.1 =
        if v ∈ q.1 then x q.1 else 0 := fun q ↦ by split_ifs <;> simp
    simp_rw [hmul]
    have hsumS : ∑ q : S, (if v ∈ q.1 then x q.1 else 0) =
        ∑ R ∈ S, if v ∈ R then x R else 0 :=
      Finset.sum_coe_sort S fun R ↦ if v ∈ R then x R else 0
    rw [hsumS, ← hx.1.1 v]
    refine Finset.sum_subset (Finset.subset_univ S) fun R _ hR ↦ ?_
    by_cases hvR : v ∈ R
    · have hR_ne : R ≠ ∅ := Finset.ne_empty_of_mem hvR
      have hxR0 : x R = 0 := le_antisymm (not_lt.mp fun hpos ↦
        hR (Finset.mem_erase.mpr ⟨hR_ne, mem_lpmSupport_iff.mpr hpos⟩)) (hx.1.2 R).1
      simp [hvR, hxR0]
    · simp [hvR]
  refine ⟨hxS_in, ?_⟩
  rintro yS hyS zS hzS ⟨a, b, ha, hb, hab, heq⟩
  rw [Matrix.mem_setPartitionPolyhedron_iff] at hyS hzS
  let extVec (uS : S → ℝ) : Finset V → ℝ := fun R ↦
    if hR : R ∈ S then uS ⟨R, hR⟩ else if R = ∅ then x ∅ else 0
  have ext_feas : ∀ {uS : S → ℝ}, uS ∈ Z_S.setPartitionPolyhedron → IsLPMFeasible (extVec uS) := by
    intro uS huS
    rw [Matrix.mem_setPartitionPolyhedron_iff] at huS
    have hrow : ∀ v : V, ∑ R : Finset V, (if v ∈ R then extVec uS R else 0) = 1 := fun v ↦ by
      have hsub : ∑ R : Finset V, (if v ∈ R then extVec uS R else 0) =
          ∑ R ∈ S, (if v ∈ R then extVec uS R else 0) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun R _ hR ↦ ?_
        by_cases hR0 : R = ∅
        · subst hR0; simp
        · simp [extVec, hR, hR0]
      have hcoeS : ∑ q : S, (if v ∈ q.1 then extVec uS q.1 else 0) =
          ∑ R ∈ S, if v ∈ R then extVec uS R else 0 :=
        Finset.sum_coe_sort S fun R ↦ if v ∈ R then extVec uS R else 0
      have hcongr : ∑ q : S, (if v ∈ q.1 then extVec uS q.1 else 0) =
          ((Z_S.map (Int.cast : ℤ → ℝ)) *ᵥ uS) v := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hz : Z_S v q = if v ∈ q.1 then 1 else 0 := rfl
        simp only [extVec, q.2, ↓reduceDIte, hz]
        split_ifs <;> simp
      rw [hsub, ← hcoeS, hcongr, huS.2, Pi.one_apply]
    have hex_nonneg (T : Finset V) : 0 ≤ extVec uS T := by
      by_cases hT : T ∈ S
      · simp [extVec, hT, huS.1 ⟨T, hT⟩]
      · by_cases hT0 : T = ∅
        · subst hT0; simp [extVec, hT, (hx.1.2 ∅).1]
        · simp [extVec, hT, hT0]
    refine ⟨hrow, fun R ↦ ⟨hex_nonneg R, ?_⟩⟩
    rcases R.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · have h0 : (∅ : Finset V) ∉ S := fun h ↦ (Finset.mem_erase.mp h).1 rfl
      simp [extVec, h0, (hx.1.2 ∅).2]
    · have hle : extVec uS R ≤ ∑ T : Finset V, if v ∈ T then extVec uS T else 0 := by
        calc extVec uS R = if v ∈ R then extVec uS R else 0 := by simp [hv]
          _ ≤ _ := Finset.single_le_sum
              (f := fun T : Finset V ↦ if v ∈ T then extVec uS T else 0)
              (fun T _ ↦ by split_ifs <;> [exact hex_nonneg T; exact le_rfl])
              (Finset.mem_univ R)
      linarith [hrow v]
  have hmid : a • extVec yS + b • extVec zS = x := by
    ext R
    by_cases hR : R ∈ S
    · have hq := congrFun heq ⟨R, hR⟩
      simpa [extVec, hR, xS, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hq
    · by_cases hR0 : R = ∅
      · subst hR0
        simp only [extVec, hR, ↓reduceDIte, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc a * x ∅ + b * x ∅ = (a + b) * x ∅ := by ring
          _ = x ∅ := by rw [hab, one_mul]
      · have hxR0 : x R = 0 := le_antisymm (not_lt.mp fun hp ↦
          hR (Finset.mem_erase.mpr ⟨hR0, mem_lpmSupport_iff.mpr hp⟩)) (hx.1.2 R).1
        simp [extVec, hR, hR0, hxR0]
  have hy_eq : extVec yS = x :=
    hx.2 (ext_feas hyS) (ext_feas hzS) ⟨a, b, ha, hb, hab, hmid⟩
  exact funext fun q ↦ by simpa [extVec, q.2, xS] using congrFun hy_eq q.1

/-- If `x` is an extreme point of `LPM` whose active nonempty support `S = (lpmSupport x).erase ∅`
contains no `IsLRUCycle` and consists of induced-connected sets, then `IsMasterFeasible x`. -/
theorem isMasterFeasible_of_no_lruCycle_extreme {G : SimpleGraph V} {x : Finset V → ℝ}
    (hx : x ∈ Set.extremePoints ℝ {y : Finset V → ℝ | IsLPMFeasible y})
    (hconn : ∀ Q ∈ (lpmSupport x).erase ∅, (G.induce (Q : Set V)).Connected)
    (hno : ¬ ∃ (n : ℕ) (Q : Fin n → Finset V),
      IsLRUCycle G Q ∧ ∀ i, Q i ∈ (lpmSupport x).erase ∅) :
    IsMasterFeasible x := by
  have hTB := isTotallyBalanced_lruIncidenceMatrix_submatrix_of_no_lruCycle hconn hno
  have hxS := mem_extremePoints_submatrix_setPartitionPolyhedron hx
  have h01 := hTB.extremePoints_setPartitionPolyhedron_subset_zeroOne _ hxS
  rw [isMasterFeasible_def]
  refine ⟨hx.1.1, fun Q ↦ ?_⟩
  by_cases hQ0 : Q = ∅
  · subst hQ0; exact lpm_extreme_empty_zero_or_one hx
  · by_cases hQ : Q ∈ (lpmSupport x).erase ∅
    · exact h01 ⟨Q, hQ⟩
    · left
      exact le_antisymm (not_lt.mp fun hp ↦
        hQ (Finset.mem_erase.mpr ⟨hQ0, mem_lpmSupport_iff.mpr hp⟩)) (hx.1.2 Q).1

/-- Every `{0, 1}`-valued (`IsMasterFeasible`) optimal solution of `LPM` is optimal for the
integer master program `M` (`IsMasterOptimal`). -/
theorem isMasterOptimal_of_isLPMOptimal_of_isMasterFeasible {G : SimpleGraph V}
    {D : Digraph G.edgeSet} {w : G.edgeSet → ℝ} {ell : V → ℝ} {lam : Finset V → ℝ}
    {x : Finset V → ℝ} (hopt : IsLPMOptimal G D w ell lam x) (hm : IsMasterFeasible x) :
    IsMasterOptimal G D w ell lam x :=
  ⟨hm, fun y hy ↦ hopt.2 y hy.isLPMFeasible⟩

/-- Extracts an optimal partition (`IsOptimalLRUDesign`) from any `{0, 1}`-valued `LPM`-optimal
solution. -/
theorem isOptimalLRUDesign_masterVecToFinpartition_of_isLPMOptimal {G : SimpleGraph V}
    {D : Digraph G.edgeSet} {w : G.edgeSet → ℝ} {ell : V → ℝ} {lam : Finset V → ℝ}
    (hlam : IsFailureRateFn lam) {x : Finset V → ℝ}
    (hopt : IsLPMOptimal G D w ell lam x) (hm : IsMasterFeasible x) :
    IsOptimalLRUDesign G D w ell lam (masterVecToFinpartition hm) := by
  intro S'
  rw [partitionCost_masterVecToFinpartition_eq hlam hm,
    ← lpmObj_finpartitionToMasterVec G D w ell lam S']
  exact hopt.2 _ (isMasterFeasible_finpartitionToMasterVec S').isLPMFeasible

private lemma isSymmSubmodular_disassemblyCost {G : SimpleGraph V} {D : Digraph G.edgeSet}
    (hadj : IsAdjacentEdgePrecedence G D) {w : G.edgeSet → ℝ} (hw : ∀ e, 0 ≤ w e) :
    TauCeti.IsSymmSubmodular (disassemblyCost G D w) where
  symm Q := by
    rw [Finset.compl_eq_univ_sdiff]
    exact disassemblyCost_compl G D w Q
  submodular := (TauCeti.isSubmodular_def _).mpr fun X Y ↦
    disassemblyCost_union_add_inter_le hadj hw X Y

private lemma disassemblyCost_le_of_mem_cutTree_inducedComponents {G : SimpleGraph V}
    {D : Digraph G.edgeSet} (hadj : IsAdjacentEdgePrecedence G D) {w : G.edgeSet → ℝ}
    (hw : ∀ e, 0 ≤ w e) {T : SimpleGraph V} {wT : Sym2 V → ℝ}
    (hCT : TauCeti.TerminalCut.IsCutTree (disassemblyCost G D w) T wT)
    {Q J : Finset V} (hJ : J ∈ (inducedComponents T Q).parts) :
    disassemblyCost G D w J ≤ disassemblyCost G D w Q := by
  classical
  have hJQ : J ⊆ Q := (inducedComponents T Q).le hJ
  have hJ_ne : J.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr ((inducedComponents T Q).ne_bot hJ)
  let B : Finset (V × V) := (J ×ˢ Jᶜ).filter fun p ↦ T.Adj p.1 p.2
  have hb_props {p : V × V} (hp : p ∈ B) :
      p.1 ∈ J ∧ p.2 ∉ J ∧ T.Adj p.1 p.2 ∧ p.2 ∉ Q := by
    obtain ⟨hp_prod, hadj_p⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1J, hp2Jc⟩ := Finset.mem_product.mp hp_prod
    have hp2J : p.2 ∉ J := Finset.mem_compl.mp hp2Jc
    refine ⟨hp1J, hp2J, hadj_p, fun hp2Q ↦ hp2J ?_⟩
    rcases Finset.mem_image.mp hJ with ⟨u, -, rfl⟩
    obtain ⟨hp1Q, hru⟩ := mem_inducedCompOf_iff.mp hp1J
    have hadj_ind : (T.induce (Q : Set V)).Adj ⟨p.1, hp1Q⟩ ⟨p.2, hp2Q⟩ := hadj_p
    exact mem_inducedCompOf_iff.mpr ⟨hp2Q, hru.trans hadj_ind.reachable⟩
  have hJ_sub_side {p : V × V} (hp : p ∈ B) {x : V} (hxJ : x ∈ J) :
      x ∈ T.edgeSide p.1 p.2 := by
    obtain ⟨hp1J, -, -, hp2_notQ⟩ := hb_props hp
    let uQ : {v : V // v ∈ Q} := ⟨p.1, hJQ hp1J⟩
    let xQ : {v : V // v ∈ Q} := ⟨x, hJQ hxJ⟩
    have hreach : (T.induce (Q : Set V)).Reachable uQ xQ := by
      rcases Finset.mem_image.mp hJ with ⟨u, -, rfl⟩
      obtain ⟨_, hru1⟩ := mem_inducedCompOf_iff.mp hp1J
      obtain ⟨_, hrux⟩ := mem_inducedCompOf_iff.mp hxJ
      exact hru1.symm.trans hrux
    have hrt := (SimpleGraph.reachable_iff_reflTransGen uQ xQ).mp hreach
    change xQ.1 ∈ T.edgeSide p.1 p.2
    generalize xQ = xt at hrt ⊢
    clear hxJ hreach xQ x
    induction hrt with
    | refl => exact SimpleGraph.self_mem_edgeSide T p.1 p.2
    | @tail z y _ hzy ih =>
      have hz_ne : z.1 ≠ p.2 := fun h ↦ hp2_notQ (h ▸ z.2)
      have hy_ne : y.1 ≠ p.2 := fun h ↦ hp2_notQ (h ▸ y.2)
      have hadj_zy : T.Adj z.1 y.1 := hzy
      exact (hadj_zy.mem_edgeSide_iff_of_ne hz_ne hy_ne).mp ih
  have hnotJ_ex {z : V} (hzJ : z ∉ J) : ∃ p ∈ B, z ∉ T.edgeSide p.1 p.2 := by
    obtain ⟨r₀, hr₀⟩ := hJ_ne
    have hrt := (SimpleGraph.reachable_iff_reflTransGen r₀ z).mp
      (hCT.isTree.connected.preconnected r₀ z)
    suffices hstep : ∀ y : V, Relation.ReflTransGen T.Adj r₀ y →
        y ∈ J ∨ ∃ p ∈ B, y ∉ T.edgeSide p.1 p.2 from
      (hstep z hrt).resolve_left hzJ
    intro y hy_rt
    induction hy_rt with
    | refl => exact Or.inl hr₀
    | @tail a b _ hab ih =>
      by_cases hbJ : b ∈ J
      · exact Or.inl hbJ
      · by_cases haJ : a ∈ J
        · have hpB : (a, b) ∈ B := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨haJ, Finset.mem_compl.mpr hbJ⟩, hab⟩
          have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp
            hCT.isTree.isAcyclic hab
          exact Or.inr ⟨(a, b), hpB, hbr.notMem_edgeSide⟩
        · obtain ⟨p, hpB, ha_not⟩ := ih.resolve_left haJ
          obtain ⟨hp1J, -, -, -⟩ := hb_props hpB
          have hne : s(a, b) ≠ s(p.1, p.2) := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨-, rfl⟩
            · exact haJ hp1J
            · exact hbJ hp1J
          exact Or.inr ⟨p, hpB, fun hb_in ↦ ha_not ((hab.mem_edgeSide_iff hne).mpr hb_in)⟩
  let cutInter (F : Finset (V × V)) : Finset V :=
    Finset.univ.filter fun x ↦ x ∈ Q ∧ ∀ p ∈ F, x ∈ T.edgeSide p.1 p.2
  have hcut_eq_J : cutInter B = J := by
    ext x
    simp only [cutInter, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hall⟩ ↦ by_contra fun hxJ ↦ ?_,
      fun hxJ ↦ ⟨hJQ hxJ, fun p hp ↦ hJ_sub_side hp hxJ⟩⟩
    obtain ⟨p, hpB, hxnot⟩ := hnotJ_ex hxJ
    exact hxnot (hall p hpB)
  have hcut_le : ∀ F : Finset (V × V), F ⊆ B →
      disassemblyCost G D w (cutInter F) ≤ disassemblyCost G D w Q := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      have heq0 : cutInter ∅ = Q := by ext x; simp [cutInter]
      rw [heq0]
    | @insert p F hp_notF ih =>
      intro hFB
      have hpB : p ∈ B := hFB (Finset.mem_insert_self p F)
      have hF_sub : F ⊆ B := (Finset.subset_insert p F).trans hFB
      obtain ⟨hp1J, -, hp_adj, hp2_notQ⟩ := hb_props hpB
      have hins_eq : cutInter (insert p F) = cutInter F ∩ T.edgeSide p.1 p.2 := by
        ext x
        simp only [cutInter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_inter, forall_eq_or_imp]
        tauto
      have hp1_in : p.1 ∈ cutInter F := by
        simp only [cutInter, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hJQ hp1J, fun q hq ↦ hJ_sub_side (hF_sub hq) hp1J⟩
      have hp2_notF : p.2 ∉ cutInter F := by
        simp only [cutInter, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        exact fun hQ _ ↦ False.elim (hp2_notQ hQ)
      have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hCT.isTree.isAcyclic hp_adj
      have hadm : TauCeti.TerminalCut.IsAdmissible {p.1} {p.2}
          (cutInter F ∪ T.edgeSide p.1 p.2) := by
        rw [TauCeti.TerminalCut.isAdmissible_iff]
        refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ hp1_in),
          Finset.disjoint_singleton_right.mpr ?_⟩
        rw [Finset.mem_union, not_or]
        exact ⟨hp2_notF, hbr.notMem_edgeSide⟩
      have hmin := (hCT.isMinimum_edgeSide hp_adj).le hadm
      have hsub := disassemblyCost_union_add_inter_le hadj hw (cutInter F) (T.edgeSide p.1 p.2)
      rw [hins_eq]
      linarith [ih hF_sub]
  rw [← hcut_eq_J]
  exact hcut_le B Finset.Subset.rfl

private lemma isConnected_cutTree_of_isLPMOptimal {G : SimpleGraph V} {D : Digraph G.edgeSet}
    (hadj : IsAdjacentEdgePrecedence G D) {w : G.edgeSet → ℝ} (hw : ∀ e, 0 ≤ w e)
    {ell : V → ℝ} (hell : ∀ v, 0 < ell v) {lam : Finset V → ℝ} (hlam : IsFailureRateFn lam)
    {T : SimpleGraph V} {wT : Sym2 V → ℝ}
    (hCT : TauCeti.TerminalCut.IsCutTree (disassemblyCost G D w) T wT)
    {x : Finset V → ℝ} (hopt : IsLPMOptimal G D w ell lam x)
    {Q : Finset V} (hQ_ne : Q.Nonempty) (hQ_pos : 0 < x Q) :
    (T.induce (Q : Set V)).Connected := by
  classical
  by_contra hnotconn
  let 𝒥 := inducedComponents T Q
  have hcard_gt : 1 < 𝒥.parts.card := by
    by_contra hle
    obtain ⟨u₀, hu₀⟩ := hQ_ne
    refine hnotconn { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, nonempty := ⟨⟨u₀, hu₀⟩⟩ }
    obtain ⟨Ju, hJu, huJu⟩ := 𝒥.exists_mem hu
    obtain ⟨Jv, hJv, hvJv⟩ := 𝒥.exists_mem hv
    have hJeq : Ju = Jv := Finset.card_le_one.mp (not_lt.mp hle) Ju hJu Jv hJv
    rw [hJeq] at huJu
    rcases Finset.mem_image.mp hJv with ⟨w, -, rfl⟩
    exact (mem_inducedCompOf_iff.mp huJu).2.symm.trans (mem_inducedCompOf_iff.mp hvJv).2
  have hparts_ne : 𝒥.parts.Nonempty := Finset.card_pos.mp (by omega)
  have hg_le : ∀ J ∈ 𝒥.parts, disassemblyCost G D w J ≤ disassemblyCost G D w Q := fun J hJ ↦
    disassemblyCost_le_of_mem_cutTree_inducedComponents hadj hw hCT hJ
  have hl_lt : ∀ J ∈ 𝒥.parts, ∑ u ∈ J, ell u < ∑ u ∈ Q, ell u := by
    intro J hJ
    obtain ⟨J₁, hJ₁, J₂, hJ₂, h12⟩ := Finset.one_lt_card.mp hcard_gt
    let K : Finset V := if J = J₁ then J₂ else J₁
    have hK_mem : K ∈ 𝒥.parts := by by_cases h : J = J₁ <;> simp [K, h, hJ₁, hJ₂]
    have hKJ : K ≠ J := by
      by_cases h : J = J₁
      · simp only [K, h, ↓reduceIte]; exact h12.symm
      · simp only [K, h, ↓reduceIte]; exact Ne.symm h
    obtain ⟨v₂, hv₂⟩ := Finset.nonempty_iff_ne_empty.mpr (𝒥.ne_bot hK_mem)
    exact Finset.sum_lt_sum_of_subset (𝒥.le hJ) (𝒥.le hK_mem hv₂)
      (Finset.disjoint_left.mp (𝒥.disjoint hK_mem hJ hKJ) hv₂) (hell v₂)
      (fun u _ _ ↦ (hell u).le)
  have hsum_lt : ∑ J ∈ 𝒥.parts, lruCost G D w ell lam J < lruCost G D w ell lam Q := by
    have hterm_lt : ∀ J ∈ 𝒥.parts, lruCost G D w ell lam J <
        lam J * (disassemblyCost G D w Q + ∑ u ∈ Q, ell u) := fun J hJ ↦
      mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt (hg_le J hJ) (hl_lt J hJ))
        (hlam.pos_of_nonempty (Finset.nonempty_iff_ne_empty.mpr (𝒥.ne_bot hJ)))
    have hpd : (𝒥.parts : Set (Finset V)).PairwiseDisjoint id := 𝒥.disjoint
    have hlam_sum : ∑ J ∈ 𝒥.parts, lam J ≤ lam Q := by
      have hbi := hlam.sum_le_biUnion hpd
      have hsup : 𝒥.parts.biUnion id = Q := by rw [← Finset.sup_eq_biUnion]; exact 𝒥.sup_parts
      rwa [hsup] at hbi
    have hpos_rhs : 0 ≤ disassemblyCost G D w Q + ∑ u ∈ Q, ell u :=
      add_nonneg (Finset.sum_nonneg fun e _ ↦ hw e) (Finset.sum_nonneg fun u _ ↦ (hell u).le)
    calc ∑ J ∈ 𝒥.parts, lruCost G D w ell lam J
        < ∑ J ∈ 𝒥.parts, lam J * (disassemblyCost G D w Q + ∑ u ∈ Q, ell u) :=
          Finset.sum_lt_sum_of_nonempty hparts_ne hterm_lt
      _ = (∑ J ∈ 𝒥.parts, lam J) * (disassemblyCost G D w Q + ∑ u ∈ Q, ell u) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ lam Q * (disassemblyCost G D w Q + ∑ u ∈ Q, ell u) :=
          mul_le_mul_of_nonneg_right hlam_sum hpos_rhs
      _ = lruCost G D w ell lam Q := rfl
  let y : Finset V → ℝ := fun R ↦
    if R = Q then 0 else x R + if R ∈ 𝒥.parts then x Q else 0
  have hQ_notJ : Q ∉ 𝒥.parts := by
    intro hQJ
    obtain ⟨J₁, hJ₁, J₂, hJ₂, h12⟩ := Finset.one_lt_card.mp hcard_gt
    let K : Finset V := if Q = J₁ then J₂ else J₁
    have hK_mem : K ∈ 𝒥.parts := by by_cases h : Q = J₁ <;> simp [K, h, hJ₁, hJ₂]
    have hKQ : K ≠ Q := by
      by_cases h : Q = J₁
      · simp only [K, h, ↓reduceIte]; exact h12.symm
      · simp only [K, h, ↓reduceIte]; exact Ne.symm h
    obtain ⟨v₂, hv₂⟩ := Finset.nonempty_iff_ne_empty.mpr (𝒥.ne_bot hK_mem)
    exact Finset.disjoint_left.mp (𝒥.disjoint hK_mem hQJ hKQ) hv₂ (𝒥.le hK_mem hv₂)
  have hsub_erase : 𝒥.parts ⊆ Finset.univ.erase Q := fun J hJ ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hQ_notJ (heq ▸ hJ), Finset.mem_univ J⟩
  have hy_part (v : V) : ∑ R : Finset V, (if v ∈ R then y R else 0) = 1 := by
    have hx_part := hopt.1.1 v
    have hsplit_y :
        ∑ R : Finset V, (if v ∈ R then y R else 0) =
          (∑ R ∈ Finset.univ.erase Q, if v ∈ R then x R else 0) +
            ∑ R ∈ 𝒥.parts, if v ∈ R then x Q else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Q)]
      have hyQ : (if v ∈ Q then y Q else 0) = 0 := by simp [y]
      rw [hyQ, zero_add]
      have hsum_add :
          ∑ R ∈ Finset.univ.erase Q, (if v ∈ R then y R else 0) =
            (∑ R ∈ Finset.univ.erase Q, if v ∈ R then x R else 0) +
              ∑ R ∈ Finset.univ.erase Q,
                if R ∈ 𝒥.parts then (if v ∈ R then x Q else 0) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun R hR ↦ ?_
        have hRQ : R ≠ Q := (Finset.mem_erase.mp hR).1
        have hyR : y R = x R + if R ∈ 𝒥.parts then x Q else 0 := by simp [y, hRQ]
        rw [hyR]; split_ifs <;> ring
      rw [hsum_add]; congr 1
      have hsub_J := Finset.sum_subset (s₁ := 𝒥.parts) (s₂ := Finset.univ.erase Q)
        (f := fun R ↦ if R ∈ 𝒥.parts then (if v ∈ R then x Q else 0) else 0)
        hsub_erase (fun R _ hnot ↦ by simp [hnot])
      rw [← hsub_J]
      exact Finset.sum_congr rfl fun J hJ ↦ by simp [hJ]
    have hJ_sum : (∑ R ∈ 𝒥.parts, if v ∈ R then x Q else 0) = if v ∈ Q then x Q else 0 := by
      by_cases hvQ : v ∈ Q
      · obtain ⟨J₀, hJ₀, hvJ₀⟩ := 𝒥.exists_mem hvQ
        rw [Finset.sum_eq_single J₀]
        · simp [hvQ, hvJ₀]
        · intro J hJ hne
          have hvnot : v ∉ J := Finset.disjoint_left.mp (𝒥.disjoint hJ₀ hJ hne.symm) hvJ₀
          simp [hvnot]
        · intro hnot; exact False.elim (hnot hJ₀)
      · rw [Finset.sum_eq_zero]
        · simp [hvQ]
        · intro J hJ
          have hvnot : v ∉ J := fun hvJ ↦ hvQ (𝒥.le hJ hvJ)
          simp [hvnot]
    rw [hsplit_y, hJ_sum]
    have hx_erase := Finset.add_sum_erase Finset.univ (fun R ↦ if v ∈ R then x R else 0)
      (Finset.mem_univ Q)
    linarith
  have hy_nonneg (R : Finset V) : 0 ≤ y R := by
    dsimp only [y]
    split_ifs with h1 h2
    · exact le_rfl
    · exact add_nonneg (hopt.1.2 R).1 hQ_pos.le
    · simpa using (hopt.1.2 R).1
  have hy_feas : IsLPMFeasible y := by
    refine ⟨hy_part, fun R ↦ ⟨hy_nonneg R, ?_⟩⟩
    by_cases hR0 : R = ∅
    · subst hR0
      have h0_notJ : (∅ : Finset V) ∉ 𝒥.parts := 𝒥.bot_notMem
      dsimp only [y]
      split_ifs with h1
      · norm_num
      · simpa [h0_notJ] using (hopt.1.2 ∅).2
    · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hR0
      have hle_sum : y R ≤ ∑ T : Finset V, if v ∈ T then y T else 0 := by
        have hvR : y R = if v ∈ R then y R else 0 := by simp [hv]
        rw [hvR]
        exact Finset.single_le_sum (f := fun T ↦ if v ∈ T then y T else 0)
          (fun T _ ↦ by split_ifs <;> [exact hy_nonneg T; exact le_rfl])
          (Finset.mem_univ R)
      linarith [hy_part v]
  have hy_lt : lpmObj G D w ell lam y < lpmObj G D w ell lam x := by
    simp only [lpmObj_def]
    rw [← Finset.add_sum_erase _ (fun R ↦ lruCost G D w ell lam R * y R) (Finset.mem_univ Q),
      ← Finset.add_sum_erase _ (fun R ↦ lruCost G D w ell lam R * x R) (Finset.mem_univ Q)]
    have hyQ0 : lruCost G D w ell lam Q * y Q = 0 := by simp [y]
    rw [hyQ0, zero_add]
    have hexp :
        ∑ R ∈ Finset.univ.erase Q, lruCost G D w ell lam R * y R =
          (∑ R ∈ Finset.univ.erase Q, lruCost G D w ell lam R * x R) +
            (∑ J ∈ 𝒥.parts, lruCost G D w ell lam J) * x Q := by
      have hsum_add :
          ∑ R ∈ Finset.univ.erase Q, lruCost G D w ell lam R * y R =
            (∑ R ∈ Finset.univ.erase Q, lruCost G D w ell lam R * x R) +
              ∑ R ∈ Finset.univ.erase Q,
                if R ∈ 𝒥.parts then lruCost G D w ell lam R * x Q else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun R hR ↦ ?_
        have hRQ : R ≠ Q := (Finset.mem_erase.mp hR).1
        have hyR : y R = x R + if R ∈ 𝒥.parts then x Q else 0 := by simp [y, hRQ]
        rw [hyR]; split_ifs <;> ring
      rw [hsum_add]; congr 1
      have hsub_J := Finset.sum_subset (s₁ := 𝒥.parts) (s₂ := Finset.univ.erase Q)
        (f := fun R ↦ if R ∈ 𝒥.parts then lruCost G D w ell lam R * x Q else 0)
        hsub_erase (fun R _ hnot ↦ by simp [hnot])
      rw [← hsub_J, Finset.sum_mul]
      exact Finset.sum_congr rfl fun J hJ ↦ by simp [hJ]
    rw [hexp]
    have hmul_lt : (∑ J ∈ 𝒥.parts, lruCost G D w ell lam J) * x Q <
        lruCost G D w ell lam Q * x Q := mul_lt_mul_of_pos_right hsum_lt hQ_pos
    linarith
  exact not_lt_of_ge (hopt.2 y hy_feas) hy_lt

private lemma indepCols_of_lpm_extreme {x : Finset V → ℝ}
    (hx : x ∈ Set.extremePoints ℝ {y : Finset V → ℝ | IsLPMFeasible y})
    {F : Finset (Finset V)} (hFS : F ⊆ (lpmSupport x).erase ∅)
    (α : Finset V → ℝ) (hsum : ∀ v : V, (∑ Q ∈ F, if v ∈ Q then α Q else 0) = 0) :
    ∀ Q ∈ F, α Q = 0 := by
  classical
  intro Q₀ hQ₀F
  by_contra hnz
  let S := (lpmSupport x).erase ∅
  let c : S → ℝ := fun q ↦ if q.1 ∈ F then α q.1 else 0
  have hcx (v : V) : ∑ q : S, c q * (if v ∈ q.1 then (1 : ℝ) else 0) = 0 := by
    have h1 : ∑ q : S, c q * (if v ∈ q.1 then (1 : ℝ) else 0) =
        ∑ Q ∈ S, (if Q ∈ F then α Q else 0) * (if v ∈ Q then (1 : ℝ) else 0) := by
      simpa [c] using (Finset.sum_attach S fun Q ↦
        (if Q ∈ F then α Q else 0) * (if v ∈ Q then (1 : ℝ) else 0))
    rw [h1]
    have hsub := Finset.sum_subset hFS
      (f := fun Q ↦ (if Q ∈ F then α Q else 0) * (if v ∈ Q then (1 : ℝ) else 0))
      (fun Q _ hQF ↦ by simp [hQF])
    rw [← hsub]
    refine (Finset.sum_congr rfl fun Q hQ ↦ ?_).trans (hsum v)
    by_cases hvQ : v ∈ Q <;> simp only [hQ, hvQ, ↓reduceIte, mul_one, mul_zero]
  let j0 : S := ⟨Q₀, hFS hQ₀F⟩
  have hj0 : c j0 ≠ 0 := by simpa [c, j0, hQ₀F] using hnz
  let abs_nz := Finset.univ.filter fun q : S ↦ c q ≠ 0
  have hne_nz : abs_nz.Nonempty := ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩
  let ε : ℝ := (abs_nz.image fun q ↦ x q.1 / |c q|).min' (hne_nz.image _)
  have hε_pos : 0 < ε := by
    rw [Finset.lt_min'_iff]
    rintro _ hmem
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hmem
    have hxq : 0 < x q.1 := mem_lpmSupport_iff.mp (Finset.mem_erase.mp q.2).2
    have hcq : 0 < |c q| := abs_pos.mpr (Finset.mem_filter.mp hq).2
    exact div_pos hxq hcq
  let Z_S := (lruIncidenceMatrix V).submatrix id (Subtype.val : S → Finset V)
  let xS : S → ℝ := fun q ↦ x q.1
  have hxS := mem_extremePoints_submatrix_setPartitionPolyhedron hx
  have pert_in (s : ℝ) (hs : |s| ≤ ε) :
      (fun q ↦ xS q + s * c q) ∈ Z_S.setPartitionPolyhedron := by
    rw [Matrix.mem_setPartitionPolyhedron_iff]
    refine ⟨fun q ↦ ?_, funext fun v ↦ ?_⟩
    · by_cases hcq : c q = 0
      · simp [hcq, xS, (hx.1.2 q.1).1]
      · have hε_le : ε ≤ x q.1 / |c q| := Finset.min'_le _ _
          (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcq⟩, rfl⟩)
        have hmul : |s| * |c q| ≤ x q.1 :=
          (mul_le_mul_of_nonneg_right hs (abs_nonneg (c q))).trans
            ((le_div_iff₀ (abs_pos.mpr hcq)).mp hε_le)
        have hneg : -(s * c q) ≤ |s| * |c q| := by rw [← abs_mul]; exact neg_le_abs _
        dsimp only [xS]; linarith
    · have hxv := congrFun (Matrix.mem_setPartitionPolyhedron_iff.mp hxS.1).2 v
      simp only [xS, Z_S, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Matrix.submatrix_apply, id_eq, lruIncidenceMatrix_apply, Pi.one_apply] at hxv ⊢
      have hexp : ∑ q : S, ((if v ∈ q.1 then (1 : ℤ) else 0 : ℤ) : ℝ) * (x q.1 + s * c q) =
          (∑ q : S, ((if v ∈ q.1 then (1 : ℤ) else 0 : ℤ) : ℝ) * x q.1) +
            s * ∑ q : S, c q * (if v ∈ q.1 then (1 : ℝ) else 0) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        split_ifs <;> simp [mul_comm]
      rw [hexp, hxv, hcx v, mul_zero, add_zero]
  let yS : S → ℝ := fun q ↦ xS q + ε * c q
  let zS : S → ℝ := fun q ↦ xS q - ε * c q
  have hyS_in : yS ∈ Z_S.setPartitionPolyhedron := pert_in ε (by rw [abs_of_pos hε_pos])
  have hzS_in : zS ∈ Z_S.setPartitionPolyhedron := by
    simpa [zS, sub_eq_add_neg] using pert_in (-ε) (by rw [abs_neg, abs_of_pos hε_pos])
  have hmid : (1 / 2 : ℝ) • yS + (1 / 2 : ℝ) • zS = xS := by
    ext q; simp only [yS, zS, xS, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hy_eq : yS = xS :=
    hxS.2 hyS_in hzS_in ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, hmid⟩
  have h0 := congrFun hy_eq j0
  simp only [yS, xS] at h0
  have hmul0 : ε * c j0 = 0 := by linarith
  rcases mul_eq_zero.mp hmul0 with he0 | hcj0
  · exact hε_pos.ne' he0
  · exact hj0 hcj0

omit [Fintype V] [DecidableEq V] in
private lemma exists_adj_le_one_of_isAcyclic {T : SimpleGraph V} (hAcyc : T.IsAcyclic)
    {W : Finset V} (hW : W.Nonempty) :
    ∃ v₀ ∈ W, (∀ y ∈ W, ¬ T.Adj v₀ y) ∨
      ∃ u₀ ∈ W, T.Adj v₀ u₀ ∧ ∀ y ∈ W, T.Adj v₀ y → y = u₀ := by
  classical
  let H : SimpleGraph W := T.induce (W : Set V)
  have : Nonempty W := hW.to_subtype
  have hHAcyc : H.IsAcyclic := hAcyc.induce (W : Set V)
  have hcard_e := hHAcyc.ncard_edgeSet_add_one_le_card
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hcard_e
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hex : ∃ v : W, H.degree v ≤ 1 := by
    by_contra hall; push Not at hall
    have h2 : ∑ _v : W, 2 ≤ ∑ v : W, H.degree v := Finset.sum_le_sum fun v _ ↦ hall v
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hsum] at h2
    omega
  obtain ⟨v₀, hv₀_deg⟩ := hex
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv₀_deg with h0 | h1
  · refine ⟨v₀.1, v₀.2, Or.inl fun y hy hadj ↦ ?_⟩
    have hmem : (⟨y, hy⟩ : W) ∈ H.neighborFinset v₀ :=
      (H.mem_neighborFinset v₀ (⟨y, hy⟩ : W)).mpr hadj
    rw [SimpleGraph.degree, Finset.card_eq_zero] at h0
    rw [h0] at hmem
    exact Finset.notMem_empty _ hmem
  · obtain ⟨u₀, hadj, huniq⟩ := H.degree_eq_one_iff_existsUnique_adj.mp h1
    refine ⟨v₀.1, v₀.2, Or.inr ⟨u₀.1, u₀.2, hadj, fun y hy hadjy ↦ ?_⟩⟩
    exact congrArg Subtype.val (huniq ⟨y, hy⟩ hadjy)

omit [Fintype V] in
private lemma connected_induce_erase_of_unique_neighbor {T : SimpleGraph V} {W Q : Finset V}
    (hQW : Q ⊆ W) {v₀ u₀ : V} (hv₀Q : v₀ ∈ Q) (hQ_ne : Q ≠ {v₀})
    (hu_uniq : ∀ y ∈ W, T.Adj v₀ y → y = u₀) (hconn : (T.induce (Q : Set V)).Connected) :
    u₀ ∈ Q ∧ (T.induce ((Q.erase v₀) : Set V)).Connected := by
  have hex_ne : ∃ z ∈ Q, z ≠ v₀ := by
    by_contra hno; push Not at hno
    exact hQ_ne (Finset.eq_singleton_iff_unique_mem.mpr ⟨hv₀Q, hno⟩)
  obtain ⟨z, hzQ, hzv₀⟩ := hex_ne
  obtain ⟨p₀⟩ := hconn.preconnected ⟨v₀, hv₀Q⟩ ⟨z, hzQ⟩
  have ⟨hu₀Q, hadj_v₀u₀⟩ : u₀ ∈ Q ∧ T.Adj v₀ u₀ := by
    cases p₀ with
    | nil => exact False.elim (hzv₀ rfl)
    | @cons _ w _ hadj _ =>
      have hw_eq : w.1 = u₀ := hu_uniq w.1 (hQW w.2) hadj
      exact ⟨hw_eq ▸ w.2, hw_eq ▸ hadj⟩
  have hu₀_erase : u₀ ∈ Q.erase v₀ := Finset.mem_erase.mpr ⟨hadj_v₀u₀.ne.symm, hu₀Q⟩
  refine ⟨hu₀Q, { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, nonempty := ⟨⟨u₀, hu₀_erase⟩⟩ }⟩
  have haQ : a ∈ Q := (Finset.mem_erase.mp ha).2
  have hbQ : b ∈ Q := (Finset.mem_erase.mp hb).2
  have ha_ne : a ≠ v₀ := (Finset.mem_erase.mp ha).1
  have hb_ne : b ≠ v₀ := (Finset.mem_erase.mp hb).1
  obtain ⟨q₀⟩ := hconn.preconnected ⟨a, haQ⟩ ⟨b, hbQ⟩
  suffices hwalk : ∀ (k : ℕ) {x y : {v : V // v ∈ Q}} (q : (T.induce (Q : Set V)).Walk x y),
      q.length = k → (hx : x.1 ≠ v₀) → (hy : y.1 ≠ v₀) →
        (T.induce ((Q.erase v₀) : Set V)).Reachable
          ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩ ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩ from
    hwalk q₀.length q₀ rfl ha_ne hb_ne
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x y q hlen hx hy
    cases q with
    | nil => exact .rfl
    | @cons _ w _ h1 rest =>
      cases rest with
      | nil => exact SimpleGraph.Adj.reachable h1
      | @cons _ t _ h2 rest2 =>
        by_cases hw : w.1 = v₀
        · have hx_eq : x.1 = u₀ := hu_uniq x.1 (hQW x.2) (hw ▸ h1.symm)
          have ht_eq : t.1 = u₀ := hu_uniq t.1 (hQW t.2) (hw ▸ h2)
          have hxt : x = t := Subtype.ext (hx_eq.trans ht_eq.symm)
          have hlen2 : rest2.length < k := by rw [← hlen]; simp
          have hr := ih rest2.length hlen2 rest2 rfl (hxt ▸ hx) hy
          simpa [hxt] using hr
        · have hstep : (T.induce ((Q.erase v₀) : Set V)).Adj
              ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
              ⟨w.1, Finset.mem_erase.mpr ⟨hw, w.2⟩⟩ := h1
          have hlen1 : (SimpleGraph.Walk.cons h2 rest2).length < k := by rw [← hlen]; simp
          exact hstep.reachable.trans (ih _ hlen1 (SimpleGraph.Walk.cons h2 rest2) rfl hw hy)

omit [Fintype V] in
private lemma no_strict_fractional_partition_of_acyclic {T : SimpleGraph V} (hAcyc : T.IsAcyclic) :
    ∀ (k : ℕ) {W : Finset V} {F : Finset (Finset V)} {c : Finset V → ℝ},
      W.card = k → F.Nonempty →
      (∀ Q ∈ F, Q.Nonempty ∧ Q ⊆ W ∧ (T.induce (Q : Set V)).Connected) →
      (∀ Q ∈ F, 0 < c Q ∧ c Q < 1) →
      (∀ w ∈ W, (∑ Q ∈ F, if w ∈ Q then c Q else 0) = 1) →
      (∀ α : Finset V → ℝ,
        (∀ v : V, (∑ Q ∈ F, if v ∈ Q then α Q else 0) = 0) → ∀ Q ∈ F, α Q = 0) →
      False := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W F c hcard hF_ne hF_conn hc_01 hrow hli
    obtain ⟨Q_init, hQ_init⟩ := hF_ne
    have hW_ne : W.Nonempty := (hF_conn Q_init hQ_init).1.mono (hF_conn Q_init hQ_init).2.1
    obtain ⟨v₀, hv₀W, hdeg⟩ := exists_adj_le_one_of_isAcyclic hAcyc hW_ne
    let Fv₀ := F.filter fun Q ↦ v₀ ∈ Q
    have hsum_Fv₀ : ∑ Q ∈ Fv₀, c Q = 1 := by
      rw [← hrow v₀ hv₀W]
      simp [Fv₀, Finset.sum_filter]
    have htwo_Fv₀ : 1 < Fv₀.card := by
      by_contra hle1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (not_lt.mp hle1) with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsum_Fv₀
        norm_num at hsum_Fv₀
      · obtain ⟨Q₁, hQ₁⟩ := Finset.card_eq_one.mp h1
        have hQ₁F : Q₁ ∈ F := (Finset.mem_filter.mp (hQ₁ ▸ Finset.mem_singleton_self Q₁)).1
        rw [hQ₁, Finset.sum_singleton] at hsum_Fv₀
        linarith [(hc_01 Q₁ hQ₁F).2]
    obtain ⟨Qa, hQa, Qb, hQb, hQab⟩ := Finset.one_lt_card.mp htwo_Fv₀
    rcases hdeg with hiso | ⟨u₀, hu₀W, hadj_vu, hu_uniq⟩
    · have eq_sing {Q : Finset V} (hQ : Q ∈ Fv₀) : Q = {v₀} := by
        obtain ⟨hQF, hvQ⟩ := Finset.mem_filter.mp hQ
        obtain ⟨-, hQW, hQc⟩ := hF_conn Q hQF
        refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hvQ, fun y hyQ ↦ ?_⟩
        by_contra hyv
        obtain ⟨p⟩ := hQc.preconnected ⟨v₀, hvQ⟩ ⟨y, hyQ⟩
        cases p with
        | nil => exact hyv rfl
        | @cons _ w _ hadj _ => exact hiso w.1 (hQW w.2) hadj
      exact hQab ((eq_sing hQa).trans (eq_sing hQb).symm)
    · have hu₀_ne_v₀ : u₀ ≠ v₀ := hadj_vu.ne.symm
      have hv_imp_u {Q : Finset V} (hQF : Q ∈ F) (hQ_ne : Q ≠ {v₀}) (hvQ : v₀ ∈ Q) :
          u₀ ∈ Q ∧ (T.induce ((Q.erase v₀) : Set V)).Connected :=
        connected_induce_erase_of_unique_neighbor (hF_conn Q hQF).2.1 hvQ hQ_ne hu_uniq
          (hF_conn Q hQF).2.2
      have hsing_balance :
          (if ({v₀} : Finset V) ∈ F then c {v₀} else 0) =
            ∑ Q ∈ F, if v₀ ∉ Q ∧ u₀ ∈ Q then c Q else 0 := by
        have hv_eq := hrow v₀ hv₀W
        have hu_eq := hrow u₀ hu₀W
        have hdiff : ∑ Q ∈ F, ((if v₀ ∈ Q then c Q else 0) - (if u₀ ∈ Q then c Q else 0)) = 0 := by
          rw [Finset.sum_sub_distrib, hv_eq, hu_eq, sub_self]
        have hterm (Q : Finset V) (hQF : Q ∈ F) :
            (if v₀ ∈ Q then c Q else 0) - (if u₀ ∈ Q then c Q else 0) =
              (if Q = {v₀} then c Q else 0) - (if v₀ ∉ Q ∧ u₀ ∈ Q then c Q else 0) := by
          by_cases hQs : Q = {v₀}
          · subst hQs; simp [hu₀_ne_v₀]
          · by_cases hvQ : v₀ ∈ Q
            · have huQ : u₀ ∈ Q := (hv_imp_u hQF hQs hvQ).1
              simp [hQs, hvQ, huQ]
            · by_cases huQ : u₀ ∈ Q <;> simp [hQs, hvQ, huQ]
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib] at hdiff
        have hsing_sum : (∑ Q ∈ F, if Q = {v₀} then c Q else 0) =
            if ({v₀} : Finset V) ∈ F then c {v₀} else 0 := by
          by_cases hs : ({v₀} : Finset V) ∈ F
          · rw [Finset.sum_eq_single {v₀}]
            · simp [hs]
            · intro Q _ hne; simp [hne]
            · intro hnot; exact False.elim (hnot hs)
          · rw [Finset.sum_eq_zero]
            · simp [hs]
            · intro Q hQ; have hne : Q ≠ {v₀} := fun h ↦ hs (h ▸ hQ); simp [hne]
        rw [hsing_sum] at hdiff
        linarith
      let F' := F.erase {v₀}
      let φ : Finset V → Finset V := fun Q ↦ Q.erase v₀
      by_cases hinj : Set.InjOn φ (F' : Set (Finset V))
      · let F_red := F'.image φ
        let W' := W.erase v₀
        have hW'_card : W'.card < k := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hv₀W
        have hF'_ne : F'.Nonempty := by
          by_cases hQa_s : Qa = {v₀}
          · exact ⟨Qb, Finset.mem_erase.mpr ⟨fun h ↦ hQab (hQa_s.trans h.symm),
              (Finset.mem_filter.mp hQb).1⟩⟩
          · exact ⟨Qa, Finset.mem_erase.mpr ⟨hQa_s, (Finset.mem_filter.mp hQa).1⟩⟩
        have hFred_ne : F_red.Nonempty := hF'_ne.image φ
        have hFred_props : ∀ R ∈ F_red,
            R.Nonempty ∧ R ⊆ W' ∧ (T.induce (R : Set V)).Connected := by
          intro R hR
          obtain ⟨Q, hQF', rfl⟩ := Finset.mem_image.mp hR
          obtain ⟨hQs, hQF⟩ := Finset.mem_erase.mp hQF'
          obtain ⟨hQ_ne, hQW, hQc⟩ := hF_conn Q hQF
          have hsubW' : Q.erase v₀ ⊆ W' := fun x hx ↦
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hQW (Finset.mem_erase.mp hx).2⟩
          by_cases hvQ : v₀ ∈ Q
          · obtain ⟨huQ, hconn_er⟩ := hv_imp_u hQF hQs hvQ
            exact ⟨⟨u₀, Finset.mem_erase.mpr ⟨hu₀_ne_v₀, huQ⟩⟩, hsubW', hconn_er⟩
          · dsimp only [φ]
            rw [Finset.erase_eq_of_notMem hvQ] at hsubW' ⊢
            exact ⟨hQ_ne, hsubW', hQc⟩
        let invφ : Finset V → Finset V := fun R ↦
          if h : ∃ Q ∈ F', φ Q = R then Classical.choose h else ∅
        have hinv_spec {Q : Finset V} (hQF' : Q ∈ F') : invφ (φ Q) = Q := by
          have hex : ∃ Q' ∈ F', φ Q' = φ Q := ⟨Q, hQF', rfl⟩
          simp only [invφ, hex, ↓reduceDIte]
          exact hinj (Classical.choose_spec hex).1 hQF' (Classical.choose_spec hex).2
        let c' : Finset V → ℝ := fun R ↦ c (invφ R)
        have hc'_01 : ∀ R ∈ F_red, 0 < c' R ∧ c' R < 1 := by
          intro R hR
          obtain ⟨Q, hQF', rfl⟩ := Finset.mem_image.mp hR
          dsimp only [c']
          rw [hinv_spec hQF']
          exact hc_01 Q (Finset.mem_erase.mp hQF').2
        have hrow' : ∀ w ∈ W', (∑ R ∈ F_red, if w ∈ R then c' R else 0) = 1 := by
          intro w hw
          obtain ⟨hw_ne, hwW⟩ := Finset.mem_erase.mp hw
          rw [Finset.sum_image hinj]
          have h1 : (∑ Q ∈ F', if w ∈ φ Q then c' (φ Q) else 0) =
              ∑ Q ∈ F', if w ∈ Q then c Q else 0 := by
            refine Finset.sum_congr rfl fun Q hQF' ↦ ?_
            have hmem : w ∈ φ Q ↔ w ∈ Q := Finset.mem_erase.trans (and_iff_right hw_ne)
            dsimp only [c']
            rw [hinv_spec hQF']
            simp only [hmem]
          rw [h1, ← hrow w hwW]
          by_cases hs : ({v₀} : Finset V) ∈ F
          · have hws : (if w ∈ ({v₀} : Finset V) then c {v₀} else 0) = 0 := by simp [hw_ne]
            have hadd := Finset.add_sum_erase F (fun Q ↦ if w ∈ Q then c Q else 0) hs
            linarith
          · simp [F', Finset.erase_eq_of_notMem hs]
        have hli' : ∀ α : Finset V → ℝ,
            (∀ v : V, (∑ R ∈ F_red, if v ∈ R then α R else 0) = 0) →
            ∀ R ∈ F_red, α R = 0 := by
          intro α hα R hR
          obtain ⟨Q₀, hQ₀F', rfl⟩ := Finset.mem_image.mp hR
          let β : Finset V → ℝ := fun Q ↦
            if Q = {v₀} then -(∑ T ∈ F', if v₀ ∈ T then α (φ T) else 0) else α (φ Q)
          have hβ_F' (v : V) (hv : v ≠ v₀) :
              (∑ Q ∈ F', if v ∈ Q then β Q else 0) = 0 := by
            have h1 : (∑ Q ∈ F', if v ∈ Q then β Q else 0) =
                ∑ Q ∈ F', if v ∈ φ Q then α (φ Q) else 0 := by
              refine Finset.sum_congr rfl fun Q hQF' ↦ ?_
              have hQs : Q ≠ {v₀} := (Finset.mem_erase.mp hQF').1
              have hmem : v ∈ Q ↔ v ∈ φ Q := (Finset.mem_erase.trans (and_iff_right hv)).symm
              simp [β, hQs, hmem]
            rw [h1, ← Finset.sum_image hinj (f := fun S ↦ if v ∈ S then α S else 0)]
            exact hα v
          have hβ_all (v : V) : (∑ Q ∈ F, if v ∈ Q then β Q else 0) = 0 := by
            by_cases hv : v = v₀
            · rw [hv]
              by_cases hs : ({v₀} : Finset V) ∈ F
              · rw [← Finset.add_sum_erase F _ hs]
                have htail : (∑ Q ∈ F', if v₀ ∈ Q then β Q else 0) =
                    ∑ Q ∈ F', if v₀ ∈ Q then α (φ Q) else 0 :=
                  Finset.sum_congr rfl fun Q hQF' ↦ by simp [β, (Finset.mem_erase.mp hQF').1]
                simp only [Finset.mem_singleton, ↓reduceIte, β]
                rw [htail]; ring
              · have hF'_eq : F' = F := Finset.erase_eq_of_notMem hs
                have hzero_rhs : (∑ Q ∈ F, if v₀ ∉ Q ∧ u₀ ∈ Q then c Q else 0) = 0 := by
                  simpa [hs] using hsing_balance.symm
                have hno_diff : ∀ Q ∈ F, v₀ ∈ Q ↔ u₀ ∈ Q := by
                  intro Q hQF
                  have hQs : Q ≠ {v₀} := fun h ↦ hs (h ▸ hQF)
                  refine ⟨fun hvQ ↦ (hv_imp_u hQF hQs hvQ).1, fun huQ ↦ ?_⟩
                  by_contra hvQ
                  have hnonneg : ∀ T ∈ F, 0 ≤ (if v₀ ∉ T ∧ u₀ ∈ T then c T else 0) :=
                    fun T hTF ↦ by split_ifs <;> [exact (hc_01 T hTF).1.le; exact le_rfl]
                  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero_rhs Q hQF
                  simp only [hvQ, not_false_eq_true, huQ, and_self, ↓reduceIte] at hterm0
                  exact (hc_01 Q hQF).1.ne' hterm0
                rw [← hF'_eq]
                refine (Finset.sum_congr rfl fun Q hQF' ↦ ?_).trans (hβ_F' u₀ hu₀_ne_v₀)
                simp only [hno_diff Q (Finset.mem_erase.mp hQF').2]
            · by_cases hs : ({v₀} : Finset V) ∈ F
              · rw [← Finset.add_sum_erase F _ hs]
                have hvs : (if v ∈ ({v₀} : Finset V) then β {v₀} else 0) = 0 := by simp [hv]
                rw [hvs, zero_add]
                exact hβ_F' v hv
              · rw [← Finset.erase_eq_of_notMem hs]
                exact hβ_F' v hv
          have hβ0 := hli β hβ_all Q₀ (Finset.mem_erase.mp hQ₀F').2
          simpa [β, (Finset.mem_erase.mp hQ₀F').1] using hβ0
        exact ih W'.card hW'_card rfl hFred_ne hFred_props hc'_01 hrow' hli'
      · simp only [Set.InjOn, Finset.mem_coe, not_forall] at hinj
        obtain ⟨A, hAF', B, hBF', hφ_eq, hAB⟩ := hinj
        have hsplit : (v₀ ∉ A ∧ v₀ ∈ B ∧ B = insert v₀ A) ∨
            (v₀ ∉ B ∧ v₀ ∈ A ∧ A = insert v₀ B) := by
          by_cases hvA : v₀ ∈ A
          · by_cases hvB : v₀ ∈ B
            · exfalso; apply hAB
              rw [← Finset.insert_erase hvA, ← Finset.insert_erase hvB]
              exact congrArg (insert v₀) hφ_eq
            · refine Or.inr ⟨hvB, hvA, ?_⟩
              have hb_er : B.erase v₀ = B := Finset.erase_eq_of_notMem hvB
              rw [← Finset.insert_erase hvA]
              exact congrArg (insert v₀) (hφ_eq.trans hb_er)
          · by_cases hvB : v₀ ∈ B
            · refine Or.inl ⟨hvA, hvB, ?_⟩
              have ha_er : A.erase v₀ = A := Finset.erase_eq_of_notMem hvA
              rw [← Finset.insert_erase hvB]
              exact congrArg (insert v₀) (hφ_eq.symm.trans ha_er)
            · exfalso; apply hAB
              have ha_er : A.erase v₀ = A := Finset.erase_eq_of_notMem hvA
              have hb_er : B.erase v₀ = B := Finset.erase_eq_of_notMem hvB
              exact ha_er.symm.trans (hφ_eq.trans hb_er)
        obtain ⟨Q₁, hQ₁F', hvQ₁, hv_ins, hinsF'⟩ :
            ∃ Q₁ ∈ F', v₀ ∉ Q₁ ∧ v₀ ∈ insert v₀ Q₁ ∧ insert v₀ Q₁ ∈ F' := by
          rcases hsplit with ⟨hvA, _, rfl⟩ | ⟨hvB, _, rfl⟩
          · exact ⟨A, hAF', hvA, Finset.mem_insert_self _ _, hBF'⟩
          · exact ⟨B, hBF', hvB, Finset.mem_insert_self _ _, hAF'⟩
        obtain ⟨hQ₁s, hQ₁F⟩ := Finset.mem_erase.mp hQ₁F'
        obtain ⟨hins_s, hinsF⟩ := Finset.mem_erase.mp hinsF'
        have huQ₁ : u₀ ∈ Q₁ := by
          have hu_ins : u₀ ∈ insert v₀ Q₁ := (hv_imp_u hinsF hins_s hv_ins).1
          exact (Finset.mem_insert.mp hu_ins).resolve_left hu₀_ne_v₀
        have hs_mem : ({v₀} : Finset V) ∈ F := by
          by_contra hs_not
          have hzero_rhs : (∑ Q ∈ F, if v₀ ∉ Q ∧ u₀ ∈ Q then c Q else 0) = 0 := by
            simpa [hs_not] using hsing_balance.symm
          have hnonneg : ∀ T ∈ F, 0 ≤ (if v₀ ∉ T ∧ u₀ ∈ T then c T else 0) :=
            fun T hTF ↦ by split_ifs <;> [exact (hc_01 T hTF).1.le; exact le_rfl]
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero_rhs Q₁ hQ₁F
          simp only [hvQ₁, not_false_eq_true, huQ₁, and_self, ↓reduceIte] at h0
          exact (hc_01 Q₁ hQ₁F).1.ne' h0
        have hne_12 : Q₁ ≠ insert v₀ Q₁ := fun h ↦ hvQ₁ (h ▸ Finset.mem_insert_self v₀ Q₁)
        let α : Finset V → ℝ := fun R ↦
          if R = {v₀} then 1 else if R = Q₁ then 1 else if R = insert v₀ Q₁ then -1 else 0
        have hα_sum (v : V) : (∑ Q ∈ F, if v ∈ Q then α Q else 0) = 0 := by
          let T3 : Finset (Finset V) := {{v₀}, Q₁, insert v₀ Q₁}
          have hT3_sub : T3 ⊆ F := by
            intro R hR
            rcases Finset.mem_insert.mp hR with rfl | hR
            · exact hs_mem
            · rcases Finset.mem_insert.mp hR with rfl | hR
              · exact hQ₁F
              · rw [Finset.mem_singleton.mp hR]; exact hinsF
          have hsub := Finset.sum_subset hT3_sub
            (f := fun Q ↦ if v ∈ Q then α Q else 0)
            (fun Q _ hQT3 ↦ by
              have h1 : Q ≠ {v₀} := fun h ↦ hQT3 (by simp [T3, h])
              have h2 : Q ≠ Q₁ := fun h ↦ hQT3 (by simp [T3, h])
              have h3 : Q ≠ insert v₀ Q₁ := fun h ↦ hQT3 (by simp [T3, h])
              simp [α, h1, h2, h3])
          rw [← hsub]
          simp only [T3]
          rw [Finset.sum_insert (by simp [hQ₁s.symm, hins_s.symm]),
            Finset.sum_insert (by simp [hne_12]), Finset.sum_singleton]
          dsimp only [α]
          simp only [↓reduceIte, hQ₁s, hins_s, hne_12.symm]
          by_cases hv : v = v₀
          · subst hv; simp [hvQ₁]
          · by_cases hv1 : v ∈ Q₁ <;> simp [hv, hv1]
        have h10 := hli α hα_sum {v₀} hs_mem
        simp [α] at h10

/-- **Theorem 4** (`\label{thm:integrality}`, `main4.tex:1017–1020`): Under the paper's model
hypotheses (`IsAdjacentEdgePrecedence G D`, `0 ≤ w e`, `0 < ell v`, and `IsFailureRateFn lam`),
every extreme optimal point `x` of the `LPM` polyhedron is `{0, 1}`-valued (`IsMasterFeasible x`).
-/
theorem isMasterFeasible_of_isLPMOptimal_extreme {G : SimpleGraph V}
    {D : Digraph G.edgeSet} (hadj : IsAdjacentEdgePrecedence G D) {w : G.edgeSet → ℝ}
    (hw : ∀ e, 0 ≤ w e) {ell : V → ℝ} (hell : ∀ v, 0 < ell v) {lam : Finset V → ℝ}
    (hlam : IsFailureRateFn lam) {x : Finset V → ℝ} (hopt : IsLPMOptimal G D w ell lam x)
    (hx : x ∈ Set.extremePoints ℝ {y : Finset V → ℝ | IsLPMFeasible y}) :
    IsMasterFeasible x := by
  classical
  by_cases hempty : IsEmpty V
  · have := hempty
    rw [isMasterFeasible_def]
    refine ⟨hx.1.1, fun Q ↦ ?_⟩
    have hQ0 : Q = ∅ := Subsingleton.elim Q ∅
    subst hQ0
    exact lpm_extreme_empty_zero_or_one hx
  · have : Nonempty V := not_isEmpty_iff.mp hempty
    obtain ⟨T, wT, hCT⟩ :=
      TauCeti.TerminalCut.exists_isCutTree (isSymmSubmodular_disassemblyCost hadj hw)
    rw [isMasterFeasible_def]
    refine ⟨hx.1.1, fun Q₀ ↦ ?_⟩
    by_cases hQ₀0 : Q₀ = ∅
    · subst hQ₀0; exact lpm_extreme_empty_zero_or_one hx
    · by_contra hfrac
      push Not at hfrac
      let S := (lpmSupport x).erase ∅
      let F := S.filter fun Q ↦ x Q < 1
      have hQ₀_pos : 0 < x Q₀ := lt_of_le_of_ne (hx.1.2 Q₀).1 hfrac.1.symm
      have hQ₀_lt1 : x Q₀ < 1 := lt_of_le_of_ne (hx.1.2 Q₀).2 hfrac.2
      have hQ₀F : Q₀ ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hQ₀0, mem_lpmSupport_iff.mpr hQ₀_pos⟩, hQ₀_lt1⟩
      let W := F.biUnion id
      have hFS : F ⊆ S := Finset.filter_subset _ S
      have hF_props : ∀ Q ∈ F,
          Q.Nonempty ∧ Q ⊆ W ∧ (T.induce (Q : Set V)).Connected := by
        intro Q hQF
        have hQS : Q ∈ S := hFS hQF
        obtain ⟨hQ_ne, hQ_supp⟩ := Finset.mem_erase.mp hQS
        exact ⟨Finset.nonempty_iff_ne_empty.mpr hQ_ne,
          fun v hv ↦ Finset.mem_biUnion.mpr ⟨Q, hQF, hv⟩,
          isConnected_cutTree_of_isLPMOptimal hadj hw hell hlam hCT hopt
            (Finset.nonempty_iff_ne_empty.mpr hQ_ne) (mem_lpmSupport_iff.mp hQ_supp)⟩
      have hc_01 : ∀ Q ∈ F, 0 < x Q ∧ x Q < 1 := fun Q hQF ↦
        ⟨mem_lpmSupport_iff.mp (Finset.mem_erase.mp (hFS hQF)).2, (Finset.mem_filter.mp hQF).2⟩
      have hrow_W : ∀ w ∈ W, (∑ Q ∈ F, if w ∈ Q then x Q else 0) = 1 := by
        intro w hw
        obtain ⟨Qw, hQwF, hww⟩ := Finset.mem_biUnion.mp hw
        dsimp only [id_eq] at hww
        have hxw_lt1 : x Qw < 1 := (hc_01 Qw hQwF).2
        rw [← hx.1.1 w]
        refine Finset.sum_subset (Finset.subset_univ F) fun R _ hRF ↦ ?_
        by_cases hR0 : R = ∅
        · subst hR0; simp
        · by_cases hwR : w ∈ R
          · by_cases hRS : R ∈ S
            · exfalso
              have hxR1 : x R = 1 := le_antisymm (hx.1.2 R).2
                (not_lt.mp fun hlt ↦ hRF (Finset.mem_filter.mpr ⟨hRS, hlt⟩))
              have hne_R : R ≠ Qw := fun heq ↦ by rw [heq] at hxR1; linarith
              have hpair : ({R, Qw} : Finset (Finset V)) ⊆ Finset.univ := Finset.subset_univ _
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair
                (f := fun T ↦ if w ∈ T then x T else 0)
                (fun T _ _ ↦ by split_ifs <;> [exact (hx.1.2 T).1; exact le_rfl])
              rw [Finset.sum_pair hne_R] at hle
              simp only [hwR, hww, ↓reduceIte, hxR1] at hle
              linarith [hx.1.1 w, (hc_01 Qw hQwF).1]
            · have hxR0 : x R = 0 := le_antisymm (not_lt.mp fun hp ↦
                hRS (Finset.mem_erase.mpr ⟨hR0, mem_lpmSupport_iff.mpr hp⟩)) (hx.1.2 R).1
              simp [hxR0]
          · simp [hwR]
      exact no_strict_fractional_partition_of_acyclic hCT.isTree.isAcyclic W.card rfl ⟨Q₀, hQ₀F⟩
        hF_props hc_01 hrow_W (indepCols_of_lpm_extreme hx hFS)

/-- Every extreme optimal point `x` of `LPM` is directly optimal for the integer master program `M`
(`IsMasterOptimal`). -/
theorem isMasterOptimal_of_isLPMOptimal_extreme {G : SimpleGraph V}
    {D : Digraph G.edgeSet} (hadj : IsAdjacentEdgePrecedence G D) {w : G.edgeSet → ℝ}
    (hw : ∀ e, 0 ≤ w e) {ell : V → ℝ} (hell : ∀ v, 0 < ell v) {lam : Finset V → ℝ}
    (hlam : IsFailureRateFn lam) {x : Finset V → ℝ} (hopt : IsLPMOptimal G D w ell lam x)
    (hx : x ∈ Set.extremePoints ℝ {y : Finset V → ℝ | IsLPMFeasible y}) :
    IsMasterOptimal G D w ell lam x :=
  isMasterOptimal_of_isLPMOptimal_of_isMasterFeasible hopt
    (isMasterFeasible_of_isLPMOptimal_extreme hadj hw hell hlam hopt hx)

end Integrality

end Papers.arxiv_2308_03388
