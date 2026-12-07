/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Yulle G. F. Borges,
   Rafael C. S. Schouery, "Fast Neighborhood Search Heuristics for the Colored Bin Packing
   Problem", arXiv:2310.04471 (v2), https://arxiv.org/abs/2310.04471. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04471.Vns
public import Papers.arxiv_2310_04471.MatheuristicGrasp

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Matheuristic (MH): VNS, Restricted KGG Relaxation, and GRASP

Formalization of Section 7 (`sn-article.tex:519-537`) of da Silva, Borges, and Schouery,
*Fast Neighborhood Search Heuristics for the Colored Bin Packing Problem* (`arXiv:2310.04471v2`),
verified under standard Lean axioms:

1. **Pattern pool and incumbent (`PatternPool`)**: maintains incumbent `best` (`F_best`) and valid
   pattern pool `pool` (`𝒫'`) initialized from `twoByTwoPacking` (`sn-article.tex:522`).
2. **Stage A (`mhStageALoop`, `mhStageA`)**: runs VNS from `P.best`, collecting bins of visited
   local optima into `P.pool` while monotonically improving `objH` (`sn-article.tex:524`).
3. **Stage B (`IsRestrictedKggRelaxSol`)**: restricted KGG linear relaxation on `𝒫' ⊆ 𝒫`,
   embedding into `IsKggRelaxSol`, `L₁` lower bound, and optimality sandwich (`sn-article.tex:526`).
4. **Partial VND and Stage C (`partialBinsToPacking`, `liftPacking`, `partialVndPacking`,
   `graspRestart`, `mhStageC`)**: partial VND on the unpacked sub-instance and lifting back
   (`sn-article.tex:528-536`).
5. **Outer MH loop (`mhLoop`, `mhAlg`)**: alternates Stages A, B, and C until `L₁` or budget
   exhaustion, plus non-vacuity witnesses on `fin3Inst`.
-/

public section

namespace Papers.arxiv_2310_04471

open Optimization

section PatternPoolSection

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Pattern pool and incumbent maintained across Stages A, B, and C (`sn-article.tex:522`). -/
structure PatternPool (inst : CBPPInstance ι κ) where
  /-- Current incumbent feasible CBPP packing (`F_best`). -/
  best : CBPPPacking inst
  /-- Accumulated subset of valid patterns (`𝒫'`). -/
  pool : Finset (Finset ι)
  /-- Every bin of the incumbent belongs to `pool`. -/
  best_sub : best.bins.toFinset ⊆ pool
  /-- Every pattern in `pool` is a valid pattern of `inst`. -/
  pool_valid : pool ⊆ inst.patternFinset

/-- Initialize `PatternPool` using `twoByTwoPacking inst` (`sn-article.tex:522`). -/
noncomputable def PatternPool.init (inst : CBPPInstance ι κ) : PatternPool inst :=
  let S₀ := twoByTwoPacking inst
  { best := S₀
    pool := S₀.bins.toFinset
    best_sub := Finset.Subset.rfl
    pool_valid := fun B hB ↦
      CBPPInstance.mem_patternFinset.mpr (S₀.valid B (List.mem_toFinset.mp hB)) }

/-- Definitional formula for `(PatternPool.init inst).best`. -/
@[simp]
theorem PatternPool.init_best (inst : CBPPInstance ι κ) :
    (PatternPool.init inst).best = twoByTwoPacking inst := by
  rw [PatternPool.init]

/-- Definitional formula for `(PatternPool.init inst).pool`. -/
@[simp]
theorem PatternPool.init_pool (inst : CBPPInstance ι κ) :
    (PatternPool.init inst).pool = (twoByTwoPacking inst).bins.toFinset := by
  rw [PatternPool.init]

/-- Insert all bins of a feasible packing `S` into `P.pool` and update `P.best` on `objH`
improvement. -/
noncomputable def PatternPool.insertPacking {inst : CBPPInstance ι κ}
    (P : PatternPool inst) (S : CBPPPacking inst) : PatternPool inst :=
  { best := by
      classical
      exact if objH inst S < objH inst P.best then S else P.best
    pool := P.pool ∪ S.bins.toFinset
    best_sub := by
      classical
      split_ifs
      · exact Finset.subset_union_right
      · exact P.best_sub.trans Finset.subset_union_left
    pool_valid := Finset.union_subset P.pool_valid fun B hB ↦
      CBPPInstance.mem_patternFinset.mpr (S.valid B (List.mem_toFinset.mp hB)) }

/-- Pool formula after `PatternPool.insertPacking`. -/
@[simp]
theorem PatternPool.insertPacking_pool {inst : CBPPInstance ι κ}
    (P : PatternPool inst) (S : CBPPPacking inst) :
    (P.insertPacking S).pool = P.pool ∪ S.bins.toFinset := by
  cases P
  rw [PatternPool.insertPacking]

/-- `PatternPool.insertPacking` monotonically grows the pattern pool. -/
theorem PatternPool.subset_insertPacking_pool {inst : CBPPInstance ι κ}
    (P : PatternPool inst) (S : CBPPPacking inst) :
    P.pool ⊆ (P.insertPacking S).pool := by
  rw [PatternPool.insertPacking_pool]
  exact Finset.subset_union_left

/-- `PatternPool.insertPacking` adds all bins of `S` into the pattern pool. -/
theorem PatternPool.bins_subset_insertPacking_pool {inst : CBPPInstance ι κ}
    (P : PatternPool inst) (S : CBPPPacking inst) :
    S.bins.toFinset ⊆ (P.insertPacking S).pool := by
  rw [PatternPool.insertPacking_pool]
  exact Finset.subset_union_right

/-- `PatternPool.insertPacking` never worsens `objH` relative to `P.best` or `S`. -/
theorem PatternPool.insertPacking_objH_le {inst : CBPPInstance ι κ}
    (P : PatternPool inst) (S : CBPPPacking inst) :
    objH inst (P.insertPacking S).best ≤ objH inst P.best ∧
      objH inst (P.insertPacking S).best ≤ objH inst S := by
  classical
  rw [PatternPool.insertPacking]
  dsimp only
  split_ifs with hlt
  · exact ⟨le_of_lt hlt, le_rfl⟩
  · exact ⟨le_rfl, le_of_not_gt hlt⟩

/-- `PatternPool.insertPacking` never increases the incumbent bin count. -/
theorem PatternPool.insertPacking_bins_length_le {inst : CBPPInstance ι κ}
    (P : PatternPool inst) (S : CBPPPacking inst) :
    (P.insertPacking S).best.bins.length ≤ P.best.bins.length :=
  length_le_of_objH_le (P.insertPacking_objH_le S).1

end PatternPoolSection

section StageA

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Stage A VNS loop (`sn-article.tex:524`): alternates VND and `shake`, inserting each reached
VND packing into `P.pool` and updating `P.best` whenever `objH` improves. -/
noncomputable def mhStageALoop (inst : CBPPInstance ι κ) (ops : List (NeighborhoodOp inst))
    (shake : CBPPPacking inst → CBPPPacking inst) :
    ℕ → ℕ → CBPPPacking inst → PatternPool inst → PatternPool inst
  | 0, _, S, P => P.insertPacking S
  | outerFuel + 1, innerFuel, S, P =>
    let P₁ := P.insertPacking S
    if P₁.best.bins.length = inst.l1Bound then P₁
    else
      let res := vndLoop inst ops innerFuel 0 S P₁.best
      let P₂ := (P₁.insertPacking res.current).insertPacking res.incumbent
      if res.hitLimit ∨ res.current.bins.length = inst.l1Bound then P₂
      else mhStageALoop inst ops shake outerFuel innerFuel (shake res.current) P₂

/-- Stage A entry point using `vnsNeighborhoods inst` from `P.best` (`sn-article.tex:524`). -/
noncomputable def mhStageA (inst : CBPPInstance ι κ)
    (shake : CBPPPacking inst → CBPPPacking inst)
    (outerFuel innerFuel : ℕ) (P : PatternPool inst) : PatternPool inst :=
  mhStageALoop inst (vnsNeighborhoods inst) shake outerFuel innerFuel P.best P

/-- `mhStageALoop` never worsens `objH` relative to `P.best` or `S`. -/
theorem mhStageALoop_objH_le (inst : CBPPInstance ι κ) (ops : List (NeighborhoodOp inst))
    (shake : CBPPPacking inst → CBPPPacking inst) :
    ∀ outerFuel innerFuel S P,
      objH inst (mhStageALoop inst ops shake outerFuel innerFuel S P).best ≤ objH inst P.best ∧
      objH inst (mhStageALoop inst ops shake outerFuel innerFuel S P).best ≤ objH inst S
  | 0, _, S, P => by
    rw [mhStageALoop]
    exact P.insertPacking_objH_le S
  | outerFuel + 1, innerFuel, S, P => by
    rw [mhStageALoop]
    dsimp only
    have h1 := P.insertPacking_objH_le S
    split_ifs with hl1 hstop
    · exact h1
    · have h2 := ((P.insertPacking S).insertPacking
        (vndLoop inst ops innerFuel 0 S (P.insertPacking S).best).current).insertPacking_objH_le
        (vndLoop inst ops innerFuel 0 S (P.insertPacking S).best).incumbent
      have h3 := (P.insertPacking S).insertPacking_objH_le
        (vndLoop inst ops innerFuel 0 S (P.insertPacking S).best).current
      exact ⟨le_trans h2.1 (le_trans h3.1 h1.1), le_trans h2.1 (le_trans h3.1 h1.2)⟩
    · have ih := (mhStageALoop_objH_le inst ops shake outerFuel innerFuel
        (shake (vndLoop inst ops innerFuel 0 S (P.insertPacking S).best).current)
        (((P.insertPacking S).insertPacking
          (vndLoop inst ops innerFuel 0 S (P.insertPacking S).best).current).insertPacking
          (vndLoop inst ops innerFuel 0 S (P.insertPacking S).best).incumbent)).1
      have h2 := ((P.insertPacking S).insertPacking
        (vndLoop inst ops innerFuel 0 S (P.insertPacking S).best).current).insertPacking_objH_le
        (vndLoop inst ops innerFuel 0 S (P.insertPacking S).best).incumbent
      have h3 := (P.insertPacking S).insertPacking_objH_le
        (vndLoop inst ops innerFuel 0 S (P.insertPacking S).best).current
      exact ⟨le_trans ih (le_trans h2.1 (le_trans h3.1 h1.1)),
        le_trans ih (le_trans h2.1 (le_trans h3.1 h1.2))⟩

/-- `mhStageALoop` monotonically grows the pattern pool. -/
theorem mhStageALoop_pool_subset (inst : CBPPInstance ι κ) (ops : List (NeighborhoodOp inst))
    (shake : CBPPPacking inst → CBPPPacking inst) :
    ∀ outerFuel innerFuel S P,
      P.pool ⊆ (mhStageALoop inst ops shake outerFuel innerFuel S P).pool
  | 0, _, S, P => by
    rw [mhStageALoop]
    exact P.subset_insertPacking_pool S
  | outerFuel + 1, innerFuel, S, P => by
    rw [mhStageALoop]
    dsimp only
    have h1 := P.subset_insertPacking_pool S
    let res := vndLoop inst ops innerFuel 0 S (P.insertPacking S).best
    have h2 := h1.trans ((P.insertPacking S).subset_insertPacking_pool res.current)
    have h3 := h2.trans (((P.insertPacking S).insertPacking res.current).subset_insertPacking_pool
      res.incumbent)
    split_ifs
    · exact h1
    · exact h3
    · exact h3.trans (mhStageALoop_pool_subset inst ops shake outerFuel innerFuel _ _)

/-- Stage A never worsens `objH` of the incumbent. -/
theorem mhStageA_objH_le (inst : CBPPInstance ι κ)
    (shake : CBPPPacking inst → CBPPPacking inst)
    (outerFuel innerFuel : ℕ) (P : PatternPool inst) :
    objH inst (mhStageA inst shake outerFuel innerFuel P).best ≤ objH inst P.best :=
  (mhStageALoop_objH_le inst (vnsNeighborhoods inst) shake outerFuel innerFuel P.best P).1

/-- Stage A monotonically preserves all patterns previously in `P.pool`. -/
theorem mhStageA_pool_subset (inst : CBPPInstance ι κ)
    (shake : CBPPPacking inst → CBPPPacking inst)
    (outerFuel innerFuel : ℕ) (P : PatternPool inst) :
    P.pool ⊆ (mhStageA inst shake outerFuel innerFuel P).pool :=
  mhStageALoop_pool_subset inst (vnsNeighborhoods inst) shake outerFuel innerFuel P.best P

/-- Stage A never increases the incumbent bin count. -/
theorem mhStageA_bins_length_le (inst : CBPPInstance ι κ)
    (shake : CBPPPacking inst → CBPPPacking inst)
    (outerFuel innerFuel : ℕ) (P : PatternPool inst) :
    (mhStageA inst shake outerFuel innerFuel P).best.bins.length ≤ P.best.bins.length :=
  length_le_of_objH_le (mhStageA_objH_le inst shake outerFuel innerFuel P)

end StageA

section StageB

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Feasibility predicate for the Stage B restricted KGG linear relaxation on `pool`
(`sn-article.tex:526`). -/
def IsRestrictedKggRelaxSol (_inst : CBPPInstance ι κ) (pool : Finset (Finset ι))
    (lam : Finset ι → ℝ) : Prop :=
  (∀ B ∉ pool, lam B = 0) ∧ (∀ B ∈ pool, 0 ≤ lam B) ∧
    ∀ i : ι, (∑ B ∈ pool with i ∈ B, lam B) = 1

/-- Unfolding characterization of `IsRestrictedKggRelaxSol`. -/
theorem isRestrictedKggRelaxSol_iff (_inst : CBPPInstance ι κ) (pool : Finset (Finset ι))
    (lam : Finset ι → ℝ) :
    IsRestrictedKggRelaxSol _inst pool lam ↔
      (∀ B ∉ pool, lam B = 0) ∧ (∀ B ∈ pool, 0 ≤ lam B) ∧
        ∀ i : ι, (∑ B ∈ pool with i ∈ B, lam B) = 1 :=
  Iff.rfl

/-- Any feasible packing whose bins belong to `pool` induces a feasible restricted KGG solution. -/
theorem toKggVec_isRestrictedKggRelaxSol {inst : CBPPInstance ι κ}
    {pool : Finset (Finset ι)} {S : CBPPPacking inst} (hS : S.bins.toFinset ⊆ pool) :
    IsRestrictedKggRelaxSol inst pool S.toKggVec := by
  refine ⟨fun B hB ↦ ?_, fun B _ ↦ ?_, fun i ↦ ?_⟩
  · rw [CBPPPacking.toKggVec_apply]
    exact ite_eq_right_iff.mpr fun hmem ↦ False.elim (hB (hS (List.mem_toFinset.mpr hmem)))
  · rw [CBPPPacking.toKggVec_apply]
    split_ifs <;> norm_num
  · have hbi : binOf S i ∈ pool.filter (fun B ↦ i ∈ B) :=
      Finset.mem_filter.mpr ⟨hS (List.mem_toFinset.mpr (binOf_mem_bins S i)), mem_binOf S i⟩
    rw [Finset.sum_eq_single (binOf S i)]
    · rw [CBPPPacking.toKggVec_apply,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (binOf_mem_bins S i))]
    · intro B hB hne
      rw [CBPPPacking.toKggVec_apply]
      refine ite_eq_right_iff.mpr fun hmem ↦ False.elim ?_
      exact hne (eq_binOf_of_mem hmem (Finset.mem_filter.mp hB).2)
    · intro hnot
      exact False.elim (hnot hbi)

/-- Every feasible restricted KGG solution on `pool ⊆ inst.patternFinset` is a feasible full KGG
linear relaxation solution. -/
theorem IsRestrictedKggRelaxSol.to_isKggRelaxSol {inst : CBPPInstance ι κ}
    {pool : Finset (Finset ι)} {lam : Finset ι → ℝ}
    (hpool : pool ⊆ inst.patternFinset) (hlam : IsRestrictedKggRelaxSol inst pool lam) :
    IsKggRelaxSol inst lam := by
  rw [isKggRelaxSol_iff]
  refine ⟨fun B _ ↦ ?_, fun i ↦ ?_⟩
  · by_cases hBp : B ∈ pool
    · exact hlam.2.1 B hBp
    · rw [hlam.1 B hBp]
  · have hsub : pool.filter (fun B ↦ i ∈ B) ⊆ inst.patternFinset.filter (fun B ↦ i ∈ B) :=
      Finset.filter_subset_filter _ hpool
    rw [← Finset.sum_subset hsub]
    · exact hlam.2.2 i
    · intro B hB hnot
      refine hlam.1 B fun hBp ↦ hnot ?_
      exact Finset.mem_filter.mpr ⟨hBp, (Finset.mem_filter.mp hB).2⟩

/-- For a restricted KGG solution on `pool ⊆ inst.patternFinset`, `kggObj` equals the sum over
`pool`. -/
theorem IsRestrictedKggRelaxSol.kggObj_eq_sum_pool {inst : CBPPInstance ι κ}
    {pool : Finset (Finset ι)} {lam : Finset ι → ℝ}
    (hpool : pool ⊆ inst.patternFinset) (hlam : IsRestrictedKggRelaxSol inst pool lam) :
    kggObj inst lam = ∑ B ∈ pool, lam B := by
  rw [kggObj_def]
  exact (Finset.sum_subset hpool fun B _ hB ↦ hlam.1 B hB).symm

/-- The continuous lower bound `L₁` never exceeds the rounded restricted KGG relaxation value. -/
theorem l1Bound_le_restrictedKggRelax {inst : CBPPInstance ι κ}
    {pool : Finset (Finset ι)} {lam : Finset ι → ℝ}
    (hpool : pool ⊆ inst.patternFinset) (hlam : IsRestrictedKggRelaxSol inst pool lam) :
    inst.l1Bound ≤ Nat.ceil (kggObj inst lam) :=
  l1Bound_le_kggRelax (hlam.to_isKggRelaxSol hpool)

/-- **Stage B Optimality Sandwich (`sn-article.tex:526`)**: an optimal solution `lamStar` of the
restricted KGG relaxation over `pool` containing `S.bins` satisfies
`L₁ ≤ ⌈kggObj lamStar⌉` and `kggObj lamStar ≤ |S|` and `⌈kggObj lamStar⌉ ≤ |S|`. -/
theorem restrictedKggRelax_opt_sandwich {inst : CBPPInstance ι κ}
    {pool : Finset (Finset ι)} {S : CBPPPacking inst} {lamStar : Finset ι → ℝ}
    (hpool : pool ⊆ inst.patternFinset) (hS : S.bins.toFinset ⊆ pool)
    (hstar : IsRestrictedKggRelaxSol inst pool lamStar)
    (hopt : ∀ lam, IsRestrictedKggRelaxSol inst pool lam →
      kggObj inst lamStar ≤ kggObj inst lam) :
    (inst.l1Bound : ℝ) ≤ (Nat.ceil (kggObj inst lamStar) : ℝ) ∧
      kggObj inst lamStar ≤ (S.bins.length : ℝ) ∧
      Nat.ceil (kggObj inst lamStar) ≤ S.bins.length := by
  have hl1 : inst.l1Bound ≤ Nat.ceil (kggObj inst lamStar) :=
    l1Bound_le_restrictedKggRelax hpool hstar
  have hle : kggObj inst lamStar ≤ (S.bins.length : ℝ) := by
    have hSsol := toKggVec_isRestrictedKggRelaxSol hS
    have h1 := hopt S.toKggVec hSsol
    rwa [S.toKggIntegralSol.2] at h1
  exact ⟨by exact_mod_cast hl1, hle, Nat.ceil_le.mpr hle⟩

end StageB

section PartialVndAndMhLoop

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Promote a partial packing covering all items (`Finset.univ \ partialCovered F_part = ∅`)
directly to a full `CBPPPacking inst`. -/
def partialBinsToPacking (inst : CBPPInstance ι κ) (F_part : List (Finset ι))
    (hpart : PartialBinsInv inst F_part)
    (hempty : Finset.univ \ partialCovered F_part = ∅) : CBPPPacking inst where
  bins := F_part
  nonempty := fun B hB ↦ (hpart.1 B hB).1
  pairwiseDisjoint := hpart.2
  cover := fun i ↦ by
    have hi : i ∈ partialCovered F_part := by
      by_contra hnot
      have hm : i ∈ Finset.univ \ partialCovered F_part :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩
      rw [hempty] at hm
      exact Finset.notMem_empty i hm
    exact mem_partialCovered.mp hi
  valid := fun B hB ↦ (hpart.1 B hB).2

/-- Lift a packing `T` of the unpacked sub-instance `subInstance inst rem` and append it to the
fixed GRASP partial bins `F_part`, producing a full feasible `CBPPPacking inst`
(`sn-article.tex:536`). -/
noncomputable def liftPacking (inst : CBPPInstance ι κ) (rem : Finset ι)
    (F_part : List (Finset ι)) (hpart : PartialBinsInv inst F_part)
    (hrem : rem = Finset.univ \ partialCovered F_part)
    (T : CBPPPacking (subInstance inst rem)) : CBPPPacking inst where
  bins := F_part ++ T.bins.map (Finset.map ⟨Subtype.val, Subtype.val_injective⟩)
  nonempty := fun B hB ↦ by
    rcases List.mem_append.mp hB with hF | hT
    · exact (hpart.1 B hF).1
    · rcases List.mem_map.mp hT with ⟨C, hC, rfl⟩
      exact (T.nonempty C hC).map
  pairwiseDisjoint := by
    rw [List.pairwise_append]
    refine ⟨hpart.2, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine T.pairwiseDisjoint.imp fun hdisj ↦ Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      rcases Finset.mem_map.mp hx1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨b, hb, hab⟩
      have heq : b = a := Subtype.ext hab
      exact Finset.disjoint_left.mp hdisj ha (heq ▸ hb)
    · intro A hA B hB
      rcases List.mem_map.mp hB with ⟨C, _, rfl⟩
      refine Finset.disjoint_left.mpr fun x hxA hxC ↦ ?_
      rcases Finset.mem_map.mp hxC with ⟨a, _, rfl⟩
      have hcov : a.1 ∈ partialCovered F_part := mem_partialCovered.mpr ⟨A, hA, hxA⟩
      have hremA : a.1 ∈ Finset.univ \ partialCovered F_part := hrem ▸ a.2
      exact (Finset.mem_sdiff.mp hremA).2 hcov
  cover := fun i ↦ by
    by_cases hcov : i ∈ partialCovered F_part
    · obtain ⟨B, hB, hiB⟩ := mem_partialCovered.mp hcov
      exact ⟨B, List.mem_append.mpr (Or.inl hB), hiB⟩
    · have hiRem : i ∈ rem := hrem.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hcov⟩
      obtain ⟨C, hC, hiC⟩ := T.cover ⟨i, hiRem⟩
      exact ⟨C.map ⟨Subtype.val, Subtype.val_injective⟩,
        List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨C, hC, rfl⟩)),
        Finset.mem_map.mpr ⟨⟨i, hiRem⟩, hiC, rfl⟩⟩
  valid := fun B hB ↦ by
    rcases List.mem_append.mp hB with hF | hT
    · exact (hpart.1 B hF).2
    · rcases List.mem_map.mp hT with ⟨C, hC, rfl⟩
      exact isPattern_map_val inst rem (T.valid C hC)

/-- Bin count of `liftPacking` equals `F_part.length + T.bins.length`. -/
@[simp]
theorem liftPacking_bins_length (inst : CBPPInstance ι κ) (rem : Finset ι)
    (F_part : List (Finset ι)) (hpart : PartialBinsInv inst F_part)
    (hrem : rem = Finset.univ \ partialCovered F_part)
    (T : CBPPPacking (subInstance inst rem)) :
    (liftPacking inst rem F_part hpart hrem T).bins.length = F_part.length + T.bins.length := by
  rw [liftPacking]
  simp

/-- Partial VND optimization (`sn-article.tex:536`): runs `vndLoop` with `vnsNeighborhoods` solely
on the remainder sub-instance packing `T`. -/
noncomputable def partialVndPacking (inst : CBPPInstance ι κ) (rem : Finset ι) (vndFuel : ℕ)
    (T : CBPPPacking (subInstance inst rem)) : CBPPPacking (subInstance inst rem) :=
  (vndLoop (subInstance inst rem) (vnsNeighborhoods (subInstance inst rem)) vndFuel 0 T T).incumbent

/-- Partial VND never worsens `objH` on the remainder sub-instance. -/
theorem partialVnd_objH_le (inst : CBPPInstance ι κ) (rem : Finset ι) (vndFuel : ℕ)
    (T : CBPPPacking (subInstance inst rem)) :
    objH (subInstance inst rem) (partialVndPacking inst rem vndFuel T) ≤
      objH (subInstance inst rem) T :=
  (vndLoop_objH_le (subInstance inst rem) (vnsNeighborhoods (subInstance inst rem))
    vndFuel 0 T T).2.1

/-- Partial VND never increases the total bin count after lifting back into `inst`. -/
theorem partialVnd_lift_bins_le (inst : CBPPInstance ι κ) (rem : Finset ι)
    (F_part : List (Finset ι)) (hpart : PartialBinsInv inst F_part)
    (hrem : rem = Finset.univ \ partialCovered F_part) (vndFuel : ℕ)
    (T : CBPPPacking (subInstance inst rem)) :
    (liftPacking inst rem F_part hpart hrem (partialVndPacking inst rem vndFuel T)).bins.length ≤
      (liftPacking inst rem F_part hpart hrem T).bins.length := by
  rw [liftPacking_bins_length, liftPacking_bins_length]
  exact Nat.add_le_add_left (length_le_of_objH_le (partialVnd_objH_le inst rem vndFuel T)) _

/-- One GRASP restart (`sn-article.tex:530-536`): builds partial bins via `graspBuild`, packs any
unpacked remainder with `randTwoByTwoPacking`, improves the remainder via `partialVndPacking`, and
lifts back to a full feasible `CBPPPacking inst`. -/
noncomputable def graspRestart (inst : CBPPInstance ι κ)
    (orderCands : List (Finset ι) → List (Finset ι))
    (pickTopMove : List (Sum ι (ι × ι)) → ℕ)
    (lam : Finset ι → ℝ) (α : ℝ) (vndFuel : ℕ) (pool : Finset (Finset ι)) :
    CBPPPacking inst :=
  let Sstar := graspSupport pool lam
  let F_part := graspBuild inst orderCands lam α [] Sstar
  let hpart : PartialBinsInv inst F_part :=
    graspBuild_inv inst orderCands lam α Sstar [] (partialBinsInv_nil inst)
  let rem := Finset.univ \ partialCovered F_part
  if hempty : rem = ∅ then
    partialBinsToPacking inst F_part hpart hempty
  else
    let pickSub :
        List (Sum {x : ι // x ∈ rem} ({x : ι // x ∈ rem} × {x : ι // x ∈ rem})) → ℕ :=
      fun top ↦ pickTopMove (top.map (Sum.map Subtype.val (Prod.map Subtype.val Subtype.val)))
    let T := randTwoByTwoPacking (subInstance inst rem) α pickSub
    let T' := partialVndPacking inst rem vndFuel T
    liftPacking inst rem F_part hpart rfl T'

/-- Stage C multi-restart GRASP loop (`sn-article.tex:528-536`), updating `PatternPool` after each
restart and stopping early if `inst.l1Bound` is reached. -/
noncomputable def mhStageC (inst : CBPPInstance ι κ)
    (orderCands : ℕ → List (Finset ι) → List (Finset ι))
    (pickTopMove : ℕ → List (Sum ι (ι × ι)) → ℕ)
    (lam : Finset ι → ℝ) (α : ℝ) (vndFuel : ℕ) :
    ℕ → PatternPool inst → PatternPool inst
  | 0, P => P
  | restarts + 1, P =>
    if P.best.bins.length = inst.l1Bound then P
    else
      let S := graspRestart inst (orderCands restarts) (pickTopMove restarts)
        lam α vndFuel P.pool
      mhStageC inst orderCands pickTopMove lam α vndFuel restarts (P.insertPacking S)

/-- Stage C never worsens `objH` of the incumbent. -/
theorem mhStageC_objH_le (inst : CBPPInstance ι κ)
    (orderCands : ℕ → List (Finset ι) → List (Finset ι))
    (pickTopMove : ℕ → List (Sum ι (ι × ι)) → ℕ)
    (lam : Finset ι → ℝ) (α : ℝ) (vndFuel : ℕ) :
    ∀ restarts P,
      objH inst (mhStageC inst orderCands pickTopMove lam α vndFuel restarts P).best ≤
        objH inst P.best
  | 0, P => by
    rw [mhStageC]
  | restarts + 1, P => by
    rw [mhStageC]
    dsimp only
    split_ifs
    · exact le_rfl
    · exact le_trans
        (mhStageC_objH_le inst orderCands pickTopMove lam α vndFuel restarts _)
        (P.insertPacking_objH_le _).1

/-- Stage C monotonically preserves all patterns in `P.pool`. -/
theorem mhStageC_pool_subset (inst : CBPPInstance ι κ)
    (orderCands : ℕ → List (Finset ι) → List (Finset ι))
    (pickTopMove : ℕ → List (Sum ι (ι × ι)) → ℕ)
    (lam : Finset ι → ℝ) (α : ℝ) (vndFuel : ℕ) :
    ∀ restarts P,
      P.pool ⊆ (mhStageC inst orderCands pickTopMove lam α vndFuel restarts P).pool
  | 0, P => by
    rw [mhStageC]
  | restarts + 1, P => by
    rw [mhStageC]
    dsimp only
    split_ifs
    · exact Finset.Subset.rfl
    · exact (P.subset_insertPacking_pool _).trans
        (mhStageC_pool_subset inst orderCands pickTopMove lam α vndFuel restarts _)

/-- Outer Matheuristic loop (`sn-article.tex:522`): alternates Stage A (VNS pattern collection),
Stage B (`solveLp` restricted KGG relaxation), and Stage C (GRASP + partial VND) until
`P.best.bins.length = inst.l1Bound` or `fuel = 0`. -/
noncomputable def mhLoop (inst : CBPPInstance ι κ)
    (shake : CBPPPacking inst → CBPPPacking inst)
    (solveLp : PatternPool inst → (Finset ι → ℝ))
    (orderCands : ℕ → List (Finset ι) → List (Finset ι))
    (pickTopMove : ℕ → List (Sum ι (ι × ι)) → ℕ)
    (α : ℝ) (vnsOuterFuel vnsInnerFuel graspRestarts vndFuel : ℕ) :
    ℕ → PatternPool inst → PatternPool inst
  | 0, P => P
  | fuel + 1, P =>
    if P.best.bins.length = inst.l1Bound then P
    else
      let P_A := mhStageA inst shake vnsOuterFuel vnsInnerFuel P
      if P_A.best.bins.length = inst.l1Bound then P_A
      else
        let lam := solveLp P_A
        let P_C := mhStageC inst orderCands pickTopMove lam α vndFuel graspRestarts P_A
        mhLoop inst shake solveLp orderCands pickTopMove α
          vnsOuterFuel vnsInnerFuel graspRestarts vndFuel fuel P_C

/-- Convenience entry point for MH initialized from `PatternPool.init inst`
(`sn-article.tex:522`). -/
noncomputable def mhAlg (inst : CBPPInstance ι κ)
    (shake : CBPPPacking inst → CBPPPacking inst)
    (solveLp : PatternPool inst → (Finset ι → ℝ))
    (orderCands : ℕ → List (Finset ι) → List (Finset ι))
    (pickTopMove : ℕ → List (Sum ι (ι × ι)) → ℕ)
    (α : ℝ) (mhFuel vnsOuterFuel vnsInnerFuel graspRestarts vndFuel : ℕ) :
    PatternPool inst :=
  mhLoop inst shake solveLp orderCands pickTopMove α
    vnsOuterFuel vnsInnerFuel graspRestarts vndFuel mhFuel (PatternPool.init inst)

/-- `mhLoop` never worsens the incumbent objective `objH`. -/
theorem mhLoop_objH_le (inst : CBPPInstance ι κ)
    (shake : CBPPPacking inst → CBPPPacking inst)
    (solveLp : PatternPool inst → (Finset ι → ℝ))
    (orderCands : ℕ → List (Finset ι) → List (Finset ι))
    (pickTopMove : ℕ → List (Sum ι (ι × ι)) → ℕ)
    (α : ℝ) (vnsOuterFuel vnsInnerFuel graspRestarts vndFuel : ℕ) :
    ∀ fuel P,
      objH inst (mhLoop inst shake solveLp orderCands pickTopMove α
        vnsOuterFuel vnsInnerFuel graspRestarts vndFuel fuel P).best ≤ objH inst P.best
  | 0, P => by
    rw [mhLoop]
  | fuel + 1, P => by
    rw [mhLoop]
    dsimp only
    have hA := mhStageA_objH_le inst shake vnsOuterFuel vnsInnerFuel P
    split_ifs
    · exact le_rfl
    · exact hA
    · have hC := mhStageC_objH_le inst orderCands pickTopMove
        (solveLp (mhStageA inst shake vnsOuterFuel vnsInnerFuel P)) α vndFuel graspRestarts
        (mhStageA inst shake vnsOuterFuel vnsInnerFuel P)
      have ih := mhLoop_objH_le inst shake solveLp orderCands pickTopMove α
        vnsOuterFuel vnsInnerFuel graspRestarts vndFuel fuel
        (mhStageC inst orderCands pickTopMove
          (solveLp (mhStageA inst shake vnsOuterFuel vnsInnerFuel P)) α vndFuel graspRestarts
          (mhStageA inst shake vnsOuterFuel vnsInnerFuel P))
      exact le_trans ih (le_trans hC hA)

/-- `mhLoop` monotonically preserves all patterns in `P.pool`. -/
theorem mhLoop_pool_subset (inst : CBPPInstance ι κ)
    (shake : CBPPPacking inst → CBPPPacking inst)
    (solveLp : PatternPool inst → (Finset ι → ℝ))
    (orderCands : ℕ → List (Finset ι) → List (Finset ι))
    (pickTopMove : ℕ → List (Sum ι (ι × ι)) → ℕ)
    (α : ℝ) (vnsOuterFuel vnsInnerFuel graspRestarts vndFuel : ℕ) :
    ∀ fuel P,
      P.pool ⊆ (mhLoop inst shake solveLp orderCands pickTopMove α
        vnsOuterFuel vnsInnerFuel graspRestarts vndFuel fuel P).pool
  | 0, P => by
    rw [mhLoop]
  | fuel + 1, P => by
    rw [mhLoop]
    dsimp only
    have hA := mhStageA_pool_subset inst shake vnsOuterFuel vnsInnerFuel P
    split_ifs
    · exact Finset.Subset.rfl
    · exact hA
    · have hC := mhStageC_pool_subset inst orderCands pickTopMove
        (solveLp (mhStageA inst shake vnsOuterFuel vnsInnerFuel P)) α vndFuel graspRestarts
        (mhStageA inst shake vnsOuterFuel vnsInnerFuel P)
      exact hA.trans (hC.trans (mhLoop_pool_subset inst shake solveLp orderCands pickTopMove α
        vnsOuterFuel vnsInnerFuel graspRestarts vndFuel fuel _))

/-- `mhLoop` never increases the incumbent bin count. -/
theorem mhLoop_bins_length_le (inst : CBPPInstance ι κ)
    (shake : CBPPPacking inst → CBPPPacking inst)
    (solveLp : PatternPool inst → (Finset ι → ℝ))
    (orderCands : ℕ → List (Finset ι) → List (Finset ι))
    (pickTopMove : ℕ → List (Sum ι (ι × ι)) → ℕ)
    (α : ℝ) (vnsOuterFuel vnsInnerFuel graspRestarts vndFuel fuel : ℕ) (P : PatternPool inst) :
    (mhLoop inst shake solveLp orderCands pickTopMove α
      vnsOuterFuel vnsInnerFuel graspRestarts vndFuel fuel P).best.bins.length ≤
      P.best.bins.length :=
  length_le_of_objH_le (mhLoop_objH_le inst shake solveLp orderCands pickTopMove α
    vnsOuterFuel vnsInnerFuel graspRestarts vndFuel fuel P)

/-- Global optimality stopping certificate for `mhLoop` upon reaching `inst.l1Bound`. -/
theorem mhLoop_optimal_of_eq_l1Bound (inst : CBPPInstance ι κ)
    (shake : CBPPPacking inst → CBPPPacking inst)
    (solveLp : PatternPool inst → (Finset ι → ℝ))
    (orderCands : ℕ → List (Finset ι) → List (Finset ι))
    (pickTopMove : ℕ → List (Sum ι (ι × ι)) → ℕ)
    (α : ℝ) (vnsOuterFuel vnsInnerFuel graspRestarts vndFuel fuel : ℕ) (P : PatternPool inst)
    (hl1 : (mhLoop inst shake solveLp orderCands pickTopMove α
      vnsOuterFuel vnsInnerFuel graspRestarts vndFuel fuel P).best.bins.length = inst.l1Bound) :
    ∀ T : CBPPPacking inst,
      (mhLoop inst shake solveLp orderCands pickTopMove α
        vnsOuterFuel vnsInnerFuel graspRestarts vndFuel fuel P).best.bins.length ≤
        T.bins.length :=
  fun T ↦
    (hl1 ▸ inst.l1Bound_le_length T :
      (mhLoop inst shake solveLp orderCands pickTopMove α
        vnsOuterFuel vnsInnerFuel graspRestarts vndFuel fuel P).best.bins.length ≤ T.bins.length)

end PartialVndAndMhLoop

section NonVacuityWitness

/-- **Non-vacuity witness on `fin3Inst`**: exercises `PatternPool.init`, `IsRestrictedKggRelaxSol`,
`graspRestart`, `randTwoByTwoPacking`, `partialVndPacking`, `liftPacking`, and `mhLoop` on
`fin3Inst`, reaching an optimal 2-bin packing attaining `fin3Inst.l1Bound = 2`. -/
theorem mhLoop_fin3_nonvacuity (shake : CBPPPacking fin3Inst → CBPPPacking fin3Inst)
    (pickTopMove : ℕ → List (Sum (Fin 3) (Fin 3 × Fin 3)) → ℕ)
    (vndFuel : ℕ) :
    let S_opt := vnsAlg fin3Inst id 1 1 fin3InitPacking
    let P₀ := PatternPool.init fin3Inst
    let P_seed : PatternPool fin3Inst :=
      { best := fin3InitPacking
        pool := fin3InitPacking.bins.toFinset ∪ S_opt.bins.toFinset
        best_sub := Finset.subset_union_left
        pool_valid := Finset.union_subset
          (fun B hB ↦ CBPPInstance.mem_patternFinset.mpr
            (fin3InitPacking.valid B (List.mem_toFinset.mp hB)))
          (fun B hB ↦ CBPPInstance.mem_patternFinset.mpr
            (S_opt.valid B (List.mem_toFinset.mp hB))) }
    fin3Inst.l1Bound = 2 ∧
    (2 ≤ P₀.best.bins.length ∧ P₀.best.bins.length ≤ 3) ∧
    IsRestrictedKggRelaxSol fin3Inst P_seed.pool S_opt.toKggVec ∧
    kggObj fin3Inst S_opt.toKggVec = 2 ∧
    (mhLoop fin3Inst shake (fun _ ↦ S_opt.toKggVec) (fun _ ↦ id) pickTopMove
      (1 / 2) 0 0 1 vndFuel 1 P_seed).best.bins.length = 2 ∧
    (∃ (B₁ B₂ : Finset (Fin 3)) (hpart : PartialBinsInv fin3Inst [B₁])
        (hrem : B₂ = Finset.univ \ partialCovered [B₁]),
      B₂.Nonempty ∧
      (liftPacking fin3Inst B₂ [B₁] hpart hrem
        (partialVndPacking fin3Inst B₂ vndFuel
          (randTwoByTwoPacking (subInstance fin3Inst B₂)
            (1 / 2) (fun _ ↦ 0)))).bins.length = 2) := by
  dsimp only
  obtain ⟨hl1, hoptLen, _⟩ := vnsAlg_fin3_optimal id (le_refl 1) (le_refl 1)
  set S_opt := vnsAlg fin3Inst id 1 1 fin3InitPacking
  set P₀ := PatternPool.init fin3Inst
  set P_seed : PatternPool fin3Inst :=
    { best := fin3InitPacking
      pool := fin3InitPacking.bins.toFinset ∪ S_opt.bins.toFinset
      best_sub := Finset.subset_union_left
      pool_valid := Finset.union_subset
        (fun B hB ↦ CBPPInstance.mem_patternFinset.mpr
          (fin3InitPacking.valid B (List.mem_toFinset.mp hB)))
        (fun B hB ↦ CBPPInstance.mem_patternFinset.mpr
          (S_opt.valid B (List.mem_toFinset.mp hB))) }
  have hP0_lo : 2 ≤ P₀.best.bins.length := hl1 ▸ fin3Inst.l1Bound_le_length P₀.best
  have hP0_hi : P₀.best.bins.length ≤ 3 := by
    simpa using P₀.best.length_le_card
  have hSopt_sub : S_opt.bins.toFinset ⊆ P_seed.pool := Finset.subset_union_right
  have hKggSol : IsRestrictedKggRelaxSol fin3Inst P_seed.pool S_opt.toKggVec :=
    toKggVec_isRestrictedKggRelaxSol hSopt_sub
  have hKggObj : kggObj fin3Inst S_opt.toKggVec = 2 := by
    rw [S_opt.toKggIntegralSol.2, hoptLen]
    norm_num
  have hgrasp : ∀ (pool : Finset (Finset (Fin 3))), S_opt.bins.toFinset ⊆ pool →
      (graspRestart fin3Inst id (pickTopMove 0) S_opt.toKggVec (1 / 2) vndFuel pool).bins.length =
        2 := by
    intro pool hsub
    have hsupp : graspSupport pool S_opt.toKggVec = S_opt.bins.toFinset := by
      ext B
      rw [mem_graspSupport, CBPPPacking.toKggVec_apply, List.mem_toFinset]
      by_cases hB : B ∈ S_opt.bins
      · simp [hB, hsub (List.mem_toFinset.mpr hB)]
      · simp [hB]
    have hall : ∀ B ∈ S_opt.bins.toFinset,
        B ∈ graspBuild fin3Inst id S_opt.toKggVec (1 / 2) [] S_opt.bins.toFinset :=
      graspBuild_disjoint_all fin3Inst (by norm_num) (by norm_num) S_opt.toKggVec
        S_opt.bins.toFinset []
        (fun B hB ↦ ⟨S_opt.nonempty B (List.mem_toFinset.mp hB),
          S_opt.valid B (List.mem_toFinset.mp hB)⟩)
        (fun A hA B hB hne ↦ by
          have hA' := List.mem_toFinset.mp hA
          have hB' := List.mem_toFinset.mp hB
          exact Finset.disjoint_left.mpr fun x hxA hxB ↦
            hne (S_opt.eq_of_mem_bins hA' hB' hxA hxB))
        (fun _ _ _ hP ↦ by simp at hP)
    set F_part := graspBuild fin3Inst id S_opt.toKggVec (1 / 2) []
      (graspSupport pool S_opt.toKggVec)
    have hmem_F : ∀ B ∈ S_opt.bins, B ∈ F_part := fun B hB ↦ by
      change B ∈ graspBuild fin3Inst id S_opt.toKggVec (1 / 2) []
        (graspSupport pool S_opt.toKggVec)
      rw [hsupp]
      exact hall B (List.mem_toFinset.mpr hB)
    have hempty : Finset.univ \ partialCovered F_part = ∅ := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not]
      obtain ⟨B, hB, hxB⟩ := S_opt.cover x
      exact mem_partialCovered.mpr ⟨B, hmem_F B hB, hxB⟩
    have hF_sub : ∀ B ∈ F_part, B ∈ S_opt.bins := fun B hB ↦ by
      rcases graspBuild_mem fin3Inst id (fun _ ↦ List.Perm.refl _) S_opt.toKggVec (1 / 2)
          (graspSupport pool S_opt.toKggVec) [] hB with hnil | hS
      · simp at hnil
      · rw [hsupp] at hS
        exact List.mem_toFinset.mp hS
    have hF_inv : PartialBinsInv fin3Inst F_part :=
      graspBuild_inv fin3Inst id S_opt.toKggVec (1 / 2) _ [] (partialBinsInv_nil fin3Inst)
    have hF_nd : F_part.Nodup :=
      hF_inv.2.imp_of_mem fun {A B} hA _ hdisj heq ↦ by
        subst heq
        obtain ⟨x, hx⟩ := (hF_inv.1 A hA).1
        exact Finset.disjoint_left.mp hdisj hx hx
    have hF_len : F_part.length = 2 := by
      have hperm : F_part.Perm S_opt.bins :=
        (List.perm_ext_iff_of_nodup hF_nd S_opt.nodup).mpr fun B ↦ ⟨hF_sub B, hmem_F B⟩
      rw [hperm.length_eq, hoptLen]
    rw [graspRestart]
    dsimp only
    rw [dite_eq_left hempty]
    exact hF_len
  have hmh_len :
      (mhLoop fin3Inst shake (fun _ ↦ S_opt.toKggVec) (fun _ ↦ id) pickTopMove
        (1 / 2) 0 0 1 vndFuel 1 P_seed).best.bins.length = 2 := by
    rw [mhLoop]
    dsimp only
    split_ifs with h1 h2
    · exact h1.trans hl1
    · exact h2.trans hl1
    · rw [mhStageC]
      dsimp only
      split_ifs
      rw [mhStageC, mhLoop]
      have hP_A_sub : S_opt.bins.toFinset ⊆
          (mhStageA fin3Inst shake 0 0 P_seed).pool :=
        hSopt_sub.trans (mhStageA_pool_subset fin3Inst shake 0 0 P_seed)
      set S_g := graspRestart fin3Inst id (pickTopMove 0) S_opt.toKggVec (1 / 2) vndFuel
        (mhStageA fin3Inst shake 0 0 P_seed).pool
      have hle := length_le_of_objH_le
        ((mhStageA fin3Inst shake 0 0 P_seed).insertPacking_objH_le S_g).2
      have hge := fin3Inst.l1Bound_le_length
        ((mhStageA fin3Inst shake 0 0 P_seed).insertPacking S_g).best
      have hg2 : S_g.bins.length = 2 := hgrasp _ hP_A_sub
      omega
  have hpart_wit : ∃ (B₁ B₂ : Finset (Fin 3)) (hpart : PartialBinsInv fin3Inst [B₁])
      (hrem : B₂ = Finset.univ \ partialCovered [B₁]),
      B₂.Nonempty ∧
      (liftPacking fin3Inst B₂ [B₁] hpart hrem
        (partialVndPacking fin3Inst B₂ vndFuel
          (randTwoByTwoPacking (subInstance fin3Inst B₂) (1 / 2) (fun _ ↦ 0)))).bins.length =
        2 := by
    cases hbins : S_opt.bins with
    | nil => rw [hbins] at hoptLen; simp at hoptLen
    | cons B₁ rest =>
      cases rest with
      | nil => rw [hbins] at hoptLen; simp at hoptLen
      | cons B₂ tail =>
        cases tail with
        | cons _ _ => rw [hbins] at hoptLen; simp at hoptLen
        | nil =>
          have hB₁_mem : B₁ ∈ S_opt.bins := by rw [hbins]; simp
          have hB₂_mem : B₂ ∈ S_opt.bins := by rw [hbins]; simp
          have hB₁_ne : B₁.Nonempty := S_opt.nonempty B₁ hB₁_mem
          have hB₂_ne : B₂.Nonempty := S_opt.nonempty B₂ hB₂_mem
          have hdisj12 : Disjoint B₁ B₂ := by
            have hpw := S_opt.pairwiseDisjoint
            rw [hbins, List.pairwise_cons] at hpw
            exact hpw.1 B₂ List.mem_cons_self
          have hpart1 : PartialBinsInv fin3Inst [B₁] :=
            ⟨fun B hB ↦ by
              rw [List.mem_singleton] at hB
              exact hB ▸ ⟨hB₁_ne, S_opt.valid B₁ hB₁_mem⟩,
             List.pairwise_singleton _ _⟩
          have hrem2 : B₂ = Finset.univ \ partialCovered [B₁] := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_partialCovered,
              List.mem_singleton, exists_eq_left]
            refine ⟨fun hx ↦ Finset.disjoint_right.mp hdisj12 hx, fun hnot ↦ ?_⟩
            obtain ⟨B, hB, hxB⟩ := S_opt.cover x
            rw [hbins] at hB
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
            exact hB.elim (fun heq ↦ False.elim (hnot (heq ▸ hxB))) (fun heq ↦ heq ▸ hxB)
          have hcard_sum : B₁.card + B₂.card = 3 := by
            have hu : B₁ ∪ B₂ = Finset.univ := by
              ext x
              simp only [Finset.mem_union, Finset.mem_univ, iff_true]
              obtain ⟨B, hB, hxB⟩ := S_opt.cover x
              rw [hbins] at hB
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
              rcases hB with rfl | rfl <;> [exact Or.inl hxB; exact Or.inr hxB]
            have hc := Finset.card_union_of_disjoint hdisj12
            rw [hu, Finset.card_univ, Fintype.card_fin] at hc
            omega
          have hB₂_c1 : 1 ≤ Fintype.card {x : Fin 3 // x ∈ B₂} := by
            rw [Fintype.card_coe]
            exact Finset.card_pos.mpr hB₂_ne
          have hB₂_c2 : Fintype.card {x : Fin 3 // x ∈ B₂} ≤ 2 := by
            rw [Fintype.card_coe]
            have h1 := Finset.card_pos.mpr hB₁_ne
            omega
          have huniv_pat : (subInstance fin3Inst B₂).IsPattern Finset.univ := by
            classical
            have hpat2 := S_opt.valid B₂ hB₂_mem
            rw [CBPPInstance.isPattern_iff] at hpat2 ⊢
            refine ⟨?_, ?_⟩
            · have hsum : (∑ x : {x : Fin 3 // x ∈ B₂}, (subInstance fin3Inst B₂).weight x) =
                  ∑ i ∈ B₂, fin3Inst.weight i := by
                change (∑ x ∈ B₂.attach, fin3Inst.weight x.1) = ∑ i ∈ B₂, fin3Inst.weight i
                exact Finset.sum_attach B₂ fin3Inst.weight
              rw [hsum]
              exact hpat2.1
            · rw [Finset.hasNonAdjColorPerm_iff]
              intro g
              have hcard_f :
                  ((Finset.univ : Finset {x : Fin 3 // x ∈ B₂}).filter
                    fun x ↦ (subInstance fin3Inst B₂).color x = g).card =
                    (B₂.filter fun i ↦ fin3Inst.color i = g).card := by
                have hf : ((Finset.univ : Finset {x : Fin 3 // x ∈ B₂}).filter
                    fun x ↦ (subInstance fin3Inst B₂).color x = g).map
                    ⟨Subtype.val, Subtype.val_injective⟩ =
                    B₂.filter fun i ↦ fin3Inst.color i = g := by
                  ext x
                  rw [Finset.mem_map, Finset.mem_filter]
                  constructor
                  · rintro ⟨a, ha, haeq⟩
                    have haeq' : a.1 = x := haeq
                    rw [Finset.mem_filter] at ha
                    exact ⟨haeq' ▸ a.2, haeq' ▸ (ha.2 : fin3Inst.color a.1 = g)⟩
                  · rintro ⟨hxB, hcx⟩
                    refine ⟨⟨x, hxB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
                    exact hcx
                rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hf]
              have hcard_u : (Finset.univ : Finset {x : Fin 3 // x ∈ B₂}).card = B₂.card := by
                rw [Finset.card_univ, Fintype.card_coe]
              rw [hcard_f, hcard_u]
              exact (Finset.hasNonAdjColorPerm_iff B₂ fin3Inst.color).mp hpat2.2 g
          refine ⟨B₁, B₂, hpart1, hrem2, hB₂_ne, ?_⟩
          have hr1 : (randTwoByTwoPacking (subInstance fin3Inst B₂) (1 / 2)
              (fun _ ↦ 0)).bins.length = 1 :=
            randTwoByTwoPacking_singlePattern_length (subInstance fin3Inst B₂) (1 / 2)
              (fun _ ↦ 0) hB₂_c1 hB₂_c2 huniv_pat
          have hle := partialVnd_lift_bins_le fin3Inst B₂ [B₁] hpart1 hrem2 vndFuel
            (randTwoByTwoPacking (subInstance fin3Inst B₂) (1 / 2) (fun _ ↦ 0))
          rw [liftPacking_bins_length, liftPacking_bins_length, hr1] at hle
          have hge := fin3Inst.l1Bound_le_length
            (liftPacking fin3Inst B₂ [B₁] hpart1 hrem2
              (partialVndPacking fin3Inst B₂ vndFuel
                (randTwoByTwoPacking (subInstance fin3Inst B₂) (1 / 2) (fun _ ↦ 0))))
          rw [liftPacking_bins_length, List.length_singleton] at hge ⊢
          simp only [List.length_singleton] at hle
          omega
  exact ⟨hl1, ⟨hP0_lo, hP0_hi⟩, hKggSol, hKggObj, hmh_len, hpart_wit⟩

end NonVacuityWitness

end Papers.arxiv_2310_04471
