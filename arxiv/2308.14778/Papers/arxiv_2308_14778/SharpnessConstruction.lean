module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Penny Haxell, Ross J. Kang,
   Ronen Wdowinski, "A Precise Condition for Independent Transversals in Bipartite Covers",
   arXiv:2308.14778, https://arxiv.org/abs/2308.14778, DOI: https://doi.org/10.1137/23m1600384.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.SimpleGraph.CoverGraph
public import Papers.arxiv_2308_14778.GraphJoining
public import Papers.arxiv_2308_14778.SufficientCondition

import PaperLib.Combinatorics.SimpleGraph.IndependentTransversal
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharpness Construction for Independent Transversals in Bipartite Covers

Formalization of the parameter-normalization observation (`easyob`), the three-phase sharpness
construction (`H0props`, `H1props`, Phase III), the asymmetric sharpness theorem (`thm:sharp`),
the symmetric characterization (`cor:symmetric`), and the full resolution of Problem `prob:CaKa22`
in Cambie, Haxell, Kang, and Wdowinski, *A Precise Condition for Independent Transversals in
Bipartite Covers* (`arXiv:2308.14778`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_14778.exists_ratio_excess_pos`,
  `Papers.arxiv_2308_14778.ReducedParams`, `Papers.arxiv_2308_14778.reduceParams`,
  `Papers.arxiv_2308_14778.liftFullKBDAGraph`: parameter normalization and lifting back to
  general parameters.
- `Papers.arxiv_2308_14778.PhaseIState`, `Papers.arxiv_2308_14778.phaseI_claim`,
  `Papers.arxiv_2308_14778.phaseI_props`: Phase I construction of `H₀`.
- `Papers.arxiv_2308_14778.phaseII_props`: Phase II construction of `H₁`.
- `Papers.arxiv_2308_14778.exists_full_kbda`: Phase III completion to a full IT-free
  `(k_A, k_B, D_A, D_B)`-graph.
- `Papers.arxiv_2308_14778.thm_sharp`,
  `Papers.arxiv_2308_14778.thm_sharp_exact_maxDegree`: universe-polymorphic sharpness
  constructions.
- `Papers.arxiv_2308_14778.cor_symmetric_neg`, `Papers.arxiv_2308_14778.cor_symmetric`:
  full symmetric `(2 * D)` vs `(2 * D - 1)` characterization.
- `Papers.arxiv_2308_14778.problemCaKa22_iff`,
  `Papers.arxiv_2308_14778.problemCaKa22_exact_maxDegree_iff`: full iff resolution of the
  bipartite-cover independent-transversal threshold problem.

## Source correspondence

Corresponds to `bihaxell.tex`:
- `easyob`: `exists_ratio_excess_pos`, `ReducedParams`, `reduceParams`, `liftFullKBDAGraph`.
- `H0props` and Phase I Claim: `PhaseIState`, `phaseI_claim_nat`, `phaseI_claim`, `phaseI_props`.
- Phase II lemma: `phaseII_props`.
- Phase III and `thm:sharp`: `exists_full_kbda_of_reduced`, `exists_full_kbda`, `thm_sharp`,
  `thm_sharp_exact_maxDegree`.
- `cor:symmetric`: `cor_symmetric_neg`, `cor_symmetric`.
- `prob:CaKa22`: `problemCaKa22_iff`, `problemCaKa22_exact_maxDegree_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2308_14778

open SimpleGraph

section ParameterReduction

/-- From `(D_B : ℝ) / k_A + (D_A : ℝ) / k_B > 1` for positive integers, there exists a positive
integer excess `t ≥ 1` with `k_A * D_A + k_B * D_B = k_A * k_B + t`. -/
theorem exists_ratio_excess_pos {k_A k_B D_A D_B : ℕ} (hkA : 1 ≤ k_A) (hkB : 1 ≤ k_B)
    (hratio : 1 < (D_B : ℝ) / k_A + (D_A : ℝ) / k_B) :
    ∃ t : ℕ, 1 ≤ t ∧ k_A * D_A + k_B * D_B = k_A * k_B + t := by
  have hkA_pos : (0 : ℝ) < (k_A : ℝ) := by exact_mod_cast hkA
  have hkB_pos : (0 : ℝ) < (k_B : ℝ) := by exact_mod_cast hkB
  have hmul : (k_A : ℝ) * (k_B : ℝ) < (D_B : ℝ) * (k_B : ℝ) + (D_A : ℝ) * (k_A : ℝ) := by
    have hdiv := hratio
    rw [div_add_div _ _ hkA_pos.ne' hkB_pos.ne', one_lt_div (mul_pos hkA_pos hkB_pos)] at hdiv
    linarith
  have hnat : k_A * k_B < k_A * D_A + k_B * D_B := by
    have hreal : ((k_A * k_B : ℕ) : ℝ) < ((k_A * D_A + k_B * D_B : ℕ) : ℝ) := by
      push_cast; linarith
    exact Nat.cast_lt.mp hreal
  exact ⟨k_A * D_A + k_B * D_B - k_A * k_B, by omega, by omega⟩

/-- Normalized parameter bundle satisfying `1 ≤ t`, `DA' ≤ kB' ≤ 2 * DA' - 1`, and
`2 * DB' ≤ kA'`, obtained from `(k_A, k_B, D_A, D_B)` (possibly after swapping sides) via
`DA' = min D₁ k₂` and `kA' = max k₁ (2 * D₂)`. -/
structure ReducedParams (k_A k_B D_A D_B : ℕ) where
  /-- Whether the `A` and `B` sides were swapped before reduction. -/
  swapped : Bool
  /-- Normalized `A`-class size bound. -/
  kA' : ℕ
  /-- Normalized `B`-class size bound. -/
  kB' : ℕ
  /-- Normalized `A`-side degree bound. -/
  DA' : ℕ
  /-- Normalized `B`-side degree bound. -/
  DB' : ℕ
  /-- Positive integer excess `kA' * DA' + kB' * DB' - kA' * kB'`. -/
  t : ℕ
  hkA' : 1 ≤ kA'
  hkB' : 1 ≤ kB'
  hDA' : 1 ≤ DA'
  hDB' : 1 ≤ DB'
  ht : 1 ≤ t
  hDA_le_kB : DA' ≤ kB'
  hkB_le : kB' ≤ 2 * DA' - 1
  hDB_le_kA : 2 * DB' ≤ kA'
  hexcess : kA' * DA' + kB' * DB' = kA' * kB' + t
  hstep_false : swapped = false → DA' ≤ D_A ∧ DB' = D_B ∧ k_A ≤ kA' ∧ kB' = k_B
  hstep_true : swapped = true → DA' ≤ D_B ∧ DB' = D_A ∧ k_B ≤ kA' ∧ kB' = k_A

private lemma ratio_gt_one_reduced {k₁ k₂ D₁ D₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hk₂_le : k₂ ≤ 2 * D₁ - 1)
    (hratio : 1 < (D₂ : ℝ) / k₁ + (D₁ : ℝ) / k₂) :
    1 < (D₂ : ℝ) / ((max k₁ (2 * D₂) : ℕ) : ℝ) + ((min D₁ k₂ : ℕ) : ℝ) / k₂ := by
  have hkB_pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast hk₂
  have hD₂_pos : (0 : ℝ) < (D₂ : ℝ) := by exact_mod_cast hD₂
  by_cases hle : 2 * D₂ ≤ k₁
  · rw [max_eq_left hle]
    by_cases hD₁_k₂ : D₁ ≤ k₂
    · rw [min_eq_left hD₁_k₂]; exact hratio
    · rw [min_eq_right (Nat.le_of_not_le hD₁_k₂), div_self hkB_pos.ne']
      have hpos : (0 : ℝ) < (D₂ : ℝ) / (k₁ : ℝ) := div_pos hD₂_pos (by exact_mod_cast hk₁)
      linarith
  · rw [max_eq_right (Nat.le_of_not_le hle)]
    have hhalf : (D₂ : ℝ) / ((2 * D₂ : ℕ) : ℝ) = 1 / 2 := by
      push_cast; field_simp
    rw [hhalf]
    by_cases hD₁_k₂ : D₁ ≤ k₂
    · rw [min_eq_left hD₁_k₂]
      have hlt : (k₂ : ℝ) < 2 * (D₁ : ℝ) := by
        have hnat : k₂ < 2 * D₁ := by omega
        exact_mod_cast hnat
      have hhalf2 : (1 / 2 : ℝ) < (D₁ : ℝ) / (k₂ : ℝ) := by
        rw [div_lt_div_iff₀ (by norm_num) hkB_pos]; linarith
      linarith
    · rw [min_eq_right (Nat.le_of_not_le hD₁_k₂), div_self hkB_pos.ne']
      linarith

/-- Construct normalized parameters from any valid parameter tuple with ratio excess greater than
`1`. -/
noncomputable def reduceParams {k_A k_B D_A D_B : ℕ}
    (hkA : 1 ≤ k_A) (hkB : 1 ≤ k_B) (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B)
    (hratio : 1 < (D_B : ℝ) / k_A + (D_A : ℝ) / k_B) :
    ReducedParams k_A k_B D_A D_B := by
  classical
  by_cases hcase : k_B ≤ 2 * D_A - 1
  · have hratio' := ratio_gt_one_reduced hkA hkB hDA hDB hcase hratio
    have hkA' : 1 ≤ max k_A (2 * D_B) := hkA.trans (le_max_left _ _)
    have hhex := exists_ratio_excess_pos hkA' hkB hratio'
    exact
      { swapped := false
        kA' := max k_A (2 * D_B)
        kB' := k_B
        DA' := min D_A k_B
        DB' := D_B
        t := hhex.choose
        hkA' := hkA'
        hkB' := hkB
        hDA' := le_min hDA hkB
        hDB' := hDB
        ht := hhex.choose_spec.1
        hDA_le_kB := min_le_right D_A k_B
        hkB_le := by omega
        hDB_le_kA := le_max_right k_A (2 * D_B)
        hexcess := hhex.choose_spec.2
        hstep_false := fun _ ↦ ⟨min_le_left _ _, rfl, le_max_left _ _, rfl⟩
        hstep_true := fun h ↦ by cases h }
  · have h2DA : 2 * D_A ≤ k_B := by omega
    have hnot2DB : ¬ 2 * D_B ≤ k_A := by
      intro h2DB
      have h1 : (D_B : ℝ) / k_A ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by exact_mod_cast hkA) (by norm_num)]
        have h : (2 * D_B : ℕ) ≤ k_A := h2DB
        have h' : ((2 * D_B : ℕ) : ℝ) ≤ (k_A : ℝ) := by exact_mod_cast h
        push_cast at h'; linarith
      have h2 : (D_A : ℝ) / k_B ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by exact_mod_cast hkB) (by norm_num)]
        have h : (2 * D_A : ℕ) ≤ k_B := h2DA
        have h' : ((2 * D_A : ℕ) : ℝ) ≤ (k_B : ℝ) := by exact_mod_cast h
        push_cast at h'; linarith
      linarith
    have hkA_le : k_A ≤ 2 * D_B - 1 := by omega
    have hratio_swap : 1 < (D_A : ℝ) / k_B + (D_B : ℝ) / k_A := by linarith
    have hratio' := ratio_gt_one_reduced hkB hkA hDB hDA hkA_le hratio_swap
    have hkA' : 1 ≤ max k_B (2 * D_A) := hkB.trans (le_max_left _ _)
    have hhex := exists_ratio_excess_pos hkA' hkA hratio'
    exact
      { swapped := true
        kA' := max k_B (2 * D_A)
        kB' := k_A
        DA' := min D_B k_A
        DB' := D_A
        t := hhex.choose
        hkA' := hkA'
        hkB' := hkA
        hDA' := le_min hDB hkA
        hDB' := hDA
        ht := hhex.choose_spec.1
        hDA_le_kB := min_le_right D_B k_A
        hkB_le := by omega
        hDB_le_kA := le_max_right k_B (2 * D_A)
        hexcess := hhex.choose_spec.2
        hstep_false := fun h ↦ by cases h
        hstep_true := fun _ ↦ ⟨min_le_left _ _, rfl, le_max_left _ _, rfl⟩ }

private noncomputable def castKBDAGraph {kA kB DA DB kB' DB' : ℕ}
    (hkB : kB' = kB) (hDB : DB' = DB) (G : KBDAGraph kA kB' DA DB') :
    KBDAGraph kA kB DA DB :=
  hkB ▸ hDB ▸ G

private lemma castKBDAGraph_isFull {kA kB DA DB kB' DB' : ℕ}
    (hkB : kB' = kB) (hDB : DB' = DB) (G : KBDAGraph kA kB' DA DB')
    (hfull : G.IsFull) : (castKBDAGraph hkB hDB G).IsFull := by
  subst hkB; subst hDB; exact hfull

private lemma castKBDAGraph_not_hasIndepTransversal {kA kB DA DB kB' DB' : ℕ}
    (hkB : kB' = kB) (hDB : DB' = DB) (G : KBDAGraph kA kB' DA DB')
    (hno : ¬ G.HasIndepTransversal) : ¬ (castKBDAGraph hkB hDB G).HasIndepTransversal := by
  subst hkB; subst hDB; exact hno

private noncomputable def liftFullUnSwapped {kA kB DA DB kA' DA' : ℕ}
    (hkA : 1 ≤ kA) (hle_k : kA ≤ kA') (hle_D : DA' ≤ DA)
    (G' : KBDAGraph kA' kB DA' DB) (hfull : G'.IsFull) (hno : ¬ G'.HasIndepTransversal) :
    { G : KBDAGraph kA kB DA DB // G.IsFull ∧ ¬ G.HasIndepTransversal } :=
  let G₁ := G'.weakenDegA hle_D
  have hfull₁ : G₁.IsFull := (KBDAGraph.weakenDegA_isFull_iff G' hle_D).mpr hfull
  have hno₁ : ¬ G₁.HasIndepTransversal := by
    rwa [KBDAGraph.weakenDegA_hasIndepTransversal_iff G' hle_D]
  have hle_cls : ∀ i : Fin G₁.aNum, kA ≤ (G₁.aClass i).ncard := fun i ↦ by
    have hfull_i := (G₁.isFull_iff_forall_ncard_eq.mp hfull₁).1 i
    omega
  let G₂ := G₁.shrinkAClassesTo hkA hle_cls
  ⟨G₂, G₁.shrinkAClassesTo_isFull hkA hle_cls ((KBDAGraph.isFull_iff G₁).mp hfull₁).2,
    G₁.shrinkAClassesTo_not_hasIndepTransversal hkA hle_cls hno₁⟩

/-- Lift a full IT-free `(P.kA', P.kB', P.DA', P.DB')`-graph back to a full IT-free
`(k_A, k_B, D_A, D_B)`-graph via `weakenDegA`, `shrinkAClassesTo`, and `swapSides`. -/
noncomputable def liftFullKBDAGraph {k_A k_B D_A D_B : ℕ}
    (hkA : 1 ≤ k_A) (hkB : 1 ≤ k_B) (P : ReducedParams k_A k_B D_A D_B)
    (G' : KBDAGraph P.kA' P.kB' P.DA' P.DB')
    (hfull : G'.IsFull) (hno : ¬ G'.HasIndepTransversal) :
    { G : KBDAGraph k_A k_B D_A D_B // G.IsFull ∧ ¬ G.HasIndepTransversal } := by
  cases hsw : P.swapped
  · obtain ⟨hDA, hDB, hkA_le, hkB_eq⟩ := P.hstep_false hsw
    obtain ⟨G₁, hfull₁, hno₁⟩ := liftFullUnSwapped hkA hkA_le hDA G' hfull hno
    exact ⟨castKBDAGraph hkB_eq hDB G₁, castKBDAGraph_isFull hkB_eq hDB G₁ hfull₁,
      castKBDAGraph_not_hasIndepTransversal hkB_eq hDB G₁ hno₁⟩
  · obtain ⟨hDB, hDA, hkB_le, hkA_eq⟩ := P.hstep_true hsw
    obtain ⟨G₁, hfull₁, hno₁⟩ := liftFullUnSwapped hkB hkB_le hDB G' hfull hno
    let G₂ := castKBDAGraph hkA_eq hDA G₁
    have hfull₂ : G₂.IsFull := castKBDAGraph_isFull hkA_eq hDA G₁ hfull₁
    have hno₂ : ¬ G₂.HasIndepTransversal :=
      castKBDAGraph_not_hasIndepTransversal hkA_eq hDA G₁ hno₁
    exact ⟨G₂.swapSides, (KBDAGraph.swapSides_isFull_iff G₂).mpr hfull₂,
      by rwa [KBDAGraph.swapSides_hasIndepTransversal_iff]⟩

end ParameterReduction

section PhaseI

/-- Invariant state maintained during Phase I (`H0props`) before Step (3.2) or termination. -/
structure PhaseIState (k_A k_B D_A D_B : ℕ) where
  /-- Current `(k_A, k_B, D_A, D_B)`-graph. -/
  G : KBDAGraph k_A k_B D_A D_B
  /-- `true` if the most recently added class is a `B`-class (Steps (1) and (2)). -/
  lastIsB : Bool
  haPos : 0 < G.aNum
  hbPos : 0 < G.bNum
  hno : ¬ G.HasIndepTransversal
  hcardA : G.A.ncard = (G.aNum + G.bNum - 1) * D_B
  hcardB : G.B.ncard = (G.aNum + G.bNum - 1) * D_A
  hlastB : lastIsB = true →
    (G.bClass ⟨G.bNum - 1, Nat.sub_lt hbPos Nat.one_pos⟩).ncard = D_A
  hlastA : lastIsB = false → D_B ≤ G.aDeficit

/-- Cleared-denominator `ℕ` identity relating `bDeficit`, `aDeficit`, and `aNum` during Phase I. -/
theorem phaseI_claim_nat {k_A k_B D_A D_B t : ℕ}
    (hDA_le_kB : D_A ≤ k_B) (hexcess : k_A * D_A + k_B * D_B = k_A * k_B + t)
    (s : PhaseIState k_A k_B D_A D_B) :
    D_B * s.G.bDeficit + s.G.aDeficit * (k_B - D_A) + s.G.aNum * t = D_B * k_B := by
  have ha_def := s.G.aDeficit_add_ncard_A
  have hb_def := s.G.bDeficit_add_ncard_B
  rw [s.hcardA] at ha_def
  rw [s.hcardB] at hb_def
  have haPos := s.haPos
  have hbPos := s.hbPos
  zify [hDA_le_kB, haPos, hbPos, (show 1 ≤ s.G.aNum + s.G.bNum by omega)] at ha_def hb_def hexcess
  zify [hDA_le_kB]
  set m : ℤ := (s.G.aNum : ℤ) + (s.G.bNum : ℤ) - 1
  have hm_eq : (s.G.bNum : ℤ) = m + 1 - (s.G.aNum : ℤ) := by dsimp [m]; ring
  nlinarith

/-- Full Phase I invariant identity: cleared-denominator identity, exact real formula for
`bDeficit`, `bDeficit < k_B`, and the termination threshold
`D_B * (k_B - D_A) < aNum * t → bDeficit < D_A`. -/
theorem phaseI_claim {k_A k_B D_A D_B t : ℕ}
    (hDB : 1 ≤ D_B) (ht : 1 ≤ t) (hDA_le_kB : D_A ≤ k_B)
    (hexcess : k_A * D_A + k_B * D_B = k_A * k_B + t)
    (s : PhaseIState k_A k_B D_A D_B) :
    (D_B * s.G.bDeficit + s.G.aDeficit * (k_B - D_A) + s.G.aNum * t = D_B * k_B) ∧
      ((s.G.bDeficit : ℝ) = k_B - (s.G.aDeficit : ℝ) * (k_B - D_A) / D_B -
        (s.G.aNum : ℝ) * t / D_B) ∧
      s.G.bDeficit < k_B ∧
      (D_B * (k_B - D_A) < s.G.aNum * t → s.G.bDeficit < D_A) := by
  have hnat := phaseI_claim_nat hDA_le_kB hexcess s
  refine ⟨hnat, ?_, ?_, ?_⟩
  · have hDB_ne : (D_B : ℝ) ≠ 0 := by exact_mod_cast (by omega : D_B ≠ 0)
    have hreal : ((D_B * s.G.bDeficit + s.G.aDeficit * (k_B - D_A) + s.G.aNum * t : ℕ) : ℝ) =
        ((D_B * k_B : ℕ) : ℝ) := congrArg Nat.cast hnat
    push_cast [Nat.cast_sub hDA_le_kB] at hreal
    field_simp
    linarith
  · have ha_t_pos : 1 ≤ s.G.aNum * t := Nat.mul_pos s.haPos ht
    have hmul : D_B * s.G.bDeficit < D_B * k_B := by omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  · intro hthresh
    have hmul : D_B * s.G.bDeficit < D_B * D_A := by
      have h1 : D_B * k_B = D_B * D_A + D_B * (k_B - D_A) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hDA_le_kB]
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul

private noncomputable def phaseIInit {k_A k_B D_A D_B : ℕ}
    (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B) (hDA_le_kB : D_A ≤ k_B) (hDB2_le_kA : 2 * D_B ≤ k_A) :
    PhaseIState k_A k_B D_A D_B :=
  let hDB_kA : D_B ≤ k_A := by omega
  let K := KBDAGraph.baseCompleteBipartite k_A k_B D_A D_B D_B D_A
    hDB hDA hDB_kA hDA_le_kB le_rfl le_rfl
  { G := K
    lastIsB := true
    haPos := by rw [KBDAGraph.baseCompleteBipartite_aNum]; exact Nat.zero_lt_one
    hbPos := by rw [KBDAGraph.baseCompleteBipartite_bNum]; exact Nat.zero_lt_one
    hno := KBDAGraph.baseCompleteBipartite_not_hasIndepTransversal _ _ _ _ _ _ _ _ _ _ _ _
    hcardA := by
      rw [KBDAGraph.baseCompleteBipartite_ncard_A, KBDAGraph.baseCompleteBipartite_aNum,
        KBDAGraph.baseCompleteBipartite_bNum]
      simp
    hcardB := by
      rw [KBDAGraph.baseCompleteBipartite_ncard_B, KBDAGraph.baseCompleteBipartite_aNum,
        KBDAGraph.baseCompleteBipartite_bNum]
      simp
    hlastB := fun _ ↦ KBDAGraph.baseCompleteBipartite_ncard_bClass _ _ _ _ _ _ _ _ _ _ _ _ _
    hlastA := fun h ↦ by cases h }

private noncomputable def phaseIStep2 {k_A k_B D_A D_B : ℕ}
    (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B) (hDA_le_kB : D_A ≤ k_B) (hDB2_le_kA : 2 * D_B ≤ k_A)
    (s : PhaseIState k_A k_B D_A D_B) (hfit_a : D_B ≤ s.G.aDeficit) :
    PhaseIState k_A k_B D_A D_B :=
  let hDB_kA : D_B ≤ k_A := by omega
  let K := KBDAGraph.baseCompleteBipartite k_A k_B D_A D_B D_B D_A
    hDB hDA hDB_kA hDA_le_kB le_rfl le_rfl
  let hKa : 0 < K.aNum := by rw [KBDAGraph.baseCompleteBipartite_aNum]; exact Nat.zero_lt_one
  let hKb : 0 < K.bNum := by rw [KBDAGraph.baseCompleteBipartite_bNum]; exact Nat.zero_lt_one
  let i₀ : Fin K.aNum := ⟨0, hKa⟩
  have hfit : (K.aClass i₀).ncard ≤ s.G.aDeficit := by
    rwa [KBDAGraph.baseCompleteBipartite_ncard_aClass]
  let G' := s.G.joinDistributeA K i₀ hfit
  have haPos' : 0 < G'.aNum := by
    dsimp [G']
    rw [KBDAGraph.joinDistributeA_aNum, KBDAGraph.baseCompleteBipartite_aNum]
    exact s.haPos
  have hbPos' : 0 < G'.bNum := by
    dsimp [G']
    rw [KBDAGraph.joinDistributeA_bNum, KBDAGraph.baseCompleteBipartite_bNum]
    omega
  { G := G'
    lastIsB := true
    haPos := haPos'
    hbPos := hbPos'
    hno := KBDAGraph.joinDistributeA_not_hasIndepTransversal i₀ hfit s.hno
      (KBDAGraph.baseCompleteBipartite_not_hasIndepTransversal _ _ _ _ _ _ _ _ _ _ _ _)
    hcardA := by
      dsimp [G']
      rw [KBDAGraph.joinDistributeA_ncard_A, s.hcardA, KBDAGraph.baseCompleteBipartite_ncard_A,
        KBDAGraph.joinDistributeA_aNum, KBDAGraph.joinDistributeA_bNum,
        KBDAGraph.baseCompleteBipartite_aNum, KBDAGraph.baseCompleteBipartite_bNum]
      have ha1 := s.haPos
      have hb1 := s.hbPos
      rw [show s.G.aNum + (1 - 1) + (s.G.bNum + 1) - 1 = s.G.aNum + s.G.bNum - 1 + 1 by omega,
        Nat.add_mul, one_mul]
    hcardB := by
      dsimp [G']
      rw [KBDAGraph.joinDistributeA_ncard_B, s.hcardB, KBDAGraph.baseCompleteBipartite_ncard_B,
        KBDAGraph.joinDistributeA_aNum, KBDAGraph.joinDistributeA_bNum,
        KBDAGraph.baseCompleteBipartite_aNum, KBDAGraph.baseCompleteBipartite_bNum]
      have ha1 := s.haPos
      have hb1 := s.hbPos
      rw [show s.G.aNum + (1 - 1) + (s.G.bNum + 1) - 1 = s.G.aNum + s.G.bNum - 1 + 1 by omega,
        Nat.add_mul, one_mul]
    hlastB := fun _ ↦ by
      have hidx : Fin.cast (KBDAGraph.joinDistributeA_bNum s.G K i₀ hfit).symm
          (Fin.natAdd s.G.bNum ⟨0, hKb⟩) =
          ⟨G'.bNum - 1, Nat.sub_lt hbPos' Nat.one_pos⟩ := by
        apply Fin.ext
        dsimp [G']
        rw [KBDAGraph.joinDistributeA_bNum, KBDAGraph.baseCompleteBipartite_bNum]
        simp
      rw [← hidx, KBDAGraph.joinDistributeA_ncard_bClass_right,
        KBDAGraph.baseCompleteBipartite_ncard_bClass]
    hlastA := fun h ↦ by cases h }

private lemma phaseIStep2_aNum {k_A k_B D_A D_B : ℕ}
    (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B) (hDA_le_kB : D_A ≤ k_B) (hDB2_le_kA : 2 * D_B ≤ k_A)
    (s : PhaseIState k_A k_B D_A D_B) (hfit_a : D_B ≤ s.G.aDeficit) :
    (phaseIStep2 hDA hDB hDA_le_kB hDB2_le_kA s hfit_a).G.aNum = s.G.aNum := by
  dsimp [phaseIStep2]
  rw [KBDAGraph.joinDistributeA_aNum, KBDAGraph.baseCompleteBipartite_aNum]
  simp

private lemma phaseIStep2_aDeficit {k_A k_B D_A D_B : ℕ}
    (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B) (hDA_le_kB : D_A ≤ k_B) (hDB2_le_kA : 2 * D_B ≤ k_A)
    (s : PhaseIState k_A k_B D_A D_B) (hfit_a : D_B ≤ s.G.aDeficit) :
    (phaseIStep2 hDA hDB hDA_le_kB hDB2_le_kA s hfit_a).G.aDeficit = s.G.aDeficit - D_B := by
  dsimp [phaseIStep2]
  rw [KBDAGraph.joinDistributeA_aDeficit, KBDAGraph.baseCompleteBipartite_aDeficit]
  omega

private noncomputable def phaseIStep31 {k_A k_B D_A D_B : ℕ}
    (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B) (hDA_le_kB : D_A ≤ k_B) (hDB2_le_kA : 2 * D_B ≤ k_A)
    (s : PhaseIState k_A k_B D_A D_B) (hfit_b : D_A ≤ s.G.bDeficit) :
    PhaseIState k_A k_B D_A D_B :=
  let hDB_kA : D_B ≤ k_A := by omega
  let K := KBDAGraph.baseCompleteBipartite k_A k_B D_A D_B D_B D_A
    hDB hDA hDB_kA hDA_le_kB le_rfl le_rfl
  let hKb : 0 < K.bNum := by rw [KBDAGraph.baseCompleteBipartite_bNum]; exact Nat.zero_lt_one
  let j₀ : Fin K.bNum := ⟨0, hKb⟩
  have hfit : (K.bClass j₀).ncard ≤ s.G.bDeficit := by
    rwa [KBDAGraph.baseCompleteBipartite_ncard_bClass]
  let G' := s.G.joinDistributeB K j₀ hfit
  have haPos' : 0 < G'.aNum := by
    dsimp [G']
    rw [KBDAGraph.joinDistributeB_aNum, KBDAGraph.baseCompleteBipartite_aNum]
    omega
  have hbPos' : 0 < G'.bNum := by
    dsimp [G']
    rw [KBDAGraph.joinDistributeB_bNum, KBDAGraph.baseCompleteBipartite_bNum]
    exact s.hbPos
  { G := G'
    lastIsB := false
    haPos := haPos'
    hbPos := hbPos'
    hno := KBDAGraph.joinDistributeB_not_hasIndepTransversal j₀ hfit s.hno
      (KBDAGraph.baseCompleteBipartite_not_hasIndepTransversal _ _ _ _ _ _ _ _ _ _ _ _)
    hcardA := by
      dsimp [G']
      rw [KBDAGraph.joinDistributeB_ncard_A, s.hcardA, KBDAGraph.baseCompleteBipartite_ncard_A,
        KBDAGraph.joinDistributeB_aNum, KBDAGraph.joinDistributeB_bNum,
        KBDAGraph.baseCompleteBipartite_aNum, KBDAGraph.baseCompleteBipartite_bNum]
      have ha1 := s.haPos
      have hb1 := s.hbPos
      rw [show s.G.aNum + 1 + (s.G.bNum + (1 - 1)) - 1 = s.G.aNum + s.G.bNum - 1 + 1 by omega,
        Nat.add_mul, one_mul]
    hcardB := by
      dsimp [G']
      rw [KBDAGraph.joinDistributeB_ncard_B, s.hcardB, KBDAGraph.baseCompleteBipartite_ncard_B,
        KBDAGraph.joinDistributeB_aNum, KBDAGraph.joinDistributeB_bNum,
        KBDAGraph.baseCompleteBipartite_aNum, KBDAGraph.baseCompleteBipartite_bNum]
      have ha1 := s.haPos
      have hb1 := s.hbPos
      rw [show s.G.aNum + 1 + (s.G.bNum + (1 - 1)) - 1 = s.G.aNum + s.G.bNum - 1 + 1 by omega,
        Nat.add_mul, one_mul]
    hlastB := fun h ↦ by cases h
    hlastA := fun _ ↦ by
      dsimp [G']
      rw [KBDAGraph.joinDistributeB_aDeficit, KBDAGraph.baseCompleteBipartite_aDeficit]
      omega }

private lemma phaseIStep31_aNum {k_A k_B D_A D_B : ℕ}
    (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B) (hDA_le_kB : D_A ≤ k_B) (hDB2_le_kA : 2 * D_B ≤ k_A)
    (s : PhaseIState k_A k_B D_A D_B) (hfit_b : D_A ≤ s.G.bDeficit) :
    (phaseIStep31 hDA hDB hDA_le_kB hDB2_le_kA s hfit_b).G.aNum = s.G.aNum + 1 := by
  dsimp [phaseIStep31]
  rw [KBDAGraph.joinDistributeB_aNum, KBDAGraph.baseCompleteBipartite_aNum]

private lemma phaseIStep31_aDeficit {k_A k_B D_A D_B : ℕ}
    (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B) (hDA_le_kB : D_A ≤ k_B) (hDB2_le_kA : 2 * D_B ≤ k_A)
    (s : PhaseIState k_A k_B D_A D_B) (hfit_b : D_A ≤ s.G.bDeficit) :
    (phaseIStep31 hDA hDB hDA_le_kB hDB2_le_kA s hfit_b).G.aDeficit =
      s.G.aDeficit + (k_A - D_B) := by
  dsimp [phaseIStep31]
  rw [KBDAGraph.joinDistributeB_aDeficit, KBDAGraph.baseCompleteBipartite_aDeficit]

private noncomputable def phaseIStep32 {k_A k_B D_A D_B : ℕ}
    (hDA : 1 ≤ D_A) (hDA_le_kB : D_A ≤ k_B) (hDB2_le_kA : 2 * D_B ≤ k_A)
    (s : PhaseIState k_A k_B D_A D_B)
    (ha_pos : 0 < s.G.aDeficit) (ha_lt : s.G.aDeficit < D_B) (hb_lt : s.G.bDeficit < D_A) :
    { H₀ : KBDAGraph k_A k_B D_A D_B //
      ¬ H₀.HasIndepTransversal ∧ H₀.aDeficit = 0 ∧ H₀.bDeficit < k_B ∧
        ∃ hbPos : 0 < H₀.bNum,
          (H₀.bClass ⟨H₀.bNum - 1, Nat.sub_lt hbPos Nat.one_pos⟩).ncard = D_A } :=
  let d_A := s.G.aDeficit
  let K' := KBDAGraph.baseCompleteBipartite k_A k_B D_A D_B d_A D_A
    ha_pos hDA (by omega) hDA_le_kB le_rfl ha_lt.le
  let hKa : 0 < K'.aNum := by rw [KBDAGraph.baseCompleteBipartite_aNum]; exact Nat.zero_lt_one
  let hKb : 0 < K'.bNum := by rw [KBDAGraph.baseCompleteBipartite_bNum]; exact Nat.zero_lt_one
  let i₀ : Fin K'.aNum := ⟨0, hKa⟩
  have hfit : (K'.aClass i₀).ncard ≤ s.G.aDeficit := by
    rw [KBDAGraph.baseCompleteBipartite_ncard_aClass]
  let H₀ := s.G.joinDistributeA K' i₀ hfit
  have hbPos' : 0 < H₀.bNum := by
    dsimp [H₀]; rw [KBDAGraph.joinDistributeA_bNum, KBDAGraph.baseCompleteBipartite_bNum]; omega
  ⟨H₀, KBDAGraph.joinDistributeA_not_hasIndepTransversal i₀ hfit s.hno
      (KBDAGraph.baseCompleteBipartite_not_hasIndepTransversal _ _ _ _ _ _ _ _ _ _ _ _),
    by
      dsimp [H₀]
      rw [KBDAGraph.joinDistributeA_aDeficit, KBDAGraph.baseCompleteBipartite_aDeficit]
      omega,
    by
      dsimp [H₀]
      rw [KBDAGraph.joinDistributeA_bDeficit, KBDAGraph.baseCompleteBipartite_bDeficit]
      omega,
    hbPos',
    by
      have hidx : Fin.cast (KBDAGraph.joinDistributeA_bNum s.G K' i₀ hfit).symm
          (Fin.natAdd s.G.bNum ⟨0, hKb⟩) =
          ⟨H₀.bNum - 1, Nat.sub_lt hbPos' Nat.one_pos⟩ := by
        apply Fin.ext
        dsimp [H₀]
        rw [KBDAGraph.joinDistributeA_bNum, KBDAGraph.baseCompleteBipartite_bNum]
        simp
      rw [← hidx, KBDAGraph.joinDistributeA_ncard_bClass_right,
        KBDAGraph.baseCompleteBipartite_ncard_bClass]⟩

private noncomputable def phaseILoop {k_A k_B D_A D_B t : ℕ}
    (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B) (ht : 1 ≤ t)
    (hDA_le_kB : D_A ≤ k_B) (hDB2_le_kA : 2 * D_B ≤ k_A)
    (hexcess : k_A * D_A + k_B * D_B = k_A * k_B + t)
    (s : PhaseIState k_A k_B D_A D_B) :
    { H₀ : KBDAGraph k_A k_B D_A D_B //
      ¬ H₀.HasIndepTransversal ∧ H₀.aDeficit = 0 ∧ H₀.bDeficit < k_B ∧
        ∃ hbPos : 0 < H₀.bNum,
          (H₀.bClass ⟨H₀.bNum - 1, Nat.sub_lt hbPos Nat.one_pos⟩).ncard = D_A } :=
  if h2 : D_B ≤ s.G.aDeficit then
    phaseILoop hDA hDB ht hDA_le_kB hDB2_le_kA hexcess
      (phaseIStep2 hDA hDB hDA_le_kB hDB2_le_kA s h2)
  else if h0 : s.G.aDeficit = 0 then
    let hc := phaseI_claim hDB ht hDA_le_kB hexcess s
    have hlastT : s.lastIsB = true := by
      cases hb : s.lastIsB
      · exfalso; exact h2 (h0 ▸ s.hlastA hb)
      · rfl
    ⟨s.G, s.hno, h0, hc.2.2.1, s.hbPos, s.hlastB hlastT⟩
  else if h31 : D_A ≤ s.G.bDeficit then
    phaseILoop hDA hDB ht hDA_le_kB hDB2_le_kA hexcess
      (phaseIStep31 hDA hDB hDA_le_kB hDB2_le_kA s h31)
  else
    phaseIStep32 hDA hDA_le_kB hDB2_le_kA s (Nat.pos_of_ne_zero h0) (by omega) (by omega)
termination_by (D_B * (k_B - D_A) + 1 - s.G.aNum) * k_A + s.G.aDeficit
decreasing_by
  · rw [phaseIStep2_aNum, phaseIStep2_aDeficit]
    omega
  · have hc := phaseI_claim hDB ht hDA_le_kB hexcess s
    have hle_mul : s.G.aNum * t ≤ D_B * (k_B - D_A) := by
      by_contra hgt
      have := hc.2.2.2 (Nat.lt_of_not_le hgt)
      omega
    have hle_a : s.G.aNum ≤ D_B * (k_B - D_A) := by
      calc s.G.aNum = s.G.aNum * 1 := (mul_one _).symm
        _ ≤ s.G.aNum * t := Nat.mul_le_mul_left _ ht
        _ ≤ D_B * (k_B - D_A) := hle_mul
    rw [phaseIStep31_aNum, phaseIStep31_aDeficit]
    set r := D_B * (k_B - D_A) + 1 - s.G.aNum
    have hr1 : 1 ≤ r := by dsimp [r]; omega
    have hsub : D_B * (k_B - D_A) + 1 - (s.G.aNum + 1) = r - 1 := by dsimp [r]; omega
    rw [hsub]
    have hmul_sub : (r - 1) * k_A + k_A = r * k_A := by
      calc (r - 1) * k_A + k_A = (r - 1 + 1) * k_A := by rw [Nat.add_mul, one_mul]
        _ = r * k_A := by rw [Nat.sub_add_cancel hr1]
    omega

/-- **Phase I** (`H0props`): under normalized parameters (`1 ≤ D_A, D_B, t`, `D_A ≤ k_B`,
`2 * D_B ≤ k_A`, `k_A * D_A + k_B * D_B = k_A * k_B + t`), produces `H₀` with no IT,
`aDeficit = 0`, `bDeficit < k_B`, and a `B`-class of size `D_A`. -/
theorem phaseI_props {k_A k_B D_A D_B t : ℕ}
    (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B) (ht : 1 ≤ t)
    (hDA_le_kB : D_A ≤ k_B) (hDB2_le_kA : 2 * D_B ≤ k_A)
    (hexcess : k_A * D_A + k_B * D_B = k_A * k_B + t) :
    ∃ H₀ : KBDAGraph k_A k_B D_A D_B,
      ¬ H₀.HasIndepTransversal ∧ H₀.aDeficit = 0 ∧ H₀.bDeficit < k_B ∧
        ∃ hbPos : 0 < H₀.bNum,
          (H₀.bClass ⟨H₀.bNum - 1, Nat.sub_lt hbPos Nat.one_pos⟩).ncard = D_A :=
  let res := phaseILoop hDA hDB ht hDA_le_kB hDB2_le_kA hexcess
    (phaseIInit hDA hDB hDA_le_kB hDB2_le_kA)
  ⟨res.1, res.2⟩

end PhaseI

section PhaseII

private noncomputable def phaseIILoop {k_A k_B D_A D_B : ℕ}
    (H₀ : KBDAGraph k_A k_B D_A D_B) (hno₀ : ¬ H₀.HasIndepTransversal)
    (ha₀ : H₀.aDeficit = 0) (hb₀ : H₀.bDeficit < k_B)
    (j₀ : Fin H₀.bNum) (hj₀ : (H₀.bClass j₀).ncard = D_A)
    (H₁ : KBDAGraph k_A k_B D_A D_B) (hno₁ : ¬ H₁.HasIndepTransversal)
    (ha₁ : H₁.aDeficit = 0) :
    { H : KBDAGraph k_A k_B D_A D_B //
      ¬ H.HasIndepTransversal ∧ H.aDeficit = 0 ∧ H.bDeficit ≤ D_A } :=
  if hle : H₁.bDeficit ≤ D_A then
    ⟨H₁, hno₁, ha₁, hle⟩
  else
    have hfit : (H₀.bClass j₀).ncard ≤ H₁.bDeficit := by omega
    let H₁' := H₁.joinDistributeB H₀ j₀ hfit
    have hno' : ¬ H₁'.HasIndepTransversal :=
      KBDAGraph.joinDistributeB_not_hasIndepTransversal j₀ hfit hno₁ hno₀
    have ha' : H₁'.aDeficit = 0 := by
      dsimp [H₁']; rw [KBDAGraph.joinDistributeB_aDeficit, ha₁, ha₀]
    phaseIILoop H₀ hno₀ ha₀ hb₀ j₀ hj₀ H₁' hno' ha'
termination_by H₁.bDeficit
decreasing_by
  have hadd := KBDAGraph.joinDistributeB_bDeficit_add H₁ H₀ j₀ hfit
  omega

/-- **Phase II**: given `H₀` with no IT, `aDeficit = 0`, `bDeficit < k_B`, and a `B`-class of size
`D_A`, iteratively joins copies of `H₀` until `H₁.bDeficit ≤ D_A` (decreasing `bDeficit` by
`k_B - H₀.bDeficit ≥ 1` per step). -/
theorem phaseII_props {k_A k_B D_A D_B : ℕ}
    {H₀ : KBDAGraph k_A k_B D_A D_B}
    (hno₀ : ¬ H₀.HasIndepTransversal) (ha₀ : H₀.aDeficit = 0)
    (hb₀ : H₀.bDeficit < k_B) (j₀ : Fin H₀.bNum) (hj₀ : (H₀.bClass j₀).ncard = D_A) :
    ∃ H₁ : KBDAGraph k_A k_B D_A D_B,
      ¬ H₁.HasIndepTransversal ∧ H₁.aDeficit = 0 ∧ H₁.bDeficit ≤ D_A :=
  let res := phaseIILoop H₀ hno₀ ha₀ hb₀ j₀ hj₀ H₀ hno₀ ha₀
  ⟨res.1, res.2⟩

end PhaseII

section PhaseIII

private lemma aDeficit_eq_of_unique_nonfull {k_A k_B D_A D_B : ℕ}
    (G : KBDAGraph k_A k_B D_A D_B) (i₀ : Fin G.aNum)
    (huniq : ∀ i : Fin G.aNum, i ≠ i₀ → (G.aClass i).ncard = k_A) :
    G.aDeficit = k_A - (G.aClass i₀).ncard := by
  classical
  rw [G.aDeficit_eq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hzero : ∑ i ∈ Finset.univ.erase i₀, (k_A - (G.aClass i).ncard) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [huniq i (Finset.ne_of_mem_erase hi), Nat.sub_self]
  rw [hzero, add_zero]

private noncomputable def phaseIIILoop {k_A k_B D_A D_B : ℕ}
    (hDB : 1 ≤ D_B) (hDB_kA : D_B ≤ k_A)
    (H₁' : KBDAGraph k_A k_B D_A D_B) (i₀ : Fin H₁'.aNum)
    (hno' : ¬ H₁'.HasIndepTransversal) (hb' : H₁'.bDeficit = 0)
    (hi₀_card : (H₁'.aClass i₀).ncard = D_B)
    (huniq' : ∀ i : Fin H₁'.aNum, i ≠ i₀ → (H₁'.aClass i).ncard = k_A)
    (G : KBDAGraph k_A k_B D_A D_B) (i_cur : Fin G.aNum)
    (hno : ¬ G.HasIndepTransversal) (hb : G.bDeficit = 0)
    (huniq : ∀ i : Fin G.aNum, i ≠ i_cur → (G.aClass i).ncard = k_A) :
    { H : KBDAGraph k_A k_B D_A D_B // H.IsFull ∧ ¬ H.HasIndepTransversal } :=
  if hzero : G.aDeficit = 0 then
    ⟨G, (KBDAGraph.isFull_iff G).mpr ⟨hzero, hb⟩, hno⟩
  else if hfit_cond : D_B ≤ G.aDeficit then
    have hfit : (H₁'.aClass i₀).ncard ≤ G.aDeficit := hi₀_card.symm ▸ hfit_cond
    let G' := G.joinDistributeA H₁' i₀ hfit
    let i_cur' : Fin G'.aNum := Fin.cast (KBDAGraph.joinDistributeA_aNum G H₁' i₀ hfit).symm
      (Fin.castAdd (H₁'.aNum - 1) i_cur)
    have hno_G' : ¬ G'.HasIndepTransversal :=
      KBDAGraph.joinDistributeA_not_hasIndepTransversal i₀ hfit hno hno'
    have hb_G' : G'.bDeficit = 0 := by
      dsimp [G']; rw [KBDAGraph.joinDistributeA_bDeficit, hb, hb']
    have huniq_G' : ∀ i : Fin G'.aNum, i ≠ i_cur' → (G'.aClass i).ncard = k_A := by
      intro i hine
      rcases KBDAGraph.fin_cast_add_cases (KBDAGraph.joinDistributeA_aNum G H₁' i₀ hfit) i with
        ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩
      · have hi₁ : i₁ ≠ i_cur := fun heq ↦ hine (by simp [i_cur', heq])
        exact KBDAGraph.joinDistributeA_ncard_aClass_left_eq_kA G H₁' i₀ hfit i₁
          (huniq i₁ hi₁)
      · rw [KBDAGraph.joinDistributeA_ncard_aClass_right]
        exact huniq' _ (KBDAGraph.finSuccAboveEquiv' i₀ i₂).2
    phaseIIILoop hDB hDB_kA H₁' i₀ hno' hb' hi₀_card huniq' G' i_cur' hno_G' hb_G' huniq_G'
  else
    let d := G.aDeficit
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hzero
    have hd_lt : d < D_B := Nat.lt_of_not_le hfit_cond
    have hd_le : d ≤ (H₁'.aClass i₀).ncard := hi₀_card.symm ▸ hd_lt.le
    let H₁'' := H₁'.shrinkSingleAClass i₀ d hd1 hd_le
    let i₀'' : Fin H₁''.aNum := Fin.cast
      (KBDAGraph.shrinkSingleAClass_aNum H₁' i₀ d hd1 hd_le).symm i₀
    have hfit'' : (H₁''.aClass i₀'').ncard ≤ G.aDeficit := by
      dsimp [H₁'', i₀'']
      rw [KBDAGraph.shrinkSingleAClass_ncard_aClass]
      simp [d]
    let Gf := G.joinDistributeA H₁'' i₀'' hfit''
    have hno_Gf : ¬ Gf.HasIndepTransversal :=
      KBDAGraph.joinDistributeA_not_hasIndepTransversal i₀'' hfit'' hno
        (KBDAGraph.shrinkSingleAClass_not_hasIndepTransversal H₁' i₀ d hd1 hd_le hno')
    have hb_Gf : Gf.bDeficit = 0 := by
      dsimp [Gf, H₁'']
      rw [KBDAGraph.joinDistributeA_bDeficit, KBDAGraph.shrinkSingleAClass_bDeficit, hb, hb']
    have ha_H₁' : H₁'.aDeficit = k_A - D_B := by
      rw [aDeficit_eq_of_unique_nonfull H₁' i₀ huniq', hi₀_card]
    have ha_H₁'' : H₁''.aDeficit = k_A - d := by
      dsimp [H₁'']
      rw [KBDAGraph.shrinkSingleAClass_aDeficit, ha_H₁', hi₀_card]
      omega
    have ha_Gf : Gf.aDeficit = 0 := by
      have hadd := KBDAGraph.joinDistributeA_aDeficit_add G H₁'' i₀'' hfit''
      dsimp [Gf]
      rw [ha_H₁''] at hadd
      dsimp [d] at hadd
      omega
    ⟨Gf, (KBDAGraph.isFull_iff Gf).mpr ⟨ha_Gf, hb_Gf⟩, hno_Gf⟩
termination_by G.aDeficit
decreasing_by
  have ha_H₁' : H₁'.aDeficit = k_A - D_B := by
    rw [aDeficit_eq_of_unique_nonfull H₁' i₀ huniq', hi₀_card]
  have hadd := KBDAGraph.joinDistributeA_aDeficit_add G H₁' i₀ hfit
  rw [ha_H₁'] at hadd
  omega

/-- Construct a full IT-free `(k_A, k_B, D_A, D_B)`-graph under normalized assumptions
(`1 ≤ D_A, D_B, t`, `D_A ≤ k_B`, `2 * D_B ≤ k_A`, `k_A * D_A + k_B * D_B = k_A * k_B + t`) via
Phases I, II, and III. -/
theorem exists_full_kbda_of_reduced {k_A k_B D_A D_B t : ℕ}
    (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B) (ht : 1 ≤ t)
    (hDA_le_kB : D_A ≤ k_B) (hDB2_le_kA : 2 * D_B ≤ k_A)
    (hexcess : k_A * D_A + k_B * D_B = k_A * k_B + t) :
    ∃ G : KBDAGraph k_A k_B D_A D_B, G.IsFull ∧ ¬ G.HasIndepTransversal := by
  obtain ⟨H₀, hno₀, ha₀, hb₀, hbPos₀, hj₀_card⟩ :=
    phaseI_props hDA hDB ht hDA_le_kB hDB2_le_kA hexcess
  obtain ⟨H₁, hno₁, ha₁, hb₁⟩ :=
    phaseII_props hno₀ ha₀ hb₀ ⟨H₀.bNum - 1, Nat.sub_lt hbPos₀ Nat.one_pos⟩ hj₀_card
  by_cases hb0 : H₁.bDeficit = 0
  · exact ⟨H₁, (KBDAGraph.isFull_iff H₁).mpr ⟨ha₁, hb0⟩, hno₁⟩
  · have hb_pos : 1 ≤ H₁.bDeficit := Nat.pos_of_ne_zero hb0
    have hDB_kA : D_B ≤ k_A := by omega
    let d_B := H₁.bDeficit
    let K' := KBDAGraph.baseCompleteBipartite k_A k_B D_A D_B D_B d_B
      hDB hb_pos hDB_kA (hb₁.trans hDA_le_kB) hb₁ le_rfl
    have hKa : 0 < K'.aNum := by rw [KBDAGraph.baseCompleteBipartite_aNum]; exact Nat.zero_lt_one
    have hKb : 0 < K'.bNum := by rw [KBDAGraph.baseCompleteBipartite_bNum]; exact Nat.zero_lt_one
    let j₀ : Fin K'.bNum := ⟨0, hKb⟩
    have hfit : (K'.bClass j₀).ncard ≤ H₁.bDeficit := by
      rw [KBDAGraph.baseCompleteBipartite_ncard_bClass]
    let H₁' := H₁.joinDistributeB K' j₀ hfit
    let i₀ : Fin H₁'.aNum := Fin.cast (KBDAGraph.joinDistributeB_aNum H₁ K' j₀ hfit).symm
      (Fin.natAdd H₁.aNum ⟨0, hKa⟩)
    have hno' : ¬ H₁'.HasIndepTransversal :=
      KBDAGraph.joinDistributeB_not_hasIndepTransversal j₀ hfit hno₁
        (KBDAGraph.baseCompleteBipartite_not_hasIndepTransversal _ _ _ _ _ _ _ _ _ _ _ _)
    have hb' : H₁'.bDeficit = 0 := by
      dsimp [H₁']
      rw [KBDAGraph.joinDistributeB_bDeficit, KBDAGraph.baseCompleteBipartite_bDeficit]
      omega
    have hi₀_card : (H₁'.aClass i₀).ncard = D_B := by
      have h := KBDAGraph.joinDistributeB_ncard_aClass_right H₁ K' j₀ hfit ⟨0, hKa⟩
      rw [KBDAGraph.baseCompleteBipartite_ncard_aClass] at h
      exact h
    have huniq' : ∀ i : Fin H₁'.aNum, i ≠ i₀ → (H₁'.aClass i).ncard = k_A := by
      intro i hine
      rcases KBDAGraph.fin_cast_add_cases (KBDAGraph.joinDistributeB_aNum H₁ K' j₀ hfit) i with
        ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩
      · rw [KBDAGraph.joinDistributeB_ncard_aClass_left]
        exact (H₁.aDeficit_eq_zero_iff.mp ha₁) i₁
      · exfalso
        have hK1 : K'.aNum = 1 :=
          KBDAGraph.baseCompleteBipartite_aNum _ _ _ _ _ _ _ _ _ _ _ _
        have hi₂ : i₂ = ⟨0, hKa⟩ := by
          apply Fin.ext
          have := i₂.isLt
          omega
        exact hine (by simp [i₀, hi₂])
    let res := phaseIIILoop hDB hDB_kA H₁' i₀ hno' hb' hi₀_card huniq'
      H₁' i₀ hno' hb' huniq'
    exact ⟨res.1, res.2⟩

/-- Full IT-free `(k_A, k_B, D_A, D_B)`-graph for arbitrary positive `k_A, k_B, D_A, D_B` with
`D_B / k_A + D_A / k_B > 1`. -/
theorem exists_full_kbda {k_A k_B D_A D_B : ℕ}
    (hkA : 1 ≤ k_A) (hkB : 1 ≤ k_B) (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B)
    (hratio : 1 < (D_B : ℝ) / k_A + (D_A : ℝ) / k_B) :
    ∃ G : KBDAGraph k_A k_B D_A D_B, G.IsFull ∧ ¬ G.HasIndepTransversal := by
  let P := reduceParams hkA hkB hDA hDB hratio
  obtain ⟨G', hfull', hno'⟩ := exists_full_kbda_of_reduced
    P.hDA' P.hDB' P.ht P.hDA_le_kB P.hDB_le_kA P.hexcess
  let res := liftFullKBDAGraph hkA hkB P G' hfull' hno'
  exact ⟨res.1, res.2⟩

end PhaseIII

section MainResults

private def exactDegPadGraph (k_A k_B D_A D_B : ℕ) :
    SimpleGraph ((Fin D_B × Fin k_A) ⊕ (Fin D_A × Fin k_B)) :=
  SimpleGraph.mk
    (fun x y ↦ match x, y with
      | .inl (_, a), .inr (_, b) => a.1 = 0 ∧ b.1 = 0
      | .inr (_, b), .inl (_, a) => a.1 = 0 ∧ b.1 = 0
      | _, _ => False)
    ⟨by rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩) h <;> simp_all⟩
    ⟨by rintro (⟨_, _⟩ | ⟨_, _⟩) h <;> simp at h⟩

private lemma exactDegPadGraph_adj_inl_inr {k_A k_B D_A D_B : ℕ}
    (i : Fin D_B) (a : Fin k_A) (j : Fin D_A) (b : Fin k_B) :
    (exactDegPadGraph k_A k_B D_A D_B).Adj (.inl (i, a)) (.inr (j, b)) ↔
      a.1 = 0 ∧ b.1 = 0 := by
  rfl

private lemma exactDegPad_bipartiteCover {k_A k_B D_A D_B : ℕ}
    (hkA : 1 ≤ k_A) (hkB : 1 ≤ k_B) (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B) :
    let V := Fin D_B ⊕ Fin D_A
    let W := (Fin D_B × Fin k_A) ⊕ (Fin D_A × Fin k_B)
    let H := exactDegPadGraph k_A k_B D_A D_B
    let G := completeBipartiteGraph (Fin D_B) (Fin D_A)
    let A_G : Set V := Set.range Sum.inl
    let B_G : Set V := Set.range Sum.inr
    let A_H : Set W := Set.range Sum.inl
    let B_H : Set W := Set.range Sum.inr
    let L : V → Set W := Sum.elim
      (fun i ↦ Set.range (fun a : Fin k_A ↦ Sum.inl (i, a)))
      (fun j ↦ Set.range (fun b : Fin k_B ↦ Sum.inr (j, b)))
    H.IsBipartiteCoverGraph G A_G B_G A_H B_H L ∧
      (∀ x ∈ A_H, (H.neighborSet x).ncard ≤ D_A) ∧
      (∃ x ∈ A_H, (H.neighborSet x).ncard = D_A) ∧
      (∀ y ∈ B_H, (H.neighborSet y).ncard ≤ D_B) ∧
      (∃ y ∈ B_H, (H.neighborSet y).ncard = D_B) ∧
      (∀ v ∈ A_G, (L v).ncard = k_A) ∧
      (∀ w ∈ B_G, (L w).ncard = k_B) := by
  intro V W H G A_G B_G A_H B_H L
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isBipartiteCoverGraph_iff, isCoverGraph_iff, isPartitionMap_iff]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (i₁ | j₁) (i₂ | j₂) hne
      · refine Set.disjoint_left.mpr fun _ ⟨a₁, h1⟩ ⟨a₂, h2⟩ ↦ ?_
        have := Sum.inl.inj (h1.trans h2.symm)
        exact hne (congrArg (fun p ↦ Sum.inl p.1) this)
      · exact Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)
      · exact Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ Sum.inr_ne_inl (h1.trans h2.symm)
      · refine Set.disjoint_left.mpr fun _ ⟨b₁, h1⟩ ⟨b₂, h2⟩ ↦ ?_
        have := Sum.inr.inj (h1.trans h2.symm)
        exact hne (congrArg (fun p ↦ Sum.inr p.1) this)
    · rintro (i | j)
      · exact ⟨.inl (i, ⟨0, hkA⟩), ⟨0, hkA⟩, rfl⟩
      · exact ⟨.inr (j, ⟨0, hkB⟩), ⟨0, hkB⟩, rfl⟩
    · ext (⟨i, a⟩ | ⟨j, b⟩) <;> simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      · exact ⟨.inl i, a, rfl⟩
      · exact ⟨.inr j, b, rfl⟩
    · rintro (i₁ | j₁) (i₂ | j₂) huv _ hx _ hy hadj
      · rcases hx with ⟨a₁, rfl⟩; rcases hy with ⟨a₂, rfl⟩
        simp [H, exactDegPadGraph] at hadj
      · exact huv (by simp [G])
      · exact huv (by simp [G])
      · rcases hx with ⟨b₁, rfl⟩; rcases hy with ⟨b₂, rfl⟩
        simp [H, exactDegPadGraph] at hadj
    · exact IsBipartiteWith.completeBipartiteGraph (Fin D_B) (Fin D_A)
    · ext (i | j) <;> simp [A_G, B_G]
    · refine ⟨Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm),
        ?_⟩
      rintro (⟨i, a⟩ | ⟨j, b⟩) (⟨i', a'⟩ | ⟨j', b'⟩) hadj
      · simp [H, exactDegPadGraph] at hadj
      · exact .inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      · exact .inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      · simp [H, exactDegPadGraph] at hadj
    · ext (⟨i, a⟩ | ⟨j, b⟩) <;> simp [A_H, B_H]
    · rintro _ ⟨i, rfl⟩ _ ⟨a, rfl⟩; exact ⟨(i, a), rfl⟩
    · rintro _ ⟨j, rfl⟩ _ ⟨b, rfl⟩; exact ⟨(j, b), rfl⟩
  · rintro _ ⟨⟨i, a⟩, rfl⟩
    by_cases ha : a.1 = 0
    · have hset : H.neighborSet (.inl (i, a)) =
          Set.range (fun j : Fin D_A ↦ Sum.inr (j, ⟨0, hkB⟩)) := by
        ext (⟨i', a'⟩ | ⟨j', b'⟩)
        · simp [H, exactDegPadGraph]
        · simp only [mem_neighborSet, H, exactDegPadGraph_adj_inl_inr, ha, true_and,
            Set.mem_range, Sum.inr.injEq, Prod.ext_iff, Fin.ext_iff]
          exact ⟨fun hb ↦ ⟨j', rfl, hb.symm⟩, fun ⟨_, _, hb⟩ ↦ by rw [← hb]⟩
      rw [hset, Set.ncard_range_of_injective (fun j₁ j₂ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1),
        Nat.card_fin]
    · have hset : H.neighborSet (.inl (i, a)) = ∅ := by
        ext (⟨i', a'⟩ | ⟨j', b'⟩)
        · simp [H, exactDegPadGraph]
        · simp [H, exactDegPadGraph_adj_inl_inr, ha]
      rw [hset, Set.ncard_empty]; exact Nat.zero_le _
  · refine ⟨.inl (⟨0, hDB⟩, ⟨0, hkA⟩), ⟨_, rfl⟩, ?_⟩
    have hset : H.neighborSet (.inl (⟨0, hDB⟩, ⟨0, hkA⟩)) =
        Set.range (fun j : Fin D_A ↦ Sum.inr (j, ⟨0, hkB⟩)) := by
      ext (⟨i', a'⟩ | ⟨j', b'⟩)
      · simp [H, exactDegPadGraph]
      · simp only [mem_neighborSet, H, exactDegPadGraph_adj_inl_inr, true_and, Set.mem_range,
          Sum.inr.injEq, Prod.ext_iff, Fin.ext_iff]
        exact ⟨fun hb ↦ ⟨j', rfl, hb.symm⟩, fun ⟨_, _, hb⟩ ↦ hb.symm⟩
    rw [hset, Set.ncard_range_of_injective (fun j₁ j₂ h ↦ (Prod.mk.inj (Sum.inr.inj h)).1),
      Nat.card_fin]
  · rintro _ ⟨⟨j, b⟩, rfl⟩
    by_cases hb : b.1 = 0
    · have hset : H.neighborSet (.inr (j, b)) =
          Set.range (fun i : Fin D_B ↦ Sum.inl (i, ⟨0, hkA⟩)) := by
        ext (⟨i', a'⟩ | ⟨j', b'⟩)
        · simp only [mem_neighborSet]
          change (exactDegPadGraph k_A k_B D_A D_B).Adj (.inr (j, b)) (.inl (i', a')) ↔ _
          rw [SimpleGraph.adj_comm, exactDegPadGraph_adj_inl_inr]
          simp only [hb, and_true, Set.mem_range, Sum.inl.injEq, Prod.ext_iff, Fin.ext_iff]
          exact ⟨fun ha ↦ ⟨i', rfl, ha.symm⟩, fun ⟨_, _, ha⟩ ↦ by rw [← ha]⟩
        · simp [H, exactDegPadGraph]
      rw [hset, Set.ncard_range_of_injective (fun i₁ i₂ h ↦ (Prod.mk.inj (Sum.inl.inj h)).1),
        Nat.card_fin]
    · have hset : H.neighborSet (.inr (j, b)) = ∅ := by
        ext (⟨i', a'⟩ | ⟨j', b'⟩)
        · change (exactDegPadGraph k_A k_B D_A D_B).Adj (.inr (j, b)) (.inl (i', a')) ↔ False
          rw [SimpleGraph.adj_comm, exactDegPadGraph_adj_inl_inr]
          simp [hb]
        · simp [H, exactDegPadGraph]
      rw [hset, Set.ncard_empty]; exact Nat.zero_le _
  · refine ⟨.inr (⟨0, hDA⟩, ⟨0, hkB⟩), ⟨_, rfl⟩, ?_⟩
    have hset : H.neighborSet (.inr (⟨0, hDA⟩, ⟨0, hkB⟩)) =
        Set.range (fun i : Fin D_B ↦ Sum.inl (i, ⟨0, hkA⟩)) := by
      ext (⟨i', a'⟩ | ⟨j', b'⟩)
      · change (exactDegPadGraph k_A k_B D_A D_B).Adj
            (.inr (⟨0, hDA⟩, ⟨0, hkB⟩)) (.inl (i', a')) ↔ _
        rw [SimpleGraph.adj_comm, exactDegPadGraph_adj_inl_inr]
        simp only [and_true, Set.mem_range, Sum.inl.injEq, Prod.ext_iff, Fin.ext_iff]
        exact ⟨fun ha ↦ ⟨i', rfl, ha.symm⟩, fun ⟨_, _, ha⟩ ↦ ha.symm⟩
      · simp [H, exactDegPadGraph]
    rw [hset, Set.ncard_range_of_injective (fun i₁ i₂ h ↦ (Prod.mk.inj (Sum.inl.inj h)).1),
      Nat.card_fin]
  · rintro _ ⟨i, rfl⟩
    rw [show L (.inl i) = Set.range (fun a : Fin k_A ↦ Sum.inl (i, a)) from rfl,
      Set.ncard_range_of_injective (fun a₁ a₂ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2),
      Nat.card_fin]
  · rintro _ ⟨j, rfl⟩
    rw [show L (.inr j) = Set.range (fun b : Fin k_B ↦ Sum.inr (j, b)) from rfl,
      Set.ncard_range_of_injective (fun b₁ b₂ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2),
      Nat.card_fin]

private lemma sum_bipartiteCoverGraph {V₁ W₁ V₂ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {A_G1 B_G1 : Set V₁} {A_G2 B_G2 : Set V₂}
    {A_H1 B_H1 : Set W₁} {A_H2 B_H2 : Set W₂}
    {L₁ : V₁ → Set W₁} {L₂ : V₂ → Set W₂}
    (h1 : H₁.IsBipartiteCoverGraph G₁ A_G1 B_G1 A_H1 B_H1 L₁)
    (h2 : H₂.IsBipartiteCoverGraph G₂ A_G2 B_G2 A_H2 B_H2 L₂) :
    (H₁ ⊕g H₂).IsBipartiteCoverGraph (G₁ ⊕g G₂)
      (Sum.inl '' A_G1 ∪ Sum.inr '' A_G2) (Sum.inl '' B_G1 ∪ Sum.inr '' B_G2)
      (Sum.inl '' A_H1 ∪ Sum.inr '' A_H2) (Sum.inl '' B_H1 ∪ Sum.inr '' B_H2)
      (Sum.elim (fun v ↦ Sum.inl '' L₁ v) (fun w ↦ Sum.inr '' L₂ w)) := by
  have hc1 := isBipartiteCoverGraph_iff.mp h1
  have hc2 := isBipartiteCoverGraph_iff.mp h2
  have hp1 := hc1.1.isPartitionMap
  have hp2 := hc2.1.isPartitionMap
  rw [isBipartiteCoverGraph_iff, isCoverGraph_iff, isPartitionMap_iff]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, sum_isBipartiteWith hc1.2.1 hc2.2.1, ?_,
    sum_isBipartiteWith hc1.2.2.2.1 hc2.2.2.2.1, ?_, ?_, ?_⟩
  · rintro (v₁ | v₂) (w₁ | w₂) hne
    · exact Set.disjoint_image_of_injective Sum.inl_injective
        (hp1.pairwiseDisjoint (fun h ↦ hne (congrArg Sum.inl h)))
    · exact Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)
    · exact Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Sum.inr_ne_inl (h1.trans h2.symm)
    · exact Set.disjoint_image_of_injective Sum.inr_injective
        (hp2.pairwiseDisjoint (fun h ↦ hne (congrArg Sum.inr h)))
  · rintro (v | w)
    · exact (hp1.nonempty v).image Sum.inl
    · exact (hp2.nonempty w).image Sum.inr
  · ext (x | y) <;> simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    · obtain ⟨v, hv, _⟩ := hp1.existsUnique_mem x
      exact ⟨.inl v, x, hv, rfl⟩
    · obtain ⟨w, hw, _⟩ := hp2.existsUnique_mem y
      exact ⟨.inr w, y, hw, rfl⟩
  · rintro (v₁ | v₂) (w₁ | w₂) huv _ hx _ hy hadj
    · rcases hx with ⟨x₁, hx₁, rfl⟩; rcases hy with ⟨y₁, hy₁, rfl⟩
      rw [sum_adj_inl] at hadj
      exact (isCoverGraph_iff.mp hc1.1).2 (fun h ↦ huv (sum_adj_inl.mpr h)) x₁ hx₁ y₁ hy₁ hadj
    · rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩
      simp at hadj
    · rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩
      simp at hadj
    · rcases hx with ⟨x₂, hx₂, rfl⟩; rcases hy with ⟨y₂, hy₂, rfl⟩
      rw [sum_adj_inr] at hadj
      exact (isCoverGraph_iff.mp hc2.1).2 (fun h ↦ huv (sum_adj_inr.mpr h)) x₂ hx₂ y₂ hy₂ hadj
  · ext (v | w) <;> [rcases hc1.2.2.1 ▸ Set.mem_univ v with h | h;
      rcases hc2.2.2.1 ▸ Set.mem_univ w with h | h] <;> simp [h]
  · ext (x | y) <;> [rcases hc1.2.2.2.2.1 ▸ Set.mem_univ x with h | h;
      rcases hc2.2.2.2.2.1 ▸ Set.mem_univ y with h | h] <;> simp [h]
  · rintro (v | w) hmem
    · have hv : v ∈ A_G1 := by simpa using hmem
      exact Set.Subset.trans (Set.image_mono (hc1.2.2.2.2.2.1 v hv)) Set.subset_union_left
    · have hw : w ∈ A_G2 := by simpa using hmem
      exact Set.Subset.trans (Set.image_mono (hc2.2.2.2.2.2.1 w hw)) Set.subset_union_right
  · rintro (v | w) hmem
    · have hv : v ∈ B_G1 := by simpa using hmem
      exact Set.Subset.trans (Set.image_mono (hc1.2.2.2.2.2.2 v hv)) Set.subset_union_left
    · have hw : w ∈ B_G2 := by simpa using hmem
      exact Set.Subset.trans (Set.image_mono (hc2.2.2.2.2.2.2 w hw)) Set.subset_union_right

private lemma not_hasIndepTransversal_sum_left {V₁ W₁ V₂ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {L₁ : V₁ → Set W₁} {L₂ : V₂ → Set W₂}
    (hL₁ : IsPartitionMap L₁) (hL₂ : IsPartitionMap L₂)
    (hno : ¬ H₁.HasIndepTransversal L₁) :
    ¬ (H₁ ⊕g H₂).HasIndepTransversal
      (Sum.elim (fun v ↦ Sum.inl '' L₁ v) (fun w ↦ Sum.inr '' L₂ w)) := by
  classical
  have hdisj : Pairwise fun p₁ p₂ : V₁ ⊕ V₂ ↦
      Disjoint (Sum.elim (fun v ↦ Sum.inl '' L₁ v) (fun w ↦ Sum.inr '' L₂ w) p₁)
        (Sum.elim (fun v ↦ Sum.inl '' L₁ v) (fun w ↦ Sum.inr '' L₂ w) p₂) := by
    rintro (v₁ | w₁) (v₂ | w₂) hne
    · exact Set.disjoint_image_of_injective Sum.inl_injective
        (hL₁.pairwiseDisjoint (fun h ↦ hne (congrArg Sum.inl h)))
    · exact Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)
    · exact Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Sum.inr_ne_inl (h1.trans h2.symm)
    · exact Set.disjoint_image_of_injective Sum.inr_injective
        (hL₂.pairwiseDisjoint (fun h ↦ hne (congrArg Sum.inr h)))
  rw [hasIndepTransversal_iff_exists_choice hdisj]
  rintro ⟨f, hfmem, hfindep⟩
  have hleft : ∀ v : V₁, ∃ x ∈ L₁ v, f (.inl v) = Sum.inl x := fun v ↦ by
    obtain ⟨x, hx, hfx⟩ := hfmem (.inl v)
    exact ⟨x, hx, hfx.symm⟩
  choose g hgmem hgeq using hleft
  apply hno
  refine (hasIndepTransversal_iff_exists_choice hL₁.pairwiseDisjoint).mpr ⟨g, hgmem, ?_⟩
  intro v₁ v₂ hadj
  exact hfindep (i := .inl v₁) (j := .inl v₂) (by rw [hgeq v₁, hgeq v₂, sum_adj_inl]; exact hadj)

private lemma ulift_bipartiteCover.{u, v} {V₀ : Type} {W₀ : Type}
    {H₀ : SimpleGraph W₀} {G₀ : SimpleGraph V₀}
    {A_G0 B_G0 : Set V₀} {A_H0 B_H0 : Set W₀} {L₀ : V₀ → Set W₀}
    (hcov : H₀.IsBipartiteCoverGraph G₀ A_G0 B_G0 A_H0 B_H0 L₀) :
    let H : SimpleGraph (ULift.{v} W₀) := H₀.comap ULift.down
    let G : SimpleGraph (ULift.{u} V₀) := G₀.comap ULift.down
    H.IsBipartiteCoverGraph G (ULift.up '' A_G0) (ULift.up '' B_G0)
      (ULift.up '' A_H0) (ULift.up '' B_H0) (fun v ↦ ULift.up '' L₀ v.down) := by
  intro H G
  have hc := isBipartiteCoverGraph_iff.mp hcov
  have hp := hc.1.isPartitionMap
  rw [isBipartiteCoverGraph_iff, isCoverGraph_iff, isPartitionMap_iff]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    exact Set.disjoint_image_of_injective ULift.up_injective
      (hp.pairwiseDisjoint fun h ↦ huv (ULift.down_injective h))
  · intro u; exact (hp.nonempty u.down).image ULift.up
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨v₀, hv₀, _⟩ := hp.existsUnique_mem x.down
    exact ⟨ULift.up v₀, x.down, hv₀, rfl⟩
  · intro u v huv _ hx _ hy hadj
    rcases hx with ⟨x₀, hx₀, rfl⟩; rcases hy with ⟨y₀, hy₀, rfl⟩
    exact (isCoverGraph_iff.mp hc.1).2 huv x₀ hx₀ y₀ hy₀ hadj
  · refine ⟨Set.disjoint_image_of_injective ULift.up_injective hc.2.1.disjoint, ?_⟩
    intro u v hadj
    rcases hc.2.1.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact .inl ⟨⟨u.down, hu, rfl⟩, ⟨v.down, hv, rfl⟩⟩
    · exact .inr ⟨⟨u.down, hu, rfl⟩, ⟨v.down, hv, rfl⟩⟩
  · ext u; simp only [Set.mem_union, Set.mem_image, Set.mem_univ, iff_true]
    have hu : u.down ∈ A_G0 ∪ B_G0 := by rw [hc.2.2.1]; trivial
    rcases hu with h | h
    · exact Or.inl ⟨u.down, h, rfl⟩
    · exact Or.inr ⟨u.down, h, rfl⟩
  · refine ⟨Set.disjoint_image_of_injective ULift.up_injective hc.2.2.2.1.disjoint, ?_⟩
    intro x y hadj
    rcases hc.2.2.2.1.mem_of_adj hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact .inl ⟨⟨x.down, hx, rfl⟩, ⟨y.down, hy, rfl⟩⟩
    · exact .inr ⟨⟨x.down, hx, rfl⟩, ⟨y.down, hy, rfl⟩⟩
  · ext x; simp only [Set.mem_union, Set.mem_image, Set.mem_univ, iff_true]
    have hx : x.down ∈ A_H0 ∪ B_H0 := by rw [hc.2.2.2.2.1]; trivial
    rcases hx with h | h
    · exact Or.inl ⟨x.down, h, rfl⟩
    · exact Or.inr ⟨x.down, h, rfl⟩
  · rintro _ ⟨v₀, hv₀, rfl⟩
    exact Set.image_mono (hc.2.2.2.2.2.1 v₀ hv₀)
  · rintro _ ⟨w₀, hw₀, rfl⟩
    exact Set.image_mono (hc.2.2.2.2.2.2 w₀ hw₀)

/-- **Sharpness Theorem** (`thm:sharp`): for positive integers `k_A, k_B, D_A, D_B` with
`D_B / k_A + D_A / k_B > 1`, there exists a finite bipartite-cover graph `H = H(A, B, G, L)`
(universe-polymorphic in `V : Type u` and `W : Type v`) with degrees at most `D_A` in `A_H` and
`D_B` in `B_H`, part sizes equal to `k_A` on `A_G` and `k_B` on `B_G`, and no independent
transversal. -/
theorem thm_sharp.{u, v} {k_A k_B D_A D_B : ℕ}
    (hkA : 1 ≤ k_A) (hkB : 1 ≤ k_B) (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B)
    (hratio : 1 < (D_B : ℝ) / k_A + (D_A : ℝ) / k_B) :
    ∃ (V : Type u) (W : Type v) (_ : Finite V) (_ : Fintype W)
      (H : SimpleGraph W) (_ : DecidableRel H.Adj) (G : SimpleGraph V)
      (A_G B_G : Set V) (A_H B_H : Set W) (L : V → Set W),
      H.IsBipartiteCoverGraph G A_G B_G A_H B_H L ∧
        (∀ x ∈ A_H, H.degree x ≤ D_A) ∧
        (∀ y ∈ B_H, H.degree y ≤ D_B) ∧
        (∀ v ∈ A_G, (L v).ncard = k_A) ∧
        (∀ w ∈ B_G, (L w).ncard = k_B) ∧
        ¬ H.HasIndepTransversal L := by
  classical
  obtain ⟨K, hfull, hno⟩ := exists_full_kbda hkA hkB hDA hDB hratio
  have hfinW := K.finiteW
  cases nonempty_fintype K.W
  let V₀ := Fin K.aNum ⊕ Fin K.bNum
  let W₀ := K.W
  let H₀ := K.H
  let G₀ := minCoveredGraph K.H K.partitionMap
  let L₀ := K.partitionMap
  let V := ULift.{u} V₀
  let W := ULift.{v} W₀
  let H : SimpleGraph W := H₀.comap ULift.down
  let G : SimpleGraph V := G₀.comap ULift.down
  let eW : H₀ ≃g H := ⟨Equiv.ulift.symm, Iff.rfl⟩
  have hcov₀ := K.toBipartiteCoverGraph
  have hcov := ulift_bipartiteCover.{u, v} hcov₀
  have hfull_eq := (K.isFull_iff_forall_ncard_eq).mp hfull
  refine ⟨V, W, inferInstance, inferInstance, H, inferInstance, G,
    ULift.up '' Set.range Sum.inl, ULift.up '' Set.range Sum.inr,
    ULift.up '' K.A, ULift.up '' K.B, fun v ↦ ULift.up '' L₀ v.down,
    hcov, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [show ULift.up x = eW x from rfl, SimpleGraph.Iso.degree_eq eW x]
    exact K.degree_A_le hx
  · rintro _ ⟨y, hy, rfl⟩
    rw [show ULift.up y = eW y from rfl, SimpleGraph.Iso.degree_eq eW y]
    exact K.degree_B_le hy
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [Set.ncard_image_of_injective _ ULift.up_injective]
    simpa [L₀] using hfull_eq.1 i
  · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [Set.ncard_image_of_injective _ ULift.up_injective]
    simpa [L₀] using hfull_eq.2 j
  · have hno₀ : ¬ H₀.HasIndepTransversal L₀ := by
      rwa [← K.hasIndepTransversal_iff]
    rw [SimpleGraph.Iso.hasIndepTransversal_iff eW L₀] at hno₀
    intro hit
    apply hno₀
    exact (hasIndepTransversal_comp_equiv_iff (Equiv.ulift : V ≃ V₀)).mp hit

/-- Exact maximum-degree refinement of `thm_sharp`: additionally ensures that maximum degrees
`D_A` in `A_H` and `D_B` in `B_H` are actually attained, by taking the disjoint union with a
padded complete bipartite graph `K_{D_B, D_A}`. -/
theorem thm_sharp_exact_maxDegree.{u, v} {k_A k_B D_A D_B : ℕ}
    (hkA : 1 ≤ k_A) (hkB : 1 ≤ k_B) (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B)
    (hratio : 1 < (D_B : ℝ) / k_A + (D_A : ℝ) / k_B) :
    ∃ (V : Type u) (W : Type v) (_ : Finite V) (_ : Fintype W)
      (H : SimpleGraph W) (_ : DecidableRel H.Adj) (G : SimpleGraph V)
      (A_G B_G : Set V) (A_H B_H : Set W) (L : V → Set W),
      H.IsBipartiteCoverGraph G A_G B_G A_H B_H L ∧
        ((∀ x ∈ A_H, H.degree x ≤ D_A) ∧ ∃ x ∈ A_H, H.degree x = D_A) ∧
        ((∀ y ∈ B_H, H.degree y ≤ D_B) ∧ ∃ y ∈ B_H, H.degree y = D_B) ∧
        (∀ v ∈ A_G, (L v).ncard = k_A) ∧
        (∀ w ∈ B_G, (L w).ncard = k_B) ∧
        ¬ H.HasIndepTransversal L := by
  obtain ⟨V₁, W₁, hfinV₁, hfinW₁, H₁, hdec₁, G₁, A_G1, B_G1, A_H1, B_H1, L₁,
    hcov₁, hdegA₁, hdegB₁, hsizeA₁, hsizeB₁, hno₁⟩ :=
    thm_sharp.{0, 0} hkA hkB hDA hDB hratio
  have : Finite V₁ := hfinV₁
  have : Fintype W₁ := hfinW₁
  have : DecidableRel H₁.Adj := hdec₁
  have hncA₁ : ∀ x ∈ A_H1, (H₁.neighborSet x).ncard ≤ D_A := fun x hx ↦ by
    rw [H₁.ncard_neighborSet]; convert hdegA₁ x hx
  have hncB₁ : ∀ y ∈ B_H1, (H₁.neighborSet y).ncard ≤ D_B := fun y hy ↦ by
    rw [H₁.ncard_neighborSet]; convert hdegB₁ y hy
  classical
  cases nonempty_fintype V₁
  obtain ⟨hcov₂, hdegA₂, ⟨x₂, hx₂A, hx₂deg⟩, hdegB₂, ⟨y₂, hy₂B, hy₂deg⟩, hsizeA₂, hsizeB₂⟩ :=
    exactDegPad_bipartiteCover hkA hkB hDA hDB
  let H₀ := H₁ ⊕g exactDegPadGraph k_A k_B D_A D_B
  let G₀ := G₁ ⊕g completeBipartiteGraph (Fin D_B) (Fin D_A)
  let A_G0 : Set (V₁ ⊕ (Fin D_B ⊕ Fin D_A)) := Sum.inl '' A_G1 ∪ Sum.inr '' Set.range Sum.inl
  let B_G0 : Set (V₁ ⊕ (Fin D_B ⊕ Fin D_A)) := Sum.inl '' B_G1 ∪ Sum.inr '' Set.range Sum.inr
  let A_H0 : Set (W₁ ⊕ ((Fin D_B × Fin k_A) ⊕ (Fin D_A × Fin k_B))) :=
    Sum.inl '' A_H1 ∪ Sum.inr '' Set.range Sum.inl
  let B_H0 : Set (W₁ ⊕ ((Fin D_B × Fin k_A) ⊕ (Fin D_A × Fin k_B))) :=
    Sum.inl '' B_H1 ∪ Sum.inr '' Set.range Sum.inr
  let L₂ : Fin D_B ⊕ Fin D_A → Set ((Fin D_B × Fin k_A) ⊕ (Fin D_A × Fin k_B)) :=
    Sum.elim (fun i ↦ Set.range (fun a : Fin k_A ↦ Sum.inl (i, a)))
      (fun j ↦ Set.range (fun b : Fin k_B ↦ Sum.inr (j, b)))
  let L₀ := Sum.elim (fun v ↦ Sum.inl '' L₁ v) (fun w ↦ Sum.inr '' L₂ w)
  have hcov₀ := sum_bipartiteCoverGraph hcov₁ hcov₂
  have hno₀ : ¬ H₀.HasIndepTransversal L₀ :=
    not_hasIndepTransversal_sum_left hcov₁.isCoverGraph.isPartitionMap
      hcov₂.isCoverGraph.isPartitionMap hno₁
  let V := ULift.{u} (V₁ ⊕ (Fin D_B ⊕ Fin D_A))
  let W := ULift.{v} (W₁ ⊕ ((Fin D_B × Fin k_A) ⊕ (Fin D_A × Fin k_B)))
  let H : SimpleGraph W := H₀.comap ULift.down
  let G : SimpleGraph V := G₀.comap ULift.down
  let eW : H₀ ≃g H := ⟨Equiv.ulift.symm, Iff.rfl⟩
  refine ⟨V, W, inferInstance, inferInstance, H, inferInstance, G,
    ULift.up '' A_G0, ULift.up '' B_G0, ULift.up '' A_H0, ULift.up '' B_H0,
    fun v ↦ ULift.up '' L₀ v.down, ulift_bipartiteCover.{u, v} hcov₀,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨(x | x), hx, rfl⟩
    · rw [show ULift.up (.inl x) = eW (.inl x) from rfl, SimpleGraph.Iso.degree_eq eW (.inl x),
        ← H₀.ncard_neighborSet, neighborSet_sum_inl,
        Set.ncard_image_of_injective _ Sum.inl_injective]
      exact hncA₁ x (by simpa [A_H0] using hx)
    · rw [show ULift.up (.inr x) = eW (.inr x) from rfl, SimpleGraph.Iso.degree_eq eW (.inr x),
        ← H₀.ncard_neighborSet, neighborSet_sum_inr,
        Set.ncard_image_of_injective _ Sum.inr_injective]
      exact hdegA₂ x (by simpa [A_H0] using hx)
  · refine ⟨eW (.inr x₂), ⟨.inr x₂, Set.mem_union_right _ ⟨x₂, hx₂A, rfl⟩, rfl⟩, ?_⟩
    rw [SimpleGraph.Iso.degree_eq eW (.inr x₂), ← H₀.ncard_neighborSet, neighborSet_sum_inr,
      Set.ncard_image_of_injective _ Sum.inr_injective]
    exact hx₂deg
  · rintro _ ⟨(y | y), hy, rfl⟩
    · rw [show ULift.up (.inl y) = eW (.inl y) from rfl, SimpleGraph.Iso.degree_eq eW (.inl y),
        ← H₀.ncard_neighborSet, neighborSet_sum_inl,
        Set.ncard_image_of_injective _ Sum.inl_injective]
      exact hncB₁ y (by simpa [B_H0] using hy)
    · rw [show ULift.up (.inr y) = eW (.inr y) from rfl, SimpleGraph.Iso.degree_eq eW (.inr y),
        ← H₀.ncard_neighborSet, neighborSet_sum_inr,
        Set.ncard_image_of_injective _ Sum.inr_injective]
      exact hdegB₂ y (by simpa [B_H0] using hy)
  · refine ⟨eW (.inr y₂), ⟨.inr y₂, Set.mem_union_right _ ⟨y₂, hy₂B, rfl⟩, rfl⟩, ?_⟩
    rw [SimpleGraph.Iso.degree_eq eW (.inr y₂), ← H₀.ncard_neighborSet, neighborSet_sum_inr,
      Set.ncard_image_of_injective _ Sum.inr_injective]
    exact hy₂deg
  · rintro _ ⟨(v | w), hv, rfl⟩
    · rw [Set.ncard_image_of_injective _ ULift.up_injective]
      dsimp [L₀]
      rw [Set.ncard_image_of_injective _ Sum.inl_injective]
      exact hsizeA₁ v (by simpa [A_G0] using hv)
    · rw [Set.ncard_image_of_injective _ ULift.up_injective]
      dsimp [L₀]
      rw [Set.ncard_image_of_injective _ Sum.inr_injective]
      exact hsizeA₂ w (by simpa [A_G0] using hv)
  · rintro _ ⟨(v | w), hw, rfl⟩
    · rw [Set.ncard_image_of_injective _ ULift.up_injective]
      dsimp [L₀]
      rw [Set.ncard_image_of_injective _ Sum.inl_injective]
      exact hsizeB₁ v (by simpa [B_G0] using hw)
    · rw [Set.ncard_image_of_injective _ ULift.up_injective]
      dsimp [L₀]
      rw [Set.ncard_image_of_injective _ Sum.inr_injective]
      exact hsizeB₂ w (by simpa [B_G0] using hw)
  · rw [SimpleGraph.Iso.hasIndepTransversal_iff eW L₀] at hno₀
    intro hit
    apply hno₀
    exact (hasIndepTransversal_comp_equiv_iff (Equiv.ulift : V ≃ _)).mp hit

/-- **Symmetric bipartite-cover condition** (negative half): for every `D ≥ 1`, there exists a
finite `(2 * D - 1)`-fold bipartite-cover graph of exact maximum degree `D` admitting no
independent transversal. -/
theorem cor_symmetric_neg.{u, v} {D : ℕ} (hD : 1 ≤ D) :
    ∃ (V : Type u) (W : Type v) (_ : Finite V) (_ : Fintype W)
      (H : SimpleGraph W) (_ : DecidableRel H.Adj) (G : SimpleGraph V)
      (A_G B_G : Set V) (A_H B_H : Set W) (L : V → Set W),
      H.IsBipartiteCoverGraph G A_G B_G A_H B_H L ∧
        H.maxDegree = D ∧
        (∀ v : V, (L v).ncard = 2 * D - 1) ∧
        ¬ H.HasIndepTransversal L := by
  have hk : 1 ≤ 2 * D - 1 := by omega
  have hratio : 1 < (D : ℝ) / (2 * D - 1 : ℕ) + (D : ℝ) / (2 * D - 1 : ℕ) := by
    have hk_pos : (0 : ℝ) < ((2 * D - 1 : ℕ) : ℝ) := by exact_mod_cast hk
    have hlt : ((2 * D - 1 : ℕ) : ℝ) < (D : ℝ) + (D : ℝ) := by
      have hnat : 2 * D - 1 < D + D := by omega
      have h' : ((2 * D - 1 : ℕ) : ℝ) < ((D + D : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
      push_cast at h'; exact h'
    rw [← add_div, one_lt_div hk_pos]
    exact hlt
  obtain ⟨V, W, hfinV, hfinW, H, hdec, G, A_G, B_G, A_H, B_H, L,
    hcov, ⟨hdegA, x₀, _, hx₀⟩, ⟨hdegB, _⟩, hsizeA, hsizeB, hno⟩ :=
    thm_sharp_exact_maxDegree.{u, v} hk hk hD hD hratio
  have hmax : H.maxDegree = D := by
    refine le_antisymm (H.maxDegree_le_of_forall_degree_le D fun z ↦ ?_) ?_
    · have hz : z ∈ A_H ∪ B_H := by rw [(isBipartiteCoverGraph_iff.mp hcov).2.2.2.2.1]; trivial
      rcases hz with hzA | hzB
      · exact hdegA z hzA
      · exact hdegB z hzB
    · rw [← hx₀]; exact H.degree_le_maxDegree x₀
  have hsize : ∀ v : V, (L v).ncard = 2 * D - 1 := fun v ↦ by
    have hv : v ∈ A_G ∪ B_G := by rw [(isBipartiteCoverGraph_iff.mp hcov).2.2.1]; trivial
    rcases hv with hvA | hvB
    · exact hsizeA v hvA
    · exact hsizeB v hvB
  exact ⟨V, W, hfinV, hfinW, H, hdec, G, A_G, B_G, A_H, B_H, L, hcov, hmax, hsize, hno⟩

/-- **Symmetric bipartite-cover condition** (`cor:symmetric`): every `(2 * D)`-fold
bipartite-cover graph of maximum degree `D ≥ 1` admits an independent transversal, whereas this
may fail when `2 * D` is relaxed to `2 * D - 1`. -/
theorem cor_symmetric.{u, v} {D : ℕ} (hD : 1 ≤ D) :
    (∀ {V : Type u} {W : Type v} [Finite V] [Fintype W] {H : SimpleGraph W}
      [DecidableRel H.Adj] {G : SimpleGraph V} {A_G B_G : Set V} {A_H B_H : Set W}
      {L : V → Set W},
      H.IsBipartiteCoverGraph G A_G B_G A_H B_H L →
      H.maxDegree = D →
      (∀ v : V, (L v).ncard = 2 * D) →
      H.HasIndepTransversal L) ∧
    (∃ (V : Type u) (W : Type v) (_ : Finite V) (_ : Fintype W)
      (H : SimpleGraph W) (_ : DecidableRel H.Adj) (G : SimpleGraph V)
      (A_G B_G : Set V) (A_H B_H : Set W) (L : V → Set W),
      H.IsBipartiteCoverGraph G A_G B_G A_H B_H L ∧
        H.maxDegree = D ∧
        (∀ v : V, (L v).ncard = 2 * D - 1) ∧
        ¬ H.HasIndepTransversal L) :=
  ⟨fun hcov hmax hsize ↦ hasIndepTransversal_two_mul_exact_maxDegree hcov hD hmax hsize,
    cor_symmetric_neg.{u, v} hD⟩

/-- **Full resolution of the bipartite-cover threshold problem** (`prob:CaKa22`): for positive
integers `k_A, k_B, D_A, D_B`, every finite bipartite-cover graph with degrees at most `D_A` in
`A_H` and `D_B` in `B_H` and part sizes at least `k_A` on `A_G` and `k_B` on `B_G` admits an
independent transversal if and only if `D_B / k_A + D_A / k_B ≤ 1`. -/
theorem problemCaKa22_iff.{u, v} {k_A k_B D_A D_B : ℕ}
    (hkA : 1 ≤ k_A) (hkB : 1 ≤ k_B) (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B) :
    (∀ {V : Type u} {W : Type v} [Finite V] [Fintype W] {H : SimpleGraph W}
      [DecidableRel H.Adj] {G : SimpleGraph V} {A_G B_G : Set V} {A_H B_H : Set W}
      {L : V → Set W},
      H.IsBipartiteCoverGraph G A_G B_G A_H B_H L →
      (∀ x ∈ A_H, H.degree x ≤ D_A) →
      (∀ y ∈ B_H, H.degree y ≤ D_B) →
      (∀ v ∈ A_G, k_A ≤ (L v).ncard) →
      (∀ w ∈ B_G, k_B ≤ (L w).ncard) →
      H.HasIndepTransversal L) ↔
      (D_B : ℝ) / k_A + (D_A : ℝ) / k_B ≤ 1 := by
  constructor
  · intro hall
    by_contra hnot
    have hgt : 1 < (D_B : ℝ) / k_A + (D_A : ℝ) / k_B := lt_of_not_ge hnot
    obtain ⟨V, W, hfinV, hfinW, H, hdec, G, A_G, B_G, A_H, B_H, L,
      hcov, hdegA, hdegB, hsizeA, hsizeB, hno⟩ :=
      thm_sharp.{u, v} hkA hkB hDA hDB hgt
    exact hno (hall hcov hdegA hdegB (fun v hv ↦ (hsizeA v hv).ge) (fun w hw ↦ (hsizeB w hw).ge))
  · intro hle V W hfinV hfinW H hdec G A_G B_G A_H B_H L hcov hdegA hdegB hsizeA hsizeB
    exact hasIndepTransversal_of_ratio_le_one hcov hkA hkB hle hdegA hdegB hsizeA hsizeB

/-- Exact maximum-degree resolution of Problem `prob:CaKa22` (matching `thm_main_exact_maxDegree`
and `thm_sharp_exact_maxDegree`). -/
theorem problemCaKa22_exact_maxDegree_iff.{u, v} {k_A k_B D_A D_B : ℕ}
    (hkA : 1 ≤ k_A) (hkB : 1 ≤ k_B) (hDA : 1 ≤ D_A) (hDB : 1 ≤ D_B) :
    (∀ {V : Type u} {W : Type v} [Finite V] [Fintype W] {H : SimpleGraph W}
      [DecidableRel H.Adj] {G : SimpleGraph V} {A_G B_G : Set V} {A_H B_H : Set W}
      {L : V → Set W},
      H.IsBipartiteCoverGraph G A_G B_G A_H B_H L →
      ((∀ x ∈ A_H, H.degree x ≤ D_A) ∧ ∃ x ∈ A_H, H.degree x = D_A) →
      ((∀ y ∈ B_H, H.degree y ≤ D_B) ∧ ∃ y ∈ B_H, H.degree y = D_B) →
      (∀ v ∈ A_G, k_A ≤ (L v).ncard) →
      (∀ w ∈ B_G, k_B ≤ (L w).ncard) →
      H.HasIndepTransversal L) ↔
      (D_B : ℝ) / k_A + (D_A : ℝ) / k_B ≤ 1 := by
  constructor
  · intro hall
    by_contra hnot
    have hgt : 1 < (D_B : ℝ) / k_A + (D_A : ℝ) / k_B := lt_of_not_ge hnot
    obtain ⟨V, W, hfinV, hfinW, H, hdec, G, A_G, B_G, A_H, B_H, L,
      hcov, hdegA, hdegB, hsizeA, hsizeB, hno⟩ :=
      thm_sharp_exact_maxDegree.{u, v} hkA hkB hDA hDB hgt
    exact hno (hall hcov hdegA hdegB (fun v hv ↦ (hsizeA v hv).ge) (fun w hw ↦ (hsizeB w hw).ge))
  · intro hle V W hfinV hfinW H hdec G A_G B_G A_H B_H L hcov hdegA hdegB hsizeA hsizeB
    exact thm_main_exact_maxDegree hcov hkA hkB hle hdegA hdegB hsizeA hsizeB

/-- Non-vacuity witness instantiating `thm_sharp_exact_maxDegree` at the parameter tuple
`(k_A, k_B, D_A, D_B) = (5, 6, 3, 3)` (`3 / 5 + 3 / 6 = 11 / 10 > 1`). -/
theorem exists_sharpness_witness_5_6_3_3 :
    ∃ (V W : Type) (_ : Finite V) (_ : Fintype W)
      (H : SimpleGraph W) (_ : DecidableRel H.Adj) (G : SimpleGraph V)
      (A_G B_G : Set V) (A_H B_H : Set W) (L : V → Set W),
      H.IsBipartiteCoverGraph G A_G B_G A_H B_H L ∧
        ((∀ x ∈ A_H, H.degree x ≤ 3) ∧ ∃ x ∈ A_H, H.degree x = 3) ∧
        ((∀ y ∈ B_H, H.degree y ≤ 3) ∧ ∃ y ∈ B_H, H.degree y = 3) ∧
        (∀ v ∈ A_G, (L v).ncard = 5) ∧
        (∀ w ∈ B_G, (L w).ncard = 6) ∧
        ¬ H.HasIndepTransversal L :=
  thm_sharp_exact_maxDegree (by decide) (by decide) (by decide) (by decide)
    (by norm_num)

end MainResults

end Papers.arxiv_2308_14778
