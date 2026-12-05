module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Azouzi, Marwa Masmoudi, "Some
   characterizations of ergodicity in Riesz spaces", arXiv:2312.12454,
   https://arxiv.org/abs/2312.12454. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12454.MaximalErgodic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Birkhoff Individual Ergodic Preliminaries on $L^1(T)$

This module constructs the level-set orthogonal partition, uniform lateral-completion bound,
Cesàro tail upper/lower envelopes (`cesaroTailSup`, `cesaroTailInf`, `cesaroLimsup`,
`cesaroLiminf`), and truncated invariant approximations (`trunc_cesaroLimsup_in_l1_invariant`) used
to prove Birkhoff's Individual Ergodic Theorem on `L^1(T)` (`arXiv:2312.12454`, Section 4) under
standard Lean axioms:

1. **Level-set fragments (`cesaroLevelApprox`, `cesaroLevelFrag`)**: maximal-ergodic tails whose
   conditional expectation vanishes geometrically in `2⁻ᵐ`, yielding `cesaroSlicePartition`.
2. **Uniform bound (`cesaroUniformBound`)**: lateral supremum in `UniversalCompletion` dominating
   every Cesàro mean `(cesaroMean sys.extL1Op n f).1` when `0 ≤ f`.
3. **Truncated invariant limits (`trunc_cesaroLimsup_in_l1_invariant`)**: existence of
   `Ŝ`-invariant truncations `cesaroLimsup sys f ⊓ (M • 1)` and
   `cesaroLiminf sys f ⊓ (M • 1)` in `L^1(T)`.

## Main declarations

* `maximal_ergodic_extL1Op`, `cesaroMean_nonneg_of_nonneg`
* `cesaroTailSup`, `cesaroTailInf`, `cesaroLimsup`, `cesaroLiminf`
* `cesaroTailSup_props`, `cesaroTailInf_props`, `cesaroLiminf_le_cesaroLimsup`
* `trunc_cesaroLimsup_in_l1_invariant`
-/

public section

namespace Papers.arxiv_2312_12454

open VectorLattice

section BirkhoffL1

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]

private noncomputable def cesaroLevelApprox {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (f : ↥sys.triple.l1Space) (m : ℕ)
    (N : {N : ℕ // 1 ≤ N}) : ↥sys.triple.l1Space :=
  compOf sys.triple.l1Unit
    (maxPartialSum sys.extL1Op (f - ((2 : ℝ) ^ m) • sys.triple.l1Unit) N.1 N.2)⁺

private noncomputable def cesaroLevelFrag {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (f : ↥sys.triple.l1Space) (m : ℕ) :
    ↥sys.triple.l1Space :=
  latticeSup (Set.range (cesaroLevelApprox sys f m))

private lemma cesaroLevelFrag_isFragment {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (f : ↥sys.triple.l1Space) (m : ℕ) :
    IsFragment (cesaroLevelFrag sys f m) sys.triple.l1Unit := by
  let _ : IsDedekindComplete ↥sys.triple.l1Space := sys.triple.instIsDedekindCompleteL1Space
  have he0 : 0 ≤ sys.triple.l1Unit := sys.triple.conditionalRieszTriple_extCondExp.nonneg_unit
  have hbdd : BddAbove (Set.range (cesaroLevelApprox sys f m)) :=
    ⟨sys.triple.l1Unit, by rintro _ ⟨N, rfl⟩; exact compOf_le he0 _⟩
  refine IsFragment.of_isLUB he0 (Set.range_nonempty _) ?_
    (isLUB_latticeSup_of_bdd (Set.range_nonempty _) hbdd)
  rintro _ ⟨N, rfl⟩
  exact isFragment_compOf _ _

private lemma cesaroLevelFrag_anti {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (f : ↥sys.triple.l1Space) :
    Antitone (cesaroLevelFrag sys f) := by
  let _ : IsDedekindComplete ↥sys.triple.l1Space := sys.triple.instIsDedekindCompleteL1Space
  let _ : SMulPosMono ℝ ↥sys.triple.l1Space :=
    SMulPosMono.lift Subtype.val Iff.rfl (fun _ _ ↦ rfl) rfl
  have he0 : 0 ≤ sys.triple.l1Unit := sys.triple.conditionalRieszTriple_extCondExp.nonneg_unit
  intro m m' hmm'
  have hbdd' : BddAbove (Set.range (cesaroLevelApprox sys f m')) :=
    ⟨sys.triple.l1Unit, by rintro _ ⟨N, rfl⟩; exact compOf_le he0 _⟩
  have hbdd : BddAbove (Set.range (cesaroLevelApprox sys f m)) :=
    ⟨sys.triple.l1Unit, by rintro _ ⟨N, rfl⟩; exact compOf_le he0 _⟩
  refine (isLUB_latticeSup_of_bdd (Set.range_nonempty _) hbdd').2 ?_
  rintro _ ⟨N, rfl⟩
  have hle_approx : cesaroLevelApprox sys f m' N ≤ cesaroLevelApprox sys f m N := by
    refine compOf_mono he0 (posPart_nonneg _)
      (sup_le_sup_right (Finset.sup'_le _ _ fun k hk ↦ ?_) 0)
    have hdiff :
        f - ((2 : ℝ) ^ m') • sys.triple.l1Unit ≤ f - ((2 : ℝ) ^ m) • sys.triple.l1Unit :=
      sub_le_sub_left (smul_le_smul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmm') he0) f
    have hiter : ∀ j : ℕ, ((sys.extL1Op)^[j]) (f - ((2 : ℝ) ^ m') • sys.triple.l1Unit) ≤
        ((sys.extL1Op)^[j]) (f - ((2 : ℝ) ^ m) • sys.triple.l1Unit) := by
      intro j
      induction j with
      | zero => exact hdiff
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact sys.isLatticeHom_extL1Op.monotone ih
    exact (Finset.sum_le_sum fun j _ ↦ hiter j).trans
      (Finset.le_sup' (fun j ↦ partialSum sys.extL1Op j _) hk)
  exact hle_approx.trans ((isLUB_latticeSup_of_bdd (Set.range_nonempty _) hbdd).1 ⟨N, rfl⟩)

/-- Maximal Ergodic Lemma for the extended operator `sys.extL1Op` on `L^1(T)`. -/
lemma maximal_ergodic_extL1Op {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (h : ↥sys.triple.l1Space) (N : ℕ) (hN : 1 ≤ N) :
    0 ≤ sys.triple.extCondExp (principalBandProj (maxPartialSum sys.extL1Op h N hN)⁺ h) := by
  let _ : IsDedekindComplete ↥sys.triple.l1Space := sys.triple.instIsDedekindCompleteL1Space
  set M := maxPartialSum sys.extL1Op h N hN
  have hM_le : M ≤ h + sys.extL1Op (M⁺) := by
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [partialSum_succ]
    refine add_le_add_right ?_ h
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
    · rw [partialSum_zero, map_zero]
      exact sys.isLatticeHom_extL1Op.nonneg_of_nonneg (posPart_nonneg M)
    · have hj_mem : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hj_pos, by omega⟩
      have hj_le : partialSum sys.extL1Op j h ≤ M⁺ :=
        (Finset.le_sup' (fun i ↦ partialSum sys.extL1Op i h) hj_mem).trans (le_posPart (a := M))
      exact sys.isLatticeHom_extL1Op.monotone hj_le
  set P := principalBandProj (M⁺)
  have hPM : P M = M⁺ := principalBandProj_posPart_self M
  have hP_le : M⁺ ≤ P h + sys.extL1Op (M⁺) := by
    calc M⁺ = P M := hPM.symm
      _ ≤ P (h + sys.extL1Op (M⁺)) := bandProj_mono _ _ hM_le
      _ = P h + P (sys.extL1Op (M⁺)) := map_add P _ _
      _ ≤ P h + sys.extL1Op (M⁺) :=
        add_le_add_right
          (bandProj_le _ _ (sys.isLatticeHom_extL1Op.nonneg_of_nonneg (posPart_nonneg M))) _
  have hT_le : sys.triple.extCondExp (M⁺) ≤
      sys.triple.extCondExp (P h) + sys.triple.extCondExp (M⁺) := by
    calc sys.triple.extCondExp (M⁺)
        ≤ sys.triple.extCondExp (P h + sys.extL1Op (M⁺)) :=
          sys.triple.conditionalRieszTriple_extCondExp.isStrictlyPositive.monotone hP_le
      _ = sys.triple.extCondExp (P h) + sys.triple.extCondExp (sys.extL1Op (M⁺)) :=
          map_add sys.triple.extCondExp _ _
      _ = sys.triple.extCondExp (P h) + sys.triple.extCondExp (M⁺) := by
          rw [sys.extCondExp_extL1Op]
  have hsub := sub_le_sub_right hT_le (sys.triple.extCondExp (M⁺))
  rwa [sub_self, add_sub_cancel_right] at hsub

private lemma maximal_ergodic_extL1Op_compOf_le {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {f : ↥sys.triple.l1Space} (hf : 0 ≤ f) (c : ℝ)
    (N : ℕ) (hN : 1 ≤ N) :
    c • sys.triple.extCondExp
      (compOf sys.triple.l1Unit
        (maxPartialSum sys.extL1Op (f - c • sys.triple.l1Unit) N hN)⁺) ≤
      sys.triple.extCondExp f := by
  let _ : IsDedekindComplete ↥sys.triple.l1Space := sys.triple.instIsDedekindCompleteL1Space
  set M := maxPartialSum sys.extL1Op (f - c • sys.triple.l1Unit) N hN
  have hmel := maximal_ergodic_extL1Op sys (f - c • sys.triple.l1Unit) N hN
  rw [map_sub, map_smul, map_sub, map_smul, ← compOf_def sys.triple.l1Unit (M⁺)] at hmel
  have hPf_le : sys.triple.extCondExp (principalBandProj (M⁺) f) ≤ sys.triple.extCondExp f :=
    sys.triple.conditionalRieszTriple_extCondExp.isStrictlyPositive.monotone (bandProj_le _ _ hf)
  have h1 : c • sys.triple.extCondExp (compOf sys.triple.l1Unit (M⁺)) ≤
      sys.triple.extCondExp (principalBandProj (M⁺) f) := sub_nonneg.mp hmel
  exact h1.trans hPf_le

private lemma extCondExp_cesaroLevelFrag_le {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {f : ↥sys.triple.l1Space} (hf : 0 ≤ f) (m : ℕ) :
    sys.triple.extCondExp (cesaroLevelFrag sys f m) ≤
      ((2 : ℝ)⁻¹ ^ m) • sys.triple.extCondExp f := by
  let _ : IsDedekindComplete ↥sys.triple.l1Space := sys.triple.instIsDedekindCompleteL1Space
  have he0 : 0 ≤ sys.triple.l1Unit := sys.triple.conditionalRieszTriple_extCondExp.nonneg_unit
  have hbdd : BddAbove (Set.range (cesaroLevelApprox sys f m)) :=
    ⟨sys.triple.l1Unit, by rintro _ ⟨N, rfl⟩; exact compOf_le he0 _⟩
  have hdir : DirectedOn (· ≤ ·) (Set.range (cesaroLevelApprox sys f m)) := by
    rintro _ ⟨N₁, rfl⟩ _ ⟨N₂, rfl⟩
    let N₃ : {N : ℕ // 1 ≤ N} := ⟨max N₁.1 N₂.1, le_max_of_le_left N₁.2⟩
    refine ⟨cesaroLevelApprox sys f m N₃, ⟨N₃, rfl⟩, ?_, ?_⟩
    · exact compOf_mono he0 (posPart_nonneg _)
        (sup_le_sup_right (maxPartialSum_mono _ _ N₁.2 (le_max_left _ _)) 0)
    · exact compOf_mono he0 (posPart_nonneg _)
        (sup_le_sup_right (maxPartialSum_mono _ _ N₂.2 (le_max_right _ _)) 0)
  have hlub_T := isLUB_image_of_directedOn_of_isOrderContinuous
    sys.triple.conditionalRieszTriple_extCondExp.isOrderContinuous
    sys.triple.conditionalRieszTriple_extCondExp.isStrictlyPositive.monotone
    hdir (isLUB_latticeSup_of_bdd (Set.range_nonempty _) hbdd)
  refine hlub_T.2 ?_
  rintro _ ⟨N, rfl⟩
  have hmel := maximal_ergodic_extL1Op_compOf_le sys hf ((2 : ℝ) ^ m) N.1 N.2
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h1 := smul_le_smul_of_nonneg_left hmel (inv_nonneg.mpr hpos.le)
  rw [inv_smul_smul₀ hpos.ne', ← inv_pow] at h1
  exact h1

private lemma isGLB_cesaroLevelFrag_zero {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {f : ↥sys.triple.l1Space} (hf : 0 ≤ f) :
    IsGLB (Set.range (cesaroLevelFrag sys f)) 0 := by
  let _ : IsDedekindComplete ↥sys.triple.l1Space := sys.triple.instIsDedekindCompleteL1Space
  let _ : IsArchimedeanLatticeGroup ↥sys.triple.l1Space :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  let _ : SMulPosMono ℝ ↥sys.triple.l1Space :=
    SMulPosMono.lift Subtype.val Iff.rfl (fun _ _ ↦ rfl) rfl
  have he0 : 0 ≤ sys.triple.l1Unit := sys.triple.conditionalRieszTriple_extCondExp.nonneg_unit
  have hnonneg : ∀ m : ℕ, 0 ≤ cesaroLevelFrag sys f m := fun m ↦
    ((cesaroLevelFrag_isFragment sys f m).nonneg_of_nonneg he0).1
  refine ⟨by rintro _ ⟨m, rfl⟩; exact hnonneg m, fun w hw ↦ ?_⟩
  by_cases hw0 : w ≤ 0
  · exact hw0
  · set w' := w⁺
    have hw'_nonneg : ∀ m : ℕ, w' ≤ cesaroLevelFrag sys f m := fun m ↦
      sup_le (hw ⟨m, rfl⟩) (hnonneg m)
    have hT_le :
        ∀ m : ℕ, sys.triple.extCondExp w' ≤ ((2 : ℝ)⁻¹ ^ m) • sys.triple.extCondExp f :=
      fun m ↦ (sys.triple.conditionalRieszTriple_extCondExp.isStrictlyPositive.monotone
        (hw'_nonneg m)).trans (extCondExp_cesaroLevelFrag_le sys hf m)
    have hTf0 : 0 ≤ sys.triple.extCondExp f :=
      sys.triple.conditionalRieszTriple_extCondExp.isStrictlyPositive.map_nonneg hf
    have hTw'_le : sys.triple.extCondExp w' ≤ 0 := by
      refine IsArchimedeanLatticeGroup.le_zero_of_forall_pos_smul hTf0 fun ε hε ↦ ?_
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
      exact (hT_le m).trans (smul_le_smul_of_nonneg_right hm.le hTf0)
    have hw'_eq0 : w' = 0 :=
      sys.triple.conditionalRieszTriple_extCondExp.isStrictlyPositive.eq_zero_of_map_eq_zero
        (posPart_nonneg w) (le_antisymm hTw'_le
          (sys.triple.conditionalRieszTriple_extCondExp.isStrictlyPositive.map_nonneg
            (posPart_nonneg w)))
    exact absurd (posPart_eq_zero.mp hw'_eq0) hw0

private noncomputable def cesaroSliceFrag {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (f : ↥sys.triple.l1Space) :
    ℕ → ↥sys.triple.l1Space
  | 0 => sys.triple.l1Unit - cesaroLevelFrag sys f 1
  | m + 1 => cesaroLevelFrag sys f (m + 1) - cesaroLevelFrag sys f (m + 2)

private lemma cesaroSliceFrag_isFragment {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (f : ↥sys.triple.l1Space) (m : ℕ) :
    IsFragment (cesaroSliceFrag sys f m) sys.triple.l1Unit := by
  have he0 : 0 ≤ sys.triple.l1Unit := sys.triple.conditionalRieszTriple_extCondExp.nonneg_unit
  cases m with
  | zero => exact isFragment_symm_sub.mp (cesaroLevelFrag_isFragment sys f 1)
  | succ m =>
    exact (cesaroLevelFrag_isFragment sys f (m + 1)).sdiff_mem he0
      (cesaroLevelFrag_isFragment sys f (m + 2))
      (cesaroLevelFrag_anti sys f (Nat.le_succ (m + 1)))

private lemma cesaroSliceFrag_disjoint {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (f : ↥sys.triple.l1Space)
    {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (cesaroSliceFrag sys f m) (cesaroSliceFrag sys f n) := by
  have he0 : 0 ≤ sys.triple.l1Unit := sys.triple.conditionalRieszTriple_extCondExp.nonneg_unit
  suffices hlt :
      ∀ {a b : ℕ}, a < b → Disjoint (cesaroSliceFrag sys f a) (cesaroSliceFrag sys f b) by
    rcases lt_or_gt_of_ne hmn with h | h
    · exact hlt h
    · exact (hlt h).symm
  intro a b hab
  have hb_le : cesaroSliceFrag sys f b ≤ cesaroLevelFrag sys f (a + 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    have h1 : cesaroSliceFrag sys f (k + 1) ≤ cesaroLevelFrag sys f (k + 1) :=
      sub_le_self _ ((cesaroLevelFrag_isFragment sys f (k + 2)).nonneg_of_nonneg he0).1
    exact h1.trans (cesaroLevelFrag_anti sys f (by omega))
  have ha_disj : Disjoint (cesaroSliceFrag sys f a) (cesaroLevelFrag sys f (a + 1)) := by
    cases a with
    | zero =>
      exact ((VectorLattice.isFragment_iff _ _).mp (cesaroLevelFrag_isFragment sys f 1)).symm
    | succ a =>
      exact ((VectorLattice.isFragment_iff _ _).mp
        ((cesaroLevelFrag_isFragment sys f (a + 2)).le_iff_isFragment_of_nonneg he0
          (cesaroLevelFrag_isFragment sys f (a + 1)) |>.mp
          (cesaroLevelFrag_anti sys f (Nat.le_succ (a + 1))))).symm
  have hb0 : 0 ≤ cesaroSliceFrag sys f b :=
    ((cesaroSliceFrag_isFragment sys f b).nonneg_of_nonneg he0).1
  have hp0 : 0 ≤ cesaroLevelFrag sys f (a + 1) :=
    ((cesaroLevelFrag_isFragment sys f (a + 1)).nonneg_of_nonneg he0).1
  exact disjoint_of_abs_le_right
    (by rwa [abs_of_nonneg hb0, abs_of_nonneg hp0]) ha_disj

private lemma cesaroSliceFrag_sum_eq {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (f : ↥sys.triple.l1Space) (M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), cesaroSliceFrag sys f k =
      sys.triple.l1Unit - cesaroLevelFrag sys f (M + 1) := by
  induction M with
  | zero => simp [cesaroSliceFrag]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [cesaroSliceFrag]
    abel

private lemma isLUB_cesaroSliceFrag {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {f : ↥sys.triple.l1Space} (hf : 0 ≤ f) :
    IsLUB (Set.range (cesaroSliceFrag sys f)) sys.triple.l1Unit := by
  have he0 : 0 ≤ sys.triple.l1Unit := sys.triple.conditionalRieszTriple_extCondExp.nonneg_unit
  refine ⟨by rintro _ ⟨m, rfl⟩; exact ((cesaroSliceFrag_isFragment sys f m).nonneg_of_nonneg he0).2,
    fun w hw ↦ ?_⟩
  have hsum_le : ∀ M : ℕ, sys.triple.l1Unit - cesaroLevelFrag sys f (M + 1) ≤ w := by
    intro M
    rw [← cesaroSliceFrag_sum_eq]
    induction M with
    | zero => simpa using hw ⟨0, rfl⟩
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have hdisj : Disjoint (∑ k ∈ Finset.range (M + 1), cesaroSliceFrag sys f k)
          (cesaroSliceFrag sys f (M + 1)) := by
        rw [VectorLattice.disjoint_comm]
        have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (M + 1), cesaroSliceFrag sys f k :=
          Finset.sum_nonneg fun k _ ↦
            ((cesaroSliceFrag_isFragment sys f k).nonneg_of_nonneg he0).1
        have hs_nonneg : 0 ≤ cesaroSliceFrag sys f (M + 1) :=
          ((cesaroSliceFrag_isFragment sys f (M + 1)).nonneg_of_nonneg he0).1
        rw [disjoint_iff_of_nonneg hs_nonneg hsum_nonneg]
        refine le_antisymm ?_ (le_inf hs_nonneg hsum_nonneg)
        have hle_sum : cesaroSliceFrag sys f (M + 1) ⊓
            ∑ k ∈ Finset.range (M + 1), cesaroSliceFrag sys f k ≤
            ∑ k ∈ Finset.range (M + 1),
              (cesaroSliceFrag sys f (M + 1) ⊓ cesaroSliceFrag sys f k) := by
          clear ih hsum_nonneg
          induction (Finset.range (M + 1)) using Finset.induction_on with
          | empty => simp [inf_of_le_right hs_nonneg]
          | insert a s ha ihs =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            have ha0 : 0 ≤ cesaroSliceFrag sys f a :=
              ((cesaroSliceFrag_isFragment sys f a).nonneg_of_nonneg he0).1
            have hs0 : 0 ≤ ∑ k ∈ s, cesaroSliceFrag sys f k :=
              Finset.sum_nonneg fun k _ ↦
                ((cesaroSliceFrag_isFragment sys f k).nonneg_of_nonneg he0).1
            calc cesaroSliceFrag sys f (M + 1) ⊓
                    (cesaroSliceFrag sys f a + ∑ k ∈ s, cesaroSliceFrag sys f k)
                ≤ (cesaroSliceFrag sys f (M + 1) ⊓ cesaroSliceFrag sys f a) +
                    (cesaroSliceFrag sys f (M + 1) ⊓ ∑ k ∈ s, cesaroSliceFrag sys f k) := by
                  rw [add_inf, inf_add, inf_add]
                  refine le_inf (le_inf ?_ ?_) (le_inf ?_ ?_)
                  · exact inf_le_left.trans (le_add_of_nonneg_right hs_nonneg)
                  · exact inf_le_left.trans (le_add_of_nonneg_left ha0)
                  · exact inf_le_left.trans (le_add_of_nonneg_right hs0)
                  · exact inf_le_right
              _ ≤ (cesaroSliceFrag sys f (M + 1) ⊓ cesaroSliceFrag sys f a) +
                    ∑ k ∈ s, (cesaroSliceFrag sys f (M + 1) ⊓ cesaroSliceFrag sys f k) :=
                  add_le_add_right ihs _
        refine hle_sum.trans_eq (Finset.sum_eq_zero fun k hk ↦ ?_)
        have hkM : M + 1 ≠ k := by
          have := Finset.mem_range.mp hk; omega
        have hk0 : 0 ≤ cesaroSliceFrag sys f k :=
          ((cesaroSliceFrag_isFragment sys f k).nonneg_of_nonneg he0).1
        exact (disjoint_iff_of_nonneg hs_nonneg hk0).mp (cesaroSliceFrag_disjoint sys f hkM)
      have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (M + 1), cesaroSliceFrag sys f k :=
        Finset.sum_nonneg fun k _ ↦ ((cesaroSliceFrag_isFragment sys f k).nonneg_of_nonneg he0).1
      have hs_nonneg : 0 ≤ cesaroSliceFrag sys f (M + 1) :=
        ((cesaroSliceFrag_isFragment sys f (M + 1)).nonneg_of_nonneg he0).1
      rw [add_eq_sup_of_disjoint_of_nonneg hsum_nonneg hs_nonneg hdisj]
      exact sup_le ih (hw ⟨M + 1, rfl⟩)
  have hlb : sys.triple.l1Unit - w ∈ lowerBounds (Set.range (cesaroLevelFrag sys f)) := by
    rintro _ ⟨m, rfl⟩
    cases m with
    | zero =>
      have h1 : sys.triple.l1Unit - w ≤ cesaroLevelFrag sys f 1 :=
        sub_le_comm.mp (hsum_le 0)
      exact h1.trans (cesaroLevelFrag_anti sys f (Nat.zero_le 1))
    | succ m => exact sub_le_comm.mp (hsum_le m)
  exact sub_nonpos.mp ((isGLB_cesaroLevelFrag_zero sys hf).2 hlb)

private noncomputable def cesaroSlicePartition {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {f : ↥sys.triple.l1Space} (hf : 0 ≤ f) :
    CountableOrthPartition sys.triple.l1Unit where
  seq := cesaroSliceFrag sys f
  isFragment := cesaroSliceFrag_isFragment sys f
  pairwiseDisjoint _ _ h := cesaroSliceFrag_disjoint sys f h
  isLUB_range := isLUB_cesaroSliceFrag sys hf

private lemma principalBandProj_cesaroSliceFrag_cesaroMean_le {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (f : ↥sys.triple.l1Space) (m n : ℕ) (hn : 1 ≤ n) :
    principalBandProj (cesaroSliceFrag sys f m) (cesaroMean sys.extL1Op n f) ≤
      ((2 : ℝ) ^ (m + 1)) • cesaroSliceFrag sys f m := by
  let _ : IsDedekindComplete ↥sys.triple.l1Space := sys.triple.instIsDedekindCompleteL1Space
  have he0 : 0 ≤ sys.triple.l1Unit := sys.triple.conditionalRieszTriple_extCondExp.nonneg_unit
  have hdisj_p : Disjoint (cesaroSliceFrag sys f m) (cesaroLevelFrag sys f (m + 1)) := by
    cases m with
    | zero =>
      exact ((VectorLattice.isFragment_iff _ _).mp (cesaroLevelFrag_isFragment sys f 1)).symm
    | succ m =>
      exact ((VectorLattice.isFragment_iff _ _).mp
        ((cesaroLevelFrag_isFragment sys f (m + 2)).le_iff_isFragment_of_nonneg he0
          (cesaroLevelFrag_isFragment sys f (m + 1)) |>.mp
          (cesaroLevelFrag_anti sys f (Nat.le_succ (m + 1))))).symm
  have hbdd : BddAbove (Set.range (cesaroLevelApprox sys f (m + 1))) :=
    ⟨sys.triple.l1Unit, by rintro _ ⟨N, rfl⟩; exact compOf_le he0 _⟩
  have happrox_le : cesaroLevelApprox sys f (m + 1) ⟨n, hn⟩ ≤ cesaroLevelFrag sys f (m + 1) :=
    (isLUB_latticeSup_of_bdd (Set.range_nonempty _) hbdd).1 ⟨⟨n, hn⟩, rfl⟩
  have ha0 : 0 ≤ cesaroLevelApprox sys f (m + 1) ⟨n, hn⟩ := compOf_nonneg he0 _
  have hp0 : 0 ≤ cesaroLevelFrag sys f (m + 1) :=
    ((cesaroLevelFrag_isFragment sys f (m + 1)).nonneg_of_nonneg he0).1
  have hdisj_approx : Disjoint (cesaroSliceFrag sys f m)
      (cesaroLevelApprox sys f (m + 1) ⟨n, hn⟩) :=
    disjoint_of_abs_le_right (by rwa [abs_of_nonneg ha0, abs_of_nonneg hp0]) hdisj_p
  set M := maxPartialSum sys.extL1Op (f - ((2 : ℝ) ^ (m + 1)) • sys.triple.l1Unit) n hn
  have hPM_zero : principalBandProj (cesaroSliceFrag sys f m) (M⁺) = 0 :=
    principalBandProj_eq_zero_of_disjoint_compOf he0 (cesaroSliceFrag_isFragment sys f m)
      (posPart_nonneg M) hdisj_approx
  have hn_mem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  have hsum_le :
      partialSum sys.extL1Op n (f - ((2 : ℝ) ^ (m + 1)) • sys.triple.l1Unit) ≤ M⁺ :=
    (Finset.le_sup' (fun k ↦ partialSum sys.extL1Op k _) hn_mem).trans (le_posPart (a := M))
  have hP_sum_le : principalBandProj (cesaroSliceFrag sys f m)
      (partialSum sys.extL1Op n (f - ((2 : ℝ) ^ (m + 1)) • sys.triple.l1Unit)) ≤ 0 :=
    (bandProj_mono _ _ hsum_le).trans_eq hPM_zero
  have hpartial_eq :
      partialSum sys.extL1Op n (f - ((2 : ℝ) ^ (m + 1)) • sys.triple.l1Unit) =
        partialSum sys.extL1Op n f - (n : ℝ) • (((2 : ℝ) ^ (m + 1)) • sys.triple.l1Unit) := by
    rw [partialSum_def, partialSum_def]
    have hterm : ∀ j : ℕ,
        ((sys.extL1Op)^[j]) (f - ((2 : ℝ) ^ (m + 1)) • sys.triple.l1Unit) =
          ((sys.extL1Op)^[j]) f - ((2 : ℝ) ^ (m + 1)) • sys.triple.l1Unit := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_sub, map_smul,
          sys.extL1Op_l1Unit]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, Nat.cast_smul_eq_nsmul]
  rw [hpartial_eq, map_sub, map_smul, map_smul,
    principalBandProj_self_of_isFragment (cesaroSliceFrag_isFragment sys f m)] at hP_sum_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 := smul_le_smul_of_nonneg_left (sub_nonpos.mp hP_sum_le) (inv_nonneg.mpr hn_pos.le)
  rw [smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul, ← map_smul] at h1
  exact h1

/-- Nonnegativity of `cesaroMean sys.extL1Op n f` for `0 ≤ f`. -/
lemma cesaroMean_nonneg_of_nonneg {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {f : ↥sys.triple.l1Space} (hf : 0 ≤ f) (n : ℕ) :
    0 ≤ cesaroMean sys.extL1Op n f := by
  have hiter : ∀ j : ℕ, 0 ≤ ((sys.extL1Op)^[j]) f := by
    intro j
    induction j with
    | zero => exact hf
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact sys.isLatticeHom_extL1Op.nonneg_of_nonneg ih
  rw [cesaroMean_def]
  exact smul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hiter j)

/-- Uniform lateral-completion upper bound on Cesàro averages of a nonnegative element `f`. -/
noncomputable def cesaroUniformBound {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (f : ↥sys.triple.l1Space) :
    UniversalCompletion e sys.triple.nonneg_unit :=
  latticeSup (Set.range fun m : ℕ ↦ (((2 : ℝ) ^ (m + 1)) • cesaroSliceFrag sys f m).1)

private lemma cesaroMean_coe_le_uniformBound {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {f : ↥sys.triple.l1Space} (hf : 0 ≤ f) (n : ℕ) :
    (cesaroMean sys.extL1Op n f).1 ≤ cesaroUniformBound sys f := by
  let _ : IsDedekindComplete ↥sys.triple.l1Space := sys.triple.instIsDedekindCompleteL1Space
  have he0 : 0 ≤ sys.triple.l1Unit := sys.triple.conditionalRieszTriple_extCondExp.nonneg_unit
  have he_unit : IsWeakOrderUnit sys.triple.l1Unit :=
    sys.triple.conditionalRieszTriple_extCondExp.isWeakOrderUnit
  have hdisj_b :
      (Set.range fun m : ℕ ↦ (((2 : ℝ) ^ (m + 1)) • cesaroSliceFrag sys f m).1).Pairwise
        Disjoint := by
    rintro _ ⟨m, rfl⟩ _ ⟨k, rfl⟩ hne
    have hmk : m ≠ k := fun h ↦ hne (by rw [h])
    have hd : Disjoint (cesaroSliceFrag sys f m) (cesaroSliceFrag sys f k) :=
      cesaroSliceFrag_disjoint sys f hmk
    have hd1 : Disjoint (cesaroSliceFrag sys f m).1 (cesaroSliceFrag sys f k).1 :=
      congrArg Subtype.val ((VectorLattice.disjoint_iff _ _).mp hd)
    exact disjoint_smul_right _ (disjoint_smul_left _ hd1)
  have hb0 : ∀ x ∈ Set.range fun m : ℕ ↦ (((2 : ℝ) ^ (m + 1)) • cesaroSliceFrag sys f m).1,
      0 ≤ x := by
    rintro _ ⟨m, rfl⟩
    exact smul_nonneg (by positivity)
      (((cesaroSliceFrag_isFragment sys f m).nonneg_of_nonneg he0).1)
  obtain ⟨U, hU⟩ :=
    (PaperLib.VectorLattice.isLaterallyComplete_iff.mp isLaterallyComplete_universalCompletion)
      _ (Set.range_nonempty _) hb0 hdisj_b
  have hlub_U : IsLUB (Set.range fun m : ℕ ↦ (((2 : ℝ) ^ (m + 1)) • cesaroSliceFrag sys f m).1)
      (cesaroUniformBound sys f) :=
    isLUB_latticeSup ⟨U, hU⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [cesaroMean_zero]
    exact (hb0 _ ⟨0, rfl⟩).trans (hlub_U.1 ⟨0, rfl⟩)
  · have hmean0 := cesaroMean_nonneg_of_nonneg sys hf n
    have hlub_L := isLUB_principalBandProj_of_nonneg he0 (cesaroSlicePartition sys hf) hmean0
    rw [he_unit.principalBandProj_self] at hlub_L
    have hlub_Eu := sys.triple.isRegularSublattice_l1Space.isLUB (Set.range_nonempty _) hlub_L
    refine hlub_Eu.2 ?_
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    have hle_m : (principalBandProj (cesaroSliceFrag sys f m) (cesaroMean sys.extL1Op n f)).1 ≤
        (((2 : ℝ) ^ (m + 1)) • cesaroSliceFrag sys f m).1 :=
      principalBandProj_cesaroSliceFrag_cesaroMean_le sys f m n hn
    exact hle_m.trans (hlub_U.1 ⟨m, rfl⟩)

/-- Upper tail envelope `⋁_{k} (cesaroMean sys.extL1Op (m + k) f).1` in `UniversalCompletion`. -/
noncomputable def cesaroTailSup {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (f : ↥sys.triple.l1Space) (m : ℕ) :
    UniversalCompletion e sys.triple.nonneg_unit :=
  latticeSup (Set.range fun k : ℕ ↦ (cesaroMean sys.extL1Op (m + k) f).1)

/-- Lower tail envelope `⋀_{k} (cesaroMean sys.extL1Op (m + k) f).1` in `UniversalCompletion`. -/
noncomputable def cesaroTailInf {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (f : ↥sys.triple.l1Space) (m : ℕ) :
    UniversalCompletion e sys.triple.nonneg_unit :=
  latticeInf (Set.range fun k : ℕ ↦ (cesaroMean sys.extL1Op (m + k) f).1)

/-- Order limit superior `⋀_m cesaroTailSup sys f m` in `UniversalCompletion`. -/
noncomputable def cesaroLimsup {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (f : ↥sys.triple.l1Space) :
    UniversalCompletion e sys.triple.nonneg_unit :=
  latticeInf (Set.range (cesaroTailSup sys f))

/-- Order limit inferior `⋁_m cesaroTailInf sys f m` in `UniversalCompletion`. -/
noncomputable def cesaroLiminf {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (f : ↥sys.triple.l1Space) :
    UniversalCompletion e sys.triple.nonneg_unit :=
  latticeSup (Set.range (cesaroTailInf sys f))

/-- Order-completeness properties of `cesaroTailSup` and `cesaroLimsup` for `0 ≤ f`. -/
lemma cesaroTailSup_props {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {f : ↥sys.triple.l1Space} (hf : 0 ≤ f) :
    (∀ m, IsLUB (Set.range fun k : ℕ ↦ (cesaroMean sys.extL1Op (m + k) f).1)
      (cesaroTailSup sys f m)) ∧
    Antitone (cesaroTailSup sys f) ∧
    (∀ m, 0 ≤ cesaroTailSup sys f m) ∧
    IsGLB (Set.range (cesaroTailSup sys f)) (cesaroLimsup sys f) := by
  have hbdd_sup : ∀ m, BddAbove (Set.range fun k : ℕ ↦ (cesaroMean sys.extL1Op (m + k) f).1) :=
    fun m ↦ ⟨cesaroUniformBound sys f, by
      rintro _ ⟨k, rfl⟩; exact cesaroMean_coe_le_uniformBound sys hf _⟩
  have hlub : ∀ m, IsLUB (Set.range fun k : ℕ ↦ (cesaroMean sys.extL1Op (m + k) f).1)
      (cesaroTailSup sys f m) :=
    fun m ↦ isLUB_latticeSup_of_bdd (Set.range_nonempty _) (hbdd_sup m)
  have hanti : Antitone (cesaroTailSup sys f) := by
    intro m m' hmm'
    refine (hlub m').2 ?_
    rintro _ ⟨k, rfl⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmm'
    have hidx : m + d + k = m + (d + k) := by omega
    simpa only [hidx] using (hlub m).1 ⟨d + k, rfl⟩
  have h0 : ∀ m, 0 ≤ cesaroTailSup sys f m := fun m ↦
    (show (0 : UniversalCompletion e sys.triple.nonneg_unit) ≤
      (cesaroMean sys.extL1Op (m + 0) f).1 from cesaroMean_nonneg_of_nonneg sys hf (m + 0)).trans
      ((hlub m).1 ⟨0, rfl⟩)
  have hglb := isGLB_latticeInf_of_bdd (Set.range_nonempty _)
    ⟨(0 : UniversalCompletion e sys.triple.nonneg_unit), by rintro _ ⟨m, rfl⟩; exact h0 m⟩
  exact ⟨hlub, hanti, h0, hglb⟩

/-- Order-completeness properties of `cesaroTailInf` and `cesaroLiminf` for `0 ≤ f`. -/
lemma cesaroTailInf_props {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {f : ↥sys.triple.l1Space} (hf : 0 ≤ f) :
    (∀ m, IsGLB (Set.range fun k : ℕ ↦ (cesaroMean sys.extL1Op (m + k) f).1)
      (cesaroTailInf sys f m)) ∧
    Monotone (cesaroTailInf sys f) ∧
    (∀ m, cesaroTailInf sys f m ≤ cesaroUniformBound sys f) ∧
    IsLUB (Set.range (cesaroTailInf sys f)) (cesaroLiminf sys f) := by
  have hbdd_inf : ∀ m, BddBelow (Set.range fun k : ℕ ↦ (cesaroMean sys.extL1Op (m + k) f).1) :=
    fun m ↦ ⟨0, by rintro _ ⟨k, rfl⟩; exact cesaroMean_nonneg_of_nonneg sys hf _⟩
  have hglb : ∀ m, IsGLB (Set.range fun k : ℕ ↦ (cesaroMean sys.extL1Op (m + k) f).1)
      (cesaroTailInf sys f m) :=
    fun m ↦ isGLB_latticeInf_of_bdd (Set.range_nonempty _) (hbdd_inf m)
  have hmono : Monotone (cesaroTailInf sys f) := by
    intro m m' hmm'
    refine (hglb m').2 ?_
    rintro _ ⟨k, rfl⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmm'
    have hidx : m + d + k = m + (d + k) := by omega
    simpa only [hidx] using (hglb m).1 ⟨d + k, rfl⟩
  have hU : ∀ m, cesaroTailInf sys f m ≤ cesaroUniformBound sys f := fun m ↦
    ((hglb m).1 ⟨0, rfl⟩).trans (cesaroMean_coe_le_uniformBound sys hf (m + 0))
  have hlub := isLUB_latticeSup_of_bdd (Set.range_nonempty _)
    ⟨cesaroUniformBound sys f, by rintro _ ⟨m, rfl⟩; exact hU m⟩
  exact ⟨hglb, hmono, hU, hlub⟩

/-- For `0 ≤ f`, the Cesàro `liminf` lies below the Cesàro `limsup`. -/
lemma cesaroLiminf_le_cesaroLimsup {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {f : ↥sys.triple.l1Space} (hf : 0 ≤ f) :
    cesaroLiminf sys f ≤ cesaroLimsup sys f := by
  obtain ⟨hlub_u, _, _, hglb_u⟩ := cesaroTailSup_props sys hf
  obtain ⟨hglb_v, _, _, hlub_v⟩ := cesaroTailInf_props sys hf
  refine hglb_u.2 ?_
  rintro _ ⟨m₂, rfl⟩
  refine hlub_v.2 ?_
  rintro _ ⟨m₁, rfl⟩
  set m := max m₁ m₂
  obtain ⟨d₁, hd₁⟩ := Nat.exists_eq_add_of_le (le_max_left m₁ m₂)
  obtain ⟨d₂, hd₂⟩ := Nat.exists_eq_add_of_le (le_max_right m₁ m₂)
  have h1 : cesaroTailInf sys f m₁ ≤ (cesaroMean sys.extL1Op m f).1 := by
    have hm : m = m₁ + d₁ := hd₁
    rw [hm]; exact (hglb_v m₁).1 ⟨d₁, rfl⟩
  have h2 : (cesaroMean sys.extL1Op m f).1 ≤ cesaroTailSup sys f m₂ := by
    have hm : m = m₂ + d₂ := hd₂
    rw [hm]; exact (hlub_u m₂).1 ⟨d₂, rfl⟩
  exact h1.trans h2

private lemma cesaroMean_succ_identities {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {f : ↥sys.triple.l1Space} (hf : 0 ≤ f)
    (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) / (n + 1 : ℝ)) • sys.extL1Op (cesaroMean sys.extL1Op n f) ≤
        cesaroMean sys.extL1Op (n + 1) f ∧
      sys.extL1Op (cesaroMean sys.extL1Op n f) ≤
        ((n + 1 : ℝ) / (n : ℝ)) • cesaroMean sys.extL1Op (n + 1) f := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsum : partialSum sys.extL1Op (n + 1) f = f + sys.extL1Op (partialSum sys.extL1Op n f) :=
    partialSum_succ sys.extL1Op n f
  have hmean_eq : cesaroMean sys.extL1Op (n + 1) f =
      ((n + 1 : ℝ)⁻¹) • f +
        ((n : ℝ) / (n + 1 : ℝ)) • sys.extL1Op (cesaroMean sys.extL1Op n f) := by
    rw [cesaroMean_def, cesaroMean_def]
    simp only [← partialSum_def]
    rw [hsum, Nat.cast_add_one, smul_add, map_smul, smul_smul]
    congr 2
    field_simp
  have hle1 : ((n : ℝ) / (n + 1 : ℝ)) • sys.extL1Op (cesaroMean sys.extL1Op n f) ≤
      cesaroMean sys.extL1Op (n + 1) f := by
    rw [hmean_eq]
    exact le_add_of_nonneg_left (smul_nonneg (by positivity) hf)
  refine ⟨hle1, ?_⟩
  have hmul := smul_le_smul_of_nonneg_left hle1 (show (0 : ℝ) ≤ (n + 1 : ℝ) / (n : ℝ) by positivity)
  have hcancel : ((n + 1 : ℝ) / (n : ℝ)) * ((n : ℝ) / (n + 1 : ℝ)) = 1 := by
    field_simp [hn_pos.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]
  rwa [smul_smul, hcancel, one_smul] at hmul

private lemma cesaroMean_succ_le {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {f : ↥sys.triple.l1Space} (hf : 0 ≤ f) (n : ℕ) :
    cesaroMean sys.extL1Op (n + 1) f ≤
      ((n + 1 : ℝ)⁻¹) • f + sys.extL1Op (cesaroMean sys.extL1Op n f) := by
  let _ : SMulPosMono ℝ ↥sys.triple.l1Space :=
    SMulPosMono.lift Subtype.val Iff.rfl (fun _ _ ↦ rfl) rfl
  rcases eq_or_ne n 0 with rfl | hn
  · simp [cesaroMean_def]
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hsum : partialSum sys.extL1Op (n + 1) f = f + sys.extL1Op (partialSum sys.extL1Op n f) :=
      partialSum_succ sys.extL1Op n f
    have hmean_eq : cesaroMean sys.extL1Op (n + 1) f =
        ((n + 1 : ℝ)⁻¹) • f +
          ((n : ℝ) / (n + 1 : ℝ)) • sys.extL1Op (cesaroMean sys.extL1Op n f) := by
      rw [cesaroMean_def, cesaroMean_def]
      simp only [← partialSum_def]
      rw [hsum, Nat.cast_add_one, smul_add, map_smul, smul_smul]
      congr 2
      field_simp
    rw [hmean_eq]
    refine add_le_add_right ?_ _
    have hle1 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    exact (smul_le_smul_of_nonneg_right hle1
      (sys.isLatticeHom_extL1Op.nonneg_of_nonneg
        (cesaroMean_nonneg_of_nonneg sys hf n))).trans_eq (one_smul ℝ _)

/-- Truncations `cesaroLimsup sys f ⊓ (M • 1)` and `cesaroLiminf sys f ⊓ (M • 1)` belong to
`L^1(T)` and are fixed by `sys.extL1Op`. -/
lemma trunc_cesaroLimsup_in_l1_invariant {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {f : ↥sys.triple.l1Space} (hf : 0 ≤ f) (M : ℕ) :
    ∃ (uM vM : ↥sys.triple.l1Space),
      uM.1 = cesaroLimsup sys f ⊓ ((M : ℝ) • 1) ∧
      vM.1 = cesaroLiminf sys f ⊓ ((M : ℝ) • 1) ∧
      sys.extL1Op uM = uM ∧ sys.extL1Op vM = vM := by
  let _ : IsDedekindComplete ↥sys.triple.l1Space := sys.triple.instIsDedekindCompleteL1Space
  let _ : IsArchimedeanLatticeGroup ↥sys.triple.l1Space :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  let _ : SMulPosMono ℝ ↥sys.triple.l1Space :=
    SMulPosMono.lift Subtype.val Iff.rfl (fun _ _ ↦ rfl) rfl
  have he0 : 0 ≤ sys.triple.l1Unit := sys.triple.conditionalRieszTriple_extCondExp.nonneg_unit
  let x : ℕ → ↥sys.triple.l1Space :=
    fun n ↦ cesaroMean sys.extL1Op n f ⊓ ((M : ℝ) • sys.triple.l1Unit)
  have hx0 : ∀ n, 0 ≤ x n := fun n ↦
    le_inf (cesaroMean_nonneg_of_nonneg sys hf n) (smul_nonneg (Nat.cast_nonneg M) he0)
  have hxM : ∀ n, x n ≤ (M : ℝ) • sys.triple.l1Unit := fun _ ↦ inf_le_right
  let useq : ℕ → ↥sys.triple.l1Space := fun m ↦ latticeSup (Set.range fun k : ℕ ↦ x (m + k))
  let vseq : ℕ → ↥sys.triple.l1Space := fun m ↦ latticeInf (Set.range fun k : ℕ ↦ x (m + k))
  have huseq_lub : ∀ m, IsLUB (Set.range fun k : ℕ ↦ x (m + k)) (useq m) := fun m ↦
    isLUB_latticeSup_of_bdd (Set.range_nonempty _) ⟨_, by rintro _ ⟨k, rfl⟩; exact hxM _⟩
  have hvseq_glb : ∀ m, IsGLB (Set.range fun k : ℕ ↦ x (m + k)) (vseq m) := fun m ↦
    isGLB_latticeInf_of_bdd (Set.range_nonempty _) ⟨0, by rintro _ ⟨k, rfl⟩; exact hx0 _⟩
  let uM : ↥sys.triple.l1Space := latticeInf (Set.range useq)
  let vM : ↥sys.triple.l1Space := latticeSup (Set.range vseq)
  have huM_glb : IsGLB (Set.range useq) uM :=
    isGLB_latticeInf_of_bdd (Set.range_nonempty _)
      ⟨0, by rintro _ ⟨m, rfl⟩; exact (hx0 (m + 0)).trans ((huseq_lub m).1 ⟨0, rfl⟩)⟩
  have hvM_lub : IsLUB (Set.range vseq) vM :=
    isLUB_latticeSup_of_bdd (Set.range_nonempty _)
      ⟨_, by rintro _ ⟨m, rfl⟩; exact ((hvseq_glb m).1 ⟨0, rfl⟩).trans (hxM (m + 0))⟩
  obtain ⟨hlub_u, _, _, hglb_u⟩ := cesaroTailSup_props sys hf
  obtain ⟨hglb_v, _, _, hlub_v⟩ := cesaroTailInf_props sys hf
  have huseq_val : ∀ m, (useq m).1 = cesaroTailSup sys f m ⊓ ((M : ℝ) • 1) := by
    intro m
    have hL := sys.triple.isRegularSublattice_l1Space.isLUB (Set.range_nonempty _) (huseq_lub m)
    have hE := isLUB_image_inf_right (hlub_u m)
      ((M : ℝ) • (1 : UniversalCompletion e sys.triple.nonneg_unit))
    have hset : Subtype.val '' Set.range (fun k : ℕ ↦ x (m + k)) =
        (· ⊓ ((M : ℝ) • (1 : UniversalCompletion e sys.triple.nonneg_unit))) ''
          Set.range (fun k : ℕ ↦ (cesaroMean sys.extL1Op (m + k) f).1) := by
      ext z
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, x]
      rfl
    exact (hset ▸ hL).unique hE
  have hvseq_val : ∀ m, (vseq m).1 = cesaroTailInf sys f m ⊓ ((M : ℝ) • 1) := by
    intro m
    have hL := sys.triple.isRegularSublattice_l1Space.isGLB (Set.range_nonempty _) (hvseq_glb m)
    have hE := isGLB_image_inf_right (Set.range_nonempty _) (hglb_v m)
      ((M : ℝ) • (1 : UniversalCompletion e sys.triple.nonneg_unit))
    have hset : Subtype.val '' Set.range (fun k : ℕ ↦ x (m + k)) =
        (· ⊓ ((M : ℝ) • (1 : UniversalCompletion e sys.triple.nonneg_unit))) ''
          Set.range (fun k : ℕ ↦ (cesaroMean sys.extL1Op (m + k) f).1) := by
      ext z
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, x]
      rfl
    exact (hset ▸ hL).unique hE
  have huM_val : uM.1 = cesaroLimsup sys f ⊓ ((M : ℝ) • 1) := by
    have hL := sys.triple.isRegularSublattice_l1Space.isGLB (Set.range_nonempty _) huM_glb
    have hE := isGLB_image_inf_right (Set.range_nonempty _) hglb_u
      ((M : ℝ) • (1 : UniversalCompletion e sys.triple.nonneg_unit))
    have hset : Subtype.val '' Set.range useq =
        (· ⊓ ((M : ℝ) • (1 : UniversalCompletion e sys.triple.nonneg_unit))) ''
          Set.range (cesaroTailSup sys f) := by
      ext z
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, huseq_val]
    exact (hset ▸ hL).unique hE
  have hvM_val : vM.1 = cesaroLiminf sys f ⊓ ((M : ℝ) • 1) := by
    have hL := sys.triple.isRegularSublattice_l1Space.isLUB (Set.range_nonempty _) hvM_lub
    have hE := isLUB_image_inf_right hlub_v
      ((M : ℝ) • (1 : UniversalCompletion e sys.triple.nonneg_unit))
    have hset : Subtype.val '' Set.range vseq =
        (· ⊓ ((M : ℝ) • (1 : UniversalCompletion e sys.triple.nonneg_unit))) ''
          Set.range (cesaroTailInf sys f) := by
      ext z
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, hvseq_val]
    exact (hset ▸ hL).unique hE
  have hx_step : ∀ m k : ℕ, 1 ≤ m →
      ((m : ℝ) / (m + 1 : ℝ)) • sys.extL1Op (x (m + k)) ≤ x (m + 1 + k) ∧
        sys.extL1Op (x (m + k)) ≤ ((m + 1 : ℝ) / (m : ℝ)) • x (m + 1 + k) := by
    intro m k hm
    set n := m + k
    have hn : 1 ≤ n := by omega
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    obtain ⟨hs1, hs2⟩ := cesaroMean_succ_identities sys hf n hn
    have hSx : sys.extL1Op (x n) =
        sys.extL1Op (cesaroMean sys.extL1Op n f) ⊓ ((M : ℝ) • sys.triple.l1Unit) := by
      dsimp only [x]
      rw [sys.isLatticeHom_extL1Op.map_inf, map_smul, sys.extL1Op_l1Unit]
    have hS0 : 0 ≤ sys.extL1Op (cesaroMean sys.extL1Op n f) :=
      sys.isLatticeHom_extL1Op.nonneg_of_nonneg (cesaroMean_nonneg_of_nonneg sys hf n)
    have hM0 : 0 ≤ (M : ℝ) • sys.triple.l1Unit := smul_nonneg (Nat.cast_nonneg M) he0
    have hratio1 : (m : ℝ) / (m + 1 : ℝ) ≤ (n : ℝ) / (n + 1 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hcast : (n : ℝ) = (m : ℝ) + (k : ℝ) := by simp [n]
      rw [hcast]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hratio1_le_one : (m : ℝ) / (m + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hratio2 : (n + 1 : ℝ) / (n : ℝ) ≤ (m + 1 : ℝ) / (m : ℝ) := by
      rw [div_le_div_iff₀ hn_pos hm_pos]
      have hcast : (n : ℝ) = (m : ℝ) + (k : ℝ) := by simp [n]
      rw [hcast]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hratio2_ge_one : 1 ≤ (m + 1 : ℝ) / (m : ℝ) := by
      rw [one_le_div hm_pos]; linarith
    refine ⟨?_, ?_⟩
    · calc ((m : ℝ) / (m + 1 : ℝ)) • sys.extL1Op (x n)
          ≤ ((m : ℝ) / (m + 1 : ℝ)) • sys.extL1Op (cesaroMean sys.extL1Op n f) ⊓
              (((m : ℝ) / (m + 1 : ℝ)) • ((M : ℝ) • sys.triple.l1Unit)) := by
            rw [hSx]
            exact le_inf
              (smul_le_smul_of_nonneg_left inf_le_left (by positivity))
              (smul_le_smul_of_nonneg_left inf_le_right (by positivity))
        _ ≤ ((n : ℝ) / (n + 1 : ℝ)) • sys.extL1Op (cesaroMean sys.extL1Op n f) ⊓
              ((1 : ℝ) • ((M : ℝ) • sys.triple.l1Unit)) :=
            inf_le_inf (smul_le_smul_of_nonneg_right hratio1 hS0)
              (smul_le_smul_of_nonneg_right hratio1_le_one hM0)
        _ ≤ x (m + 1 + k) := by
            rw [one_smul, show m + 1 + k = n + 1 by omega]
            exact inf_le_inf_right _ hs1
    · have h1 :
          sys.extL1Op (x n) ≤ ((m + 1 : ℝ) / (m : ℝ)) • cesaroMean sys.extL1Op (n + 1) f :=
        (hSx ▸ inf_le_left).trans
          (hs2.trans (smul_le_smul_of_nonneg_right hratio2 (cesaroMean_nonneg_of_nonneg sys hf _)))
      have h2 :
          sys.extL1Op (x n) ≤ ((m + 1 : ℝ) / (m : ℝ)) • ((M : ℝ) • sys.triple.l1Unit) :=
        (hSx ▸ inf_le_right).trans
          ((one_smul ℝ _).symm.trans_le (smul_le_smul_of_nonneg_right hratio2_ge_one hM0))
      have h3 := le_inf h1 h2
      rw [← smul_inf_of_nonneg (show (0 : ℝ) ≤ (m + 1 : ℝ) / (m : ℝ) by positivity)] at h3
      exact h3.trans_eq (by dsimp only [x]; rw [show n + 1 = m + 1 + k by omega])
  have hx_upper : ∀ n : ℕ, x (n + 1) ≤ ((n + 1 : ℝ)⁻¹) • f + sys.extL1Op (x n) := by
    intro n
    have hSx : sys.extL1Op (x n) =
        sys.extL1Op (cesaroMean sys.extL1Op n f) ⊓ ((M : ℝ) • sys.triple.l1Unit) := by
      dsimp only [x]
      rw [sys.isLatticeHom_extL1Op.map_inf, map_smul, sys.extL1Op_l1Unit]
    have hf_term0 : 0 ≤ ((n + 1 : ℝ)⁻¹) • f := smul_nonneg (by positivity) hf
    have h1 : x (n + 1) - ((n + 1 : ℝ)⁻¹) • f ≤ sys.extL1Op (cesaroMean sys.extL1Op n f) :=
      sub_le_iff_le_add'.mpr ((inf_le_left : x (n + 1) ≤ _).trans (cesaroMean_succ_le sys hf n))
    have h2 : x (n + 1) - ((n + 1 : ℝ)⁻¹) • f ≤ (M : ℝ) • sys.triple.l1Unit :=
      sub_le_iff_le_add'.mpr
        ((inf_le_right : x (n + 1) ≤ _).trans (le_add_of_nonneg_left hf_term0))
    exact sub_le_iff_le_add'.mp (hSx ▸ le_inf h1 h2)
  have huseq_step : ∀ m : ℕ, 1 ≤ m →
      ((m : ℝ) / (m + 1 : ℝ)) • sys.extL1Op (useq m) ≤ useq (m + 1) := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hlub_S := isLUB_image_of_isLatticeHom_of_isOrderContinuous
      sys.isLatticeHom_extL1Op sys.isOrderContinuous_extL1Op (huseq_lub m)
    have hlub_c : IsLUB (Set.range fun k : ℕ ↦ ((m : ℝ) / (m + 1 : ℝ)) • sys.extL1Op (x (m + k)))
        (((m : ℝ) / (m + 1 : ℝ)) • sys.extL1Op (useq m)) := by
      have hr : Set.range (fun k : ℕ ↦ ((m : ℝ) / (m + 1 : ℝ)) • sys.extL1Op (x (m + k))) =
          (((m : ℝ) / (m + 1 : ℝ)) • ·) '' Set.range (fun k : ℕ ↦ sys.extL1Op (x (m + k))) := by
        ext; simp
      rw [hr]
      exact isLUB_image_smul_of_pos (by positivity) hlub_S
    refine hlub_c.2 ?_
    rintro _ ⟨k, rfl⟩
    exact (hx_step m k hm).1.trans ((huseq_lub (m + 1)).1 ⟨k, rfl⟩)
  have hvseq_step : ∀ m : ℕ, 1 ≤ m →
      sys.extL1Op (vseq m) ≤ ((m + 1 : ℝ) / (m : ℝ)) • vseq (m + 1) := by
    intro m hm
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hglb_S := isGLB_image_of_isLatticeHom_of_isOrderContinuous
      sys.isLatticeHom_extL1Op sys.isOrderContinuous_extL1Op (hvseq_glb m)
    have hglb_c : IsGLB (Set.range fun k : ℕ ↦ ((m + 1 : ℝ) / (m : ℝ)) • x (m + 1 + k))
        (((m + 1 : ℝ) / (m : ℝ)) • vseq (m + 1)) := by
      have hr : Set.range (fun k : ℕ ↦ ((m + 1 : ℝ) / (m : ℝ)) • x (m + 1 + k)) =
          (((m + 1 : ℝ) / (m : ℝ)) • ·) '' Set.range (fun k : ℕ ↦ x (m + 1 + k)) := by
        ext; simp
      rw [hr]
      exact isGLB_image_smul_of_pos (by positivity) (hvseq_glb (m + 1))
    refine hglb_c.2 ?_
    rintro _ ⟨k, rfl⟩
    exact (hglb_S.1 ⟨k, rfl⟩).trans (hx_step m k hm).2
  have huM_inv : sys.extL1Op uM = uM := by
    have huM0 : 0 ≤ uM := huM_glb.2 (by
      rintro _ ⟨m, rfl⟩; exact (hx0 (m + 0)).trans ((huseq_lub m).1 ⟨0, rfl⟩))
    have hSuM0 : 0 ≤ sys.extL1Op uM := sys.isLatticeHom_extL1Op.nonneg_of_nonneg huM0
    have hanti_useq : Antitone useq := by
      intro a b hab
      refine (huseq_lub b).2 ?_
      rintro _ ⟨l, rfl⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      have hidx : a + d + l = a + (d + l) := by omega
      simpa only [hidx] using (huseq_lub a).1 ⟨d + l, rfl⟩
    have hle1 : sys.extL1Op uM ≤ uM := by
      refine sub_nonpos.mp
        (IsArchimedeanLatticeGroup.le_zero_of_forall_pos_smul hSuM0 fun ε hε ↦ ?_)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      set m := k + 1
      have hm1 : 1 ≤ m := by omega
      have hlb :
          sys.extL1Op uM - ((m : ℝ)⁻¹) • sys.extL1Op uM ∈ lowerBounds (Set.range useq) := by
        rintro _ ⟨j, rfl⟩
        set n := max j m
        have hn1 : 1 ≤ n := hm1.trans (le_max_right j m)
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hmn : (m : ℝ) ≤ n := Nat.cast_le.mpr (le_max_right j m)
        have hcoef1 : (1 : ℝ) - (m : ℝ)⁻¹ ≤ (m : ℝ) / ((m : ℝ) + 1) := by
          rw [sub_le_iff_le_add]
          have h2 : ((m : ℝ) + 1) * (m : ℝ)⁻¹ = 1 + (m : ℝ)⁻¹ := by
            rw [add_mul, mul_inv_cancel₀ hm_pos.ne', one_mul]
          have h1 :
              ((m : ℝ) + 1) * 1 ≤ ((m : ℝ) + 1) * ((m : ℝ) / ((m : ℝ) + 1) + (m : ℝ)⁻¹) := by
            rw [mul_add, mul_div_cancel₀ _ (show (m : ℝ) + 1 ≠ 0 by positivity), h2]
            linarith [inv_pos.mpr hm_pos]
          exact le_of_mul_le_mul_left h1 (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
        have hcoef2 : (m : ℝ) / ((m : ℝ) + 1) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have h1 : ((n : ℝ) / ((n : ℝ) + 1)) • sys.extL1Op uM ≤ useq (n + 1) :=
          (smul_le_smul_of_nonneg_left (sys.isLatticeHom_extL1Op.monotone (huM_glb.1 ⟨n, rfl⟩))
            (by positivity)).trans (huseq_step n hn1)
        have h2 : sys.extL1Op uM - ((m : ℝ)⁻¹) • sys.extL1Op uM ≤
            ((n : ℝ) / ((n : ℝ) + 1)) • sys.extL1Op uM := by
          calc sys.extL1Op uM - ((m : ℝ)⁻¹) • sys.extL1Op uM
              = ((1 : ℝ) + -((m : ℝ)⁻¹)) • sys.extL1Op uM := by
                  rw [add_smul, one_smul, neg_smul, sub_eq_add_neg]
            _ ≤ ((n : ℝ) / ((n : ℝ) + 1)) • sys.extL1Op uM :=
                smul_le_smul_of_nonneg_right
                  (by rw [← sub_eq_add_neg]; exact hcoef1.trans hcoef2) hSuM0
        exact (h2.trans h1).trans (hanti_useq (by omega : j ≤ n + 1))
      have hle_uM := huM_glb.2 hlb
      have hlt : ((m : ℝ)⁻¹) < ε := by simpa [one_div, m] using hk
      calc sys.extL1Op uM - uM ≤ ((m : ℝ)⁻¹) • sys.extL1Op uM := sub_le_comm.mp hle_uM
        _ ≤ ε • sys.extL1Op uM := smul_le_smul_of_nonneg_right hlt.le hSuM0
    have hle2 : uM ≤ sys.extL1Op uM := by
      have hglb_Su := isGLB_image_of_isLatticeHom_of_isOrderContinuous
        sys.isLatticeHom_extL1Op sys.isOrderContinuous_extL1Op huM_glb
      have huseq_up : ∀ i : ℕ, useq (i + 1) ≤ ((i + 1 : ℝ)⁻¹) • f + sys.extL1Op (useq i) := by
        intro i
        refine (huseq_lub (i + 1)).2 ?_
        rintro _ ⟨l, rfl⟩
        dsimp only
        have hidx : i + 1 + l = (i + l) + 1 := by omega
        rw [hidx]
        have hinv_le : ((i + l : ℕ) + 1 : ℝ)⁻¹ ≤ ((i : ℕ) + 1 : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) (by push_cast; linarith)
        calc x ((i + l) + 1)
            ≤ ((i + l : ℕ) + 1 : ℝ)⁻¹ • f + sys.extL1Op (x (i + l)) := hx_upper (i + l)
          _ ≤ ((i : ℕ) + 1 : ℝ)⁻¹ • f + sys.extL1Op (useq i) :=
              add_le_add (smul_le_smul_of_nonneg_right hinv_le hf)
                (sys.isLatticeHom_extL1Op.monotone ((huseq_lub i).1 ⟨l, rfl⟩))
      refine sub_nonpos.mp (IsArchimedeanLatticeGroup.le_zero_of_forall_pos_smul hf fun ε hε ↦ ?_)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      set m := k + 1
      have hlb : uM - ((m + 1 : ℝ)⁻¹) • f ≤ sys.extL1Op uM := by
        refine hglb_Su.2 ?_
        rintro _ ⟨j, rfl⟩
        set n := max j m
        have hu_le : uM ≤ useq (n + 1) := huM_glb.1 ⟨n + 1, rfl⟩
        have hinv_le : ((n : ℕ) + 1 : ℝ)⁻¹ ≤ ((m : ℕ) + 1 : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_right j m) 1)
        have h1 : uM ≤ ((m + 1 : ℝ)⁻¹) • f + sys.extL1Op (useq j) := by
          calc uM ≤ useq (n + 1) := hu_le
            _ ≤ ((n + 1 : ℝ)⁻¹) • f + sys.extL1Op (useq n) := huseq_up n
            _ ≤ ((m + 1 : ℝ)⁻¹) • f + sys.extL1Op (useq j) :=
                add_le_add (smul_le_smul_of_nonneg_right hinv_le hf)
                  (sys.isLatticeHom_extL1Op.monotone (hanti_useq (le_max_left j m)))
        exact sub_le_iff_le_add'.mpr h1
      have hlt : ((m + 1 : ℝ)⁻¹) < ε := by
        have h1 : (1 : ℝ) / ((m : ℝ) + 1) < (1 : ℝ) / ((k : ℝ) + 1) := by
          rw [one_div_lt_one_div (by positivity) (by positivity)]
          dsimp only [m]; push_cast; linarith
        simpa [one_div] using h1.trans hk
      calc uM - sys.extL1Op uM ≤ ((m + 1 : ℝ)⁻¹) • f := sub_le_comm.mp hlb
        _ ≤ ε • f := smul_le_smul_of_nonneg_right hlt.le hf
    exact le_antisymm hle1 hle2
  have hvM_inv : sys.extL1Op vM = vM := by
    have hvM0 : 0 ≤ vM :=
      ((hvseq_glb 0).2 (by rintro _ ⟨k, rfl⟩; exact hx0 _)).trans (hvM_lub.1 ⟨0, rfl⟩)
    have hSvM0 : 0 ≤ sys.extL1Op vM := sys.isLatticeHom_extL1Op.nonneg_of_nonneg hvM0
    have hM0 : 0 ≤ (M : ℝ) • sys.triple.l1Unit := smul_nonneg (Nat.cast_nonneg M) he0
    have hvM_le_M : vM ≤ (M : ℝ) • sys.triple.l1Unit :=
      hvM_lub.2 (by rintro _ ⟨j, rfl⟩; exact ((hvseq_glb j).1 ⟨0, rfl⟩).trans (hxM _))
    have hmono_vseq : Monotone vseq := by
      intro a b hab
      refine (hvseq_glb b).2 ?_
      rintro _ ⟨l, rfl⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      have hidx : a + d + l = a + (d + l) := by omega
      simpa only [hidx] using (hvseq_glb a).1 ⟨d + l, rfl⟩
    have hvseq_dir : DirectedOn (· ≤ ·) (Set.range vseq) := by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact ⟨vseq (max a b), ⟨max a b, rfl⟩,
        hmono_vseq (le_max_left a b), hmono_vseq (le_max_right a b)⟩
    have hlub_Sv : IsLUB (Set.range fun m ↦ sys.extL1Op (vseq m)) (sys.extL1Op vM) :=
      isLUB_image_of_directedOn_of_isOrderContinuous
        sys.isOrderContinuous_extL1Op sys.isLatticeHom_extL1Op.monotone hvseq_dir hvM_lub
    have hle1 : sys.extL1Op vM ≤ vM := by
      refine sub_nonpos.mp (IsArchimedeanLatticeGroup.le_zero_of_forall_pos_smul hM0 fun ε hε ↦ ?_)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      set m := k + 1
      have hm1 : 1 ≤ m := by omega
      have hcoef : ((m : ℝ) + 1) / (m : ℝ) = 1 + (m : ℝ)⁻¹ := by
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        rw [add_div, div_self hm_pos.ne', one_div]
      have hub : sys.extL1Op vM ≤ vM + ((m : ℝ)⁻¹) • ((M : ℝ) • sys.triple.l1Unit) := by
        refine hlub_Sv.2 ?_
        rintro _ ⟨j, rfl⟩
        set n := max j m
        have h1 : sys.extL1Op (vseq j) ≤ sys.extL1Op (vseq n) :=
          sys.isLatticeHom_extL1Op.monotone (hmono_vseq (le_max_left j m))
        have h2 : sys.extL1Op (vseq n) ≤ ((n + 1 : ℝ) / (n : ℝ)) • vseq (n + 1) :=
          hvseq_step n (hm1.trans (le_max_right j m))
        have h3 : ((n + 1 : ℝ) / (n : ℝ)) • vseq (n + 1) ≤ ((m + 1 : ℝ) / (m : ℝ)) • vM := by
          have hrat : (n + 1 : ℝ) / (n : ℝ) ≤ (m + 1 : ℝ) / (m : ℝ) := by
            have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
            rw [div_le_div_iff₀ hn_pos hm_pos]
            have hmn : (m : ℝ) ≤ n := Nat.cast_le.mpr (le_max_right j m)
            nlinarith
          exact (smul_le_smul_of_nonneg_left (hvM_lub.1 ⟨n + 1, rfl⟩) (by positivity)).trans
            (smul_le_smul_of_nonneg_right hrat hvM0)
        have h4 : ((m + 1 : ℝ) / (m : ℝ)) • vM ≤
            vM + ((m : ℝ)⁻¹) • ((M : ℝ) • sys.triple.l1Unit) := by
          rw [hcoef, add_smul, one_smul]
          exact add_le_add_right (smul_le_smul_of_nonneg_left hvM_le_M (by positivity)) _
        exact ((h1.trans h2).trans h3).trans h4
      have hlt : ((m : ℝ)⁻¹) < ε := by simpa [one_div, m] using hk
      calc sys.extL1Op vM - vM ≤ ((m : ℝ)⁻¹) • ((M : ℝ) • sys.triple.l1Unit) :=
            sub_le_iff_le_add'.mpr hub
        _ ≤ ε • ((M : ℝ) • sys.triple.l1Unit) := smul_le_smul_of_nonneg_right hlt.le hM0
    have hle2 : vM ≤ sys.extL1Op vM := by
      have hvseq_up : ∀ i : ℕ, vseq (i + 1) ≤ ((i + 1 : ℝ)⁻¹) • f + sys.extL1Op (vseq i) := by
        intro i
        have hglb_Si := isGLB_image_of_isLatticeHom_of_isOrderContinuous
          sys.isLatticeHom_extL1Op sys.isOrderContinuous_extL1Op (hvseq_glb i)
        refine sub_le_iff_le_add'.mp (hglb_Si.2 ?_)
        rintro _ ⟨l, rfl⟩
        have hinv_le : ((i + l : ℕ) + 1 : ℝ)⁻¹ ≤ ((i : ℕ) + 1 : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) (by push_cast; linarith)
        have h1 : vseq (i + 1) ≤ ((i + 1 : ℝ)⁻¹) • f + sys.extL1Op (x (i + l)) := by
          calc vseq (i + 1) ≤ x (i + 1 + l) := (hvseq_glb (i + 1)).1 ⟨l, rfl⟩
            _ = x ((i + l) + 1) := by rw [show i + 1 + l = (i + l) + 1 by omega]
            _ ≤ ((i + l : ℕ) + 1 : ℝ)⁻¹ • f + sys.extL1Op (x (i + l)) := hx_upper (i + l)
            _ ≤ ((i : ℕ) + 1 : ℝ)⁻¹ • f + sys.extL1Op (x (i + l)) :=
                add_le_add_left (smul_le_smul_of_nonneg_right hinv_le hf) _
        exact sub_le_iff_le_add'.mpr h1
      refine sub_nonpos.mp (IsArchimedeanLatticeGroup.le_zero_of_forall_pos_smul hf fun ε hε ↦ ?_)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      set m := k + 1
      have hub : vM ≤ ((m + 1 : ℝ)⁻¹) • f + sys.extL1Op vM := by
        refine hvM_lub.2 ?_
        rintro _ ⟨j, rfl⟩
        set n := max j m
        have hinv_le : ((n : ℕ) + 1 : ℝ)⁻¹ ≤ ((m : ℕ) + 1 : ℝ)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_right j m) 1)
        calc vseq j ≤ vseq (n + 1) := hmono_vseq (by omega)
          _ ≤ ((n + 1 : ℝ)⁻¹) • f + sys.extL1Op (vseq n) := hvseq_up n
          _ ≤ ((m + 1 : ℝ)⁻¹) • f + sys.extL1Op vM :=
              add_le_add (smul_le_smul_of_nonneg_right hinv_le hf)
                (sys.isLatticeHom_extL1Op.monotone (hvM_lub.1 ⟨n, rfl⟩))
      have hlt : ((m + 1 : ℝ)⁻¹) < ε := by
        have h1 : (1 : ℝ) / ((m : ℝ) + 1) < (1 : ℝ) / ((k : ℝ) + 1) := by
          rw [one_div_lt_one_div (by positivity) (by positivity)]
          dsimp only [m]; push_cast; linarith
        simpa [one_div] using h1.trans hk
      calc vM - sys.extL1Op vM ≤ ((m + 1 : ℝ)⁻¹) • f := sub_le_iff_le_add.mpr hub
        _ ≤ ε • f := smul_le_smul_of_nonneg_right hlt.le hf
    exact le_antisymm hle1 hle2
  exact ⟨uM, vM, huM_val, hvM_val, huM_inv, hvM_inv⟩

end BirkhoffL1

end Papers.arxiv_2312_12454
