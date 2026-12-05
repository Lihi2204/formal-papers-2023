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

public import Papers.arxiv_2312_12454.BirkhoffL1

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Ergodicity Characterization via Cesàro Convergence on $L^1(T)$

This module formalizes the Birkhoff Individual Ergodic Theorem on `L^1(T)` and Theorem
`\label{L1}` (Section 4 of Azouzi and Masmoudi, `arXiv:2312.12454`), proving under standard Lean
axioms that a conditional expectation preserving system `(E, T, S, e)` is ergodic if and only if
the Cesàro averages of the extended operator `Ŝ = sys.extL1Op` order-converge to
`T̂ f = sys.triple.extCondExp f` for every `f ∈ L^1(T)`:

1. **Birkhoff Individual Ergodic Theorem on `L^1(T)` (`CondExpPreservingSystem.cesaroLimitL1`)**:
   for every `f : ↥sys.triple.l1Space`, the Cesàro means `(cesaroMean sys.extL1Op n f).1`
   order-converge in `UniversalCompletion e` to a unique `Ŝ`-invariant limit
   `sys.cesaroLimitL1 f : ↥sys.triple.l1Space` satisfying
   `sys.extL1Op (sys.cesaroLimitL1 f) = sys.cesaroLimitL1 f` and
   `sys.triple.extCondExp (sys.cesaroLimitL1 f) = sys.triple.extCondExp f`.
2. **Theorem 10**:
   `CondExpPreservingSystem.isErgodic_iff_forall_cesaroLimitL1_eq_extCondExp` and
   `CondExpPreservingSystem.isErgodic_iff_forall_orderTendsto_cesaroMean_extCondExp`.
3. **Non-vacuity witnesses (`fin2SwapSystem`)**: instantiation of Theorem 10 on
   `fin2SwapSystem`.

## Main declarations

* `Papers.arxiv_2312_12454.CondExpPreservingSystem.cesaroLimitL1`
* `Papers.arxiv_2312_12454.CondExpPreservingSystem.orderTendsto_cesaroMean_cesaroLimitL1`,
  `Papers.arxiv_2312_12454.CondExpPreservingSystem.cesaroLimitL1_unique`
* `Papers.arxiv_2312_12454.CondExpPreservingSystem.extL1Op_cesaroLimitL1`,
  `Papers.arxiv_2312_12454.CondExpPreservingSystem.extCondExp_cesaroLimitL1`
* `CondExpPreservingSystem.isErgodic_iff_forall_cesaroLimitL1_eq_extCondExp`,
  `CondExpPreservingSystem.isErgodic_iff_forall_orderTendsto_cesaroMean_extCondExp`

## Source correspondence

* `\label{L1}` (Theorem 10, Section 4 of `arXiv:2312.12454`):
  `CondExpPreservingSystem.isErgodic_iff_forall_cesaroLimitL1_eq_extCondExp`,
  `CondExpPreservingSystem.isErgodic_iff_forall_orderTendsto_cesaroMean_extCondExp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_12454

open VectorLattice

/-! ### Birkhoff Individual Ergodic Theorem on `L^1(T)` -/

section BirkhoffL1

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]

private lemma extCondExp_le_of_fixed_le_cesaroLimsup {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {f w : ↥sys.triple.l1Space} (hf : 0 ≤ f)
    (hw0 : 0 ≤ w) (hw_inv : sys.extL1Op w = w) (hw_le : w.1 ≤ cesaroLimsup sys f) :
    sys.triple.extCondExp w ≤ sys.triple.extCondExp f := by
  let _ : IsDedekindComplete ↥sys.triple.l1Space := sys.triple.instIsDedekindCompleteL1Space
  let _ : IsArchimedeanLatticeGroup ↥sys.triple.l1Space :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  let _ : SMulPosMono ℝ ↥sys.triple.l1Space :=
    SMulPosMono.lift Subtype.val Iff.rfl (fun _ _ ↦ rfl) rfl
  have he0 : 0 ≤ sys.triple.l1Unit := sys.triple.conditionalRieszTriple_extCondExp.nonneg_unit
  have he_unit : IsWeakOrderUnit sys.triple.l1Unit :=
    sys.triple.conditionalRieszTriple_extCondExp.isWeakOrderUnit
  have hTe : sys.triple.extCondExp sys.triple.l1Unit = sys.triple.l1Unit :=
    sys.triple.conditionalRieszTriple_extCondExp.map_unit
  refine sub_nonpos.mp (IsArchimedeanLatticeGroup.le_zero_of_forall_pos_smul he0 fun ε hε ↦ ?_)
  let h : ↥sys.triple.l1Space := f - (w - ε • sys.triple.l1Unit)
  let qN : {N : ℕ // 1 ≤ N} → ↥sys.triple.l1Space := fun N ↦
    compOf sys.triple.l1Unit (maxPartialSum sys.extL1Op h N.1 N.2)⁺
  have hbdd : BddAbove (Set.range qN) :=
    ⟨sys.triple.l1Unit, by rintro _ ⟨N, rfl⟩; exact compOf_le he0 _⟩
  set q : ↥sys.triple.l1Space := latticeSup (Set.range qN)
  have hq_lub : IsLUB (Set.range qN) q := isLUB_latticeSup_of_bdd (Set.range_nonempty _) hbdd
  have hq_frag : IsFragment q sys.triple.l1Unit :=
    IsFragment.of_isLUB he0 (Set.range_nonempty _)
      (by rintro _ ⟨N, rfl⟩; exact isFragment_compOf _ _) hq_lub
  have hq_eq : q = sys.triple.l1Unit := by
    by_contra hne
    have hcomp0 : 0 ≤ sys.triple.l1Unit - q := sub_nonneg.mpr (hq_frag.nonneg_of_nonneg he0).2
    have hcomp_frag : IsFragment (sys.triple.l1Unit - q) sys.triple.l1Unit :=
      isFragment_symm_sub.mp hq_frag
    have hproj_sum_nonpos : ∀ k : ℕ, 1 ≤ k →
        principalBandProj (sys.triple.l1Unit - q) (partialSum sys.extL1Op k h) ≤ 0 := by
      intro k hk
      have hdisj_k : Disjoint (sys.triple.l1Unit - q) (qN ⟨k, hk⟩) := by
        have hq_disj := ((VectorLattice.isFragment_iff _ _).mp hq_frag).symm
        exact disjoint_of_abs_le_right
          (by rw [abs_of_nonneg (compOf_nonneg he0 _),
                abs_of_nonneg (hq_frag.nonneg_of_nonneg he0).1]
              exact hq_lub.1 ⟨⟨k, hk⟩, rfl⟩) hq_disj
      have hPM0 : principalBandProj (sys.triple.l1Unit - q)
          (maxPartialSum sys.extL1Op h k hk)⁺ = 0 :=
        principalBandProj_eq_zero_of_disjoint_compOf he0 hcomp_frag (posPart_nonneg _) hdisj_k
      have hsum_le : partialSum sys.extL1Op k h ≤ (maxPartialSum sys.extL1Op h k hk)⁺ :=
        (Finset.le_sup' (fun j ↦ partialSum sys.extL1Op j h)
          (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)).trans
          (le_posPart (a := maxPartialSum sys.extL1Op h k hk))
      exact (bandProj_mono _ _ hsum_le).trans_eq hPM0
    have hproj_mean : ∀ k : ℕ, 1 ≤ k →
        principalBandProj (sys.triple.l1Unit - q) (cesaroMean sys.extL1Op k f) ≤
          principalBandProj (sys.triple.l1Unit - q) w - ε • (sys.triple.l1Unit - q) := by
      intro k hk
      have hpartial_h : partialSum sys.extL1Op k h =
          partialSum sys.extL1Op k f - (k : ℝ) • (w - ε • sys.triple.l1Unit) := by
        rw [partialSum_def, partialSum_def]
        have hterm : ∀ j : ℕ,
            ((sys.extL1Op)^[j]) h = ((sys.extL1Op)^[j]) f - (w - ε • sys.triple.l1Unit) := by
          intro j
          induction j with
          | zero => rfl
          | succ j ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_sub, map_sub,
              map_smul, hw_inv, sys.extL1Op_l1Unit]
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, Nat.cast_smul_eq_nsmul]
      have h1 := hproj_sum_nonpos k hk
      rw [hpartial_h, map_sub, map_smul, map_sub, map_smul,
        principalBandProj_self_of_isFragment hcomp_frag] at h1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have h2 := smul_le_smul_of_nonneg_left (sub_nonpos.mp h1) (inv_nonneg.mpr hk_pos.le)
      rw [smul_smul, inv_mul_cancel₀ hk_pos.ne', one_smul, ← map_smul] at h2
      exact h2
    have hcoeff : ε • (sys.triple.l1Unit - q) ≤ 0 := by
      have hw_lub : IsLUB (Set.range fun M : ℕ ↦ w ⊓ ((M : ℝ) • sys.triple.l1Unit)) w := by
        simpa only [Nat.cast_smul_eq_nsmul] using he_unit.isLUB_inf_nsmul hw0
      have hw_dir : DirectedOn (· ≤ ·)
          (Set.range fun M : ℕ ↦ w ⊓ ((M : ℝ) • sys.triple.l1Unit)) := by
        rintro _ ⟨M₁, rfl⟩ _ ⟨M₂, rfl⟩
        refine ⟨w ⊓ ((max M₁ M₂ : ℕ) : ℝ) • sys.triple.l1Unit, ⟨max M₁ M₂, rfl⟩, ?_, ?_⟩
        · exact inf_le_inf_left w
            (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) he0)
        · exact inf_le_inf_left w
            (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) he0)
      have hPw_lub := isLUB_image_of_directedOn_of_isOrderContinuous
        (isOrderContinuous_principalBandProj (sys.triple.l1Unit - q))
        (fun _ _ hle ↦ bandProj_mono _ _ hle) hw_dir hw_lub
      have hPw_le : principalBandProj (sys.triple.l1Unit - q) w ≤
          principalBandProj (sys.triple.l1Unit - q) w - ε • (sys.triple.l1Unit - q) := by
        refine hPw_lub.2 ?_
        rintro _ ⟨M, rfl⟩
        dsimp only [Function.comp_apply]
        let xM : ℕ → ↥sys.triple.l1Space :=
          fun n ↦ cesaroMean sys.extL1Op n f ⊓ ((M : ℝ) • sys.triple.l1Unit)
        let uM1 : ↥sys.triple.l1Space := latticeSup (Set.range fun k : ℕ ↦ xM (1 + k))
        have huM1_lub : IsLUB (Set.range fun k : ℕ ↦ xM (1 + k)) uM1 :=
          isLUB_latticeSup_of_bdd (Set.range_nonempty _) ⟨(M : ℝ) • sys.triple.l1Unit,
            by rintro _ ⟨k, rfl⟩; exact inf_le_right⟩
        have huM1_val : uM1.1 = cesaroTailSup sys f 1 ⊓ ((M : ℝ) • 1) := by
          obtain ⟨hlub_u, _, _, _⟩ := cesaroTailSup_props sys hf
          have hL := sys.triple.isRegularSublattice_l1Space.isLUB (Set.range_nonempty _) huM1_lub
          have hE := isLUB_image_inf_right (hlub_u 1)
            ((M : ℝ) • (1 : UniversalCompletion e sys.triple.nonneg_unit))
          have hset : Subtype.val '' Set.range (fun k : ℕ ↦ xM (1 + k)) =
              (· ⊓ ((M : ℝ) • (1 : UniversalCompletion e sys.triple.nonneg_unit))) ''
                Set.range (fun k : ℕ ↦ (cesaroMean sys.extL1Op (1 + k) f).1) := by
            ext z
            simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, xM]
            rfl
          exact (hset ▸ hL).unique hE
        have hwM_le_uM1 : w ⊓ ((M : ℝ) • sys.triple.l1Unit) ≤ uM1 := by
          change (w ⊓ ((M : ℝ) • sys.triple.l1Unit)).1 ≤ uM1.1
          rw [huM1_val]
          have hlim_le : cesaroLimsup sys f ≤ cesaroTailSup sys f 1 :=
            (cesaroTailSup_props sys hf).2.2.2.1 ⟨1, rfl⟩
          exact inf_le_inf_right _ (hw_le.trans hlim_le)
        have hPuM1_lub := isLUB_image_of_isLatticeHom_of_isOrderContinuous
          (isLatticeHom_principalBandProj (sys.triple.l1Unit - q))
          (isOrderContinuous_principalBandProj (sys.triple.l1Unit - q)) huM1_lub
        have hPuM1_le : principalBandProj (sys.triple.l1Unit - q) uM1 ≤
            principalBandProj (sys.triple.l1Unit - q) w - ε • (sys.triple.l1Unit - q) := by
          refine hPuM1_lub.2 ?_
          rintro _ ⟨k, rfl⟩
          have hk1 : 1 ≤ 1 + k := by omega
          have hproj_x : principalBandProj (sys.triple.l1Unit - q) (xM (1 + k)) ≤
              principalBandProj (sys.triple.l1Unit - q) (cesaroMean sys.extL1Op (1 + k) f) :=
            bandProj_mono _ _ inf_le_left
          exact hproj_x.trans (hproj_mean (1 + k) hk1)
        exact (bandProj_mono _ _ hwM_le_uM1).trans hPuM1_le
      have hsub := sub_le_sub_left hPw_le (principalBandProj (sys.triple.l1Unit - q) w)
      simpa only [sub_self, sub_sub_cancel] using hsub
    have hcomp_zero : sys.triple.l1Unit - q = 0 := by
      have h1 := smul_le_smul_of_nonneg_left hcoeff (inv_nonneg.mpr hε.le)
      rw [smul_smul, inv_mul_cancel₀ hε.ne', one_smul, smul_zero] at h1
      exact le_antisymm h1 hcomp0
    exact hne (sub_eq_zero.mp hcomp_zero).symm
  have hq_mono : Monotone qN := fun N₁ N₂ hN ↦
    compOf_mono he0 (posPart_nonneg _)
      (sup_le_sup_right (maxPartialSum_mono _ _ N₁.2 hN) 0)
  have hPw_lub := isLUB_principalBandProj_of_isLUB_unit he0 he_unit
    (fun _ ↦ isFragment_compOf _ _) (hq_eq ▸ hq_lub) hw0
  have hPw_dir := directedOn_principalBandProj_of_monotone he0
    (fun _ ↦ isFragment_compOf _ _) hq_mono hw0
  have hTPw_lub := isLUB_image_of_directedOn_of_isOrderContinuous
    sys.triple.conditionalRieszTriple_extCondExp.isOrderContinuous
    sys.triple.conditionalRieszTriple_extCondExp.isStrictlyPositive.monotone
    hPw_dir hPw_lub
  have hTw_le : sys.triple.extCondExp w ≤ sys.triple.extCondExp f + ε • sys.triple.l1Unit := by
    refine hTPw_lub.2 ?_
    rintro _ ⟨N, rfl⟩
    dsimp only [Function.comp_apply]
    set MN := maxPartialSum sys.extL1Op h N.1 N.2
    have hmel : 0 ≤ sys.triple.extCondExp (principalBandProj (MN⁺) h) :=
      maximal_ergodic_extL1Op sys h N.1 N.2
    have hproj_eq : principalBandProj (MN⁺) h = principalBandProj (qN N) h :=
      (principalBandProj_compOf_eq_of_isWeakOrderUnit he_unit (MN⁺) h).symm
    rw [hproj_eq] at hmel
    dsimp only [h] at hmel
    rw [map_sub, map_sub, map_sub, map_sub, map_smul, map_smul,
      principalBandProj_self_of_isFragment (isFragment_compOf _ _)] at hmel
    have hPf_le : sys.triple.extCondExp (principalBandProj (qN N) f) ≤ sys.triple.extCondExp f :=
      sys.triple.conditionalRieszTriple_extCondExp.isStrictlyPositive.monotone
        (bandProj_le _ _ hf)
    have hPq_le : ε • sys.triple.extCondExp (qN N) ≤ ε • sys.triple.l1Unit := by
      rw [← hTe]
      exact smul_le_smul_of_nonneg_left
        (sys.triple.conditionalRieszTriple_extCondExp.isStrictlyPositive.monotone
          (compOf_le he0 _)) hε.le
    have h1 : sys.triple.extCondExp (principalBandProj (qN N) w) -
        ε • sys.triple.extCondExp (qN N) ≤
        sys.triple.extCondExp (principalBandProj (qN N) f) := sub_nonneg.mp hmel
    have h2 : sys.triple.extCondExp (principalBandProj (qN N) w) ≤
        sys.triple.extCondExp (principalBandProj (qN N) f) + ε • sys.triple.extCondExp (qN N) :=
      sub_le_iff_le_add.mp h1
    exact h2.trans (add_le_add hPf_le hPq_le)
  exact sub_le_iff_le_add'.mpr hTw_le

private lemma extCondExp_le_of_cesaroLiminf_le_fixed {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {f v : ↥sys.triple.l1Space} (hf : 0 ≤ f)
    (hv0 : 0 ≤ v) (hv_inv : sys.extL1Op v = v) (hv_ge : cesaroLiminf sys f ≤ v.1) :
    sys.triple.extCondExp f ≤ sys.triple.extCondExp v := by
  let _ : IsDedekindComplete ↥sys.triple.l1Space := sys.triple.instIsDedekindCompleteL1Space
  let _ : IsArchimedeanLatticeGroup ↥sys.triple.l1Space :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  have he0 : 0 ≤ sys.triple.l1Unit := sys.triple.conditionalRieszTriple_extCondExp.nonneg_unit
  have he_unit : IsWeakOrderUnit sys.triple.l1Unit :=
    sys.triple.conditionalRieszTriple_extCondExp.isWeakOrderUnit
  have hTe : sys.triple.extCondExp sys.triple.l1Unit = sys.triple.l1Unit :=
    sys.triple.conditionalRieszTriple_extCondExp.map_unit
  refine sub_nonpos.mp (IsArchimedeanLatticeGroup.le_zero_of_forall_pos_smul he0 fun ε hε ↦ ?_)
  let h : ↥sys.triple.l1Space := (v + ε • sys.triple.l1Unit) - f
  let qN : {N : ℕ // 1 ≤ N} → ↥sys.triple.l1Space := fun N ↦
    compOf sys.triple.l1Unit (maxPartialSum sys.extL1Op h N.1 N.2)⁺
  have hbdd : BddAbove (Set.range qN) :=
    ⟨sys.triple.l1Unit, by rintro _ ⟨N, rfl⟩; exact compOf_le he0 _⟩
  set q : ↥sys.triple.l1Space := latticeSup (Set.range qN)
  have hq_lub : IsLUB (Set.range qN) q := isLUB_latticeSup_of_bdd (Set.range_nonempty _) hbdd
  have hq_frag : IsFragment q sys.triple.l1Unit :=
    IsFragment.of_isLUB he0 (Set.range_nonempty _)
      (by rintro _ ⟨N, rfl⟩; exact isFragment_compOf _ _) hq_lub
  have hq_eq : q = sys.triple.l1Unit := by
    by_contra hne
    have hcomp0 : 0 ≤ sys.triple.l1Unit - q := sub_nonneg.mpr (hq_frag.nonneg_of_nonneg he0).2
    have hcomp_frag : IsFragment (sys.triple.l1Unit - q) sys.triple.l1Unit :=
      isFragment_symm_sub.mp hq_frag
    have hproj_sum_nonpos : ∀ k : ℕ, 1 ≤ k →
        principalBandProj (sys.triple.l1Unit - q) (partialSum sys.extL1Op k h) ≤ 0 := by
      intro k hk
      have hdisj_k : Disjoint (sys.triple.l1Unit - q) (qN ⟨k, hk⟩) := by
        have hq_disj := ((VectorLattice.isFragment_iff _ _).mp hq_frag).symm
        exact disjoint_of_abs_le_right
          (by rw [abs_of_nonneg (compOf_nonneg he0 _),
                abs_of_nonneg (hq_frag.nonneg_of_nonneg he0).1]
              exact hq_lub.1 ⟨⟨k, hk⟩, rfl⟩) hq_disj
      have hPM0 : principalBandProj (sys.triple.l1Unit - q)
          (maxPartialSum sys.extL1Op h k hk)⁺ = 0 :=
        principalBandProj_eq_zero_of_disjoint_compOf he0 hcomp_frag (posPart_nonneg _) hdisj_k
      have hsum_le : partialSum sys.extL1Op k h ≤ (maxPartialSum sys.extL1Op h k hk)⁺ :=
        (Finset.le_sup' (fun j ↦ partialSum sys.extL1Op j h)
          (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)).trans
          (le_posPart (a := maxPartialSum sys.extL1Op h k hk))
      exact (bandProj_mono _ _ hsum_le).trans_eq hPM0
    have hproj_mean : ∀ k : ℕ, 1 ≤ k →
        principalBandProj (sys.triple.l1Unit - q) v + ε • (sys.triple.l1Unit - q) ≤
          principalBandProj (sys.triple.l1Unit - q) (cesaroMean sys.extL1Op k f) := by
      intro k hk
      have hpartial_h : partialSum sys.extL1Op k h =
          (k : ℝ) • (v + ε • sys.triple.l1Unit) - partialSum sys.extL1Op k f := by
        rw [partialSum_def, partialSum_def]
        have hterm : ∀ j : ℕ,
            ((sys.extL1Op)^[j]) h = (v + ε • sys.triple.l1Unit) - ((sys.extL1Op)^[j]) f := by
          intro j
          induction j with
          | zero => rfl
          | succ j ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_sub, map_add,
              map_smul, hv_inv, sys.extL1Op_l1Unit]
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, Nat.cast_smul_eq_nsmul]
      have h1 := hproj_sum_nonpos k hk
      rw [hpartial_h, map_sub, map_smul, map_add, map_smul,
        principalBandProj_self_of_isFragment hcomp_frag] at h1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have h2 := smul_le_smul_of_nonneg_left (sub_nonpos.mp h1) (inv_nonneg.mpr hk_pos.le)
      rw [smul_smul, inv_mul_cancel₀ hk_pos.ne', one_smul, ← map_smul] at h2
      exact h2
    let y1 : ↥sys.triple.l1Space :=
      latticeInf (Set.range fun k : ℕ ↦ cesaroMean sys.extL1Op (1 + k) f)
    have hy1_glb : IsGLB (Set.range fun k : ℕ ↦ cesaroMean sys.extL1Op (1 + k) f) y1 :=
      isGLB_latticeInf_of_bdd (Set.range_nonempty _)
        ⟨0, by rintro _ ⟨k, rfl⟩; exact cesaroMean_nonneg_of_nonneg sys hf _⟩
    have hy1_val : y1.1 = cesaroTailInf sys f 1 := by
      have hL := sys.triple.isRegularSublattice_l1Space.isGLB (Set.range_nonempty _) hy1_glb
      have hset : Subtype.val '' Set.range (fun k : ℕ ↦ cesaroMean sys.extL1Op (1 + k) f) =
          Set.range (fun k : ℕ ↦ (cesaroMean sys.extL1Op (1 + k) f).1) := by
        ext z; simp
      exact (hset ▸ hL).unique ((cesaroTailInf_props sys hf).1 1)
    have hy1_le_v : y1 ≤ v := by
      change y1.1 ≤ v.1
      rw [hy1_val]
      exact ((cesaroTailInf_props sys hf).2.2.2.1 ⟨1, rfl⟩).trans hv_ge
    have hPy1_glb := isGLB_image_of_isLatticeHom_of_isOrderContinuous
      (isLatticeHom_principalBandProj (sys.triple.l1Unit - q))
      (isOrderContinuous_principalBandProj (sys.triple.l1Unit - q)) hy1_glb
    have hle_Py1 : principalBandProj (sys.triple.l1Unit - q) v + ε • (sys.triple.l1Unit - q) ≤
        principalBandProj (sys.triple.l1Unit - q) y1 := by
      refine hPy1_glb.2 ?_
      rintro _ ⟨k, rfl⟩
      exact hproj_mean (1 + k) (by omega)
    have hcoeff : ε • (sys.triple.l1Unit - q) ≤ 0 := by
      have hle_self : principalBandProj (sys.triple.l1Unit - q) v + ε • (sys.triple.l1Unit - q) ≤
          principalBandProj (sys.triple.l1Unit - q) v :=
        hle_Py1.trans (bandProj_mono _ _ hy1_le_v)
      have hsub := sub_le_sub_right hle_self (principalBandProj (sys.triple.l1Unit - q) v)
      rwa [add_sub_cancel_left, sub_self] at hsub
    have hcomp_zero : sys.triple.l1Unit - q = 0 := by
      have h1 := smul_le_smul_of_nonneg_left hcoeff (inv_nonneg.mpr hε.le)
      rw [smul_smul, inv_mul_cancel₀ hε.ne', one_smul, smul_zero] at h1
      exact le_antisymm h1 hcomp0
    exact hne (sub_eq_zero.mp hcomp_zero).symm
  have hq_mono : Monotone qN := fun N₁ N₂ hN ↦
    compOf_mono he0 (posPart_nonneg _)
      (sup_le_sup_right (maxPartialSum_mono _ _ N₁.2 hN) 0)
  have hPf_lub := isLUB_principalBandProj_of_isLUB_unit he0 he_unit
    (fun _ ↦ isFragment_compOf _ _) (hq_eq ▸ hq_lub) hf
  have hPf_dir := directedOn_principalBandProj_of_monotone he0
    (fun _ ↦ isFragment_compOf _ _) hq_mono hf
  have hTPf_lub := isLUB_image_of_directedOn_of_isOrderContinuous
    sys.triple.conditionalRieszTriple_extCondExp.isOrderContinuous
    sys.triple.conditionalRieszTriple_extCondExp.isStrictlyPositive.monotone
    hPf_dir hPf_lub
  have hTf_le : sys.triple.extCondExp f ≤ sys.triple.extCondExp v + ε • sys.triple.l1Unit := by
    refine hTPf_lub.2 ?_
    rintro _ ⟨N, rfl⟩
    dsimp only [Function.comp_apply]
    set MN := maxPartialSum sys.extL1Op h N.1 N.2
    have hmel : 0 ≤ sys.triple.extCondExp (principalBandProj (MN⁺) h) :=
      maximal_ergodic_extL1Op sys h N.1 N.2
    have hproj_eq : principalBandProj (MN⁺) h = principalBandProj (qN N) h :=
      (principalBandProj_compOf_eq_of_isWeakOrderUnit he_unit (MN⁺) h).symm
    rw [hproj_eq] at hmel
    dsimp only [h] at hmel
    rw [map_sub, map_sub, map_add, map_smul, map_add, map_smul] at hmel
    have hv_eps0 : 0 ≤ v + ε • sys.triple.l1Unit :=
      add_nonneg hv0 (smul_nonneg hε.le he0)
    have hPv_le : sys.triple.extCondExp (principalBandProj (qN N) v) +
        ε • sys.triple.extCondExp (principalBandProj (qN N) sys.triple.l1Unit) ≤
        sys.triple.extCondExp v + ε • sys.triple.l1Unit := by
      have h1 : principalBandProj (qN N) v + principalBandProj (qN N) (ε • sys.triple.l1Unit) ≤
          v + ε • sys.triple.l1Unit := by
        rw [← map_add]
        exact bandProj_le _ _ hv_eps0
      have h2 := sys.triple.conditionalRieszTriple_extCondExp.isStrictlyPositive.monotone h1
      simp only [map_add, map_smul, hTe] at h2
      exact h2
    have h1 : sys.triple.extCondExp (principalBandProj (qN N) f) ≤
        sys.triple.extCondExp (principalBandProj (qN N) v) +
          ε • sys.triple.extCondExp (principalBandProj (qN N) sys.triple.l1Unit) :=
      sub_nonneg.mp hmel
    exact h1.trans hPv_le
  exact sub_le_iff_le_add'.mpr hTf_le

private lemma birkhoff_nonneg_exists {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) {f : ↥sys.triple.l1Space} (hf : 0 ≤ f) :
    ∃ u : ↥sys.triple.l1Space,
      u.1 = cesaroLimsup sys f ∧
      sys.extL1Op u = u ∧
      sys.triple.extCondExp u = sys.triple.extCondExp f ∧
      OrderTendsto (fun n ↦ (cesaroMean sys.extL1Op n f).1) u.1 := by
  let _ : IsDedekindComplete ↥sys.triple.l1Space := sys.triple.instIsDedekindCompleteL1Space
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e sys.triple.nonneg_unit) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  let _ : IsWeakOrderUnit e := sys.triple.isWeakOrderUnit
  have he0 : 0 ≤ sys.triple.l1Unit := sys.triple.conditionalRieszTriple_extCondExp.nonneg_unit
  have h1_nonneg : (0 : UniversalCompletion e sys.triple.nonneg_unit) ≤ 1 :=
    sys.triple.conditionalRieszTriple_extCondExp.nonneg_unit
  have htrunc := fun M : ℕ ↦ trunc_cesaroLimsup_in_l1_invariant sys hf M
  choose uM vM huM_val hvM_val huM_inv hvM_inv using htrunc
  have hlimsup0 : 0 ≤ cesaroLimsup sys f :=
    (cesaroTailSup_props sys hf).2.2.2.2
      (by rintro _ ⟨m, rfl⟩; exact (cesaroTailSup_props sys hf).2.2.1 m)
  have hliminf0 : 0 ≤ cesaroLiminf sys f := by
    have h0_le_inf0 : (0 : UniversalCompletion e sys.triple.nonneg_unit) ≤ cesaroTailInf sys f 0 :=
      ((cesaroTailInf_props sys hf).1 0).2 (by
        rintro _ ⟨k, rfl⟩
        exact cesaroMean_nonneg_of_nonneg sys hf _)
    exact h0_le_inf0.trans ((cesaroTailInf_props sys hf).2.2.2.1 ⟨0, rfl⟩)
  have huM0 : ∀ M, 0 ≤ uM M := fun M ↦ by
    change (0 : UniversalCompletion e sys.triple.nonneg_unit) ≤ (uM M).1
    rw [huM_val]
    exact le_inf hlimsup0 (smul_nonneg (Nat.cast_nonneg M) h1_nonneg)
  have hvM0 : ∀ M, 0 ≤ vM M := fun M ↦ by
    change (0 : UniversalCompletion e sys.triple.nonneg_unit) ≤ (vM M).1
    rw [hvM_val]
    exact le_inf hliminf0 (smul_nonneg (Nat.cast_nonneg M) h1_nonneg)
  have huM_lub_u : IsLUB (Set.range fun M : ℕ ↦ (uM M).1) (cesaroLimsup sys f) := by
    have h1 := instIsWeakOrderUnitOneUniversalCompletion.isLUB_inf_nsmul hlimsup0
    have hr : Set.range (fun M : ℕ ↦ (uM M).1) =
        Set.range (fun M : ℕ ↦
          cesaroLimsup sys f ⊓ M • (1 : UniversalCompletion e sys.triple.nonneg_unit)) := by
      ext z; simp [huM_val, Nat.cast_smul_eq_nsmul]
    rwa [hr]
  have huM_dir : DirectedOn (· ≤ ·) (Set.range fun M : ℕ ↦ (uM M).1) := by
    rintro _ ⟨M₁, rfl⟩ _ ⟨M₂, rfl⟩
    refine ⟨(uM (max M₁ M₂)).1, ⟨max M₁ M₂, rfl⟩, ?_, ?_⟩
    · dsimp only
      rw [huM_val, huM_val]
      exact inf_le_inf_left _
        (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) h1_nonneg)
    · dsimp only
      rw [huM_val, huM_val]
      exact inf_le_inf_left _
        (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) h1_nonneg)
  have huM_cone : ∀ M : ℕ, (uM M).1 ∈ sys.triple.l1Cone := fun M ↦ by
    have h2 : |(uM M).1| ∈ sys.triple.l1Cone := sys.triple.mem_l1Space_iff.mp (uM M).2
    have habs : |(uM M).1| = (uM M).1 := abs_of_nonneg (huM0 M)
    rwa [habs] at h2
  have hTuM_bdd : BddAbove (Set.range fun M : ℕ ↦ sys.triple.extCondExpPos (uM M).1) := by
    refine ⟨sys.triple.extCondExpPos f.1, ?_⟩
    rintro _ ⟨M, rfl⟩
    have hle_T : (sys.triple.extCondExp (uM M)).1 ≤ (sys.triple.extCondExp f).1 :=
      extCondExp_le_of_fixed_le_cesaroLimsup sys hf (huM0 M) (huM_inv M)
        (huM_val M ▸ inf_le_left)
    rw [sys.triple.extCondExp_of_nonneg (huM0 M), sys.triple.extCondExp_of_nonneg hf] at hle_T
    exact hle_T
  obtain ⟨hlimsup_cone, _⟩ := sys.triple.extCondExpPos_orderContinuous_below
    huM_dir huM_cone huM_lub_u hTuM_bdd
  have hlimsup_mem : cesaroLimsup sys f ∈ sys.triple.l1Space := by
    rw [sys.triple.mem_l1Space_iff, abs_of_nonneg hlimsup0]
    exact hlimsup_cone
  have hliminf_mem : cesaroLiminf sys f ∈ sys.triple.l1Space := by
    rw [sys.triple.mem_l1Space_iff, abs_of_nonneg hliminf0]
    exact sys.triple.mem_l1Cone_of_nonneg_of_le hliminf0 (cesaroLiminf_le_cesaroLimsup sys hf)
      hlimsup_cone
  let u : ↥sys.triple.l1Space := ⟨cesaroLimsup sys f, hlimsup_mem⟩
  let v : ↥sys.triple.l1Space := ⟨cesaroLiminf sys f, hliminf_mem⟩
  have hu_inv : sys.extL1Op u = u := by
    have huM_lub_L : IsLUB (Set.range uM) u := by
      refine ⟨?_, fun w hw ↦ huM_lub_u.2 (by rintro _ ⟨M, rfl⟩; exact hw ⟨M, rfl⟩)⟩
      rintro _ ⟨M, rfl⟩
      change (uM M).1 ≤ u.1
      rw [huM_val]; exact inf_le_left
    have huM_dir_L : DirectedOn (· ≤ ·) (Set.range uM) := by
      rintro _ ⟨M₁, rfl⟩ _ ⟨M₂, rfl⟩
      refine ⟨uM (max M₁ M₂), ⟨max M₁ M₂, rfl⟩, ?_, ?_⟩
      · change (uM M₁).1 ≤ (uM (max M₁ M₂)).1
        rw [huM_val, huM_val]
        exact inf_le_inf_left _
          (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) h1_nonneg)
      · change (uM M₂).1 ≤ (uM (max M₁ M₂)).1
        rw [huM_val, huM_val]
        exact inf_le_inf_left _
          (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) h1_nonneg)
    have hSu_lub := isLUB_image_of_directedOn_of_isOrderContinuous
      sys.isOrderContinuous_extL1Op sys.isLatticeHom_extL1Op.monotone huM_dir_L huM_lub_L
    have hfun : (fun M : ℕ ↦ sys.extL1Op (uM M)) = uM := funext huM_inv
    exact (hfun ▸ hSu_lub).unique huM_lub_L
  have hv_inv : sys.extL1Op v = v := by
    have hvM_lub_v : IsLUB (Set.range fun M : ℕ ↦ (vM M).1) (cesaroLiminf sys f) := by
      have h1 := instIsWeakOrderUnitOneUniversalCompletion.isLUB_inf_nsmul hliminf0
      have hr : Set.range (fun M : ℕ ↦ (vM M).1) =
          Set.range (fun M : ℕ ↦
            cesaroLiminf sys f ⊓ M • (1 : UniversalCompletion e sys.triple.nonneg_unit)) := by
        ext z; simp [hvM_val, Nat.cast_smul_eq_nsmul]
      rwa [hr]
    have hvM_lub_L : IsLUB (Set.range vM) v := by
      refine ⟨?_, fun w hw ↦ hvM_lub_v.2 (by rintro _ ⟨M, rfl⟩; exact hw ⟨M, rfl⟩)⟩
      rintro _ ⟨M, rfl⟩
      change (vM M).1 ≤ v.1
      rw [hvM_val]; exact inf_le_left
    have hvM_dir_L : DirectedOn (· ≤ ·) (Set.range vM) := by
      rintro _ ⟨M₁, rfl⟩ _ ⟨M₂, rfl⟩
      refine ⟨vM (max M₁ M₂), ⟨max M₁ M₂, rfl⟩, ?_, ?_⟩
      · change (vM M₁).1 ≤ (vM (max M₁ M₂)).1
        rw [hvM_val, hvM_val]
        exact inf_le_inf_left _
          (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) h1_nonneg)
      · change (vM M₂).1 ≤ (vM (max M₁ M₂)).1
        rw [hvM_val, hvM_val]
        exact inf_le_inf_left _
          (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) h1_nonneg)
    have hSv_lub := isLUB_image_of_directedOn_of_isOrderContinuous
      sys.isOrderContinuous_extL1Op sys.isLatticeHom_extL1Op.monotone hvM_dir_L hvM_lub_L
    have hfun : (fun M : ℕ ↦ sys.extL1Op (vM M)) = vM := funext hvM_inv
    exact (hfun ▸ hSv_lub).unique hvM_lub_L
  have hTu_le_Tf : sys.triple.extCondExp u ≤ sys.triple.extCondExp f :=
    extCondExp_le_of_fixed_le_cesaroLimsup sys hf hlimsup0 hu_inv le_rfl
  have hTf_le_Tv : sys.triple.extCondExp f ≤ sys.triple.extCondExp v :=
    extCondExp_le_of_cesaroLiminf_le_fixed sys hf hliminf0 hv_inv le_rfl
  have hv_le_u : v ≤ u := cesaroLiminf_le_cesaroLimsup sys hf
  have hTv_le_Tu : sys.triple.extCondExp v ≤ sys.triple.extCondExp u :=
    sys.triple.conditionalRieszTriple_extCondExp.isStrictlyPositive.monotone hv_le_u
  have hTu_eq_Tv : sys.triple.extCondExp v = sys.triple.extCondExp u :=
    le_antisymm hTv_le_Tu (hTu_le_Tf.trans hTf_le_Tv)
  have hv_eq_u : v = u :=
    sys.triple.conditionalRieszTriple_extCondExp.isStrictlyPositive.eq_of_le_of_map_eq
      hv_le_u hTu_eq_Tv
  have hTu_eq_Tf : sys.triple.extCondExp u = sys.triple.extCondExp f :=
    le_antisymm hTu_le_Tf (hTf_le_Tv.trans_eq hTu_eq_Tv)
  have hconv : OrderTendsto (fun n ↦ (cesaroMean sys.extL1Op n f).1) u.1 := by
    let d : ℕ → UniversalCompletion e sys.triple.nonneg_unit :=
      fun m ↦ cesaroTailSup sys f m - cesaroTailInf sys f m
    obtain ⟨hlub_u, hanti_u, _, hglb_u⟩ := cesaroTailSup_props sys hf
    obtain ⟨hglb_v, hmono_v, _, hlub_v⟩ := cesaroTailInf_props sys hf
    have hd_anti : Antitone d := fun m m' hmm' ↦
      sub_le_sub (hanti_u hmm') (hmono_v hmm')
    have hv_eq_u_val : cesaroLiminf sys f = cesaroLimsup sys f := congrArg Subtype.val hv_eq_u
    have hd_glb : IsGLB (Set.range d) 0 := by
      refine ⟨?_, fun w hw ↦ ?_⟩
      · rintro _ ⟨m, rfl⟩
        exact sub_nonneg.mpr (((hglb_v m).1 ⟨0, rfl⟩).trans ((hlub_u m).1 ⟨0, rfl⟩))
      · have h1 : ∀ k : ℕ, w + cesaroTailInf sys f k ≤ cesaroLiminf sys f := fun k ↦ by
          rw [hv_eq_u_val]
          refine hglb_u.2 ?_
          rintro _ ⟨m, rfl⟩
          have hw_km : w ≤ cesaroTailSup sys f (max k m) - cesaroTailInf sys f (max k m) :=
            hw ⟨max k m, rfl⟩
          have hle_sup : cesaroTailSup sys f (max k m) - cesaroTailInf sys f (max k m) ≤
              cesaroTailSup sys f m - cesaroTailInf sys f k :=
            sub_le_sub (hanti_u (le_max_right k m)) (hmono_v (le_max_left k m))
          exact le_sub_iff_add_le.mp (hw_km.trans hle_sup)
        have h2 : cesaroLiminf sys f ≤ cesaroLiminf sys f - w := by
          refine hlub_v.2 ?_
          rintro _ ⟨k, rfl⟩
          exact le_sub_iff_add_le'.mpr (h1 k)
        have h3 := sub_le_sub_left h2 (cesaroLiminf sys f)
        rwa [sub_self, sub_sub_cancel] at h3
    have hstr : PaperLib.VectorLattice.StrongOrderTendsto
        (fun n ↦ (cesaroMean sys.extL1Op n f).1) u.1 := by
      refine ⟨d, ⟨hd_anti, hd_glb⟩, 0, fun n _ ↦ ?_⟩
      have hhi : (cesaroMean sys.extL1Op n f).1 ≤ cesaroTailSup sys f n := by
        simpa only [add_zero] using (hlub_u n).1 ⟨0, rfl⟩
      have hlo : cesaroTailInf sys f n ≤ (cesaroMean sys.extL1Op n f).1 := by
        simpa only [add_zero] using (hglb_v n).1 ⟨0, rfl⟩
      have hu_lo : cesaroTailInf sys f n ≤ u.1 := by
        change cesaroTailInf sys f n ≤ cesaroLimsup sys f
        rw [← hv_eq_u_val]
        exact hlub_v.1 ⟨n, rfl⟩
      have hu_hi : u.1 ≤ cesaroTailSup sys f n := hglb_u.1 ⟨n, rfl⟩
      exact abs_le'.mpr ⟨sub_le_sub hhi hu_lo,
        by simpa only [neg_sub] using sub_le_sub hu_hi hlo⟩
    exact hstr.orderTendsto
  exact ⟨u, rfl, hu_inv, hTu_eq_Tf, hconv⟩

private noncomputable def cesaroLimitL1Pos {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (f : ↥sys.triple.l1Space) :
    ↥sys.triple.l1Space :=
  (birkhoff_nonneg_exists sys (posPart_nonneg f)).choose

private lemma cesaroLimitL1Pos_spec {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (f : ↥sys.triple.l1Space) :
    (cesaroLimitL1Pos sys f).1 = cesaroLimsup sys (f⁺) ∧
      sys.extL1Op (cesaroLimitL1Pos sys f) = cesaroLimitL1Pos sys f ∧
      sys.triple.extCondExp (cesaroLimitL1Pos sys f) = sys.triple.extCondExp (f⁺) ∧
      OrderTendsto (fun n ↦ (cesaroMean sys.extL1Op n (f⁺)).1) (cesaroLimitL1Pos sys f).1 :=
  (birkhoff_nonneg_exists sys (posPart_nonneg f)).choose_spec

/-- The Birkhoff Cesàro order limit `L_S f ∈ L^1(T)` for `f : ↥sys.triple.l1Space`, defined via
positive/negative decomposition `L_S f = L_S(f⁺) - L_S(f⁻)`. -/
noncomputable def CondExpPreservingSystem.cesaroLimitL1 {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (f : ↥sys.triple.l1Space) :
    ↥sys.triple.l1Space :=
  cesaroLimitL1Pos sys f - cesaroLimitL1Pos sys (-f)

private lemma CondExpPreservingSystem.cesaroLimitL1_def {e : E} {T : E →ₗ[ℝ] E}
    (sys : CondExpPreservingSystem E e T) (f : ↥sys.triple.l1Space) :
    sys.cesaroLimitL1 f = cesaroLimitL1Pos sys f - cesaroLimitL1Pos sys (-f) := rfl

/-- **Birkhoff Individual Ergodic Theorem on `L^1(T)`**: for every `f : ↥sys.triple.l1Space`,
the Cesàro means `(cesaroMean sys.extL1Op n f).1` order-converge in `UniversalCompletion e`
to `(sys.cesaroLimitL1 f).1`. -/
theorem CondExpPreservingSystem.orderTendsto_cesaroMean_cesaroLimitL1
    {e : E} {T : E →ₗ[ℝ] E} (sys : CondExpPreservingSystem E e T)
    (f : ↥sys.triple.l1Space) :
    VectorLattice.OrderTendsto (fun n ↦ (cesaroMean sys.extL1Op n f).1)
      (sys.cesaroLimitL1 f).1 := by
  have hpos := (cesaroLimitL1Pos_spec sys f).2.2.2
  have hneg := (cesaroLimitL1Pos_spec sys (-f)).2.2.2
  change OrderTendsto (fun n ↦ (cesaroMean sys.extL1Op n (f⁻)).1)
    (cesaroLimitL1Pos sys (-f)).1 at hneg
  have hsub := hpos.sub hneg
  have hfun : (fun n : ℕ ↦ (cesaroMean sys.extL1Op n (f⁺)).1 - (cesaroMean sys.extL1Op n (f⁻)).1) =
      fun n : ℕ ↦ (cesaroMean sys.extL1Op n f).1 := by
    funext n
    have hmean : cesaroMean sys.extL1Op n f =
        cesaroMean sys.extL1Op n (f⁺) - cesaroMean sys.extL1Op n (f⁻) := by
      conv_lhs => rw [← posPart_sub_negPart f]
      have hiter : ∀ j : ℕ, ((sys.extL1Op)^[j]) (f⁺ - f⁻) =
          ((sys.extL1Op)^[j]) (f⁺) - ((sys.extL1Op)^[j]) (f⁻) := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply', ih, map_sub]
      simp only [cesaroMean_def, hiter, Finset.sum_sub_distrib, smul_sub]
    rw [hmean]
    rfl
  rw [hfun] at hsub
  simpa only [CondExpPreservingSystem.cesaroLimitL1_def, negPart_def,
    AddSubgroupClass.coe_sub] using hsub

/-- Uniqueness of the Cesàro order limit in `↥sys.triple.l1Space`. -/
theorem CondExpPreservingSystem.cesaroLimitL1_unique
    {e : E} {T : E →ₗ[ℝ] E} (sys : CondExpPreservingSystem E e T)
    {f l : ↥sys.triple.l1Space}
    (hl : VectorLattice.OrderTendsto (fun n ↦ (cesaroMean sys.extL1Op n f).1) l.1) :
    l = sys.cesaroLimitL1 f :=
  Subtype.ext (hl.unique (sys.orderTendsto_cesaroMean_cesaroLimitL1 f))

/-- `Ŝ`-invariance of the Cesàro limit:
`sys.extL1Op (sys.cesaroLimitL1 f) = sys.cesaroLimitL1 f`. -/
theorem CondExpPreservingSystem.extL1Op_cesaroLimitL1
    {e : E} {T : E →ₗ[ℝ] E} (sys : CondExpPreservingSystem E e T)
    (f : ↥sys.triple.l1Space) :
    sys.extL1Op (sys.cesaroLimitL1 f) = sys.cesaroLimitL1 f := by
  rw [CondExpPreservingSystem.cesaroLimitL1_def, map_sub,
    (cesaroLimitL1Pos_spec sys f).2.1, (cesaroLimitL1Pos_spec sys (-f)).2.1]

/-- Preservation of extended conditional expectation by the Cesàro limit:
`sys.triple.extCondExp (sys.cesaroLimitL1 f) = sys.triple.extCondExp f`. -/
theorem CondExpPreservingSystem.extCondExp_cesaroLimitL1
    {e : E} {T : E →ₗ[ℝ] E} (sys : CondExpPreservingSystem E e T)
    (f : ↥sys.triple.l1Space) :
    sys.triple.extCondExp (sys.cesaroLimitL1 f) = sys.triple.extCondExp f := by
  rw [CondExpPreservingSystem.cesaroLimitL1_def, map_sub,
    (cesaroLimitL1Pos_spec sys f).2.2.1, (cesaroLimitL1Pos_spec sys (-f)).2.2.1]
  change sys.triple.extCondExp (f⁺) - sys.triple.extCondExp (f⁻) = sys.triple.extCondExp f
  rw [← map_sub, posPart_sub_negPart f]

end BirkhoffL1

/-! ### Theorem `\label{L1}` — Characterization of Ergodicity on `L^1(T)` -/

section TheoremL1

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]

private lemma extCondExp_eq_self_of_isErgodic_of_extL1Op_eq_self
    {e : E} {T : E →ₗ[ℝ] E} (sys : CondExpPreservingSystem E e T)
    (herg : sys.IsErgodic) {g : ↥sys.triple.l1Space} (hg : sys.extL1Op g = g) :
    sys.triple.extCondExp g = g := by
  let _ : IsDedekindComplete ↥sys.triple.l1Space := sys.triple.instIsDedekindCompleteL1Space
  let _ : IsArchimedeanLatticeGroup ↥sys.triple.l1Space :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  let _ : SMulPosMono ℝ ↥sys.triple.l1Space :=
    SMulPosMono.lift Subtype.val Iff.rfl (fun _ _ ↦ rfl) rfl
  let _ : IsWeakOrderUnit e := sys.triple.isWeakOrderUnit
  have he0 : 0 ≤ sys.triple.l1Unit := sys.triple.conditionalRieszTriple_extCondExp.nonneg_unit
  have he_unit : IsWeakOrderUnit sys.triple.l1Unit :=
    sys.triple.conditionalRieszTriple_extCondExp.isWeakOrderUnit
  have hnonneg : ∀ u : ↥sys.triple.l1Space, 0 ≤ u → sys.extL1Op u = u →
      sys.triple.extCondExp u = u := by
    intro u hu0 hu
    let uM : ℕ → ↥sys.triple.l1Space := fun M ↦ u ⊓ ((M : ℝ) • sys.triple.l1Unit)
    have huM_fix : ∀ M : ℕ, sys.triple.extCondExp (uM M) = uM M := by
      intro M
      have hSuM : sys.extL1Op (uM M) = uM M := by
        dsimp only [uM]
        rw [sys.isLatticeHom_extL1Op.map_inf, hu, map_smul, sys.extL1Op_l1Unit]
      have habs : |(uM M).1| ≤ |univEmbed e ((M : ℝ) • e)| := by
        have h0 : (0 : UniversalCompletion e sys.triple.nonneg_unit) ≤ (uM M).1 :=
          le_inf hu0 (smul_nonneg (Nat.cast_nonneg M) he0)
        rw [abs_of_nonneg h0,
          abs_of_nonneg ((isLatticeHom_univEmbed e).nonneg_of_nonneg
            (smul_nonneg (Nat.cast_nonneg M) sys.triple.nonneg_unit)),
          map_smul]
        have hle : (uM M).1 ≤ ((M : ℝ) • sys.triple.l1Unit).1 := inf_le_right
        simpa only [Submodule.coe_smul_of_tower, ← sys.triple.l1Embed_unit,
          sys.triple.coe_l1Embed] using hle
      obtain ⟨qM, hqM⟩ :=
        (isOrderIdeal_iff.mp (isOrderIdeal_range_univEmbed e)) habs ⟨(M : ℝ) • e, rfl⟩
      have hquM : sys.triple.l1Embed qM = uM M := by
        apply Subtype.ext
        rw [sys.triple.coe_l1Embed, hqM]
      have hSqM : sys.op qM = qM := by
        apply sys.triple.l1Embed_injective
        rw [← sys.extL1Op_l1Embed, hquM]
        exact hSuM
      rw [← hquM, sys.triple.extCondExp_l1Embed, herg qM hSqM]
    have huM_lub : IsLUB (Set.range uM) u := by
      simpa only [uM, Nat.cast_smul_eq_nsmul] using he_unit.isLUB_inf_nsmul hu0
    have huM_dir : DirectedOn (· ≤ ·) (Set.range uM) := by
      rintro _ ⟨M₁, rfl⟩ _ ⟨M₂, rfl⟩
      refine ⟨uM (max M₁ M₂), ⟨max M₁ M₂, rfl⟩, ?_, ?_⟩
      · exact inf_le_inf_left u
          (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) he0)
      · exact inf_le_inf_left u
          (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) he0)
    have hTu_lub := isLUB_image_of_directedOn_of_isOrderContinuous
      sys.triple.conditionalRieszTriple_extCondExp.isOrderContinuous
      sys.triple.conditionalRieszTriple_extCondExp.isStrictlyPositive.monotone
      huM_dir huM_lub
    have hfun : (fun M : ℕ ↦ sys.triple.extCondExp (uM M)) = uM := funext huM_fix
    exact (hfun ▸ hTu_lub).unique huM_lub
  have hgp : sys.extL1Op (g⁺) = g⁺ := by rw [sys.isLatticeHom_extL1Op.map_posPart, hg]
  have hgn : sys.extL1Op (g⁻) = g⁻ := by rw [sys.isLatticeHom_extL1Op.map_negPart, hg]
  rw [← posPart_sub_negPart g, map_sub, hnonneg (g⁺) (posPart_nonneg g) hgp,
    hnonneg (g⁻) (negPart_nonneg g) hgn]

/-- A conditional expectation preserving system `(E, T, S, e)` is ergodic if and only if the
Cesàro limit `L_S f` equals `T̂ f` for every `f ∈ L^1(T)`. -/
theorem CondExpPreservingSystem.isErgodic_iff_forall_cesaroLimitL1_eq_extCondExp
    {e : E} {T : E →ₗ[ℝ] E} (sys : CondExpPreservingSystem E e T) :
    sys.IsErgodic ↔
      ∀ f : ↥sys.triple.l1Space, sys.cesaroLimitL1 f = sys.triple.extCondExp f := by
  refine ⟨fun herg f ↦ ?_, fun h x hx ↦ ?_⟩
  · have h1 := extCondExp_eq_self_of_isErgodic_of_extL1Op_eq_self sys herg
      (sys.extL1Op_cesaroLimitL1 f)
    exact h1.symm.trans (sys.extCondExp_cesaroLimitL1 f)
  · set f : ↥sys.triple.l1Space := sys.triple.l1Embed x
    have hf_inv : f ∈ invariantSet sys.extL1Op := by
      rw [mem_invariantSet_iff, sys.extL1Op_l1Embed, hx]
    have hconv : VectorLattice.OrderTendsto (fun n ↦ (cesaroMean sys.extL1Op n f).1) f.1 := by
      refine ⟨{0}, Set.singleton_nonempty 0, directedOn_singleton 0, isGLB_singleton, ?_⟩
      rintro _ rfl
      refine ⟨1, fun n hn ↦ ?_⟩
      have hne0 : n ≠ 0 := by omega
      have hmean_n : cesaroMean sys.extL1Op n f = f :=
        cesaroMean_eq_self_of_mem_invariantSet hne0 hf_inv
      dsimp only
      rw [hmean_n, sub_self, abs_zero]
    have hlim : f = sys.cesaroLimitL1 f := sys.cesaroLimitL1_unique hconv
    rw [h f, sys.triple.extCondExp_l1Embed] at hlim
    exact sys.triple.l1Embed_injective hlim.symm

/-- Order-convergence characterization of ergodicity on `L^1(T)`: `(E, T, S, e)` is ergodic if and
only if for every `f : ↥sys.triple.l1Space`, `(cesaroMean sys.extL1Op n f).1` order-converges in
`UniversalCompletion e` to `(sys.triple.extCondExp f).1`. -/
theorem CondExpPreservingSystem.isErgodic_iff_forall_orderTendsto_cesaroMean_extCondExp
    {e : E} {T : E →ₗ[ℝ] E} (sys : CondExpPreservingSystem E e T) :
    sys.IsErgodic ↔
      ∀ f : ↥sys.triple.l1Space,
        VectorLattice.OrderTendsto (fun n ↦ (cesaroMean sys.extL1Op n f).1)
          (sys.triple.extCondExp f).1 := by
  refine ⟨fun herg f ↦ ?_, fun h ↦ ?_⟩
  · have heq := sys.isErgodic_iff_forall_cesaroLimitL1_eq_extCondExp.mp herg f
    simpa only [heq] using sys.orderTendsto_cesaroMean_cesaroLimitL1 f
  · refine sys.isErgodic_iff_forall_cesaroLimitL1_eq_extCondExp.mpr fun f ↦ ?_
    exact (sys.cesaroLimitL1_unique (h f)).symm

end TheoremL1

/-! ### Non-Vacuity Witnesses on `fin2SwapSystem` -/

section Fin2Witness

/-- Non-vacuity witness: on `fin2SwapSystem`, `L_S f = T̂ f` for every `f ∈ L^1(T)`. -/
theorem fin2SwapSystem_cesaroLimitL1_eq_extCondExp :
    ∀ f : ↥fin2SwapSystem.triple.l1Space,
      fin2SwapSystem.cesaroLimitL1 f = fin2SwapSystem.triple.extCondExp f :=
  fin2SwapSystem.isErgodic_iff_forall_cesaroLimitL1_eq_extCondExp.mp fin2SwapSystem_isErgodic

/-- Non-vacuity witness: on `fin2SwapSystem`, the Cesàro means `(cesaroMean Ŝ n f).1`
order-converge in `UniversalCompletion` to `(T̂ f).1` for every `f ∈ L^1(T)`. -/
theorem fin2SwapSystem_orderTendsto_cesaroMean_extCondExp :
    ∀ f : ↥fin2SwapSystem.triple.l1Space,
      VectorLattice.OrderTendsto (fun n ↦ (cesaroMean fin2SwapSystem.extL1Op n f).1)
        (fin2SwapSystem.triple.extCondExp f).1 :=
  fin2SwapSystem.isErgodic_iff_forall_orderTendsto_cesaroMean_extCondExp.mp
    fin2SwapSystem_isErgodic

end Fin2Witness

end Papers.arxiv_2312_12454
