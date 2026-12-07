module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Qianfen, Liu Weijun, Zhang Pengli,
   "Some properties of generalized Cayley graphs", arXiv:2310.19370,
   https://arxiv.org/abs/2310.19370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19370.AbelianCubic
public import Papers.arxiv_2310_19370.NonAbelianCaseWitnesses
public import Papers.arxiv_2310_19370.NonAbelianInfiniteFamilies
public import Papers.arxiv_2310_19370.OrderTwentyFourNonAbelian
public import Papers.arxiv_2310_19370.SpecialLinearTwoThree

/-!
# Non-Abelian Groups with Connected Integral Cubic Generalized Cayley Graphs

This module completes the classification of finite non-abelian groups admitting a cubic
(`3`-regular) generalized Cayley graph whose cubic generalized Cayley graphs are all connected and
integral:

1. **Non-abelian classification (`Finset` and `Set` forms)**: a finite non-abelian group `G`
   admitting a cubic generalized Cayley graph has all of its cubic generalized Cayley graphs
   connected and integral if and only if `G` is isomorphic to `DihedralGroup 3` ($D_6$),
   `DihedralGroup 4` ($D_8$), or `QuaternionGroup 2` ($Q_8$).
2. **Unified finite-group corollary**: combining the commutative and non-commutative
   classifications, a finite group `G` admitting a cubic generalized Cayley graph has all of its
   cubic generalized Cayley graphs connected and integral if and only if `G` is isomorphic to one
   of $\mathbb{Z}_6$, $\mathbb{Z}_2^3$, $\mathbb{Z}_8$, $D_6$, $D_8$, or $Q_8$.
3. **Joint hypothesis realization witnesses**: explicit verification that all hypotheses of the
   classification theorems hold simultaneously on each of the canonical positive groups.

## Main declarations

All declarations below reside in `namespace Papers.«arxiv-2310.19370»`:

* `forall_cubic_genCayleyGraph_connected_and_isIntegral_noncomm_finset_iff`,
  `forall_cubic_genCayleyGraph_connected_and_isIntegral_noncomm_iff`.
* `forall_cubic_genCayleyGraph_connected_and_isIntegral_finset_iff`,
  `forall_cubic_genCayleyGraph_connected_and_isIntegral_iff`.
* `joint_realization_dihedralGroup_three`,
  `joint_realization_dihedralGroup_four`,
  `joint_realization_quaternionGroup_two`.

## Source correspondence

Corresponds to Q. Liao, W. Liu, and P.-L. Zhang, *Some properties of generalized Cayley graphs*,
`arXiv:2310.19370v2`, Section 4, Theorem 4.10 (lines 651–818, Cases 1–7), together with the
unified combination of Theorem 4.6 (`\label{thm4.6}`) and Theorem 4.10.
-/

public section

namespace Papers.arxiv_2310_19370

open SimpleGraph

/-! ### 1. Elimination Helpers Along Group Isomorphisms -/

section EliminationHelpers

private lemma not_all_connected_isIntegral_of_exists_disconnected {G H : Type*} [Group G]
    [Fintype G] [DecidableEq G] [Group H] [Fintype H] [DecidableEq H] (he : Nonempty (G ≃* H))
    (hdis : ∃ (α : MulAut H) (S : Finset H), IsInvolutory α ∧ IsGenCayleySet α (S : Set H) ∧
      (genCayleyGraph α (S : Set H)).IsRegularOfDegree 3 ∧
      ¬ (genCayleyGraph α (S : Set H)).Connected)
    (hall : ∀ (α : MulAut G) (S : Finset G), IsInvolutory α → IsGenCayleySet α (S : Set G) →
      (genCayleyGraph α (S : Set G)).IsRegularOfDegree 3 →
      (genCayleyGraph α (S : Set G)).Connected ∧ (genCayleyGraph α (S : Set G)).IsIntegral) :
    False := by
  obtain ⟨e⟩ := he
  have hallH := forall_cubic_genCayleyGraph_connected_isIntegral_of_mulEquiv e hall
  obtain ⟨α, S, hα, hS, hReg, hNotConn⟩ := hdis
  exact hNotConn (hallH α S hα hS hReg).1

private lemma not_all_connected_isIntegral_of_exists_not_isIntegral {G H : Type*} [Group G]
    [Fintype G] [DecidableEq G] [Group H] [Fintype H] [DecidableEq H] (he : Nonempty (G ≃* H))
    (hnot : ∃ (α : MulAut H) (S : Finset H), IsInvolutory α ∧ IsGenCayleySet α (S : Set H) ∧
      (genCayleyGraph α (S : Set H)).IsRegularOfDegree 3 ∧
      (genCayleyGraph α (S : Set H)).Connected ∧
      ¬ (genCayleyGraph α (S : Set H)).IsIntegral)
    (hall : ∀ (α : MulAut G) (S : Finset G), IsInvolutory α → IsGenCayleySet α (S : Set G) →
      (genCayleyGraph α (S : Set G)).IsRegularOfDegree 3 →
      (genCayleyGraph α (S : Set G)).Connected ∧ (genCayleyGraph α (S : Set G)).IsIntegral) :
    False := by
  obtain ⟨e⟩ := he
  have hallH := forall_cubic_genCayleyGraph_connected_isIntegral_of_mulEquiv e hall
  obtain ⟨α, S, hα, hS, hReg, _, hNotInt⟩ := hnot
  exact hNotInt (hallH α S hα hS hReg).2

private lemma eliminate_order_twelve {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hcard : Nat.card G = 12) (hnc : ¬ IsMulCommutative G)
    (hall : ∀ (α : MulAut G) (S : Finset G), IsInvolutory α → IsGenCayleySet α (S : Set G) →
      (genCayleyGraph α (S : Set G)).IsRegularOfDegree 3 →
      (genCayleyGraph α (S : Set G)).Connected ∧ (genCayleyGraph α (S : Set G)).IsIntegral) :
    False := by
  rcases nonempty_mulEquiv_of_natCard_eq_twelve hcard hnc with he | he | he
  · exact not_all_connected_isIntegral_of_exists_disconnected he
      (exists_disconnected_cubic_genCayleyGraph_dihedralGroup_two_mul (n := 3) (by decide)) hall
  · exact not_all_connected_isIntegral_of_exists_disconnected he
      (exists_disconnected_cubic_genCayleyGraph_quaternionGroup (n := 3) (by decide)) hall
  · exact not_all_connected_isIntegral_of_exists_disconnected he
      exists_disconnected_cubic_genCayleyGraph_alternatingGroup_fin_four hall

private lemma eliminate_order_twenty {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hcard : Nat.card G = 20) (hnc : ¬ IsMulCommutative G)
    (hall : ∀ (α : MulAut G) (S : Finset G), IsInvolutory α → IsGenCayleySet α (S : Set G) →
      (genCayleyGraph α (S : Set G)).IsRegularOfDegree 3 →
      (genCayleyGraph α (S : Set G)).Connected ∧ (genCayleyGraph α (S : Set G)).IsIntegral) :
    False := by
  rcases nonempty_mulEquiv_of_natCard_eq_twenty hcard hnc with he | he | he
  · exact not_all_connected_isIntegral_of_exists_disconnected he
      (exists_disconnected_cubic_genCayleyGraph_dihedralGroup_two_mul (n := 5) (by decide)) hall
  · exact not_all_connected_isIntegral_of_exists_disconnected he
      (exists_disconnected_cubic_genCayleyGraph_quaternionGroup (n := 5) (by decide)) hall
  · exact not_all_connected_isIntegral_of_exists_disconnected he
      exists_disconnected_cubic_genCayleyGraph_frobenius20 hall

private lemma eliminate_order_twenty_four {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hcard : Nat.card G = 24) (hnc : ¬ IsMulCommutative G)
    (hex : ∃ (α : MulAut G) (S : Finset G), IsInvolutory α ∧ IsGenCayleySet α (S : Set G) ∧
      (genCayleyGraph α (S : Set G)).IsRegularOfDegree 3)
    (hall : ∀ (α : MulAut G) (S : Finset G), IsInvolutory α → IsGenCayleySet α (S : Set G) →
      (genCayleyGraph α (S : Set G)).IsRegularOfDegree 3 →
      (genCayleyGraph α (S : Set G)).Connected ∧ (genCayleyGraph α (S : Set G)).IsIntegral) :
    False := by
  rcases nonempty_mulEquiv_of_natCard_eq_twenty_four hcard hnc with
    he | he | he | he | he | he | he | he | he | he | he | he
  · exact not_all_connected_isIntegral_of_exists_disconnected he
      exists_disconnected_cubic_genCayleyGraph_dihedralGroup_six_prod_zmod_two hall
  · exact not_all_connected_isIntegral_of_exists_disconnected he
      exists_disconnected_cubic_genCayleyGraph_quaternionGroup_three_prod_zmod_two hall
  · exact not_all_connected_isIntegral_of_exists_disconnected he
      exists_disconnected_cubic_genCayleyGraph_dihedralGroup_three_prod_zmod_four hall
  · exact not_all_connected_isIntegral_of_exists_disconnected he
      exists_disconnected_cubic_genCayleyGraph_alternatingGroup_fin_four_prod_zmod_two hall
  · exact not_all_connected_isIntegral_of_exists_disconnected he
      exists_disconnected_cubic_genCayleyGraph_quaternionGroup_two_prod_zmod_three hall
  · exact not_all_connected_isIntegral_of_exists_disconnected he
      exists_disconnected_cubic_genCayleyGraph_dihedralGroup_twelve hall
  · exact not_all_connected_isIntegral_of_exists_disconnected he
      (exists_disconnected_cubic_genCayleyGraph_quaternionGroup (n := 6) (by decide)) hall
  · exact not_all_connected_isIntegral_of_exists_disconnected he
      exists_disconnected_cubic_genCayleyGraph_perm_fin_four hall
  · exact not_all_connected_isIntegral_of_exists_disconnected he
      exists_disconnected_cubic_genCayleyGraph_dihedralGroup_four_prod_zmod_three hall
  · exact not_all_connected_isIntegral_of_exists_disconnected he
      exists_disconnected_cubic_genCayleyGraph_metacyclicU24 hall
  · exact not_all_connected_isIntegral_of_exists_disconnected he
      exists_disconnected_cubic_genCayleyGraph_semidirectV24 hall
  · obtain ⟨e⟩ := he
    exact not_exists_cubic_genCayleyGraph_specialLinearGroup_two_zmod_three
      (exists_cubic_genCayleyGraph_of_mulEquiv e hex)

private lemma eliminate_order_thirty {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hcard : Nat.card G = 30) (hnc : ¬ IsMulCommutative G)
    (hall : ∀ (α : MulAut G) (S : Finset G), IsInvolutory α → IsGenCayleySet α (S : Set G) →
      (genCayleyGraph α (S : Set G)).IsRegularOfDegree 3 →
      (genCayleyGraph α (S : Set G)).Connected ∧ (genCayleyGraph α (S : Set G)).IsIntegral) :
    False := by
  rcases nonempty_mulEquiv_of_natCard_eq_thirty hcard hnc with he | he | he
  · exact not_all_connected_isIntegral_of_exists_disconnected he
      exists_disconnected_cubic_genCayleyGraph_dihedralGroup_fifteen hall
  · exact not_all_connected_isIntegral_of_exists_disconnected he
      exists_disconnected_cubic_genCayleyGraph_metacyclicU30 hall
  · exact not_all_connected_isIntegral_of_exists_disconnected he
      exists_disconnected_cubic_genCayleyGraph_dihedralGroup_five_prod_zmod_three hall

end EliminationHelpers

/-! ### 2. Main Non-Abelian Classification and Unified Finite-Group Corollary -/

section MainClassification

/-- **Classification of finite non-abelian groups whose cubic generalized Cayley graphs are all
connected and integral (`Finset` form)**: let `G` be a finite non-abelian group admitting a cubic
generalized Cayley graph. Then all cubic generalized Cayley graphs of `G` are connected and
integral if and only if `G` is isomorphic to `DihedralGroup 3` ($D_6$), `DihedralGroup 4` ($D_8$),
or `QuaternionGroup 2` ($Q_8$). -/
theorem forall_cubic_genCayleyGraph_connected_and_isIntegral_noncomm_finset_iff
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hnc : ¬ IsMulCommutative G)
    (hex : ∃ (α : MulAut G) (S : Finset G), IsInvolutory α ∧ IsGenCayleySet α (S : Set G) ∧
      (genCayleyGraph α (S : Set G)).IsRegularOfDegree 3) :
    (∀ (α : MulAut G) (S : Finset G), IsInvolutory α → IsGenCayleySet α (S : Set G) →
      (genCayleyGraph α (S : Set G)).IsRegularOfDegree 3 →
      (genCayleyGraph α (S : Set G)).Connected ∧ (genCayleyGraph α (S : Set G)).IsIntegral) ↔
      Nonempty (G ≃* DihedralGroup 3) ∨
        Nonempty (G ≃* DihedralGroup 4) ∨
        Nonempty (G ≃* QuaternionGroup 2) := by
  constructor
  · intro hall
    have hmem := natCard_mem_bussemakerCvetkovicOrders_of_all_cubic_genCayley hex hall
    rw [SimpleGraph.mem_bussemakerCvetkovicOrders] at hmem
    rcases hmem with h4 | h6 | h8 | h10 | h12 | h20 | h24 | h30
    · exact absurd (isMulCommutative_of_natCard_eq_four h4) hnc
    · exact Or.inl (nonempty_mulEquiv_of_natCard_eq_six h6 hnc)
    · rcases nonempty_mulEquiv_of_natCard_eq_eight h8 hnc with hd8 | hq8
      · exact Or.inr (Or.inl hd8)
      · exact Or.inr (Or.inr hq8)
    · exact False.elim (not_all_connected_isIntegral_of_exists_not_isIntegral
        (nonempty_mulEquiv_of_natCard_eq_ten h10 hnc)
        exists_connected_not_isIntegral_cubic_genCayleyGraph_dihedralGroup_five hall)
    · exact False.elim (eliminate_order_twelve h12 hnc hall)
    · exact False.elim (eliminate_order_twenty h20 hnc hall)
    · exact False.elim (eliminate_order_twenty_four h24 hnc hex hall)
    · exact False.elim (eliminate_order_thirty h30 hnc hall)
  · rintro (he | he | he)
    · obtain ⟨e⟩ := he
      exact forall_cubic_genCayleyGraph_connected_isIntegral_of_mulEquiv e.symm
        connected_and_isIntegral_of_cubic_genCayleyGraph_dihedralGroup_three
    · obtain ⟨e⟩ := he
      exact forall_cubic_genCayleyGraph_connected_isIntegral_of_mulEquiv e.symm
        connected_and_isIntegral_of_cubic_genCayleyGraph_dihedralGroup_four
    · obtain ⟨e⟩ := he
      exact forall_cubic_genCayleyGraph_connected_isIntegral_of_mulEquiv e.symm
        connected_and_isIntegral_of_cubic_genCayleyGraph_quaternionGroup_two

/-- **Classification of finite non-abelian groups whose cubic generalized Cayley graphs are all
connected and integral (`Set` form)**: let `G` be a finite non-abelian group admitting a cubic
generalized Cayley graph. Then all cubic generalized Cayley graphs of `G` are connected and
integral if and only if `G` is isomorphic to `DihedralGroup 3` ($D_6$), `DihedralGroup 4` ($D_8$),
or `QuaternionGroup 2` ($Q_8$). -/
theorem forall_cubic_genCayleyGraph_connected_and_isIntegral_noncomm_iff
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hnc : ¬ IsMulCommutative G)
    (hex : ∃ (α : MulAut G) (S : Set G) (_ : DecidablePred (· ∈ S)),
      IsInvolutory α ∧ IsGenCayleySet α S ∧ (genCayleyGraph α S).IsRegularOfDegree 3) :
    (∀ (α : MulAut G) (S : Set G) [DecidablePred (· ∈ S)],
      IsInvolutory α → IsGenCayleySet α S → (genCayleyGraph α S).IsRegularOfDegree 3 →
      (genCayleyGraph α S).Connected ∧ (genCayleyGraph α S).IsIntegral) ↔
      Nonempty (G ≃* DihedralGroup 3) ∨
        Nonempty (G ≃* DihedralGroup 4) ∨
        Nonempty (G ≃* QuaternionGroup 2) := by
  rw [forall_cubic_genCayleyGraph_set_iff_finset]
  exact forall_cubic_genCayleyGraph_connected_and_isIntegral_noncomm_finset_iff hnc
    (exists_cubic_genCayleyGraph_set_iff_finset.mp hex)

/-- **Unified classification of all finite groups whose cubic generalized Cayley graphs are all
connected and integral (`Finset` form)**: a finite group `G` admitting a cubic generalized Cayley
graph has all of its cubic generalized Cayley graphs connected and integral if and only if `G` is
isomorphic to one of $\mathbb{Z}_6$, $\mathbb{Z}_2^3$, $\mathbb{Z}_8$, $D_6$, $D_8$, or $Q_8$. -/
theorem forall_cubic_genCayleyGraph_connected_and_isIntegral_finset_iff
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hex : ∃ (α : MulAut G) (S : Finset G), IsInvolutory α ∧ IsGenCayleySet α (S : Set G) ∧
      (genCayleyGraph α (S : Set G)).IsRegularOfDegree 3) :
    (∀ (α : MulAut G) (S : Finset G), IsInvolutory α → IsGenCayleySet α (S : Set G) →
      (genCayleyGraph α (S : Set G)).IsRegularOfDegree 3 →
      (genCayleyGraph α (S : Set G)).Connected ∧ (genCayleyGraph α (S : Set G)).IsIntegral) ↔
      Nonempty (G ≃* Multiplicative (ZMod 6)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
          Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 8)) ∨
        Nonempty (G ≃* DihedralGroup 3) ∨
        Nonempty (G ≃* DihedralGroup 4) ∨
        Nonempty (G ≃* QuaternionGroup 2) := by
  by_cases hcomm : IsMulCommutative G
  · let instComm : CommGroup G :=
      { ‹Group G› with mul_comm := hcomm.is_comm.comm }
    have hiff := @forall_cubic_genCayleyGraph_connected_and_isIntegral_comm_finset_iff
      G instComm _ _ hex
    have hnotD6 : ¬ Nonempty (G ≃* DihedralGroup 3) := by
      rintro ⟨e⟩
      have hd6 : IsMulCommutative (DihedralGroup 3) :=
        @isMulCommutative_of_mulEquiv (DihedralGroup 3) G _ _ hcomm e.symm
      exact (by decide : DihedralGroup.r 1 * DihedralGroup.sr 0 ≠
        DihedralGroup.sr 0 * (DihedralGroup.r 1 : DihedralGroup 3)) (hd6.is_comm.comm _ _)
    have hnotD8 : ¬ Nonempty (G ≃* DihedralGroup 4) := by
      rintro ⟨e⟩
      have hd8 : IsMulCommutative (DihedralGroup 4) :=
        @isMulCommutative_of_mulEquiv (DihedralGroup 4) G _ _ hcomm e.symm
      exact (by decide : DihedralGroup.r 1 * DihedralGroup.sr 0 ≠
        DihedralGroup.sr 0 * (DihedralGroup.r 1 : DihedralGroup 4)) (hd8.is_comm.comm _ _)
    have hnotQ8 : ¬ Nonempty (G ≃* QuaternionGroup 2) := by
      rintro ⟨e⟩
      have hq8 : IsMulCommutative (QuaternionGroup 2) :=
        @isMulCommutative_of_mulEquiv (QuaternionGroup 2) G _ _ hcomm e.symm
      exact (by decide : ¬ (2 : ℕ) = 1) (QuaternionGroup.commutative_iff.mp hq8)
    rw [hiff]
    tauto
  · have hiff := forall_cubic_genCayleyGraph_connected_and_isIntegral_noncomm_finset_iff hcomm hex
    have hnotZ6 : ¬ Nonempty (G ≃* Multiplicative (ZMod 6)) := fun ⟨e⟩ ↦
      hcomm (isMulCommutative_of_mulEquiv e)
    have hnotZ23 : ¬ Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
        Multiplicative (ZMod 2)) := fun ⟨e⟩ ↦
      hcomm (isMulCommutative_of_mulEquiv e)
    have hnotZ8 : ¬ Nonempty (G ≃* Multiplicative (ZMod 8)) := fun ⟨e⟩ ↦
      hcomm (isMulCommutative_of_mulEquiv e)
    rw [hiff]
    tauto

/-- **Unified classification of all finite groups whose cubic generalized Cayley graphs are all
connected and integral (`Set` form)**. -/
theorem forall_cubic_genCayleyGraph_connected_and_isIntegral_iff
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hex : ∃ (α : MulAut G) (S : Set G) (_ : DecidablePred (· ∈ S)),
      IsInvolutory α ∧ IsGenCayleySet α S ∧ (genCayleyGraph α S).IsRegularOfDegree 3) :
    (∀ (α : MulAut G) (S : Set G) [DecidablePred (· ∈ S)],
      IsInvolutory α → IsGenCayleySet α S → (genCayleyGraph α S).IsRegularOfDegree 3 →
      (genCayleyGraph α S).Connected ∧ (genCayleyGraph α S).IsIntegral) ↔
      Nonempty (G ≃* Multiplicative (ZMod 6)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
          Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 8)) ∨
        Nonempty (G ≃* DihedralGroup 3) ∨
        Nonempty (G ≃* DihedralGroup 4) ∨
        Nonempty (G ≃* QuaternionGroup 2) := by
  rw [forall_cubic_genCayleyGraph_set_iff_finset]
  exact forall_cubic_genCayleyGraph_connected_and_isIntegral_finset_iff
    (exists_cubic_genCayleyGraph_set_iff_finset.mp hex)

end MainClassification

/-! ### 3. Joint Hypothesis Realization Witnesses -/

section JointRealizations

/-- Joint realization witness on `DihedralGroup 3` ($D_6$): non-abelian, admits a cubic generalized
Cayley graph, and has all cubic generalized Cayley graphs connected and integral. -/
theorem joint_realization_dihedralGroup_three :
    ¬ IsMulCommutative (DihedralGroup 3) ∧
      (∃ (α : MulAut (DihedralGroup 3)) (S : Finset (DihedralGroup 3)),
        IsInvolutory α ∧ IsGenCayleySet α (S : Set (DihedralGroup 3)) ∧
          (genCayleyGraph α (S : Set (DihedralGroup 3))).IsRegularOfDegree 3) ∧
      (∀ (α : MulAut (DihedralGroup 3)) (S : Finset (DihedralGroup 3)),
        IsInvolutory α → IsGenCayleySet α (S : Set (DihedralGroup 3)) →
        (genCayleyGraph α (S : Set (DihedralGroup 3))).IsRegularOfDegree 3 →
        (genCayleyGraph α (S : Set (DihedralGroup 3))).Connected ∧
          (genCayleyGraph α (S : Set (DihedralGroup 3))).IsIntegral) := by
  refine ⟨fun h ↦ (by decide : DihedralGroup.r 1 * DihedralGroup.sr 0 ≠
    DihedralGroup.sr 0 * (DihedralGroup.r 1 : DihedralGroup 3)) (h.is_comm.comm _ _),
    exists_cubic_genCayleyGraph_dihedralGroup_three,
    connected_and_isIntegral_of_cubic_genCayleyGraph_dihedralGroup_three⟩

/-- Joint realization witness on `DihedralGroup 4` ($D_8$): non-abelian, admits a cubic generalized
Cayley graph, and has all cubic generalized Cayley graphs connected and integral. -/
theorem joint_realization_dihedralGroup_four :
    ¬ IsMulCommutative (DihedralGroup 4) ∧
      (∃ (α : MulAut (DihedralGroup 4)) (S : Finset (DihedralGroup 4)),
        IsInvolutory α ∧ IsGenCayleySet α (S : Set (DihedralGroup 4)) ∧
          (genCayleyGraph α (S : Set (DihedralGroup 4))).IsRegularOfDegree 3) ∧
      (∀ (α : MulAut (DihedralGroup 4)) (S : Finset (DihedralGroup 4)),
        IsInvolutory α → IsGenCayleySet α (S : Set (DihedralGroup 4)) →
        (genCayleyGraph α (S : Set (DihedralGroup 4))).IsRegularOfDegree 3 →
        (genCayleyGraph α (S : Set (DihedralGroup 4))).Connected ∧
          (genCayleyGraph α (S : Set (DihedralGroup 4))).IsIntegral) := by
  refine ⟨fun h ↦ (by decide : DihedralGroup.r 1 * DihedralGroup.sr 0 ≠
    DihedralGroup.sr 0 * (DihedralGroup.r 1 : DihedralGroup 4)) (h.is_comm.comm _ _),
    exists_cubic_genCayleyGraph_dihedralGroup_four,
    connected_and_isIntegral_of_cubic_genCayleyGraph_dihedralGroup_four⟩

/-- Joint realization witness on `QuaternionGroup 2` ($Q_8$): non-abelian, admits a cubic
generalized Cayley graph, and has all cubic generalized Cayley graphs connected and integral. -/
theorem joint_realization_quaternionGroup_two :
    ¬ IsMulCommutative (QuaternionGroup 2) ∧
      (∃ (α : MulAut (QuaternionGroup 2)) (S : Finset (QuaternionGroup 2)),
        IsInvolutory α ∧ IsGenCayleySet α (S : Set (QuaternionGroup 2)) ∧
          (genCayleyGraph α (S : Set (QuaternionGroup 2))).IsRegularOfDegree 3) ∧
      (∀ (α : MulAut (QuaternionGroup 2)) (S : Finset (QuaternionGroup 2)),
        IsInvolutory α → IsGenCayleySet α (S : Set (QuaternionGroup 2)) →
        (genCayleyGraph α (S : Set (QuaternionGroup 2))).IsRegularOfDegree 3 →
        (genCayleyGraph α (S : Set (QuaternionGroup 2))).Connected ∧
          (genCayleyGraph α (S : Set (QuaternionGroup 2))).IsIntegral) := by
  refine ⟨fun h ↦ (by decide : ¬ (2 : ℕ) = 1) (QuaternionGroup.commutative_iff.mp h),
    exists_cubic_genCayleyGraph_quaternionGroup_two,
    connected_and_isIntegral_of_cubic_genCayleyGraph_quaternionGroup_two⟩

end JointRealizations

end Papers.arxiv_2310_19370
