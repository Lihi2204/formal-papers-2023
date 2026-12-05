module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cardona-Vasquez, Thomas Klatzer, and
   Sonja Wogrin, "Enhancing Time Series Aggregation For Power System Optimization Models:
   Incorporating Network and Ramping Constraints", arXiv:2310.19369 (v1),
   https://arxiv.org/abs/2310.19369v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2310_19369.NetworkRampingDuality

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Order.Partition.Finpartition

/-!
# Temporal Decoupling and Variable-Length Basis Aggregation for `(6a)–(6h)`

Block-restricted objective and feasibility definitions, exact temporal decoupling across partitions
with vanishing boundary ramping multipliers (both from explicit zero duality gap and directly from
primal-dual optimality via strong LP duality), exact zero-error variable-length basis centroid
aggregation, and a concrete 4-period 3-bus congested network-and-ramping benchmark for `(6a)–(6h)`
from Section III-D and Section IV-C of Cardona-Vasquez, Klatzer, and Wogrin (`arXiv:2310.19369v1`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_19369.rmpNwBlockObj`, `Papers.arxiv_2310_19369.IsRmpNwBlockFeasible`,
  `Papers.arxiv_2310_19369.IsRmpNwBlockOptimal`.
- `Papers.arxiv_2310_19369.rmpNwFull_decouples_of_zero_boundary_duals`,
  `Papers.arxiv_2310_19369.rmpNwFull_decouples_of_optimal`,
  `Papers.arxiv_2310_19369.rmpNwVariableLength_basisAgg_zero_error`,
  `Papers.arxiv_2310_19369.rmpNw_twoBlock_concrete_exact`.

## Source correspondence

- `bare_jrnl.tex`, Section III-D (`\label{ssec:flowLimRamping}`, lines 849–883) and Section IV-C
  (`\label{ssec:resRampFlow}`,
  lines 1015–1040): temporal decoupling under inactive boundary ramping constraints and
  variable-length basis-oriented aggregation for combined network and ramping economic dispatch.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_19369

/-! ### 1. Block-Restricted Formulation and Temporal Decoupling for `(6a)–(6h)` -/

section RmpNwDecoupling

variable {N : ℕ} {Node W Th : Type*} [Fintype Node] [DecidableEq Node] [Fintype W] [Fintype Th]

section RmpNwBlockDefs
variable (s : Finset (Fin (N + 1))) (busW : W → Node) (busT : Th → Node)
  (vcW : W → ℝ) (vcT : Th → ℝ) (vcNsp cN : ℝ) (pMinW : W → ℝ) (pMaxW : W → Fin (N + 1) → ℝ)
  (pMinT : Th → ℝ) (pMaxT : Th → Fin (N + 1) → ℝ) (D : Fin (N + 1) → Node → ℝ)
  (ru rd : Th → ℝ) (fMaxOut fMaxIn : Node → ℝ) (pW : W → Fin (N + 1) → ℝ)
  (pT : Th → Fin (N + 1) → ℝ) (nsp : Fin (N + 1) → Node → ℝ) (f : Fin (N + 1) → Node → Node → ℝ)

/-- Block objective for `(6)` on a temporal subset `s : Finset (Fin (N + 1))`. -/
def rmpNwBlockObj : ℝ :=
  (∑ w, ∑ k ∈ s, vcW w * pW w k) + (∑ t, ∑ k ∈ s, vcT t * pT t k) +
    (∑ k ∈ s, ∑ i, vcNsp * nsp k i) + ∑ k ∈ s, ∑ i, ∑ j, cN * f k j i

omit [DecidableEq Node] in
lemma rmpNwBlockObj_def : rmpNwBlockObj s vcW vcT vcNsp cN pW pT nsp f =
    (∑ w, ∑ k ∈ s, vcW w * pW w k) + (∑ t, ∑ k ∈ s, vcT t * pT t k) +
      (∑ k ∈ s, ∑ i, vcNsp * nsp k i) + ∑ k ∈ s, ∑ i, ∑ j, cN * f k j i := rfl

omit [DecidableEq Node] in
@[simp, grind =] lemma rmpNwBlockObj_apply : rmpNwBlockObj s vcW vcT vcNsp cN pW pT nsp f =
    (∑ w, ∑ k ∈ s, vcW w * pW w k) + (∑ t, ∑ k ∈ s, vcT t * pT t k) +
      (∑ k ∈ s, ∑ i, vcNsp * nsp k i) + ∑ k ∈ s, ∑ i, ∑ j, cN * f k j i := rfl

/-- Block feasibility for `(6b)–(6h)` restricted to `s : Finset (Fin (N + 1))`. -/
def IsRmpNwBlockFeasible : Prop :=
  (∀ w, ∀ k ∈ s, pMinW w ≤ pW w k ∧ pW w k ≤ pMaxW w k) ∧
  (∀ t, ∀ k ∈ s, pMinT t ≤ pT t k ∧ pT t k ≤ pMaxT t k) ∧
  (∀ k ∈ s, ∀ i, (∑ j, f k j i) - (∑ j, f k i j) + nsp k i +
    (∑ w with busW w = i, pW w k) + (∑ t with busT t = i, pT t k) = D k i) ∧
  (∀ t (j : Fin N), j.castSucc ∈ s → j.succ ∈ s → pT t j.succ - pT t j.castSucc ≤ ru t) ∧
  (∀ t (j : Fin N), j.castSucc ∈ s → j.succ ∈ s → pT t j.castSucc - pT t j.succ ≤ rd t) ∧
  (∀ k ∈ s, ∀ i, ∑ j, f k i j ≤ fMaxOut i) ∧ (∀ k ∈ s, ∀ i, ∑ j, f k j i ≤ fMaxIn i) ∧
  (∀ k ∈ s, ∀ i, 0 ≤ nsp k i) ∧ (∀ k ∈ s, ∀ i j, 0 ≤ f k i j)

@[simp, grind =] lemma isRmpNwBlockFeasible_iff :
    IsRmpNwBlockFeasible s busW busT pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn pW pT nsp f ↔
      (∀ w, ∀ k ∈ s, pMinW w ≤ pW w k ∧ pW w k ≤ pMaxW w k) ∧
      (∀ t, ∀ k ∈ s, pMinT t ≤ pT t k ∧ pT t k ≤ pMaxT t k) ∧
      (∀ k ∈ s, ∀ i, (∑ j, f k j i) - (∑ j, f k i j) + nsp k i +
        (∑ w with busW w = i, pW w k) + (∑ t with busT t = i, pT t k) = D k i) ∧
      (∀ t (j : Fin N), j.castSucc ∈ s → j.succ ∈ s → pT t j.succ - pT t j.castSucc ≤ ru t) ∧
      (∀ t (j : Fin N), j.castSucc ∈ s → j.succ ∈ s → pT t j.castSucc - pT t j.succ ≤ rd t) ∧
      (∀ k ∈ s, ∀ i, ∑ j, f k i j ≤ fMaxOut i) ∧ (∀ k ∈ s, ∀ i, ∑ j, f k j i ≤ fMaxIn i) ∧
      (∀ k ∈ s, ∀ i, 0 ≤ nsp k i) ∧ (∀ k ∈ s, ∀ i j, 0 ≤ f k i j) := .rfl

/-- Block optimality for `(6)` on `s : Finset (Fin (N + 1))`. -/
def IsRmpNwBlockOptimal : Prop :=
  IsRmpNwBlockFeasible s busW busT pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn pW pT nsp f ∧
    ∀ pW' pT' nsp' f',
      IsRmpNwBlockFeasible s busW busT pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn
        pW' pT' nsp' f' →
      rmpNwBlockObj s vcW vcT vcNsp cN pW pT nsp f ≤
        rmpNwBlockObj s vcW vcT vcNsp cN pW' pT' nsp' f'

@[simp, grind =] lemma isRmpNwBlockOptimal_iff :
    IsRmpNwBlockOptimal s busW busT vcW vcT vcNsp cN pMinW pMaxW pMinT pMaxT D ru rd fMaxOut
      fMaxIn pW pT nsp f ↔
      IsRmpNwBlockFeasible s busW busT pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn
        pW pT nsp f ∧ ∀ pW' pT' nsp' f',
        IsRmpNwBlockFeasible s busW busT pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn
          pW' pT' nsp' f' → rmpNwBlockObj s vcW vcT vcNsp cN pW pT nsp f ≤
          rmpNwBlockObj s vcW vcT vcNsp cN pW' pT' nsp' f' := .rfl

end RmpNwBlockDefs

/-- **Exact temporal decoupling from zero duality gap**: if a primal-feasible dispatch and
dual-feasible multiplier tuple achieve zero duality gap for `(6)` and a partition `P` of
`Fin (N + 1)` has zero ramping duals across every inter-part boundary, then every part restriction
is block-optimal for `(6)` and the full objective equals the sum of block objectives. -/
theorem rmpNwFull_decouples_of_zero_boundary_duals
    (P : Finpartition (Finset.univ : Finset (Fin (N + 1))))
    {busW : W → Node} {busT : Th → Node} {vcW : W → ℝ} {vcT : Th → ℝ} {vcNsp cN : ℝ}
    {pMinW : W → ℝ} {pMaxW : W → Fin (N + 1) → ℝ} {pMinT : Th → ℝ} {pMaxT : Th → Fin (N + 1) → ℝ}
    {D : Fin (N + 1) → Node → ℝ} {ru rd : Th → ℝ} {fMaxOut fMaxIn : Node → ℝ}
    {pW : W → Fin (N + 1) → ℝ} {pT : Th → Fin (N + 1) → ℝ}
    {nsp : Fin (N + 1) → Node → ℝ} {f : Fin (N + 1) → Node → Node → ℝ}
    {mc : Fin (N + 1) → Node → ℝ} {muUp muDn : Th → Fin N → ℝ}
    {nuLoW nuHiW : W → Fin (N + 1) → ℝ} {nuLoT nuHiT : Th → Fin (N + 1) → ℝ}
    {lamOut lamIn : Fin (N + 1) → Node → ℝ}
    (hp : IsRmpNwFullFeasible busW busT pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn pW pT nsp f)
    (hd : IsRmpNwDualFeasible busW busT vcW vcT vcNsp cN mc muUp muDn nuLoW nuHiW nuLoT nuHiT
      lamOut lamIn)
    (heq : rmpNwFullObj vcW vcT vcNsp cN pW pT nsp f =
      rmpNwDualObj pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn
        mc muUp muDn nuLoW nuHiW nuLoT nuHiT lamOut lamIn)
    (hzero : ∀ t (j : Fin N), (∀ s ∈ P.parts, ¬(j.castSucc ∈ s ∧ j.succ ∈ s)) →
      muUp t j = 0 ∧ muDn t j = 0) :
    (∀ s ∈ P.parts, IsRmpNwBlockOptimal s busW busT vcW vcT vcNsp cN pMinW pMaxW pMinT pMaxT D ru rd
      fMaxOut fMaxIn pW pT nsp f) ∧
    rmpNwFullObj vcW vcT vcNsp cN pW pT nsp f =
      ∑ s ∈ P.parts, rmpNwBlockObj s vcW vcT vcNsp cN pW pT nsp f := by
  have hbnd : ∀ s ∈ P.parts, ∀ t (j : Fin N), (j.castSucc ∈ s ↔ j.succ ∈ s) ∨
      (muUp t j = 0 ∧ muDn t j = 0) := fun s hs t j ↦ by
    by_cases h1 : j.castSucc ∈ s <;> by_cases h2 : j.succ ∈ s
    · exact Or.inl ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · refine Or.inr (hzero t j fun s' hs' ⟨hc, hsu⟩ ↦ ?_)
      rcases eq_or_ne s s' with rfl | hne
      · exact h2 hsu
      · exact Finset.disjoint_left.mp (P.disjoint hs hs' hne) h1 hc
    · refine Or.inr (hzero t j fun s' hs' ⟨hc, hsu⟩ ↦ ?_)
      rcases eq_or_ne s s' with rfl | hne
      · exact h1 hc
      · exact Finset.disjoint_left.mp (P.disjoint hs hs' hne) h2 hsu
    · exact Or.inl ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
  have hcs := (rmpNw_complementary_slackness_iff hp hd).mp heq
  rw [isRmpNwFullFeasible_iff] at hp
  rw [isRmpNwDualFeasible_iff] at hd
  refine ⟨fun s hs ↦ ⟨⟨fun w k _ ↦ hp.1 w k, fun t k _ ↦ hp.2.1 t k,
    fun k _ i ↦ hp.2.2.1 k i, fun t j _ _ ↦ hp.2.2.2.1 t j, fun t j _ _ ↦ hp.2.2.2.2.1 t j,
    fun k _ i ↦ hp.2.2.2.2.2.1 k i, fun k _ i ↦ hp.2.2.2.2.2.2.1 k i,
    fun k _ i ↦ hp.2.2.2.2.2.2.2.1 k i, fun k _ i j ↦ hp.2.2.2.2.2.2.2.2 k i j⟩,
    fun pW' pT' nsp' f' hps ↦ ?_⟩, ?_⟩
  · rw [isRmpNwBlockFeasible_iff] at hps
    have h0 := rmpNwFinset_gap_eq s (busW := busW) (busT := busT) (vcW := vcW) (vcT := vcT)
      (vcNsp := vcNsp) (cN := cN) (pMinW := pMinW) (pMaxW := pMaxW) (pMinT := pMinT)
      (pMaxT := pMaxT) (ru := ru) (rd := rd) (fMaxOut := fMaxOut) (fMaxIn := fMaxIn)
      (lamOut := lamOut) (lamIn := lamIn) (fun k _ i ↦ hp.2.2.1 k i) hd.2.2.1 hd.2.2.2.1
      (hbnd s hs)
    have h1 := rmpNwFinset_gap_eq s (busW := busW) (busT := busT) (vcW := vcW) (vcT := vcT)
      (vcNsp := vcNsp) (cN := cN) (pMinW := pMinW) (pMaxW := pMaxW) (pMinT := pMinT)
      (pMaxT := pMaxT) (ru := ru) (rd := rd) (fMaxOut := fMaxOut) (fMaxIn := fMaxIn)
      (lamOut := lamOut) (lamIn := lamIn) hps.2.2.1 hd.2.2.1 hd.2.2.2.1 (hbnd s hs)
    have hcsS : (∑ k ∈ s, ∑ i, (vcNsp - mc k i) * nsp k i) +
        (∑ k ∈ s, ∑ i, ∑ j, (cN + lamOut k i + lamIn k j - (mc k j - mc k i)) * f k i j) +
        (∑ w, ∑ k ∈ s, nuLoW w k * (pW w k - pMinW w)) +
        (∑ w, ∑ k ∈ s, nuHiW w k * (pMaxW w k - pW w k)) +
        (∑ t, ∑ k ∈ s, nuLoT t k * (pT t k - pMinT t)) +
        (∑ t, ∑ k ∈ s, nuHiT t k * (pMaxT t k - pT t k)) +
        (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s,
          muUp t j * (ru t - (pT t j.succ - pT t j.castSucc))) +
        (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s,
          muDn t j * (rd t - (pT t j.castSucc - pT t j.succ))) +
        (∑ k ∈ s, ∑ i, lamOut k i * (fMaxOut i - ∑ j, f k i j)) +
        (∑ k ∈ s, ∑ i, lamIn k i * (fMaxIn i - ∑ j, f k j i)) = 0 := by
      simp [hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1, hcs.2.2.2.2.1, hcs.2.2.2.2.2.1,
        hcs.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2.2]
    have hnn : 0 ≤ (∑ k ∈ s, ∑ i, (vcNsp - mc k i) * nsp' k i) +
        (∑ k ∈ s, ∑ i, ∑ j, (cN + lamOut k i + lamIn k j - (mc k j - mc k i)) * f' k i j) +
        (∑ w, ∑ k ∈ s, nuLoW w k * (pW' w k - pMinW w)) +
        (∑ w, ∑ k ∈ s, nuHiW w k * (pMaxW w k - pW' w k)) +
        (∑ t, ∑ k ∈ s, nuLoT t k * (pT' t k - pMinT t)) +
        (∑ t, ∑ k ∈ s, nuHiT t k * (pMaxT t k - pT' t k)) +
        (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s,
          muUp t j * (ru t - (pT' t j.succ - pT' t j.castSucc))) +
        (∑ t, ∑ j with j.castSucc ∈ s ∧ j.succ ∈ s,
          muDn t j * (rd t - (pT' t j.castSucc - pT' t j.succ))) +
        (∑ k ∈ s, ∑ i, lamOut k i * (fMaxOut i - ∑ j, f' k i j)) +
        (∑ k ∈ s, ∑ i, lamIn k i * (fMaxIn i - ∑ j, f' k j i)) := by
      repeat refine add_nonneg ?_ ?_
      all_goals first
        | exact Finset.sum_nonneg fun k hk ↦ Finset.sum_nonneg fun i _ ↦
            mul_nonneg (sub_nonneg.mpr (hd.1 k i)) (hps.2.2.2.2.2.2.2.1 k hk i)
        | exact Finset.sum_nonneg fun k hk ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg
            fun j _ ↦ mul_nonneg (sub_nonneg.mpr (hd.2.1 k i j)) (hps.2.2.2.2.2.2.2.2 k hk i j)
        | exact Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun k hk ↦
            mul_nonneg (hd.2.2.2.2.2.2.1 w k) (sub_nonneg.mpr (hps.1 w k hk).1)
        | exact Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun k hk ↦
            mul_nonneg (hd.2.2.2.2.2.2.2.1 w k) (sub_nonneg.mpr (hps.1 w k hk).2)
        | exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun k hk ↦
            mul_nonneg (hd.2.2.2.2.2.2.2.2.1 t k) (sub_nonneg.mpr (hps.2.1 t k hk).1)
        | exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun k hk ↦
            mul_nonneg (hd.2.2.2.2.2.2.2.2.2.1 t k) (sub_nonneg.mpr (hps.2.1 t k hk).2)
        | exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun j hj ↦ mul_nonneg
            (hd.2.2.2.2.1 t j) (sub_nonneg.mpr (hps.2.2.2.1 t j (Finset.mem_filter.mp hj).2.1
              (Finset.mem_filter.mp hj).2.2))
        | exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun j hj ↦ mul_nonneg
            (hd.2.2.2.2.2.1 t j) (sub_nonneg.mpr (hps.2.2.2.2.1 t j (Finset.mem_filter.mp hj).2.1
              (Finset.mem_filter.mp hj).2.2))
        | exact Finset.sum_nonneg fun k hk ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg
            (hd.2.2.2.2.2.2.2.2.2.2.1 k i) (sub_nonneg.mpr (hps.2.2.2.2.2.1 k hk i))
        | exact Finset.sum_nonneg fun k hk ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg
            (hd.2.2.2.2.2.2.2.2.2.2.2 k i) (sub_nonneg.mpr (hps.2.2.2.2.2.2.1 k hk i))
    simp only [rmpNwBlockObj_apply]; linarith [h0, hcsS, h1, hnn]
  · have hpart (g : Fin (N + 1) → ℝ) : ∑ k, g k = ∑ s ∈ P.parts, ∑ k ∈ s, g k :=
      (congrArg (fun S ↦ ∑ k ∈ S, g k) P.biUnion_parts.symm).trans
        (Finset.sum_biUnion P.supIndep.pairwiseDisjoint)
    simp only [rmpNwFullObj_apply, rmpNwBlockObj_apply, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_)
      (hpart fun k ↦ ∑ i, vcNsp * nsp k i)) (hpart fun k ↦ ∑ i, ∑ j, cN * f k j i)
    · rw [Finset.sum_comm (f := fun s w ↦ ∑ k ∈ s, vcW w * pW w k)]
      exact Finset.sum_congr rfl fun w _ ↦ hpart (fun k ↦ vcW w * pW w k)
    · rw [Finset.sum_comm (f := fun s t ↦ ∑ k ∈ s, vcT t * pT t k)]
      exact Finset.sum_congr rfl fun t _ ↦ hpart (fun k ↦ vcT t * pT t k)

/-- **Exact temporal decoupling at primal-dual optimality**: for any primal-optimal dispatch and
dual-optimal multiplier tuple of `(6)`, if a partition `P` of `Fin (N + 1)` has vanishing ramping
duals across every inter-part boundary, then every block `cl ∈ P.parts` is block-optimal for `(6)`
and the full objective equals the sum of block objectives. -/
theorem rmpNwFull_decouples_of_optimal
    (P : Finpartition (Finset.univ : Finset (Fin (N + 1))))
    {busW : W → Node} {busT : Th → Node} {vcW : W → ℝ} {vcT : Th → ℝ} {vcNsp cN : ℝ}
    {pMinW : W → ℝ} {pMaxW : W → Fin (N + 1) → ℝ} {pMinT : Th → ℝ} {pMaxT : Th → Fin (N + 1) → ℝ}
    {D : Fin (N + 1) → Node → ℝ} {ru rd : Th → ℝ} {fMaxOut fMaxIn : Node → ℝ}
    {pW : W → Fin (N + 1) → ℝ} {pT : Th → Fin (N + 1) → ℝ}
    {nsp : Fin (N + 1) → Node → ℝ} {f : Fin (N + 1) → Node → Node → ℝ}
    {mc : Fin (N + 1) → Node → ℝ} {muUp muDn : Th → Fin N → ℝ}
    {nuLoW nuHiW : W → Fin (N + 1) → ℝ} {nuLoT nuHiT : Th → Fin (N + 1) → ℝ}
    {lamOut lamIn : Fin (N + 1) → Node → ℝ}
    (hp : IsRmpNwFullOptimal busW busT vcW vcT vcNsp cN pMinW pMaxW pMinT pMaxT D ru rd
      fMaxOut fMaxIn pW pT nsp f)
    (hd : IsRmpNwDualOptimal busW busT vcW vcT vcNsp cN pMinW pMaxW pMinT pMaxT D ru rd
      fMaxOut fMaxIn mc muUp muDn nuLoW nuHiW nuLoT nuHiT lamOut lamIn)
    (hzero : ∀ t (j : Fin N), (∀ cl ∈ P.parts, ¬(j.castSucc ∈ cl ∧ j.succ ∈ cl)) →
      muUp t j = 0 ∧ muDn t j = 0) :
    (∀ cl ∈ P.parts, IsRmpNwBlockOptimal cl busW busT vcW vcT vcNsp cN pMinW pMaxW pMinT pMaxT
      D ru rd fMaxOut fMaxIn pW pT nsp f) ∧
    rmpNwFullObj vcW vcT vcNsp cN pW pT nsp f =
      ∑ cl ∈ P.parts, rmpNwBlockObj cl vcW vcT vcNsp cN pW pT nsp f := by
  have heq := rmpNw_duality_eq_of_optimal hp hd
  rw [isRmpNwFullOptimal_iff] at hp
  rw [isRmpNwDualOptimal_iff] at hd
  exact rmpNwFull_decouples_of_zero_boundary_duals P hp.1 hd.1 heq hzero

/-! ### 2. Variable-Length Basis Aggregation for `(6a)–(6h)` -/

/-- **Variable-length basis aggregation**: averaging `M` (`0 < M`) blocks of equal length `K + 1`
sharing identical local dual multipliers and complementary slackness for `(6)` yields a
`(K + 1)`-period centroid block whose `(6)`-optimal objective scaled by `M` equals the exact sum of
block objectives. -/
theorem rmpNwVariableLength_basisAgg_zero_error {M K : ℕ} (hM : 0 < M)
    {busW : W → Node} {busT : Th → Node} {vcW : W → ℝ} {vcT : Th → ℝ} {vcNsp cN : ℝ}
    {pMinW : W → ℝ} {pMaxW : W → Fin (N + 1) → ℝ} {pMinT : Th → ℝ} {pMaxT : Th → Fin (N + 1) → ℝ}
    {D : Fin (N + 1) → Node → ℝ} {ru rd : Th → ℝ} {fMaxOut fMaxIn : Node → ℝ}
    {pW : W → Fin (N + 1) → ℝ} {pT : Th → Fin (N + 1) → ℝ}
    {nsp : Fin (N + 1) → Node → ℝ} {f : Fin (N + 1) → Node → Node → ℝ}
    (idx : Fin M → Fin (K + 1) → Fin (N + 1)) (hInj : ∀ m, Function.Injective (idx m))
    (hSucc : ∀ m (j : Fin K), (idx m j.succ).val = (idx m j.castSucc).val + 1)
    (hpB : ∀ m, IsRmpNwBlockFeasible (Finset.image (idx m) Finset.univ)
      busW busT pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn pW pT nsp f)
    {mcB : Fin (K + 1) → Node → ℝ} {muUpB muDnB : Th → Fin K → ℝ}
    {nuLoWB nuHiWB : W → Fin (K + 1) → ℝ} {nuLoTB nuHiTB : Th → Fin (K + 1) → ℝ}
    {lamOutB lamInB : Fin (K + 1) → Node → ℝ}
    (hdB : IsRmpNwDualFeasible busW busT vcW vcT vcNsp cN mcB muUpB muDnB nuLoWB nuHiWB
      nuLoTB nuHiTB lamOutB lamInB)
    (hcsB : (∀ m l i, (vcNsp - mcB l i) * nsp (idx m l) i = 0) ∧
      (∀ m l i j, (cN + lamOutB l i + lamInB l j - (mcB l j - mcB l i)) *
        f (idx m l) i j = 0) ∧
      (∀ m w l, nuLoWB w l * (pW w (idx m l) - pMinW w) = 0) ∧
      (∀ m w l, nuHiWB w l * (pMaxW w (idx m l) - pW w (idx m l)) = 0) ∧
      (∀ m t l, nuLoTB t l * (pT t (idx m l) - pMinT t) = 0) ∧
      (∀ m t l, nuHiTB t l * (pMaxT t (idx m l) - pT t (idx m l)) = 0) ∧
      (∀ m t j, muUpB t j * (ru t - (pT t (idx m j.succ) - pT t (idx m j.castSucc))) = 0) ∧
      (∀ m t j, muDnB t j * (rd t - (pT t (idx m j.castSucc) - pT t (idx m j.succ))) = 0) ∧
      (∀ m l i, lamOutB l i * (fMaxOut i - ∑ j, f (idx m l) i j) = 0) ∧
      (∀ m l i, lamInB l i * (fMaxIn i - ∑ j, f (idx m l) j i) = 0)) :
    let D_avg : Fin (K + 1) → Node → ℝ := fun l i ↦ (∑ m : Fin M, D (idx m l) i) / M
    let pMaxW_avg : W → Fin (K + 1) → ℝ := fun w l ↦ (∑ m : Fin M, pMaxW w (idx m l)) / M
    let pMaxT_avg : Th → Fin (K + 1) → ℝ := fun t l ↦ (∑ m : Fin M, pMaxT t (idx m l)) / M
    let pW_avg : W → Fin (K + 1) → ℝ := fun w l ↦ (∑ m : Fin M, pW w (idx m l)) / M
    let pT_avg : Th → Fin (K + 1) → ℝ := fun t l ↦ (∑ m : Fin M, pT t (idx m l)) / M
    let nsp_avg : Fin (K + 1) → Node → ℝ := fun l i ↦ (∑ m : Fin M, nsp (idx m l) i) / M
    let f_avg : Fin (K + 1) → Node → Node → ℝ :=
      fun l i j ↦ (∑ m : Fin M, f (idx m l) i j) / M
    IsRmpNwFullOptimal busW busT vcW vcT vcNsp cN pMinW pMaxW_avg pMinT pMaxT_avg D_avg ru rd
      fMaxOut fMaxIn pW_avg pT_avg nsp_avg f_avg ∧
    (M : ℝ) * rmpNwFullObj vcW vcT vcNsp cN pW_avg pT_avg nsp_avg f_avg =
      ∑ m : Fin M, rmpNwBlockObj (Finset.image (idx m) Finset.univ)
        vcW vcT vcNsp cN pW pT nsp f := by
  intro D_avg pMaxW_avg pMaxT_avg pW_avg pT_avg nsp_avg f_avg
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMem (m l) : idx m l ∈ Finset.image (idx m) Finset.univ :=
    Finset.mem_image_of_mem _ (Finset.mem_univ l)
  have hTr (m) (j : Fin K) :
      ∃ tj : Fin N, tj.castSucc = idx m j.castSucc ∧ tj.succ = idx m j.succ :=
    ⟨⟨(idx m j.castSucc).val, by have := hSucc m j; have := (idx m j.succ).isLt; omega⟩,
      rfl, Fin.ext (by simp [hSucc m j])⟩
  have hpB' : ∀ m, _ := fun m ↦
    (isRmpNwBlockFeasible_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp (hpB m)
  have hpAvg : IsRmpNwFullFeasible busW busT pMinW pMaxW_avg pMinT pMaxT_avg D_avg ru rd
      fMaxOut fMaxIn pW_avg pT_avg nsp_avg f_avg := by
    rw [isRmpNwFullFeasible_iff]
    refine ⟨fun w l ↦ ⟨?_, ?_⟩, fun t l ↦ ⟨?_, ?_⟩, fun l i ↦ ?_, fun t j ↦ ?_,
      fun t j ↦ ?_, fun l i ↦ ?_, fun l i ↦ ?_, fun l i ↦ ?_, fun l i j ↦ ?_⟩
    · rw [le_div_iff₀ hMpos, show pMinW w * M = ∑ _m : Fin M, pMinW w by simp [mul_comm]]
      exact Finset.sum_le_sum fun m _ ↦ ((hpB' m).1 w (idx m l) (hMem m l)).1
    · exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun m _ ↦ ((hpB' m).1 w (idx m l) (hMem m l)).2) hMpos.le
    · rw [le_div_iff₀ hMpos, show pMinT t * M = ∑ _m : Fin M, pMinT t by simp [mul_comm]]
      exact Finset.sum_le_sum fun m _ ↦ ((hpB' m).2.1 t (idx m l) (hMem m l)).1
    · exact div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun m _ ↦ ((hpB' m).2.1 t (idx m l) (hMem m l)).2) hMpos.le
    · have hW : (∑ w with busW w = i, pW_avg w l) =
          (∑ m : Fin M, ∑ w with busW w = i, pW w (idx m l)) / M := by
        simp only [pW_avg, ← Finset.sum_div]; rw [Finset.sum_comm]
      have hT : (∑ t with busT t = i, pT_avg t l) =
          (∑ m : Fin M, ∑ t with busT t = i, pT t (idx m l)) / M := by
        simp only [pT_avg, ← Finset.sum_div]; rw [Finset.sum_comm]
      have hf1 : (∑ j, f_avg l j i) = (∑ m : Fin M, ∑ j, f (idx m l) j i) / M := by
        simp only [f_avg, ← Finset.sum_div]; rw [Finset.sum_comm]
      have hf2 : (∑ j, f_avg l i j) = (∑ m : Fin M, ∑ j, f (idx m l) i j) / M := by
        simp only [f_avg, ← Finset.sum_div]; rw [Finset.sum_comm]
      rw [hf1, hf2, hW, hT]; dsimp only [nsp_avg, D_avg]
      simp_rw [← sub_div, ← add_div]; congr 1
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ (hpB' m).2.2.1 (idx m l) (hMem m l) i
    · rw [← sub_div, div_le_iff₀ hMpos, ← Finset.sum_sub_distrib,
        show ru t * M = ∑ _m : Fin M, ru t by simp [mul_comm]]
      refine Finset.sum_le_sum fun m _ ↦ ?_; obtain ⟨tj, h1, h2⟩ := hTr m j
      simpa [h1, h2] using (hpB' m).2.2.2.1 t tj (h1 ▸ hMem m j.castSucc) (h2 ▸ hMem m j.succ)
    · rw [← sub_div, div_le_iff₀ hMpos, ← Finset.sum_sub_distrib,
        show rd t * M = ∑ _m : Fin M, rd t by simp [mul_comm]]
      refine Finset.sum_le_sum fun m _ ↦ ?_; obtain ⟨tj, h1, h2⟩ := hTr m j
      simpa [h1, h2] using (hpB' m).2.2.2.2.1 t tj (h1 ▸ hMem m j.castSucc) (h2 ▸ hMem m j.succ)
    · simp only [f_avg, ← Finset.sum_div, div_le_iff₀ hMpos]
      rw [Finset.sum_comm, show fMaxOut i * M = ∑ _m : Fin M, fMaxOut i by simp [mul_comm]]
      exact Finset.sum_le_sum fun m _ ↦ (hpB' m).2.2.2.2.2.1 (idx m l) (hMem m l) i
    · simp only [f_avg, ← Finset.sum_div, div_le_iff₀ hMpos]
      rw [Finset.sum_comm, show fMaxIn i * M = ∑ _m : Fin M, fMaxIn i by simp [mul_comm]]
      exact Finset.sum_le_sum fun m _ ↦ (hpB' m).2.2.2.2.2.2.1 (idx m l) (hMem m l) i
    · exact div_nonneg (Finset.sum_nonneg fun m _ ↦
        (hpB' m).2.2.2.2.2.2.2.1 (idx m l) (hMem m l) i) hMpos.le
    · exact div_nonneg (Finset.sum_nonneg fun m _ ↦
        (hpB' m).2.2.2.2.2.2.2.2 (idx m l) (hMem m l) i j) hMpos.le
  have hsub_avg (g : Fin M → ℝ) (c : ℝ) : (∑ m, g m) / M - c = (∑ m, (g m - c)) / M := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ c hMpos.ne']
  have hsub_right (g : Fin M → ℝ) (c : ℝ) : c - (∑ m, g m) / M = (∑ m, (c - g m)) / M := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ c hMpos.ne']
  have hdiff_avg (g h : Fin M → ℝ) (c : ℝ) :
      c - ((∑ m, g m) / M - (∑ m, h m) / M) = (∑ m, (c - (g m - h m))) / M := by
    rw [← sub_div, ← Finset.sum_sub_distrib, hsub_right]
  have hcsAvg : (∀ l i, (vcNsp - mcB l i) * nsp_avg l i = 0) ∧
      (∀ l i j, (cN + lamOutB l i + lamInB l j - (mcB l j - mcB l i)) * f_avg l i j = 0) ∧
      (∀ w l, nuLoWB w l * (pW_avg w l - pMinW w) = 0) ∧
      (∀ w l, nuHiWB w l * (pMaxW_avg w l - pW_avg w l) = 0) ∧
      (∀ t l, nuLoTB t l * (pT_avg t l - pMinT t) = 0) ∧
      (∀ t l, nuHiTB t l * (pMaxT_avg t l - pT_avg t l) = 0) ∧
      (∀ t (j : Fin K), muUpB t j * (ru t - (pT_avg t j.succ - pT_avg t j.castSucc)) = 0) ∧
      (∀ t (j : Fin K), muDnB t j * (rd t - (pT_avg t j.castSucc - pT_avg t j.succ)) = 0) ∧
      (∀ l i, lamOutB l i * (fMaxOut i - ∑ j, f_avg l i j) = 0) ∧
      (∀ l i, lamInB l i * (fMaxIn i - ∑ j, f_avg l j i) = 0) :=
    ⟨fun l i ↦ by simp only [nsp_avg, mul_div_assoc', Finset.mul_sum, hcsB.1,
        Finset.sum_const_zero, zero_div],
      fun l i j ↦ by simp only [f_avg, mul_div_assoc', Finset.mul_sum, hcsB.2.1,
        Finset.sum_const_zero, zero_div],
      fun w l ↦ by
        dsimp only [pW_avg]; rw [hsub_avg, mul_div_assoc', Finset.mul_sum]; simp [hcsB.2.2.1],
      fun w l ↦ by simp only [pMaxW_avg, pW_avg, ← sub_div, ← Finset.sum_sub_distrib,
        mul_div_assoc', Finset.mul_sum, hcsB.2.2.2.1, Finset.sum_const_zero, zero_div],
      fun t l ↦ by
        dsimp only [pT_avg]; rw [hsub_avg, mul_div_assoc', Finset.mul_sum]; simp [hcsB.2.2.2.2.1],
      fun t l ↦ by simp only [pMaxT_avg, pT_avg, ← sub_div, ← Finset.sum_sub_distrib,
        mul_div_assoc', Finset.mul_sum, hcsB.2.2.2.2.2.1, Finset.sum_const_zero, zero_div],
      fun t j ↦ by
        dsimp only [pT_avg]
        rw [hdiff_avg, mul_div_assoc', Finset.mul_sum]; simp [hcsB.2.2.2.2.2.2.1],
      fun t j ↦ by
        dsimp only [pT_avg]
        rw [hdiff_avg, mul_div_assoc', Finset.mul_sum]; simp [hcsB.2.2.2.2.2.2.2.1],
      fun l i ↦ by
        simp only [f_avg, ← Finset.sum_div]; rw [Finset.sum_comm, hsub_right, mul_div_assoc',
          Finset.mul_sum]
        simp [hcsB.2.2.2.2.2.2.2.2.1],
      fun l i ↦ by
        simp only [f_avg, ← Finset.sum_div]; rw [Finset.sum_comm, hsub_right, mul_div_assoc',
          Finset.mul_sum]
        simp [hcsB.2.2.2.2.2.2.2.2.2]⟩
  refine ⟨isRmpNwFullOptimal_of_complementary_slackness hpAvg hdB hcsAvg, ?_⟩
  have hblk (m) : rmpNwBlockObj (Finset.image (idx m) Finset.univ) vcW vcT vcNsp cN pW pT nsp f =
      (∑ w, ∑ l : Fin (K + 1), vcW w * pW w (idx m l)) +
      (∑ t, ∑ l : Fin (K + 1), vcT t * pT t (idx m l)) +
      (∑ l : Fin (K + 1), ∑ i, vcNsp * nsp (idx m l) i) +
      ∑ l : Fin (K + 1), ∑ i, ∑ j, cN * f (idx m l) j i := by
    simp only [rmpNwBlockObj_apply, Finset.sum_image (fun _ _ _ _ h ↦ hInj m h)]
  simp only [hblk, Finset.sum_add_distrib, rmpNwFullObj_apply, mul_add, pW_avg, pT_avg, nsp_avg,
    f_avg, Finset.mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · rw [Finset.sum_comm (f := fun m w ↦ ∑ l, vcW w * pW w (idx m l))]
    simp_rw [mul_left_comm (M : ℝ) (vcW _), mul_div_cancel₀ _ hMpos.ne', Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm
  · rw [Finset.sum_comm (f := fun m t ↦ ∑ l, vcT t * pT t (idx m l))]
    simp_rw [mul_left_comm (M : ℝ) (vcT _), mul_div_cancel₀ _ hMpos.ne', Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_comm
  · simp_rw [mul_left_comm (M : ℝ) vcNsp, mul_div_cancel₀ _ hMpos.ne', Finset.mul_sum]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  · simp_rw [mul_left_comm (M : ℝ) cN, mul_div_cancel₀ _ hMpos.ne', Finset.mul_sum]
    exact (Finset.sum_congr rfl fun _ _ ↦
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm).trans
      Finset.sum_comm

end RmpNwDecoupling

/-! ### 3. Concrete 4-Period, 3-Bus Congested Network and Ramping Benchmark -/

section ConcreteBenchmark

/-- Concrete 4-period, 3-bus network-and-ramping `(6)` instance with wind export congestion
(`fMaxOut 0 = 100`), active intra-block ramping (`muUp 0 = muUp 2 = 21`), and non-identical 2-hour
blocks `{0, 1}` and `{2, 3}`: `rmpNwFull_decouples_of_optimal` and
`rmpNwVariableLength_basisAgg_zero_error` certify block optimality (`8100 + 9560 = 17660`) and exact
zero-error 2-hour centroid aggregation (`2 * 8830 = 17660`). -/
theorem rmpNw_twoBlock_concrete_exact :
    let busW : Unit → Fin 3 := fun _ ↦ 0; let busT : Unit → Fin 3 := fun _ ↦ 1
    let vcW : Unit → ℝ := fun _ ↦ 3; let vcT : Unit → ℝ := fun _ ↦ 24
    let vcNsp : ℝ := 5000; let cN : ℝ := 1
    let pMinW : Unit → ℝ := fun _ ↦ 0; let pMaxW : Unit → Fin 4 → ℝ := fun _ ↦ ![80, 200, 90, 240]
    let pMinT : Unit → ℝ := fun _ ↦ 0; let pMaxT : Unit → Fin 4 → ℝ := fun _ _ ↦ 1000
    let D : Fin 4 → Fin 3 → ℝ :=
      fun k i ↦ if i = 2 then (![150, 300, 170, 330] : Fin 4 → ℝ) k else 0
    let ru : Unit → ℝ := fun _ ↦ 100; let rd : Unit → ℝ := fun _ ↦ 100
    let fMaxOut : Fin 3 → ℝ := ![100, 1000, 1000]; let fMaxIn : Fin 3 → ℝ := ![1000, 1000, 1000]
    let pW : Unit → Fin 4 → ℝ := fun _ ↦ ![50, 100, 40, 100]
    let pT : Unit → Fin 4 → ℝ := fun _ ↦ ![100, 200, 130, 230]
    let nsp : Fin 4 → Fin 3 → ℝ := fun _ _ ↦ 0
    let f : Fin 4 → Fin 3 → Fin 3 → ℝ := fun k i j ↦
      if i = 0 ∧ j = 2 then pW () k else if i = 1 ∧ j = 2 then pT () k else 0
    let idx : Fin 2 → Fin 2 → Fin 4 := fun m l ↦ if m = 0 then l.castAdd 2 else l.natAdd 2
    let D_avg : Fin 2 → Fin 3 → ℝ := fun l i ↦ (∑ m : Fin 2, D (idx m l) i) / 2
    let pMaxW_avg : Unit → Fin 2 → ℝ := fun w l ↦ (∑ m : Fin 2, pMaxW w (idx m l)) / 2
    let pMaxT_avg : Unit → Fin 2 → ℝ := fun t l ↦ (∑ m : Fin 2, pMaxT t (idx m l)) / 2
    let pW_avg : Unit → Fin 2 → ℝ := fun w l ↦ (∑ m : Fin 2, pW w (idx m l)) / 2
    let pT_avg : Unit → Fin 2 → ℝ := fun t l ↦ (∑ m : Fin 2, pT t (idx m l)) / 2
    let nsp_avg : Fin 2 → Fin 3 → ℝ := fun l i ↦ (∑ m : Fin 2, nsp (idx m l) i) / 2
    let f_avg : Fin 2 → Fin 3 → Fin 3 → ℝ := fun l i j ↦ (∑ m : Fin 2, f (idx m l) i j) / 2
    ∃ P : Finpartition (Finset.univ : Finset (Fin 4)),
      P.parts = {({0, 1} : Finset (Fin 4)), ({2, 3} : Finset (Fin 4))} ∧
      IsRmpNwFullOptimal busW busT vcW vcT vcNsp cN pMinW pMaxW pMinT pMaxT D ru rd
        fMaxOut fMaxIn pW pT nsp f ∧
      (∀ s ∈ P.parts, IsRmpNwBlockOptimal s busW busT vcW vcT vcNsp cN pMinW pMaxW pMinT pMaxT D
        ru rd fMaxOut fMaxIn pW pT nsp f) ∧
      IsRmpNwFullOptimal busW busT vcW vcT vcNsp cN pMinW pMaxW_avg pMinT pMaxT_avg D_avg ru rd
        fMaxOut fMaxIn pW_avg pT_avg nsp_avg f_avg ∧
      rmpNwFullObj vcW vcT vcNsp cN pW pT nsp f = 17660 ∧
      2 * rmpNwFullObj vcW vcT vcNsp cN pW_avg pT_avg nsp_avg f_avg =
        rmpNwFullObj vcW vcT vcNsp cN pW pT nsp f := by
  intro busW busT vcW vcT vcNsp cN pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn
    pW pT nsp f idx D_avg pMaxW_avg pMaxT_avg pW_avg pT_avg nsp_avg f_avg
  let b0 : Finset (Fin 4) := {0, 1}; let b1 : Finset (Fin 4) := {2, 3}
  have hDisj : ({b0, b1} : Finset (Finset (Fin 4))).SupIndep id :=
    Finset.supIndep_iff_pairwiseDisjoint.mpr fun a ha b hb hab ↦ Finset.disjoint_left.mpr (by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl hab | exact by decide)
  let P : Finpartition (Finset.univ : Finset (Fin 4)) := ⟨{b0, b1}, hDisj, by decide, by decide⟩
  let mc0 : Fin 3 → ℝ := ![3, 3, 4]; let mc1 : Fin 3 → ℝ := ![3, 45, 46]
  let mc : Fin 4 → Fin 3 → ℝ := ![mc0, mc1, mc0, mc1]
  let muUp : Unit → Fin 3 → ℝ := fun _ ↦ ![21, 0, 21]; let muDn : Unit → Fin 3 → ℝ := fun _ _ ↦ 0
  let z4 : Unit → Fin 4 → ℝ := fun _ _ ↦ 0
  let lo0 : Fin 3 → ℝ := ![0, 0, 0]; let lo1 : Fin 3 → ℝ := ![42, 0, 0]
  let lamOut : Fin 4 → Fin 3 → ℝ := ![lo0, lo1, lo0, lo1]
  let lamIn : Fin 4 → Fin 3 → ℝ := fun _ _ ↦ 0
  have hf_out (k : Fin 4) (i : Fin 3) : (∑ j : Fin 3, f k i j) =
      if i = 0 then pW () k else if i = 1 then pT () k else 0 := by
    fin_cases i <;> simp [f]
  have hf_in (k : Fin 4) (i : Fin 3) :
      (∑ j : Fin 3, f k j i) = if i = 2 then pW () k + pT () k else 0 := by
    fin_cases i <;> simp [f, Fin.sum_univ_three]
  have hp : IsRmpNwFullFeasible busW busT pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn
      pW pT nsp f := by
    rw [isRmpNwFullFeasible_iff]
    refine ⟨fun _ k ↦ by fin_cases k <;> norm_num [pMinW, pMaxW, pW],
      fun _ k ↦ by fin_cases k <;> norm_num [pMinT, pMaxT, pT],
      fun k i ↦ by rw [hf_in, hf_out]; fin_cases k <;> fin_cases i <;>
        norm_num [nsp, pW, pT, D, busW, busT],
      fun _ j ↦ by fin_cases j <;> norm_num [pT, ru],
      fun _ j ↦ by fin_cases j <;> norm_num [pT, rd],
      fun k i ↦ by rw [hf_out]; fin_cases k <;> fin_cases i <;> norm_num [pW, pT, fMaxOut],
      fun k i ↦ by rw [hf_in]; fin_cases k <;> fin_cases i <;> norm_num [pW, pT, fMaxIn],
      fun _ _ ↦ le_rfl, fun k i j ↦ by
        dsimp only [f]; split_ifs
        · fin_cases k <;> norm_num [pW]
        · fin_cases k <;> norm_num [pT]
        · exact le_rfl⟩
  have hmc0_nsp (i : Fin 3) : mc0 i ≤ vcNsp := by fin_cases i <;> norm_num [mc0, vcNsp]
  have hmc1_nsp (i : Fin 3) : mc1 i ≤ vcNsp := by fin_cases i <;> norm_num [mc1, vcNsp]
  have hmc0_flow (i j : Fin 3) : mc0 j - mc0 i ≤ cN + lo0 i + 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [mc0, cN, lo0]
  have hmc1_flow (i j : Fin 3) : mc1 j - mc1 i ≤ cN + lo1 i + 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [mc1, cN, lo1]
  have hcs_flow0 (k : Fin 4) (i j : Fin 3) :
      (cN + lo0 i + 0 - (mc0 j - mc0 i)) * f k i j = 0 := by
    dsimp only [f]; split_ifs with h02 h12
    · rw [h02.1, h02.2]; norm_num [cN, lo0, mc0]
    · rw [h12.1, h12.2]; norm_num [cN, lo0, mc0]
    · exact mul_zero _
  have hcs_flow1 (k : Fin 4) (i j : Fin 3) :
      (cN + lo1 i + 0 - (mc1 j - mc1 i)) * f k i j = 0 := by
    dsimp only [f]; split_ifs with h02 h12
    · rw [h02.1, h02.2]; norm_num [cN, lo1, mc1]
    · rw [h12.1, h12.2]; norm_num [cN, lo1, mc1]
    · exact mul_zero _
  have hd : IsRmpNwDualFeasible busW busT vcW vcT vcNsp cN mc muUp muDn z4 z4 z4 z4
      lamOut lamIn := by
    rw [isRmpNwDualFeasible_iff]
    refine ⟨fun k i ↦ by fin_cases k <;> first | exact hmc0_nsp i | exact hmc1_nsp i,
      fun k i j ↦ by fin_cases k <;> first | exact hmc0_flow i j | exact hmc1_flow i j,
      fun _ k ↦ by fin_cases k <;> norm_num [mc, mc0, mc1, busW, vcW, z4],
      fun _ k ↦ by fin_cases k <;>
        norm_num [mc, mc0, mc1, busT, vcT, muUp, muDn, z4, rmpInDual_def, rmpOutDual_def],
      fun _ j ↦ by fin_cases j <;> norm_num [muUp], fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun k i ↦ by fin_cases k <;> fin_cases i <;> norm_num [lamOut, lo0, lo1], fun _ _ ↦ le_rfl⟩
  have hcs : (∀ k i, (vcNsp - mc k i) * nsp k i = 0) ∧
      (∀ k i j, (cN + lamOut k i + lamIn k j - (mc k j - mc k i)) * f k i j = 0) ∧
      (∀ w k, z4 w k * (pW w k - pMinW w) = 0) ∧ (∀ w k, z4 w k * (pMaxW w k - pW w k) = 0) ∧
      (∀ t k, z4 t k * (pT t k - pMinT t) = 0) ∧ (∀ t k, z4 t k * (pMaxT t k - pT t k) = 0) ∧
      (∀ t (j : Fin 3), muUp t j * (ru t - (pT t j.succ - pT t j.castSucc)) = 0) ∧
      (∀ t (j : Fin 3), muDn t j * (rd t - (pT t j.castSucc - pT t j.succ)) = 0) ∧
      (∀ k i, lamOut k i * (fMaxOut i - ∑ j, f k i j) = 0) ∧
      (∀ k i, lamIn k i * (fMaxIn i - ∑ j, f k j i) = 0) :=
    ⟨fun _ _ ↦ mul_zero _,
      fun k i j ↦ by fin_cases k <;> first | exact hcs_flow0 _ i j | exact hcs_flow1 _ i j,
      fun _ _ ↦ zero_mul _, fun _ _ ↦ zero_mul _, fun _ _ ↦ zero_mul _, fun _ _ ↦ zero_mul _,
      fun _ j ↦ by fin_cases j <;> norm_num [muUp, ru, pT], fun _ _ ↦ zero_mul _,
      fun k i ↦ by rw [hf_out]; fin_cases k <;> fin_cases i <;>
        norm_num [lamOut, lo0, lo1, fMaxOut, pW], fun _ _ ↦ zero_mul _⟩
  have hpOpt := isRmpNwFullOptimal_of_complementary_slackness hp hd hcs
  have hdOpt := isRmpNwDualOptimal_of_complementary_slackness hp hd hcs
  have hdec := rmpNwFull_decouples_of_optimal P hpOpt hdOpt fun _ j hj ↦ by
    fin_cases j
    · exact False.elim (hj b0 (by simp [P]) (by simp [b0]))
    · exact ⟨rfl, rfl⟩
    · exact False.elim (hj b1 (by simp [P]) (by simp [b1]))
  let mcB : Fin 2 → Fin 3 → ℝ := ![mc0, mc1]
  let muUpB : Unit → Fin 1 → ℝ := fun _ ↦ ![21]; let muDnB : Unit → Fin 1 → ℝ := fun _ _ ↦ 0
  let z2 : Unit → Fin 2 → ℝ := fun _ _ ↦ 0
  let lamOutB : Fin 2 → Fin 3 → ℝ := ![lo0, lo1]; let lamInB : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 0
  have hdB : IsRmpNwDualFeasible busW busT vcW vcT vcNsp cN mcB muUpB muDnB z2 z2 z2 z2
      lamOutB lamInB := by
    rw [isRmpNwDualFeasible_iff]
    refine ⟨fun l i ↦ by fin_cases l <;> first | exact hmc0_nsp i | exact hmc1_nsp i,
      fun l i j ↦ by fin_cases l <;> first | exact hmc0_flow i j | exact hmc1_flow i j,
      fun _ l ↦ by fin_cases l <;> norm_num [mcB, mc0, mc1, busW, vcW, z2],
      fun _ l ↦ by fin_cases l <;>
        norm_num [mcB, mc0, mc1, busT, vcT, muUpB, muDnB, z2, rmpInDual_def, rmpOutDual_def],
      fun _ j ↦ by fin_cases j; norm_num [muUpB], fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun l i ↦ by fin_cases l <;> fin_cases i <;> norm_num [lamOutB, lo0, lo1], fun _ _ ↦ le_rfl⟩
  have h0 : Finset.image (idx (0 : Fin 2)) Finset.univ = b0 := by ext x; fin_cases x <;> decide
  have h1 : Finset.image (idx (1 : Fin 2)) Finset.univ = b1 := by ext x; fin_cases x <;> decide
  have hpB : ∀ m : Fin 2, IsRmpNwBlockFeasible (Finset.image (idx m) Finset.univ)
      busW busT pMinW pMaxW pMinT pMaxT D ru rd fMaxOut fMaxIn pW pT nsp f := by
    intro m; fin_cases m
    · change IsRmpNwBlockFeasible (Finset.image (idx 0) Finset.univ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rw [h0]; exact ((isRmpNwBlockOptimal_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
        (hdec.1 b0 (by simp [P]))).1
    · change IsRmpNwBlockFeasible (Finset.image (idx 1) Finset.univ) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      rw [h1]; exact ((isRmpNwBlockOptimal_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
        (hdec.1 b1 (by simp [P]))).1
  have hcsB : (∀ m l i, (vcNsp - mcB l i) * nsp (idx m l) i = 0) ∧
      (∀ m l i j, (cN + lamOutB l i + lamInB l j - (mcB l j - mcB l i)) *
        f (idx m l) i j = 0) ∧
      (∀ m w l, z2 w l * (pW w (idx m l) - pMinW w) = 0) ∧
      (∀ m w l, z2 w l * (pMaxW w (idx m l) - pW w (idx m l)) = 0) ∧
      (∀ m t l, z2 t l * (pT t (idx m l) - pMinT t) = 0) ∧
      (∀ m t l, z2 t l * (pMaxT t (idx m l) - pT t (idx m l)) = 0) ∧
      (∀ m t j, muUpB t j * (ru t - (pT t (idx m j.succ) - pT t (idx m j.castSucc))) = 0) ∧
      (∀ m t j, muDnB t j * (rd t - (pT t (idx m j.castSucc) - pT t (idx m j.succ))) = 0) ∧
      (∀ m l i, lamOutB l i * (fMaxOut i - ∑ j, f (idx m l) i j) = 0) ∧
      (∀ m l i, lamInB l i * (fMaxIn i - ∑ j, f (idx m l) j i) = 0) :=
    ⟨fun _ _ _ ↦ mul_zero _,
      fun m l i j ↦ by
        fin_cases l <;> first | exact hcs_flow0 (idx m 0) i j | exact hcs_flow1 (idx m 1) i j,
      fun _ _ _ ↦ zero_mul _, fun _ _ _ ↦ zero_mul _, fun _ _ _ ↦ zero_mul _,
      fun _ _ _ ↦ zero_mul _,
      fun m _ j ↦ by fin_cases m <;> fin_cases j <;> norm_num [muUpB, ru, idx, pT],
      fun _ _ _ ↦ zero_mul _,
      fun m l i ↦ by rw [hf_out]; fin_cases m <;> fin_cases l <;> fin_cases i <;>
        norm_num [lamOutB, lo0, lo1, fMaxOut, idx, pW], fun _ _ _ ↦ zero_mul _⟩
  have hagg := rmpNwVariableLength_basisAgg_zero_error (M := 2) Nat.zero_lt_two idx
    (by decide) (by decide) hpB hdB hcsB
  have hsumB : (∑ m : Fin 2, rmpNwBlockObj (Finset.image (idx m) Finset.univ)
      vcW vcT vcNsp cN pW pT nsp f) = rmpNwFullObj vcW vcT vcNsp cN pW pT nsp f := by
    have hne : b0 ≠ b1 := by decide
    rw [hdec.2, Fin.sum_univ_two, h0, h1, show P.parts = {b0, b1} from rfl, Finset.sum_pair hne]
  have hval : rmpNwFullObj vcW vcT vcNsp cN pW pT nsp f = 17660 := by
    simp only [rmpNwFullObj_apply, vcW, vcT, vcNsp, cN, pW, pT, nsp, f, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, Fin.sum_univ_succ, Fin.default_eq_zero,
      Fin.isValue]
    norm_num
  exact ⟨P, rfl, hpOpt, hdec.1, hagg.1, hval, hagg.2.trans hsumB⟩

end ConcreteBenchmark

end Papers.arxiv_2310_19369
