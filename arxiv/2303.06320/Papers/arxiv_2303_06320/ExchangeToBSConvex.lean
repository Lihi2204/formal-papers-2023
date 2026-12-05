module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuni Iwamasa, "Characterizations of the set
   of integer points in an integral bisubmodular polyhedron", arXiv:2303.06320 (v1),
   https://arxiv.org/abs/2303.06320v1. Original paper copyright (c) 2023 Yuni Iwamasa, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2303_06320.BSConvexToTangentCone
public import Papers.arxiv_2303_06320.ExchangeCycle
public import Papers.arxiv_2303_06320.JumpSystemPolyhedron

import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Order.Compact

/-!
# From `(Δ-EXC)` to BS-Convexity and Main Characterization Theorem

Formalization of the `(b) ⇒ (a)` direction (Section 3.1) and Theorem 3 from Yuni Iwamasa,
*Characterizations of the set of integer points in an integral bisubmodular polyhedron*
(`arXiv:2303.06320v1`, Sections 2 and 3):

1. **Hole-freeness of `(Δ-EXC)` sets (`HasDeltaExchange.isHoleFree`)**: for `p^* ∈ conv(B) ∩ ℤ^V`,
   box-truncate `B` via `HasDeltaExchange.inter_box` to a finite `(Δ-EXC)` set containing `p^*`,
   minimize `θ(λ) = ∑_{p ∈ B'} λ_p ‖p^* - p‖₁` over the compact simplex `C` of convex
   representations of `p^*`, and derive a contradiction by strong induction on `‖r - q‖₁` using
   `HasDeltaExchange.exists_zero_sum_steps` and a half-step update preserving `λ'_q > 0` and
   `λ'_{r + β₁} > 0`.
2. **Theorem 3**: for every nonempty `B ⊆ V → ℤ`,
   `IsBSConvexSet B`, `HasDeltaExchange B`, and `HasBSExchange B` are equivalent
   (`characterization_tfae` and pairwise `iff` corollaries, together with the hole-free jump-system
   characterizations `isBSConvexSet_iff_isJumpSystem_and_isHoleFree` and
   `isBSConvexSet_iff_isJumpSystem_of_isHoleFree`).

## Main declarations

- `Papers.arxiv_2303_06320.HasDeltaExchange.isHoleFree`,
  `Papers.arxiv_2303_06320.HasDeltaExchange.isBSConvexSet`.
- `Papers.arxiv_2303_06320.characterization_tfae`,
  `Papers.arxiv_2303_06320.isBSConvexSet_iff_hasDeltaExchange`,
  `Papers.arxiv_2303_06320.isBSConvexSet_iff_hasBSExchange`,
  `Papers.arxiv_2303_06320.hasDeltaExchange_iff_hasBSExchange`,
  `Papers.arxiv_2303_06320.isBSConvexSet_iff_isJumpSystem_and_isHoleFree`,
  `Papers.arxiv_2303_06320.isBSConvexSet_iff_isJumpSystem_of_isHoleFree`.

## Source correspondence

- `arXiv:2303.06320v1`, Section 3.1 (`\label{subsec:b=>a}`, lines 392–546):
  `Papers.arxiv_2303_06320.HasDeltaExchange.isHoleFree`,
  `Papers.arxiv_2303_06320.HasDeltaExchange.isBSConvexSet`.
- `arXiv:2303.06320v1`, Section 3 (`\label{thm:characterization}`, lines 371–387) and Section 2
  (lines 330–331):
  `Papers.arxiv_2303_06320.characterization_tfae`,
  `Papers.arxiv_2303_06320.isBSConvexSet_iff_hasDeltaExchange`,
  `Papers.arxiv_2303_06320.isBSConvexSet_iff_hasBSExchange`,
  `Papers.arxiv_2303_06320.hasDeltaExchange_iff_hasBSExchange`,
  `Papers.arxiv_2303_06320.isBSConvexSet_iff_isJumpSystem_and_isHoleFree`,
  `Papers.arxiv_2303_06320.isBSConvexSet_iff_isJumpSystem_of_isHoleFree`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_06320

open Combinatorics

section ExchangeToBSConvex

variable {V : Type*} [Fintype V]

private lemma sum_l1DistInt_step_diff {pStar q r : V → ℤ} {k : ℕ} {α : Fin k → (V → ℤ)}
    (hα : ∀ i : Fin k, α i ∈ dirStepSet q r) :
    ∑ i : Fin k, (l1DistInt pStar (q + α i) : ℤ) - (k : ℤ) * (l1DistInt pStar q : ℤ) =
      ∑ u : V, ∑ i : Fin k,
        (if pStar u ≤ q u ∧ q u < r u ∨ r u < q u ∧ q u ≤ pStar u
         then ((α i u).natAbs : ℤ) else -((α i u).natAbs : ℤ)) := by
  have hstep : ∀ (i : Fin k) (u : V),
      ((pStar u - (q + α i) u).natAbs : ℤ) - ((pStar u - q u).natAbs : ℤ) =
        (if pStar u ≤ q u ∧ q u < r u ∨ r u < q u ∧ q u ≤ pStar u
         then ((α i u).natAbs : ℤ) else -((α i u).natAbs : ℤ)) := fun i u ↦ by
    have hroot := (mem_rootStepSet_iff.mp (hα i).1).1 u
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hroot
    have hdir := (mem_dirStepSet_iff_forall_support.mp (hα i)).2 u
    rcases hroot with h | h | h
    · have hqu : r u < q u := by have h1 := hdir (by simp [h]); rw [h] at h1; omega
      rw [Pi.add_apply, h]; split_ifs <;> omega
    · rw [Pi.add_apply, h]; split_ifs <;> simp
    · have hqu : q u < r u := by have h1 := hdir (by simp [h]); rw [h, one_mul] at h1; omega
      rw [Pi.add_apply, h]; split_ifs <;> omega
  have hdist_sub : ∑ i : Fin k, (l1DistInt pStar (q + α i) : ℤ) -
      (k : ℤ) * (l1DistInt pStar q : ℤ) =
      ∑ i : Fin k, ∑ u : V,
        (((pStar u - (q + α i) u).natAbs : ℤ) - ((pStar u - q u).natAbs : ℤ)) := by
    have hk : (k : ℤ) * (l1DistInt pStar q : ℤ) = ∑ _i : Fin k, (l1DistInt pStar q : ℤ) := by
      simp [Finset.sum_const]
    rw [hk, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [l1DistInt_def, l1NormInt_def, Pi.sub_apply, Nat.cast_sum, Finset.sum_sub_distrib]
  calc ∑ i : Fin k, (l1DistInt pStar (q + α i) : ℤ) - (k : ℤ) * (l1DistInt pStar q : ℤ)
      = ∑ i : Fin k, ∑ u : V,
          (((pStar u - (q + α i) u).natAbs : ℤ) - ((pStar u - q u).natAbs : ℤ)) := hdist_sub
    _ = ∑ u : V, ∑ i : Fin k,
          (((pStar u - (q + α i) u).natAbs : ℤ) - ((pStar u - q u).natAbs : ℤ)) :=
        Finset.sum_comm
    _ = ∑ u : V, ∑ i : Fin k,
          (if pStar u ≤ q u ∧ q u < r u ∨ r u < q u ∧ q u ≤ pStar u
           then ((α i u).natAbs : ℤ) else -((α i u).natAbs : ℤ)) :=
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i _ ↦ hstep i u

private lemma delta_eval_eq {B E : Type*} [Fintype B] [DecidableEq B]
    [AddCommGroup E] [Module ℝ E] {k l : ℕ}
    (q r : B) (qStep : Fin k → B) (rStep : Fin l → B) (eps : ℝ) (g : B → E) :
    ∑ p : B,
        ((∑ i : Fin k, if p = qStep i then eps else 0) +
          (∑ j : Fin l, if p = rStep j then eps else 0) -
          (if p = q then (k : ℝ) * eps else 0) -
          (if p = r then (l : ℝ) * eps else 0)) • g p =
      eps • ((∑ i : Fin k, g (qStep i) - (k : ℝ) • g q) +
        (∑ j : Fin l, g (rStep j) - (l : ℝ) • g r)) := by
  classical
  have h1 : ∀ i : Fin k, ∑ p : B, (if p = qStep i then eps else 0) • g p =
      eps • g (qStep i) := fun i ↦ by
    rw [Finset.sum_eq_single (qStep i)
      (fun p _ hp ↦ by simp [hp]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  have h2 : ∀ j : Fin l, ∑ p : B, (if p = rStep j then eps else 0) • g p =
      eps • g (rStep j) := fun j ↦ by
    rw [Finset.sum_eq_single (rStep j)
      (fun p _ hp ↦ by simp [hp]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  have hq_term : ∑ p : B, (if p = q then (k : ℝ) * eps else 0) • g p =
      eps • ((k : ℝ) • g q) := by
    rw [Finset.sum_eq_single q
      (fun p _ hp ↦ by simp [hp]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [mul_comm, mul_smul]
  have hr_term : ∑ p : B, (if p = r then (l : ℝ) * eps else 0) • g p =
      eps • ((l : ℝ) • g r) := by
    rw [Finset.sum_eq_single r
      (fun p _ hp ↦ by simp [hp]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [mul_comm, mul_smul]
  simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hq_term, hr_term]
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun p : B ↦ fun j : Fin l ↦ _)]
  have h1_sum : (∑ i : Fin k, ∑ p : B, (if p = qStep i then eps else 0) • g p) =
      eps • ∑ i : Fin k, g (qStep i) := by simp_rw [h1, ← Finset.smul_sum]
  have h2_sum : (∑ j : Fin l, ∑ p : B, (if p = rStep j then eps else 0) • g p) =
      eps • ∑ j : Fin l, g (rStep j) := by simp_rw [h2, ← Finset.smul_sum]
  rw [h1_sum, h2_sum, ← smul_add, ← smul_sub, ← smul_sub]
  congr 1
  abel

private lemma isHoleFree_of_finite_hasDeltaExchange {B : Set (V → ℤ)}
    (hB : HasDeltaExchange B) (hfin : B.Finite) : IsHoleFree B := by
  classical
  rw [isHoleFree_iff_forall_mem_convexHull]
  intro pStar hpStar
  by_contra hpStar_not
  have hBne : B.Nonempty := by
    by_contra hBempty
    rw [Set.not_nonempty_iff_eq_empty] at hBempty
    simp [hBempty] at hpStar
  let Bf : Finset (V → ℤ) := hfin.toFinset
  let Bfℝ : Finset (V → ℝ) := Bf.image (Pi.intCastAddMonoidHom V)
  have hconv_eq :
      convexHull ℝ (Pi.intCastAddMonoidHom V '' B) = convexHull ℝ (Bfℝ : Set (V → ℝ)) := by
    congr 1
    ext x
    simp [Bfℝ, Bf]
  rw [hconv_eq, Finset.mem_convexHull'] at hpStar
  obtain ⟨w0, hw0_nonneg, hw0_sum, hw0_comb⟩ := hpStar
  have hinj : Function.Injective (Pi.intCastAddMonoidHom V) :=
    fun _ _ h ↦ funext fun u ↦ Int.cast_injective (congrFun h u)
  let lam0 : B → ℝ := fun p ↦ w0 (Pi.intCastAddMonoidHom V p.1)
  let _ : Fintype B := hfin.fintype
  have hlam0_nonneg : ∀ p : B, 0 ≤ lam0 p := fun p ↦
    hw0_nonneg (Pi.intCastAddMonoidHom V p.1)
      (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr p.2))
  have hlam0_sum : ∑ p : B, lam0 p = 1 := by
    have hsum_img : ∑ x ∈ Bfℝ, w0 x = ∑ p ∈ Bf, w0 (Pi.intCastAddMonoidHom V p) :=
      Finset.sum_image fun a _ b _ h ↦ hinj h
    have hsum_sub : ∑ p ∈ Bf, w0 (Pi.intCastAddMonoidHom V p) = ∑ p : B, lam0 p := by
      rw [← Finset.sum_coe_sort Bf]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ hfin.mem_toFinset) _ _ fun _ ↦
        rfl
    rw [← hsum_sub, ← hsum_img, hw0_sum]
  have hlam0_comb : ∑ p : B, lam0 p • Pi.intCastAddMonoidHom V p.1 =
      Pi.intCastAddMonoidHom V pStar := by
    have hsum_img : ∑ x ∈ Bfℝ, w0 x • x =
        ∑ p ∈ Bf, w0 (Pi.intCastAddMonoidHom V p) • Pi.intCastAddMonoidHom V p :=
      Finset.sum_image fun a _ b _ h ↦ hinj h
    have hsum_sub : ∑ p ∈ Bf, w0 (Pi.intCastAddMonoidHom V p) • Pi.intCastAddMonoidHom V p =
        ∑ p : B, lam0 p • Pi.intCastAddMonoidHom V p.1 := by
      rw [← Finset.sum_coe_sort Bf]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ hfin.mem_toFinset) _ _ fun _ ↦
        rfl
    rw [← hsum_sub, ← hsum_img, hw0_comb]
  let C : Set (B → ℝ) := {lam | (∀ p : B, 0 ≤ lam p) ∧ ∑ p : B, lam p = 1 ∧
    ∑ p : B, lam p • Pi.intCastAddMonoidHom V p.1 = Pi.intCastAddMonoidHom V pStar}
  have hC_ne : C.Nonempty := ⟨lam0, hlam0_nonneg, hlam0_sum, hlam0_comb⟩
  have hC_closed : IsClosed C := by
    have hC_eq : C = (⋂ p : B, {lam : B → ℝ | 0 ≤ lam p}) ∩
        {lam : B → ℝ | ∑ p : B, lam p = 1} ∩
        {lam : B → ℝ | ∑ p : B, lam p • Pi.intCastAddMonoidHom V p.1 =
          Pi.intCastAddMonoidHom V pStar} := by
      ext lam
      simp only [C, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_assoc]
    rw [hC_eq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p)
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  have hC_sub_Icc : C ⊆ Set.Icc (0 : B → ℝ) (fun _ ↦ 1) := by
    intro lam hlam
    refine ⟨fun p ↦ hlam.1 p, fun p ↦ ?_⟩
    calc lam p ≤ ∑ q : B, lam q :=
        Finset.single_le_sum (fun q _ ↦ hlam.1 q) (Finset.mem_univ p)
      _ = 1 := hlam.2.1
  have hC_compact : IsCompact C := IsCompact.of_isClosed_subset isCompact_Icc hC_closed hC_sub_Icc
  let theta : (B → ℝ) → ℝ := fun lam ↦ ∑ p : B, lam p * (l1DistInt pStar p.1 : ℝ)
  have htheta_cont : Continuous theta := by fun_prop
  obtain ⟨lamStar, hlamStar_C, hlamStar_min⟩ :=
    hC_compact.exists_isMinOn hC_ne htheta_cont.continuousOn
  have htheta_pos : 0 < theta lamStar := by
    have hnonneg : 0 ≤ theta lamStar := Finset.sum_nonneg fun p _ ↦
      mul_nonneg (hlamStar_C.1 p) (Nat.cast_nonneg _)
    refine lt_of_le_of_ne hnonneg (Ne.symm fun heq0 ↦ ?_)
    have hex_p : ∃ p : B, 0 < lamStar p := by
      by_contra hnone
      push Not at hnone
      have hsum0 : ∑ p : B, lamStar p = 0 :=
        Finset.sum_eq_zero fun p _ ↦ le_antisymm (hnone p) (hlamStar_C.1 p)
      linarith [hlamStar_C.2.1]
    obtain ⟨p, hp_pos⟩ := hex_p
    have hterm0 : lamStar p * (l1DistInt pStar p.1 : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
        mul_nonneg (hlamStar_C.1 q) (Nat.cast_nonneg _)).mp heq0 p (Finset.mem_univ p)
    have hdist0 : (l1DistInt pStar p.1 : ℝ) = 0 := (mul_eq_zero.mp hterm0).resolve_left hp_pos.ne'
    have hdist_nat : l1DistInt pStar p.1 = 0 := by exact_mod_cast hdist0
    have hp_eq : pStar = p.1 := l1DistInt_eq_zero_iff.mp hdist_nat
    exact hpStar_not (hp_eq ▸ p.2)
  have hex_pair_coord : ∃ (q r : B) (u' : V),
      0 < lamStar q ∧ 0 < lamStar r ∧ q.1 u' < pStar u' ∧ pStar u' < r.1 u' := by
    have hne_all : ∃ p : B, 0 < lamStar p ∧ p.1 ≠ pStar := by
      by_contra hnone
      push Not at hnone
      have hsum0 : ∑ p : B, lamStar p * (l1DistInt pStar p.1 : ℝ) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by
          rcases eq_or_lt_of_le (hlamStar_C.1 p) with hp0 | hp_pos
          · rw [← hp0, zero_mul]
          · have heq := hnone p hp_pos
            rw [heq, l1DistInt_self, Nat.cast_zero, mul_zero]
      linarith
    obtain ⟨q₀, hq₀_pos, hq₀_ne⟩ := hne_all
    have hex_u : ∃ u' : V, q₀.1 u' ≠ pStar u' := by
      by_contra hnone; push Not at hnone; exact hq₀_ne (funext hnone)
    obtain ⟨u', hu'⟩ := hex_u
    have hcomb_u := congrFun hlamStar_C.2.2 u'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.intCastAddMonoidHom_apply]
      at hcomb_u
    have hdiff0 : ∑ p : B, lamStar p * ((p.1 u' : ℝ) - (pStar u' : ℝ)) = 0 := by
      calc ∑ p : B, lamStar p * ((p.1 u' : ℝ) - (pStar u' : ℝ))
          = (∑ p : B, lamStar p * (p.1 u' : ℝ)) -
              (∑ p : B, lamStar p) * (pStar u' : ℝ) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = (pStar u' : ℝ) - 1 * (pStar u' : ℝ) := by rw [hcomb_u, hlamStar_C.2.1]
        _ = 0 := by ring
    rcases lt_or_gt_of_ne hu' with hlt | hgt
    · have hq₀_term : lamStar q₀ * ((q₀.1 u' : ℝ) - (pStar u' : ℝ)) < 0 :=
        mul_neg_of_pos_of_neg hq₀_pos (sub_neg.mpr (by exact_mod_cast hlt))
      have hex_r : ∃ r : B, 0 < lamStar r * ((r.1 u' : ℝ) - (pStar u' : ℝ)) := by
        by_contra hnone
        push Not at hnone
        have hle_sum : ∑ p : B, lamStar p * ((p.1 u' : ℝ) - (pStar u' : ℝ)) < 0 := by
          have hlt' :=
            Finset.sum_lt_sum (fun p _ ↦ hnone p) ⟨q₀, Finset.mem_univ q₀, hq₀_term⟩
          simpa using hlt'
        linarith
      obtain ⟨r, hr⟩ := hex_r
      have hr_pos : 0 < lamStar r := by
        rcases eq_or_lt_of_le (hlamStar_C.1 r) with h0 | hpos
        · rw [← h0, zero_mul] at hr; exact absurd hr (lt_irrefl 0)
        · exact hpos
      have hr_gt : pStar u' < r.1 u' := by
        have hsub : (0 : ℝ) < (r.1 u' : ℝ) - (pStar u' : ℝ) :=
          (mul_pos_iff_of_pos_left hr_pos).mp hr
        exact_mod_cast sub_pos.mp hsub
      exact ⟨q₀, r, u', hq₀_pos, hr_pos, hlt, hr_gt⟩
    · have hq₀_term : 0 < lamStar q₀ * ((q₀.1 u' : ℝ) - (pStar u' : ℝ)) :=
        mul_pos hq₀_pos (sub_pos.mpr (by exact_mod_cast hgt))
      have hex_q : ∃ q : B, lamStar q * ((q.1 u' : ℝ) - (pStar u' : ℝ)) < 0 := by
        by_contra hnone
        push Not at hnone
        have hlt_sum : 0 < ∑ p : B, lamStar p * ((p.1 u' : ℝ) - (pStar u' : ℝ)) := by
          have hlt' :=
            Finset.sum_lt_sum (fun p _ ↦ hnone p) ⟨q₀, Finset.mem_univ q₀, hq₀_term⟩
          simpa using hlt'
        linarith
      obtain ⟨q, hq⟩ := hex_q
      have hq_pos : 0 < lamStar q := by
        rcases eq_or_lt_of_le (hlamStar_C.1 q) with h0 | hpos
        · rw [← h0, zero_mul] at hq; exact absurd hq (lt_irrefl 0)
        · exact hpos
      have hq_lt : q.1 u' < pStar u' := by
        rcases mul_neg_iff.mp hq with ⟨_, hneg⟩ | ⟨hn, _⟩
        · exact_mod_cast sub_neg.mp hneg
        · linarith
      exact ⟨q, q₀, u', hq_pos, hq₀_pos, hq_lt, hgt⟩
  obtain ⟨q, r₀, u', hq_pos, hr₀_pos, hqu', hr₀u'⟩ := hex_pair_coord
  have hdesc : ∀ (d : ℕ) (r : B) (lam : B → ℝ),
      l1DistInt q.1 r.1 = d → lam ∈ C → IsMinOn theta C lam →
      0 < lam q → 0 < lam r → q.1 u' < pStar u' → pStar u' < r.1 u' → False := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro r lam hd hlam_C hlam_min hq_lam hr_lam hql hr_gt
      have hne_qr : q.1 ≠ r.1 := fun heq ↦ by rw [heq] at hql; omega
      obtain ⟨k, l, α, β, hk_pos, hl_pos, hα_dir, hβ_dir, hsum_ab⟩ :=
        hB.exists_zero_sum_steps q.2 r.2 hne_qr
      let eps : ℝ := min (lam q / k) (lam r / l) / 2
      have heps_pos : 0 < eps := by
        have hmin : 0 < min (lam q / k) (lam r / l) :=
          lt_min (div_pos hq_lam (Nat.cast_pos.mpr hk_pos))
            (div_pos hr_lam (Nat.cast_pos.mpr hl_pos))
        exact half_pos hmin
      have hq_lt_half : (k : ℝ) * eps < lam q := by
        have h1 : eps ≤ lam q / k / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
        have h2 : (k : ℝ) * eps ≤ lam q / 2 := by
          calc (k : ℝ) * eps ≤ (k : ℝ) * (lam q / k / 2) :=
              mul_le_mul_of_nonneg_left h1 hk_r.le
            _ = lam q / 2 := by field_simp
        linarith
      have hr_le : (l : ℝ) * eps ≤ lam r := by
        have h1 : eps ≤ lam r / l := le_trans (half_le_self (le_min
          (div_pos hq_lam (Nat.cast_pos.mpr hk_pos)).le
          (div_pos hr_lam (Nat.cast_pos.mpr hl_pos)).le)) (min_le_right _ _)
        have hl_r : (0 : ℝ) < l := Nat.cast_pos.mpr hl_pos
        rw [le_div_iff₀ hl_r] at h1
        linarith
      let qStep : Fin k → B := fun i ↦ ⟨q.1 + α i, (hα_dir i).2⟩
      let rStep : Fin l → B := fun j ↦ ⟨r.1 + β j, (hβ_dir j).2⟩
      let δ : B → ℝ := fun p ↦
        (∑ i : Fin k, if p = qStep i then eps else 0) +
        (∑ j : Fin l, if p = rStep j then eps else 0) -
        (if p = q then (k : ℝ) * eps else 0) -
        (if p = r then (l : ℝ) * eps else 0)
      let lam' : B → ℝ := fun p ↦ lam p + δ p
      have hne_qr_sub : q ≠ r := fun heq ↦ hne_qr (congrArg Subtype.val heq)
      have hlam'_nonneg : ∀ p : B, 0 ≤ lam' p := fun p ↦ by
        have hsum_nonneg : 0 ≤ (∑ i : Fin k, if p = qStep i then eps else 0) +
            (∑ j : Fin l, if p = rStep j then eps else 0) :=
          add_nonneg (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> linarith)
            (Finset.sum_nonneg fun j _ ↦ by split_ifs <;> linarith)
        dsimp only [lam', δ]
        by_cases hpq : p = q
        · subst hpq; simp only [↓reduceIte, hne_qr_sub, sub_zero]; linarith
        · by_cases hpr : p = r
          · subst hpr; simp only [hpq, ↓reduceIte, sub_zero]; linarith
          · simp only [hpq, hpr, ↓reduceIte, sub_zero]; linarith [hlam_C.1 p]
      have hlam'_sum : ∑ p : B, lam' p = 1 := by
        have hδ_sum : ∑ p : B, δ p = 0 := by
          have hev := delta_eval_eq q r qStep rStep eps (fun _ : B ↦ (1 : ℝ))
          simpa [δ, smul_eq_mul] using hev
        simp only [lam', Finset.sum_add_distrib, hδ_sum, add_zero, hlam_C.2.1]
      have hlam'_comb : ∑ p : B, lam' p • Pi.intCastAddMonoidHom V p.1 =
          Pi.intCastAddMonoidHom V pStar := by
        have hδ_comb : ∑ p : B, δ p • Pi.intCastAddMonoidHom V p.1 = 0 := by
          rw [delta_eval_eq q r qStep rStep eps (fun p ↦ Pi.intCastAddMonoidHom V p.1)]
          have hq_sum : ∑ i : Fin k, Pi.intCastAddMonoidHom V (qStep i).1 -
              (k : ℝ) • Pi.intCastAddMonoidHom V q.1 =
              ∑ i : Fin k, Pi.intCastAddMonoidHom V (α i) := by
            simp only [qStep, map_add, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin]
            rw [← Nat.cast_smul_eq_nsmul ℝ]
            abel
          have hr_sum : ∑ j : Fin l, Pi.intCastAddMonoidHom V (rStep j).1 -
              (l : ℝ) • Pi.intCastAddMonoidHom V r.1 =
              ∑ j : Fin l, Pi.intCastAddMonoidHom V (β j) := by
            simp only [rStep, map_add, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin]
            rw [← Nat.cast_smul_eq_nsmul ℝ]
            abel
          rw [hq_sum, hr_sum, ← map_sum, ← map_sum, ← map_add, hsum_ab, map_zero, smul_zero]
        simp only [lam', add_smul, Finset.sum_add_distrib, hδ_comb, add_zero, hlam_C.2.2]
      have hlam'_C : lam' ∈ C := ⟨hlam'_nonneg, hlam'_sum, hlam'_comb⟩
      have hbal_u : ∀ u : V, ∑ i : Fin k, ((α i u).natAbs : ℤ) =
          ∑ j : Fin l, ((β j u).natAbs : ℤ) := fun u ↦ by
        have hsum_u := congrFun hsum_ab u
        simp only [Pi.add_apply, Finset.sum_apply, Pi.zero_apply] at hsum_u
        rcases lt_trichotomy (q.1 u) (r.1 u) with hlt | heq | hgt
        · have hα_nn : ∀ i : Fin k, 0 ≤ α i u := fun i ↦ by
            by_cases h0 : α i u = 0
            · simp [h0]
            · have hpos := (mem_dirStepSet_iff_forall_support.mp (hα_dir i).1).2 u h0
              nlinarith
          have hβ_np : ∀ j : Fin l, β j u ≤ 0 := fun j ↦ by
            by_cases h0 : β j u = 0
            · simp [h0]
            · have hpos := (mem_dirStepSet_iff_forall_support.mp (hβ_dir j).1).2 u h0
              nlinarith
          have hA : ∑ i : Fin k, ((α i u).natAbs : ℤ) = ∑ i : Fin k, α i u :=
            Finset.sum_congr rfl fun i _ ↦ Int.natAbs_of_nonneg (hα_nn i)
          have hB_eq : ∑ j : Fin l, ((β j u).natAbs : ℤ) = -∑ j : Fin l, β j u := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ Int.ofNat_natAbs_of_nonpos (hβ_np j)
          omega
        · have hα0 : ∀ i : Fin k, α i u = 0 := fun i ↦ by
            by_contra h0
            have hpos := (mem_dirStepSet_iff_forall_support.mp (hα_dir i).1).2 u h0
            rw [heq, sub_self, mul_zero] at hpos
            exact lt_irrefl 0 hpos
          have hβ0 : ∀ j : Fin l, β j u = 0 := fun j ↦ by
            by_contra h0
            have hpos := (mem_dirStepSet_iff_forall_support.mp (hβ_dir j).1).2 u h0
            rw [heq, sub_self, mul_zero] at hpos
            exact lt_irrefl 0 hpos
          simp [hα0, hβ0]
        · have hα_np : ∀ i : Fin k, α i u ≤ 0 := fun i ↦ by
            by_cases h0 : α i u = 0
            · simp [h0]
            · have hpos := (mem_dirStepSet_iff_forall_support.mp (hα_dir i).1).2 u h0
              nlinarith
          have hβ_nn : ∀ j : Fin l, 0 ≤ β j u := fun j ↦ by
            by_cases h0 : β j u = 0
            · simp [h0]
            · have hpos := (mem_dirStepSet_iff_forall_support.mp (hβ_dir j).1).2 u h0
              nlinarith
          have hA : ∑ i : Fin k, ((α i u).natAbs : ℤ) = -∑ i : Fin k, α i u := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ Int.ofNat_natAbs_of_nonpos (hα_np i)
          have hB_eq : ∑ j : Fin l, ((β j u).natAbs : ℤ) = ∑ j : Fin l, β j u :=
            Finset.sum_congr rfl fun j _ ↦ Int.natAbs_of_nonneg (hβ_nn j)
          omega
      let sVal : V → ℤ := fun u ↦ ∑ i : Fin k, ((α i u).natAbs : ℤ)
      let Sminus : Set V :=
        {u | q.1 u < pStar u ∧ pStar u < r.1 u ∨ r.1 u < pStar u ∧ pStar u < q.1 u}
      have htheta_diff : theta lam' = theta lam - eps *
          ∑ u : V, (if u ∈ Sminus then (2 : ℝ) * (sVal u : ℝ) else 0) := by
        have hδ_theta : ∑ p : B, δ p * (l1DistInt pStar p.1 : ℝ) =
            eps * ((∑ i : Fin k, (l1DistInt pStar (qStep i).1 : ℝ) -
                (k : ℝ) * (l1DistInt pStar q.1 : ℝ)) +
              (∑ j : Fin l, (l1DistInt pStar (rStep j).1 : ℝ) -
                (l : ℝ) * (l1DistInt pStar r.1 : ℝ))) := by
          simpa [δ, smul_eq_mul] using
            delta_eval_eq q r qStep rStep eps (fun p : B ↦ (l1DistInt pStar p.1 : ℝ))
        have h_int_comb :
            ((∑ i : Fin k, (l1DistInt pStar (qStep i).1 : ℤ) -
                (k : ℤ) * (l1DistInt pStar q.1 : ℤ)) +
              (∑ j : Fin l, (l1DistInt pStar (rStep j).1 : ℤ) -
                (l : ℤ) * (l1DistInt pStar r.1 : ℤ))) =
              -∑ u : V, (if u ∈ Sminus then (2 : ℤ) * sVal u else 0) := by
          rw [sum_l1DistInt_step_diff (fun i ↦ (hα_dir i).1),
            sum_l1DistInt_step_diff (fun j ↦ (hβ_dir j).1),
            ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hcq : ∑ i : Fin k,
              (if pStar u ≤ q.1 u ∧ q.1 u < r.1 u ∨ r.1 u < q.1 u ∧ q.1 u ≤ pStar u
               then ((α i u).natAbs : ℤ) else -((α i u).natAbs : ℤ)) =
              (if pStar u ≤ q.1 u ∧ q.1 u < r.1 u ∨ r.1 u < q.1 u ∧ q.1 u ≤ pStar u
               then sVal u else -sVal u) := by
            split_ifs <;> simp [sVal, Finset.sum_neg_distrib]
          have hcr : ∑ j : Fin l,
              (if pStar u ≤ r.1 u ∧ r.1 u < q.1 u ∨ q.1 u < r.1 u ∧ r.1 u ≤ pStar u
               then ((β j u).natAbs : ℤ) else -((β j u).natAbs : ℤ)) =
              (if pStar u ≤ r.1 u ∧ r.1 u < q.1 u ∨ q.1 u < r.1 u ∧ r.1 u ≤ pStar u
               then sVal u else -sVal u) := by
            have hs : ∑ j : Fin l, ((β j u).natAbs : ℤ) = sVal u := (hbal_u u).symm
            split_ifs
            · exact hs
            · rw [Finset.sum_neg_distrib, hs]
          rw [hcq, hcr]
          by_cases huS : u ∈ Sminus
          · have huS' : q.1 u < pStar u ∧ pStar u < r.1 u ∨
                r.1 u < pStar u ∧ pStar u < q.1 u := huS
            simp only [huS, ↓reduceIte]
            rcases huS' with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs <;> omega
          · have huS' : ¬ (q.1 u < pStar u ∧ pStar u < r.1 u ∨
                r.1 u < pStar u ∧ pStar u < q.1 u) := huS
            simp only [huS, ↓reduceIte]
            rcases eq_or_ne (q.1 u) (r.1 u) with heq | hne_qr_u
            · have hα0 : ∀ i : Fin k, α i u = 0 := fun i ↦ by
                by_contra h0
                have hpos := (mem_dirStepSet_iff_forall_support.mp (hα_dir i).1).2 u h0
                rw [heq, sub_self, mul_zero] at hpos
                exact lt_irrefl 0 hpos
              have hs0 : sVal u = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hα0 i]
              split_ifs <;> simp [hs0]
            · rcases lt_or_gt_of_ne hne_qr_u with hlt | hgt <;> split_ifs <;> omega
        have h_real_comb :
            ((∑ i : Fin k, (l1DistInt pStar (qStep i).1 : ℝ) -
                (k : ℝ) * (l1DistInt pStar q.1 : ℝ)) +
              (∑ j : Fin l, (l1DistInt pStar (rStep j).1 : ℝ) -
                (l : ℝ) * (l1DistInt pStar r.1 : ℝ))) =
              -∑ u : V, (if u ∈ Sminus then (2 : ℝ) * (sVal u : ℝ) else 0) := by
          have hc := congrArg (Int.cast : ℤ → ℝ) h_int_comb
          push_cast at hc
          simpa [apply_ite (Int.cast : ℤ → ℝ)] using hc
        calc theta lam'
            = theta lam + ∑ p : B, δ p * (l1DistInt pStar p.1 : ℝ) := by
              simp only [theta, lam', add_mul, Finset.sum_add_distrib]
          _ = theta lam + eps * ((∑ i : Fin k, (l1DistInt pStar (qStep i).1 : ℝ) -
                (k : ℝ) * (l1DistInt pStar q.1 : ℝ)) +
                (∑ j : Fin l, (l1DistInt pStar (rStep j).1 : ℝ) -
                  (l : ℝ) * (l1DistInt pStar r.1 : ℝ))) := by rw [hδ_theta]
          _ = theta lam - eps * ∑ u : V, (if u ∈ Sminus then (2 : ℝ) * (sVal u : ℝ) else 0) := by
              rw [h_real_comb]; ring
      have hmin_le : theta lam ≤ theta lam' := hlam_min hlam'_C
      have hsVal_nonneg : ∀ u : V, (0 : ℝ) ≤ (sVal u : ℝ) := fun u ↦
        Int.cast_nonneg (Finset.sum_nonneg fun i _ ↦ Int.natCast_nonneg _)
      have hsVal_zero : ∀ u ∈ Sminus, sVal u = 0 := fun u huS ↦ by
        have hnonneg_sum : 0 ≤ ∑ v : V, (if v ∈ Sminus then (2 : ℝ) * (sVal v : ℝ) else 0) :=
          Finset.sum_nonneg fun v _ ↦ by
            split_ifs
            · exact mul_nonneg (by norm_num) (hsVal_nonneg v)
            · exact le_rfl
        have hle0 : eps * ∑ v : V, (if v ∈ Sminus then (2 : ℝ) * (sVal v : ℝ) else 0) ≤ 0 := by
          linarith
        have hsum0 : ∑ v : V, (if v ∈ Sminus then (2 : ℝ) * (sVal v : ℝ) else 0) = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right hle0 heps_pos) hnonneg_sum
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ by
          split_ifs
          · exact mul_nonneg (by norm_num) (hsVal_nonneg v)
          · exact le_rfl).mp hsum0 u (Finset.mem_univ u)
        simp only [huS, ↓reduceIte] at hterm0
        have hs0_r : (sVal u : ℝ) = 0 := by linarith
        exact_mod_cast hs0_r
      have hlam'_min : IsMinOn theta C lam' := fun lam'' hlam'' ↦ by
        have hsum_s0 : ∑ u : V, (if u ∈ Sminus then (2 : ℝ) * (sVal u : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun u _ ↦ by
            split_ifs with hu
            · simp [hsVal_zero u hu]
            · rfl
        have heq_th : theta lam' = theta lam := by rw [htheta_diff, hsum_s0, mul_zero, sub_zero]
        rw [heq_th]
        exact hlam_min hlam''
      have hβ0_supp : ∀ u ∈ Sminus, β ⟨0, hl_pos⟩ u = 0 := fun u huS ↦ by
        have hbal := hbal_u u
        have hs0 : sVal u = 0 := hsVal_zero u huS
        have hsumB0 : ∑ j : Fin l, ((β j u).natAbs : ℤ) = 0 := by
          change sVal u = ∑ j : Fin l, ((β j u).natAbs : ℤ) at hbal
          omega
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
          exact_mod_cast Nat.zero_le _).mp hsumB0 ⟨0, hl_pos⟩ (Finset.mem_univ _)
        omega
      let r' : B := rStep ⟨0, hl_pos⟩
      have hu'_S : u' ∈ Sminus := Or.inl ⟨hql, hr_gt⟩
      have hβ0_u' : β ⟨0, hl_pos⟩ u' = 0 := hβ0_supp u' hu'_S
      have hr'_gt : pStar u' < r'.1 u' := by
        change pStar u' < (r.1 + β ⟨0, hl_pos⟩) u'
        rw [Pi.add_apply, hβ0_u', add_zero]
        exact hr_gt
      have hq_lam' : 0 < lam' q := by
        have hadd1 : 0 ≤ ∑ i : Fin k, if q = qStep i then eps else 0 :=
          Finset.sum_nonneg fun i _ ↦ by split_ifs <;> linarith
        have hadd2 : 0 ≤ ∑ j : Fin l, if q = rStep j then eps else 0 :=
          Finset.sum_nonneg fun j _ ↦ by split_ifs <;> linarith
        dsimp only [lam', δ]
        simp only [↓reduceIte, hne_qr_sub, sub_zero]
        linarith
      have hr'_lam' : 0 < lam' r' := by
        have hsum_r' : eps ≤ ∑ j : Fin l, if r' = rStep j then eps else 0 := by
          calc eps = if r' = rStep ⟨0, hl_pos⟩ then eps else 0 := by simp [r']
            _ ≤ ∑ j : Fin l, if r' = rStep j then eps else 0 :=
                Finset.single_le_sum (f := fun j : Fin l ↦ if r' = rStep j then eps else 0)
                  (fun j _ ↦ by split_ifs <;> linarith) (Finset.mem_univ (⟨0, hl_pos⟩ : Fin l))
        have hr'_ne_q : r' ≠ q := fun heq ↦ by
          have hq_eq : r'.1 u' = q.1 u' := congrFun (congrArg Subtype.val heq) u'
          omega
        have hr'_ne_r : r' ≠ r := fun heq ↦ by
          have hβ_eq : β ⟨0, hl_pos⟩ = 0 := by
            have heqv := congrArg Subtype.val heq
            simpa [r', rStep] using heqv
          exact zero_notMem_rootStepSet (hβ_eq ▸ (hβ_dir ⟨0, hl_pos⟩).1.1)
        have hq_nn : 0 ≤ ∑ i : Fin k, if r' = qStep i then eps else 0 :=
          Finset.sum_nonneg fun i _ ↦ by split_ifs <;> linarith
        dsimp only [lam', δ]
        simp only [hr'_ne_q, ↓reduceIte, sub_zero, hr'_ne_r]
        linarith [hlam_C.1 r']
      have hd_lt : l1DistInt q.1 r'.1 < d := by
        have hdir0 := (mem_dirStepSet_iff.mp (hβ_dir ⟨0, hl_pos⟩).1).2
        have hnorm_pos : 0 < l1NormInt (β ⟨0, hl_pos⟩) := by
          rcases l1NormInt_eq_one_or_two_of_mem_rootStepSet (hβ_dir ⟨0, hl_pos⟩).1.1 with h | h <;>
            omega
        change l1DistInt q.1 (r.1 + β ⟨0, hl_pos⟩) < d
        rw [l1DistInt_def]
        rw [l1DistInt_def] at hd
        omega
      exact ih (l1DistInt q.1 r'.1) hd_lt r' lam' rfl hlam'_C hlam'_min hq_lam' hr'_lam' hql hr'_gt
  exact hdesc (l1DistInt q.1 r₀.1) r₀ lamStar rfl hlamStar_C hlamStar_min hq_pos hr₀_pos hqu' hr₀u'

/-- Every set `B ⊆ V → ℤ` satisfying `(Δ-EXC)` is hole-free. -/
theorem HasDeltaExchange.isHoleFree {B : Set (V → ℤ)} (hB : HasDeltaExchange B) :
    IsHoleFree B := by
  classical
  rw [isHoleFree_iff_forall_mem_convexHull]
  intro pStar hpStar
  rw [convexHull_eq_union_convexHull_finite_subsets] at hpStar
  simp only [Set.mem_iUnion] at hpStar
  obtain ⟨T, hT_sub, hpStar_T⟩ := hpStar
  have hT_ne : T.Nonempty := by
    by_contra hTempty
    rw [Finset.not_nonempty_iff_eq_empty] at hTempty
    simp [hTempty] at hpStar_T
  have hex_pre : ∀ x : T, ∃ q ∈ B, Pi.intCastAddMonoidHom V q = x.1 := fun x ↦ by
    have hx := hT_sub x.2
    exact hx
  choose pre hpre_B hpre_eq using hex_pre
  let S : Finset (V → ℤ) := Finset.univ.image pre
  have hS_ne : S.Nonempty := Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr
    ⟨⟨hT_ne.choose, hT_ne.choose_spec⟩⟩)
  let l : V → ℤ := fun v ↦ min (pStar v) (S.inf' hS_ne fun q ↦ q v)
  let u : V → ℤ := fun v ↦ max (pStar v) (S.sup' hS_ne fun q ↦ q v)
  let B' : Set (V → ℤ) := B ∩ {x : V → ℤ | ∀ v, l v ≤ x v ∧ x v ≤ u v}
  have hfin' : B'.Finite :=
    (Set.Finite.pi fun v ↦ Set.finite_Icc (l v) (u v)).subset fun _ hx v _ ↦ hx.2 v
  have hB' : HasDeltaExchange B' := hB.inter_box l u
  have hT_sub_B' : (T : Set (V → ℝ)) ⊆ Pi.intCastAddMonoidHom V '' B' := by
    intro x hx
    refine ⟨pre ⟨x, hx⟩, ⟨hpre_B ⟨x, hx⟩, fun v ↦ ?_⟩, hpre_eq ⟨x, hx⟩⟩
    have hmemS : pre ⟨x, hx⟩ ∈ S := Finset.mem_image_of_mem pre (Finset.mem_univ _)
    exact ⟨le_trans (min_le_right _ _) (Finset.inf'_le (fun q : V → ℤ ↦ q v) hmemS),
      le_trans (Finset.le_sup' (fun q : V → ℤ ↦ q v) hmemS) (le_max_right _ _)⟩
  have hpStar_B' : Pi.intCastAddMonoidHom V pStar ∈
      convexHull ℝ (Pi.intCastAddMonoidHom V '' B') :=
    convexHull_mono hT_sub_B' hpStar_T
  have hpStar_mem : pStar ∈ B' :=
    (isHoleFree_iff_forall_mem_convexHull.mp (isHoleFree_of_finite_hasDeltaExchange hB' hfin'))
      pStar hpStar_B'
  exact hpStar_mem.1

/-- Every nonempty set `B ⊆ V → ℤ` satisfying `(Δ-EXC)` is BS-convex. -/
theorem HasDeltaExchange.isBSConvexSet {B : Set (V → ℤ)} (hB : HasDeltaExchange B)
    (hBne : B.Nonempty) : IsBSConvexSet B := by
  obtain ⟨f, hf, hconv⟩ :=
    isIntegralBisubmodularPolyhedron_convexHull_of_isJumpSystem hB.isJumpSystem hBne
  refine ⟨hBne, f, hf, ?_⟩
  ext p
  rw [Set.mem_ofPred_eq, ← hconv]
  exact ⟨fun hp ↦ subset_convexHull ℝ _ ⟨p, hp, rfl⟩,
    fun hp ↦ isHoleFree_iff_forall_mem_convexHull.mp hB.isHoleFree p hp⟩

/-- Main characterization of BS-convex sets: for a nonempty set `B ⊆ V → ℤ`, BS-convexity, the
Δ-exchange axiom `(Δ-EXC)`, and the tangent-cone half-integral exchange axiom `(BS-EXC)` are
equivalent. -/
theorem characterization_tfae {B : Set (V → ℤ)} (hBne : B.Nonempty) :
    List.TFAE [IsBSConvexSet B, HasDeltaExchange B, HasBSExchange B] := by
  tfae_have 1 → 3 := fun h ↦ h.hasBSExchange
  tfae_have 3 → 2 := fun h ↦ h.hasDeltaExchange
  tfae_have 2 → 1 := fun h ↦ h.isBSConvexSet hBne
  tfae_finish

/-- Equivalence between BS-convexity and `(Δ-EXC)` for nonempty `B ⊆ V → ℤ`. -/
theorem isBSConvexSet_iff_hasDeltaExchange {B : Set (V → ℤ)} (hBne : B.Nonempty) :
    IsBSConvexSet B ↔ HasDeltaExchange B :=
  (characterization_tfae hBne).out 1 2

/-- Equivalence between BS-convexity and `(BS-EXC)` for nonempty `B ⊆ V → ℤ`. -/
theorem isBSConvexSet_iff_hasBSExchange {B : Set (V → ℤ)} (hBne : B.Nonempty) :
    IsBSConvexSet B ↔ HasBSExchange B :=
  (characterization_tfae hBne).out 1 3

/-- Equivalence between `(Δ-EXC)` and `(BS-EXC)` for nonempty `B ⊆ V → ℤ`. -/
theorem hasDeltaExchange_iff_hasBSExchange {B : Set (V → ℤ)} (hBne : B.Nonempty) :
    HasDeltaExchange B ↔ HasBSExchange B :=
  (characterization_tfae hBne).out 2 3

/-- A nonempty set `B ⊆ V → ℤ` is BS-convex if and only if it is both a jump system and
hole-free. -/
theorem isBSConvexSet_iff_isJumpSystem_and_isHoleFree {B : Set (V → ℤ)} (hBne : B.Nonempty) :
    IsBSConvexSet B ↔ IsJumpSystem B ∧ IsHoleFree B := by
  refine ⟨fun h ↦ ⟨h.isJumpSystem, h.isHoleFree⟩, fun ⟨hJ, hhf⟩ ↦ ?_⟩
  obtain ⟨f, hf, hconv⟩ := isIntegralBisubmodularPolyhedron_convexHull_of_isJumpSystem hJ hBne
  refine ⟨hBne, f, hf, ?_⟩
  ext p
  rw [Set.mem_ofPred_eq, ← hconv]
  exact ⟨fun hp ↦ subset_convexHull ℝ _ ⟨p, hp, rfl⟩,
    fun hp ↦ isHoleFree_iff_forall_mem_convexHull.mp hhf p hp⟩

/-- For a nonempty hole-free set `B ⊆ V → ℤ`, `B` is BS-convex if and only if `B` is a jump
system. -/
theorem isBSConvexSet_iff_isJumpSystem_of_isHoleFree {B : Set (V → ℤ)}
    (hBne : B.Nonempty) (hhf : IsHoleFree B) :
    IsBSConvexSet B ↔ IsJumpSystem B := by
  rw [isBSConvexSet_iff_isJumpSystem_and_isHoleFree hBne]
  exact ⟨fun h ↦ h.1, fun hJ ↦ ⟨hJ, hhf⟩⟩

end ExchangeToBSConvex

end Papers.arxiv_2303_06320
