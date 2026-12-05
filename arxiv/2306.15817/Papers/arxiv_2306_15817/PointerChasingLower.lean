module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, Wei Zhan, "Randomized vs.
   Deterministic Separation in Time-Space Tradeoffs of Multi-Output Functions",
   arXiv:2306.15817, https://arxiv.org/abs/2306.15817. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15817.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2306_15817.PointerChasingCount

/-!
# Borodin–Cook Randomized Oblivious Lower Bound for `2-PC`

This module proves Proposition 4.1 (`\label{prop:2pc}`, `main.tex:269-271`) of Yu and Zhan
(`arXiv:2306.15817`) under standard Lean axioms: every randomized oblivious layered branching
program with space `S` and time `T` that computes 2-Step Pointer Chasing
(`twoStepPointerChasing`) with probability at least `1 / 2` satisfies
`T² · S ≥ Ω(n³ / log₂ n)` (with `1 ≤ S` automatically forced for `n ≥ 21`).
-/

public section

namespace Papers.arxiv_2306_15817

open PaperLib

/-- Fiberwise Borodin–Cook stage output bound: given a query set `Qk ⊆ Fin n`, a restriction
`g : Qk → Fin n` with fewer than `r` self-hits in `Qk` and fewer than `r` image collisions on
`Qk`, and a fixed candidate output set `out : Finset (Fin n × Fin n)` of cardinality at least
`5 * r`, at most `2 * n ^ |univ \ Qk| / 2 ^ r` extensions `h : (univ \ Qk) → Fin n` have
all preimage sizes `< B` and satisfy `out ⊆ vecGraph (twoStepPointerChasing (merge g h))`. -/
private theorem card_stage_output_fiber_le {n r B : ℕ}
    (hn : 64 * r < n) (hr : 1 ≤ r) (hB : 16 * B ≤ n)
    (Qk : Finset (Fin n)) (g : Qk → Fin n)
    (h0 : (Finset.univ \ Qk : Finset (Fin n)) → Fin n)
    (hg1 : (Qk.filter fun x ↦ mergeRestrict Qk g h0 x ∈ Qk).card < r)
    (hg2 : Qk.card < (Qk.image (mergeRestrict Qk g h0)).card + r)
    (out : Finset (Fin n × Fin n)) (hout_card : 5 * r ≤ out.card)
    (fib : Finset ((Finset.univ \ Qk : Finset (Fin n)) → Fin n))
    (hsub_out : ∀ h ∈ fib,
      out ⊆ LayeredBranchingProgram.vecGraph (twoStepPointerChasing (mergeRestrict Qk g h)))
    (hlight : ∀ h ∈ fib, ∀ y : Fin n,
      (Finset.univ.filter fun x : Fin n ↦ mergeRestrict Qk g h x = y).card < B) :
    2 ^ r * fib.card ≤ 2 * n ^ (Finset.univ \ Qk : Finset (Fin n)).card := by
  let Uk : Finset (Fin n) := Finset.univ \ Qk
  let f0 : Fin n → Fin n := mergeRestrict Qk g h0
  by_cases hne_v : fib.Nonempty
  · let hw := hne_v.choose
    have hhw_mem : hw ∈ fib := hne_v.choose_spec
    let valOf : Fin n → Fin n := twoStepPointerChasing (mergeRestrict Qk g hw)
    let Xv : Finset (Fin n) := out.image Prod.fst
    have hXv_card : 5 * r ≤ Xv.card := by
      have hinj : Set.InjOn Prod.fst (out : Set (Fin n × Fin n)) := by
        rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ (rfl : x₁ = x₂)
        have e1 := LayeredBranchingProgram.mem_vecGraph.mp (hsub_out hw hhw_mem h₁)
        have e2 := LayeredBranchingProgram.mem_vecGraph.mp (hsub_out hw hhw_mem h₂)
        exact Prod.ext rfl (e1.trans e2.symm)
      rw [Finset.card_image_of_injOn hinj]
      exact hout_card
    have hforces : ∀ h ∈ fib, ∀ x ∈ Xv,
        twoStepPointerChasing (mergeRestrict Qk g h) x = valOf x := by
      intro h hh x hx
      rcases Finset.mem_image.mp hx with ⟨⟨x', y⟩, hxy, rfl⟩
      have e1 := LayeredBranchingProgram.mem_vecGraph.mp (hsub_out hw hhw_mem hxy)
      have e2 := LayeredBranchingProgram.mem_vecGraph.mp (hsub_out h hh hxy)
      exact e2.symm.trans e1
    have hsplit_X : (Xv ∩ Qk).card + (Xv ∩ Uk).card = Xv.card := by
      have hun : (Xv ∩ Qk) ∪ (Xv ∩ Uk) = Xv := by
        ext x
        simp only [Uk, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        by_cases hxQ : x ∈ Qk
        · simp [hxQ]
        · simp [hxQ]
      have hd : Disjoint (Xv ∩ Qk) (Xv ∩ Uk) :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
      rw [← Finset.card_union_of_disjoint hd, hun]
    by_cases hcaseQ : 3 * r ≤ (Xv ∩ Qk).card
    · let A1 := (Xv ∩ Qk).filter fun x ↦ f0 x ∉ Qk
      have hA1_card : 2 * r ≤ A1.card := by
        have hbad_sub : ((Xv ∩ Qk).filter fun x ↦ f0 x ∈ Qk) ⊆
            Qk.filter fun x ↦ f0 x ∈ Qk :=
          Finset.filter_subset_filter _ Finset.inter_subset_right
        have hlt := (Finset.card_le_card hbad_sub).trans_lt hg1
        have hadd := Finset.card_filter_add_card_filter_not (s := Xv ∩ Qk) (fun x ↦ f0 x ∈ Qk)
        change _ + A1.card = (Xv ∩ Qk).card at hadd
        omega
      have hZ_card : r ≤ (A1.image f0).card := by
        have hA1_sub : A1 ⊆ Qk := (Finset.filter_subset _ _).trans Finset.inter_subset_right
        have himg : (Qk.image f0).card ≤ (A1.image f0).card + (Qk \ A1).card := by
          have hun : Qk.image f0 = A1.image f0 ∪ (Qk \ A1).image f0 := by
            rw [← Finset.image_union, Finset.union_sdiff_of_subset hA1_sub]
          rw [hun]
          exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
        rw [Finset.card_sdiff_of_subset hA1_sub] at himg
        have := Finset.card_le_card hA1_sub
        dsimp only [f0] at himg ⊢
        omega
      obtain ⟨Z0, hZ0_sub, hZ0_card⟩ := Finset.exists_subset_card_eq hZ_card
      have hZ0_Uk : Z0 ⊆ Uk := fun z hz ↦ by
        rcases Finset.mem_image.mp (hZ0_sub hz) with ⟨x, hx, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      let req : Fin n → Finset (Fin n) := fun z ↦
        if hz : z ∈ Z0 then {valOf (Finset.mem_image.mp (hZ0_sub hz)).choose} else ∅
      have hsub_3a : fib ⊆ Finset.univ.filter
          fun h : Uk → Fin n ↦ ∀ w : Uk, w.1 ∈ Z0 → h w ∈ req w.1 := by
        intro h hh
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, fun w hw ↦ ?_⟩
        dsimp only [req]; rw [dite_eq_left hw, Finset.mem_singleton]
        set x := (Finset.mem_image.mp (hZ0_sub hw)).choose
        rcases (Finset.mem_image.mp (hZ0_sub hw)).choose_spec with ⟨hxA1, hfx⟩
        rcases Finset.mem_inter.mp (Finset.mem_filter.mp hxA1).1 with ⟨hxXv, hxQk⟩
        have hstep := hforces h hh x hxXv
        rw [twoStepPointerChasing_apply] at hstep
        have h1 : mergeRestrict Qk g h x = w.1 := by
          rw [mergeRestrict_of_mem Qk g h hxQk, ← mergeRestrict_of_mem Qk g h0 hxQk]
          exact hfx
        rw [h1, mergeRestrict_coe_sdiff] at hstep
        exact hstep
      have hc := card_subfun_landing_in Uk Z0 hZ0_Uk req
      have hp1 : (∏ z ∈ Z0, (req z).card) = 1 :=
        Finset.prod_eq_one fun z hz ↦ by dsimp [req]; rw [dite_eq_left hz]; simp
      rw [hp1, one_mul, Fintype.card_fin, hZ0_card] at hc
      have hrUk : r ≤ Uk.card := hZ0_card ▸ Finset.card_le_card hZ0_Uk
      calc 2 ^ r * fib.card
          ≤ 2 ^ r * n ^ (Uk.card - r) :=
            Nat.mul_le_mul_left _ ((Finset.card_le_card hsub_3a).trans_eq hc)
        _ ≤ n ^ r * n ^ (Uk.card - r) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) r)
        _ = n ^ Uk.card := by rw [← pow_add, Nat.add_sub_of_le hrUk]
        _ ≤ 2 * n ^ Uk.card := by omega
    · have hcaseU : 2 * r ≤ (Xv ∩ Uk).card := by omega
      obtain ⟨W0, hW0_sub, hW0_card⟩ := Finset.exists_subset_card_eq hcaseU
      have hW0_Uk : W0 ⊆ Uk := hW0_sub.trans Finset.inter_subset_right
      have h2r_Uk : 2 * r ≤ Uk.card := hW0_card ▸ Finset.card_le_card hW0_Uk
      let F1 := fib.filter fun h : Uk → Fin n ↦
        r ≤ (W0.filter fun x ↦ mergeRestrict Qk g h x ∈ W0).card
      let F2 := fib.filter fun h : Uk → Fin n ↦
        r ≤ (W0.filter fun x ↦ mergeRestrict Qk g h x ∉ W0).card
      have hF_cov : fib ⊆ F1 ∪ F2 := fun h hh ↦ by
        have hadd := Finset.card_filter_add_card_filter_not
          (s := W0) (fun x ↦ mergeRestrict Qk g h x ∈ W0)
        rw [hW0_card] at hadd
        by_cases h1 : r ≤ (W0.filter fun x ↦ mergeRestrict Qk g h x ∈ W0).card
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hh, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh, by omega⟩)
      have hch4 : (2 * r).choose r ≤ 4 ^ r := by
        calc (2 * r).choose r ≤ 2 ^ (2 * r) := Nat.choose_le_two_pow (2 * r) r
          _ = 4 ^ r := by rw [pow_mul]; norm_num
      have hF1 : 2 ^ r * F1.card ≤ n ^ Uk.card := by
        have hcovF1 : F1 ⊆ (W0.powersetCard r).biUnion fun I ↦
            Finset.univ.filter fun h : Uk → Fin n ↦ ∀ w : Uk, w.1 ∈ I → h w ∈ W0 := by
          intro h hh
          obtain ⟨I, hIsub, hIr⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hh).2
          refine Finset.mem_biUnion.mpr ⟨I,
            Finset.mem_powersetCard.mpr ⟨hIsub.trans (Finset.filter_subset _ _), hIr⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ h, fun w hw ↦ ?_⟩⟩
          have hm := (Finset.mem_filter.mp (hIsub hw)).2
          rwa [mergeRestrict_coe_sdiff] at hm
        have hF1_c : F1.card ≤ (2 * r).choose r * (2 * r) ^ r * n ^ (Uk.card - r) := by
          calc F1.card ≤ ∑ I ∈ W0.powersetCard r,
                (Finset.univ.filter fun h : Uk → Fin n ↦
                  ∀ w : Uk, w.1 ∈ I → h w ∈ W0).card :=
                (Finset.card_le_card hcovF1).trans Finset.card_biUnion_le
            _ = ∑ _I ∈ W0.powersetCard r, (2 * r) ^ r * n ^ (Uk.card - r) := by
                refine Finset.sum_congr rfl fun I hI ↦ ?_
                rcases Finset.mem_powersetCard.mp hI with ⟨hIW, hIr⟩
                have hc := card_subfun_landing_in Uk I (hIW.trans hW0_Uk) (fun _ ↦ W0)
                simpa [hW0_card, hIr] using hc
            _ = (2 * r).choose r * (2 * r) ^ r * n ^ (Uk.card - r) := by
                simp [Finset.card_powersetCard, hW0_card, mul_assoc]
        calc 2 ^ r * F1.card
            ≤ 2 ^ r * (4 ^ r * (2 * r) ^ r * n ^ (Uk.card - r)) :=
              Nat.mul_le_mul_left _
                (hF1_c.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hch4)))
          _ = (16 * r) ^ r * n ^ (Uk.card - r) := by
              have : 2 ^ r * (4 ^ r * (2 * r) ^ r * n ^ (Uk.card - r)) =
                (2 ^ r * 4 ^ r * (2 * r) ^ r) * n ^ (Uk.card - r) := by ring
              rw [this, ← mul_pow, ← mul_pow]; congr 2; ring
          _ ≤ n ^ r * n ^ (Uk.card - r) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) r)
          _ = n ^ Uk.card := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hF2 : 2 ^ r * F2.card ≤ n ^ Uk.card := by
        let Rk : Finset (Fin n) := Uk \ W0
        have hRk_card : Rk.card = Uk.card - 2 * r := by
          rw [Finset.card_sdiff_of_subset hW0_Uk, hW0_card]
        let comb : (Rk → Fin n) → (W0 → Fin n) → (Uk → Fin n) := fun hrest hw u ↦
          if hu : u.1 ∈ W0 then hw ⟨u.1, hu⟩
          else hrest ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩
        let baseVal : (Rk → Fin n) → Fin n → Fin n := fun hrest z ↦
          if hz : z ∈ Qk then g ⟨z, hz⟩
          else if hzW : z ∈ W0 then ⟨0, by omega⟩
          else hrest ⟨z, Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩, hzW⟩⟩
        let preSet : (Rk → Fin n) → Fin n → Finset (Fin n) := fun hrest x ↦
          (Finset.univ \ W0).filter fun z ↦ baseVal hrest z = valOf x
        have hagree_out : ∀ (hrest : Rk → Fin n) (hw : W0 → Fin n) {z : Fin n}, z ∉ W0 →
            mergeRestrict Qk g (comb hrest hw) z = baseVal hrest z := by
          intro hrest hw z hzW
          by_cases hzQ : z ∈ Qk
          · rw [mergeRestrict_of_mem Qk g _ hzQ]; simp [baseVal, hzQ]
          · rw [mergeRestrict_of_notMem Qk g _ hzQ]; simp [comb, baseVal, hzQ, hzW]
        have hsplit_U : ∀ I ∈ W0.powersetCard r,
            (F2.filter fun h ↦ ∀ x ∈ I, mergeRestrict Qk g h x ∉ W0).card ≤
              B ^ r * n ^ (Uk.card - r) := by
          intro I hI
          rcases Finset.mem_powersetCard.mp hI with ⟨hIW0, hIr⟩
          let eU : ((Rk → Fin n) × (W0 → Fin n)) ≃ (Uk → Fin n) :=
            { toFun := fun p ↦ comb p.1 p.2
              invFun := fun h ↦
                (fun u ↦ h ⟨u.1, Finset.sdiff_subset u.2⟩,
                 fun w ↦ h ⟨w.1, hW0_Uk w.2⟩)
              left_inv := fun ⟨hrest, hw⟩ ↦ Prod.ext
                (funext fun u ↦ dite_eq_right (Finset.mem_sdiff.mp u.2).2)
                (funext fun w ↦ dite_eq_left w.2)
              right_inv := fun h ↦ funext fun u ↦ by
                by_cases hu : u.1 ∈ W0
                · exact dite_eq_left hu
                · exact dite_eq_right hu }
          let goodPair : (Rk → Fin n) → (W0 → Fin n) → Prop := fun hrest hw ↦
            comb hrest hw ∈ F2 ∧ ∀ x ∈ I, mergeRestrict Qk g (comb hrest hw) x ∉ W0
          have hbij : (F2.filter fun h ↦ ∀ x ∈ I, mergeRestrict Qk g h x ∉ W0).card =
              ∑ hrest : Rk → Fin n,
                (Finset.univ.filter fun hw : W0 → Fin n ↦ goodPair hrest hw).card := by
            have h1 : (F2.filter fun h ↦ ∀ x ∈ I, mergeRestrict Qk g h x ∉ W0).card =
                (Finset.univ.filter fun p : (Rk → Fin n) × (W0 → Fin n) ↦
                  goodPair p.1 p.2).card := by
              rw [← Fintype.card_coe, ← Fintype.card_coe]
              exact Fintype.card_congr (Equiv.subtypeEquiv eU.symm fun h ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodPair]
                change (h ∈ F2 ∧ _) ↔ (eU (eU.symm h) ∈ F2 ∧
                  ∀ x ∈ I, mergeRestrict Qk g (eU (eU.symm h)) x ∉ W0)
                rw [eU.apply_symm_apply])
            rw [h1, Finset.card_filter, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun hrest _ ↦ ?_
            rw [Finset.card_filter]
          have hper_hr : ∀ hrest : Rk → Fin n,
              (Finset.univ.filter fun hw : W0 → Fin n ↦ goodPair hrest hw).card ≤
                B ^ r * n ^ r := by
            intro hrest
            let S_hr := Finset.univ.filter fun hw : W0 → Fin n ↦ goodPair hrest hw
            by_cases hne_hr : S_hr.Nonempty
            · let hw0 := hne_hr.choose
              have hgp0 : goodPair hrest hw0 := (Finset.mem_filter.mp hne_hr.choose_spec).2
              have hfv0 : comb hrest hw0 ∈ fib := (Finset.mem_filter.mp hgp0.1).1
              have hpre_le : ∀ x : Fin n, (preSet hrest x).card ≤ B := fun x ↦ by
                have hsub_p : preSet hrest x ⊆ Finset.univ.filter
                    fun z ↦ mergeRestrict Qk g (comb hrest hw0) z = valOf x := fun z hz ↦ by
                  rcases Finset.mem_filter.mp hz with ⟨hzNW, hbv⟩
                  rw [← hagree_out hrest hw0 (Finset.mem_sdiff.mp hzNW).2] at hbv
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hbv⟩
                exact ((Finset.card_le_card hsub_p).trans_lt (hlight _ hfv0 (valOf x))).le
              have hsub_hr : S_hr ⊆ Finset.univ.filter fun hw : W0 → Fin n ↦
                  ∀ w : W0, w.1 ∈ I → hw w ∈ preSet hrest w.1 := by
                intro hw hhw
                rcases (Finset.mem_filter.mp hhw).2 with ⟨hF2w, houtW⟩
                have hfv : comb hrest hw ∈ fib := (Finset.mem_filter.mp hF2w).1
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ hw, fun w hwI ↦ ?_⟩
                have hwW0 : w.1 ∈ W0 := hIW0 hwI
                have hwXv : w.1 ∈ Xv := (Finset.mem_inter.mp (hW0_sub hwW0)).1
                have hwNotQ : w.1 ∉ Qk := (Finset.mem_sdiff.mp (hW0_Uk hwW0)).2
                have hfw : mergeRestrict Qk g (comb hrest hw) w.1 = hw w := by
                  rw [mergeRestrict_of_notMem Qk g _ hwNotQ]; simp [comb, hwW0]
                have hnw : hw w ∉ W0 := hfw ▸ houtW w.1 hwI
                have hff := hforces (comb hrest hw) hfv w.1 hwXv
                rw [twoStepPointerChasing_apply, hfw, hagree_out hrest hw hnw] at hff
                exact Finset.mem_filter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnw⟩, hff⟩
              have hc := card_subfun_landing_in W0 I hIW0 (preSet hrest)
              rw [Fintype.card_fin, hW0_card, hIr, show 2 * r - r = r by omega] at hc
              calc S_hr.card ≤ (∏ x ∈ I, (preSet hrest x).card) * n ^ r :=
                    (Finset.card_le_card hsub_hr).trans_eq hc
                _ ≤ (∏ _x ∈ I, B) * n ^ r := by
                    gcongr with x; exact hpre_le x
                _ = B ^ r * n ^ r := by simp [hIr]
            · change S_hr.card ≤ B ^ r * n ^ r
              rw [Finset.not_nonempty_iff_eq_empty.mp hne_hr, Finset.card_empty]
              exact Nat.zero_le _
          rw [hbij]
          calc (∑ hrest : Rk → Fin n,
                (Finset.univ.filter fun hw : W0 → Fin n ↦ goodPair hrest hw).card)
              ≤ ∑ _hrest : Rk → Fin n, B ^ r * n ^ r :=
                Finset.sum_le_sum fun hrest _ ↦ hper_hr hrest
            _ = n ^ Rk.card * (B ^ r * n ^ r) := by simp
            _ = B ^ r * (n ^ Rk.card * n ^ r) := by ring
            _ = B ^ r * n ^ (Uk.card - r) := by
                rw [← pow_add, hRk_card, show Uk.card - 2 * r + r = Uk.card - r by omega]
        have hcovF2 : F2 ⊆ (W0.powersetCard r).biUnion fun I ↦
            F2.filter fun h ↦ ∀ x ∈ I, mergeRestrict Qk g h x ∉ W0 := fun h hh ↦ by
          obtain ⟨I, hIsub, hIr⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hh).2
          exact Finset.mem_biUnion.mpr ⟨I,
            Finset.mem_powersetCard.mpr ⟨hIsub.trans (Finset.filter_subset _ _), hIr⟩,
            Finset.mem_filter.mpr ⟨hh, fun x hx ↦ (Finset.mem_filter.mp (hIsub hx)).2⟩⟩
        calc 2 ^ r * F2.card
            ≤ 2 ^ r * ∑ I ∈ W0.powersetCard r,
                (F2.filter fun h ↦ ∀ x ∈ I, mergeRestrict Qk g h x ∉ W0).card :=
              Nat.mul_le_mul_left _
                ((Finset.card_le_card hcovF2).trans Finset.card_biUnion_le)
          _ ≤ 2 ^ r * ∑ _I ∈ W0.powersetCard r, B ^ r * n ^ (Uk.card - r) :=
              Nat.mul_le_mul_left _ (Finset.sum_le_sum hsplit_U)
          _ = 2 ^ r * ((2 * r).choose r * (B ^ r * n ^ (Uk.card - r))) := by
              simp [Finset.card_powersetCard, hW0_card]
          _ ≤ 2 ^ r * (4 ^ r * (B ^ r * n ^ (Uk.card - r))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hch4)
          _ = (8 * B) ^ r * n ^ (Uk.card - r) := by
              have : 2 ^ r * (4 ^ r * (B ^ r * n ^ (Uk.card - r))) =
                (2 ^ r * 4 ^ r * B ^ r) * n ^ (Uk.card - r) := by ring
              rw [this, ← mul_pow, ← mul_pow]
              norm_num
          _ ≤ n ^ r * n ^ (Uk.card - r) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) r)
          _ = n ^ Uk.card := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hsumF : fib.card ≤ F1.card + F2.card :=
        (Finset.card_le_card hF_cov).trans (Finset.card_union_le F1 F2)
      calc 2 ^ r * fib.card ≤ 2 ^ r * F1.card + 2 ^ r * F2.card := by
            rw [← mul_add]; exact Nat.mul_le_mul_left _ hsumF
        _ ≤ 2 * n ^ Uk.card := by omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne_v, Finset.card_empty, mul_zero]
    exact Nat.zero_le _

/-! ### Main Borodin–Cook stage lower bound (Proposition 4.1) -/

/-- Core deterministic average-case Borodin–Cook lower bound for `2-StepPointerChasing`: for
every `n ≥ 64`, every deterministic oblivious layered branching program `P` of space `S` and
time `T` computing `twoStepPointerChasing` correctly on at least `1 / 2` of all inputs
`f : Fin n → Fin n` satisfies `1 ≤ S` and `n ^ 3 ≤ 6400 * T ^ 2 * (S + 2 * Nat.log 2 n + 7)`. -/
theorem det_avg_lower_bound_twoStepPointerChasing {n S T : ℕ} (hn : 64 ≤ n)
    (P : LayeredBranchingProgram (Fin n) (Fin n) (Fin n × Fin n))
    (hTS : P.HasTimeSpace S T) (hobl : P.IsOblivious)
    (hgood : n ^ n ≤ 2 * (Finset.univ.filter fun f : Fin n → Fin n ↦
      P.pathOutputs f = LayeredBranchingProgram.vecGraph (twoStepPointerChasing f)).card) :
    1 ≤ S ∧ n ^ 3 ≤ 6400 * T ^ 2 * (S + 2 * Nat.log 2 n + 7) := by
  have hS1 : 1 ≤ S := one_le_space_of_det_oblivious_twoPC (by omega) P hTS hobl hgood
  refine ⟨hS1, ?_⟩
  have hT_lb : n ≤ 4 * T := time_lb_of_det_oblivious_twoPC (by omega) P hTS hobl hgood
  let L : ℕ := Nat.log 2 n + 1
  have hn_lt_2L : n < 2 ^ L := Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have hL_ge7 : 7 ≤ L := by
    have : 6 ≤ Nat.log 2 n := Nat.le_log_of_pow_le Nat.one_lt_two (by omega)
    dsimp [L]; omega
  let r : ℕ := S + 2 * L + 5
  have hr_eq : r = S + 2 * Nat.log 2 n + 7 := by dsimp [r, L]; ring
  rw [← hr_eq]
  have hr_ge20 : 20 ≤ r := by dsimp [r]; omega
  -- Easy case 1: large space `n ≤ 64 * r` (since `4 * T ≥ n`, `1024 * T ^ 2 * r ≥ n ^ 3`).
  by_cases hbig_r : n ≤ 64 * r
  · calc n ^ 3 = n * n * n := by ring
      _ ≤ (4 * T) * (4 * T) * (64 * r) :=
          Nat.mul_le_mul (Nat.mul_le_mul hT_lb hT_lb) hbig_r
      _ = 1024 * T ^ 2 * r := by ring
      _ ≤ 6400 * T ^ 2 * r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  -- Easy case 2: very large time `n ^ 2 ≤ T`.
  · push Not at hbig_r
    by_cases hbig_T : n ^ 2 ≤ T
    · calc n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
        _ = (n ^ 2) ^ 2 * 1 := by ring
        _ ≤ T ^ 2 * r := Nat.mul_le_mul (Nat.pow_le_pow_left hbig_T 2) (by omega)
        _ ≤ 6400 * T ^ 2 * r := by nlinarith
    -- Main Borodin–Cook stage decomposition: `64 * r < n` and `T < n ^ 2`.
    · push Not at hbig_T
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have hTS' := P.hasTimeSpace_iff.mp hTS
      -- Stage length `q = ⌊√(n r / 8)⌋`: satisfies `8 q² ≤ n r ≤ 64 q²` and `2 r ≤ q < n`.
      let q : ℕ := Nat.sqrt (n * r / 8)
      have h8q2_le : 8 * q ^ 2 ≤ n * r := by
        have hsq : q * q ≤ n * r / 8 := Nat.sqrt_le (n * r / 8)
        have hdm := Nat.div_mul_le_self (n * r) 8
        rw [sq]; omega
      have hq_ge2r : 2 * r ≤ q := by
        refine Nat.le_sqrt.mpr ?_
        have h1 : (2 * r) * (2 * r) * 8 ≤ n * r := by
          calc (2 * r) * (2 * r) * 8 = (32 * r) * r := by ring
            _ ≤ n * r := Nat.mul_le_mul_right r (by omega)
        exact (Nat.le_div_iff_mul_le (by norm_num)).mpr h1
      have hq_pos : 0 < q := by omega
      have hnr_le_64q2 : n * r ≤ 64 * q ^ 2 := by
        have hlt : n * r / 8 < (q + 1) * (q + 1) := Nat.lt_succ_sqrt (n * r / 8)
        have hle : (q + 1) * (q + 1) ≤ 4 * q ^ 2 := by
          have : 1 ≤ q := by omega
          calc (q + 1) * (q + 1) ≤ (2 * q) * (2 * q) := Nat.mul_le_mul (by omega) (by omega)
            _ = 4 * q ^ 2 := by ring
        have hdm := Nat.div_add_mod (n * r) 8
        have hmod : (n * r) % 8 < 8 := Nat.mod_lt _ (by norm_num)
        omega
      -- Number of stages `ℓ = ⌈P.time / q⌉`: satisfies `P.time ≤ ℓ * q ≤ T + q` and `ℓ ≤ n ^ 2`.
      let ℓ : ℕ := (P.time + q - 1) / q
      have hℓ_cover : P.time ≤ ℓ * q := by
        have hdm : q * ℓ + (P.time + q - 1) % q = P.time + q - 1 :=
          Nat.div_add_mod (P.time + q - 1) q
        have hmod : (P.time + q - 1) % q < q := Nat.mod_lt (P.time + q - 1) hq_pos
        rw [mul_comm q ℓ] at hdm
        omega
      have hℓq_le : ℓ * q ≤ T + q := by
        have hdm : ℓ * q ≤ P.time + q - 1 := Nat.div_mul_le_self (P.time + q - 1) q
        have hpt : P.time ≤ T := hTS'.1
        omega
      have hℓ_le_n2 : ℓ ≤ n ^ 2 := by
        by_contra! hgt
        have h3 : (n ^ 2 + 1) * q ≤ T + q := (Nat.mul_le_mul_right q hgt).trans hℓq_le
        have h4 : n ^ 2 * 1 ≤ n ^ 2 * q := Nat.mul_le_mul_left _ hq_pos
        nlinarith
      -- Power-of-two budget: `2 ^ r = 32 * 2 ^ S * (2 ^ L) ^ 2 ≥ 32 * 2 ^ S * n ^ 2`.
      have h2r_gt : 32 * 2 ^ S * n ^ 2 ≤ 2 ^ r := by
        have heq' : 2 ^ r = 2 ^ S * (2 ^ L) ^ 2 * 32 := by
          change 2 ^ (S + 2 * L + 5) = _
          rw [pow_add, pow_add, mul_comm 2 L, pow_mul]
          norm_num
        rw [heq']
        have hn2 : n ^ 2 ≤ (2 ^ L) ^ 2 := Nat.pow_le_pow_left hn_lt_2L.le 2
        have hmul := Nat.mul_le_mul_left (2 ^ S) hn2
        nlinarith
      -- Global fiber threshold `B = 3 * L + 6`: satisfies `6 ≤ B`, `16 * B ≤ n`, `8 * n ≤ 2 ^ B`.
      let B : ℕ := 3 * L + 6
      have h16B_le_n : 16 * B ≤ n := by dsimp [B, r] at hbig_r ⊢; omega
      let G : Finset (Fin n → Fin n) := Finset.univ.filter fun f : Fin n → Fin n ↦
        P.pathOutputs f = LayeredBranchingProgram.vecGraph (twoStepPointerChasing f)
      -- Bad₀: some element `y : Fin n` has preimage size `≥ B`. Bound: `8 * Bad₀.card ≤ n ^ n`.
      let Bad0 : Finset (Fin n → Fin n) := Finset.univ.filter fun f : Fin n → Fin n ↦
        ∃ y : Fin n, B ≤ (Finset.univ.filter fun x ↦ f x = y).card
      have hBad0 : 8 * Bad0.card ≤ n ^ n := by
        have hcov0 : Bad0 ⊆ Finset.univ.biUnion fun y : Fin n ↦
            ((Finset.univ : Finset (Fin n)).powersetCard B).biUnion fun I ↦
              Finset.univ.filter fun f : Fin n → Fin n ↦ ∀ x ∈ I, f x = y := by
          intro f hf
          obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hf).2
          obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hy
          exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_univ y, Finset.mem_biUnion.mpr
            ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hIcard⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ f,
                fun x hx ↦ (Finset.mem_filter.mp (hIsub hx)).2⟩⟩⟩
        have hfix : ∀ (y : Fin n) (I : Finset (Fin n)), I.card = B →
            (Finset.univ.filter fun f : Fin n → Fin n ↦ ∀ x ∈ I, f x = y).card = n ^ (n - B) := by
          intro y I hIB
          have hc := card_subfun_landing_in (Finset.univ : Finset (Fin n)) I
            (Finset.subset_univ I) (fun _ ↦ {y})
          simp only [Finset.prod_const, Finset.card_singleton, one_pow, one_mul,
            Finset.card_univ, Fintype.card_fin, hIB] at hc
          rw [← hc, ← Fintype.card_coe, ← Fintype.card_coe]
          exact Fintype.card_congr (Equiv.subtypeEquiv
            { toFun := fun f (x : (Finset.univ : Finset (Fin n))) ↦ f x.1
              invFun := fun g x ↦ g ⟨x, Finset.mem_univ x⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
            fun f ↦ by simp)
        have hcard0 : Bad0.card ≤ n * (n.choose B * n ^ (n - B)) := by
          calc Bad0.card ≤ ∑ y : Fin n,
                (((Finset.univ : Finset (Fin n)).powersetCard B).biUnion fun I ↦
                  Finset.univ.filter fun f : Fin n → Fin n ↦ ∀ x ∈ I, f x = y).card :=
                (Finset.card_le_card hcov0).trans Finset.card_biUnion_le
            _ ≤ ∑ y : Fin n, ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard B,
                (Finset.univ.filter fun f : Fin n → Fin n ↦ ∀ x ∈ I, f x = y).card :=
                Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
            _ = ∑ _y : Fin n, ∑ _I ∈ (Finset.univ : Finset (Fin n)).powersetCard B,
                n ^ (n - B) :=
                Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun I hI ↦
                  hfix y I (Finset.mem_powersetCard.mp hI).2
            _ = n * (n.choose B * n ^ (n - B)) := by simp [Finset.card_powersetCard]
        have hBn : B ≤ n := by omega
        have hchB : 2 ^ B * (n.choose B * n ^ (n - B)) ≤ n ^ n := by
          calc 2 ^ B * (n.choose B * n ^ (n - B))
              ≤ B.factorial * (n.choose B * n ^ (n - B)) :=
                Nat.mul_le_mul_right _ (two_pow_le_factorial (by dsimp [B]; omega))
            _ = (B.factorial * n.choose B) * n ^ (n - B) := by ring
            _ ≤ n ^ B * n ^ (n - B) := by
                rw [← Nat.descFactorial_eq_factorial_mul_choose]
                exact Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow n B)
            _ = n ^ n := by rw [← pow_add, Nat.add_sub_of_le hBn]
        have h8n_le_2B : 8 * n ≤ 2 ^ B := by
          have heq : 2 ^ B = (2 ^ L) ^ 3 * 64 := by
            change 2 ^ (3 * L + 6) = _; rw [pow_add, mul_comm 3 L, pow_mul]; norm_num
          have hn1 : n ≤ (2 ^ L) ^ 3 :=
            hn_lt_2L.le.trans (Nat.le_self_pow (by norm_num) (2 ^ L))
          rw [heq]; nlinarith
        have hmul : 2 ^ B * (8 * Bad0.card) ≤ 2 ^ B * n ^ n := by
          calc 2 ^ B * (8 * Bad0.card)
              ≤ 2 ^ B * (8 * (n * (n.choose B * n ^ (n - B)))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 8 hcard0)
            _ = (8 * n) * (2 ^ B * (n.choose B * n ^ (n - B))) := by ring
            _ ≤ (8 * n) * n ^ n := Nat.mul_le_mul_left _ hchB
            _ ≤ 2 ^ B * n ^ n := Nat.mul_le_mul_right _ h8n_le_2B
        exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos B)
      -- Per-stage query sets `Q k` (`|Q k| ≤ q`) and stage bad events `Bad1 k`, `Bad2 k`, `Bad3 k`.
      let Q : Fin ℓ → Finset (Fin n) := fun k ↦
        P.stageQuerySet hobl (P.stageStart q k.val) (P.stageLen q k.val)
      have hQ_le : ∀ k : Fin ℓ, (Q k).card ≤ q := fun k ↦
        (P.card_stageQuerySet_le hobl _ _).trans (P.stageLen_le q k.val)
      let stgOut : Fin ℓ → (Fin n → Fin n) → Finset (Fin n × Fin n) := fun k f ↦
        P.stageOutputs f (P.stageStart q k.val) (P.stageLen q k.val)
          (P.stageStart_add_stageLen_le q k.val)
      let Bad1 : Fin ℓ → Finset (Fin n → Fin n) := fun k ↦
        Finset.univ.filter fun f : Fin n → Fin n ↦ r ≤ ((Q k).filter fun x ↦ f x ∈ Q k).card
      let Bad2 : Fin ℓ → Finset (Fin n → Fin n) := fun k ↦
        Finset.univ.filter fun f : Fin n → Fin n ↦ ((Q k).image f).card + r ≤ (Q k).card
      let Bad3 : Fin ℓ → Finset (Fin n → Fin n) := fun k ↦
        Finset.univ.filter fun f : Fin n → Fin n ↦
          f ∈ G ∧ f ∉ Bad0 ∧ f ∉ Bad1 k ∧ f ∉ Bad2 k ∧ 5 * r ≤ (stgOut k f).card
      -- Key algebraic helper: `q.choose r * q ^ r * n ^ (n - r) ≤ n ^ n / 2 ^ r`.
      have hq_tail : 2 ^ r * (q.choose r * q ^ r * n ^ (n - r)) ≤ n ^ n := by
        have hrn : r ≤ n := by omega
        have hmul : r ^ r * (2 ^ r * (q.choose r * q ^ r * n ^ (n - r))) ≤ r ^ r * n ^ n := by
          calc r ^ r * (2 ^ r * (q.choose r * q ^ r * n ^ (n - r)))
              = 2 ^ r * (r ^ r * q.choose r) * q ^ r * n ^ (n - r) := by ring
            _ ≤ 2 ^ r * (4 * q) ^ r * q ^ r * n ^ (n - r) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                  (Nat.mul_le_mul_left _ (pow_self_mul_choose_le q r)))
            _ = (8 * q ^ 2) ^ r * n ^ (n - r) := by
                rw [← mul_pow, ← mul_pow]; congr 2; ring
            _ ≤ (n * r) ^ r * n ^ (n - r) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h8q2_le r)
            _ = r ^ r * (n ^ r * n ^ (n - r)) := by rw [mul_pow]; ring
            _ = r ^ r * n ^ n := by rw [← pow_add, Nat.add_sub_of_le hrn]
        exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega) r)
      have hBad1 : ∀ k : Fin ℓ, 2 ^ r * (Bad1 k).card ≤ n ^ n := by
        intro k
        have hcov1 : Bad1 k ⊆ ((Q k).powersetCard r).biUnion fun I ↦
            Finset.univ.filter fun f : Fin n → Fin n ↦ ∀ x ∈ I, f x ∈ Q k := by
          intro f hf
          obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hf).2
          exact Finset.mem_biUnion.mpr ⟨I, Finset.mem_powersetCard.mpr
            ⟨hIsub.trans (Finset.filter_subset _ _), hIcard⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ f,
              fun x hx ↦ (Finset.mem_filter.mp (hIsub hx)).2⟩⟩
        have hcard1 : (Bad1 k).card ≤ q.choose r * q ^ r * n ^ (n - r) := by
          calc (Bad1 k).card ≤ ∑ I ∈ (Q k).powersetCard r,
                (Finset.univ.filter fun f : Fin n → Fin n ↦ ∀ x ∈ I, f x ∈ Q k).card :=
                (Finset.card_le_card hcov1).trans Finset.card_biUnion_le
            _ = ∑ _I ∈ (Q k).powersetCard r, (Q k).card ^ r * n ^ (n - r) := by
                refine Finset.sum_congr rfl fun I hI ↦ ?_
                have hIr : I.card = r := (Finset.mem_powersetCard.mp hI).2
                have hc := card_subfun_landing_in (Finset.univ : Finset (Fin n)) I
                  (Finset.subset_univ I) (fun _ ↦ Q k)
                simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hIr] at hc
                rw [← hc, ← Fintype.card_coe, ← Fintype.card_coe]
                exact Fintype.card_congr (Equiv.subtypeEquiv
                  { toFun := fun f (x : (Finset.univ : Finset (Fin n))) ↦ f x.1
                    invFun := fun g x ↦ g ⟨x, Finset.mem_univ x⟩
                    left_inv := fun _ ↦ rfl
                    right_inv := fun _ ↦ rfl }
                  fun f ↦ by simp)
            _ = (Q k).card.choose r * (Q k).card ^ r * n ^ (n - r) := by
                simp [Finset.card_powersetCard, mul_assoc]
            _ ≤ q.choose r * q ^ r * n ^ (n - r) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.choose_le_choose r (hQ_le k))
                  (Nat.pow_le_pow_left (hQ_le k) r))
        exact (Nat.mul_le_mul_left (2 ^ r) hcard1).trans hq_tail
      have hBad2 : ∀ k : Fin ℓ, 2 ^ r * (Bad2 k).card ≤ n ^ n := by
        intro k
        have hcov2 : Bad2 k ⊆ ((Q k).powersetCard r).biUnion fun I ↦
            Finset.univ.filter fun f : Fin n → Fin n ↦
              ∀ x ∈ I, ∃ x' ∈ Q k, x' < x ∧ f x' = f x := by
          intro f hf
          have hcoll : ((Q k).image f).card + r ≤ (Q k).card := (Finset.mem_filter.mp hf).2
          let reps := (Q k).filter fun x ↦ ∃ x' ∈ Q k, x' < x ∧ f x' = f x
          let uniq := Q k \ reps
          have hinj : Set.InjOn f (uniq : Set (Fin n)) := by
            intro x₁ hx₁ x₂ hx₂ heq
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hlt
            · rcases Finset.mem_sdiff.mp hx₂ with ⟨h2Q, h2n⟩
              exact h2n (Finset.mem_filter.mpr ⟨h2Q, x₁, (Finset.mem_sdiff.mp hx₁).1, hlt, heq⟩)
            · rcases Finset.mem_sdiff.mp hx₁ with ⟨h1Q, h1n⟩
              exact h1n (Finset.mem_filter.mpr ⟨h1Q, x₂, (Finset.mem_sdiff.mp hx₂).1, hlt,
                heq.symm⟩)
          have huniq_le : uniq.card ≤ ((Q k).image f).card := by
            rw [← Finset.card_image_of_injOn hinj]
            exact Finset.card_le_card (Finset.image_subset_image Finset.sdiff_subset)
          have hadd : uniq.card + reps.card = (Q k).card :=
            Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
          have hr_le : r ≤ reps.card := by omega
          obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hr_le
          exact Finset.mem_biUnion.mpr ⟨I, Finset.mem_powersetCard.mpr
            ⟨hIsub.trans (Finset.filter_subset _ _), hIcard⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ f,
              fun x hx ↦ (Finset.mem_filter.mp (hIsub hx)).2⟩⟩
        have hcard2 : (Bad2 k).card ≤ q.choose r * q ^ r * n ^ (n - r) := by
          calc (Bad2 k).card ≤ ∑ I ∈ (Q k).powersetCard r,
                (Finset.univ.filter fun f : Fin n → Fin n ↦
                  ∀ x ∈ I, ∃ x' ∈ Q k, x' < x ∧ f x' = f x).card :=
                (Finset.card_le_card hcov2).trans Finset.card_biUnion_le
            _ ≤ ∑ _I ∈ (Q k).powersetCard r, (Q k).card ^ r * n ^ (n - r) :=
                Finset.sum_le_sum fun I hI ↦ by
                  have hIr : I.card = r := (Finset.mem_powersetCard.mp hI).2
                  simpa [hIr] using card_repeat_subset_le (Q k) I
            _ = (Q k).card.choose r * (Q k).card ^ r * n ^ (n - r) := by
                simp [Finset.card_powersetCard, mul_assoc]
            _ ≤ q.choose r * q ^ r * n ^ (n - r) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.choose_le_choose r (hQ_le k))
                  (Nat.pow_le_pow_left (hQ_le k) r))
        exact (Nat.mul_le_mul_left (2 ^ r) hcard2).trans hq_tail
      -- Bound `Bad3 k`: condition on `g = f|_{Q k}` and start vertex `v` (`≤ 2 ^ S`).
      have hBad3 : ∀ k : Fin ℓ, 2 ^ r * (Bad3 k).card ≤ 2 * 2 ^ S * n ^ n := by
        intro k
        let Qk := Q k
        let Uk : Finset (Fin n) := Finset.univ \ Qk
        have hUk_card : Uk.card = n - Qk.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ Qk), Finset.card_univ,
            Fintype.card_fin]
        let h0 : Uk → Fin n := fun _ ↦ ⟨0, by omega⟩
        let aLayer : Fin (P.time + 1) :=
          ⟨P.stageStart q k.val,
            Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans (P.stageStart_add_stageLen_le q k.val))⟩
        have hfib_g : ∀ g : Qk → Fin n,
            2 ^ r * (Finset.univ.filter fun h : Uk → Fin n ↦
              mergeRestrict Qk g h ∈ Bad3 k).card ≤ 2 * 2 ^ S * n ^ Uk.card := by
          intro g
          let f0 := mergeRestrict Qk g h0
          -- If `g` already triggers `Bad1 k` or `Bad2 k`, the fiber is empty!
          by_cases hg_ok : ((Qk.filter fun x ↦ f0 x ∈ Qk).card < r) ∧
              (Qk.card < (Qk.image f0).card + r)
          · rcases hg_ok with ⟨hg1, hg2⟩
            let outV : Fin (P.width aLayer) → Finset (Fin n × Fin n) := fun v ↦
              P.stageOutputsFrom f0 (P.stageStart q k.val) (P.stageLen q k.val)
                (P.stageStart_add_stageLen_le q k.val) v
            let fibV : Fin (P.width aLayer) → Finset (Uk → Fin n) := fun v ↦
              Finset.univ.filter fun h : Uk → Fin n ↦
                mergeRestrict Qk g h ∈ Bad3 k ∧ P.stateAt (mergeRestrict Qk g h) aLayer = v
            have hcov_v : (Finset.univ.filter fun h : Uk → Fin n ↦
                mergeRestrict Qk g h ∈ Bad3 k) ⊆ Finset.univ.biUnion fibV := fun h hh ↦
              Finset.mem_biUnion.mpr ⟨P.stateAt (mergeRestrict Qk g h) aLayer, Finset.mem_univ _,
                Finset.mem_filter.mpr ⟨Finset.mem_univ h, (Finset.mem_filter.mp hh).2, rfl⟩⟩
            have hper_v : ∀ v : Fin (P.width aLayer), 2 ^ r * (fibV v).card ≤ 2 * n ^ Uk.card := by
              intro v
              by_cases hne_v : (fibV v).Nonempty
              · let hw := hne_v.choose
                rcases (Finset.mem_filter.mp hne_v.choose_spec).2 with ⟨hhw_b3, hhw_st⟩
                rcases (Finset.mem_filter.mp hhw_b3).2 with ⟨_, _, _, _, hhw_5r⟩
                have hstg_eq : ∀ h : Uk → Fin n, P.stateAt (mergeRestrict Qk g h) aLayer = v →
                    stgOut k (mergeRestrict Qk g h) = outV v := fun h hst ↦ by
                  dsimp only [stgOut, outV]
                  change P.stageOutputsFrom _ _ _ _ (P.stateAt (mergeRestrict Qk g h) aLayer) =
                    P.stageOutputsFrom _ _ _ _ v
                  rw [hst]
                  exact P.stageOutputsFrom_congr_of_isOblivious hobl _ _ _ v fun t h1 h2 ↦ by
                    have hqt : P.obliviousQuery hobl t ∈ Qk :=
                      P.obliviousQuery_mem_stageQuerySet hobl h1 h2
                    dsimp only [f0]
                    rw [mergeRestrict_of_mem Qk g h hqt, mergeRestrict_of_mem Qk g h0 hqt]
                refine card_stage_output_fiber_le hbig_r (by omega) h16B_le_n Qk g h0 hg1 hg2
                  (outV v) (hstg_eq hw hhw_st ▸ hhw_5r) (fibV v) (fun h hh ↦ ?_)
                  (fun h hh y ↦ ?_)
                · rcases (Finset.mem_filter.mp hh).2 with ⟨hb3, hst⟩
                  have hG : P.pathOutputs (mergeRestrict Qk g h) = _ :=
                    (Finset.mem_filter.mp (Finset.mem_filter.mp hb3).2.1).2
                  rw [← hG, ← hstg_eq h hst]
                  exact P.stageOutputs_subset_pathOutputs _ _ _ _
                · have hnot0 : mergeRestrict Qk g h ∉ Bad0 :=
                    (Finset.mem_filter.mp (Finset.mem_filter.mp hh).2.1).2.2.1
                  by_contra! hge
                  exact hnot0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hge⟩)
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne_v, Finset.card_empty, mul_zero]
                exact Nat.zero_le _
            calc 2 ^ r * (Finset.univ.filter fun h : Uk → Fin n ↦
                  mergeRestrict Qk g h ∈ Bad3 k).card
                ≤ ∑ v : Fin (P.width aLayer), 2 ^ r * (fibV v).card := by
                  rw [← Finset.mul_sum]
                  exact Nat.mul_le_mul_left _
                    ((Finset.card_le_card hcov_v).trans Finset.card_biUnion_le)
              _ ≤ ∑ _v : Fin (P.width aLayer), 2 * n ^ Uk.card :=
                  Finset.sum_le_sum fun v _ ↦ hper_v v
              _ = P.width aLayer * (2 * n ^ Uk.card) := by simp
              _ ≤ 2 ^ S * (2 * n ^ Uk.card) := Nat.mul_le_mul_right _ (hTS'.2 aLayer)
              _ = 2 * 2 ^ S * n ^ Uk.card := by ring
          · have hemp : (Finset.univ.filter fun h : Uk → Fin n ↦
                mergeRestrict Qk g h ∈ Bad3 k) = ∅ := by
              refine Finset.eq_empty_iff_forall_notMem.mpr fun h hh ↦ hg_ok ?_
              rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hh).2).2 with
                ⟨_, _, hn1, hn2, _⟩
              have hagree : ∀ x ∈ Qk, mergeRestrict Qk g h x = f0 x := fun x hx ↦ by
                dsimp only [f0]
                rw [mergeRestrict_of_mem Qk g h hx, mergeRestrict_of_mem Qk g h0 hx]
              have he1 : (Qk.filter fun x ↦ mergeRestrict Qk g h x ∈ Qk) =
                  Qk.filter fun x ↦ f0 x ∈ Qk :=
                Finset.filter_congr fun x hx ↦ by rw [hagree x hx]
              have he2 : Qk.image (mergeRestrict Qk g h) = Qk.image f0 :=
                Finset.image_congr hagree
              simp only [Bad1, Bad2, Finset.mem_filter, Finset.mem_univ, true_and,
                not_le] at hn1 hn2
              exact ⟨he1 ▸ hn1, he2 ▸ hn2⟩
            rw [hemp, Finset.card_empty, mul_zero]; exact Nat.zero_le _
        have hB3_split := card_filter_eq_sum_restrict Qk (· ∈ Bad3 k)
        rw [Finset.filter_univ_mem] at hB3_split
        rw [hB3_split, Finset.mul_sum]
        calc (∑ g : Qk → Fin n, 2 ^ r * (Finset.univ.filter fun h : Uk → Fin n ↦
              mergeRestrict Qk g h ∈ Bad3 k).card)
            ≤ ∑ _g : Qk → Fin n, 2 * 2 ^ S * n ^ Uk.card :=
              Finset.sum_le_sum fun g _ ↦ hfib_g g
          _ = n ^ Qk.card * (2 * 2 ^ S * n ^ Uk.card) := by simp
          _ = 2 * 2 ^ S * (n ^ Qk.card * n ^ Uk.card) := by ring
          _ = 2 * 2 ^ S * n ^ n := by
              rw [← pow_add, hUk_card, Nat.add_sub_of_le ((Finset.card_le_univ Qk).trans_eq
                (Fintype.card_fin n))]
      -- Grand union bound over `Bad0` and all `ℓ` stages leaves at least one good input `f*`!
      let StageBad : Finset (Fin n → Fin n) :=
        Finset.univ.biUnion fun k : Fin ℓ ↦ Bad1 k ∪ Bad2 k ∪ Bad3 k
      have hStageBad : 8 * StageBad.card ≤ n ^ n := by
        have h1 : 2 ^ r * StageBad.card ≤ ℓ * (4 * 2 ^ S * n ^ n) := by
          calc 2 ^ r * StageBad.card
              ≤ ∑ k : Fin ℓ, 2 ^ r * (Bad1 k ∪ Bad2 k ∪ Bad3 k).card := by
                rw [← Finset.mul_sum]
                exact Nat.mul_le_mul_left _ Finset.card_biUnion_le
            _ ≤ ∑ _k : Fin ℓ, 4 * 2 ^ S * n ^ n := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                have hu : (Bad1 k ∪ Bad2 k ∪ Bad3 k).card ≤
                    (Bad1 k).card + (Bad2 k).card + (Bad3 k).card :=
                  (Finset.card_union_le _ _).trans
                    (Nat.add_le_add_right (Finset.card_union_le _ _) _)
                have h2S : 1 ≤ 2 ^ S := Nat.one_le_two_pow
                have b1 := hBad1 k; have b2 := hBad2 k; have b3 := hBad3 k
                have hm := Nat.mul_le_mul_left (2 ^ r) hu
                have : n ^ n ≤ 2 ^ S * n ^ n := Nat.le_mul_of_pos_left _ h2S
                nlinarith
            _ = ℓ * (4 * 2 ^ S * n ^ n) := by simp
        have h2 : 2 ^ r * (8 * StageBad.card) ≤ 2 ^ r * n ^ n := by
          calc 2 ^ r * (8 * StageBad.card) = 8 * (2 ^ r * StageBad.card) := by ring
            _ ≤ 8 * (ℓ * (4 * 2 ^ S * n ^ n)) := Nat.mul_le_mul_left 8 h1
            _ ≤ 8 * (n ^ 2 * (4 * 2 ^ S * n ^ n)) :=
                Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ hℓ_le_n2)
            _ = (32 * 2 ^ S * n ^ 2) * n ^ n := by ring
            _ ≤ 2 ^ r * n ^ n := Nat.mul_le_mul_right _ h2r_gt
        exact Nat.le_of_mul_le_mul_left h2 (Nat.two_pow_pos r)
      have hex_good : (G \ (Bad0 ∪ StageBad)).Nonempty := by
        refine Finset.card_pos.mp ?_
        have hbad_c : (Bad0 ∪ StageBad).card ≤ Bad0.card + StageBad.card :=
          Finset.card_union_le _ _
        have hsd : G.card ≤ (G \ (Bad0 ∪ StageBad)).card + (Bad0 ∪ StageBad).card := by
          have := Finset.card_sdiff_add_card_inter G (Bad0 ∪ StageBad)
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G) (s₂ := Bad0 ∪ StageBad))
          omega
        have hpos : 0 < n ^ n := pow_pos (by omega) n
        change n ^ n ≤ 2 * G.card at hgood
        omega
      obtain ⟨fStar, hfStar⟩ := hex_good
      rcases Finset.mem_sdiff.mp hfStar with ⟨hfG, hfNotBad⟩
      simp only [Finset.mem_union, not_or] at hfNotBad
      rcases hfNotBad with ⟨hfNot0, hfNotStg⟩
      have hper_stg : ∀ k : Fin ℓ, (stgOut k fStar).card < 5 * r := by
        intro k
        by_contra! hge
        have hnk : fStar ∉ Bad1 k ∪ Bad2 k ∪ Bad3 k := fun hm ↦
          hfNotStg (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hm⟩)
        simp only [Finset.mem_union, not_or] at hnk
        rcases hnk with ⟨⟨hnk1, hnk2⟩, hnk3⟩
        exact hnk3 (Finset.mem_filter.mpr
          ⟨Finset.mem_univ fStar, hfG, hfNot0, hnk1, hnk2, hge⟩)
      have hn_le_5rℓ : n ≤ ℓ * (5 * r) := by
        have hout_n : (P.pathOutputs fStar).card = n := by
          rw [(Finset.mem_filter.mp hfG).2, LayeredBranchingProgram.card_vecGraph,
            Fintype.card_fin]
        calc n = (P.pathOutputs fStar).card := hout_n.symm
          _ ≤ ∑ k : Fin ℓ, (stgOut k fStar).card :=
              P.card_pathOutputs_le_sum_stages fStar hq_pos hℓ_cover
          _ ≤ ∑ _k : Fin ℓ, 5 * r := Finset.sum_le_sum fun k _ ↦ (hper_stg k).le
          _ = ℓ * (5 * r) := by simp
      have hnq_le : n * q ≤ 10 * r * T := by
        have h1 : n * q ≤ 5 * r * (T + q) := by
          calc n * q ≤ (ℓ * (5 * r)) * q := Nat.mul_le_mul_right q hn_le_5rℓ
            _ = 5 * r * (ℓ * q) := by ring
            _ ≤ 5 * r * (T + q) := Nat.mul_le_mul_left _ hℓq_le
        have h2 : 10 * r * q ≤ n * q := Nat.mul_le_mul_right q (by omega)
        have h3 : 5 * r * (T + q) = 5 * r * T + 5 * r * q := mul_add _ _ _
        have h4 : 10 * r * q = 5 * r * q + 5 * r * q := by ring
        have h5 : 10 * r * T = 5 * r * T + 5 * r * T := by ring
        omega
      have hmul_r : n ^ 3 * r ≤ 6400 * T ^ 2 * r * r := by
        calc n ^ 3 * r = n ^ 2 * (n * r) := by ring
          _ ≤ n ^ 2 * (64 * q ^ 2) := Nat.mul_le_mul_left _ hnr_le_64q2
          _ = 64 * (n * q) ^ 2 := by ring
          _ ≤ 64 * (10 * r * T) ^ 2 := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hnq_le 2)
          _ = 6400 * T ^ 2 * r * r := by ring
      have hr_pos : 0 < r := Nat.lt_of_lt_of_le (by norm_num) hr_ge20
      exact Nat.le_of_mul_le_mul_right hmul_r hr_pos

/-- **Proposition 4.1 (`\label{prop:2pc}`, `main.tex:269-271`).**
Any randomized oblivious layered branching program with space `S` and time `T` that computes
`2-StepPointerChasing` with probability at least `1 / 2` requires
`T² · S ≥ Ω̃(n³)` (explicitly, `c · n³ / log₂(n + 2) ≤ T² · S` for all `n ≥ 21`, with `1 ≤ S`
automatically forced). -/
theorem prop_2pc :
    ∃ (c : ℝ), 0 < c ∧
      ∀ n ≥ 21, ∀ (S T : ℕ)
        (μ : RandomizedLayeredBP (Fin n) (Fin n) (Fin n × Fin n)),
        μ.HasTimeSpace S T →
        μ.IsOblivious →
        μ.ComputesVecWithProb (twoStepPointerChasing (n := n)) (1 / 2) →
        1 ≤ S ∧ c * (n : ℝ) ^ 3 / Real.logb 2 ((n : ℝ) + 2) ≤ (T : ℝ) ^ 2 * (S : ℝ) := by
  refine ⟨1 / 300000, by norm_num, fun n hn S T μ hTS hobl hprob ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨P, hPsupp, hcard⟩ :=
    RandomizedLayeredBP.exists_det_good_inputs_of_computesSetWithProb
      (RandomizedLayeredBP.computesVecWithProb_iff.mp hprob)
  have hPTS : P.HasTimeSpace S T := (RandomizedLayeredBP.hasTimeSpace_iff.mp hTS) P hPsupp
  have hPobl : P.IsOblivious := (RandomizedLayeredBP.isOblivious_iff.mp hobl) P hPsupp
  have hgood_nat : n ^ n ≤ 2 * (Finset.univ.filter fun f : Fin n → Fin n ↦
      P.pathOutputs f = LayeredBranchingProgram.vecGraph (twoStepPointerChasing f)).card := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hcard
    have h2 : ((n ^ n : ℕ) : ℝ) ≤
        ((2 * (Finset.univ.filter fun f : Fin n → Fin n ↦
          P.pathOutputs f = LayeredBranchingProgram.vecGraph
            (twoStepPointerChasing f)).card : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h2
  have hS1 : 1 ≤ S := one_le_space_of_det_oblivious_twoPC hn P hPTS hPobl hgood_nat
  refine ⟨hS1, ?_⟩
  have hlog_pos : 0 < Real.logb 2 ((n : ℝ) + 2) :=
    Real.logb_pos (by norm_num) (by linarith [show (21 : ℝ) ≤ n by exact_mod_cast hn])
  have hlog_ge4 : (4 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
    calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      _ ≤ Real.logb 2 ((n : ℝ) + 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num)
            (by linarith [show (21 : ℝ) ≤ n by exact_mod_cast hn])
  by_cases hn64 : 64 ≤ n
  · obtain ⟨_, hcub⟩ := det_avg_lower_bound_twoStepPointerChasing hn64 P hPTS hPobl hgood_nat
    have hnl : (Nat.log 2 n : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) := by
      have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) + 2 := by
        have h1 : (2 ^ Nat.log 2 n : ℕ) ≤ n := Nat.pow_log_le_self 2 (by omega)
        have h1r : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_pow, Nat.cast_ofNat] at h1r
        linarith
      calc (Nat.log 2 n : ℝ) = Real.logb 2 ((2 : ℝ) ^ Nat.log 2 n) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ ≤ Real.logb 2 ((n : ℝ) + 2) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
    have hSr : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS1
    have hr_ub : ((S + 2 * Nat.log 2 n + 7 : ℕ) : ℝ) ≤
        5 * (S : ℝ) * Real.logb 2 ((n : ℝ) + 2) := by
      push_cast; nlinarith
    have hcub_r : (n : ℝ) ^ 3 ≤
        6400 * (T : ℝ) ^ 2 * ((S + 2 * Nat.log 2 n + 7 : ℕ) : ℝ) := by
      exact_mod_cast hcub
    have hcomb : (n : ℝ) ^ 3 ≤
        32000 * ((T : ℝ) ^ 2 * (S : ℝ)) * Real.logb 2 ((n : ℝ) + 2) := by
      nlinarith [sq_nonneg (T : ℝ)]
    rw [div_le_iff₀ hlog_pos]
    nlinarith [pow_pos (show (0 : ℝ) < n by positivity) 3]
  · -- Finite range `21 ≤ n < 64`: `T ≥ 1` and `S ≥ 1`, so `T² S ≥ 1 ≥ n³ / (300000 · 4)`.
    have hT1 : 1 ≤ T := by
      by_contra hT0
      have hTeq : T = 0 := by omega
      have hPt0 : P.time = 0 := by have := (P.hasTimeSpace_iff.mp hPTS).1; omega
      have hemp : ∀ f : Fin n → Fin n, P.pathOutputs f = ∅ := fun f ↦
        Finset.eq_empty_iff_forall_notMem.mpr fun o ho ↦ by
        obtain ⟨t, _⟩ := P.mem_pathOutputs_iff.mp ho
        exact absurd t.isLt (by omega)
      have hG0 : (Finset.univ.filter fun f : Fin n → Fin n ↦
          P.pathOutputs f = LayeredBranchingProgram.vecGraph (twoStepPointerChasing f)) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun f hf ↦ ?_
        have heq := (Finset.mem_filter.mp hf).2
        rw [hemp f] at heq
        have hc := congrArg Finset.card heq
        simp [Fintype.card_fin] at hc
        omega
      rw [hG0, Finset.card_empty, mul_zero] at hgood_nat
      exact absurd hgood_nat (not_le_of_gt (pow_pos (by omega) n))
    have hTS1 : (1 : ℝ) ≤ (T : ℝ) ^ 2 * (S : ℝ) := by
      have hTr : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
      have hSr : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS1
      nlinarith
    have hn_lt : (n : ℝ) ≤ 63 := by exact_mod_cast (show n ≤ 63 by omega)
    rw [div_le_iff₀ hlog_pos]
    have hcub63 : (n : ℝ) ^ 3 ≤ 63 ^ 3 := pow_le_pow_left₀ (by positivity) hn_lt 3
    nlinarith

end Papers.arxiv_2306_15817
