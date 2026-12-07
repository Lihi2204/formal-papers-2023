module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Polujan, Enes Pasalic, Sadmir
   Kudin, Fengrong Zhang, "Bent functions satisfying the dual bent condition and permutations
   with the $(\mathcal{A}_m)$ property", arXiv:2310.10162, https://arxiv.org/abs/2310.10162.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10162.PartialSpreadDimZero

import Mathlib.Data.Nat.Bitwise
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Dimension `1`, `2`, and `3` Subspace Eliminations for $\mathcal{PS}^{\#}$

Provides the bitmask index bound `lt_of_testBit_true` and dimension-case lemmas for
`dim(W ⊓ subU0) ≥ 1`:
- `dim_ge_two_minus_absurd`: eliminates `dim ≥ 2` in $\mathcal{PS}^-$.
- `dim1_minus_cand_mem`: produces a candidate and `dim1CMaskExact` hit for `dim = 1` in
  $\mathcal{PS}^-$.
- `dim1_plus_absurd`, `dim2_plus_absurd`: eliminate `dim = 1, 2` in $\mathcal{PS}^+$.
- `dim3_plus_cand`: shows `dim3AnyMask` hits `vecToNat c0` for `dim = 3` in $\mathcal{PS}^+$.
-/

public section

namespace Papers.arxiv_2310_10162

open BooleanFunction Finset

lemma lt_of_testBit_true {n m k : ℕ} (hm : m < 2 ^ k) (ht : m.testBit n = true) :
    n < k := by
  by_contra h
  have hf := Nat.testBit_lt_two_pow
    (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h)))
  rw [ht] at hf
  exact Bool.false_ne_true hf.symm

private lemma spanMask3_lt {a b c : ℕ} (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    spanMask3 a b c < 2 ^ 32 := by
  have hsh : ∀ k, k < 32 → 1 <<< k < 2 ^ 32 := fun k hk ↦ by
    rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) hk
  rw [spanMask3_def]
  refine Nat.or_lt_two_pow (n := 32) (Nat.or_lt_two_pow (n := 32) (Nat.or_lt_two_pow (n := 32)
    (Nat.or_lt_two_pow (n := 32) (Nat.or_lt_two_pow (n := 32) (Nat.or_lt_two_pow (n := 32)
      (hsh _ ha) (hsh _ hb)) (hsh _ hc))
      (hsh _ (Nat.xor_lt_two_pow (n := 5) ha hb)))
    (hsh _ (Nat.xor_lt_two_pow (n := 5) ha hc)))
    (hsh _ (Nat.xor_lt_two_pow (n := 5) hb hc)))
    (hsh _ (Nat.xor_lt_two_pow (n := 5) (Nat.xor_lt_two_pow (n := 5) ha hb) hc))

private lemma spanMask2_lt {a b : ℕ} (ha : a < 32) (hb : b < 32) : spanMask2 a b < 2 ^ 32 := by
  have hsh : ∀ k, k < 32 → 1 <<< k < 2 ^ 32 := fun k hk ↦ by
    rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) hk
  rw [spanMask2_def]
  exact Nat.or_lt_two_pow (n := 32) (Nat.or_lt_two_pow (n := 32) (hsh _ ha) (hsh _ hb))
    (hsh _ (Nat.xor_lt_two_pow (n := 5) ha hb))

lemma dim_ge_two_minus_absurd {u c0 : Fin 8 → ZMod 2}
    {W : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hdim : 2 ≤ Module.finrank (ZMod 2) ↥(W ⊓ subU0))
    (hAff : PsAffProp 1 u c0 W) : False := by
  let B := Module.finBasis (ZMod 2) ↥(W ⊓ subU0)
  let i0 : Fin (Module.finrank (ZMod 2) ↥(W ⊓ subU0)) := ⟨0, by omega⟩
  let i1 : Fin (Module.finrank (ZMod 2) ↥(W ⊓ subU0)) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set v : Fin 8 → ZMod 2 := (B i0).1
  set w : Fin 8 → ZMod 2 := (B i1).1
  have hv0 : v ≠ 0 := fun h ↦ B.ne_zero i0 (Subtype.ext h)
  have hw0 : w ≠ 0 := fun h ↦ B.ne_zero i1 (Subtype.ext h)
  have hvw : v ≠ w := fun h ↦ hi01 (B.injective (Subtype.ext h))
  have h4 := four_point_fFast_of_psAff (deltaN := 1) (by decide) hAff (B i0).2.1 (B i1).2.1 hv0 hw0
    hvw
  rw [fFast_four_point_expand] at h4
  obtain ⟨xv, hxv⟩ := (mem_subU0_iff v).mp (B i0).2.2
  obtain ⟨xw, hxw⟩ := (mem_subU0_iff w).mp (B i1).2.2
  have hvw0 : vecToNat (split35 v).2 = 0 := by
    rw [hxv, split35.apply_symm_apply, vecToNat_zero]
  have hww0 : vecToNat (split35 w).2 = 0 := by
    rw [hxw, split35.apply_symm_apply, vecToNat_zero]
  dsimp only [v, w] at hvw0 hww0
  simp only [hvw0, hww0, Nat.xor_zero, Nat.xor_self, dot3_zero_right, Nat.zero_xor] at h4
  exact absurd h4 (by decide)

lemma dim1_minus_cand_mem {u c0 : Fin 8 → ZMod 2}
    {W : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hW : Module.finrank (ZMod 2) W = 4)
    (hdim1 : Module.finrank (ZMod 2) ↥(W ⊓ subU0) = 1)
    (hAff : PsAffProp 1 u c0 W)
    (hwh : ((whNegMaskVal >>> vecToNat c0) &&& 1) =
      fFast (vecToNat (split35 u).1) (vecToNat (split35 u).2) ^^^
        parity8 (vecToNat c0 &&& vecToNat u)) :
    let ux := vecToNat (split35 u).1
    let uw := vecToNat (split35 u).2
    let fu := fFast ux uw
    let cands3 := forNat 7 (fun ax0 acc ↦
      let ax := ax0 + 1
      let zMask := forNat 32 (fun w m ↦
        if dot3 ax (getPi (uw ^^^ w) ^^^ getPi uw) != 0 then m ||| (1 <<< w) else m) 0
      sub3List.foldl (fun a (p0, p1, p2, q0, q1, w1, w2, w3, sm) ↦
        if (zMask &&& sm) == sm then (ax, p0, p1, p2, q0, q1, w1, w2, w3) :: a else a) acc) []
    let cands := cands3.foldl (fun acc (ax, p0, p1, p2, q0, q1, w1, w2, w3) ↦
      let pbit := if (ax &&& 1) != 0 then 1 else if (ax &&& 2) != 0 then 2 else 4
      let reps := forNat 8 (fun x l ↦ if (x &&& pbit) == 0 then x :: l else l) []
      let phi_ax := fFast (ux ^^^ ax) uw ^^^ fu ^^^ 1
      reps.foldl (fun acc1 l1 ↦
        let z1 := l1 ||| (w1 <<< 3); let f_z1 := fFast (ux ^^^ l1) (uw ^^^ w1)
        reps.foldl (fun acc2 l2 ↦
          let z2 := l2 ||| (w2 <<< 3); let f_z2 := fFast (ux ^^^ l2) (uw ^^^ w2)
          if (fu ^^^ f_z1 ^^^ f_z2 ^^^
              fFast (ux ^^^ l1 ^^^ l2) (uw ^^^ w1 ^^^ w2)) != 1 then acc2
          else
            reps.foldl (fun acc3 l3 ↦
              let z3 := l3 ||| (w3 <<< 3); let f_z3 := fFast (ux ^^^ l3) (uw ^^^ w3)
              if (fu ^^^ f_z1 ^^^ f_z3 ^^^
                  fFast (ux ^^^ l1 ^^^ l3) (uw ^^^ w1 ^^^ w3)) != 1 then acc3
              else if (fu ^^^ f_z2 ^^^ f_z3 ^^^
                  fFast (ux ^^^ l2 ^^^ l3) (uw ^^^ w2 ^^^ w3)) != 1 then acc3
              else
                let phi1 := f_z1 ^^^ fu ^^^ 1; let phi2 := f_z2 ^^^ fu ^^^ 1
                let phi3 := f_z3 ^^^ fu ^^^ 1
                let ok := allNat 15 fun m0 ↦
                  let m := m0 + 1
                  let lx := (if (m &&& 1) != 0 then ax else 0) ^^^
                            (if (m &&& 2) != 0 then l1 else 0) ^^^
                            (if (m &&& 4) != 0 then l2 else 0) ^^^
                            (if (m &&& 8) != 0 then l3 else 0)
                  let bw := (if (m &&& 2) != 0 then w1 else 0) ^^^
                            (if (m &&& 4) != 0 then w2 else 0) ^^^
                            (if (m &&& 8) != 0 then w3 else 0)
                  let ep := (if (m &&& 1) != 0 then phi_ax else 0) ^^^
                            (if (m &&& 2) != 0 then phi1 else 0) ^^^
                            (if (m &&& 4) != 0 then phi2 else 0) ^^^
                            (if (m &&& 8) != 0 then phi3 else 0)
                  (fFast (ux ^^^ lx) (uw ^^^ bw) ^^^ fu ^^^ 1) == ep
                if ok then
                  (ax, z1, z2, z3, w1, w2, w3, p0, p1, p2, q0, q1,
                    phi_ax, phi1, phi2, phi3) :: acc3
                else acc3) acc2) acc1) acc) []
    cands3 ≠ [] ∧ ∃ (ax z1 z2 z3 w1 w2 w3 p0 p1 p2 q0 q1 phi_ax phi1 phi2 phi3 : ℕ),
      0 < ax ∧ ax < 8 ∧ split35.symm (natToVec 3 ax, 0) ∈ W ∧
      (ax, z1, z2, z3, w1, w2, w3, p0, p1, p2, q0, q1, phi_ax, phi1, phi2, phi3) ∈ cands ∧
      (dim1CMaskExact (vecToNat u) fu ax z1 z2 z3 w1 w2 w3 p0 p1 p2 q0 q1
        phi_ax phi1 phi2 phi3).testBit (vecToNat c0) = true := by
  set ux := vecToNat (split35 u).1
  set uw := vecToNat (split35 u).2
  set fu := fFast ux uw
  have hux_lt : ux < 8 := vecToNat_lt _
  let B := Module.finBasis (ZMod 2) ↥(W ⊓ subU0)
  let i0 : Fin (Module.finrank (ZMod 2) ↥(W ⊓ subU0)) := ⟨0, by omega⟩
  set v_ax : Fin 8 → ZMod 2 := (B i0).1
  have hv_ax_W : v_ax ∈ W := (B i0).2.1
  have hv_ax_ne : v_ax ≠ 0 := fun h ↦ B.ne_zero i0 (Subtype.ext h)
  obtain ⟨lx_ax, hlx_ax⟩ := (mem_subU0_iff v_ax).mp (B i0).2.2
  set ax := vecToNat lx_ax
  have hax_lt : ax < 8 := vecToNat_lt _
  have hax_pos : 0 < ax := Nat.pos_of_ne_zero fun h ↦ hv_ax_ne (by
    have hx0 : lx_ax = 0 := (vecToNat_eq_zero_iff lx_ax).mp h
    rw [hlx_ax, hx0, Prod.mk_zero_zero, map_zero])
  have hv_ax_eq : split35.symm (natToVec 3 ax, 0) = v_ax := by
    rw [natToVec_vecToNat, ← hlx_ax]
  have hv_ax_mem : split35.symm (natToVec 3 ax, 0) ∈ W := by rwa [hv_ax_eq]
  have hv_ax_sp : vecToNat (split35 v_ax).1 = ax ∧ vecToNat (split35 v_ax).2 = 0 := by
    rw [hlx_ax, split35.apply_symm_apply]; exact ⟨rfl, vecToNat_zero⟩
  have hfrW : Module.finrank (ZMod 2) (W.map projW) = 3 := by
    have hadd := finrank_map_projW_add_finrank_inf_subU0 W hW
    omega
  obtain ⟨p0, p1, p2, q0, q1, w1, w2, w3, sm, hmem3, hw1, hw2, hw3, hsm⟩ :=
    exists_three_basis_of_finrank_three (W.map projW) hfrW
  have hsub3_ok := List.all_eq_true.mp subspace_and_dim12_plus_ok.2.2.2.2.2.2.1 _ hmem3
  dsimp only at hsub3_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsub3_ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0_lt, hp1_lt⟩, hp2_lt⟩, hq0_lt⟩, hq1_lt⟩, hw1_lt⟩, hw2_lt⟩, hw3_lt⟩,
    hsm_eq⟩, hwm_nz⟩, hcw_sub3⟩ := hsub3_ok
  have hsm_lt : sm < 2 ^ 32 := by rw [hsm_eq]; exact spanMask3_lt hw1_lt hw2_lt hw3_lt
  have liftW : ∀ w : Fin 5 → ZMod 2, w ∈ W.map projW →
      ∃ lx : Fin 3 → ZMod 2, split35.symm (lx, w) ∈ W := fun w hw ↦ by
    rw [Submodule.mem_map] at hw
    obtain ⟨v, hvW, hvw⟩ := hw
    refine ⟨(split35 v).1, ?_⟩
    have hv_eq : split35.symm ((split35 v).1, w) = v := by
      rw [← hvw]; exact split35.symm_apply_apply v
    rwa [hv_eq]
  let zMask := forNat 32 (fun w m ↦
    if dot3 ax (getPi (uw ^^^ w) ^^^ getPi uw) != 0 then m ||| (1 <<< w) else m) 0
  have hzMask_eq : (zMask &&& sm) = sm := by
    refine Nat.eq_of_testBit_eq fun w ↦ ?_
    rw [Nat.testBit_and]
    cases hsb : sm.testBit w
    · simp
    · have hw32 : w < 32 := lt_of_testBit_true hsm_lt hsb
      have hw_info := (hsm w hw32).mp hsb
      obtain ⟨lx_w, hv_w⟩ := liftW _ hw_info.2
      set v_w := split35.symm (lx_w, natToVec 5 w)
      have hvw2 : vecToNat (split35 v_w).2 = w := by
        dsimp only [v_w]
        rw [split35.apply_symm_apply, vecToNat_natToVec (k := 5) hw32]
      have hv_w_ne : v_w ≠ 0 := fun h ↦ hw_info.1 (by
        have hs := congrArg (fun z ↦ vecToNat (split35 z).2) h
        rw [hvw2, map_zero, Prod.snd_zero, vecToNat_zero] at hs
        exact hs)
      have hv_ne : v_ax ≠ v_w := fun h ↦ hw_info.1 (by
        have hs := congrArg (fun z ↦ vecToNat (split35 z).2) h
        rw [hv_ax_sp.2, hvw2] at hs
        exact hs.symm)
      have h4 := four_point_fFast_of_psAff (deltaN := 1) (by decide) hAff hv_ax_W hv_w
        hv_ax_ne hv_w_ne hv_ne
      rw [fFast_four_point_expand, hv_ax_sp.1, hv_ax_sp.2, hvw2] at h4
      simp only [Nat.xor_zero, Nat.zero_xor, Nat.xor_self, dot3_zero_right] at h4
      change dot3 ax (getPi (uw ^^^ w) ^^^ getPi uw) = 1 at h4
      have hzbit : zMask.testBit w = true := by
        dsimp only [zMask]
        rw [testBit_forNat_mask32]
        simp [hw32, h4]
      simp [hzbit]
  set cands3 := forNat 7 (fun ax0 acc ↦
    let ax := ax0 + 1
    let zMask := forNat 32 (fun w m ↦
      if dot3 ax (getPi (uw ^^^ w) ^^^ getPi uw) != 0 then m ||| (1 <<< w) else m) 0
    sub3List.foldl (fun a (p0, p1, p2, q0, q1, w1, w2, w3, sm) ↦
      if (zMask &&& sm) == sm then (ax, p0, p1, p2, q0, q1, w1, w2, w3) :: a else a) acc) []
  have hcands3_mem : (ax, p0, p1, p2, q0, q1, w1, w2, w3) ∈ cands3 := by
    have hmono : ∀ k acc, k < 7 → ∀ t ∈ acc, t ∈
        (sub3List.foldl (fun a (p0, p1, p2, q0, q1, w1, w2, w3, sm) ↦
          if (forNat 32 (fun w m ↦
            if dot3 (k + 1) (getPi (uw ^^^ w) ^^^ getPi uw) != 0 then m ||| (1 <<< w) else m)
              0 &&& sm) == sm
          then (k + 1, p0, p1, p2, q0, q1, w1, w2, w3) :: a else a) acc) := fun k acc _ t ht ↦ by
      refine foldl_mono_mem _ _ (fun a e t' ht' ↦ ?_) acc t ht
      rcases e with ⟨p0_, p1_, p2_, q0_, q1_, w1_, w2_, w3_, sm_⟩
      dsimp only
      by_cases hcond : ((forNat 32 (fun w m ↦
          if dot3 (k + 1) (getPi (uw ^^^ w) ^^^ getPi uw) != 0 then m ||| (1 <<< w) else m) 0
          &&& sm_) == sm_) = true
      · simp only [hcond, ↓reduceIte]; exact List.mem_cons_of_mem _ ht'
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact ht'
    refine forNat_mem_of_step 7 _ hmono (ax - 1) (by omega) _ (fun acc ↦ ?_) []
    refine foldl_mem_of_step _ sub3List (fun a e t' ht' ↦ ?_) _ hmem3 _ (fun acc2 ↦ ?_) acc
    · rcases e with ⟨p0_, p1_, p2_, q0_, q1_, w1_, w2_, w3_, sm_⟩
      dsimp only
      by_cases hcond : ((forNat 32 (fun w m ↦
          if dot3 (ax - 1 + 1) (getPi (uw ^^^ w) ^^^ getPi uw) != 0 then m ||| (1 <<< w) else m) 0
          &&& sm_) == sm_) = true
      · simp only [hcond, ↓reduceIte]; exact List.mem_cons_of_mem _ ht'
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact ht'
    · dsimp only
      have hax_eq : ax - 1 + 1 = ax := by omega
      rw [hax_eq]
      have hz_self : ((forNat 32 (fun w m ↦
          if dot3 ax (getPi (uw ^^^ w) ^^^ getPi uw) != 0 then m ||| (1 <<< w) else m) 0 &&&
          sm) == sm) = true := beq_iff_eq.mpr hzMask_eq
      simp only [hz_self, ↓reduceIte]
      exact List.mem_cons_self
  have hcands3_ne : cands3 ≠ [] := List.ne_nil_of_mem hcands3_mem
  have hax_prop := allNat_iff.mp subspace_and_dim12_plus_ok.2.2.2.2.2.2.2.2.1 (ax - 1) (by omega)
  dsimp only at hax_prop
  rw [show ax - 1 + 1 = ax by omega] at hax_prop
  simp only [Bool.and_eq_true] at hax_prop
  obtain ⟨⟨hpbit_nz, hreps_all⟩, hcx_recon⟩ := hax_prop
  let pbit := if (ax &&& 1) != 0 then 1 else if (ax &&& 2) != 0 then 2 else 4
  let reps := forNat 8 (fun x l ↦ if (x &&& pbit) == 0 then x :: l else l) []
  have normLift : ∀ (wi : ℕ), natToVec 5 wi ∈ W.map projW →
      ∃ l : ℕ, l ∈ reps ∧ l < 8 ∧ split35.symm (natToVec 3 l, natToVec 5 wi) ∈ W := by
    intro wi hwi
    obtain ⟨lxi, hvi⟩ := liftW _ hwi
    set xi := vecToNat lxi
    have hxi_lt : xi < 8 := vecToNat_lt _
    have hcov := allNat_iff.mp hreps_all xi hxi_lt
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hcov
    rcases hcov with hxrep | haxrep
    · refine ⟨xi, by dsimp [reps, pbit]; exact hxrep, hxi_lt, ?_⟩
      simpa [xi, natToVec_vecToNat] using hvi
    · refine ⟨xi ^^^ ax, by dsimp [reps, pbit]; exact haxrep,
        Nat.xor_lt_two_pow (n := 3) hxi_lt hax_lt, ?_⟩
      rw [natToVec_xor hxi_lt hax_lt, natToVec_vecToNat, ← add_zero (natToVec 5 wi),
        ← split35_symm_add]
      exact W.add_mem hvi hv_ax_mem
  obtain ⟨l1, hl1_rep, hl1_lt, hv1⟩ := normLift w1 hw1
  obtain ⟨l2, hl2_rep, hl2_lt, hv2⟩ := normLift w2 hw2
  obtain ⟨l3, hl3_rep, hl3_lt, hv3⟩ := normLift w3 hw3
  set v1 := split35.symm (natToVec 3 l1, natToVec 5 w1)
  set v2 := split35.symm (natToVec 3 l2, natToVec 5 w2)
  set v3 := split35.symm (natToVec 3 l3, natToVec 5 w3)
  let mkL (m : ℕ) : ℕ :=
    (if (m &&& 1) != 0 then ax else 0) ^^^ (if (m &&& 2) != 0 then l1 else 0) ^^^
    (if (m &&& 4) != 0 then l2 else 0) ^^^ (if (m &&& 8) != 0 then l3 else 0)
  let mkB (m : ℕ) : ℕ :=
    (if (m &&& 2) != 0 then w1 else 0) ^^^ (if (m &&& 4) != 0 then w2 else 0) ^^^
    (if (m &&& 8) != 0 then w3 else 0)
  let mkV (m : ℕ) : Fin 8 → ZMod 2 :=
    (if (m &&& 1) != 0 then v_ax else 0) + (if (m &&& 2) != 0 then v1 else 0) +
    (if (m &&& 4) != 0 then v2 else 0) + (if (m &&& 8) != 0 then v3 else 0)
  have hmkL_lt : ∀ m, mkL m < 8 := fun m ↦
    Nat.xor_lt_two_pow (n := 3) (Nat.xor_lt_two_pow (n := 3) (Nat.xor_lt_two_pow (n := 3)
      (by split_ifs <;> omega) (by split_ifs <;> omega)) (by split_ifs <;> omega))
      (by split_ifs <;> omega)
  have hmkB_lt : ∀ m, mkB m < 32 := fun m ↦
    Nat.xor_lt_two_pow (n := 5) (Nat.xor_lt_two_pow (n := 5)
      (by split_ifs <;> omega) (by split_ifs <;> omega)) (by split_ifs <;> omega)
  have hmkV_eq : ∀ m,
      mkV m = split35.symm (natToVec 3 (mkL m), natToVec 5 (mkB m)) := fun m ↦ by
    dsimp only [mkV, mkL, mkB, v1, v2, v3]
    rw [natToVec_xor (Nat.xor_lt_two_pow (n := 3) (Nat.xor_lt_two_pow (n := 3)
          (by split_ifs <;> omega) (by split_ifs <;> omega)) (by split_ifs <;> omega))
        (by split_ifs <;> omega),
      natToVec_xor (Nat.xor_lt_two_pow (n := 3) (by split_ifs <;> omega)
          (by split_ifs <;> omega)) (by split_ifs <;> omega),
      natToVec_xor (by split_ifs <;> omega) (by split_ifs <;> omega),
      natToVec_xor (Nat.xor_lt_two_pow (n := 5) (by split_ifs <;> omega)
          (by split_ifs <;> omega)) (by split_ifs <;> omega),
      natToVec_xor (by split_ifs <;> omega) (by split_ifs <;> omega),
      ← ite_natToVec, ← ite_natToVec, ← ite_natToVec, ← ite_natToVec,
      ← ite_natToVec, ← ite_natToVec, ← ite_natToVec]
    have h0' : (if (m &&& 1 != 0) = true then (0 : Fin 5 → ZMod 2) else 0) = 0 := by
      split_ifs <;> rfl
    rw [← hv_ax_eq, ite_split35_symm, ite_split35_symm, ite_split35_symm, ite_split35_symm,
      split35_symm_add, split35_symm_add, split35_symm_add, h0', zero_add]
  have hmkV_mem : ∀ m, mkV m ∈ W := fun m ↦ by
    refine W.add_mem (W.add_mem (W.add_mem ?_ ?_) ?_) ?_ <;>
      split_ifs <;> first | exact W.zero_mem | assumption
  have hmkB_ne : ∀ m, 1 ≤ m → m < 16 → (m &&& 14) ≠ 0 → mkB m ≠ 0 := fun m hm1 hm16 hm14 ↦ by
    have hm2 : 2 ≤ m := by
      have hdec : ∀ a : Fin 16, 1 ≤ a.1 → a.1 &&& 14 ≠ 0 → 2 ≤ a.1 := by decide
      exact hdec ⟨m, hm16⟩ hm1 hm14
    have hm' : m >>> 1 - 1 < 7 := by omega
    have hnz := allNat_iff.mp hwm_nz (m >>> 1 - 1) hm'
    have hmeq : m >>> 1 - 1 + 1 = m >>> 1 := by omega
    rw [hmeq] at hnz
    have hb1 : ((m >>> 1) &&& 1 != 0) = ((m &&& 2) != 0) := by
      have : ∀ a : Fin 16, ((a.1 >>> 1) &&& 1 != 0) = ((a.1 &&& 2) != 0) := by decide
      exact this ⟨m, hm16⟩
    have hb2 : ((m >>> 1) &&& 2 != 0) = ((m &&& 4) != 0) := by
      have : ∀ a : Fin 16, ((a.1 >>> 1) &&& 2 != 0) = ((a.1 &&& 4) != 0) := by decide
      exact this ⟨m, hm16⟩
    have hb4 : ((m >>> 1) &&& 4 != 0) = ((m &&& 8) != 0) := by
      have : ∀ a : Fin 16, ((a.1 >>> 1) &&& 4 != 0) = ((a.1 &&& 8) != 0) := by decide
      exact this ⟨m, hm16⟩
    rw [bne_iff_ne] at hnz
    dsimp only [mkB]
    rwa [← hb1, ← hb2, ← hb4]
  have hmkV_ne : ∀ m, 1 ≤ m → m < 16 → mkV m ≠ 0 := fun m hm1 hm16 h0 ↦ by
    rw [hmkV_eq m, split35_symm_eq_zero_iff] at h0
    by_cases hm14 : m &&& 14 = 0
    · have hm_eq : m = 1 := by
        have hdec : ∀ a : Fin 16, 1 ≤ a.1 → a.1 &&& 14 = 0 → a.1 = 1 := by decide
        exact hdec ⟨m, hm16⟩ hm1 hm14
      subst hm_eq
      have : mkL 1 = ax := by
        change ((ax ^^^ 0) ^^^ 0) ^^^ 0 = ax; simp only [Nat.xor_zero]
      rw [this] at h0
      exact Nat.ne_of_gt hax_pos ((natToVec_eq_zero_iff hax_lt).mp h0.1)
    · exact hmkB_ne m hm1 hm16 hm14 ((natToVec_eq_zero_iff (hmkB_lt m)).mp h0.2)
  have hmkV_split : ∀ m,
      vecToNat (split35 (mkV m)).1 = mkL m ∧ vecToNat (split35 (mkV m)).2 = mkB m := fun m ↦ by
    rw [hmkV_eq m, split35.apply_symm_apply]
    exact ⟨vecToNat_natToVec (hmkL_lt m), vecToNat_natToVec (hmkB_lt m)⟩
  have hmkL1 : mkL 1 = ax := by
    change ((ax ^^^ 0) ^^^ 0) ^^^ 0 = ax; simp only [Nat.xor_zero]
  have hmkB1 : mkB 1 = 0 := by change (0 ^^^ 0) ^^^ 0 = 0; rfl
  have hmkL2 : mkL 2 = l1 := by
    change ((0 ^^^ l1) ^^^ 0) ^^^ 0 = l1; simp only [Nat.zero_xor, Nat.xor_zero]
  have hmkB2 : mkB 2 = w1 := by
    change (w1 ^^^ 0) ^^^ 0 = w1; simp only [Nat.xor_zero]
  have hmkL4 : mkL 4 = l2 := by
    change ((0 ^^^ 0) ^^^ l2) ^^^ 0 = l2; simp only [Nat.zero_xor, Nat.xor_zero]
  have hmkB4 : mkB 4 = w2 := by
    change (0 ^^^ w2) ^^^ 0 = w2; simp only [Nat.zero_xor, Nat.xor_zero]
  have hmkL8 : mkL 8 = l3 := by
    change ((0 ^^^ 0) ^^^ 0) ^^^ l3 = l3; simp only [Nat.zero_xor]
  have hmkB8 : mkB 8 = w3 := by
    change (0 ^^^ 0) ^^^ w3 = w3; simp only [Nat.zero_xor]
  have hmkB6 : mkB 6 = w1 ^^^ w2 := by
    change (w1 ^^^ w2) ^^^ 0 = w1 ^^^ w2; simp only [Nat.xor_zero]
  have hmkB10 : mkB 10 = w1 ^^^ w3 := by
    change (w1 ^^^ 0) ^^^ w3 = w1 ^^^ w3; simp only [Nat.xor_zero]
  have hmkB12 : mkB 12 = w2 ^^^ w3 := by
    change (0 ^^^ w2) ^^^ w3 = w2 ^^^ w3; simp only [Nat.zero_xor]
  have hquad12 : (fu ^^^ fFast (ux ^^^ l1) (uw ^^^ w1) ^^^
      fFast (ux ^^^ l2) (uw ^^^ w2) ^^^
      fFast (ux ^^^ l1 ^^^ l2) (uw ^^^ w1 ^^^ w2)) = 1 := by
    have h4 := four_point_fFast_of_psAff (deltaN := 1) (by decide) hAff (hmkV_mem 2) (hmkV_mem 4)
      (hmkV_ne 2 (by omega) (by omega)) (hmkV_ne 4 (by omega) (by omega)) (fun h ↦ by
        have hs := congrArg (fun z ↦ vecToNat (split35 z).2) h
        rw [(hmkV_split 2).2, (hmkV_split 4).2, hmkB2, hmkB4] at hs
        have hnz := hmkB_ne 6 (by omega) (by omega) (by decide)
        rw [hmkB6] at hnz
        exact hnz (by rw [hs, Nat.xor_self]))
    rw [(hmkV_split 2).1, (hmkV_split 2).2, (hmkV_split 4).1, (hmkV_split 4).2,
      hmkL2, hmkB2, hmkL4, hmkB4] at h4
    exact h4
  have hquad13 : (fu ^^^ fFast (ux ^^^ l1) (uw ^^^ w1) ^^^
      fFast (ux ^^^ l3) (uw ^^^ w3) ^^^
      fFast (ux ^^^ l1 ^^^ l3) (uw ^^^ w1 ^^^ w3)) = 1 := by
    have h4 := four_point_fFast_of_psAff (deltaN := 1) (by decide) hAff (hmkV_mem 2) (hmkV_mem 8)
      (hmkV_ne 2 (by omega) (by omega)) (hmkV_ne 8 (by omega) (by omega)) (fun h ↦ by
        have hs := congrArg (fun z ↦ vecToNat (split35 z).2) h
        rw [(hmkV_split 2).2, (hmkV_split 8).2, hmkB2, hmkB8] at hs
        have hnz := hmkB_ne 10 (by omega) (by omega) (by decide)
        rw [hmkB10] at hnz
        exact hnz (by rw [hs, Nat.xor_self]))
    rw [(hmkV_split 2).1, (hmkV_split 2).2, (hmkV_split 8).1, (hmkV_split 8).2,
      hmkL2, hmkB2, hmkL8, hmkB8] at h4
    exact h4
  have hquad23 : (fu ^^^ fFast (ux ^^^ l2) (uw ^^^ w2) ^^^
      fFast (ux ^^^ l3) (uw ^^^ w3) ^^^
      fFast (ux ^^^ l2 ^^^ l3) (uw ^^^ w2 ^^^ w3)) = 1 := by
    have h4 := four_point_fFast_of_psAff (deltaN := 1) (by decide) hAff (hmkV_mem 4) (hmkV_mem 8)
      (hmkV_ne 4 (by omega) (by omega)) (hmkV_ne 8 (by omega) (by omega)) (fun h ↦ by
        have hs := congrArg (fun z ↦ vecToNat (split35 z).2) h
        rw [(hmkV_split 4).2, (hmkV_split 8).2, hmkB4, hmkB8] at hs
        have hnz := hmkB_ne 12 (by omega) (by omega) (by decide)
        rw [hmkB12] at hnz
        exact hnz (by rw [hs, Nat.xor_self]))
    rw [(hmkV_split 4).1, (hmkV_split 4).2, (hmkV_split 8).1, (hmkV_split 8).2,
      hmkL4, hmkB4, hmkL8, hmkB8] at h4
    exact h4
  set cx := vecToNat (split35 c0).1
  set cw := vecToNat (split35 c0).2
  have hcx_lt : cx < 8 := vecToNat_lt _
  have hcw_lt : cw < 32 := vecToNat_lt _
  have hphi_mk : ∀ m, 1 ≤ m → m < 16 →
      fFast (ux ^^^ mkL m) (uw ^^^ mkB m) ^^^ fu ^^^ 1 =
        dot3 cx (mkL m) ^^^ parity5 (cw &&& mkB m) := fun m hm1 hm16 ↦ by
    have h := phi_eq_dot3_xor_parity5 (deltaN := 1) (by decide) hAff (hmkV_mem m)
      (hmkV_ne m hm1 hm16)
    rwa [(hmkV_split m).1, (hmkV_split m).2] at h
  set phi_ax := fFast (ux ^^^ ax) uw ^^^ fu ^^^ 1
  set phi1 := fFast (ux ^^^ l1) (uw ^^^ w1) ^^^ fu ^^^ 1
  set phi2 := fFast (ux ^^^ l2) (uw ^^^ w2) ^^^ fu ^^^ 1
  set phi3 := fFast (ux ^^^ l3) (uw ^^^ w3) ^^^ fu ^^^ 1
  have hphi_ax : phi_ax = dot3 cx ax := by
    have h := hphi_mk 1 (by omega) (by omega)
    rw [hmkL1, hmkB1, show parity5 (cw &&& 0) = 0 by rw [parity5_def]; simp] at h
    simp only [Nat.xor_zero] at h
    exact h
  have hphi1 : phi1 = dot3 cx l1 ^^^ parity5 (cw &&& w1) := by
    have h := hphi_mk 2 (by omega) (by omega)
    rwa [hmkL2, hmkB2] at h
  have hphi2 : phi2 = dot3 cx l2 ^^^ parity5 (cw &&& w2) := by
    have h := hphi_mk 4 (by omega) (by omega)
    rwa [hmkL4, hmkB4] at h
  have hphi3 : phi3 = dot3 cx l3 ^^^ parity5 (cw &&& w3) := by
    have h := hphi_mk 8 (by omega) (by omega)
    rwa [hmkL8, hmkB8] at h
  have hok : (allNat 15 fun m0 ↦
      let m := m0 + 1
      let lx := (if (m &&& 1) != 0 then ax else 0) ^^^
                (if (m &&& 2) != 0 then l1 else 0) ^^^
                (if (m &&& 4) != 0 then l2 else 0) ^^^
                (if (m &&& 8) != 0 then l3 else 0)
      let bw := (if (m &&& 2) != 0 then w1 else 0) ^^^
                (if (m &&& 4) != 0 then w2 else 0) ^^^
                (if (m &&& 8) != 0 then w3 else 0)
      let ep := (if (m &&& 1) != 0 then phi_ax else 0) ^^^
                (if (m &&& 2) != 0 then phi1 else 0) ^^^
                (if (m &&& 4) != 0 then phi2 else 0) ^^^
                (if (m &&& 8) != 0 then phi3 else 0)
      (fFast (ux ^^^ lx) (uw ^^^ bw) ^^^ fu ^^^ 1) == ep) = true := by
    rw [allNat_iff]
    intro m0 hm0
    set m := m0 + 1
    dsimp only
    change (fFast (ux ^^^ mkL m) (uw ^^^ mkB m) ^^^ fu ^^^ 1 == _) = true
    rw [beq_iff_eq, hphi_mk m (by omega) (by omega)]
    have hdm : dot3 cx (mkL m) =
        (if (m &&& 1) != 0 then dot3 cx ax else 0) ^^^
        (if (m &&& 2) != 0 then dot3 cx l1 else 0) ^^^
        (if (m &&& 4) != 0 then dot3 cx l2 else 0) ^^^
        (if (m &&& 8) != 0 then dot3 cx l3 else 0) := by
      dsimp only [mkL]; rw [dot3_xor_right, dot3_xor_right, dot3_xor_right]
      simp only [ite_dot3_right]
    have hpm : parity5 (cw &&& mkB m) =
        (if (m &&& 2) != 0 then parity5 (cw &&& w1) else 0) ^^^
        (if (m &&& 4) != 0 then parity5 (cw &&& w2) else 0) ^^^
        (if (m &&& 8) != 0 then parity5 (cw &&& w3) else 0) := by
      dsimp only [mkB]
      rw [Nat.and_xor_distrib_left, Nat.and_xor_distrib_left, parity5_xor, parity5_xor]
      simp only [ite_parity5_and]
    have hdistrib : ∀ (c0' c1' c2' c3' : Bool) (d0 d1 d2 d3 p1' p2' p3' : ℕ),
        ((if c0' then d0 else 0) ^^^ (if c1' then d1 ^^^ p1' else 0) ^^^
         (if c2' then d2 ^^^ p2' else 0) ^^^ (if c3' then d3 ^^^ p3' else 0)) =
        ((if c0' then d0 else 0) ^^^ (if c1' then d1 else 0) ^^^
         (if c2' then d2 else 0) ^^^ (if c3' then d3 else 0)) ^^^
        ((if c1' then p1' else 0) ^^^ (if c2' then p2' else 0) ^^^
         (if c3' then p3' else 0)) := by
      intro c0' c1' c2' c3' d0 d1 d2 d3 p1' p2' p3'
      cases c0' <;> cases c1' <;> cases c2' <;> cases c3' <;> simp <;> ac_rfl
    rw [hphi_ax, hphi1, hphi2, hphi3, hdistrib, hdm, hpm]
  let z1 := l1 ||| (w1 <<< 3)
  let z2 := l2 ||| (w2 <<< 3)
  let z3 := l3 ||| (w3 <<< 3)
  let step3 (ax_ p0_ p1_ p2_ q0_ q1_ w1_ w2_ w3_ phi_ax_ l1_ l2_ : ℕ)
      (acc3 : List _) (l3_ : ℕ) :=
    let z3_ := l3_ ||| (w3_ <<< 3); let f_z3 := fFast (ux ^^^ l3_) (uw ^^^ w3_)
    let f_z1 := fFast (ux ^^^ l1_) (uw ^^^ w1_)
    let f_z2 := fFast (ux ^^^ l2_) (uw ^^^ w2_)
    if (fu ^^^ f_z1 ^^^ f_z3 ^^^ fFast (ux ^^^ l1_ ^^^ l3_) (uw ^^^ w1_ ^^^ w3_)) != 1 then acc3
    else if (fu ^^^ f_z2 ^^^ f_z3 ^^^ fFast (ux ^^^ l2_ ^^^ l3_) (uw ^^^ w2_ ^^^ w3_)) != 1
    then acc3
    else
      let phi1_ := f_z1 ^^^ fu ^^^ 1; let phi2_ := f_z2 ^^^ fu ^^^ 1
      let phi3_ := f_z3 ^^^ fu ^^^ 1
      let ok := allNat 15 fun m0 ↦
        let m := m0 + 1
        let lx := (if (m &&& 1) != 0 then ax_ else 0) ^^^
                  (if (m &&& 2) != 0 then l1_ else 0) ^^^
                  (if (m &&& 4) != 0 then l2_ else 0) ^^^
                  (if (m &&& 8) != 0 then l3_ else 0)
        let bw := (if (m &&& 2) != 0 then w1_ else 0) ^^^
                  (if (m &&& 4) != 0 then w2_ else 0) ^^^
                  (if (m &&& 8) != 0 then w3_ else 0)
        let ep := (if (m &&& 1) != 0 then phi_ax_ else 0) ^^^
                  (if (m &&& 2) != 0 then phi1_ else 0) ^^^
                  (if (m &&& 4) != 0 then phi2_ else 0) ^^^
                  (if (m &&& 8) != 0 then phi3_ else 0)
        (fFast (ux ^^^ lx) (uw ^^^ bw) ^^^ fu ^^^ 1) == ep
      if ok then (ax_, l1_ ||| (w1_ <<< 3), l2_ ||| (w2_ <<< 3), z3_,
        w1_, w2_, w3_, p0_, p1_, p2_, q0_, q1_, phi_ax_, phi1_, phi2_, phi3_) :: acc3
      else acc3
  have hs3_mono : ∀ ax_ p0_ p1_ p2_ q0_ q1_ w1_ w2_ w3_ phi_ax_ l1_ l2_ acc3 l3_ t,
      t ∈ acc3 → t ∈ step3 ax_ p0_ p1_ p2_ q0_ q1_ w1_ w2_ w3_ phi_ax_ l1_ l2_ acc3 l3_ := by
    intro ax_ p0_ p1_ p2_ q0_ q1_ w1_ w2_ w3_ phi_ax_ l1_ l2_ acc3 l3_ t ht
    dsimp only [step3]
    split_ifs
    · exact ht
    · exact ht
    · exact List.mem_cons_of_mem _ ht
    · exact ht
  have hs2_mono : ∀ (ax_ p0_ p1_ p2_ q0_ q1_ w1_ w2_ w3_ phi_ax_ l1_ : ℕ) (rs : List ℕ)
      acc2 l2_ t, t ∈ acc2 → t ∈
      (let f_z1 := fFast (ux ^^^ l1_) (uw ^^^ w1_)
       let f_z2 := fFast (ux ^^^ l2_) (uw ^^^ w2_)
       if (fu ^^^ f_z1 ^^^ f_z2 ^^^
           fFast (ux ^^^ l1_ ^^^ l2_) (uw ^^^ w1_ ^^^ w2_)) != 1 then acc2
       else rs.foldl (step3 ax_ p0_ p1_ p2_ q0_ q1_ w1_ w2_ w3_ phi_ax_ l1_ l2_) acc2) := by
    intro ax_ p0_ p1_ p2_ q0_ q1_ w1_ w2_ w3_ phi_ax_ l1_ rs acc2 l2_ t ht
    dsimp only
    split_ifs
    · exact ht
    · exact foldl_mono_mem _ _ (hs3_mono _ _ _ _ _ _ _ _ _ _ _ _) _ t ht
  have hcand_mem : (ax, z1, z2, z3, w1, w2, w3, p0, p1, p2, q0, q1, phi_ax, phi1, phi2, phi3) ∈
      cands3.foldl (fun acc (ax, p0, p1, p2, q0, q1, w1, w2, w3) ↦
        let pbit := if (ax &&& 1) != 0 then 1 else if (ax &&& 2) != 0 then 2 else 4
        let reps := forNat 8 (fun x l ↦ if (x &&& pbit) == 0 then x :: l else l) []
        let phi_ax := fFast (ux ^^^ ax) uw ^^^ fu ^^^ 1
        reps.foldl (fun acc1 l1 ↦
          let z1 := l1 ||| (w1 <<< 3); let f_z1 := fFast (ux ^^^ l1) (uw ^^^ w1)
          reps.foldl (fun acc2 l2 ↦
            let z2 := l2 ||| (w2 <<< 3); let f_z2 := fFast (ux ^^^ l2) (uw ^^^ w2)
            if (fu ^^^ f_z1 ^^^ f_z2 ^^^
                fFast (ux ^^^ l1 ^^^ l2) (uw ^^^ w1 ^^^ w2)) != 1 then acc2
            else
              reps.foldl (fun acc3 l3 ↦
                let z3 := l3 ||| (w3 <<< 3); let f_z3 := fFast (ux ^^^ l3) (uw ^^^ w3)
                if (fu ^^^ f_z1 ^^^ f_z3 ^^^
                    fFast (ux ^^^ l1 ^^^ l3) (uw ^^^ w1 ^^^ w3)) != 1 then acc3
                else if (fu ^^^ f_z2 ^^^ f_z3 ^^^
                    fFast (ux ^^^ l2 ^^^ l3) (uw ^^^ w2 ^^^ w3)) != 1 then acc3
                else
                  let phi1 := f_z1 ^^^ fu ^^^ 1; let phi2 := f_z2 ^^^ fu ^^^ 1
                  let phi3 := f_z3 ^^^ fu ^^^ 1
                  let ok := allNat 15 fun m0 ↦
                    let m := m0 + 1
                    let lx := (if (m &&& 1) != 0 then ax else 0) ^^^
                              (if (m &&& 2) != 0 then l1 else 0) ^^^
                              (if (m &&& 4) != 0 then l2 else 0) ^^^
                              (if (m &&& 8) != 0 then l3 else 0)
                    let bw := (if (m &&& 2) != 0 then w1 else 0) ^^^
                              (if (m &&& 4) != 0 then w2 else 0) ^^^
                              (if (m &&& 8) != 0 then w3 else 0)
                    let ep := (if (m &&& 1) != 0 then phi_ax else 0) ^^^
                              (if (m &&& 2) != 0 then phi1 else 0) ^^^
                              (if (m &&& 4) != 0 then phi2 else 0) ^^^
                              (if (m &&& 8) != 0 then phi3 else 0)
                    (fFast (ux ^^^ lx) (uw ^^^ bw) ^^^ fu ^^^ 1) == ep
                  if ok then
                    (ax, z1, z2, z3, w1, w2, w3, p0, p1, p2, q0, q1,
                      phi_ax, phi1, phi2, phi3) :: acc3
                  else acc3) acc2) acc1) acc) [] := by
    refine foldl_mem_of_step _ cands3 (fun acc e t ht ↦ ?_) _ hcands3_mem _ (fun acc ↦ ?_) []
    · rcases e with ⟨ax_, p0_, p1_, p2_, q0_, q1_, w1_, w2_, w3_⟩
      exact foldl_mono_mem _ _ (fun a1 l1_ t1 ht1 ↦
        foldl_mono_mem _ _ (hs2_mono _ _ _ _ _ _ _ _ _ _ _ _) a1 t1 ht1) acc t ht
    · dsimp only
      refine foldl_mem_of_step _ _ (fun a1 l1_ t1 ht1 ↦
        foldl_mono_mem _ _ (hs2_mono _ _ _ _ _ _ _ _ _ _ _ _) a1 t1 ht1) l1 hl1_rep _
        (fun acc1 ↦ ?_) acc
      refine foldl_mem_of_step _ _ (hs2_mono _ _ _ _ _ _ _ _ _ _ _ _) l2 hl2_rep _
        (fun acc2 ↦ ?_) acc1
      have h12b : ((fu ^^^ fFast (ux ^^^ l1) (uw ^^^ w1) ^^^ fFast (ux ^^^ l2) (uw ^^^ w2) ^^^
          fFast (ux ^^^ l1 ^^^ l2) (uw ^^^ w1 ^^^ w2)) != 1) = false := by
        rw [hquad12]; rfl
      simp only [h12b, Bool.false_eq_true, ↓reduceIte]
      refine foldl_mem_of_step _ _ (hs3_mono _ _ _ _ _ _ _ _ _ _ _ _) l3 hl3_rep _
        (fun acc3 ↦ ?_) acc2
      dsimp only [step3]
      have h13b : ((fu ^^^ fFast (ux ^^^ l1) (uw ^^^ w1) ^^^ fFast (ux ^^^ l3) (uw ^^^ w3) ^^^
          fFast (ux ^^^ l1 ^^^ l3) (uw ^^^ w1 ^^^ w3)) != 1) = false := by
        rw [hquad13]; rfl
      have h23b : ((fu ^^^ fFast (ux ^^^ l2) (uw ^^^ w2) ^^^ fFast (ux ^^^ l3) (uw ^^^ w3) ^^^
          fFast (ux ^^^ l2 ^^^ l3) (uw ^^^ w2 ^^^ w3)) != 1) = false := by
        rw [hquad23]; rfl
      have hok' := hok
      dsimp only [phi_ax, phi1, phi2, phi3] at hok'
      simp only [h13b, h23b, Bool.false_eq_true, ↓reduceIte, hok']
      exact List.mem_cons_self
  have hmask_bit :
      (dim1CMaskExact (vecToNat u) fu ax z1 z2 z3 w1 w2 w3 p0 p1 p2 q0 q1
        phi_ax phi1 phi2 phi3).testBit (vecToNat c0) = true := by
    set c0N := vecToNat c0
    have hc0N_eq : c0N = cx ||| (cw <<< 3) := by
      dsimp only [c0N, cx, cw]
      conv_lhs => rw [← split35.symm_apply_apply c0, vecToNat_split35_symm]
    have hz1_7 : z1 &&& 7 = l1 := lor_shl3_and_seven hl1_lt
    have hz2_7 : z2 &&& 7 = l2 := lor_shl3_and_seven hl2_lt
    have hz3_7 : z3 &&& 7 = l3 := lor_shl3_and_seven hl3_lt
    let pax := if (ax &&& 1) != 0 then 0 else if (ax &&& 2) != 0 then 1 else 2
    let kx0 := if 0 < pax then 0 else 1
    let kx1 := if 1 < pax then 1 else 2
    let mx := ((cx >>> kx0) &&& 1) ||| (((cx >>> kx1) &&& 1) <<< 1)
    have hmx_lt : mx < 4 := by
      have hb0 : (cx >>> kx0) &&& 1 < 2 := and_one_lt_two _
      have hb1 : (cx >>> kx1) &&& 1 < 2 := and_one_lt_two _
      have hb1s : (((cx >>> kx1) &&& 1) <<< 1) < 4 := by rw [Nat.shiftLeft_eq]; omega
      exact Nat.or_lt_two_pow (n := 2) (by omega) hb1s
    have hcx_rec := allNat_iff.mp hcx_recon cx hcx_lt
    rw [beq_iff_eq] at hcx_rec
    let mw := ((cw >>> q0) &&& 1) ||| (((cw >>> q1) &&& 1) <<< 1)
    have hmw_lt : mw < 4 := by
      have hb0 : (cw >>> q0) &&& 1 < 2 := and_one_lt_two _
      have hb1 : (cw >>> q1) &&& 1 < 2 := and_one_lt_two _
      have hb1s : (((cw >>> q1) &&& 1) <<< 1) < 4 := by rw [Nat.shiftLeft_eq]; omega
      exact Nat.or_lt_two_pow (n := 2) (by omega) hb1s
    have hcw_rec := allNat_iff.mp hcw_sub3 cw hcw_lt
    rw [beq_iff_eq] at hcw_rec
    have hxor_cancel : ∀ a b : ℕ, (a ^^^ b) ^^^ b = a := fun a b ↦ by
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hr1 : phi1 ^^^ dot3 cx l1 = parity5 (cw &&& w1) := by
      rw [hphi1, Nat.xor_comm (dot3 cx l1)]; exact hxor_cancel _ _
    have hr2 : phi2 ^^^ dot3 cx l2 = parity5 (cw &&& w2) := by
      rw [hphi2, Nat.xor_comm (dot3 cx l2)]; exact hxor_cancel _ _
    have hr3 : phi3 ^^^ dot3 cx l3 = parity5 (cw &&& w3) := by
      rw [hphi3, Nat.xor_comm (dot3 cx l3)]; exact hxor_cancel _ _
    have hinner_mono : ∀ (rhs1 rhs2 rhs3 cx_ : ℕ),
        ∀ k acc, k < 4 → acc.testBit c0N = true →
          (let wBase := ((k &&& 1) <<< q0) ||| (((k >>> 1) &&& 1) <<< q1)
           let c_p2 := rhs3 ^^^ parity5 (wBase &&& w3)
           let wTmp2 := wBase ||| (c_p2 <<< p2)
           let c_p1 := rhs2 ^^^ parity5 (wTmp2 &&& w2)
           let wTmp1 := wTmp2 ||| (c_p1 <<< p1)
           let c_p0 := rhs1 ^^^ parity5 (wTmp1 &&& w1)
           let cw_ := wTmp1 ||| (c_p0 <<< p0)
           let c := cx_ ||| (cw_ <<< 3)
           if ((whNegMaskVal >>> c) &&& 1) == (fu ^^^ parity8 (c &&& vecToNat u))
           then acc ||| (1 <<< c) else acc).testBit c0N = true := fun _ _ _ _ _ acc _ hacc ↦ by
      dsimp only
      split_ifs <;> simp only [testBit_lor_shiftLeft_one, hacc, Bool.true_or]
    rw [dim1CMaskExact_def]
    rw [hz1_7, hz2_7, hz3_7]
    refine forNat_testBit_of_step 4 _ c0N (fun k acc _ hacc ↦ ?_) mx hmx_lt (fun acc ↦ ?_) 0
    · exact forNat_inv 4 _ (fun r ↦ r.testBit c0N = true) acc hacc (hinner_mono _ _ _ _)
    · change (forNat 4 (fun mw_ acc1 ↦ _) acc).testBit c0N = true
      have hcx' : (((((mx &&& 1) <<< kx0) ||| (((mx >>> 1) &&& 1) <<< kx1))) |||
          ((phi_ax ^^^ dot3 (((mx &&& 1) <<< kx0) ||| (((mx >>> 1) &&& 1) <<< kx1)) ax) <<< pax)) =
          cx := by
        rw [hphi_ax]; exact hcx_rec
      refine forNat_testBit_of_step 4 _ c0N (hinner_mono _ _ _ _) mw hmw_lt (fun acc1 ↦ ?_) acc
      dsimp only
      rw [hcx', hr1, hr2, hr3, hcw_rec, ← hc0N_eq]
      have hcond : ((whNegMaskVal >>> c0N) &&& 1 == fu ^^^ parity8 (c0N &&& vecToNat u)) = true :=
        beq_iff_eq.mpr hwh
      simp only [hcond, ↓reduceIte, testBit_lor_shiftLeft_one]
      simp
  exact ⟨hcands3_ne, ax, z1, z2, z3, w1, w2, w3, p0, p1, p2, q0, q1, phi_ax, phi1, phi2, phi3,
    hax_pos, hax_lt, hv_ax_mem, hcand_mem, hmask_bit⟩

lemma dim1_plus_absurd {u c0 : Fin 8 → ZMod 2}
    {W : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hW : Module.finrank (ZMod 2) W = 4)
    (hdim1 : Module.finrank (ZMod 2) ↥(W ⊓ subU0) = 1)
    (hAll : ∀ x ∈ W, ex45ANF (u + x) + ex45ANF u = dotProduct c0 x) : False := by
  set uw := vecToNat (split35 u).2
  have huw_lt : uw < 32 := vecToNat_lt _
  let B := Module.finBasis (ZMod 2) ↥(W ⊓ subU0)
  let i0 : Fin (Module.finrank (ZMod 2) ↥(W ⊓ subU0)) := ⟨0, by omega⟩
  set v_ax : Fin 8 → ZMod 2 := (B i0).1
  have hv_ax_W : v_ax ∈ W := (B i0).2.1
  obtain ⟨lx_ax, hlx_ax⟩ := (mem_subU0_iff v_ax).mp (B i0).2.2
  set ax := vecToNat lx_ax
  have hax_lt : ax < 8 := vecToNat_lt _
  have hax_pos : 0 < ax := Nat.pos_of_ne_zero fun h ↦ B.ne_zero i0 (Subtype.ext (by
    have hx0 : lx_ax = 0 := (vecToNat_eq_zero_iff lx_ax).mp h
    change v_ax = 0
    rw [hlx_ax, hx0, Prod.mk_zero_zero, map_zero]))
  have hv_ax_sp : vecToNat (split35 v_ax).1 = ax ∧ vecToNat (split35 v_ax).2 = 0 := by
    rw [hlx_ax, split35.apply_symm_apply]; exact ⟨rfl, vecToNat_zero⟩
  have hfrW : Module.finrank (ZMod 2) (W.map projW) = 3 := by
    have hadd := finrank_map_projW_add_finrank_inf_subU0 W hW
    omega
  obtain ⟨p0, p1, p2, q0, q1, w1, w2, w3, sm, hmem3, _, _, _, hsm⟩ :=
    exists_three_basis_of_finrank_three (W.map projW) hfrW
  have hsub3_ok := List.all_eq_true.mp subspace_and_dim12_plus_ok.2.2.2.2.2.2.1 _ hmem3
  dsimp only at hsub3_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsub3_ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hw1_lt⟩, hw2_lt⟩, hw3_lt⟩, hsm_eq⟩, _⟩, _⟩ := hsub3_ok
  have hsm_lt : sm < 2 ^ 32 := by rw [hsm_eq]; exact spanMask3_lt hw1_lt hw2_lt hw3_lt
  have hdim1p := subspace_and_dim12_plus_ok.2.2.2.1
  rw [checkDim1Plus_def] at hdim1p
  have huw_ok := allNat_iff.mp hdim1p uw huw_lt
  have hax_ok := allNat_iff.mp huw_ok (ax - 1) (by omega)
  rw [show ax - 1 + 1 = ax by omega] at hax_ok
  have hsm_nz := List.all_eq_true.mp hax_ok _ hmem3
  dsimp only at hsm_nz
  let zMask := forNat 32 (fun w m ↦
    if dot3 ax (getPi (uw ^^^ w) ^^^ getPi uw) != 0 then m ||| (1 <<< w) else m) 0
  have hz0 : (zMask &&& sm) = 0 := by
    refine Nat.eq_of_testBit_eq fun w ↦ ?_
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hsb : sm.testBit w
    · simp
    · have hw32 : w < 32 := lt_of_testBit_true hsm_lt hsb
      have hw_info := (hsm w hw32).mp hsb
      obtain ⟨v_w, hv_w, hvw⟩ := Submodule.mem_map.mp hw_info.2
      have hvw_nat : vecToNat (split35 v_w).2 = w := by
        change vecToNat (projW v_w) = w
        rw [hvw, vecToNat_natToVec hw32]
      have h4 := four_point_fFast_of_psPlus hAll hv_ax_W hv_w
      rw [fFast_four_point_expand, hv_ax_sp.1, hv_ax_sp.2, hvw_nat] at h4
      simp only [Nat.xor_zero, Nat.zero_xor, Nat.xor_self, dot3_zero_right] at h4
      change dot3 ax (getPi (uw ^^^ w) ^^^ getPi uw) = 0 at h4
      have hzbit : zMask.testBit w = false := by
        dsimp only [zMask]
        rw [testBit_forNat_mask32]
        simp [hw32, h4]
      simp [hzbit]
  change (zMask &&& sm != 0) = true at hsm_nz
  rw [hz0] at hsm_nz
  exact Bool.false_ne_true hsm_nz

lemma dim2_plus_absurd {u c0 : Fin 8 → ZMod 2}
    {W : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hW : Module.finrank (ZMod 2) W = 4)
    (hdim2 : Module.finrank (ZMod 2) ↥(W ⊓ subU0) = 2)
    (hAll : ∀ x ∈ W, ex45ANF (u + x) + ex45ANF u = dotProduct c0 x) : False := by
  set ux := vecToNat (split35 u).1
  set uw := vecToNat (split35 u).2
  have hux_lt : ux < 8 := vecToNat_lt _
  have huw_lt : uw < 32 := vecToNat_lt _
  have hfrW : Module.finrank (ZMod 2) (W.map projW) = 2 := by
    have hadd := finrank_map_projW_add_finrank_inf_subU0 W hW
    omega
  obtain ⟨perp, hperp_ne, hperp_ker⟩ := exists_perp_of_dim2 W hdim2
  set perpN := vecToNat perp
  have hperp_lt : perpN < 8 := vecToNat_lt _
  have hperp_pos : 0 < perpN := Nat.pos_of_ne_zero fun h ↦
    hperp_ne ((vecToNat_eq_zero_iff perp).mp h)
  obtain ⟨w1, w2, sm, hmem2, hw1, hw2, hsm⟩ := exists_two_basis_of_finrank_two (W.map projW) hfrW
  have hsub2_ok := List.all_eq_true.mp subspace_and_dim12_plus_ok.2.2.2.2.2.2.2.1 _ hmem2
  dsimp only at hsub2_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hsub2_ok
  obtain ⟨⟨⟨⟨⟨_, hw1_lt⟩, _⟩, hw2_lt⟩, _⟩, hsm_eq⟩ := hsub2_ok
  have hsm_lt : sm < 2 ^ 32 := by rw [hsm_eq]; exact spanMask2_lt hw1_lt hw2_lt
  have hperp_span : ∀ p d : Fin 8, p.1 ≠ 0 →
      (∀ x : Fin 8, dot3 p.1 x.1 = 0 → dot3 x.1 d.1 = 0) → d.1 = 0 ∨ d.1 = p.1 := by
    decide +kernel
  let okMask := forNat 32 (fun w m ↦
    let d := getPi (uw ^^^ w) ^^^ getPi uw
    if d == 0 || d == perpN then m ||| (1 <<< w) else m) 0
  have hok_eq : (okMask &&& sm) = sm := by
    refine Nat.eq_of_testBit_eq fun w ↦ ?_
    rw [Nat.testBit_and]
    cases hsb : sm.testBit w
    · simp
    · have hw32 : w < 32 := lt_of_testBit_true hsm_lt hsb
      have hw_info := (hsm w hw32).mp hsb
      obtain ⟨v_w, hv_w, hvw⟩ := Submodule.mem_map.mp hw_info.2
      have hvw_nat : vecToNat (split35 v_w).2 = w := by
        change vecToNat (projW v_w) = w
        rw [hvw, vecToNat_natToVec hw32]
      set d := getPi (uw ^^^ w) ^^^ getPi uw
      have hd_lt : d < 8 := Nat.xor_lt_two_pow (n := 3) (getPi_lt _) (getPi_lt _)
      have hdot_zero : ∀ x : Fin 8, dot3 perpN x.1 = 0 → dot3 x.1 d = 0 := fun x hx ↦ by
        have hdp : dotProduct perp (natToVec 3 x.1) = 0 := by
          have := dotProduct_eq_dot3 perp (natToVec 3 x.1)
          rw [vecToNat_natToVec (k := 3) x.2, hx] at this
          exact this
        have hvx : split35.symm (natToVec 3 x.1, 0) ∈ W := (hperp_ker _).mpr hdp
        have h4 := four_point_fFast_of_psPlus hAll hvx hv_w
        rw [fFast_four_point_expand] at h4
        simp only [split35.apply_symm_apply, vecToNat_natToVec (k := 3) x.2, vecToNat_zero,
          hvw_nat, Nat.xor_zero, Nat.xor_self, dot3_zero_right, Nat.zero_xor] at h4
        exact h4
      have hd_or := hperp_span ⟨perpN, hperp_lt⟩ ⟨d, hd_lt⟩ (Nat.ne_of_gt hperp_pos) hdot_zero
      dsimp only at hd_or
      have hokbit : okMask.testBit w = true := by
        dsimp only [okMask]
        rw [testBit_forNat_mask32]
        simp only [hw32, decide_true, Bool.true_and, Bool.or_eq_true, beq_iff_eq]
        rcases hd_or with hd0 | hdp
        · exact Or.inl hd0
        · exact Or.inr hdp
      simp [hokbit]
  have hdim2p := subspace_and_dim12_plus_ok.2.2.2.2.1
  rw [checkDim2Plus_def] at hdim2p
  have huw_ok := allNat_iff.mp hdim2p uw huw_lt
  have hperp_ok := allNat_iff.mp huw_ok (perpN - 1) (by omega)
  rw [show perpN - 1 + 1 = perpN by omega] at hperp_ok
  have hsub2_check := List.all_eq_true.mp hperp_ok _ hmem2
  dsimp only at hsub2_check
  change (if ((okMask &&& sm) != sm) = true then true else _) = true at hsub2_check
  rw [hok_eq, bne_self_eq_false] at hsub2_check
  simp only [Bool.false_eq_true, ↓reduceIte] at hsub2_check
  have hux_check := allNat_iff.mp hsub2_check ux hux_lt
  let kOut := if (perpN &&& 1) != 0 then 1 else if (perpN &&& 2) != 0 then 2 else 4
  have hkOut_lt : kOut < 8 := by dsimp [kOut]; split_ifs <;> omega
  have hkOut_dot : dot3 kOut perpN = 1 := by
    have hdec : ∀ p : Fin 8, p.1 ≠ 0 →
        dot3 (if (p.1 &&& 1) != 0 then 1 else if (p.1 &&& 2) != 0 then 2 else 4) p.1 = 1 := by
      decide +kernel
    exact hdec ⟨perpN, hperp_lt⟩ (Nat.ne_of_gt hperp_pos)
  have hdot3_comm : ∀ a b : ℕ, dot3 a b = dot3 b a := fun a b ↦ by
    simp only [dot3_def]; rw [Nat.and_comm a b]
  have shiftRep : ∀ wi : ℕ, natToVec 5 wi ∈ W.map projW →
      ∃ bi : ℕ, (bi = 0 ∨ bi = kOut) ∧ split35.symm (natToVec 3 bi, natToVec 5 wi) ∈ W := by
    intro wi hwi
    obtain ⟨v, hvW, hvw⟩ := Submodule.mem_map.mp hwi
    set lx := (split35 v).1
    set l := vecToNat lx
    have hl_lt : l < 8 := vecToNat_lt _
    have hdot_cases : dot3 l perpN = 0 ∨ dot3 l perpN = 1 := by
      have := dot3_lt_two l perpN; omega
    have hv_eq : split35.symm (natToVec 3 l, natToVec 5 wi) = v := by
      dsimp only [l]
      rw [natToVec_vecToNat, ← hvw]
      change split35.symm ((split35 v).1, (split35 v).2) = v
      rw [Prod.mk.eta, split35.symm_apply_apply]
    have hv_mem : split35.symm (natToVec 3 l, natToVec 5 wi) ∈ W := by rwa [hv_eq]
    rcases hdot_cases with h0 | h1
    · refine ⟨0, Or.inl rfl, ?_⟩
      have hker : split35.symm (natToVec 3 l, 0) ∈ W := (hperp_ker _).mpr (by
        have h := dotProduct_eq_dot3 perp (natToVec 3 l)
        rw [vecToNat_natToVec hl_lt, hdot3_comm, h0] at h
        exact h)
      have hsum := W.add_mem hv_mem hker
      rwa [split35_symm_add, zmod2_vec_add_self, add_zero, ← natToVec_zero] at hsum
    · refine ⟨kOut, Or.inr rfl, ?_⟩
      have hkd : dot3 (l ^^^ kOut) perpN = 0 := by
        rw [dot3_xor_left, h1, hkOut_dot, Nat.xor_self]
      have hker : split35.symm (natToVec 3 (l ^^^ kOut), 0) ∈ W := (hperp_ker _).mpr (by
        have h := dotProduct_eq_dot3 perp (natToVec 3 (l ^^^ kOut))
        rw [vecToNat_natToVec (Nat.xor_lt_two_pow (n := 3) hl_lt hkOut_lt),
          hdot3_comm, hkd] at h
        exact h)
      have hsum := W.add_mem hv_mem hker
      rw [split35_symm_add, add_zero, ← natToVec_xor hl_lt (Nat.xor_lt_two_pow (n := 3)
        hl_lt hkOut_lt), show l ^^^ (l ^^^ kOut) = kOut by
          rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]] at hsum
      exact hsum
  obtain ⟨b1, hb1, hv1'⟩ := shiftRep w1 hw1
  obtain ⟨b2, hb2, hv2'⟩ := shiftRep w2 hw2
  have hb1_lt : b1 < 8 := by rcases hb1 with rfl | rfl <;> omega
  have hb2_lt : b2 < 8 := by rcases hb2 with rfl | rfl <;> omega
  have h4 := four_point_fFast_of_psPlus hAll hv1' hv2'
  rw [split35.apply_symm_apply, split35.apply_symm_apply,
    vecToNat_natToVec hb1_lt, vecToNat_natToVec hw1_lt,
    vecToNat_natToVec hb2_lt, vecToNat_natToVec hw2_lt] at h4
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hux_check
  rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl
  · exact hux_check.1.1.1 h4
  · exact hux_check.1.1.2 h4
  · exact hux_check.1.2 h4
  · exact hux_check.2 h4

lemma dim3_plus_cand {u c0 : Fin 8 → ZMod 2}
    {W : Submodule (ZMod 2) (Fin 8 → ZMod 2)}
    (hW : Module.finrank (ZMod 2) W = 4)
    (hdim3 : Module.finrank (ZMod 2) ↥(W ⊓ subU0) = 3)
    (hAll : ∀ x ∈ W, ex45ANF (u + x) + ex45ANF u = dotProduct c0 x)
    (hwh : ((whNegMaskVal >>> vecToNat c0) &&& 1) =
      fFast (vecToNat (split35 u).1) (vecToNat (split35 u).2) ^^^
        parity8 (vecToNat c0 &&& vecToNat u)) :
    (dim3AnyMask (vecToNat u)
      (fFast (vecToNat (split35 u).1) (vecToNat (split35 u).2))
      (vecToNat (split35 u).1) (vecToNat (split35 u).2)).testBit (vecToNat c0) = true := by
  set ux := vecToNat (split35 u).1
  set uw := vecToNat (split35 u).2
  set fu := fFast ux uw
  set cx := vecToNat (split35 c0).1
  set cw := vecToNat (split35 c0).2
  have hcw_lt : cw < 32 := vecToNat_lt _
  obtain ⟨hsubU0, w0, hw0_ne, hw0_mem⟩ := subU0_le_and_w0_of_dim3 W hW hdim3
  set w0N := vecToNat w0
  have hw0N_lt : w0N < 32 := vecToNat_lt _
  have hw0N_pos : 0 < w0N := Nat.pos_of_ne_zero fun h ↦
    hw0_ne ((vecToNat_eq_zero_iff w0).mp h)
  have hcx_vec : (split35 c0).1 = natToVec 3 (getPi uw) := by
    ext i
    have hvx_mem : split35.symm (Pi.single i 1, 0) ∈ W :=
      hsubU0 ((mem_subU0_iff _).mpr ⟨Pi.single i 1, rfl⟩)
    have hlin := hAll _ hvx_mem
    have huv : u + split35.symm (Pi.single i 1, 0) =
        split35.symm ((split35 u).1 + Pi.single i 1, (split35 u).2) := by
      conv_lhs => rw [← split35.symm_apply_apply u, ← Prod.mk.eta (p := split35 u)]
      rw [split35_symm_add, add_zero]
    have hu_eq : ex45ANF u =
        dotProduct (split35 u).1 (natToVec 3 (getPi uw)) + ((getH uw : ℕ) : ZMod 2) := by
      conv_lhs => rw [← split35.symm_apply_apply u, ex45ANF_split35]
    rw [huv, ex45ANF_split35, hu_eq] at hlin
    have hdot_u : dotProduct ((split35 u).1 + Pi.single i 1) (natToVec 3 (getPi uw)) =
        dotProduct (split35 u).1 (natToVec 3 (getPi uw)) +
        dotProduct (Pi.single i 1) (natToVec 3 (getPi uw)) := by
      simp [dotProduct, add_mul, Finset.sum_add_distrib]
    have hrhs : dotProduct c0 (split35.symm (Pi.single i 1, 0)) =
        dotProduct (split35 c0).1 (Pi.single i 1) := by
      conv_lhs => rw [← split35.symm_apply_apply c0, dotProduct_split35_symm, dotProduct_zero,
        add_zero]
    rw [hdot_u, hrhs] at hlin
    have hid : ∀ a b c : ZMod 2, (a + b + c) + (a + c) = b := by decide
    change (split35 u).1 ⬝ᵥ natToVec 3 (getPi uw) +
        Pi.single i 1 ⬝ᵥ natToVec 3 (getPi uw) + ((getH uw : ℕ) : ZMod 2) +
        ((split35 u).1 ⬝ᵥ natToVec 3 (getPi uw) + ((getH uw : ℕ) : ZMod 2)) =
      (split35 c0).1 ⬝ᵥ Pi.single i 1 at hlin
    have hsimp := hid ((split35 u).1 ⬝ᵥ natToVec 3 (getPi uw))
      (Pi.single i 1 ⬝ᵥ natToVec 3 (getPi uw)) ((getH uw : ℕ) : ZMod 2)
    rw [hlin] at hsimp
    simpa [dotProduct, Pi.single_apply] using hsimp
  have hcx_eq : cx = getPi uw := by
    dsimp only [cx]; rw [hcx_vec, vecToNat_natToVec (getPi_lt uw)]
  have hpi_w0 : getPi (uw ^^^ w0N) = getPi uw := by
    have hzero : ∀ k : Fin 8, dot3 k.1 (getPi (uw ^^^ w0N) ^^^ getPi uw) = 0 := fun k ↦ by
      have hvx : split35.symm (natToVec 3 k.1, 0) ∈ W :=
        hsubU0 ((mem_subU0_iff _).mpr ⟨natToVec 3 k.1, rfl⟩)
      have h4 := four_point_fFast_of_psPlus hAll hvx hw0_mem
      rw [fFast_four_point_expand] at h4
      simp only [split35.apply_symm_apply, vecToNat_natToVec (k := 3) k.2, vecToNat_zero,
        Nat.xor_zero, Nat.xor_self, dot3_zero_right, Nat.zero_xor] at h4
      exact h4
    have hdec : ∀ d : Fin 8, (∀ k : Fin 8, dot3 k.1 d.1 = 0) → d.1 = 0 := by decide +kernel
    have hxor0 := hdec ⟨getPi (uw ^^^ w0N) ^^^ getPi uw,
      Nat.xor_lt_two_pow (n := 3) (getPi_lt _) (getPi_lt _)⟩ hzero
    have h := congrArg (· ^^^ getPi uw) hxor0
    simpa [Nat.xor_assoc, Nat.xor_self] using h
  have hphi_w0 : fFast ux (uw ^^^ w0N) ^^^ fu = parity5 (cw &&& w0N) := by
    have hAff0 : PsAffProp (0 : ZMod 2) u c0 W := fun v hv _ ↦ by
      rw [add_zero]; exact hAll v hv
    have hw0_vne : split35.symm (0, w0) ≠ 0 := fun h ↦ by
      rw [split35_symm_eq_zero_iff] at h
      exact hw0_ne h.2
    have h := phi_eq_dot3_xor_parity5 (deltaN := 0) (by decide) hAff0 hw0_mem hw0_vne
    simp only [split35.apply_symm_apply, vecToNat_zero, Nat.xor_zero, dot3_zero_right,
      Nat.zero_xor] at h
    exact h
  set c0N := vecToNat c0
  have hc0N_eq : c0N = cx ||| (cw <<< 3) := by
    dsimp only [c0N, cx, cw]
    conv_lhs => rw [← split35.symm_apply_apply c0, vecToNat_split35_symm]
  have hinner_mono : ∀ (w0_ : ℕ),
      (∀ (k acc : ℕ), k < 32 → acc.testBit c0N = true →
        (if parity5 (k &&& w0_) != (fFast ux (uw ^^^ w0_) ^^^ fu) then acc
         else
           let c := getPi uw ||| (k <<< 3)
           if ((whNegMaskVal >>> c) &&& 1) == (fu ^^^ parity8 (c &&& vecToNat u))
           then acc ||| (1 <<< c) else acc).testBit c0N = true) := fun _ _ _ _ hacc ↦ by
    dsimp only
    split_ifs <;> simp only [testBit_lor_shiftLeft_one, hacc, Bool.true_or]
  rw [dim3AnyMask_def]
  refine forNat_testBit_of_step 31 _ c0N (fun k acc _ hacc ↦ ?_) (w0N - 1) (by omega)
    (fun acc ↦ ?_) 0
  · by_cases hpi : (getPi (uw ^^^ (k + 1)) != getPi uw) = true
    · simp only [hpi, ↓reduceIte, hacc]
    · simp only [hpi, Bool.false_eq_true, ↓reduceIte]
      exact forNat_inv 32 _ (fun r ↦ r.testBit c0N = true) acc hacc (hinner_mono (k + 1))
  · have hw0eq : w0N - 1 + 1 = w0N := by omega
    rw [hw0eq]
    dsimp only
    rw [hpi_w0]
    have hneq : ((getPi uw != getPi uw)) = false := bne_self_eq_false _
    simp only [hneq, Bool.false_eq_true, ↓reduceIte]
    refine forNat_testBit_of_step 32 _ c0N (hinner_mono w0N) cw hcw_lt (fun acc1 ↦ ?_) acc
    dsimp only
    have hpar_eq : (parity5 (cw &&& w0N) != (fFast ux (uw ^^^ w0N) ^^^ fu)) = false := by
      rw [hphi_w0]; exact bne_self_eq_false _
    have hcond : ((whNegMaskVal >>> c0N) &&& 1 == fu ^^^ parity8 (c0N &&& vecToNat u)) = true :=
      beq_iff_eq.mpr hwh
    simp only [hpar_eq, Bool.false_eq_true, ↓reduceIte, ← hcx_eq, ← hc0N_eq, hcond,
      testBit_lor_shiftLeft_one]
    simp

end Papers.arxiv_2310_10162
