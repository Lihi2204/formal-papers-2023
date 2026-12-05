module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis, "Ehrhart positivity for a
   certain class of panhandle matroids", arXiv:2303.04113, https://arxiv.org/abs/2303.04113.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04113.PanhandleInjForward

/-!
# Left Inverses and Injectivity of `panhandleInj1` and `panhandleInj2`

This module constructs the explicit left inverses `panhandleInv1` (`cInit = fun _ ↦ 1`) and
`panhandleInv2` (general `cInit : Fin (n - 2) → ℕ`) on `panhandleS3` and `panhandleS4`
(`2 ≤ m < n`, `1 ≤ k ≤ n - 2`) and deduces injectivity (`panhandleInj1_injOn`,
`panhandleInj2_injOn`) for Theorem 4.3 and Remark 4.4 of Daniel McGinnis,
*Ehrhart positivity for a certain class of panhandle matroids* (`arXiv:2303.04113`).

## Main declarations

- `Papers.arxiv_2303_04113.Combinatorics.panhandleInv1`,
  `Papers.arxiv_2303_04113.Combinatorics.panhandleInj1_injOn`:
  explicit left inverse and `Set.InjOn` proof for `panhandleInj1` on `S₃` (`cInit = fun _ ↦ 1`).
- `Papers.arxiv_2303_04113.Combinatorics.panhandleInv2`,
  `Papers.arxiv_2303_04113.Combinatorics.panhandleInj2_injOn`:
  explicit left inverse and `Set.InjOn` proof for `panhandleInj2` on `S₄` for general
  `cInit : Fin (n - 2) → ℕ` (Remark 4.4 and Theorem 4.3).

## Source correspondence

In `main.tex` (Section 4):

- Theorem 4.3 (`\label{thm:positivity}`, lines 536–548 and 562):
  `Combinatorics.panhandleInv1`, `Combinatorics.panhandleInv2`,
  `Combinatorics.panhandleInj1_injOn`, `Combinatorics.panhandleInj2_injOn`.
- Remark 4.4 (`lines 569–571`): general `cInit : Fin (n - 2) → ℕ` left inverse
  `Combinatorics.panhandleInv2` and injectivity `Combinatorics.panhandleInj2_injOn`.

## Formalization Notes

None (the Theorem 4.3 `k = n - 1, m = 2` erratum is repaired in
`Papers.arxiv_2303_04113.EhrhartPositivity`).
-/

@[expose] public section

namespace Papers.arxiv_2303_04113

open Finset

namespace Combinatorics

section PanhandleInjections

/-- Explicit left inverse of `panhandleInj1` on `panhandleS3 k hn (fun _ ↦ 1) m`. -/
noncomputable def panhandleInv1 {n : ℕ} (hn : 2 ≤ n)
    (y : CycleOrderedWeightedPerm n) : CycleOrderedWeightedPerm n :=
  let p := elemPrev n hn
  let b := elemLast n hn
  let Cf := cyclePredOfElem y b
  if hpos : 0 < #Cf then
    let a := nthSmallestInFinset Cf (min (y.weight Cf) (#Cf - 1)) (by omega)
    if hcond : 3 ≤ #(permCycles y.perm) ∧
        (Disjoint (permCycleOfElem y.perm a) (permCycleOfElem y.perm b) ∧
          permCycleOfElem y.perm a ∪ permCycleOfElem y.perm b =
            permCycleOfElem (splitCyclePerm y.perm a b) b ∧
          ∀ z ∉ permCycleOfElem (splitCyclePerm y.perm a b) b,
            permCycleOfElem (splitCyclePerm y.perm a b) z = permCycleOfElem y.perm z) ∧
        ((⟨0, by omega⟩ ∈ permCycleOfElem y.perm a → (cycleIndexOfElem y b).val = 0) ∧
          (⟨0, by omega⟩ ∉ permCycleOfElem y.perm a →
            (cycleIndexOfElem y b).val = (cycleIndexOfElem y a).val + 1)) ∧
        #(permCycles (splitCyclePerm y.perm a b)) = #(permCycles y.perm) - 1 then
      let x0 := mergeCycleCOWP (by omega) y hcond.1 a b
        hcond.2.1 hcond.2.2.1 hcond.2.2.2 (fun _ ↦ 0)
      let δ := y.descentCount - x0.descentCount
      let σ := splitCyclePerm y.perm a b
      let Cp := permCycleOfElem σ p
      let Cl := permCycleOfElem σ b
      let w_rec : Finset (Fin n) → ℕ := fun C ↦
        if C = Cl then #Cf - 1
        else if C = Cp then
          (y.weight Cp + y.weight (permCycleOfElem y.perm b) + δ) - (#Cf - 1 - y.weight Cf)
        else y.weight C
      mergeCycleCOWP (by omega) y hcond.1 a b hcond.2.1 hcond.2.2.1 hcond.2.2.2 w_rec
    else
      y
  else
    y

/-- Explicit left inverse of `panhandleInj2` on `panhandleS4 k hn cInit m` (`2 ≤ n`). -/
noncomputable def panhandleInv2 {n : ℕ} (hn : 2 ≤ n)
    (y : CycleOrderedWeightedPerm n) : CycleOrderedWeightedPerm n :=
  let p := elemPrev n hn
  let b := elemLast n hn
  if hcond : 3 ≤ #(permCycles y.perm) ∧
      (Disjoint (permCycleOfElem y.perm p) (permCycleOfElem y.perm b) ∧
        permCycleOfElem y.perm p ∪ permCycleOfElem y.perm b =
          permCycleOfElem (splitCyclePerm y.perm p b) b ∧
        ∀ z ∉ permCycleOfElem (splitCyclePerm y.perm p b) b,
          permCycleOfElem (splitCyclePerm y.perm p b) z = permCycleOfElem y.perm z) ∧
      ((⟨0, by omega⟩ ∈ permCycleOfElem y.perm p → (cycleIndexOfElem y b).val = 0) ∧
        (⟨0, by omega⟩ ∉ permCycleOfElem y.perm p →
          (cycleIndexOfElem y b).val = (cycleIndexOfElem y p).val + 1)) ∧
      #(permCycles (splitCyclePerm y.perm p b)) = #(permCycles y.perm) - 1 then
    let x0 := mergeCycleCOWP (by omega) y hcond.1 p b
      hcond.2.1 hcond.2.2.1 hcond.2.2.2 (fun _ ↦ 0)
    let δ := y.descentCount - x0.descentCount
    let σ := splitCyclePerm y.perm p b
    let C₀ := permCycleOfElem σ p
    let w_rec : Finset (Fin n) → ℕ := fun C ↦
      if C = C₀ then y.weight (permCycleOfElem y.perm p) + y.weight (permCycleOfElem y.perm b) + δ
      else y.weight C
    mergeCycleCOWP (by omega) y hcond.1 p b hcond.2.1 hcond.2.2.1 hcond.2.2.2 w_rec
  else
    y

lemma panhandleInv1_panhandleInj1 {k n m : ℕ} (hn : 2 ≤ n) (hm2 : 2 ≤ m)
    {x : CycleOrderedWeightedPerm n} (hx : x ∈ panhandleS3 k hn (fun _ ↦ 1) m) :
    panhandleInv1 hn (panhandleInj1 (k := k) hn hm2 x) = x := by
  let y := panhandleInj1 (k := k) hn hm2 x
  let p := elemPrev n hn
  let b := elemLast n hn
  let Cp := permCycleOfElem x.perm p
  let Cl := permCycleOfElem x.perm b
  have hx' := hx
  simp only [panhandleS3_def, Finset.mem_filter, mem_cowpOfTypeFinset_iff] at hx'
  obtain ⟨⟨hcyc, _⟩, _, hne_pl, hnot_Cp, hlt_Cl⟩ := hx'
  have hp_not_Cl : p ∉ Cl := fun hpCl ↦
    hne_pl (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm b) hpCl).symm
  have hb_not_Cp : b ∉ Cp := fun hbCp ↦
    hne_pl (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm p) hbCp)
  have hsum_Cl : ∑ j ∈ Cl, cInitOnFin (fun _ ↦ 1) j = #Cl - 1 := by
    have hcap := panhandleCycleCap_one hn Cl
    rw [panhandleCycleCap_def, ite_eq_left (Or.inr (self_mem_permCycleOfElem x.perm b)),
      ite_eq_right (fun h ↦ hp_not_Cl h.1)] at hcap
    omega
  have hcap_Cp : panhandleCycleCap hn (fun _ ↦ 1) Cp = #Cp := by
    rw [panhandleCycleCap_one, ite_eq_right (fun h ↦ hb_not_Cp h.2)]
  have hle_Cp : #Cp ≤ x.weight Cp := by
    have hnot_Cp' : ¬IsProperlyPanhandleWeighted hn (fun _ ↦ 1) x Cp := hnot_Cp
    rw [isProperlyPanhandleWeighted_def, hcap_Cp] at hnot_Cp'; omega
  have hpos_Cp : 1 ≤ #Cp :=
    (nonempty_of_mem_permCycles (permCycleOfElem_mem_permCycles x.perm p)).card_pos
  have hlt_Cl' : x.weight Cl < ∑ j ∈ Cl, cInitOnFin (fun _ ↦ 1) j := hlt_Cl
  have hlt_Cl1 : x.weight Cl + 1 < #Cl := by omega
  let a := (x.perm ^ (x.weight Cl + 1)) b
  have ha_mem : a ∈ Cl :=
    (mem_permCycleOfElem_iff x.perm).mpr ⟨((x.weight Cl + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
  have ha_ne : a ≠ b := by
    intro heq
    have hdvd := (pow_apply_eq_self_iff_card_dvd x.perm b (x.weight Cl + 1)).mp heq
    have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd
    have hcard_b : #(permCycleOfElem x.perm b) = #Cl := rfl
    omega
  let σ' := splitCyclePerm x.perm a b
  let Cf := permCycleOfElem σ' a
  let Cb := permCycleOfElem σ' b
  obtain ⟨r, hr1, hrL, hra, _, hcard_Cf⟩ := permCycleOfElem_splitCyclePerm_left ha_mem ha_ne
  have hr_eq : r = x.weight Cl + 1 := by
    have h1 : r < cyclePeriod x.perm b := by rw [cyclePeriod_eq_card]; exact hrL
    have h2 : x.weight Cl + 1 < cyclePeriod x.perm b := by rw [cyclePeriod_eq_card]; exact hlt_Cl1
    exact pow_apply_injOn_range_cyclePeriod x.perm b
      (Finset.mem_range.mpr h1) (Finset.mem_range.mpr h2) hra
  have hcard_Cf_eq : #Cf = x.weight Cl + 1 := hcard_Cf.trans hr_eq
  obtain ⟨hdj_fb, hun_fb⟩ := permCycleOfElem_splitCyclePerm_union ha_mem ha_ne
  have hCf_sub_Cl : Cf ⊆ Cl := fun z hz ↦ by
    change z ∈ permCycleOfElem x.perm b
    rw [← hun_fb]; exact Finset.mem_union_left _ hz
  have hCb_sub_Cl : Cb ⊆ Cl := fun z hz ↦ by
    change z ∈ permCycleOfElem x.perm b
    rw [← hun_fb]; exact Finset.mem_union_right _ hz
  have hp_not_Cf : p ∉ Cf := fun hpCf ↦ hp_not_Cl (hCf_sub_Cl hpCf)
  have hp_not_Cb : p ∉ Cb := fun hpCb ↦ hp_not_Cl (hCb_sub_Cl hpCb)
  have hCp_eq : permCycleOfElem σ' p = Cp :=
    permCycleOfElem_splitCyclePerm_of_not_mem ha_mem hp_not_Cl
  have hCp_ne_Cf : Cp ≠ Cf := fun h ↦ hp_not_Cf (h ▸ self_mem_permCycleOfElem x.perm p)
  have hCp_ne_Cb : Cp ≠ Cb := fun h ↦ hp_not_Cb (h ▸ self_mem_permCycleOfElem x.perm p)
  have hCf_ne_Cb : Cf ≠ Cb := fun h ↦
    Finset.disjoint_left.mp hdj_fb (self_mem_permCycleOfElem σ' a)
      (show a ∈ Cb from h ▸ self_mem_permCycleOfElem σ' a)
  let x0_inj := splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
    ha_mem ha_ne (fun _ ↦ 0)
  let δ := x0_inj.descentCount - x.descentCount
  obtain ⟨hdes_ge, hdes_le⟩ :=
    descentCount_splitCycleCOWP_bounds (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
      ha_mem ha_ne (fun _ ↦ 0)
  have hδ_le : δ ≤ 1 := by dsimp [δ, x0_inj]; omega
  let d := orderRankInFinset Cf a
  have hd_lt : d < #Cf := orderRankInFinset_lt_card (self_mem_permCycleOfElem σ' a)
  let W := (x.weight Cp - δ) + (x.weight Cl - d)
  let wb := min (#Cb - 1) W
  let wp := W - wb
  let w' : Finset (Fin n) → ℕ := fun C ↦
    if C = Cp then wp else if C = Cb then wb else if C = Cf then d else x.weight C
  have hy_eq : y = splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
      ha_mem ha_ne w' := by
    dsimp [y]; rw [panhandleInj1_def, dite_eq_left hx]
  have hy_perm : y.perm = σ' := by rw [hy_eq]; exact splitCycleCOWP_perm _ _ _ _ _ _
  have hy_pred : cyclePredOfElem y b = Cf := by
    rw [hy_eq]; exact cyclePredOfElem_splitCycleCOWP x _ ha_mem ha_ne w'
  have hyCp_mem : Cp ∈ permCycles σ' := hCp_eq ▸ permCycleOfElem_mem_permCycles σ' p
  have hyCf_mem : Cf ∈ permCycles σ' := permCycleOfElem_mem_permCycles σ' a
  have hyCb_mem : Cb ∈ permCycles σ' := permCycleOfElem_mem_permCycles σ' b
  have hyCf_wt : y.weight Cf = d := by
    rw [hy_eq, weight_splitCycleCOWP, ite_eq_left hyCf_mem]
    simp [w', hCp_ne_Cf.symm, hCf_ne_Cb]
  have hyCp_wt : y.weight Cp = wp := by
    rw [hy_eq, weight_splitCycleCOWP, ite_eq_left hyCp_mem]; simp [w']
  have hyCb_wt : y.weight Cb = wb := by
    rw [hy_eq, weight_splitCycleCOWP, ite_eq_left hyCb_mem]
    simp [w', hCp_ne_Cb.symm]
  have hpos_pred : 0 < #(cyclePredOfElem y b) := by rw [hy_pred, hcard_Cf_eq]; omega
  have ha_rec :
      nthSmallestInFinset (cyclePredOfElem y b)
        (min (y.weight (cyclePredOfElem y b)) (#(cyclePredOfElem y b) - 1))
        (by omega) = a := by
    simp only [hy_pred, hyCf_wt, show min d (#Cf - 1) = d by omega]
    exact nthSmallestInFinset_orderRankInFinset (self_mem_permCycleOfElem σ' a)
  have hpart : Disjoint (permCycleOfElem y.perm a) (permCycleOfElem y.perm b) ∧
      permCycleOfElem y.perm a ∪ permCycleOfElem y.perm b =
        permCycleOfElem (splitCyclePerm y.perm a b) b ∧
      ∀ z ∉ permCycleOfElem (splitCyclePerm y.perm a b) b,
        permCycleOfElem (splitCyclePerm y.perm a b) z = permCycleOfElem y.perm z := by
    rw [hy_perm, splitCyclePerm_involutive]
    exact ⟨hdj_fb, hun_fb, fun z hz ↦ (permCycleOfElem_splitCyclePerm_of_not_mem ha_mem hz).symm⟩
  have hadj : (⟨0, by omega⟩ ∈ permCycleOfElem y.perm a → (cycleIndexOfElem y b).val = 0) ∧
      (⟨0, by omega⟩ ∉ permCycleOfElem y.perm a →
        (cycleIndexOfElem y b).val = (cycleIndexOfElem y a).val + 1) := by
    have hcard' : #(permCycles σ') = #(permCycles x.perm) + 1 :=
      (permCycles_splitCyclePerm ha_mem ha_ne).2
    refine ⟨fun h0Cf_y ↦ ?_, fun h0Cf_y ↦ ?_⟩
    · have h0Cf : ⟨0, by omega⟩ ∈ Cf := by
        change ⟨0, by omega⟩ ∈ permCycleOfElem σ' a
        rw [← hy_perm]; exact h0Cf_y
      have hjb_eq :
          cycleIndexOfElem
            (splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
              ha_mem ha_ne w') b = ⟨0, by rw [splitCycleCOWP_perm, hcard']; omega⟩ := by
        apply cycleIndexOfElem_eq_of_orderedCycle_eq
        rw [orderedCycle_splitCycleCOWP_of_mem_zero _ _ _ _ _ _ h0Cf]
        simp [splitCycleCOWP_perm]
      rw [hy_eq]; exact congr_arg Fin.val hjb_eq
    · have h0Cf : ⟨0, by omega⟩ ∉ Cf := fun h ↦ h0Cf_y (by rw [hy_perm]; exact h)
      have hj0_lt := (cycleIndexOfElem x b).isLt
      have hja_eq :
          cycleIndexOfElem
            (splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
              ha_mem ha_ne w') a =
            ⟨(cycleIndexOfElem x b).val, by rw [splitCycleCOWP_perm, hcard']; omega⟩ := by
        apply cycleIndexOfElem_eq_of_orderedCycle_eq
        rw [orderedCycle_splitCycleCOWP_of_not_mem_zero _ _ _ _ _ _ h0Cf]
        dsimp only; rw [dite_eq_right (by omega), ite_eq_left rfl, splitCycleCOWP_perm]
      have hjb_eq :
          cycleIndexOfElem
            (splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
              ha_mem ha_ne w') b =
            ⟨(cycleIndexOfElem x b).val + 1, by rw [splitCycleCOWP_perm, hcard']; omega⟩ := by
        apply cycleIndexOfElem_eq_of_orderedCycle_eq
        rw [orderedCycle_splitCycleCOWP_of_not_mem_zero _ _ _ _ _ _ h0Cf]
        dsimp only; rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
          splitCycleCOWP_perm]
      rw [hy_eq, congr_arg Fin.val hja_eq, congr_arg Fin.val hjb_eq]
  have hcard_m : #(permCycles (splitCyclePerm y.perm a b)) = #(permCycles y.perm) - 1 := by
    rw [hy_perm, splitCyclePerm_involutive, (permCycles_splitCyclePerm ha_mem ha_ne).2]; omega
  have hhm3 : 3 ≤ #(permCycles y.perm) := by
    rw [hy_perm, (permCycles_splitCyclePerm ha_mem ha_ne).2, hcyc]; omega
  change panhandleInv1 hn y = x
  dsimp only [panhandleInv1]
  rw [dite_eq_left hpos_pred]
  have hstep : ∀ (a' : Fin n), a' = a →
      (if hcond : 3 ≤ #(permCycles y.perm) ∧
          (Disjoint (permCycleOfElem y.perm a') (permCycleOfElem y.perm b) ∧
            permCycleOfElem y.perm a' ∪ permCycleOfElem y.perm b =
              permCycleOfElem (splitCyclePerm y.perm a' b) b ∧
            ∀ z ∉ permCycleOfElem (splitCyclePerm y.perm a' b) b,
              permCycleOfElem (splitCyclePerm y.perm a' b) z = permCycleOfElem y.perm z) ∧
          ((⟨0, by omega⟩ ∈ permCycleOfElem y.perm a' → (cycleIndexOfElem y b).val = 0) ∧
            (⟨0, by omega⟩ ∉ permCycleOfElem y.perm a' →
              (cycleIndexOfElem y b).val = (cycleIndexOfElem y a').val + 1)) ∧
          #(permCycles (splitCyclePerm y.perm a' b)) = #(permCycles y.perm) - 1 then
        let x0 := mergeCycleCOWP (by omega) y hcond.1 a' b
          hcond.2.1 hcond.2.2.1 hcond.2.2.2 (fun _ ↦ 0)
        let δ' := y.descentCount - x0.descentCount
        let σ := splitCyclePerm y.perm a' b
        let Cp' := permCycleOfElem σ p
        let Cl' := permCycleOfElem σ b
        let w_rec : Finset (Fin n) → ℕ := fun C ↦
          if C = Cl' then #(cyclePredOfElem y b) - 1
          else if C = Cp' then
            (y.weight Cp' + y.weight (permCycleOfElem y.perm b) + δ') -
              (#(cyclePredOfElem y b) - 1 - y.weight (cyclePredOfElem y b))
          else y.weight C
        mergeCycleCOWP (by omega) y hcond.1 a' b hcond.2.1 hcond.2.2.1 hcond.2.2.2 w_rec
      else y) = x := by
    rintro _ rfl
    have hcond : 3 ≤ #(permCycles y.perm) ∧
        (Disjoint (permCycleOfElem y.perm a) (permCycleOfElem y.perm b) ∧
          permCycleOfElem y.perm a ∪ permCycleOfElem y.perm b =
            permCycleOfElem (splitCyclePerm y.perm a b) b ∧
          ∀ z ∉ permCycleOfElem (splitCyclePerm y.perm a b) b,
            permCycleOfElem (splitCyclePerm y.perm a b) z = permCycleOfElem y.perm z) ∧
        ((⟨0, by omega⟩ ∈ permCycleOfElem y.perm a → (cycleIndexOfElem y b).val = 0) ∧
          (⟨0, by omega⟩ ∉ permCycleOfElem y.perm a →
            (cycleIndexOfElem y b).val = (cycleIndexOfElem y a).val + 1)) ∧
        #(permCycles (splitCyclePerm y.perm a b)) = #(permCycles y.perm) - 1 :=
      ⟨hhm3, hpart, hadj, hcard_m⟩
    rw [dite_eq_left hcond]
    simp only [hy_pred, hyCf_wt]
    have hdes_eq :
        (mergeCycleCOWP (by omega) y hcond.1 a b hcond.2.1 hcond.2.2.1 hcond.2.2.2
          (fun _ ↦ 0)).descentCount = x.descentCount := by
      rw [descentCount_mergeCycleCOWP_eq _ _ _ _ _ _ _ _ (fun _ ↦ 0) x.weight]
      have hrec := mergeCycleCOWP_eq_of_splitCycleCOWP (by omega) x
        (by omega : 2 ≤ #(permCycles x.perm)) ha_mem ha_ne w' x.weight (fun _ _ ↦ rfl)
      simp only [← hy_eq] at hrec
      rw [hrec]
    have hy_des_eq : y.descentCount = x0_inj.descentCount := by
      rw [hy_eq]; exact descentCount_splitCycleCOWP_eq _ _ _ _ _ _ _
    have hrec := mergeCycleCOWP_eq_of_splitCycleCOWP (by omega) x
      (by omega : 2 ≤ #(permCycles x.perm)) ha_mem ha_ne w'
    simp only [← hy_eq] at hrec
    refine hrec _ (fun C hC ↦ ?_)
    have hσ_eq : splitCyclePerm y.perm a b = x.perm := by
      rw [hy_perm, splitCyclePerm_involutive]
    rw [hdes_eq, hy_des_eq, hσ_eq]
    by_cases hC_Cl : C = Cl
    · rw [ite_eq_left hC_Cl, hcard_Cf_eq, hC_Cl]; omega
    · rw [ite_eq_right hC_Cl]
      by_cases hC_Cp : C = Cp
      · rw [ite_eq_left hC_Cp, hyCp_wt, hy_perm, hyCb_wt, hcard_Cf_eq, hC_Cp]
        have hsum_w : wp + wb = W := by dsimp [wp, wb]; omega
        dsimp [δ, W] at hsum_w ⊢
        omega
      · rw [ite_eq_right hC_Cp]
        have hp_not_C : p ∉ C := fun hpC ↦ hC_Cp (eq_permCycleOfElem_of_mem hC hpC)
        have hb_not_C : b ∉ C := fun hbC ↦ hC_Cl (eq_permCycleOfElem_of_mem hC hbC)
        have hne_Cb : C ≠ Cb := fun h ↦ hb_not_C (h ▸ self_mem_permCycleOfElem σ' b)
        have hne_Cf : C ≠ Cf := fun h ↦ hC_Cl (by
          subst h
          exact (eq_permCycleOfElem_of_mem hC (self_mem_permCycleOfElem σ' a)).trans
            (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm b)
              (hCf_sub_Cl (self_mem_permCycleOfElem σ' a))).symm)
        have hC_mem' : C ∈ permCycles σ' := by
          rw [(permCycles_splitCyclePerm ha_mem ha_ne).1]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hC_Cl, hC⟩))
        rw [hy_eq, weight_splitCycleCOWP, ite_eq_left hC_mem']
        simp [w', hC_Cp, hne_Cb, hne_Cf]
  exact hstep _ ha_rec

lemma panhandleInv2_panhandleInj2 {k n m : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ)
    (hm2 : 2 ≤ m) {x : CycleOrderedWeightedPerm n} (hx : x ∈ panhandleS4 k hn cInit m) :
    panhandleInv2 hn (panhandleInj2 (k := k) hn cInit hm2 x) = x := by
  let y := panhandleInj2 (k := k) hn cInit hm2 x
  let p := elemPrev n hn
  let b := elemLast n hn
  let C₀ := permCycleOfElem x.perm p
  have hx' := hx
  simp only [panhandleS4_def, ite_eq_left (by omega : 1 < m), Finset.mem_filter,
    mem_cowpOfTypeFinset_iff] at hx'
  obtain ⟨⟨hcyc, _⟩, hsame, hnot_C₀, _⟩ := hx'
  have hp_mem : p ∈ permCycleOfElem x.perm b := by
    rw [← hsame]; exact self_mem_permCycleOfElem x.perm p
  have hp_ne : p ≠ b := elemPrev_ne_elemLast hn
  have hcap_C₀ : panhandleCycleCap hn cInit C₀ = 1 + ∑ j ∈ C₀, cInitOnFin cInit j := by
    rw [panhandleCycleCap_def, ite_eq_left (Or.inl (self_mem_permCycleOfElem x.perm p))]
  have hle_C₀ : 1 + ∑ j ∈ C₀, cInitOnFin cInit j ≤ x.weight C₀ := by
    have hnot_C₀' : ¬IsProperlyPanhandleWeighted hn cInit x C₀ := hnot_C₀
    rw [isProperlyPanhandleWeighted_def, hcap_C₀] at hnot_C₀'; omega
  let σ' := splitCyclePerm x.perm p b
  let Cf' := permCycleOfElem σ' p
  let Cb' := permCycleOfElem σ' b
  have hpos_Cf' : 1 ≤ #Cf' :=
    (nonempty_of_mem_permCycles (permCycleOfElem_mem_permCycles σ' p)).card_pos
  have hpos_Cb' : 1 ≤ #Cb' :=
    (nonempty_of_mem_permCycles (permCycleOfElem_mem_permCycles σ' b)).card_pos
  obtain ⟨hdj_fb, hun_fb⟩ := permCycleOfElem_splitCyclePerm_union hp_mem hp_ne
  have hCf'_ne_Cb' : Cf' ≠ Cb' := fun h ↦
    Finset.disjoint_left.mp hdj_fb (self_mem_permCycleOfElem σ' p)
      (show p ∈ Cb' from h ▸ self_mem_permCycleOfElem σ' p)
  let x0_inj := splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
    hp_mem hp_ne (fun _ ↦ 0)
  let δ := x0_inj.descentCount - x.descentCount
  obtain ⟨hdes_ge, hdes_le⟩ :=
    descentCount_splitCycleCOWP_bounds (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
      hp_mem hp_ne (fun _ ↦ 0)
  have hδ_le : δ ≤ 1 := by dsimp [δ, x0_inj]; omega
  let wb' := ∑ j ∈ Cb', cInitOnFin cInit j
  have hwb'_le : wb' + δ ≤ x.weight C₀ := by
    have hC₀_un : Cf' ∪ Cb' = C₀ := hun_fb.trans hsame.symm
    have hsum_split :
        ∑ j ∈ C₀, cInitOnFin cInit j =
          (∑ j ∈ Cf', cInitOnFin cInit j) + ∑ j ∈ Cb', cInitOnFin cInit j := by
      rw [← hC₀_un, Finset.sum_union hdj_fb]
    have : wb' ≤ ∑ j ∈ C₀, cInitOnFin cInit j := by dsimp [wb']; omega
    omega
  let wf' := x.weight C₀ - wb' - δ
  let w' : Finset (Fin n) → ℕ := fun C ↦
    if C = Cf' then wf' else if C = Cb' then wb' else x.weight C
  have hy_eq : y = splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
      hp_mem hp_ne w' := by
    dsimp [y]; rw [panhandleInj2_def, dite_eq_left hx]
  have hy_perm : y.perm = σ' := by rw [hy_eq]; exact splitCycleCOWP_perm _ _ _ _ _ _
  have hyCf'_mem : Cf' ∈ permCycles σ' := permCycleOfElem_mem_permCycles σ' p
  have hyCb'_mem : Cb' ∈ permCycles σ' := permCycleOfElem_mem_permCycles σ' b
  have hyCf'_wt : y.weight Cf' = wf' := by
    rw [hy_eq, weight_splitCycleCOWP, ite_eq_left hyCf'_mem]; simp [w']
  have hyCb'_wt : y.weight Cb' = wb' := by
    rw [hy_eq, weight_splitCycleCOWP, ite_eq_left hyCb'_mem]
    simp [w', hCf'_ne_Cb'.symm]
  have hpart : Disjoint (permCycleOfElem y.perm p) (permCycleOfElem y.perm b) ∧
      permCycleOfElem y.perm p ∪ permCycleOfElem y.perm b =
        permCycleOfElem (splitCyclePerm y.perm p b) b ∧
      ∀ z ∉ permCycleOfElem (splitCyclePerm y.perm p b) b,
        permCycleOfElem (splitCyclePerm y.perm p b) z = permCycleOfElem y.perm z := by
    rw [hy_perm, splitCyclePerm_involutive]
    exact ⟨hdj_fb, hun_fb, fun z hz ↦ (permCycleOfElem_splitCyclePerm_of_not_mem hp_mem hz).symm⟩
  have hadj : (⟨0, by omega⟩ ∈ permCycleOfElem y.perm p → (cycleIndexOfElem y b).val = 0) ∧
      (⟨0, by omega⟩ ∉ permCycleOfElem y.perm p →
        (cycleIndexOfElem y b).val = (cycleIndexOfElem y p).val + 1) := by
    have hcard' : #(permCycles σ') = #(permCycles x.perm) + 1 :=
      (permCycles_splitCyclePerm hp_mem hp_ne).2
    refine ⟨fun h0Cf_y ↦ ?_, fun h0Cf_y ↦ ?_⟩
    · have h0Cf : ⟨0, by omega⟩ ∈ Cf' := by
        change ⟨0, by omega⟩ ∈ permCycleOfElem σ' p
        rw [← hy_perm]; exact h0Cf_y
      have hjb_eq :
          cycleIndexOfElem
            (splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
              hp_mem hp_ne w') b = ⟨0, by rw [splitCycleCOWP_perm, hcard']; omega⟩ := by
        apply cycleIndexOfElem_eq_of_orderedCycle_eq
        rw [orderedCycle_splitCycleCOWP_of_mem_zero _ _ _ _ _ _ h0Cf]
        simp [splitCycleCOWP_perm]
      rw [hy_eq]; exact congr_arg Fin.val hjb_eq
    · have h0Cf : ⟨0, by omega⟩ ∉ Cf' := fun h ↦ h0Cf_y (by rw [hy_perm]; exact h)
      have hj0_lt := (cycleIndexOfElem x b).isLt
      have hjp_eq :
          cycleIndexOfElem
            (splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
              hp_mem hp_ne w') p =
            ⟨(cycleIndexOfElem x b).val, by rw [splitCycleCOWP_perm, hcard']; omega⟩ := by
        apply cycleIndexOfElem_eq_of_orderedCycle_eq
        rw [orderedCycle_splitCycleCOWP_of_not_mem_zero _ _ _ _ _ _ h0Cf]
        dsimp only; rw [dite_eq_right (by omega), ite_eq_left rfl, splitCycleCOWP_perm]
      have hjb_eq :
          cycleIndexOfElem
            (splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
              hp_mem hp_ne w') b =
            ⟨(cycleIndexOfElem x b).val + 1, by rw [splitCycleCOWP_perm, hcard']; omega⟩ := by
        apply cycleIndexOfElem_eq_of_orderedCycle_eq
        rw [orderedCycle_splitCycleCOWP_of_not_mem_zero _ _ _ _ _ _ h0Cf]
        dsimp only; rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
          splitCycleCOWP_perm]
      rw [hy_eq, congr_arg Fin.val hjp_eq, congr_arg Fin.val hjb_eq]
  have hcard_m : #(permCycles (splitCyclePerm y.perm p b)) = #(permCycles y.perm) - 1 := by
    rw [hy_perm, splitCyclePerm_involutive, (permCycles_splitCyclePerm hp_mem hp_ne).2]; omega
  have hcond : 3 ≤ #(permCycles y.perm) ∧
      (Disjoint (permCycleOfElem y.perm p) (permCycleOfElem y.perm b) ∧
        permCycleOfElem y.perm p ∪ permCycleOfElem y.perm b =
          permCycleOfElem (splitCyclePerm y.perm p b) b ∧
        ∀ z ∉ permCycleOfElem (splitCyclePerm y.perm p b) b,
          permCycleOfElem (splitCyclePerm y.perm p b) z = permCycleOfElem y.perm z) ∧
      ((⟨0, by omega⟩ ∈ permCycleOfElem y.perm p → (cycleIndexOfElem y b).val = 0) ∧
        (⟨0, by omega⟩ ∉ permCycleOfElem y.perm p →
          (cycleIndexOfElem y b).val = (cycleIndexOfElem y p).val + 1)) ∧
      #(permCycles (splitCyclePerm y.perm p b)) = #(permCycles y.perm) - 1 := by
    refine ⟨?_, hpart, hadj, hcard_m⟩
    rw [hy_perm, (permCycles_splitCyclePerm hp_mem hp_ne).2, hcyc]; omega
  change panhandleInv2 hn y = x
  dsimp only [panhandleInv2]
  rw [dite_eq_left hcond]
  have hdes_eq :
      (mergeCycleCOWP (by omega) y hcond.1 p b hcond.2.1 hcond.2.2.1 hcond.2.2.2
        (fun _ ↦ 0)).descentCount = x.descentCount := by
    rw [descentCount_mergeCycleCOWP_eq _ _ _ _ _ _ _ _ (fun _ ↦ 0) x.weight]
    have hrec := mergeCycleCOWP_eq_of_splitCycleCOWP (by omega) x
      (by omega : 2 ≤ #(permCycles x.perm)) hp_mem hp_ne w' x.weight (fun _ _ ↦ rfl)
    simp only [← hy_eq] at hrec
    rw [hrec]
  have hy_des_eq : y.descentCount = x0_inj.descentCount := by
    rw [hy_eq]; exact descentCount_splitCycleCOWP_eq _ _ _ _ _ _ _
  have hrec := mergeCycleCOWP_eq_of_splitCycleCOWP (by omega) x
    (by omega : 2 ≤ #(permCycles x.perm)) hp_mem hp_ne w'
  simp only [← hy_eq] at hrec
  refine hrec _ (fun C hC ↦ ?_)
  have hσ_eq : splitCyclePerm y.perm p b = x.perm := by
    rw [hy_perm, splitCyclePerm_involutive]
  rw [hdes_eq, hy_des_eq, hσ_eq]
  by_cases hC_C₀ : C = C₀
  · rw [ite_eq_left hC_C₀, hy_perm, hyCf'_wt, hyCb'_wt, hC_C₀]
    dsimp [wf', δ]
    omega
  · rw [ite_eq_right hC_C₀]
    have hne_b : C ≠ permCycleOfElem x.perm b := by rw [← hsame]; exact hC_C₀
    have hne_Cf' : C ≠ Cf' := fun h ↦ hne_b (by
      subst h
      have hsub : Cf' ⊆ permCycleOfElem x.perm b := fun z hz ↦ hun_fb ▸ Finset.mem_union_left _ hz
      exact (eq_permCycleOfElem_of_mem hC (self_mem_permCycleOfElem σ' p)).trans
        (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm b)
          (hsub (self_mem_permCycleOfElem σ' p))).symm)
    have hne_Cb' : C ≠ Cb' := fun h ↦ hne_b (by
      subst h
      have hsub : Cb' ⊆ permCycleOfElem x.perm b := fun z hz ↦ hun_fb ▸ Finset.mem_union_right _ hz
      exact (eq_permCycleOfElem_of_mem hC (self_mem_permCycleOfElem σ' b)).trans
        (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm b)
          (hsub (self_mem_permCycleOfElem σ' b))).symm)
    have hC_mem' : C ∈ permCycles σ' := by
      rw [(permCycles_splitCyclePerm hp_mem hp_ne).1]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_b, hC⟩))
    rw [hy_eq, weight_splitCycleCOWP, ite_eq_left hC_mem']
    simp [w', hne_Cf', hne_Cb']

lemma panhandleInj1_injOn {k n m : ℕ} (hn : 2 ≤ n) (hm2 : 2 ≤ m) :
    Set.InjOn (panhandleInj1 (k := k) (n := n) (m := m) hn hm2)
      (panhandleS3 k hn (fun _ ↦ 1) m) := by
  intro x₁ hx₁ x₂ hx₂ heq
  rw [← panhandleInv1_panhandleInj1 hn hm2 hx₁, ← panhandleInv1_panhandleInj1 hn hm2 hx₂, heq]

lemma panhandleInj2_injOn {k n m : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ) (hm2 : 2 ≤ m) :
    Set.InjOn (panhandleInj2 (k := k) (n := n) (m := m) hn cInit hm2)
      (panhandleS4 k hn cInit m) := by
  intro x₁ hx₁ x₂ hx₂ heq
  rw [← panhandleInv2_panhandleInj2 hn cInit hm2 hx₁,
    ← panhandleInv2_panhandleInj2 hn cInit hm2 hx₂, heq]

end PanhandleInjections

end Combinatorics

end Papers.arxiv_2303_04113
