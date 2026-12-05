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

public import Papers.arxiv_2303_04113.CycleSurgeryCOWP

/-!
# Forward Cycle-Splitting Maps `S₃ → S₁ ∪ S₂` and `S₄ → S₁ ∪ S₂`

This module defines the two maps `panhandleInj1` (`S₃ → S₁ ∪ S₂` for `cInit = fun _ ↦ 1`) and
`panhandleInj2` (`S₄ → S₁ ∪ S₂` for general `cInit : Fin (n - 2) → ℕ`) from Theorem 4.3 and
Remark 4.4 of Daniel McGinnis, *Ehrhart positivity for a certain class of panhandle matroids*
(`arXiv:2303.04113`), proves that both land in `S₁ ∪ S₂`, and establishes disjointness of their
images (`panhandleInj1_ne_panhandleInj2`).

## Main declarations

- `Papers.arxiv_2303_04113.Combinatorics.panhandleInj1`,
  `Papers.arxiv_2303_04113.Combinatorics.panhandleInj1_mem_union`:
  the first injection `f₁ : S₃ → S₁ ∪ S₂` for `cInit = fun _ ↦ 1`.
- `Papers.arxiv_2303_04113.Combinatorics.panhandleInj2`,
  `Papers.arxiv_2303_04113.Combinatorics.panhandleInj2_mem_union`:
  the second injection `f₂ : S₄ → S₁ ∪ S₂` for general `cInit : Fin (n - 2) → ℕ` (Remark 4.4 and
  Theorem 4.3).
- `Papers.arxiv_2303_04113.Combinatorics.panhandleInj1_ne_panhandleInj2`:
  disjointness `Im(f₁) ∩ Im(f₂) = ∅` via `elemPrev ∈ cyclePredOfElem y elemLast`.

## Source correspondence

In `main.tex` (Section 4):

- Theorem 4.3 (`\label{thm:positivity}`, lines 512–565): `Combinatorics.panhandleInj1`,
  `Combinatorics.panhandleInj2`, `Combinatorics.panhandleInj1_mem_union`,
  `Combinatorics.panhandleInj2_mem_union`, `Combinatorics.panhandleInj1_ne_panhandleInj2`.
- Remark 4.4 (`lines 569–571`): general `cInit : Fin (n - 2) → ℕ` form of
  `Combinatorics.panhandleInj2` and `Combinatorics.panhandleInj2_mem_union`.

## Formalization Notes

None (the Theorem 4.3 `k = n - 1, m = 2` erratum is repaired in
`Papers.arxiv_2303_04113.EhrhartPositivity`).
-/

@[expose] public section

namespace Papers.arxiv_2303_04113

open Finset

namespace Combinatorics

section PanhandleInjForward


/-- Map sending `panhandleS3 k hn (fun _ ↦ 1) m` into `panhandleS1 k hn (fun _ ↦ 1) m ∪
panhandleS2 k hn (fun _ ↦ 1) m` (injective on `panhandleS3` for `2 ≤ n` and `2 ≤ m`). For an
element of `panhandleS3`, splits `Cl := permCycleOfElem x.perm (elemLast n hn)` at
`a := (x.perm ^ (x.weight Cl + 1)) (elemLast n hn)` and redistributes excess weight from `Cp` and
`Cl` to `Cb` and `Cp`. -/
noncomputable def panhandleInj1 {k n m : ℕ} (hn : 2 ≤ n) (hm2 : 2 ≤ m)
    (x : CycleOrderedWeightedPerm n) : CycleOrderedWeightedPerm n :=
  if hx : x ∈ panhandleS3 k hn (fun _ ↦ 1) m then
    let p := elemPrev n hn
    let b := elemLast n hn
    let Cp := permCycleOfElem x.perm p
    let Cl := permCycleOfElem x.perm b
    have hx' : x ∈ panhandleS3 k hn (fun _ ↦ 1) m := hx
    have hcyc : #(permCycles x.perm) = m := by
      simp only [panhandleS3_def, Finset.mem_filter, mem_cowpOfTypeFinset_iff] at hx'
      exact hx'.1.1
    have hlt_Cl : x.weight Cl + 1 < #Cl := by
      simp only [panhandleS3_def, Finset.mem_filter, mem_cowpOfTypeFinset_iff] at hx'
      have h1 : x.weight Cl < ∑ j ∈ Cl, cInitOnFin (fun _ ↦ 1) j := hx'.2.2.2.2
      have hsum : ∑ j ∈ Cl, cInitOnFin (fun _ ↦ 1) j = #Cl - 1 := by
        have hcap := panhandleCycleCap_one hn Cl
        have hp_not : p ∉ Cl := fun hpCl ↦
          hx'.2.2.1 (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm b) hpCl).symm
        have hb_mem : b ∈ Cl := self_mem_permCycleOfElem x.perm b
        rw [panhandleCycleCap_def, ite_eq_left (Or.inr hb_mem)] at hcap
        rw [ite_eq_right (fun h ↦ hp_not h.1)] at hcap
        omega
      omega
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
    let x0 := splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
      ha_mem ha_ne (fun _ ↦ 0)
    let δ := x0.descentCount - x.descentCount
    let d := orderRankInFinset Cf a
    let W := (x.weight Cp - δ) + (x.weight Cl - d)
    let wb := min (#Cb - 1) W
    let wp := W - wb
    let w' : Finset (Fin n) → ℕ := fun C ↦
      if C = Cp then wp else if C = Cb then wb else if C = Cf then d else x.weight C
    splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
      ha_mem ha_ne w'
  else
    x

/-- Unfolded definition of `Combinatorics.panhandleInj1`. -/
theorem panhandleInj1_def {k n m : ℕ} (hn : 2 ≤ n) (hm2 : 2 ≤ m)
    (x : CycleOrderedWeightedPerm n) :
    panhandleInj1 (k := k) hn hm2 x =
      if hx : x ∈ panhandleS3 k hn (fun _ ↦ 1) m then
        let p := elemPrev n hn
        let b := elemLast n hn
        let Cp := permCycleOfElem x.perm p
        let Cl := permCycleOfElem x.perm b
        have hcyc : #(permCycles x.perm) = m := by
          simp only [panhandleS3_def, Finset.mem_filter, mem_cowpOfTypeFinset_iff] at hx
          exact hx.1.1
        let a := (x.perm ^ (x.weight Cl + 1)) b
        have ha_mem : a ∈ Cl :=
          (mem_permCycleOfElem_iff x.perm).mpr ⟨((x.weight Cl + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
        have ha_ne : a ≠ b := by
          simp only [panhandleS3_def, Finset.mem_filter, mem_cowpOfTypeFinset_iff] at hx
          have h1 : x.weight Cl < ∑ j ∈ Cl, cInitOnFin (fun _ ↦ 1) j := hx.2.2.2.2
          have hsum : ∑ j ∈ Cl, cInitOnFin (fun _ ↦ 1) j = #Cl - 1 := by
            have hcap := panhandleCycleCap_one hn Cl
            have hp_not : p ∉ Cl := fun hpCl ↦
              hx.2.2.1
                (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm b) hpCl).symm
            have hb_mem : b ∈ Cl := self_mem_permCycleOfElem x.perm b
            rw [panhandleCycleCap_def, ite_eq_left (Or.inr hb_mem)] at hcap
            rw [ite_eq_right (fun h ↦ hp_not h.1)] at hcap
            omega
          intro heq
          have hdvd := (pow_apply_eq_self_iff_card_dvd x.perm b (x.weight Cl + 1)).mp heq
          have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd
          have hcard_b : #(permCycleOfElem x.perm b) = #Cl := rfl
          omega
        let σ' := splitCyclePerm x.perm a b
        let Cf := permCycleOfElem σ' a
        let Cb := permCycleOfElem σ' b
        let x0 := splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
          ha_mem ha_ne (fun _ ↦ 0)
        let δ := x0.descentCount - x.descentCount
        let d := orderRankInFinset Cf a
        let W := (x.weight Cp - δ) + (x.weight Cl - d)
        let wb := min (#Cb - 1) W
        let wp := W - wb
        let w' : Finset (Fin n) → ℕ := fun C ↦
          if C = Cp then wp else if C = Cb then wb else if C = Cf then d else x.weight C
        splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
          ha_mem ha_ne w'
      else
        x := rfl

/-- Map sending `panhandleS4 k hn cInit m` into `panhandleS1 k hn cInit m ∪
panhandleS2 k hn cInit m` for arbitrary initial weights `cInit : Fin (n - 2) → ℕ` (`2 ≤ n`,
`2 ≤ m`; injective on `panhandleS4`). For an element of `panhandleS4`, splits the shared cycle
`C₀ := permCycleOfElem x.perm (elemPrev n hn)` at `a := elemPrev n hn`, sets the back-cycle weight
to `wb' := ∑ j ∈ Cb', cInitOnFin cInit j`, and sets the front-cycle weight to
`x.weight C₀ - wb' - δ`. -/
noncomputable def panhandleInj2 {k n m : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ)
    (hm2 : 2 ≤ m) (x : CycleOrderedWeightedPerm n) : CycleOrderedWeightedPerm n :=
  if hx : x ∈ panhandleS4 k hn cInit m then
    let p := elemPrev n hn
    let b := elemLast n hn
    let C₀ := permCycleOfElem x.perm p
    have hcyc : #(permCycles x.perm) = m := by
      simp only [panhandleS4_def, ite_eq_left (by omega : 1 < m), Finset.mem_filter,
        mem_cowpOfTypeFinset_iff] at hx
      exact hx.1.1
    have hp_mem : p ∈ permCycleOfElem x.perm b := by
      simp only [panhandleS4_def, ite_eq_left (by omega : 1 < m), Finset.mem_filter,
        mem_cowpOfTypeFinset_iff] at hx
      rw [← hx.2.1]; exact self_mem_permCycleOfElem x.perm p
    have hp_ne : p ≠ b := elemPrev_ne_elemLast hn
    let σ' := splitCyclePerm x.perm p b
    let Cf' := permCycleOfElem σ' p
    let Cb' := permCycleOfElem σ' b
    let x0 := splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
      hp_mem hp_ne (fun _ ↦ 0)
    let δ := x0.descentCount - x.descentCount
    let wb' := ∑ j ∈ Cb', cInitOnFin cInit j
    let wf' := x.weight C₀ - wb' - δ
    let w' : Finset (Fin n) → ℕ := fun C ↦
      if C = Cf' then wf' else if C = Cb' then wb' else x.weight C
    splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
      hp_mem hp_ne w'
  else
    x

/-- Unfolded definition of `Combinatorics.panhandleInj2`. -/
theorem panhandleInj2_def {k n m : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ) (hm2 : 2 ≤ m)
    (x : CycleOrderedWeightedPerm n) :
    panhandleInj2 (k := k) hn cInit hm2 x =
      if hx : x ∈ panhandleS4 k hn cInit m then
        let p := elemPrev n hn
        let b := elemLast n hn
        let C₀ := permCycleOfElem x.perm p
        have hcyc : #(permCycles x.perm) = m := by
          simp only [panhandleS4_def, ite_eq_left (by omega : 1 < m), Finset.mem_filter,
            mem_cowpOfTypeFinset_iff] at hx
          exact hx.1.1
        have hp_mem : p ∈ permCycleOfElem x.perm b := by
          simp only [panhandleS4_def, ite_eq_left (by omega : 1 < m), Finset.mem_filter,
            mem_cowpOfTypeFinset_iff] at hx
          rw [← hx.2.1]; exact self_mem_permCycleOfElem x.perm p
        have hp_ne : p ≠ b := elemPrev_ne_elemLast hn
        let σ' := splitCyclePerm x.perm p b
        let Cf' := permCycleOfElem σ' p
        let Cb' := permCycleOfElem σ' b
        let x0 := splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
          hp_mem hp_ne (fun _ ↦ 0)
        let δ := x0.descentCount - x.descentCount
        let wb' := ∑ j ∈ Cb', cInitOnFin cInit j
        let wf' := x.weight C₀ - wb' - δ
        let w' : Finset (Fin n) → ℕ := fun C ↦
          if C = Cf' then wf' else if C = Cb' then wb' else x.weight C
        splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
          hp_mem hp_ne w'
      else
        x := rfl

lemma panhandleInj1_mem_union {k n m : ℕ} (hn : 2 ≤ n) (hm2 : 2 ≤ m)
    {x : CycleOrderedWeightedPerm n} (hx : x ∈ panhandleS3 k hn (fun _ ↦ 1) m) :
    panhandleInj1 (k := k) hn hm2 x ∈
      panhandleS1 k hn (fun _ ↦ 1) m ∪ panhandleS2 k hn (fun _ ↦ 1) m := by
  dsimp [panhandleInj1]
  rw [dite_eq_left hx]
  let p := elemPrev n hn
  let b := elemLast n hn
  let Cp := permCycleOfElem x.perm p
  let Cl := permCycleOfElem x.perm b
  have hx' := hx
  simp only [panhandleS3_def, Finset.mem_filter, mem_cowpOfTypeFinset_iff] at hx'
  obtain ⟨⟨hcyc, hwt_des⟩, hother, hne_pl, hnot_Cp, hlt_Cl⟩ := hx'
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
  obtain ⟨_, _, _, _, _, hcard_Cb⟩ := permCycleOfElem_splitCyclePerm_right ha_mem ha_ne
  have hr_eq : r = x.weight Cl + 1 := by
    have h1 : r < cyclePeriod x.perm b := by rw [cyclePeriod_eq_card]; exact hrL
    have h2 : x.weight Cl + 1 < cyclePeriod x.perm b := by rw [cyclePeriod_eq_card]; exact hlt_Cl1
    exact pow_apply_injOn_range_cyclePeriod x.perm b
      (Finset.mem_range.mpr h1) (Finset.mem_range.mpr h2) hra
  have hcard_Cf_eq : #Cf = x.weight Cl + 1 := hcard_Cf.trans hr_eq
  have hcard_Cb_ge : 1 ≤ #Cb :=
    (nonempty_of_mem_permCycles (permCycleOfElem_mem_permCycles σ' b)).card_pos
  obtain ⟨hdj_fb, hun_fb⟩ := permCycleOfElem_splitCyclePerm_union ha_mem ha_ne
  have hCf_sub_Cl : Cf ⊆ Cl := fun z hz ↦ by
    change z ∈ permCycleOfElem x.perm b
    rw [← hun_fb]; exact Finset.mem_union_left _ hz
  have hCb_sub_Cl : Cb ⊆ Cl := fun z hz ↦ by
    change z ∈ permCycleOfElem x.perm b
    rw [← hun_fb]; exact Finset.mem_union_right _ hz
  have hp_not_Cf : p ∉ Cf := fun hpCf ↦ hp_not_Cl (hCf_sub_Cl hpCf)
  have hp_not_Cb : p ∉ Cb := fun hpCb ↦ hp_not_Cl (hCb_sub_Cl hpCb)
  have hb_not_Cf : b ∉ Cf := fun hbCf ↦
    Finset.disjoint_left.mp hdj_fb hbCf (self_mem_permCycleOfElem σ' b)
  have hb_mem_Cb : b ∈ Cb := self_mem_permCycleOfElem σ' b
  have hCp_eq : permCycleOfElem σ' p = Cp :=
    permCycleOfElem_splitCyclePerm_of_not_mem ha_mem hp_not_Cl
  have hCp_ne_Cf : Cp ≠ Cf := fun h ↦ hp_not_Cf (h ▸ self_mem_permCycleOfElem x.perm p)
  have hCp_ne_Cb : Cp ≠ Cb := fun h ↦ hp_not_Cb (h ▸ self_mem_permCycleOfElem x.perm p)
  have hCf_ne_Cb : Cf ≠ Cb := fun h ↦
    Finset.disjoint_left.mp hdj_fb (self_mem_permCycleOfElem σ' a)
      (show a ∈ Cb from h ▸ self_mem_permCycleOfElem σ' a)
  let x0 := splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
    ha_mem ha_ne (fun _ ↦ 0)
  let δ := x0.descentCount - x.descentCount
  obtain ⟨hdes_ge, hdes_le⟩ :=
    descentCount_splitCycleCOWP_bounds (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
      ha_mem ha_ne (fun _ ↦ 0)
  have hδ_le : δ ≤ 1 := by dsimp [δ, x0]; omega
  let d := orderRankInFinset Cf a
  have hd_lt : d < #Cf := orderRankInFinset_lt_card (self_mem_permCycleOfElem σ' a)
  let W := (x.weight Cp - δ) + (x.weight Cl - d)
  let wb := min (#Cb - 1) W
  let wp := W - wb
  let w' : Finset (Fin n) → ℕ := fun C ↦
    if C = Cp then wp else if C = Cb then wb else if C = Cf then d else x.weight C
  let y := splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
    ha_mem ha_ne w'
  have hy_perm : y.perm = σ' := splitCycleCOWP_perm _ _ _ _ _ _
  have hy_des : y.descentCount = x0.descentCount :=
    descentCount_splitCycleCOWP_eq _ _ _ _ _ _ _
  have hy_card : #(permCycles y.perm) = m + 1 := by
    rw [hy_perm, (permCycles_splitCyclePerm ha_mem ha_ne).2, hcyc]
  have hyCp_mem : Cp ∈ permCycles σ' := hCp_eq ▸ permCycleOfElem_mem_permCycles σ' p
  have hyCf_mem : Cf ∈ permCycles σ' := permCycleOfElem_mem_permCycles σ' a
  have hyCb_mem : Cb ∈ permCycles σ' := permCycleOfElem_mem_permCycles σ' b
  have hyCp_wt : y.weight Cp = wp := by
    dsimp [y]; rw [weight_splitCycleCOWP, ite_eq_left hyCp_mem]; simp [w']
  have hyCf_wt : y.weight Cf = d := by
    dsimp [y]; rw [weight_splitCycleCOWP, ite_eq_left hyCf_mem]
    simp [w', hCp_ne_Cf.symm, hCf_ne_Cb]
  have hyCb_wt : y.weight Cb = wb := by
    dsimp [y]; rw [weight_splitCycleCOWP, ite_eq_left hyCb_mem]
    simp [w', hCp_ne_Cb.symm]
  have hy_wt : y.totalWeight = x.totalWeight - δ := by
    rw [CycleOrderedWeightedPerm.totalWeight_def, hy_perm,
      (permCycles_splitCyclePerm ha_mem ha_ne).1]
    have hnot_Cf : Cf ∉ (permCycles x.perm).erase Cl := fun h ↦
      hp_not_Cf (by
        obtain ⟨hneCl, hCf_old⟩ := Finset.mem_erase.mp h
        exact absurd ((eq_permCycleOfElem_of_mem hCf_old (self_mem_permCycleOfElem σ' a)).trans
          (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm b)
            (hCf_sub_Cl (self_mem_permCycleOfElem σ' a))).symm) hneCl)
    have hnot_Cb : Cb ∉ (permCycles x.perm).erase Cl := fun h ↦ by
      obtain ⟨hneCl, hCb_old⟩ := Finset.mem_erase.mp h
      exact hneCl ((eq_permCycleOfElem_of_mem hCb_old hb_mem_Cb).trans
        (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm b)
          (hCb_sub_Cl hb_mem_Cb)).symm)
    have hnot_ins : Cf ∉ insert Cb ((permCycles x.perm).erase Cl) := by
      simp [hCf_ne_Cb, hnot_Cf]
    rw [Finset.sum_insert hnot_ins, Finset.sum_insert hnot_Cb]
    have hCp_mem_er : Cp ∈ (permCycles x.perm).erase Cl :=
      Finset.mem_erase.mpr ⟨hne_pl, permCycleOfElem_mem_permCycles x.perm p⟩
    have hsum_er :
        ∑ C ∈ (permCycles x.perm).erase Cl, y.weight C =
          wp + ∑ C ∈ ((permCycles x.perm).erase Cl).erase Cp, x.weight C := by
      rw [← Finset.add_sum_erase _ _ hCp_mem_er, hyCp_wt]
      congr 1
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      have hne1 : C ≠ Cp := (Finset.mem_erase.mp hC).1
      have hC_er := (Finset.mem_erase.mp hC).2
      have hne2 : C ≠ Cl := (Finset.mem_erase.mp hC_er).1
      have hC_old := (Finset.mem_erase.mp hC_er).2
      have hne_Cb : C ≠ Cb := fun h ↦ hne2 (by
        subst h
        exact (eq_permCycleOfElem_of_mem hC_old hb_mem_Cb).trans
          (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm b)
            (hCb_sub_Cl hb_mem_Cb)).symm)
      have hne_Cf : C ≠ Cf := fun h ↦ hne2 (by
        subst h
        exact (eq_permCycleOfElem_of_mem hC_old (self_mem_permCycleOfElem σ' a)).trans
          (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm b)
            (hCf_sub_Cl (self_mem_permCycleOfElem σ' a))).symm)
      have hC_mem' : C ∈ permCycles σ' := by
        rw [(permCycles_splitCyclePerm ha_mem ha_ne).1]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hC_er)
      dsimp [y]; rw [weight_splitCycleCOWP, ite_eq_left hC_mem']
      simp [w', hne1, hne_Cb, hne_Cf]
    rw [hyCf_wt, hyCb_wt, hsum_er]
    have hx_tot : x.totalWeight =
        x.weight Cl +
          (x.weight Cp + ∑ C ∈ ((permCycles x.perm).erase Cl).erase Cp, x.weight C) := by
      rw [CycleOrderedWeightedPerm.totalWeight_def,
        ← Finset.add_sum_erase _ _ (permCycleOfElem_mem_permCycles x.perm b),
        ← Finset.add_sum_erase _ _ hCp_mem_er]
    rw [hx_tot]
    have hwp_wb : d + (wb + wp) = x.weight Cl + (x.weight Cp - δ) := by
      dsimp [wp, wb, W]; omega
    omega
  have hy_type : y ∈ cowpOfTypeFinset n (m + 1) k := by
    rw [mem_cowpOfTypeFinset_iff]
    refine ⟨hy_card, ?_⟩
    rw [hy_wt, hy_des]
    have hx_ge : δ ≤ x.totalWeight := by
      have hCp_le : x.weight Cp ≤ x.totalWeight := by
        rw [CycleOrderedWeightedPerm.totalWeight_def]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (permCycleOfElem_mem_permCycles x.perm p)
      omega
    have hdes_ge' : x.descentCount ≤ x0.descentCount := hdes_ge
    omega
  have hy_other_prop : ∀ C ∈ permCycles y.perm, C ≠ Cp →
      IsProperlyPanhandleWeighted hn (fun _ ↦ 1) y C := by
    intro C hCy hneCp
    rw [hy_perm, (permCycles_splitCyclePerm ha_mem ha_ne).1] at hCy
    rcases Finset.mem_insert.mp hCy with rfl | hCy'
    · rw [isProperlyPanhandleWeighted_def, panhandleCycleCap_one,
        ite_eq_right (fun h ↦ hp_not_Cf h.1), hyCf_wt]
      exact hd_lt
    · rcases Finset.mem_insert.mp hCy' with rfl | hCy''
      · rw [isProperlyPanhandleWeighted_def, panhandleCycleCap_one,
          ite_eq_right (fun h ↦ hp_not_Cb h.1), hyCb_wt]
        change wb < #Cb
        have hwb_le : wb ≤ #Cb - 1 := min_le_left _ _
        omega
      · obtain ⟨hneCl, hC_old⟩ := Finset.mem_erase.mp hCy''
        have hp_not_C : p ∉ C := fun hpC ↦
          hneCp (eq_permCycleOfElem_of_mem hC_old hpC)
        have hb_not_C : b ∉ C := fun hbC ↦
          hneCl (eq_permCycleOfElem_of_mem hC_old hbC)
        have hne_Cb : C ≠ Cb := fun h ↦ hb_not_C (h ▸ hb_mem_Cb)
        have hne_Cf : C ≠ Cf := fun h ↦ hneCl (by
          subst h
          exact (eq_permCycleOfElem_of_mem hC_old (self_mem_permCycleOfElem σ' a)).trans
            (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm b)
              (hCf_sub_Cl (self_mem_permCycleOfElem σ' a))).symm)
        have hC_mem' : C ∈ permCycles σ' := by
          rw [(permCycles_splitCyclePerm ha_mem ha_ne).1]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hCy'')
        have hyC : y.weight C = x.weight C := by
          dsimp [y]; rw [weight_splitCycleCOWP, ite_eq_left hC_mem']
          simp [w', hneCp, hne_Cb, hne_Cf]
        rw [isProperlyPanhandleWeighted_def, hyC]
        exact hother C hC_old hp_not_C hb_not_C
  rw [Finset.mem_union]
  by_cases hwp : wp < #Cp
  · left
    simp only [panhandleS1_def, ite_eq_left (Or.inr (by omega : 0 < m)), Finset.mem_filter]
    refine ⟨hy_type, fun C hCy ↦ ?_⟩
    by_cases hC_Cp : C = Cp
    · subst hC_Cp
      rw [isProperlyPanhandleWeighted_def, hcap_Cp, hyCp_wt]; exact hwp
    · exact hy_other_prop C hCy hC_Cp
  · right
    simp only [panhandleS2_def, Finset.mem_filter]
    have hyCp_eq : permCycleOfElem y.perm p = Cp := hy_perm ▸ hCp_eq
    have hyCb_eq : permCycleOfElem y.perm b = Cb := hy_perm ▸ rfl
    refine ⟨hy_type, fun C hCy hp_not_C ↦ hy_other_prop C hCy (fun h ↦ hp_not_C (h ▸
      self_mem_permCycleOfElem x.perm p)), ?_, ?_, ?_⟩
    · rw [hyCp_eq, hyCb_eq]; exact hCp_ne_Cb
    · rw [hyCp_eq, isProperlyPanhandleWeighted_def, hcap_Cp, hyCp_wt]; exact hwp
    · rw [hyCb_eq, hyCb_wt]
      have hsum_Cb : ∑ j ∈ Cb, cInitOnFin (fun _ ↦ 1) j = #Cb - 1 := by
        have hcap := panhandleCycleCap_one hn Cb
        rw [panhandleCycleCap_def, ite_eq_left (Or.inr hb_mem_Cb),
          ite_eq_right (fun h ↦ hp_not_Cb h.1)] at hcap
        omega
      have hW_gt : #Cb - 1 < W := by
        by_contra hle; push Not at hle
        have hwb_eq : wb = W := min_eq_right hle
        have hwp0 : wp = 0 := by dsimp [wp]; omega
        omega
      rw [hsum_Cb]; exact min_eq_left (le_of_lt hW_gt)

lemma panhandleInj2_mem_union {k n m : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ)
    (hm2 : 2 ≤ m) {x : CycleOrderedWeightedPerm n} (hx : x ∈ panhandleS4 k hn cInit m) :
    panhandleInj2 (k := k) hn cInit hm2 x ∈
      panhandleS1 k hn cInit m ∪ panhandleS2 k hn cInit m := by
  dsimp [panhandleInj2]
  rw [dite_eq_left hx]
  let p := elemPrev n hn
  let b := elemLast n hn
  let C₀ := permCycleOfElem x.perm p
  have hx' := hx
  simp only [panhandleS4_def, ite_eq_left (by omega : 1 < m), Finset.mem_filter,
    mem_cowpOfTypeFinset_iff] at hx'
  obtain ⟨⟨hcyc, hwt_des⟩, hsame, hnot_C₀, hother⟩ := hx'
  have hp_mem : p ∈ permCycleOfElem x.perm b := by
    rw [← hsame]; exact self_mem_permCycleOfElem x.perm p
  have hp_ne : p ≠ b := elemPrev_ne_elemLast hn
  have hb_mem_C₀ : b ∈ C₀ := by
    change b ∈ permCycleOfElem x.perm (elemPrev n hn)
    rw [hsame]; exact self_mem_permCycleOfElem x.perm b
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
  have hp_not_Cb' : p ∉ Cb' := fun hpCb' ↦
    Finset.disjoint_left.mp hdj_fb (self_mem_permCycleOfElem σ' p) hpCb'
  have hb_not_Cf' : b ∉ Cf' := fun hbCf' ↦
    Finset.disjoint_left.mp hdj_fb hbCf' (self_mem_permCycleOfElem σ' b)
  let x0 := splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
    hp_mem hp_ne (fun _ ↦ 0)
  let δ := x0.descentCount - x.descentCount
  obtain ⟨hdes_ge, hdes_le⟩ :=
    descentCount_splitCycleCOWP_bounds (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
      hp_mem hp_ne (fun _ ↦ 0)
  have hδ_le : δ ≤ 1 := by dsimp [δ, x0]; omega
  let wb' := ∑ j ∈ Cb', cInitOnFin cInit j
  have hsum_C₀_split :
      ∑ j ∈ C₀, cInitOnFin cInit j =
        (∑ j ∈ Cf', cInitOnFin cInit j) + ∑ j ∈ Cb', cInitOnFin cInit j := by
    have hC₀_un : Cf' ∪ Cb' = C₀ := hun_fb.trans hsame.symm
    rw [← hC₀_un, Finset.sum_union hdj_fb]
  have hwb'_le : wb' + δ ≤ x.weight C₀ := by
    have : wb' ≤ ∑ j ∈ C₀, cInitOnFin cInit j := by dsimp [wb']; omega
    omega
  let wf' := x.weight C₀ - wb' - δ
  let w' : Finset (Fin n) → ℕ := fun C ↦
    if C = Cf' then wf' else if C = Cb' then wb' else x.weight C
  let y := splitCycleCOWP (by omega : 0 < n) x (by omega : 2 ≤ #(permCycles x.perm))
    hp_mem hp_ne w'
  have hy_perm : y.perm = σ' := splitCycleCOWP_perm _ _ _ _ _ _
  have hy_des : y.descentCount = x0.descentCount :=
    descentCount_splitCycleCOWP_eq _ _ _ _ _ _ _
  have hy_card : #(permCycles y.perm) = m + 1 := by
    rw [hy_perm, (permCycles_splitCyclePerm hp_mem hp_ne).2, hcyc]
  have hyCf'_mem : Cf' ∈ permCycles σ' := permCycleOfElem_mem_permCycles σ' p
  have hyCb'_mem : Cb' ∈ permCycles σ' := permCycleOfElem_mem_permCycles σ' b
  have hyCf'_wt : y.weight Cf' = wf' := by
    dsimp [y]; rw [weight_splitCycleCOWP, ite_eq_left hyCf'_mem]; simp [w']
  have hyCb'_wt : y.weight Cb' = wb' := by
    dsimp [y]; rw [weight_splitCycleCOWP, ite_eq_left hyCb'_mem]
    simp [w', hCf'_ne_Cb'.symm]
  have hy_wt : y.totalWeight = x.totalWeight - δ := by
    rw [CycleOrderedWeightedPerm.totalWeight_def, hy_perm,
      (permCycles_splitCyclePerm hp_mem hp_ne).1]
    have hnot_Cf' : Cf' ∉ (permCycles x.perm).erase (permCycleOfElem x.perm b) := fun h ↦ by
      obtain ⟨hneC₀, hCf'_old⟩ := Finset.mem_erase.mp h
      have hsub : Cf' ⊆ permCycleOfElem x.perm b := fun z hz ↦ hun_fb ▸ Finset.mem_union_left _ hz
      exact hneC₀ ((eq_permCycleOfElem_of_mem hCf'_old (self_mem_permCycleOfElem σ' p)).trans
        (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm b)
          (hsub (self_mem_permCycleOfElem σ' p))).symm)
    have hnot_Cb' : Cb' ∉ (permCycles x.perm).erase (permCycleOfElem x.perm b) := fun h ↦ by
      obtain ⟨hneC₀, hCb'_old⟩ := Finset.mem_erase.mp h
      have hsub : Cb' ⊆ permCycleOfElem x.perm b := fun z hz ↦ hun_fb ▸ Finset.mem_union_right _ hz
      exact hneC₀ ((eq_permCycleOfElem_of_mem hCb'_old (self_mem_permCycleOfElem σ' b)).trans
        (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm b)
          (hsub (self_mem_permCycleOfElem σ' b))).symm)
    have hnot_ins : Cf' ∉ insert Cb' ((permCycles x.perm).erase (permCycleOfElem x.perm b)) := by
      simp [hCf'_ne_Cb', hnot_Cf']
    rw [Finset.sum_insert hnot_ins, Finset.sum_insert hnot_Cb']
    have hsum_er :
        ∑ C ∈ (permCycles x.perm).erase (permCycleOfElem x.perm b), y.weight C =
          ∑ C ∈ (permCycles x.perm).erase (permCycleOfElem x.perm b), x.weight C := by
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      obtain ⟨hneC₀, hC_old⟩ := Finset.mem_erase.mp hC
      have hne_Cf : C ≠ Cf' := fun h ↦ hneC₀ (by
        subst h
        have hsub : Cf' ⊆ permCycleOfElem x.perm b := fun z hz ↦ hun_fb ▸ Finset.mem_union_left _ hz
        exact (eq_permCycleOfElem_of_mem hC_old (self_mem_permCycleOfElem σ' p)).trans
          (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm b)
            (hsub (self_mem_permCycleOfElem σ' p))).symm)
      have hne_Cb : C ≠ Cb' := fun h ↦ hneC₀ (by
        subst h
        have hsub : Cb' ⊆ permCycleOfElem x.perm b :=
          fun z hz ↦ hun_fb ▸ Finset.mem_union_right _ hz
        exact (eq_permCycleOfElem_of_mem hC_old (self_mem_permCycleOfElem σ' b)).trans
          (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm b)
            (hsub (self_mem_permCycleOfElem σ' b))).symm)
      have hC_mem' : C ∈ permCycles σ' := by
        rw [(permCycles_splitCyclePerm hp_mem hp_ne).1]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hC)
      dsimp [y]; rw [weight_splitCycleCOWP, ite_eq_left hC_mem']
      simp [w', hne_Cf, hne_Cb]
    rw [hyCf'_wt, hyCb'_wt, hsum_er]
    have hx_tot : x.totalWeight =
        x.weight C₀ + ∑ C ∈ (permCycles x.perm).erase (permCycleOfElem x.perm b), x.weight C := by
      rw [CycleOrderedWeightedPerm.totalWeight_def,
        ← Finset.add_sum_erase _ _ (permCycleOfElem_mem_permCycles x.perm b)]
      congr 1; exact congr_arg x.weight hsame.symm
    rw [hx_tot]
    have hwf_wb : wf' + wb' = x.weight C₀ - δ := by
      dsimp [wf']; omega
    omega
  have hy_type : y ∈ cowpOfTypeFinset n (m + 1) k := by
    rw [mem_cowpOfTypeFinset_iff]
    refine ⟨hy_card, ?_⟩
    rw [hy_wt, hy_des]
    have hx_ge : δ ≤ x.totalWeight := by
      have hC₀_le : x.weight C₀ ≤ x.totalWeight := by
        rw [CycleOrderedWeightedPerm.totalWeight_def]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (permCycleOfElem_mem_permCycles x.perm p)
      omega
    have hdes_ge' : x.descentCount ≤ x0.descentCount := hdes_ge
    omega
  have hcap_Cf' : panhandleCycleCap hn cInit Cf' = 1 + ∑ j ∈ Cf', cInitOnFin cInit j := by
    rw [panhandleCycleCap_def, ite_eq_left (Or.inl (self_mem_permCycleOfElem σ' p))]
  have hcap_Cb' : panhandleCycleCap hn cInit Cb' = 1 + ∑ j ∈ Cb', cInitOnFin cInit j := by
    rw [panhandleCycleCap_def, ite_eq_left (Or.inr (self_mem_permCycleOfElem σ' b))]
  have hy_other_prop : ∀ C ∈ permCycles y.perm, C ≠ Cf' →
      IsProperlyPanhandleWeighted hn cInit y C := by
    intro C hCy hneCf'
    rw [hy_perm, (permCycles_splitCyclePerm hp_mem hp_ne).1] at hCy
    rcases Finset.mem_insert.mp hCy with rfl | hCy'
    · exact absurd rfl hneCf'
    · rcases Finset.mem_insert.mp hCy' with rfl | hCy''
      · rw [isProperlyPanhandleWeighted_def, hcap_Cb', hyCb'_wt]
        dsimp [wb']; omega
      · obtain ⟨hneC₀, hC_old⟩ := Finset.mem_erase.mp hCy''
        have hneC₀' : C ≠ C₀ := by rw [← hsame] at hneC₀; exact hneC₀
        have hne_Cb : C ≠ Cb' := fun h ↦ hneC₀ (by
          subst h
          have hsub : Cb' ⊆ permCycleOfElem x.perm b :=
            fun z hz ↦ hun_fb ▸ Finset.mem_union_right _ hz
          exact (eq_permCycleOfElem_of_mem hC_old (self_mem_permCycleOfElem σ' b)).trans
            (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles x.perm b)
              (hsub (self_mem_permCycleOfElem σ' b))).symm)
        have hC_mem' : C ∈ permCycles σ' := by
          rw [(permCycles_splitCyclePerm hp_mem hp_ne).1]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hCy'')
        have hyC : y.weight C = x.weight C := by
          dsimp [y]; rw [weight_splitCycleCOWP, ite_eq_left hC_mem']
          simp [w', hneCf', hne_Cb]
        rw [isProperlyPanhandleWeighted_def, hyC]
        exact hother C hC_old hneC₀'
  rw [Finset.mem_union]
  by_cases hwf : wf' < 1 + ∑ j ∈ Cf', cInitOnFin cInit j
  · left
    simp only [panhandleS1_def, ite_eq_left (Or.inr (by omega : 0 < m)), Finset.mem_filter]
    refine ⟨hy_type, fun C hCy ↦ ?_⟩
    by_cases hC_Cf' : C = Cf'
    · subst hC_Cf'
      rw [isProperlyPanhandleWeighted_def, hcap_Cf', hyCf'_wt]; exact hwf
    · exact hy_other_prop C hCy hC_Cf'
  · right
    simp only [panhandleS2_def, Finset.mem_filter]
    have hyCf'_eq : permCycleOfElem y.perm p = Cf' := hy_perm ▸ rfl
    have hyCb'_eq : permCycleOfElem y.perm b = Cb' := hy_perm ▸ rfl
    refine ⟨hy_type, fun C hCy hp_not_C ↦ hy_other_prop C hCy (fun h ↦ hp_not_C (h ▸
      self_mem_permCycleOfElem σ' p)), ?_, ?_, ?_⟩
    · rw [hyCf'_eq, hyCb'_eq]; exact hCf'_ne_Cb'
    · rw [hyCf'_eq, isProperlyPanhandleWeighted_def, hcap_Cf', hyCf'_wt]; exact hwf
    · rw [hyCb'_eq, hyCb'_wt]

lemma elemPrev_notMem_cyclePredOfElem_panhandleInj1 {k n m : ℕ} (hn : 2 ≤ n) (hm2 : 2 ≤ m)
    {x : CycleOrderedWeightedPerm n} (hx : x ∈ panhandleS3 k hn (fun _ ↦ 1) m) :
    elemPrev n hn ∉ cyclePredOfElem (panhandleInj1 (k := k) hn hm2 x) (elemLast n hn) := by
  dsimp [panhandleInj1]
  rw [dite_eq_left hx, cyclePredOfElem_splitCycleCOWP]
  simp only [panhandleS3_def, Finset.mem_filter] at hx
  obtain ⟨_, _, hne_pl, _, hlt_Cl⟩ := hx
  intro hpCf
  have hp_not_Cl : elemPrev n hn ∉ permCycleOfElem x.perm (elemLast n hn) := fun hpCl ↦
    hne_pl (eq_permCycleOfElem_of_mem
      (permCycleOfElem_mem_permCycles x.perm (elemLast n hn)) hpCl).symm
  have hsum_Cl : ∑ j ∈ permCycleOfElem x.perm (elemLast n hn), cInitOnFin (fun _ ↦ 1) j =
      #(permCycleOfElem x.perm (elemLast n hn)) - 1 := by
    have hcap := panhandleCycleCap_one hn (permCycleOfElem x.perm (elemLast n hn))
    rw [panhandleCycleCap_def, ite_eq_left (Or.inr (self_mem_permCycleOfElem x.perm _)),
      ite_eq_right (fun h ↦ hp_not_Cl h.1)] at hcap
    omega
  have ha_mem : (x.perm ^
      (x.weight (permCycleOfElem x.perm (elemLast n hn)) + 1)) (elemLast n hn) ∈
      permCycleOfElem x.perm (elemLast n hn) :=
    (mem_permCycleOfElem_iff x.perm).mpr ⟨_, by rw [zpow_natCast]⟩
  have ha_ne : (x.perm ^
      (x.weight (permCycleOfElem x.perm (elemLast n hn)) + 1)) (elemLast n hn) ≠
      elemLast n hn := by
    intro heq
    have hdvd := (pow_apply_eq_self_iff_card_dvd x.perm _ _).mp heq
    have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd
    omega
  obtain ⟨_, hun⟩ := permCycleOfElem_splitCyclePerm_union ha_mem ha_ne
  exact hp_not_Cl (hun ▸ Finset.mem_union_left _ hpCf)

lemma elemPrev_mem_cyclePredOfElem_panhandleInj2 {k n m : ℕ} (hn : 2 ≤ n)
    (cInit : Fin (n - 2) → ℕ) (hm2 : 2 ≤ m)
    {x : CycleOrderedWeightedPerm n} (hx : x ∈ panhandleS4 k hn cInit m) :
    elemPrev n hn ∈ cyclePredOfElem (panhandleInj2 (k := k) hn cInit hm2 x) (elemLast n hn) := by
  dsimp [panhandleInj2]
  rw [dite_eq_left hx, cyclePredOfElem_splitCycleCOWP]
  exact self_mem_permCycleOfElem _ (elemPrev n hn)

lemma panhandleInj1_ne_panhandleInj2 {k n m : ℕ} (hn : 2 ≤ n) (cInit : Fin (n - 2) → ℕ)
    (hm2 : 2 ≤ m)
    {x₁ : CycleOrderedWeightedPerm n} (hx₁ : x₁ ∈ panhandleS3 k hn (fun _ ↦ 1) m)
    {x₂ : CycleOrderedWeightedPerm n} (hx₂ : x₂ ∈ panhandleS4 k hn cInit m) :
    panhandleInj1 (k := k) hn hm2 x₁ ≠ panhandleInj2 (k := k) hn cInit hm2 x₂ := by
  intro heq
  have h1 := elemPrev_notMem_cyclePredOfElem_panhandleInj1 hn hm2 hx₁
  have h2 := elemPrev_mem_cyclePredOfElem_panhandleInj2 hn cInit hm2 hx₂
  rw [heq] at h1
  exact h1 h2

end PanhandleInjForward

end Combinatorics

end Papers.arxiv_2303_04113
