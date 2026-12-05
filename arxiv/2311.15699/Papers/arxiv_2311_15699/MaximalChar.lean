module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas M. Chen,
"On the Structure of Permutation Invariant Parking", arXiv:2311.15699,
https://arxiv.org/abs/2311.15699. Original paper copyright (c) 2023 Douglas M. Chen,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2311_15699.AlmostConstant

import Mathlib.Algebra.BigOperators.Fin

/-!
# Maximal Characteristic Characterization

This module formalizes the maximal-characteristic classification from Section 2 of Douglas M. Chen,
*"On the Structure of Permutation Invariant Parking"* (`arXiv:2311.15699`).

We prove that a positive car length vector `y : Fin n → ℕ` attains maximal characteristic
`parkingChar y = n - 1` if and only if `y 0 ≥ y 1 = y 2 = ⋯ = y (n - 1)` (with the
corresponding universal formulation for all `0 < n`).

## Main declarations

* `Papers.arxiv_2311_15699.parkingChar_two_eq_one_iff`:
  two-car characterization `parkingChar y = 1 ↔ y 1 ≤ y 0`.
* `Papers.arxiv_2311_15699.eq_of_parkingChar_three_eq_two`:
  base case `n = 3` (`parkingChar y = 2 → y 1 = y 2`).
* `Papers.arxiv_2311_15699.tail_eq_of_parkingChar_eq_pred`:
  inductive equality of all trailing car lengths `y i = y j` (`0 < i.1, j.1`) when
  `parkingChar y = n - 1`.
* `Papers.arxiv_2311_15699.parkingChar_eq_pred_iff`,
  `Papers.arxiv_2311_15699.parkingChar_eq_pred_iff_of_pos`:
  full characterization `parkingChar y = n - 1 ↔ y_1 ≥ y_2 = ⋯ = y_n`.

## Source correspondence

* Section 1 (`\label{section: introduction}`): `\label{mainthm: maxchar}`.
* Section 2 (`\label{section: almostconstant}`): `\label{lemma: twocarschar}`,
  `\label{lemma: charmaximpliesACbasecase}`, `\label{theorem: charmaximpliesAC}`.
-/

public section

namespace Papers.arxiv_2311_15699

private lemma eq_last_or_eq_castSucc {k : ℕ} (i : Fin (k + 1)) :
    i = Fin.last k ∨ ∃ i₀ : Fin k, i = i₀.castSucc :=
  Fin.lastCases (Or.inl rfl) (fun i₀ ↦ Or.inr ⟨i₀, rfl⟩) i

private def rotateLeftPerm (n : ℕ) (hn : 0 < n) : Equiv.Perm (Fin n) where
  toFun j := if h : j.1 + 1 < n then ⟨j.1 + 1, h⟩ else ⟨0, hn⟩
  invFun j := if j.1 = 0 then ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ else ⟨j.1 - 1, by omega⟩
  left_inv j := Fin.ext (by
    dsimp; by_cases h1 : j.1 + 1 < n
    · simp [h1]
    · have h2 : j.1 = n - 1 := by omega
      have h3 : ¬ (n - 1) + 1 < n := by omega
      simp [h2, h3])
  right_inv j := Fin.ext (by
    dsimp; by_cases h1 : j.1 = 0
    · have h2 : ¬ (n - 1) + 1 < n := by omega
      simp [h1, h2]
    · have h2 : j.1 - 1 + 1 < n := by omega
      simp [h1, h2]; omega)

private lemma rotateLeftPerm_last {n : ℕ} (hn : 0 < n) :
    rotateLeftPerm n hn ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = ⟨0, hn⟩ := by
  dsimp only [rotateLeftPerm, Equiv.coe_fn_mk]; split_ifs with h
  · exfalso; omega
  · rfl

private lemma rotateLeftPerm_of_lt {n : ℕ} (hn : 0 < n) {j : Fin n} (hj : j.1 + 1 < n) :
    rotateLeftPerm n hn j = ⟨j.1 + 1, hj⟩ := by
  dsimp only [rotateLeftPerm, Equiv.coe_fn_mk]; split_ifs; rfl

private lemma parkingChar_almostConstant_eq_zero_of_lt {n b a : ℕ}
    (hn : 2 ≤ n) (hb : 0 < b) (hlt : b < a) : parkingChar (almostConstant n b a) = 0 := by
  have ha : 0 < a := lt_trans hb hlt
  have hndvd : ¬ a ∣ b := Nat.not_dvd_of_pos_of_lt hb hlt
  have hdiv : b / a = 0 := Nat.div_eq_of_lt hlt
  have hinv : invariantParkingAssortments (almostConstant n b a) = {fun _ ↦ 1} := by
    ext x; simp only [mem_invariantParkingAssortments, Finset.mem_singleton]
    rw [isInvariantParkingAssortment_almostConstant_iff_of_not_dvd_min hn hb ha hndvd,
      hdiv]
    constructor
    · intro hx; ext j
      have hxj := hx ((Tuple.sort x).symm j)
      simp only [Function.comp_apply, Equiv.apply_symm_apply, zero_add,
        Nat.min_eq_right (Nat.succ_le_succ (Nat.zero_le _)), Finset.Icc_self,
        Finset.image_singleton, Nat.sub_self, zero_mul, add_zero, Finset.mem_singleton] at hxj
      exact hxj
    · rintro rfl j; simp
  rw [parkingChar_def, hinv, Finset.sup_singleton, parkingDegree_const_one]

/-- Two-car characteristic characterization: for `y : Fin 2 → ℕ` with positive entries,
`parkingChar y = 1` iff `y 1 ≤ y 0`. -/
theorem parkingChar_two_eq_one_iff {y : Fin 2 → ℕ} (hy : ∀ i, 0 < y i) :
    parkingChar y = 1 ↔ y 1 ≤ y 0 := by
  have hy_eq : y = almostConstant 2 (y 0) (y 1) := by ext i; fin_cases i <;> rfl
  rw [hy_eq]; change parkingChar (almostConstant 2 (y 0) (y 1)) = 1 ↔ y 1 ≤ y 0
  constructor
  · intro hchar; by_contra hlt; push Not at hlt
    have := parkingChar_almostConstant_eq_zero_of_lt le_rfl (hy 0) hlt; omega
  · intro hle
    have hle_pred : parkingChar (almostConstant 2 (y 0) (y 1)) ≤ 1 :=
      parkingChar_le_pred (almostConstant_pos (hy 0) (hy 1))
    let w : Fin 2 → ℕ := ![1, 1 + y 1]
    have hw_mono : Monotone w := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [w] at hij ⊢
    have hw_sort : w ∘ Tuple.sort w = w :=
      ((Tuple.comp_sort_eq_comp_iff_monotone (σ := Equiv.refl _)).mpr hw_mono).symm
    have hw_inv : IsInvariantParkingAssortment (almostConstant 2 (y 0) (y 1)) w := by
      have hw_mem : ∀ i : Fin 2, (w ∘ Tuple.sort w) i ∈
          (Finset.Icc 1 (i.1 + 1)).image (fun k ↦ 1 + (k - 1) * y 1) := fun i ↦ by
        rw [hw_sort]; fin_cases i
        · exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simp [w]⟩
        · exact Finset.mem_image.mpr ⟨2, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simp [w]⟩
      by_cases hdvd : y 1 ∣ y 0
      · exact (isInvariantParkingAssortment_almostConstant_iff_of_dvd le_rfl (hy 0) (hy 1) hdvd).mpr
          hw_mem
      · have hgt : (2 - 1) * y 1 < y 0 := by
          have hne : y 1 ≠ y 0 := fun heq ↦ hdvd ⟨1, by omega⟩
          simp only [Nat.sub_one, Nat.pred_succ, one_mul]; omega
        exact (isInvariantParkingAssortment_almostConstant_iff_of_gt le_rfl (hy 0) (hy 1) hgt).mpr
          hw_mem
    have hdeg : parkingDegree w = 1 := by
      rw [parkingDegree_def]
      have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ w i ≠ 1) = {1} := by
        ext i; fin_cases i <;> simp [w, (hy 1).ne']
      rw [hfilt, Finset.card_singleton]
    have hge := hdeg ▸ parkingDegree_le_parkingChar hw_inv
    omega

private lemma eq_last_of_parkingChar_eq_pred {k : ℕ} (hk : 2 ≤ k) {y : Fin (k + 1) → ℕ}
    (hy : ∀ i, 0 < y i) (hchar : parkingChar y = k)
    (htail : ∀ j : Fin k, 1 ≤ j.1 → y j.castSucc = y ⟨1, by omega⟩) :
    y (Fin.last k) = y ⟨1, by omega⟩ := by
  let a := y ⟨1, by omega⟩; let c := y (Fin.last k); let yInit := Fin.init y
  have hyInit_pos : ∀ j : Fin k, 0 < yInit j := fun j ↦ hy j.castSucc
  have ha_pos : 0 < a := hy ⟨1, by omega⟩
  let lastInit : Fin k := ⟨k - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  have hyInit_last : yInit lastInit = a := htail lastInit (by dsimp [lastInit]; omega)
  obtain ⟨x, hx_mem, hx_deg⟩ := exists_mem_invariantParkingAssortments_parkingDegree_eq hy
  have hx := mem_invariantParkingAssortments.mp hx_mem
  let xs := x ∘ Tuple.sort x
  have hxs_inv := (isInvariantParkingAssortment_comp_equiv y x (Tuple.sort x)).mpr hx
  have hxs_mono := Tuple.monotone_sort x
  have hxs_deg : parkingDegree xs = k :=
    (parkingDegree_comp_equiv x (Tuple.sort x)).trans (hx_deg.trans hchar)
  have hxs_zero : xs 0 = 1 := by
    obtain ⟨i₀, hi₀⟩ :=
      exists_eq_one_of_isParkingAssortment (by omega) hy hxs_inv.isParkingAssortment
    have h1 := hxs_mono (Fin.zero_le i₀); have h2 := hxs_inv.isParkingAssortment.one_le 0
    change (x ∘ Tuple.sort x) 0 ≤ (x ∘ Tuple.sort x) i₀ at h1; rw [hi₀] at h1
    change (x ∘ Tuple.sort x) 0 = 1; omega
  have hxs_gt_one : ∀ i : Fin (k + 1), 1 ≤ i.1 → 1 < xs i := fun i hi ↦ by
    by_contra hle
    have hxi1 : xs i = 1 := by
      have h1 : 1 ≤ (x ∘ Tuple.sort x) i := hxs_inv.isParkingAssortment.one_le i
      change 1 ≤ xs i at h1; omega
    have hsub : (Finset.univ.filter fun j : Fin (k + 1) ↦ xs j ≠ 1) ⊆
        (Finset.univ.erase 0).erase i := fun j hj ↦
      Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp hj).2 (h ▸ hxi1),
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_filter.mp hj).2 (h ▸ hxs_zero),
          Finset.mem_univ _⟩⟩
    have hne0 : i ≠ 0 := Fin.ne_of_gt (Fin.lt_def.mpr hi)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
    rw [parkingDegree_def] at hxs_deg
    change (Finset.univ.filter fun j : Fin (k + 1) ↦ xs j ≠ 1).card = k at hxs_deg
    omega
  let wInit : Fin k → ℕ := Fin.init xs
  have hwInit_inv : IsInvariantParkingAssortment yInit wInit := by
    have hrem := isInvariantParkingAssortment_tupleRemove_of_max hy hxs_inv
      (k := Fin.last k) (fun i ↦ hxs_mono (Fin.le_last i))
    simpa [tupleRemove_last, wInit, yInit] using hrem
  let cycInit := rotateLeftPerm k (by omega)
  let wPerm : Fin k → ℕ := wInit ∘ cycInit
  have hwPerm_pa := isInvariantParkingAssortment_iff.mp hwInit_inv cycInit
  let mInit := ∑ j : Fin k, yInit j
  have hmInit_ge : 1 + a ≤ mInit := by
    have hsub := Finset.sum_le_sum_of_subset (f := yInit)
      (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin k)))
    rw [Finset.sum_pair (by simp [Fin.ext_iff])] at hsub
    have h1_eq : yInit ⟨1, by omega⟩ = a := htail ⟨1, by omega⟩ le_rfl
    have := hyInit_pos ⟨0, by omega⟩; omega
  obtain ⟨posInit, hrunInit, hleInit, _, hpairInit, hunionInit, _⟩ :=
    exists_parkedPositions_of_isParkingAssortment hyInit_pos hwPerm_pa
  have hwPerm_prefix : ∀ j : Fin k, j.1 < k - 1 → 1 < wPerm j := fun j hj ↦ by
    have hcyc_eq : cycInit j = ⟨j.1 + 1, by omega⟩ := rotateLeftPerm_of_lt (by omega) (by omega)
    change 1 < xs (cycInit j).castSucc; rw [hcyc_eq]; exact hxs_gt_one _ (by simp)
  have hposInit_last : posInit lastInit = 1 := by
    have h1_mem : 1 ∈ Finset.Icc 1 mInit := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [← hunionInit, Finset.mem_biUnion] at h1_mem; obtain ⟨j, _, hj⟩ := h1_mem
    have hj_last : j = lastInit := by
      by_contra hne
      have hj_lt : j.1 < k - 1 := Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt j.2)
        (fun h ↦ hne (Fin.ext (by dsimp [lastInit]; omega)))
      have h1 : 1 < (wInit ∘ cycInit) j := hwPerm_prefix j hj_lt
      have h2 : (wInit ∘ cycInit) j ≤ posInit j := hleInit j
      have := (Finset.mem_Icc.mp hj).1; omega
    subst hj_last
    have h1 := hwPerm_pa.one_le lastInit
    have h2 : (wInit ∘ cycInit) lastInit ≤ posInit lastInit := hleInit lastInit
    have := (Finset.mem_Icc.mp hj).1; omega
  have hrunInit_prefix : parkingRun mInit yInit wPerm (k - 1) =
      some (Finset.Icc (1 + a) mInit) := by
    have hrun_prev := hrunInit (k - 1) (Nat.sub_le k 1)
    have hlv : lastInit.1 = k - 1 := rfl
    have hfilt_prev : (Finset.univ.filter fun i : Fin k ↦ i.1 < k - 1) =
        Finset.univ.erase lastInit := by
      ext j; have hj_k : j.1 < k := j.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.ext_iff, hlv, and_true]; omega
    rw [hfilt_prev] at hrun_prev; rw [hrun_prev, Option.some.injEq]
    have hlast_interval :
        Finset.Icc (posInit lastInit) (posInit lastInit + yInit lastInit - 1) = Finset.Icc 1 a := by
      rw [hposInit_last, hyInit_last]; congr 1; omega
    ext p; simp only [Finset.mem_Icc]
    constructor
    · intro hp; rw [Finset.mem_biUnion] at hp; obtain ⟨j, hj, hpj⟩ := hp
      have hdisj : Disjoint (Finset.Icc (posInit j) (posInit j + yInit j - 1))
          (Finset.Icc (posInit lastInit) (posInit lastInit + yInit lastInit - 1)) :=
        hpairInit (Finset.mem_erase.mp hj).1
      rw [hlast_interval] at hdisj
      have hnot_in_1a : p ∉ Finset.Icc 1 a := Finset.disjoint_left.mp hdisj hpj
      have hp_all : p ∈ Finset.Icc 1 mInit :=
        hunionInit ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hpj⟩
      simp only [Finset.mem_Icc] at hp_all hnot_in_1a; omega
    · rintro ⟨hp1, hp2⟩
      have hp_all : p ∈ Finset.Icc 1 mInit := Finset.mem_Icc.mpr ⟨by omega, hp2⟩
      rw [← hunionInit, Finset.mem_biUnion] at hp_all; obtain ⟨j, _, hpj⟩ := hp_all
      have hj_ne : j ≠ lastInit := by
        rintro rfl; rw [hlast_interval, Finset.mem_Icc] at hpj; omega
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ _⟩, hpj⟩
  let cycFull := rotateLeftPerm (k + 1) (by omega)
  let xPerm : Fin (k + 1) → ℕ := xs ∘ cycFull
  have hxPerm_pa := isInvariantParkingAssortment_iff.mp hxs_inv cycFull
  let m := ∑ j : Fin (k + 1), y j
  have hm_eq : m = mInit + c := by
    rw [show m = ∑ j : Fin (k + 1), y j from rfl, Fin.sum_univ_castSucc]; rfl
  have hsim : ∀ r ≤ k - 1, ∀ s,
      parkingRun mInit yInit wPerm r = some s → parkingRun m y xPerm r = some s := by
    intro r hr s hs; induction r generalizing s with
    | zero => simpa using hs
    | succ r ihr =>
      have hr_lt : r < k - 1 := Nat.lt_of_succ_le hr
      have hr_lt_k : r < k := lt_of_lt_of_le hr_lt (Nat.sub_le k 1)
      rw [parkingRun_succ_of_lt mInit yInit wPerm hr_lt_k] at hs
      cases hprev : parkingRun mInit yInit wPerm r with
      | none => simp [hprev] at hs
      | some s₀ =>
        rw [hprev] at hs
        have hy_eq : y ⟨r, lt_of_lt_of_le hr_lt_k (Nat.le_succ k)⟩ = yInit ⟨r, hr_lt_k⟩ := rfl
        have hx_eq : xPerm ⟨r, lt_of_lt_of_le hr_lt_k (Nat.le_succ k)⟩ = wPerm ⟨r, hr_lt_k⟩ := by
          simp only [xPerm, wPerm, wInit, Function.comp_apply, Fin.init]
          rw [rotateLeftPerm_of_lt (by omega) (by dsimp; omega),
            rotateLeftPerm_of_lt (by omega) (by dsimp; omega)]; rfl
        rw [parkingRun_succ_of_lt m y xPerm (lt_of_lt_of_le hr_lt_k (Nat.le_succ k)),
          ihr (Nat.le_of_succ_le hr) s₀ hprev, hy_eq, hx_eq]
        exact parkingStep_eq_some_of_le (by omega) hs
  have hrunFull_prefix : parkingRun m y xPerm (k - 1) = some (Finset.Icc (1 + a) mInit) :=
    hsim (k - 1) le_rfl _ hrunInit_prefix
  have hout := hxPerm_pa.parkingOutcome_eq_some hy; rw [parkingOutcome_def] at hout
  let jk₁ : Fin (k + 1) := ⟨k - 1, by omega⟩; let jk : Fin (k + 1) := ⟨k, by omega⟩
  have hy_jk₁ : y jk₁ = a := by
    have hcast : lastInit.castSucc = jk₁ := Fin.ext (by simp [lastInit, jk₁])
    rw [← hcast]; exact htail lastInit (by dsimp [lastInit]; omega)
  have hx_jk₁ : 1 < xPerm jk₁ := by
    have hcyc : cycFull jk₁ = Fin.last k :=
      (rotateLeftPerm_of_lt (n := k + 1) (by omega) (j := jk₁) (by dsimp [jk₁]; omega)).trans
        (Fin.ext (by dsimp [jk₁]; omega))
    simp only [xPerm, Function.comp_apply, hcyc]; exact hxs_gt_one (Fin.last k) (by simp; omega)
  have hy_jk : y jk = c := by have : jk = Fin.last k := Fin.ext rfl; rw [this]
  have hx_jk : xPerm jk = 1 := by
    have hcyc : cycFull jk = 0 := by
      simpa [jk, cycFull] using rotateLeftPerm_last (n := k + 1) (by omega)
    simp only [xPerm, Function.comp_apply, hcyc]; exact hxs_zero
  obtain ⟨s_k, hs_k, _⟩ := exists_parkingRun_eq_some_of_le (Nat.le_succ k) hout
  have hs_k_step : parkingStep m a (xPerm jk₁) (some (Finset.Icc (1 + a) mInit)) = some s_k := by
    have hs_k' : parkingRun m y xPerm ((k - 1) + 1) = some s_k := by
      rwa [show (k - 1) + 1 = k by omega]
    rw [parkingRun_succ_of_lt m y xPerm (by omega), hrunFull_prefix] at hs_k'
    change parkingStep m (y jk₁) (xPerm jk₁) (some (Finset.Icc (1 + a) mInit)) = some s_k at hs_k'
    rwa [hy_jk₁] at hs_k'
  obtain ⟨p1, _, hp1_ub, hp1_disj, _, rfl⟩ := (parkingStep_eq_some_iff ha_pos).mp hs_k_step
  have hp1_gt_mInit : mInit + 1 ≤ p1 := by
    by_contra hlt; have hp1_le : p1 ≤ mInit := by omega
    rcases le_or_gt p1 a with hpa | hpa
    · exact Finset.disjoint_left.mp hp1_disj
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨le_rfl, hmInit_ge⟩)
    · exact Finset.disjoint_left.mp hp1_disj
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, hp1_le⟩)
  have ha_le_c : a ≤ c := by omega
  by_contra hne_ac
  have hstep_last :
      parkingStep m c 1 (some (Finset.Icc (1 + a) mInit ∪ Finset.Icc p1 (p1 + a - 1))) =
        some (Finset.Icc 1 m) := by
    rw [parkingRun_succ_of_lt m y xPerm (Nat.lt_succ_self k)] at hout
    have hprev_eq : parkingRun m y xPerm k =
        some (Finset.Icc (1 + a) mInit ∪ Finset.Icc p1 (p1 + a - 1)) := by
      calc parkingRun m y xPerm k = parkingRun m y xPerm ((k - 1) + 1) := by congr 1; omega
        _ = parkingStep m (y jk₁) (xPerm jk₁) (parkingRun m y xPerm (k - 1)) :=
            parkingRun_succ_of_lt m y xPerm (by omega)
        _ = some (Finset.Icc (1 + a) mInit ∪ Finset.Icc p1 (p1 + a - 1)) := by
            rw [hrunFull_prefix, hy_jk₁]; exact hs_k_step
    rw [hprev_eq] at hout; change parkingStep m (y jk) (xPerm jk) _ = _ at hout
    rwa [hy_jk, hx_jk] at hout
  obtain ⟨p2, _, hp2_ub, hp2_disj, _, _⟩ :=
    (parkingStep_eq_some_iff (hy (Fin.last k))).mp hstep_last
  have hp2_gt_mInit : mInit + 1 ≤ p2 := by
    by_contra hlt; have hp2_le : p2 ≤ mInit := by omega
    rcases le_or_gt p2 a with hpa | hpa
    · exact Finset.disjoint_left.mp hp2_disj
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨le_rfl, hmInit_ge⟩))
    · exact Finset.disjoint_left.mp hp2_disj
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, hp2_le⟩))
  have hdisj_12 := (Finset.disjoint_union_right.mp hp2_disj).2.symm
  have hsub_tail : Finset.Icc p1 (p1 + a - 1) ∪ Finset.Icc p2 (p2 + c - 1) ⊆
      Finset.Icc (mInit + 1) (mInit + c) := by
    refine Finset.union_subset ?_ ?_ <;> intro z hz <;> simp only [Finset.mem_Icc] at hz ⊢ <;> omega
  have hcard_le := Finset.card_le_card hsub_tail
  rw [Finset.card_union_of_disjoint hdisj_12, Nat.card_Icc, Nat.card_Icc, Nat.card_Icc] at hcard_le
  omega

/-- Base case `n = 3` for maximal characteristic: if `y : Fin 3 → ℕ` has positive entries and
`parkingChar y = 2`, then `y 1 = y 2`. -/
theorem eq_of_parkingChar_three_eq_two {y : Fin 3 → ℕ} (hy : ∀ i, 0 < y i)
    (hchar : parkingChar y = 2) : y 1 = y 2 :=
  (eq_last_of_parkingChar_eq_pred le_rfl hy hchar
    fun j hj ↦ by fin_cases j <;> simp at hj ⊢).symm

/-- For `2 ≤ n` and positive car lengths `y : Fin n → ℕ`, if `parkingChar y = n - 1`, then all
car lengths after the first are equal (`y i = y j` for `0 < i.1` and `0 < j.1`). -/
theorem tail_eq_of_parkingChar_eq_pred {n : ℕ} {y : Fin n → ℕ} (hn : 2 ≤ n)
    (hy : ∀ i, 0 < y i) (hchar : parkingChar y = n - 1) {i j : Fin n}
    (hi : 0 < i.1) (hj : 0 < j.1) : y i = y j := by
  have hconst : ∀ (m : ℕ) (hm : 2 ≤ m), ∀ z : Fin m → ℕ, (∀ r, 0 < z r) →
      parkingChar z = m - 1 → ∀ r : Fin m, 1 ≤ r.1 → z r = z ⟨1, by omega⟩ := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base => intro z _ _ r hr; fin_cases r <;> simp at hr ⊢
    | succ m hm ih =>
      intro z hz hchar_z; let zInit := Fin.init z
      have hzInit_pos : ∀ r : Fin m, 0 < zInit r := fun r ↦ hz r.castSucc
      have hzInit_char : parkingChar zInit = m - 1 := by
        have hlo := parkingChar_sub_one_le_parkingChar_init hz
        have hhi := parkingChar_le_pred hzInit_pos
        have hcz : parkingChar z = m := by rw [hchar_z, Nat.add_sub_cancel]
        rw [hcz] at hlo; change m - 1 ≤ parkingChar zInit at hlo; omega
      have htail := ih zInit hzInit_pos hzInit_char
      have hlast : z (Fin.last m) = z ⟨1, by omega⟩ :=
        eq_last_of_parkingChar_eq_pred hm hz (by rw [hchar_z, Nat.add_sub_cancel])
          (fun r hr ↦ htail r hr)
      intro r hr; rcases eq_last_or_eq_castSucc r with rfl | ⟨r₀, rfl⟩
      · exact hlast
      · exact htail r₀ hr
  exact (hconst n hn y hy hchar i hi).trans (hconst n hn y hy hchar j hj).symm

/-- Maximal-characteristic characterization for `2 ≤ n`: `parkingChar y = n - 1` iff
`y 1 ≤ y 0` and all car lengths after the first are equal. -/
theorem parkingChar_eq_pred_iff {n : ℕ} {y : Fin n → ℕ} (hn : 2 ≤ n) (hy : ∀ i, 0 < y i) :
    parkingChar y = n - 1 ↔
      y ⟨1, by omega⟩ ≤ y ⟨0, by omega⟩ ∧ ∀ j : Fin n, 1 ≤ j.1 → y j = y ⟨1, by omega⟩ := by
  constructor
  · intro hchar
    have htail : ∀ j : Fin n, 1 ≤ j.1 → y j = y ⟨1, by omega⟩ := fun j hj ↦
      tail_eq_of_parkingChar_eq_pred hn hy hchar hj Nat.one_pos
    have hy_eq : y = almostConstant n (y ⟨0, by omega⟩) (y ⟨1, by omega⟩) := by
      ext j; rw [almostConstant_apply]; split_ifs with hj0
      · congr 1; exact Fin.ext hj0
      · exact htail j (Nat.pos_of_ne_zero hj0)
    refine ⟨?_, htail⟩; by_contra hlt; push Not at hlt
    have := parkingChar_almostConstant_eq_zero_of_lt hn (hy ⟨0, by omega⟩) hlt
    rw [← hy_eq] at this; omega
  · rintro ⟨hle, htail⟩
    let b := y ⟨0, by omega⟩; let a := y ⟨1, by omega⟩
    have hb : 0 < b := hy ⟨0, by omega⟩; have ha : 0 < a := hy ⟨1, by omega⟩
    have hy_eq : y = almostConstant n b a := by
      ext j; rw [almostConstant_apply]; split_ifs with hj0
      · congr 1; exact Fin.ext hj0
      · exact htail j (Nat.pos_of_ne_zero hj0)
    have hle_pred := parkingChar_le_pred hy
    suffices hge : n - 1 ≤ parkingChar y from le_antisymm hle_pred hge
    have hdeg_erase : ∀ w : Fin n → ℕ, (∀ i : Fin n, w i = 1 ↔ i.1 = 0) →
        parkingDegree w = n - 1 := fun w hw ↦ by
      rw [parkingDegree_def]
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ w i ≠ 1) =
          Finset.univ.erase ⟨0, by omega⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          Fin.ext_iff, ne_eq, hw, and_true]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
    by_cases hreg : a ∣ b ∨ (n - 1) * a < b
    · let w : Fin n → ℕ := fun i ↦ 1 + i.1 * a
      have hw_sort : w ∘ Tuple.sort w = w :=
        ((Tuple.comp_sort_eq_comp_iff_monotone (σ := Equiv.refl _)).mpr
          (fun i j hij ↦ Nat.add_le_add_left (Nat.mul_le_mul_right a hij) 1)).symm
      have hw_mem : ∀ i : Fin n, (w ∘ Tuple.sort w) i ∈
          (Finset.Icc 1 (i.1 + 1)).image (fun k ↦ 1 + (k - 1) * a) := fun i ↦ by
        rw [hw_sort]
        exact Finset.mem_image.mpr ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simp [w]⟩
      have hw_inv : IsInvariantParkingAssortment y w := by
        rw [hy_eq]; rcases hreg with hdvd | hgt
        · exact (isInvariantParkingAssortment_almostConstant_iff_of_dvd hn hb ha hdvd).mpr hw_mem
        · exact (isInvariantParkingAssortment_almostConstant_iff_of_gt hn hb ha hgt).mpr hw_mem
      have hdeg := hdeg_erase w fun i ↦ by
        simp only [w, Nat.add_eq_left, Nat.mul_eq_zero, ha.ne', or_false]
      exact hdeg ▸ parkingDegree_le_parkingChar hw_inv
    · push Not at hreg; obtain ⟨hndvd, _⟩ := hreg
      have hdiv_ge : 1 ≤ b / a := (Nat.le_div_iff_mul_le ha).mpr (by simpa using hle)
      let w : Fin n → ℕ := fun i ↦ 1 + min i.1 (b / a) * a
      have hw_sort : w ∘ Tuple.sort w = w :=
        ((Tuple.comp_sort_eq_comp_iff_monotone (σ := Equiv.refl _)).mpr
          (fun i j hij ↦ Nat.add_le_add_left (Nat.mul_le_mul_right a
            (min_le_min_right (b / a) hij)) 1)).symm
      have hw_inv : IsInvariantParkingAssortment y w := by
        rw [hy_eq, isInvariantParkingAssortment_almostConstant_iff_of_not_dvd_min
          hn hb ha hndvd, hw_sort]
        exact fun i ↦ Finset.mem_image.mpr
          ⟨min i.1 (b / a) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp [w]⟩
      have hdeg := hdeg_erase w fun i ↦ by
        simp only [w, Nat.add_eq_left, Nat.mul_eq_zero, ha.ne', or_false]
        constructor
        · intro h0; rcases le_or_gt i.1 (b / a) with h | h
          · simpa [min_eq_left h] using h0
          · rw [min_eq_right h.le] at h0; omega
        · intro h0; simp [h0]
      exact hdeg ▸ parkingDegree_le_parkingChar hw_inv

/-- Maximal-characteristic characterization for all positive lengths `0 < n`:
`parkingChar y = n - 1` iff every car length after the first is at most `y 0` and all car
lengths after the first are equal. -/
theorem parkingChar_eq_pred_iff_of_pos {n : ℕ} {y : Fin n → ℕ} (hn : 0 < n) (hy : ∀ i, 0 < y i) :
    parkingChar y = n - 1 ↔
      (∀ i : Fin n, 1 ≤ i.1 → y i ≤ y ⟨0, hn⟩) ∧
        ∀ i j : Fin n, 1 ≤ i.1 → 1 ≤ j.1 → y i = y j := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn2
  · obtain rfl : n = 1 := h1.symm
    constructor
    · intro _; refine ⟨fun i hi ↦ ?_, fun i _ hi _ ↦ ?_⟩ <;> exact absurd hi (by have := i.2; omega)
    · intro _; have := parkingChar_le_pred hy; omega
  · rw [parkingChar_eq_pred_iff hn2 hy]
    exact ⟨fun ⟨hle, htail⟩ ↦ ⟨fun i hi ↦ (htail i hi).symm ▸ hle,
        fun i j hi hj ↦ (htail i hi).trans (htail j hj).symm⟩,
      fun ⟨hle, htail⟩ ↦ ⟨hle ⟨1, by omega⟩ le_rfl, fun j hj ↦ htail j ⟨1, by omega⟩ hj le_rfl⟩⟩

end Papers.arxiv_2311_15699
