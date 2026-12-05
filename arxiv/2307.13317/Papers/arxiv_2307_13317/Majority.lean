module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesna Iršič, Sandi Klavžar, Elif Tan,
   "Generalized Pell graphs", arXiv:2307.13317 (v2), https://arxiv.org/abs/2307.13317. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13317.MajorityHelpers

/-!
# Coordinatewise Majority Closure for Generalized Pell Graphs $\Pi_{n,k}$

This module proves that the isometric hypercube image $\varphi'(\Pi_{n,k})$ is closed under
coordinatewise majority (`arXiv:2307.13317v2`, standard Lean axioms).
-/

public section

namespace Papers.arxiv_2307_13317

open SimpleGraph Finset

/-- Coordinatewise majority of three `phiPrimeList` images lies in the image of `phiPrimeList`. -/
theorem exists_phiPrimeList_eq_listMaj {k : ℕ} (hk : 2 ≤ k) :
    ∀ {n : ℕ} {l₁ l₂ l₃ : List (Fin (k + 1))},
      l₁.length = n → l₂.length = n → l₃.length = n →
      IsKPellList k l₁ → IsKPellList k l₂ → IsKPellList k l₃ →
      ∃ m : List (Fin (k + 1)), m.length = n ∧ IsKPellList k m ∧
        phiPrimeList k m = listMaj (phiPrimeList k l₁) (phiPrimeList k l₂) (phiPrimeList k l₃) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l₁ l₂ l₃ hn₁ hn₂ hn₃ h₁ h₂ h₃
    have hlen12 : (phiPrimeList k l₁).length = (phiPrimeList k l₂).length := by
      rw [length_phiPrimeList hk h₁, length_phiPrimeList hk h₂, hn₁, hn₂]
    have hlen23 : (phiPrimeList k l₂).length = (phiPrimeList k l₃).length := by
      rw [length_phiPrimeList hk h₂, length_phiPrimeList hk h₃, hn₂, hn₃]
    match l₁, l₂, l₃ with
    | [], [], [] =>
      exact ⟨[], by simp [hn₁.symm], by simp, by simp⟩
    | [], _ :: _, _ => simp at hn₁ hn₂; omega
    | _, [], _ :: _ => simp at hn₂ hn₃; omega
    | _ :: _, _, [] => simp at hn₁ hn₃; omega
    | a₁ :: t₁, a₂ :: t₂, a₃ :: t₃ =>
      by_cases ha₁ : a₁.val < k <;> by_cases ha₂ : a₂.val < k <;> by_cases ha₃ : a₃.val < k
      · rw [isKPellList_cons_of_lt ha₁] at h₁
        rw [isKPellList_cons_of_lt ha₂] at h₂
        rw [isKPellList_cons_of_lt ha₃] at h₃
        obtain ⟨m', hm'len, hm'p, hm'eq⟩ := ih t₁.length (by simp at hn₁; omega)
          rfl (by simp at hn₁ hn₂; omega) (by simp at hn₁ hn₃; omega) h₁ h₂ h₃
        let am : Fin (k + 1) := ⟨natMed3 a₁.val a₂.val a₃.val, by
          have := natMed3_lt ha₁ ha₂ ha₃; omega⟩
        refine ⟨am :: m', by simp [hm'len, hn₁.symm],
          (isKPellList_cons_of_lt (natMed3_lt ha₁ ha₂ ha₃) m').mpr hm'p, ?_⟩
        rw [phiPrimeList_cons_of_lt ha₁, phiPrimeList_cons_of_lt ha₂, phiPrimeList_cons_of_lt ha₃,
          phiPrimeList_cons_of_lt (natMed3_lt ha₁ ha₂ ha₃),
          listMaj_append (by simp) (by simp), listMaj_singleBlock ha₁ ha₂ ha₃, hm'eq]
      · have ha₃k : a₃ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a₃.isLt; dsimp only; omega)
        subst ha₃k
        match t₃ with
        | [] => exact (isKPellList_cons_k_nil k h₃).elim
        | c₃ :: t₃' =>
          rw [isKPellList_cons_of_lt ha₁] at h₁
          rw [isKPellList_cons_of_lt ha₂] at h₂
          rw [isKPellList_cons_k_cons] at h₃
          exact majStep_twoSingle_oneKK hk ih ha₁ ha₂ hn₁ hn₂ hn₃ h₁ h₂ h₃.2
      · have ha₂k : a₂ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a₂.isLt; dsimp only; omega)
        subst ha₂k
        match t₂ with
        | [] => exact (isKPellList_cons_k_nil k h₂).elim
        | c₂ :: t₂' =>
          rw [isKPellList_cons_of_lt ha₁] at h₁
          rw [isKPellList_cons_k_cons] at h₂
          rw [isKPellList_cons_of_lt ha₃] at h₃
          obtain ⟨m, hml, hmp, hmeq⟩ := majStep_twoSingle_oneKK hk ih ha₁ ha₃ hn₁ hn₃ hn₂ h₁ h₃ h₂.2
          exact ⟨m, hml, hmp, by rw [listMaj_comm_right _ _ _ hlen12 hlen23]; exact hmeq⟩
      · have ha₂k : a₂ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a₂.isLt; dsimp only; omega)
        have ha₃k : a₃ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a₃.isLt; dsimp only; omega)
        subst ha₂k; subst ha₃k
        match t₂, t₃ with
        | [], _ => exact (isKPellList_cons_k_nil k h₂).elim
        | _, [] => exact (isKPellList_cons_k_nil k h₃).elim
        | c₂ :: t₂', c₃ :: t₃' =>
          rw [isKPellList_cons_of_lt ha₁] at h₁
          rw [isKPellList_cons_k_cons] at h₂ h₃
          obtain ⟨m, hml, hmp, hmeq⟩ :=
            majStep_twoKK_oneSingle hk ih ha₁ hn₂ hn₃ hn₁ h₂.2 h₃.2 h₁
          refine ⟨m, hml, hmp, ?_⟩
          rw [listMaj_comm_left _ _ _ hlen12 hlen23,
            listMaj_comm_right _ _ _ hlen12.symm (hlen12.trans hlen23)]
          exact hmeq
      · have ha₁k : a₁ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a₁.isLt; dsimp only; omega)
        subst ha₁k
        match t₁ with
        | [] => exact (isKPellList_cons_k_nil k h₁).elim
        | c₁ :: t₁' =>
          rw [isKPellList_cons_k_cons] at h₁
          rw [isKPellList_cons_of_lt ha₂] at h₂
          rw [isKPellList_cons_of_lt ha₃] at h₃
          obtain ⟨m, hml, hmp, hmeq⟩ := majStep_twoSingle_oneKK hk ih ha₂ ha₃ hn₂ hn₃ hn₁ h₂ h₃ h₁.2
          refine ⟨m, hml, hmp, ?_⟩
          rw [listMaj_comm_left _ _ _ hlen12 hlen23,
            listMaj_comm_right _ _ _ hlen12.symm (hlen12.trans hlen23)]
          exact hmeq
      · have ha₁k : a₁ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a₁.isLt; dsimp only; omega)
        have ha₃k : a₃ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a₃.isLt; dsimp only; omega)
        subst ha₁k; subst ha₃k
        match t₁, t₃ with
        | [], _ => exact (isKPellList_cons_k_nil k h₁).elim
        | _, [] => exact (isKPellList_cons_k_nil k h₃).elim
        | c₁ :: t₁', c₃ :: t₃' =>
          rw [isKPellList_cons_k_cons] at h₁ h₃
          rw [isKPellList_cons_of_lt ha₂] at h₂
          obtain ⟨m, hml, hmp, hmeq⟩ :=
            majStep_twoKK_oneSingle hk ih ha₂ hn₁ hn₃ hn₂ h₁.2 h₃.2 h₂
          exact ⟨m, hml, hmp, by rw [listMaj_comm_right _ _ _ hlen12 hlen23]; exact hmeq⟩
      · have ha₁k : a₁ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a₁.isLt; dsimp only; omega)
        have ha₂k : a₂ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a₂.isLt; dsimp only; omega)
        subst ha₁k; subst ha₂k
        match t₁, t₂ with
        | [], _ => exact (isKPellList_cons_k_nil k h₁).elim
        | _, [] => exact (isKPellList_cons_k_nil k h₂).elim
        | c₁ :: t₁', c₂ :: t₂' =>
          rw [isKPellList_cons_k_cons] at h₁ h₂
          rw [isKPellList_cons_of_lt ha₃] at h₃
          exact majStep_twoKK_oneSingle hk ih ha₃ hn₁ hn₂ hn₃ h₁.2 h₂.2 h₃
      · have ha₁k : a₁ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a₁.isLt; dsimp only; omega)
        have ha₂k : a₂ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a₂.isLt; dsimp only; omega)
        have ha₃k : a₃ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a₃.isLt; dsimp only; omega)
        subst ha₁k; subst ha₂k; subst ha₃k
        match t₁, t₂, t₃ with
        | [], _, _ => exact (isKPellList_cons_k_nil k h₁).elim
        | _, [], _ => exact (isKPellList_cons_k_nil k h₂).elim
        | _, _, [] => exact (isKPellList_cons_k_nil k h₃).elim
        | c₁ :: t₁', c₂ :: t₂', c₃ :: t₃' =>
          rw [isKPellList_cons_k_cons] at h₁ h₂ h₃
          obtain ⟨m', hm'len, hm'p, hm'eq⟩ := ih t₁'.length (by simp at hn₁; omega)
            rfl (by simp at hn₁ hn₂; omega) (by simp at hn₁ hn₃; omega) h₁.2 h₂.2 h₃.2
          refine ⟨⟨k, Nat.lt_succ_self k⟩ :: ⟨k, Nat.lt_succ_self k⟩ :: m',
            by simp [hm'len, hn₁.symm], (isKPellList_cons_k_cons _ _).mpr ⟨rfl, hm'p⟩, ?_⟩
          have e1 := phiPrimeList_cons_k_cons c₁ t₁'
          have e2 := phiPrimeList_cons_k_cons c₂ t₂'
          have e3 := phiPrimeList_cons_k_cons c₃ t₃'
          rw [phiPrimeList_cons_k_cons, e1, e2, e3,
            listMaj_append (by simp) (by simp), listMaj_self_left (kkBlock k) _ rfl, hm'eq]

theorem exists_phiPrime_eq_maj {n k : ℕ} (hk : 2 ≤ k) (x y z : KPellString n k) :
    ∃ m : KPellString n k,
      phiPrime hk m = fun i => boolMaj (phiPrime hk x i) (phiPrime hk y i) (phiPrime hk z i) := by
  obtain ⟨ml, hmlen, hmp, hmeq⟩ := exists_phiPrimeList_eq_listMaj hk
    (List.length_ofFn (f := x.1)) (List.length_ofFn (f := y.1)) (List.length_ofFn (f := z.1))
    ((isKPellWord_iff x.1).mp x.2) ((isKPellWord_iff y.1).mp y.2) ((isKPellWord_iff z.1).mp z.2)
  let m : KPellString n k := ⟨fun i => ml[i.val]'(by omega), by
    rw [isKPellWord_iff]
    have hof : List.ofFn (fun i : Fin n => ml[i.val]'(by omega)) = ml := by
      apply List.ext_getElem
      · simp [hmlen]
      · intro i hi₁ hi₂; simp
    rw [hof]
    exact hmp⟩
  refine ⟨m, ?_⟩
  apply List.ofFn_injective
  rw [ofFn_phiPrime, ← listMaj_ofFn, ofFn_phiPrime, ofFn_phiPrime, ofFn_phiPrime]
  have hof : List.ofFn m.1 = ml := by
    apply List.ext_getElem
    · simp [hmlen]
    · intro i hi₁ hi₂; simp [m]
  rw [hof, hmeq]


end Papers.arxiv_2307_13317
