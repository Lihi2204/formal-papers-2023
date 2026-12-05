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

public import Papers.arxiv_2307_13317.Embedding

/-!
# Coordinatewise Majority Closure for Generalized Pell Graphs $\Pi_{n,k}$

This module proves coordinatewise majority closure of the isometric hypercube image
$\varphi'(\Pi_{n,k})$ and establishes **Proposition 5.7** (`prp:median`, `main.tex:998-1001`):
$\Pi_{n,k}$ is a median graph for all $n \ge 0$ and $k \ge 2$ (`arXiv:2307.13317v2`).
-/

public section

namespace Papers.arxiv_2307_13317

open SimpleGraph Finset

/-! ### 1. List-Level Coordinatewise Majority -/

/-- Coordinatewise majority of three Booleans. -/
def boolMaj (a b c : Bool) : Bool :=
  (a && b) || (b && c) || (c && a)

theorem boolMaj_def (a b c : Bool) :
    boolMaj a b c = ((a && b) || (b && c) || (c && a)) := by
  unfold boolMaj; rfl

/-- List-level coordinatewise majority of three equal-length Boolean lists. -/
def listMaj : List Bool → List Bool → List Bool → List Bool
  | a :: as, b :: bs, c :: cs => boolMaj a b c :: listMaj as bs cs
  | _, _, _ => []

@[simp] theorem listMaj_nil : listMaj [] [] [] = [] := by unfold listMaj; rfl

theorem listMaj_cons (a b c : Bool) (as bs cs : List Bool) :
    listMaj (a :: as) (b :: bs) (c :: cs) = boolMaj a b c :: listMaj as bs cs := by
  conv_lhs => unfold listMaj

theorem listMaj_append {l₁ l₂ l₃ r₁ r₂ r₃ : List Bool}
    (h12 : l₁.length = l₂.length) (h23 : l₂.length = l₃.length) :
    listMaj (l₁ ++ r₁) (l₂ ++ r₂) (l₃ ++ r₃) = listMaj l₁ l₂ l₃ ++ listMaj r₁ r₂ r₃ := by
  induction l₁ generalizing l₂ l₃ with
  | nil =>
    cases l₂ with
    | nil => cases l₃ with
      | nil => simp
      | cons _ _ => simp at h23
    | cons _ _ => simp at h12
  | cons a t ih =>
    cases l₂ with
    | nil => simp at h12
    | cons b s =>
      cases l₃ with
      | nil => simp at h23
      | cons c u =>
        simp only [List.length_cons, Nat.succ.injEq] at h12 h23
        rw [List.cons_append, List.cons_append, List.cons_append, listMaj_cons, listMaj_cons,
          List.cons_append, ih h12 h23]

theorem listMaj_ofFn {m : ℕ} (f g h : Fin m → Bool) :
    listMaj (List.ofFn f) (List.ofFn g) (List.ofFn h) =
      List.ofFn (fun i => boolMaj (f i) (g i) (h i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, listMaj_cons, ih]


/-! ### 6. Coordinatewise Majority Closure and Proposition 5.7 (`prp:median`) -/

/-- Median of three natural numbers. -/
def natMed3 (a b c : ℕ) : ℕ :=
  max (min a b) (min (max a b) c)

theorem natMed3_lt {a b c k : ℕ} (ha : a < k) (hb : b < k) (hc : c < k) :
    natMed3 a b c < k := by
  unfold natMed3; omega

private theorem boolMaj_comm_left (a b c : Bool) : boolMaj a b c = boolMaj b a c := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem boolMaj_comm_right (a b c : Bool) : boolMaj a b c = boolMaj a c b := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem length_listMaj {l₁ l₂ l₃ : List Bool}
    (h12 : l₁.length = l₂.length) (h23 : l₂.length = l₃.length) :
    (listMaj l₁ l₂ l₃).length = l₁.length := by
  induction l₁ generalizing l₂ l₃ with
  | nil => simp [listMaj]
  | cons a t ih =>
    match l₂, l₃ with
    | b :: s, c :: u =>
      simp only [List.length_cons, Nat.succ.injEq] at h12 h23
      rw [listMaj_cons, List.length_cons, List.length_cons, ih h12 h23]
    | [], _ => simp at h12
    | _ :: _, [] => simp at h23

private theorem getElem_listMaj {l₁ l₂ l₃ : List Bool}
    (h12 : l₁.length = l₂.length) (h23 : l₂.length = l₃.length)
    {i : ℕ} (hi : i < (listMaj l₁ l₂ l₃).length) :
    (listMaj l₁ l₂ l₃)[i]'hi =
      boolMaj (l₁[i]'(by rw [← length_listMaj h12 h23]; exact hi))
              (l₂[i]'(by rw [← h12, ← length_listMaj h12 h23]; exact hi))
              (l₃[i]'(by rw [← h23, ← h12, ← length_listMaj h12 h23]; exact hi)) := by
  induction l₁ generalizing l₂ l₃ i with
  | nil => simp [listMaj] at hi
  | cons a t ih =>
    match l₂, l₃ with
    | b :: s, c :: u =>
      simp only [List.length_cons, Nat.succ.injEq] at h12 h23
      cases i with
      | zero => simp [listMaj_cons]
      | succ j =>
        simp only [listMaj_cons, List.getElem_cons_succ]
        exact ih h12 h23 _
    | [], _ => simp at h12
    | _ :: _, [] => simp at h23

theorem listMaj_comm_left (l₁ l₂ l₃ : List Bool)
    (h12 : l₁.length = l₂.length) (h23 : l₂.length = l₃.length) :
    listMaj l₁ l₂ l₃ = listMaj l₂ l₁ l₃ := by
  apply List.ext_getElem
  · rw [length_listMaj h12 h23, length_listMaj h12.symm (h12.trans h23), h12]
  · intro i hi₁ hi₂
    rw [getElem_listMaj h12 h23 hi₁, getElem_listMaj h12.symm (h12.trans h23) hi₂,
      boolMaj_comm_left]

theorem listMaj_comm_right (l₁ l₂ l₃ : List Bool)
    (h12 : l₁.length = l₂.length) (h23 : l₂.length = l₃.length) :
    listMaj l₁ l₂ l₃ = listMaj l₁ l₃ l₂ := by
  apply List.ext_getElem
  · rw [length_listMaj h12 h23, length_listMaj (h12.trans h23) h23.symm]
  · intro i hi₁ hi₂
    rw [getElem_listMaj h12 h23 hi₁, getElem_listMaj (h12.trans h23) h23.symm hi₂,
      boolMaj_comm_right]

theorem listMaj_self_left (l₁ l₂ : List Bool) (h : l₁.length = l₂.length) :
    listMaj l₁ l₁ l₂ = l₁ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp [listMaj]
    | cons _ _ => simp at h
  | cons a t ih =>
    cases l₂ with
    | nil => simp at h
    | cons b s =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [listMaj_cons, ih s h]
      congr 1; cases a <;> cases b <;> rfl

theorem listMaj_singleBlock {k a b c : ℕ} (ha : a < k) (hb : b < k) (hc : c < k) :
    listMaj (singleBlock k a) (singleBlock k b) (singleBlock k c) =
      singleBlock k (natMed3 a b c) := by
  simp only [singleBlock_def]
  rw [listMaj_ofFn]
  congr 1; funext j
  by_cases he : j.val % 2 = 0
  · simp only [he, true_and, boolMaj]
    have hmed : k - 1 - natMed3 a b c =
        min (max (k - 1 - a) (k - 1 - b)) (max (min (k - 1 - a) (k - 1 - b)) (k - 1 - c)) := by
      unfold natMed3; omega
    rw [hmed]
    by_cases h1 : j.val / 2 < k - 1 - a <;>
      by_cases h2 : j.val / 2 < k - 1 - b <;>
      by_cases h3 : j.val / 2 < k - 1 - c <;>
      simp [h1, h2, h3]
  · simp [he, boolMaj]

theorem listMaj_singleBlock_singleBlock_kkHead {k a b : ℕ} (ha : a < k) (hb : b < k) :
    listMaj (singleBlock k a) (singleBlock k b) (kkBlockHead k) =
      singleBlock k (max a b) := by
  simp only [singleBlock_def, kkBlockHead_def]
  rw [listMaj_ofFn]
  congr 1; funext j
  by_cases hj1 : j.val = 1
  · simp [hj1, boolMaj]
  · by_cases he : j.val % 2 = 0
    · simp only [hj1, he, true_and, decide_false, boolMaj]
      by_cases h1 : j.val / 2 < k - 1 - a <;>
        by_cases h2 : j.val / 2 < k - 1 - b <;>
        simp [h1, h2] <;> omega
    · simp [hj1, he, boolMaj]

/-- Helper for `exists_phiPrimeList_eq_listMaj`: two lists starting with `< k`, third with `k, k`.
-/
theorem majStep_twoSingle_oneKK {k n : ℕ} (hk : 2 ≤ k)
    (ih : ∀ m < n, ∀ {l₁ l₂ l₃ : List (Fin (k + 1))},
      l₁.length = m → l₂.length = m → l₃.length = m →
      IsKPellList k l₁ → IsKPellList k l₂ → IsKPellList k l₃ →
      ∃ m', m'.length = m ∧ IsKPellList k m' ∧
        phiPrimeList k m' = listMaj (phiPrimeList k l₁) (phiPrimeList k l₂) (phiPrimeList k l₃))
    {a₁ a₂ c₃ : Fin (k + 1)} {t₁ t₂ t₃' : List (Fin (k + 1))}
    (ha₁ : a₁.val < k) (ha₂ : a₂.val < k)
    (hn₁ : (a₁ :: t₁).length = n) (hn₂ : (a₂ :: t₂).length = n)
    (hn₃ : (⟨k, Nat.lt_succ_self k⟩ :: c₃ :: t₃').length = n)
    (h₁ : IsKPellList k t₁) (h₂ : IsKPellList k t₂) (h₃ : IsKPellList k t₃') :
    ∃ m, m.length = n ∧ IsKPellList k m ∧
      phiPrimeList k m =
        listMaj (phiPrimeList k (a₁ :: t₁)) (phiPrimeList k (a₂ :: t₂))
          (phiPrimeList k (⟨k, Nat.lt_succ_self k⟩ :: c₃ :: t₃')) := by
  let l₃' : List (Fin (k + 1)) := ⟨k - 1, by omega⟩ :: t₃'
  have hl₃' : IsKPellList k l₃' := (isKPellList_cons_of_lt (by dsimp only; omega) t₃').mpr h₃
  obtain ⟨m', hm'len, hm'p, hm'eq⟩ := ih t₁.length (by simp at hn₁; omega)
    rfl (by simp at hn₁ hn₂; omega) (by simp [l₃'] at hn₁ hn₃ ⊢; omega) h₁ h₂ hl₃'
  let am : Fin (k + 1) := ⟨max a₁.val a₂.val, by omega⟩
  refine ⟨am :: m', by simp [hm'len, hn₁.symm],
    (isKPellList_cons_of_lt (by dsimp [am]; omega) m').mpr hm'p, ?_⟩
  rw [phiPrimeList_cons_of_lt ha₁, phiPrimeList_cons_of_lt ha₂, phiPrimeList_cons_k_cons,
    kkBlock_eq_append hk, List.append_assoc,
    phiPrimeList_cons_of_lt (by dsimp [am]; omega),
    listMaj_append (by simp) (by simp),
    listMaj_singleBlock_singleBlock_kkHead ha₁ ha₂, hm'eq]
  have hl3eq : phiPrimeList k l₃' = singleBlock k (k - 1) ++ phiPrimeList k t₃' :=
    phiPrimeList_cons_of_lt (a := ⟨k - 1, by omega⟩) (by dsimp only; omega) t₃'
  rw [hl3eq]

/-- Helper for `exists_phiPrimeList_eq_listMaj`: two lists starting with `k, k`, third with `< k`.
-/
theorem majStep_twoKK_oneSingle {k n : ℕ} (hk : 2 ≤ k)
    (ih : ∀ m < n, ∀ {l₁ l₂ l₃ : List (Fin (k + 1))},
      l₁.length = m → l₂.length = m → l₃.length = m →
      IsKPellList k l₁ → IsKPellList k l₂ → IsKPellList k l₃ →
      ∃ m', m'.length = m ∧ IsKPellList k m' ∧
        phiPrimeList k m' = listMaj (phiPrimeList k l₁) (phiPrimeList k l₂) (phiPrimeList k l₃))
    {c₁ c₂ a₃ : Fin (k + 1)} {t₁' t₂' t₃ : List (Fin (k + 1))}
    (ha₃ : a₃.val < k)
    (hn₁ : (⟨k, Nat.lt_succ_self k⟩ :: c₁ :: t₁').length = n)
    (hn₂ : (⟨k, Nat.lt_succ_self k⟩ :: c₂ :: t₂').length = n)
    (hn₃ : (a₃ :: t₃).length = n)
    (h₁ : IsKPellList k t₁') (h₂ : IsKPellList k t₂') (h₃ : IsKPellList k t₃) :
    ∃ m, m.length = n ∧ IsKPellList k m ∧
      phiPrimeList k m =
        listMaj (phiPrimeList k (⟨k, Nat.lt_succ_self k⟩ :: c₁ :: t₁'))
          (phiPrimeList k (⟨k, Nat.lt_succ_self k⟩ :: c₂ :: t₂'))
          (phiPrimeList k (a₃ :: t₃)) := by
  match t₃ with
  | [] => simp at hn₁ hn₃; omega
  | b₃ :: t₃' =>
    by_cases hb₃ : b₃.val < k
    · rw [isKPellList_cons_of_lt hb₃] at h₃
      obtain ⟨m', hm'len, hm'p, hm'eq⟩ := ih t₁'.length (by simp at hn₁; omega)
        rfl (by simp at hn₁ hn₂; omega) (by simp at hn₁ hn₃; omega) h₁ h₂ h₃
      refine ⟨⟨k, Nat.lt_succ_self k⟩ :: ⟨k, Nat.lt_succ_self k⟩ :: m',
        by simp [hm'len, hn₁.symm], (isKPellList_cons_k_cons _ _).mpr ⟨rfl, hm'p⟩, ?_⟩
      have h1 : phiPrimeList k (⟨k, Nat.lt_succ_self k⟩ :: c₁ :: t₁') =
          kkBlock k ++ phiPrimeList k t₁' := phiPrimeList_cons_k_cons c₁ t₁'
      have h2 : phiPrimeList k (⟨k, Nat.lt_succ_self k⟩ :: c₂ :: t₂') =
          kkBlock k ++ phiPrimeList k t₂' := phiPrimeList_cons_k_cons c₂ t₂'
      have h3 : phiPrimeList k (a₃ :: b₃ :: t₃') =
          (singleBlock k a₃.val ++ singleBlock k b₃.val) ++ phiPrimeList k t₃' := by
        rw [phiPrimeList_cons_of_lt ha₃, phiPrimeList_cons_of_lt hb₃, List.append_assoc]
      rw [phiPrimeList_cons_k_cons, h1, h2, h3,
        listMaj_append (by simp) (by simp; omega),
        listMaj_self_left (kkBlock k) _ (by simp; omega), hm'eq]
    · have hb₃k : b₃ = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := b₃.isLt; dsimp only; omega)
      subst hb₃k
      match t₃' with
      | [] => exact (isKPellList_cons_k_nil k h₃).elim
      | d₃ :: t₃'' =>
        rw [isKPellList_cons_k_cons] at h₃
        let l₃' : List (Fin (k + 1)) := ⟨k - 1, by omega⟩ :: t₃''
        have hl₃' : IsKPellList k l₃' :=
          (isKPellList_cons_of_lt (by dsimp only; omega) t₃'').mpr h₃.2
        obtain ⟨m', hm'len, hm'p, hm'eq⟩ := ih t₁'.length (by simp at hn₁; omega)
          rfl (by simp at hn₁ hn₂; omega) (by simp [l₃'] at hn₁ hn₃ ⊢; omega) h₁ h₂ hl₃'
        refine ⟨⟨k, Nat.lt_succ_self k⟩ :: ⟨k, Nat.lt_succ_self k⟩ :: m',
          by simp [hm'len, hn₁.symm], (isKPellList_cons_k_cons _ _).mpr ⟨rfl, hm'p⟩, ?_⟩
        have h1 : phiPrimeList k (⟨k, Nat.lt_succ_self k⟩ :: c₁ :: t₁') =
            kkBlock k ++ phiPrimeList k t₁' := phiPrimeList_cons_k_cons c₁ t₁'
        have h2 : phiPrimeList k (⟨k, Nat.lt_succ_self k⟩ :: c₂ :: t₂') =
            kkBlock k ++ phiPrimeList k t₂' := phiPrimeList_cons_k_cons c₂ t₂'
        have h3 : phiPrimeList k (a₃ :: ⟨k, Nat.lt_succ_self k⟩ :: d₃ :: t₃'') =
            (singleBlock k a₃.val ++ kkBlockHead k) ++ phiPrimeList k l₃' := by
          rw [phiPrimeList_cons_of_lt ha₃, phiPrimeList_cons_k_cons, kkBlock_eq_append hk,
            List.append_assoc, ← List.append_assoc (singleBlock k a₃.val) (kkBlockHead k),
            phiPrimeList_cons_of_lt (by dsimp only; omega)]
        rw [phiPrimeList_cons_k_cons, h1, h2, h3,
          listMaj_append (by simp) (by simp; omega),
          listMaj_self_left (kkBlock k) _ (by simp; omega), hm'eq]


end Papers.arxiv_2307_13317
