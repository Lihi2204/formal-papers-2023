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

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2307_13317.Distance

/-!
# Radius and Diameter of Generalized Pell Graphs $\Pi_{n,k}$

This module establishes:
- **Proposition 4.1** (`prop:radius`, `main.tex:524-527`):
  $\mathrm{rad}(\Pi_{n,k}) = \lfloor kn / 2 \rfloor$ for all $n \ge 1$ and $k \ge 2$.
- **Proposition 4.3** (`prop:diameter`, `main.tex:859-862`):
  $\mathrm{diam}(\Pi_{n,k}) = nk - \lceil n / 2 \rceil$ for all $n \ge 1$ and $k \ge 2$.

All proofs use only standard Lean axioms (`arXiv:2307.13317v2`).
-/

public section

namespace Papers.arxiv_2307_13317

open SimpleGraph Finset

/-! ### 4. Radius Lower-Bound Witnesses and Proposition 4.1 (`prop:radius`) -/

/-- Antipodal-style lower-bound witness for even `k` (Case 1 of Proposition 4.1):
exchanges `i` and `i + k/2` for `i < k/2`, and replaces each `kk` with `00`. -/
def evenRadiusWitness (k : ℕ) (hk : 2 ≤ k) : List (Fin (k + 1)) → List (Fin (k + 1))
  | [] => []
  | a :: l =>
    if _ : a.val < k then
      let b : Fin (k + 1) :=
        if _ : a.val < k / 2 then ⟨a.val + k / 2, by omega⟩ else ⟨a.val - k / 2, by omega⟩
      b :: evenRadiusWitness k hk l
    else match l with
      | [] => []
      | _ :: l' => ⟨0, by omega⟩ :: ⟨0, by omega⟩ :: evenRadiusWitness k hk l'

@[simp] theorem evenRadiusWitness_nil {k : ℕ} (hk : 2 ≤ k) :
    evenRadiusWitness k hk [] = [] := by
  unfold evenRadiusWitness; rfl

theorem evenRadiusWitness_cons_of_lt {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1)} (ha : a.val < k)
    (l : List (Fin (k + 1))) :
    evenRadiusWitness k hk (a :: l) =
      (if _ : a.val < k / 2 then ⟨a.val + k / 2, by omega⟩ else ⟨a.val - k / 2, by omega⟩) ::
        evenRadiusWitness k hk l := by
  conv_lhs => unfold evenRadiusWitness
  simp [ha]

theorem evenRadiusWitness_cons_k_cons {k : ℕ} (hk : 2 ≤ k) (b : Fin (k + 1))
    (l : List (Fin (k + 1))) :
    evenRadiusWitness k hk (⟨k, Nat.lt_succ_self k⟩ :: b :: l) =
      ⟨0, by omega⟩ :: ⟨0, by omega⟩ :: evenRadiusWitness k hk l := by
  conv_lhs => unfold evenRadiusWitness
  simp

theorem length_evenRadiusWitness {k : ℕ} (hk : 2 ≤ k) {l : List (Fin (k + 1))}
    (hl : IsKPellList k l) : (evenRadiusWitness k hk l).length = l.length := by
  suffices ∀ n (l : List (Fin (k + 1))), l.length = n → IsKPellList k l →
      (evenRadiusWitness k hk l).length = l.length from this l.length l rfl hl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hl
    match l with
    | [] => simp
    | a :: t =>
      by_cases ha : a.val < k
      · rw [isKPellList_cons_of_lt ha] at hl
        rw [evenRadiusWitness_cons_of_lt hk ha, List.length_cons, List.length_cons,
          ih t.length (by simp at hn; omega) t rfl hl]
      · have hak : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a.isLt; dsimp only; omega)
        subst hak
        match t with
        | [] => exact (isKPellList_cons_k_nil k hl).elim
        | b :: t' =>
          rw [isKPellList_cons_k_cons] at hl
          rw [evenRadiusWitness_cons_k_cons, List.length_cons, List.length_cons,
            List.length_cons, List.length_cons,
            ih t'.length (by simp at hn; omega) t' rfl hl.2]

theorem isKPellList_evenRadiusWitness {k : ℕ} (hk : 2 ≤ k) {l : List (Fin (k + 1))}
    (hl : IsKPellList k l) : IsKPellList k (evenRadiusWitness k hk l) := by
  suffices ∀ n (l : List (Fin (k + 1))), l.length = n → IsKPellList k l →
      IsKPellList k (evenRadiusWitness k hk l) from this l.length l rfl hl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hl
    match l with
    | [] => simp
    | a :: t =>
      by_cases ha : a.val < k
      · rw [isKPellList_cons_of_lt ha] at hl
        rw [evenRadiusWitness_cons_of_lt hk ha]
        have hblt : (if _ : a.val < k / 2 then (⟨a.val + k / 2, by omega⟩ : Fin (k + 1))
            else ⟨a.val - k / 2, by omega⟩).val < k := by
          split_ifs <;> dsimp only <;> omega
        rw [isKPellList_cons_of_lt hblt]
        exact ih t.length (by simp at hn; omega) t rfl hl
      · have hak : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a.isLt; dsimp only; omega)
        subst hak
        match t with
        | [] => exact (isKPellList_cons_k_nil k hl).elim
        | b :: t' =>
          rw [isKPellList_cons_k_cons] at hl
          rw [evenRadiusWitness_cons_k_cons,
            isKPellList_cons_of_lt (by dsimp only; omega),
            isKPellList_cons_of_lt (by dsimp only; omega)]
          exact ih t'.length (by simp at hn; omega) t' rfl hl.2

/-- Exact distance from a generalized Pell list `l` to `evenRadiusWitness k hk l` for even `k`:
$d(l, l') = |l| \cdot (k / 2) + \ell \cdot (k - 1)$. -/
theorem kPellListDist_evenRadiusWitness {k : ℕ} (hk : 2 ≤ k) (hke : Even k)
    {l : List (Fin (k + 1))} (hl : IsKPellList k l) :
    kPellListDist k l (evenRadiusWitness k hk l) =
      l.length * (k / 2) + kkCount k l * (k - 1) := by
  have h2k : 2 * (k / 2) = k := by rcases hke with ⟨r, rfl⟩; omega
  suffices ∀ n (l : List (Fin (k + 1))), l.length = n → IsKPellList k l →
      kPellListDist k l (evenRadiusWitness k hk l) =
        l.length * (k / 2) + kkCount k l * (k - 1) from this l.length l rfl hl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hl
    match l with
    | [] => simp
    | a :: t =>
      by_cases ha : a.val < k
      · rw [isKPellList_cons_of_lt ha] at hl
        rw [evenRadiusWitness_cons_of_lt hk ha, kkCount_cons_of_lt ha, List.length_cons]
        have hblt : (if _ : a.val < k / 2 then (⟨a.val + k / 2, by omega⟩ : Fin (k + 1))
            else ⟨a.val - k / 2, by omega⟩).val < k := by
          split_ifs <;> dsimp only <;> omega
        rw [kPellListDist_cons_lt_cons_lt hk ha hblt,
          ih t.length (by simp at hn; omega) t rfl hl]
        have hstep :
            (a.val - (if _ : a.val < k / 2 then (⟨a.val + k / 2, by omega⟩ : Fin (k + 1))
              else ⟨a.val - k / 2, by omega⟩).val) +
            ((if _ : a.val < k / 2 then (⟨a.val + k / 2, by omega⟩ : Fin (k + 1))
              else ⟨a.val - k / 2, by omega⟩).val - a.val) = k / 2 := by
          split_ifs <;> dsimp only <;> omega
        rw [hstep]
        ring
      · have hak : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a.isLt; dsimp only; omega)
        subst hak
        match t with
        | [] => exact (isKPellList_cons_k_nil k hl).elim
        | b :: t' =>
          rw [isKPellList_cons_k_cons] at hl
          rw [evenRadiusWitness_cons_k_cons, kkCount_cons_k_cons,
            List.length_cons, List.length_cons,
            kPellListDist_cons_kk_cons_lt_lt hk b (by dsimp only; omega) (by dsimp only; omega),
            ih t'.length (by simp at hn; omega) t' rfl hl.2]
          dsimp only
          have h1 : 2 * k - 1 - 0 - 0 = 2 * (k / 2) + (k - 1) := by omega
          rw [h1]
          ring

/-- Antipodal-style lower-bound witness for odd `k` (Case 2 of Proposition 4.1):
exchanges `i` and `i + (k+1)/2` for `i < (k-1)/2`, replaces `kk` with `00`,
greedily replaces disjoint `((k-1)/2, (k-1)/2)` pairs with `kk`, and replaces remaining
`(k-1)/2` with `0`. -/
def oddRadiusWitness (k : ℕ) (hk : 2 ≤ k) : List (Fin (k + 1)) → List (Fin (k + 1))
  | [] => []
  | x :: l =>
    if _ : x.val < k then
      if _ : x.val < (k - 1) / 2 then
        ⟨x.val + (k + 1) / 2, by omega⟩ :: oddRadiusWitness k hk l
      else if x.val = (k - 1) / 2 then
        match l with
        | [] => [⟨0, by omega⟩]
        | y :: l' =>
          if y.val = (k - 1) / 2 then
            ⟨k, Nat.lt_succ_self k⟩ :: ⟨k, Nat.lt_succ_self k⟩ :: oddRadiusWitness k hk l'
          else
            ⟨0, by omega⟩ :: oddRadiusWitness k hk (y :: l')
      else
        ⟨x.val - (k + 1) / 2, by omega⟩ :: oddRadiusWitness k hk l
    else match l with
      | [] => []
      | _ :: l' => ⟨0, by omega⟩ :: ⟨0, by omega⟩ :: oddRadiusWitness k hk l'

@[simp] theorem oddRadiusWitness_nil {k : ℕ} (hk : 2 ≤ k) :
    oddRadiusWitness k hk [] = [] := by
  unfold oddRadiusWitness; rfl

theorem oddRadiusWitness_cons_lt_a {k : ℕ} (hk : 2 ≤ k) {x : Fin (k + 1)}
    (hx : x.val < (k - 1) / 2) (l : List (Fin (k + 1))) :
    oddRadiusWitness k hk (x :: l) =
      ⟨x.val + (k + 1) / 2, by omega⟩ :: oddRadiusWitness k hk l := by
  conv_lhs => unfold oddRadiusWitness
  have hx' : x.val < k := by omega
  simp [hx', hx]

theorem oddRadiusWitness_cons_gt_a {k : ℕ} (hk : 2 ≤ k) {x : Fin (k + 1)}
    (hx1 : (k - 1) / 2 < x.val) (hx2 : x.val < k) (l : List (Fin (k + 1))) :
    oddRadiusWitness k hk (x :: l) =
      ⟨x.val - (k + 1) / 2, by omega⟩ :: oddRadiusWitness k hk l := by
  conv_lhs => unfold oddRadiusWitness
  have h1 : ¬ x.val < (k - 1) / 2 := by omega
  have h2 : x.val ≠ (k - 1) / 2 := by omega
  simp [hx2, h1, h2]

theorem oddRadiusWitness_singleton_a {k : ℕ} (hk : 2 ≤ k) :
    oddRadiusWitness k hk [⟨(k - 1) / 2, by omega⟩] = [⟨0, by omega⟩] := by
  conv_lhs => unfold oddRadiusWitness
  have h1 : (k - 1) / 2 < k := by omega
  simp [h1]

theorem oddRadiusWitness_cons_a_a {k : ℕ} (hk : 2 ≤ k) (l : List (Fin (k + 1))) :
    oddRadiusWitness k hk (⟨(k - 1) / 2, by omega⟩ :: ⟨(k - 1) / 2, by omega⟩ :: l) =
      ⟨k, Nat.lt_succ_self k⟩ :: ⟨k, Nat.lt_succ_self k⟩ :: oddRadiusWitness k hk l := by
  conv_lhs => unfold oddRadiusWitness
  have h1 : (k - 1) / 2 < k := by omega
  simp [h1]

theorem oddRadiusWitness_cons_a_ne {k : ℕ} (hk : 2 ≤ k) {y : Fin (k + 1)}
    (hy : y.val ≠ (k - 1) / 2) (l : List (Fin (k + 1))) :
    oddRadiusWitness k hk (⟨(k - 1) / 2, by omega⟩ :: y :: l) =
      ⟨0, by omega⟩ :: oddRadiusWitness k hk (y :: l) := by
  conv_lhs => unfold oddRadiusWitness
  have h1 : (k - 1) / 2 < k := by omega
  simp [h1, hy]

theorem oddRadiusWitness_cons_k_cons {k : ℕ} (hk : 2 ≤ k) (y : Fin (k + 1))
    (l : List (Fin (k + 1))) :
    oddRadiusWitness k hk (⟨k, Nat.lt_succ_self k⟩ :: y :: l) =
      ⟨0, by omega⟩ :: ⟨0, by omega⟩ :: oddRadiusWitness k hk l := by
  conv_lhs => unfold oddRadiusWitness
  simp

theorem length_oddRadiusWitness {k : ℕ} (hk : 2 ≤ k) {l : List (Fin (k + 1))}
    (hl : IsKPellList k l) : (oddRadiusWitness k hk l).length = l.length := by
  suffices ∀ n (l : List (Fin (k + 1))), l.length = n → IsKPellList k l →
      (oddRadiusWitness k hk l).length = l.length from this l.length l rfl hl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hl
    match l with
    | [] => simp
    | x :: t =>
      by_cases hx : x.val < k
      · rw [isKPellList_cons_of_lt hx] at hl
        by_cases hlt : x.val < (k - 1) / 2
        · rw [oddRadiusWitness_cons_lt_a hk hlt, List.length_cons, List.length_cons,
            ih t.length (by simp at hn; omega) t rfl hl]
        · by_cases heq : x.val = (k - 1) / 2
          · have hxeqa : x = ⟨(k - 1) / 2, by omega⟩ := Fin.ext heq
            rw [hxeqa]
            cases t with
            | nil => rw [oddRadiusWitness_singleton_a]; rfl
            | cons y t' =>
              by_cases hy : y.val = (k - 1) / 2
              · have hyeqa : y = ⟨(k - 1) / 2, by omega⟩ := Fin.ext hy
                rw [hyeqa] at hl ⊢
                rw [isKPellList_cons_of_lt (by dsimp only; omega)] at hl
                rw [oddRadiusWitness_cons_a_a, List.length_cons, List.length_cons,
                  List.length_cons, List.length_cons,
                  ih t'.length (by simp at hn; omega) t' rfl hl]
              · rw [oddRadiusWitness_cons_a_ne hk hy, List.length_cons, List.length_cons,
                  ih (y :: t').length (by simp at hn ⊢; omega) (y :: t') rfl hl]
          · rw [oddRadiusWitness_cons_gt_a hk (by omega) hx, List.length_cons, List.length_cons,
              ih t.length (by simp at hn; omega) t rfl hl]
      · have hxk : x = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := x.isLt; dsimp only; omega)
        subst hxk
        cases t with
        | nil => exact (isKPellList_cons_k_nil k hl).elim
        | cons y t' =>
          rw [isKPellList_cons_k_cons] at hl
          rw [oddRadiusWitness_cons_k_cons, List.length_cons, List.length_cons,
            List.length_cons, List.length_cons,
            ih t'.length (by simp at hn; omega) t' rfl hl.2]

theorem isKPellList_oddRadiusWitness {k : ℕ} (hk : 2 ≤ k) (hko : Odd k)
    {l : List (Fin (k + 1))} (hl : IsKPellList k l) :
    IsKPellList k (oddRadiusWitness k hk l) := by
  have hk3 : 3 ≤ k := by rcases hko with ⟨r, rfl⟩; omega
  suffices ∀ n (l : List (Fin (k + 1))), l.length = n → IsKPellList k l →
      IsKPellList k (oddRadiusWitness k hk l) from this l.length l rfl hl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hl
    match l with
    | [] => simp
    | x :: t =>
      by_cases hx : x.val < k
      · rw [isKPellList_cons_of_lt hx] at hl
        by_cases hlt : x.val < (k - 1) / 2
        · rw [oddRadiusWitness_cons_lt_a hk hlt, isKPellList_cons_of_lt (by dsimp only; omega)]
          exact ih t.length (by simp at hn; omega) t rfl hl
        · by_cases heq : x.val = (k - 1) / 2
          · have hxeqa : x = ⟨(k - 1) / 2, by omega⟩ := Fin.ext heq
            rw [hxeqa]
            cases t with
            | nil =>
              rw [oddRadiusWitness_singleton_a, isKPellList_cons_of_lt (by dsimp only; omega)]
              simp
            | cons y t' =>
              by_cases hy : y.val = (k - 1) / 2
              · have hyeqa : y = ⟨(k - 1) / 2, by omega⟩ := Fin.ext hy
                rw [hyeqa] at hl ⊢
                rw [isKPellList_cons_of_lt (by dsimp only; omega)] at hl
                rw [oddRadiusWitness_cons_a_a, isKPellList_cons_k_cons]
                exact ⟨rfl, ih t'.length (by simp at hn; omega) t' rfl hl⟩
              · rw [oddRadiusWitness_cons_a_ne hk hy,
                  isKPellList_cons_of_lt (by dsimp only; omega)]
                exact ih (y :: t').length (by simp at hn ⊢; omega) (y :: t') rfl hl
          · rw [oddRadiusWitness_cons_gt_a hk (by omega) hx,
              isKPellList_cons_of_lt (by dsimp only; omega)]
            exact ih t.length (by simp at hn; omega) t rfl hl
      · have hxk : x = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := x.isLt; dsimp only; omega)
        subst hxk
        cases t with
        | nil => exact (isKPellList_cons_k_nil k hl).elim
        | cons y t' =>
          rw [isKPellList_cons_k_cons] at hl
          rw [oddRadiusWitness_cons_k_cons,
            isKPellList_cons_of_lt (by dsimp only; omega),
            isKPellList_cons_of_lt (by dsimp only; omega)]
          exact ih t'.length (by simp at hn; omega) t' rfl hl.2

/-- Exact distance identity for `oddRadiusWitness` (odd `k`):
$d(l, l') + |l|_a = |l| \cdot \frac{k+1}{2} + \ell(k - 2) + p$, where $a = (k-1)/2$. -/
theorem kPellListDist_oddRadiusWitness {k : ℕ} (hk : 2 ≤ k) (hko : Odd k)
    {l : List (Fin (k + 1))} (hl : IsKPellList k l) :
    kPellListDist k l (oddRadiusWitness k hk l) + l.count ⟨(k - 1) / 2, by omega⟩ =
      l.length * ((k + 1) / 2) + kkCount k l * (k - 2) +
        maxDisjoint ⟨(k - 1) / 2, by omega⟩ l := by
  have hk3 : 3 ≤ k := by rcases hko with ⟨r, rfl⟩; omega
  have h2a : 2 * ((k - 1) / 2) = k - 1 := by rcases hko with ⟨r, rfl⟩; omega
  have h2b : 2 * ((k + 1) / 2) = k + 1 := by rcases hko with ⟨r, rfl⟩; omega
  let aF : Fin (k + 1) := ⟨(k - 1) / 2, by omega⟩
  suffices ∀ n (l : List (Fin (k + 1))), l.length = n → IsKPellList k l →
      kPellListDist k l (oddRadiusWitness k hk l) + l.count aF =
        l.length * ((k + 1) / 2) + kkCount k l * (k - 2) + maxDisjoint aF l from
    this l.length l rfl hl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hl
    match l with
    | [] => simp
    | x :: t =>
      by_cases hx : x.val < k
      · rw [isKPellList_cons_of_lt hx] at hl
        rw [kkCount_cons_of_lt hx]
        by_cases hlt : x.val < (k - 1) / 2
        · have hxne : x ≠ aF := by
            intro h; have := congrArg Fin.val h; dsimp [aF] at this; omega
          rw [oddRadiusWitness_cons_lt_a hk hlt,
            kPellListDist_cons_lt_cons_lt hk hx (by dsimp only; omega),
            List.count_cons_of_ne hxne, maxDisjoint_cons_of_ne hxne, List.length_cons]
          have hih := ih t.length (by simp at hn; omega) t rfl hl
          have hstep : (x.val - (x.val + (k + 1) / 2)) + ((x.val + (k + 1) / 2) - x.val) =
              (k + 1) / 2 := by omega
          have hmul : (t.length + 1) * ((k + 1) / 2) =
              t.length * ((k + 1) / 2) + (k + 1) / 2 := by ring
          dsimp only at hstep ⊢
          omega
        · by_cases heq : x.val = (k - 1) / 2
          · have hxeqa : x = aF := Fin.ext heq
            rw [hxeqa]
            have haFlt : aF.val < k := by dsimp [aF]; omega
            match t with
            | [] =>
              rw [oddRadiusWitness_singleton_a,
                kPellListDist_cons_lt_cons_lt hk haFlt (by dsimp only; omega), kPellListDist_nil,
                List.count_singleton_self, List.length_singleton, kkCount_nil,
                maxDisjoint_singleton]
              dsimp only [aF]
              omega
            | y :: t' =>
              by_cases hy : y.val = (k - 1) / 2
              · have hyeqa : y = aF := Fin.ext hy
                rw [hyeqa] at hl ⊢
                rw [isKPellList_cons_of_lt haFlt] at hl
                rw [kkCount_cons_of_lt haFlt, oddRadiusWitness_cons_a_a,
                  kPellListDist_cons_lt_lt_cons_kk hk haFlt haFlt,
                  List.count_cons_self, List.count_cons_self,
                  maxDisjoint_cons_cons, List.length_cons, List.length_cons]
                simp only [and_self, ↓reduceIte]
                have hih := ih t'.length (by simp at hn; omega) t' rfl hl
                have hmul : (t'.length + 1 + 1) * ((k + 1) / 2) =
                    t'.length * ((k + 1) / 2) + 2 * ((k + 1) / 2) := by ring
                dsimp only [aF] at hih ⊢
                omega
              · have hyne : y ≠ aF := by
                  intro h; have := congrArg Fin.val h; dsimp [aF] at this; omega
                rw [oddRadiusWitness_cons_a_ne hk hy,
                  kPellListDist_cons_lt_cons_lt hk haFlt (by dsimp only; omega),
                  List.count_cons_self, maxDisjoint_cons_cons, List.length_cons]
                simp only [hyne, and_false, ↓reduceIte]
                have hih := ih (y :: t').length (by simp at hn ⊢; omega) (y :: t') rfl hl
                have hmul : ((y :: t').length + 1) * ((k + 1) / 2) =
                    (y :: t').length * ((k + 1) / 2) + (k + 1) / 2 := by ring
                dsimp only [aF] at hih ⊢
                omega
          · have hxne : x ≠ aF := by
              intro h; have := congrArg Fin.val h; dsimp [aF] at this; omega
            rw [oddRadiusWitness_cons_gt_a hk (by omega) hx,
              kPellListDist_cons_lt_cons_lt hk hx (by dsimp only; omega),
              List.count_cons_of_ne hxne, maxDisjoint_cons_of_ne hxne, List.length_cons]
            have hih := ih t.length (by simp at hn; omega) t rfl hl
            have hstep : (x.val - (x.val - (k + 1) / 2)) + ((x.val - (k + 1) / 2) - x.val) =
                (k + 1) / 2 := by omega
            have hmul : (t.length + 1) * ((k + 1) / 2) =
                t.length * ((k + 1) / 2) + (k + 1) / 2 := by ring
            dsimp only at hstep ⊢
            omega
      · have hxk : x = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := x.isLt; dsimp only; omega)
        subst hxk
        match t with
        | [] => exact (isKPellList_cons_k_nil k hl).elim
        | y :: t' =>
          rw [isKPellList_cons_k_cons] at hl
          have hyk : y = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hl.1
          subst hyk
          have hkne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ aF := by
            intro h; have := congrArg Fin.val h; dsimp [aF] at this; omega
          rw [kkCount_cons_k_cons, oddRadiusWitness_cons_k_cons,
            kPellListDist_cons_kk_cons_lt_lt hk _ (by dsimp only; omega) (by dsimp only; omega),
            List.count_cons_of_ne hkne, List.count_cons_of_ne hkne,
            maxDisjoint_cons_of_ne hkne, maxDisjoint_cons_of_ne hkne,
            List.length_cons, List.length_cons]
          have hih := ih t'.length (by simp at hn; omega) t' rfl hl.2
          have hmul1 : (t'.length + 1 + 1) * ((k + 1) / 2) =
              t'.length * ((k + 1) / 2) + 2 * ((k + 1) / 2) := by ring
          have hmul2 : (1 + kkCount k t') * (k - 2) = kkCount k t' * (k - 2) + (k - 2) := by ring
          dsimp only at hih ⊢
          omega

/-- Lower-bound witness theorem for even `k`: every vertex `u` has a vertex `v` at distance at
least `k * n / 2 + kkCount k (List.ofFn u.1) * (k - 1)`. -/
theorem exists_dist_ge_radius_even {n k : ℕ} (hk : 2 ≤ k) (hke : Even k)
    (u : KPellString n k) :
    ∃ v : KPellString n k,
      k * n / 2 + kkCount k (List.ofFn u.1) * (k - 1) ≤ (kPellGraph n k).dist u v := by
  have hu := (isKPellWord_iff u.1).mp u.2
  let w := evenRadiusWitness k hk (List.ofFn u.1)
  have hlen : w.length = n := by rw [length_evenRadiusWitness hk hu, List.length_ofFn]
  have hp : IsKPellList k w := isKPellList_evenRadiusWitness hk hu
  refine ⟨kPellStringOfList w hlen hp, ?_⟩
  rw [dist_kPellGraph_eq_kPellListDist hk, ofFn_kPellStringOfList,
    kPellListDist_evenRadiusWitness hk hke hu, List.length_ofFn]
  have hkn : n * (k / 2) = k * n / 2 := by
    rcases hke with ⟨r, rfl⟩
    have h1 : (r + r) * n = 2 * (n * r) := by ring
    rw [h1, Nat.mul_div_right _ (by omega)]
    have h2 : (r + r) / 2 = r := by omega
    rw [h2]
  omega

/-- Lower-bound witness theorem for odd `k`: every vertex `u` has a vertex `v` at distance at
least `k * n / 2 + kkCount k (List.ofFn u.1) * (k - 2)`. -/
theorem exists_dist_ge_radius_odd {n k : ℕ} (hk : 2 ≤ k) (hko : Odd k)
    (u : KPellString n k) :
    ∃ v : KPellString n k,
      k * n / 2 + kkCount k (List.ofFn u.1) * (k - 2) ≤ (kPellGraph n k).dist u v := by
  have hu := (isKPellWord_iff u.1).mp u.2
  let w := oddRadiusWitness k hk (List.ofFn u.1)
  have hlen : w.length = n := by rw [length_oddRadiusWitness hk hu, List.length_ofFn]
  have hp : IsKPellList k w := isKPellList_oddRadiusWitness hk hko hu
  refine ⟨kPellStringOfList w hlen hp, ?_⟩
  rw [dist_kPellGraph_eq_kPellListDist hk, ofFn_kPellStringOfList]
  have hid : kPellListDist k (List.ofFn u.1) w +
      (List.ofFn u.1).count ⟨(k - 1) / 2, by omega⟩ =
      n * ((k + 1) / 2) + kkCount k (List.ofFn u.1) * (k - 2) +
        maxDisjoint ⟨(k - 1) / 2, by omega⟩ (List.ofFn u.1) := by
    have := kPellListDist_oddRadiusWitness hk hko hu
    rwa [List.length_ofFn] at this
  have hbd := two_mul_count_le_length_add_two_mul_maxDisjoint
    (⟨(k - 1) / 2, by omega⟩ : Fin (k + 1)) (List.ofFn u.1)
  rw [List.length_ofFn] at hbd
  rcases hko with ⟨r, rfl⟩
  have hhalf : (2 * r + 1 + 1) / 2 = r + 1 := by omega
  have hnr : n * (r + 1) = n * r + n := by ring
  rw [hhalf, hnr] at hid
  have hkn : (2 * r + 1) * n = 2 * (n * r) + n := by ring
  have hdiv : (2 * r + 1) * n / 2 = n * r + n / 2 := by rw [hkn]; omega
  rw [hdiv]
  omega

/-- The center witness `(k/2)^n` in $\Pi_{n,k}$ (for even `k ≥ 2`). -/
def halfKPellString (n k : ℕ) (hk : 2 ≤ k) : KPellString n k :=
  kPellStringOfList (List.replicate n ⟨k / 2, by omega⟩) (by simp) (by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, isKPellList_cons_of_lt (by dsimp only; omega)]
      exact ih)

/-- The center witness `((k - 1)/2)^n` in $\Pi_{n,k}$ (for odd `k ≥ 3`, valid for all `k ≥ 2`). -/
def halfSubOneKPellString (n k : ℕ) (hk : 2 ≤ k) : KPellString n k :=
  kPellStringOfList (List.replicate n ⟨(k - 1) / 2, by omega⟩) (by simp) (by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, isKPellList_cons_of_lt (by dsimp only; omega)]
      exact ih)

theorem eccent_half_kPellGraph {n k : ℕ} (hk : 2 ≤ k) (hke : Even k) :
    (kPellGraph n k).eccent (halfKPellString n k hk) = ((k * n) / 2 : ℕ) := by
  apply le_antisymm
  · rw [SimpleGraph.eccent_le_iff]
    intro v
    rw [edist_kPellGraph_eq_kPellListDist hk]
    exact_mod_cast (by
      have hv := (isKPellWord_iff v.1).mp v.2
      have hrep : List.ofFn (halfKPellString n k hk).1 = List.replicate n ⟨k / 2, by omega⟩ := by
        unfold halfKPellString; exact ofFn_kPellStringOfList _ _ _
      rw [hrep]
      have hle := kPellListDist_le_of_theta hk hke (t := List.replicate n ⟨k / 2, by omega⟩)
        (by simp) hv
        (by intro x hx; rw [List.mem_replicate] at hx; right; rw [hx.2])
        (by
          intro i hi ⟨h1, _⟩
          simp only [List.getElem_replicate] at h1
          omega)
      rw [List.length_replicate] at hle
      have hkn : n * (k / 2) = k * n / 2 := by
        rcases hke with ⟨r, rfl⟩
        have h1 : (r + r) * n = 2 * (n * r) := by ring
        rw [h1, Nat.mul_div_right _ (by omega)]
        have h2 : (r + r) / 2 = r := by omega
        rw [h2]
      omega : kPellListDist k (List.ofFn (halfKPellString n k hk).1) (List.ofFn v.1) ≤ k * n / 2)
  · obtain ⟨v, hv⟩ := exists_dist_ge_radius_even hk hke (halfKPellString n k hk)
    have h1 : ((k * n / 2 : ℕ) : ℕ∞) ≤ (kPellGraph n k).edist (halfKPellString n k hk) v := by
      rw [edist_kPellGraph_eq_kPellListDist hk, ← dist_kPellGraph_eq_kPellListDist hk]
      exact_mod_cast (Nat.le_trans (Nat.le_add_right _ _) hv)
    exact h1.trans SimpleGraph.edist_le_eccent

theorem eccent_half_sub_one_kPellGraph {n k : ℕ} (hk : 2 ≤ k) (hko : Odd k) :
    (kPellGraph n k).eccent (halfSubOneKPellString n k hk) = ((k * n) / 2 : ℕ) := by
  apply le_antisymm
  · rw [SimpleGraph.eccent_le_iff]
    intro v
    rw [edist_kPellGraph_eq_kPellListDist hk]
    exact_mod_cast (by
      have hv := (isKPellWord_iff v.1).mp v.2
      have hrep : List.ofFn (halfSubOneKPellString n k hk).1 =
          List.replicate n ⟨(k - 1) / 2, by omega⟩ := by
        unfold halfSubOneKPellString; exact ofFn_kPellStringOfList _ _ _
      rw [hrep]
      have hle := kPellListDist_le_of_mem_ab hk hko
        (t := List.replicate n ⟨(k - 1) / 2, by omega⟩) (by simp) hv
        (by intro x hx; rw [List.mem_replicate] at hx; left; rw [hx.2])
      rw [List.count_replicate_self, maxDisjoint_replicate] at hle
      have hne : (⟨(k - 1) / 2, by omega⟩ : Fin (k + 1)) ≠ ⟨(k + 1) / 2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this
        rcases hko with ⟨r, rfl⟩; omega
      have hc0 : (List.replicate n (⟨(k - 1) / 2, by omega⟩ : Fin (k + 1))).count
          ⟨(k + 1) / 2, by omega⟩ = 0 := by
        rw [List.count_replicate]
        simp [hne]
      rw [hc0, zero_mul, add_zero] at hle
      rcases hko with ⟨r, rfl⟩
      have ha : (2 * r + 1 - 1) / 2 = r := by omega
      have hkn : (2 * r + 1) * n = 2 * (n * r) + n := by ring
      have hdiv : (2 * r + 1) * n / 2 = n * r + n / 2 := by rw [hkn]; omega
      calc kPellListDist (2 * r + 1) (List.replicate n ⟨(2 * r + 1 - 1) / 2, by omega⟩)
            (List.ofFn v.1)
          ≤ n * ((2 * r + 1 - 1) / 2) + n / 2 := hle
        _ = (2 * r + 1) * n / 2 := by rw [ha, hdiv] :
        kPellListDist k (List.ofFn (halfSubOneKPellString n k hk).1) (List.ofFn v.1) ≤ k * n / 2)
  · obtain ⟨v, hv⟩ := exists_dist_ge_radius_odd hk hko (halfSubOneKPellString n k hk)
    have h1 : ((k * n / 2 : ℕ) : ℕ∞) ≤
        (kPellGraph n k).edist (halfSubOneKPellString n k hk) v := by
      rw [edist_kPellGraph_eq_kPellListDist hk, ← dist_kPellGraph_eq_kPellListDist hk]
      exact_mod_cast (Nat.le_trans (Nat.le_add_right _ _) hv)
    exact h1.trans SimpleGraph.edist_le_eccent

/-- **Proposition 4.1** (`prop:radius`, `main.tex:524-527`):
If $n \ge 1$ and $k \ge 2$, then $\mathrm{rad}(\Pi_{n,k}) = \lfloor kn / 2 \rfloor$. -/
theorem radius_kPellGraph {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (kPellGraph n k).radius = ((k * n) / 2 : ℕ) := by
  cases n with
  | zero => omega
  | succ m =>
    have hne : Nonempty (KPellString (m + 1) k) := ⟨zeroKPellString (m + 1) k (by omega)⟩
    rcases Nat.even_or_odd k with hke | hko
    · apply le_antisymm
      · rw [← eccent_half_kPellGraph (n := m + 1) hk hke]
        exact SimpleGraph.radius_le_eccent
      · obtain ⟨u, hu⟩ := SimpleGraph.exists_eccent_eq_radius (G := kPellGraph (m + 1) k)
        rw [← hu]
        obtain ⟨v, hv⟩ := exists_dist_ge_radius_even hk hke u
        have h1 : ((k * (m + 1) / 2 : ℕ) : ℕ∞) ≤ (kPellGraph (m + 1) k).edist u v := by
          rw [edist_kPellGraph_eq_kPellListDist hk, ← dist_kPellGraph_eq_kPellListDist hk]
          exact_mod_cast (Nat.le_trans (Nat.le_add_right _ _) hv)
        exact h1.trans SimpleGraph.edist_le_eccent
    · apply le_antisymm
      · rw [← eccent_half_sub_one_kPellGraph (n := m + 1) hk hko]
        exact SimpleGraph.radius_le_eccent
      · obtain ⟨u, hu⟩ := SimpleGraph.exists_eccent_eq_radius (G := kPellGraph (m + 1) k)
        rw [← hu]
        obtain ⟨v, hv⟩ := exists_dist_ge_radius_odd hk hko u
        have h1 : ((k * (m + 1) / 2 : ℕ) : ℕ∞) ≤ (kPellGraph (m + 1) k).edist u v := by
          rw [edist_kPellGraph_eq_kPellListDist hk, ← dist_kPellGraph_eq_kPellListDist hk]
          exact_mod_cast (Nat.le_trans (Nat.le_add_right _ _) hv)
        exact h1.trans SimpleGraph.edist_le_eccent

/-! ### 5. Diameter Upper/Lower Bounds and Proposition 4.3 (`prop:diameter`) -/

/-- Block-sequence invariant satisfied by `blockOf k l`: when the flag is `true`, the previous
block was `kkBlockHead k`, so the next block must be `singleBlock k (k - 1)`. -/
private def ValidBlockSeq (k : ℕ) : Bool → List (List Bool) → Prop
  | false, [] => True
  | true, [] => False
  | true, b :: bs => b = singleBlock k (k - 1) ∧ ValidBlockSeq k false bs
  | false, b :: bs =>
    (∃ a < k, b = singleBlock k a ∧ ValidBlockSeq k false bs) ∨
    (b = kkBlockHead k ∧ ValidBlockSeq k true bs)

private theorem validBlockSeq_blockOf {k : ℕ} {l : List (Fin (k + 1))} (hl : IsKPellList k l) :
    ValidBlockSeq k false (blockOf k l) := by
  suffices ∀ n (l : List (Fin (k + 1))), l.length = n → IsKPellList k l →
      ValidBlockSeq k false (blockOf k l) from this l.length l rfl hl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hl
    match l with
    | [] => simp [ValidBlockSeq]
    | a :: t =>
      by_cases ha : a.val < k
      · rw [isKPellList_cons_of_lt ha] at hl
        rw [blockOf_cons_of_lt ha]
        exact Or.inl ⟨a.val, ha, rfl, ih t.length (by simp at hn; omega) t rfl hl⟩
      · have hak : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := a.isLt; dsimp only; omega)
        subst hak
        match t with
        | [] => exact (isKPellList_cons_k_nil k hl).elim
        | b :: t' =>
          rw [isKPellList_cons_k_cons] at hl
          rw [blockOf_cons_k_cons]
          exact Or.inr ⟨rfl, rfl, ih t'.length (by simp at hn; omega) t' rfl hl.2⟩

private theorem blockListDist_le_diam_bound {k : ℕ} (hk : 2 ≤ k) :
    ∀ {bs₁ bs₂ : List (List Bool)} {p₁ p₂ : Bool},
      bs₁.length = bs₂.length → ValidBlockSeq k p₁ bs₁ → ValidBlockSeq k p₂ bs₂ →
      blockListDist bs₁ bs₂ ≤
        bs₁.length * (k - 1) +
          if p₁ || p₂ then (bs₁.length - 1) / 2 else bs₁.length / 2
  | [], [], false, false, _, _, _ => by simp
  | [], [], true, _, _, h1, _ => False.elim h1
  | [], [], _, true, _, _, h2 => False.elim h2
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen
  | b₁ :: t₁, b₂ :: t₂, p₁, p₂, hlen, h1, h2 => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [blockListDist_cons, List.length_cons]
    have hmul : (t₁.length + 1) * (k - 1) = t₁.length * (k - 1) + (k - 1) := by ring
    cases p₁ <;> cases p₂
    · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      rcases h1 with ⟨a₁, ha₁, rfl, ht₁⟩ | ⟨rfl, ht₁⟩
      · rcases h2 with ⟨a₂, ha₂, rfl, ht₂⟩ | ⟨rfl, ht₂⟩
        · have hih := blockListDist_le_diam_bound hk hlen ht₁ ht₂
          simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hih
          rw [listHammingDist_singleBlock_singleBlock hk ha₁ ha₂]
          omega
        · have hih := blockListDist_le_diam_bound hk hlen ht₁ ht₂
          simp only [Bool.false_or, ↓reduceIte] at hih
          have ht₂ne : t₂ ≠ [] := by intro h; subst h; exact ht₂
          have hpos : 1 ≤ t₁.length := by rw [hlen]; exact List.length_pos_of_ne_nil ht₂ne
          rw [listHammingDist_comm, listHammingDist_kkBlockHead_singleBlock hk ha₁]
          omega
      · rcases h2 with ⟨a₂, ha₂, rfl, ht₂⟩ | ⟨rfl, ht₂⟩
        · have hih := blockListDist_le_diam_bound hk hlen ht₁ ht₂
          simp only [Bool.true_or, ↓reduceIte] at hih
          have ht₁ne : t₁ ≠ [] := by intro h; subst h; exact ht₁
          have hpos : 1 ≤ t₁.length := List.length_pos_of_ne_nil ht₁ne
          rw [listHammingDist_kkBlockHead_singleBlock hk ha₂]
          omega
        · have hih := blockListDist_le_diam_bound hk hlen ht₁ ht₂
          simp only [Bool.true_or, ↓reduceIte] at hih
          rw [listHammingDist_self]
          omega
    · simp only [Bool.false_or, ↓reduceIte]
      rcases h2 with ⟨rfl, ht₂⟩
      rcases h1 with ⟨a₁, ha₁, rfl, ht₁⟩ | ⟨rfl, ht₁⟩
      · have hih := blockListDist_le_diam_bound hk hlen ht₁ ht₂
        simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hih
        rw [listHammingDist_singleBlock_singleBlock hk ha₁ (by omega)]
        omega
      · have hih := blockListDist_le_diam_bound hk hlen ht₁ ht₂
        simp only [Bool.true_or, ↓reduceIte] at hih
        rw [listHammingDist_kkBlockHead_singleBlock hk (by omega)]
        omega
    · simp only [Bool.true_or, ↓reduceIte]
      rcases h1 with ⟨rfl, ht₁⟩
      rcases h2 with ⟨a₂, ha₂, rfl, ht₂⟩ | ⟨rfl, ht₂⟩
      · have hih := blockListDist_le_diam_bound hk hlen ht₁ ht₂
        simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hih
        rw [listHammingDist_singleBlock_singleBlock hk (by omega) ha₂]
        omega
      · have hih := blockListDist_le_diam_bound hk hlen ht₁ ht₂
        simp only [Bool.false_or, ↓reduceIte] at hih
        rw [listHammingDist_comm, listHammingDist_kkBlockHead_singleBlock hk (by omega)]
        omega
    · simp only [Bool.true_or, ↓reduceIte]
      rcases h1 with ⟨rfl, ht₁⟩
      rcases h2 with ⟨rfl, ht₂⟩
      have hih := blockListDist_le_diam_bound hk hlen ht₁ ht₂
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hih
      rw [listHammingDist_self]
      omega

theorem kPellListDist_le_diam {k : ℕ} (hk : 2 ≤ k) {l₁ l₂ : List (Fin (k + 1))}
    (h₁ : IsKPellList k l₁) (h₂ : IsKPellList k l₂) (hlen : l₁.length = l₂.length) :
    kPellListDist k l₁ l₂ ≤ l₁.length * k - (l₁.length + 1) / 2 := by
  rw [kPellListDist_eq_blockListDist hk h₁ h₂ hlen]
  have hbd := blockListDist_le_diam_bound hk
    (by rw [length_blockOf h₁, length_blockOf h₂, hlen])
    (validBlockSeq_blockOf h₁) (validBlockSeq_blockOf h₂)
  simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, length_blockOf h₁] at hbd
  have hmul : l₁.length * (k - 1) + l₁.length = l₁.length * k := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
  omega

/-- Diameter lower-bound witness list: `k^n` if `n` is even, `k^(n-1)(k-1)` if `n` is odd. -/
private def diamWitnessList (k : ℕ) (hk : 2 ≤ k) : ℕ → List (Fin (k + 1))
  | 0 => []
  | 1 => [⟨k - 1, by omega⟩]
  | m + 2 => ⟨k, Nat.lt_succ_self k⟩ :: ⟨k, Nat.lt_succ_self k⟩ :: diamWitnessList k hk m

private theorem length_diamWitnessList {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (diamWitnessList k hk n).length = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      unfold diamWitnessList
      simp only [List.length_cons]
      rw [ih m (by omega)]

private theorem isKPellList_diamWitnessList {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    IsKPellList k (diamWitnessList k hk n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => unfold diamWitnessList; simp
    | 1 =>
      unfold diamWitnessList
      rw [isKPellList_cons_of_lt (by dsimp only; omega)]; simp
    | m + 2 =>
      unfold diamWitnessList
      rw [isKPellList_cons_k_cons]
      exact ⟨rfl, ih m (by omega)⟩

private theorem kPellListDist_zero_diamWitnessList {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    kPellListDist k (List.replicate n ⟨0, by omega⟩) (diamWitnessList k hk n) =
      n * k - (n + 1) / 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => unfold diamWitnessList; simp
    | 1 =>
      unfold diamWitnessList
      rw [List.replicate_one, kPellListDist_cons_lt_cons_lt hk (by dsimp only; omega)
        (by dsimp only; omega), kPellListDist_nil]
      dsimp only; omega
    | m + 2 =>
      unfold diamWitnessList
      rw [List.replicate_succ, List.replicate_succ,
        kPellListDist_cons_lt_lt_cons_kk hk (by dsimp only; omega) (by dsimp only; omega),
        ih m (by omega)]
      dsimp only
      have hmul : (m + 2) * k = m * k + 2 * k := by ring
      have hle : (m + 1) / 2 ≤ m * k := by
        have : m ≤ m * k := Nat.le_mul_of_pos_right m (by omega)
        omega
      omega

/-- **Proposition 4.3** (`prop:diameter`, `main.tex:859-862`, extended diameter):
If $n \ge 1$ and $k \ge 2$, then $\mathrm{ediam}(\Pi_{n,k}) = nk - \lceil n / 2 \rceil$. -/
theorem ediam_kPellGraph {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (kPellGraph n k).ediam = (n * k - (n + 1) / 2 : ℕ) := by
  cases n with
  | zero => omega
  | succ m =>
    apply le_antisymm
    · rw [SimpleGraph.ediam_le_iff]
      intro u v
      rw [edist_kPellGraph_eq_kPellListDist hk]
      exact_mod_cast (by
        have hbd := kPellListDist_le_diam hk ((isKPellWord_iff u.1).mp u.2)
          ((isKPellWord_iff v.1).mp v.2) (by simp)
        rwa [List.length_ofFn] at hbd)
    · let u : KPellString (m + 1) k := zeroKPellString (m + 1) k (by omega)
      let v : KPellString (m + 1) k :=
        kPellStringOfList (diamWitnessList k hk (m + 1)) (length_diamWitnessList hk (m + 1))
          (isKPellList_diamWitnessList hk (m + 1))
      have hdist : (kPellGraph (m + 1) k).edist u v = ((m + 1) * k - (m + 1 + 1) / 2 : ℕ) := by
        rw [edist_kPellGraph_eq_kPellListDist hk]
        have hu : List.ofFn u.1 = List.replicate (m + 1) ⟨0, by omega⟩ := by
          apply List.ext_getElem
          · simp
          · intro i hi₁ hi₂
            simp only [List.getElem_ofFn, List.getElem_replicate, zeroKPellString_val, u]
        rw [hu, ofFn_kPellStringOfList, kPellListDist_zero_diamWitnessList hk (m + 1)]
      rw [← hdist]
      exact SimpleGraph.edist_le_ediam

/-- **Proposition 4.3** (`prop:diameter`, `main.tex:859-862`):
If $n \ge 1$ and $k \ge 2$, then $\mathrm{diam}(\Pi_{n,k}) = nk - \lceil n / 2 \rceil$. -/
theorem diam_kPellGraph {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    (kPellGraph n k).diam = n * k - (n + 1) / 2 := by
  have hed := ediam_kPellGraph hn hk
  have hne : (kPellGraph n k).ediam ≠ ⊤ := by rw [hed]; exact ENat.natCast_ne_top _
  have hcast : ((kPellGraph n k).diam : ℕ∞) = (kPellGraph n k).ediam :=
    SimpleGraph.natCast_diam_eq_ediam_iff.mpr hne
  rw [hed] at hcast
  exact Nat.cast_injective hcast

end Papers.arxiv_2307_13317
