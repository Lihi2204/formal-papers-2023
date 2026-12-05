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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2307_13317.Center
public import Papers.arxiv_2307_13317.CenterOddPair

/-!
# Center of Generalized Pell Graphs $\Pi_{n,k}$ for Odd $k$ and Odd $n$

This module provides shared odd-$k$ center witness tools and establishes the odd-$k$, odd-$n$ case
of **Theorem 4.2** (`thm:center`, `main.tex:588-603`) from `arXiv:2307.13317v2`:
$C(\Pi_{n,k}) = \Psi_n((k - 1)/2, (k + 1)/2)$ and $|C(\Pi_{n,k})| = 2^{(n - 1)/2}$.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_13317

open SimpleGraph Finset

theorem isKPellList_of_forall_lt {k : ℕ} {l : List (Fin (k + 1))}
    (hlt : ∀ x ∈ l, x.val < k) : IsKPellList k l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [isKPellList_cons_of_lt (hlt a List.mem_cons_self)]
    exact ih fun x hx => hlt x (List.mem_cons_of_mem _ hx)

theorem list_split_at {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  have h1 := (List.take_append_drop i l).symm
  rwa [List.drop_eq_getElem_cons hi] at h1

theorem not_mem_center_of_mem_k_odd {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hko : Odd k)
    {t : KPellString n k} (hkmem : ∃ i : Fin n, (t.1 i).val = k) :
    t ∉ (kPellGraph n k).center := by
  have hk3 : 3 ≤ k := by rcases hko with ⟨r, rfl⟩; omega
  rcases hkmem with ⟨i, hi⟩
  have hpos := kkCount_pos_of_mem_k ((isKPellWord_iff t.1).mp t.2)
    (by rw [List.mem_ofFn]; exact ⟨i, Fin.ext hi⟩)
  obtain ⟨v, hv⟩ := exists_dist_ge_radius_odd hk hko t
  have : 1 ≤ kkCount k (List.ofFn t.1) * (k - 2) := Nat.mul_pos hpos (by omega)
  exact not_mem_center_of_exists_dist_gt hn hk ⟨v, by omega⟩

theorem maxDisjoint_append_of_ne {α : Type*} [DecidableEq α] {a x : α} (hxa : x ≠ a) :
    ∀ (l₁ l₂ : List α), maxDisjoint a (l₁ ++ x :: l₂) = maxDisjoint a l₁ + maxDisjoint a l₂
  | [], l₂ => by simp [maxDisjoint_cons_of_ne hxa]
  | [u], l₂ => by
    simp only [List.singleton_append, maxDisjoint_singleton, zero_add]
    rw [maxDisjoint_cons_cons]; simp [hxa, maxDisjoint_cons_of_ne hxa]
  | u :: v :: t, l₂ => by
    simp only [List.cons_append]
    rw [maxDisjoint_cons_cons, maxDisjoint_cons_cons]
    split_ifs
    · rw [maxDisjoint_append_of_ne hxa t l₂]; omega
    · exact maxDisjoint_append_of_ne hxa (v :: t) l₂

/-! ### 4. Shared Odd-$k$ Witness Tools (Case 2.1 and Case 2.2) -/

/-- Case 2.1 witness for odd `k` (both even and odd `n`): if `t` has no `k` and contains a letter
`x` outside `{(k-3)/2, (k-1)/2, (k+1)/2}`, then `t` is not in the center. -/
theorem not_mem_center_odd_of_bad_letter {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hko : Odd k) {t : KPellString n k}
    (hnok : ∀ i : Fin n, (t.1 i).val < k)
    (hbad : ∃ i : Fin n,
      (t.1 i).val + 2 ≤ (k - 1) / 2 ∨ (k + 1) / 2 + 1 ≤ (t.1 i).val) :
    t ∉ (kPellGraph n k).center := by
  have hk3 : 3 ≤ k := by rcases hko with ⟨r, rfl⟩; omega
  have h2a : 2 * ((k - 1) / 2) = k - 1 := by rcases hko with ⟨r, rfl⟩; omega
  have h2b : 2 * ((k + 1) / 2) = k + 1 := by rcases hko with ⟨r, rfl⟩; omega
  rcases hbad with ⟨i₀, hxbad⟩
  let l := List.ofFn t.1
  have hllen : l.length = n := List.length_ofFn
  have hsplit := list_split_at l (i := i₀.val) (by omega)
  let pref := l.take i₀.val
  let suff := l.drop (i₀.val + 1)
  let x := l[i₀.val]'(by omega)
  have hxval : x.val = (t.1 i₀).val := by simp [x, l]
  have hxlt : x.val < k := by rw [hxval]; exact hnok i₀
  let aF : Fin (k + 1) := ⟨(k - 1) / 2, by omega⟩
  have hxne : x ≠ aF := by
    intro h; have := congrArg Fin.val h; dsimp [aF] at this; omega
  have hpref_p : IsKPellList k pref := isKPellList_of_forall_lt fun z hz => by
    have := List.mem_of_mem_take hz
    rw [List.mem_ofFn] at this; rcases this with ⟨j, rfl⟩; exact hnok j
  have hsuff_p : IsKPellList k suff := isKPellList_of_forall_lt fun z hz => by
    have := List.mem_of_mem_drop hz
    rw [List.mem_ofFn] at this; rcases this with ⟨j, rfl⟩; exact hnok j
  let y : Fin (k + 1) := if x.val + 2 ≤ (k - 1) / 2 then ⟨k - 1, by omega⟩ else ⟨0, by omega⟩
  have hylt : y.val < k := by dsimp only [y]; split_ifs <;> dsimp only <;> omega
  let wlist := oddRadiusWitness k hk pref ++ y :: oddRadiusWitness k hk suff
  have hwlen : wlist.length = n := by
    simp only [wlist, List.length_append, List.length_cons,
      length_oddRadiusWitness hk hpref_p, length_oddRadiusWitness hk hsuff_p,
      pref, suff, List.length_take, List.length_drop, hllen]; omega
  have hwp : IsKPellList k wlist :=
    isKPellList_append (isKPellList_oddRadiusWitness hk hko hpref_p)
      ((isKPellList_cons_of_lt hylt _).mpr (isKPellList_oddRadiusWitness hk hko hsuff_p))
  let w := kPellStringOfList wlist hwlen hwp
  have hdist : (kPellGraph n k).dist t w =
      kPellListDist k pref (oddRadiusWitness k hk pref) +
      ((x.val - y.val) + (y.val - x.val)) +
      kPellListDist k suff (oddRadiusWitness k hk suff) := by
    rw [dist_kPellGraph_eq_kPellListDist hk, ofFn_kPellStringOfList]
    change kPellListDist k l wlist = _
    have hsp : l = pref ++ x :: suff := hsplit
    rw [hsp, kPellListDist_append hk hpref_p (isKPellList_oddRadiusWitness hk hko hpref_p)
      (length_oddRadiusWitness hk hpref_p).symm,
      kPellListDist_cons_lt_cons_lt hk hxlt hylt]
    omega
  have hstep : (k + 1) / 2 + 1 ≤ (x.val - y.val) + (y.val - x.val) := by
    dsimp only [y]; split_ifs <;> dsimp only <;> omega
  have h1 := kPellListDist_oddRadiusWitness hk hko hpref_p
  have h2 := kPellListDist_oddRadiusWitness hk hko hsuff_p
  have hcnt : l.count aF = pref.count aF + suff.count aF := by
    have hsp : l = pref ++ x :: suff := hsplit
    rw [hsp, List.count_append, List.count_cons_of_ne hxne]
  have hmd : maxDisjoint aF l = maxDisjoint aF pref + maxDisjoint aF suff := by
    have hsp : l = pref ++ x :: suff := hsplit
    rw [hsp]; exact maxDisjoint_append_of_ne hxne pref suff
  have hlen_sum : pref.length + suff.length + 1 = n := by
    simp only [pref, suff, List.length_take, List.length_drop, hllen]; omega
  have hbd := two_mul_count_le_length_add_two_mul_maxDisjoint aF l
  rw [hllen] at hbd
  have hmul : pref.length * ((k + 1) / 2) + suff.length * ((k + 1) / 2) + (k + 1) / 2 =
      n * ((k + 1) / 2) := by
    have : (pref.length + suff.length + 1) * ((k + 1) / 2) = n * ((k + 1) / 2) := by rw [hlen_sum]
    linarith
  have hgt : k * n / 2 < (kPellGraph n k).dist t w := by
    rcases hko with ⟨r, rfl⟩
    have hhalf : (2 * r + 1 + 1) / 2 = r + 1 := by omega
    have hnr : n * (r + 1) = n * r + n := by ring
    have hkn : (2 * r + 1) * n = 2 * (n * r) + n := by ring
    have hdiv : (2 * r + 1) * n / 2 = n * r + n / 2 := by rw [hkn]; omega
    rw [hhalf, hnr] at hmul; rw [hhalf] at h1 h2 hstep; rw [hdiv]
    dsimp only [aF] at hcnt hmd hbd; omega
  exact not_mem_center_of_exists_dist_gt hn hk ⟨w, hgt⟩


end Papers.arxiv_2307_13317
