module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Philip B. Zhang,
   "Non-overlapping descents and ascents in stack-sortable permutations", arXiv:2310.17236,
   https://arxiv.org/abs/2310.17236. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17236.Statistics
public import PaperLib.Combinatorics.RecursiveTree.PlaneTreeEnumeration

/-!
# Bijections Between Full Binary Trees and Stack-Sortable Permutations Controlling `MND`

This module formalizes the block decompositions, permutation bijection $g$, and binary tree
bijections $h$ and $h^+$ connecting the left-edge segment half-sum statistic $X(T)$ on full binary
trees with the maximum number of non-overlapping descents $\mathrm{MND}$ on stack-sortable
permutations (`arXiv:2310.17236v1`), proved under standard Lean axioms:

1. **Right-to-left maxima and leftmost decreasing run block decompositions**:
   - `IsSSWord`: $0$-based $231$-avoiding permutation words on `List.range w.length`, linked to
     `ssPerm n` via `ssPermEquivSSWord`.
   - `ofRmaxBlocks` / `toRmaxBlocks` and `ofLdrBlocks`: canonical decompositions of $231$-avoiding
     words into lists of $231$-avoiding blocks with `wordRmax = Cs.length` and
     `wordLdr = Cs.length`, together with injectivity of `ofLdrBlocks` and the block formula
     `wordMnd (ofLdrBlocks Cs) = Cs.length / 2 + (Cs.map wordMnd).sum`.
   - `wordBijectionG`, `bijectionG`, and `ldr_rmax_equidistribution`: the bijection $g$ on
     $SS_n = S_n(231)$ sending `permRmax` to `permLdr` and establishing their equidistribution.
2. **Binary tree bijections $h$ and $h^+$ and fiber equivalence for $X(T)$ and $\mathrm{MND}$**:
   - `binaryTreeToSSWord` and `binaryTreeToSS`: the pre-order decreasing-label recursive bijection
     $h$ sending `BinaryTree.leftPathLength` to `permRmax`.
   - `binaryTreeToSSPlusWord` and `binaryTreeToSSPlus`: the recursive left-spine bijection $h^+$
     sending `BinaryTree.leftSegmentHalfSum` ($X(T)$) to `permMnd` ($\mathrm{MND}$).
   - `binaryTree_X_mnd_equiv` and `fullBinaryTree_X_mnd_equiv`: bijections between $n$-node planar
     binary trees (and $2n$-edge full binary ordered trees) with $X(T) = k$ and stack-sortable
     permutations in `ssPerm n` with `permMnd ω = k`, plus `figure1_benchmark`.

## Main declarations

- `Papers.«arxiv-2310.17236».IsSSWord`, `Papers.«arxiv-2310.17236».ssPermEquivSSWord`
- `Papers.«arxiv-2310.17236».ofRmaxBlocks`, `Papers.«arxiv-2310.17236».toRmaxBlocks`,
  `Papers.«arxiv-2310.17236».ofLdrBlocks`
- `Papers.«arxiv-2310.17236».wordBijectionG`, `Papers.«arxiv-2310.17236».bijectionG`,
  `Papers.«arxiv-2310.17236».ldr_rmax_equidistribution`
- `Papers.«arxiv-2310.17236».binaryTreeToSSWord`, `Papers.«arxiv-2310.17236».binaryTreeToSS`,
  `Papers.«arxiv-2310.17236».binaryTreeToSSPlusWord`,
  `Papers.«arxiv-2310.17236».binaryTreeToSSPlus`
- `Papers.«arxiv-2310.17236».binaryTree_X_mnd_equiv`,
  `Papers.«arxiv-2310.17236».fullBinaryTree_X_mnd_equiv`,
  `Papers.«arxiv-2310.17236».figure1_benchmark`

## Source correspondence

- `main.tex` (`\label{sec-binary-trees}`):
  - `\label{ldr-rmax-thm}`: `ofRmaxBlocks`, `ofLdrBlocks`, `wordBijectionG`, `bijectionG`,
    `ldr_rmax_equidistribution`.
  - `\label{thm-biary-trees-X-MND}` and `\label{example-thm-binary-fig}`: `binaryTreeToSSWord`,
    `binaryTreeToSSPlusWord`, `binaryTreeToSS`, `binaryTreeToSSPlus`, `binaryTree_X_mnd_equiv`,
    `fullBinaryTree_X_mnd_equiv`, `figure1_benchmark`.
-/

public section

namespace Papers.arxiv_2310_17236

open Equiv Finset

section StackSortableWords

private theorem two_step_list_rec {α : Type*} {P : List α → Prop} (h0 : P []) (h1 : ∀ a, P [a])
    (h2 : ∀ a b xs, P xs → P (b :: xs) → P (a :: b :: xs)) : ∀ w : List α, P w := by
  have hpair : ∀ w : List α, P w ∧ (∀ y, P (y :: w)) := fun w ↦ by
    induction w with
    | nil => exact ⟨h0, h1⟩
    | cons b xs ih => exact ⟨ih.2 b, fun a ↦ h2 a b xs ih.1 (ih.2 b)⟩
  exact fun w ↦ (hpair w).1

private theorem eq_of_perm_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ {u v : List α}, u.Perm v → u.Pairwise (· < ·) → v.Pairwise (· < ·) → u = v
  | [], _, hp, _, _ => hp.nil_eq
  | _ :: _, [], hp, _, _ => absurd hp.symm.nil_eq (by simp)
  | a :: u, b :: v, hp, hu, hv => by
    obtain ⟨hu1, hu2⟩ := List.pairwise_cons.mp hu
    obtain ⟨hv1, hv2⟩ := List.pairwise_cons.mp hv
    have hab : a = b := by
      rcases List.mem_cons.mp (hp.subset List.mem_cons_self) with rfl | hav
      · rfl
      · rcases List.mem_cons.mp (hp.symm.subset List.mem_cons_self) with rfl | hbu
        · rfl
        · exact absurd (lt_trans (hu1 b hbu) (hv1 a hav)) (lt_irrefl a)
    subst hab
    rw [eq_of_perm_of_pairwise_lt hp.cons_inv hu2 hv2]

private theorem stackSort_map_of_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) : ∀ w : List α, (w.map f).stackSort = w.stackSort.map f := by
  suffices h : ∀ n : ℕ, ∀ w : List α, w.length = n → (w.map f).stackSort = w.stackSort.map f from
    fun w ↦ h w.length w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hwlen
    by_cases hw : w = []
    · subst hw; simp
    · obtain ⟨L, m, R, hsplit⟩ := List.splitMax_ne_nil hw
      have heq : L ++ m :: R = w := List.splitMax_append_eq hsplit
      have hLlt : ∀ x ∈ L, x < m := fun x hx ↦ List.splitMax_left_lt hsplit hx
      have hRle : ∀ x ∈ R, x ≤ m := fun x hx ↦ List.splitMax_right_le hsplit hx
      have hLlen : L.length < n := hwlen ▸ List.splitMax_left_length_lt hsplit
      have hRlen : R.length < n := hwlen ▸ List.splitMax_right_length_lt hsplit
      have hmap : w.map f = L.map f ++ f m :: R.map f := by rw [← heq]; simp
      rw [hmap, List.stackSort_append_max_append (L.map f) (R.map f) (f m)
        (by intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hf (hLlt x hx))
        (by intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hf.monotone (hRle x hx)),
        List.stackSort_eq_of_splitMax hsplit, ih L.length hLlen L rfl, ih R.length hRlen R rfl]
      simp

private theorem wordLdr_map_of_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (w : List α) : wordLdr (w.map f) = wordLdr w := by
  induction w using two_step_list_rec with
  | h0 => simp
  | h1 _ => simp
  | h2 a b xs _ ih =>
    simp only [List.map_cons, wordLdr_cons_cons, hf.lt_iff_lt] at ih ⊢
    rw [ih]

private theorem wordMnd_map_of_strictMono {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) (w : List α) : wordMnd (w.map f) = wordMnd w := by
  induction w using two_step_list_rec with
  | h0 => simp
  | h1 _ => simp
  | h2 a b xs ih_xs ih_bxs =>
    simp only [List.map_cons, wordMnd_cons_cons, hf.lt_iff_lt]
    split_ifs with hba
    · rw [ih_xs]
    · simp only [List.map_cons] at ih_bxs; rw [ih_bxs]

private theorem wordRmax_append_left_lt {α : Type*} [LinearOrder α] {u v : List α} (hv : v ≠ [])
    (hlt : ∀ x ∈ u, ∀ y ∈ v, x < y) : wordRmax (u ++ v) = wordRmax v := by
  rw [wordRmax_def, wordRmax_def, List.reverse_append, List.map_append]
  refine wordLmin_append_gt (by simp [hv]) fun x hx y hy ↦ ?_
  rcases List.mem_map.mp hx with ⟨vx, hvx, rfl⟩
  rcases List.mem_map.mp hy with ⟨uy, huy, rfl⟩
  exact OrderDual.toDual_lt_toDual.mpr
    (hlt uy (List.mem_reverse.mp huy) vx (List.mem_reverse.mp hvx))

private theorem wordRmax_map_of_strictMono_of_avoids {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : StrictMono f) :
    ∀ {w : List α}, w.Nodup → w.stackSort.Pairwise (· < ·) → wordRmax (w.map f) = wordRmax w := by
  suffices h : ∀ n : ℕ, ∀ w : List α, w.length = n → w.Nodup → w.stackSort.Pairwise (· < ·) →
      wordRmax (w.map f) = wordRmax w from fun {w} hw hp ↦ h w.length w rfl hw hp
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hwlen hnodup hpw
    by_cases hw : w = []
    · subst hw; simp
    · obtain ⟨L, m, R, hsplit⟩ := List.splitMax_ne_nil hw
      have heq : L ++ m :: R = w := List.splitMax_append_eq hsplit
      have hpw_eq : (L.stackSort ++ R.stackSort ++ [m]).Pairwise (· < ·) := by
        rwa [← List.stackSort_eq_of_splitMax hsplit]
      obtain ⟨_, hRpw, hLR⟩ := (List.pairwise_lt_append_stackSort_iff hnodup hsplit).mp hpw_eq
      have hLlt : ∀ x ∈ L, x < m := fun x hx ↦ List.splitMax_left_lt hsplit hx
      have hRlt : ∀ x ∈ R, x < m := fun x hx ↦ List.splitMax_right_lt_of_nodup hnodup hsplit hx
      have hRnodup : R.Nodup := by
        rw [← heq, List.nodup_append] at hnodup
        exact (List.nodup_cons.mp hnodup.2.1).2
      have hRlen : R.length < n := hwlen ▸ List.splitMax_right_length_lt hsplit
      have hLmR : ∀ x ∈ L, ∀ y ∈ m :: R, x < y := fun x hx y hy ↦ by
        rcases List.mem_cons.mp hy with rfl | hyR
        · exact hLlt x hx
        · exact hLR x hx y hyR
      have hmap : w.map f = L.map f ++ (f m :: R.map f) := by rw [← heq]; simp
      rw [hmap, wordRmax_append_left_lt (by simp) (by
          intro x hx y hy
          rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
          rcases List.mem_cons.mp hy with rfl | hyR
          · exact hf (hLlt x0 hx0)
          · rcases List.mem_map.mp hyR with ⟨y0, hy0, rfl⟩
            exact hf (hLR x0 hx0 y0 hy0)),
        wordRmax_cons_max (by
          intro y hy; rcases List.mem_map.mp hy with ⟨y0, hy0, rfl⟩; exact hf (hRlt y0 hy0)),
        ← heq, wordRmax_append_left_lt (by simp) hLmR, wordRmax_cons_max hRlt,
        ih R.length hRlen R rfl hRnodup hRpw]

/-- A $0$-based word `w : List ℕ` is a stack-sortable ($231$-avoiding) permutation word if it is
a permutation of `List.range w.length` avoiding the pattern $231$. -/
def IsSSWord (w : List ℕ) : Prop :=
  w.Perm (List.range w.length) ∧
    ∀ (i j k : ℕ) (_ : i < j) (_ : j < k) (hk : k < w.length),
      ¬ (w[k] < w[i] ∧ w[i] < w[j])

/-- Definitional characterization of `IsSSWord`. -/
theorem isSSWord_def (w : List ℕ) :
    IsSSWord w ↔ w.Perm (List.range w.length) ∧
      ∀ (i j k : ℕ) (_ : i < j) (_ : j < k) (hk : k < w.length),
        ¬ (w[k] < w[i] ∧ w[i] < w[j]) := by
  unfold IsSSWord; rfl

/-- Stack-sorting characterization: `IsSSWord w` holds iff `w.stackSort = List.range w.length`. -/
theorem isSSWord_iff_stackSort (w : List ℕ) : IsSSWord w ↔ w.stackSort = List.range w.length := by
  rw [isSSWord_def]
  refine ⟨fun ⟨hperm, havoid⟩ ↦ ?_, fun hs ↦ ?_⟩
  · have hnodup : w.Nodup := hperm.nodup_iff.mpr List.nodup_range
    have hpw : w.stackSort.Pairwise (· < ·) := (List.pairwise_lt_stackSort_iff hnodup).mpr havoid
    exact eq_of_perm_of_pairwise_lt ((List.perm_stackSort w).trans hperm) hpw List.pairwise_lt_range
  · have hperm : w.Perm (List.range w.length) := hs ▸ (List.perm_stackSort w).symm
    have hnodup : w.Nodup := hperm.nodup_iff.mpr List.nodup_range
    exact ⟨hperm, (List.pairwise_lt_stackSort_iff hnodup).mp (hs ▸ List.pairwise_lt_range)⟩

/-- Decidability of `IsSSWord` via `List.stackSort`. -/
instance instDecidableIsSSWord (w : List ℕ) : Decidable (IsSSWord w) :=
  decidable_of_iff (w.stackSort = List.range w.length) (isSSWord_iff_stackSort w).symm

@[simp] theorem isSSWord_nil : IsSSWord [] := by
  rw [isSSWord_iff_stackSort]; simp

theorem IsSSWord.perm_range {w : List ℕ} (hw : IsSSWord w) : w.Perm (List.range w.length) :=
  hw.1

theorem IsSSWord.nodup {w : List ℕ} (hw : IsSSWord w) : w.Nodup :=
  hw.1.nodup_iff.mpr List.nodup_range

theorem IsSSWord.lt_length {w : List ℕ} (hw : IsSSWord w) {x : ℕ} (hx : x ∈ w) : x < w.length :=
  List.mem_range.mp (hw.1.subset hx)

theorem IsSSWord.pairwise_stackSort {w : List ℕ} (hw : IsSSWord w) :
    w.stackSort.Pairwise (· < ·) := by
  rw [(isSSWord_iff_stackSort w).mp hw]
  exact List.pairwise_lt_range

private theorem strictMono_add_right (c : ℕ) : StrictMono (fun x : ℕ ↦ x + c) :=
  fun _ _ h ↦ Nat.add_lt_add_right h c

private theorem injective_add_right (c : ℕ) : Function.Injective (fun x : ℕ ↦ x + c) :=
  fun _ _ h ↦ Nat.add_right_cancel h

private theorem map_sub_add_cancel : ∀ {u : List ℕ} {c : ℕ},
    (∀ y ∈ u, c ≤ y) → (u.map (· - c)).map (· + c) = u
  | [], _, _ => rfl
  | y :: ys, c, h => by
    simp only [List.map_cons, Nat.sub_add_cancel (h y List.mem_cons_self),
      map_sub_add_cancel fun z hz ↦ h z (List.mem_cons_of_mem y hz)]

private theorem map_add_sub_cancel (u : List ℕ) (c : ℕ) :
    (u.map (· + c)).map (· - c) = u := by
  induction u with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem splitMax_ssConcat {u v : List ℕ} (hu : IsSSWord u) (hv : IsSSWord v) :
    (u ++ [u.length + v.length] ++ v.map (· + u.length)).splitMax =
      (u, some (u.length + v.length), v.map (· + u.length)) := by
  have hcons : u ++ [u.length + v.length] ++ v.map (· + u.length) =
      u ++ (u.length + v.length) :: v.map (· + u.length) := by simp
  rw [hcons]
  refine List.splitMax_append_max_append u _ _
    (fun x hx ↦ by have := hu.lt_length hx; omega) fun y hy ↦ ?_
  rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
  have := hv.lt_length hz; omega

private theorem isSSWord_append_max_map {u v : List ℕ} (hu : IsSSWord u) (hv : IsSSWord v) :
    IsSSWord (u ++ [u.length + v.length] ++ v.map (· + u.length)) := by
  rw [isSSWord_iff_stackSort, List.stackSort_eq_of_splitMax (splitMax_ssConcat hu hv),
    (isSSWord_iff_stackSort u).mp hu, stackSort_map_of_strictMono (strictMono_add_right u.length),
    (isSSWord_iff_stackSort v).mp hv]
  have hrange : (List.range v.length).map (· + u.length) =
      (List.range v.length).map (u.length + ·) :=
    List.map_congr_left fun _ _ ↦ Nat.add_comm _ _
  rw [hrange, ← List.range_add, ← List.range_succ]
  congr 1; simp; omega

private theorem isSSWord_splitMax_decomp {w L R : List ℕ} {m : ℕ} (hw : IsSSWord w)
    (hsplit : w.splitMax = (L, some m, R)) :
    m = L.length + R.length ∧ IsSSWord L ∧ IsSSWord (R.map (· - L.length)) ∧
      (R.map (· - L.length)).map (· + L.length) = R := by
  have heq : L ++ m :: R = w := List.splitMax_append_eq hsplit
  let k := L.length + R.length
  have hwlen : w.length = k + 1 := by rw [← heq]; simp [k]; omega
  have hs : L.stackSort ++ R.stackSort ++ [m] = List.range k ++ [k] := by
    rw [← List.stackSort_eq_of_splitMax hsplit, (isSSWord_iff_stackSort w).mp hw, hwlen,
      List.range_succ]
  obtain ⟨hLR, hm_eq⟩ := List.append_inj hs (by simp [k])
  have hm : m = k := by simpa using hm_eq
  rw [List.range_add] at hLR
  obtain ⟨hLs, hRs⟩ := List.append_inj hLR (by simp)
  have hRge : ∀ y ∈ R, L.length ≤ y := fun y hy ↦ by
    have hmem : y ∈ R.stackSort := List.mem_stackSort.mpr hy
    rw [hRs, List.mem_map] at hmem
    rcases hmem with ⟨z, _, rfl⟩; omega
  have hRcancel : (R.map (· - L.length)).map (· + L.length) = R := map_sub_add_cancel hRge
  have hR0s : (R.map (· - L.length)).stackSort = List.range (R.map (· - L.length)).length := by
    apply List.map_injective_iff.mpr (injective_add_right L.length)
    rw [← stackSort_map_of_strictMono (strictMono_add_right L.length), hRcancel, hRs,
      List.length_map]
    exact List.map_congr_left fun _ _ ↦ Nat.add_comm _ _
  exact ⟨hm, (isSSWord_iff_stackSort L).mpr hLs, (isSSWord_iff_stackSort _).mpr hR0s, hRcancel⟩

private theorem stackSort_decreasing_middle :
    ∀ (n : ℕ) (P M S : List ℕ) (b : ℕ),
      P.length + S.length = n → P.Pairwise (· > ·) →
      (∀ x ∈ M, x < b) → (∀ y ∈ P ++ S, b ≤ y) →
      (P ++ M ++ S).stackSort = M.stackSort ++ (P ++ S).stackSort := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P M S b hn hP hM hge
    by_cases hPS : P ++ S = []
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hPS; simp
    · obtain ⟨L, m, R, hsplit⟩ := List.splitMax_ne_nil hPS
      have heq : L ++ m :: R = P ++ S := List.splitMax_append_eq hsplit
      have hLlt : ∀ x ∈ L, x < m := fun x hx ↦ List.splitMax_left_lt hsplit hx
      have hRle : ∀ x ∈ R, x ≤ m := fun x hx ↦ List.splitMax_right_le hsplit hx
      have hbm : b ≤ m := hge m (by rw [← heq]; simp)
      have hMlt : ∀ x ∈ M, x < m := fun x hx ↦ lt_of_lt_of_le (hM x hx) hbm
      by_cases hlt : L.length < P.length
      · have hLnil : L = [] := by
          cases L with
          | nil => rfl
          | cons a L' =>
            cases P with
            | nil => simp at hlt
            | cons p0 P' =>
              simp only [List.cons_append, List.cons.injEq] at heq
              rcases heq with ⟨rfl, htail⟩
              have hlt' : L'.length < P'.length := by simp at hlt; omega
              have hm_mem : m ∈ P' := by
                have hget := congrArg (fun l : List ℕ ↦ l[L'.length]?) htail
                have h1 : (L' ++ m :: R)[L'.length]? = some m := by simp
                have h2 : (P' ++ S)[L'.length]? = some (P'[L'.length]) := by
                  rw [List.getElem?_append_left hlt', List.getElem?_eq_getElem hlt']
                rw [h1, h2, Option.some.injEq] at hget
                exact hget ▸ List.getElem_mem hlt'
              exact absurd ((List.pairwise_cons.mp hP).1 m hm_mem)
                (not_lt.mpr (hLlt a List.mem_cons_self).le)
        subst hLnil
        cases P with
        | nil => simp at hlt
        | cons p0 P' =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          obtain ⟨_, hP'⟩ := List.pairwise_cons.mp hP
          have hstep : ((m :: P') ++ M ++ S).stackSort = (P' ++ M ++ S).stackSort ++ [m] := by
            change ([] ++ m :: (P' ++ M ++ S)).stackSort = (P' ++ M ++ S).stackSort ++ [m]
            rw [List.stackSort_append_max_append [] (P' ++ M ++ S) m (by simp)]
            · simp
            · intro x hx
              rcases List.mem_append.mp hx with hxPM | hxS
              · rcases List.mem_append.mp hxPM with hxP' | hxM
                · exact hRle x (List.mem_append_left S hxP')
                · exact (hMlt x hxM).le
              · exact hRle x (List.mem_append_right P' hxS)
          have hih := ih (P'.length + S.length) (by simp at hn; omega) P' M S b rfl hP' hM
            (fun y hy ↦ hge y (List.mem_cons_of_mem m hy))
          rw [hstep, hih, List.stackSort_eq_of_splitMax hsplit]; simp
      · have hle : P.length ≤ L.length := Nat.not_lt.mp hlt
        have hPtake : L.take P.length = P := by
          have htake := congrArg (List.take P.length) heq
          rw [List.take_append_of_le_length hle, List.take_append_of_le_length (le_refl _),
            List.take_length] at htake
          exact htake
        let S1 := L.drop P.length
        have hL_eq : L = P ++ S1 := by conv_lhs => rw [← List.take_append_drop P.length L, hPtake]
        have hS_eq : S = S1 ++ m :: R := by
          rw [hL_eq, List.append_assoc] at heq
          exact (List.append_cancel_left heq).symm
        have hrearr : P ++ M ++ S = (P ++ M ++ S1) ++ m :: R := by
          rw [hS_eq]; simp [List.append_assoc]
        rw [hrearr, List.stackSort_append_max_append (P ++ M ++ S1) R m
          (by
            intro x hx
            rcases List.mem_append.mp hx with hxPM | hxS1
            · rcases List.mem_append.mp hxPM with hxP | hxM
              · exact hLlt x (hL_eq ▸ List.mem_append_left S1 hxP)
              · exact hMlt x hxM
            · exact hLlt x (hL_eq ▸ List.mem_append_right P hxS1)) hRle]
        have hih := ih (P.length + S1.length) (by rw [hS_eq] at hn; simp at hn; omega) P M S1 b
          rfl hP hM (fun y hy ↦ hge y (by rw [← heq, hL_eq]; exact List.mem_append_left _ hy))
        rw [hih, ← hL_eq, List.stackSort_eq_of_splitMax hsplit]; simp [List.append_assoc]

private theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n :=
  List.ext_getElem (by simp) fun _ _ _ ↦ by simp

private theorem perm_of_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    ∀ {u v : List α}, (u.map f).Perm (v.map f) → u.Perm v
  | [], v, hp => (List.map_eq_nil_iff.mp hp.nil_eq.symm) ▸ List.Perm.refl []
  | a :: u, v, hp => by
    rcases List.mem_map.mp (hp.subset List.mem_cons_self) with ⟨b, hbv, hfab⟩
    have hab : a = b := hf hfab.symm
    subst hab
    rcases List.append_of_mem hbv with ⟨v1, v2, rfl⟩
    have hp_v : (v1 ++ a :: v2).Perm (a :: (v1 ++ v2)) := List.perm_middle
    have hp_map : ((a :: u).map f).Perm ((a :: (v1 ++ v2)).map f) := hp.trans (hp_v.map f)
    exact ((perm_of_map_injective hf hp_map.cons_inv).cons a).trans hp_v.symm

/-- Canonical equivalence between stack-sortable permutations `ω ∈ ssPerm n` on `Fin n` and
$0$-based stack-sortable permutation words `w : List ℕ` of length `n`. -/
def ssPermEquivSSWord (n : ℕ) :
    {ω : Perm (Fin n) // ω ∈ ssPerm n} ≃ {w : List ℕ // IsSSWord w ∧ w.length = n} where
  toFun ω := ⟨ω.1.toWord.map Fin.val, by
    have hss : ω.1.stackSort = 1 :=
      (Equiv.Perm.stackSort_eq_one_iff_avoidsPattern_perm231 ω.1).mpr (mem_ssPerm_iff.mp ω.2)
    have htw : ω.1.toWord.stackSort = List.finRange n := by
      simp [Equiv.Perm.toWord_def, ← Equiv.Perm.map_finRange_stackSort, hss]
    refine ⟨(isSSWord_iff_stackSort _).mpr ?_, by simp [Equiv.Perm.length_toWord]⟩
    rw [stackSort_map_of_strictMono Fin.val_strictMono, htw, map_val_finRange,
      List.length_map, Equiv.Perm.length_toWord]⟩
  invFun := fun ⟨w, hw, hlen⟩ ↦ by
    let wFin : List (Fin n) := w.pmap Fin.mk fun x hx ↦ hlen ▸ hw.lt_length hx
    have hmap : wFin.map Fin.val = w := by simp [wFin, List.map_pmap]
    have hperm : wFin.Perm (List.finRange n) := by
      apply perm_of_map_injective Fin.val_injective
      rw [hmap, map_val_finRange, ← hlen]; exact hw.perm_range
    refine ⟨Equiv.Perm.ofWord wFin hperm, ?_⟩
    rw [mem_ssPerm_iff, ← Equiv.Perm.stackSort_eq_one_iff_avoidsPattern_perm231]
    apply Equiv.Perm.toWord_injective
    rw [Equiv.Perm.toWord_def, Equiv.Perm.map_finRange_stackSort, ← Equiv.Perm.toWord_def,
      Equiv.Perm.toWord_ofWord, Equiv.Perm.toWord_def]
    have hwsort : wFin.stackSort = List.finRange n := by
      apply List.map_injective_iff.mpr Fin.val_injective
      rw [← stackSort_map_of_strictMono Fin.val_strictMono, hmap,
        (isSSWord_iff_stackSort w).mp hw, hlen, map_val_finRange]
    simpa using hwsort
  left_inv ω := by
    ext1; apply Equiv.Perm.toWord_injective; rw [Equiv.Perm.toWord_ofWord]
    apply List.map_injective_iff.mpr Fin.val_injective; simp [List.map_pmap]
  right_inv := fun ⟨_, _, _⟩ ↦ by ext1; simp [Equiv.Perm.toWord_ofWord, List.map_pmap]

@[simp] theorem ssPermEquivSSWord_apply_val (n : ℕ) (ω : {ω : Perm (Fin n) // ω ∈ ssPerm n}) :
    (ssPermEquivSSWord n ω).1 = ω.1.toWord.map Fin.val := by
  unfold ssPermEquivSSWord; rfl

theorem permLdr_eq_wordLdr_ssPermEquivSSWord {n : ℕ} (ω : {ω : Perm (Fin n) // ω ∈ ssPerm n}) :
    permLdr ω.1 = wordLdr (ssPermEquivSSWord n ω).1 := by
  rw [permLdr_def, ssPermEquivSSWord_apply_val, wordLdr_map_of_strictMono Fin.val_strictMono]

theorem permMnd_eq_wordMnd_ssPermEquivSSWord {n : ℕ} (ω : {ω : Perm (Fin n) // ω ∈ ssPerm n}) :
    permMnd ω.1 = wordMnd (ssPermEquivSSWord n ω).1 := by
  rw [permMnd_def, ssPermEquivSSWord_apply_val, wordMnd_map_of_strictMono Fin.val_strictMono]

theorem permRmax_eq_wordRmax_ssPermEquivSSWord {n : ℕ} (ω : {ω : Perm (Fin n) // ω ∈ ssPerm n}) :
    permRmax ω.1 = wordRmax (ssPermEquivSSWord n ω).1 := by
  have hss : ω.1.stackSort = 1 :=
    (Equiv.Perm.stackSort_eq_one_iff_avoidsPattern_perm231 ω.1).mpr (mem_ssPerm_iff.mp ω.2)
  have hpw : ω.1.toWord.stackSort.Pairwise (· < ·) := by
    simpa [Equiv.Perm.toWord_def, ← Equiv.Perm.map_finRange_stackSort, hss] using
      List.pairwise_lt_finRange n
  rw [permRmax_def, ssPermEquivSSWord_apply_val,
    wordRmax_map_of_strictMono_of_avoids Fin.val_strictMono ω.1.nodup_toWord hpw]

end StackSortableWords

section BlockDecompositionsAndBijectionG

/-- Sum of lengths of a list of block words. -/
def sumLengths (Cs : List (List ℕ)) : ℕ := (Cs.map List.length).sum

/-- Definitional characterization of `sumLengths`. -/
theorem sumLengths_def (Cs : List (List ℕ)) : sumLengths Cs = (Cs.map List.length).sum := by
  unfold sumLengths; rfl

@[simp] theorem sumLengths_nil : sumLengths [] = 0 := by simp [sumLengths_def]
@[simp] theorem sumLengths_cons (C : List ℕ) (Cs : List (List ℕ)) :
    sumLengths (C :: Cs) = C.length + sumLengths Cs := by simp [sumLengths_def]

/-- Right-to-left maxima block assembly sending blocks `[C₁, ..., C_ℓ]` to the $231$-avoiding
word $B_1 \, n \, B_2 \, (n - 1) \cdots B_\ell \, (n - \ell + 1)$ in $0$-based ranks. -/
def ofRmaxBlocks : List (List ℕ) → List ℕ
  | [] => []
  | C :: Cs =>
    C ++ [C.length + Cs.length + sumLengths Cs] ++ (ofRmaxBlocks Cs).map (· + C.length)

@[simp] theorem ofRmaxBlocks_nil : ofRmaxBlocks [] = [] := by unfold ofRmaxBlocks; rfl

@[simp] theorem ofRmaxBlocks_cons (C : List ℕ) (Cs : List (List ℕ)) :
    ofRmaxBlocks (C :: Cs) =
      C ++ [C.length + Cs.length + sumLengths Cs] ++ (ofRmaxBlocks Cs).map (· + C.length) := by
  conv_lhs => unfold ofRmaxBlocks

@[simp] theorem length_ofRmaxBlocks (Cs : List (List ℕ)) :
    (ofRmaxBlocks Cs).length = Cs.length + sumLengths Cs := by
  induction Cs with
  | nil => simp
  | cons _ _ ih => simp [ih]; omega

/-- Assembling $231$-avoiding blocks via `ofRmaxBlocks` produces an `IsSSWord`. -/
theorem isSSWord_ofRmaxBlocks {Cs : List (List ℕ)} (hCs : ∀ C ∈ Cs, IsSSWord C) :
    IsSSWord (ofRmaxBlocks Cs) := by
  induction Cs with
  | nil => exact isSSWord_nil
  | cons C Cs ih =>
    simpa [ofRmaxBlocks_cons, length_ofRmaxBlocks, Nat.add_assoc] using
      isSSWord_append_max_map (hCs C List.mem_cons_self)
        (ih fun B hB ↦ hCs B (List.mem_cons_of_mem C hB))

/-- The right-to-left maxima count of `ofRmaxBlocks Cs` equals `Cs.length`. -/
theorem wordRmax_ofRmaxBlocks {Cs : List (List ℕ)} (hCs : ∀ C ∈ Cs, IsSSWord C) :
    wordRmax (ofRmaxBlocks Cs) = Cs.length := by
  induction Cs with
  | nil => simp
  | cons C Cs ih =>
    have hC : IsSSWord C := hCs C List.mem_cons_self
    have hrest_all : ∀ B ∈ Cs, IsSSWord B := fun B hB ↦ hCs B (List.mem_cons_of_mem C hB)
    have hrest : IsSSWord (ofRmaxBlocks Cs) := isSSWord_ofRmaxBlocks hrest_all
    let m := C.length + Cs.length + sumLengths Cs
    let R := (ofRmaxBlocks Cs).map (· + C.length)
    have hrearr : ofRmaxBlocks (C :: Cs) = C ++ (m :: R) := by simp [m, R]
    have hCR : ∀ x ∈ C, ∀ y ∈ m :: R, x < y := fun x hx y hy ↦ by
      have := hC.lt_length hx
      rcases List.mem_cons.mp hy with rfl | hyR
      · omega
      · rcases List.mem_map.mp hyR with ⟨z, _, rfl⟩; omega
    have hRlt : ∀ y ∈ R, y < m := fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      have : z < Cs.length + sumLengths Cs := by
        simpa [length_ofRmaxBlocks] using hrest.lt_length hz
      omega
    rw [hrearr, wordRmax_append_left_lt (by simp) hCR, wordRmax_cons_max hRlt]
    dsimp only [R]
    rw [wordRmax_map_of_strictMono_of_avoids (strictMono_add_right C.length)
      hrest.nodup hrest.pairwise_stackSort, ih hrest_all]
    simp [Nat.add_comm]

/-- Decomposition extracting the right-to-left maxima blocks of a word `w`. -/
def toRmaxBlocks : List ℕ → List (List ℕ)
  | [] => []
  | a :: xs =>
    match _h : (a :: xs).splitMax with
    | (L, some _, R) => L :: toRmaxBlocks (R.map (· - L.length))
    | (_, none, _) => []
termination_by w => w.length
decreasing_by
  rw [List.length_map]
  exact List.splitMax_right_length_lt _h

@[simp] theorem toRmaxBlocks_nil : toRmaxBlocks [] = [] := by
  rw [toRmaxBlocks]

private theorem toRmaxBlocks_cons (a : ℕ) (xs : List ℕ) {L R : List ℕ} {m : ℕ}
    (hsplit : (a :: xs).splitMax = (L, some m, R)) :
    toRmaxBlocks (a :: xs) = L :: toRmaxBlocks (R.map (· - L.length)) := by
  rw [toRmaxBlocks]
  split
  next L' _ R' hs =>
    rw [hsplit] at hs
    rcases Prod.mk.inj hs with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨_, rfl⟩
    rfl
  next hs =>
    rw [hsplit] at hs; simp at hs

/-- `toRmaxBlocks` left-inverts `ofRmaxBlocks` on lists of $231$-avoiding blocks. -/
theorem toRmaxBlocks_ofRmaxBlocks {Cs : List (List ℕ)} (hCs : ∀ C ∈ Cs, IsSSWord C) :
    toRmaxBlocks (ofRmaxBlocks Cs) = Cs := by
  induction Cs with
  | nil => simp
  | cons C Cs ih =>
    have hC : IsSSWord C := hCs C List.mem_cons_self
    have hrest_all : ∀ B ∈ Cs, IsSSWord B := fun B hB ↦ hCs B (List.mem_cons_of_mem C hB)
    have hsplit : (ofRmaxBlocks (C :: Cs)).splitMax =
        (C, some (C.length + Cs.length + sumLengths Cs), (ofRmaxBlocks Cs).map (· + C.length)) := by
      simpa [ofRmaxBlocks_cons, length_ofRmaxBlocks, Nat.add_assoc] using
        splitMax_ssConcat hC (isSSWord_ofRmaxBlocks hrest_all)
    cases h_eq : ofRmaxBlocks (C :: Cs) with
    | nil =>
      have hlen := congrArg List.length h_eq
      simp [length_ofRmaxBlocks] at hlen
    | cons a xs =>
      rw [h_eq] at hsplit
      rw [toRmaxBlocks_cons a xs hsplit, map_add_sub_cancel, ih hrest_all]

/-- Every $231$-avoiding word `w` decomposes uniquely into $231$-avoiding `toRmaxBlocks w` whose
assembly via `ofRmaxBlocks` recovers `w`. -/
theorem ofRmaxBlocks_toRmaxBlocks {w : List ℕ} (hw : IsSSWord w) :
    (∀ C ∈ toRmaxBlocks w, IsSSWord C) ∧ ofRmaxBlocks (toRmaxBlocks w) = w := by
  suffices h : ∀ n : ℕ, ∀ u : List ℕ, u.length = n → IsSSWord u →
      (∀ C ∈ toRmaxBlocks u, IsSSWord C) ∧ ofRmaxBlocks (toRmaxBlocks u) = u from
    h w.length w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hulen hu
    cases u with
    | nil => simp
    | cons a xs =>
      obtain ⟨L, m, R, hsplit⟩ := List.splitMax_ne_nil (List.cons_ne_nil a xs)
      obtain ⟨hm, hLss, hR0ss, hRcancel⟩ := isSSWord_splitMax_decomp hu hsplit
      have hRlen : (R.map (· - L.length)).length < n := by
        rw [List.length_map, ← hulen]; exact List.splitMax_right_length_lt hsplit
      obtain ⟨hCs, hrec⟩ := ih _ hRlen _ rfl hR0ss
      rw [toRmaxBlocks_cons a xs hsplit]
      refine ⟨fun C hC ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hC with rfl | hC'
        · exact hLss
        · exact hCs C hC'
      · have hlen_sub : (toRmaxBlocks (R.map (· - L.length))).length +
            sumLengths (toRmaxBlocks (R.map (· - L.length))) = R.length := by
          have := congrArg List.length hrec
          simpa [length_ofRmaxBlocks] using this
        rw [ofRmaxBlocks_cons, hrec, hRcancel, Nat.add_assoc, hlen_sub, ← hm]
        simpa using List.splitMax_append_eq hsplit

/-- Left-to-right minima block assembly sending `[C₁, ..., C_ℓ]` to the $231$-avoiding word
$x_\ell \cdots x_1 \, A_1 \cdots A_\ell$ in $0$-based ranks. -/
def ofLdrBlocks : List (List ℕ) → List ℕ
  | [] => []
  | C :: Cs =>
    ((ofLdrBlocks Cs).take Cs.length).map (· + C.length + 1) ++ [0] ++ C.map (· + 1) ++
      ((ofLdrBlocks Cs).drop Cs.length).map (· + C.length + 1)

@[simp] theorem ofLdrBlocks_nil : ofLdrBlocks [] = [] := by
  unfold ofLdrBlocks; rfl

@[simp] theorem ofLdrBlocks_cons (C : List ℕ) (Cs : List (List ℕ)) :
    ofLdrBlocks (C :: Cs) =
      ((ofLdrBlocks Cs).take Cs.length).map (· + C.length + 1) ++ [0] ++ C.map (· + 1) ++
        ((ofLdrBlocks Cs).drop Cs.length).map (· + C.length + 1) := by
  conv_lhs => unfold ofLdrBlocks

@[simp] theorem length_ofLdrBlocks (Cs : List (List ℕ)) :
    (ofLdrBlocks Cs).length = Cs.length + sumLengths Cs := by
  induction Cs with
  | nil => simp
  | cons _ _ ih => simp [ih]; omega

private theorem wordLdr_of_pairwise_gt :
    ∀ {d : List ℕ}, d.Pairwise (· > ·) → wordLdr d = d.length
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: xs, hpw => by
    obtain ⟨ha, hbxs⟩ := List.pairwise_cons.mp hpw
    have hba : b < a := ha b List.mem_cons_self
    rw [wordLdr_cons_cons, ite_eq_left_iff.mpr fun h ↦ absurd hba h,
      wordLdr_of_pairwise_gt hbxs]
    simp; omega

private theorem wordMnd_of_pairwise_gt :
    ∀ {d : List ℕ}, d.Pairwise (· > ·) → wordMnd d = d.length / 2 := by
  intro d
  induction d using two_step_list_rec with
  | h0 => intro _; simp
  | h1 _ => intro _; simp
  | h2 a b xs ih _ =>
    intro hpw
    obtain ⟨ha, hbxs⟩ := List.pairwise_cons.mp hpw
    obtain ⟨_, hxs⟩ := List.pairwise_cons.mp hbxs
    have hba : b < a := ha b List.mem_cons_self
    rw [wordMnd_cons_cons, ite_eq_left_iff.mpr fun h ↦ absurd hba h, ih hxs]
    simp; omega

private theorem take_drop_ofLdrBlocks_props {Cs : List (List ℕ)} (hCs : ∀ C ∈ Cs, IsSSWord C) :
    ((ofLdrBlocks Cs).take Cs.length).Pairwise (· > ·) ∧
      (∀ hne : (ofLdrBlocks Cs).take Cs.length ≠ [],
        ((ofLdrBlocks Cs).take Cs.length).getLast hne = 0) ∧
      wordMnd ((ofLdrBlocks Cs).drop Cs.length) = (Cs.map wordMnd).sum := by
  induction Cs with
  | nil => simp
  | cons C Cs ih =>
    have hC : IsSSWord C := hCs C List.mem_cons_self
    have hrest_all : ∀ B ∈ Cs, IsSSWord B := fun B hB ↦ hCs B (List.mem_cons_of_mem C hB)
    obtain ⟨hpw, _, hmnd_drop⟩ := ih hrest_all
    let d := (ofLdrBlocks Cs).take Cs.length
    let r := (ofLdrBlocks Cs).drop Cs.length
    have hd_len : d.length = Cs.length :=
      List.length_take_of_le (by rw [length_ofLdrBlocks]; omega)
    let P := d.map (· + (C.length + 1))
    let d' := P ++ [0]
    let r' := C.map (· + 1) ++ r.map (· + (C.length + 1))
    have hd'_len : d'.length = (C :: Cs).length := by simp [d', P, hd_len]
    have hsplit_eq : ofLdrBlocks (C :: Cs) = d' ++ r' := by
      simp [d', r', P, d, r, List.append_assoc, Nat.add_assoc]
    have htake_eq : (ofLdrBlocks (C :: Cs)).take (C :: Cs).length = d' := by
      rw [hsplit_eq, ← hd'_len, List.take_left]
    have hdrop_eq : (ofLdrBlocks (C :: Cs)).drop (C :: Cs).length = r' := by
      rw [hsplit_eq, ← hd'_len, List.drop_left]
    rw [htake_eq, hdrop_eq]
    refine ⟨?_, ?_, ?_⟩
    · have hP_pw : P.Pairwise (· > ·) :=
        List.Pairwise.map (· + (C.length + 1)) (fun _ _ h ↦ Nat.add_lt_add_right h _) hpw
      rw [List.pairwise_append]
      refine ⟨hP_pw, List.pairwise_singleton _ 0, fun x hx y hy ↦ ?_⟩
      rw [List.mem_singleton.mp hy]
      rcases List.mem_map.mp hx with ⟨z, _, rfl⟩; omega
    · intro _; simp [d']
    · simp only [r', List.map_cons, List.sum_cons]
      have hs1 := strictMono_add_right 1
      have hs2 := strictMono_add_right (C.length + 1)
      by_cases hCnil : C = []
      · subst hCnil
        rw [List.map_nil, List.nil_append, wordMnd_nil, Nat.zero_add,
          wordMnd_map_of_strictMono hs2, hmnd_drop]
      · by_cases hrnil : r = []
        · have hsum0 : (Cs.map wordMnd).sum = 0 := by
            rw [← hmnd_drop]; change wordMnd r = 0; simp [hrnil]
          rw [hrnil, List.map_nil, List.append_nil, wordMnd_map_of_strictMono hs1, hsum0,
            Nat.add_zero]
        · have hu_ne : C.map (· + 1) ≠ [] := by simp [hCnil]
          have hv_ne : r.map (· + (C.length + 1)) ≠ [] := by simp [hrnil]
          have hle : (C.map (· + 1)).getLast hu_ne ≤
              (r.map (· + (C.length + 1))).head hv_ne := by
            rcases List.mem_map.mp (List.getLast_mem hu_ne) with ⟨x, hx, hx_eq⟩
            rcases List.mem_map.mp (List.head_mem hv_ne) with ⟨y, _, hy_eq⟩
            have hxlt : x < C.length := hC.lt_length hx
            omega
          rw [wordMnd_append_of_le hu_ne hv_ne hle, wordMnd_map_of_strictMono hs1,
            wordMnd_map_of_strictMono hs2, hmnd_drop]

/-- Assembling $231$-avoiding blocks via `ofLdrBlocks` produces an `IsSSWord`. -/
theorem isSSWord_ofLdrBlocks {Cs : List (List ℕ)} (hCs : ∀ C ∈ Cs, IsSSWord C) :
    IsSSWord (ofLdrBlocks Cs) := by
  rw [isSSWord_iff_stackSort]
  induction Cs with
  | nil => simp
  | cons C Cs ih =>
    have hC : IsSSWord C := hCs C List.mem_cons_self
    have hrest_all : ∀ B ∈ Cs, IsSSWord B := fun B hB ↦ hCs B (List.mem_cons_of_mem C hB)
    obtain ⟨hpw, _, _⟩ := take_drop_ofLdrBlocks_props hrest_all
    let P := ((ofLdrBlocks Cs).take Cs.length).map (· + (C.length + 1))
    let M := [0] ++ C.map (· + 1)
    let S := ((ofLdrBlocks Cs).drop Cs.length).map (· + (C.length + 1))
    have hP_pw : P.Pairwise (· > ·) :=
      List.Pairwise.map (· + (C.length + 1)) (fun _ _ h ↦ Nat.add_lt_add_right h _) hpw
    have hM_lt : ∀ x ∈ M, x < C.length + 1 := fun x hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hxC
      · omega
      · rcases List.mem_map.mp hxC with ⟨z, hz, rfl⟩
        have := hC.lt_length hz; omega
    have hPS_eq : P ++ S = (ofLdrBlocks Cs).map (· + (C.length + 1)) := by
      dsimp only [P, S]; rw [← List.map_append, List.take_append_drop]
    have hPS_ge : ∀ y ∈ P ++ S, C.length + 1 ≤ y := by
      rw [hPS_eq]
      intro y hy; rcases List.mem_map.mp hy with ⟨z, _, rfl⟩; omega
    have hM_sort : M.stackSort = List.range (C.length + 1) := by
      have h0 := stackSort_decreasing_middle (C.map (· + 1)).length [] [0] (C.map (· + 1)) 1
        (by simp) List.Pairwise.nil (by simp) (by
          intro y hy; simp only [List.nil_append, List.mem_map] at hy
          rcases hy with ⟨z, _, rfl⟩; omega)
      have hr1 : 0 :: (List.range C.length).map (· + 1) = List.range (C.length + 1) :=
        List.ext_getElem (by simp) fun i _ _ ↦ by cases i <;> simp
      simpa [M, stackSort_map_of_strictMono (strictMono_add_right 1),
        (isSSWord_iff_stackSort C).mp hC, hr1] using h0
    have hfold : ofLdrBlocks (C :: Cs) = P ++ M ++ S := by
      simp [P, M, S, List.append_assoc, Nat.add_assoc]
    rw [hfold, stackSort_decreasing_middle (P.length + S.length) P M S (C.length + 1) rfl
      hP_pw hM_lt hPS_ge, hM_sort, hPS_eq,
      stackSort_map_of_strictMono (strictMono_add_right (C.length + 1)), ih hrest_all]
    have hr2 : (List.range (ofLdrBlocks Cs).length).map (· + (C.length + 1)) =
        (List.range (ofLdrBlocks Cs).length).map ((C.length + 1) + ·) :=
      List.map_congr_left fun _ _ ↦ Nat.add_comm _ _
    rw [hr2, ← List.range_add, ← hfold, length_ofLdrBlocks, length_ofLdrBlocks]
    congr 1
    simp only [List.length_cons, sumLengths_cons]; omega

/-- The leftmost decreasing run length of `ofLdrBlocks Cs` equals `Cs.length`. -/
theorem wordLdr_ofLdrBlocks {Cs : List (List ℕ)} (hCs : ∀ C ∈ Cs, IsSSWord C) :
    wordLdr (ofLdrBlocks Cs) = Cs.length := by
  cases Cs with
  | nil => simp
  | cons C Cs =>
    obtain ⟨hpw, hlast, _⟩ := take_drop_ofLdrBlocks_props hCs
    let d := (ofLdrBlocks (C :: Cs)).take (C :: Cs).length
    let r := (ofLdrBlocks (C :: Cs)).drop (C :: Cs).length
    have hd_len : d.length = (C :: Cs).length :=
      List.length_take_of_le (by rw [length_ofLdrBlocks]; omega)
    have hd_ne : d ≠ [] := by intro h; simp [h] at hd_len
    rw [← List.take_append_drop (C :: Cs).length (ofLdrBlocks (C :: Cs))]
    change wordLdr (d ++ r) = (C :: Cs).length
    by_cases hr : r = []
    · rw [hr, List.append_nil, wordLdr_of_pairwise_gt hpw, hd_len]
    · rw [wordLdr_append_of_le hd_ne hr (by rw [hlast hd_ne]; exact Nat.zero_le _),
        wordLdr_of_pairwise_gt hpw, hd_len]

/-- The maximum number of non-overlapping descents of `ofLdrBlocks Cs` equals
`Cs.length / 2 + (Cs.map wordMnd).sum`. -/
theorem wordMnd_ofLdrBlocks {Cs : List (List ℕ)} (hCs : ∀ C ∈ Cs, IsSSWord C) :
    wordMnd (ofLdrBlocks Cs) = Cs.length / 2 + (Cs.map wordMnd).sum := by
  cases Cs with
  | nil => simp
  | cons C Cs =>
    obtain ⟨hpw, hlast, hmnd_drop⟩ := take_drop_ofLdrBlocks_props hCs
    let d := (ofLdrBlocks (C :: Cs)).take (C :: Cs).length
    let r := (ofLdrBlocks (C :: Cs)).drop (C :: Cs).length
    have hd_len : d.length = (C :: Cs).length :=
      List.length_take_of_le (by rw [length_ofLdrBlocks]; omega)
    have hd_ne : d ≠ [] := by intro h; simp [h] at hd_len
    rw [← List.take_append_drop (C :: Cs).length (ofLdrBlocks (C :: Cs))]
    change wordMnd (d ++ r) = (C :: Cs).length / 2 + ((C :: Cs).map wordMnd).sum
    by_cases hr : r = []
    · have hsum0 : ((C :: Cs).map wordMnd).sum = 0 := by
        rw [← hmnd_drop]; change wordMnd r = 0; simp [hr]
      rw [hr, List.append_nil, wordMnd_of_pairwise_gt hpw, hd_len, hsum0, Nat.add_zero]
    · rw [wordMnd_append_of_le hd_ne hr (by rw [hlast hd_ne]; exact Nat.zero_le _),
        wordMnd_of_pairwise_gt hpw, hd_len, hmnd_drop]

/-- `ofLdrBlocks` is injective on lists of $231$-avoiding blocks. -/
theorem ofLdrBlocks_injective :
    ∀ {Cs₁ Cs₂ : List (List ℕ)}, (∀ C ∈ Cs₁, IsSSWord C) → (∀ C ∈ Cs₂, IsSSWord C) →
      ofLdrBlocks Cs₁ = ofLdrBlocks Cs₂ → Cs₁ = Cs₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, h1, h2, heq | _ :: _, [], h1, h2, heq => by
    have := wordLdr_ofLdrBlocks h1 ▸ wordLdr_ofLdrBlocks h2 ▸ congrArg wordLdr heq; simp at this
  | C₁ :: Cs₁, C₂ :: Cs₂, h1, h2, heq => by
    have hlen_eq : Cs₁.length = Cs₂.length := by
      simpa using (wordLdr_ofLdrBlocks h1).symm.trans
        ((congrArg wordLdr heq).trans (wordLdr_ofLdrBlocks h2))
    have hb1 : ∀ B ∈ Cs₁, IsSSWord B := fun B hB ↦ h1 B (List.mem_cons_of_mem C₁ hB)
    have hb2 : ∀ B ∈ Cs₂, IsSSWord B := fun B hB ↦ h2 B (List.mem_cons_of_mem C₂ hB)
    let k := Cs₁.length
    let d₁ := (ofLdrBlocks Cs₁).take k; let r₁ := (ofLdrBlocks Cs₁).drop k
    let d₂ := (ofLdrBlocks Cs₂).take k; let r₂ := (ofLdrBlocks Cs₂).drop k
    have hd1_len : d₁.length = k := List.length_take_of_le (by rw [length_ofLdrBlocks]; omega)
    have hd2_len : d₂.length = k :=
      List.length_take_of_le (by rw [length_ofLdrBlocks, ← hlen_eq]; omega)
    have hexp1 : ofLdrBlocks (C₁ :: Cs₁) = (d₁.map (· + (C₁.length + 1)) ++ [0]) ++
        (C₁.map (· + 1) ++ r₁.map (· + (C₁.length + 1))) := by
      simp [d₁, r₁, k, List.append_assoc, Nat.add_assoc]
    have hexp2 : ofLdrBlocks (C₂ :: Cs₂) = (d₂.map (· + (C₂.length + 1)) ++ [0]) ++
        (C₂.map (· + 1) ++ r₂.map (· + (C₂.length + 1))) := by
      simp [d₂, r₂, k, hlen_eq, List.append_assoc, Nat.add_assoc]
    rw [hexp1, hexp2] at heq
    obtain ⟨hhead, htail⟩ := List.append_inj heq (by simp [hd1_len, hd2_len])
    obtain ⟨hd_map, _⟩ := List.append_inj hhead (by simp [hd1_len, hd2_len])
    cases Cs₁ with
    | nil =>
      cases Cs₂ with
      | nil =>
        have hr1 : r₁ = [] := by simp [r₁, k]
        have hr2 : r₂ = [] := by simp [r₂, k]
        simp only [hr1, hr2, List.map_nil, List.append_nil] at htail
        exact congrArg (· :: []) (List.map_injective_iff.mpr (injective_add_right 1) htail)
      | cons _ _ => simp at hlen_eq
    | cons B₁ Bs₁ =>
      have hd1_ne : d₁ ≠ [] := by intro h; simp [h, k] at hd1_len
      have hd2_ne : d₂ ≠ [] := by intro h; simp [h, k] at hd2_len
      obtain ⟨_, hlast1, _⟩ := take_drop_ofLdrBlocks_props hb1
      obtain ⟨_, hlast2, _⟩ := take_drop_ofLdrBlocks_props hb2
      have hlast_eq : (d₁.map (· + (C₁.length + 1))).getLast (by simp [hd1_ne]) =
          (d₂.map (· + (C₂.length + 1))).getLast (by simp [hd2_ne]) := by simp only [hd_map]
      rw [List.getLast_map (by simp [hd1_ne]), List.getLast_map (by simp [hd2_ne]),
        hlast1 hd1_ne] at hlast_eq
      have hlast2' : d₂.getLast hd2_ne = 0 := by
        simpa [d₂, k, hlen_eq] using hlast2 (by simpa [d₂, k, hlen_eq] using hd2_ne)
      rw [hlast2'] at hlast_eq
      have hclen : C₁.length = C₂.length := by omega
      rw [hclen] at hd_map htail
      obtain ⟨hC_map, hr_map⟩ := List.append_inj htail (by simp [hclen])
      have hC_eq : C₁ = C₂ := List.map_injective_iff.mpr (injective_add_right 1) hC_map
      have hd_eq : d₁ = d₂ :=
        List.map_injective_iff.mpr (injective_add_right (C₂.length + 1)) hd_map
      have hr_eq : r₁ = r₂ :=
        List.map_injective_iff.mpr (injective_add_right (C₂.length + 1)) hr_map
      have hsub_eq : ofLdrBlocks (B₁ :: Bs₁) = ofLdrBlocks Cs₂ := by
        rw [← List.take_append_drop k (ofLdrBlocks (B₁ :: Bs₁)),
          ← List.take_append_drop k (ofLdrBlocks Cs₂)]
        exact congrArg₂ (· ++ ·) hd_eq hr_eq
      rw [hC_eq, ofLdrBlocks_injective hb1 hb2 hsub_eq]

/-- The bijection $g$ on $0$-based $231$-avoiding words, sending the right-to-left maxima block
decomposition of `w` to the corresponding left-to-right minima block decomposition. -/
def wordBijectionG (w : List ℕ) : List ℕ := ofLdrBlocks (toRmaxBlocks w)

/-- Definitional characterization of `wordBijectionG`. -/
theorem wordBijectionG_def (w : List ℕ) : wordBijectionG w = ofLdrBlocks (toRmaxBlocks w) := by
  unfold wordBijectionG; rfl

@[simp] theorem wordBijectionG_nil : wordBijectionG [] = [] := by simp [wordBijectionG_def]

/-- `wordBijectionG` preserves `IsSSWord`. -/
theorem isSSWord_wordBijectionG {w : List ℕ} (hw : IsSSWord w) : IsSSWord (wordBijectionG w) :=
  isSSWord_ofLdrBlocks (ofRmaxBlocks_toRmaxBlocks hw).1

/-- `wordBijectionG` preserves word length on $231$-avoiding words. -/
theorem length_wordBijectionG {w : List ℕ} (hw : IsSSWord w) :
    (wordBijectionG w).length = w.length := by
  obtain ⟨_, heq⟩ := ofRmaxBlocks_toRmaxBlocks hw
  rw [wordBijectionG_def, length_ofLdrBlocks, ← length_ofRmaxBlocks, heq]

/-- `wordBijectionG` sends `wordRmax w` to `wordLdr (wordBijectionG w)`. -/
theorem wordLdr_wordBijectionG {w : List ℕ} (hw : IsSSWord w) :
    wordLdr (wordBijectionG w) = wordRmax w := by
  obtain ⟨hCs, heq⟩ := ofRmaxBlocks_toRmaxBlocks hw
  rw [wordBijectionG_def, wordLdr_ofLdrBlocks hCs, ← wordRmax_ofRmaxBlocks hCs, heq]

/-- `wordBijectionG` is injective on $231$-avoiding words. -/
theorem wordBijectionG_injective {w₁ w₂ : List ℕ} (hw₁ : IsSSWord w₁) (hw₂ : IsSSWord w₂)
    (heq : wordBijectionG w₁ = wordBijectionG w₂) : w₁ = w₂ := by
  obtain ⟨hCs₁, hr₁⟩ := ofRmaxBlocks_toRmaxBlocks hw₁
  obtain ⟨hCs₂, hr₂⟩ := ofRmaxBlocks_toRmaxBlocks hw₂
  rw [← hr₁, ← hr₂, ofLdrBlocks_injective hCs₁ hCs₂ heq]

/-- Equivalence induced by `wordBijectionG` on $0$-based $231$-avoiding words of length `n`. -/
noncomputable def ssWordEquivG (n : ℕ) :
    {w : List ℕ // IsSSWord w ∧ w.length = n} ≃ {w : List ℕ // IsSSWord w ∧ w.length = n} := by
  let f : {w : List ℕ // IsSSWord w ∧ w.length = n} →
      {w : List ℕ // IsSSWord w ∧ w.length = n} :=
    fun w ↦ ⟨wordBijectionG w.1, isSSWord_wordBijectionG w.2.1,
      (length_wordBijectionG w.2.1).trans w.2.2⟩
  have _ : Finite {w : List ℕ // IsSSWord w ∧ w.length = n} :=
    Finite.of_equiv _ (ssPermEquivSSWord n)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun w₁ w₂ h ↦
    Subtype.ext (wordBijectionG_injective w₁.2.1 w₂.2.1 (congrArg Subtype.val h)))

@[simp] theorem ssWordEquivG_apply_val (n : ℕ) (w : {w : List ℕ // IsSSWord w ∧ w.length = n}) :
    (ssWordEquivG n w).1 = wordBijectionG w.1 := by unfold ssWordEquivG; rfl

/-- The bijection $g$ on stack-sortable permutations `ssPerm n` sending `permRmax` to `permLdr`. -/
noncomputable def bijectionG (n : ℕ) :
    {ω : Perm (Fin n) // ω ∈ ssPerm n} ≃ {ω : Perm (Fin n) // ω ∈ ssPerm n} :=
  (ssPermEquivSSWord n).trans ((ssWordEquivG n).trans (ssPermEquivSSWord n).symm)

/-- Definitional characterization of `bijectionG`. -/
theorem bijectionG_def (n : ℕ) :
    bijectionG n =
      (ssPermEquivSSWord n).trans ((ssWordEquivG n).trans (ssPermEquivSSWord n).symm) := by
  unfold bijectionG; rfl

/-- Under `bijectionG`, the leftmost decreasing run length equals `permRmax` of the input. -/
theorem permLdr_bijectionG (n : ℕ) (ω : {ω : Perm (Fin n) // ω ∈ ssPerm n}) :
    permLdr (bijectionG n ω).1 = permRmax ω.1 := by
  rw [bijectionG_def, Equiv.trans_apply, Equiv.trans_apply,
    permLdr_eq_wordLdr_ssPermEquivSSWord, Equiv.apply_symm_apply, ssWordEquivG_apply_val,
    permRmax_eq_wordRmax_ssPermEquivSSWord]
  exact wordLdr_wordBijectionG (ssPermEquivSSWord n ω).2.1

/-- The statistics `ldr` and `rmax` are equidistributed over `ssPerm n` for every `n : ℕ`. -/
theorem ldr_rmax_equidistribution (n : ℕ) :
    Equidistributed (ssPerm n) (fun ω ↦ ![permLdr ω]) (fun ω ↦ ![permRmax ω]) := by
  rw [equidistributed_def, eq_comm, ← equidistributed_def]
  refine Equidistributed.ofBijection (ssPerm n) (fun ω ↦ ![permRmax ω]) (fun ω ↦ ![permLdr ω])
    (bijectionG n) fun ω ↦ ?_
  ext i; fin_cases i; simpa using permLdr_bijectionG n ω

end BlockDecompositionsAndBijectionG

section BinaryTreeBijections

private theorem eq_nil_of_numNodes_eq_zero {t : BinaryTree Unit} (h : t.numNodes = 0) :
    t = .nil := by cases t <;> simp [BinaryTree.numNodes] at h ⊢

/-- Pre-order decreasing-label map $h$ sending an unlabeled planar binary tree `t` to a $0$-based
$231$-avoiding permutation word of length `t.numNodes`. -/
def binaryTreeToSSWord : BinaryTree Unit → List ℕ
  | .nil => []
  | .node _ l r =>
    binaryTreeToSSWord r ++ [r.numNodes + l.numNodes] ++
      (binaryTreeToSSWord l).map (· + r.numNodes)

@[simp] theorem binaryTreeToSSWord_nil : binaryTreeToSSWord .nil = [] := by
  unfold binaryTreeToSSWord; rfl

@[simp] theorem binaryTreeToSSWord_node (u : Unit) (l r : BinaryTree Unit) :
    binaryTreeToSSWord (.node u l r) =
      binaryTreeToSSWord r ++ [r.numNodes + l.numNodes] ++
        (binaryTreeToSSWord l).map (· + r.numNodes) := by
  conv_lhs => unfold binaryTreeToSSWord

@[simp] theorem length_binaryTreeToSSWord (t : BinaryTree Unit) :
    (binaryTreeToSSWord t).length = t.numNodes := by
  induction t with
  | nil => simp
  | node _ _ _ ihl ihr => simp [ihl, ihr, BinaryTree.numNodes]; omega

/-- `binaryTreeToSSWord t` is always a $0$-based stack-sortable word. -/
theorem isSSWord_binaryTreeToSSWord (t : BinaryTree Unit) : IsSSWord (binaryTreeToSSWord t) := by
  induction t with
  | nil => simp
  | node _ _ _ ihl ihr =>
    simpa [binaryTreeToSSWord_node, length_binaryTreeToSSWord] using
      isSSWord_append_max_map ihr ihl

/-- `binaryTreeToSSWord t` coincides with `ofRmaxBlocks` applied to the images of the right
subtrees hanging off the leftmost spine of `t`. -/
theorem binaryTreeToSSWord_eq_ofRmaxBlocks (t : BinaryTree Unit) :
    binaryTreeToSSWord t = ofRmaxBlocks (t.rightSubtreesAlongLeftSpine.map binaryTreeToSSWord) := by
  induction t with
  | nil => simp
  | node _ l _ ihl _ =>
    have hsum : sumLengths (l.rightSubtreesAlongLeftSpine.map binaryTreeToSSWord) =
        (l.rightSubtreesAlongLeftSpine.map BinaryTree.numNodes).sum := by
      rw [sumLengths_def, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun s _ ↦ length_binaryTreeToSSWord s)
    have hlnodes : l.leftPathLength +
        sumLengths (l.rightSubtreesAlongLeftSpine.map binaryTreeToSSWord) = l.numNodes := by
      rw [hsum, Nat.add_comm, BinaryTree.sum_numNodes_rightSubtreesAlongLeftSpine]
    simp only [binaryTreeToSSWord_node, BinaryTree.rightSubtreesAlongLeftSpine_node,
      List.map_cons, ofRmaxBlocks_cons, length_binaryTreeToSSWord, List.length_map,
      BinaryTree.length_rightSubtreesAlongLeftSpine, ← ihl]
    rw [Nat.add_assoc, hlnodes]

/-- The leftmost path length of `t` equals `wordRmax (binaryTreeToSSWord t)`. -/
theorem leftPathLength_eq_wordRmax_binaryTreeToSSWord (t : BinaryTree Unit) :
    t.leftPathLength = wordRmax (binaryTreeToSSWord t) := by
  rw [binaryTreeToSSWord_eq_ofRmaxBlocks, wordRmax_ofRmaxBlocks (by
      intro C hC; rcases List.mem_map.mp hC with ⟨s, _, rfl⟩; exact isSSWord_binaryTreeToSSWord s),
    List.length_map, BinaryTree.length_rightSubtreesAlongLeftSpine]

/-- `binaryTreeToSSWord` is injective on planar binary trees. -/
theorem binaryTreeToSSWord_injective : Function.Injective binaryTreeToSSWord := by
  intro t₁
  induction t₁ with
  | nil =>
    intro t₂ heq
    exact (eq_nil_of_numNodes_eq_zero
      (by simpa [length_binaryTreeToSSWord] using congrArg List.length heq.symm)).symm
  | node u₁ l₁ r₁ ihl ihr =>
    intro t₂ heq
    cases t₂ with
    | nil => have hlen := congrArg List.length heq; simp [length_binaryTreeToSSWord] at hlen
    | node u₂ l₂ r₂ =>
      cases u₁; cases u₂
      have hs1 := splitMax_ssConcat (isSSWord_binaryTreeToSSWord r₁)
        (isSSWord_binaryTreeToSSWord l₁)
      have hs2 := splitMax_ssConcat (isSSWord_binaryTreeToSSWord r₂)
        (isSSWord_binaryTreeToSSWord l₂)
      simp only [length_binaryTreeToSSWord, ← binaryTreeToSSWord_node ()] at hs1 hs2
      rw [heq, hs2] at hs1
      rcases Prod.mk.inj hs1 with ⟨hr, h2⟩
      rcases Prod.mk.inj h2 with ⟨_, hl⟩
      obtain rfl := ihr hr.symm
      rw [ihl (List.map_injective_iff.mpr (injective_add_right r₁.numNodes) hl.symm)]

/-- Every $231$-avoiding word `w` is the image under `binaryTreeToSSWord` of a planar binary tree
with `w.length` internal nodes. -/
theorem binaryTreeToSSWord_surjective {w : List ℕ} (hw : IsSSWord w) :
    ∃ t : BinaryTree Unit, t.numNodes = w.length ∧ binaryTreeToSSWord t = w := by
  suffices h : ∀ n : ℕ, ∀ u : List ℕ, u.length = n → IsSSWord u →
      ∃ t : BinaryTree Unit, t.numNodes = u.length ∧ binaryTreeToSSWord t = u from
    h w.length w rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hulen hu
    cases u with
    | nil => exact ⟨.nil, rfl, binaryTreeToSSWord_nil⟩
    | cons a xs =>
      obtain ⟨L, m, R, hsplit⟩ := List.splitMax_ne_nil (List.cons_ne_nil a xs)
      obtain ⟨hm, hLss, hR0ss, hRcancel⟩ := isSSWord_splitMax_decomp hu hsplit
      obtain ⟨r, hrn, hrw⟩ := ih L.length (hulen ▸ List.splitMax_left_length_lt hsplit) L rfl hLss
      obtain ⟨l, hln, hlw⟩ := ih (R.map (· - L.length)).length
        (by rw [List.length_map, ← hulen]; exact List.splitMax_right_length_lt hsplit) _ rfl hR0ss
      refine ⟨.node () l r, ?_, ?_⟩
      · have hlen := congrArg List.length (List.splitMax_append_eq hsplit)
        simp only [List.length_append, List.length_cons] at hlen
        simp only [BinaryTree.numNodes, List.length_cons]; rw [hln, hrn, List.length_map]; omega
      · rw [binaryTreeToSSWord_node, hrw, hlw, hrn, hln, List.length_map, hRcancel, ← hm]
        simpa using List.splitMax_append_eq hsplit

/-- Equivalence $h$ between $n$-node planar binary trees and stack-sortable permutations
`ssPerm n`. -/
noncomputable def binaryTreeToSS (n : ℕ) :
    {t : BinaryTree Unit // t.numNodes = n} ≃ {ω : Perm (Fin n) // ω ∈ ssPerm n} :=
  (Equiv.ofBijective
    (fun t : {t : BinaryTree Unit // t.numNodes = n} ↦
      (⟨binaryTreeToSSWord t.1, isSSWord_binaryTreeToSSWord t.1,
        (length_binaryTreeToSSWord t.1).trans t.2⟩ : {w : List ℕ // IsSSWord w ∧ w.length = n}))
    ⟨fun _ _ h ↦ Subtype.ext (binaryTreeToSSWord_injective (congrArg Subtype.val h)),
     fun w ↦ by
       obtain ⟨t, htn, htw⟩ := binaryTreeToSSWord_surjective w.2.1
       exact ⟨⟨t, htn.trans w.2.2⟩, Subtype.ext htw⟩⟩).trans (ssPermEquivSSWord n).symm

theorem ssPermEquivSSWord_binaryTreeToSS (n : ℕ)
    (t : {t : BinaryTree Unit // t.numNodes = n}) :
    (ssPermEquivSSWord n (binaryTreeToSS n t)).1 = binaryTreeToSSWord t.1 := by
  rw [binaryTreeToSS, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl

/-- `binaryTreeToSS` sends `BinaryTree.leftPathLength` to `permRmax`. -/
theorem permRmax_binaryTreeToSS (n : ℕ) (t : {t : BinaryTree Unit // t.numNodes = n}) :
    permRmax (binaryTreeToSS n t).1 = t.1.leftPathLength := by
  rw [permRmax_eq_wordRmax_ssPermEquivSSWord, ssPermEquivSSWord_binaryTreeToSS,
    leftPathLength_eq_wordRmax_binaryTreeToSSWord]

private theorem numNodes_mem_rightSubtrees_lt {l r : BinaryTree Unit} {u : Unit}
    {s : BinaryTree Unit} (hs : s ∈ l.rightSubtreesAlongLeftSpine) :
    s.numNodes < (BinaryTree.node u l r).numNodes := by
  have hle : s.numNodes ≤ (l.rightSubtreesAlongLeftSpine.map BinaryTree.numNodes).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hs)
  have hsum := BinaryTree.sum_numNodes_rightSubtreesAlongLeftSpine l
  simp only [BinaryTree.numNodes]; omega

/-- Modified recursive bijection $h^+$ sending an unlabeled planar binary tree `t` to a $0$-based
$231$-avoiding word whose `wordMnd` equals `t.leftSegmentHalfSum` ($X(T)$). -/
def binaryTreeToSSPlusWord : BinaryTree Unit → List ℕ
  | .nil => []
  | .node u l r =>
    have hr_lt : r.numNodes < (BinaryTree.node u l r).numNodes := by simp [BinaryTree.numNodes]
    binaryTreeToSSPlusWord r ++ [r.numNodes + l.numNodes] ++
      (ofLdrBlocks (l.rightSubtreesAlongLeftSpine.attach.map fun ⟨s, hs⟩ ↦
        have hs_lt : s.numNodes < (BinaryTree.node u l r).numNodes :=
          numNodes_mem_rightSubtrees_lt hs
        binaryTreeToSSPlusWord s)).map (· + r.numNodes)
termination_by t => t.numNodes
decreasing_by all_goals assumption

@[simp] theorem binaryTreeToSSPlusWord_nil : binaryTreeToSSPlusWord .nil = [] := by
  simp [binaryTreeToSSPlusWord]

@[simp] theorem binaryTreeToSSPlusWord_node (u : Unit) (l r : BinaryTree Unit) :
    binaryTreeToSSPlusWord (.node u l r) =
      binaryTreeToSSPlusWord r ++ [r.numNodes + l.numNodes] ++
        (ofLdrBlocks (l.rightSubtreesAlongLeftSpine.map binaryTreeToSSPlusWord)).map
          (· + r.numNodes) := by
  conv_lhs => unfold binaryTreeToSSPlusWord
  have hmap : (l.rightSubtreesAlongLeftSpine.attach.map fun s ↦ binaryTreeToSSPlusWord s.1) =
      l.rightSubtreesAlongLeftSpine.map binaryTreeToSSPlusWord := by simp
  rw [hmap]

@[simp] theorem length_binaryTreeToSSPlusWord (t : BinaryTree Unit) :
    (binaryTreeToSSPlusWord t).length = t.numNodes := by
  suffices h : ∀ n : ℕ, ∀ b : BinaryTree Unit, b.numNodes = n →
      (binaryTreeToSSPlusWord b).length = b.numNodes from h t.numNodes t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b hbn
    cases b with
    | nil => simp
    | node u l r =>
      have hr := ih r.numNodes (by rw [← hbn]; simp [BinaryTree.numNodes]) r rfl
      have hsum : sumLengths (l.rightSubtreesAlongLeftSpine.map binaryTreeToSSPlusWord) =
          (l.rightSubtreesAlongLeftSpine.map BinaryTree.numNodes).sum := by
        rw [sumLengths_def, List.map_map]
        exact congrArg List.sum (List.map_congr_left fun s hs ↦
          ih s.numNodes (hbn ▸ numNodes_mem_rightSubtrees_lt (u := u) (r := r) hs) s rfl)
      have hlnodes : l.leftPathLength +
          sumLengths (l.rightSubtreesAlongLeftSpine.map binaryTreeToSSPlusWord) = l.numNodes := by
        rw [hsum, Nat.add_comm, BinaryTree.sum_numNodes_rightSubtreesAlongLeftSpine]
      simp only [binaryTreeToSSPlusWord_node, List.length_append, List.length_singleton,
        List.length_map, length_ofLdrBlocks, BinaryTree.length_rightSubtreesAlongLeftSpine,
        hr, hlnodes, BinaryTree.numNodes]
      omega

private theorem length_ofLdrBlocks_rightSubtrees (l : BinaryTree Unit) :
    (ofLdrBlocks (l.rightSubtreesAlongLeftSpine.map binaryTreeToSSPlusWord)).length =
      l.numNodes := by
  have hsum : sumLengths (l.rightSubtreesAlongLeftSpine.map binaryTreeToSSPlusWord) =
      (l.rightSubtreesAlongLeftSpine.map BinaryTree.numNodes).sum := by
    rw [sumLengths_def, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun s _ ↦ length_binaryTreeToSSPlusWord s)
  rw [length_ofLdrBlocks, List.length_map, hsum, BinaryTree.length_rightSubtreesAlongLeftSpine,
    Nat.add_comm, BinaryTree.sum_numNodes_rightSubtreesAlongLeftSpine]

/-- `binaryTreeToSSPlusWord t` is always a $0$-based stack-sortable word. -/
theorem isSSWord_binaryTreeToSSPlusWord (t : BinaryTree Unit) :
    IsSSWord (binaryTreeToSSPlusWord t) := by
  suffices h : ∀ n : ℕ, ∀ b : BinaryTree Unit, b.numNodes = n →
      IsSSWord (binaryTreeToSSPlusWord b) from h t.numNodes t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b hbn
    cases b with
    | nil => simp
    | node u l r =>
      have hr := ih r.numNodes (by rw [← hbn]; simp [BinaryTree.numNodes]) r rfl
      have hCs : ∀ C ∈ l.rightSubtreesAlongLeftSpine.map binaryTreeToSSPlusWord, IsSSWord C :=
        fun C hC ↦ by
          rcases List.mem_map.mp hC with ⟨s, hs, rfl⟩
          exact ih s.numNodes (hbn ▸ numNodes_mem_rightSubtrees_lt (u := u) (r := r) hs) s rfl
      have h := isSSWord_append_max_map hr (isSSWord_ofLdrBlocks hCs)
      rwa [length_binaryTreeToSSPlusWord, length_ofLdrBlocks_rightSubtrees,
        ← binaryTreeToSSPlusWord_node u l r] at h

/-- Connection between the right block of `binaryTreeToSSPlusWord` and `wordBijectionG`:
`ofLdrBlocks (l.rightSubtreesAlongLeftSpine.map binaryTreeToSSPlusWord)` equals `wordBijectionG`
applied to `ofRmaxBlocks (l.rightSubtreesAlongLeftSpine.map binaryTreeToSSPlusWord)`. -/
theorem ofLdrBlocks_map_eq_wordBijectionG_ofRmaxBlocks (l : BinaryTree Unit) :
    ofLdrBlocks (l.rightSubtreesAlongLeftSpine.map binaryTreeToSSPlusWord) =
      wordBijectionG (ofRmaxBlocks (l.rightSubtreesAlongLeftSpine.map binaryTreeToSSPlusWord)) := by
  rw [wordBijectionG_def, toRmaxBlocks_ofRmaxBlocks]
  intro C hC; rcases List.mem_map.mp hC with ⟨s, _, rfl⟩
  exact isSSWord_binaryTreeToSSPlusWord s

/-- Key statistic theorem: `wordMnd (binaryTreeToSSPlusWord t)` equals `t.leftSegmentHalfSum`
($X(T)$), proved by induction via the parity of `l.leftPathLength` (equivalently
`Even (node u l r).leftPathLength`). -/
theorem wordMnd_binaryTreeToSSPlusWord (t : BinaryTree Unit) :
    wordMnd (binaryTreeToSSPlusWord t) = t.leftSegmentHalfSum := by
  suffices h : ∀ n : ℕ, ∀ b : BinaryTree Unit, b.numNodes = n →
      wordMnd (binaryTreeToSSPlusWord b) = b.leftSegmentHalfSum from h t.numNodes t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b hbn
    cases b with
    | nil => simp
    | node u l r =>
      let Cs := l.rightSubtreesAlongLeftSpine.map binaryTreeToSSPlusWord
      let B := ofLdrBlocks Cs
      have hCs : ∀ C ∈ Cs, IsSSWord C := fun C hC ↦ by
        rcases List.mem_map.mp hC with ⟨s, _, rfl⟩; exact isSSWord_binaryTreeToSSPlusWord s
      have hBss : IsSSWord B := isSSWord_ofLdrBlocks hCs
      have hBlen : B.length = l.numNodes := length_ofLdrBlocks_rightSubtrees l
      have hBldr : wordLdr B = l.leftPathLength := by
        rw [wordLdr_ofLdrBlocks hCs, List.length_map, BinaryTree.length_rightSubtreesAlongLeftSpine]
      have hBmnd : wordMnd B = l.leftSegmentHalfSum := by
        rw [wordMnd_ofLdrBlocks hCs, List.length_map,
          BinaryTree.length_rightSubtreesAlongLeftSpine,
          BinaryTree.leftSegmentHalfSum_eq_div_two_add_sum l, List.map_map]
        exact congrArg (l.leftPathLength / 2 + ·) (congrArg List.sum (List.map_congr_left
          fun s hs ↦ ih s.numNodes
            (hbn ▸ numNodes_mem_rightSubtrees_lt (u := u) (r := r) hs) s rfl))
      have hrmnd := ih r.numNodes (by rw [← hbn]; simp [BinaryTree.numNodes]) r rfl
      let A := binaryTreeToSSPlusWord r
      let m := r.numNodes + l.numNodes
      let B' := B.map (· + r.numNodes)
      have hsmono := strictMono_add_right r.numNodes
      have hB'lt : ∀ y ∈ B', y < m := fun y hy ↦ by
        rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩; have := hBss.lt_length hz; omega
      have hmB' : wordMnd (m :: B') =
          l.leftSegmentHalfSum + if Even (BinaryTree.node u l r).leftPathLength then 1 else 0 := by
        have hpar : Odd l.leftPathLength ↔ Even (BinaryTree.node u l r).leftPathLength := by
          rw [BinaryTree.leftPathLength_node, Nat.add_comm, Nat.even_add_one, Nat.not_even_iff_odd]
        rw [wordMnd_cons_max hB'lt, wordMnd_map_of_strictMono hsmono,
          wordLdr_map_of_strictMono hsmono, hBmnd, hBldr]
        simp only [hpar]
      have hfold : binaryTreeToSSPlusWord (.node u l r) = A ++ (m :: B') := by
        simp [A, m, B', B, Cs]
      rw [hfold, BinaryTree.leftSegmentHalfSum_node_even]
      by_cases hAnil : A = []
      · have hr0 : r.leftSegmentHalfSum = 0 := by rw [← hrmnd]; simp [A, hAnil]
        rw [hAnil, List.nil_append, hmB', hr0, Nat.add_zero]
      · have hlast_le : A.getLast hAnil ≤ (m :: B').head (by simp) := by
          have hlt : A.getLast hAnil < r.numNodes := by
            simpa [A, length_binaryTreeToSSPlusWord] using
              (isSSWord_binaryTreeToSSPlusWord r).lt_length (List.getLast_mem hAnil)
          simp [m]; omega
        rw [wordMnd_append_of_le hAnil (by simp) hlast_le, hrmnd, hmB']; omega

private theorem splitMax_binaryTreeToSSPlusWord_node (l r : BinaryTree Unit) :
    (binaryTreeToSSPlusWord (.node () l r)).splitMax =
      (binaryTreeToSSPlusWord r, some (r.numNodes + l.numNodes),
        (ofLdrBlocks (l.rightSubtreesAlongLeftSpine.map binaryTreeToSSPlusWord)).map
          (· + r.numNodes)) := by
  have hCs : ∀ C ∈ l.rightSubtreesAlongLeftSpine.map binaryTreeToSSPlusWord, IsSSWord C :=
    fun C hC ↦ by
      rcases List.mem_map.mp hC with ⟨s, _, rfl⟩; exact isSSWord_binaryTreeToSSPlusWord s
  have h := splitMax_ssConcat (isSSWord_binaryTreeToSSPlusWord r) (isSSWord_ofLdrBlocks hCs)
  rwa [length_binaryTreeToSSPlusWord, length_ofLdrBlocks_rightSubtrees,
    ← binaryTreeToSSPlusWord_node () l r] at h

/-- `binaryTreeToSSPlusWord` is injective on planar binary trees. -/
theorem binaryTreeToSSPlusWord_injective : Function.Injective binaryTreeToSSPlusWord := by
  suffices h : ∀ n : ℕ, ∀ t₁ t₂ : BinaryTree Unit, t₁.numNodes = n →
      binaryTreeToSSPlusWord t₁ = binaryTreeToSSPlusWord t₂ → t₁ = t₂ from
    fun t₁ t₂ heq ↦ h t₁.numNodes t₁ t₂ rfl heq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t₁ t₂ ht1 heq
    cases t₁ with
    | nil =>
      exact (eq_nil_of_numNodes_eq_zero
        (by simpa [length_binaryTreeToSSPlusWord] using congrArg List.length heq.symm)).symm
    | node u₁ l₁ r₁ =>
      cases t₂ with
      | nil => have hlen := congrArg List.length heq; simp [length_binaryTreeToSSPlusWord] at hlen
      | node u₂ l₂ r₂ =>
        cases u₁; cases u₂
        have hs1 := splitMax_binaryTreeToSSPlusWord_node l₁ r₁
        rw [heq, splitMax_binaryTreeToSSPlusWord_node l₂ r₂] at hs1
        rcases Prod.mk.inj hs1 with ⟨hr, h2⟩
        rcases Prod.mk.inj h2 with ⟨_, hBmap⟩
        obtain rfl := ih r₁.numNodes (by rw [← ht1]; simp [BinaryTree.numNodes]) r₁ r₂ rfl hr.symm
        have hCs : ∀ l : BinaryTree Unit,
            ∀ C ∈ l.rightSubtreesAlongLeftSpine.map binaryTreeToSSPlusWord, IsSSWord C :=
          fun l C hC ↦ by
            rcases List.mem_map.mp hC with ⟨s, _, rfl⟩; exact isSSWord_binaryTreeToSSPlusWord s
        have hlist_eq := ofLdrBlocks_injective (hCs l₁) (hCs l₂)
          (List.map_injective_iff.mpr (injective_add_right r₁.numNodes) hBmap.symm)
        have hrs_eq : l₁.rightSubtreesAlongLeftSpine = l₂.rightSubtreesAlongLeftSpine := by
          refine List.ext_getElem (by simpa using congrArg List.length hlist_eq) fun i hi1 hi2 ↦ ?_
          have hget := congrArg (fun l ↦ l[i]?) hlist_eq
          simp only [List.getElem?_map, List.getElem?_eq_getElem hi1,
            List.getElem?_eq_getElem hi2, Option.map_some, Option.some.injEq] at hget
          exact ih _ (ht1 ▸ numNodes_mem_rightSubtrees_lt (u := ()) (r := r₁)
            (List.getElem_mem hi1)) _ _ rfl hget
        have hl_eq : l₁ = l₂ := by
          rw [← BinaryTree.ofLeftSpine_rightSubtreesAlongLeftSpine l₁,
            ← BinaryTree.ofLeftSpine_rightSubtreesAlongLeftSpine l₂, hrs_eq]
        subst hl_eq; rfl

/-- Equivalence $h^+$ between $n$-node planar binary trees and stack-sortable permutations
`ssPerm n` sending `BinaryTree.leftSegmentHalfSum` ($X(T)$) to `permMnd` ($\mathrm{MND}$). -/
noncomputable def binaryTreeToSSPlus (n : ℕ) :
    {t : BinaryTree Unit // t.numNodes = n} ≃ {ω : Perm (Fin n) // ω ∈ ssPerm n} := by
  let f : {t : BinaryTree Unit // t.numNodes = n} → {ω : Perm (Fin n) // ω ∈ ssPerm n} :=
    fun t ↦ (ssPermEquivSSWord n).symm
      ⟨binaryTreeToSSPlusWord t.1, isSSWord_binaryTreeToSSPlusWord t.1,
        (length_binaryTreeToSSPlusWord t.1).trans t.2⟩
  have hinj : Function.Injective f := fun t₁ t₂ h ↦ by
    have hval := congrArg (fun x ↦ (ssPermEquivSSWord n x).1) h
    simp only [f, Equiv.apply_symm_apply] at hval
    exact Subtype.ext (binaryTreeToSSPlusWord_injective hval)
  have _ : Finite {t : BinaryTree Unit // t.numNodes = n} :=
    Finite.of_equiv _ (binaryTreeToSS n).symm
  let _ : Fintype {t : BinaryTree Unit // t.numNodes = n} := Fintype.ofFinite _
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, Fintype.card_congr (binaryTreeToSS n)⟩)

theorem ssPermEquivSSWord_binaryTreeToSSPlus (n : ℕ)
    (t : {t : BinaryTree Unit // t.numNodes = n}) :
    (ssPermEquivSSWord n (binaryTreeToSSPlus n t)).1 = binaryTreeToSSPlusWord t.1 := by
  change (ssPermEquivSSWord n ((ssPermEquivSSWord n).symm
    ⟨binaryTreeToSSPlusWord t.1, isSSWord_binaryTreeToSSPlusWord t.1,
      (length_binaryTreeToSSPlusWord t.1).trans t.2⟩)).1 = binaryTreeToSSPlusWord t.1
  rw [Equiv.apply_symm_apply]

/-- `binaryTreeToSSPlus` sends `BinaryTree.leftSegmentHalfSum` ($X(T)$) to `permMnd`. -/
theorem permMnd_binaryTreeToSSPlus (n : ℕ) (t : {t : BinaryTree Unit // t.numNodes = n}) :
    permMnd (binaryTreeToSSPlus n t).1 = t.1.leftSegmentHalfSum := by
  rw [permMnd_eq_wordMnd_ssPermEquivSSWord, ssPermEquivSSWord_binaryTreeToSSPlus,
    wordMnd_binaryTreeToSSPlusWord]

/-- Explicit fiber bijection between $n$-node planar binary trees with $X(T) = k$ and
stack-sortable permutations of `Fin n` with $\mathrm{MND}(\pi) = k$. -/
noncomputable def binaryTree_X_mnd_equiv (n k : ℕ) :
    {t : BinaryTree Unit // t.numNodes = n ∧ t.leftSegmentHalfSum = k} ≃
      {ω : Perm (Fin n) // ω ∈ ssPerm n ∧ permMnd ω = k} where
  toFun t := ⟨(binaryTreeToSSPlus n ⟨t.1, t.2.1⟩).1, (binaryTreeToSSPlus n ⟨t.1, t.2.1⟩).2,
    (permMnd_binaryTreeToSSPlus n ⟨t.1, t.2.1⟩).trans t.2.2⟩
  invFun ω := ⟨((binaryTreeToSSPlus n).symm ⟨ω.1, ω.2.1⟩).1,
    ((binaryTreeToSSPlus n).symm ⟨ω.1, ω.2.1⟩).2, by
      have h := permMnd_binaryTreeToSSPlus n ((binaryTreeToSSPlus n).symm ⟨ω.1, ω.2.1⟩)
      rw [Equiv.apply_symm_apply] at h; exact h.symm.trans ω.2.2⟩
  left_inv t := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val (Equiv.symm_apply_apply (binaryTreeToSSPlus n) ⟨t.1, t.2.1⟩)
  right_inv ω := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val (Equiv.apply_symm_apply (binaryTreeToSSPlus n) ⟨ω.1, ω.2.1⟩)

@[simp] theorem binaryTree_X_mnd_equiv_apply_val (n k : ℕ)
    (t : {t : BinaryTree Unit // t.numNodes = n ∧ t.leftSegmentHalfSum = k}) :
    (binaryTree_X_mnd_equiv n k t).1 = (binaryTreeToSSPlus n ⟨t.1, t.2.1⟩).1 := by
  unfold binaryTree_X_mnd_equiv; rfl

/-- Bijection between full binary ordered trees with `2 * n` edges and left-edge segment half-sum
$X(T) = k$ and stack-sortable permutations of `Fin n` with $\mathrm{MND}(\pi) = k$. -/
noncomputable def fullBinaryTree_X_mnd_equiv (n k : ℕ) :
    {t : OrderedTree Unit //
      t.IsFullBinary ∧ t.directedEdges.length = 2 * n ∧
        (OrderedTree.ofFullBinary t).leftSegmentHalfSum = k} ≃
      {ω : Perm (Fin n) // ω ∈ ssPerm n ∧ permMnd ω = k} :=
  ({ toFun := fun t ↦ ⟨OrderedTree.ofFullBinary t.1, by
       have heq := OrderedTree.toOrderedFullTree_ofFullBinary t.2.1
       have hlen := BinaryTree.directedEdges_length_toOrderedFullTree (OrderedTree.ofFullBinary t.1)
       rw [heq, t.2.2.1] at hlen; omega, t.2.2.2⟩
     invFun := fun b ↦ ⟨b.1.toOrderedFullTree, b.1.isFullBinary_toOrderedFullTree, by
       rw [BinaryTree.directedEdges_length_toOrderedFullTree, b.2.1], by
       rw [OrderedTree.ofFullBinary_toOrderedFullTree]; exact b.2.2⟩
     left_inv := fun t ↦ Subtype.ext (OrderedTree.toOrderedFullTree_ofFullBinary t.2.1)
     right_inv := fun b ↦ Subtype.ext (OrderedTree.ofFullBinary_toOrderedFullTree b.1) } :
    {t : OrderedTree Unit //
      t.IsFullBinary ∧ t.directedEdges.length = 2 * n ∧
        (OrderedTree.ofFullBinary t).leftSegmentHalfSum = k} ≃
      {b : BinaryTree Unit // b.numNodes = n ∧ b.leftSegmentHalfSum = k}).trans
    (binaryTree_X_mnd_equiv n k)

/-- Equinumerosity of stack-sortable permutations of `Fin n` having `permMnd ω = k` with $n$-node
planar binary trees having `leftSegmentHalfSum = k`. -/
theorem card_ssPerm_filter_permMnd_eq (n k : ℕ) :
    ((ssPerm n).filter fun ω ↦ permMnd ω = k).card =
      ((BinaryTree.treesOfNumNodesEq n).filter
        fun t : BinaryTree Unit ↦ t.leftSegmentHalfSum = k).card := by
  classical
  rw [← Fintype.card_coe ((ssPerm n).filter fun ω ↦ permMnd ω = k),
    ← Fintype.card_coe ((BinaryTree.treesOfNumNodesEq n).filter
      fun t : BinaryTree Unit ↦ t.leftSegmentHalfSum = k)]
  exact Fintype.card_congr ((Equiv.subtypeEquivRight fun _ ↦ by simp).trans
    ((binaryTree_X_mnd_equiv n k).symm.trans (Equiv.subtypeEquivRight fun _ ↦ by simp)))

end BinaryTreeBijections

section BenchmarkAndCounterexamples

/-- Six-node planar binary tree whose full-binary ordered-tree image has `12` edges, left-path
length `3`, and left-segment half-sum `2`. -/
def figure1Tree : BinaryTree Unit :=
  .node () (.node () (.node () .nil .nil) (.node () (.node () .nil .nil) .nil))
    (.node () .nil .nil)

/-- Concrete verification of `figure1Tree` (`6` internal nodes, `12` full-binary edges):
`binaryTreeToSSWord` gives `[0, 5, 2, 1, 4, 3]` ($163254$ in $1$-based ranks) with
`wordRmax = 3 = leftPathLength`, while `binaryTreeToSSPlusWord` gives `[0, 5, 4, 1, 3, 2]`
($165243$ in $1$-based ranks) with `wordMnd = 2 = leftSegmentHalfSum`. -/
theorem figure1_benchmark :
    figure1Tree.numNodes = 6 ∧
      figure1Tree.leftPathLength = 3 ∧
      figure1Tree.leftSegmentHalfSum = 2 ∧
      binaryTreeToSSWord figure1Tree = [0, 5, 2, 1, 4, 3] ∧
      wordRmax (binaryTreeToSSWord figure1Tree) = 3 ∧
      binaryTreeToSSPlusWord figure1Tree = [0, 5, 4, 1, 3, 2] ∧
      wordMnd (binaryTreeToSSPlusWord figure1Tree) = 2 := by
  have hex : figure1Tree =
      .node () (.node () (.node () .nil .nil) (.node () (.node () .nil .nil) .nil))
        (.node () .nil .nil) := rfl
  have hw1 : binaryTreeToSSWord figure1Tree = [0, 5, 2, 1, 4, 3] := by decide
  have hw2 : binaryTreeToSSPlusWord figure1Tree = [0, 5, 4, 1, 3, 2] := by rw [hex]; simp
  rw [← leftPathLength_eq_wordRmax_binaryTreeToSSWord, wordMnd_binaryTreeToSSPlusWord, hw1, hw2]
  decide

/-- Concrete $5$-node ($10$-edge) counterexample showing that applying $A \, n \, B \mapsto
A \, n \, g(B)$ only at the root gives `[3, 0, 2, 1, 4]` ($41325$) with `wordMnd = 2`, whereas
$X(T) = 1 = \mathrm{MND}(h^+(T))$ under `binaryTreeToSSPlusWord`. -/
theorem binaryTree_nonrecursive_hPlus_counterexample :
    let u1 : BinaryTree Unit := .node () .nil .nil
    let r : BinaryTree Unit := .node () (.node () u1 u1) .nil
    let t : BinaryTree Unit := .node () .nil r
    let wTop : List ℕ :=
      binaryTreeToSSWord r ++ [r.numNodes] ++
        (wordBijectionG (binaryTreeToSSWord .nil)).map (· + r.numNodes)
    t.numNodes = 5 ∧ t.leftSegmentHalfSum = 1 ∧ wTop = [3, 0, 2, 1, 4] ∧
      wordMnd wTop = 2 ∧ wordMnd (binaryTreeToSSPlusWord t) = 1 := by
  dsimp only
  rw [wordMnd_binaryTreeToSSPlusWord]
  simp only [binaryTreeToSSWord_nil, wordBijectionG_nil, List.map_nil, List.append_nil]
  have hw : (let u1 : BinaryTree Unit := .node () .nil .nil
      let r : BinaryTree Unit := .node () (.node () u1 u1) .nil
      binaryTreeToSSWord r ++ [r.numNodes]) = [3, 0, 2, 1, 4] := by decide
  rw [hw]
  refine ⟨by decide, by decide, rfl, by simp, by decide⟩

/-- Concrete $6$-node ($12$-edge) counterexample showing that naive node-by-node recursion
$h^+(T_R) \, n \, g(h^+(T_L))$ alters `wordRmax` on the $5$-node left subtree $T_L$ (`4` vs `3`)
and gives `[5, 4, 2, 1, 0, 3]` ($653214$) with `wordMnd = 2`, whereas $X(T) = 3 =
\mathrm{MND}(h^+(T))$ under `binaryTreeToSSPlusWord`. -/
theorem binaryTree_nodeRecursive_hPlus_counterexample :
    let u1 : BinaryTree Unit := .node () .nil .nil
    let l4 : BinaryTree Unit := .node () u1 (.node () u1 .nil)
    let l5 : BinaryTree Unit := .node () l4 .nil
    let t : BinaryTree Unit := .node () l5 .nil
    let w5 : List ℕ := [4] ++ wordBijectionG (binaryTreeToSSPlusWord l4)
    let w6 : List ℕ := [5] ++ wordBijectionG w5
    t.numNodes = 6 ∧ t.leftSegmentHalfSum = 3 ∧ w6 = [5, 4, 2, 1, 0, 3] ∧
      wordMnd w6 = 2 ∧ wordMnd (binaryTreeToSSPlusWord t) = 3 := by
  dsimp only
  have hdec1 : ∀ C ∈ ([[1, 0], []] : List (List ℕ)), IsSSWord C := by decide
  have hdec2 : ∀ C ∈ ([[], [], [0], []] : List (List ℕ)), IsSSWord C := by decide
  have hl4 : binaryTreeToSSPlusWord
      (.node () (.node () .nil .nil) (.node () (.node () .nil .nil) .nil)) =
        ofRmaxBlocks [[1, 0], []] := by simp
  have hg4 : wordBijectionG (ofRmaxBlocks [[1, 0], []]) = [3, 0, 2, 1] := by
    rw [wordBijectionG_def, toRmaxBlocks_ofRmaxBlocks hdec1]; simp
  have hr5 : ([4, 3, 0, 2, 1] : List ℕ) = ofRmaxBlocks [[], [], [0], []] := by simp
  have hg5 : wordBijectionG (ofRmaxBlocks [[], [], [0], []]) = [4, 2, 1, 0, 3] := by
    rw [wordBijectionG_def, toRmaxBlocks_ofRmaxBlocks hdec2]; simp
  rw [hl4, hg4]
  change _ ∧ _ ∧ ([5] ++ wordBijectionG [4, 3, 0, 2, 1] = [5, 4, 2, 1, 0, 3]) ∧
    wordMnd ([5] ++ wordBijectionG [4, 3, 0, 2, 1]) = 2 ∧ _
  rw [hr5, hg5, wordMnd_binaryTreeToSSPlusWord]
  refine ⟨by decide, by decide, rfl, by simp, by decide⟩

end BenchmarkAndCounterexamples

end Papers.arxiv_2310_17236
end
