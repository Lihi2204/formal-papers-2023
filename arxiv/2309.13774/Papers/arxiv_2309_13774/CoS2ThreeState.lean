module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Kozik, "Combinatorial summation of
   Feynman diagrams: Equation of state of the 2D SU(N) Hubbard model", arXiv:2309.13774 (v4),
   https://arxiv.org/abs/2309.13774, DOI: https://doi.org/10.1038/s41467-024-52000-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13774.CoS2
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Ring

/-!
# 3-State CoS-2 Reduction with O(n^3 3^n) Complexity

Formalizes the 3-state CoS-2 layered DAG (`main.tex`, line 102;
`Fig_FLOP.pdf` panel a) for `N = 1`: pair-visit counts (`Fin n → Fin 3`), continuing steps
allowing `v = head`, and the walk-step sequence sum expansion
(`cos2ThreeGraph_totalVal_eq_sum_walks`). See `CoS2ThreePool`, `CoS2ThreeInvolution`, and
`CoS2ThreeEval` for the sign-reversing involution, connected-sum evaluation, and complexity bounds.

## Source correspondence

- `main.tex` (`\label{subsec:approach2}`, line 102)
- `Fig_FLOP.pdf` (panel a)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_13774

public section

/-! ### Interaction-line indexing (`Fin n` pairs for any `P : Pairing n`) -/

private def pairMinVerts {n : ℕ} (P : Pairing n) : List (Fin (2 * n)) :=
  (List.finRange (2 * n)).filter (fun x : Fin (2 * n) ↦ decide (x < P.bar x))

private theorem pairMinVerts_nodup {n : ℕ} (P : Pairing n) : (pairMinVerts P).Nodup :=
  (List.nodup_finRange (2 * n)).filter _

private theorem pairMinVerts_length {n : ℕ} (P : Pairing n) : (pairMinVerts P).length = n := by
  let s₁ := Finset.univ.filter (fun x : Fin (2 * n) ↦ x < P.bar x)
  let s₂ := Finset.univ.filter (fun x : Fin (2 * n) ↦ P.bar x < x)
  have hfs : (pairMinVerts P).toFinset = s₁ := by ext x; simp [pairMinVerts, s₁]
  have hcard : s₁.card = s₂.card := Finset.card_bij (fun x _ ↦ P.bar x)
    (fun x hx ↦ by
      simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and, P.bar_bar] at hx ⊢
      exact hx)
    (fun _ _ _ _ h ↦ P.bar_injective h)
    (fun y hy ↦ ⟨P.bar y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [s₂] using hy⟩,
      P.bar_bar y⟩)
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun x h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : s₁ ∪ s₂ = Finset.univ := by
    ext x; simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; exact lt_or_gt_of_ne (P.no_fixed x).symm
  have hsum : s₁.card + s₂.card = 2 * n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rw [← List.toFinset_card_of_nodup (pairMinVerts_nodup P), hfs]; omega

private theorem min_bar_mem {n : ℕ} (P : Pairing n) (v : Fin (2 * n)) :
    min v (P.bar v) ∈ pairMinVerts P := by
  refine List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ?_⟩
  rcases lt_or_gt_of_ne (P.no_fixed v).symm with h | h
  · rwa [min_eq_left h.le]
  · rw [min_eq_right h.le, P.bar_bar]; exact h

/-- Canonical index in `Fin n` of the interaction line `{v, P.bar v}`. -/
def pairIdx {n : ℕ} (P : Pairing n) (v : Fin (2 * n)) : Fin n :=
  ⟨(pairMinVerts P).idxOf (min v (P.bar v)),
    lt_of_lt_of_eq (List.idxOf_lt_length_iff.mpr (min_bar_mem P v)) (pairMinVerts_length P)⟩

/-- Ordered endpoint pair `(u, P.bar u)` (`u < P.bar u`) of interaction line `p : Fin n`. -/
def pairVerts {n : ℕ} (P : Pairing n) (p : Fin n) : Fin (2 * n) × Fin (2 * n) :=
  let u := (pairMinVerts P)[p.val]'(by rw [pairMinVerts_length P]; exact p.isLt)
  (u, P.bar u)

@[simp] theorem pairIdx_bar {n : ℕ} (P : Pairing n) (v : Fin (2 * n)) :
    pairIdx P (P.bar v) = pairIdx P v := by dsimp only [pairIdx]; congr 2; rw [P.bar_bar, min_comm]

theorem pairVerts_ne {n : ℕ} (P : Pairing n) (p : Fin n) :
    (pairVerts P p).1 ≠ (pairVerts P p).2 := (P.no_fixed _).symm

@[simp] theorem pairIdx_pairVerts_fst {n : ℕ} (P : Pairing n) (p : Fin n) :
    pairIdx P (pairVerts P p).1 = p := by
  dsimp only [pairIdx, pairVerts]; apply Fin.ext
  have hlt : p.val < (pairMinVerts P).length := by rw [pairMinVerts_length P]; exact p.isLt
  simp only [min_eq_left (decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem hlt)).2).le]
  exact (pairMinVerts_nodup P).idxOf_getElem p.val hlt

@[simp] theorem pairIdx_pairVerts_snd {n : ℕ} (P : Pairing n) (p : Fin n) :
    pairIdx P (pairVerts P p).2 = p := by
  dsimp only [pairVerts]; rw [pairIdx_bar]; exact pairIdx_pairVerts_fst P p

theorem pairIdx_mem_iff {n : ℕ} (P : Pairing n) (v : Fin (2 * n)) (p : Fin n) :
    pairIdx P v = p ↔ v = (pairVerts P p).1 ∨ v = (pairVerts P p).2 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl); exacts [pairIdx_pairVerts_fst P p,
    pairIdx_pairVerts_snd P p]⟩
  have hgetp : (pairVerts P p).1 = min v (P.bar v) := by
    dsimp only [pairVerts]; simp only [(congrArg Fin.val h).symm]; exact List.getElem_idxOf _
  rcases min_cases v (P.bar v) with ⟨hm, _⟩ | ⟨hm, _⟩
  · exact Or.inl (hgetp.trans hm).symm
  · exact Or.inr (by change v = P.bar (pairVerts P p).1; rw [hgetp, hm, P.bar_bar])

theorem pairIdx_eq_pairIdx_iff {n : ℕ} (P : Pairing n) (u v : Fin (2 * n)) :
    pairIdx P u = pairIdx P v ↔ u = v ∨ u = P.bar v := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl); exacts [rfl, pairIdx_bar P v]⟩
  rcases (pairIdx_mem_iff P v (pairIdx P v)).mp rfl with hv | hv <;>
    rcases (pairIdx_mem_iff P u (pairIdx P v)).mp h with h1 | h2
  · exact Or.inl (h1.trans hv.symm)
  · exact Or.inr (by dsimp only [pairVerts] at h2 hv ⊢; rw [h2, ← hv])
  · exact Or.inr (h1.trans (by
      have hb := congrArg P.bar hv; dsimp only [pairVerts] at hb
      rw [P.bar_bar] at hb; exact hb.symm))
  · exact Or.inl (h2.trans hv.symm)

theorem pairIdx_canonicalPairing {n : ℕ} (v : Fin (2 * n)) :
    pairIdx (canonicalPairing n) v =
      ⟨if v.val < n then v.val else v.val - n, by split_ifs <;> omega⟩ := by
  have hpm : (pairMinVerts (canonicalPairing n)).map Fin.val = List.range n := by
    have hfilt : ∀ x : Fin (2 * n),
        decide (x < (canonicalPairing n).bar x) = decide (x.val < n) := fun x ↦ by
      by_cases hx : x.val < n
      · simp only [hx, decide_true, decide_eq_true_eq, Fin.lt_def, canonicalPairing_bar_lt x hx]
        omega
      · simp only [hx, decide_false, decide_eq_false_iff_not, not_lt, Fin.le_def,
          canonicalPairing_bar_ge x (by omega)]; omega
    dsimp only [pairMinVerts]; simp_rw [hfilt]
    have hmap : ((List.finRange (2 * n)).filter (fun x ↦ decide (x.val < n))).map Fin.val =
        (List.range (2 * n)).filter (fun k ↦ decide (k < n)) := by
      rw [← show (List.finRange (2 * n)).map Fin.val = List.range (2 * n) from by simp,
        List.filter_map]; rfl
    rw [hmap, show 2 * n = n + n by omega, List.range_add, List.filter_append,
      List.filter_eq_self.mpr (fun k hk ↦ by simp only [List.mem_range] at hk; simp [hk]),
      List.filter_eq_nil_iff.mpr (fun k hk ↦ by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hk; simp),
      List.append_nil]
  have hget : ∀ p : Fin n, (pairVerts (canonicalPairing n) p).1.val = p.val := fun p ↦ by
    dsimp only [pairVerts]
    have h1 : ((pairMinVerts (canonicalPairing n)).map Fin.val)[p.val]? = (List.range n)[p.val]? :=
      by rw [hpm]
    rw [List.getElem?_eq_getElem (by rw [List.length_map, pairMinVerts_length]; exact p.isLt),
      List.getElem?_eq_getElem (by rw [List.length_range]; exact p.isLt)] at h1; simpa using h1
  rw [pairIdx_mem_iff]; by_cases hv : v.val < n
  · left; ext; simp [hv, hget]
  · rw [show (⟨if v.val < n then v.val else v.val - n, by split_ifs; omega⟩ : Fin n) =
      ⟨v.val - n, by omega⟩ from Fin.ext (by simp [hv])]
    right; ext; dsimp only [pairVerts]
    have hu := hget ⟨v.val - n, by omega⟩; dsimp only [pairVerts] at hu
    rw [canonicalPairing_bar_lt _ (by rw [hu]; omega), hu]; omega

/-! ### 3-state CoS-2 state, transition step, and layered DAG (`subsec:approach2`) -/

/-- 3-state CoS-2 node state `[h, e] ⊗ V` with visit counts `visits : Fin n → Fin 3`. -/
@[ext] structure CoS2ThreeState (n : ℕ) where
  /-- First vertex (head) of the current cycle. -/
  head : Fin (2 * n)
  /-- Current vertex within the current cycle. -/
  curr : Fin (2 * n)
  /-- Visit counts in `Fin 3` (`0`, `1`, `2`) for each interaction line `p : Fin n`. -/
  visits : Fin n → Fin 3
deriving DecidableEq

instance instFintypeCoS2ThreeState (n : ℕ) : Fintype (CoS2ThreeState n) :=
  Fintype.ofEquiv (Fin (2 * n) × Fin (2 * n) × (Fin n → Fin 3))
    { toFun := fun ⟨h, c, v⟩ ↦ ⟨h, c, v⟩, invFun := fun s ↦ ⟨s.head, s.curr, s.visits⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Node type of the 3-state CoS-2 layered DAG (`none` denotes the terminal `result` node). -/
abbrev CoS2ThreeNode (n : ℕ) := Option (CoS2ThreeState n)

/-- Count of vertices in list `l` belonging to interaction line `p`. -/
def pairCount {n : ℕ} (P : Pairing n) (l : List (Fin (2 * n))) (p : Fin n) : ℕ :=
  l.countP (fun v ↦ pairIdx P v == p)

@[simp] theorem pairCount_nil {n : ℕ} (P : Pairing n) (p : Fin n) : pairCount P [] p = 0 := by
  simp [pairCount]
@[simp] theorem pairCount_cons {n : ℕ} (P : Pairing n) (v : Fin (2 * n))
    (l : List (Fin (2 * n))) (p : Fin n) :
    pairCount P (v :: l) p = (if pairIdx P v = p then 1 else 0) + pairCount P l p := by
  simp only [pairCount, List.countP_cons, beq_iff_eq]; omega
theorem pairCount_singleton {n : ℕ} (P : Pairing n) (v : Fin (2 * n)) (p : Fin n) :
    pairCount P [v] p = if pairIdx P v = p then 1 else 0 := by simp
@[simp] theorem pairCount_append {n : ℕ} (P : Pairing n) (l₁ l₂ : List (Fin (2 * n)))
    (p : Fin n) : pairCount P (l₁ ++ l₂) p = pairCount P l₁ p + pairCount P l₂ p := by
  simp [pairCount, List.countP_append]
theorem pairCount_perm {n : ℕ} (P : Pairing n) {l₁ l₂ : List (Fin (2 * n))} (h : l₁.Perm l₂)
    (p : Fin n) : pairCount P l₁ p = pairCount P l₂ p := h.countP_eq _
theorem sum_pairCount {n : ℕ} (P : Pairing n) :
    ∀ (l : List (Fin (2 * n))), (∑ p : Fin n, pairCount P l p) = l.length
  | [] => by simp
  | v :: l => by
    simp only [pairCount_cons, List.length_cons, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, sum_pairCount P l]; omega
theorem pairCount_eq_zero_iff {n : ℕ} (P : Pairing n) (l : List (Fin (2 * n))) (p : Fin n) :
    pairCount P l p = 0 ↔ ∀ v ∈ l, pairIdx P v ≠ p := by simp [pairCount, List.countP_eq_zero]
theorem one_le_pairCount_iff {n : ℕ} (P : Pairing n) (l : List (Fin (2 * n))) (p : Fin n) :
    1 ≤ pairCount P l p ↔ ∃ v ∈ l, pairIdx P v = p := by
  have h := pairCount_eq_zero_iff P l p
  exact ⟨fun h1 ↦ by by_contra hno; push Not at hno; have := h.mpr hno; omega,
    fun ⟨v, hv, hp⟩ ↦ by by_contra h0; exact h.mp (by omega) v hv hp⟩

/-- Picks the smallest interaction line `p : Fin n` with natural-number count `1`, or `none`. -/
def nextPair? {n : ℕ} (cnt : Fin n → ℕ) : Option (Fin n) :=
  let avail := Finset.univ.filter (fun p : Fin n ↦ cnt p = 1)
  if h : avail.Nonempty then some (avail.min' h) else none

theorem nextPair?_eq_none_iff {n : ℕ} (cnt : Fin n → ℕ) :
    nextPair? cnt = none ↔ ∀ p : Fin n, cnt p ≠ 1 := by
  dsimp only [nextPair?]; split_ifs with h
  · obtain ⟨p, hp⟩ := h; rw [Finset.mem_filter] at hp
    exact iff_of_false (by simp) fun hall ↦ hall p hp.2
  · exact iff_of_true rfl fun p hp ↦ h ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩

theorem nextPair?_eq_some_iff {n : ℕ} (cnt : Fin n → ℕ) (p : Fin n) :
    nextPair? cnt = some p ↔ cnt p = 1 ∧ ∀ q : Fin n, cnt q = 1 → p ≤ q := by
  dsimp only [nextPair?]; split_ifs with h
  · simp only [Option.some.injEq]; have hm := Finset.mem_filter.mp (Finset.min'_mem _ h)
    refine ⟨fun h' ↦ ?_, fun ⟨hp, hmin⟩ ↦ ?_⟩
    · subst h'
      exact ⟨hm.2, fun q hq ↦ Finset.min'_le _ q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)⟩
    · exact le_antisymm
        (Finset.min'_le _ p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)) (hmin _ hm.2)
  · exact iff_of_false (by simp) fun ⟨hp, _⟩ ↦
      h ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩

/-- Picks the smallest interaction line `p : Fin n` with `(visits p).val = 1`, or `none`. -/
def cos2ThreeNextPair? {n : ℕ} (visits : Fin n → Fin 3) : Option (Fin n) :=
  nextPair? (fun p ↦ (visits p).val)
theorem cos2ThreeNextPair?_eq_none_iff {n : ℕ} (visits : Fin n → Fin 3) :
    cos2ThreeNextPair? visits = none ↔ ∀ p : Fin n, (visits p).val ≠ 1 := nextPair?_eq_none_iff _
theorem cos2ThreeNextPair?_eq_some_iff {n : ℕ} (visits : Fin n → Fin 3) (p : Fin n) :
    cos2ThreeNextPair? visits = some p ↔
      (visits p).val = 1 ∧ ∀ q : Fin n, (visits q).val = 1 → p ≤ q := nextPair?_eq_some_iff _ p

/-- Single transition step of the 3-state CoS-2 DAG: requires `(s.visits (pairIdx P v)).val < 2`.
Allows `v = s.head` when `isClose = false`; requires
`cos2ThreeNextPair? s.visits = some (pairIdx P v)` when `isClose = true`. -/
def cos2ThreeStep {n : ℕ} (P : Pairing n) (s : CoS2ThreeState n) (isClose : Bool)
    (v : Fin (2 * n)) : Option (CoS2ThreeState n) :=
  if hv : (s.visits (pairIdx P v)).val < 2 then
    let visits' :=
      Function.update s.visits (pairIdx P v) ⟨(s.visits (pairIdx P v)).val + 1, by omega⟩
    if isClose then
      if cos2ThreeNextPair? s.visits = some (pairIdx P v) then some ⟨v, v, visits'⟩ else none
    else some ⟨s.head, v, visits'⟩
  else none

theorem cos2ThreeStep_false_eq_some_iff {n : ℕ} (P : Pairing n) (s : CoS2ThreeState n)
    (v : Fin (2 * n)) (s' : CoS2ThreeState n) :
    cos2ThreeStep P s false v = some s' ↔
      ∃ hv : (s.visits (pairIdx P v)).val < 2, s' = ⟨s.head, v,
        Function.update s.visits (pairIdx P v) ⟨(s.visits (pairIdx P v)).val + 1, by omega⟩⟩ := by
  dsimp only [cos2ThreeStep]; by_cases hv : (s.visits (pairIdx P v)).val < 2 <;> simp [hv, eq_comm]

theorem cos2ThreeStep_true_eq_some_iff {n : ℕ} (P : Pairing n) (s : CoS2ThreeState n)
    (v : Fin (2 * n)) (s' : CoS2ThreeState n) :
    cos2ThreeStep P s true v = some s' ↔
      ∃ hv : (s.visits (pairIdx P v)).val < 2,
        cos2ThreeNextPair? s.visits = some (pairIdx P v) ∧ s' = ⟨v, v,
          Function.update s.visits (pairIdx P v) ⟨(s.visits (pairIdx P v)).val + 1, by omega⟩⟩ := by
  dsimp only [cos2ThreeStep]; by_cases hv : (s.visits (pairIdx P v)).val < 2
  · by_cases hn : cos2ThreeNextPair? s.visits = some (pairIdx P v) <;> simp [hv, hn, eq_comm]
  · simp [hv]

theorem cos2ThreeStep_curr {n : ℕ} (P : Pairing n) (s : CoS2ThreeState n) (b : Bool)
    (v : Fin (2 * n)) (s' : CoS2ThreeState n) (h : cos2ThreeStep P s b v = some s') :
    s'.curr = v := by
  cases b
  · obtain ⟨_, rfl⟩ := (cos2ThreeStep_false_eq_some_iff P s v s').mp h; rfl
  · obtain ⟨_, _, rfl⟩ := (cos2ThreeStep_true_eq_some_iff P s v s').mp h; rfl

theorem cos2ThreeStep_head {n : ℕ} (P : Pairing n) (s : CoS2ThreeState n) (b : Bool)
    (v : Fin (2 * n)) (s' : CoS2ThreeState n) (h : cos2ThreeStep P s b v = some s') :
    s'.head = if b then v else s.head := by
  cases b
  · obtain ⟨_, rfl⟩ := (cos2ThreeStep_false_eq_some_iff P s v s').mp h; rfl
  · obtain ⟨_, _, rfl⟩ := (cos2ThreeStep_true_eq_some_iff P s v s').mp h; rfl

/-- 3-state CoS-2 layered DAG (`main.tex:102`, `Fig_FLOP.pdf` panel a) for `N = 1`. -/
def cos2ThreeGraph (n : ℕ) (P : Pairing n) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : LayeredDAG (2 * n) (CoS2ThreeNode n) R where
  init x :=
    if hn : 0 < n then
      let v₀ : Fin (2 * n) := ⟨0, by omega⟩
      if x = some ⟨v₀, v₀, Function.update (fun _ ↦ 0) (pairIdx P v₀) 1⟩ then 1 else 0
    else if x = none then 1 else 0
  weight l a b :=
    if l.val + 1 < 2 * n then match a, b with
      | some s, some s' =>
        (if cos2ThreeStep P s false s'.curr = some s' then g s.curr s'.curr else 0) +
          (if cos2ThreeStep P s true s'.curr = some s' then -g s.curr s.head else 0)
      | _, _ => 0
    else match a, b with
      | some s, none => if ∀ p : Fin n, s.visits p = 2 then -g s.curr s.head else 0
      | _, _ => 0

theorem cos2ThreeGraph_init_def {n : ℕ} (P : Pairing n) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (x : CoS2ThreeNode n) :
    (cos2ThreeGraph n P g).init x =
      if hn : 0 < n then
        let v₀ : Fin (2 * n) := ⟨0, by omega⟩
        if x = some ⟨v₀, v₀, Function.update (fun _ ↦ 0) (pairIdx P v₀) 1⟩ then 1 else 0
      else if x = none then 1 else 0 := by rfl

theorem cos2ThreeGraph_weight_def {n : ℕ} (P : Pairing n) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (l : Fin (2 * n)) (a b : CoS2ThreeNode n) :
    (cos2ThreeGraph n P g).weight l a b =
      if l.val + 1 < 2 * n then match a, b with
        | some s, some s' =>
          (if cos2ThreeStep P s false s'.curr = some s' then g s.curr s'.curr else 0) +
            (if cos2ThreeStep P s true s'.curr = some s' then -g s.curr s.head else 0)
        | _, _ => 0
      else match a, b with
        | some s, none => if ∀ p : Fin n, s.visits p = 2 then -g s.curr s.head else 0
        | _, _ => 0 := by rfl

/-! ### Walk-step characterization and layered DAG evaluation -/

/-- Tail-cycle pair-selection condition for 3-state CoS-2 cycle lists. -/
@[expose] def IsCoS2ThreeTail {n : ℕ} (P : Pairing n) :
    (Fin n → ℕ) → List (List (Fin (2 * n))) → Prop
  | _, [] => True
  | cnt, c :: cs =>
    ∃ hc : c ≠ [], nextPair? cnt = some (pairIdx P (c.head hc)) ∧
      IsCoS2ThreeTail P (fun p ↦ cnt p + pairCount P c p) cs

private def IsCoS2ThreePrefix {n : ℕ} (hn : 0 < n) (P : Pairing n)
    (cs : List (List (Fin (2 * n)))) : Prop :=
  (∀ c ∈ cs, c ≠ []) ∧ (∀ p : Fin n, pairCount P cs.flatten p ≤ 2) ∧
  match cs with
  | [] => False
  | c₀ :: rest =>
    (∃ hc₀ : c₀ ≠ [], c₀.head hc₀ = ⟨0, by omega⟩) ∧ IsCoS2ThreeTail P (pairCount P c₀) rest

/-- Full 3-state CoS-2 walk predicate (`∀ c ∈ cs, c ≠ []`, first cycle starts at `0`, every pair
appears twice, and every cycle `j ≥ 1` starts at `nextPair?` of the prefix counts). -/
@[expose] def IsCoS2ThreeWalk {n : ℕ} (hn : 0 < n) (P : Pairing n)
    (cs : List (List (Fin (2 * n)))) : Prop :=
  (∀ c ∈ cs, c ≠ []) ∧ (∀ p : Fin n, pairCount P cs.flatten p = 2) ∧
  match cs with
  | [] => False
  | c₀ :: rest =>
    (∃ hc₀ : c₀ ≠ [], c₀.head hc₀ = ⟨0, by omega⟩) ∧ IsCoS2ThreeTail P (pairCount P c₀) rest

instance instDecidableIsCoS2ThreeTail {n : ℕ} (P : Pairing n) :
    ∀ (cnt : Fin n → ℕ) (ds : List (List (Fin (2 * n)))), Decidable (IsCoS2ThreeTail P cnt ds)
  | _, [] => isTrue (by simp [IsCoS2ThreeTail])
  | _, [] :: _ => isFalse (by simp [IsCoS2ThreeTail])
  | cnt, (a :: as) :: ds =>
    have : Decidable (IsCoS2ThreeTail P (fun p ↦ cnt p + pairCount P (a :: as) p) ds) :=
      instDecidableIsCoS2ThreeTail P _ ds
    decidable_of_iff (nextPair? cnt = some (pairIdx P a) ∧
      IsCoS2ThreeTail P (fun p ↦ cnt p + pairCount P (a :: as) p) ds) (by simp [IsCoS2ThreeTail])

instance instDecidableIsCoS2ThreeWalk {n : ℕ} (hn : 0 < n) (P : Pairing n) :
    ∀ cs : List (List (Fin (2 * n))), Decidable (IsCoS2ThreeWalk hn P cs)
  | [] => isFalse (by simp [IsCoS2ThreeWalk])
  | [] :: _ => isFalse (by simp [IsCoS2ThreeWalk])
  | (a :: as) :: rest => decidable_of_iff
      ((∀ c ∈ (a :: as) :: rest, c ≠ []) ∧
        (∀ p : Fin n, pairCount P ((a :: as) :: rest).flatten p = 2) ∧
        a = ⟨0, by omega⟩ ∧ IsCoS2ThreeTail P (pairCount P (a :: as)) rest)
      (by simp [IsCoS2ThreeWalk])

private theorem isCoS2ThreeTail_appendToLastCycle {n : ℕ} (P : Pairing n) :
    ∀ (cs : List (List (Fin (2 * n)))) (cnt : Fin n → ℕ) (v' : Fin (2 * n)),
      cs ≠ [] → (∀ c ∈ cs, c ≠ []) →
      (IsCoS2ThreeTail P cnt (appendToLastCycle cs v') ↔ IsCoS2ThreeTail P cnt cs)
  | [], _, _, hcs, _ => (hcs rfl).elim
  | [c], _, _, _, hne => by
    obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil (hne c List.mem_cons_self)
    rw [appendToLastCycle_singleton]; simp [IsCoS2ThreeTail]
  | c :: d :: ds, cnt, v', _, hne => by
    rw [appendToLastCycle_cons_cons, IsCoS2ThreeTail, IsCoS2ThreeTail,
      isCoS2ThreeTail_appendToLastCycle P (d :: ds) _ v' (by simp)
        (fun e he ↦ hne e (List.mem_cons_of_mem c he))]

private theorem isCoS2ThreeTail_append_singleton {n : ℕ} (P : Pairing n) :
    ∀ (cs : List (List (Fin (2 * n)))) (cnt : Fin n → ℕ) (v' : Fin (2 * n)),
      IsCoS2ThreeTail P cnt (cs ++ [[v']]) ↔ IsCoS2ThreeTail P cnt cs ∧
        nextPair? (fun p ↦ cnt p + pairCount P cs.flatten p) = some (pairIdx P v')
  | [], _, _ => by simp [IsCoS2ThreeTail]
  | c :: cs, cnt, v' => by
    rw [List.cons_append, IsCoS2ThreeTail, IsCoS2ThreeTail,
      isCoS2ThreeTail_append_singleton P cs _ v']
    simp only [List.flatten_cons, pairCount_append, add_assoc]; tauto

private theorem isCoS2ThreePrefix_step_iff {n : ℕ} (hn : 0 < n) (P : Pairing n) (b : Bool)
    (cs : List (List (Fin (2 * n)))) (hcs : cs ≠ []) (hne : ∀ c ∈ cs, c ≠ [])
    (v' : Fin (2 * n)) :
    IsCoS2ThreePrefix hn P (if b then cs ++ [[v']] else appendToLastCycle cs v') ↔
      IsCoS2ThreePrefix hn P cs ∧ pairCount P cs.flatten (pairIdx P v') < 2 ∧
        (b = true → nextPair? (pairCount P cs.flatten) = some (pairIdx P v')) := by
  obtain ⟨c₀, rest, rfl⟩ := List.exists_cons_of_ne_nil hcs
  have hc₀_ne := hne c₀ List.mem_cons_self
  have hle_snoc : ∀ l : List (Fin (2 * n)), (∀ p : Fin n, pairCount P (l ++ [v']) p ≤ 2) ↔
      (∀ p : Fin n, pairCount P l p ≤ 2) ∧ pairCount P l (pairIdx P v') < 2 := fun l ↦ by
    refine ⟨fun h ↦ ⟨fun p ↦ by have := h p; simp at this; omega,
      by have := h (pairIdx P v'); simp at this; omega⟩, fun ⟨h, hv⟩ p ↦ ?_⟩
    simp only [pairCount_append, pairCount_singleton]
    split_ifs with hp; · rw [← hp]; omega
    · exact (h p).trans (by omega)
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, IsEmpty.forall_iff, and_true,
    forall_true_left]
  · have hpc : (∀ p, pairCount P (appendToLastCycle (c₀ :: rest) v').flatten p ≤ 2) ↔
        (∀ p, pairCount P (c₀ :: rest).flatten p ≤ 2) ∧
          pairCount P (c₀ :: rest).flatten (pairIdx P v') < 2 := by
      rw [flatten_appendToLastCycle]; exact hle_snoc _
    have hne' : ∀ c ∈ appendToLastCycle (c₀ :: rest) v', c ≠ [] := fun c hc ↦ by
      rw [mem_appendToLastCycle_iff _ (by simp)] at hc
      exact hc.elim (fun h ↦ hne c (List.dropLast_subset _ h)) (fun h ↦ by simp [h])
    cases rest with
    | nil =>
      rw [appendToLastCycle_singleton] at hpc hne' ⊢
      obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hc₀_ne
      simp only [IsCoS2ThreePrefix] at hpc ⊢; rw [hpc]
      exact ⟨fun ⟨_, h2, h3, _⟩ ↦ ⟨⟨hne, h2.1, by simpa using h3, trivial⟩, h2.2⟩,
        fun ⟨⟨_, h2, h3, _⟩, hv⟩ ↦ ⟨hne', ⟨h2, hv⟩, by simpa using h3, trivial⟩⟩
    | cons d ds =>
      rw [appendToLastCycle_cons_cons] at hpc hne' ⊢; simp only [IsCoS2ThreePrefix] at hpc ⊢
      rw [hpc, isCoS2ThreeTail_appendToLastCycle P (d :: ds) (pairCount P c₀) v' (by simp)
        (fun e he ↦ hne e (List.mem_cons_of_mem c₀ he))]
      exact ⟨fun ⟨_, h2, h3, h4⟩ ↦ ⟨⟨hne, h2.1, h3, h4⟩, h2.2⟩,
        fun ⟨⟨_, h2, h3, h4⟩, hv⟩ ↦ ⟨hne', ⟨h2, hv⟩, h3, h4⟩⟩
  · have hpc : (∀ p, pairCount P ((c₀ :: rest) ++ [[v']]).flatten p ≤ 2) ↔
        (∀ p, pairCount P (c₀ :: rest).flatten p ≤ 2) ∧
          pairCount P (c₀ :: rest).flatten (pairIdx P v') < 2 := by
      rw [List.flatten_append, List.flatten_singleton]; exact hle_snoc _
    have hne' : ∀ c ∈ (c₀ :: rest) ++ [[v']], c ≠ [] := fun c hc ↦
      (List.mem_append.mp hc).elim (hne c) (fun h ↦ by simp at h; simp [h])
    rw [List.cons_append] at hpc hne' ⊢; simp only [IsCoS2ThreePrefix]
    rw [hpc, isCoS2ThreeTail_append_singleton,
      show (fun p ↦ pairCount P c₀ p + pairCount P rest.flatten p) =
        pairCount P (c₀ :: rest).flatten by ext p; simp [List.flatten_cons]]
    exact ⟨fun ⟨_, h2, h3, h4, h5⟩ ↦ ⟨⟨hne, h2.1, h3, h4⟩, h2.2, h5⟩,
      fun ⟨⟨_, h2, h3, h4⟩, hv, hn⟩ ↦ ⟨hne', ⟨h2, hv⟩, h3, h4, hn⟩⟩

private theorem evalStepSeq_cos2ThreeStep_spec {n : ℕ} (hn : 0 < n) (P : Pairing n) :
    ∀ {k : ℕ} (w : WalkStepSeq n k),
      ((∃ s, evalStepSeq ⟨⟨0, by omega⟩, ⟨0, by omega⟩,
          Function.update (fun _ ↦ 0) (pairIdx P ⟨0, by omega⟩) 1⟩
        (cos2ThreeStep P) w = some s) ↔
          w.1 = ⟨0, by omega⟩ ∧ IsCoS2ThreePrefix hn P (walkCycles w)) ∧
      (∀ s, evalStepSeq ⟨⟨0, by omega⟩, ⟨0, by omega⟩,
          Function.update (fun _ ↦ 0) (pairIdx P ⟨0, by omega⟩) 1⟩
        (cos2ThreeStep P) w = some s →
        (∀ p : Fin n, (s.visits p).val = pairCount P (walkCycles w).flatten p) ∧
        s.head = lastCycleHead hn (walkCycles w) ∧ s.curr = lastCycleCurr hn (walkCycles w))
  | 0, (v₀, _) => by
    rw [evalStepSeq_zero, walkCycles_zero]; split_ifs with hv₀
    · refine ⟨⟨fun _ ↦ ⟨hv₀, fun c hc ↦ by simp at hc; simp [hc],
        fun p ↦ by simp; split_ifs <;> omega, ⟨by simp, by simp [hv₀]⟩, trivial⟩,
        fun _ ↦ ⟨_, rfl⟩⟩, fun s hs ↦ ?_⟩
      injection hs with hs; subst hs; refine ⟨fun p ↦ ?_,
        by simp [lastCycleHead_singleton, hv₀.symm], by simp [lastCycleCurr_singleton, hv₀.symm]⟩
      simp only [List.flatten_singleton, pairCount_singleton, hv₀]
      by_cases hp : p = pairIdx P ⟨0, by omega⟩
      · subst hp; simp [Function.update]
      · simp [hp, Ne.symm hp, Function.update]
    · exact ⟨⟨fun ⟨_, hs⟩ ↦ by simp at hs, fun h ↦ (hv₀ h.1).elim⟩, fun _ hs ↦ by simp at hs⟩
  | k + 1, (v₀, steps) => by
    obtain ⟨ih_iff, ih_st⟩ := evalStepSeq_cos2ThreeStep_spec hn P (v₀, Fin.init steps)
    obtain ⟨hne, hmem⟩ := walkCycles_nonempty (v₀, Fin.init steps)
    rw [evalStepSeq_succ, walkCycles_succ]; set cs := walkCycles (v₀, Fin.init steps)
    rcases hst : steps (Fin.last k) with ⟨b, v'⟩; dsimp only
    have hstep := isCoS2ThreePrefix_step_iff hn P b cs hne hmem v'
    refine ⟨⟨?_, ?_⟩, fun s' hev ↦ ?_⟩
    · rintro ⟨s', hev⟩
      cases hprev : evalStepSeq _ (cos2ThreeStep P) (v₀, Fin.init steps) with
      | none => rw [hprev] at hev; simp at hev
      | some s =>
        rw [hprev] at hev; obtain ⟨hv₀, hpre⟩ := ih_iff.mp ⟨s, hprev⟩
        obtain ⟨hvis, _⟩ := ih_st s hprev; refine ⟨hv₀, hstep.mpr ⟨hpre, ?_, fun hb ↦ ?_⟩⟩
        · rw [← hvis]; cases b
          · exact ((cos2ThreeStep_false_eq_some_iff P s v' s').mp hev).1
          · exact ((cos2ThreeStep_true_eq_some_iff P s v' s').mp hev).1
        · subst hb; have hnx := ((cos2ThreeStep_true_eq_some_iff P s v' s').mp hev).2.1
          dsimp only [cos2ThreeNextPair?] at hnx
          rwa [show (fun p ↦ (s.visits p).val) =
            pairCount P cs.flatten from funext hvis] at hnx
    · rintro ⟨hv₀, hpre'⟩; obtain ⟨hpre, hv', hnext⟩ := hstep.mp hpre'
      obtain ⟨s, hprev⟩ := ih_iff.mpr ⟨hv₀, hpre⟩; obtain ⟨hvis, _, _⟩ := ih_st s hprev
      rw [hprev]; have hlt : (s.visits (pairIdx P v')).val < 2 := by rw [hvis]; exact hv'
      cases b
      · exact ⟨_, (cos2ThreeStep_false_eq_some_iff P s v' _).mpr ⟨hlt, rfl⟩⟩
      · exact ⟨_, (cos2ThreeStep_true_eq_some_iff P s v' _).mpr
          ⟨hlt, by dsimp only [cos2ThreeNextPair?]; rw [funext hvis]; exact hnext rfl, rfl⟩⟩
    · cases hprev : evalStepSeq _ (cos2ThreeStep P) (v₀, Fin.init steps) with
      | none => rw [hprev] at hev; simp at hev
      | some s =>
        rw [hprev] at hev; obtain ⟨hvis, hhead, _⟩ := ih_st s hprev
        have hupd : ∀ (l : List (Fin (2 * n))), l = cs.flatten ++ [v'] →
            ∀ (hv : (s.visits (pairIdx P v')).val < 2) (p : Fin n),
            (Function.update s.visits (pairIdx P v')
              ⟨(s.visits (pairIdx P v')).val + 1, by omega⟩ p).val = pairCount P l p :=
          fun l hfl hv p ↦ by
            rw [hfl, pairCount_append, pairCount_singleton]
            by_cases hp : p = pairIdx P v'
            · subst hp; simp [hvis, Function.update]
            · simp [hp, Ne.symm hp, hvis, Function.update]
        cases b
        · obtain ⟨hv, rfl⟩ := (cos2ThreeStep_false_eq_some_iff P s v' s').mp hev
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨hupd _ (flatten_appendToLastCycle cs v') hv,
            hhead.trans (lastCycle_appendToLastCycle hn v' cs hne hmem).2.symm,
            (lastCycle_appendToLastCycle hn v' cs hne hmem).1.symm⟩
        · obtain ⟨hv, _, rfl⟩ := (cos2ThreeStep_true_eq_some_iff P s v' s').mp hev
          simp only [↓reduceIte]
          exact ⟨hupd _ (by rw [List.flatten_append, List.flatten_singleton]) hv,
            (lastCycle_append_singleton hn v' cs hne).2.symm,
            (lastCycle_append_singleton hn v' cs hne).1.symm⟩

private lemma singleCycleWeightGo_append_cons {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (head prev v : Fin (2 * n)) :
    ∀ mid b : List (Fin (2 * n)), singleCycleWeightGo g head prev (mid ++ v :: b) =
      singleCycleWeightGo g v prev mid * singleCycleWeightGo g head v b
  | [], _ => by simp
  | x :: xs, b => by
    simp only [List.cons_append, singleCycleWeightGo_cons,
      singleCycleWeightGo_append_cons g head x v xs b]; ring

theorem singleCycleWeight_splice {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (a : List (Fin (2 * n)))
    (v : Fin (2 * n)) (mid b : List (Fin (2 * n))) :
    singleCycleWeight g (a ++ [v] ++ mid ++ [v] ++ b) =
      singleCycleWeight g (a ++ [v] ++ b) * singleCycleWeight g (v :: mid) := by
  have hgo : ∀ (head prev : Fin (2 * n)) (a' : List (Fin (2 * n))),
      singleCycleWeightGo g head prev (a' ++ [v] ++ mid ++ [v] ++ b) =
        singleCycleWeightGo g head prev (a' ++ [v] ++ b) * singleCycleWeight g (v :: mid) := by
    intro head prev a'; induction a' generalizing prev with
    | nil => simp only [List.nil_append, List.cons_append, List.append_assoc,
        singleCycleWeightGo_cons, singleCycleWeight_cons,
        singleCycleWeightGo_append_cons g head v v mid b]; ring
    | cons x xs ih => simp only [List.cons_append, singleCycleWeightGo_cons, ih x]; ring
  cases a with
  | nil => simp only [List.nil_append, List.cons_append, List.append_assoc, singleCycleWeight_cons,
      singleCycleWeightGo_append_cons g v v v mid b]; ring
  | cons h a' => simp only [List.cons_append, singleCycleWeight_cons, hgo h h a']

private theorem evalStepSeq_prod_fst {n : ℕ} (P : Pairing n) (s₀ : CoS2ThreeState n) :
    ∀ {k : ℕ} (w : WalkStepSeq n k) (b₀ : Bool),
      (evalStepSeq (s₀, b₀) (fun p b v ↦ (cos2ThreeStep P p.1 b v).map (·, b)) w).map Prod.fst =
        evalStepSeq s₀ (cos2ThreeStep P) w
  | 0, (v₀, _), _ => by rw [evalStepSeq_zero, evalStepSeq_zero]; split_ifs <;> rfl
  | k + 1, (v₀, st), b₀ => by
    rw [evalStepSeq_succ, evalStepSeq_succ, ← evalStepSeq_prod_fst P s₀ (v₀, Fin.init st) b₀]
    cases evalStepSeq (s₀, b₀) (fun p b v ↦ (cos2ThreeStep P p.1 b v).map (·, b))
        (v₀, Fin.init st) with
    | none => rfl | some _ => simp [Option.map_map, Function.comp_def]

theorem cos2ThreeGraph_totalVal_eq_sum_walks {n : ℕ} (hn : 0 < n) (P : Pairing n)
    {R : Type*} [CommRing R] (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    (cos2ThreeGraph n P g).totalVal =
      ∑ w ∈ Finset.univ.filter (fun w : WalkStepSeq n (2 * n - 1) ↦
          IsCoS2ThreeWalk hn P (walkCycles w)),
        (-1 : R) ^ (walkCycles w).length * cycleListWeight g (walkCycles w) := by
  let v₀ : Fin (2 * n) := ⟨0, by omega⟩
  let s₀ : CoS2ThreeState n := ⟨v₀, v₀, Function.update (fun _ ↦ 0) (pairIdx P v₀) 1⟩
  let step' : CoS2ThreeState n × Bool → Bool → Fin (2 * n) → Option (CoS2ThreeState n × Bool) :=
    fun p b v ↦ (cos2ThreeStep P p.1 b v).map (·, b)
  let G' : LayeredDAG (2 * n) (Option (CoS2ThreeState n × Bool)) R :=
    { init := fun x ↦ if x = some (s₀, false) then 1 else 0
      weight := fun l a b ↦
        if l.val + 1 < 2 * n then match a, b with
          | some (s, _), some (s', bf) =>
            if bf then if cos2ThreeStep P s true s'.curr = some s' then -g s.curr s.head else 0
            else if cos2ThreeStep P s false s'.curr = some s' then g s.curr s'.curr else 0
          | _, _ => 0
        else match a, b with
          | some (s, _), none => if ∀ p : Fin n, s.visits p = 2 then -g s.curr s.head else 0
          | _, _ => 0 }
  have hnv : ∀ k : Fin (2 * n + 1),
      G'.nodeVal k none = (cos2ThreeGraph n P g).nodeVal k none ∧
      ∀ s : CoS2ThreeState n, G'.nodeVal k (some (s, false)) + G'.nodeVal k (some (s, true)) =
        (cos2ThreeGraph n P g).nodeVal k (some s) := Fin.induction
    (by rw [LayeredDAG.nodeVal_zero, LayeredDAG.nodeVal_zero]
        exact ⟨by simp [G', cos2ThreeGraph, hn],
          fun s ↦ by dsimp only [G', cos2ThreeGraph]; simp [hn, s₀, v₀]⟩)
    (fun l ⟨_, ihs⟩ ↦ by
      have hG'_n : ∀ b, G'.weight l none b = 0 := fun b ↦ by dsimp only [G']; split_ifs <;> rfl
      have hG_n : ∀ b, (cos2ThreeGraph n P g).weight l none b = 0 := fun b ↦ by
        dsimp only [cos2ThreeGraph]; split_ifs <;> rfl
      have hsum : ∀ x, G'.nodeVal l.succ x = ∑ s : CoS2ThreeState n,
          (cos2ThreeGraph n P g).nodeVal l.castSucc (some s) * G'.weight l (some (s, false)) x :=
        fun x ↦ by
          rw [LayeredDAG.nodeVal_succ, Fintype.sum_option, hG'_n, mul_zero, zero_add,
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hweq : G'.weight l (some (s, true)) x = G'.weight l (some (s, false)) x := by
            dsimp only [G']; cases x <;> split_ifs <;> rfl
          rw [Fintype.sum_bool, hweq, ← add_mul, add_comm (G'.nodeVal _ (some (s, true))), ihs s]
      refine ⟨?_, fun s' ↦ ?_⟩
      · rw [hsum none, LayeredDAG.nodeVal_succ, Fintype.sum_option, hG_n, mul_zero, zero_add]
        exact Finset.sum_congr rfl fun s _ ↦ congrArg _ rfl
      · rw [hsum (some (s', false)), hsum (some (s', true)), ← Finset.sum_add_distrib,
          LayeredDAG.nodeVal_succ, Fintype.sum_option, hG_n, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [← mul_add]; congr 1
        dsimp only [G', cos2ThreeGraph]; by_cases hl : l.val + 1 < 2 * n <;> simp [hl])
  have htot : (cos2ThreeGraph n P g).totalVal = G'.totalVal := by
    rw [LayeredDAG.totalVal_def, LayeredDAG.totalVal_def, Fintype.sum_option, Fintype.sum_option,
      Fintype.sum_prod_type, (hnv (Fin.last (2 * n))).1]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fintype.sum_bool, add_comm (G'.nodeVal _ (some (s, true))), (hnv (Fin.last (2 * n))).2]
  rw [htot, optionDAG_totalVal_eq_sum_walks hn (1 : R) g (s₀, false) (fun p ↦ p.1.curr)
    (fun p ↦ p.1.head) rfl rfl step'
    (fun p b v p' h ↦ by
      simp only [step', Option.map_eq_some_iff] at h
      obtain ⟨s', hs', rfl⟩ := h; exact cos2ThreeStep_curr P p.1 b v s' hs')
    (fun p b v p' h ↦ by
      simp only [step', Option.map_eq_some_iff] at h
      obtain ⟨s', hs', rfl⟩ := h; exact cos2ThreeStep_head P p.1 b v s' hs')
    (fun p v p' ⟨hf, ht⟩ ↦ by
      simp only [step', Option.map_eq_some_iff] at hf ht
      obtain ⟨_, _, h1⟩ := hf; obtain ⟨_, _, h2⟩ := ht
      cases congrArg Prod.snd (h1.trans h2.symm))
    (fun p ↦ ∀ q : Fin n, p.1.visits q = 2) G' (fun _ ↦ rfl)
    (fun l hl s ⟨s', b'⟩ ↦ by
      dsimp only [G']; simp only [hl, ↓reduceIte]; cases b' <;> simp [step', Prod.ext_iff, eq_comm])
    (fun l hl a b ↦ by
      have hnot : ¬ l.val + 1 < 2 * n := by omega
      dsimp only [G']; simp only [hnot, ↓reduceIte]; cases a <;> cases b <;> simp)
    (fun l b ↦ by dsimp only [G']; split_ifs <;> rfl)
    (fun l hl a ↦ by dsimp only [G']; simp only [hl, ↓reduceIte])]
  congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hfst := evalStepSeq_prod_fst P s₀ w false; refine ⟨fun ⟨p, hp, hvis⟩ ↦ ?_, fun hw ↦ ?_⟩
  · have hs : evalStepSeq s₀ (cos2ThreeStep P) w = some p.1 := by rw [← hfst, hp]; rfl
    obtain ⟨_, hpre⟩ := (evalStepSeq_cos2ThreeStep_spec hn P w).1.mp ⟨p.1, hs⟩
    exact ⟨hpre.1, fun q ↦ by
      rw [← ((evalStepSeq_cos2ThreeStep_spec hn P w).2 p.1 hs).1 q, hvis q]; rfl, hpre.2.2⟩
  · obtain ⟨h1, hcnt, h3⟩ := hw; have hpre : IsCoS2ThreePrefix hn P (walkCycles w) :=
      ⟨h1, fun p ↦ (hcnt p).le, h3⟩
    obtain ⟨_, _, hhd⟩ := walkCycles_head_eq w
    have hw1 : w.1 = v₀ := by rw [hhd] at h3; obtain ⟨⟨_, h0⟩, _⟩ := h3; simpa [v₀] using h0
    obtain ⟨s, hs⟩ := (evalStepSeq_cos2ThreeStep_spec hn P w).1.mpr ⟨hw1, hpre⟩
    rw [← hfst, Option.map_eq_some_iff] at hs; obtain ⟨p, hp, rfl⟩ := hs
    exact ⟨p, hp, fun q ↦ Fin.ext (by
      rw [((evalStepSeq_cos2ThreeStep_spec hn P w).2 p.1 (by rw [← hfst, hp]; rfl)).1 q,
        hcnt q]; rfl)⟩

/-! ### Right-to-left split/merge and greedy `schedulePool` involution -/

end

end Papers.arxiv_2309_13774
