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


public import Papers.arxiv_2309_13774.MahajanVinayDAG
import Mathlib.Data.List.Rotate

/-!
# Clow-Sequence Path Expansion and Loop-Weight Splicing

Defines clow sequences (`ClowSeq`) and proves that the Mahajan-Vinay layered DAG evaluates
to the signed sum over all clow sequences, together with cyclic rotation and splicing
invariance of cycle propagator weights.

## Main declarations

- `Papers.arxiv_2309_13774.ClowSeq`, `cyclesToNodes`, `ClowSeq.toPath`, `IsValidMVPath`:
  Canonical clow sequences and their correspondence with valid paths in `mvGraph n g`.
- `Papers.arxiv_2309_13774.clowSeq_pathWeight`: Path weight of `W.toPath` equals
  `(W.sign : R) * W.weight g`.
- `Papers.arxiv_2309_13774.mvGraph_eval_eq_sum_clowSeq`: Total DAG evaluation equals the
  signed clow-sequence sum.
- `Papers.arxiv_2309_13774.loopWeight_rotate` and
  `Papers.arxiv_2309_13774.loopWeight_splice`: Cyclic rotation and splicing invariance.

## Source correspondence

- `main.tex` (`\label{subsec:determinant}`, lines 68-70)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_13774

public section

/-! ### Clow sequences and DAG path-sum expansion (`main.tex:68-70`) -/

/-- A clow sequence of order `n`: an ordered list of non-empty cycles (clows) in `Fin (2 * n)`
with strictly increasing heads `0 = h_1 < h_2 < ... < h_m`, every non-head element strictly greater
than its clow head (`h_i < x`), and total flattened length `2 * n` (allowing repeated non-head
vertices). -/
@[ext]
structure ClowSeq (n : ℕ) where
  /-- Ordered list of clows. -/
  cycles : List (List (Fin (2 * n)))
  /-- Every clow is non-empty. -/
  cycles_nonempty : ∀ c ∈ cycles, c ≠ []
  /-- Every element after the head of a clow is strictly larger than the head. -/
  head_lt_tail : ∀ c ∈ cycles, ∀ x ∈ c.tail, ∀ h : c ≠ [], c.head h < x
  /-- Clow heads are strictly increasing. -/
  heads_sorted : ∀ i j (hi : i < cycles.length) (hj : j < cycles.length), i < j →
    cycles[i].head (cycles_nonempty _ (List.getElem_mem hi)) <
      cycles[j].head (cycles_nonempty _ (List.getElem_mem hj))
  /-- If there is at least one clow, the first clow starts at vertex `0`. -/
  first_head_zero : ∀ (h : 0 < cycles.length),
    (cycles[0].head (cycles_nonempty _ (List.getElem_mem h))).val = 0
  /-- Total length of the flattened clow sequence is `2 * n`. -/
  length_flatten : cycles.flatten.length = 2 * n

/-- Sign `(-1)^(2n + m)` of a clow sequence with `m` clows. -/
def ClowSeq.sign {n : ℕ} (W : ClowSeq n) : ℤ :=
  (-1 : ℤ) ^ (2 * n + W.cycles.length)

theorem ClowSeq.sign_def {n : ℕ} (W : ClowSeq n) :
    W.sign = (-1 : ℤ) ^ (2 * n + W.cycles.length) := by rfl

/-- Total propagator weight of a clow sequence as the product over its clows. -/
def ClowSeq.weight {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (W : ClowSeq n) : R :=
  (W.cycles.map (loopWeight g)).prod

theorem ClowSeq.weight_def {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (W : ClowSeq n) :
    W.weight g = (W.cycles.map (loopWeight g)).prod := by rfl

/-- Sequence of `[head, curr]` DAG nodes traced by a list of clows. -/
def cyclesToNodes {n : ℕ} : List (List (Fin (2 * n))) → List (MVNode n)
  | [] => []
  | [] :: rest => cyclesToNodes rest
  | (h :: xs) :: rest => (h :: xs).map (fun e ↦ ⟨h, e⟩) ++ cyclesToNodes rest

lemma cyclesToNodes_length {n : ℕ} :
    ∀ cs : List (List (Fin (2 * n))), (cyclesToNodes cs).length = cs.flatten.length
  | [] => rfl
  | [] :: rest => by simp [cyclesToNodes, cyclesToNodes_length rest]
  | (h :: xs) :: rest => by simp [cyclesToNodes, cyclesToNodes_length rest]

private def takeCycleBody {n : ℕ} (h : Fin (2 * n)) :
    List (MVNode n) → List (Fin (2 * n)) × List (MVNode n)
  | [] => ([], [])
  | u :: us =>
    if u.head = h ∧ u.curr ≠ h then
      let res := takeCycleBody h us
      (u.curr :: res.1, res.2)
    else ([], u :: us)

private lemma takeCycleBody_snd_length_le {n : ℕ} (h : Fin (2 * n)) :
    ∀ l : List (MVNode n), (takeCycleBody h l).2.length ≤ l.length
  | [] => le_rfl
  | u :: us => by
    dsimp [takeCycleBody]
    split_ifs
    · exact le_trans (takeCycleBody_snd_length_le h us) (Nat.le_succ _)
    · exact le_rfl

private def nodesToCycles {n : ℕ} : List (MVNode n) → List (List (Fin (2 * n)))
  | [] => []
  | v :: vs =>
    let res := takeCycleBody v.head vs
    (v.curr :: res.1) :: nodesToCycles res.2
termination_by l => l.length
decreasing_by
  exact Nat.lt_succ_of_le (takeCycleBody_snd_length_le v.head vs)

private lemma takeCycleBody_append {n : ℕ} (h : Fin (2 * n)) :
    ∀ (xs : List (Fin (2 * n))) (rem : List (MVNode n)),
      (∀ x ∈ xs, h < x) →
      (∀ u ∈ rem, u.head ≠ h) →
      takeCycleBody h (xs.map (fun e ↦ (⟨h, e⟩ : MVNode n)) ++ rem) = (xs, rem)
  | [], [], _, _ => rfl
  | [], u :: us, _, hrem => by
    have hne : u.head ≠ h := hrem u List.mem_cons_self
    simp [takeCycleBody, hne]
  | x :: xs, rem, hlt, hrem => by
    have hx : h < x := hlt x List.mem_cons_self
    have hxne : x ≠ h := ne_of_gt hx
    have ih := takeCycleBody_append h xs rem (fun y hy ↦ hlt y (List.mem_cons_of_mem _ hy)) hrem
    simp [takeCycleBody, hxne, ih]

private lemma cyclesToNodes_head_gt {n : ℕ} (h : Fin (2 * n)) :
    ∀ (cs : List (List (Fin (2 * n)))),
      (∀ c ∈ cs, c ≠ []) →
      (∀ c ∈ cs, ∀ hc : c ≠ [], h < c.head hc) →
      ∀ u ∈ cyclesToNodes cs, u.head ≠ h
  | [], _, _, _, hu => by cases hu
  | [] :: _, hne, _, _, _ => absurd rfl (hne [] List.mem_cons_self)
  | (h' :: xs) :: rest, hne, hgt, u, hu => by
    have hh' : h < h' := hgt (h' :: xs) List.mem_cons_self (List.cons_ne_nil h' xs)
    simp only [cyclesToNodes, List.mem_append, List.mem_map] at hu
    rcases hu with ⟨e, _, rfl⟩ | hu_rest
    · exact ne_of_gt hh'
    · exact cyclesToNodes_head_gt h rest
        (fun c hc ↦ hne c (List.mem_cons_of_mem _ hc))
        (fun c hc hnc ↦ hgt c (List.mem_cons_of_mem _ hc) hnc) u hu_rest

private lemma nodesToCycles_cyclesToNodes {n : ℕ} :
    ∀ (cs : List (List (Fin (2 * n)))) (hne : ∀ c ∈ cs, c ≠ []),
      (∀ c ∈ cs, ∀ x ∈ c.tail, ∀ hc : c ≠ [], c.head hc < x) →
      (∀ i j (hi : i < cs.length) (hj : j < cs.length), i < j →
        cs[i].head (hne _ (List.getElem_mem hi)) < cs[j].head (hne _ (List.getElem_mem hj))) →
      nodesToCycles (cyclesToNodes cs) = cs
  | [], _, _, _ => by
    simp only [cyclesToNodes]
    rw [nodesToCycles]
  | [] :: _, hne, _, _ => absurd rfl (hne [] List.mem_cons_self)
  | (h :: xs) :: rest, hne, htail, hsort => by
    have hxs_gt : ∀ x ∈ xs, h < x := fun x hx ↦
      htail (h :: xs) List.mem_cons_self x hx (List.cons_ne_nil h xs)
    have hrest_gt : ∀ c ∈ rest, ∀ hc : c ≠ [], h < c.head hc := by
      intro c hc hnc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      exact hsort 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ _)
    have hrem_ne : ∀ u ∈ cyclesToNodes rest, u.head ≠ h :=
      cyclesToNodes_head_gt h rest (fun c hc ↦ hne c (List.mem_cons_of_mem _ hc)) hrest_gt
    simp only [cyclesToNodes, List.map_cons, List.cons_append]
    rw [nodesToCycles]
    simp only [takeCycleBody_append h xs (cyclesToNodes rest) hxs_gt hrem_ne]
    congr 1
    exact nodesToCycles_cyclesToNodes rest
      (fun c hc ↦ hne c (List.mem_cons_of_mem _ hc))
      (fun c hc x hx hnc ↦ htail c (List.mem_cons_of_mem _ hc) x hx hnc)
      (fun i j hi hj hij ↦ hsort (i + 1) (j + 1)
        (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij))

lemma cyclesToNodes_injective_of_clow {n : ℕ} {W₁ W₂ : ClowSeq n}
    (h : cyclesToNodes W₁.cycles = cyclesToNodes W₂.cycles) : W₁ = W₂ := by
  ext : 1
  have h1 :=
    nodesToCycles_cyclesToNodes W₁.cycles W₁.cycles_nonempty W₁.head_lt_tail W₁.heads_sorted
  have h2 :=
    nodesToCycles_cyclesToNodes W₂.cycles W₂.cycles_nonempty W₂.head_lt_tail W₂.heads_sorted
  rw [← h1, ← h2, h]

noncomputable instance instFintypeClowSeq (n : ℕ) : Fintype (ClowSeq n) :=
  Fintype.ofInjective
    (fun W : ClowSeq n ↦ fun i : Fin (2 * n) ↦
      GetElem.getElem (cyclesToNodes W.cycles) i.val
        (by rw [cyclesToNodes_length, W.length_flatten]; exact i.isLt))
    (fun W₁ W₂ h ↦ by
      apply cyclesToNodes_injective_of_clow
      apply List.ext_getElem
      · rw [cyclesToNodes_length, cyclesToNodes_length, W₁.length_flatten, W₂.length_flatten]
      · intro i hi1 hi2
        have hlt : i < 2 * n := by rw [cyclesToNodes_length, W₁.length_flatten] at hi1; exact hi1
        exact congrFun h ⟨i, hlt⟩)

/-- Complete path in `mvGraph n g` associated with a clow sequence `W : ClowSeq n`. -/
def ClowSeq.toPath {n : ℕ} (W : ClowSeq n) (k : Fin (2 * n + 1)) : Option (MVNode n) :=
  if hk : k.val < 2 * n then
    some (GetElem.getElem (cyclesToNodes W.cycles) k.val
      (by rw [cyclesToNodes_length, W.length_flatten]; exact hk))
  else none

/-- Predicate characterizing paths in `mvGraph n g` that can carry nonzero weight. -/
def IsValidMVPath (n : ℕ) (p : Fin (2 * n + 1) → Option (MVNode n)) : Prop :=
  p (Fin.last (2 * n)) = none ∧
  (∀ k : Fin (2 * n), ∃ v : MVNode n, p k.castSucc = some v ∧
    (k.val = 0 → v.head.val = 0 ∧ v.curr.val = 0)) ∧
  (∀ k : Fin (2 * n), ∀ u v : MVNode n, p k.castSucc = some u → p k.succ = some v →
    (u.head = v.head ∧ u.head < v.curr) ∨ (v.head = v.curr ∧ u.head < v.head))

private lemma pathWeight_eq_zero_of_not_valid {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (p : Fin (2 * n + 1) → Option (MVNode n))
    (hp : ¬ IsValidMVPath n p) : (mvGraph n g).pathWeight p = 0 := by
  rw [LayeredDAG.pathWeight_def, mvGraph_init_def, mvGraph_weight_def]
  by_cases hlast : p (Fin.last (2 * n)) = none
  · by_cases hnodes : ∀ k : Fin (2 * n), ∃ v : MVNode n, p k.castSucc = some v ∧
        (k.val = 0 → v.head.val = 0 ∧ v.curr.val = 0)
    · have hadj : ¬ ∀ k : Fin (2 * n), ∀ u v : MVNode n,
          p k.castSucc = some u → p k.succ = some v →
          (u.head = v.head ∧ u.head < v.curr) ∨ (v.head = v.curr ∧ u.head < v.head) :=
        fun h ↦ hp ⟨hlast, hnodes, h⟩
      push Not at hadj
      obtain ⟨k, u, v, hu, hv, hrel⟩ := hadj
      have hkl : k.val + 1 < 2 * n := by
        by_contra hge
        have heq : k.succ = Fin.last (2 * n) := by ext; simp [Fin.last]; omega
        rw [heq, hlast] at hv
        cases hv
      have h0 : mvWeight g k (p k.castSucc) (p k.succ) = 0 := by
        rw [hu, hv, mvWeight_some_some]
        simp only [hkl, ↓reduceIte]
        split_ifs with h1 h2
        · exact absurd h1.2 (not_lt.mpr (hrel.1 h1.1))
        · exact absurd h2.2 (not_lt.mpr (hrel.2 h2.1))
        · rfl
      rw [Finset.prod_eq_zero (Finset.mem_univ k) h0, mul_zero]
    · push Not at hnodes
      obtain ⟨k, hk⟩ := hnodes
      rcases hp0 : p k.castSucc with _ | v
      · cases hk0 : k.val with
        | zero =>
          have h0 : (0 : Fin (2 * n + 1)) = k.castSucc := by ext; simp [hk0]
          rw [h0, hp0, mvInit_none]
          split_ifs with hn0
          · subst hn0; exact Fin.elim0 k
          · simp
        | succ m =>
          let k' : Fin (2 * n) := ⟨m, by omega⟩
          have hk' : k'.succ = k.castSucc := by ext; simp [k', hk0]
          have hw0 : mvWeight g k' (p k'.castSucc) (p k'.succ) = 0 := by
            rw [hk', hp0]
            rcases p k'.castSucc with _ | u
            · simp
            · rw [mvWeight_some_none]
              have hne : k'.val + 1 ≠ 2 * n := by simp [k']; omega
              simp [hne]
          rw [Finset.prod_eq_zero (Finset.mem_univ k') hw0, mul_zero]
      · have h0 : k.val = 0 ∧ ¬ (v.head.val = 0 ∧ v.curr.val = 0) :=
          ⟨(hk v hp0).1, fun h1 ↦ (hk v hp0).2 h1.1 h1.2⟩
        have hp_zero : (0 : Fin (2 * n + 1)) = k.castSucc := by ext; simp [h0.1]
        rw [hp_zero, hp0, mvInit_some]
        simp [h0.2]
  · rcases n with _ | n
    · have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      rcases hp0 : p 0 with _ | v
      · exact absurd (h0 ▸ hp0) hlast
      · exact Fin.elim0 v.head
    · let klast : Fin (2 * (n + 1)) := ⟨2 * n + 1, by omega⟩
      have hksucc : klast.succ = Fin.last (2 * (n + 1)) := by ext; simp [klast, Fin.last]; omega
      rcases hpl : p (Fin.last (2 * (n + 1))) with _ | v
      · exact absurd hpl hlast
      · have hw0 : mvWeight g klast (p klast.castSucc) (p klast.succ) = 0 := by
          rw [hksucc, hpl]
          rcases p klast.castSucc with _ | u
          · simp
          · rw [mvWeight_some_some]
            have hnotlt : ¬ klast.val + 1 < 2 * (n + 1) := by simp [klast]; omega
            simp [hnotlt]
        rw [Finset.prod_eq_zero (Finset.mem_univ klast) hw0, mul_zero]

private noncomputable def pathNodes {n : ℕ} (p : Fin (2 * n + 1) → Option (MVNode n))
    (hp : IsValidMVPath n p) : List (MVNode n) :=
  List.ofFn fun k : Fin (2 * n) ↦ Classical.choose (hp.2.1 k)

private lemma pathNodes_length {n : ℕ} (p : Fin (2 * n + 1) → Option (MVNode n))
    (hp : IsValidMVPath n p) : (pathNodes p hp).length = 2 * n := by
  simp [pathNodes]

private lemma pathNodes_getElem {n : ℕ} (p : Fin (2 * n + 1) → Option (MVNode n))
    (hp : IsValidMVPath n p) (k : ℕ) (hk : k < 2 * n) :
    p ⟨k, by omega⟩ =
      some (GetElem.getElem (pathNodes p hp) k (by rw [pathNodes_length]; exact hk)) := by
  simp only [pathNodes, List.getElem_ofFn]
  exact (Classical.choose_spec (hp.2.1 ⟨k, hk⟩)).1

private lemma takeCycleBody_spec {n : ℕ} (h : Fin (2 * n)) :
    ∀ (l : List (MVNode n)),
      (∀ (u : MVNode n) (us : List (MVNode n)), l = u :: us →
        (u.head = h ∧ h < u.curr) ∨ (u.head = u.curr ∧ h < u.head)) →
      (∀ i (hi : i + 1 < l.length),
        let u := GetElem.getElem l i (by omega)
        let v := GetElem.getElem l (i + 1) hi
        (u.head = v.head ∧ u.head < v.curr) ∨ (v.head = v.curr ∧ u.head < v.head)) →
      let res := takeCycleBody h l
      l = res.1.map (fun e ↦ (⟨h, e⟩ : MVNode n)) ++ res.2 ∧
      (∀ x ∈ res.1, h < x) ∧
      (∀ (u : MVNode n) (us : List (MVNode n)), res.2 = u :: us →
        u.head = u.curr ∧ h < u.head)
  | [], _, _ => by simp [takeCycleBody]
  | u :: us, hfirst, hadj => by
    dsimp [takeCycleBody]
    have h0 := hfirst u us rfl
    split_ifs with hcond
    · have hu_eq : (⟨h, u.curr⟩ : MVNode n) = u := by ext <;> simp [hcond.1]
      have hu_gt : h < u.curr := by
        rcases h0 with ⟨_, hlt⟩ | ⟨heq, _⟩
        · exact hlt
        · exact absurd (heq.symm.trans hcond.1) hcond.2
      have hfirst_us :
          ∀ (w : MVNode n) (ws : List (MVNode n)), us = w :: ws →
            (w.head = h ∧ h < w.curr) ∨ (w.head = w.curr ∧ h < w.head) := by
        intro w ws hus
        subst hus
        have h01 := hadj 0 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, hcond.1] at h01
        rcases h01 with ⟨heq, hlt⟩ | h2
        · exact Or.inl ⟨heq.symm, hlt⟩
        · exact Or.inr h2
      have ih := takeCycleBody_spec h us hfirst_us
        (fun i hi ↦ hadj (i + 1) (Nat.succ_lt_succ hi))
      refine ⟨?_, ?_, ih.2.2⟩
      · simp only [List.map_cons, hu_eq, List.cons_append]
        congr 1
        exact ih.1
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hu_gt
        · exact ih.2.1 x hx'
    · refine ⟨rfl, ?_, ?_⟩
      · intro x hx
        cases hx
      · intro w ws hws
        simp only [List.cons.injEq] at hws
        rcases hws with ⟨rfl, rfl⟩
        rcases h0 with ⟨hh, hlt⟩ | ⟨heq, hlt⟩
        · exact absurd ⟨hh, ne_of_gt hlt⟩ hcond
        · exact ⟨heq, hlt⟩

private lemma nodesToCycles_spec {n : ℕ} :
    ∀ (l : List (MVNode n)),
      (∀ (u : MVNode n) (us : List (MVNode n)), l = u :: us → u.head = u.curr) →
      (∀ i (hi : i + 1 < l.length),
        let u := GetElem.getElem l i (by omega)
        let v := GetElem.getElem l (i + 1) hi
        (u.head = v.head ∧ u.head < v.curr) ∨ (v.head = v.curr ∧ u.head < v.head)) →
      let cs := nodesToCycles l
      cyclesToNodes cs = l ∧
      (∀ c ∈ cs, c ≠ []) ∧
      (∀ c ∈ cs, ∀ x ∈ c.tail, ∀ hc : c ≠ [], c.head hc < x) ∧
      (∀ i j (hi : i < cs.length) (hj : j < cs.length), i < j →
        ∀ (hci : cs[i] ≠ []) (hcj : cs[j] ≠ []), cs[i].head hci < cs[j].head hcj) ∧
      (∀ (u : MVNode n) (us : List (MVNode n)) (hcs : 0 < cs.length),
        l = u :: us → ∀ (hc0 : cs[0] ≠ []), (cs[0]).head hc0 = u.head)
  | [], _, _ => by
    rw [nodesToCycles]
    simp [cyclesToNodes]
  | v :: vs, hstart, hadj => by
    have hv_eq : v.head = v.curr := hstart v vs rfl
    have hfirst_vs :
        ∀ (w : MVNode n) (ws : List (MVNode n)), vs = w :: ws →
          (w.head = v.head ∧ v.head < w.curr) ∨ (w.head = w.curr ∧ v.head < w.head) := by
      intro w ws hvs
      subst hvs
      have h01 := hadj 0 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h01
      rcases h01 with ⟨heq, hlt⟩ | h2
      · exact Or.inl ⟨heq.symm, hlt⟩
      · exact Or.inr h2
    have hbody := takeCycleBody_spec v.head vs hfirst_vs
      (fun i hi ↦ hadj (i + 1) (Nat.succ_lt_succ hi))
    have hrem_adj :
        ∀ i (hi : i + 1 < (takeCycleBody v.head vs).2.length),
          let u := GetElem.getElem (takeCycleBody v.head vs).2 i (by omega)
          let w := GetElem.getElem (takeCycleBody v.head vs).2 (i + 1) hi
          (u.head = w.head ∧ u.head < w.curr) ∨ (w.head = w.curr ∧ u.head < w.head) := by
      intro i hi
      let m := (takeCycleBody v.head vs).1.length
      have hvs_eq : vs = (takeCycleBody v.head vs).1.map (fun e ↦ (⟨v.head, e⟩ : MVNode n)) ++
          (takeCycleBody v.head vs).2 := hbody.1
      have hlen_map : ((takeCycleBody v.head vs).1.map (fun e ↦ (⟨v.head, e⟩ : MVNode n))).length =
          m := List.length_map _
      have h1 : GetElem.getElem (v :: vs) (m + 1 + i)
          (by rw [List.length_cons, hvs_eq, List.length_append, hlen_map]; omega) =
          GetElem.getElem (takeCycleBody v.head vs).2 i (by omega) := by
        have hstep1 : GetElem.getElem (v :: vs) (m + 1 + i)
            (by rw [List.length_cons, hvs_eq, List.length_append, hlen_map]; omega) =
            GetElem.getElem
              ((takeCycleBody v.head vs).1.map (fun e ↦ (⟨v.head, e⟩ : MVNode n)) ++
                (takeCycleBody v.head vs).2)
              (m + i) (by rw [List.length_append, hlen_map]; omega) := by
          have hidx1 : m + 1 + i = (m + i) + 1 := by omega
          simp only [hidx1, List.getElem_cons_succ]
          congr 1
        rw [hstep1, List.getElem_append_right (by omega)]
        congr 1; omega
      have h2 : GetElem.getElem (v :: vs) (m + 1 + i + 1)
          (by rw [List.length_cons, hvs_eq, List.length_append, hlen_map]; omega) =
          GetElem.getElem (takeCycleBody v.head vs).2 (i + 1) hi := by
        have hstep2 : GetElem.getElem (v :: vs) (m + 1 + i + 1)
            (by rw [List.length_cons, hvs_eq, List.length_append, hlen_map]; omega) =
            GetElem.getElem
              ((takeCycleBody v.head vs).1.map (fun e ↦ (⟨v.head, e⟩ : MVNode n)) ++
                (takeCycleBody v.head vs).2)
              (m + i + 1) (by rw [List.length_append, hlen_map]; omega) := by
          have hidx2 : m + 1 + i + 1 = (m + i + 1) + 1 := by omega
          simp only [hidx2, List.getElem_cons_succ]
          congr 1
        rw [hstep2, List.getElem_append_right (by omega)]
        congr 1; omega
      have hstep := hadj (m + 1 + i)
        (by rw [List.length_cons, hvs_eq, List.length_append, hlen_map]; omega)
      rw [h1, h2] at hstep
      exact hstep
    have ih := nodesToCycles_spec (takeCycleBody v.head vs).2
      (fun u us hrem ↦ (hbody.2.2 u us hrem).1) hrem_adj
    rw [nodesToCycles]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [cyclesToNodes, List.map_cons, hv_eq, List.cons_append]
      congr 1
      · ext <;> simp [hv_eq]
      · rw [← hv_eq, ih.1]
        exact hbody.1.symm
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact List.cons_ne_nil _ _
      · exact ih.2.1 c hc'
    · intro c hc x hx hne
      rcases List.mem_cons.mp hc with rfl | hc'
      · simp only [List.head_cons, List.tail_cons] at hx ⊢
        rw [← hv_eq]
        exact hbody.2.1 x hx
      · exact ih.2.2.1 c hc' x hx hne
    · intro i j hi hj hij hci hcj
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.head_cons]
          obtain ⟨u, us, hrem_eq⟩ : ∃ u us, (takeCycleBody v.head vs).2 = u :: us := by
            rcases hrem : (takeCycleBody v.head vs).2 with _ | ⟨u, us⟩
            · rw [hrem, nodesToCycles] at hj
              simp at hj
            · exact ⟨u, us, rfl⟩
          have hj_rem : j' < (nodesToCycles (takeCycleBody v.head vs).2).length :=
            Nat.lt_of_succ_lt_succ hj
          have hhead_u := ih.2.2.2.2 u us (Nat.zero_lt_of_lt hj_rem) hrem_eq
            (ih.2.1 _ (List.getElem_mem (Nat.zero_lt_of_lt hj_rem)))
          have h0_le_j' : (nodesToCycles (takeCycleBody v.head vs).2)[0].head
              (ih.2.1 _ (List.getElem_mem (Nat.zero_lt_of_lt hj_rem))) ≤
              (nodesToCycles (takeCycleBody v.head vs).2)[j'].head hcj := by
            cases j' with
            | zero => exact le_rfl
            | succ j'' =>
              exact le_of_lt (ih.2.2.2.1 0 (j'' + 1)
                (Nat.zero_lt_of_lt hj_rem) hj_rem (Nat.zero_lt_succ _) _ _)
          have hlt_u : v.head < u.head := (hbody.2.2 u us hrem_eq).2
          rw [← hv_eq]
          exact lt_of_lt_of_le (lt_of_lt_of_eq hlt_u hhead_u.symm) h0_le_j'
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem_cons_succ]
          exact ih.2.2.2.1 i' j' (Nat.lt_of_succ_lt_succ hi)
            (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij) _ _
    · intro u us _ heq hc0
      simp only [List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      simp [hv_eq]
termination_by l => l.length
decreasing_by
  exact Nat.lt_succ_of_le (takeCycleBody_snd_length_le v.head vs)

private lemma pathNodes_nodesToCycles_spec {n : ℕ} (p : Fin (2 * n + 1) → Option (MVNode n))
    (hp : IsValidMVPath n p) :
    let l := pathNodes p hp
    let cs := nodesToCycles l
    cyclesToNodes cs = l ∧
    (∀ c ∈ cs, c ≠ []) ∧
    (∀ c ∈ cs, ∀ x ∈ c.tail, ∀ hc : c ≠ [], c.head hc < x) ∧
    (∀ i j (hi : i < cs.length) (hj : j < cs.length), i < j →
      ∀ (hci : cs[i] ≠ []) (hcj : cs[j] ≠ []), cs[i].head hci < cs[j].head hcj) ∧
    (∀ (u : MVNode n) (us : List (MVNode n)) (hcs : 0 < cs.length),
      l = u :: us → ∀ (hc0 : cs[0] ≠ []), (cs[0]).head hc0 = u.head) :=
  nodesToCycles_spec (pathNodes p hp)
    (fun u us heq ↦ by
      have hlt0 : 0 < 2 * n := by rw [← pathNodes_length p hp, heq]; simp
      have h0 := (Classical.choose_spec (hp.2.1 ⟨0, hlt0⟩)).2 rfl
      have hu_eq : Classical.choose (hp.2.1 ⟨0, hlt0⟩) = u := by
        have hget : GetElem.getElem (pathNodes p hp) 0
            (by rw [pathNodes_length]; exact hlt0) = u := by simp [heq]
        simpa [pathNodes] using hget
      rw [hu_eq] at h0; ext; omega)
    (fun i hi ↦ by
      rw [pathNodes_length] at hi
      exact hp.2.2 ⟨i, by omega⟩ _ _ (pathNodes_getElem p hp i (by omega))
        (pathNodes_getElem p hp (i + 1) hi))

private noncomputable def pathToClowSeq {n : ℕ} (p : Fin (2 * n + 1) → Option (MVNode n))
    (hp : IsValidMVPath n p) : ClowSeq n :=
  have hspec := pathNodes_nodesToCycles_spec p hp
  { cycles := nodesToCycles (pathNodes p hp)
    cycles_nonempty := hspec.2.1
    head_lt_tail := hspec.2.2.1
    heads_sorted := fun i j hi hj hij ↦ hspec.2.2.2.1 i j hi hj hij _ _
    first_head_zero := by
      intro hpos
      obtain ⟨u, us, hpn⟩ : ∃ u us, pathNodes p hp = u :: us := by
        rcases hpn0 : pathNodes p hp with _ | ⟨u, us⟩
        · rw [hpn0, nodesToCycles] at hpos; simp at hpos
        · exact ⟨u, us, rfl⟩
      have hlt0 : 0 < 2 * n := by rw [← pathNodes_length p hp, hpn]; simp
      have hhead := hspec.2.2.2.2 u us hpos hpn (hspec.2.1 _ (List.getElem_mem hpos))
      have h0_spec := (Classical.choose_spec (hp.2.1 ⟨0, hlt0⟩)).2 rfl
      have hu_eq : Classical.choose (hp.2.1 ⟨0, hlt0⟩) = u := by
        have hget : GetElem.getElem (pathNodes p hp) 0
            (by rw [pathNodes_length]; exact hlt0) = u := by simp [hpn]
        simpa [pathNodes] using hget
      rw [hu_eq] at h0_spec; rw [hhead, h0_spec.1]
    length_flatten := by
      rw [← cyclesToNodes_length]
      exact (congrArg List.length hspec.1).trans (pathNodes_length p hp) }

private lemma clowSeq_toPath_valid {n : ℕ} (W : ClowSeq n) : IsValidMVPath n W.toPath := by
  refine ⟨by simp [ClowSeq.toPath, Fin.last], fun k ↦ ?_, fun k u v hu hv ↦ ?_⟩
  · refine ⟨GetElem.getElem (cyclesToNodes W.cycles) k.val
      (by rw [cyclesToNodes_length, W.length_flatten]; exact k.isLt),
      by simp [ClowSeq.toPath, k.isLt], fun hk0 ↦ ?_⟩
    obtain ⟨c, cs, hcs⟩ : ∃ c cs, W.cycles = c :: cs := by
      rcases h : W.cycles with _ | ⟨c, cs⟩
      · have hlen := W.length_flatten; simp [h] at hlen; omega
      · exact ⟨c, cs, rfl⟩
    obtain ⟨h, xs, hc⟩ : ∃ h xs, c = h :: xs := by
      rcases hc : c with _ | ⟨h, xs⟩
      · exact absurd rfl (W.cycles_nonempty [] (hc ▸ hcs ▸ List.mem_cons_self))
      · exact ⟨h, xs, rfl⟩
    have h0_val := W.first_head_zero (by rw [hcs]; simp)
    simp only [hcs, hc, List.getElem_cons_zero, List.head_cons] at h0_val
    simp [hk0, hcs, hc, cyclesToNodes, h0_val]
  · have hkl : k.val + 1 < 2 * n := by by_contra hge; simp [ClowSeq.toPath, hge] at hv
    simp only [ClowSeq.toPath, Fin.val_castSucc, k.isLt, ↓reduceDIte, Option.some.injEq,
      Fin.val_succ, hkl] at hu hv
    subst hu hv
    suffices hadj_gen :
        ∀ (cs : List (List (Fin (2 * n)))) (hne : ∀ c ∈ cs, c ≠ []),
          (∀ c ∈ cs, ∀ x ∈ c.tail, ∀ hc : c ≠ [], c.head hc < x) →
          (∀ i j (hi : i < cs.length) (hj : j < cs.length), i < j →
            cs[i].head (hne _ (List.getElem_mem hi)) < cs[j].head (hne _ (List.getElem_mem hj))) →
          ∀ (m : ℕ) (hm : m + 1 < (cyclesToNodes cs).length),
            let u := GetElem.getElem (cyclesToNodes cs) m (by omega)
            let v := GetElem.getElem (cyclesToNodes cs) (m + 1) hm
            (u.head = v.head ∧ u.head < v.curr) ∨ (v.head = v.curr ∧ u.head < v.head) from
      hadj_gen W.cycles W.cycles_nonempty W.head_lt_tail W.heads_sorted k.val
        (by rw [cyclesToNodes_length, W.length_flatten]; exact hkl)
    intro cs
    induction cs with
    | nil => intro _ _ _ m hm; simp [cyclesToNodes] at hm
    | cons c rest ih =>
      intro hne htail hsort m hm
      rcases c with _ | ⟨h, xs⟩
      · exact absurd rfl (hne [] List.mem_cons_self)
      · have hxs_gt : ∀ x ∈ xs, h < x := fun x hx ↦
          htail (h :: xs) List.mem_cons_self x hx (List.cons_ne_nil h xs)
        have hlen_tot : (cyclesToNodes ((h :: xs) :: rest)).length =
            (xs.length + 1) + (cyclesToNodes rest).length := by simp [cyclesToNodes]; omega
        by_cases hm_lt : m + 1 < xs.length + 1
        · have hu_eq : GetElem.getElem (cyclesToNodes ((h :: xs) :: rest)) m (by omega) =
              ⟨h, GetElem.getElem (h :: xs) m (by simp; omega)⟩ := by
            simp only [cyclesToNodes]; rw [List.getElem_append_left (by simp; omega)]
            simp only [List.getElem_map]
          have hv_eq : GetElem.getElem (cyclesToNodes ((h :: xs) :: rest)) (m + 1) hm =
              ⟨h, GetElem.getElem (h :: xs) (m + 1) (by simp; omega)⟩ := by
            simp only [cyclesToNodes]; rw [List.getElem_append_left (by simp; omega)]
            simp only [List.getElem_map]
          rw [hu_eq, hv_eq]; left; refine ⟨rfl, ?_⟩
          simp only [List.getElem_cons_succ]; exact hxs_gt _ (List.getElem_mem (by omega))
        · by_cases hm_eq : m + 1 = xs.length + 1
          · have hu_eq : GetElem.getElem (cyclesToNodes ((h :: xs) :: rest)) m (by omega) =
                ⟨h, GetElem.getElem (h :: xs) m (by simp; omega)⟩ := by
              simp only [cyclesToNodes]; rw [List.getElem_append_left (by simp; omega)]
              simp only [List.getElem_map]
            have hv_eq : GetElem.getElem (cyclesToNodes ((h :: xs) :: rest)) (m + 1) hm =
                GetElem.getElem (cyclesToNodes rest) 0 (by omega) := by
              simp only [cyclesToNodes]; rw [List.getElem_append_right (by simp; omega)]
              congr 1; simp; omega
            rcases rest with _ | ⟨c₂, rest₂⟩
            · simp [cyclesToNodes] at hm; omega
            · rcases c₂ with _ | ⟨h₂, ys⟩
              · exact absurd rfl (hne [] (List.mem_cons_of_mem _ List.mem_cons_self))
              · have hv0 : GetElem.getElem (cyclesToNodes ((h₂ :: ys) :: rest₂)) 0
                    (by simp [cyclesToNodes]) = ⟨h₂, h₂⟩ := by simp [cyclesToNodes]
                rw [hu_eq, hv_eq, hv0]; right; refine ⟨rfl, ?_⟩
                have hlt := hsort 0 1 (Nat.zero_lt_succ _) (Nat.succ_lt_succ (Nat.zero_lt_succ _))
                  (Nat.zero_lt_succ _)
                simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.head_cons] at hlt
                exact hlt
          · have hm_sub : m - (xs.length + 1) + 1 < (cyclesToNodes rest).length := by omega
            have hu_eq : GetElem.getElem (cyclesToNodes ((h :: xs) :: rest)) m (by omega) =
                GetElem.getElem (cyclesToNodes rest) (m - (xs.length + 1)) (by omega) := by
              simp only [cyclesToNodes]; rw [List.getElem_append_right (by simp; omega)]
              simp [List.length_map]
            have hv_eq : GetElem.getElem (cyclesToNodes ((h :: xs) :: rest)) (m + 1) hm =
                GetElem.getElem (cyclesToNodes rest) (m - (xs.length + 1) + 1) hm_sub := by
              simp only [cyclesToNodes]; rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_map, List.length_cons]; congr 1; omega
            rw [hu_eq, hv_eq]
            exact ih (fun c hc ↦ hne c (List.mem_cons_of_mem _ hc))
              (fun c hc x hx hnc ↦ htail c (List.mem_cons_of_mem _ hc) x hx hnc)
              (fun i j hi hj hij ↦ hsort (i + 1) (j + 1)
                (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij))
              (m - (xs.length + 1)) hm_sub

private lemma pathToClowSeq_toPath {n : ℕ} (W : ClowSeq n) :
    pathToClowSeq W.toPath (clowSeq_toPath_valid W) = W := by
  apply cyclesToNodes_injective_of_clow
  refine (pathNodes_nodesToCycles_spec W.toPath (clowSeq_toPath_valid W)).1.trans ?_
  apply List.ext_getElem
  · rw [pathNodes_length, cyclesToNodes_length, W.length_flatten]
  · intro i hi1 hi2
    have hlt : i < 2 * n := by rw [pathNodes_length] at hi1; exact hi1
    have h1 := pathNodes_getElem W.toPath (clowSeq_toPath_valid W) i hlt
    have h2 : W.toPath ⟨i, by omega⟩ =
        some (GetElem.getElem (cyclesToNodes W.cycles) i hi2) := by simp [ClowSeq.toPath, hlt]
    rw [h1, Option.some.injEq] at h2; exact h2

private lemma clowSeq_toPath_pathToClowSeq {n : ℕ} (p : Fin (2 * n + 1) → Option (MVNode n))
    (hp : IsValidMVPath n p) : (pathToClowSeq p hp).toPath = p := by
  ext ⟨k, hk⟩
  by_cases hlt : k < 2 * n
  · simp only [ClowSeq.toPath, hlt, ↓reduceDIte]
    have hget :
        GetElem.getElem (cyclesToNodes (pathToClowSeq p hp).cycles) k
          (by rw [cyclesToNodes_length, (pathToClowSeq p hp).length_flatten]; exact hlt) =
        GetElem.getElem (pathNodes p hp) k (by rw [pathNodes_length]; exact hlt) := by
      congr 1; exact (pathNodes_nodesToCycles_spec p hp).1
    rw [hget, ← pathNodes_getElem p hp k hlt]
  · have hlast : (⟨k, hk⟩ : Fin (2 * n + 1)) = Fin.last (2 * n) := by ext; simp [Fin.last]; omega
    simp [ClowSeq.toPath, hlt, hlast, hp.1]

private def suffixPathWeight {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : ℕ → List (MVNode n) → R
  | _, [] => 1
  | l, [u] => if l + 1 = 2 * n then -g u.curr u.head else 0
  | l, u :: v :: vs =>
    (if l + 1 < 2 * n then
      if u.head = v.head ∧ u.head < v.curr then g u.curr v.curr
      else if v.head = v.curr ∧ u.head < v.head then -g u.curr u.head
      else 0
    else 0) * suffixPathWeight g (l + 1) (v :: vs)

private lemma suffixPathWeight_cycle_body {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (h : Fin (2 * n)) :
    ∀ (prev : Fin (2 * n)) (xs : List (Fin (2 * n))) (rem : List (MVNode n)) (l : ℕ),
      (∀ x ∈ xs, h < x) →
      (∀ (w : MVNode n) (ws : List (MVNode n)), rem = w :: ws → w.head = w.curr ∧ h < w.head) →
      l + xs.length + 1 + rem.length = 2 * n →
      suffixPathWeight g l (⟨h, prev⟩ :: (xs.map (fun e ↦ (⟨h, e⟩ : MVNode n)) ++ rem)) =
        -loopWeightGo g h prev xs * suffixPathWeight g (l + xs.length + 1) rem
  | prev, [], [], l, _, _, hlen => by
    have hl : l + 1 = 2 * n := by simp at hlen; omega
    simp [suffixPathWeight, hl]
  | prev, [], w :: ws, l, _, hrem, hlen => by
    obtain ⟨hw_eq, hw_gt⟩ := hrem w ws rfl
    have hl : l + 1 < 2 * n := by simp at hlen; omega
    rw [hw_eq] at hw_gt
    simp [suffixPathWeight, hl, hw_eq, ne_of_lt hw_gt, hw_gt]
  | prev, b :: bs, rem, l, hxs, hrem, hlen => by
    have hb : h < b := hxs b List.mem_cons_self
    have hl : l + 1 < 2 * n := by simp at hlen; omega
    have ih := suffixPathWeight_cycle_body g h b bs rem (l + 1)
      (fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy)) hrem (by simp at hlen ⊢; omega)
    simp only [List.map_cons, List.cons_append, suffixPathWeight, hl, ↓reduceIte, hb, and_self,
      loopWeightGo_cons]
    rw [ih, show l + 1 + bs.length + 1 = l + (b :: bs).length + 1 by simp; omega]
    ring

private lemma suffixPathWeight_cyclesToNodes {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    ∀ (cs : List (List (Fin (2 * n)))) (l : ℕ) (hne : ∀ c ∈ cs, c ≠ []),
      (∀ c ∈ cs, ∀ x ∈ c.tail, ∀ hc : c ≠ [], c.head hc < x) →
      (∀ i j (hi : i < cs.length) (hj : j < cs.length), i < j →
        cs[i].head (hne _ (List.getElem_mem hi)) < cs[j].head (hne _ (List.getElem_mem hj))) →
      l + cs.flatten.length = 2 * n →
      suffixPathWeight g l (cyclesToNodes cs) =
        (-1 : R) ^ cs.length * (cs.map (loopWeight g)).prod
  | [], _, _, _, _, _ => by simp [cyclesToNodes, suffixPathWeight]
  | [] :: _, _, hne, _, _, _ => absurd rfl (hne [] List.mem_cons_self)
  | (h :: xs) :: rest, l, hne, htail, hsort, hlen => by
    have hxs_gt : ∀ x ∈ xs, h < x := fun x hx ↦
      htail (h :: xs) List.mem_cons_self x hx (List.cons_ne_nil h xs)
    have hrem_spec :
        ∀ (w : MVNode n) (ws : List (MVNode n)),
          cyclesToNodes rest = w :: ws → w.head = w.curr ∧ h < w.head := by
      intro w ws hrem
      rcases rest with _ | ⟨c₂, rest₂⟩
      · simp [cyclesToNodes] at hrem
      · rcases c₂ with _ | ⟨h₂, ys⟩
        · exact absurd rfl (hne [] (List.mem_cons_of_mem _ List.mem_cons_self))
        · simp only [cyclesToNodes, List.map_cons, List.cons_append, List.cons.injEq] at hrem
          rcases hrem with ⟨rfl, _⟩
          have hlt := hsort 0 1 (Nat.zero_lt_succ _) (Nat.succ_lt_succ (Nat.zero_lt_succ _))
            (Nat.zero_lt_succ _)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.head_cons] at hlt
          exact ⟨rfl, hlt⟩
    have hlen' : l + xs.length + 1 + (cyclesToNodes rest).length = 2 * n := by
      rw [cyclesToNodes_length]
      simp only [List.flatten_cons, List.length_append, List.length_cons] at hlen; omega
    simp only [cyclesToNodes, List.map_cons, List.cons_append]
    rw [suffixPathWeight_cycle_body g h h xs (cyclesToNodes rest) l hxs_gt hrem_spec hlen',
      suffixPathWeight_cyclesToNodes g rest (l + xs.length + 1)
        (fun c hc ↦ hne c (List.mem_cons_of_mem _ hc))
        (fun c hc x hx hnc ↦ htail c (List.mem_cons_of_mem _ hc) x hx hnc)
        (fun i j hi hj hij ↦ hsort (i + 1) (j + 1)
          (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij))
        (by simp only [List.flatten_cons, List.length_append, List.length_cons] at hlen; omega)]
    simp only [loopWeight_cons, List.length_cons, List.prod_cons, pow_succ']; ring

private lemma prod_mvWeight_eq_suffixPathWeight {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (W : ClowSeq n) :
    ∀ (m : ℕ) (hm : m ≤ 2 * n),
      (∏ j : Fin (2 * n - m),
        mvWeight g ⟨m + j.val, by omega⟩
          (W.toPath ⟨m + j.val, by omega⟩) (W.toPath ⟨m + j.val + 1, by omega⟩)) =
      suffixPathWeight g m ((cyclesToNodes W.cycles).drop m) := by
  suffices hgen :
      ∀ (d m : ℕ) (hm : m ≤ 2 * n), 2 * n - m = d →
        (∏ j : Fin (2 * n - m),
          mvWeight g ⟨m + j.val, by omega⟩
            (W.toPath ⟨m + j.val, by omega⟩) (W.toPath ⟨m + j.val + 1, by omega⟩)) =
        suffixPathWeight g m ((cyclesToNodes W.cycles).drop m) from
    fun m hm ↦ hgen (2 * n - m) m hm rfl
  intro d
  induction d with
  | zero =>
    intro m hm hd
    have hm_eq : m = 2 * n := by omega
    subst hm_eq
    have hlen_nodes : (cyclesToNodes W.cycles).length = 2 * n := by
      rw [cyclesToNodes_length, W.length_flatten]
    rw [List.drop_of_length_le (by omega), suffixPathWeight]
    exact Finset.prod_eq_one fun j _ ↦ False.elim (by have := j.isLt; omega)
  | succ d ih =>
    intro m hm hd
    have hm_lt : m < 2 * n := by omega
    have hlen_nodes : (cyclesToNodes W.cycles).length = 2 * n := by
      rw [cyclesToNodes_length, W.length_flatten]
    have hcast :
        (∏ j : Fin (2 * n - m),
          mvWeight g ⟨m + j.val, by omega⟩
            (W.toPath ⟨m + j.val, by omega⟩) (W.toPath ⟨m + j.val + 1, by omega⟩)) =
        ∏ j : Fin (d + 1),
          mvWeight g ⟨m + j.val, by omega⟩
            (W.toPath ⟨m + j.val, by omega⟩) (W.toPath ⟨m + j.val + 1, by omega⟩) :=
      Finset.prod_bij (fun j _ ↦ ⟨j.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hcast, Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    have hfirst_node : W.toPath ⟨m, by omega⟩ =
        some (GetElem.getElem (cyclesToNodes W.cycles) m (by omega)) := by
      simp [ClowSeq.toPath, hm_lt]
    by_cases hm1 : m + 1 < 2 * n
    · have hdrop1 : (cyclesToNodes W.cycles).drop m =
          GetElem.getElem (cyclesToNodes W.cycles) m (by omega) ::
            GetElem.getElem (cyclesToNodes W.cycles) (m + 1) (by omega) ::
              (cyclesToNodes W.cycles).drop (m + 2) := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
      have hsecond_node : W.toPath ⟨m + 1, by omega⟩ =
          some (GetElem.getElem (cyclesToNodes W.cycles) (m + 1) (by omega)) := by
        simp [ClowSeq.toPath, hm1]
      have htail_cast :
          (∏ i : Fin d, mvWeight g ⟨m + (i.val + 1), by omega⟩
            (W.toPath ⟨m + (i.val + 1), by omega⟩) (W.toPath ⟨m + (i.val + 1) + 1, by omega⟩)) =
          ∏ i : Fin (2 * n - (m + 1)), mvWeight g ⟨m + 1 + i.val, by omega⟩
            (W.toPath ⟨m + 1 + i.val, by omega⟩) (W.toPath ⟨m + 1 + i.val + 1, by omega⟩) :=
        Finset.prod_bij (fun i _ ↦ ⟨i.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ ↦ by
            have heq1 : (⟨m + (i.val + 1), by omega⟩ : Fin (2 * n)) = ⟨m + 1 + i.val, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have heq2 : (⟨m + (i.val + 1), by omega⟩ : Fin (2 * n + 1)) =
                ⟨m + 1 + i.val, by omega⟩ := Fin.ext (by dsimp; omega)
            have heq3 : (⟨m + (i.val + 1) + 1, by omega⟩ : Fin (2 * n + 1)) =
                ⟨m + 1 + i.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq1, heq2, heq3])
      rw [hdrop1, suffixPathWeight, htail_cast, ih (m + 1) (by omega) (by omega),
        List.drop_eq_getElem_cons (by omega), hfirst_node, hsecond_node, mvWeight_some_some]
    · have hm_eq : m + 1 = 2 * n := by omega
      have hd0 : d = 0 := by omega
      subst hd0
      have hm_le : 2 * n ≤ m + 1 := by omega
      have hdrop1 : (cyclesToNodes W.cycles).drop m =
          [GetElem.getElem (cyclesToNodes W.cycles) m (by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega),
          List.drop_of_length_le (by rw [hlen_nodes]; exact hm_le)]
      have hsecond_none : W.toPath ⟨m + 1, by omega⟩ = none := by simp [ClowSeq.toPath, hm1]
      rw [hdrop1, suffixPathWeight, hfirst_node, hsecond_none, mvWeight_some_none]; simp [hm_eq]

/-- Path weight of `W.toPath` in `mvGraph n g` equals `(W.sign : R) * W.weight g`. -/
theorem clowSeq_pathWeight {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (W : ClowSeq n) :
    (mvGraph n g).pathWeight W.toPath = (W.sign : R) * W.weight g := by
  rw [LayeredDAG.pathWeight_def, mvGraph_init_def, mvGraph_weight_def]
  have hinit : (mvInit n (W.toPath 0) : R) = 1 := by
    rcases n with _ | n
    · simp [ClowSeq.toPath]
    · rcases hcs : W.cycles with _ | ⟨c, cs⟩
      · have hlen := W.length_flatten; simp [hcs] at hlen
      · rcases c with _ | ⟨h, xs⟩
        · exact absurd rfl (W.cycles_nonempty [] (hcs ▸ List.mem_cons_self))
        · have h0_val := W.first_head_zero (by rw [hcs]; simp)
          simp only [hcs, List.getElem_cons_zero, List.head_cons] at h0_val
          simp [ClowSeq.toPath, hcs, cyclesToNodes, h0_val]
  have hprod :
      (∏ l : Fin (2 * n), mvWeight g l (W.toPath l.castSucc) (W.toPath l.succ)) =
        ∏ j : Fin (2 * n - 0),
          mvWeight g ⟨0 + j.val, by omega⟩
            (W.toPath ⟨0 + j.val, by omega⟩) (W.toPath ⟨0 + j.val + 1, by omega⟩) := by
    refine Finset.prod_bij (fun l _ ↦ ⟨l.val, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun l _ ↦ ?_)
    have heq1 : (⟨0 + l.val, by omega⟩ : Fin (2 * n)) = l := by ext; simp
    have heq2 : (⟨0 + l.val, by omega⟩ : Fin (2 * n + 1)) = l.castSucc := by ext; simp
    have heq3 : (⟨0 + l.val + 1, by omega⟩ : Fin (2 * n + 1)) = l.succ := by ext; simp
    rw [heq1, heq2, heq3]
  simp only [hinit, one_mul]
  rw [hprod, prod_mvWeight_eq_suffixPathWeight g W 0 (Nat.zero_le _),
    List.drop_zero, suffixPathWeight_cyclesToNodes g W.cycles 0 W.cycles_nonempty
      W.head_lt_tail W.heads_sorted (by rw [Nat.zero_add]; exact W.length_flatten),
    ClowSeq.sign_def, ClowSeq.weight_def]
  have heven : 2 * n + W.cycles.length = W.cycles.length + 2 * n := by omega
  rw [heven, pow_add, pow_mul]; push_cast; rw [one_pow, mul_one]

/-- Dynamic-programming evaluation of `mvGraph n g` equals the signed weight sum over all
clow sequences of order `n` (`main.tex:68-70`). -/
theorem mvGraph_eval_eq_sum_clowSeq (n : ℕ) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    (mvGraph n g).totalVal = ∑ W : ClowSeq n, (W.sign : R) * W.weight g := by
  classical
  rw [LayeredDAG.totalVal_eq_sum_paths]
  have hsplit :
      (∑ p : Fin (2 * n + 1) → Option (MVNode n), (mvGraph n g).pathWeight p) =
        ∑ p ∈ Finset.univ.filter (IsValidMVPath n), (mvGraph n g).pathWeight p := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _)
      (fun p _ hp ↦ pathWeight_eq_zero_of_not_valid g p (fun hv ↦ hp (Finset.mem_filter.mpr
        ⟨Finset.mem_univ p, hv⟩)))
  rw [hsplit]
  symm
  refine Finset.sum_bij (fun W _ ↦ W.toPath)
    (fun W _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, clowSeq_toPath_valid W⟩)
    (fun W₁ _ W₂ _ h ↦ by
      have h' :=
        congrArg (fun p ↦ if hp : IsValidMVPath n p then pathToClowSeq p hp else W₁) h
      simpa only [clowSeq_toPath_valid W₁, clowSeq_toPath_valid W₂, ↓reduceDIte,
        pathToClowSeq_toPath] using h')
    (fun p hp ↦ ⟨pathToClowSeq p (Finset.mem_filter.mp hp).2, Finset.mem_univ _,
      clowSeq_toPath_pathToClowSeq p (Finset.mem_filter.mp hp).2⟩)
    (fun W _ ↦ (clowSeq_pathWeight g W).symm)

/-! ### Mahajan-Vinay sign-reversing involution and determinant identity (`main.tex:68-70`) -/

private lemma loopWeightGo_append_singleton {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (head prev a : Fin (2 * n)) :
    ∀ rest : List (Fin (2 * n)),
      loopWeightGo g head prev (rest ++ [a]) = loopWeightGo g a prev rest * g a head
  | [] => by simp
  | x :: xs => by
    simp only [List.cons_append, loopWeightGo_cons, loopWeightGo_append_singleton g head x a xs]
    ring

/-- Rotating a cycle by `1` step preserves its propagator product `loopWeight g`. -/
theorem loopWeight_rotateOne {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    ∀ c : List (Fin (2 * n)), loopWeight g (c.rotate 1) = loopWeight g c
  | [] => rfl
  | [a] => by simp
  | a :: b :: rest => by
    have hrot : (a :: b :: rest).rotate 1 = b :: (rest ++ [a]) := rfl
    rw [hrot, loopWeight_cons, loopWeight_cons, loopWeightGo_cons,
      loopWeightGo_append_singleton g b b a rest, mul_comm]

/-- Cyclic rotation by any `k : ℕ` preserves `loopWeight g`. -/
theorem loopWeight_rotate {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (c : List (Fin (2 * n))) :
    ∀ k : ℕ, loopWeight g (c.rotate k) = loopWeight g c
  | 0 => by simp
  | k + 1 => by
    rw [← List.rotate_rotate, loopWeight_rotateOne, loopWeight_rotate g c k]

private lemma loopWeightGo_append_cons {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (head prev v : Fin (2 * n)) :
    ∀ (mid b : List (Fin (2 * n))),
      loopWeightGo g head prev (mid ++ v :: b) =
        loopWeightGo g v prev mid * loopWeightGo g head v b
  | [], b => by simp
  | x :: xs, b => by
    simp only [List.cons_append, loopWeightGo_cons, loopWeightGo_append_cons g head x v xs b]
    ring

private lemma loopWeightGo_splice {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (head prev : Fin (2 * n)) :
    ∀ (a : List (Fin (2 * n))) (v : Fin (2 * n)) (mid b : List (Fin (2 * n))),
      loopWeightGo g head prev (a ++ [v] ++ mid ++ [v] ++ b) =
        loopWeightGo g head prev (a ++ [v] ++ b) * loopWeight g (v :: mid)
  | [], v, mid, b => by
    simp only [List.nil_append, List.cons_append, List.append_assoc,
      loopWeightGo_cons, loopWeight_cons, loopWeightGo_append_cons g head v v mid b]
    ring
  | x :: xs, v, mid, b => by
    simp only [List.cons_append, loopWeightGo_cons, loopWeightGo_splice g head x xs v mid b]
    ring

/-- Splicing a closed sub-loop `v :: mid` at vertex `v` multiplies `loopWeight g` by
`loopWeight g (v :: mid)`. -/
theorem loopWeight_splice {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (a : List (Fin (2 * n)))
    (v : Fin (2 * n)) (mid b : List (Fin (2 * n))) :
    loopWeight g (a ++ [v] ++ mid ++ [v] ++ b) =
      loopWeight g (a ++ [v] ++ b) * loopWeight g (v :: mid) := by
  cases a with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.append_assoc,
      loopWeight_cons, loopWeightGo_append_cons g v v v mid b]
    ring
  | cons h a' =>
    simp only [List.cons_append, loopWeight_cons, loopWeightGo_splice g h h a' v mid b]

end

end Papers.arxiv_2309_13774
