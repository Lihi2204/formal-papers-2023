module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.InnsqHelpers
public import Papers.arxiv_2301_09234.RozoyPumping
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Refutation of 2-Pebble Computability for Inner Squaring

This module proves Claim `clm:reg-image-right-shape` and Theorem `thm:counterexample`
(`innsq ∉ Pebble 2`) of Kiefer–Nguyên–Pradic (`arXiv:2301.09234`, Section 3.3).

## Main definitions

* `Papers.arxiv_2301_09234.bAnbWord`: the word `b (a^n b)^r` over `{a, b, #}`.

## Main results

* `Papers.arxiv_2301_09234.exists_regularImage_of_innsq_pebble_two`: Claim
  `clm:reg-image-right-shape` — if a `Pebble 2` function coincides with `innsq` on
  `(a*b#)*#*`, then there is a regular image `L ⊆ b{a,b}*b` of factors of `innsq((a*b#)*#*)`
  containing `b(a^n b)^r` for arbitrarily large `n, r`.
* `Papers.arxiv_2301_09234.innsq_not_mem_pebble_two`: Theorem `thm:counterexample` —
  `innsq ∉ Pebble 2` (and in fact no `Pebble 2` function agrees with `innsq` on `(a*b#)*#*`).
-/

public section

namespace Papers.arxiv_2301_09234

/-! ## Words of the form `b (a^n b)^r` and `#`-free factors of `innsq((a*b#)*#*)` -/

/-- The word `b (a^n b)^r` over `{a, b, #}`. -/
@[expose] def bAnbWord (n r : ℕ) : List InnsqAlpha :=
  .b :: (List.replicate r (List.replicate n .a ++ [.b])).flatten

private theorem rep_anb_length (n t : ℕ) :
    ((List.replicate t (List.replicate n InnsqAlpha.a ++ [.b])).flatten).length = t * (n + 1) := by
  simp [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]

private theorem rep_anb_getElem (n t : ℕ) (k : ℕ)
    (hk : k < ((List.replicate t (List.replicate n InnsqAlpha.a ++ [.b])).flatten).length) :
    ((List.replicate t (List.replicate n InnsqAlpha.a ++ [.b])).flatten)[k]'hk =
      if k % (n + 1) = n then InnsqAlpha.b else .a := by
  induction t generalizing k with
  | zero => simp at hk
  | succ t ih =>
    simp only [List.replicate_succ, List.flatten_cons] at hk ⊢
    by_cases hlt : k < (List.replicate n InnsqAlpha.a ++ [InnsqAlpha.b]).length
    · rw [List.getElem_append_left hlt]
      have hlen : (List.replicate n InnsqAlpha.a ++ [InnsqAlpha.b]).length = n + 1 := by simp
      have hk_lt : k < n + 1 := by omega
      rw [Nat.mod_eq_of_lt hk_lt]
      by_cases hkn : k < n
      · rw [List.getElem_append_left (by simp [hkn])]
        simp [show k ≠ n by omega]
      · have hkeq : k = n := by omega
        subst hkeq
        rw [List.getElem_append_right (by simp)]
        simp
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      have hlen : (List.replicate n InnsqAlpha.a ++ [InnsqAlpha.b]).length = n + 1 := by simp
      have hsub : k - (List.replicate n InnsqAlpha.a ++ [InnsqAlpha.b]).length = k - (n + 1) := by
        rw [hlen]
      have hk' : k - (n + 1) <
          ((List.replicate t (List.replicate n InnsqAlpha.a ++ [.b])).flatten).length := by
        simp only [List.length_append, List.length_replicate, List.length_singleton] at hk; omega
      have hget := ih (k - (n + 1)) hk'
      have hmod : (k - (n + 1)) % (n + 1) = k % (n + 1) := by
        have hkge : n + 1 ≤ k := by omega
        have := Nat.add_mod_right (k - (n + 1)) (n + 1)
        rw [Nat.sub_add_cancel hkge] at this
        exact this.symm
      rw [← hmod]
      simpa [hsub] using hget

/-- Length of `bAnbWord n r`: `1 + r * (n + 1)`. -/
theorem bAnbWord_length (n r : ℕ) : (bAnbWord n r).length = 1 + r * (n + 1) := by
  simp [bAnbWord, Nat.add_comm]

private theorem bAnbWord_getElem (n r k : ℕ) (hk : k < (bAnbWord n r).length) :
    (bAnbWord n r)[k]'hk = if k % (n + 1) = 0 then .b else .a := by
  cases k with
  | zero => simp [bAnbWord]
  | succ k =>
    have hk' : k < ((List.replicate r (List.replicate n InnsqAlpha.a ++ [.b])).flatten).length := by
      simp only [bAnbWord, List.length_cons] at hk; omega
    simp only [bAnbWord, List.getElem_cons_succ, rep_anb_getElem n r k hk']
    have hiff : k % (n + 1) = n ↔ (k + 1) % (n + 1) = 0 := by
      have hdiv := Nat.div_add_mod k (n + 1)
      have hlt := Nat.mod_lt k (Nat.succ_pos n)
      constructor
      · intro h
        have : k + 1 = (n + 1) * (k / (n + 1) + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; linarith
        rw [this, Nat.mul_mod_right]
      · intro h
        have hlt1 : k % (n + 1) + 1 ≤ n + 1 := Nat.succ_le_of_lt hlt
        rcases eq_or_lt_of_le hlt1 with heq | hlt2
        · omega
        · have hmod : (k + 1) % (n + 1) = k % (n + 1) + 1 := by
            have hk1 : k + 1 = (n + 1) * (k / (n + 1)) + (k % (n + 1) + 1) := by linarith
            rw [hk1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
          omega
    by_cases h : k % (n + 1) = n
    · simp [h, hiff.1 h]
    · simp [h, mt hiff.2 h]

/-- Number of `b` occurrences in `bAnbWord n r`: `r + 1`. -/
theorem bAnbWord_count_b (n r : ℕ) : (bAnbWord n r).count .b = r + 1 := by
  have hrep :
      ((List.replicate r (List.replicate n InnsqAlpha.a ++ [.b])).flatten).count .b = r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [List.replicate_succ, List.flatten_cons, List.count_append, ih, List.count_append]
      have ha : (List.replicate n InnsqAlpha.a).count .b = 0 := by
        rw [List.count_eq_zero]; intro hm
        have := List.eq_of_mem_replicate hm; cases this
      rw [ha, List.count_singleton_self]; omega
  rw [bAnbWord, List.count_cons_self, hrep]

private theorem bAnbWord_count_hash (n r : ℕ) : (bAnbWord n r).count .hash = 0 := by
  rw [List.count_eq_zero]
  intro hm
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hm
  rw [bAnbWord_getElem n r k hk] at hkeq
  split_ifs at hkeq

private theorem bAnbWord_mem_shape (n r : ℕ) :
    (bAnbWord n r).head? = some .b ∧ (bAnbWord n r).getLast? = some .b ∧
      .hash ∉ bAnbWord n r := by
  refine ⟨rfl, ?_, fun hm => by
    have := List.count_pos_iff.2 hm; rw [bAnbWord_count_hash] at this; omega⟩
  have hne : bAnbWord n r ≠ [] := List.cons_ne_nil _ _
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne]
  congr 1
  rw [bAnbWord_getElem n r ((bAnbWord n r).length - 1) (by rw [bAnbWord_length]; omega)]
  have hmod : ((bAnbWord n r).length - 1) % (n + 1) = 0 := by
    rw [bAnbWord_length, show 1 + r * (n + 1) - 1 = r * (n + 1) by omega, Nat.mul_mod_left]
  simp [hmod]

private theorem infix_of_intercalate_hash {w : List InnsqAlpha} {xs : List (List InnsqAlpha)}
    (hno : .hash ∉ w) (hinf : w.IsInfix (List.intercalate [.hash] xs)) :
    w = [] ∨ ∃ blk ∈ xs, w.IsInfix blk := by
  induction xs with
  | nil =>
    left
    rcases hinf with ⟨l, r, h⟩
    simp only [List.intercalate, List.intersperse_nil, List.flatten_nil,
      List.append_eq_nil_iff] at h
    exact h.1.2
  | cons x xs ih =>
    cases xs with
    | nil =>
      right
      refine ⟨x, List.mem_cons_self, ?_⟩
      simpa [List.intercalate] using hinf
    | cons y ys =>
      have hflat : List.intercalate [.hash] (x :: y :: ys) =
          x ++ [.hash] ++ List.intercalate [.hash] (y :: ys) := by
        simp [List.intercalate, List.append_assoc]
      rw [hflat] at hinf
      rcases hinf with ⟨l, r, heq⟩
      by_cases hle : l.length + w.length ≤ x.length
      · right
        refine ⟨x, List.mem_cons_self, ?_⟩
        refine ⟨l, (x.drop (l.length + w.length)), ?_⟩
        have htake : x = (x ++ [InnsqAlpha.hash] ++
            List.intercalate [InnsqAlpha.hash] (y :: ys)).take x.length := by
          rw [List.append_assoc, List.take_left]
        have hlen_l : l.length ≤ x.length := by omega
        have hpre : x = l ++ w ++ r.take (x.length - (l.length + w.length)) := by
          conv_lhs => rw [htake, ← heq]
          rw [List.append_assoc, List.take_append,
            List.take_of_length_le hlen_l, List.take_append,
            List.take_of_length_le (show w.length ≤ x.length - l.length by omega),
            ← List.append_assoc, Nat.sub_sub]
        have hdrop : x.drop (l.length + w.length) = r.take (x.length - (l.length + w.length)) := by
          conv_lhs => rw [hpre]
          rw [← List.length_append, List.drop_left]
        rw [hdrop]; exact hpre.symm
      · by_cases hgt : x.length < l.length
        · have hinf_rest : w.IsInfix (List.intercalate [.hash] (y :: ys)) := by
            refine ⟨l.drop (x.length + 1), r, ?_⟩
            have hdrop := congrArg (List.drop (x.length + 1)) heq
            have hlen1 : (x ++ [InnsqAlpha.hash]).length = x.length + 1 := by simp
            rw [← hlen1, List.drop_left] at hdrop
            rw [List.append_assoc, List.drop_append_of_le_length (by omega),
              ← List.append_assoc, hlen1] at hdrop
            exact hdrop
          rcases ih hinf_rest with rfl | ⟨blk, hmem, hblk⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨blk, List.mem_cons_of_mem _ hmem, hblk⟩
        · exfalso
          have hidx : x.length - l.length < w.length := by omega
          have hopt := congrArg (·[x.length]?) heq
          have hrhs : (x ++ [InnsqAlpha.hash] ++
              List.intercalate [InnsqAlpha.hash] (y :: ys))[x.length]? = some .hash := by
            rw [List.getElem?_append_left (by simp), List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self]
            rfl
          have hlhs : (l ++ w ++ r)[x.length]? = some (w[x.length - l.length]'hidx) := by
            rw [List.append_assoc, List.getElem?_append_right (by omega),
              List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx]
          rw [hlhs, hrhs] at hopt
          have hmem : .hash ∈ w := by
            rw [← Option.some.inj hopt]; exact List.getElem_mem hidx
          exact hno hmem

private theorem splitHash_innsqInputShape (blocks : List ℕ) (k : ℕ) :
    splitHash ((blocks.map fun m => List.replicate m InnsqAlpha.a ++ [.b, .hash]).flatten ++
        List.replicate k .hash) =
      blocks.map (fun m => List.replicate m InnsqAlpha.a ++ [.b]) ++
        List.replicate (k + 1) [] := by
  induction blocks with
  | nil =>
    simp only [List.map_nil, List.flatten_nil, List.nil_append]
    induction k with
    | zero => rfl
    | succ k ihk =>
      simp [List.replicate_succ, splitHash_cons_hash, ihk]
  | cons m bs ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    have hcons : List.replicate m InnsqAlpha.a ++ ([.b, .hash] ++
        ((bs.map fun m => List.replicate m InnsqAlpha.a ++ [.b, .hash]).flatten ++
          List.replicate k .hash)) =
        (List.replicate m InnsqAlpha.a ++ [.b]) ++ .hash ::
          ((bs.map fun m => List.replicate m InnsqAlpha.a ++ [.b, .hash]).flatten ++
            List.replicate k .hash) := by
      simp [List.append_assoc]
    rw [hcons, splitHash_append_hash]
    · rw [ih]; rfl
    · intro hm
      rcases List.mem_append.1 hm with h1 | h2
      · have := List.eq_of_mem_replicate h1; cases this
      · simp at h2

private theorem count_hash_innsqInputShape (blocks : List ℕ) (k : ℕ) :
    ((blocks.map fun m =>
        List.replicate m InnsqAlpha.a ++ [InnsqAlpha.b, InnsqAlpha.hash]).flatten ++
        List.replicate k InnsqAlpha.hash).count InnsqAlpha.hash = blocks.length + k := by
  rw [List.count_append, List.count_replicate_self]
  congr 1
  induction blocks with
  | nil => rfl
  | cons m bs ih =>
    rw [List.map_cons, List.flatten_cons, List.count_append, List.count_append,
      List.length_cons, ih]
    have ha : (List.replicate m InnsqAlpha.a).count .hash = 0 := by
      rw [List.count_eq_zero]; intro hm; have := List.eq_of_mem_replicate hm; cases this
    have hbh : ([InnsqAlpha.b, .hash] : List InnsqAlpha).count .hash = 1 := rfl
    rw [ha, hbh]; omega

/-- Any `#`-free infix of `innsq u` (for `u ∈ innsqInputShape`) is an infix of `(a^m b)^t`
for some `m, t : ℕ`. -/
private theorem hash_free_infix_innsq_inputShape {u w : List InnsqAlpha}
    (hu : u ∈ innsqInputShape) (hinf : w.IsInfix (innsq u)) (hno : .hash ∉ w) :
    ∃ m t : ℕ, w.IsInfix (List.replicate t (List.replicate m .a ++ [.b])).flatten := by
  rcases hu with ⟨blocks, k, rfl⟩
  rw [innsq_eq, splitHash_innsqInputShape, count_hash_innsqInputShape] at hinf
  rcases infix_of_intercalate_hash hno hinf with rfl | ⟨blk, hmem, hblk⟩
  · exact ⟨0, 0, List.nil_infix⟩
  · rw [List.mem_map] at hmem
    rcases hmem with ⟨orig, horig, rfl⟩
    rcases List.mem_append.1 horig with h1 | h2
    · rw [List.mem_map] at h1
      rcases h1 with ⟨m, _, rfl⟩
      exact ⟨m, blocks.length + k, hblk⟩
    · have hor : orig = [] := List.eq_of_mem_replicate h2
      subst hor
      rw [List.flatten_replicate_nil] at hblk
      have hw : w = [] := by
        rcases hblk with ⟨l, r, h⟩
        simp only [List.append_eq_nil_iff] at h; exact h.1.2
      subst hw
      exact ⟨0, 0, List.nil_infix⟩

/-- Any infix of `(a^m b)^t` starting and ending with `b` has the exact shape `b(a^m b)^r`. -/
private theorem infix_rep_anb_ends_eq_bAnbWord {w : List InnsqAlpha} {m t : ℕ}
    (hinf : w.IsInfix (List.replicate t (List.replicate m InnsqAlpha.a ++ [.b])).flatten)
    (hhead : w.head? = some .b) (hlast : w.getLast? = some .b) :
    ∃ r : ℕ, w = bAnbWord m r := by
  rcases hinf with ⟨l, r, heq⟩
  set S := (List.replicate t (List.replicate m InnsqAlpha.a ++ [.b])).flatten with hS_def
  have hne : w ≠ [] := fun h => by rw [h] at hhead; cases hhead
  have hwpos : 0 < w.length := List.length_pos_of_ne_nil hne
  have hlenS : l.length + w.length + r.length = S.length := by
    have := congrArg List.length heq; simp only [List.length_append] at this; exact this
  have hgetW : ∀ (k : ℕ) (hk : k < w.length),
      w[k]'hk = S[l.length + k]'(by omega) := fun k hk => by
    have hopt := congrArg (·[l.length + k]?) heq
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left hk, List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem (by omega)] at hopt
    exact Option.some.inj hopt
  have hw0 : w[0]'hwpos = .b := by
    have h : w.head? = w[0]? := List.head?_eq_getElem?
    rw [hhead, List.getElem?_eq_getElem hwpos] at h
    exact (Option.some.inj h).symm
  have hwlast : w[w.length - 1]'(by omega) = .b := by
    rw [← List.getLast_eq_getElem hne]
    exact Option.some.inj (by rw [← List.getLast?_eq_some_getLast hne, hlast])
  have hS_get : ∀ (k : ℕ) (hk : k < S.length),
      S[k]'hk = if k % (m + 1) = m then .b else .a := rep_anb_getElem m t
  have hmod0 : l.length % (m + 1) = m := by
    have h0 := hgetW 0 hwpos
    rw [hw0] at h0
    simp only [Nat.add_zero] at h0
    rw [hS_get l.length (by omega)] at h0
    split_ifs at h0 with hm
    exact hm
  have hmodlast : (l.length + (w.length - 1)) % (m + 1) = m := by
    have hl := hgetW (w.length - 1) (by omega)
    rw [hwlast, hS_get (l.length + (w.length - 1)) (by omega)] at hl
    split_ifs at hl with hm
    exact hm
  have hdiv : (w.length - 1) % (m + 1) = 0 := by
    have h1 : (l.length % (m + 1) + (w.length - 1) % (m + 1)) % (m + 1) = m := by
      rw [← Nat.add_mod, hmodlast]
    rw [hmod0] at h1
    have hlt := Nat.mod_lt (w.length - 1) (Nat.succ_pos m)
    generalize (w.length - 1) % (m + 1) = r0 at h1 hlt ⊢
    by_cases hz : r0 = 0
    · exact hz
    · have hge : m + 1 ≤ m + r0 := by omega
      have hlt2 : m + r0 - (m + 1) < m + 1 := by omega
      have hsub := Nat.mod_eq_sub_mod hge
      rw [Nat.mod_eq_of_lt hlt2] at hsub
      omega
  refine ⟨(w.length - 1) / (m + 1), ?_⟩
  have hlen_eq : w.length = (bAnbWord m ((w.length - 1) / (m + 1))).length := by
    rw [bAnbWord_length]
    have := Nat.div_add_mod (w.length - 1) (m + 1)
    rw [hdiv, Nat.add_zero, Nat.mul_comm] at this
    omega
  refine List.ext_getElem hlen_eq fun k hk1 hk2 => ?_
  rw [hgetW k hk1, hS_get (l.length + k) (by omega), bAnbWord_getElem m _ k hk2]
  have hiff : (l.length + k) % (m + 1) = m ↔ k % (m + 1) = 0 := by
    rw [Nat.add_mod, hmod0]
    have hlt := Nat.mod_lt k (Nat.succ_pos m)
    generalize k % (m + 1) = r0 at hlt ⊢
    constructor
    · intro h
      by_cases hz : r0 = 0
      · exact hz
      · have hge : m + 1 ≤ m + r0 := by omega
        have hlt2 : m + r0 - (m + 1) < m + 1 := by omega
        have hsub := Nat.mod_eq_sub_mod hge
        rw [Nat.mod_eq_of_lt hlt2] at hsub
        omega
    · intro h; rw [h, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  by_cases h : (l.length + k) % (m + 1) = m
  · simp [h, hiff.1 h]
  · simp [h, mt hiff.2 h]

/-- If `b a^p b` is an infix of `bAnbWord m r`, then `p = m`. -/
private theorem bAnb_infix_bAnbWord_eq {p m r : ℕ}
    (hinf : (InnsqAlpha.b :: List.replicate p InnsqAlpha.a ++ [InnsqAlpha.b]).IsInfix
      (bAnbWord m r)) : p = m := by
  rcases hinf with ⟨l, r', heq⟩
  have hlen : l.length + (p + 2) + r'.length = (bAnbWord m r).length := by
    have := congrArg List.length heq
    simp only [List.length_append, List.length_cons, List.length_replicate,
      List.length_nil] at this
    omega
  have hget : ∀ (d : ℕ)
      (hd : d < (InnsqAlpha.b :: List.replicate p InnsqAlpha.a ++ [InnsqAlpha.b]).length),
      (InnsqAlpha.b :: List.replicate p InnsqAlpha.a ++ [InnsqAlpha.b])[d]'hd =
        (bAnbWord m r)[l.length + d]'(by
          simp only [List.length_append, List.length_cons, List.length_replicate,
            List.length_nil] at hd; omega) := fun d hd => by
    have hopt := congrArg (·[l.length + d]?) heq
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left hd, List.getElem?_eq_getElem hd,
      List.getElem?_eq_getElem (by
        simp only [List.length_append, List.length_cons, List.length_replicate,
          List.length_nil] at hd; omega)] at hopt
    exact Option.some.inj hopt
  have h0 : l.length % (m + 1) = 0 := by
    have hg := hget 0 (by simp)
    simp only [Nat.add_zero, List.cons_append, List.getElem_cons_zero] at hg
    rw [bAnbWord_getElem m r l.length (by omega)] at hg
    split_ifs at hg with hm
    exact hm
  have hp_le : p ≤ m := by
    by_contra hgt
    have hd : m + 1 < (InnsqAlpha.b :: List.replicate p InnsqAlpha.a ++ [InnsqAlpha.b]).length := by
      simp; omega
    have hg := hget (m + 1) hd
    rw [bAnbWord_getElem m r (l.length + (m + 1)) (by omega)] at hg
    have hmod : (l.length + (m + 1)) % (m + 1) = 0 := by rw [Nat.add_mod_right, h0]
    simp only [hmod, ↓reduceIte] at hg
    have ha : (InnsqAlpha.b :: List.replicate p InnsqAlpha.a ++ [InnsqAlpha.b])[m + 1]'hd = .a := by
      simp only [List.cons_append, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp; omega)]
      simp
    rw [ha] at hg; cases hg
  have hlast : (l.length + (p + 1)) % (m + 1) = 0 := by
    have hd : p + 1 < (InnsqAlpha.b :: List.replicate p InnsqAlpha.a ++ [InnsqAlpha.b]).length := by
      simp
    have hg := hget (p + 1) hd
    rw [bAnbWord_getElem m r (l.length + (p + 1)) (by omega)] at hg
    have hb : (InnsqAlpha.b :: List.replicate p InnsqAlpha.a ++ [InnsqAlpha.b])[p + 1]'hd = .b := by
      simp only [List.cons_append, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp)]
      simp
    rw [hb] at hg
    split_ifs at hg with hm
    exact hm
  have hmodp : (p + 1) % (m + 1) = 0 := by
    rw [Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod] at hlast
    exact hlast
  rcases eq_or_lt_of_le (show p + 1 ≤ m + 1 by omega) with heq1 | hlt1
  · omega
  · rw [Nat.mod_eq_of_lt hlt1] at hmodp; omega

/-! ## Claim `clm:reg-image-right-shape` -/

private theorem twoWayDFT_eval_nil {Q Γ Δ : Type*} [Fintype Q] (T : TwoWayDFT Q Γ Δ) :
    T.eval [] = [] := by
  rw [TwoWayDFT.eval_eq_map_fst]
  have hnil : T.evalOrigin [] = [] := by
    cases h : T.evalOrigin [] with
    | nil => rfl
    | cons x _ => exact Fin.elim0 x.2
  rw [hnil]; rfl

private theorem isRegularFun_eval_nil {Γ Δ : Type*} {f : List Γ → List Δ}
    (hf : IsRegularFun f) : f [] = [] := by
  rcases hf with ⟨Q, _, T, _, hTeq⟩
  rw [← hTeq [], twoWayDFT_eval_nil]

private theorem exists_two_indices_of_two_le_count {α : Type*} [DecidableEq α]
    {x : List α} {a : α} (h2 : 2 ≤ x.count a) :
    ∃ (i j : ℕ) (hij : i < j) (hj : j < x.length),
      x[i]'(Nat.lt_trans hij hj) = a ∧ x[j]'hj = a := by
  induction x with
  | nil => simp at h2
  | cons c cs ih =>
    by_cases hca : c = a
    · subst hca
      rw [List.count_cons_self] at h2
      have hmem : c ∈ cs := List.count_pos_iff.1 (by omega)
      obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem hmem
      exact ⟨0, j + 1, Nat.succ_pos j, Nat.succ_lt_succ hj, rfl, by simpa using hcj⟩
    · rw [List.count_cons_of_ne (by simpa [eq_comm] using hca)] at h2
      obtain ⟨i, j, hij, hj, hci, hcj⟩ := ih h2
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hij, Nat.succ_lt_succ hj,
        by simpa using hci, by simpa using hcj⟩

/-- Claim `clm:reg-image-right-shape` (`main.tex:696-705`): if some `f ∈ Pebble 2` agrees with
`innsq` on `(a*b#)*#*`, then there exists a regular image `L ⊆ {[]} ∪ b{a,b}*b` consisting solely of
factors of words in `innsq((a*b#)*#*)` such that for every `N : ℕ`, there exist `n, r ≥ N` with
`b(a^n b)^r ∈ L`. -/
theorem exists_regularImage_of_innsq_pebble_two
    (hpeb : ∃ f : List InnsqAlpha → List InnsqAlpha,
      f ∈ Pebble 2 ∧ ∀ u ∈ innsqInputShape, f u = innsq u) :
    ∃ L : Set (List InnsqAlpha),
      IsRegularImage L ∧
      (∀ w ∈ L, w = [] ∨ (w.head? = some .b ∧ w.getLast? = some .b ∧ .hash ∉ w)) ∧
      (∀ w ∈ L, ∃ u ∈ innsqInputShape, w.IsInfix (innsq u)) ∧
      (∀ N : ℕ, ∃ n r : ℕ, N ≤ n ∧ N ≤ r ∧ bAnbWord n r ∈ L) := by
  classical
  rcases hpeb with ⟨f, hf_peb, hf_agree⟩
  -- Unfold `Pebble 2`
  rcases hf_peb with ⟨I, hI_fin, g, h_fam, hg_reg, hh_peb, rfl⟩
  have := Fintype.ofFinite I
  -- `I` must be nonempty since `innsq [.b, .hash] = [.b, .hash] ≠ []`
  have hI_ne : Nonempty I := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : [.b, .hash] ∈ innsqInputShape := ⟨[0], 0, by simp⟩
    have h1 := hf_agree [.b, .hash] h0
    have hgnil : g [.b, .hash] = [] := by
      cases hg0 : g [.b, .hash] with
      | nil => rfl
      | cons p _ => exact hne.elim p.1
    simp only [pebble_eq_flatMap, hgnil, List.flatMap_nil] at h1
    have h2 : innsq [.b, .hash] = [.b, .hash] := rfl
    rw [h2] at h1; cases h1
  -- Extract 2DFTs for `g` and each `h_fam i`
  rcases hg_reg with ⟨Qg, hQg, Tg, hTg_tot, hTg_eq⟩
  have hh_reg : ∀ i : I, IsRegularFun (h_fam i) := fun i =>
    Pebble.isRegularFun_of_one (hh_peb i)
  -- Common linear growth constant `C ≥ 1`
  have hC_ex : ∃ C : ℕ, 1 ≤ C ∧
      (∀ u : List InnsqAlpha, (g u).length ≤ C * u.length) ∧
      (∀ (i : I) (v : List (Marked InnsqAlpha)), (h_fam i v).length ≤ C * v.length) := by
    have hCh : ∀ i : I, ∃ Ci : ℕ, ∀ v, (h_fam i v).length ≤ Ci * v.length := by
      intro i
      rcases hh_reg i with ⟨Qi, _, Ti, hTi_tot, hTi_eq⟩
      refine ⟨Fintype.card Qi * Ti.maxOutLen, fun v => ?_⟩
      rw [← hTi_eq v]; exact Ti.eval_length_le v (hTi_tot v)
    choose Ci hCi using hCh
    let C := max 1 (max (Fintype.card Qg * Tg.maxOutLen) (Finset.univ.sup Ci))
    refine ⟨C, le_max_left _ _, fun u => ?_, fun i v => ?_⟩
    · have hle := Tg.evalOrigin_length_le u (hTg_tot u)
      rw [hTg_eq u] at hle
      exact hle.trans (Nat.mul_le_mul_right _
        ((le_max_left _ _).trans (le_max_right _ _)))
    · have hle := hCi i v
      exact hle.trans (Nat.mul_le_mul_right _
        (((Finset.le_sup (f := Ci) (Finset.mem_univ i)).trans
          (le_max_right _ _)).trans (le_max_right _ _)))
  rcases hC_ex with ⟨C, hC_pos, hCg, hCh⟩
  -- Define the projection `p_i`, `replaceEmptyWithBB`, and the regular image `L`
  let dom (i : I) : Language (Marked InnsqAlpha) :=
    { v | ∃ (w : List InnsqAlpha) (j : Fin w.length),
        v = markAt w j ∧ w ∈ innsqInputShape ∧ (i, j) ∈ Tg.evalOrigin w }
  have hdom_reg : ∀ i : I, (dom i).IsRegular := fun i =>
    isRegular_originDomain Tg hTg_tot i
  let proj (i : I) (v : List (Marked InnsqAlpha)) : List (Marked InnsqAlpha) :=
    if v ∈ dom i then v else []
  have hproj_reg : ∀ i : I, IsRegularFun (proj i) := by
    intro i
    have hnil : IsRegularFun (fun _ : List (Marked InnsqAlpha) =>
        ([] : List (Marked InnsqAlpha))) := by
      have h : (fun _ : List (Marked InnsqAlpha) => ([] : List (Marked InnsqAlpha))) =
          List.flatMap (fun _ => []) := by
        funext w; induction w with | nil => rfl | cons _ _ ih => exact ih
      rw [h]; exact IsRegularFun.flatMap _
    exact IsRegularFun.piecewise_regular (hdom_reg i) IsRegularFun.id hnil
  let F (s : I × Bool) : List (Marked InnsqAlpha) → List InnsqAlpha :=
    fun v => trimB ((if s.2 then largestHashFreePrefix
      else largestHashFreeSuffix) (h_fam s.1 (proj s.1 v)))
  have hF_reg : ∀ s : I × Bool, IsRegularFun (F s) := by
    intro ⟨i, b⟩
    cases b with
    | true =>
      exact (((hproj_reg i).comp (hh_reg i)).comp isRegularFun_largestHashFreePrefix).comp
        isRegularFun_trimB
    | false =>
      exact (((hproj_reg i).comp (hh_reg i)).comp isRegularFun_largestHashFreeSuffix).comp
        isRegularFun_trimB
  let L : Set (List InnsqAlpha) := ⋃ s : I × Bool, Set.range (F s)
  have hL_reg : IsRegularImage L :=
    isRegularImage_finUnion _ fun s => ⟨Marked InnsqAlpha, inferInstance, F s, hF_reg s, rfl⟩
  -- Every `w ∈ L` is `[]` or in `b{a,b}*b`, and is an infix of `innsq u` for `u ∈ innsqInputShape`
  have hL_props :
      (∀ w ∈ L, w = [] ∨ (w.head? = some .b ∧ w.getLast? = some .b ∧ .hash ∉ w)) ∧
      (∀ w ∈ L, ∃ u ∈ innsqInputShape, w.IsInfix (innsq u)) := by
    have hboth : ∀ w ∈ L,
        (w = [] ∨ (w.head? = some .b ∧ w.getLast? = some .b ∧ .hash ∉ w)) ∧
        (∃ u ∈ innsqInputShape, w.IsInfix (innsq u)) := by
      intro w hw
      rw [Set.mem_iUnion] at hw
      rcases hw with ⟨⟨i, b⟩, v, rfl⟩
      dsimp only [F]
      set y := (if b then largestHashFreePrefix else largestHashFreeSuffix)
        (h_fam i (proj i v)) with hy_def
      by_cases hvalid : y.count .hash = 0 ∧ 2 ≤ y.count .b
      · have hsh := trimB_shape y hvalid
        refine ⟨Or.inr ⟨hsh.1, hsh.2.1, hsh.2.2.1⟩, ?_⟩
        -- Since `y` has `≥ 2` `b`s, `v ∈ dom i` (else `proj i v = []` and `h_fam i [] = []`)
        have hv_dom : v ∈ dom i := by
          by_contra hnot
          have hp0 : proj i v = [] := by simp [proj, hnot]
          have hh0 : h_fam i (proj i v) = [] := by
            rw [hp0]; exact isRegularFun_eval_nil (hh_reg i)
          have hy0 : y = [] := by
            rw [hy_def, hh0]; cases b <;> rfl
          rw [hy0] at hvalid; simp at hvalid
        rcases hv_dom with ⟨u, j, rfl, hu_in, hmem_orig⟩
        refine ⟨u, hu_in, ?_⟩
        have h1 : (trimB y).IsInfix y := trimB_isInfix y
        have h2 : y.IsInfix (h_fam i (markAt u j)) := by
          have hmem_dom : markAt u j ∈ dom i := ⟨u, j, rfl, hu_in, hmem_orig⟩
          have hp_eq : proj i (markAt u j) = markAt u j := by
            simp only [proj, hmem_dom, ↓reduceIte]
          rw [hy_def, hp_eq]
          cases b with
          | true => exact (List.takeWhile_prefix _).isInfix
          | false =>
            have hrev : (largestHashFreeSuffix (h_fam i (markAt u j))).IsSuffix
                (h_fam i (markAt u j)) := by
              rw [largestHashFreeSuffix_eq, ← List.reverse_prefix]
              simpa using List.takeWhile_prefix (fun x : InnsqAlpha => decide (x ≠ .hash))
                (l := (h_fam i (markAt u j)).reverse)
            exact hrev.isInfix
        have h3 : (h_fam i (markAt u j)).IsInfix (innsq u) := by
          rw [← hf_agree u hu_in, pebble_eq_flatMap]
          have hmem_g : (i, j) ∈ g u := by rw [← hTg_eq u]; exact hmem_orig
          rcases List.append_of_mem hmem_g with ⟨l1, l2, hge⟩
          rw [hge, List.flatMap_append, List.flatMap_cons]
          exact ⟨l1.flatMap fun p => h_fam p.1 (markAt u p.2),
            l2.flatMap fun p => h_fam p.1 (markAt u p.2), by simp [List.append_assoc]⟩
        exact (h1.trans h2).trans h3
      · have htr0 : trimB y = [] := by simp [trimB_eq, hvalid]
        rw [htr0]
        exact ⟨Or.inl rfl, [], ⟨[], 0, rfl⟩, List.nil_infix⟩
    exact ⟨fun w hw => (hboth w hw).1, fun w hw => (hboth w hw).2⟩
  refine ⟨L, hL_reg, hL_props.1, hL_props.2, fun N => ?_⟩
  -- Quantitative pigeonhole argument on `u = (a^n b #)^n #^(n*m)`
  let n : ℕ := max (max N 2) (4 * (N + 2) * C + 2)
  let m : ℕ := n + 2
  have hn_ge_N : N ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have hn_ge_2 : 2 ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hn_ge_C : 4 * (N + 2) * C + 2 ≤ n := le_max_right _ _
  let u : List InnsqAlpha :=
    ((List.replicate n n).map fun k => List.replicate k .a ++ [.b, .hash]).flatten ++
      List.replicate (n * m) .hash
  have hu_in : u ∈ innsqInputShape := ⟨List.replicate n n, n * m, rfl⟩
  have hu_len : u.length = n * (n + 2 + m) := by
    have h1 : (((List.replicate n n).map fun k =>
        List.replicate k InnsqAlpha.a ++ [.b, .hash]).flatten).length = n * (n + 2) := by
      simp [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    simp only [u, List.length_append, h1, List.length_replicate]
    ring
  have hu_hash : u.count .hash = n * (1 + m) := by
    rw [count_hash_innsqInputShape, List.length_replicate]; ring
  let blk : List InnsqAlpha := (List.replicate (n * (1 + m)) (List.replicate n .a ++ [.b])).flatten
  have hblk_len : blk.length = (n + 1) * (n * (1 + m)) := by
    rw [rep_anb_length]; ring
  have hblk_no_hash : blk.count .hash = 0 := by
    rw [List.count_eq_zero]; intro hm
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hm
    rw [rep_anb_getElem n (n * (1 + m)) k hk] at hkeq
    split_ifs at hkeq
  have hblk_b : blk.count .b = n * (1 + m) := by
    have h1 : ∀ t : ℕ,
        ((List.replicate t (List.replicate n InnsqAlpha.a ++ [.b])).flatten).count .b = t := by
      intro t; induction t with
      | zero => rfl
      | succ t iht =>
        rw [List.replicate_succ, List.flatten_cons, List.count_append, iht, List.count_append]
        have ha : (List.replicate n InnsqAlpha.a).count .b = 0 := by
          rw [List.count_eq_zero]; intro hm; have := List.eq_of_mem_replicate hm; cases this
        rw [ha, List.count_singleton_self]; omega
    exact h1 (n * (1 + m))
  -- Exact decomposition of `innsq u`
  have hinnsq_u : innsq u =
      (List.replicate n (blk ++ [.hash])).flatten ++ List.replicate (n * m) .hash := by
    rw [innsq_eq, splitHash_innsqInputShape, count_hash_innsqInputShape, List.length_replicate]
    have hcnt : n + n * m = n * (1 + m) := by ring
    rw [hcnt, List.map_append, List.map_map, List.map_replicate, List.map_replicate,
      List.flatten_replicate_nil]
    have haux : ∀ (a b : ℕ),
        List.intercalate [InnsqAlpha.hash]
          (List.replicate a blk ++ List.replicate (b + 1) []) =
        (List.replicate a (blk ++ [.hash])).flatten ++ List.replicate b .hash := by
      intro a b
      induction a with
      | zero =>
        simp only [List.replicate_zero, List.flatten_nil, List.nil_append]
        induction b with
        | zero => rfl
        | succ b ihb =>
          have hstep0 : List.intercalate [InnsqAlpha.hash] (List.replicate (b + 1 + 1) []) =
              .hash :: List.intercalate [InnsqAlpha.hash] (List.replicate (b + 1) []) := by
            conv_lhs => rw [List.replicate_succ, List.replicate_succ]
            conv_rhs => rw [List.replicate_succ]
            simp [List.intercalate]
          rw [hstep0, ihb, List.replicate_succ]
      | succ a iha =>
        rw [List.replicate_succ, List.cons_append]
        have hstep : List.intercalate [InnsqAlpha.hash]
            (blk :: (List.replicate a blk ++ List.replicate (b + 1) [])) =
            blk ++ [.hash] ++
              List.intercalate [InnsqAlpha.hash]
                (List.replicate a blk ++ List.replicate (b + 1) []) := by
          cases hne : List.replicate a blk ++ List.replicate (b + 1) [] with
          | nil =>
            have := congrArg List.length hne; simp at this
          | cons y ys =>
            simp [List.intercalate, List.append_assoc]
        rw [hstep, iha, List.replicate_succ, List.flatten_cons]
        simp [List.append_assoc]
    exact haux n (n * m)
  -- Express `innsq u` as `vs.flatten` where `vs` are the outputs `h_{i_ℓ}(u ⚡ j_ℓ)`
  let ps := g u
  let vs : List (List InnsqAlpha) := ps.map fun p => h_fam p.1 (markAt u p.2)
  have hflat_vs : vs.flatten = innsq u := by
    rw [← hf_agree u hu_in, pebble_eq_flatMap]
    dsimp only [vs, ps]
    induction (g u) with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have hvs_len : vs.length ≤ C * (n * (n + 2 + m)) := by
    rw [List.length_map, ← hu_len]; exact hCg u
  have hv_len : ∀ v ∈ vs, v.length < blk.length := by
    intro v hv
    rw [List.mem_map] at hv
    rcases hv with ⟨p, _, rfl⟩
    have h1 : (h_fam p.1 (markAt u p.2)).length ≤ C * (n * (n + 2 + m)) := by
      calc (h_fam p.1 (markAt u p.2)).length ≤ C * (markAt u p.2).length := hCh p.1 (markAt u p.2)
        _ = C * u.length := by rw [markAt_length]
        _ = C * (n * (n + 2 + m)) := by rw [hu_len]
    rw [hblk_len]
    have h2 : C * (n * (n + 2 + m)) < (n + 1) * (n * (1 + m)) := by
      have hm_eq : m = n + 2 := rfl
      have : n + 2 + m = 2 * (n + 2) := by omega
      nlinarith
    omega
  -- Each factor `v ∈ vs` lying inside the first `n` blocks has at most 1 `#`
  have hfirst_n_hash : ∀ (pre suf : List InnsqAlpha),
      pre ++ suf = innsq u → pre.count .hash < n →
      ∀ (x : List InnsqAlpha), x.IsInfix pre → x.length < blk.length → x.count .hash ≤ 1 := by
    intro pre suf hps hpre_h x hx_inf hx_len
    -- `pre` is a prefix of `(blk ++ [.hash])^n` because `((blk ++ [.hash])^n).count .hash = n`
    have hpre_pref_blocks : pre.IsPrefix (List.replicate n (blk ++ [.hash])).flatten := by
      have hcnt_b : ((List.replicate n (blk ++ [.hash])).flatten).count .hash = n := by
        have haux : ∀ t, ((List.replicate t (blk ++ [.hash])).flatten).count .hash = t := by
          intro t; induction t with
          | zero => rfl
          | succ t iht =>
            rw [List.replicate_succ, List.flatten_cons, List.count_append, List.count_append,
              hblk_no_hash, List.count_singleton_self, iht]; omega
        exact haux n
      by_cases hle : pre.length ≤ ((List.replicate n (blk ++ [.hash])).flatten).length
      · have htk := congrArg (List.take pre.length) (hps.trans hinnsq_u)
        rw [List.take_left, List.take_append_of_le_length hle] at htk
        refine ⟨((List.replicate n (blk ++ [.hash])).flatten).drop pre.length, ?_⟩
        conv_lhs => arg 1; rw [htk]
        exact List.take_append_drop pre.length _
      · exfalso
        have hpref2 : ((List.replicate n (blk ++ [.hash])).flatten).IsPrefix pre := by
          have htk := congrArg (List.take ((List.replicate n (blk ++ [.hash])).flatten).length)
            (hps.trans hinnsq_u)
          rw [List.take_left, List.take_append_of_le_length (by omega)] at htk
          refine ⟨pre.drop ((List.replicate n (blk ++ [.hash])).flatten).length, ?_⟩
          conv_lhs => arg 1; rw [← htk]
          exact List.take_append_drop _ pre
        rcases hpref2 with ⟨t, ht⟩
        have hc := congrArg (List.count .hash) ht
        rw [List.count_append, hcnt_b] at hc; omega
    -- Now `x` is an infix of `(blk ++ [.hash])^n`, where `.hash` occurs ONLY at
    -- indices `k` with `k % (blk.length + 1) = blk.length`!
    have hx_inf2 : x.IsInfix (List.replicate n (blk ++ [.hash])).flatten :=
      hx_inf.trans hpre_pref_blocks.isInfix
    rcases hx_inf2 with ⟨l, r, heq⟩
    have hget_B : ∀ (t : ℕ) (k : ℕ)
        (hk : k < ((List.replicate t (blk ++ [.hash])).flatten).length),
        ((List.replicate t (blk ++ [.hash])).flatten)[k]'hk = .hash ↔
          k % (blk.length + 1) = blk.length := by
      intro t
      induction t with
      | zero => intro k hk; simp at hk
      | succ t iht =>
        intro k hk
        simp only [List.replicate_succ, List.flatten_cons] at hk ⊢
        by_cases hlt : k < (blk ++ [InnsqAlpha.hash]).length
        · rw [List.getElem_append_left hlt]
          have hlen1 : (blk ++ [InnsqAlpha.hash]).length = blk.length + 1 := by simp
          rw [Nat.mod_eq_of_lt (by omega)]
          by_cases hkb : k < blk.length
          · rw [List.getElem_append_left hkb]
            have hne_h : blk[k]'hkb ≠ .hash := fun h => by
              have hmem : .hash ∈ blk := h ▸ List.getElem_mem hkb
              have := List.count_pos_iff.2 hmem; omega
            exact ⟨fun h => absurd h hne_h, fun h => by omega⟩
          · have hke : k = blk.length := by omega
            subst hke
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp
        · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
          have hlen1 : (blk ++ [InnsqAlpha.hash]).length = blk.length + 1 := by simp
          have hk' : k - (blk ++ [InnsqAlpha.hash]).length <
              ((List.replicate t (blk ++ [InnsqAlpha.hash])).flatten).length := by
            simp only [List.length_append, List.length_singleton] at hk hlt ⊢; omega
          rw [iht _ hk', hlen1]
          have hmod : (k - (blk.length + 1)) % (blk.length + 1) = k % (blk.length + 1) := by
            have := Nat.add_mod_right (k - (blk.length + 1)) (blk.length + 1)
            rw [Nat.sub_add_cancel (by omega)] at this; exact this.symm
          rw [hmod]
    by_contra hgt
    have h2 : 2 ≤ x.count .hash := by omega
    obtain ⟨i, j, hij, hj, hxi, hxj⟩ := exists_two_indices_of_two_le_count h2
    have hlenB : l.length + x.length + r.length =
        ((List.replicate n (blk ++ [.hash])).flatten).length := by
      have := congrArg List.length heq; simp only [List.length_append] at this; exact this
    have hgetX : ∀ (d : ℕ) (hd : d < x.length),
        x[d]'hd = ((List.replicate n (blk ++ [.hash])).flatten)[l.length + d]'(by omega) :=
      fun d hd => by
        have hopt := congrArg (·[l.length + d]?) heq
        rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hd, List.getElem?_eq_getElem hd,
          List.getElem?_eq_getElem (by omega)] at hopt
        exact Option.some.inj hopt
    have hmi : (l.length + i) % (blk.length + 1) = blk.length := by
      rw [← hget_B n (l.length + i) (by omega), ← hgetX i (by omega), hxi]
    have hmj : (l.length + j) % (blk.length + 1) = blk.length := by
      rw [← hget_B n (l.length + j) (by omega), ← hgetX j hj, hxj]
    have hdiff : (j - i) % (blk.length + 1) = 0 := by
      have h1 : (l.length + i + (j - i)) % (blk.length + 1) = blk.length := by
        rw [show l.length + i + (j - i) = l.length + j by omega]; exact hmj
      rw [Nat.add_mod, hmi] at h1
      have hlt : j - i < blk.length + 1 := by omega
      rw [Nat.mod_eq_of_lt hlt] at h1
      have hge : blk.length + 1 ≤ blk.length + (j - i) := by omega
      have hlt2 : blk.length + (j - i) - (blk.length + 1) < blk.length + 1 := by omega
      have hsub := Nat.mod_eq_sub_mod hge
      rw [Nat.mod_eq_of_lt hlt2] at hsub
      omega
    rw [Nat.mod_eq_of_lt (by omega)] at hdiff
    omega
  -- Choose the largest prefix `vs.take p` whose flattening has `< n` occurrences of `#`
  have hex_ge : ∃ q ≤ vs.length, n ≤ ((vs.take q).flatten).count .hash := by
    refine ⟨vs.length, le_rfl, ?_⟩
    rw [List.take_length, hflat_vs, hinnsq_u, List.count_append, List.count_replicate_self]
    have hcnt_b : ((List.replicate n (blk ++ [.hash])).flatten).count .hash = n := by
      have haux : ∀ t, ((List.replicate t (blk ++ [.hash])).flatten).count .hash = t := by
        intro t; induction t with
        | zero => rfl
        | succ t iht =>
          rw [List.replicate_succ, List.flatten_cons, List.count_append, List.count_append,
            hblk_no_hash, List.count_singleton_self, iht]; omega
      exact haux n
    rw [hcnt_b]; omega
  let q0 := Nat.find hex_ge
  have hq0_spec : q0 ≤ vs.length ∧ n ≤ ((vs.take q0).flatten).count .hash := Nat.find_spec hex_ge
  have hq0_pos : 0 < q0 := by
    by_contra h0
    have hq : q0 = 0 := by omega
    have hle := hq0_spec.2
    rw [hq, List.take_zero, List.flatten_nil, List.count_nil] at hle
    omega
  let p := q0 - 1
  have hp_lt : p < vs.length := by omega
  have hp_hash_lt : ((vs.take p).flatten).count .hash < n := by
    have hnot := Nat.find_min hex_ge (show p < q0 by omega)
    push Not at hnot
    exact hnot (by omega)
  have hp_succ_ge : n ≤ ((vs.take (p + 1)).flatten).count .hash := by
    rw [show p + 1 = q0 by omega]; exact hq0_spec.2
  have hp_take_succ : (vs.take (p + 1)).flatten = (vs.take p).flatten ++ vs[p]'hp_lt := by
    rw [List.take_succ_eq_append_getElem hp_lt, List.flatten_append, List.flatten_singleton]
  -- Prove directly: `((blk ++ [.hash])^(n - 1))` is a prefix of `(vs.take p).flatten`!
  have hpre_split : (vs.take p).flatten ++ (vs.drop p).flatten = innsq u := by
    rw [← List.flatten_append, List.take_append_drop, hflat_vs]
  have hpref_n_sub : ((List.replicate (n - 1) (blk ++ [.hash])).flatten).IsPrefix
      (vs.take p).flatten := by
    -- Any strict prefix of `(blk ++ [.hash])^n` has `< n` occurrences of `#`,
    -- so `((blk ++ [.hash])^n).length ≤ ((vs.take (p + 1)).flatten).length`.
    have hlen_succ_ge : ((List.replicate n (blk ++ [.hash])).flatten).length ≤
        ((vs.take (p + 1)).flatten).length := by
      by_contra hlt
      have hlt' : ((vs.take (p + 1)).flatten).length <
          ((List.replicate n (blk ++ [.hash])).flatten).length := by omega
      have hsp1 : (vs.take (p + 1)).flatten ++ (vs.drop (p + 1)).flatten =
          (List.replicate n (blk ++ [.hash])).flatten ++ List.replicate (n * m) .hash := by
        rw [← List.flatten_append, List.take_append_drop, hflat_vs, hinnsq_u]
      have htk := congrArg (List.take ((vs.take (p + 1)).flatten).length) hsp1
      rw [List.take_left, List.take_append_of_le_length (Nat.le_of_lt hlt')] at htk
      -- A strict prefix of `(blk ++ [.hash])^n` is a prefix of `(blk ++ [.hash])^(n-1) ++ blk`,
      -- whose `.hash` count is `n - 1 < n`!
      have hlast_eq : (List.replicate n (blk ++ [InnsqAlpha.hash])).flatten =
          ((List.replicate (n - 1) (blk ++ [InnsqAlpha.hash])).flatten ++ blk) ++
            [InnsqAlpha.hash] := by
        have hn1 : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hn1, List.replicate_succ', List.flatten_append, List.flatten_singleton,
          ← List.append_assoc]
      have hle_init : ((vs.take (p + 1)).flatten).length ≤
          ((List.replicate (n - 1) (blk ++ [InnsqAlpha.hash])).flatten ++ blk).length := by
        have hlen_l := congrArg List.length hlast_eq
        simp only [List.length_append, List.length_singleton] at hlen_l ⊢
        omega
      rw [hlast_eq, List.take_append_of_le_length hle_init] at htk
      have hcnt_take : (((List.replicate (n - 1) (blk ++ [InnsqAlpha.hash])).flatten ++ blk).take
          ((vs.take (p + 1)).flatten).length).count InnsqAlpha.hash ≤
          ((List.replicate (n - 1) (blk ++ [InnsqAlpha.hash])).flatten ++ blk).count
            InnsqAlpha.hash := by
        have := congrArg (List.count InnsqAlpha.hash)
          (List.take_append_drop ((vs.take (p + 1)).flatten).length
            ((List.replicate (n - 1) (blk ++ [InnsqAlpha.hash])).flatten ++ blk))
        rw [List.count_append] at this; omega
      have hcnt_init :
          ((List.replicate (n - 1) (blk ++ [InnsqAlpha.hash])).flatten ++ blk).count
            InnsqAlpha.hash = n - 1 := by
        rw [List.count_append, hblk_no_hash, Nat.add_zero]
        have haux : ∀ t, ((List.replicate t (blk ++ [.hash])).flatten).count .hash = t := by
          intro t; induction t with
          | zero => rfl
          | succ t iht =>
            rw [List.replicate_succ, List.flatten_cons, List.count_append, List.count_append,
              hblk_no_hash, List.count_singleton_self, iht]; omega
        exact haux (n - 1)
      rw [← htk] at hcnt_take
      omega
    -- Since `(vs[p]).length < blk.length`, `(vs.take p).flatten` has length at least
    -- `((blk ++ [.hash])^(n-1)).length`!
    have hlen_n_eq : ((List.replicate n (blk ++ [.hash])).flatten).length =
        ((List.replicate (n - 1) (blk ++ [.hash])).flatten).length + (blk.length + 1) := by
      have hn1 : n = (n - 1) + 1 := by omega
      have hrep : (List.replicate n (blk ++ [.hash])).flatten =
          (List.replicate (n - 1) (blk ++ [.hash])).flatten ++ (blk ++ [.hash]) := by
        conv_lhs => rw [hn1, List.replicate_succ', List.flatten_append, List.flatten_singleton]
      rw [hrep, List.length_append, List.length_append, List.length_singleton]
    have hlen_p_ge : ((List.replicate (n - 1) (blk ++ [.hash])).flatten).length ≤
        ((vs.take p).flatten).length := by
      have hv_lt := hv_len (vs[p]'hp_lt) (List.getElem_mem hp_lt)
      have hlen_s := congrArg List.length hp_take_succ
      rw [List.length_append] at hlen_s
      omega
    have hsp_u : (vs.take p).flatten ++ (vs.drop p).flatten =
        (List.replicate (n - 1) (blk ++ [.hash])).flatten ++
          (blk ++ [.hash] ++ List.replicate (n * m) .hash) := by
      rw [hpre_split, hinnsq_u]
      have hn1 : n = (n - 1) + 1 := by omega
      have hrep : (List.replicate n (blk ++ [.hash])).flatten =
          (List.replicate (n - 1) (blk ++ [.hash])).flatten ++ (blk ++ [.hash]) := by
        conv_lhs => rw [hn1, List.replicate_succ', List.flatten_append, List.flatten_singleton]
      rw [hrep, List.append_assoc]
    have htk := congrArg
      (List.take ((List.replicate (n - 1) (blk ++ [.hash])).flatten).length) hsp_u
    rw [List.take_left, List.take_append_of_le_length hlen_p_ge] at htk
    refine ⟨((vs.take p).flatten).drop ((List.replicate (n - 1) (blk ++ [.hash])).flatten).length,
      ?_⟩
    conv_lhs => arg 1; rw [← htk]
    exact List.take_append_drop _ (vs.take p).flatten
  -- Therefore `((vs.take p).flatten).count .b ≥ (n - 1) * (n * (1 + m))`
  have hpre_b_ge : (n - 1) * (n * (1 + m)) ≤ ((vs.take p).flatten).count .b := by
    rcases hpref_n_sub with ⟨t, ht⟩
    have hc := congrArg (List.count .b) ht
    rw [List.count_append] at hc
    have hcnt_b : ((List.replicate (n - 1) (blk ++ [.hash])).flatten).count .b =
        (n - 1) * (n * (1 + m)) := by
      have haux : ∀ k, ((List.replicate k (blk ++ [.hash])).flatten).count .b =
          k * (n * (1 + m)) := by
        intro k; induction k with
        | zero => simp
        | succ k ihk =>
          rw [List.replicate_succ, List.flatten_cons, List.count_append, List.count_append,
            hblk_b, show ([InnsqAlpha.hash] : List InnsqAlpha).count .b = 0 from rfl,
            Nat.add_zero, ihk, Nat.succ_mul, Nat.add_comm]
      exact haux (n - 1)
    rw [hcnt_b] at hc; omega
  -- Pigeonhole over the `p` elements of `vs.take p`: some `v_ℓ` has `count .b ≥ 2 * N + 4`
  have hex_big : ∃ l : Fin p, 2 * N + 4 ≤ (vs[l.1]'(by omega)).count .b := by
    by_contra hall
    push Not at hall
    have hsum_le : ((vs.take p).flatten).count .b ≤ p * (2 * N + 3) := by
      have hflat_cnt : ∀ xs : List (List InnsqAlpha),
          (∀ x ∈ xs, x.count .b ≤ 2 * N + 3) → xs.flatten.count .b ≤ xs.length * (2 * N + 3) := by
        intro xs
        induction xs with
        | nil => intro _; simp
        | cons x xs ihx =>
          intro hxs
          rw [List.flatten_cons, List.count_append, List.length_cons, Nat.succ_mul]
          have h1 := hxs x List.mem_cons_self
          have h2 := ihx (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
          omega
      have h1 := hflat_cnt (vs.take p) fun x hx => by
        obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
        have hkp : k < p := by rw [List.length_take] at hk; omega
        rw [List.getElem_take] at hkx
        rw [← hkx]
        have hlt := hall ⟨k, hkp⟩
        dsimp only at hlt
        omega
      rw [List.length_take, Nat.min_eq_left (by omega)] at h1
      exact h1
    have hp_le_C : p ≤ C * (n * (n + 2 + m)) := by omega
    have hbad : (2 * N + 3) * (C * (n * (n + 2 + m))) < (n - 1) * (n * (1 + m)) := by
      have hm_eq : m = n + 2 := rfl
      have h2m : n + 2 + m = 2 * (n + 2) := by omega
      have h1 : 4 * (N + 2) * C + 2 ≤ n := hn_ge_C
      have hlin : (2 * N + 3) * C * 2 + 2 ≤ 4 * (N + 2) * C + 2 := by nlinarith
      have h2 : (2 * N + 3) * C * 2 < n - 1 := by omega
      have hpos_rhs : 0 < n * (n + 2) := by nlinarith
      calc (2 * N + 3) * (C * (n * (n + 2 + m)))
          = ((2 * N + 3) * C * 2) * (n * (n + 2)) := by rw [h2m]; ring
        _ < (n - 1) * (n * (n + 2)) := Nat.mul_lt_mul_of_pos_right h2 hpos_rhs
        _ ≤ (n - 1) * (n * (1 + m)) := by
          have : n + 2 ≤ 1 + m := by omega
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
    have hle2 : p * (2 * N + 3) ≤ (2 * N + 3) * (C * (n * (n + 2 + m))) := by
      calc p * (2 * N + 3) = (2 * N + 3) * p := Nat.mul_comm _ _
        _ ≤ (2 * N + 3) * (C * (n * (n + 2 + m))) := Nat.mul_le_mul_left _ hp_le_C
    omega
  rcases hex_big with ⟨l, hl_b⟩
  let v := vs[l.1]'(by omega)
  have hv_b : 2 * N + 4 ≤ v.count .b := hl_b
  have hv_mem_take : v ∈ vs.take p := by
    rw [List.mem_iff_getElem]
    refine ⟨l.1, by rw [List.length_take]; omega, ?_⟩
    rw [List.getElem_take]
  have hv_inf_pre : v.IsInfix (vs.take p).flatten := by
    rcases List.append_of_mem hv_mem_take with ⟨a1, a2, ha⟩
    rw [ha, List.flatten_append, List.flatten_cons]
    exact ⟨a1.flatten, a2.flatten, by simp [List.append_assoc]⟩
  have hv_hash_le : v.count .hash ≤ 1 :=
    hfirst_n_hash (vs.take p).flatten (vs.drop p).flatten hpre_split hp_hash_lt v hv_inf_pre
      (hv_len v (List.getElem_mem (by omega)))
  -- Since `v.count .hash ≤ 1`, either `largestHashFreePrefix v` or `largestHashFreeSuffix v`
  -- has `≥ N + 1` occurrences of `.b` (and `≥ 2` occurrences of `.b`, and `0` `.hash`s)
  have hpre_or_suf : ∃ (side : Bool),
      let y := (if side then largestHashFreePrefix else largestHashFreeSuffix) v
      y.count .hash = 0 ∧ max (N + 1) 2 ≤ y.count .b := by
    have hno_h_pre : (largestHashFreePrefix v).count .hash = 0 := by
      rw [List.count_eq_zero]; intro hm
      have := mem_takeWhile_eq_true hm; simp at this
    have hno_h_suf : (largestHashFreeSuffix v).count .hash = 0 := by
      rw [List.count_eq_zero]; intro hm
      have hm' : .hash ∈ v.reverse.takeWhile (· ≠ .hash) := by
        simpa [largestHashFreeSuffix_eq] using hm
      have := mem_takeWhile_eq_true hm'; simp at this
    by_cases hzh : v.count .hash = 0
    · refine ⟨true, hno_h_pre, ?_⟩
      have hno : .hash ∉ v := fun hm => by have := List.count_pos_iff.2 hm; omega
      have heq : largestHashFreePrefix v = v := by
        rw [largestHashFreePrefix_eq]
        generalize v = l at hno ⊢
        induction l with
        | nil => rfl
        | cons c cs ihc =>
          have hc : c ≠ .hash := fun h => hno (h ▸ List.mem_cons_self)
          have hcs : .hash ∉ cs := fun hm => hno (List.mem_cons_of_mem _ hm)
          rw [List.takeWhile_cons, show decide (c ≠ .hash) = true by simp [hc], ihc hcs]; rfl
      change max (N + 1) 2 ≤ (largestHashFreePrefix v).count .b
      rw [heq]; omega
    · -- `v.count .hash = 1`: `v = largestHashFreePrefix v ++ [.hash] ++ largestHashFreeSuffix v`!
      have h1h : v.count .hash = 1 := by omega
      have hsp := List.takeWhile_append_dropWhile (p := (· ≠ .hash)) (l := v)
      cases hdr : v.dropWhile (· ≠ .hash) with
      | nil =>
        exfalso
        rw [hdr, List.append_nil] at hsp
        have := congrArg (List.count .hash) hsp
        rw [show (v.takeWhile (· ≠ .hash)) = largestHashFreePrefix v from rfl, hno_h_pre] at this
        omega
      | cons c rest =>
        have hc : c = .hash := by
          have := head_dropWhile_eq_false hdr; simpa using this
        subst hc
        rw [hdr] at hsp
        have hrest_no_h : rest.count .hash = 0 := by
          have := congrArg (List.count .hash) hsp
          rw [List.count_append, List.count_cons_self,
            show (v.takeWhile (· ≠ .hash)) = largestHashFreePrefix v from rfl, hno_h_pre] at this
          omega
        have hsuf_eq : largestHashFreeSuffix v = rest := by
          rw [largestHashFreeSuffix_eq, ← hsp, List.reverse_append, List.reverse_cons,
            List.append_assoc]
          have hrev_no : ∀ x ∈ rest.reverse, decide (x ≠ .hash) = true := by
            intro x hx
            have hx' : x ∈ rest := List.mem_reverse.1 hx
            have hne : x ≠ .hash := fun h => by
              have := List.count_pos_iff.2 (h ▸ hx'); omega
            simp [hne]
          have htw : (rest.reverse ++ (.hash :: (v.takeWhile (· ≠ .hash)).reverse)).takeWhile
              (· ≠ .hash) = rest.reverse := by
            clear hsp h1h hzh hdr
            generalize rest.reverse = l at hrev_no ⊢
            induction l with
            | nil => simp
            | cons x xs ihx =>
              have hx := hrev_no x List.mem_cons_self
              rw [List.cons_append, List.takeWhile_cons, hx]
              exact congrArg (x :: ·) (ihx fun y hy => hrev_no y (List.mem_cons_of_mem _ hy))
          rw [List.singleton_append, htw, List.reverse_reverse]
        have hsum_b : (largestHashFreePrefix v).count .b + (largestHashFreeSuffix v).count .b =
            v.count .b := by
          have := congrArg (List.count .b) hsp
          rw [List.count_append, List.count_cons_of_ne (by decide),
            show (v.takeWhile (· ≠ .hash)) = largestHashFreePrefix v from rfl, ← hsuf_eq] at this
          exact this
        by_cases hLbig : N + 2 ≤ (largestHashFreePrefix v).count .b
        · refine ⟨true, hno_h_pre, ?_⟩
          change max (N + 1) 2 ≤ (largestHashFreePrefix v).count .b; omega
        · refine ⟨false, hno_h_suf, ?_⟩
          change max (N + 1) 2 ≤ (largestHashFreeSuffix v).count .b; omega
  rcases hpre_or_suf with ⟨side, hy_no_h, hy_b⟩
  -- Let `i0, j0` be the pair `ps[l]` producing `v = h_fam i0 (markAt u j0)`
  have hl_ps : l.1 < ps.length := by
    rw [← List.length_map (f := fun p : I × Fin u.length => h_fam p.1 (markAt u p.2))]
    exact Nat.lt_trans l.2 hp_lt
  let p0 := ps[l.1]'hl_ps
  have hv_eq_h : v = h_fam p0.1 (markAt u p0.2) := by
    dsimp only [v, vs]; exact List.getElem_map _
  have hp0_mem : p0 ∈ Tg.evalOrigin u := by
    rw [hTg_eq u]; exact List.getElem_mem hl_ps
  have hproj_eq : proj p0.1 (markAt u p0.2) = markAt u p0.2 := by
    have hmem_d : markAt u p0.2 ∈ dom p0.1 := ⟨u, p0.2, rfl, hu_in, hp0_mem⟩
    simp only [proj, hmem_d, ↓reduceIte]
  let y := (if side then largestHashFreePrefix else largestHashFreeSuffix) v
  let w_out := trimB y
  have hy_b_ge2 : 2 ≤ y.count .b := (le_max_right (N + 1) 2).trans hy_b
  have hy_b_geN : N + 1 ≤ y.count .b := (le_max_left (N + 1) 2).trans hy_b
  have hy_valid : y.count .hash = 0 ∧ 2 ≤ y.count .b := ⟨hy_no_h, hy_b_ge2⟩
  have hw_shape := trimB_shape y hy_valid
  have hw_ne : w_out ≠ [] := fun h0 => by
    dsimp only [w_out] at h0; rw [h0] at hw_shape; cases hw_shape.1
  have hw_in_L : w_out ∈ L := by
    rw [Set.mem_iUnion]
    refine ⟨(p0.1, side), markAt u p0.2, ?_⟩
    dsimp only [F]
    rw [hproj_eq, ← hv_eq_h]
  -- `w_out` is a `#`-free infix of `innsq u`! And ALL blocks in `u` have `a`-length `n`,
  -- so `w_out` is an infix of `(a^n b)^(n*(1+m))`, hence `w_out = bAnbWord n r` with `r ≥ N`!
  have hw_inf_innsq : w_out.IsInfix (innsq u) := by
    have h1 : w_out.IsInfix y := trimB_isInfix y
    have h2 : y.IsInfix v := by
      dsimp only [y]
      cases side with
      | true => exact (List.takeWhile_prefix _).isInfix
      | false =>
        have hrev : (largestHashFreeSuffix v).IsSuffix v := by
          rw [largestHashFreeSuffix_eq, ← List.reverse_prefix]
          simpa using List.takeWhile_prefix (fun x : InnsqAlpha => decide (x ≠ .hash))
            (l := v.reverse)
        exact hrev.isInfix
    have h3 : v.IsInfix (innsq u) := by
      rw [← hpre_split]; exact hv_inf_pre.trans (List.prefix_append _ _).isInfix
    exact (h1.trans h2).trans h3
  have hw_inf_blk : w_out.IsInfix blk := by
    rw [innsq_eq, splitHash_innsqInputShape, count_hash_innsqInputShape, List.length_replicate]
      at hw_inf_innsq
    rcases infix_of_intercalate_hash hw_shape.2.2.1 hw_inf_innsq with hnil | ⟨b0, hb0_mem, hb0_inf⟩
    · exact absurd hnil hw_ne
    · rw [List.mem_map] at hb0_mem
      rcases hb0_mem with ⟨orig, horig, rfl⟩
      rcases List.mem_append.1 horig with h1 | h2
      · rw [List.mem_map] at h1
        rcases h1 with ⟨k0, hk0, rfl⟩
        have hk0_eq : k0 = n := List.eq_of_mem_replicate hk0
        subst hk0_eq
        have hcnt : n + n * m = n * (1 + m) := by ring
        rw [hcnt] at hb0_inf
        exact hb0_inf
      · have hor : orig = [] := List.eq_of_mem_replicate h2
        subst hor
        rw [List.flatten_replicate_nil] at hb0_inf
        rcases hb0_inf with ⟨l1, r1, h1⟩
        simp only [List.append_eq_nil_iff] at h1
        exact absurd h1.1.2 hw_ne
  obtain ⟨r, hr_eq⟩ := infix_rep_anb_ends_eq_bAnbWord hw_inf_blk hw_shape.1 hw_shape.2.1
  refine ⟨n, r, hn_ge_N, ?_, hr_eq ▸ hw_in_L⟩
  have hcnt_r : r + 1 = y.count .b := by
    rw [← bAnbWord_count_b n r, ← hr_eq]; exact hw_shape.2.2.2
  omega

/-! ## Theorem `thm:counterexample`: `innsq ∉ Pebble 2` -/

private theorem pumpWord_count {Δ : Type*} [DecidableEq Δ] (c : Δ) :
    ∀ {k : ℕ} (u : Fin (k + 1) → List Δ) (v : Fin k → List Δ) (n : ℕ),
      (pumpWord u v n).count c =
        (∑ i : Fin (k + 1), (u i).count c) + n * (∑ i : Fin k, (v i).count c)
  | 0, u, _, _ => by simp [pumpWord]
  | k + 1, u, v, n => by
    rw [pumpWord, List.count_append, List.count_append,
      pumpWord_count c (fun i => u i.succ) (fun i => v i.succ) n,
      Fin.sum_univ_succ (f := fun i => (u i).count c),
      Fin.sum_univ_succ (f := fun i => (v i).count c)]
    have hrep : ((List.replicate n (v 0)).flatten).count c = n * (v 0).count c := by
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [List.replicate_succ, List.flatten_cons, List.count_append, ihn, Nat.succ_mul,
          Nat.add_comm]
    rw [hrep]; ring

private theorem isInfix_pumpWord_u {Δ : Type*} :
    ∀ {k : ℕ} (u : Fin (k + 1) → List Δ) (v : Fin k → List Δ) (n : ℕ) (j : Fin (k + 1)),
      (u j).IsInfix (pumpWord u v n)
  | 0, u, _, _, j => by
    have : j = 0 := Fin.ext (by omega)
    subst this; exact List.infix_refl _
  | k + 1, u, v, n, j => by
    refine Fin.cases ?_ ?_ j
    · rw [pumpWord_succ, List.append_assoc]; exact (List.prefix_append _ _).isInfix
    · intro j'
      rw [pumpWord_succ]
      exact (isInfix_pumpWord_u (fun i => u i.succ) (fun i => v i.succ) n j').trans
        (List.suffix_append _ _).isInfix

private theorem isInfix_pumpWord_v_rep {Δ : Type*} :
    ∀ {k : ℕ} (u : Fin (k + 1) → List Δ) (v : Fin k → List Δ) (n : ℕ) (i : Fin k),
      ((List.replicate n (v i)).flatten).IsInfix (pumpWord u v n)
  | 0, _, _, _, i => Fin.elim0 i
  | k + 1, u, v, n, i => by
    refine Fin.cases ?_ ?_ i
    · rw [pumpWord]
      exact ⟨u 0, pumpWord (fun j => u j.succ) (fun j => v j.succ) n, rfl⟩
    · intro i'
      rw [pumpWord]
      exact (isInfix_pumpWord_v_rep (fun j => u j.succ) (fun j => v j.succ) n i').trans
        (List.suffix_append _ _).isInfix

private theorem getElem_of_infix_eq {α : Type*} {l x r w : List α}
    (heq : l ++ x ++ r = w) {d : ℕ} (hd : d < x.length) (hld : l.length + d < w.length) :
    x[d]'hd = w[l.length + d]'hld := by
  have hopt := congrArg (·[l.length + d]?) heq
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left hd, List.getElem?_eq_getElem hd,
    List.getElem?_eq_getElem hld] at hopt
  exact Option.some.inj hopt

private theorem bAnbWord_infix_count_b_le_one {x : List InnsqAlpha} {n r : ℕ}
    (hinf : x.IsInfix (bAnbWord n r)) (hlen : x.length ≤ n) : x.count .b ≤ 1 := by
  by_contra hgt
  obtain ⟨i, j, hij, hj, hxi, hxj⟩ := exists_two_indices_of_two_le_count (by omega : 2 ≤ x.count .b)
  rcases hinf with ⟨l, r', heq⟩
  have hlenB : l.length + x.length + r'.length = (bAnbWord n r).length := by
    have := congrArg List.length heq; simp only [List.length_append] at this; exact this
  have hget : ∀ (d : ℕ) (hd : d < x.length),
      x[d]'hd = (bAnbWord n r)[l.length + d]'(by omega) := fun d hd =>
    getElem_of_infix_eq heq hd (by omega)
  have hmi : (l.length + i) % (n + 1) = 0 := by
    have h := hget i (by omega)
    rw [hxi, bAnbWord_getElem n r (l.length + i) (by omega)] at h
    split_ifs at h with hm
    exact hm
  have hmj : (l.length + j) % (n + 1) = 0 := by
    have h := hget j hj
    rw [hxj, bAnbWord_getElem n r (l.length + j) (by omega)] at h
    split_ifs at h with hm
    exact hm
  have hdiff : (j - i) % (n + 1) = 0 := by
    have h1 : (l.length + i + (j - i)) % (n + 1) = 0 := by
      rw [show l.length + i + (j - i) = l.length + j by omega]; exact hmj
    rw [Nat.add_mod, hmi, Nat.zero_add, Nat.mod_mod] at h1
    exact h1
  rw [Nat.mod_eq_of_lt (by omega)] at hdiff
  omega

private theorem bAnb_infix_of_infix_two_b {x : List InnsqAlpha} {n r : ℕ}
    (hinf : x.IsInfix (bAnbWord n r)) (h2 : 2 ≤ x.count .b) :
    (InnsqAlpha.b :: List.replicate n InnsqAlpha.a ++ [InnsqAlpha.b]).IsInfix x := by
  obtain ⟨i, j, hij, hj, hxi, hxj⟩ := exists_two_indices_of_two_le_count h2
  rcases hinf with ⟨l, r', heq⟩
  have hlenB : l.length + x.length + r'.length = (bAnbWord n r).length := by
    have := congrArg List.length heq; simp only [List.length_append] at this; exact this
  have hget : ∀ (d : ℕ) (hd : d < x.length),
      x[d]'hd = (bAnbWord n r)[l.length + d]'(by omega) := fun d hd =>
    getElem_of_infix_eq heq hd (by omega)
  have hmi : (l.length + i) % (n + 1) = 0 := by
    have h := hget i (by omega)
    rw [hxi, bAnbWord_getElem n r (l.length + i) (by omega)] at h
    split_ifs at h with hm
    exact hm
  have hmj : (l.length + j) % (n + 1) = 0 := by
    have h := hget j hj
    rw [hxj, bAnbWord_getElem n r (l.length + j) (by omega)] at h
    split_ifs at h with hm
    exact hm
  have hdiff : (j - i) % (n + 1) = 0 := by
    have h1 : (l.length + i + (j - i)) % (n + 1) = 0 := by
      rw [show l.length + i + (j - i) = l.length + j by omega]; exact hmj
    rw [Nat.add_mod, hmi, Nat.zero_add, Nat.mod_mod] at h1
    exact h1
  have hge_n1 : n + 1 ≤ j - i := by
    by_contra hlt
    rw [Nat.mod_eq_of_lt (by omega)] at hdiff; omega
  have hle_end : i + (n + 2) ≤ x.length := by omega
  let s := (x.drop i).take (n + 2)
  have hs_eq : s = InnsqAlpha.b :: List.replicate n InnsqAlpha.a ++ [InnsqAlpha.b] := by
    have hlen_s :
        s.length = (InnsqAlpha.b :: List.replicate n InnsqAlpha.a ++ [InnsqAlpha.b]).length := by
      simp only [s, List.length_take, List.length_drop, List.length_append, List.length_cons,
        List.length_replicate, List.length_nil]
      omega
    refine List.ext_getElem hlen_s fun d hd1 hd2 => ?_
    have hd_lt : d < n + 2 := by
      simp only [List.length_append, List.length_cons, List.length_replicate,
        List.length_nil] at hd2; omega
    have hsd : s[d]'hd1 = x[i + d]'(by omega) := by
      simp only [s, List.getElem_take, List.getElem_drop]
    rw [hsd, hget (i + d) (by omega), bAnbWord_getElem n r (l.length + (i + d)) (by omega)]
    have hmod : (l.length + (i + d)) % (n + 1) = d % (n + 1) := by
      rw [← Nat.add_assoc, Nat.add_mod, hmi, Nat.zero_add, Nat.mod_mod]
    rw [hmod]
    cases d with
    | zero => simp
    | succ d' =>
      by_cases hdn : d' = n
      · subst hdn
        simp only [Nat.mod_self, ↓reduceIte, List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp)]
        simp
      · have hmod_ne : (d' + 1) % (n + 1) ≠ 0 := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp only [hmod_ne, ↓reduceIte, List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
  refine ⟨x.take i, x.drop (i + (n + 2)), ?_⟩
  rw [← hs_eq, List.append_assoc]
  have h1 : s ++ x.drop (i + (n + 2)) = x.drop i := by
    dsimp only [s]
    rw [← List.drop_drop, List.take_append_drop]
  rw [h1, List.take_append_drop]

private theorem bAnb_infix_double_of_count_b_one {x : List InnsqAlpha} {n r : ℕ}
    (hinf : x.IsInfix (bAnbWord n r)) (h1 : x.count .b = 1) :
    (InnsqAlpha.b :: List.replicate (x.length - 1) InnsqAlpha.a ++ [InnsqAlpha.b]).IsInfix
      (x ++ x) := by
  have hno_h : .hash ∉ x := fun hm =>
    (bAnbWord_mem_shape n r).2.2 (hinf.subset hm)
  have hmem : .b ∈ x := List.count_pos_iff.1 (by omega)
  obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hmem
  have hother : ∀ (k : ℕ) (hk : k < x.length), k ≠ i → x[k]'hk = .a := by
    intro k hk hki
    have hneb : x[k]'hk ≠ .b := by
      intro hkb
      have hcnt2 : 2 ≤ x.count .b := by
        have hsub : [x[k]'hk, x[i]'hi].Sublist x ∨ [x[i]'hi, x[k]'hk].Sublist x := by
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · left
            have hs1 := List.take_append_drop (k + 1) x
            have hL : x[k]'hk ∈ x.take (k + 1) := by
              rw [List.mem_iff_getElem]; exact ⟨k, by simp; omega, by simp⟩
            have hR : x[i]'hi ∈ x.drop (k + 1) := by
              rw [List.mem_iff_getElem]
              exact ⟨i - (k + 1), by simp; omega, by simp; congr 1; omega⟩
            have hs := (List.singleton_sublist.2 hL).append (List.singleton_sublist.2 hR)
            rwa [hs1] at hs
          · right
            have hs1 := List.take_append_drop (i + 1) x
            have hL : x[i]'hi ∈ x.take (i + 1) := by
              rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp⟩
            have hR : x[k]'hk ∈ x.drop (i + 1) := by
              rw [List.mem_iff_getElem]
              exact ⟨k - (i + 1), by simp; omega, by simp; congr 1; omega⟩
            have hs := (List.singleton_sublist.2 hL).append (List.singleton_sublist.2 hR)
            rwa [hs1] at hs
        rcases hsub with hs | hs
        · have hc := hs.count_le .b
          rw [hkb, hxi] at hc; simpa using hc
        · have hc := hs.count_le .b
          rw [hkb, hxi] at hc; simpa using hc
      omega
    have hneh : x[k]'hk ≠ .hash := fun h => hno_h (h ▸ List.getElem_mem hk)
    cases hxk : x[k]'hk with
    | a => rfl
    | b => exact absurd hxk hneb
    | hash => exact absurd hxk hneh
  have hx_eq : x = List.replicate i .a ++ [.b] ++ List.replicate (x.length - 1 - i) .a := by
    refine List.ext_getElem (by simp; omega) fun k hk1 hk2 => ?_
    by_cases hlt : k < i
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_replicate, hother k hk1 (by omega)]
    · by_cases heq : k = i
      · subst heq
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simpa using hxi
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate,
          hother k hk1 heq]
  refine ⟨List.replicate i .a, List.replicate (x.length - 1 - i) .a, ?_⟩
  conv_rhs => rw [hx_eq]
  have hrep : List.replicate (x.length - 1) InnsqAlpha.a =
      List.replicate (x.length - 1 - i) .a ++ List.replicate i .a := by
    rw [← List.replicate_add]; congr 1; omega
  rw [hrep]
  simp only [List.cons_append, List.nil_append, List.append_assoc]

/-- Stronger form of Theorem `thm:counterexample`: no function in `Pebble 2` can coincide with
`innsq` even when restricted to `(a*b#)*#*` (`main.tex:693`). -/
theorem no_pebble_two_agrees_innsq_on_inputShape :
    ¬ ∃ f : List InnsqAlpha → List InnsqAlpha,
      f ∈ Pebble 2 ∧ ∀ u ∈ innsqInputShape, f u = innsq u := by
  intro hpeb
  obtain ⟨L, hL_reg, hL_shape, hL_inf, hL_large⟩ := exists_regularImage_of_innsq_pebble_two hpeb
  obtain ⟨k, K, hpump⟩ := regular_image_pumping hL_reg
  obtain ⟨n, r, hn_ge, hr_ge, hw0_mem⟩ := hL_large (max K (2 * k + 1))
  have hnK : K ≤ n := (le_max_left _ _).trans hn_ge
  have hrk : 2 * k + 1 ≤ r := (le_max_right _ _).trans hr_ge
  have hw0_len : K ≤ (bAnbWord n r).length := by
    rw [bAnbWord_length]
    have hr1 : 1 ≤ r := by omega
    have : 1 * (n + 1) ≤ r * (n + 1) := Nat.mul_le_mul_right _ hr1
    omega
  obtain ⟨u, v, hw0_eq, ⟨i_ne, hi_ne⟩, hv_le, hpump_mem⟩ := hpump (bAnbWord n r) hw0_mem hw0_len
  let w := pumpWord u v 2
  have hw_mem : w ∈ L := hpump_mem 2
  -- `w` is nonempty (`|w| > |bAnbWord n r| ≥ 1`), so `w ∈ b{a,b}*b` and `w = bAnbWord m r'`
  obtain ⟨u_in, hu_in, hw_inf_innsq⟩ := hL_inf w hw_mem
  have hw_ne : w ≠ [] := by
    intro h0
    have hlen_w : w.length = 0 := by rw [h0]; rfl
    have hlen_ge : (bAnbWord n r).length ≤ w.length := by
      dsimp only [w]
      rw [hw0_eq, pumpWord_length, pumpWord_length]
      omega
    rw [bAnbWord_length] at hlen_ge; omega
  have hw_sh : w.head? = some .b ∧ w.getLast? = some .b ∧ .hash ∉ w :=
    (hL_shape w hw_mem).resolve_left hw_ne
  obtain ⟨m, t, hw_inf_rep⟩ := hash_free_infix_innsq_inputShape hu_in hw_inf_innsq hw_sh.2.2
  obtain ⟨r', hw_eq_bAnb⟩ := infix_rep_anb_ends_eq_bAnbWord hw_inf_rep hw_sh.1 hw_sh.2.1
  -- Each `v i` has length `≤ K ≤ n` and is an infix of `bAnbWord n r`, so `(v i).count .b ≤ 1`
  have hv_b_le : ∀ i : Fin k, (v i).count .b ≤ 1 := fun i => by
    have hinf_v : (v i).IsInfix (bAnbWord n r) := by
      rw [hw0_eq]
      have h1 := isInfix_pumpWord_v_rep u v 1 i
      simpa using h1
    exact bAnbWord_infix_count_b_le_one hinf_v ((hv_le i).trans hnK)
  -- Therefore `∑ i, (v i).count .b ≤ k`, so `∑ j, (u j).count .b ≥ k + 2`
  have hsum_v : ∑ i : Fin k, (v i).count .b ≤ k := by
    calc ∑ i : Fin k, (v i).count .b ≤ ∑ _i : Fin k, 1 :=
          Finset.sum_le_sum fun i _ => hv_b_le i
      _ = k := by simp
  have hcnt_w0 : (∑ j : Fin (k + 1), (u j).count .b) + ∑ i : Fin k, (v i).count .b = r + 1 := by
    have h := congrArg (List.count .b) hw0_eq
    rw [bAnbWord_count_b, pumpWord_count, one_mul] at h
    exact h.symm
  -- Hence some `u j0` has `(u j0).count .b ≥ 2`
  have hex_u : ∃ j0 : Fin (k + 1), 2 ≤ (u j0).count .b := by
    by_contra hall
    push Not at hall
    have hsum_u : ∑ j : Fin (k + 1), (u j).count .b ≤ k + 1 := by
      calc ∑ j : Fin (k + 1), (u j).count .b ≤ ∑ _j : Fin (k + 1), 1 :=
            Finset.sum_le_sum fun j _ => by have := hall j; omega
        _ = k + 1 := by simp
    omega
  rcases hex_u with ⟨j0, hj0⟩
  -- `u j0` is an infix of BOTH `bAnbWord n r` and `w = bAnbWord m r'`, forcing `m = n`!
  have hu_inf_w0 : (u j0).IsInfix (bAnbWord n r) := by
    rw [hw0_eq]; exact isInfix_pumpWord_u u v 1 j0
  have hu_inf_w : (u j0).IsInfix (bAnbWord m r') := by
    rw [← hw_eq_bAnb]; exact isInfix_pumpWord_u u v 2 j0
  have hmn : n = m :=
    bAnb_infix_bAnbWord_eq ((bAnb_infix_of_infix_two_b hu_inf_w0 hj0).trans hu_inf_w)
  subst hmn
  -- Final case analysis (`main.tex:785-788`)
  by_cases hv_has_b : ∃ i : Fin k, 1 ≤ (v i).count .b
  · rcases hv_has_b with ⟨i, hi_ge⟩
    have hi_eq1 : (v i).count .b = 1 := le_antisymm (hv_b_le i) hi_ge
    have hinf_v : (v i).IsInfix (bAnbWord n r) := by
      rw [hw0_eq]; simpa using isInfix_pumpWord_v_rep u v 1 i
    have hvv_inf : (v i ++ v i).IsInfix (bAnbWord n r') := by
      rw [← hw_eq_bAnb]
      have h2 := isInfix_pumpWord_v_rep u v 2 i
      simpa [List.replicate_succ] using h2
    have hlen_eq : (v i).length - 1 = n :=
      bAnb_infix_bAnbWord_eq ((bAnb_infix_double_of_count_b_one hinf_v hi_eq1).trans hvv_inf)
    have hv_le_n : (v i).length ≤ n := (hv_le i).trans hnK
    have hv_pos : 1 ≤ (v i).length := by
      have : .b ∈ v i := List.count_pos_iff.1 (by omega)
      exact List.length_pos_of_mem this
    omega
  · push Not at hv_has_b
    have hv_zero : ∀ i : Fin k, (v i).count .b = 0 := fun i => Nat.lt_one_iff.1 (hv_has_b i)
    have hr_eq : r' = r := by
      have h1 : w.count .b = r' + 1 := by rw [hw_eq_bAnb, bAnbWord_count_b]
      have h2 : w.count .b = ∑ j : Fin (k + 1), (u j).count .b := by
        dsimp only [w]
        rw [pumpWord_count]
        simp [hv_zero]
      have hsum_v0 : ∑ i : Fin k, (v i).count .b = 0 := Finset.sum_eq_zero fun i _ => hv_zero i
      omega
    subst hr_eq
    have hlen_eq : (pumpWord u v 2).length = (pumpWord u v 1).length := by
      rw [← hw0_eq]; exact congrArg List.length hw_eq_bAnb
    rw [pumpWord_length, pumpWord_length] at hlen_eq
    have hpos : 0 < ∑ i : Fin k, (v i).length :=
      Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨i_ne, Finset.mem_univ _, List.length_pos_of_ne_nil hi_ne⟩
    omega

/-- Theorem `thm:counterexample` (`main.tex:544-547`): inner squaring cannot be computed with
2 pebbles (`innsq ∉ Pebble 2`). -/
theorem innsq_not_mem_pebble_two : innsq ∉ Pebble 2 := fun h =>
  no_pebble_two_agrees_innsq_on_inputShape ⟨innsq, h, fun _ _ => rfl⟩

end Papers.arxiv_2301_09234

