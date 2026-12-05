module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Kožár, Zbyněk Křivka, Alexander
   Meduna, "Final Sentential Forms", arXiv:2309.08719, https://arxiv.org/abs/2309.08719, DOI:
   https://doi.org/10.4204/EPTCS.388.6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08719.QueueNormalForm

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card

/-!
# Palindrome Finalization Simulating Left-Extended Queue Grammars

This module proves Lemma 3 (`lemma:3`, `main.tex:340-343`) together with the repaired
Claim 1 (`claim:1`, `main.tex:376-414`) and Claim 3 (`claim:3`, `main.tex:453-463`) for
the center-marked palindrome language $\{w\#w^R \mid w \in \{0, 1\}^*\}$.

## Main definitions

* `Papers.arxiv_2309_08719.encCodeword`, `encWord`: fixed-length `11`-free binary block code.
* `Papers.arxiv_2309_08719.SimNT`, `cfgOfStrongQueue`: propagating CFG simulating a
  `StrongQueueGrammar` under $\{w\#w^R \mid w \in \{0, 1\}^*\}$.

## Main results

* `Papers.arxiv_2309_08719.claim1_derivation_form`: exact two-phase derivation structure of
  `cfgOfStrongQueue` (Claim 1).
* `Papers.arxiv_2309_08719.claim3_finalizedLanguage_eq`:
  $L(G_Q, \{w\#w^R\}) = L(Q)$ (Claim 3).
* `Papers.arxiv_2309_08719.lemma3_leftExtendedQueueGrammar_eq_finalized`: Lemma 3
  (`main.tex:340-343`) with a propagating CFG.
-/

public section

namespace Papers.arxiv_2309_08719

open Language

/-! ### Fixed-length `11`-free binary block encoding -/

/-- Fixed-length (`m + 2`) binary codeword for `a : Fin m`, consisting of `a.1 + 1` zeros,
a single `true`, and `m - a.1` zeros. Every codeword starts and ends with `false` and contains
no adjacent `true, true`. -/
def encCodeword (m : ℕ) (a : Fin m) : List Bool :=
  List.replicate (a.1 + 1) false ++ [true] ++ List.replicate (m - a.1) false

/-- Homomorphic extension of `encCodeword m` to words over `Fin m`. -/
def encWord (m : ℕ) (u : List (Fin m)) : List Bool :=
  (u.map (encCodeword m)).flatten

theorem length_encCodeword (m : ℕ) (a : Fin m) : (encCodeword m a).length = m + 2 := by
  simp only [encCodeword, List.length_append, List.length_replicate, List.length_singleton]
  omega

theorem encCodeword_ne_nil (m : ℕ) (a : Fin m) : encCodeword m a ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [length_encCodeword] at this
  simp at this

theorem encCodeword_injective (m : ℕ) : Function.Injective (encCodeword m) := by
  intro a b h
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hidx := congrArg (fun l => l[a.1 + 1]?) h
    have hL : (encCodeword m a)[a.1 + 1]? = some true := by
      simp only [encCodeword, List.append_assoc]
      rw [List.getElem?_append_right (by simp)]
      simp
    have hR : (encCodeword m b)[a.1 + 1]? = some false := by
      simp only [encCodeword, List.append_assoc]
      rw [List.getElem?_append_left (by simp; omega)]
      simp [show a.1 + 1 < b.1 + 1 by omega]
    rw [hL, hR] at hidx
    simp at hidx
  · have hidx := congrArg (fun l => l[b.1 + 1]?) h
    have hL : (encCodeword m a)[b.1 + 1]? = some false := by
      simp only [encCodeword, List.append_assoc]
      rw [List.getElem?_append_left (by simp; omega)]
      simp [show b.1 + 1 < a.1 + 1 by omega]
    have hR : (encCodeword m b)[b.1 + 1]? = some true := by
      simp only [encCodeword, List.append_assoc]
      rw [List.getElem?_append_right (by simp)]
      simp
    rw [hL, hR] at hidx
    simp at hidx

@[simp]
theorem encWord_nil (m : ℕ) : encWord m [] = [] := by rfl

@[simp]
theorem encWord_cons (m : ℕ) (a : Fin m) (u : List (Fin m)) :
    encWord m (a :: u) = encCodeword m a ++ encWord m u := by rfl

@[simp]
theorem encWord_append (m : ℕ) (u v : List (Fin m)) :
    encWord m (u ++ v) = encWord m u ++ encWord m v := by
  simp [encWord, List.map_append]

theorem encWord_injective (m : ℕ) : Function.Injective (encWord m) := by
  intro u
  induction u with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons b v =>
      have := congrArg List.length h
      simp only [encWord_nil, encWord_cons, List.length_nil, List.length_append,
        length_encCodeword] at this
      omega
  | cons a u ih =>
    intro v h
    cases v with
    | nil =>
      have := congrArg List.length h
      simp only [encWord_nil, encWord_cons, List.length_nil, List.length_append,
        length_encCodeword] at this
      omega
    | cons b v =>
      simp only [encWord_cons] at h
      have hlen : (encCodeword m a).length = (encCodeword m b).length := by
        rw [length_encCodeword, length_encCodeword]
      have htake := congrArg (List.take (encCodeword m a).length) h
      rw [List.take_left, hlen, List.take_left] at htake
      have hab : a = b := encCodeword_injective m htake
      subst hab
      have htail : encWord m u = encWord m v := List.append_cancel_left h
      exact congrArg (a :: ·) (ih htail)

/-- No adjacent `true, true` occurs in a list `l : List Bool`. -/
private def NoAdjTrue (l : List Bool) : Prop :=
  ∀ i (h : i + 1 < l.length), ¬ (l[i] = true ∧ l[i + 1] = true)

private theorem noAdjTrue_reverse {l : List Bool} (h : NoAdjTrue l) : NoAdjTrue l.reverse := by
  intro i hi ⟨h1, h2⟩
  rw [List.length_reverse] at hi
  rw [List.getElem_reverse] at h1 h2
  have hlt : l.length - 1 - (i + 1) + 1 < l.length := by omega
  have heq : l.length - 1 - (i + 1) + 1 = l.length - 1 - i := by omega
  apply h (l.length - 1 - (i + 1)) hlt
  exact ⟨h2, by simpa [heq] using h1⟩

private theorem encCodeword_head_eq_false (m : ℕ) (a : Fin m) (h : 0 < (encCodeword m a).length) :
    (encCodeword m a)[0] = false := by
  simp [encCodeword, List.replicate_succ]

private theorem encCodeword_last_eq_false (m : ℕ) (a : Fin m) :
    (encCodeword m a).getLast (encCodeword_ne_nil m a) = false := by
  have hm : 0 < m - a.1 := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  have heq : encCodeword m a =
      (List.replicate (a.1 + 1) false ++ [true] ++ List.replicate k false) ++ [false] := by
    simp [encCodeword, hk, List.replicate_succ', List.append_assoc]
  simp [heq]

private theorem encCodeword_noAdjTrue (m : ℕ) (a : Fin m) : NoAdjTrue (encCodeword m a) := by
  intro i hi ⟨h1, h2⟩
  have htrue : ∀ j (hj : j < (encCodeword m a).length),
      (encCodeword m a)[j] = true → j = a.1 + 1 := by
    intro j hj hval
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget : (encCodeword m a)[j]? = some false := by
        simp only [encCodeword, List.append_assoc]
        rw [List.getElem?_append_left (by simp [hlt])]
        simp [hlt]
      rw [List.getElem?_eq_getElem hj, hval] at hget
      simp at hget
    · have hget : (encCodeword m a)[j]? = some false := by
        simp only [encCodeword]
        rw [List.getElem?_append_right (by simp; omega)]
        have hlt2 : j - (a.1 + 1 + 1) < m - a.1 := by
          have := length_encCodeword m a; omega
        simp [hlt2]
      rw [List.getElem?_eq_getElem hj, hval] at hget
      simp at hget
  have e1 := htrue i (by omega) h1
  have e2 := htrue (i + 1) hi h2
  omega

private theorem encWord_noAdjTrue_and_ends (m : ℕ) (u : List (Fin m)) :
    NoAdjTrue (encWord m u) ∧
    (∀ h : 0 < (encWord m u).length, (encWord m u)[0] = false) ∧
    (∀ h : encWord m u ≠ [], (encWord m u).getLast h = false) := by
  induction u with
  | nil =>
    refine ⟨fun i hi => by simp at hi, fun h => by simp at h, fun h => absurd rfl h⟩
  | cons a u ih =>
    rcases ih with ⟨ihNo, ihHead, ihLast⟩
    have hcNo := encCodeword_noAdjTrue m a
    have hcHead := encCodeword_head_eq_false m a
    have hcLast := encCodeword_last_eq_false m a
    have hclen : 0 < (encCodeword m a).length := by rw [length_encCodeword]; omega
    refine ⟨?_, ?_, ?_⟩
    · intro i hi ⟨h1, h2⟩
      simp only [encWord_cons, List.length_append] at hi
      simp only [encWord_cons] at h1 h2
      by_cases hlt : i + 1 < (encCodeword m a).length
      · rw [List.getElem_append_left (by omega)] at h1
        rw [List.getElem_append_left hlt] at h2
        exact hcNo i hlt ⟨h1, h2⟩
      · by_cases heq : i + 1 = (encCodeword m a).length
        · have hi_eq : i = (encCodeword m a).length - 1 := by omega
          rw [List.getElem_append_left (by omega)] at h1
          have hlast_val : (encCodeword m a)[(encCodeword m a).length - 1]'(by omega) = false := by
            rw [← List.getLast_eq_getElem]
            exact hcLast
          simp only [hi_eq] at h1
          rw [hlast_val] at h1
          cases h1
        · have hge : (encCodeword m a).length ≤ i := by omega
          rw [List.getElem_append_right hge] at h1
          rw [List.getElem_append_right (by omega)] at h2
          have hidx : i + 1 - (encCodeword m a).length = (i - (encCodeword m a).length) + 1 := by
            omega
          simp only [hidx] at h2
          exact ihNo (i - (encCodeword m a).length) (by omega) ⟨h1, h2⟩
    · intro h
      simp only [encWord_cons]
      rw [List.getElem_append_left hclen]
      exact hcHead hclen
    · intro h
      simp only [encWord_cons]
      by_cases hu : encWord m u = []
      · simp only [hu, List.append_nil]
        exact hcLast
      · rw [List.getLast_append_of_ne_nil _ hu]
        exact ihLast hu

/-- Center-marked palindrome matching for `encWord`:
`encWord u ++ [#] ++ (encWord v)^R ∈ {w#w^R}` if and only if `u = v`. -/
theorem encWord_centerPalindrome_iff (m : ℕ) (u v : List (Fin m)) :
    ((encWord m u).map Ternary.ofBool ++ [.hash] ++ ((encWord m v).map Ternary.ofBool).reverse) ∈
      centerPalindromeLang ↔ u = v := by
  rw [mem_centerPalindromeLang_iff]
  constructor
  · rintro ⟨w, hw⟩
    have hlen : (encWord m u).length = w.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hidx := congrArg (fun l => l[(encWord m u).length]?) hw
        have hL : ((encWord m u).map Ternary.ofBool ++ [.hash] ++
            ((encWord m v).map Ternary.ofBool).reverse)[(encWord m u).length]? =
            some Ternary.hash := by
          rw [List.append_assoc, List.getElem?_append_right (by simp)]
          simp
        have hR : (w.map Ternary.ofBool ++ [.hash] ++
            (w.map Ternary.ofBool).reverse)[(encWord m u).length]? =
            some (Ternary.ofBool (w[(encWord m u).length]'hlt)) := by
          rw [List.append_assoc, List.getElem?_append_left (by simp [hlt])]
          simp [hlt]
        rw [hL, hR, Option.some.injEq] at hidx
        exact Ternary.ofBool_ne_hash _ hidx.symm
      · have hidx := congrArg (fun l => l[w.length]?) hw
        have hL : ((encWord m u).map Ternary.ofBool ++ [.hash] ++
            ((encWord m v).map Ternary.ofBool).reverse)[w.length]? =
            some (Ternary.ofBool ((encWord m u)[w.length]'hgt)) := by
          rw [List.append_assoc, List.getElem?_append_left (by simp [hgt])]
          simp [hgt]
        have hR : (w.map Ternary.ofBool ++ [.hash] ++
            (w.map Ternary.ofBool).reverse)[w.length]? = some Ternary.hash := by
          rw [List.append_assoc, List.getElem?_append_right (by simp)]
          simp
        rw [hL, hR, Option.some.injEq] at hidx
        exact Ternary.ofBool_ne_hash _ hidx
    have hleft : (encWord m u).map Ternary.ofBool = w.map Ternary.ofBool := by
      have ht := congrArg (List.take (encWord m u).length) hw
      rw [List.append_assoc, List.append_assoc,
        List.take_append_of_le_length (by simp),
        List.take_append_of_le_length (by simp [hlen]),
        List.take_of_length_le (by simp),
        List.take_of_length_le (by simp [hlen])] at ht
      exact ht
    rw [hleft, List.append_assoc, List.append_assoc] at hw
    have hright := List.append_cancel_left (List.append_cancel_left hw)
    have hrev : (encWord m v).map Ternary.ofBool = w.map Ternary.ofBool := by
      have := congrArg List.reverse hright
      simpa using this
    have huv : (encWord m u).map Ternary.ofBool = (encWord m v).map Ternary.ofBool :=
      hleft.trans hrev.symm
    exact encWord_injective m (List.map_injective_iff.mpr Ternary.ofBool_injective huv)
  · rintro rfl
    exact ⟨encWord m u, rfl⟩

/-- Purely binary even-palindrome matching for `encWord` with the `[true, true]` center marker:
`encWord u ++ [true, true] ++ (encWord v)^R ∈ {ww^R}` if and only if `u = v`. -/
theorem encWord_evenPalindrome_iff (m : ℕ) (u v : List (Fin m)) :
    (encWord m u ++ [true, true] ++ (encWord m v).reverse) ∈ evenPalindromeLang ↔ u = v := by
  rw [mem_evenPalindromeLang_iff]
  constructor
  · rintro ⟨w, hw⟩
    let L := encWord m u ++ [true, true] ++ (encWord m v).reverse
    have hL_rev : L.reverse = L := by
      have hLw : L = w ++ w.reverse := hw
      rw [hLw]
      simp [List.reverse_append]
    have huniq : ∀ i (hi : i + 1 < L.length), L[i] = true → L[i + 1] = true →
        i = (encWord m u).length := by
      intro i hi h1 h2
      have ⟨huNo, _, huLast⟩ := encWord_noAdjTrue_and_ends m u
      have ⟨hvNo, _, hvLast⟩ := encWord_noAdjTrue_and_ends m v
      have hvRevNo : NoAdjTrue (encWord m v).reverse := noAdjTrue_reverse hvNo
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · by_cases hlt2 : i + 1 < (encWord m u).length
        · have e1 : L[i] = (encWord m u)[i]'(by omega) := by
            simp only [L, List.append_assoc]
            exact List.getElem_append_left (by omega)
          have e2 : L[i + 1] = (encWord m u)[i + 1]'hlt2 := by
            simp only [L, List.append_assoc]
            exact List.getElem_append_left hlt2
          exact huNo i hlt2 ⟨e1 ▸ h1, e2 ▸ h2⟩
        · have hi_eq : i + 1 = (encWord m u).length := by omega
          have hne_u : encWord m u ≠ [] := by
            intro he; simp [he] at hi_eq
          have e1 : L[i] = (encWord m u)[(encWord m u).length - 1]'(by omega) := by
            simp only [L, List.append_assoc]
            rw [List.getElem_append_left (by omega)]
            congr 1; omega
          rw [← List.getLast_eq_getElem hne_u, huLast hne_u] at e1
          rw [e1] at h1; cases h1
      · by_cases heq : i = (encWord m u).length + 1
        · have hne_v : encWord m v ≠ [] := by
            intro he
            have hLlen : L.length = (encWord m u).length + 2 := by simp [L, he]
            omega
          have e2 : L[i + 1] = (encWord m v).reverse[0]'(by simp [List.length_pos_iff, hne_v]) := by
            simp only [L]
            rw [List.getElem_append_right (by simp; omega)]
            congr 1; simp; omega
          have hrev0 : (encWord m v).reverse[0]'(by simp [List.length_pos_iff, hne_v]) = false := by
            rw [List.getElem_reverse]
            have hidx : (encWord m v).length - 1 - 0 = (encWord m v).length - 1 := by omega
            simp only [hidx]
            rw [← List.getLast_eq_getElem hne_v]
            exact hvLast hne_v
          rw [hrev0] at e2
          rw [e2] at h2; cases h2
        · have hge : (encWord m u).length + 2 ≤ i := by omega
          let j := i - ((encWord m u).length + 2)
          have hj : j + 1 < (encWord m v).reverse.length := by
            have hLlen : L.length = (encWord m u).length + 2 + (encWord m v).length := by
              simp [L, List.length_append]; omega
            simp only [j, List.length_reverse]; omega
          have e1 : L[i] = (encWord m v).reverse[j]'(by omega) := by
            simp only [L]
            rw [List.getElem_append_right (by simp; omega)]
            congr 1; simp [j]
          have e2 : L[i + 1] = (encWord m v).reverse[j + 1]'hj := by
            simp only [L]
            rw [List.getElem_append_right (by simp; omega)]
            congr 1; simp [j]; omega
          exact hvRevNo j hj ⟨e1 ▸ h1, e2 ▸ h2⟩
    have hrev_form : L.reverse = encWord m v ++ [true, true] ++ (encWord m u).reverse := by
      simp [L, List.reverse_append, List.append_assoc]
    have hv_lt : (encWord m v).length + 1 < L.length := by
      simp [L, List.length_append]; omega
    have hv1 : L[(encWord m v).length]'(by omega) = true := by
      have h1 : L[(encWord m v).length]? = some true := by
        rw [← hL_rev, hrev_form, List.append_assoc, List.getElem?_append_right (le_refl _)]
        simp
      simpa [List.getElem?_eq_getElem (by omega : (encWord m v).length < L.length)] using h1
    have hv2 : L[(encWord m v).length + 1]'hv_lt = true := by
      have h2 : L[(encWord m v).length + 1]? = some true := by
        rw [← hL_rev, hrev_form, List.append_assoc, List.getElem?_append_right (by omega)]
        have : (encWord m v).length + 1 - (encWord m v).length = 1 := by omega
        simp [this]
      simpa [List.getElem?_eq_getElem hv_lt] using h2
    have hlen : (encWord m v).length = (encWord m u).length :=
      huniq (encWord m v).length hv_lt hv1 hv2
    have htake : L.take (encWord m u).length = L.reverse.take (encWord m v).length := by
      rw [hL_rev, hlen]
    have hL_take : L.take (encWord m u).length = encWord m u := by
      simp only [L, List.append_assoc]
      rw [List.take_left]
    have hR_take : L.reverse.take (encWord m v).length = encWord m v := by
      simp only [hrev_form, List.append_assoc]
      rw [List.take_left]
    rw [hL_take, hR_take] at htake
    exact encWord_injective m htake
  · rintro rfl
    refine ⟨encWord m u ++ [true], ?_⟩
    simp [List.reverse_append, List.append_assoc]

/-! ### Propagating CFG simulating a `StrongQueueGrammar` under $\{w\#w^R\}$ -/

/-- Nonterminal alphabet of the simulating CFG `cfgOfStrongQueue` for $\{w\#w^R \mid w \in
\{0, 1\}^*\}$. -/
inductive SimNT (U1 U2 : Type*) : Type _
  /-- Start nonterminal $S$. -/
  | start
  /-- Phase-1 nonterminal $\langle q, 1 \rangle$ for $q \in U_1$. -/
  | p1 (q : U1)
  /-- Phase-2 nonterminal $\langle q, 2 \rangle$ for $q \in U_2$. -/
  | p2 (q : U2)
  /-- Final-alphabet nonterminal in $W = \{0, 1, \#\}$. -/
  | wSym (t : Ternary)
deriving DecidableEq

/-- Active nonterminal symbols appearing in a `StrongQueueGrammar`. -/
noncomputable def activeSQNT {T : Type*} (SQ : StrongQueueGrammar T) : Finset SQ.NT := by
  classical
  exact insert SQ.initSym
    (SQ.phase1Rules.image (·.popNT) ∪
     SQ.phase1Rules.biUnion (fun r => r.pushNTs.toFinset) ∪
     SQ.phase2Rules.image (·.popNT))

theorem mem_activeSQNT_of_p1_push {T : Type*} (SQ : StrongQueueGrammar T)
    {r : Phase1Rule SQ.NT SQ.U1 SQ.U2} (hr : r ∈ SQ.phase1Rules) {a : SQ.NT} (ha : a ∈ r.pushNTs) :
    a ∈ activeSQNT SQ := by
  classical
  simp only [activeSQNT, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
  exact Or.inr (Or.inl (Or.inr ⟨r, hr, ha⟩))

theorem mem_activeSQNT_of_p1_pop {T : Type*} (SQ : StrongQueueGrammar T)
    {r : Phase1Rule SQ.NT SQ.U1 SQ.U2} (hr : r ∈ SQ.phase1Rules) :
    r.popNT ∈ activeSQNT SQ := by
  classical
  simp only [activeSQNT, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  exact Or.inr (Or.inl (Or.inl ⟨r, hr, rfl⟩))

theorem mem_activeSQNT_of_p2_pop {T : Type*} (SQ : StrongQueueGrammar T)
    {r : Phase2Rule T SQ.NT SQ.U2} (hr : r ∈ SQ.phase2Rules) :
    r.popNT ∈ activeSQNT SQ := by
  classical
  simp only [activeSQNT, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  exact Or.inr (Or.inr ⟨r, hr, rfl⟩)

/-- Embedding of `Ternary` ($W = \{0, 1, \#\}$) into `Symbol T (SimNT SQ.U1 SQ.U2)`. -/
def simWEmbed {T : Type*} (SQ : StrongQueueGrammar T) :
    Ternary ↪ Symbol T (SimNT SQ.U1 SQ.U2) where
  toFun t := .nonterminal (.wSym t)
  inj' a b h := by cases h; rfl

@[simp]
theorem simWEmbed_apply {T : Type*} (SQ : StrongQueueGrammar T) (t : Ternary) :
    simWEmbed SQ t = .nonterminal (.wSym t) := by rfl

/-- Rule set of the propagating CFG `cfgOfStrongQueue`. -/
noncomputable def cfgOfStrongQueueRules {T : Type*} (SQ : StrongQueueGrammar T) :
    Finset (ContextFreeRule T (SimNT SQ.U1 SQ.U2)) := by
  classical
  let A := activeSQNT SQ
  let e : ↥A ≃ Fin A.card := A.equivFin
  let idxOf : ∀ a : SQ.NT, a ∈ A → Fin A.card := fun a ha => e ⟨a, ha⟩
  let encSym : ∀ a : SQ.NT, a ∈ A → List (Symbol T (SimNT SQ.U1 SQ.U2)) := fun a ha =>
    (encCodeword A.card (idxOf a ha)).map fun b => .nonterminal (.wSym (Ternary.ofBool b))
  let encList : ∀ xs : List SQ.NT, (∀ a ∈ xs, a ∈ A) → List (Symbol T (SimNT SQ.U1 SQ.U2)) :=
    fun xs hxs =>
      (xs.pmap (fun a ha => encSym a ha) hxs).flatten
  let nextNT : SQ.U1 ⊕ SQ.U2 → SimNT SQ.U1 SQ.U2
    | .inl q => .p1 q
    | .inr q => .p2 q
  let startRules : Finset (ContextFreeRule T (SimNT SQ.U1 SQ.U2)) :=
    (SQ.phase1Rules.filter fun r =>
      r.popNT = SQ.initSym ∧ r.fromState = SQ.initState).attach.image
      fun ⟨r, hr⟩ =>
        have hr1 : r ∈ SQ.phase1Rules := (Finset.mem_filter.mp hr).1
        let u := encList r.pushNTs (fun a ha => by
          simp only [A, activeSQNT, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
            List.mem_toFinset]
          exact Or.inr (Or.inl (Or.inr ⟨r, hr1, ha⟩)))
        ⟨.start, u ++ [.nonterminal (nextNT r.toState)]⟩
  let p1Rules : Finset (ContextFreeRule T (SimNT SQ.U1 SQ.U2)) :=
    SQ.phase1Rules.attach.image fun ⟨r, hr⟩ =>
      let u := encList r.pushNTs (fun a ha => by
        simp only [A, activeSQNT, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
          List.mem_toFinset]
        exact Or.inr (Or.inl (Or.inr ⟨r, hr, ha⟩)))
      let v := (encSym r.popNT (by
        simp only [A, activeSQNT, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        exact Or.inr (Or.inl (Or.inl ⟨r, hr, rfl⟩)))).reverse
      ⟨.p1 r.fromState, u ++ [.nonterminal (nextNT r.toState)] ++ v⟩
  let p2Rules : Finset (ContextFreeRule T (SimNT SQ.U1 SQ.U2)) :=
    SQ.phase2Rules.attach.image fun ⟨r, hr⟩ =>
      let v := (encSym r.popNT (by
        simp only [A, activeSQNT, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        exact Or.inr (Or.inr ⟨r, hr, rfl⟩))).reverse
      match r.toState with
      | some q' => ⟨.p2 r.fromState, r.pushTerm.map .terminal ++ [.nonterminal (.p2 q')] ++ v⟩
      | none => ⟨.p2 r.fromState, r.pushTerm.map .terminal ++ [.nonterminal (.wSym .hash)] ++ v⟩
  exact startRules ∪ (p1Rules ∪ p2Rules)

/-- Propagating CFG $G_Q$ simulating `SQ : StrongQueueGrammar T` under
$\{w\#w^R \mid w \in \{0, 1\}^*\}$. -/
noncomputable abbrev cfgOfStrongQueue {T : Type*} (SQ : StrongQueueGrammar T) :
    ContextFreeGrammar T :=
  { NT := SimNT SQ.U1 SQ.U2
    initial := .start
    rules := cfgOfStrongQueueRules SQ }

/-- Membership characterization for `(cfgOfStrongQueue SQ).rules`. -/
theorem mem_cfgOfStrongQueue_rules_iff {T : Type*} (SQ : StrongQueueGrammar T)
    (r : ContextFreeRule T (SimNT SQ.U1 SQ.U2)) :
    let A := activeSQNT SQ
    let e : ↥A ≃ Fin A.card := A.equivFin
    let encSym : ∀ a : SQ.NT, a ∈ A → List (Symbol T (SimNT SQ.U1 SQ.U2)) := fun a ha =>
      (encCodeword A.card (e ⟨a, ha⟩)).map fun b => .nonterminal (.wSym (Ternary.ofBool b))
    let encList : ∀ xs : List SQ.NT, (∀ a ∈ xs, a ∈ A) → List (Symbol T (SimNT SQ.U1 SQ.U2)) :=
      fun xs hxs => (xs.pmap (fun a ha => encSym a ha) hxs).flatten
    let nextNT : SQ.U1 ⊕ SQ.U2 → SimNT SQ.U1 SQ.U2
      | .inl q => .p1 q
      | .inr q => .p2 q
    r ∈ (cfgOfStrongQueue SQ).rules ↔
      (∃ (r₁ : Phase1Rule SQ.NT SQ.U1 SQ.U2) (hr₁ : r₁ ∈ SQ.phase1Rules),
        r₁.popNT = SQ.initSym ∧ r₁.fromState = SQ.initState ∧
        r = ⟨.start, encList r₁.pushNTs (fun _ ha => mem_activeSQNT_of_p1_push SQ hr₁ ha) ++
          [.nonterminal (nextNT r₁.toState)]⟩) ∨
      (∃ (r₁ : Phase1Rule SQ.NT SQ.U1 SQ.U2) (hr₁ : r₁ ∈ SQ.phase1Rules),
        r = ⟨.p1 r₁.fromState,
          encList r₁.pushNTs (fun _ ha => mem_activeSQNT_of_p1_push SQ hr₁ ha) ++
          [.nonterminal (nextNT r₁.toState)] ++
          (encSym r₁.popNT (mem_activeSQNT_of_p1_pop SQ hr₁)).reverse⟩) ∨
      (∃ (r₂ : Phase2Rule T SQ.NT SQ.U2) (hr₂ : r₂ ∈ SQ.phase2Rules),
        r = match r₂.toState with
          | some q' => ⟨.p2 r₂.fromState, r₂.pushTerm.map .terminal ++ [.nonterminal (.p2 q')] ++
              (encSym r₂.popNT (mem_activeSQNT_of_p2_pop SQ hr₂)).reverse⟩
          | none => ⟨.p2 r₂.fromState, r₂.pushTerm.map .terminal ++ [.nonterminal (.wSym .hash)] ++
              (encSym r₂.popNT (mem_activeSQNT_of_p2_pop SQ hr₂)).reverse⟩) := by
  classical
  dsimp only [cfgOfStrongQueue, cfgOfStrongQueueRules]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, Finset.mem_filter, true_and,
    Subtype.exists]
  constructor
  · rintro (⟨r₁, ⟨hr₁, hpop, hfrom⟩, rfl⟩ | ⟨r₁, hr₁, rfl⟩ | ⟨r₂, hr₂, rfl⟩)
    · exact Or.inl ⟨r₁, hr₁, hpop, hfrom, rfl⟩
    · exact Or.inr (Or.inl ⟨r₁, hr₁, rfl⟩)
    · exact Or.inr (Or.inr ⟨r₂, hr₂, rfl⟩)
  · rintro (⟨r₁, hr₁, hpop, hfrom, rfl⟩ | ⟨r₁, hr₁, rfl⟩ | ⟨r₂, hr₂, rfl⟩)
    · exact Or.inl ⟨r₁, ⟨hr₁, hpop, hfrom⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨r₁, hr₁, rfl⟩)
    · exact Or.inr (Or.inr ⟨r₂, hr₂, rfl⟩)

/-- `cfgOfStrongQueue SQ` is a propagating (non-erasing) context-free grammar. -/
theorem isPropagating_cfgOfStrongQueue {T : Type*} (SQ : StrongQueueGrammar T) :
    IsPropagating (cfgOfStrongQueue SQ) := by
  classical
  rw [isPropagating_iff]
  intro r hr
  dsimp only [cfgOfStrongQueue, cfgOfStrongQueueRules] at hr
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hr
  rcases hr with ⟨r₁, _, rfl⟩ | ⟨r₁, _, rfl⟩ | ⟨r₂, _, hEq⟩
  · simp
  · simp
  · cases hto : r₂.toState with
    | none => simp only [hto] at hEq; subst hEq; simp
    | some q' => simp only [hto] at hEq; subst hEq; simp

/-- The lifted center-marked palindrome language over
$W = \mathrm{range}(\mathrm{simWEmbed}\;SQ)$. -/
noncomputable def simCenterPalLang {T : Type*} (SQ : StrongQueueGrammar T) :
    Language (Set.range (simWEmbed SQ)) :=
  Language.map (Equiv.ofInjective (simWEmbed SQ) (simWEmbed SQ).injective) centerPalindromeLang

/-- Claim 1 (`claim:1`, `main.tex:376-414`) for the repaired propagating CFG `cfgOfStrongQueue`:
every sentential form `y` derived from `S` containing no control nonterminals (`start`, `p1`,
`p2`) arises from a two-phase rule chain `r₀ :: rs₁` and `rs₂` whose left `W`-part encodes
the pushed nonterminals, middle `T`-part is the terminal output, `#` separates the halves, and
right `W`-part is the reversed encoding of the popped nonterminals. -/
theorem claim1_derivation_form {T : Type*} (SQ : StrongQueueGrammar T)
    (y : List (Symbol T (SimNT SQ.U1 SQ.U2))) :
    let W : Set (Symbol T (SimNT SQ.U1 SQ.U2)) := Set.range (simWEmbed SQ)
    let A := activeSQNT SQ
    let e : ↥A ≃ Fin A.card := A.equivFin
    let encBoolList : ∀ xs : List SQ.NT, (∀ a ∈ xs, a ∈ A) → List Bool := fun xs hxs =>
      encWord A.card (xs.pmap (fun a ha => e ⟨a, ha⟩) hxs)
    ((cfgOfStrongQueue SQ).Generates y ∧ weakIdNonW W y = []) ↔
      ∃ (r₀ : Phase1Rule SQ.NT SQ.U1 SQ.U2)
        (rs₁ : List (Phase1Rule SQ.NT SQ.U1 SQ.U2))
        (rs₂ : List (Phase2Rule T SQ.NT SQ.U2))
        (qMid : SQ.U2)
        (hpush : ∀ a ∈ ((r₀ :: rs₁).map (·.pushNTs)).flatten, a ∈ A)
        (hpop : ∀ a ∈ rs₁.map (·.popNT) ++ rs₂.map (·.popNT), a ∈ A),
        r₀.popNT = SQ.initSym ∧
        SQ.Phase1Chain (r₀ :: rs₁) SQ.initState qMid ∧
        SQ.Phase2Chain rs₂ qMid ∧
        y = (encBoolList _ hpush).map (fun b => .nonterminal (.wSym (Ternary.ofBool b))) ++
            (rs₂.map (·.pushTerm)).flatten.map Symbol.terminal ++
            [.nonterminal (.wSym .hash)] ++
            ((encBoolList _ hpop).map
              (fun b => .nonterminal (.wSym (Ternary.ofBool b)))).reverse := by
  classical
  intro W A e encBoolList
  let idxOf : ∀ a : SQ.NT, a ∈ A → Fin A.card := fun a ha => e ⟨a, ha⟩
  let encSym : ∀ a : SQ.NT, a ∈ A → List (Symbol T (SimNT SQ.U1 SQ.U2)) := fun a ha =>
    (encCodeword A.card (idxOf a ha)).map fun b => .nonterminal (.wSym (Ternary.ofBool b))
  let encList : ∀ xs : List SQ.NT, (∀ a ∈ xs, a ∈ A) → List (Symbol T (SimNT SQ.U1 SQ.U2)) :=
    fun xs hxs => (xs.pmap (fun a ha => encSym a ha) hxs).flatten
  have hencList_eq : ∀ (xs : List SQ.NT) (hxs : ∀ a ∈ xs, a ∈ A),
      encList xs hxs =
        (encBoolList xs hxs).map (fun b => .nonterminal (.wSym (Ternary.ofBool b))) := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [encList, encBoolList, encWord_cons, List.pmap, List.flatten_cons, List.map_append]
      congr 1
      exact ih (fun b hb => hxs b (List.mem_cons_of_mem _ hb))
  have hmem_p1_push : ∀ r ∈ SQ.phase1Rules, ∀ a ∈ r.pushNTs, a ∈ A := by
    intro r hr a ha
    simp only [A, activeSQNT, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
      List.mem_toFinset]
    exact Or.inr (Or.inl (Or.inr ⟨r, hr, ha⟩))
  have hmem_p1_pop : ∀ r ∈ SQ.phase1Rules, r.popNT ∈ A := by
    intro r hr
    simp only [A, activeSQNT, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact Or.inr (Or.inl (Or.inl ⟨r, hr, rfl⟩))
  have hmem_p2_pop : ∀ r ∈ SQ.phase2Rules, r.popNT ∈ A := by
    intro r hr
    simp only [A, activeSQNT, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact Or.inr (Or.inr ⟨r, hr, rfl⟩)
  -- Helper: symbols in W or terminals cannot be rewritten by cfgOfStrongQueue.
  have hno_rule_w : ∀ t : Ternary, ∀ r ∈ (cfgOfStrongQueue SQ).rules, r.input ≠ .wSym t := by
    intro t r hr
    dsimp only [cfgOfStrongQueue, cfgOfStrongQueueRules] at hr
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists] at hr
    rcases hr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨r₂, _, hEq⟩
    · simp
    · simp
    · cases hto : r₂.toState with
      | none => simp only [hto] at hEq; subst hEq; simp
      | some q' => simp only [hto] at hEq; subst hEq; simp
  have hder_frozen : ∀ (xs z : List (Symbol T (SimNT SQ.U1 SQ.U2))),
      weakIdNonW W xs = [] → (cfgOfStrongQueue SQ).Derives xs z → z = xs := by
    intro xs z hnw hd
    rcases hd.eq_or_head with rfl | ⟨v, hprod, -⟩
    · rfl
    · exfalso
      obtain ⟨r, hr, hmem⟩ := hprod.exists_nonterminal_input_mem
      have hinW := (weakIdNonW_eq_nil_iff.mp hnw) r.input hmem
      rcases hinW with ⟨t, ht⟩
      have heq : SimNT.wSym t = r.input := Symbol.nonterminal.inj ht
      exact hno_rule_w t r hr heq.symm
  have hnw_enc : ∀ (bs : List Bool),
      weakIdNonW W (bs.map fun b =>
        Symbol.nonterminal (T := T) (.wSym (Ternary.ofBool b))) = [] := by
    intro bs
    rw [weakIdNonW_eq_nil_iff]
    intro X hX
    rcases List.mem_map.mp hX with ⟨b, -, hb⟩
    exact ⟨Ternary.ofBool b, hb⟩
  have hnw_term : ∀ (ts : List T),
      weakIdNonW W (ts.map (Symbol.terminal (N := SimNT SQ.U1 SQ.U2))) = [] := by
    intro ts
    rw [weakIdNonW_eq_nil_iff]
    intro X hX; simp at hX
  have hnw_hash :
      weakIdNonW W ([.nonterminal (.wSym .hash)] : List (Symbol T (SimNT SQ.U1 SQ.U2))) = [] := by
    rw [weakIdNonW_eq_nil_iff]
    intro X hX
    simp only [List.mem_singleton, Symbol.nonterminal.injEq] at hX
    subst hX
    exact ⟨.hash, rfl⟩
  -- Phase-2 derivation characterization from `p2 q`.
  have hp2_iff : ∀ (q : SQ.U2) (z : List (Symbol T (SimNT SQ.U1 SQ.U2))),
      ((cfgOfStrongQueue SQ).Derives [.nonterminal (.p2 q)] z ∧ weakIdNonW W z = []) ↔
        ∃ (rs₂ : List (Phase2Rule T SQ.NT SQ.U2))
          (hpop : ∀ a ∈ rs₂.map (·.popNT), a ∈ A),
          SQ.Phase2Chain rs₂ q ∧
          z = (rs₂.map (·.pushTerm)).flatten.map Symbol.terminal ++
              [.nonterminal (.wSym .hash)] ++
              ((encBoolList _ hpop).map
                (fun b => .nonterminal (.wSym (Ternary.ofBool b)))).reverse := by
    intro q z
    constructor
    · rintro ⟨hd, hnw⟩
      suffices ∀ n (q : SQ.U2) (z : List (Symbol T (SimNT SQ.U1 SQ.U2))),
          z.length = n → (cfgOfStrongQueue SQ).Derives [.nonterminal (.p2 q)] z →
          weakIdNonW W z = [] →
          ∃ (rs₂ : List (Phase2Rule T SQ.NT SQ.U2))
            (hpop : ∀ a ∈ rs₂.map (·.popNT), a ∈ A),
            SQ.Phase2Chain rs₂ q ∧
            z = (rs₂.map (·.pushTerm)).flatten.map Symbol.terminal ++
                [.nonterminal (.wSym .hash)] ++
                ((encBoolList _ hpop).map
                  (fun b => .nonterminal (.wSym (Ternary.ofBool b)))).reverse from
        this z.length q z rfl hd hnw
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro q z hlen hd hnw
        rcases hd.eq_or_head with rfl | ⟨v, hprod, hrest⟩
        · exfalso
          have hinW := (weakIdNonW_eq_nil_iff.mp hnw) (.p2 q) List.mem_cons_self
          rcases hinW with ⟨t, ht⟩
          cases ht
        · obtain ⟨rG, hrG, hrin, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hprod
          dsimp only [cfgOfStrongQueue, cfgOfStrongQueueRules] at hrG
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
            Subtype.exists] at hrG
          rcases hrG with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨r₂, hr₂, hEq⟩
          · cases hrin
          · cases hrin
          · cases hto : r₂.toState with
            | none =>
              simp only [hto] at hEq
              subst hEq
              cases hrin
              have hfrozen : weakIdNonW W
                  (r₂.pushTerm.map Symbol.terminal ++ [.nonterminal (.wSym .hash)] ++
                    (encSym r₂.popNT (hmem_p2_pop r₂ hr₂)).reverse) = [] := by
                rw [weakIdNonW_append, weakIdNonW_append, hnw_term, hnw_hash]
                simp only [List.nil_append]
                rw [weakIdNonW_eq_nil_iff]
                intro X hX
                rw [List.mem_reverse] at hX
                rcases List.mem_map.mp hX with ⟨b, _, hb⟩
                exact ⟨Ternary.ofBool b, hb⟩
              have hz := hder_frozen _ z hfrozen hrest
              subst hz
              have hpop : ∀ a ∈ ([r₂] : List (Phase2Rule T SQ.NT SQ.U2)).map (·.popNT), a ∈ A := by
                intro a ha
                simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
                exact ha ▸ hmem_p2_pop r₂ hr₂
              refine ⟨[r₂], hpop, (SQ.phase2Chain_singleton _ _).mpr ⟨hr₂, rfl, hto⟩, ?_⟩
              simp [encBoolList, encSym, idxOf, encWord_cons]
            | some q' =>
              simp only [hto] at hEq
              subst hEq
              cases hrin
              obtain ⟨x₁₂, x₃, hx₁₂, hx₃, rfl⟩ := ContextFreeGrammar.Derives.append_split hrest
              obtain ⟨x₁, x₂, hx₁, hx₂, rfl⟩ := hx₁₂.append_split
              have hx₁_eq : x₁ = r₂.pushTerm.map Symbol.terminal :=
                ContextFreeGrammar.derives_map_terminal_iff.mp hx₁
              have hx₃_nw : weakIdNonW W (encSym r₂.popNT (hmem_p2_pop r₂ hr₂)).reverse = [] := by
                rw [weakIdNonW_eq_nil_iff]
                intro X hX
                rw [List.mem_reverse] at hX
                rcases List.mem_map.mp hX with ⟨b, _, hb⟩
                exact ⟨Ternary.ofBool b, hb⟩
              have hx₃_eq : x₃ = (encSym r₂.popNT (hmem_p2_pop r₂ hr₂)).reverse :=
                hder_frozen _ _ hx₃_nw hx₃
              subst hx₁_eq hx₃_eq
              have hx₂_nw : weakIdNonW W x₂ = [] := by
                simp only [weakIdNonW_append, List.append_eq_nil_iff] at hnw
                exact hnw.1.2
              have hlt : x₂.length < n := by
                have hc : (encSym r₂.popNT (hmem_p2_pop r₂ hr₂)).length = A.card + 2 := by
                  simp [encSym, length_encCodeword]
                simp only [List.length_append, List.length_reverse, hc] at hlen
                omega
              obtain ⟨rs₂, hpop₂, hchain₂, rfl⟩ := ih x₂.length hlt q' x₂ rfl hx₂ hx₂_nw
              cases rs₂ with
              | nil => simp at hchain₂
              | cons r₃ rs₃ =>
                have hpop' : ∀ a ∈ (r₂ :: r₃ :: rs₃).map (·.popNT), a ∈ A := by
                  intro a ha
                  change a ∈ r₂.popNT :: (r₃ :: rs₃).map (·.popNT) at ha
                  rcases List.mem_cons.mp ha with rfl | ha'
                  · exact hmem_p2_pop r₂ hr₂
                  · exact hpop₂ a ha'
                refine ⟨r₂ :: r₃ :: rs₃, hpop',
                  (SQ.phase2Chain_cons_cons _ _ _ _).mpr ⟨hr₂, rfl, q', hto, hchain₂⟩, ?_⟩
                simp [encBoolList, encSym, idxOf, encWord_cons, List.map_append,
                  List.reverse_append, List.append_assoc]
    · rintro ⟨rs₂, hpop, hchain, rfl⟩
      refine ⟨?_, ?_⟩
      · induction rs₂ generalizing q with
        | nil => simp at hchain
        | cons r₂ rs₂ ih =>
          cases rs₂ with
          | nil =>
            rcases (SQ.phase2Chain_singleton _ _).mp hchain with ⟨hr₂, hfrom, hto⟩
            have hmem : (⟨.p2 q, r₂.pushTerm.map .terminal ++ [.nonterminal (.wSym .hash)] ++
                (encSym r₂.popNT (hmem_p2_pop r₂ hr₂)).reverse⟩ :
                ContextFreeRule T (SimNT SQ.U1 SQ.U2)) ∈ (cfgOfStrongQueue SQ).rules := by
              dsimp only [cfgOfStrongQueue, cfgOfStrongQueueRules]
              refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
              simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
              exact ⟨r₂, hr₂, by simp [hto, hfrom, encSym, idxOf, A, e]⟩
            have hstep : (cfgOfStrongQueue SQ).Produces [.nonterminal (.p2 q)]
                (r₂.pushTerm.map .terminal ++ [.nonterminal (.wSym .hash)] ++
                  (encSym r₂.popNT (hmem_p2_pop r₂ hr₂)).reverse) :=
              ⟨_, hmem, ContextFreeRule.Rewrites.input_output⟩
            simpa [encBoolList, encSym, idxOf, encWord_cons] using hstep.single
          | cons r₃ rs₃ =>
            rcases (SQ.phase2Chain_cons_cons _ _ _ _).mp hchain with ⟨hr₂, hfrom, q', hto, hchain'⟩
            have hmem : (⟨.p2 q, r₂.pushTerm.map .terminal ++ [.nonterminal (.p2 q')] ++
                (encSym r₂.popNT (hmem_p2_pop r₂ hr₂)).reverse⟩ :
                ContextFreeRule T (SimNT SQ.U1 SQ.U2)) ∈ (cfgOfStrongQueue SQ).rules := by
              dsimp only [cfgOfStrongQueue, cfgOfStrongQueueRules]
              refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
              simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
              exact ⟨r₂, hr₂, by simp [hto, hfrom, encSym, idxOf, A, e]⟩
            have hstep : (cfgOfStrongQueue SQ).Produces [.nonterminal (.p2 q)]
                (r₂.pushTerm.map .terminal ++ [.nonterminal (.p2 q')] ++
                  (encSym r₂.popNT (hmem_p2_pop r₂ hr₂)).reverse) :=
              ⟨_, hmem, ContextFreeRule.Rewrites.input_output⟩
            have hpop' : ∀ a ∈ (r₃ :: rs₃).map (·.popNT), a ∈ A :=
              fun a ha => hpop a (List.mem_cons_of_mem _ ha)
            have htail := ih q' hpop' hchain'
            have hctx := (htail.append_left (r₂.pushTerm.map Symbol.terminal)).append_right
              (encSym r₂.popNT (hmem_p2_pop r₂ hr₂)).reverse
            refine hstep.trans_derives ?_
            simpa [encBoolList, encSym, idxOf, encWord_cons, List.map_append,
              List.reverse_append, List.append_assoc] using hctx
      · rw [weakIdNonW_append, weakIdNonW_append, hnw_term, hnw_hash]
        simp only [List.nil_append]
        rw [weakIdNonW_eq_nil_iff]
        intro X hX
        rw [List.mem_reverse] at hX
        rcases List.mem_map.mp hX with ⟨b, -, hb⟩
        exact ⟨Ternary.ofBool b, hb⟩
  -- Phase-1 derivation characterization from `p1 q`.
  have hp1_iff : ∀ (q : SQ.U1) (z : List (Symbol T (SimNT SQ.U1 SQ.U2))),
      ((cfgOfStrongQueue SQ).Derives [.nonterminal (.p1 q)] z ∧ weakIdNonW W z = []) ↔
        ∃ (rs₁ : List (Phase1Rule SQ.NT SQ.U1 SQ.U2))
          (rs₂ : List (Phase2Rule T SQ.NT SQ.U2))
          (qMid : SQ.U2)
          (hpush : ∀ a ∈ (rs₁.map (·.pushNTs)).flatten, a ∈ A)
          (hpop : ∀ a ∈ rs₁.map (·.popNT) ++ rs₂.map (·.popNT), a ∈ A),
          SQ.Phase1Chain rs₁ q qMid ∧
          SQ.Phase2Chain rs₂ qMid ∧
          z = (encBoolList _ hpush).map (fun b => .nonterminal (.wSym (Ternary.ofBool b))) ++
              (rs₂.map (·.pushTerm)).flatten.map Symbol.terminal ++
              [.nonterminal (.wSym .hash)] ++
              ((encBoolList _ hpop).map
                (fun b => .nonterminal (.wSym (Ternary.ofBool b)))).reverse := by
    intro q z
    constructor
    · rintro ⟨hd, hnw⟩
      suffices ∀ n (q : SQ.U1) (z : List (Symbol T (SimNT SQ.U1 SQ.U2))),
          z.length = n → (cfgOfStrongQueue SQ).Derives [.nonterminal (.p1 q)] z →
          weakIdNonW W z = [] →
          ∃ (rs₁ : List (Phase1Rule SQ.NT SQ.U1 SQ.U2))
            (rs₂ : List (Phase2Rule T SQ.NT SQ.U2))
            (qMid : SQ.U2)
            (hpush : ∀ a ∈ (rs₁.map (·.pushNTs)).flatten, a ∈ A)
            (hpop : ∀ a ∈ rs₁.map (·.popNT) ++ rs₂.map (·.popNT), a ∈ A),
            SQ.Phase1Chain rs₁ q qMid ∧
            SQ.Phase2Chain rs₂ qMid ∧
            z = (encBoolList _ hpush).map (fun b => .nonterminal (.wSym (Ternary.ofBool b))) ++
                (rs₂.map (·.pushTerm)).flatten.map Symbol.terminal ++
                [.nonterminal (.wSym .hash)] ++
                ((encBoolList _ hpop).map
                  (fun b => .nonterminal (.wSym (Ternary.ofBool b)))).reverse from
        this z.length q z rfl hd hnw
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro q z hlen hd hnw
        rcases hd.eq_or_head with rfl | ⟨v, hprod, hrest⟩
        · exfalso
          have hinW := (weakIdNonW_eq_nil_iff.mp hnw) (.p1 q) List.mem_cons_self
          rcases hinW with ⟨t, ht⟩
          cases ht
        · obtain ⟨rG, hrG, hrin, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hprod
          dsimp only [cfgOfStrongQueue, cfgOfStrongQueueRules] at hrG
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
            Subtype.exists] at hrG
          rcases hrG with ⟨_, _, rfl⟩ | ⟨r₁, hr₁, rfl⟩ | ⟨r₂, _, hEq⟩
          · cases hrin
          · cases hrin
            obtain ⟨x₁₂, x₃, hx₁₂, hx₃, rfl⟩ := ContextFreeGrammar.Derives.append_split hrest
            obtain ⟨x₁, x₂, hx₁, hx₂, rfl⟩ := hx₁₂.append_split
            have hpush₁ := hmem_p1_push r₁ hr₁
            have hpop₁ := hmem_p1_pop r₁ hr₁
            have hx₁_nw : weakIdNonW W (encList r₁.pushNTs hpush₁) = [] := by
              rw [hencList_eq]; exact hnw_enc _
            have hx₃_nw : weakIdNonW W (encSym r₁.popNT hpop₁).reverse = [] := by
              rw [weakIdNonW_eq_nil_iff]
              intro X hX
              rw [List.mem_reverse] at hX
              rcases List.mem_map.mp hX with ⟨b, _, hb⟩
              exact ⟨Ternary.ofBool b, hb⟩
            have hx₁_eq : x₁ = encList r₁.pushNTs hpush₁ := hder_frozen _ _ hx₁_nw hx₁
            have hx₃_eq : x₃ = (encSym r₁.popNT hpop₁).reverse := hder_frozen _ _ hx₃_nw hx₃
            subst hx₁_eq hx₃_eq
            have hx₂_nw : weakIdNonW W x₂ = [] := by
              simp only [weakIdNonW_append, List.append_eq_nil_iff] at hnw
              exact hnw.1.2
            cases hto : r₁.toState with
            | inr qMid =>
              simp only [hto] at hx₂
              obtain ⟨rs₂, hpop₂, hchain₂, rfl⟩ := (hp2_iff qMid x₂).mp ⟨hx₂, hx₂_nw⟩
              have hpush' : ∀ a ∈ ([r₁] : List (Phase1Rule SQ.NT SQ.U1 SQ.U2)).map (·.pushNTs)
                  |>.flatten, a ∈ A := by
                intro a ha; simp only [List.map_cons, List.map_nil, List.flatten_cons,
                  List.flatten_nil, List.append_nil] at ha
                exact hpush₁ a ha
              have hpop' : ∀ a ∈ [r₁].map (·.popNT) ++ rs₂.map (·.popNT), a ∈ A := by
                intro a ha
                simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                  List.mem_cons] at ha
                rcases ha with rfl | ha'
                · exact hpop₁
                · exact hpop₂ a ha'
              refine ⟨[r₁], rs₂, qMid, hpush', hpop',
                (SQ.phase1Chain_singleton _ _ _).mpr ⟨hr₁, rfl, hto⟩, hchain₂, ?_⟩
              rw [hencList_eq]
              simp [encBoolList, encSym, idxOf, encWord_cons, List.map_append,
                List.reverse_append, List.append_assoc]
            | inl q₁ =>
              simp only [hto] at hx₂
              have hlt : x₂.length < n := by
                have hc : (encSym r₁.popNT hpop₁).length = A.card + 2 := by
                  simp [encSym, length_encCodeword]
                simp only [List.length_append, List.length_reverse, hc] at hlen
                omega
              obtain ⟨rs₁, rs₂, qMid, hpush_rest, hpop_rest, hc₁, hc₂, rfl⟩ :=
                ih x₂.length hlt q₁ x₂ rfl hx₂ hx₂_nw
              cases rs₁ with
              | nil => simp at hc₁
              | cons r' rs' =>
                have hpush' : ∀ a ∈ ((r₁ :: r' :: rs').map (·.pushNTs)).flatten, a ∈ A := by
                  intro a ha
                  change a ∈ r₁.pushNTs ++ ((r' :: rs').map (·.pushNTs)).flatten at ha
                  rcases List.mem_append.mp ha with ha | ha
                  · exact hpush₁ a ha
                  · exact hpush_rest a ha
                have hpop' : ∀ a ∈ (r₁ :: r' :: rs').map (·.popNT) ++ rs₂.map (·.popNT), a ∈ A := by
                  intro a ha
                  change a ∈ r₁.popNT :: ((r' :: rs').map (·.popNT) ++ rs₂.map (·.popNT)) at ha
                  rcases List.mem_cons.mp ha with rfl | ha'
                  · exact hpop₁
                  · exact hpop_rest a ha'
                refine ⟨r₁ :: r' :: rs', rs₂, qMid, hpush', hpop',
                  (SQ.phase1Chain_cons_cons _ _ _ _ _).mpr ⟨hr₁, rfl, q₁, hto, hc₁⟩, hc₂, ?_⟩
                rw [hencList_eq]
                have hpush_eq : encBoolList (((r₁ :: r' :: rs').map (·.pushNTs)).flatten) hpush' =
                    encBoolList r₁.pushNTs hpush₁ ++
                    encBoolList (((r' :: rs').map (·.pushNTs)).flatten) hpush_rest := by
                  dsimp only [encBoolList]
                  change encWord A.card ((r₁.pushNTs ++ ((r' :: rs').map (·.pushNTs)).flatten).pmap
                    (fun a ha => e ⟨a, ha⟩) _) = _
                  rw [List.pmap_append, encWord_append]
                rw [hpush_eq]
                simp [encBoolList, encSym, idxOf, encWord_cons, List.map_append,
                  List.reverse_append, List.append_assoc]
          · cases hto : r₂.toState with
            | none => simp only [hto] at hEq; subst hEq; cases hrin
            | some q' => simp only [hto] at hEq; subst hEq; cases hrin
    · rintro ⟨rs₁, rs₂, qMid, hpush, hpop, hc₁, hc₂, rfl⟩
      refine ⟨?_, ?_⟩
      · induction rs₁ generalizing q with
        | nil => simp at hc₁
        | cons r₁ rs₁ ih =>
          cases rs₁ with
          | nil =>
            rcases (SQ.phase1Chain_singleton _ _ _).mp hc₁ with ⟨hr₁, hfrom, hto⟩
            have hpush₁ := hmem_p1_push r₁ hr₁
            have hpop₁ := hmem_p1_pop r₁ hr₁
            have hmem : (⟨.p1 q, encList r₁.pushNTs hpush₁ ++ [.nonterminal (.p2 qMid)] ++
                (encSym r₁.popNT hpop₁).reverse⟩ :
                ContextFreeRule T (SimNT SQ.U1 SQ.U2)) ∈ (cfgOfStrongQueue SQ).rules := by
              dsimp only [cfgOfStrongQueue, cfgOfStrongQueueRules]
              refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
              simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
              exact ⟨r₁, hr₁, by simp [hto, hfrom, encList, encSym, idxOf, A, e]⟩
            have hstep : (cfgOfStrongQueue SQ).Produces [.nonterminal (.p1 q)]
                (encList r₁.pushNTs hpush₁ ++ [.nonterminal (.p2 qMid)] ++
                  (encSym r₁.popNT hpop₁).reverse) :=
              ⟨_, hmem, ContextFreeRule.Rewrites.input_output⟩
            have hpop₂ : ∀ a ∈ rs₂.map (·.popNT), a ∈ A :=
              fun a ha => hpop a (List.mem_append_right _ ha)
            have hp2 := ((hp2_iff qMid _).mpr ⟨rs₂, hpop₂, hc₂, rfl⟩).1
            have hctx := (hp2.append_left (encList r₁.pushNTs hpush₁)).append_right
              (encSym r₁.popNT hpop₁).reverse
            refine hstep.trans_derives ?_
            rw [hencList_eq] at hctx ⊢
            simpa [encBoolList, encSym, idxOf, encWord_cons, List.map_cons, List.map_nil,
              List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append,
              List.reverse_append, List.append_assoc] using hctx
          | cons r' rs' =>
            rcases (SQ.phase1Chain_cons_cons _ _ _ _ _).mp hc₁ with ⟨hr₁, hfrom, q₁, hto, hc₁'⟩
            have hpush₁ := hmem_p1_push r₁ hr₁
            have hpop₁ := hmem_p1_pop r₁ hr₁
            have hmem : (⟨.p1 q, encList r₁.pushNTs hpush₁ ++ [.nonterminal (.p1 q₁)] ++
                (encSym r₁.popNT hpop₁).reverse⟩ :
                ContextFreeRule T (SimNT SQ.U1 SQ.U2)) ∈ (cfgOfStrongQueue SQ).rules := by
              dsimp only [cfgOfStrongQueue, cfgOfStrongQueueRules]
              refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
              simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
              exact ⟨r₁, hr₁, by simp [hto, hfrom, encList, encSym, idxOf, A, e]⟩
            have hstep : (cfgOfStrongQueue SQ).Produces [.nonterminal (.p1 q)]
                (encList r₁.pushNTs hpush₁ ++ [.nonterminal (.p1 q₁)] ++
                  (encSym r₁.popNT hpop₁).reverse) :=
              ⟨_, hmem, ContextFreeRule.Rewrites.input_output⟩
            have hpush' : ∀ a ∈ ((r' :: rs').map (·.pushNTs)).flatten, a ∈ A :=
              fun a ha => hpush a (by
                change a ∈ r₁.pushNTs ++ ((r' :: rs').map (·.pushNTs)).flatten
                exact List.mem_append_right _ ha)
            have hpop' : ∀ a ∈ (r' :: rs').map (·.popNT) ++ rs₂.map (·.popNT), a ∈ A :=
              fun a ha => hpop a (by
                change a ∈ r₁.popNT :: ((r' :: rs').map (·.popNT) ++ rs₂.map (·.popNT))
                exact List.mem_cons_of_mem _ ha)
            have htail := ih q₁ hpush' hpop' hc₁'
            have hctx := (htail.append_left (encList r₁.pushNTs hpush₁)).append_right
              (encSym r₁.popNT hpop₁).reverse
            refine hstep.trans_derives ?_
            rw [hencList_eq] at hctx ⊢
            have hpush_eq : encBoolList (((r₁ :: r' :: rs').map (·.pushNTs)).flatten) hpush =
                encBoolList r₁.pushNTs hpush₁ ++
                encBoolList (((r' :: rs').map (·.pushNTs)).flatten) hpush' := by
              dsimp only [encBoolList]
              change encWord A.card ((r₁.pushNTs ++ ((r' :: rs').map (·.pushNTs)).flatten).pmap
                (fun a ha => e ⟨a, ha⟩) _) = _
              rw [List.pmap_append, encWord_append]
            rw [hpush_eq]
            simpa [encBoolList, encSym, idxOf, encWord_cons, List.map_append,
              List.reverse_append, List.append_assoc] using hctx
      · rw [weakIdNonW_append, weakIdNonW_append, weakIdNonW_append, hnw_enc, hnw_term, hnw_hash]
        simp only [List.nil_append]
        rw [weakIdNonW_eq_nil_iff]
        intro X hX
        rw [List.mem_reverse] at hX
        rcases List.mem_map.mp hX with ⟨b, -, hb⟩
        exact ⟨Ternary.ofBool b, hb⟩
  -- Combine with the start step from `SimNT.start`.
  constructor
  · rintro ⟨hgen, hnw⟩
    rcases hgen.eq_or_head with heq | ⟨v, hprod, hrest⟩
    · exfalso
      have hinW := (weakIdNonW_eq_nil_iff.mp hnw) .start (by rw [← heq]; simp [cfgOfStrongQueue])
      rcases hinW with ⟨t, ht⟩
      cases ht
    · obtain ⟨rG, hrG, hrin, rfl⟩ := ContextFreeGrammar.produces_nonterminal_iff.mp hprod
      dsimp only [cfgOfStrongQueue, cfgOfStrongQueueRules] at hrG
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at hrG
      rcases hrG with ⟨r₀, hr₀f, rfl⟩ | ⟨_, _, rfl⟩ | ⟨r₂, _, hEq⟩
      · rcases Finset.mem_filter.mp hr₀f with ⟨hr₀, hpop₀, hfrom₀⟩
        obtain ⟨x₁, x₂, hx₁, hx₂, rfl⟩ := hrest.append_split
        have hpush₀ := hmem_p1_push r₀ hr₀
        have hx₁_nw : weakIdNonW W (encList r₀.pushNTs hpush₀) = [] := by
          rw [hencList_eq]; exact hnw_enc _
        have hx₁_eq : x₁ = encList r₀.pushNTs hpush₀ := hder_frozen _ _ hx₁_nw hx₁
        subst hx₁_eq
        have hx₂_nw : weakIdNonW W x₂ = [] := by
          simp only [weakIdNonW_append, List.append_eq_nil_iff] at hnw
          exact hnw.2
        cases hto : r₀.toState with
        | inr qMid =>
          simp only [hto] at hx₂
          obtain ⟨rs₂, hpop₂, hc₂, rfl⟩ := (hp2_iff qMid x₂).mp ⟨hx₂, hx₂_nw⟩
          have hpush' :
              ∀ a ∈ (([r₀] : List (Phase1Rule SQ.NT SQ.U1 SQ.U2)).map (·.pushNTs)).flatten,
              a ∈ A := by
            intro a ha
            simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
              List.append_nil] at ha
            exact hpush₀ a ha
          refine ⟨r₀, [], rs₂, qMid, hpush', by simpa using hpop₂, hpop₀,
            (SQ.phase1Chain_singleton _ _ _).mpr ⟨hr₀, hfrom₀, hto⟩, hc₂, ?_⟩
          rw [hencList_eq]
          simp [encBoolList, List.append_assoc]
        | inl q₁ =>
          simp only [hto] at hx₂
          obtain ⟨rs₁, rs₂, qMid, hpush_rest, hpop_rest, hc₁, hc₂, rfl⟩ :=
            (hp1_iff q₁ x₂).mp ⟨hx₂, hx₂_nw⟩
          cases rs₁ with
          | nil => simp at hc₁
          | cons r' rs' =>
            have hpush' : ∀ a ∈ ((r₀ :: r' :: rs').map (·.pushNTs)).flatten, a ∈ A := by
              intro a ha
              change a ∈ r₀.pushNTs ++ ((r' :: rs').map (·.pushNTs)).flatten at ha
              rcases List.mem_append.mp ha with ha | ha
              · exact hpush₀ a ha
              · exact hpush_rest a ha
            refine ⟨r₀, r' :: rs', rs₂, qMid, hpush', hpop_rest, hpop₀,
              (SQ.phase1Chain_cons_cons _ _ _ _ _).mpr ⟨hr₀, hfrom₀, q₁, hto, hc₁⟩, hc₂, ?_⟩
            rw [hencList_eq]
            have hpush_eq : encBoolList (((r₀ :: r' :: rs').map (·.pushNTs)).flatten) hpush' =
                encBoolList r₀.pushNTs hpush₀ ++
                encBoolList (((r' :: rs').map (·.pushNTs)).flatten) hpush_rest := by
              dsimp only [encBoolList]
              change encWord A.card ((r₀.pushNTs ++ ((r' :: rs').map (·.pushNTs)).flatten).pmap
                (fun a ha => e ⟨a, ha⟩) _) = _
              rw [List.pmap_append, encWord_append]
            rw [hpush_eq]
            simp [List.map_append, List.append_assoc]
      · cases hrin
      · cases hto : r₂.toState with
        | none => simp only [hto] at hEq; subst hEq; cases hrin
        | some q' => simp only [hto] at hEq; subst hEq; cases hrin
  · rintro ⟨r₀, rs₁, rs₂, qMid, hpush, hpop, hpop₀, hc₁, hc₂, rfl⟩
    refine ⟨?_, ?_⟩
    · cases rs₁ with
      | nil =>
        rcases (SQ.phase1Chain_singleton _ _ _).mp hc₁ with ⟨hr₀, hfrom₀, hto₀⟩
        have hpush₀ := hmem_p1_push r₀ hr₀
        have hmem : (⟨.start, encList r₀.pushNTs hpush₀ ++ [.nonterminal (.p2 qMid)]⟩ :
            ContextFreeRule T (SimNT SQ.U1 SQ.U2)) ∈ (cfgOfStrongQueue SQ).rules := by
          dsimp only [cfgOfStrongQueue, cfgOfStrongQueueRules]
          refine Finset.mem_union_left _ ?_
          simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          exact ⟨r₀, Finset.mem_filter.mpr ⟨hr₀, hpop₀, hfrom₀⟩,
            by simp [hto₀, encList, encSym, idxOf, A, e]⟩
        have hstep : (cfgOfStrongQueue SQ).Produces [.nonterminal .start]
            (encList r₀.pushNTs hpush₀ ++ [.nonterminal (.p2 qMid)]) :=
          ⟨_, hmem, ContextFreeRule.Rewrites.input_output⟩
        have hp2 := ((hp2_iff qMid _).mpr ⟨rs₂, by simpa using hpop, hc₂, rfl⟩).1
        refine hstep.trans_derives ?_
        have hctx := hp2.append_left (encList r₀.pushNTs hpush₀)
        rw [hencList_eq] at hctx ⊢
        simpa [encBoolList, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.append_assoc] using hctx
      | cons r' rs' =>
        rcases (SQ.phase1Chain_cons_cons _ _ _ _ _).mp hc₁ with ⟨hr₀, hfrom₀, q₁, hto₀, hc₁'⟩
        have hpush₀ := hmem_p1_push r₀ hr₀
        have hmem : (⟨.start, encList r₀.pushNTs hpush₀ ++ [.nonterminal (.p1 q₁)]⟩ :
            ContextFreeRule T (SimNT SQ.U1 SQ.U2)) ∈ (cfgOfStrongQueue SQ).rules := by
          dsimp only [cfgOfStrongQueue, cfgOfStrongQueueRules]
          refine Finset.mem_union_left _ ?_
          simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          exact ⟨r₀, Finset.mem_filter.mpr ⟨hr₀, hpop₀, hfrom₀⟩,
            by simp [hto₀, encList, encSym, idxOf, A, e]⟩
        have hstep : (cfgOfStrongQueue SQ).Produces [.nonterminal .start]
            (encList r₀.pushNTs hpush₀ ++ [.nonterminal (.p1 q₁)]) :=
          ⟨_, hmem, ContextFreeRule.Rewrites.input_output⟩
        have hpush' : ∀ a ∈ ((r' :: rs').map (·.pushNTs)).flatten, a ∈ A :=
          fun a ha => hpush a (by
            change a ∈ r₀.pushNTs ++ ((r' :: rs').map (·.pushNTs)).flatten
            exact List.mem_append_right _ ha)
        have hp1 := ((hp1_iff q₁ _).mpr ⟨r' :: rs', rs₂, qMid, hpush', hpop, hc₁', hc₂, rfl⟩).1
        refine hstep.trans_derives ?_
        have hctx := hp1.append_left (encList r₀.pushNTs hpush₀)
        rw [hencList_eq] at hctx ⊢
        have hpush_eq : encBoolList (((r₀ :: r' :: rs').map (·.pushNTs)).flatten) hpush =
            encBoolList r₀.pushNTs hpush₀ ++
            encBoolList (((r' :: rs').map (·.pushNTs)).flatten) hpush' := by
          dsimp only [encBoolList]
          change encWord A.card ((r₀.pushNTs ++ ((r' :: rs').map (·.pushNTs)).flatten).pmap
            (fun a ha => e ⟨a, ha⟩) _) = _
          rw [List.pmap_append, encWord_append]
        rw [hpush_eq]
        simpa [List.map_append, List.append_assoc] using hctx
    · rw [weakIdNonW_append, weakIdNonW_append, weakIdNonW_append, hnw_enc, hnw_term, hnw_hash]
      simp only [List.nil_append]
      rw [weakIdNonW_eq_nil_iff]
      intro X hX
      rw [List.mem_reverse] at hX
      rcases List.mem_map.mp hX with ⟨b, -, hb⟩
      exact ⟨Ternary.ofBool b, hb⟩

/-- Claim 3 (`claim:3`, `main.tex:453-463`) for `cfgOfStrongQueue`:
$L(G_Q, \{w\#w^R \mid w \in \{0, 1\}^*\}) = L(Q)$. -/
theorem claim3_finalizedLanguage_eq {T : Type*} (SQ : StrongQueueGrammar T) :
    finalizedLanguage (cfgOfStrongQueue SQ) (Set.range (simWEmbed SQ)) (simCenterPalLang SQ) =
      SQ.toLeftExtended.language := by
  classical
  let W : Set (Symbol T (SimNT SQ.U1 SQ.U2)) := Set.range (simWEmbed SQ)
  let eqW := Equiv.ofInjective (simWEmbed SQ) (simWEmbed SQ).injective
  have hweakId_wSym : ∀ bs : List Ternary,
      weakId W (bs.map fun t => Symbol.nonterminal (T := T) (.wSym t)) = bs.map eqW := by
    intro bs
    induction bs with
    | nil => simp
    | cons t bs ih =>
      have ht : Symbol.nonterminal (T := T) (.wSym t) ∈ W := ⟨t, rfl⟩
      simp only [List.map_cons, weakId_cons_of_mem ht, ih]
      rfl
  have hweakId_term : ∀ ts : List T,
      weakId W (ts.map (Symbol.terminal (N := SimNT SQ.U1 SQ.U2))) = [] := by
    intro ts
    rw [weakId_eq_nil_iff]
    intro s hs ⟨t, ht⟩
    rcases List.mem_map.mp hs with ⟨a, -, rfl⟩
    cases ht
  have hmem_sim : ∀ xs : List Ternary,
      xs.map eqW ∈ simCenterPalLang SQ ↔ xs ∈ centerPalindromeLang := by
    intro xs
    simp only [simCenterPalLang]
    constructor
    · rintro ⟨ys, hys, heq⟩
      have hxy : ys = xs := List.map_injective_iff.mpr eqW.injective heq
      exact hxy ▸ hys
    · intro hx; exact ⟨xs, hx, rfl⟩
  have hweakId_bool : ∀ bs : List Bool,
      weakId W (bs.map fun b =>
        Symbol.nonterminal (T := T) (SimNT.wSym (U1 := SQ.U1) (U2 := SQ.U2)
          (Ternary.ofBool b))) =
        (bs.map Ternary.ofBool).map eqW := by
    intro bs
    have hcomp :
        (bs.map fun b => Symbol.nonterminal (T := T) (SimNT.wSym (U1 := SQ.U1) (U2 := SQ.U2)
          (Ternary.ofBool b))) =
        (bs.map Ternary.ofBool).map fun t =>
          Symbol.nonterminal (T := T) (SimNT.wSym (U1 := SQ.U1) (U2 := SQ.U2) t) := by
      simp [List.map_map, Function.comp_def]
    rw [hcomp, hweakId_wSym]
  have hweakId_bool_rev : ∀ bs : List Bool,
      weakId W ((bs.map fun b =>
        Symbol.nonterminal (T := T) (SimNT.wSym (U1 := SQ.U1) (U2 := SQ.U2)
          (Ternary.ofBool b))).reverse) =
        ((bs.map Ternary.ofBool).reverse).map eqW := by
    intro bs
    rw [← List.map_reverse, hweakId_bool, List.map_reverse]
  have hweakId_hash :
      weakId W ([Symbol.nonterminal (T := T) (SimNT.wSym Ternary.hash)]) =
        ([Ternary.hash]).map eqW := by
    simpa using hweakId_wSym [Ternary.hash]
  have hnt_t : ∀ bs : List Bool,
      weakIdT (bs.map fun b =>
        Symbol.nonterminal (T := T) (SimNT.wSym (U1 := SQ.U1) (U2 := SQ.U2)
          (Ternary.ofBool b))) = [] := by
    intro bs
    induction bs with
    | nil => simp
    | cons _ _ ih => simp [ih]
  ext h
  rw [mem_finalizedLanguage_iff, SQ.claim2_queue_derivation_form]
  constructor
  · rintro ⟨y, hgen, hmemF, hnw, rfl⟩
    obtain ⟨r₀, rs₁, rs₂, qMid, hpush, hpop, hpop₀, hc₁, hc₂, rfl⟩ :=
      (claim1_derivation_form SQ y).mp ⟨hgen, hnw⟩
    let uF := (((r₀ :: rs₁).map Phase1Rule.pushNTs).flatten).pmap
      (fun a ha => (activeSQNT SQ).equivFin ⟨a, ha⟩) hpush
    let vF := (rs₁.map Phase1Rule.popNT ++ rs₂.map Phase2Rule.popNT).pmap
      (fun a ha => (activeSQNT SQ).equivFin ⟨a, ha⟩) hpop
    have hW : weakId W
        ((encWord (activeSQNT SQ).card uF).map
            (fun b => Symbol.nonterminal (T := T) (SimNT.wSym (Ternary.ofBool b))) ++
          (rs₂.map Phase2Rule.pushTerm).flatten.map Symbol.terminal ++
          [Symbol.nonterminal (SimNT.wSym Ternary.hash)] ++
          ((encWord (activeSQNT SQ).card vF).map
            (fun b => Symbol.nonterminal (T := T) (SimNT.wSym (Ternary.ofBool b)))).reverse) =
        ((encWord (activeSQNT SQ).card uF).map Ternary.ofBool ++
          [Ternary.hash] ++
          ((encWord (activeSQNT SQ).card vF).map Ternary.ofBool).reverse).map eqW := by
      simp only [weakId_append, hweakId_term, hweakId_bool, hweakId_hash, hweakId_bool_rev,
        List.append_nil, List.map_append]
    rw [hW, hmem_sim, encWord_centerPalindrome_iff] at hmemF
    have hq_eq : ((r₀ :: rs₁).map Phase1Rule.pushNTs).flatten =
        rs₁.map Phase1Rule.popNT ++ rs₂.map Phase2Rule.popNT := by
      have hmap := congrArg (List.map fun k => ((activeSQNT SQ).equivFin.symm k).1) hmemF
      have hpmap : ∀ (xs : List SQ.NT) (hxs : ∀ a ∈ xs, a ∈ activeSQNT SQ),
          (xs.pmap (fun a ha => (activeSQNT SQ).equivFin ⟨a, ha⟩) hxs).map
            (fun k => ((activeSQNT SQ).equivFin.symm k).1) = xs := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons a xs ih =>
          simp only [List.pmap, List.map_cons, Equiv.symm_apply_apply]
          exact congrArg (a :: ·) (ih (fun b hb => hxs b (List.mem_cons_of_mem _ hb)))
      dsimp only [uF, vF] at hmap
      rw [hpmap, hpmap] at hmap
      exact hmap
    have hT : weakIdT
        ((encWord (activeSQNT SQ).card uF).map
            (fun b => Symbol.nonterminal (T := T) (SimNT.wSym (U1 := SQ.U1) (U2 := SQ.U2)
              (Ternary.ofBool b))) ++
          (rs₂.map Phase2Rule.pushTerm).flatten.map Symbol.terminal ++
          [Symbol.nonterminal (SimNT.wSym Ternary.hash)] ++
          ((encWord (activeSQNT SQ).card vF).map
            (fun b => Symbol.nonterminal (T := T) (SimNT.wSym (U1 := SQ.U1) (U2 := SQ.U2)
              (Ternary.ofBool b)))).reverse) =
        (rs₂.map Phase2Rule.pushTerm).flatten := by
      simp only [weakIdT_append, hnt_t, weakIdT_map_terminal, weakIdT_cons_nonterminal,
        weakIdT_nil, List.nil_append, List.append_nil, ← List.map_reverse]
    rw [hT]
    exact ⟨{
      firstRule := r₀
      restPhase1 := rs₁
      phase2 := rs₂
      midState := qMid
      first_pop := hpop₀
      phase1_chain := hc₁
      phase2_chain := hc₂
      queue_eq := hq_eq
      output_eq := rfl }⟩
  · rintro ⟨run⟩
    have hpush : ∀ a ∈ ((run.firstRule :: run.restPhase1).map Phase1Rule.pushNTs).flatten,
        a ∈ activeSQNT SQ := by
      intro a ha
      rw [List.mem_flatten] at ha
      rcases ha with ⟨zs, hzs, ha⟩
      rcases List.mem_map.mp hzs with ⟨r, hr, rfl⟩
      have hr1 : r ∈ SQ.phase1Rules := by
        have haux : ∀ (rs : List (Phase1Rule SQ.NT SQ.U1 SQ.U2)) (q₀ : SQ.U1),
            SQ.Phase1Chain rs q₀ run.midState → ∀ r ∈ rs, r ∈ SQ.phase1Rules := by
          intro rs
          induction rs with
          | nil => intro _ hc; simp at hc
          | cons r₁ rs' ih =>
            cases rs' with
            | nil =>
              intro q₀ hc x hx
              rcases (SQ.phase1Chain_singleton _ _ _).mp hc with ⟨hr₁, _, _⟩
              simp only [List.mem_singleton] at hx
              exact hx ▸ hr₁
            | cons r₂ rs'' =>
              intro q₀ hc x hx
              rcases (SQ.phase1Chain_cons_cons _ _ _ _ _).mp hc with ⟨hr₁, _, q₁, _, hc'⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hr₁
              · exact ih q₁ hc' x hx'
        exact haux _ SQ.initState run.phase1_chain r hr
      simp only [activeSQNT, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
        List.mem_toFinset]
      exact Or.inr (Or.inl (Or.inr ⟨r, hr1, ha⟩))
    have hpop : ∀ a ∈ run.restPhase1.map Phase1Rule.popNT ++ run.phase2.map Phase2Rule.popNT,
        a ∈ activeSQNT SQ := by
      rw [← run.queue_eq]; exact hpush
    let uF := (((run.firstRule :: run.restPhase1).map Phase1Rule.pushNTs).flatten).pmap
      (fun a ha => (activeSQNT SQ).equivFin ⟨a, ha⟩) hpush
    let vF := (run.restPhase1.map Phase1Rule.popNT ++ run.phase2.map Phase2Rule.popNT).pmap
      (fun a ha => (activeSQNT SQ).equivFin ⟨a, ha⟩) hpop
    let y : List (Symbol T (SimNT SQ.U1 SQ.U2)) :=
      (encWord (activeSQNT SQ).card uF).map
          (fun b => .nonterminal (.wSym (Ternary.ofBool b))) ++
        (run.phase2.map Phase2Rule.pushTerm).flatten.map Symbol.terminal ++
        [.nonterminal (.wSym .hash)] ++
        ((encWord (activeSQNT SQ).card vF).map
          (fun b => .nonterminal (.wSym (Ternary.ofBool b)))).reverse
    obtain ⟨hgen, hnw⟩ := (claim1_derivation_form SQ y).mpr
      ⟨run.firstRule, run.restPhase1, run.phase2, run.midState, hpush, hpop,
        run.first_pop, run.phase1_chain, run.phase2_chain, rfl⟩
    refine ⟨y, hgen, ?_, hnw, ?_⟩
    · have hW : weakId W y =
          ((encWord (activeSQNT SQ).card uF).map Ternary.ofBool ++
            [Ternary.hash] ++
            ((encWord (activeSQNT SQ).card vF).map Ternary.ofBool).reverse).map eqW := by
        simp only [y, weakId_append, hweakId_term, hweakId_bool, hweakId_hash, hweakId_bool_rev,
          List.append_nil, List.map_append]
      rw [hW, hmem_sim, encWord_centerPalindrome_iff]
      dsimp only [uF, vF]
      congr 1
      exact run.queue_eq
    · simp only [y, weakIdT_append, hnt_t, weakIdT_map_terminal, weakIdT_cons_nonterminal,
        weakIdT_nil, List.nil_append, List.append_nil, ← List.map_reverse, run.output_eq]

/-- Lemma 3 (`lemma:3`, `main.tex:340-343`) in propagating form: for every left-extended queue
grammar $Q$, there exists a propagating CFG $G$ and an embedding $\iota : \{0, 1, \#\}
\hookrightarrow V_G$ such that $L(Q) = L(G, \{w\#w^R \mid w \in \{0, 1\}^*\})$. -/
theorem lemma3_leftExtendedQueueGrammar_eq_finalized {T : Type*}
    (Q : LeftExtendedQueueGrammar T) :
    ∃ (g : ContextFreeGrammar T) (ι : Ternary ↪ Symbol T g.NT),
      IsPropagating g ∧
      Q.language = finalizedLanguage g (Set.range ι)
        (Language.map (Equiv.ofInjective ι ι.injective) centerPalindromeLang) := by
  let SQ := toStrongQueueGrammar Q
  refine ⟨cfgOfStrongQueue SQ, simWEmbed SQ, isPropagating_cfgOfStrongQueue SQ, ?_⟩
  rw [← language_toStrongQueueGrammar Q]
  exact (claim3_finalizedLanguage_eq SQ).symm

end Papers.arxiv_2309_08719
