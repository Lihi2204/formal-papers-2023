module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, Jana Lepšová,
   "Dumont-Thomas complement numeration systems for $\mathbb{Z}$", arXiv:2302.14481,
   https://arxiv.org/abs/2302.14481, DOI: https://doi.org/10.5281/zenodo.14340125. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14481.TotalOrder
public import PaperLib.Data.Nat.Zeckendorf

import Mathlib.Tactic.FinCases

/-!
# Fibonacci Analogue of the Two's Complement Numeration System

Formalization of the Fibonacci complement numeration system from Section 9.2
(`main.tex:2310-2337`) of Labbé–Lepšová (`arXiv:2302.14481`), following the Zeckendorf-based
construction of `[LL23]`:

* Shifted Fibonacci numbers `fibNum`, Fibonacci valuation `fibVal`, complement value map `valFc`,
  canonical language `langFc = D(DD)^* \ (D^* 11 D^* ∪ 000 D^* ∪ 101 D^*)`, and fixed-length
  Zeckendorf words `zeckPadWord`.
* Explicit representation map `repFc : ℤ → List (Fin 2)`, proof of bijection `ℤ → langFc`,
  uniqueness `existsUnique_valFc_eq`, and strict monotonicity `repFc_strictMono` with respect to
  `complementLT` (`≺`).

## Main declarations

* `fibNum`, `fibVal`, `valFc`, `langFc`, `zeckPadWord`, `repFc`.
* `valFc_repFc`, `repFc_mem_langFc`, `repFc_valFc_of_mem`, `range_repFc`,
  `existsUnique_valFc_eq`, `repFc_strictMono`.

## Source correspondence

Corresponds to `main.tex` Section 9.2 (L2310–2337):
* Fibonacci numbers `F_i` and value map `val_{Fc}` (L2312–2325): `fibNum`, `fibVal`, `valFc`,
  `valFc_eq_sum`.
* Language `L` and representation map `rep_{Fc}` (L2326–2337, citing `[LL23]`): `langFc`,
  `zeckPadWord`, `repFc`, `existsUnique_valFc_eq`, `range_repFc`, `repFc_strictMono`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_14481

open AutomaticSequence WordMorphism

section FibonacciComplement

private lemma fin2_cases (d : Fin 2) : d = 0 ∨ d = 1 := by
  fin_cases d <;> simp

/-- Shifted Fibonacci sequence `F_i = Nat.fib (i + 2)` (`F_0 = 1, F_1 = 2`). -/
def fibNum (i : ℕ) : ℕ := Nat.fib (i + 2)

theorem fibNum_def (i : ℕ) : fibNum i = Nat.fib (i + 2) := by rw [fibNum]

@[simp, grind =]
theorem fibNum_zero : fibNum 0 = 1 := by rw [fibNum_def]; rfl

@[simp, grind =]
theorem fibNum_one : fibNum 1 = 2 := by rw [fibNum_def]; rfl

/-- Fibonacci recurrence `F_{i+2} = F_i + F_{i+1}`. -/
theorem fibNum_add_two (i : ℕ) : fibNum (i + 2) = fibNum i + fibNum (i + 1) := by
  rw [fibNum_def, fibNum_def, fibNum_def]
  exact Nat.fib_add_two

/-- MSD-first Fibonacci valuation `∑_{i=0}^{k-1} w_i F_i` of a binary word `w = w_{k-1}⋯w_0`. -/
def fibVal (w : List (Fin 2)) : ℕ :=
  ∑ i : Fin w.length, (w[w.length - 1 - i.1]'(by omega)).1 * fibNum i.1

theorem fibVal_def (w : List (Fin 2)) :
    fibVal w = ∑ i : Fin w.length, (w[w.length - 1 - i.1]'(by omega)).1 * fibNum i.1 := by
  rw [fibVal]

@[simp, grind =]
theorem fibVal_nil : fibVal [] = 0 := by simp [fibVal_def]

/-- Cons equation for `fibVal`. -/
theorem fibVal_cons (d : Fin 2) (v : List (Fin 2)) :
    fibVal (d :: v) = d.1 * fibNum v.length + fibVal v := by
  rw [fibVal_def, fibVal_def]
  have hsum : (∑ i : Fin (d :: v).length,
      ((d :: v)[(d :: v).length - 1 - i.1]'(by omega)).1 * fibNum i.1) =
      ∑ i : Fin (v.length + 1),
        ((d :: v)[v.length + 1 - 1 - i.1]'(by rw [List.length_cons]; omega)).1 * fibNum i.1 := by
    refine Fintype.sum_equiv (finCongr List.length_cons)
      (fun i : Fin (d :: v).length ↦
        ((d :: v)[(d :: v).length - 1 - i.1]'(by omega)).1 * fibNum i.1)
      (fun i : Fin (v.length + 1) ↦
        ((d :: v)[v.length + 1 - 1 - i.1]'(by rw [List.length_cons]; omega)).1 * fibNum i.1)
      fun i ↦ ?_
    simp
  rw [hsum, Fin.sum_univ_castSucc, add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.1 < v.length := i.isLt
    have hget : (d :: v)[v.length + 1 - 1 - i.castSucc.1]'(by rw [List.length_cons]; omega) =
        v[v.length - 1 - i.1] := by
      have hidx : v.length + 1 - 1 - i.castSucc.1 = (v.length - 1 - i.1) + 1 := by simp; omega
      simp only [hidx, List.getElem_cons_succ]
    rw [hget, Fin.val_castSucc]

@[simp, grind =]
theorem fibVal_zero_cons (v : List (Fin 2)) : fibVal (0 :: v) = fibVal v := by
  rw [fibVal_cons]; simp

@[simp, grind =]
theorem fibVal_one_cons (v : List (Fin 2)) : fibVal (1 :: v) = fibNum v.length + fibVal v := by
  rw [fibVal_cons]; simp

/-- The Fibonacci complement value map `val_{Fc}(w) = ∑_{i=0}^{k-1} w_i F_i - w_{k-1} F_k`,
with `valFc [] = 0`. -/
def valFc : List (Fin 2) → ℤ
  | [] => 0
  | w@(d :: _) => (fibVal w : ℤ) - (d.1 : ℤ) * (fibNum w.length : ℤ)

theorem valFc_def (w : List (Fin 2)) :
    valFc w = match w with
      | [] => 0
      | d :: _ => (fibVal w : ℤ) - (d.1 : ℤ) * (fibNum w.length : ℤ) := by
  cases w <;> rfl

@[simp, grind =]
theorem valFc_nil : valFc [] = 0 := by rw [valFc_def]

@[simp, grind =]
theorem valFc_zero_cons (v : List (Fin 2)) : valFc (0 :: v) = (fibVal v : ℤ) := by
  rw [valFc_def]; simp

@[simp, grind =]
theorem valFc_one_cons (v : List (Fin 2)) :
    valFc (1 :: v) = (fibVal v : ℤ) - (Nat.fib (v.length + 1) : ℤ) := by
  rw [valFc_def]
  dsimp only
  rw [fibVal_one_cons, List.length_cons, fibNum_def, fibNum_def]
  simp only [Fin.val_one, Nat.cast_one, one_mul]
  have hstep : Nat.fib (v.length + 1 + 2) =
      Nat.fib (v.length + 1) + Nat.fib (v.length + 2) := Nat.fib_add_two
  omega

/-- Value of `1 :: 0 :: 0 :: u` under `valFc`: `fibVal u - Nat.fib (u.length + 3)`. -/
theorem valFc_one_zero_zero_cons (u : List (Fin 2)) :
    valFc (1 :: 0 :: 0 :: u) = (fibVal u : ℤ) - (Nat.fib (u.length + 3) : ℤ) := by
  simp [List.length_cons]

/-- Explicit summation formula for `valFc` on nonempty binary words. -/
theorem valFc_eq_sum {w : List (Fin 2)} (hw : w ≠ []) :
    valFc w =
      (∑ i : Fin w.length, (w[w.length - 1 - i.1].1 : ℤ) * (fibNum i.1 : ℤ)) -
        ((w[0]'(List.length_pos_of_ne_nil hw)).1 : ℤ) * (fibNum w.length : ℤ) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons d v =>
    rw [valFc_def, fibVal_def]
    simp

/-- The Fibonacci complement language `D(DD)^* \ (D^* 11 D^* ∪ 000 D^* ∪ 101 D^*)`. -/
def langFc : Set (List (Fin 2)) :=
  { w : List (Fin 2) |
    Odd w.length ∧ ¬ ([1, 1] <:+: w) ∧ ¬ ([0, 0, 0] <+: w) ∧ ¬ ([1, 0, 1] <+: w) }

theorem langFc_def :
    langFc = { w : List (Fin 2) |
      Odd w.length ∧ ¬ ([1, 1] <:+: w) ∧ ¬ ([0, 0, 0] <+: w) ∧ ¬ ([1, 0, 1] <+: w) } := by
  rw [langFc]

theorem mem_langFc_iff {w : List (Fin 2)} :
    w ∈ langFc ↔
      Odd w.length ∧ ¬ ([1, 1] <:+: w) ∧ ¬ ([0, 0, 0] <+: w) ∧ ¬ ([1, 0, 1] <+: w) := by
  rw [langFc_def]; exact Iff.rfl

private lemma no_adj_one_zero_cons {v : List (Fin 2)} :
    ¬ ([1, 1] <:+: (0 :: v)) ↔ ¬ ([1, 1] <:+: v) := by
  constructor
  · intro h ⟨s, t, hst⟩
    exact h ⟨0 :: s, t, by simp [hst]⟩
  · intro h ⟨s, t, hst⟩
    cases s with
    | nil => simp at hst
    | cons x s' =>
      simp only [List.cons_append, List.cons.injEq] at hst
      exact h ⟨s', t, hst.2⟩

private lemma no_adj_one_one_cons {v : List (Fin 2)} :
    ¬ ([1, 1] <:+: (1 :: v)) ↔ ¬ ([1] <+: v) ∧ ¬ ([1, 1] <:+: v) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht⟩
      exact h ⟨[], t, by simp [ht]⟩
    · rintro ⟨s, t, hst⟩
      exact h ⟨1 :: s, t, by simp [hst]⟩
  · rintro ⟨hp, hi⟩ ⟨s, t, hst⟩
    cases s with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at hst
      exact hp ⟨t, hst⟩
    | cons x s' =>
      simp only [List.cons_append, List.cons.injEq] at hst
      exact hi ⟨s', t, hst.2⟩

private lemma no_adj_one_iff (w : List (Fin 2)) :
    ¬ ([1, 1] <:+: w) ↔ ∀ j : ℕ, (hj : j + 1 < w.length) → ¬ (w[j] = 1 ∧ w[j + 1] = 1) := by
  induction w with
  | nil => simp
  | cons d v ih =>
    rcases fin2_cases d with rfl | rfl
    · rw [no_adj_one_zero_cons, ih]
      constructor
      · intro h j hj ⟨hj0, hj1⟩
        cases j with
        | zero => simp at hj0
        | succ k => exact h k (by simpa using hj) ⟨hj0, hj1⟩
      · intro h k hk ⟨hk0, hk1⟩
        exact h (k + 1) (by simpa using hk) ⟨hk0, hk1⟩
    · rw [no_adj_one_one_cons, ih]
      constructor
      · rintro ⟨hp, hi⟩ j hj ⟨hj0, hj1⟩
        cases j with
        | zero =>
          rcases v with _ | ⟨d', v'⟩
          · simp at hj
          · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hj1
            subst hj1
            exact hp ⟨v', rfl⟩
        | succ k => exact hi k (by simpa using hj) ⟨hj0, hj1⟩
      · intro h
        refine ⟨?_, fun k hk ⟨hk0, hk1⟩ ↦ h (k + 1) (by simpa using hk) ⟨hk0, hk1⟩⟩
        rintro ⟨t, rfl⟩
        exact h 0 (by simp) ⟨rfl, rfl⟩

private def zeckIndices : List (Fin 2) → List ℕ
  | [] => []
  | d :: v => if d = 1 then (v.length + 2) :: zeckIndices v else zeckIndices v

private lemma sum_map_fib_zeckIndices (w : List (Fin 2)) :
    ((zeckIndices w).map Nat.fib).sum = fibVal w := by
  induction w with
  | nil => simp [zeckIndices]
  | cons d v ih =>
    rcases fin2_cases d with rfl | rfl
    · simp [zeckIndices, ih]
    · simp [zeckIndices, ih, fibNum_def]

private lemma mem_zeckIndices_bounds {w : List (Fin 2)} {a : ℕ} (ha : a ∈ zeckIndices w) :
    2 ≤ a ∧ a < w.length + 2 := by
  induction w with
  | nil => simp [zeckIndices] at ha
  | cons d v ih =>
    rcases fin2_cases d with rfl | rfl
    · have hne : (0 : Fin 2) ≠ 1 := by decide
      simp only [zeckIndices, hne, ↓reduceIte] at ha
      have h := ih ha
      simp only [List.length_cons]
      omega
    · simp only [zeckIndices, ↓reduceIte, List.mem_cons] at ha
      rcases ha with rfl | ha'
      · simp
      · have h := ih ha'
        simp only [List.length_cons]
        omega

private lemma isZeckendorfRep_zeckIndices {w : List (Fin 2)} (hw : ¬ ([1, 1] <:+: w)) :
    (zeckIndices w).IsZeckendorfRep := by
  induction w with
  | nil => simp [zeckIndices]
  | cons d v ih =>
    rcases fin2_cases d with rfl | rfl
    · have hne : (0 : Fin 2) ≠ 1 := by decide
      simp only [zeckIndices, hne, ↓reduceIte]
      exact ih (no_adj_one_zero_cons.mp hw)
    · rw [no_adj_one_one_cons] at hw
      simp only [zeckIndices, ↓reduceIte, List.isZeckendorfRep_cons_iff]
      refine ⟨by omega, fun b hb ↦ ?_, ih hw.2⟩
      cases v with
      | nil => simp [zeckIndices] at hb
      | cons d' v' =>
        rcases fin2_cases d' with rfl | rfl
        · have hne : (0 : Fin 2) ≠ 1 := by decide
          simp only [zeckIndices, hne, ↓reduceIte] at hb
          have hb_bd := mem_zeckIndices_bounds (List.mem_of_mem_head? hb)
          simp only [List.length_cons]
          omega
        · exact absurd ⟨v', rfl⟩ hw.1

private lemma fibVal_lt_fib_of_no_adj_one {w : List (Fin 2)} (hw : ¬ ([1, 1] <:+: w)) :
    fibVal w < Nat.fib (w.length + 2) := by
  rw [← sum_map_fib_zeckIndices]
  refine (isZeckendorfRep_zeckIndices hw).sum_fib_lt fun a ha ↦ ?_
  cases h : zeckIndices w with
  | nil =>
    rw [h, List.nil_append, List.head?_singleton, Option.mem_some_iff] at ha
    subst ha
    omega
  | cons x t =>
    rw [h, List.cons_append, List.head?_cons, Option.mem_some_iff] at ha
    subst ha
    exact (mem_zeckIndices_bounds (h ▸ List.mem_cons_self)).2

private lemma eq_or_lt_fibVal_of_length_eq :
    ∀ {u v : List (Fin 2)}, u.length = v.length → ¬ ([1, 1] <:+: u) → ¬ ([1, 1] <:+: v) →
      (u = v ∧ fibVal u = fibVal v) ∨
      (List.Lex (· < ·) u v ∧ fibVal u < fibVal v) ∨
      (List.Lex (· < ·) v u ∧ fibVal v < fibVal u)
  | [], [], _, _, _ => Or.inl ⟨rfl, rfl⟩
  | a :: u, b :: v, hlen, hu, hv => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl
    · have hu' := no_adj_one_zero_cons.mp hu
      have hv' := no_adj_one_zero_cons.mp hv
      rcases eq_or_lt_fibVal_of_length_eq hlen hu' hv' with ⟨rfl, _⟩ | ⟨hl, hlt⟩ | ⟨hl, hlt⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨List.Lex.cons hl, by simpa using hlt⟩)
      · exact Or.inr (Or.inr ⟨List.Lex.cons hl, by simpa using hlt⟩)
    · have hu' := no_adj_one_zero_cons.mp hu
      have hlt : fibVal u < Nat.fib (u.length + 2) := fibVal_lt_fib_of_no_adj_one hu'
      rw [hlen] at hlt
      right; left
      refine ⟨List.Lex.rel (by decide), ?_⟩
      simp only [fibVal_zero_cons, fibVal_one_cons, fibNum_def]
      omega
    · have hv' := no_adj_one_zero_cons.mp hv
      have hlt : fibVal v < Nat.fib (v.length + 2) := fibVal_lt_fib_of_no_adj_one hv'
      rw [← hlen] at hlt
      right; right
      refine ⟨List.Lex.rel (by decide), ?_⟩
      simp only [fibVal_zero_cons, fibVal_one_cons, fibNum_def]
      omega
    · have hu' := (no_adj_one_one_cons.mp hu).2
      have hv' := (no_adj_one_one_cons.mp hv).2
      rcases eq_or_lt_fibVal_of_length_eq hlen hu' hv' with ⟨rfl, _⟩ | ⟨hl, hlt⟩ | ⟨hl, hlt⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨List.Lex.cons hl, by simp [hlen, hlt]⟩)
      · exact Or.inr (Or.inr ⟨List.Lex.cons hl, by simp [hlen, hlt]⟩)

private lemma eq_of_length_eq_fibVal_eq {u v : List (Fin 2)} (hlen : u.length = v.length)
    (hu : ¬ ([1, 1] <:+: u)) (hv : ¬ ([1, 1] <:+: v)) (hval : fibVal u = fibVal v) :
    u = v := by
  rcases eq_or_lt_fibVal_of_length_eq hlen hu hv with ⟨h, _⟩ | ⟨_, hlt⟩ | ⟨_, hlt⟩
  · exact h
  · omega
  · omega

private lemma lex_of_length_eq_fibVal_lt {u v : List (Fin 2)} (hlen : u.length = v.length)
    (hu : ¬ ([1, 1] <:+: u)) (hv : ¬ ([1, 1] <:+: v)) (hval : fibVal u < fibVal v) :
    List.Lex (· < ·) u v := by
  rcases eq_or_lt_fibVal_of_length_eq hlen hu hv with ⟨_, heq⟩ | ⟨hlex, _⟩ | ⟨_, hlt⟩
  · omega
  · exact hlex
  · omega

namespace Nat

/-- The `i`-th Zeckendorf binary digit of `n`: `1` if `i ∈ n.zeckendorf` and `0` otherwise. -/
def zeckendorfDigit (n i : ℕ) : ℕ :=
  if i ∈ _root_.Nat.zeckendorf n then 1 else 0

/-- Every Zeckendorf binary digit is strictly less than `2`. -/
theorem zeckendorfDigit_lt_two (n i : ℕ) : zeckendorfDigit n i < 2 := by
  unfold zeckendorfDigit
  split_ifs <;> omega

private lemma zeckendorfDigit_eq_zero_or_one (n i : ℕ) :
    zeckendorfDigit n i = 0 ∨ zeckendorfDigit n i = 1 := by
  unfold zeckendorfDigit
  split_ifs <;> simp

private lemma zeckendorfDigit_eq_zero_of_lt_two {n i : ℕ} (hi : i < 2) :
    zeckendorfDigit n i = 0 := by
  unfold zeckendorfDigit
  refine ite_eq_right fun hmem ↦ ?_
  have h2 := (_root_.Nat.isZeckendorfRep_zeckendorf n).two_le_of_mem hmem
  omega

private lemma zeckendorfDigit_add_add_one_le_one (n i : ℕ) :
    zeckendorfDigit n i + zeckendorfDigit n (i + 1) ≤ 1 := by
  unfold zeckendorfDigit
  split_ifs with h1 h2
  · exfalso
    have hpair := (_root_.Nat.isZeckendorfRep_zeckendorf n).pairwise_add_two_le
    rw [List.mem_iff_getElem] at h1 h2
    obtain ⟨a, ha, hae⟩ := h1
    obtain ⟨b, hb, hbe⟩ := h2
    rcases lt_trichotomy a b with hab | rfl | hab
    · have := List.pairwise_iff_getElem.mp hpair a b ha hb hab
      omega
    · omega
    · have := List.pairwise_iff_getElem.mp hpair b a hb ha hab
      omega
  · omega
  · omega
  · omega

private lemma sum_zeckendorfDigit_mul_fib_of_lt_fib {n k : ℕ} (hn : n < _root_.Nat.fib k) :
    ∑ i ∈ Finset.range k, zeckendorfDigit n i * _root_.Nat.fib i = n := by
  have hsub : (_root_.Nat.zeckendorf n).toFinset ⊆ Finset.range k := by
    intro i hi
    rw [List.mem_toFinset] at hi
    rw [Finset.mem_range]
    have hle : _root_.Nat.fib i ≤ n := by
      calc _root_.Nat.fib i
          ≤ ((_root_.Nat.zeckendorf n).map _root_.Nat.fib).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hi)
        _ = n := _root_.Nat.sum_zeckendorf_fib n
    by_contra hge
    have hfib_le : _root_.Nat.fib k ≤ _root_.Nat.fib i := _root_.Nat.fib_mono (by omega)
    omega
  have hsum : ∑ i ∈ Finset.range k, zeckendorfDigit n i * _root_.Nat.fib i =
      ∑ i ∈ (_root_.Nat.zeckendorf n).toFinset, _root_.Nat.fib i := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [List.mem_toFinset] at hi
      simp [zeckendorfDigit, hi]
    · intro i _ hi
      rw [List.mem_toFinset] at hi
      simp [zeckendorfDigit, hi]
  rw [hsum, List.sum_toFinset _ (_root_.Nat.isZeckendorfRep_zeckendorf n).nodup,
    _root_.Nat.sum_zeckendorf_fib]

end Nat

/-- Fixed-length `len` MSD-first Zeckendorf binary word for `n`, using `Nat.zeckendorfDigit`. -/
def zeckPadWord (len n : ℕ) : List (Fin 2) :=
  List.ofFn fun j : Fin len ↦
    ⟨Nat.zeckendorfDigit n (len - 1 - j.1 + 2), Nat.zeckendorfDigit_lt_two n _⟩

theorem zeckPadWord_def (len n : ℕ) :
    zeckPadWord len n =
      List.ofFn fun j : Fin len ↦
        ⟨Nat.zeckendorfDigit n (len - 1 - j.1 + 2), Nat.zeckendorfDigit_lt_two n _⟩ := by
  rw [zeckPadWord]

@[simp, grind =]
theorem length_zeckPadWord (len n : ℕ) : (zeckPadWord len n).length = len := by
  rw [zeckPadWord_def, List.length_ofFn]

/-- `zeckPadWord len n` never contains two consecutive `1`s. -/
theorem no_adj_one_zeckPadWord (len n : ℕ) : ¬ ([1, 1] <:+: zeckPadWord len n) := by
  rw [no_adj_one_iff]
  intro j hj ⟨hj0, hj1⟩
  rw [length_zeckPadWord] at hj
  simp only [zeckPadWord_def, List.getElem_ofFn, Fin.ext_iff, Fin.val_one] at hj0 hj1
  have hgap := Nat.zeckendorfDigit_add_add_one_le_one n (len - 1 - (j + 1) + 2)
  have hid : len - 1 - (j + 1) + 2 + 1 = len - 1 - j + 2 := by omega
  rw [hid] at hgap
  omega

private lemma getElem_zeckPadWord (len n j : ℕ) (hj : j < (zeckPadWord len n).length) :
    ((zeckPadWord len n)[j]'hj).1 = Nat.zeckendorfDigit n (len - 1 - j + 2) := by
  simp [zeckPadWord_def]

/-- Fibonacci valuation of `zeckPadWord len n` equals `n` whenever `n < Nat.fib (len + 2)`. -/
@[simp]
theorem fibVal_zeckPadWord {len n : ℕ} (hn : n < Nat.fib (len + 2)) :
    fibVal (zeckPadWord len n) = n := by
  rw [fibVal_def]
  have hterm : ∀ i : Fin (zeckPadWord len n).length,
      ((zeckPadWord len n)[(zeckPadWord len n).length - 1 - i.1]'(by omega)).1 * fibNum i.1 =
        Nat.zeckendorfDigit n (i.1 + 2) * Nat.fib (i.1 + 2) := by
    intro i
    have hlen : (zeckPadWord len n).length = len := length_zeckPadWord len n
    have hi : i.1 < len := Nat.lt_of_lt_of_eq i.isLt hlen
    rw [getElem_zeckPadWord, fibNum_def]
    have hidx : len - 1 - ((zeckPadWord len n).length - 1 - i.1) + 2 = i.1 + 2 := by
      have hlen_sub : (zeckPadWord len n).length - 1 - i.1 = len - 1 - i.1 :=
        congrArg (· - 1 - i.1) hlen
      rw [hlen_sub]
      omega
    rw [hidx]
  simp_rw [hterm]
  have hsum_eq : (∑ i : Fin (zeckPadWord len n).length,
      Nat.zeckendorfDigit n (i.1 + 2) * Nat.fib (i.1 + 2)) =
      ∑ i ∈ Finset.range len, Nat.zeckendorfDigit n (i + 2) * Nat.fib (i + 2) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv (finCongr (length_zeckPadWord len n)) _ _ fun _ ↦ rfl
  rw [hsum_eq]
  have h2 : ∑ i ∈ Finset.range (len + 2), Nat.zeckendorfDigit n i * Nat.fib i =
      ∑ i ∈ Finset.range len, Nat.zeckendorfDigit n (i + 2) * Nat.fib (i + 2) := by
    rw [show len + 2 = 2 + len by omega, Finset.sum_range_add]
    have h0 : Nat.zeckendorfDigit n 0 = 0 := Nat.zeckendorfDigit_eq_zero_of_lt_two (by decide)
    have h1 : Nat.zeckendorfDigit n 1 = 0 := Nat.zeckendorfDigit_eq_zero_of_lt_two (by decide)
    simp [Finset.sum_range_succ, h0, h1, Nat.add_comm 2]
  rw [← h2, Nat.sum_zeckendorfDigit_mul_fib_of_lt_fib hn]

private lemma isZeckendorfRep_of_pairwise_gap :
    ∀ {l : List ℕ}, l.Pairwise (fun a b ↦ b + 2 ≤ a) → (∀ a ∈ l, 2 ≤ a) → l.IsZeckendorfRep
  | [], _, _ => by simp
  | a :: l, hpair, hge => by
    rw [List.pairwise_cons] at hpair
    rw [List.isZeckendorfRep_cons_iff]
    refine ⟨hge a List.mem_cons_self, fun b hb ↦ hpair.1 b (List.mem_of_mem_head? hb),
      isZeckendorfRep_of_pairwise_gap hpair.2 fun c hc ↦ hge c (List.mem_cons_of_mem a hc)⟩

private lemma zeckPadWord_not_prefix_zero_zero {m n : ℕ} (hm : 1 ≤ m)
    (hlo : Nat.fib (2 * m) ≤ n) (hhi : n < Nat.fib (2 * m + 2)) :
    ¬ ([0, 0] <+: zeckPadWord (2 * m) n) := by
  rintro ⟨t, ht⟩
  have h0 : (zeckPadWord (2 * m) n)[0]'(by rw [length_zeckPadWord]; omega) = 0 := by
    have h := congrArg (·[0]?) ht.symm
    rw [List.getElem?_eq_getElem (by rw [length_zeckPadWord]; omega)] at h
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at h
    exact h
  have h1 : (zeckPadWord (2 * m) n)[1]'(by rw [length_zeckPadWord]; omega) = 0 := by
    have h := congrArg (·[1]?) ht.symm
    rw [List.getElem?_eq_getElem (by rw [length_zeckPadWord]; omega)] at h
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h
    exact h
  simp only [zeckPadWord_def, List.getElem_ofFn, Fin.ext_iff, Fin.val_zero] at h0 h1
  have h2m1 : 2 * m - 1 - 0 + 2 = 2 * m + 1 := by omega
  have h2m : 2 * m - 1 - 1 + 2 = 2 * m := by omega
  rw [h2m1] at h0
  rw [h2m] at h1
  have hlt : n < Nat.fib (2 * m) := by
    have hrec := Nat.sum_zeckendorfDigit_mul_fib_of_lt_fib hhi
    have hsplit : ∑ i ∈ Finset.range (2 * m + 2), Nat.zeckendorfDigit n i * Nat.fib i =
        ∑ i ∈ Finset.range (2 * m), Nat.zeckendorfDigit n i * Nat.fib i := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, h0, h1]
      simp
    let l := ((List.range (2 * m)).filter (fun i ↦ Nat.zeckendorfDigit n i == 1)).reverse
    have h_eq : (l.map Nat.fib).sum = n := by
      rw [← hrec, hsplit]
      have hnodup : l.Nodup := List.nodup_reverse.mpr (List.nodup_range.filter _)
      have hto : l.toFinset =
          (Finset.range (2 * m)).filter (fun i ↦ Nat.zeckendorfDigit n i = 1) := by
        ext i; simp [l, List.mem_toFinset]
      rw [← List.sum_toFinset _ hnodup, hto, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases Nat.zeckendorfDigit_eq_zero_or_one n i with hc | hc <;> simp [hc]
    have hl_rep : l.IsZeckendorfRep := by
      refine isZeckendorfRep_of_pairwise_gap ?_ fun a ha ↦ ?_
      · have hlt_r : ((List.range (2 * m)).filter
            (fun i ↦ Nat.zeckendorfDigit n i == 1)).Pairwise (· < ·) :=
          List.pairwise_lt_range.filter _
        have hgt_r : l.Pairwise (· > ·) := List.pairwise_reverse.mpr hlt_r
        refine hgt_r.imp_of_mem fun {a b} ha hb hab ↦ ?_
        simp only [l, List.mem_reverse, List.mem_filter, List.mem_range, beq_iff_eq] at ha hb
        have hne : a ≠ b + 1 := by
          rintro rfl
          have := Nat.zeckendorfDigit_add_add_one_le_one n b
          omega
        omega
      · simp only [l, List.mem_reverse, List.mem_filter, List.mem_range, beq_iff_eq] at ha
        by_contra hlt2
        have := Nat.zeckendorfDigit_eq_zero_of_lt_two (n := n) (i := a) (by omega)
        omega
    rw [← h_eq]
    refine hl_rep.sum_fib_lt fun a ha ↦ ?_
    cases hl : l with
    | nil =>
      rw [hl, List.nil_append, List.head?_singleton, Option.mem_some_iff] at ha
      subst ha
      omega
    | cons x _ =>
      rw [hl, List.cons_append, List.head?_cons, Option.mem_some_iff] at ha
      subst ha
      have hx : x ∈ l := hl ▸ List.mem_cons_self
      simp only [l, List.mem_reverse, List.mem_filter, List.mem_range] at hx
      exact hx.1
  omega

private lemma mem_langFc_cases_aux {w : List (Fin 2)} :
    w ∈ langFc ↔
      w = [0] ∨ w = [1] ∨
        (∃ (m : ℕ) (v : List (Fin 2)), 1 ≤ m ∧ v.length = 2 * m ∧ ¬ ([1, 1] <:+: v) ∧
          ¬ ([0, 0] <+: v) ∧ w = 0 :: v) ∨
        (∃ (m : ℕ) (u : List (Fin 2)), 1 ≤ m ∧ u.length = 2 * m - 2 ∧ ¬ ([1, 1] <:+: u) ∧
          w = 1 :: 0 :: 0 :: u) := by
  rw [mem_langFc_iff]
  constructor
  · rintro ⟨hodd, h11, h000, h101⟩
    rcases w with _ | ⟨d₀, v⟩
    · simp at hodd
    · rcases v with _ | ⟨d₁, v₁⟩
      · rcases fin2_cases d₀ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rcases v₁ with _ | ⟨d₂, u⟩
        · exact absurd (by simpa using hodd : Odd 2) (by decide)
        · have hv_even : Even (d₁ :: d₂ :: u).length :=
            Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp (by simpa using hodd))
          obtain ⟨m, hm⟩ := hv_even
          have hm1 : 1 ≤ m := by simp only [List.length_cons] at hm; omega
          rcases fin2_cases d₀ with rfl | rfl
          · refine Or.inr (Or.inr (Or.inl ⟨m, d₁ :: d₂ :: u, hm1, by omega,
              no_adj_one_zero_cons.mp h11, ?_, rfl⟩))
            rintro ⟨t, ht⟩
            exact h000 ⟨t, by simp [ht]⟩
          · have hv1_no : ¬ ([1, 1] <:+: d₁ :: d₂ :: u) := (no_adj_one_one_cons.mp h11).2
            rcases fin2_cases d₁ with rfl | rfl
            · rcases fin2_cases d₂ with rfl | rfl
              · refine Or.inr (Or.inr (Or.inr ⟨m, u, hm1,
                  by simp only [List.length_cons] at hm; omega,
                  no_adj_one_zero_cons.mp (no_adj_one_zero_cons.mp hv1_no), rfl⟩))
              · exact absurd ⟨u, rfl⟩ h101
            · exact absurd ⟨d₂ :: u, rfl⟩ (no_adj_one_one_cons.mp h11).1
  · rintro (rfl | rfl | ⟨m, v, hm1, hvlen, hv11, hv00, rfl⟩ |
      ⟨m, u, hm1, hulen, hu11, rfl⟩)
    · refine ⟨by decide, ?_, ?_, ?_⟩
      · rw [no_adj_one_iff]; intro j hj; simp at hj
      · intro h; have := h.length_le; simp at this
      · intro h; have := h.length_le; simp at this
    · refine ⟨by decide, ?_, ?_, ?_⟩
      · rw [no_adj_one_iff]; intro j hj; simp at hj
      · intro h; have := h.length_le; simp at this
      · intro h; have := h.length_le; simp at this
    · refine ⟨⟨m, by simp [hvlen]⟩, no_adj_one_zero_cons.mpr hv11, ?_, ?_⟩
      · rintro ⟨t, ht⟩; exact hv00 ⟨t, by simpa using ht⟩
      · rintro ⟨t, ht⟩; cases ht
    · refine ⟨⟨m, by simp only [List.length_cons]; omega⟩, ?_, ?_, ?_⟩
      · rw [no_adj_one_one_cons]
        refine ⟨(by rintro ⟨t, ht⟩; cases ht),
          no_adj_one_zero_cons.mpr (no_adj_one_zero_cons.mpr hu11)⟩
      · rintro ⟨t, ht⟩; cases ht
      · rintro ⟨t, ht⟩; cases ht

private lemma fib_two_mul_bounds {k : ℕ} (hk : 1 ≤ k) :
    let m := Nat.greatestFib k / 2
    1 ≤ m ∧ Nat.fib (2 * m) ≤ k ∧ k < Nat.fib (2 * m + 2) := by
  intro m
  have hg2 : 2 ≤ Nat.greatestFib k := Nat.le_greatestFib.mpr (by simpa using hk)
  have hm1 : 1 ≤ m := by omega
  have hlo : Nat.fib (Nat.greatestFib k) ≤ k := Nat.fib_greatestFib_le k
  have hhi : k < Nat.fib (Nat.greatestFib k + 1) := Nat.lt_fib_greatestFib_add_one k
  have h2m : 2 * m ≤ Nat.greatestFib k := by omega
  have h2m2 : Nat.greatestFib k + 1 ≤ 2 * m + 2 := by omega
  exact ⟨hm1, (Nat.fib_mono h2m).trans hlo, hhi.trans_le (Nat.fib_mono h2m2)⟩

private lemma fib_two_mul_bounds_unique {k m : ℕ} (hlo : Nat.fib (2 * m) ≤ k)
    (hhi : k < Nat.fib (2 * m + 2)) : Nat.greatestFib k / 2 = m := by
  have hg_lo : 2 * m ≤ Nat.greatestFib k := Nat.le_greatestFib.mpr hlo
  have hg_hi : Nat.greatestFib k < 2 * m + 2 := Nat.greatestFib_lt.mpr hhi
  omega

private lemma fib_neg_bounds {n : ℤ} (hn : n ≤ -2) :
    let m := (Nat.greatestFib (-n - 1).toNat - 1) / 2 + 1
    1 ≤ m ∧ (Nat.fib (2 * m - 1) : ℤ) + 1 ≤ -n ∧ -n ≤ (Nat.fib (2 * m + 1) : ℤ) ∧
      (n + (Nat.fib (2 * m + 1) : ℤ)).toNat < Nat.fib (2 * m) ∧
      ((n + (Nat.fib (2 * m + 1) : ℤ)).toNat : ℤ) = n + (Nat.fib (2 * m + 1) : ℤ) := by
  set k := (-n - 1).toNat
  set m := (Nat.greatestFib k - 1) / 2 + 1
  have hm1 : 1 ≤ m := by omega
  have hk : 1 ≤ k := by omega
  have hg2 : 2 ≤ Nat.greatestFib k := Nat.le_greatestFib.mpr (by simpa using hk)
  have hlo : Nat.fib (Nat.greatestFib k) ≤ k := Nat.fib_greatestFib_le k
  have hhi : k < Nat.fib (Nat.greatestFib k + 1) := Nat.lt_fib_greatestFib_add_one k
  have h1 : 2 * m - 1 ≤ Nat.greatestFib k := by omega
  have h2 : Nat.greatestFib k + 1 ≤ 2 * m + 1 := by omega
  have hlo' : Nat.fib (2 * m - 1) ≤ k := (Nat.fib_mono h1).trans hlo
  have hhi' : k < Nat.fib (2 * m + 1) := hhi.trans_le (Nat.fib_mono h2)
  have hstep : Nat.fib (2 * m + 1) = Nat.fib (2 * m - 1) + Nat.fib (2 * m) := by
    rw [show 2 * m + 1 = (2 * m - 1) + 2 by omega, Nat.fib_add_two,
      show 2 * m - 1 + 1 = 2 * m by omega]
  refine ⟨hm1, by omega, by omega, by omega, by omega⟩

private lemma fib_neg_bounds_unique {n : ℤ} {m : ℕ} (hm : 1 ≤ m)
    (hlo : (Nat.fib (2 * m - 1) : ℤ) + 1 ≤ -n) (hhi : -n ≤ (Nat.fib (2 * m + 1) : ℤ)) :
    (Nat.greatestFib (-n - 1).toNat - 1) / 2 + 1 = m := by
  have hg_lo : 2 * m - 1 ≤ Nat.greatestFib (-n - 1).toNat :=
    Nat.le_greatestFib.mpr (by omega)
  have hg_hi : Nat.greatestFib (-n - 1).toNat < 2 * m + 1 :=
    Nat.greatestFib_lt.mpr (by omega)
  omega

/-- The Fibonacci complement representation `rep_{Fc} : ℤ → List (Fin 2)`:
* `0 ↦ [0]`, `-1 ↦ [1]`,
* `n ≥ 1 ↦ 0 :: pad_{2m}(zeckendorfDigit n)` where `fib(2m) ≤ n < fib(2m+2)`,
* `n ≤ -2 ↦ 1 :: 0 :: 0 :: pad_{2m-2}(zeckendorfDigit (n + fib(2m+1)))` where
  `fib(2m-1) + 1 ≤ -n ≤ fib(2m+1)`. -/
def repFc (n : ℤ) : List (Fin 2) :=
  if n = 0 then [0]
  else if n = -1 then [1]
  else if 1 ≤ n then
    let m := Nat.greatestFib n.toNat / 2
    0 :: zeckPadWord (2 * m) n.toNat
  else
    let m := (Nat.greatestFib (-n - 1).toNat - 1) / 2 + 1
    1 :: 0 :: 0 :: zeckPadWord (2 * m - 2) (n + (Nat.fib (2 * m + 1) : ℤ)).toNat

theorem repFc_def (n : ℤ) :
    repFc n =
      if n = 0 then [0]
      else if n = -1 then [1]
      else if 1 ≤ n then
        let m := Nat.greatestFib n.toNat / 2
        0 :: zeckPadWord (2 * m) n.toNat
      else
        let m := (Nat.greatestFib (-n - 1).toNat - 1) / 2 + 1
        1 :: 0 :: 0 :: zeckPadWord (2 * m - 2) (n + (Nat.fib (2 * m + 1) : ℤ)).toNat := by
  rw [repFc]

@[simp, grind =]
theorem repFc_zero : repFc 0 = [0] := by simp [repFc_def]

@[simp, grind =]
theorem repFc_neg_one : repFc (-1) = [1] := by simp [repFc_def]

/-- Positive branch of `repFc` for `n ≥ 1`. -/
theorem repFc_of_pos {n : ℤ} (hn : 1 ≤ n) :
    repFc n =
      let m := Nat.greatestFib n.toNat / 2
      0 :: zeckPadWord (2 * m) n.toNat := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ -1 := by omega
  simp [repFc_def, h0, h1, hn]

/-- Negative branch of `repFc` for `n ≤ -2`. -/
theorem repFc_of_neg {n : ℤ} (hn : n ≤ -2) :
    repFc n =
      let m := (Nat.greatestFib (-n - 1).toNat - 1) / 2 + 1
      1 :: 0 :: 0 :: zeckPadWord (2 * m - 2) (n + (Nat.fib (2 * m + 1) : ℤ)).toNat := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ -1 := by omega
  have hnot : ¬ (1 : ℤ) ≤ n := by omega
  simp [repFc_def, h0, h1, hnot]

/-- Left inverse identity `valFc (repFc n) = n` for all `n : ℤ`. -/
@[simp]
theorem valFc_repFc (n : ℤ) : valFc (repFc n) = n := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · by_cases hn1 : n = -1
    · subst hn1; simp
    · have hn2 : n ≤ -2 := by omega
      obtain ⟨hm1, _, _, hlt, hcast⟩ := fib_neg_bounds hn2
      set m := (Nat.greatestFib (-n - 1).toNat - 1) / 2 + 1
      rw [repFc_of_neg hn2, valFc_one_zero_zero_cons, length_zeckPadWord]
      have hlt' : (n + (Nat.fib (2 * m + 1) : ℤ)).toNat < Nat.fib (2 * m - 2 + 2) := by
        rwa [show 2 * m - 2 + 2 = 2 * m by omega]
      rw [fibVal_zeckPadWord hlt', hcast, show 2 * m - 2 + 3 = 2 * m + 1 by omega]
      ring
  · simp
  · have hn1 : 1 ≤ n := by omega
    obtain ⟨_, _, hlt⟩ := fib_two_mul_bounds (k := n.toNat) (by omega)
    rw [repFc_of_pos hn1, valFc_zero_cons, fibVal_zeckPadWord hlt]
    omega

/-- Every `repFc n` lies in the Fibonacci complement language `langFc`. -/
theorem repFc_mem_langFc (n : ℤ) : repFc n ∈ langFc := by
  rw [mem_langFc_cases_aux]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · by_cases hn1 : n = -1
    · subst hn1; exact Or.inr (Or.inl repFc_neg_one)
    · have hn2 : n ≤ -2 := by omega
      set m := (Nat.greatestFib (-n - 1).toNat - 1) / 2 + 1
      refine Or.inr (Or.inr (Or.inr ⟨m, _, by omega, length_zeckPadWord _ _,
        no_adj_one_zeckPadWord _ _, repFc_of_neg hn2⟩))
  · exact Or.inl repFc_zero
  · have hn1 : 1 ≤ n := by omega
    obtain ⟨hm1, hlo, hhi⟩ := fib_two_mul_bounds (k := n.toNat) (by omega)
    set m := Nat.greatestFib n.toNat / 2
    exact Or.inr (Or.inr (Or.inl ⟨m, _, hm1, length_zeckPadWord _ _,
      no_adj_one_zeckPadWord _ _, zeckPadWord_not_prefix_zero_zero hm1 hlo hhi,
      repFc_of_pos hn1⟩))

/-- Right inverse identity `repFc (valFc w) = w` for every word `w ∈ langFc`. -/
theorem repFc_valFc_of_mem {w : List (Fin 2)} (hw : w ∈ langFc) : repFc (valFc w) = w := by
  rcases mem_langFc_cases_aux.mp hw with rfl | rfl | ⟨m, v, hm1, hvlen, hv11, hv00, rfl⟩ |
      ⟨m, u, hm1, hulen, hu11, rfl⟩
  · simp
  · simp
  · have hv_lt : fibVal v < Nat.fib (2 * m + 2) := by
      simpa [hvlen] using fibVal_lt_fib_of_no_adj_one hv11
    have hv_lo : Nat.fib (2 * m) ≤ fibVal v := by
      rcases v with _ | ⟨d₀, v₁⟩
      · simp at hvlen; omega
      · rcases v₁ with _ | ⟨d₁, v₂⟩
        · simp at hvlen; omega
        · rcases fin2_cases d₀ with rfl | rfl <;> rcases fin2_cases d₁ with rfl | rfl
          · exact absurd ⟨v₂, rfl⟩ hv00
          · have h2 : v₂.length + 2 = 2 * m := by simpa using hvlen
            simp only [fibVal_zero_cons, fibVal_one_cons, fibNum_def]
            rw [show v₂.length + 2 = 2 * m from h2]
            omega
          · have h2 : v₂.length + 2 = 2 * m := by simpa using hvlen
            have hmono : Nat.fib (2 * m) ≤ Nat.fib (2 * m + 1) := Nat.fib_mono (by omega)
            simp only [fibVal_one_cons, fibVal_zero_cons, fibNum_def, List.length_cons]
            rw [show v₂.length + 1 + 2 = 2 * m + 1 by omega]
            omega
          · exact absurd ⟨v₂, rfl⟩ (no_adj_one_one_cons.mp hv11).1
    have hn1 : 1 ≤ valFc (0 :: v) := by
      have hfpos : 1 ≤ Nat.fib (2 * m) := Nat.fib_pos.mpr (by omega)
      rw [valFc_zero_cons]
      omega
    have hm_eq : Nat.greatestFib (valFc (0 :: v)).toNat / 2 = m :=
      fib_two_mul_bounds_unique (by simpa using hv_lo) (by simpa using hv_lt)
    rw [repFc_of_pos hn1]
    dsimp only
    rw [hm_eq, valFc_zero_cons, Int.toNat_natCast]
    congr 1
    exact eq_of_length_eq_fibVal_eq (by rw [length_zeckPadWord, hvlen])
      (no_adj_one_zeckPadWord _ _) hv11 (fibVal_zeckPadWord hv_lt)
  · have hu_lt : fibVal u < Nat.fib (2 * m) := by
      simpa [show u.length + 2 = 2 * m by omega] using fibVal_lt_fib_of_no_adj_one hu11
    have hval : valFc (1 :: 0 :: 0 :: u) = (fibVal u : ℤ) - (Nat.fib (2 * m + 1) : ℤ) := by
      rw [valFc_one_zero_zero_cons, show u.length + 3 = 2 * m + 1 by omega]
    have hstep : Nat.fib (2 * m + 1) = Nat.fib (2 * m - 1) + Nat.fib (2 * m) := by
      rw [show 2 * m + 1 = (2 * m - 1) + 2 by omega, Nat.fib_add_two,
        show 2 * m - 1 + 1 = 2 * m by omega]
    have hlo : (Nat.fib (2 * m - 1) : ℤ) + 1 ≤ -valFc (1 :: 0 :: 0 :: u) := by omega
    have hhi : -valFc (1 :: 0 :: 0 :: u) ≤ (Nat.fib (2 * m + 1) : ℤ) := by omega
    have hn2 : valFc (1 :: 0 :: 0 :: u) ≤ -2 := by
      have hfpos : 1 ≤ Nat.fib (2 * m - 1) := Nat.fib_pos.mpr (by omega)
      omega
    have hm_eq : (Nat.greatestFib (-valFc (1 :: 0 :: 0 :: u) - 1).toNat - 1) / 2 + 1 = m :=
      fib_neg_bounds_unique hm1 hlo hhi
    rw [repFc_of_neg hn2]
    dsimp only
    rw [hm_eq, hval]
    have hr : ((fibVal u : ℤ) - (Nat.fib (2 * m + 1) : ℤ) +
        (Nat.fib (2 * m + 1) : ℤ)).toNat = fibVal u := by omega
    rw [hr]
    congr 3
    exact eq_of_length_eq_fibVal_eq (by rw [length_zeckPadWord, hulen])
      (no_adj_one_zeckPadWord _ _) hu11
      (fibVal_zeckPadWord (by rwa [show 2 * m - 2 + 2 = 2 * m by omega]))

/-- The image of `repFc` equals `langFc`. -/
theorem range_repFc : Set.range repFc = langFc := by
  ext w
  exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ repFc_mem_langFc n, fun hw ↦ ⟨valFc w, repFc_valFc_of_mem hw⟩⟩

/-- Every integer `n : ℤ` has a unique representation `w ∈ langFc` with `valFc w = n`. -/
theorem existsUnique_valFc_eq (n : ℤ) :
    ∃! w : List (Fin 2), w ∈ langFc ∧ valFc w = n :=
  ⟨repFc n, ⟨repFc_mem_langFc n, valFc_repFc n⟩,
    fun _ ⟨hw, hval⟩ ↦ hval ▸ (repFc_valFc_of_mem hw).symm⟩

/-- `repFc` is strictly increasing with respect to `complementLT` (`≺`). -/
theorem repFc_strictMono :
    ∀ ⦃m n : ℤ⦄, m < n → complementLT (le_refl 2) (repFc m) (repFc n) := by
  intro m n hmn
  rcases lt_or_ge m 0 with hm | hm
  · rcases lt_or_ge n 0 with hn | hn
    · by_cases hn1 : n = -1
      · subst hn1
        have hm2 : m ≤ -2 := by omega
        rw [repFc_of_neg hm2, repFc_neg_one]
        refine (complementLT_one_one_iff (le_refl 2) _ []).mpr ?_
        rw [revLT_iff]
        left
        simp
      · have hm2 : m ≤ -2 := by omega
        have hn2 : n ≤ -2 := by omega
        set km := (Nat.greatestFib (-m - 1).toNat - 1) / 2 + 1
        set kn := (Nat.greatestFib (-n - 1).toNat - 1) / 2 + 1
        have hk_le : kn ≤ km := by
          have hg := Nat.greatestFib_mono (by omega : (-n - 1).toNat ≤ (-m - 1).toNat)
          omega
        obtain ⟨hkm1, _, _, hm_lt, hm_cast⟩ := fib_neg_bounds hm2
        obtain ⟨hkn1, _, _, hn_lt, hn_cast⟩ := fib_neg_bounds hn2
        rw [repFc_of_neg hm2, repFc_of_neg hn2]
        dsimp only
        refine (complementLT_one_one_iff (le_refl 2) _ _).mpr ?_
        rw [revLT_iff]
        rcases lt_or_eq_of_le hk_le with hk_lt | hk_eq
        · left
          simp only [List.length_cons, length_zeckPadWord]
          omega
        · right
          have hm_len : (zeckPadWord (2 * km - 2)
              (m + (Nat.fib (2 * km + 1) : ℤ)).toNat).length = 2 * km - 2 :=
            length_zeckPadWord _ _
          have hn_len : (zeckPadWord (2 * kn - 2)
              (n + (Nat.fib (2 * kn + 1) : ℤ)).toNat).length = 2 * kn - 2 :=
            length_zeckPadWord _ _
          have hlen_eq : (1 :: 0 :: 0 :: zeckPadWord (2 * km - 2)
                (m + (Nat.fib (2 * km + 1) : ℤ)).toNat).length =
              (1 :: 0 :: 0 :: zeckPadWord (2 * kn - 2)
                (n + (Nat.fib (2 * kn + 1) : ℤ)).toNat).length := by
            rw [List.length_cons, List.length_cons, List.length_cons,
              List.length_cons, List.length_cons, List.length_cons, hm_len, hn_len, hk_eq]
          refine ⟨hlen_eq, List.Lex.cons (List.Lex.cons (List.Lex.cons ?_))⟩
          refine lex_of_length_eq_fibVal_lt
            (by rw [hm_len, hn_len, hk_eq])
            (no_adj_one_zeckPadWord _ _) (no_adj_one_zeckPadWord _ _) ?_
          have hm_lt' : (m + (Nat.fib (2 * km + 1) : ℤ)).toNat < Nat.fib (2 * km - 2 + 2) := by
            rwa [show 2 * km - 2 + 2 = 2 * km by omega]
          have hn_lt' : (n + (Nat.fib (2 * kn + 1) : ℤ)).toNat < Nat.fib (2 * kn - 2 + 2) := by
            rwa [show 2 * kn - 2 + 2 = 2 * kn by omega]
          rw [fibVal_zeckPadWord hm_lt', fibVal_zeckPadWord hn_lt']
          have hm_cast' :
              ((m + (Nat.fib (2 * km + 1) : ℤ)).toNat : ℤ) = m + (Nat.fib (2 * km + 1) : ℤ) :=
            hm_cast
          have hn_cast' :
              ((n + (Nat.fib (2 * kn + 1) : ℤ)).toNat : ℤ) = n + (Nat.fib (2 * kn + 1) : ℤ) :=
            hn_cast
          have hfib_eq : (Nat.fib (2 * km + 1) : ℤ) = (Nat.fib (2 * kn + 1) : ℤ) := by rw [hk_eq]
          omega
    · have hm_head : ∃ v : List (Fin 2), repFc m = 1 :: v := by
        by_cases hm1 : m = -1
        · subst hm1; exact ⟨[], repFc_neg_one⟩
        · exact ⟨_, repFc_of_neg (by omega)⟩
      have hn_head : ∃ v : List (Fin 2), repFc n = 0 :: v := by
        by_cases hn0 : n = 0
        · subst hn0; exact ⟨[], repFc_zero⟩
        · exact ⟨_, repFc_of_pos (by omega)⟩
      obtain ⟨v₁, hv₁⟩ := hm_head
      obtain ⟨v₂, hv₂⟩ := hn_head
      rw [hv₁, hv₂]
      exact complementLT_one_zero (le_refl 2) v₁ v₂
  · by_cases hm0 : m = 0
    · subst hm0
      have hn1 : 1 ≤ n := by omega
      obtain ⟨hkn1, _, _⟩ := fib_two_mul_bounds (k := n.toNat) (by omega)
      rw [repFc_zero, repFc_of_pos hn1]
      refine (complementLT_zero_zero_iff (le_refl 2) [] _).mpr ?_
      rw [radLT_iff]
      left
      simp only [List.length_nil, List.length_cons, length_zeckPadWord]
      omega
    · have hm1 : 1 ≤ m := by omega
      have hn1 : 1 ≤ n := by omega
      obtain ⟨_, _, hm_lt⟩ := fib_two_mul_bounds (k := m.toNat) (by omega)
      obtain ⟨_, _, hn_lt⟩ := fib_two_mul_bounds (k := n.toNat) (by omega)
      set km := Nat.greatestFib m.toNat / 2
      set kn := Nat.greatestFib n.toNat / 2
      have hk_le : km ≤ kn := by
        have hg := Nat.greatestFib_mono (by omega : m.toNat ≤ n.toNat)
        omega
      rw [repFc_of_pos hm1, repFc_of_pos hn1]
      dsimp only
      refine (complementLT_zero_zero_iff (le_refl 2) _ _).mpr ?_
      rw [radLT_iff]
      rcases lt_or_eq_of_le hk_le with hk_lt | hk_eq
      · left
        simp only [List.length_cons, length_zeckPadWord]
        omega
      · right
        have hm_len : (zeckPadWord (2 * km) m.toNat).length = 2 * km := length_zeckPadWord _ _
        have hn_len : (zeckPadWord (2 * kn) n.toNat).length = 2 * kn := length_zeckPadWord _ _
        refine ⟨by rw [List.length_cons, List.length_cons, hm_len, hn_len, hk_eq],
          List.Lex.cons ?_⟩
        refine lex_of_length_eq_fibVal_lt
          (by rw [hm_len, hn_len, hk_eq])
          (no_adj_one_zeckPadWord _ _) (no_adj_one_zeckPadWord _ _) ?_
        rw [fibVal_zeckPadWord hm_lt, fibVal_zeckPadWord hn_lt]
        omega

end FibonacciComplement

end Papers.arxiv_2302_14481
