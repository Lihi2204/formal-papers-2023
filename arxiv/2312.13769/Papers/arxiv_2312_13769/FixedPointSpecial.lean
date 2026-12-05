module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Turau, "Counting Problems in Trees,
   with Applications to Fixed Points of Cellular Automata", arXiv:2312.13769,
   https://arxiv.org/abs/2312.13769. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13769.FixedPointUpper

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Special Fixed-Point Cases: `lem:fib1`, `lem:nDh`, `lem:tnD`, `lem:special1`, `lem:fix_sharp`

Formalization of Sections 4.3–4.4 (`main.tex:855-1057`):
* `fib_docagne_le`, `lem_fib1_counterexample`, and repaired `lem_fib1` (`main.tex:902-905`).
* `isTree_treeNDH`, `diam_treeNDH`, `lem_nDh` (`main.tex:871-873`), and `lem_tnD`
  (`main.tex:887-895`) for the family $T_{n, D, h}$.
* `spider12Graph`, unified upper bound `card_eFix_le_spiderBinomSum`, and sharp bounds
  `lem_special1` (`main.tex:988-991`) and `lem_fix_sharp` (`main.tex:1018-1023`).
-/

public section

namespace Papers.arxiv_2312_13769

open SimpleGraph

/-! ### Part 1: Lemma `lem:fib1` (d'Ocagne Identity, Counterexamples, and Sharp Repair) -/

/-- Exact d'Ocagne-type Fibonacci identity in `ℤ`: whenever `2 * x + 1 ≤ c`,
$\mathbb{F}_x \mathbb{F}_{c - x} - \mathbb{F}_{x + 1} \mathbb{F}_{c - x - 1}
  = (-1)^{x + 1} \mathbb{F}_{c - (2 x + 1)}$. -/
theorem fib_docagne_le {x c : ℕ} (hxc : 2 * x + 1 ≤ c) :
    (Nat.fib x : ℤ) * Nat.fib (c - x) - (Nat.fib (x + 1) : ℤ) * Nat.fib (c - x - 1) =
      (-1 : ℤ) ^ (x + 1) * Nat.fib (c - (2 * x + 1)) := by
  induction x generalizing c with
  | zero =>
    simp only [Nat.fib_zero, Nat.cast_zero, zero_mul, Nat.fib_one, Nat.cast_one, one_mul,
      Nat.sub_zero, zero_add, pow_one, neg_mul, mul_zero]
    ring
  | succ x ih =>
    have hprev : 2 * x + 1 ≤ c - 2 := by omega
    have hih := ih hprev
    have h1 : c - (x + 1) = (c - 2 - x) + 1 := by omega
    have h2 : c - (x + 1) - 1 = c - 2 - x := by omega
    have h3 : c - 2 - x = (c - 2 - x - 1) + 1 := by omega
    have h4 : c - 2 - (2 * x + 1) = c - (2 * (x + 1) + 1) := by omega
    rw [h2, h1]
    have hfib_x : (Nat.fib (x + 2) : ℤ) = Nat.fib x + Nat.fib (x + 1) := by
      exact_mod_cast Nat.fib_add_two
    have hfib_d : (Nat.fib ((c - 2 - x) + 1) : ℤ) =
        Nat.fib (c - 2 - x - 1) + Nat.fib (c - 2 - x) := by
      have hsub : (c - 2 - x) + 1 = (c - 2 - x - 1) + 2 := by omega
      rw [hsub]
      have : Nat.fib ((c - 2 - x - 1) + 2) =
          Nat.fib (c - 2 - x - 1) + Nat.fib (c - 2 - x) := by
        rw [Nat.fib_add_two, ← h3]
      exact_mod_cast this
    have hstep : (Nat.fib (x + 1) : ℤ) * Nat.fib ((c - 2 - x) + 1) -
        (Nat.fib (x + 2) : ℤ) * Nat.fib (c - 2 - x) =
        -((Nat.fib x : ℤ) * Nat.fib (c - 2 - x) -
          (Nat.fib (x + 1) : ℤ) * Nat.fib (c - 2 - x - 1)) := by
      rw [hfib_x, hfib_d]; ring
    rw [hstep, hih, h4, pow_succ]
    ring

/-- Counterexample to the literal statement of **Lemma `lem:fib1`** (`main.tex:902-905`):
for odd `c = 3`, both `x = 1` (odd, giving equality `1 = 1`) and `x = 2` (even, giving `1 > 0`)
violate the stated strict inequalities. -/
theorem lem_fib1_counterexample :
    (0 < 1 ∧ 1 < 3 ∧ Odd 1 ∧
      ¬(Nat.fib (1 + 1) * Nat.fib (3 - 1 - 1) < Nat.fib 1 * Nat.fib (3 - 1))) ∧
    (0 < 2 ∧ 2 < 3 ∧ Even 2 ∧
      ¬(Nat.fib 2 * Nat.fib (3 - 2) < Nat.fib (2 + 1) * Nat.fib (3 - 2 - 1))) := by
  refine ⟨⟨by omega, by omega, ⟨0, rfl⟩, ?_⟩, ⟨by omega, by omega, ⟨1, rfl⟩, ?_⟩⟩ <;> decide

/-- **Lemma `lem:fib1`** (`main.tex:902-905`, sharp repaired version): for `0 < x < c`, the
alternating strict inequality holds whenever `2 * x + 1 < c` or `Even c`. -/
theorem lem_fib1 {x c : ℕ} (hx0 : 0 < x) (hxc : x < c) (hcond : 2 * x + 1 < c ∨ Even c) :
    (Odd x → Nat.fib (x + 1) * Nat.fib (c - x - 1) < Nat.fib x * Nat.fib (c - x)) ∧
    (Even x → Nat.fib x * Nat.fib (c - x) < Nat.fib (x + 1) * Nat.fib (c - x - 1)) := by
  by_cases hle : 2 * x + 1 < c
  · have hdoc := fib_docagne_le (by omega : 2 * x + 1 ≤ c)
    have hpos : (0 : ℤ) < Nat.fib (c - (2 * x + 1)) := by
      exact_mod_cast Nat.fib_pos.mpr (by omega)
    constructor
    · rintro ⟨k, rfl⟩
      have hpow : (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num
      rw [hpow, one_mul] at hdoc
      zify at *; linarith
    · rintro ⟨k, rfl⟩
      have hpow : (-1 : ℤ) ^ (k + k + 1) = -1 := by
        rw [show k + k + 1 = 2 * k + 1 by omega, pow_succ, pow_mul]; norm_num
      rw [hpow] at hdoc
      zify at *; linarith
  · have heven : Even c := hcond.resolve_left hle
    have hgt : c < 2 * x + 1 := by
      rcases heven with ⟨m, rfl⟩; omega
    let y := c - x - 1
    have hy : 2 * y + 1 < c := by omega
    have hdoc := fib_docagne_le (x := y) (c := c) (by omega)
    have hpos : (0 : ℤ) < Nat.fib (c - (2 * y + 1)) := by
      exact_mod_cast Nat.fib_pos.mpr (by omega)
    have hsym1 : c - y = x + 1 := by omega
    have hsym2 : c - y - 1 = x := by omega
    have hsym3 : y + 1 = c - x := by omega
    rw [hsym2, hsym1, hsym3] at hdoc
    rcases heven with ⟨m, rfl⟩
    constructor
    · rintro ⟨k, rfl⟩
      have hpow : (-1 : ℤ) ^ (m + m - (2 * k + 1)) = -1 := by
        have hodd : m + m - (2 * k + 1) = 2 * (m - k - 1) + 1 := by omega
        rw [hodd, pow_succ, pow_mul]; norm_num
      rw [hpow] at hdoc
      zify at *; linarith
    · rintro ⟨k, rfl⟩
      have hpow : (-1 : ℤ) ^ (m + m - (k + k)) = 1 := by
        have hev : m + m - (k + k) = 2 * (m - k) := by omega
        rw [hev, pow_mul]; norm_num
      rw [hpow, one_mul] at hdoc
      zify at *; linarith

/-- Fibonacci addition identity: $\mathbb{F}_{a + b} = \mathbb{F}_{a + 1} \mathbb{F}_b +
\mathbb{F}_a \mathbb{F}_{b - 1}$ for `1 ≤ b`. -/
theorem fib_add_eq {a b : ℕ} (hb : 1 ≤ b) :
    Nat.fib (a + b) = Nat.fib (a + 1) * Nat.fib b + Nat.fib a * Nat.fib (b - 1) := by
  induction b generalizing a with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero => simp [Nat.fib]
    | succ m =>
      have h2 := ih (a := a + 1) (by omega)
      have e1 : a + (m + 2) = (a + 1) + (m + 1) := by omega
      rw [e1, h2]
      have hfm : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
      have hfa : Nat.fib (a + 2) = Nat.fib a + Nat.fib (a + 1) := Nat.fib_add_two
      have hs1 : m + 1 - 1 = m := by omega
      have hs2 : m + 2 - 1 = m + 1 := by omega
      rw [hs1, hs2, hfm, hfa]
      ring

/-! ### Part 2: Trees $T_{n, D, h}$ and Lemmas `lem:nDh` and `lem:tnD` -/

/-- `treeNDH n D h` is a tree whenever `h ≤ D` and `D < n`. -/
theorem isTree_treeNDH {n D h : ℕ} (hhD : h ≤ D) (hDn : D < n) :
    (treeNDH n D h).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hreach_back : ∀ (k : ℕ) (hk : k ≤ D),
      (treeNDH n D h).Reachable ⟨0, by omega⟩ ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Reachable.rfl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans
        (Adj.reachable (Or.inl ⟨rfl, hk⟩))
  have hreach_tail : ∀ (k : ℕ) (hlo : D + 1 ≤ k) (hhi : k < n),
      (treeNDH n D h).Reachable ⟨0, by omega⟩ ⟨k, hhi⟩ := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro hlo hhi
      by_cases hbase : k = D
      · subst hbase
        exact (hreach_back h hhD).trans
          (Adj.reachable (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hhD⟩))))
      · exact (ih (by omega) (by omega)).trans
          (Adj.reachable (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, rfl⟩))))))
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have h0 : ∀ x : Fin n, (treeNDH n D h).Reachable ⟨0, by omega⟩ x := fun x ↦ by
      by_cases hx : x.val ≤ D
      · exact hreach_back x.val hx
      · exact hreach_tail x.val (by omega) x.isLt
    exact (h0 u).symm.trans (h0 v)
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hcardE : Fintype.card (treeNDH n D h).edgeSet = (treeNDH n D h).edgeFinset.card := by
      convert Fintype.card_coe (treeNDH n D h).edgeFinset using 1
      refine Fintype.card_congr
        ⟨fun e ↦ ⟨e.val, SimpleGraph.mem_edgeFinset.mpr e.prop⟩,
         fun e ↦ ⟨e.val, SimpleGraph.mem_edgeFinset.mp e.prop⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hcardE]
    have hcard : (treeNDH n D h).edgeFinset.card = n - 1 := by
      let parentEdge : Fin (n - 1) → Sym2 (Fin n) := fun i ↦
        if i.val < D then
          s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
        else if hiD : i.val = D then
          s(⟨h, by omega⟩, ⟨D + 1, by omega⟩)
        else
          s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
      suffices h : Fintype.card (Fin (n - 1)) = (treeNDH n D h).edgeFinset.card by
        simpa using h.symm
      refine Finset.card_bij (fun i _ ↦ parentEdge i) ?_ ?_ ?_
      · intro i _
        rw [SimpleGraph.mem_edgeFinset]
        dsimp only [parentEdge]
        split_ifs with h1 h2
        · exact Or.inl ⟨rfl, by dsimp only; omega⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hhD⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp only; omega, rfl⟩))))
      · intro i₁ _ i₂ _ heq
        dsimp only [parentEdge] at heq
        split_ifs at heq with h1 h2 h3 h4 <;>
        · rcases Sym2.eq_iff.mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
          · have v1 := congrArg Fin.val e1; have v2 := congrArg Fin.val e2
            dsimp only at v1 v2
            apply Fin.ext; omega
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v =>
          change (treeNDH n D h).Adj u v at he
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ |
            ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine ⟨⟨u.val, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp only [parentEdge]
            have hlt : u.val < D := by omega
            simp only [hlt, ↓reduceIte]
            congr 1; apply Fin.ext; dsimp only; omega
          · refine ⟨⟨v.val, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp only [parentEdge]
            have hlt : v.val < D := by omega
            simp only [hlt, ↓reduceIte]
            rw [Sym2.eq_swap]; congr 1; apply Fin.ext; dsimp only; omega
          · refine ⟨⟨D, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp only [parentEdge]
            simp only [lt_self_iff_false, ↓reduceIte, ↓reduceDIte]
            congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
          · refine ⟨⟨D, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp only [parentEdge]
            simp only [lt_self_iff_false, ↓reduceIte, ↓reduceDIte]
            rw [Sym2.eq_swap]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
          · refine ⟨⟨u.val, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp only [parentEdge]
            have h1' : ¬u.val < D := by omega
            have h2' : u.val ≠ D := by omega
            simp only [h1', h2', ↓reduceIte, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
          · refine ⟨⟨v.val, by omega⟩, Finset.mem_univ _, ?_⟩
            dsimp only [parentEdge]
            have h1' : ¬v.val < D := by omega
            have h2' : v.val ≠ D := by omega
            simp only [h1', h2', ↓reduceIte, ↓reduceDIte]
            rw [Sym2.eq_swap]; congr 1; apply Fin.ext; dsimp only; omega
    omega

/-- **Lemma `lem:nDh`** (`main.tex:871-873`): For $T_{n, D, h}$ with `1 ≤ h < D` and `D + 1 < n`
(in particular for all $n, D, h$ satisfying $n - 2 > D \ge 2(n - 1)/3$ and
$n - D - 1 \le h \le 2D - n + 1$),
$|E_{fix}(T_{n, D, h})| = \mathbb{F}_D \mathbb{F}_{n - D - 1} +
  \mathbb{F}_h \mathbb{F}_{D - h} \mathbb{F}_{n - D - 2}$. -/
theorem lem_nDh {n D h : ℕ} (hh1 : 1 ≤ h) (hhD : h < D) (hDn : D + 1 < n) :
    (eFix (treeNDH n D h)).card =
      Nat.fib D * Nat.fib (n - D - 1) +
      Nat.fib h * Nat.fib (D - h) * Nat.fib (n - D - 2) := by
  classical
  let G := treeNDH n D h
  have hT : G.IsTree := isTree_treeNDH (by omega) (by omega)
  let vh : Fin n := ⟨h, by omega⟩
  let uL : Fin n := ⟨h - 1, by omega⟩
  let uR : Fin n := ⟨h + 1, by omega⟩
  let uT : Fin n := ⟨D + 1, by omega⟩
  have hL_ne_R : uL ≠ uR := fun heq ↦ by have := congrArg Fin.val heq; dsimp [uL, uR] at this; omega
  have hL_ne_T : uL ≠ uT := fun heq ↦ by have := congrArg Fin.val heq; dsimp [uL, uT] at this; omega
  have hR_ne_T : uR ≠ uT := fun heq ↦ by have := congrArg Fin.val heq; dsimp [uR, uT] at this; omega
  have hnbr_h : G.neighborFinset vh = {uL, uR, uT} := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hadj
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; left; apply Fin.ext; dsimp [uR, vh] at *; omega
      · left; apply Fin.ext; dsimp [uL, vh] at *; omega
      · right; right; apply Fin.ext; dsimp [uT, vh] at *; omega
      · dsimp only [vh] at h2; omega
      · dsimp only [vh] at h1; omega
      · dsimp only [vh] at h2; omega
    · rintro (rfl | rfl | rfl)
      · exact Or.inr (Or.inl ⟨by dsimp [uL, vh]; omega, by dsimp [vh]; omega⟩)
      · exact Or.inl ⟨rfl, by dsimp [uR]; omega⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by omega⟩))
  have hdeg_h : G.degree vh = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr_h,
      Finset.card_insert_of_notMem (by simp [hL_ne_R, hL_ne_T]), Finset.card_pair hR_ne_T]
  have hdeg_le2 : ∀ x : Fin n, x ≠ vh → G.degree x ≤ 2 := by
    intro x hxv
    have hxne : x.val ≠ h := fun e ↦ hxv (Fin.ext e)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let p₁ : Fin n := if x.val = D + 1 then vh else ⟨x.val - 1, by omega⟩
    let p₂ : Fin n := if hlt : x.val + 1 < n then ⟨x.val + 1, hlt⟩ else vh
    have hsub : G.neighborFinset x ⊆ {p₁, p₂} := by
      intro y hy
      have hadj := (SimpleGraph.mem_neighborFinset G x y).mp hy
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; have hlt : x.val + 1 < n := by omega
        apply Fin.ext; simp only [p₂, hlt, ↓reduceDIte]; omega
      · left; have hne : x.val ≠ D + 1 := by omega
        apply Fin.ext; simp only [p₁, hne, ↓reduceIte]; omega
      · omega
      · left; apply Fin.ext; simp only [p₁, h2, ↓reduceIte, vh]; omega
      · right; have hlt : x.val + 1 < n := by omega
        apply Fin.ext; simp only [p₂, hlt, ↓reduceDIte]; omega
      · left; have hne : x.val ≠ D + 1 := by omega
        apply Fin.ext; simp only [p₁, hne, ↓reduceIte]; omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [card_eFix_of_forall_ne_degree_le_two hT vh hdeg_le2]
  have hCL : (armFinset G vh uL).card = h := by
    have heq : armFinset G vh uL = Finset.univ.filter fun x : Fin n ↦ x.val < h := by
      ext x; simp only [mem_armFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨p⟩
        suffices ∀ {a b : Fin n}, (G.deleteEdges {s(vh, uL)}).Walk a b → a.val < h → b.val < h from
          this p (by dsimp [uL]; omega)
        intro a b q; induction q with
        | nil => exact id
        | @cons r₁ r₂ r₃ hr _ ih =>
          intro h1; apply ih; rw [SimpleGraph.deleteEdges_adj] at hr
          rcases hr.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2, _⟩ | ⟨e1, e2, _⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
          · by_cases hlt : r₂.val < h
            · exact hlt
            · exfalso; apply hr.2
              have ha : r₁ = uL := Fin.ext (by dsimp [uL]; omega)
              have hb : r₂ = vh := Fin.ext (by dsimp [vh]; omega)
              rw [ha, hb, Sym2.eq_swap]; rfl
          · omega
          all_goals omega
      · intro hx
        have hstep : ∀ d ≤ h - 1,
            (G.deleteEdges {s(vh, uL)}).Reachable uL ⟨h - 1 - d, by omega⟩ := by
          intro d; induction d with
          | zero => intro _; exact Reachable.rfl
          | succ d ih =>
            intro hd
            refine (ih (by omega)).trans (Adj.reachable ?_)
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩), fun heq ↦ ?_⟩
            rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨e1, _⟩ | ⟨_, e2⟩
            · have := congrArg Fin.val e1; dsimp [vh] at this; omega
            · have := congrArg Fin.val e2; dsimp [vh] at this; omega
        have hx_eq : x = ⟨h - 1 - (h - 1 - x.val), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hx_eq]; exact hstep (h - 1 - x.val) (by omega)
    rw [heq]
    suffices h' : (Finset.range h).card = (Finset.univ.filter fun x : Fin n ↦ x.val < h).card by
      simpa using h'.symm
    refine Finset.card_bij (fun i hi ↦ ⟨i, by rw [Finset.mem_range] at hi; omega⟩) ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; simp [hi]
    · intro _ _ _ _ e; exact congrArg Fin.val e
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact ⟨x.val, Finset.mem_range.mpr hx.2, Fin.ext rfl⟩
  have hCR : (armFinset G vh uR).card = D - h := by
    have heq : armFinset G vh uR =
        Finset.univ.filter fun x : Fin n ↦ h < x.val ∧ x.val ≤ D := by
      ext x; simp only [mem_armFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨p⟩
        suffices ∀ {a b : Fin n}, (G.deleteEdges {s(vh, uR)}).Walk a b →
            (h < a.val ∧ a.val ≤ D) → (h < b.val ∧ b.val ≤ D) from
          this p ⟨by dsimp [uR]; omega, by dsimp [uR]; omega⟩
        intro a b q; induction q with
        | nil => exact id
        | @cons r₁ r₂ r₃ hr _ ih =>
          intro ⟨h1, h2⟩; apply ih; rw [SimpleGraph.deleteEdges_adj] at hr
          rcases hr.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2, _⟩ | ⟨e1, e2, _⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
          · omega
          · by_cases hgt : h < r₂.val
            · exact ⟨hgt, by omega⟩
            · exfalso; apply hr.2
              have ha : r₁ = uR := Fin.ext (by dsimp [uR]; omega)
              have hb : r₂ = vh := Fin.ext (by dsimp [vh]; omega)
              rw [ha, hb, Sym2.eq_swap]; rfl
          all_goals omega
      · rintro ⟨h1, h2⟩
        have hstep : ∀ (d : ℕ) (hd : d < D - h),
            (G.deleteEdges {s(vh, uR)}).Reachable uR ⟨h + 1 + d, by omega⟩ := by
          intro d; induction d with
          | zero => intro _; exact Reachable.rfl
          | succ d ih =>
            intro hd
            refine (ih (by omega)).trans (Adj.reachable ?_)
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩, fun heq ↦ ?_⟩
            rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨e1, _⟩ | ⟨_, e2⟩
            · have := congrArg Fin.val e1; dsimp [vh] at this; omega
            · have := congrArg Fin.val e2; dsimp [vh] at this; omega
        have hx_eq : x = ⟨h + 1 + (x.val - (h + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hx_eq]; exact hstep (x.val - (h + 1)) (by omega)
    rw [heq]
    suffices h' : (Finset.range (D - h)).card =
        (Finset.univ.filter fun x : Fin n ↦ h < x.val ∧ x.val ≤ D).card by
      simpa using h'.symm
    refine Finset.card_bij (fun i hi ↦ ⟨h + 1 + i, by rw [Finset.mem_range] at hi; omega⟩) ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; simp; omega
    · intro _ _ _ _ e; have := congrArg Fin.val e; dsimp only at this; omega
    · intro x hx; rw [Finset.mem_filter] at hx
      exact ⟨x.val - (h + 1), Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
  have hCT : (armFinset G vh uT).card = n - D - 1 := by
    have heq : armFinset G vh uT =
        Finset.univ.filter fun x : Fin n ↦ D + 1 ≤ x.val := by
      ext x; simp only [mem_armFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨p⟩
        suffices ∀ {a b : Fin n}, (G.deleteEdges {s(vh, uT)}).Walk a b →
            D + 1 ≤ a.val → D + 1 ≤ b.val from this p (by dsimp [uT]; omega)
        intro a b q; induction q with
        | nil => exact id
        | @cons r₁ r₂ r₃ hr _ ih =>
          intro h1; apply ih; rw [SimpleGraph.deleteEdges_adj] at hr
          rcases hr.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2, _⟩ | ⟨e1, e2, _⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
          · omega
          · omega
          · omega
          · exfalso; apply hr.2
            have ha : r₁ = uT := Fin.ext (by dsimp [uT]; omega)
            have hb : r₂ = vh := Fin.ext (by dsimp [vh]; omega)
            rw [ha, hb, Sym2.eq_swap]; rfl
          · omega
          · omega
      · intro h1
        have hstep : ∀ (d : ℕ) (hd : d < n - D - 1),
            (G.deleteEdges {s(vh, uT)}).Reachable uT ⟨D + 1 + d, by omega⟩ := by
          intro d; induction d with
          | zero => intro _; exact Reachable.rfl
          | succ d ih =>
            intro hd
            refine (ih (by omega)).trans (Adj.reachable ?_)
            rw [SimpleGraph.deleteEdges_adj]
            refine ⟨Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩)))), fun heq ↦ ?_⟩
            rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨e1, _⟩ | ⟨_, e2⟩
            · have := congrArg Fin.val e1; dsimp [vh] at this; omega
            · have := congrArg Fin.val e2; dsimp [vh] at this; omega
        have hx_eq : x = ⟨D + 1 + (x.val - (D + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hx_eq]; exact hstep (x.val - (D + 1)) (by omega)
    rw [heq]
    suffices h' : (Finset.range (n - D - 1)).card =
        (Finset.univ.filter fun x : Fin n ↦ D + 1 ≤ x.val).card by
      simpa using h'.symm
    refine Finset.card_bij (fun i hi ↦ ⟨D + 1 + i, by rw [Finset.mem_range] at hi; omega⟩) ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; simp; omega
    · intro _ _ _ _ e; have := congrArg Fin.val e; dsimp only at this; omega
    · intro x hx; rw [Finset.mem_filter] at hx
      exact ⟨x.val - (D + 1), Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
  -- Evaluate the 4-term sum over subsets S ⊆ {uL, uR, uT} of size ≤ 1
  rw [hnbr_h, hdeg_h]
  have hfilt : ({uL, uR, uT} : Finset (Fin n)).powerset.filter (fun S ↦ 2 * S.card ≤ 3) =
      {∅, {uL}, {uR}, {uT}} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hcard⟩
      have hle1 : S.card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        have ha := hsub (Finset.mem_singleton_self a)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  rw [hfilt]
  have hne0 : (∅ : Finset (Fin n)) ≠ {uL} := by simp
  have hne0R : (∅ : Finset (Fin n)) ≠ {uR} := by simp
  have hne0T : (∅ : Finset (Fin n)) ≠ {uT} := by simp
  have hneLR : ({uL} : Finset (Fin n)) ≠ {uR} := fun e ↦ hL_ne_R (Finset.singleton_injective e)
  have hneLT : ({uL} : Finset (Fin n)) ≠ {uT} := fun e ↦ hL_ne_T (Finset.singleton_injective e)
  have hneRT : ({uR} : Finset (Fin n)) ≠ {uT} := fun e ↦ hR_ne_T (Finset.singleton_injective e)
  rw [Finset.sum_insert (by simp [hne0, hne0R, hne0T]),
    Finset.sum_insert (by simp [hneLR, hneLT]),
    Finset.sum_insert (by simp [hneRT]), Finset.sum_singleton]
  have hs0 : ({uL, uR, uT} : Finset (Fin n)) \ ∅ = {uL, uR, uT} := Finset.sdiff_empty
  have hsL : ({uL, uR, uT} : Finset (Fin n)) \ {uL} = {uR, uT} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact False.elim (hne rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hL_ne_R.symm⟩
      · exact ⟨Or.inr (Or.inr rfl), hL_ne_T.symm⟩
  have hsR : ({uL, uR, uT} : Finset (Fin n)) \ {uR} = {uL, uT} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact Or.inl rfl
      · exact False.elim (hne rfl)
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hL_ne_R⟩
      · exact ⟨Or.inr (Or.inr rfl), hR_ne_T.symm⟩
  have hsT : ({uL, uR, uT} : Finset (Fin n)) \ {uT} = {uL, uR} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hne rfl)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hL_ne_T⟩
      · exact ⟨Or.inr (Or.inl rfl), hR_ne_T⟩
  rw [hs0, hsL, hsR, hsT]
  simp only [Finset.prod_empty, one_mul, Finset.prod_singleton,
    Finset.prod_insert (show uL ∉ ({uR, uT} : Finset (Fin n)) by simp [hL_ne_R, hL_ne_T]),
    Finset.prod_insert (show uR ∉ ({uT} : Finset (Fin n)) by simp [hR_ne_T]),
    Finset.prod_insert (show uL ∉ ({uT} : Finset (Fin n)) by simp [hL_ne_T]),
    Finset.prod_insert (show uL ∉ ({uR} : Finset (Fin n)) by simp [hL_ne_R]),
    hCL, hCR, hCT]
  have hsub2 : n - D - 1 - 1 = n - D - 2 := by omega
  rw [hsub2]
  have hfib_h : Nat.fib (h + 1) = Nat.fib (h - 1) + Nat.fib h := by
    have : h + 1 = (h - 1) + 2 := by omega
    rw [this, Nat.fib_add_two, show h - 1 + 1 = h by omega]
  have hfib_D : Nat.fib D = Nat.fib (h + 1) * Nat.fib (D - h) +
      Nat.fib h * Nat.fib (D - h - 1) := by
    have h1 := fib_add_eq (a := h) (b := D - h) (by omega)
    rwa [show h + (D - h) = D by omega] at h1
  rw [hfib_D, hfib_h]
  ring

/-- **Lemma `lem:tnD`** (`main.tex:887-895`): Let $n, D \in \mathbb{N}$ with $n - 2 > D$ and
$3 D \ge 2 (n - 1)$. Let $h_0 = n - D - 1$ if $3 D = 2 (n - 1)$, and otherwise let $h_0$ be the
smallest odd integer in $[n - D - 1, 2 D - n + 1]$. Then $h_0 \in [n - D - 1, 2 D - n + 1]$,
$h_0$ maximizes $|E_{fix}(T_{n, D, h})|$ over all $h \in [n - D - 1, 2 D - n + 1]$, and
$|E_{fix}(T_{n, D, h_0})| = \mathbb{F}_D \mathbb{F}_{n - D - 1} +
  \mathbb{F}_{h_0} \mathbb{F}_{D - h_0} \mathbb{F}_{n - D - 2}$. -/
theorem lem_tnD {n D : ℕ} (hDn : D + 2 < n) (h3D : 2 * (n - 1) ≤ 3 * D) :
    let L := n - D - 1
    let R := 2 * D - n + 1
    let h₀ := if 3 * D = 2 * (n - 1) then L else if Odd L then L else L + 1
    L ≤ h₀ ∧ h₀ ≤ R ∧
    (∀ h : ℕ, L ≤ h → h ≤ R → (eFix (treeNDH n D h)).card ≤ (eFix (treeNDH n D h₀)).card) ∧
    (eFix (treeNDH n D h₀)).card =
      Nat.fib D * Nat.fib (n - D - 1) +
      Nat.fib h₀ * Nat.fib (D - h₀) * Nat.fib (n - D - 2) := by
  dsimp only
  let L := n - D - 1
  let R := 2 * D - n + 1
  let h₀ := if 3 * D = 2 * (n - 1) then L else if Odd L then L else L + 1
  have hLR_sum : L + R = D := by omega
  have hL_ge2 : 2 ≤ L := by omega
  have hR_ltD : R < D := by omega
  have hL_le_R : L ≤ R := by omega
  have hh0_bounds : L ≤ h₀ ∧ h₀ ≤ R := by
    dsimp only [h₀]
    split_ifs with h1 h2
    · omega
    · omega
    · omega
  have hh0_formula : (eFix (treeNDH n D h₀)).card =
      Nat.fib D * Nat.fib (n - D - 1) +
      Nat.fib h₀ * Nat.fib (D - h₀) * Nat.fib (n - D - 2) :=
    lem_nDh (by omega) (by omega) (by omega)
  -- Helper: on odd indices x with 2*x + 2 ≤ D, F_x * F_{D-x} ≥ F_{x+2} * F_{D-(x+2)}
  have hodd_step : ∀ x : ℕ, Odd x → 2 * x + 2 ≤ D →
      Nat.fib (x + 2) * Nat.fib (D - (x + 2)) ≤ Nat.fib x * Nat.fib (D - x) := by
    rintro x ⟨k, rfl⟩ hle
    have h1 := fib_docagne_le (x := 2 * k + 1) (c := D) (by omega)
    have hpow1 : (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num
    rw [hpow1, one_mul] at h1
    by_cases h2le : 2 * (2 * k + 2) + 1 ≤ D
    · have h2 := fib_docagne_le (x := 2 * k + 2) (c := D) h2le
      have hpow2 : (-1 : ℤ) ^ (2 * k + 2 + 1) = -1 := by
        rw [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
      rw [hpow2] at h2
      have hsub1 : D - (2 * k + 1) - 1 = D - (2 * k + 2) := by omega
      have hsub2 : D - (2 * k + 2) - 1 = D - (2 * k + 3) := by omega
      rw [hsub1] at h1; rw [hsub2] at h2
      have hfm : (Nat.fib (D - (2 * (2 * k + 2) + 1)) : ℤ) ≤
          Nat.fib (D - (2 * (2 * k + 1) + 1)) := by
        exact_mod_cast Nat.fib_mono (by omega)
      zify at *
      have heq : (Nat.fib (2 * k + 1) : ℤ) * Nat.fib (D - (2 * k + 1)) -
          (Nat.fib (2 * k + 3) : ℤ) * Nat.fib (D - (2 * k + 3)) =
          Nat.fib (D - (2 * (2 * k + 1) + 1)) - Nat.fib (D - (2 * (2 * k + 2) + 1)) := by
        linarith
      linarith
    · -- 2*(2k+2) + 1 > D and 2*(2k+1) + 2 ≤ D implies D = 4k + 4 or D = 4k + 3
      have hD_cases : D = 4 * k + 4 ∨ D = 4 * k + 3 := by omega
      rcases hD_cases with rfl | rfl
      · -- D = 4k + 4: D - (2k+1) = 2k+3, D - (2k+3) = 2k+1 -> EXACTLY EQUAL!
        have e1 : 4 * k + 4 - (2 * k + 3) = 2 * k + 1 := by omega
        have e2 : 4 * k + 4 - (2 * k + 1) = 2 * k + 3 := by omega
        rw [e1, e2, mul_comm]
      · omega
  have hodd_mono : ∀ a b : ℕ, Odd a → Odd b → a ≤ b → 2 * b ≤ D + 1 →
      Nat.fib b * Nat.fib (D - b) ≤ Nat.fib a * Nat.fib (D - a) := by
    intro a b ha hb hab hbD
    obtain ⟨m, rfl⟩ : ∃ m, b = a + 2 * m := by
      rcases ha with ⟨ka, rfl⟩; rcases hb with ⟨kb, rfl⟩
      exact ⟨kb - ka, by omega⟩
    clear hb hab
    induction m with
    | zero => simp
    | succ m ihm =>
      have h1 := ihm (by omega)
      by_cases h2 : 2 * (a + 2 * m) + 2 ≤ D
      · have h2' := hodd_step (a + 2 * m) (by rcases ha with ⟨ka, rfl⟩; exact ⟨ka + m, by omega⟩) h2
        have heq : a + 2 * (m + 1) = a + 2 * m + 2 := by omega
        rw [heq]; exact h2'.trans h1
      · omega
  refine ⟨hh0_bounds.1, hh0_bounds.2, fun h hLh hRh ↦ ?_, hh0_formula⟩
  rw [lem_nDh (by omega) (by omega) (by omega), hh0_formula]
  suffices hprod : Nat.fib h * Nat.fib (D - h) ≤ Nat.fib h₀ * Nat.fib (D - h₀) by
    have := Nat.mul_le_mul_right (Nat.fib (n - D - 2)) hprod
    omega
  by_cases heq3 : 3 * D = 2 * (n - 1)
  · have hh_eq : h = h₀ := by dsimp only [h₀]; simp only [heq3, ↓reduceIte]; omega
    rw [hh_eq]
  · have hL_lt_R : L < R := by omega
    have hh0_odd : Odd h₀ := by
      dsimp only [h₀]
      simp only [heq3, ↓reduceIte]
      split_ifs with hLodd
      · exact hLodd
      · rcases Nat.even_or_odd L with ⟨k, hk⟩ | hodd
        · exact ⟨k, by omega⟩
        · exact False.elim (hLodd hodd)
    -- Reduce to h' = min h (D - h) ≤ D / 2 via symmetry F_h F_{D-h} = F_{D-h} F_h
    suffices ∀ x : ℕ, L ≤ x → 2 * x ≤ D →
        Nat.fib x * Nat.fib (D - x) ≤ Nat.fib h₀ * Nat.fib (D - h₀) by
      by_cases hhalf : 2 * h ≤ D
      · exact this h hLh hhalf
      · have hsym : Nat.fib h * Nat.fib (D - h) = Nat.fib (D - h) * Nat.fib (D - (D - h)) := by
          rw [show D - (D - h) = h by omega, mul_comm]
        rw [hsym]
        exact this (D - h) (by omega) (by omega)
    intro x hLx hxD
    rcases Nat.even_or_odd x with hx_even | hx_odd
    · -- x is even and 2*x ≤ D
      by_cases h2x : 2 * x + 1 ≤ D
      · have hdoc := fib_docagne_le h2x
        rcases hx_even with ⟨k, rfl⟩
        have hpow : (-1 : ℤ) ^ (k + k + 1) = -1 := by
          rw [show k + k + 1 = 2 * k + 1 by omega, pow_succ, pow_mul]; norm_num
        rw [hpow] at hdoc
        have hstep_le : Nat.fib (k + k) * Nat.fib (D - (k + k)) ≤
            Nat.fib (k + k + 1) * Nat.fib (D - (k + k + 1)) := by
          have hsub : D - (k + k) - 1 = D - (k + k + 1) := by omega
          rw [hsub] at hdoc
          have hnn : (0 : ℤ) ≤ Nat.fib (D - (2 * (k + k) + 1)) := Nat.cast_nonneg _
          zify; linarith
        have hh0_le : h₀ ≤ k + k + 1 := by
          dsimp only [h₀]; simp only [heq3, ↓reduceIte]
          split_ifs with hLodd <;> omega
        exact hstep_le.trans (hodd_mono h₀ (k + k + 1) hh0_odd ⟨k, by omega⟩ hh0_le (by omega))
      · -- 2*x = D (so D is even and x = D / 2): step down to x - 1 (odd!)
        have h2x_eq : 2 * x = D := by omega
        have hx_gt_L : L < x := by omega
        have hx1_odd : Odd (x - 1) := by
          rcases hx_even with ⟨k, hk⟩
          exact ⟨k - 1, by omega⟩
        have hdoc := fib_docagne_le (x := x - 1) (c := D) (by omega)
        have hpow : (-1 : ℤ) ^ (x - 1 + 1) = 1 := by
          rcases hx_even with ⟨k, hk⟩
          rw [show x - 1 + 1 = 2 * k by omega, pow_mul]; norm_num
        rw [hpow, one_mul] at hdoc
        have hstep_le : Nat.fib x * Nat.fib (D - x) ≤ Nat.fib (x - 1) * Nat.fib (D - (x - 1)) := by
          have e1 : x - 1 + 1 = x := by omega
          have e2 : D - (x - 1) - 1 = D - x := by omega
          rw [e1, e2] at hdoc
          have hnn : (0 : ℤ) ≤ Nat.fib (D - (2 * (x - 1) + 1)) := Nat.cast_nonneg _
          zify; linarith
        have hh0_le : h₀ ≤ x - 1 := by
          dsimp only [h₀]; simp only [heq3, ↓reduceIte]
          split_ifs with hLodd
          · omega
          · rcases Nat.even_or_odd L with ⟨kL, hkL⟩ | hodd
            · rcases hx_even with ⟨kx, hkx⟩; omega
            · exact False.elim (hLodd hodd)
        exact hstep_le.trans (hodd_mono h₀ (x - 1) hh0_odd hx1_odd hh0_le (by omega))
    · -- x is odd and L ≤ x, 2*x ≤ D
      have hh0_le : h₀ ≤ x := by
        dsimp only [h₀]; simp only [heq3, ↓reduceIte]
        split_ifs with hLodd
        · omega
        · have hne : L ≠ x := fun h ↦ hLodd (h ▸ hx_odd)
          omega
      exact hodd_mono h₀ x hh0_odd hx_odd hh0_le (by omega)

/-! ### Part 3: Special Cases (`lem:special1` and `lem:fix_sharp`) -/

/-- The mixed 1/2-arm spider tree on `Fin n` with center `0` of degree `Δ`, `n - Δ - 1` arms of
length `2`, and `2 * Δ + 1 - n` leaf arms of length `1` (valid for `Δ + 1 ≤ n ≤ 2 * Δ + 1`).
This is the extremal tree of Figure `fig:exectFix2` (`main.tex:993-996`, `main.tex:1052-1055`). -/
@[expose]
def spider12Graph (n Δ : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    (u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ Δ) ∨
    (v.val = 0 ∧ 1 ≤ u.val ∧ u.val ≤ Δ) ∨
    (0 < Δ ∧ 1 ≤ u.val ∧ u.val ≤ n - Δ - 1 ∧ v.val = Δ + u.val) ∨
    (0 < Δ ∧ 1 ≤ v.val ∧ v.val ≤ n - Δ - 1 ∧ u.val = Δ + v.val)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;> omega⟩

instance instDecidableRelSpider12GraphAdj (n Δ : ℕ) : DecidableRel (spider12Graph n Δ).Adj :=
  fun u v ↦ by
    change Decidable ((u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ Δ) ∨
      (v.val = 0 ∧ 1 ≤ u.val ∧ u.val ≤ Δ) ∨
      (0 < Δ ∧ 1 ≤ u.val ∧ u.val ≤ n - Δ - 1 ∧ v.val = Δ + u.val) ∨
      (0 < Δ ∧ 1 ≤ v.val ∧ v.val ≤ n - Δ - 1 ∧ u.val = Δ + v.val))
    infer_instance

/-- Properties of `spider12Graph n Δ`: it is a tree of maximum degree `Δ`
with $|E_{fix}| = \mathrm{spiderBinomSum}(n - \Delta - 1, \lfloor \Delta / 2 \rfloor)$. -/
theorem spider12Graph_spec {n Δ : ℕ} (hD1 : 1 ≤ Δ) (hlo : Δ + 1 ≤ n) (hhi : n ≤ 2 * Δ) :
    (spider12Graph n Δ).IsTree ∧
    (spider12Graph n Δ).maxDegree = Δ ∧
    (eFix (spider12Graph n Δ)).card = spiderBinomSum (n - Δ - 1) (Δ / 2) := by
  classical
  let G := spider12Graph n Δ
  let v0 : Fin n := ⟨0, by omega⟩
  have : Nonempty (Fin n) := ⟨v0⟩
  have hT : G.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
    · have h0 : ∀ x : Fin n, G.Reachable v0 x := fun x ↦ by
        by_cases hx0 : x.val = 0
        · have : x = v0 := Fin.ext hx0; rw [this]
        · by_cases hxD : x.val ≤ Δ
          · exact Adj.reachable (Or.inl ⟨rfl, by omega, hxD⟩)
          · let p : Fin n := ⟨x.val - Δ, by omega⟩
            have h1 : G.Adj v0 p := Or.inl ⟨rfl, by dsimp [p]; omega, by dsimp [p]; omega⟩
            have h2 : G.Adj p x := Or.inr (Or.inr (Or.inl
              ⟨by omega, by dsimp [p]; omega, by dsimp [p]; omega, by dsimp [p]; omega⟩))
            exact h1.reachable.trans h2.reachable
      exact (h0 a).symm.trans (h0 b)
    · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
      have hcardE : Fintype.card G.edgeSet = G.edgeFinset.card := by
        convert Fintype.card_coe G.edgeFinset using 1
        refine Fintype.card_congr
          ⟨fun e ↦ ⟨e.val, SimpleGraph.mem_edgeFinset.mpr e.prop⟩,
           fun e ↦ ⟨e.val, SimpleGraph.mem_edgeFinset.mp e.prop⟩,
           fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [hcardE]
      have hcard : G.edgeFinset.card = n - 1 := by
        let pe : Fin (n - 1) → Sym2 (Fin n) := fun i ↦
          if i.val < Δ then
            s(v0, ⟨i.val + 1, by omega⟩)
          else
            s(⟨i.val + 1 - Δ, by omega⟩, ⟨i.val + 1, by omega⟩)
        suffices h : Fintype.card (Fin (n - 1)) = G.edgeFinset.card by simpa using h.symm
        refine Finset.card_bij (fun i _ ↦ pe i) ?_ ?_ ?_
        · intro i _
          rw [SimpleGraph.mem_edgeFinset]; dsimp only [pe]
          split_ifs with h1
          · exact Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩
          · exact Or.inr (Or.inr (Or.inl
              ⟨by omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩))
        · intro i₁ _ i₂ _ heq
          dsimp only [pe] at heq
          split_ifs at heq with h1 h2 <;>
          · rcases Sym2.eq_iff.mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
            · have v1 := congrArg Fin.val e1; have v2 := congrArg Fin.val e2
              dsimp [v0] at v1 v2; apply Fin.ext; omega
        · intro e he
          rw [SimpleGraph.mem_edgeFinset] at he
          induction e using Sym2.ind with
          | _ u v =>
            change G.Adj u v at he
            rcases he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨_, h1, h2, h3⟩ | ⟨_, h1, h2, h3⟩
            · refine ⟨⟨v.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
              dsimp only [pe]; simp only [show v.val - 1 < Δ by omega, ↓reduceIte]
              congr 1 <;> apply Fin.ext <;> dsimp [v0] <;> omega
            · refine ⟨⟨u.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
              dsimp only [pe]; simp only [show u.val - 1 < Δ by omega, ↓reduceIte]
              rw [Sym2.eq_swap]; congr 1 <;> apply Fin.ext <;> dsimp [v0] <;> omega
            · refine ⟨⟨v.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
              dsimp only [pe]; simp only [show ¬v.val - 1 < Δ by omega, ↓reduceIte]
              congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
            · refine ⟨⟨u.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
              dsimp only [pe]; simp only [show ¬u.val - 1 < Δ by omega, ↓reduceIte]
              rw [Sym2.eq_swap]; congr 1 <;> apply Fin.ext <;> dsimp only <;> omega
      omega
  have hdeg0 : G.degree v0 = Δ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    suffices h : (Finset.range Δ).card = (G.neighborFinset v0).card by simpa using h.symm
    refine Finset.card_bij (fun i hi ↦ ⟨i + 1, by rw [Finset.mem_range] at hi; omega⟩) ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi
      exact (SimpleGraph.mem_neighborFinset G v0 _).mpr
        (Or.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩)
    · intro _ _ _ _ e; have := congrArg Fin.val e; dsimp only at this; omega
    · intro w hw
      have hadj := (SimpleGraph.mem_neighborFinset G v0 w).mp hw
      rcases hadj with ⟨_, h1, h2⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, _, _, h3⟩
      · exact ⟨w.val - 1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
      all_goals dsimp [v0] at *; omega
  have hdeg_le2 : ∀ x : Fin n, x ≠ v0 → G.degree x ≤ 2 := by
    intro x hxv
    have hxne : x.val ≠ 0 := fun e ↦ hxv (Fin.ext e)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let p₁ : Fin n := if x.val ≤ Δ then v0 else ⟨x.val - Δ, by omega⟩
    let p₂ : Fin n := if hlt : Δ + x.val < n then ⟨Δ + x.val, hlt⟩ else v0
    have hsub : G.neighborFinset x ⊆ {p₁, p₂} := by
      intro y hy
      have hadj := (SimpleGraph.mem_neighborFinset G x y).mp hy
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hadj with ⟨h1, _, _⟩ | ⟨h1, h2, h3⟩ | ⟨_, h1, h2, h3⟩ | ⟨_, h1, h2, h3⟩
      · omega
      · left; apply Fin.ext; simp only [p₁, h3, ↓reduceIte, v0]; omega
      · right; have hlt : Δ + x.val < n := by omega
        apply Fin.ext; simp only [p₂, hlt, ↓reduceDIte]; omega
      · left; have hgt : ¬x.val ≤ Δ := by omega
        apply Fin.ext; simp only [p₁, hgt, ↓reduceIte]; omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hdist2 : ∀ x : Fin n, G.dist v0 x ≤ 2 := fun x ↦ by
    by_cases hx0 : x.val = 0
    · have : x = v0 := Fin.ext hx0; rw [this]; simp
    · by_cases hxD : x.val ≤ Δ
      · have h1 : G.Adj v0 x := Or.inl ⟨rfl, by omega, hxD⟩
        exact (SimpleGraph.dist_le (Walk.cons h1 Walk.nil)).trans (by simp)
      · let p : Fin n := ⟨x.val - Δ, by omega⟩
        have h1 : G.Adj v0 p := Or.inl ⟨rfl, by dsimp [p]; omega, by dsimp [p]; omega⟩
        have h2 : G.Adj p x := Or.inr (Or.inr (Or.inl
          ⟨by omega, by dsimp [p]; omega, by dsimp [p]; omega, by dsimp [p]; omega⟩))
        exact SimpleGraph.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
  have hmaxD : G.maxDegree = Δ := by
    have hge : Δ ≤ G.maxDegree := by have := G.degree_le_maxDegree v0; omega
    have hle : G.maxDegree ≤ Δ := by
      obtain ⟨x, hx⟩ := G.exists_maximal_degree_vertex
      rw [hx]
      by_cases hxv : x = v0
      · rw [hxv, hdeg0]
      · by_cases hD2 : 2 ≤ Δ
        · exact (hdeg_le2 x hxv).trans hD2
        · have := G.degree_lt_card_verts x
          simp only [Fintype.card_fin] at this
          omega
    omega
  have hefix : (eFix G).card = spiderBinomSum (n - Δ - 1) (Δ / 2) := by
    rw [card_eFix_eq_spiderBinomSum_of_dist_le_two hT v0 hdist2 hdeg_le2, hdeg0, Fintype.card_fin]
  exact ⟨hT, hmaxD, hefix⟩

/-- Unified upper bound for ALL finite trees with $n \le 2 \Delta$ (equivalently
$\Delta > (n - 1) / 2$):
$|E_{fix}(T)| \le \sum_{i = 0}^{\lfloor \Delta / 2 \rfloor} \binom{n - \Delta - 1}{i}$. -/
theorem card_eFix_le_spiderBinomSum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree)
    (hbig : Fintype.card V ≤ 2 * G.maxDegree) :
    (eFix G).card ≤ spiderBinomSum (Fintype.card V - G.maxDegree - 1) (G.maxDegree / 2) := by
  classical
  suffices ∀ n : ℕ, ∀ {W : Type _} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj], H.IsTree → Fintype.card W = n →
      n ≤ 2 * H.maxDegree →
      (eFix H).card ≤ spiderBinomSum (n - H.maxDegree - 1) (H.maxDegree / 2) from
    this (Fintype.card V) G hT rfl hbig
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ H _ hH hcard hle2D
    have : Nonempty W := hH.connected.nonempty
    by_cases hD2 : H.maxDegree ≤ 2
    · obtain ⟨e⟩ := hH.nonempty_iso_pathGraph_of_degree_le_two
        (fun x ↦ (H.degree_le_maxDegree x).trans hD2)
      rw [Iso.card_eFix_eq e, hcard]
      have hn_pos : 0 < n := hcard ▸ Fintype.card_pos_iff.mpr hH.connected.nonempty
      have hD_ge1 : 1 ≤ H.maxDegree := by omega
      by_cases hD1 : H.maxDegree = 1
      · have hn2 : n = 2 := by
          obtain ⟨v, hv⟩ := H.exists_maximal_degree_vertex
          have := H.degree_lt_card_verts v; omega
        subst hn2; rw [hD1, cor_path (by omega)]; decide
      · have hD_eq2 : H.maxDegree = 2 := by omega
        rw [hD_eq2]
        have hn_ge3 : 3 ≤ n := by
          obtain ⟨v, hv⟩ := H.exists_maximal_degree_vertex
          have := H.degree_lt_card_verts v; omega
        have hn_cases : n = 3 ∨ n = 4 := by omega
        rcases hn_cases with rfl | rfl <;> (rw [cor_path (by omega)]; decide)
    · obtain ⟨root, hroot'⟩ := H.exists_maximal_degree_vertex
      have hroot : H.degree root = H.maxDegree := hroot'.symm
      have hD3 : 3 ≤ H.maxDegree := by omega
      have hcard_ge : H.maxDegree + 1 ≤ n := by
        have := H.degree_lt_card_verts root; omega
      by_cases hdeep : ∃ x : W, 3 ≤ H.dist root x
      · obtain ⟨x₀, hx₀⟩ := hdeep
        obtain ⟨v, w, hvw, hv1, hwr, hdw, hv_max, hchild⟩ :=
          exists_max_dist_leaf_and_parent hH root ⟨x₀, by omega⟩
        have hdv3 : 3 ≤ H.dist root v := hx₀.trans (hv_max x₀)
        have hdw2 : 2 ≤ H.dist root w := by omega
        have hrv_ne : root ≠ v := fun h ↦ by subst h; simp at hdv3
        have hrw_ne : root ≠ w := hwr.symm
        have hrv_nadj : ¬H.Adj root v := fun h ↦ by
          have := SimpleGraph.dist_eq_one_iff_adj.mpr h; omega
        have hrw_nadj : ¬H.Adj root w := fun h ↦ by
          have := SimpleGraph.dist_eq_one_iff_adj.mpr h; omega
        have hcard_Tv : Fintype.card ({v}ᶜ : Set W) = n - 1 := by
          have h1 : Fintype.card ({v}ᶜ : Set W) = (Finset.univ.erase v).card := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr
              ⟨fun x ↦ ⟨x.val, Finset.mem_erase.mpr ⟨x.prop, Finset.mem_univ _⟩⟩,
               fun x ↦ ⟨x.val, (Finset.mem_erase.mp x.prop).1⟩,
               fun _ ↦ rfl, fun _ ↦ rfl⟩
          rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
        have hD_Tv : (H.induce ({v}ᶜ : Set W)).maxDegree = H.maxDegree :=
          maxDegree_induce_compl_singleton_eq hroot hrv_ne hrv_nadj
        have hTv_tree : (H.induce ({v}ᶜ : Set W)).IsTree := isTree_induce_compl_singleton hH hv1
        by_cases hdw3 : 3 ≤ H.degree w
        · have hgt := card_inner_lt_card_leaf_of_children_leaves hH hwr hdw3 hchild
          rw [lem_rem hvw hv1 hgt]
          have hih := ih (n - 1) (by omega) (H.induce ({v}ᶜ : Set W)) hTv_tree hcard_Tv
            (by rw [hD_Tv]; omega)
          rw [hD_Tv] at hih
          exact hih.trans (spiderBinomSum_mono_left (by omega))
        · have hdw_eq2 : H.degree w = 2 := by
            obtain ⟨p, ⟨hwp, hdp⟩, _⟩ := exists_unique_parent_of_ne_root hH root w hwr
            have hvp : v ≠ p := fun h ↦ by rw [h] at hdw; omega
            have h2 : 2 ≤ H.degree w := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              have hsub : ({v, p} : Finset W) ⊆ H.neighborFinset w := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rw [SimpleGraph.mem_neighborFinset]
                rcases hz with rfl | rfl
                · exact hvw.symm
                · exact hwp
              exact (Finset.card_pair hvp).symm ▸ Finset.card_le_card hsub
            omega
          obtain ⟨u, ⟨hwu, _⟩, _⟩ := exists_unique_parent_of_ne_root hH root w hwr
          have hvu : v ≠ u := fun h ↦ by rw [h] at hdw; omega
          have h3p := lem_3path hvw hwu hvu hv1 hdw_eq2
          have hTw_tree : (H.induce (({v, w} : Set W)ᶜ)).IsTree :=
            isTree_induce_compl_pair hH hvw hv1 hdw_eq2
          have hcard_Tw : Fintype.card (↑(({v, w} : Set W)ᶜ)) = n - 2 := by
            have h1 : Fintype.card (↑(({v, w} : Set W)ᶜ)) = (Finset.univ \ {v, w}).card := by
              rw [← Fintype.card_coe]
              exact Fintype.card_congr
                ⟨fun x ↦ ⟨x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ by
                    rcases Finset.mem_insert.mp hm with h | h
                    · exact x.prop (Or.inl h)
                    · exact x.prop (Or.inr (Finset.mem_singleton.mp h))⟩⟩,
                 fun x ↦ ⟨x.val, fun hm ↦ (Finset.mem_sdiff.mp x.prop).2 (by
                    rcases hm with h | h
                    · exact Finset.mem_insert.mpr (Or.inl h)
                    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))⟩,
                 fun _ ↦ rfl, fun _ ↦ rfl⟩
            rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Finset.card_pair hvw.ne, hcard]
          have hD_Tw : (H.induce (({v, w} : Set W)ᶜ)).maxDegree = H.maxDegree :=
            maxDegree_induce_compl_pair_eq hroot hrv_ne hrw_ne hrv_nadj hrw_nadj
          have hih1 := ih (n - 1) (by omega) (H.induce ({v}ᶜ : Set W)) hTv_tree hcard_Tv
            (by rw [hD_Tv]; omega)
          have hih2 := ih (n - 2) (by omega) (H.induce (({v, w} : Set W)ᶜ)) hTw_tree hcard_Tw
            (by rw [hD_Tw]; omega)
          rw [hD_Tv] at hih1; rw [hD_Tw] at hih2
          have hn_ge3 : H.maxDegree + 3 ≤ n := by
            let S : Finset W := insert root (insert w (insert v (H.neighborFinset root)))
            have hcardS : S.card = H.maxDegree + 3 := by
              have hv_not : v ∉ H.neighborFinset root := fun hm ↦
                hrv_nadj ((SimpleGraph.mem_neighborFinset H root v).mp hm)
              have hw_not : w ∉ insert v (H.neighborFinset root) := by
                simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or]
                exact ⟨hvw.ne.symm, hrw_nadj⟩
              have hr_not : root ∉ insert w (insert v (H.neighborFinset root)) := by
                simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or]
                exact ⟨hrw_ne, hrv_ne, H.loopless.irrefl root⟩
              rw [Finset.card_insert_of_notMem hr_not, Finset.card_insert_of_notMem hw_not,
                Finset.card_insert_of_notMem hv_not,
                SimpleGraph.card_neighborFinset_eq_degree, hroot]
            have hle : S.card ≤ Fintype.card W := Finset.card_le_univ S
            omega
          have hcomb := spiderBinomSum_pred_add_pred_pred_le
            (b := n - H.maxDegree - 1) (k := H.maxDegree / 2) (by omega) (by omega)
          have e1 : n - 1 - H.maxDegree - 1 = n - H.maxDegree - 1 - 1 := by omega
          have e2 : n - 2 - H.maxDegree - 1 = n - H.maxDegree - 1 - 2 := by omega
          rw [e1] at hih1; rw [e2] at hih2
          omega
      · push Not at hdeep
        have hdist2 : ∀ x : W, H.dist root x ≤ 2 := fun x ↦ by have := hdeep x; omega
        by_cases hex3 : ∃ z : W, z ≠ root ∧ 3 ≤ H.degree z
        · obtain ⟨z, hzr, hdz3⟩ := hex3
          have hdz_eq1 : H.dist root z = 1 := by
            have hpos : 1 ≤ H.dist root z := by
              by_contra h0
              rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp
                  (by omega : H.dist root z = 0) with h | h
              · exact hzr h.symm
              · exact h (hH.connected root z)
            have hne2 : H.dist root z ≠ 2 := by
              intro hd2
              obtain ⟨p, ⟨hzp, _⟩, hp_uniq⟩ := exists_unique_parent_of_ne_root hH root z hzr
              have hnf : H.neighborFinset z = {p} := by
                ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
                constructor
                · intro hzy
                  rcases hH.dist_eq_dist_add_one_of_adj root hzy with h1 | h2
                  · exact hp_uniq y ⟨hzy, h1.symm⟩
                  · have := hdist2 y; omega
                · rintro rfl; exact hzp
              have : H.degree z = 1 := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
              omega
            have := hdist2 z; omega
          have hchild_z : ∀ y : W, H.Adj z y → H.dist root y = H.dist root z + 1 →
              H.degree y = 1 := by
            intro y hzy hdy
            have hyr : y ≠ root := fun h ↦ by subst h; simp at hdy
            obtain ⟨py, ⟨hyp, _⟩, hpy_uniq⟩ := exists_unique_parent_of_ne_root hH root y hyr
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            have hnf : H.neighborFinset y = {py} := by
              ext t; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
              constructor
              · intro hyt
                rcases hH.dist_eq_dist_add_one_of_adj root hyt with h1 | h2
                · exact hpy_uniq t ⟨hyt, h1.symm⟩
                · have := hdist2 t; omega
              · rintro rfl; exact hyp
            rw [hnf, Finset.card_singleton]
          have hgt := card_inner_lt_card_leaf_of_children_leaves hH hzr hdz3 hchild_z
          obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp (by omega :
            0 < ((H.neighborFinset z).filter (IsLeaf H)).card)
          rcases Finset.mem_filter.mp hv_mem with ⟨hv_nbr, hv_leaf⟩
          have hzv : H.Adj z v := (SimpleGraph.mem_neighborFinset H z v).mp hv_nbr
          have hv1 : H.degree v = 1 := isLeaf_iff.mp hv_leaf
          have hvr : v ≠ root := fun h ↦ by subst h; omega
          have hdv2 : H.dist root v = 2 := by
            rcases hH.dist_eq_dist_add_one_of_adj root hzv with h1 | h2
            · exfalso
              have h0 : H.dist root v = 0 := by omega
              rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0 with h | h
              · exact hvr h.symm
              · exact h (hH.connected root v)
            · omega
          have hrv_nadj : ¬H.Adj root v := fun h ↦ by
            have := SimpleGraph.dist_eq_one_iff_adj.mpr h; omega
          rw [lem_rem hzv.symm hv1 hgt]
          have hcard_Tv : Fintype.card ({v}ᶜ : Set W) = n - 1 := by
            have h1 : Fintype.card ({v}ᶜ : Set W) = (Finset.univ.erase v).card := by
              rw [← Fintype.card_coe]
              exact Fintype.card_congr
                ⟨fun x ↦ ⟨x.val, Finset.mem_erase.mpr ⟨x.prop, Finset.mem_univ _⟩⟩,
                 fun x ↦ ⟨x.val, (Finset.mem_erase.mp x.prop).1⟩,
                 fun _ ↦ rfl, fun _ ↦ rfl⟩
            rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
          have hD_Tv : (H.induce ({v}ᶜ : Set W)).maxDegree = H.maxDegree :=
            maxDegree_induce_compl_singleton_eq hroot hvr.symm hrv_nadj
          have hih := ih (n - 1) (by omega) (H.induce ({v}ᶜ : Set W))
            (isTree_induce_compl_singleton hH hv1) hcard_Tv (by rw [hD_Tv]; omega)
          rw [hD_Tv] at hih
          exact hih.trans (spiderBinomSum_mono_left (by omega))
        · push Not at hex3
          have hstar : ∀ z : W, z ≠ root → H.degree z ≤ 2 := fun z hzr ↦ by
            have := hex3 z hzr; omega
          rw [card_eFix_eq_spiderBinomSum_of_dist_le_two hH root hdist2 hstar, hcard, hroot]

/-- **Lemma `lem:special1`** (`main.tex:988-991`): For every finite tree $T$ with $n \ge 4$ and
$\Delta \ge n - \lceil n / 3 \rceil$, $|E_{fix}(T)| \le 2^{n - \Delta - 1}$, and this bound is
sharp (attained by `spider12Graph n Δ` for every $n \ge 4$ and
$n - \lceil n / 3 \rceil \le \Delta \le n - 1$). -/
theorem lem_special1 :
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      G.IsTree → 4 ≤ Fintype.card V → Fintype.card V - (Fintype.card V + 2) / 3 ≤ G.maxDegree →
      (eFix G).card ≤ 2 ^ (Fintype.card V - G.maxDegree - 1)) ∧
    (∀ n Δ : ℕ, 4 ≤ n → n - (n + 2) / 3 ≤ Δ → Δ ≤ n - 1 →
      ∃ T : SimpleGraph (Fin n), ∃ _ : DecidableRel T.Adj,
        T.IsTree ∧ T.maxDegree = Δ ∧ (eFix T).card = 2 ^ (n - Δ - 1)) := by
  refine ⟨fun hT _ _ ↦ lem_firstBoundF hT, fun n Δ hn4 hlo hhi ↦ ?_⟩
  refine ⟨spider12Graph n Δ, inferInstance, ?_⟩
  obtain ⟨hT, hD, hefix⟩ := spider12Graph_spec (n := n) (Δ := Δ) (by omega) (by omega) (by omega)
  refine ⟨hT, hD, ?_⟩
  rw [hefix, spiderBinomSum_eq_two_pow_of_le (by omega)]

/-- **Lemma `lem:fix_sharp`** (`main.tex:1018-1023`): For every finite tree $T$ with
$n - \lceil n / 3 \rceil > \Delta > (n - 1) / 2$ (equivalently $n \le 2\Delta$ and
$\Delta < n - \lceil n / 3 \rceil$),
$|E_{fix}(T)| \le \sum_{i = 0}^{\lfloor \Delta / 2 \rfloor} \binom{n - \Delta - 1}{i}$,
and this bound is sharp (attained by `spider12Graph n Δ` for every valid pair $(n, \Delta)$). -/
theorem lem_fix_sharp :
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
      G.IsTree → Fintype.card V ≤ 2 * G.maxDegree →
      G.maxDegree < Fintype.card V - (Fintype.card V + 2) / 3 →
      (eFix G).card ≤ ∑ i ∈ Finset.range (G.maxDegree / 2 + 1),
        (Fintype.card V - G.maxDegree - 1).choose i) ∧
    (∀ n Δ : ℕ, n ≤ 2 * Δ → Δ < n - (n + 2) / 3 →
      ∃ T : SimpleGraph (Fin n), ∃ _ : DecidableRel T.Adj,
        T.IsTree ∧ T.maxDegree = Δ ∧
        (eFix T).card = ∑ i ∈ Finset.range (Δ / 2 + 1), (n - Δ - 1).choose i) := by
  refine ⟨fun hT hbig _ ↦ card_eFix_le_spiderBinomSum hT hbig, fun n Δ hbig hlt ↦ ?_⟩
  refine ⟨spider12Graph n Δ, inferInstance, ?_⟩
  obtain ⟨hT, hD, hefix⟩ := spider12Graph_spec (n := n) (Δ := Δ) (by omega) (by omega) (by omega)
  exact ⟨hT, hD, hefix⟩

end Papers.arxiv_2312_13769
