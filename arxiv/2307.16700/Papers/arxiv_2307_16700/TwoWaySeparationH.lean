module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, Luca Prigioniero,
   "Forgetting 1-Limited Automata", arXiv:2307.16700, https://arxiv.org/abs/2307.16700, DOI:
   https://doi.org/10.4204/EPTCS.388.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2307_16700.Defs
public import Papers.arxiv_2307_16700.Landau

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring
import Papers.arxiv_2307_16700.Fooling
import Papers.arxiv_2307_16700.SweepDivisibility

/-!
# Candidate Separation Language `H_{n, ℓ}`, Footnote (line 1120), and Theorem 11 (Section 6)

This module formalizes the second half of Section 6 of `arXiv:2307.16700`:

- `langH`: the candidate separation language
  `H_{n, ℓ} = { u b^n v | u ∈ (a + b)* a, v ∈ (a + b)*, |u|_a mod n = 0, |u| mod ℓ = 0 }`.
- `langH_oneWayNFA_lowerbound`: **Footnote (line 1120)** — for all `n, ℓ > 0`, every `1NFA`
  accepting `langH n ℓ` requires at least `n * ℓ` states.
- `langH_landau_dfla`: **Theorem 11 (line 1073)** — for every `n > 1`, `langH n (landau n)` is
  accepted by a deterministic forgetting 1-limited automaton (`D-F-1-LA`) with at most `3 * n + 2`
  (`O(n)`) states.
-/

public section

namespace Papers.arxiv_2307_16700

/-- Candidate separation language
`H_{n, ℓ} = { u b^n v | u ∈ (a + b)* a, v ∈ (a + b)*, |u|_a mod n = 0, |u| mod ℓ = 0 }`
(line 1067 of `arXiv:2307.16700`). -/
def langH (n ℓ : ℕ) : Language BinSym :=
  { w | ∃ u v : List BinSym,
    w = u ++ List.replicate n .b ++ v ∧
    (∃ u₀ : List BinSym, u = u₀ ++ [.a]) ∧
    n ∣ u.count .a ∧ ℓ ∣ u.length }

/-- Membership characterization for `langH n ℓ`. -/
theorem mem_langH_iff {n ℓ : ℕ} {w : List BinSym} :
    w ∈ langH n ℓ ↔
      ∃ u v : List BinSym,
        w = u ++ List.replicate n .b ++ v ∧
        (∃ u₀ : List BinSym, u = u₀ ++ [.a]) ∧
        n ∣ u.count .a ∧ ℓ ∣ u.length :=
  Iff.rfl

/-- **Footnote (line 1120)**: for every `n, ℓ > 0`, every `1NFA` accepting `langH n ℓ` has at
least `n * ℓ` states (via `X' = { (x_{ij}, y_{ij} b^n) }`). -/
theorem langH_oneWayNFA_lowerbound {Q : Type*} [Fintype Q] {n ℓ : ℕ}
    (hn : 0 < n) (hℓ : 0 < ℓ) (N : NFA BinSym Q) (hN : N.accepts = langH n ℓ) :
    n * ℓ ≤ Fintype.card Q := by
  let H : ℕ := (n + 2) * ℓ
  have hH_ge : ℓ + n ≤ H := by
    have h1 : ℓ + ℓ * n = ℓ * (n + 1) := by ring
    have h2 : ℓ * (n + 1) ≤ ℓ * (n + 2) := Nat.mul_le_mul_left ℓ (by omega)
    have h3 : ℓ * (n + 2) = H := Nat.mul_comm _ _
    have hln : n ≤ ℓ * n := Nat.le_mul_of_pos_left n hℓ
    omega
  have hH_dvd : ℓ ∣ H := ⟨n + 2, Nat.mul_comm _ _⟩
  let x : Fin ℓ × Fin n → List BinSym := fun ⟨i, j⟩ =>
    List.replicate j.val .a ++ List.replicate (H + (i.val + 1) - j.val) .b
  let y : Fin ℓ × Fin n → List BinSym := fun ⟨i, j⟩ =>
    List.replicate (H - (i.val + 1) - n + j.val) .b ++ List.replicate (n - j.val) .a ++
      List.replicate n .b
  have hsplit_eq : ∀ (p₁ p₂ : Fin ℓ × Fin n),
      x p₁ ++ y p₂ ∈ langH n ℓ →
        n ∣ (p₁.2.val + (n - p₂.2.val)) ∧
        ℓ ∣ (p₁.2.val + (H + (p₁.1.val + 1) - p₁.2.val) +
          (H - (p₂.1.val + 1) - n + p₂.2.val) + (n - p₂.2.val)) := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨u, v, hw, ⟨u₀, hu0⟩, hna, hℓu⟩
    have hj1 := j₁.isLt; have hj2 := j₂.isLt
    have hi1 := i₁.isLt; have hi2 := i₂.isLt
    set m1 := H + (i₁.val + 1) - j₁.val
    set m2 := H - (i₂.val + 1) - n + j₂.val
    set k := j₁.val + m1 + m2 + (n - j₂.val)
    have hpref : x (i₁, j₁) ++ y (i₂, j₂) =
        (List.replicate j₁.val .a ++ List.replicate (m1 + m2) .b ++
          List.replicate (n - j₂.val) .a) ++ List.replicate n .b := by
      simp only [x, y, m1, m2, List.append_assoc]
      congr 1; rw [← List.append_assoc, ← List.replicate_add]
    have hu_len_pos : 0 < u.length := by rw [hu0, List.length_append]; simp
    have hu_last : (x (i₁, j₁) ++ y (i₂, j₂))[u.length - 1]'(by
        rw [hw, List.length_append, List.length_append, List.length_replicate]; omega) = .a := by
      have h1 : (u ++ List.replicate n .b ++ v)[u.length - 1]'(by
          simp only [List.length_append, List.length_replicate]; omega) =
          u[u.length - 1]'(by omega) := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by omega)]
      have h2 : u[u.length - 1]'(by omega) = .a := by
        rw [← Option.some_inj, ← List.getElem?_eq_getElem (by omega), hu0, List.length_append,
          List.length_singleton, Nat.add_sub_cancel, List.getElem?_append_right le_rfl]
        simp
      simpa [hw] using h1.trans h2
    have hu_next : (x (i₁, j₁) ++ y (i₂, j₂))[u.length]'(by
        rw [hw, List.length_append, List.length_append, List.length_replicate]; omega) = .b := by
      have h1 : (u ++ List.replicate n .b ++ v)[u.length]'(by
          simp only [List.length_append, List.length_replicate]; omega) =
          (List.replicate n .b)[0]'(by simp [hn]) := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right le_rfl]
        simp
      simpa [hw] using h1
    have hget : ∀ (t : ℕ) (ht : t < (x (i₁, j₁) ++ y (i₂, j₂)).length),
        (x (i₁, j₁) ++ y (i₂, j₂))[t]'ht =
          if t < j₁.val then .a
          else if t < j₁.val + (m1 + m2) then .b
          else if t < k then .a
          else .b := by
      intro t ht
      have hrew : (x (i₁, j₁) ++ y (i₂, j₂))[t]'ht =
          ((List.replicate j₁.val .a ++ List.replicate (m1 + m2) .b ++
            List.replicate (n - j₂.val) .a) ++ List.replicate n .b)[t]'(by
              rw [← hpref]; exact ht) := by
        congr 1
      rw [hrew]
      by_cases h1 : t < j₁.val
      · rw [ite_eq_left h1]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_replicate]
      · rw [ite_eq_right h1]
        by_cases h2 : t < j₁.val + (m1 + m2)
        · rw [ite_eq_left h2]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega), List.getElem_replicate]
        · rw [ite_eq_right h2]
          by_cases h3 : t < k
          · rw [ite_eq_left h3]
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega), List.getElem_replicate]
          · rw [ite_eq_right h3]
            rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
    rw [hget] at hu_last hu_next
    have hu_eq_k : u.length = k := by
      by_cases hc1 : u.length - 1 < j₁.val
      · by_cases hlt : u.length < j₁.val
        · rw [ite_eq_left hlt] at hu_next; cases hu_next
        · have heq_j : u.length = j₁.val := by omega
          have hu_eq : u = List.replicate j₁.val .a := by
            have ht := congrArg (List.take j₁.val) (hw.symm.trans hpref)
            rw [List.append_assoc, List.take_left' heq_j] at ht
            rw [List.append_assoc, List.append_assoc,
              List.take_left' (List.length_replicate)] at ht
            exact ht
          rw [hu_eq] at hna
          simp only [List.count_replicate, beq_self_eq_true, ↓reduceIte] at hna
          have := Nat.le_of_dvd (by omega) hna
          omega
      · rw [ite_eq_right hc1] at hu_last
        by_cases hc2 : u.length - 1 < j₁.val + (m1 + m2)
        · rw [ite_eq_left hc2] at hu_last; cases hu_last
        · rw [ite_eq_right hc2] at hu_last
          by_cases hc3 : u.length - 1 < k
          · by_cases hlt : u.length < k
            · have h1 : ¬ u.length < j₁.val := by omega
              have h2 : ¬ u.length < j₁.val + (m1 + m2) := by omega
              rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hlt] at hu_next
              cases hu_next
            · omega
          · rw [ite_eq_right hc3] at hu_last; cases hu_last
    have hu_eq : u = List.replicate j₁.val .a ++ List.replicate (m1 + m2) .b ++
        List.replicate (n - j₂.val) .a := by
      have ht := congrArg (List.take k) (hw.symm.trans hpref)
      rw [List.append_assoc, List.take_left' hu_eq_k] at ht
      rw [List.take_left' (by simp [k]; omega)] at ht
      exact ht
    rw [hu_eq] at hna
    have hba : (BinSym.b == BinSym.a) = false := rfl
    simp only [List.count_append, List.count_replicate, beq_self_eq_true, hba,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hna
    exact ⟨hna, by simpa [hu_eq_k, k, m1, m2] using hℓu⟩
  have hle := nfa_card_ge_of_foolingSet N hN x y
    (fun ⟨i, j⟩ => by
      have hi := i.isLt; have hj := j.isLt
      let u := x (i, j) ++ List.replicate (H - (i.val + 1) - n + j.val) .b ++
        List.replicate (n - j.val) .a
      refine ⟨u, [], ?_, ?_, ?_, ?_⟩
      · simp [u, x, y, List.append_assoc]
      · refine ⟨x (i, j) ++ List.replicate (H - (i.val + 1) - n + j.val) .b ++
            List.replicate (n - j.val - 1) .a, ?_⟩
        have hpos : n - j.val = (n - j.val - 1) + 1 := by omega
        dsimp only [u]; rw [hpos, List.replicate_succ', ← List.append_assoc]; simp
      · have hba : (BinSym.b == BinSym.a) = false := rfl
        simp only [u, x, List.count_append, List.count_replicate, beq_self_eq_true, hba,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [show j.val + (n - j.val) = n by omega]
      · simp only [u, x, List.length_append, List.length_replicate]
        have h2H : j.val + (H + (i.val + 1) - j.val) + (H - (i.val + 1) - n + j.val) +
            (n - j.val) = 2 * H := by omega
        rw [h2H]; exact dvd_mul_of_dvd_right hH_dvd 2)
    (fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne => by
      have hj1 := j₁.isLt; have hj2 := j₂.isLt
      have hi1 := i₁.isLt; have hi2 := i₂.isLt
      by_cases hj_eq : j₁ = j₂
      · subst hj_eq
        have hi_ne : i₁.val ≠ i₂.val := fun h => hne (Prod.ext (Fin.ext h) rfl)
        rcases lt_or_gt_of_ne hi_ne with hlt | hgt
        · right
          intro hmem
          have hdvd := (hsplit_eq (i₂, j₁) (i₁, j₁) hmem).2
          have heq : j₁.val + (H + (i₂.val + 1) - j₁.val) + (H - (i₁.val + 1) - n + j₁.val) +
              (n - j₁.val) = 2 * H + (i₂.val - i₁.val) := by omega
          rw [heq] at hdvd
          have hdiff_dvd : ℓ ∣ (i₂.val - i₁.val) := by
            have := Nat.dvd_sub hdvd (dvd_mul_of_dvd_right hH_dvd 2); simpa using this
          have := Nat.le_of_dvd (by omega) hdiff_dvd; omega
        · left
          intro hmem
          have hdvd := (hsplit_eq (i₁, j₁) (i₂, j₁) hmem).2
          have heq : j₁.val + (H + (i₁.val + 1) - j₁.val) + (H - (i₂.val + 1) - n + j₁.val) +
              (n - j₁.val) = 2 * H + (i₁.val - i₂.val) := by omega
          rw [heq] at hdvd
          have hdiff_dvd : ℓ ∣ (i₁.val - i₂.val) := by
            have := Nat.dvd_sub hdvd (dvd_mul_of_dvd_right hH_dvd 2); simpa using this
          have := Nat.le_of_dvd (by omega) hdiff_dvd; omega
      · have hj_ne : j₁.val ≠ j₂.val := fun h => hj_eq (Fin.ext h)
        rcases lt_or_gt_of_ne hj_ne with hlt | hgt
        · left; intro hmem
          have hdvd := (hsplit_eq (i₁, j₁) (i₂, j₂) hmem).1
          dsimp only at hdvd
          have := Nat.le_of_dvd (by omega) hdvd; omega
        · right; intro hmem
          have hdvd := (hsplit_eq (i₂, j₂) (i₁, j₁) hmem).1
          dsimp only at hdvd
          have := Nat.le_of_dvd (by omega) hdvd; omega)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm] at hle
  exact hle

/-! ### Theorem 11 (line 1073): `O(n)`-state `D-F-1-LA` recognizing `langH n (landau n)` -/

private inductive HState (n : ℕ) (ds : List ℕ) : Type
  | scan (c : Fin n)
  | retScan
  | div (i : Fin ds.length) (j : Fin ds[i.val])
  | checkB (k : Fin (n - ds.length / 2))
  | goAccept
  deriving DecidableEq

private def hStateEquiv (n : ℕ) (ds : List ℕ) :
    HState n ds ≃
      (Fin n ⊕ Unit) ⊕ ((Σ i : Fin ds.length, Fin ds[i.val]) ⊕ Fin (n - ds.length / 2) ⊕ Unit) where
  toFun
    | .scan c => .inl (.inl c)
    | .retScan => .inl (.inr ())
    | .div i j => .inr (.inl ⟨i, j⟩)
    | .checkB k => .inr (.inr (.inl k))
    | .goAccept => .inr (.inr (.inr ()))
  invFun
    | .inl (.inl c) => .scan c
    | .inl (.inr ()) => .retScan
    | .inr (.inl ⟨i, j⟩) => .div i j
    | .inr (.inr (.inl k)) => .checkB k
    | .inr (.inr (.inr ())) => .goAccept
  left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro ((_ | _) | (_ | _ | _)) <;> rfl

private instance (n : ℕ) (ds : List ℕ) : Fintype (HState n ds) :=
  Fintype.ofEquiv _ (hStateEquiv n ds).symm

private lemma sum_fin_getElem_aux (ds : List ℕ) : (∑ i : Fin ds.length, ds[i.val]) = ds.sum := by
  induction ds with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.sum_cons, Fin.sum_univ_succ]
    simp [ih]

private lemma card_hState (n : ℕ) (ds : List ℕ) :
    Fintype.card (HState n ds) = n + 1 + ds.sum + (n - ds.length / 2) + 1 := by
  rw [Fintype.card_congr (hStateEquiv n ds)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, Fintype.card_sigma,
    sum_fin_getElem_aux]
  omega

private def ValidHAt (n ℓ : ℕ) (w : List BinSym) (u_len : ℕ) : Prop :=
  1 ≤ u_len ∧ u_len + n ≤ w.length ∧ w[u_len - 1]? = some .a ∧
    n ∣ (w.take u_len).count .a ∧ ℓ ∣ u_len ∧ ∀ t < n, w[u_len + t]? = some .b

private def HasValidHFrom (n ℓ : ℕ) (w : List BinSym) (p : ℕ) : Prop :=
  ∃ u_len, p < u_len ∧ ValidHAt n ℓ w u_len

private lemma mem_langH_iff_exists_validHAt {n ℓ : ℕ} {w : List BinSym} :
    w ∈ langH n ℓ ↔ HasValidHFrom n ℓ w 0 := by
  constructor
  · rintro ⟨u, v, rfl, ⟨u₀, rfl⟩, hna, hℓu⟩
    refine ⟨(u₀ ++ [BinSym.a]).length, by simp, by simp, by simp; omega, ?_, ?_, hℓu, ?_⟩
    · have hlen : (u₀ ++ [BinSym.a]).length - 1 = u₀.length := by simp
      rw [hlen, List.append_assoc, List.getElem?_append_left (by simp)]
      rw [List.getElem?_append_right le_rfl]; simp
    · rw [List.append_assoc, List.take_left' rfl]; exact hna
    · intro t ht
      rw [List.append_assoc, List.getElem?_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getElem?_append_left (by simp [ht]), List.getElem?_replicate]
      simp [ht]
  · rintro ⟨u_len, -, hge1, hlen, ha, hna, hℓu, hb⟩
    refine ⟨w.take u_len, w.drop (u_len + n), ?_, ?_, hna, ?_⟩
    · have hdrop : w.drop u_len = List.replicate n .b ++ w.drop (u_len + n) := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          rw [List.getElem_drop]
          by_cases hit : i < n
          · rw [List.getElem_append_left (by simp [hit]), List.getElem_replicate]
            have hbi := hb i hit
            rw [List.getElem?_eq_getElem (by omega)] at hbi
            exact Option.some.inj hbi
          · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
            simp only [List.length_replicate]
            congr 1; omega
      rw [List.append_assoc, ← hdrop, List.take_append_drop]
    · refine ⟨w.take (u_len - 1), ?_⟩
      have hsucc : u_len = (u_len - 1) + 1 := by omega
      have hget : w[u_len - 1]'(by omega) = .a := by
        rw [List.getElem?_eq_getElem (by omega)] at ha; exact Option.some.inj ha
      conv_lhs => rw [hsucc]
      rw [List.take_succ_eq_append_getElem (by omega), hget]
    · rw [List.length_take, Nat.min_eq_left (by omega)]; exact hℓu

private lemma count_a_take_succ (w : List BinSym) {p : ℕ} (hp : p < w.length) :
    (w.take (p + 1)).count .a = (w.take p).count .a + if w[p]'hp = .a then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem hp, List.count_append, List.count_singleton]
  cases w[p]'hp <;> simp

private lemma count_a_b_segment (w : List BinSym) {u_len f : ℕ} (huf : u_len ≤ f)
    (hfw : f ≤ w.length) (hb : ∀ t, u_len ≤ t → t < f → w[t]? = some .b) :
    (w.take f).count .a = (w.take u_len).count .a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huf
  clear huf
  revert hfw hb
  induction d with
  | zero => intro _ _; simp
  | succ d ih =>
    intro hfw hb
    have hlt : u_len + d < w.length := by omega
    have hbd : w[u_len + d]? = some .b := hb (u_len + d) (by omega) (by omega)
    rw [List.getElem?_eq_getElem hlt] at hbd
    have heq : w[u_len + d]'hlt = .b := Option.some.inj hbd
    rw [← Nat.add_assoc, count_a_take_succ w hlt, heq]
    simp only [reduceCtorEq, ↓reduceIte, Nat.add_zero]
    exact ih (by omega) (fun t h1 h2 => hb t h1 (by omega))

private lemma not_hasValidHFrom_of_end {n ℓ : ℕ} {w : List BinSym} {u_len : ℕ}
    (hge1 : 1 ≤ u_len) (hnot : ¬ ValidHAt n ℓ w u_len)
    (hb : ∀ t, u_len ≤ t → t < w.length → w[t]? = some .b) :
    ¬ HasValidHFrom n ℓ w (u_len - 1) := by
  rintro ⟨u', hu', hv'⟩
  by_cases heq : u' = u_len
  · exact hnot (heq ▸ hv')
  · have hlt : u' - 1 < w.length := by have := hv'.2.1; omega
    have hbu := hb (u' - 1) (by omega) hlt
    have hau := hv'.2.2.1
    rw [hbu] at hau; cases hau

private lemma hasValidHFrom_iff_skip {n ℓ : ℕ} {w : List BinSym} {u_len q : ℕ}
    (hge1 : 1 ≤ u_len) (huq : u_len ≤ q) (_ : q < w.length)
    (hnot : ¬ ValidHAt n ℓ w u_len)
    (hb : ∀ t, u_len ≤ t → t < q → w[t]? = some .b)
    (hnot_q1 : ¬ ValidHAt n ℓ w (q + 1)) :
    HasValidHFrom n ℓ w (u_len - 1) ↔ HasValidHFrom n ℓ w (q + 1) := by
  constructor
  · rintro ⟨u', hu', hv'⟩
    by_cases hgt : q + 1 < u'
    · exact ⟨u', hgt, hv'⟩
    · by_cases heq1 : u' = u_len
      · exact (hnot (heq1 ▸ hv')).elim
      · by_cases heq2 : u' = q + 1
        · exact (hnot_q1 (heq2 ▸ hv')).elim
        · have hbu := hb (u' - 1) (by omega) (by omega)
          have hau := hv'.2.2.1
          rw [hbu] at hau; cases hau
  · rintro ⟨u', hu', hv'⟩
    exact ⟨u', by omega, hv'⟩

private lemma mod_shift_iff (d L s : ℕ) (hd : 0 < d) : (L + s) % d = s % d ↔ d ∣ L := by
  constructor
  · intro h
    rw [Nat.add_mod] at h
    have hL : L % d < d := Nat.mod_lt L hd
    have hs : s % d < d := Nat.mod_lt s hd
    by_cases hlt : L % d + s % d < d
    · rw [Nat.mod_eq_of_lt hlt] at h
      exact Nat.dvd_of_mod_eq_zero (by omega)
    · have hsub : L % d + s % d = d + (L % d + s % d - d) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h
      omega
  · rintro ⟨q, rfl⟩
    rw [Nat.mul_add_mod]

private lemma landau_primePowerList_length_pos {n : ℕ} (hn1 : 1 < n) :
    0 < (primePowerList (landau n)).length := by
  have hℓ_pos : 0 < landau n := landau_pos n
  have hℓ_ge : n ≤ landau n := le_landau (by omega)
  rw [primePowerList_length, Finset.card_pos]
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : landau n ≠ 1)
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩⟩

private lemma landau_primePowerList_rem_pos {n : ℕ} (hn1 : 1 < n) :
    0 < n - (primePowerList (landau n)).length / 2 := by
  have hsum_le : (primePowerList (landau n)).sum ≤ n :=
    (primePowerList_sum (landau n)) ▸ primePowSum_landau_le n
  have h2r : 2 * (primePowerList (landau n)).length ≤ (primePowerList (landau n)).sum := by
    have : ∀ l : List ℕ, (∀ d ∈ l, 2 ≤ d) → 2 * l.length ≤ l.sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hall
        have hx := hall x (List.mem_cons_self ..)
        have hxs := ih (fun d hd => hall d (List.mem_cons_of_mem _ hd))
        simp only [List.length_cons, List.sum_cons]; omega
    exact this _ (fun d hd => primePowerList_gt_one hd)
  omega

private noncomputable def hZeroFin {n : ℕ} (i : Fin (primePowerList (landau n)).length) :
    Fin (primePowerList (landau n))[i.val] :=
  ⟨0, lt_trans Nat.zero_lt_one (primePowerList_gt_one (List.getElem_mem i.isLt))⟩

private noncomputable def hNextMod {n : ℕ} (i : Fin (primePowerList (landau n)).length)
    (j : Fin (primePowerList (landau n))[i.val]) : Fin (primePowerList (landau n))[i.val] :=
  ⟨(j.val + 1) % (primePowerList (landau n))[i.val],
    Nat.mod_lt _ (lt_trans Nat.zero_lt_one (primePowerList_gt_one (List.getElem_mem i.isLt)))⟩

private def hShift (i : ℕ) : ℕ := (i - 1) / 2

private noncomputable def hAutomaton {n : ℕ} (hn1 : 1 < n) :
    ForgettingLA BinSym (HState n (primePowerList (landau n))) :=
  let ds := primePowerList (landau n)
  let r := ds.length
  have hr_pos : 0 < r := landau_primePowerList_length_pos hn1
  have hrem_pos : 0 < n - r / 2 := landau_primePowerList_rem_pos hn1
  have hds0_pos : 0 < ds[0]'hr_pos :=
    lt_trans Nat.zero_lt_one (primePowerList_gt_one (List.getElem_mem hr_pos))
  { start := .scan ⟨0, by omega⟩
    accept := { .goAccept }
    δ := fun st sym => match st, sym with
      | .scan c, .input .b => { (.scan c, .right) }
      | .scan c, .input .a =>
        if hc : c.val + 1 < n then { (.scan ⟨c.val + 1, hc⟩, .right) }
        else { (.div ⟨0, hr_pos⟩ ⟨1 % ds[0], Nat.mod_lt _ hds0_pos⟩, .left) }
      | .scan _, _ => ∅
      | .retScan, .forgot => { (.retScan, .right) }
      | .retScan, .input .b => { (.scan ⟨0, by omega⟩, .right) }
      | .retScan, .input .a => { (.scan ⟨1, hn1⟩, .right) }
      | .retScan, _ => ∅
      | .div i j, .forgot =>
        if i.val % 2 = 0 then { (.div i (hNextMod i j), .left) }
        else { (.div i (hNextMod i j), .right) }
      | .div i j, .lend =>
        if i.val % 2 = 0 then
          if j.val = hShift i.val % ds[i.val] then
            if hnext : i.val + 1 < r then
              { (.div ⟨i.val + 1, hnext⟩ (hZeroFin ⟨i.val + 1, hnext⟩), .right) }
            else { (.checkB ⟨0, hrem_pos⟩, .right) }
          else { (.retScan, .right) }
        else ∅
      | .div i j, .input .b =>
        if i.val % 2 = 1 then
          if j.val = hShift i.val % ds[i.val] then
            if hnext : i.val + 1 < r then
              { (.div ⟨i.val + 1, hnext⟩ (hZeroFin ⟨i.val + 1, hnext⟩), .left) }
            else { (.checkB ⟨0, hrem_pos⟩, .right) }
          else { (.scan ⟨0, by omega⟩, .right) }
        else ∅
      | .div i _, .input .a =>
        if i.val % 2 = 1 then { (.scan ⟨1, hn1⟩, .right) } else ∅
      | .div _ _, .rend => ∅
      | .checkB k, .forgot => { (.checkB k, .right) }
      | .checkB k, .input .b =>
        if hk : k.val + 1 < n - r / 2 then { (.checkB ⟨k.val + 1, hk⟩, .right) }
        else { (.goAccept, .right) }
      | .checkB _, .input .a => { (.scan ⟨1, hn1⟩, .right) }
      | .checkB _, _ => ∅
      | .goAccept, .input _ => { (.goAccept, .right) }
      | .goAccept, .forgot => { (.goAccept, .right) }
      | .goAccept, .rend => { (.goAccept, .right) }
      | .goAccept, .lend => ∅ }

private lemma hAutomaton_det {n : ℕ} (hn1 : 1 < n) : (hAutomaton hn1).IsDeterministic := by
  rw [ForgettingLA.isDeterministic_iff]
  intro st sym
  cases st <;> cases sym with
  | input s =>
    cases s <;> (dsimp only [hAutomaton]; (try split_ifs) <;>
      first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty)
  | _ =>
    dsimp only [hAutomaton]; (try split_ifs) <;>
      first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty

private lemma hAutomaton_det_acc_iff {n : ℕ} (hn1 : 1 < n) {w : List BinSym}
    {c₁ c₂ : FConfig BinSym (HState n (primePowerList (landau n)))}
    (h12 : (hAutomaton hn1).Reaches w c₁ c₂) (hp2 : c₂.pos ≤ w.length + 1) :
    (∃ c, (hAutomaton hn1).Reaches w c₁ c ∧ (hAutomaton hn1).IsAccepting w c) ↔
      (∃ c, (hAutomaton hn1).Reaches w c₂ c ∧ (hAutomaton hn1).IsAccepting w c) := by
  constructor
  · rintro ⟨c, h1c, hacc_c⟩
    have hpos_acc : c.pos = w.length + 2 := (ForgettingLA.isAccepting_iff.mp hacc_c).1
    suffices h : ∀ a b, (hAutomaton hn1).Reaches w a b → (hAutomaton hn1).Reaches w a c →
        b.pos ≤ w.length + 1 → (hAutomaton hn1).Reaches w b c from
      ⟨c, h c₁ c₂ h12 h1c hp2, hacc_c⟩
    intro a b hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => intro hac _; exact hac
    | @head a a' hstep hrest ih =>
      intro hac hb_le
      rcases Relation.ReflTransGen.cases_head hac with rfl | ⟨_, hstep', hrest'⟩
      · obtain ⟨_, hsd⟩ := ForgettingLA.step_iff.mp hstep
        rw [ForgettingLA.stepDir_iff] at hsd; omega
      · have heq := ForgettingLA.step_deterministic (hAutomaton_det hn1) hstep hstep'
        subst heq; exact ih hrest' hb_le
  · rintro ⟨c, h2c, hacc_c⟩; exact ⟨c, h12.trans h2c, hacc_c⟩

private lemma hAutomaton_dead_not_acc {n : ℕ} (hn1 : 1 < n) (w : List BinSym)
    (c : FConfig BinSym (HState n (primePowerList (landau n))))
    (hpos : c.pos ≤ w.length + 1) (hδ : (hAutomaton hn1).δ c.state (c.tape c.pos) = ∅) :
    ¬ ∃ c', (hAutomaton hn1).Reaches w c c' ∧ (hAutomaton hn1).IsAccepting w c' := by
  rintro ⟨c', hreach, hacc⟩
  rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨_, hstep, _⟩
  · have := (ForgettingLA.isAccepting_iff.mp hacc).1; omega
  · obtain ⟨_, hsd⟩ := ForgettingLA.step_iff.mp hstep
    have hmem := (ForgettingLA.stepDir_iff.mp hsd).2.1
    rw [hδ] at hmem; exact hmem

private lemma hAutomaton_goAccept {n : ℕ} (hn1 : 1 < n) (w : List BinSym)
    (p : ℕ) (hp : p ≤ w.length) :
    ∃ c, (hAutomaton hn1).Reaches w ⟨.goAccept, p + 1, frozenTape w p⟩ c ∧
      (hAutomaton hn1).IsAccepting w c := by
  have hwalk : ∀ t (ht : t ≤ w.length - p),
      (hAutomaton hn1).Reaches w ⟨.goAccept, p + 1, frozenTape w p⟩
        ⟨.goAccept, p + t + 1, frozenTape w (p + t)⟩ := by
    intro t
    induction t with
    | zero => intro _; exact .refl
    | succ t iht =>
      intro ht
      refine .tail (iht (by omega)) (ForgettingLA.step_iff.mpr
        ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, by dsimp only; omega, ?_⟩⟩)
      · dsimp only; rw [frozenTape_of_gt w (by omega) (by omega)]; simp [hAutomaton]
      · dsimp only
        rw [ite_eq_left ⟨by omega, by omega⟩, frozenTape_update_succ w (by omega), Nat.add_assoc]
  have hw := hwalk (w.length - p) le_rfl
  have heq : p + (w.length - p) = w.length := by omega
  rw [heq] at hw
  have hst : (hAutomaton hn1).Step w ⟨.goAccept, w.length + 1, frozenTape w w.length⟩
      ⟨.goAccept, w.length + 2, frozenTape w w.length⟩ := by
    rw [ForgettingLA.step_iff]
    refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨le_rfl, ?_, rfl, ?_⟩⟩
    · dsimp only; rw [frozenTape_rend w w.length (by omega)]; simp [hAutomaton]
    · dsimp only; rw [ite_eq_right (by omega : ¬ (1 ≤ w.length + 1 ∧ w.length + 1 ≤ w.length))]
  exact ⟨_, hw.tail hst, ForgettingLA.isAccepting_iff.mpr ⟨rfl, rfl⟩⟩

private lemma hAutomaton_retScan {n : ℕ} (hn1 : 1 < n) (w : List BinSym)
    (f : ℕ) (hf : f ≤ w.length) (k : ℕ) (hk : k ≤ f) :
    (hAutomaton hn1).Reaches w ⟨.retScan, 1, frozenTape w f⟩
      ⟨.retScan, k + 1, frozenTape w f⟩ := by
  induction k with
  | zero => exact .refl
  | succ k ihk =>
    refine .tail (ihk (by omega)) (ForgettingLA.step_iff.mpr
      ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩)
    · dsimp only; rw [frozenTape_of_le w (by omega) (by omega) (by omega)]; simp [hAutomaton]
    · dsimp only
      rw [ite_eq_left ⟨by omega, by omega⟩,
        frozenTape_update_of_le w (by omega) (by omega) (by omega)]

private lemma hAutomaton_checkB_crossZ {n : ℕ} (hn1 : 1 < n) (w : List BinSym)
    (f : ℕ) (hf : f ≤ w.length) (k : ℕ) (hk : k ≤ f) :
    (hAutomaton hn1).Reaches w
      ⟨.checkB ⟨0, landau_primePowerList_rem_pos hn1⟩, 1, frozenTape w f⟩
      ⟨.checkB ⟨0, landau_primePowerList_rem_pos hn1⟩, k + 1, frozenTape w f⟩ := by
  induction k with
  | zero => exact .refl
  | succ k ihk =>
    refine .tail (ihk (by omega)) (ForgettingLA.step_iff.mpr
      ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩)
    · dsimp only; rw [frozenTape_of_le w (by omega) (by omega) (by omega)]; simp [hAutomaton]
    · dsimp only
      rw [ite_eq_left ⟨by omega, by omega⟩,
        frozenTape_update_of_le w (by omega) (by omega) (by omega)]

private lemma hAutomaton_div_rl {n : ℕ} (hn1 : 1 < n) (w : List BinSym)
    (i : Fin (primePowerList (landau n)).length) (hev : i.val % 2 = 0)
    (f : ℕ) (hf : f ≤ w.length) (m : ℕ) (hm : m ≤ f) (init_c : ℕ) (k : ℕ) (hk : k ≤ m) :
    (hAutomaton hn1).Reaches w
      ⟨.div i ⟨init_c % (primePowerList (landau n))[i.val],
        Nat.mod_lt _ (lt_trans Nat.zero_lt_one (primePowerList_gt_one (List.getElem_mem i.isLt)))⟩,
        m, frozenTape w f⟩
      ⟨.div i ⟨(init_c + k) % (primePowerList (landau n))[i.val],
        Nat.mod_lt _ (lt_trans Nat.zero_lt_one (primePowerList_gt_one (List.getElem_mem i.isLt)))⟩,
        m - k, frozenTape w f⟩ := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, Nat.sub_zero]
    exact .refl
  | succ k ihk =>
    refine .tail (ihk (by omega)) (ForgettingLA.step_iff.mpr ⟨.left, ForgettingLA.stepDir_iff.mpr
      ⟨by dsimp only; omega, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩⟩)
    · dsimp only; rw [frozenTape_of_le w (by omega) (by omega) (by omega)]
      dsimp only [hAutomaton]; rw [ite_eq_left hev, Set.mem_singleton_iff]
      refine Prod.ext (congrArg (HState.div i) (Fin.ext ?_)) rfl
      rw [← Nat.add_assoc]; simp [hNextMod, Nat.add_mod]
    · dsimp only
      rw [ite_eq_left ⟨by omega, by omega⟩,
        frozenTape_update_of_le w (by omega) (by omega) (by omega)]

private lemma hAutomaton_div_lr {n : ℕ} (hn1 : 1 < n) (w : List BinSym)
    (i : Fin (primePowerList (landau n)).length) (hodd : i.val % 2 = 1)
    (f : ℕ) (hf : f ≤ w.length) (k : ℕ) (hk : k ≤ f) :
    (hAutomaton hn1).Reaches w ⟨.div i (hZeroFin i), 1, frozenTape w f⟩
      ⟨.div i ⟨k % (primePowerList (landau n))[i.val],
        Nat.mod_lt _ (lt_trans Nat.zero_lt_one (primePowerList_gt_one (List.getElem_mem i.isLt)))⟩,
        k + 1, frozenTape w f⟩ := by
  induction k with
  | zero => simpa [hZeroFin] using Relation.ReflTransGen.refl
  | succ k ihk =>
    refine .tail (ihk (by omega)) (ForgettingLA.step_iff.mpr ⟨.right, ForgettingLA.stepDir_iff.mpr
      ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩)
    · dsimp only; rw [frozenTape_of_le w (by omega) (by omega) (by omega)]
      dsimp only [hAutomaton]
      rw [ite_eq_right (by omega : ¬ i.val % 2 = 0), Set.mem_singleton_iff]
      refine Prod.ext (congrArg (HState.div i) (Fin.ext ?_)) rfl
      simp [hNextMod, Nat.add_mod]
    · dsimp only
      rw [ite_eq_left ⟨by omega, by omega⟩,
        frozenTape_update_of_le w (by omega) (by omega) (by omega)]

private def HScanAcc {n : ℕ} (hn1 : 1 < n) (w : List BinSym) (p : ℕ) : Prop :=
  ∃ c, (hAutomaton hn1).Reaches w
    ⟨.scan ⟨(w.take p).count .a % n, Nat.mod_lt _ (by omega)⟩, p + 1, frozenTape w p⟩ c ∧
    (hAutomaton hn1).IsAccepting w c

private lemma hAutomaton_retScan_exit {n : ℕ} (hn1 : 1 < n) (w : List BinSym)
    {p f : ℕ} (hpf : p + 1 ≤ f) (hfw : f ≤ w.length)
    (hu_na : n ∣ (w.take (p + 1)).count .a)
    (hnot_v : ¬ ValidHAt n (landau n) w (p + 1))
    (hb_seg : ∀ t, p + 1 ≤ t → t < f → w[t]? = some .b)
    (hIH : ∀ q, p < q → q ≤ w.length → (HScanAcc hn1 w q ↔ HasValidHFrom n (landau n) w q)) :
    (∃ c, (hAutomaton hn1).Reaches w ⟨.retScan, 1, frozenTape w f⟩ c ∧
      (hAutomaton hn1).IsAccepting w c) ↔ HasValidHFrom n (landau n) w p := by
  rw [hAutomaton_det_acc_iff hn1 (hAutomaton_retScan hn1 w f hfw f le_rfl) (by dsimp only; omega)]
  have hcnt_f : (w.take f).count .a % n = 0 := by
    rw [count_a_b_segment w hpf hfw hb_seg]; exact Nat.mod_eq_zero_of_dvd hu_na
  by_cases hfend : f = w.length
  · subst hfend
    constructor
    · intro hacc
      exfalso; refine hAutomaton_dead_not_acc hn1 w _ le_rfl ?_ hacc
      dsimp only; rw [frozenTape_rend w w.length (by omega)]; rfl
    · intro hv
      exact (not_hasValidHFrom_of_end (by omega : 1 ≤ p + 1) hnot_v hb_seg hv).elim
  · have hflt : f < w.length := by omega
    cases hwf : w[f]'hflt with
    | b =>
      have hcnt1 : (w.take (f + 1)).count .a % n = 0 := by
        rw [count_a_take_succ w hflt, hwf]; simpa using hcnt_f
      have hst : (hAutomaton hn1).Step w ⟨.retScan, f + 1, frozenTape w f⟩
          ⟨.scan ⟨(w.take (f + 1)).count .a % n, Nat.mod_lt _ (by omega)⟩,
            f + 2, frozenTape w (f + 1)⟩ := by
        rw [ForgettingLA.step_iff]
        refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩
        · dsimp only; rw [frozenTape_of_gt w hflt (by omega)]; simp only [Nat.succ_sub_one, hwf]
          dsimp only [hAutomaton]; rw [Set.mem_singleton_iff]
          exact Prod.ext (congrArg HState.scan (Fin.ext hcnt1)) rfl
        · dsimp only; rw [ite_eq_left ⟨by omega, hflt⟩, frozenTape_update_succ w hflt]
      have hnot_f1 : ¬ ValidHAt n (landau n) w (f + 1) := by
        intro hv; have ha := hv.2.2.1
        simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hflt, hwf] at ha; cases ha
      rw [hAutomaton_det_acc_iff hn1 (Relation.ReflTransGen.single hst) (by dsimp only; omega)]
      exact (hIH (f + 1) (by omega) (by omega)).trans
        (hasValidHFrom_iff_skip (by omega : 1 ≤ p + 1) hpf hflt hnot_v hb_seg hnot_f1).symm
    | a =>
      have hcnt1 : (w.take (f + 1)).count .a % n = 1 := by
        rw [count_a_take_succ w hflt, hwf, ite_eq_left rfl, Nat.add_mod, hcnt_f,
          Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hn1]
      have hst : (hAutomaton hn1).Step w ⟨.retScan, f + 1, frozenTape w f⟩
          ⟨.scan ⟨(w.take (f + 1)).count .a % n, Nat.mod_lt _ (by omega)⟩,
            f + 2, frozenTape w (f + 1)⟩ := by
        rw [ForgettingLA.step_iff]
        refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩
        · dsimp only; rw [frozenTape_of_gt w hflt (by omega)]; simp only [Nat.succ_sub_one, hwf]
          dsimp only [hAutomaton]; rw [Set.mem_singleton_iff]
          exact Prod.ext (congrArg HState.scan (Fin.ext hcnt1)) rfl
        · dsimp only; rw [ite_eq_left ⟨by omega, hflt⟩, frozenTape_update_succ w hflt]
      have hnot_f1 : ¬ ValidHAt n (landau n) w (f + 1) := by
        intro hv; have h0 := Nat.mod_eq_zero_of_dvd hv.2.2.2.1; omega
      rw [hAutomaton_det_acc_iff hn1 (Relation.ReflTransGen.single hst) (by dsimp only; omega)]
      exact (hIH (f + 1) (by omega) (by omega)).trans
        (hasValidHFrom_iff_skip (by omega : 1 ≤ p + 1) hpf hflt hnot_v hb_seg hnot_f1).symm

private lemma hAutomaton_checkB_spec {n : ℕ} (hn1 : 1 < n) (w : List BinSym)
    {p : ℕ} (hu_a : w[p]? = some .a) (hu_na : n ∣ (w.take (p + 1)).count .a)
    (hℓu : landau n ∣ p + 1)
    (hIH : ∀ q, p < q → q ≤ w.length → (HScanAcc hn1 w q ↔ HasValidHFrom n (landau n) w q)) :
    let r := (primePowerList (landau n)).length
    ∀ rem (k : ℕ) (hk : k < n - r / 2),
      (n - r / 2) - 1 - k = rem →
      p + 1 + r / 2 + k ≤ w.length →
      (∀ t, p + 1 ≤ t → t < p + 1 + r / 2 + k → w[t]? = some .b) →
      ((∃ c, (hAutomaton hn1).Reaches w
          ⟨.checkB ⟨k, hk⟩, p + 1 + r / 2 + k + 1, frozenTape w (p + 1 + r / 2 + k)⟩ c ∧
          (hAutomaton hn1).IsAccepting w c) ↔
        HasValidHFrom n (landau n) w p) := by
  dsimp only
  let r := (primePowerList (landau n)).length
  intro rem
  induction rem with
  | zero =>
    intro k hk hrem hqle hb_seg
    let q := p + 1 + r / 2 + k
    have hq_eq : q + 1 = p + 1 + n := by omega
    by_cases hqend : q = w.length
    · have hnot_v : ¬ ValidHAt n (landau n) w (p + 1) := fun hv => by have := hv.2.1; omega
      constructor
      · intro hacc
        exfalso; refine hAutomaton_dead_not_acc hn1 w _ (by dsimp only; omega) ?_ hacc
        dsimp only
        rw [show p + 1 + (primePowerList (landau n)).length / 2 + k = w.length from hqend,
          frozenTape_rend w w.length (by omega)]
        rfl
      · intro hv
        exact (not_hasValidHFrom_of_end (by omega : 1 ≤ p + 1) hnot_v (hqend ▸ hb_seg) hv).elim
    · have hqlt : q < w.length := by omega
      cases hwq : w[q]'hqlt with
      | b =>
        have hst : (hAutomaton hn1).Step w ⟨.checkB ⟨k, hk⟩, q + 1, frozenTape w q⟩
            ⟨.goAccept, q + 2, frozenTape w (q + 1)⟩ := by
          rw [ForgettingLA.step_iff]
          refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩
          · dsimp only; rw [frozenTape_of_gt w hqlt (by omega)]; simp only [Nat.succ_sub_one, hwq]
            dsimp only [hAutomaton]; rw [dite_eq_right (by omega : ¬ k + 1 < n - r / 2)]
            exact Set.mem_singleton _
          · dsimp only; rw [ite_eq_left ⟨by omega, hqlt⟩, frozenTape_update_succ w hqlt]
        have hval : ValidHAt n (landau n) w (p + 1) := by
          refine ⟨by omega, by omega, by simpa using hu_a, hu_na, hℓu, ?_⟩
          intro t ht
          by_cases hltq : p + 1 + t < q
          · exact hb_seg (p + 1 + t) (by omega) hltq
          · have heq : p + 1 + t = q := by omega
            rw [heq, List.getElem?_eq_getElem hqlt, hwq]
        constructor
        · intro _; exact ⟨p + 1, by omega, hval⟩
        · intro _
          obtain ⟨c, hrc, hacc_c⟩ := hAutomaton_goAccept hn1 w (q + 1) (by omega)
          exact ⟨c, (Relation.ReflTransGen.single hst).trans hrc, hacc_c⟩
      | a =>
        have hcnt_q : (w.take q).count .a % n = 0 := by
          rw [count_a_b_segment w (by omega) hqle hb_seg]; exact Nat.mod_eq_zero_of_dvd hu_na
        have hcnt1 : (w.take (q + 1)).count .a % n = 1 := by
          rw [count_a_take_succ w hqlt, hwq, ite_eq_left rfl, Nat.add_mod, hcnt_q,
            Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hn1]
        have hst : (hAutomaton hn1).Step w ⟨.checkB ⟨k, hk⟩, q + 1, frozenTape w q⟩
            ⟨.scan ⟨(w.take (q + 1)).count .a % n, Nat.mod_lt _ (by omega)⟩,
              q + 2, frozenTape w (q + 1)⟩ := by
          rw [ForgettingLA.step_iff]
          refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩
          · dsimp only; rw [frozenTape_of_gt w hqlt (by omega)]; simp only [Nat.succ_sub_one, hwq]
            dsimp only [hAutomaton]; rw [Set.mem_singleton_iff]
            exact Prod.ext (congrArg HState.scan (Fin.ext hcnt1)) rfl
          · dsimp only; rw [ite_eq_left ⟨by omega, hqlt⟩, frozenTape_update_succ w hqlt]
        have hnot_v : ¬ ValidHAt n (landau n) w (p + 1) := fun hv => by
          have hbt := hv.2.2.2.2.2 (r / 2 + k) (by omega)
          have heq : p + 1 + (r / 2 + k) = q := by omega
          rw [heq, List.getElem?_eq_getElem hqlt, hwq] at hbt; cases hbt
        have hnot_q1 : ¬ ValidHAt n (landau n) w (q + 1) := fun hv => by
          have h0 := Nat.mod_eq_zero_of_dvd hv.2.2.2.1; omega
        rw [hAutomaton_det_acc_iff hn1 (Relation.ReflTransGen.single hst) (by dsimp only; omega)]
        exact (hIH (q + 1) (by omega) (by omega)).trans
          (hasValidHFrom_iff_skip (by omega : 1 ≤ p + 1) (by omega) hqlt hnot_v hb_seg hnot_q1).symm
  | succ rem ih_rem =>
    intro k hk hrem hqle hb_seg
    let q := p + 1 + r / 2 + k
    by_cases hqend : q = w.length
    · have hnot_v : ¬ ValidHAt n (landau n) w (p + 1) := fun hv => by have := hv.2.1; omega
      constructor
      · intro hacc
        exfalso; refine hAutomaton_dead_not_acc hn1 w _ (by dsimp only; omega) ?_ hacc
        dsimp only
        rw [show p + 1 + (primePowerList (landau n)).length / 2 + k = w.length from hqend,
          frozenTape_rend w w.length (by omega)]
        rfl
      · intro hv
        exact (not_hasValidHFrom_of_end (by omega : 1 ≤ p + 1) hnot_v (hqend ▸ hb_seg) hv).elim
    · have hqlt : q < w.length := by omega
      cases hwq : w[q]'hqlt with
      | b =>
        have hk1 : k + 1 < n - r / 2 := by omega
        have hst : (hAutomaton hn1).Step w ⟨.checkB ⟨k, hk⟩, q + 1, frozenTape w q⟩
            ⟨.checkB ⟨k + 1, hk1⟩, q + 2, frozenTape w (q + 1)⟩ := by
          rw [ForgettingLA.step_iff]
          refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩
          · dsimp only; rw [frozenTape_of_gt w hqlt (by omega)]; simp only [Nat.succ_sub_one, hwq]
            dsimp only [hAutomaton]; rw [dite_eq_left hk1]; exact Set.mem_singleton _
          · dsimp only; rw [ite_eq_left ⟨by omega, hqlt⟩, frozenTape_update_succ w hqlt]
        rw [hAutomaton_det_acc_iff hn1 (Relation.ReflTransGen.single hst) (by dsimp only; omega)]
        have hb_seg1 : ∀ t, p + 1 ≤ t → t < p + 1 + r / 2 + (k + 1) → w[t]? = some .b := by
          intro t h1 h2
          by_cases hltq : t < q
          · exact hb_seg t h1 hltq
          · have heq : t = q := by omega
            rw [heq, List.getElem?_eq_getElem hqlt, hwq]
        simpa [q, Nat.add_assoc] using ih_rem (k + 1) hk1 (by omega) (by omega) hb_seg1
      | a =>
        have hcnt_q : (w.take q).count .a % n = 0 := by
          rw [count_a_b_segment w (by omega) hqle hb_seg]; exact Nat.mod_eq_zero_of_dvd hu_na
        have hcnt1 : (w.take (q + 1)).count .a % n = 1 := by
          rw [count_a_take_succ w hqlt, hwq, ite_eq_left rfl, Nat.add_mod, hcnt_q,
            Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hn1]
        have hst : (hAutomaton hn1).Step w ⟨.checkB ⟨k, hk⟩, q + 1, frozenTape w q⟩
            ⟨.scan ⟨(w.take (q + 1)).count .a % n, Nat.mod_lt _ (by omega)⟩,
              q + 2, frozenTape w (q + 1)⟩ := by
          rw [ForgettingLA.step_iff]
          refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩
          · dsimp only; rw [frozenTape_of_gt w hqlt (by omega)]; simp only [Nat.succ_sub_one, hwq]
            dsimp only [hAutomaton]; rw [Set.mem_singleton_iff]
            exact Prod.ext (congrArg HState.scan (Fin.ext hcnt1)) rfl
          · dsimp only; rw [ite_eq_left ⟨by omega, hqlt⟩, frozenTape_update_succ w hqlt]
        have hnot_v : ¬ ValidHAt n (landau n) w (p + 1) := fun hv => by
          have hbt := hv.2.2.2.2.2 (r / 2 + k) (by omega)
          have heq : p + 1 + (r / 2 + k) = q := by omega
          rw [heq, List.getElem?_eq_getElem hqlt, hwq] at hbt; cases hbt
        have hnot_q1 : ¬ ValidHAt n (landau n) w (q + 1) := fun hv => by
          have h0 := Nat.mod_eq_zero_of_dvd hv.2.2.2.1; omega
        rw [hAutomaton_det_acc_iff hn1 (Relation.ReflTransGen.single hst) (by dsimp only; omega)]
        exact (hIH (q + 1) (by omega) (by omega)).trans
          (hasValidHFrom_iff_skip (by omega : 1 ≤ p + 1) (by omega) hqlt hnot_v hb_seg hnot_q1).symm

private lemma hAutomaton_div_spec {n : ℕ} (hn1 : 1 < n) (w : List BinSym)
    {p : ℕ} (hu_a : w[p]? = some .a) (hu_na : n ∣ (w.take (p + 1)).count .a)
    (hIH : ∀ q, p < q → q ≤ w.length → (HScanAcc hn1 w q ↔ HasValidHFrom n (landau n) w q)) :
    let ds := primePowerList (landau n)
    let r := ds.length
    ∀ rem (i : ℕ) (hi : i < r),
      r - 1 - i = rem →
      p + 1 + i / 2 ≤ w.length →
      (∀ j : Fin r, j.val < i → ds[j.val] ∣ p + 1) →
      (∀ t, p + 1 ≤ t → t < p + 1 + i / 2 → w[t]? = some .b) →
      ((∃ c, (hAutomaton hn1).Reaches w
          (if i % 2 = 0 then
            ⟨.div ⟨i, hi⟩ ⟨(if i = 0 then 1 else 0) % ds[i],
              Nat.mod_lt _
                (lt_trans Nat.zero_lt_one (primePowerList_gt_one (List.getElem_mem hi)))⟩,
              p + 1 + i / 2 - 1, frozenTape w (p + 1 + i / 2)⟩
          else
            ⟨.div ⟨i, hi⟩ (hZeroFin ⟨i, hi⟩), 1, frozenTape w (p + 1 + i / 2)⟩) c ∧
          (hAutomaton hn1).IsAccepting w c) ↔
        HasValidHFrom n (landau n) w p) := by
  dsimp only
  set ds := primePowerList (landau n)
  set r := ds.length
  have hrem_pos : 0 < n - r / 2 := landau_primePowerList_rem_pos hn1
  have hds_pos : ∀ j : Fin r, 0 < ds[j.val] := fun j =>
    lt_trans Nat.zero_lt_one (primePowerList_gt_one (List.getElem_mem j.isLt))
  have hdiv_all_iff : ∀ m : ℕ, landau n ∣ m ↔ ∀ j : Fin r, ds[j.val] ∣ m := by
    intro m
    rw [dvd_iff_forall_mem_primePowerList (landau_pos n)]
    constructor
    · intro h j; exact h ds[j.val] (List.getElem_mem j.isLt)
    · intro h d hd
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
      exact h ⟨j, hj⟩
  intro rem
  induction rem with
  | zero =>
    intro i hi hrem hfle hprev_dvd hb_seg
    have hi_r : i < r := hi
    have hrem' : r - 1 - i = 0 := hrem
    have hi_last : i + 1 = r := by omega
    let f := p + 1 + i / 2
    rcases Nat.mod_two_eq_zero_or_one i with hev | hodd
    · rw [ite_eq_left hev]
      have hsw := hAutomaton_div_rl hn1 w ⟨i, hi⟩ hev f hfle (f - 1) (by omega)
        (if i = 0 then 1 else 0) (f - 1) le_rfl
      rw [Nat.sub_self] at hsw
      rw [hAutomaton_det_acc_iff hn1 hsw (Nat.zero_le _)]
      have hsum_shift : (if i = 0 then 1 else 0) + (f - 1) = (p + 1) + hShift i := by
        dsimp only [hShift, f]; split_ifs <;> omega
      by_cases hdvd_i : ds[i] ∣ p + 1
      · have hmod_eq : ((if i = 0 then 1 else 0) + (f - 1)) % ds[i] = hShift i % ds[i] := by
          rw [hsum_shift]; exact (mod_shift_iff ds[i] (p + 1) _ (hds_pos ⟨i, hi⟩)).mpr hdvd_i
        have hst : (hAutomaton hn1).Step w
            ⟨.div ⟨i, hi⟩ ⟨((if i = 0 then 1 else 0) + (f - 1)) % ds[i],
              Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩, 0, frozenTape w f⟩
            ⟨.checkB ⟨0, hrem_pos⟩, 1, frozenTape w f⟩ := by
          rw [ForgettingLA.step_iff]
          refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨Nat.zero_le _, ?_, rfl, ?_⟩⟩
          · dsimp only; rw [frozenTape_zero_pos]
            dsimp only [hAutomaton]
            rw [ite_eq_left hev, ite_eq_left hmod_eq, dite_eq_right (by omega : ¬ i + 1 < r)]
            exact Set.mem_singleton _
          · dsimp only; rw [ite_eq_right (by omega : ¬ (1 ≤ 0 ∧ 0 ≤ w.length))]
        have hℓu : landau n ∣ p + 1 := (hdiv_all_iff (p + 1)).mpr fun j => by
          by_cases hje : j.val = i
          · simpa [hje] using hdvd_i
          · exact hprev_dvd j (by omega)
        rw [hAutomaton_det_acc_iff hn1 ((Relation.ReflTransGen.single hst).trans
          (hAutomaton_checkB_crossZ hn1 w f hfle f le_rfl)) (by dsimp only; omega)]
        have hf_eq : f = p + 1 + r / 2 + 0 := by dsimp only [f]; omega
        have hb_seg' : ∀ t, p + 1 ≤ t → t < p + 1 + r / 2 + 0 → w[t]? = some .b := by
          intro t h1 h2; exact hb_seg t h1 (by omega)
        have hcb := hAutomaton_checkB_spec hn1 w hu_a hu_na hℓu hIH
          (n - r / 2 - 1) 0 hrem_pos (by omega) (by omega) hb_seg'
        simpa [hf_eq] using hcb
      · have hmod_ne : ((if i = 0 then 1 else 0) + (f - 1)) % ds[i] ≠ hShift i % ds[i] := by
          rw [hsum_shift]
          exact mt (mod_shift_iff ds[i] (p + 1) _ (hds_pos ⟨i, hi⟩)).mp hdvd_i
        have hst : (hAutomaton hn1).Step w
            ⟨.div ⟨i, hi⟩ ⟨((if i = 0 then 1 else 0) + (f - 1)) % ds[i],
              Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩, 0, frozenTape w f⟩
            ⟨.retScan, 1, frozenTape w f⟩ := by
          rw [ForgettingLA.step_iff]
          refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨Nat.zero_le _, ?_, rfl, ?_⟩⟩
          · dsimp only; rw [frozenTape_zero_pos]
            dsimp only [hAutomaton]
            rw [ite_eq_left hev, ite_eq_right hmod_ne]; exact Set.mem_singleton _
          · dsimp only; rw [ite_eq_right (by omega : ¬ (1 ≤ 0 ∧ 0 ≤ w.length))]
        have hnot_v : ¬ ValidHAt n (landau n) w (p + 1) := fun hv =>
          hdvd_i ((hdiv_all_iff (p + 1)).mp hv.2.2.2.2.1 ⟨i, hi⟩)
        rw [hAutomaton_det_acc_iff hn1 (Relation.ReflTransGen.single hst) (by dsimp only; omega)]
        exact hAutomaton_retScan_exit hn1 w (by omega) hfle hu_na hnot_v hb_seg hIH
    · rw [ite_eq_right (by omega : ¬ i % 2 = 0)]
      have hsw := hAutomaton_div_lr hn1 w ⟨i, hi⟩ hodd f hfle f le_rfl
      rw [hAutomaton_det_acc_iff hn1 hsw (by dsimp only; omega)]
      have hf_shift : f = (p + 1) + hShift i := by dsimp only [hShift, f]; omega
      by_cases hfend : f = w.length
      · have hnot_v : ¬ ValidHAt n (landau n) w (p + 1) := fun hv => by have := hv.2.1; omega
        constructor
        · intro hacc
          exfalso; refine hAutomaton_dead_not_acc hn1 w _ (by dsimp only; omega) ?_ hacc
          dsimp only; rw [hfend, frozenTape_rend w w.length (by omega)]; rfl
        · intro hv
          exact (not_hasValidHFrom_of_end (by omega : 1 ≤ p + 1) hnot_v (hfend ▸ hb_seg) hv).elim
      · have hflt : f < w.length := by omega
        have hcnt_f : (w.take f).count .a % n = 0 := by
          rw [count_a_b_segment w (by omega) hfle hb_seg]; exact Nat.mod_eq_zero_of_dvd hu_na
        cases hwf : w[f]'hflt with
        | a =>
          have hcnt1 : (w.take (f + 1)).count .a % n = 1 := by
            rw [count_a_take_succ w hflt, hwf, ite_eq_left rfl, Nat.add_mod, hcnt_f,
              Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hn1]
          have hst : (hAutomaton hn1).Step w
              ⟨.div ⟨i, hi⟩ ⟨f % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩, f + 1, frozenTape w f⟩
              ⟨.scan ⟨(w.take (f + 1)).count .a % n, Nat.mod_lt _ (by omega)⟩,
                f + 2, frozenTape w (f + 1)⟩ := by
            rw [ForgettingLA.step_iff]
            refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩
            · dsimp only; rw [frozenTape_of_gt w hflt (by omega)]; simp only [Nat.succ_sub_one, hwf]
              dsimp only [hAutomaton]; rw [ite_eq_left hodd, Set.mem_singleton_iff]
              exact Prod.ext (congrArg HState.scan (Fin.ext hcnt1)) rfl
            · dsimp only; rw [ite_eq_left ⟨by omega, hflt⟩, frozenTape_update_succ w hflt]
          have hnot_v : ¬ ValidHAt n (landau n) w (p + 1) := fun hv => by
            have hbt := hv.2.2.2.2.2 (i / 2) (by omega)
            rw [show p + 1 + i / 2 = f from rfl, List.getElem?_eq_getElem hflt, hwf] at hbt
            cases hbt
          have hnot_f1 : ¬ ValidHAt n (landau n) w (f + 1) := fun hv => by
            have h0 := Nat.mod_eq_zero_of_dvd hv.2.2.2.1; omega
          rw [hAutomaton_det_acc_iff hn1 (Relation.ReflTransGen.single hst) (by dsimp only; omega)]
          exact (hIH (f + 1) (by omega) (by omega)).trans
            (hasValidHFrom_iff_skip (by omega : 1 ≤ p + 1) (by omega) hflt
              hnot_v hb_seg hnot_f1).symm
        | b =>
          by_cases hdvd_i : ds[i] ∣ p + 1
          · have hmod_eq : f % ds[i] = hShift i % ds[i] := by
              rw [hf_shift]; exact (mod_shift_iff ds[i] (p + 1) _ (hds_pos ⟨i, hi⟩)).mpr hdvd_i
            have hst : (hAutomaton hn1).Step w
                ⟨.div ⟨i, hi⟩ ⟨f % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩, f + 1, frozenTape w f⟩
                ⟨.checkB ⟨0, hrem_pos⟩, f + 2, frozenTape w (f + 1)⟩ := by
              rw [ForgettingLA.step_iff]
              refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩
              · dsimp only
                rw [frozenTape_of_gt w hflt (by omega)]; simp only [Nat.succ_sub_one, hwf]
                dsimp only [hAutomaton]
                rw [ite_eq_left hodd, ite_eq_left hmod_eq, dite_eq_right (by omega : ¬ i + 1 < r)]
                exact Set.mem_singleton _
              · dsimp only; rw [ite_eq_left ⟨by omega, hflt⟩, frozenTape_update_succ w hflt]
            have hℓu : landau n ∣ p + 1 := (hdiv_all_iff (p + 1)).mpr fun j => by
              by_cases hje : j.val = i
              · simpa [hje] using hdvd_i
              · exact hprev_dvd j (by omega)
            have hf1_eq : f + 1 = p + 1 + r / 2 := by dsimp only [f]; omega
            have hb_seg1 : ∀ t, p + 1 ≤ t → t < p + 1 + r / 2 + 0 → w[t]? = some .b := by
              intro t h1 h2
              by_cases hltf : t < f
              · exact hb_seg t h1 hltf
              · have heq : t = f := by omega
                rw [heq, List.getElem?_eq_getElem hflt, hwf]
            rw [hAutomaton_det_acc_iff hn1 (Relation.ReflTransGen.single hst)
              (by dsimp only; omega)]
            have hcb := hAutomaton_checkB_spec hn1 w hu_a hu_na hℓu hIH
              (n - r / 2 - 1) 0 hrem_pos (by omega) (by omega) hb_seg1
            simp only [Nat.add_zero] at hcb
            have hcb' : (∃ c, (hAutomaton hn1).Reaches w
                ⟨.checkB ⟨0, hrem_pos⟩, f + 2, frozenTape w (f + 1)⟩ c ∧
                (hAutomaton hn1).IsAccepting w c) ↔ HasValidHFrom n (landau n) w p := by
              have hcfg : (⟨.checkB ⟨0, hrem_pos⟩, p + 1 + r / 2 + 1,
                  frozenTape w (p + 1 + r / 2)⟩ : FConfig BinSym (HState n ds)) =
                  ⟨.checkB ⟨0, hrem_pos⟩, f + 2, frozenTape w (f + 1)⟩ :=
                FConfig.ext rfl (by rw [← hf1_eq]) (congrArg (frozenTape w) hf1_eq.symm)
              rw [hcfg] at hcb; exact hcb
            exact hcb'
          · have hmod_ne : f % ds[i] ≠ hShift i % ds[i] := by
              rw [hf_shift]
              exact mt (mod_shift_iff ds[i] (p + 1) _ (hds_pos ⟨i, hi⟩)).mp hdvd_i
            have hcnt1 : (w.take (f + 1)).count .a % n = 0 := by
              rw [count_a_take_succ w hflt, hwf]; simpa using hcnt_f
            have hst : (hAutomaton hn1).Step w
                ⟨.div ⟨i, hi⟩ ⟨f % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩, f + 1, frozenTape w f⟩
                ⟨.scan ⟨(w.take (f + 1)).count .a % n, Nat.mod_lt _ (by omega)⟩,
                  f + 2, frozenTape w (f + 1)⟩ := by
              rw [ForgettingLA.step_iff]
              refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩
              · dsimp only
                rw [frozenTape_of_gt w hflt (by omega)]; simp only [Nat.succ_sub_one, hwf]
                dsimp only [hAutomaton]
                rw [ite_eq_left hodd, ite_eq_right hmod_ne, Set.mem_singleton_iff]
                exact Prod.ext (congrArg HState.scan (Fin.ext hcnt1)) rfl
              · dsimp only; rw [ite_eq_left ⟨by omega, hflt⟩, frozenTape_update_succ w hflt]
            have hnot_v : ¬ ValidHAt n (landau n) w (p + 1) := fun hv =>
              hdvd_i ((hdiv_all_iff (p + 1)).mp hv.2.2.2.2.1 ⟨i, hi⟩)
            have hnot_f1 : ¬ ValidHAt n (landau n) w (f + 1) := fun hv => by
              have ha := hv.2.2.1
              simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hflt, hwf] at ha; cases ha
            rw [hAutomaton_det_acc_iff hn1 (Relation.ReflTransGen.single hst)
              (by dsimp only; omega)]
            exact (hIH (f + 1) (by omega) (by omega)).trans
              (hasValidHFrom_iff_skip (by omega : 1 ≤ p + 1) (by omega) hflt
              hnot_v hb_seg hnot_f1).symm
  | succ rem ih_rem =>
    intro i hi hrem hfle hprev_dvd hb_seg
    have hrem' : r - 1 - i = rem + 1 := hrem
    have hi_lt : i + 1 < r := by omega
    let f := p + 1 + i / 2
    rcases Nat.mod_two_eq_zero_or_one i with hev | hodd
    · rw [ite_eq_left hev]
      have hsw := hAutomaton_div_rl hn1 w ⟨i, hi⟩ hev f hfle (f - 1) (by omega)
        (if i = 0 then 1 else 0) (f - 1) le_rfl
      rw [Nat.sub_self] at hsw
      rw [hAutomaton_det_acc_iff hn1 hsw (Nat.zero_le _)]
      have hsum_shift : (if i = 0 then 1 else 0) + (f - 1) = (p + 1) + hShift i := by
        dsimp only [hShift, f]; split_ifs <;> omega
      by_cases hdvd_i : ds[i] ∣ p + 1
      · have hmod_eq : ((if i = 0 then 1 else 0) + (f - 1)) % ds[i] = hShift i % ds[i] := by
          rw [hsum_shift]; exact (mod_shift_iff ds[i] (p + 1) _ (hds_pos ⟨i, hi⟩)).mpr hdvd_i
        have hst : (hAutomaton hn1).Step w
            ⟨.div ⟨i, hi⟩ ⟨((if i = 0 then 1 else 0) + (f - 1)) % ds[i],
              Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩, 0, frozenTape w f⟩
            ⟨.div ⟨i + 1, hi_lt⟩ (hZeroFin ⟨i + 1, hi_lt⟩), 1, frozenTape w f⟩ := by
          rw [ForgettingLA.step_iff]
          refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨Nat.zero_le _, ?_, rfl, ?_⟩⟩
          · dsimp only; rw [frozenTape_zero_pos]
            dsimp only [hAutomaton]
            rw [ite_eq_left hev, ite_eq_left hmod_eq, dite_eq_left hi_lt]
            exact Set.mem_singleton _
          · dsimp only; rw [ite_eq_right (by omega : ¬ (1 ≤ 0 ∧ 0 ≤ w.length))]
        have hnext_dvd : ∀ j : Fin r, j.val < i + 1 → ds[j.val] ∣ p + 1 := fun j hj => by
          by_cases hje : j.val = i
          · simpa [hje] using hdvd_i
          · exact hprev_dvd j (by omega)
        have hdiv_eq : (i + 1) / 2 = i / 2 := by omega
        rw [hAutomaton_det_acc_iff hn1 (Relation.ReflTransGen.single hst) (by dsimp only; omega)]
        have hih := ih_rem (i + 1) hi_lt (by omega) (by rw [hdiv_eq]; exact hfle)
          hnext_dvd (by rw [hdiv_eq]; exact hb_seg)
        rw [ite_eq_right (by omega : ¬ (i + 1) % 2 = 0), hdiv_eq] at hih
        exact hih
      · have hmod_ne : ((if i = 0 then 1 else 0) + (f - 1)) % ds[i] ≠ hShift i % ds[i] := by
          rw [hsum_shift]
          exact mt (mod_shift_iff ds[i] (p + 1) _ (hds_pos ⟨i, hi⟩)).mp hdvd_i
        have hst : (hAutomaton hn1).Step w
            ⟨.div ⟨i, hi⟩ ⟨((if i = 0 then 1 else 0) + (f - 1)) % ds[i],
              Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩, 0, frozenTape w f⟩
            ⟨.retScan, 1, frozenTape w f⟩ := by
          rw [ForgettingLA.step_iff]
          refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨Nat.zero_le _, ?_, rfl, ?_⟩⟩
          · dsimp only; rw [frozenTape_zero_pos]
            dsimp only [hAutomaton]
            rw [ite_eq_left hev, ite_eq_right hmod_ne]; exact Set.mem_singleton _
          · dsimp only; rw [ite_eq_right (by omega : ¬ (1 ≤ 0 ∧ 0 ≤ w.length))]
        have hnot_v : ¬ ValidHAt n (landau n) w (p + 1) := fun hv =>
          hdvd_i ((hdiv_all_iff (p + 1)).mp hv.2.2.2.2.1 ⟨i, hi⟩)
        rw [hAutomaton_det_acc_iff hn1 (Relation.ReflTransGen.single hst) (by dsimp only; omega)]
        exact hAutomaton_retScan_exit hn1 w (by omega) hfle hu_na hnot_v hb_seg hIH
    · rw [ite_eq_right (by omega : ¬ i % 2 = 0)]
      have hsw := hAutomaton_div_lr hn1 w ⟨i, hi⟩ hodd f hfle f le_rfl
      rw [hAutomaton_det_acc_iff hn1 hsw (by dsimp only; omega)]
      have hf_shift : f = (p + 1) + hShift i := by dsimp only [hShift, f]; omega
      by_cases hfend : f = w.length
      · have hnot_v : ¬ ValidHAt n (landau n) w (p + 1) := fun hv => by have := hv.2.1; omega
        constructor
        · intro hacc
          exfalso; refine hAutomaton_dead_not_acc hn1 w _ (by dsimp only; omega) ?_ hacc
          dsimp only; rw [hfend, frozenTape_rend w w.length (by omega)]; rfl
        · intro hv
          exact (not_hasValidHFrom_of_end (by omega : 1 ≤ p + 1) hnot_v (hfend ▸ hb_seg) hv).elim
      · have hflt : f < w.length := by omega
        have hcnt_f : (w.take f).count .a % n = 0 := by
          rw [count_a_b_segment w (by omega) hfle hb_seg]; exact Nat.mod_eq_zero_of_dvd hu_na
        cases hwf : w[f]'hflt with
        | a =>
          have hcnt1 : (w.take (f + 1)).count .a % n = 1 := by
            rw [count_a_take_succ w hflt, hwf, ite_eq_left rfl, Nat.add_mod, hcnt_f,
              Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hn1]
          have hst : (hAutomaton hn1).Step w
              ⟨.div ⟨i, hi⟩ ⟨f % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩, f + 1, frozenTape w f⟩
              ⟨.scan ⟨(w.take (f + 1)).count .a % n, Nat.mod_lt _ (by omega)⟩,
                f + 2, frozenTape w (f + 1)⟩ := by
            rw [ForgettingLA.step_iff]
            refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩
            · dsimp only; rw [frozenTape_of_gt w hflt (by omega)]; simp only [Nat.succ_sub_one, hwf]
              dsimp only [hAutomaton]; rw [ite_eq_left hodd, Set.mem_singleton_iff]
              exact Prod.ext (congrArg HState.scan (Fin.ext hcnt1)) rfl
            · dsimp only; rw [ite_eq_left ⟨by omega, hflt⟩, frozenTape_update_succ w hflt]
          have hnot_v : ¬ ValidHAt n (landau n) w (p + 1) := fun hv => by
            have hbt := hv.2.2.2.2.2 (i / 2) (by omega)
            rw [show p + 1 + i / 2 = f from rfl, List.getElem?_eq_getElem hflt, hwf] at hbt
            cases hbt
          have hnot_f1 : ¬ ValidHAt n (landau n) w (f + 1) := fun hv => by
            have h0 := Nat.mod_eq_zero_of_dvd hv.2.2.2.1; omega
          rw [hAutomaton_det_acc_iff hn1 (Relation.ReflTransGen.single hst) (by dsimp only; omega)]
          exact (hIH (f + 1) (by omega) (by omega)).trans
            (hasValidHFrom_iff_skip (by omega : 1 ≤ p + 1) (by omega) hflt
              hnot_v hb_seg hnot_f1).symm
        | b =>
          by_cases hdvd_i : ds[i] ∣ p + 1
          · have hmod_eq : f % ds[i] = hShift i % ds[i] := by
              rw [hf_shift]; exact (mod_shift_iff ds[i] (p + 1) _ (hds_pos ⟨i, hi⟩)).mpr hdvd_i
            have hst : (hAutomaton hn1).Step w
                ⟨.div ⟨i, hi⟩ ⟨f % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩, f + 1, frozenTape w f⟩
                ⟨.div ⟨i + 1, hi_lt⟩ (hZeroFin ⟨i + 1, hi_lt⟩), f, frozenTape w (f + 1)⟩ := by
              rw [ForgettingLA.step_iff]
              refine ⟨.left, ForgettingLA.stepDir_iff.mpr
                ⟨by dsimp only; omega, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩⟩
              · dsimp only
                rw [frozenTape_of_gt w hflt (by omega)]; simp only [Nat.succ_sub_one, hwf]
                dsimp only [hAutomaton]
                rw [ite_eq_left hodd, ite_eq_left hmod_eq, dite_eq_left hi_lt]
                exact Set.mem_singleton _
              · dsimp only; rw [ite_eq_left ⟨by omega, hflt⟩, frozenTape_update_succ w hflt]
            have hnext_dvd : ∀ j : Fin r, j.val < i + 1 → ds[j.val] ∣ p + 1 := fun j hj => by
              by_cases hje : j.val = i
              · simpa [hje] using hdvd_i
              · exact hprev_dvd j (by omega)
            have hdiv_eq : p + 1 + (i + 1) / 2 = f + 1 := by dsimp only [f]; omega
            have hb_seg1 : ∀ t, p + 1 ≤ t → t < p + 1 + (i + 1) / 2 → w[t]? = some .b := by
              intro t h1 h2
              by_cases hltf : t < f
              · exact hb_seg t h1 hltf
              · have heq : t = f := by omega
                rw [heq, List.getElem?_eq_getElem hflt, hwf]
            rw [hAutomaton_det_acc_iff hn1 (Relation.ReflTransGen.single hst)
              (by dsimp only; omega)]
            have hih := ih_rem (i + 1) hi_lt (by omega) (by omega) hnext_dvd hb_seg1
            rw [ite_eq_left (by omega : (i + 1) % 2 = 0),
              ite_eq_right (by omega : ¬ i + 1 = 0)] at hih
            have hcfg_eq :
                (⟨.div ⟨i + 1, hi_lt⟩ ⟨0 % ds[i + 1],
                  Nat.mod_lt _ (hds_pos ⟨i + 1, hi_lt⟩)⟩,
                  p + 1 + (i + 1) / 2 - 1, frozenTape w (p + 1 + (i + 1) / 2)⟩ :
                  FConfig BinSym (HState n ds)) =
                ⟨.div ⟨i + 1, hi_lt⟩ (hZeroFin ⟨i + 1, hi_lt⟩), f, frozenTape w (f + 1)⟩ := by
              refine FConfig.ext (congrArg (HState.div _) (Fin.ext (by simp [hZeroFin])))
                (by dsimp only [f]; omega) (congrArg (frozenTape w) hdiv_eq)
            rw [hcfg_eq] at hih
            exact hih
          · have hmod_ne : f % ds[i] ≠ hShift i % ds[i] := by
              rw [hf_shift]
              exact mt (mod_shift_iff ds[i] (p + 1) _ (hds_pos ⟨i, hi⟩)).mp hdvd_i
            have hcnt1 : (w.take (f + 1)).count .a % n = 0 := by
              rw [count_a_take_succ w hflt, hwf]; simpa using hcnt_f
            have hst : (hAutomaton hn1).Step w
                ⟨.div ⟨i, hi⟩ ⟨f % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩, f + 1, frozenTape w f⟩
                ⟨.scan ⟨(w.take (f + 1)).count .a % n, Nat.mod_lt _ (by omega)⟩,
                  f + 2, frozenTape w (f + 1)⟩ := by
              rw [ForgettingLA.step_iff]
              refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩
              · dsimp only
                rw [frozenTape_of_gt w hflt (by omega)]; simp only [Nat.succ_sub_one, hwf]
                dsimp only [hAutomaton]
                rw [ite_eq_left hodd, ite_eq_right hmod_ne, Set.mem_singleton_iff]
                exact Prod.ext (congrArg HState.scan (Fin.ext hcnt1)) rfl
              · dsimp only; rw [ite_eq_left ⟨by omega, hflt⟩, frozenTape_update_succ w hflt]
            have hnot_v : ¬ ValidHAt n (landau n) w (p + 1) := fun hv =>
              hdvd_i ((hdiv_all_iff (p + 1)).mp hv.2.2.2.2.1 ⟨i, hi⟩)
            have hnot_f1 : ¬ ValidHAt n (landau n) w (f + 1) := fun hv => by
              have ha := hv.2.2.1
              simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hflt, hwf] at ha; cases ha
            rw [hAutomaton_det_acc_iff hn1 (Relation.ReflTransGen.single hst)
              (by dsimp only; omega)]
            exact (hIH (f + 1) (by omega) (by omega)).trans
              (hasValidHFrom_iff_skip (by omega : 1 ≤ p + 1) (by omega) hflt
              hnot_v hb_seg hnot_f1).symm

/-- **Theorem 11 (line 1073)**: for every integer `n > 1`, the language `langH n (landau n)` is
accepted by a deterministic forgetting 1-limited automaton (`D-F-1-LA`) with at most `3 * n + 2`
(`O(n)`) states. -/
theorem langH_landau_dfla {n : ℕ} (hn1 : 1 < n) :
    ∃ (Q : Type) (_ : Fintype Q) (M : ForgettingLA BinSym Q),
      Fintype.card Q ≤ 3 * n + 2 ∧ M.IsDeterministic ∧ M.accepts = langH n (landau n) := by
  have hsum_le : (primePowerList (landau n)).sum ≤ n :=
    (primePowerList_sum (landau n)) ▸ primePowSum_landau_le n
  have hcard : Fintype.card (HState n (primePowerList (landau n))) ≤ 3 * n + 2 := by
    rw [card_hState]; omega
  refine ⟨HState n (primePowerList (landau n)), inferInstance, hAutomaton hn1,
    hcard, hAutomaton_det hn1, ?_⟩
  ext w
  rw [ForgettingLA.mem_accepts, mem_langH_iff_exists_validHAt]
  suffices hmain : ∀ d (p : ℕ), p ≤ w.length → w.length - p = d →
      (HScanAcc hn1 w p ↔ HasValidHFrom n (landau n) w p) by
    have h0 := hmain w.length 0 (Nat.zero_le _) (Nat.sub_zero _)
    have hinit : (⟨.scan ⟨(w.take 0).count .a % n, Nat.mod_lt _ (by omega)⟩, 0 + 1,
        frozenTape w 0⟩ : FConfig BinSym (HState n (primePowerList (landau n)))) =
        (hAutomaton hn1).initCfg w :=
      FConfig.ext (by rw [ForgettingLA.initCfg_state]; simp [hAutomaton])
        (ForgettingLA.initCfg_pos (hAutomaton hn1) w).symm
        ((initTape_eq_frozenTape_zero w).symm.trans (ForgettingLA.initCfg_tape _ w).symm)
    dsimp only [HScanAcc] at h0
    rw [hinit] at h0
    exact h0
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p hpw hd
    by_cases hpend : p = w.length
    · subst hpend
      constructor
      · intro hacc
        exfalso
        refine hAutomaton_dead_not_acc hn1 w _ le_rfl ?_ hacc
        dsimp only; rw [frozenTape_rend w w.length (by omega)]; rfl
      · rintro ⟨u_len, hgt, _, hle, _⟩; omega
    have hplt : p < w.length := by omega
    have hIH : ∀ q (hq : p < q) (hqw : q ≤ w.length),
        HScanAcc hn1 w q ↔ HasValidHFrom n (landau n) w q := fun q hq hqw =>
      ih (w.length - q) (by omega) q hqw rfl
    cases hwp : w[p]'hplt with
    | b =>
      have hcnt : (w.take (p + 1)).count .a % n = (w.take p).count .a % n := by
        rw [count_a_take_succ w hplt, hwp]; simp
      have hstep : (hAutomaton hn1).Step w
          ⟨.scan ⟨(w.take p).count .a % n, Nat.mod_lt _ (by omega)⟩, p + 1, frozenTape w p⟩
          ⟨.scan ⟨(w.take (p + 1)).count .a % n, Nat.mod_lt _ (by omega)⟩,
            p + 2, frozenTape w (p + 1)⟩ := by
        rw [ForgettingLA.step_iff]
        refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩
        · dsimp only; rw [frozenTape_of_gt w hplt (by omega)]; simp only [Nat.succ_sub_one, hwp]
          simp [hAutomaton, hcnt]
        · dsimp only; rw [ite_eq_left ⟨by omega, hplt⟩, frozenTape_update_succ w hplt]
      have hiff := hAutomaton_det_acc_iff hn1 (Relation.ReflTransGen.single hstep)
        (by dsimp only; omega)
      have hv_iff : HasValidHFrom n (landau n) w p ↔ HasValidHFrom n (landau n) w (p + 1) := by
        constructor
        · rintro ⟨u', hu', hv'⟩
          by_cases heq : u' = p + 1
          · have ha := hv'.2.2.1; rw [heq] at ha
            simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hplt, hwp] at ha; cases ha
          · exact ⟨u', by omega, hv'⟩
        · rintro ⟨u', hu', hv'⟩; exact ⟨u', by omega, hv'⟩
      exact hiff.trans ((hIH (p + 1) (by omega) (by omega)).trans hv_iff.symm)
    | a =>
      have hcnt_succ : (w.take (p + 1)).count .a = (w.take p).count .a + 1 := by
        rw [count_a_take_succ w hplt, hwp]; simp
      by_cases hlt_n : (w.take p).count .a % n + 1 < n
      · have hcnt : (w.take (p + 1)).count .a % n = (w.take p).count .a % n + 1 := by
          rw [hcnt_succ, Nat.add_mod, Nat.mod_eq_of_lt hn1, Nat.mod_eq_of_lt hlt_n]
        have hstep : (hAutomaton hn1).Step w
            ⟨.scan ⟨(w.take p).count .a % n, Nat.mod_lt _ (by omega)⟩, p + 1, frozenTape w p⟩
            ⟨.scan ⟨(w.take (p + 1)).count .a % n, Nat.mod_lt _ (by omega)⟩,
              p + 2, frozenTape w (p + 1)⟩ := by
          rw [ForgettingLA.step_iff]
          refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩
          · dsimp only; rw [frozenTape_of_gt w hplt (by omega)]; simp only [Nat.succ_sub_one, hwp]
            dsimp only [hAutomaton]; rw [dite_eq_left hlt_n, Set.mem_singleton_iff]
            exact Prod.ext (congrArg HState.scan (Fin.ext hcnt)) rfl
          · dsimp only; rw [ite_eq_left ⟨by omega, hplt⟩, frozenTape_update_succ w hplt]
        have hiff := hAutomaton_det_acc_iff hn1 (Relation.ReflTransGen.single hstep)
          (by dsimp only; omega)
        have hv_iff : HasValidHFrom n (landau n) w p ↔ HasValidHFrom n (landau n) w (p + 1) := by
          constructor
          · rintro ⟨u', hu', hv'⟩
            by_cases heq : u' = p + 1
            · have hdvd := hv'.2.2.2.1; rw [heq] at hdvd
              have h0 := Nat.mod_eq_zero_of_dvd hdvd; omega
            · exact ⟨u', by omega, hv'⟩
          · rintro ⟨u', hu', hv'⟩; exact ⟨u', by omega, hv'⟩
        exact hiff.trans ((hIH (p + 1) (by omega) (by omega)).trans hv_iff.symm)
      · have hu_a : w[p]? = some .a := by rw [List.getElem?_eq_getElem hplt, hwp]
        have hu_na : n ∣ (w.take (p + 1)).count .a := by
          apply Nat.dvd_of_mod_eq_zero
          have hmod_lt : (w.take p).count .a % n < n := Nat.mod_lt _ (by omega)
          have hmod_eq : (w.take p).count .a % n + 1 = n := by omega
          rw [hcnt_succ, Nat.add_mod, Nat.mod_eq_of_lt hn1, hmod_eq, Nat.mod_self]
        have hr_pos : 0 < (primePowerList (landau n)).length :=
          landau_primePowerList_length_pos hn1
        have hds0_pos : 0 < (primePowerList (landau n))[0]'hr_pos :=
          lt_trans Nat.zero_lt_one (primePowerList_gt_one (List.getElem_mem hr_pos))
        have hstep0 : (hAutomaton hn1).Step w
            ⟨.scan ⟨(w.take p).count .a % n, Nat.mod_lt _ (by omega)⟩, p + 1, frozenTape w p⟩
            ⟨.div ⟨0, hr_pos⟩ ⟨1 % (primePowerList (landau n))[0], Nat.mod_lt _ hds0_pos⟩,
              p, frozenTape w (p + 1)⟩ := by
          rw [ForgettingLA.step_iff]
          refine ⟨.left, ForgettingLA.stepDir_iff.mpr
            ⟨by dsimp only; omega, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩⟩
          · dsimp only; rw [frozenTape_of_gt w hplt (by omega)]; simp only [Nat.succ_sub_one, hwp]
            dsimp only [hAutomaton]; rw [dite_eq_right hlt_n]; exact Set.mem_singleton _
          · dsimp only; rw [ite_eq_left ⟨by omega, hplt⟩, frozenTape_update_succ w hplt]
        dsimp only [HScanAcc]
        rw [hAutomaton_det_acc_iff hn1 (Relation.ReflTransGen.single hstep0) (by dsimp only; omega)]
        have h0 := hAutomaton_div_spec hn1 w hu_a hu_na hIH
          ((primePowerList (landau n)).length - 1) 0 hr_pos (by omega) (by omega)
          (fun _ hj => absurd hj (Nat.not_lt_zero _)) (fun t h1 h2 => by omega)
        simpa using h0

end Papers.arxiv_2307_16700
