module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.ConvexGeometry
public import Papers.arxiv_2303_00147.CrossingFreeDefs
public import Papers.arxiv_2303_00147.CrossingFreeBound

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bound on Non-Crossing Paths (Section 3.1)

Formalizes the repaired upper bound corresponding to Lemma 3.2 (`lem:path-upper`) of Eppstein
(2023):

$$\log \#\mathrm{path}(S) = O\!\left(\log n + k\left(\log\frac{n}{k+1} + 1\right)\right),$$

where $n = |S|$ and $k = \mathrm{offline}(S)$. (The paper's literal formula omits the $+1$ term
inside the factor multiplying $k$, which fails when $k = n - 2$ on convex $n$-gons; see
`Nonlinearity.lean` for the compiling refutation of the literal formula.)

## Main results

* `choose_le_exp_mul_div_pow`: universal binomial upper bound
  `Nat.choose n m ≤ (Real.exp 1 * n / m) ^ m` for `1 ≤ m`, `1 ≤ n`.
* `choose_le_exp_of_le_mul_add`: logarithmic binomial bound for `j ≤ a * k + b` and `k ≤ n`.
* `eq_or_reverse_of_pathEdges_eq`: a nodup path sequence of length `≥ 2` is determined up to
  reversal by its undirected edge set.
* `numNoncrossingPaths_le_combinatorial`: explicit combinatorial upper bound in terms of
  `offline S` and the crossing-free graph base constant `C`.
* `exists_log_numNoncrossingPaths_le`: repaired `lem:path-upper` for all `2 ≤ S.card`.
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-- Universal real upper bound on binomial coefficients: for `1 ≤ m` and `1 ≤ n`,
`(Nat.choose n m : ℝ) ≤ (Real.exp 1 * (n : ℝ) / m) ^ m`. -/
theorem choose_le_exp_mul_div_pow {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (Nat.choose n m : ℝ) ≤ (Real.exp 1 * (n : ℝ) / m) ^ m := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases hmn : m ≤ n
  · let t : ℝ := (m : ℝ) / n
    have ht_pos : 0 < t := div_pos hm_pos hn_pos
    have hterm : (Nat.choose n m : ℝ) * t ^ m ≤ (t + 1) ^ n := by
      rw [add_pow]
      have hmem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum
        (f := fun j ↦ t ^ j * 1 ^ (n - j) * (Nat.choose n j : ℝ))
        (fun j _ ↦ by positivity) hmem
      simpa [one_pow, mul_one, mul_comm] using hle
    have hexp : (t + 1) ^ n ≤ Real.exp m := by
      calc (t + 1) ^ n ≤ (Real.exp t) ^ n :=
            pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp t) n
        _ = Real.exp ((n : ℝ) * t) := (Real.exp_nat_mul t n).symm
        _ = Real.exp m := by congr 1; dsimp only [t]; field_simp [hn_pos.ne']
    have hcomb : (Nat.choose n m : ℝ) * t ^ m ≤ Real.exp m := hterm.trans hexp
    have hdiv := (le_div_iff₀ (pow_pos ht_pos m)).mpr hcomb
    calc (Nat.choose n m : ℝ) ≤ Real.exp m / t ^ m := hdiv
      _ = (Real.exp 1) ^ m / ((m : ℝ) / n) ^ m := by rw [← Real.exp_nat_mul, mul_one]
      _ = (Real.exp 1 * (n : ℝ) / m) ^ m := by
          rw [← div_pow]; congr 1; field_simp [hn_pos.ne', hm_pos.ne']
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    positivity

/-- Uniform exponential upper bound on `Nat.choose n j` whenever `1 ≤ n`, `k ≤ n`, `1 ≤ a`,
`2 ≤ a ∨ 1 ≤ b`, and `j ≤ a * k + b`:
`(Nat.choose n j : ℝ) ≤ Real.exp ((a * k + b) * (log(n / (k + 1)) + 2))`. -/
theorem choose_le_exp_of_le_mul_add {n k j a b : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n)
    (hj : j ≤ a * k + b) (ha : 1 ≤ a) (hab : 2 ≤ a ∨ 1 ≤ b) :
    (Nat.choose n j : ℝ) ≤
      Real.exp (((a * k + b : ℕ) : ℝ) * (Real.log ((n : ℝ) / (k + 1 : ℝ)) + 2)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hratio_ge : (1 / 2 : ℝ) ≤ (n : ℝ) / (k + 1 : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hk1_pos]
    have h1 : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlog_ge : -1 ≤ Real.log ((n : ℝ) / (k + 1 : ℝ)) := by
    have h1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) he
    have h2 : Real.exp (-1 : ℝ) ≤ (n : ℝ) / (k + 1 : ℝ) := h1.trans hratio_ge
    calc (-1 : ℝ) = Real.log (Real.exp (-1 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log ((n : ℝ) / (k + 1 : ℝ)) := Real.log_le_log (Real.exp_pos _) h2
  have hlog2_nn : 0 ≤ Real.log ((n : ℝ) / (k + 1 : ℝ)) + 2 := by linarith
  by_cases hj0 : j = 0
  · subst hj0
    rw [Nat.choose_zero_right, Nat.cast_one]
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hlog2_nn)
  · have hj_pos : 1 ≤ j := Nat.pos_of_ne_zero hj0
    have hj_rpos : (0 : ℝ) < j := by exact_mod_cast hj_pos
    have h1 := choose_le_exp_mul_div_pow hn hj_pos
    have hexp_eq : (Real.exp 1 * (n : ℝ) / j) ^ j =
        Real.exp ((j : ℝ) * (Real.log ((n : ℝ) / j) + 1)) := by
      have hpos : 0 < Real.exp 1 * (n : ℝ) / j := by positivity
      rw [← Real.exp_log (pow_pos hpos j), Real.log_pow]
      congr 1
      have hdiv : Real.exp 1 * (n : ℝ) / j = Real.exp 1 * ((n : ℝ) / j) := by ring
      rw [hdiv, Real.log_mul (Real.exp_pos 1).ne' (div_pos hn_pos hj_rpos).ne', Real.log_exp]
      ring
    rw [hexp_eq] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hj_le_r : (j : ℝ) ≤ ((a * k + b : ℕ) : ℝ) := by exact_mod_cast hj
    by_cases hjk : j ≤ k + 1
    · have hlog_split : Real.log ((n : ℝ) / j) =
          Real.log ((n : ℝ) / (k + 1 : ℝ)) + Real.log ((k + 1 : ℝ) / j) := by
        rw [← Real.log_mul (div_pos hn_pos hk1_pos).ne' (div_pos hk1_pos hj_rpos).ne']
        congr 1; field_simp [hk1_pos.ne', hj_rpos.ne']
      have hlog_sub : Real.log ((k + 1 : ℝ) / j) ≤ (k + 1 : ℝ) / j - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk1_pos hj_rpos)
      have hmul_sub : (j : ℝ) * Real.log ((k + 1 : ℝ) / j) ≤ (k + 1 : ℝ) - j := by
        calc (j : ℝ) * Real.log ((k + 1 : ℝ) / j)
            ≤ (j : ℝ) * ((k + 1 : ℝ) / j - 1) := mul_le_mul_of_nonneg_left hlog_sub hj_rpos.le
          _ = (k + 1 : ℝ) - j := by field_simp [hj_rpos.ne']
      have hstep1 : (j : ℝ) * (Real.log ((n : ℝ) / j) + 1) ≤
          (j : ℝ) * Real.log ((n : ℝ) / (k + 1 : ℝ)) + (k + 1 : ℝ) := by
        rw [hlog_split]; linarith
      have hkb : k + 1 ≤ a * k + b := by
        by_cases hk0 : k = 0
        · subst hk0; omega
        · rcases hab with ha2 | hb1 <;> nlinarith
      have hk1_le : (k + 1 : ℝ) ≤ ((a * k + b : ℕ) : ℝ) := by exact_mod_cast hkb
      have hlog1_nn : 0 ≤ Real.log ((n : ℝ) / (k + 1 : ℝ)) + 1 := by linarith
      have h1' : (j : ℝ) * (Real.log ((n : ℝ) / (k + 1 : ℝ)) + 1) ≤
          ((a * k + b : ℕ) : ℝ) * (Real.log ((n : ℝ) / (k + 1 : ℝ)) + 1) :=
        mul_le_mul_of_nonneg_right hj_le_r hlog1_nn
      linarith
    · push Not at hjk
      have hlog_le : Real.log ((n : ℝ) / j) ≤ Real.log ((n : ℝ) / (k + 1 : ℝ)) :=
        Real.log_le_log (div_pos hn_pos hj_rpos)
          (div_le_div_of_nonneg_left hn_pos.le hk1_pos (by exact_mod_cast hjk.le))
      have h1' : (j : ℝ) * (Real.log ((n : ℝ) / j) + 1) ≤
          (j : ℝ) * (Real.log ((n : ℝ) / (k + 1 : ℝ)) + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hj_rpos.le
      exact h1'.trans (mul_le_mul_of_nonneg_right hj_le_r hlog2_nn)

/-- The undirected edge finset of a vertex list `l`. -/
def pathEdges {α : Type*} [DecidableEq α] : List α → Finset (Sym2 α)
  | [] => ∅
  | [_] => ∅
  | a :: b :: rest => insert s(a, b) (pathEdges (b :: rest))

/-- Membership characterization for `pathEdges`. -/
theorem mem_pathEdges_iff {α : Type*} [DecidableEq α] {l : List α} {e : Sym2 α} :
    e ∈ pathEdges l ↔ ∃ (i : ℕ) (hi : i + 1 < l.length), e = s(l[i], l[i + 1]) := by
  induction l with
  | nil => simp [pathEdges]
  | cons a rest ih =>
      cases rest with
      | nil => simp [pathEdges]
      | cons b rest' =>
          simp only [pathEdges, Finset.mem_insert, ih]
          constructor
          · rintro (rfl | ⟨i, hi, rfl⟩)
            · exact ⟨0, by simp, rfl⟩
            · exact ⟨i + 1, by simp at hi ⊢; omega, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            cases i with
            | zero => exact Or.inl rfl
            | succ i' => exact Or.inr ⟨i', by simp at hi ⊢; omega, rfl⟩

/-- Every endpoint of an edge in `pathEdges l` belongs to `l`. -/
theorem mem_of_mem_pathEdges {α : Type*} [DecidableEq α] {l : List α} {x y : α}
    (h : s(x, y) ∈ pathEdges l) : x ∈ l ∧ y ∈ l := by
  obtain ⟨i, hi, heq⟩ := mem_pathEdges_iff.mp h
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨List.getElem_mem (by omega), List.getElem_mem hi⟩
  · exact ⟨List.getElem_mem hi, List.getElem_mem (by omega)⟩

/-- `pathEdges` is invariant under list reversal. -/
theorem pathEdges_reverse {α : Type*} [DecidableEq α] (l : List α) :
    pathEdges l.reverse = pathEdges l := by
  ext e
  simp only [mem_pathEdges_iff, List.length_reverse]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨l.length - 2 - i, by omega, ?_⟩
    rw [List.getElem_reverse, List.getElem_reverse, Sym2.eq_swap]
    exact congrArg₂ (fun x y ↦ s(x, y)) (by congr 1; omega) (by congr 1; omega)
  · rintro ⟨i, hi, rfl⟩
    refine ⟨l.length - 2 - i, by omega, ?_⟩
    rw [List.getElem_reverse, List.getElem_reverse, Sym2.eq_swap]
    exact congrArg₂ (fun x y ↦ s(x, y)) (by congr 1; omega) (by congr 1; omega)

/-- Two vertices are adjacent in `pathEdges l` iff they appear at consecutive indices in `l`. -/
theorem mem_pathEdges_getElem_iff {α : Type*} [DecidableEq α] {l : List α} {x y : α} :
    s(x, y) ∈ pathEdges l ↔
      ∃ (i : ℕ) (hi : i + 1 < l.length),
        (l[i] = x ∧ l[i + 1] = y) ∨ (l[i] = y ∧ l[i + 1] = x) := by
  rw [mem_pathEdges_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, heq⟩
    exact ⟨i, hi, by rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  · rintro ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨i, hi, rfl⟩
    · exact ⟨i, hi, Sym2.eq_swap⟩

/-- Two nodup lists of length `≥ 2` with the same `pathEdges` are equal or reversals. -/
theorem eq_or_reverse_of_pathEdges_eq {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup) (hlen₁ : 2 ≤ l₁.length) (hlen₂ : 2 ≤ l₂.length)
    (heq : pathEdges l₁ = pathEdges l₂) : l₁ = l₂ ∨ l₁ = l₂.reverse := by
  have huniq_start : ∀ {l : List α}, l.Nodup → (hl : 2 ≤ l.length) → ∀ z,
      s(l[0]'(by omega), z) ∈ pathEdges l ↔ z = l[1]'(by omega) := by
    intro l hnd hl z
    rw [mem_pathEdges_getElem_iff]
    constructor
    · rintro ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hi0 : i = 0 := (List.Nodup.getElem_inj_iff hnd).mp h1
        subst hi0; exact h2.symm
      · have hi1 : i + 1 = 0 := (List.Nodup.getElem_inj_iff hnd).mp h2
        omega
    · rintro rfl; exact ⟨0, hl, Or.inl ⟨rfl, rfl⟩⟩
  have htwo_mid : ∀ {l : List α}, l.Nodup → ∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < l.length),
      ∃ u v, u ≠ v ∧ s(l[k], u) ∈ pathEdges l ∧ s(l[k], v) ∈ pathEdges l := by
    intro l hnd k hk0 hk1
    refine ⟨l[k - 1]'(by omega), l[k + 1]'hk1, fun h ↦ ?_, ?_, ?_⟩
    · have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
    · rw [mem_pathEdges_getElem_iff]
      exact ⟨k - 1, by omega, Or.inr ⟨rfl, by congr 1; omega⟩⟩
    · rw [mem_pathEdges_getElem_iff]
      exact ⟨k, hk1, Or.inl ⟨rfl, rfl⟩⟩
  have heq_of_head : ∀ {a b : List α}, a.Nodup → b.Nodup → (hla : 2 ≤ a.length) →
      (hlb : 2 ≤ b.length) → pathEdges a = pathEdges b →
      a[0]'(by omega) = b[0]'(by omega) → a = b := by
    intro a b hnda hndb hla hlb hedge h0
    have hstep : ∀ (k : ℕ), (hk_a : k < a.length) → (hk_b : k < b.length) → a[k] = b[k] := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
          intro hka hkb
          match k with
          | 0 => exact h0
          | 1 =>
              have h1a : s(a[0]'(by omega), a[1]'(by omega)) ∈ pathEdges b := by
                rw [← hedge]; exact (huniq_start hnda hla (a[1]'(by omega))).mpr rfl
              rw [h0] at h1a
              exact (huniq_start hndb hlb (a[1]'(by omega))).mp h1a
          | m + 2 =>
              have hprev1 := ih (m + 1) (by omega) (by omega) (by omega)
              have hprev0 := ih m (by omega) (by omega) (by omega)
              have hmem_b : s(b[m + 1]'(by omega), a[m + 2]'hka) ∈ pathEdges b := by
                rw [← hprev1, ← hedge, mem_pathEdges_getElem_iff]
                exact ⟨m + 1, hka, Or.inl ⟨rfl, rfl⟩⟩
              obtain ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := mem_pathEdges_getElem_iff.mp hmem_b
              · have hi_eq : i = m + 1 := (List.Nodup.getElem_inj_iff hndb).mp h1
                subst hi_eq; exact h2.symm
              · have hi_eq : i + 1 = m + 1 := (List.Nodup.getElem_inj_iff hndb).mp h2
                have h1' : b[m]'(by omega) = a[m + 2]'hka := by
                  convert h1 using 1; congr 1; omega
                have heq_prev : a[m + 2]'hka = a[m]'(by omega) := h1'.symm.trans hprev0.symm
                have := (List.Nodup.getElem_inj_iff hnda).mp heq_prev
                omega
    have hlen_eq : a.length = b.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have heq_last := hstep (a.length - 1) (by omega) (by omega)
        obtain ⟨u, v, huv, hu, hv⟩ := htwo_mid hndb (a.length - 1) (by omega) (by omega)
        rw [← heq_last, ← hedge] at hu hv
        have huniq_end : ∀ z, s(a[a.length - 1]'(by omega), z) ∈ pathEdges a →
            z = a[a.length - 2]'(by omega) := by
          intro z hz
          obtain ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := mem_pathEdges_getElem_iff.mp hz
          · have := (List.Nodup.getElem_inj_iff hnda).mp h1; omega
          · have hi_eq : i + 1 = a.length - 1 := (List.Nodup.getElem_inj_iff hnda).mp h2
            rw [← h1]; congr 1; omega
        exact huv ((huniq_end u hu).trans (huniq_end v hv).symm)
      · have heq_last := hstep (b.length - 1) (by omega) (by omega)
        obtain ⟨u, v, huv, hu, hv⟩ := htwo_mid hnda (b.length - 1) (by omega) (by omega)
        rw [heq_last, hedge] at hu hv
        have huniq_end : ∀ z, s(b[b.length - 1]'(by omega), z) ∈ pathEdges b →
            z = b[b.length - 2]'(by omega) := by
          intro z hz
          obtain ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := mem_pathEdges_getElem_iff.mp hz
          · have := (List.Nodup.getElem_inj_iff hndb).mp h1; omega
          · have hi_eq : i + 1 = b.length - 1 := (List.Nodup.getElem_inj_iff hndb).mp h2
            rw [← h1]; congr 1; omega
        exact huv ((huniq_end u hu).trans (huniq_end v hv).symm)
    exact List.ext_getElem hlen_eq fun i hi₁ hi₂ ↦ hstep i hi₁ hi₂
  have hl₁0_mem : l₁[0]'(by omega) ∈ l₂ :=
    (mem_of_mem_pathEdges (heq ▸ (huniq_start hnd₁ hlen₁ (l₁[1]'(by omega))).mpr rfl)).1
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hl₁0_mem
  by_cases hidx0 : idx = 0
  · subst hidx0
    exact Or.inl (heq_of_head hnd₁ hnd₂ hlen₁ hlen₂ heq hidx_eq.symm)
  · by_cases hidx_last : idx = l₂.length - 1
    · right
      have hhead_rev : l₁[0]'(by omega) =
          l₂.reverse[0]'(by rw [List.length_reverse]; omega) := by
        rw [List.getElem_reverse]
        convert hidx_eq.symm using 1; congr 1; omega
      exact heq_of_head hnd₁ (List.nodup_reverse.mpr hnd₂) hlen₁
        (by rw [List.length_reverse]; exact hlen₂)
        (by rw [pathEdges_reverse]; exact heq) hhead_rev
    · exfalso
      obtain ⟨u, v, huv, hu, hv⟩ := htwo_mid hnd₂ idx (by omega) (by omega)
      rw [hidx_eq, ← heq] at hu hv
      exact huv (((huniq_start hnd₁ hlen₁ u).mp hu).trans ((huniq_start hnd₁ hlen₁ v).mp hv).symm)

/-- Every non-crossing path sequence `l` in `S` has `pathEdges l ∈ crossingFreeGraphs S`. -/
theorem pathEdges_mem_crossingFreeGraphs {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {l : List (EuclideanSpace ℝ (Fin 2))} (h : IsNoncrossingPathSeq S l) :
    pathEdges l ∈ crossingFreeGraphs S := by
  rw [mem_crossingFreeGraphs_iff, isCrossingFreeGraph_iff]
  rcases isNoncrossingPathSeq_iff.mp h with ⟨hnd, hmem, hopen, hnc⟩
  refine ⟨fun e he ↦ ?_, fun u v huv ↦ ?_, fun u₁ v₁ u₂ v₂ h1 h2 hne ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := mem_pathEdges_iff.mp he
    refine mem_allPairs_iff.mpr ⟨hmem _ (List.getElem_mem (by omega)), hmem _ (List.getElem_mem hi),
      fun hEq ↦ ?_⟩
    have := (List.Nodup.getElem_inj_iff hnd).mp hEq; omega
  · obtain ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := mem_pathEdges_getElem_iff.mp huv
    · exact hopen i hi
    · rw [openSegment_symm]; exact hopen i hi
  · obtain ⟨i, hi, h1'⟩ := mem_pathEdges_getElem_iff.mp h1
    obtain ⟨j, hj, h2'⟩ := mem_pathEdges_getElem_iff.mp h2
    have hij : i ≠ j := by
      rintro rfl
      rcases h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2' with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · exact hne (by rw [h2a, h2b])
      · exact hne (by rw [← h2a, ← h2b, Sym2.eq_swap])
      · exact hne (by rw [← h2a, ← h2b, Sym2.eq_swap])
      · exact hne (by rw [h2a, h2b])
    have hnc_ij := hnc i j hi hj hij
    rcases h1' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnc_ij
    · exact hnc_ij.swap_right
    · exact hnc_ij.swap_left
    · exact hnc_ij.swap_left.swap_right

/-- Helper: ordering a finite collinear point set `L_pts` along its supporting line so that
strictly intermediate points lie on `openSegment`. -/
theorem exists_collinear_ordering {L_pts : Finset (EuclideanSpace ℝ (Fin 2))}
    (hcol : Collinear ℝ (L_pts : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ ord : List (EuclideanSpace ℝ (Fin 2)),
      ord.Nodup ∧ (∀ p, p ∈ ord ↔ p ∈ L_pts) ∧
      ∀ (i j k : ℕ) (hi : i < ord.length) (hj : j < ord.length) (hk : k < ord.length),
        i < j → j < k → ord[j] ∈ openSegment ℝ ord[i] ord[k] := by
  classical
  by_cases hcard : L_pts.card ≤ 1
  · refine ⟨L_pts.toList, Finset.nodup_toList L_pts, fun p ↦ Finset.mem_toList,
      fun i j k hi hj hk hij hjk ↦ ?_⟩
    rw [Finset.length_toList] at hk; omega
  · push Not at hcard
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun p ↦ (p 0 - a 0) * (b 0 - a 0) + (p 1 - a 1) * (b 1 - a 1)
    let D : ℝ := (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2
    have hD_pos : 0 < D := by
      have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
        by_contra h0; push Not at h0
        exact hab (eq_of_coord_eq (by linarith) (by linarith)).symm
      rcases hne with hx | hy
      · have : 0 < (b 0 - a 0) ^ 2 := sq_pos_of_ne_zero hx
        have : 0 ≤ (b 1 - a 1) ^ 2 := sq_nonneg _
        dsimp only [D]; linarith
      · have : 0 ≤ (b 0 - a 0) ^ 2 := sq_nonneg _
        have : 0 < (b 1 - a 1) ^ 2 := sq_pos_of_ne_zero hy
        dsimp only [D]; linarith
    have hparam : ∀ p ∈ L_pts, p = a + (φ p / D) • (b - a) := by
      intro p hp
      have hor0 : orient2D a b p = 0 := by
        rw [← collinear_triple_iff_orient2D_eq_zero]
        refine hcol.subset ?_
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> [exact ha; exact hb; exact hp]
      rw [orient2D_eq] at hor0
      apply eq_of_coord_eq <;>
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        have hD_ne : D ≠ 0 := hD_pos.ne'
        field_simp [hD_ne]
        dsimp only [φ, D]
        first
        | linear_combination (b 1 - a 1) * (-hor0)
        | linear_combination (b 0 - a 0) * hor0
    let ord := L_pts.toList.mergeSort (fun x y ↦ decide (φ x ≤ φ y))
    have hperm : ord.Perm L_pts.toList := List.mergeSort_perm _ _
    have hnd : ord.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList L_pts)
    have hmem : ∀ p, p ∈ ord ↔ p ∈ L_pts := fun p ↦ by
      rw [hperm.mem_iff, Finset.mem_toList]
    have hsorted : ord.Pairwise (fun x y ↦ φ x ≤ φ y) := by
      have hp := List.pairwise_mergeSort (le := fun x y ↦ decide (φ x ≤ φ y))
        (fun x y z h1 h2 ↦
          decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
        (fun x y ↦ by
          rw [Bool.or_eq_true]
          rcases le_total (φ x) (φ y) with h | h
          · exact Or.inl (decide_eq_true h)
          · exact Or.inr (decide_eq_true h))
        L_pts.toList
      exact hp.imp fun h ↦ of_decide_eq_true h
    have hstrict : ∀ (i j : ℕ) (hi : i < ord.length) (hj : j < ord.length),
        i < j → φ ord[i] < φ ord[j] := by
      intro i j hi hj hij
      have hle : φ ord[i] ≤ φ ord[j] := List.pairwise_iff_getElem.mp hsorted i j hi hj hij
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hp1 := hparam ord[i] ((hmem _).mp (List.getElem_mem hi))
      have hp2 := hparam ord[j] ((hmem _).mp (List.getElem_mem hj))
      have hp_eq : ord[i] = ord[j] := by rw [hp1, hp2, heq]
      have := (List.Nodup.getElem_inj_iff hnd).mp hp_eq
      omega
    refine ⟨ord, hnd, hmem, fun i j k hi hj hk hij hjk ↦ ?_⟩
    have h1 := hstrict i j hi hj hij
    have h2 := hstrict j k hj hk hjk
    rw [openSegment_eq_image_lineMap]
    let t : ℝ := (φ ord[j] - φ ord[i]) / (φ ord[k] - φ ord[i])
    refine ⟨t, ⟨div_pos (by linarith) (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    have hpi := hparam ord[i] ((hmem _).mp (List.getElem_mem hi))
    have hpj := hparam ord[j] ((hmem _).mp (List.getElem_mem hj))
    have hpk := hparam ord[k] ((hmem _).mp (List.getElem_mem hk))
    have hne : φ ord[k] - φ ord[i] ≠ 0 := by linarith
    apply eq_of_coord_eq <;>
    · rw [AffineMap.lineMap_apply_module, hpi, hpj, hpk]
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, t]
      field_simp [hne, hD_pos.ne']; ring

/-- **Exact Combinatorial Path Upper Bound**: Given a crossing-free graph base constant `C`
(`(crossingFreeGraphs P).card ≤ C ^ P.card` for all `P`), for every finite planar point set `S`
with `n = S.card` and `k = offline S`,
`numNoncrossingPaths S ≤ n + (∑ j ∈ range (2k+3), choose (n-k) j) * 2^(2k+2) * C^(3k+2)`. -/
theorem numNoncrossingPaths_le_combinatorial {C : ℕ} (hC_pos : 1 ≤ C)
    (hC_cf : ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), (crossingFreeGraphs P).card ≤ C ^ P.card)
    (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    numNoncrossingPaths S ≤
      S.card +
        (∑ j ∈ Finset.range (2 * offline S + 3), Nat.choose (S.card - offline S) j) *
          2 ^ (2 * offline S + 2) * C ^ (3 * offline S + 2) := by
  classical
  let n := S.card
  let k := offline S
  have hk_le : k ≤ n := offline_le_card S
  obtain ⟨K, hKS, hK_card, hL_col⟩ := exists_subset_card_offline S
  let L_pts := S \ K
  have hL_card : L_pts.card = n - k := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hKS, hK_card]
  obtain ⟨ord, hord_nd, hord_mem, hord_open⟩ := exists_collinear_ordering hL_col
  have hord_len : ord.length = n - k := by
    have h1 : ord.toFinset = L_pts := by ext x; rw [List.mem_toFinset, hord_mem]
    rw [← List.toFinset_card_of_nodup hord_nd, h1, hL_card]
  let allP : Finset (NoncrossingPath S) :=
    (Set.toFinite (Set.univ : Set (NoncrossingPath S))).toFinset
  have hnum_eq : numNoncrossingPaths S = allP.card := by
    rw [numNoncrossingPaths_eq, ← Set.ncard_univ,
      Set.ncard_eq_toFinset_card (Set.univ : Set (NoncrossingPath S))
        (Set.toFinite (Set.univ : Set (NoncrossingPath S)))]
  let P1 := allP.filter (fun p ↦ p.length = 1)
  let P2 := allP.filter (fun p ↦ 2 ≤ p.length)
  have hP_sub : allP ⊆ P1 ∪ P2 := by
    intro p hp
    refine Finset.mem_union.mpr ?_
    obtain ⟨l, hne, hl, rfl⟩ := p.exists_rep
    have hlen_pos : 1 ≤ l.length := List.length_pos_of_ne_nil hne
    by_cases h1 : l.length = 1
    · exact Or.inl (Finset.mem_filter.mpr ⟨hp, by simpa using h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hp, by simpa using (by omega : 2 ≤ l.length)⟩)
  -- Bound `P1.card ≤ n` via the vertex set `l.toFinset` (a singleton in `S`).
  let pathVerts : NoncrossingPath S → Finset (EuclideanSpace ℝ (Fin 2)) :=
    NoncrossingPath.lift (fun l _ _ ↦ l.toFinset) fun a _ _ b _ _ hab ↦ by
      rcases hab with h | h
      · exact congrArg List.toFinset h
      · rw [h, List.toFinset_reverse]
  have hP1_le : P1.card ≤ n := by
    have hmaps : ∀ p ∈ P1, pathVerts p ∈ S.powersetCard 1 := by
      intro p hp
      have hp1 : p.length = 1 := (Finset.mem_filter.mp hp).2
      obtain ⟨l, hne, hl, rfl⟩ := p.exists_rep
      rw [NoncrossingPath.length_mk] at hp1
      rcases isNoncrossingPathSeq_iff.mp hl with ⟨hnd, hmem, _, _⟩
      refine Finset.mem_powersetCard.mpr
        ⟨fun x hx ↦ hmem x (List.mem_toFinset.mp (by simpa [pathVerts] using hx)), ?_⟩
      simpa [pathVerts, List.toFinset_card_of_nodup hnd] using hp1
    have hinj : Set.InjOn pathVerts (P1 : Set (NoncrossingPath S)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.length = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
      have h2 : p₂.length = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
      obtain ⟨l₁, hne₁, hl₁, rfl⟩ := p₁.exists_rep
      obtain ⟨l₂, hne₂, hl₂, rfl⟩ := p₂.exists_rep
      rw [NoncrossingPath.length_mk] at h1 h2
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
      obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp h2
      have hv : ({x} : Finset _) = {y} := by
        simpa [pathVerts, hx, hy] using heq
      have hxy : x = y := Finset.singleton_injective hv
      exact (NoncrossingPath.mk_eq_mk_iff hne₁ hl₁ hne₂ hl₂).mpr (Or.inl (by rw [hx, hy, hxy]))
    have hle := Finset.card_le_card_of_injOn pathVerts hmaps hinj
    simpa [Finset.card_powersetCard, Nat.choose_one_right] using hle
  -- Bound `P2.card`: encode each `p ∈ P2` by `(Q, E_KQ, gapBits)`!
  let pathEdgeSet : NoncrossingPath S → Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
    NoncrossingPath.lift (fun l _ _ ↦ pathEdges l) fun a _ _ b _ _ hab ↦ by
      rcases hab with h | h
      · exact congrArg pathEdges h
      · rw [h, pathEdges_reverse]
  have hEdgeSet_inj : Set.InjOn pathEdgeSet (P2 : Set (NoncrossingPath S)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 : 2 ≤ p₁.length := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
    have h2 : 2 ≤ p₂.length := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
    obtain ⟨l₁, hne₁, hl₁, rfl⟩ := p₁.exists_rep
    obtain ⟨l₂, hne₂, hl₂, rfl⟩ := p₂.exists_rep
    rw [NoncrossingPath.length_mk] at h1 h2
    simp only [pathEdgeSet, NoncrossingPath.lift_mk] at heq
    exact (NoncrossingPath.mk_eq_mk_iff hne₁ hl₁ hne₂ hl₂).mpr
      (eq_or_reverse_of_pathEdges_eq (isNoncrossingPathSeq_iff.mp hl₁).1
        (isNoncrossingPathSeq_iff.mp hl₂).1 h1 h2 heq)
  -- Target codomain for `(Q, E_KQ, flags)`.
  let QSet := L_pts.powerset.filter (fun Q ↦ Q.card ≤ 2 * k + 2)
  let CodeSet := QSet.sigma fun Q ↦
    (crossingFreeGraphs (K ∪ Q)).product (Finset.univ : Finset ({q // q ∈ Q} → Bool))
  -- Deterministic reconstruction of `E(p)` from `(Q, E_KQ, flags)`:
  -- For each `r < ord.length - 1`: `s(ord[r], ord[r+1])` is included if it is in `E_KQ`, OR if
  -- the largest `idx ≤ r` with `ord[idx] ∈ Q` has `flags(ord[idx]) = true`!
  let reconEdges : (c : (_ : Finset (EuclideanSpace ℝ (Fin 2))) ×
      (Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) × ({q // q ∈ _} → Bool))) →
      Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := fun ⟨Q, E_KQ, flags⟩ ↦
    E_KQ ∪ (Finset.range (ord.length - 1)).biUnion fun r ↦
      if hr : r + 1 < ord.length then
        if hne : ((Finset.range (r + 1)).filter (fun j ↦
            if hj : j < ord.length then ord[j] ∈ Q else False)).Nonempty then
          let idx := ((Finset.range (r + 1)).filter (fun j ↦
            if hj : j < ord.length then ord[j] ∈ Q else False)).max' hne
          if hmem : ∃ (hidx : idx < ord.length), ord[idx] ∈ Q then
            if flags ⟨ord[idx]'hmem.choose, hmem.choose_spec⟩ then
              {s(ord[r]'(by omega), ord[r + 1]'hr)}
            else ∅
          else ∅
        else ∅
      else ∅
  -- For every `p ∈ P2`, exhibit `c ∈ CodeSet` with `reconEdges c = pathEdgeSet p`!
  have hex_code : ∀ p ∈ P2, ∃ c ∈ CodeSet, reconEdges c = pathEdgeSet p := by
    intro p hp2
    have hlen2 : 2 ≤ p.length := (Finset.mem_filter.mp hp2).2
    induction p using NoncrossingPath.ind with
    | h l hne hl =>
        rw [NoncrossingPath.length_mk] at hlen2
        simp only [pathEdgeSet, NoncrossingPath.lift_mk]
        rcases isNoncrossingPathSeq_iff.mp hl with ⟨hnd, hmem, hopen, hnc⟩
        let E := pathEdges l
        -- Define `Q`: points of `L_pts` visited by `l` that do NOT have 2 neighbors in `L_pts`.
        let Q : Finset (EuclideanSpace ℝ (Fin 2)) := L_pts.filter fun q ↦
          q ∈ l ∧ (L_pts.filter (fun u ↦ s(q, u) ∈ E)).card < 2
        -- Every `q ∈ Q` is an endpoint of `l` or adjacent to `K`, so `Q.card ≤ 2k + 2`.
        have hQ_card : Q.card ≤ 2 * k + 2 := by
          let B : Finset (EuclideanSpace ℝ (Fin 2)) :=
            {l[0]'(by omega), l[l.length - 1]'(by omega)} ∪
            (Finset.range l.length).biUnion fun i ↦
              if hi : i < l.length then
                if l[i] ∈ K then
                  (if h1 : 0 < i then {l[i - 1]'(by omega)} else ∅) ∪
                  (if h2 : i + 1 < l.length then {l[i + 1]'h2} else ∅)
                else ∅
              else ∅
          have hQ_sub_B : Q ⊆ B := by
            intro q hq
            obtain ⟨hqL, hq_l, hlt2⟩ := Finset.mem_filter.mp hq
            obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hq_l
            by_cases h0 : idx = 0
            · subst h0
              exact Finset.mem_union_left _ (by rw [← hidx_eq]; simp)
            · by_cases hlast : idx = l.length - 1
              · refine Finset.mem_union_left _ ?_
                rw [← hidx_eq]
                have hEq : l[idx] = l[l.length - 1]'(by omega) := by congr 1
                rw [hEq]; simp
              · -- `0 < idx` and `idx + 1 < l.length`: `l[idx - 1]` and `l[idx + 1]` are 2 distinct
                -- neighbors of `q` in `E`. Since `< 2` of them are in `L_pts`, one must be in `K`!
                have hne_nb : l[idx - 1]'(by omega) ≠ l[idx + 1]'(by omega) := fun h ↦ by
                  have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
                have hprev_E : s(q, l[idx - 1]'(by omega)) ∈ E := by
                  rw [← hidx_eq, mem_pathEdges_getElem_iff]
                  exact ⟨idx - 1, by omega, Or.inr ⟨rfl, by congr 1; omega⟩⟩
                have hnext_E : s(q, l[idx + 1]'(by omega)) ∈ E := by
                  rw [← hidx_eq, mem_pathEdges_getElem_iff]
                  exact ⟨idx, by omega, Or.inl ⟨rfl, rfl⟩⟩
                have hor_K : l[idx - 1]'(by omega) ∈ K ∨ l[idx + 1]'(by omega) ∈ K := by
                  by_contra hboth; push Not at hboth
                  have h1L : l[idx - 1]'(by omega) ∈ L_pts :=
                    Finset.mem_sdiff.mpr ⟨hmem _ (List.getElem_mem _), hboth.1⟩
                  have h2L : l[idx + 1]'(by omega) ∈ L_pts :=
                    Finset.mem_sdiff.mpr ⟨hmem _ (List.getElem_mem _), hboth.2⟩
                  have hsub2 : ({l[idx - 1]'(by omega), l[idx + 1]'(by omega)} : Finset _) ⊆
                      L_pts.filter (fun u ↦ s(q, u) ∈ E) := by
                    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                    rcases hu with rfl | rfl
                    · exact Finset.mem_filter.mpr ⟨h1L, hprev_E⟩
                    · exact Finset.mem_filter.mpr ⟨h2L, hnext_E⟩
                  have hge2 := (Finset.card_pair hne_nb).symm.trans_le (Finset.card_le_card hsub2)
                  omega
                refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
                rcases hor_K with hprevK | hnextK
                · refine ⟨idx - 1, Finset.mem_range.mpr (by omega), ?_⟩
                  have hlt1 : idx - 1 < l.length := by omega
                  have hlt2' : (idx - 1) + 1 < l.length := by omega
                  simp only [hlt1, hprevK, ↓reduceDIte, ↓reduceIte, hlt2', Finset.mem_union,
                    Finset.mem_singleton]
                  right; rw [← hidx_eq]; congr 1; omega
                · refine ⟨idx + 1, Finset.mem_range.mpr (by omega), ?_⟩
                  have hlt1 : idx + 1 < l.length := by omega
                  have hpos1 : 0 < idx + 1 := by omega
                  simp only [hlt1, hnextK, ↓reduceDIte, ↓reduceIte, hpos1, Finset.mem_union,
                    Finset.mem_singleton]
                  left; rw [← hidx_eq]; congr 1
          -- Bound `B.card ≤ 2 + 2 * k`.
          let KIdx := (Finset.range l.length).filter (fun i ↦
            if hi : i < l.length then l[i] ∈ K else False)
          have hKIdx_le : KIdx.card ≤ k := by
            have hmaps : ∀ i ∈ KIdx, (if hi : i < l.length then l[i] else l[0]'(by omega)) ∈ K := by
              intro i hi
              have hm := Finset.mem_filter.mp hi
              have hilt : i < l.length := Finset.mem_range.mp hm.1
              simpa only [hilt, ↓reduceDIte] using hm.2
            have hinj : Set.InjOn (fun i ↦ if hi : i < l.length then l[i] else l[0]'(by omega))
                (KIdx : Set ℕ) := by
              intro i hi j hj heq
              have hi' : i < l.length :=
                Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1
              have hj' : j < l.length :=
                Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1
              simp only [hi', hj', ↓reduceDIte] at heq
              exact (List.Nodup.getElem_inj_iff hnd).mp heq
            exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans_eq hK_card
          have hB_le : B.card ≤ 2 + 2 * k := by
            refine (Finset.card_union_le _ _).trans ?_
            have hc1 : ({l[0]'(by omega), l[l.length - 1]'(by omega)} : Finset _).card ≤ 2 :=
              (Finset.card_insert_le _ _).trans (by simp)
            have hc2 : ((Finset.range l.length).biUnion fun i ↦
                if hi : i < l.length then
                  if l[i] ∈ K then
                    (if h1 : 0 < i then {l[i - 1]'(by omega)} else ∅) ∪
                    (if h2 : i + 1 < l.length then {l[i + 1]'h2} else ∅)
                  else ∅
                else ∅).card ≤ 2 * KIdx.card := by
              calc _ ≤ ∑ i ∈ Finset.range l.length,
                    (if hi : i < l.length then
                      if l[i] ∈ K then
                        ((if h1 : 0 < i then ({l[i - 1]'(by omega)} : Finset _) else ∅) ∪
                        (if h2 : i + 1 < l.length then {l[i + 1]'h2} else ∅)).card
                      else 0
                    else 0) := by
                      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ ?_)
                      split_ifs <;> simp
                _ ≤ ∑ i ∈ Finset.range l.length,
                    (if i ∈ KIdx then 2 else 0) := by
                      refine Finset.sum_le_sum fun i hi ↦ ?_
                      have hilt : i < l.length := Finset.mem_range.mp hi
                      by_cases hK : l[i] ∈ K
                      · have hiK : i ∈ KIdx := Finset.mem_filter.mpr
                          ⟨hi, by simp only [hilt, ↓reduceDIte]; exact hK⟩
                        simp only [hilt, hK, hiK, ↓reduceDIte, ↓reduceIte]
                        refine (Finset.card_union_le _ _).trans ?_
                        have ha : (if h1 : 0 < i then ({l[i - 1]'(by omega)} : Finset _)
                            else ∅).card ≤ 1 := by split_ifs <;> simp
                        have hb : (if h2 : i + 1 < l.length then ({l[i + 1]'h2} : Finset _)
                            else ∅).card ≤ 1 := by split_ifs <;> simp
                        omega
                      · simp only [hilt, hK, ↓reduceDIte, ↓reduceIte]; exact Nat.zero_le _
                _ = 2 * KIdx.card := by
                      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                        Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
                        Finset.sum_const, smul_eq_mul, mul_comm]
            omega
          exact (Finset.card_le_card hQ_sub_B).trans (by omega)
        -- Key line-adjacency fact: any edge `s(ord[r], ord[s]) ∈ E` has `|r - s| = 1`!
        have hline_adj : ∀ (r s : ℕ) (hr : r < ord.length) (hs : s < ord.length),
            s(ord[r], ord[s]) ∈ E → s = r + 1 ∨ r = s + 1 := by
          intro r s hr hs hE_rs
          have hcfE := isCrossingFreeGraph_iff.mp (mem_crossingFreeGraphs_iff.mp
            (pathEdges_mem_crossingFreeGraphs hl))
          have hne : r ≠ s := fun h ↦ by
            subst h; exact (mem_allPairs_iff.mp (hcfE.1 hE_rs)).2.2 rfl
          by_contra hnot; push Not at hnot
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmid : ord[r + 1]'(by omega) ∈ openSegment ℝ ord[r] ord[s] :=
              hord_open r (r + 1) s hr (by omega) hs (by omega) (by omega)
            have hmid_S : ord[r + 1]'(by omega) ∈ S :=
              (Finset.mem_sdiff.mp ((hord_mem _).mp (List.getElem_mem (by omega)))).1
            exact Set.disjoint_left.mp (hcfE.2.1 _ _ hE_rs) hmid (Finset.mem_coe.mpr hmid_S)
          · have hmid : ord[s + 1]'(by omega) ∈ openSegment ℝ ord[s] ord[r] :=
              hord_open s (s + 1) r hs (by omega) hr (by omega) (by omega)
            have hmid_S : ord[s + 1]'(by omega) ∈ S :=
              (Finset.mem_sdiff.mp ((hord_mem _).mp (List.getElem_mem (by omega)))).1
            rw [openSegment_symm] at hmid
            exact Set.disjoint_left.mp (hcfE.2.1 _ _ hE_rs) hmid (Finset.mem_coe.mpr hmid_S)
        -- Key propagation property for `ord[r] ∉ Q`: if `ord[r] ∈ l`, it connects to BOTH
        -- `ord[r - 1]` and `ord[r + 1]` (forcing `0 < r` and `r + 1 < ord.length`)!
        have hnotQ_both : ∀ (r : ℕ) (hr : r < ord.length), ord[r] ∉ Q → ord[r] ∈ l →
            ∃ (hr0 : 0 < r) (hr1 : r + 1 < ord.length),
              s(ord[r - 1]'(by omega), ord[r]) ∈ E ∧ s(ord[r], ord[r + 1]'hr1) ∈ E := by
          intro r hr hnotQ hmem_l
          have hrL : ord[r] ∈ L_pts := (hord_mem _).mp (List.getElem_mem hr)
          have hge2 : 2 ≤ (L_pts.filter (fun u ↦ s(ord[r], u) ∈ E)).card := by
            by_contra hlt; push Not at hlt
            exact hnotQ (Finset.mem_filter.mpr ⟨hrL, hmem_l, hlt⟩)
          obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp
            (show 1 < (L_pts.filter (fun u ↦ s(ord[r], u) ∈ E)).card by omega)
          obtain ⟨hu₁L, hu₁E⟩ := Finset.mem_filter.mp hu₁
          obtain ⟨hu₂L, hu₂E⟩ := Finset.mem_filter.mp hu₂
          obtain ⟨s₁, hs₁_lt, hs₁_eq⟩ := List.getElem_of_mem ((hord_mem u₁).mpr hu₁L)
          obtain ⟨s₂, hs₂_lt, hs₂_eq⟩ := List.getElem_of_mem ((hord_mem u₂).mpr hu₂L)
          have h1 := hline_adj r s₁ hr hs₁_lt (hs₁_eq.symm ▸ hu₁E)
          have h2 := hline_adj r s₂ hr hs₂_lt (hs₂_eq.symm ▸ hu₂E)
          have hs12 : s₁ ≠ s₂ := fun h ↦ hu12 (by rw [← hs₁_eq, ← hs₂_eq]; congr 1)
          rcases h1 with hs1_p | hs1_m <;> rcases h2 with hs2_p | hs2_m
          · omega
          · refine ⟨by omega, by omega, ?_, ?_⟩
            · rw [Sym2.eq_swap]; convert hu₂E using 2; rw [← hs₂_eq]; congr 1; omega
            · convert hu₁E using 2; rw [← hs₁_eq]; congr 1; omega
          · refine ⟨by omega, by omega, ?_, ?_⟩
            · rw [Sym2.eq_swap]; convert hu₁E using 2; rw [← hs₁_eq]; congr 1; omega
            · convert hu₂E using 2; rw [← hs₂_eq]; congr 1; omega
          · omega
        -- Define `E_KQ` and `flags`.
        let E_KQ : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) :=
          E.filter (fun e ↦ ∀ x ∈ e, x ∈ K ∪ Q)
        have hE_KQ_cf : E_KQ ∈ crossingFreeGraphs (K ∪ Q) := by
          rw [mem_crossingFreeGraphs_iff, isCrossingFreeGraph_iff]
          have hcfE := isCrossingFreeGraph_iff.mp (mem_crossingFreeGraphs_iff.mp
            (pathEdges_mem_crossingFreeGraphs hl))
          have hKQ_sub_S : (K ∪ Q : Finset _) ⊆ S :=
            Finset.union_subset hKS ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
          refine ⟨fun e he ↦ ?_, fun u v huv ↦ ?_, fun u₁ v₁ u₂ v₂ h1 h2 hne ↦
            hcfE.2.2 u₁ v₁ u₂ v₂ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne⟩
          · obtain ⟨heE, heKQ⟩ := Finset.mem_filter.mp he
            induction e using Sym2.ind with
            | _ x y =>
                exact mem_allPairs_iff.mpr ⟨heKQ x (Sym2.mem_mk_left x y),
                  heKQ y (Sym2.mem_mk_right x y), (mem_allPairs_iff.mp (hcfE.1 heE)).2.2⟩
          · exact (hcfE.2.1 u v (Finset.mem_filter.mp huv).1).mono_right
              (Finset.coe_subset.mpr hKQ_sub_S)
        let flags : {q // q ∈ Q} → Bool := fun q ↦
          decide (∃ (r : ℕ) (hr : r + 1 < ord.length),
            ord[r]'(by omega) = q.1 ∧ s(ord[r]'(by omega), ord[r + 1]'hr) ∈ E)
        refine ⟨⟨Q, E_KQ, flags⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hQ_card⟩,
            Finset.mem_product.mpr ⟨hE_KQ_cf, Finset.mem_univ _⟩⟩, ?_⟩
        -- Prove `reconEdges ⟨Q, E_KQ, flags⟩ = E`!
        ext e
        change e ∈ reconEdges ⟨Q, E_KQ, flags⟩ ↔ e ∈ E
        dsimp only [reconEdges]
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
        -- Helper: for any `r` with `r + 1 < ord.length`, if `idx` is the max element `≤ r` in `Q`,
        -- then `s(ord[r], ord[r + 1]) ∈ E ↔ s(ord[idx], ord[idx + 1]) ∈ E`!
        have hgap_iff : ∀ (r idx : ℕ) (hr : r + 1 < ord.length) (hle : idx ≤ r),
            (∀ (m : ℕ), idx < m → (hmr : m ≤ r) → ord[m]'(by omega) ∉ Q) →
            (s(ord[r]'(by omega), ord[r + 1]'hr) ∈ E ↔
              s(ord[idx]'(by omega), ord[idx + 1]'(by omega)) ∈ E) := by
          intro r idx hr hle hnoQ
          -- Induct on `d = r - idx`!
          have hstep_gap : ∀ (d : ℕ) (hd : idx + d + 1 < ord.length),
              (∀ (m : ℕ), idx < m → (hmd : m ≤ idx + d) → ord[m]'(by omega) ∉ Q) →
              (s(ord[idx + d]'(by omega), ord[idx + d + 1]'(by omega)) ∈ E ↔
                s(ord[idx]'(by omega), ord[idx + 1]'(by omega)) ∈ E) := by
            intro d; induction d with
            | zero => intro _ _; rfl
            | succ d ih =>
                intro hlt hno
                have hno_prev : ∀ (m : ℕ), idx < m → (hmd : m ≤ idx + d) →
                    ord[m]'(by omega) ∉ Q :=
                  fun m h1 h2 ↦ hno m h1 (by omega)
                rw [← ih (by omega) hno_prev]
                have hnotQ_mid : ord[idx + d + 1]'(by omega) ∉ Q :=
                  hno (idx + d + 1) (by omega) (by omega)
                constructor
                · intro hright
                  have hmem_mid : ord[idx + d + 1]'(by omega) ∈ l :=
                    (mem_of_mem_pathEdges hright).1
                  obtain ⟨_, _, hleft, _⟩ :=
                    hnotQ_both (idx + d + 1) (by omega) hnotQ_mid hmem_mid
                  simpa [Nat.add_sub_cancel] using hleft
                · intro hleft
                  have hmem_mid : ord[idx + d + 1]'(by omega) ∈ l :=
                    (mem_of_mem_pathEdges hleft).2
                  obtain ⟨_, _, _, hright⟩ :=
                    hnotQ_both (idx + d + 1) (by omega) hnotQ_mid hmem_mid
                  exact hright
          have hsub : idx + (r - idx) = r := Nat.add_sub_of_le hle
          have hspec := hstep_gap (r - idx) (by omega) (fun m h1 h2 ↦ hnoQ m h1 (by omega))
          simpa [hsub] using hspec
        -- Helper: if NO `j ≤ r` has `ord[j] ∈ Q`, then `s(ord[r], ord[r + 1]) ∉ E`!
        have hno_before_Q : ∀ (r : ℕ) (hr : r + 1 < ord.length),
            (∀ (j : ℕ) (hjr : j ≤ r), ord[j]'(by omega) ∉ Q) →
            s(ord[r]'(by omega), ord[r + 1]'hr) ∉ E := by
          intro r; induction r with
          | zero =>
              intro hr hno hmemE
              have hmem0 : ord[0]'(by omega) ∈ l := (mem_of_mem_pathEdges hmemE).1
              obtain ⟨h0, _, _, _⟩ := hnotQ_both 0 (by omega) (hno 0 le_rfl) hmem0
              omega
          | succ r ih =>
              intro hr hno hmemE
              have hmem_r1 : ord[r + 1]'(by omega) ∈ l := (mem_of_mem_pathEdges hmemE).1
              obtain ⟨_, _, hleft, _⟩ := hnotQ_both (r + 1) (by omega) (hno (r + 1) le_rfl) hmem_r1
              exact ih (by omega) (fun j hj ↦ hno j (by omega)) (by simpa using hleft)
        constructor
        · rintro (heKQ | ⟨r, hr_rng, hcond⟩)
          · exact (Finset.mem_filter.mp heKQ).1
          · have hr1 : r + 1 < ord.length := by omega
            simp only [hr1, ↓reduceDIte] at hcond
            split_ifs at hcond with hne hmem_idx hflag
            · rw [Finset.mem_singleton.mp hcond]
              let idx := ((Finset.range (r + 1)).filter (fun j ↦
                if hj : j < ord.length then ord[j] ∈ Q else False)).max' hne
              have hidx_mem := Finset.max'_mem _ hne
              have hidx_le : idx ≤ r := by
                have := Finset.mem_range.mp (Finset.mem_filter.mp hidx_mem).1; omega
              have hnoQ : ∀ (m : ℕ), idx < m → (hmr : m ≤ r) → ord[m]'(by omega) ∉ Q := by
                intro m hm1 hm2 hmQ
                have hmf : m ∈ (Finset.range (r + 1)).filter (fun j ↦
                    if hj : j < ord.length then ord[j] ∈ Q else False) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
                    by simp only [show m < ord.length by omega, ↓reduceDIte]; exact hmQ⟩
                have := Finset.le_max' _ m hmf; omega
              have hflag' := of_decide_eq_true hflag
              obtain ⟨r', hr', hr'_eq, hr'_E⟩ := hflag'
              have hreq : r' = idx := (List.Nodup.getElem_inj_iff hord_nd).mp hr'_eq
              subst hreq
              exact (hgap_iff r idx hr1 hidx_le hnoQ).mpr hr'_E
            · exact False.elim (Finset.notMem_empty _ hcond)
            · exact False.elim (Finset.notMem_empty _ hcond)
            · exact False.elim (Finset.notMem_empty _ hcond)
        · intro heE
          by_cases heKQ : ∀ x ∈ e, x ∈ K ∪ Q
          · exact Or.inl (Finset.mem_filter.mpr ⟨heE, heKQ⟩)
          · right
            -- Not both endpoints in `K ∪ Q`: since every edge with an endpoint in `K` has both
            -- endpoints in `K ∪ Q` (a neighbor in `L_pts` of a point in `K` lies in `Q`!),
            -- BOTH endpoints of `e` must lie in `L_pts`!
            induction e using Sym2.ind with
            | _ u v =>
                have hu_l : u ∈ l := (mem_of_mem_pathEdges heE).1
                have hv_l : v ∈ l := (mem_of_mem_pathEdges heE).2
                have huS : u ∈ S := hmem u hu_l
                have hvS : v ∈ S := hmem v hv_l
                have hnotK : u ∉ K ∧ v ∉ K := by
                  have hnb_Q : ∀ a b, a ∈ K → b ∈ L_pts → s(a, b) ∈ E → b ∈ Q := by
                    intro a b haK hbL habE
                    refine Finset.mem_filter.mpr ⟨hbL, (mem_of_mem_pathEdges habE).2, ?_⟩
                    -- `b` has at most 2 neighbors in `l` (`l.Nodup`), and `a ∈ K` is one of them,
                    -- so at most 1 neighbor of `b` lies in `L_pts`!
                    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem (mem_of_mem_pathEdges habE).2
                    have hsub_nb : L_pts.filter (fun w ↦ s(b, w) ∈ E) ⊆
                        ((if h1 : 0 < j then ({l[j - 1]'(by omega)} : Finset _) else ∅) ∪
                         (if h2 : j + 1 < l.length then ({l[j + 1]'h2} : Finset _) else ∅)).erase
                          a := by
                      intro w hw
                      obtain ⟨hwL, hbwE⟩ := Finset.mem_filter.mp hw
                      have hwa : w ≠ a := fun h ↦ (Finset.mem_sdiff.mp hwL).2 (h ▸ haK)
                      refine Finset.mem_erase.mpr ⟨hwa, ?_⟩
                      rw [← hj_eq, mem_pathEdges_getElem_iff] at hbwE
                      obtain ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hbwE
                      · have hij : i = j := (List.Nodup.getElem_inj_iff hnd).mp h1
                        subst hij
                        refine Finset.mem_union_right _ ?_
                        simp only [hi, ↓reduceDIte, Finset.mem_singleton]; exact h2.symm
                      · have hij : i + 1 = j := (List.Nodup.getElem_inj_iff hnd).mp h2
                        refine Finset.mem_union_left _ ?_
                        have hpos : 0 < j := by omega
                        simp only [hpos, ↓reduceDIte, Finset.mem_singleton]
                        rw [← h1]; congr 1; omega
                    have ha_in_nb : a ∈
                        (if h1 : 0 < j then ({l[j - 1]'(by omega)} : Finset _) else ∅) ∪
                        (if h2 : j + 1 < l.length then {l[j + 1]'h2} else ∅) := by
                      rw [Sym2.eq_swap, ← hj_eq, mem_pathEdges_getElem_iff] at habE
                      obtain ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := habE
                      · have hij : i = j := (List.Nodup.getElem_inj_iff hnd).mp h1
                        subst hij
                        refine Finset.mem_union_right _ ?_
                        simp only [hi, ↓reduceDIte, Finset.mem_singleton]; exact h2.symm
                      · have hij : i + 1 = j := (List.Nodup.getElem_inj_iff hnd).mp h2
                        refine Finset.mem_union_left _ ?_
                        have hpos : 0 < j := by omega
                        simp only [hpos, ↓reduceDIte, Finset.mem_singleton]
                        rw [← h1]; congr 1; omega
                    have hcard_nb :
                        ((if h1 : 0 < j then ({l[j - 1]'(by omega)} : Finset _) else ∅) ∪
                         (if h2 : j + 1 < l.length then {l[j + 1]'h2} else ∅)).card ≤ 2 := by
                      refine (Finset.card_union_le _ _).trans ?_
                      have c1 : (if h1 : 0 < j then ({l[j - 1]'(by omega)} : Finset _)
                          else ∅).card ≤ 1 := by split_ifs <;> simp
                      have c2 : (if h2 : j + 1 < l.length then ({l[j + 1]'h2} : Finset _)
                          else ∅).card ≤ 1 := by split_ifs <;> simp
                      omega
                    have hle1 := (Finset.card_le_card hsub_nb).trans
                      (by rw [Finset.card_erase_of_mem ha_in_nb]; omega : _ ≤ 1)
                    omega
                  constructor
                  · intro huK; apply heKQ
                    intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl
                    · exact Finset.mem_union_left _ huK
                    · by_cases hvK : x ∈ K
                      · exact Finset.mem_union_left _ hvK
                      · exact Finset.mem_union_right _
                          (hnb_Q u x huK (Finset.mem_sdiff.mpr ⟨hvS, hvK⟩) heE)
                  · intro hvK; apply heKQ
                    intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl
                    · by_cases huK : x ∈ K
                      · exact Finset.mem_union_left _ huK
                      · exact Finset.mem_union_right _
                          (hnb_Q v x hvK (Finset.mem_sdiff.mpr ⟨huS, huK⟩) (Sym2.eq_swap ▸ heE))
                    · exact Finset.mem_union_left _ hvK
                have huL : u ∈ L_pts := Finset.mem_sdiff.mpr ⟨huS, hnotK.1⟩
                have hvL : v ∈ L_pts := Finset.mem_sdiff.mpr ⟨hvS, hnotK.2⟩
                obtain ⟨ru, hru_lt, hru_eq⟩ := List.getElem_of_mem ((hord_mem u).mpr huL)
                obtain ⟨rv, hrv_lt, hrv_eq⟩ := List.getElem_of_mem ((hord_mem v).mpr hvL)
                have hadj := hline_adj ru rv hru_lt hrv_lt (hru_eq.symm ▸ hrv_eq.symm ▸ heE)
                -- Let `r = min ru rv`, so `s(u, v) = s(ord[r], ord[r + 1])`.
                have hex_r : ∃ (r : ℕ) (hr : r + 1 < ord.length),
                    s(u, v) = s(ord[r]'(by omega), ord[r + 1]'hr) := by
                  rcases hadj with h1 | h2
                  · refine ⟨ru, by omega, ?_⟩
                    rw [← hru_eq, ← hrv_eq]; congr 2
                  · refine ⟨rv, by omega, ?_⟩
                    rw [Sym2.eq_swap, ← hru_eq, ← hrv_eq]; congr 2
                obtain ⟨r, hr, hr_eq⟩ := hex_r
                have hrE : s(ord[r]'(by omega), ord[r + 1]'hr) ∈ E := hr_eq ▸ heE
                have hne_Q : ((Finset.range (r + 1)).filter (fun j ↦
                    if hj : j < ord.length then ord[j] ∈ Q else False)).Nonempty := by
                  by_contra hempty
                  apply hno_before_Q r hr _ hrE
                  intro j hj hjQ
                  exact hempty ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
                    by simp only [show j < ord.length by omega, ↓reduceDIte]; exact hjQ⟩⟩
                let idx := ((Finset.range (r + 1)).filter (fun j ↦
                  if hj : j < ord.length then ord[j] ∈ Q else False)).max' hne_Q
                have hidx_mem := Finset.max'_mem _ hne_Q
                have hidx_le : idx ≤ r := by
                  have := Finset.mem_range.mp (Finset.mem_filter.mp hidx_mem).1; omega
                have hidx_lt : idx < ord.length := by omega
                have hidx_Q : ord[idx]'hidx_lt ∈ Q := by
                  have h2 : if hj : idx < ord.length then ord[idx] ∈ Q else False :=
                    (Finset.mem_filter.mp hidx_mem).2
                  simpa only [hidx_lt, ↓reduceDIte] using h2
                have hnoQ : ∀ (m : ℕ), idx < m → (hmr : m ≤ r) → ord[m]'(by omega) ∉ Q := by
                  intro m hm1 hm2 hmQ
                  have hmf : m ∈ (Finset.range (r + 1)).filter (fun j ↦
                      if hj : j < ord.length then ord[j] ∈ Q else False) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
                      by simp only [show m < ord.length by omega, ↓reduceDIte]; exact hmQ⟩
                  have := Finset.le_max' _ m hmf; omega
                have hidx_E : s(ord[idx]'hidx_lt, ord[idx + 1]'(by omega)) ∈ E :=
                  (hgap_iff r idx hr hidx_le hnoQ).mp hrE
                have hmem_idx : ∃ (h : idx < ord.length), ord[idx]'h ∈ Q := ⟨hidx_lt, hidx_Q⟩
                have hflag_true : flags ⟨ord[idx]'hmem_idx.choose, hmem_idx.choose_spec⟩ = true :=
                  decide_eq_true ⟨idx, by omega, rfl, hidx_E⟩
                refine ⟨r, by omega, ?_⟩
                simp only [hr, hne_Q, ↓reduceDIte]
                change s(u, v) ∈ if hmem : ∃ (hidx : idx < ord.length), ord[idx] ∈ Q then
                  if flags ⟨ord[idx]'hmem.choose, hmem.choose_spec⟩ then
                    {s(ord[r]'(by omega), ord[r + 1]'hr)}
                  else ∅
                else ∅
                simp only [hmem_idx, hflag_true, ↓reduceDIte, ↓reduceIte, Finset.mem_singleton]
                exact hr_eq
  have hP2_le : P2.card ≤ CodeSet.card := by
    refine Finset.card_le_card_of_injOn
      (fun p ↦ if h : p ∈ P2 then (hex_code p h).choose else ⟨∅, ∅, fun _ ↦ false⟩)
      (fun p hp ↦ by
        have hp' : p ∈ P2 := Finset.mem_coe.mp hp
        simp only [hp', ↓reduceDIte]
        exact Finset.mem_coe.mpr (hex_code p hp').choose_spec.1)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have h1 : p₁ ∈ P2 := Finset.mem_coe.mp hp₁
        have h2 : p₂ ∈ P2 := Finset.mem_coe.mp hp₂
        simp only [h1, h2, ↓reduceDIte] at heq
        have hr1 := (hex_code p₁ h1).choose_spec.2
        have hr2 := (hex_code p₂ h2).choose_spec.2
        exact hEdgeSet_inj hp₁ hp₂ (by rw [← hr1, ← hr2, heq]))
  have hQSet_card : QSet.card ≤ ∑ j ∈ Finset.range (2 * k + 3), Nat.choose (n - k) j := by
    have hsub : QSet ⊆ (Finset.range (2 * k + 3)).biUnion (fun j ↦ L_pts.powersetCard j) := by
      intro Q hQ
      obtain ⟨hQp, hQc⟩ := Finset.mem_filter.mp hQ
      exact Finset.mem_biUnion.mpr ⟨Q.card, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hQp, rfl⟩⟩
    calc QSet.card
        ≤ ((Finset.range (2 * k + 3)).biUnion (fun j ↦ L_pts.powersetCard j)).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.range (2 * k + 3), (L_pts.powersetCard j).card := Finset.card_biUnion_le
      _ = ∑ j ∈ Finset.range (2 * k + 3), Nat.choose (n - k) j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [Finset.card_powersetCard, hL_card]
  have hCode_le : CodeSet.card ≤
      (∑ j ∈ Finset.range (2 * k + 3), Nat.choose (n - k) j) *
        2 ^ (2 * k + 2) * C ^ (3 * k + 2) := by
    rw [Finset.card_sigma]
    calc ∑ Q ∈ QSet, ((crossingFreeGraphs (K ∪ Q)).product
            (Finset.univ : Finset ({q // q ∈ Q} → Bool))).card
        ≤ ∑ _Q ∈ QSet, (2 ^ (2 * k + 2) * C ^ (3 * k + 2)) := by
            refine Finset.sum_le_sum fun Q hQ ↦ ?_
            have hQc : Q.card ≤ 2 * k + 2 := (Finset.mem_filter.mp hQ).2
            rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_coe]
            have hcf_le : (crossingFreeGraphs (K ∪ Q)).card ≤ C ^ (3 * k + 2) := by
              refine (hC_cf (K ∪ Q)).trans (Nat.pow_le_pow_right hC_pos ?_)
              have := Finset.card_union_le K Q; omega
            have h2_le : 2 ^ Q.card ≤ 2 ^ (2 * k + 2) :=
              Nat.pow_le_pow_right (by norm_num) hQc
            rw [mul_comm]
            exact Nat.mul_le_mul h2_le hcf_le
      _ = QSet.card * (2 ^ (2 * k + 2) * C ^ (3 * k + 2)) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (∑ j ∈ Finset.range (2 * k + 3), Nat.choose (n - k) j) *
            (2 ^ (2 * k + 2) * C ^ (3 * k + 2)) := Nat.mul_le_mul_right _ hQSet_card
      _ = _ := by ring
  rw [hnum_eq]
  exact ((Finset.card_le_card hP_sub).trans (Finset.card_union_le P1 P2)).trans
    (Nat.add_le_add hP1_le (hP2_le.trans hCode_le))

/-- **Repaired Lemma 3.2 (`lem:path-upper`)**: There exists a universal constant `C_up > 0` such
that for every finite planar point set `S` with `2 ≤ S.card`,
$$\log \#\mathrm{path}(S) \le C_{\mathrm{up}}
  \left(\log |S| + \mathrm{offline}(S)\left(\log\frac{|S|}{\mathrm{offline}(S) + 1} + 1\right)
  \right).$$ -/
theorem exists_log_numNoncrossingPaths_le :
    ∃ C_up : ℝ, 0 < C_up ∧ ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), 2 ≤ S.card →
      Real.log (numNoncrossingPaths S : ℝ) ≤
        C_up * (Real.log (S.card : ℝ) +
          (offline S : ℝ) * (Real.log ((S.card : ℝ) / ((offline S : ℝ) + 1)) + 1)) := by
  obtain ⟨C, hC_pos, hC_cf⟩ := card_crossingFreeGraphs_le_pow
  have hC_rpos : (0 : ℝ) < C := by exact_mod_cast hC_pos
  have hlogC_nn : 0 ≤ Real.log (C : ℝ) := Real.log_nonneg (by exact_mod_cast hC_pos)
  let B : ℝ := 20 + 6 * Real.log 2 + 6 * Real.log (C : ℝ)
  have hB_pos : 0 < B := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp only [B]; linarith
  refine ⟨B, hB_pos, fun S hS2 ↦ ?_⟩
  let n := S.card
  let k := offline S
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hk_le : k ≤ n := offline_le_card S
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hS2
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        rw [Real.exp_neg] at hneg
        have hinv := inv_anti₀ (by norm_num) hneg
        simpa using hinv
      calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
        _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp
    exact hlog2.trans (Real.log_le_log (by norm_num) h2n)
  -- Non-negativity of `log(n / (k + 1)) + 1`:
  have hratio_ge : (1 / 2 : ℝ) ≤ (n : ℝ) / ((k : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1 : (k : ℝ) ≤ n := by exact_mod_cast hk_le
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hlog_ratio_ge : -1 ≤ Real.log ((n : ℝ) / ((k : ℝ) + 1)) := by
    have h1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    calc (-1 : ℝ) = Real.log (Real.exp (-1 : ℝ)) := (Real.log_exp _).symm
      _ ≤ Real.log ((n : ℝ) / ((k : ℝ) + 1)) :=
          Real.log_le_log (Real.exp_pos _) (h1.trans hratio_ge)
  have hlog1_nn : 0 ≤ Real.log ((n : ℝ) / ((k : ℝ) + 1)) + 1 := by linarith
  by_cases hnum0 : numNoncrossingPaths S = 0
  · rw [hnum0, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg hB_pos.le (add_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg k) hlog1_nn))
  · have hnum_pos : (0 : ℝ) < (numNoncrossingPaths S : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hnum0
    have hcomb : (numNoncrossingPaths S : ℝ) ≤ (n : ℝ) +
        (∑ j ∈ Finset.range (2 * k + 3), (Nat.choose (n - k) j : ℝ)) *
          (2 : ℝ) ^ (2 * k + 2) * (C : ℝ) ^ (3 * k + 2) := by
      exact_mod_cast numNoncrossingPaths_le_combinatorial hC_pos hC_cf S
    -- Bound each binomial term by `Real.exp ((2k + 2) * (log(n / (k + 1)) + 2))`.
    have hsum_le : (∑ j ∈ Finset.range (2 * k + 3), (Nat.choose (n - k) j : ℝ)) ≤
        ((2 * k + 3 : ℕ) : ℝ) *
          Real.exp (((2 * k + 2 : ℕ) : ℝ) * (Real.log ((n : ℝ) / ((k : ℝ) + 1)) + 2)) := by
      calc ∑ j ∈ Finset.range (2 * k + 3), (Nat.choose (n - k) j : ℝ)
          ≤ ∑ _j ∈ Finset.range (2 * k + 3),
              Real.exp (((2 * k + 2 : ℕ) : ℝ) * (Real.log ((n : ℝ) / ((k : ℝ) + 1)) + 2)) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjle : j ≤ 2 * k + 2 := by
                have := Finset.mem_range.mp hj; omega
              have hch : (Nat.choose (n - k) j : ℝ) ≤ (Nat.choose n j : ℝ) := by
                exact_mod_cast Nat.choose_le_choose j (Nat.sub_le n k)
              exact hch.trans (choose_le_exp_of_le_mul_add hn1 hk_le hjle (by norm_num)
                (Or.inl (by norm_num)))
        _ = ((2 * k + 3 : ℕ) : ℝ) *
              Real.exp (((2 * k + 2 : ℕ) : ℝ) * (Real.log ((n : ℝ) / ((k : ℝ) + 1)) + 2)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    -- Show `numNoncrossingPaths S ≤ Real.exp (B * (log n + k * (log(n/(k+1)) + 1)))`.
    let E_arg : ℝ := Real.log (n : ℝ) +
      ((2 * k + 3 : ℕ) : ℝ) +
      ((2 * k + 2 : ℕ) : ℝ) * (Real.log ((n : ℝ) / ((k : ℝ) + 1)) + 2) +
      ((2 * k + 2 : ℕ) : ℝ) * Real.log 2 +
      ((3 * k + 2 : ℕ) : ℝ) * Real.log (C : ℝ) + 1
    have hpow2 : (2 : ℝ) ^ (2 * k + 2) = Real.exp (((2 * k + 2 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hpowC : (C : ℝ) ^ (3 * k + 2) = Real.exp (((3 * k + 2 : ℕ) : ℝ) * Real.log (C : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log hC_rpos]
    have h2k3_le : ((2 * k + 3 : ℕ) : ℝ) ≤ Real.exp ((2 * k + 3 : ℕ) : ℝ) := by
      linarith [Real.add_one_le_exp ((2 * k + 3 : ℕ) : ℝ)]
    have hterm2_le :
        (∑ j ∈ Finset.range (2 * k + 3), (Nat.choose (n - k) j : ℝ)) *
          (2 : ℝ) ^ (2 * k + 2) * (C : ℝ) ^ (3 * k + 2) ≤
        Real.exp (E_arg - Real.log (n : ℝ) - 1) := by
      have hprod : ((2 * k + 3 : ℕ) : ℝ) *
          Real.exp (((2 * k + 2 : ℕ) : ℝ) * (Real.log ((n : ℝ) / ((k : ℝ) + 1)) + 2)) *
          (2 : ℝ) ^ (2 * k + 2) * (C : ℝ) ^ (3 * k + 2) ≤
          Real.exp ((2 * k + 3 : ℕ) : ℝ) *
          Real.exp (((2 * k + 2 : ℕ) : ℝ) * (Real.log ((n : ℝ) / ((k : ℝ) + 1)) + 2)) *
          Real.exp (((2 * k + 2 : ℕ) : ℝ) * Real.log 2) *
          Real.exp (((3 * k + 2 : ℕ) : ℝ) * Real.log (C : ℝ)) := by
        rw [hpow2, hpowC]
        gcongr
      have h1 : (∑ j ∈ Finset.range (2 * k + 3), (Nat.choose (n - k) j : ℝ)) *
          (2 : ℝ) ^ (2 * k + 2) * (C : ℝ) ^ (3 * k + 2) ≤
          ((2 * k + 3 : ℕ) : ℝ) *
          Real.exp (((2 * k + 2 : ℕ) : ℝ) * (Real.log ((n : ℝ) / ((k : ℝ) + 1)) + 2)) *
          (2 : ℝ) ^ (2 * k + 2) * (C : ℝ) ^ (3 * k + 2) := by
        gcongr
      refine (h1.trans hprod).trans ?_
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      dsimp only [E_arg]; linarith
    have hn_le_exp : (n : ℝ) ≤ Real.exp (E_arg - 1) := by
      rw [← Real.exp_log hn_pos]
      refine Real.exp_le_exp.mpr ?_
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      dsimp only [E_arg]
      have hnonneg1 : 0 ≤ ((2 * k + 2 : ℕ) : ℝ) * (Real.log ((n : ℝ) / ((k : ℝ) + 1)) + 2) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      have hnonneg2 : 0 ≤ ((2 * k + 2 : ℕ) : ℝ) * Real.log 2 :=
        mul_nonneg (Nat.cast_nonneg _) hlog2_nn
      have hnonneg3 : 0 ≤ ((3 * k + 2 : ℕ) : ℝ) * Real.log (C : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) hlogC_nn
      linarith
    have hterm2_le' :
        (∑ j ∈ Finset.range (2 * k + 3), (Nat.choose (n - k) j : ℝ)) *
          (2 : ℝ) ^ (2 * k + 2) * (C : ℝ) ^ (3 * k + 2) ≤
        Real.exp (E_arg - 1) :=
      hterm2_le.trans (Real.exp_le_exp.mpr (by linarith))
    have htotal_le : (numNoncrossingPaths S : ℝ) ≤ Real.exp E_arg := by
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (numNoncrossingPaths S : ℝ)
          ≤ Real.exp (E_arg - 1) + Real.exp (E_arg - 1) := by linarith
        _ = 2 * Real.exp (E_arg - 1) := by ring
        _ ≤ Real.exp 1 * Real.exp (E_arg - 1) :=
            mul_le_mul_of_nonneg_right h2_le_e (Real.exp_pos _).le
        _ = Real.exp E_arg := by rw [← Real.exp_add]; congr 1; ring
    have hlog_le_E : Real.log (numNoncrossingPaths S : ℝ) ≤ E_arg := by
      calc Real.log (numNoncrossingPaths S : ℝ)
          ≤ Real.log (Real.exp E_arg) := Real.log_le_log hnum_pos htotal_le
        _ = E_arg := Real.log_exp E_arg
    -- Finally compare `E_arg ≤ B * (log n + k * (log(n / (k + 1)) + 1))`.
    refine hlog_le_E.trans ?_
    have hlog_ratio_le_logn : Real.log ((n : ℝ) / ((k : ℝ) + 1)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity)
        (div_le_self hn_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k]))
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hk_le_sub2 : k ≤ n - 2 := by
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hsub : {p, q} ⊆ S := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      let T := S \ (S \ {p, q})
      have hT : T = {p, q} := Finset.sdiff_sdiff_eq_self hsub
      have hcol2 : Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [hT, Finset.coe_pair]; exact collinear_pair ℝ p q
      have hle := offline_le_card_of_collinear (Finset.sdiff_subset (t := {p, q})) hcol2
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hpq] at hle
      exact hle
    have hlog1_ge : (1 : ℝ) ≤ Real.log ((n : ℝ) / ((k : ℝ) + 1)) + 1 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) / ((k : ℝ) + 1) :=
        (one_le_div (by positivity)).mpr (by exact_mod_cast (by omega : k + 1 ≤ n))
      linarith [Real.log_nonneg h1]
    have hkr_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    change E_arg ≤ B * (Real.log (n : ℝ) + (k : ℝ) * (Real.log ((n : ℝ) / ((k : ℝ) + 1)) + 1))
    dsimp only [E_arg, B]
    push_cast
    set ln := Real.log (n : ℝ)
    set lr := Real.log ((n : ℝ) / ((k : ℝ) + 1))
    set l2 := Real.log 2
    set lC := Real.log (C : ℝ)
    have hconst : ln + 8 + 2 * lr + 2 * l2 + 2 * lC ≤ (20 + 6 * l2 + 6 * lC) * ln := by
      nlinarith only [hlogn_ge, hlog_ratio_le_logn, hlog2_nn, hlogC_nn]
    have hkterm : (k : ℝ) * (2 * lr + 6 + 2 * l2 + 3 * lC) ≤
        (20 + 6 * l2 + 6 * lC) * ((k : ℝ) * (lr + 1)) := by
      have hinner : 2 * lr + 6 + 2 * l2 + 3 * lC ≤ (20 + 6 * l2 + 6 * lC) * (lr + 1) := by
        nlinarith only [hlog1_ge, hlog2_nn, hlogC_nn]
      nlinarith only [hinner, hkr_nn]
    linarith

end Papers.arxiv_2303_00147
