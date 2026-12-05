module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Meszka, A. Pasotti, M. A. Pellegrini,
   "The seating couple problem in even case", arXiv:2308.16553v1,
   https://arxiv.org/abs/2308.16553v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16553.Preliminaries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Even Two-Length Perfect Matchings and Explicit Examples

This module formalizes in Lean with standard axioms Theorem 3.1 and Examples 3.2–3.3 from
Section 3 of Meszka, Pasotti, and Pellegrini, *The seating couple problem in even case*
(`arXiv:2308.16553`):

- Complete characterization (`exists_isPerfectMatching_twoLengths_even`) of when $K_{2n}$ admits a
  perfect matching with circular edge-length multiset $\{x^{n-a}, y^a\}$ for even $x \neq y$,
  $1 \le x, y \le n$, $1 \le a < n$, and $\gcd(\gcd(x, 2n), y) = 1$, separating the two cases
  $d \mid n$ and $d \nmid n$ for $d = \gcd(x, 2n)$.
- Explicit Case (1) realization on $K_{40}$ for $\{5^6, 12^{14}\}$ (`twoLengthsEvenExampleK40`
  and `twoLengthsEvenExampleK40_spec`).
- Explicit Case (2) realization on $K_{42}$ for $\{7^{13}, 12^8\}$ (`twoLengthsEvenExampleK42`
  and `twoLengthsEvenExampleK42_spec`).

## Main declarations

- `Papers.«arxiv-2308.16553».exists_isPerfectMatching_twoLengths_even`
- `Papers.«arxiv-2308.16553».twoLengthsEvenExampleK40`,
  `Papers.«arxiv-2308.16553».edgeSet_twoLengthsEvenExampleK40`,
  `Papers.«arxiv-2308.16553».isPerfectMatching_twoLengthsEvenExampleK40`,
  `Papers.«arxiv-2308.16553».edgeLengths_twoLengthsEvenExampleK40`,
  `Papers.«arxiv-2308.16553».twoLengthsEvenExampleK40_spec`
- `Papers.«arxiv-2308.16553».twoLengthsEvenExampleK42`,
  `Papers.«arxiv-2308.16553».edgeSet_twoLengthsEvenExampleK42`,
  `Papers.«arxiv-2308.16553».isPerfectMatching_twoLengthsEvenExampleK42`,
  `Papers.«arxiv-2308.16553».edgeLengths_twoLengthsEvenExampleK42`,
  `Papers.«arxiv-2308.16553».twoLengthsEvenExampleK42_spec`

## Source correspondence

- Section 3 (`main.tex` lines 396–454, Theorem `\label{thm:xy}`):
  `exists_isPerfectMatching_twoLengths_even`.
- Section 3 (`main.tex` lines 457–472, Example 3.2):
  `twoLengthsEvenExampleK40`, `edgeSet_twoLengthsEvenExampleK40`,
  `isPerfectMatching_twoLengthsEvenExampleK40`, `edgeLengths_twoLengthsEvenExampleK40`, and
  `twoLengthsEvenExampleK40_spec`.
- Section 3 (`main.tex` lines 474–493, Example 3.3):
  `twoLengthsEvenExampleK42`, `edgeSet_twoLengthsEvenExampleK42`,
  `isPerfectMatching_twoLengthsEvenExampleK42`, `edgeLengths_twoLengthsEvenExampleK42`, and
  `twoLengthsEvenExampleK42_spec`.
-/

public section

namespace Papers.arxiv_2308_16553

/-! ### 1. Multiset Filtering and Counting Helpers -/

private theorem filter_replicate_eq {α : Type*} (p : α → Prop) [DecidablePred p]
    (m : ℕ) (x : α) :
    (Multiset.replicate m x).filter p = if p x then Multiset.replicate m x else 0 := by
  induction m with
  | zero => simp
  | succ m ih => by_cases hp : p x <;> simp [Multiset.replicate_succ, hp, ih]

private theorem multiset_map_eq_two_replicate {ι : Type*} [Fintype ι]
    {f : ι → ℕ} {x y n a : ℕ} (hxy : x ≠ y) (han : a ≤ n)
    (hcard : Fintype.card ι = n) (hval : ∀ p, f p = x ∨ f p = y)
    (hcx : (Finset.univ.filter fun p ↦ f p = x).card = n - a) :
    (Finset.univ : Finset ι).val.map f =
      Multiset.replicate (n - a) x + Multiset.replicate a y := by
  classical
  have hcount_x : ((Finset.univ : Finset ι).val.map f).count x = n - a := by
    rw [Multiset.count_map]
    change (Finset.univ.filter fun p : ι ↦ x = f p).card = n - a
    simpa [eq_comm] using hcx
  have hfilter_not :
      (Finset.univ.filter fun p : ι ↦ ¬ f p = x) = Finset.univ.filter fun p : ι ↦ f p = y := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hval p with hp | hp
    · simp [hp, hxy]
    · simp [hp, hxy.symm]
  have hcount_y : ((Finset.univ : Finset ι).val.map f).count y = a := by
    rw [Multiset.count_map]
    change (Finset.univ.filter fun p : ι ↦ y = f p).card = a
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (p := fun p ↦ f p = x)
    rw [hcx, hfilter_not, Finset.card_univ, hcard] at hsum
    have hcy : (Finset.univ.filter fun p : ι ↦ f p = y).card = a := by omega
    simpa [eq_comm] using hcy
  ext z
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  by_cases hzx : z = x
  · subst hzx
    simp [hcount_x, hxy.symm]
  · by_cases hzy : z = y
    · subst hzy
      simp [hcount_y, hxy]
    · have hzero : ((Finset.univ : Finset ι).val.map f).count z = 0 := by
        refine Multiset.count_eq_zero.mpr fun hm ↦ ?_
        rcases Multiset.mem_map.mp hm with ⟨p, _, rfl⟩
        rcases hval p with hp | hp
        · exact hzx hp
        · exact hzy hp
      simp [hzero, Ne.symm hzx, Ne.symm hzy]

private theorem sumElim_comp {α β γ : Type*} (g : β → γ) (u w : α → β) :
    Sum.elim (g ∘ u) (g ∘ w) = g ∘ Sum.elim u w := by
  ext (_ | _) <;> rfl

/-! ### 2. Coset Grid Bijection and Rectangle Block Pairings -/

private def twoLengthsRectGrid (n x y M D : ℕ) (hn : 0 < n) (p : Fin M × Fin D) :
    Fin (2 * n) :=
  ⟨(p.1.val * x + p.2.val * y) % (2 * n), Nat.mod_lt _ (by omega)⟩

private theorem injective_twoLengthsRectGrid {n x y M D : ℕ} (hx : 0 < x) (hn : 0 < n)
    (hM : M = (2 * n) / Nat.gcd x (2 * n)) (hD : D = Nat.gcd x (2 * n))
    (hcop : Nat.Coprime (Nat.gcd x (2 * n)) y) :
    Function.Injective (twoLengthsRectGrid n x y M D hn) := by
  subst hM
  subst hD
  let d := Nat.gcd x (2 * n)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (2 * n) hx
  have hd_x : d ∣ x := Nat.gcd_dvd_left x (2 * n)
  have hd_2n : d ∣ 2 * n := Nat.gcd_dvd_right x (2 * n)
  intro p₁ p₂ hp
  have hmod_2n :
      (p₁.1.val * x + p₁.2.val * y) % (2 * n) = (p₂.1.val * x + p₂.2.val * y) % (2 * n) :=
    congrArg Fin.val hp
  have hj_eq : p₁.2 = p₂.2 := by
    have hmod_d := congrArg (· % d) hmod_2n
    rw [Nat.mod_mod_of_dvd _ hd_2n, Nat.mod_mod_of_dvd _ hd_2n] at hmod_d
    rcases hd_x with ⟨x', hx'⟩
    have hrem : ∀ (i : ℕ) (j : Fin d), (i * x + j.val * y) % d = (j.val * y) % d := by
      intro i j
      have hrw : i * x + j.val * y = j.val * y + (i * x') * d := by rw [hx']; ring
      rw [hrw, Nat.add_mul_mod_self_right]
    rw [hrem, hrem] at hmod_d
    have hmeq_j : p₁.2.val * y ≡ p₂.2.val * y [MOD d] := hmod_d
    have hmeq_j' : p₁.2.val ≡ p₂.2.val [MOD d] := hmeq_j.cancel_right_of_coprime hcop
    exact Fin.ext (hmeq_j'.eq_of_lt_of_lt p₁.2.isLt p₂.2.isLt)
  have hi_eq : p₁.1 = p₂.1 := by
    have hmeq : p₁.1.val * x + p₁.2.val * y ≡ p₂.1.val * x + p₁.2.val * y [MOD 2 * n] := by
      rw [Nat.ModEq, hmod_2n, hj_eq]
    have hmeq_mul : p₁.1.val * x ≡ p₂.1.val * x [MOD 2 * n] :=
      Nat.ModEq.add_right_cancel' (p₁.2.val * y) hmeq
    have hx_eq : x = d * (x / d) := (Nat.mul_div_cancel' hd_x).symm
    have h2n_eq : 2 * n = d * ((2 * n) / d) := (Nat.mul_div_cancel' hd_2n).symm
    have hcop_m : Nat.Coprime (x / d) ((2 * n) / d) := Nat.coprime_div_gcd_div_gcd hd_pos
    have hmul_rw : ∀ i : ℕ, d * (i * (x / d)) = i * x := fun i ↦ by
      calc d * (i * (x / d)) = i * (d * (x / d)) := by ring
      _ = i * x := by rw [← hx_eq]
    have hmeq_scaled : d * (p₁.1.val * (x / d)) ≡ d * (p₂.1.val * (x / d))
        [MOD d * ((2 * n) / d)] := by
      rwa [hmul_rw, hmul_rw, ← h2n_eq]
    have hmeq_i : p₁.1.val * (x / d) ≡ p₂.1.val * (x / d) [MOD (2 * n) / d] :=
      Nat.ModEq.mul_left_cancel' hd_pos.ne' hmeq_scaled
    have hmeq_i' : p₁.1.val ≡ p₂.1.val [MOD (2 * n) / d] :=
      hmeq_i.cancel_right_of_coprime hcop_m.symm
    exact Fin.ext (hmeq_i'.eq_of_lt_of_lt p₁.1.isLt p₂.1.isLt)
  exact Prod.ext hi_eq hj_eq

private def rectLeft (nbar h : ℕ) (alloc : ℕ → ℕ)
    (p : Fin h × Fin nbar × Fin 2) : Fin (2 * nbar) × Fin (2 * h) :=
  let k := p.1
  let t := p.2.1
  let b := p.2.2
  if t.val < alloc k.val then
    (⟨2 * t.val, by omega⟩, ⟨2 * k.val + b.val, by omega⟩)
  else
    (⟨2 * t.val + b.val, by omega⟩, ⟨2 * k.val, by omega⟩)

private def rectRight (nbar h : ℕ) (alloc : ℕ → ℕ)
    (p : Fin h × Fin nbar × Fin 2) : Fin (2 * nbar) × Fin (2 * h) :=
  let k := p.1
  let t := p.2.1
  let b := p.2.2
  if t.val < alloc k.val then
    (⟨2 * t.val + 1, by omega⟩, ⟨2 * k.val + b.val, by omega⟩)
  else
    (⟨2 * t.val + b.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩)

private theorem surjective_rectPairs (nbar h : ℕ) (alloc : ℕ → ℕ) :
    Function.Surjective (Sum.elim (rectLeft nbar h alloc) (rectRight nbar h alloc)) := by
  rintro ⟨i, j⟩
  let k : Fin h := ⟨j.val / 2, by omega⟩
  let c : Fin 2 := ⟨j.val % 2, by omega⟩
  let t : Fin nbar := ⟨i.val / 2, by omega⟩
  let p : Fin 2 := ⟨i.val % 2, by omega⟩
  by_cases hlt : t.val < alloc k.val
  · by_cases hp : i.val % 2 = 0
    · refine ⟨.inl (k, t, c), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · simp only [Sum.elim_inl, rectLeft, hlt, ↓reduceIte]
        change 2 * (i.val / 2) = i.val; omega
      · simp only [Sum.elim_inl, rectLeft, hlt, ↓reduceIte]
        change 2 * (j.val / 2) + j.val % 2 = j.val; omega
    · refine ⟨.inr (k, t, c), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · simp only [Sum.elim_inr, rectRight, hlt, ↓reduceIte]
        change 2 * (i.val / 2) + 1 = i.val; omega
      · simp only [Sum.elim_inr, rectRight, hlt, ↓reduceIte]
        change 2 * (j.val / 2) + j.val % 2 = j.val; omega
  · by_cases hc : j.val % 2 = 0
    · refine ⟨.inl (k, t, p), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · simp only [Sum.elim_inl, rectLeft, hlt, ↓reduceIte]
        change 2 * (i.val / 2) + i.val % 2 = i.val; omega
      · simp only [Sum.elim_inl, rectLeft, hlt, ↓reduceIte]
        change 2 * (j.val / 2) = j.val; omega
    · refine ⟨.inr (k, t, p), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · simp only [Sum.elim_inr, rectRight, hlt, ↓reduceIte]
        change 2 * (i.val / 2) + i.val % 2 = i.val; omega
      · simp only [Sum.elim_inr, rectRight, hlt, ↓reduceIte]
        change 2 * (j.val / 2) + 1 = j.val; omega

private theorem injective_rectPairs (nbar h : ℕ) (alloc : ℕ → ℕ) :
    Function.Injective (Sum.elim (rectLeft nbar h alloc) (rectRight nbar h alloc)) := by
  have hcard :
      Fintype.card ((Fin h × Fin nbar × Fin 2) ⊕ (Fin h × Fin nbar × Fin 2)) =
        Fintype.card (Fin (2 * nbar) × Fin (2 * h)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  exact ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨surjective_rectPairs nbar h alloc, hcard⟩).1

private theorem circDist_rectPairs {n x y nbar h : ℕ} (hn : 0 < n) (hx : x ≤ n) (hy : y ≤ n)
    (alloc : ℕ → ℕ) (p : Fin h × Fin nbar × Fin 2) :
    circDist
      (twoLengthsRectGrid n x y (2 * nbar) (2 * h) hn (rectLeft nbar h alloc p))
      (twoLengthsRectGrid n x y (2 * nbar) (2 * h) hn (rectRight nbar h alloc p)) =
      if p.2.1.val < alloc p.1.val then x else y := by
  split_ifs with hlt
  · simp only [rectLeft, rectRight, hlt, ↓reduceIte, twoLengthsRectGrid]
    have hrw : (2 * p.2.1.val + 1) * x + (2 * p.1.val + p.2.2.val) * y =
        (2 * p.2.1.val * x + (2 * p.1.val + p.2.2.val) * y) + x := by ring
    have hcd := circDist_mod_add (v := 2 * n) (2 * p.2.1.val * x + (2 * p.1.val + p.2.2.val) * y)
      (x := x) (by omega)
      (h₁ := Nat.mod_lt _ (by omega)) (h₂ := Nat.mod_lt _ (by omega))
    simpa [hrw] using hcd
  · simp only [rectLeft, rectRight, hlt, ↓reduceIte, twoLengthsRectGrid]
    have hrw : (2 * p.2.1.val + p.2.2.val) * x + (2 * p.1.val + 1) * y =
        ((2 * p.2.1.val + p.2.2.val) * x + 2 * p.1.val * y) + y := by ring
    have hcd := circDist_mod_add (v := 2 * n) ((2 * p.2.1.val + p.2.2.val) * x + 2 * p.1.val * y)
      (x := y) (by omega)
      (h₁ := Nat.mod_lt _ (by omega)) (h₂ := Nat.mod_lt _ (by omega))
    simpa [hrw] using hcd

private theorem card_filter_lt_fin (nbar m : ℕ) (hm : m ≤ nbar) :
    (Finset.univ.filter fun t : Fin nbar ↦ t.val < m).card = m := by
  have hbij : (Finset.univ.filter fun t : Fin nbar ↦ t.val < m).card = (Finset.range m).card := by
    refine Finset.card_bij (fun t _ ↦ t.val) (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun a ha ↦ ?_)
    · exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
    · have ha' : a < m := Finset.mem_range.mp ha
      exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩, rfl⟩
  rwa [Finset.card_range] at hbij

private theorem card_filter_rect (nbar h : ℕ) (alloc : ℕ → ℕ)
    (halloc : ∀ k < h, alloc k ≤ nbar) :
    (Finset.univ.filter fun p : Fin h × Fin nbar × Fin 2 ↦ p.2.1.val < alloc p.1.val).card =
      ∑ k ∈ Finset.range h, 2 * alloc k := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ ∑ q : Fin nbar × Fin 2, if q.1.val < alloc k then (1 : ℕ) else 0)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkh : k < h := Finset.mem_range.mp hk
  rw [Fintype.sum_prod_type]
  have hinner : ∀ t : Fin nbar,
      (∑ _ : Fin 2, if t.val < alloc k then (1 : ℕ) else 0) =
        if t.val < alloc k then 2 else 0 := fun t ↦ by
    split_ifs <;> simp
  simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
    card_filter_lt_fin nbar (alloc k) (halloc k hkh), Nat.mul_comm]

private def case2Left (nbar h : ℕ) (alloc : ℕ → ℕ) :
    (Fin h × Fin nbar × Fin 2) ⊕ Fin h → Fin (2 * nbar + 1) × Fin (2 * h)
  | .inl p => ((rectLeft nbar h alloc p).1.castSucc, (rectLeft nbar h alloc p).2)
  | .inr k => (⟨2 * nbar, by omega⟩, ⟨2 * k.val, by omega⟩)

private def case2Right (nbar h : ℕ) (alloc : ℕ → ℕ) :
    (Fin h × Fin nbar × Fin 2) ⊕ Fin h → Fin (2 * nbar + 1) × Fin (2 * h)
  | .inl p => ((rectRight nbar h alloc p).1.castSucc, (rectRight nbar h alloc p).2)
  | .inr k => (⟨2 * nbar, by omega⟩, ⟨2 * k.val + 1, by omega⟩)

private theorem surjective_case2Pairs (nbar h : ℕ) (alloc : ℕ → ℕ) :
    Function.Surjective (Sum.elim (case2Left nbar h alloc) (case2Right nbar h alloc)) := by
  rintro ⟨i, j⟩
  by_cases hi : i.val < 2 * nbar
  · rcases surjective_rectPairs nbar h alloc (⟨i.val, hi⟩, j) with ⟨p | p, hp⟩
    · refine ⟨.inl (.inl p), Prod.ext (Fin.ext ?_) ?_⟩
      · exact congrArg (fun q : Fin (2 * nbar) × Fin (2 * h) ↦ q.1.val) hp
      · change (rectLeft nbar h alloc p).2 = j
        exact congrArg Prod.snd hp
    · refine ⟨.inr (.inl p), Prod.ext (Fin.ext ?_) ?_⟩
      · exact congrArg (fun q : Fin (2 * nbar) × Fin (2 * h) ↦ q.1.val) hp
      · change (rectRight nbar h alloc p).2 = j
        exact congrArg Prod.snd hp
  · have hi_eq : i.val = 2 * nbar := by have := i.isLt; omega
    let k : Fin h := ⟨j.val / 2, by omega⟩
    by_cases hj : j.val % 2 = 0
    · refine ⟨.inl (.inr k), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · change 2 * nbar = i.val; exact hi_eq.symm
      · change 2 * (j.val / 2) = j.val; omega
    · refine ⟨.inr (.inr k), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
      · change 2 * nbar = i.val; exact hi_eq.symm
      · change 2 * (j.val / 2) + 1 = j.val; omega

private theorem injective_case2Pairs (nbar h : ℕ) (alloc : ℕ → ℕ) :
    Function.Injective (Sum.elim (case2Left nbar h alloc) (case2Right nbar h alloc)) := by
  have hcard :
      Fintype.card (((Fin h × Fin nbar × Fin 2) ⊕ Fin h) ⊕
          ((Fin h × Fin nbar × Fin 2) ⊕ Fin h)) =
        Fintype.card (Fin (2 * nbar + 1) × Fin (2 * h)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  exact ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨surjective_case2Pairs nbar h alloc, hcard⟩).1

private theorem circDist_case2Pairs {n x y nbar h : ℕ} (hn : 0 < n) (hx : x ≤ n) (hy : y ≤ n)
    (alloc : ℕ → ℕ) (p : (Fin h × Fin nbar × Fin 2) ⊕ Fin h) :
    circDist
      (twoLengthsRectGrid n x y (2 * nbar + 1) (2 * h) hn (case2Left nbar h alloc p))
      (twoLengthsRectGrid n x y (2 * nbar + 1) (2 * h) hn (case2Right nbar h alloc p)) =
      match p with
      | .inl q => if q.2.1.val < alloc q.1.val then x else y
      | .inr _ => y := by
  rcases p with q | k
  · have hleft :
        twoLengthsRectGrid n x y (2 * nbar + 1) (2 * h) hn (case2Left nbar h alloc (.inl q)) =
          twoLengthsRectGrid n x y (2 * nbar) (2 * h) hn (rectLeft nbar h alloc q) :=
      Fin.ext rfl
    have hright :
        twoLengthsRectGrid n x y (2 * nbar + 1) (2 * h) hn (case2Right nbar h alloc (.inl q)) =
          twoLengthsRectGrid n x y (2 * nbar) (2 * h) hn (rectRight nbar h alloc q) :=
      Fin.ext rfl
    rw [hleft, hright]
    exact circDist_rectPairs hn hx hy alloc q
  · simp only [case2Left, case2Right, twoLengthsRectGrid]
    have hrw : 2 * nbar * x + (2 * k.val + 1) * y =
        (2 * nbar * x + 2 * k.val * y) + y := by ring
    have hcd := circDist_mod_add (v := 2 * n) (2 * nbar * x + 2 * k.val * y)
      (x := y) (by omega)
      (h₁ := Nat.mod_lt _ (by omega)) (h₂ := Nat.mod_lt _ (by omega))
    simpa [hrw] using hcd

private def case1Alloc (nbar q r k : ℕ) : ℕ :=
  if k = 0 then r else if k ≤ q then nbar else 0

private def case2Alloc (nbar q r k : ℕ) : ℕ :=
  if r = 0 then (if k < q then nbar else 0)
  else case1Alloc nbar q r k

private theorem sum_case1Alloc {nbar h q r : ℕ} (hq : q < h) :
    (∑ k ∈ Finset.range h, 2 * case1Alloc nbar q r k) = 2 * nbar * q + 2 * r := by
  have hsplit : ∀ k : ℕ, 2 * case1Alloc nbar q r k =
      (if k = 0 then 2 * r else 0) + (if 1 ≤ k ∧ k ≤ q then 2 * nbar else 0) := fun k ↦ by
    simp only [case1Alloc]
    split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hf0 : (Finset.range h).filter (· = 0) = {0} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
  have hf1 : (Finset.range h).filter (fun k ↦ 1 ≤ k ∧ k ≤ q) = Finset.Icc 1 q := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  have hs0 : (∑ k ∈ Finset.range h, if k = 0 then 2 * r else 0) = 2 * r := by
    rw [← Finset.sum_filter, hf0, Finset.sum_singleton]
  have hs1 : (∑ k ∈ Finset.range h, if 1 ≤ k ∧ k ≤ q then 2 * nbar else 0) = q * (2 * nbar) := by
    rw [← Finset.sum_filter, hf1, Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
  rw [hs0, hs1]; ring

private theorem sum_case2Alloc {nbar h q r : ℕ}
    (hq0 : r = 0 → q ≤ h) (hqpos : 0 < r → q < h) :
    (∑ k ∈ Finset.range h, 2 * case2Alloc nbar q r k) = 2 * nbar * q + 2 * r := by
  by_cases hr0 : r = 0
  · subst hr0
    have hq : q ≤ h := hq0 rfl
    have hterm : ∀ k : ℕ, 2 * case2Alloc nbar q 0 k = if k < q then 2 * nbar else 0 := fun k ↦ by
      simp only [case2Alloc, ↓reduceIte]; split_ifs <;> ring
    simp_rw [hterm, ← Finset.sum_filter]
    have hf : (Finset.range h).filter (· < q) = Finset.range q := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hf, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  · have hq : q < h := hqpos (Nat.pos_of_ne_zero hr0)
    have hterm : ∀ k : ℕ, case2Alloc nbar q r k = case1Alloc nbar q r k := fun k ↦ by
      simp [case2Alloc, hr0]
    simp_rw [hterm]
    exact sum_case1Alloc hq

/-! ### 3. General Case (1) and Case (2) Subgraphs and Theorem 3.1 -/

private def case1Subgraph {n x y nbar h q r : ℕ} (hn : 0 < n) (hx : 0 < x)
    (hcop : Nat.Coprime (Nat.gcd x (2 * n)) y)
    (hM : 2 * nbar = (2 * n) / Nat.gcd x (2 * n)) (hD : 2 * h = Nat.gcd x (2 * n)) :
    (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph :=
  let g := twoLengthsRectGrid n x y (2 * nbar) (2 * h) hn
  let u := g ∘ rectLeft nbar h (case1Alloc nbar q r)
  let w := g ∘ rectRight nbar h (case1Alloc nbar q r)
  subgraphOfDisjointPairs u w
    (sumElim_comp g _ _ ▸ (injective_twoLengthsRectGrid hx hn hM hD hcop).comp
      (injective_rectPairs nbar h (case1Alloc nbar q r)))

private theorem isPerfectMatching_case1Subgraph {n x y nbar h q r : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hcop : Nat.Coprime (Nat.gcd x (2 * n)) y)
    (hM : 2 * nbar = (2 * n) / Nat.gcd x (2 * n)) (hD : 2 * h = Nat.gcd x (2 * n))
    (hprod : 2 * h * nbar = n) :
    (case1Subgraph (n := n) (x := x) (y := y) (nbar := nbar) (h := h) (q := q) (r := r)
      hn hx hcop hM hD).IsPerfectMatching := by
  refine isPerfectMatching_subgraphOfDisjointPairs _ _ _ ?_
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  linarith

private theorem edgeLengths_case1Subgraph {n a x y nbar h q r : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hxn : x ≤ n) (hyn : y ≤ n) (hxy : x ≠ y)
    (han : a ≤ n) (hq : q < h) (hr : r ≤ nbar)
    (hcop : Nat.Coprime (Nat.gcd x (2 * n)) y)
    (hM : 2 * nbar = (2 * n) / Nat.gcd x (2 * n)) (hD : 2 * h = Nat.gcd x (2 * n))
    (hprod : 2 * h * nbar = n) (hsum : 2 * nbar * q + 2 * r = n - a) :
    edgeLengths (case1Subgraph (n := n) (x := x) (y := y) (nbar := nbar) (h := h) (q := q)
      (r := r) hn hx hcop hM hD) =
      Multiset.replicate (n - a) x + Multiset.replicate a y := by
  rw [case1Subgraph, edgeLengths_subgraphOfDisjointPairs]
  dsimp only [Function.comp_apply]
  let f : Fin h × Fin nbar × Fin 2 → ℕ := fun p ↦
    if p.2.1.val < case1Alloc nbar q r p.1.val then x else y
  have hmap :
      ((Finset.univ : Finset (Fin h × Fin nbar × Fin 2)).val.map fun p ↦
        circDist
          (twoLengthsRectGrid n x y (2 * nbar) (2 * h) hn
            (rectLeft nbar h (case1Alloc nbar q r) p))
          (twoLengthsRectGrid n x y (2 * nbar) (2 * h) hn
            (rectRight nbar h (case1Alloc nbar q r) p))) =
        (Finset.univ : Finset (Fin h × Fin nbar × Fin 2)).val.map f :=
    Multiset.map_congr rfl fun p _ ↦ circDist_rectPairs hn hxn hyn (case1Alloc nbar q r) p
  rw [hmap]
  refine multiset_map_eq_two_replicate hxy han ?_ ?_ ?_
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
    linarith
  · intro p
    dsimp [f]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  · have hfilt : (Finset.univ.filter fun p : Fin h × Fin nbar × Fin 2 ↦ f p = x) =
        Finset.univ.filter fun p : Fin h × Fin nbar × Fin 2 ↦
          p.2.1.val < case1Alloc nbar q r p.1.val := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      split_ifs with hlt
      · simp [hlt]
      · simp [hlt, hxy.symm]
    rw [hfilt, card_filter_rect nbar h (case1Alloc nbar q r) ?_, sum_case1Alloc hq, hsum]
    intro k _
    simp only [case1Alloc]
    split_ifs <;> omega

private def case2Subgraph {n x y nbar h q r : ℕ} (hn : 0 < n) (hx : 0 < x)
    (hcop : Nat.Coprime (Nat.gcd x (2 * n)) y)
    (hM : 2 * nbar + 1 = (2 * n) / Nat.gcd x (2 * n)) (hD : 2 * h = Nat.gcd x (2 * n)) :
    (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph :=
  let g := twoLengthsRectGrid n x y (2 * nbar + 1) (2 * h) hn
  let u := g ∘ case2Left nbar h (case2Alloc nbar q r)
  let w := g ∘ case2Right nbar h (case2Alloc nbar q r)
  subgraphOfDisjointPairs u w
    (sumElim_comp g _ _ ▸ (injective_twoLengthsRectGrid hx hn hM hD hcop).comp
      (injective_case2Pairs nbar h (case2Alloc nbar q r)))

private theorem isPerfectMatching_case2Subgraph {n x y nbar h q r : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hcop : Nat.Coprime (Nat.gcd x (2 * n)) y)
    (hM : 2 * nbar + 1 = (2 * n) / Nat.gcd x (2 * n)) (hD : 2 * h = Nat.gcd x (2 * n))
    (hprod : h * (2 * nbar + 1) = n) :
    (case2Subgraph (n := n) (x := x) (y := y) (nbar := nbar) (h := h) (q := q) (r := r)
      hn hx hcop hM hD).IsPerfectMatching := by
  refine isPerfectMatching_subgraphOfDisjointPairs _ _ _ ?_
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin]
  linarith

private theorem edgeLengths_case2Subgraph {n a x y nbar h q r : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hxn : x ≤ n) (hyn : y ≤ n) (hxy : x ≠ y)
    (han : a ≤ n) (hq0 : r = 0 → q ≤ h) (hqpos : 0 < r → q < h) (hr : r ≤ nbar)
    (hcop : Nat.Coprime (Nat.gcd x (2 * n)) y)
    (hM : 2 * nbar + 1 = (2 * n) / Nat.gcd x (2 * n)) (hD : 2 * h = Nat.gcd x (2 * n))
    (hprod : h * (2 * nbar + 1) = n) (hsum : 2 * nbar * q + 2 * r = n - a) :
    edgeLengths (case2Subgraph (n := n) (x := x) (y := y) (nbar := nbar) (h := h) (q := q)
      (r := r) hn hx hcop hM hD) =
      Multiset.replicate (n - a) x + Multiset.replicate a y := by
  rw [case2Subgraph, edgeLengths_subgraphOfDisjointPairs]
  dsimp only [Function.comp_apply]
  let f : (Fin h × Fin nbar × Fin 2) ⊕ Fin h → ℕ
    | .inl q' => if q'.2.1.val < case2Alloc nbar q r q'.1.val then x else y
    | .inr _ => y
  have hmap :
      ((Finset.univ : Finset ((Fin h × Fin nbar × Fin 2) ⊕ Fin h)).val.map fun p ↦
        circDist
          (twoLengthsRectGrid n x y (2 * nbar + 1) (2 * h) hn
            (case2Left nbar h (case2Alloc nbar q r) p))
          (twoLengthsRectGrid n x y (2 * nbar + 1) (2 * h) hn
            (case2Right nbar h (case2Alloc nbar q r) p))) =
        (Finset.univ : Finset ((Fin h × Fin nbar × Fin 2) ⊕ Fin h)).val.map f :=
    Multiset.map_congr rfl fun p _ ↦ circDist_case2Pairs hn hxn hyn (case2Alloc nbar q r) p
  rw [hmap]
  refine multiset_map_eq_two_replicate hxy han ?_ ?_ ?_
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
    linarith
  · rintro (q' | k)
    · dsimp [f]
      split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    · exact Or.inr rfl
  · have hset :
        (Finset.univ.filter fun p : (Fin h × Fin nbar × Fin 2) ⊕ Fin h ↦ f p = x) =
          (Finset.univ.filter fun q' : Fin h × Fin nbar × Fin 2 ↦
            q'.2.1.val < case2Alloc nbar q r q'.1.val).map Function.Embedding.inl := by
      ext (q' | k)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right, f]
        split_ifs with hlt <;> simp [hlt, hxy.symm]
      · simp [f, hxy.symm]
    rw [hset, Finset.card_map, card_filter_rect nbar h (case2Alloc nbar q r) ?_,
      sum_case2Alloc hq0 hqpos, hsum]
    intro k _
    simp only [case2Alloc, case1Alloc]
    split_ifs <;> omega

/-- Complete characterization of when $K_{2n}$ admits a perfect matching with circular edge-length
multiset $\{x^{n-a}, y^a\}$ for even $x \neq y$, $1 \le x, y \le n$, $1 \le a < n$, and
$\gcd(\gcd(x, 2n), y) = 1$. -/
theorem exists_isPerfectMatching_twoLengths_even {n a x y : ℕ}
    (hx_even : Even x) (hxy : x ≠ y) (hx1 : 1 ≤ x) (hxn : x ≤ n)
    (hy1 : 1 ≤ y) (hyn : y ≤ n) (ha1 : 1 ≤ a) (han : a < n)
    (hcop : Nat.Coprime (Nat.gcd x (2 * n)) y) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate (n - a) x + Multiset.replicate a y) ↔
      (Nat.gcd x (2 * n) ∣ n ∧ Even (n - a)) ∨
        (¬ Nat.gcd x (2 * n) ∣ n ∧ Even (n - a) ∧
          n - a ≤ (2 * n - Nat.gcd x (2 * n)) / 2) := by
  let d := Nat.gcd x (2 * n)
  have hn_pos : 0 < n := by omega
  have hx_pos : 0 < x := by omega
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (2 * n) hx_pos
  have hd_x : d ∣ x := Nat.gcd_dvd_left x (2 * n)
  have hd_2n : d ∣ 2 * n := Nat.gcd_dvd_right x (2 * n)
  have hd_two : 2 ∣ d := Nat.dvd_gcd (even_iff_two_dvd.mp hx_even) ⟨n, rfl⟩
  have hy_not_even : ¬ Even y := by
    intro hy_ev
    have h21 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd hd_two (even_iff_two_dvd.mp hy_ev)
    omega
  refine ⟨fun ⟨F, hF, hL⟩ ↦ ?_, fun hcond ↦ ?_⟩
  · have hev_card := even_card_filter_even_of_isPerfectMatching hF hL
    have hev_na : Even (n - a) := by
      simp only [Multiset.filter_add, filter_replicate_eq, hx_even, hy_not_even, ↓reduceIte,
        add_zero, Multiset.card_replicate] at hev_card
      exact hev_card
    by_cases hdn : d ∣ n
    · exact Or.inl ⟨hdn, hev_na⟩
    · have hle := card_filter_dvd_le_of_isPerfectMatching hF hL hd_2n hdn
      simp only [Multiset.filter_add, filter_replicate_eq, hd_x, ↓reduceIte, Multiset.card_add,
        Multiset.card_replicate] at hle
      exact Or.inr ⟨hdn, hev_na, by omega⟩
  · let h := d / 2
    have hD : 2 * h = d := Nat.mul_div_cancel' hd_two
    have hh_pos : 0 < h := by
      have hd_ge2 : 2 ≤ d := Nat.le_of_dvd hd_pos hd_two
      omega
    have hd_le_n : d ≤ n := (Nat.le_of_dvd hx_pos hd_x).trans hxn
    rcases hcond with ⟨hdn, hev_na⟩ | ⟨hdn, hev_na, hle_na⟩
    · let nbar := n / d
      have hn_eq : d * nbar = n := Nat.mul_div_cancel' hdn
      have hprod : 2 * h * nbar = n := by rw [hD, hn_eq]
      have hnbar_pos : 0 < nbar := Nat.div_pos hd_le_n hd_pos
      have hM : 2 * nbar = (2 * n) / d := by
        have h1 : 2 * n = d * (2 * nbar) := by rw [← hn_eq]; ring
        rw [h1, Nat.mul_div_right _ hd_pos]
      rcases hev_na with ⟨k, hk⟩
      have hna_half : n - a = 2 * k := by omega
      let q := k / nbar
      let r := k % nbar
      have hr_lt : r < nbar := Nat.mod_lt k hnbar_pos
      have hdiv : nbar * q + r = k := Nat.div_add_mod k nbar
      have hsum : 2 * nbar * q + 2 * r = n - a := by
        calc 2 * nbar * q + 2 * r = 2 * (nbar * q + r) := by ring
        _ = 2 * k := by rw [hdiv]
        _ = n - a := hna_half.symm
      have hq_lt : q < h := by
        by_contra hge
        push Not at hge
        have hmul : h * nbar ≤ q * nbar := Nat.mul_le_mul_right nbar hge
        have h1 : 2 * h * nbar ≤ 2 * nbar * q := by nlinarith
        omega
      exact ⟨case1Subgraph hn_pos hx_pos hcop hM hD,
        isPerfectMatching_case1Subgraph hn_pos hx_pos hcop hM hD hprod,
        edgeLengths_case1Subgraph hn_pos hx_pos hxn hyn hxy han.le hq_lt hr_lt.le
          hcop hM hD hprod hsum⟩
    · let m := (2 * n) / d
      have hm_mul : d * m = 2 * n := Nat.mul_div_cancel' hd_2n
      have hm_odd : Odd m := by
        by_contra hm_ev
        rcases Nat.not_odd_iff_even.mp hm_ev with ⟨m', hm'⟩
        exact hdn ⟨m', by nlinarith⟩
      have hm_ge3 : 3 ≤ m := by
        have hm_gt1 : 1 < m := by
          by_contra hm_le1
          have : d * m ≤ d * 1 := Nat.mul_le_mul_left d (by omega)
          omega
        rcases hm_odd with ⟨u, hu⟩
        omega
      let nbar := (m - 1) / 2
      have hM : 2 * nbar + 1 = m := by
        rcases hm_odd with ⟨u, hu⟩
        omega
      have hnbar_pos : 0 < nbar := Nat.div_pos (by omega) (by omega)
      have hprod : h * (2 * nbar + 1) = n := by
        have h2 : 2 * (h * (2 * nbar + 1)) = 2 * n := by
          calc 2 * (h * (2 * nbar + 1)) = (2 * h) * m := by rw [hM]; ring
          _ = d * m := by rw [hD]
          _ = 2 * n := hm_mul
        exact Nat.eq_of_mul_eq_mul_left (by omega) h2
      have hbound_na : n - a ≤ 2 * h * nbar := by
        have h2n_eq : 2 * n = 4 * h * nbar + 2 * h := by
          calc 2 * n = 2 * (h * (2 * nbar + 1)) := by rw [hprod]
          _ = 4 * h * nbar + 2 * h := by ring
        have h2n_sub : (2 * n - d) / 2 = 2 * h * nbar := by
          have hsub : 2 * n - d = 2 * (2 * h * nbar) := by
            rw [h2n_eq, ← hD, Nat.add_sub_cancel]
            ring
          rw [hsub, Nat.mul_div_right _ (by omega)]
        exact hle_na.trans_eq h2n_sub
      rcases hev_na with ⟨k, hk⟩
      have hna_half : n - a = 2 * k := by omega
      let q := k / nbar
      let r := k % nbar
      have hr_lt : r < nbar := Nat.mod_lt k hnbar_pos
      have hdiv : nbar * q + r = k := Nat.div_add_mod k nbar
      have hsum : 2 * nbar * q + 2 * r = n - a := by
        calc 2 * nbar * q + 2 * r = 2 * (nbar * q + r) := by ring
        _ = 2 * k := by rw [hdiv]
        _ = n - a := hna_half.symm
      have hq0 : r = 0 → q ≤ h := fun hr0 ↦ by
        by_contra hge
        push Not at hge
        have hmul : (h + 1) * nbar ≤ q * nbar := Nat.mul_le_mul_right nbar (by omega)
        have h1 : 2 * (h + 1) * nbar ≤ 2 * nbar * q := by nlinarith
        have h2 : 2 * h * nbar + 2 * nbar = 2 * (h + 1) * nbar := by ring
        omega
      have hqpos : 0 < r → q < h := fun hrp ↦ by
        by_contra hge
        push Not at hge
        have hmul : h * nbar ≤ q * nbar := Nat.mul_le_mul_right nbar hge
        have : 2 * h * nbar < 2 * nbar * q + 2 * r := by nlinarith
        omega
      exact ⟨case2Subgraph hn_pos hx_pos hcop hM hD,
        isPerfectMatching_case2Subgraph hn_pos hx_pos hcop hM hD hprod,
        edgeLengths_case2Subgraph hn_pos hx_pos hxn hyn hxy han.le hq0 hqpos hr_lt.le
          hcop hM hD hprod hsum⟩

/-! ### 4. Concrete Examples from Theorem 3.1 (Examples 3.2 and 3.3) -/

/-- Explicit Case (1) perfect matching on $K_{40}$ ($n = 20, x = 12, y = 5, a = 6$) realizing
$\{5^6, 12^{14}\}$, with $d = \gcd(12, 40) = 4 \mid 20$, $\bar{n} = 5$, $q = 1$, and $r = 2$. -/
def twoLengthsEvenExampleK40 : (SimpleGraph.completeGraph (Fin 40)).Subgraph :=
  case1Subgraph (n := 20) (x := 12) (y := 5) (nbar := 5) (h := 2) (q := 1) (r := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Explicit edge set of `twoLengthsEvenExampleK40`, matching $A \cup (B + 10)$ in Example 3.2. -/
theorem edgeSet_twoLengthsEvenExampleK40 :
    twoLengthsEvenExampleK40.edgeSet =
      {s(0, 12), s(24, 36), s(5, 17), s(29, 1), s(8, 13), s(20, 25), s(32, 37), s(4, 9),
        s(16, 21), s(28, 33), s(10, 22), s(34, 6), s(18, 30), s(2, 14), s(26, 38), s(15, 27),
        s(39, 11), s(23, 35), s(7, 19), s(31, 3)} := by
  let S : Finset (Sym2 (Fin 40)) :=
    {s(0, 12), s(24, 36), s(5, 17), s(29, 1), s(8, 13), s(20, 25), s(32, 37), s(4, 9), s(16, 21),
      s(28, 33), s(10, 22), s(34, 6), s(18, 30), s(2, 14), s(26, 38), s(15, 27), s(39, 11),
      s(23, 35), s(7, 19), s(31, 3)}
  have hfin :
      (Finset.univ : Finset (Fin 2 × Fin 5 × Fin 2)).image
        (fun p ↦ s(
          twoLengthsRectGrid 20 12 5 (2 * 5) (2 * 2) (by decide)
            (rectLeft 5 2 (case1Alloc 5 1 2) p),
          twoLengthsRectGrid 20 12 5 (2 * 5) (2 * 2) (by decide)
            (rectRight 5 2 (case1Alloc 5 1 2) p))) = S := by
    decide
  have hcoe := congrArg (SetLike.coe : Finset (Sym2 (Fin 40)) → Set (Sym2 (Fin 40))) hfin
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hcoe
  have hcoe_S :
      (S : Set (Sym2 (Fin 40))) =
        {s(0, 12), s(24, 36), s(5, 17), s(29, 1), s(8, 13), s(20, 25), s(32, 37), s(4, 9),
          s(16, 21), s(28, 33), s(10, 22), s(34, 6), s(18, 30), s(2, 14), s(26, 38), s(15, 27),
          s(39, 11), s(23, 35), s(7, 19), s(31, 3)} := by
    simp only [S, Finset.coe_insert, Finset.coe_singleton]
  rw [twoLengthsEvenExampleK40, case1Subgraph, edgeSet_subgraphOfDisjointPairs]
  exact hcoe.trans hcoe_S

/-- `twoLengthsEvenExampleK40` is a perfect matching of $K_{40}$. -/
theorem isPerfectMatching_twoLengthsEvenExampleK40 :
    twoLengthsEvenExampleK40.IsPerfectMatching :=
  isPerfectMatching_case1Subgraph (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- The circular edge-length multiset of `twoLengthsEvenExampleK40` is $\{5^6, 12^{14}\}$. -/
theorem edgeLengths_twoLengthsEvenExampleK40 :
    edgeLengths twoLengthsEvenExampleK40 =
      Multiset.replicate 14 12 + Multiset.replicate 6 5 :=
  edgeLengths_case1Subgraph (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- Combined specification for Example 3.2: `twoLengthsEvenExampleK40` is a perfect matching of
$K_{40}$ with edge-length multiset $\{5^6, 12^{14}\}$ and explicit edge set matching
$A \cup (B + 10)$. -/
theorem twoLengthsEvenExampleK40_spec :
    twoLengthsEvenExampleK40.IsPerfectMatching ∧
      edgeLengths twoLengthsEvenExampleK40 = Multiset.replicate 14 12 + Multiset.replicate 6 5 ∧
      twoLengthsEvenExampleK40.edgeSet =
        {s(0, 12), s(24, 36), s(5, 17), s(29, 1), s(8, 13), s(20, 25), s(32, 37), s(4, 9),
          s(16, 21), s(28, 33), s(10, 22), s(34, 6), s(18, 30), s(2, 14), s(26, 38), s(15, 27),
          s(39, 11), s(23, 35), s(7, 19), s(31, 3)} :=
  ⟨isPerfectMatching_twoLengthsEvenExampleK40, edgeLengths_twoLengthsEvenExampleK40,
    edgeSet_twoLengthsEvenExampleK40⟩

/-- Explicit Case (2) perfect matching on $K_{42}$ ($n = 21, x = 12, y = 7, a = 13$) realizing
$\{7^{13}, 12^8\}$, with $d = \gcd(12, 42) = 6 \nmid 21$, $\bar{n} = 3$, $q = 1$, and $r = 1$. -/
def twoLengthsEvenExampleK42 : (SimpleGraph.completeGraph (Fin 42)).Subgraph :=
  case2Subgraph (n := 21) (x := 12) (y := 7) (nbar := 3) (h := 3) (q := 1) (r := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Explicit edge set of `twoLengthsEvenExampleK42`, matching
$A \cup (B + 14) \cup (C + 28) \cup D$ in Example 3.3. -/
theorem edgeSet_twoLengthsEvenExampleK42 :
    twoLengthsEvenExampleK42.edgeSet =
      {s(0, 12), s(7, 19), s(24, 31), s(36, 1), s(6, 13), s(18, 25), s(14, 26), s(38, 8),
        s(20, 32), s(21, 33), s(3, 15), s(27, 39), s(28, 35), s(40, 5), s(10, 17), s(22, 29),
        s(34, 41), s(4, 11), s(30, 37), s(2, 9), s(16, 23)} := by
  let S : Finset (Sym2 (Fin 42)) :=
    {s(0, 12), s(7, 19), s(24, 31), s(36, 1), s(6, 13), s(18, 25), s(14, 26), s(38, 8),
      s(20, 32), s(21, 33), s(3, 15), s(27, 39), s(28, 35), s(40, 5), s(10, 17), s(22, 29),
      s(34, 41), s(4, 11), s(30, 37), s(2, 9), s(16, 23)}
  have hfin :
      (Finset.univ : Finset ((Fin 3 × Fin 3 × Fin 2) ⊕ Fin 3)).image
        (fun p ↦ s(
          twoLengthsRectGrid 21 12 7 (2 * 3 + 1) (2 * 3) (by decide)
            (case2Left 3 3 (case2Alloc 3 1 1) p),
          twoLengthsRectGrid 21 12 7 (2 * 3 + 1) (2 * 3) (by decide)
            (case2Right 3 3 (case2Alloc 3 1 1) p))) = S := by
    decide
  have hcoe := congrArg (SetLike.coe : Finset (Sym2 (Fin 42)) → Set (Sym2 (Fin 42))) hfin
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hcoe
  have hcoe_S :
      (S : Set (Sym2 (Fin 42))) =
        {s(0, 12), s(7, 19), s(24, 31), s(36, 1), s(6, 13), s(18, 25), s(14, 26), s(38, 8),
          s(20, 32), s(21, 33), s(3, 15), s(27, 39), s(28, 35), s(40, 5), s(10, 17), s(22, 29),
          s(34, 41), s(4, 11), s(30, 37), s(2, 9), s(16, 23)} := by
    simp only [S, Finset.coe_insert, Finset.coe_singleton]
  rw [twoLengthsEvenExampleK42, case2Subgraph, edgeSet_subgraphOfDisjointPairs]
  exact hcoe.trans hcoe_S

/-- `twoLengthsEvenExampleK42` is a perfect matching of $K_{42}$. -/
theorem isPerfectMatching_twoLengthsEvenExampleK42 :
    twoLengthsEvenExampleK42.IsPerfectMatching :=
  isPerfectMatching_case2Subgraph (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- The circular edge-length multiset of `twoLengthsEvenExampleK42` is $\{7^{13}, 12^8\}$. -/
theorem edgeLengths_twoLengthsEvenExampleK42 :
    edgeLengths twoLengthsEvenExampleK42 =
      Multiset.replicate 8 12 + Multiset.replicate 13 7 :=
  edgeLengths_case2Subgraph (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Combined specification for Example 3.3: `twoLengthsEvenExampleK42` is a perfect matching of
$K_{42}$ with edge-length multiset $\{7^{13}, 12^8\}$ and explicit edge set matching
$A \cup (B + 14) \cup (C + 28) \cup D$. -/
theorem twoLengthsEvenExampleK42_spec :
    twoLengthsEvenExampleK42.IsPerfectMatching ∧
      edgeLengths twoLengthsEvenExampleK42 = Multiset.replicate 8 12 + Multiset.replicate 13 7 ∧
      twoLengthsEvenExampleK42.edgeSet =
        {s(0, 12), s(7, 19), s(24, 31), s(36, 1), s(6, 13), s(18, 25), s(14, 26), s(38, 8),
          s(20, 32), s(21, 33), s(3, 15), s(27, 39), s(28, 35), s(40, 5), s(10, 17), s(22, 29),
          s(34, 41), s(4, 11), s(30, 37), s(2, 9), s(16, 23)} :=
  ⟨isPerfectMatching_twoLengthsEvenExampleK42, edgeLengths_twoLengthsEvenExampleK42,
    edgeSet_twoLengthsEvenExampleK42⟩

end Papers.arxiv_2308_16553
