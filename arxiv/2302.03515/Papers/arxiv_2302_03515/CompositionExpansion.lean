module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. V. Sukumar, "Comment on WKB series of
   all orders", arXiv:2302.03515 (v1), https://arxiv.org/abs/2302.03515. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Order.Interval.Finset.Nat
public import TauCeti.RingTheory.PowerSeries.Log

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Composition Expansion, Index Symmetry, and Generating Series

This module develops the combinatorial composition expansion and formal power-series
generating-function bridge underlying Section 2 (lines 112--128) of C. V. Sukumar,
*Comment on WKB series of all orders*.

## Main declarations

- `compBlockProd`, `compMarkedProd`, `compLastDerivProd`: composition block products with a
  distinguished derivative factor.
- `wkbF_eq_sum_composition`: expansion of any sequence satisfying `F_n = G'_n + ∑ G_m F_{n-m}`
  as a sum of `compLastDerivProd` over `Composition n`.
- `sum_compMarkedProd_eq_sum_compLastDerivProd`, `hasDerivAt_sum_compBlockProd`: index-symmetry
  and differentiation identities for fixed-length composition sums.
- `sum_compBlockProd_length_one`, `sum_compBlockProd_length_two`,
  `sum_compBlockProd_length_three`, `sum_compBlockProd_length_four`,
  `sum_compBlockProd_length_self`, `sum_compLastDerivProd_length_one`,
  `sum_compLastDerivProd_length_two`, `sum_compLastDerivProd_length_three`,
  `sum_compLastDerivProd_length_four`, `sum_compLastDerivProd_length_self`: identification of
  fixed-length composition sums with nested `Finset.Icc` sums.
- `one_sub_mk_mul_mk_eq`, `coeff_pow_mk_of_zero`, `coeff_neg_logOf_one_sub_mk`: generating
  series bridge via `PowerSeries.logOf`.

All declarations are proved under standard Lean axioms.

Source correspondence: `arXiv:2302.03515v1`, Section 2, lines 112--128.
Formalization notes: None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_03515

section Helpers

private theorem sum_Icc_shrink {R : Type*} [AddCommMonoid R] {a b : ℕ} (h : a ≤ b)
    (f : ℕ → R) (hz : ∀ m ∈ Finset.Icc 1 b, a < m → f m = 0) :
    ∑ m ∈ Finset.Icc 1 b, f m = ∑ m ∈ Finset.Icc 1 a, f m := by
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right h) fun m hm hna ↦ hz m hm ?_
  simp only [Finset.mem_Icc] at hm hna
  omega

private theorem fin_prod_cast {R : Type*} [CommMonoid R] {a b : ℕ} (h : a = b)
    (f : Fin a → R) :
    ∏ i : Fin a, f i = ∏ i : Fin b, f (i.cast h.symm) :=
  (Equiv.prod_comp (Fin.castOrderIso h.symm).toEquiv f).symm

private theorem fin_sum_cast {R : Type*} [AddCommMonoid R] {a b : ℕ} (h : a = b)
    (f : Fin a → R) :
    ∑ i : Fin a, f i = ∑ i : Fin b, f (i.cast h.symm) :=
  (Equiv.sum_comp (Fin.castOrderIso h.symm).toEquiv f).symm

end Helpers

section CompositionExpansion

/-- Product of `g` evaluated at each block of a composition `c`. -/
def compBlockProd {R : Type*} [CommSemiring R] (g : ℕ → R) {n : ℕ} (c : Composition n) : R :=
  ∏ i : Fin c.length, g (c.blocksFun i)

/-- Unfolding formula for `compBlockProd`. -/
theorem compBlockProd_eq {R : Type*} [CommSemiring R] (g : ℕ → R) {n : ℕ} (c : Composition n) :
    compBlockProd g c = ∏ i : Fin c.length, g (c.blocksFun i) := (rfl)

@[simp]
theorem compBlockProd_ones_zero {R : Type*} [CommSemiring R] (g : ℕ → R) :
    compBlockProd g (Composition.ones 0) = 1 := by
  simp [compBlockProd_eq]

@[simp]
theorem compBlockProd_single {R : Type*} [CommSemiring R] (g : ℕ → R) {n : ℕ} (hn : 0 < n) :
    compBlockProd g (Composition.single n hn) = g n := by
  rw [compBlockProd_eq, fin_prod_cast (Composition.single_length hn), Fin.prod_univ_one]
  simp [Composition.blocksFun, List.get_eq_getElem]

@[simp]
theorem compBlockProd_cast {R : Type*} [CommSemiring R] (g : ℕ → R) {m n : ℕ}
    (c : Composition m) (hmn : m = n) :
    compBlockProd g (c.cast hmn) = compBlockProd g c := by
  subst hmn; rfl

@[simp]
theorem compBlockProd_append {R : Type*} [CommSemiring R] (g : ℕ → R) {m n : ℕ}
    (c₁ : Composition m) (c₂ : Composition n) :
    compBlockProd g (c₁.append c₂) = compBlockProd g c₁ * compBlockProd g c₂ := by
  simp only [compBlockProd_eq]
  have hlen : (c₁.append c₂).length = c₁.length + c₂.length := by
    simp [Composition.length, Composition.append]
  rw [fin_prod_cast hlen, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Composition.blocksFun, List.get_eq_getElem, Fin.val_cast, Fin.val_castAdd,
      Composition.append_blocks]
    rw [List.getElem_append_left (by simp [Composition.length])]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Composition.blocksFun, List.get_eq_getElem, Fin.val_cast, Fin.val_natAdd,
      Composition.append_blocks]
    rw [List.getElem_append_right (by simp [Composition.length])]
    simp [Composition.length]

/-- Product of `g` on all blocks of `c` except index `a`, where `g'` is evaluated. -/
def compMarkedProd {R : Type*} [CommSemiring R] (g g' : ℕ → R) {n : ℕ}
    (c : Composition n) (a : Fin c.length) : R :=
  ∏ i : Fin c.length, if i = a then g' (c.blocksFun i) else g (c.blocksFun i)

/-- Unfolding formula for `compMarkedProd`. -/
theorem compMarkedProd_eq {R : Type*} [CommSemiring R] (g g' : ℕ → R) {n : ℕ}
    (c : Composition n) (a : Fin c.length) :
    compMarkedProd g g' c a =
      ∏ i : Fin c.length, if i = a then g' (c.blocksFun i) else g (c.blocksFun i) := (rfl)

/-- `compMarkedProd` expressed via natural-number index equality. -/
theorem compMarkedProd_eq_nat {R : Type*} [CommSemiring R] (g g' : ℕ → R) {n : ℕ}
    (c : Composition n) (a : Fin c.length) :
    compMarkedProd g g' c a =
      ∏ i : Fin c.length,
        if (i : ℕ) = (a : ℕ) then g' (c.blocksFun i) else g (c.blocksFun i) := by
  rw [compMarkedProd_eq]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [Fin.ext_iff]

/-- Product with `g'` on the last block of `c` (and `0` for the empty composition). -/
def compLastDerivProd {R : Type*} [CommSemiring R] (g g' : ℕ → R) {n : ℕ}
    (c : Composition n) : R :=
  if h : 0 < c.length then
    compMarkedProd g g' c ⟨c.length - 1, Nat.sub_lt h zero_lt_one⟩
  else 0

/-- Unfolding formula for `compLastDerivProd` when `c` has positive length. -/
theorem compLastDerivProd_of_pos {R : Type*} [CommSemiring R] (g g' : ℕ → R) {n : ℕ}
    {c : Composition n} (h : 0 < c.length) :
    compLastDerivProd g g' c =
      compMarkedProd g g' c ⟨c.length - 1, Nat.sub_lt h zero_lt_one⟩ :=
  dite_eq_left h

/-- `compLastDerivProd` expressed using natural-number index equality on `c.length = r`. -/
theorem compLastDerivProd_eq_of_length {R : Type*} [CommSemiring R] (g g' : ℕ → R) {n r : ℕ}
    {c : Composition n} (hc : c.length = r) (hr : 1 ≤ r) :
    compLastDerivProd g g' c =
      ∏ i : Fin c.length,
        if (i : ℕ) = r - 1 then g' (c.blocksFun i) else g (c.blocksFun i) := by
  have hpos : 0 < c.length := hc.symm ▸ hr
  rw [compLastDerivProd_of_pos g g' hpos, compMarkedProd_eq_nat]
  simp [hc]

@[simp]
theorem compLastDerivProd_ones_zero {R : Type*} [CommSemiring R] (g g' : ℕ → R) :
    compLastDerivProd g g' (Composition.ones 0) = 0 := by
  simp [compLastDerivProd]

@[simp]
theorem compLastDerivProd_single {R : Type*} [CommSemiring R] (g g' : ℕ → R) {n : ℕ}
    (hn : 0 < n) :
    compLastDerivProd g g' (Composition.single n hn) = g' n := by
  rw [compLastDerivProd_of_pos _ _ (by simp), compMarkedProd_eq,
    fin_prod_cast (Composition.single_length hn), Fin.prod_univ_one]
  simp [Composition.blocksFun, List.get_eq_getElem]

@[simp]
theorem compLastDerivProd_cast {R : Type*} [CommSemiring R] (g g' : ℕ → R) {m n : ℕ}
    (c : Composition m) (hmn : m = n) :
    compLastDerivProd g g' (c.cast hmn) = compLastDerivProd g g' c := by
  subst hmn; rfl

@[simp]
theorem compLastDerivProd_append_of_pos {R : Type*} [CommSemiring R] (g g' : ℕ → R) {m n : ℕ}
    (c₁ : Composition m) {c₂ : Composition n} (hc₂ : 0 < c₂.length) :
    compLastDerivProd g g' (c₁.append c₂) =
      compBlockProd g c₁ * compLastDerivProd g g' c₂ := by
  have hlen : (c₁.append c₂).length = c₁.length + c₂.length := by
    simp [Composition.length, Composition.append]
  have hpos : 0 < (c₁.append c₂).length := by omega
  rw [compLastDerivProd_of_pos _ _ hpos, compMarkedProd_eq_nat,
    compBlockProd_eq, compLastDerivProd_of_pos _ _ hc₂, compMarkedProd_eq_nat]
  rw [fin_prod_cast hlen, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hne : (Fin.cast hlen.symm (Fin.castAdd c₂.length i) : ℕ) ≠ (c₁.append c₂).length - 1 := by
      simp only [Fin.val_cast, Fin.val_castAdd]
      omega
    rw [ite_eq_right hne]
    simp only [Composition.blocksFun, List.get_eq_getElem, Fin.val_cast, Fin.val_castAdd,
      Composition.append_blocks]
    rw [List.getElem_append_left (by simp [Composition.length])]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have heq :
        ((Fin.cast hlen.symm (Fin.natAdd c₁.length j) : ℕ) = (c₁.append c₂).length - 1) ↔
        ((j : ℕ) = c₂.length - 1) := by
      simp only [Fin.val_cast, Fin.val_natAdd]
      omega
    have hget :
        (c₁.append c₂).blocksFun (Fin.cast hlen.symm (Fin.natAdd c₁.length j)) =
          c₂.blocksFun j := by
      simp only [Composition.blocksFun, List.get_eq_getElem, Fin.val_cast, Fin.val_natAdd,
        Composition.append_blocks]
      rw [List.getElem_append_right (by simp [Composition.length])]
      simp [Composition.length]
    simp only [heq, hget]

/-- `compLastDerivProd` after prepending a single block `(Composition.single m hm).append c`. -/
theorem compLastDerivProd_single_append {R : Type*} [CommSemiring R] (g g' : ℕ → R) {m n : ℕ}
    (hm : 0 < m) {c : Composition n} (hc : 0 < c.length) :
    compLastDerivProd g g' ((Composition.single m hm).append c) =
      g m * compLastDerivProd g g' c := by
  rw [compLastDerivProd_append_of_pos _ _ _ hc, compBlockProd_single]

@[simp]
theorem compLastDerivProd_append_single {R : Type*} [CommSemiring R] (g g' : ℕ → R) {m k : ℕ}
    (c : Composition m) (hk : 0 < k) :
    compLastDerivProd g g' (c.append (Composition.single k hk)) =
      compBlockProd g c * g' k := by
  rw [compLastDerivProd_append_of_pos _ _ _ (by simp), compLastDerivProd_single]

private theorem sum_comp_length_one {R : Type*} [CommSemiring R]
    (Φ : ∀ {k : ℕ}, Composition k → R) {n : ℕ} (hn : 0 < n) :
    ∑ c : Composition n with c.length = 1, Φ c = Φ (Composition.single n hn) := by
  have hfilt : (Finset.univ.filter (fun c : Composition n ↦ c.length = 1)) =
      {Composition.single n hn} := by
    ext c; simp [Composition.eq_single_iff_length hn]
  rw [hfilt, Finset.sum_singleton]

private theorem sum_comp_length_eq_zero_of_lt {R : Type*} [CommSemiring R]
    (Φ : ∀ {k : ℕ}, Composition k → R) {n r : ℕ} (h : n < r) :
    ∑ c : Composition n with c.length = r, Φ c = 0 := by
  have hfilt : (Finset.univ.filter (fun c : Composition n ↦ c.length = r)) = ∅ := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := c.length_le; omega
  rw [hfilt, Finset.sum_empty]

private theorem sum_comp_length_succ {R : Type*} [CommSemiring R]
    (Φ : ∀ {k : ℕ}, Composition k → R) (g : ℕ → R)
    (hΦ : ∀ {k m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m ≤ k) (c' : Composition (k - m)),
      0 < c'.length →
      Φ (((Composition.single m hm₁).append c').cast (Nat.add_sub_cancel' hm₂)) = g m * Φ c')
    {n r : ℕ} (hr : 1 ≤ r) :
    ∑ c : Composition n with c.length = r + 1, Φ c =
      ∑ m ∈ Finset.Icc 1 (n - 1), g m *
        ∑ c' : Composition (n - m) with c'.length = r, Φ c' := by
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sigma (Finset.Icc 1 (n - 1))
    (fun m ↦ Finset.univ.filter (fun c' : Composition (n - m) ↦ c'.length = r))
    (fun p ↦ g p.1 * Φ p.2)]
  symm
  refine Finset.sum_bij
    (fun p hp ↦ ((Composition.single p.1 (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1).append
      p.2).cast (Nat.add_sub_cancel'
        (le_trans (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).2 (Nat.sub_le n 1))))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp ⊢
    simp [Composition.length, Composition.append, hp.2]
  · intro p₁ _ p₂ _ heq
    have hblocks := congrArg Composition.blocks heq
    simp only [Composition.cast_blocks, Composition.append_blocks, Composition.single_blocks,
      List.cons_append, List.nil_append, List.cons.injEq] at hblocks
    rcases p₁ with ⟨m₁, c₁⟩
    rcases p₂ with ⟨m₂, c₂⟩
    dsimp only at hblocks
    rcases hblocks with ⟨hm, hc⟩
    subst hm
    have hc' : c₁ = c₂ := Composition.ext hc
    subst hc'
    rfl
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    cases hbl : c.blocks with
    | nil =>
      have : c.length = 0 := by simp [Composition.length, hbl]
      omega
    | cons m t =>
      have htlen : t.length = r := by
        have := congrArg List.length hbl
        simp only [Composition.blocks_length, List.length_cons] at this
        omega
      have htpos : ∀ {x}, x ∈ t → 0 < x := fun hx ↦ c.blocks_pos (by rw [hbl]; simp [hx])
      have htsum_pos : 0 < t.sum := by
        cases t with
        | nil => simp at htlen; omega
        | cons b bs =>
          have hb : 0 < b := htpos List.mem_cons_self
          simp only [List.sum_cons]
          omega
      have hsum : m + t.sum = n := by
        have := c.blocks_sum; rw [hbl, List.sum_cons] at this; exact this
      have hmpos : 0 < m := c.blocks_pos (by rw [hbl]; simp)
      have hm_le : m ≤ n - 1 := by omega
      let c' : Composition (n - m) := ⟨t, htpos, by omega⟩
      have hc' : c' ∈ Finset.univ.filter (fun c' : Composition (n - m) ↦ c'.length = r) := by
        simpa [c', Composition.length] using htlen
      refine ⟨⟨m, c'⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hmpos, hm_le⟩, hc'⟩, ?_⟩
      ext1; simp [c', hbl]
  · intro p hp
    have hm := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1
    have hc' : p.2.length = r := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
    have hpos : 0 < p.2.length := by omega
    exact (hΦ hm.1 (le_trans hm.2 (Nat.sub_le n 1)) p.2 hpos).symm

/-- Expansion of `f n` as a sum of `compLastDerivProd g g' c` over `c : Composition n`. -/
theorem wkbF_eq_sum_composition {R : Type*} [CommSemiring R] (f g g' : ℕ → R) {n : ℕ}
    (hn : 1 ≤ n)
    (hrec : ∀ k ∈ Finset.Icc 1 n,
      f k = g' k + ∑ m ∈ Finset.Icc 1 (k - 1), g m * f (k - m)) :
    f n = ∑ r ∈ Finset.Icc 1 n,
      ∑ c : Composition n with c.length = r, compLastDerivProd g g' c := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hrec_n := hrec n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
    have hr1 : ∑ r ∈ Finset.Icc 1 n,
        ∑ c : Composition n with c.length = r, compLastDerivProd g g' c =
        g' n + ∑ r ∈ Finset.Icc 1 (n - 1),
          ∑ c : Composition n with c.length = r + 1, compLastDerivProd g g' c := by
      have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext r; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert (by simp), sum_comp_length_one _ hn, compLastDerivProd_single]
      congr 1
      refine Finset.sum_bij (fun r _ ↦ r - 1) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
      · intro r₁ hr₁ r₂ hr₂ h; simp only [Finset.mem_Icc] at hr₁ hr₂; omega
      · intro r' hr'; simp only [Finset.mem_Icc] at hr'
        exact ⟨r' + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; simp only [Finset.mem_Icc] at hr; rw [show r - 1 + 1 = r by omega]
    rw [hr1, hrec_n]
    congr 1
    have hstep : ∀ r ∈ Finset.Icc 1 (n - 1),
        ∑ c : Composition n with c.length = r + 1, compLastDerivProd g g' c =
          ∑ m ∈ Finset.Icc 1 (n - 1), g m *
            ∑ c' : Composition (n - m) with c'.length = r, compLastDerivProd g g' c' := by
      intro r hr
      refine sum_comp_length_succ (compLastDerivProd g g') g ?_ (Finset.mem_Icc.mp hr).1
      intro k m hm₁ hm₂ c' hc'
      rw [compLastDerivProd_cast, compLastDerivProd_single_append _ _ hm₁ hc']
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [← Finset.mul_sum]
    congr 1
    have hrec_sub : ∀ k ∈ Finset.Icc 1 (n - m),
        f k = g' k + ∑ j ∈ Finset.Icc 1 (k - 1), g j * f (k - j) :=
      fun k hk ↦ hrec k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        le_trans (Finset.mem_Icc.mp hk).2 (Nat.sub_le n m)⟩)
    rw [ih (n - m) (by omega) (by omega) hrec_sub]
    symm
    refine sum_Icc_shrink (by omega : n - m ≤ n - 1) _ fun r hr hgt ↦ ?_
    exact sum_comp_length_eq_zero_of_lt _ hgt

end CompositionExpansion

section IndexSymmetry

private def swapBlocks {n r : ℕ} (c : Composition n) (hc : c.length = r) (a b : Fin r) :
    Composition n where
  blocks := List.ofFn fun i : Fin r ↦ c.blocksFun ((Equiv.swap a b i).cast hc.symm)
  blocks_pos {x} hx := by
    rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩; exact c.one_le_blocksFun _
  blocks_sum := by
    rw [List.sum_ofFn]
    have h1 := Equiv.sum_comp (Equiv.swap a b) (fun j : Fin r ↦ c.blocksFun (j.cast hc.symm))
    have h2 := Equiv.sum_comp (Fin.castOrderIso hc.symm).toEquiv c.blocksFun
    change ∑ i : Fin r, c.blocksFun (Fin.cast hc.symm (Equiv.swap a b i)) = n
    rw [h1]; exact h2.trans c.sum_blocksFun

private theorem swapBlocks_length {n r : ℕ} (c : Composition n) (hc : c.length = r)
    (a b : Fin r) : (swapBlocks c hc a b).length = r := by
  simp [Composition.length, swapBlocks]

private theorem swapBlocks_blocksFun {n r : ℕ} (c : Composition n) (hc : c.length = r)
    (a b : Fin r) (i : Fin (swapBlocks c hc a b).length) :
    (swapBlocks c hc a b).blocksFun i =
      c.blocksFun ((Equiv.swap a b (i.cast (swapBlocks_length c hc a b))).cast hc.symm) := by
  simp only [Composition.blocksFun, List.get_eq_getElem, Fin.val_cast]
  simp [swapBlocks]
  rfl

private theorem swapBlocks_involutive {n r : ℕ} (c : Composition n) (hc : c.length = r)
    (a b : Fin r) :
    swapBlocks (swapBlocks c hc a b) (swapBlocks_length c hc a b) a b = c := by
  ext1
  have hlen : (swapBlocks c hc a b).length = r := swapBlocks_length c hc a b
  have hfn :
      (List.ofFn fun i : Fin r ↦
        (swapBlocks c hc a b).blocksFun ((Equiv.swap a b i).cast hlen.symm)) =
      List.ofFn (fun i : Fin r ↦ c.blocksFun (i.cast hc.symm)) := by
    congr 1; ext i; rw [swapBlocks_blocksFun]; simp
  change List.ofFn (fun i : Fin r ↦
    (swapBlocks c hc a b).blocksFun ((Equiv.swap a b i).cast hlen.symm)) = c.blocks
  rw [hfn, ← c.ofFn_blocksFun]
  subst hc; rfl

/-- Index symmetry of marked composition products: summing the product with `g'` at slot `a`
over compositions of length `r` equals summing `compLastDerivProd`. -/
theorem sum_compMarkedProd_eq_sum_compLastDerivProd {R : Type*} [CommSemiring R]
    (g g' : ℕ → R) {n r : ℕ} (hr : 1 ≤ r) (a : Fin r) :
    ∑ c : Composition n with c.length = r,
        (∏ i : Fin c.length,
          if (i : ℕ) = (a : ℕ) then g' (c.blocksFun i) else g (c.blocksFun i)) =
      ∑ c : Composition n with c.length = r, compLastDerivProd g g' c := by
  let b : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
  refine Finset.sum_bij'
    (fun c hc ↦ swapBlocks c (Finset.mem_filter.mp hc).2 a b)
    (fun c hc ↦ swapBlocks c (Finset.mem_filter.mp hc).2 a b)
    (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, swapBlocks_length c _ a b⟩)
    (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, swapBlocks_length c _ a b⟩)
    (fun c hc ↦ swapBlocks_involutive c (Finset.mem_filter.mp hc).2 a b)
    (fun c hc ↦ swapBlocks_involutive c (Finset.mem_filter.mp hc).2 a b) ?_
  intro c hc
  have hlen : c.length = r := (Finset.mem_filter.mp hc).2
  have hswap_len : (swapBlocks c hlen a b).length = r := swapBlocks_length c hlen a b
  rw [compLastDerivProd_eq_of_length _ _ hswap_len hr, fin_prod_cast hlen, fin_prod_cast hswap_len]
  symm
  refine (Equiv.prod_comp (Equiv.swap a b) (fun j : Fin r ↦
    if (j : ℕ) = r - 1 then
      g' ((swapBlocks c hlen a b).blocksFun (j.cast hswap_len.symm))
    else
      g ((swapBlocks c hlen a b).blocksFun (j.cast hswap_len.symm)))).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have heq : ((Equiv.swap a b i : ℕ) = r - 1) ↔ ((i : ℕ) = (a : ℕ)) := by
    have h1 : (Equiv.swap a b i : ℕ) = r - 1 ↔ Equiv.swap a b i = b := by simp [b, Fin.ext_iff]
    have h2 : (i : ℕ) = (a : ℕ) ↔ i = a := Fin.ext_iff.symm
    rw [h1, h2, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  have hget :
      (swapBlocks c hlen a b).blocksFun ((Equiv.swap a b i).cast hswap_len.symm) =
        c.blocksFun (i.cast hlen.symm) := by
    rw [swapBlocks_blocksFun]
    simp
  simp only [heq, hget, Fin.val_cast]

/-- Derivative of the sum of `compBlockProd (G · y) c` over compositions of length `r`. -/
theorem hasDerivAt_sum_compBlockProd {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (G G' : ℕ → 𝕜 → 𝕜) {n r : ℕ} (hr : 1 ≤ r) {x : 𝕜}
    (hderiv : ∀ k ∈ Finset.Icc 1 n, HasDerivAt (G k) (G' k x) x) :
    HasDerivAt
      (fun y ↦ ∑ c : Composition n with c.length = r, compBlockProd (fun k ↦ G k y) c)
      ((r : 𝕜) * ∑ c : Composition n with c.length = r,
        compLastDerivProd (fun k ↦ G k x) (fun k ↦ G' k x) c)
      x := by
  have hprod : ∀ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = r),
      HasDerivAt (fun y ↦ compBlockProd (fun k ↦ G k y) c)
        (∑ i : Fin c.length, ∏ j : Fin c.length,
          if (j : ℕ) = (i : ℕ) then G' (c.blocksFun j) x else G (c.blocksFun j) x) x := by
    intro c _
    simp_rw [compBlockProd_eq]
    have hd := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin c.length)))
      fun i _ ↦ hderiv (c.blocksFun i)
        (Finset.mem_Icc.mpr ⟨c.one_le_blocksFun i, c.blocksFun_le i⟩)
    convert hd using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul :
        (∏ j : Fin c.length,
          if (j : ℕ) = (i : ℕ) then G' (c.blocksFun j) x else G (c.blocksFun j) x) =
        G' (c.blocksFun i) x * ∏ j ∈ Finset.univ.erase i, G (c.blocksFun j) x := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ite_eq_left rfl]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      rw [ite_eq_right hne]
    rw [hmul, smul_eq_mul, mul_comm]
  convert HasDerivAt.fun_sum hprod using 1
  have hre : ∀ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = r),
      (∑ i : Fin c.length, ∏ j : Fin c.length,
        if (j : ℕ) = (i : ℕ) then G' (c.blocksFun j) x else G (c.blocksFun j) x) =
      ∑ a : Fin r, ∏ j : Fin c.length,
        if (j : ℕ) = (a : ℕ) then G' (c.blocksFun j) x else G (c.blocksFun j) x := by
    intro c hc
    have hlen : c.length = r := (Finset.mem_filter.mp hc).2
    rw [fin_sum_cast hlen]
    simp
  rw [Finset.sum_congr rfl hre, Finset.sum_comm]
  have hconst : ∑ a : Fin r, ∑ c : Composition n with c.length = r,
      (∏ j : Fin c.length,
        if (j : ℕ) = (a : ℕ) then G' (c.blocksFun j) x else G (c.blocksFun j) x) =
      ∑ _ : Fin r, ∑ c : Composition n with c.length = r,
        compLastDerivProd (fun k ↦ G k x) (fun k ↦ G' k x) c :=
    Finset.sum_congr rfl fun a _ ↦
      sum_compMarkedProd_eq_sum_compLastDerivProd (fun k ↦ G k x) (fun k ↦ G' k x) hr a
  rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

end IndexSymmetry

section CompositionNested

/-- Length-`1` composition sum of `compBlockProd`. -/
theorem sum_compBlockProd_length_one {R : Type*} [CommSemiring R] (g : ℕ → R)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ c : Composition n with c.length = 1, compBlockProd g c = g n := by
  rw [sum_comp_length_one _ hn, compBlockProd_single]

/-- Length-`2` composition sum of `compBlockProd` as a `Finset.Icc` sum. -/
theorem sum_compBlockProd_length_two {R : Type*} [CommSemiring R] (g : ℕ → R) (n : ℕ) :
    ∑ c : Composition n with c.length = 2, compBlockProd g c =
      ∑ m ∈ Finset.Icc 1 (n - 1), g m * g (n - m) := by
  rw [sum_comp_length_succ (compBlockProd g) g (fun hm₁ hm₂ c' _ ↦ by
    rw [compBlockProd_cast, compBlockProd_append, compBlockProd_single]) le_rfl]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [sum_compBlockProd_length_one g (by omega)]

/-- Length-`3` composition sum of `compBlockProd` as a nested `Finset.Icc` sum. -/
theorem sum_compBlockProd_length_three {R : Type*} [CommSemiring R] (g : ℕ → R) (n : ℕ) :
    ∑ c : Composition n with c.length = 3, compBlockProd g c =
      ∑ m ∈ Finset.Icc 1 (n - 2), ∑ j ∈ Finset.Icc 1 (n - m - 1),
        g m * g j * g (n - m - j) := by
  rw [sum_comp_length_succ (compBlockProd g) g (fun hm₁ hm₂ c' _ ↦ by
    rw [compBlockProd_cast, compBlockProd_append, compBlockProd_single]) (by decide)]
  simp_rw [sum_compBlockProd_length_two g, Finset.mul_sum, ← mul_assoc]
  refine sum_Icc_shrink (by omega : n - 2 ≤ n - 1) _ fun m hm hgt ↦ ?_
  rw [Finset.mem_Icc] at hm
  have h0 : Finset.Icc 1 (n - m - 1) = ∅ := by
    ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  simp [h0]

/-- Length-`4` composition sum of `compBlockProd` as a nested `Finset.Icc` sum. -/
theorem sum_compBlockProd_length_four {R : Type*} [CommSemiring R] (g : ℕ → R) (n : ℕ) :
    ∑ c : Composition n with c.length = 4, compBlockProd g c =
      ∑ m ∈ Finset.Icc 1 (n - 3), ∑ j ∈ Finset.Icc 1 (n - m - 1),
        ∑ k ∈ Finset.Icc 1 (n - m - j - 1), g m * g j * g k * g (n - m - j - k) := by
  rw [sum_comp_length_succ (compBlockProd g) g (fun hm₁ hm₂ c' _ ↦ by
    rw [compBlockProd_cast, compBlockProd_append, compBlockProd_single]) (by decide)]
  simp_rw [sum_compBlockProd_length_three g, Finset.mul_sum, ← mul_assoc]
  rw [sum_Icc_shrink (by omega : n - 3 ≤ n - 1) _ fun m hm hgt ↦ ?_]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    symm
    refine sum_Icc_shrink (by omega : n - m - 2 ≤ n - m - 1) _ fun j hj hjgt ↦ ?_
    rw [Finset.mem_Icc] at hj
    have h0 : Finset.Icc 1 (n - m - j - 1) = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp [h0]
  · rw [Finset.mem_Icc] at hm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have h0 : Finset.Icc 1 (n - m - j - 1) = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp [h0]

/-- Length-`n` composition sum of `compBlockProd` equals `(g 1) ^ n`. -/
theorem sum_compBlockProd_length_self {R : Type*} [CommSemiring R] (g : ℕ → R) (n : ℕ) :
    ∑ c : Composition n with c.length = n, compBlockProd g c = g 1 ^ n := by
  have hfilt : (Finset.univ.filter (fun c : Composition n ↦ c.length = n)) =
      {Composition.ones n} := by
    ext c; simp [Composition.eq_ones_iff_length]
  rw [hfilt, Finset.sum_singleton, compBlockProd_eq, fin_prod_cast (Composition.ones_length n)]
  simp

/-- Length-`1` composition sum of `compLastDerivProd`. -/
theorem sum_compLastDerivProd_length_one {R : Type*} [CommSemiring R] (g g' : ℕ → R)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ c : Composition n with c.length = 1, compLastDerivProd g g' c = g' n := by
  rw [sum_comp_length_one _ hn, compLastDerivProd_single]

/-- Length-`2` composition sum of `compLastDerivProd` as a `Finset.Icc` sum. -/
theorem sum_compLastDerivProd_length_two {R : Type*} [CommSemiring R] (g g' : ℕ → R) (n : ℕ) :
    ∑ c : Composition n with c.length = 2, compLastDerivProd g g' c =
      ∑ m ∈ Finset.Icc 1 (n - 1), g m * g' (n - m) := by
  rw [sum_comp_length_succ (compLastDerivProd g g') g (fun hm₁ hm₂ c' hc' ↦ by
    rw [compLastDerivProd_cast, compLastDerivProd_single_append _ _ hm₁ hc']) le_rfl]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [sum_compLastDerivProd_length_one g g' (by omega)]

/-- Length-`3` composition sum of `compLastDerivProd` as a nested `Finset.Icc` sum. -/
theorem sum_compLastDerivProd_length_three {R : Type*} [CommSemiring R] (g g' : ℕ → R) (n : ℕ) :
    ∑ c : Composition n with c.length = 3, compLastDerivProd g g' c =
      ∑ m ∈ Finset.Icc 1 (n - 2), ∑ j ∈ Finset.Icc 1 (n - m - 1),
        g m * g j * g' (n - m - j) := by
  rw [sum_comp_length_succ (compLastDerivProd g g') g (fun hm₁ hm₂ c' hc' ↦ by
    rw [compLastDerivProd_cast, compLastDerivProd_single_append _ _ hm₁ hc']) (by decide)]
  simp_rw [sum_compLastDerivProd_length_two g g', Finset.mul_sum, ← mul_assoc]
  refine sum_Icc_shrink (by omega : n - 2 ≤ n - 1) _ fun m hm hgt ↦ ?_
  rw [Finset.mem_Icc] at hm
  have h0 : Finset.Icc 1 (n - m - 1) = ∅ := by
    ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  simp [h0]

/-- Length-`4` composition sum of `compLastDerivProd` as a nested `Finset.Icc` sum. -/
theorem sum_compLastDerivProd_length_four {R : Type*} [CommSemiring R] (g g' : ℕ → R) (n : ℕ) :
    ∑ c : Composition n with c.length = 4, compLastDerivProd g g' c =
      ∑ m ∈ Finset.Icc 1 (n - 3), ∑ j ∈ Finset.Icc 1 (n - m - 1),
        ∑ k ∈ Finset.Icc 1 (n - m - j - 1), g m * g j * g k * g' (n - m - j - k) := by
  rw [sum_comp_length_succ (compLastDerivProd g g') g (fun hm₁ hm₂ c' hc' ↦ by
    rw [compLastDerivProd_cast, compLastDerivProd_single_append _ _ hm₁ hc']) (by decide)]
  simp_rw [sum_compLastDerivProd_length_three g g', Finset.mul_sum, ← mul_assoc]
  rw [sum_Icc_shrink (by omega : n - 3 ≤ n - 1) _ fun m hm hgt ↦ ?_]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    symm
    refine sum_Icc_shrink (by omega : n - m - 2 ≤ n - m - 1) _ fun j hj hjgt ↦ ?_
    rw [Finset.mem_Icc] at hj
    have h0 : Finset.Icc 1 (n - m - j - 1) = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp [h0]
  · rw [Finset.mem_Icc] at hm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have h0 : Finset.Icc 1 (n - m - j - 1) = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp [h0]

/-- Length-`n` composition sum of `compLastDerivProd` equals `g 1 ^ (n - 1) * g' 1`. -/
theorem sum_compLastDerivProd_length_self {R : Type*} [CommSemiring R] (g g' : ℕ → R)
    {n : ℕ} (hn : 1 ≤ n) :
    ∑ c : Composition n with c.length = n, compLastDerivProd g g' c = g 1 ^ (n - 1) * g' 1 := by
  have hfilt : (Finset.univ.filter (fun c : Composition n ↦ c.length = n)) =
      {Composition.ones n} := by
    ext c; simp [Composition.eq_ones_iff_length]
  rw [hfilt, Finset.sum_singleton,
    compLastDerivProd_eq_of_length _ _ (Composition.ones_length n) hn,
    fin_prod_cast (Composition.ones_length n)]
  have hprod :
      (∏ i : Fin n,
        if ((i.cast (Composition.ones_length n).symm : Fin (Composition.ones n).length) : ℕ) =
          n - 1 then
          g' ((Composition.ones n).blocksFun (i.cast (Composition.ones_length n).symm))
        else
          g ((Composition.ones n).blocksFun (i.cast (Composition.ones_length n).symm))) =
      ∏ i : Fin n, if (i : ℕ) = n - 1 then g' 1 else g 1 := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  rw [hprod]
  cases n with
  | zero => omega
  | succ m =>
    rw [Fin.prod_univ_castSucc]
    simp only [Nat.add_sub_cancel, Fin.val_castSucc, Fin.val_last, ↓reduceIte]
    rw [Finset.prod_congr rfl fun i _ ↦ ite_eq_right (Nat.ne_of_lt i.isLt),
      Finset.prod_const, Finset.card_fin]

end CompositionNested

section PowerSeriesBridge

/-- Formal power series identity encoding the WKB recurrence. -/
theorem one_sub_mk_mul_mk_eq {R : Type*} [CommRing R] {gSeq fSeq g'Seq : ℕ → R}
    (hg0 : gSeq 0 = 0) (hf0 : fSeq 0 = 0)
    (hrec : ∀ n, 1 ≤ n →
      fSeq n = g'Seq n + ∑ m ∈ Finset.Icc 1 (n - 1), gSeq m * fSeq (n - m)) :
    (1 - PowerSeries.mk gSeq) * PowerSeries.mk fSeq =
      PowerSeries.mk (fun n ↦ if n = 0 then 0 else g'Seq n) := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_mul]
  simp_rw [PowerSeries.coeff_mk]
  cases n with
  | zero => simp [hf0, hg0]
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ gSeq i * fSeq j) (k + 1),
      Finset.sum_range_succ]
    have hzero : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hzero, Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, hf0, mul_zero, add_zero, hg0, zero_mul, zero_add]
    rw [hrec (k + 1) (Nat.succ_pos k), Nat.add_sub_cancel]
    ring

/-- Coefficient of `(PowerSeries.mk gSeq) ^ r` when `gSeq 0 = 0` and `1 ≤ r`. -/
theorem coeff_pow_mk_of_zero {R : Type*} [CommSemiring R] {gSeq : ℕ → R} (hg0 : gSeq 0 = 0)
    {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.mk gSeq ^ r) =
      ∑ c : Composition n with c.length = r, compBlockProd gSeq c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  clear hr
  induction k generalizing n with
  | zero =>
    rw [zero_add]
    cases n with
    | zero =>
      simp only [pow_one, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_mk,
        hg0]
      exact (sum_comp_length_eq_zero_of_lt _ Nat.zero_lt_one).symm
    | succ m =>
      simp only [pow_one, PowerSeries.coeff_mk]
      rw [sum_compBlockProd_length_one _ (Nat.succ_pos m)]
  | succ k ih =>
    rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (PowerSeries.mk gSeq) *
        PowerSeries.coeff j (PowerSeries.mk gSeq ^ (k + 1))) n]
    simp_rw [PowerSeries.coeff_mk, ih]
    cases n with
    | zero =>
      simpa [hg0] using
        (sum_comp_length_eq_zero_of_lt (compBlockProd gSeq) (by omega : 0 < k + 1 + 1)).symm
    | succ m =>
      have hrng : Finset.range (m + 1).succ = insert (m + 1) (insert 0 (Finset.Icc 1 m)) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrng, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [Nat.sub_zero, hg0, zero_mul, zero_add]
      have hself :
          ∑ c : Composition (m + 1 - (m + 1)) with c.length = k + 1, compBlockProd gSeq c = 0 := by
        rw [Nat.sub_self]
        exact sum_comp_length_eq_zero_of_lt _ (Nat.succ_pos k)
      rw [hself, mul_zero, zero_add]
      symm
      rw [sum_comp_length_succ (compBlockProd gSeq) gSeq (fun hm₁ hm₂ c' _ ↦ by
        rw [compBlockProd_cast, compBlockProd_append, compBlockProd_single]) (Nat.succ_pos k),
        Nat.add_sub_cancel]

/-- Formal logarithm identity connecting `-logOf (1 - mk gSeq)` to `compBlockProd`. -/
theorem coeff_neg_logOf_one_sub_mk {R : Type*} [CommRing R] [Algebra ℚ R]
    {gSeq : ℕ → R} (hg0 : gSeq 0 = 0) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (-PowerSeries.logOf (1 - PowerSeries.mk gSeq)) =
      ∑ r ∈ Finset.Icc 1 n, (algebraMap ℚ R (r : ℚ)⁻¹) *
        ∑ c : Composition n with c.length = r, compBlockProd gSeq c := by
  let G : PowerSeries R := PowerSeries.mk gSeq
  have hG0 : PowerSeries.constantCoeff G = 0 := by simp [G, hg0]
  have hnegG0 : PowerSeries.constantCoeff (-G) = 0 := by simp [hG0]
  have hsub : (1 - G) - 1 = -G := by ring
  rw [PowerSeries.logOf_eq, hsub, map_neg, PowerSeries.coeff_subst_eq_sum_range _ hnegG0]
  have hrng : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrng, Finset.sum_insert (by simp), PowerSeries.coeff_log,
    ite_eq_left rfl, zero_smul, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hrne : r ≠ 0 := by omega
  rw [PowerSeries.coeff_log, ite_eq_right hrne,
    Algebra.smul_def, Algebra.algebraMap_self_apply]
  rw [show (-G) ^ r = PowerSeries.C ((-1 : R) ^ r) * G ^ r by
    rw [neg_eq_neg_one_mul, mul_pow, show (-1 : PowerSeries R) ^ r = PowerSeries.C ((-1 : R) ^ r)
      by simp]]
  rw [PowerSeries.coeff_C_mul]
  have hm1 : (-1 : R) ^ r = algebraMap ℚ R ((-1 : ℚ) ^ r) := by simp
  rw [hm1, ← mul_assoc, ← map_mul, ← neg_mul, ← map_neg, coeff_pow_mk_of_zero hg0 hr1 n]
  congr 2
  have hpow : (-1 : ℚ) ^ (r + 1) * (-1 : ℚ) ^ r = -1 := by
    rw [← pow_add, show r + 1 + r = 2 * r + 1 by omega, pow_add, pow_mul]
    norm_num
  rw [div_mul_eq_mul_div, hpow]
  ring

end PowerSeriesBridge

end Papers.arxiv_2302_03515

end
end
