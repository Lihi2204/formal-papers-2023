module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yalçın Can Kılıç, "A New Series for
   Rogers-Ramanujan-Gordon Identities when k = 3", arXiv:2312.15677,
   https://arxiv.org/abs/2312.15677. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15677.BaseAndMoves

/-!
# Formal Generating Series, $q$-Pochhammer Inverses, and Pair–Singleton Counting

This module establishes the generating-series and enumerative bridge connecting valid
pair–singleton configurations to Kılıç's bivariate series for $k = 3$:

1. **Monotone tuples and $(q^d; q^d)_m^{-1}$**: defines `monoTuples`, `monoTupleCount`, and
   `monoGenFun`, proves the Pascal-type recurrence for `monoTupleCount`, and identifies
   `PowerSeries.invOfUnit (QAnalogue.qPochhammer (X ^ d) (X ^ d) m) 1` with `monoGenFun R d m`.
2. **Gap-$d$ finite sets**: defines `gapSets` and proves `card_gapSets` via an explicit
   order-embedding bijection with `monoTuples`.
3. **Kılıç's formal bivariate series**: defines `kilicTerm` and `kilicSeries`, establishes
   coefficientwise convergence (`hasSum_kilicSeries`, `kilicSeries_eq_tsum`), and computes
   the extracted bivariate coefficients (`coeff_coeff_kilicTerm`, `coeff_coeff_kilicSeries`).
4. **Pair–singleton counting bridge**: decomposes `rrgCount` into `validPSFinset` fibers and
   computes the cardinality of gap-constrained pair–singleton sets (`card_gapSets_pair_singleton`).
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2312_15677

/-! ### Part 1: Monotone Tuples and $(q^d; q^d)_m^{-1}$ Generating Series -/

/-- The finset of weakly increasing $m$-tuples of natural numbers summing to $w$. -/
def monoTuples (m w : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (w + 1)).filter fun f ↦
    Monotone f ∧ (∑ i, f i) = w

/-- Definitional formula for `monoTuples`. -/
theorem monoTuples_def (m w : ℕ) :
    monoTuples m w =
      (Fintype.piFinset fun _ : Fin m ↦ Finset.range (w + 1)).filter fun f ↦
        Monotone f ∧ (∑ i, f i) = w := by
  rfl

/-- Membership characterization for `monoTuples`. -/
@[simp] theorem mem_monoTuples {m w : ℕ} {f : Fin m → ℕ} :
    f ∈ monoTuples m w ↔ Monotone f ∧ (∑ i, f i) = w := by
  rw [monoTuples_def, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact And.right
  · rintro ⟨hmono, hsum⟩
    refine ⟨fun i ↦ Finset.mem_range.mpr ?_, hmono, hsum⟩
    have hle : f i ≤ ∑ j : Fin m, f j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- Number of weakly increasing $m$-tuples of natural numbers summing to $w$. -/
def monoTupleCount (m w : ℕ) : ℕ :=
  (monoTuples m w).card

/-- Definitional formula for `monoTupleCount`. -/
theorem monoTupleCount_def (m w : ℕ) :
    monoTupleCount m w = (monoTuples m w).card := by
  rfl

/-- Base case $m = 0$: there is a unique empty tuple of weight $0$, and none of positive weight. -/
theorem monoTupleCount_zero (w : ℕ) :
    monoTupleCount 0 w = if w = 0 then 1 else 0 := by
  rw [monoTupleCount_def]
  split_ifs with hw
  · subst hw
    have heq : monoTuples 0 0 = Finset.univ := by
      ext f
      simp only [mem_monoTuples, Finset.mem_univ, iff_true]
      exact ⟨fun i _ _ ↦ i.elim0, by simp⟩
    rw [heq, Finset.card_univ, Fintype.card_unique]
  · have heq : monoTuples 0 w = ∅ := by
      ext f
      simp only [mem_monoTuples, Finset.notMem_empty, iff_false]
      rintro ⟨_, hsum⟩
      simp at hsum
      exact hw hsum.symm
    rw [heq, Finset.card_empty]

private lemma card_monoTuples_filter_zero (m w : ℕ) :
    ((monoTuples (m + 1) w).filter fun f ↦ f 0 = 0).card = monoTupleCount m w := by
  rw [monoTupleCount_def]
  refine Finset.card_bij (fun f _ ↦ fun i : Fin m ↦ f i.succ) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter, mem_monoTuples] at hf
    rcases hf with ⟨⟨hmono, hsum⟩, hf0⟩
    rw [mem_monoTuples]
    refine ⟨fun i j hij ↦ hmono (Fin.succ_le_succ_iff.mpr hij), ?_⟩
    rw [Fin.sum_univ_succ, hf0, zero_add] at hsum
    exact hsum
  · intro f₁ hf₁ f₂ hf₂ heq
    rw [Finset.mem_filter] at hf₁ hf₂
    ext i
    refine Fin.cases ?_ (fun j ↦ congrFun heq j) i
    rw [hf₁.2, hf₂.2]
  · intro g hg
    rw [mem_monoTuples] at hg
    rcases hg with ⟨hmono, hsum⟩
    refine ⟨Fin.cons 0 g, ?_, ?_⟩
    · rw [Finset.mem_filter, mem_monoTuples]
      refine ⟨⟨?_, ?_⟩, rfl⟩
      · intro i j hij
        cases i using Fin.cases with
        | zero => simp only [Fin.cons_zero]; exact Nat.zero_le _
        | succ i' =>
          cases j using Fin.cases with
          | zero => exact absurd hij (Fin.not_le.mpr (Fin.succ_pos i'))
          | succ j' =>
            simp only [Fin.cons_succ]
            exact hmono (Fin.succ_le_succ_iff.mp hij)
      · rw [Fin.sum_univ_succ, Fin.cons_zero, zero_add]
        simpa [Fin.cons_succ] using hsum
    · ext i; simp [Fin.cons_succ]

/-- When $w < m + 1$, every monotone $(m + 1)$-tuple of weight $w$ starts with $0$, so
`monoTupleCount (m + 1) w = monoTupleCount m w`. -/
theorem monoTupleCount_succ_of_lt {m w : ℕ} (hw : w < m + 1) :
    monoTupleCount (m + 1) w = monoTupleCount m w := by
  rw [monoTupleCount_def, ← card_monoTuples_filter_zero m w]
  apply congrArg Finset.card
  ext f
  simp only [Finset.mem_filter, iff_self_and]
  intro hf
  rw [mem_monoTuples] at hf
  rcases hf with ⟨hmono, hsum⟩
  by_contra hne
  have h1 : ∀ i : Fin (m + 1), 1 ≤ f i := fun i ↦ by
    have h0 : f 0 ≤ f i := hmono (Fin.zero_le i)
    omega
  have hle : m + 1 ≤ ∑ i : Fin (m + 1), f i := by
    calc m + 1 = ∑ _i : Fin (m + 1), 1 := by simp
      _ ≤ ∑ i : Fin (m + 1), f i := Finset.sum_le_sum fun i _ ↦ h1 i
  omega

/-- Recurrence for `monoTupleCount` when $m + 1 \le w$: splitting tuples by whether $f(0) = 0$
or $f(0) \ge 1$. -/
theorem monoTupleCount_succ_of_le {m w : ℕ} (hw : m + 1 ≤ w) :
    monoTupleCount (m + 1) w =
      monoTupleCount m w + monoTupleCount (m + 1) (w - (m + 1)) := by
  rw [monoTupleCount_def,
    ← Finset.card_filter_add_card_filter_not (p := fun f : Fin (m + 1) → ℕ ↦ f 0 = 0),
    card_monoTuples_filter_zero, monoTupleCount_def]
  congr 1
  refine Finset.card_bij (fun f _ ↦ fun i : Fin (m + 1) ↦ f i - 1) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter, mem_monoTuples] at hf
    rcases hf with ⟨⟨hmono, hsum⟩, hf0⟩
    rw [mem_monoTuples]
    have h1 : ∀ i : Fin (m + 1), 1 ≤ f i := fun i ↦ by
      have h0 : f 0 ≤ f i := hmono (Fin.zero_le i)
      omega
    refine ⟨fun i j hij ↦ Nat.sub_le_sub_right (hmono hij) 1, ?_⟩
    have hadd : (∑ i : Fin (m + 1), (f i - 1)) + (m + 1) = w := by
      calc (∑ i : Fin (m + 1), (f i - 1)) + (m + 1)
          = (∑ i : Fin (m + 1), (f i - 1)) + ∑ _i : Fin (m + 1), 1 := by simp
        _ = ∑ i : Fin (m + 1), (f i - 1 + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ i : Fin (m + 1), f i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (h1 i)
        _ = w := hsum
    omega
  · intro f₁ hf₁ f₂ hf₂ heq
    rw [Finset.mem_filter, mem_monoTuples] at hf₁ hf₂
    ext i
    have h1 : 1 ≤ f₁ i := by have := hf₁.1.1 (Fin.zero_le i); omega
    have h2 : 1 ≤ f₂ i := by have := hf₂.1.1 (Fin.zero_le i); omega
    have hi : f₁ i - 1 = f₂ i - 1 := congrFun heq i
    omega
  · intro g hg
    rw [mem_monoTuples] at hg
    rcases hg with ⟨hmono, hsum⟩
    refine ⟨fun i ↦ g i + 1, ?_, ?_⟩
    · rw [Finset.mem_filter, mem_monoTuples]
      refine ⟨⟨fun i j hij ↦ Nat.add_le_add_right (hmono hij) 1, ?_⟩, by simp⟩
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, hsum]
      omega
    · ext i; dsimp only; omega

/-- Formal generating series $\sum_{w \ge 0} \mathrm{monoTupleCount}(m, w) X^{d w}$ in `R⟦X⟧`. -/
noncomputable def monoGenFun (R : Type*) [Semiring R] (d m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun w ↦ if d ∣ w then (monoTupleCount m (w / d) : R) else 0

/-- Definitional formula for `monoGenFun`. -/
theorem monoGenFun_def (R : Type*) [Semiring R] (d m : ℕ) :
    monoGenFun R d m =
      PowerSeries.mk fun w ↦ if d ∣ w then (monoTupleCount m (w / d) : R) else 0 := by
  rfl

/-- Coefficient extraction for `monoGenFun`. -/
@[simp] theorem coeff_monoGenFun (R : Type*) [Semiring R] (d m w : ℕ) :
    PowerSeries.coeff w (monoGenFun R d m) =
      if d ∣ w then (monoTupleCount m (w / d) : R) else 0 := by
  rw [monoGenFun_def, PowerSeries.coeff_mk]

/-- The constant coefficient of $(X^d; X^d)_m$ is $1$ whenever $1 \le d$. -/
theorem constantCoeff_qPochhammer_X_pow (R : Type*) [CommRing R] {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    PowerSeries.constantCoeff
      (QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ d) ((PowerSeries.X : R⟦X⟧) ^ d) m) = 1 := by
  rw [QAnalogue.qPochhammer_def, map_prod]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  rw [map_sub, map_one, map_mul, map_pow, map_pow, PowerSeries.constantCoeff_X,
    zero_pow (by omega), zero_mul, sub_zero]

private lemma monoGenFun_zero (R : Type*) [Semiring R] {d : ℕ} (hd : 1 ≤ d) :
    monoGenFun R d 0 = 1 := by
  ext w
  rw [coeff_monoGenFun, PowerSeries.coeff_one]
  split_ifs with h1 h2 h2
  · subst h2; simp [monoTupleCount_zero]
  · rw [monoTupleCount_zero]
    have hq : w / d ≠ 0 := by
      intro h0
      rcases h1 with ⟨c, rfl⟩
      rw [Nat.mul_div_cancel_left c (by omega)] at h0
      subst h0
      exact h2 (mul_zero d)
    simp [hq]
  · subst h2; exact absurd (dvd_zero d) h1
  · rfl

private lemma monoGenFun_succ_mul_sub (R : Type*) [CommRing R] {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    monoGenFun R d (m + 1) * (1 - (PowerSeries.X : R⟦X⟧) ^ (d * (m + 1))) =
      monoGenFun R d m := by
  ext w
  rw [mul_sub, mul_one, map_sub, mul_comm (monoGenFun R d (m + 1)),
    PowerSeries.coeff_X_pow_mul']
  simp_rw [coeff_monoGenFun]
  by_cases hdw : d ∣ w
  · simp only [hdw, ↓reduceIte]
    rcases hdw with ⟨q, rfl⟩
    have hq : d * q / d = q := Nat.mul_div_cancel_left q (by omega)
    rw [hq]
    by_cases hle : d * (m + 1) ≤ d * q
    · simp only [hle, ↓reduceIte]
      have hqm : m + 1 ≤ q := Nat.le_of_mul_le_mul_left hle (by omega)
      have hsub : d * q - d * (m + 1) = d * (q - (m + 1)) := (Nat.mul_sub d q (m + 1)).symm
      rw [hsub, ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right d _) h,
        Nat.mul_div_cancel_left _ (by omega),
        monoTupleCount_succ_of_le hqm, Nat.cast_add, add_sub_cancel_right]
    · simp only [hle, ↓reduceIte, sub_zero]
      have hlt : q < m + 1 := by
        by_contra hge
        push Not at hge
        exact hle (Nat.mul_le_mul_left d hge)
      rw [monoTupleCount_succ_of_lt hlt]
  · simp only [hdw, ↓reduceIte]
    split_ifs with hle hndvd
    · exfalso
      have hadd : (w - d * (m + 1)) + d * (m + 1) = w := Nat.sub_add_cancel hle
      exact hdw (hadd ▸ dvd_add hndvd (dvd_mul_right d (m + 1)))
    · rw [sub_zero]
    · rw [sub_zero]

/-- Product identity: `monoGenFun R d m` is the formal power series inverse of $(X^d; X^d)_m$. -/
theorem monoGenFun_mul_qPochhammer (R : Type*) [CommRing R] {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    monoGenFun R d m *
      QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ d) ((PowerSeries.X : R⟦X⟧) ^ d) m = 1 := by
  induction m with
  | zero =>
    rw [QAnalogue.qPochhammer_zero, mul_one, monoGenFun_zero R hd]
  | succ m ih =>
    rw [QAnalogue.qPochhammer_succ_right]
    have hpow :
        (PowerSeries.X : R⟦X⟧) ^ d * ((PowerSeries.X : R⟦X⟧) ^ d) ^ m =
          (PowerSeries.X : R⟦X⟧) ^ (d * (m + 1)) := by
      rw [← pow_succ', ← pow_mul]
    rw [hpow]
    calc monoGenFun R d (m + 1) *
          (QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ d) ((PowerSeries.X : R⟦X⟧) ^ d) m *
            (1 - (PowerSeries.X : R⟦X⟧) ^ (d * (m + 1))))
        = (monoGenFun R d (m + 1) * (1 - (PowerSeries.X : R⟦X⟧) ^ (d * (m + 1)))) *
            QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ d) ((PowerSeries.X : R⟦X⟧) ^ d) m := by
          ring
      _ = monoGenFun R d m *
            QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ d) ((PowerSeries.X : R⟦X⟧) ^ d) m := by
          rw [monoGenFun_succ_mul_sub R hd m]
      _ = 1 := ih

/-- Explicit formula for the unit inverse of $(X^d; X^d)_m$ in `R⟦X⟧`. -/
theorem invOfUnit_qPochhammer_X_pow (R : Type*) [CommRing R] {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    PowerSeries.invOfUnit
      (QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ d) ((PowerSeries.X : R⟦X⟧) ^ d) m) 1 =
      monoGenFun R d m := by
  set P := QAnalogue.qPochhammer ((PowerSeries.X : R⟦X⟧) ^ d) ((PowerSeries.X : R⟦X⟧) ^ d) m
  have hmul_right : P * PowerSeries.invOfUnit P 1 = 1 :=
    PowerSeries.mul_invOfUnit P 1 (by simpa [P] using constantCoeff_qPochhammer_X_pow R hd m)
  have hmul_left : monoGenFun R d m * P = 1 := monoGenFun_mul_qPochhammer R hd m
  calc PowerSeries.invOfUnit P 1
      = 1 * PowerSeries.invOfUnit P 1 := (one_mul _).symm
    _ = (monoGenFun R d m * P) * PowerSeries.invOfUnit P 1 := by rw [hmul_left]
    _ = monoGenFun R d m * (P * PowerSeries.invOfUnit P 1) := mul_assoc _ _ _
    _ = monoGenFun R d m := by rw [hmul_right, mul_one]

/-! ### Part 2: Bijection between Gap-$d$ Finite Sets and Monotone Tuples -/

/-- The finset of $m$-element sets $A \subset \mathbb{N}$ of elements $\ge L$ with pairwise gap
$\ge d$ and total sum $w$. -/
def gapSets (d L m w : ℕ) : Finset (Finset ℕ) :=
  ((Finset.range (w + 1)).powersetCard m).filter fun A ↦
    (∀ x ∈ A, L ≤ x) ∧
    (∀ x ∈ A, ∀ y ∈ A, x < y → x + d ≤ y) ∧
    (∑ x ∈ A, x) = w

/-- Definitional formula for `gapSets`. -/
theorem gapSets_def (d L m w : ℕ) :
    gapSets d L m w =
      ((Finset.range (w + 1)).powersetCard m).filter fun A ↦
        (∀ x ∈ A, L ≤ x) ∧
        (∀ x ∈ A, ∀ y ∈ A, x < y → x + d ≤ y) ∧
        (∑ x ∈ A, x) = w := by
  rfl

/-- Membership characterization for `gapSets`. -/
@[simp] theorem mem_gapSets {d L m w : ℕ} {A : Finset ℕ} :
    A ∈ gapSets d L m w ↔
      A.card = m ∧
      (∀ x ∈ A, L ≤ x) ∧
      (∀ x ∈ A, ∀ y ∈ A, x < y → x + d ≤ y) ∧
      (∑ x ∈ A, x) = w := by
  rw [gapSets_def, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hcard⟩, hL, hgap, hsum⟩
    exact ⟨hcard, hL, hgap, hsum⟩
  · rintro ⟨hcard, hL, hgap, hsum⟩
    refine ⟨⟨fun x hx ↦ Finset.mem_range.mpr ?_, hcard⟩, hL, hgap, hsum⟩
    have hle : x ≤ ∑ y ∈ A, y := Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx
    omega

private lemma orderEmbOfFin_gap_step {d m : ℕ} {A : Finset ℕ} (hcard : A.card = m)
    (hgap : ∀ x ∈ A, ∀ y ∈ A, x < y → x + d ≤ y) :
    ∀ k : ℕ, ∀ (i : Fin m) (hi : i.1 + k < m),
      A.orderEmbOfFin hcard i + d * k ≤ A.orderEmbOfFin hcard ⟨i.1 + k, hi⟩ := by
  intro k
  induction k with
  | zero =>
    intro i hi
    simp
  | succ k ih =>
    intro i hi
    have hi' : i.1 + k < m := by omega
    have h1 := ih i hi'
    have hlt : A.orderEmbOfFin hcard ⟨i.1 + k, hi'⟩ < A.orderEmbOfFin hcard ⟨i.1 + k + 1, hi⟩ :=
      (A.orderEmbOfFin hcard).strictMono (by change i.1 + k < i.1 + k + 1; omega)
    have h2 : A.orderEmbOfFin hcard ⟨i.1 + k, hi'⟩ + d ≤
        A.orderEmbOfFin hcard ⟨i.1 + k + 1, hi⟩ :=
      hgap _ (A.orderEmbOfFin_mem hcard _) _ (A.orderEmbOfFin_mem hcard _) hlt
    calc A.orderEmbOfFin hcard i + d * (k + 1)
        = (A.orderEmbOfFin hcard i + d * k) + d := by ring
      _ ≤ A.orderEmbOfFin hcard ⟨i.1 + k, hi'⟩ + d := Nat.add_le_add_right h1 d
      _ ≤ A.orderEmbOfFin hcard ⟨i.1 + k + 1, hi⟩ := h2

private lemma orderEmbOfFin_lower_bound {d L m : ℕ} {A : Finset ℕ} (hcard : A.card = m)
    (hL : ∀ x ∈ A, L ≤ x) (hgap : ∀ x ∈ A, ∀ y ∈ A, x < y → x + d ≤ y) (i : Fin m) :
    L + d * i.1 ≤ A.orderEmbOfFin hcard i := by
  have h0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hL0 : L ≤ A.orderEmbOfFin hcard ⟨0, h0⟩ := hL _ (A.orderEmbOfFin_mem hcard ⟨0, h0⟩)
  have hstep := orderEmbOfFin_gap_step hcard hgap i.1 ⟨0, h0⟩ (by simp)
  have heq : (⟨0 + i.1, by simp⟩ : Fin m) = i := Fin.ext (zero_add i.1)
  rw [heq] at hstep
  omega

private lemma orderEmbOfFin_sum {m : ℕ} {A : Finset ℕ} (hcard : A.card = m) :
    (∑ i : Fin m, A.orderEmbOfFin hcard i) = ∑ x ∈ A, x := by
  have himg : Finset.univ.image (A.orderEmbOfFin hcard) = A := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact A.orderEmbOfFin_mem hcard i
    · intro hx
      have hmem : x ∈ Set.range (A.orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      exact hmem
  conv_rhs => rw [← himg]
  rw [Finset.sum_image (fun i _ j _ h ↦ (A.orderEmbOfFin hcard).injective h)]

/-- Cardinality of `gapSets d L m w` expressed via `monoTupleCount`. -/
theorem card_gapSets {d L m w : ℕ} (hd : 1 ≤ d) :
    (gapSets d L m w).card =
      if (∑ i ∈ Finset.range m, (L + d * i)) ≤ w then
        monoTupleCount m (w - ∑ i ∈ Finset.range m, (L + d * i))
      else 0 := by
  set B := ∑ i ∈ Finset.range m, (L + d * i)
  have hB_fin : B = ∑ i : Fin m, (L + d * i.1) :=
    (Fin.sum_univ_eq_sum_range (fun i ↦ L + d * i) m).symm
  split_ifs with hBw
  · rw [monoTupleCount_def]
    refine Finset.card_bij
      (fun A hA ↦ fun i : Fin m ↦ A.orderEmbOfFin ((mem_gapSets.mp hA).1) i - (L + d * i.1))
      ?_ ?_ ?_
    · intro A hA
      rcases mem_gapSets.mp hA with ⟨hcard, hL, hgap, hsum⟩
      rw [mem_monoTuples]
      have hlb : ∀ i : Fin m, L + d * i.1 ≤ A.orderEmbOfFin hcard i :=
        orderEmbOfFin_lower_bound hcard hL hgap
      refine ⟨?_, ?_⟩
      · intro i j hij
        have hi_le : i.1 ≤ j.1 := hij
        have hkj : i.1 + (j.1 - i.1) = j.1 := Nat.add_sub_cancel' hi_le
        have hltm : i.1 + (j.1 - i.1) < m := by have := j.2; omega
        have hstep := orderEmbOfFin_gap_step hcard hgap (j.1 - i.1) i hltm
        have heq : (⟨i.1 + (j.1 - i.1), hltm⟩ : Fin m) = j := Fin.ext hkj
        rw [heq] at hstep
        have hli := hlb i
        have hlj := hlb j
        have hmul : d * i.1 + d * (j.1 - i.1) = d * j.1 := by
          rw [← Nat.mul_add, hkj]
        dsimp only
        omega
      · have hadd : (∑ i : Fin m, (A.orderEmbOfFin hcard i - (L + d * i.1))) + B = w := by
          rw [hB_fin, ← Finset.sum_add_distrib]
          calc ∑ i : Fin m, (A.orderEmbOfFin hcard i - (L + d * i.1) + (L + d * i.1))
              = ∑ i : Fin m, A.orderEmbOfFin hcard i :=
                Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hlb i)
            _ = ∑ x ∈ A, x := orderEmbOfFin_sum hcard
            _ = w := hsum
        omega
    · intro A₁ hA₁ A₂ hA₂ heq
      rcases mem_gapSets.mp hA₁ with ⟨hc₁, hL₁, hg₁, _⟩
      rcases mem_gapSets.mp hA₂ with ⟨hc₂, hL₂, hg₂, _⟩
      have hemp : ∀ i : Fin m, A₁.orderEmbOfFin hc₁ i = A₂.orderEmbOfFin hc₂ i := fun i ↦ by
        have h1 := orderEmbOfFin_lower_bound hc₁ hL₁ hg₁ i
        have h2 := orderEmbOfFin_lower_bound hc₂ hL₂ hg₂ i
        have hi : A₁.orderEmbOfFin hc₁ i - (L + d * i.1) =
            A₂.orderEmbOfFin hc₂ i - (L + d * i.1) := congrFun heq i
        omega
      ext x
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin A₁ hc₁,
        ← Finset.mem_coe, ← Finset.range_orderEmbOfFin A₂ hc₂]
      simp only [Set.mem_range, hemp]
    · intro f hf
      rw [mem_monoTuples] at hf
      rcases hf with ⟨hmono, hsum⟩
      let g : Fin m → ℕ := fun i ↦ L + d * i.1 + f i
      have hg_strict : StrictMono g := by
        intro i j hij
        have hfj : f i ≤ f j := hmono (le_of_lt hij)
        have hdi : d * i.1 + d ≤ d * j.1 := by
          calc d * i.1 + d = d * (i.1 + 1) := by ring
            _ ≤ d * j.1 := Nat.mul_le_mul_left d hij
        change L + d * i.1 + f i < L + d * j.1 + f j
        omega
      let A : Finset ℕ := Finset.univ.image g
      have hcard : A.card = m := by
        rw [Finset.card_image_of_injective _ hg_strict.injective, Finset.card_univ,
          Fintype.card_fin]
      have hA : A ∈ gapSets d L m w := by
        rw [mem_gapSets]
        refine ⟨hcard, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          change L ≤ L + d * i.1 + f i
          omega
        · intro x hx y hy hxy
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
          have hij : i < j := hg_strict.lt_iff_lt.mp hxy
          have hfj : f i ≤ f j := hmono (le_of_lt hij)
          have hdi : d * i.1 + d ≤ d * j.1 := by
            calc d * i.1 + d = d * (i.1 + 1) := by ring
              _ ≤ d * j.1 := Nat.mul_le_mul_left d hij
          change L + d * i.1 + f i + d ≤ L + d * j.1 + f j
          omega
        · rw [Finset.sum_image (fun i _ j _ h ↦ hg_strict.injective h)]
          simp only [g, Finset.sum_add_distrib, ← hB_fin, hsum]
          omega
      refine ⟨A, hA, ?_⟩
      have hemb : g = ⇑(A.orderEmbOfFin hcard) :=
        Finset.orderEmbOfFin_unique hcard
          (fun i ↦ Finset.mem_image_of_mem g (Finset.mem_univ i)) hg_strict
      ext i
      have hval : A.orderEmbOfFin hcard i = L + d * i.1 + f i := (congrFun hemb i).symm
      rw [hval]
      omega
  · have hemp : gapSets d L m w = ∅ := by
      ext A
      simp only [Finset.notMem_empty, iff_false]
      intro hA
      rcases mem_gapSets.mp hA with ⟨hcard, hL, hgap, hsum⟩
      have hle : B ≤ w := by
        rw [hB_fin, ← hsum, ← orderEmbOfFin_sum hcard]
        exact Finset.sum_le_sum fun i _ ↦ orderEmbOfFin_lower_bound hcard hL hgap i
      exact hBw hle
    rw [hemp, Finset.card_empty]

/-! ### Part 3: Kılıç Formal Bivariate Series `kilicTerm` and `kilicSeries` -/

/-- The $(m, n)$-th summand of Kılıç's formal bivariate series in `(Polynomial R)⟦X⟧`, where
$q = \mathrm{PowerSeries.X}$ and $x = \mathrm{Polynomial.X}$. -/
noncomputable def kilicTerm (R : Type*) [CommRing R] (a m n : ℕ) : (Polynomial R)⟦X⟧ :=
  (PowerSeries.X : (Polynomial R)⟦X⟧) ^ baseWeight a m n *
    PowerSeries.C (Polynomial.X ^ (2 * m + n)) *
    PowerSeries.invOfUnit
      (QAnalogue.qPochhammer ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ 2)
        ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ 2) m) 1 *
    PowerSeries.invOfUnit
      (QAnalogue.qPochhammer (PowerSeries.X : (Polynomial R)⟦X⟧)
        (PowerSeries.X : (Polynomial R)⟦X⟧) n) 1

/-- Definitional formula for `kilicTerm`. -/
theorem kilicTerm_def (R : Type*) [CommRing R] (a m n : ℕ) :
    kilicTerm R a m n =
      (PowerSeries.X : (Polynomial R)⟦X⟧) ^ baseWeight a m n *
        PowerSeries.C (Polynomial.X ^ (2 * m + n)) *
        PowerSeries.invOfUnit
          (QAnalogue.qPochhammer ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ 2)
            ((PowerSeries.X : (Polynomial R)⟦X⟧) ^ 2) m) 1 *
        PowerSeries.invOfUnit
          (QAnalogue.qPochhammer (PowerSeries.X : (Polynomial R)⟦X⟧)
            (PowerSeries.X : (Polynomial R)⟦X⟧) n) 1 := by
  rfl

private lemma le_choose_succ_two (n : ℕ) : n ≤ Nat.choose (n + 1) 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show Nat.choose (n + 1 + 1) 2 = Nat.choose (n + 1) 1 + Nat.choose (n + 1) 2 from
      Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right]
    omega

/-- Linear lower bound `m + n ≤ baseWeight a m n` for $1 \le a \le 3$, ensuring finite support
in each $q$-degree. -/
theorem le_baseWeight {a : ℕ} (ha1 : 1 ≤ a) (ha3 : a ≤ 3) (m n : ℕ) :
    m + n ≤ baseWeight a m n := by
  have hm : m ≤ 2 * m ^ 2 := by
    cases m with
    | zero => simp
    | succ k => nlinarith
  have hn : n ≤ Nat.choose (n + 1) 2 := le_choose_succ_two n
  have h3 : m + n ≤ baseWeight3 m n := by
    rw [baseWeight3_eq]; omega
  rcases show a = 1 ∨ a = 2 ∨ a = 3 by omega with rfl | rfl | rfl
  · rw [baseWeight_one, baseWeight1_eq_baseWeight3_add]; omega
  · rw [baseWeight_two, baseWeight2_eq]
    rw [baseWeight3_eq] at h3
    nlinarith
  · rw [baseWeight_three]; exact h3

/-- Vanishing of `kilicTerm R a m n` below its leading $q$-degree `baseWeight a m n`. -/
theorem coeff_kilicTerm_eq_zero_of_lt (R : Type*) [CommRing R] {a m n N : ℕ}
    (h : N < baseWeight a m n) :
    PowerSeries.coeff N (kilicTerm R a m n) = 0 := by
  have hdvd : (PowerSeries.X : (Polynomial R)⟦X⟧) ^ baseWeight a m n ∣ kilicTerm R a m n := by
    rw [kilicTerm_def]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  exact PowerSeries.X_pow_dvd_iff.mp hdvd N h

private lemma coeff_monoGenFun_polynomial (R : Type*) [CommRing R] (d m w : ℕ) :
    PowerSeries.coeff w (monoGenFun (Polynomial R) d m) =
      Polynomial.C (if d ∣ w then (monoTupleCount m (w / d) : R) else 0) := by
  rw [coeff_monoGenFun]
  split_ifs <;> simp

/-- Explicit extraction of the coefficient of $q^N x^k$ in `kilicTerm R a m n`. -/
theorem coeff_coeff_kilicTerm (R : Type*) [CommRing R] (a m n N k : ℕ) :
    (PowerSeries.coeff N (kilicTerm R a m n)).coeff k =
      if 2 * m + n = k ∧ baseWeight a m n ≤ N then
        (∑ ab ∈ Finset.antidiagonal (N - baseWeight a m n),
          (if 2 ∣ ab.1 then monoTupleCount m (ab.1 / 2) else 0) * monoTupleCount n ab.2 : R)
      else 0 := by
  by_cases hN : baseWeight a m n ≤ N
  · have hrew : kilicTerm R a m n =
        (PowerSeries.X : (Polynomial R)⟦X⟧) ^ baseWeight a m n *
          (PowerSeries.C (Polynomial.X ^ (2 * m + n)) *
            (monoGenFun (Polynomial R) 2 m * monoGenFun (Polynomial R) 1 n)) := by
      rw [kilicTerm_def,
        invOfUnit_qPochhammer_X_pow (Polynomial R) (by decide : 1 ≤ 2) m,
        show (PowerSeries.X : (Polynomial R)⟦X⟧) = (PowerSeries.X : (Polynomial R)⟦X⟧) ^ 1 from
          (pow_one _).symm,
        invOfUnit_qPochhammer_X_pow (Polynomial R) (by decide : 1 ≤ 1) n]
      ring
    rw [hrew, PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd hN h),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
    have hsumC :
        (∑ ab ∈ Finset.antidiagonal (N - baseWeight a m n),
          PowerSeries.coeff ab.1 (monoGenFun (Polynomial R) 2 m) *
            PowerSeries.coeff ab.2 (monoGenFun (Polynomial R) 1 n)) =
        Polynomial.C
          (∑ ab ∈ Finset.antidiagonal (N - baseWeight a m n),
            (if 2 ∣ ab.1 then (monoTupleCount m (ab.1 / 2) : R) else 0) *
              (monoTupleCount n ab.2 : R)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      rw [coeff_monoGenFun_polynomial, coeff_monoGenFun_polynomial, ← map_mul]
      simp [Nat.div_one]
    rw [hsumC, mul_comm, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial,
      Finsupp.single_apply]
    simp only [hN, and_true]
    split_ifs with hk
    · push_cast
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      split_ifs <;> simp
    · rfl
  · rw [coeff_kilicTerm_eq_zero_of_lt R (Nat.lt_of_not_ge hN), Polynomial.coeff_zero]
    simp [hN]

/-- Kılıç's formal bivariate generating series
$\sum_{m, n \ge 0} \mathrm{kilicTerm}(R, a, m, n)$ in `(Polynomial R)⟦X⟧`. -/
noncomputable def kilicSeries (R : Type*) [CommRing R] (a : ℕ) : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun N ↦
    PowerSeries.coeff N
      (∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), kilicTerm R a p.1 p.2)

/-- Definitional formula for `kilicSeries`. -/
theorem kilicSeries_def (R : Type*) [CommRing R] (a : ℕ) :
    kilicSeries R a =
      PowerSeries.mk fun N ↦
        PowerSeries.coeff N
          (∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), kilicTerm R a p.1 p.2) := by
  rfl

/-- Coefficient extraction for `kilicSeries`. -/
theorem coeff_kilicSeries (R : Type*) [CommRing R] (a N : ℕ) :
    PowerSeries.coeff N (kilicSeries R a) =
      PowerSeries.coeff N
        (∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), kilicTerm R a p.1 p.2) := by
  rw [kilicSeries_def, PowerSeries.coeff_mk]

/-- Coefficientwise convergence of Kılıç's double series for $1 \le a \le 3$ in the product
topology on `(Polynomial R)⟦X⟧`. -/
theorem hasSum_kilicSeries (R : Type*) [CommRing R] [TopologicalSpace (Polynomial R)]
    {a : ℕ} (ha1 : 1 ≤ a) (ha3 : a ≤ 3) :
    HasSum (fun p : ℕ × ℕ ↦ kilicTerm R a p.1 p.2) (kilicSeries R a) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro N
  rw [coeff_kilicSeries, map_sum]
  refine hasSum_sum_of_ne_finset_zero fun p hp ↦ ?_
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hp
  have hlt : N < baseWeight a p.1 p.2 := by
    have hle := le_baseWeight ha1 ha3 p.1 p.2
    omega
  exact coeff_kilicTerm_eq_zero_of_lt R hlt

/-- `tsum` representation of `kilicSeries` for $1 \le a \le 3$ when `Polynomial R` is Hausdorff. -/
theorem kilicSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace (Polynomial R)]
    [T2Space (Polynomial R)] {a : ℕ} (ha1 : 1 ≤ a) (ha3 : a ≤ 3) :
    kilicSeries R a = ∑' p : ℕ × ℕ, kilicTerm R a p.1 p.2 :=
  (hasSum_kilicSeries R ha1 ha3).tsum_eq.symm

/-- Explicit extraction of the coefficient of $q^N x^k$ in `kilicSeries R a`. -/
theorem coeff_coeff_kilicSeries (R : Type*) [CommRing R] (a N k : ℕ) :
    (PowerSeries.coeff N (kilicSeries R a)).coeff k =
      (∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
          (fun p ↦ 2 * p.1 + p.2 = k ∧ baseWeight a p.1 p.2 ≤ N),
        ∑ ab ∈ Finset.antidiagonal (N - baseWeight a p.1 p.2),
          (if 2 ∣ ab.1 then monoTupleCount p.1 (ab.1 / 2) else 0) *
            monoTupleCount p.2 ab.2 : R) := by
  rw [coeff_kilicSeries, map_sum, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, coeff_coeff_kilicTerm]
  rw [← Finset.sum_filter]

/-! ### Part 4: Pair–Singleton Counting Formula -/

/-- The finset of valid $rrg_{3, a}$ pair–singleton configurations $(P, S)$ with $|P| = m$,
$|S| = n$, and total weight $N$. -/
def validPSFinset (a m n N : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  ((Finset.range (N + 1)).powersetCard m ×ˢ (Finset.range (N + 1)).powersetCard n).filter fun PS ↦
    IsValidPairSingleton a PS.1 PS.2 ∧ weightOfPairSingleton PS.1 PS.2 = N

/-- Definitional formula for `validPSFinset`. -/
theorem validPSFinset_def (a m n N : ℕ) :
    validPSFinset a m n N =
      ((Finset.range (N + 1)).powersetCard m ×ˢ (Finset.range (N + 1)).powersetCard n).filter
        fun PS ↦ IsValidPairSingleton a PS.1 PS.2 ∧ weightOfPairSingleton PS.1 PS.2 = N := by
  rfl

/-- Membership characterization for `validPSFinset`. -/
@[simp] theorem mem_validPSFinset {a m n N : ℕ} {PS : Finset ℕ × Finset ℕ} :
    PS ∈ validPSFinset a m n N ↔
      PS.1.card = m ∧ PS.2.card = n ∧
      IsValidPairSingleton a PS.1 PS.2 ∧ weightOfPairSingleton PS.1 PS.2 = N := by
  rw [validPSFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
    Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨⟨_, hm⟩, ⟨_, hn⟩⟩, hval, hw⟩
    exact ⟨hm, hn, hval, hw⟩
  · rintro ⟨hm, hn, hval, hw⟩
    refine ⟨⟨⟨fun b hb ↦ Finset.mem_range.mpr ?_, hm⟩, ⟨fun c hc ↦ Finset.mem_range.mpr ?_, hn⟩⟩,
      hval, hw⟩
    · have hle : b ≤ ∑ x ∈ PS.1, x := Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hb
      rw [weightOfPairSingleton_def] at hw
      omega
    · have hle : c ≤ ∑ y ∈ PS.2, y := Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hc
      rw [weightOfPairSingleton_def] at hw
      omega

/-- Fiberwise decomposition of `rrgCount a k N` by the number of pairs $m$ and singletons $n$
satisfying $2 m + n = k$. -/
theorem rrgCount_eq_sum_validPSFinset (a k N : ℕ) :
    rrgCount a k N =
      ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ 2 * p.1 + p.2 = k),
        (validPSFinset a p.1 p.2 N).card := by
  rw [← card_rrgPartitions]
  have hmaps : ∀ q ∈ rrgPartitions a k N,
      ((pairParts q).card, (singletonParts q).card) ∈
        (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ 2 * p.1 + p.2 = k) := by
    intro q hq
    rw [mem_rrgPartitions] at hq
    obtain ⟨hPS, hw, hlen⟩ := isValidPairSingleton_of_isGordonB hq.1
    rcases (isValidPairSingleton_iff a _ _).mp hPS with ⟨hP1, hS1, _, _, _⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have hPcard : (pairParts q).card ≤ ∑ b ∈ pairParts q, b := by
      calc (pairParts q).card = ∑ _b ∈ pairParts q, 1 := by simp
        _ ≤ ∑ b ∈ pairParts q, b := Finset.sum_le_sum fun b hb ↦ hP1 b hb
    have hScard : (singletonParts q).card ≤ ∑ c ∈ singletonParts q, c := by
      calc (singletonParts q).card = ∑ _c ∈ singletonParts q, 1 := by simp
        _ ≤ ∑ c ∈ singletonParts q, c := Finset.sum_le_sum fun c hc ↦ hS1 c hc
    rw [weightOfPairSingleton_def] at hw
    rw [lengthOfPairSingleton_def] at hlen
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun mn hmn ↦ ?_
  rw [Finset.mem_filter] at hmn
  refine Finset.card_bij (fun q _ ↦ (pairParts q, singletonParts q)) ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter, mem_rrgPartitions] at hq
    obtain ⟨hPS, hw, _⟩ := isValidPairSingleton_of_isGordonB hq.1.1
    rw [mem_validPSFinset]
    exact ⟨congrArg Prod.fst hq.2, congrArg Prod.snd hq.2, hPS, hw⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_filter, mem_rrgPartitions] at hq₁ hq₂
    apply Nat.Partition.ext
    rw [parts_eq_partsOfPairSingleton hq₁.1.1, parts_eq_partsOfPairSingleton hq₂.1.1,
      show pairParts q₁ = pairParts q₂ from congrArg Prod.fst heq,
      show singletonParts q₁ = singletonParts q₂ from congrArg Prod.snd heq]
  · intro PS hPS
    rw [mem_validPSFinset] at hPS
    rcases hPS with ⟨hm, hn, hval, hw⟩
    refine ⟨partitionOfPairSingleton PS.1 PS.2 hval hw, ?_, ?_⟩
    · rw [Finset.mem_filter, mem_rrgPartitions]
      obtain ⟨hGB, hP, hS⟩ := isGordonB_partitionOfPairSingleton PS.1 PS.2 hval hw
      refine ⟨⟨hGB, ?_⟩, ?_⟩
      · rw [parts_partitionOfPairSingleton, card_partsOfPairSingleton, lengthOfPairSingleton_def,
          hm, hn, hmn.2]
      · exact Prod.ext (by rw [hP, hm]) (by rw [hS, hn])
    · obtain ⟨_, hP, hS⟩ := isGordonB_partitionOfPairSingleton PS.1 PS.2 hval hw
      exact Prod.ext hP hS

/-- Cardinality of reduced pair–singleton configurations with lower bounds `L_P`, `L_S`,
pairwise gap $\ge 2$ on the pair set, and total weight $N$. -/
theorem card_gapSets_pair_singleton (L_P L_S m n N : ℕ) :
    let B := 2 * (∑ i ∈ Finset.range m, (L_P + 2 * i)) + ∑ j ∈ Finset.range n, (L_S + j)
    (((Finset.range (N + 1)).powersetCard m ×ˢ (Finset.range (N + 1)).powersetCard n).filter
        fun PS ↦
          (∀ x ∈ PS.1, L_P ≤ x) ∧
          (∀ x ∈ PS.1, ∀ y ∈ PS.1, x < y → x + 2 ≤ y) ∧
          (∀ y ∈ PS.2, L_S ≤ y) ∧
          weightOfPairSingleton PS.1 PS.2 = N).card =
      if B ≤ N then
        ∑ ab ∈ Finset.antidiagonal (N - B),
          (if 2 ∣ ab.1 then monoTupleCount m (ab.1 / 2) else 0) * monoTupleCount n ab.2
      else 0 := by
  intro B
  set B_P := ∑ i ∈ Finset.range m, (L_P + 2 * i)
  set B_S := ∑ j ∈ Finset.range n, (L_S + j)
  set T := ((Finset.range (N + 1)).powersetCard m ×ˢ (Finset.range (N + 1)).powersetCard n).filter
    fun PS ↦
      (∀ x ∈ PS.1, L_P ≤ x) ∧
      (∀ x ∈ PS.1, ∀ y ∈ PS.1, x < y → x + 2 ≤ y) ∧
      (∀ y ∈ PS.2, L_S ≤ y) ∧
      weightOfPairSingleton PS.1 PS.2 = N
  have hbounds : ∀ PS ∈ T, B_P ≤ ∑ x ∈ PS.1, x ∧ B_S ≤ ∑ y ∈ PS.2, y := by
    intro PS hPS
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hPS
    rcases hPS with ⟨⟨⟨_, hm⟩, ⟨_, hn⟩⟩, hLP, hgap, hLS, _⟩
    have h1 := (sum_ge_of_gap_two L_P hLP hgap).1
    have h2 := (sum_ge_of_gap_one L_S hLS).1
    rw [hm] at h1
    rw [hn] at h2
    exact ⟨h1, h2⟩
  split_ifs with hBN
  · let φ : Finset ℕ × Finset ℕ → ℕ × ℕ :=
      fun PS ↦ (2 * (∑ x ∈ PS.1, x) - 2 * B_P, (∑ y ∈ PS.2, y) - B_S)
    have hmaps : ∀ PS ∈ T, φ PS ∈ Finset.antidiagonal (N - B) := by
      intro PS hPS
      obtain ⟨h1, h2⟩ := hbounds PS hPS
      have hw : weightOfPairSingleton PS.1 PS.2 = N := (Finset.mem_filter.mp hPS).2.2.2.2
      rw [weightOfPairSingleton_def] at hw
      rw [Finset.mem_antidiagonal]
      change (2 * (∑ x ∈ PS.1, x) - 2 * B_P) + ((∑ y ∈ PS.2, y) - B_S) = N - (2 * B_P + B_S)
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab
    by_cases h2 : 2 ∣ ab.1
    · simp only [h2, ↓reduceIte]
      have hfib : T.filter (fun PS ↦ φ PS = ab) =
          gapSets 2 L_P m (B_P + ab.1 / 2) ×ˢ gapSets 1 L_S n (B_S + ab.2) := by
        ext PS
        simp only [Finset.mem_filter, Finset.mem_product, mem_gapSets]
        constructor
        · rintro ⟨hPS, hφ⟩
          obtain ⟨h1, h2'⟩ := hbounds PS hPS
          simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hPS
          rcases hPS with ⟨⟨⟨_, hm⟩, ⟨_, hn⟩⟩, hLP, hgap, hLS, _⟩
          have hφ1 : 2 * (∑ x ∈ PS.1, x) - 2 * B_P = ab.1 := congrArg Prod.fst hφ
          have hφ2 : (∑ y ∈ PS.2, y) - B_S = ab.2 := congrArg Prod.snd hφ
          rcases h2 with ⟨c, hc⟩
          have hc' : ab.1 / 2 = c := by rw [hc, Nat.mul_div_cancel_left c (by decide)]
          refine ⟨⟨hm, hLP, hgap, by omega⟩, ⟨hn, hLS, fun x _ y _ hxy ↦ by omega, by omega⟩⟩
        · rintro ⟨⟨hm, hLP, hgap, hsumP⟩, ⟨hn, hLS, _, hsumS⟩⟩
          rcases h2 with ⟨c, hc⟩
          have hc' : ab.1 / 2 = c := by rw [hc, Nat.mul_div_cancel_left c (by decide)]
          have hw : weightOfPairSingleton PS.1 PS.2 = N := by
            rw [weightOfPairSingleton_def, hsumP, hsumS]
            omega
          refine ⟨?_, ?_⟩
          · simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard]
            refine ⟨⟨⟨fun x hx ↦ Finset.mem_range.mpr ?_, hm⟩,
              ⟨fun y hy ↦ Finset.mem_range.mpr ?_, hn⟩⟩, hLP, hgap, hLS, hw⟩
            · have hle : x ≤ ∑ z ∈ PS.1, z :=
                Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx
              rw [weightOfPairSingleton_def] at hw; omega
            · have hle : y ≤ ∑ z ∈ PS.2, z :=
                Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hy
              rw [weightOfPairSingleton_def] at hw; omega
          · exact Prod.ext (by change 2 * (∑ x ∈ PS.1, x) - 2 * B_P = ab.1; omega)
              (by change (∑ y ∈ PS.2, y) - B_S = ab.2; omega)
      rw [hfib, Finset.card_product,
        card_gapSets (by decide : 1 ≤ 2), card_gapSets (by decide : 1 ≤ 1)]
      have hBS_eq : (∑ j ∈ Finset.range n, (L_S + 1 * j)) = B_S := by
        refine Finset.sum_congr rfl fun j _ ↦ by omega
      rw [hBS_eq, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_right B_P _) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.le_add_right B_S _) h),
        Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    · simp only [h2, ↓reduceIte, zero_mul]
      have hemp : T.filter (fun PS ↦ φ PS = ab) = ∅ := by
        ext PS
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hPS, hφ⟩
        have hφ1 : 2 * (∑ x ∈ PS.1, x) - 2 * B_P = ab.1 := congrArg Prod.fst hφ
        have h1 := (hbounds PS hPS).1
        have heven : 2 ∣ ab.1 := ⟨(∑ x ∈ PS.1, x) - B_P, by omega⟩
        exact h2 heven
      rw [hemp, Finset.card_empty]
  · have hemp : T = ∅ := by
      ext PS
      simp only [Finset.notMem_empty, iff_false]
      intro hPS
      obtain ⟨h1, h2⟩ := hbounds PS hPS
      have hw : weightOfPairSingleton PS.1 PS.2 = N := (Finset.mem_filter.mp hPS).2.2.2.2
      rw [weightOfPairSingleton_def] at hw
      exact hBN (by omega)
    rw [hemp, Finset.card_empty]

end Papers.arxiv_2312_15677
