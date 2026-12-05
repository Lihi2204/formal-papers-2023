module

public import PaperLib.NumberTheory.Polynomial.KroneckerPolynomial.Basic
public import PaperLib.NumberTheory.Polynomial.KroneckerPolynomial.Newman
public import PaperLib.NumberTheory.Polynomial.NewmanPolynomial.DigitUniqueness
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Int.ModEq

/-!
# Compatibility Layer for `Polynomial.IsNewmanPoly` and Exponent Gaps

Re-exports `PaperLib.Polynomial.IsNewmanPoly` under `Polynomial.IsNewmanPoly` together with
elementary Newman-polynomial, base-$b$ digit, shifted-sum, and exponent-gap lemmas used across
`Papers.arxiv_2308_07252`.
-/

@[expose] public section

namespace Polynomial

/-- Compatibility alias for `PaperLib.Polynomial.IsNewmanPoly` enabling dot notation on `ℤ[X]`. -/
abbrev IsNewmanPoly (p : ℤ[X]) : Prop :=
  PaperLib.Polynomial.IsNewmanPoly p

theorem isNewmanPoly_iff (p : ℤ[X]) :
    p.IsNewmanPoly ↔ (∀ k, p.coeff k = 0 ∨ p.coeff k = 1) ∧ p.coeff 0 = 1 :=
  PaperLib.Polynomial.isNewmanPoly_iff p

@[simp]
theorem isNewmanPoly_one : (1 : ℤ[X]).IsNewmanPoly :=
  PaperLib.Polynomial.isNewmanPoly_one

theorem isNewmanPoly_X_add_one : (X + 1 : ℤ[X]).IsNewmanPoly :=
  PaperLib.Polynomial.isNewmanPoly_X_add_one

theorem IsNewmanPoly.ne_zero {p : ℤ[X]} (hp : p.IsNewmanPoly) : p ≠ 0 :=
  PaperLib.Polynomial.IsNewmanPoly.ne_zero hp

theorem IsNewmanPoly.coeff_zero_eq_one {p : ℤ[X]} (hp : p.IsNewmanPoly) : p.coeff 0 = 1 :=
  PaperLib.Polynomial.IsNewmanPoly.coeff_zero_eq_one hp

theorem IsNewmanPoly.coeff_eq_zero_or_one {p : ℤ[X]} (hp : p.IsNewmanPoly) (k : ℕ) :
    p.coeff k = 0 ∨ p.coeff k = 1 :=
  ((isNewmanPoly_iff p).mp hp).1 k

theorem IsNewmanPoly.monic {p : ℤ[X]} (hp : p.IsNewmanPoly) : p.Monic :=
  PaperLib.Polynomial.IsNewmanPoly.monic hp

theorem IsNewmanPoly.coeff_natDegree_eq_one {p : ℤ[X]} (hp : p.IsNewmanPoly) :
    p.coeff p.natDegree = 1 :=
  PaperLib.Polynomial.IsNewmanPoly.coeff_natDegree_eq_one hp

theorem IsNewmanPoly.reverse_isNewmanPoly {p : ℤ[X]} (hp : p.IsNewmanPoly) :
    p.reverse.IsNewmanPoly :=
  PaperLib.Polynomial.IsNewmanPoly.reverse_isNewmanPoly hp

theorem IsNewmanPoly.eq_of_eval_three_eq_of_coeff_mem {p q : ℤ[X]} (hp : p.IsNewmanPoly)
    (hq : ∀ k, q.coeff k ∈ ({-1, 0, 1, 2} : Set ℤ)) (heval : p.eval 3 = q.eval 3) : p = q :=
  PaperLib.Polynomial.IsNewmanPoly.eq_of_eval_three_eq_of_coeff_mem hp hq heval

theorem eq_of_eval_three_eq_of_coeff_mem_consecutive {n : ℤ} {a c : ℤ[X]}
    (ha : ∀ k ≤ a.natDegree, a.coeff k ∈ ({n, n + 1, n + 2} : Set ℤ))
    (hc : ∀ k ≤ c.natDegree, c.coeff k ∈ ({n, n + 1, n + 2} : Set ℤ))
    (heval : a.eval 3 = c.eval 3) : a = c :=
  PaperLib.Polynomial.eq_of_eval_three_eq_of_coeff_mem_consecutive ha hc heval

theorem isNewmanPoly_X_pow_add_one {n : ℕ} (hn : 1 ≤ n) : (X ^ n + 1 : ℤ[X]).IsNewmanPoly := by
  rw [isNewmanPoly_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [coeff_add, coeff_X_pow, coeff_one]
    by_cases hkn : k = n <;> by_cases hk0 : k = 0 <;> simp [hkn, hk0] <;> omega
  · rw [coeff_add, coeff_X_pow, coeff_one]
    have hn0 : 0 ≠ n := by omega
    simp [hn0]

theorem isNewmanPoly_geomSum (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ j ∈ Finset.range (r + 1), (X : ℤ[X]) ^ (j * k)).IsNewmanPoly := by
  rw [isNewmanPoly_iff]
  refine ⟨fun m ↦ ?_, ?_⟩
  · rw [finsetSum_coeff]
    simp_rw [coeff_X_pow]
    by_cases hex : ∃ j ∈ Finset.range (r + 1), j * k = m
    · obtain ⟨j₀, hj₀, hmul⟩ := hex
      right
      rw [Finset.sum_eq_single j₀]
      · simp [hmul]
      · intro j _ hjne
        have hne : m ≠ j * k :=
          fun h ↦ hjne (Nat.eq_of_mul_eq_mul_right hk (h.symm.trans hmul.symm))
        simp [hne]
      · intro hnot
        exact absurd hj₀ hnot
    · left
      push Not at hex
      exact Finset.sum_eq_zero fun j hj ↦ by simp [(hex j hj).symm]
  · rw [finsetSum_coeff]
    simp_rw [coeff_X_pow]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0
      have hne : 0 ≠ j * k := (Nat.mul_ne_zero hj0 (by omega)).symm
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) hnot

theorem IsNewmanPoly.eval_modEq_one {p : ℤ[X]} (hp : p.IsNewmanPoly) (b : ℤ) :
    p.eval b ≡ 1 [ZMOD b] := by
  have hsplit : p.eval b = b * p.divX.eval b + p.coeff 0 := by
    conv_lhs => rw [← X_mul_divX_add p]
    simp
  rw [hsplit, hp.coeff_zero_eq_one]
  exact Int.modEq_iff_dvd.mpr ⟨-p.divX.eval b, by ring⟩

theorem IsNewmanPoly.eval_pos {p : ℤ[X]} (hp : p.IsNewmanPoly) {b : ℤ} (hb : 0 ≤ b) :
    0 < p.eval b := by
  rw [eval_eq_sum_range, Finset.sum_range_succ']
  rw [pow_zero, mul_one, hp.coeff_zero_eq_one]
  have hnn : 0 ≤ ∑ k ∈ Finset.range p.natDegree, p.coeff (k + 1) * b ^ (k + 1) := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hc : 0 ≤ p.coeff (k + 1) := by
      rcases hp.coeff_eq_zero_or_one (k + 1) with h | h <;> linarith
    exact mul_nonneg hc (pow_nonneg hb _)
  linarith

theorem IsNewmanPoly.eval_ge_pow {p : ℤ[X]} (hp : p.IsNewmanPoly) {b : ℤ} (hb : 1 ≤ b) :
    b ^ p.natDegree ≤ p.eval b := by
  rw [eval_eq_sum_range]
  have hmem : p.natDegree ∈ Finset.range (p.natDegree + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hle : p.coeff p.natDegree * b ^ p.natDegree ≤
      ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * b ^ k :=
    Finset.single_le_sum (f := fun k ↦ p.coeff k * b ^ k) (fun k _ ↦ by
      have hc : 0 ≤ p.coeff k := by rcases hp.coeff_eq_zero_or_one k with h | h <;> linarith
      exact mul_nonneg hc (pow_nonneg (by linarith) k)) hmem
  rwa [hp.coeff_natDegree_eq_one, one_mul] at hle

theorem IsNewmanPoly.eval_mul_sub_one_lt {p : ℤ[X]} (hp : p.IsNewmanPoly)
    {b : ℤ} (hb : 2 ≤ b) :
    p.eval b * (b - 1) < b ^ (p.natDegree + 1) := by
  have hsum_le : p.eval b ≤ ∑ k ∈ Finset.range (p.natDegree + 1), b ^ k := by
    rw [eval_eq_sum_range]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hpow : 0 ≤ b ^ k := pow_nonneg (by linarith) k
    rcases hp.coeff_eq_zero_or_one k with h | h
    · rw [h, zero_mul]; exact hpow
    · rw [h, one_mul]
  have hgeom : (b - 1) * ∑ k ∈ Finset.range (p.natDegree + 1), b ^ k = b ^ (p.natDegree + 1) - 1 :=
    mul_geom_sum b (p.natDegree + 1)
  have h1 : (b - 1) * p.eval b ≤ b ^ (p.natDegree + 1) - 1 := by
    calc (b - 1) * p.eval b ≤ (b - 1) * ∑ k ∈ Finset.range (p.natDegree + 1), b ^ k :=
          mul_le_mul_of_nonneg_left hsum_le (by linarith)
      _ = b ^ (p.natDegree + 1) - 1 := hgeom
  linarith

theorem IsNewmanPoly.eval_lt_div_sub_one_mul_pow {p : ℤ[X]} (hp : p.IsNewmanPoly)
    {b : ℤ} (hb : 2 ≤ b) :
    ((p.eval b : ℤ) : ℝ) < ((b : ℝ) / ((b : ℝ) - 1)) * (b : ℝ) ^ p.natDegree := by
  have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb1_pos : (0 : ℝ) < (b : ℝ) - 1 := by linarith
  have hmul_lt : ((b : ℝ) - 1) * ((p.eval b : ℤ) : ℝ) < (b : ℝ) ^ (p.natDegree + 1) := by
    have h2 : ((b - 1) * p.eval b : ℤ) < b ^ (p.natDegree + 1) := by
      linarith [hp.eval_mul_sub_one_lt hb]
    exact_mod_cast h2
  have hlt : ((p.eval b : ℤ) : ℝ) < (b : ℝ) ^ (p.natDegree + 1) / ((b : ℝ) - 1) :=
    (lt_div_iff₀' hb1_pos).mpr hmul_lt
  have heq : (b : ℝ) ^ (p.natDegree + 1) / ((b : ℝ) - 1) =
      ((b : ℝ) / ((b : ℝ) - 1)) * (b : ℝ) ^ p.natDegree := by
    rw [pow_succ']
    ring
  rwa [heq] at hlt

theorem IsNewmanPoly.shift_add {p q : ℤ[X]} (hp : p.IsNewmanPoly) (hq : q.IsNewmanPoly)
    {k : ℕ} (hk : p.natDegree < k) : (p + X ^ k * q).IsNewmanPoly := by
  rw [isNewmanPoly_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [coeff_add, coeff_X_pow_mul']
    split_ifs with hik
    · have hp0 : p.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hk hik)
      rw [hp0, zero_add]
      exact hq.coeff_eq_zero_or_one (i - k)
    · rw [add_zero]
      exact hp.coeff_eq_zero_or_one i
  · rw [coeff_add, coeff_X_pow_mul']
    have hk0 : ¬ k ≤ 0 := by omega
    simp [hk0, hp.coeff_zero_eq_one]

theorem IsNewmanPoly.natDegree_shift_add {p q : ℤ[X]} (hq : q.IsNewmanPoly)
    {k : ℕ} (hk : p.natDegree < k) : (p + X ^ k * q).natDegree = k + q.natDegree := by
  have hdeg_mul : (X ^ k * q).natDegree = k + q.natDegree := by
    rw [(monic_X_pow k).natDegree_mul' hq.ne_zero, natDegree_X_pow]
  rw [natDegree_add_eq_right_of_natDegree_lt (by omega), hdeg_mul]

theorem IsNewmanPoly.sum_shift_of_natDegree_lt {w : ℕ} (hw : 1 ≤ w) {n : ℕ → ℕ} (hn0 : n 0 = 0)
    {p : ℕ → ℤ[X]} (hpj : ∀ j < w, (p j).IsNewmanPoly)
    (hgap : ∀ j, 0 < j → j < w → (∑ i ∈ Finset.range j, X ^ n i * p i).natDegree < n j) :
    (∑ j ∈ Finset.range w, X ^ n j * p j).IsNewmanPoly := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hw
  induction m with
  | zero =>
    simpa [hn0] using hpj 0 (by omega)
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hprev := ih (by omega) (fun j hj ↦ hpj j (by omega))
      (fun j hj0 hj ↦ hgap j hj0 (by omega))
    exact hprev.shift_add (hpj (m + 1) (by omega)) (hgap (m + 1) (by omega) (by omega))

theorem IsNewmanPoly.natDegree_sum_shift {w : ℕ} (hw : 1 ≤ w) {n : ℕ → ℕ} {p : ℕ → ℤ[X]}
    (hp : ∀ j < w, (p j).IsNewmanPoly)
    (hstep : ∀ i, i + 1 < w → n i + (p i).natDegree < n (i + 1)) :
    (∑ j ∈ Finset.range w, X ^ n j * p j).natDegree = n (w - 1) + (p (w - 1)).natDegree := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hw
  induction m with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.sub_self]
    rw [(monic_X_pow (n 0)).natDegree_mul' (hp 0 (by omega)).ne_zero, natDegree_X_pow]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hprev :
        (∑ j ∈ Finset.range (m + 1), X ^ n j * p j).natDegree = n m + (p m).natDegree := by
      simpa using ih (by omega) (fun j hj ↦ hp j (by omega)) (fun i hi ↦ hstep i (by omega))
    have hright : (X ^ n (m + 1) * p (m + 1)).natDegree = n (m + 1) + (p (m + 1)).natDegree := by
      rw [(monic_X_pow (n (m + 1))).natDegree_mul' (hp (m + 1) (by omega)).ne_zero, natDegree_X_pow]
    have hlt :
        (∑ j ∈ Finset.range (m + 1), X ^ n j * p j).natDegree <
          (X ^ n (m + 1) * p (m + 1)).natDegree := by
      rw [hprev, hright]
      have hs := hstep m (by omega)
      omega
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, hright]
    simp

theorem sum_X_pow_mul_eq_mul_of_forall_eq_mul {w : ℕ} {n : ℕ → ℕ} {p q : ℕ → ℤ[X]} {t : ℤ[X]}
    (hpq : ∀ j ∈ Finset.range w, p j = t * q j) :
    ∑ j ∈ Finset.range w, X ^ n j * p j = t * ∑ j ∈ Finset.range w, X ^ n j * q j := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hpq j hj]
  ring

/-- The set of positive exponent gaps `j - i` (`i < j`) between terms in the support of `p`. -/
noncomputable def exponentGaps (p : ℤ[X]) : Finset ℕ :=
  ((p.support ×ˢ p.support).filter (fun ij ↦ ij.1 < ij.2)).image (fun ij ↦ ij.2 - ij.1)

theorem mem_exponentGaps_iff {p : ℤ[X]} {d : ℕ} :
    d ∈ p.exponentGaps ↔ ∃ i ∈ p.support, ∃ j ∈ p.support, i < j ∧ j - i = d := by
  simp only [exponentGaps, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨⟨hi, hj⟩, hij⟩, hsub⟩
    exact ⟨i, hi, j, hj, hij, hsub⟩
  · rintro ⟨i, hi, j, hj, hij, hsub⟩
    exact ⟨i, j, ⟨⟨hi, hj⟩, hij⟩, hsub⟩

theorem exponentGaps_X_pow_add_one {N : ℕ} (hN : 1 ≤ N) :
    (X ^ N + 1 : ℤ[X]).exponentGaps = {N} := by
  have hsupp : (X ^ N + 1 : ℤ[X]).support = {0, N} := by
    ext k
    simp only [mem_support_iff, coeff_add, coeff_X_pow, coeff_one, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hk0 : k = 0 <;> by_cases hkN : k = N <;> simp [hk0, hkN] <;> omega
  ext d
  rw [mem_exponentGaps_iff, hsupp, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, j, hj, hij, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    omega
  · rintro rfl
    exact ⟨0, by simp, d, by simp, by omega, by omega⟩

theorem IsNewmanPoly.mul_isNewmanPoly_iff_disjoint_exponentGaps {s t : ℤ[X]}
    (hs : s.IsNewmanPoly) (ht : t.IsNewmanPoly) :
    (s * t).IsNewmanPoly ↔ Disjoint s.exponentGaps t.exponentGaps := by
  have hcoeff_mul (k : ℕ) :
      (s * t).coeff k =
        ((s.support ×ˢ t.support).filter (fun ij ↦ ij.1 + ij.2 = k)).card := by
    rw [coeff_mul]
    have h1 :
        ∑ x ∈ Finset.antidiagonal k, s.coeff x.1 * t.coeff x.2 =
          ∑ x ∈ Finset.antidiagonal k,
            if x.1 ∈ s.support ∧ x.2 ∈ t.support then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rcases hs.coeff_eq_zero_or_one x.1 with h1 | h1 <;>
        rcases ht.coeff_eq_zero_or_one x.2 with h2 | h2 <;>
        simp [mem_support_iff, h1, h2]
    rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilt :
        (Finset.antidiagonal k).filter (fun x ↦ x.1 ∈ s.support ∧ x.2 ∈ t.support) =
          (s.support ×ˢ t.support).filter (fun ij ↦ ij.1 + ij.2 = k) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_product]
      tauto
    rw [hfilt]
  rw [isNewmanPoly_iff, Finset.disjoint_left]
  have hc0 : (s * t).coeff 0 = 1 := by
    rw [mul_coeff_zero, hs.coeff_zero_eq_one, ht.coeff_zero_eq_one, mul_one]
  constructor
  · rintro ⟨hcoeff, -⟩ d hds hdt
    rw [mem_exponentGaps_iff] at hds hdt
    obtain ⟨i₁, hi₁, i₂, hi₂, hi_lt, hi_sub⟩ := hds
    obtain ⟨j₁, hj₁, j₂, hj₂, hj_lt, hj_sub⟩ := hdt
    let k := i₁ + j₂
    have hk_eq : i₂ + j₁ = k := by omega
    have hmem1 : (i₁, j₂) ∈ (s.support ×ˢ t.support).filter (fun ij ↦ ij.1 + ij.2 = k) := by
      simp [hi₁, hj₂, k]
    have hmem2 : (i₂, j₁) ∈ (s.support ×ˢ t.support).filter (fun ij ↦ ij.1 + ij.2 = k) := by
      simp [hi₂, hj₁, hk_eq]
    have hne : (i₁, j₂) ≠ (i₂, j₁) := by
      intro h
      have := congrArg Prod.fst h
      omega
    have hcard : 2 ≤ ((s.support ×ˢ t.support).filter (fun ij ↦ ij.1 + ij.2 = k)).card :=
      Finset.one_lt_card.mpr ⟨_, hmem1, _, hmem2, hne⟩
    have hck := hcoeff k
    rw [hcoeff_mul k] at hck
    omega
  · intro hdisj
    refine ⟨fun k ↦ ?_, hc0⟩
    rw [hcoeff_mul k]
    have hcard_le : ((s.support ×ˢ t.support).filter (fun ij ↦ ij.1 + ij.2 = k)).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2
      simp only [Finset.mem_filter, Finset.mem_product] at h1 h2
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exfalso
        have hd_s : i₂ - i₁ ∈ s.exponentGaps :=
          mem_exponentGaps_iff.mpr ⟨i₁, h1.1.1, i₂, h2.1.1, hlt, rfl⟩
        have hd_t : i₂ - i₁ ∈ t.exponentGaps :=
          mem_exponentGaps_iff.mpr ⟨j₂, h2.1.2, j₁, h1.1.2, by omega, by omega⟩
        exact hdisj hd_s hd_t
      · ext <;> [rfl; omega]
      · exfalso
        have hd_s : i₁ - i₂ ∈ s.exponentGaps :=
          mem_exponentGaps_iff.mpr ⟨i₂, h2.1.1, i₁, h1.1.1, hgt, rfl⟩
        have hd_t : i₁ - i₂ ∈ t.exponentGaps :=
          mem_exponentGaps_iff.mpr ⟨j₁, h1.1.2, j₂, h2.1.2, by omega, by omega⟩
        exact hdisj hd_s hd_t
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le with h0 | h1
    · left; exact_mod_cast h0
    · right; exact_mod_cast h1

theorem IsNewmanPoly.mul_isNewmanPoly_of_natDegree_lt {f p : ℤ[X]}
    (hf : f.IsNewmanPoly) (hp : p.IsNewmanPoly)
    (hgap : ∀ d ∈ f.exponentGaps, p.natDegree < d) : (f * p).IsNewmanPoly := by
  rw [hf.mul_isNewmanPoly_iff_disjoint_exponentGaps hp, Finset.disjoint_left]
  intro d hdf hdp
  have hlt := hgap d hdf
  rw [mem_exponentGaps_iff] at hdp
  obtain ⟨i, _, j, hj, _, rfl⟩ := hdp
  have hj_le : j ≤ p.natDegree := le_natDegree_of_mem_supp j hj
  omega

private lemma ofDigits_eq_fin_sum (b : ℕ) :
    ∀ l : List ℕ, ((Nat.ofDigits b l : ℕ) : ℤ) =
      ∑ i : Fin l.length, (l[i.val] : ℤ) * (b : ℤ) ^ i.val
  | [] => by simp
  | a :: t => by
    rw [Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul, ofDigits_eq_fin_sum b t]
    change (a : ℤ) + (b : ℤ) * ∑ i : Fin t.length, (t[i.val] : ℤ) * (b : ℤ) ^ i.val =
      ∑ i : Fin (t.length + 1), ((a :: t)[i.val] : ℤ) * (b : ℤ) ^ i.val
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.val_succ, List.getElem_cons_succ, pow_succ]
      ring

theorem exists_isNewmanPoly_eval_eq_iff {b : ℕ} (hb : 2 ≤ b) (m : ℕ) :
    (∃ p : ℤ[X], p.IsNewmanPoly ∧ p.eval (b : ℤ) = (m : ℤ)) ↔
      0 < m ∧ m % b = 1 ∧ ∀ d ∈ Nat.digits b m, d = 0 ∨ d = 1 := by
  have hb1 : 1 < b := by omega
  constructor
  · rintro ⟨p, hp, hpeval⟩
    have hm_pos : 0 < m := by
      have hp_pos : 0 < p.eval (b : ℤ) := hp.eval_pos (by positivity)
      omega
    have hm_mod : m % b = 1 := by
      have hmod := hp.eval_modEq_one (b : ℤ)
      rw [hpeval] at hmod
      have hmod' : (m : ℤ) % (b : ℤ) = 1 % (b : ℤ) := hmod
      have h1 : (1 : ℤ) % (b : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      have h2 : ((m % b : ℕ) : ℤ) = (m : ℤ) % (b : ℤ) := by push_cast; rfl
      omega
    refine ⟨hm_pos, hm_mod, ?_⟩
    let l : List ℕ := List.ofFn fun i : Fin (p.natDegree + 1) ↦ (p.coeff i.val).toNat
    have hl_le : ∀ d ∈ l, d < b := by
      intro d hd
      simp only [l, List.mem_ofFn] at hd
      obtain ⟨i, rfl⟩ := hd
      rcases hp.coeff_eq_zero_or_one i.val with h | h <;> simp [h] <;> omega
    have hl_last : ∀ h : l ≠ [], l.getLast h ≠ 0 := by
      intro h
      have hlen : l.length = p.natDegree + 1 := by simp [l]
      rw [List.getLast_eq_getElem]
      have hidx : l.length - 1 = p.natDegree := by omega
      simp only [l, hidx, List.getElem_ofFn, hp.coeff_natDegree_eq_one]
      decide
    have hl_ofDigits : Nat.ofDigits b l = m := by
      have hint : ((Nat.ofDigits b l : ℕ) : ℤ) = p.eval (b : ℤ) := by
        rw [ofDigits_eq_fin_sum, eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
        have hlen : l.length = p.natDegree + 1 := by simp [l]
        refine Finset.sum_equiv (finCongr hlen) (fun _ ↦ by simp) (fun i _ ↦ ?_)
        simp only [l, finCongr_apply, Fin.val_cast, List.getElem_ofFn]
        rcases hp.coeff_eq_zero_or_one i.val with h | h <;> simp [h]
      exact Int.ofNat.inj (hint.trans hpeval)
    have hdig_eq : Nat.digits b m = l := by
      rw [← hl_ofDigits]
      exact Nat.digits_ofDigits b hb1 l hl_le hl_last
    rw [hdig_eq]
    intro d hd
    simp only [l, List.mem_ofFn] at hd
    obtain ⟨i, rfl⟩ := hd
    rcases hp.coeff_eq_zero_or_one i.val with h | h <;> simp [h]
  · rintro ⟨hm_pos, hm_mod, hdig⟩
    let ds := Nat.digits b m
    let p : ℤ[X] := ∑ i : Fin ds.length, C (ds[i.val] : ℤ) * X ^ i.val
    have hds_def : ds = m % b :: Nat.digits b (m / b) := Nat.digits_def' hb1 hm_pos
    have hds_ne : ds ≠ [] := by rw [hds_def]; simp
    have hds0 : ds[0]'(List.length_pos_of_ne_nil hds_ne) = 1 := by
      simp [hds_def, hm_mod]
    refine ⟨p, ?_, ?_⟩
    · rw [isNewmanPoly_iff]
      refine ⟨fun k ↦ ?_, ?_⟩
      · simp only [p, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
        by_cases hk : k < ds.length
        · have hsingle :
              ∑ i : Fin ds.length, (ds[i.val] : ℤ) * (if k = i.val then (1 : ℤ) else 0) =
                (ds[k] : ℤ) := by
            rw [Finset.sum_eq_single ⟨k, hk⟩]
            · simp
            · intro i _ hine
              have : k ≠ i.val := fun h ↦ hine (Fin.ext h.symm)
              simp [this]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          rw [hsingle]
          rcases hdig ds[k] (List.getElem_mem hk) with h | h <;> simp [h]
        · left
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have : k ≠ i.val := by omega
          simp [this]
      · simp only [p, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
        have hpos : 0 < ds.length := List.length_pos_of_ne_nil hds_ne
        rw [Finset.sum_eq_single ⟨0, hpos⟩]
        · simp [hds0]
        · intro i _ hine
          have : (0 : ℕ) ≠ i.val := fun h ↦ hine (Fin.ext h.symm)
          simp [this]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      rw [← ofDigits_eq_fin_sum, Nat.ofDigits_digits]

theorem exists_isNewmanPoly_eval_two_of_odd {n : ℕ} (hn : Odd n) :
    ∃ p : ℤ[X], p.IsNewmanPoly ∧ p.eval 2 = (n : ℤ) := by
  have hmod : n % 2 = 1 := Nat.odd_iff.mp hn
  have hpos : 0 < n := by omega
  have hdig : ∀ d ∈ Nat.digits 2 n, d = 0 ∨ d = 1 := by
    intro d hd
    have hlt := Nat.digits_lt_base (by decide : 1 < 2) hd
    omega
  exact (exists_isNewmanPoly_eval_eq_iff (by decide : 2 ≤ 2) n).mpr ⟨hpos, hmod, hdig⟩

theorem not_exists_isNewmanPoly_eval_two_of_even_int {m : ℤ} (hm : Even m) :
    ¬ ∃ p : ℤ[X], p.IsNewmanPoly ∧ p.eval 2 = m := by
  rintro ⟨p, hp, hpe⟩
  have hmod : m ≡ 1 [ZMOD 2] := hpe ▸ hp.eval_modEq_one 2
  obtain ⟨k, rfl⟩ := hm
  have h0 : (k + k) % 2 = 0 := by omega
  have h1 : (k + k) % 2 = 1 % 2 := hmod
  omega

theorem not_exists_isNewmanPoly_eval_two_of_even {n : ℕ} (hn : Even n) :
    ¬ ∃ p : ℤ[X], p.IsNewmanPoly ∧ p.eval 2 = (n : ℤ) :=
  not_exists_isNewmanPoly_eval_two_of_even_int (by exact_mod_cast hn)

theorem exists_pow_mul_isNewmanPoly_eval_two {n : ℕ} (hn : 0 < n) :
    ∃ k : ℕ, ∃ p : ℤ[X], p.IsNewmanPoly ∧ (n : ℤ) = 2 ^ k * p.eval 2 := by
  obtain ⟨k, m, hm_odd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  obtain ⟨p, hp, hpe⟩ := exists_isNewmanPoly_eval_two_of_odd hm_odd
  refine ⟨k, p, hp, ?_⟩
  push_cast
  rw [hpe]

end Polynomial
