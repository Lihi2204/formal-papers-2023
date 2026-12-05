module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiru Chen, Zhixiong Chen, Jakob Obrovsky,
   Arne Winterhof, "Maximum-Order Complexity and 2-Adic Complexity", arXiv:2309.12769,
   https://arxiv.org/abs/2309.12769, DOI: https://doi.org/10.1109/tit.2024.3405946. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2309_12769.AperiodicBound
public import Papers.arxiv_2309_12769.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Expansion Complexity and Comparisons with Other Complexities

## Main declarations

- `expansionComplexityProfile`, `nthExpansionComplexity_zero`,
  `nthExpansionComplexity_eq_zero_iff`, `nthExpansionComplexity_le_of_witness`,
  `nthExpansionComplexity_congr`, `nthExpansionComplexity_mono`: expansion complexity profile,
  prefix congruence, and monotonicity.
- `nthExpansionComplexity_le_nthLinearComplexity_add_one`,
  `nthExpansionComplexity_le_min_nthLinearComplexity`: linear-vs-expansion upper bounds.
- `maxOrderComplexity_le_linearComplexity_of_periodic`,
  `expansionComplexity_eq_linearComplexity_add_one_of_periodic`: periodic complexity identity.
- `nthExpansionComplexity_patternSeq_le`, `expansionComplexity_patternSeq_le`,
  `div_five_lt_nthMaxOrderComplexity_thueMorse`, `div_six_lt_nthMaxOrderComplexity_patternSeq`:
  pattern-sequence bounds.

## Source correspondence

Formalizes Section 5 of Chen, Chen, Obrovsky, and Winterhof (*Maximum-Order Complexity and 2-Adic
Complexity*, `arXiv:2309.12769`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_12769

private abbrev PZ2 := Polynomial (ZMod 2)
private abbrev PS2 := PowerSeries (ZMod 2)
private abbrev MV2 := MvPolynomial (Fin 2) (ZMod 2)
local notation "psC" => PowerSeries.coeff
local notation "mvX" => (MvPolynomial.X : Fin 2 → MV2)
local notation "mvDeg" => (MvPolynomial.totalDegree : MV2 → ℕ)
local notation "mvEv" => fun s => MvPolynomial.aeval ![PowerSeries.X, genSeries s]

/-- The expansion complexity profile $N \mapsto E(\mathcal{S}, N)$ of a binary sequence `s`. -/
noncomputable def expansionComplexityProfile (s : ℕ → ZMod 2) (N : ℕ) : ℕ :=
  nthExpansionComplexity s N

theorem expansionComplexityProfile_def (s : ℕ → ZMod 2) :
    expansionComplexityProfile s = nthExpansionComplexity s := Eq.refl _

@[simp] theorem expansionComplexityProfile_apply (s : ℕ → ZMod 2) (N : ℕ) :
    expansionComplexityProfile s N = nthExpansionComplexity s N := Eq.refl _

@[simp] theorem nthExpansionComplexity_zero (s : ℕ → ZMod 2) :
    nthExpansionComplexity s 0 = 0 := by rw [nthExpansionComplexity_def]; simp

private lemma expansionSet_nonempty (s : ℕ → ZMod 2) (N : ℕ) :
    ({d : ℕ | ∃ h : MV2, h ≠ 0 ∧ mvDeg h = d ∧ ∀ k < N, psC k (mvEv s h) = 0}).Nonempty :=
  ⟨_, mvX 0 ^ N, pow_ne_zero N (MvPolynomial.X_ne_zero 0), rfl, fun k hk ↦ by
    simp [ite_eq_right_iff.mpr fun heq ↦ absurd heq (Nat.ne_of_lt hk)]⟩

/-- The $N$th expansion complexity vanishes iff the first `N` terms of `s` are all zero. -/
theorem nthExpansionComplexity_eq_zero_iff (s : ℕ → ZMod 2) (N : ℕ) :
    nthExpansionComplexity s N = 0 ↔ ∀ i < N, s i = 0 := by
  rw [nthExpansionComplexity_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · refine ⟨fun h0 ↦ False.elim ?_, fun hall ↦ absurd hall h⟩
    rcases h0 ▸ Nat.sInf_mem (expansionSet_nonempty s N) with ⟨p, hp0, hpdeg, hpk⟩
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hpdeg
    have h0' := hpk 0 (by by_contra; exact h fun i hi ↦ by omega)
    rw [hpdeg, MvPolynomial.aeval_C, PowerSeries.algebraMap_apply, PowerSeries.coeff_C,
      ite_eq_left_iff.mpr fun hne0 ↦ absurd rfl hne0] at h0'
    exact hp0 (by rw [hpdeg, show p.coeff 0 = 0 from h0', map_zero])

/-- Upper bound on `nthExpansionComplexity s N` from any nonzero annihilating polynomial. -/
theorem nthExpansionComplexity_le_of_witness {s : ℕ → ZMod 2} {N d : ℕ}
    {h : MvPolynomial (Fin 2) (ZMod 2)} (hh : h ≠ 0) (hdeg : h.totalDegree ≤ d)
    (hcoeff : ∀ k < N,
      PowerSeries.coeff k (MvPolynomial.aeval ![PowerSeries.X, genSeries s] h) = 0) :
    nthExpansionComplexity s N ≤ d := by
  rw [nthExpansionComplexity_def]; split_ifs
  exacts [Nat.zero_le d, le_trans (Nat.sInf_le ⟨h, hh, rfl, hcoeff⟩) hdeg]

private lemma exists_witness_nthExpansionComplexity {s : ℕ → ZMod 2} {N : ℕ}
    (hne : ∃ i < N, s i ≠ 0) : ∃ h : MV2, h ≠ 0 ∧ mvDeg h = nthExpansionComplexity s N ∧
      ∀ k < N, psC k (mvEv s h) = 0 := by
  rw [nthExpansionComplexity_def]; split_ifs with h
  exacts [absurd (h hne.choose hne.choose_spec.1) hne.choose_spec.2,
    Nat.sInf_mem (expansionSet_nonempty s N)]

/-- `nthExpansionComplexity s N` depends only on the first `N` terms of `s`. -/
theorem nthExpansionComplexity_congr {s₁ s₂ : ℕ → ZMod 2} {N : ℕ} (h : ∀ i < N, s₁ i = s₂ i) :
    nthExpansionComplexity s₁ N = nthExpansionComplexity s₂ N := by
  have hle (a b : ℕ → ZMod 2) (hab : ∀ i < N, a i = b i) :
      nthExpansionComplexity a N ≤ nthExpansionComplexity b N := by
    have hcg (q : MV2) : ∀ k < N, psC k (mvEv a q) = psC k (mvEv b q) := by
      induction q using MvPolynomial.induction_on with
      | C _ => exact fun _ _ ↦ by simp only [MvPolynomial.aeval_C]
      | add p q hp hq => exact fun k hk ↦ by simp only [map_add]; rw [hp k hk, hq k hk]
      | mul_X p i hp =>
        intro k hk; simp only [map_mul, MvPolynomial.aeval_X, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have := Finset.mem_antidiagonal.mp hx; rw [hp x.1 (by omega)]
        fin_cases i <;> [rfl; simp [hab x.2 (by omega)]]
    by_cases hz : ∀ i < N, b i = 0
    · rw [(nthExpansionComplexity_eq_zero_iff a N).mpr fun i hi ↦ (hab i hi).trans (hz i hi)]
      exact Nat.zero_le _
    · push Not at hz; obtain ⟨p, hp0, hpdeg, hpk⟩ := exists_witness_nthExpansionComplexity hz
      exact nthExpansionComplexity_le_of_witness hp0 hpdeg.le fun k hk ↦
        (hcg p k hk).trans (hpk k hk)
  exact le_antisymm (hle s₁ s₂ h) (hle s₂ s₁ fun i hi ↦ (h i hi).symm)

/-- The $N$th expansion complexity is monotone in the prefix length `N`. -/
theorem nthExpansionComplexity_mono (s : ℕ → ZMod 2) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    nthExpansionComplexity s N₁ ≤ nthExpansionComplexity s N₂ := by
  by_cases hz : ∀ i < N₁, s i = 0
  · rw [(nthExpansionComplexity_eq_zero_iff s N₁).mpr hz]; exact Nat.zero_le _
  · push Not at hz; rcases hz with ⟨i, _, hsi⟩; obtain ⟨p, hp0, hpdeg, hpk⟩ :=
      exists_witness_nthExpansionComplexity (N := N₂) ⟨i, by omega, hsi⟩
    exact nthExpansionComplexity_le_of_witness hp0 hpdeg.le fun k hk ↦ hpk k (by omega)

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
private lemma zmod2_eq_of_add0 {a b : ZMod 2} (h : a + b = 0) : a = b := by revert a b h; decide
private lemma zmod2_eq1 {a : ZMod 2} (h : a ≠ 0) : a = 1 := by revert a h; decide

private noncomputable def linearRecPoly (m : ℕ) (c : Fin m → ZMod 2) : PZ2 :=
  1 + ∑ k : Fin m, Polynomial.C (c k) * Polynomial.X ^ (m - k.val)

private lemma coeff_linearRecPoly (m : ℕ) (c : Fin m → ZMod 2) (t : ℕ) :
    (linearRecPoly m c).coeff t =
      if t = 0 then 1 else if _ : 1 ≤ t ∧ t ≤ m then c ⟨m - t, by omega⟩ else 0 := by
  rw [linearRecPoly, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]; split_ifs with ht0 htm
  · rw [ht0, Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun _ ↦ by omega, add_zero]
  · rw [zero_add, Finset.sum_eq_single ⟨m - t, by omega⟩ (fun k _ hk ↦ ite_eq_right_iff.mpr
        fun _ ↦ absurd (Fin.ext (by have := k.isLt; dsimp; omega)) hk)
      fun hm ↦ absurd (Finset.mem_univ _) hm]; simp [show m - (m - t) = t by omega]
  · rw [zero_add, Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun _ ↦ by omega]

private lemma coeff_linearRecPoly_mul_genSeries (s : ℕ → ZMod 2) (m : ℕ) (c : Fin m → ZMod 2)
    (i : ℕ) : psC (i + m) ((linearRecPoly m c : PS2) * genSeries s) =
      s (i + m) + ∑ k : Fin m, c k * s (i + k.val) := by
  rw [linearRecPoly, Polynomial.coe_add, Polynomial.coe_one,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X, add_mul, one_mul, Finset.sum_mul, map_add,
    coeff_genSeries, map_sum]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul' (genSeries s) _ (i + m),
    ite_eq_left_iff.mpr (fun _ ↦ by omega), coeff_genSeries,
    show i + m - (m - k.val) = i + k.val by omega]

private lemma exists_linearRec_trunc (s : ℕ → ZMod 2) {m : ℕ} (c : Fin m → ZMod 2) :
    ∃ C P : PZ2, C = linearRecPoly m c ∧ C.coeff 0 = 1 ∧ C.natDegree ≤ m ∧
      (∀ j ≥ m, P.coeff j = 0) ∧ (∀ k < m, psC k ((C : PS2) * genSeries s + (P : PS2)) = 0) ∧
      ∀ i, psC (i + m) ((C : PS2) * genSeries s + (P : PS2)) =
        s (i + m) + ∑ k : Fin m, c k * s (i + k.val) := by
  let C := linearRecPoly m c
  let P := ∑ j ∈ Finset.range m, Polynomial.C (psC j ((C : PS2) * genSeries s)) * Polynomial.X ^ j
  have hPc (j : ℕ) : P.coeff j = if j < m then psC j ((C : PS2) * genSeries s) else 0 := by
    simp [P]
  refine ⟨C, P, rfl, by simp [C, coeff_linearRecPoly],
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun t ht ↦ by
      simp [C, coeff_linearRecPoly, show t ≠ 0 by omega, show ¬ t ≤ m by omega],
    fun j hj ↦ by rw [hPc, ite_eq_right_iff.mpr fun _ ↦ by omega],
    fun k hk ↦ by rw [map_add, Polynomial.coeff_coe, hPc, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
                  exact zmod2_add_self _,
    fun i ↦ by rw [map_add, Polynomial.coeff_coe, hPc, ite_eq_right_iff.mpr fun _ ↦ by omega,
      add_zero, coeff_linearRecPoly_mul_genSeries]⟩

private lemma eq_linearRecPoly {m : ℕ} {C : PZ2} (hc0 : C.coeff 0 = 1) (hdeg : C.natDegree ≤ m) :
    C = linearRecPoly m (fun k ↦ C.coeff (m - k.val)) := by
  ext t; rw [coeff_linearRecPoly]; split_ifs with ht0
  exacts [ht0 ▸ hc0, by simp [show m - (m - t) = t by omega],
    Polynomial.natDegree_le_iff_coeff_eq_zero.mp hdeg t (by omega)]

private lemma generatesLinearPrefix_iff_poly (s : ℕ → ZMod 2) (N m : ℕ) :
    GeneratesLinearPrefix s N m ↔ ∃ C P : PZ2, C.coeff 0 = 1 ∧ C.natDegree ≤ m ∧
      (∀ j ≥ m, P.coeff j = 0) ∧ ∀ k < N, psC k ((C : PS2) * genSeries s + (P : PS2)) = 0 := by
  refine ⟨fun hgen ↦ ?_, fun ⟨C, P, hc0, hdeg, hP, hcoeff⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := generatesLinearPrefix_iff.mp hgen
    obtain ⟨C, P, _, hc0, hdeg, hPvan, hlt, hge⟩ := exists_linearRec_trunc s c
    exact ⟨C, P, hc0, hdeg, hPvan, fun k hk ↦ by
      by_cases hkm : k < m
      exacts [hlt k hkm, by rw [show k = (k - m) + m by omega, hge, hc (k - m) (by omega)]
                            exact zmod2_add_self _]⟩
  · rw [generatesLinearPrefix_iff]; refine ⟨fun k ↦ C.coeff (m - k.val), fun i hi ↦ ?_⟩
    have hsum0 := hcoeff (i + m) hi
    rw [map_add, Polynomial.coeff_coe, hP (i + m) (by omega), add_zero, eq_linearRecPoly hc0 hdeg,
      coeff_linearRecPoly_mul_genSeries] at hsum0; exact zmod2_eq_of_add0 hsum0

private lemma mvNeZero_of_eval_coeff1 {h : MV2}
    (hc : (MvPolynomial.aeval ![(0 : PZ2), Polynomial.X] h).coeff 1 ≠ 0) : h ≠ 0 :=
  fun h0 ↦ hc (by rw [h0, map_zero, Polynomial.coeff_zero])

private lemma witness_of_poly (s : ℕ → ZMod 2) {N m : ℕ} {C P : PZ2} (hc0 : C.coeff 0 = 1)
    (hCdeg : C.natDegree ≤ m) (hP : ∀ j ≥ m, P.coeff j = 0)
    (hcoeff : ∀ k < N, psC k ((C : PS2) * genSeries s + (P : PS2)) = 0) :
    ∃ h : MV2, h ≠ 0 ∧ mvDeg h ≤ m + 1 ∧ ∀ k < N, psC k (mvEv s h) = 0 := by
  have hdeg (p : PZ2) : mvDeg (p.toMvPolynomial 0) ≤ p.natDegree := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
    simp only [map_sum, map_mul, map_pow, Polynomial.toMvPolynomial_C,
      Polynomial.toMvPolynomial_X]
    refine MvPolynomial.totalDegree_finsetSum_le fun i hi ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X_pow]
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hne : C.toMvPolynomial 0 * mvX 1 + P.toMvPolynomial 0 ≠ 0 := mvNeZero_of_eval_coeff1 <| by
    have hz (q : PZ2) : Polynomial.aeval (0 : PZ2) q = Polynomial.C (q.coeff 0) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero]; rfl
    simp [hz, hc0]
  have hPdeg : P.natDegree ≤ m :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ hP j (by omega)
  refine ⟨C.toMvPolynomial 0 * mvX 1 + P.toMvPolynomial 0, hne,
    (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_X]; have := hdeg C; omega)) (by have := hdeg P; omega)),
    fun k hk ↦ ?_⟩
  have hps (q : PZ2) : mvEv s (q.toMvPolynomial 0) = (q : PS2) := by
    rw [MvPolynomial.aeval_toMvPolynomial, Matrix.cons_val_zero,
      ← Polynomial.eval₂_C_X_eq_coe (φ := q)]; rfl
  rw [map_add, map_mul, hps, hps, MvPolynomial.aeval_X, Matrix.cons_val_one]; exact hcoeff k hk

/-- For every binary sequence `s` and prefix length `N`, `E(s, N) ≤ L(s, N) + 1`. -/
theorem nthExpansionComplexity_le_nthLinearComplexity_add_one (s : ℕ → ZMod 2) (N : ℕ) :
    nthExpansionComplexity s N ≤ nthLinearComplexity s N + 1 := by
  obtain ⟨C, P, hc0, hCdeg, hP, hcoeff⟩ :=
    (generatesLinearPrefix_iff_poly s N _).mp (generatesLinearPrefix_nthLinearComplexity s N)
  obtain ⟨h, hh0, hdeg, hvan⟩ := witness_of_poly s hc0 hCdeg hP hcoeff
  exact nthExpansionComplexity_le_of_witness hh0 hdeg hvan

private lemma ne0_of_coeff0 {p : PZ2} (h : p.coeff 0 = 1) : p ≠ 0 :=
  fun h0 ↦ zero_ne_one (by rw [h0, Polynomial.coeff_zero] at h; exact h)

private lemma natDeg_lt_le_sub {P : PZ2} {m : ℕ} (hP : ∀ j ≥ m, P.coeff j = 0) (hm : 1 ≤ m) :
    P.natDegree ≤ m - 1 :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ hP j (by omega)

private lemma berlekamp_massey_jump (s : ℕ → ZMod 2) : ∀ n : ℕ, 1 ≤ nthLinearComplexity s n →
    ∃ k < n, nthLinearComplexity s k < nthLinearComplexity s (k + 1) ∧
      nthLinearComplexity s k = k + 1 - nthLinearComplexity s n ∧
      nthLinearComplexity s (k + 1) = nthLinearComplexity s n := by
  have fail (k : ℕ) (hlt : nthLinearComplexity s k < nthLinearComplexity s (k + 1)) :
      ∃ C P : PZ2, C.coeff 0 = 1 ∧ C.natDegree ≤ nthLinearComplexity s k ∧
        (∀ j ≥ nthLinearComplexity s k, P.coeff j = 0) ∧
        (∀ t < k, psC t ((C : PS2) * genSeries s + (P : PS2)) = 0) ∧
        psC k ((C : PS2) * genSeries s + (P : PS2)) = 1 := by
    set L' := nthLinearComplexity s k
    obtain ⟨C', P', h0, hd, hP, hc⟩ :=
      (generatesLinearPrefix_iff_poly s k L').mp (generatesLinearPrefix_nthLinearComplexity s k)
    refine ⟨C', P', h0, hd, hP, hc, zmod2_eq1 fun hk0 ↦ ?_⟩
    have := (nthLinearComplexity_le_iff s (k + 1) L').mpr <| (generatesLinearPrefix_iff_poly s
      (k + 1) L').mpr ⟨C', P', h0, hd, hP, fun t ht ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl <;> [exact hc t h; exact hk0]⟩; omega
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro hn; rcases eq_or_ne n 0 with rfl | _
  · have := (nthLinearComplexity_le_iff s 0 0).mpr (generatesLinearPrefix_self s 0); omega
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set L' := nthLinearComplexity s k; set L := nthLinearComplexity s (k + 1)
  have hL'_le : L' ≤ L := (nthLinearComplexity_le_iff s k L).mpr <|
    let ⟨c, hc⟩ :=
      generatesLinearPrefix_iff.mp (generatesLinearPrefix_nthLinearComplexity s (k + 1))
    generatesLinearPrefix_iff.mpr ⟨c, fun i hi ↦ hc i (by omega)⟩
  rcases eq_or_lt_of_le hL'_le with hEq | hLt
  · obtain ⟨k₀, hk₀, hj, _, _⟩ := ih k (Nat.lt_succ_self k) (by dsimp [L', L] at hEq ⊢; omega)
    exact ⟨k₀, hk₀.trans (Nat.lt_succ_self k), hj, by omega, by omega⟩
  have := (nthLinearComplexity_le_iff s k k).mpr (generatesLinearPrefix_self s k)
  obtain ⟨C', P', hC'0, hC'deg, hP', hcoeff', hfail'⟩ := fail k hLt
  have hlow : k + 1 - L' ≤ L := by
    obtain ⟨C, P, hC0, hCdeg, hP, hcoeff⟩ := (generatesLinearPrefix_iff_poly s (k + 1) L).mp
      (generatesLinearPrefix_nthLinearComplexity s (k + 1))
    have hmid : (C' : PS2) * ((C : PS2) * genSeries s) +
        (C : PS2) * ((C' : PS2) * genSeries s) = 0 := by
      rw [mul_left_comm (C' : PS2)]; ext m; simp [zmod2_add_self]
    have hRps : ((C' * P + C * P' : PZ2) : PS2) = (C' : PS2) * ((C : PS2) * genSeries s +
        (P : PS2)) + (C : PS2) * ((C' : PS2) * genSeries s + (P' : PS2)) := by
      simp only [Polynomial.coe_add, Polynomial.coe_mul]; linear_combination -hmid
    have hRk : (C' * P + C * P').coeff k = 1 := by
      rw [← Polynomial.coeff_coe, hRps, map_add, PowerSeries.coeff_mul, Finset.sum_eq_zero
        (fun x hx ↦ by
          have := Finset.mem_antidiagonal.mp hx; rw [hcoeff x.2 (by omega), mul_zero]),
        zero_add, PowerSeries.coeff_mul, Finset.sum_eq_single (0, k) (fun ⟨a, b⟩ hx hxne ↦ by
          have := Finset.mem_antidiagonal.mp hx
          rw [hcoeff' b (by by_contra; exact hxne (by ext <;> dsimp <;> omega)), mul_zero])
        fun hmem ↦ absurd (Finset.mem_antidiagonal.mpr (zero_add k)) hmem,
        Polynomial.coeff_coe, hC0, hfail', one_mul]
    have := Polynomial.le_natDegree_of_ne_zero (by rw [hRk]; exact one_ne_zero)
    have := natDeg_lt_le_sub hP (by omega)
    have hP'deg : (C * P').natDegree ≤ L + L' - 1 := by
      by_cases hP'0 : P' = 0; · rw [hP'0, mul_zero, Polynomial.natDegree_zero]; omega
      have h1L' : 1 ≤ L' := by
        by_contra; exact hP'0 (by ext j; simp [hP' j (by omega)])
      have := natDeg_lt_le_sub hP' h1L'; exact Polynomial.natDegree_mul_le.trans (by omega)
    have : (C' * P + C * P').natDegree ≤ L + L' - 1 := Polynomial.natDegree_add_le_of_degree_le
      (Polynomial.natDegree_mul_le.trans (by omega)) hP'deg
    omega
  have hup : L ≤ k + 1 - L' := by
    by_cases hL'0 : L' = 0
    · have := (nthLinearComplexity_le_iff s (k + 1) (k + 1)).mpr
        (generatesLinearPrefix_self s (k + 1)); omega
    obtain ⟨j, _, hj_jump, hj_eq, _⟩ := ih k (Nat.lt_succ_self k) (Nat.pos_of_ne_zero hL'0)
    have := (nthLinearComplexity_le_iff s (j + 1) (j + 1)).mpr (generatesLinearPrefix_self s _)
    obtain ⟨C'', P'', _, hC''deg, hP'', hcoeff'', hfail''⟩ := fail j hj_jump
    have hLM := (nthLinearComplexity_le_iff s (k + 1) (max L' (k + 1 - L'))).mpr <|
      (generatesLinearPrefix_iff_poly s (k + 1) (max L' (k + 1 - L'))).mpr
      ⟨C' + Polynomial.X ^ (k - j) * C'', P' + Polynomial.X ^ (k - j) * P'',
        by rw [Polynomial.coeff_add, hC'0, Polynomial.coeff_X_pow_mul',
             ite_eq_right_iff.mpr (fun _ ↦ by omega), add_zero],
        Polynomial.natDegree_add_le_of_degree_le (hC'deg.trans (le_max_left _ _))
          (Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X_pow]; omega)),
        fun t ht ↦ by rw [Polynomial.coeff_add, hP' t (by omega), zero_add,
          Polynomial.coeff_X_pow_mul']; split_ifs <;> [exact hP'' _ (by omega); rfl],
        fun t ht ↦ by
          have hps : ((C' + Polynomial.X ^ (k - j) * C'' : PZ2) : PS2) * genSeries s +
              ((P' + Polynomial.X ^ (k - j) * P'' : PZ2) : PS2) =
              ((C' : PS2) * genSeries s + (P' : PS2)) +
              PowerSeries.X ^ (k - j) * ((C'' : PS2) * genSeries s + (P'' : PS2)) := by
            simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
              Polynomial.coe_X]; ring
          rw [hps, map_add, PowerSeries.coeff_X_pow_mul']
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with htk | htk
          · rw [hcoeff' t htk, zero_add]; split_ifs <;> [exact hcoeff'' _ (by omega); rfl]
          · rw [htk, hfail', ite_eq_left_iff.mpr (fun _ ↦ by omega),
              show k - (k - j) = j by omega, hfail'']; exact zmod2_add_self 1⟩
    dsimp [L', L] at hLt hLM ⊢; omega
  exact ⟨k, Nat.lt_succ_self k, hLt, by omega, rfl⟩

/-- Bound relating the $N$th expansion complexity and $N$th linear complexity of `s`. -/
theorem nthExpansionComplexity_le_min_nthLinearComplexity (s : ℕ → ZMod 2) (N : ℕ) :
    nthExpansionComplexity s N ≤
      min (nthLinearComplexity s N + 1) (N + 2 - nthLinearComplexity s N) := by
  refine le_min (nthExpansionComplexity_le_nthLinearComplexity_add_one s N) ?_
  set L := nthLinearComplexity s N; rcases eq_or_ne L 0 with hL0 | hLne
  · obtain ⟨_, hc⟩ := (show GeneratesLinearPrefix s N 0 from hL0 ▸
      generatesLinearPrefix_nthLinearComplexity s N) |> generatesLinearPrefix_iff.mp
    rw [(nthExpansionComplexity_eq_zero_iff s N).mpr fun i hi ↦ by simpa using hc i hi]
    exact Nat.zero_le _
  · obtain ⟨k, hkN, _, hLk, _⟩ := berlekamp_massey_jump s N (Nat.pos_of_ne_zero hLne)
    have := (nthLinearComplexity_le_iff s (k + 1) (k + 1)).mpr (generatesLinearPrefix_self s _)
    obtain ⟨C, P, hc0, hCdeg, hP, hcoeff⟩ :=
      (generatesLinearPrefix_iff_poly s k _).mp (generatesLinearPrefix_nthLinearComplexity s k)
    obtain ⟨hk_poly, hhk0, hhkdeg, hhkcoeff⟩ := witness_of_poly s hc0 hCdeg hP hcoeff
    refine nthExpansionComplexity_le_of_witness (h := mvX 0 ^ (N - k) * hk_poly)
      (mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero 0)) hhk0)
      ((MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X_pow]; omega))
      fun t ht ↦ ?_
    rw [map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      PowerSeries.coeff_X_pow_mul']
    split_ifs <;> [exact hhkcoeff _ (by omega); rfl]

/-- For `1 ≤ T` and `T`-periodic `s`, `maxOrderComplexity s ≤ linearComplexity s`. -/
theorem maxOrderComplexity_le_linearComplexity_of_periodic {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) : maxOrderComplexity s ≤ linearComplexity s :=
  maxOrderComplexity_le_linearComplexity ⟨T, generatesLinearSeq_of_periodic hT hs⟩

private noncomputable def toUniPoly (h : MV2) : Polynomial PZ2 :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X] h

private lemma eval_toUniPoly_genSeries (s : ℕ → ZMod 2) (h : MV2) :
    Polynomial.eval (genSeries s) (Polynomial.map Polynomial.coeToPowerSeries.ringHom
      (toUniPoly h)) = mvEv s h := by
  dsimp only [toUniPoly]; induction h using MvPolynomial.induction_on with
  | C _ => simp
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add]; rw [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X]
    rw [hp]; congr 1; fin_cases i <;> simp

private lemma toUniPoly_props {h : MV2} (hh0 : h ≠ 0) :
    toUniPoly h ≠ 0 ∧ ∀ j, (toUniPoly h).coeff j ≠ 0 →
      ((toUniPoly h).coeff j).natDegree + j ≤ mvDeg h := by
  let ψ := (MvPolynomial.uniqueAlgEquiv (ZMod 2) (Fin 1)).toRingHom
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have heq : ∀ q : MV2, toUniPoly q =
      Polynomial.map ψ (MvPolynomial.finSuccEquiv (ZMod 2) 1 (MvPolynomial.rename σ q)) := by
    let f : MV2 →+* Polynomial PZ2 := (MvPolynomial.aeval ![Polynomial.C Polynomial.X,
      Polynomial.X] : MV2 →ₐ[ZMod 2] Polynomial PZ2).toRingHom
    let g : MV2 →+* Polynomial PZ2 := (Polynomial.mapRingHom ψ).comp
      ((MvPolynomial.finSuccEquiv (ZMod 2) 1).toRingHom.comp (MvPolynomial.rename σ).toRingHom)
    exact DFunLike.congr_fun <| MvPolynomial.ringHom_ext (f := f) (g := g)
      (fun a ↦ by simp [f, g, MvPolynomial.finSuccEquiv_apply, Polynomial.map_C, ψ]) fun i ↦ by
        fin_cases i
        · have hX : (MvPolynomial.finSuccEquiv (ZMod 2) 1) (mvX 1) =
              Polynomial.C (MvPolynomial.X 0) := MvPolynomial.finSuccEquiv_X_succ (j := 0)
          simp [f, g, σ, MvPolynomial.rename_X, hX, ψ]
        · simp [f, g, σ, MvPolynomial.rename_X, MvPolynomial.finSuccEquiv_X_zero, ψ]
  set h' := MvPolynomial.renameEquiv (ZMod 2) σ h
  refine ⟨fun h0 ↦ hh0 ((MvPolynomial.renameEquiv (ZMod 2) σ).map_eq_zero_iff.mp <|
    AddEquivClass.map_eq_zero_iff.mp <| (Polynomial.map_eq_zero_iff
      (MvPolynomial.uniqueAlgEquiv (ZMod 2) (Fin 1)).injective).mp (heq h ▸ h0)), fun j hj ↦ ?_⟩
  have hcoeff : (toUniPoly h).coeff j = MvPolynomial.uniqueAlgEquiv (ZMod 2) (Fin 1)
      ((MvPolynomial.finSuccEquiv (ZMod 2) 1 h').coeff j) := by
    rw [heq h, Polynomial.coeff_map]; rfl
  have h1 : ((toUniPoly h).coeff j).natDegree ≤
      ((MvPolynomial.finSuccEquiv (ZMod 2) 1 h').coeff j).totalDegree :=
    hcoeff ▸ Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N _ ↦ by
      rw [MvPolynomial.coeff_uniqueAlgEquiv]; apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      rwa [show ∑ i ∈ (Finsupp.single (default : Fin 1) N).support,
        (Finsupp.single (default : Fin 1) N) i = N from
        (Finsupp.sum_single_index rfl :
          (Finsupp.single (default : Fin 1) N).sum (fun _ e ↦ e) = N)]
  exact (Nat.add_le_add_right h1 j).trans
    ((MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le h' j fun h0 ↦
      hj (by rw [hcoeff, h0, map_zero])).trans_eq (MvPolynomial.totalDegree_renameEquiv σ h))

private lemma periodic_linearRecPoly_coprime {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T)
    (hs : Function.Periodic s T) (hne : ∃ n, s n ≠ 0) :
    ∃ C P : PZ2, C.coeff 0 = 1 ∧ C.natDegree = linearComplexity s ∧
      (∀ j ≥ linearComplexity s, P.coeff j = 0) ∧ P.natDegree ≤ linearComplexity s - 1 ∧
      IsCoprime C P ∧ (C : PS2) * genSeries s + (P : PS2) = 0 := by
  set L := linearComplexity s
  have hseq := generatesLinearSeq_linearComplexity ⟨T, generatesLinearSeq_of_periodic hT hs⟩
  have hL1 : 1 ≤ L := by
    by_contra hL0; rw [show linearComplexity s = 0 by omega, generatesLinearSeq_iff] at hseq
    rcases hseq with ⟨_, hc⟩; rcases hne with ⟨n, hn⟩; exact hn (by simpa using hc n)
  obtain ⟨c, hc⟩ := generatesLinearSeq_iff.mp hseq
  have hc0 : c ⟨0, hL1⟩ = 1 := zmod2_eq1 fun hz ↦ by
    have hseq' : GeneratesLinearSeq s (L - 1) :=
      generatesLinearSeq_iff.mpr ⟨fun k ↦ c ⟨k.val + 1, by omega⟩, fun j ↦ by
        have hstep := hc (j + T - 1)
        rw [show j + T - 1 + L = j + (L - 1) + T by omega, hs (j + (L - 1))] at hstep
        obtain ⟨m, hm⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
        let f : Fin (m + 1) → ZMod 2 := fun k ↦ c ⟨k.val, by omega⟩ * s (j + T - 1 + k.val)
        have h1 := Fintype.sum_equiv (Fin.castOrderIso hm).toEquiv
          (fun k : Fin L ↦ c k * s (j + T - 1 + k.val)) f fun _ ↦ rfl
        have h2 := Fintype.sum_equiv (Fin.castOrderIso (by omega : m = L - 1)).toEquiv
          (fun k : Fin m ↦ f k.succ) (fun k ↦ c ⟨k.val + 1, by omega⟩ *
            s (j + T - 1 + (k.val + 1))) fun _ ↦ rfl
        rw [hstep, h1, Fin.sum_univ_succ, h2, show f 0 = c ⟨0, hL1⟩ * s (j + T - 1) from rfl,
          hz, zero_mul, zero_add]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [show j + T - 1 + (k.val + 1) = j + k.val + T by omega, hs (j + k.val)]⟩
    have := linearComplexity_le hseq'; omega
  obtain ⟨C, P, hCeq, hC0, hCdeg_le, hPvan, hlt, hge⟩ := exists_linearRec_trunc s c
  have hCdeg : C.natDegree = L := le_antisymm hCdeg_le <| Polynomial.le_natDegree_of_ne_zero
    (by dsimp [L] at hL1 ⊢; rw [hCeq, coeff_linearRecPoly]; simp [Nat.ne_of_gt hL1, hL1, hc0])
  have hCP : (C : PS2) * genSeries s + (P : PS2) = 0 := by
    ext n; rw [map_zero]; by_cases hnL : n < L
    exacts [hlt n hnL,
      by rw [show n = (n - L) + L by omega, hge, hc (n - L)]; exact zmod2_add_self _]
  have hPne : P ≠ 0 := fun hP0 ↦ by
    have hG0 := (mul_eq_zero.mp (by simpa [hP0] using hCP : (C : PS2) * genSeries s = 0)
      ).resolve_left (Polynomial.coe_eq_zero_iff.not.mpr (ne0_of_coeff0 hC0))
    rcases hne with ⟨n, hn⟩; exact hn (by rw [← coeff_genSeries s n, hG0, map_zero])
  let D := EuclideanDomain.gcd C P
  obtain ⟨C₁, hC₁⟩ := EuclideanDomain.gcd_dvd_left C P
  obtain ⟨P₁, hP₁⟩ := EuclideanDomain.gcd_dvd_right C P
  have hmul0 : D.coeff 0 * C₁.coeff 0 = 1 := by rw [← Polynomial.mul_coeff_zero, ← hC₁, hC0]
  obtain ⟨hD0, hC₁0⟩ : D.coeff 0 = 1 ∧ C₁.coeff 0 = 1 := by
    generalize D.coeff 0 = a at hmul0; generalize C₁.coeff 0 = b at hmul0
    revert a b hmul0; decide
  have hDne : D ≠ 0 := ne0_of_coeff0 hD0
  have := hC₁ ▸ Polynomial.natDegree_mul hDne (ne0_of_coeff0 hC₁0)
  have := hP₁ ▸ Polynomial.natDegree_mul hDne fun h0 ↦ hPne (by rw [hP₁, h0, mul_zero])
  have := natDeg_lt_le_sub hPvan hL1
  have hC₁P₁ : (C₁ : PS2) * genSeries s + (P₁ : PS2) = 0 := (mul_eq_zero.mp (by
    rw [mul_add, ← mul_assoc, ← Polynomial.coe_mul, ← Polynomial.coe_mul, ← hC₁, ← hP₁]
    exact hCP)).resolve_left (Polynomial.coe_eq_zero_iff.not.mpr hDne)
  have := linearComplexity_le <| generatesLinearSeq_iff.mpr
    ⟨fun k ↦ C₁.coeff (C₁.natDegree - k.val), fun i ↦ by
      have hci := congr_arg (psC (i + C₁.natDegree)) hC₁P₁
      have hC₁ps : (C₁ : PS2) =
          (linearRecPoly C₁.natDegree (fun k ↦ C₁.coeff (C₁.natDegree - k.val)) : PS2) :=
        congr_arg Polynomial.coeToPowerSeries.ringHom (eq_linearRecPoly hC₁0 le_rfl)
      rw [map_zero, map_add, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
        (by omega), add_zero, hC₁ps, coeff_linearRecPoly_mul_genSeries] at hci
      exact zmod2_eq_of_add0 hci⟩
  exact ⟨C, P, hC0, hCdeg, hPvan, by omega, ⟨EuclideanDomain.gcdA C P, EuclideanDomain.gcdB C P,
    by rw [mul_comm _ C, mul_comm _ P, ← EuclideanDomain.gcd_eq_gcd_ab C P]
       exact (Polynomial.eq_C_of_natDegree_eq_zero (by dsimp [D] at *; omega)).trans
         (by rw [hD0, map_one])⟩, hCP⟩

/-- For any nonzero `T`-periodic binary sequence `s` (`1 ≤ T`), `E(s) = L(s) + 1`. -/
theorem expansionComplexity_eq_linearComplexity_add_one_of_periodic
    {s : ℕ → ZMod 2} {T : ℕ} (hT : 1 ≤ T) (hs : Function.Periodic s T) (hne : ∃ n, s n ≠ 0) :
    expansionComplexity s = (linearComplexity s + 1 : ℕ∞) := by
  set L := linearComplexity s
  obtain ⟨C, P, hC0, hCdeg, hPvan, _, hcop, hCP⟩ := periodic_linearRecPoly_coprime hT hs hne
  refine le_antisymm ?_ ?_
  · rw [expansionComplexity_le_iff]; intro N _
    obtain ⟨h, hh0, hdeg, hvan⟩ :=
      witness_of_poly s hC0 hCdeg.le hPvan fun k _ ↦ by rw [hCP, map_zero]
    exact_mod_cast nthExpansionComplexity_le_of_witness hh0 hdeg hvan
  · set N₀ := L * L + L + 1; refine le_trans ?_ (le_expansionComplexity s (show 1 ≤ N₀ by omega))
    norm_cast; by_contra hlt
    have hne_init : ∃ i < N₀, s i ≠ 0 := by
      by_contra hall; push Not at hall
      obtain ⟨c, hc⟩ := generatesLinearSeq_iff.mp
        (generatesLinearSeq_linearComplexity ⟨T, generatesLinearSeq_of_periodic hT hs⟩)
      have hall_s (n : ℕ) : s n = 0 := by
        induction n using Nat.strong_induction_on with | ind n ih =>
        by_cases hnL : n < L
        exacts [hall n (by omega), by
          rw [show n = (n - L) + L by omega, hc (n - L)]
          exact Finset.sum_eq_zero fun k _ ↦ by rw [ih _ (by omega), mul_zero]]
      rcases hne with ⟨n, hn⟩; exact hn (hall_s n)
    obtain ⟨h, hh0, hdeg, hcoeff⟩ := exists_witness_nthExpansionComplexity hne_init
    obtain ⟨hH0, hHdeg⟩ := toUniPoly_props hh0; set H := toUniPoly h; set deg := H.natDegree
    have hdeg_le_L (j : ℕ) (hj : H.coeff j ≠ 0) : (H.coeff j).natDegree + j ≤ L :=
      (hHdeg j hj).trans (by omega)
    have hdeg_le : deg ≤ L := by
      have := hdeg_le_L deg (Polynomial.leadingCoeff_ne_zero.mpr hH0); omega
    let Q : PZ2 := ∑ j ∈ Finset.range (deg + 1), H.coeff j * P ^ j * C ^ (deg - j)
    have hQne : Q ≠ 0 := fun hQ0 ↦ by
      rcases eq_or_ne deg 0 with hdeg0 | _
      · simp only [Q, hdeg0, zero_add, Finset.sum_range_one, pow_zero, mul_one, tsub_zero] at hQ0
        exact Polynomial.leadingCoeff_ne_zero.mpr hH0
          (by rw [Polynomial.leadingCoeff, show H.natDegree = 0 from hdeg0]; exact hQ0)
      · have hsplit : (∑ j ∈ Finset.range deg, H.coeff j * P ^ j * C ^ (deg - j)) +
            H.coeff deg * P ^ deg = 0 := by simpa [Q, Finset.sum_range_succ, tsub_self] using hQ0
        have hdvd : C ∣ H.coeff deg := hcop.pow_right.dvd_of_dvd_mul_right (by
          rw [eq_neg_of_add_eq_zero_right hsplit]
          exact (Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_right
            (dvd_pow_self C (by have := Finset.mem_range.mp hj; omega)) _).neg_right)
        have hlead := Polynomial.leadingCoeff_ne_zero.mpr hH0
        have hC_monic : C.Monic :=
          zmod2_eq1 (Polynomial.leadingCoeff_ne_zero.mpr (ne0_of_coeff0 hC0))
        have := hC_monic.natDegree_le_of_dvd hlead hdvd
        have := hdeg_le_L deg hlead; dsimp [deg] at *; omega
    have hQdeg : Q.natDegree ≤ L * L + L :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ by
        by_cases hHj : H.coeff j = 0; · simp [hHj]
        have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); have := hdeg_le_L j hHj
        have := Polynomial.natDegree_pow_le (p := P) (n := j)
        have := Polynomial.natDegree_pow_le (p := C) (n := deg - j)
        have := Polynomial.natDegree_mul_le (p := H.coeff j * P ^ j) (q := C ^ (deg - j))
        have := Polynomial.natDegree_mul_le (p := H.coeff j) (q := P ^ j)
        have : j * L + (deg - j) * L = deg * L := by
          rw [← Nat.add_mul, show j + (deg - j) = deg by omega]
        nlinarith [Nat.mul_le_mul_right L hdeg_le,
          Nat.mul_le_mul_left j (show P.natDegree ≤ L by omega),
          Nat.mul_le_mul_left (deg - j) hCdeg.le]
    have hQps : (Q : PS2) = (C : PS2) ^ deg * mvEv s h := by
      rw [← eval_toUniPoly_genSeries s h, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
        Polynomial.natDegree_map_le : (Polynomial.map Polynomial.coeToPowerSeries.ringHom
          H).natDegree < deg + 1), Finset.mul_sum, show Q = _ from rfl,
        ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hPeq : (P : PS2) = (C : PS2) * genSeries s := by
        ext n; have hn := congr_arg (psC n) hCP
        rw [map_zero, map_add] at hn; exact (zmod2_eq_of_add0 hn).symm
      rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_mul,
        Polynomial.coe_pow, Polynomial.coe_pow, Polynomial.coeff_map,
        Polynomial.coeToPowerSeries.ringHom_apply, hPeq, mul_pow]
      let Hj : PS2 := (H.coeff j : PZ2); let Cp : PS2 := C
      rw [show Hj * (Cp ^ j * genSeries s ^ j) * Cp ^ (deg - j) =
            Cp ^ (j + (deg - j)) * (Hj * genSeries s ^ j) by rw [pow_add]; ring,
          show j + (deg - j) = deg by omega]
    exact Polynomial.leadingCoeff_ne_zero.mpr hQne (by
      rw [Polynomial.leadingCoeff, ← Polynomial.coeff_coe, hQps, PowerSeries.coeff_mul]
      exact Finset.sum_eq_zero fun x hx ↦ by
        have := Finset.mem_antidiagonal.mp hx; rw [hcoeff x.2 (by omega), mul_zero])

private lemma coeff_sq_zmod2 (F : PS2) (n : ℕ) :
    psC n (F ^ 2) = if Even n then psC (n / 2) F else 0 := by
  have hsum (k : ℕ) : ∑ x ∈ (Finset.antidiagonal k).filter (fun x ↦ x.1 ≠ x.2),
      psC x.1 F * psC x.2 F = 0 := Finset.sum_involution (fun x _ ↦ (x.2, x.1))
    (fun x _ ↦ by rw [mul_comm (psC x.2 F)]; exact zmod2_add_self _)
    (fun x hx _ heq ↦ (Finset.mem_filter.mp hx).2 (congr_arg Prod.fst heq).symm)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by
      have := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1; omega),
      Ne.symm (Finset.mem_filter.mp hx).2⟩) fun _ _ ↦ rfl
  rw [sq, PowerSeries.coeff_mul]; rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal (2 * m))
      (fun x ↦ x.1 ≠ x.2) (fun x ↦ psC x.1 F * psC x.2 F)
    have hdiag : (Finset.antidiagonal (2 * m)).filter (fun x ↦ ¬ x.1 ≠ x.2) = {(m, m)} := by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_antidiagonal, not_not,
        Finset.mem_singleton, Prod.mk.injEq]; omega
    rw [hsum, zero_add, hdiag, Finset.sum_singleton] at hsplit
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul m) h), show 2 * m / 2 = m by omega,
      ← hsplit]; generalize psC m F = a; revert a; decide
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_two_mul_add_one m)),
      ← hsum (2 * m + 1)]
    congr 1; ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_antidiagonal]; omega

private lemma coeff_pattern_functional_eq {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    psC n ((1 + PowerSeries.X) * genSeries (patternSeq k) ^ 2 + genSeries (patternSeq k)) =
      if (n + 1) % 2 ^ k = 0 then 1 else 0 := by
  set G := genSeries (patternSeq k)
  rw [show (1 + PowerSeries.X) * G ^ 2 + G = G ^ 2 + PowerSeries.X * G ^ 2 + G by ring,
    map_add, map_add]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hodd : (2 * m + 1) % 2 ^ k ≠ 0 := fun h0 ↦ by
      have := dvd_trans (dvd_pow_self 2 (by omega)) (Nat.dvd_of_mod_eq_zero h0); omega
    have hX : psC (2 * m) (PowerSeries.X * G ^ 2) = 0 := by
      rcases eq_or_ne m 0 with rfl | _; · simp
      rw [show 2 * m = (2 * (m - 1) + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
        coeff_sq_zmod2, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_two_mul_add_one _)]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hodd), coeff_sq_zmod2,
      ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul m) h), show 2 * m / 2 = m by omega,
      hX, add_zero, coeff_genSeries, coeff_genSeries, patternSeq_two_mul hk m]
    exact zmod2_add_self _
  · rw [coeff_sq_zmod2, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_two_mul_add_one m)),
      zero_add, PowerSeries.coeff_succ_X_mul, coeff_sq_zmod2,
      ite_eq_left_iff.mpr (fun h ↦ absurd (even_two_mul m) h), show 2 * m / 2 = m by omega,
      coeff_genSeries, coeff_genSeries, patternSeq_two_mul_add_one hk]
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', show k - 1 + 1 = k by omega]
    have hmod : (2 * m + 1 + 1) % 2 ^ k = 0 ↔ (m + 1) % 2 ^ (k - 1) = 0 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, hpow, Nat.mul_mod_mul_left]; omega
    simp only [hmod]; split_ifs
    exacts [by generalize patternSeq k m = a; revert a; decide, zmod2_add_self _]

/-- For every `1 ≤ k` and `N : ℕ`, `nthExpansionComplexity (patternSeq k) N ≤ 2 ^ k + 3`. -/
theorem nthExpansionComplexity_patternSeq_le {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    nthExpansionComplexity (patternSeq k) N ≤ 2 ^ k + 3 := by
  set G := genSeries (patternSeq k)
  let h : MV2 := (1 + mvX 0 ^ (2 ^ k)) * (1 + mvX 0) * mvX 1 ^ 2 +
    (1 + mvX 0 ^ (2 ^ k)) * mvX 1 + mvX 0 ^ (2 ^ k - 1)
  have h2k : 2 ≤ 2 ^ k := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hk
  have hh0 : h ≠ 0 := mvNeZero_of_eval_coeff1 <| by
    simp [h, zero_pow (by omega : 2 ^ k ≠ 0), zero_pow (by omega : 2 ^ k - 1 ≠ 0)]
  have hdeg : mvDeg h ≤ 2 ^ k + 3 := by
    have htX (n : ℕ) : mvDeg (1 + mvX 0 ^ n) ≤ n := (MvPolynomial.totalDegree_add _ _).trans
      (max_le (by simp) (by rw [MvPolynomial.totalDegree_X_pow]))
    have h1 := (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
      ((MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add (htX (2 ^ k)) (by simpa using htX 1)))
      (MvPolynomial.totalDegree_X_pow (R := ZMod 2) (1 : Fin 2) 2).le)
    have h2 := (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add (htX (2 ^ k)) (MvPolynomial.totalDegree_X (R := ZMod 2) (1 : Fin 2)).le)
    have := MvPolynomial.totalDegree_X_pow (R := ZMod 2) (0 : Fin 2) (2 ^ k - 1)
    exact (MvPolynomial.totalDegree_add _ _).trans <| max_le
      ((MvPolynomial.totalDegree_add _ _).trans <| max_le h1 (by omega)) (by omega)
  have hvan_all : mvEv (patternSeq k) h = 0 := by
    rw [show mvEv (patternSeq k) h = (1 + PowerSeries.X ^ (2 ^ k)) *
        ((1 + PowerSeries.X) * G ^ 2 + G) + PowerSeries.X ^ (2 ^ k - 1) by
      dsimp [h]; simp only [map_add, map_mul, map_pow, map_one, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring]
    ext n; rw [map_zero, map_add, PowerSeries.coeff_X_pow, add_mul, one_mul, map_add,
      PowerSeries.coeff_X_pow_mul' ((1 + PowerSeries.X) * G ^ 2 + G) (2 ^ k) n]
    by_cases hn : n < 2 ^ k
    · rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), add_zero, coeff_pattern_functional_eq hk n]
      have hiff : (n + 1) % 2 ^ k = 0 ↔ n = 2 ^ k - 1 := by
        rw [Nat.dvd_iff_mod_eq_zero.symm]
        exact ⟨fun hd ↦ Nat.le_antisymm (by omega) (Nat.sub_le_of_le_add (Nat.le_of_dvd
          (Nat.succ_pos n) hd)), fun he ↦ he ▸ by rw [Nat.sub_add_cancel (by omega)]⟩
      split_ifs with h1 h2 h3 <;> [exact zmod2_add_self 1; exact absurd (hiff.mp h1) h2;
        exact absurd (hiff.mpr h3) h1; exact zero_add 0]
    · rw [ite_eq_left_iff.mpr (fun _ ↦ by omega), ite_eq_right_iff.mpr (fun _ ↦ by omega),
        add_zero, coeff_pattern_functional_eq hk n, coeff_pattern_functional_eq hk (n - 2 ^ k),
        show (n - 2 ^ k + 1) % 2 ^ k = (n + 1) % 2 ^ k from by
          rw [show n + 1 = (n - 2 ^ k + 1) + 2 ^ k by omega, Nat.add_mod_right]]
      split_ifs <;> [exact zmod2_add_self 1; exact zero_add 0]
  exact nthExpansionComplexity_le_of_witness hh0 hdeg fun n _ ↦ by rw [hvan_all, map_zero]

/-- For every `1 ≤ k`, `expansionComplexity (patternSeq k) ≤ 2 ^ k + 3`. -/
theorem expansionComplexity_patternSeq_le {k : ℕ} (hk : 1 ≤ k) :
    expansionComplexity (patternSeq k) ≤ (2 ^ k + 3 : ℕ∞) := by
  rw [expansionComplexity_le_iff]; exact fun N _ ↦
    by exact_mod_cast nthExpansionComplexity_patternSeq_le hk N

private lemma le_moc_of_diff {s : ℕ → ZMod 2} {N : ℕ} (j m : ℕ) (hj : 0 < j) (hjm : j + m < N)
    (hw : ∀ u < m, s u = s (j + u)) (hne : s m ≠ s (j + m)) :
    m + 1 ≤ nthMaxOrderComplexity s N := by
  by_contra! hlt
  have h := (generatesPrefix_iff_windows_agree s N m).mp
    ((nthMaxOrderComplexity_le_iff s N m).mp (Nat.le_of_lt_succ hlt)) 0 j (by omega) hjm
    fun u hu ↦ by simpa using hw u hu
  exact hne (by simpa using h)

private lemma exists_dyadic_scale {a r₀ N : ℕ} (ha : 1 ≤ a) (hN : a * 2 ^ r₀ + 1 ≤ N) :
    ∃ r, r₀ ≤ r ∧ a * 2 ^ r + 1 ≤ N ∧ N ≤ a * 2 ^ (r + 1) := by
  induction N with | zero => omega | succ n ih =>
  by_cases hn : a * 2 ^ r₀ + 1 ≤ n
  · obtain ⟨r, hr0, _, _⟩ := ih hn; by_cases hle : n + 1 ≤ a * 2 ^ (r + 1)
    exacts [⟨r, hr0, by omega, hle⟩, ⟨r + 1, by omega, by omega, by
      rw [pow_succ 2]; nlinarith [Nat.one_le_pow (r + 1) 2 (by norm_num)]⟩]
  · exact ⟨r₀, le_rfl, by omega, by
      rw [pow_succ 2]; nlinarith [Nat.one_le_pow r₀ 2 (by norm_num)]⟩

/-- For `N > 5`, `nthMaxOrderComplexity (patternSeq 1) N > N / 5`. -/
theorem div_five_lt_nthMaxOrderComplexity_thueMorse {N : ℕ} (hN : 5 < N) :
    (N : ℝ) / 5 < (nthMaxOrderComplexity (patternSeq 1) N : ℝ) := by
  obtain ⟨r, _, _, hr2⟩ :=
    exists_dyadic_scale (a := 5) (r₀ := 0) (by omega) (show 5 * 2 ^ 0 + 1 ≤ N by simp; omega)
  set m := 2 ^ (r + 1); set j := 3 * 2 ^ r
  have hmoc : m + 1 ≤ nthMaxOrderComplexity (patternSeq 1) N :=
    le_moc_of_diff j m (by positivity) (by dsimp [j, m]; rw [pow_succ 2]; omega) (fun u hu ↦ by
      rw [patternSeq_one_eq_thueMorse, patternSeq_one_eq_thueMorse]; congr 1
      by_cases hlt : u < 2 ^ r
      · rw [show 3 * 2 ^ r + u = 2 ^ (r + 1) + (2 ^ r + u) by rw [pow_succ 2]; ring,
          TauCeti.thueMorse_two_pow_add (by rw [pow_succ 2]; omega),
          TauCeti.thueMorse_two_pow_add hlt, Bool.not_not]
      · set v := u - 2 ^ r
        have hv : v < 2 ^ r := by dsimp [m] at hu; rw [pow_succ 2] at hu; omega
        rw [show 3 * 2 ^ r + u = 2 ^ (r + 2) + v by rw [pow_succ 2, pow_succ 2]; omega,
          show u = 2 ^ r + v by omega, TauCeti.thueMorse_two_pow_add hv,
          TauCeti.thueMorse_two_pow_add <| hv.trans_le
            (pow_le_pow_right₀ (by norm_num) (by omega))])
      (by
        have h5 : TauCeti.thueMorse 5 = false := by
          rw [show (5 : ℕ) = 2 ^ 2 + 1 from rfl, TauCeti.thueMorse_two_pow_add (by norm_num),
            TauCeti.thueMorse_one, Bool.not_true]
        rw [show j + m = 2 ^ r * 5 by dsimp [j, m]; rw [pow_succ 2]; ring,
          patternSeq_one_eq_thueMorse, patternSeq_one_eq_thueMorse, TauCeti.thueMorse_two_pow,
          TauCeti.thueMorse_two_pow_mul, h5]; exact one_ne_zero)
  linarith [show (N : ℝ) ≤ 5 * (m : ℝ) from by exact_mod_cast hr2,
    show (m : ℝ) + 1 ≤ (nthMaxOrderComplexity (patternSeq 1) N : ℝ) from by exact_mod_cast hmoc]

/-- For `2 ≤ k` and `2 ^ (k + 3) - 7 ≤ N`, `M(patternSeq k, N) > N / 6`. -/
theorem div_six_lt_nthMaxOrderComplexity_patternSeq {k N : ℕ} (hk : 2 ≤ k)
    (hN : 2 ^ (k + 3) - 7 ≤ N) :
    (N : ℝ) / 6 < (nthMaxOrderComplexity (patternSeq k) N : ℝ) := by
  have h0lt (x : ℕ) (hx : x < 2 ^ k - 1) : patternSeq k x = 0 := by
    induction x using Nat.strong_induction_on with | ind x ih =>
    rcases eq_or_ne x 0 with rfl | hx0; · simp
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hmod : (x + 1) % 2 ^ k ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp [patternSeq_pos k (Nat.pos_of_ne_zero hx0), hmod,
      ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx0) (by norm_num)) (by omega)]
  have hsh (s n : ℕ) : patternSeq k (2 ^ (k - 1 + s) + n) - patternSeq k n =
      patternSeq k (2 ^ (k - 1) + n / 2 ^ s) - patternSeq k (n / 2 ^ s) := by
    induction s generalizing n with | zero => simp | succ s ih =>
    have hk1 : 1 ≤ k := by omega
    rw [show k - 1 + (s + 1) = k + s by omega, patternSeq_apply_of_one_le hk1 (2 ^ (k + s) + n),
      patternSeq_apply_of_one_le hk1 n,
      show (2 ^ (k + s) + n + 1) % 2 ^ k = (n + 1) % 2 ^ k from by
        rw [show 2 ^ (k + s) + n + 1 = n + 1 + 2 ^ s * 2 ^ k by rw [pow_add]; ring,
          Nat.add_mul_mod_self_right],
      show (2 ^ (k + s) + n) / 2 = 2 ^ (k - 1 + s) + n / 2 from by
        rw [show 2 ^ (k + s) = 2 ^ (k - 1 + s) * 2 by rw [← pow_succ]; congr 1; omega,
          Nat.add_comm, Nat.add_mul_div_right _ _ (by norm_num), Nat.add_comm]]
    split_ifs <;> simp [ih (n / 2), Nat.div_div_eq_div_mul, pow_succ, mul_comm]
  set d := 2 ^ (k - 1)
  have hd2 : 2 ≤ d := by
    simpa [d] using pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (show 1 ≤ k - 1 by omega)
  have h2k : 2 ^ k = 2 * d := by rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hk3 : (2 ^ k - 1) * 2 ^ 3 + 1 ≤ N := by
    have : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [pow_add]; ring
    rw [show (2 ^ 3 : ℕ) = 8 by norm_num, Nat.sub_mul, one_mul, mul_comm _ 8]; omega
  obtain ⟨s, _, _, hs_hi⟩ := exists_dyadic_scale (a := 2 ^ k - 1) (r₀ := 3) (by omega) hk3
  set j := 2 ^ (k - 1 + s); set m := (d - 1) * 2 ^ s
  have hjm : j + m < N := by
    have : j + m = (2 ^ k - 1) * 2 ^ s := by
      rw [show j = d * 2 ^ s by dsimp [j, d]; rw [pow_add], h2k, ← Nat.add_mul,
        show d + (d - 1) = 2 * d - 1 by omega]
    omega
  have hpk1 : patternSeq k (2 ^ k - 1) = 1 := by
    rw [patternSeq_pos k (by omega),
      show (2 ^ k - 1 + 1) % 2 ^ k = 0 from by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]]
    simp [h0lt ((2 ^ k - 1) / 2) (Nat.div_lt_self (by omega) (by norm_num))]
  have hmoc : m + 1 ≤ nthMaxOrderComplexity (patternSeq k) N :=
    le_moc_of_diff j m (by positivity) hjm (fun u hu ↦ by
      have hdiff := hsh s u
      have hdiv_lt : u / 2 ^ s < d - 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hu)
      rw [h0lt (u / 2 ^ s) (by omega),
        h0lt (2 ^ (k - 1) + u / 2 ^ s) (by dsimp [d] at *; omega), sub_self] at hdiff
      exact (sub_eq_zero.mp hdiff).symm)
      (fun heq ↦ by
        have hdiff_m := hsh s m
        rw [show m / 2 ^ s = d - 1 from Nat.mul_div_cancel (d - 1) (by positivity)] at hdiff_m
        change patternSeq k (j + m) - patternSeq k m =
          patternSeq k (d + (d - 1)) - patternSeq k (d - 1) at hdiff_m
        rw [← heq, sub_self, show d + (d - 1) = 2 ^ k - 1 by omega, hpk1,
          h0lt _ (by omega), sub_zero] at hdiff_m; exact zero_ne_one hdiff_m)
  have hN_le_6m : N ≤ 6 * m := by
    have : (2 ^ k - 1) * 2 ^ (s + 1) = (4 * d - 2) * 2 ^ s := by
      rw [h2k, pow_succ, ← mul_assoc, Nat.sub_mul, one_mul, Nat.sub_mul,
        show 2 * d * 2 ^ s * 2 = 4 * d * 2 ^ s by ring, show 2 ^ s * 2 = 2 * 2 ^ s by ring,
        ← Nat.sub_mul]
    have : 6 * m = (6 * d - 6) * 2 ^ s := by
      dsimp [m]; rw [← mul_assoc, Nat.mul_sub_left_distrib, mul_one]
    have := Nat.mul_le_mul_right (2 ^ s) (show 4 * d - 2 ≤ 6 * d - 6 by omega); omega
  linarith [show (N : ℝ) ≤ 6 * (m : ℝ) from by exact_mod_cast hN_le_6m,
    show (m : ℝ) + 1 ≤ (nthMaxOrderComplexity (patternSeq k) N : ℝ) from by exact_mod_cast hmoc]

end Papers.arxiv_2309_12769
