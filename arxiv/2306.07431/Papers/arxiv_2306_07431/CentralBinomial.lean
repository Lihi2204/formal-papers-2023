module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Deformed Newton's
   $(s,t)$-Binomial Series and Generating Functions of Generalized Central Binomial Coefficients
   and Generalized Catalan Numbers", arXiv:2306.07431 (v1), https://arxiv.org/abs/2306.07431.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07431.DeformedBinomial
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Central $(s,t)$-Binomial Coefficients and Auxiliary Functions

This module formalizes Section 4 (`def_ln` and Propositions 4–6, lines 580–667) of Ronald Orozco
López, *Deformed Newton's $(s,t)$-Binomial Series and Generating Functions of Generalized Central
Binomial Coefficients and Generalized Catalan Numbers* (`arXiv:2306.07431v1`), under standard
Lean axioms.

## Main declarations

- `centralAuxL`, `centralAuxL_def`, `centralAuxL_zero`, `centralAuxL_eq_pqAddPow`: the auxiliary
  function $L_n(s,t)$ (`def_ln`), its zero evaluation, and its post-quantum product formula.
- `centralAuxL_q_analog`, `centralAuxL_tendsto_two_neg_one`: the $q$-analog specialization
  $L_n(1+q, -q)$ via `TauCeti.qPochhammer` and its $q \to 1^-$ limit $L_n(1+q, -q) \to 1$.
- `centralAuxL_succ`: one-step recurrence for $L_n(s,t)$ (Proposition 4).
- `fibonomial_half`, `fibonomial_neg_half`: half-integer fibonomial identities
  $\fibonomial{1/2}{n}_{s,t}$ and $\fibonomial{-1/2}{n}_{s,t}$ (Propositions 5 and 6).
- `fibonomial_half_and_neg_half_witness`: simultaneous verification of all standing hypotheses at
  $(s, t) = (3, -2)$ showing non-vacuity of Propositions 5 and 6.

## Source correspondence

- Section 4 (`def_ln`, lines 585–598): `centralAuxL`, `centralAuxL_def`, `centralAuxL_zero`,
  `centralAuxL_eq_pqAddPow`, `centralAuxL_q_analog`, `centralAuxL_tendsto_two_neg_one`.
- Section 4, Proposition 4 (line 602): `centralAuxL_succ`.
- Section 4, Proposition 5 (`prop_bino_(1/2)`, line 617): `fibonomial_half`.
- Section 4, Proposition 6 (`prop_bino_(-1/2)`, line 653): `fibonomial_neg_half`.
-/

namespace Papers.arxiv_2306_07431

open Filter Topology

public section

/-! ### Private Algebraic and Analytic Helpers -/

private lemma prod_cpow_eq_cpow_sum_aux {z : ℂ} (hz : z ≠ 0) (f : ℕ → ℂ) :
    ∀ m : ℕ, (∏ i ∈ Finset.range m, z ^ f i) = z ^ (∑ i ∈ Finset.range m, f i)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.prod_range_succ, Finset.sum_range_succ,
      prod_cpow_eq_cpow_sum_aux hz f k, Complex.cpow_add _ _ hz]

private lemma genFibFactorial_ne_zero {s t : ℂ}
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0) : ∀ m : ℕ, genFibFactorial s t m ≠ 0
  | 0 => by simp
  | j + 1 => by
    rw [genFibFactorial_succ]
    exact mul_ne_zero (genFibFactorial_ne_zero hfk j)
      (by simpa [Nat.cast_succ] using hfk (j + 1) (by omega))

private lemma genLucasFactorial_ne_zero {s t : ℂ}
    (hlk : ∀ k : ℕ, 1 ≤ k → genLucas s t k ≠ 0) : ∀ m : ℕ, genLucasFactorial s t m ≠ 0
  | 0 => by simp
  | j + 1 => by
    rw [genLucasFactorial_succ]
    exact mul_ne_zero (genLucasFactorial_ne_zero hlk j)
      (by simpa [Nat.cast_succ] using hlk (j + 1) (by omega))

private lemma genFibFactorial_two_mul (s t : ℂ) : ∀ k : ℕ,
    genFibFactorial s t (2 * k) =
      (∏ i ∈ Finset.range k, genFib s t (2 * i + 1)) *
        genFibFactorial s t k * genLucasFactorial s t k
  | 0 => by simp
  | m + 1 => by
    have hdbl : genFib s t (((2 * m + 1 : ℕ) : ℂ) + 1) =
        genFib s t (m + 1) * genLucas s t (m + 1) := by
      rw [show (((2 * m + 1 : ℕ) : ℂ) + 1) = 2 * ((m : ℂ) + 1) by push_cast; ring,
        ← genFib_mul_genLucas]
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, genFibFactorial_succ,
      genFibFactorial_succ, genFibFactorial_two_mul s t m, Finset.prod_range_succ,
      genFibFactorial_succ, genLucasFactorial_succ, hdbl]
    push_cast
    ring

private lemma neg_half_shift_prod {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (harg : -Real.pi < (phi s t).arg + (phi' s t).arg ∧
      (phi s t).arg + (phi' s t).arg ≤ Real.pi)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0) (m : ℕ)
    (hden : deformedBinomPow s t (phi s t) (phi' s t)
      (phi s t ^ ((1 : ℂ) / 2)) (phi' s t ^ ((1 : ℂ) / 2)) m ≠ 0) :
    (∏ i ∈ Finset.range m, genFib s t (-(((2 * i + 1 : ℕ) : ℂ) / 2))) =
      (-1 : ℂ) ^ m * (-t) ^ (-((m : ℂ) ^ 2 / 2)) *
        ((∏ i ∈ Finset.range m, genFib s t (2 * i + 1)) /
          deformedBinomPow s t (phi s t) (phi' s t)
            (phi s t ^ ((1 : ℂ) / 2)) (phi' s t ^ ((1 : ℂ) / 2)) m) := by
  have hodd : (∑ i ∈ Finset.range m, -(((2 * i + 1 : ℕ) : ℂ) / 2)) = -((m : ℂ) ^ 2 / 2) := by
    clear hden
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hterm : ∀ i ∈ Finset.range m, genFib s t (-(((2 * i + 1 : ℕ) : ℂ) / 2)) =
      (-1 : ℂ) * (-t) ^ (-(((2 * i + 1 : ℕ) : ℂ) / 2)) *
        genFib s t (((2 * i + 1 : ℕ) : ℂ) / 2) := fun i _ => by
    rw [genFib_neg ht harg]
    ring
  have hpq : deformedBinomPow s t (phi s t) (phi' s t)
      (phi s t ^ ((1 : ℂ) / 2)) (phi' s t ^ ((1 : ℂ) / 2)) m =
      ∏ i ∈ Finset.range m, genLucas s t (((2 * i + 1 : ℕ) : ℂ) / 2) := by
    rw [deformedAddBinomPow_phi_eq_pqAddPow ht hd hfk, pqAddPow_def]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [genLucas_def, show (((2 * i + 1 : ℕ) : ℂ) / 2) = (i : ℂ) + 1 / 2 by push_cast; ring,
      Complex.cpow_add _ _ (phi_ne_zero s ht), Complex.cpow_add _ _ (phi'_ne_zero s ht),
      Complex.cpow_natCast, Complex.cpow_natCast]
  have hhalf : (∏ i ∈ Finset.range m, genFib s t (((2 * i + 1 : ℕ) : ℂ) / 2)) =
      (∏ i ∈ Finset.range m, genFib s t (2 * i + 1)) /
        deformedBinomPow s t (phi s t) (phi' s t)
          (phi s t ^ ((1 : ℂ) / 2)) (phi' s t ^ ((1 : ℂ) / 2)) m := by
    refine eq_div_of_mul_eq hden ?_
    rw [hpq, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [genFib_mul_genLucas]
      congr 1
      push_cast
      ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range,
    prod_cpow_eq_cpow_sum_aux (neg_ne_zero.mpr ht) _ m, hodd, hhalf]

private lemma continuousAt_qPochhammer (a q : ℝ → ℂ) (ha : ContinuousAt a 1)
    (hq : ContinuousAt q 1) :
    ∀ n : ℕ, ContinuousAt (fun x => TauCeti.qPochhammer (a x) (q x) n) 1
  | 0 => by simp [continuousAt_const]
  | k + 1 => by
    simp_rw [TauCeti.qPochhammer_succ]
    exact (continuousAt_qPochhammer a q ha hq k).mul
      (continuousAt_const.sub (ha.mul (hq.pow k)))

/-! ### Section 4: The Auxiliary Function $L_n(s,t)$ and Central Identities -/

/-- The auxiliary function $L_n(s,t)$ (`def_ln`, line 588). -/
noncomputable def centralAuxL (s t : ℂ) (n : ℕ) : ℂ :=
  (-t) ^ (-((n : ℂ) ^ 2 / 2)) * (4 : ℂ) ^ n /
    (genLucasFactorial s t n *
      deformedBinomPow s t (phi s t) (phi' s t)
        (phi s t ^ ((1 : ℂ) / 2)) (phi' s t ^ ((1 : ℂ) / 2)) n)

lemma centralAuxL_def (s t : ℂ) (n : ℕ) :
    centralAuxL s t n =
      (-t) ^ (-((n : ℂ) ^ 2 / 2)) * (4 : ℂ) ^ n /
        (genLucasFactorial s t n *
          deformedBinomPow s t (phi s t) (phi' s t)
            (phi s t ^ ((1 : ℂ) / 2)) (phi' s t ^ ((1 : ℂ) / 2)) n) := by rfl

@[simp]
theorem centralAuxL_zero (s t : ℂ) : centralAuxL s t 0 = 1 := by
  simp [centralAuxL_def, deformedBinomPow_zero]

/-- Product representation of $L_n(s,t)$ in terms of `pqAddPow`. -/
theorem centralAuxL_eq_pqAddPow {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0) (n : ℕ) :
    centralAuxL s t n =
      (-t) ^ (-((n : ℂ) ^ 2 / 2)) * (4 : ℂ) ^ n /
        (genLucasFactorial s t n *
          pqAddPow (phi s t) (phi' s t)
            (phi s t ^ ((1 : ℂ) / 2)) (phi' s t ^ ((1 : ℂ) / 2)) n) := by
  rw [centralAuxL_def, deformedAddBinomPow_phi_eq_pqAddPow ht hd hfk]

/-- The $q$-analog specialization $L_n(q) \equiv L_n(1+q, -q)$ (line 597) for $0 < q < 1$,
expressed via `TauCeti.qPochhammer`. -/
theorem centralAuxL_q_analog {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    centralAuxL (1 + q) (-q) n =
      (q : ℂ) ^ (-((n : ℂ) ^ 2 / 2)) * (4 : ℂ) ^ n /
        (TauCeti.qPochhammer (-q : ℂ) q n *
          TauCeti.qPochhammer (-((q : ℂ) ^ ((1 : ℂ) / 2))) q n) := by
  have ht : (-(q : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hq0.ne')
  have hdisc : (1 + (q : ℂ)) ^ 2 + 4 * (-(q : ℂ)) = (((1 - q) ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have hd : (1 + (q : ℂ)) ^ 2 + 4 * (-(q : ℂ)) ≠ 0 := by
    rw [hdisc]
    exact Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (sub_pos.mpr hq1)).ne'
  have hsqrt : ((1 + (q : ℂ)) ^ 2 + 4 * (-(q : ℂ))) ^ ((1 : ℂ) / 2) = 1 - (q : ℂ) := by
    have hr : (((1 - q) ^ 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) =
        (((1 - q) ^ 2 : ℝ) ^ ((1 : ℝ) / 2) : ℝ) := by
      rw [Complex.ofReal_cpow (sq_nonneg _)]
      norm_num
    rw [hdisc, hr, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith)]
    push_cast
    rfl
  have hφ : phi (1 + q) (-q) = 1 := by
    simp only [phi_def, hsqrt]
    ring
  have hφ' : phi' (1 + q) (-q) = q := by
    simp only [phi'_def, hsqrt]
    ring
  have hfk : ∀ k : ℕ, 1 ≤ k → genFib (1 + q) (-q) k ≠ 0 := fun k hk => by
    rw [genFib_def, hφ, hφ', Complex.one_cpow, Complex.cpow_natCast]
    refine div_ne_zero (fun h0 => ?_) (fun h0 => ?_)
    · have h1 : q ^ k = 1 :=
        Complex.ofReal_injective (by push_cast; exact (sub_eq_zero.mp h0).symm)
      linarith [pow_lt_one₀ hq0.le hq1 (show k ≠ 0 by omega)]
    · linarith [Complex.ofReal_injective (sub_eq_zero.mp h0).symm]
  rw [centralAuxL_eq_pqAddPow ht hd hfk, hφ, hφ', Complex.one_cpow]
  have hluc : genLucasFactorial (1 + q) (-q) n = TauCeti.qPochhammer (-q : ℂ) q n := by
    simp only [genLucasFactorial_def, TauCeti.qPochhammer_def, genLucas_def, hφ, hφ']
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Complex.one_cpow, show ((j : ℂ) + 1) = ((j + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_natCast, pow_succ']
    ring
  have hpq : pqAddPow 1 q 1 ((q : ℂ) ^ ((1 : ℂ) / 2)) n =
      TauCeti.qPochhammer (-((q : ℂ) ^ ((1 : ℂ) / 2))) q n := by
    simp only [pqAddPow_def, TauCeti.qPochhammer_def, one_pow, one_mul]
    exact Finset.prod_congr rfl fun j _ => by ring
  rw [hluc, hpq]
  simp only [neg_neg]

/-- Limiting classical specialization $(s,t) = (1+q, -q) \to (2,-1)$ as $q \to 1^-$
(line 593): $L_n(1+q, -q) \to 1$. -/
theorem centralAuxL_tendsto_two_neg_one (n : ℕ) :
    Tendsto (fun q : ℝ => centralAuxL (1 + q) (-q) n)
      (nhdsWithin 1 (Set.Ioo 0 1)) (nhds 1) := by
  let g : ℝ → ℂ := fun q => (q : ℂ) ^ (-((n : ℂ) ^ 2 / 2)) * (4 : ℂ) ^ n /
    (TauCeti.qPochhammer (-q : ℂ) q n *
      TauCeti.qPochhammer (-((q : ℂ) ^ ((1 : ℂ) / 2))) q n)
  have hev : (fun q : ℝ => centralAuxL (1 + q) (-q) n) =ᶠ[nhdsWithin 1 (Set.Ioo 0 1)] g := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact centralAuxL_q_analog hq.1 hq.2 n
  have hofReal : ContinuousAt (fun q : ℝ => (q : ℂ)) 1 := Complex.continuous_ofReal.continuousAt
  have hden1 : TauCeti.qPochhammer (-(1 : ℂ)) 1 n = (2 : ℂ) ^ n := by
    rw [TauCeti.qPochhammer_one_right]
    norm_num
  have hden_ne : TauCeti.qPochhammer (-(1 : ℂ)) 1 n *
      TauCeti.qPochhammer (-((1 : ℂ) ^ ((1 : ℂ) / 2))) 1 n ≠ 0 := by
    rw [Complex.one_cpow, hden1]
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) (pow_ne_zero n (by norm_num))
  have hcont : ContinuousAt g 1 :=
    ((Complex.continuousAt_ofReal_cpow_const 1 _ (Or.inr one_ne_zero)).mul continuousAt_const).div
      ((continuousAt_qPochhammer _ _ hofReal.neg hofReal n).mul
        (continuousAt_qPochhammer _ _
          (Complex.continuousAt_ofReal_cpow_const 1 _ (Or.inr one_ne_zero)).neg hofReal n))
      hden_ne
  have hval : g 1 = 1 := by
    dsimp only [g]
    rw [Complex.ofReal_one, Complex.one_cpow, Complex.one_cpow, hden1, one_mul, ← mul_pow]
    norm_num
  rw [tendsto_congr' hev, ← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Proposition 4 (line 602): one-step recurrence for $L_n(s,t)$. -/
theorem centralAuxL_succ {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0) (n : ℕ) :
    centralAuxL s t (n + 1) =
      (4 * (-t) ^ (-((n : ℂ) + 1 / 2)) /
        (genLucas s t (n + 1) *
          (phi s t ^ ((n : ℂ) + 1 / 2) + phi' s t ^ ((n : ℂ) + 1 / 2)))) *
        centralAuxL s t n := by
  have hpq_succ : pqAddPow (phi s t) (phi' s t)
      (phi s t ^ ((1 : ℂ) / 2)) (phi' s t ^ ((1 : ℂ) / 2)) (n + 1) =
      pqAddPow (phi s t) (phi' s t)
        (phi s t ^ ((1 : ℂ) / 2)) (phi' s t ^ ((1 : ℂ) / 2)) n *
        (phi s t ^ ((n : ℂ) + 1 / 2) + phi' s t ^ ((n : ℂ) + 1 / 2)) := by
    simp only [pqAddPow_def, Finset.prod_range_succ, ← Complex.cpow_natCast,
      ← Complex.cpow_add _ _ (phi_ne_zero s ht), ← Complex.cpow_add _ _ (phi'_ne_zero s ht)]
  rw [centralAuxL_eq_pqAddPow ht hd hfk (n + 1), centralAuxL_eq_pqAddPow ht hd hfk n,
    show -(((n + 1 : ℕ) : ℂ) ^ 2 / 2) = -((n : ℂ) + 1 / 2) + -((n : ℂ) ^ 2 / 2) by
      push_cast; ring,
    Complex.cpow_add _ _ (neg_ne_zero.mpr ht), pow_succ', genLucasFactorial_succ, hpq_succ]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Proposition 5 (`prop_bino_(1/2)`, line 617): $\fibonomial{1/2}{n}_{s,t}$ for $n \ge 1$. -/
theorem fibonomial_half {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (harg : -Real.pi < (phi s t).arg + (phi' s t).arg ∧
      (phi s t).arg + (phi' s t).arg ≤ Real.pi)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0)
    (hlk : ∀ k : ℕ, 1 ≤ k → genLucas s t k ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hden : deformedBinomPow s t (phi s t) (phi' s t)
      (phi s t ^ ((1 : ℂ) / 2)) (phi' s t ^ ((1 : ℂ) / 2)) (n - 1) ≠ 0) :
    fibonomial s t ((1 : ℂ) / 2) n =
      genFib s t ((1 : ℂ) / 2) * fibonomial s t (2 * n) n *
        ((-1 : ℂ) ^ (n + 1) /
          ((4 : ℂ) ^ (n - 1) * genLucas s t n * genFib s t (2 * n - 1))) *
        centralAuxL s t (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at hden ⊢
  have hshift : (∏ i ∈ Finset.range m, genFib s t ((1 : ℂ) / 2 - ((i + 1 : ℕ) : ℂ))) =
      ∏ i ∈ Finset.range m, genFib s t (-(((2 * i + 1 : ℕ) : ℂ) / 2)) :=
    Finset.prod_congr rfl fun i _ => by congr 1; push_cast; ring
  have hnum : (∏ j ∈ Finset.range (m + 1), genFib s t ((1 : ℂ) / 2 - j)) =
      genFib s t ((1 : ℂ) / 2) * (-1 : ℂ) ^ m * (-t) ^ (-((m : ℂ) ^ 2 / 2)) *
        ((∏ i ∈ Finset.range m, genFib s t (2 * i + 1)) /
          deformedBinomPow s t (phi s t) (phi' s t)
            (phi s t ^ ((1 : ℂ) / 2)) (phi' s t ^ ((1 : ℂ) / 2)) m) := by
    rw [Finset.prod_range_succ', hshift, neg_half_shift_prod ht hd harg hfk m hden]
    simp only [Nat.cast_zero, sub_zero]
    ring
  have hsub_binom : 2 * (m + 1) - (m + 1) = m + 1 := by omega
  have hbinom : fibonomial s t (2 * ((m + 1 : ℕ) : ℂ)) (m + 1) =
      ((∏ i ∈ Finset.range m, genFib s t (2 * i + 1)) * genFib s t (2 * m + 1) *
        genLucasFactorial s t m * genLucas s t (m + 1)) / genFibFactorial s t (m + 1) := by
    rw [show (2 : ℂ) * ((m + 1 : ℕ) : ℂ) = ((2 * (m + 1) : ℕ) : ℂ) by push_cast; ring,
      fibonomial_nat_eq_div (n := 2 * (m + 1)) (k := m + 1) (by omega)
        (by rw [hsub_binom]; exact genFibFactorial_ne_zero hfk _),
      hsub_binom, genFibFactorial_two_mul, Finset.prod_range_succ, genLucasFactorial_succ]
    field_simp [genFibFactorial_ne_zero hfk (m + 1)]
  rw [fibonomial_def, hnum, show (-1 : ℂ) ^ (m + 1 + 1) = (-1 : ℂ) ^ m by
    rw [pow_succ, pow_succ]; ring, centralAuxL_def, hbinom,
    show (2 * ((m + 1 : ℕ) : ℂ) - 1) = 2 * (m : ℂ) + 1 by push_cast; ring]
  have hf2m1 : genFib s t (2 * (m : ℂ) + 1) ≠ 0 := by
    have h1 := hfk (2 * m + 1) (by omega)
    push_cast at h1
    exact h1
  field_simp [genFibFactorial_ne_zero hfk (m + 1), genLucasFactorial_ne_zero hlk m,
    show genLucas s t ((m : ℂ) + 1) ≠ 0 from by
      simpa [Nat.cast_succ] using hlk (m + 1) (by omega),
    hf2m1, pow_ne_zero m (by norm_num : (4 : ℂ) ≠ 0), hden]
  push_cast
  rfl

/-- Proposition 6 (`prop_bino_(-1/2)`, line 653): formula for $\fibonomial{-1/2}{n}_{s,t}$. -/
theorem fibonomial_neg_half {s t : ℂ} (ht : t ≠ 0) (hd : s ^ 2 + 4 * t ≠ 0)
    (harg : -Real.pi < (phi s t).arg + (phi' s t).arg ∧
      (phi s t).arg + (phi' s t).arg ≤ Real.pi)
    (hfk : ∀ k : ℕ, 1 ≤ k → genFib s t k ≠ 0)
    (hlk : ∀ k : ℕ, 1 ≤ k → genLucas s t k ≠ 0) (n : ℕ)
    (hden : deformedBinomPow s t (phi s t) (phi' s t)
      (phi s t ^ ((1 : ℂ) / 2)) (phi' s t ^ ((1 : ℂ) / 2)) n ≠ 0) :
    fibonomial s t (-(1 : ℂ) / 2) n =
      (-1 : ℂ) ^ n / (4 : ℂ) ^ n * fibonomial s t (2 * n) n * centralAuxL s t n := by
  have hshift : (∏ j ∈ Finset.range n, genFib s t (-(1 : ℂ) / 2 - j)) =
      ∏ i ∈ Finset.range n, genFib s t (-(((2 * i + 1 : ℕ) : ℂ) / 2)) :=
    Finset.prod_congr rfl fun i _ => by congr 1; push_cast; ring
  have hsub_binom : 2 * n - n = n := by omega
  have hbinom : fibonomial s t (2 * n) n =
      ((∏ i ∈ Finset.range n, genFib s t (2 * i + 1)) * genLucasFactorial s t n) /
        genFibFactorial s t n := by
    rw [show (2 : ℂ) * (n : ℂ) = ((2 * n : ℕ) : ℂ) by push_cast; rfl,
      fibonomial_nat_eq_div (n := 2 * n) (k := n) (by omega)
        (by rw [hsub_binom]; exact genFibFactorial_ne_zero hfk n),
      hsub_binom, genFibFactorial_two_mul]
    field_simp [genFibFactorial_ne_zero hfk n]
  rw [fibonomial_def, hshift, neg_half_shift_prod ht hd harg hfk n hden, hbinom, centralAuxL_def]
  field_simp [genFibFactorial_ne_zero hfk n, genLucasFactorial_ne_zero hlk n,
    pow_ne_zero n (by norm_num : (4 : ℂ) ≠ 0), hden]

/-! ### Joint Non-Vacuity Witness at $(s, t) = (3, -2)$ -/

/-- Joint non-vacuity witness at $(s, t) = (3, -2)$ (Mersenne parameters $\varphi = 2$,
$\varphi' = 1$) discharging every standing hypothesis of Propositions 5 and 6 simultaneously. -/
theorem fibonomial_half_and_neg_half_witness :
    ((-2 : ℂ) ≠ 0) ∧
    ((3 : ℂ) ^ 2 + 4 * (-2 : ℂ) ≠ 0) ∧
    (-Real.pi < (phi 3 (-2)).arg + (phi' 3 (-2)).arg ∧
      (phi 3 (-2)).arg + (phi' 3 (-2)).arg ≤ Real.pi) ∧
    (∀ k : ℕ, 1 ≤ k → genFib 3 (-2) k ≠ 0) ∧
    (∀ k : ℕ, 1 ≤ k → genLucas 3 (-2) k ≠ 0) ∧
    (∀ n : ℕ,
      deformedBinomPow 3 (-2) (phi 3 (-2)) (phi' 3 (-2))
        (phi 3 (-2) ^ ((1 : ℂ) / 2)) (phi' 3 (-2) ^ ((1 : ℂ) / 2)) n ≠ 0) ∧
    (∀ n : ℕ,
      pqAddPow (phi 3 (-2)) (phi' 3 (-2))
        (phi 3 (-2) ^ ((1 : ℂ) / 2)) (phi' 3 (-2) ^ ((1 : ℂ) / 2)) n ≠ 0) := by
  have ht : (-2 : ℂ) ≠ 0 := by norm_num
  have hd : (3 : ℂ) ^ 2 + 4 * (-2 : ℂ) ≠ 0 := by norm_num
  have hdisc : (3 : ℂ) ^ 2 + 4 * (-2 : ℂ) = 1 := by norm_num
  have hφ : phi 3 (-2) = 2 := by
    simp only [phi_def, hdisc, Complex.one_cpow]
    norm_num
  have hφ' : phi' 3 (-2) = 1 := by
    simp only [phi'_def, hdisc, Complex.one_cpow]
    norm_num
  have harg : -Real.pi < (phi 3 (-2)).arg + (phi' 3 (-2)).arg ∧
      (phi 3 (-2)).arg + (phi' 3 (-2)).arg ≤ Real.pi := by
    rw [hφ, hφ', Complex.arg_one, add_zero]
    have harg2 : (2 : ℂ).arg = 0 := by simp
    rw [harg2]
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  have hfk : ∀ k : ℕ, 1 ≤ k → genFib 3 (-2) k ≠ 0 := by
    intro k hk
    rw [genFib_def, hφ, hφ', Complex.cpow_natCast, Complex.cpow_natCast, one_pow]
    refine div_ne_zero ?_ (by norm_num)
    have hgt : 1 < (2 : ℕ) ^ k := Nat.one_lt_pow (by omega) (by norm_num)
    intro h0
    have hnat : (2 : ℕ) ^ k = 1 := by exact_mod_cast sub_eq_zero.mp h0
    omega
  have hlk : ∀ k : ℕ, 1 ≤ k → genLucas 3 (-2) k ≠ 0 := by
    intro k _
    rw [genLucas_def, hφ, hφ', Complex.cpow_natCast, Complex.cpow_natCast, one_pow]
    intro h0
    have hnat : (2 : ℕ) ^ k + 1 = 0 := by exact_mod_cast h0
    exact Nat.succ_ne_zero _ hnat
  have hpq : ∀ n : ℕ,
      pqAddPow (phi 3 (-2)) (phi' 3 (-2))
        (phi 3 (-2) ^ ((1 : ℂ) / 2)) (phi' 3 (-2) ^ ((1 : ℂ) / 2)) n ≠ 0 := by
    intro n
    rw [pqAddPow_def, hφ, hφ', Complex.one_cpow]
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    have h2 : ((2 : ℂ) ^ ((1 : ℂ) / 2)) = ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]
      norm_num
    rw [h2, one_pow, mul_one]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k * Real.sqrt 2 + 1 := by positivity
    intro h0
    have hreal : (2 : ℝ) ^ k * Real.sqrt 2 + 1 = 0 := by
      apply Complex.ofReal_injective
      simpa using h0
    linarith
  have hden : ∀ n : ℕ,
      deformedBinomPow 3 (-2) (phi 3 (-2)) (phi' 3 (-2))
        (phi 3 (-2) ^ ((1 : ℂ) / 2)) (phi' 3 (-2) ^ ((1 : ℂ) / 2)) n ≠ 0 := fun n => by
    rw [deformedAddBinomPow_phi_eq_pqAddPow ht hd hfk]
    exact hpq n
  exact ⟨ht, hd, harg, hfk, hlk, hden, hpq⟩

/-- Non-vacuous specialization of Proposition 5 (`fibonomial_half`) at $(s, t) = (3, -2)$. -/
theorem fibonomial_half_three_neg_two {n : ℕ} (hn : 1 ≤ n) :
    fibonomial 3 (-2) ((1 : ℂ) / 2) n =
      genFib 3 (-2) ((1 : ℂ) / 2) * fibonomial 3 (-2) (2 * n) n *
        ((-1 : ℂ) ^ (n + 1) /
          ((4 : ℂ) ^ (n - 1) * genLucas 3 (-2) n * genFib 3 (-2) (2 * n - 1))) *
        centralAuxL 3 (-2) (n - 1) := by
  obtain ⟨ht, hd, harg, hfk, hlk, hden, _⟩ := fibonomial_half_and_neg_half_witness
  exact fibonomial_half ht hd harg hfk hlk hn (hden (n - 1))

/-- Non-vacuous specialization of Proposition 6 (`fibonomial_neg_half`) at $(s, t) = (3, -2)$. -/
theorem fibonomial_neg_half_three_neg_two (n : ℕ) :
    fibonomial 3 (-2) (-(1 : ℂ) / 2) n =
      (-1 : ℂ) ^ n / (4 : ℂ) ^ n * fibonomial 3 (-2) (2 * n) n * centralAuxL 3 (-2) n := by
  obtain ⟨ht, hd, harg, hfk, hlk, hden, _⟩ := fibonomial_half_and_neg_half_witness
  exact fibonomial_neg_half ht hd harg hfk hlk n (hden n)

end

end Papers.arxiv_2306_07431
