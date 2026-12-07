module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, "Combinatorial proofs
   of theorems of Merca on the sum of different parts congruent to $r$ modulo $m$ in all
   partitions of $n$", arXiv:2303.06764v2 (arXiv:2303.06764), https://arxiv.org/abs/2303.06764v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Cauchy's $q$-Binomial Theorem in Formal Power Series Rings

Formalization under standard Lean axioms of Cauchy's $q$-binomial theorem in
$R\llbracket X \rrbracket$ for any topological commutative ring $R$ with `T2Space R`,
with $X$-adic truncation and infinite product splitting helpers.

## Main declarations

- **Truncation and infinite-sum bridges**: `coeff_eq_of_X_pow_dvd_sub`,
  `eq_of_forall_X_pow_dvd_sub`, `hasSum_of_X_pow_dvd_sum_sub`, `X_pow_dvd_sum_sub_of_hasSum`,
  and `tprod_one_sub_mul_X_pow`.
- **Cauchy's $q$-binomial series and $q$-Pochhammer ratio**: `qBinomTerm`, `qBinomSeries`,
  `qPochRatio`, `invOfUnit_qPochhammer_self_zero`, `hasSum_qBinomTerm`,
  `one_sub_mul_qBinomSeries`, `one_sub_mul_qPochRatio`, and `qBinomSeries_eq_qPochRatio`.

## Source correspondence

Supports the bivariate crank generating function derivation in Section 2 of `main.tex`
(`arXiv:2303.06764v2`, `arXiv:2303.06764`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2303_06764

section QBinomialAlgebra

variable {R : Type*} [CommRing R]

/-- The $m$-th summand $\frac{(c; X)_m}{(X; X)_m} v^m$ of Cauchy's $q$-binomial series in
`R⟦X⟧`. -/
noncomputable def qBinomTerm (c v : R⟦X⟧) (m : ℕ) : R⟦X⟧ :=
  QAnalogue.qPochhammer c PowerSeries.X m *
    PowerSeries.invOfUnit (QAnalogue.qPochhammer PowerSeries.X PowerSeries.X m) 1 * v ^ m

theorem qBinomTerm_def (c v : R⟦X⟧) (m : ℕ) :
    qBinomTerm c v m =
      QAnalogue.qPochhammer c PowerSeries.X m *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer PowerSeries.X PowerSeries.X m) 1 * v ^ m :=
  rfl

/-- Equality of `n`-th coefficients from divisibility of the difference by `X ^ (n + 1)`. -/
lemma coeff_eq_of_X_pow_dvd_sub {f g : R⟦X⟧} {n : ℕ}
    (h : (PowerSeries.X : R⟦X⟧) ^ (n + 1) ∣ f - g) :
    PowerSeries.coeff n f = PowerSeries.coeff n g := by
  have h0 := PowerSeries.X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h0

/-- Extensionality of formal power series via divisibility of `f - g` by all `X ^ (d + 1)`. -/
lemma eq_of_forall_X_pow_dvd_sub {f g : R⟦X⟧}
    (h : ∀ d : ℕ, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ f - g) : f = g :=
  PowerSeries.ext fun d ↦ coeff_eq_of_X_pow_dvd_sub (h d)

/-- Constant coefficient of `(X; X)_m` in `R⟦X⟧` is `1`. -/
lemma cc_qPochhammer_self (m : ℕ) :
    PowerSeries.constantCoeff
      (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X m) = 1 := by
  rw [QAnalogue.qPochhammer_self_eq_prod_range, map_prod]
  exact Finset.prod_eq_one fun i _ ↦ by simp

/-- Inverse of `(X; X)_0 = 1` in `R⟦X⟧`. -/
lemma invOfUnit_qPochhammer_self_zero :
    PowerSeries.invOfUnit
      (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X 0) 1 = 1 := by
  have hu : IsUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X 0) := by
    rw [QAnalogue.qPochhammer_zero]
    exact isUnit_one
  refine hu.mul_left_cancel ?_
  rw [PowerSeries.mul_invOfUnit _ 1 (cc_qPochhammer_self 0), QAnalogue.qPochhammer_zero, mul_one]

private lemma invOfUnit_qPochhammer_self_eq (m : ℕ) :
    PowerSeries.invOfUnit (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X m) 1 =
      (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)) *
        PowerSeries.invOfUnit
          (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (m + 1)) 1 := by
  set P : ℕ → R⟦X⟧ := fun k ↦ QAnalogue.qPochhammer PowerSeries.X PowerSeries.X k
  have hu : IsUnit (P (m + 1)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, cc_qPochhammer_self]
    exact isUnit_one
  refine hu.mul_right_cancel ?_
  calc PowerSeries.invOfUnit (P m) 1 * P (m + 1)
      = PowerSeries.invOfUnit (P m) 1 * (P m * (1 - PowerSeries.X ^ (m + 1))) := by
          dsimp [P]
          rw [QAnalogue.qPochhammer_succ_right, ← pow_succ']
    _ = (PowerSeries.invOfUnit (P m) 1 * P m) * (1 - PowerSeries.X ^ (m + 1)) := by ring
    _ = 1 - PowerSeries.X ^ (m + 1) := by
          rw [PowerSeries.invOfUnit_mul _ 1 (cc_qPochhammer_self m), one_mul]
    _ = (1 - PowerSeries.X ^ (m + 1)) * (PowerSeries.invOfUnit (P (m + 1)) 1 * P (m + 1)) := by
          rw [PowerSeries.invOfUnit_mul _ 1 (cc_qPochhammer_self (m + 1)), mul_one]
    _ = (1 - PowerSeries.X ^ (m + 1)) * PowerSeries.invOfUnit (P (m + 1)) 1 * P (m + 1) := by
          ring

private lemma qBinom_finite_telescope (c u : R⟦X⟧) (N : ℕ) :
    (1 - u) * (∑ m ∈ Finset.range (N + 1), qBinomTerm c u m) + u * qBinomTerm c u N =
      (1 - c * u) * (∑ m ∈ Finset.range (N + 1), qBinomTerm c (u * PowerSeries.X) m) +
        c * u * qBinomTerm c (u * PowerSeries.X) N := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_range_one]
    simp only [qBinomTerm, pow_zero, QAnalogue.qPochhammer_zero, mul_one]
    ring
  | succ N ih =>
    have hstep : qBinomTerm c u (N + 1) - u * qBinomTerm c u N =
        qBinomTerm c (u * PowerSeries.X) (N + 1) -
          c * u * qBinomTerm c (u * PowerSeries.X) N := by
      set P1 := PowerSeries.invOfUnit
        (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) PowerSeries.X (N + 1)) 1
      have hA1 : qBinomTerm c u (N + 1) =
          QAnalogue.qPochhammer c PowerSeries.X N * (1 - c * PowerSeries.X ^ N) *
            P1 * u ^ (N + 1) := by
        rw [qBinomTerm, QAnalogue.qPochhammer_succ_right]
      have hA0 : qBinomTerm c u N =
          QAnalogue.qPochhammer c PowerSeries.X N * ((1 - PowerSeries.X ^ (N + 1)) * P1) *
            u ^ N := by
        rw [qBinomTerm, invOfUnit_qPochhammer_self_eq N]
      have hB1 : qBinomTerm c (u * PowerSeries.X) (N + 1) =
          QAnalogue.qPochhammer c PowerSeries.X N * (1 - c * PowerSeries.X ^ N) *
            P1 * (u * PowerSeries.X) ^ (N + 1) := by
        rw [qBinomTerm, QAnalogue.qPochhammer_succ_right]
      have hB0 : qBinomTerm c (u * PowerSeries.X) N =
          QAnalogue.qPochhammer c PowerSeries.X N * ((1 - PowerSeries.X ^ (N + 1)) * P1) *
            (u * PowerSeries.X) ^ N := by
        rw [qBinomTerm, invOfUnit_qPochhammer_self_eq N]
      rw [hA1, hA0, hB1, hB0, mul_pow, mul_pow, pow_succ' u N,
        pow_succ' (PowerSeries.X : R⟦X⟧) N]
      ring
    rw [Finset.sum_range_succ (qBinomTerm c u) (N + 1),
      Finset.sum_range_succ (qBinomTerm c (u * PowerSeries.X)) (N + 1)]
    calc (1 - u) * ((∑ m ∈ Finset.range (N + 1), qBinomTerm c u m) + qBinomTerm c u (N + 1)) +
            u * qBinomTerm c u (N + 1)
        = ((1 - u) * (∑ m ∈ Finset.range (N + 1), qBinomTerm c u m) + u * qBinomTerm c u N) +
            (qBinomTerm c u (N + 1) - u * qBinomTerm c u N) := by ring
      _ = ((1 - c * u) * (∑ m ∈ Finset.range (N + 1), qBinomTerm c (u * PowerSeries.X) m) +
            c * u * qBinomTerm c (u * PowerSeries.X) N) +
            (qBinomTerm c (u * PowerSeries.X) (N + 1) -
              c * u * qBinomTerm c (u * PowerSeries.X) N) := by
          rw [ih, hstep]
      _ = (1 - c * u) * ((∑ m ∈ Finset.range (N + 1), qBinomTerm c (u * PowerSeries.X) m) +
            qBinomTerm c (u * PowerSeries.X) (N + 1)) +
            c * u * qBinomTerm c (u * PowerSeries.X) (N + 1) := by ring

end QBinomialAlgebra

section QBinomial

variable {R : Type*} [CommRing R] [TopologicalSpace R]

/-- Cauchy's $q$-binomial series
$\sum_{m = 0}^{\infty} \frac{(c; X)_m}{(X; X)_m} b^m \in R\llbracket X \rrbracket$. -/
noncomputable def qBinomSeries (c b : R⟦X⟧) : R⟦X⟧ :=
  ∑' m : ℕ, QAnalogue.qPochhammer c PowerSeries.X m *
    PowerSeries.invOfUnit (QAnalogue.qPochhammer PowerSeries.X PowerSeries.X m) 1 * b ^ m

theorem qBinomSeries_def (c b : R⟦X⟧) :
    qBinomSeries c b = ∑' m : ℕ, QAnalogue.qPochhammer c PowerSeries.X m *
      PowerSeries.invOfUnit (QAnalogue.qPochhammer PowerSeries.X PowerSeries.X m) 1 * b ^ m :=
  rfl

/-- Infinite $q$-Pochhammer ratio
$\frac{(c b; X)_\infty}{(b; X)_\infty} \in R\llbracket X \rrbracket$. -/
noncomputable def qPochRatio (c b : R⟦X⟧) : R⟦X⟧ :=
  (∏' n : ℕ, (1 - c * b * (PowerSeries.X : R⟦X⟧) ^ n)) *
    PowerSeries.invOfUnit (∏' n : ℕ, (1 - b * (PowerSeries.X : R⟦X⟧) ^ n)) 1

theorem qPochRatio_def (c b : R⟦X⟧) :
    qPochRatio c b =
      (∏' n : ℕ, (1 - c * b * (PowerSeries.X : R⟦X⟧) ^ n)) *
        PowerSeries.invOfUnit (∏' n : ℕ, (1 - b * (PowerSeries.X : R⟦X⟧) ^ n)) 1 :=
  rfl

/-- Coefficientwise convergence criterion for series in `R⟦X⟧` under `WithPiTopology`. -/
lemma hasSum_of_X_pow_dvd_sum_sub {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (B : ℕ → ℕ) (hsupp : ∀ d m, B d ≤ m → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ f m)
    (heq : ∀ d, PowerSeries.coeff d (∑ m ∈ Finset.range (B d), f m) = PowerSeries.coeff d g) :
    HasSum f g := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  rw [← heq d, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun m hm ↦ PowerSeries.X_pow_dvd_iff.mp
    (hsupp d m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))) d (Nat.lt_succ_self d)

/-- Remainder divisibility by `X ^ (d + 1)` for a convergent series in `R⟦X⟧`. -/
lemma X_pow_dvd_sum_sub_of_hasSum [T2Space R] {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (hf : HasSum f g) {d B : ℕ} (hB : ∀ m, B ≤ m → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ f m) :
    (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ (∑ m ∈ Finset.range B, f m) - g := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro e he
  rw [map_sub, sub_eq_zero, map_sum]
  exact (hasSum_sum_of_ne_finset_zero fun m hm ↦ PowerSeries.X_pow_dvd_iff.mp
    (hB m (Nat.le_of_not_lt (Finset.mem_range.not.mp hm))) e he).unique
    ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff R).mp hf e)

/-- Summability witness for Cauchy's $q$-binomial series when `constantCoeff b = 0`. -/
lemma hasSum_qBinomTerm [T2Space R] (c : R⟦X⟧) {b : R⟦X⟧}
    (hb : PowerSeries.constantCoeff b = 0) :
    HasSum (qBinomTerm c b) (qBinomSeries c b) := by
  have hXb : (PowerSeries.X : R⟦X⟧) ∣ b := PowerSeries.X_dvd_iff.mpr hb
  have hsupp : ∀ d m, d + 1 ≤ m → (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ qBinomTerm c b m :=
    fun d m hm ↦ dvd_mul_of_dvd_right ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) hm).trans
      (pow_dvd_pow_of_dvd hXb m)) _
  let g : R⟦X⟧ := PowerSeries.mk fun d ↦
    PowerSeries.coeff d (∑ m ∈ Finset.range (d + 1), qBinomTerm c b m)
  have hg : HasSum (qBinomTerm c b) g := hasSum_of_X_pow_dvd_sum_sub (· + 1) hsupp fun d ↦ by
    rw [PowerSeries.coeff_mk]
  have htsum : qBinomSeries c b = g := hg.tsum_eq
  rwa [← htsum] at hg

/-- Functional equation `(1 - b) * qBinomSeries c b = (1 - c * b) * qBinomSeries c (b * X)`
when `constantCoeff b = 0`. -/
theorem one_sub_mul_qBinomSeries [T2Space R] (c : R⟦X⟧) {b : R⟦X⟧}
    (hb : PowerSeries.constantCoeff b = 0) :
    (1 - b) * qBinomSeries c b = (1 - c * b) * qBinomSeries c (b * PowerSeries.X) := by
  have hXb : (PowerSeries.X : R⟦X⟧) ∣ b := PowerSeries.X_dvd_iff.mpr hb
  have hbx : PowerSeries.constantCoeff (b * PowerSeries.X) = 0 := by simp [hb]
  have hs1 := hasSum_qBinomTerm c hb
  have hs2 := hasSum_qBinomTerm c hbx
  refine eq_of_forall_X_pow_dvd_sub fun d ↦ ?_
  have hd1 : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
      (∑ m ∈ Finset.range (d + 1), qBinomTerm c b m) - qBinomSeries c b :=
    X_pow_dvd_sum_sub_of_hasSum hs1 fun m hm ↦
      dvd_mul_of_dvd_right ((pow_dvd_pow PowerSeries.X hm).trans (pow_dvd_pow_of_dvd hXb m)) _
  have hd2 : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
      (∑ m ∈ Finset.range (d + 1), qBinomTerm c (b * PowerSeries.X) m) -
        qBinomSeries c (b * PowerSeries.X) :=
    X_pow_dvd_sum_sub_of_hasSum hs2 fun m hm ↦ by
      rw [qBinomTerm, mul_pow]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
        ((pow_dvd_pow PowerSeries.X hm).trans (pow_dvd_pow_of_dvd hXb m)) _) _
  have hpow : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ b * b ^ d := by
    rw [← pow_succ']
    exact pow_dvd_pow_of_dvd hXb (d + 1)
  have hrem1 : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ b * qBinomTerm c b d := by
    rw [qBinomTerm, show b * (QAnalogue.qPochhammer c PowerSeries.X d *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer PowerSeries.X PowerSeries.X d) 1 * b ^ d) =
        (QAnalogue.qPochhammer c PowerSeries.X d *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer PowerSeries.X PowerSeries.X d) 1) *
        (b * b ^ d) by ring]
    exact dvd_mul_of_dvd_right hpow _
  have hrem2 : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ c * b * qBinomTerm c (b * PowerSeries.X) d := by
    rw [qBinomTerm, mul_pow, show c * b * (QAnalogue.qPochhammer c PowerSeries.X d *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer PowerSeries.X PowerSeries.X d) 1 *
        (b ^ d * PowerSeries.X ^ d)) =
        (c * QAnalogue.qPochhammer c PowerSeries.X d *
        PowerSeries.invOfUnit (QAnalogue.qPochhammer PowerSeries.X PowerSeries.X d) 1 *
        PowerSeries.X ^ d) * (b * b ^ d) by ring]
    exact dvd_mul_of_dvd_right hpow _
  have htel := qBinom_finite_telescope c b d
  have hdiff : (1 - b) * (∑ m ∈ Finset.range (d + 1), qBinomTerm c b m) -
      (1 - c * b) * (∑ m ∈ Finset.range (d + 1), qBinomTerm c (b * PowerSeries.X) m) =
      c * b * qBinomTerm c (b * PowerSeries.X) d - b * qBinomTerm c b d := by
    linear_combination htel
  have hsub : (1 - b) * qBinomSeries c b - (1 - c * b) * qBinomSeries c (b * PowerSeries.X) =
      (1 - c * b) * ((∑ m ∈ Finset.range (d + 1), qBinomTerm c (b * PowerSeries.X) m) -
        qBinomSeries c (b * PowerSeries.X)) -
      (1 - b) * ((∑ m ∈ Finset.range (d + 1), qBinomTerm c b m) - qBinomSeries c b) +
      (c * b * qBinomTerm c (b * PowerSeries.X) d - b * qBinomTerm c b d) := by
    rw [← hdiff]
    ring
  rw [hsub]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_right hd1 _))
    (dvd_sub hrem2 hrem1)

/-- Leading-factor extraction $\prod_{n \ge 0} (1 - a X^n) =
(1 - a) \prod_{n \ge 0} (1 - a X^{n + 1})$ in `R⟦X⟧`. -/
lemma tprod_one_sub_mul_X_pow [T2Space R] (a : R⟦X⟧) :
    (∏' n : ℕ, (1 - a * (PowerSeries.X : R⟦X⟧) ^ n)) =
      (1 - a) * ∏' n : ℕ, (1 - (a * PowerSeries.X) * (PowerSeries.X : R⟦X⟧) ^ n) := by
  have h1 := (PowerSeries.hasProd_one_sub_mul_pow a PowerSeries.constantCoeff_X).tprod_eq
  have h2 :=
    (PowerSeries.hasProd_one_sub_mul_pow (a * PowerSeries.X) PowerSeries.constantCoeff_X).tprod_eq
  rw [h1, h2]
  ext d
  rw [PowerSeries.coeff_mk]
  have hdvd : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
      (∏ i ∈ Finset.range (d + 2), (1 - a * (PowerSeries.X : R⟦X⟧) ^ i)) -
        (1 - a) * PowerSeries.mk fun n ↦ PowerSeries.coeff n
          (∏ i ∈ Finset.range (n + 1), (1 - (a * PowerSeries.X) * (PowerSeries.X : R⟦X⟧) ^ i)) := by
    have hprod : (∏ i ∈ Finset.range (d + 2), (1 - a * (PowerSeries.X : R⟦X⟧) ^ i)) =
        (1 - a) * ∏ i ∈ Finset.range (d + 1),
          (1 - (a * PowerSeries.X) * (PowerSeries.X : R⟦X⟧) ^ i) := by
      rw [Finset.prod_range_succ' (fun i ↦ 1 - a * (PowerSeries.X : R⟦X⟧) ^ i) (d + 1),
        pow_zero, mul_one, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [pow_succ', mul_assoc]
    rw [hprod, ← mul_sub]
    refine dvd_mul_of_dvd_right ?_ (1 - a)
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, PowerSeries.coeff_mk, sub_eq_zero]
    have hsub : Finset.range (k + 1) ⊆ Finset.range (d + 1) :=
      Finset.range_mono (Nat.succ_le_of_lt hk)
    exact PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one hsub fun i hi ↦ by
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (by omega)) _)
  have hstep : PowerSeries.coeff d
      (∏ i ∈ Finset.range (d + 2), (1 - a * (PowerSeries.X : R⟦X⟧) ^ i)) =
      PowerSeries.coeff d
      (∏ i ∈ Finset.range (d + 1), (1 - a * (PowerSeries.X : R⟦X⟧) ^ i)) :=
    PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (Nat.le_succ (d + 1))) fun i hi ↦ by
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow PowerSeries.X (by omega)) _)
  rw [← hstep]
  exact coeff_eq_of_X_pow_dvd_sub hdvd

/-- Functional equation `(1 - b) * qPochRatio c b = (1 - c * b) * qPochRatio c (b * X)`
when `constantCoeff b = 0`. -/
theorem one_sub_mul_qPochRatio [T2Space R] (c : R⟦X⟧) {b : R⟦X⟧}
    (hb : PowerSeries.constantCoeff b = 0) :
    (1 - b) * qPochRatio c b = (1 - c * b) * qPochRatio c (b * PowerSeries.X) := by
  rw [qPochRatio_def, qPochRatio_def]
  have hnum : (∏' n : ℕ, (1 - c * b * (PowerSeries.X : R⟦X⟧) ^ n)) =
      (1 - c * b) * ∏' n : ℕ, (1 - c * (b * PowerSeries.X) * (PowerSeries.X : R⟦X⟧) ^ n) := by
    simpa only [mul_assoc] using tprod_one_sub_mul_X_pow (c * b)
  set Pden' : R⟦X⟧ := ∏' n : ℕ, (1 - (b * PowerSeries.X) * (PowerSeries.X : R⟦X⟧) ^ n)
  have hden : (∏' n : ℕ, (1 - b * (PowerSeries.X : R⟦X⟧) ^ n)) = (1 - b) * Pden' :=
    tprod_one_sub_mul_X_pow b
  have hcc1 : PowerSeries.constantCoeff (1 - b) = 1 := by simp [hb]
  have hcc2 : PowerSeries.constantCoeff Pden' = 1 := by
    rw [PowerSeries.constantCoeff_tprod_one_sub_mul_pow _ PowerSeries.constantCoeff_X]
    simp [hb]
  have hcc12 : PowerSeries.constantCoeff ((1 - b) * Pden') = 1 := by
    rw [map_mul, hcc1, hcc2, mul_one]
  have hinv : (1 - b) * PowerSeries.invOfUnit ((1 - b) * Pden') 1 =
      PowerSeries.invOfUnit Pden' 1 := by
    have hu : IsUnit Pden' := by
      rw [PowerSeries.isUnit_iff_constantCoeff, hcc2]
      exact isUnit_one
    refine hu.mul_left_cancel ?_
    rw [PowerSeries.mul_invOfUnit _ 1 hcc2,
      show Pden' * ((1 - b) * PowerSeries.invOfUnit ((1 - b) * Pden') 1) =
        ((1 - b) * Pden') * PowerSeries.invOfUnit ((1 - b) * Pden') 1 by ring,
      PowerSeries.mul_invOfUnit _ 1 hcc12]
  rw [hnum, hden]
  calc (1 - b) * ((1 - c * b) *
        (∏' n : ℕ, (1 - c * (b * PowerSeries.X) * (PowerSeries.X : R⟦X⟧) ^ n)) *
        PowerSeries.invOfUnit ((1 - b) * Pden') 1)
      = (1 - c * b) * (∏' n : ℕ, (1 - c * (b * PowerSeries.X) * (PowerSeries.X : R⟦X⟧) ^ n)) *
          ((1 - b) * PowerSeries.invOfUnit ((1 - b) * Pden') 1) := by ring
    _ = (1 - c * b) * ((∏' n : ℕ, (1 - c * (b * PowerSeries.X) * (PowerSeries.X : R⟦X⟧) ^ n)) *
          PowerSeries.invOfUnit Pden' 1) := by rw [hinv]; ring

private lemma X_pow_dvd_qPochRatio_sub_one [T2Space R] (c u : R⟦X⟧) (d : ℕ)
    (hu : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ u) :
    (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ qPochRatio c u - 1 := by
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    have h1 : (PowerSeries.X : R⟦X⟧) ^ 1 ∣ u :=
      (pow_dvd_pow PowerSeries.X (Nat.succ_pos d)).trans hu
    rw [pow_one] at h1
    exact PowerSeries.X_dvd_iff.mp h1
  have htprod : ∀ a : R⟦X⟧, (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ a →
      (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
        (∏' n : ℕ, (1 - a * (PowerSeries.X : R⟦X⟧) ^ n)) - 1 := by
    intro a ha
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, (PowerSeries.hasProd_one_sub_mul_pow a PowerSeries.constantCoeff_X).tprod_eq,
      PowerSeries.coeff_mk, PowerSeries.coeff_one]
    have hprod1 : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
        (∏ i ∈ Finset.range (k + 1), (1 - a * (PowerSeries.X : R⟦X⟧) ^ i)) - 1 := by
      have hsub1 : ∀ i : ℕ,
          (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ (1 - a * (PowerSeries.X : R⟦X⟧) ^ i) - 1 := by
        intro i
        rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (dvd_mul_of_dvd_left ha _)
      induction (Finset.range (k + 1)) using Finset.cons_induction with
      | empty => simp
      | cons x s hx ih =>
        rw [Finset.prod_cons, show (1 - a * (PowerSeries.X : R⟦X⟧) ^ x) *
            (∏ i ∈ s, (1 - a * (PowerSeries.X : R⟦X⟧) ^ i)) - 1 =
          ((1 - a * (PowerSeries.X : R⟦X⟧) ^ x) - 1) *
            (∏ i ∈ s, (1 - a * (PowerSeries.X : R⟦X⟧) ^ i)) +
          ((∏ i ∈ s, (1 - a * (PowerSeries.X : R⟦X⟧) ^ i)) - 1) by ring]
        exact dvd_add (dvd_mul_of_dvd_left (hsub1 x) _) ih
    have hk0 := PowerSeries.X_pow_dvd_iff.mp hprod1 k hk
    simpa [map_sub, PowerSeries.coeff_one] using hk0
  set Pnum := ∏' n : ℕ, (1 - c * u * (PowerSeries.X : R⟦X⟧) ^ n)
  set Pden := ∏' n : ℕ, (1 - u * (PowerSeries.X : R⟦X⟧) ^ n)
  have hnum : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ Pnum - 1 :=
    htprod (c * u) (dvd_mul_of_dvd_right hu c)
  have hden : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ Pden - 1 := htprod u hu
  have hcc : PowerSeries.constantCoeff Pden = 1 := by
    rw [PowerSeries.constantCoeff_tprod_one_sub_mul_pow _ PowerSeries.constantCoeff_X]
    simp [hu0]
  have hinv : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ PowerSeries.invOfUnit Pden 1 - 1 := by
    have heq : PowerSeries.invOfUnit Pden 1 - 1 =
        -(Pden - 1) * PowerSeries.invOfUnit Pden 1 := by
      calc PowerSeries.invOfUnit Pden 1 - 1
          = PowerSeries.invOfUnit Pden 1 - Pden * PowerSeries.invOfUnit Pden 1 := by
              rw [PowerSeries.mul_invOfUnit _ 1 hcc]
        _ = -(Pden - 1) * PowerSeries.invOfUnit Pden 1 := by ring
    rw [heq]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr hden) _
  rw [qPochRatio_def]
  change (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ Pnum * PowerSeries.invOfUnit Pden 1 - 1
  rw [show Pnum * PowerSeries.invOfUnit Pden 1 - 1 =
      (Pnum - 1) * PowerSeries.invOfUnit Pden 1 + (PowerSeries.invOfUnit Pden 1 - 1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hnum _) hinv

private lemma X_pow_dvd_qBinomSeries_sub_one [T2Space R] (c u : R⟦X⟧) (d : ℕ)
    (hu : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ u) :
    (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ qBinomSeries c u - 1 := by
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    have h1 : (PowerSeries.X : R⟦X⟧) ^ 1 ∣ u :=
      (pow_dvd_pow PowerSeries.X (Nat.succ_pos d)).trans hu
    rw [pow_one] at h1
    exact PowerSeries.X_dvd_iff.mp h1
  have hs := hasSum_qBinomTerm c hu0
  have htail : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
      (∑ m ∈ Finset.range (d + 1), qBinomTerm c u m) - qBinomSeries c u :=
    X_pow_dvd_sum_sub_of_hasSum hs fun m hm ↦
      dvd_mul_of_dvd_right ((pow_dvd_pow PowerSeries.X hm).trans (pow_dvd_pow_of_dvd
        (by simpa only [pow_one] using (pow_dvd_pow PowerSeries.X (Nat.succ_pos d)).trans hu) m)) _
  have hhead : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣
      (∑ m ∈ Finset.range (d + 1), qBinomTerm c u m) - 1 := by
    rw [Finset.sum_range_succ']
    have hA0 : qBinomTerm c u 0 = 1 := by
      rw [qBinomTerm, pow_zero, QAnalogue.qPochhammer_zero, invOfUnit_qPochhammer_self_zero,
        mul_one, mul_one]
    rw [hA0, add_sub_cancel_right]
    refine Finset.dvd_sum fun m _ ↦ ?_
    rw [qBinomTerm, pow_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hu _) _
  rw [show qBinomSeries c u - 1 =
      ((∑ m ∈ Finset.range (d + 1), qBinomTerm c u m) - 1) -
        ((∑ m ∈ Finset.range (d + 1), qBinomTerm c u m) - qBinomSeries c u) by ring]
  exact dvd_sub hhead htail

/-- **Cauchy's $q$-Binomial Theorem** in `R⟦X⟧`: for any `c` and any `b` with
`constantCoeff b = 0`,
$\sum_{m=0}^\infty \frac{(c; X)_m}{(X; X)_m} b^m = \frac{(c b; X)_\infty}{(b; X)_\infty}$. -/
theorem qBinomSeries_eq_qPochRatio [T2Space R] (c : R⟦X⟧) {b : R⟦X⟧}
    (hb : PowerSeries.constantCoeff b = 0) :
    qBinomSeries c b = qPochRatio c b := by
  let D : R⟦X⟧ → R⟦X⟧ := fun u ↦ qBinomSeries c u - qPochRatio c u
  have hstep : ∀ u : R⟦X⟧, PowerSeries.constantCoeff u = 0 → D (u * PowerSeries.X) ∣ D u := by
    intro u hu
    have h1 := one_sub_mul_qBinomSeries c hu
    have h2 := one_sub_mul_qPochRatio c hu
    have hsub : (1 - u) * D u = (1 - c * u) * D (u * PowerSeries.X) := by
      dsimp [D]
      rw [mul_sub, mul_sub, h1, h2]
    have hcc : PowerSeries.constantCoeff (1 - u) = 1 := by simp [hu]
    refine ⟨PowerSeries.invOfUnit (1 - u) 1 * (1 - c * u), ?_⟩
    calc D u
        = (PowerSeries.invOfUnit (1 - u) 1 * (1 - u)) * D u := by
            rw [PowerSeries.invOfUnit_mul _ 1 hcc, one_mul]
      _ = PowerSeries.invOfUnit (1 - u) 1 * ((1 - u) * D u) := by ring
      _ = PowerSeries.invOfUnit (1 - u) 1 * ((1 - c * u) * D (u * PowerSeries.X)) := by rw [hsub]
      _ = D (u * PowerSeries.X) * (PowerSeries.invOfUnit (1 - u) 1 * (1 - c * u)) := by ring
  refine eq_of_forall_X_pow_dvd_sub fun d ↦ ?_
  have hdvd_iter : ∀ k : ℕ, D (b * (PowerSeries.X : R⟦X⟧) ^ k) ∣ D b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hcc : PowerSeries.constantCoeff (b * (PowerSeries.X : R⟦X⟧) ^ k) = 0 := by simp [hb]
      have hmul : b * (PowerSeries.X : R⟦X⟧) ^ (k + 1) =
          (b * (PowerSeries.X : R⟦X⟧) ^ k) * PowerSeries.X := by
        rw [pow_succ, mul_assoc]
      rw [hmul]
      exact (hstep _ hcc).trans ih
  have hdvd_base : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ D (b * (PowerSeries.X : R⟦X⟧) ^ (d + 1)) := by
    have hbx : (PowerSeries.X : R⟦X⟧) ^ (d + 1) ∣ b * (PowerSeries.X : R⟦X⟧) ^ (d + 1) :=
      dvd_mul_left _ _
    dsimp [D]
    rw [show qBinomSeries c (b * PowerSeries.X ^ (d + 1)) -
        qPochRatio c (b * PowerSeries.X ^ (d + 1)) =
        (qBinomSeries c (b * PowerSeries.X ^ (d + 1)) - 1) -
        (qPochRatio c (b * PowerSeries.X ^ (d + 1)) - 1) by ring]
    exact dvd_sub (X_pow_dvd_qBinomSeries_sub_one c _ d hbx)
      (X_pow_dvd_qPochRatio_sub_one c _ d hbx)
  exact hdvd_base.trans (hdvd_iter (d + 1))

end QBinomial

end Papers.arxiv_2303_06764
