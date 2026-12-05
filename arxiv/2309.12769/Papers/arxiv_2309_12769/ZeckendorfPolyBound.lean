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

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2309_12769.AperiodicBound
public import Papers.arxiv_2309_12769.Defs
import PaperLib.Data.Nat.Zeckendorf
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_12769.ZeckendorfBergman

/-!
# Polynomial Zeckendorf Sum-of-Digits Sequence and 2-Adic Complexity Lower Bound

## Main declarations

- `zeckendorfPolySeq`, `zeckendorfPolySeq_def`, `zeckendorfPolySeq_apply`: parity sequence
  $\mathcal{U}' = (s_Z(f(n)) \bmod 2)_{n \ge 0}$ along polynomial values.
- `exists_pos_nthMaxOrderComplexity_zeckendorfPolySeq_ge`: lower bound
  $M(\mathcal{U}', N) \gg N^{1 / (2d)}$ for monic `f : Polynomial ℤ` (`d ≥ 2`, nonneg on `ℕ`).
- `exists_pos_nthTwoAdicComplexity_zeckendorfPolySeq_ge`,
  `exists_pos_ceil_nthTwoAdicComplexity_zeckendorfPolySeq_ge`: lower bounds
  $\Phi_2(\mathcal{U}', N), \lceil \Phi_2(\mathcal{U}', N) \rceil \gg N^{1 / (2d)}$.
- `exists_pos_nthTwoAdicComplexity_zeckendorfPolySeq_sq_witness`: witness at `f = X ^ 2`.

## Source correspondence

Formalizes the polynomial Zeckendorf sum-of-digits lower bound (`\cite{JPS21}`, Section 2) of
Zhiru Chen, Zhixiong Chen, Jakob Obrovsky, and Arne Winterhof, *Maximum-Order Complexity and
2-Adic Complexity* (`arXiv:2309.12769`, `main.tex` lines 353–357), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Errata: None.
-/

public section

namespace Papers.arxiv_2309_12769

local notation "φ" => Real.goldenRatio
local notation "ψ" => Real.goldenConj

/-- The binary parity sequence $\mathcal{U}'$ of the Zeckendorf sum-of-digits function evaluated
along polynomial values, $n \mapsto s_Z(f(n)) \bmod 2$. -/
def zeckendorfPolySeq (f : Polynomial ℤ) (n : ℕ) : ZMod 2 :=
  zeckendorfParitySeq (f.eval (n : ℤ)).toNat

theorem zeckendorfPolySeq_def (f : Polynomial ℤ) :
    zeckendorfPolySeq f = fun n : ℕ ↦ zeckendorfParitySeq (f.eval (n : ℤ)).toNat := Eq.refl _

@[simp]
theorem zeckendorfPolySeq_apply (f : Polynomial ℤ) (n : ℕ) :
    zeckendorfPolySeq f n = zeckendorfParitySeq (f.eval (n : ℤ)).toNat := Eq.refl _

/-! ## General Complexity, Polynomial, and Lucas Power Helpers -/

private lemma le_moc_of_collision {s : ℕ → ZMod 2} {N i j m : ℕ}
    (hij : i < j) (hjm : j + m < N) (hw : ∀ u < m, s (i + u) = s (j + u))
    (hne : s (i + m) ≠ s (j + m)) :
    m + 1 ≤ nthMaxOrderComplexity s N := by
  by_contra! hlt
  have hgen := (nthMaxOrderComplexity_le_iff s N m).mp (Nat.le_of_lt_succ hlt)
  exact hne ((generatesPrefix_iff_windows_agree s N m).mp hgen i j (by omega) hjm hw)

private lemma natAbs_finset_sum_le {s : Finset ℕ} {g : ℕ → ℤ} :
    (∑ i ∈ s, g i).natAbs ≤ ∑ i ∈ s, (g i).natAbs := by
  induction s using Finset.induction with | empty => simp | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma natAbs_sum_range_eval_le (P : Polynomial ℤ) {k n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range k, P.coeff i * (n : ℤ) ^ i).natAbs ≤
      (∑ i ∈ Finset.range k, (P.coeff i).natAbs) * n ^ (k - 1) := by
  refine natAbs_finset_sum_le.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have := Finset.mem_range.mp hi
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by omega))

private lemma natAbs_eval_le (P : Polynomial ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (P.eval (n : ℤ)).natAbs ≤
      (∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).natAbs) * n ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self P.natDegree)]
  simpa using natAbs_sum_range_eval_le P (k := P.natDegree + 1) hn

private lemma exists_eval_ge_one (P : Polynomial ℤ) (hlead : 0 < P.leadingCoeff) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → 1 ≤ P.eval (n : ℤ) := by
  rcases eq_or_ne P.natDegree 0 with hd0 | hd1
  · refine ⟨1, le_rfl, fun n _ ↦ ?_⟩
    rw [Polynomial.eval_eq_sum_range' (by omega : P.natDegree < 1), Finset.sum_range_one,
      pow_zero, mul_one, show P.coeff 0 = P.leadingCoeff by rw [Polynomial.leadingCoeff, hd0]]
    omega
  · set B := ∑ i ∈ Finset.range P.natDegree, (P.coeff i).natAbs
    refine ⟨B + 1, by omega, fun n hn ↦ ?_⟩
    have htail : |∑ i ∈ Finset.range P.natDegree, P.coeff i * (n : ℤ) ^ i| ≤
        (B : ℤ) * (n : ℤ) ^ (P.natDegree - 1) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_sum_range_eval_le P (by omega)
    have heval : P.eval (n : ℤ) = P.leadingCoeff * (n : ℤ) ^ P.natDegree +
        ∑ i ∈ Finset.range P.natDegree, P.coeff i * (n : ℤ) ^ i := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self P.natDegree), Finset.sum_range_succ,
        add_comm, Polynomial.leadingCoeff]
    have hpow_eq : (n : ℤ) ^ P.natDegree = (n : ℤ) * (n : ℤ) ^ (P.natDegree - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd1)]
    have hpow_ge : 1 ≤ (n : ℤ) ^ (P.natDegree - 1) := one_le_pow₀ (by omega)
    nlinarith [(abs_le.mp htail).1, pow_nonneg (Int.natCast_nonneg n) P.natDegree]

private lemma natDegree_hasseDeriv_of_monic {f : Polynomial ℤ} (hf : f.Monic) {r : ℕ}
    (hr : r ≤ f.natDegree) : (Polynomial.hasseDeriv r f).natDegree = f.natDegree - r := by
  have hcoeff : (Polynomial.hasseDeriv r f).coeff (f.natDegree - r) =
      (f.natDegree.choose r : ℤ) := by
    rw [Polynomial.hasseDeriv_coeff, show f.natDegree - r + r = f.natDegree by omega,
      show f.coeff f.natDegree = 1 from hf, mul_one]
  exact le_antisymm (Polynomial.natDegree_hasseDeriv_le f r)
    (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact_mod_cast (Nat.choose_pos hr).ne'))

private lemma leadingCoeff_hasseDeriv_pos_of_monic {f : Polynomial ℤ} (hf : f.Monic) {r : ℕ}
    (hr : r ≤ f.natDegree) : 0 < (Polynomial.hasseDeriv r f).leadingCoeff := by
  rw [Polynomial.leadingCoeff, natDegree_hasseDeriv_of_monic hf hr, Polynomial.hasseDeriv_coeff,
    show f.natDegree - r + r = f.natDegree by omega, show f.coeff f.natDegree = 1 from hf,
    mul_one]; exact_mod_cast Nat.choose_pos hr

private lemma eval_add_eq_sum_hasseDeriv (f : Polynomial ℤ) (x y : ℤ) :
    f.eval (x + y) =
      ∑ r ∈ Finset.range (f.natDegree + 1), (Polynomial.hasseDeriv r f).eval y * x ^ r := by
  rw [← Polynomial.taylor_eval y f x,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_taylor f y).le)]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [Polynomial.taylor_coeff]

private lemma zpow_neg_of_mul_neg_one {a b : ℝ} (ha : a ≠ 0) (hab : a * b = -1) (n : ℕ) :
    b ^ n = (-1 : ℝ) ^ n * a ^ (-(n : ℤ)) := by
  rw [zpow_neg, zpow_natCast]; field_simp [pow_ne_zero n ha]; rw [mul_comm, ← mul_pow, hab]

private lemma pow_add_mul_zpow {a b : ℝ} (ha : a ≠ 0) (hab : a * b = -1) (p r k : ℕ) :
    (a ^ p + b ^ p) ^ r * a ^ (2 * k) =
      ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (-1 : ℝ) ^ (j * p) *
        a ^ (2 * (k : ℤ) + ((r : ℤ) - 2 * (j : ℤ)) * (p : ℤ)) := by
  rw [add_comm (a ^ p) (b ^ p), add_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [zpow_neg_of_mul_neg_one ha hab p, mul_pow, ← pow_mul (-1 : ℝ) p j, mul_comm p j,
    ← zpow_natCast (a ^ (-(p : ℤ))), ← zpow_mul, ← zpow_natCast a p,
    ← zpow_natCast (a ^ (p : ℤ)), ← zpow_mul, ← zpow_natCast a (2 * k)]
  calc (((-1 : ℝ) ^ (j * p) * a ^ (-(p : ℤ) * (j : ℤ))) *
        a ^ ((p : ℤ) * ((r - j : ℕ) : ℤ)) * (r.choose j : ℝ)) * a ^ ((2 * k : ℕ) : ℤ)
      = (r.choose j : ℝ) * (-1 : ℝ) ^ (j * p) *
          (a ^ (-(p : ℤ) * (j : ℤ)) *
            (a ^ ((p : ℤ) * ((r - j : ℕ) : ℤ)) * a ^ ((2 * k : ℕ) : ℤ))) := by ring
    _ = _ := by
      rw [← zpow_add₀ ha, ← zpow_add₀ ha, Int.ofNat_sub hjr]; congr 2; push_cast; ring

private lemma lucas_pow_mul_lucas_even (p r k : ℕ) :
    (Nat.lucas p : ℤ) ^ r * (Nat.lucas (2 * k) : ℤ) =
      ∑ j ∈ Finset.range (r + 1), (r.choose j : ℤ) * (-1 : ℤ) ^ (j * p) *
        zlucas (2 * (k : ℤ) + ((r : ℤ) - 2 * (j : ℤ)) * (p : ℤ)) := by
  have hreal : (((Nat.lucas p : ℤ) ^ r * (Nat.lucas (2 * k) : ℤ) : ℤ) : ℝ) =
      (((∑ j ∈ Finset.range (r + 1), (r.choose j : ℤ) * (-1 : ℤ) ^ (j * p) *
        zlucas (2 * (k : ℤ) + ((r : ℤ) - 2 * (j : ℤ)) * (p : ℤ)) : ℤ) : ℝ)) := by
    push_cast; rw [coe_lucas_eq, coe_lucas_eq]
    have hphi := pow_add_mul_zpow Real.goldenRatio_ne_zero Real.goldenRatio_mul_goldenConj p r k
    have hpsi := pow_add_mul_zpow Real.goldenConj_ne_zero
      (by rw [mul_comm, Real.goldenRatio_mul_goldenConj]) p r k
    rw [add_comm (ψ ^ p) (φ ^ p)] at hpsi
    rw [mul_add, hphi, hpsi, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [coe_zlucas_eq]; ring
  exact_mod_cast hreal

private def lucasPowCoeff (r m : ℕ) : ℕ :=
  if m = 0 then (if r = 0 then 1 else if r % 2 = 0 then r.choose (r / 2) else 0)
  else if m ≤ r ∧ (r - m) % 2 = 0 then r.choose ((r - m) / 2) else 0

private lemma lucasPowCoeff_self (r : ℕ) : lucasPowCoeff r r = 1 := by
  cases r <;> simp [lucasPowCoeff]

private lemma lucasPowCoeff_eq_zero_of_lt {r m : ℕ} (h : r < m) : lucasPowCoeff r m = 0 := by
  simp [lucasPowCoeff, show m ≠ 0 by omega, show ¬ m ≤ r by omega]

private lemma zlucas_neg_two_mul (z : ℤ) : zlucas (-2 * z) = zlucas (2 * z) := by
  have hreal : ((zlucas (-2 * z) : ℤ) : ℝ) = ((zlucas (2 * z) : ℤ) : ℝ) := by
    have hmul : φ ^ (2 * z) * ψ ^ (2 * z) = 1 := by
      rw [← mul_zpow, Real.goldenRatio_mul_goldenConj, zpow_mul]; norm_num
    rw [coe_zlucas_eq, coe_zlucas_eq, show -2 * z = -(2 * z) by ring, zpow_neg, zpow_neg,
      inv_eq_of_mul_eq_one_right hmul, inv_eq_of_mul_eq_one_left hmul, add_comm]
  exact_mod_cast hreal

private lemma sum_range_two_mul (q : ℕ) (g : ℕ → ℤ) :
    ∑ m ∈ Finset.range (2 * q), g m = ∑ j ∈ Finset.range q, (g (2 * j) + g (2 * j + 1)) := by
  induction q with | zero => simp | succ q ih =>
    rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

private lemma lucas_two_mul_pow (k r : ℕ) :
    (Nat.lucas (2 * k) : ℤ) ^ r =
      ∑ m ∈ Finset.range (r + 1),
        (lucasPowCoeff r m : ℤ) * (if m = 0 then 1 else (Nat.lucas (2 * k * m) : ℤ)) := by
  let f : ℕ → ℤ := fun j ↦
    (r.choose j : ℤ) * zlucas (((r : ℤ) - 2 * (j : ℤ)) * (2 * (k : ℤ)))
  have h2 : 2 * (Nat.lucas (2 * k) : ℤ) ^ r = ∑ j ∈ Finset.range (r + 1), f j := by
    have h := lucas_pow_mul_lucas_even (2 * k) r 0
    rw [mul_zero, Nat.lucas_zero, Nat.cast_ofNat, mul_comm] at h
    refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [show j * (2 * k) = 2 * (j * k) by ring, pow_mul]; simp [f]
  have hf_sym : ∀ j ≤ r, f (r - j) = f j := fun j hj ↦ by
    dsimp [f]
    rw [Nat.choose_symm hj, Nat.cast_sub hj,
      show ((r : ℤ) - 2 * ((r : ℤ) - (j : ℤ))) * (2 * (k : ℤ)) =
        -2 * (((r : ℤ) - 2 * (j : ℤ)) * (k : ℤ)) by ring,
      show ((r : ℤ) - 2 * (j : ℤ)) * (2 * (k : ℤ)) =
        2 * (((r : ℤ) - 2 * (j : ℤ)) * (k : ℤ)) by ring, zlucas_neg_two_mul]
  let G : ℕ → ℤ := fun m ↦ if m = 0 then 1 else (Nat.lucas (2 * k * m) : ℤ)
  have hf_val : ∀ j : ℕ, 2 * j < r →
      f j = (r.choose j : ℤ) * (Nat.lucas (2 * k * (r - 2 * j)) : ℤ) := fun j hj ↦ by
    dsimp [f]
    rw [show ((r : ℤ) - 2 * (j : ℤ)) * (2 * (k : ℤ)) = ((2 * k * (r - 2 * j) : ℕ) : ℤ) by
      rw [Nat.cast_mul, Nat.cast_sub hj.le]; push_cast; ring, zlucas_natCast]
  rcases Nat.even_or_odd' r with ⟨q, rfl | rfl⟩
  · have htail : ∑ j ∈ Finset.range q, f (q + (j + 1)) = ∑ j ∈ Finset.range q, f j := by
      rw [← Finset.sum_range_reflect (fun j ↦ f (q + (j + 1))) q]
      exact Finset.sum_congr rfl fun j hj ↦ by have := Finset.mem_range.mp hj; rw [show
        q + (q - 1 - j + 1) = 2 * q - j by omega, hf_sym j (by omega)]
    have hL : ∑ j ∈ Finset.range (2 * q + 1), f j = f q + 2 * ∑ j ∈ Finset.range q, f j := by
      rw [show 2 * q + 1 = q + (q + 1) by omega, Finset.sum_range_add, Finset.sum_range_succ',
        add_zero, htail]; ring
    have hfq : f q = 2 * ((2 * q).choose q : ℤ) := by dsimp [f]; rw [show (2 * (q : ℤ) -
      2 * (q : ℤ)) * (2 * (k : ℤ)) = ((0 : ℕ) : ℤ) by ring, zlucas_natCast, Nat.lucas_zero]; ring
    have hR : ∑ m ∈ Finset.range (2 * q + 1), (lucasPowCoeff (2 * q) m : ℤ) * G m =
        ((2 * q).choose q : ℤ) + ∑ j ∈ Finset.range q, f j := by
      rw [Finset.sum_range_succ', add_comm, sum_range_two_mul]
      have h0 : (lucasPowCoeff (2 * q) 0 : ℤ) * G 0 = ((2 * q).choose q : ℤ) := by
        rcases eq_or_ne q 0 with rfl | hq0 <;> simp [lucasPowCoeff, G, *]
      have hrest : ∑ j ∈ Finset.range q,
            ((lucasPowCoeff (2 * q) (2 * j + 1) : ℤ) * G (2 * j + 1) +
              (lucasPowCoeff (2 * q) (2 * j + 2) : ℤ) * G (2 * j + 2)) =
          ∑ j ∈ Finset.range q, f (q - 1 - j) := Finset.sum_congr rfl fun j hj ↦ by
        have hjq : j < q := Finset.mem_range.mp hj
        have ho : lucasPowCoeff (2 * q) (2 * j + 1) = 0 := by
          simp [lucasPowCoeff, show (2 * q - (2 * j + 1)) % 2 ≠ 0 by omega]
        have he : lucasPowCoeff (2 * q) (2 * j + 2) = (2 * q).choose (q - 1 - j) := by
          simp only [lucasPowCoeff, show 2 * j + 2 ≠ 0 by omega, ↓reduceIte,
            show 2 * j + 2 ≤ 2 * q by omega, show (2 * q - (2 * j + 2)) % 2 = 0 by omega,
            and_self]; congr 1; omega
        rw [ho, he, Nat.cast_zero, zero_mul, zero_add]; dsimp [G]
        rw [show 2 * j + 2 = 2 * q - 2 * (q - 1 - j) by omega, hf_val (q - 1 - j) (by omega)]
      rw [h0, hrest, Finset.sum_range_reflect f q]
    linarith
  · have htail : ∑ j ∈ Finset.range (q + 1), f (q + 1 + j) =
        ∑ j ∈ Finset.range (q + 1), f j := by
      rw [← Finset.sum_range_reflect (fun j ↦ f (q + 1 + j)) (q + 1)]
      exact Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_range.mp hj
        rw [show q + 1 + (q + 1 - 1 - j) = 2 * q + 1 - j by omega, hf_sym j (by omega)]
    have hL : ∑ j ∈ Finset.range (2 * q + 1 + 1), f j =
        2 * ∑ j ∈ Finset.range (q + 1), f j := by
      rw [show 2 * q + 1 + 1 = (q + 1) + (q + 1) by omega, Finset.sum_range_add, htail]; ring
    have hR : ∑ m ∈ Finset.range (2 * q + 1 + 1), (lucasPowCoeff (2 * q + 1) m : ℤ) * G m =
        ∑ j ∈ Finset.range (q + 1), f j := by
      rw [show 2 * q + 1 + 1 = 2 * (q + 1) by omega, sum_range_two_mul]
      have hrest : ∑ j ∈ Finset.range (q + 1),
            ((lucasPowCoeff (2 * q + 1) (2 * j) : ℤ) * G (2 * j) +
              (lucasPowCoeff (2 * q + 1) (2 * j + 1) : ℤ) * G (2 * j + 1)) =
          ∑ j ∈ Finset.range (q + 1), f (q - j) := Finset.sum_congr rfl fun j hj ↦ by
        have hjq : j < q + 1 := Finset.mem_range.mp hj
        have he : lucasPowCoeff (2 * q + 1) (2 * j) = 0 := by
          rcases eq_or_ne j 0 with hj0 | hj0 <;>
            simp [lucasPowCoeff, hj0, show (2 * q + 1 - 2 * j) % 2 ≠ 0 by omega]
        have ho : lucasPowCoeff (2 * q + 1) (2 * j + 1) = (2 * q + 1).choose (q - j) := by
          simp only [lucasPowCoeff, show 2 * j + 1 ≠ 0 by omega, ↓reduceIte,
            show 2 * j + 1 ≤ 2 * q + 1 by omega, show (2 * q + 1 - (2 * j + 1)) % 2 = 0 by omega,
            and_self]; congr 1; omega
        rw [he, ho, Nat.cast_zero, zero_mul, zero_add]; dsimp [G]
        rw [show 2 * j + 1 = 2 * q + 1 - 2 * (q - j) by omega, hf_val (q - j) (by omega)]
      rw [hrest, ← Finset.sum_range_reflect f (q + 1)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [show q + 1 - 1 - j = q - j by omega]
    linarith

private lemma eval_finset_sum (s : Finset ℕ) (g : ℕ → Polynomial ℤ) (x : ℤ) :
    (∑ r ∈ s, g r).eval x = ∑ r ∈ s, (g r).eval x := by
  induction s using Finset.induction with | empty => simp | @insert a s ha ih => simp [*]

private lemma coeff_finset_sum (s : Finset ℕ) (g : ℕ → Polynomial ℤ) (k : ℕ) :
    (∑ r ∈ s, g r).coeff k = ∑ r ∈ s, (g r).coeff k := by
  induction s using Finset.induction with | empty => simp | @insert a s ha ih => simp [*]

private noncomputable def blockPoly (f : Polynomial ℤ) (n₀ m : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (f.natDegree + 1),
    (lucasPowCoeff r m : ℤ) • (Polynomial.taylor (n₀ : ℤ) (Polynomial.hasseDeriv r f))

private lemma blockPoly_eval_sum {f : Polynomial ℤ} {n₀ k u : ℕ} :
    f.eval ((Nat.lucas (2 * k) + n₀ + u : ℕ) : ℤ) =
      (blockPoly f n₀ 0).eval (u : ℤ) +
        ∑ m ∈ Finset.Icc 1 f.natDegree,
          (blockPoly f n₀ m).eval (u : ℤ) * (Nat.lucas (2 * k * m) : ℤ) := by
  let d := f.natDegree
  rw [show ((Nat.lucas (2 * k) + n₀ + u : ℕ) : ℤ) = (Nat.lucas (2 * k) : ℤ) + ((n₀ : ℤ) + u)
    by push_cast; ring, eval_add_eq_sum_hasseDeriv]
  have hterm : ∀ r ∈ Finset.range (d + 1),
      (Polynomial.hasseDeriv r f).eval ((n₀ : ℤ) + u) * (Nat.lucas (2 * k) : ℤ) ^ r =
        ∑ m ∈ Finset.range (d + 1), ((lucasPowCoeff r m : ℤ) *
          (Polynomial.taylor (n₀ : ℤ) (Polynomial.hasseDeriv r f)).eval (u : ℤ)) *
          (if m = 0 then 1 else (Nat.lucas (2 * k * m) : ℤ)) := fun r hr ↦ by
    have hr_le : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [lucas_two_mul_pow k r, Finset.mul_sum,
      Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ d + 1)) (fun m _ hmr ↦ by
        rw [lucasPowCoeff_eq_zero_of_lt (by rw [Finset.mem_range] at hmr; omega)]; simp)]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Polynomial.taylor_eval, add_comm (u : ℤ) (n₀ : ℤ)]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.sum_range_succ']
  have heval_m : ∀ m : ℕ, (blockPoly f n₀ m).eval (u : ℤ) =
      ∑ r ∈ Finset.range (d + 1), (lucasPowCoeff r m : ℤ) *
        (Polynomial.taylor (n₀ : ℤ) (Polynomial.hasseDeriv r f)).eval (u : ℤ) := fun m ↦ by
    simp [blockPoly, eval_finset_sum, d]
  rw [show Finset.Icc 1 f.natDegree = (Finset.range d).map ⟨(· + 1), Nat.succ_injective⟩ by
    ext x; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨_, _⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨a, _, hx⟩ ↦ ⟨by omega, by omega⟩⟩,
    Finset.sum_map]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, mul_one, Function.Embedding.coeFn_mk, heval_m,
    Finset.sum_mul]; rw [add_comm]

private lemma blockPoly_eval_ge_one {f : Polynomial ℤ} {n₀ m u : ℕ} (hm : m ≤ f.natDegree)
    (hderiv : ∀ r ≤ f.natDegree, ∀ n, n₀ ≤ n → 1 ≤ (Polynomial.hasseDeriv r f).eval (n : ℤ)) :
    1 ≤ (blockPoly f n₀ m).eval (u : ℤ) := by
  rw [blockPoly, eval_finset_sum]
  have hnn : ∀ r ∈ Finset.range (f.natDegree + 1), 0 ≤ ((lucasPowCoeff r m : ℤ) •
      Polynomial.taylor (n₀ : ℤ) (Polynomial.hasseDeriv r f)).eval (u : ℤ) := fun r hr ↦ by
    have h1 := hderiv r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) (n₀ + u) (by omega)
    simp only [Polynomial.eval_smul, smul_eq_mul, Polynomial.taylor_eval]
    rw [add_comm (u : ℤ) (n₀ : ℤ)]
    exact mul_nonneg (Int.natCast_nonneg _) (by push_cast at h1; omega)
  have hm1 : 1 ≤ ((lucasPowCoeff m m : ℤ) •
      Polynomial.taylor (n₀ : ℤ) (Polynomial.hasseDeriv m f)).eval (u : ℤ) := by
    have h1 := hderiv m hm (n₀ + u) (by omega)
    simp only [Polynomial.eval_smul, smul_eq_mul, lucasPowCoeff_self, Nat.cast_one, one_mul,
      Polynomial.taylor_eval]
    push_cast at h1; rwa [add_comm (u : ℤ) (n₀ : ℤ)]
  exact hm1.trans (Finset.single_le_sum hnn (Finset.mem_range.mpr (by omega)))

private lemma blockPoly_natDegree_le {f : Polynomial ℤ} {n₀ m : ℕ} :
    (blockPoly f n₀ m).natDegree ≤ f.natDegree - m := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ ↦ ?_
  by_cases hrm : r < m
  · simp [lucasPowCoeff_eq_zero_of_lt hrm]
  · refine (Polynomial.natDegree_smul_le _ _).trans ?_
    rw [Polynomial.natDegree_taylor]
    exact (Polynomial.natDegree_hasseDeriv_le f r).trans (by omega)

private lemma blockPoly_term_coeff_eq_zero (f : Polynomial ℤ) (n₀ : ℕ) {r m k : ℕ}
    (h : f.natDegree - r < k) :
    ((lucasPowCoeff r m : ℤ) • Polynomial.taylor (n₀ : ℤ) (Polynomial.hasseDeriv r f)).coeff k =
      0 := by
  refine Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_smul_le _ _).trans_lt ?_)
  rw [Polynomial.natDegree_taylor]
  exact (Polynomial.natDegree_hasseDeriv_le f r).trans_lt h

private lemma blockPoly_zero_coeff_natDegree {f : Polynomial ℤ} (hf_monic : f.Monic) (n₀ : ℕ) :
    (blockPoly f n₀ 0).coeff f.natDegree = 1 := by
  rw [blockPoly, coeff_finset_sum, Finset.sum_eq_single 0 (fun r hr hr0 ↦
    blockPoly_term_coeff_eq_zero f n₀ (by have := Finset.mem_range.mp hr; omega))
    (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm)]
  simpa [lucasPowCoeff] using hf_monic.leadingCoeff

private lemma blockPoly_zero_coeff_sub_one {f : Polynomial ℤ}
    (hf_deg : 2 ≤ f.natDegree) (n₀ : ℕ) :
    (blockPoly f n₀ 0).coeff (f.natDegree - 1) =
      (Polynomial.hasseDeriv (f.natDegree - 1) f).eval (n₀ : ℤ) := by
  rw [blockPoly, coeff_finset_sum, Finset.sum_eq_single 0 (fun r _ hr0 ↦ ?_)
    (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm)]
  · simp [lucasPowCoeff, Polynomial.taylor_coeff]
  · rcases eq_or_ne r 1 with rfl | hr1
    · simp [lucasPowCoeff]
    · exact blockPoly_term_coeff_eq_zero f n₀ (by omega)

private lemma blockPoly_one_coeff_sub_one {f : Polynomial ℤ} (hf_monic : f.Monic)
    (hf_deg : 2 ≤ f.natDegree) (n₀ : ℕ) :
    (blockPoly f n₀ 1).coeff (f.natDegree - 1) = (f.natDegree : ℤ) := by
  let d := f.natDegree
  rw [blockPoly, coeff_finset_sum, Finset.sum_eq_single 1 (fun r _ hr1 ↦ ?_)
    (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm)]
  · simp only [lucasPowCoeff_self, Nat.cast_one, one_smul]
    have hdeg1 := natDegree_hasseDeriv_of_monic hf_monic (show 1 ≤ d by omega)
    have hlead1 : (Polynomial.hasseDeriv 1 f).leadingCoeff = (d : ℤ) := by
      rw [Polynomial.leadingCoeff, hdeg1, Polynomial.hasseDeriv_coeff,
        show d - 1 + 1 = d by omega, show f.coeff d = 1 from hf_monic, mul_one,
        Nat.choose_one_right]
    rw [← hdeg1, Polynomial.coeff_taylor_natDegree, hlead1]
  · rcases eq_or_ne r 0 with rfl | hr0
    · simp [lucasPowCoeff]
    · exact blockPoly_term_coeff_eq_zero f n₀ (by omega)

/-! ## Part C: Prefix Agreement up to `O(φ ^ (k / d))` -/

private lemma sqrt5_lt_goldenRatio_sq : √5 < φ ^ (2 : ℤ) := by
  have h1 : √5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [show φ ^ (2 : ℤ) = φ ^ 2 by norm_cast, Real.goldenRatio_sq]
  have hphi : φ = (1 + √5) / 2 := rfl; linarith

private lemma sum_reverse_map_succ (d : ℕ) (g : ℕ → ℕ) :
    (((List.range d).reverse.map (· + 1)).map g).sum = ∑ m ∈ Finset.Icc 1 d, g m := by
  induction d with | zero => simp | succ d ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.map_cons, List.sum_cons, ih, Finset.sum_Icc_succ_top (by omega)]; ring

private lemma pairwise_map_nat {l : List ℕ} {g : ℕ → List ℕ} {s : List ℕ → List ℕ → Prop}
    (hl : l.Pairwise (· > ·)) (h : ∀ a ∈ l, ∀ b ∈ l, b < a → s (g a) (g b)) :
    (l.map g).Pairwise s := by
  induction l with | nil => simp | cons a t ih =>
    rw [List.pairwise_cons] at hl; rw [List.map_cons, List.pairwise_cons]
    exact ⟨fun y hy ↦ let ⟨b, hb, heq⟩ := List.mem_map.mp hy; heq ▸ h a List.mem_cons_self b
      (List.mem_cons_of_mem _ hb) (hl.1 b hb),
      ih hl.2 fun x hx y hy ↦ h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩

private lemma zeckendorfDigitSum_poly_indep_of_lt {f : Polynomial ℤ} {n₀ k u : ℕ} (hk : 5 ≤ k)
    (hderiv : ∀ r ≤ f.natDegree, ∀ n, n₀ ≤ n → 1 ≤ (Polynomial.hasseDeriv r f).eval (n : ℤ))
    (hB : ∀ m ≤ f.natDegree, (blockPoly f n₀ m).eval (u : ℤ) < (Nat.fib (k - 4) : ℤ)) :
    zeckendorfPolySeq f (Nat.lucas (2 * k) + n₀ + u) =
      zeckendorfPolySeq f (Nat.lucas (2 * (k + 1)) + n₀ + u) := by
  let d := f.natDegree; let A : ℕ → ℕ := fun m ↦ ((blockPoly f n₀ m).eval (u : ℤ)).toNat
  have hA_pos : ∀ m ≤ d, 1 ≤ A m ∧ A m < Nat.fib (k - 4) := fun m hm ↦ by
    have := blockPoly_eval_ge_one hm hderiv (u := u); have := hB m hm; dsimp [A]; omega
  have hA_cast : ∀ m ≤ d, ((A m : ℕ) : ℤ) = (blockPoly f n₀ m).eval (u : ℤ) := fun m hm ↦ by
    have := blockPoly_eval_ge_one hm hderiv (u := u); dsimp [A]; omega
  have hex_T : ∀ m : ℕ, ∃ T : List ℤ, 1 ≤ m → m ≤ d → IsBergmanRep T ∧
      bergmanSum T = (A m : ℝ) * √5 ∧ ∀ j ∈ T, -((k : ℤ) - 1) ≤ j ∧ j ≤ (k : ℤ) - 3 :=
    fun m ↦ by
      by_cases h : 1 ≤ m ∧ m ≤ d
      · have hfib : (Nat.fib (k - 4) : ℝ) ≤ φ ^ ((k : ℤ) - 4) := by
          have := fib_le_goldenRatio_pow (k - 4)
          rwa [← zpow_natCast, show ((k - 4 : ℕ) : ℤ) = (k : ℤ) - 4 by omega] at this
        have hbnd : (A m : ℝ) * √5 < φ ^ ((k : ℤ) - 2) := by
          have hm := mul_lt_mul'' ((by exact_mod_cast (hA_pos m h.2).2 :
            (A m : ℝ) < (Nat.fib (k - 4) : ℝ)).trans_le hfib) sqrt5_lt_goldenRatio_sq
            (by positivity) (by positivity)
          rwa [← zpow_add₀ Real.goldenRatio_ne_zero, show (k : ℤ) - 4 + 2 = (k : ℤ) - 2 by omega]
            at hm
        obtain ⟨T, hT1, hT2, hT3⟩ := exists_bergmanRep_nat_mul_sqrt5 (hA_pos m h.2).1 hbnd
        exact ⟨T, fun _ _ ↦ ⟨hT1, hT2, fun j hj ↦ by have := hT3 j hj; omega⟩⟩
      · exact ⟨[], fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose T hT_spec using hex_T
  have hsum_k : ∀ k' : ℕ, k ≤ k' →
      zeckendorfDigitSum (f.eval ((Nat.lucas (2 * k') + n₀ + u : ℕ) : ℤ)).toNat =
        (∑ m ∈ Finset.Icc 1 d, (T m).length) + zeckendorfDigitSum (A 0) := fun k' hk' ↦ by
    have hval_nat : (f.eval ((Nat.lucas (2 * k') + n₀ + u : ℕ) : ℤ)).toNat =
        (∑ m ∈ Finset.Icc 1 d, A m * Nat.lucas (2 * k' * m)) + A 0 := by
      have hval_int : f.eval ((Nat.lucas (2 * k') + n₀ + u : ℕ) : ℤ) =
          ((∑ m ∈ Finset.Icc 1 d, A m * Nat.lucas (2 * k' * m)) + A 0 : ℤ) := by
        rw [blockPoly_eval_sum]; push_cast
        rw [← hA_cast 0 (Nat.zero_le d), add_comm ((A 0 : ℕ) : ℤ)]
        exact congrArg (· + _) (Finset.sum_congr rfl fun m hm ↦
          congrArg (· * _) (hA_cast m (Finset.mem_Icc.mp hm).2).symm)
      omega
    let mlist : List ℕ := (List.range d).reverse.map (· + 1)
    let blk : ℕ → List ℕ := fun m ↦ (T m).map fun j ↦ (((2 * k' * m : ℕ) : ℤ) + j).toNat
    let ls : List (List ℕ) := mlist.map blk ++ [(A 0).zeckendorf]
    have hmlist_mem : ∀ m ∈ mlist, 1 ≤ m ∧ m ≤ d := fun m hm ↦ by
      rcases List.mem_map.mp hm with ⟨i, hi, rfl⟩
      have := List.mem_range.mp (List.mem_reverse.mp hi); omega
    have hmlist_gt : mlist.Pairwise (· > ·) := List.pairwise_map.mpr
      ((List.pairwise_reverse.mpr List.pairwise_lt_range).imp fun h ↦ by omega)
    have hblocks_ge2 : ∀ m ∈ mlist, ∀ j ∈ T m, 2 ≤ ((2 * k' * m : ℕ) : ℤ) + j :=
      fun m hm j hj ↦ by
        obtain ⟨hm1, hmd⟩ := hmlist_mem m hm
        push_cast; nlinarith only [((hT_spec m hm1 hmd).2.2 j hj).1,
          show (1 : ℤ) ≤ m by exact_mod_cast hm1, show (5 : ℤ) ≤ k by omega,
          show (k : ℤ) ≤ k' by omega]
    have hblocks_rep : ∀ l ∈ ls, l.IsZeckendorfRep := fun l hl ↦ by
      rcases List.mem_append.mp hl with hb | ha
      · rcases List.mem_map.mp hb with ⟨m, hm, rfl⟩; obtain ⟨hm1, hmd⟩ := hmlist_mem m hm
        exact isZeckendorfRep_shift_of_isBergmanRep (hT_spec m hm1 hmd).1 _ (hblocks_ge2 m hm)
      · rw [List.mem_singleton.mp ha]; exact Nat.isZeckendorfRep_zeckendorf (A 0)
    have hgap_blocks : (mlist.map blk).Pairwise fun l₁ l₂ ↦ ∀ a ∈ l₁, ∀ b ∈ l₂, b + 2 ≤ a :=
      pairwise_map_nat hmlist_gt fun m₁ hm₁ m₂ hm₂ hm_gt a ha b hb ↦ by
        rcases List.mem_map.mp ha with ⟨j₁, hj₁, rfl⟩
        rcases List.mem_map.mp hb with ⟨j₂, hj₂, rfl⟩
        obtain ⟨hm₁1, hm₁d⟩ := hmlist_mem m₁ hm₁; obtain ⟨hm₂1, hm₂d⟩ := hmlist_mem m₂ hm₂
        have hge1 := hblocks_ge2 m₁ hm₁ j₁ hj₁; have hge2 := hblocks_ge2 m₂ hm₂ j₂ hj₂
        have hmul : 2 * (k' : ℤ) * ((m₂ : ℤ) + 1) ≤ 2 * (k' : ℤ) * m₁ :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hm_gt) (by positivity)
        rw [← Int.ofNat_le, Nat.cast_add, Nat.cast_ofNat, Int.toNat_of_nonneg (by omega),
          Int.toNat_of_nonneg (by omega)]
        push_cast; linarith only [((hT_spec m₁ hm₁1 hm₁d).2.2 j₁ hj₁).1,
          ((hT_spec m₂ hm₂1 hm₂d).2.2 j₂ hj₂).2, hmul,
          show (k : ℤ) ≤ k' from Int.ofNat_le.mpr hk']
    have hgap_ls : ls.Pairwise fun l₁ l₂ ↦ ∀ a ∈ l₁, ∀ b ∈ l₂, b + 2 ≤ a := by
      rw [List.pairwise_append]
      refine ⟨hgap_blocks, List.pairwise_singleton _ _, fun l₁ hl₁ l₂ hl₂ a ha b hb ↦ ?_⟩
      rw [List.mem_singleton.mp hl₂] at hb; rcases List.mem_map.mp hl₁ with ⟨m, hm, rfl⟩
      rcases List.mem_map.mp ha with ⟨j₁, hj₁, rfl⟩; obtain ⟨hm1, hmd⟩ := hmlist_mem m hm
      have hge2 := hblocks_ge2 m hm j₁ hj₁
      have hb_le := mem_zeckendorf_lt_of_lt_fib (hA_pos 0 (Nat.zero_le d)).2 b hb
      have h2km : (2 : ℤ) * k ≤ 2 * (k' : ℤ) * m := by
        nlinarith [show (1 : ℤ) ≤ m by exact_mod_cast hm1,
          show (k : ℤ) ≤ k' from Int.ofNat_le.mpr hk']
      rw [← Int.ofNat_le, Nat.cast_add, Nat.cast_ofNat, Int.toNat_of_nonneg (by omega)]
      push_cast; linarith only [((hT_spec m hm1 hmd).2.2 j₁ hj₁).1, h2km,
        show (b : ℤ) + 5 ≤ k by omega]
    have hflat := zeckendorf_flatten_sum hblocks_rep hgap_ls
    have hfib_sum : (ls.map fun l ↦ (l.map Nat.fib).sum).sum =
        (∑ m ∈ Finset.Icc 1 d, A m * Nat.lucas (2 * k' * m)) + A 0 := by
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Nat.sum_zeckendorf_fib, List.map_map]
      have hcongr : mlist.map ((fun l ↦ (l.map Nat.fib).sum) ∘ blk) =
          mlist.map (fun m ↦ A m * Nat.lucas (2 * k' * m)) := List.map_congr_left fun m hm ↦ by
        obtain ⟨hm1, hmd⟩ := hmlist_mem m hm
        simpa [blk, Nat.sum_zeckendorf_fib] using (congrArg (fun l ↦ (l.map Nat.fib).sum)
          (zeckendorf_shift_sum_of_isBergmanRep (hT_spec m hm1 hmd).1 (hT_spec m hm1 hmd).2.1
            (2 * k' * m) (hblocks_ge2 m hm))).symm
      rw [hcongr, sum_reverse_map_succ]
    rw [hval_nat, ← hfib_sum, zeckendorfDigitSum_apply, hflat, List.length_flatten,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, List.map_map,
      show mlist.map (List.length ∘ blk) = mlist.map (fun m ↦ (T m).length) from
        List.map_congr_left fun _ _ ↦ by simp [blk],
      sum_reverse_map_succ d (fun m ↦ (T m).length), zeckendorfDigitSum_apply]
  rw [zeckendorfPolySeq_apply, zeckendorfPolySeq_apply, zeckendorfParitySeq_apply,
    zeckendorfParitySeq_apply, hsum_k k le_rfl, hsum_k (k + 1) (by omega)]

/-! ## Part D: Mismatch Witness at `L_p` and Complexity Lower Bounds -/

private lemma exists_goldenRatio_pow_gt (C : ℝ) : ∃ K : ℕ, C < φ ^ K :=
  pow_unbounded_of_one_lt C Real.one_lt_goldenRatio

private lemma eval_le_const_mul_add_one_pow (P : Polynomial ℤ) {d : ℕ} (hdeg : P.natDegree ≤ d)
    (u : ℕ) :
    P.eval (u : ℤ) ≤
      ((∑ r ∈ Finset.range (d + 1), (P.coeff r).natAbs : ℕ) : ℤ) *
        ((u + 1 : ℕ) : ℤ) ^ d := by
  let C : ℕ := ∑ r ∈ Finset.range (d + 1), (P.coeff r).natAbs
  have hsub : ∑ r ∈ Finset.range (P.natDegree + 1), (P.coeff r).natAbs ≤ C :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [Nat.cast_zero, zero_add, Nat.cast_one, one_pow, mul_one,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    exact Int.le_natAbs.trans (Int.ofNat_le.mpr (natAbs_finset_sum_le.trans
      (Finset.sum_le_sum fun r _ ↦ by rcases eq_or_ne r 0 with rfl | hr0 <;> simp [*])))
  · exact Int.le_natAbs.trans (Int.ofNat_le.mpr
      ((natAbs_eval_le P (Nat.pos_of_ne_zero hu0)).trans (Nat.mul_le_mul hsub
        ((Nat.pow_le_pow_left (by omega) P.natDegree).trans
          (Nat.pow_le_pow_right (by omega) hdeg)))))

private lemma exists_n0_hasseDeriv_ge_one (f : Polynomial ℤ) (hf_monic : f.Monic) :
    ∃ n₀ : ℕ, ∀ r ≤ f.natDegree, ∀ n, n₀ ≤ n →
      1 ≤ (Polynomial.hasseDeriv r f).eval (n : ℤ) := by
  have hex : ∀ r : ℕ, ∃ N_r : ℕ,
      (r ≤ f.natDegree → ∀ n, N_r ≤ n → 1 ≤ (Polynomial.hasseDeriv r f).eval (n : ℤ)) := by
    intro r; by_cases hr : r ≤ f.natDegree
    · obtain ⟨N_r, _, hN_r⟩ := exists_eval_ge_one (Polynomial.hasseDeriv r f)
        (leadingCoeff_hasseDeriv_pos_of_monic hf_monic hr)
      exact ⟨N_r, fun _ ↦ hN_r⟩
    · exact ⟨0, fun h ↦ absurd h hr⟩
  choose N_r hN_r using hex
  exact ⟨Finset.sup (Finset.range (f.natDegree + 1)) N_r, fun r hr n hn ↦
    hN_r r hr n ((Finset.le_sup (Finset.mem_range.mpr (by omega))).trans hn)⟩

private lemma sum_range_eq_list_sum (n : ℕ) (g : ℕ → ℤ) :
    ∑ i ∈ Finset.range n, g i = ((List.range n).map g).sum := by
  induction n with | zero => simp | succ n ih => simp [Finset.sum_range_succ, List.range_succ, ih]

private noncomputable def phiSum (L : List (ℤ × ℤ)) : ℝ :=
  (L.map fun p ↦ (p.1 : ℝ) * φ ^ p.2).sum

private noncomputable def psiSum (L : List (ℤ × ℤ)) : ℝ :=
  (L.map fun p ↦ (p.1 : ℝ) * ψ ^ p.2).sum

private lemma abs_phiSum_le {L : List (ℤ × ℤ)} {E : ℤ} (hL : ∀ q ∈ L, q.2 ≤ E) :
    |phiSum L| ≤ ((L.map fun q ↦ q.1.natAbs).sum : ℝ) * φ ^ E := by
  induction L with | nil => simp [phiSum] | cons q xs ih =>
    simp only [phiSum, List.map_cons, List.sum_cons, add_mul] at ih ⊢
    have hq : |(q.1 : ℝ) * φ ^ q.2| ≤ (q.1.natAbs : ℝ) * φ ^ E := by
      rw [abs_mul, abs_of_pos (zpow_pos Real.goldenRatio_pos _), ← Int.cast_abs,
        Int.abs_eq_natAbs]
      exact mul_le_mul_of_nonneg_left (goldenRatio_zpow_le_iff.mpr (hL q List.mem_cons_self))
        (Nat.cast_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add hq (ih fun r hr ↦ hL r (List.mem_cons_of_mem q hr)))

private lemma abs_psiSum_le {L : List (ℤ × ℤ)} {E : ℤ} (hL : ∀ q ∈ L, -E ≤ q.2) :
    |psiSum L| ≤ ((L.map fun q ↦ q.1.natAbs).sum : ℝ) * φ ^ E := by
  induction L with | nil => simp [psiSum] | cons q xs ih =>
    simp only [psiSum, List.map_cons, List.sum_cons, add_mul] at ih ⊢
    have hq : |(q.1 : ℝ) * ψ ^ q.2| ≤ (q.1.natAbs : ℝ) * φ ^ E := by
      rw [abs_mul, abs_goldenConj_zpow, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact mul_le_mul_of_nonneg_left (goldenRatio_zpow_le_iff.mpr
        (by have := hL q List.mem_cons_self; omega)) (Nat.cast_nonneg _)
    exact (abs_add_le _ _).trans (add_le_add hq (ih fun r hr ↦ hL r (List.mem_cons_of_mem q hr)))

private lemma exists_int_mul_sqrt5_eq (L : List (ℤ × ℤ)) :
    ∃ u v : ℤ, phiSum L * √5 = (u : ℝ) + (v : ℝ) * φ ∧
      -(psiSum L * √5) = (u : ℝ) + (v : ℝ) * ψ := by
  have hsqrt5 : √5 = (-1 : ℤ) + (2 : ℤ) * φ := by
    rw [← Real.goldenRatio_sub_goldenConj, ← Real.one_sub_goldenConj]; push_cast; ring
  have hnsqrt5 : -√5 = (-1 : ℤ) + (2 : ℤ) * ψ := by
    rw [← Real.goldenRatio_sub_goldenConj, ← Real.one_sub_goldenRatio]; push_cast; ring
  induction L with
  | nil => exact ⟨0, 0, by simp [phiSum], by simp [psiSum]⟩
  | cons q xs ih =>
    obtain ⟨u', v', hphi', hpsi'⟩ := ih
    let p₀ : ℤ := q.1 * Int.fib (q.2 - 1); let q₀ : ℤ := q.1 * Int.fib q.2
    let u₀ : ℤ := -p₀ + 2 * q₀; let v₀ : ℤ := 2 * p₀ + q₀
    refine ⟨u₀ + u', v₀ + v', ?_, ?_⟩
    · have : (q.1 : ℝ) * φ ^ q.2 * √5 = (u₀ : ℝ) + (v₀ : ℝ) * φ := by
        rw [goldenRatio_zpow_eq_fib q.2, hsqrt5]; have hsq := Real.goldenRatio_sq
        dsimp [u₀, v₀, p₀, q₀]; push_cast
        linear_combination 2 * ((q.1 : ℝ) * (Int.fib q.2 : ℝ)) * hsq
      simp only [phiSum, List.map_cons, List.sum_cons, add_mul] at hphi' ⊢; push_cast; linarith
    · have : -((q.1 : ℝ) * ψ ^ q.2 * √5) = (u₀ : ℝ) + (v₀ : ℝ) * ψ := by
        rw [show -((q.1 : ℝ) * ψ ^ q.2 * √5) = (q.1 : ℝ) * ψ ^ q.2 * (-√5) by ring,
          goldenConj_zpow_eq_fib q.2, hnsqrt5]; have hsq := Real.goldenConj_sq
        dsimp [u₀, v₀, p₀, q₀]; push_cast
        linear_combination 2 * ((q.1 : ℝ) * (Int.fib q.2 : ℝ)) * hsq
      simp only [psiSum, List.map_cons, List.sum_cons, add_mul, neg_add] at hpsi' ⊢
      push_cast; linarith

private lemma sum_fib_shift_of_bergmanSum_eq_list {S : List ℤ} {L : List (ℤ × ℤ)}
    (hS : bergmanSum S = phiSum L * √5) (M : ℕ) (hge : ∀ j ∈ S, 2 ≤ (M : ℤ) + j) :
    (((S.map fun j ↦ ((M : ℤ) + j).toNat).map Nat.fib).sum : ℤ) =
      (L.map fun p ↦ p.1 * zlucas ((M : ℤ) + p.2)).sum := by
  obtain ⟨u, v, hphi, hpsi⟩ := exists_int_mul_sqrt5_eq L
  have hreal := sum_intFib_shift_of_bergmanSum_eq (hS.trans hphi) (M : ℤ)
  rw [← hphi, ← hpsi] at hreal
  have hL_real : ((L.map fun p ↦ p.1 * zlucas ((M : ℤ) + p.2)).sum : ℝ) =
      (φ ^ (M : ℤ) * phiSum L - ψ ^ (M : ℤ) * (-(psiSum L))) := by
    clear hreal hS hphi hpsi; induction L with | nil => simp [phiSum, psiSum] | cons q xs ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, coe_zlucas_eq,
        phiSum, psiSum] at ih ⊢
      rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero]; linarith
  have heq : ((S.map fun j ↦ Int.fib ((M : ℤ) + j)).sum : ℝ) =
      ((L.map fun p ↦ p.1 * zlucas ((M : ℤ) + p.2)).sum : ℝ) := by
    rw [hreal, hL_real]; field_simp [(by positivity : (√5 : ℝ) ≠ 0)]
  have hfib : (((S.map fun j ↦ ((M : ℤ) + j).toNat).map Nat.fib).sum : ℤ) =
      (S.map fun j ↦ Int.fib ((M : ℤ) + j)).sum := by
    clear heq hL_real hreal hphi hpsi hS; induction S with | nil => simp | cons a T' ih =>
      have ha : 0 ≤ (M : ℤ) + a := by have := hge a List.mem_cons_self; omega
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, ← Int.fib_natCast,
        Int.toNat_of_nonneg ha, ih fun j hj ↦ hge j (List.mem_cons_of_mem a hj)]
  rw [hfib]; exact_mod_cast heq

private noncomputable def lowBlock (f : Polynomial ℤ) (n₀ p : ℕ) : ℤ :=
  (blockPoly f n₀ 0).eval (Nat.lucas p : ℤ) - (Nat.lucas (f.natDegree * p) : ℤ)

private lemma lowBlock_bounds {f : Polynomial ℤ} (hf_monic : f.Monic)
    (hf_deg : 2 ≤ f.natDegree) {n₀ : ℕ}
    (hderiv : ∀ r ≤ f.natDegree, ∀ n, n₀ ≤ n → 1 ≤ (Polynomial.hasseDeriv r f).eval (n : ℤ)) :
    ∃ P_low K_low : ℕ, 2 ≤ P_low ∧ ∀ p : ℕ, P_low ≤ p →
      1 ≤ lowBlock f n₀ p ∧
        (lowBlock f n₀ p : ℝ) < φ ^ (((f.natDegree : ℤ) - 1) * (p : ℤ) + (K_low : ℤ)) := by
  let d := f.natDegree; let P₀ := blockPoly f n₀ 0
  have hP₀_d : P₀.coeff d = 1 := blockPoly_zero_coeff_natDegree hf_monic n₀
  have hP₀_dm1 : 1 ≤ P₀.coeff (d - 1) := by
    rw [blockPoly_zero_coeff_sub_one hf_deg n₀]; exact hderiv (d - 1) (by omega) n₀ le_rfl
  let C_tail : ℕ := ∑ r ∈ Finset.range (d - 1), (P₀.coeff r).natAbs
  let C_err : ℝ := (2 : ℝ) ^ d + 1 + (C_tail : ℝ) * (2 : ℝ) ^ d
  obtain ⟨P_low0, hP_low0⟩ := exists_goldenRatio_pow_gt ((2 : ℝ) ^ (d - 1) * (C_err + 1))
  let C_up : ℝ := (P₀.coeff (d - 1) : ℝ) * (2 : ℝ) ^ d + C_err
  obtain ⟨K_low, hK_low⟩ := exists_goldenRatio_pow_gt C_up
  refine ⟨max P_low0 2, K_low, le_max_right _ _, fun p hp ↦ ?_⟩
  have hp_low0 : P_low0 ≤ p := (le_max_left _ _).trans hp
  have hdecomp : (lowBlock f n₀ p : ℝ) = (P₀.coeff (d - 1) : ℝ) * (Nat.lucas p : ℝ) ^ (d - 1) +
      (((Nat.lucas p : ℝ) ^ d - (Nat.lucas (d * p) : ℝ)) +
        ∑ r ∈ Finset.range (d - 1), (P₀.coeff r : ℝ) * (Nat.lucas p : ℝ) ^ r) := by
    have hlow_int : lowBlock f n₀ p = P₀.coeff (d - 1) * (Nat.lucas p : ℤ) ^ (d - 1) +
        (((Nat.lucas p : ℤ) ^ d - (Nat.lucas (d * p) : ℤ)) +
          ∑ r ∈ Finset.range (d - 1), P₀.coeff r * (Nat.lucas p : ℤ) ^ r) := by
      dsimp [lowBlock]
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
        (blockPoly_natDegree_le (f := f) (n₀ := n₀) (m := 0))), Nat.sub_zero,
        Finset.sum_range_succ, show P₀.coeff f.natDegree = 1 from hP₀_d, one_mul,
        show Finset.range f.natDegree = Finset.range ((d - 1) + 1) by
          congr 1; dsimp [d]; omega,
        Finset.sum_range_succ]
      dsimp only [P₀, d]; ring
    exact_mod_cast (congrArg (Int.cast (R := ℝ)) hlow_int)
  have hpow_err : |(Nat.lucas p : ℝ) ^ d - (Nat.lucas (d * p) : ℝ)| ≤
      ((2 : ℝ) ^ d + 1) * φ ^ (((d : ℤ) - 2) * (p : ℤ)) := by
    rw [coe_lucas_eq, coe_lucas_eq, add_pow, Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, ← pow_mul,
      mul_comm p d]
    have hsum_abs : |∑ j ∈ Finset.range d,
        φ ^ (p * j) * ψ ^ (p * (d - j)) * (d.choose j : ℝ)| ≤
        (2 : ℝ) ^ d * φ ^ (((d : ℤ) - 2) * (p : ℤ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum (g :=
        fun j ↦ (d.choose j : ℝ) * φ ^ (((d : ℤ) - 2) * (p : ℤ))) fun j hj ↦ ?_) ?_)
      · have hj_lt : j < d := Finset.mem_range.mp hj
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg Real.goldenRatio_pos.le _),
          ← zpow_natCast ψ, abs_goldenConj_zpow, abs_of_nonneg (Nat.cast_nonneg _),
          ← zpow_natCast φ, ← zpow_add₀ Real.goldenRatio_ne_zero, mul_comm _ (d.choose j : ℝ)]
        refine mul_le_mul_of_nonneg_left (goldenRatio_zpow_le_iff.mpr ?_) (Nat.cast_nonneg _)
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj_lt.le]
        nlinarith [show (j : ℤ) ≤ (d : ℤ) - 1 by omega]
      · rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun j ↦ (d.choose j : ℝ)) (Finset.range_mono (by omega : d ≤ d + 1))
          (fun _ _ _ ↦ Nat.cast_nonneg _)).trans_eq (by exact_mod_cast Nat.sum_range_choose d))
          (zpow_pos Real.goldenRatio_pos _).le
    have hpsi_abs : |ψ ^ (d * p)| ≤ φ ^ (((d : ℤ) - 2) * (p : ℤ)) := by
      rw [← zpow_natCast ψ, abs_goldenConj_zpow, goldenRatio_zpow_le_iff]
      nlinarith [show (2 : ℤ) ≤ d by omega]
    rw [sub_add_eq_sub_sub, add_sub_cancel_right]; exact (abs_sub _ _).trans (by linarith)
  have htail_err : |∑ r ∈ Finset.range (d - 1), (P₀.coeff r : ℝ) * (Nat.lucas p : ℝ) ^ r| ≤
      ((C_tail : ℝ) * (2 : ℝ) ^ d) * φ ^ (((d : ℤ) - 2) * (p : ℤ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum (g := fun r ↦
      ((P₀.coeff r).natAbs : ℝ) * ((2 : ℝ) ^ d * φ ^ (((d : ℤ) - 2) * (p : ℤ))))
      fun r hr ↦ ?_) (le_of_eq ?_))
    · have hr_lt : r < d - 1 := Finset.mem_range.mp hr
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.lucas p : ℝ) ^ r),
        ← Int.cast_abs, Int.abs_eq_natAbs]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hL := pow_le_pow_left₀ (Nat.cast_nonneg _) (lucas_le_two_mul_goldenRatio_pow p) r
      rw [mul_pow, ← pow_mul, ← zpow_natCast φ] at hL
      have hpr : φ ^ ((p * r : ℕ) : ℤ) ≤ φ ^ (((d : ℤ) - 2) * p) := by
        rw [goldenRatio_zpow_le_iff, Nat.cast_mul]; nlinarith [show (r : ℤ) ≤ d - 2 by omega]
      exact hL.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) hpr
        (zpow_pos Real.goldenRatio_pos _).le (by positivity))
    · rw [← Finset.sum_mul]; dsimp [C_tail]; rw [Nat.cast_sum]; ring
  have herr_bnd : |((Nat.lucas p : ℝ) ^ d - (Nat.lucas (d * p) : ℝ)) +
      ∑ r ∈ Finset.range (d - 1), (P₀.coeff r : ℝ) * (Nat.lucas p : ℝ) ^ r| ≤
      C_err * φ ^ (((d : ℤ) - 2) * (p : ℤ)) :=
    (abs_add_le _ _).trans (by dsimp [C_err]; linarith)
  have hcast_exp : ((p * (d - 1) : ℕ) : ℤ) = ((d : ℤ) - 1) * (p : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; ring
  have hmain_lo : (1 / 2 : ℝ) ^ (d - 1) * φ ^ (((d : ℤ) - 1) * (p : ℤ)) ≤
      (P₀.coeff (d - 1) : ℝ) * (Nat.lucas p : ℝ) ^ (d - 1) := by
    have hpow := pow_le_pow_left₀ (by positivity) (goldenRatio_pow_div_two_le_lucas p) (d - 1)
    rw [div_pow, ← pow_mul, ← zpow_natCast φ, hcast_exp, div_eq_mul_inv, mul_comm,
      ← inv_pow, ← one_div] at hpow
    exact hpow.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hP₀_dm1))
  have hmain_hi : (P₀.coeff (d - 1) : ℝ) * (Nat.lucas p : ℝ) ^ (d - 1) ≤
      (P₀.coeff (d - 1) : ℝ) * (2 : ℝ) ^ d * φ ^ (((d : ℤ) - 1) * (p : ℤ)) := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) (lucas_le_two_mul_goldenRatio_pow p) (d - 1)
    rw [mul_pow, ← pow_mul, ← zpow_natCast φ, hcast_exp] at hpow
    have h2 : (2 : ℝ) ^ (d - 1) ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
    have hc : (0 : ℝ) ≤ P₀.coeff (d - 1) := by exact_mod_cast (by omega : 0 ≤ P₀.coeff (d - 1))
    exact (mul_le_mul_of_nonneg_left hpow hc).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h2 (by positivity)) hc).trans_eq (by ring))
  refine ⟨?_, ?_⟩
  · have h1 : C_err + 1 < (1 / 2 : ℝ) ^ (d - 1) * φ ^ (p : ℤ) := by
      rw [one_div, inv_pow, ← div_eq_inv_mul, lt_div_iff₀ (by positivity), mul_comm (C_err + 1),
        zpow_natCast]
      exact hP_low0.trans_le (pow_le_pow_right₀ Real.one_lt_goldenRatio.le hp_low0)
    have hpos_dm2 : (1 : ℝ) ≤ φ ^ (((d : ℤ) - 2) * p) := by
      rw [← zpow_zero φ, goldenRatio_zpow_le_iff]; nlinarith [show (2 : ℤ) ≤ d by omega]
    have hm := mul_lt_mul_of_pos_right (show (1 : ℝ) < (1 / 2 : ℝ) ^ (d - 1) * φ ^ (p : ℤ) -
      C_err by linarith) (zpow_pos Real.goldenRatio_pos (((d : ℤ) - 2) * p))
    rw [show φ ^ (((d : ℤ) - 1) * p) = φ ^ (p : ℤ) * φ ^ (((d : ℤ) - 2) * p) by
      rw [← zpow_add₀ Real.goldenRatio_ne_zero]; congr 1; ring] at hmain_lo
    exact_mod_cast (by rw [hdecomp]; nlinarith [(abs_le.mp herr_bnd).1] :
      (1 : ℝ) ≤ lowBlock f n₀ p)
  · have hpow_le : φ ^ (((d : ℤ) - 2) * p) ≤ φ ^ (((d : ℤ) - 1) * p) :=
      goldenRatio_zpow_le_iff.mpr (by nlinarith)
    have hup : (lowBlock f n₀ p : ℝ) ≤ C_up * φ ^ (((d : ℤ) - 1) * p) := by
      rw [hdecomp]; dsimp [C_up]
      nlinarith [(abs_le.mp herr_bnd).2, show (0 : ℝ) ≤ C_err by positivity]
    rw [show φ ^ (((d : ℤ) - 1) * p + K_low) = φ ^ K_low * φ ^ (((d : ℤ) - 1) * p) by
      rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_natCast, mul_comm]]
    exact hup.trans_lt (mul_lt_mul_of_pos_right hK_low (zpow_pos Real.goldenRatio_pos _))

private def u1TailPairs (d : ℕ) : List (ℕ × ℕ) :=
  ((List.range (d - 2)).map fun j ↦ (d - 1, j + 1)) ++
    ((List.range (d - 1)).flatMap fun r ↦ (List.range (r + 1)).map (r, ·))

private noncomputable def u1List (f : Polynomial ℤ) (n₀ p : ℕ) : List (ℤ × ℤ) :=
  ((f.natDegree - 1, 0) :: u1TailPairs f.natDegree).map fun x ↦
    ((blockPoly f n₀ 1).coeff x.1 * (x.1.choose x.2 : ℤ) * (-1 : ℤ) ^ (x.2 * p),
      ((x.1 : ℤ) - 2 * (x.2 : ℤ)) * (p : ℤ))

private lemma u1List_eval_eq {f : Polynomial ℤ} (hf_monic : f.Monic)
    (hf_deg : 2 ≤ f.natDegree) (n₀ p k : ℕ) :
    (blockPoly f n₀ 1).eval (Nat.lucas p : ℤ) * (Nat.lucas (2 * k) : ℤ) -
        (f.natDegree : ℤ) * (-1 : ℤ) ^ ((f.natDegree - 1) * p) *
          zlucas (2 * (k : ℤ) - ((f.natDegree : ℤ) - 1) * (p : ℤ)) =
      ((u1List f n₀ p).map fun q ↦ q.1 * zlucas (2 * (k : ℤ) + q.2)).sum := by
  let d := f.natDegree; let P₁ := blockPoly f n₀ 1
  have hP₁_deg : P₁.natDegree < d :=
    (blockPoly_natDegree_le (f := f) (n₀ := n₀) (m := 1)).trans_lt (by omega)
  let term : ℕ → ℕ → ℤ := fun r j ↦
    P₁.coeff r * (r.choose j : ℤ) * (-1 : ℤ) ^ (j * p) *
      zlucas (2 * (k : ℤ) + ((r : ℤ) - 2 * (j : ℤ)) * (p : ℤ))
  have hmul : P₁.eval (Nat.lucas p : ℤ) * (Nat.lucas (2 * k) : ℤ) =
      ∑ r ∈ Finset.range d, ∑ j ∈ Finset.range (r + 1), term r j := by
    rw [Polynomial.eval_eq_sum_range' hP₁_deg, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_assoc, lucas_pow_mul_lucas_even p r k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [term]; ring
  have hsplit : ∑ r ∈ Finset.range d, ∑ j ∈ Finset.range (r + 1), term r j =
      (∑ r ∈ Finset.range (d - 1), ∑ j ∈ Finset.range (r + 1), term r j) +
        (term (d - 1) 0 + ∑ j ∈ Finset.range (d - 2), term (d - 1) (j + 1) +
          term (d - 1) (d - 1)) := by
    rw [show d = (d - 1) + 1 by omega, Finset.sum_range_succ, show d - 1 + 1 = d by omega]
    congr 1; rw [show Finset.range d = Finset.range ((d - 1) + 1) by congr 1; omega,
      Finset.sum_range_succ, show Finset.range (d - 1) = Finset.range ((d - 2) + 1) by
        congr 1; omega, Finset.sum_range_succ']; ring
  have htop_last : term (d - 1) (d - 1) = (d : ℤ) * (-1 : ℤ) ^ ((d - 1) * p) *
      zlucas (2 * (k : ℤ) - ((d : ℤ) - 1) * p) := by
    dsimp [term]; rw [blockPoly_one_coeff_sub_one hf_monic hf_deg n₀, Nat.choose_self,
      Nat.cast_one, mul_one, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; congr 2; ring
  have hflat : ∀ (l : List ℕ) (h : ℕ → List ℤ),
      (l.flatMap h).sum = (l.map fun a ↦ (h a).sum).sum := fun l h ↦ by induction l <;> simp [*]
  have hlist_eq : ((u1List f n₀ p).map fun q ↦ q.1 * zlucas (2 * (k : ℤ) + q.2)).sum =
      term (d - 1) 0 + (∑ j ∈ Finset.range (d - 2), term (d - 1) (j + 1)) +
        ∑ r ∈ Finset.range (d - 1), ∑ j ∈ Finset.range (r + 1), term r j := by
    change ((((d - 1, 0) :: u1TailPairs d).map _).map _).sum = _
    rw [List.map_map]; change (((d - 1, 0) :: u1TailPairs d).map fun x ↦ term x.1 x.2).sum = _
    rw [u1TailPairs, List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_map,
      show (List.map ((fun x : ℕ × ℕ ↦ term x.1 x.2) ∘ fun j ↦ (d - 1, j + 1))
        (List.range (d - 2))).sum = ∑ j ∈ Finset.range (d - 2), term (d - 1) (j + 1) from
        (sum_range_eq_list_sum (d - 2) _).symm, List.map_flatMap, hflat, sum_range_eq_list_sum,
      ← add_assoc]
    congr 2; refine List.map_congr_left fun r _ ↦ ?_
    rw [List.map_map, ← sum_range_eq_list_sum]; rfl
  rw [hmul, hsplit, htop_last, hlist_eq]; ring

private lemma u1_bergman_rep {f : Polynomial ℤ} (hf_monic : f.Monic)
    (hf_deg : 2 ≤ f.natDegree) (n₀ : ℕ) :
    ∃ P₁ K₁ : ℕ, 2 ≤ P₁ ∧ ∀ p : ℕ, P₁ ≤ p →
      ∃ S₁ : List ℤ, IsBergmanRep S₁ ∧ bergmanSum S₁ = phiSum (u1List f n₀ p) * √5 ∧
        ∀ j ∈ S₁, -(((f.natDegree : ℤ) - 2) * (p : ℤ) + (K₁ : ℤ) + 1) ≤ j ∧
          j ≤ ((f.natDegree : ℤ) - 1) * (p : ℤ) + (K₁ : ℤ) - 1 := by
  let d := f.natDegree; let P₁_poly := blockPoly f n₀ 1
  let tailList : ℕ → List (ℤ × ℤ) := fun p ↦ (u1TailPairs d).map fun x ↦
    (P₁_poly.coeff x.1 * (x.1.choose x.2 : ℤ) * (-1 : ℤ) ^ (x.2 * p),
      ((x.1 : ℤ) - 2 * (x.2 : ℤ)) * (p : ℤ))
  let M_tail : ℕ :=
    ((u1TailPairs d).map fun x ↦ (P₁_poly.coeff x.1).natAbs * x.1.choose x.2).sum + 1
  have htail_exp : ∀ (p : ℕ) (q : ℤ × ℤ), q ∈ tailList p →
      -(((d : ℤ) - 2) * p) ≤ q.2 ∧ q.2 ≤ ((d : ℤ) - 2) * p := fun p q hq ↦ by
    rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩
    have hx_bnd : -(d : ℤ) + 2 ≤ (x.1 : ℤ) - 2 * x.2 ∧ (x.1 : ℤ) - 2 * x.2 ≤ (d : ℤ) - 2 := by
      dsimp [u1TailPairs] at hx; rcases List.mem_append.mp hx with hx1 | hx2
      · rcases List.mem_map.mp hx1 with ⟨j, hj, rfl⟩; have := List.mem_range.mp hj; omega
      · rcases List.mem_flatMap.mp hx2 with ⟨r, hr, hxj⟩
        rcases List.mem_map.mp hxj with ⟨j, hj, rfl⟩
        have := List.mem_range.mp hr; have := List.mem_range.mp hj; omega
    exact ⟨by nlinarith, by nlinarith⟩
  have htail_sum : ∀ p : ℕ, ((tailList p).map fun q ↦ (q.1.natAbs : ℝ)).sum ≤ (M_tail : ℝ) :=
    fun p ↦ by
      have hL : ∀ L : List (ℕ × ℕ), (L.map fun x ↦ (P₁_poly.coeff x.1 *
            (x.1.choose x.2 : ℤ) * (-1 : ℤ) ^ (x.2 * p)).natAbs).sum =
          (L.map fun x ↦ (P₁_poly.coeff x.1).natAbs * x.1.choose x.2).sum := fun L ↦ by
        induction L <;> simp [Int.natAbs_mul, Int.natAbs_pow]
      have h1 : ((tailList p).map fun q ↦ (q.1.natAbs : ℝ)).sum =
          (((u1TailPairs d).map fun x ↦
            (P₁_poly.coeff x.1).natAbs * x.1.choose x.2).sum : ℕ) := by
        rw [show (fun q : ℤ × ℤ ↦ (q.1.natAbs : ℝ)) = Nat.cast ∘ (·.1.natAbs) from rfl,
          ← List.map_map, ← Nat.cast_list_sum]; congr 1
        dsimp only [tailList]; rw [List.map_map]; exact hL (u1TailPairs d)
      rw [h1]; exact_mod_cast Nat.le_succ _
  obtain ⟨P₁0, hP₁0⟩ := exists_goldenRatio_pow_gt (M_tail : ℝ)
  obtain ⟨K₁, hK₁⟩ := exists_goldenRatio_pow_gt (((d : ℝ) + M_tail) * √5)
  refine ⟨max P₁0 2, K₁, le_max_right _ _, fun p hp ↦ ?_⟩
  have hp_ge : P₁0 ≤ p := (le_max_left _ _).trans hp
  have hu1_eq : u1List f n₀ p = ((d : ℤ), ((d : ℤ) - 1) * p) :: tailList p := by
    dsimp [u1List, tailList, P₁_poly]; rw [List.map_cons]; congr 1; ext
    · simpa [d] using blockPoly_one_coeff_sub_one hf_monic hf_deg n₀
    · simp [Nat.cast_sub (by omega : 1 ≤ f.natDegree), d, mul_comm]
  have hphi_tail : |phiSum (tailList p)| ≤ (M_tail : ℝ) * φ ^ (((d : ℤ) - 2) * p) :=
    (abs_phiSum_le fun q hq ↦ (htail_exp p q hq).2).trans
      (mul_le_mul_of_nonneg_right (htail_sum p) (zpow_pos Real.goldenRatio_pos _).le)
  have hpsi_tail : |psiSum (tailList p)| ≤ (M_tail : ℝ) * φ ^ (((d : ℤ) - 2) * p) :=
    (abs_psiSum_le fun q hq ↦ (htail_exp p q hq).1).trans
      (mul_le_mul_of_nonneg_right (htail_sum p) (zpow_pos Real.goldenRatio_pos _).le)
  have hphi_u1 : phiSum (u1List f n₀ p) =
      (d : ℝ) * φ ^ (((d : ℤ) - 1) * p) + phiSum (tailList p) := by
    rw [hu1_eq, phiSum, List.map_cons, List.sum_cons, Int.cast_natCast]; rfl
  have hphi_pos : 0 < phiSum (u1List f n₀ p) := by
    have hmul : (M_tail : ℝ) * φ ^ (((d : ℤ) - 2) * p) < φ ^ (((d : ℤ) - 1) * p) := by
      rw [show φ ^ (((d : ℤ) - 1) * p) = φ ^ (p : ℤ) * φ ^ (((d : ℤ) - 2) * p) by
        rw [← zpow_add₀ Real.goldenRatio_ne_zero]; congr 1; ring]
      exact mul_lt_mul_of_pos_right (zpow_natCast φ p ▸ hP₁0.trans_le
        (pow_le_pow_right₀ Real.one_lt_goldenRatio.le hp_ge)) (zpow_pos Real.goldenRatio_pos _)
    have := (abs_le.mp hphi_tail).1; have : (2 : ℝ) ≤ d := by exact_mod_cast hf_deg
    nlinarith [zpow_pos Real.goldenRatio_pos (((d : ℤ) - 1) * p)]
  have hpsi_abs : |psiSum (u1List f n₀ p)| ≤ ((d : ℝ) + M_tail) * φ ^ (((d : ℤ) - 2) * p) := by
    have hhead_psi : |(d : ℝ) * ψ ^ (((d : ℤ) - 1) * p)| ≤ (d : ℝ) * φ ^ (((d : ℤ) - 2) * p) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d), abs_goldenConj_zpow]
      exact mul_le_mul_of_nonneg_left (goldenRatio_zpow_le_iff.mpr
        (by nlinarith [show (2 : ℤ) ≤ d by omega])) (Nat.cast_nonneg _)
    rw [hu1_eq, psiSum, List.map_cons, List.sum_cons, Int.cast_natCast]
    exact (abs_add_le _ _).trans (by change _ + |psiSum (tailList p)| ≤ _; linarith)
  obtain ⟨u, v, hphi_uv, hpsi_uv⟩ := exists_int_mul_sqrt5_eq (u1List f n₀ p)
  obtain ⟨S₁, hS₁_rep, hS₁_sum⟩ :=
    exists_bergmanRep u v (hphi_uv ▸ mul_pos hphi_pos (by positivity))
  have hS₁_conj := bergmanConjSum_eq_of_bergmanSum_eq hS₁_sum
  rw [← hphi_uv] at hS₁_sum; rw [← hpsi_uv] at hS₁_conj
  have hbnd_mul : ∀ (val : ℝ) (E : ℤ), val ≤ ((d : ℝ) + M_tail) * φ ^ E →
      val * √5 < φ ^ (E + K₁) := fun val E hval ↦ by
    rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_natCast, mul_comm (φ ^ E)]
    refine (mul_le_mul_of_nonneg_right hval (Real.sqrt_nonneg 5)).trans_lt ?_
    rw [mul_assoc, mul_comm (φ ^ E) √5, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hK₁ (zpow_pos Real.goldenRatio_pos _)
  have hup_lt : bergmanSum S₁ < φ ^ (((d : ℤ) - 1) * p + K₁) := by
    have := goldenRatio_zpow_le_iff.mpr (by nlinarith : ((d : ℤ) - 2) * p ≤ ((d : ℤ) - 1) * p)
    have := (abs_le.mp hphi_tail).2; exact hS₁_sum ▸ hbnd_mul _ _ (by rw [hphi_u1]; nlinarith)
  have hdn_lt : |bergmanConjSum S₁| < φ ^ (((d : ℤ) - 2) * p + K₁) := by
    rw [hS₁_conj, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < √5)]
    exact hbnd_mul _ _ hpsi_abs
  refine ⟨S₁, hS₁_rep, hS₁_sum, fun j hj ↦ ⟨?_, ?_⟩⟩
  · have := forall_ge_of_abs_bergmanConjSum_lt hS₁_rep hdn_lt j hj; dsimp only [d] at this; omega
  · have := forall_le_of_bergmanSum_lt hS₁_rep hup_lt j hj; dsimp only [d] at this; omega

private lemma um_bergman_rep {f : Polynomial ℤ} {n₀ : ℕ}
    (hderiv : ∀ r ≤ f.natDegree, ∀ n, n₀ ≤ n → 1 ≤ (Polynomial.hasseDeriv r f).eval (n : ℤ)) :
    ∃ K_um : ℕ, ∀ m ∈ Finset.Icc 2 f.natDegree, ∀ p : ℕ,
      let A := ((blockPoly f n₀ m).eval (Nat.lucas p : ℤ)).toNat
      ∃ S : List ℤ, IsBergmanRep S ∧ bergmanSum S = (A : ℝ) * √5 ∧
        ∀ j ∈ S, -(((f.natDegree - m : ℕ) : ℤ) * (p : ℤ) + (K_um : ℤ) + 1) ≤ j ∧
          j ≤ ((f.natDegree - m : ℕ) : ℤ) * (p : ℤ) + (K_um : ℤ) - 1 := by
  let d := f.natDegree
  let C_hi : ℕ :=
    (∑ m ∈ Finset.Icc 2 d, ∑ r ∈ Finset.range (d + 1), ((blockPoly f n₀ m).coeff r).natAbs) + 1
  obtain ⟨K_um, hK_um⟩ := exists_goldenRatio_pow_gt ((C_hi : ℝ) * (2 : ℝ) ^ d * √5)
  refine ⟨K_um, fun m hm p ↦ ?_⟩
  have hmd : m ≤ d := (Finset.mem_Icc.mp hm).2
  let A : ℕ := ((blockPoly f n₀ m).eval (Nat.lucas p : ℤ)).toNat
  have hA1 := blockPoly_eval_ge_one hmd hderiv (u := Nat.lucas p) (n₀ := n₀)
  have hA_bnd : (A : ℝ) * √5 < φ ^ (((d - m : ℕ) : ℤ) * p + K_um) := by
    have hsum_le : ∑ r ∈ Finset.range ((blockPoly f n₀ m).natDegree + 1),
        ((blockPoly f n₀ m).coeff r).natAbs ≤ C_hi :=
      (Finset.sum_le_sum_of_subset (Finset.range_mono (by
        have := blockPoly_natDegree_le (f := f) (n₀ := n₀) (m := m)
        dsimp only [d]; omega))).trans ((Finset.single_le_sum (f := fun m' ↦
          ∑ r ∈ Finset.range (d + 1), ((blockPoly f n₀ m').coeff r).natAbs)
          (fun _ _ ↦ Nat.zero_le _) hm).trans (Nat.le_succ _))
    have hnat_le : A ≤ C_hi * (Nat.lucas p) ^ (d - m) := by
      have h1 := natAbs_eval_le (blockPoly f n₀ m) (Nat.one_le_lucas p)
      rw [show ((blockPoly f n₀ m).eval (Nat.lucas p : ℤ)).natAbs = A by omega] at h1
      exact h1.trans (Nat.mul_le_mul hsum_le
        (Nat.pow_le_pow_right (Nat.one_le_lucas p) blockPoly_natDegree_le))
    have hLp := pow_le_pow_left₀ (Nat.cast_nonneg _) (lucas_le_two_mul_goldenRatio_pow p) (d - m)
    rw [mul_pow, ← pow_mul, ← zpow_natCast φ,
      show ((p * (d - m) : ℕ) : ℤ) = ((d - m : ℕ) : ℤ) * p by push_cast; ring] at hLp
    have hreal_le : (A : ℝ) ≤ (C_hi : ℝ) * (2 : ℝ) ^ d * φ ^ (((d - m : ℕ) : ℤ) * p) :=
      (by exact_mod_cast hnat_le : (A : ℝ) ≤ (C_hi : ℝ) * (Nat.lucas p : ℝ) ^ (d - m)).trans
        ((mul_le_mul_of_nonneg_left (hLp.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (by omega : d - m ≤ d)) (by positivity)))
          (Nat.cast_nonneg _)).trans_eq (by ring))
    rw [show φ ^ (((d - m : ℕ) : ℤ) * p + K_um) = φ ^ K_um * φ ^ (((d - m : ℕ) : ℤ) * p) by
      rw [zpow_add₀ Real.goldenRatio_ne_zero, zpow_natCast, mul_comm]]
    have h1 := mul_le_mul_of_nonneg_right hreal_le (by positivity : (0 : ℝ) ≤ √5)
    have h2 := mul_lt_mul_of_pos_right hK_um
      (zpow_pos Real.goldenRatio_pos (((d - m : ℕ) : ℤ) * p))
    linarith
  obtain ⟨S, hS1, hS2, hS3⟩ := exists_bergmanRep_nat_mul_sqrt5 (by dsimp [A]; omega) hA_bnd
  exact ⟨S, hS1, hS2, fun j hj ↦ by have := hS3 j hj; dsimp only [d] at this; omega⟩

private lemma sum_reverse_map_add_two (n : ℕ) (g : ℕ → ℕ) :
    (((List.range n).reverse.map (· + 2)).map g).sum = ∑ m ∈ Finset.Icc 2 (n + 1), g m := by
  induction n with | zero => simp | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.map_cons, List.sum_cons, ih,
      Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 2), add_comm]

private lemma natAbs_le_sum_natAbs (l : List ℤ) {j : ℤ} (hj : j ∈ l) :
    j.natAbs ≤ (l.map Int.natAbs).sum := by
  induction l with | nil => simp at hj | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hj with rfl | hj' <;> [omega; exact (ih hj').trans (by omega)]

private lemma poly_digitSum_at_lucas {f : Polynomial ℤ} (hf_monic : f.Monic)
    (hf_deg : 2 ≤ f.natDegree) (hf_nonneg : ∀ n : ℕ, 0 ≤ f.eval (n : ℤ)) {n₀ : ℕ}
    (hderiv : ∀ r ≤ f.natDegree, ∀ n, n₀ ≤ n → 1 ≤ (Polynomial.hasseDeriv r f).eval (n : ℤ))
    (T_bnd : ℕ) :
    ∃ P₀ : ℕ, 2 ≤ P₀ ∧ ∃ C_base : ℕ → ℕ, ∀ p k : ℕ, ∀ t : ℤ, ∀ B : List ℤ,
      P₀ ≤ p → t.natAbs ≤ T_bnd → 2 * (k : ℤ) = (2 * (f.natDegree : ℤ) - 1) * (p : ℤ) + t →
      IsBergmanRep B → (∀ j ∈ B, j.natAbs ≤ T_bnd) →
      bergmanSum B = (1 + (-1 : ℝ) ^ ((f.natDegree - 1) * p) * (f.natDegree : ℝ) * φ ^ t) * √5 →
      zeckendorfDigitSum (f.eval ((Nat.lucas (2 * k) + n₀ + Nat.lucas p : ℕ) : ℤ)).toNat =
        C_base p + B.length := by
  let d := f.natDegree
  obtain ⟨P_low, K_low, _, hlow_bnd⟩ := lowBlock_bounds hf_monic hf_deg hderiv
  obtain ⟨P₁, K₁, _, hu1_rep⟩ := u1_bergman_rep hf_monic hf_deg n₀
  obtain ⟨K_um, hum_rep⟩ := um_bergman_rep hderiv
  choose S_um hS_um using fun p m ↦ if hm : m ∈ Finset.Icc 2 d then
    Exists.imp (fun _ h _ ↦ h) (hum_rep m hm p) else ⟨[], fun h ↦ absurd h hm⟩
  choose S₁ hS₁ using fun p ↦ if hp : P₁ ≤ p then
    Exists.imp (fun _ h _ ↦ h) (hu1_rep p hp) else ⟨[], fun h ↦ absurd h hp⟩
  let P₀ := max P_low (max P₁ (2 * T_bnd + K_low + K₁ + 2 * K_um + 10))
  refine ⟨P₀, by omega, fun p ↦ (∑ m ∈ Finset.Icc 2 d, (S_um p m).length) +
    (S₁ p).length + zeckendorfDigitSum (lowBlock f n₀ p).toNat, ?_⟩
  intro p k t B hp ht h2k hB hB_bnd hB_sum
  have hp_low : P_low ≤ p := (le_max_left _ _).trans hp
  have hp_u1 : P₁ ≤ p := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
  have hp_big : (2 * (T_bnd : ℤ) + K_low + K₁ + 2 * K_um + 10) ≤ p := by
    exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hp
  have hd_ge2 : (2 : ℤ) ≤ d := by exact_mod_cast hf_deg
  have ht_bnd : -(T_bnd : ℤ) ≤ t ∧ t ≤ T_bnd := by omega
  obtain ⟨hlow1, hlow_lt⟩ := hlow_bnd p hp_low
  obtain ⟨hS₁_rep, hS₁_sum, hS₁_mem⟩ := hS₁ p hp_u1
  let mlist : List ℕ := (List.range (d - 1)).reverse.map (· + 2)
  have hmlist_mem : ∀ m ∈ mlist, m ∈ Finset.Icc 2 d := fun m hm ↦ by
    rcases List.mem_map.mp hm with ⟨i, hi, rfl⟩
    have := List.mem_range.mp (List.mem_reverse.mp hi)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmlist_gt : mlist.Pairwise (· > ·) := List.pairwise_map.mpr
    ((List.pairwise_reverse.mpr List.pairwise_lt_range).imp fun h ↦ by omega)
  let um_block : ℕ → List ℕ := fun m ↦ (S_um p m).map fun j ↦ (((2 * k * m : ℕ) : ℤ) + j).toNat
  let u1_block : List ℕ := (S₁ p).map fun j ↦ (((2 * k : ℕ) : ℤ) + j).toNat
  let mid_block : List ℕ := B.map fun j ↦ (((d * p : ℕ) : ℤ) + j).toNat
  let low_zeck : List ℕ := (lowBlock f n₀ p).toNat.zeckendorf
  let ls : List (List ℕ) := mlist.map um_block ++ [u1_block, mid_block, low_zeck]
  have hlow_mem : ∀ b ∈ low_zeck, (b : ℤ) ≤ ((d : ℤ) - 1) * p + K_low + 1 := fun b hb ↦ by
    have hpow := goldenRatio_pow_le_fib_add_two ((d - 1) * p + K_low)
    have hcast2 : (((d - 1) * p + K_low : ℕ) : ℤ) = ((d : ℤ) - 1) * p + K_low := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [← zpow_natCast, hcast2] at hpow
    have hlt_fib : (lowBlock f n₀ p).toNat < Nat.fib ((d - 1) * p + K_low + 2) := by
      exact_mod_cast ((by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ lowBlock f n₀ p) :
        ((lowBlock f n₀ p).toNat : ℝ) = (lowBlock f n₀ p : ℝ)) ▸ hlow_lt.trans_le hpow)
    have hb_lt := mem_zeckendorf_lt_of_lt_fib hlt_fib b hb
    rw [← hcast2]; exact_mod_cast Nat.le_of_lt_succ hb_lt
  have hmid_ge2 : ∀ j ∈ B, 2 ≤ ((d * p : ℕ) : ℤ) + j := fun j hj ↦ by
    have := hB_bnd j hj; have : 2 * (p : ℤ) ≤ ((d * p : ℕ) : ℤ) := by rw [Nat.cast_mul]; nlinarith
    omega
  have hmid_mem : ∀ a ∈ mid_block,
      (d : ℤ) * p - T_bnd ≤ a ∧ (a : ℤ) ≤ (d : ℤ) * p + T_bnd := fun a ha ↦ by
    rcases List.mem_map.mp ha with ⟨j, hj, rfl⟩
    have := hB_bnd j hj; have hge := hmid_ge2 j hj
    rw [Int.toNat_of_nonneg (by omega), Nat.cast_mul]; omega
  have hu1_ge2 : ∀ j ∈ S₁ p, 2 ≤ ((2 * k : ℕ) : ℤ) + j := fun j hj ↦ by
    have := (hS₁_mem j hj).1; push_cast at h2k ⊢; nlinarith
  have hu1_mem : ∀ a ∈ u1_block, ((d : ℤ) + 1) * p + t - K₁ - 1 ≤ a ∧
      (a : ℤ) ≤ (3 * (d : ℤ) - 2) * p + t + K₁ - 1 := fun a ha ↦ by
    rcases List.mem_map.mp ha with ⟨j, hj, rfl⟩
    obtain ⟨hj1, hj2⟩ := hS₁_mem j hj; have hge := hu1_ge2 j hj
    rw [Int.toNat_of_nonneg (by omega)]; push_cast at h2k ⊢; exact ⟨by linarith, by linarith⟩
  have hum_bnd : ∀ m ∈ Finset.Icc 2 d, ∀ j ∈ S_um p m,
      (2 * (d : ℤ) * m - d) * p + m * t - K_um - 1 ≤ ((2 * k * m : ℕ) : ℤ) + j ∧
      ((2 * k * m : ℕ) : ℤ) + j ≤ (2 * (d : ℤ) * m - 2 * m + d) * p + m * t + K_um - 1 :=
    fun m hm j hj ↦ by
      obtain ⟨hj1, hj2⟩ := (hS_um p m hm).2.2 j hj
      rw [Nat.cast_sub (Finset.mem_Icc.mp hm).2] at hj1 hj2
      have hprod : ((2 * k * m : ℕ) : ℤ) = ((2 * (d : ℤ) - 1) * p + t) * m := by
        push_cast; dsimp only [d] at h2k ⊢; rw [h2k]
      exact ⟨by nlinarith only [hj1, hprod], by nlinarith only [hj2, hprod]⟩
  have hum_ge2 : ∀ m ∈ Finset.Icc 2 d, ∀ j ∈ S_um p m, 2 ≤ ((2 * k * m : ℕ) : ℤ) + j :=
    fun m hm j hj ↦ by
      have hm_z : (2 : ℤ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have h1 : 2 * (m : ℤ) * p ≤ (2 * (d : ℤ) * m - d) * p :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hd_ge2, hm_z]) (Int.natCast_nonneg p)
      have h2 : -(T_bnd : ℤ) * m ≤ m * t := by nlinarith only [ht_bnd.1, hm_z]
      have h3 : 2 * ((K_um : ℤ) + 10) ≤ m * (2 * (p : ℤ) - T_bnd) := by
        nlinarith only [hm_z, show (K_um : ℤ) + 10 ≤ 2 * (p : ℤ) - T_bnd by omega]
      linarith only [(hum_bnd m hm j hj).1, h1, h2, h3]
  have hum_mem : ∀ m ∈ Finset.Icc 2 d, ∀ a ∈ um_block m,
      (2 * (d : ℤ) * m - d) * p + m * t - K_um - 1 ≤ a ∧
      (a : ℤ) ≤ (2 * (d : ℤ) * m - 2 * m + d) * p + m * t + K_um - 1 := fun m hm a ha ↦ by
    rcases List.mem_map.mp ha with ⟨j, hj, rfl⟩
    have hge := hum_ge2 m hm j hj; rw [Int.toNat_of_nonneg (by omega)]; exact hum_bnd m hm j hj
  have hrep_ls : ∀ l ∈ ls, l.IsZeckendorfRep := fun l hl ↦ by
    rcases List.mem_append.mp hl with hl_um | hl_rest
    · rcases List.mem_map.mp hl_um with ⟨m, hm, rfl⟩
      exact isZeckendorfRep_shift_of_isBergmanRep (hS_um p m (hmlist_mem m hm)).1 _
        (hum_ge2 m (hmlist_mem m hm))
    · rcases List.mem_cons.mp hl_rest with rfl | hl2
      · exact isZeckendorfRep_shift_of_isBergmanRep hS₁_rep _ hu1_ge2
      · rcases List.mem_cons.mp hl2 with rfl | hl3
        · exact isZeckendorfRep_shift_of_isBergmanRep hB _ hmid_ge2
        · rw [List.mem_singleton.mp hl3]; exact Nat.isZeckendorfRep_zeckendorf _
  have hgap_um : (mlist.map um_block).Pairwise (fun l₁ l₂ ↦ ∀ a ∈ l₁, ∀ b ∈ l₂, b + 2 ≤ a) :=
    pairwise_map_nat hmlist_gt fun m₁ hm₁ m₂ hm₂ hm_gt a ha b hb ↦ by
      have ha_lo := (hum_mem m₁ (hmlist_mem m₁ hm₁) a ha).1
      have hb_hi := (hum_mem m₂ (hmlist_mem m₂ hm₂) b hb).2
      have hm₁_ge : (m₂ : ℤ) + 1 ≤ m₁ := by exact_mod_cast hm_gt
      have hm₂_ge : (2 : ℤ) ≤ m₂ := by exact_mod_cast (Finset.mem_Icc.mp (hmlist_mem m₂ hm₂)).1
      have hp1 : 4 * ((m₁ : ℤ) - m₂) * p ≤ (2 * (d : ℤ) * (m₁ - m₂ - 1) + 2 * m₂) * p :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hd_ge2, hm₁_ge, hm₂_ge])
          (Int.natCast_nonneg p)
      have hp2 : 4 * (p : ℤ) + t ≤ ((m₁ : ℤ) - m₂) * (4 * (p : ℤ) + t) := by
        nlinarith only [hm₁_ge,
          show (0 : ℤ) ≤ 4 * (p : ℤ) + t by linarith only [hp_big, ht_bnd.1]]
      rw [← Int.ofNat_le]; push_cast; linarith only [ha_lo, hb_hi, hp1, hp2, hp_big, ht_bnd.1]
  have hgap_tail : [u1_block, mid_block, low_zeck].Pairwise
      (fun l₁ l₂ ↦ ∀ a ∈ l₁, ∀ b ∈ l₂, b + 2 ≤ a) := by
    rw [List.pairwise_cons, List.pairwise_cons]
    refine ⟨fun l₂ hl₂ a ha b hb ↦ ?_, fun l₂ hl₂ a ha b hb ↦ ?_, List.pairwise_singleton _ _⟩
    · have ha_lo := (hu1_mem a ha).1; rw [← Int.ofNat_le]; push_cast
      rcases List.mem_cons.mp hl₂ with rfl | hl₃
      · linarith [(hmid_mem b hb).2]
      · linarith [hlow_mem b (List.mem_singleton.mp hl₃ ▸ hb)]
    · have ha_lo := (hmid_mem a ha).1
      have hb_hi := hlow_mem b (List.mem_singleton.mp hl₂ ▸ hb)
      rw [← Int.ofNat_le]; push_cast; linarith
  have htail_hi : ∀ l₂ ∈ [u1_block, mid_block, low_zeck],
      ∀ b ∈ l₂, (b : ℤ) ≤ (3 * (d : ℤ) - 2) * p + t + K₁ - 1 := fun l₂ hl₂ b hb ↦ by
    rcases List.mem_cons.mp hl₂ with rfl | hl₃
    · exact (hu1_mem b hb).2
    · rcases List.mem_cons.mp hl₃ with rfl | hl₄
      · nlinarith only [(hmid_mem b hb).2, hd_ge2, hp_big, ht_bnd.1]
      · nlinarith only [hlow_mem b (List.mem_singleton.mp hl₄ ▸ hb), hd_ge2, hp_big, ht_bnd.1]
  have hgap_ls : ls.Pairwise (fun l₁ l₂ ↦ ∀ a ∈ l₁, ∀ b ∈ l₂, b + 2 ≤ a) := by
    rw [List.pairwise_append]
    refine ⟨hgap_um, hgap_tail, fun l₁ hl₁ l₂ hl₂ a ha b hb ↦ ?_⟩
    rcases List.mem_map.mp hl₁ with ⟨m, hm, rfl⟩; have hm_icc := hmlist_mem m hm
    have hm2 : (2 : ℤ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm_icc).1
    have h2 : 2 * ((m : ℤ) - 1) * p ≤ (2 * (d : ℤ) * (m - 2) + 2) * p :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hd_ge2, hm2]) (Int.natCast_nonneg p)
    have h3 : 2 * (p : ℤ) + t ≤ ((m : ℤ) - 1) * (2 * (p : ℤ) + t) := by
      nlinarith only [show (0 : ℤ) ≤ 2 * (p : ℤ) + t by linarith only [hp_big, ht_bnd.1], hm2]
    rw [← Int.ofNat_le]; push_cast
    linarith only [(hum_mem m hm_icc a ha).1, htail_hi l₂ hl₂ b hb, h2, h3, hp_big, ht_bnd.1]
  have hum_sum : ((((mlist.map um_block).map fun l ↦ (l.map Nat.fib).sum).sum : ℕ) : ℤ) =
      ∑ m ∈ Finset.Icc 2 d, (blockPoly f n₀ m).eval (Nat.lucas p : ℤ) *
        (Nat.lucas (2 * k * m) : ℤ) := by
    have hcongr : (mlist.map um_block).map (fun l ↦ (l.map Nat.fib).sum) = mlist.map fun m ↦
        ((blockPoly f n₀ m).eval (Nat.lucas p : ℤ)).toNat * Nat.lucas (2 * k * m) := by
      rw [List.map_map]; refine List.map_congr_left fun m hm ↦ ?_
      have hi := hmlist_mem m hm
      simpa [um_block, Nat.sum_zeckendorf_fib] using (congrArg (fun l ↦ (l.map Nat.fib).sum)
        (zeckendorf_shift_sum_of_isBergmanRep (hS_um p m hi).1 (hS_um p m hi).2.1 (2 * k * m)
          (hum_ge2 m hi))).symm
    rw [hcongr]; dsimp [mlist]
    rw [sum_reverse_map_add_two (d - 1) _, show d - 1 + 1 = d by omega]
    push_cast; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have := blockPoly_eval_ge_one (Finset.mem_Icc.mp hm).2 hderiv (u := Nat.lucas p)
    rw [Int.toNat_of_nonneg (by omega)]
  have hu1_sum : ((u1_block.map Nat.fib).sum : ℤ) =
      (blockPoly f n₀ 1).eval (Nat.lucas p : ℤ) * (Nat.lucas (2 * k) : ℤ) -
        (d : ℤ) * (-1 : ℤ) ^ ((d - 1) * p) * zlucas (2 * (k : ℤ) - ((d : ℤ) - 1) * p) := by
    rw [sum_fib_shift_of_bergmanSum_eq_list hS₁_sum (2 * k) hu1_ge2]
    exact (u1List_eval_eq hf_monic hf_deg n₀ p k).symm
  have hmid_sum : ((mid_block.map Nat.fib).sum : ℤ) = (Nat.lucas (d * p) : ℤ) +
      (d : ℤ) * (-1 : ℤ) ^ ((d - 1) * p) * zlucas (2 * (k : ℤ) - ((d : ℤ) - 1) * p) := by
    let L_mid : List (ℤ × ℤ) := [(1, 0), ((d : ℤ) * (-1 : ℤ) ^ ((d - 1) * p), t)]
    have hphi_mid : bergmanSum B = phiSum L_mid * √5 := by
      rw [hB_sum]; simp only [L_mid, phiSum, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, zpow_zero, mul_one]; push_cast; dsimp only [d]; ring
    rw [sum_fib_shift_of_bergmanSum_eq_list hphi_mid (d * p) hmid_ge2]
    simp only [L_mid, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    rw [zlucas_natCast, show ((d * p : ℕ) : ℤ) + t = 2 * (k : ℤ) - ((d : ℤ) - 1) * p by
      rw [Nat.cast_mul]; dsimp only [d] at h2k ⊢; linarith]
  have hlow_sum : ((low_zeck.map Nat.fib).sum : ℤ) =
      (blockPoly f n₀ 0).eval (Nat.lucas p : ℤ) - (Nat.lucas (d * p) : ℤ) := by
    dsimp [low_zeck]; rw [Nat.sum_zeckendorf_fib, Int.toNat_of_nonneg (by omega)]; rfl
  have hls_sum : (ls.map fun l ↦ (l.map Nat.fib).sum).sum =
      (f.eval ((Nat.lucas (2 * k) + n₀ + Nat.lucas p : ℕ) : ℤ)).toNat := by
    have hz : (((ls.map fun l ↦ (l.map Nat.fib).sum).sum : ℕ) : ℤ) =
        f.eval ((Nat.lucas (2 * k) + n₀ + Nat.lucas p : ℕ) : ℤ) := by
      have hb := blockPoly_eval_sum (f := f) (n₀ := n₀) (k := k) (u := Nat.lucas p)
      push_cast at hb; dsimp [ls]
      rw [hb, List.map_append, List.sum_append, List.map_cons, List.map_cons, List.map_singleton,
        List.sum_cons, List.sum_cons, List.sum_singleton, Nat.cast_add, Nat.cast_add,
        Nat.cast_add, hum_sum, hu1_sum, hmid_sum, hlow_sum,
        show Finset.Icc 1 f.natDegree = insert 1 (Finset.Icc 2 f.natDegree) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), mul_one]; dsimp only [d] at *; ring
    rw [← Int.ofNat_inj, Int.toNat_of_nonneg (hf_nonneg _), ← hz]
  have hflat := zeckendorf_flatten_sum hrep_ls hgap_ls
  rw [zeckendorfDigitSum_apply, ← hls_sum, hflat, List.length_flatten]
  dsimp [ls, mlist]; rw [List.map_append, List.sum_append, List.map_cons, List.map_cons,
    List.map_singleton, List.sum_cons, List.sum_cons, List.sum_singleton, List.map_map,
    show ((List.range (d - 1)).reverse.map (· + 2)).map (List.length ∘ um_block) =
      ((List.range (d - 1)).reverse.map (· + 2)).map (fun m ↦ (S_um p m).length) from
      List.map_congr_left fun _ _ ↦ by simp [um_block],
    sum_reverse_map_add_two (d - 1) _, show d - 1 + 1 = d by omega]
  simp [u1_block, mid_block, low_zeck, zeckendorfDigitSum_apply]; omega

private lemma exists_adj_ne_of_ne {g : ℕ → ZMod 2} {k₀ kstar : ℕ} (hk : k₀ < kstar)
    (hne : g k₀ ≠ g kstar) : ∃ k, k₀ ≤ k ∧ k < kstar ∧ g k ≠ g (k + 1) := by
  by_contra! hall
  have hconst : ∀ s, k₀ + s ≤ kstar → g (k₀ + s) = g k₀ := fun s ↦ by
    induction s with | zero => simp | succ s ih =>
      intro hs; exact (hall (k₀ + s) (by omega) (by omega)).symm.trans (ih (by omega))
  have heq := hconst (kstar - k₀) (by omega)
  rw [show k₀ + (kstar - k₀) = kstar by omega] at heq; exact hne heq.symm

private lemma two_mul_k_window_bounds {d p T_bnd k k₀ kstar : ℕ} {t₀ tstar : ℤ}
    (hd : 2 ≤ d) (hk_lo : k₀ ≤ k) (hk_hi : k < kstar)
    (hk₀ : 2 * (k₀ : ℤ) = (2 * (d : ℤ) - 1) * (p : ℤ) + t₀)
    (hkstar : 2 * (kstar : ℤ) = (2 * (d : ℤ) - 1) * (p : ℤ) + tstar)
    (ht₀ : -(T_bnd : ℤ) ≤ t₀) (htstar : tstar ≤ T_bnd) (hp : T_bnd ≤ 3 * p) :
    (2 * d - 1) * p - T_bnd ≤ 2 * k ∧ 2 * k + 2 ≤ (2 * d - 1) * p + T_bnd := by
  have hbig : T_bnd ≤ (2 * d - 1) * p := hp.trans (Nat.mul_le_mul_right p (by omega))
  have hk1 : (k₀ : ℤ) ≤ k := by exact_mod_cast hk_lo
  have hk2 : (k : ℤ) + 1 ≤ kstar := by exact_mod_cast hk_hi
  refine ⟨?_, ?_⟩
  · rw [← Int.ofNat_le, Nat.cast_sub hbig, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * d)]
    push_cast; linarith
  · rw [← Int.ofNat_le]; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ 2 * d)]
    push_cast; linarith

private lemma parity_ne_of_digitSum_add {f : Polynomial ℤ} {a b C : ℕ} {B₁ B₂ : List ℤ}
    (ha : zeckendorfDigitSum (f.eval (a : ℤ)).toNat = C + B₁.length)
    (hb : zeckendorfDigitSum (f.eval (b : ℤ)).toNat = C + B₂.length)
    (hlen : B₁.length % 2 ≠ B₂.length % 2) :
    zeckendorfPolySeq f a ≠ zeckendorfPolySeq f b := by
  rw [zeckendorfPolySeq_apply, zeckendorfPolySeq_apply, zeckendorfParitySeq_apply,
    zeckendorfParitySeq_apply, ha, hb]
  intro heq; have hmod := congrArg ZMod.val heq; simp only [ZMod.val_natCast] at hmod; omega

private lemma exists_mismatch_family {f : Polynomial ℤ} (hf_monic : f.Monic)
    (hf_deg : 2 ≤ f.natDegree) (hf_nonneg : ∀ n : ℕ, 0 ≤ f.eval (n : ℤ)) :
    ∃ n₀ T_bnd M₀ : ℕ,
      (∀ r ≤ f.natDegree, ∀ n, n₀ ≤ n → 1 ≤ (Polynomial.hasseDeriv r f).eval (n : ℤ)) ∧
      1 ≤ T_bnd ∧ 2 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
        ∃ p k : ℕ, 2 * M ≤ p ∧ p ≤ 2 * M + 1 ∧ 5 ≤ k ∧
          (2 * f.natDegree - 1) * p - T_bnd ≤ 2 * k ∧
          2 * k + 2 ≤ (2 * f.natDegree - 1) * p + T_bnd ∧
          zeckendorfPolySeq f (Nat.lucas (2 * k) + n₀ + Nat.lucas p) ≠
            zeckendorfPolySeq f (Nat.lucas (2 * (k + 1)) + n₀ + Nat.lucas p) := by
  let d := f.natDegree; obtain ⟨n₀, hderiv⟩ := exists_n0_hasseDeriv_ge_one f hf_monic
  by_cases hd_even : d % 2 = 0
  · obtain ⟨K₀, _, hBdiff⟩ := exists_bergmanRep_one_sub_mul_sqrt5_diff (show 1 ≤ d by omega)
    let t₁ : ℤ := -(2 * (K₀ : ℤ) + 1); let t₂ : ℤ := t₁ + 2
    obtain ⟨B₁, B₂, hB₁_rep, hB₂_rep, hB₁_sum, hB₂_sum, hlen⟩ := hBdiff K₀ le_rfl
    let T_bnd : ℕ :=
      max (max t₁.natAbs t₂.natAbs) (max (B₁.map Int.natAbs).sum (B₂.map Int.natAbs).sum) + 4
    obtain ⟨P₀, _, C_base, hC_base⟩ :=
      poly_digitSum_at_lucas hf_monic hf_deg hf_nonneg hderiv T_bnd
    refine ⟨n₀, T_bnd, max P₀ (T_bnd + 12), hderiv, by omega, by omega, fun M hM ↦ ?_⟩
    let p : ℕ := 2 * M + 1; let k_int : ℤ := 2 * ((d : ℤ) - 1) * M + (d - 1) + M - K₀
    have hk_eq : 2 * k_int = (2 * (d : ℤ) - 1) * (p : ℤ) + t₁ := by dsimp [k_int, p, t₁]; ring
    have : (3 : ℤ) * (2 * (M : ℤ) + 1) ≤ (2 * (d : ℤ) - 1) * (p : ℤ) := by
      dsimp [p]; nlinarith [show (2 : ℤ) ≤ d by exact_mod_cast hf_deg]
    let k : ℕ := k_int.toNat
    have hk1_eq : 2 * (k : ℤ) = (2 * (d : ℤ) - 1) * (p : ℤ) + t₁ := by
      rw [show (k : ℤ) = k_int by dsimp [k]; omega]; exact hk_eq
    have hk2_eq : 2 * ((k + 1 : ℕ) : ℤ) = (2 * (d : ℤ) - 1) * (p : ℤ) + t₂ := by
      dsimp [t₂]; linarith
    have hsign : (-1 : ℝ) ^ ((d - 1) * p) = -1 := by
      have : ((d - 1) * p) % 2 = 1 := by
        rw [Nat.mul_mod, show (d - 1) % 2 = 1 by omega, show p % 2 = 1 by dsimp [p]; omega]
      rw [show (d - 1) * p = 2 * (((d - 1) * p) / 2) + 1 by omega, pow_add, pow_mul]; norm_num
    have hd1 := hC_base p k t₁ B₁ (by omega) (by omega) hk1_eq hB₁_rep
      (fun j hj ↦ (natAbs_le_sum_natAbs B₁ hj).trans (by omega)) (by rw [hsign, hB₁_sum]; ring)
    have hd2 := hC_base p (k + 1) t₂ B₂ (by omega) (by omega) hk2_eq hB₂_rep
      (fun j hj ↦ (natAbs_le_sum_natAbs B₂ hj).trans (by omega)) (by rw [hsign, hB₂_sum]; ring)
    obtain ⟨hlo, hhi⟩ := two_mul_k_window_bounds (p := p) (T_bnd := T_bnd) hf_deg le_rfl
      (lt_add_one k) hk1_eq hk2_eq (by omega) (by omega) (by dsimp [p]; omega)
    exact ⟨p, k, by omega, by omega, by omega, hlo, hhi,
      parity_ne_of_digitSum_add hd1 hd2 (by omega)⟩
  · obtain ⟨t₀, tstar, ht_lt, ht_dvd, B₀, Bstar, hB₀_rep, hBstar_rep, hB₀_sum, hBstar_sum,
      hpar⟩ := exists_bergmanRep_one_add_mul_sqrt5_parity (show 1 ≤ d by omega)
    let T_bnd : ℕ := max (max t₀.natAbs tstar.natAbs)
      (max (B₀.map Int.natAbs).sum (Bstar.map Int.natAbs).sum) + 4
    have hpre : t₀.natAbs ≤ T_bnd ∧ tstar.natAbs ≤ T_bnd ∧
        (B₀.map Int.natAbs).sum ≤ T_bnd ∧ (Bstar.map Int.natAbs).sum ≤ T_bnd ∧
        -(T_bnd : ℤ) ≤ t₀ ∧ tstar ≤ T_bnd ∧ B₀.length % 2 ≠ Bstar.length % 2 := by omega
    obtain ⟨P₀, _, C_base, hC_base⟩ :=
      poly_digitSum_at_lucas hf_monic hf_deg hf_nonneg hderiv T_bnd
    refine ⟨n₀, T_bnd, max P₀ (T_bnd + 12), hderiv, by omega, by omega, fun M hM ↦ ?_⟩
    let p : ℕ := if t₀ % 2 = 0 then 2 * M else 2 * M + 1
    have hp_rng : 2 * M ≤ p ∧ p ≤ 2 * M + 1 := by dsimp [p]; split_ifs <;> omega
    have hex_m : ∃ m : ℤ, (2 * (d : ℤ) - 1) * (p : ℤ) + t₀ = 2 * m := by
      by_cases ht0 : t₀ % 2 = 0 <;> [refine ⟨(2 * (d : ℤ) - 1) * M + t₀ / 2, ?_⟩;
        refine ⟨(2 * (d : ℤ) - 1) * M + (d - 1) + (t₀ + 1) / 2, ?_⟩] <;>
        (dsimp [p]; simp only [ht0, ↓reduceIte]; push_cast; ring_nf; omega)
    rcases hex_m with ⟨m₀, hm₀⟩; rcases ht_dvd with ⟨s, hs⟩
    have : (3 : ℤ) * (2 * (M : ℤ)) ≤ (2 * (d : ℤ) - 1) * (p : ℤ) := by
      nlinarith [show (2 : ℤ) ≤ d by exact_mod_cast hf_deg]
    let k₀ : ℕ := m₀.toNat; let kstar : ℕ := (m₀ + s).toNat
    have hk₀_eq : 2 * (k₀ : ℤ) = (2 * (d : ℤ) - 1) * (p : ℤ) + t₀ := by
      rw [show (k₀ : ℤ) = m₀ by dsimp [k₀]; omega]; exact hm₀.symm
    have hkstar_eq : 2 * (kstar : ℤ) = (2 * (d : ℤ) - 1) * (p : ℤ) + tstar := by
      rw [show (kstar : ℤ) = m₀ + s by dsimp [kstar]; omega]; linarith
    have hsign : (-1 : ℝ) ^ ((d - 1) * p) = 1 := by
      have : ((d - 1) * p) % 2 = 0 := by rw [Nat.mul_mod, show (d - 1) % 2 = 0 by omega]; simp
      rw [show (d - 1) * p = 2 * (((d - 1) * p) / 2) by omega, pow_mul]; norm_num
    have haux : P₀ ≤ p ∧ k₀ < kstar ∧ T_bnd ≤ 3 * p := by
      clear hC_base hB₀_rep hBstar_rep hB₀_sum hBstar_sum; omega
    have hd0 := hC_base p k₀ t₀ B₀ haux.1 hpre.1 hk₀_eq hB₀_rep
      (fun j hj ↦ (natAbs_le_sum_natAbs B₀ hj).trans hpre.2.2.1)
      (by rw [hsign, one_mul, hB₀_sum])
    have hds := hC_base p kstar tstar Bstar haux.1 hpre.2.1 hkstar_eq hBstar_rep
      (fun j hj ↦ (natAbs_le_sum_natAbs Bstar hj).trans hpre.2.2.2.1)
      (by rw [hsign, one_mul, hBstar_sum])
    obtain ⟨k, hk_lo, hk_hi, hk_ne⟩ := exists_adj_ne_of_ne
      (g := fun k ↦ zeckendorfPolySeq f (Nat.lucas (2 * k) + n₀ + Nat.lucas p))
      haux.2.1 (parity_ne_of_digitSum_add hd0 hds hpre.2.2.2.2.2.2)
    obtain ⟨hlo, hhi⟩ := two_mul_k_window_bounds (p := p) (T_bnd := T_bnd) hf_deg hk_lo hk_hi
      hk₀_eq hkstar_eq hpre.2.2.2.2.1 hpre.2.2.2.2.2.1 haux.2.2
    have hk5 : 5 ≤ k := by
      clear hC_base hB₀_rep hBstar_rep hB₀_sum hBstar_sum hd0 hds hk_ne
      have h3p : 3 * (2 * M) ≤ (2 * d - 1) * p := Nat.mul_le_mul (by omega) hp_rng.1
      omega
    exact ⟨p, k, hp_rng.1, hp_rng.2, hk5, hlo, hhi, hk_ne⟩

/-- Lower bound `c * N ^ (1 / (2d)) ≤ M(zeckendorfPolySeq f, N)` for monic `f` of degree
`d ≥ 2` taking nonnegative values on `ℕ`. -/
theorem exists_pos_nthMaxOrderComplexity_zeckendorfPolySeq_ge
    {f : Polynomial ℤ} (hf_monic : f.Monic) (hf_deg : 2 ≤ f.natDegree)
    (hf_nonneg : ∀ n : ℕ, 0 ≤ f.eval (n : ℤ)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ) ^ (1 / (2 * (f.natDegree : ℝ))) ≤
        (nthMaxOrderComplexity (zeckendorfPolySeq f) N : ℝ) := by
  classical
  obtain ⟨n₀, T_bnd, M₀, hderiv, _, _, hmismatch⟩ :=
    exists_mismatch_family hf_monic hf_deg hf_nonneg
  let d := f.natDegree
  let C_poly : ℕ := (∑ r ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
    ((blockPoly f n₀ r).coeff j).natAbs) + 1
  let M₁ : ℕ := max M₀ (T_bnd + C_poly + 20)
  let Bound : ℕ → ℕ := fun M ↦
    Nat.lucas ((2 * d - 1) * (2 * M + 1) + T_bnd) + n₀ + Nat.lucas (2 * M + 1) + 1
  have hBound_mono : Monotone Bound := fun a b hab ↦ by
    have h1 := lucas_le_of_le (by omega : 1 ≤ (2 * d - 1) * (2 * a + 1) + T_bnd)
      (Nat.add_le_add_right
        (Nat.mul_le_mul_left (2 * d - 1) (by omega : 2 * a + 1 ≤ 2 * b + 1)) T_bnd)
    have h2 := lucas_le_of_le (by omega : 1 ≤ 2 * a + 1) (by omega : 2 * a + 1 ≤ 2 * b + 1)
    dsimp [Bound]; omega
  have hlucas_lt : ∀ x : ℕ, x < Nat.lucas (x + 2) := fun x ↦
    (Nat.rec (by simp [Nat.lucas_add_two, Nat.lucas_one])
      (fun n ih ↦ ⟨ih.2, by rw [Nat.lucas_add_two, show n + 2 + 1 = n + 3 by omega]; omega⟩)
      x : x < Nat.lucas (x + 2) ∧ x + 1 < Nat.lucas (x + 3)).1
  have hfib_lt : ∀ x : ℕ, x < Nat.fib (x + 5) := fun x ↦
    (Nat.rec (by simp [Nat.fib_add_two])
      (fun n ih ↦ ⟨ih.2, by rw [Nat.fib_add_two, show n + 5 + 1 = n + 6 by omega]; omega⟩)
      x : x < Nat.fib (x + 5) ∧ x + 1 < Nat.fib (x + 6)).1
  let E : ℕ := 6 * d + 2 * T_bnd + 5
  let A : ℝ := 2 * ((n₀ : ℝ) + 3) * φ ^ E * (3 * (C_poly : ℝ) * (2 : ℝ) ^ d) ^ 2
  let c : ℝ := (A ^ (1 / (2 * (d : ℝ))))⁻¹
  refine ⟨c, by positivity, Bound M₁ + 1, fun N hN ↦ ?_⟩
  have hex_gt : ∃ M' : ℕ, N < Bound M' := ⟨N, by
    have h3 : 3 * (2 * N + 1) ≤ (2 * d - 1) * (2 * N + 1) := Nat.mul_le_mul_right _ (by omega)
    have hle := lucas_le_of_le (by omega : 1 ≤ N + 2)
      (by omega : N + 2 ≤ (2 * d - 1) * (2 * N + 1) + T_bnd)
    exact (hlucas_lt N).trans_le (hle.trans (by dsimp [Bound]; omega))⟩
  let M' := Nat.find hex_gt
  have hM₁_lt : M₁ < M' := by
    by_contra! hle; have := hBound_mono hle
    have hsp : N < Bound M' := Nat.find_spec hex_gt; omega
  let M := M' - 1; have hM_le : M₁ ≤ M := by omega
  have hBound_M : Bound M ≤ N := by
    by_contra! hlt; exact Nat.find_min hex_gt (show M < M' by omega) hlt
  have hN_lt : N < Bound (M + 1) := by rw [show M + 1 = M' by omega]; exact Nat.find_spec hex_gt
  obtain ⟨p, k, hp_lo, hp_hi, hk5, hk_lo, hk_hi, hneq⟩ :=
    hmismatch M ((le_max_left _ _).trans hM_le)
  change (2 * d - 1) * p - T_bnd ≤ 2 * k at hk_lo
  change 2 * k + 2 ≤ (2 * d - 1) * p + T_bnd at hk_hi
  have hM_ge2 : T_bnd + C_poly + 20 ≤ M := (le_max_right _ _).trans hM_le
  let i : ℕ := Nat.lucas (2 * k) + n₀; let j : ℕ := Nat.lucas (2 * (k + 1)) + n₀
  have hij : i < j := by
    dsimp [i, j]; rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.lucas_add_two]
    have := Nat.one_le_lucas (2 * k + 1); omega
  have hL2k_le : Nat.lucas (2 * (k + 1)) ≤ Nat.lucas ((2 * d - 1) * (2 * M + 1) + T_bnd) :=
    lucas_le_of_le (by omega) (hk_hi.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hp_hi) _))
  have hLp_le : Nat.lucas p ≤ Nat.lucas (2 * M + 1) := lucas_le_of_le (by omega) hp_hi
  have hex_u : ∃ u : ℕ, zeckendorfPolySeq f (i + u) ≠ zeckendorfPolySeq f (j + u) := ⟨_, hneq⟩
  let m : ℕ := Nat.find hex_u; have hm_le : m ≤ Nat.lucas p := Nat.find_min' hex_u hneq
  have hjm : j + m < N := by dsimp [j, Bound] at hBound_M ⊢; omega
  have hmoc : m + 1 ≤ nthMaxOrderComplexity (zeckendorfPolySeq f) N := le_moc_of_collision hij
    hjm (fun u hu ↦ by_contra fun hne ↦ Nat.find_min hex_u hu hne) (Nat.find_spec hex_u)
  obtain ⟨r, hr, hr_ge⟩ : ∃ r ≤ d, (Nat.fib (k - 4) : ℤ) ≤ (blockPoly f n₀ r).eval (m : ℤ) := by
    by_contra! hlt; exact Nat.find_spec hex_u (zeckendorfDigitSum_poly_indep_of_lt hk5 hderiv hlt)
  have hm_bnd_nat : Nat.fib (k - 4) ≤ C_poly * (m + 1) ^ d := by
    have hC_sub : ∑ j ∈ Finset.range (d + 1), ((blockPoly f n₀ r).coeff j).natAbs ≤ C_poly :=
      (Finset.single_le_sum (f := fun r' ↦ ∑ j ∈ Finset.range (d + 1),
        ((blockPoly f n₀ r').coeff j).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))).trans (Nat.le_succ _)
    exact_mod_cast (hr_ge.trans ((eval_le_const_mul_add_one_pow (blockPoly f n₀ r)
      (blockPoly_natDegree_le.trans (Nat.sub_le d r)) m).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hC_sub) (by positivity))) :
      ((Nat.fib (k - 4) : ℕ) : ℤ) ≤ (C_poly : ℤ) * ((m + 1 : ℕ) : ℤ) ^ d)
  have h3p : 3 * p ≤ (2 * d - 1) * p := Nat.mul_le_mul_right p (by omega)
  have hk_big : C_poly + 5 ≤ k - 4 := by omega
  have hm_pos : 1 ≤ m := by
    by_contra! hm0; rw [show m = 0 by omega, zero_add, one_pow, mul_one] at hm_bnd_nat
    have := (hfib_lt C_poly).trans_le (Nat.fib_mono hk_big); omega
  have hm_pow : φ ^ (2 * (k - 4)) ≤ (3 * (C_poly : ℝ) * (2 : ℝ) ^ d) ^ 2 * (m : ℝ) ^ (2 * d) := by
    have hfib3 : (3 : ℝ) * (Nat.fib (k - 4) : ℝ) ≤
        (3 * (C_poly : ℝ) * (2 : ℝ) ^ d) * (m : ℝ) ^ d := by
      have h1 : 3 * Nat.fib (k - 4) ≤ 3 * C_poly * 2 ^ d * m ^ d :=
        (Nat.mul_le_mul_left 3 (hm_bnd_nat.trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (by omega : m + 1 ≤ 2 * m) d)))).trans_eq (by ring)
      exact_mod_cast h1
    have hsq := pow_le_pow_left₀ (pow_nonneg Real.goldenRatio_pos.le _)
      ((goldenRatio_pow_le_three_mul_fib (by omega)).trans hfib3) 2
    rwa [← pow_mul, mul_pow, ← pow_mul, show (k - 4) * 2 = 2 * (k - 4) by omega,
      show d * 2 = 2 * d by omega] at hsq
  let X : ℕ := (2 * d - 1) * (2 * M + 3) + T_bnd
  have hX_le : X ≤ 2 * (k - 4) + E := by
    have := Nat.mul_le_mul_left (2 * d - 1) hp_lo
    have h2 : (2 * d - 1) * (2 * M + 3) = (2 * d - 1) * (2 * M) + 3 * (2 * d - 1) := by ring
    dsimp [X, E]; omega
  have hN_le_A : (N : ℝ) ≤ A * (m : ℝ) ^ (2 * d) := by
    have hLX1 : Nat.lucas (2 * M + 3) ≤ Nat.lucas X := lucas_le_of_le (by omega)
      (by have := Nat.mul_le_mul_right (2 * M + 3) (by omega : 1 ≤ 2 * d - 1); dsimp [X]; omega)
    have h1_LX : 1 ≤ Nat.lucas X := Nat.one_le_lucas X
    have hBound_le : Bound (M + 1) ≤ (n₀ + 3) * Nat.lucas X := by
      dsimp [Bound]; rw [show 2 * (M + 1) + 1 = 2 * M + 3 by omega]
      have := Nat.le_mul_of_pos_right n₀ h1_LX
      have hmul : (n₀ + 3) * Nat.lucas X = n₀ * Nat.lucas X + 3 * Nat.lucas X := by ring
      dsimp [X] at *; omega
    have hN_real : (N : ℝ) ≤ 2 * ((n₀ : ℝ) + 3) * φ ^ X :=
      ((by exact_mod_cast (Nat.le_of_lt hN_lt).trans hBound_le :
        (N : ℝ) ≤ ((n₀ : ℝ) + 3) * (Nat.lucas X : ℝ)).trans
        (mul_le_mul_of_nonneg_left (lucas_le_two_mul_goldenRatio_pow X) (by positivity))).trans_eq
        (by ring)
    exact (hN_real.trans (mul_le_mul_of_nonneg_left
      (((pow_le_pow_right₀ Real.one_lt_goldenRatio.le hX_le).trans_eq
        (by rw [pow_add, mul_comm])).trans
        (mul_le_mul_of_nonneg_left hm_pow (by positivity))) (by positivity))).trans_eq
      (by dsimp [A]; ring)
  have hrpow :=
    Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le_A (by positivity : 0 ≤ 1 / (2 * (d : ℝ)))
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (m : ℝ) (2 * d),
    ← Real.rpow_mul (Nat.cast_nonneg m), Nat.cast_mul, Nat.cast_ofNat,
    mul_one_div_cancel (by positivity : (2 : ℝ) * d ≠ 0), Real.rpow_one] at hrpow
  have hmul_c := mul_le_mul_of_nonneg_left hrpow (by positivity : 0 ≤ c)
  rw [← mul_assoc, show c * A ^ (1 / (2 * (d : ℝ))) = 1 from
    inv_mul_cancel₀ (Real.rpow_pos_of_pos (by positivity : 0 < A) _).ne', one_mul] at hmul_c
  exact hmul_c.trans (Nat.cast_le.mpr (by omega))

/-- Lower bound `c * N ^ (1 / (2d)) ≤ Φ₂(zeckendorfPolySeq f, N)` for monic `f` of degree
`d ≥ 2` taking nonnegative values on `ℕ`. -/
theorem exists_pos_nthTwoAdicComplexity_zeckendorfPolySeq_ge
    {f : Polynomial ℤ} (hf_monic : f.Monic) (hf_deg : 2 ≤ f.natDegree)
    (hf_nonneg : ∀ n : ℕ, 0 ≤ f.eval (n : ℤ)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ) ^ (1 / (2 * (f.natDegree : ℝ))) ≤
        nthTwoAdicComplexity (zeckendorfPolySeq f) N := by
  obtain ⟨c₁, hc₁, N₁, hN₁⟩ :=
    exists_pos_nthMaxOrderComplexity_zeckendorfPolySeq_ge hf_monic hf_deg hf_nonneg
  refine ⟨c₁ / 2, by positivity, max N₁ (Nat.ceil ((4 / c₁) ^ (2 * f.natDegree)) + 1),
    fun N hN ↦ ?_⟩
  have hsub := sub_two_lt_nthTwoAdicComplexity (zeckendorfPolySeq f) N
  have hN_pow : (4 / c₁) ^ (2 * f.natDegree) ≤ (N : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (by omega : Nat.ceil ((4 / c₁) ^ (2 * f.natDegree)) ≤ N))
  have hrpow := Real.rpow_le_rpow (by positivity) hN_pow
    (by positivity : 0 ≤ 1 / (2 * (f.natDegree : ℝ)))
  rw [← Real.rpow_natCast (4 / c₁) (2 * f.natDegree), ← Real.rpow_mul (by positivity),
    Nat.cast_mul, Nat.cast_ofNat, mul_one_div_cancel (by positivity :
      (2 : ℝ) * (f.natDegree : ℝ) ≠ 0), Real.rpow_one] at hrpow
  have := mul_le_mul_of_nonneg_left hrpow (by positivity : 0 ≤ c₁ / 2)
  linarith [hN₁ N ((le_max_left _ _).trans hN),
    show (c₁ / 2) * (4 / c₁) = 2 by field_simp; norm_num]

/-- Ceiled version of the polynomial Zeckendorf sum-of-digits $2$-adic complexity lower bound. -/
theorem exists_pos_ceil_nthTwoAdicComplexity_zeckendorfPolySeq_ge
    {f : Polynomial ℤ} (hf_monic : f.Monic) (hf_deg : 2 ≤ f.natDegree)
    (hf_nonneg : ∀ n : ℕ, 0 ≤ f.eval (n : ℤ)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ) ^ (1 / (2 * (f.natDegree : ℝ))) ≤
        (⌈nthTwoAdicComplexity (zeckendorfPolySeq f) N⌉ : ℝ) := by
  obtain ⟨c, hc, N₀, hN⟩ :=
    exists_pos_nthTwoAdicComplexity_zeckendorfPolySeq_ge hf_monic hf_deg hf_nonneg
  exact ⟨c, hc, N₀, fun N hNN₀ ↦ (hN N hNN₀).trans (Int.le_ceil _)⟩

/-- Joint-satisfiability witness instantiating `f = X ^ 2`. -/
theorem exists_pos_nthTwoAdicComplexity_zeckendorfPolySeq_sq_witness :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ) ^ (1 / (4 : ℝ)) ≤
        nthTwoAdicComplexity (zeckendorfPolySeq (Polynomial.X ^ 2)) N := by
  obtain ⟨c, hc, N₀, hN⟩ := exists_pos_nthTwoAdicComplexity_zeckendorfPolySeq_ge
    (Polynomial.monic_X_pow 2) (by rw [Polynomial.natDegree_X_pow]) (fun n ↦ by simp)
  refine ⟨c, hc, N₀, fun N hNN₀ ↦ ?_⟩
  have h := hN N hNN₀
  rwa [Polynomial.natDegree_X_pow, show (1 : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 1 / 4 by norm_num] at h

end Papers.arxiv_2309_12769
