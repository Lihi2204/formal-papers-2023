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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2309_12769.AperiodicBound
public import Papers.arxiv_2309_12769.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_12769.ExpansionComplexity

/-!
# Polynomial Pattern Sequences and Lower Bounds on 2-Adic Complexity

## Main declarations

- `patternPolySeq`, `patternPolySeq_def`, `patternPolySeq_apply`: the pattern sequence
  $\mathcal{P}_k'' = (p_{k, f(n)})_{n \ge 0}$ evaluated along polynomial values of `f`.
- `exists_pos_nthMaxOrderComplexity_patternPolySeq_ge`: Popovici's lower bound
  $M(\mathcal{P}_k'', N) \gg N^{1 / d}$ for monic `f : Polynomial ℤ` of degree $d \ge 2$ with
  nonnegative integer values on $\mathbb{N}$.
- `exists_pos_nthTwoAdicComplexity_patternPolySeq_ge`,
  `exists_pos_ceil_nthTwoAdicComplexity_patternPolySeq_ge`: the resulting lower bounds
  $\Phi_2(\mathcal{P}_k'', N) \gg N^{1 / d}$ and
  $\lceil \Phi_2(\mathcal{P}_k'', N) \rceil \gg N^{1 / d}$.
- `exists_pos_nthTwoAdicComplexity_patternPolySeq_sq_witness`: concrete joint-satisfiability
  witness instantiating `k = 1` and `f = X ^ 2`.

## Source correspondence

Formalizes Popovici's bound (`\cite{P20}`) for pattern sequences along polynomial values in
Section 2 of Zhiru Chen, Zhixiong Chen, Jakob Obrovsky, and Arne Winterhof, *Maximum-Order
Complexity and 2-Adic Complexity* (`arXiv:2309.12769`, `main.tex` lines 335–339), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_12769

/-- The binary pattern sequence $\mathcal{P}_k''$ sampled along polynomial values,
$n \mapsto p_{k, f(n)}$. -/
def patternPolySeq (k : ℕ) (f : Polynomial ℤ) (n : ℕ) : ZMod 2 :=
  patternSeq k (f.eval (n : ℤ)).toNat

theorem patternPolySeq_def (k : ℕ) (f : Polynomial ℤ) :
    patternPolySeq k f = fun n : ℕ ↦ patternSeq k (f.eval (n : ℤ)).toNat :=
  Eq.refl _

@[simp]
theorem patternPolySeq_apply (k : ℕ) (f : Polynomial ℤ) (n : ℕ) :
    patternPolySeq k f n = patternSeq k (f.eval (n : ℤ)).toNat :=
  Eq.refl _

/-! ## Pattern-Sequence Dyadic Peel and Shift Mismatch Helpers -/

private lemma le_moc_of_collision {s : ℕ → ZMod 2} {N i j m : ℕ}
    (hij : i < j) (hjm : j + m < N) (hw : ∀ u < m, s (i + u) = s (j + u))
    (hne : s (i + m) ≠ s (j + m)) :
    m + 1 ≤ nthMaxOrderComplexity s N := by
  by_contra! hlt
  have hgen := (nthMaxOrderComplexity_le_iff s N m).mp (Nat.le_of_lt_succ hlt)
  exact hne ((generatesPrefix_iff_windows_agree s N m).mp hgen i j (by omega) hjm hw)

private lemma patternSeq_two_pow_mul_add {k L : ℕ} (hk : 1 ≤ k) (hL : 1 ≤ L) (A : ℕ) {B : ℕ}
    (hB : B < 2 ^ (L - 1)) :
    patternSeq k (2 ^ L * A + B) = patternSeq k A + patternSeq k B := by
  induction L generalizing B with
  | zero => omega
  | succ L ih =>
    rcases eq_or_ne L 0 with rfl | hL0
    · rw [show B = 0 by simpa using hB, pow_one, add_zero, patternSeq_two_mul hk, patternSeq_zero,
        add_zero]
    · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
      have hBL : B < 2 ^ L := by simpa using hB
      rw [patternSeq_apply_of_one_le hk (2 ^ (L + 1) * A + B), patternSeq_apply_of_one_le hk B]
      have hdiv : (2 ^ (L + 1) * A + B) / 2 = 2 ^ L * A + B / 2 := by
        rw [show 2 ^ (L + 1) * A + B = B + (2 ^ L * A) * 2 by rw [pow_succ]; ring,
          Nat.add_mul_div_right _ _ (by norm_num), add_comm]
      have hB2 : B / 2 < 2 ^ (L - 1) := by
        have : 2 ^ L = 2 ^ (L - 1) * 2 := by
          conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
        omega
      rw [hdiv, ih hL1 hB2]
      by_cases hkL : k ≤ L + 1
      · have hmod : (2 ^ (L + 1) * A + B + 1) % 2 ^ k = (B + 1) % 2 ^ k := by
          have hdvd : 2 ^ (L + 1) * A = (2 ^ (L + 1 - k) * A) * 2 ^ k := by
            rw [mul_right_comm, ← pow_add, show L + 1 - k + k = L + 1 by omega]
          rw [show 2 ^ (L + 1) * A + B + 1 = B + 1 + 2 ^ (L + 1) * A by ring, hdvd,
            Nat.add_mul_mod_self_right]
        rw [hmod]; split_ifs <;> ring
      · have hnotB : (B + 1) % 2 ^ k ≠ 0 := by
          have : 2 ^ L < 2 ^ k := pow_lt_pow_right₀ (by norm_num) (by omega)
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hnotA : (2 ^ (L + 1) * A + B + 1) % 2 ^ k ≠ 0 := fun h0 ↦ by
          have hdvd_sum : 2 ^ (L + 1) ∣ 2 ^ (L + 1) * A + (B + 1) := by
            simpa [add_assoc] using
              dvd_trans (pow_dvd_pow 2 (by omega : L + 1 ≤ k)) (Nat.dvd_of_mod_eq_zero h0)
          have hle_B1 := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right ⟨A, rfl⟩).mp hdvd_sum)
          rw [pow_succ] at hle_B1; omega
        simp only [hnotA, hnotB, ↓reduceIte]

private lemma patternSeq_sum_two_pow_mul {k s : ℕ} (hk : 1 ≤ k) (hs : 2 ≤ s) :
    ∀ (m : ℕ) (B : ℕ → ℕ), (∀ r < m, B r < 2 ^ (s - 1)) →
      patternSeq k (∑ r ∈ Finset.range m, B r * 2 ^ (r * s)) =
        ∑ r ∈ Finset.range m, patternSeq k (B r)
  | 0, _, _ => by simp
  | m + 1, B, hB => by
    rw [Finset.sum_range_succ', Finset.sum_range_succ', zero_mul, pow_zero, mul_one]
    have hsplit : (∑ r ∈ Finset.range m, B (r + 1) * 2 ^ ((r + 1) * s)) =
        2 ^ s * ∑ r ∈ Finset.range m, B (r + 1) * 2 ^ (r * s) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show (r + 1) * s = s + r * s by ring, pow_add]; ring
    rw [hsplit, patternSeq_two_pow_mul_add hk (by omega) _ (hB 0 (Nat.zero_lt_succ m)),
      patternSeq_sum_two_pow_mul hk hs m (fun r ↦ B (r + 1)) (fun r hr ↦ hB (r + 1) (by omega))]

private lemma exists_patternSeq_shift_ne {k u₀ : ℕ} (hk : 1 ≤ k) (hu₀ : 1 ≤ u₀) :
    ∃ c : ℕ, 1 ≤ c ∧ patternSeq k (u₀ + c) ≠ patternSeq k (2 * u₀ + c) := by
  by_contra! hall
  set m := 2 * u₀ + 1
  have hlin : ∀ N : ℕ, GeneratesLinearPrefix (patternSeq k) N m := fun N ↦ by
    rw [generatesLinearPrefix_iff]
    refine ⟨fun j ↦ if j.val = u₀ + 1 then 1 else 0, fun i _ ↦ ?_⟩
    have hsum : (∑ j : Fin m, (if j.val = u₀ + 1 then (1 : ZMod 2) else 0) *
        patternSeq k (i + j.val)) = patternSeq k (i + (u₀ + 1)) := by
      rw [Finset.sum_eq_single ⟨u₀ + 1, by omega⟩]
      · simp
      · intro j _ hjne; simp [show j.val ≠ u₀ + 1 from fun h ↦ hjne (Fin.ext h)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have h1 := hall (i + 1) (by omega)
    rw [show u₀ + (i + 1) = i + (u₀ + 1) by omega,
      show 2 * u₀ + (i + 1) = i + m by dsimp [m]; omega] at h1
    rw [hsum, h1]
  have hmoc_le : ∀ N : ℕ, nthMaxOrderComplexity (patternSeq k) N ≤ m := fun N ↦
    (nthMaxOrderComplexity_le_nthLinearComplexity (patternSeq k) N).trans
      ((nthLinearComplexity_le_iff (patternSeq k) N m).mpr (hlin N))
  rcases eq_or_lt_of_le hk with rfl | hk2
  · set N := 6 * m + 6
    have hlt := div_five_lt_nthMaxOrderComplexity_thueMorse (N := N) (by omega)
    have hle : (nthMaxOrderComplexity (patternSeq 1) N : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hmoc_le N
    have hN_real : (N : ℝ) = 6 * (m : ℝ) + 6 := by dsimp [N]; push_cast; ring
    linarith
  · set N := max (7 * m + 7) (2 ^ (k + 3))
    have hlt := div_six_lt_nthMaxOrderComplexity_patternSeq (k := k) (N := N) hk2 (by omega)
    have hle : (nthMaxOrderComplexity (patternSeq k) N : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hmoc_le N
    have hN_real : (7 : ℝ) * (m : ℝ) + 7 ≤ (N : ℝ) := by
      exact_mod_cast le_max_left (7 * m + 7) (2 ^ (k + 3))
    linarith

/-! ## Polynomial Growth and Local Taylor Expansion Helpers -/

private lemma eval_add_eq_sum_hasseDeriv (f : Polynomial ℤ) (x y : ℤ) :
    f.eval (x + y) =
      ∑ r ∈ Finset.range (f.natDegree + 1), (Polynomial.hasseDeriv r f).eval y * x ^ r := by
  rw [← Polynomial.taylor_eval y f x,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_taylor f y).le)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.taylor_coeff]

private lemma leadingCoeff_hasseDeriv_pos_of_monic {f : Polynomial ℤ} (hf : f.Monic) {r : ℕ}
    (hr : r ≤ f.natDegree) : 0 < (Polynomial.hasseDeriv r f).leadingCoeff := by
  have hcoeff : (Polynomial.hasseDeriv r f).coeff (f.natDegree - r) =
      (f.natDegree.choose r : ℤ) := by
    rw [Polynomial.hasseDeriv_coeff, show f.natDegree - r + r = f.natDegree by omega,
      show f.coeff f.natDegree = 1 from hf, mul_one]
  have hpos : (0 : ℤ) < (f.natDegree.choose r : ℤ) := by exact_mod_cast Nat.choose_pos hr
  have hdeg : (Polynomial.hasseDeriv r f).natDegree = f.natDegree - r :=
    le_antisymm (Polynomial.natDegree_hasseDeriv_le f r)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; omega))
  rw [Polynomial.leadingCoeff, hdeg, hcoeff]; exact hpos

private lemma natAbs_finset_sum_le {s : Finset ℕ} {g : ℕ → ℤ} :
    (∑ i ∈ s, g i).natAbs ≤ ∑ i ∈ s, (g i).natAbs := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma natAbs_sum_range_eval_le (P : Polynomial ℤ) {k n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range k, P.coeff i * (n : ℤ) ^ i).natAbs ≤
      (∑ i ∈ Finset.range k, (P.coeff i).natAbs) * n ^ (k - 1) := by
  refine natAbs_finset_sum_le.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_le : i ≤ k - 1 := by have := Finset.mem_range.mp hi; omega
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hi_le)

private lemma natAbs_eval_le (P : Polynomial ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (P.eval (n : ℤ)).natAbs ≤
      (∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).natAbs) * n ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self P.natDegree)]
  have h := natAbs_sum_range_eval_le P (k := P.natDegree + 1) hn
  rw [Nat.add_sub_cancel] at h
  exact h

private lemma exists_eval_ge_one (P : Polynomial ℤ) (hlead : 0 < P.leadingCoeff) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → 1 ≤ P.eval (n : ℤ) := by
  rcases eq_or_ne P.natDegree 0 with hd0 | hd1
  · refine ⟨1, le_rfl, fun n _ ↦ ?_⟩
    rw [Polynomial.eval_eq_sum_range' (by omega : P.natDegree < 1), Finset.sum_range_one,
      pow_zero, mul_one, show P.coeff 0 = P.leadingCoeff by rw [Polynomial.leadingCoeff, hd0]]
    omega
  · set B := ∑ i ∈ Finset.range P.natDegree, (P.coeff i).natAbs
    refine ⟨B + 1, by omega, fun n hn ↦ ?_⟩
    have hpow_ge : 1 ≤ (n : ℤ) ^ (P.natDegree - 1) := one_le_pow₀ (by omega)
    have htail_abs : |∑ i ∈ Finset.range P.natDegree, P.coeff i * (n : ℤ) ^ i| ≤
        (B : ℤ) * (n : ℤ) ^ (P.natDegree - 1) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_sum_range_eval_le P (by omega)
    have heval : P.eval (n : ℤ) = P.leadingCoeff * (n : ℤ) ^ P.natDegree +
        ∑ i ∈ Finset.range P.natDegree, P.coeff i * (n : ℤ) ^ i := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self P.natDegree), Finset.sum_range_succ,
        add_comm, Polynomial.leadingCoeff]
    have hpow_eq : (n : ℤ) ^ P.natDegree = (n : ℤ) * (n : ℤ) ^ (P.natDegree - 1) := by
      conv_lhs => rw [show P.natDegree = (P.natDegree - 1) + 1 by omega, pow_succ]
      ring
    have hlead_mul : (n : ℤ) ^ P.natDegree ≤ P.leadingCoeff * (n : ℤ) ^ P.natDegree :=
      le_mul_of_one_le_left (by positivity) hlead
    have hstep : (1 : ℤ) * (n : ℤ) ^ (P.natDegree - 1) ≤
        ((n : ℤ) - (B : ℤ)) * (n : ℤ) ^ (P.natDegree - 1) :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    linarith [(abs_le.mp htail_abs).1]

private lemma monic_eval_sandwich {f : Polynomial ℤ} (hf_monic : f.Monic)
    (hf_deg : 2 ≤ f.natDegree) :
    ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
      (n : ℤ) ^ f.natDegree ≤ 2 * f.eval (n : ℤ) ∧
        f.eval (n : ℤ) ≤ 2 * (n : ℤ) ^ f.natDegree := by
  set d := f.natDegree; set B := ∑ i ∈ Finset.range d, (f.coeff i).natAbs
  refine ⟨2 * B + 2, by omega, fun n hn ↦ ?_⟩
  have htail_abs : |∑ i ∈ Finset.range d, f.coeff i * (n : ℤ) ^ i| ≤
      (B : ℤ) * (n : ℤ) ^ (d - 1) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_sum_range_eval_le f (by omega)
  have hB2 : 2 * (B : ℤ) * (n : ℤ) ^ (d - 1) ≤ (n : ℤ) ^ d := by
    have hpow : (n : ℤ) ^ d = (n : ℤ) * (n : ℤ) ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow]; exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have heval : f.eval (n : ℤ) = (n : ℤ) ^ d +
      ∑ i ∈ Finset.range d, f.coeff i * (n : ℤ) ^ i := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self d), Finset.sum_range_succ, add_comm,
      show f.coeff d = 1 from hf_monic, one_mul]
  have hB_nonneg : (0 : ℤ) ≤ (B : ℤ) * (n : ℤ) ^ (d - 1) := by positivity
  exact ⟨by linarith [(abs_le.mp htail_abs).1], by linarith [(abs_le.mp htail_abs).2]⟩

/-! ## Popovici's Lower Bound for Polynomial Pattern Sequences -/

private lemma eval_two_pow_add_eq_sum {f : Polynomial ℤ} {d n t : ℕ} (hf_deg : f.natDegree = d)
    (hderiv : ∀ r ≤ d, 1 ≤ (Polynomial.hasseDeriv r f).eval (n : ℤ)) :
    (f.eval ((2 ^ t + n : ℕ) : ℤ)).toNat =
      ∑ r ∈ Finset.range (d + 1),
        ((Polynomial.hasseDeriv r f).eval (n : ℤ)).toNat * 2 ^ (r * t) := by
  have hz : f.eval ((2 ^ t + n : ℕ) : ℤ) =
      ((∑ r ∈ Finset.range (d + 1),
        ((Polynomial.hasseDeriv r f).eval (n : ℤ)).toNat * 2 ^ (r * t) : ℕ) : ℤ) := by
    push_cast [Nat.cast_add, Nat.cast_pow]; rw [eval_add_eq_sum_hasseDeriv, hf_deg]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Int.toNat_of_nonneg (le_trans zero_le_one
      (hderiv r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))), ← pow_mul, mul_comm t r]
  rw [hz, Int.toNat_natCast]

private lemma patternPolySeq_agree_of_lt {k s d n : ℕ} (hk : 1 ≤ k) (hs : 2 ≤ s)
    {f : Polynomial ℤ} (hf_deg : f.natDegree = d)
    (hderiv : ∀ r ≤ d, 1 ≤ (Polynomial.hasseDeriv r f).eval (n : ℤ))
    (hB : ∀ r ≤ d, ((Polynomial.hasseDeriv r f).eval (n : ℤ)).toNat < 2 ^ (s - 1)) :
    patternPolySeq k f (2 ^ s + n) = patternPolySeq k f (2 ^ (s + 1) + n) := by
  let B : ℕ → ℕ := fun r ↦ ((Polynomial.hasseDeriv r f).eval (n : ℤ)).toNat
  rw [patternPolySeq_apply, patternPolySeq_apply, eval_two_pow_add_eq_sum hf_deg hderiv,
    eval_two_pow_add_eq_sum hf_deg hderiv,
    patternSeq_sum_two_pow_mul hk hs (d + 1) B (fun r hr ↦ hB r (Nat.lt_succ_iff.mp hr)),
    patternSeq_sum_two_pow_mul hk (by omega : 2 ≤ s + 1) (d + 1) B
      (fun r hr ↦ (hB r (Nat.lt_succ_iff.mp hr)).trans_le
        (pow_le_pow_right₀ (by norm_num) (by omega)))]

private lemma patternSeq_peel_mismatch {k s d M u₀ c : ℕ} (hk : 1 ≤ k) (hs : 2 ≤ s)
    (hd : 2 ≤ d) (hc_pos : 1 ≤ c)
    (hc_ne : patternSeq k (u₀ + c) ≠ patternSeq k (2 * u₀ + c))
    {f : Polynomial ℤ} (hf_deg : f.natDegree = d)
    {n₁ r : ℕ} (hderiv : ∀ j ≤ d, 1 ≤ (Polynomial.hasseDeriv j f).eval (n₁ : ℤ))
    (hf0 : (f.eval (n₁ : ℤ)).toNat = c * 2 ^ s + r) (hr_lt : r < 2 ^ (s - 1))
    (hM_eq : M = 2 ^ (Nat.log 2 (2 * u₀ + c) + 2))
    (hdvd_deriv : (M : ℤ) ∣ f.derivative.eval (n₁ : ℤ) - (u₀ : ℤ))
    (hB1_lt : c + 2 * (f.derivative.eval (n₁ : ℤ)).toNat < 2 ^ (s - 1))
    (hBr_lt : ∀ j ∈ Finset.range (d - 1),
      ((Polynomial.hasseDeriv (j + 2) f).eval (n₁ : ℤ)).toNat < 2 ^ (s - 1)) :
    patternPolySeq k f (2 ^ s + n₁) ≠ patternPolySeq k f (2 ^ (s + 1) + n₁) := by
  let L := Nat.log 2 (2 * u₀ + c) + 2
  have hu₀_c : 2 * u₀ + c < 2 ^ (L - 1) := by
    rw [show L - 1 = Nat.log 2 (2 * u₀ + c) + 1 by dsimp [L]]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  let B : ℕ → ℕ := fun j ↦ ((Polynomial.hasseDeriv j f).eval (n₁ : ℤ)).toNat
  have hB0_eq : B 0 = c * 2 ^ s + r := by simpa [B, Polynomial.hasseDeriv_zero'] using hf0
  have hB1_eq : B 1 = (f.derivative.eval (n₁ : ℤ)).toNat := by
    dsimp [B]; rw [Polynomial.hasseDeriv_one']
  let T₁ := ∑ j ∈ Finset.range (d - 1), B (j + 2) * 2 ^ (j * s)
  let T₂ := ∑ j ∈ Finset.range (d - 1), B (j + 2) * 2 ^ (j * (s + 1))
  have hT_eq : patternSeq k T₁ = patternSeq k T₂ := by
    dsimp [T₁, T₂]
    rw [patternSeq_sum_two_pow_mul hk hs (d - 1) (fun j ↦ B (j + 2))
        (fun j hj ↦ hBr_lt j (Finset.mem_range.mpr hj)),
      patternSeq_sum_two_pow_mul hk (by omega : 2 ≤ s + 1) (d - 1) (fun j ↦ B (j + 2))
        (fun j hj ↦ (hBr_lt j (Finset.mem_range.mpr hj)).trans_le
          (pow_le_pow_right₀ (by norm_num) (by omega)))]
  have hsum_split : ∀ g : ℕ → ℕ,
      ∑ j ∈ Finset.range (d + 1), g j = (∑ j ∈ Finset.range (d - 1), g (j + 2)) + g 1 + g 0 :=
    fun g ↦ by
      rw [Finset.sum_range_succ', show d = (d - 1) + 1 by omega, Finset.sum_range_succ']; rfl
  have hT_factor : ∀ t : ℕ, ∑ j ∈ Finset.range (d - 1), B (j + 2) * 2 ^ ((j + 2) * t) =
      2 ^ (2 * t) * ∑ j ∈ Finset.range (d - 1), B (j + 2) * 2 ^ (j * t) := fun t ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (j + 2) * t = 2 * t + j * t by ring, pow_add]; ring
  have hsplit_s : (f.eval ((2 ^ s + n₁ : ℕ) : ℤ)).toNat =
      2 ^ (2 * s) * T₁ + (2 ^ s * (c + B 1) + r) := by
    rw [eval_two_pow_add_eq_sum hf_deg hderiv]
    change ∑ j ∈ Finset.range (d + 1), B j * 2 ^ (j * s) = _
    rw [hsum_split, zero_mul, pow_zero, mul_one, one_mul, hB0_eq, hT_factor s]; dsimp [T₁]; ring
  have hsplit_s1 : (f.eval ((2 ^ (s + 1) + n₁ : ℕ) : ℤ)).toNat =
      2 ^ (2 * (s + 1)) * T₂ + (2 ^ s * (c + 2 * B 1) + r) := by
    rw [eval_two_pow_add_eq_sum hf_deg hderiv]
    change ∑ j ∈ Finset.range (d + 1), B j * 2 ^ (j * (s + 1)) = _
    rw [hsum_split, zero_mul, pow_zero, mul_one, one_mul, hB0_eq, hT_factor (s + 1), pow_succ 2 s]
    dsimp [T₂]; ring
  have hlow_bound : ∀ a : ℕ, a < 2 ^ (s - 1) → 2 ^ s * a + r < 2 ^ (2 * s - 1) := fun a ha ↦ by
    have hpos : 1 ≤ 2 ^ (s - 1) := Nat.one_le_pow _ 2 (by norm_num)
    have hpow : 2 ^ s * 2 ^ (s - 1) = 2 ^ (2 * s - 1) := by
      rw [← pow_add, show s + (s - 1) = 2 * s - 1 by omega]
    have hge : 2 ^ s ≤ 2 ^ (2 * s - 1) := by rw [← hpow]; exact Nat.le_mul_of_pos_right _ hpos
    have h2s_ge : 2 ^ (s - 1) ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul : 2 ^ s * a ≤ 2 ^ s * (2 ^ (s - 1) - 1) := Nat.mul_le_mul_left (2 ^ s) (by omega)
    rw [Nat.mul_sub_left_distrib, mul_one, hpow] at hmul; omega
  rw [← hB1_eq] at hB1_lt
  have hlow_s : 2 ^ s * (c + B 1) + r < 2 ^ (2 * s - 1) := hlow_bound (c + B 1) (by omega)
  have hlow_s1 : 2 ^ s * (c + 2 * B 1) + r < 2 ^ (2 * (s + 1) - 1) :=
    (hlow_bound (c + 2 * B 1) hB1_lt).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  have hmod : B 1 % 2 ^ L = u₀ := by
    have hB1_cast : (B 1 : ℤ) = f.derivative.eval (n₁ : ℤ) := by
      have := hderiv 1 (by omega); rw [Polynomial.hasseDeriv_one'] at this
      rw [hB1_eq, Int.toNat_of_nonneg (by omega)]
    have hdvd_nat : ((2 ^ L : ℕ) : ℤ) ∣ (B 1 : ℤ) - (u₀ : ℤ) := by
      rw [hB1_cast]; push_cast; simpa [L, hM_eq] using hdvd_deriv
    have heq_mod : ((B 1 : ℤ) % (2 ^ L : ℕ)) = ((u₀ : ℤ) % (2 ^ L : ℕ)) :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by simpa using hdvd_nat))
    have hu_lt : u₀ < 2 ^ L := by
      have : 2 ^ (L - 1) ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (by dsimp [L]; omega)
      omega
    have hnat : B 1 % 2 ^ L = u₀ % 2 ^ L := by exact_mod_cast heq_mod
    rwa [Nat.mod_eq_of_lt hu_lt] at hnat
  set Q := B 1 / 2 ^ L
  have hB1_decomp : B 1 = 2 ^ L * Q + u₀ := by
    have := Nat.div_add_mod (B 1) (2 ^ L); rw [hmod] at this; exact this.symm
  have hqB1 : patternSeq k (c + B 1) = patternSeq k Q + patternSeq k (u₀ + c) := by
    rw [hB1_decomp, show c + (2 ^ L * Q + u₀) = 2 ^ L * Q + (u₀ + c) by ring]
    exact patternSeq_two_pow_mul_add hk (by dsimp [L]; omega) Q (by omega)
  have hq2B1 : patternSeq k (c + 2 * B 1) = patternSeq k Q + patternSeq k (2 * u₀ + c) := by
    rw [hB1_decomp, show c + 2 * (2 ^ L * Q + u₀) = 2 ^ (L + 1) * Q + (2 * u₀ + c) by
      rw [pow_succ]; ring]
    refine patternSeq_two_pow_mul_add hk (show 1 ≤ L + 1 by omega) Q ?_
    have hle : 2 ^ (L - 1) ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (by dsimp [L]; omega)
    rw [show L + 1 - 1 = L by omega]; omega
  rw [patternPolySeq_apply, patternPolySeq_apply, hsplit_s, hsplit_s1,
    patternSeq_two_pow_mul_add hk (by omega) T₁ hlow_s,
    patternSeq_two_pow_mul_add hk (by omega) T₂ hlow_s1,
    patternSeq_two_pow_mul_add hk (by omega) (c + B 1) hr_lt,
    patternSeq_two_pow_mul_add hk (by omega) (c + 2 * B 1) hr_lt, hT_eq, hqB1, hq2B1]
  exact fun heq ↦ hc_ne (add_left_cancel (add_right_cancel (add_left_cancel heq)))

private lemma nat_mul_pow_lt_two_pow_pred {a n₁ K₁ d s : ℕ} (hd : 2 ≤ d) (hs : d ≤ s)
    (hn₁_pow : n₁ ^ d < K₁ * 2 ^ s) (hK : a ^ d * K₁ ^ (d - 1) * 2 ^ d < 2 ^ s) :
    a * n₁ ^ (d - 1) < 2 ^ (s - 1) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero ha0
    have hK_lt : a ^ d * K₁ ^ (d - 1) < 2 ^ (s - d) := by
      rw [show 2 ^ s = 2 ^ (s - d) * 2 ^ d by rw [← pow_add, show s - d + d = s by omega]] at hK
      exact Nat.lt_of_mul_lt_mul_right hK
    have hpow_n : (n₁ ^ (d - 1)) ^ d < (K₁ * 2 ^ s) ^ (d - 1) := by
      rw [← pow_mul, mul_comm (d - 1) d, pow_mul]
      exact Nat.pow_lt_pow_left hn₁_pow (by omega)
    have hpow : (a * n₁ ^ (d - 1)) ^ d < (2 ^ (s - 1)) ^ d := by
      calc (a * n₁ ^ (d - 1)) ^ d = a ^ d * (n₁ ^ (d - 1)) ^ d := mul_pow _ _ d
        _ < a ^ d * (K₁ * 2 ^ s) ^ (d - 1) := Nat.mul_lt_mul_of_pos_left hpow_n (by positivity)
        _ = (a ^ d * K₁ ^ (d - 1)) * 2 ^ (s * (d - 1)) := by rw [mul_pow, ← pow_mul]; ring
        _ < 2 ^ (s - d) * 2 ^ (s * (d - 1)) := Nat.mul_lt_mul_of_pos_right hK_lt (by positivity)
        _ = (2 ^ (s - 1)) ^ d := by
          rw [← pow_add, ← pow_mul, show s - d + s * (d - 1) = (s - 1) * d by
            zify [hs, show 1 ≤ d by omega, show 1 ≤ s by omega]; ring]
    by_contra! hge
    have := Nat.pow_le_pow_left hge d
    omega

/-- Popovici's lower bound $M(\mathcal{P}_k'', N) \gg N^{1 / d}$ on the $N$th maximum-order
complexity of the pattern sequence evaluated along a monic integer polynomial `f` of degree
`2 ≤ d` taking nonnegative values on `ℕ`. -/
theorem exists_pos_nthMaxOrderComplexity_patternPolySeq_ge
    {k : ℕ} (hk : 1 ≤ k) {f : Polynomial ℤ} (hf_monic : f.Monic)
    (hf_deg : 2 ≤ f.natDegree) (hf_nn : ∀ n : ℕ, 0 ≤ f.eval (n : ℤ)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ) ^ (1 / (f.natDegree : ℝ)) ≤
        (nthMaxOrderComplexity (patternPolySeq k f) N : ℝ) := by
  set d := f.natDegree
  have hex_deriv : ∀ r : ℕ, ∃ N_r : ℕ, 1 ≤ N_r ∧
      (r ≤ d → ∀ n : ℕ, N_r ≤ n → 1 ≤ (Polynomial.hasseDeriv r f).eval (n : ℤ)) := fun r ↦ by
    by_cases hr : r ≤ d
    · obtain ⟨N_r, hN_pos, hN⟩ := exists_eval_ge_one (Polynomial.hasseDeriv r f)
        (leadingCoeff_hasseDeriv_pos_of_monic hf_monic hr)
      exact ⟨N_r, hN_pos, fun _ ↦ hN⟩
    · exact ⟨1, le_rfl, fun h ↦ absurd h hr⟩
  choose N_deriv hN_deriv_pos hN_deriv using hex_deriv
  obtain ⟨N_sw, hN_sw_pos, hN_sw⟩ := monic_eval_sandwich hf_monic hf_deg
  set n₀ := max N_sw (1 + (Finset.range (d + 1)).sup N_deriv)
  have hn₀_pos : 1 ≤ n₀ := le_trans hN_sw_pos (le_max_left _ _)
  have hderiv_ge1 : ∀ r ≤ d, ∀ n : ℕ, n₀ ≤ n →
      1 ≤ (Polynomial.hasseDeriv r f).eval (n : ℤ) := fun r hr n hn ↦ by
    have hsup := Finset.le_sup (f := N_deriv) (Finset.mem_range.mpr (by omega : r < d + 1))
    exact hN_deriv r hr n (by omega)
  have hsw : ∀ n : ℕ, n₀ ≤ n →
      n ^ d ≤ 2 * (f.eval (n : ℤ)).toNat ∧ (f.eval (n : ℤ)).toNat ≤ 2 * n ^ d := fun n hn ↦ by
    obtain ⟨h1, h2⟩ := hN_sw n (le_trans (le_max_left _ _) hn)
    rw [← Int.toNat_of_nonneg (hf_nn n)] at h1 h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  set C_B := 1 + (Finset.range (d + 1)).sup fun r ↦
    ∑ i ∈ Finset.range ((Polynomial.hasseDeriv r f).natDegree + 1),
      ((Polynomial.hasseDeriv r f).coeff i).natAbs
  have hC_B_pos : 1 ≤ C_B := by omega
  have hB_bound : ∀ r ≤ d, ∀ n : ℕ, 1 ≤ n →
      ((Polynomial.hasseDeriv r f).eval (n : ℤ)).toNat ≤ C_B * n ^ (d - r) := fun r hr n hn ↦ by
    have hmem : r ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    have hsum_le : ∑ i ∈ Finset.range ((Polynomial.hasseDeriv r f).natDegree + 1),
        ((Polynomial.hasseDeriv r f).coeff i).natAbs ≤ C_B :=
      (Finset.le_sup (f := fun r ↦ ∑ i ∈ Finset.range ((Polynomial.hasseDeriv r f).natDegree + 1),
        ((Polynomial.hasseDeriv r f).coeff i).natAbs) hmem).trans (by omega)
    exact (by omega : ((Polynomial.hasseDeriv r f).eval (n : ℤ)).toNat ≤
        ((Polynomial.hasseDeriv r f).eval (n : ℤ)).natAbs).trans
      ((natAbs_eval_le _ hn).trans (Nat.mul_le_mul hsum_le
        (Nat.pow_le_pow_right hn (Polynomial.natDegree_hasseDeriv_le f r))))
  set u₀ := (f.derivative.eval (n₀ : ℤ)).toNat
  have hu₀_pos : 1 ≤ u₀ := by
    have h1 := hderiv_ge1 1 (by omega) n₀ le_rfl; rw [Polynomial.hasseDeriv_one'] at h1
    dsimp [u₀]; omega
  obtain ⟨q₀, hq₀_pos, hq₀_ne⟩ := exists_patternSeq_shift_ne hk hu₀_pos
  set L := Nat.log 2 (2 * u₀ + q₀) + 2
  set M := 2 ^ L
  have hM_pos : 1 ≤ M := Nat.one_le_pow L 2 (by norm_num)
  set K₁ := 2 * q₀ * (M + 1) ^ d
  set K₂ := (d * C_B * M ^ d) ^ d * K₁ ^ (d - 1)
  set K₃ := (q₀ + 2 * C_B) ^ d * K₁ ^ (d - 1)
  set f₀ := (f.eval (n₀ : ℤ)).toNat
  set H := max (f₀ + 1) (max (2 * C_B * (2 * n₀) ^ d + 2)
    (max K₁ (max (K₂ * 2 ^ d) (K₃ * 2 ^ d))))
  set S₀ := max d (Nat.log 2 H + 1)
  set N₀ := 3 * 2 ^ S₀
  set A : ℝ := 12 * (C_B : ℝ) * (2 : ℝ) ^ d
  have hA_pos : 0 < A := by positivity
  refine ⟨A⁻¹ ^ (1 / (d : ℝ)), Real.rpow_pos_of_pos (inv_pos.mpr hA_pos) _, N₀, fun N hN ↦ ?_⟩
  set s := Nat.log 2 (N / 3)
  have h2S : 1 ≤ 2 ^ S₀ := Nat.one_le_pow S₀ 2 (by norm_num)
  have hN3_ge : 2 ^ S₀ ≤ N / 3 := by dsimp [N₀] at hN; omega
  have hs_ge_S₀ : S₀ ≤ s := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hN3_ge
  have hs_ge_d : d ≤ s := (le_max_left _ _).trans hs_ge_S₀
  have hs_ge2 : 2 ≤ s := by omega
  have hs_lo : 3 * 2 ^ s ≤ N := by
    have hpow : 2 ^ s ≤ N / 3 := Nat.pow_log_le_self 2 (by omega); omega
  have hs_hi : N < 6 * 2 ^ s := by
    have hpow := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (N / 3)
    rw [pow_succ] at hpow; change N / 3 < 2 ^ s * 2 at hpow; omega
  have hH_lt : H < 2 ^ s :=
    (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) H).trans_le
      (pow_le_pow_right₀ (by norm_num) ((le_max_right _ _).trans hs_ge_S₀))
  have hex_t : ∃ t : ℕ, q₀ * 2 ^ s ≤ (f.eval ((n₀ + M * t : ℕ) : ℤ)).toNat := by
    refine ⟨2 * q₀ * 2 ^ s, ?_⟩
    have hlow := (hsw (n₀ + M * (2 * q₀ * 2 ^ s)) (by omega)).1
    have hmul : 2 * q₀ * 2 ^ s ≤ M * (2 * q₀ * 2 ^ s) := Nat.le_mul_of_pos_left _ hM_pos
    have hpow : 2 * q₀ * 2 ^ s ≤ (n₀ + M * (2 * q₀ * 2 ^ s)) ^ d :=
      (by omega : 2 * q₀ * 2 ^ s ≤ n₀ + M * (2 * q₀ * 2 ^ s)).trans
        (Nat.le_self_pow (by dsimp [d]; omega) _)
    linarith
  classical
  set t₁ := Nat.find hex_t
  have ht₁_spec : q₀ * 2 ^ s ≤ (f.eval ((n₀ + M * t₁ : ℕ) : ℤ)).toNat := Nat.find_spec hex_t
  have ht₁_pos : 1 ≤ t₁ := by
    by_contra! ht0
    rw [show t₁ = 0 by omega, mul_zero, add_zero] at ht₁_spec
    have hle_H : f₀ < 2 ^ s := lt_of_le_of_lt (le_trans (Nat.le_succ _) (le_max_left _ _)) hH_lt
    have : 2 ^ s ≤ q₀ * 2 ^ s := Nat.le_mul_of_pos_left (2 ^ s) hq₀_pos
    dsimp [f₀] at hle_H; omega
  set n₁' := n₀ + M * (t₁ - 1)
  set n₁ := n₀ + M * t₁
  have hn₁'_ge : n₀ ≤ n₁' := by omega
  have hn₁_eq : n₁ = n₁' + M := by
    dsimp [n₁, n₁']
    conv_lhs => rw [show t₁ = (t₁ - 1) + 1 by omega, mul_add, mul_one]
    omega
  have hn₁'_lt : (f.eval (n₁' : ℤ)).toNat < q₀ * 2 ^ s :=
    not_le.mp (Nat.find_min hex_t (show t₁ - 1 < t₁ by omega))
  have hn₁_pow : n₁ ^ d < K₁ * 2 ^ s := by
    have h1 : (n₁') ^ d ≤ 2 * (f.eval (n₁' : ℤ)).toNat := (hsw n₁' hn₁'_ge).1
    have h2 : (n₁') ^ d < 2 * q₀ * 2 ^ s := by linarith
    have hn₁_le : n₁ ≤ (M + 1) * n₁' := by
      have : M ≤ M * n₁' := Nat.le_mul_of_pos_right M (by omega); rw [hn₁_eq]; nlinarith
    have hpow_le : n₁ ^ d ≤ (M + 1) ^ d * (n₁') ^ d :=
      (Nat.pow_le_pow_left hn₁_le d).trans_eq (mul_pow _ _ d)
    calc n₁ ^ d ≤ (M + 1) ^ d * (n₁') ^ d := hpow_le
      _ < (M + 1) ^ d * (2 * q₀ * 2 ^ s) :=
        Nat.mul_lt_mul_of_pos_left h2 (Nat.one_le_pow d (M + 1) (by omega))
      _ = K₁ * 2 ^ s := by dsimp [K₁]; ring
  have hn₁_lt_2s : n₁ < 2 ^ s := by
    have hK₁_lt : K₁ < 2 ^ s :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_max_right _ _))) hH_lt
    have hn₁_sq : n₁ ^ 2 < (2 ^ s) ^ 2 :=
      ((Nat.pow_le_pow_right (by omega) hf_deg).trans_lt hn₁_pow).trans
        (by rw [sq]; exact Nat.mul_lt_mul_of_pos_right hK₁_lt (by positivity))
    by_contra! hge; have := Nat.pow_le_pow_left hge 2; omega
  set r := (f.eval (n₁ : ℤ)).toNat - q₀ * 2 ^ s
  have hf_decomp : (f.eval (n₁ : ℤ)).toNat = q₀ * 2 ^ s + r := by omega
  have hr_lt : r < 2 ^ (s - 1) := by
    have hdiff_int : f.eval (n₁ : ℤ) - f.eval (n₁' : ℤ) =
        ∑ j ∈ Finset.range d,
          (Polynomial.hasseDeriv (j + 1) f).eval (n₁' : ℤ) * (M : ℤ) ^ (j + 1) := by
      have hnat : (n₁ : ℤ) = (M : ℤ) + (n₁' : ℤ) := by exact_mod_cast (by omega : n₁ = M + n₁')
      rw [hnat, eval_add_eq_sum_hasseDeriv, Finset.sum_range_succ', pow_zero, mul_one,
        Polynomial.hasseDeriv_zero']; ring
    have hz : (((f.eval (n₁ : ℤ)).toNat - (f.eval (n₁' : ℤ)).toNat : ℕ) : ℤ) =
        ((∑ j ∈ Finset.range d,
          ((Polynomial.hasseDeriv (j + 1) f).eval (n₁' : ℤ)).toNat * M ^ (j + 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega : (f.eval (n₁' : ℤ)).toNat ≤ (f.eval (n₁ : ℤ)).toNat),
        Int.toNat_of_nonneg (hf_nn n₁), Int.toNat_of_nonneg (hf_nn n₁'), hdiff_int]
      push_cast
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j + 1 ≤ d := by have := Finset.mem_range.mp hj; omega
      rw [Int.toNat_of_nonneg (by have := hderiv_ge1 (j + 1) hj_le n₁' hn₁'_ge; omega)]
    have hdiff_nat : (f.eval (n₁ : ℤ)).toNat - (f.eval (n₁' : ℤ)).toNat ≤
        (d * C_B * M ^ d) * n₁ ^ (d - 1) := by
      rw [show (f.eval (n₁ : ℤ)).toNat - (f.eval (n₁' : ℤ)).toNat = _ from Int.ofNat.inj hz]
      calc ∑ j ∈ Finset.range d,
              ((Polynomial.hasseDeriv (j + 1) f).eval (n₁' : ℤ)).toNat * M ^ (j + 1)
          ≤ ∑ _j ∈ Finset.range d, (C_B * n₁ ^ (d - 1)) * M ^ d := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le : j + 1 ≤ d := by have := Finset.mem_range.mp hj; omega
            have hpow1 : (n₁') ^ (d - (j + 1)) ≤ n₁ ^ (d - 1) :=
              (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
            exact Nat.mul_le_mul ((hB_bound (j + 1) hj_le n₁' (by omega)).trans
              (Nat.mul_le_mul_left C_B hpow1)) (Nat.pow_le_pow_right hM_pos hj_le)
        _ = (d * C_B * M ^ d) * n₁ ^ (d - 1) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
    exact lt_of_le_of_lt (by omega : r ≤ (d * C_B * M ^ d) * n₁ ^ (d - 1))
      (nat_mul_pow_lt_two_pow_pred hf_deg hs_ge_d hn₁_pow
        (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _)))) hH_lt))
  have hbound_small : (q₀ + 2 * C_B) * n₁ ^ (d - 1) < 2 ^ (s - 1) :=
    nat_mul_pow_lt_two_pow_pred hf_deg hs_ge_d hn₁_pow
      (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))) hH_lt)
  have hB1_lt : q₀ + 2 * (f.derivative.eval (n₁ : ℤ)).toNat < 2 ^ (s - 1) := by
    have h1 := hB_bound 1 (by omega) n₁ (by omega); rw [Polynomial.hasseDeriv_one'] at h1
    have hn_pos : 1 ≤ n₁ ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
    exact (by nlinarith : q₀ + 2 * (f.derivative.eval (n₁ : ℤ)).toNat ≤
      (q₀ + 2 * C_B) * n₁ ^ (d - 1)).trans_lt hbound_small
  have hBr_lt : ∀ j ∈ Finset.range (d - 1),
      ((Polynomial.hasseDeriv (j + 2) f).eval (n₁ : ℤ)).toNat < 2 ^ (s - 1) := fun j hj ↦ by
    have hj_le : j + 2 ≤ d := by have := Finset.mem_range.mp hj; omega
    have hpow : n₁ ^ (d - (j + 2)) ≤ n₁ ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact (((hB_bound (j + 2) hj_le n₁ (by omega)).trans (Nat.mul_le_mul_left C_B hpow)).trans
      (Nat.mul_le_mul_right _ (by omega : C_B ≤ q₀ + 2 * C_B))).trans_lt hbound_small
  have hdvd_deriv : (M : ℤ) ∣ f.derivative.eval (n₁ : ℤ) - (u₀ : ℤ) := by
    have hu₀_eq : (u₀ : ℤ) = f.derivative.eval (n₀ : ℤ) := by
      have h1 := hderiv_ge1 1 (by omega) n₀ le_rfl; rw [Polynomial.hasseDeriv_one'] at h1
      exact Int.toNat_of_nonneg (by omega)
    rw [hu₀_eq]
    have hdvd_n : (M : ℤ) ∣ (n₁ : ℤ) - (n₀ : ℤ) := ⟨(t₁ : ℤ), by
      have h : (n₁ : ℤ) = (n₀ : ℤ) + (M : ℤ) * (t₁ : ℤ) := by
        exact_mod_cast (rfl : n₁ = n₀ + M * t₁)
      linarith⟩
    exact dvd_trans hdvd_n (Polynomial.sub_dvd_eval_sub (n₁ : ℤ) (n₀ : ℤ) f.derivative)
  set w := n₁ - n₀
  have hdiff_w :
      patternPolySeq k f (2 ^ s + n₀ + w) ≠ patternPolySeq k f (2 ^ (s + 1) + n₀ + w) := by
    rw [show 2 ^ s + n₀ + w = 2 ^ s + n₁ by omega,
      show 2 ^ (s + 1) + n₀ + w = 2 ^ (s + 1) + n₁ by omega]
    exact patternSeq_peel_mismatch hk hs_ge2 hf_deg hq₀_pos hq₀_ne rfl
      (fun j hj ↦ hderiv_ge1 j hj n₁ (by omega)) hf_decomp hr_lt rfl hdvd_deriv hB1_lt hBr_lt
  have hex_u : ∃ u : ℕ,
      patternPolySeq k f (2 ^ s + n₀ + u) ≠ patternPolySeq k f (2 ^ (s + 1) + n₀ + u) :=
    ⟨w, hdiff_w⟩
  set m := Nat.find hex_u
  have hm_spec :
      patternPolySeq k f (2 ^ s + n₀ + m) ≠ patternPolySeq k f (2 ^ (s + 1) + n₀ + m) :=
    Nat.find_spec hex_u
  have hm_le_w : m ≤ w := Nat.find_min' hex_u hdiff_w
  have hjm : (2 ^ (s + 1) + n₀) + m < N := by
    have hle : 2 ^ (s + 1) + n₀ + m ≤ 2 ^ (s + 1) + n₁ := by omega
    rw [pow_succ 2] at hle ⊢; omega
  have hij : 2 ^ s + n₀ < 2 ^ (s + 1) + n₀ := by
    have : 2 ^ s < 2 ^ (s + 1) := pow_lt_pow_right₀ (by norm_num) (by omega); omega
  have hmoc : m + 1 ≤ nthMaxOrderComplexity (patternPolySeq k f) N :=
    le_moc_of_collision hij hjm (fun u hu ↦ by by_contra hne; exact Nat.find_min hex_u hu hne)
      (by simpa [Nat.add_assoc] using hm_spec)
  have hm_big : 2 ^ (s - 1) ≤ C_B * (n₀ + m) ^ d := by
    by_contra! hlt
    apply hm_spec
    rw [show 2 ^ s + n₀ + m = 2 ^ s + (n₀ + m) by omega,
      show 2 ^ (s + 1) + n₀ + m = 2 ^ (s + 1) + (n₀ + m) by omega]
    refine patternPolySeq_agree_of_lt hk hs_ge2 rfl
      (fun j hj ↦ hderiv_ge1 j hj (n₀ + m) (by omega)) fun j hj ↦ ?_
    have hpow : (n₀ + m) ^ (d - j) ≤ (n₀ + m) ^ d :=
      Nat.pow_le_pow_right (by omega) (Nat.sub_le d j)
    exact ((hB_bound j hj (n₀ + m) (by omega)).trans (Nat.mul_le_mul_left C_B hpow)).trans_lt hlt
  have hpow_2s : 2 ^ s = 2 * 2 ^ (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
    ring
  have hm_gt_n₀ : n₀ < m := by
    have hC_n₀ : 2 * C_B * (2 * n₀) ^ d < 2 ^ s :=
      lt_of_le_of_lt (le_trans (by omega : 2 * C_B * (2 * n₀) ^ d ≤ 2 * C_B * (2 * n₀) ^ d + 2)
        (le_trans (le_max_left _ _) (le_max_right _ _))) hH_lt
    rw [hpow_2s] at hC_n₀
    have hpow_lt : (2 * n₀) ^ d < (n₀ + m) ^ d := Nat.lt_of_mul_lt_mul_left (by linarith :
      C_B * (2 * n₀) ^ d < C_B * (n₀ + m) ^ d)
    by_contra! hle; have := Nat.pow_le_pow_left (by omega : n₀ + m ≤ 2 * n₀) d; omega
  have hm_pow_bound : N ≤ 12 * C_B * 2 ^ d * m ^ d := by
    have hpow_le : (n₀ + m) ^ d ≤ 2 ^ d * m ^ d :=
      (Nat.pow_le_pow_left (by omega : n₀ + m ≤ 2 * m) d).trans_eq (mul_pow 2 m d)
    have h2s_eq : 6 * 2 ^ s = 12 * 2 ^ (s - 1) := by rw [hpow_2s]; ring
    calc N ≤ 6 * 2 ^ s := le_of_lt hs_hi
      _ = 12 * 2 ^ (s - 1) := h2s_eq
      _ ≤ 12 * (C_B * (n₀ + m) ^ d) := Nat.mul_le_mul_left 12 hm_big
      _ ≤ 12 * (C_B * (2 ^ d * m ^ d)) := Nat.mul_le_mul_left 12 (Nat.mul_le_mul_left C_B hpow_le)
      _ = 12 * C_B * 2 ^ d * m ^ d := by ring
  have hN_real : (N : ℝ) / A ≤ (m : ℝ) ^ (d : ℝ) := by
    have h1 : (N : ℝ) ≤ A * (m : ℝ) ^ d := by dsimp [A]; exact_mod_cast hm_pow_bound
    rw [Real.rpow_natCast]; exact (div_le_iff₀ hA_pos).mpr (by linarith)
  have hrpow : ((N : ℝ) / A) ^ (1 / (d : ℝ)) ≤ (m : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hN_real (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    have h2 : ((m : ℝ) ^ (d : ℝ)) ^ (1 / (d : ℝ)) = (m : ℝ) := by
      rw [one_div]; exact Real.rpow_rpow_inv (by positivity) (by positivity)
    exact h1.trans_eq h2
  have hmul : A⁻¹ ^ (1 / (d : ℝ)) * (N : ℝ) ^ (1 / (d : ℝ)) = ((N : ℝ) / A) ^ (1 / (d : ℝ)) := by
    rw [show (N : ℝ) / A = A⁻¹ * (N : ℝ) by ring, Real.mul_rpow (by positivity) (by positivity)]
  have hmoc_real : (m : ℝ) ≤ (nthMaxOrderComplexity (patternPolySeq k f) N : ℝ) := by
    exact_mod_cast (by omega : m ≤ nthMaxOrderComplexity (patternPolySeq k f) N)
  linarith

/-- Popovici's lower bound $\Phi_2(\mathcal{P}_k'', N) \gg N^{1 / d}$ on the $N$th $2$-adic
complexity of the pattern sequence evaluated along a monic integer polynomial `f` of degree
`2 ≤ d` taking nonnegative values on `ℕ`. -/
theorem exists_pos_nthTwoAdicComplexity_patternPolySeq_ge
    {k : ℕ} (hk : 1 ≤ k) {f : Polynomial ℤ} (hf_monic : f.Monic)
    (hf_deg : 2 ≤ f.natDegree) (hf_nn : ∀ n : ℕ, 0 ≤ f.eval (n : ℤ)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ) ^ (1 / (f.natDegree : ℝ)) ≤ nthTwoAdicComplexity (patternPolySeq k f) N := by
  obtain ⟨c₀, hc₀_pos, N₀, hmoc⟩ :=
    exists_pos_nthMaxOrderComplexity_patternPolySeq_ge hk hf_monic hf_deg hf_nn
  set d := f.natDegree
  set N₁ := max N₀ (Nat.ceil ((4 / c₀) ^ d) + 1)
  refine ⟨c₀ / 2, by positivity, N₁, fun N hN ↦ ?_⟩
  have hN_ge_N₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN_ge_ceil : ((4 / c₀) ^ d : ℝ) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast (le_trans (by omega : Nat.ceil ((4 / c₀) ^ d) ≤ N₁) hN))
  have hrpow : 4 / c₀ ≤ (N : ℝ) ^ (1 / (d : ℝ)) := by
    have h1 := Real.rpow_le_rpow (by positivity) hN_ge_ceil (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    have h2 : (((4 / c₀) ^ d : ℝ)) ^ (1 / (d : ℝ)) = 4 / c₀ := by
      rw [← Real.rpow_natCast, one_div]; exact Real.rpow_rpow_inv (by positivity) (by positivity)
    exact h2.symm.trans_le h1
  have h4_le : 4 ≤ c₀ * (N : ℝ) ^ (1 / (d : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hrpow hc₀_pos.le
    rwa [mul_div_cancel₀ _ hc₀_pos.ne'] at this
  have hsub := sub_two_lt_nthTwoAdicComplexity (patternPolySeq k f) N
  linarith [hmoc N hN_ge_N₀]

/-- Ceiling version of Popovici's lower bound
$\lceil \Phi_2(\mathcal{P}_k'', N) \rceil \gg N^{1 / d}$ for monic integer polynomials of
degree `2 ≤ d` taking nonnegative values on `ℕ`. -/
theorem exists_pos_ceil_nthTwoAdicComplexity_patternPolySeq_ge
    {k : ℕ} (hk : 1 ≤ k) {f : Polynomial ℤ} (hf_monic : f.Monic)
    (hf_deg : 2 ≤ f.natDegree) (hf_nn : ∀ n : ℕ, 0 ≤ f.eval (n : ℤ)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ) ^ (1 / (f.natDegree : ℝ)) ≤
        (⌈nthTwoAdicComplexity (patternPolySeq k f) N⌉ : ℝ) := by
  obtain ⟨c, hc, N₀, hbound⟩ :=
    exists_pos_nthTwoAdicComplexity_patternPolySeq_ge hk hf_monic hf_deg hf_nn
  exact ⟨c, hc, N₀, fun N hN ↦ (hbound N hN).trans (Int.le_ceil _)⟩

/-- Concrete joint-satisfiability witness instantiating `k = 1` and `f = X ^ 2`: all hypotheses of
`exists_pos_nthTwoAdicComplexity_patternPolySeq_ge` hold simultaneously and yield a positive
$\Omega(\sqrt{N})$ lower bound on `nthTwoAdicComplexity (patternPolySeq 1 (X ^ 2)) N`. -/
theorem exists_pos_nthTwoAdicComplexity_patternPolySeq_sq_witness :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ) ^ (1 / ((Polynomial.X ^ 2 : Polynomial ℤ).natDegree : ℝ)) ≤
        nthTwoAdicComplexity (patternPolySeq 1 (Polynomial.X ^ 2)) N :=
  exists_pos_nthTwoAdicComplexity_patternPolySeq_ge (by omega)
    (Polynomial.monic_X_pow 2) (by rw [Polynomial.natDegree_X_pow])
    fun n ↦ by simp

end Papers.arxiv_2309_12769
