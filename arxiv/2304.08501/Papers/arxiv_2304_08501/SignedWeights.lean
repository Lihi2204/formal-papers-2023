module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Michael Hartglass, Daniel
   Ostrov, Byron Walden, "A Fair Shake: How close can the sum of $n$-sided dice be to a uniform
   distribution?", arXiv:2304.08501 (v1), https://arxiv.org/abs/2304.08501v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Papers.arxiv_2304_08501.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Factorization
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Signed-Weight Uniform Attainability for $m$ Dice

This module formalizes Section 4 and Theorem 2 of
Asgarli, Hartglass, Ostrov, and Walden (`arXiv:2304.08501v1`), characterizing when $m \ge 2$
$n$-sided dice with real (possibly negative) side weights summing to $1$ can attain a uniform sum
distribution on $\{m, \dots, mn\}$:

- The uniform-sum generating polynomial $T(X) = 1 + X + \dots + X^N$ (`allOnesPoly`), its degree,
  monicity, evaluation at $1$, and the identity $(X - 1) T(X) = X^{N+1} - 1$.
- Real-root and multiplicity obstructions for even $n$: every odd-degree real polynomial has a
  real root (`exists_root_of_odd_natDegree`), the only possible real root of $T(X)$ is $-1$
  (`eq_neg_one_of_isRoot_allOnesPoly`) with multiplicity at most one
  (`not_sq_add_one_dvd_allOnesPoly`), so for $m \ge 2$ and even $n$ no normalized real side
  weights yield uniform totals (`not_uniform_multiDiceSumWeight_of_even`,
  `multiDiceUniformDist_pos_of_even`).
- Quadratic factorization over $\mathbb{R}[X]$ (`exists_prod_quadratic_of_isMonicOfDegree_two_mul`)
  and explicit construction of normalized signed side weights achieving uniform sum weights and
  $D = 0$ for every $m \ge 1$ and odd $n$ (`exists_uniform_multiDiceSumWeight_of_odd`).
- Full characterization (`exists_uniform_multiDiceSumWeight_iff_odd` and
  `exists_multiDiceUniformDist_eq_zero_iff_odd`).

## Main declarations

- `Papers.arxiv_2304_08501.allOnesPoly`
- `Papers.arxiv_2304_08501.exists_root_of_odd_natDegree`
- `Papers.arxiv_2304_08501.eq_neg_one_of_isRoot_allOnesPoly`
- `Papers.arxiv_2304_08501.not_sq_add_one_dvd_allOnesPoly`
- `Papers.arxiv_2304_08501.not_uniform_multiDiceSumWeight_of_even`
- `Papers.arxiv_2304_08501.multiDiceUniformDist_pos_of_even`
- `Papers.arxiv_2304_08501.exists_prod_quadratic_of_isMonicOfDegree_two_mul`
- `Papers.arxiv_2304_08501.exists_uniform_multiDiceSumWeight_of_odd`
- `Papers.arxiv_2304_08501.exists_uniform_multiDiceSumWeight_iff_odd`
- `Papers.arxiv_2304_08501.exists_multiDiceUniformDist_eq_zero_iff_odd`

## Source correspondence

- `main.tex`:
  - Section 1: `exists_uniform_multiDiceSumWeight_iff_odd`,
    `exists_multiDiceUniformDist_eq_zero_iff_odd`.
  - Section 4 (, `Theorem 2` and proof): `allOnesPoly`,
    `X_sub_one_mul_allOnesPoly`, `exists_root_of_odd_natDegree`,
    `eq_neg_one_of_isRoot_allOnesPoly`, `not_sq_add_one_dvd_allOnesPoly`,
    `not_uniform_multiDiceSumWeight_of_even`, `multiDiceUniformDist_pos_of_even`,
    `exists_prod_quadratic_of_isMonicOfDegree_two_mul`,
    `exists_uniform_multiDiceSumWeight_of_odd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_08501

open scoped BigOperators Polynomial

section AllOnesPolynomial

/-- The polynomial $T(X) = \sum_{s=0}^{N} X^s \in \mathbb{R}[X]$ whose coefficients are all $1$ up
to degree $N$. -/
noncomputable def allOnesPoly (N : ℕ) : ℝ[X] :=
  ∑ s ∈ Finset.range (N + 1), Polynomial.X ^ s

/-- Unfolding formula for `allOnesPoly`. -/
lemma allOnesPoly_def (N : ℕ) :
    allOnesPoly N = ∑ s ∈ Finset.range (N + 1), Polynomial.X ^ s :=
  rfl

/-- Coefficient formula for `allOnesPoly`. -/
@[simp, grind =]
lemma coeff_allOnesPoly (N s : ℕ) :
    (allOnesPoly N).coeff s = if s ≤ N then 1 else 0 := by
  rw [allOnesPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  by_cases hs : s ≤ N
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot, Finset.sum_eq_single s]
    · exact ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne
    · intro b _ hb
      exact ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hb
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle hs]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hb_lt : b < N + 1 := Finset.mem_range.mp hb
    exact ite_eq_right_iff.mpr fun heq ↦ absurd (by omega) hs

/-- The polynomial `allOnesPoly N` has `natDegree` equal to $N$. -/
@[simp, grind =]
lemma natDegree_allOnesPoly (N : ℕ) : (allOnesPoly N).natDegree = N := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro s hs
    rw [coeff_allOnesPoly]
    exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega)
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_allOnesPoly, ite_eq_left_iff.mpr (by omega)]
    exact one_ne_zero

/-- The polynomial `allOnesPoly N` is monic. -/
lemma monic_allOnesPoly (N : ℕ) : (allOnesPoly N).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_allOnesPoly, coeff_allOnesPoly]
  exact ite_eq_left_iff.mpr (by omega)

/-- The polynomial `allOnesPoly N` is monic of degree $N$. -/
lemma isMonicOfDegree_allOnesPoly (N : ℕ) : Polynomial.IsMonicOfDegree (allOnesPoly N) N :=
  ⟨natDegree_allOnesPoly N, monic_allOnesPoly N⟩

/-- Evaluating `allOnesPoly N` at $1$ yields $N + 1$. -/
@[simp, grind =]
lemma eval_one_allOnesPoly (N : ℕ) : (allOnesPoly N).eval 1 = (N : ℝ) + 1 := by
  rw [allOnesPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp [Nat.cast_add]

/-- Geometric-sum factorization $(X - 1) T(X) = X^{N+1} - 1$. -/
lemma X_sub_one_mul_allOnesPoly (N : ℕ) :
    (Polynomial.X - 1) * allOnesPoly N = Polynomial.X ^ (N + 1) - 1 :=
  mul_geom_sum Polynomial.X (N + 1)

end AllOnesPolynomial

section EvenObstruction

private lemma exists_root_of_odd_natDegree_of_leadingCoeff_pos {P : ℝ[X]}
    (hodd : Odd P.natDegree) (hlc : 0 < P.leadingCoeff) :
    ∃ r : ℝ, P.eval r = 0 := by
  have hdeg_pos : 0 < P.natDegree := by
    obtain ⟨d, hd⟩ := hodd
    omega
  have hdeg : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hdeg_pos
  have htop : Filter.Tendsto (fun x : ℝ ↦ P.eval x) Filter.atTop Filter.atTop :=
    P.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc.le
  obtain ⟨b, hb⟩ := (Filter.tendsto_atTop.mp htop 0).exists
  let Q : ℝ[X] := -P.comp (-Polynomial.X)
  have hQ_deg : 0 < Q.degree := by
    simpa [Q] using hdeg
  have hQ_lc : 0 < Q.leadingCoeff := by
    have hlcQ : Q.leadingCoeff = P.leadingCoeff := by
      simp [Q, Polynomial.comp_neg_X_leadingCoeff_eq, hodd.neg_one_pow]
    rwa [hlcQ]
  have htopQ : Filter.Tendsto (fun x : ℝ ↦ Q.eval x) Filter.atTop Filter.atTop :=
    Q.tendsto_atTop_of_leadingCoeff_nonneg hQ_deg hQ_lc.le
  obtain ⟨a, ha⟩ := (Filter.tendsto_atTop.mp htopQ 0).exists
  have ha' : P.eval (-a) ≤ 0 := by
    simp only [Q, Polynomial.eval_neg, Polynomial.eval_comp, Polynomial.eval_X,
      Left.nonneg_neg_iff] at ha
    exact ha
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge P.continuous ⟨-a, ha'⟩ ⟨b, hb⟩
  exact ⟨r, hr⟩

/-- Every real polynomial of odd `natDegree` has at least one real root. -/
lemma exists_root_of_odd_natDegree {P : ℝ[X]} (hodd : Odd P.natDegree) :
    ∃ r : ℝ, P.eval r = 0 := by
  have hdeg_pos : 0 < P.natDegree := by
    obtain ⟨d, hd⟩ := hodd
    omega
  have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hdeg_pos
  have hlc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  rcases lt_trichotomy P.leadingCoeff 0 with hneg | hzero | hpos
  · have hodd_neg : Odd (-P).natDegree := by
      rwa [Polynomial.natDegree_neg]
    have hlc_neg : 0 < (-P).leadingCoeff := by
      rw [Polynomial.leadingCoeff_neg]
      exact neg_pos.mpr hneg
    obtain ⟨r, hr⟩ := exists_root_of_odd_natDegree_of_leadingCoeff_pos hodd_neg hlc_neg
    refine ⟨r, ?_⟩
    simpa using hr
  · exact absurd hzero hlc_ne
  · exact exists_root_of_odd_natDegree_of_leadingCoeff_pos hodd hpos

/-- Any real root of `allOnesPoly N` must equal $-1$. -/
lemma eq_neg_one_of_isRoot_allOnesPoly {N : ℕ} {r : ℝ} (hr : (allOnesPoly N).eval r = 0) :
    r = -1 := by
  have hmul := congr_arg (Polynomial.eval r) (X_sub_one_mul_allOnesPoly N)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_pow, hr, mul_zero] at hmul
  have hpow : r ^ (N + 1) = 1 := sub_eq_zero.mp hmul.symm
  have habs_pow : |r| ^ (N + 1) = (1 : ℝ) ^ (N + 1) := by
    rw [← abs_pow, hpow, abs_one, one_pow]
  have habs : |r| = 1 :=
    (pow_left_inj₀ (abs_nonneg r) zero_le_one (Nat.succ_ne_zero N)).mp habs_pow
  rcases (abs_eq zero_le_one).mp habs with rfl | rfl
  · rw [eval_one_allOnesPoly] at hr
    linarith [Nat.cast_nonneg (α := ℝ) N]
  · rfl

/-- $(X + 1)^2$ never divides `allOnesPoly N` in $\mathbb{R}[X]$. -/
lemma not_sq_add_one_dvd_allOnesPoly (N : ℕ) : ¬ ((Polynomial.X + 1) ^ 2 ∣ allOnesPoly N) := by
  intro hdvd
  have hdvd' : (Polynomial.X + 1) ^ 2 ∣ (Polynomial.X ^ (N + 1) - 1 : ℝ[X]) := by
    rw [← X_sub_one_mul_allOnesPoly N]
    exact dvd_mul_of_dvd_right hdvd _
  obtain ⟨Q, hQ⟩ := hdvd'
  have hderiv := congr_arg Polynomial.derivative hQ
  have heval := congr_arg (Polynomial.eval (-1)) hderiv
  simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow_succ, Polynomial.derivative_one,
    sub_zero, sq, Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
    add_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one, neg_add_cancel, zero_mul,
    mul_zero] at heval
  rcases mul_eq_zero.mp heval with hN | hpow
  · linarith [Nat.cast_nonneg (α := ℝ) N]
  · exact pow_ne_zero N (by norm_num : (-1 : ℝ) ≠ 0) hpow

private lemma not_uniform_multiDiceSumWeight_of_even_pos {m n : ℕ} (hm : 2 ≤ m) (hn_pos : 1 ≤ n)
    (hn : Even n) (w : Fin m → Fin n → ℝ) :
    ¬ (∀ j ∈ Finset.Icc m (m * n),
      multiDiceSumWeight m n w j = 1 / ((m * (n - 1) + 1 : ℕ) : ℝ)) := by
  intro hunif
  obtain ⟨r, hr⟩ := hn
  have hodd_nm1 : Odd (n - 1) := ⟨r - 1, by omega⟩
  have hmn : m + m * (n - 1) = m * n := by
    calc
      m + m * (n - 1) = m * (n - 1 + 1) := by ring
      _ = m * n := by rw [Nat.sub_add_cancel hn_pos]
  let c : ℝ := 1 / ((m * (n - 1) + 1 : ℕ) : ℝ)
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    positivity
  have hprod_eq : ∏ k : Fin m, diePoly n (w k) = Polynomial.C c * allOnesPoly (m * (n - 1)) := by
    ext s
    rw [coeff_prod_diePoly, Polynomial.coeff_C_mul, coeff_allOnesPoly]
    by_cases hs : s ≤ m * (n - 1)
    · have hmem : m + s ∈ Finset.Icc m (m * n) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [hunif (m + s) hmem, ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot, mul_one]
    · have hgt : m * n < m + s := by omega
      rw [multiDiceSumWeight_eq_zero_of_gt m n w hgt,
        ite_eq_right_iff.mpr fun hle ↦ absurd hle hs, mul_zero]
  have hprod_deg : (∏ k : Fin m, diePoly n (w k)).natDegree = m * (n - 1) := by
    rw [hprod_eq, Polynomial.natDegree_C_mul_of_isUnit hc_ne.isUnit, natDegree_allOnesPoly]
  have hdeg_each : ∀ k : Fin m, (diePoly n (w k)).natDegree = n - 1 := by
    intro k
    refine le_antisymm (natDegree_diePoly_le n (w k)) ?_
    by_contra! hlt
    have hsum_lt :
        ∑ i : Fin m, (diePoly n (w i)).natDegree < ∑ _i : Fin m, (n - 1) :=
      Finset.sum_lt_sum (fun i _ ↦ natDegree_diePoly_le n (w i)) ⟨k, Finset.mem_univ k, hlt⟩
    have hsum_const : ∑ _i : Fin m, (n - 1) = m * (n - 1) := by simp
    have hle_prod := Polynomial.natDegree_prod_le Finset.univ (fun i : Fin m ↦ diePoly n (w i))
    omega
  have hdvd_each : ∀ k : Fin m, Polynomial.X + 1 ∣ diePoly n (w k) := by
    intro k
    have hodd_k : Odd (diePoly n (w k)).natDegree := by
      rwa [hdeg_each k]
    obtain ⟨root_k, hroot_k⟩ := exists_root_of_odd_natDegree hodd_k
    have heval_prod := congr_arg (Polynomial.eval root_k) hprod_eq
    rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ k) hroot_k,
      Polynomial.eval_mul, Polynomial.eval_C] at heval_prod
    have hroot_T : (allOnesPoly (m * (n - 1))).eval root_k = 0 :=
      (mul_eq_zero.mp heval_prod.symm).resolve_left hc_ne
    have hroot_eq : root_k = -1 := eq_neg_one_of_isRoot_allOnesPoly hroot_T
    have his_root : (diePoly n (w k)).IsRoot (-1) := by
      rwa [Polynomial.IsRoot.def, ← hroot_eq]
    have hdvd_sub := Polynomial.dvd_iff_isRoot.mpr his_root
    simpa using hdvd_sub
  let k₀ : Fin m := ⟨0, by omega⟩
  let k₁ : Fin m := ⟨1, by omega⟩
  have hk_ne : k₀ ≠ k₁ := by
    intro heq
    have := congr_arg Fin.val heq
    dsimp [k₀, k₁] at this
    omega
  have hfactor :
      ∏ k : Fin m, diePoly n (w k) =
        (diePoly n (w k₀) * diePoly n (w k₁)) *
          ∏ k ∈ (Finset.univ.erase k₀).erase k₁, diePoly n (w k) := by
    have h1 := Finset.mul_prod_erase Finset.univ (fun k : Fin m ↦ diePoly n (w k))
      (Finset.mem_univ k₀)
    have hk₁_mem : k₁ ∈ Finset.univ.erase k₀ :=
      Finset.mem_erase.mpr ⟨hk_ne.symm, Finset.mem_univ k₁⟩
    have h2 := Finset.mul_prod_erase (Finset.univ.erase k₀) (fun k : Fin m ↦ diePoly n (w k))
      hk₁_mem
    rw [← h1, ← h2, mul_assoc]
  have hdvd_pair : (Polynomial.X + 1) ^ 2 ∣ diePoly n (w k₀) * diePoly n (w k₁) := by
    rw [sq]
    exact mul_dvd_mul (hdvd_each k₀) (hdvd_each k₁)
  have hdvd_prod : (Polynomial.X + 1) ^ 2 ∣ Polynomial.C c * allOnesPoly (m * (n - 1)) := by
    rw [← hprod_eq, hfactor]
    exact dvd_mul_of_dvd_left hdvd_pair _
  obtain ⟨Q, hQ⟩ := hdvd_prod
  have hdvd_T : (Polynomial.X + 1) ^ 2 ∣ allOnesPoly (m * (n - 1)) := by
    refine ⟨Polynomial.C c⁻¹ * Q, ?_⟩
    calc
      allOnesPoly (m * (n - 1)) =
          Polynomial.C c⁻¹ * (Polynomial.C c * allOnesPoly (m * (n - 1))) := by
        rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc_ne, Polynomial.C_1, one_mul]
      _ = Polynomial.C c⁻¹ * ((Polynomial.X + 1) ^ 2 * Q) := by rw [hQ]
      _ = (Polynomial.X + 1) ^ 2 * (Polynomial.C c⁻¹ * Q) := by ring
  exact not_sq_add_one_dvd_allOnesPoly (m * (n - 1)) hdvd_T

/-- For $m \ge 2$ and even $n$, no normalized real side weights $w : \mathrm{Fin}\,m \to
\mathrm{Fin}\,n \to \mathbb{R}$ can yield a uniform sum distribution on $\{m, \dots, mn\}$. -/
lemma not_uniform_multiDiceSumWeight_of_even {m n : ℕ} (hm : 2 ≤ m) (hn : Even n)
    (w : Fin m → Fin n → ℝ) (hw : ∀ k, ∑ i, w k i = 1) :
    ¬ (∀ j ∈ Finset.Icc m (m * n),
      multiDiceSumWeight m n w j = 1 / ((m * (n - 1) + 1 : ℕ) : ℝ)) := by
  have hn_pos : 1 ≤ n := by
    by_contra! hlt
    have hn0 : n = 0 := by omega
    subst hn0
    have hk0 := hw ⟨0, by omega⟩
    simp at hk0
  exact not_uniform_multiDiceSumWeight_of_even_pos hm hn_pos hn w

/-- For $m \ge 2$, even $n$, and any normalized real side weights, the sum-of-squares distance
`multiDiceUniformDist m n w` to the uniform distribution is strictly positive. -/
lemma multiDiceUniformDist_pos_of_even {m n : ℕ} (hm : 2 ≤ m) (hn : Even n)
    (w : Fin m → Fin n → ℝ) (hw : ∀ k, ∑ i, w k i = 1) :
    0 < multiDiceUniformDist m n w := by
  refine lt_of_le_of_ne (multiDiceUniformDist_nonneg m n w) fun h0 ↦ ?_
  exact not_uniform_multiDiceSumWeight_of_even hm hn w hw
    ((multiDiceUniformDist_eq_zero_iff m n w).mp h0.symm)

end EvenObstruction

section OddConstruction

/-- Every monic polynomial in $\mathbb{R}[X]$ of even degree $2L$ factors as a product of $L$
monic quadratic polynomials. -/
lemma exists_prod_quadratic_of_isMonicOfDegree_two_mul {F : ℝ[X]} {L : ℕ}
    (hF : Polynomial.IsMonicOfDegree F (2 * L)) :
    ∃ q : Fin L → ℝ[X], (∀ l, Polynomial.IsMonicOfDegree (q l) 2) ∧ F = ∏ l, q l := by
  induction L generalizing F with
  | zero =>
    rw [mul_zero, Polynomial.isMonicOfDegree_zero_iff] at hF
    refine ⟨fun l ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, ?_⟩
    simp [hF]
  | succ L ih =>
    have hF' : Polynomial.IsMonicOfDegree F (2 * L + 2) :=
      (show 2 * (L + 1) = 2 * L + 2 by omega) ▸ hF
    obtain ⟨f₁, f₂, hf₁, hf₂, hmul⟩ := hF'.eq_isMonicOfDegree_two_mul_isMonicOfDegree
    obtain ⟨q', hq', hf₂_eq⟩ := ih hf₂
    refine ⟨Fin.cons f₁ q', Fin.cases hf₁ hq', ?_⟩
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [← hf₂_eq, ← hmul]

/-- For any $m$ and odd $n$, there exist normalized real side weights
$w : \mathrm{Fin}\,m \to \mathrm{Fin}\,n \to \mathbb{R}$ achieving uniform sum weights on
$\{m, \dots, mn\}$ and $D = 0$. -/
lemma exists_uniform_multiDiceSumWeight_of_odd {m n : ℕ} (hn : Odd n) :
    ∃ w : Fin m → Fin n → ℝ,
      (∀ k, ∑ i, w k i = 1) ∧
      (∀ j ∈ Finset.Icc m (m * n),
        multiDiceSumWeight m n w j = 1 / ((m * (n - 1) + 1 : ℕ) : ℝ)) ∧
      multiDiceUniformDist m n w = 0 := by
  obtain ⟨d, rfl⟩ := hn
  have hT_deg : Polynomial.IsMonicOfDegree (allOnesPoly (m * (2 * d))) (2 * (m * d)) := by
    have hmul_eq : m * (2 * d) = 2 * (m * d) := by ring
    rw [← hmul_eq]
    exact isMonicOfDegree_allOnesPoly (m * (2 * d))
  obtain ⟨q, hq, hT_prod⟩ := exists_prod_quadratic_of_isMonicOfDegree_two_mul hT_deg
  let Q : Fin m → ℝ[X] := fun k ↦ ∏ r : Fin d, q (finProdFinEquiv (k, r))
  have hQ_prod : ∏ k : Fin m, Q k = allOnesPoly (m * (2 * d)) := by
    calc
      ∏ k : Fin m, ∏ r : Fin d, q (finProdFinEquiv (k, r)) =
          ∏ p : Fin m × Fin d, q (finProdFinEquiv p) :=
        (Fintype.prod_prod_type (fun p : Fin m × Fin d ↦ q (finProdFinEquiv p))).symm
      _ = ∏ l : Fin (m * d), q l := finProdFinEquiv.prod_comp q
      _ = allOnesPoly (m * (2 * d)) := hT_prod.symm
  have hQ_deg : ∀ k : Fin m, (Q k).natDegree = 2 * d := by
    intro k
    dsimp [Q]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ ↦ (hq _).monic)]
    simp [fun r ↦ (hq (finProdFinEquiv (k, r))).natDegree_eq, mul_comm]
  have hprod_eval : ∏ k : Fin m, (Q k).eval 1 = ((m * (2 * d) + 1 : ℕ) : ℝ) := by
    rw [← Polynomial.eval_prod, hQ_prod, eval_one_allOnesPoly]
    push_cast
    ring
  have hQ_eval_ne : ∀ k : Fin m, (Q k).eval 1 ≠ 0 := by
    have hprod_ne : ∏ k : Fin m, (Q k).eval 1 ≠ 0 := by
      rw [hprod_eval]
      positivity
    intro k
    exact Finset.prod_ne_zero_iff.mp hprod_ne k (Finset.mem_univ k)
  let w : Fin m → Fin (2 * d + 1) → ℝ := fun k i ↦ (Q k).coeff i.val / (Q k).eval 1
  have hw_sum : ∀ k : Fin m, ∑ i : Fin (2 * d + 1), w k i = 1 := by
    intro k
    have heval_sum : (Q k).eval 1 = ∑ i : Fin (2 * d + 1), (Q k).coeff i.val := by
      rw [Polynomial.eval_eq_sum_range' (n := 2 * d + 1) (by rw [hQ_deg k]; omega),
        Fin.sum_univ_eq_sum_range]
      simp
    dsimp [w]
    rw [← Finset.sum_div, ← heval_sum, div_self (hQ_eval_ne k)]
  have h_diePoly : ∀ k : Fin m,
      diePoly (2 * d + 1) (w k) = Polynomial.C ((Q k).eval 1)⁻¹ * Q k := by
    intro k
    ext s
    rw [coeff_diePoly, Polynomial.coeff_C_mul]
    by_cases hs : s < 2 * d + 1
    · rw [dite_eq_left hs]
      dsimp [w]
      exact div_eq_inv_mul _ _
    · rw [dite_eq_right hs,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hQ_deg k]; omega), mul_zero]
  have h_prod_diePoly :
      ∏ k : Fin m, diePoly (2 * d + 1) (w k) =
        Polynomial.C (1 / ((m * (2 * d) + 1 : ℕ) : ℝ)) * allOnesPoly (m * (2 * d)) := by
    calc
      ∏ k : Fin m, diePoly (2 * d + 1) (w k) =
          ∏ k : Fin m, (Polynomial.C ((Q k).eval 1)⁻¹ * Q k) :=
        Finset.prod_congr rfl fun k _ ↦ h_diePoly k
      _ = (∏ k : Fin m, Polynomial.C ((Q k).eval 1)⁻¹) * (∏ k : Fin m, Q k) :=
        Finset.prod_mul_distrib
      _ = Polynomial.C (∏ k : Fin m, ((Q k).eval 1)⁻¹) * allOnesPoly (m * (2 * d)) := by
        rw [← map_prod Polynomial.C, hQ_prod]
      _ = Polynomial.C ((∏ k : Fin m, (Q k).eval 1)⁻¹) * allOnesPoly (m * (2 * d)) := by
        rw [Finset.prod_inv_distrib]
      _ = Polynomial.C (1 / ((m * (2 * d) + 1 : ℕ) : ℝ)) * allOnesPoly (m * (2 * d)) := by
        rw [hprod_eval, one_div]
  have hunif :
      ∀ j ∈ Finset.Icc m (m * (2 * d + 1)),
        multiDiceSumWeight m (2 * d + 1) w j =
          1 / ((m * ((2 * d + 1) - 1) + 1 : ℕ) : ℝ) := by
    intro j hj
    obtain ⟨hm_le, hj_le⟩ := Finset.mem_Icc.mp hj
    have hsub_le : j - m ≤ m * (2 * d) := by
      have hexp : m * (2 * d + 1) = m + m * (2 * d) := by ring
      omega
    have hnm1 : (2 * d + 1) - 1 = 2 * d := Nat.add_sub_cancel (2 * d) 1
    calc
      multiDiceSumWeight m (2 * d + 1) w j =
          multiDiceSumWeight m (2 * d + 1) w (m + (j - m)) := by
        rw [Nat.add_sub_of_le hm_le]
      _ = (∏ k : Fin m, diePoly (2 * d + 1) (w k)).coeff (j - m) :=
        (coeff_prod_diePoly m (2 * d + 1) w (j - m)).symm
      _ = (Polynomial.C (1 / ((m * (2 * d) + 1 : ℕ) : ℝ)) * allOnesPoly (m * (2 * d))).coeff
            (j - m) := by
        rw [h_prod_diePoly]
      _ = (1 / ((m * (2 * d) + 1 : ℕ) : ℝ)) * (allOnesPoly (m * (2 * d))).coeff (j - m) :=
        Polynomial.coeff_C_mul _
      _ = 1 / ((m * ((2 * d + 1) - 1) + 1 : ℕ) : ℝ) := by
        rw [coeff_allOnesPoly, ite_eq_left_iff.mpr fun hnot ↦ absurd hsub_le hnot, mul_one, hnm1]
  refine ⟨w, hw_sum, hunif, ?_⟩
  rw [multiDiceUniformDist_eq_sum_sq_sub (Nat.le_add_left 1 (2 * d)) hw_sum]
  have hsum_sq :
      ∑ j ∈ Finset.Icc m (m * (2 * d + 1)), (multiDiceSumWeight m (2 * d + 1) w j) ^ 2 =
        1 / ((m * ((2 * d + 1) - 1) + 1 : ℕ) : ℝ) := by
    have hcongr :
        ∑ j ∈ Finset.Icc m (m * (2 * d + 1)), (multiDiceSumWeight m (2 * d + 1) w j) ^ 2 =
          ∑ _j ∈ Finset.Icc m (m * (2 * d + 1)),
            (1 / ((m * ((2 * d + 1) - 1) + 1 : ℕ) : ℝ)) ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hunif j hj]
    have hcard :
        ((Finset.Icc m (m * (2 * d + 1))).card : ℝ) =
          ((m * ((2 * d + 1) - 1) + 1 : ℕ) : ℝ) := by
      rw [Nat.card_Icc]
      have hnm1 : (2 * d + 1) - 1 = 2 * d := Nat.add_sub_cancel (2 * d) 1
      have hcard_nat : m * (2 * d + 1) + 1 - m = m * (2 * d) + 1 := by
        have hexp : m * (2 * d + 1) = m * (2 * d) + m := by ring
        omega
      rw [hcard_nat, hnm1]
    have hN_pos : (0 : ℝ) < ((m * ((2 * d + 1) - 1) + 1 : ℕ) : ℝ) := by positivity
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp [hN_pos.ne']
  rw [hsum_sq, sub_self]

end OddConstruction

section TheoremTwo

/-- For $m \ge 2$ dice each with $n \ge 1$ sides, allowing real (possibly negative) side weights
summing to $1$ on each die, a uniform sum distribution on $\{m, \dots, mn\}$ can be attained if
and only if $n$ is odd. -/
theorem exists_uniform_multiDiceSumWeight_iff_odd {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (∃ w : Fin m → Fin n → ℝ,
      (∀ k, ∑ i, w k i = 1) ∧
      ∀ j ∈ Finset.Icc m (m * n),
        multiDiceSumWeight m n w j = 1 / ((m * (n - 1) + 1 : ℕ) : ℝ)) ↔
      Odd n := by
  refine ⟨fun ⟨w, _, hunif⟩ ↦ ?_, fun hodd ↦ ?_⟩
  · rcases Nat.even_or_odd n with heven | hodd
    · exact absurd hunif (not_uniform_multiDiceSumWeight_of_even_pos hm hn heven w)
    · exact hodd
  · obtain ⟨w, hw, hunif, _⟩ := exists_uniform_multiDiceSumWeight_of_odd (m := m) hodd
    exact ⟨w, hw, hunif⟩

/-- For $m \ge 2$ dice each with $n \ge 1$ sides, normalized real (possibly negative) side weights
achieve zero sum-of-squares distance $D = 0$ from the uniform distribution if and only if $n$ is
odd. -/
theorem exists_multiDiceUniformDist_eq_zero_iff_odd {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (∃ w : Fin m → Fin n → ℝ, (∀ k, ∑ i, w k i = 1) ∧ multiDiceUniformDist m n w = 0) ↔
      Odd n := by
  simp_rw [multiDiceUniformDist_eq_zero_iff]
  exact exists_uniform_multiDiceSumWeight_iff_odd hm hn

end TheoremTwo

end Papers.arxiv_2304_08501
