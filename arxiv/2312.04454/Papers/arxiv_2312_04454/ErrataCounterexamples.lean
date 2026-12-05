module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bedert, "On the zeros of
   reciprocal Littlewood polynomials", arXiv:2312.04454, https://arxiv.org/abs/2312.04454v1, DOI:
   https://doi.org/10.4064/aa231207-20-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2312_04454.BlockDecomp
public import Papers.arxiv_2312_04454.PropTwoParseval
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Compiling Counterexamples for Source Discrepancies

Self-contained counterexamples on canonical polynomial and trigonometric carriers for literal
statements and proof steps in Benjamin Bedert, *"On the zeros of reciprocal Littlewood
polynomials"* (`arXiv:2312.04454v1`), proved under standard Lean axioms.

## Main declarations

- `cor1EndpointPoly` / `counterexample_coroflem1`: for `R = {-1, 1}`, `D = 2`, `ε = (1, 1)`, and
  `Q_N(z) = z^N + ∑_{n=0}^N z^n`, the sparse error `1 + 2 z^N` has `≤ 2` terms and coefficient
  size `≤ 2`, yet at `N = 2` no `2`-aligned subintervals `J_j ⊆ {0, 1, 2}` realize the claimed
  geometric-series decomposition.
- `boundedRootOddPoly` / `counterexample_coroflem1_bounded_roots`: `Q_{4k+1}(z) = z +
  ∑_{j=0}^{2k} (-1)^j z^{2j+1}` has degree `4k + 1`, coefficients in `{-1, 0, 1, 2}`, at most `2`
  roots of `θ ↦ Re(Q_{4k+1}(e^{iθ}))` on `[0, 2π]`, and `4`-periodic bulk coefficients with error
  `z + z^{4k+1}`, yet for every `k ≥ 1` (`D = 4`) clearing `z^4 - 1` fails at `z = i`.
- `prop2CounterexampleEps` / `prop2CounterexampleA` / `prop2CounterexampleS2` /
  `counterexample_prop2_unit_interval` / `counterexample_prop2_eps_zero`: counterexamples to the
  unit-interval `[0, 1]` domain (repaired on `[0, 2π]`) and to omitting `ε_0 = 0`.
- `counterexample_concludelemma_interval`: non-inclusion of `(-γ_1 - c / p, γ_1 + c / p)` in
  `(γ_1 - c / p, γ_1 + c / p)` for `γ_1 = π / 2` and sign reversal of `a` at `-γ_1`.
- `counterexample_concludelemma_n1_reset`: refutation of resetting `n_1(N) := 0` (`main.tex:724`)
  when `2m - p_m D = o(p(N))`, showing the second derivative `(Im C_1)''(π/2)` drops from
  `32 p(N)^2 + 16 p(N)` to `16 p(N)` while `|s_Λ(t)| ≤ 2 c / N → 0` on `(π/2 - c/p, π/2 + c/p)`.
- `counterexample_eq40_im_Bl`: refutation of literal `(40)` (`main.tex:579`,
  `|(B_l θ).im| ≥ |(B_0 θ).im| + κ`) for `D = 4`, `ε = (0, 1, 0, -1)`, `rTop = 0`, and
  `K_l = K_0 = {1}`, where `B_l = conj B_0 ≠ -B_0` gives `|(B_l θ).im| = |(B_0 θ).im|` identically
  while `‖B_l (1 / 8)‖ ≥ |(B_0 (1 / 8)).im| + 1`.

## Source correspondence

- `main.tex:170-177, 208-216`: Lemma 1 (`structurelem`) and literal Corollary 1 (`coroflem1`).
- `main.tex:541-560, 568-579`: literal Proposition 2 (`prop2`) on `[0, 1]`, index-`0` antisymmetry,
  and boundary inequality `(40)` (`main.tex:579`).
- `main.tex:705-735`: Lemma 7 (`concludelemma`), `(-γ_r - c/p, γ_r + c/p)` (`main.tex:719`), and
  resetting `n_1(N) := 0` (`main.tex:724`).
-/

namespace Papers.arxiv_2312_04454

open scoped BigOperators
open Polynomial Complex Real Set Finset

private lemma coeff_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical induction s using Finset.induction_on <;> simp [*]

private lemma eval_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical induction s using Finset.induction_on <;> simp [*]

private lemma two_cos_mul_alternating_odd_cos_sum (M : ℕ) (θ : ℝ) :
    2 * Real.cos θ * ∑ j ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ j * Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ) =
      1 - (-1 : ℝ) ^ (M + 1) * Real.cos (((2 * (M + 1) : ℕ) : ℝ) * θ) := by
  induction M with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_zero, one_mul,
      Nat.cast_one, pow_one, neg_mul, sub_neg_eq_add]
    rw [show ((2 : ℕ) : ℝ) * θ = θ + θ by push_cast; ring, Real.cos_add]
    linarith [Real.sin_sq_add_cos_sq θ]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp := Real.cos_add ((((2 * (m + 1) + 1 : ℕ) : ℝ) * θ)) θ
    have hm := Real.cos_sub ((((2 * (m + 1) + 1 : ℕ) : ℝ) * θ)) θ
    rw [show (((2 * (m + 1) + 1 : ℕ) : ℝ) * θ) + θ =
      (((2 * (m + 1 + 1) : ℕ) : ℝ) * θ) by push_cast; ring] at hp
    rw [show (((2 * (m + 1) + 1 : ℕ) : ℝ) * θ) - θ =
      (((2 * (m + 1) : ℕ) : ℝ) * θ) by push_cast; ring] at hm
    have hprod : 2 * Real.cos θ * Real.cos ((((2 * (m + 1) + 1 : ℕ) : ℝ) * θ)) =
        Real.cos ((((2 * (m + 1 + 1) : ℕ) : ℝ) * θ)) +
          Real.cos ((((2 * (m + 1) : ℕ) : ℝ) * θ)) := by linarith
    rw [show 2 * Real.cos θ *
        ((-1 : ℝ) ^ (m + 1) * Real.cos ((((2 * (m + 1) + 1 : ℕ) : ℝ) * θ))) =
      (-1 : ℝ) ^ (m + 1) * (2 * Real.cos θ *
        Real.cos ((((2 * (m + 1) + 1 : ℕ) : ℝ) * θ))) by ring, hprod, pow_succ (-1 : ℝ) (m + 1)]
    ring

public section

/-- Odd-supported `ℤ/4ℤ`-antisymmetric sequence `ε = (0, 1, 0, -1)` valued in `{-1, 0, 1}`. -/
def prop2CounterexampleEps (m : ℕ) : ℤ :=
  if m % 4 = 1 then 1 else if m % 4 = 3 then -1 else 0

theorem prop2CounterexampleEps_def (m : ℕ) :
    prop2CounterexampleEps m = if m % 4 = 1 then 1 else if m % 4 = 3 then -1 else 0 := by rfl

@[simp]
theorem prop2CounterexampleEps_apply (m : ℕ) :
    prop2CounterexampleEps m = if m % 4 = 1 then 1 else if m % 4 = 3 then -1 else 0 := by rfl

/-- Polynomial family `Q_N(z) = z^N + ∑_{n=0}^N z^n` of degree `N`, differing from the all-ones
bulk sum on `(0, N)` by the two-term endpoint polynomial `1 + 2 z^N`. -/
noncomputable def cor1EndpointPoly (N : ℕ) : ℂ[X] :=
  X ^ N + ∑ n ∈ Finset.range (N + 1), (X : ℂ[X]) ^ n

theorem cor1EndpointPoly_def (N : ℕ) :
    cor1EndpointPoly N = X ^ N + ∑ n ∈ Finset.range (N + 1), (X : ℂ[X]) ^ n := by rfl

@[simp]
theorem coeff_cor1EndpointPoly (N k : ℕ) :
    (cor1EndpointPoly N).coeff k = if k = N then 2 else if k < N then 1 else 0 := by
  rw [cor1EndpointPoly_def, coeff_add, coeff_X_pow, coeff_sum]; simp only [coeff_X_pow]
  by_cases hkN : k = N
  · subst hkN; simp only [↓reduceIte]
    rw [Finset.sum_eq_single k (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦
      False.elim (hb h.symm)) (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega))))]
    norm_num
  · simp only [hkN, ↓reduceIte, zero_add]; split_ifs with hlt
    · rw [Finset.sum_eq_single k (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦
        False.elim (hb h.symm)) (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega))))]
      simp
    · refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hlt ?_)
      rw [Finset.mem_range] at hb; omega

/-- Counterexample showing that periodic-plus-sparse decomposition with `R = {-1, 1}`, `D = 2`,
and `ε = (1, 1)` does not imply a decomposition over `2`-aligned subintervals of `{0, ..., N}`:
for every `N ≥ 1`, `cor1EndpointPoly N` differs from `∑_{n ∈ (0, N)} z^n` by `1 + 2 z^N` (`≤ 2`
terms, coefficient size `≤ 2`), yet at `N = 2` (`Q_2(z) = 1 + z + 2 z^2`) no `L'`, `2`-aligned
intervals `J_j ⊆ {0, 1, 2}`, and integer sequences `δ^{(j)}` satisfy
`(z^2 - 1) Q_2(z) = (1 + z)(z^3 - 1) + (z^2 - 1) ∑_j ∑_{m ∈ J_j} δ^{(j)}(m mod 2) z^m`. -/
theorem counterexample_coroflem1 :
    (∀ N ≥ 1, ∃ E : ℂ[X],
      cor1EndpointPoly N = (∑ n ∈ Finset.Ioo 0 N, (X : ℂ[X]) ^ n) + E ∧
        E.support.card ≤ 2 ∧ ∀ k, ‖E.coeff k‖ ≤ 2) ∧
      ¬ ∃ (L' : ℕ) (a len : Fin L' → ℕ) (δ : Fin L' → ℕ → ℤ),
          L' ≤ 2 ∧
          (∀ j, 2 ∣ a j ∧ 2 ∣ len j ∧ Finset.Ico (a j) (a j + len j) ⊆ Finset.Icc 0 2) ∧
          ((X : ℂ[X]) ^ 2 - 1) * cor1EndpointPoly 2 =
            (1 + X) * (X ^ 3 - 1) + ((X : ℂ[X]) ^ 2 - 1) *
              ∑ j : Fin L', ∑ m ∈ Finset.Ico (a j) (a j + len j),
                C (δ j (m % 2) : ℂ) * X ^ m := by
  refine ⟨?_, ?_⟩
  · intro N hN; refine ⟨1 + 2 * (X : ℂ[X]) ^ N, ?_, ?_, ?_⟩
    · have hr : Finset.range (N + 1) = insert 0 (insert N (Finset.Ioo 0 N)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
      rw [cor1EndpointPoly_def, hr, Finset.sum_insert (by simp [show (0 : ℕ) ≠ N by omega]),
        Finset.sum_insert (by simp)]; ring
    · have hsub : (1 + 2 * (X : ℂ[X]) ^ N).support ⊆ ({0, N} : Finset ℕ) := by
        intro k hk
        rw [mem_support_iff, coeff_add, coeff_one,
          show (2 * (X : ℂ[X]) ^ N).coeff k = if k = N then 2 else 0 by simp] at hk
        by_cases hk0 : k = 0
        · simp [hk0]
        · by_cases hkN : k = N
          · simp [hkN]
          · exact False.elim (hk (by simp [hk0, hkN]))
      exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le 0 {N})
    · intro k
      rw [coeff_add, coeff_one,
        show (2 * (X : ℂ[X]) ^ N).coeff k = if k = N then 2 else 0 by simp]
      by_cases hk0 : k = 0
      · subst hk0; simp [show (0 : ℕ) ≠ N by omega]
      · simp only [hk0, ↓reduceIte, zero_add]; split_ifs <;> norm_num
  · rintro ⟨L', a, len, δ, _, hJ, heq⟩
    set S : ℂ[X] := ∑ j : Fin L', ∑ m ∈ Finset.Ico (a j) (a j + len j),
      C (δ j (m % 2) : ℂ) * X ^ m
    have hS_coeff : ∀ k ≥ 2, S.coeff k = 0 := by
      intro k hk; rw [coeff_sum]; apply Finset.sum_eq_zero; intro j _
      rw [coeff_sum]; apply Finset.sum_eq_zero; intro m hm
      rcases hJ j with ⟨⟨qa, hqa⟩, ⟨ql, hql⟩, hsub⟩; rw [Finset.mem_Ico] at hm
      have htop : a j + len j - 1 ≤ 2 :=
        (Finset.mem_Icc.mp (hsub (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))).2
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero]
    have hc4 := congrArg (fun p : ℂ[X] ↦ p.coeff 4) heq
    have hlhs : (((X : ℂ[X]) ^ 2 - 1) * cor1EndpointPoly 2).coeff 4 = 2 := by
      rw [show ((X : ℂ[X]) ^ 2 - 1) * cor1EndpointPoly 2 =
        cor1EndpointPoly 2 * X ^ 2 - cor1EndpointPoly 2 by ring,
        coeff_sub, coeff_mul_X_pow, coeff_cor1EndpointPoly, coeff_cor1EndpointPoly]; norm_num
    have hrhs1 : (((1 : ℂ[X]) + X) * (X ^ 3 - 1)).coeff 4 = 1 := by
      rw [show ((1 : ℂ[X]) + X) * (X ^ 3 - 1) = X ^ 4 + X ^ 3 - X - 1 by ring,
        coeff_sub, coeff_sub, coeff_add, coeff_X_pow, coeff_X_pow, coeff_X, coeff_one]; norm_num
    have hrhs2 : (((X : ℂ[X]) ^ 2 - 1) * S).coeff 4 = 0 := by
      rw [show ((X : ℂ[X]) ^ 2 - 1) * S = S * X ^ 2 - S by ring,
        coeff_sub, coeff_mul_X_pow, hS_coeff 2 (by omega), hS_coeff 4 (by omega), sub_zero]
    rw [hlhs, coeff_add, hrhs1, hrhs2, add_zero] at hc4; norm_num at hc4

/-- Odd-frequency bounded-root polynomial `Q_{4k+1}(z) = z + ∑_{j=0}^{2k} (-1)^j z^{2j+1}` of
degree `4k + 1` with coefficients in `{-1, 0, 1, 2}`. -/
noncomputable def boundedRootOddPoly (k : ℕ) : ℂ[X] :=
  X + ∑ j ∈ Finset.range (2 * k + 1), C ((-1 : ℂ) ^ j) * X ^ (2 * j + 1)

theorem boundedRootOddPoly_def (k : ℕ) :
    boundedRootOddPoly k =
      X + ∑ j ∈ Finset.range (2 * k + 1), C ((-1 : ℂ) ^ j) * X ^ (2 * j + 1) := by rfl

@[simp]
theorem coeff_boundedRootOddPoly (k n : ℕ) :
    (boundedRootOddPoly k).coeff n =
      if n = 1 then 2
      else if Odd n ∧ n ≤ 4 * k + 1 then (-1 : ℂ) ^ ((n - 1) / 2) else 0 := by
  rw [boundedRootOddPoly_def, coeff_add, coeff_X, coeff_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hn1 : n = 1
  · subst hn1; simp only [↓reduceIte]
    rw [Finset.sum_eq_single 0 (fun j _ _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega)
      (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega))))]; norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hn1 h.symm), zero_add]
    simp only [hn1, ↓reduceIte]; split_ifs with hodd
    · rcases hodd with ⟨⟨m, rfl⟩, hle⟩
      rw [Finset.sum_eq_single m (fun j _ _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega)
        (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega))))]; simp
    · refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim (hodd ?_)
      rw [Finset.mem_range] at hj; exact ⟨⟨j, heq⟩, by omega⟩

/-- Counterexample on bounded-root polynomials over `R = {-1, 0, 1, 2}`: for every `k ≥ 1`,
`boundedRootOddPoly k` has degree `4k + 1`, integer coefficients in `{-1, 0, 1, 2}`, at most `2`
roots of `θ ↦ Re(Q_{4k+1}(e^{iθ}))` on `[0, 2π]`, and `4`-periodic bulk coefficients with sparse
error `z + z^{4k+1}`, yet for `D = 4` no polynomial `S ∈ ℂ[X]` satisfies
`(z^4 - 1) Q_{4k+1}(z) = (∑_{m < 4} ε_m z^m)(z^{4k+2} - 1) + (z^4 - 1) S(z)`. -/
theorem counterexample_coroflem1_bounded_roots (k : ℕ) (hk : 1 ≤ k) :
    (boundedRootOddPoly k).natDegree = 4 * k + 1 ∧
      (∀ n, ∃ r ∈ ({-1, 0, 1, 2} : Finset ℤ), (boundedRootOddPoly k).coeff n = (r : ℂ)) ∧
      trigZeroCount
          (fun θ ↦ ((boundedRootOddPoly k).eval (Complex.exp ((θ : ℂ) * Complex.I))).re) ≤ 2 ∧
      (boundedRootOddPoly k =
          (∑ n ∈ Finset.Ioo 0 (4 * k + 1), C (prop2CounterexampleEps (n % 4) : ℂ) * X ^ n) +
            (X + X ^ (4 * k + 1))) ∧
      ¬ ∃ S : ℂ[X],
        ((X : ℂ[X]) ^ 4 - 1) * boundedRootOddPoly k =
          (∑ m ∈ Finset.range 4, C (prop2CounterexampleEps m : ℂ) * X ^ m) *
            (X ^ (4 * k + 2) - 1) + ((X : ℂ[X]) ^ 4 - 1) * S := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_)
      (le_natDegree_of_ne_zero ?_)
    · rw [coeff_boundedRootOddPoly]; simp [show n ≠ 1 by omega, show ¬n ≤ 4 * k + 1 by omega]
    · rw [coeff_boundedRootOddPoly, ite_eq_right_iff.mpr (by omega),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨⟨2 * k, by ring⟩, le_rfl⟩)]
      rw [show (4 * k + 1 - 1) / 2 = 2 * k by omega, pow_mul, neg_one_sq, one_pow]
      exact one_ne_zero
  · intro n; rw [coeff_boundedRootOddPoly]; split_ifs with hn1 hodd
    · exact ⟨2, by simp, by norm_num⟩
    · rcases Nat.even_or_odd ((n - 1) / 2) with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨1, by simp, by rw [hm, show m + m = 2 * m by ring, pow_mul, neg_one_sq]; norm_num⟩
      · exact ⟨-1, by simp, by rw [hm, pow_add, pow_mul, neg_one_sq]; norm_num⟩
    · exact ⟨0, by simp, by norm_num⟩
  · rw [trigZeroCount_apply]
    have hsub : {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
        ((boundedRootOddPoly k).eval (Complex.exp ((θ : ℂ) * Complex.I))).re = 0} ⊆
        ({Real.pi / 2, 3 * Real.pi / 2} : Set ℝ) := by
      intro θ ⟨⟨hθ0, hθ2pi⟩, hre0⟩
      have hre_eq : ((boundedRootOddPoly k).eval (Complex.exp ((θ : ℂ) * Complex.I))).re =
          Real.cos θ + ∑ j ∈ Finset.range (2 * k + 1),
            (-1 : ℝ) ^ j * Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ) := by
        rw [boundedRootOddPoly_def, eval_add, eval_X, eval_sum, Complex.add_re, Complex.re_sum]
        congr 1
        · simpa [mul_comm] using Complex.exp_ofReal_mul_I_re θ
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [eval_mul, eval_C, eval_pow, eval_X]; rw [← Complex.exp_nat_mul]
          rw [show ((2 * j + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
              ((((2 * j + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            show ((-1 : ℂ) ^ j) = (((-1 : ℝ) ^ j : ℝ) : ℂ) by push_cast; rfl,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          congr 1; simpa [mul_comm] using Complex.exp_ofReal_mul_I_re (((2 * j + 1 : ℕ) : ℝ) * θ)
      have hmul0 : 2 * Real.cos θ * (Real.cos θ + ∑ j ∈ Finset.range (2 * k + 1),
          (-1 : ℝ) ^ j * Real.cos (((2 * j + 1 : ℕ) : ℝ) * θ)) = 0 := by rw [← hre_eq, hre0]; ring
      rw [mul_add, two_cos_mul_alternating_odd_cos_sum (2 * k) θ,
        show (-1 : ℝ) ^ (2 * k + 1) = -1 by rw [pow_add, pow_mul, neg_one_sq]; norm_num] at hmul0
      have hcos_ge := Real.neg_one_le_cos (((2 * (2 * k + 1) : ℕ) : ℝ) * θ)
      have hcos0 : Real.cos θ = 0 := by nlinarith [sq_nonneg (Real.cos θ)]
      rcases Real.cos_eq_zero_iff.mp hcos0 with ⟨m, hm⟩
      have hm_cases : m = 0 ∨ m = 1 := by
        have hpi : 0 < Real.pi := Real.pi_pos
        have hz1 : -1 < 2 * m + 1 := by exact_mod_cast (show (-1 : ℝ) < 2 * m + 1 by nlinarith)
        have hz2 : 2 * m + 1 ≤ 4 := by exact_mod_cast (show (2 : ℝ) * m + 1 ≤ 4 by nlinarith)
        omega
      rcases hm_cases with rfl | rfl
      · left; simp only [Int.cast_zero, mul_zero, zero_add, one_mul] at hm; exact hm
      · right; rw [Set.mem_singleton_iff]; simp only [Int.cast_one, mul_one] at hm; linarith
    calc
      {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
          ((boundedRootOddPoly k).eval (Complex.exp ((θ : ℂ) * Complex.I))).re = 0}.encard
          ≤ ({Real.pi / 2, 3 * Real.pi / 2} : Set ℝ).encard := encard_mono hsub
      _ ≤ ({Real.pi / 2} : Set ℝ).encard + ({3 * Real.pi / 2} : Set ℝ).encard := by
          rw [Set.insert_eq]; exact encard_union_le _ _
      _ = 2 := by norm_num
  · have hpart : ∑ n ∈ Finset.Ioo 0 (4 * k + 1),
        C (prop2CounterexampleEps (n % 4) : ℂ) * (X : ℂ[X]) ^ n =
        ∑ j ∈ Finset.range (2 * k), C ((-1 : ℂ) ^ j) * X ^ (2 * j + 1) := by
      ext n; rw [coeff_sum, coeff_sum]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hmem : n ∈ Finset.Ioo 0 (4 * k + 1)
      · rw [Finset.sum_eq_single n (fun b _ hbn ↦ ite_eq_right_iff.mpr fun h ↦
          False.elim (hbn h.symm)) (fun hnot ↦ False.elim (hnot hmem))]
        simp only [↓reduceIte]; rw [Finset.mem_Ioo] at hmem
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have he0 : prop2CounterexampleEps ((m + m) % 4) = 0 := by
            rw [prop2CounterexampleEps_apply]; omega
          rw [he0, Int.cast_zero, eq_comm]
          exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr (by omega)
        · rw [Finset.sum_eq_single m (fun j _ _ ↦ ite_eq_right_iff.mpr (by omega))
            (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega))))]
          simp only [↓reduceIte]; rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · have he1 : prop2CounterexampleEps ((2 * (r + r) + 1) % 4) = 1 := by
              rw [prop2CounterexampleEps_apply]; omega
            rw [he1, show r + r = 2 * r by ring, pow_mul, neg_one_sq, one_pow]; norm_num
          · have he3 : prop2CounterexampleEps ((2 * (2 * r + 1) + 1) % 4) = -1 := by
              rw [prop2CounterexampleEps_apply]; omega
            rw [he3, pow_add, pow_mul, neg_one_sq]; norm_num
      · rw [Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun (h : n = x) ↦
            False.elim (hmem (h.symm ▸ hx)),
          Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun (h : n = 2 * x + 1) ↦
            False.elim (hmem ?_)]
        rw [Finset.mem_range] at hx; exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    rw [boundedRootOddPoly_def, Finset.sum_range_succ, hpart, pow_mul, neg_one_sq, one_pow,
      show 2 * (2 * k) + 1 = 4 * k + 1 by ring, C_1, one_mul]; ring
  · rintro ⟨S, heq⟩
    have heval := congrArg (fun p : ℂ[X] ↦ p.eval Complex.I) heq
    have hI_top : Complex.I ^ (4 * k + 2) - 1 = -2 := by
      rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul, Complex.I_sq]; norm_num
    have hsum_eps : (∑ m ∈ Finset.range 4,
        C (prop2CounterexampleEps m : ℂ) * (X : ℂ[X]) ^ m).eval Complex.I = 2 * Complex.I := by
      rw [eval_sum, show Finset.range 4 = {0, 1, 2, 3} by decide]
      simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3} : Finset ℕ)),
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
        eval_mul, eval_C, eval_pow, eval_X, prop2CounterexampleEps_apply]
      rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]; norm_num; ring
    have hlhs : (((X : ℂ[X]) ^ 4 - 1) * boundedRootOddPoly k).eval Complex.I = 0 := by simp
    have hrhs2 : (((X : ℂ[X]) ^ 4 - 1) * S).eval Complex.I = 0 := by simp
    rw [hlhs, eval_add, eval_mul, hsum_eps, eval_sub, eval_pow, eval_X, eval_one, hI_top,
      hrhs2, add_zero] at heval
    have him := congrArg Complex.im heval; simp [Complex.mul_im] at him

/-- Sine polynomial `a(t) = 2 ∑_{m=0}^{4/2} ε_m sin(m t)` associated to `prop2CounterexampleEps`,
which simplifies to `2 sin t`. -/
noncomputable def prop2CounterexampleA (t : ℝ) : ℝ :=
  2 * ∑ m ∈ Finset.range (4 / 2 + 1), (prop2CounterexampleEps m : ℝ) * Real.sin ((m : ℝ) * t)

theorem prop2CounterexampleA_def :
    prop2CounterexampleA = fun t ↦
      2 * ∑ m ∈ Finset.range (4 / 2 + 1),
        (prop2CounterexampleEps m : ℝ) * Real.sin ((m : ℝ) * t) := by rfl

@[simp]
theorem prop2CounterexampleA_apply (t : ℝ) :
    prop2CounterexampleA t = 2 * Real.sin t := by
  rw [congrFun prop2CounterexampleA_def t, show Finset.range (4 / 2 + 1) = {0, 1, 2} by decide]
  simp [prop2CounterexampleEps_apply]

/-- Shifted-difference sine polynomial `s_2(t) = ∑_{m ∈ {9}} δ_m (sin(m t) - sin((m - 3·4) t))`
for `D = 4`, `Λ_2 = {9}`, and `p_9 = 3`, where `δ_m = -2 ε_{m mod 4}`. -/
noncomputable def prop2CounterexampleS2 (t : ℝ) : ℝ :=
  ∑ m ∈ ({9} : Finset ℕ), ((-2 * prop2CounterexampleEps (m % 4) : ℤ) : ℝ) *
    (Real.sin ((m : ℝ) * t) - Real.sin ((((m : ℤ) - (3 : ℤ) * 4 : ℤ) : ℝ) * t))

theorem prop2CounterexampleS2_def :
    prop2CounterexampleS2 = fun t ↦ ∑ m ∈ ({9} : Finset ℕ),
      ((-2 * prop2CounterexampleEps (m % 4) : ℤ) : ℝ) *
        (Real.sin ((m : ℝ) * t) - Real.sin ((((m : ℤ) - (3 : ℤ) * 4 : ℤ) : ℝ) * t)) := by rfl

@[simp]
theorem prop2CounterexampleS2_apply (t : ℝ) :
    prop2CounterexampleS2 t = -2 * (Real.sin (9 * t) + Real.sin (3 * t)) := by
  rw [congrFun prop2CounterexampleS2_def t]; simp only [Finset.sum_singleton]
  have heps : prop2CounterexampleEps (9 % 4) = 1 := by decide
  rw [heps]; push_cast; rw [show (-3 : ℝ) * t = -(3 * t) by ring, Real.sin_neg]; ring

private lemma prop2Counterexample_le_on_unit {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |prop2CounterexampleA t + 0| ≤ |prop2CounterexampleA t - prop2CounterexampleS2 t| := by
  rcases ht with ⟨ht0, ht1⟩
  rw [prop2CounterexampleA_apply, prop2CounterexampleS2_apply, add_zero]
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hsin_t : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
  have hsin_3t : 0 ≤ Real.sin (3 * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs1 := Real.sin_add (6 * t) (3 * t)
  have hs2 := Real.sin_sub (6 * t) (3 * t)
  rw [show 6 * t + 3 * t = 9 * t by ring] at hs1; rw [show 6 * t - 3 * t = 3 * t by ring] at hs2
  have hsum : Real.sin (9 * t) + Real.sin (3 * t) =
      2 * Real.sin (6 * t) * Real.cos (3 * t) := by linarith
  have hs6 : Real.sin (6 * t) = 2 * Real.sin (3 * t) * Real.cos (3 * t) := by
    rw [show 6 * t = 3 * t + 3 * t by ring, Real.sin_add]; ring
  have hexpr : 2 * Real.sin t - -2 * (Real.sin (9 * t) + Real.sin (3 * t)) =
      2 * Real.sin t + 8 * Real.sin (3 * t) * Real.cos (3 * t) ^ 2 := by rw [hsum, hs6]; ring
  have hboost : 0 ≤ 8 * Real.sin (3 * t) * Real.cos (3 * t) ^ 2 := by positivity
  rw [hexpr, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- Counterexample showing that for `D = 4`, the odd-supported `ℤ/4ℤ`-antisymmetric sequence
`ε = (0, 1, 0, -1)` (`a(t) = 2 sin t`), `Λ_1 = ∅` (`s_1 = 0`), and `Λ_2 = {9}` with `p_9 = 3`
(`|9| ≥ |9 - 3 · 4|`, `s_2 ≢ 0`), every `t ∈ [0, 1]` satisfies
`|a(t) + 0| ≤ |a(t) - s_2(t)|`, so no `κ > 0` and `γ ∈ [0, 1]` can satisfy
`|a(γ) + 0| ≥ |a(γ) - s_2(γ)| + κ`, whereas on `[0, 2π]` the strict gap `√3 > 0` is attained at
`γ = 5π / 9`. -/
theorem counterexample_prop2_unit_interval :
    Even 4 ∧
      (∀ m < 4, prop2CounterexampleEps m ∈ ({-1, 0, 1} : Finset ℤ)) ∧
      (∃ m < 4, prop2CounterexampleEps m ≠ 0) ∧
      (∀ m < 4, prop2CounterexampleEps m = -prop2CounterexampleEps ((4 - m) % 4)) ∧
      (∀ m ∈ ({9} : Finset ℕ), 0 < m ∧ 0 < 3 ∧ |(m : ℤ)| ≥ |(m : ℤ) - (3 : ℤ) * 4|) ∧
      (∃ t : ℝ, prop2CounterexampleS2 t ≠ 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        |prop2CounterexampleA t + 0| ≤ |prop2CounterexampleA t - prop2CounterexampleS2 t|) ∧
      (¬ ∃ κ > (0 : ℝ), ∃ γ ∈ Set.Icc (0 : ℝ) 1,
        |prop2CounterexampleA γ + 0| ≥ |prop2CounterexampleA γ - prop2CounterexampleS2 γ| + κ) ∧
      ∃ κ > (0 : ℝ), ∃ γ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        |prop2CounterexampleA γ + 0| ≥
          |prop2CounterexampleA γ - prop2CounterexampleS2 γ| + κ := by
  refine ⟨⟨2, rfl⟩, ?_, ⟨1, by omega, by decide⟩, ?_, ?_, ?_,
    fun _ ht ↦ prop2Counterexample_le_on_unit ht, ?_, ?_⟩
  · intro m hm; interval_cases m <;> decide
  · intro m hm; interval_cases m <;> decide
  · intro m hm; rw [Finset.mem_singleton] at hm; subst hm; norm_num
  · refine ⟨Real.pi / 18, ?_⟩
    rw [prop2CounterexampleS2_apply, show 9 * (Real.pi / 18) = Real.pi / 2 by ring,
      show 3 * (Real.pi / 18) = Real.pi / 6 by ring, Real.sin_pi_div_two, Real.sin_pi_div_six]
    norm_num
  · rintro ⟨κ, hκ, γ, hγ, hineq⟩; linarith [prop2Counterexample_le_on_unit hγ]
  · refine ⟨Real.sqrt 3, by positivity, 5 * Real.pi / 9, ?_, ?_⟩
    · have hpi : 0 < Real.pi := Real.pi_pos; exact ⟨by linarith, by linarith⟩
    · rw [prop2CounterexampleA_apply, prop2CounterexampleS2_apply, add_zero]
      have h9 : Real.sin (9 * (5 * Real.pi / 9)) = 0 := by
        rw [show 9 * (5 * Real.pi / 9) = ((5 : ℤ) : ℝ) * Real.pi by norm_num; ring]
        exact Real.sin_int_mul_pi 5
      have h3 : Real.sin (3 * (5 * Real.pi / 9)) = -Real.sqrt 3 / 2 := by
        rw [show 3 * (5 * Real.pi / 9) = 2 * Real.pi - Real.pi / 3 by ring,
          Real.sin_two_pi_sub, Real.sin_pi_div_three]; ring
      have hsin_ge : Real.sqrt 3 / 2 ≤ Real.sin (5 * Real.pi / 9) := by
        rw [show 5 * Real.pi / 9 = Real.pi - 4 * Real.pi / 9 by ring, Real.sin_pi_sub,
          ← Real.sin_pi_div_three]
        have hpi : 0 < Real.pi := Real.pi_pos
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hsqrt3 : 0 < Real.sqrt 3 := by positivity
      rw [h9, h3, show 2 * Real.sin (5 * Real.pi / 9) - -2 * (0 + -Real.sqrt 3 / 2) =
        2 * Real.sin (5 * Real.pi / 9) - Real.sqrt 3 by ring,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- Counterexample showing that if `ε_m = -ε_{D-m}` is imposed only for `1 ≤ m < D` without
requiring `ε_0 = 0`, then `D = 4`, `ε = (1, 0, 0, 0)`, `Λ_1 = ∅`, and `Λ_2 = {4}` with `p_4 = 1`
gives `a(t) = 0` and `s_2(t) = -2 sin(4 t) ≢ 0`, so `|a(t) + s_1(t)| ≤ |a(t) - s_2(t)|` for every
`t ∈ ℝ` (even on `[0, 2π]`). -/
theorem counterexample_prop2_eps_zero :
    let ε : ℕ → ℤ := fun m ↦ if m % 4 = 0 then 1 else 0
    let a : ℝ → ℝ := fun t ↦
      2 * ∑ m ∈ Finset.range (4 / 2 + 1), (ε m : ℝ) * Real.sin ((m : ℝ) * t)
    let s₂ : ℝ → ℝ := fun t ↦ ∑ m ∈ ({4} : Finset ℕ), ((-2 * ε (m % 4) : ℤ) : ℝ) *
      (Real.sin ((m : ℝ) * t) - Real.sin ((((m : ℤ) - (1 : ℤ) * 4 : ℤ) : ℝ) * t))
    Even 4 ∧ (∀ m < 4, ε m ∈ ({-1, 0, 1} : Finset ℤ)) ∧ (∃ m < 4, ε m ≠ 0) ∧
      (∀ m, 1 ≤ m → m < 4 → ε m = -ε (4 - m)) ∧
      (∀ m ∈ ({4} : Finset ℕ), 0 < m ∧ 0 < 1 ∧ |(m : ℤ)| ≥ |(m : ℤ) - (1 : ℤ) * 4|) ∧
      (∃ t : ℝ, s₂ t ≠ 0) ∧ ∀ t : ℝ, |a t + 0| ≤ |a t - s₂ t| := by
  intro ε a s₂; refine ⟨⟨2, rfl⟩, ?_, ⟨0, by omega, by decide⟩, ?_, ?_, ?_, ?_⟩
  · intro m hm; interval_cases m <;> decide
  · intro m hm1 hm4; interval_cases m <;> decide
  · intro m hm; rw [Finset.mem_singleton] at hm; subst hm; norm_num
  · refine ⟨Real.pi / 8, ?_⟩; simp only [s₂, ε, Finset.sum_singleton]
    have h1 : (((4 : ℕ) : ℝ) * (Real.pi / 8)) = Real.pi / 2 := by norm_num; ring
    have h2 : ((((4 : ℕ) : ℤ) - (1 : ℤ) * 4 : ℤ) : ℝ) * (Real.pi / 8) = 0 := by norm_num
    rw [h1, h2, Real.sin_pi_div_two, Real.sin_zero]; norm_num
  · intro t
    have ha0 : a t = 0 := by
      simp only [a, ε, show Finset.range (4 / 2 + 1) = {0, 1, 2} by decide]; simp
    rw [ha0, add_zero, zero_sub, abs_zero, abs_neg]; exact abs_nonneg _

/-- Counterexample showing that for `D = 4` and `r = 1` (`γ_1 = 2π / 4 = π / 2`), and for every
`c > 0` and `p ≥ 1`, the interval `(-γ_1 - c / p, γ_1 + c / p)` is not a subset of
`(γ_1 - c / p, γ_1 + c / p)`; moreover, `-γ_1 ∈ (-γ_1 - c / p, γ_1 + c / p)` satisfies
`prop2CounterexampleA (-γ_1) = -2 < 0 < 2 = prop2CounterexampleA γ_1`, and at any point where
`aVal + s₁ ≤ 0` and `aVal - s₂ ≤ 0`, `s₁ + s₂ ≥ κ` implies `|aVal + s₁| + κ ≤ |aVal - s₂|`. -/
theorem counterexample_concludelemma_interval (c : ℝ) (hc : 0 < c) (p : ℕ) (hp : 1 ≤ p) :
    let γ₁ : ℝ := 2 * Real.pi * 1 / 4
    ¬ (Set.Ioo (-γ₁ - c / (p : ℝ)) (γ₁ + c / (p : ℝ)) ⊆
        Set.Ioo (γ₁ - c / (p : ℝ)) (γ₁ + c / (p : ℝ))) ∧
      -γ₁ ∈ Set.Ioo (-γ₁ - c / (p : ℝ)) (γ₁ + c / (p : ℝ)) ∧
      prop2CounterexampleA γ₁ = 2 ∧ prop2CounterexampleA (-γ₁) = -2 ∧
      ∀ (aVal s₁ s₂ κ : ℝ), aVal + s₁ ≤ 0 → aVal - s₂ ≤ 0 → s₁ + s₂ ≥ κ →
        |aVal + s₁| + κ ≤ |aVal - s₂| := by
  intro γ₁
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hcp : 0 < c / (p : ℝ) := div_pos hc hp_pos
  have hγ_eq : γ₁ = Real.pi / 2 := by dsimp [γ₁]; ring
  have hγ_pos : 0 < γ₁ := by rw [hγ_eq]; linarith [Real.pi_pos]
  refine ⟨?_, ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · intro hsub
    have hmem : -(c / (p : ℝ)) ∈ Set.Ioo (-γ₁ - c / (p : ℝ)) (γ₁ + c / (p : ℝ)) :=
      ⟨by linarith, by linarith⟩
    linarith [(hsub hmem).1]
  · rw [prop2CounterexampleA_apply, hγ_eq, Real.sin_pi_div_two]; ring
  · rw [prop2CounterexampleA_apply, hγ_eq, Real.sin_neg, Real.sin_pi_div_two]; ring
  · intro aVal s₁ s₂ κ h1 h2 hsum; rw [abs_of_nonpos h1, abs_of_nonpos h2]; linarith

/-- Counterexample showing that resetting `n_1(N) := 0` (`main.tex:724`) fails when
`2 m - p_m D = o(p(N))`: for `D = 4`, `ε = prop2CounterexampleEps`, `Λ_1(N) = {4 N + 1}`,
`Λ_2(N) = ∅`, `p_1(N, 4 N + 1) = 2 N`, and `r = 1` (`γ_1 = π / 2`), all hypotheses of Lemma 6
and `(38)` hold with `n_1(N) = -4 N` (`(Im C_1)''(π/2) = 32 p(N)^2 + 16 p(N)`), whereas
resetting `n_1'(N) := 0` drops `(Im C_1')''(π/2)` to `16 p(N) = o(p(N)^2)` and
`|s_Λ^{(N)}(t)| ≤ 2 c / N → 0` throughout `(γ_1 - c / p(N), γ_1 + c / p(N))`. -/
theorem counterexample_concludelemma_n1_reset (N : ℕ) (hN : 1 ≤ N) :
    let m : ℕ := 4 * N + 1
    let p : ℕ := 2 * N
    let cluster : Finset (Fin 2 × ℕ) := {(0, m)}
    let p₁ : ℕ → ℕ := fun _ ↦ p
    let p₂ : ℕ → ℕ := fun _ ↦ 0
    let γ₁ : ℝ := 2 * Real.pi * (1 : ℕ) / 4
    prop2BaseSine 4 prop2CounterexampleEps γ₁ = 2 ∧
      ((4 : ℤ) ∣ (-4 * (N : ℤ))) ∧
      0 ≤ ((m : ℤ) - (p : ℤ) * 4) - (-4 * (N : ℤ)) ∧
      ((m : ℤ) - (p : ℤ) * 4) - (-4 * (N : ℤ)) < 4 ∧
      deriv (deriv (fun t ↦
        (prop2ClusterPoly 4 prop2CounterexampleEps p₁ p₂ cluster (-4 * (N : ℤ)) t).im)) γ₁ =
        32 * (p : ℝ) ^ 2 + 16 * (p : ℝ) ∧
      deriv (deriv (fun t ↦
        (prop2ClusterPoly 4 prop2CounterexampleEps p₁ p₂ cluster 0 t).im)) γ₁ =
        16 * (p : ℝ) ∧
      (∀ t : ℝ, prop2ShiftSine 4 prop2CounterexampleEps {m} p₁ t =
        -4 * Real.cos t * Real.sin (4 * (N : ℝ) * t)) ∧
      ∀ c > (0 : ℝ), ∀ t ∈ Set.Ioo (γ₁ - c / (p : ℝ)) (γ₁ + c / (p : ℝ)),
        |prop2ShiftSine 4 prop2CounterexampleEps {m} p₁ t| ≤ 2 * c / (N : ℝ) := by
  intro m p cluster p₁ p₂ γ₁
  have hγ_eq : γ₁ = Real.pi / 2 := by dsimp [γ₁]; ring
  have hbase : prop2BaseSine 4 prop2CounterexampleEps γ₁ = 2 := by
    rw [prop2BaseSine_apply, show Finset.Icc 1 (4 / 2) = {1, 2} by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
    have he1 : prop2CounterexampleEps 1 = 1 := by decide
    have he2 : prop2CounterexampleEps 2 = 0 := by decide
    rw [he1, he2, hγ_eq]; simp [Real.sin_pi_div_two]
  have hm4 : prop2CounterexampleEps (m % 4) = 1 := by
    rw [prop2CounterexampleEps_apply]; have : m % 4 = 1 := by dsimp [m]; omega
    simp [this]
  have hsin_m : Real.sin ((m : ℝ) * γ₁) = 1 := by
    rw [hγ_eq, show (m : ℝ) * (Real.pi / 2) = Real.pi / 2 + (N : ℕ) * (2 * Real.pi) by
      dsimp [m]; push_cast; ring, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hs_eq : ∀ t : ℝ, prop2ShiftSine 4 prop2CounterexampleEps {m} p₁ t =
      -4 * Real.cos t * Real.sin (4 * (N : ℝ) * t) := fun t ↦ by
    rw [prop2ShiftSine_apply, Finset.sum_singleton, hm4]
    have hs1 := Real.sin_add (4 * (N : ℝ) * t) t
    have hs2 := Real.sin_sub (4 * (N : ℝ) * t) t
    have ha : ((m : ℝ) * t) = 4 * (N : ℝ) * t + t := by dsimp [m]; push_cast; ring
    have hb : (((m : ℤ) : ℝ) - ((p₁ m : ℤ) : ℝ) * ((4 : ℕ) : ℝ)) * t =
        -(4 * (N : ℝ) * t - t) := by
      dsimp [m, p₁, p]; push_cast; ring
    rw [ha, hb, Real.sin_neg, hs1, hs2]; push_cast; ring
  refine ⟨hbase, ⟨-(N : ℤ), by ring⟩, by dsimp [m, p]; omega, by dsimp [m, p]; omega,
    ?_, ?_, hs_eq, ?_⟩
  · have hcl := (cluster_im_d2_gamma (D := 4) (by norm_num) prop2CounterexampleEps p₁ p₂ cluster
        (nBase := -4 * (N : ℤ)) (r := 1) ⟨-(N : ℤ), by ring⟩).2
    dsimp only [γ₁]
    rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / 4 =
      2 * Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) by norm_num, hcl, Finset.sum_singleton]
    dsimp only [cluster, p₁, p]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hm4]
    have hsin1 : Real.sin ((m : ℝ) * (2 * Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ))) = 1 := by
      simpa [γ₁] using hsin_m
    rw [hsin1]; dsimp only [m]; push_cast; ring
  · have hcl := (cluster_im_d2_gamma (D := 4) (by norm_num) prop2CounterexampleEps p₁ p₂ cluster
        (nBase := 0) (r := 1) (dvd_zero 4)).2
    dsimp only [γ₁]
    rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / 4 =
      2 * Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) by norm_num, hcl, Finset.sum_singleton]
    dsimp only [cluster, p₁, p]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hm4]
    have hsin1 : Real.sin ((m : ℝ) * (2 * Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ))) = 1 := by
      simpa [γ₁] using hsin_m
    rw [hsin1]; dsimp only [m]; push_cast; ring
  · intro c hc t ht; rw [hs_eq t, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
    have hcos_eq : |Real.cos t| = |Real.sin (γ₁ - t)| := by
      rw [hγ_eq, Real.sin_pi_div_two_sub]
    have hsin_le : |Real.sin (γ₁ - t)| ≤ |γ₁ - t| := Real.abs_sin_le_abs
    have hdiff_le : |γ₁ - t| ≤ c / (p : ℝ) := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hcos_le : |Real.cos t| ≤ c / (p : ℝ) := hcos_eq ▸ hsin_le.trans hdiff_le
    have hsin1 : |Real.sin (4 * (N : ℝ) * t)| ≤ 1 := Real.abs_sin_le_one _
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    calc 4 * |Real.cos t| * |Real.sin (4 * (N : ℝ) * t)|
        ≤ 4 * (c / (p : ℝ)) * 1 := by gcongr
      _ = 2 * c / (N : ℝ) := by dsimp [p]; push_cast; field_simp [hN_pos.ne']; ring

/-- Counterexample to literal `(40)` (`main.tex:579`): for `D = 4` (`M = 2`),
`ε = (0, 1, 0, -1)`, `rTop = 0`, and single-index boundary flips `K_0 = K_l = {1}`, the boundary
coefficients `B_0 θ` and `B_l θ` satisfy `B_l (1 / 8) ≠ -B_0 (1 / 8)` and
`B_l θ = starRingEnd ℂ (B_0 θ)` for all `θ : ℝ`, so `|(B_l θ).im| = |(B_0 θ).im|` holds
identically (refuting `|(B_l γ).im| ≥ |(B_0 γ).im| + κ` for every `κ > 0`), whereas the complex
modulus satisfies `‖B_l (1 / 8)‖ ≥ |(B_0 (1 / 8)).im| + 1`. -/
theorem counterexample_eq40_im_Bl :
    let A₀ : ℝ → ℂ := fun θ ↦ eUnit (-θ) - eUnit θ
    let B₀ : ℝ → ℂ := fun θ ↦
      -A₀ θ + (eUnit (2 * θ) - eUnit (-2 * θ)) * ((-2 : ℂ) * eUnit θ)
    let B_l : ℝ → ℂ := fun θ ↦
      A₀ θ + (eUnit (2 * θ) - eUnit (-2 * θ)) * ((2 : ℂ) * eUnit (-θ))
    B_l (1 / 8) ≠ -B₀ (1 / 8) ∧
      (∀ θ : ℝ, B_l θ = starRingEnd ℂ (B₀ θ)) ∧
      (∀ θ : ℝ, |(B_l θ).im| = |(B₀ θ).im|) ∧
      (∀ κ : ℝ, 0 < κ → ¬ ∃ γ : ℝ, |(B_l γ).im| ≥ |(B₀ γ).im| + κ) ∧
      ‖B_l (1 / 8)‖ ≥ |(B₀ (1 / 8)).im| + 1 := by
  intro A₀ B₀ B_l
  have hconj : ∀ θ : ℝ, B_l θ = starRingEnd ℂ (B₀ θ) := fun θ ↦ by
    dsimp only [A₀, B₀, B_l]
    rw [map_add, map_neg, map_sub, map_mul, map_sub, map_mul, map_neg, map_ofNat,
      ← eUnit_neg, ← eUnit_neg, ← eUnit_neg, ← eUnit_neg]
    simp only [neg_neg, neg_mul]
    ring
  have him_eq : ∀ θ : ℝ, |(B_l θ).im| = |(B₀ θ).im| := fun θ ↦ by
    rw [hconj θ, Complex.conj_im, abs_neg]
  have he8 : eUnit (1 / 8 : ℝ) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [eUnit_apply, show (2 : ℂ) * (Real.pi : ℂ) * ((1 / 8 : ℝ) : ℂ) * Complex.I =
      ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
  have he8_neg : eUnit (-(1 / 8 : ℝ)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [eUnit_neg, he8]; simp [sub_eq_add_neg, map_ofNat]
  have he4 : eUnit (2 * (1 / 8 : ℝ)) = Complex.I := by
    rw [eUnit_apply, show (2 : ℂ) * (Real.pi : ℂ) * ((2 * (1 / 8 : ℝ) : ℝ) : ℂ) * Complex.I =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have he4_neg : eUnit (-2 * (1 / 8 : ℝ)) = -Complex.I := by
    rw [show (-2 : ℝ) * (1 / 8 : ℝ) = -(2 * (1 / 8 : ℝ)) by ring, eUnit_neg, he4, Complex.conj_I]
  have hB0_val : B₀ (1 / 8) =
      ((2 * Real.sqrt 2 : ℝ) : ℂ) - ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
    dsimp only [B₀, A₀]
    rw [he8_neg, he8, he4, he4_neg]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hBl_val : B_l (1 / 8) =
      ((2 * Real.sqrt 2 : ℝ) : ℂ) + ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
    rw [hconj (1 / 8), hB0_val]; simp [sub_eq_add_neg, map_ofNat]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, hconj, him_eq, ?_, ?_⟩
  · intro heq
    have hre := congrArg Complex.re heq
    rw [hBl_val, hB0_val] at hre
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero] at hre
    linarith
  · rintro κ hκ ⟨γ, hγ⟩
    rw [him_eq γ] at hγ
    linarith
  · have him0 : |(B₀ (1 / 8)).im| = Real.sqrt 2 := by
      rw [hB0_val]
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_sub, abs_neg]
      exact abs_of_pos hsqrt2_pos
    rw [him0]
    have hnorm_sq : ‖B_l (1 / 8)‖ ^ 2 = 10 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hBl_val]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
        mul_one, zero_add]
      nlinarith [hsqrt2_sq]
    have hsqrt2_lt2 : Real.sqrt 2 < 2 := by nlinarith [hsqrt2_sq, hsqrt2_pos]
    have hsq_le : (Real.sqrt 2 + 1) ^ 2 ≤ ‖B_l (1 / 8)‖ ^ 2 := by nlinarith [hsqrt2_sq, hnorm_sq]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq_le

end

end Papers.arxiv_2312_04454
