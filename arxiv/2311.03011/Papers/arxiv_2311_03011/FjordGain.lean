module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Mantas Ališauskas, Giedrius
   Alkauskas, Valdas Dičiūnas, "Full Grid Lattice Polygons with Maximal Sum of Squares of
   Edge-Lengths", arXiv:2311.03011, https://arxiv.org/abs/2311.03011. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2311_03011.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Diagonal Gain Polynomial, First Approximation, and Fjord Formula

Formalizes the algebraic and discrete optimization results of Section 3.1 ("The first
approximation") and the fjord sum formula of Section 3.2 ("The second approximation. ``Fjords''"):

1. The diagonal gain polynomial `gainF k j` ($F(k, j)$) and its real extension `gainFReal`,
   together with its derivative `hasDerivAt_gainFReal`.
2. The maximal diagonal gain `gainU k` ($U(k)$), proved equal to `gainF k ⌈k / 3⌉` with
   feasible optimizer bounds `ceil_div_three_bounds`, and proved to maximize `gainF k j` over
   `1 ≤ j` with `2 * j ≤ k` (`gainF_le_gainU`).
3. A concrete disproof `gainU_lt_strict_half_counterexample` showing that the strict upper bound
   `j < k / 2` in the source text for $U(k)$ disagrees with $U(4) = 19$ at $k = 4$.
4. The first-approximation sequence `seqBeta` ($\beta(n)$), its divisibility `dvd_seqBetaNum`,
   exact rational formula `seqBeta_cast_eq`, recurrence `seqBeta_rec`, small values, and the
   fjord gain expression `fjordFormula` with `fjordFormula_one_one`.

## Main declarations

* `Papers.arxiv_2311_03011.gainF` and `Papers.arxiv_2311_03011.gainFReal`: diagonal gain
  polynomial over $\mathbb{Z}$ and $\mathbb{R}$.
* `Papers.arxiv_2311_03011.hasDerivAt_gainFReal`: derivative of `gainFReal k`.
* `Papers.arxiv_2311_03011.gainU` and `Papers.arxiv_2311_03011.ceil_div_three_bounds`:
  maximal diagonal gain $U(k)$ and optimizer feasibility bounds $1 \le \lceil k/3 \rceil \le k/2$.
* `Papers.arxiv_2311_03011.gainF_le_gainU`: optimality of $U(k)$ for $k \ge 2$ and
  $1 \le j \le k / 2$.
* `Papers.arxiv_2311_03011.gainU_lt_strict_half_counterexample`: counterexample at $k = 4$
  for the strict inequality $j < k / 2$ in the source formula for $U(k)$.
* `Papers.arxiv_2311_03011.seqBeta`: first-approximation lower bound sequence $\beta(n)$.
* `Papers.arxiv_2311_03011.seqBeta_rec`: recurrence $\beta(n) = \beta(n-1) + 2 U(n-1) + 12n - 32$.
* `Papers.arxiv_2311_03011.fjordFormula` and `Papers.arxiv_2311_03011.fjordFormula_one_one`:
  fjord modification formula $s(n; p, q)$ and its reduction to $\beta(n)$ at $(p, q) = (1, 1)$.

## Source correspondence

* `full-grid.tex` Section 3.1 (`lines 256-319`): Proposition 1, diagonal gain $F$, derivative,
  $U(k)$, and recurrence.
* `full-grid.tex` Section 3.2 (`lines 320-332`): Proposition 2, fjord formula $s(n; p, q)$.

## Formalization Notes

* `full-grid.tex` (`line 304`): the displayed definition of $U(k)$
  writes `1 ≤ j < k / 2` instead of `1 ≤ j ≤ k / 2`. At $k = 4$, the unique integer with
  `1 ≤ j < 2` is $j = 1$, where $F(4, 1) = 13 < 19 = F(4, 2) = U(4)$.
-/

public section

namespace Papers.arxiv_2311_03011

/-! ### Diagonal gain polynomial `gainF` and its derivative -/

/-- Diagonal gain polynomial $F(k, j)$ for $j$ upper points on the $k$-th diagonal and $j - 1$
points on the $(k + 1)$-st diagonal. -/
def gainF (k j : ℤ) : ℤ :=
  ((k - j - 1) ^ 2 + (k - j) ^ 2) * j +
    ((k - j) ^ 2 + (k - j + 1) ^ 2) * (j - 1) - 4 * (j - 1)

lemma gainF_def (k j : ℤ) :
    gainF k j =
      ((k - j - 1) ^ 2 + (k - j) ^ 2) * j +
        ((k - j) ^ 2 + (k - j + 1) ^ 2) * (j - 1) - 4 * (j - 1) := by rfl

/-- Expanded cubic normal form of `gainF k j` in `j`. -/
lemma gainF_eq (k j : ℤ) :
    gainF k j =
      4 * j ^ 3 + (-8 * k - 2) * j ^ 2 + (4 * k ^ 2 + 4 * k) * j - 2 * k ^ 2 - 2 * k + 3 := by
  rw [gainF_def]
  ring

/-- Real-valued diagonal gain polynomial $F(k, j)$. -/
def gainFReal (k j : ℝ) : ℝ :=
  ((k - j - 1) ^ 2 + (k - j) ^ 2) * j +
    ((k - j) ^ 2 + (k - j + 1) ^ 2) * (j - 1) - 4 * (j - 1)

lemma gainFReal_def (k j : ℝ) :
    gainFReal k j =
      ((k - j - 1) ^ 2 + (k - j) ^ 2) * j +
        ((k - j) ^ 2 + (k - j + 1) ^ 2) * (j - 1) - 4 * (j - 1) := by rfl

/-- Expanded cubic normal form of `gainFReal k j` in `j`. -/
lemma gainFReal_eq (k j : ℝ) :
    gainFReal k j =
      4 * j ^ 3 + (-8 * k - 2) * j ^ 2 + (4 * k ^ 2 + 4 * k) * j - 2 * k ^ 2 - 2 * k + 3 := by
  rw [gainFReal_def]
  ring

/-- `gainFReal` agrees with the real cast of `gainF` at integer arguments. -/
lemma gainFReal_eq_cast (k j : ℤ) : gainFReal k j = (gainF k j : ℝ) := by
  rw [gainFReal_def, gainF_def]
  push_cast
  ring

/-- Derivative of `j ↦ gainFReal k j`: `4 * (3 * j - k - 1) * (j - k)`. -/
lemma hasDerivAt_gainFReal (k j : ℝ) :
    HasDerivAt (gainFReal k) (4 * (3 * j - k - 1) * (j - k)) j := by
  have hfun : gainFReal k = fun t : ℝ ↦
      4 * t ^ 3 + (-8 * k - 2) * t ^ 2 + (4 * k ^ 2 + 4 * k) * t - 2 * k ^ 2 - 2 * k + 3 := by
    funext t
    exact gainFReal_eq k t
  rw [hfun]
  have h3 : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 3) (4 * (3 * j ^ 2)) j := by
    simpa using (hasDerivAt_pow 3 j).const_mul (4 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ (-8 * k - 2) * t ^ 2) ((-8 * k - 2) * (2 * j)) j := by
    simpa using (hasDerivAt_pow 2 j).const_mul (-8 * k - 2)
  have h1 : HasDerivAt (fun t : ℝ ↦ (4 * k ^ 2 + 4 * k) * t) (4 * k ^ 2 + 4 * k) j := by
    simpa using (hasDerivAt_id j).const_mul (4 * k ^ 2 + 4 * k)
  have hsum : HasDerivAt
      (fun t : ℝ ↦
        4 * t ^ 3 + (-8 * k - 2) * t ^ 2 + (4 * k ^ 2 + 4 * k) * t - 2 * k ^ 2 - 2 * k + 3)
      (4 * (3 * j ^ 2) + (-8 * k - 2) * (2 * j) + (4 * k ^ 2 + 4 * k) - 0 - 0 + 0) j :=
    (((h3.add h2).add h1).sub (hasDerivAt_const j (2 * k ^ 2))).sub
      (hasDerivAt_const j (2 * k)) |>.add (hasDerivAt_const j 3)
  convert hsum using 1
  ring

/-! ### Maximal diagonal gain `gainU` and discrete optimization -/

/-- Maximal diagonal gain $U(k)$ over `1 ≤ j ≤ k / 2`. -/
def gainU (k : ℕ) : ℤ :=
  let s : ℤ := (k : ℤ) / 3
  if k % 3 = 0 then 16 * s ^ 3 - 8 * s ^ 2 - 6 * s + 3
  else if k % 3 = 1 then 16 * s ^ 3 + 8 * s ^ 2 - 6 * s + 1
  else 16 * s ^ 3 + 24 * s ^ 2 + 6 * s + 1

lemma gainU_def (k : ℕ) :
    gainU k =
      let s : ℤ := (k : ℤ) / 3
      if k % 3 = 0 then 16 * s ^ 3 - 8 * s ^ 2 - 6 * s + 3
      else if k % 3 = 1 then 16 * s ^ 3 + 8 * s ^ 2 - 6 * s + 1
      else 16 * s ^ 3 + 24 * s ^ 2 + 6 * s + 1 := by rfl

private lemma gainU_three_mul (s : ℕ) :
    gainU (3 * s) = 16 * (s : ℤ) ^ 3 - 8 * (s : ℤ) ^ 2 - 6 * (s : ℤ) + 3 := by
  rw [gainU_def]
  have hdiv : ((3 * s : ℕ) : ℤ) / 3 = (s : ℤ) := by omega
  dsimp only
  split_ifs
  · rw [hdiv]
  all_goals omega

private lemma gainU_three_mul_add_one (s : ℕ) :
    gainU (3 * s + 1) = 16 * (s : ℤ) ^ 3 + 8 * (s : ℤ) ^ 2 - 6 * (s : ℤ) + 1 := by
  rw [gainU_def]
  have hdiv : ((3 * s + 1 : ℕ) : ℤ) / 3 = (s : ℤ) := by omega
  dsimp only
  split_ifs
  · omega
  · rw [hdiv]
  · omega

private lemma gainU_three_mul_add_two (s : ℕ) :
    gainU (3 * s + 2) = 16 * (s : ℤ) ^ 3 + 24 * (s : ℤ) ^ 2 + 6 * (s : ℤ) + 1 := by
  rw [gainU_def]
  have hdiv : ((3 * s + 2 : ℕ) : ℤ) / 3 = (s : ℤ) := by omega
  dsimp only
  split_ifs
  · omega
  · omega
  · rw [hdiv]

/-- `gainU k` equals `gainF k ⌈k / 3⌉`, where `⌈k / 3⌉ = (k + 2) / 3` for `k : ℕ`. -/
lemma gainU_eq_gainF_ceil (k : ℕ) :
    gainU k = gainF k (((k + 2) / 3 : ℕ) : ℤ) := by
  set q : ℕ := k / 3
  have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hrem with hr | hr | hr
  · have hk : k = 3 * q := by omega
    have hceil : (k + 2) / 3 = q := by omega
    rw [hceil, hk, gainU_three_mul, gainF_eq]
    push_cast
    ring
  · have hk : k = 3 * q + 1 := by omega
    have hceil : (k + 2) / 3 = q + 1 := by omega
    rw [hceil, hk, gainU_three_mul_add_one, gainF_eq]
    push_cast
    ring
  · have hk : k = 3 * q + 2 := by omega
    have hceil : (k + 2) / 3 = q + 1 := by omega
    rw [hceil, hk, gainU_three_mul_add_two, gainF_eq]
    push_cast
    ring

/-- For `k ≥ 2`, `⌈k / 3⌉` lies in the feasible range `1 ≤ j` and `2 * j ≤ k`. -/
lemma ceil_div_three_bounds {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ (k + 2) / 3 ∧ 2 * ((k + 2) / 3) ≤ k := by
  omega

private lemma gainF_step_diff (k j : ℤ) :
    gainF k (j + 1) - gainF k j =
      12 * j ^ 2 + (8 - 16 * k) * j + 4 * k ^ 2 - 4 * k + 2 := by
  rw [gainF_eq, gainF_eq]
  ring

private lemma gainF_le_next_of_le {k j : ℕ} (hk : 2 ≤ k) (hj : j + 1 ≤ (k + 2) / 3) :
    gainF k j ≤ gainF k (j + 1) := by
  have hdiff : (gainF k ((j : ℤ) + 1) - gainF k j) =
      12 * (j : ℤ) ^ 2 + (8 - 16 * (k : ℤ)) * (j : ℤ) + 4 * (k : ℤ) ^ 2 - 4 * (k : ℤ) + 2 :=
    gainF_step_diff k j
  have hnonneg : 0 ≤
      12 * (j : ℤ) ^ 2 + (8 - 16 * (k : ℤ)) * (j : ℤ) + 4 * (k : ℤ) ^ 2 - 4 * (k : ℤ) + 2 := by
    have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hrem with hr | hr | hr
    · have hk3 : (3 * (j : ℤ) + 3 ≤ (k : ℤ)) := by omega
      have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg j
      nlinarith
    · have hk3 : (3 * (j : ℤ) + 1 ≤ (k : ℤ)) := by omega
      have hpos : (4 : ℤ) ≤ k := by omega
      have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg j
      nlinarith
    · have hk3 : (3 * (j : ℤ) + 2 ≤ (k : ℤ)) := by omega
      have hk2 : (2 : ℤ) ≤ k := by omega
      have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg j
      nlinarith
  have := hdiff ▸ hnonneg
  linarith

private lemma gainF_next_le_of_ge {k j : ℕ} (hk : 2 ≤ k)
    (hlo : (k + 2) / 3 ≤ j) (hhi : 2 * (j + 1) ≤ k) :
    gainF k (j + 1) ≤ gainF k j := by
  have hdiff : (gainF k ((j : ℤ) + 1) - gainF k j) =
      12 * (j : ℤ) ^ 2 + (8 - 16 * (k : ℤ)) * (j : ℤ) + 4 * (k : ℤ) ^ 2 - 4 * (k : ℤ) + 2 :=
    gainF_step_diff k j
  have hnonpos :
      12 * (j : ℤ) ^ 2 + (8 - 16 * (k : ℤ)) * (j : ℤ) + 4 * (k : ℤ) ^ 2 - 4 * (k : ℤ) + 2 ≤ 0 := by
    have hjk : (2 * (j : ℤ) + 2 ≤ (k : ℤ)) := by omega
    have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hrem with hr | hr | hr
    · have hk3 : ((k : ℤ) ≤ 3 * (j : ℤ)) := by omega
      have hk3' : (3 : ℤ) ≤ k := by omega
      nlinarith
    · have hk3 : ((k : ℤ) ≤ 3 * (j : ℤ) - 2) := by omega
      nlinarith
    · have hk3 : ((k : ℤ) ≤ 3 * (j : ℤ) - 1) := by omega
      nlinarith
  have := hdiff ▸ hnonpos
  linarith

private lemma gainF_mono_up {k : ℕ} (hk : 2 ≤ k) :
    ∀ {m j : ℕ}, m ≤ (k + 2) / 3 → j ≤ m → gainF k j ≤ gainF k m := by
  intro m j hm hjm
  induction hjm with
  | refl => exact le_rfl
  | @step m hjm ih =>
      have hm1 : m + 1 ≤ (k + 2) / 3 := hm
      have hm0 : m ≤ (k + 2) / 3 := by omega
      exact (ih hm0).trans (gainF_le_next_of_le hk hm1)

private lemma gainF_mono_down {k : ℕ} (hk : 2 ≤ k) :
    ∀ {j : ℕ}, (k + 2) / 3 ≤ j → 2 * j ≤ k → gainF k j ≤ gainF k ((k + 2) / 3) := by
  intro j hlo hhi
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlo
  subst hd
  induction d with
  | zero => simp
  | @succ d ih =>
      have hlo' : (k + 2) / 3 ≤ (k + 2) / 3 + d := by omega
      have hhi' : 2 * ((k + 2) / 3 + d + 1) ≤ k := by omega
      have hhi0 : 2 * ((k + 2) / 3 + d) ≤ k := by omega
      have hstep : gainF k (((k + 2) / 3 + d + 1 : ℕ) : ℤ) ≤
          gainF k (((k + 2) / 3 + d : ℕ) : ℤ) := by
        simpa [Nat.cast_add] using gainF_next_le_of_ge hk hlo' hhi'
      exact hstep.trans (ih hlo' hhi0)

/-- For all `k ≥ 2` and `1 ≤ j` with `2 * j ≤ k`, `gainF k j ≤ gainU k`. -/
lemma gainF_le_gainU {k j : ℕ} (hk : 2 ≤ k) (_hj1 : 1 ≤ j) (hj2 : 2 * j ≤ k) :
    gainF k j ≤ gainU k := by
  rw [gainU_eq_gainF_ceil k]
  rcases le_total j ((k + 2) / 3) with hle | hge
  · exact gainF_mono_up hk le_rfl hle
  · exact gainF_mono_down hk hge hj2

/-- Erratum counterexample at `k = 4`: for every `j : ℕ` satisfying `1 ≤ j` and the strict
inequality `(j : ℝ) < 4 / 2` appearing in the source formula for `U(4)`, we have
`gainF 4 j = 13 < 19 = gainU 4`. -/
lemma gainU_lt_strict_half_counterexample :
    ∀ j : ℕ, 1 ≤ j → (j : ℝ) < (4 : ℝ) / 2 → gainF 4 j = 13 ∧ gainF 4 j < gainU 4 := by
  intro j hj1 hjlt
  have hj2 : j < 2 := by
    by_contra hge
    have h2 : (2 : ℝ) ≤ j := by exact_mod_cast Nat.le_of_not_lt hge
    linarith
  have hj : j = 1 := by omega
  subst hj
  have hF : gainF 4 ((1 : ℕ) : ℤ) = 13 := by rw [gainF_eq]; norm_num
  have hU : gainU 4 = 19 := by rw [gainU_three_mul_add_one 1]; norm_num
  omega

/-! ### First-approximation sequence `seqBeta` and fjord formula `fjordFormula` -/

/-- Numerator of `27 * β(n)` in Proposition 1. -/
def seqBetaNum (n : ℕ) : ℤ :=
  8 * (n : ℤ) ^ 4 - 32 * (n : ℤ) ^ 3 + 144 * (n : ℤ) ^ 2 - 486 * (n : ℤ) + 540 -
    (if n % 3 = 1 then 8 * (n : ℤ) + 4
     else if n % 3 = 2 then 16 * (n : ℤ) - 16
     else 0)

lemma seqBetaNum_def (n : ℕ) :
    seqBetaNum n =
      8 * (n : ℤ) ^ 4 - 32 * (n : ℤ) ^ 3 + 144 * (n : ℤ) ^ 2 - 486 * (n : ℤ) + 540 -
        (if n % 3 = 1 then 8 * (n : ℤ) + 4
         else if n % 3 = 2 then 16 * (n : ℤ) - 16
         else 0) := by rfl

/-- First-approximation lower bound sequence $\beta(n)$. -/
def seqBeta (n : ℕ) : ℤ := seqBetaNum n / 27

lemma seqBeta_def (n : ℕ) : seqBeta n = seqBetaNum n / 27 := by rfl

private lemma seqBetaNum_three_mul (q : ℕ) :
    seqBetaNum (3 * q) =
      27 * (24 * (q : ℤ) ^ 4 - 32 * (q : ℤ) ^ 3 + 48 * (q : ℤ) ^ 2 - 54 * (q : ℤ) + 20) := by
  rw [seqBetaNum_def]
  have hmod1 : (3 * q) % 3 ≠ 1 := by omega
  have hmod2 : (3 * q) % 3 ≠ 2 := by omega
  simp only [hmod1, hmod2, ↓reduceIte]
  push_cast
  ring

private lemma seqBetaNum_three_mul_add_one (q : ℕ) :
    seqBetaNum (3 * q + 1) =
      27 * (24 * (q : ℤ) ^ 4 + 32 * (q : ℤ) ^ 2 - 30 * (q : ℤ) + 6) := by
  rw [seqBetaNum_def]
  have hmod1 : (3 * q + 1) % 3 = 1 := by omega
  simp only [hmod1, ↓reduceIte]
  push_cast
  ring

private lemma seqBetaNum_three_mul_add_two (q : ℕ) :
    seqBetaNum (3 * q + 2) =
      27 * (24 * (q : ℤ) ^ 4 + 32 * (q : ℤ) ^ 3 + 48 * (q : ℤ) ^ 2 - 6 * (q : ℤ)) := by
  rw [seqBetaNum_def]
  split_ifs
  · omega
  · push_cast; ring
  · omega

/-- `27` divides `seqBetaNum n` for every `n : ℕ`. -/
lemma dvd_seqBetaNum (n : ℕ) : (27 : ℤ) ∣ seqBetaNum n := by
  set q : ℕ := n / 3
  have hrem : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hrem with hr | hr | hr
  · have hn : n = 3 * q := by omega
    rw [hn, seqBetaNum_three_mul]
    exact dvd_mul_right 27 _
  · have hn : n = 3 * q + 1 := by omega
    rw [hn, seqBetaNum_three_mul_add_one]
    exact dvd_mul_right 27 _
  · have hn : n = 3 * q + 2 := by omega
    rw [hn, seqBetaNum_three_mul_add_two]
    exact dvd_mul_right 27 _

/-- Exact rational formula for `(seqBeta n : ℝ)` matching Proposition 1. -/
lemma seqBeta_cast_eq (n : ℕ) :
    (seqBeta n : ℝ) =
      8 / 27 * (n : ℝ) ^ 4 - 32 / 27 * (n : ℝ) ^ 3 + 16 / 3 * (n : ℝ) ^ 2 - 18 * (n : ℝ) + 20 +
        (if n % 3 = 0 then 0
         else if n % 3 = 1 then -((8 * (n : ℝ) + 4) / 27)
         else -((16 * (n : ℝ) - 16) / 27)) := by
  have hdvd : (27 : ℤ) ∣ seqBetaNum n := dvd_seqBetaNum n
  have hmul : (27 : ℝ) * (seqBeta n : ℝ) = (seqBetaNum n : ℝ) := by
    exact_mod_cast Int.mul_ediv_cancel' hdvd
  have h27 : (27 : ℝ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h27
  rw [hmul, seqBetaNum_def]
  have hrem : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hrem with hr | hr | hr
  · simp [hr]
    ring
  · simp [hr]
    ring
  · simp [hr]
    ring

private lemma seqBeta_three_mul (q : ℕ) :
    seqBeta (3 * q) =
      24 * (q : ℤ) ^ 4 - 32 * (q : ℤ) ^ 3 + 48 * (q : ℤ) ^ 2 - 54 * (q : ℤ) + 20 := by
  rw [seqBeta_def, seqBetaNum_three_mul, Int.mul_ediv_cancel_left _ (by decide)]

private lemma seqBeta_three_mul_add_one (q : ℕ) :
    seqBeta (3 * q + 1) =
      24 * (q : ℤ) ^ 4 + 32 * (q : ℤ) ^ 2 - 30 * (q : ℤ) + 6 := by
  rw [seqBeta_def, seqBetaNum_three_mul_add_one, Int.mul_ediv_cancel_left _ (by decide)]

private lemma seqBeta_three_mul_add_two (q : ℕ) :
    seqBeta (3 * q + 2) =
      24 * (q : ℤ) ^ 4 + 32 * (q : ℤ) ^ 3 + 48 * (q : ℤ) ^ 2 - 6 * (q : ℤ) := by
  rw [seqBeta_def, seqBetaNum_three_mul_add_two, Int.mul_ediv_cancel_left _ (by decide)]

/-- Recurrence relation for `seqBeta`:
`β(n) = β(n - 1) + 2 * U(n - 1) + 12 * n - 32` for `n ≥ 1`. -/
lemma seqBeta_rec {n : ℕ} (hn : 1 ≤ n) :
    seqBeta n = seqBeta (n - 1) + 2 * gainU (n - 1) + 12 * (n : ℤ) - 32 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set q : ℕ := m / 3
  have hrem : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hrem with hr | hr | hr
  · have hm : m = 3 * q := by omega
    rw [hm, seqBeta_three_mul_add_one, seqBeta_three_mul, gainU_three_mul]
    push_cast
    ring
  · have hm : m = 3 * q + 1 := by omega
    have hm1 : 3 * q + 1 + 1 = 3 * q + 2 := by omega
    rw [hm, hm1, seqBeta_three_mul_add_two, seqBeta_three_mul_add_one, gainU_three_mul_add_one]
    push_cast
    ring
  · have hm : m = 3 * q + 2 := by omega
    have hm1 : 3 * q + 2 + 1 = 3 * (q + 1) := by omega
    rw [hm, hm1, seqBeta_three_mul, seqBeta_three_mul_add_two, gainU_three_mul_add_two]
    push_cast
    ring

/-- `seqBeta 2 = 0`. -/
lemma seqBeta_two : seqBeta 2 = 0 := by
  simpa using seqBeta_three_mul_add_two 0

/-- `seqBeta 3 = 6`. -/
lemma seqBeta_three : seqBeta 3 = 6 := by
  simpa using seqBeta_three_mul 1

/-- `seqBeta 4 = 32`. -/
lemma seqBeta_four : seqBeta 4 = 32 := by
  simpa using seqBeta_three_mul_add_one 1

/-- `seqBeta 5 = 98`. -/
lemma seqBeta_five : seqBeta 5 = 98 := by
  simpa using seqBeta_three_mul_add_two 1

/-- `seqBeta 6 = 232`. -/
lemma seqBeta_six : seqBeta 6 = 232 := by
  simpa using seqBeta_three_mul 2

/-- Second-approximation fjord sum formula $s(n; p, q)$ of Proposition 2. -/
def fjordFormula (n p q : ℕ) : ℤ :=
  seqBeta n - 4 * (n : ℤ) ^ 2 + 20 * (n : ℤ) - 18 +
    (p : ℤ) * ((n : ℤ) - p - 2) ^ 2 + (p : ℤ) * ((n : ℤ) - p - 1) ^ 2 -
      gainU (p + 2) - p +
    (q : ℤ) * ((n : ℤ) - q - 2) ^ 2 + (q : ℤ) * ((n : ℤ) - q - 1) ^ 2 -
      gainU (q + 1) - q

lemma fjordFormula_def (n p q : ℕ) :
    fjordFormula n p q =
      seqBeta n - 4 * (n : ℤ) ^ 2 + 20 * (n : ℤ) - 18 +
        (p : ℤ) * ((n : ℤ) - p - 2) ^ 2 + (p : ℤ) * ((n : ℤ) - p - 1) ^ 2 -
          gainU (p + 2) - p +
        (q : ℤ) * ((n : ℤ) - q - 2) ^ 2 + (q : ℤ) * ((n : ℤ) - q - 1) ^ 2 -
          gainU (q + 1) - q := by rfl

/-- At `(p, q) = (1, 1)`, `fjordFormula n 1 1` reduces to `seqBeta n`. -/
lemma fjordFormula_one_one (n : ℕ) : fjordFormula n 1 1 = seqBeta n := by
  rw [fjordFormula_def]
  have hU3 : gainU 3 = 5 := by simpa using gainU_three_mul 1
  have hU2 : gainU 2 = 1 := by simpa using gainU_three_mul_add_two 0
  rw [hU3, hU2]
  push_cast
  ring

end Papers.arxiv_2311_03011
