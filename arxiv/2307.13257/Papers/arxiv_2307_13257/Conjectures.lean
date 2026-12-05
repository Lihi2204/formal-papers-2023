/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdul Basit, Alexander Clifton, Paul Horn,
   "Covering triangular grids with multiplicity", arXiv:2307.13257v1,
   https://arxiv.org/abs/2307.13257v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13257.HigherDimUpper

import Papers.arxiv_2307_13257.Integer2D
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Open Conjectures, Questions, and Slope Implications (`arXiv:2307.13257v1`)

Formal statements of Conjecture `duality` (Section 2.2) and all conjectures and open questions
posed in Section 4 ("Conclusion and open questions") of `arXiv:2307.13257v1` ("Covering triangular
grids with multiplicity" by Abdul Basit, Alexander Clifton, and Paul Horn), together with
complete proofs of all five implications claimed in Section 4 (line 890) for the canonical
upper-bound slope `upboundSlope` ($C_{d,k}$) from Proposition `upboundall`.

## Main declarations

- `ConjectureDuality`: Conjecture `duality` ($f(n, 2, k) = f^*(k, 2) n + O_k(1)$).
- `QuestionFractionalLower`: Question `q:cdkfractionalnew` ($f(n, d, k) \ge f^*(k, d) n$).
- `ConjectureDimThree`: Conjecture `c:d=3` (asymptotic formula for $f(n, 3, k)$).
- `QuestionOddDimIntegral`: Question `q:1modhalf` ($f(n, 2b - 1, b m + 1) = (m + 1) n + O_m(1)$).
- `ConjectureLinearExists`: Conjecture `c:constantexists` (linearity of $f(n, d, k)$ in $n$).
- `QuestionSlopeAsymptotic`: Question `q:conditional1` ($C_{d,k} = 2k / (d + 1) + O_d(1)$).
- `QuestionSlopeShift`: Question `q:conditional2` ($C_{d, k + (d + 1)} \ge C_{d, k} + 2$).
- `MegaConjecture`: Conjecture `megaconjecture` ($f(n, d, k) = C_{d,k} n + O_{d,k}(1)$).
- `upboundSlope_three`, `upboundSlope_oddDimIntegral`: closed-form evaluations of `upboundSlope`.
- `abs_upboundSlope_sub_two_mul_div_le`: uniform bound $|C_{d,k} - 2k/(d + 1)| \le 2$.
- `megaConjecture_implies_dimThree`, `megaConjecture_implies_oddDimIntegral`,
  `megaConjecture_implies_linearExists`, `upboundSlope_asymptotic`, `upboundSlope_shift`:
  proofs of all five implications claimed at line 890 of `arXiv:2307.13257v1`.
- `questionFractionalLower_implies_duality`: conditional implication of line 853.

## Source correspondence

- `arXiv:2307.13257v1` Section 2.2, Conjecture `duality` (`main.tex` lines 476–478).
- `arXiv:2307.13257v1` Section 4 (`sec:oq`), Questions `q:cdkfractionalnew`, `q:1modhalf`,
  `q:conditional1`, `q:conditional2`, Conjectures `c:d=3`, `c:constantexists`, `megaconjecture`,
  and the implications at lines 853 and 890 (`main.tex` lines 844–900).

## Formalization Notes

None in Section 4 or Conjecture `duality`.
-/

namespace Papers.arxiv_2307_13257

public section

/-! ### 1. Statements of Conjectures and Open Questions -/

/-- Conjecture `duality` (`arXiv:2307.13257v1`, Section 2.2, lines 476–478): for every $k \ge 1$,
$f(n, 2, k) = f^*(k, 2) n + O_k(1)$. -/
def ConjectureDuality : Prop :=
  ∀ k ≥ 1, ∃ C : ℝ, ∀ n : ℕ, |(coverNum n 2 k : ℝ) - fractionalCoverNum k 2 * (n : ℝ)| ≤ C

/-- Definitional unfolding of `ConjectureDuality`. -/
lemma conjectureDuality_def :
    ConjectureDuality ↔
      ∀ k ≥ 1, ∃ C : ℝ, ∀ n : ℕ,
        |(coverNum n 2 k : ℝ) - fractionalCoverNum k 2 * (n : ℝ)| ≤ C := by
  rfl

/-- Question `q:cdkfractionalnew` (`arXiv:2307.13257v1`, Section 4, lines 848–851): is
$f(n, d, k) \ge f^*(k, d) n$ for all $n, d, k$ (with $d \ge 1$)? -/
def QuestionFractionalLower : Prop :=
  ∀ n d k : ℕ, 1 ≤ d → fractionalCoverNum k d * (n : ℝ) ≤ (coverNum n d k : ℝ)

/-- Definitional unfolding of `QuestionFractionalLower`. -/
lemma questionFractionalLower_def :
    QuestionFractionalLower ↔
      ∀ n d k : ℕ, 1 ≤ d → fractionalCoverNum k d * (n : ℝ) ≤ (coverNum n d k : ℝ) := by
  rfl

/-- Conjecture `c:d=3` (`arXiv:2307.13257v1`, Section 4, lines 859–866): for all $k \ge 1$,
$f(n, 3, k) = \frac{k + 1}{2} n + O_k(1)$ if $k$ is odd, and
$f(n, 3, k) = \frac{k(k + 2)}{2(k + 1)} n + O_k(1)$ if $k$ is even. -/
def ConjectureDimThree : Prop :=
  ∀ k ≥ 1, ∃ C : ℝ, ∀ n : ℕ,
    |(coverNum n 3 k : ℝ) -
      (if Odd k then ((k : ℝ) + 1) / 2
        else (k : ℝ) * ((k : ℝ) + 2) / (2 * ((k : ℝ) + 1))) * (n : ℝ)| ≤ C

/-- Definitional unfolding of `ConjectureDimThree`. -/
lemma conjectureDimThree_def :
    ConjectureDimThree ↔
      ∀ k ≥ 1, ∃ C : ℝ, ∀ n : ℕ,
        |(coverNum n 3 k : ℝ) -
          (if Odd k then ((k : ℝ) + 1) / 2
            else (k : ℝ) * ((k : ℝ) + 2) / (2 * ((k : ℝ) + 1))) * (n : ℝ)| ≤ C := by
  rfl

/-- Question `q:1modhalf` (`arXiv:2307.13257v1`, Section 4, lines 869–871): for all $b \ge 1$ and
$m \in \mathbb{N}$, is $f(n, 2b - 1, b m + 1) = (m + 1) n + O_{b, m}(1)$? -/
def QuestionOddDimIntegral : Prop :=
  ∀ b m : ℕ, 1 ≤ b → ∃ C : ℝ, ∀ n : ℕ,
    |(coverNum n (2 * b - 1) (b * m + 1) : ℝ) - ((m : ℝ) + 1) * (n : ℝ)| ≤ C

/-- Definitional unfolding of `QuestionOddDimIntegral`. -/
lemma questionOddDimIntegral_def :
    QuestionOddDimIntegral ↔
      ∀ b m : ℕ, 1 ≤ b → ∃ C : ℝ, ∀ n : ℕ,
        |(coverNum n (2 * b - 1) (b * m + 1) : ℝ) - ((m : ℝ) + 1) * (n : ℝ)| ≤ C := by
  rfl

/-- Conjecture `c:constantexists` (`arXiv:2307.13257v1`, Section 4, lines 874–879): for all
$d, k \ge 1$, there exists a constant $C_{d,k}$ such that
$f(n, d, k) = C_{d,k} n + O_{d,k}(1)$. -/
def ConjectureLinearExists : Prop :=
  ∀ d k : ℕ, 1 ≤ d → 1 ≤ k → ∃ C_dk C : ℝ, ∀ n : ℕ,
    |(coverNum n d k : ℝ) - C_dk * (n : ℝ)| ≤ C

/-- Definitional unfolding of `ConjectureLinearExists`. -/
lemma conjectureLinearExists_def :
    ConjectureLinearExists ↔
      ∀ d k : ℕ, 1 ≤ d → 1 ≤ k → ∃ C_dk C : ℝ, ∀ n : ℕ,
        |(coverNum n d k : ℝ) - C_dk * (n : ℝ)| ≤ C := by
  rfl

/-- Question `q:conditional1` (`arXiv:2307.13257v1`, Section 4, lines 881–883): given linear slopes
$C_{d,k}$, does $C_{d,k} = \frac{2k}{d + 1} + O_d(1)$ hold for all $d \ge 1$? -/
def QuestionSlopeAsymptotic (C_dk : ℕ → ℕ → ℝ) : Prop :=
  ∀ d ≥ 1, ∃ M : ℝ, ∀ k ≥ 1, |C_dk d k - 2 * (k : ℝ) / ((d : ℝ) + 1)| ≤ M

/-- Definitional unfolding of `QuestionSlopeAsymptotic`. -/
lemma questionSlopeAsymptotic_def (C_dk : ℕ → ℕ → ℝ) :
    QuestionSlopeAsymptotic C_dk ↔
      ∀ d ≥ 1, ∃ M : ℝ, ∀ k ≥ 1, |C_dk d k - 2 * (k : ℝ) / ((d : ℝ) + 1)| ≤ M := by
  rfl

/-- Question `q:conditional2` (`arXiv:2307.13257v1`, Section 4, lines 884–886): given linear slopes
$C_{d,k}$, does $C_{d, k + (d + 1)} \ge C_{d, k} + 2$ hold for all $d, k \ge 1$? -/
def QuestionSlopeShift (C_dk : ℕ → ℕ → ℝ) : Prop :=
  ∀ d k : ℕ, 1 ≤ d → 1 ≤ k → C_dk d k + 2 ≤ C_dk d (k + (d + 1))

/-- Definitional unfolding of `QuestionSlopeShift`. -/
lemma questionSlopeShift_def (C_dk : ℕ → ℕ → ℝ) :
    QuestionSlopeShift C_dk ↔
      ∀ d k : ℕ, 1 ≤ d → 1 ≤ k → C_dk d k + 2 ≤ C_dk d (k + (d + 1)) := by
  rfl

/-- Conjecture `megaconjecture` (`arXiv:2307.13257v1`, Section 4, lines 892–899): for all
$d, k \ge 1$, the standard-hyperplane upper-bound slope `upboundSlope d k` from Proposition
`upboundall` is asymptotically optimal, i.e., $f(n, d, k) = C_{d,k} n + O_{d,k}(1)$. -/
def MegaConjecture : Prop :=
  ∀ d k : ℕ, 1 ≤ d → 1 ≤ k → ∃ C : ℝ, ∀ n : ℕ,
    |(coverNum n d k : ℝ) - upboundSlope d k * (n : ℝ)| ≤ C

/-- Definitional unfolding of `MegaConjecture`. -/
lemma megaConjecture_def :
    MegaConjecture ↔
      ∀ d k : ℕ, 1 ≤ d → 1 ≤ k → ∃ C : ℝ, ∀ n : ℕ,
        |(coverNum n d k : ℝ) - upboundSlope d k * (n : ℝ)| ≤ C := by
  rfl

/-! ### 2. Closed-Form Evaluations of `upboundSlope` -/

/-- Closed-form evaluation of `upboundSlope 3 k` for $k \ge 1$: it equals $(k + 1) / 2$ for odd $k$
and $k (k + 2) / (2 (k + 1))$ for even $k$. -/
lemma upboundSlope_three {k : ℕ} (hk : 1 ≤ k) :
    upboundSlope 3 k =
      if Odd k then ((k : ℝ) + 1) / 2
      else (k : ℝ) * ((k : ℝ) + 2) / (2 * ((k : ℝ) + 1)) := by
  by_cases hodd : Odd k
  · simp only [hodd, ↓reduceIte]
    obtain ⟨q, rfl⟩ := hodd
    rw [upboundSlope_odd (d := 3) (q := q) (r := 1) ⟨1, rfl⟩ (by omega) (by omega) (by omega)]
    push_cast; ring
  · simp only [hodd, ↓reduceIte]
    obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hodd
    let q := m - 1
    have hmq : m + m = ((3 + 1) / 2) * q + 2 := by omega
    rw [upboundSlope_odd (d := 3) (q := q) (r := 2) ⟨1, rfl⟩ (by omega) (by omega) hmq]
    have hmR : (m : ℝ) = (q : ℝ) + 1 := by exact_mod_cast (show m = q + 1 by omega)
    have h1 : (((3 : ℕ) : ℝ) + 1) * ((q : ℝ) + 2) / 2 - (((2 : ℕ) : ℝ) - 1) =
        2 * (q : ℝ) + 3 := by push_cast; ring
    have h2 : 2 * (((m + m : ℕ) : ℝ) + 1) = 2 * (2 * (q : ℝ) + 3) := by
      push_cast; rw [hmR]; ring
    have hden : 2 * (q : ℝ) + 3 ≠ 0 := by positivity
    rw [h1, h2]; push_cast; rw [hmR]; field_simp [hden]; ring

/-- Closed-form evaluation of `upboundSlope` on the odd-dimensional integral family
$d = 2b - 1$, $k = b m + 1$ ($b \ge 1$): `upboundSlope (2 * b - 1) (b * m + 1) = m + 1`. -/
lemma upboundSlope_oddDimIntegral {b : ℕ} (hb : 1 ≤ b) (m : ℕ) :
    upboundSlope (2 * b - 1) (b * m + 1) = (m : ℝ) + 1 := by
  have hd_odd : Odd (2 * b - 1) := ⟨b - 1, by omega⟩
  have hh : (2 * b - 1 + 1) / 2 = b := by omega
  rw [upboundSlope_odd (d := 2 * b - 1) (q := m) (r := 1) hd_odd (by omega) (by omega)
    (by rw [hh])]
  simp

/-! ### 3. Uniform Asymptotic Distance Bound for `upboundSlope` -/

private lemma nat_divmod_pos {m k : ℕ} (hm : 0 < m) (hk : 1 ≤ k) :
    ∃ q r : ℕ, 1 ≤ r ∧ r ≤ m ∧ k = m * q + r := by
  refine ⟨(k - 1) / m, (k - 1) % m + 1, by omega, ?_, ?_⟩
  · have := Nat.mod_lt (k - 1) hm; omega
  · have := Nat.div_add_mod (k - 1) m; omega

/-- Uniform distance bound between the canonical slope `upboundSlope d k` and $2k / (d + 1)$:
for all $d \ge 1$ and $k \ge 1$, $|C_{d,k} - 2k / (d + 1)| \le 2$. -/
theorem abs_upboundSlope_sub_two_mul_div_le {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    |upboundSlope d k - 2 * (k : ℝ) / ((d : ℝ) + 1)| ≤ 2 := by
  rw [abs_le]
  rcases Nat.even_or_odd d with hdeven | hdodd
  · obtain ⟨m, rfl⟩ := hdeven
    obtain ⟨q, r, hr1, hr2, hk_eq⟩ := nat_divmod_pos (show 0 < m + m + 1 by omega) hk
    have hkR : (k : ℝ) = ((m + m : ℕ) + 1 : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hk_eq
    have hd1_pos : (0 : ℝ) < ((m + m : ℕ) : ℝ) + 1 := by positivity
    have h2k_eq : 2 * (k : ℝ) / (((m + m : ℕ) : ℝ) + 1) =
        2 * (q : ℝ) + 2 * (r : ℝ) / (((m + m : ℕ) : ℝ) + 1) := by
      rw [hkR]; field_simp [hd1_pos.ne']
    have hrR1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hrR2 : (r : ℝ) ≤ ((m + m : ℕ) : ℝ) + 1 := by exact_mod_cast hr2
    have hfrac_le : 2 * (r : ℝ) / (((m + m : ℕ) : ℝ) + 1) ≤ 2 := by
      rw [div_le_iff₀ hd1_pos]; linarith
    have hdR : ((m + m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    by_cases hle : r ≤ (m + m) / 2 + 1
    · rw [upboundSlope_even_le hd ⟨m, rfl⟩ hr1 hle hk_eq]
      have hrm : (r : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (show r ≤ m + 1 by omega)
      set M : ℝ := (((m + m : ℕ) : ℝ) + 1) * ((q : ℝ) + 1) - ((r : ℝ) - 1)
      have hM_pos : 0 < M := by dsimp only [M]; rw [hdR]; nlinarith
      have hterm_nonneg : 0 ≤ (2 * (q : ℝ) + 1) * (((r : ℝ) - 1) / M) := by
        have : 0 ≤ (r : ℝ) - 1 := by linarith
        positivity
      have hterm_le : (2 * (q : ℝ) + 1) * (((r : ℝ) - 1) / M) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one hM_pos]; dsimp only [M]; rw [hdR]; nlinarith
      have hslope_eq : (2 * (q : ℝ) + 1) * (1 + ((r : ℝ) - 1) / M) =
          (2 * (q : ℝ) + 1) + (2 * (q : ℝ) + 1) * (((r : ℝ) - 1) / M) := by ring
      have hfrac_nonneg : 0 ≤ 2 * (r : ℝ) / (((m + m : ℕ) : ℝ) + 1) := by positivity
      rw [hslope_eq, h2k_eq]; constructor <;> linarith
    · have hgt : (m + m) / 2 + 1 < r := by omega
      rw [upboundSlope_even_gt hd ⟨m, rfl⟩ hgt hr2 hk_eq]
      have hrm : (m : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast (show m + 2 ≤ r by omega)
      set s : ℝ := ((m + m : ℕ) : ℝ) + 2 - (r : ℝ)
      set M : ℝ := (((m + m : ℕ) : ℝ) + 1) * ((q : ℝ) + 1) + s
      have hs_pos : 0 < s := by dsimp only [s]; linarith
      have hs_le_m : s ≤ (m : ℝ) := by dsimp only [s]; rw [hdR]; linarith
      have hM_pos : 0 < M := by dsimp only [M]; positivity
      have hterm_nonneg : 0 ≤ (2 * (q : ℝ) + 3) * (s / M) := by positivity
      have hterm_le : (2 * (q : ℝ) + 3) * (s / M) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one hM_pos]; dsimp only [M]; rw [hdR]; nlinarith
      have hslope_eq : (2 * (q : ℝ) + 3) * (1 - s / M) =
          (2 * (q : ℝ) + 3) - (2 * (q : ℝ) + 3) * (s / M) := by ring
      have hfrac_ge : 1 ≤ 2 * (r : ℝ) / (((m + m : ℕ) : ℝ) + 1) := by
        rw [le_div_iff₀ hd1_pos, hdR]; linarith
      rw [hslope_eq, h2k_eq]; constructor <;> linarith
  · obtain ⟨m, rfl⟩ := hdodd
    obtain ⟨q, r, hr1, hr2, hk_m⟩ := nat_divmod_pos (show 0 < m + 1 by omega) hk
    have hh : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [upboundSlope_odd ⟨m, rfl⟩ hr1 (by omega) (by rw [hh]; exact hk_m)]
    have hkR : (k : ℝ) = ((m : ℝ) + 1) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hk_m
    have hdR : (((2 * m + 1 : ℕ) : ℝ) + 1) = 2 * ((m : ℝ) + 1) := by push_cast; ring
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2k_eq : 2 * (k : ℝ) / (((2 * m + 1 : ℕ) : ℝ) + 1) =
        (q : ℝ) + (r : ℝ) / ((m : ℝ) + 1) := by
      rw [hkR, hdR]; field_simp [hm1_pos.ne']
    have hrR1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hrR2 : (r : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hr2
    have hfrac_nonneg : 0 ≤ (r : ℝ) / ((m : ℝ) + 1) := by positivity
    have hfrac_le : (r : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_one hm1_pos).mpr hrR2
    set M : ℝ := (((2 * m + 1 : ℕ) : ℝ) + 1) * ((q : ℝ) + 2) / 2 - ((r : ℝ) - 1)
    have hM_eq : M = ((m : ℝ) + 1) * ((q : ℝ) + 2) - ((r : ℝ) - 1) := by
      dsimp only [M]; rw [hdR]; ring
    have hM_pos : 0 < M := by rw [hM_eq]; nlinarith
    have hterm_nonneg : 0 ≤ ((q : ℝ) + 1) * (((r : ℝ) - 1) / M) := by
      have : 0 ≤ (r : ℝ) - 1 := by linarith
      positivity
    have hterm_le : ((q : ℝ) + 1) * (((r : ℝ) - 1) / M) ≤ 1 := by
      rw [← mul_div_assoc, div_le_one hM_pos, hM_eq]; nlinarith
    have hslope_eq : ((q : ℝ) + 1) * (1 + ((r : ℝ) - 1) / M) =
        ((q : ℝ) + 1) + ((q : ℝ) + 1) * (((r : ℝ) - 1) / M) := by ring
    rw [hslope_eq, h2k_eq]; constructor <;> linarith

/-! ### 4. Implications Claimed in Section 4 (`arXiv:2307.13257v1`, lines 853 and 890) -/

/-- Section 4 implication 1 (`arXiv:2307.13257v1`, line 890): Conjecture `megaconjecture` implies
Conjecture `c:d=3`. -/
theorem megaConjecture_implies_dimThree : MegaConjecture → ConjectureDimThree := by
  intro h k hk
  rw [← upboundSlope_three hk]
  exact h 3 k (by omega) hk

/-- Section 4 implication 2 (`arXiv:2307.13257v1`, line 890): Conjecture `megaconjecture` implies
Question `q:1modhalf`. -/
theorem megaConjecture_implies_oddDimIntegral : MegaConjecture → QuestionOddDimIntegral := by
  intro h b m hb
  rw [← upboundSlope_oddDimIntegral hb m]
  exact h (2 * b - 1) (b * m + 1) (by omega) (by omega)

/-- The $d = 5$ ($b = 3$) special case explicitly highlighted in Question `q:1modhalf`
(`arXiv:2307.13257v1`, line 870): `QuestionOddDimIntegral` gives
$f(n, 5, 3m + 1) = (m + 1) n + O_m(1)$ for every $m \in \mathbb{N}$. -/
theorem questionOddDimIntegral_five (h : QuestionOddDimIntegral) (m : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, |(coverNum n 5 (3 * m + 1) : ℝ) - ((m : ℝ) + 1) * (n : ℝ)| ≤ C :=
  h 3 m (by omega)

/-- Section 4 implication 3 (`arXiv:2307.13257v1`, line 890): Conjecture `megaconjecture` implies
Conjecture `c:constantexists`. -/
theorem megaConjecture_implies_linearExists : MegaConjecture → ConjectureLinearExists :=
  fun h d k hd hk ↦ ⟨upboundSlope d k, h d k hd hk⟩

/-- Section 4 implication 4 (`arXiv:2307.13257v1`, line 890): the canonical slope `upboundSlope`
answers Question `q:conditional1` affirmatively, with uniform error bound $M = 2$. -/
theorem upboundSlope_asymptotic : QuestionSlopeAsymptotic upboundSlope :=
  fun _ hd ↦ ⟨2, fun _ hk ↦ abs_upboundSlope_sub_two_mul_div_le hd hk⟩

/-- Section 4 implication 5 (`arXiv:2307.13257v1`, line 890): the canonical slope `upboundSlope`
answers Question `q:conditional2` affirmatively, i.e.,
$C_{d, k + (d + 1)} \ge C_{d, k} + 2$ for all $d, k \ge 1$. -/
theorem upboundSlope_shift : QuestionSlopeShift upboundSlope := by
  intro d k hd hk
  rw [← sub_nonneg]
  rcases Nat.even_or_odd d with hdeven | hdodd
  · obtain ⟨m, rfl⟩ := hdeven
    obtain ⟨q, r, hr1, hr2, hk_eq⟩ := nat_divmod_pos (show 0 < m + m + 1 by omega) hk
    have hk_shift : k + (m + m + 1) = (m + m + 1) * (q + 1) + r := by rw [hk_eq]; ring
    have hdR : ((m + m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    have hrR1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hrR2 : (r : ℝ) ≤ ((m + m : ℕ) : ℝ) + 1 := by exact_mod_cast hr2
    by_cases hle : r ≤ (m + m) / 2 + 1
    · rw [upboundSlope_even_le hd ⟨m, rfl⟩ hr1 hle hk_shift,
        upboundSlope_even_le hd ⟨m, rfl⟩ hr1 hle hk_eq]
      have hrm : (r : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (show r ≤ m + 1 by omega)
      set M : ℝ := (((m + m : ℕ) : ℝ) + 1) * ((q : ℝ) + 1) - ((r : ℝ) - 1)
      set M' : ℝ := (((m + m : ℕ) : ℝ) + 1) * (((q + 1 : ℕ) : ℝ) + 1) - ((r : ℝ) - 1)
      have hM_pos : 0 < M := by dsimp only [M]; rw [hdR]; nlinarith
      have hM'_pos : 0 < M' := by dsimp only [M']; rw [hdR]; push_cast; nlinarith
      have hdiff : (2 * ((q + 1 : ℕ) : ℝ) + 1) * (1 + ((r : ℝ) - 1) / M') -
          ((2 * (q : ℝ) + 1) * (1 + ((r : ℝ) - 1) / M) + 2) =
          ((r : ℝ) - 1) * ((((m + m : ℕ) : ℝ) + 1) - 2 * ((r : ℝ) - 1)) / (M * M') := by
        have hM_ne : M ≠ 0 := hM_pos.ne'; have hM'_ne : M' ≠ 0 := hM'_pos.ne'
        field_simp; dsimp only [M, M']; push_cast; ring
      rw [hdiff]
      have hnum1 : 0 ≤ (r : ℝ) - 1 := by linarith
      have hnum2 : 0 ≤ (((m + m : ℕ) : ℝ) + 1) - 2 * ((r : ℝ) - 1) := by rw [hdR]; linarith
      positivity
    · have hgt : (m + m) / 2 + 1 < r := by omega
      rw [upboundSlope_even_gt hd ⟨m, rfl⟩ hgt hr2 hk_shift,
        upboundSlope_even_gt hd ⟨m, rfl⟩ hgt hr2 hk_eq]
      have hrm : (m : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast (show m + 2 ≤ r by omega)
      set s : ℝ := ((m + m : ℕ) : ℝ) + 2 - (r : ℝ)
      set M : ℝ := (((m + m : ℕ) : ℝ) + 1) * ((q : ℝ) + 1) + s
      set M' : ℝ := (((m + m : ℕ) : ℝ) + 1) * (((q + 1 : ℕ) : ℝ) + 1) + s
      have hs_pos : 0 < s := by dsimp only [s]; linarith
      have hM_pos : 0 < M := by dsimp only [M]; positivity
      have hM'_pos : 0 < M' := by dsimp only [M']; positivity
      have hdiff : (2 * ((q + 1 : ℕ) : ℝ) + 3) * (1 - s / M') -
          ((2 * (q : ℝ) + 3) * (1 - s / M) + 2) =
          s * ((((m + m : ℕ) : ℝ) + 1) - 2 * s) / (M * M') := by
        have hM_ne : M ≠ 0 := hM_pos.ne'; have hM'_ne : M' ≠ 0 := hM'_pos.ne'
        field_simp; dsimp only [M, M']; push_cast; ring
      rw [hdiff]
      have hnum : 0 ≤ (((m + m : ℕ) : ℝ) + 1) - 2 * s := by dsimp only [s]; rw [hdR]; linarith
      positivity
  · obtain ⟨m, rfl⟩ := hdodd
    obtain ⟨q, r, hr1, hr2, hk_m⟩ := nat_divmod_pos (show 0 < m + 1 by omega) hk
    have hh : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have hk_shift : k + (2 * m + 1 + 1) = ((2 * m + 1 + 1) / 2) * (q + 2) + r := by
      rw [hh, hk_m]; ring
    rw [upboundSlope_odd ⟨m, rfl⟩ hr1 (by omega) hk_shift,
      upboundSlope_odd ⟨m, rfl⟩ hr1 (by omega) (by rw [hh]; exact hk_m)]
    have hdR : (((2 * m + 1 : ℕ) : ℝ) + 1) = 2 * ((m : ℝ) + 1) := by push_cast; ring
    have hrR1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hrR2 : (r : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hr2
    set M : ℝ := (((2 * m + 1 : ℕ) : ℝ) + 1) * ((q : ℝ) + 2) / 2 - ((r : ℝ) - 1)
    set M' : ℝ := (((2 * m + 1 : ℕ) : ℝ) + 1) * (((q + 2 : ℕ) : ℝ) + 2) / 2 - ((r : ℝ) - 1)
    have hM_eq : M = ((m : ℝ) + 1) * ((q : ℝ) + 2) - ((r : ℝ) - 1) := by
      dsimp only [M]; rw [hdR]; ring
    have hM'_eq : M' = ((m : ℝ) + 1) * ((q : ℝ) + 4) - ((r : ℝ) - 1) := by
      dsimp only [M']; rw [hdR]; push_cast; ring
    have hM_pos : 0 < M := by rw [hM_eq]; nlinarith
    have hM'_pos : 0 < M' := by rw [hM'_eq]; nlinarith
    have hdiff : (((q + 2 : ℕ) : ℝ) + 1) * (1 + ((r : ℝ) - 1) / M') -
        (((q : ℝ) + 1) * (1 + ((r : ℝ) - 1) / M) + 2) =
        ((r : ℝ) - 1) * (2 * (((m : ℝ) + 1) - ((r : ℝ) - 1))) / (M * M') := by
      have hM_ne : M ≠ 0 := hM_pos.ne'; have hM'_ne : M' ≠ 0 := hM'_pos.ne'
      field_simp; rw [hM_eq, hM'_eq]; push_cast; ring
    rw [hdiff]
    have hnum1 : 0 ≤ (r : ℝ) - 1 := by linarith
    have hnum2 : 0 ≤ ((m : ℝ) + 1) - ((r : ℝ) - 1) := by linarith
    positivity

/-- Implication noted at line 853 of `arXiv:2307.13257v1`: combined with Proposition `upper`
(`prop_upper_cover`), a positive answer to Question `q:cdkfractionalnew` (`QuestionFractionalLower`)
for $d = 2$ establishes Conjecture `duality` (`ConjectureDuality`). -/
theorem questionFractionalLower_implies_duality
    (hlower : QuestionFractionalLower) : ConjectureDuality := by
  intro k hk
  obtain ⟨C, hC⟩ := prop_upper_cover hk
  refine ⟨max C 0, fun n ↦ ?_⟩
  rw [abs_le]
  have h1 := hlower n 2 k (by omega)
  have h2 := hC n
  constructor <;> linarith [le_max_left C 0, le_max_right C 0]

end

end Papers.arxiv_2307_13257
