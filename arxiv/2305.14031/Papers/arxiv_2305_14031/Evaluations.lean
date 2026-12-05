module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Lu Yan, "Generating functions
   of multiple $t$-star values of general level", arXiv:2305.14031,
   https://arxiv.org/abs/2305.14031, DOI: https://doi.org/10.1016/j.aam.2025.102853. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14031.Defs
public import Papers.arxiv_2305_14031.InterpolatedValues
public import Papers.arxiv_2305_14031.MainGenerating

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Evaluations of Multiple $t$-Star Values of General Level (Section 4)

This module proves Theorem 4.2 and all seven specialization corollaries (Corollaries 4.3–4.9)
from Section 4 of Li and Yan's *Generating functions of multiple $t$-star values of general level*
(`arXiv:2305.14031`, `main.tex:653-737`):
* **Theorem 4.2** (`theorem_4_2`, `main.tex:653-671`): expression of
  $t_{N,a}^\star(\{2\}^{b_0}, c_1, \{2\}^{b_1}, \ldots, c_d, \{2\}^{b_d})$ in terms of
  interpolated alternating multiple $t$-half values $\widetilde{t}_{N,a}^{1/2}$ under the sharp
  convergence condition $d \ge 1 \lor b_0 \ge 1 \lor a < N$;
* **Corollary 4.3** (`corollary_4_3`, `main.tex:675-685`):
  specialization $N = 2, a = 1$ expressing Hoffman's $t^\star$ in terms of $t^{1/2}$
  (unconditional for all $d, b_0, \dots, b_d \ge 0$);
* **Corollary 4.4** (`corollary_4_4`, `main.tex:690-695`): $d = 0$ evaluation
  $t_{N,a}^\star(\{2\}^b) = \frac{2N}{B(a/N,a/N)} \widetilde{t}_{N,a}(\overline{2b+1})$ for
  $b \ge 1 \lor a < N$;
* **Corollary 4.5** (`corollary_4_5`, `main.tex:698-703`): all $c_i = 1$;
* **Corollary 4.6** (`corollary_4_6`, `main.tex:705-710`): all $c_i = 3$;
* **Corollary 4.7** (`corollary_4_7`, `main.tex:712-719`): all $c_i \ge 3$;
* **Corollary 4.8** (`corollary_4_8`, `main.tex:723-729`): alternating $(c_1, \dots, c_{2d}) =
  (\{3, 1\}^d)$;
* **Corollary 4.9** (`corollary_4_9`, `main.tex:731-737`): alternating $(c_1, \dots, c_{2d}) =
  (\{1, 3\}^d)$.

## Main declarations

- `theorem_4_2`
- `corollary_4_3`, `corollary_4_4`, `corollary_4_5`, `corollary_4_6`, `corollary_4_7`,
  `corollary_4_8`, `corollary_4_9`
-/

@[expose] public section

namespace Papers.arxiv_2305_14031

open Filter Finset Topology MultipleZeta

/-! ### Helper Lemmas -/

private theorem signedIndex_ext {x y : SignedIndex} (habs : x.abs = y.abs) (hsgn : x.sgn = y.sgn) :
    x = y := by
  cases x with
  | pos s =>
    cases y with
    | pos t =>
      simp only [SignedIndex.pos_abs] at habs
      exact congrArg SignedIndex.pos (Subtype.ext habs)
    | neg t =>
      simp only [SignedIndex.pos_sgn, SignedIndex.neg_sgn] at hsgn
      norm_num at hsgn
  | neg s =>
    cases y with
    | pos t =>
      simp only [SignedIndex.neg_sgn, SignedIndex.pos_sgn] at hsgn
      norm_num at hsgn
    | neg t =>
      simp only [SignedIndex.neg_abs] at habs
      exact congrArg SignedIndex.neg (Subtype.ext habs)

private theorem beta_half_half :
    ProbabilityTheory.beta ((1 : ℝ) / 2) ((1 : ℝ) / 2) = Real.pi := by
  rw [ProbabilityTheory.beta, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.Gamma_one,
    div_one, Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le]

private theorem flatMap_singleton_finRange {n : ℕ} {α : Type*} (f : Fin n → α) :
    (List.finRange n).flatMap (fun i => [f i]) = List.ofFn f := by
  have h : ∀ l : List (Fin n), l.flatMap (fun i => [f i]) = l.map f := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [h, List.ofFn_eq_map]

private theorem thm42Index_eq_ofFn_of_le_three {d : ℕ} {c : Fin d → ℕ} (hc3 : ∀ i, c i ≤ 3)
    (b : Fin (d + 1) → ℕ) :
    thm42Index c b = List.ofFn (fun i : Fin (d + 1) => thm42Head c b i) := by
  rw [thm42Index_def]
  have hblk : thm42Block c b = fun i => [thm42Head c b i] := by
    funext i
    rw [thm42Block_def]
    split_ifs with h
    · have h0 : c ⟨i.1, h⟩ - 3 = 0 := by have := hc3 ⟨i.1, h⟩; omega
      rw [h0, List.replicate_zero]
    · rfl
  rw [hblk]
  exact flatMap_singleton_finRange _

/-! ### Theorem 4.2 (`main.tex:653-671`) -/

/-- **Theorem 4.2** (`main.tex:653-671`):
for $1 \le a \le N$, $d \in \mathbb{N}_0$, $c_1, \ldots, c_d \in \mathbb{N} \setminus \{2\}$,
$b_0, \ldots, b_d \in \mathbb{N}_0$ with $c_1 \ge 3$ if $b_0 = 0$ and $d \ge 1$, and under the
sharp convergence condition $d \ge 1 \lor b_0 \ge 1 \lor a < N$:
$$t_{N,a}^\star(\{2\}^{b_0}, c_1, \{2\}^{b_1}, \ldots, c_d, \{2\}^{b_d})
  = \frac{N \cdot 2^{|\boldsymbol{c}| + 1 + 2\delta(\boldsymbol{c}) - 2d}}{B(a/N, a/N)}
    \widetilde{t}_{N,a}^{1/2}(\mathrm{thm42Index}(\boldsymbol{c}, \boldsymbol{b})).$$
(At $d = 0, b_0 = 0, a = N$, the underlying series diverges; see `Errata.lean`.) -/
theorem theorem_4_2 {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) {d : ℕ}
    (c : Fin d → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2) (b : Fin (d + 1) → ℕ)
    (hbc : ∀ h : 0 < d, b 0 = 0 → 3 ≤ c ⟨0, h⟩) (hconv : 1 ≤ d ∨ 1 ≤ b 0 ∨ a < N) :
    tStarLevelN N a (twoBlockList c b) =
      ((N : ℝ) * (2 : ℝ) ^ ((∑ i : Fin d, c i) + 1 + 2 * (∑ i : Fin d, delta (c i)) - 2 * d) /
        ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)) *
      interpAltTVal N a (1 / 2) (thm42Index c b) := by
  have h1 := theorem_3_5_general ha haN c hc b hbc hconv
  have h2 := tendsto_interpAltTValFinite_thm42Index ha haN hc b hbc hconv
  set E := (∑ i : Fin d, c i) + 1 + 2 * (∑ i : Fin d, delta (c i)) - 2 * d
  have h2' :
      Tendsto (fun K : ℕ =>
        ((N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)) *
          ∑ k₀ ∈ Finset.range (K + 1), tildeDCoef N a c b k₀)
        atTop
        (𝓝 (((N : ℝ) * (2 : ℝ) ^ E / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)) *
          interpAltTVal N a (1 / 2) (thm42Index c b))) := by
    have hmul := h2.const_mul
      ((N : ℝ) * (2 : ℝ) ^ E / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N))
    refine hmul.congr fun K => ?_
    rw [sum_tildeDCoef_eq_two_pow_mul_interpAltTValFinite N a K hc b]
    ring
  exact tendsto_nhds_unique h1 h2'

/-! ### Corollary 4.3 (`main.tex:675-685`) -/

/-- **Corollary 4.3** (`main.tex:675-685`):
setting $N = 2, a = 1$ in Theorem 4.2 recovers the Li–Yan formula for Hoffman's multiple $t$-star
values unconditionally for all $d, b_0, \ldots, b_d \in \mathbb{N}_0$ and
$c_1, \ldots, c_d \in \mathbb{N} \setminus \{2\}$ with $c_1 \ge 3$ if $b_0 = 0$ and $d \ge 1$:
$$t^\star(\{2\}^{b_0}, c_1, \{2\}^{b_1}, \ldots, c_d, \{2\}^{b_d})
  = -\frac{2^{|\boldsymbol{c}| + 2 + 2\delta(\boldsymbol{c}) - 2d}}{\pi}
    t^{1/2}(\mathrm{thm42Index}(\boldsymbol{c}, \boldsymbol{b})).$$ -/
theorem corollary_4_3 {d : ℕ} (c : Fin d → ℕ) (hc : ∀ i, 1 ≤ c i ∧ c i ≠ 2)
    (b : Fin (d + 1) → ℕ) (hbc : ∀ h : 0 < d, b 0 = 0 → 3 ≤ c ⟨0, h⟩) :
    tStarLevelN 2 1 (twoBlockList c b) =
      -((2 : ℝ) ^ ((∑ i : Fin d, c i) + 2 + 2 * (∑ i : Fin d, delta (c i)) - 2 * d) / Real.pi) *
        interpAltHoffmanT (1 / 2) (thm42Index c b) := by
  have hthm := theorem_4_2 (N := 2) (a := 1) le_rfl (by omega) c hc b hbc
    (Or.inr (Or.inr (by omega)))
  rw [hthm, interpAltHoffmanT_thm42Index hc b hbc]
  have hb : ProbabilityTheory.beta (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))
      (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = Real.pi := by
    simpa using beta_half_half
  rw [hb]
  have hge : 2 * d ≤ (∑ i : Fin d, c i) + 2 * (∑ i : Fin d, delta (c i)) := by
    have hitem : ∀ i : Fin d, 2 ≤ c i + 2 * delta (c i) := fun i => by
      have h1 := (hc i).1
      have h2 := (hc i).2
      by_cases hci : c i = 1
      · simp [hci]
      · have : 3 ≤ c i := by omega
        omega
    calc
      2 * d = ∑ _i : Fin d, 2 := by simp [mul_comm]
      _ ≤ ∑ i : Fin d, (c i + 2 * delta (c i)) := Finset.sum_le_sum fun i _ => hitem i
      _ = (∑ i : Fin d, c i) + 2 * (∑ i : Fin d, delta (c i)) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hexp : (∑ i : Fin d, c i) + 2 + 2 * (∑ i : Fin d, delta (c i)) - 2 * d =
      ((∑ i : Fin d, c i) + 1 + 2 * (∑ i : Fin d, delta (c i)) - 2 * d) + 1 := by omega
  rw [hexp, pow_succ]
  push_cast
  ring

/-! ### Corollary 4.4 (`main.tex:690-695`) -/

/-- **Corollary 4.4** (`main.tex:690-695`): setting $d = 0$ in Theorem 4.2 gives
$$t_{N,a}^\star(\{2\}^b) = \frac{2 N}{B(a/N, a/N)} \widetilde{t}_{N,a}(\overline{2b + 1})$$
under the sharp condition $b \ge 1 \lor a < N$. (At $b = 0, a = N$, the series diverges; see
`Errata.lean`.) -/
theorem corollary_4_4 {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) (b : ℕ) (hconv : 1 ≤ b ∨ a < N) :
    tStarLevelN N a (List.replicate b 2) =
      (2 * (N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)) *
        altTVal N a [SignedIndex.ofNeg (by omega : 1 ≤ 2 * b + 1)] := by
  have hthm := theorem_4_2 ha haN (Fin.elim0 : Fin 0 → ℕ) (fun i => i.elim0) (fun _ => b)
    (fun h => (Nat.not_lt_zero 0 h).elim) (Or.inr hconv)
  rw [twoBlockList_zero, thm42Index_d_zero, interpAltTVal_singleton] at hthm
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, zero_add, Nat.sub_zero,
    pow_one] at hthm
  rw [hthm]
  ring

/-! ### Corollary 4.5 (`main.tex:698-703`) -/

/-- **Corollary 4.5** (`main.tex:698-703`): setting $c_1 = \cdots = c_d = 1$ in Theorem 4.2 for
$d \ge 1$ and $b_0 \ge 1$ yields
$$t_{N,a}^\star(\{2\}^{b_0}, 1, \{2\}^{b_1}, \ldots, 1, \{2\}^{b_d})
  = \frac{2^{d+1} N}{B(a/N, a/N)}
    \widetilde{t}_{N,a}^{1/2}(2b_0 + 1, 2b_1 + 1, \ldots, 2b_{d-1} + 1, \overline{2b_d + 1}).$$ -/
theorem corollary_4_5 {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) {d : ℕ} (hd : 1 ≤ d)
    (b : Fin (d + 1) → ℕ) (hb0 : 1 ≤ b 0) :
    tStarLevelN N a (twoBlockList (fun _ : Fin d => 1) b) =
      ((2 : ℝ) ^ (d + 1) * (N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)) *
        interpAltTVal N a (1 / 2) (List.ofFn fun i : Fin (d + 1) =>
          if i = Fin.last d then SignedIndex.ofNeg (by omega : 1 ≤ 2 * b i + 1)
          else SignedIndex.ofPos (by omega : 1 ≤ 2 * b i + 1)) := by
  let c : Fin d → ℕ := fun _ => 1
  have hc : ∀ i : Fin d, 1 ≤ c i ∧ c i ≠ 2 := fun _ => ⟨le_rfl, by decide⟩
  have hbc : ∀ h : 0 < d, b 0 = 0 → 3 ≤ c ⟨0, h⟩ := fun _ h0 => by omega
  have hthm := theorem_4_2 ha haN c hc b hbc (Or.inl hd)
  have hexp : (∑ i : Fin d, c i) + 1 + 2 * (∑ i : Fin d, delta (c i)) - 2 * d = d + 1 := by
    simp only [c, delta_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
    omega
  have hidx : thm42Index c b = List.ofFn (fun i : Fin (d + 1) =>
      if i = Fin.last d then SignedIndex.ofNeg (by omega : 1 ≤ 2 * b i + 1)
      else SignedIndex.ofPos (by omega : 1 ≤ 2 * b i + 1)) := by
    rw [thm42Index_eq_ofFn_of_le_three (fun _ => by dsimp only [c]; omega)]
    congr 1; funext i
    have hdelta : deltaIdx c i = if i = Fin.last d then 3 else 2 := by
      cases d with
      | zero => omega
      | succ d' =>
        by_cases hl : i = Fin.last (d' + 1)
        · rw [ite_eq_left hl, hl, deltaIdx_last_of_succ]; simp [c]
        · rw [ite_eq_right hl]
          by_cases h0 : i = 0
          · rw [h0, deltaIdx_zero_of_succ]; simp [c]
          · have hi1 : 0 < i.1 := Nat.pos_of_ne_zero fun h => h0 (Fin.ext h)
            have hid : i.1 < d' + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2)
              fun h => hl (Fin.ext h)
            have hm : i = (⟨i.1 - 1, by omega⟩ : Fin d').succ.castSucc := by
              ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
            rw [hm, deltaIdx_def]
            have h1 : cExt c (⟨i.1 - 1, by omega⟩ : Fin d').succ.castSucc.castSucc = 1 := by
              have : (⟨i.1 - 1, by omega⟩ : Fin d').succ.castSucc.castSucc =
                (⟨i.1 - 1, by omega⟩ : Fin (d' + 1)).succ.castSucc := by ext; simp
              rw [this, cExt_succ_castSucc]
            have h2 : cExt c (⟨i.1 - 1, by omega⟩ : Fin d').succ.castSucc.succ = 1 := by
              have : (⟨i.1 - 1, by omega⟩ : Fin d').succ.castSucc.succ =
                (⟨i.1, hid⟩ : Fin (d' + 1)).succ.castSucc := by ext; simp; omega
              rw [this, cExt_succ_castSucc]
            rw [h1, h2]; simp
    refine signedIndex_ext ?_ ?_
    · rw [thm42Head_abs (fun j => (hc j).1), hdelta]
      by_cases hl : i = Fin.last d
      · simp [hl]
      · simp [hl]
    · rw [thm42Head_sgn, hdelta]
      by_cases hl : i = Fin.last d
      · simp [hl]; norm_num
      · simp [hl]
  rw [hthm, hexp, hidx]
  ring

/-! ### Corollary 4.6 (`main.tex:705-710`) -/

/-- **Corollary 4.6** (`main.tex:705-710`): setting $c_1 = \cdots = c_d = 3$ in Theorem 4.2 for
$d \ge 1$ (holding for all $b_0 \in \mathbb{N}_0$, in particular $b_0 \in \mathbb{N}$) yields
$$t_{N,a}^\star(\{2\}^{b_0}, 3, \{2\}^{b_1}, \ldots, 3, \{2\}^{b_d})
  = \frac{2^{d+1} N}{B(a/N, a/N)}
    \widetilde{t}_{N,a}^{1/2}(\overline{2b_0 + 2}, 2b_1 + 3, \ldots, 2b_{d-1} + 3, 2b_d + 2).$$ -/
theorem corollary_4_6 {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) {d : ℕ} (hd : 1 ≤ d)
    (b : Fin (d + 1) → ℕ) :
    tStarLevelN N a (twoBlockList (fun _ : Fin d => 3) b) =
      ((2 : ℝ) ^ (d + 1) * (N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)) *
        interpAltTVal N a (1 / 2) (List.ofFn fun i : Fin (d + 1) =>
          if i = 0 then SignedIndex.ofNeg (by omega : 1 ≤ 2 * b i + 2)
          else if i = Fin.last d then SignedIndex.ofPos (by omega : 1 ≤ 2 * b i + 2)
          else SignedIndex.ofPos (by omega : 1 ≤ 2 * b i + 3)) := by
  let c : Fin d → ℕ := fun _ => 3
  have hc : ∀ i : Fin d, 1 ≤ c i ∧ c i ≠ 2 := fun _ => ⟨by decide, by decide⟩
  have hbc : ∀ h : 0 < d, b 0 = 0 → 3 ≤ c ⟨0, h⟩ := fun _ _ => le_rfl
  have hthm := theorem_4_2 ha haN c hc b hbc (Or.inl hd)
  have hexp : (∑ i : Fin d, c i) + 1 + 2 * (∑ i : Fin d, delta (c i)) - 2 * d = d + 1 := by
    simp only [c, delta_of_two_le (by omega : 2 ≤ 3), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_zero]
    omega
  have hd0 : d ≠ 0 := by omega
  have hidx : thm42Index c b = List.ofFn (fun i : Fin (d + 1) =>
      if i = 0 then SignedIndex.ofNeg (by omega : 1 ≤ 2 * b i + 2)
      else if i = Fin.last d then SignedIndex.ofPos (by omega : 1 ≤ 2 * b i + 2)
      else SignedIndex.ofPos (by omega : 1 ≤ 2 * b i + 3)) := by
    rw [thm42Index_eq_ofFn_of_le_three (fun _ => le_rfl)]
    congr 1; funext i
    have hdelta : deltaIdx c i = if i = 0 then 1 else if i = Fin.last d then 2 else 0 := by
      cases d with
      | zero => omega
      | succ d' =>
        by_cases h0 : i = 0
        · rw [ite_eq_left h0, h0, deltaIdx_zero_of_succ]; simp [c]
        · rw [ite_eq_right h0]
          by_cases hl : i = Fin.last (d' + 1)
          · rw [ite_eq_left hl, hl, deltaIdx_last_of_succ]; simp [c]
          · rw [ite_eq_right hl]
            have hi1 : 0 < i.1 := Nat.pos_of_ne_zero fun h => h0 (Fin.ext h)
            have hid : i.1 < d' + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2)
              fun h => hl (Fin.ext h)
            have h1 : cExt c i.castSucc = 3 := by
              have : i.castSucc = (⟨i.1 - 1, by omega⟩ : Fin (d' + 1)).succ.castSucc := by
                ext; simp; omega
              rw [this, cExt_succ_castSucc]
            have h2 : cExt c i.succ = 3 := by
              have : i.succ = (⟨i.1, hid⟩ : Fin (d' + 1)).succ.castSucc := by ext; simp
              rw [this, cExt_succ_castSucc]
            rw [deltaIdx_def, h1, h2]; simp
    refine signedIndex_ext ?_ ?_
    · rw [thm42Head_abs (fun j => (hc j).1), hdelta]
      by_cases h0 : i = 0
      · simp [h0, hd0]
      · by_cases hl : i = Fin.last d
        · simp [hl, hd0]
        · simp [h0, hl]
    · rw [thm42Head_sgn, hdelta]
      by_cases h0 : i = 0
      · simp [h0]
      · by_cases hl : i = Fin.last d
        · simp [hl, hd0]
        · simp [h0, hl]
  rw [hthm, hexp, hidx]
  ring

/-! ### Corollary 4.7 (`main.tex:712-719`) -/

/-- **Corollary 4.7** (`main.tex:712-719`): for $d \ge 1$ and $c_1, \ldots, c_d \ge 3$,
$$t_{N,a}^\star(\{2\}^{b_0}, c_1, \{2\}^{b_1}, \ldots, c_d, \{2\}^{b_d})
  = \frac{2^{c_1 + \cdots + c_d + 1 - 2d} N}{B(a/N, a/N)}
    \widetilde{t}_{N,a}^{1/2}(\overline{2b_0+2}, \{1\}^{c_1-3}, 2b_1+3, \{1\}^{c_2-3}, \ldots,
      \{1\}^{c_d-3}, 2b_d+2).$$
(At $d = 0$, the displayed endpoint formula with $\overline{2b_0 + 2}$ differs from Corollary 4.4's
$\overline{2b_0 + 1}$; see `Errata.lean`.) -/
theorem corollary_4_7 {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) {d : ℕ} (hd : 1 ≤ d)
    (c : Fin d → ℕ) (hc3 : ∀ i, 3 ≤ c i) (b : Fin (d + 1) → ℕ) :
    tStarLevelN N a (twoBlockList c b) =
      ((2 : ℝ) ^ ((∑ i : Fin d, c i) + 1 - 2 * d) * (N : ℝ) /
        ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)) *
      interpAltTVal N a (1 / 2) ((List.finRange (d + 1)).flatMap fun i : Fin (d + 1) =>
        let head : SignedIndex :=
          if i = 0 then SignedIndex.ofNeg (by omega : 1 ≤ 2 * b i + 2)
          else if i = Fin.last d then SignedIndex.ofPos (by omega : 1 ≤ 2 * b i + 2)
          else SignedIndex.ofPos (by omega : 1 ≤ 2 * b i + 3)
        if h : i.1 < d then head :: List.replicate (c ⟨i.1, h⟩ - 3) (SignedIndex.pos 1)
        else [head]) := by
  have hc : ∀ i : Fin d, 1 ≤ c i ∧ c i ≠ 2 := fun i => by have := hc3 i; omega
  have hbc : ∀ h : 0 < d, b 0 = 0 → 3 ≤ c ⟨0, h⟩ := fun h _ => hc3 ⟨0, h⟩
  have hthm := theorem_4_2 ha haN c hc b hbc (Or.inl hd)
  have hdelta_sum : ∑ i : Fin d, delta (c i) = 0 :=
    Finset.sum_eq_zero fun i _ => delta_of_two_le (by have := hc3 i; omega)
  rw [hdelta_sum, mul_zero, add_zero] at hthm
  have hd0 : d ≠ 0 := by omega
  have hidx : thm42Index c b = (List.finRange (d + 1)).flatMap (fun i : Fin (d + 1) =>
      let head : SignedIndex :=
        if i = 0 then SignedIndex.ofNeg (by omega : 1 ≤ 2 * b i + 2)
        else if i = Fin.last d then SignedIndex.ofPos (by omega : 1 ≤ 2 * b i + 2)
        else SignedIndex.ofPos (by omega : 1 ≤ 2 * b i + 3)
      if h : i.1 < d then head :: List.replicate (c ⟨i.1, h⟩ - 3) (SignedIndex.pos 1)
      else [head]) := by
    rw [thm42Index_def]
    congr 1; funext i
    rw [thm42Block_def]
    have hhead : thm42Head c b i =
        if i = 0 then SignedIndex.ofNeg (by omega : 1 ≤ 2 * b i + 2)
        else if i = Fin.last d then SignedIndex.ofPos (by omega : 1 ≤ 2 * b i + 2)
        else SignedIndex.ofPos (by omega : 1 ≤ 2 * b i + 3) := by
      have hdelta : deltaIdx c i = if i = 0 then 1 else if i = Fin.last d then 2 else 0 := by
        cases d with
        | zero => omega
        | succ d' =>
          by_cases h0 : i = 0
          · rw [ite_eq_left h0, h0, deltaIdx_zero_of_succ,
              delta_of_two_le (by have := hc3 0; omega)]
          · rw [ite_eq_right h0]
            by_cases hl : i = Fin.last (d' + 1)
            · rw [ite_eq_left hl, hl, deltaIdx_last_of_succ,
                delta_of_two_le (by have := hc3 (Fin.last d'); omega), zero_add]
            · rw [ite_eq_right hl]
              have hi1 : 0 < i.1 := Nat.pos_of_ne_zero fun h => h0 (Fin.ext h)
              have hid : i.1 < d' + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2)
                fun h => hl (Fin.ext h)
              have h1 : delta (cExt c i.castSucc) = 0 := by
                have heq1 : i.castSucc = (⟨i.1 - 1, by omega⟩ : Fin (d' + 1)).succ.castSucc := by
                  ext; simp; omega
                rw [heq1, cExt_succ_castSucc]
                exact delta_of_two_le (by have := hc3 ⟨i.1 - 1, by omega⟩; omega)
              have h2 : delta (cExt c i.succ) = 0 := by
                have heq2 : i.succ = (⟨i.1, hid⟩ : Fin (d' + 1)).succ.castSucc := by ext; simp
                rw [heq2, cExt_succ_castSucc]
                exact delta_of_two_le (by have := hc3 ⟨i.1, hid⟩; omega)
              rw [deltaIdx_def, h1, h2]
      refine signedIndex_ext ?_ ?_
      · rw [thm42Head_abs (fun j => (hc j).1), hdelta]
        by_cases h0 : i = 0
        · simp [h0, hd0]
        · by_cases hl : i = Fin.last d
          · simp [hl, hd0]
          · simp [h0, hl]
      · rw [thm42Head_sgn, hdelta]
        by_cases h0 : i = 0
        · simp [h0]
        · by_cases hl : i = Fin.last d
          · simp [hl, hd0]
          · simp [h0, hl]
    dsimp only
    rw [hhead]
  rw [hthm, hidx]
  ring

/-! ### Corollaries 4.8 and 4.9 (`main.tex:723-737`) -/

private theorem sum_fin_two_mul_ite {d : ℕ} (x y : ℕ) :
    (∑ i : Fin (2 * d), if Even i.1 then x else y) = d * (x + y) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if Even k then x else y)]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 2 * (d + 1) = (2 * d + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h1 : ¬ Even (2 * d + 1) := Nat.not_even_iff_odd.2 ⟨d, by omega⟩
    have h2 : Even (2 * d) := ⟨d, by omega⟩
    simp only [h1, h2, ↓reduceIte]
    ring

/-- **Corollary 4.8** (`main.tex:723-729`): setting $(c_1, \ldots, c_{2d}) = (\{3, 1\}^d)$ in
Theorem 4.2 under the sharp convergence condition $d \ge 1 \lor b_0 \ge 1 \lor a < N$ yields
$$t_{N,a}^\star(\{2\}^{b_0}, 3, \{2\}^{b_1}, 1, \ldots, 3, \{2\}^{b_{2d-1}}, 1, \{2\}^{b_{2d}})
  = \frac{2^{2d+1} N}{B(a/N, a/N)}
    \widetilde{t}_{N,a}^{1/2}(\overline{2b_0 + 2}, \overline{2b_1 + 2}, \ldots,
      \overline{2b_{2d-1} + 2}, \overline{2b_{2d} + 1}).$$
(At $d = 0, b_0 = 0, a = N$, the underlying series diverges; see `Errata.lean`.) -/
theorem corollary_4_8 {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) {d : ℕ}
    (b : Fin (2 * d + 1) → ℕ) (hconv : 1 ≤ d ∨ 1 ≤ b 0 ∨ a < N) :
    tStarLevelN N a (twoBlockList (fun i : Fin (2 * d) => if Even i.1 then 3 else 1) b) =
      ((2 : ℝ) ^ (2 * d + 1) * (N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)) *
        interpAltTVal N a (1 / 2) (List.ofFn fun i : Fin (2 * d + 1) =>
          if i = Fin.last (2 * d) then SignedIndex.ofNeg (by omega : 1 ≤ 2 * b i + 1)
          else SignedIndex.ofNeg (by omega : 1 ≤ 2 * b i + 2)) := by
  by_cases hd0 : d = 0
  · subst hd0
    have hconv0 : 1 ≤ b 0 ∨ a < N := by
      rcases hconv with h | h | h
      · omega
      · exact Or.inl h
      · exact Or.inr h
    have h44 := corollary_4_4 ha haN (b 0) hconv0
    have h2b : twoBlockList (fun i : Fin (2 * 0) => if Even i.1 then 3 else 1) b =
        List.replicate (b 0) 2 := by
      have hfn : (fun i : Fin (2 * 0) => if Even i.1 then 3 else 1) = Fin.elim0 :=
        funext fun i => i.elim0
      rw [hfn, twoBlockList_zero]
    have hofFn : (List.ofFn fun i : Fin (2 * 0 + 1) =>
        if i = Fin.last (2 * 0) then SignedIndex.ofNeg (by omega : 1 ≤ 2 * b i + 1)
        else SignedIndex.ofNeg (by omega : 1 ≤ 2 * b i + 2)) =
        [SignedIndex.ofNeg (by omega : 1 ≤ 2 * b 0 + 1)] := by
      rw [List.ofFn_succ, List.ofFn_zero]
      simp [Fin.last]
    rw [h2b, hofFn, interpAltTVal_singleton, h44]
    norm_num
  have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
  let c : Fin (2 * d) → ℕ := fun i => if Even i.1 then 3 else 1
  have hc : ∀ i : Fin (2 * d), 1 ≤ c i ∧ c i ≠ 2 := fun i => by
    dsimp only [c]; split_ifs <;> omega
  have hbc : ∀ h : 0 < 2 * d, b 0 = 0 → 3 ≤ c ⟨0, h⟩ := fun h _ => by
    simp [c]
  have hthm := theorem_4_2 ha haN c hc b hbc (Or.inl (by omega : 1 ≤ 2 * d))
  have hsum_c : ∑ i : Fin (2 * d), c i = 4 * d := by
    have := sum_fin_two_mul_ite (d := d) 3 1
    simpa [c] using this.trans (by ring)
  have hsum_d : ∑ i : Fin (2 * d), delta (c i) = d := by
    have hpt : ∀ i : Fin (2 * d), delta (c i) = if Even i.1 then 0 else 1 := fun i => by
      dsimp only [c]; split_ifs <;> simp
    simp_rw [hpt]
    have := sum_fin_two_mul_ite (d := d) 0 1
    linarith
  have hexp : (∑ i : Fin (2 * d), c i) + 1 + 2 * (∑ i : Fin (2 * d), delta (c i)) - 2 * (2 * d) =
      2 * d + 1 := by
    rw [hsum_c, hsum_d]; omega
  have hidx : thm42Index c b = List.ofFn (fun i : Fin (2 * d + 1) =>
      if i = Fin.last (2 * d) then SignedIndex.ofNeg (by omega : 1 ≤ 2 * b i + 1)
      else SignedIndex.ofNeg (by omega : 1 ≤ 2 * b i + 2)) := by
    rw [thm42Index_eq_ofFn_of_le_three (fun i => by dsimp only [c]; split_ifs <;> omega)]
    congr 1; funext i
    have hdelta : deltaIdx c i = if i = Fin.last (2 * d) then 3 else 1 := by
      by_cases hl : i = Fin.last (2 * d)
      · rw [ite_eq_left hl, hl, deltaIdx_def]
        have hlast_c : cExt c (Fin.last (2 * d)).castSucc = 1 := by
          have : (Fin.last (2 * d)).castSucc =
              (⟨2 * d - 1, by omega⟩ : Fin (2 * d)).succ.castSucc := by
            ext; simp; omega
          rw [this, cExt_succ_castSucc]
          have hodd : ¬ Even (2 * d - 1) := Nat.not_even_iff_odd.2 ⟨d - 1, by omega⟩
          simp [c, hodd]
        have hlast_0 : cExt c (Fin.last (2 * d)).succ = 0 := by
          have : (Fin.last (2 * d)).succ = Fin.last (2 * d + 1) := by ext; simp
          rw [this, cExt_last]
        rw [hlast_c, hlast_0]; decide
      · rw [ite_eq_right hl]
        by_cases h0 : i = 0
        · rw [h0, deltaIdx_def]
          have hc0 : cExt c (0 : Fin (2 * d + 1)).succ = 3 := by
            have : (0 : Fin (2 * d + 1)).succ = (⟨0, by omega⟩ : Fin (2 * d)).succ.castSucc := by
              ext; simp
            rw [this, cExt_succ_castSucc]; simp [c]
          have hcz : cExt c (0 : Fin (2 * d + 1)).castSucc = 1 := cExt_zero c
          rw [hcz, hc0]; decide
        · have hi1 : 0 < i.1 := Nat.pos_of_ne_zero fun h => h0 (Fin.ext h)
          have hid : i.1 < 2 * d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2)
            fun h => hl (Fin.ext h)
          have h1 : cExt c i.castSucc = c ⟨i.1 - 1, by omega⟩ := by
            have : i.castSucc = (⟨i.1 - 1, by omega⟩ : Fin (2 * d)).succ.castSucc := by
              ext; simp; omega
            rw [this, cExt_succ_castSucc]
          have h2 : cExt c i.succ = c ⟨i.1, hid⟩ := by
            have : i.succ = (⟨i.1, hid⟩ : Fin (2 * d)).succ.castSucc := by ext; simp
            rw [this, cExt_succ_castSucc]
          rw [deltaIdx_def, h1, h2]
          dsimp only [c]
          by_cases hev : Even i.1
          · have hodd : ¬ Even (i.1 - 1) := by
              rcases hev with ⟨m, hm⟩
              exact Nat.not_even_iff_odd.2 ⟨m - 1, by omega⟩
            simp [hev, hodd]
          · have hev' : Even (i.1 - 1) := by
              rcases Nat.not_even_iff_odd.1 hev with ⟨m, hm⟩
              exact ⟨m, by omega⟩
            simp [hev, hev']
    refine signedIndex_ext ?_ ?_
    · rw [thm42Head_abs (fun j => (hc j).1), hdelta]
      by_cases hl : i = Fin.last (2 * d) <;> simp [hl]
    · rw [thm42Head_sgn, hdelta]
      by_cases hl : i = Fin.last (2 * d)
      · simp [hl]; norm_num
      · simp [hl]
  rw [hthm, hexp, hidx]
  ring

/-- **Corollary 4.9** (`main.tex:731-737`): setting $(c_1, \ldots, c_{2d}) = (\{1, 3\}^d)$ in
Theorem 4.2 for $d \ge 1$ and $b_0 \ge 1$ yields
$$t_{N,a}^\star(\{2\}^{b_0}, 1, \{2\}^{b_1}, 3, \ldots, 1, \{2\}^{b_{2d-1}}, 3, \{2\}^{b_{2d}})
  = \frac{2^{2d+1} N}{B(a/N, a/N)}
    \widetilde{t}_{N,a}^{1/2}(2b_0 + 1, \overline{2b_1 + 2}, \ldots,
      \overline{2b_{2d-1} + 2}, 2b_{2d} + 2).$$ -/
theorem corollary_4_9 {N a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) {d : ℕ} (hd : 1 ≤ d)
    (b : Fin (2 * d + 1) → ℕ) (hb0 : 1 ≤ b 0) :
    tStarLevelN N a (twoBlockList (fun i : Fin (2 * d) => if Even i.1 then 1 else 3) b) =
      ((2 : ℝ) ^ (2 * d + 1) * (N : ℝ) / ProbabilityTheory.beta ((a : ℝ) / N) ((a : ℝ) / N)) *
        interpAltTVal N a (1 / 2) (List.ofFn fun i : Fin (2 * d + 1) =>
          if i = 0 then SignedIndex.ofPos (by omega : 1 ≤ 2 * b i + 1)
          else if i = Fin.last (2 * d) then SignedIndex.ofPos (by omega : 1 ≤ 2 * b i + 2)
          else SignedIndex.ofNeg (by omega : 1 ≤ 2 * b i + 2)) := by
  let c : Fin (2 * d) → ℕ := fun i => if Even i.1 then 1 else 3
  have hc : ∀ i : Fin (2 * d), 1 ≤ c i ∧ c i ≠ 2 := fun i => by
    dsimp only [c]; split_ifs <;> omega
  have hbc : ∀ h : 0 < 2 * d, b 0 = 0 → 3 ≤ c ⟨0, h⟩ := fun _ h0 => by omega
  have hthm := theorem_4_2 ha haN c hc b hbc (Or.inl (by omega : 1 ≤ 2 * d))
  have hsum_c : ∑ i : Fin (2 * d), c i = 4 * d := by
    have := sum_fin_two_mul_ite (d := d) 1 3
    simpa [c] using this.trans (by ring)
  have hsum_d : ∑ i : Fin (2 * d), delta (c i) = d := by
    have hpt : ∀ i : Fin (2 * d), delta (c i) = if Even i.1 then 1 else 0 := fun i => by
      dsimp only [c]; split_ifs <;> simp
    simp_rw [hpt]
    have := sum_fin_two_mul_ite (d := d) 1 0
    linarith
  have hexp : (∑ i : Fin (2 * d), c i) + 1 + 2 * (∑ i : Fin (2 * d), delta (c i)) - 2 * (2 * d) =
      2 * d + 1 := by
    rw [hsum_c, hsum_d]; omega
  have hd0 : d ≠ 0 := by omega
  have hidx : thm42Index c b = List.ofFn (fun i : Fin (2 * d + 1) =>
      if i = 0 then SignedIndex.ofPos (by omega : 1 ≤ 2 * b i + 1)
      else if i = Fin.last (2 * d) then SignedIndex.ofPos (by omega : 1 ≤ 2 * b i + 2)
      else SignedIndex.ofNeg (by omega : 1 ≤ 2 * b i + 2)) := by
    rw [thm42Index_eq_ofFn_of_le_three (fun i => by dsimp only [c]; split_ifs <;> omega)]
    congr 1; funext i
    have hdelta : deltaIdx c i = if i = 0 then 2 else if i = Fin.last (2 * d) then 2 else 1 := by
      by_cases h0 : i = 0
      · rw [ite_eq_left h0, h0, deltaIdx_def]
        have hc0 : cExt c (0 : Fin (2 * d + 1)).succ = 1 := by
          have : (0 : Fin (2 * d + 1)).succ = (⟨0, by omega⟩ : Fin (2 * d)).succ.castSucc := by
            ext; simp
          rw [this, cExt_succ_castSucc]; simp [c]
        have hcz : cExt c (0 : Fin (2 * d + 1)).castSucc = 1 := cExt_zero c
        rw [hcz, hc0]; decide
      · rw [ite_eq_right h0]
        by_cases hl : i = Fin.last (2 * d)
        · rw [ite_eq_left hl, hl, deltaIdx_def]
          have hlast_c : cExt c (Fin.last (2 * d)).castSucc = 3 := by
            have : (Fin.last (2 * d)).castSucc =
                (⟨2 * d - 1, by omega⟩ : Fin (2 * d)).succ.castSucc := by
              ext; simp; omega
            rw [this, cExt_succ_castSucc]
            have hodd : ¬ Even (2 * d - 1) := Nat.not_even_iff_odd.2 ⟨d - 1, by omega⟩
            simp [c, hodd]
          have hlast_0 : cExt c (Fin.last (2 * d)).succ = 0 := by
            have : (Fin.last (2 * d)).succ = Fin.last (2 * d + 1) := by ext; simp
            rw [this, cExt_last]
          rw [hlast_c, hlast_0]; decide
        · rw [ite_eq_right hl]
          have hi1 : 0 < i.1 := Nat.pos_of_ne_zero fun h => h0 (Fin.ext h)
          have hid : i.1 < 2 * d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2)
            fun h => hl (Fin.ext h)
          have h1 : cExt c i.castSucc = c ⟨i.1 - 1, by omega⟩ := by
            have : i.castSucc = (⟨i.1 - 1, by omega⟩ : Fin (2 * d)).succ.castSucc := by
              ext; simp; omega
            rw [this, cExt_succ_castSucc]
          have h2 : cExt c i.succ = c ⟨i.1, hid⟩ := by
            have : i.succ = (⟨i.1, hid⟩ : Fin (2 * d)).succ.castSucc := by ext; simp
            rw [this, cExt_succ_castSucc]
          rw [deltaIdx_def, h1, h2]
          dsimp only [c]
          by_cases hev : Even i.1
          · have hodd : ¬ Even (i.1 - 1) := by
              rcases hev with ⟨m, hm⟩
              exact Nat.not_even_iff_odd.2 ⟨m - 1, by omega⟩
            simp [hev, hodd]
          · have hev' : Even (i.1 - 1) := by
              rcases Nat.not_even_iff_odd.1 hev with ⟨m, hm⟩
              exact ⟨m, by omega⟩
            simp [hev, hev']
    refine signedIndex_ext ?_ ?_
    · rw [thm42Head_abs (fun j => (hc j).1), hdelta]
      by_cases h0 : i = 0
      · simp [h0, hd0]
      · by_cases hl : i = Fin.last (2 * d)
        · simp [hl, hd0]
        · simp [h0, hl]
    · rw [thm42Head_sgn, hdelta]
      by_cases h0 : i = 0
      · simp [h0]
      · by_cases hl : i = Fin.last (2 * d)
        · simp [hl, hd0]
        · simp [h0, hl]
  rw [hthm, hexp, hidx]
  ring

end Papers.arxiv_2305_14031
