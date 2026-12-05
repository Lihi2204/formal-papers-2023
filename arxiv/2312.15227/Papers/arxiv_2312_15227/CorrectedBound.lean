module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aled Williams, Daiki Haijima, "Considering
   a Classical Upper Bound on the Frobenius Number", arXiv:2312.15227 (v1),
   https://arxiv.org/abs/2312.15227. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GaussSum.FourierDedekind
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2312_15227.Basic

/-!
# The Corrected Beck–Diaz–Robins Upper Bound (`arXiv:2312.15227v1`, Sections 3 & 5)

This module formalizes:
- the upper bound functions `ub1Triple` / `ub1` ($UB_1$, Eq. (7)) and `ub2Triple` / `ub2`
  ($UB_2$, Eq. (4));
- **Proposition 3** (Section 3): Eq. (4) ($UB_2$) does not hold under condition (1) alone for
  any $n \ge 3$, proved via the explicit counterexample $\mathbf{a} = (3, 6, 19)^\top$ with
  $F(3, 6, 19) = 35 > UB_2(3, 6, 19)$ (Eq. (5)) for $n = 3$, Lemma 1 for $n \ge 4$, and the
  explicit family $(2, 4, 6, a_4, \dots, a_n)^\top$ with $a_4 > 7$ (Eq. (6));
- the strictly positive Frobenius number `posFrobenius` ($F^*(\mathbf{a}) = F(\mathbf{a}) +
  \sum_i a_i$), its characterization as the largest $b$ with `Nat.posDenumerant a b = 0`, and
  the dimension reduction $F^*(\mathbf{a}) \le F^*(a_1, a_2, a_3) + \sum_{i \ge 4} a_i$;
- the Section 5 quadratic lower bound on `Nat.posDenumerant ![a, b, c] t`, the three-variable
  bound on $F^*(a, b, c)$, and **Theorem 1** (`Corrected_Beck_bound`): $F(\mathbf{a}) \le
  UB_1(\mathbf{a})$ for every pairwise coprime vector $\mathbf{a}$ with $n \ge 3$.
-/

public section

namespace Papers.arxiv_2312_15227

open Finset

/-! ### 1. The Upper-Bound Functions $UB_1$ and $UB_2$ -/

/-- The corrected Beck–Diaz–Robins upper bound $UB_1(a_1, a_2, a_3)$ on three real parameters
(Sections 3–6 of `arXiv:2312.15227`):
$$\frac{1}{2}\left(\sqrt{\frac{1}{3}(a_1+a_2+a_3)(a_1+a_2+a_3+2a_1a_2a_3) +
  \frac{8}{3}(a_1a_2+a_2a_3+a_3a_1)} - a_1 - a_2 - a_3\right).$$ -/
noncomputable def ub1Triple (a₁ a₂ a₃ : ℝ) : ℝ :=
  (Real.sqrt ((a₁ + a₂ + a₃) * (a₁ + a₂ + a₃ + 2 * a₁ * a₂ * a₃) / 3 +
    8 * (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) / 3) - a₁ - a₂ - a₃) / 2

/-- Definitional unfolding of `ub1Triple`. -/
theorem ub1Triple_def (a₁ a₂ a₃ : ℝ) :
    ub1Triple a₁ a₂ a₃ =
      (Real.sqrt ((a₁ + a₂ + a₃) * (a₁ + a₂ + a₃ + 2 * a₁ * a₂ * a₃) / 3 +
        8 * (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) / 3) - a₁ - a₂ - a₃) / 2 := by
  rfl

/-- The original Beck–Diaz–Robins upper bound $UB_2(a_1, a_2, a_3)$ on three real parameters
(Eq. (4) of `arXiv:2312.15227`):
$$\frac{1}{2}\left(\sqrt{a_1 a_2 a_3 (a_1 + a_2 + a_3)} - a_1 - a_2 - a_3\right).$$ -/
noncomputable def ub2Triple (a₁ a₂ a₃ : ℝ) : ℝ :=
  (Real.sqrt (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃)) - a₁ - a₂ - a₃) / 2

/-- Definitional unfolding of `ub2Triple`. -/
theorem ub2Triple_def (a₁ a₂ a₃ : ℝ) :
    ub2Triple a₁ a₂ a₃ =
      (Real.sqrt (a₁ * a₂ * a₃ * (a₁ + a₂ + a₃)) - a₁ - a₂ - a₃) / 2 := by
  rfl

/-- The corrected upper bound $UB_1(\mathbf{a}) = UB_1(a_1, a_2, a_3)$ for a vector of length
$n \ge 3$. -/
noncomputable def ub1 {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℕ) : ℝ :=
  ub1Triple (a ⟨0, by omega⟩ : ℝ) (a ⟨1, by omega⟩ : ℝ) (a ⟨2, by omega⟩ : ℝ)

/-- Definitional unfolding of `ub1`. -/
@[simp]
theorem ub1_def {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℕ) :
    ub1 hn a = ub1Triple (a ⟨0, by omega⟩ : ℝ) (a ⟨1, by omega⟩ : ℝ) (a ⟨2, by omega⟩ : ℝ) := by
  rfl

/-- The original upper bound $UB_2(\mathbf{a}) = UB_2(a_1, a_2, a_3)$ for a vector of length
$n \ge 3$. -/
noncomputable def ub2 {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℕ) : ℝ :=
  ub2Triple (a ⟨0, by omega⟩ : ℝ) (a ⟨1, by omega⟩ : ℝ) (a ⟨2, by omega⟩ : ℝ)

/-- Definitional unfolding of `ub2`. -/
@[simp]
theorem ub2_def {n : ℕ} (hn : 3 ≤ n) (a : Fin n → ℕ) :
    ub2 hn a = ub2Triple (a ⟨0, by omega⟩ : ℝ) (a ⟨1, by omega⟩ : ℝ) (a ⟨2, by omega⟩ : ℝ) := by
  rfl

/-! ### 2. Proposition 3: Failure of Eq. (4) under Condition (1) Alone (Section 3) -/

/-- Exact Frobenius number of the Section 3 counterexample $\mathbf{a} = (3, 6, 19)^\top$:
$F(3, 6, 19) = 35$. -/
theorem frobenius_three_six_nineteen : Nat.genFrobenius ![3, 6, 19] 0 = 35 := by
  have hprim : IsPrimitiveVec ![3, 6, 19] :=
    (isPrimitiveVec_def _).mpr ⟨by decide, fun i ↦ by fin_cases i <;> decide, by decide⟩
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  rw [Nat.genFrobenius_eq_iff hcard hprim.pos hprim.gcd_eq_one]
  constructor
  · have hnot : (35 : ℤ) ∉ Nat.coinRepresentableSet ![3, 6, 19] := by
      rw [Nat.mem_coinRepresentableSet_iff]
      rintro ⟨x, hx⟩
      rw [Fin.sum_univ_three] at hx
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx
      omega
    rw [Nat.mem_coinRepresentableSet_iff_pos_denumerant hprim.pos] at hnot
    omega
  · intro n hn
    rw [← Nat.mem_coinRepresentableSet_iff_pos_denumerant hprim.pos,
      Nat.mem_coinRepresentableSet_iff]
    lift n to ℕ using (by omega : 0 ≤ n)
    have hn36 : 36 ≤ n := by omega
    have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hr with h0 | h1 | h2
    · refine ⟨![n / 3, 0, 0], ?_⟩
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      omega
    · refine ⟨![(n - 19) / 3, 0, 1], ?_⟩
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      omega
    · refine ⟨![(n - 38) / 3, 0, 2], ?_⟩
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have : 38 ≤ n := by omega
      omega

/-- Section 3, Eq. (5): $\mathbf{a} = (3, 6, 19)^\top$ satisfies condition (1) and
$3 \le 6 \le 19$, yet $UB_2(3, 6, 19) = 3\sqrt{266} - 14 < 35 = F(3, 6, 19)$. -/
theorem counterexample_three_six_nineteen :
    IsPrimitiveVec ![3, 6, 19] ∧ Monotone (![3, 6, 19] : Fin 3 → ℕ) ∧
      ub2 (by omega) ![3, 6, 19] < (Nat.genFrobenius ![3, 6, 19] 0 : ℝ) := by
  refine ⟨(isPrimitiveVec_def _).mpr ⟨by decide, fun i ↦ by fin_cases i <;> decide, by decide⟩,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, ?_⟩
  rw [frobenius_three_six_nineteen, ub2_def, ub2Triple_def]
  change (Real.sqrt ((3 : ℝ) * 6 * 19 * (3 + 6 + 19)) - 3 - 6 - 19) / 2 < (35 : ℝ)
  have hval : (3 : ℝ) * 6 * 19 * (3 + 6 + 19) = 9576 := by norm_num
  rw [hval]
  have hsqrt : Real.sqrt 9576 < 98 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

/-- Section 3, Eq. (6): for any $n \ge 4$ and any primitive ordered vector
$\mathbf{a} = (2, 4, 6, a_4, \dots, a_n)^\top$ with $a_4 > 7$, we have
$UB_2(\mathbf{a}) = 6 < 7 \le F(\mathbf{a})$. -/
theorem counterexample_two_four_six {n : ℕ} (hn : 4 ≤ n) {a : Fin n → ℕ}
    (ha : IsPrimitiveVec a) (hmono : Monotone a)
    (ha0 : a ⟨0, by omega⟩ = 2) (ha1 : a ⟨1, by omega⟩ = 4) (ha2 : a ⟨2, by omega⟩ = 6)
    (ha3 : 7 < a ⟨3, by omega⟩) :
    ub2 (by omega) a = 6 ∧ (7 : ℤ) ≤ Nat.genFrobenius a 0 ∧
      ub2 (by omega) a < (Nat.genFrobenius a 0 : ℝ) := by
  have hub2 : ub2 (by omega) a = 6 := by
    rw [ub2_def, ub2Triple_def, ha0, ha1, ha2]
    norm_num
    have hsq : Real.sqrt 576 = 24 := by
      rw [show (576 : ℝ) = 24 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have h7_le : (7 : ℤ) ≤ Nat.genFrobenius a 0 := by
    have hnot : (7 : ℤ) ∉ Nat.coinRepresentableSet a := by
      rw [Nat.mem_coinRepresentableSet_iff]
      rintro ⟨x, hx⟩
      have hsumN : ∑ i, a i * x i = 7 := by exact_mod_cast hx
      have hev : Even (∑ i, a i * x i) := by
        refine Finset.even_sum _ fun i _ ↦ ?_
        by_cases hi : i.1 < 3
        · have h2dvd : 2 ∣ a i := by
            have hk : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
            rcases hk with h0 | h1 | h2
            · have : i = ⟨0, by omega⟩ := Fin.ext h0; rw [this, ha0]
            · have : i = ⟨1, by omega⟩ := Fin.ext h1; rw [this, ha1]; decide
            · have : i = ⟨2, by omega⟩ := Fin.ext h2; rw [this, ha2]; decide
          exact even_iff_two_dvd.mpr (dvd_mul_of_dvd_left h2dvd _)
        · have hge : 8 ≤ a i := by
            have h3le : (⟨3, by omega⟩ : Fin n) ≤ i := Fin.mk_le_mk.mpr (by omega)
            have := hmono h3le; omega
          have hx0 : x i = 0 := by
            by_contra hne
            have h1 : a i * 1 ≤ a i * x i := Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hne)
            have h2 : a i * x i ≤ ∑ j, a j * x j :=
              Finset.single_le_sum (f := fun j ↦ a j * x j) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ i)
            omega
          simp [hx0]
      rw [hsumN] at hev
      exact (by decide : ¬ Even 7) hev
    have hmem : (7 : ℤ) ∈ Nat.coinNonrepresentableSet a :=
      Nat.mem_coinNonrepresentableSet_iff.mpr ⟨by omega, hnot⟩
    exact (isGreatest_coinNonrepresentableSet_of_isPrimitiveVec ha).2 hmem
  refine ⟨hub2, h7_le, ?_⟩
  have h7R : (7 : ℝ) ≤ (Nat.genFrobenius a 0 : ℝ) := by exact_mod_cast h7_le
  linarith

/-- **Proposition 3** (Section 3): for every dimension $n \ge 3$, there exists an ordered
primitive vector $\mathbf{a} \in \mathbb{Z}_{>0}^n$ satisfying condition (1) for which the
original Beck–Diaz–Robins bound (4) fails: $UB_2(\mathbf{a}) < F(\mathbf{a})$. -/
theorem exists_counterexample_ub2_of_isPrimitiveVec {n : ℕ} (hn : 3 ≤ n) :
    ∃ a : Fin n → ℕ, IsPrimitiveVec a ∧ Monotone a ∧
      ub2 hn a < (Nat.genFrobenius a 0 : ℝ) := by
  by_cases hn3 : n = 3
  · subst hn3
    exact ⟨![3, 6, 19], counterexample_three_six_nineteen⟩
  · have hn4 : 4 ≤ n := by omega
    -- Follow the Section 3 proof via Lemma 1 applied to `f(x) = UB_2(x_0, x_1, x_2)`.
    let f : (Fin (n - 1) → ℝ) → ℝ := fun x ↦
      ub2Triple (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) (x ⟨2, by omega⟩)
    obtain ⟨a, hprim, hmono, hlt⟩ := no_upper_bound_independent_of_max (by omega) f
    refine ⟨a, hprim, hmono, ?_⟩
    simpa [f, ub2_def] using hlt

/-- Explicit Section 3 remark witness for any $n \ge 4$: taking $(2, 4, 6, 9, \dots, 9)^\top$
gives a concrete ordered primitive vector with $UB_2(\mathbf{a}) = 6 < 7 \le F(\mathbf{a})$. -/
theorem exists_explicit_counterexample_two_four_six {n : ℕ} (hn : 4 ≤ n) :
    ∃ a : Fin n → ℕ, IsPrimitiveVec a ∧ Monotone a ∧
      ub2 (by omega) a = 6 ∧ (7 : ℤ) ≤ Nat.genFrobenius a 0 ∧
      ub2 (by omega) a < (Nat.genFrobenius a 0 : ℝ) := by
  let a : Fin n → ℕ := fun i ↦
    if i.1 = 0 then 2 else if i.1 = 1 then 4 else if i.1 = 2 then 6 else 9
  have hprim : IsPrimitiveVec a := by
    rw [isPrimitiveVec_def]
    refine ⟨by omega, fun i ↦ by dsimp only [a]; split_ifs <;> omega, ?_⟩
    have hd0 : Finset.univ.gcd a ∣ a ⟨0, by omega⟩ := Finset.gcd_dvd (Finset.mem_univ _)
    have hd3 : Finset.univ.gcd a ∣ a ⟨3, by omega⟩ := Finset.gcd_dvd (Finset.mem_univ _)
    have h0 : a ⟨0, by omega⟩ = 2 := by simp [a]
    have h3 : a ⟨3, by omega⟩ = 9 := by simp [a]
    rw [h0] at hd0; rw [h3] at hd3
    have hcop : Nat.Coprime 2 9 := by decide
    exact Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hd0 hd3)
  have hmono : Monotone a := fun i j hij ↦ by
    have hij' : i.1 ≤ j.1 := hij
    dsimp only [a]; split_ifs <;> omega
  exact ⟨a, hprim, hmono,
    counterexample_two_four_six hn hprim hmono (by simp [a]) (by simp [a]) (by simp [a])
      (by simp [a])⟩

/-! ### 3. Strictly Positive Frobenius Number $F^*(\mathbf{a})$ and Reduction (Section 5) -/

/-- The strictly positive Frobenius number
$F^*(\mathbf{a}) := F(\mathbf{a}) + \sum_{i=1}^n a_i$ (Section 5 of `arXiv:2312.15227`). -/
noncomputable def posFrobenius {n : ℕ} (a : Fin n → ℕ) : ℤ :=
  Nat.genFrobenius a 0 + ∑ i : Fin n, (a i : ℤ)

/-- Definitional unfolding of `posFrobenius`. -/
theorem posFrobenius_def {n : ℕ} (a : Fin n → ℕ) :
    posFrobenius a = Nat.genFrobenius a 0 + ∑ i : Fin n, (a i : ℤ) := by
  rfl

/-- Section 5 characterization: under condition (1), $F^*(\mathbf{a})$ is the largest integer
$b \in \mathbb{Z}$ with $p'_A(b) = 0$ (equivalently, unrepresentable as a strictly positive
integer combination $\sum_i a_i z_i$ with $z_i \in \mathbb{Z}_{>0}$). -/
theorem isGreatest_posDenumerant_eq_zero {n : ℕ} {a : Fin n → ℕ} (ha : IsPrimitiveVec a) :
    IsGreatest {b : ℤ | Nat.posDenumerant a b = 0} (posFrobenius a) := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact ha.two_le
  have hG := Nat.isGreatest_genFrobenius hcard ha.pos ha.gcd_eq_one 0
  refine ⟨?_, fun b hb ↦ ?_⟩
  · change Nat.posDenumerant a (Nat.genFrobenius a 0 + ∑ i : Fin n, (a i : ℤ)) = 0
    rw [Nat.posDenumerant_eq_denumerant_sub, add_sub_cancel_right]
    have hle : Nat.denumerant a (Nat.genFrobenius a 0) ≤ 0 := hG.1
    omega
  · change Nat.posDenumerant a b = 0 at hb
    rw [Nat.posDenumerant_eq_denumerant_sub] at hb
    have hle : b - ∑ i : Fin n, (a i : ℤ) ≤ Nat.genFrobenius a 0 :=
      hG.2 (by change Nat.denumerant a _ ≤ 0; omega)
    rw [posFrobenius_def]; omega

/-- Upper-bound criterion for `posFrobenius`: under condition (1), if every integer `t > M` has
`0 < Nat.posDenumerant a t`, then `posFrobenius a ≤ M`. -/
theorem posFrobenius_le_of_forall_posDenumerant_pos {n : ℕ} {a : Fin n → ℕ}
    (ha : IsPrimitiveVec a) {M : ℝ}
    (hpos : ∀ t : ℤ, M < (t : ℝ) → 0 < Nat.posDenumerant a t) :
    (posFrobenius a : ℝ) ≤ M := by
  by_contra hlt
  push Not at hlt
  have h0 : Nat.posDenumerant a (posFrobenius a) = 0 :=
    (isGreatest_posDenumerant_eq_zero ha).1
  have hgt := hpos (posFrobenius a) hlt
  omega

/-- Dimension reduction (Section 5, corrected from the extra `$+ a_3$` typo in the source):
for any pairwise coprime vector $\mathbf{a}$ of length $n \ge 3$,
$F^*(\mathbf{a}) \le F^*(a_1, a_2, a_3) + \sum_{i \ge 4} a_i$ (equivalently
$F(\mathbf{a}) \le F(a_1, a_2, a_3)$). -/
theorem posFrobenius_le_first_three_add_tail {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℕ}
    (ha : IsPairwiseCoprimeVec a) :
    posFrobenius a ≤
      posFrobenius ![a ⟨0, by omega⟩, a ⟨1, by omega⟩, a ⟨2, by omega⟩] +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 3 ≤ i.1), (a i : ℤ) := by
  let a3 : Fin 3 → ℕ := ![a ⟨0, by omega⟩, a ⟨1, by omega⟩, a ⟨2, by omega⟩]
  have ha3_prim : IsPrimitiveVec a3 := by
    rw [isPrimitiveVec_def]
    refine ⟨by decide, fun i ↦ by fin_cases i <;> exact ha.pos _, ?_⟩
    have hd0 : Finset.univ.gcd a3 ∣ a ⟨0, by omega⟩ :=
      Finset.gcd_dvd (f := a3) (Finset.mem_univ (0 : Fin 3))
    have hd1 : Finset.univ.gcd a3 ∣ a ⟨1, by omega⟩ :=
      Finset.gcd_dvd (f := a3) (Finset.mem_univ (1 : Fin 3))
    have hcop : Nat.Coprime (a ⟨0, by omega⟩) (a ⟨1, by omega⟩) :=
      ha.coprime (by simp)
    exact Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hd0 hd1)
  have ha3_eq : ∀ (i : Fin n) (hlt : i.1 < 3), a i = a3 ⟨i.1, hlt⟩ := fun i hlt ↦ by
    have hk : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
    rcases hk with h0 | h1 | h2
    · have hj : (⟨i.1, hlt⟩ : Fin 3) = 0 := Fin.ext h0
      rw [hj, show i = ⟨0, by omega⟩ from Fin.ext h0]; rfl
    · have hj : (⟨i.1, hlt⟩ : Fin 3) = 1 := Fin.ext h1
      rw [hj, show i = ⟨1, by omega⟩ from Fin.ext h1]; rfl
    · have hj : (⟨i.1, hlt⟩ : Fin 3) = 2 := Fin.ext h2
      rw [hj, show i = ⟨2, by omega⟩ from Fin.ext h2]; rfl
  have hF_le : Nat.genFrobenius a 0 ≤ Nat.genFrobenius a3 0 := by
    have hprim := ha.toIsPrimitiveVec
    have hcard : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact ha.two_le
    rw [Nat.genFrobenius_le_iff hcard hprim.pos hprim.gcd_eq_one]
    intro m hm
    have hden3 : 0 < Nat.denumerant a3 m :=
      Nat.lt_denumerant_of_genFrobenius_lt (by rw [Fintype.card_fin]; omega)
        ha3_prim.pos ha3_prim.gcd_eq_one hm
    rw [← Nat.mem_coinRepresentableSet_iff_pos_denumerant ha3_prim.pos,
      Nat.mem_coinRepresentableSet_iff] at hden3
    obtain ⟨y, hy⟩ := hden3
    rw [← Nat.mem_coinRepresentableSet_iff_pos_denumerant hprim.pos,
      Nat.mem_coinRepresentableSet_iff]
    refine ⟨fun i ↦ if h : i.1 < 3 then y ⟨i.1, h⟩ else 0, ?_⟩
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i : Fin n ↦ i.1 < 3)
      (fun i ↦ (a i : ℤ) * ((if h : i.1 < 3 then y ⟨i.1, h⟩ else 0 : ℕ) : ℤ))).symm
    rw [hsplit]
    have htail0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < 3),
        (a i : ℤ) * ((if h : i.1 < 3 then y ⟨i.1, h⟩ else 0 : ℕ) : ℤ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hnot : ¬ i.1 < 3 := (Finset.mem_filter.mp hi).2
        simp [hnot]
    rw [htail0, add_zero]
    have hhead : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < 3),
        (a i : ℤ) * ((if h : i.1 < 3 then y ⟨i.1, h⟩ else 0 : ℕ) : ℤ) =
        ∑ j : Fin 3, (a3 j : ℤ) * (y j : ℤ) := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        (fun i hi ↦ ?_)
      have hlt : i.1 < 3 := (Finset.mem_filter.mp hi).2
      rw [dite_eq_left hlt, ha3_eq i hlt]
    rw [hhead, hy]
  -- Now compare the sums of `a i` over `Fin n` vs `a3` plus the tail `i ≥ 3`.
  have hsum_split : ∑ i : Fin n, (a i : ℤ) =
      ∑ j : Fin 3, (a3 j : ℤ) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 3 ≤ i.1), (a i : ℤ) := by
    have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i : Fin n ↦ i.1 < 3) (fun i ↦ (a i : ℤ))).symm
    rw [hsp]
    congr 1
    · refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        (fun i hi ↦ congrArg Nat.cast (ha3_eq i (Finset.mem_filter.mp hi).2))
    · refine Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
  change posFrobenius a ≤ posFrobenius a3 + _
  rw [posFrobenius_def, posFrobenius_def, hsum_split]
  omega

/-! ### 4. Section 5 Quadratic Lower Bound and Theorem 1 -/

/-- Section 5 quadratic lower bound on the three-variable positive denumerant
$p'_{\{a,b,c\}}(t)$ for pairwise coprime positive $a, b, c$ and $t \ge 1$. -/
theorem posDenumerant_three_lower_bound {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c)
    {t : ℕ} (ht : 0 < t) :
    (t : ℝ) ^ 2 / (2 * a * b * c) -
      (t : ℝ) / 2 * (1 / ((a : ℝ) * b) + 1 / ((a : ℝ) * c) + 1 / ((b : ℝ) * c)) +
      (1 / 12 : ℝ) * ((a : ℝ) / (b * c) + (b : ℝ) / (a * c) + (c : ℝ) / (a * b)) -
      (1 / 12 : ℝ) * ((a : ℝ) + b + c) -
      (1 / 6 : ℝ) * (1 / (a : ℝ) + 1 / b + 1 / c) ≤
      (Nat.posDenumerant ![a, b, c] t : ℝ) := by
  have hre := congrArg Complex.re (Nat.posDenumerant_three_eq ha hb hc hab hac hbc ht)
  have hnat : ((Nat.posDenumerant ![a, b, c] t : ℂ)).re = (Nat.posDenumerant ![a, b, c] t : ℝ) :=
    Complex.natCast_re _
  rw [hnat] at hre
  have hreal_part :
      (((t : ℂ) ^ 2 / (2 * a * b * c) -
        (t : ℂ) / 2 * (1 / ((a : ℂ) * b) + 1 / ((a : ℂ) * c) + 1 / ((b : ℂ) * c)) +
        (1 / 12 : ℂ) * (3 / (a : ℂ) + 3 / b + 3 / c +
          (a : ℂ) / (b * c) + (b : ℂ) / (a * c) + (c : ℂ) / (a * b)) +
        GaussSum.fourierDedekindSum (t : ℤ) ![(a : ℤ), (b : ℤ)] c +
        GaussSum.fourierDedekindSum (t : ℤ) ![(a : ℤ), (c : ℤ)] b +
        GaussSum.fourierDedekindSum (t : ℤ) ![(b : ℤ), (c : ℤ)] a)).re =
      (t : ℝ) ^ 2 / (2 * a * b * c) -
        (t : ℝ) / 2 * (1 / ((a : ℝ) * b) + 1 / ((a : ℝ) * c) + 1 / ((b : ℝ) * c)) +
        (1 / 12 : ℝ) * (3 / (a : ℝ) + 3 / b + 3 / c +
          (a : ℝ) / (b * c) + (b : ℝ) / (a * c) + (c : ℝ) / (a * b)) +
        (GaussSum.fourierDedekindSum (t : ℤ) ![(a : ℤ), (b : ℤ)] c).re +
        (GaussSum.fourierDedekindSum (t : ℤ) ![(a : ℤ), (c : ℤ)] b).re +
        (GaussSum.fourierDedekindSum (t : ℤ) ![(b : ℤ), (c : ℤ)] a).re := by
    have hpoly :
        ((t : ℂ) ^ 2 / (2 * a * b * c) -
          (t : ℂ) / 2 * (1 / ((a : ℂ) * b) + 1 / ((a : ℂ) * c) + 1 / ((b : ℂ) * c)) +
          (1 / 12 : ℂ) * (3 / (a : ℂ) + 3 / b + 3 / c +
            (a : ℂ) / (b * c) + (b : ℂ) / (a * c) + (c : ℂ) / (a * b))) =
        (((t : ℝ) ^ 2 / (2 * a * b * c) -
          (t : ℝ) / 2 * (1 / ((a : ℝ) * b) + 1 / ((a : ℝ) * c) + 1 / ((b : ℝ) * c)) +
          (1 / 12 : ℝ) * (3 / (a : ℝ) + 3 / b + 3 / c +
            (a : ℝ) / (b * c) + (b : ℝ) / (a * c) + (c : ℝ) / (a * b)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [Complex.add_re, Complex.add_re, Complex.add_re, hpoly, Complex.ofReal_re]
  rw [hreal_part] at hre
  have hs1 := GaussSum.neg_le_re_fourierDedekindSum_two hc (t := (t : ℤ))
    hac.isCoprime hbc.isCoprime
  have hs2 := GaussSum.neg_le_re_fourierDedekindSum_two hb (t := (t : ℤ))
    hab.isCoprime hbc.symm.isCoprime
  have hs3 := GaussSum.neg_le_re_fourierDedekindSum_two ha (t := (t : ℤ))
    hab.symm.isCoprime hac.symm.isCoprime
  rw [hre]
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have halg :
      (1 / 12 : ℝ) * (3 / (a : ℝ) + 3 / b + 3 / c +
        (a : ℝ) / (b * c) + (b : ℝ) / (a * c) + (c : ℝ) / (a * b)) +
        (-(c : ℝ) / 12 - 5 / (12 * c)) + (-(b : ℝ) / 12 - 5 / (12 * b)) +
        (-(a : ℝ) / 12 - 5 / (12 * a)) =
      (1 / 12 : ℝ) * ((a : ℝ) / (b * c) + (b : ℝ) / (a * c) + (c : ℝ) / (a * b)) -
        (1 / 12 : ℝ) * ((a : ℝ) + b + c) - (1 / 6 : ℝ) * (1 / (a : ℝ) + 1 / b + 1 / c) := by
    field_simp [ha0, hb0, hc0]; ring
  linarith

/-- Three-variable bound on $F^*(a, b, c)$ from Section 5 of `arXiv:2312.15227`:
for pairwise coprime positive $a, b, c$,
$$F^*(a, b, c) \le \frac{1}{2}(a + b + c) + \frac{1}{2}\sqrt{\frac{1}{3}(a+b+c)(a+b+c+2abc)
  + \frac{8}{3}(ab + bc + ca)}.$$ -/
theorem posFrobenius_three_le {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c) :
    (posFrobenius ![a, b, c] : ℝ) ≤
      ((a : ℝ) + b + c) / 2 +
        Real.sqrt (((a : ℝ) + b + c) * ((a : ℝ) + b + c + 2 * a * b * c) / 3 +
          8 * ((a : ℝ) * b + b * c + c * a) / 3) / 2 := by
  have hprim : IsPrimitiveVec ![a, b, c] := by
    rw [isPrimitiveVec_def]
    refine ⟨by decide, fun i ↦ by fin_cases i <;> assumption, ?_⟩
    have h0 : Finset.univ.gcd ![a, b, c] ∣ a :=
      Finset.gcd_dvd (f := ![a, b, c]) (Finset.mem_univ (0 : Fin 3))
    have h1 : Finset.univ.gcd ![a, b, c] ∣ b :=
      Finset.gcd_dvd (f := ![a, b, c]) (Finset.mem_univ (1 : Fin 3))
    exact Nat.eq_one_of_dvd_one (hab ▸ Nat.dvd_gcd h0 h1)
  let R : ℝ := ((a : ℝ) + b + c) * ((a : ℝ) + b + c + 2 * a * b * c) / 3 +
    8 * ((a : ℝ) * b + b * c + c * a) / 3
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hR_nonneg : 0 ≤ R := by dsimp only [R]; positivity
  refine posFrobenius_le_of_forall_posDenumerant_pos hprim fun t ht ↦ ?_
  have hsqrt_nonneg : 0 ≤ Real.sqrt R := Real.sqrt_nonneg R
  have ht_pos_R : (0 : ℝ) < (t : ℝ) := by
    have : (0 : ℝ) < ((a : ℝ) + b + c) / 2 := by positivity
    change ((a : ℝ) + b + c) / 2 + Real.sqrt R / 2 < (t : ℝ) at ht
    linarith
  have ht_pos : (0 : ℤ) < t := Int.cast_pos.mp ht_pos_R
  lift t to ℕ using ht_pos.le
  have htN : 0 < t := by exact_mod_cast ht_pos
  have hlb := posDenumerant_three_lower_bound ha hb hc hab hac hbc htN
  have ht' : ((a : ℝ) + b + c) / 2 + Real.sqrt R / 2 < (t : ℝ) := by
    simpa only [Int.cast_natCast] using ht
  have hdiff : Real.sqrt R < 2 * (t : ℝ) - ((a : ℝ) + b + c) := by linarith
  have hsq : R < (2 * (t : ℝ) - ((a : ℝ) + b + c)) ^ 2 := by
    have h1 := sq_lt_sq' (by linarith) hdiff
    rwa [Real.sq_sqrt hR_nonneg] at h1
  have hquad_pos : 0 < (t : ℝ) ^ 2 / (2 * a * b * c) -
      (t : ℝ) / 2 * (1 / ((a : ℝ) * b) + 1 / ((a : ℝ) * c) + 1 / ((b : ℝ) * c)) +
      (1 / 12 : ℝ) * ((a : ℝ) / (b * c) + (b : ℝ) / (a * c) + (c : ℝ) / (a * b)) -
      (1 / 12 : ℝ) * ((a : ℝ) + b + c) -
      (1 / 6 : ℝ) * (1 / (a : ℝ) + 1 / b + 1 / c) := by
    have hident :
        (t : ℝ) ^ 2 / (2 * a * b * c) -
          (t : ℝ) / 2 * (1 / ((a : ℝ) * b) + 1 / ((a : ℝ) * c) + 1 / ((b : ℝ) * c)) +
          (1 / 12 : ℝ) * ((a : ℝ) / (b * c) + (b : ℝ) / (a * c) + (c : ℝ) / (a * b)) -
          (1 / 12 : ℝ) * ((a : ℝ) + b + c) -
          (1 / 6 : ℝ) * (1 / (a : ℝ) + 1 / b + 1 / c) =
        ((2 * (t : ℝ) - ((a : ℝ) + b + c)) ^ 2 - R) / (8 * a * b * c) := by
      dsimp only [R]; field_simp [haR.ne', hbR.ne', hcR.ne']; ring
    rw [hident]
    exact div_pos (by linarith) (by positivity)
  have hdenR : (0 : ℝ) < (Nat.posDenumerant ![a, b, c] t : ℝ) := lt_of_lt_of_le hquad_pos hlb
  exact Nat.cast_pos.mp hdenR

/-- **Theorem 1** (`Corrected_Beck_bound`, Sections 3 and 5 of `arXiv:2312.15227`):
if $\mathbf{a} = (a_1, \dots, a_n)^\top$ satisfies the pairwise-coprime condition (2) with
$n \ge 3$, then $F(\mathbf{a}) \le UB_1(\mathbf{a})$ (note that monotonicity $a_1 \le \dots
\le a_n$ is not needed for validity of $UB_1(\mathbf{a})$, though choosing the three smallest
entries minimizes the bound). -/
theorem frobenius_le_ub1 {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℕ}
    (ha : IsPairwiseCoprimeVec a) :
    (Nat.genFrobenius a 0 : ℝ) ≤ ub1 hn a := by
  let a0 := a ⟨0, by omega⟩
  let a1 := a ⟨1, by omega⟩
  let a2 := a ⟨2, by omega⟩
  have hred := posFrobenius_le_first_three_add_tail hn ha
  have h3 := posFrobenius_three_le (ha.pos ⟨0, by omega⟩) (ha.pos ⟨1, by omega⟩)
    (ha.pos ⟨2, by omega⟩) (ha.coprime (by simp)) (ha.coprime (by simp)) (ha.coprime (by simp))
  have hsum_split : ∑ i : Fin n, (a i : ℤ) =
      (a0 : ℤ) + a1 + a2 +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 3 ≤ i.1), (a i : ℤ) := by
    have hsp := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i : Fin n ↦ i.1 < 3) (fun i ↦ (a i : ℤ))).symm
    rw [hsp]
    congr 1
    · have hfin : Finset.univ.filter (fun i : Fin n ↦ i.1 < 3) =
          {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hfin, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      ring
    · refine Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
  have hredR : (posFrobenius a : ℝ) ≤
      (posFrobenius ![a0, a1, a2] : ℝ) +
        ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 3 ≤ i.1), (a i : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast hred
  have hposa : (posFrobenius a : ℝ) =
      (Nat.genFrobenius a 0 : ℝ) + (a0 : ℝ) + a1 + a2 +
        ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 3 ≤ i.1), (a i : ℤ) : ℤ) : ℝ) := by
    rw [posFrobenius_def, hsum_split]; push_cast; ring
  rw [ub1_def, ub1Triple_def]
  change (Nat.genFrobenius a 0 : ℝ) ≤
    (Real.sqrt (((a0 : ℝ) + a1 + a2) * ((a0 : ℝ) + a1 + a2 + 2 * a0 * a1 * a2) / 3 +
      8 * ((a0 : ℝ) * a1 + a1 * a2 + a2 * a0) / 3) - a0 - a1 - a2) / 2
  linarith

end Papers.arxiv_2312_15227
