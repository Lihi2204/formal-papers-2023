module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Ghosh, Sudhan Majhi, Shubhabrata
   Paul, "A Direct Construction of Optimal 2D-ZCACS with Flexible Array Size and Large Set
   Size", arXiv:2301.02400 (v1), https://arxiv.org/abs/2301.02400. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02400.MainTheorem
import Mathlib.Tactic.Linarith

/-!
# Example 1 and Remarks 1–6 of `arXiv:2301.02400v1`

This module formalizes Example 1 (`sn-article.tex:701-740`) and Remarks 1–6
(`sn-article.tex:763-784`) of Ghosh–Majhi–Paul (`arXiv:2301.02400v1`):

1. **Example 1 (`sn-article.tex:701-740`)** — **Case 1 repair**:
   - The literal text contains two discrepancies: (a) swapped outer coefficient bounds
     $0 \le c_1 < p'_1 = 2$, $0 \le d_1 < q'_1 = 3$ against $p'_1 = 3, q'_1 = 2$, creating a
     zero-lag collision between $d_1 = 0$ and $d'_1 = 2$ (`example1_literal_zero_lag_collision`),
     and (b) duplicate $\mu_{1,2}$ in the phase term $2 \mu_{1,2} y_1$ instead of
     $2 \mu_{1,1} y_1$, creating a nonzero off-zero-lag correlation at $(\tau_1, \tau_2) = (0, 1)$
     for $y_1 = 0, y'_1 = 2$ (`example1_literal_off_zero_lag_nonzero`). Hence the literal
     Example 1 family is not a 2D-ZCACS (`example1_literal_not_isZCACS2D`).
   - With both discrepancies repaired ($0 \le c_1 < 3$, $0 \le d_1 < 2$, and $2 \mu_{1,1} y_1$),
     `example1RepairedS` is an optimal
     $2\text{D}\text{-}(36, 4 \times 9)\text{-}\mathrm{ZCACS}_6^{12 \times 18}$
     (`example1_repaired_isOptimalZCACS2D`).
2. **Remarks 1–6 (`sn-article.tex:763-784`)**:
   - **Remark 1**: `remark1_false` refutes the $r_1 \ge 2$ 1D-ZCCS specialization.
   - **Remark 2**: `remark2_isOptimalTypeIZCCS` confirms the $r_1 = 1$ ZCP-collection
     specialization.
   - **Remark 3**: `remark3_of_s_eq_zero` proves optimality for $s = 0$ ($r_1 = 1$, $l < m$);
     `remark3_false_of_s_ge_one` refutes $s \ge 1$ ($r_1 \ge 2$).
   - **Remark 4**: `remark4_cardinality_eq` confirms the set-size equality from (4) for all
     parameters; `remark4_optimality_iff` characterizes optimality by the unit-exponent regime.
   - **Remark 5**: `remark5_optimal_1DZCCS_iff` proves the $a=a'=1, p_1=p'_1=1$ 1D-ZCCS
     specialization is optimal iff $\forall j,\, r_j = 1$.
   - **Remark 6**: `remark6_setSize_eq` proves set size $2 \prod_{j=1}^b q_j^2$, while
     `remark6_false_of_pos` refutes the 2D-ZCACS property for $b \ge 1$ ($r_j = 2$).

## Source correspondence

* `sn-article.tex`:
  - Example 1 (`sn-article.tex:701-740`): `example1LiteralS`,
    `example1_literal_zero_lag_collision`, `example1_literal_off_zero_lag_nonzero`,
    `example1_literal_not_isZCACS2D`, `example1RepairedS`, `example1_repaired_isOptimalZCACS2D`.
  - Remarks 1–6 (`sn-article.tex:763-784`): `remark1_false`, `remark2_isOptimalTypeIZCCS`,
    `remark3_of_s_eq_zero`, `remark3_false_of_s_ge_one`, `remark4_cardinality_eq`,
    `remark4_optimality_iff`, `remark5_optimal_1DZCCS_iff`, `remark6_setSize_eq`,
    `remark6_false_of_pos`.

## Formalization Notes

* **Example 1 (`sn-article.tex:717,726,737`)**: swapped bounds $(c_1 < 2, d_1 < 3)$ and repeated
  $\mu_{1,2}$ in $2 \mu_{1,2} y_1$ (Case 1).
* **Remarks 1, 3 ($s \ge 1$), 4, 5 ($r_j \ge 2$), 6 ($b \ge 1$)**: inherit Theorem 1's Case-2
  zero-lag collision whenever some prime base has exponent $\ge 2$.
-/

public section

open PaperLib
open scoped BigOperators

namespace Papers.arxiv_2301_02400

section Example1

/-- Parameter vector $p = (2)$ for Example 1 (`sn-article.tex:701-740`). -/
def ex1P : Fin 1 → ℕ := fun _ ↦ 2
/-- Inner row exponent `m₁ = 2` for Example 1. -/
def ex1M : Fin 1 → ℕ := fun _ ↦ 2
/-- Inner row parameter `k₁ = 1` for Example 1. -/
def ex1K : Fin 1 → ℕ := fun _ ↦ 1
/-- Inner column base `q₁ = 3` for Example 1. -/
def ex1Q : Fin 1 → ℕ := fun _ ↦ 3
/-- Inner column exponent `n₁ = 2` for Example 1. -/
def ex1N : Fin 1 → ℕ := fun _ ↦ 2
/-- Inner column parameter `r₁ = 1` for Example 1. -/
def ex1R : Fin 1 → ℕ := fun _ ↦ 1
/-- Outer row block size `p'₁ = 3` for Example 1. -/
def ex1P' : Fin 1 → ℕ := fun _ ↦ 3
/-- Outer column block size `q'₁ = 2` for Example 1. -/
def ex1Q' : Fin 1 → ℕ := fun _ ↦ 2

private lemma ex1P_pos : ∀ i, 0 < ex1P i := fun _ ↦ by norm_num [ex1P]
private lemma ex1Q_pos : ∀ j, 0 < ex1Q j := fun _ ↦ by norm_num [ex1Q]
private lemma ex1M_ge : ∀ i, 1 ≤ ex1M i := fun _ ↦ by norm_num [ex1M]
private lemma ex1N_ge : ∀ j, 1 ≤ ex1N j := fun _ ↦ by norm_num [ex1N]
private lemma ex1K_ge : ∀ i, 1 ≤ ex1K i := fun _ ↦ by norm_num [ex1K]
private lemma ex1R_ge : ∀ j, 1 ≤ ex1R j := fun _ ↦ by norm_num [ex1R]
private lemma ex1P'_pos : ∀ i', 0 < ex1P' i' := fun _ ↦ by norm_num [ex1P']
private lemma ex1Q'_pos : ∀ j', 0 < ex1Q' j' := fun _ ↦ by norm_num [ex1Q']

/-- Row permutation $\pi_1 = (0\; 1)$ matching $b_t^{\theta,\mathbf{c},\mathbf{d}}$ in
Example 1. -/
def ex1Pi : ∀ i : Fin 1, Equiv.Perm (Fin (ex1M i)) :=
  fun _ ↦ Equiv.swap ⟨0, by norm_num [ex1M]⟩ ⟨1, by norm_num [ex1M]⟩

/-- Column permutation $\sigma_1 = (0\; 1)$ matching $2 \mu_{1,2} s_1$ in Example 1. -/
def ex1Sigma : ∀ j : Fin 1, Equiv.Perm (Fin (ex1N j)) :=
  fun _ ↦ Equiv.swap ⟨0, by norm_num [ex1N]⟩ ⟨1, by norm_num [ex1N]⟩

/-- Linear row coefficients $d_{1,1} = 1, d_{1,2} = 2$ in Example 1. -/
def ex1D : ∀ i : Fin 1, Fin (ex1M i) → ℤ := fun _ ↦ ![(1 : ℤ), 2]

/-- Linear column coefficients $c_{1,1} = 2, c_{1,2} = 1$ in Example 1. -/
def ex1C : ∀ j : Fin 1, Fin (ex1N j) → ℤ := fun _ ↦ ![(2 : ℤ), 1]

/-- Repaired Example 1 array family (`proposedFamilyS` with $0 \le c_1 < 3$, $0 \le d_1 < 2$, and
$2 \mu_{1,1} y_1$). -/
noncomputable def example1RepairedS :
    Fin 36 → Fin 6 → Matrix (Fin 12) (Fin 18) ℂ :=
  proposedFamilyS ex1P ex1M ex1K ex1Q ex1N ex1R ex1P' ex1Q'
    ex1P_pos ex1Q_pos ex1M_ge ex1N_ge ex1P'_pos ex1Q'_pos ex1Pi ex1Sigma ex1D ex1C (fun _ ↦ 0)

/-- Repaired Example 1 forms an optimal $2\text{D}\text{-}(36, 4 \times 9)\text{-}
\mathrm{ZCACS}_6^{12 \times 18}$. -/
theorem example1_repaired_isOptimalZCACS2D :
    InformationTheory.IsOptimalZCACS2D 36 6 4 9 12 18 example1RepairedS := by
  have hopt := theorem1_unit_regime_isOptimalZCACS2D ex1P ex1M ex1K ex1Q ex1N ex1R ex1P' ex1Q'
    ex1P_pos ex1Q_pos ex1M_ge ex1N_ge ex1K_ge ex1R_ge ex1P'_pos ex1Q'_pos
    (fun _ ↦ Or.inr rfl) (fun _ ↦ Or.inr rfl) ex1Pi ex1Sigma ex1D ex1C (fun _ ↦ 0)
  have h1 : setSizeVal ex1P ex1K ex1Q ex1R ex1P' ex1Q' = 36 := by decide
  have h2 : alphaVal ex1P ex1K ex1Q ex1R = 6 := by decide
  have h3 : innerRowLen ex1P ex1M = 4 := by decide
  have h4 : innerColLen ex1Q ex1N = 9 := by decide
  have h5 : outerRowLen ex1P' * innerRowLen ex1P ex1M = 12 := by decide
  have h6 : outerColLen ex1Q' * innerColLen ex1Q ex1N = 18 := by decide
  rw [InformationTheory.isOptimalZCACS2D_iff] at hopt ⊢
  refine ⟨?_, ?_⟩
  · refine (InformationTheory.isZCACS2D_congr h1 h2 h3 h4 h5 h6 ?_).mp hopt.1
    intro k θ g i
    rfl
  · rfl

/-- Literal Example 1 phase exponent $b_t^{\theta,\mathbf{c},\mathbf{d}}$ as printed in
`sn-article.tex:706-726`, with literal bounds $(x_1, y_1, c_1, d_1) \in
\mathrm{Fin}\,2 \times \mathrm{Fin}\,3 \times \mathrm{Fin}\,2 \times \mathrm{Fin}\,3$
and repeated $\mu_{1,2} y_1$ in place of $\mu_{1,1} y_1$. -/
def example1LiteralBFun (idx : Fin 2 × Fin 3 × Fin 2 × Fin 3) (θ : Fin 2 × Fin 3)
    (γ' : Fin 12) (μ' : Fin 18) : ℤ :=
  let γ11 : ℤ := ((γ'.val % 4) % 2 : ℕ)
  let γ12 : ℤ := (((γ'.val % 4) / 2) % 2 : ℕ)
  let γ'1 : ℤ := (γ'.val / 4 : ℕ)
  let μ11 : ℤ := ((μ'.val % 9) % 3 : ℕ)
  let μ12 : ℤ := (((μ'.val % 9) / 3) % 3 : ℕ)
  let μ'1 : ℤ := (μ'.val / 9 : ℕ)
  let fVal : ℤ := 3 * γ12 * γ11 + γ11 + 2 * γ12 + 2 * μ12 * μ11 + 2 * μ11 + μ12
  let MVal : ℤ := fVal + 2 * (idx.2.2.1.val : ℤ) * γ'1 + 3 * (idx.2.2.2.val : ℤ) * μ'1
  MVal + 3 * γ12 * (θ.1.val : ℤ) + 2 * μ12 * (θ.2.val : ℤ) +
    3 * γ11 * (idx.1.val : ℤ) + 2 * μ12 * (idx.2.1.val : ℤ)

/-- Literal Example 1 array family $\Omega_t^{\mathbf{c},\mathbf{d}}$ over $\mathbb{Z}_6$,
indexed over `θ : Fin 6` via `finProdFinEquiv.symm θ = (r₁, s₁)`. -/
noncomputable def example1LiteralS (idx : Fin 2 × Fin 3 × Fin 2 × Fin 3) :
    Fin 6 → Matrix (Fin 12) (Fin 18) ℂ :=
  fun θ ↦ phaseMatrix 6 (by norm_num) (example1LiteralBFun idx (finProdFinEquiv.symm θ))

/-- Literal Example 1 defect (a): swapping $p'_1 = 3, q'_1 = 2$ to $c_1 < 2, d_1 < 3$ creates a
zero-lag collision between $(x_1, y_1, c_1, d_1) = (0, 0, 0, 0)$ and $(0, 0, 0, 2)$ with
cross-correlation $1296 \neq 0$. -/
theorem example1_literal_zero_lag_collision :
    ((0, 0, 0, 0) : Fin 2 × Fin 3 × Fin 2 × Fin 3) ≠ (0, 0, 0, 2) ∧
      InformationTheory.codeCrossCorr2D
        (example1LiteralS (0, 0, 0, 0)) (example1LiteralS (0, 0, 0, 2)) 0 0 = (1296 : ℂ) := by
  refine ⟨by decide, ?_⟩
  rw [InformationTheory.codeCrossCorr2D_apply]
  have hterm : ∀ (θ : Fin 6) (γ' : Fin 12) (μ' : Fin 18),
      example1LiteralS (0, 0, 0, 0) θ γ' μ' *
        star (example1LiteralS (0, 0, 0, 2) θ γ' μ') = 1 := by
    intro θ γ' μ'
    rw [example1LiteralS, example1LiteralS, phaseMatrix_apply, phaseMatrix_apply,
      omegaRoot_zpow_sub_eq]
    have hdiff : example1LiteralBFun (0, 0, 0, 0) (finProdFinEquiv.symm θ) γ' μ' -
        example1LiteralBFun (0, 0, 0, 2) (finProdFinEquiv.symm θ) γ' μ' =
        -6 * (μ'.val / 9 : ℕ) := by
      dsimp only [example1LiteralBFun]
      simp only [Fin.val_zero, Fin.val_two]
      ring
    have hz : ((example1LiteralBFun (0, 0, 0, 0) (finProdFinEquiv.symm θ) γ' μ' -
        example1LiteralBFun (0, 0, 0, 2) (finProdFinEquiv.symm θ) γ' μ' : ℤ) : ZMod 6) = 0 := by
      rw [hdiff, Int.cast_mul]
      have h6 : ((-6 : ℤ) : ZMod 6) = 0 := by decide
      rw [h6, zero_mul]
    rw [hz, InformationTheory.rootOfUnity_zero]
  simp only [Matrix.aperiodicCrossCorr2D_zero', hterm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  norm_num

private def ex1OffLagPhase (s₁ : ℕ) (μ : ℕ) : ℤ :=
  let μ11 : ℤ := (μ % 3 : ℕ)
  let μ12 : ℤ := ((μ % 9) / 3 % 3 : ℕ)
  let μ11' : ℤ := ((μ + 1) % 3 : ℕ)
  let μ12' : ℤ := (((μ + 1) % 9) / 3 % 3 : ℕ)
  (2 * μ12 * μ11 + 2 * μ11 + μ12) - (2 * μ12' * μ11' + 2 * μ11' + μ12') - 4 * μ12' +
    2 * (μ12 - μ12') * (s₁ : ℤ)

private lemma ex1_step_mod3_eq2 (μ : Fin 17) (hμ : μ.val % 3 = 2) :
    ((μ.val + 1) % 9) / 3 % 3 ≠ (μ.val % 9) / 3 % 3 := by
  revert μ hμ
  decide

private lemma ex1_step_mod3_ne2 (μ : Fin 17) (hμ : μ.val % 3 ≠ 2) :
    (μ.val + 1) % 9 = μ.val % 9 + 1 ∧
      ((μ.val + 1) % 9) / 3 % 3 = (μ.val % 9) / 3 % 3 ∧
      (μ.val + 1) % 3 = μ.val % 3 + 1 := by
  revert μ hμ
  decide

private lemma ex1_filter_ne2_card :
    (Finset.univ.filter (fun μ : Fin 17 ↦ μ.val % 3 ≠ 2)).card = 12 := by
  decide

/-- Literal Example 1 defect (b): the repeated $\mu_{1,2}$ in $2 \mu_{1,2} y_1$ creates a nonzero
off-zero-lag cross-correlation at $(\tau_1, \tau_2) = (0, 1) \in (-4, 4) \times (-9, 9)$ between
$(x_1, y_1, c_1, d_1) = (0, 0, 0, 0)$ and $(0, 2, 0, 0)$. -/
theorem example1_literal_off_zero_lag_nonzero :
    InformationTheory.codeCrossCorr2D
      (example1LiteralS (0, 0, 0, 0)) (example1LiteralS (0, 2, 0, 0)) 0 1 ≠ 0 := by
  rw [InformationTheory.codeCrossCorr2D_apply]
  have hsum_prod :
      (∑ θ : Fin 6, Matrix.aperiodicCrossCorr2D'
        (example1LiteralS (0, 0, 0, 0) θ) (example1LiteralS (0, 2, 0, 0) θ) 0 1) =
      ∑ θ : Fin 2 × Fin 3, Matrix.aperiodicCrossCorr2D'
        (phaseMatrix 6 (by norm_num) (example1LiteralBFun (0, 0, 0, 0) θ))
        (phaseMatrix 6 (by norm_num) (example1LiteralBFun (0, 2, 0, 0) θ)) 0 1 :=
    Fintype.sum_equiv finProdFinEquiv.symm _
      (fun θ : Fin 2 × Fin 3 ↦ Matrix.aperiodicCrossCorr2D'
        (phaseMatrix 6 (by norm_num) (example1LiteralBFun (0, 0, 0, 0) θ))
        (phaseMatrix 6 (by norm_num) (example1LiteralBFun (0, 2, 0, 0) θ)) 0 1)
      (fun θ ↦ by dsimp only [example1LiteralS])
  rw [hsum_prod]
  have hstep : ∀ (θ : Fin 2 × Fin 3),
      Matrix.aperiodicCrossCorr2D'
        (phaseMatrix 6 (by norm_num) (example1LiteralBFun (0, 0, 0, 0) θ))
        (phaseMatrix 6 (by norm_num) (example1LiteralBFun (0, 2, 0, 0) θ)) 0 1 =
      12 * ∑ μ : Fin 17,
        InformationTheory.rootOfUnity 6 (by norm_num) ((ex1OffLagPhase θ.2.val μ.val : ℤ) :
          ZMod 6) := by
    intro θ
    rw [Matrix.aperiodicCrossCorr2D_of_nonneg_nonneg' _ _ le_rfl (by norm_num)]
    simp only [Int.toNat_zero, Int.toNat_one, Nat.sub_zero, add_zero]
    have hconst : ∀ (γ' : Fin 12) (μ : Fin 17),
        phaseMatrix 6 (by norm_num) (example1LiteralBFun (0, 0, 0, 0) θ) ⟨γ'.val, γ'.isLt⟩
            ⟨μ.val, by omega⟩ *
          star (phaseMatrix 6 (by norm_num) (example1LiteralBFun (0, 2, 0, 0) θ) ⟨γ'.val, γ'.isLt⟩
            ⟨μ.val + 1, by omega⟩) =
        InformationTheory.rootOfUnity 6 (by norm_num)
          ((ex1OffLagPhase θ.2.val μ.val : ℤ) : ZMod 6) := by
      intro γ' μ
      rw [phaseMatrix_apply, phaseMatrix_apply, omegaRoot_zpow_sub_eq]
      congr 1
      have hsub : example1LiteralBFun (0, 0, 0, 0) θ ⟨γ'.val, γ'.isLt⟩ ⟨μ.val, by omega⟩ -
          example1LiteralBFun (0, 2, 0, 0) θ ⟨γ'.val, γ'.isLt⟩ ⟨μ.val + 1, by omega⟩ =
          ex1OffLagPhase θ.2.val μ.val := by
        dsimp only [example1LiteralBFun, ex1OffLagPhase]
        simp only [Fin.val_zero, Fin.val_two]
        have hm1 : (μ.val % 9) % 3 = μ.val % 3 := Nat.mod_mod_of_dvd _ (by decide)
        have hm2 : ((μ.val + 1) % 9) % 3 = (μ.val + 1) % 3 := Nat.mod_mod_of_dvd _ (by decide)
        rw [hm1, hm2]
        ring
      rw [hsub]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  simp_rw [hstep, ← Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ μ : Fin 17,
      (∑ s : Fin 3,
        InformationTheory.rootOfUnity 6 (by norm_num)
          ((ex1OffLagPhase s.val μ.val : ℤ) : ZMod 6)) =
      if μ.val % 3 ≠ 2 then 3 * InformationTheory.rootOfUnity 6 (by norm_num) 4 else 0 := by
    intro μ
    by_cases hmod : μ.val % 3 = 2
    · rw [ite_eq_right (not_not.mpr hmod)]
      let diff : ℤ := (((μ.val % 9) / 3 % 3 : ℕ) : ℤ) -
        ((((μ.val + 1) % 9) / 3 % 3 : ℕ) : ℤ)
      have hne_b : ((μ.val + 1) % 9) / 3 % 3 ≠ (μ.val % 9) / 3 % 3 := ex1_step_mod3_eq2 μ hmod
      have hlt1 : (μ.val % 9) / 3 % 3 < 3 := Nat.mod_lt _ (by decide)
      have hlt2 : ((μ.val + 1) % 9) / 3 % 3 < 3 := Nat.mod_lt _ (by decide)
      have hdvd : ¬ ((3 : ℤ) ∣ diff) := by
        rintro ⟨k, hk⟩
        dsimp only [diff] at hk
        omega
      let base : ℤ :=
        (2 * (((μ.val % 9) / 3 % 3 : ℕ) : ℤ) * ((μ.val % 3 : ℕ) : ℤ) +
          2 * ((μ.val % 3 : ℕ) : ℤ) + (((μ.val % 9) / 3 % 3 : ℕ) : ℤ)) -
        (2 * ((((μ.val + 1) % 9) / 3 % 3 : ℕ) : ℤ) * (((μ.val + 1) % 3 : ℕ) : ℤ) +
          2 * (((μ.val + 1) % 3 : ℕ) : ℤ) + ((((μ.val + 1) % 9) / 3 % 3 : ℕ) : ℤ)) -
        4 * ((((μ.val + 1) % 9) / 3 % 3 : ℕ) : ℤ)
      have hphase : ∀ s : Fin 3, ex1OffLagPhase s.val μ.val = base + 2 * diff * (s.val : ℤ) := by
        intro s
        dsimp only [ex1OffLagPhase, base, diff]
      have hsplit : ∀ s : Fin 3,
          InformationTheory.rootOfUnity 6 (by norm_num)
            ((ex1OffLagPhase s.val μ.val : ℤ) : ZMod 6) =
          InformationTheory.rootOfUnity 6 (by norm_num) (base : ZMod 6) *
            InformationTheory.rootOfUnity 3 (by norm_num)
              ((diff : ZMod 3) * (s.val : ZMod 3)) := by
        intro s
        rw [hphase s, Int.cast_add, InformationTheory.rootOfUnity_add (by norm_num)]
        congr 1
        have hmul : ((2 * diff * (s.val : ℤ) : ℤ) : ZMod 6) =
            ((6 / 3 : ℕ) : ZMod 6) * (((diff * (s.val : ℤ) : ℤ) : ZMod 6)) := by
          rw [Int.cast_mul, Int.cast_mul, Int.cast_mul]
          norm_num
          ring
        rw [hmul, InformationTheory.rootOfUnity_mul_div (by norm_num) (by norm_num) (by decide)]
        congr 1
        rw [Int.cast_mul, Int.cast_natCast]
      simp_rw [hsplit, ← Finset.mul_sum]
      rw [InformationTheory.sum_rootOfUnity_eq_zero (by decide) hdvd, mul_zero]
    · rw [ite_eq_left hmod]
      obtain ⟨_, hb, ha⟩ := ex1_step_mod3_ne2 μ hmod
      have hexp : ∀ s : Fin 3,
          ((ex1OffLagPhase s.val μ.val : ℤ) : ZMod 6) = 4 := by
        intro s
        have halg : ex1OffLagPhase s.val μ.val =
            -6 * (((μ.val % 9) / 3 % 3 : ℕ) : ℤ) - 2 := by
          dsimp only [ex1OffLagPhase]
          rw [hb, ha, Nat.cast_add, Nat.cast_one]
          ring
        rw [halg, Int.cast_sub, Int.cast_mul]
        have h6 : ((-6 : ℤ) : ZMod 6) = 0 := by decide
        have h4 : (-(2 : ZMod 6) : ZMod 6) = 4 := by decide
        rw [h6, zero_mul, zero_sub, Int.cast_ofNat]
        exact h4
      simp_rw [hexp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
  simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.sum_const, ex1_filter_ne2_card, nsmul_eq_mul]
  have hroot : InformationTheory.rootOfUnity 6 (by norm_num) 4 ≠ 0 := by
    intro h0
    have hn := InformationTheory.norm_rootOfUnity (by norm_num : 0 < 6) 4
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  intro htot
  have hmul0 : (12 : ℂ) * ((2 : ℂ) * ((12 : ℂ) * (3 *
      InformationTheory.rootOfUnity 6 (by norm_num) 4))) = 0 := by
    simpa [mul_assoc] using htot
  have hnz1 : (12 : ℂ) ≠ 0 := by norm_num
  have hnz2 : (2 : ℂ) ≠ 0 := by norm_num
  have hnz3 : (3 : ℂ) ≠ 0 := by norm_num
  rcases mul_eq_zero.mp hmul0 with h | h
  · exact hnz1 h
  · rcases mul_eq_zero.mp h with h | h
    · exact hnz2 h
    · rcases mul_eq_zero.mp h with h | h
      · exact hnz1 h
      · rcases mul_eq_zero.mp h with h | h
        · exact hnz3 h
        · exact hroot h

/-- Decode an outer/inner Example 1 code index `Fin 36` into $(x_1, y_1, c_1, d_1)$ under the
literal printed bounds $0 \le x_1 < 2, 0 \le y_1 < 3, 0 \le c_1 < 2, 0 \le d_1 < 3$. -/
def example1LiteralDecode (idx : Fin 36) : Fin 2 × Fin 3 × Fin 2 × Fin 3 :=
  let p : Fin 6 × Fin 6 := finProdFinEquiv.symm idx
  let c1 : Fin 2 := ⟨p.2.val / 3, Nat.div_lt_of_lt_mul p.2.isLt⟩
  let d1 : Fin 3 := ⟨p.2.val % 3, Nat.mod_lt _ (by decide)⟩
  let x1 : Fin 2 := ⟨p.1.val / 3, Nat.div_lt_of_lt_mul p.1.isLt⟩
  let y1 : Fin 3 := ⟨p.1.val % 3, Nat.mod_lt _ (by decide)⟩
  (x1, y1, c1, d1)

/-- Neither defect of literal Example 1 satisfies the 2D-ZCACS property. -/
theorem example1_literal_not_isZCACS2D :
    ¬ InformationTheory.IsZCACS2D 36 6 4 9 12 18
        (fun idx ↦ example1LiteralS (example1LiteralDecode idx)) := by
  intro hzc
  rw [InformationTheory.isZCACS2D_iff] at hzc
  let idx₁ : Fin 36 := @finProdFinEquiv 6 6 (⟨0, by decide⟩, ⟨0, by decide⟩)
  let idx₂ : Fin 36 := @finProdFinEquiv 6 6 (⟨0, by decide⟩, ⟨2, by decide⟩)
  have hne : idx₁ ≠ idx₂ := by decide
  have h0 := (hzc.1 idx₁ idx₂).trans (ite_eq_right hne)
  have hcol := example1_literal_zero_lag_collision.2
  have hd1 : example1LiteralDecode idx₁ = (0, 0, 0, 0) := by decide
  have hd2 : example1LiteralDecode idx₂ = (0, 0, 0, 2) := by decide
  rw [hd1, hd2, hcol] at h0
  norm_num at h0

end Example1

section Remarks

/-- Remark 1 (`sn-article.tex:763-764`): the specialization $a=1, p_1=1, a'=1, p'_1=1, b=1,
q_1=2, b'=l$ with $r_1 \ge 2$ fails the 1D-ZCCS property due to zero-lag collisions. -/
theorem remark1_false {l : ℕ} (m₁ k₁ n₁ r₁ : ℕ) (hm₁ : 1 ≤ m₁) (_hk₁ : 1 ≤ k₁) (hn₁ : 1 ≤ n₁)
    (hr₁ : 2 ≤ r₁) (q' : Fin l → ℕ) (hq' : ∀ j', 0 < q' j')
    (π : ∀ _i : Fin 1, Equiv.Perm (Fin m₁))
    (σ : ∀ _j : Fin 1, Equiv.Perm (Fin n₁))
    (d : ∀ _i : Fin 1, Fin m₁ → ℤ)
    (c : ∀ _j : Fin 1, Fin n₁ → ℤ)
    (dTheta : Fin (alphaVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) (fun _ : Fin 1 ↦ 2)
      (fun _ ↦ r₁)) → ℤ) :
    ¬ InformationTheory.IsTypeIZCCS
        (setSizeVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) (fun _ : Fin 1 ↦ 2) (fun _ ↦ r₁)
          (fun _ : Fin 1 ↦ 1) q')
        (alphaVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) (fun _ : Fin 1 ↦ 2) (fun _ ↦ r₁))
        (innerColLen (fun _ : Fin 1 ↦ 2) (fun _ ↦ n₁))
        (outerColLen q' * innerColLen (fun _ : Fin 1 ↦ 2) (fun _ ↦ n₁))
        (fun idx ↦ InformationTheory.rowArraysToMatrix
          (fun θ ↦ (proposedFamilyS (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁) (fun _ ↦ k₁)
            (fun _ : Fin 1 ↦ 2) (fun _ ↦ n₁) (fun _ ↦ r₁) (fun _ : Fin 1 ↦ 1) q'
            (fun _ ↦ Nat.one_pos) (fun _ ↦ Nat.zero_lt_two)
            (fun _ ↦ hm₁) (fun _ ↦ hn₁) (fun _ ↦ Nat.one_pos) hq'
            π σ d c dTheta idx θ).reindex
            (finCongr (by simp [outerRowLen_def, innerRowLen_def])) (Equiv.refl _))) := by
  intro hzccs
  have hzc := (InformationTheory.isTypeIZCCS_iff_isZCACS2D_one _ _ _ _ _).mp hzccs
  have h1 : innerRowLen (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁) = 1 := by simp [innerRowLen_def]
  have h2 : outerRowLen (fun _ : Fin 1 ↦ 1) * innerRowLen (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁) =
      1 := by
    simp [outerRowLen_def, innerRowLen_def]
  have hzc' := (InformationTheory.isZCACS2D_congr rfl rfl h1.symm rfl h2.symm rfl
    (fun idx θ g i ↦ by
      dsimp only [Matrix.reindex_apply, Equiv.refl_apply, finCongr_apply]
      rfl)).mp hzc
  exact theorem1_disproof_of_exponent_ge_two (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁) (fun _ ↦ k₁)
    (fun _ : Fin 1 ↦ 2) (fun _ ↦ n₁) (fun _ ↦ r₁) (fun _ : Fin 1 ↦ 1) q'
    (fun _ ↦ Nat.one_pos) (fun _ ↦ Nat.zero_lt_two) (fun _ ↦ hm₁) (fun _ ↦ hn₁)
    (fun _ ↦ Nat.one_pos) hq' π σ d c dTheta
    (Or.inr ⟨0, le_rfl, hr₁⟩) hzc'

/-- Remark 2 (`sn-article.tex:766-768`): taking $a=1, p_1=1, a'=1, p'_1=1, b=1, q_1=2, b'=l,
r_1=1$ yields an optimal 1D-$(2\prod q'_i, 2^{n_1})$-$\mathrm{ZCCS}_2^{2^{n_1}\prod q'_i}$
(a collection of ZCPs). -/
theorem remark2_isOptimalTypeIZCCS {l : ℕ} (m₁ k₁ n₁ : ℕ) (hm₁ : 1 ≤ m₁) (hk₁ : 1 ≤ k₁)
    (hn₁ : 1 ≤ n₁) (q' : Fin l → ℕ) (hq' : ∀ j', 0 < q' j')
    (π : ∀ _i : Fin 1, Equiv.Perm (Fin m₁))
    (σ : ∀ _j : Fin 1, Equiv.Perm (Fin n₁))
    (d : ∀ _i : Fin 1, Fin m₁ → ℤ)
    (c : ∀ _j : Fin 1, Fin n₁ → ℤ)
    (dTheta : Fin (alphaVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) (fun _ : Fin 1 ↦ 2)
      (fun _ ↦ 1)) → ℤ) :
    InformationTheory.IsOptimalTypeIZCCS
      (2 * ∏ j', q' j') 2 (2 ^ n₁) ((∏ j', q' j') * 2 ^ n₁)
      (fun idx ↦ InformationTheory.rowArraysToMatrix
        (fun θ ↦ (proposedFamilyS (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁) (fun _ ↦ k₁)
          (fun _ : Fin 1 ↦ 2) (fun _ ↦ n₁) (fun _ ↦ 1) (fun _ : Fin 1 ↦ 1) q'
          (fun _ ↦ Nat.one_pos) (fun _ ↦ Nat.zero_lt_two)
          (fun _ ↦ hm₁) (fun _ ↦ hn₁) (fun _ ↦ Nat.one_pos) hq'
          π σ d c dTheta
          (finCongr (by
            simp [setSizeVal_def, alphaVal_def, outerRowLen_def, outerColLen_def, mul_comm]) idx)
          (finCongr (by simp [alphaVal_def]) θ)).reindex
          (finCongr (by simp [outerRowLen_def, innerRowLen_def]))
          (finCongr (by simp [outerColLen_def, innerColLen_def])))) := by
  have hopt := theorem1_unit_regime_isOptimalZCACS2D
    (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁) (fun _ ↦ k₁) (fun _ : Fin 1 ↦ 2) (fun _ ↦ n₁)
    (fun _ ↦ 1) (fun _ : Fin 1 ↦ 1) q'
    (fun _ ↦ Nat.one_pos) (fun _ ↦ Nat.zero_lt_two) (fun _ ↦ hm₁) (fun _ ↦ hn₁)
    (fun _ ↦ hk₁) (fun _ ↦ le_rfl) (fun _ ↦ Nat.one_pos) hq'
    (fun _ ↦ Or.inl rfl) (fun _ ↦ Or.inr rfl) π σ d c dTheta
  have hK : setSizeVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) (fun _ : Fin 1 ↦ 2) (fun _ ↦ 1)
      (fun _ : Fin 1 ↦ 1) q' = 2 * ∏ j', q' j' := by
    simp [setSizeVal_def, alphaVal_def, outerRowLen_def, outerColLen_def, mul_comm]
  have hS : alphaVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) (fun _ : Fin 1 ↦ 2) (fun _ ↦ 1) = 2 := by
    simp [alphaVal_def]
  have hz₁ : innerRowLen (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁) = 1 := by simp [innerRowLen_def]
  have hz₂ : innerColLen (fun _ : Fin 1 ↦ 2) (fun _ ↦ n₁) = 2 ^ n₁ := by simp [innerColLen_def]
  have hl₁ : outerRowLen (fun _ : Fin 1 ↦ 1) * innerRowLen (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁) =
      1 := by
    simp [outerRowLen_def, innerRowLen_def]
  have hl₂ : outerColLen q' * innerColLen (fun _ : Fin 1 ↦ 2) (fun _ ↦ n₁) =
      (∏ j', q' j') * 2 ^ n₁ := by
    simp [outerColLen_def, innerColLen_def]
  have hopt' : InformationTheory.IsOptimalZCACS2D
      (2 * ∏ j', q' j') 2 1 (2 ^ n₁) 1 ((∏ j', q' j') * 2 ^ n₁)
      (fun idx θ ↦ (proposedFamilyS (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁) (fun _ ↦ k₁)
        (fun _ : Fin 1 ↦ 2) (fun _ ↦ n₁) (fun _ ↦ 1) (fun _ : Fin 1 ↦ 1) q'
        (fun _ ↦ Nat.one_pos) (fun _ ↦ Nat.zero_lt_two)
        (fun _ ↦ hm₁) (fun _ ↦ hn₁) (fun _ ↦ Nat.one_pos) hq'
        π σ d c dTheta (finCongr hK.symm idx) (finCongr hS.symm θ)).reindex
        (finCongr hl₁) (finCongr hl₂)) := by
    rw [InformationTheory.isOptimalZCACS2D_iff] at hopt ⊢
    refine ⟨?_, ?_⟩
    · refine (InformationTheory.isZCACS2D_congr hK hS hz₁ hz₂ hl₁ hl₂ ?_).mp hopt.1
      intro k θ g i
      simp [Matrix.reindex_apply]
    · have hcard := hopt.2
      rw [hK, hS, hl₁, hl₂, hz₁, hz₂] at hcard
      exact hcard
  exact (InformationTheory.isOptimalTypeIZCCS_iff_isOptimalZCACS2D_one _ _ _ _ _).mpr hopt'

/-- Remark 3 (`sn-article.tex:771-774`), valid case $s = 0$ ($r_1 = 1$, $l < m$): yields an
optimal 1D-$(2^{l+1}, 2^{m-l})$-$\mathrm{ZCCS}_2^{2^m}$. -/
theorem remark3_of_s_eq_zero {l m : ℕ} (hlm : l < m) (m₁ k₁ : ℕ) (hm₁ : 1 ≤ m₁) (hk₁ : 1 ≤ k₁)
    (π : ∀ _i : Fin 1, Equiv.Perm (Fin m₁))
    (σ : ∀ _j : Fin 1, Equiv.Perm (Fin (m - l)))
    (d : ∀ _i : Fin 1, Fin m₁ → ℤ)
    (c : ∀ _j : Fin 1, Fin (m - l) → ℤ)
    (dTheta : Fin (alphaVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) (fun _ : Fin 1 ↦ 2)
      (fun _ ↦ 1)) → ℤ) :
    InformationTheory.IsOptimalTypeIZCCS
      (2 ^ (l + 1)) 2 (2 ^ (m - l)) (2 ^ m)
      (fun idx ↦ InformationTheory.rowArraysToMatrix
        (fun θ ↦ (proposedFamilyS (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁) (fun _ ↦ k₁)
          (fun _ : Fin 1 ↦ 2) (fun _ ↦ m - l) (fun _ ↦ 1) (fun _ : Fin 1 ↦ 1)
          (fun _ : Fin l ↦ 2)
          (fun _ ↦ Nat.one_pos) (fun _ ↦ Nat.zero_lt_two)
          (fun _ ↦ hm₁) (fun _ ↦ Nat.sub_pos_of_lt hlm)
          (fun _ ↦ Nat.one_pos) (fun _ ↦ Nat.zero_lt_two)
          π σ d c dTheta
          (finCongr (by
            simp [setSizeVal_def, alphaVal_def, outerRowLen_def, outerColLen_def, pow_succ']) idx)
          (finCongr (by simp [alphaVal_def]) θ)).reindex
          (finCongr (by simp [outerRowLen_def, innerRowLen_def]))
          (finCongr (by
            simp only [outerColLen_def, innerColLen_def, Finset.prod_const, Finset.card_fin,
              pow_one, ← pow_add]
            congr 1
            omega)))) := by
  have h2 := remark2_isOptimalTypeIZCCS m₁ k₁ (m - l) hm₁ hk₁ (Nat.sub_pos_of_lt hlm)
    (fun _ : Fin l ↦ 2) (fun _ ↦ Nat.zero_lt_two) π σ d c dTheta
  have hK : 2 * ∏ _j' : Fin l, 2 = 2 ^ (l + 1) := by
    simp [pow_succ']
  have hN : (∏ _j' : Fin l, 2) * 2 ^ (m - l) = 2 ^ m := by
    simp only [Finset.prod_const, Finset.card_fin, ← pow_add]
    congr 1
    omega
  rw [InformationTheory.isOptimalTypeIZCCS_def] at h2 ⊢
  refine ⟨?_, ?_⟩
  · have hz2 := (InformationTheory.isTypeIZCCS_iff_isZCACS2D_one _ _ _ _ _).mp h2.1
    refine (InformationTheory.isTypeIZCCS_iff_isZCACS2D_one _ _ _ _ _).mpr ?_
    refine (InformationTheory.isZCACS2D_congr hK rfl rfl rfl rfl hN ?_).mp hz2
    intro idx θ g i
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.submatrix_apply]
    have hF : ∀ {N₁ N₂ N₃ N₄ : ℕ} (F : Fin N₁ → Fin N₂ → Matrix (Fin N₃) (Fin N₄) ℂ)
        {a₁ a₂ : Fin N₁} {b₁ b₂ : Fin N₂} {c₁ c₂ : Fin N₃} {d₁ d₂ : Fin N₄},
        a₁ = a₂ → b₁ = b₂ → c₁ = c₂ → d₁ = d₂ → F a₁ b₁ c₁ d₁ = F a₂ b₂ c₂ d₂ := by
      intro _ _ _ _ F a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ ha hb hc hd
      subst ha hb hc hd
      rfl
    exact hF _ (Fin.ext rfl) (Fin.ext rfl) (Fin.ext rfl) (Fin.ext rfl)
  · have hcard := h2.2
    rw [hK, hN] at hcard
    exact hcard

/-- Remark 3 (`sn-article.tex:771-774`), false case $s \ge 1$ ($r_1 = s + 1 \ge 2$): fails the
1D-ZCCS property due to zero-lag collisions. -/
theorem remark3_false_of_s_ge_one {l m s : ℕ} (hlm : l < m) (hs : 1 ≤ s) (m₁ k₁ : ℕ)
    (hm₁ : 1 ≤ m₁) (hk₁ : 1 ≤ k₁)
    (π : ∀ _i : Fin 1, Equiv.Perm (Fin m₁))
    (σ : ∀ _j : Fin 1, Equiv.Perm (Fin (m - l)))
    (d : ∀ _i : Fin 1, Fin m₁ → ℤ)
    (c : ∀ _j : Fin 1, Fin (m - l) → ℤ)
    (dTheta : Fin (alphaVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) (fun _ : Fin 1 ↦ 2)
      (fun _ ↦ s + 1)) → ℤ) :
    ¬ InformationTheory.IsTypeIZCCS
        (setSizeVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) (fun _ : Fin 1 ↦ 2) (fun _ ↦ s + 1)
          (fun _ : Fin 1 ↦ 1) (fun _ : Fin l ↦ 2))
        (alphaVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) (fun _ : Fin 1 ↦ 2) (fun _ ↦ s + 1))
        (innerColLen (fun _ : Fin 1 ↦ 2) (fun _ ↦ m - l))
        (outerColLen (fun _ : Fin l ↦ 2) * innerColLen (fun _ : Fin 1 ↦ 2) (fun _ ↦ m - l))
        (fun idx ↦ InformationTheory.rowArraysToMatrix
          (fun θ ↦ (proposedFamilyS (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁) (fun _ ↦ k₁)
            (fun _ : Fin 1 ↦ 2) (fun _ ↦ m - l) (fun _ ↦ s + 1) (fun _ : Fin 1 ↦ 1)
            (fun _ : Fin l ↦ 2)
            (fun _ ↦ Nat.one_pos) (fun _ ↦ Nat.zero_lt_two)
            (fun _ ↦ hm₁) (fun _ ↦ Nat.sub_pos_of_lt hlm)
            (fun _ ↦ Nat.one_pos) (fun _ ↦ Nat.zero_lt_two)
            π σ d c dTheta idx θ).reindex
            (finCongr (by simp [outerRowLen_def, innerRowLen_def])) (Equiv.refl _))) :=
  remark1_false m₁ k₁ (m - l) (s + 1) hm₁ hk₁ (Nat.sub_pos_of_lt hlm) (by omega)
    (fun _ : Fin l ↦ 2) (fun _ ↦ Nat.zero_lt_two) π σ d c dTheta

/-- Remark 4 (`sn-article.tex:775-777`), cardinality equality part: the set size always satisfies
$\alpha_1 = \alpha (l_1 / z_1) (l_2 / z_2)$ for all positive parameters. -/
theorem remark4_cardinality_eq {a b a' b' : ℕ} (p m k : Fin a → ℕ) (q n r : Fin b → ℕ)
    (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) :
    setSizeVal p k q r p' q' =
      alphaVal p k q r *
        ((outerRowLen p' * innerRowLen p m) / innerRowLen p m) *
        ((outerColLen q' * innerColLen q n) / innerColLen q n) := by
  rw [Nat.mul_div_cancel _ (innerRowLen_pos hp), Nat.mul_div_cancel _ (innerColLen_pos hq),
    setSizeVal_def]
  ring

/-- Remark 4 (`sn-article.tex:775-777`), full optimality characterization: for prime/1 bases with
positive exponents, `proposedFamilyS` is an optimal 2D-ZCACS iff
$(\forall i,\, p_i = 1 \lor k_i = 1) \land (\forall j,\, q_j = 1 \lor r_j = 1)$. -/
theorem remark4_optimality_iff {a b a' b' : ℕ} (p m k : Fin a → ℕ) (q n r : Fin b → ℕ)
    (p' : Fin a' → ℕ) (q' : Fin b' → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hm : ∀ i, 1 ≤ m i) (hn : ∀ j, 1 ≤ n j)
    (hk : ∀ i, 1 ≤ k i) (hr : ∀ j, 1 ≤ r j)
    (hp' : ∀ i', 0 < p' i') (hq' : ∀ j', 0 < q' j')
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i)))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal p k q r) → ℤ) :
    InformationTheory.IsOptimalZCACS2D
        (setSizeVal p k q r p' q') (alphaVal p k q r)
        (innerRowLen p m) (innerColLen q n)
        (outerRowLen p' * innerRowLen p m) (outerColLen q' * innerColLen q n)
        (proposedFamilyS p m k q n r p' q' hp hq hm hn hp' hq' π σ d c dTheta) ↔
      (∀ i, p i = 1 ∨ k i = 1) ∧ (∀ j, q j = 1 ∨ r j = 1) := by
  constructor
  · intro hopt
    rw [InformationTheory.isOptimalZCACS2D_iff] at hopt
    by_contra hnot
    have hexp : (∃ i₀ : Fin a, 2 ≤ p i₀ ∧ 2 ≤ k i₀) ∨ (∃ j₀ : Fin b, 2 ≤ q j₀ ∧ 2 ≤ r j₀) := by
      rw [not_and_or] at hnot
      rcases hnot with hi | hj
      · push Not at hi
        rcases hi with ⟨i₀, hp1, hk1⟩
        exact Or.inl ⟨i₀, by have := hp i₀; omega, by have := hk i₀; omega⟩
      · push Not at hj
        rcases hj with ⟨j₀, hq1, hr1⟩
        exact Or.inr ⟨j₀, by have := hq j₀; omega, by have := hr j₀; omega⟩
    exact theorem1_disproof_of_exponent_ge_two p m k q n r p' q' hp hq hm hn hp' hq'
      π σ d c dTheta hexp hopt.1
  · rintro ⟨hup, huq⟩
    exact theorem1_unit_regime_isOptimalZCACS2D p m k q n r p' q' hp hq hm hn hk hr hp' hq'
      hup huq π σ d c dTheta

/-- Remark 5 (`sn-article.tex:778-781`): taking $a=1, a'=1, p_1=1, p'_1=1$ yields an optimal
1D-ZCCS with parameters
$((\prod q'_{j'}) \prod q_j^{r_j}, n)$-$\mathrm{ZCCS}_{\prod q_j^{r_j}}^{n \prod q'_{j'}}$ iff
$\forall j,\, r_j = 1$. -/
theorem remark5_optimal_1DZCCS_iff {b b' : ℕ} (m₁ k₁ : ℕ) (hm₁ : 1 ≤ m₁) (hk₁ : 1 ≤ k₁)
    (q n r : Fin b → ℕ) (q' : Fin b' → ℕ)
    (hq_prime : ∀ j, Nat.Prime (q j)) (hn : ∀ j, 1 ≤ n j) (hr : ∀ j, 1 ≤ r j)
    (hq' : ∀ j', 0 < q' j')
    (π : ∀ _i : Fin 1, Equiv.Perm (Fin m₁))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ _i : Fin 1, Fin m₁ → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) q r) → ℤ) :
    (InformationTheory.IsOptimalTypeIZCCS
        (setSizeVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) q r (fun _ : Fin 1 ↦ 1) q')
        (alphaVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) q r)
        (innerColLen q n)
        (outerColLen q' * innerColLen q n)
        (fun idx ↦ InformationTheory.rowArraysToMatrix
          (fun θ ↦ (proposedFamilyS (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁) (fun _ ↦ k₁)
            q n r (fun _ : Fin 1 ↦ 1) q'
            (fun _ ↦ Nat.one_pos) (fun j ↦ (hq_prime j).pos)
            (fun _ ↦ hm₁) hn (fun _ ↦ Nat.one_pos) hq'
            π σ d c dTheta idx θ).reindex
            (finCongr (by simp [outerRowLen_def, innerRowLen_def])) (Equiv.refl _)))) ↔
      ∀ j : Fin b, r j = 1 := by
  have hl1 : outerRowLen (fun _ : Fin 1 ↦ 1) * innerRowLen (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁) =
      1 := by
    simp [outerRowLen_def, innerRowLen_def]
  have hz1 : innerRowLen (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁) = 1 := by simp [innerRowLen_def]
  rw [InformationTheory.isOptimalTypeIZCCS_iff_isOptimalZCACS2D_one,
    InformationTheory.isOptimalZCACS2D_iff]
  have hcongr :
      InformationTheory.IsZCACS2D
        (setSizeVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) q r (fun _ : Fin 1 ↦ 1) q')
        (alphaVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) q r)
        1 (innerColLen q n) 1 (outerColLen q' * innerColLen q n)
        (fun idx θ ↦ (proposedFamilyS (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁) (fun _ ↦ k₁)
          q n r (fun _ : Fin 1 ↦ 1) q'
          (fun _ ↦ Nat.one_pos) (fun j ↦ (hq_prime j).pos)
          (fun _ ↦ hm₁) hn (fun _ ↦ Nat.one_pos) hq'
          π σ d c dTheta idx θ).reindex
          (finCongr hl1) (Equiv.refl _)) ↔
      InformationTheory.IsZCACS2D
        (setSizeVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) q r (fun _ : Fin 1 ↦ 1) q')
        (alphaVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) q r)
        (innerRowLen (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁)) (innerColLen q n)
        (outerRowLen (fun _ : Fin 1 ↦ 1) * innerRowLen (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁))
        (outerColLen q' * innerColLen q n)
        (proposedFamilyS (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁) (fun _ ↦ k₁)
          q n r (fun _ : Fin 1 ↦ 1) q'
          (fun _ ↦ Nat.one_pos) (fun j ↦ (hq_prime j).pos)
          (fun _ ↦ hm₁) hn (fun _ ↦ Nat.one_pos) hq'
          π σ d c dTheta) := by
    refine InformationTheory.isZCACS2D_congr rfl rfl hz1.symm rfl hl1.symm rfl fun idx θ g i ↦ ?_
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
    congr 2
  have hopt_iff := remark4_optimality_iff (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁) (fun _ ↦ k₁) q n r
    (fun _ : Fin 1 ↦ 1) q'
    (fun _ ↦ Nat.one_pos) (fun j ↦ (hq_prime j).pos) (fun _ ↦ hm₁) hn
    (fun _ ↦ hk₁) hr (fun _ ↦ Nat.one_pos) hq' π σ d c dTheta
  rw [InformationTheory.isOptimalZCACS2D_iff] at hopt_iff
  have hcard_eq :
      (setSizeVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) q r (fun _ : Fin 1 ↦ 1) q' =
        alphaVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) q r *
          ((1 + 1 - 1) / 1) *
          ((outerColLen q' * innerColLen q n + innerColLen q n - 1) / innerColLen q n)) ↔
      (setSizeVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) q r (fun _ : Fin 1 ↦ 1) q' =
        alphaVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) q r *
          ((outerRowLen (fun _ : Fin 1 ↦ 1) *
              innerRowLen (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁) +
              innerRowLen (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁) - 1) /
            innerRowLen (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁)) *
          ((outerColLen q' * innerColLen q n + innerColLen q n - 1) / innerColLen q n)) := by
    rw [hl1, hz1]
  rw [hcongr, hcard_eq, hopt_iff]
  constructor
  · rintro ⟨_, hq⟩ j
    rcases hq j with h1 | hr1
    · exact absurd h1 (Nat.Prime.ne_one (hq_prime j))
    · exact hr1
  · intro hr1
    exact ⟨fun _ ↦ Or.inl rfl, fun j ↦ Or.inr (hr1 j)⟩

/-- Remark 6 (`sn-article.tex:782-784`), set-size part: taking $a=1, p_1=1, a'=1, p'_1=1,
b'=1, q'_1=2, r_1=\dots=r_b=2$ gives set size $2 \prod_{j=1}^b q_j^2$. -/
theorem remark6_setSize_eq {b : ℕ} (k₁ : ℕ) (q : Fin b → ℕ) :
    setSizeVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) q (fun _ ↦ 2)
      (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2) = 2 * ∏ j : Fin b, q j ^ 2 := by
  simp [setSizeVal_def, alphaVal_def, outerRowLen_def, outerColLen_def, mul_comm]

/-- Remark 6 (`sn-article.tex:782-784`), refutation part: whenever $b \ge 1$, the construction with
$r_1 = \dots = r_b = 2$ does not form a 2D-ZCACS (or 1D-ZCCS). -/
theorem remark6_false_of_pos {b : ℕ} (hb : 1 ≤ b) (m₁ k₁ : ℕ) (hm₁ : 1 ≤ m₁) (_hk₁ : 1 ≤ k₁)
    (q n : Fin b → ℕ) (hq_prime : ∀ j, Nat.Prime (q j)) (hn : ∀ j, 1 ≤ n j)
    (π : ∀ _i : Fin 1, Equiv.Perm (Fin m₁))
    (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ _i : Fin 1, Fin m₁ → ℤ)
    (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (dTheta : Fin (alphaVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) q (fun _ ↦ 2)) → ℤ) :
    ¬ InformationTheory.IsZCACS2D
        (setSizeVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) q (fun _ ↦ 2)
          (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2))
        (alphaVal (fun _ : Fin 1 ↦ 1) (fun _ ↦ k₁) q (fun _ ↦ 2))
        (innerRowLen (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁)) (innerColLen q n)
        (outerRowLen (fun _ : Fin 1 ↦ 1) * innerRowLen (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁))
        (outerColLen (fun _ : Fin 1 ↦ 2) * innerColLen q n)
        (proposedFamilyS (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁) (fun _ ↦ k₁) q n (fun _ ↦ 2)
          (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2)
          (fun _ ↦ Nat.one_pos) (fun j ↦ (hq_prime j).pos)
          (fun _ ↦ hm₁) hn (fun _ ↦ Nat.one_pos) (fun _ ↦ Nat.zero_lt_two)
          π σ d c dTheta) :=
  theorem1_disproof_of_exponent_ge_two (fun _ : Fin 1 ↦ 1) (fun _ ↦ m₁) (fun _ ↦ k₁)
    q n (fun _ ↦ 2) (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2)
    (fun _ ↦ Nat.one_pos) (fun j ↦ (hq_prime j).pos) (fun _ ↦ hm₁) hn
    (fun _ ↦ Nat.one_pos) (fun _ ↦ Nat.zero_lt_two) π σ d c dTheta
    (Or.inr ⟨⟨0, hb⟩, (hq_prime ⟨0, hb⟩).two_le, le_rfl⟩)

end Remarks

end Papers.arxiv_2301_02400
