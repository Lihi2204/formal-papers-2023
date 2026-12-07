module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fridolin Melong, Mahouton Norbert
   Hounkonnou, "Multi-parameter Fermi-Dirac and Bose-Einstein Stochastic Distributions",
   arXiv:2305.18194 (v1), https://arxiv.org/abs/2305.18194. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18194.BoseEinsteinModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Refutations of Section 4 ($\mathcal{R}(p, q)$-Bose--Einstein Model)

Formal standard-Lean-axioms disproofs (`theorem refute_*`) of the false identities and
distributional claims in Section 4 (`main.tex:819-1184`) of `arXiv:2305.18194v1`. Every
disproof retains **all** standing Section 1--4 hypotheses (`RpqCoupledSystem`: `RpqSystem`
with $0 < q < p \le 1$, analyticity, Laurent convergence, $\mathcal{R}(1, 1) = 0$, and positivity,
together with characteristic scales $\tau_1, \tau_2 > 0$ coupled to $\mathcal{R}$ via
$[n]_{\mathcal{R}(p,q)} = [n]_{\tau_1,\tau_2}$) together with all Section 4 local hypotheses:

- `refute_thm_4_1`, `refute_thm_4_1_charalambides`: Theorem 4.1 Eq. (44)
  (`main.tex:819-827`) on `jsRpqSystem (2/3) (1/3)` and `charalambidesRpqSystem (1/2)`.
- `refute_thm_4_2_sum_law`, `refute_thm_4_2`, `refute_thm_4_2_charalambides`: geometric sum law
  (`main.tex:855`) and conditional Theorem 4.2 (`main.tex:843-846, 880`) on full
  $\sum_{i=0}^k W_i = n$.
- `refute_thm_4_3_i`, `refute_thm_4_3_ii`: Theorem 4.3(i)--(ii) (Eq. (47) and `main.tex:895-900`).
- `refute_thm_4_4_i`, `refute_thm_4_4_ii`, `refute_thm_4_4_iii`: Theorem 4.4(i)--(iii)
  (`main.tex:939-955`).
- `refute_thm_4_5_mean`, `refute_thm_4_5_var`, `refute_thm_4_5_weighted_snd`, `refute_thm_4_5_cov`:
  all four moment identities in Theorem 4.5 (`main.tex:1019-1039`) against `pqBoseEinsteinPMF` on
  `jsRpqSystem (2/3) (1/3)` (universally quantifying over `x₁ : ℕ` in `refute_thm_4_5_var`).
- `refute_sec_4_2_pmf`, `refute_sec_4_2_mean`, `refute_sec_4_2_cov`: Section 4.2 specializations.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_18194

private lemma sum_finOne_fun {m : ℕ} {α : Type*} [AddCommMonoid α] (f : (Fin 1 → Fin m) → α) :
    (∑ r : Fin 1 → Fin m, f r) = ∑ a : Fin m, f (fun _ ↦ a) := by
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m)) _ _ fun r ↦ ?_
  congr 1; ext i; rw [Fin.eq_zero i]; rfl

private lemma sum_finTwo_fun {m : ℕ} {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Fin m) → α) :
    (∑ r : Fin 2 → Fin m, f r) = ∑ a : Fin m, ∑ b : Fin m, f ![a, b] := by
  rw [← (Fin.consEquiv (fun _ : Fin 2 ↦ Fin m)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← (Equiv.funUnique (Fin 1) (Fin m)).symm.sum_comp]
  exact Finset.sum_congr rfl fun b _ ↦ by congr 1; ext i; fin_cases i <;> rfl

private lemma sum_finTwo_two {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Fin 2) → α) :
    (∑ r : Fin 2 → Fin 2, f r) = f ![0, 0] + f ![0, 1] + (f ![1, 0] + f ![1, 1]) := by
  rw [sum_finTwo_fun, Fin.sum_univ_two]; simp only [Fin.sum_univ_two]

private lemma sum_finTwo_three {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Fin 3) → α) :
    (∑ r : Fin 2 → Fin 3, f r) =
      (f ![0, 0] + f ![0, 1] + f ![0, 2]) + (f ![1, 0] + f ![1, 1] + f ![1, 2]) +
        (f ![2, 0] + f ![2, 1] + f ![2, 2]) := by
  rw [sum_finTwo_fun, Fin.sum_univ_three]; simp only [Fin.sum_univ_three]

private lemma sum_finThree_two {α : Type*} [AddCommMonoid α] (f : (Fin 3 → Fin 2) → α) :
    (∑ r : Fin 3 → Fin 2, f r) =
      (f ![0, 0, 0] + f ![0, 0, 1] + (f ![0, 1, 0] + f ![0, 1, 1])) +
        (f ![1, 0, 0] + f ![1, 0, 1] + (f ![1, 1, 0] + f ![1, 1, 1])) := by
  have hcons : ∀ a b c : Fin 2, Fin.cons a ![b, c] = ![a, b, c] := fun a b c ↦ by
    ext i; fin_cases i <;> rfl
  rw [← (Fin.consEquiv (fun _ : Fin 3 ↦ Fin 2)).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, sum_finTwo_two, hcons]

private lemma pqBinom_eval_2_1 (p q : ℝ) : QCalculus.pqBinom p q 2 1 = p + q := by
  rw [QCalculus.pqBinom_succ_succ, Nat.sub_zero, pow_one, QCalculus.pqBinom_self,
    QCalculus.pqBinom_zero_right]
  ring
private lemma pqBinom_eval_3_1 (p q : ℝ) : QCalculus.pqBinom p q 3 1 = p ^ 2 + q * (p + q) := by
  rw [QCalculus.pqBinom_succ_succ', Nat.sub_zero, QCalculus.pqBinom_zero_right, mul_one, pow_one,
    pqBinom_eval_2_1, add_comm]
private lemma pqBinom_eval_3_2 (p q : ℝ) : QCalculus.pqBinom p q 3 2 = p * (p + q) + q ^ 2 := by
  rw [QCalculus.pqBinom_succ_succ', show (2 : ℕ) - 1 = 1 from rfl, pow_one, pqBinom_eval_2_1,
    QCalculus.pqBinom_self, mul_one, add_comm]
private lemma pqBinom_eval_4_1 (p q : ℝ) :
    QCalculus.pqBinom p q 4 1 = p ^ 3 + q * (p ^ 2 + q * (p + q)) := by
  rw [QCalculus.pqBinom_succ_succ', Nat.sub_zero, QCalculus.pqBinom_zero_right, mul_one, pow_one,
    pqBinom_eval_3_1, add_comm]
private lemma pqBinom_eval_4_2 (p q : ℝ) :
    QCalculus.pqBinom p q 4 2 =
      p ^ 2 * (p ^ 2 + q * (p + q)) + q ^ 2 * (p * (p + q) + q ^ 2) := by
  rw [QCalculus.pqBinom_succ_succ', show (3 : ℕ) - 1 = 2 from rfl, pqBinom_eval_3_1,
    pqBinom_eval_3_2, add_comm]

private lemma pqInt_eval_js (m : ℕ) :
    QCalculus.pqInt (2 / 3 : ℝ) (1 / 3 : ℝ) m =
      ((2 / 3 : ℝ) ^ m - (1 / 3 : ℝ) ^ m) / (2 / 3 - 1 / 3) :=
  QCalculus.pqInt_eq_sub_div (by norm_num) m

private lemma pqInt_eval_js_inv (m : ℕ) :
    QCalculus.pqInt (2 / 3 : ℝ)⁻¹ (1 / 3 : ℝ)⁻¹ m =
      ((2 / 3 : ℝ)⁻¹ ^ m - (1 / 3 : ℝ)⁻¹ ^ m) / ((2 / 3 : ℝ)⁻¹ - (1 / 3 : ℝ)⁻¹) :=
  QCalculus.pqInt_eq_sub_div (by norm_num) m

private lemma pqInt_eval_js_inv_norm (m : ℕ) :
    QCalculus.pqInt (3 / 2 : ℝ) (3 : ℝ) m =
      ((3 / 2 : ℝ) ^ m - (3 : ℝ) ^ m) / (3 / 2 - 3) :=
  QCalculus.pqInt_eq_sub_div (by norm_num) m

private noncomputable def jsWitness : RpqCoupledSystem :=
  jsRpqSystem (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
private lemma jsWitness_p : jsWitness.p = 2 / 3 := by simp [jsWitness]
private lemma jsWitness_q : jsWitness.q = 1 / 3 := by simp [jsWitness]
private lemma jsWitness_τ₁ : jsWitness.τ₁ = 2 / 3 := by simp [jsWitness]
private lemma jsWitness_τ₂ : jsWitness.τ₂ = 1 / 3 := by simp [jsWitness]
private lemma jsWitness_p_lt_one : jsWitness.p < 1 := by norm_num [jsWitness_p]
private lemma jsWitness_τ₂_le_τ₁ : jsWitness.τ₂ ≤ jsWitness.τ₁ := by
  norm_num [jsWitness_τ₁, jsWitness_τ₂]
private lemma jsWitness_rpqNumber (m : ℕ) :
    rpqNumber jsWitness.toRpqSystem m = QCalculus.pqInt (2 / 3) (1 / 3) m :=
  rpqNumber_jsRpqSystem (2 / 3) (1 / 3) _ _ _ m
private lemma jsWitness_rpqFactorial (m : ℕ) :
    rpqFactorial jsWitness.toRpqSystem m = QCalculus.pqFactorial (2 / 3) (1 / 3) m :=
  rpqFactorial_jsRpqSystem (2 / 3) (1 / 3) _ _ _ m
private lemma jsWitness_rpqBinom (a b : ℕ) :
    rpqBinom jsWitness.toRpqSystem a b = QCalculus.pqBinom (2 / 3) (1 / 3) a b :=
  rpqBinom_jsRpqSystem (2 / 3) (1 / 3) _ _ _ a b
private lemma jsWitness_rpqDescFactorial (x i : ℕ) :
    rpqDescFactorial jsWitness.toRpqSystem x i = pqDescFactorial (2 / 3) (1 / 3) x i :=
  rpqDescFactorial_jsRpqSystem (2 / 3) (1 / 3) _ _ _ x i
private lemma jsWitness_rpqFixedDualNumber (m : ℕ) :
    rpqFixedDualNumber jsWitness.toRpqSystem m =
      ((2 / 3 : ℝ)⁻¹ ^ m - (1 / 3 : ℝ)⁻¹ ^ m) / (2 / 3 - 1 / 3) :=
  rpqFixedDualNumber_jsRpqSystem (2 / 3) (1 / 3) _ _ _ m
private lemma jsWitness_rpqFixedDualNumber_ne (m : ℕ) (hm : 1 ≤ m) :
    rpqFixedDualNumber jsWitness.toRpqSystem m ≠ 0 := by
  rw [jsWitness_rpqFixedDualNumber]
  exact div_ne_zero (sub_ne_zero.mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num)
    (Nat.pos_iff_ne_zero.mp hm)).ne) (by norm_num)
private lemma jsWitness_rpqFixedDualBinom_2_1 :
    rpqFixedDualBinom jsWitness.toRpqSystem 2 1 = 9 / 2 := by
  rw [rpqFixedDualBinom_def]
  simp only [show (1 : ℕ) ≤ 2 by decide, ↓reduceIte, show (2 : ℕ) - 1 = 1 from rfl,
    rpqFixedDualFactorial_succ, rpqFixedDualFactorial_zero, jsWitness_rpqFixedDualNumber]
  norm_num

private noncomputable def charWitness : RpqCoupledSystem :=
  charalambidesRpqSystem (1 / 2) (by norm_num) (by norm_num)
private lemma charWitness_p : charWitness.p = 1 := by simp [charWitness]
private lemma charWitness_q : charWitness.q = 1 / 2 := by simp [charWitness]
private lemma charWitness_τ₁ : charWitness.τ₁ = 1 := by simp [charWitness]
private lemma charWitness_τ₂ : charWitness.τ₂ = 1 / 2 := by simp [charWitness]
private lemma charWitness_τ₂_le_τ₁ : charWitness.τ₂ ≤ charWitness.τ₁ := by
  norm_num [charWitness_τ₁, charWitness_τ₂]
private lemma charWitness_rpqFixedDualNumber (m : ℕ) :
    rpqFixedDualNumber charWitness.toRpqSystem m =
      ((1 : ℝ)⁻¹ ^ m - (1 / 2 : ℝ)⁻¹ ^ m) / (1 - 1 / 2) := by
  rw [charWitness, charalambidesRpqSystem_eq]
  exact rpqFixedDualNumber_jsRpqSystem 1 (1 / 2) _ _ _ m
private lemma charWitness_rpqFixedDualNumber_ne (m : ℕ) (hm : 1 ≤ m) :
    rpqFixedDualNumber charWitness.toRpqSystem m ≠ 0 := by
  rw [charWitness_rpqFixedDualNumber]
  exact div_ne_zero (sub_ne_zero.mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num)
    (Nat.pos_iff_ne_zero.mp hm)).ne) (by norm_num)
private lemma charWitness_rpqFixedDualBinom_2_1 :
    rpqFixedDualBinom charWitness.toRpqSystem 2 1 = 3 := by
  rw [rpqFixedDualBinom_def]
  simp only [show (1 : ℕ) ≤ 2 by decide, ↓reduceIte, show (2 : ℕ) - 1 = 1 from rfl,
    rpqFixedDualFactorial_succ, rpqFixedDualFactorial_zero, charWitness_rpqFixedDualNumber]
  norm_num

private lemma tsum_pqBoseEinsteinPMF_mul {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (k n : ℕ)
    (g : (Fin k → ℕ) → ℝ) :
    (∑' x : Fin k → ℕ, ((pqBoseEinsteinPMF hp hq k n) x).toReal * g x) =
      ∑ x : Fin k → Fin (n + 1),
        ((pqBoseEinsteinFinPMF hp hq k n) x).toReal * g (fun j ↦ (x j : ℕ)) := by
  classical
  let emb : (Fin k → Fin (n + 1)) → (Fin k → ℕ) := fun x j ↦ (x j : ℕ)
  have hsupp : ∀ x : Fin k → ℕ, x ∉ Finset.univ.image emb →
      ((pqBoseEinsteinPMF hp hq k n) x).toReal * g x = 0 := fun x hx ↦ by
    rw [toReal_pqBoseEinsteinPMF_apply, pqBoseEinsteinWeight_def]; split_ifs with hsum
    · have hlt : ∀ j : Fin k, x j < n + 1 := fun j ↦ by
        have := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (x i)) (Finset.mem_univ j); omega
      exact absurd (Finset.mem_image.mpr
        ⟨(fun j ↦ ⟨x j, hlt j⟩ : Fin k → Fin (n + 1)), Finset.mem_univ _, rfl⟩) hx
    · simp
  rw [tsum_eq_sum hsupp, Finset.sum_image (fun u _ v _ huv ↦ by ext j; exact congrFun huv j)]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [toReal_pqBoseEinsteinPMF_apply, toReal_pqBoseEinsteinFinPMF_apply]

private lemma pmfVar_eq_expect_sq_sub {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) :
    (∑ x : α, (μ x).toReal * (f x - ∑ y : α, (μ y).toReal * f y) ^ 2) =
      (∑ x : α, (μ x).toReal * f x ^ 2) - (∑ x : α, (μ x).toReal * f x) ^ 2 := by
  set m := ∑ x : α, (μ x).toReal * f x
  have hsum1 : ∑ x : α, (μ x).toReal = 1 := by simpa using (PMF.isProbDist_toProbDist μ).sum_eq_one
  have hexp : ∀ x : α, (μ x).toReal * (f x - m) ^ 2 =
      (μ x).toReal * f x ^ 2 - 2 * m * ((μ x).toReal * f x) + m ^ 2 * (μ x).toReal :=
    fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1]
  dsimp only [m]; ring

private lemma pmfCov_eq_expect_mul_sub {α : Type*} [Fintype α] (μ : PMF α) (f g : α → ℝ) :
    (∑ x : α, (μ x).toReal *
        ((f x - ∑ y : α, (μ y).toReal * f y) * (g x - ∑ y : α, (μ y).toReal * g y))) =
      (∑ x : α, (μ x).toReal * (f x * g x)) -
        (∑ x : α, (μ x).toReal * f x) * (∑ x : α, (μ x).toReal * g x) := by
  set mf := ∑ x : α, (μ x).toReal * f x; set mg := ∑ x : α, (μ x).toReal * g x
  have hsum1 : ∑ x : α, (μ x).toReal = 1 := by simpa using (PMF.isProbDist_toProbDist μ).sum_eq_one
  have hexp : ∀ x : α, (μ x).toReal * ((f x - mf) * (g x - mg)) =
      (μ x).toReal * (f x * g x) - mg * ((μ x).toReal * f x) -
        mf * ((μ x).toReal * g x) + mf * mg * (μ x).toReal := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1]
  dsimp only [mf, mg]; ring

private lemma toReal_map_sum_geomProdPMF (k n : ℕ) {τ₁ τ₂ θ : ℝ} (hτ₂ : 0 < τ₂)
    (hτ : τ₂ ≤ τ₁) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    (((geomProdPMF k hτ₂ hτ hθ₀ hθ₁).map (fun w ↦ ∑ i : Fin (k + 1), w i)) n).toReal =
      ∑ w : Fin (k + 1) → Fin (n + 1) with (∑ i : Fin (k + 1), (w i : ℕ)) = n,
        ((geomProdPMF k hτ₂ hτ hθ₀ hθ₁) (fun i ↦ (w i : ℕ))).toReal := by
  classical
  rw [PMF.map_apply]
  let g : (Fin (k + 1) → Fin (n + 1)) → (Fin (k + 1) → ℕ) := fun w i ↦ (w i : ℕ)
  let F : Finset (Fin (k + 1) → Fin (n + 1)) :=
    Finset.univ.filter fun w ↦ (∑ i : Fin (k + 1), (w i : ℕ)) = n
  have hsupp : ∀ w : Fin (k + 1) → ℕ, w ∉ F.image g →
      (if n = ∑ i : Fin (k + 1), w i then geomProdPMF k hτ₂ hτ hθ₀ hθ₁ w else 0) = 0 :=
    fun w hw ↦ ite_eq_right_iff.mpr fun hsum ↦ by
      exfalso; apply hw; rw [Finset.mem_image]
      have hlt : ∀ i : Fin (k + 1), w i < n + 1 := fun i ↦ by
        have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (w j)) (Finset.mem_univ i); omega
      exact ⟨fun i ↦ ⟨w i, hlt i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum.symm⟩, rfl⟩
  trans (∑ w ∈ F.image g, geomProdPMF k hτ₂ hτ hθ₀ hθ₁ w).toReal
  · congr 1
    refine (tsum_congr fun a ↦ by split_ifs <;> rfl).trans ((tsum_eq_sum hsupp).trans ?_)
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    simp [g, (Finset.mem_filter.mp hu).2]
  rw [ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _,
    Finset.sum_image (fun u _ v _ huv ↦ by ext i; exact congrFun huv i)]

/-- **Formal disproof of Theorem 4.1 Eq. (44)** (`main.tex:819-827`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) at $k = 1, n = 1$,
the compiled mass function sums to $8/81 \ne 1$ under both `QCalculus.pqBinom S.p⁻¹ S.q⁻¹` and
`rpqFixedDualBinom S`. -/
theorem refute_thm_4_1 :
    ¬ (∀ (S : RpqCoupledSystem) (k n : ℕ), S.p < 1 → 1 ≤ k → 1 ≤ n →
      (∀ m : ℕ, 1 ≤ m → rpqFixedDualNumber S.toRpqSystem m ≠ 0) →
      let Φ : (Fin k → Fin (n + 1)) → ℝ := fun x ↦
        S.τ₁ ^ (-(weightedDescSum (fun j ↦ (x j : ℕ)) : ℤ) + 2 * (k : ℤ) * n +
            (((k + 1).choose 2 : ℕ) : ℤ)) *
          S.τ₂ ^ (weightedDescSum (fun j ↦ (x j : ℕ)))
      (∑ x : Fin k → Fin (n + 1) with (∑ j : Fin k, (x j : ℕ)) ≤ n,
        Φ x / QCalculus.pqBinom S.p⁻¹ S.q⁻¹ (k + n) n = 1) ∨
      (∑ x : Fin k → Fin (n + 1) with (∑ j : Fin k, (x j : ℕ)) ≤ n,
        Φ x / rpqFixedDualBinom S.toRpqSystem (k + n) n = 1)) := by
  intro h
  have hb : QCalculus.pqBinom (2 / 3 : ℝ)⁻¹ (1 / 3 : ℝ)⁻¹ (1 + 1) 1 = 9 / 2 := by
    change QCalculus.pqBinom (2 / 3 : ℝ)⁻¹ (1 / 3 : ℝ)⁻¹ 2 1 = 9 / 2
    rw [pqBinom_eval_2_1]; norm_num
  rcases h jsWitness 1 1 jsWitness_p_lt_one (by decide) (by decide)
    jsWitness_rpqFixedDualNumber_ne with hfn | hfn
  on_goal 1 => rw [jsWitness_p, jsWitness_q, hb] at hfn
  on_goal 2 => rw [jsWitness_rpqFixedDualBinom_2_1] at hfn
  all_goals
    dsimp only at hfn
    rw [jsWitness_τ₁, jsWitness_τ₂, Finset.sum_filter, sum_finOne_fun, Fin.sum_univ_two] at hfn
    simp only [weightedDescSum_def, Fin.sum_univ_one] at hfn; norm_num [zpow_neg] at hfn

/-- **Charalambides $p = 1$ disproof of Theorem 4.1 Eq. (44)** (`main.tex:819-827`,
`arXiv:2305.18194v1`): specifically on `charalambidesRpqSystem q` ($p = 1, 0 < q < 1$), at
$q = 1/2, k = 1, n = 1$, the compiled mass function sums to $1/2 \ne 1$. -/
theorem refute_thm_4_1_charalambides :
    ¬ (∀ (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (k n : ℕ), 1 ≤ k → 1 ≤ n →
      let S := charalambidesRpqSystem q hq0 hq1
      (∀ m : ℕ, 1 ≤ m → rpqFixedDualNumber S.toRpqSystem m ≠ 0) →
      let Φ : (Fin k → Fin (n + 1)) → ℝ := fun x ↦
        S.τ₁ ^ (-(weightedDescSum (fun j ↦ (x j : ℕ)) : ℤ) + 2 * (k : ℤ) * n +
            (((k + 1).choose 2 : ℕ) : ℤ)) *
          S.τ₂ ^ (weightedDescSum (fun j ↦ (x j : ℕ)))
      (∑ x : Fin k → Fin (n + 1) with (∑ j : Fin k, (x j : ℕ)) ≤ n,
        Φ x / QCalculus.pqBinom S.p⁻¹ S.q⁻¹ (k + n) n = 1) ∨
      (∑ x : Fin k → Fin (n + 1) with (∑ j : Fin k, (x j : ℕ)) ≤ n,
        Φ x / rpqFixedDualBinom S.toRpqSystem (k + n) n = 1)) := by
  intro h
  have hb : QCalculus.pqBinom (1 : ℝ)⁻¹ (1 / 2)⁻¹ (1 + 1) 1 = 3 := by
    rw [show (1 : ℕ) + 1 = 2 from rfl, pqBinom_eval_2_1]; norm_num
  rcases h (1 / 2) (by norm_num) (by norm_num) 1 1 (by decide) (by decide)
      charWitness_rpqFixedDualNumber_ne with hfn | hfn
  on_goal 1 =>
    change (∑ x : Fin 1 → Fin 2 with (∑ j : Fin 1, (x j : ℕ)) ≤ 1,
      (charWitness.τ₁ ^ (-(weightedDescSum (fun j ↦ (x j : ℕ)) : ℤ) + 2 * (1 : ℤ) * 1 +
          (((1 + 1).choose 2 : ℕ) : ℤ)) *
        charWitness.τ₂ ^ (weightedDescSum (fun j ↦ (x j : ℕ)))) /
        QCalculus.pqBinom charWitness.p⁻¹ charWitness.q⁻¹ (1 + 1) 1) = 1 at hfn
    rw [charWitness_p, charWitness_q, hb] at hfn
  on_goal 2 =>
    change (∑ x : Fin 1 → Fin 2 with (∑ j : Fin 1, (x j : ℕ)) ≤ 1,
      (charWitness.τ₁ ^ (-(weightedDescSum (fun j ↦ (x j : ℕ)) : ℤ) + 2 * (1 : ℤ) * 1 +
          (((1 + 1).choose 2 : ℕ) : ℤ)) *
        charWitness.τ₂ ^ (weightedDescSum (fun j ↦ (x j : ℕ)))) /
        rpqFixedDualBinom charWitness.toRpqSystem (1 + 1) 1) = 1 at hfn
    rw [charWitness_rpqFixedDualBinom_2_1] at hfn
  all_goals
    rw [charWitness_τ₁, charWitness_τ₂, Finset.sum_filter, sum_finOne_fun, Fin.sum_univ_two] at hfn
    simp only [weightedDescSum_def, Fin.sum_univ_one] at hfn; norm_num [zpow_neg] at hfn

/-- **Formal disproof of Theorem 4.2 sum law** (`main.tex:855`, `arXiv:2305.18194v1`):
on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) at $\theta = 1/2, k = 1, n = 1$, the true sum
probability $P(U_2 = 1) = 9/32$, whereas `main.tex:855` gives $1/8$. -/
theorem refute_thm_4_2_sum_law :
    ¬ (∀ (S : RpqCoupledSystem) (hτ : S.τ₂ ≤ S.τ₁) (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
      (k n : ℕ), S.p < 1 → 1 ≤ k → 1 ≤ n →
      (((geomProdPMF k S.hτ₂_pos hτ hθ₀ hθ₁).map (fun w ↦ ∑ i : Fin (k + 1), w i)) n).toReal =
        rpqBinom S.toRpqSystem (k + n) n * θ ^ n *
          ∏ i : Fin (k + 1), (S.τ₁ ^ i.1 - θ * S.τ₂ ^ i.1)) := by
  intro h
  have h1 := h jsWitness jsWitness_τ₂_le_τ₁ (1 / 2) (by norm_num) (by norm_num) 1 1
    jsWitness_p_lt_one (by decide) (by decide)
  rw [toReal_map_sum_geomProdPMF, (pq_geom_sum_law jsWitness.hτ₂_pos jsWitness_τ₂_le_τ₁
    (by norm_num) (by norm_num) 1 1).1, jsWitness_τ₁, jsWitness_τ₂, jsWitness_rpqBinom,
    show 1 + 1 = 2 from rfl, pqBinom_eval_2_1] at h1
  simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, QAnalogue.qBinom_succ_succ,
    QAnalogue.qBinom_zero_right, QAnalogue.qBinom_self] at h1
  norm_num at h1

/-- **Formal disproof of Theorem 4.2** (`main.tex:843-846, 880`, `arXiv:2305.18194v1`):
using the full conditioning event $\sum_{i=0}^k W_i = n$ on `geomProdPMF`, for
`jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) at $\theta = 1/2, k = 1, n = 1, w = (0)$, the true
conditional mass is $1/3$ whereas Eq. (44) gives $16/243$. -/
theorem refute_thm_4_2 :
    ¬ (∀ (S : RpqCoupledSystem) (hτ : S.τ₂ ≤ S.τ₁) (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
      (k n : ℕ), S.p < 1 → 1 ≤ k → 1 ≤ n →
      (∀ m : ℕ, 1 ≤ m → rpqFixedDualNumber S.toRpqSystem m ≠ 0) →
      ∀ (hex : ∃ z ∈ {w : Fin (k + 1) → ℕ | ∑ i : Fin (k + 1), w i = n},
          z ∈ (geomProdPMF k S.hτ₂_pos hτ hθ₀ hθ₁).support)
        (w : Fin k → ℕ), (∑ j : Fin k, w j) ≤ n →
        let Φ : (Fin k → ℕ) → ℝ := fun x ↦
          S.τ₁ ^ (-(weightedDescSum x : ℤ) + 2 * (k : ℤ) * n +
              (((k + 1).choose 2 : ℕ) : ℤ)) *
            S.τ₂ ^ weightedDescSum x
        ((((geomProdPMF k S.hτ₂_pos hτ hθ₀ hθ₁).filter
            {w : Fin (k + 1) → ℕ | ∑ i : Fin (k + 1), w i = n} hex).map Fin.init) w).toReal =
          Φ w / QCalculus.pqBinom S.p⁻¹ S.q⁻¹ (k + n) n ∨
        ((((geomProdPMF k S.hτ₂_pos hτ hθ₀ hθ₁).filter
            {w : Fin (k + 1) → ℕ | ∑ i : Fin (k + 1), w i = n} hex).map Fin.init) w).toReal =
          Φ w / rpqFixedDualBinom S.toRpqSystem (k + n) n) := by
  intro h
  have hex : ∃ z ∈ {w : Fin (1 + 1) → ℕ | ∑ i : Fin (1 + 1), w i = 1},
      z ∈ (geomProdPMF 1 jsWitness.hτ₂_pos jsWitness_τ₂_le_τ₁
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).support :=
    ⟨![0, 1], by simp [Fin.sum_univ_two],
      mem_support_geomProdPMF 1 jsWitness.hτ₂_pos jsWitness_τ₂_le_τ₁ _ _ ![0, 1]⟩
  have hlhs :
      ((((geomProdPMF 1 jsWitness.hτ₂_pos jsWitness_τ₂_le_τ₁
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).filter
          {w : Fin (1 + 1) → ℕ | ∑ i : Fin (1 + 1), w i = 1} hex).map Fin.init) ![0]).toReal =
        1 / 3 := by
    trans ((pqBoseEinsteinPMF (inv_pos.mpr jsWitness.hτ₁_pos)
        (inv_pos.mpr jsWitness.hτ₂_pos).le 1 1) ![0]).toReal
    · congr 2; exact pq_geom_filter_map_eq_boseEinstein jsWitness.hτ₁_pos jsWitness.hτ₂_pos
        jsWitness_τ₂_le_τ₁ (by norm_num) (by norm_num) 1 1 hex
    rw [toReal_pqBoseEinsteinPMF_apply, pqBoseEinsteinWeight_def, jsWitness_τ₁, jsWitness_τ₂]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, weightedDescSum_def]
    norm_num [pqBinom_eval_2_1, pqInt_eval_js_inv, pqInt_eval_js_inv_norm]
  have hb : QCalculus.pqBinom (2 / 3 : ℝ)⁻¹ (1 / 3 : ℝ)⁻¹ (1 + 1) 1 = 9 / 2 := by
    change QCalculus.pqBinom (2 / 3 : ℝ)⁻¹ (1 / 3 : ℝ)⁻¹ 2 1 = 9 / 2
    rw [pqBinom_eval_2_1]; norm_num
  rcases h jsWitness jsWitness_τ₂_le_τ₁ (1 / 2) (by norm_num) (by norm_num) 1 1
    jsWitness_p_lt_one (by decide) (by decide) jsWitness_rpqFixedDualNumber_ne hex ![0]
    (by simp) with hfn | hfn
  on_goal 1 => rw [jsWitness_p, jsWitness_q, hb] at hfn
  on_goal 2 => rw [jsWitness_rpqFixedDualBinom_2_1] at hfn
  all_goals
    dsimp only at hfn; rw [hlhs, jsWitness_τ₁, jsWitness_τ₂] at hfn
    simp only [weightedDescSum_def, Fin.sum_univ_one] at hfn; norm_num at hfn

/-- **Charalambides $p = 1$ disproof of Theorem 4.2** (`main.tex:843-846, 880`,
`arXiv:2305.18194v1`): specifically on `charalambidesRpqSystem q` ($p = 1, 0 < q < 1$), at
$q = 1/2, \theta = 1/2, k = 1, n = 1, w = (1)$, the true conditional mass is $2/3$ whereas
Eq. (44) gives $1/6$. -/
theorem refute_thm_4_2_charalambides :
    ¬ (∀ (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
      (k n : ℕ), 1 ≤ k → 1 ≤ n →
      let S := charalambidesRpqSystem q hq0 hq1
      (∀ m : ℕ, 1 ≤ m → rpqFixedDualNumber S.toRpqSystem m ≠ 0) →
      ∀ (hex : ∃ z ∈ {w : Fin (k + 1) → ℕ | ∑ i : Fin (k + 1), w i = n},
          z ∈ (geomProdPMF k hq0 hq1.le hθ₀ hθ₁).support)
        (w : Fin k → ℕ), (∑ j : Fin k, w j) ≤ n →
        let Φ : (Fin k → ℕ) → ℝ := fun x ↦
          S.τ₁ ^ (-(weightedDescSum x : ℤ) + 2 * (k : ℤ) * n +
              (((k + 1).choose 2 : ℕ) : ℤ)) *
            S.τ₂ ^ weightedDescSum x
        ((((geomProdPMF k hq0 hq1.le hθ₀ hθ₁).filter
            {w : Fin (k + 1) → ℕ | ∑ i : Fin (k + 1), w i = n} hex).map Fin.init) w).toReal =
          Φ w / QCalculus.pqBinom S.p⁻¹ S.q⁻¹ (k + n) n ∨
        ((((geomProdPMF k hq0 hq1.le hθ₀ hθ₁).filter
            {w : Fin (k + 1) → ℕ | ∑ i : Fin (k + 1), w i = n} hex).map Fin.init) w).toReal =
          Φ w / rpqFixedDualBinom S.toRpqSystem (k + n) n) := by
  intro h
  have hex : ∃ z ∈ {w : Fin (1 + 1) → ℕ | ∑ i : Fin (1 + 1), w i = 1},
      z ∈ (geomProdPMF 1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).support :=
    ⟨![1, 0], by simp [Fin.sum_univ_two],
      mem_support_geomProdPMF 1 _ _ _ _ ![1, 0]⟩
  have hlhs :
      ((((geomProdPMF 1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).filter
          {w : Fin (1 + 1) → ℕ | ∑ i : Fin (1 + 1), w i = 1} hex).map Fin.init) ![1]).toReal =
        2 / 3 := by
    trans ((pqBoseEinsteinPMF (inv_pos.mpr (by norm_num : (0 : ℝ) < 1))
        (inv_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).le 1 1) ![1]).toReal
    · congr 2; exact pq_geom_filter_map_eq_boseEinstein (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) 1 1 hex
    rw [toReal_pqBoseEinsteinPMF_apply, pqBoseEinsteinWeight_def]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, weightedDescSum_def]
    rw [show (1 : ℕ) + 1 = 2 from rfl, pqBinom_eval_2_1]
    norm_num
  have hb : QCalculus.pqBinom (1 : ℝ)⁻¹ (1 / 2)⁻¹ (1 + 1) 1 = 3 := by
    rw [show (1 : ℕ) + 1 = 2 from rfl, pqBinom_eval_2_1]; norm_num
  rcases h (1 / 2) (by norm_num) (by norm_num) (1 / 2) (by norm_num) (by norm_num) 1 1
      (by decide) (by decide) charWitness_rpqFixedDualNumber_ne hex ![1] (by simp) with hfn | hfn
  on_goal 1 =>
    change ((((geomProdPMF 1 _ _ _ _).filter
        {w : Fin (1 + 1) → ℕ | ∑ i : Fin (1 + 1), w i = 1} hex).map Fin.init) ![1]).toReal =
      (charWitness.τ₁ ^ (-(weightedDescSum (![1] : Fin 1 → ℕ) : ℤ) + 2 * (1 : ℤ) * 1 +
          (((1 + 1).choose 2 : ℕ) : ℤ)) *
        charWitness.τ₂ ^ weightedDescSum (![1] : Fin 1 → ℕ)) /
        QCalculus.pqBinom charWitness.p⁻¹ charWitness.q⁻¹ (1 + 1) 1 at hfn
    rw [charWitness_p, charWitness_q, hb] at hfn
  on_goal 2 =>
    change ((((geomProdPMF 1 _ _ _ _).filter
        {w : Fin (1 + 1) → ℕ | ∑ i : Fin (1 + 1), w i = 1} hex).map Fin.init) ![1]).toReal =
      (charWitness.τ₁ ^ (-(weightedDescSum (![1] : Fin 1 → ℕ) : ℤ) + 2 * (1 : ℤ) * 1 +
          (((1 + 1).choose 2 : ℕ) : ℤ)) *
        charWitness.τ₂ ^ weightedDescSum (![1] : Fin 1 → ℕ)) /
        rpqFixedDualBinom charWitness.toRpqSystem (1 + 1) 1 at hfn
    rw [charWitness_rpqFixedDualBinom_2_1] at hfn
  all_goals
    rw [hlhs, charWitness_τ₁, charWitness_τ₂] at hfn
    simp only [weightedDescSum_def, Fin.sum_univ_one] at hfn; norm_num at hfn

/-- **Formal disproof of Theorem 4.3(i) Eq. (47)** (`main.tex:890-894`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) at $k = 2, r = 1, n = 1$,
the compiled marginal formula sums to $98415/3584 \ne 1$ and evaluates at $x = (0)$ to
$19683/896 > 1$, disagreeing with the exact marginal of `pqBoseEinsteinFinPMF` at both
$(p, q)$ ($6/7$) and $(p^{-1}, q^{-1})$ ($3/7$). -/
theorem refute_thm_4_3_i :
    ¬ (∀ (S : RpqCoupledSystem) (k r n : ℕ), 1 ≤ r → ∀ (hrk : r < k), 1 ≤ n → S.p < 1 →
      let Φ₁ : (Fin r → Fin (n + 1)) → ℝ := fun x ↦
        S.τ₂ ^ (∑ j : Fin r, (k - j.1) * (x j : ℕ)) /
          S.τ₁ ^ ((∑ j : Fin r, (k - j.1) * (x j : ℕ)) + 2 * k * n + (k + 1).choose 2)
      let rhs : (Fin r → Fin (n + 1)) → ℝ := fun x ↦
        Φ₁ x * rpqBinom S.toRpqSystem (k - r + n - ∑ j : Fin r, (x j : ℕ))
          (n - ∑ j : Fin r, (x j : ℕ)) / rpqBinom S.toRpqSystem (k + n) n
      (∑ x : Fin r → Fin (n + 1) with (∑ j : Fin r, (x j : ℕ)) ≤ n, rhs x = 1) ∨
      (∀ x : Fin r → Fin (n + 1), (∑ j : Fin r, (x j : ℕ)) ≤ n →
        (((pqBoseEinsteinFinPMF S.hp_pos S.hq_pos.le k n).map
          (fun z j ↦ z (Fin.castLE hrk.le j))) x).toReal = rhs x) ∨
      (∀ x : Fin r → Fin (n + 1), (∑ j : Fin r, (x j : ℕ)) ≤ n →
        (((pqBoseEinsteinFinPMF (inv_pos.mpr S.hp_pos) (inv_pos.mpr S.hq_pos).le k n).map
          (fun z j ↦ z (Fin.castLE hrk.le j))) x).toReal = rhs x)) := by
  intro h
  have hp0 : ∀ (z : Fin 2 → Fin 2) (h12 : 1 ≤ 2),
      ((![0] : Fin 1 → Fin 2) = fun j ↦ z (Fin.castLE h12 j)) ↔ z 0 = 0 := fun z _ ↦
    ⟨fun hz ↦ (congrFun hz 0).symm, fun hz ↦ by funext j; fin_cases j; simpa using hz.symm⟩
  rcases h jsWitness 2 1 1 (by decide) (by decide) (by decide) jsWitness_p_lt_one with
    hsum | hfn | hfn
  · dsimp only at hsum
    rw [jsWitness_τ₁, jsWitness_τ₂, Finset.sum_filter, sum_finOne_fun, Fin.sum_univ_two] at hsum
    simp only [jsWitness_rpqBinom, Fin.sum_univ_one] at hsum
    norm_num [pqBinom_eval_2_1, pqBinom_eval_3_1, pqInt_eval_js] at hsum
  all_goals
    have h0 := hfn ![0] (by simp)
    dsimp only at h0
    rw [jsWitness_τ₁, jsWitness_τ₂, jsWitness_rpqBinom, jsWitness_rpqBinom, PMF.map_apply,
      tsum_eq_sum (s := Finset.univ) (fun _ hmem ↦ absurd (Finset.mem_univ _) hmem),
      ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])] at h0
    simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero] at h0
    rw [sum_finTwo_two] at h0
    simp only [hp0, toReal_pqBoseEinsteinFinPMF_apply, pqBoseEinsteinWeight_def, jsWitness_p,
      jsWitness_q, weightedDescSum_def, Fin.sum_univ_one] at h0
    norm_num [Fin.sum_univ_two, pqBinom_eval_2_1, pqBinom_eval_3_1, pqInt_eval_js,
      pqInt_eval_js_inv, pqInt_eval_js_inv_norm] at h0

/-- **Formal disproof of Theorem 4.3(ii)** (`main.tex:895-900`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) at $k = 3, r = 1,
m = 2, n = 1$, conditioned on $X_1 = 0$, the compiled conditional formula evaluates at
$x_2 = 0$ to $(3/2)^{12} / (7/9) > 1$, disagreeing with unit sum and with `pqBoseEinsteinFinPMF`
at $(p, q)$ ($2/3$) and $(p^{-1}, q^{-1})$ ($1/3$). -/
theorem refute_thm_4_3_ii :
    ¬ (∀ (S : RpqCoupledSystem) (k r m n : ℕ) (hr : 1 ≤ r) (hrm : r < m) (hmk : m ≤ k)
      (hn : 1 ≤ n), S.p < 1 → ∀ (xPrefix : Fin r → Fin (n + 1)),
        let yr : ℕ := ∑ j : Fin r, (xPrefix j : ℕ)
        yr ≤ n →
        let prefProj : (Fin k → Fin (n + 1)) → (Fin r → Fin (n + 1)) :=
          fun z j ↦ z (Fin.castLE (hrm.le.trans hmk) j)
        let midProj : (Fin k → Fin (n + 1)) → (Fin (m - r) → Fin (n - yr + 1)) :=
          fun z j ↦ ⟨min (z ⟨r + j.1, by omega⟩ : ℕ) (n - yr), Nat.lt_succ_of_le (min_le_right _ _)⟩
        let Φ₂ : (Fin (m - r) → Fin (n - yr + 1)) → ℝ := fun xMid ↦
          S.τ₂ ^ (∑ j : Fin (m - r), (k - r - j.1) * (xMid j : ℕ)) /
            S.τ₁ ^ ((∑ j : Fin (m - r), (k - r - j.1) * (xMid j : ℕ)) +
              2 * k * n + (k + 1).choose 2)
        let rhs : (Fin (m - r) → Fin (n - yr + 1)) → ℝ := fun xMid ↦
          let ym : ℕ := yr + ∑ j : Fin (m - r), (xMid j : ℕ)
          Φ₂ xMid * rpqBinom S.toRpqSystem (k - m + (n - ym)) (n - ym) /
            rpqBinom S.toRpqSystem (k - r + (n - yr)) (n - yr)
        (∑ xMid : Fin (m - r) → Fin (n - yr + 1) with
          (∑ j : Fin (m - r), (xMid j : ℕ)) ≤ n - yr, rhs xMid = 1) ∨
        (∀ xMid : Fin (m - r) → Fin (n - yr + 1),
          (∑ j : Fin (m - r), (xMid j : ℕ)) ≤ n - yr →
          let μ := pqBoseEinsteinFinPMF S.hp_pos S.hq_pos.le k n
          (∑ z : Fin k → Fin (n + 1) with prefProj z = xPrefix ∧ midProj z = xMid, (μ z).toReal) /
            (∑ z : Fin k → Fin (n + 1) with prefProj z = xPrefix, (μ z).toReal) = rhs xMid) ∨
        (∀ xMid : Fin (m - r) → Fin (n - yr + 1),
          (∑ j : Fin (m - r), (xMid j : ℕ)) ≤ n - yr →
          let μ := pqBoseEinsteinFinPMF (inv_pos.mpr S.hp_pos) (inv_pos.mpr S.hq_pos).le k n
          (∑ z : Fin k → Fin (n + 1) with prefProj z = xPrefix ∧ midProj z = xMid, (μ z).toReal) /
            (∑ z : Fin k → Fin (n + 1) with prefProj z = xPrefix, (μ z).toReal) = rhs xMid)) := by
  intro h
  have hch : Nat.choose 4 2 = 6 := by decide
  have h_p00 : ∀ z : Fin 3 → Fin 2,
      (fun j : Fin 1 ↦ z (Fin.castLE (by omega) j)) = ![0] ↔ z 0 = 0 := fun z ↦
    ⟨fun hz ↦ congrFun hz 0, fun hz ↦ by funext j; fin_cases j; exact hz⟩
  rcases h jsWitness 3 1 2 1 (by decide) (by decide) (by decide) (by decide)
    jsWitness_p_lt_one ![0] (by simp) with hsum | hfn | hfn
  · dsimp only at hsum
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      Nat.sub_zero] at hsum
    rw [jsWitness_τ₁, jsWitness_τ₂, Finset.sum_filter, sum_finOne_fun] at hsum
    erw [Fin.sum_univ_two] at hsum
    simp only [jsWitness_rpqBinom] at hsum
    norm_num [hch, pqBinom_eval_2_1, pqBinom_eval_3_1, pqInt_eval_js] at hsum
  all_goals
    have h0 := hfn ![0] (by simp)
    dsimp only at h0
    rw [jsWitness_τ₁, jsWitness_τ₂, jsWitness_rpqBinom, jsWitness_rpqBinom] at h0
    simp only [Finset.sum_filter, h_p00, sum_finThree_two, toReal_pqBoseEinsteinFinPMF_apply,
      pqBoseEinsteinWeight_def, jsWitness_p, jsWitness_q, weightedDescSum_def,
      Fin.sum_univ_one, funext_iff] at h0
    norm_num [hch, Fin.sum_univ_three, pqBinom_eval_2_1, pqBinom_eval_3_1, pqBinom_eval_4_1,
      pqInt_eval_js, pqInt_eval_js_inv, pqInt_eval_js_inv_norm] at h0

/-- **Formal disproof of Theorem 4.4(i)** (`main.tex:939-943`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) at $r = 2, k = 2, n = 1,
m = (1, 1)$, the compiled mass function sums to $13/7 \ne 1$ and evaluates at $y = (0, 0)$ to
$9/7 > 1$, disagreeing with `pqBoseEinsteinFinPMF` at $(p, q)$ ($4/7$) and $(p^{-1}, q^{-1})$
($1/7$). -/
theorem refute_thm_4_4_i :
    ¬ (∀ (S : RpqCoupledSystem) (r k n : ℕ) (m : Fin r → ℕ),
      S.p < 1 → 1 ≤ r → 1 ≤ n → (∀ j : Fin r, 1 ≤ m j) → (∑ j : Fin r, m j) = k →
      let blockStart : Fin r → ℕ := fun j ↦ ∑ i : Fin r, if i < j then m i else 0
      let blockSum : (Fin k → Fin (n + 1)) → Fin r → ℕ := fun x j ↦
        ∑ i : Fin k, if blockStart j ≤ i.1 ∧ i.1 < blockStart j + m j then (x i : ℕ) else 0
      let sOf : Fin r → ℕ := fun j ↦ prefixSum m j
      let zOf : (Fin r → Fin (n + 1)) → Fin r → ℕ :=
        fun y j ↦ prefixSum (fun i ↦ (y i : ℕ)) j
      let rhs : (Fin r → Fin (n + 1)) → ℝ := fun y ↦
        S.τ₁ ^ (∑ j : Fin r, ((n : ℤ) - zOf y j - sOf j) * ((m j : ℤ) - 1)) *
          S.τ₂ ^ (∑ j : Fin r, ((k : ℤ) - sOf j + 1) * (y j : ℕ)) *
          (∏ j : Fin r, rpqBinom S.toRpqSystem (m j + (y j : ℕ) - 1) (y j : ℕ)) /
          rpqBinom S.toRpqSystem (k + n) n
      (∑ y : Fin r → Fin (n + 1) with (∑ j : Fin r, (y j : ℕ)) ≤ n, rhs y = 1) ∨
      (∀ y : Fin r → Fin (n + 1), (∑ j : Fin r, (y j : ℕ)) ≤ n →
        let μ := pqBoseEinsteinFinPMF S.hp_pos S.hq_pos.le k n
        (∑ x : Fin k → Fin (n + 1) with ∀ j : Fin r, blockSum x j = (y j : ℕ), (μ x).toReal) =
          rhs y) ∨
      (∀ y : Fin r → Fin (n + 1), (∑ j : Fin r, (y j : ℕ)) ≤ n →
        let μ := pqBoseEinsteinFinPMF (inv_pos.mpr S.hp_pos) (inv_pos.mpr S.hq_pos).le k n
        (∑ x : Fin k → Fin (n + 1) with ∀ j : Fin r, blockSum x j = (y j : ℕ), (μ x).toReal) =
          rhs y)) := by
  intro h
  let m : Fin 2 → ℕ := ![1, 1]
  rcases h jsWitness 2 2 1 m jsWitness_p_lt_one (by decide) (by decide)
    (fun j ↦ by fin_cases j <;> decide) (by decide) with hsum | hfn | hfn
  · dsimp only at hsum
    rw [jsWitness_τ₁, jsWitness_τ₂, Finset.sum_filter, sum_finTwo_two] at hsum
    simp only [jsWitness_rpqBinom, prefixSum_def] at hsum
    norm_num [m, Fin.sum_univ_two, Fin.prod_univ_two, pqBinom_eval_3_1, pqInt_eval_js] at hsum
  all_goals
    have h0 := hfn ![0, 0] (by simp)
    dsimp only at h0
    rw [jsWitness_τ₁, jsWitness_τ₂] at h0; simp only [Finset.sum_filter] at h0
    simp_rw [sum_finTwo_two] at h0
    simp only [jsWitness_rpqBinom, toReal_pqBoseEinsteinFinPMF_apply, pqBoseEinsteinWeight_def,
      jsWitness_p, jsWitness_q, Fin.forall_fin_two, prefixSum_def, Fin.sum_univ_two,
      Fin.prod_univ_two, weightedDescSum_def] at h0
    norm_num [m, pqBinom_eval_3_1, pqInt_eval_js, pqInt_eval_js_inv,
      pqInt_eval_js_inv_norm] at h0

/-- **Formal disproof of Theorem 4.4(ii)** (`main.tex:944-948`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) at $r = 2, \nu = 1,
k = 2, n = 1, m = (1, 1)$, the compiled marginal formula sums to $10/7 \ne 1$ and evaluates at
$y = (0)$ to $9/7 > 1$, disagreeing with both $(p, q)$ ($6/7$) and $(p^{-1}, q^{-1})$ ($3/7$). -/
theorem refute_thm_4_4_ii :
    ¬ (∀ (S : RpqCoupledSystem) (r ν k n : ℕ) (_hν : 1 ≤ ν) (hνr : ν < r) (m : Fin r → ℕ),
      S.p < 1 → 1 ≤ n → (∀ j : Fin r, 1 ≤ m j) → (∑ j : Fin r, m j) = k →
      let blockStart : Fin r → ℕ := fun j ↦ ∑ i : Fin r, if i < j then m i else 0
      let blockSum : (Fin k → Fin (n + 1)) → Fin r → ℕ := fun x j ↦
        ∑ i : Fin k, if blockStart j ≤ i.1 ∧ i.1 < blockStart j + m j then (x i : ℕ) else 0
      let sν : ℕ := ∑ j : Fin ν, m (Fin.castLE hνr.le j)
      let rhs : (Fin ν → Fin (n + 1)) → ℝ := fun y ↦
        let zν : ℕ := ∑ j : Fin ν, (y j : ℕ)
        S.τ₁ ^ (∑ j : Fin ν,
            ((n : ℤ) - prefixSum (fun i ↦ (y i : ℕ)) j -
                prefixSum m (Fin.castLE hνr.le j)) *
              ((m (Fin.castLE hνr.le j) : ℤ) - 1)) *
          S.τ₂ ^ (∑ j : Fin ν,
            ((k : ℤ) - prefixSum m (Fin.castLE hνr.le j) + 1) * (y j : ℕ)) *
          (∏ j : Fin ν, rpqBinom S.toRpqSystem (m (Fin.castLE hνr.le j) + (y j : ℕ) - 1)
            (y j : ℕ)) *
          rpqBinom S.toRpqSystem (k - sν + n - zν) (n - zν) / rpqBinom S.toRpqSystem (k + n) n
      (∑ y : Fin ν → Fin (n + 1) with (∑ j : Fin ν, (y j : ℕ)) ≤ n, rhs y = 1) ∨
      (∀ y : Fin ν → Fin (n + 1), (∑ j : Fin ν, (y j : ℕ)) ≤ n →
        let μ := pqBoseEinsteinFinPMF S.hp_pos S.hq_pos.le k n
        (∑ x : Fin k → Fin (n + 1) with
            ∀ j : Fin ν, blockSum x (Fin.castLE hνr.le j) = (y j : ℕ), (μ x).toReal) = rhs y) ∨
      (∀ y : Fin ν → Fin (n + 1), (∑ j : Fin ν, (y j : ℕ)) ≤ n →
        let μ := pqBoseEinsteinFinPMF (inv_pos.mpr S.hp_pos) (inv_pos.mpr S.hq_pos).le k n
        (∑ x : Fin k → Fin (n + 1) with
            ∀ j : Fin ν, blockSum x (Fin.castLE hνr.le j) = (y j : ℕ), (μ x).toReal) =
          rhs y)) := by
  intro h
  let m : Fin 2 → ℕ := ![1, 1]
  rcases h jsWitness 2 1 2 1 (by decide) (by decide) m jsWitness_p_lt_one (by decide)
    (fun j ↦ by fin_cases j <;> decide) (by decide) with hsum | hfn | hfn
  · dsimp only at hsum
    rw [jsWitness_τ₁, jsWitness_τ₂, Finset.sum_filter, sum_finOne_fun, Fin.sum_univ_two] at hsum
    simp only [jsWitness_rpqBinom, prefixSum_def, Fin.sum_univ_one, Fin.prod_univ_one] at hsum
    norm_num [m, Fin.sum_univ_two, pqBinom_eval_2_1, pqBinom_eval_3_1, pqInt_eval_js] at hsum
  all_goals
    have h0 := hfn ![0] (by simp)
    dsimp only at h0
    rw [jsWitness_τ₁, jsWitness_τ₂] at h0; simp only [Finset.sum_filter] at h0
    simp_rw [sum_finTwo_two] at h0
    simp only [jsWitness_rpqBinom, toReal_pqBoseEinsteinFinPMF_apply, pqBoseEinsteinWeight_def,
      jsWitness_p, jsWitness_q, Fin.forall_fin_one, prefixSum_def, Fin.sum_univ_one,
      Fin.prod_univ_one, weightedDescSum_def] at h0
    norm_num [m, Fin.sum_univ_two, pqBinom_eval_2_1, pqBinom_eval_3_1, pqInt_eval_js,
      pqInt_eval_js_inv, pqInt_eval_js_inv_norm] at h0

/-- **Formal disproof of Theorem 4.4(iii)** (`main.tex:949-955`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) at $r = 2, \nu = 1,
l = 2$ (the paper's upper block index), $K = 2, m = (1, 1), n = 1, y_1 = 0$, the compiled
conditional formula sums to $4/3 \ne 1$ and evaluates at $y_2 = 0$ to $1$, disagreeing with
both $(p, q)$ ($2/3$) and $(p^{-1}, q^{-1})$ ($1/3$). -/
theorem refute_thm_4_4_iii :
    ¬ (∀ (S : RpqCoupledSystem) (r ν l K n : ℕ) (_hν : 1 ≤ ν) (hνl : ν < l) (hlr : l ≤ r)
      (m : Fin r → ℕ), S.p < 1 → 1 ≤ n → (∀ j : Fin r, 1 ≤ m j) → (∑ j : Fin r, m j) = K →
      ∀ (yPref : Fin ν → Fin (n + 1)),
        let zν : ℕ := ∑ j : Fin ν, (yPref j : ℕ)
        zν ≤ n →
        let blockStart : Fin r → ℕ := fun j ↦ ∑ i : Fin r, if i < j then m i else 0
        let blockSum : (Fin K → Fin (n + 1)) → Fin r → ℕ := fun x j ↦
          ∑ i : Fin K, if blockStart j ≤ i.1 ∧ i.1 < blockStart j + m j then (x i : ℕ) else 0
        let sOf : ℕ → ℕ := fun t ↦ ∑ i : Fin r, if i.1 ≤ t then m i else 0
        let zOf : (Fin (l - ν) → Fin (n - zν + 1)) → ℕ → ℕ := fun yTail t ↦
          (∑ i : Fin ν, if i.1 ≤ t then (yPref i : ℕ) else 0) +
            ∑ i : Fin (l - ν), if ν + i.1 ≤ t then (yTail i : ℕ) else 0
        let rhs : (Fin (l - ν) → Fin (n - zν + 1)) → ℝ := fun yTail ↦
          S.τ₁ ^ (∑ j : Fin (l - ν),
              ((n : ℤ) - zOf yTail (ν + j.1) - sOf (ν + j.1)) *
                ((m ⟨ν + j.1, by omega⟩ : ℤ) - 1)) *
            S.τ₂ ^ (∑ j : Fin (l - ν), ((K : ℤ) - sOf (ν + j.1) + 1) * (yTail j : ℕ)) *
            (∏ j : Fin (l - ν),
              rpqBinom S.toRpqSystem (m ⟨ν + j.1, by omega⟩ + (yTail j : ℕ) - 1) (yTail j : ℕ)) *
            rpqBinom S.toRpqSystem (K - sOf (l - 1) + n - zOf yTail (l - 1))
              (n - zOf yTail (l - 1)) /
            rpqBinom S.toRpqSystem (K - sOf (ν - 1) + n - zν) (n - zν)
        (∑ yTail : Fin (l - ν) → Fin (n - zν + 1) with
          (∑ j : Fin (l - ν), (yTail j : ℕ)) ≤ n - zν, rhs yTail = 1) ∨
        (∀ yTail : Fin (l - ν) → Fin (n - zν + 1),
          (∑ j : Fin (l - ν), (yTail j : ℕ)) ≤ n - zν →
          let μ := pqBoseEinsteinFinPMF S.hp_pos S.hq_pos.le K n
          (∑ x : Fin K → Fin (n + 1) with
              (∀ j : Fin ν, blockSum x (Fin.castLE (hνl.le.trans hlr) j) = (yPref j : ℕ)) ∧
              (∀ j : Fin (l - ν), blockSum x ⟨ν + j.1, by omega⟩ = (yTail j : ℕ)),
            (μ x).toReal) /
            (∑ x : Fin K → Fin (n + 1) with
              ∀ j : Fin ν, blockSum x (Fin.castLE (hνl.le.trans hlr) j) = (yPref j : ℕ),
              (μ x).toReal) = rhs yTail) ∨
        (∀ yTail : Fin (l - ν) → Fin (n - zν + 1),
          (∑ j : Fin (l - ν), (yTail j : ℕ)) ≤ n - zν →
          let μ := pqBoseEinsteinFinPMF (inv_pos.mpr S.hp_pos) (inv_pos.mpr S.hq_pos).le K n
          (∑ x : Fin K → Fin (n + 1) with
              (∀ j : Fin ν, blockSum x (Fin.castLE (hνl.le.trans hlr) j) = (yPref j : ℕ)) ∧
              (∀ j : Fin (l - ν), blockSum x ⟨ν + j.1, by omega⟩ = (yTail j : ℕ)),
            (μ x).toReal) /
            (∑ x : Fin K → Fin (n + 1) with
              ∀ j : Fin ν, blockSum x (Fin.castLE (hνl.le.trans hlr) j) = (yPref j : ℕ),
              (μ x).toReal) = rhs yTail)) := by
  intro h
  let m : Fin 2 → ℕ := ![1, 1]
  have hs0 : (∑ i : Fin 2, if i.1 ≤ 0 then m i else 0) = 1 := by decide
  have hs1 : (∑ i : Fin 2, if i.1 ≤ 1 then m i else 0) = 2 := by decide
  rcases h jsWitness 2 1 2 2 1 (by decide) (by decide) (by decide) m jsWitness_p_lt_one
    (by decide) (fun j ↦ by fin_cases j <;> decide) (by decide) ![0] (by simp) with
    hsum | hfn | hfn
  · dsimp only at hsum
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      Nat.sub_zero] at hsum
    rw [jsWitness_τ₁, jsWitness_τ₂, Finset.sum_filter, sum_finOne_fun] at hsum
    erw [Fin.sum_univ_two] at hsum
    simp only [jsWitness_rpqBinom, Nat.sub_self, show (2 : ℕ) - 1 = 1 from rfl, hs0] at hsum
    norm_num [m, Fin.sum_univ_two, pqBinom_eval_2_1, pqInt_eval_js] at hsum
  all_goals
    have h0 := hfn ![0] (by simp)
    dsimp only at h0
    rw [jsWitness_τ₁, jsWitness_τ₂] at h0; simp only [Finset.sum_filter] at h0
    simp_rw [sum_finTwo_two] at h0
    simp only [jsWitness_rpqBinom, toReal_pqBoseEinsteinFinPMF_apply, pqBoseEinsteinWeight_def,
      jsWitness_p, jsWitness_q, Fin.forall_fin_one, Fin.sum_univ_one, Nat.sub_self,
      show (2 : ℕ) - 1 = 1 from rfl, hs1, hs0, weightedDescSum_def] at h0
    norm_num [m, Fin.sum_univ_two, pqBinom_eval_2_1, pqBinom_eval_3_1, pqInt_eval_js,
      pqInt_eval_js_inv, pqInt_eval_js_inv_norm] at h0

/-- **Formal disproof of Theorem 4.5 mean Eq. (68)** (`main.tex:1021-1023`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) at $k = 2, n = 2,
i_1 = 1$, the compiled formula gives $512/137781$, disagreeing with `pqBoseEinsteinPMF` at
$(p, q)$ ($1/5$) and at $(p^{-1}, q^{-1})$ ($12/5$ for `QCalculus.pqInt`, $-54/5$ for
`rpqFixedDualNumber`). -/
theorem refute_thm_4_5_mean :
    ¬ (∀ (S : RpqCoupledSystem) (k n i₁ : ℕ), S.p < 1 → (_hk : 2 ≤ k) → 1 ≤ n → 1 ≤ i₁ →
      i₁ ≤ n →
      let rhs : ℝ :=
        S.τ₁ ^ (2 * k * n + (k + 1).choose 2) * S.τ₂ ^ (k * i₁) *
          rpqDescFactorial S.toRpqSystem n i₁ * rpqFactorial S.toRpqSystem i₁ /
          (S.τ₁ ^ (k * i₁) * rpqDescFactorial S.toRpqSystem (k + i₁) i₁)
      (∑' x : Fin k → ℕ,
        ((pqBoseEinsteinPMF S.hp_pos S.hq_pos.le k n) x).toReal *
          rpqDescFactorial S.toRpqSystem (x ⟨0, by omega⟩) i₁ = rhs) ∨
      (∑' x : Fin k → ℕ,
        ((pqBoseEinsteinPMF (inv_pos.mpr S.hp_pos) (inv_pos.mpr S.hq_pos).le k n) x).toReal *
          pqDescFactorial S.p⁻¹ S.q⁻¹ (x ⟨0, by omega⟩) i₁ = rhs) ∨
      (∑' x : Fin k → ℕ,
        ((pqBoseEinsteinPMF (inv_pos.mpr S.hp_pos) (inv_pos.mpr S.hq_pos).le k n) x).toReal *
          (∏ j ∈ Finset.range i₁, rpqFixedDualNumber S.toRpqSystem (x ⟨0, by omega⟩ - j)) =
        rhs)) := by
  intro h
  rcases h jsWitness 2 2 1 jsWitness_p_lt_one (by decide) (by decide) (by decide) (by decide) with
    hfn | hfn | hfn
  on_goal 3 => simp only [Finset.prod_range_one, Nat.sub_zero, jsWitness_rpqFixedDualNumber] at hfn
  all_goals
    rw [tsum_pqBoseEinsteinPMF_mul, sum_finTwo_three] at hfn
    simp only [toReal_pqBoseEinsteinFinPMF_apply, pqBoseEinsteinWeight_def, jsWitness_p,
      jsWitness_q, jsWitness_τ₁, jsWitness_τ₂, jsWitness_rpqDescFactorial, jsWitness_rpqFactorial,
      pqDescFactorial_one, QCalculus.pqFactorial_succ, QCalculus.pqFactorial_zero, pqInt_eval_js,
      pqInt_eval_js_inv, weightedDescSum_def] at hfn
    norm_num [Fin.sum_univ_two, pqBinom_eval_4_2] at hfn

private lemma pow_three_halves_ne (x k : ℕ) (c : ℝ)
    (h1 : (3 / 2 : ℝ) ^ k < c) (h2 : c < (3 / 2 : ℝ) ^ (k + 1)) (heq : (3 / 2 : ℝ) ^ x = c) :
    False := by
  rcases le_or_gt x k with hx | hx
  · have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) hx; linarith
  · have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) hx
    rw [Nat.succ_eq_add_one] at hp; linarith

/-- **Formal disproof of Theorem 4.5 variance** (`main.tex:1025-1027`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) at $k = 2, n = 2$,
quantifying universally over EVERY $x_1 \in \mathbb{N}$ (the unbound variable in
$\tau_1^{1 - x_1}$), the compiled RHS $(70 (3/2)^{x_1} - 8) / 735$ never equals the true
variance under `pqBoseEinsteinPMF` at $(p, q)$ ($4/25$) or at $(p^{-1}, q^{-1})$ ($96/25$ for
`QCalculus.pqInt`, $1944/25$ for `rpqFixedDualNumber`). -/
theorem refute_thm_4_5_var (x₁ : ℕ) :
    ¬ (∀ (S : RpqCoupledSystem) (k n : ℕ), S.p < 1 → (_hk : 2 ≤ k) → 2 ≤ n →
      let rhs : ℝ :=
        S.τ₂ ^ (2 * k + 1) * rpqDescFactorial S.toRpqSystem n 2 * rpqFactorial S.toRpqSystem 2 /
            rpqDescFactorial S.toRpqSystem (k + 2) 2 +
          S.τ₁ ^ (1 - (x₁ : ℤ)) * S.τ₂ ^ k * rpqNumber S.toRpqSystem n /
            rpqNumber S.toRpqSystem (k + 1) -
          S.τ₂ ^ (2 * k) * (rpqNumber S.toRpqSystem n) ^ 2 / (rpqNumber S.toRpqSystem (k + 1)) ^ 2
      let μ₁ := pqBoseEinsteinPMF S.hp_pos S.hq_pos.le k n
      let μ₂ := pqBoseEinsteinPMF (inv_pos.mpr S.hp_pos) (inv_pos.mpr S.hq_pos).le k n
      let f₁ : (Fin k → ℕ) → ℝ := fun x ↦ rpqNumber S.toRpqSystem (x ⟨0, by omega⟩)
      let f₂ : (Fin k → ℕ) → ℝ := fun x ↦ QCalculus.pqInt S.p⁻¹ S.q⁻¹ (x ⟨0, by omega⟩)
      let f₃ : (Fin k → ℕ) → ℝ := fun x ↦ rpqFixedDualNumber S.toRpqSystem (x ⟨0, by omega⟩)
      (∑' x : Fin k → ℕ, (μ₁ x).toReal *
        (f₁ x - ∑' y : Fin k → ℕ, (μ₁ y).toReal * f₁ y) ^ 2 = rhs) ∨
      (∑' x : Fin k → ℕ, (μ₂ x).toReal *
        (f₂ x - ∑' y : Fin k → ℕ, (μ₂ y).toReal * f₂ y) ^ 2 = rhs) ∨
      (∑' x : Fin k → ℕ, (μ₂ x).toReal *
        (f₃ x - ∑' y : Fin k → ℕ, (μ₂ y).toReal * f₃ y) ^ 2 = rhs)) := by
  intro h
  have hpow : (2 / 3 : ℝ) ^ (1 - (x₁ : ℤ)) = (2 / 3 : ℝ) * (3 / 2 : ℝ) ^ x₁ := by
    rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast, div_eq_mul_inv, ← inv_pow]; norm_num
  rcases h jsWitness 2 2 jsWitness_p_lt_one (by decide) (by decide) with hfn | hfn | hfn
  on_goal 3 => simp only [jsWitness_rpqFixedDualNumber] at hfn
  all_goals
    simp_rw [tsum_pqBoseEinsteinPMF_mul] at hfn; rw [pmfVar_eq_expect_sq_sub] at hfn
    simp only [sum_finTwo_three, toReal_pqBoseEinsteinFinPMF_apply, pqBoseEinsteinWeight_def,
      jsWitness_p, jsWitness_q, jsWitness_τ₁, jsWitness_τ₂, jsWitness_rpqNumber,
      jsWitness_rpqFactorial, jsWitness_rpqDescFactorial, pqDescFactorial_two,
      QCalculus.pqFactorial_succ, QCalculus.pqFactorial_zero, pqInt_eval_js, pqInt_eval_js_inv,
      weightedDescSum_def, hpow] at hfn
    norm_num [Fin.sum_univ_two, pqBinom_eval_4_2] at hfn
  · exact pow_three_halves_ne x₁ 1 (314 / 175) (by norm_num) (by norm_num) (by linarith)
  · exact pow_three_halves_ne x₁ 9 (7076 / 175) (by norm_num) (by norm_num) (by linarith)
  · exact pow_three_halves_ne x₁ 16 (142904 / 175) (by norm_num) (by norm_num) (by linarith)

/-- **Formal disproof of Theorem 4.5 weighted second moment** (`main.tex:1030`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) at $k = 2, n = 2,
i_2 = 1$, the compiled formula evaluates to $1024/137781$, disagreeing with `pqBoseEinsteinPMF`
at $(p, q)$ ($13/35$) and at $(p^{-1}, q^{-1})$ ($24/35$ for `QCalculus.pqInt`, $-108/35$ for
`rpqFixedDualNumber`). -/
theorem refute_thm_4_5_weighted_snd :
    ¬ (∀ (S : RpqCoupledSystem) (k n i₂ : ℕ), S.p < 1 → (_hk : 2 ≤ k) → 2 ≤ n → 1 ≤ i₂ →
      i₂ ≤ n →
      let rhs : ℝ :=
        S.τ₁ ^ ((1 - (k : ℤ)) * i₂ + 2 * k * n + (k + 1).choose 2) *
          S.τ₂ ^ ((k - 1) * i₂) * rpqFactorial S.toRpqSystem i₂ *
          rpqDescFactorial S.toRpqSystem n i₂ /
          rpqDescFactorial S.toRpqSystem (k + i₂) i₂
      let μ₁ := pqBoseEinsteinPMF S.hp_pos S.hq_pos.le k n
      let μ₂ := pqBoseEinsteinPMF (inv_pos.mpr S.hp_pos) (inv_pos.mpr S.hq_pos).le k n
      (∑' x : Fin k → ℕ, (μ₁ x).toReal *
        (S.τ₁ ^ (-((i₂ * x ⟨0, by omega⟩ : ℕ) : ℤ)) * S.τ₂ ^ (i₂ * x ⟨0, by omega⟩) *
          rpqDescFactorial S.toRpqSystem (x ⟨1, by omega⟩) i₂) = rhs) ∨
      (∑' x : Fin k → ℕ, (μ₂ x).toReal *
        (S.τ₁ ^ (-((i₂ * x ⟨0, by omega⟩ : ℕ) : ℤ)) * S.τ₂ ^ (i₂ * x ⟨0, by omega⟩) *
          pqDescFactorial S.p⁻¹ S.q⁻¹ (x ⟨1, by omega⟩) i₂) = rhs) ∨
      (∑' x : Fin k → ℕ, (μ₂ x).toReal *
        (S.τ₁ ^ (-((i₂ * x ⟨0, by omega⟩ : ℕ) : ℤ)) * S.τ₂ ^ (i₂ * x ⟨0, by omega⟩) *
          ∏ j ∈ Finset.range i₂, rpqFixedDualNumber S.toRpqSystem (x ⟨1, by omega⟩ - j)) =
        rhs)) := by
  intro h
  rcases h jsWitness 2 2 1 jsWitness_p_lt_one (by decide) (by decide) (by decide) (by decide) with
    hfn | hfn | hfn
  on_goal 3 => simp only [Finset.prod_range_one, Nat.sub_zero, jsWitness_rpqFixedDualNumber] at hfn
  all_goals
    rw [tsum_pqBoseEinsteinPMF_mul, sum_finTwo_three] at hfn
    simp only [toReal_pqBoseEinsteinFinPMF_apply, pqBoseEinsteinWeight_def, jsWitness_p,
      jsWitness_q, jsWitness_τ₁, jsWitness_τ₂, jsWitness_rpqDescFactorial, jsWitness_rpqFactorial,
      pqDescFactorial_one, QCalculus.pqFactorial_succ, QCalculus.pqFactorial_zero, pqInt_eval_js,
      pqInt_eval_js_inv, weightedDescSum_def] at hfn
    norm_num [Fin.sum_univ_two, pqBinom_eval_4_2, zpow_neg] at hfn

/-- **Formal disproof of Theorem 4.5 covariance** (`main.tex:1035-1038`,
`arXiv:2305.18194v1`): on `jsRpqSystem (2/3) (1/3)` ($0 < q < p < 1$) at $k = 2, n = 2$,
the compiled formula evaluates to $-1/178605$, disagreeing with `pqBoseEinsteinPMF` at $(p, q)$
($-6/175$) and at $(p^{-1}, q^{-1})$ ($-268/175$ for `QCalculus.pqInt`, $-5427/175$ for
`rpqFixedDualNumber`). -/
theorem refute_thm_4_5_cov :
    ¬ (∀ (S : RpqCoupledSystem) (k n : ℕ), S.p < 1 → (_hk : 2 ≤ k) → 2 ≤ n →
      let nabla : ℝ := S.τ₂ * rpqNumber S.toRpqSystem (n - 1) * rpqNumber S.toRpqSystem (k + 1) -
        S.τ₁ * rpqNumber S.toRpqSystem n * rpqNumber S.toRpqSystem (k + 2)
      let rhs : ℝ := S.τ₂ ^ (2 * k - 1) * rpqNumber S.toRpqSystem n * nabla /
        (S.τ₂ ^ (2 * (k : ℤ) * (1 - n) - ((k + 1).choose 2 : ℤ)) *
          (rpqNumber S.toRpqSystem (k + 1)) ^ 2 * rpqNumber S.toRpqSystem (k + 2))
      let μ₁ := pqBoseEinsteinPMF S.hp_pos S.hq_pos.le k n
      let μ₂ := pqBoseEinsteinPMF (inv_pos.mpr S.hp_pos) (inv_pos.mpr S.hq_pos).le k n
      let f₁ : (Fin k → ℕ) → ℝ := fun x ↦ rpqNumber S.toRpqSystem (x ⟨0, by omega⟩)
      let g₁ : (Fin k → ℕ) → ℝ := fun x ↦
        S.τ₁ ^ (-(x ⟨0, by omega⟩ : ℤ)) * S.τ₂ ^ (x ⟨0, by omega⟩) *
          rpqNumber S.toRpqSystem (x ⟨1, by omega⟩)
      let f₂ : (Fin k → ℕ) → ℝ := fun x ↦ QCalculus.pqInt S.p⁻¹ S.q⁻¹ (x ⟨0, by omega⟩)
      let g₂ : (Fin k → ℕ) → ℝ := fun x ↦
        S.τ₁ ^ (-(x ⟨0, by omega⟩ : ℤ)) * S.τ₂ ^ (x ⟨0, by omega⟩) *
          QCalculus.pqInt S.p⁻¹ S.q⁻¹ (x ⟨1, by omega⟩)
      let f₃ : (Fin k → ℕ) → ℝ := fun x ↦ rpqFixedDualNumber S.toRpqSystem (x ⟨0, by omega⟩)
      let g₃ : (Fin k → ℕ) → ℝ := fun x ↦
        S.τ₁ ^ (-(x ⟨0, by omega⟩ : ℤ)) * S.τ₂ ^ (x ⟨0, by omega⟩) *
          rpqFixedDualNumber S.toRpqSystem (x ⟨1, by omega⟩)
      (∑' x : Fin k → ℕ, (μ₁ x).toReal *
        ((f₁ x - ∑' y : Fin k → ℕ, (μ₁ y).toReal * f₁ y) *
          (g₁ x - ∑' y : Fin k → ℕ, (μ₁ y).toReal * g₁ y)) = rhs) ∨
      (∑' x : Fin k → ℕ, (μ₂ x).toReal *
        ((f₂ x - ∑' y : Fin k → ℕ, (μ₂ y).toReal * f₂ y) *
          (g₂ x - ∑' y : Fin k → ℕ, (μ₂ y).toReal * g₂ y)) = rhs) ∨
      (∑' x : Fin k → ℕ, (μ₂ x).toReal *
        ((f₃ x - ∑' y : Fin k → ℕ, (μ₂ y).toReal * f₃ y) *
          (g₃ x - ∑' y : Fin k → ℕ, (μ₂ y).toReal * g₃ y)) = rhs)) := by
  intro h
  rcases h jsWitness 2 2 jsWitness_p_lt_one (by decide) (by decide) with hfn | hfn | hfn
  on_goal 3 => simp only [jsWitness_rpqFixedDualNumber] at hfn
  all_goals
    simp_rw [tsum_pqBoseEinsteinPMF_mul] at hfn; rw [pmfCov_eq_expect_mul_sub] at hfn
    simp only [sum_finTwo_three, toReal_pqBoseEinsteinFinPMF_apply, pqBoseEinsteinWeight_def,
      jsWitness_p, jsWitness_q, jsWitness_τ₁, jsWitness_τ₂, jsWitness_rpqNumber, pqInt_eval_js,
      pqInt_eval_js_inv, weightedDescSum_def] at hfn
    norm_num [Fin.sum_univ_two, pqBinom_eval_4_2, zpow_neg] at hfn

/-- **Formal disproof of Section 4.2 PMF** (`main.tex:1120-1122`, `arXiv:2305.18194v1`):
for $p = 2/3, q = 1/3$ at $k = 1, n = 1$, the compiled $(p, q)$-Bose--Einstein mass function sums
to $8/81 \ne 1$. -/
theorem refute_sec_4_2_pmf :
    ¬ (∀ (p q : ℝ), 0 < q → q < p → p < 1 → ∀ k n : ℕ, 1 ≤ k → 1 ≤ n →
      ∑ x : Fin k → Fin (n + 1) with (∑ j : Fin k, (x j : ℕ)) ≤ n,
        p ^ (-(weightedDescSum (fun j ↦ (x j : ℕ)) : ℤ) + 2 * (k : ℤ) * n +
            (((k + 1).choose 2 : ℕ) : ℤ)) *
          q ^ (weightedDescSum (fun j ↦ (x j : ℕ))) / QCalculus.pqBinom p⁻¹ q⁻¹ (k + n) n = 1) := by
  intro h
  have h1 := h (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) 1 1 (by decide) (by decide)
  have hb : QCalculus.pqBinom (2 / 3 : ℝ)⁻¹ (1 / 3 : ℝ)⁻¹ (1 + 1) 1 = 9 / 2 := by
    change QCalculus.pqBinom (2 / 3 : ℝ)⁻¹ (1 / 3 : ℝ)⁻¹ 2 1 = 9 / 2
    rw [pqBinom_eval_2_1]; norm_num
  rw [hb, Finset.sum_filter, sum_finOne_fun, Fin.sum_univ_two] at h1
  simp only [weightedDescSum_def, Fin.sum_univ_one] at h1; norm_num [zpow_neg] at h1

/-- **Formal disproof of Section 4.2 mean** (`main.tex:1170`, `arXiv:2305.18194v1`):
for $p = 2/3, q = 1/3$ at $k = 2, n = 2, i_1 = 1$, the compiled formula gives $1/7$, whereas
`pqBoseEinsteinPMF` gives $1/5$ at $(p, q)$ (and $4/5$ or $12/5$ at $(p^{-1}, q^{-1})$). -/
theorem refute_sec_4_2_mean :
    ¬ (∀ (p q : ℝ) (hp : 0 < p) (hq : 0 < q), q < p → p < 1 →
      ∀ (k n i₁ : ℕ) (_hk : 2 ≤ k), 1 ≤ n → 1 ≤ i₁ → i₁ ≤ n →
      let rhs : ℝ :=
        q ^ (k * i₁) * pqDescFactorial p q n i₁ * QCalculus.pqFactorial p q i₁ /
          pqDescFactorial p q (k + i₁) i₁
      let μ₁ := pqBoseEinsteinPMF hp hq.le k n
      let μ₂ := pqBoseEinsteinPMF (inv_pos.mpr hp) (inv_pos.mpr hq).le k n
      (∑' x : Fin k → ℕ, (μ₁ x).toReal * pqDescFactorial p q (x ⟨0, by omega⟩) i₁ = rhs) ∨
      (∑' x : Fin k → ℕ, (μ₂ x).toReal * pqDescFactorial p q (x ⟨0, by omega⟩) i₁ = rhs) ∨
      (∑' x : Fin k → ℕ, (μ₂ x).toReal * pqDescFactorial p⁻¹ q⁻¹ (x ⟨0, by omega⟩) i₁ = rhs)) := by
  intro h
  rcases h (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2 1
    (by decide) (by decide) (by decide) (by decide) with hdir | hdual | hinv <;>
    (rw [tsum_pqBoseEinsteinPMF_mul, sum_finTwo_three] at *
     simp only [toReal_pqBoseEinsteinFinPMF_apply, pqBoseEinsteinWeight_def, pqDescFactorial_one,
       QCalculus.pqFactorial_succ, QCalculus.pqFactorial_zero, pqInt_eval_js, pqInt_eval_js_inv,
       weightedDescSum_def] at *
     norm_num [Fin.sum_univ_two, pqBinom_eval_4_2] at *)

/-- **Formal disproof of Section 4.2 covariance** (`main.tex:1182-1184`,
`arXiv:2305.18194v1`): for $p = 2/3, q = 1/3$ at $k = 2, n = 2$, the compiled formula gives
$-8/245$, whereas `pqBoseEinsteinPMF` gives $-4/75$ at $(p, q)$ (and $-64/525$ or $-776/525$ at
$(p^{-1}, q^{-1})$). -/
theorem refute_sec_4_2_cov :
    ¬ (∀ (p q : ℝ) (hp : 0 < p) (hq : 0 < q), q < p → p < 1 →
      ∀ (k n : ℕ) (_hk : 2 ≤ k), 2 ≤ n →
      let nabla : ℝ :=
        q * QCalculus.pqInt p q (n - 1) * QCalculus.pqInt p q (k + 1) -
          QCalculus.pqInt p q n * QCalculus.pqInt p q (k + 2)
      let rhs : ℝ :=
        q ^ (2 * k - 1) * QCalculus.pqInt p q n * nabla /
          ((QCalculus.pqInt p q (k + 1)) ^ 2 * QCalculus.pqInt p q (k + 2))
      let μ₁ := pqBoseEinsteinPMF hp hq.le k n
      let μ₂ := pqBoseEinsteinPMF (inv_pos.mpr hp) (inv_pos.mpr hq).le k n
      let f₁ : (Fin k → ℕ) → ℝ := fun x ↦ QCalculus.pqInt p q (x ⟨0, by omega⟩)
      let g₁ : (Fin k → ℕ) → ℝ :=
        fun x ↦ q ^ x ⟨0, by omega⟩ * QCalculus.pqInt p q (x ⟨1, by omega⟩)
      let f₂ : (Fin k → ℕ) → ℝ := fun x ↦ QCalculus.pqInt p⁻¹ q⁻¹ (x ⟨0, by omega⟩)
      let g₂ : (Fin k → ℕ) → ℝ := fun x ↦
        q ^ x ⟨0, by omega⟩ * QCalculus.pqInt p⁻¹ q⁻¹ (x ⟨1, by omega⟩)
      (∑' x : Fin k → ℕ, (μ₁ x).toReal *
        ((f₁ x - ∑' y : Fin k → ℕ, (μ₁ y).toReal * f₁ y) *
          (g₁ x - ∑' y : Fin k → ℕ, (μ₁ y).toReal * g₁ y)) = rhs) ∨
      (∑' x : Fin k → ℕ, (μ₂ x).toReal *
        ((f₁ x - ∑' y : Fin k → ℕ, (μ₂ y).toReal * f₁ y) *
          (g₁ x - ∑' y : Fin k → ℕ, (μ₂ y).toReal * g₁ y)) = rhs) ∨
      (∑' x : Fin k → ℕ, (μ₂ x).toReal *
        ((f₂ x - ∑' y : Fin k → ℕ, (μ₂ y).toReal * f₂ y) *
          (g₂ x - ∑' y : Fin k → ℕ, (μ₂ y).toReal * g₂ y)) = rhs)) := by
  intro h
  rcases h (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 2
    (by decide) (by decide) with hdir | hdual | hinv <;>
    (simp_rw [tsum_pqBoseEinsteinPMF_mul] at *
     rw [pmfCov_eq_expect_mul_sub] at *
     simp only [sum_finTwo_three, toReal_pqBoseEinsteinFinPMF_apply, pqBoseEinsteinWeight_def,
       pqInt_eval_js, pqInt_eval_js_inv, weightedDescSum_def] at *
     norm_num [Fin.sum_univ_two, pqBinom_eval_4_2] at *)

end Papers.arxiv_2305_18194
