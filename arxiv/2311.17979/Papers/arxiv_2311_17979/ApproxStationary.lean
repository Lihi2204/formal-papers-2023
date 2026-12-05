module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Gallinger, Lea Popovic, "Asymmetric
   autocatalytic reactions and their stationary distribution", arXiv:2311.17979,
   https://arxiv.org/abs/2311.17979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17979.Model
public import Papers.arxiv_2311_17979.Moran

/-!
# Approximate Stationary Distribution, Symmetric Exactness, and Balance Residual

This module formalizes the approximate stationary distribution $\tilde{\Pi}$ of the open
Togashi–Kaneko autocatalytic reaction model, its exact stationarity and uniqueness in the
symmetric regime $\kappa_i \equiv \kappa_0$, the adjoint identity for $\mathcal{A}^* \tilde{\Pi}$,
and the relative global-balance residual $\mathcal{B}^* = \mathcal{A}^* \tilde{\Pi} / \tilde{\Pi}$,
following Sections 2 and 3 of Cameron Gallinger and Lea Popovic, *Asymmetric autocatalytic
reactions and their stationary distribution* (`arXiv:2311.17979`).

## Main declarations

- `Papers.arxiv_2311_17979.tkAlpha`: effective Moran concentration parameters
  $\alpha_i = \delta \lambda_i / (\kappa_i \sum_j \lambda_j)$.
- `Papers.arxiv_2311_17979.tkLevelPMF`: conditional Moran stationary PMF $\tilde{\pi}_n(a)$ at
  total molecule count $n$, together with boundary evaluations at $n = 0, 1$ and neutral reduction
  to `TauCeti.Probability.dirichletMultinomialMeasure`.
- `Papers.arxiv_2311_17979.tkApproxPi`: approximate stationary distribution
  $\tilde{\Pi}(a) = \nu(n)\,\tilde{\pi}_n(a)$ with Poisson total-mass marginals and total sum $1$.
- `Papers.arxiv_2311_17979.tkAdjoint_tkApproxPi_eq_zero_of_const` and
  `Papers.arxiv_2311_17979.tkApproxPi_unique_stationary_of_const`: exact global balance and
  uniqueness of $\tilde{\Pi}$ in the symmetric case $\kappa_i \equiv \kappa_0$.
- `Papers.arxiv_2311_17979.tkAdjoint_tkApproxPi_eq` and
  `Papers.arxiv_2311_17979.tkBalanceResidual`: factored adjoint expansion and balance residual
  $\mathcal{B}^*(a)$, vanishing at constant $\kappa$ and at $a = 0$, with an asymmetric $d = 2$
  witness showing $\mathcal{B}^*(1, 0) = -2/5$.

## Source correspondence

All references correspond to `CG_paper.tex`:

- Section 2 (`\eqref{Pi}`, `\eqref{bibbonapi}`, `\eqref{alpha}`, lines 113–125) and Section 3
  (`\eqref{alphaTK}`, `\eqref{tildepi}`, lines 172–190): `tkAlpha`, `tkLevelPMF`,
  `tkLevelPMF_const_eq_dirichletMultinomial`, `tkApproxPi`, `tkApproxPi_eq`, `levelSum_tkApproxPi`,
  `hasSum_tkApproxPi`.
- Symmetric stationarity (`[KBW20]` Thm 4.2/4.3, lines 113–125 and 301):
  `tkAdjoint_tkApproxPi_eq_zero_of_const`, `tkApproxPi_unique_stationary_of_const`.
- Section 3.1 (`\eqref{adjointpi}` and $\mathcal{B}^*$, lines 209–221):
  `tkAdjoint_tkApproxPi_eq`, `tkBalanceResidual`, `tkBalanceResidual_eq`,
  `tkBalanceResidual_const_kappa`, `tkBalanceResidual_zero_state`,
  `tkBalanceResidual_two_zero`, `tkApproxPi_asymmetric_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Filter MeasureTheory Real
open scoped Nat NNReal Topology

namespace Papers.arxiv_2311_17979

section UnitVecHelpers

private lemma sum_add_unitVec {d : ℕ} (a : Fin d → ℕ) (i : Fin d) :
    ∑ k : Fin d, (a + unitVec i) k = (∑ k : Fin d, a k) + 1 := by
  simp [Pi.add_apply, Finset.sum_add_distrib]

private lemma sum_sub_unitVec_add_one {d : ℕ} {a : Fin d → ℕ} {i : Fin d} (hi : 1 ≤ a i) :
    (∑ k : Fin d, (a - unitVec i) k) + 1 = ∑ k : Fin d, a k := by
  rw [← sum_unitVec i, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hki : k = i
  · subst hki; simp only [Pi.sub_apply, unitVec_apply, ↓reduceIte]; omega
  · simp [Pi.sub_apply, hki]

private lemma sum_sub_unitVec {d : ℕ} {a : Fin d → ℕ} {i : Fin d} (hi : 1 ≤ a i) :
    ∑ k : Fin d, (a - unitVec i) k = (∑ k : Fin d, a k) - 1 := by
  have h := sum_sub_unitVec_add_one hi; omega

private lemma sum_sub_unitVec_add_unitVec {d : ℕ} {a : Fin d → ℕ} {i j : Fin d} (hj : 1 ≤ a j) :
    ∑ k : Fin d, (a - unitVec j + unitVec i) k = ∑ k : Fin d, a k := by
  rw [sum_add_unitVec, sum_sub_unitVec_add_one hj]

private lemma sub_unitVec_add_unitVec_comm {d : ℕ} (a : Fin d → ℕ) {i j : Fin d} (hij : i ≠ j) :
    a - unitVec j + unitVec i = a + unitVec i - unitVec j := by
  ext k; by_cases hki : k = i
  · subst hki; simp [Pi.add_apply, Pi.sub_apply, hij]
  · by_cases hkj : k = j <;> simp [Pi.add_apply, Pi.sub_apply, hki, hkj, Ne.symm hij]

private lemma sum_add_unitVec_sub_unitVec {d : ℕ} {a : Fin d → ℕ} {i j : Fin d} (hij : i ≠ j)
    (hi : 1 ≤ a i) : ∑ k : Fin d, (a + unitVec j - unitVec i) k = ∑ k : Fin d, a k := by
  rw [← sub_unitVec_add_unitVec_comm a hij.symm, sum_sub_unitVec_add_unitVec hi]

private lemma add_unitVec_sub_unitVec {d : ℕ} (a : Fin d → ℕ) (i : Fin d) :
    (a + unitVec i) - unitVec i = a := by
  ext k; simp [Pi.add_apply, Pi.sub_apply]

private lemma sub_unitVec_add_unitVec {d : ℕ} {a : Fin d → ℕ} {i : Fin d} (hi : 1 ≤ a i) :
    (a - unitVec i) + unitVec i = a := by
  ext k; by_cases hki : k = i
  · subst hki; simp only [Pi.add_apply, Pi.sub_apply, unitVec_apply, ↓reduceIte]; omega
  · simp [Pi.add_apply, Pi.sub_apply, hki]

private lemma add_unitVec_sub_unitVec_cancel {d : ℕ} {a : Fin d → ℕ} {i j : Fin d}
    (hij : i ≠ j) (hi : 1 ≤ a i) : (a + unitVec j - unitVec i) + unitVec i - unitVec j = a := by
  rw [← sub_unitVec_add_unitVec_comm a hij.symm, add_right_comm, sub_unitVec_add_unitVec hi,
    add_unitVec_sub_unitVec]

private lemma tkRate_incoming_add {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    (a : Fin d → ℕ) (i : Fin d) :
    tkRate κ lam δ (a + unitVec i) a = δ * ((a i + 1 : ℕ) : ℝ) := by
  nth_rw 2 [← add_unitVec_sub_unitVec a i]
  rw [tkRate_sub_unitVec]; simp [Pi.add_apply]

private lemma tkRate_incoming_sub {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    {a : Fin d → ℕ} {i : Fin d} (hi : 1 ≤ a i) :
    tkRate κ lam δ (a - unitVec i) a = lam i := by
  nth_rw 2 [← sub_unitVec_add_unitVec hi]
  exact tkRate_add_unitVec κ lam δ (a - unitVec i) i

private lemma tkRate_incoming_swap {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    {a : Fin d → ℕ} {i j : Fin d} (hij : i ≠ j) (hi : 1 ≤ a i) :
    tkRate κ lam δ (a + unitVec j - unitVec i) a =
      κ i * ((a i - 1 : ℕ) : ℝ) * ((a j + 1 : ℕ) : ℝ) := by
  have hj : 1 ≤ (a + unitVec j - unitVec i) j := by
    simp only [Pi.sub_apply, Pi.add_apply, unitVec_apply, ↓reduceIte, Ne.symm hij, Nat.sub_zero]
    omega
  have hcancel : (a + unitVec j - unitVec i) - unitVec j + unitVec i = a := by
    rw [← sub_unitVec_add_unitVec_comm a hij.symm, add_unitVec_sub_unitVec,
      sub_unitVec_add_unitVec hi]
  nth_rw 2 [← hcancel]
  rw [tkRate_swap_unitVec κ lam δ hij hj]
  simp [Pi.sub_apply, Pi.add_apply, hij, Ne.symm hij]

private lemma tkRate_outgoing_swap {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ)
    {a : Fin d → ℕ} {i j : Fin d} (hij : i ≠ j) (hi : 1 ≤ a i) :
    tkRate κ lam δ a (a + unitVec j - unitVec i) = κ j * (a j : ℝ) * (a i : ℝ) := by
  rw [← sub_unitVec_add_unitVec_comm a hij.symm]
  exact tkRate_swap_unitVec κ lam δ hij.symm hi

end UnitVecHelpers

section ApproximateParametersAndDistributions

/-- Effective Moran concentration parameters
$\alpha_i = \delta \lambda_i / (\kappa_i \sum_j \lambda_j)$ for the open Togashi–Kaneko model. -/
noncomputable def tkAlpha {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) (i : Fin d) : ℝ :=
  δ * lam i / (κ i * ∑ j, lam j)

/-- Definitional expansion of `tkAlpha`. -/
lemma tkAlpha_def {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) :
    tkAlpha κ lam δ = fun i ↦ δ * lam i / (κ i * ∑ j, lam j) := rfl

/-- Pointwise evaluation of `tkAlpha`. -/
@[simp, grind =]
lemma tkAlpha_apply {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) (i : Fin d) :
    tkAlpha κ lam δ i = δ * lam i / (κ i * ∑ j, lam j) := rfl

/-- Strict positivity of `tkAlpha` under positive rate constants $\delta, \kappa_i, \lambda_i > 0$.
-/
lemma tkAlpha_pos {d : ℕ} {κ lam : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) (i : Fin d) :
    0 < tkAlpha κ lam δ i := by
  have hsum : 0 < ∑ j, lam j := Finset.sum_pos (fun j _ ↦ hlam j) ⟨i, Finset.mem_univ i⟩
  exact div_pos (mul_pos hδ (hlam i)) (mul_pos (hκ i) hsum)

/-- Weighted sum identity $\sum_j \kappa_j \alpha_j = \delta$ whenever $\kappa_j \neq 0$ and
$\sum_j \lambda_j \neq 0$. -/
lemma sum_mul_tkAlpha {d : ℕ} {κ lam : Fin d → ℝ} (hκ : ∀ i, κ i ≠ 0)
    (hlam : ∑ j, lam j ≠ 0) (δ : ℝ) :
    ∑ j, κ j * tkAlpha κ lam δ j = δ := by
  have hterm : ∀ j, κ j * tkAlpha κ lam δ j = δ * (lam j / ∑ k, lam k) := fun j ↦ by
    rw [tkAlpha_apply]; field_simp [hκ j, hlam]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_div, div_self hlam, mul_one]

/-- When all autocatalytic rates coincide ($\kappa_i \equiv \kappa_0$) and
$\sum_j \lambda_j \neq 0$, the effective concentrations sum to $\delta / \kappa_0$. -/
lemma tkAlpha_const {d : ℕ} {κ lam : Fin d → ℝ} {κ₀ : ℝ} (hκ : ∀ i, κ i = κ₀)
    (hlam : ∑ j, lam j ≠ 0) (δ : ℝ) :
    ∑ j, tkAlpha κ lam δ j = δ / κ₀ := by
  have hterm : ∀ j, tkAlpha κ lam δ j = (δ / κ₀) * (lam j / ∑ k, lam k) := fun j ↦ by
    rw [tkAlpha_apply, hκ j]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_div, div_self hlam, mul_one]

/-- Conditional Moran stationary PMF $\tilde{\pi}_n(a)$ at level $n$ with effective concentration
parameters `tkAlpha κ lam δ`. -/
noncomputable def tkLevelPMF {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) (n : ℕ)
    (a : Fin d → ℕ) : ℝ :=
  moranStationaryPMF (tkAlpha κ lam δ) κ n a

/-- Definitional expansion of `tkLevelPMF`. -/
lemma tkLevelPMF_def {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) (n : ℕ) (a : Fin d → ℕ) :
    tkLevelPMF κ lam δ n a = moranStationaryPMF (tkAlpha κ lam δ) κ n a := rfl

/-- Evaluation of `tkLevelPMF` on states in the level $E_n$. -/
lemma tkLevelPMF_of_sum_eq {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) {n : ℕ} {a : Fin d → ℕ}
    (ha : ∑ i, a i = n) :
    tkLevelPMF κ lam δ n a =
      moranWeight (tkAlpha κ lam δ) κ a / partitionMoran (tkAlpha κ lam δ) κ n :=
  moranStationaryPMF_of_sum_eq (tkAlpha κ lam δ) κ ha

/-- Vanishing of `tkLevelPMF` outside the level $E_n$. -/
lemma tkLevelPMF_of_sum_ne {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) {n : ℕ} {a : Fin d → ℕ}
    (ha : ∑ i, a i ≠ n) : tkLevelPMF κ lam δ n a = 0 :=
  moranStationaryPMF_of_sum_ne (tkAlpha κ lam δ) κ ha

/-- Nonnegativity of `tkLevelPMF` under positive reaction rate parameters. -/
lemma tkLevelPMF_nonneg {d : ℕ} {κ lam : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) (n : ℕ) (a : Fin d → ℕ) :
    0 ≤ tkLevelPMF κ lam δ n a :=
  moranStationaryPMF_nonneg (fun i ↦ tkAlpha_pos hδ hκ hlam i) (fun i ↦ (hκ i).le) n a

/-- Strict positivity of `tkLevelPMF` on the level $E_n$ under positive reaction rate parameters.
-/
lemma tkLevelPMF_pos {d : ℕ} (hd : 0 < d) {κ lam : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) {n : ℕ} {a : Fin d → ℕ}
    (ha : ∑ i, a i = n) : 0 < tkLevelPMF κ lam δ n a :=
  moranStationaryPMF_pos hd (fun i ↦ tkAlpha_pos hδ hκ hlam i) hκ ha

/-- Normalization of `tkLevelPMF` over `Finset.piAntidiag Finset.univ n`. -/
theorem sum_piAntidiag_tkLevelPMF {d : ℕ} (hd : 0 < d) {κ lam : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) (n : ℕ) :
    ∑ a ∈ Finset.piAntidiag Finset.univ n, tkLevelPMF κ lam δ n a = 1 :=
  sum_piAntidiag_moranStationaryPMF hd (fun i ↦ tkAlpha_pos hδ hκ hlam i) hκ n

/-- At total count $0$, `tkLevelPMF` concentrates unit mass at the zero vector. -/
theorem tkLevelPMF_zero {d : ℕ} (hd : 0 < d) {κ lam : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) : tkLevelPMF κ lam δ 0 0 = 1 := by
  have hsum := sum_piAntidiag_tkLevelPMF hd hδ hκ hlam 0
  rwa [Finset.piAntidiag_zero, Finset.sum_singleton] at hsum

private lemma piAntidiag_one_eq_image_unitVec (d : ℕ) :
    Finset.piAntidiag (Finset.univ : Finset (Fin d)) 1 = Finset.univ.image unitVec := by
  ext a; simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
    Finset.mem_image, true_and]
  constructor
  · intro ha
    have hex : ∃ i : Fin d, 1 ≤ a i := by
      by_contra hnone; push Not at hnone
      have ha0 : ∀ i : Fin d, a i = 0 := fun i ↦ Nat.lt_one_iff.mp (hnone i)
      have hz : ∑ i : Fin d, a i = 0 := Finset.sum_eq_zero fun i _ ↦ ha0 i
      rw [ha] at hz; omega
    rcases hex with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hle : a i ≤ ∑ j, a j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [ha] at hle
    have hai : a i = 1 := by omega
    have hrest : ∑ j ∈ Finset.univ.erase i, a j = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)
      rw [ha, hai] at hsplit; omega
    ext k; by_cases hki : k = i
    · subst hki; simp [hai]
    · have hzero := (Finset.sum_eq_zero_iff.mp hrest) k (Finset.mem_erase.mpr ⟨hki, mem_univ k⟩)
      simp [hzero, hki]
  · rintro ⟨i, rfl⟩; exact sum_unitVec i

private lemma moranWeight_unitVec {d : ℕ} {α κ : Fin d → ℝ} (hα : ∀ i, 0 < α i) (i : Fin d) :
    moranWeight α κ (unitVec i) = κ i * (α i / ∑ j, α j) := by
  rw [moranWeight_def]
  have hsum_uv : ∑ k, (unitVec i k : ℝ) = 1 := by exact_mod_cast sum_unitVec i
  have hmult : (Nat.multinomial Finset.univ (unitVec i) : ℝ) = 1 := by
    have hm := Nat.multinomial_spec Finset.univ (unitVec i)
    have hprod : ∏ k, (unitVec i k)! = 1 := Finset.prod_eq_one fun k _ ↦ by
      by_cases hki : k = i <;> simp [hki]
    rw [sum_unitVec, hprod, Nat.factorial_one, one_mul] at hm
    exact_mod_cast hm
  have hκprod : ∏ k, κ k ^ unitVec i k = κ i := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have heq : ∏ k ∈ Finset.univ.erase i, κ k ^ unitVec i k = 1 :=
      Finset.prod_eq_one fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
    rw [unitVec_self, pow_one, heq, mul_one]
  have hΓprod : ∏ k, Real.Gamma (α k + unitVec i k) / Real.Gamma (α k) = α i := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have heq : ∏ k ∈ Finset.univ.erase i, Real.Gamma (α k + unitVec i k) / Real.Gamma (α k) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        simp [(Finset.mem_erase.mp hk).1, div_self (Real.Gamma_pos_of_pos (hα k)).ne']
    rw [unitVec_self, Nat.cast_one, Real.Gamma_add_one (hα i).ne',
      mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos (hα i)).ne', heq, mul_one]
  have hA : 0 < ∑ j, α j := Finset.sum_pos (fun j _ ↦ hα j) ⟨i, Finset.mem_univ i⟩
  rw [hsum_uv, hmult, hκprod, hΓprod, Real.Gamma_add_one hA.ne']
  field_simp [hA.ne', (Real.Gamma_pos_of_pos hA).ne']

/-- At total count $1$, `tkLevelPMF` assigns mass $\lambda_i / \sum_j \lambda_j$ to `unitVec i`
for all positive rate constants, independently of $\kappa$ and $\delta$. -/
theorem tkLevelPMF_one_unitVec {d : ℕ} {κ lam : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) (i : Fin d) :
    tkLevelPMF κ lam δ 1 (unitVec i) = lam i / ∑ j, lam j := by
  have hd : 0 < d := Fin.pos i
  have hα : ∀ k, 0 < tkAlpha κ lam δ k := fun k ↦ tkAlpha_pos hδ hκ hlam k
  have hL : 0 < ∑ j, lam j := Finset.sum_pos (fun j _ ↦ hlam j) ⟨i, Finset.mem_univ i⟩
  have hA : 0 < ∑ j, tkAlpha κ lam δ j := Finset.sum_pos (fun j _ ↦ hα j) ⟨i, Finset.mem_univ i⟩
  rw [tkLevelPMF_of_sum_eq κ lam δ (sum_unitVec i), ← sum_piAntidiag_moranWeight hd hα κ 1,
    piAntidiag_one_eq_image_unitVec, Finset.sum_image (fun _ _ _ _ h ↦ unitVec_injective h)]
  have hw : ∀ k, moranWeight (tkAlpha κ lam δ) κ (unitVec k) =
      (δ / (∑ j, tkAlpha κ lam δ j)) * (lam k / ∑ j, lam j) := fun k ↦ by
    rw [moranWeight_unitVec hα k, tkAlpha_apply]
    field_simp [(hκ k).ne', hL.ne', hA.ne']
  rw [hw i, Finset.sum_congr rfl fun k _ ↦ hw k, ← Finset.mul_sum, ← Finset.sum_div,
    div_self hL.ne', mul_one]
  field_simp [hδ.ne', hA.ne']

/-- In the neutral case $\kappa_i \equiv \kappa_0 > 0$, `tkLevelPMF` coincides with the
Dirichlet-multinomial distribution with parameters $(n, \alpha)$. -/
theorem tkLevelPMF_const_eq_dirichletMultinomial {d : ℕ} (hd : 0 < d) {κ lam : Fin d → ℝ}
    {δ κ₀ : ℝ} (hδ : 0 < δ) (hκ₀ : 0 < κ₀) (hκ : ∀ i, κ i = κ₀) (hlam : ∀ i, 0 < lam i)
    (n : ℕ) (a : Fin d → ℕ) :
    tkLevelPMF κ lam δ n a =
      (@TauCeti.Probability.dirichletMultinomialMeasure (Fin d) _ ⟨⟨0, hd⟩⟩ n
        (tkAlpha κ lam δ)).real {a} := by
  have hκpos : ∀ i, 0 < κ i := fun i ↦ by rw [hκ i]; exact hκ₀
  have hα : ∀ i, 0 < tkAlpha κ lam δ i := fun i ↦ tkAlpha_pos hδ hκpos hlam i
  have hκfun : κ = fun _ ↦ κ₀ := funext hκ
  rw [tkLevelPMF_def]
  conv_lhs => arg 2; rw [hκfun]
  exact moranStationaryPMF_const hd hα hκ₀ n a

/-- The approximate stationary distribution $\tilde{\Pi}(a) = \nu(\sum_i a_i)\,\tilde{\pi}_n(a)$
for the open Togashi–Kaneko autocatalytic reaction system. -/
noncomputable def tkApproxPi {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) (a : Fin d → ℕ) : ℝ :=
  tkPoissonLevel lam δ (∑ i, a i) * tkLevelPMF κ lam δ (∑ i, a i) a

/-- Definitional expansion of `tkApproxPi`. -/
lemma tkApproxPi_def {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) (a : Fin d → ℕ) :
    tkApproxPi κ lam δ a =
      tkPoissonLevel lam δ (∑ i, a i) * tkLevelPMF κ lam δ (∑ i, a i) a := rfl

/-- Explicit product-form evaluation of `tkApproxPi` in terms of `tkPoissonLevel`,
`partitionMoran`, multinomial coefficients, and Gamma ratios. -/
theorem tkApproxPi_eq {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) (a : Fin d → ℕ) :
    tkApproxPi κ lam δ a =
      tkPoissonLevel lam δ (∑ i, a i) *
        ((1 / partitionMoran (tkAlpha κ lam δ) κ (∑ i, a i)) *
          ((∏ i, κ i ^ a i) * (Nat.multinomial Finset.univ a : ℝ) *
            (Real.Gamma (∑ i, tkAlpha κ lam δ i) /
                Real.Gamma (∑ i, tkAlpha κ lam δ i + (∑ i, a i : ℕ)) *
              ∏ i, Real.Gamma (tkAlpha κ lam δ i + a i) /
                Real.Gamma (tkAlpha κ lam δ i)))) := by
  rw [tkApproxPi_def, tkLevelPMF_of_sum_eq κ lam δ rfl, moranWeight_def]
  have hsum : ∑ i, (a i : ℝ) = ((∑ i, a i : ℕ) : ℝ) := by rw [Nat.cast_sum]
  rw [hsum]; ring

/-- Nonnegativity of `tkApproxPi` under positive rate constants. -/
lemma tkApproxPi_nonneg {d : ℕ} {κ lam : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) (a : Fin d → ℕ) :
    0 ≤ tkApproxPi κ lam δ a :=
  mul_nonneg (tkPoissonLevel_nonneg lam δ _) (tkLevelPMF_nonneg hδ hκ hlam _ a)

/-- Strict positivity of `tkApproxPi` everywhere on $\mathbb{N}^d$ for $d > 0$ and positive rate
constants. -/
lemma tkApproxPi_pos {d : ℕ} (hd : 0 < d) {κ lam : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) (a : Fin d → ℕ) :
    0 < tkApproxPi κ lam δ a := by
  have hρ : 0 < (∑ i, lam i) / δ :=
    div_pos (Finset.sum_pos (fun i _ ↦ hlam i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩) hδ
  exact mul_pos (ProbabilityTheory.mmInfPoissonPMF_pos hρ _)
    (tkLevelPMF_pos hd hδ hκ hlam rfl)

/-- The shell marginals of `tkApproxPi` equal the stationary Poisson level weights
`tkPoissonLevel`. -/
theorem levelSum_tkApproxPi {d : ℕ} (hd : 0 < d) {κ lam : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) (n : ℕ) :
    levelSum n (tkApproxPi κ lam δ) = tkPoissonLevel lam δ n := by
  rw [levelSum_def]
  have hterm : ∀ a ∈ Finset.piAntidiag Finset.univ n,
      tkApproxPi κ lam δ a = tkPoissonLevel lam δ n * tkLevelPMF κ lam δ n a := fun a ha ↦ by
    rw [Finset.mem_piAntidiag] at ha
    rw [tkApproxPi_def, ha.1]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_piAntidiag_tkLevelPMF hd hδ hκ hlam n, mul_one]

/-- Total probability mass normalization: `tkApproxPi` sums to $1$ over $\mathbb{N}^d$. -/
theorem hasSum_tkApproxPi {d : ℕ} (hd : 0 < d) {κ lam : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) :
    HasSum (tkApproxPi κ lam δ) 1 := by
  have hnn : ∀ a, 0 ≤ tkApproxPi κ lam δ a := tkApproxPi_nonneg hδ hκ hlam
  have hpois := hasSum_tkPoissonLevel (fun i ↦ (hlam i).le) hδ.le
  have hsummable : Summable (tkApproxPi κ lam δ) := by
    refine summable_of_sum_le hnn (c := 1) fun s ↦ ?_
    let N : ℕ := s.sup fun a ↦ ∑ i, a i
    have hs_sub : s ⊆ tkBall d N := fun a ha ↦
      mem_tkBall.mpr (Finset.le_sup (f := fun b : Fin d → ℕ ↦ ∑ i, b i) ha)
    calc ∑ a ∈ s, tkApproxPi κ lam δ a
      _ ≤ ∑ a ∈ tkBall d N, tkApproxPi κ lam δ a := Finset.sum_le_sum_of_subset_of_nonneg hs_sub
          fun a _ _ ↦ hnn a
      _ = ∑ n ∈ Finset.range (N + 1), levelSum n (tkApproxPi κ lam δ) :=
          (sum_range_succ_levelSum (tkApproxPi κ lam δ) N).symm
      _ = ∑ n ∈ Finset.range (N + 1), tkPoissonLevel lam δ n :=
          Finset.sum_congr rfl fun n _ ↦ levelSum_tkApproxPi hd hδ hκ hlam n
      _ ≤ 1 := hpois.summable.sum_le_tsum (Finset.range (N + 1))
          (fun n _ ↦ tkPoissonLevel_nonneg lam δ n) |>.trans_eq hpois.tsum_eq
  have hs_lvl : HasSum (fun n ↦ levelSum n (tkApproxPi κ lam δ)) (∑' a, tkApproxPi κ lam δ a) :=
    hasSum_levelSum hsummable.hasSum
  have hs_pois : HasSum (fun n ↦ levelSum n (tkApproxPi κ lam δ)) 1 :=
    hpois.congr_fun fun n ↦ levelSum_tkApproxPi hd hδ hκ hlam n
  have hsum1 : HasSum (tkApproxPi κ lam δ) (∑' a, tkApproxPi κ lam δ a) := hsummable.hasSum
  rwa [hs_lvl.unique hs_pois] at hsum1

end ApproximateParametersAndDistributions

section SymmetricStationarity

private lemma multinomial_add_unitVec {d : ℕ} (a : Fin d → ℕ) (i : Fin d) :
    ((a i + 1 : ℕ) : ℝ) * (Nat.multinomial Finset.univ (a + unitVec i) : ℝ) =
      ((∑ k, a k + 1 : ℕ) : ℝ) * (Nat.multinomial Finset.univ a : ℝ) := by
  have hm1 := congrArg (Nat.cast : ℕ → ℝ) (Nat.multinomial_spec Finset.univ (a + unitVec i))
  have hm0 := congrArg (Nat.cast : ℕ → ℝ) (Nat.multinomial_spec Finset.univ a)
  rw [sum_add_unitVec, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul] at hm1
  rw [Nat.cast_mul] at hm0
  have hprod : (∏ k : Fin d, ((a + unitVec i) k)! : ℝ) =
      ((a i + 1 : ℕ) : ℝ) * (∏ k : Fin d, (a k)! : ℝ) := by
    have heq1 : (∏ k : Fin d, ((a + unitVec i) k)! : ℝ) =
        ((a i + 1)! : ℝ) * ∏ k ∈ Finset.univ.erase i, ((a k)! : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ (((a + unitVec i) k)! : ℝ))
        (Finset.mem_univ i)]
      simp only [Pi.add_apply, unitVec_self]
      congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp [(Finset.mem_erase.mp hk).1]
    have heq0 : (∏ k : Fin d, (a k)! : ℝ) =
        ((a i)! : ℝ) * ∏ k ∈ Finset.univ.erase i, ((a k)! : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ((a k)! : ℝ)) (Finset.mem_univ i)]
    rw [heq1, heq0, Nat.factorial_succ, Nat.cast_mul]; ring
  have hprod_ne : (∏ k : Fin d, (a k)! : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Nat.cast_prod] at hm1 hm0
  rw [hprod] at hm1
  have hlin : ((a i + 1 : ℕ) : ℝ) * (Nat.multinomial Finset.univ (a + unitVec i) : ℝ) *
        (∏ k : Fin d, (a k)! : ℝ) =
      ((∑ k, a k + 1 : ℕ) : ℝ) * (Nat.multinomial Finset.univ a : ℝ) *
        (∏ k : Fin d, (a k)! : ℝ) := by
    calc ((a i + 1 : ℕ) : ℝ) * (Nat.multinomial Finset.univ (a + unitVec i) : ℝ) *
          (∏ k : Fin d, (a k)! : ℝ)
      _ = (Nat.multinomial Finset.univ (a + unitVec i) : ℝ) *
            (((a i + 1 : ℕ) : ℝ) * (∏ k : Fin d, (a k)! : ℝ)) := by ring
      _ = ((∑ k, a k + 1 : ℕ) : ℝ) * ((∑ k, a k)! : ℝ) := by linarith
      _ = ((∑ k, a k + 1 : ℕ) : ℝ) *
            ((Nat.multinomial Finset.univ a : ℝ) * (∏ k : Fin d, (a k)! : ℝ)) := by
          linear_combination ((∑ k, a k + 1 : ℕ) : ℝ) * hm0.symm
      _ = ((∑ k, a k + 1 : ℕ) : ℝ) * (Nat.multinomial Finset.univ a : ℝ) *
            (∏ k : Fin d, (a k)! : ℝ) := by ring
  exact mul_right_cancel₀ hprod_ne hlin

private lemma moranWeight_add_unitVec {d : ℕ} {α : Fin d → ℝ} (hα : ∀ i, 0 < α i)
    (κ : Fin d → ℝ) (a : Fin d → ℕ) (i : Fin d) :
    ((a i + 1 : ℕ) : ℝ) * (∑ j, α j + (∑ k, a k : ℝ)) * moranWeight α κ (a + unitVec i) =
      κ i * ((∑ k, a k + 1 : ℕ) : ℝ) * (α i + (a i : ℝ)) * moranWeight α κ a := by
  have hA : 0 < ∑ j, α j := Finset.sum_pos (fun j _ ↦ hα j) ⟨i, Finset.mem_univ i⟩
  have hAn : 0 < ∑ j, α j + (∑ k, a k : ℝ) :=
    add_pos_of_pos_of_nonneg hA (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hαi : 0 < α i + (a i : ℝ) := add_pos_of_pos_of_nonneg (hα i) (Nat.cast_nonneg _)
  rw [moranWeight_def, moranWeight_def]
  have hsum_add : ∑ k, ((a + unitVec i) k : ℝ) = (∑ k, a k : ℝ) + 1 := by
    rw [← Nat.cast_sum, sum_add_unitVec, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  have hκprod : ∏ k, κ k ^ (a + unitVec i) k = κ i * ∏ k, κ k ^ a k := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ κ k ^ (a + unitVec i) k) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ κ k ^ a k) (Finset.mem_univ i)]
    simp only [Pi.add_apply, unitVec_self, pow_succ']
    have heq : ∏ k ∈ Finset.univ.erase i, κ k ^ (a k + unitVec i k) =
        ∏ k ∈ Finset.univ.erase i, κ k ^ a k :=
      Finset.prod_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
    rw [heq]; ring
  have hΓprod : (∏ k, Real.Gamma (α k + (a + unitVec i) k) / Real.Gamma (α k)) =
      (α i + (a i : ℝ)) * ∏ k, Real.Gamma (α k + a k) / Real.Gamma (α k) := by
    rw [← Finset.mul_prod_erase Finset.univ
        (fun k ↦ Real.Gamma (α k + (a + unitVec i) k) / Real.Gamma (α k)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ
        (fun k ↦ Real.Gamma (α k + a k) / Real.Gamma (α k)) (Finset.mem_univ i)]
    have heq : ∏ k ∈ Finset.univ.erase i,
          Real.Gamma (α k + (a + unitVec i) k) / Real.Gamma (α k) =
        ∏ k ∈ Finset.univ.erase i, Real.Gamma (α k + a k) / Real.Gamma (α k) :=
      Finset.prod_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
    rw [heq, Pi.add_apply, unitVec_self, Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one hαi.ne']
    ring
  rw [hsum_add, ← add_assoc, Real.Gamma_add_one hAn.ne', hκprod, hΓprod]
  have hm := multinomial_add_unitVec a i
  have hdiv : Real.Gamma (∑ j, α j) /
      ((∑ j, α j + ∑ k, (a k : ℝ)) * Real.Gamma (∑ j, α j + ∑ k, (a k : ℝ))) =
      (Real.Gamma (∑ j, α j) / Real.Gamma (∑ j, α j + ∑ k, (a k : ℝ))) /
        (∑ j, α j + ∑ k, (a k : ℝ)) := by
    rw [div_div, mul_comm (Real.Gamma _)]
  rw [hdiv]
  calc ((a i + 1 : ℕ) : ℝ) * (∑ j, α j + ∑ k, (a k : ℝ)) *
        ((κ i * ∏ k, κ k ^ a k) * (Nat.multinomial Finset.univ (a + unitVec i) : ℝ) *
          ((Real.Gamma (∑ j, α j) / Real.Gamma (∑ j, α j + ∑ k, (a k : ℝ))) /
              (∑ j, α j + ∑ k, (a k : ℝ)) *
            ((α i + (a i : ℝ)) * ∏ k, Real.Gamma (α k + a k) / Real.Gamma (α k))))
    _ = ((a i + 1 : ℕ) : ℝ) * (Nat.multinomial Finset.univ (a + unitVec i) : ℝ) *
          ((∑ j, α j + ∑ k, (a k : ℝ)) / (∑ j, α j + ∑ k, (a k : ℝ))) *
          (κ i * (α i + (a i : ℝ)) * (∏ k, κ k ^ a k) *
            (Real.Gamma (∑ j, α j) / Real.Gamma (∑ j, α j + ∑ k, (a k : ℝ)) *
              ∏ k, Real.Gamma (α k + a k) / Real.Gamma (α k))) := by ring
    _ = ((∑ k, a k + 1 : ℕ) : ℝ) * (Nat.multinomial Finset.univ a : ℝ) * 1 *
          (κ i * (α i + (a i : ℝ)) * (∏ k, κ k ^ a k) *
            (Real.Gamma (∑ j, α j) / Real.Gamma (∑ j, α j + ∑ k, (a k : ℝ)) *
              ∏ k, Real.Gamma (α k + a k) / Real.Gamma (α k))) := by
        rw [hm, div_self hAn.ne']
    _ = κ i * ((∑ k, a k + 1 : ℕ) : ℝ) * (α i + (a i : ℝ)) *
          ((∏ k, κ k ^ a k) * (Nat.multinomial Finset.univ a : ℝ) *
            (Real.Gamma (∑ j, α j) / Real.Gamma (∑ j, α j + ∑ k, (a k : ℝ)) *
              ∏ k, Real.Gamma (α k + a k) / Real.Gamma (α k))) := by ring

private lemma tkApproxPi_add_unitVec_const {d : ℕ} {κ lam : Fin d → ℝ} {δ κ₀ : ℝ}
    (hδ : 0 < δ) (hκ₀ : 0 < κ₀) (hκ : ∀ i, κ i = κ₀) (hlam : ∀ i, 0 < lam i)
    (a : Fin d → ℕ) (i : Fin d) :
    δ * ((a i + 1 : ℕ) : ℝ) * tkApproxPi κ lam δ (a + unitVec i) =
      ((∑ j, lam j) * (tkAlpha κ lam δ i + (a i : ℝ)) /
        (δ / κ₀ + (∑ k, a k : ℝ))) * tkApproxPi κ lam δ a := by
  have hd : 0 < d := Fin.pos i
  have hκpos : ∀ k, 0 < κ k := fun k ↦ by rw [hκ k]; exact hκ₀
  have hα : ∀ k, 0 < tkAlpha κ lam δ k := fun k ↦ tkAlpha_pos hδ hκpos hlam k
  have hL : ∑ j, lam j ≠ 0 :=
    (Finset.sum_pos (fun j _ ↦ hlam j) ⟨i, Finset.mem_univ i⟩).ne'
  have hA : ∑ j, tkAlpha κ lam δ j = δ / κ₀ := tkAlpha_const hκ hL δ
  have hAn : δ / κ₀ + (∑ k, a k : ℝ) ≠ 0 := (by positivity : 0 < δ / κ₀ + (∑ k, a k : ℝ)).ne'
  have hn1 : ((∑ k, a k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hkfun : κ = fun _ ↦ κ₀ := funext hκ
  have hpart_n : partitionMoran (tkAlpha κ lam δ) κ (∑ k, a k) = κ₀ ^ ∑ k, a k := by
    conv_lhs => arg 2; rw [hkfun]
    exact partitionMoran_const hd hα κ₀ _
  have hpart_n1 : partitionMoran (tkAlpha κ lam δ) κ (∑ k, a k + 1) =
      κ₀ ^ (∑ k, a k + 1) := by
    conv_lhs => arg 2; rw [hkfun]
    exact partitionMoran_const hd hα κ₀ _
  have hpois : ((∑ k, a k + 1 : ℕ) : ℝ) * tkPoissonLevel lam δ (∑ k, a k + 1) =
      ((∑ j, lam j) / δ) * tkPoissonLevel lam δ (∑ k, a k) := by
    rw [tkPoissonLevel_def, tkPoissonLevel_def]
    exact ProbabilityTheory.mmInfPoissonPMF_succ_mul
      (div_nonneg (Finset.sum_nonneg fun j _ ↦ (hlam j).le) hδ.le) _
  have hmw := moranWeight_add_unitVec hα κ a i
  rw [hA, hκ i] at hmw
  rw [tkApproxPi_def, sum_add_unitVec, tkLevelPMF_of_sum_eq κ lam δ (sum_add_unitVec a i),
    hpart_n1, tkApproxPi_def, tkLevelPMF_of_sum_eq κ lam δ rfl, hpart_n, pow_succ]
  have hm_eq : moranWeight (tkAlpha κ lam δ) κ (a + unitVec i) =
      κ₀ * ((∑ k, a k + 1 : ℕ) : ℝ) * (tkAlpha κ lam δ i + (a i : ℝ)) *
        moranWeight (tkAlpha κ lam δ) κ a /
        (((a i + 1 : ℕ) : ℝ) * (δ / κ₀ + (∑ k, a k : ℝ))) :=
    eq_div_of_mul_eq (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) hAn)
      (by linear_combination hmw)
  have hpois_eq : tkPoissonLevel lam δ (∑ k, a k + 1) =
      ((∑ j, lam j) / δ) * tkPoissonLevel lam δ (∑ k, a k) / ((∑ k, a k + 1 : ℕ) : ℝ) :=
    eq_div_of_mul_eq hn1 (by linear_combination hpois)
  rw [hm_eq, hpois_eq]
  have hai_ne : ((a i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  field_simp [hδ.ne', hκ₀.ne', hn1, hai_ne, hAn]

private lemma tkApproxPi_sub_unitVec_const {d : ℕ} {κ lam : Fin d → ℝ} {δ κ₀ : ℝ}
    (hδ : 0 < δ) (hκ₀ : 0 < κ₀) (hκ : ∀ i, κ i = κ₀) (hlam : ∀ i, 0 < lam i)
    {a : Fin d → ℕ} {i : Fin d} (hi : 1 ≤ a i) :
    lam i * tkApproxPi κ lam δ (a - unitVec i) =
      (κ₀ * (a i : ℝ) * tkAlpha κ lam δ i * (δ / κ₀ + (∑ k, a k : ℝ) - 1) /
        (tkAlpha κ lam δ i + (a i : ℝ) - 1)) * tkApproxPi κ lam δ a := by
  have hκpos : ∀ k, 0 < κ k := fun k ↦ by rw [hκ k]; exact hκ₀
  have hα : ∀ k, 0 < tkAlpha κ lam δ k := fun k ↦ tkAlpha_pos hδ hκpos hlam k
  have hL : 0 < ∑ j, lam j := Finset.sum_pos (fun j _ ↦ hlam j) ⟨i, Finset.mem_univ i⟩
  let b := a - unitVec i
  have hbi : b i + 1 = a i := by simp only [b, Pi.sub_apply, unitVec_self]; omega
  have hsum_b : ∑ k, b k + 1 = ∑ k, a k := sum_sub_unitVec_add_one hi
  have hsub := tkApproxPi_add_unitVec_const hδ hκ₀ hκ hlam b i
  rw [sub_unitVec_add_unitVec hi, hbi] at hsub
  have hdenom : 0 < tkAlpha κ lam δ i + (a i : ℝ) - 1 := by
    have hai1 : (1 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast hi
    linarith [hα i]
  have hsum_cast : (∑ k, b k : ℝ) = (∑ k, a k : ℝ) - 1 := by
    have hcast : ((∑ k, b k : ℕ) : ℝ) + 1 = ((∑ k, a k : ℕ) : ℝ) := by exact_mod_cast hsum_b
    rw [Nat.cast_sum, Nat.cast_sum] at hcast; linarith
  have hbi_cast : (b i : ℝ) = (a i : ℝ) - 1 := by
    have hcast : ((b i : ℕ) : ℝ) + 1 = ((a i : ℕ) : ℝ) := by exact_mod_cast hbi
    linarith
  rw [hsum_cast, hbi_cast] at hsub
  have hAn_pos : 0 < δ / κ₀ + (∑ k, a k : ℝ) - 1 := by
    have hn1 : (1 : ℝ) ≤ (∑ k, a k : ℝ) := by
      have hle : a i ≤ ∑ k, a k :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hn1_nat : 1 ≤ ∑ k, a k := le_trans hi hle
      exact_mod_cast hn1_nat
    linarith [div_pos hδ hκ₀]
  have h_inv : tkApproxPi κ lam δ b =
      (δ * (a i : ℝ) * (δ / κ₀ + (∑ k, a k : ℝ) - 1) /
        ((∑ j, lam j) * (tkAlpha κ lam δ i + (a i : ℝ) - 1))) * tkApproxPi κ lam δ a := by
    rw [← add_sub_assoc, ← add_sub_assoc] at hsub
    have hfac_ne : (∑ j, lam j) * (tkAlpha κ lam δ i + (a i : ℝ) - 1) /
        (δ / κ₀ + (∑ k, a k : ℝ) - 1) ≠ 0 :=
      div_ne_zero (mul_ne_zero hL.ne' hdenom.ne') hAn_pos.ne'
    have heq : tkApproxPi κ lam δ b =
        (δ * (a i : ℝ) * tkApproxPi κ lam δ a) /
          ((∑ j, lam j) * (tkAlpha κ lam δ i + (a i : ℝ) - 1) /
            (δ / κ₀ + (∑ k, a k : ℝ) - 1)) :=
      eq_div_of_mul_eq hfac_ne (by linear_combination hsub.symm)
    rw [heq]
    field_simp [hL.ne', hdenom.ne', hAn_pos.ne']
  rw [show a - unitVec i = b from rfl, h_inv]
  have h_lam_eq : lam i * δ / ∑ j, lam j = κ₀ * tkAlpha κ lam δ i := by
    rw [tkAlpha_apply, hκ i]; field_simp [hκ₀.ne', hL.ne']
  have h_coeff : lam i * (δ * (a i : ℝ) * (δ / κ₀ + (∑ k, a k : ℝ) - 1) /
      ((∑ j, lam j) * (tkAlpha κ lam δ i + (a i : ℝ) - 1))) =
      κ₀ * (a i : ℝ) * tkAlpha κ lam δ i * (δ / κ₀ + (∑ k, a k : ℝ) - 1) /
        (tkAlpha κ lam δ i + (a i : ℝ) - 1) := by
    have hsplit : (lam i * δ / ∑ j, lam j) *
          ((a i : ℝ) * (δ / κ₀ + (∑ k, a k : ℝ) - 1) /
            (tkAlpha κ lam δ i + (a i : ℝ) - 1)) =
        lam i * (δ * (a i : ℝ) * (δ / κ₀ + (∑ k, a k : ℝ) - 1) /
          ((∑ j, lam j) * (tkAlpha κ lam δ i + (a i : ℝ) - 1))) := by
      rw [div_mul_div_comm, mul_div_assoc']; ring_nf
    rw [← hsplit, h_lam_eq, mul_div_assoc']; ring_nf
  rw [← mul_assoc, h_coeff]

private lemma tkApproxPi_swap_unitVec_const {d : ℕ} {κ lam : Fin d → ℝ} {δ κ₀ : ℝ}
    (hδ : 0 < δ) (hκ₀ : 0 < κ₀) (hκ : ∀ i, κ i = κ₀) (hlam : ∀ i, 0 < lam i)
    {a : Fin d → ℕ} {i j : Fin d} (hij : i ≠ j) (hi : 1 ≤ a i) :
    κ i * ((a i - 1 : ℕ) : ℝ) * ((a j + 1 : ℕ) : ℝ) *
        tkApproxPi κ lam δ (a + unitVec j - unitVec i) =
      (κ₀ * (a i : ℝ) * (tkAlpha κ lam δ j + (a j : ℝ)) *
        (1 - tkAlpha κ lam δ i / (tkAlpha κ lam δ i + (a i : ℝ) - 1))) *
        tkApproxPi κ lam δ a := by
  have hκpos : ∀ k, 0 < κ k := fun k ↦ by rw [hκ k]; exact hκ₀
  have hα : ∀ k, 0 < tkAlpha κ lam δ k := fun k ↦ tkAlpha_pos hδ hκpos hlam k
  let b := a - unitVec i
  have hbi : b i + 1 = a i := by simp only [b, Pi.sub_apply, unitVec_self]; omega
  have hbj : b j = a j := by simp [b, hij.symm]
  have hswap : b + unitVec j = a + unitVec j - unitVec i := sub_unitVec_add_unitVec_comm a hij.symm
  have hb_add_i : b + unitVec i = a := sub_unitVec_add_unitVec hi
  have hi_eq := tkApproxPi_add_unitVec_const hδ hκ₀ hκ hlam b i
  have hj_eq := tkApproxPi_add_unitVec_const hδ hκ₀ hκ hlam b j
  rw [hb_add_i, hbi] at hi_eq
  rw [hswap, hbj] at hj_eq
  have hL : 0 < ∑ k, lam k := Finset.sum_pos (fun k _ ↦ hlam k) ⟨i, Finset.mem_univ i⟩
  have hdenom_i : 0 < tkAlpha κ lam δ i + (a i : ℝ) - 1 := by
    have hai1 : (1 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast hi
    linarith [hα i]
  have hAn_pos : 0 < δ / κ₀ + (∑ k, b k : ℝ) :=
    add_pos_of_pos_of_nonneg (div_pos hδ hκ₀) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hbi_cast : (b i : ℝ) = (a i : ℝ) - 1 := by
    have hcast : ((b i : ℕ) : ℝ) + 1 = ((a i : ℕ) : ℝ) := by exact_mod_cast hbi
    linarith
  have hai_sub_cast : ((a i - 1 : ℕ) : ℝ) = (a i : ℝ) - 1 := by
    have hcast : ((a i - 1 : ℕ) : ℝ) + 1 = ((a i : ℕ) : ℝ) := by
      exact_mod_cast (by omega : a i - 1 + 1 = a i)
    linarith
  rw [hbi_cast, ← add_sub_assoc] at hi_eq
  have h_b_ratio : tkApproxPi κ lam δ b =
      (δ * (a i : ℝ) * (δ / κ₀ + (∑ k, b k : ℝ)) /
        ((∑ k, lam k) * (tkAlpha κ lam δ i + (a i : ℝ) - 1))) * tkApproxPi κ lam δ a := by
    have hfac_ne : (∑ k, lam k) * (tkAlpha κ lam δ i + (a i : ℝ) - 1) /
        (δ / κ₀ + (∑ k, b k : ℝ)) ≠ 0 :=
      div_ne_zero (mul_ne_zero hL.ne' hdenom_i.ne') hAn_pos.ne'
    have heq : tkApproxPi κ lam δ b =
        (δ * (a i : ℝ) * tkApproxPi κ lam δ a) /
          ((∑ k, lam k) * (tkAlpha κ lam δ i + (a i : ℝ) - 1) /
            (δ / κ₀ + (∑ k, b k : ℝ))) :=
      eq_div_of_mul_eq hfac_ne (by linear_combination hi_eq.symm)
    rw [heq]; field_simp [hL.ne', hdenom_i.ne', hAn_pos.ne']
  have h_swap_ratio : ((a j + 1 : ℕ) : ℝ) * tkApproxPi κ lam δ (a + unitVec j - unitVec i) =
      ((∑ k, lam k) * (tkAlpha κ lam δ j + (a j : ℝ)) /
        (δ * (δ / κ₀ + (∑ k, b k : ℝ)))) * tkApproxPi κ lam δ b := by
    have heq : δ * (((a j + 1 : ℕ) : ℝ) * tkApproxPi κ lam δ (a + unitVec j - unitVec i)) =
        ((∑ k, lam k) * (tkAlpha κ lam δ j + (a j : ℝ)) /
          (δ / κ₀ + (∑ k, b k : ℝ))) * tkApproxPi κ lam δ b := by
      rw [← mul_assoc, hj_eq]
    have heq2 : ((a j + 1 : ℕ) : ℝ) * tkApproxPi κ lam δ (a + unitVec j - unitVec i) =
        (((∑ k, lam k) * (tkAlpha κ lam δ j + (a j : ℝ)) /
          (δ / κ₀ + (∑ k, b k : ℝ))) * tkApproxPi κ lam δ b) / δ :=
      eq_div_of_mul_eq hδ.ne' (by linear_combination heq)
    rw [heq2]; field_simp [hδ.ne', hAn_pos.ne']
  rw [hκ i, hai_sub_cast, mul_assoc (κ₀ * ((a i : ℝ) - 1)), h_swap_ratio, h_b_ratio]
  have h1_eq : 1 - tkAlpha κ lam δ i / (tkAlpha κ lam δ i + (a i : ℝ) - 1) =
      ((a i : ℝ) - 1) / (tkAlpha κ lam δ i + (a i : ℝ) - 1) := by
    field_simp [hdenom_i.ne']; ring
  rw [h1_eq]
  field_simp [hδ.ne', hL.ne', hdenom_i.ne', hAn_pos.ne']

/-- Exact stationarity in the symmetric case ($\kappa_i \equiv \kappa_0$): $\tilde{\Pi}$ satisfies
global balance $\mathcal{A}^* \tilde{\Pi} = 0$ everywhere on $\mathbb{N}^d$. -/
theorem tkAdjoint_tkApproxPi_eq_zero_of_const {d : ℕ} (hd : 0 < d) {κ lam : Fin d → ℝ}
    {δ κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hδ : 0 < δ) (hlam : ∀ i, 0 < lam i) (hκ : ∀ i, κ i = κ₀)
    (a : Fin d → ℕ) :
    tkAdjoint κ lam δ (tkApproxPi κ lam δ) a = 0 := by
  have hκpos : ∀ k, 0 < κ k := fun k ↦ by rw [hκ k]; exact hκ₀
  have hL : 0 < ∑ j, lam j := Finset.sum_pos (fun j _ ↦ hlam j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hA : ∑ j, tkAlpha κ lam δ j = δ / κ₀ := tkAlpha_const hκ hL.ne' δ
  have hAn_ne : δ / κ₀ + (∑ k, a k : ℝ) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (div_pos hδ hκ₀)
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)).ne'
  rw [tkAdjoint_def]
  have hsum2 : (∑ i : Fin d, (δ * ((a i + 1 : ℕ) : ℝ) * tkApproxPi κ lam δ (a + unitVec i) -
      lam i * tkApproxPi κ lam δ a)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h_in2 : (∑ i : Fin d, δ * ((a i + 1 : ℕ) : ℝ) * tkApproxPi κ lam δ (a + unitVec i)) =
        (∑ i, lam i) * tkApproxPi κ lam δ a := by
      simp_rw [tkApproxPi_add_unitVec_const hδ hκ₀ hκ hlam a, ← Finset.sum_mul]
      have hsum_num : ∑ i : Fin d, (∑ j, lam j) * (tkAlpha κ lam δ i + (a i : ℝ)) /
          (δ / κ₀ + (∑ k, a k : ℝ)) = ∑ j, lam j := by
        rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, hA,
          mul_div_cancel_right₀ _ hAn_ne]
      rw [hsum_num]
    rw [h_in2, ← Finset.sum_mul, sub_self]
  have hsum13 : (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a i then
        κ i * ((a i - 1 : ℕ) : ℝ) * ((a j + 1 : ℕ) : ℝ) *
            tkApproxPi κ lam δ (a + unitVec j - unitVec i) -
          κ j * (a j : ℝ) * (a i : ℝ) * tkApproxPi κ lam δ a else 0) +
      (∑ i : Fin d, ((if 1 ≤ a i then lam i * tkApproxPi κ lam δ (a - unitVec i) else 0) -
        δ * (a i : ℝ) * tkApproxPi κ lam δ a)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : 1 ≤ a i
    · have h1_i : (∑ j : Fin d, if i ≠ j ∧ 1 ≤ a i then
            κ i * ((a i - 1 : ℕ) : ℝ) * ((a j + 1 : ℕ) : ℝ) *
                tkApproxPi κ lam δ (a + unitVec j - unitVec i) -
              κ j * (a j : ℝ) * (a i : ℝ) * tkApproxPi κ lam δ a else 0) =
          (∑ j ∈ Finset.univ.erase i,
            κ₀ * (a i : ℝ) * (tkAlpha κ lam δ j + (a j : ℝ)) *
              (1 - tkAlpha κ lam δ i / (tkAlpha κ lam δ i + (a i : ℝ) - 1)) *
              tkApproxPi κ lam δ a) -
          (∑ j ∈ Finset.univ.erase i, κ₀ * (a j : ℝ) * (a i : ℝ) * tkApproxPi κ lam δ a) := by
        have hif : ∀ j : Fin d, (if i ≠ j ∧ 1 ≤ a i then
              κ i * ((a i - 1 : ℕ) : ℝ) * ((a j + 1 : ℕ) : ℝ) *
                  tkApproxPi κ lam δ (a + unitVec j - unitVec i) -
                κ j * (a j : ℝ) * (a i : ℝ) * tkApproxPi κ lam δ a else 0) =
            if j ≠ i then
              κ₀ * (a i : ℝ) * (tkAlpha κ lam δ j + (a j : ℝ)) *
                  (1 - tkAlpha κ lam δ i / (tkAlpha κ lam δ i + (a i : ℝ) - 1)) *
                  tkApproxPi κ lam δ a -
                κ₀ * (a j : ℝ) * (a i : ℝ) * tkApproxPi κ lam δ a else 0 := fun j ↦ by
          by_cases hij : i = j
          · subst hij; simp
          · simp only [hij, ne_eq, not_false_eq_true, hi, and_self, ↓reduceIte,
              Ne.symm hij]
            rw [tkApproxPi_swap_unitVec_const hδ hκ₀ hκ hlam hij hi, hκ j]
        simp_rw [hif, ← Finset.sum_filter, Finset.filter_ne', Finset.sum_sub_distrib]
      have h_erase_αa : ∑ j ∈ Finset.univ.erase i, (tkAlpha κ lam δ j + (a j : ℝ)) =
          (δ / κ₀ + (∑ k, a k : ℝ) - 1) - (tkAlpha κ lam δ i + (a i : ℝ) - 1) := by
        have h1 := Finset.add_sum_erase Finset.univ (fun j ↦ tkAlpha κ lam δ j) (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase Finset.univ (fun j ↦ (a j : ℝ)) (Finset.mem_univ i)
        rw [hA] at h1
        rw [Finset.sum_add_distrib]
        linarith
      have h_erase_a : ∑ j ∈ Finset.univ.erase i, (a j : ℝ) = (∑ k, a k : ℝ) - (a i : ℝ) := by
        have h2 := Finset.add_sum_erase Finset.univ (fun j ↦ (a j : ℝ)) (Finset.mem_univ i)
        linarith
      have h_in1 : (∑ j ∈ Finset.univ.erase i,
            κ₀ * (a i : ℝ) * (tkAlpha κ lam δ j + (a j : ℝ)) *
              (1 - tkAlpha κ lam δ i / (tkAlpha κ lam δ i + (a i : ℝ) - 1)) *
              tkApproxPi κ lam δ a) =
          κ₀ * (a i : ℝ) * ((δ / κ₀ + (∑ k, a k : ℝ) - 1) -
              (tkAlpha κ lam δ i + (a i : ℝ) - 1)) *
            (1 - tkAlpha κ lam δ i / (tkAlpha κ lam δ i + (a i : ℝ) - 1)) *
            tkApproxPi κ lam δ a := by
        have hfac : ∀ j ∈ Finset.univ.erase i,
            κ₀ * (a i : ℝ) * (tkAlpha κ lam δ j + (a j : ℝ)) *
              (1 - tkAlpha κ lam δ i / (tkAlpha κ lam δ i + (a i : ℝ) - 1)) *
              tkApproxPi κ lam δ a =
            (tkAlpha κ lam δ j + (a j : ℝ)) *
              (κ₀ * (a i : ℝ) * (1 - tkAlpha κ lam δ i / (tkAlpha κ lam δ i + (a i : ℝ) - 1)) *
                tkApproxPi κ lam δ a) := fun _ _ ↦ by ring
        rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul, h_erase_αa]; ring
      have h_out1 : (∑ j ∈ Finset.univ.erase i, κ₀ * (a j : ℝ) * (a i : ℝ) * tkApproxPi κ lam δ a) =
          κ₀ * ((∑ k, a k : ℝ) - (a i : ℝ)) * (a i : ℝ) * tkApproxPi κ lam δ a := by
        have hfac : ∀ j ∈ Finset.univ.erase i,
            κ₀ * (a j : ℝ) * (a i : ℝ) * tkApproxPi κ lam δ a =
            (a j : ℝ) * (κ₀ * (a i : ℝ) * tkApproxPi κ lam δ a) := fun _ _ ↦ by ring
        rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul, h_erase_a]; ring
      have h3_i : ((if 1 ≤ a i then lam i * tkApproxPi κ lam δ (a - unitVec i) else 0) -
            δ * (a i : ℝ) * tkApproxPi κ lam δ a) =
          (κ₀ * (a i : ℝ) * tkAlpha κ lam δ i * (δ / κ₀ + (∑ k, a k : ℝ) - 1) /
            (tkAlpha κ lam δ i + (a i : ℝ) - 1)) * tkApproxPi κ lam δ a -
          δ * (a i : ℝ) * tkApproxPi κ lam δ a := by
        rw [ite_eq_left hi, tkApproxPi_sub_unitVec_const hδ hκ₀ hκ hlam hi]
      have hdenom : 0 < tkAlpha κ lam δ i + (a i : ℝ) - 1 := by
        have hai1 : (1 : ℝ) ≤ (a i : ℝ) := by exact_mod_cast hi
        linarith [tkAlpha_pos hδ hκpos hlam i]
      rw [h1_i, h_in1, h_out1, h3_i]
      field_simp [hκ₀.ne', hdenom.ne']
      ring
    · have hai0 : a i = 0 := by omega
      simp [hai0]
  linarith

/-- Uniqueness of the stationary distribution in the symmetric regime ($\kappa_i \equiv \kappa_0$):
any nonnegative probability distribution $p$ on $\mathbb{N}^d$ satisfying $\mathcal{A}^* p = 0$
equals `tkApproxPi`. -/
theorem tkApproxPi_unique_stationary_of_const {d : ℕ} (hd : 0 < d) {κ lam : Fin d → ℝ}
    {δ κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hδ : 0 < δ) (hlam : ∀ i, 0 < lam i) (hκ : ∀ i, κ i = κ₀)
    {p : (Fin d → ℕ) → ℝ} (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : HasSum p 1)
    (hp_stat : ∀ a, tkAdjoint κ lam δ p a = 0) :
    p = tkApproxPi κ lam δ := by
  have hκpos : ∀ i, 0 < κ i := fun i ↦ by rw [hκ i]; exact hκ₀
  exact tk_global_balance_unique hδ (fun i ↦ (hlam i).le) (fun i ↦ (hκpos i).le)
    hp_nn hp_sum hp_stat (tkApproxPi_nonneg hδ hκpos hlam)
    (hasSum_tkApproxPi hd hδ hκpos hlam)
    (tkAdjoint_tkApproxPi_eq_zero_of_const hd hκ₀ hδ hlam hκ)

end SymmetricStationarity

section AdjointExpansionAndResidual

/-- Factored adjoint identity for $\mathcal{A}^* \tilde{\Pi}(a)$ in terms of transition rates
`tkRate`, total-mass Poisson weight `tkPoissonLevel`, and conditional PMFs `tkLevelPMF` at levels
$n$, $n + 1$, and $n - 1$. -/
theorem tkAdjoint_tkApproxPi_eq {d : ℕ} (hd : 0 < d) (κ : Fin d → ℝ) {lam : Fin d → ℝ}
    {δ : ℝ} (hδ : 0 < δ) (hlam : ∀ i, 0 < lam i) (a : Fin d → ℕ) :
    tkAdjoint κ lam δ (tkApproxPi κ lam δ) a =
      tkPoissonLevel lam δ (∑ i, a i) *
        ((∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a i then
            tkRate κ lam δ (a + unitVec j - unitVec i) a *
                tkLevelPMF κ lam δ (∑ k, a k) (a + unitVec j - unitVec i) -
              tkRate κ lam δ a (a + unitVec j - unitVec i) *
                tkLevelPMF κ lam δ (∑ k, a k) a
          else 0) +
        (∑ i : Fin d,
          (tkRate κ lam δ (a + unitVec i) a *
              ((∑ j, lam j) / (δ * ((∑ k, a k + 1 : ℕ) : ℝ))) *
              tkLevelPMF κ lam δ (∑ k, a k + 1) (a + unitVec i) -
            tkRate κ lam δ a (a + unitVec i) * tkLevelPMF κ lam δ (∑ k, a k) a)) +
        (if 1 ≤ ∑ k, a k then
          ∑ i : Fin d,
            ((if 1 ≤ a i then
                tkRate κ lam δ (a - unitVec i) a *
                  (δ * ((∑ k, a k : ℕ) : ℝ) / ∑ j, lam j) *
                  tkLevelPMF κ lam δ (∑ k, a k - 1) (a - unitVec i)
              else 0) -
              tkRate κ lam δ a (a - unitVec i) * tkLevelPMF κ lam δ (∑ k, a k) a)
        else 0)) := by
  have hL : 0 < ∑ j, lam j := Finset.sum_pos (fun j _ ↦ hlam j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hρ_nn : 0 ≤ (∑ j, lam j) / δ := div_nonneg hL.le hδ.le
  have hpois_succ :
      tkPoissonLevel lam δ (∑ k, a k + 1) =
        tkPoissonLevel lam δ (∑ k, a k) * ((∑ j, lam j) / (δ * ((∑ k, a k + 1 : ℕ) : ℝ))) := by
    have hn1 : ((∑ k, a k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hm := ProbabilityTheory.mmInfPoissonPMF_succ_mul hρ_nn (∑ k, a k)
    rw [← tkPoissonLevel_def, ← tkPoissonLevel_def] at hm
    have heq : tkPoissonLevel lam δ (∑ k, a k + 1) =
        ((∑ j, lam j) / δ * tkPoissonLevel lam δ (∑ k, a k)) / ((∑ k, a k + 1 : ℕ) : ℝ) :=
      eq_div_of_mul_eq hn1 (by linear_combination hm)
    rw [heq]; ring
  have hpois_pred : 1 ≤ ∑ k, a k →
      tkPoissonLevel lam δ (∑ k, a k - 1) =
        tkPoissonLevel lam δ (∑ k, a k) * (δ * ((∑ k, a k : ℕ) : ℝ) / ∑ j, lam j) := fun hn ↦ by
    have hm := ProbabilityTheory.mmInfPoissonPMF_succ_mul hρ_nn (∑ k, a k - 1)
    rw [← tkPoissonLevel_def, ← tkPoissonLevel_def, Nat.sub_add_cancel hn] at hm
    have heq : tkPoissonLevel lam δ (∑ k, a k - 1) =
        (((∑ k, a k : ℕ) : ℝ) * tkPoissonLevel lam δ (∑ k, a k)) / ((∑ j, lam j) / δ) :=
      eq_div_of_mul_eq (div_pos hL hδ).ne' (by linear_combination hm.symm)
    rw [heq]; field_simp [hL.ne', hδ.ne']
  rw [tkAdjoint_eq_sum_tkRate_neighbors]
  have h1_in : (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a i then
        tkRate κ lam δ (a + unitVec j - unitVec i) a *
          tkApproxPi κ lam δ (a + unitVec j - unitVec i) else 0) =
      tkPoissonLevel lam δ (∑ k, a k) *
        (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a i then
          tkRate κ lam δ (a + unitVec j - unitVec i) a *
            tkLevelPMF κ lam δ (∑ k, a k) (a + unitVec j - unitVec i) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · rw [tkApproxPi_def, sum_add_unitVec_sub_unitVec hij.1 hij.2]; ring
    · rw [mul_zero]
  have h1_out : (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a j then
        tkRate κ lam δ a (a - unitVec j + unitVec i) * tkApproxPi κ lam δ a else 0) =
      tkPoissonLevel lam δ (∑ k, a k) *
        (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a i then
          tkRate κ lam δ a (a + unitVec j - unitVec i) *
            tkLevelPMF κ lam δ (∑ k, a k) a else 0) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hi : 1 ≤ a i
      · simp only [hij, ne_eq, not_false_eq_true, hi, and_self, ↓reduceIte, Ne.symm hij]
        rw [tkRate_swap_unitVec κ lam δ (Ne.symm hij) hi, tkRate_outgoing_swap κ lam δ hij hi,
          tkApproxPi_def]
        ring
      · simp [hi]
  have h2_in :
      (∑ i : Fin d, tkRate κ lam δ (a + unitVec i) a * tkApproxPi κ lam δ (a + unitVec i)) =
      tkPoissonLevel lam δ (∑ k, a k) *
        (∑ i : Fin d, tkRate κ lam δ (a + unitVec i) a *
          ((∑ j, lam j) / (δ * ((∑ k, a k + 1 : ℕ) : ℝ))) *
          tkLevelPMF κ lam δ (∑ k, a k + 1) (a + unitVec i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tkApproxPi_def, sum_add_unitVec, hpois_succ]; ring
  have h2_out : (∑ i : Fin d, tkRate κ lam δ a (a + unitVec i) * tkApproxPi κ lam δ a) =
      tkPoissonLevel lam δ (∑ k, a k) *
        (∑ i : Fin d, tkRate κ lam δ a (a + unitVec i) * tkLevelPMF κ lam δ (∑ k, a k) a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [tkApproxPi_def]; ring
  have h3_in : (∑ i : Fin d, if 1 ≤ a i then
        tkRate κ lam δ (a - unitVec i) a * tkApproxPi κ lam δ (a - unitVec i) else 0) =
      tkPoissonLevel lam δ (∑ k, a k) *
        (if 1 ≤ ∑ k, a k then
          ∑ i : Fin d, if 1 ≤ a i then
            tkRate κ lam δ (a - unitVec i) a * (δ * ((∑ k, a k : ℕ) : ℝ) / ∑ j, lam j) *
              tkLevelPMF κ lam δ (∑ k, a k - 1) (a - unitVec i) else 0
        else 0) := by
    by_cases hn : 1 ≤ ∑ k, a k
    · rw [ite_eq_left hn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rw [tkApproxPi_def, sum_sub_unitVec hi, hpois_pred hn]; ring
      · rw [mul_zero]
    · rw [ite_eq_right hn, mul_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hle : a i ≤ ∑ k, a k :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      simp [show ¬ 1 ≤ a i by omega]
  have h3_out : (∑ i : Fin d, if 1 ≤ a i then
        tkRate κ lam δ a (a - unitVec i) * tkApproxPi κ lam δ a else 0) =
      tkPoissonLevel lam δ (∑ k, a k) *
        (if 1 ≤ ∑ k, a k then
          ∑ i : Fin d, tkRate κ lam δ a (a - unitVec i) * tkLevelPMF κ lam δ (∑ k, a k) a
        else 0) := by
    by_cases hn : 1 ≤ ∑ k, a k
    · rw [ite_eq_left hn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rw [tkApproxPi_def]; ring
      · have hai0 : a i = 0 := by omega
        rw [tkRate_sub_unitVec, hai0, Nat.cast_zero, mul_zero, zero_mul, mul_zero]
    · rw [ite_eq_right hn, mul_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hle : a i ≤ ∑ k, a k :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      simp [show ¬ 1 ≤ a i by omega]
  have h1_sub :
      (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a i then
          tkRate κ lam δ (a + unitVec j - unitVec i) a *
            tkApproxPi κ lam δ (a + unitVec j - unitVec i) else 0) -
        (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a j then
          tkRate κ lam δ a (a - unitVec j + unitVec i) * tkApproxPi κ lam δ a else 0) =
      tkPoissonLevel lam δ (∑ k, a k) *
        (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a i then
            tkRate κ lam δ (a + unitVec j - unitVec i) a *
                tkLevelPMF κ lam δ (∑ k, a k) (a + unitVec j - unitVec i) -
              tkRate κ lam δ a (a + unitVec j - unitVec i) *
                tkLevelPMF κ lam δ (∑ k, a k) a
          else 0) := by
    rw [h1_in, h1_out, ← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have h2_sub :
      (∑ i : Fin d, tkRate κ lam δ (a + unitVec i) a * tkApproxPi κ lam δ (a + unitVec i)) -
        (∑ i : Fin d, tkRate κ lam δ a (a + unitVec i) * tkApproxPi κ lam δ a) =
      tkPoissonLevel lam δ (∑ k, a k) *
        (∑ i : Fin d,
          (tkRate κ lam δ (a + unitVec i) a *
              ((∑ j, lam j) / (δ * ((∑ k, a k + 1 : ℕ) : ℝ))) *
              tkLevelPMF κ lam δ (∑ k, a k + 1) (a + unitVec i) -
            tkRate κ lam δ a (a + unitVec i) * tkLevelPMF κ lam δ (∑ k, a k) a)) := by
    rw [h2_in, h2_out, ← mul_sub, ← Finset.sum_sub_distrib]
  have h3_sub :
      (∑ i : Fin d, if 1 ≤ a i then
          tkRate κ lam δ (a - unitVec i) a * tkApproxPi κ lam δ (a - unitVec i) else 0) -
        (∑ i : Fin d, if 1 ≤ a i then
          tkRate κ lam δ a (a - unitVec i) * tkApproxPi κ lam δ a else 0) =
      tkPoissonLevel lam δ (∑ k, a k) *
        (if 1 ≤ ∑ k, a k then
          ∑ i : Fin d,
            ((if 1 ≤ a i then
                tkRate κ lam δ (a - unitVec i) a *
                  (δ * ((∑ k, a k : ℕ) : ℝ) / ∑ j, lam j) *
                  tkLevelPMF κ lam δ (∑ k, a k - 1) (a - unitVec i)
              else 0) -
              tkRate κ lam δ a (a - unitVec i) * tkLevelPMF κ lam δ (∑ k, a k) a)
        else 0) := by
    rw [h3_in, h3_out, ← mul_sub]
    congr 1
    split_ifs
    · rw [← Finset.sum_sub_distrib]
    · ring
  have hsplit : ∀ a1 a2 a3 b1 b2 b3 : ℝ,
      (a1 + a2 + a3) - (b1 + b2 + b3) = (a1 - b1) + (a2 - b2) + (a3 - b3) :=
    fun _ _ _ _ _ _ ↦ by ring
  rw [hsplit, h1_sub, h2_sub, h3_sub, ← mul_add, ← mul_add]

/-- Relative global-balance residual
$\mathcal{B}^*(a) = \mathcal{A}^* \tilde{\Pi}(a) / \tilde{\Pi}(a)$. -/
noncomputable def tkBalanceResidual {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) (a : Fin d → ℕ) : ℝ :=
  tkAdjoint κ lam δ (tkApproxPi κ lam δ) a / tkApproxPi κ lam δ a

/-- Definitional expansion of `tkBalanceResidual`. -/
lemma tkBalanceResidual_def {d : ℕ} (κ lam : Fin d → ℝ) (δ : ℝ) (a : Fin d → ℕ) :
    tkBalanceResidual κ lam δ a =
      tkAdjoint κ lam δ (tkApproxPi κ lam δ) a / tkApproxPi κ lam δ a := rfl

/-- Explicit transition-rate and conditional-PMF ratio formula for `tkBalanceResidual`. -/
theorem tkBalanceResidual_eq {d : ℕ} (hd : 0 < d) {κ lam : Fin d → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) (a : Fin d → ℕ) :
    tkBalanceResidual κ lam δ a =
      (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ a i then
          tkRate κ lam δ (a + unitVec j - unitVec i) a *
              (tkLevelPMF κ lam δ (∑ k, a k) (a + unitVec j - unitVec i) /
                tkLevelPMF κ lam δ (∑ k, a k) a) -
            tkRate κ lam δ a (a + unitVec j - unitVec i)
        else 0) +
      (∑ i : Fin d,
        (tkRate κ lam δ (a + unitVec i) a *
            ((∑ j, lam j) / (δ * ((∑ k, a k + 1 : ℕ) : ℝ))) *
            (tkLevelPMF κ lam δ (∑ k, a k + 1) (a + unitVec i) /
              tkLevelPMF κ lam δ (∑ k, a k) a) -
          tkRate κ lam δ a (a + unitVec i))) +
      (if 1 ≤ ∑ k, a k then
        ∑ i : Fin d,
          ((if 1 ≤ a i then
              tkRate κ lam δ (a - unitVec i) a * (δ * ((∑ k, a k : ℕ) : ℝ) / ∑ j, lam j) *
                (tkLevelPMF κ lam δ (∑ k, a k - 1) (a - unitVec i) /
                  tkLevelPMF κ lam δ (∑ k, a k) a)
            else 0) -
            tkRate κ lam δ a (a - unitVec i))
      else 0) := by
  have hL : 0 < ∑ j, lam j := Finset.sum_pos (fun j _ ↦ hlam j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hpois_pos : 0 < tkPoissonLevel lam δ (∑ i, a i) :=
    ProbabilityTheory.mmInfPoissonPMF_pos (div_pos hL hδ) _
  have hpi_pos : 0 < tkLevelPMF κ lam δ (∑ i, a i) a := tkLevelPMF_pos hd hδ hκ hlam rfl
  rw [tkBalanceResidual_def, tkAdjoint_tkApproxPi_eq hd κ hδ hlam a, tkApproxPi_def,
    mul_div_mul_left _ _ hpois_pos.ne', add_div, add_div, Finset.sum_div, Finset.sum_div]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · rw [sub_div, mul_div_assoc, mul_div_cancel_right₀ _ hpi_pos.ne']
      · exact zero_div _
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sub_div, mul_div_assoc, mul_div_cancel_right₀ _ hpi_pos.ne']
  · split_ifs
    · rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sub_div, mul_div_cancel_right₀ _ hpi_pos.ne']
      congr 1
      split_ifs
      · rw [mul_div_assoc]
      · exact zero_div _
    · exact zero_div _

/-- In the symmetric regime ($\kappa_i \equiv \kappa_0$), the balance residual $\mathcal{B}^*(a)$
vanishes identically for all $a \in \mathbb{N}^d$. -/
theorem tkBalanceResidual_const_kappa {d : ℕ} (hd : 0 < d) {κ lam : Fin d → ℝ} {δ κ₀ : ℝ}
    (hκ₀ : 0 < κ₀) (hδ : 0 < δ) (hlam : ∀ i, 0 < lam i) (hκ : ∀ i, κ i = κ₀)
    (a : Fin d → ℕ) : tkBalanceResidual κ lam δ a = 0 := by
  rw [tkBalanceResidual_def, tkAdjoint_tkApproxPi_eq_zero_of_const hd hκ₀ hδ hlam hκ a, zero_div]

/-- At the empty state $a = 0$, the balance residual vanishes unconditionally for all $d > 0$ and
all positive rate parameters $\kappa, \lambda, \delta$, even when $\kappa$ is asymmetric. -/
theorem tkBalanceResidual_zero_state {d : ℕ} (hd : 0 < d) {κ lam : Fin d → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hκ : ∀ i, 0 < κ i) (hlam : ∀ i, 0 < lam i) :
    tkBalanceResidual κ lam δ 0 = 0 := by
  rw [tkBalanceResidual_eq hd hδ hκ hlam 0]
  have hL : 0 < ∑ j, lam j := Finset.sum_pos (fun j _ ↦ hlam j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have h1 : (∑ i : Fin d, ∑ j : Fin d, if i ≠ j ∧ 1 ≤ (0 : Fin d → ℕ) i then
      tkRate κ lam δ (0 + unitVec j - unitVec i) 0 *
          (tkLevelPMF κ lam δ (∑ k, (0 : Fin d → ℕ) k) (0 + unitVec j - unitVec i) /
            tkLevelPMF κ lam δ (∑ k, (0 : Fin d → ℕ) k) 0) -
        tkRate κ lam δ 0 (0 + unitVec j - unitVec i) else 0) = 0 := by
    simp
  have h2 : (∑ i : Fin d,
      (tkRate κ lam δ (0 + unitVec i) 0 *
          ((∑ j, lam j) / (δ * ((∑ k, (0 : Fin d → ℕ) k + 1 : ℕ) : ℝ))) *
          (tkLevelPMF κ lam δ (∑ k, (0 : Fin d → ℕ) k + 1) (0 + unitVec i) /
            tkLevelPMF κ lam δ (∑ k, (0 : Fin d → ℕ) k) 0) -
        tkRate κ lam δ 0 (0 + unitVec i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hz : ∑ k : Fin d, (0 : Fin d → ℕ) k = 0 := by simp
    have hadd0 : (0 : Fin d → ℕ) + unitVec i = unitVec i := zero_add (unitVec i)
    rw [tkRate_incoming_add, tkRate_add_unitVec, hz, zero_add, hadd0,
      tkLevelPMF_zero hd hδ hκ hlam, tkLevelPMF_one_unitVec hδ hκ hlam i]
    simp only [Pi.zero_apply, zero_add, Nat.cast_one, mul_one, div_one]
    field_simp [hδ.ne', hL.ne']
    ring
  have h3 : (if 1 ≤ ∑ k : Fin d, (0 : Fin d → ℕ) k then
      ∑ i : Fin d,
        ((if 1 ≤ (0 : Fin d → ℕ) i then
            tkRate κ lam δ (0 - unitVec i) 0 *
              (δ * ((∑ k : Fin d, (0 : Fin d → ℕ) k : ℕ) : ℝ) / ∑ j, lam j) *
              (tkLevelPMF κ lam δ (∑ k : Fin d, (0 : Fin d → ℕ) k - 1) (0 - unitVec i) /
                tkLevelPMF κ lam δ (∑ k : Fin d, (0 : Fin d → ℕ) k) 0) else 0) -
          tkRate κ lam δ 0 (0 - unitVec i)) else 0) = 0 := by
    simp
  rw [h1, h2, h3, add_zero, add_zero]

/-- Specialization of `tkBalanceResidual_zero_state` to $d = 2$ and $a = 0$. -/
theorem tkBalanceResidual_two_zero {κ lam : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hκ : ∀ i : Fin 2, 0 < κ i) (hlam : ∀ i : Fin 2, 0 < lam i) :
    tkBalanceResidual κ lam δ 0 = 0 :=
  tkBalanceResidual_zero_state (by decide) hδ hκ hlam

private lemma piAntidiag_fin2_two :
    Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2 = {![2, 0], ![1, 1], ![0, 2]} := by
  ext a
  simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true,
    Fin.sum_univ_two, Finset.mem_insert, Finset.mem_singleton]
  have hvec : ∀ x₀ x₁ : ℕ, a = ![x₀, x₁] ↔ a 0 = x₀ ∧ a 1 = x₁ := fun x₀ x₁ ↦ by
    constructor
    · intro h; subst h; simp
    · rintro ⟨h0, h1⟩; ext k; fin_cases k <;> simp [h0, h1]
  rw [hvec 2 0, hvec 1 1, hvec 0 2]
  omega

private lemma gamma_add_two_div {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 2) / Real.Gamma x = (x + 1) * x := by
  have h1 : x + 1 ≠ 0 := (by linarith : 0 < x + 1).ne'
  rw [show x + 2 = (x + 1) + 1 by ring, Real.Gamma_add_one h1, Real.Gamma_add_one hx.ne']
  field_simp [hx.ne']

/-- Non-vacuity and genuine asymmetry witness ($d = 2$, $\kappa = (1, 2)$, $\lambda = (1, 1)$,
$\delta = 1$): `tkApproxPi` is a valid probability distribution (`HasSum ... 1`), satisfies
$\mathcal{B}^*(0) = 0$, and has nonvanishing residual $\mathcal{B}^*(1, 0) = -2 / 5 \neq 0$. -/
theorem tkApproxPi_asymmetric_witness :
    let κ : Fin 2 → ℝ := ![1, 2]
    let lam : Fin 2 → ℝ := ![1, 1]
    let δ : ℝ := 1
    HasSum (tkApproxPi κ lam δ) 1 ∧
      tkBalanceResidual κ lam δ 0 = 0 ∧
      tkBalanceResidual κ lam δ ![1, 0] = -2 / 5 ∧
      tkBalanceResidual κ lam δ ![1, 0] ≠ 0 := by
  intro κ lam δ
  have hκ : ∀ i : Fin 2, 0 < κ i := Fin.forall_fin_two.mpr ⟨by norm_num [κ], by norm_num [κ]⟩
  have hlam : ∀ i : Fin 2, 0 < lam i :=
    Fin.forall_fin_two.mpr ⟨by norm_num [lam], by norm_num [lam]⟩
  have hδ : 0 < δ := by norm_num [δ]
  refine ⟨hasSum_tkApproxPi (by decide) hδ hκ hlam, tkBalanceResidual_two_zero hδ hκ hlam, ?_⟩
  let α := tkAlpha κ lam δ
  have hα0 : α 0 = 1 / 2 := by norm_num [α, tkAlpha, Fin.sum_univ_two, κ, lam, δ]
  have hα1 : α 1 = 1 / 4 := by norm_num [α, tkAlpha, Fin.sum_univ_two, κ, lam, δ]
  have hα : ∀ i, 0 < α i := fun i ↦ tkAlpha_pos hδ hκ hlam i
  have hsum_lam : ∑ j, lam j = 2 := by rw [Fin.sum_univ_two]; norm_num [lam]
  let C : ℝ := Real.Gamma (3 / 4) / Real.Gamma (3 / 4 + 2)
  have hC_pos : 0 < C := div_pos (Real.Gamma_pos_of_pos (by norm_num))
    (Real.Gamma_pos_of_pos (by norm_num))
  have hmult20 : (Nat.multinomial Finset.univ (![2, 0] : Fin 2 → ℕ) : ℝ) = 1 := by
    have hm := Nat.multinomial_spec Finset.univ (![2, 0] : Fin 2 → ℕ)
    rw [Fin.sum_univ_two, Fin.prod_univ_two] at hm
    norm_num at hm; exact_mod_cast hm
  have hmult11 : (Nat.multinomial Finset.univ (![1, 1] : Fin 2 → ℕ) : ℝ) = 2 := by
    have hm := Nat.multinomial_spec Finset.univ (![1, 1] : Fin 2 → ℕ)
    rw [Fin.sum_univ_two, Fin.prod_univ_two] at hm
    norm_num at hm; exact_mod_cast hm
  have hmult02 : (Nat.multinomial Finset.univ (![0, 2] : Fin 2 → ℕ) : ℝ) = 1 := by
    have hm := Nat.multinomial_spec Finset.univ (![0, 2] : Fin 2 → ℕ)
    rw [Fin.sum_univ_two, Fin.prod_univ_two] at hm
    norm_num at hm; exact_mod_cast hm
  have hκ0 : κ 0 = 1 := by norm_num [κ]
  have hκ1 : κ 1 = 2 := by norm_num [κ]
  have hw20 : moranWeight α κ ![2, 0] = (3 / 4) * C := by
    rw [moranWeight_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
      hmult20]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_ofNat,
      Nat.cast_zero, add_zero, div_self (Real.Gamma_pos_of_pos (hα 1)).ne']
    rw [gamma_add_two_div (hα 0), hα0, hα1, hκ0, hκ1]
    have hnum : (1 / 2 : ℝ) + 1 / 4 = 3 / 4 := by norm_num
    rw [hnum]; dsimp only [C]; ring
  have hw11 : moranWeight α κ ![1, 1] = (1 / 2) * C := by
    rw [moranWeight_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
      hmult11]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_one]
    rw [Real.Gamma_add_one (hα 0).ne', mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos (hα 0)).ne',
      Real.Gamma_add_one (hα 1).ne', mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos (hα 1)).ne',
      hα0, hα1, hκ0, hκ1]
    have hnum : (1 / 2 : ℝ) + 1 / 4 = 3 / 4 := by norm_num
    have hden : (3 / 4 : ℝ) + (1 + 1) = 3 / 4 + 2 := by norm_num
    rw [hnum, hden]; dsimp only [C]; ring
  have hw02 : moranWeight α κ ![0, 2] = (5 / 4) * C := by
    rw [moranWeight_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
      hmult02]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_zero,
      add_zero, div_self (Real.Gamma_pos_of_pos (hα 0)).ne', Nat.cast_ofNat]
    rw [gamma_add_two_div (hα 1), hα0, hα1, hκ0, hκ1]
    have hnum : (1 / 2 : ℝ) + 1 / 4 = 3 / 4 := by norm_num
    have hden : (3 / 4 : ℝ) + (0 + 2) = 3 / 4 + 2 := by norm_num
    rw [hnum, hden]; dsimp only [C]; ring
  have hpart2 : partitionMoran α κ 2 = (5 / 2) * C := by
    rw [← sum_piAntidiag_moranWeight (by decide) hα κ 2, piAntidiag_fin2_two]
    have hne1 : (![2, 0] : Fin 2 → ℕ) ∉ ({![1, 1], ![0, 2]} : Finset (Fin 2 → ℕ)) := by decide
    have hne2 : (![1, 1] : Fin 2 → ℕ) ≠ ![0, 2] := by decide
    rw [Finset.sum_insert hne1, Finset.sum_pair hne2, hw20, hw11, hw02]
    ring
  have hpi20 : tkLevelPMF κ lam δ 2 ![2, 0] = 3 / 10 := by
    rw [tkLevelPMF_of_sum_eq κ lam δ (by rw [Fin.sum_univ_two]; decide), hw20, hpart2]
    field_simp [hC_pos.ne']
    norm_num
  have hpi11 : tkLevelPMF κ lam δ 2 ![1, 1] = 1 / 5 := by
    rw [tkLevelPMF_of_sum_eq κ lam δ (by rw [Fin.sum_univ_two]; decide), hw11, hpart2]
    field_simp [hC_pos.ne']
  have huv0 : unitVec (0 : Fin 2) = ![1, 0] := by ext k; fin_cases k <;> decide
  have hpi10 : tkLevelPMF κ lam δ 1 ![1, 0] = 1 / 2 := by
    rw [← huv0, tkLevelPMF_one_unitVec hδ hκ hlam 0, hsum_lam]; norm_num [lam]
  have hadd0 : (![1, 0] : Fin 2 → ℕ) + unitVec 0 = ![2, 0] := by ext k; fin_cases k <;> decide
  have hadd1 : (![1, 0] : Fin 2 → ℕ) + unitVec 1 = ![1, 1] := by ext k; fin_cases k <;> decide
  have hsub0 : (![1, 0] : Fin 2 → ℕ) - unitVec 0 = 0 := by ext k; fin_cases k <;> decide
  have hsum_10 : ∑ k : Fin 2, (![1, 0] : Fin 2 → ℕ) k = 1 := by rw [Fin.sum_univ_two]; decide
  have hres : tkBalanceResidual κ lam δ ![1, 0] = -2 / 5 := by
    rw [tkBalanceResidual_eq (by decide) hδ hκ hlam ![1, 0], hsum_10, hsum_lam]
    have hs1 : (∑ i : Fin 2, ∑ j : Fin 2, if i ≠ j ∧ 1 ≤ (![1, 0] : Fin 2 → ℕ) i then
        tkRate κ lam δ (![1, 0] + unitVec j - unitVec i) ![1, 0] *
            (tkLevelPMF κ lam δ 1 (![1, 0] + unitVec j - unitVec i) /
              tkLevelPMF κ lam δ 1 ![1, 0]) -
          tkRate κ lam δ ![1, 0] (![1, 0] + unitVec j - unitVec i) else 0) = 0 := by
      have h01 : tkRate κ lam δ (![1, 0] + unitVec 1 - unitVec 0) ![1, 0] = 0 := by
        rw [tkRate_incoming_swap κ lam δ (by decide) (by decide)]
        norm_num
      have h01' : tkRate κ lam δ ![1, 0] (![1, 0] + unitVec 1 - unitVec 0) = 0 := by
        rw [tkRate_outgoing_swap κ lam δ (by decide) (by decide)]
        norm_num
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide),
        ite_eq_right (by decide), h01, h01']
      ring
    have hs2 : (∑ i : Fin 2,
        (tkRate κ lam δ (![1, 0] + unitVec i) ![1, 0] * (2 / (δ * ((1 + 1 : ℕ) : ℝ))) *
            (tkLevelPMF κ lam δ (1 + 1) (![1, 0] + unitVec i) /
              tkLevelPMF κ lam δ 1 ![1, 0]) -
          tkRate κ lam δ ![1, 0] (![1, 0] + unitVec i))) = -2 / 5 := by
      rw [Fin.sum_univ_two]
      rw [tkRate_incoming_add, tkRate_incoming_add, tkRate_add_unitVec, tkRate_add_unitVec,
        hadd0, hadd1, hpi20, hpi11, hpi10]
      norm_num [δ, lam]
    have hs3 : (if 1 ≤ (1 : ℕ) then ∑ i : Fin 2,
        ((if 1 ≤ (![1, 0] : Fin 2 → ℕ) i then
            tkRate κ lam δ (![1, 0] - unitVec i) ![1, 0] * (δ * ((1 : ℕ) : ℝ) / 2) *
              (tkLevelPMF κ lam δ (1 - 1) (![1, 0] - unitVec i) /
                tkLevelPMF κ lam δ 1 ![1, 0]) else 0) -
          tkRate κ lam δ ![1, 0] (![1, 0] - unitVec i)) else 0) = 0 := by
      rw [ite_eq_left (by decide), Fin.sum_univ_two]
      have hrate0_in : tkRate κ lam δ (![1, 0] - unitVec 0) ![1, 0] = lam 0 :=
        tkRate_incoming_sub κ lam δ (by decide)
      have hrate0_out : tkRate κ lam δ ![1, 0] (![1, 0] - unitVec 0) = δ * 1 := by
        rw [tkRate_sub_unitVec]; norm_num
      have hrate1_out : tkRate κ lam δ ![1, 0] (![1, 0] - unitVec 1) = 0 := by
        rw [tkRate_sub_unitVec]; norm_num
      rw [ite_eq_left (by decide), ite_eq_right (by decide), hrate0_in, hrate0_out, hrate1_out,
        hsub0, Nat.sub_self, tkLevelPMF_zero (by decide) hδ hκ hlam, hpi10]
      norm_num [δ, lam]
    rw [hs1, hs2, hs3, zero_add, add_zero]
  exact ⟨hres, by rw [hres]; norm_num⟩

end AdjointExpansionAndResidual

end Papers.arxiv_2311_17979
